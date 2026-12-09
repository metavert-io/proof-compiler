/-!
# A kernel-evaluable LRAT (RUP) checker with a soundness proof

Part of proof-compiler (MIT License, © 2026 Metavert LLC). The same checker, in the namespace `E609Lrat`, is
part of the Lean proof of Erdős Problem #609 for four colours (https://github.com/metavert-io/erdos-609-f4). It
needs no imports: `lean KernelLrat.lean` checks it with the core library only.

Literals are natural numbers: `2 v` is the variable `v`, `2 v + 1` its negation. The clause database is a
binary trie keyed by clause identifiers `k ≥ 1` (the binary digits of `k` below its leading one give the path).
The partial assignment of a RUP check is a bitmask `F` of the literals that are false. Every function the kernel
runs is written with recursors and the primitive `Nat` operations (`Nat.beq`, `Nat.mod`, `Nat.div`,
`Nat.shiftRight`, `Nat.lor`, ...), which the kernel evaluates with GMP; this is about four times faster and
leaner than structural recursion compiled through `brecOn`.

`check_sound`: if `check core steps = true`, no assignment satisfies all clauses of `coreClauses core`.

Variants for proofs whose core clauses come from a generator `g` (a function from codes to clauses), each with
its soundness theorem: `checkG` (`checkG_sound`); `checkI`, with implicit clause identifiers and one-number codes
(`checkI_sound`); `checkR`, which also translates the generator's variable numbers to the solver's through a list
of names (`checkR_sound`); and `checkRS`, the same with strict tries for large proofs (`checkRS_sound`).
proof-compiler's `replay` uses `check` and `check_sound` only; the variants serve proofs such as the Erdős #609
one, whose core clauses are produced in Lean by a verified generator.
-/

namespace KernelLrat

noncomputable section

/-! ## Semantics -/

/-- The value of a literal under an assignment of the variables. -/
def litVal (τ : Nat → Bool) (l : Nat) : Bool := if l % 2 = 0 then τ (l / 2) else !τ (l / 2)

/-- A clause (a list of literals) is satisfied when one of its literals is true. -/
def ClauseSat (τ : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litVal τ l = true

/-- The complementary literal. -/
def compl (l : Nat) : Nat := cond (Nat.beq (Nat.mod l 2) 0) (Nat.add l 1) (Nat.sub l 1)

theorem beq_t {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  cases hb : Nat.beq a b
  · exact absurd h (Nat.ne_of_beq_eq_false hb)
  · rfl

theorem beq_f {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem compl_eq (l : Nat) : compl l = if l % 2 = 0 then l + 1 else l - 1 := by
  unfold compl
  by_cases h : l % 2 = 0
  · rw [beq_t (show Nat.mod l 2 = 0 from h), if_pos h]; rfl
  · rw [beq_f (show Nat.mod l 2 ≠ 0 from h), if_neg h]; rfl

theorem litVal_compl (τ : Nat → Bool) (l : Nat) : litVal τ (compl l) = !litVal τ l := by
  rw [compl_eq]
  unfold litVal
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) % 2 = 1 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    simp [h, h1, h2]
  · have h1 : (l - 1) % 2 = 0 := by omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    simp [h, h1, h2]

/-! ## Bitmasks of false literals -/

/-- Literal `l` is marked in the bitmask `F`. -/
def marked (F l : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight F l) 2) 1

theorem marked_eq (F l : Nat) : marked F l = F.testBit l := by
  unfold marked
  rw [Nat.testBit_eq_decide_div_mod_eq]
  show Nat.beq (F >>> l % 2) 1 = _
  rw [Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (F / 2 ^ l) with h | h <;> rw [h] <;> rfl

/-- Mark literal `l`. -/
def mark (F l : Nat) : Nat := Nat.lor F (Nat.shiftLeft 1 l)

theorem marked_mark {F l l' : Nat} (h : marked (mark F l) l' = true) : marked F l' = true ∨ l' = l := by
  rw [marked_eq] at h ⊢
  have h' : (F ||| (1 <<< l)).testBit l' = true := h
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] at h'
  cases h1 : F.testBit l' <;> simp_all <;> omega

theorem marked_zero (l : Nat) : marked 0 l = false := by
  rw [marked_eq]; simp

/-- Every marked literal is false under `τ`. -/
def Agrees (τ : Nat → Bool) (F : Nat) : Prop := ∀ l, marked F l = true → litVal τ l = false

theorem agrees_zero (τ : Nat → Bool) : Agrees τ 0 := by
  intro l h
  rw [marked_zero] at h
  exact absurd h (by decide)

theorem agrees_mark {τ : Nat → Bool} {F l : Nat} (hF : Agrees τ F) (hl : litVal τ l = false) :
    Agrees τ (mark F l) := by
  intro l' h
  rcases marked_mark h with h' | h'
  · exact hF l' h'
  · rw [h']; exact hl

/-! ## The clause database -/

/-- A binary trie of clauses. -/
inductive Tr where
  | nil : Tr
  | node : List Nat → Tr → Tr → Tr

/-- The clause stored under key `k ≥ 1` (`[]` if none). -/
def Tr.get (t : Tr) : Nat → List Nat :=
  Tr.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun v _ _ gl gr k => cond (Nat.ble k 1) v
      (cond (Nat.beq (Nat.mod k 2) 0) (gl (Nat.div k 2)) (gr (Nat.div k 2)))) t

/-- A path of empty nodes ending in `c` (fuel `f`). -/
def Tr.path (f : Nat) : Nat → List Nat → Tr :=
  Nat.rec (motive := fun _ => Nat → List Nat → Tr) (fun _ _ => .nil)
    (fun _ ih k c => cond (Nat.ble k 1) (.node c .nil .nil)
      (cond (Nat.beq (Nat.mod k 2) 0) (.node [] (ih (Nat.div k 2) c) .nil)
        (.node [] .nil (ih (Nat.div k 2) c)))) f

/-- Store `c` under key `k`. -/
def Tr.ins (t : Tr) : Nat → List Nat → Tr :=
  Tr.rec (motive := fun _ => Nat → List Nat → Tr) (fun k c => Tr.path k k c)
    (fun v l r il ir k c => cond (Nat.ble k 1) (.node c l r)
      (cond (Nat.beq (Nat.mod k 2) 0) (.node v (il (Nat.div k 2) c) r) (.node v l (ir (Nat.div k 2) c)))) t

/-- Every nonempty clause stored in the trie is satisfied by `τ`. -/
def AllSat (τ : Nat → Bool) : Tr → Prop
  | .nil => True
  | .node v l r => (v ≠ [] → ClauseSat τ v) ∧ AllSat τ l ∧ AllSat τ r

theorem get_sound {τ : Nat → Bool} : ∀ (t : Tr) (k : Nat), AllSat τ t → t.get k ≠ [] →
    ClauseSat τ (t.get k) := by
  intro t
  induction t with
  | nil => intro k _ h; exact absurd rfl h
  | node v l r ihl ihr =>
    intro k ht h
    show ClauseSat τ (cond (Nat.ble k 1) v (cond (Nat.beq (Nat.mod k 2) 0) (l.get (Nat.div k 2))
      (r.get (Nat.div k 2))))
    have h' : cond (Nat.ble k 1) v (cond (Nat.beq (Nat.mod k 2) 0) (l.get (Nat.div k 2))
      (r.get (Nat.div k 2))) ≠ [] := h
    revert h'
    cases Nat.ble k 1
    · cases Nat.beq (Nat.mod k 2) 0
      · exact fun h' => ihr _ ht.2.2 h'
      · exact fun h' => ihl _ ht.2.1 h'
    · exact fun h' => ht.1 h'

theorem path_sound {τ : Nat → Bool} {c : List Nat} (hc : ClauseSat τ c) :
    ∀ (f k : Nat), AllSat τ (Tr.path f k c) := by
  intro f
  induction f with
  | zero => intro k; exact trivial
  | succ f ih =>
    intro k
    show AllSat τ (cond (Nat.ble k 1) (.node c .nil .nil)
      (cond (Nat.beq (Nat.mod k 2) 0) (.node [] (Tr.path f (Nat.div k 2) c) .nil)
        (.node [] .nil (Tr.path f (Nat.div k 2) c))))
    cases Nat.ble k 1
    · cases Nat.beq (Nat.mod k 2) 0
      · exact ⟨fun h => absurd rfl h, trivial, ih _⟩
      · exact ⟨fun h => absurd rfl h, ih _, trivial⟩
    · exact ⟨fun _ => hc, trivial, trivial⟩

theorem ins_sound {τ : Nat → Bool} {c : List Nat} (hc : ClauseSat τ c) :
    ∀ (t : Tr) (k : Nat), AllSat τ t → AllSat τ (t.ins k c) := by
  intro t
  induction t with
  | nil => intro k _; exact path_sound hc k k
  | node v l r ihl ihr =>
    intro k ht
    show AllSat τ (cond (Nat.ble k 1) (.node c l r)
      (cond (Nat.beq (Nat.mod k 2) 0) (.node v (l.ins (Nat.div k 2) c) r) (.node v l (r.ins (Nat.div k 2) c))))
    cases Nat.ble k 1
    · cases Nat.beq (Nat.mod k 2) 0
      · exact ⟨ht.1, ht.2.1, ihr _ ht.2.2⟩
      · exact ⟨ht.1, ihl _ ht.2.1, ht.2.2⟩
    · exact ⟨fun _ => hc, ht.2.1, ht.2.2⟩

/-! ## Unit propagation -/

/-- Scan a clause under the false-literal mask `F`: `none` if two literals are not false, `some none` if all are
false, `some (some l)` if `l` is the only one that is not false (`acc` carries the one found so far). -/
def scan (F : Nat) (c : List Nat) : Option Nat → Option (Option Nat) :=
  List.rec (motive := fun _ => Option Nat → Option (Option Nat)) (fun acc => some acc)
    (fun l _ ih acc => cond (marked F l) (ih acc)
      (Option.casesOn (motive := fun _ => Option (Option Nat)) acc (ih (some l)) (fun _ => none))) c

theorem scan_sound (F : Nat) : ∀ (c : List Nat) (acc r : Option Nat), scan F c acc = some r →
    (∀ l ∈ c, marked F l = true ∨ some l = r) ∧ (acc = none ∨ acc = r) := by
  intro c
  induction c with
  | nil => intro acc r h; exact ⟨fun l hl => by simp at hl, Or.inr (Option.some.inj h)⟩
  | cons x xs ih =>
    intro acc r h
    have h' : cond (marked F x) (scan F xs acc)
      (Option.casesOn (motive := fun _ => Option (Option Nat)) acc (scan F xs (some x)) (fun _ => none)) =
        some r := h
    cases hx : marked F x
    · rw [hx] at h'
      cases acc with
      | none =>
        obtain ⟨h1, h2⟩ := ih (some x) r h'
        refine ⟨fun l hl => ?_, Or.inl rfl⟩
        simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · rcases h2 with h2 | h2
          · exact absurd h2 (by simp)
          · exact Or.inr h2
        · exact h1 l hl
      | some y => exact absurd h' (by simp)
    · rw [hx] at h'
      obtain ⟨h1, h2⟩ := ih acc r h'
      refine ⟨fun l hl => ?_, h2⟩
      simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact Or.inl hx
      · exact h1 l hl

/-- One hint: the clause `c` must be unit (continue with `k`) or falsified (success). -/
def rupC (k : Nat → Bool) (F : Nat) (c : List Nat) : Bool :=
  cond (List.isEmpty c) false
    (Option.casesOn (motive := fun _ => Bool) (scan F c none) false
      (fun r => Option.casesOn (motive := fun _ => Bool) r true (fun l => k (mark F (compl l)))))

/-- Unit propagation along the hints. -/
def rup (db : Tr) (hs : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun h _ ih F => rupC ih F (db.get h)) hs

theorem rup_sound {τ : Nat → Bool} {db : Tr} (hdb : AllSat τ db) :
    ∀ (hs : List Nat) (F : Nat), Agrees τ F → rup db hs F = true → False := by
  intro hs
  induction hs with
  | nil => intro F _ h; exact Bool.false_ne_true h
  | cons h hs ih =>
    intro F hF hr
    have hr' : rupC (rup db hs) F (db.get h) = true := hr
    unfold rupC at hr'
    cases hne : List.isEmpty (db.get h)
    · rw [hne] at hr'
      have hne' : db.get h ≠ [] := by
        intro he; rw [he] at hne; exact absurd hne (by decide)
      obtain ⟨l0, hl0, hv0⟩ := get_sound db h hdb hne'
      cases hs' : scan F (db.get h) none with
      | none => rw [hs'] at hr'; exact Bool.false_ne_true hr'
      | some r =>
        rw [hs'] at hr'
        obtain ⟨hall, -⟩ := scan_sound F _ none r hs'
        cases r with
        | none =>
          rcases hall l0 hl0 with hm | hm
          · rw [hF l0 hm] at hv0; exact absurd hv0 (by decide)
          · exact absurd hm (by simp)
        | some l =>
          apply ih (mark F (compl l)) _ hr'
          apply agrees_mark hF
          rw [litVal_compl]
          rcases hall l0 hl0 with hm | hm
          · rw [hF l0 hm] at hv0; exact absurd hv0 (by decide)
          · have : l0 = l := Option.some.inj hm
            rw [← this, hv0]; rfl
    · rw [hne] at hr'; exact Bool.false_ne_true hr'

/-- Mark every literal of `c` (they are all assumed false). -/
def markAll (c : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun F => F) (fun x _ ih F => ih (mark F x)) c

theorem agrees_markAll {τ : Nat → Bool} : ∀ (c : List Nat) (F : Nat), Agrees τ F →
    (∀ l ∈ c, litVal τ l = false) → Agrees τ (markAll c F) := by
  intro c
  induction c with
  | nil => intro F hF _; exact hF
  | cons x xs ih =>
    intro F hF hc
    exact ih (mark F x) (agrees_mark hF (hc x List.mem_cons_self)) (fun l hl => hc l (List.mem_cons_of_mem _ hl))

/-- A clause passing the RUP check is implied by the database. -/
theorem rup_clause_sound {τ : Nat → Bool} {db : Tr} (hdb : AllSat τ db) (c hs : List Nat)
    (h : rup db hs (markAll c 0) = true) : ClauseSat τ c := by
  apply Classical.byContradiction
  intro hne
  have hall : ∀ l ∈ c, litVal τ l = false := by
    intro l hl
    cases hv : litVal τ l
    · rfl
    · exact absurd ⟨l, hl, hv⟩ hne
  exact rup_sound hdb hs _ (agrees_markAll c 0 (agrees_zero τ) hall) h

/-! ## Reading the data -/

/-- `takeN n l = (the first n entries, the rest)`. -/
def takeN (n : Nat) : List Nat → List Nat × List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat × List Nat) (fun l => ([], l))
    (fun _ ih l => List.casesOn (motive := fun _ => List Nat × List Nat) l ([], [])
      (fun x xs => Prod.casesOn (motive := fun _ => List Nat × List Nat) (ih xs) (fun p q => (x :: p, q)))) n

/-- Load the clauses `i, k, l₁ … l_k` of a flat list into the trie. -/
def loadCore (f : Nat) : List Nat → Tr → Tr :=
  Nat.rec (motive := fun _ => List Nat → Tr → Tr) (fun _ db => db)
    (fun _ ih l db => List.casesOn (motive := fun _ => Tr) l db
      (fun i rest => List.casesOn (motive := fun _ => Tr) rest db
        (fun k rest' => Prod.casesOn (motive := fun _ => Tr) (takeN k rest')
          (fun c rest'' => ih rest'' (db.ins i c))))) f

/-- The clauses that `loadCore` stores. -/
def coreList (f : Nat) : List Nat → List (List Nat) :=
  Nat.rec (motive := fun _ => List Nat → List (List Nat)) (fun _ => [])
    (fun _ ih l => List.casesOn (motive := fun _ => List (List Nat)) l []
      (fun _ rest => List.casesOn (motive := fun _ => List (List Nat)) rest []
        (fun k rest' => Prod.casesOn (motive := fun _ => List (List Nat)) (takeN k rest')
          (fun c rest'' => c :: ih rest'')))) f

/-- One proof step `i, k, l₁ … l_k, m, h₁ … h_m`. -/
def stepK (ih : List Nat → Tr → Bool) (db : Tr) (i k : Nat) (c : List Nat) (rest : List Nat) : Bool :=
  List.casesOn (motive := fun _ => Bool) rest false
    (fun m rest' => Prod.casesOn (motive := fun _ => Bool) (takeN m rest')
      (fun hs rest'' => cond (rup db hs (markAll c 0)) (cond (Nat.beq k 0) true (ih rest'' (db.ins i c))) false))

/-- Run the proof steps (fuel `f`); `true` once the empty clause is derived. -/
def run (f : Nat) : List Nat → Tr → Bool :=
  Nat.rec (motive := fun _ => List Nat → Tr → Bool) (fun _ _ => false)
    (fun _ ih l db => List.casesOn (motive := fun _ => Bool) l false
      (fun i rest => List.casesOn (motive := fun _ => Bool) rest false
        (fun k rest' => Prod.casesOn (motive := fun _ => Bool) (takeN k rest')
          (fun c rest'' => stepK ih db i k c rest'')))) f

/-- The length of a list, by its recursor. -/
def len (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) l

/-- The clauses given by the core data. -/
def coreClauses (core : List Nat) : List (List Nat) := coreList (len core) core

/-- The checker. -/
def check (core steps : List Nat) : Bool := run (len steps) steps (loadCore (len core) core .nil)

/-! ## Soundness -/

theorem run_sound {τ : Nat → Bool} : ∀ (f : Nat) (steps : List Nat) (db : Tr),
    AllSat τ db → run f steps db = true → False := by
  intro f
  induction f with
  | zero => intro steps db _ h; exact Bool.false_ne_true h
  | succ f ih =>
    intro steps db hdb h
    match steps, h with
    | [], h => exact Bool.false_ne_true h
    | [_], h => exact Bool.false_ne_true h
    | i :: k :: rest, h =>
      have h' : stepK (run f) db i k (takeN k rest).1 (takeN k rest).2 = true := h
      revert h'
      generalize (takeN k rest).2 = rest2
      intro h'
      cases rest2 with
      | nil => exact Bool.false_ne_true h'
      | cons m rest' =>
        have h'' : cond (rup db (takeN m rest').1 (markAll (takeN k rest).1 0))
          (cond (Nat.beq k 0) true (run f (takeN m rest').2 (db.ins i (takeN k rest).1))) false = true := h'
        cases hrup : rup db (takeN m rest').1 (markAll (takeN k rest).1 0)
        · rw [hrup] at h''; exact Bool.false_ne_true h''
        · rw [hrup] at h''
          have hsat := rup_clause_sound hdb _ _ hrup
          cases hk : Nat.beq k 0
          · rw [hk] at h''
            exact ih _ _ (ins_sound hsat db i hdb) h''
          · have hk0 : k = 0 := Nat.eq_of_beq_eq_true hk
            subst hk0
            obtain ⟨l, hl, -⟩ := hsat
            have h0 : (takeN 0 rest).1 = [] := rfl
            rw [h0] at hl
            simp at hl

theorem loadCore_sound {τ : Nat → Bool} : ∀ (f : Nat) (core : List Nat) (db : Tr),
    AllSat τ db → (∀ c ∈ coreList f core, ClauseSat τ c) → AllSat τ (loadCore f core db) := by
  intro f
  induction f with
  | zero => intro core db hdb _; exact hdb
  | succ f ih =>
    intro core db hdb hc
    match core, hc with
    | [], _ => exact hdb
    | [_], _ => exact hdb
    | i :: k :: rest, hc =>
      have hc' : ∀ c ∈ (takeN k rest).1 :: coreList f (takeN k rest).2, ClauseSat τ c := hc
      show AllSat τ (loadCore f (takeN k rest).2 (db.ins i (takeN k rest).1))
      exact ih _ _ (ins_sound (hc' _ List.mem_cons_self) db i hdb)
        (fun c hc'' => hc' c (List.mem_cons_of_mem _ hc''))

/-- **Soundness.** If the checker accepts, no assignment satisfies all the core clauses. -/
theorem check_sound (core steps : List Nat) (h : check core steps = true) (τ : Nat → Bool) :
    ¬ ∀ c ∈ coreClauses core, ClauseSat τ c := by
  intro hc
  exact run_sound _ _ _ (loadCore_sound _ core .nil trivial hc) h


/-! ## Core clauses from a generator -/

/-- Load the clauses `g code` for the data `i, m, code₁ … code_m`. -/
def loadGen (g : List Nat → List Nat) (f : Nat) : List Nat → Tr → Tr :=
  Nat.rec (motive := fun _ => List Nat → Tr → Tr) (fun _ db => db)
    (fun _ ih l db => List.casesOn (motive := fun _ => Tr) l db
      (fun i rest => List.casesOn (motive := fun _ => Tr) rest db
        (fun m rest' => Prod.casesOn (motive := fun _ => Tr) (takeN m rest')
          (fun cd rest'' => ih rest'' (db.ins i (g cd)))))) f

/-- The checker with core clauses produced by `g`. -/
def checkG (g : List Nat → List Nat) (core steps : List Nat) : Bool :=
  run (len steps) steps (loadGen g (len core) core .nil)

theorem loadGen_sound {τ : Nat → Bool} (g : List Nat → List Nat) (hg : ∀ cd, ClauseSat τ (g cd)) :
    ∀ (f : Nat) (core : List Nat) (db : Tr), AllSat τ db → AllSat τ (loadGen g f core db) := by
  intro f
  induction f with
  | zero => intro core db hdb; exact hdb
  | succ f ih =>
    intro core db hdb
    match core with
    | [] => exact hdb
    | [_] => exact hdb
    | i :: m :: rest =>
      show AllSat τ (loadGen g f (takeN m rest).2 (db.ins i (g (takeN m rest).1)))
      exact ih _ _ (ins_sound (hg _) db i hdb)

/-- **Soundness of `checkG`.** If it accepts, no assignment satisfies every clause the generator produces. -/
theorem checkG_sound (g : List Nat → List Nat) (core steps : List Nat) (h : checkG g core steps = true)
    (τ : Nat → Bool) (hg : ∀ cd, ClauseSat τ (g cd)) : False :=
  run_sound _ _ _ (loadGen_sound g hg _ core .nil trivial) h

/-! ## Packed data -/

/-- `n` fields of 24 bits. -/
def unpackOne (n : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih v => Nat.mod v 16777216 :: ih (Nat.div v 16777216)) n

/-- Append, by the recursor. -/
def app (l m : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) m (fun x _ ih => x :: ih) l

/-- Unpack chunks of 80 fields. -/
def unpackAll (l : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) [] (fun v _ ih => app (unpackOne 80 v) ih) l

/-- The first `n` entries, by the recursor (lazy: the kernel unfolds it one cell at a time). -/
def take (n : Nat) (l : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun _ ih l => List.casesOn (motive := fun _ => List Nat) l [] (fun x xs => x :: ih xs)) n l

/-- The data: `n` fields packed into chunks. -/
def unpack (n : Nat) (cs : List Nat) : List Nat := take n (unpackAll cs)

/-! ## Implicit clause identifiers and one-number codes

The core clauses get the identifiers `1, 2, …` in order and the proof steps continue from there, so the data carry
no identifiers: a step is `k, l₁ … l_k, m, h₁ … h_m`, and the core is a list of one-number codes. -/

/-- Load `g code` for each code, under consecutive identifiers from `i`. -/
def loadI (g : Nat → List Nat) (core : List Nat) : Nat → Tr → Tr :=
  List.rec (motive := fun _ => Nat → Tr → Tr) (fun _ db => db)
    (fun cd _ ih i db => ih (Nat.succ i) (db.ins i (g cd))) core

/-- One proof step with identifier `i`. -/
def stepI (ih : List Nat → Nat → Tr → Bool) (db : Tr) (i k : Nat) (c : List Nat) (rest : List Nat) : Bool :=
  List.casesOn (motive := fun _ => Bool) rest false
    (fun m rest' => Prod.casesOn (motive := fun _ => Bool) (takeN m rest')
      (fun hs rest'' => cond (rup db hs (markAll c 0))
        (cond (Nat.beq k 0) true (ih rest'' (Nat.succ i) (db.ins i c))) false))

/-- Run the steps (fuel `f`), the next identifier being `i`. -/
def runI (f : Nat) : List Nat → Nat → Tr → Bool :=
  Nat.rec (motive := fun _ => List Nat → Nat → Tr → Bool) (fun _ _ _ => false)
    (fun _ ih l i db => List.casesOn (motive := fun _ => Bool) l false
      (fun k rest => Prod.casesOn (motive := fun _ => Bool) (takeN k rest)
        (fun c rest' => stepI ih db i k c rest'))) f

/-- The checker with implicit identifiers and one-number codes. -/
def checkI (g : Nat → List Nat) (core steps : List Nat) : Bool :=
  runI (len steps) steps (Nat.succ (len core)) (loadI g core 1 .nil)

theorem loadI_sound {τ : Nat → Bool} (g : Nat → List Nat) (hg : ∀ cd, ClauseSat τ (g cd)) :
    ∀ (core : List Nat) (i : Nat) (db : Tr), AllSat τ db → AllSat τ (loadI g core i db) := by
  intro core
  induction core with
  | nil => intro i db hdb; exact hdb
  | cons cd rest ih =>
    intro i db hdb
    exact ih (Nat.succ i) _ (ins_sound (hg cd) db i hdb)

theorem runI_sound {τ : Nat → Bool} : ∀ (f : Nat) (steps : List Nat) (i : Nat) (db : Tr),
    AllSat τ db → runI f steps i db = true → False := by
  intro f
  induction f with
  | zero => intro steps i db _ h; exact Bool.false_ne_true h
  | succ f ih =>
    intro steps i db hdb h
    match steps, h with
    | [], h => exact Bool.false_ne_true h
    | k :: rest, h =>
      have h' : stepI (runI f) db i k (takeN k rest).1 (takeN k rest).2 = true := h
      revert h'
      generalize (takeN k rest).2 = rest2
      intro h'
      cases rest2 with
      | nil => exact Bool.false_ne_true h'
      | cons m rest' =>
        have h'' : cond (rup db (takeN m rest').1 (markAll (takeN k rest).1 0))
          (cond (Nat.beq k 0) true (runI f (takeN m rest').2 (Nat.succ i) (db.ins i (takeN k rest).1)))
            false = true := h'
        cases hrup : rup db (takeN m rest').1 (markAll (takeN k rest).1 0)
        · rw [hrup] at h''; exact Bool.false_ne_true h''
        · rw [hrup] at h''
          have hsat := rup_clause_sound hdb _ _ hrup
          cases hk : Nat.beq k 0
          · rw [hk] at h''
            exact ih _ _ _ (ins_sound hsat db i hdb) h''
          · have hk0 : k = 0 := Nat.eq_of_beq_eq_true hk
            subst hk0
            obtain ⟨l, hl, -⟩ := hsat
            have h0 : (takeN 0 rest).1 = [] := rfl
            rw [h0] at hl
            simp at hl

/-- **Soundness of `checkI`.** If `checkI g core steps` accepts, no assignment satisfies every clause the
generator `g` produces. -/
theorem checkI_sound (g : Nat → List Nat) (core steps : List Nat) (h : checkI g core steps = true)
    (τ : Nat → Bool) (hg : ∀ cd, ClauseSat τ (g cd)) : False :=
  runI_sound _ _ _ _ (loadI_sound g hg core 1 .nil trivial) h

/-- `n` fields of `w` bits from one natural number (lazy). -/
def unpackW (w : Nat) (n : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih v => Nat.land v (Nat.sub (Nat.shiftLeft 1 w) 1) :: ih (Nat.shiftRight v w)) n

/-- Chunks of `per` fields of `w` bits; the first `n` fields. -/
def unpackC (w per n : Nat) (cs : List Nat) : List Nat :=
  take n (List.rec (motive := fun _ => List Nat) [] (fun v _ ih => app (unpackW w per v) ih) cs)

/-! ## Renaming structured variable names to solver variables

The generator may number variables by their meaning (sparse numbers); the solver's variables are `1, 2, …`, and
`names` lists the structured name of each. Core clauses are translated through a trie of the names (a clause with
an unknown name is dropped, which is sound). -/

theorem path_sound' {τ : Nat → Bool} {c : List Nat} (hc : c ≠ [] → ClauseSat τ c) :
    ∀ (f k : Nat), AllSat τ (Tr.path f k c) := by
  intro f
  induction f with
  | zero => intro k; exact trivial
  | succ f ih =>
    intro k
    show AllSat τ (cond (Nat.ble k 1) (.node c .nil .nil)
      (cond (Nat.beq (Nat.mod k 2) 0) (.node [] (Tr.path f (Nat.div k 2) c) .nil)
        (.node [] .nil (Tr.path f (Nat.div k 2) c))))
    cases Nat.ble k 1
    · cases Nat.beq (Nat.mod k 2) 0
      · exact ⟨fun h => absurd rfl h, trivial, ih _⟩
      · exact ⟨fun h => absurd rfl h, ih _, trivial⟩
    · exact ⟨hc, trivial, trivial⟩

theorem ins_sound' {τ : Nat → Bool} {c : List Nat} (hc : c ≠ [] → ClauseSat τ c) :
    ∀ (t : Tr) (k : Nat), AllSat τ t → AllSat τ (t.ins k c) := by
  intro t
  induction t with
  | nil => intro k _; exact path_sound' hc k k
  | node v l r ihl ihr =>
    intro k ht
    show AllSat τ (cond (Nat.ble k 1) (.node c l r)
      (cond (Nat.beq (Nat.mod k 2) 0) (.node v (l.ins (Nat.div k 2) c) r) (.node v l (r.ins (Nat.div k 2) c))))
    cases Nat.ble k 1
    · cases Nat.beq (Nat.mod k 2) 0
      · exact ⟨ht.1, ht.2.1, ihr _ ht.2.2⟩
      · exact ⟨ht.1, ihl _ ht.2.1, ht.2.2⟩
    · exact ⟨hc, ht.2.1, ht.2.2⟩

theorem loadI_sound' {τ : Nat → Bool} (g : Nat → List Nat) (hg : ∀ cd, g cd ≠ [] → ClauseSat τ (g cd)) :
    ∀ (core : List Nat) (i : Nat) (db : Tr), AllSat τ db → AllSat τ (loadI g core i db) := by
  intro core
  induction core with
  | nil => intro i db hdb; exact hdb
  | cons cd rest ih =>
    intro i db hdb
    exact ih (Nat.succ i) _ (ins_sound' (hg cd) db i hdb)

/-- Store `[s, c]` under key `s` for the `c`-th name `s`. -/
def loadNames (names : List Nat) : Nat → Tr → Tr :=
  List.rec (motive := fun _ => Nat → Tr → Tr) (fun _ db => db)
    (fun s _ ih c db => ih (Nat.succ c) (db.ins s [s, c])) names

/-- The solver variable of a structured name (`0` if unknown). -/
def lookupN (Tn : Tr) (s : Nat) : Nat :=
  List.casesOn (motive := fun _ => Nat) (Tn.get s) 0 (fun s' rest => List.casesOn (motive := fun _ => Nat) rest 0
    (fun c rest' => List.casesOn (motive := fun _ => Nat) rest' (cond (Nat.beq s' s) c 0) (fun _ _ => 0)))

/-- Translate a clause (`none` if a name is unknown). -/
def transO (Tn : Tr) (cl : List Nat) : Option (List Nat) :=
  List.rec (motive := fun _ => Option (List Nat)) (some [])
    (fun l _ ih => Option.casesOn (motive := fun _ => Option (List Nat)) ih none
      (fun r => cond (Nat.beq (lookupN Tn (Nat.div l 2)) 0) none
        (some (Nat.add (Nat.mul 2 (lookupN Tn (Nat.div l 2))) (Nat.mod l 2) :: r)))) cl

def transC (Tn : Tr) (cl : List Nat) : List Nat :=
  Option.casesOn (motive := fun _ => List Nat) (transO Tn cl) [] (fun r => r)

/-- Every stored `[s, c]` names the `c`-th entry. -/
def NamesOK (names : List Nat) : Tr → Prop
  | .nil => True
  | .node v l r => (∀ s c, v = [s, c] → 1 ≤ c ∧ names.getD (c - 1) 0 = s) ∧ NamesOK names l ∧ NamesOK names r

theorem namesOK_get (names : List Nat) : ∀ (t : Tr) (k : Nat), NamesOK names t →
    ∀ s c, t.get k = [s, c] → 1 ≤ c ∧ names.getD (c - 1) 0 = s := by
  intro t
  induction t with
  | nil => intro k _ s c h; exact absurd h (by simp [Tr.get])
  | node v l r ihl ihr =>
    intro k ht s c h
    have h' : cond (Nat.ble k 1) v (cond (Nat.beq (Nat.mod k 2) 0) (l.get (Nat.div k 2))
      (r.get (Nat.div k 2))) = [s, c] := h
    revert h'
    cases Nat.ble k 1
    · cases Nat.beq (Nat.mod k 2) 0
      · exact fun h' => ihr _ ht.2.2 s c h'
      · exact fun h' => ihl _ ht.2.1 s c h'
    · exact fun h' => ht.1 s c h'

theorem namesOK_path (names : List Nat) {v : List Nat} (hv : ∀ s c, v = [s, c] → 1 ≤ c ∧ names.getD (c - 1) 0 = s) :
    ∀ (f k : Nat), NamesOK names (Tr.path f k v) := by
  intro f
  induction f with
  | zero => intro k; exact trivial
  | succ f ih =>
    intro k
    show NamesOK names (cond (Nat.ble k 1) (.node v .nil .nil)
      (cond (Nat.beq (Nat.mod k 2) 0) (.node [] (Tr.path f (Nat.div k 2) v) .nil)
        (.node [] .nil (Tr.path f (Nat.div k 2) v))))
    cases Nat.ble k 1
    · cases Nat.beq (Nat.mod k 2) 0
      · exact ⟨fun s c h => absurd h (by simp), trivial, ih _⟩
      · exact ⟨fun s c h => absurd h (by simp), ih _, trivial⟩
    · exact ⟨hv, trivial, trivial⟩

theorem namesOK_ins (names : List Nat) {v : List Nat} (hv : ∀ s c, v = [s, c] → 1 ≤ c ∧ names.getD (c - 1) 0 = s) :
    ∀ (t : Tr) (k : Nat), NamesOK names t → NamesOK names (t.ins k v) := by
  intro t
  induction t with
  | nil => intro k _; exact namesOK_path names hv k k
  | node w l r ihl ihr =>
    intro k ht
    show NamesOK names (cond (Nat.ble k 1) (.node v l r)
      (cond (Nat.beq (Nat.mod k 2) 0) (.node w (l.ins (Nat.div k 2) v) r) (.node w l (r.ins (Nat.div k 2) v))))
    cases Nat.ble k 1
    · cases Nat.beq (Nat.mod k 2) 0
      · exact ⟨ht.1, ht.2.1, ihr _ ht.2.2⟩
      · exact ⟨ht.1, ihl _ ht.2.1, ht.2.2⟩
    · exact ⟨hv, ht.2.1, ht.2.2⟩

theorem namesOK_load (names : List Nat) : ∀ (rest : List Nat) (c : Nat) (t : Tr),
    1 ≤ c → (∀ i, i < len rest → names.getD (c - 1 + i) 0 = rest.getD i 0) →
    NamesOK names t → NamesOK names (loadNames rest c t) := by
  intro rest
  induction rest with
  | nil => intro c t _ _ ht; exact ht
  | cons x xs ih =>
    intro c t hc hrest ht
    show NamesOK names (loadNames xs (Nat.succ c) (t.ins x [x, c]))
    apply ih (Nat.succ c) _ (by omega)
    · intro i hi
      have := hrest (i + 1) (by show i + 1 < Nat.succ (len xs); omega)
      rw [show c - 1 + (i + 1) = Nat.succ c - 1 + i by omega] at this
      rw [this]
      rfl
    · apply namesOK_ins names _ t x ht
      intro s c' h
      simp only [List.cons.injEq, and_true] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hc, ?_⟩
      have := hrest 0 (by show 0 < Nat.succ (len xs); omega)
      simpa using this

theorem lookupN_sound (names : List Nat) (Tn : Tr) (hT : NamesOK names Tn) (s : Nat)
    (h : lookupN Tn s ≠ 0) : 1 ≤ lookupN Tn s ∧ names.getD (lookupN Tn s - 1) 0 = s := by
  unfold lookupN at h ⊢
  revert h
  generalize hg : Tn.get s = v
  intro h
  match v, hg, h with
  | [], _, h => exact absurd rfl h
  | [_], _, h => exact absurd rfl h
  | [_, _, _], _, h => exact absurd rfl h
  | _ :: _ :: _ :: _ :: _, _, h => exact absurd rfl h
  | [s', c], hg, h =>
    have h' : cond (Nat.beq s' s) c 0 ≠ 0 := h
    show 1 ≤ cond (Nat.beq s' s) c 0 ∧ names.getD (cond (Nat.beq s' s) c 0 - 1) 0 = s
    cases hb : Nat.beq s' s
    · rw [hb] at h'; exact absurd rfl h'
    · have hss : s' = s := Nat.eq_of_beq_eq_true hb
      obtain ⟨h1, h2⟩ := namesOK_get names Tn s hT s' c hg
      exact ⟨h1, by show names.getD (c - 1) 0 = s; rw [h2, hss]⟩

/-- The assignment of the solver variables induced by `τ` on the names. -/
def tauN (names : List Nat) (τ : Nat → Bool) (c : Nat) : Bool := τ (names.getD (c - 1) 0)

theorem transO_sound (names : List Nat) (Tn : Tr) (hT : NamesOK names Tn) (τ : Nat → Bool) :
    ∀ (cl r : List Nat), transO Tn cl = some r → ClauseSat τ cl → ClauseSat (tauN names τ) r := by
  intro cl
  induction cl with
  | nil => intro r _ h; obtain ⟨l, hl, -⟩ := h; simp at hl
  | cons l ls ih =>
    intro r hr hsat
    have hr' : Option.casesOn (motive := fun _ => Option (List Nat)) (transO Tn ls) none
      (fun r => cond (Nat.beq (lookupN Tn (Nat.div l 2)) 0) none
        (some (Nat.add (Nat.mul 2 (lookupN Tn (Nat.div l 2))) (Nat.mod l 2) :: r))) = some r := hr
    revert hr'
    cases hls : transO Tn ls with
    | none => intro h; exact absurd h (by simp)
    | some r' =>
      intro hr'
      have hr'' : cond (Nat.beq (lookupN Tn (Nat.div l 2)) 0) none
        (some (Nat.add (Nat.mul 2 (lookupN Tn (Nat.div l 2))) (Nat.mod l 2) :: r')) = some r := hr'
      cases hb : Nat.beq (lookupN Tn (Nat.div l 2)) 0
      · rw [hb] at hr''
        have hrr : r = Nat.add (Nat.mul 2 (lookupN Tn (Nat.div l 2))) (Nat.mod l 2) :: r' :=
          (Option.some.inj hr'').symm
        subst hrr
        have hne : lookupN Tn (Nat.div l 2) ≠ 0 := Nat.ne_of_beq_eq_false hb
        obtain ⟨h1, h2⟩ := lookupN_sound names Tn hT (Nat.div l 2) hne
        obtain ⟨x, hx, hxv⟩ := hsat
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · refine ⟨_, List.mem_cons_self, ?_⟩
          rw [← hxv]
          unfold litVal tauN
          generalize hc : lookupN Tn (Nat.div x 2) = c at h1 h2
          have e1 : Nat.add (Nat.mul 2 c) (Nat.mod x 2) = 2 * c + x % 2 := rfl
          rw [e1]
          have e2 : (2 * c + x % 2) / 2 = c := by omega
          have e3 : x / 2 = Nat.div x 2 := rfl
          by_cases hx2 : x % 2 = 0
          · rw [if_pos (by omega), if_pos hx2, e2, h2, e3]
          · rw [if_neg (by omega), if_neg hx2, e2, h2, e3]
        · obtain ⟨y, hy, hyv⟩ := ih r' hls ⟨x, hx, hxv⟩
          exact ⟨y, List.mem_cons_of_mem _ hy, hyv⟩
      · rw [hb] at hr''; exact absurd hr'' (by simp)

/-- The checker with renaming. -/
def checkR (g : Nat → List Nat) (names core steps : List Nat) : Bool :=
  runI (len steps) steps (Nat.succ (len core)) (loadI (fun cd => transC (loadNames names 1 .nil) (g cd)) core 1 .nil)

/-- **Soundness of `checkR`.** If `checkR g names core steps` accepts, no assignment satisfies every clause the
generator `g` produces, stated over the generator's own variable numbers (`names` only translates them to the
solver's variables). -/
theorem checkR_sound (g : Nat → List Nat) (names core steps : List Nat) (h : checkR g names core steps = true)
    (τ : Nat → Bool) (hg : ∀ cd, ClauseSat τ (g cd)) : False := by
  have hT : NamesOK names (loadNames names 1 .nil) :=
    namesOK_load names names 1 .nil (Nat.le_refl _) (fun i _ => by simp) trivial
  apply runI_sound _ _ _ _ (loadI_sound' (τ := tauN names τ) _ _ core 1 .nil trivial) h
  intro cd hne
  unfold transC at hne ⊢
  revert hne
  cases ht : transO (loadNames names 1 .nil) (g cd) with
  | none => intro hne; exact absurd rfl hne
  | some r => intro _; exact transO_sound names _ hT τ (g cd) r ht (hg cd)

/-! ## Strict construction of the tries

The kernel evaluates lazily: thousands of pending insertions nest and overflow its recursion when first forced. The
strict versions force every insertion along its path at once; they are equal to the lazy ones. -/

theorem force_eq {α : Sort _} (X : Tr) (A : Tr → α) :
    Tr.casesOn (motive := fun _ => α) X (A .nil) (fun v l r => A (.node v l r)) = A X := by
  cases X <;> rfl

def Tr.insS (t : Tr) : Nat → List Nat → Tr :=
  Tr.rec (motive := fun _ => Nat → List Nat → Tr) (fun k c => Tr.path k k c)
    (fun v l r il ir k c => cond (Nat.ble k 1) (.node c l r)
      (cond (Nat.beq (Nat.mod k 2) 0)
        (Tr.casesOn (motive := fun _ => Tr) (il (Nat.div k 2) c) (.node v .nil r)
          (fun v' l' r' => .node v (.node v' l' r') r))
        (Tr.casesOn (motive := fun _ => Tr) (ir (Nat.div k 2) c) (.node v l .nil)
          (fun v' l' r' => .node v l (.node v' l' r'))))) t

theorem insS_eq : ∀ (t : Tr) (k : Nat) (c : List Nat), t.insS k c = t.ins k c := by
  intro t
  induction t with
  | nil => intro k c; rfl
  | node v l r ihl ihr =>
    intro k c
    show cond (Nat.ble k 1) (.node c l r)
      (cond (Nat.beq (Nat.mod k 2) 0)
        (Tr.casesOn (motive := fun _ => Tr) (l.insS (Nat.div k 2) c) (.node v .nil r)
          (fun v' l' r' => .node v (.node v' l' r') r))
        (Tr.casesOn (motive := fun _ => Tr) (r.insS (Nat.div k 2) c) (.node v l .nil)
          (fun v' l' r' => .node v l (.node v' l' r')))) =
      cond (Nat.ble k 1) (.node c l r)
        (cond (Nat.beq (Nat.mod k 2) 0) (.node v (l.ins (Nat.div k 2) c) r) (.node v l (r.ins (Nat.div k 2) c)))
    rw [force_eq (l.insS (Nat.div k 2) c) (fun X => Tr.node v X r),
      force_eq (r.insS (Nat.div k 2) c) (fun X => Tr.node v l X), ihl, ihr]

def loadIS (g : Nat → List Nat) (core : List Nat) : Nat → Tr → Tr :=
  List.rec (motive := fun _ => Nat → Tr → Tr) (fun _ db => db)
    (fun cd _ ih i db => Tr.casesOn (motive := fun _ => Tr) (db.insS i (g cd)) (ih (Nat.succ i) .nil)
      (fun v l r => ih (Nat.succ i) (.node v l r))) core

theorem loadIS_eq (g : Nat → List Nat) : ∀ (core : List Nat) (i : Nat) (db : Tr), loadIS g core i db = loadI g core i db := by
  intro core
  induction core with
  | nil => intro i db; rfl
  | cons cd rest ih =>
    intro i db
    show Tr.casesOn (motive := fun _ => Tr) (db.insS i (g cd)) (loadIS g rest (Nat.succ i) .nil)
      (fun v l r => loadIS g rest (Nat.succ i) (.node v l r)) = loadI g rest (Nat.succ i) (db.ins i (g cd))
    rw [force_eq (db.insS i (g cd)) (fun X => loadIS g rest (Nat.succ i) X), insS_eq, ih]

def loadNamesS (names : List Nat) : Nat → Tr → Tr :=
  List.rec (motive := fun _ => Nat → Tr → Tr) (fun _ db => db)
    (fun s _ ih c db => Tr.casesOn (motive := fun _ => Tr) (db.insS s [s, c]) (ih (Nat.succ c) .nil)
      (fun v l r => ih (Nat.succ c) (.node v l r))) names

theorem loadNamesS_eq : ∀ (names : List Nat) (c : Nat) (db : Tr), loadNamesS names c db = loadNames names c db := by
  intro names
  induction names with
  | nil => intro c db; rfl
  | cons s rest ih =>
    intro c db
    show Tr.casesOn (motive := fun _ => Tr) (db.insS s [s, c]) (loadNamesS rest (Nat.succ c) .nil)
      (fun v l r => loadNamesS rest (Nat.succ c) (.node v l r)) = loadNames rest (Nat.succ c) (db.ins s [s, c])
    rw [force_eq (db.insS s [s, c]) (fun X => loadNamesS rest (Nat.succ c) X), insS_eq, ih]

def stepIS (ih : List Nat → Nat → Tr → Bool) (db : Tr) (i k : Nat) (c : List Nat) (rest : List Nat) : Bool :=
  List.casesOn (motive := fun _ => Bool) rest false
    (fun m rest' => Prod.casesOn (motive := fun _ => Bool) (takeN m rest')
      (fun hs rest'' => cond (rup db hs (markAll c 0))
        (cond (Nat.beq k 0) true (Tr.casesOn (motive := fun _ => Bool) (db.insS i c) (ih rest'' (Nat.succ i) .nil)
          (fun v l r => ih rest'' (Nat.succ i) (.node v l r)))) false))

def runIS (f : Nat) : List Nat → Nat → Tr → Bool :=
  Nat.rec (motive := fun _ => List Nat → Nat → Tr → Bool) (fun _ _ _ => false)
    (fun _ ih l i db => List.casesOn (motive := fun _ => Bool) l false
      (fun k rest => Prod.casesOn (motive := fun _ => Bool) (takeN k rest)
        (fun c rest' => stepIS ih db i k c rest'))) f

theorem runIS_eq : ∀ (f : Nat) (steps : List Nat) (i : Nat) (db : Tr), runIS f steps i db = runI f steps i db := by
  intro f
  induction f with
  | zero => intro steps i db; rfl
  | succ f ih =>
    intro steps i db
    cases steps with
    | nil => rfl
    | cons k rest =>
      show stepIS (runIS f) db i k (takeN k rest).1 (takeN k rest).2 = stepI (runI f) db i k (takeN k rest).1 (takeN k rest).2
      unfold stepIS stepI
      generalize (takeN k rest).2 = r2
      cases r2 with
      | nil => rfl
      | cons m rest' =>
        show cond (rup db (takeN m rest').1 (markAll (takeN k rest).1 0))
            (cond (Nat.beq k 0) true (Tr.casesOn (motive := fun _ => Bool) (db.insS i (takeN k rest).1)
              (runIS f (takeN m rest').2 (Nat.succ i) .nil)
              (fun v l r => runIS f (takeN m rest').2 (Nat.succ i) (.node v l r)))) false =
          cond (rup db (takeN m rest').1 (markAll (takeN k rest).1 0))
            (cond (Nat.beq k 0) true (runI f (takeN m rest').2 (Nat.succ i) (db.ins i (takeN k rest).1))) false
        rw [force_eq (db.insS i (takeN k rest).1) (fun X => runIS f (takeN m rest').2 (Nat.succ i) X), insS_eq, ih]

/-- The checker with renaming, strict tries. -/
def checkRS (g : Nat → List Nat) (names core steps : List Nat) : Bool :=
  runIS (len steps) steps (Nat.succ (len core)) (loadIS (fun cd => transC (loadNamesS names 1 .nil) (g cd)) core 1 .nil)

/-- **Soundness of `checkRS`**, the version of `checkR` with strict tries (equal to it by `runIS_eq`, `loadIS_eq`
and `loadNamesS_eq`): if `checkRS g names core steps` accepts, no assignment satisfies every clause the generator
`g` produces. -/
theorem checkRS_sound (g : Nat → List Nat) (names core steps : List Nat) (h : checkRS g names core steps = true)
    (τ : Nat → Bool) (hg : ∀ cd, ClauseSat τ (g cd)) : False := by
  apply checkR_sound g names core steps _ τ hg
  unfold checkRS at h
  unfold checkR
  rw [runIS_eq, loadIS_eq, loadNamesS_eq] at h
  exact h

end

end KernelLrat

