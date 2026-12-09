#!/usr/bin/env bash
# Build the SAT tools proof-compiler uses, at the versions its benchmarks were measured with, into tools/bin:
#   CaDiCaL 3.1.0       https://github.com/arminbiere/cadical    commit e4d9bd9  (MIT)          solver, writes LRAT
#   lrat-trim 0.2.1-rc3 https://github.com/arminbiere/lrat-trim  commit 4231949  (MIT)          trims LRAT proofs
#   cake_lpr            https://github.com/tanyongkiam/cake_lpr  commit 033aad5  (BSD-3-Clause) verified checker
# and the two fast LRAT readers in csrc/. Sources are cloned into tools/src; tools/ is not tracked by git.
#
# Needs git, make, a C and a C++ compiler (cake_lpr ships as assembly for x86-64 and ARMv8 only).
# Re-running skips tools that are already built; delete tools/bin/<tool> to rebuild one.
# Environment: JOBS (parallel make jobs, default 2); CADICAL_REPO, LRAT_TRIM_REPO, CAKE_LPR_REPO (other clone URLs,
# e.g. local mirrors; the commits are checked either way).
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT=$PWD
SRC=$ROOT/tools/src
BIN=$ROOT/tools/bin
JOBS=${JOBS:-2}
mkdir -p "$SRC" "$BIN"

fetch() {   # name url commit
  local d=$SRC/$1
  [ -d "$d/.git" ] || git clone --quiet "$2" "$d"
  git -C "$d" cat-file -e "$3^{commit}" 2>/dev/null || git -C "$d" fetch --quiet origin "$3"
  git -C "$d" -c advice.detachedHead=false checkout --quiet "$3"
  [ "$(git -C "$d" rev-parse HEAD)" = "$3" ] || { echo "$1: could not check out $3" >&2; exit 1; }
}

sha256check() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum -c --quiet "$@"; else shasum -a 256 -c --quiet "$@"; fi
}

if [ ! -x "$BIN/cadical" ]; then
  echo "building CaDiCaL ..."
  fetch cadical "${CADICAL_REPO:-https://github.com/arminbiere/cadical.git}" e4d9bd93af444c6575a908a24da2c4130cb2a1c7
  (cd "$SRC/cadical" && ./configure >/dev/null && make -j"$JOBS" >/dev/null)
  cp "$SRC/cadical/build/cadical" "$BIN/cadical"
fi
if [ ! -x "$BIN/lrat-trim" ]; then
  echo "building lrat-trim ..."
  fetch lrat-trim "${LRAT_TRIM_REPO:-https://github.com/arminbiere/lrat-trim.git}" 423194927df747528d5b7364806b5b77b2660c12
  (cd "$SRC/lrat-trim" && ./configure >/dev/null && make >/dev/null)
  cp "$SRC/lrat-trim/lrat-trim" "$BIN/lrat-trim"
fi
if [ ! -x "$BIN/cake_lpr" ]; then
  echo "building cake_lpr ..."
  fetch cake_lpr "${CAKE_LPR_REPO:-https://github.com/tanyongkiam/cake_lpr.git}" 033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2
  (cd "$SRC/cake_lpr" && sha256check cake_lpr.sha256 && make >/dev/null)
  cp "$SRC/cake_lpr/cake_lpr" "$BIN/cake_lpr"
fi
make -s -C csrc BIN="$BIN"

echo "CaDiCaL $("$BIN/cadical" --version), lrat-trim $("$BIN/lrat-trim" --version), cake_lpr built in $BIN"
bin/proof-compiler selftest
