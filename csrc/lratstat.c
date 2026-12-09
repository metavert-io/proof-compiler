/* lratstat: fast statistics of a binary LRAT proof (proof-compiler): additions, hints, literals, deletions,
   bytes of additions, and the number of distinct original clauses used as hints (core), given the CNF's clause count.
   usage: lratstat NCLAUSES PROOF.lrat   (binary LRAT only: 'a' id lits.. 0 hints.. 0 ; 'd' ids.. 0, varints) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static FILE *f; static unsigned char buf[1 << 20]; static size_t bl = 0, bp = 0; static uint64_t pos = 0;
static int getb(void) { if (bp == bl) { bl = fread(buf, 1, sizeof buf, f); bp = 0; if (!bl) return -1; } pos++; return buf[bp++]; }
static uint64_t rd(void) { uint64_t x = 0; int s = 0, b; do { b = getb(); if (b < 0) { fprintf(stderr, "eof\n"); exit(2); } x |= (uint64_t)(b & 0x7f) << s; s += 7; } while (b & 0x80); return x; }
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: lratstat NCLAUSES PROOF\n"); return 1; }
  uint64_t nc = strtoull(argv[1], 0, 10); f = fopen(argv[2], "rb"); if (!f) { perror("open"); return 1; }
  unsigned char *core = calloc(nc + 1, 1); uint64_t adds = 0, hints = 0, lits = 0, dels = 0, ab = 0, ncore = 0; int c;
  while ((c = getb()) >= 0) {
    uint64_t st = pos - 1;
    if (c == 'a') { adds++; rd(); uint64_t v; while ((v = rd())) lits++; while ((v = rd())) { hints++; uint64_t h = v >> 1; if (h <= nc && !core[h]) { core[h] = 1; ncore++; } } ab += pos - st; }
    else if (c == 'd') { while (rd()) dels++; }
    else { fprintf(stderr, "bad byte %d at %llu\n", c, (unsigned long long)st); return 2; }
  }
  printf("{\"adds\": %llu, \"hints\": %llu, \"lits\": %llu, \"deleted_ids\": %llu, \"add_bytes\": %llu, \"raw_bytes\": %llu, \"core\": %llu}\n",
    (unsigned long long)adds, (unsigned long long)hints, (unsigned long long)lits, (unsigned long long)dels, (unsigned long long)ab, (unsigned long long)pos, (unsigned long long)ncore);
  return 0;
}
