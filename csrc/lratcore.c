/* lratcore: hint uses of every original clause in a binary LRAT proof (proof-compiler).
   usage: lratcore NCLAUSES PROOF.lrat > uses.tsv   (lines: clause_id <TAB> uses, only used clauses) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static FILE *f; static unsigned char buf[1 << 20]; static size_t bl = 0, bp = 0;
static int getb(void) { if (bp == bl) { bl = fread(buf, 1, sizeof buf, f); bp = 0; if (!bl) return -1; } return buf[bp++]; }
static uint64_t rd(void) { uint64_t x = 0; int s = 0, b; do { b = getb(); if (b < 0) exit(2); x |= (uint64_t)(b & 0x7f) << s; s += 7; } while (b & 0x80); return x; }
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: lratcore NCLAUSES PROOF\n"); return 1; }
  uint64_t nc = strtoull(argv[1], 0, 10); f = fopen(argv[2], "rb"); if (!f) { perror("open"); return 1; }
  uint64_t *u = calloc(nc + 1, 8); int c;
  while ((c = getb()) >= 0) {
    if (c == 'a') { rd(); while (rd()) {} uint64_t v; while ((v = rd())) { uint64_t h = v >> 1; if (h <= nc) u[h]++; } }
    else if (c == 'd') { while (rd()) {} } else return 3;
  }
  for (uint64_t i = 1; i <= nc; i++) if (u[i]) printf("%llu\t%llu\n", (unsigned long long)i, (unsigned long long)u[i]);
  return 0;
}
