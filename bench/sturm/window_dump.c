/* window_dump.c -- B2 (2026-09-26): run the PUBLIC IsaRRI export (IsaRRI/export/isarri.ll) on
 * benchmark inputs and print every returned window, outside any timing, for an independent check.
 *
 *   window_dump <file>          file = one line of ascending comma-separated coefficients, or an
 *                               SMT-Bench .apolys file (lines "A\t<deg>\t<coeffs>"; comments skipped)
 *
 * Output per polynomial:  "P <idx> <pos_count> <neg_count> <xs0>"  then one line per stored window,
 * "+ <l> <r> <k>" (positive half: (l/2^k, r/2^k)) or "- <l> <r> <k>" (reflected: P(-x) window, i.e.
 * (-r/2^k, -l/2^k) for P). out_cap = number of coefficients, so every window is stored; parameters
 * as in the campaign (nfloor 22, hcap 32, dlt 8). "E <idx>" ends each completed record,
 * including zero-window output. Malformed input or invalid counts exit nonzero.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <gmp.h>
#include "isarri_contract.h"
#include "coeff_input.h"
#define AS_ISARRI(z) ((gmp_mpz_struct *)(z))

static void solve(long idx, char *coeffs) {
  mpz_t *c = NULL;
  int64_t len = parse_coeffs(coeffs, &c);
  gmp_mpz_struct **cp = input_alloc((size_t)len, sizeof(*cp));
  for (int64_t i = 0; i < len; ++i) cp[i] = AS_ISARRI(c[i]);
  int64_t cap = len;
  mpz_t *pl = input_alloc((size_t)cap, sizeof(mpz_t)), *pr = input_alloc((size_t)cap, sizeof(mpz_t)),
        *nl = input_alloc((size_t)cap, sizeof(mpz_t)), *nr = input_alloc((size_t)cap, sizeof(mpz_t));
  gmp_mpz_struct **plp = input_alloc((size_t)cap, sizeof(void *)), **prp = input_alloc((size_t)cap, sizeof(void *)),
                 **nlp = input_alloc((size_t)cap, sizeof(void *)), **nrp = input_alloc((size_t)cap, sizeof(void *));
  int64_t *pk = input_alloc((size_t)cap, sizeof(int64_t)), *nk = input_alloc((size_t)cap, sizeof(int64_t));
  for (int64_t i = 0; i < cap; ++i) {
    mpz_inits(pl[i], pr[i], nl[i], nr[i], NULL);
    plp[i] = AS_ISARRI(pl[i]); prp[i] = AS_ISARRI(pr[i]); nlp[i] = AS_ISARRI(nl[i]); nrp[i] = AS_ISARRI(nr[i]);
    pk[i] = nk[i] = -1;
  }
  int64_t pos = -1, neg = -1, xs0 = -1, ok = -1;
  isarri(&pos, plp, prp, pk, &neg, nlp, nrp, nk, &xs0, &ok, cap, 22, 32, 8, len, cp);
  printf("P %ld %lld %lld %lld\n", idx, (long long)pos, (long long)neg, (long long)xs0);
  if (pos < 0 || neg < 0 || pos > cap || neg > cap || (xs0 != 0 && xs0 != 1)) { input_error("invalid solver count or flag"); }
  else {
    for (int64_t i = 0; i < pos; ++i) gmp_printf("+ %Zd %Zd %lld\n", pl[i], pr[i], (long long)pk[i]);
    for (int64_t i = 0; i < neg; ++i) gmp_printf("- %Zd %Zd %lld\n", nl[i], nr[i], (long long)nk[i]);
  }
  for (int64_t i = 0; i < cap; ++i) mpz_clears(pl[i], pr[i], nl[i], nr[i], NULL);
  for (int64_t i = 0; i < len; ++i) mpz_clear(c[i]);
  free(c); free(cp); free(pl); free(pr); free(nl); free(nr); free(plp); free(prp); free(nlp); free(nrp); free(pk); free(nk);
  printf("E %ld\n", idx);
  fflush(stdout);
}

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: %s <file>\n", argv[0]); return 2; }
  FILE *f = fopen(argv[1], "r");
  if (!f) { perror(argv[1]); return 2; }
  char *line = NULL; size_t n = 0; ssize_t got; long idx = 0;
  while ((got = getline(&line, &n, f)) > 0) {
    char *row = skip_space(line);
    if (!*row || *row == '#') continue;
    if (row[0] == 'A' && row[1] == '\t') {
      char *t = strchr(row + 2, '\t');
      if (!t || strchr(t + 1, '\t')) input_error("expected A, degree and coefficients");
      *t = 0;
      long degree = parse_positive(row + 2, "invalid A-record degree");
      long actual = 0;
      for (char *q = t + 1; *q; ++q) actual += (*q == ',');
      if (degree != actual) input_error("A-record degree does not match its coefficients");
      solve(++idx, t + 1);
    } else {
      solve(++idx, row);
    }
  }
  if (ferror(f)) input_error("failed reading polynomial input");
  if (!idx) input_error("no polynomial records");
  free(line); fclose(f);
  return 0;
}
