/* Strict comma-separated integer input for the current, unverified example utilities. */
#ifndef ISARRI_COEFF_INPUT_H
#define ISARRI_COEFF_INPUT_H
#include <ctype.h>
#include <stdint.h>
#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <gmp.h>

static void input_error(const char *message) {
  fprintf(stderr, "input error: %s\n", message);
  exit(2);
}

static void *input_alloc(size_t n, size_t size) {
  if (size && n > SIZE_MAX / size) input_error("allocation size overflow");
  void *p = calloc(n, size);
  if (!p && n) input_error("out of memory");
  return p;
}

static char *skip_space(char *p) {
  while (isspace((unsigned char)*p)) ++p;
  return p;
}

static int64_t parse_coeffs(char *text, mpz_t **result) {
  size_t n = 0;
  char *p = text;
  for (;;) {
    p = skip_space(p);
    if (*p == '+' || *p == '-') ++p;
    if (!isdigit((unsigned char)*p)) input_error("expected an integer coefficient");
    while (isdigit((unsigned char)*p)) ++p;
    p = skip_space(p);
    if (n == INT64_MAX) input_error("too many coefficients");
    ++n;
    if (!*p) break;
    if (*p++ != ',') input_error("coefficients must be separated by commas");
  }
  if (n < 2) input_error("the polynomial must be nonconstant");
  mpz_t *c = input_alloc(n, sizeof(*c));
  p = text;
  for (size_t i = 0; i < n; ++i) {
    p = skip_space(p);
    char *end = p;
    if (*end == '+' || *end == '-') ++end;
    while (isdigit((unsigned char)*end)) ++end;
    char saved = *end;
    *end = 0;
    mpz_init(c[i]);
    if (mpz_set_str(c[i], *p == '+' ? p + 1 : p, 10)) input_error("bad integer");
    *end = saved;
    p = skip_space(end);
    if (*p == ',') ++p;
  }
  if (!mpz_sgn(c[n-1])) input_error("the leading coefficient must be nonzero");
  *result = c;
  return (int64_t)n;
}

static long parse_positive(const char *s, const char *message) {
  char *end;
  errno = 0;
  long n = strtol(s, &end, 10);
  if (errno || !*s || *end || n <= 0) input_error(message);
  return n;
}
#endif
