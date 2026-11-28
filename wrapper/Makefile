GMP ?= $(shell if command -v brew >/dev/null 2>&1; then brew --prefix gmp 2>/dev/null; fi)
GMP_INC = $(if $(strip $(GMP)),-I$(GMP)/include)
GMP_LIB = $(if $(strip $(GMP)),-L$(GMP)/lib)
CC = clang
ROOT := ..
CFLAGS = -O2 -I$(ROOT)/export $(GMP_INC)

test_isarri_simple: test_isarri_simple.c isarri_simple.c isarri_simple.h $(ROOT)/export/isarri.ll $(ROOT)/runtime/lib_isabelle_llvm.c
	$(CC) $(CFLAGS) -Wno-override-module test_isarri_simple.c isarri_simple.c $(ROOT)/export/isarri.ll $(ROOT)/runtime/lib_isabelle_llvm.c $(GMP_LIB) -lgmp -lpthread -o $@

test: test_isarri_simple
	./test_isarri_simple

clean:
	rm -f test_isarri_simple

.PHONY: test clean
