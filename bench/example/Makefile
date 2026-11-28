GMP ?= $(shell if command -v brew >/dev/null 2>&1; then brew --prefix gmp 2>/dev/null; fi)
GMP_INC = $(if $(strip $(GMP)),-I$(GMP)/include)
GMP_LIB = $(if $(strip $(GMP)),-L$(GMP)/lib)
CC = clang
ROOT := ../..

time_one: time_one.c ../sturm/coeff_input.h $(ROOT)/export/isarri.ll $(ROOT)/runtime/lib_isabelle_llvm.c
	$(CC) -O2 -Wno-override-module -I$(ROOT)/export $(GMP_INC) time_one.c $(ROOT)/export/isarri.ll $(ROOT)/runtime/lib_isabelle_llvm.c $(GMP_LIB) -lgmp -o $@

clean:
	rm -f time_one

.PHONY: clean
