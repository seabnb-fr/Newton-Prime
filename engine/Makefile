CXX ?= g++
UNAME_S := $(shell uname -s)
UNAME_M := $(shell uname -m)
ifeq ($(UNAME_M),x86_64)
ARCHFLAGS ?= -mpclmul -msse4.1
else ifeq ($(UNAME_S)-$(UNAME_M),Darwin-arm64)
ARCHFLAGS ?=
else ifneq ($(filter aarch64 arm64,$(UNAME_M)),)
ARCHFLAGS ?= -march=armv8-a+crypto
else
ARCHFLAGS ?=
endif
CXXFLAGS ?= -O3 -std=c++17 $(ARCHFLAGS)
ifeq ($(UNAME_S),Darwin)
GMP_PREFIX ?= $(shell brew --prefix gmp 2>/dev/null)
endif
ifneq ($(GMP_PREFIX),)
GMPFLAGS ?= -I$(GMP_PREFIX)/include -L$(GMP_PREFIX)/lib
endif
.PHONY: all verify clean
all: bulk.so
bulk.so: bulk.cpp
	$(CXX) $(CXXFLAGS) $(GMPFLAGS) -fPIC -shared $< -lgmp -o $@
verify: bulk.so
	python3 bulk_newton.py --verify
	python3 crt2d.py
clean:
	rm -f bulk.so
