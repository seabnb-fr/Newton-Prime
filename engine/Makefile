CXX ?= g++
CXXFLAGS ?= -O3 -std=c++17 -mpclmul -msse4.1
.PHONY: all verify clean
all: bulk.so
bulk.so: bulk.cpp
	$(CXX) $(CXXFLAGS) -fPIC -shared $< -lgmp -o $@
verify: bulk.so
	python3 bulk_newton.py --verify
	python3 crt2d.py
clean:
	rm -f bulk.so
