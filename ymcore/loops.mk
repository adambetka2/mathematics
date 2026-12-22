CXX := clang++
FLAGS := -std=c++20 -O3 -mcpu=apple-m1 -fPIC -fobjc-arc -Wall -Wextra
LIB := build/libymloops.dylib

.PHONY: all test

all: $(LIB)

$(LIB): src/ym_loops_metal.mm
	mkdir -p build
	$(CXX) $(FLAGS) $< -dynamiclib -install_name @rpath/libymloops.dylib -framework Metal -framework Foundation -o $@

test: $(LIB)
	python3 -u tests/test_loops.py
