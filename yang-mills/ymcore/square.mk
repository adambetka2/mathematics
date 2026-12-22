CXX := clang++
FLAGS := -std=c++20 -O3 -mcpu=apple-m1 -fPIC -fobjc-arc -Wall -Wextra
LIB := build/libymsquare.dylib

.PHONY: all test

all: $(LIB)

$(LIB): src/ym_square_metal.mm
	mkdir -p build
	$(CXX) $(FLAGS) $< -dynamiclib -install_name @rpath/libymsquare.dylib -framework Metal -framework Foundation -o $@

test: $(LIB)
	python3 -u tests/test_square.py
