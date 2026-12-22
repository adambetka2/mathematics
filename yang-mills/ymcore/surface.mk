CXX := clang++
FLAGS := -std=c++20 -O3 -mcpu=apple-m1 -fPIC -Wall -Wextra -Iinclude
LIB := build/libymsurface.dylib

.PHONY: all test

all: $(LIB)

build/ym_surface.o: src/ym_surface.cpp include/ymcore/ym_surface.hpp include/ymcore/ym_pool.hpp
	$(CXX) $(FLAGS) -c $< -o $@

build/ym_surface_metal.o: src/ym_surface_metal.mm include/ymcore/ym_surface.hpp
	$(CXX) $(FLAGS) -fobjc-arc -c $< -o $@

$(LIB): build/ym_surface.o build/ym_surface_metal.o
	$(CXX) $^ -dynamiclib -install_name @rpath/libymsurface.dylib -Lbuild -lymcore -Wl,-rpath,@loader_path -framework Metal -framework Foundation -o $@

test: $(LIB)
	python3 -u tests/test_surface.py
