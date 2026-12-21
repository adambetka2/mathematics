# ymcore — High-Performance Rigorous Compute & Certification Engine for 4D Yang–Mills
# Target: Apple Silicon (arm64 NEON + Accelerate AMX + Metal GPU + GMP/MPFR)

CXX      := clang++
CC       := clang
HOMEBREW := /opt/homebrew/opt

GMP_INC  := $(HOMEBREW)/gmp/include
GMP_LIB  := $(HOMEBREW)/gmp/lib
MPFR_INC := $(HOMEBREW)/mpfr/include
MPFR_LIB := $(HOMEBREW)/mpfr/lib

COMMON_INC := -Iinclude -I$(GMP_INC) -I$(MPFR_INC)

# Standard fast C++20 flags (no -ffast-math to keep IEEE-754 predictability)
CXXFLAGS := -std=c++20 -O3 -mcpu=apple-m1 -fPIC -Wall -Wextra -Wno-unused-parameter \
            -fno-math-errno $(COMMON_INC)

# STRICT directed-rounding C11 translation unit:
# -ffp-contract=off & -frounding-math ensure FPCR FE_UPWARD/FE_DOWNWARD is honored
# on scalar AND ARM64 NEON vector instructions with zero FMA contraction.
DIRECTED_CFLAGS := -std=c11 -O3 -mcpu=apple-m1 -fPIC -Wall -Wextra -Wno-unused-parameter \
                   -ffp-contract=off -frounding-math -fno-fast-math -fno-associative-math \
                   $(COMMON_INC)

OBJCXXFLAGS := -std=c++20 -O3 -mcpu=apple-m1 -fPIC -ObjC++ -fobjc-arc -Wall -Wextra \
               -Wno-unused-parameter $(COMMON_INC)

LDFLAGS := -dynamiclib -install_name @rpath/libymcore.dylib \
           -L$(MPFR_LIB) -L$(GMP_LIB) -Wl,-rpath,$(MPFR_LIB) -Wl,-rpath,$(GMP_LIB) \
           -lmpfr -lgmp -lm -lpthread \
           -framework Accelerate -framework Metal -framework Foundation

BUILD_DIR := build
LIB       := $(BUILD_DIR)/libymcore.dylib

CPP_SRCS := src/ym_pool.cpp \
            src/ym_rigor.cpp \
            src/ym_symgraph.cpp \
            src/ym_transfer.cpp \
            src/ym_reptheory.cpp \
            src/ym_lattice.cpp \
            src/ym_spectral.cpp \
            src/ym_slab.cpp \
            src/ym_api.cpp

C_DIR_SRCS := src/ym_directed_cpu.c
MM_SRCS    := src/ym_transfer_metal.mm src/ym_lattice_metal.mm

OBJS := $(patsubst src/%.cpp,$(BUILD_DIR)/%.o,$(CPP_SRCS)) \
        $(patsubst src/%.c,$(BUILD_DIR)/%.o,$(C_DIR_SRCS)) \
        $(patsubst src/%.mm,$(BUILD_DIR)/%.o,$(MM_SRCS))

.PHONY: all clean test test-py

all: $(LIB)

$(BUILD_DIR):
	mkdir -p $(BUILD_DIR)

$(BUILD_DIR)/%.o: src/%.cpp include/ymcore/*.h include/ymcore/*.hpp | $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) -c $< -o $@

$(BUILD_DIR)/ym_directed_cpu.o: src/ym_directed_cpu.c include/ymcore/*.h | $(BUILD_DIR)
	$(CC) $(DIRECTED_CFLAGS) -c $< -o $@

$(BUILD_DIR)/%.o: src/%.mm include/ymcore/*.h include/ymcore/*.hpp | $(BUILD_DIR)
	$(CXX) $(OBJCXXFLAGS) -c $< -o $@

$(LIB): $(OBJS)
	$(CXX) $(OBJS) $(LDFLAGS) -o $@

$(BUILD_DIR)/test_rigor: tests/test_rigor.cpp $(LIB)
	$(CXX) $(CXXFLAGS) tests/test_rigor.cpp -L$(BUILD_DIR) -Wl,-rpath,@loader_path -lymcore -o $@

test: $(BUILD_DIR)/test_rigor
	./$(BUILD_DIR)/test_rigor

test-py: $(LIB)
	python3 -u tests/test_ymcore.py

clean:
	rm -rf $(BUILD_DIR)
