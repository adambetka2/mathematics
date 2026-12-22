#pragma once

#include <cstdint>
#include <vector>

namespace ymcore {

constexpr int kChordMax = 24;
constexpr int kChordExact = 4;
constexpr int kSurfaceBox = 8;
constexpr int kSurfaceWords = kSurfaceBox * kSurfaceBox * kSurfaceBox * kSurfaceBox * 6 / 32;

struct SurfaceTable {
    int max_area = 0;
    int64_t split = 0;
    int64_t capped = 0;
    std::vector<int32_t> area;
    std::vector<int32_t> chords;
    std::vector<int32_t> folds;
    std::vector<int32_t> orbit;
    std::vector<double> su2;
    std::vector<double> u1;
    std::vector<uint32_t> xyz;
    std::vector<uint8_t> kind;
    std::vector<uint32_t> start;
    std::vector<int32_t> owner;
    std::vector<uint32_t> first;
    std::vector<uint32_t> cut;
    std::vector<uint32_t> bits;
};

void surface_enumerate(int max_area, SurfaceTable &table);
void surface_overlap_cpu(const SurfaceTable &table, int64_t *counts);
bool surface_overlap_metal(const SurfaceTable &table, int64_t *counts);

}

extern "C" {
void *ym_surface_create(int max_area);
void ym_surface_destroy(void *handle);
void ym_surface_sizes(void *handle, int64_t *sizes);
void ym_surface_read(void *handle, int32_t *area, int32_t *chords, int32_t *folds, int32_t *orbit, double *su2, double *u1);
int ym_surface_overlap(void *handle, int metal, int64_t *counts);
}
