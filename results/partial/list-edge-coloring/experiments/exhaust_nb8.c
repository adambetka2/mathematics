#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

// Exhaustive search over ALL 3-list assignments from C=4 colors on a cubic graph G (m=12 edges)
// checking BOTH:
//   (1) Direct #343 counterexample: NO proper L-edge-coloring exists!
//   (2) 2-pole forcing: cutting edge 0, L on remaining 11 edges forbids all 6 off-diag + (0,0) [7/9 pairs]!
// For C=4, each edge e has 4 possible 3-lists: omit color d_e in {0, 1, 2, 3}!
// Fixing edge 0 to omit color 3 (list {0,1,2}) leaves 4^11 = 4,194,304 assignments!
// Using fast bitmask proper-coloring check (or precomputed proper 4-edge-colorings? Wait: even faster —
// recursively branch on edge 1..11, keeping track of whether ANY proper 4-edge-coloring survives!).

// Wait: let's test the EXACT edges of nb_cub(8)#3 (n=8, m=12, non-bipartite, non-planar, Class 1, AT=0!)
// First let's dump nb_cub(8)#3's edges from Python and test BOTH nb_cub(8)#3 AND all non-bipartite
// 6-vertex 4-regular multigraphs!
