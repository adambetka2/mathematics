#!/usr/bin/env python3
"""Verify all extremal matroid h-vectors in matroid_hvecs.txt with EXACT Z3 pure O-sequence solver."""
import sys
import time
from pure_o_check import is_pure_o_sequence_z3, is_log_concave, is_flawless, is_o_sequence

def main():
    path = ".scratch/alg_comb_exp/matroid_hvecs.txt"
    rows = []
    with open(path) as f:
        for line in f:
            parts = line.strip().split()
            if len(parts) != 2:
                continue
            tag = parts[0]
            h = tuple(int(x) for x in parts[1].split(","))
            rows.append((tag, h))
    print(f"Loaded {len(rows)} distinct extremal matroid h-vectors for EXACT Z3 Pure O-sequence check.")
    t0 = time.time()
    n_pure = 0
    n_nonpure = 0
    n_unknown = 0
    for idx, (tag, h) in enumerate(rows[:300]):
        ok, wit = is_pure_o_sequence_z3(h, timeout_ms=4000)
        if ok is True:
            n_pure += 1
        elif ok is False:
            n_nonpure += 1
            print(f"\n!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!")
            print(f"!!! STANLEY PURE O-SEQUENCE COUNTEREXAMPLE FOUND !!!")
            print(f"tag={tag}, h={h}, O-seq={is_o_sequence(h)}, LC={is_log_concave(h)}, flawless={is_flawless(h)}")
            print(f"!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n")
            sys.stdout.flush()
        else:
            n_unknown += 1
            if n_unknown <= 15:
                print(f"  [unknown/{wit}] #{idx} tag={tag} h={h}")
        if (idx + 1) % 50 == 0:
            print(f"  Progress: {idx+1}/{min(len(rows),300)} | pure={n_pure} nonpure={n_nonpure} unknown={n_unknown} ({time.time()-t0:.1f}s)")
            sys.stdout.flush()
    print(f"DONE: checked {min(len(rows),300)} top extremal h-vectors: pure={n_pure}, nonpure={n_nonpure}, unknown={n_unknown} in {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
