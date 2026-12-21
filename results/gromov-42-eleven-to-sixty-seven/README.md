# 22. G42, smooth targets

Source — [G42, smooth targets](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42)

## Target from the shortlist

**Hard.** At 11 to 67 the [moving obstruction is excluded](../../docs/geometry/nonlinear/eleven.md). Eliminate the persistent branch.

## Progress

See [results/gromov-42-smooth-targets/README.md](../gromov-42-smooth-targets/README.md) and its
verified [frontier package](../gromov-42-smooth-targets/lean/gromov/curved_nonlinear/frontier/):
- Unconditionally closes `20 → 214`, `19 → 194`, the entire `InReorder4r4Region`, and **every
  nullity-two dimension pair `(n, q)` with `n < 3(q - s_n + 3)` except `(11, 67)`** (including
  `13 → 93`, `14 → 107`, `17 → 156`).
- Proves a self-contained Noetherian Gabber Involutivity Theorem
  ([noetherian_gabber.lean](../gromov-42-smooth-targets/lean/gromov/curved_nonlinear/frontier/noetherian_gabber.lean)),
  proves unconditionally that `Ambient.I 11 67 ≠ ⊥`
  ([eleven_ambient_ne_bot.lean](../gromov-42-smooth-targets/lean/gromov/curved_nonlinear/frontier/eleven_ambient_ne_bot.lean)),
  and reduces the final `(11, 67)` case to radical involutivity (`conjecture42_iff_remaining_frontier`).
