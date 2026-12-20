# Stripped OpenAI 4D Continuum Core, Odd-Mesh Calibration & Calibration-to-Spectrum Formalization

> **Companion to:** [quantum-rigidity.md](../quantum-rigidity.md), [thermal-calibration.md](../wightman/thermal-calibration.md), [calibration-to-spectrum.md](../wightman/calibration-to-spectrum.md)
> **Lean 4 formalizations:**
> - [stripped_continuum_core.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/stripped_continuum_core.lean) (**10 audited roots**, zero warnings, zero escapes)
> - [continuum_spectrum_bridge.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/continuum_spectrum_bridge.lean) (**9 audited roots**, zero warnings, zero escapes)
> - [openai_continuum_adapter.lean](../../../ym/lean/wightman/openai_continuum_adapter.lean) + [checks/openai_continuum.sh](../../../checks/openai_continuum.sh) (**5 audited roots**, verified directly against OpenAI's pinned, unmodified upstream `Geometry.lean`, `Wightman.lean`, and `WilsonLattice.lean` across all 4 kernels including `--paranoid`!)

---

## 1. Scope of the interface check

The [external existence project](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317) supplies a candidate continuum input. The [adapter](../../../ym/lean/wightman/openai_continuum_adapter.lean) checks compatibility with three pinned interface files. It takes a Wightman theory and proofs of the relevant axioms as arguments. The full phase interface needs additional signature, mixture and convergence data. The check neither replays the external existence proof nor identifies its lattice insertions with the local thermal model.

---

## 2. Universal Faithful-Matrix Action Bounds & Odd-Mesh `1900 / 96` Reserve

Formalizing [thermal-calibration.md](../wightman/thermal-calibration.md) §§1–2 in [stripped_continuum_core.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/stripped_continuum_core.lean):

1. **Exact Faithful Unitary Wilson Identity (`unitary_wilson_eq_hs_defect`, `openai_wilson_plaquette_faithful_bounds`):**
   For every compact matrix `g : YangMills.GaugeGroup` of matrix dimension $d = g.n + 1$, every unitary $U \in U(d)$, and every $X \in \mathfrak{u}(d)$ ($X^\dagger = -X$):
   $$f(U) := 1 - \frac{\operatorname{Re}\operatorname{Tr} U}{d} = \frac{\|U - I\|_{\mathrm{HS}}^2}{2d} \ge 0,$$
   $$\|U X U^\dagger - X\|_{\mathrm{HS}}^2 \le 8d\, f(U)\,\|X\|_{\mathrm{HS}}^2, \qquad f(\exp X) \le \frac{\|X\|_{\mathrm{HS}}^2}{2d}.$$
   This allows estimates for the faithful action itself. It gives no phase-transition bound.
2. **Tighter `1900 / 96` Inverse-Purity & Odd-Mesh Reserve (`pressure_threshold_1900`, `openai_mesh_rates_1900`, `openai_mesh_reserve_all_multiples`):**
   From $P_t(b) = 81 \log Z_{2t}(b) - \log Z_{6t}(b) \le 0.00151$ at any $t \ge 2000$:
   - $\mathrm{excess}_t = e^{X_t} - 1 \le 1/1900$;
   - Every excited transfer ratio on any larger cube $n \ge 3t$ obeys $r_i \le (96/1900)^{1/t}$ and $\sum_{i>0} r_i^n \le \frac{1}{96}(96/1900)^{n/t}$;
   - At the **same coupling** $b$, for **every** $s \ge 3t$ divisible by $3$ (covering OpenAI's actual odd-factor cutoff calendar $D_{N+1} = L_N D_N$, without requiring powers of $3$), $P_s(b) \le 1/2000$.
3. **Exact Signed Finite-Size Integral (`openai_signed_pressure_integral`):**
   Given the pressure derivative, integrability and $P_t(0)=0$, the fundamental theorem of calculus gives $P_t(b) = 486 L^4 \int_0^b (u_L(x) - u_{3L}(x))\,dx$.

---

## 3. Conditional spectral results

[continuum_spectrum_bridge.lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/continuum_spectrum_bridge.lean) proves several implications used in [calibration-to-spectrum.md](../wightman/calibration-to-spectrum.md). The analytic passage from lattice insertions to Wightman words remains a paper argument. The [sparse pressure route](../wightman/sparse-pressure.md) gives a separate sufficient matching condition.

1. **Exact Periodic Trace-to-Ground-State Extraction (`periodic_trace_ground_state_bound`):**
   For any summable excited transfer spectrum $0 \le r_i \le 1$ with $\epsilon = \sum_i r_i^n$, $Z_* = 1 + \epsilon$, $2l \le n$, and slab diagonal entries $h_0, h_i \in \mathbb{C}$, via the exact identity $Z_*^2\big(\epsilon(G - |F|^2) - |F - h_0|^2\big) = (1 + \epsilon)(\epsilon B - |A|^2) \ge 0$:
   $$|F - h_0|^2 \le \epsilon\,(G - |F|^2) \le \epsilon\,G.$$
2. **Unique Observable Vacuum Phase (`unique_vacuum_phase_of_clustering`, `unique_vacuum_phase_of_exp_clustering`):**
   Exponential word train clustering $\big|S(\Theta W, \tau_j W) - |S(W)|^2\big| \le M e^{-\delta(j - w_0)}$ forces $\int |S_\alpha(W) - S(W)|^2\,d\nu(\alpha) = 0$, hence $S_\alpha(W) = S(W)$ for every character $\alpha$ and **`Subsingleton Character`** on that refinement, conditional on clustering and the phase hypotheses.
3. **Spectral Strip Exclusion (`compact_laplace_support_kills_strip`, `open_strip_null_of_compact_test`, `spectral_proj_zero_of_cyclic_null`):**
   Either compact Laplace support on $K_\delta = [0, e^{-\delta}] \cup \{1\}$ or nonnegative bump annihilation covering $(0, \delta)$ kills every cyclic diagonal energy measure on $(0, \delta)$ and hence the full spectral projection $E_H((0, \delta)) = 0$.
4. **Conditional Nontriviality & Sharp Finite Mass Edge (`openai_nontrivial_of_centered_trace`, `sharp_finite_mass_of_stripped_gap`):**
   Given W0, W1, faithfulness and a nonzero centered label, one obtains positive-energy spectral weight. A separate excluded interval $(0,\delta)$ with $\delta>0$ then yields a finite sharp edge $m\ge\delta$.
5. **Wightman adapter**. The calibration theorem takes exponential clustering and a Laplace representation whose measure already vanishes on $(e^{-\delta},1)$. The reciprocal theorem requires a uniform lower edge from the flexibility budgets over words. Neither derives its hypotheses from the Wilson dynamics.
