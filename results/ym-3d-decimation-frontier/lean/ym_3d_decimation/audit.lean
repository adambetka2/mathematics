import ym_3d_decimation

/-!
# Standard-Axiom Audit for `Res_ym_3d_decimation` (`β ∈ [1.40, 1.50]`)

Run via `lake env lean results/ym-3d-decimation-frontier/lean/ym_3d_decimation/audit.lean`
to verify that EVERY headline theorem uses strictly standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `Lean.trustCompiler`, zero custom axioms).
-/

#print axioms YM3DDecimation.wilsonKernel_two_step_eq_slab
#print axioms YM3DDecimation.wilsonPartitionRect_two_eq_slab_trace
#print axioms YM3DDecimation.su2_ext_field_norm_le_two
#print axioms YM3DDecimation.halfOpen3D_geometry_cert
#print axioms YM3DDecimation.halfOpen3D_layer2_vertex_cert
#print axioms YM3DDecimation.skel2D_equitable_quotient_cert
#print axioms YM3DDecimation.box3D_bfs_zero_chords
#print axioms YM3DDecimation.su2_wilson_conv_haar_exact
#print axioms YM3DDecimation.su2_wilson_conv_ratio_eq_mul
#print axioms YM3DDecimation.su2_center_negOne_char_parity
#print axioms YM3DDecimation.tilted_su2_link_variance_le_half
#print axioms YM3DDecimation.layer2_2d_skeleton_su2_vs_u1_140
#print axioms YM3DDecimation.layer2_2d_skeleton_su2_vs_u1_145
#print axioms YM3DDecimation.layer2_2d_skeleton_su2_vs_u1_150
#print axioms YM3DDecimation.u1_l4_divergence_at_140
#print axioms YM3DDecimation.u1_l4_divergence_at_145
#print axioms YM3DDecimation.u1_l4_divergence_at_150
#print axioms YM3DDecimation.abelianized_su2_global_failure_at_140
#print axioms YM3DDecimation.abelianized_su2_global_failure_at_145
#print axioms YM3DDecimation.abelianized_su2_global_failure_at_150
#print axioms YM3DDecimation.su2_vs_abelian_3d_bare_140
#print axioms YM3DDecimation.su2_vs_abelian_3d_bare_145
#print axioms YM3DDecimation.su2_vs_abelian_3d_bare_150
#print axioms YM3DDecimation.wilson_decimation_transferGap_of_cert
#print axioms YM3DDecimation.su2_3d_decimation_complete_frontier_140
#print axioms YM3DDecimation.su2_3d_decimation_complete_frontier_145
#print axioms YM3DDecimation.su2_3d_decimation_complete_frontier_150
