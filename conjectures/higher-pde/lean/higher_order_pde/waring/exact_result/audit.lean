import higher_order_pde.waring.exact_result

-- affine_line.lean
#print axioms HigherOrderPDE.Waring.Exact.Lower.maximal_support
#print axioms HigherOrderPDE.Waring.Exact.Lower.normalize_line
#print axioms HigherOrderPDE.Waring.Exact.Lower.affine_line
#print axioms HigherOrderPDE.Waring.Exact.Lower.affine_lower_bound
#print axioms HigherOrderPDE.Waring.Exact.Lower.affine_line_minimum

-- assembly.lean
#print axioms HigherOrderPDE.Waring.Exact.output_card
#print axioms HigherOrderPDE.Waring.Exact.Design.smoothX
#print axioms HigherOrderPDE.Waring.Exact.Design.smoothY
#print axioms HigherOrderPDE.Waring.Exact.Design.smooth
#print axioms HigherOrderPDE.Waring.Exact.along_deriv
#print axioms HigherOrderPDE.Waring.Exact.d_comp
#print axioms HigherOrderPDE.Waring.Exact.Design.coordinate
#print axioms HigherOrderPDE.Waring.Exact.Design.high_row
#print axioms HigherOrderPDE.Waring.Exact.Design.low_row
#print axioms HigherOrderPDE.Waring.Exact.Design.mixed
#print axioms HigherOrderPDE.Waring.Exact.Design.slot

-- cancellation.lean
#print axioms HigherOrderPDE.Waring.Exact.design_exists
#print axioms HigherOrderPDE.Waring.Exact.normal_exact
#print axioms HigherOrderPDE.Waring.Exact.highX_partial
#print axioms HigherOrderPDE.Waring.Exact.exp_partial
#print axioms HigherOrderPDE.Waring.Exact.highX_mixed
#print axioms HigherOrderPDE.Waring.Exact.Design.compensate_apply
#print axioms HigherOrderPDE.Waring.Exact.Design.cancel

-- frame.lean
#print axioms HigherOrderPDE.Waring.Exact.frame_exists
#print axioms HigherOrderPDE.Waring.Exact.covector_apply
#print axioms HigherOrderPDE.Waring.Exact.d_covector
#print axioms HigherOrderPDE.Waring.Exact.tensor_product
#print axioms HigherOrderPDE.Waring.Exact.Frame.reconstruct
#print axioms HigherOrderPDE.Waring.Exact.Frame.left

-- injective.lean
#print axioms HigherOrderPDE.Waring.Exact.Lower.test_apply
#print axioms HigherOrderPDE.Waring.Exact.Lower.power_smooth
#print axioms HigherOrderPDE.Waring.Exact.Lower.power_deriv
#print axioms HigherOrderPDE.Waring.Exact.Lower.power_zero
#print axioms HigherOrderPDE.Waring.Exact.Lower.Induces.moving
#print axioms HigherOrderPDE.Waring.Exact.Lower.Induces.vertical
#print axioms HigherOrderPDE.Waring.Exact.Lower.Induces.vertical_kernel
#print axioms HigherOrderPDE.Waring.Exact.Lower.Induces.immersion

-- isotropic.lean
#print axioms HigherOrderPDE.Waring.Exact.Lower.active
#print axioms HigherOrderPDE.Waring.Exact.Lower.null_gradient
#print axioms HigherOrderPDE.Waring.Exact.Lower.null_hessian
#print axioms HigherOrderPDE.Waring.Exact.Lower.sign_bound
#print axioms HigherOrderPDE.Waring.Exact.Lower.isotropic_bound
#print axioms HigherOrderPDE.Waring.Exact.Lower.Induces.lower_bound
#print axioms HigherOrderPDE.Waring.Exact.Lower.section_lower_bound

-- lift.lean
#print axioms HigherOrderPDE.Waring.Exact.realize_reg
#print axioms HigherOrderPDE.Waring.Exact.adjust_reg
#print axioms HigherOrderPDE.Waring.Exact.realize_diff
#print axioms HigherOrderPDE.Waring.Exact.adjust_diff
#print axioms HigherOrderPDE.Waring.Exact.projection_derivative
#print axioms HigherOrderPDE.Waring.Exact.affine_line
#print axioms HigherOrderPDE.Waring.Exact.vanishing
#print axioms HigherOrderPDE.Waring.Exact.derivative_PhiP
#print axioms HigherOrderPDE.Waring.Exact.add_symmetric
#print axioms HigherOrderPDE.Waring.Exact.simultaneous
#print axioms HigherOrderPDE.Waring.Exact.relative_odd

-- packet.lean
#print axioms HigherOrderPDE.Waring.Exact.node_injective
#print axioms HigherOrderPDE.Waring.Exact.reflected
#print axioms HigherOrderPDE.Waring.Exact.moment_onto
#print axioms HigherOrderPDE.Waring.Exact.reflected_sum
#print axioms HigherOrderPDE.Waring.Exact.moments
#print axioms HigherOrderPDE.Waring.Exact.packet_exists
#print axioms HigherOrderPDE.Waring.Exact.Packet.product
#print axioms HigherOrderPDE.Waring.Exact.Packet.read

-- rank.lean
#print axioms HigherOrderPDE.Waring.Exact.Lower.blocks_pair
#print axioms HigherOrderPDE.Waring.Exact.Lower.LineIdentity.rank_step
#print axioms HigherOrderPDE.Waring.Exact.Lower.LineIdentity.rank
#print axioms HigherOrderPDE.Waring.Exact.Lower.LineIdentity.bound

-- tautological.lean
#print axioms HigherOrderPDE.Waring.Exact.Lower.full_sym
#print axioms HigherOrderPDE.Waring.Exact.Lower.lin_apply
#print axioms HigherOrderPDE.Waring.Exact.Lower.eval_phi
#print axioms HigherOrderPDE.Waring.Exact.Lower.taut_pure
#print axioms HigherOrderPDE.Waring.Exact.Lower.taut_separates
#print axioms HigherOrderPDE.Waring.Exact.Lower.restrict_reg
#print axioms HigherOrderPDE.Waring.Exact.Lower.graph_direction
#print axioms HigherOrderPDE.Waring.Exact.Lower.induces_of_section

-- universal.lean
#print axioms HigherOrderPDE.Waring.Exact.signed_sym
#print axioms HigherOrderPDE.Waring.Exact.Design.graph_smooth
#print axioms HigherOrderPDE.Waring.Exact.Design.affine
#print axioms HigherOrderPDE.Waring.Exact.Design.coordinate_eq
#print axioms HigherOrderPDE.Waring.Exact.Design.signed_exact
#print axioms HigherOrderPDE.Waring.Exact.Design.odd_exact
#print axioms HigherOrderPDE.Waring.Exact.Design.readRow_graph
#print axioms HigherOrderPDE.Waring.Exact.Design.projection
#print axioms HigherOrderPDE.Waring.Exact.universal_odd
#print axioms HigherOrderPDE.Waring.Exact.universal_signed

-- weighted.lean
#print axioms HigherOrderPDE.Waring.Exact.Lower.LineIdentity.shift
#print axioms HigherOrderPDE.Waring.Exact.Lower.LineIdentity.zero
#print axioms HigherOrderPDE.Waring.Exact.Lower.LineIdentity.first
#print axioms HigherOrderPDE.Waring.Exact.Lower.LineIdentity.one
#print axioms HigherOrderPDE.Waring.Exact.Lower.LineIdentity.two
