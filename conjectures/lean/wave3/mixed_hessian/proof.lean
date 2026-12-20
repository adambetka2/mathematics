module
public import wave3.mixed_hessian.reduction
public import wave3.mixed_hessian.search_proof

@[expose] public section
namespace Wave3.MixedHessian
theorem cross_free_three : ThreeByThree := sufficient leading_det
end Wave3.MixedHessian
