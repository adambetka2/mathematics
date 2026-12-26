module

public import SmoothTargets.Statement
public import Gromov.CurvedNonlinear.Remaining.NullityTwo

@[expose] public section

set_option autoImplicit false

namespace Wave3.SmoothTargets

open Gromov.CurvedNonlinear.Frontier

theorem exclusion : Exclusion :=
  no_persistent_loss5 ⟨by decide, by decide, by decide⟩

theorem smooth_target : SmoothTarget := case42_11_67

end Wave3.SmoothTargets
