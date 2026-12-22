module

public import Gromov.CurvedNonlinear.Eleven.Statement
public import Gromov.CurvedNonlinear.Eleven.Prescribe5
public import Gromov.CurvedNonlinear.Eleven.MovingM1
public import Gromov.CurvedNonlinear.Eleven.Hidden21L
public import Gromov.CurvedNonlinear.Eleven.MovingM2Cert
public import Gromov.CurvedNonlinear.Eleven.MovingM2
public import Gromov.CurvedNonlinear.Eleven.PersistBlock

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Eleven

theorem eleven_sixty_seven_reduction :
    (¬Gromov.Curved.Case42 11 67 → Gromov.Curved.Conormal.Coisotropic.Persistent 11 67) ∧
    (¬Gromov.Curved.Case42 11 67 → ¬Gromov.Curved.Conormal.Dilation.Lift 11 67) ∧
    (Gromov.Curved.Conormal.Dilation.Lift 11 67 → Gromov.Curved.Case42 11 67) ∧
    (Gromov.Curved.Conormal.Dilation.Lift 11 67 → Gromov.CurvedNonlinear.NonlinearCase42 11 67) :=
  ⟨eleven_sixty_seven_persistent_only,
   eleven_sixty_seven_not_dilation_lift,
   case42_11_67_of_dilation_lift,
   nonlinear_case42_11_67_of_dilation_lift⟩

end Gromov.CurvedNonlinear.Eleven
end
