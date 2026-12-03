import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import BsdProject.Curves

namespace BsdProject

theorem E389_nonsingular_m1_1 : E389.toAffine.Nonsingular (-1) 1 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  constructor
  · rw [WeierstrassCurve.Affine.equation_iff]
    norm_num [E389]
  · norm_num [E389]

end BsdProject
