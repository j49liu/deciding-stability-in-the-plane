import Analytic
import Plane.SeriesDegree

/-! # The five classifications of Theorem 9.1 on the same Taylor decoder -/
namespace Plane.Uniform

theorem taylor_degrees : Euler.Net.Series.Classifications :=
  Euler.Net.Series.classifications nonaccumulation

end Plane.Uniform

#print axioms Plane.Uniform.taylor_degrees
