module

public import GET.A.SphereData

@[expose] public section

/-!
# The frontier of GET A is homeomorphic to the sphere

`sphere_of_radial`: if a compact set `K` contains a point `c` not on its frontier, and two frontier points on the same
ray from `c` are equal, then radial projection from `c` is a homeomorphism from the frontier onto the unit sphere.
For GET A, `c` is the centre `c₀ = (0, φ, 1 + φ)`; the injectivity on rays comes from the face planes (one face) and
from the cone-separation certificates `SPA` (two faces).
-/

namespace GET.A

open ZPhi GrunbaumK10 Set MeasureTheory

open scoped Pointwise

/-! ## Radial projection -/

end GET.A
