module

public import GET.A.Faces

@[expose] public section

/-!
# The solid GET A in `Space`

`PA` is the union of the 16 golden rhombohedra `cellSet (CA i)`. This module proves the generic facts used for the
solid: cells as sets, slab bounds of a cell along an exact normal, thin sets (inside finitely many planes) are null and
have empty interior, `PA` is compact and the closure of its interior.
-/

namespace GET.A

open ZPhi GrunbaumK10 Set MeasureTheory

open scoped Pointwise

/-! ## Sign tests -/

/-! ## Cells -/

/-! ## Slab bounds of a cell along an exact normal -/

/-! ## Thin sets -/

end GET.A
