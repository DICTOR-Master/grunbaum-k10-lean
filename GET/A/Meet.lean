module

public import GET.A.Frontier

@[expose] public section

/-!
# Faces of GET A meet properly

For two distinct faces, the exact test `meetOK` finds a normal (among the 15 `eₓ × e_y`) that separates them, and the
parameters of the first face that the separating normals force: either the faces are disjoint, or the forced
parameters leave one corner of the first face that is a corner of the second, or one side of the first face that is a
side of the second.
-/

namespace GET.A

open ZPhi GrunbaumK10 Set MeasureTheory

open scoped Pointwise

/-! ## Slab bounds of an exact parallelogram -/

/-! ## Forced parameters of a face -/

/-! ## The meeting test -/

theorem A_meet : ∀ i j : Fin 30, i ≠ j → meetOK (XA i) (XA j) = true := by decide +kernel

theorem FA_meet : ∀ i j, i ≠ j → MeetProperly (FA i) (FA j) := by
  intro i j hij
  exact meet_sound (XA_nondeg i).2.2 (A_meet i j hij)

end GET.A
