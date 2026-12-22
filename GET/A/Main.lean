module

public import GET.A.SphereA

@[expose] public section

/-! The assembled facts about GET A: a polyhedron of spherical type whose 30 faces are congruent golden rhombi,
every zone of 10 faces, tiling space face to face by the translates of its lattice. -/

namespace GET.A

open ZPhi GrunbaumK10 Set

open scoped Pointwise

theorem FA_distinct : ∀ i j, (FA i).carrier = (FA j).carrier → i = j := by
  intro i j h
  by_contra hij
  exact carrier_ne_of_meet (FA_golden i).1.1 (FA_meet i j hij) h

theorem FA_faceToFace : FaceToFace FA (lattice bB) := by
  intro i
  exact ⟨lat (MA i).2, lat_mem _, lat_ne_zero (MA_ok i).2.2.2, (MA i).1, FA_match i⟩

/-- GET A is a polyhedron of spherical type with the faces `FA` -/
theorem PA_spherical : IsSphericalPolyhedron PA FA where
  compact := isCompact_PA
  closure_interior := PA_closure_interior
  frontier_eq := PA_frontier
  nondegenerate := fun i => (FA_golden i).1.1
  distinct := FA_distinct
  meet := FA_meet
  sphere := PA_sphere
  not_coplanar := FA_not_coplanar

theorem PA_tiles : TilesByTranslates PA (lattice bB) := ⟨PA_cover, PA_disjoint⟩

end GET.A
