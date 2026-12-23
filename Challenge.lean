module

public import Mathlib

@[expose] public section

/-!
# Grünbaum's zone question at k = 10

**Informal statement.** There is a polyhedron `P` in Euclidean 3-space with these properties.

* `P` is a polyhedron of spherical type in Grünbaum's sense (2010, author's version, p. 11): its surface is homeomorphic to a sphere and
  adjacent faces are not coplanar. Here `P` is the solid: a compact set equal to the closure of its interior, whose
  frontier is the union of its 30 parallelogram faces; the 30 faces are distinct, and two faces meet in a common side,
  a common corner, or not at all.
* `P` is rhombic and monohedral: every face is a rhombus, any two faces are congruent, and the diagonals of every face
  are in the golden ratio.
* Every zone of `P` has exactly 10 faces. A zone is a belt: start from a face and one of its side directions `w`, and
  pass repeatedly to the face across a side parallel to `w`; the zone is the set of faces reached. The statement also
  says that each belt is the set of all faces with a side parallel to `w`. Two calibration theorems check this
  definition on known solids: it gives 4 for the cube and 6 for the rhombic dodecahedron.
* `P` is a parallelohedron: its translates by the vectors of a lattice cover space and have pairwise disjoint
  interiors. The tiling is moreover face to face, in the per-face sense of `FaceToFace`: every face of `P` is also a
  face of a translate of `P` by a non-zero lattice vector.

This gives an example for `k = 10` for the question of B. Grünbaum, "The Bilinski dodecahedron, and assorted
parallelohedra, zonohedra, monohedra, isozonohedra and otherhedra", *Math. Intelligencer* 32(4) (2010) 5–15: "Given an
even integer k ≥ 4, is there a rhombic monohedral parallelohedron such that every zone has exactly k faces?" Grünbaum
defines a parallelohedron as a polyhedron that admits a tiling of space by translated copies of itself; a lattice
tiling is a special case, so the main statement here is stronger. The second theorem states the result in his terms.

**Witness (in the Solution, not part of the statement).** DICTO's Grünbaum–Escher Triacontahedron (GET B): the
rhombic triacontahedron less four oblate golden rhombohedra, the union of 16 golden rhombohedra.

**Version 2: GET A and GET B by name.** The definitions `sixAxes`, `sixAxisFace`, `getAFaces` and `getBFaces` give the
30 faces of GET A and of GET B in the six-axis notation of DICTO's paper #115. `getA_k10` and `getB_k10` state the
properties above for these two solids. `getA_getB_one_lattice` states that they tile space by the translates of one
lattice and both have volume `20 + 32φ`. `getA_getB_not_congruent` states that no isometry of space, of either hand,
carries the corners of GET A onto the corners of GET B. Two controls: GET A does not have every zone of 12 faces, and
both solids have 32 corners.
-/

namespace GrunbaumK10

open Set
open scoped Pointwise

/-- Euclidean 3-space -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- a parallelogram `p + [0,1] u + [0,1] v` -/
structure Parallelogram where
  p : Space
  u : Space
  v : Space

namespace Parallelogram

/-- the closed parallelogram as a set -/
def carrier (F : Parallelogram) : Set Space :=
  {x | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, x = F.p + s • F.u + t • F.v}

/-- the four corners, in cyclic order -/
def corners (F : Parallelogram) : Fin 4 → Space :=
  ![F.p, F.p + F.u, F.p + F.u + F.v, F.p + F.v]

/-- the four sides, side `i` joining corner `i` to corner `i + 1` -/
def side (F : Parallelogram) (i : Fin 4) : Set Space :=
  segment ℝ (F.corners i) (F.corners (i + 1))

/-- the parallelogram is not degenerate -/
def Nondegenerate (F : Parallelogram) : Prop := LinearIndependent ℝ ![F.u, F.v]

/-- a rhombus: a non-degenerate parallelogram with equal sides -/
def IsRhombus (F : Parallelogram) : Prop := F.Nondegenerate ∧ ‖F.u‖ = ‖F.v‖

/-- a golden rhombus: a rhombus whose long diagonal is the golden ratio times its short diagonal -/
def IsGoldenRhombus (F : Parallelogram) : Prop :=
  F.IsRhombus ∧ (‖F.u + F.v‖ = Real.goldenRatio * ‖F.u - F.v‖ ∨ ‖F.u - F.v‖ = Real.goldenRatio * ‖F.u + F.v‖)

/-- `w` is parallel to a side of the parallelogram -/
def HasSideParallel (F : Parallelogram) (w : Space) : Prop :=
  (∃ c : ℝ, c ≠ 0 ∧ F.u = c • w) ∨ (∃ c : ℝ, c ≠ 0 ∧ F.v = c • w)

end Parallelogram

/-- Two parallelograms are congruent: their corners are congruent point sets (Mathlib's `Congruent`, after some
relabelling of the corners). -/
def FacesCongruent (F G : Parallelogram) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), Congruent (F.corners ∘ σ) G.corners

/-- the faces `F i` and `F j` share a side -/
def Adjacent {m : ℕ} (F : Fin m → Parallelogram) (i j : Fin m) : Prop :=
  ∃ a b : Fin 4, (F i).side a = (F j).side b

/-- two faces meet in a common side, in a common corner, or not at all -/
def MeetProperly (F G : Parallelogram) : Prop :=
  F.carrier ∩ G.carrier = ∅ ∨
  (∃ a b : Fin 4, F.corners a = G.corners b ∧ F.carrier ∩ G.carrier = {F.corners a}) ∨
  (∃ a b : Fin 4, F.side a = G.side b ∧ F.carrier ∩ G.carrier = F.side a)

/-- `P` is a polyhedron of spherical type with the faces `F`: a compact solid, the closure of its interior, whose
frontier is the union of the faces and is homeomorphic to a sphere; the faces are non-degenerate and distinct, meet
properly, and adjacent faces are not coplanar (Grünbaum 2010, author's version, p. 11). -/
structure IsSphericalPolyhedron {m : ℕ} (P : Set Space) (F : Fin m → Parallelogram) : Prop where
  compact : IsCompact P
  closure_interior : closure (interior P) = P
  frontier_eq : frontier P = ⋃ i, (F i).carrier
  nondegenerate : ∀ i, (F i).Nondegenerate
  distinct : ∀ i j, (F i).carrier = (F j).carrier → i = j
  meet : ∀ i j, i ≠ j → MeetProperly (F i) (F j)
  sphere : Nonempty (frontier P ≃ₜ Metric.sphere (0 : Space) 1)
  not_coplanar : ∀ i j, i ≠ j → Adjacent F i j →
    ¬ Coplanar ℝ (range (F i).corners ∪ range (F j).corners)

/-- rhombic and monohedral: every face is a rhombus and any two faces are congruent -/
def IsRhombicMonohedral {m : ℕ} (F : Fin m → Parallelogram) : Prop :=
  (∀ i, (F i).IsRhombus) ∧ ∀ i j, FacesCongruent (F i) (F j)

/-- faces `i` and `j` share a side parallel to `w` -/
def AcrossSideParallel {m : ℕ} (F : Fin m → Parallelogram) (w : Space) (i j : Fin m) : Prop :=
  ∃ a b : Fin 4, (F i).side a = (F j).side b ∧
    ∃ c : ℝ, c ≠ 0 ∧ (F i).corners (a + 1) - (F i).corners a = c • w

/-- the zone (belt) through face `i` in the direction `w`: the faces reached from `i` by crossing sides parallel
to `w` -/
def zone {m : ℕ} (F : Fin m → Parallelogram) (i : Fin m) (w : Space) : Set (Fin m) :=
  {j | Relation.ReflTransGen (AcrossSideParallel F w) i j}

/-- every zone has exactly `k` faces, and it consists of all faces with a side parallel to its direction -/
def EveryZoneHas {m : ℕ} (F : Fin m → Parallelogram) (k : ℕ) : Prop :=
  ∀ i, ∀ w ∈ ({(F i).u, (F i).v} : Set Space),
    (zone F i w).ncard = k ∧ zone F i w = {j | (F j).HasSideParallel w}

/-- the lattice spanned by `b` -/
def lattice (b : Fin 3 → Space) : Set Space := AddSubgroup.closure (range b)

/-- the translates `t + P`, `t ∈ T`, cover space and have pairwise disjoint interiors -/
def TilesByTranslates (P : Set Space) (T : Set Space) : Prop :=
  (⋃ t ∈ T, t +ᵥ P) = univ ∧ T.Pairwise fun s t => Disjoint (interior (s +ᵥ P)) (interior (t +ᵥ P))

/-- Grünbaum's parallelohedron: some set of translates of `P` tiles space -/
def IsParallelohedron (P : Set Space) : Prop := ∃ T : Set Space, TilesByTranslates P T

/-- face to face, per face: every face of `P` is also a face of a translate of `P` by a non-zero vector of `T`
(together with `MeetProperly`, the frontier condition and disjoint interiors this gives the usual notion) -/
def FaceToFace {m : ℕ} (F : Fin m → Parallelogram) (T : Set Space) : Prop :=
  ∀ i, ∃ t ∈ T, t ≠ 0 ∧ ∃ j, t +ᵥ (F j).carrier = (F i).carrier

/-- the six faces of the unit cube `[0,1]³` (calibration of `EveryZoneHas`) -/
def cubeFaces : Fin 6 → Parallelogram := ![
  ⟨!₂[0, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]⟩,
  ⟨!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]⟩,
  ⟨!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 0, 1]⟩,
  ⟨!₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]⟩,
  ⟨!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0]⟩,
  ⟨!₂[0, 0, 1], !₂[1, 0, 0], !₂[0, 1, 0]⟩]

/-- the twelve faces of the rhombic dodecahedron with vertices `(±1, ±1, ±1)` and `(±2, 0, 0)`, `(0, ±2, 0)`,
`(0, 0, ±2)` (calibration of `EveryZoneHas`) -/
def rhombicDodecahedronFaces : Fin 12 → Parallelogram := ![
  ⟨!₂[1, 1, -1], !₂[1, -1, 1], !₂[-1, 1, 1]⟩,
  ⟨!₂[1, -1, -1], !₂[1, 1, 1], !₂[-1, -1, 1]⟩,
  ⟨!₂[-1, 1, -1], !₂[-1, -1, 1], !₂[1, 1, 1]⟩,
  ⟨!₂[-1, -1, -1], !₂[-1, 1, 1], !₂[1, -1, 1]⟩,
  ⟨!₂[1, -1, 1], !₂[1, 1, -1], !₂[-1, 1, 1]⟩,
  ⟨!₂[1, -1, -1], !₂[1, 1, 1], !₂[-1, 1, -1]⟩,
  ⟨!₂[-1, -1, 1], !₂[-1, 1, -1], !₂[1, 1, 1]⟩,
  ⟨!₂[-1, -1, -1], !₂[-1, 1, 1], !₂[1, 1, -1]⟩,
  ⟨!₂[-1, 1, 1], !₂[1, 1, -1], !₂[1, -1, 1]⟩,
  ⟨!₂[-1, 1, -1], !₂[1, 1, 1], !₂[1, -1, -1]⟩,
  ⟨!₂[-1, -1, 1], !₂[1, -1, -1], !₂[1, 1, 1]⟩,
  ⟨!₂[-1, -1, -1], !₂[1, -1, 1], !₂[1, 1, -1]⟩]

/-! ## The two solids GET A and GET B (version 2)

The faces of DICTO's Grünbaum–Escher Triacontahedra, given in the six-axis notation of paper #115 (Table 1): the face
`(p; a b)` is the golden rhombus `p₀e₀ + ⋯ + p₅e₅ + [0,1]eₐ + [0,1]e_b`, where `e₀, …, e₅` are the six 5-fold axes of
the icosahedron. -/

/-- the six 5-fold axes of the icosahedron `(1,φ,0), (-1,φ,0), (0,1,φ), (0,-1,φ), (φ,0,1), (-φ,0,1)` -/
noncomputable def sixAxes : Fin 6 → Space := ![
  !₂[1, Real.goldenRatio, 0], !₂[-1, Real.goldenRatio, 0], !₂[0, 1, Real.goldenRatio],
  !₂[0, -1, Real.goldenRatio], !₂[Real.goldenRatio, 0, 1], !₂[-Real.goldenRatio, 0, 1]]

/-- the face `(p; a b)`: the parallelogram `Σ pₖ eₖ + [0,1]eₐ + [0,1]e_b` -/
noncomputable def sixAxisFace (p : Fin 6 → ℤ) (a b : Fin 6) : Parallelogram :=
  ⟨∑ k, (p k : ℝ) • sixAxes k, sixAxes a, sixAxes b⟩

/-- the 30 faces of GET A -/
noncomputable def getAFaces : Fin 30 → Parallelogram := ![
  sixAxisFace ![0, 0, 0, 0, 0, 0] 0 1, sixAxisFace ![0, 0, 0, 0, 0, 0] 0 4, sixAxisFace ![0, 0, 0, 0, 0, 0] 1 5,
  sixAxisFace ![0, 0, 0, 0, 0, 0] 3 4, sixAxisFace ![0, 0, 0, 0, 0, 0] 3 5, sixAxisFace ![0, 0, 0, 0, 0, 1] 1 3,
  sixAxisFace ![0, 0, 0, 0, 1, 0] 0 2, sixAxisFace ![0, 0, 0, 0, 1, 0] 2 3, sixAxisFace ![0, 0, 0, 1, 0, 0] 4 5,
  sixAxisFace ![0, 0, 0, 1, 0, 1] 1 2, sixAxisFace ![0, 0, 0, 1, 0, 1] 2 4, sixAxisFace ![0, 0, 0, 1, 1, 0] 2 5,
  sixAxisFace ![0, 0, 1, 0, 1, 0] 0 3, sixAxisFace ![0, 0, 1, 1, 0, 1] 1 4, sixAxisFace ![0, 0, 1, 1, 1, 0] 0 1,
  sixAxisFace ![0, 0, 1, 1, 1, 0] 1 5, sixAxisFace ![0, 1, 0, 0, 0, 0] 0 5, sixAxisFace ![0, 1, 0, 0, 0, 1] 0 2,
  sixAxisFace ![0, 1, 0, 0, 0, 1] 2 3, sixAxisFace ![0, 1, 1, 0, 0, 1] 0 3, sixAxisFace ![0, 1, 1, 1, 0, 1] 0 4,
  sixAxisFace ![0, 1, 1, 1, 1, 0] 0 5, sixAxisFace ![1, 0, 0, 0, 0, 0] 1 2, sixAxisFace ![1, 0, 0, 0, 0, 0] 2 4,
  sixAxisFace ![1, 0, 1, 0, 0, 0] 1 4, sixAxisFace ![1, 0, 1, 0, 1, 0] 1 3, sixAxisFace ![1, 1, 0, 0, 0, 0] 2 5,
  sixAxisFace ![1, 1, 1, 0, 0, 0] 3 4, sixAxisFace ![1, 1, 1, 0, 0, 0] 3 5, sixAxisFace ![1, 1, 1, 1, 0, 0] 4 5]

/-- the 30 faces of GET B -/
noncomputable def getBFaces : Fin 30 → Parallelogram := ![
  sixAxisFace ![0, 0, 0, 0, 0, 0] 0 1, sixAxisFace ![0, 0, 0, 0, 0, 0] 0 4, sixAxisFace ![0, 0, 0, 0, 0, 0] 1 5,
  sixAxisFace ![0, 0, 0, 0, 0, 0] 4 5, sixAxisFace ![0, 0, 0, 0, 0, 1] 1 3, sixAxisFace ![0, 0, 0, 0, 0, 1] 3 4,
  sixAxisFace ![0, 0, 0, 0, 1, 0] 0 2, sixAxisFace ![0, 0, 0, 0, 1, 0] 2 3, sixAxisFace ![0, 0, 0, 0, 1, 0] 3 5,
  sixAxisFace ![0, 0, 0, 1, 0, 1] 1 2, sixAxisFace ![0, 0, 0, 1, 0, 1] 2 4, sixAxisFace ![0, 0, 0, 1, 1, 0] 2 5,
  sixAxisFace ![0, 0, 1, 0, 1, 0] 0 3, sixAxisFace ![0, 0, 1, 1, 0, 1] 1 4, sixAxisFace ![0, 0, 1, 1, 1, 0] 0 1,
  sixAxisFace ![0, 0, 1, 1, 1, 0] 1 5, sixAxisFace ![0, 1, 0, 0, 0, 0] 0 5, sixAxisFace ![0, 1, 0, 0, 0, 1] 0 2,
  sixAxisFace ![0, 1, 0, 0, 0, 1] 2 3, sixAxisFace ![0, 1, 1, 0, 0, 1] 0 3, sixAxisFace ![0, 1, 1, 1, 0, 1] 0 4,
  sixAxisFace ![0, 1, 1, 1, 1, 0] 0 5, sixAxisFace ![1, 0, 0, 0, 0, 0] 1 2, sixAxisFace ![1, 0, 0, 0, 0, 0] 2 4,
  sixAxisFace ![1, 0, 1, 0, 0, 0] 1 4, sixAxisFace ![1, 0, 1, 0, 1, 0] 1 3, sixAxisFace ![1, 1, 0, 0, 0, 0] 2 5,
  sixAxisFace ![1, 1, 1, 0, 0, 0] 4 5, sixAxisFace ![1, 1, 1, 0, 0, 1] 3 4, sixAxisFace ![1, 1, 1, 0, 1, 0] 3 5]

/-- the corners of a list of faces -/
def cornerSet {m : ℕ} (F : Fin m → Parallelogram) : Set Space := ⋃ i, range (F i).corners

-- END DEFINITIONS

/-- **Calibration: the zones of the cube have 4 faces.** -/
theorem cube_everyZoneHas : EveryZoneHas cubeFaces 4 := by
  sorry

/-- **Calibration: the zones of the rhombic dodecahedron have 6 faces.** -/
theorem rhombicDodecahedron_everyZoneHas : EveryZoneHas rhombicDodecahedronFaces 6 := by
  sorry

/-- **An example for Grünbaum's question at k = 10**: a polyhedron of spherical type with exactly 30 faces, all of
them congruent golden rhombi, every zone of exactly 10 faces, that tiles space face to face by the translates of a
lattice. -/
theorem grunbaum_k10 :
    ∃ (P : Set Space) (F : Fin 30 → Parallelogram) (b : Fin 3 → Space),
      IsSphericalPolyhedron P F ∧ IsRhombicMonohedral F ∧ (∀ i, (F i).IsGoldenRhombus) ∧
      EveryZoneHas F 10 ∧ LinearIndependent ℝ b ∧ TilesByTranslates P (lattice b) ∧
      FaceToFace F (lattice b) := by
  sorry

/-- in Grünbaum's own terms: a rhombic monohedral parallelohedron of spherical type with every zone of 10 faces -/
theorem grunbaum_k10_parallelohedron :
    ∃ (m : ℕ) (P : Set Space) (F : Fin m → Parallelogram),
      IsSphericalPolyhedron P F ∧ IsRhombicMonohedral F ∧ EveryZoneHas F 10 ∧ IsParallelohedron P := by
  sorry

/-- **GET A** (version 2): with the faces `getAFaces`, GET A is a polyhedron of spherical type with 30 congruent golden
rhombic faces, every zone of exactly 10 faces, that tiles space face to face by the translates of a lattice. -/
theorem getA_k10 :
    ∃ (P : Set Space) (b : Fin 3 → Space),
      IsSphericalPolyhedron P getAFaces ∧ IsRhombicMonohedral getAFaces ∧ (∀ i, (getAFaces i).IsGoldenRhombus) ∧
      EveryZoneHas getAFaces 10 ∧ LinearIndependent ℝ b ∧ TilesByTranslates P (lattice b) ∧
      FaceToFace getAFaces (lattice b) := by
  sorry

/-- **GET B** (version 2): the same for the faces `getBFaces` (the witness of `grunbaum_k10`). -/
theorem getB_k10 :
    ∃ (P : Set Space) (b : Fin 3 → Space),
      IsSphericalPolyhedron P getBFaces ∧ IsRhombicMonohedral getBFaces ∧ (∀ i, (getBFaces i).IsGoldenRhombus) ∧
      EveryZoneHas getBFaces 10 ∧ LinearIndependent ℝ b ∧ TilesByTranslates P (lattice b) ∧
      FaceToFace getBFaces (lattice b) := by
  sorry

/-- **One lattice, one volume** (version 2): GET A and GET B tile space by the translates of the same lattice, and both
have volume `20 + 32φ`. -/
theorem getA_getB_one_lattice :
    ∃ (PA PB : Set Space) (b : Fin 3 → Space),
      IsSphericalPolyhedron PA getAFaces ∧ IsSphericalPolyhedron PB getBFaces ∧ LinearIndependent ℝ b ∧
      TilesByTranslates PA (lattice b) ∧ TilesByTranslates PB (lattice b) ∧
      MeasureTheory.volume PA = ENNReal.ofReal (20 + 32 * Real.goldenRatio) ∧
      MeasureTheory.volume PB = ENNReal.ofReal (20 + 32 * Real.goldenRatio) := by
  sorry

/-- **GET A and GET B are not congruent** (version 2): no isometry of space, of either hand, carries the corners of
GET A onto the corners of GET B. -/
theorem getA_getB_not_congruent : ¬ ∃ e : Space ≃ᵢ Space, e '' cornerSet getAFaces = cornerSet getBFaces := by
  sorry

/-- **Control** (version 2): GET A does not have every zone of 12 faces (a consequence of `getA_k10`, stated so that the
comparison holds a false-for-12 instance of `EveryZoneHas`). -/
theorem getA_control_zones12 : ¬ EveryZoneHas getAFaces 12 := by
  sorry

/-- **Control** (version 2): GET A and GET B both have 32 corners, so the number of corners does not tell them apart. -/
theorem getA_getB_control_corners : (cornerSet getAFaces).ncard = 32 ∧ (cornerSet getBFaces).ncard = 32 := by
  sorry

end GrunbaumK10
