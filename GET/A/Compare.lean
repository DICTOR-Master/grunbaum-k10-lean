module

public import GET.A.Main

@[expose] public section

/-!
# GET A and GET B side by side (version 2)

The faces `getAFaces`, `getBFaces` of the Challenge, written in the six-axis notation, are the faces `FA`, `FB` of the
library. GET A and GET B tile by the same lattice and have the same volume `20 + 32φ`. They are not congruent: an
isometry of space keeps the number of ordered pairs of corners at distance `√8`, which is 4 for GET A and 6 for GET B.
-/

namespace GET.A

open ZPhi GrunbaumK10 Set

/-! ## The six-axis faces of the Challenge are the faces of the library -/

theorem sixAxes_eq_ax (i : Fin 6) : sixAxes i = ax i := by
  fin_cases i <;> ext c <;> fin_cases c <;>
    simp [sixAxes, ax, ev_apply, axis, toReal_one, toReal_zero, toReal_phi, toReal_neg]

theorem sixAxisFace_eq (p : Fin 6 → ℤ) (a b : Fin 6) :
    sixAxisFace p a b = ⟨ev (posn p), ev (axis a), ev (axis b)⟩ := by
  simp only [sixAxisFace, ev_posn, sixAxes_eq_ax]
  rfl

theorem getAFaces_data : ∀ i : Fin 30, getAFaces i = sixAxisFace (facesA.getD i ⟨0, 0, 0, 0⟩).p
    (facesA.getD i ⟨0, 0, 0, 0⟩).a (facesA.getD i ⟨0, 0, 0, 0⟩).b := by
  intro i; fin_cases i <;> rfl

theorem getBFaces_data : ∀ i : Fin 30, getBFaces i = sixAxisFace (facesB.getD i ⟨0, 0, 0, 0⟩).p
    (facesB.getD i ⟨0, 0, 0, 0⟩).a (facesB.getD i ⟨0, 0, 0, 0⟩).b := by
  intro i; fin_cases i <;> rfl

theorem getAFaces_eq : getAFaces = FA := by
  funext i
  obtain ⟨h1, h2, h3⟩ := XA_model i
  rw [getAFaces_data, sixAxisFace_eq, FA, XPar.toPar, h1, h2, h3]

theorem getBFaces_eq : getBFaces = FB := by
  funext i
  obtain ⟨h1, h2, h3⟩ := XB_model i
  rw [getBFaces_data, sixAxisFace_eq, FB, XPar.toPar, h1, h2, h3]

/-! ## One lattice, one volume -/

theorem toReal_δB : toReal δB = 20 + 32 * Real.goldenRatio := by
  simp [δB, toReal]

theorem volume_PA_value : MeasureTheory.volume PA = ENNReal.ofReal (20 + 32 * Real.goldenRatio) := by
  rw [volume_PA, toReal_δB]

theorem volume_PB_value : MeasureTheory.volume PB = ENNReal.ofReal (20 + 32 * Real.goldenRatio) := by
  rw [volume_PB, toReal_δB]

/-! ## Non-congruence: pairs of corners at one distance -/

/-- the ordered pairs of points of `X` at distance `r` -/
def pairsAt (X : Set Space) (r : ℝ) : Set (Space × Space) := {q | q.1 ∈ X ∧ q.2 ∈ X ∧ dist q.1 q.2 = r}

theorem pairsAt_image (e : Space ≃ᵢ Space) (X : Set Space) (r : ℝ) :
    pairsAt (e '' X) r = Prod.map e e '' pairsAt X r := by
  ext ⟨x, y⟩
  simp only [pairsAt, mem_setOf_eq, mem_image, Prod.map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hd⟩
    exact ⟨(a, b), ⟨ha, hb, by rwa [e.dist_eq] at hd⟩, rfl, rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨ha, hb, hd⟩, rfl, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, by rw [e.dist_eq]; exact hd⟩

/-- an isometry keeps the number of ordered pairs at distance `r` -/
theorem ncard_pairsAt_image (e : Space ≃ᵢ Space) (X : Set Space) (r : ℝ) :
    (pairsAt (e '' X) r).ncard = (pairsAt X r).ncard := by
  rw [pairsAt_image, Set.ncard_image_of_injective _ (e.injective.prodMap e.injective)]

/-- the exact corners of 30 exact parallelograms -/
def exCorners (X : Fin 30 → XPar) : Finset (Fin 3 → ZPhi) :=
  (Finset.univ : Finset (Fin 30 × Fin 4)).image fun q => (X q.1).corners q.2

theorem cornerSet_toPar (X : Fin 30 → XPar) :
    cornerSet (fun i => (X i).toPar) = ev '' (exCorners X : Set (Fin 3 → ZPhi)) := by
  ext z
  simp only [cornerSet, mem_iUnion, mem_range, XPar.toPar_corners, exCorners, Finset.coe_image,
    Finset.coe_univ, image_univ, mem_image]
  constructor
  · rintro ⟨i, k, rfl⟩; exact ⟨_, ⟨(i, k), rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨i, k⟩, rfl⟩, rfl⟩; exact ⟨i, k, rfl⟩

/-- the ordered pairs of exact points of `S` with squared distance `c` -/
def exPairs (S : Finset (Fin 3 → ZPhi)) (c : ZPhi) : Finset ((Fin 3 → ZPhi) × (Fin 3 → ZPhi)) :=
  (S ×ˢ S).filter fun q => dot (q.1 - q.2) (q.1 - q.2) = c

theorem pairsAt_ev (S : Finset (Fin 3 → ZPhi)) (c : ZPhi) (hc : nonneg c = true) :
    pairsAt (ev '' (S : Set (Fin 3 → ZPhi))) (Real.sqrt (toReal c)) =
      Prod.map ev ev '' (exPairs S c : Set ((Fin 3 → ZPhi) × (Fin 3 → ZPhi))) := by
  ext ⟨x, y⟩
  simp only [pairsAt, exPairs, mem_setOf_eq, mem_image, Finset.coe_filter, Finset.mem_product,
    Finset.mem_coe, Prod.map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hd⟩
    refine ⟨(a, b), ⟨⟨ha, hb⟩, ?_⟩, rfl, rfl⟩
    rw [dist_eq_norm, ← ev_sub, norm_ev] at hd
    have h0 : 0 ≤ toReal (dot (a - b) (a - b)) := by rw [← norm_ev_sq]; positivity
    exact toReal_injective ((Real.sqrt_inj h0 (nonneg_sound hc)).1 hd)
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hd⟩, rfl, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, by rw [dist_eq_norm, ← ev_sub, norm_ev, hd]⟩

theorem ncard_pairsAt_ev (S : Finset (Fin 3 → ZPhi)) (c : ZPhi) (hc : nonneg c = true) :
    (pairsAt (ev '' (S : Set (Fin 3 → ZPhi))) (Real.sqrt (toReal c))).ncard = (exPairs S c).card := by
  rw [pairsAt_ev S c hc, Set.ncard_image_of_injective _ (ev_injective.prodMap ev_injective),
    Set.ncard_coe_finset]

/-- GET A has 4 ordered pairs of corners at squared distance 8 -/
theorem exPairs_A : (exPairs (exCorners XA) ⟨8, 0⟩).card = 4 := by decide +kernel

/-- GET B has 6 ordered pairs of corners at squared distance 8 -/
theorem exPairs_B : (exPairs (exCorners XB) ⟨8, 0⟩).card = 6 := by decide +kernel

theorem cornerSet_getA : cornerSet getAFaces = ev '' (exCorners XA : Set (Fin 3 → ZPhi)) := by
  rw [getAFaces_eq]; exact cornerSet_toPar XA

theorem cornerSet_getB : cornerSet getBFaces = ev '' (exCorners XB : Set (Fin 3 → ZPhi)) := by
  rw [getBFaces_eq]; exact cornerSet_toPar XB

theorem not_congruent : ¬ ∃ e : Space ≃ᵢ Space, e '' cornerSet getAFaces = cornerSet getBFaces := by
  rintro ⟨e, he⟩
  have h := ncard_pairsAt_image e (cornerSet getAFaces) (Real.sqrt (toReal ⟨8, 0⟩))
  have h8 : nonneg (⟨8, 0⟩ : ZPhi) = true := by decide
  rw [he, cornerSet_getA, cornerSet_getB, ncard_pairsAt_ev _ _ h8, ncard_pairsAt_ev _ _ h8, exPairs_A,
    exPairs_B] at h
  exact absurd h (by decide)

/-! ## Controls -/

/-- control: the zone statement is not vacuous; GET A does not have every zone of 12 faces -/
theorem getA_not_zones12 : ¬ EveryZoneHas getAFaces 12 := by
  intro h
  rw [getAFaces_eq] at h
  have h10 := (FA_zones 0 (FA 0).u (Set.mem_insert _ _)).1
  have h12 := (h 0 (FA 0).u (Set.mem_insert _ _)).1
  rw [h10] at h12
  omega

theorem exCorners_card_A : (exCorners XA).card = 32 := by decide +kernel

theorem exCorners_card_B : (exCorners XB).card = 32 := by decide +kernel

/-- control: both solids have 32 corners, so the number of corners does not tell them apart -/
theorem corners_32 : (cornerSet getAFaces).ncard = 32 ∧ (cornerSet getBFaces).ncard = 32 := by
  rw [cornerSet_getA, cornerSet_getB, Set.ncard_image_of_injective _ ev_injective,
    Set.ncard_image_of_injective _ ev_injective, Set.ncard_coe_finset, Set.ncard_coe_finset, exCorners_card_A,
    exCorners_card_B]
  exact ⟨rfl, rfl⟩

end GET.A
