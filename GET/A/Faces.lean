module

public import GET.A.Certs

@[expose] public section

/-!
# The 30 faces of GET A in `Space`

The faces are `FA i = (XA i).toPar`, with the exact data `XA` of `GET.Certs`. This module proves the face-level
claims: the exact data are the faces of the six-axis model, every face is a golden rhombus, any two faces are
congruent, every zone has 10 faces, and two distinct faces that share a side are not coplanar.
-/

namespace GET.A

open ZPhi GrunbaumK10 Set

/-- the faces of GET A -/
noncomputable def FA (i : Fin 30) : Parallelogram := (XA i).toPar

/-- the exact data are the faces of the model: corner `posn p`, sides `axis a`, `axis b` -/
theorem XA_model : ∀ i : Fin 30, (XA i).p = posn (facesA.getD i ⟨0, 0, 0, 0⟩).p ∧
    (XA i).u = axis (facesA.getD i ⟨0, 0, 0, 0⟩).a ∧ (XA i).v = axis (facesA.getD i ⟨0, 0, 0, 0⟩).b := by
  decide +kernel

/-! ## Zones -/

theorem ZA_cert : ZoneCert XA 10 ZA := by decide +kernel

theorem FA_zones : EveryZoneHas FA 10 := everyZoneHas_of_cert XA 10 ZA ZA_cert

/-! ## Golden rhombi -/

theorem XA_golden : ∀ i : Fin 30, (XA i).Golden := by decide +kernel

theorem FA_golden (i : Fin 30) : (FA i).IsGoldenRhombus := XPar.golden_isGoldenRhombus (XA_golden i)

/-! ## Congruence -/

theorem FA_rhombicMonohedral : IsRhombicMonohedral FA :=
  ⟨fun i => (FA_golden i).1, fun i j => facesCongruent_of_golden (XA_golden i) (XA_golden j)⟩

/-! ## Adjacent faces are not coplanar -/

theorem XA_adjacentSpan : AdjacentSpan XA := by decide +kernel

theorem XA_nondeg : XNondeg XA := ZA_cert.1

theorem FA_not_coplanar : ∀ i j, i ≠ j → Adjacent FA i j →
    ¬ Coplanar ℝ (range (FA i).corners ∪ range (FA j).corners) := by
  intro i j hij ⟨a, b, hab⟩
  rw [FA, FA, XPar.side_eq_iff _ _ _ _ ((XA_nondeg i).2.2 a)] at hab
  have hmem : ∀ (F : Parallelogram) (c d : Fin 4), F = FA i ∨ F = FA j →
      F.corners c -ᵥ F.corners d ∈ vectorSpan ℝ (range (FA i).corners ∪ range (FA j).corners) := by
    intro F c d hF
    apply vsub_mem_vectorSpan
    · rcases hF with rfl | rfl
      · exact Or.inl ⟨c, rfl⟩
      · exact Or.inr ⟨c, rfl⟩
    · rcases hF with rfl | rfl
      · exact Or.inl ⟨d, rfl⟩
      · exact Or.inr ⟨d, rfl⟩
  have hu : ∀ F : Parallelogram, F.corners 1 -ᵥ F.corners 0 = F.u := by
    intro F; simp [Parallelogram.corners]
  have hv : ∀ F : Parallelogram, F.corners 3 -ᵥ F.corners 0 = F.v := by
    intro F; simp [Parallelogram.corners]
  have mi_u := hu (FA i) ▸ hmem (FA i) 1 0 (Or.inl rfl)
  have mi_v := hv (FA i) ▸ hmem (FA i) 3 0 (Or.inl rfl)
  have mj_u := hu (FA j) ▸ hmem (FA j) 1 0 (Or.inr rfl)
  have mj_v := hv (FA j) ▸ hmem (FA j) 3 0 (Or.inr rfl)
  rcases XA_adjacentSpan i j hij ⟨a, b, hab⟩ with h | h
  · exact not_coplanar_of_three mi_u mi_v mj_u (linearIndependent_ev3 h)
  · exact not_coplanar_of_three mi_u mi_v mj_v (linearIndependent_ev3 h)

end GET.A
