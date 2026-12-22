module

public import GET.A.ContactData

@[expose] public section

/-!
# The frontier of GET A is the union of its 30 faces

`⊇`: every face lies in a cell of `PA` and, by the face matching, in a cell of a translate `lat x + PA` (`x ≠ 0`);
since interiors of distinct translates are disjoint, no point of a face is interior to `PA`.

`⊆`: a frontier point of `PA` lies in a translate `lat x + PA` with `x ≠ 0` (the translates cover space and are

locally finite); so it lies in `cell_i ∩ (lat x + cell_j)`, and the exact contact test shows that every such contact
lies in a face of `PA`.
-/

namespace GET.A

open ZPhi GrunbaumK10 Set MeasureTheory

open scoped Pointwise

/-! ## Faces lie in cells -/

set_option maxHeartbeats 0 in

theorem XA_in_cells : ∀ i : Fin 30, ∃ n : Fin 16, ∀ a : Fin 4, ∃ b ∈ allB3, (XA i).corners a = cpt (CA n) b := by
  decide +kernel

theorem FA_sub_PA (i : Fin 30) : (FA i).carrier ⊆ PA := by
  obtain ⟨n, hn⟩ := XA_in_cells i
  have hconv : Convex ℝ (cellSet (CA n)) := (convex_parallelepiped _).vadd _
  refine (carrier_subset_of_corners hconv fun a => ?_).trans (subset_iUnion (fun n => cellSet (CA n)) n)
  obtain ⟨b, _, hb⟩ := hn a
  rw [FA, XPar.toPar_corners, hb]
  exact cpt_mem _ b

/-! ## Face matching -/

theorem MA_ok : ∀ i : Fin 30, (XA i).u = (XA (MA i).1).u ∧ (XA i).v = (XA (MA i).1).v ∧
    (XA i).p = (XA (MA i).1).p + posn (lv (MA i).2) ∧ (MA i).2 ≠ 0 := by decide +kernel

theorem FA_match (i : Fin 30) : lat (MA i).2 +ᵥ (FA (MA i).1).carrier = (FA i).carrier := by
  obtain ⟨hu, hv, hp, _⟩ := MA_ok i
  simp only [FA, XPar.toPar]
  rw [carrier_vadd, hu, hv, hp, ev_add, ev_posn_lv, add_comm]

/-! ## Interior and closure of translates -/

theorem CA_det : ∀ n : Fin 16, det3 (axis (CA n).i) (axis (CA n).j) (axis (CA n).k) ≠ 0 := by
  decide +kernel

theorem PA_closure_interior : closure (interior PA) = PA := by
  apply le_antisymm
  · exact closure_minimal interior_subset isCompact_PA.isClosed
  · intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    have hdet := CA_det n
    rw [← closure_interior_cellSet _ hdet] at hn
    exact closure_mono (interior_mono (subset_iUnion (fun n => cellSet (CA n)) n)) hn

/-! ## `⊇` -/

theorem FA_sub_frontier (i : Fin 30) : (FA i).carrier ⊆ frontier PA := by
  intro z hz
  rw [frontier, isCompact_PA.isClosed.closure_eq]
  refine ⟨FA_sub_PA i hz, fun hint => ?_⟩
  set x := (MA i).2
  have hx := (MA_ok i).2.2.2
  have hz' : z ∈ lat x +ᵥ PA := by
    rw [← FA_match i] at hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
    exact Set.vadd_mem_vadd_set (FA_sub_PA _ hw)
  rw [← PA_closure_interior, ← closure_vadd, mem_closure_iff] at hz'
  obtain ⟨y, hy1, hy2⟩ := hz' (interior PA) isOpen_interior hint
  rw [← interior_vadd] at hy2
  have hd := PA_disjoint (lat_mem 0) (lat_mem x) (by rw [lat_zero]; exact (lat_ne_zero hx).symm)
  rw [lat_zero, zero_vadd] at hd
  exact Set.disjoint_left.mp hd hy1 hy2

/-! ## `⊆` -/

theorem frontier_in_translate {z : Space} (hz : z ∈ frontier PA) :
    ∃ x : Fin 3 → ℤ, x ≠ 0 ∧ z ∈ lat x +ᵥ PA := by
  rw [frontier, isCompact_PA.isClosed.closure_eq] at hz
  by_contra hcon
  push Not at hcon
  set W := ⋃ g : GB, (if (g : Space) = 0 then (∅ : Set Space) else (g : Space) +ᵥ PA)
  have hW : IsClosed W := by
    refine (translates_locallyFinite.subset fun g => ?_).isClosed_iUnion fun g => ?_
    · split_ifs <;> simp
    · split_ifs
      · exact isClosed_empty
      · rw [← Set.image_vadd]; exact (isCompact_PA.image (continuous_const.add continuous_id)).isClosed
  have hzW : z ∉ W := by
    intro h
    obtain ⟨g, hg⟩ := mem_iUnion.mp h
    split_ifs at hg with h0
    · exact hg
    · have hgl : (g : Space) ∈ lattice bB := by rw [lattice_eq]; exact g.2
      obtain ⟨x, hx⟩ := mem_lattice.mp hgl
      have hx0 : x ≠ 0 := by rintro rfl; exact h0 (by rw [hx, lat_zero])
      exact hcon x hx0 (hx ▸ hg)
  have hsub : Wᶜ ⊆ PA := by
    intro y hy
    have : y ∈ ⋃ t ∈ lattice bB, t +ᵥ PA := by rw [PA_cover]; exact mem_univ y
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.mp this
    by_cases h0 : t = 0
    · rw [h0, zero_vadd] at hyt; exact hyt
    · exfalso
      apply hy
      have htG : t ∈ GB := by rw [← SetLike.mem_coe, ← lattice_eq]; exact ht
      refine mem_iUnion.mpr ⟨⟨t, htG⟩, ?_⟩
      simp only [h0, ite_false]
      exact hyt
  exact hz.2 (interior_maximal hsub hW.isOpen_compl hzW)

theorem frontier_sub_FA : frontier PA ⊆ ⋃ i, (FA i).carrier := by
  intro z hz
  have hzP : z ∈ PA := by
    have := frontier_subset_closure hz
    rwa [isCompact_PA.isClosed.closure_eq] at this
  obtain ⟨x, hx0, hzx⟩ := frontier_in_translate hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hzP
  obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hzx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hw
  have hne : (cellSet (CA i) ∩ (lat x +ᵥ cellSet (CA j))).Nonempty := ⟨_, hi, Set.vadd_mem_vadd_set hj⟩
  have hb := coeff_bound hne
  have hx3 : x = ![x 0, x 1, x 2] := by funext k; fin_cases k <;> rfl
  have m : ∀ r, x r ∈ L3 := by
    intro r; have := hb r; simp only [L3, List.mem_cons, List.not_mem_nil, or_false]; omega
  have hnz : ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) := by
    rintro ⟨h0, h1, h2⟩; apply hx0; rw [hx3, h0, h1, h2]; funext k; fin_cases k <;> rfl
  have hc := A_contacts _ (m 0) _ (m 1) _ (m 2) hnz i j
  rw [← hx3] at hc
  apply contact_sound hc
  refine ⟨hi, ?_⟩
  rw [cellSet_shift]
  exact Set.vadd_mem_vadd_set hj

/-- **the frontier of GET A is the union of its 30 faces** -/
theorem PA_frontier : frontier PA = ⋃ i, (FA i).carrier :=
  le_antisymm frontier_sub_FA (iUnion_subset FA_sub_frontier)

end GET.A
