module

public import GET.A.Solid

@[expose] public section

/-!
# GET A, its lattice, and the disjointness of its translates

`PA` is the union of the 16 cells `cellSet (CA i)`; the lattice is spanned by `bB`. Every lattice vector is `lat x`
for an integer vector `x`. Two distinct cells of `PA`, and a cell of `PA` and a cell of a translate `lat x + PA`
(`x ≠ 0`), meet inside a plane: the exact checks give a separating normal for the 26 vectors `x ∈ {-1,0,1}³ \ 0`,
and the dual normals `mB` show that no other translate meets `PA` at all. Hence `PA ∩ (t + PA)` is null for every
non-zero lattice vector `t`, and the interiors of distinct translates are disjoint. The volume of `PA` is
`20 + 32 φ`, the covolume of the lattice.
-/

namespace GET.A

open ZPhi GrunbaumK10 Set MeasureTheory

open scoped Pointwise

/-! ## Positions -/

/-! ## The lattice -/

/-! ## The cells -/

/-- the 16 cells of GET A -/
def CA (i : Fin 16) : Cell := cellsA.getD i ⟨fun _ => 0, 0, 0, 0⟩

/-- the solid GET A -/
noncomputable def PA : Set Space := ⋃ i, cellSet (CA i)

/-! ## Separation -/

/-- the 16 cells pairwise do not cross -/
theorem A_cells_sep : ∀ i j : Fin 16, i ≠ j → sep (CA i) (CA j) = true := by decide +kernel

/-- no cell of `PA` crosses a cell of `lat x + PA`, for the 26 vectors `x ∈ {-1,0,1}³ \ 0` -/
theorem A_trans_sep : ∀ a ∈ L3, ∀ b ∈ L3, ∀ c ∈ L3, ¬ (a = 0 ∧ b = 0 ∧ c = 0) →
    ∀ i j : Fin 16, sep (CA i) ((CA j).shift (lv ![a, b, c])) = true := by decide +kernel

/-! ## Only the 26 neighbours can touch -/

/-- the width of `PA` along each dual normal is less than `2 δ` -/
theorem A_bound : ∀ r : Fin 3, ∀ i j : Fin 16,
    pos (⟨2, 0⟩ * δB - (cellHi (mB r) (CA i) - cellLo (mB r) (CA j))) = true := by decide +kernel

theorem inner_mA_lat (r : Fin 3) (x : Fin 3 → ℤ) : inner ℝ (ev (mB r)) (lat x) = x r * toReal δB := by
  simp only [lat, Fin.sum_univ_three, inner_add_right, inner_smul_right, bB, inner_ev, mB_dual]
  fin_cases r <;> simp [toReal_zero]

theorem coeff_bound {i j : Fin 16} {x : Fin 3 → ℤ} (h : (cellSet (CA i) ∩ (lat x +ᵥ cellSet (CA j))).Nonempty)
    (r : Fin 3) : -1 ≤ x r ∧ x r ≤ 1 := by
  obtain ⟨z, hz1, hz2⟩ := h
  obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz2
  have b1 := cell_bounds (mB r) _ hz1
  have b2 := cell_bounds (mB r) _ hw
  have e : inner ℝ (ev (mB r)) (lat x +ᵥ w) = x r * toReal δB + inner ℝ (ev (mB r)) w := by
    rw [vadd_eq_add, inner_add_right, inner_mA_lat]
  have c1 := pos_sound (A_bound r i j)
  have c2 := pos_sound (A_bound r j i)
  rw [toReal_sub, toReal_mul, toReal_sub] at c1 c2
  have h2 : toReal (⟨2, 0⟩ : ZPhi) = 2 := by simp [toReal]
  rw [h2] at c1 c2
  have hδ := δB_pos
  have u1 : (x r : ℝ) * toReal δB < 2 * toReal δB := by linarith [b1.2, b2.1]
  have u2 : -(2 * toReal δB) < (x r : ℝ) * toReal δB := by linarith [b1.1, b2.2]
  have v1 : (x r : ℝ) < 2 := by nlinarith
  have v2 : (-2 : ℝ) < x r := by nlinarith
  constructor
  · have : (-2 : ℤ) < x r := by exact_mod_cast v2
    omega
  · have : x r < 2 := by exact_mod_cast v1
    omega

theorem pair_null (i j : Fin 16) {x : Fin 3 → ℤ} (hx : x ≠ 0) :
    volume (cellSet (CA i) ∩ (lat x +ᵥ cellSet (CA j))) = 0 := by
  by_cases h : (cellSet (CA i) ∩ (lat x +ᵥ cellSet (CA j))).Nonempty
  · have hb := coeff_bound h
    have hx3 : x = ![x 0, x 1, x 2] := by funext k; fin_cases k <;> rfl
    have m : ∀ r, x r ∈ L3 := by
      intro r; have := hb r; simp only [L3, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hnz : ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) := by
      rintro ⟨h0, h1, h2⟩; apply hx; rw [hx3, h0, h1, h2]; funext k; fin_cases k <;> rfl
    have hs := A_trans_sep _ (m 0) _ (m 1) _ (m 2) hnz i j
    rw [← hx3] at hs
    have := null_of_sep hs
    rwa [cellSet_shift] at this
  · rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty]

theorem PA_inter_null {x : Fin 3 → ℤ} (hx : x ≠ 0) : volume (PA ∩ (lat x +ᵥ PA)) = 0 := by
  apply measure_mono_null (t := ⋃ i, ⋃ j, cellSet (CA i) ∩ (lat x +ᵥ cellSet (CA j)))
  · rintro z ⟨hz1, hz2⟩
    obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz2
    simp only [PA, mem_iUnion] at hz1 hw ⊢
    obtain ⟨i, hi⟩ := hz1
    obtain ⟨j, hj⟩ := hw
    exact ⟨i, j, hi, Set.vadd_mem_vadd_set hj⟩
  · exact measure_iUnion_null fun i => measure_iUnion_null fun j => pair_null i j hx

/-- **the interiors of distinct lattice translates of GET A are disjoint** -/
theorem PA_disjoint : (lattice bB).Pairwise fun s t => Disjoint (interior (s +ᵥ PA)) (interior (t +ᵥ PA)) := by
  intro s hs t ht hst
  obtain ⟨xs, rfl⟩ := mem_lattice.mp hs
  obtain ⟨xt, rfl⟩ := mem_lattice.mp ht
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
  apply interior_eq_empty_of_null
  have e : (lat xs +ᵥ PA) ∩ (lat xt +ᵥ PA) = lat xs +ᵥ (PA ∩ (lat (xt - xs) +ᵥ PA)) := by
    rw [Set.vadd_set_inter, vadd_vadd, lat_sub, add_sub_cancel]
  rw [e, measure_vadd]
  apply PA_inter_null
  intro h0
  apply hst
  rw [show xt = xs by rw [← sub_eq_zero]; exact h0]

theorem PA_cells_null {i j : Fin 16} (h : i ≠ j) : volume (cellSet (CA i) ∩ cellSet (CA j)) = 0 :=
  null_of_sep (A_cells_sep i j h)

end GET.A
