module

public import GET.A.Sphere

@[expose] public section

/-!
# The radial projection of GET A from its centre is injective

The centre is `c₀ = (0, φ, 1 + φ)`, a point of the cell `CA 14`. For one face, the face plane misses `c₀`, so a ray
meets the face at most once. For two faces `i < j`, the certificate `SPA` gives a normal `m` with `m · (z - c₀) ≤ 0`
on face `i` and `≥ 0` on face `j`; two points on one ray then lie on the plane `m · (z - c₀) = 0`, where the faces
touch it in a corner or a side, and the rays through these touching sets meet only at common points.
-/

namespace GET.A

open ZPhi GrunbaumK10 Set

open scoped Pointwise

/-- the parameters of the centre in the cell `CA 14` -/
def tc0 : Fin 3 → ZPhi := ![⟨2, -1⟩, ⟨2, -1⟩, ⟨-1, 1⟩]

theorem c0_cell : c0x = posn (CA 14).p + zsm (tc0 0) (axis (CA 14).i) + zsm (tc0 1) (axis (CA 14).j) +
      zsm (tc0 2) (axis (CA 14).k) ∧
    ∀ k, nonneg (tc0 k) = true ∧ nonneg (⟨1, 0⟩ - tc0 k) = true := by decide +kernel

theorem c0_mem : c0 ∈ PA := by
  refine mem_iUnion.mpr ⟨14, ?_⟩
  have h := c0_cell
  rw [c0_eq_cpoint h.1]
  refine mem_cellSet_of (CA 14) (fun k => toReal (tc0 k)) fun k => ⟨nonneg_sound (h.2 k).1, ?_⟩
  have h2 : nonneg (⟨1, 0⟩ - tc0 k) = true := (h.2 k).2
  have := nonneg_sound h2
  rw [toReal_sub] at this
  have h1 : toReal (⟨1, 0⟩ : ZPhi) = 1 := by simp [toReal]
  linarith

/-! ## One face -/

/-- the face plane misses the centre -/
theorem A_planes : ∀ i : Fin 30, dot (xcross (XA i).u (XA i).v) (XA i).u = 0 ∧
    dot (xcross (XA i).u (XA i).v) (XA i).v = 0 ∧ dot (xcross (XA i).u (XA i).v) ((XA i).p - c0x) ≠ 0 := by
  decide +kernel

theorem plane_value (i : Fin 30) {z : Space} (hz : z ∈ (FA i).carrier) :
    inner ℝ (ev (xcross (XA i).u (XA i).v)) (z - c0) =
      toReal (dot (xcross (XA i).u (XA i).v) ((XA i).p - c0x)) := by
  obtain ⟨t, _, rfl⟩ := (mem_carrier_iff (XA i)).mp hz
  obtain ⟨hu, hv, _⟩ := A_planes i
  rw [← inner_ev, ev_sub, inner_sub_right, inner_sub_right, inner_ev, inner_fpoint, c0, inner_ev]
  simp only [Fin.sum_univ_two, XPar.sv, Matrix.cons_val_zero, Matrix.cons_val_one, hu, hv, toReal_zero]
  ring

theorem c0_not_mem (i : Fin 30) : c0 ∉ (FA i).carrier := by
  intro h
  have := plane_value i h
  rw [sub_self, inner_zero_right] at this
  exact toReal_ne_zero (A_planes i).2.2 this.symm

theorem same_face (i : Fin 30) {z₁ z₂ : Space} (h₁ : z₁ ∈ (FA i).carrier) (h₂ : z₂ ∈ (FA i).carrier) {l : ℝ}
    (hl : z₂ - c0 = l • (z₁ - c0)) : z₁ = z₂ := by
  have e1 := plane_value i h₁
  have e2 := plane_value i h₂
  rw [hl, inner_smul_right, e1] at e2
  have hne := toReal_ne_zero (A_planes i).2.2
  have : l = 1 := by
    have := mul_right_cancel₀ hne (e2.trans (one_mul _).symm)
    exact this
  rw [this, one_smul, sub_left_inj] at hl
  exact hl.symm

/-! ## Two faces -/

theorem A_sph_all : SPA.all (fun e => sphOK e.2 (XA e.1.1) (XA e.1.2)) = true := by decide +kernel

theorem A_sph_cover : ∀ i j : Fin 30, i < j → ∃ e ∈ SPA, e.1 = (i, j) := by decide +kernel

/-- two points of the faces on one ray from the centre are equal -/
theorem faces_ray {i j : Fin 30} {z₁ z₂ : Space} (h₁ : z₁ ∈ (FA i).carrier) (h₂ : z₂ ∈ (FA j).carrier)
    {l : ℝ} (hl0 : 0 < l) (hl : z₂ - c0 = l • (z₁ - c0)) : z₁ = z₂ := by
  have key : ∀ i j : Fin 30, i < j → ∀ z₁ z₂ : Space, z₁ ∈ (FA i).carrier → z₂ ∈ (FA j).carrier →
      ∀ l : ℝ, 0 < l → z₂ - c0 = l • (z₁ - c0) → z₁ = z₂ := by
    intro i j hij z₁ z₂ h₁ h₂ l hl0 hl
    obtain ⟨e, he, hej⟩ := A_sph_cover i j hij
    have := List.all_eq_true.mp A_sph_all e he
    rw [hej] at this
    exact sph_sound this h₁ h₂ hl0 hl
  rcases lt_trichotomy i j with h | rfl | h
  · exact key i j h z₁ z₂ h₁ h₂ l hl0 hl
  · exact same_face i h₁ h₂ hl
  · have hl' : z₁ - c0 = l⁻¹ • (z₂ - c0) := by rw [hl, smul_smul, inv_mul_cancel₀ hl0.ne', one_smul]
    exact (key j i h z₂ z₁ h₂ h₁ l⁻¹ (inv_pos.mpr hl0) hl').symm

/-- **the frontier of GET A is homeomorphic to the sphere** -/
theorem PA_sphere : Nonempty (frontier PA ≃ₜ Metric.sphere (0 : Space) 1) := by
  apply sphere_of_radial isCompact_PA c0_mem
  · rw [PA_frontier]
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact c0_not_mem i hi
  · intro z₁ h₁ z₂ h₂ l hl0 hl
    rw [PA_frontier] at h₁ h₂
    obtain ⟨i, hi⟩ := mem_iUnion.mp h₁
    obtain ⟨j, hj⟩ := mem_iUnion.mp h₂
    exact faces_ray hi hj hl0 hl

end GET.A
