module

public import GET.A.Checks

@[expose] public section

/-! Pilot bridge from the exact checks to `ℝ`: volume = covolume as an identity of real determinants (GET A). -/

namespace GET.A

open ZPhi

/-- every cell of GET A has a non-zero determinant of decided sign -/
theorem A_cell_signs : cellsA.all (fun c => pos (D c.i c.j c.k) || pos (-(D c.i c.j c.k))) = true := by
  decide +kernel

theorem A_basis_shape : basisB = [basisB[0]!, basisB[1]!, basisB[2]!] := by decide +kernel

theorem A_basis_sign :
    pos (det3 (posn basisB[0]!) (posn basisB[1]!) (posn basisB[2]!)) = true ∨
    pos (-(det3 (posn basisB[0]!) (posn basisB[1]!) (posn basisB[2]!))) = true := by
  right; decide +kernel

/-- **volume = covolume for GET A, over `ℝ`**: the sum of `|det(eᵢ, eⱼ, eₖ)|` over the 16 cells equals
`|det|` of the lattice basis (both are `20 + 32 φ`). -/
theorem A_volume_eq_covolume_real :
    (cellsA.map fun c => |(rmat (axis c.i) (axis c.j) (axis c.k)).det|).sum =
      |(rmat (posn basisB[0]!) (posn basisB[1]!) (posn basisB[2]!)).det| := by
  have hv := A_vol
  simp only [volEqCovol, beq_iff_eq] at hv
  have hcov : covol basisB = zabs (det3 (posn basisB[0]!) (posn basisB[1]!) (posn basisB[2]!)) := by
    rw [A_basis_shape]; rfl
  rw [toReal_det3, ← toReal_zabs A_basis_sign, ← hcov, ← hv, toReal_lsum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  have h : pos (D c.i c.j c.k) = true ∨ pos (-(D c.i c.j c.k)) = true := by
    have := A_cell_signs
    rw [List.all_eq_true] at this
    simpa using this c hc
  simp only [Function.comp_apply, cellVol]
  rw [toReal_zabs h, toReal_det3]
  rfl

/-- the common value, `20 + 32 φ` -/
theorem A_covolume_value :
    |(rmat (posn basisB[0]!) (posn basisB[1]!) (posn basisB[2]!)).det| = 20 + 32 * Real.goldenRatio := by
  rw [toReal_det3, ← toReal_zabs A_basis_sign]
  have : zabs (det3 (posn basisB[0]!) (posn basisB[1]!) (posn basisB[2]!)) = ⟨20, 32⟩ := by decide +kernel
  rw [this]; simp [toReal]

end GET.A
