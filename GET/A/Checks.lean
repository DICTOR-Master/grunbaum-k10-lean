module

public import GET.A.Data

@[expose] public section

/-! Kernel checks of the exact facts of GET A and GET B (pilot). Every proof is `decide +kernel`. -/

namespace GET.A

section A

theorem A_faces_boundary : facesAreBoundary cellsA facesA = true := by decide +kernel

theorem A_nfaces : facesA.length = 30 := by decide +kernel

theorem A_zones : ∀ c : Fin 6, zoneSize facesA c = 10 := by decide +kernel

theorem A_edgeManifold : edgeManifold facesA = true := by decide +kernel

theorem A_V : nVertices facesA = 32 := by decide +kernel

theorem A_E : nSides facesA = 60 := by decide +kernel

theorem A_adjacent : adjacentNotCoplanar facesA = true := by decide +kernel

theorem A_vol : volEqCovol cellsA basisB = true := by decide +kernel

theorem A_vol_value : covol basisB = ⟨20, 32⟩ := by decide +kernel

theorem A_match : faceMatch facesA basisB matchA = true := by decide +kernel

theorem A_star : starFromCentre facesA = true := by decide +kernel

theorem A_cells_separated : cellsSeparated cellsA = true := by decide +kernel

end A

section B

end B

end GET.A
