module

public import GET.A.Contact

@[expose] public section

/-! Kernel check: every contact between a cell of GET A and a cell of a neighbouring lattice translate is empty or
lies in one face of GET A (26 × 16 × 16 cell pairs). -/

namespace GET.A

/-- every contact between a cell of `PA` and a cell of a neighbouring translate lies in a face of `PA` -/
theorem A_contacts : ∀ a ∈ L3, ∀ b ∈ L3, ∀ c ∈ L3, ¬ (a = 0 ∧ b = 0 ∧ c = 0) →
    ∀ i j : Fin 16, contactOK (CA i) ((CA j).shift (lv ![a, b, c])) = true := by decide +kernel

end GET.A
