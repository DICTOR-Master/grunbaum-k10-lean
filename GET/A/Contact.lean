module

public import GET.A.Cover

@[expose] public section

/-!
# Contacts between cells

Generic tools for the frontier and the meeting of faces: parallelograms are convex and contain their corners; a point
of a cell (or parallelogram) that is extreme along a normal has its parameters fixed in the directions where the normal
is not orthogonal. The exact test `contactOK c d` decides that two cells either do not meet, or meet inside one face
of GET A; `contact_sound` is its soundness.
-/

namespace GET.A

open ZPhi GrunbaumK10 Set MeasureTheory

open scoped Pointwise

/-! ## Parallelograms -/

/-! ## Extreme parameters -/

/-! ## Points of a cell -/

/-! ## Forced parameters -/

/-! ## The contact test -/

/-- every allowed corner of `c` is a corner of one face of GET A -/
def subInFace (c d : Cell) : Bool :=
  (List.finRange 30).any fun f => allB3.all fun b =>
    !consistent c d b || (List.finRange 4).any fun a => decide ((XA f).corners a = cpt c b)

/-- the contact test: no contact, or the contact lies in one face of GET A -/
def contactOK (c d : Cell) : Bool := strictSep c d || conflict c d || subInFace c d

theorem contact_sound {c d : Cell} (h : contactOK c d = true) : cellSet c ∩ cellSet d ⊆ ⋃ i, (FA i).carrier := by
  rintro z ⟨hc, hd⟩
  obtain ⟨t, ht, rfl⟩ := mem_cellSet.mp hc
  have hd' : cpoint c t ∈ cellSet d := hd
  have hF1 : ∀ k, F1 c d k = true → t k = 1 := by
    intro k hk
    simp only [F1, List.any_eq_true] at hk
    obtain ⟨xy, _, hxy⟩ := hk
    exact (force_sound ht hd' k).1 hxy
  have hF0 : ∀ k, F0 c d k = true → t k = 0 := by
    intro k hk
    simp only [F0, List.any_eq_true] at hk
    obtain ⟨xy, _, hxy⟩ := hk
    exact (force_sound ht hd' k).2 hxy
  simp only [contactOK, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exfalso
    simp only [strictSep, List.any_eq_true, Bool.or_eq_true] at h
    obtain ⟨xy, _, hxy⟩ := h
    have b1 := cell_bounds (nrm xy.1 xy.2) c hc
    have b2 := cell_bounds (nrm xy.1 xy.2) d hd
    rcases hxy with hxy | hxy
    · have := pos_sound hxy; rw [toReal_sub] at this; linarith [b1.2, b2.1]
    · have := pos_sound hxy; rw [toReal_sub] at this; linarith [b1.1, b2.2]
  · exfalso
    simp only [conflict, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨k, _, h1, h0⟩ := h
    have := hF1 k h1; have := hF0 k h0; linarith
  · simp only [subInFace, List.any_eq_true, List.all_eq_true] at h
    obtain ⟨f, _, hf⟩ := h
    refine mem_iUnion.mpr ⟨f, ?_⟩
    have hS := convex_carrier (FA f)
    have hcorner : ∀ b : Fin 3 → Bool, (∀ k, F1 c d k = true → b k = true) → (∀ k, F0 c d k = true → b k = false) →
        cpoint c (fun k => if b k then 1 else 0) ∈ (FA f).carrier := by
      intro b hb1 hb0
      have hcons : consistent c d b = true := by
        simp only [consistent, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        intro k _
        constructor
        · by_cases g : F1 c d k = true
          · exact Or.inr (hb1 k g)
          · exact Or.inl (Bool.eq_false_iff.mpr g)
        · by_cases g : F0 c d k = true
          · exact Or.inr (by rw [hb0 k g])
          · exact Or.inl (Bool.eq_false_iff.mpr g)
      have := hf b (mem_allB3 b)
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at this
      rcases this with hc' | ⟨a, _, ha⟩
      · rw [hcons] at hc'; exact absurd hc' (by decide)
      · rw [← ev_cpt, ← ha, ← XPar.toPar_corners]
        exact corner_mem_carrier _ a
    -- three steps
    show ev (posn c.p) + (t 0 • ax c.i + t 1 • ax c.j + t 2 • ax c.k) ∈ (FA f).carrier
    have e0 : ev (posn c.p) + (t 0 • ax c.i + t 1 • ax c.j + t 2 • ax c.k) =
        (ev (posn c.p) + (t 1 • ax c.j + t 2 • ax c.k)) + t 0 • ax c.i := by abel
    rw [e0]
    refine step_mem hS (ht 0) (hF1 0) (hF0 0) fun b0 hb0 hc0 => ?_
    have e1 : ev (posn c.p) + (t 1 • ax c.j + t 2 • ax c.k) + (if b0 then (1 : ℝ) else 0) • ax c.i =
        (ev (posn c.p) + ((if b0 then (1 : ℝ) else 0) • ax c.i + t 2 • ax c.k)) + t 1 • ax c.j := by abel
    rw [e1]
    refine step_mem hS (ht 1) (hF1 1) (hF0 1) fun b1 hb1 hc1 => ?_
    have e2 : ev (posn c.p) + ((if b0 then (1 : ℝ) else 0) • ax c.i + t 2 • ax c.k) +
        (if b1 then (1 : ℝ) else 0) • ax c.j =
        (ev (posn c.p) + ((if b0 then (1 : ℝ) else 0) • ax c.i + (if b1 then (1 : ℝ) else 0) • ax c.j)) +
          t 2 • ax c.k := by abel
    rw [e2]
    refine step_mem hS (ht 2) (hF1 2) (hF0 2) fun b2 hb2 hc2 => ?_
    have := hcorner ![b0, b1, b2]
      (fun k hk => by fin_cases k <;> simp_all) (fun k hk => by fin_cases k <;> simp_all)
    convert this using 1
    show _ = ev (posn c.p) + ((if b0 then (1 : ℝ) else 0) • ax c.i + (if b1 then (1 : ℝ) else 0) • ax c.j +
      (if b2 then (1 : ℝ) else 0) • ax c.k)
    abel

end GET.A
