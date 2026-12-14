import Mathlib

private theorem compare_maxima {X : Type} (P : Finset X) (hP : P.Nonempty) (f g : X → ℝ) :
    P.sup' hP f < P.sup' hP g ↔ ∃ p ∈ P, ∀ x ∈ P, f x < g p := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup' hP g
    exact ⟨p, hp, fun x hx => (Finset.le_sup' f hx).trans_lt (he ▸ h)⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' hP f
    rw [he]
    exact (h x hx).trans_le (Finset.le_sup' g hp)

theorem Conjectures.PrimeCertificateComplexity.ThreeRuntimeWitnesses : (by
  classical
  exact
    ∀ (X Y : Type) (P : Finset X) (B : Finset Y) (hP : P.Nonempty) (hB : B.Nonempty)
      (gen miller fastGen : X → ℝ) (check fastCheck : Y → ℝ),
     (P.sup' hP gen < P.sup' hP miller ∧ P.sup' hP gen < P.sup' hP fastGen ∧
      B.sup' hB check < B.sup' hB fastCheck) ↔
     ((∃ p ∈ P, ∀ x ∈ P, gen x < miller p) ∧
      (∃ p ∈ P, ∀ x ∈ P, gen x < fastGen p) ∧
      (∃ y ∈ B, ∀ x ∈ B, check x < fastCheck y))) := by
  intro X Y P B hP hB gen miller fastGen check fastCheck
  simp only [compare_maxima]
