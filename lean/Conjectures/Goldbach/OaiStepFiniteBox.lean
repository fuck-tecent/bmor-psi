import Mathlib

theorem Conjectures.Goldbach.OaiStepFiniteBox : (by
  classical
  exact
    ∀ (T : Set (ℕ × ℕ × ℕ)) (N : ℕ), (∀ a b c, (a,b,c) ∈ T → a+b=c ∧ c≤N) → T.Finite) := by
  intro T N h
  apply ((Set.finite_Iic N).prod ((Set.finite_Iic N).prod (Set.finite_Iic N))).subset
  rintro ⟨a,b,c⟩ ht
  obtain ⟨he, hc⟩ := h a b c ht
  exact ⟨show a ≤ N by omega, show b ≤ N by omega, hc⟩
