import Mathlib

theorem Conjectures.Cuts.Refutea4b3e0c6d8e4088a3078ee57 : ¬ (by
    classical
    exact ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      (Finset.univ.gcd (fun x : Fin n × Fin n => A x.1 x.2)) ∣ A.det) := by
  intro h
  have h0 := h 0 (0 : Matrix (Fin 0) (Fin 0) ℤ)
  simpa using h0
