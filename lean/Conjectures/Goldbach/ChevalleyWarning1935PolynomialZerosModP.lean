import Mathlib

theorem Conjectures.Goldbach.ChevalleyWarning1935PolynomialZerosModP : (letI := Classical.propDecidable;
∀ (p : ℕ) (hp : Nat.Prime p),
  haveI : Fact (Nat.Prime p) := ⟨hp⟩;
  ∀ (n : ℕ) (f : MvPolynomial (Fin n) (ZMod p)),
    1 ≤ n → f.totalDegree < n →
    p ∣ (Finset.univ.filter (fun x : Fin n → ZMod p => MvPolynomial.eval x f = 0)).card) := by
  classical
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  intro n f _ hd
  have h := char_dvd_card_solutions (K := ZMod p) p (f := f) (by simpa using hd)
  rw [Fintype.card_subtype] at h
  convert h using 1
  congr 1
  ext x
  simp
