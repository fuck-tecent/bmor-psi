import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeMarkedPrimitiveLoss : (by
  classical
  exact
    let R : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ d : ℕ, 0 < d → R (d*a*(d*b)*(d*(a+b))) * R (Nat.gcd d (a*b*(a+b))) = R d * R (a*b*(a+b))) := by
  intro R a b ha hb d hd
  have he : (d*a*(d*b)*(d*(a+b))).primeFactors =
      d.primeFactors ∪ (a*b*(a+b)).primeFactors := by
    simp only [Nat.primeFactors_mul (by positivity : d*a*(d*b) ≠ 0)
      (by positivity : d*(a+b) ≠ 0), Nat.primeFactors_mul (by positivity : d*a ≠ 0)
      (by positivity : d*b ≠ 0), Nat.primeFactors_mul hd.ne' ha.ne',
      Nat.primeFactors_mul hd.ne' hb.ne', Nat.primeFactors_mul hd.ne' (by positivity : a+b ≠ 0),
      Nat.primeFactors_mul (by positivity : a*b ≠ 0) (by positivity : a+b ≠ 0),
      Nat.primeFactors_mul ha.ne' hb.ne']
    ext p
    simp only [Finset.mem_union]
    tauto
  dsimp only [R]
  rw [he, Nat.primeFactors_gcd hd.ne' (by positivity), Finset.prod_union_inter]
