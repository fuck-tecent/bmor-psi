import Mathlib
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.SimultaneousApproximation

private theorem finite_denominators_of_product_bound
    {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (productEstimate : ∀ {δ : ℝ}, 0 < δ →
      Set.Finite {q : ℤ | 1 ≤ q ∧ ∃ p : Fin n → ℤ,
        (q : ℝ) ^ (1 + δ) * ∏ i, |(q : ℝ) * α i - (p i : ℝ)| < 1}) :
    Set.Finite {q : ℕ | 0 < q ∧ ∀ i, ∃ p : ℤ,
      |(q : ℝ) * α i - (p : ℝ)| < (q : ℝ) ^ (-(1 : ℝ) / n - ε)} := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hδ : 0 < (n : ℝ) * ε := mul_pos hn' hε
  have hs := productEstimate hδ
  apply (hs.preimage Int.ofNat_injective.injOn).subset
  rintro q ⟨hq, happrox⟩
  choose p hp using happrox
  change 1 ≤ (q : ℤ) ∧ ∃ p : Fin n → ℤ, _ 
  refine ⟨by exact_mod_cast (show 1 ≤ q from hq), p, ?_⟩
  push_cast
  let err (i : Fin n) : ℝ := |(q : ℝ) * α i - (p i : ℝ)|
  let t : ℝ := -(1 : ℝ) / n - ε
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hprod : (∏ i, err i) < ((q : ℝ) ^ t) ^ n := by
    by_cases hz : ∃ i, err i = 0
    · obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
      exact pow_pos (Real.rpow_pos_of_pos hq' t) _
    · have hpos (i : Fin n) : 0 < err i :=
        lt_of_le_of_ne (abs_nonneg _) (fun he => hz ⟨i, he.symm⟩)
      simpa using Finset.prod_lt_prod_of_nonempty₀ (s := Finset.univ)
        (f := err) (g := fun _ => (q : ℝ) ^ t)
        (fun i _ => hpos i) (fun i _ => hp i)
        ⟨(⟨0, hn⟩ : Fin n), Finset.mem_univ _⟩
  have hexp : (1 + (n : ℝ) * ε) + t * (n : ℝ) = 0 := by
    dsimp [t]
    field_simp [ne_of_gt hn']
    <;> ring
  change (q : ℝ) ^ (1 + (n : ℝ) * ε) * (∏ i, err i) < 1
  calc
    _ < (q : ℝ) ^ (1 + (n : ℝ) * ε) * ((q : ℝ) ^ t) ^ n :=
      mul_lt_mul_of_pos_left hprod (Real.rpow_pos_of_pos hq' _)
    _ = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq'.le, ← Real.rpow_add hq', hexp,
        Real.rpow_zero]


theorem Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation : (letI := Classical.propDecidable;
∀ (n : ℕ), 1 ≤ n →
  ∀ (α : Fin n → ℝ),
    (∀ i : Fin n, IsAlgebraic ℚ (α i)) →
    (∀ (b0 : ℚ) (b : Fin n → ℚ),
      (b0 : ℝ) + Finset.sum Finset.univ (fun i : Fin n => (b i : ℝ) * α i) = 0 →
      b0 = 0 ∧ ∀ i : Fin n, b i = 0) →
    ∀ ε : ℝ, 0 < ε →
      Set.Finite {q : ℕ | 0 < q ∧
        ∀ i : Fin n, ∃ p : ℤ, |(q : ℝ) * α i - (p : ℝ)| < (q : ℝ) ^ (-(1 : ℝ) / (n : ℝ) - ε)}) := by
  classical
  intro n hn α halg hind ε hε
  exact finite_denominators_of_product_bound hn α hε
    (fun hδ => Real.finite_setOf_mul_prod_dist_lt_aux halg hind hδ)
