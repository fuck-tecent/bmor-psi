import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Dispersion3Part1
namespace Conjectures.Goldbach.Maynard11over21
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
section Dispersion3
private lemma dispersionS2_conj (a : ℤ) (Q R M N : ℝ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) :
    starRingEnd ℂ (dispersionS2 a Q R M N lam α) =
      ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
        ∑ r₁ ∈ (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs),
          ∑ r₂ ∈ (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs),
            (lam q r₁ * starRingEnd ℂ (lam q r₂) / (((q * r₁).totient : ℕ) : ℂ)) *
            ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
              ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂)),
                α n₁ * starRingEnd ℂ (α n₂) *
                ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter
                    (fun m : ℕ => ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧ Nat.Coprime m r₁),
                  SwitchSqrt.bumpC ((m : ℝ) / M) := by
  unfold dispersionS2
  rw [map_sum]
  apply Finset.sum_congr rfl; intro q _
  rw [map_mul, Complex.conj_ofReal]
  apply congrArg (fun z : ℂ => ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * z)
  rw [map_sum]
  conv_lhs => arg 2; ext r₁; rw [map_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r₁ _
  apply Finset.sum_congr rfl; intro r₂ _
  rw [map_mul, map_div₀, map_mul, starRingEnd_self_apply, Complex.conj_natCast, mul_comm (starRingEnd ℂ (lam q r₂))]
  apply congrArg (fun z : ℂ => (lam q r₁ * starRingEnd ℂ (lam q r₂) / (((q * r₁).totient : ℕ) : ℂ)) * z)
  rw [map_sum]
  conv_lhs => arg 2; ext n₁; rw [map_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro n₁ _
  apply Finset.sum_congr rfl; intro n₂ _
  rw [map_mul, map_mul, starRingEnd_self_apply, mul_comm (starRingEnd ℂ (α n₂))]
  apply congrArg (fun z : ℂ => α n₁ * starRingEnd ℂ (α n₂) * z)
  rw [map_sum]
  apply Finset.sum_congr rfl; intro m _
  exact Complex.conj_ofReal _


private lemma dispersion_quad_per_q (a : ℤ) (R M N : ℝ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ)
    {q : ℕ} (hqa : Nat.Coprime q a.natAbs) :
    (∑ m ∈ Finset.Icc 1 (⌊3 * M⌋₊ + 1),
      ((SwitchSqrt.bumpFun ((m : ℝ) / M) : ℝ) : ℂ) *
      ((‖∑ r ∈ (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs),
          lam q r * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)‖ : ℂ) ^ 2)) =
      (∑ r₁ ∈ (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs),
        ∑ r₂ ∈ (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs),
          (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ))) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂)),
              α n₁ * starRingEnd ℂ (α n₂) *
              ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ => Nat.Coprime m (q * r₁ * r₂)),
                SwitchSqrt.bumpC ((m : ℝ) / M)) -
      (∑ r₁ ∈ (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs),
        ∑ r₂ ∈ (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs),
          (lam q r₁ * starRingEnd ℂ (lam q r₂) / (((q * r₂).totient : ℕ) : ℂ)) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂)),
              α n₁ * starRingEnd ℂ (α n₂) *
              ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter
                  (fun m : ℕ => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ Nat.Coprime m r₂),
                SwitchSqrt.bumpC ((m : ℝ) / M)) -
      (∑ r₁ ∈ (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs),
        ∑ r₂ ∈ (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs),
          (lam q r₁ * starRingEnd ℂ (lam q r₂) / (((q * r₁).totient : ℕ) : ℂ)) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂)),
              α n₁ * starRingEnd ℂ (α n₂) *
              ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter
                  (fun m : ℕ => ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧ Nat.Coprime m r₁),
                SwitchSqrt.bumpC ((m : ℝ) / M)) +
      (∑ r₁ ∈ (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs),
        ∑ r₂ ∈ (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs),
          (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
              α n₁ * starRingEnd ℂ (α n₂) *
              ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
                  ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
                  ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a),
                SwitchSqrt.bumpC ((m : ℝ) / M)) := by
  let X_m : ℕ := ⌊3 * M⌋₊ + 1
  let Rset := (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs)

  have hm_restrict : (∑ m ∈ Finset.Icc 1 X_m,
        ((SwitchSqrt.bumpFun ((m : ℝ) / M) : ℝ) : ℂ) *
        ((‖∑ r ∈ Rset, lam q r * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)‖ : ℂ) ^ 2)) =
      ∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ => Nat.Coprime m q),
        SwitchSqrt.bumpC ((m : ℝ) / M) *
        ((‖∑ r ∈ Rset, lam q r * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)‖ : ℂ) ^ 2) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro m _
    by_cases hmq : Nat.Coprime m q
    · rw [ite_eq_left hmq]; rfl
    · rw [ite_eq_right hmq]
      have hz : (∑ r ∈ Rset, lam q r * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)) = 0 := by
        apply Finset.sum_eq_zero; intro r hr
        have hra : Nat.Coprime r a.natAbs := (Finset.mem_filter.mp hr).2
        have hnz : (∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)) = 0 := by
          apply Finset.sum_eq_zero; intro n _
          rw [apWeightC_eq_zero_of_not_coprime hqa hra (Or.inl hmq), mul_zero]
        rw [hnz, mul_zero]
      rw [hz, norm_zero, Complex.ofReal_zero, zero_pow (by decide), mul_zero]
  rw [hm_restrict]
  let A : ℕ → ℕ → ℕ → ℂ := fun m r n => if ((q * r : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) - a then 1 else 0
  let B : ℕ → ℕ → ℂ := fun m r => if Nat.Coprime m r then (1 : ℂ) / ((q * r).totient : ℂ) else 0
  have hUV : ∀ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ => Nat.Coprime m q),
      (∑ r ∈ Rset, lam q r * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)) =
      (∑ r ∈ Rset, lam q r * ∑ n ∈ (dyadicIoc N).filter (fun n : ℕ => Nat.Coprime n (q * r)), α n * A m r n) -
      (∑ r ∈ Rset, lam q r * ∑ n ∈ (dyadicIoc N).filter (fun n : ℕ => Nat.Coprime n (q * r)), α n * B m r) := by
    intro m hm
    have hmq : Nat.Coprime m q := (Finset.mem_filter.mp hm).2
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r hr
    have hra : Nat.Coprime r a.natAbs := (Finset.mem_filter.mp hr).2
    rw [← mul_sub]; congr 1
    rw [← Finset.sum_sub_distrib]
    have hfilt_n : (∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)) =
        ∑ n ∈ (dyadicIoc N).filter (fun n : ℕ => Nat.Coprime n (q * r)), α n * apWeightC a (q * r) (m * n) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro n _
      by_cases hn : Nat.Coprime n (q * r)
      · rw [ite_eq_left hn]
      · rw [ite_eq_right hn, apWeightC_eq_zero_of_not_coprime hqa hra (Or.inr hn), mul_zero]
    rw [hfilt_n]
    apply Finset.sum_congr rfl; intro n hn
    rw [apWeightC_split_coprime hmq (Finset.mem_filter.mp hn).2]; dsimp only [A, B]; ring
  have hexp_m : (∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ => Nat.Coprime m q),
        SwitchSqrt.bumpC ((m : ℝ) / M) *
        ((‖∑ r ∈ Rset, lam q r * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)‖ : ℂ) ^ 2)) =
      (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ => Nat.Coprime m q),
              SwitchSqrt.bumpC ((m : ℝ) / M) * (B m r₁ * starRingEnd ℂ (B m r₂))) -
      (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ => Nat.Coprime m q),
              SwitchSqrt.bumpC ((m : ℝ) / M) * (A m r₁ n₁ * starRingEnd ℂ (B m r₂))) -
      (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ => Nat.Coprime m q),
              SwitchSqrt.bumpC ((m : ℝ) / M) * (B m r₁ * starRingEnd ℂ (A m r₂ n₂))) +
      (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ => Nat.Coprime m q),
              SwitchSqrt.bumpC ((m : ℝ) / M) * (A m r₁ n₁ * starRingEnd ℂ (A m r₂ n₂))) := by
    have hnorm_eq : ∀ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ => Nat.Coprime m q),
        SwitchSqrt.bumpC ((m : ℝ) / M) *
          ((‖∑ r ∈ Rset, lam q r * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)‖ : ℂ) ^ 2) =
        ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂)),
              α n₁ * starRingEnd ℂ (α n₂) *
              (SwitchSqrt.bumpC ((m : ℝ) / M) *
                ((B m r₁ * starRingEnd ℂ (B m r₂)) - (A m r₁ n₁ * starRingEnd ℂ (B m r₂)) -
                 (B m r₁ * starRingEnd ℂ (A m r₂ n₂)) + (A m r₁ n₁ * starRingEnd ℂ (A m r₂ n₂)))) := by
      intro m hm
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hUV m hm]
      set U := ∑ r ∈ Rset, lam q r * ∑ n ∈ (dyadicIoc N).filter (fun n : ℕ => Nat.Coprime n (q * r)), α n * A m r n
      set V := ∑ r ∈ Rset, lam q r * ∑ n ∈ (dyadicIoc N).filter (fun n : ℕ => Nat.Coprime n (q * r)), α n * B m r
      have hsub : U - V = ∑ r ∈ Rset, lam q r *
          ∑ n ∈ (dyadicIoc N).filter (fun n : ℕ => Nat.Coprime n (q * r)), α n * (A m r n - B m r) := by
        dsimp only [U, V]; rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro r _; rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; apply Finset.sum_congr rfl; intro n _; ring
      rw [hsub, map_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r₁ _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r₂ _
      rw [map_mul, map_sum]
      have hrew : SwitchSqrt.bumpC ((m : ℝ) / M) *
          ((lam q r₁ * ∑ n ∈ (dyadicIoc N).filter (fun n : ℕ => Nat.Coprime n (q * r₁)), α n * (A m r₁ n - B m r₁)) *
           (starRingEnd ℂ (lam q r₂) * ∑ n ∈ (dyadicIoc N).filter (fun n : ℕ => Nat.Coprime n (q * r₂)), starRingEnd ℂ (α n * (A m r₂ n - B m r₂)))) =
          (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
            (((∑ n ∈ (dyadicIoc N).filter (fun n : ℕ => Nat.Coprime n (q * r₁)), α n * (A m r₁ n - B m r₁)) *
              (∑ n ∈ (dyadicIoc N).filter (fun n : ℕ => Nat.Coprime n (q * r₂)), starRingEnd ℂ (α n * (A m r₂ n - B m r₂)))) *
             SwitchSqrt.bumpC ((m : ℝ) / M)) := by ring
      rw [hrew]
      apply congrArg (fun z : ℂ => (lam q r₁ * starRingEnd ℂ (lam q r₂)) * z)
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro n₁ _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro n₂ _
      rw [map_mul, map_sub]; ring
    rw [Finset.sum_congr rfl hnorm_eq]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r₁ _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r₂ _
    rw [← mul_sub, ← mul_sub, ← mul_add, ← Finset.mul_sum]; congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro n₁ _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro n₂ _
    rw [← mul_sub, ← mul_sub, ← mul_add, ← Finset.mul_sum]; congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _; ring
  rw [hexp_m]

  have h1 : (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ => Nat.Coprime m q),
              SwitchSqrt.bumpC ((m : ℝ) / M) * (B m r₁ * starRingEnd ℂ (B m r₂))) =
      ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ))) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ => Nat.Coprime m (q * r₁ * r₂)),
              SwitchSqrt.bumpC ((m : ℝ) / M) := by
    apply Finset.sum_congr rfl; intro r₁ _
    apply Finset.sum_congr rfl; intro r₂ _
    conv_rhs => rw [div_eq_mul_inv, mul_assoc, Finset.mul_sum]
    apply congrArg (fun z : ℂ => (lam q r₁ * starRingEnd ℂ (lam q r₂)) * z)
    apply Finset.sum_congr rfl; intro n₁ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n₂ _
    conv_rhs => rw [mul_left_comm]
    apply congrArg (fun z : ℂ => α n₁ * starRingEnd ℂ (α n₂) * z)
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro m _
    dsimp only [B]
    have hcop_iff : Nat.Coprime m (q * r₁ * r₂) ↔ Nat.Coprime m q ∧ Nat.Coprime m r₁ ∧ Nat.Coprime m r₂ := by
      rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, and_assoc]
    by_cases hmq : Nat.Coprime m q
    · by_cases hmr1 : Nat.Coprime m r₁
      · by_cases hmr2 : Nat.Coprime m r₂
        · have hall : Nat.Coprime m (q * r₁ * r₂) := hcop_iff.mpr ⟨hmq, hmr1, hmr2⟩
          rw [ite_eq_left hmq, ite_eq_left hmr1, ite_eq_left hmr2, ite_eq_left hall, map_div₀, map_one, Complex.conj_natCast]; ring
        · have hnot : ¬ Nat.Coprime m (q * r₁ * r₂) := fun h => hmr2 (hcop_iff.mp h).2.2
          rw [ite_eq_left hmq, ite_eq_left hmr1, ite_eq_right hmr2, ite_eq_right hnot, map_zero, mul_zero, mul_zero]
      · have hnot : ¬ Nat.Coprime m (q * r₁ * r₂) := fun h => hmr1 (hcop_iff.mp h).2.1
        rw [ite_eq_left hmq, ite_eq_right hmr1, ite_eq_right hnot, zero_mul, mul_zero]
    · have hnot : ¬ Nat.Coprime m (q * r₁ * r₂) := fun h => hmq (hcop_iff.mp h).1
      rw [ite_eq_right hmq, ite_eq_right hnot]
  have h2 : (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ => Nat.Coprime m q),
              SwitchSqrt.bumpC ((m : ℝ) / M) * (A m r₁ n₁ * starRingEnd ℂ (B m r₂))) =
      ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        (lam q r₁ * starRingEnd ℂ (lam q r₂) / (((q * r₂).totient : ℕ) : ℂ)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 X_m).filter
                (fun m : ℕ => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ Nat.Coprime m r₂),
              SwitchSqrt.bumpC ((m : ℝ) / M) := by
    apply Finset.sum_congr rfl; intro r₁ _
    apply Finset.sum_congr rfl; intro r₂ _
    conv_rhs => rw [div_eq_mul_inv, mul_assoc, Finset.mul_sum]
    apply congrArg (fun z : ℂ => (lam q r₁ * starRingEnd ℂ (lam q r₂)) * z)
    apply Finset.sum_congr rfl; intro n₁ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n₂ _
    conv_rhs => rw [mul_left_comm]
    apply congrArg (fun z : ℂ => α n₁ * starRingEnd ℂ (α n₂) * z)
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro m _
    dsimp only [A, B]
    by_cases h1d : ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a
    · have hmq : Nat.Coprime m q := dvd_sub_implies_coprime_left hqa h1d
      by_cases hmr2 : Nat.Coprime m r₂
      · rw [ite_eq_left hmq, ite_eq_left h1d, ite_eq_left hmr2, ite_eq_left ⟨h1d, hmr2⟩,
          map_div₀, map_one, Complex.conj_natCast]; ring
      · rw [ite_eq_left hmq, ite_eq_left h1d, ite_eq_right hmr2, ite_eq_right (fun h => hmr2 h.2),
          map_zero, mul_zero, mul_zero]
    · by_cases hmq : Nat.Coprime m q
      · rw [ite_eq_left hmq, ite_eq_right h1d, ite_eq_right (fun h : _ ∧ _ => h1d h.1), zero_mul, mul_zero]
      · rw [ite_eq_right hmq, ite_eq_right (fun h : _ ∧ _ => h1d h.1)]
  have h3 : (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ => Nat.Coprime m q),
              SwitchSqrt.bumpC ((m : ℝ) / M) * (B m r₁ * starRingEnd ℂ (A m r₂ n₂))) =
      ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        (lam q r₁ * starRingEnd ℂ (lam q r₂) / (((q * r₁).totient : ℕ) : ℂ)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 X_m).filter
                (fun m : ℕ => ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧ Nat.Coprime m r₁),
              SwitchSqrt.bumpC ((m : ℝ) / M) := by
    apply Finset.sum_congr rfl; intro r₁ _
    apply Finset.sum_congr rfl; intro r₂ _
    conv_rhs => rw [div_eq_mul_inv, mul_assoc, Finset.mul_sum]
    apply congrArg (fun z : ℂ => (lam q r₁ * starRingEnd ℂ (lam q r₂)) * z)
    apply Finset.sum_congr rfl; intro n₁ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n₂ _
    conv_rhs => rw [mul_left_comm]
    apply congrArg (fun z : ℂ => α n₁ * starRingEnd ℂ (α n₂) * z)
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro m _
    dsimp only [A, B]
    by_cases h2d : ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a
    · have hmq : Nat.Coprime m q := dvd_sub_implies_coprime_left hqa h2d
      by_cases hmr1 : Nat.Coprime m r₁
      · rw [ite_eq_left hmq, ite_eq_left hmr1, ite_eq_left h2d, ite_eq_left ⟨h2d, hmr1⟩, map_one]; ring
      · rw [ite_eq_left hmq, ite_eq_right hmr1, ite_eq_right (fun h : _ ∧ _ => hmr1 h.2), zero_mul, mul_zero]
    · by_cases hmq : Nat.Coprime m q
      · rw [ite_eq_left hmq, ite_eq_right h2d, ite_eq_right (fun h : _ ∧ _ => h2d h.1), map_zero, mul_zero, mul_zero]
      · rw [ite_eq_right hmq, ite_eq_right (fun h : _ ∧ _ => h2d h.1)]
  have h4 : (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ => Nat.Coprime m q),
              SwitchSqrt.bumpC ((m : ℝ) / M) * (A m r₁ n₁ * starRingEnd ℂ (A m r₂ n₂))) =
      ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ =>
                ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
                ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a),
              SwitchSqrt.bumpC ((m : ℝ) / M) := by
    apply Finset.sum_congr rfl; intro r₁ _
    apply Finset.sum_congr rfl; intro r₂ _
    apply congrArg (fun z : ℂ => (lam q r₁ * starRingEnd ℂ (lam q r₂)) * z)
    apply Finset.sum_congr rfl; intro n₁ _
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro n₂ _
    by_cases hn2 : Nat.Coprime n₂ (q * r₂)
    · by_cases hdiff : (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))
      · rw [ite_eq_left hn2, ite_eq_left ⟨hn2, hdiff⟩]
        apply congrArg (fun z : ℂ => α n₁ * starRingEnd ℂ (α n₂) * z)
        rw [Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro m _
        dsimp only [A]
        by_cases h12 : ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a
        · have hmq : Nat.Coprime m q := dvd_sub_implies_coprime_left hqa h12.1
          rw [ite_eq_left hmq, ite_eq_left h12.1, ite_eq_left h12.2, ite_eq_left h12, map_one, mul_one, mul_one]
        · rw [ite_eq_right h12]
          by_cases hmq : Nat.Coprime m q
          · rw [ite_eq_left hmq]
            by_cases hd1 : ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a
            · have hnd2 : ¬ (((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a) := fun h => h12 ⟨hd1, h⟩
              rw [ite_eq_left hd1, ite_eq_right hnd2, map_zero, mul_zero, mul_zero]
            · rw [ite_eq_right hd1, zero_mul, mul_zero]
          · rw [ite_eq_right hmq]
      · rw [ite_eq_left hn2, ite_eq_right (fun h => hdiff h.2)]
        have hz : (∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ => Nat.Coprime m q),
            SwitchSqrt.bumpC ((m : ℝ) / M) * (A m r₁ n₁ * starRingEnd ℂ (A m r₂ n₂))) = 0 := by
          apply Finset.sum_eq_zero; intro m _
          dsimp only [A]
          by_cases hd1 : ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a
          · have hnd2 : ¬ (((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a) :=
              fun hd2 => hdiff (dvd_sub_both_implies_dvd_diff hqa hd1 hd2)
            rw [ite_eq_left hd1, ite_eq_right hnd2, map_zero, mul_zero, mul_zero]
          · rw [ite_eq_right hd1, zero_mul, mul_zero]
        rw [hz, mul_zero]
    · rw [ite_eq_right hn2, ite_eq_right (fun h => hn2 h.1)]
  rw [h1, h2, h3, h4]


lemma h5Dispersion3_dispersion_quadratic_expansion (a : ℤ) (Q R M N : ℝ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) :
    ((∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        SwitchSqrt.bumpFun ((q : ℝ) / Q) *
        ∑ m ∈ Finset.Icc 1 (⌊3 * M⌋₊ + 1),
          SwitchSqrt.bumpFun ((m : ℝ) / M) *
          ‖∑ r ∈ (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs),
            lam q r * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)‖ ^ 2 : ℝ) : ℂ) =
      dispersionS1 a Q R M N lam α - dispersionS2 a Q R M N lam α -
      starRingEnd ℂ (dispersionS2 a Q R M N lam α) + dispersionS3 a Q R M N lam α := by
  rw [dispersionS2_conj]
  unfold dispersionS1 dispersionS2 dispersionS3
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  push_cast
  apply Finset.sum_congr rfl; intro q hq
  rw [← mul_sub, ← mul_sub, ← mul_add]
  exact congrArg (fun z : ℂ => ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * z)
    (dispersion_quad_per_q a R M N lam α (Finset.mem_filter.mp hq).2)


private noncomputable def d3BadTerm (a : ℤ) (x Q M L Δ : ℝ) (q r₁ r₂ n₁ n₂ m : ℕ) : ℝ :=
  if M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧
     Nat.Coprime n₁ (q * r₁) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
     ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
     ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
     (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ≤ L) ∧
     (((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ≤ L) ∧
     IsRoughGt (z0Param x) r₂ ∧ IsRoughGt (z0Param x) n₁ ∧
     ¬ dispersion3Good q r₁ r₂ n₁ n₂ Δ
  then L else 0

private lemma d3BadTerm_nonneg {a : ℤ} {x Q M L Δ : ℝ} (hL : 0 ≤ L) (q r₁ r₂ n₁ n₂ m : ℕ) :
    0 ≤ d3BadTerm a x Q M L Δ q r₁ r₂ n₁ n₂ m := by
  unfold d3BadTerm; split_ifs <;> linarith


private lemma d3_bad_push {a : ℤ} {x Q R M N L Δ : ℝ}
    (hL : 1 ≤ L) (hQ : (1 : ℝ) / 2 ≤ Q) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hMN_a : 2 * (a.natAbs : ℝ) < M * N)
    {lam : ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hlam_r : LamRoughSupported (z0Param x) lam) (hα_r : RoughSupported (z0Param x) α) :
    ‖∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
      ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ : ℕ => Nat.Coprime r₁ a.natAbs),
        ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs),
          (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ =>
                Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ dispersion3Good q r₁ r₂ n₁ n₂ Δ),
              α n₁ * starRingEnd ℂ (α n₂) *
              ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
                  ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
                  ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
                  dispersion3Trunc a L lam α q r₁ r₂ n₁ n₂ m),
                SwitchSqrt.bumpC ((m : ℝ) / M)‖ ≤
      ∑ m ∈ Finset.Icc 1 (⌊3 * M⌋₊ + 1), ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
        ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
          ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ : ℕ => Nat.Coprime r₁ a.natAbs),
            ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs),
              d3BadTerm a x Q M L Δ q r₁ r₂ n₁ n₂ m := by
  have hQ_pos : 0 < Q := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have hL_nn : 0 ≤ L := by linarith
  let X_q : ℕ := ⌊3 * Q⌋₊ + 1
  let X_m : ℕ := ⌊3 * M⌋₊ + 1
  let Qset := (Finset.Icc 1 X_q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let Rset := (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs)
  rw [← h5Dispersion3_sum_swap_6 Qset Rset Rset (dyadicIoc N) (dyadicIoc N) (Finset.Icc 1 X_m) (d3BadTerm a x Q M L Δ)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  by_cases hbq : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0
  · rw [hbq, Complex.ofReal_zero, zero_mul, norm_zero]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => d3BadTerm_nonneg hL_nn ..
  · have hqlo : Q / 2 < (q : ℝ) := (bumpFun_ne_zero_bounds hQ_pos hbq).1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (SwitchSqrt.bumpFun_le_one _)).trans ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ _ => ?_)
    by_cases hlam2 : lam q r₂ = 0
    · rw [hlam2, map_zero, mul_zero, zero_mul, norm_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => d3BadTerm_nonneg hL_nn ..
    · have hr2_rough : IsRoughGt (z0Param x) r₂ := hlam_r q r₂ hlam2
      rw [norm_mul, norm_mul, starRingEnd_apply, norm_star]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun n₁ hn₁ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => d3BadTerm_nonneg hL_nn ..)
      obtain ⟨hn1_dy, hn1_cop⟩ := Finset.mem_filter.mp hn₁
      have hn1_gt : N < (n₁ : ℝ) := by
        have hgt : ⌊N⌋₊ < n₁ := (Finset.mem_Ioc.mp hn1_dy).1
        have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast hgt
        linarith [Nat.lt_floor_add_one N]
      by_cases hα1 : α n₁ = 0
      · have hz : (∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ dispersion3Good q r₁ r₂ n₁ n₂ Δ),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ =>
                ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
                ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
                dispersion3Trunc a L lam α q r₁ r₂ n₁ n₂ m),
              SwitchSqrt.bumpC ((m : ℝ) / M)) = 0 := by
          apply Finset.sum_eq_zero; intro _ _; rw [hα1, zero_mul, zero_mul]
        rw [hz, norm_zero, mul_zero]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => d3BadTerm_nonneg hL_nn ..
      · have hn1_rough : IsRoughGt (z0Param x) n₁ := hα_r n₁ hα1
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun n₂ hn₂ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => d3BadTerm_nonneg hL_nn ..)
        obtain ⟨hn2_dy, _, hdiff_q, hnbad⟩ := Finset.mem_filter.mp hn₂
        have hn2_gt : N < (n₂ : ℝ) := by
          have hgt : ⌊N⌋₊ < n₂ := (Finset.mem_Ioc.mp hn2_dy).1
          have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast hgt
          linarith [Nat.lt_floor_add_one N]
        rw [norm_mul, norm_mul, starRingEnd_apply, norm_star]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine (Finset.sum_le_sum fun m hm => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => d3BadTerm_nonneg hL_nn ..)
        obtain ⟨_, hdvd1, hdvd2, htr⟩ := Finset.mem_filter.mp hm
        by_cases hbm : SwitchSqrt.bumpC ((m : ℝ) / M) = 0
        · rw [hbm, norm_zero, mul_zero, mul_zero]; exact d3BadTerm_nonneg hL_nn ..
        · have hmlo : M / 2 < (m : ℝ) := (bumpC_ne_zero_bounds hM_pos hbm).1
          have hb1_pos : 1 ≤ (((m * n₁ : ℕ) : ℤ) - a).natAbs := by
            have hne : ((m * n₁ : ℕ) : ℤ) ≠ a := by
              intro heq
              have h1 : ((m * n₁ : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast heq
              have h2 : (a : ℝ) ≤ (a.natAbs : ℝ) := by simpa [Int.cast_abs] using le_abs_self (a : ℝ)
              have h3 : M * N / 2 < (m : ℝ) * (n₁ : ℝ) := by nlinarith only [hmlo, hn1_gt, hM_pos, hN_pos]
              push_cast at h1; linarith only [h1, h2, h3, hMN_a]
            have h0 : (((m * n₁ : ℕ) : ℤ) - a).natAbs ≠ 0 := fun hz => hne (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz))
            omega
          have hb2_pos : 1 ≤ (((m * n₂ : ℕ) : ℤ) - a).natAbs := by
            have hne : ((m * n₂ : ℕ) : ℤ) ≠ a := by
              intro heq
              have h1 : ((m * n₂ : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast heq
              have h2 : (a : ℝ) ≤ (a.natAbs : ℝ) := by simpa [Int.cast_abs] using le_abs_self (a : ℝ)
              have h3 : M * N / 2 < (m : ℝ) * (n₂ : ℝ) := by nlinarith only [hmlo, hn2_gt, hM_pos, hN_pos]
              push_cast at h1; linarith only [h1, h2, h3, hMN_a]
            have h0 : (((m * n₂ : ℕ) : ℤ) - a).natAbs ≠ 0 := fun hz => hne (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz))
            omega
          have hτ1_ge1 : (1 : ℝ) ≤ (((((m * n₁ : ℕ) : ℤ) - a).natAbs).divisors.card : ℝ) := by
            exact_mod_cast divisors_card_pos_of_pos hb1_pos
          have hτ2_ge1 : (1 : ℝ) ≤ (((((m * n₂ : ℕ) : ℤ) - a).natAbs).divisors.card : ℝ) := by
            exact_mod_cast divisors_card_pos_of_pos hb2_pos
          have hτ1_le : (((((m * n₁ : ℕ) : ℤ) - a).natAbs).divisors.card : ℝ) ≤ L := by
            nlinarith only [htr.2, hτ1_ge1, hτ2_ge1]
          have hτ2_le : (((((m * n₂ : ℕ) : ℤ) - a).natAbs).divisors.card : ℝ) ≤ L := by
            nlinarith only [htr.2, hτ1_ge1, hτ2_ge1]
          have hcond : M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ Nat.Coprime n₁ (q * r₁) ∧
              (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
              ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
              (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ≤ L) ∧
              (((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ≤ L) ∧
              IsRoughGt (z0Param x) r₂ ∧ IsRoughGt (z0Param x) n₁ ∧ ¬ dispersion3Good q r₁ r₂ n₁ n₂ Δ :=
            ⟨hmlo, hqlo, hn1_cop, hdiff_q, hdvd1, hdvd2, hτ1_le, hτ2_le, hr2_rough, hn1_rough, hnbad⟩
          unfold d3BadTerm; rw [ite_eq_left hcond]
          have hbm1 : ‖SwitchSqrt.bumpC ((m : ℝ) / M)‖ ≤ 1 := by
            simp only [SwitchSqrt.bumpC, Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
            exact SwitchSqrt.bumpFun_le_one _
          calc ‖lam q r₁‖ * ‖lam q r₂‖ * (‖α n₁‖ * ‖α n₂‖ * ‖SwitchSqrt.bumpC ((m : ℝ) / M)‖)
              ≤ ‖lam q r₁‖ * ‖lam q r₂‖ * (‖α n₁‖ * ‖α n₂‖ * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbm1 (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = ‖α n₁‖ * ‖α n₂‖ * ‖lam q r₁‖ * ‖lam q r₂‖ := by ring
            _ ≤ L := htr.1


private lemma d3_bad_inner_le {a : ℤ} {x Q R M N L Δ : ℝ}
    (hL : 1 ≤ L) (hx : 16 ≤ x) (hQ : (1 : ℝ) / 2 ≤ Q) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hNx : N ≤ x) (hMx : M ≤ x) (hMN_a : 2 * (a.natAbs : ℝ) < M * N) (hΔ : 0 < Δ)
    {m n₁ : ℕ} (hm : m ∈ Finset.Icc 1 (⌊3 * M⌋₊ + 1)) (hn₁ : n₁ ∈ dyadicIoc N) :
    (∑ n₂ ∈ dyadicIoc N, ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ : ℕ => Nat.Coprime r₁ a.natAbs),
        ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs),
          d3BadTerm a x Q M L Δ q r₁ r₂ n₁ n₂ m) ≤
      L ^ 4 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have hL_nn : 0 ≤ L := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hz0_pos : 0 < z0Param x := by
    unfold z0Param
    have hll : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
    exact Real.rpow_pos_of_pos (by linarith) _
  let X_q : ℕ := ⌊3 * Q⌋₊ + 1
  let X_m : ℕ := ⌊3 * M⌋₊ + 1
  let Qset := (Finset.Icc 1 X_q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let Rset := (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs)
  let b₁ : ℕ := (((m * n₁ : ℕ) : ℤ) - a).natAbs
  by_cases hbase : M / 2 < (m : ℝ) ∧ (b₁.divisors.card : ℝ) ≤ L
  · obtain ⟨hmlo, hτb1_le⟩ := hbase
    have hn1I := Finset.mem_Icc.mp (dyadicIoc_subset_Icc hN hn₁)
    have hn1_gt : N < (n₁ : ℝ) := by
      have hgt : ⌊N⌋₊ < n₁ := (Finset.mem_Ioc.mp hn₁).1
      have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast hgt
      linarith [Nat.lt_floor_add_one N]
    have hb1_ne : b₁ ≠ 0 := by
      dsimp only [b₁]; intro hz
      have heq : ((m * n₁ : ℕ) : ℤ) = a := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)
      have h1 : ((m * n₁ : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast heq
      have h2 : (a : ℝ) ≤ (a.natAbs : ℝ) := by simpa [Int.cast_abs] using le_abs_self (a : ℝ)
      have h3 : M * N / 2 < (m : ℝ) * (n₁ : ℝ) := by nlinarith only [hmlo, hn1_gt, hM_pos, hN_pos]
      push_cast at h1; linarith only [h1, h2, h3, hMN_a]
    have hb1_1 : 1 ≤ b₁ := Nat.pos_of_ne_zero hb1_ne
    have hm_le : (m : ℝ) ≤ 4 * M := by
      have h1 : (m : ℝ) ≤ (X_m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
      have h2 : (⌊3 * M⌋₊ : ℝ) ≤ 3 * M := Nat.floor_le (by positivity)
      dsimp only [X_m] at h1; push_cast at h1; linarith
    have hn1_le : (n₁ : ℝ) ≤ 2 * N := (Nat.cast_le.mpr hn1I.2).trans (Nat.floor_le (by positivity))
    have hb1_le_x3 : (b₁ : ℝ) ≤ x ^ 3 := by
      have hmn_le : ((m * n₁ : ℕ) : ℝ) ≤ 8 * M * N := by push_cast; nlinarith only [hm_le, hn1_le, hM_pos, hN_pos]
      have hb1_le : (b₁ : ℝ) ≤ 9 * M * N := by
        dsimp only [b₁]
        have htri : ((((m * n₁ : ℕ) : ℤ) - a).natAbs : ℝ) ≤ ((m * n₁ : ℕ) : ℝ) + (a.natAbs : ℝ) := by
          have h1 : ((((m * n₁ : ℕ) : ℤ) - a).natAbs : ℤ) ≤ ((m * n₁ : ℕ) : ℤ).natAbs + a.natAbs := by
            exact_mod_cast Int.natAbs_sub_le ((m * n₁ : ℕ) : ℤ) a
          have h2 : (((m * n₁ : ℕ) : ℤ).natAbs : ℕ) = m * n₁ := Int.natAbs_natCast _
          rw [h2] at h1; exact_mod_cast h1
        linarith only [htri, hmn_le, hMN_a]
      have hMN_x2 : M * N ≤ x ^ 2 := by nlinarith only [hMx, hNx, hM_pos, hN_pos]
      have h9x2 : 9 * x ^ 2 ≤ x ^ 3 := by nlinarith only [hx, sq_nonneg x]
      linarith only [hb1_le, hMN_x2, h9x2]
    have hpf_b1 : (b₁.primeFactors.card : ℝ) ≤ 8 * Real.log x := by
      have h1 := primeFactors_card_le_log hb1_1
      have h2 : Real.log (b₁ : ℝ) ≤ 3 * Real.log x := by
        calc Real.log (b₁ : ℝ) ≤ Real.log (x ^ 3) := Real.log_le_log (by exact_mod_cast hb1_1) hb1_le_x3
          _ = 3 * Real.log x := by rw [Real.log_pow]; ring
      linarith only [h1, h2, hlogx_gt1]
    have hpf_n1 : (n₁.primeFactors.card : ℝ) ≤ 8 * Real.log x := by
      have h1 := primeFactors_card_le_log hn1I.1
      have hn1_x2 : (n₁ : ℝ) ≤ x ^ 2 := by nlinarith only [hn1_le, hNx, hx]
      have h2 : Real.log (n₁ : ℝ) ≤ 2 * Real.log x := by
        calc Real.log (n₁ : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log (by exact_mod_cast hn1I.1) hn1_x2
          _ = 2 * Real.log x := by rw [Real.log_pow]; ring
      linarith only [h1, h2, hlogx_gt1]
    have hq_card : ((Qset.filter (fun q : ℕ => q ∣ b₁)).card : ℝ) ≤ L := by
      have hsub : Qset.filter (fun q : ℕ => q ∣ b₁) ⊆ b₁.divisors := fun q hq =>
        Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2, hb1_ne⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hτb1_le
    have hr1_card : ((Rset.filter (fun r₁ : ℕ => r₁ ∣ b₁)).card : ℝ) ≤ L := by
      have hsub : Rset.filter (fun r₁ : ℕ => r₁ ∣ b₁) ⊆ b₁.divisors := fun r₁ hr₁ =>
        Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hr₁).2, hb1_ne⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hτb1_le

    have hr2_le : ∀ n₂ ∈ dyadicIoc N,
        (∑ r₂ ∈ Rset, if ((r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
            (((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ≤ L) then L else 0) ≤ L ^ 2 := by
      intro n₂ hn₂
      let b₂ : ℕ := (((m * n₂ : ℕ) : ℤ) - a).natAbs
      have hn2_gt : N < (n₂ : ℝ) := by
        have hgt : ⌊N⌋₊ < n₂ := (Finset.mem_Ioc.mp hn₂).1
        have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast hgt
        linarith [Nat.lt_floor_add_one N]
      have hb2_ne : b₂ ≠ 0 := by
        dsimp only [b₂]; intro hz
        have heq : ((m * n₂ : ℕ) : ℤ) = a := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)
        have h1 : ((m * n₂ : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast heq
        have h2 : (a : ℝ) ≤ (a.natAbs : ℝ) := by simpa [Int.cast_abs] using le_abs_self (a : ℝ)
        have h3 : M * N / 2 < (m : ℝ) * (n₂ : ℝ) := by nlinarith only [hmlo, hn2_gt, hM_pos, hN_pos]
        push_cast at h1; linarith only [h1, h2, h3, hMN_a]
      by_cases hτ2 : (b₂.divisors.card : ℝ) ≤ L
      · have hsub : Rset.filter (fun r₂ : ℕ => r₂ ∣ b₂) ⊆ b₂.divisors := fun r₂ hr₂ =>
          Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hr₂).2, hb2_ne⟩
        calc (∑ r₂ ∈ Rset, if ((r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧ (b₂.divisors.card : ℝ) ≤ L then L else 0)
            ≤ ∑ _r₂ ∈ Rset.filter (fun r₂ : ℕ => r₂ ∣ b₂), L := by
              conv_rhs => rw [Finset.sum_filter]
              apply Finset.sum_le_sum; intro r₂ _
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (Int.natCast_dvd.mp h1.1) h2
              · exact hL_nn
              · exact le_rfl
          _ ≤ ∑ _r₂ ∈ b₂.divisors, L := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hL_nn)
          _ = (b₂.divisors.card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ L * L := mul_le_mul_of_nonneg_right hτ2 hL_nn
          _ = L ^ 2 := (sq L).symm
      · have hz : (∑ r₂ ∈ Rset, if ((r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧ (b₂.divisors.card : ℝ) ≤ L then L else 0) = 0 := by
          apply Finset.sum_eq_zero; intro r₂ _; rw [ite_eq_right (fun h => hτ2 h.2)]
        rw [hz]; exact sq_nonneg L

    let P_b1 := b₁.primeFactors.filter (fun p : ℕ => z0Param x < (p : ℝ) ∧ Nat.Coprime p a.natAbs)
    let P_n1 := n₁.primeFactors.filter (fun p : ℕ => z0Param x < (p : ℝ))
    have hPb1_card : (P_b1.card : ℝ) ≤ 8 * Real.log x :=
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hpf_b1
    have hPn1_card : (P_n1.card : ℝ) ≤ 8 * Real.log x :=
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hpf_n1
    have hpt_split : ∀ n₂ ∈ dyadicIoc N, ∀ q ∈ Qset, ∀ r₁ ∈ Rset, ∀ r₂ ∈ Rset,
        d3BadTerm a x Q M L Δ q r₁ r₂ n₁ n₂ m ≤
          (if q ∣ b₁ ∧ r₁ ∣ b₁ ∧ Q / 2 < (q : ℝ) ∧ ((r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
              (((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ≤ L) then
            (∑ p ∈ P_b1, if ((q * p : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a then L else 0) +
            (∑ p ∈ P_n1, if Nat.Coprime n₁ q ∧ ((q * p : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) then L else 0) +
            (if (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ then L else 0)
          else 0) := by
      intro n₂ _ q hq r₁ _ r₂ hr₂
      unfold d3BadTerm
      by_cases hcond : M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧
          Nat.Coprime n₁ (q * r₁) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
          ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
          ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
          (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ≤ L) ∧
          (((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ≤ L) ∧
          IsRoughGt (z0Param x) r₂ ∧ IsRoughGt (z0Param x) n₁ ∧
          ¬ dispersion3Good q r₁ r₂ n₁ n₂ Δ
      · rw [ite_eq_left hcond]
        obtain ⟨_, hqlo, hn1_cop, hdiff_q, hdvd1, hdvd2, _, hτ2, hr2_r, hn1_r, hnbad⟩ := hcond
        have hqb1 : q ∣ b₁ := Int.natCast_dvd.mp ((Int.natCast_dvd_natCast.mpr (dvd_mul_right q r₁)).trans hdvd1)
        have hr1b1 : r₁ ∣ b₁ := Int.natCast_dvd.mp ((Int.natCast_dvd_natCast.mpr (dvd_mul_left r₁ q)).trans hdvd1)
        have hr2_dvd : ((r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a :=
          (Int.natCast_dvd_natCast.mpr (dvd_mul_left r₂ q)).trans hdvd2
        have hbase2 : q ∣ b₁ ∧ r₁ ∣ b₁ ∧ Q / 2 < (q : ℝ) ∧ ((r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
            (((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ≤ L) :=
          ⟨hqb1, hr1b1, hqlo, hr2_dvd, hτ2⟩
        rw [ite_eq_left hbase2]
        have h1_nn : 0 ≤ ∑ p ∈ P_b1, if ((q * p : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a then L else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
        have h2_nn : 0 ≤ ∑ p ∈ P_n1, if Nat.Coprime n₁ q ∧ ((q * p : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) then L else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
        have h3_nn : 0 ≤ (if (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ then L else 0) := by
          split_ifs <;> linarith
        dsimp only [dispersion3Good] at hnbad
        by_cases hr12 : Nat.Coprime r₁ r₂
        · by_cases hr2q : Nat.Coprime r₂ q
          · by_cases hn12 : Nat.Coprime n₁ n₂
            · have hltΔ : |(n₁ : ℝ) - (n₂ : ℝ)| < Δ := lt_of_not_ge fun hge => hnbad ⟨hr12, hr2q, hn12, hge⟩
              have ht3 : (if (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ then L else 0) = L :=
                ite_eq_left ⟨hdiff_q, hltΔ⟩
              rw [ht3]; linarith only [h1_nn, h2_nn]
            ·
              let p := (Nat.gcd n₁ n₂).minFac
              have hp : p.Prime := Nat.minFac_prime hn12
              have hpn1 : p ∣ n₁ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left n₁ n₂)
              have hpn2 : p ∣ n₂ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right n₁ n₂)
              have hp_mem : p ∈ P_n1 :=
                Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn1, by omega⟩, hn1_r p hp hpn1⟩
              have hn1q : Nat.Coprime n₁ q := hn1_cop.coprime_dvd_right (dvd_mul_right q r₁)
              have hqp : Nat.Coprime q p := (hn1q.coprime_dvd_left hpn1).symm
              have hp_diff : (p : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) :=
                dvd_sub (Int.natCast_dvd_natCast.mpr hpn2) (Int.natCast_dvd_natCast.mpr hpn1)
              have hq_diff : (q : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) := by simpa [neg_sub] using dvd_neg.mpr hdiff_q
              have hqp_diff : ((q * p : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) := by
                simpa [Nat.cast_mul] using (Nat.isCoprime_iff_coprime.mpr hqp).mul_dvd hq_diff hp_diff
              have hsingle : L ≤ ∑ p' ∈ P_n1, if Nat.Coprime n₁ q ∧ ((q * p' : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) then L else 0 := by
                calc L = (if Nat.Coprime n₁ q ∧ ((q * p : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) then L else 0) :=
                      (ite_eq_left ⟨hn1q, hqp_diff⟩).symm
                  _ ≤ _ := Finset.single_le_sum
                      (f := fun p' => if Nat.Coprime n₁ q ∧ ((q * p' : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) then L else 0)
                      (fun _ _ => by split_ifs <;> linarith) hp_mem
              linarith only [hsingle, h1_nn, h3_nn]
          ·
            let p := (Nat.gcd r₂ q).minFac
            have hp : p.Prime := Nat.minFac_prime hr2q
            have hpr2 : p ∣ r₂ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left r₂ q)
            have hpq : p ∣ q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right r₂ q)
            have hpb1 : p ∣ b₁ := hpq.trans hqb1
            have hpa : Nat.Coprime p a.natAbs := (Finset.mem_filter.mp hr₂).2.coprime_dvd_left hpr2
            have hp_mem : p ∈ P_b1 :=
              Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpb1, hb1_ne⟩, hr2_r p hp hpr2, hpa⟩
            have hqp_dvd : ((q * p : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a :=
              (Int.natCast_dvd_natCast.mpr (mul_dvd_mul_left q hpr2)).trans hdvd2
            have hsingle : L ≤ ∑ p' ∈ P_b1, if ((q * p' : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a then L else 0 := by
              calc L = (if ((q * p : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a then L else 0) := (ite_eq_left hqp_dvd).symm
                _ ≤ _ := Finset.single_le_sum
                    (f := fun p' => if ((q * p' : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a then L else 0)
                    (fun _ _ => by split_ifs <;> linarith) hp_mem
            linarith only [hsingle, h2_nn, h3_nn]
        ·
          let p := (Nat.gcd r₁ r₂).minFac
          have hp : p.Prime := Nat.minFac_prime hr12
          have hpr1 : p ∣ r₁ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left r₁ r₂)
          have hpr2 : p ∣ r₂ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right r₁ r₂)
          have hpb1 : p ∣ b₁ := hpr1.trans hr1b1
          have hpa : Nat.Coprime p a.natAbs := (Finset.mem_filter.mp hr₂).2.coprime_dvd_left hpr2
          have hp_mem : p ∈ P_b1 :=
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpb1, hb1_ne⟩, hr2_r p hp hpr2, hpa⟩
          have hqp_dvd : ((q * p : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a :=
            (Int.natCast_dvd_natCast.mpr (mul_dvd_mul_left q hpr2)).trans hdvd2
          have hsingle : L ≤ ∑ p' ∈ P_b1, if ((q * p' : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a then L else 0 := by
            calc L = (if ((q * p : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a then L else 0) := (ite_eq_left hqp_dvd).symm
              _ ≤ _ := Finset.single_le_sum
                  (f := fun p' => if ((q * p' : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a then L else 0)
                  (fun _ _ => by split_ifs <;> linarith) hp_mem
          linarith only [hsingle, h2_nn, h3_nn]
      · rw [ite_eq_right hcond]
        by_cases hbase2 : q ∣ b₁ ∧ r₁ ∣ b₁ ∧ Q / 2 < (q : ℝ) ∧ ((r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
            (((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ≤ L)
        · rw [ite_eq_left hbase2]
          exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)
            (Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)) (by split_ifs <;> linarith)
        · rw [ite_eq_right hbase2]

    have hsum1 : (∑ n₂ ∈ dyadicIoc N, ∑ q ∈ Qset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        d3BadTerm a x Q M L Δ q r₁ r₂ n₁ n₂ m) ≤
        ∑ q ∈ Qset.filter (fun q : ℕ => q ∣ b₁), ∑ r₁ ∈ Rset.filter (fun r₁ : ℕ => r₁ ∣ b₁),
          if Q / 2 < (q : ℝ) then
            (∑ p ∈ P_b1, ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => ((q * p : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a), L ^ 2) +
            (∑ p ∈ P_n1, ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₁ q ∧ ((q * p : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ)), L ^ 2) +
            (∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ), L ^ 2)
          else 0 := by

      have hswap : (∑ n₂ ∈ dyadicIoc N, ∑ q ∈ Qset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            d3BadTerm a x Q M L Δ q r₁ r₂ n₁ n₂ m) =
          ∑ q ∈ Qset, ∑ r₁ ∈ Rset, ∑ n₂ ∈ dyadicIoc N, ∑ r₂ ∈ Rset, d3BadTerm a x Q M L Δ q r₁ r₂ n₁ n₂ m := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro q _
        exact Finset.sum_comm
      rw [hswap]
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_le_sum; intro q hq
      by_cases hqb : q ∣ b₁
      · rw [ite_eq_left hqb]
        conv_rhs => rw [Finset.sum_filter]
        apply Finset.sum_le_sum; intro r₁ hr₁
        by_cases hr1b : r₁ ∣ b₁
        · rw [ite_eq_left hr1b]
          by_cases hqlo : Q / 2 < (q : ℝ)
          · rw [ite_eq_left hqlo]
            calc (∑ n₂ ∈ dyadicIoc N, ∑ r₂ ∈ Rset, d3BadTerm a x Q M L Δ q r₁ r₂ n₁ n₂ m)
                ≤ ∑ n₂ ∈ dyadicIoc N,
                    (((∑ p ∈ P_b1, if ((q * p : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a then L ^ 2 else 0) +
                      (∑ p ∈ P_n1, if Nat.Coprime n₁ q ∧ ((q * p : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) then L ^ 2 else 0)) +
                     (if (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ then L ^ 2 else 0)) := by
                  apply Finset.sum_le_sum; intro n₂ hn₂
                  have h1 := Finset.sum_le_sum fun r₂ hr₂ => hpt_split n₂ hn₂ q hq r₁ hr₁ r₂ hr₂
                  refine h1.trans ?_
                  set C := (∑ p ∈ P_b1, if ((q * p : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a then (1 : ℝ) else 0) +
                    (∑ p ∈ P_n1, if Nat.Coprime n₁ q ∧ ((q * p : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) then (1 : ℝ) else 0) +
                    (if (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ then (1 : ℝ) else 0)
                  have hC_nn : 0 ≤ C := add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
                    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)) (by split_ifs <;> norm_num)
                  have hfac : ∀ r₂ : ℕ,
                      (if q ∣ b₁ ∧ r₁ ∣ b₁ ∧ Q / 2 < (q : ℝ) ∧ ((r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
                          (((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ≤ L) then
                        (∑ p ∈ P_b1, if ((q * p : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a then L else 0) +
                        (∑ p ∈ P_n1, if Nat.Coprime n₁ q ∧ ((q * p : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) then L else 0) +
                        (if (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ then L else 0)
                      else 0) =
                      C * (if ((r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
                          (((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ≤ L) then L else 0) := by
                    intro r₂
                    have hiff : (q ∣ b₁ ∧ r₁ ∣ b₁ ∧ Q / 2 < (q : ℝ) ∧ ((r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
                        (((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ≤ L)) ↔
                        (((r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
                        (((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ≤ L)) :=
                      ⟨fun h => h.2.2.2, fun h => ⟨hqb, hr1b, hqlo, h⟩⟩
                    by_cases hr2c : ((r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
                        (((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ≤ L)
                    · rw [ite_eq_left (hiff.mpr hr2c), ite_eq_left hr2c]
                      dsimp only [C]; rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
                      congr 1
                      · congr 1
                        · apply Finset.sum_congr rfl; intro _ _; split_ifs <;> ring
                        · apply Finset.sum_congr rfl; intro _ _; split_ifs <;> ring
                      · split_ifs <;> ring
                    · rw [ite_eq_right (fun h => hr2c (hiff.mp h)), ite_eq_right hr2c, mul_zero]
                  rw [Finset.sum_congr rfl (fun r₂ _ => hfac r₂), ← Finset.mul_sum]
                  refine (mul_le_mul_of_nonneg_left (hr2_le n₂ hn₂) hC_nn).trans_eq ?_
                  dsimp only [C]; rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
                  congr 1
                  · congr 1
                    · apply Finset.sum_congr rfl; intro _ _; split_ifs <;> ring
                    · apply Finset.sum_congr rfl; intro _ _; split_ifs <;> ring
                  · split_ifs <;> ring
              _ = _ := by
                  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := dyadicIoc N)]
                  congr 1
                  · congr 1
                    · apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_filter]
                    · apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_filter]
                  · rw [Finset.sum_filter]
          · rw [ite_eq_right hqlo]
            have hz : (∑ n₂ ∈ dyadicIoc N, ∑ r₂ ∈ Rset, d3BadTerm a x Q M L Δ q r₁ r₂ n₁ n₂ m) = 0 := by
              apply Finset.sum_eq_zero; intro n₂ _
              apply Finset.sum_eq_zero; intro r₂ _
              unfold d3BadTerm; rw [ite_eq_right (fun h => hqlo h.2.1)]
            rw [hz]
        · rw [ite_eq_right hr1b]
          have hz : (∑ n₂ ∈ dyadicIoc N, ∑ r₂ ∈ Rset, d3BadTerm a x Q M L Δ q r₁ r₂ n₁ n₂ m) = 0 := by
            apply Finset.sum_eq_zero; intro n₂ _
            apply Finset.sum_eq_zero; intro r₂ _
            unfold d3BadTerm
            rw [ite_eq_right (fun h => hr1b (Int.natCast_dvd.mp ((Int.natCast_dvd_natCast.mpr (dvd_mul_left r₁ q)).trans h.2.2.2.2.1)))]
          rw [hz]
      · rw [ite_eq_right hqb]
        have hz : (∑ r₁ ∈ Rset, ∑ n₂ ∈ dyadicIoc N, ∑ r₂ ∈ Rset, d3BadTerm a x Q M L Δ q r₁ r₂ n₁ n₂ m) = 0 := by
          apply Finset.sum_eq_zero; intro r₁ _
          apply Finset.sum_eq_zero; intro n₂ _
          apply Finset.sum_eq_zero; intro r₂ _
          unfold d3BadTerm
          rw [ite_eq_right (fun h => hqb (Int.natCast_dvd.mp ((Int.natCast_dvd_natCast.mpr (dvd_mul_right q r₁)).trans h.2.2.2.2.1)))]
        rw [hz]
    refine hsum1.trans ?_

    have hinner_pt : ∀ q ∈ Qset.filter (fun q : ℕ => q ∣ b₁), ∀ r₁ ∈ Rset.filter (fun r₁ : ℕ => r₁ ∣ b₁),
        (if Q / 2 < (q : ℝ) then
          (∑ p ∈ P_b1, ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => ((q * p : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a), L ^ 2) +
          (∑ p ∈ P_n1, ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₁ q ∧ ((q * p : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ)), L ^ 2) +
          (∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ), L ^ 2)
        else 0) ≤
        L ^ 2 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x) := by
      intro q hq _ _
      obtain ⟨hqQ, hqb⟩ := Finset.mem_filter.mp hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqQ).1).1
      have hqa : Nat.Coprime q a.natAbs := (Finset.mem_filter.mp hqQ).2
      have hmq : Nat.Coprime m q := by
        have hq_dvd : ((q * 1 : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a := by
          rw [mul_one]; exact Int.natCast_dvd.mpr hqb
        exact dvd_sub_implies_coprime_left hqa hq_dvd
      by_cases hqlo : Q / 2 < (q : ℝ)
      · rw [ite_eq_left hqlo]
        have hB1 : (∑ p ∈ P_b1, ∑ _n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => ((q * p : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a), L ^ 2) ≤
            (8 * Real.log x) * ((4 * N / (Q * z0Param x) + 1) * L ^ 2) := by
          calc (∑ p ∈ P_b1, ∑ _n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => ((q * p : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a), L ^ 2)
              ≤ ∑ _p ∈ P_b1, (4 * N / (Q * z0Param x) + 1) * L ^ 2 := by
                apply Finset.sum_le_sum; intro p hp
                rw [Finset.sum_const, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg L)
                obtain ⟨hp_pf, hpz, hpa⟩ := Finset.mem_filter.mp hp
                have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
                have hpb1 : p ∣ b₁ := Nat.dvd_of_mem_primeFactors hp_pf
                have hmp : Nat.Coprime m p := by
                  have hd : ((p * 1 : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a := by rw [mul_one]; exact Int.natCast_dvd.mpr hpb1
                  exact dvd_sub_implies_coprime_left hpa hd
                have hc := card_ap_dyadicIoc_mul_le (Nat.mul_pos hq1 hp_pr.pos) (hmq.mul_right hmp) a hN_pos.le
                have hdiv : 2 * N / ((q * p : ℕ) : ℝ) ≤ 4 * N / (Q * z0Param x) := by
                  rw [div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos hq1 hp_pr.pos) (mul_pos hQ_pos hz0_pos)]
                  have hqp_ge : (Q / 2) * z0Param x ≤ ((q * p : ℕ) : ℝ) := by
                    push_cast; exact mul_le_mul hqlo.le hpz.le hz0_pos.le (by positivity)
                  nlinarith only [hqp_ge, hN_pos]
                linarith only [hc, hdiv]
            _ = (P_b1.card : ℝ) * ((4 * N / (Q * z0Param x) + 1) * L ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (8 * Real.log x) * ((4 * N / (Q * z0Param x) + 1) * L ^ 2) :=
                mul_le_mul_of_nonneg_right hPb1_card (by positivity)
        have hB2 : (∑ p ∈ P_n1, ∑ _n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₁ q ∧ ((q * p : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ)), L ^ 2) ≤
            (8 * Real.log x) * ((4 * N / (Q * z0Param x) + 1) * L ^ 2) := by
          calc (∑ p ∈ P_n1, ∑ _n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₁ q ∧ ((q * p : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ)), L ^ 2)
              ≤ ∑ _p ∈ P_n1, (4 * N / (Q * z0Param x) + 1) * L ^ 2 := by
                apply Finset.sum_le_sum; intro p hp
                rw [Finset.sum_const, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg L)
                obtain ⟨hp_pf, hpz⟩ := Finset.mem_filter.mp hp
                have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
                have hsub : (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₁ q ∧ ((q * p : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ)) ⊆
                    (dyadicIoc N).filter (fun n₂ : ℕ => ((q * p : ℕ) : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ)) :=
                  fun n₂ hn₂ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn₂).1, (Finset.mem_filter.mp hn₂).2.2⟩
                have hc := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
                  (card_ap_dyadicIoc_dvd_le (Nat.mul_pos hq1 hp_pr.pos) (n₁ : ℤ) hN_pos.le)
                have hdiv : 2 * N / ((q * p : ℕ) : ℝ) ≤ 4 * N / (Q * z0Param x) := by
                  rw [div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos hq1 hp_pr.pos) (mul_pos hQ_pos hz0_pos)]
                  have hqp_ge : (Q / 2) * z0Param x ≤ ((q * p : ℕ) : ℝ) := by
                    push_cast; exact mul_le_mul hqlo.le hpz.le hz0_pos.le (by positivity)
                  nlinarith only [hqp_ge, hN_pos]
                linarith only [hc, hdiv]
            _ = (P_n1.card : ℝ) * ((4 * N / (Q * z0Param x) + 1) * L ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (8 * Real.log x) * ((4 * N / (Q * z0Param x) + 1) * L ^ 2) :=
                mul_le_mul_of_nonneg_right hPn1_card (by positivity)
        have hB3 : (∑ _n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ), L ^ 2) ≤
            (4 * Δ / Q + 1) * L ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg L)
          have hc := card_ap_window_le hq1 n₁ (N := N) hΔ
          have hdiv : 2 * Δ / (q : ℝ) ≤ 4 * Δ / Q := by
            rw [div_le_div_iff₀ (by exact_mod_cast hq1) hQ_pos]; nlinarith only [hqlo, hΔ]
          linarith only [hc, hdiv]
        have hsum_rew : (8 * Real.log x) * ((4 * N / (Q * z0Param x) + 1) * L ^ 2) +
              (8 * Real.log x) * ((4 * N / (Q * z0Param x) + 1) * L ^ 2) + (4 * Δ / Q + 1) * L ^ 2 =
            L ^ 2 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + (16 * Real.log x + 1)) := by ring
        have h17 : L ^ 2 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + (16 * Real.log x + 1)) ≤
            L ^ 2 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x) :=
          mul_le_mul_of_nonneg_left (by linarith only [hlogx_gt1]) (sq_nonneg L)
        linarith only [hB1, hB2, hB3, hsum_rew, h17]
      · rw [ite_eq_right hqlo]; positivity
    calc _ ≤ ∑ _q ∈ Qset.filter (fun q : ℕ => q ∣ b₁), ∑ _r₁ ∈ Rset.filter (fun r₁ : ℕ => r₁ ∣ b₁),
            L ^ 2 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x) :=
          Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r₁ hr₁ => hinner_pt q hq r₁ hr₁
      _ = ((Qset.filter (fun q : ℕ => q ∣ b₁)).card : ℝ) * ((Rset.filter (fun r₁ : ℕ => r₁ ∣ b₁)).card : ℝ) *
            (L ^ 2 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (L * L) * (L ^ 2 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hq_card hr1_card (Nat.cast_nonneg _) hL_nn) (by positivity)
      _ = L ^ 4 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x) := by ring
  · have hz : (∑ n₂ ∈ dyadicIoc N, ∑ q ∈ Qset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, d3BadTerm a x Q M L Δ q r₁ r₂ n₁ n₂ m) = 0 := by
      apply Finset.sum_eq_zero; intro n₂ _
      apply Finset.sum_eq_zero; intro q _
      apply Finset.sum_eq_zero; intro r₁ _
      apply Finset.sum_eq_zero; intro r₂ _
      unfold d3BadTerm; rw [ite_eq_right (fun h => hbase ⟨h.1, h.2.2.2.2.2.2.1⟩)]
    rw [hz]; positivity


lemma h5Dispersion3_dispersion3_bad_restrict {a : ℤ} {x Q R M N L Δ : ℝ}
    (hL : 1 ≤ L) (hx : 16 ≤ x) (hQ : (1 : ℝ) / 2 ≤ Q) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hNx : N ≤ x) (hMx : M ≤ x) (hMN_a : 2 * (a.natAbs : ℝ) < M * N) (hΔ : 0 < Δ)
    {lam : ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hlam_r : LamRoughSupported (z0Param x) lam) (hα_r : RoughSupported (z0Param x) α) :
    ‖∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
      ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ : ℕ => Nat.Coprime r₁ a.natAbs),
        ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs),
          (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ =>
                Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ dispersion3Good q r₁ r₂ n₁ n₂ Δ),
              α n₁ * starRingEnd ℂ (α n₂) *
              ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
                  ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
                  ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
                  dispersion3Trunc a L lam α q r₁ r₂ n₁ n₂ m),
                SwitchSqrt.bumpC ((m : ℝ) / M)‖ ≤
      L ^ 4 * (M * N ^ 2 / Q) *
        (512 * Real.log x / z0Param x + 32 * (Δ / N) + 136 * Real.log x * (Q / N)) := by
  have hQ_pos : 0 < Q := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hz0_pos : 0 < z0Param x := by
    unfold z0Param
    have hll : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
    exact Real.rpow_pos_of_pos (by linarith) _
  refine (d3_bad_push hL hQ hN hM hMN_a hlam_r hα_r).trans ?_
  have hcard_m : ((Finset.Icc 1 (⌊3 * M⌋₊ + 1)).card : ℝ) ≤ 4 * M := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]; push_cast
    have := Nat.floor_le (by positivity : 0 ≤ 3 * M); linarith
  have hcard_n : ((dyadicIoc N).card : ℝ) ≤ 2 * N := by
    have hc : (dyadicIoc N).card ≤ (Finset.Icc 1 ⌊2 * N⌋₊).card := Finset.card_le_card (dyadicIoc_subset_Icc hN)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  calc (∑ m ∈ Finset.Icc 1 (⌊3 * M⌋₊ + 1), ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
        ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
          ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ : ℕ => Nat.Coprime r₁ a.natAbs),
            ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs),
              d3BadTerm a x Q M L Δ q r₁ r₂ n₁ n₂ m)
      ≤ ∑ _m ∈ Finset.Icc 1 (⌊3 * M⌋₊ + 1), ∑ _n₁ ∈ dyadicIoc N,
          L ^ 4 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x) :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n₁ hn₁ =>
          d3_bad_inner_le hL hx hQ hN hM hNx hMx hMN_a hΔ hm hn₁
    _ = ((Finset.Icc 1 (⌊3 * M⌋₊ + 1)).card : ℝ) * ((dyadicIoc N).card : ℝ) *
          (L ^ 4 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (4 * M * (2 * N)) *
          (L ^ 4 * (64 * Real.log x * N / (Q * z0Param x) + 4 * Δ / Q + 17 * Real.log x)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hcard_m hcard_n (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = L ^ 4 * (M * N ^ 2 / Q) *
          (512 * Real.log x / z0Param x + 32 * (Δ / N) + 136 * Real.log x * (Q / N)) := by
        field_simp [hQ_pos.ne', hN_pos.ne', hz0_pos.ne']; ring



lemma h5Dispersion3_d3_sum_r_not_coprime_le {a : ℤ} {B₀ x R : ℝ} (hB₀ : 1 ≤ B₀) {kB : ℕ} (hkB : kB = ⌈B₀⌉₊)
    (hx : 16 ≤ x) (hR : (1 : ℝ) / 2 ≤ R) (hRx : R ≤ x)
    {m : ℕ} (hm1 : 1 ≤ m) (hm_le : (m : ℝ) ≤ x ^ 2) :
    (∑ r ∈ ((dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs)).filter
        (fun r : ℕ => ¬ Nat.Coprime m r ∧ IsRoughGt (z0Param x) r),
      ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) ≤
      (2 ^ (kB + 2) * (4 * Real.log x) ^ (2 ^ kB + 1)) * (8 * Real.log x / z0Param x) := by
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hz0_pos : 0 < z0Param x := by
    unfold z0Param
    have hll : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
    exact Real.rpow_pos_of_pos (by linarith) _
  let Rset := (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs)
  let P_m := m.primeFactors.filter (fun p : ℕ => z0Param x < (p : ℝ))
  have hflR1 : 1 ≤ ⌊2 * R⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hlogR := one_add_log_le_four_log hx hflR1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * R)])
  have hRsub : Rset ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := (Finset.filter_subset _ _).trans (dyadicIoc_subset_Icc_nonneg R)
  have hpf_m : (P_m.card : ℝ) ≤ 8 * Real.log x := by
    have hc1 : P_m.card ≤ m.primeFactors.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hpf := primeFactors_card_le_log hm1
    have hlogm : Real.log (m : ℝ) ≤ 2 * Real.log x := by
      calc Real.log (m : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log (by exact_mod_cast hm1) hm_le
        _ = 2 * Real.log x := by rw [Real.log_pow]; ring
    have hcR : (P_m.card : ℝ) ≤ (m.primeFactors.card : ℝ) := by exact_mod_cast hc1
    linarith only [hcR, hpf, hlogm, hlogx_gt1]
  have hcov : ∀ r ∈ Rset.filter (fun r : ℕ => ¬ Nat.Coprime m r ∧ IsRoughGt (z0Param x) r),
      ∃ p ∈ P_m, p ∣ r := by
    intro r hr
    obtain ⟨_, hncop, hrough⟩ := Finset.mem_filter.mp hr
    let p := (Nat.gcd m r).minFac
    have hp : p.Prime := Nat.minFac_prime hncop
    have hpm : p ∣ m := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left m r)
    have hpr : p ∣ r := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right m r)
    exact ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩, hrough p hp hpr⟩, hpr⟩
  have hle_sum : (∑ r ∈ Rset.filter (fun r : ℕ => ¬ Nat.Coprime m r ∧ IsRoughGt (z0Param x) r),
        ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) ≤
      ∑ p ∈ P_m, ∑ r ∈ Rset.filter (fun r : ℕ => p ∣ r), ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ) := by
    have hpt : ∀ r ∈ Rset.filter (fun r : ℕ => ¬ Nat.Coprime m r ∧ IsRoughGt (z0Param x) r),
        ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ) ≤
          ∑ p ∈ P_m, if p ∣ r then ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ) else 0 := by
      intro r hr
      obtain ⟨p, hpP, hpr⟩ := hcov r hr
      calc ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)
          = if p ∣ r then ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ) else 0 := (ite_eq_left hpr).symm
        _ ≤ _ := Finset.single_le_sum
            (f := fun p' => if p' ∣ r then ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ) else 0)
            (fun p' _ => by
              by_cases hp' : p' ∣ r
              · rw [ite_eq_left hp']; exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
              · rw [ite_eq_right hp']) hpP
    calc _ ≤ ∑ r ∈ Rset.filter (fun r : ℕ => ¬ Nat.Coprime m r ∧ IsRoughGt (z0Param x) r),
              ∑ p ∈ P_m, if p ∣ r then ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ) else 0 :=
            Finset.sum_le_sum hpt
      _ = ∑ p ∈ P_m, ∑ r ∈ Rset.filter (fun r : ℕ => ¬ Nat.Coprime m r ∧ IsRoughGt (z0Param x) r),
              if p ∣ r then ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ) else 0 := Finset.sum_comm
      _ ≤ ∑ p ∈ P_m, ∑ r ∈ Rset, if p ∣ r then ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ) else 0 :=
            Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun r _ _ => by
              by_cases hp : p ∣ r
              · rw [ite_eq_left hp]; exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
              · rw [ite_eq_right hp])
      _ = ∑ p ∈ P_m, ∑ r ∈ Rset.filter (fun r : ℕ => p ∣ r), ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ) := by
            apply Finset.sum_congr rfl; intro p _; conv_rhs => rw [Finset.sum_filter]
  calc _ ≤ ∑ p ∈ P_m, (2 ^ (kB + 2) / (p : ℝ)) * (4 * Real.log x) ^ (2 ^ kB + 1) :=
          hle_sum.trans (Finset.sum_le_sum fun p hp =>
            sum_divisors_rpow_div_totient_dvd_prime_le hB₀ hkB hflR1 hlogR hRsub
              (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
    _ ≤ ∑ _p ∈ P_m, (2 ^ (kB + 2) * (4 * Real.log x) ^ (2 ^ kB + 1)) * (1 / z0Param x) := by
          apply Finset.sum_le_sum; intro p hp
          have hpz : z0Param x < (p : ℝ) := (Finset.mem_filter.mp hp).2
          have hinv : (1 : ℝ) / (p : ℝ) ≤ 1 / z0Param x := one_div_le_one_div_of_le hz0_pos hpz.le
          have hrew : (2 : ℝ) ^ (kB + 2) / (p : ℝ) * (4 * Real.log x) ^ (2 ^ kB + 1) =
              ((2 : ℝ) ^ (kB + 2) * (4 * Real.log x) ^ (2 ^ kB + 1)) * (1 / (p : ℝ)) := by ring
          rw [hrew]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (2 ^ (kB + 2) * (4 * Real.log x) ^ (2 ^ kB + 1)) * ((P_m.card : ℝ) / z0Param x) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 ^ (kB + 2) * (4 * Real.log x) ^ (2 ^ kB + 1)) * (8 * Real.log x / z0Param x) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpf_m hz0_pos.le) (by positivity)


lemma h5Dispersion3_dispersion3_smt_all_diff
    {a : ℤ} {B₀ : ℝ} (hB₀ : 1 ≤ B₀) {kB E_mb : ℕ} (hkB : kB = ⌈B₀⌉₊)
    (hEmb : E_mb = 2 ^ (2 * kB) + 4 * 2 ^ kB + 10)
    {x Q R M N : ℝ} (hx : 16 ≤ x) (hQ : (1 : ℝ) / 2 ≤ Q) (hR : (1 : ℝ) / 2 ≤ R)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hQx : Q ≤ x) (hRx : R ≤ x) (hNx : N ≤ x)
    {lam : ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hlam : LamDivisorBounded B₀ lam) (hlam_r : LamRoughSupported (z0Param x) lam)
    (hα : DivisorBounded B₀ α) :
    ‖h5Dispersion3_dispersionSMTAll a Q R M N lam α - dispersionSMT a Q R M N lam α‖ ≤
      (4096 * (2 : ℝ) ^ kB * (4 : ℝ) ^ E_mb) * (M * N ^ 2 / Q) * ((Real.log x) ^ E_mb / z0Param x) := by
  have hQ_pos : 0 < Q := by linarith
  have hM_pos : 0 < M := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hz0_pos : 0 < z0Param x := by
    unfold z0Param
    have hll : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
    exact Real.rpow_pos_of_pos (by linarith) _
  let X_q : ℕ := ⌊3 * Q⌋₊ + 1
  let Qset := (Finset.Icc 1 X_q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let Rset := (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs)
  have hXq1 : 1 ≤ X_q := by omega
  have hflR1 : 1 ≤ ⌊2 * R⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hflN1 : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hlogQ := one_add_log_le_four_log hx hXq1 (by dsimp only [X_q]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 3 * Q)])
  have hlogR := one_add_log_le_four_log hx hflR1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * R)])
  have hlogN := one_add_log_le_four_log hx hflN1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * N)])
  have hMbh : ‖(M : ℂ) * SwitchSqrt.bumpHat 0‖ ≤ 2 * M := by
    obtain ⟨c₀, hc0_lo, hc0_hi, hbh⟩ := SwitchSqrt.bumpHat_zero_real
    rw [hbh, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hM_pos.le,
      Real.norm_of_nonneg (by linarith)]
    nlinarith
  have hsum_α : (∑ n ∈ dyadicIoc N, ‖α n‖) ≤ 2 * N * (4 * Real.log x) ^ (2 ^ kB) := by
    have hsub := dyadicIoc_subset_Icc hN
    calc (∑ n ∈ dyadicIoc N, ‖α n‖)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n.divisors.card : ℝ) ^ B₀) :=
          (Finset.sum_le_sum fun n hn => hα n (Finset.mem_Icc.mp (hsub hn)).1).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ ≤ (⌊2 * N⌋₊ : ℝ) * (Real.log (⌊2 * N⌋₊ : ℝ) + 1) ^ (2 ^ kB) := by
          rw [hkB]; exact sum_divisors_rpow_le (B := B₀) (by linarith) hflN1
      _ ≤ (2 * N) * (4 * Real.log x) ^ (2 ^ kB) :=
          mul_le_mul (Nat.floor_le (by positivity))
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hflN1 : (1 : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)); linarith)
              (by linarith) _) (by positivity) (by positivity)
  have hsum_r : (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) ≤
      2 * (4 * Real.log x) ^ (2 ^ kB + 1) := by
    have hsub : Rset ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := (Finset.filter_subset _ _).trans (dyadicIoc_subset_Icc_nonneg R)
    calc _ ≤ ∑ r ∈ Finset.Icc 1 ⌊2 * R⌋₊, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
      _ ≤ 2 * (1 + Real.log (⌊2 * R⌋₊ : ℝ)) ^ (2 ^ kB + 1) := by
          rw [hkB]; exact sum_divisors_rpow_div_totient_le (B := B₀) (by linarith) hflR1
      _ ≤ 2 * (4 * Real.log x) ^ (2 ^ kB + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (by have := Real.log_nonneg (by exact_mod_cast hflR1 : (1 : ℝ) ≤ (⌊2 * R⌋₊ : ℝ)); linarith) hlogR _) (by norm_num)
  have hsum_q : (∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) ≤
      2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) := by
    have hceil2 : ⌈2 * B₀⌉₊ ≤ 2 * kB := by
      have : 2 * B₀ ≤ ((2 * kB : ℕ) : ℝ) := by push_cast; rw [hkB]; have := Nat.le_ceil B₀; linarith
      exact Nat.ceil_le.mpr this
    calc _ ≤ ∑ q ∈ Finset.Icc 1 X_q, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
      _ ≤ 2 * (1 + Real.log (X_q : ℝ)) ^ (2 ^ ⌈2 * B₀⌉₊ + 1) :=
          sum_divisors_rpow_div_totient_le (B := 2 * B₀) (by linarith) hXq1
      _ ≤ 2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_left₀
            (by have := Real.log_nonneg (by exact_mod_cast hXq1 : (1 : ℝ) ≤ (X_q : ℝ)); linarith) hlogQ _).trans
            (pow_le_pow_right₀ (by linarith) (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hceil2) 1))) (by norm_num)
  let F_bad : ℝ := (2 ^ (kB + 2) * (4 * Real.log x) ^ (2 ^ kB + 1)) * (8 * Real.log x / z0Param x)
  have hFbad_nn : 0 ≤ F_bad := by positivity
  have hdiff : h5Dispersion3_dispersionSMTAll a Q R M N lam α - dispersionSMT a Q R M N lam α =
      ((M : ℂ) * SwitchSqrt.bumpHat 0) *
      ∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
        ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          (lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q * r₁ * r₂).totient : ℕ) : ℂ) /
            ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ * r₂ : ℕ) : ℂ))) *
          ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
            if Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (¬ Nat.Coprime n₁ r₁ ∨ ¬ Nat.Coprime n₂ r₂)
            then α n₁ * starRingEnd ℂ (α n₂) else 0 := by
    unfold h5Dispersion3_dispersionSMTAll dispersionSMT
    rw [← mul_sub]; congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro q _
    rw [← mul_sub]; congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r₁ _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r₂ _
    rw [← mul_sub]; congr 1
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro n₁ _
    rw [Finset.sum_filter, Finset.sum_filter]
    have hsplit_inner : (if Nat.Coprime n₁ q then ∑ x ∈ dyadicIoc N, if Nat.Coprime x q then α n₁ * starRingEnd ℂ (α x) else 0 else 0) -
        (if Nat.Coprime n₁ (q * r₁) then ∑ x ∈ dyadicIoc N, if Nat.Coprime x (q * r₂) then α n₁ * starRingEnd ℂ (α x) else 0 else 0) =
        ∑ n₂ ∈ dyadicIoc N, if Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (¬ Nat.Coprime n₁ r₁ ∨ ¬ Nat.Coprime n₂ r₂)
          then α n₁ * starRingEnd ℂ (α n₂) else 0 := by
      have h1 : (if Nat.Coprime n₁ q then ∑ x ∈ dyadicIoc N, if Nat.Coprime x q then α n₁ * starRingEnd ℂ (α x) else 0 else 0) =
          ∑ n₂ ∈ dyadicIoc N, if Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q then α n₁ * starRingEnd ℂ (α n₂) else 0 := by
        by_cases h : Nat.Coprime n₁ q
        · rw [ite_eq_left h]; apply Finset.sum_congr rfl; intro n₂ _
          by_cases h2 : Nat.Coprime n₂ q
          · rw [ite_eq_left h2, ite_eq_left ⟨h, h2⟩]
          · rw [ite_eq_right h2, ite_eq_right (fun hc => h2 hc.2)]
        · rw [ite_eq_right h]; symm; apply Finset.sum_eq_zero; intro n₂ _
          rw [ite_eq_right (fun hc => h hc.1)]
      have h2 : (if Nat.Coprime n₁ (q * r₁) then ∑ x ∈ dyadicIoc N, if Nat.Coprime x (q * r₂) then α n₁ * starRingEnd ℂ (α x) else 0 else 0) =
          ∑ n₂ ∈ dyadicIoc N, if Nat.Coprime n₁ (q * r₁) ∧ Nat.Coprime n₂ (q * r₂) then α n₁ * starRingEnd ℂ (α n₂) else 0 := by
        by_cases h : Nat.Coprime n₁ (q * r₁)
        · rw [ite_eq_left h]; apply Finset.sum_congr rfl; intro n₂ _
          by_cases h2 : Nat.Coprime n₂ (q * r₂)
          · rw [ite_eq_left h2, ite_eq_left ⟨h, h2⟩]
          · rw [ite_eq_right h2, ite_eq_right (fun hc => h2 hc.2)]
        · rw [ite_eq_right h]; symm; apply Finset.sum_eq_zero; intro n₂ _
          rw [ite_eq_right (fun hc => h hc.1)]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro n₂ _
      simp only [Nat.coprime_mul_iff_right]
      by_cases hq1 : Nat.Coprime n₁ q
      · by_cases hq2 : Nat.Coprime n₂ q
        · by_cases hr1 : Nat.Coprime n₁ r₁
          · by_cases hr2 : Nat.Coprime n₂ r₂
            · rw [ite_eq_left ⟨hq1, hq2⟩, ite_eq_left ⟨⟨hq1, hr1⟩, hq2, hr2⟩, ite_eq_right (by tauto), sub_self]
            · rw [ite_eq_left ⟨hq1, hq2⟩, ite_eq_right (by tauto), ite_eq_left ⟨hq1, hq2, Or.inr hr2⟩, sub_zero]
          · rw [ite_eq_left ⟨hq1, hq2⟩, ite_eq_right (by tauto), ite_eq_left ⟨hq1, hq2, Or.inl hr1⟩, sub_zero]
        · rw [ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto), sub_self]
      · rw [ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto), sub_self]
    exact hsplit_inner
  rw [hdiff, norm_mul]
  have hinner_bd : ‖∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
      ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        (lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q * r₁ * r₂).totient : ℕ) : ℂ) /
          ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ * r₂ : ℕ) : ℂ))) *
        ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
          if Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (¬ Nat.Coprime n₁ r₁ ∨ ¬ Nat.Coprime n₂ r₂)
          then α n₁ * starRingEnd ℂ (α n₂) else 0‖ ≤
      (4 / Q) * (∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
        (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) * F_bad *
        (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have hq_pull : (4 / Q) * (∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
        (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) * F_bad * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 =
        ∑ q ∈ Qset, (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
          (2 * (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) * F_bad * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hq_pull]
    apply Finset.sum_le_sum; intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hq_rhs_nn : 0 ≤ (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
        (2 * (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) * F_bad * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2) :=
      mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hQ_pos.le)
        (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun _ _ => div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))
          hFbad_nn) (sq_nonneg _))
    by_cases hbq : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0
    · rw [hbq, Complex.ofReal_zero, zero_mul, norm_zero]; exact hq_rhs_nn
    · have hqlo : Q / 2 < (q : ℝ) := (bumpFun_ne_zero_bounds hQ_pos hbq).1
      have hq_inv : (1 : ℝ) / (q : ℝ) ≤ 2 / Q := by rw [div_le_div_iff₀ (by exact_mod_cast hq1) hQ_pos]; linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (SwitchSqrt.bumpFun_le_one _)).trans ?_
      have hqt_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1

      have hpush_r : ‖∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            (lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q * r₁ * r₂).totient : ℕ) : ℂ) /
              ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ * r₂ : ℕ) : ℂ))) *
            ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
              if Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (¬ Nat.Coprime n₁ r₁ ∨ ¬ Nat.Coprime n₂ r₂)
              then α n₁ * starRingEnd ℂ (α n₂) else 0‖ ≤
          (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
            ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, ‖α n₁‖ * ‖α n₂‖ *
              ((∑ r₁ ∈ Rset.filter (fun r₁ : ℕ => ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁),
                  ((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
                (∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) +
               (∑ r₁ ∈ Rset, ((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
                (∑ r₂ ∈ Rset.filter (fun r₂ : ℕ => ¬ Nat.Coprime n₂ r₂ ∧ IsRoughGt (z0Param x) r₂),
                  ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ))) := by
        have hstep1 : ‖∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
              (lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q * r₁ * r₂).totient : ℕ) : ℂ) /
                ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ * r₂ : ℕ) : ℂ))) *
              ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
                if Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (¬ Nat.Coprime n₁ r₁ ∨ ¬ Nat.Coprime n₂ r₂)
                then α n₁ * starRingEnd ℂ (α n₂) else 0‖ ≤
            ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
              (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
              (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) *
              (‖α n₁‖ * ‖α n₂‖) *
              ((if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0) +
               (if ¬ Nat.Coprime n₂ r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
          have hr₁1 : 1 ≤ r₁ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₁).1)).1
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => ?_)
          have hr₂1 : 1 ≤ r₂ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₂).1)).1
          have hr12_nn : 0 ≤ (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
              (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) :=
            mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hQ_pos.le)
              (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))
              (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))
              (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
          by_cases hlam0 : lam q r₁ = 0 ∨ lam q r₂ = 0
          · have hz : lam q r₁ * starRingEnd ℂ (lam q r₂) = 0 := by rcases hlam0 with h | h <;> simp [h]
            rw [hz, zero_mul, zero_div, zero_mul, norm_zero]
            exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              mul_nonneg (mul_nonneg hr12_nn (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
                (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
          · push Not at hlam0
            have hr1_rough : IsRoughGt (z0Param x) r₁ := hlam_r q r₁ hlam0.1
            have hr2_rough : IsRoughGt (z0Param x) r₂ := hlam_r q r₂ hlam0.2
            rw [norm_mul]
            have hcoef_le : ‖lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q * r₁ * r₂).totient : ℕ) : ℂ) /
                  ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ * r₂ : ℕ) : ℂ))‖ ≤
                (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
                (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
                (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) := by
              rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, starRingEnd_apply, norm_star,
                Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
              have hlam_bd := h5Dispersion3_d3_norm_lam_mul_le hB₀ hlam hq1 hr₁1 hr₂1
              have htot := h5Dispersion3_d3_tot_ratio_le hq1 hr₁1 hr₂1
              have htot' : ((q * r₁ * r₂).totient : ℝ) /
                  (((q * r₁).totient : ℝ) * ((q * r₂).totient : ℝ) * ((q * r₁ * r₂ : ℕ) : ℝ)) ≤
                  1 / ((q.totient : ℝ) * (q : ℝ) * (r₁.totient : ℝ) * (r₂.totient : ℝ)) := by
                have h1 := div_le_div_of_nonneg_right htot hqt_pos.le
                have hrew1 : ((q.totient : ℝ) * ((q * r₁ * r₂).totient : ℝ)) /
                    (((q * r₁).totient : ℝ) * ((q * r₂).totient : ℝ) * ((q * r₁ * r₂ : ℕ) : ℝ)) / (q.totient : ℝ) =
                    ((q * r₁ * r₂).totient : ℝ) /
                    (((q * r₁).totient : ℝ) * ((q * r₂).totient : ℝ) * ((q * r₁ * r₂ : ℕ) : ℝ)) := by
                  field_simp [hqt_pos.ne']
                have hrew2 : 1 / ((q : ℝ) * (r₁.totient : ℝ) * (r₂.totient : ℝ)) / (q.totient : ℝ) =
                    1 / ((q.totient : ℝ) * (q : ℝ) * (r₁.totient : ℝ) * (r₂.totient : ℝ)) := by ring
                rwa [hrew1, hrew2] at h1
              have hlam_nn : 0 ≤ (q.divisors.card : ℝ) ^ (2 * B₀) * (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀ :=
                mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
                  (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              calc ‖lam q r₁‖ * ‖lam q r₂‖ * ((q * r₁ * r₂).totient : ℝ) /
                    (((q * r₁).totient : ℝ) * ((q * r₂).totient : ℝ) * ((q * r₁ * r₂ : ℕ) : ℝ))
                  = (‖lam q r₁‖ * ‖lam q r₂‖) * (((q * r₁ * r₂).totient : ℝ) /
                      (((q * r₁).totient : ℝ) * ((q * r₂).totient : ℝ) * ((q * r₁ * r₂ : ℕ) : ℝ))) := by ring
                _ ≤ ((q.divisors.card : ℝ) ^ (2 * B₀) * (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀) *
                      (1 / ((q.totient : ℝ) * (q : ℝ) * (r₁.totient : ℝ) * (r₂.totient : ℝ))) :=
                    mul_le_mul hlam_bd htot' (by positivity) hlam_nn
                _ = (1 / (q : ℝ)) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
                      (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
                      (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) := by ring
                _ ≤ (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
                      (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
                      (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq_inv
                      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hqt_pos.le))
                      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))
                      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
            have hsum_n : ‖∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
                  if Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (¬ Nat.Coprime n₁ r₁ ∨ ¬ Nat.Coprime n₂ r₂)
                  then α n₁ * starRingEnd ℂ (α n₂) else 0‖ ≤
                ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, (‖α n₁‖ * ‖α n₂‖) *
                  ((if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0) +
                   (if ¬ Nat.Coprime n₂ r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0)) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ _ => ?_)
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ _ => ?_)
              by_cases hc : Nat.Coprime n₁ q ∧ Nat.Coprime n₂ q ∧ (¬ Nat.Coprime n₁ r₁ ∨ ¬ Nat.Coprime n₂ r₂)
              · rw [ite_eq_left hc, norm_mul, starRingEnd_apply, norm_star]
                rcases hc.2.2 with h1 | h2
                · have h1_eq : (if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0) = 1 :=
                    ite_eq_left ⟨h1, hr1_rough⟩
                  rw [h1_eq]
                  have hnn : (0 : ℝ) ≤ (if ¬ Nat.Coprime n₂ r₂ ∧ IsRoughGt (z0Param x) r₂ then 1 else 0) := by split_ifs <;> norm_num
                  exact le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith only [hnn])
                · have h2_eq : (if ¬ Nat.Coprime n₂ r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0) = 1 :=
                    ite_eq_left ⟨h2, hr2_rough⟩
                  rw [h2_eq]
                  have hnn : (0 : ℝ) ≤ (if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then 1 else 0) := by split_ifs <;> norm_num
                  exact le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith only [hnn])
              · rw [ite_eq_right hc, norm_zero]
                exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
            refine (mul_le_mul hcoef_le hsum_n (norm_nonneg _) hr12_nn).trans_eq ?_
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n₁ _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n₂ _; ring
        refine hstep1.trans_eq ?_

        have hsw : (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
              (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
              (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) *
              (‖α n₁‖ * ‖α n₂‖) *
              ((if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0) +
               (if ¬ Nat.Coprime n₂ r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0))) =
            ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
              (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
              (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) *
              (‖α n₁‖ * ‖α n₂‖) *
              ((if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0) +
               (if ¬ Nat.Coprime n₂ r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0)) := by
          have ha : ∀ r₁, (∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
              (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
              (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) *
              (‖α n₁‖ * ‖α n₂‖) *
              ((if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0) +
               (if ¬ Nat.Coprime n₂ r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0))) =
              ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, ∑ r₂ ∈ Rset,
              (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
              (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) *
              (‖α n₁‖ * ‖α n₂‖) *
              ((if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0) +
               (if ¬ Nat.Coprime n₂ r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0)) := fun r₁ => by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro n₁ _; exact Finset.sum_comm
          simp_rw [ha]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro n₁ _; exact Finset.sum_comm
        rw [hsw, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n₁ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n₂ _
        rw [mul_add, mul_add]
        have hfac1 : (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) * (‖α n₁‖ * ‖α n₂‖ *
            ((∑ r₁ ∈ Rset.filter (fun r₁ : ℕ => ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁),
                ((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)))) =
            ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
              (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
              (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) * (‖α n₁‖ * ‖α n₂‖) *
              (if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0) := by
          rw [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r₁ _
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r₂ _; split_ifs <;> ring
        have hfac2 : (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) * (‖α n₁‖ * ‖α n₂‖ *
            ((∑ r₁ ∈ Rset, ((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (∑ r₂ ∈ Rset.filter (fun r₂ : ℕ => ¬ Nat.Coprime n₂ r₂ ∧ IsRoughGt (z0Param x) r₂),
                ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)))) =
            ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
              (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
              (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) * (‖α n₁‖ * ‖α n₂‖) *
              (if ¬ Nat.Coprime n₂ r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0) := by
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r₁ _
          rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r₂ _; split_ifs <;> ring
        have hsplit_s : (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
              (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
              (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) *
              (‖α n₁‖ * ‖α n₂‖) *
              ((if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0) +
               (if ¬ Nat.Coprime n₂ r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0))) =
            (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
              (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
              (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) *
              (‖α n₁‖ * ‖α n₂‖) *
              (if ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁ then (1 : ℝ) else 0)) +
            (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
              (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
              (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) *
              (‖α n₁‖ * ‖α n₂‖) *
              (if ¬ Nat.Coprime n₂ r₂ ∧ IsRoughGt (z0Param x) r₂ then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r₁ _
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r₂ _; ring
        rw [hsplit_s, ← hfac1, ← hfac2]
      refine hpush_r.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (div_nonneg (by norm_num) hQ_pos.le)
        (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hqt_pos.le))
      have hn_bd : (∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, ‖α n₁‖ * ‖α n₂‖ *
            ((∑ r₁ ∈ Rset.filter (fun r₁ : ℕ => ¬ Nat.Coprime n₁ r₁ ∧ IsRoughGt (z0Param x) r₁),
                ((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) +
             (∑ r₁ ∈ Rset, ((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (∑ r₂ ∈ Rset.filter (fun r₂ : ℕ => ¬ Nat.Coprime n₂ r₂ ∧ IsRoughGt (z0Param x) r₂),
                ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)))) ≤
          ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, ‖α n₁‖ * ‖α n₂‖ *
            (2 * (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) * F_bad) := by
        apply Finset.sum_le_sum; intro n₁ hn₁
        apply Finset.sum_le_sum; intro n₂ hn₂
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        have hn1I := Finset.mem_Icc.mp (dyadicIoc_subset_Icc hN hn₁)
        have hn2I := Finset.mem_Icc.mp (dyadicIoc_subset_Icc hN hn₂)
        have hn1_x2 : (n₁ : ℝ) ≤ x ^ 2 := by
          have h1 : (n₁ : ℝ) ≤ 2 * N := (Nat.cast_le.mpr hn1I.2).trans (Nat.floor_le (by positivity))
          nlinarith only [h1, hNx, hx]
        have hn2_x2 : (n₂ : ℝ) ≤ x ^ 2 := by
          have h1 : (n₂ : ℝ) ≤ 2 * N := (Nat.cast_le.mpr hn2I.2).trans (Nat.floor_le (by positivity))
          nlinarith only [h1, hNx, hx]
        have hb1 := h5Dispersion3_d3_sum_r_not_coprime_le (a := a) hB₀ hkB hx hR hRx hn1I.1 hn1_x2
        have hb2 := h5Dispersion3_d3_sum_r_not_coprime_le (a := a) hB₀ hkB hx hR hRx hn2I.1 hn2_x2
        have hsr_nn : 0 ≤ ∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ) :=
          Finset.sum_nonneg fun _ _ => div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
        have h1 := mul_le_mul_of_nonneg_right hb1 hsr_nn
        have h2 := mul_le_mul_of_nonneg_left hb2 hsr_nn
        dsimp only [F_bad] at *
        linarith only [h1, h2]
      refine hn_bd.trans_eq ?_
      have hsq : (∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, ‖α n₁‖ * ‖α n₂‖ *
            (2 * (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) * F_bad)) =
          (2 * (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) * F_bad) *
            (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 := by
        set K_r : ℝ := 2 * (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) * F_bad
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n₁ _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n₂ _; ring
      exact hsq
  have hprod := mul_le_mul hMbh (hinner_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hsum_q (by positivity)) hsum_r
      (Finset.sum_nonneg fun _ _ => div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)) (by positivity)) hFbad_nn)
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hsum_α 2) (sq_nonneg _) (by positivity)))
    (norm_nonneg _) (by positivity)
  refine hprod.trans ?_
  dsimp only [F_bad]
  have hrew : 2 * M * ((4 / Q) * (2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1)) * (2 * (4 * Real.log x) ^ (2 ^ kB + 1)) *
        ((2 ^ (kB + 2) * (4 * Real.log x) ^ (2 ^ kB + 1)) * (8 * Real.log x / z0Param x)) *
        (2 * N * (4 * Real.log x) ^ (2 ^ kB)) ^ 2) =
      (4096 * (2 : ℝ) ^ kB) * (M * N ^ 2 / Q) *
        (((4 * Real.log x) ^ (2 ^ (2 * kB) + 1) * (4 * Real.log x) ^ (2 ^ kB + 1) *
          (4 * Real.log x) ^ (2 ^ kB + 1) * Real.log x * ((4 * Real.log x) ^ (2 ^ kB)) ^ 2) / z0Param x) := by
    rw [show kB + 2 = kB + 1 + 1 by omega, pow_succ, pow_succ]; ring
  rw [hrew]
  have hpow_le : (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) * (4 * Real.log x) ^ (2 ^ kB + 1) *
      (4 * Real.log x) ^ (2 ^ kB + 1) * Real.log x * ((4 * Real.log x) ^ (2 ^ kB)) ^ 2 ≤
      (4 * Real.log x) ^ E_mb := by
    have hl1 : Real.log x ≤ 4 * Real.log x := by linarith
    have h1 : (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) * (4 * Real.log x) ^ (2 ^ kB + 1) *
        (4 * Real.log x) ^ (2 ^ kB + 1) * Real.log x * ((4 * Real.log x) ^ (2 ^ kB)) ^ 2 ≤
        (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) * (4 * Real.log x) ^ (2 ^ kB + 1) *
        (4 * Real.log x) ^ (2 ^ kB + 1) * (4 * Real.log x) ^ 1 * ((4 * Real.log x) ^ (2 ^ kB)) ^ 2 := by
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl1 (by positivity)) (by positivity)
    refine h1.trans ?_
    rw [← pow_mul, mul_comm (2 ^ kB) 2, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    have hexp : 2 ^ (2 * kB) + 1 + (2 ^ kB + 1) + (2 ^ kB + 1) + 1 + 2 * 2 ^ kB ≤ E_mb := by
      rw [hEmb]; set a₁ := 2 ^ kB; set a₂ := 2 ^ (2 * kB); omega
    exact pow_le_pow_right₀ (by linarith) hexp
  have hdiv := div_le_div_of_nonneg_right hpow_le hz0_pos.le
  refine (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq ?_
  rw [mul_pow]; ring


end Dispersion3
end
end Conjectures.Goldbach.Maynard11over21
