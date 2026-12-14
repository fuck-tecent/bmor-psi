import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIBoxModelSieve
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityAssemblyStrip
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityAssemblyT1

/-!
# Friedlander-Iwaniec Spin Type II: Iterated Buchstab & Rosser Sieve Reduction

Reduces the target lower bound `boxRoughCount_sift_lower_of_typeI_74` (constant `881 / 1000`)
from `BoxRoughCountTypeI74Prop` (`D = floor(X^(74/100))`) to decoupled dyadic Type II box
cancellation `TypeIIBoxCancellationProp` on `M in [X^(1/4 + delta), X^(1/2 - delta)]` for
prime-box (`Case P`) and prime-times-composite (`Case C`) coefficients `TypeIIAlphaSpec`.

Key steps:
1. Support & square-prime bounds for `boxRoughCount` and `boxModel` (`p^2 | n` with `p >= z1`).
2. Shifted two-stage Rosser-Iwaniec comparison and upper bounds for arbitrary odd squarefree
   moduli `d` with all prime factors `>= z1`, using exact injectivity of `(d, e) -> d * e`.
3. Exact finite-depth iterated Buchstab tree from `z3 = floor(X^(1/2 - delta))` down to
   `z1 = floor(X^(1/200))` stopping at `U = floor(X^(1/4 + delta))`, proving that the
   corner overflow `z3 < d * p` occurs ONLY at depth `r = 2` (`p, q in [z3 / U, U]`).
4. Fixed-ratio (`11 / 10`) geometric decoupling of the Type II leaves into `O((log X)^2)`
   pure product boxes, keeping total Type II error `O(X^(3/4) / (log X)^4)`.
-/

open scoped BigOperators Classical

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

section Interfaces

/-- Type I level-of-distribution hypothesis up to `D = floor(X^(74/100))` for
`boxRoughCount X (floor ((log X)^30))`. -/
def BoxRoughCountTypeI74Prop : Prop :=
  ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
    let D := Nat.floor ((X : ℝ) ^ ((74 : ℝ) / 100))
    (∑ d ∈ oddSqfModuli D,
      |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀|) ≤
      boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3

/-- Structured Type II coefficient specification arising from iterated Buchstab leaves:
either (Case P) the indicator of primes in a subinterval `[M_lo, M_hi] subset [M, 2 M]`,
or (Case C) the indicator of products `p * u in [M, 2 M]` where `p in [P_lo, P_hi]` is prime
with `P_lo >= floor(X^(1/200))` and `u in U_set` is odd squarefree with `u >= floor(X^(1/200))`,
`u.primeFactors.card <= 99`, and every prime factor of `u` strictly exceeding `P_hi`. -/
def TypeIIAlphaSpec (X M : ℕ) (α : ℕ → ℝ) : Prop :=
  (∃ M_lo M_hi : ℕ,
    M ≤ M_lo ∧ M_lo ≤ M_hi ∧ M_hi ≤ 2 * M ∧
    ∀ d : ℕ, α d = if d ∈ (Finset.Icc M_lo M_hi).filter Nat.Prime then 1 else 0) ∨
  (∃ (P_lo P_hi : ℕ) (U_set : Finset ℕ),
    Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200)) ≤ P_lo ∧ P_lo ≤ P_hi ∧
    (∀ u ∈ U_set, Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200)) ≤ u ∧ u ≤ 2 * M ∧
      Odd u ∧ Squarefree u ∧ u.primeFactors.card ≤ 99 ∧
      ∀ q ∈ u.primeFactors, P_hi < q) ∧
    (∀ p ∈ (Finset.Icc P_lo P_hi).filter Nat.Prime, ∀ u ∈ U_set,
      M ≤ p * u ∧ p * u ≤ 2 * M) ∧
    ∀ d : ℕ, α d = if ∃ p ∈ (Finset.Icc P_lo P_hi).filter Nat.Prime, ∃ u ∈ U_set, p * u = d then 1 else 0)

/-- Decoupled dyadic Type II box cancellation hypothesis between `boxRoughCount` and `boxModel`
for `M in [floor(X^(1/4 + delta)), floor(X^(1/2 - delta))]` and `TypeIIAlphaSpec X M alpha`. -/
def TypeIIBoxCancellationProp : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 1000 →
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      ∀ (M : ℕ) (α β : ℕ → ℝ),
        Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4 + δ)) ≤ M →
        M ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) →
        TypeIIAlphaSpec X M α →
        (∀ r, |β r| ≤ 1) →
        (∀ r, β r ≠ 0 → ∀ p, Nat.Prime p → p < Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200)) → ¬ p ∣ r) →
        |∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
          if 2 ≤ d * m ∧ d * m ≤ X then
            α d * β m * ((boxRoughCount X z₀ (d * m) : ℝ) - boxModel X z₀ (d * m))
          else 0| ≤
        (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6

end Interfaces

section SupportAndSquareBounds

lemma boxRoughCount_eq_zero_of_lt_boxP1_pow4 {X z₀ n : ℕ} (hn : n < (boxP1 X) ^ 4) :
    boxRoughCount X z₀ n = 0 := by
  unfold boxRoughCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro kb hkb heq
  have hb1 : boxP1 X ≤ kb.2 := (Finset.mem_Icc.mp (mem_boxRoughs_iff.mp (Finset.mem_product.mp hkb).2).1).1
  have hpow : (boxP1 X) ^ 4 ≤ kb.2 ^ 4 := Nat.pow_le_pow_left hb1 4
  omega

lemma box_sum_le_X {X k b : ℕ} (hk : k ≤ boxK X) (hb : b ≤ boxP2 X) :
    (2 * k) ^ 2 + b ^ 4 ≤ X := by
  have hK_sq : (2 * k) ^ 2 ≤ X / 4 := by
    have h1 : 2 * k ≤ Nat.sqrt X / 2 := by unfold boxK at hk; omega
    calc (2 * k) ^ 2 ≤ (Nat.sqrt X / 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (Nat.sqrt X / 2) * (Nat.sqrt X / 2) := sq _
      _ ≤ (Nat.sqrt X * Nat.sqrt X) / 4 := by
          rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
          have h2 : 2 * (Nat.sqrt X / 2) ≤ Nat.sqrt X := by omega
          nlinarith
      _ ≤ X / 4 := Nat.div_le_div_right (Nat.sqrt_le X)
  have hb4 : b ^ 4 ≤ X / 16 := by
    have h1 : b ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 := hb
    have hfl : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      Nat.floor_le (by positivity)
    have hbR : (b : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / 2 := by
      have h2 : ((2 * b : ℕ) : ℝ) ≤ (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by
        exact_mod_cast (by omega : 2 * b ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)))
      push_cast at h2; linarith
    have hpow : (b : ℝ) ^ 4 ≤ ((X : ℝ) ^ ((1 : ℝ) / 4) / 2) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hbR 4
    have hX4 : ((X : ℝ) ^ ((1 : ℝ) / 4) / 2) ^ 4 = (X : ℝ) / 16 := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [hX4] at hpow
    have h16 : (16 * b ^ 4 : ℝ) ≤ (X : ℝ) := by linarith
    have h16N : 16 * b ^ 4 ≤ X := by exact_mod_cast h16
    omega
  omega

lemma boxRoughCount_eq_zero_of_gt_X {X z₀ n : ℕ} (hn : X < n) :
    boxRoughCount X z₀ n = 0 := by
  unfold boxRoughCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro kb hkb heq
  rcases Finset.mem_product.mp hkb with ⟨hk, hb⟩
  have hle := box_sum_le_X (Finset.mem_Icc.mp hk).2 (Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hb).1).2
  omega

lemma boxModel_eq_zero_of_gt_X {X z₀ n : ℕ} (hn : X < n) :
    boxModel X z₀ n = 0 := by
  unfold boxModel boxProfileWeight
  suffices h0 : (∑ b ∈ boxRoughs X z₀,
      if (2 * boxK0 X) ^ 2 + b ^ 4 < n ∧ n ≤ (2 * boxK X) ^ 2 + b ^ 4 then
        1 / (4 * Real.sqrt ((n - b ^ 4 : ℕ) : ℝ)) else 0) = 0 by
    rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hle := box_sum_le_X le_rfl (Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hb).1).2
  exact ite_eq_right (by omega)

lemma boxRoughMainTerm_ge_boxMainTerm {X z₀ : ℕ} (hz₀ : z₀ ≤ boxP1 X) :
    boxMainTerm X ≤ boxRoughMainTerm X z₀ := by
  unfold boxMainTerm boxRoughMainTerm
  have hsub : boxPrimes X ⊆ boxRoughs X z₀ := by
    intro b hb
    rw [mem_boxPrimes_iff] at hb
    rw [mem_boxRoughs_iff]
    refine ⟨hb.1, fun q hq hqz hqb => ?_⟩
    have hqb_eq : q = b := (hb.2.eq_one_or_self_of_dvd q hqb).resolve_left hq.ne_one
    have hb_ge : boxP1 X ≤ b := (Finset.mem_Icc.mp hb.1).1
    omega
  have hcard : ((boxPrimes X).card : ℝ) ≤ ((boxRoughs X z₀).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _)

/-- Elementary telescoping sum of `boxProfileWeight X z₀ (d * m)` over `1 <= m <= X / d`:
for any `d >= 1`, `sum_{m in Icc 1 (X/d)} boxProfileWeight X z₀ (d * m) <= (boxK X / d + 1) * |boxRoughs|`. -/
lemma sum_boxProfileWeight_mul_le {X z₀ d : ℕ} (hd : 1 ≤ d) :
    (∑ m ∈ Finset.Icc 1 (X / d), boxProfileWeight X z₀ (d * m)) ≤
      ((boxK X : ℝ) / (d : ℝ) + 1) * ((boxRoughs X z₀).card : ℝ) := by
  unfold boxProfileWeight
  rw [Finset.sum_comm]
  have hper_b : ∀ b ∈ boxRoughs X z₀,
      (∑ m ∈ Finset.Icc 1 (X / d),
        if (2 * boxK0 X) ^ 2 + b ^ 4 < d * m ∧ d * m ≤ (2 * boxK X) ^ 2 + b ^ 4 then
          1 / (4 * Real.sqrt ((d * m - b ^ 4 : ℕ) : ℝ)) else 0) ≤
        (boxK X : ℝ) / (d : ℝ) + 1 := by
    intro b _
    set S := (Finset.Icc 1 (X / d)).filter
      (fun m => (2 * boxK0 X) ^ 2 + b ^ 4 < d * m ∧ d * m ≤ (2 * boxK X) ^ 2 + b ^ 4)
    rw [← Finset.sum_filter]
    by_cases hne : S.Nonempty
    · set m₀ := S.min' hne
      set m₁ := S.max' hne
      have hm₀_mem : m₀ ∈ Finset.Icc 1 (X / d) ∧ (2 * boxK0 X) ^ 2 + b ^ 4 < d * m₀ ∧
          d * m₀ ≤ (2 * boxK X) ^ 2 + b ^ 4 := Finset.mem_filter.mp (Finset.min'_mem S hne)
      have hm₁_mem : m₁ ∈ Finset.Icc 1 (X / d) ∧ (2 * boxK0 X) ^ 2 + b ^ 4 < d * m₁ ∧
          d * m₁ ≤ (2 * boxK X) ^ 2 + b ^ 4 := Finset.mem_filter.mp (Finset.max'_mem S hne)
      have hS_sub : S ⊆ Finset.Icc m₀ m₁ := fun m hm =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le S m hm, Finset.le_max' S m hm⟩
      have hm0_le : m₀ ≤ m₁ := Finset.min'_le S m₁ (Finset.max'_mem S hne)
      have hIcc_split : Finset.Icc m₀ m₁ = insert m₀ (Finset.Icc (m₀ + 1) m₁) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hm0_not : m₀ ∉ Finset.Icc (m₀ + 1) m₁ := by simp only [Finset.mem_Icc]; omega
      have hfirst : 1 / (4 * Real.sqrt ((d * m₀ - b ^ 4 : ℕ) : ℝ)) ≤ 1 := by
        have hpos : 1 ≤ d * m₀ - b ^ 4 := by
          have hK0 := boxK0_pos X
          have hlt := hm₀_mem.2.1
          have hsq4 : 4 ≤ (2 * boxK0 X) ^ 2 := by nlinarith
          omega
        have hsq : (1 : ℝ) ≤ Real.sqrt ((d * m₀ - b ^ 4 : ℕ) : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; exact_mod_cast hpos
        exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) (by linarith)).trans_eq (by norm_num)
      have hstep : ∀ m ∈ Finset.Icc (m₀ + 1) m₁,
          1 / (4 * Real.sqrt ((d * m - b ^ 4 : ℕ) : ℝ)) ≤
            (Real.sqrt ((d * m - b ^ 4 : ℕ) : ℝ) - Real.sqrt ((d * (m - 1) - b ^ 4 : ℕ) : ℝ)) /
              (2 * (d : ℝ)) := by
        intro m hm
        have hm_lo := (Finset.mem_Icc.mp hm).1
        have hd_ge_b4 : b ^ 4 ≤ d * (m - 1) := by
          have h1 : d * m₀ ≤ d * (m - 1) := Nat.mul_le_mul_left d (by omega)
          have hlt := hm₀_mem.2.1; omega
        have hpos_m : 0 < ((d * m - b ^ 4 : ℕ) : ℝ) := by
          have : b ^ 4 < d * m := by
            have h1 : d * m₀ ≤ d * m := Nat.mul_le_mul_left d (by omega)
            have hlt := hm₀_mem.2.1; omega
          exact_mod_cast (by omega : 0 < d * m - b ^ 4)
        have hdiff_R : ((d * m - b ^ 4 : ℕ) : ℝ) - ((d * (m - 1) - b ^ 4 : ℕ) : ℝ) = (d : ℝ) := by
          have hnat : (d * m - b ^ 4) = (d * (m - 1) - b ^ 4) + d := by
            have hmul : d * m = d * (m - 1) + d := by
              rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
            omega
          have hR : ((d * m - b ^ 4 : ℕ) : ℝ) = ((d * (m - 1) - b ^ 4 : ℕ) : ℝ) + (d : ℝ) := by
            exact_mod_cast hnat
          linarith
        set r1 := Real.sqrt ((d * m - b ^ 4 : ℕ) : ℝ)
        set r0 := Real.sqrt ((d * (m - 1) - b ^ 4 : ℕ) : ℝ)
        have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr hpos_m
        have hr0_le : r0 ≤ r1 := Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) < (d : ℝ) by positivity])
        have hsq_diff : (r1 - r0) * (r1 + r0) = (d : ℝ) := by
          have : (r1 - r0) * (r1 + r0) = r1 ^ 2 - r0 ^ 2 := by ring
          rw [this, Real.sq_sqrt hpos_m.le, Real.sq_sqrt (Nat.cast_nonneg _), hdiff_R]
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsum_le : r1 + r0 ≤ 2 * r1 := by linarith
        nlinarith [sub_nonneg.mpr hr0_le]
      have htele : (∑ m ∈ Finset.Icc (m₀ + 1) m₁,
          (Real.sqrt ((d * m - b ^ 4 : ℕ) : ℝ) - Real.sqrt ((d * (m - 1) - b ^ 4 : ℕ) : ℝ))) =
          Real.sqrt ((d * m₁ - b ^ 4 : ℕ) : ℝ) - Real.sqrt ((d * m₀ - b ^ 4 : ℕ) : ℝ) := by
        have hgen : ∀ k : ℕ, ∑ i ∈ Finset.range k,
            (Real.sqrt ((d * (m₀ + 1 + i) - b ^ 4 : ℕ) : ℝ) -
              Real.sqrt ((d * (m₀ + i) - b ^ 4 : ℕ) : ℝ)) =
            Real.sqrt ((d * (m₀ + k) - b ^ 4 : ℕ) : ℝ) - Real.sqrt ((d * m₀ - b ^ 4 : ℕ) : ℝ) := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih, show m₀ + 1 + k = m₀ + (k + 1) by omega]; ring
        have hbij : (∑ m ∈ Finset.Icc (m₀ + 1) m₁,
              (Real.sqrt ((d * m - b ^ 4 : ℕ) : ℝ) - Real.sqrt ((d * (m - 1) - b ^ 4 : ℕ) : ℝ))) =
            ∑ i ∈ Finset.range (m₁ - m₀),
              (Real.sqrt ((d * (m₀ + 1 + i) - b ^ 4 : ℕ) : ℝ) -
                Real.sqrt ((d * (m₀ + i) - b ^ 4 : ℕ) : ℝ)) := by
          symm
          refine Finset.sum_bij (fun i _ => m₀ + 1 + i) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro _ _ _ _ h; omega
          · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
            exact ⟨m - (m₀ + 1), Finset.mem_range.mpr (by omega), by omega⟩
          · intro i _; simp only [show m₀ + 1 + i - 1 = m₀ + i by omega]
        rw [hbij, hgen, Nat.add_sub_of_le hm0_le]
      have htop : Real.sqrt ((d * m₁ - b ^ 4 : ℕ) : ℝ) ≤ 2 * (boxK X : ℝ) := by
        have hle : d * m₁ - b ^ 4 ≤ (2 * boxK X) ^ 2 := by have := hm₁_mem.2.2; omega
        rw [Real.sqrt_le_left (by positivity)]
        have : ((d * m₁ - b ^ 4 : ℕ) : ℝ) ≤ ((2 * boxK X : ℕ) : ℝ) ^ 2 := by exact_mod_cast hle
        push_cast at this; linarith
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      calc ∑ m ∈ S, 1 / (4 * Real.sqrt ((d * m - b ^ 4 : ℕ) : ℝ))
          ≤ ∑ m ∈ Finset.Icc m₀ m₁, 1 / (4 * Real.sqrt ((d * m - b ^ 4 : ℕ) : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
        _ = 1 / (4 * Real.sqrt ((d * m₀ - b ^ 4 : ℕ) : ℝ)) +
            ∑ m ∈ Finset.Icc (m₀ + 1) m₁, 1 / (4 * Real.sqrt ((d * m - b ^ 4 : ℕ) : ℝ)) := by
            rw [hIcc_split, Finset.sum_insert hm0_not]
        _ ≤ 1 + ∑ m ∈ Finset.Icc (m₀ + 1) m₁,
            (Real.sqrt ((d * m - b ^ 4 : ℕ) : ℝ) - Real.sqrt ((d * (m - 1) - b ^ 4 : ℕ) : ℝ)) /
              (2 * (d : ℝ)) := (add_le_add hfirst (Finset.sum_le_sum hstep))
        _ = 1 + (Real.sqrt ((d * m₁ - b ^ 4 : ℕ) : ℝ) - Real.sqrt ((d * m₀ - b ^ 4 : ℕ) : ℝ)) /
              (2 * (d : ℝ)) := by rw [← Finset.sum_div, htele]
        _ ≤ 1 + (2 * (boxK X : ℝ)) / (2 * (d : ℝ)) := by
            have hsub : Real.sqrt ((d * m₁ - b ^ 4 : ℕ) : ℝ) - Real.sqrt ((d * m₀ - b ^ 4 : ℕ) : ℝ) ≤
                2 * (boxK X : ℝ) := by linarith [Real.sqrt_nonneg ((d * m₀ - b ^ 4 : ℕ) : ℝ)]
            exact add_le_add le_rfl (div_le_div_of_nonneg_right hsub (show (0 : ℝ) ≤ 2 * (d : ℝ) by linarith))
        _ = (boxK X : ℝ) / (d : ℝ) + 1 := by
            have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
            field_simp; ring
    · change (∑ m ∈ S, 1 / (4 * Real.sqrt ((d * m - b ^ 4 : ℕ) : ℝ))) ≤ (boxK X : ℝ) / (d : ℝ) + 1
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      have hdiv_nn : (0 : ℝ) ≤ (boxK X : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
  calc (∑ b ∈ boxRoughs X z₀, ∑ m ∈ Finset.Icc 1 (X / d),
        if (2 * boxK0 X) ^ 2 + b ^ 4 < d * m ∧ d * m ≤ (2 * boxK X) ^ 2 + b ^ 4 then
          1 / (4 * Real.sqrt ((d * m - b ^ 4 : ℕ) : ℝ)) else 0)
      ≤ ∑ _b ∈ boxRoughs X z₀, ((boxK X : ℝ) / (d : ℝ) + 1) := Finset.sum_le_sum hper_b
    _ = ((boxK X : ℝ) / (d : ℝ) + 1) * ((boxRoughs X z₀).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- For any odd prime `p` and integer `b` with `p ∤ b`, the congruence `(2 k)^2 ≡ -b^4 (mod p^2)`
has at most `2 * (K / p^2 + 1)` solutions `k ∈ [1, K]`. -/
lemma card_k_sq_cong_prime_sq_le {K p b : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (hpb : ¬ p ∣ b) :
    ((Finset.Icc 1 K).filter (fun k => p ^ 2 ∣ (2 * k) ^ 2 + b ^ 4)).card ≤ 2 * (K / p ^ 2 + 1) := by
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have hsol_mod : ((Finset.range (p ^ 2)).filter
      (fun r => p ^ 2 ∣ (2 * r) ^ 2 + b ^ 4)).card ≤ 2 := by
    by_cases hne : ((Finset.range (p ^ 2)).filter (fun r => p ^ 2 ∣ (2 * r) ^ 2 + b ^ 4)).Nonempty
    · rcases hne with ⟨r₀, hr₀⟩
      rcases Finset.mem_filter.mp hr₀ with ⟨hr₀_lt, hr₀_dvd⟩
      have hr₀_lt' : r₀ < p ^ 2 := Finset.mem_range.mp hr₀_lt
      have hp_not_r0 : ¬ p ∣ r₀ := by
        intro hpr
        have hp_dvd_sum : p ∣ (2 * r₀) ^ 2 + b ^ 4 := dvd_trans (dvd_pow_self p (by norm_num)) hr₀_dvd
        have hp_dvd_2r : p ∣ (2 * r₀) ^ 2 := dvd_pow (dvd_mul_of_dvd_right hpr 2) (by norm_num)
        have hp_dvd_b4 : p ∣ b ^ 4 := (Nat.dvd_add_right hp_dvd_2r).mp hp_dvd_sum
        exact hpb (hp.dvd_of_dvd_pow hp_dvd_b4)
      have hsub : (Finset.range (p ^ 2)).filter (fun r => p ^ 2 ∣ (2 * r) ^ 2 + b ^ 4) ⊆
          {r₀, (p ^ 2 - r₀) % p ^ 2} := by
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hr_lt, hr_dvd⟩
        have hr_lt' : r < p ^ 2 := Finset.mem_range.mp hr_lt
        have hdiff : ((p ^ 2 : ℕ) : ℤ) ∣ 4 * ((r : ℤ) - (r₀ : ℤ)) * ((r : ℤ) + (r₀ : ℤ)) := by
          have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 * r : ℤ) ^ 2 + (b : ℤ) ^ 4) := by exact_mod_cast hr_dvd
          have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 * r₀ : ℤ) ^ 2 + (b : ℤ) ^ 4) := by exact_mod_cast hr₀_dvd
          have h3 := dvd_sub h1 h2
          convert h3 using 1; ring
        have hcop4 : IsCoprime ((p ^ 2 : ℕ) : ℤ) 4 := by
          have hc : Nat.Coprime (p ^ 2) 4 :=
            ((Nat.coprime_two_right.mpr hp_odd).pow_left 2).pow_right 2
          exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hc.gcd_eq_one)
        have hprod_dvd : ((p ^ 2 : ℕ) : ℤ) ∣ ((r : ℤ) - (r₀ : ℤ)) * ((r : ℤ) + (r₀ : ℤ)) := by
          have hrew : 4 * ((r : ℤ) - (r₀ : ℤ)) * ((r : ℤ) + (r₀ : ℤ)) =
              4 * (((r : ℤ) - (r₀ : ℤ)) * ((r : ℤ) + (r₀ : ℤ))) := by ring
          rw [hrew] at hdiff
          exact hcop4.dvd_of_dvd_mul_left hdiff
        have hnot_both : ¬ ((p : ℤ) ∣ ((r : ℤ) - (r₀ : ℤ)) ∧ (p : ℤ) ∣ ((r : ℤ) + (r₀ : ℤ))) := by
          rintro ⟨hd1, hd2⟩
          have hd_sum : (p : ℤ) ∣ 2 * (r₀ : ℤ) := by
            have : 2 * (r₀ : ℤ) = ((r : ℤ) + (r₀ : ℤ)) - ((r : ℤ) - (r₀ : ℤ)) := by ring
            rw [this]; exact dvd_sub hd2 hd1
          have hd_nat : p ∣ 2 * r₀ := by exact_mod_cast hd_sum
          rcases hp.dvd_mul.mp hd_nat with h2 | hr0
          · rcases hp_odd with ⟨t, ht⟩; have := Nat.le_of_dvd (by norm_num) h2; have := hp.two_le; omega
          · exact hp_not_r0 hr0
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hp_dvd_prod : (p : ℤ) ∣ ((r : ℤ) - (r₀ : ℤ)) * ((r : ℤ) + (r₀ : ℤ)) :=
          dvd_trans (by exact_mod_cast dvd_pow_self p (by norm_num)) hprod_dvd
        rcases hp_int.dvd_or_dvd hp_dvd_prod with h1 | h2
        · have hnot2 : ¬ (p : ℤ) ∣ ((r : ℤ) + (r₀ : ℤ)) := fun h => hnot_both ⟨h1, h⟩
          have hcop2 : IsCoprime ((p ^ 2 : ℕ) : ℤ) ((r : ℤ) + (r₀ : ℤ)) := by
            simpa [Nat.cast_pow] using (hp_int.coprime_iff_not_dvd.mpr hnot2).pow_left
          have hd1 : ((p ^ 2 : ℕ) : ℤ) ∣ ((r : ℤ) - (r₀ : ℤ)) := hcop2.dvd_of_dvd_mul_right hprod_dvd
          have heq : r = r₀ := by
            rcases hd1 with ⟨q, hq⟩
            have hrZ : (r : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast hr_lt'
            have hr0Z : (r₀ : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast hr₀_lt'
            have hq0 : q = 0 := by nlinarith
            rw [hq0, mul_zero] at hq
            exact_mod_cast (sub_eq_zero.mp hq)
          simp [heq]
        · have hnot1 : ¬ (p : ℤ) ∣ ((r : ℤ) - (r₀ : ℤ)) := fun h => hnot_both ⟨h, h2⟩
          have hcop1 : IsCoprime ((p ^ 2 : ℕ) : ℤ) ((r : ℤ) - (r₀ : ℤ)) := by
            simpa [Nat.cast_pow] using (hp_int.coprime_iff_not_dvd.mpr hnot1).pow_left
          have hd2 : ((p ^ 2 : ℕ) : ℤ) ∣ ((r : ℤ) + (r₀ : ℤ)) := hcop1.dvd_of_dvd_mul_left hprod_dvd
          have hd2N : p ^ 2 ∣ r + r₀ := by exact_mod_cast hd2
          have hr_eq : r = (p ^ 2 - r₀) % p ^ 2 := by
            rcases hd2N with ⟨q, hq⟩
            have hq1 : q = 0 ∨ q = 1 := by
              have hlt : r + r₀ < 2 * p ^ 2 := by omega
              rcases Nat.lt_or_ge q 2 with hq2 | hq2
              · omega
              · exfalso; nlinarith
            rcases hq1 with rfl | rfl
            · have hr0_0 : r₀ = 0 := by omega
              have hr_0 : r = 0 := by omega
              rw [hr_0, hr0_0, Nat.sub_zero, Nat.mod_self]
            · have : r = p ^ 2 - r₀ := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
          simp [hr_eq]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  set S := (Finset.Icc 1 K).filter (fun k => p ^ 2 ∣ (2 * k) ^ 2 + b ^ 4)
  set R := (Finset.range (p ^ 2)).filter (fun r => p ^ 2 ∣ (2 * r) ^ 2 + b ^ 4)
  have hsub : S ⊆ (R ×ˢ Finset.range (K / p ^ 2 + 1)).image (fun rq => rq.1 + rq.2 * p ^ 2) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkI, hkdvd⟩
    rcases Finset.mem_Icc.mp hkI with ⟨_, hkK⟩
    refine Finset.mem_image.mpr ⟨(k % p ^ 2, k / p ^ 2), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k hp2_pos), ?_⟩
      have hkm : k % p ^ 2 ≡ k [MOD p ^ 2] := Nat.mod_modEq k (p ^ 2)
      have hsq : (2 * (k % p ^ 2)) ^ 2 + b ^ 4 ≡ (2 * k) ^ 2 + b ^ 4 [MOD p ^ 2] :=
        ((hkm.mul_left 2).pow 2).add_right (b ^ 4)
      exact Nat.dvd_of_mod_eq_zero (by rw [hsq, Nat.mod_eq_zero_of_dvd hkdvd])
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hkK))
    · dsimp only; have := Nat.mod_add_div k (p ^ 2); linarith
  calc S.card ≤ ((R ×ˢ Finset.range (K / p ^ 2 + 1)).image _).card := Finset.card_le_card hsub
    _ ≤ (R ×ˢ Finset.range (K / p ^ 2 + 1)).card := Finset.card_image_le
    _ = R.card * (K / p ^ 2 + 1) := by rw [Finset.card_product, Finset.card_range]
    _ ≤ 2 * (K / p ^ 2 + 1) := Nat.mul_le_mul_right _ hsol_mod

/-- Sum of `1 / p^2` over integers `p ∈ [a, b]` (`2 ≤ a`) is at most `1 / (a - 1)`. -/
private lemma sum_inv_sq_Icc_le_local {a b : ℕ} (ha : 2 ≤ a) :
    (∑ p ∈ Finset.Icc a b, (1 : ℝ) / ((p : ℝ) ^ 2)) ≤ 1 / ((a : ℝ) - 1) := by
  by_cases hab : a ≤ b
  · have hterm : ∀ p ∈ Finset.Icc a b,
        (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
      intro p hp
      have hp2 : 2 ≤ p := le_trans ha (Finset.mem_Icc.mp hp).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        linarith
      have hrew : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / (((p : ℝ) - 1) * (p : ℝ)) := by
        field_simp; ring
      rw [hrew]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have htele : (∑ p ∈ Finset.Icc a b, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) =
        1 / ((a : ℝ) - 1) - 1 / (b : ℝ) := by
      have hgen : ∀ k : ℕ, ∑ i ∈ Finset.range k,
          (1 / (((a + i : ℕ) : ℝ) - 1) - 1 / ((a + i : ℕ) : ℝ)) =
          1 / ((a : ℝ) - 1) - 1 / ((a + k - 1 : ℕ) : ℝ) := by
        intro k; induction k with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, add_zero]
          have hsub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hsub, sub_self]
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          have hcast1 : (((a + k : ℕ) : ℝ) - 1) = ((a + k - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hcast2 : ((a + (k + 1) - 1 : ℕ) : ℝ) = ((a + k : ℕ) : ℝ) := by
            have : a + (k + 1) - 1 = a + k := by omega
            exact_mod_cast this
          rw [hcast1, hcast2]; ring
      have hbij : (∑ p ∈ Finset.Icc a b, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) =
          ∑ i ∈ Finset.range (b - a + 1),
            (1 / (((a + i : ℕ) : ℝ) - 1) - 1 / ((a + i : ℕ) : ℝ)) := by
        symm
        refine Finset.sum_bij (fun i _ => a + i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro _ _ _ _ h; omega
        · intro p hp; rcases Finset.mem_Icc.mp hp with ⟨h1, h2⟩
          exact ⟨p - a, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [hbij, hgen, show a + (b - a + 1) - 1 = b by omega]
    calc (∑ p ∈ Finset.Icc a b, (1 : ℝ) / ((p : ℝ) ^ 2))
        ≤ ∑ p ∈ Finset.Icc a b, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := Finset.sum_le_sum hterm
      _ = 1 / ((a : ℝ) - 1) - 1 / (b : ℝ) := htele
      _ ≤ 1 / ((a : ℝ) - 1) := by linarith [show (0 : ℝ) ≤ 1 / (b : ℝ) by positivity]
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    exact div_nonneg zero_le_one (by linarith)

set_option maxHeartbeats 400000 in
/-- Sum of `boxRoughCount X z₀ n` over all multiples of `p^2` (`p ∈ [z₁, P_max]` prime):
bounded cleanly by `(2 * K * |boxRoughs| + K * P_2) / (z₁ - 1) + 2 * P_max * |boxRoughs|`. -/
lemma sum_sq_prime_dvd_boxRoughCount_le {X z₀ z₁ P_max : ℕ}
    (hX : 100000 ≤ X) (hz₁ : 3 ≤ z₁) :
    (∑ p ∈ (Finset.Icc z₁ P_max).filter Nat.Prime,
      ∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n), (boxRoughCount X z₀ n : ℝ)) ≤
      (2 * (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ) + (boxK X : ℝ) * (boxP2 X : ℝ)) /
        ((z₁ : ℝ) - 1) +
      2 * (P_max : ℝ) * ((boxRoughs X z₀).card : ℝ) := by
  have hP1_ge1 : 1 ≤ boxP1 X := by
    unfold boxP1
    have h4 : (4 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have h256 : (256 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 256 ≤ X)
      calc (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) h256 (by norm_num)
    have : 4 ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) := Nat.le_floor h4
    omega
  have hsingle : ∀ p ∈ (Finset.Icc z₁ P_max).filter Nat.Prime,
      (∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n), (boxRoughCount X z₀ n : ℝ)) ≤
        (2 * (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ) + (boxK X : ℝ) * (boxP2 X : ℝ)) /
          ((p : ℝ) ^ 2) +
        2 * ((boxRoughs X z₀).card : ℝ) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
    have hp3 : 3 ≤ p := by have := (Finset.mem_Icc.mp hpI).1; omega
    have hp_odd : Odd p := hpr.odd_of_ne_two (by omega)
    have hcount_eq : (∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n), boxRoughCount X z₀ n) =
        ((Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀).filter
          (fun kb => p ^ 2 ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4)).card := by
      unfold boxRoughCount
      rw [← Finset.card_biUnion]
      · congr 1; ext kb
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        constructor
        · rintro ⟨n, ⟨_, hpn⟩, hkb, heq⟩; exact ⟨hkb, heq ▸ hpn⟩
        · rintro ⟨⟨⟨hk1, hkK⟩, hb⟩, hpd⟩
          have hb_pos : 1 ≤ kb.2 := le_trans hP1_ge1 (Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hb).1).1
          have hleX := box_sum_le_X hkK (Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hb).1).2
          have hge2 : 2 ≤ (2 * kb.1) ^ 2 + kb.2 ^ 4 := by
            have : 4 ≤ (2 * kb.1) ^ 2 := by nlinarith
            omega
          exact ⟨(2 * kb.1) ^ 2 + kb.2 ^ 4, ⟨⟨hge2, hleX⟩, hpd⟩, ⟨⟨⟨hk1, hkK⟩, hb⟩, rfl⟩⟩
      · intro n₁ _ n₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro kb h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsplit : ((Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀).filter
          (fun kb => p ^ 2 ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4)).card =
        (∑ b ∈ (boxRoughs X z₀).filter (fun b => p ∣ b),
          ((Finset.Icc 1 (boxK X)).filter (fun k => p ^ 2 ∣ (2 * k) ^ 2 + b ^ 4)).card) +
        (∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ p ∣ b),
          ((Finset.Icc 1 (boxK X)).filter (fun k => p ^ 2 ∣ (2 * k) ^ 2 + b ^ 4)).card) := by
      rw [Finset.card_filter, Finset.sum_product_right]
      have h1 : (∑ b ∈ boxRoughs X z₀, ∑ k ∈ Finset.Icc 1 (boxK X),
            if p ^ 2 ∣ (2 * k) ^ 2 + b ^ 4 then 1 else 0) =
          ∑ b ∈ boxRoughs X z₀,
            ((Finset.Icc 1 (boxK X)).filter (fun k => p ^ 2 ∣ (2 * k) ^ 2 + b ^ 4)).card :=
        Finset.sum_congr rfl fun b _ => by rw [Finset.card_filter]
      rw [h1, ← Finset.sum_filter_add_sum_filter_not (boxRoughs X z₀) (fun b => p ∣ b)]
    have hdvd_b_card : ((boxRoughs X z₀).filter (fun b => p ∣ b)).card ≤ boxP2 X / p := by
      have hsub : (boxRoughs X z₀).filter (fun b => p ∣ b) ⊆
          (Finset.Icc 1 (boxP2 X / p)).image (fun t => p * t) := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbR, hpb⟩
        have hbI := Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hbR).1
        rcases hpb with ⟨t, rfl⟩
        have ht1 : 1 ≤ t := by
          by_contra h0; push Not at h0
          have ht0 : t = 0 := by omega
          rw [ht0, mul_zero] at hbI
          omega
        refine Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, ?_⟩, rfl⟩
        exact (Nat.le_div_iff_mul_le hpr.pos).mpr (by linarith [hbI.2])
      exact (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by rw [Nat.card_Icc]; exact le_of_eq (Nat.add_sub_cancel _ 1)))
    have hpart1 : (∑ b ∈ (boxRoughs X z₀).filter (fun b => p ∣ b),
          ((Finset.Icc 1 (boxK X)).filter (fun k => p ^ 2 ∣ (2 * k) ^ 2 + b ^ 4)).card) ≤
        (boxP2 X / p) * (boxK X / p) := by
      have hterm : ∀ b ∈ (boxRoughs X z₀).filter (fun b => p ∣ b),
          ((Finset.Icc 1 (boxK X)).filter (fun k => p ^ 2 ∣ (2 * k) ^ 2 + b ^ 4)).card ≤ boxK X / p := by
        intro b hb
        have hpb := (Finset.mem_filter.mp hb).2
        have hsub : (Finset.Icc 1 (boxK X)).filter (fun k => p ^ 2 ∣ (2 * k) ^ 2 + b ^ 4) ⊆
            (Finset.Icc 1 (boxK X / p)).image (fun t => p * t) := by
          intro k hk
          rcases Finset.mem_filter.mp hk with ⟨hkI, hkdvd⟩
          rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkK⟩
          have hp_sum : p ∣ (2 * k) ^ 2 + b ^ 4 := dvd_trans (dvd_pow_self p (by norm_num)) hkdvd
          have hp_b4 : p ∣ b ^ 4 := dvd_pow hpb (by norm_num)
          have hp_2k2 : p ∣ (2 * k) ^ 2 := (Nat.dvd_add_left hp_b4).mp hp_sum
          have hp_2k : p ∣ 2 * k := hpr.dvd_of_dvd_pow hp_2k2
          have hp_k : p ∣ k := (hpr.dvd_mul.mp hp_2k).resolve_left (fun h2 => by
            have := Nat.le_of_dvd (by norm_num) h2; omega)
          rcases hp_k with ⟨t, rfl⟩
          have ht1 : 1 ≤ t := by
            by_contra h0; push Not at h0
            have ht0 : t = 0 := by omega
            rw [ht0, mul_zero] at hk1; omega
          refine Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, ?_⟩, rfl⟩
          exact (Nat.le_div_iff_mul_le hpr.pos).mpr (by linarith)
        exact (Finset.card_le_card hsub).trans
          (Finset.card_image_le.trans (by rw [Nat.card_Icc]; exact le_of_eq (Nat.add_sub_cancel _ 1)))
      calc _ ≤ ∑ _b ∈ (boxRoughs X z₀).filter (fun b => p ∣ b), (boxK X / p) := Finset.sum_le_sum hterm
        _ = ((boxRoughs X z₀).filter (fun b => p ∣ b)).card * (boxK X / p) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (boxP2 X / p) * (boxK X / p) := Nat.mul_le_mul_right _ hdvd_b_card
    have hpart2 : (∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ p ∣ b),
          ((Finset.Icc 1 (boxK X)).filter (fun k => p ^ 2 ∣ (2 * k) ^ 2 + b ^ 4)).card) ≤
        (boxRoughs X z₀).card * (2 * (boxK X / p ^ 2 + 1)) := by
      calc _ ≤ ∑ _b ∈ (boxRoughs X z₀).filter (fun b => ¬ p ∣ b), (2 * (boxK X / p ^ 2 + 1)) :=
            Finset.sum_le_sum fun b hb => card_k_sq_cong_prime_sq_le hpr hp_odd (Finset.mem_filter.mp hb).2
        _ = ((boxRoughs X z₀).filter (fun b => ¬ p ∣ b)).card * (2 * (boxK X / p ^ 2 + 1)) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (boxRoughs X z₀).card * (2 * (boxK X / p ^ 2 + 1)) :=
            Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
    have htotN : (∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n), boxRoughCount X z₀ n) ≤
        (boxP2 X / p) * (boxK X / p) + (boxRoughs X z₀).card * (2 * (boxK X / p ^ 2 + 1)) := by
      rw [hcount_eq, hsplit]; exact Nat.add_le_add hpart1 hpart2
    have htotR : (∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n), (boxRoughCount X z₀ n : ℝ)) ≤
        ((boxP2 X / p : ℕ) : ℝ) * ((boxK X / p : ℕ) : ℝ) +
        ((boxRoughs X z₀).card : ℝ) * (2 * (((boxK X / p ^ 2 : ℕ) : ℝ) + 1)) := by
      have : ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) ≤
          (((boxP2 X / p) * (boxK X / p) + (boxRoughs X z₀).card * (2 * (boxK X / p ^ 2 + 1)) : ℕ) : ℝ) := by
        exact_mod_cast htotN
      simpa [Nat.cast_sum, Nat.cast_add, Nat.cast_mul] using this
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hdiv1 : ((boxP2 X / p : ℕ) : ℝ) ≤ (boxP2 X : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self (boxP2 X) p
    have hdiv2 : ((boxK X / p : ℕ) : ℝ) ≤ (boxK X : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self (boxK X) p
    have hdiv3 : ((boxK X / p ^ 2 : ℕ) : ℝ) ≤ (boxK X : ℝ) / ((p : ℝ) ^ 2) := by
      rw [le_div_iff₀ (pow_pos hp_pos 2)]
      have hnat := Nat.div_mul_le_self (boxK X) (p ^ 2)
      have hR : ((boxK X / p ^ 2 : ℕ) : ℝ) * ((p ^ 2 : ℕ) : ℝ) ≤ (boxK X : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_pow] using hR
    have hmul12 : ((boxP2 X / p : ℕ) : ℝ) * ((boxK X / p : ℕ) : ℝ) ≤
        ((boxK X : ℝ) * (boxP2 X : ℝ)) / ((p : ℝ) ^ 2) := by
      calc _ ≤ ((boxP2 X : ℝ) / (p : ℝ)) * ((boxK X : ℝ) / (p : ℝ)) :=
            mul_le_mul hdiv1 hdiv2 (Nat.cast_nonneg _) (by positivity)
        _ = ((boxK X : ℝ) * (boxP2 X : ℝ)) / ((p : ℝ) ^ 2) := by ring
    have hmul3 : ((boxRoughs X z₀).card : ℝ) * (2 * (((boxK X / p ^ 2 : ℕ) : ℝ) + 1)) ≤
        (2 * (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) / ((p : ℝ) ^ 2) +
        2 * ((boxRoughs X z₀).card : ℝ) := by
      have h3a := mul_le_mul_of_nonneg_left (show 2 * (((boxK X / p ^ 2 : ℕ) : ℝ) + 1) ≤
          2 * ((boxK X : ℝ) / ((p : ℝ) ^ 2) + 1) by linarith) (Nat.cast_nonneg ((boxRoughs X z₀).card))
      have h3b : ((boxRoughs X z₀).card : ℝ) * (2 * ((boxK X : ℝ) / ((p : ℝ) ^ 2) + 1)) =
          (2 * (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) / ((p : ℝ) ^ 2) +
          2 * ((boxRoughs X z₀).card : ℝ) := by ring
      linarith only [h3a, h3b]
    have hcomb : ((boxK X : ℝ) * (boxP2 X : ℝ)) / ((p : ℝ) ^ 2) +
        ((2 * (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) / ((p : ℝ) ^ 2) +
          2 * ((boxRoughs X z₀).card : ℝ)) =
        (2 * (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ) + (boxK X : ℝ) * (boxP2 X : ℝ)) /
          ((p : ℝ) ^ 2) + 2 * ((boxRoughs X z₀).card : ℝ) := by ring
    linarith only [htotR, hmul12, hmul3, hcomb]
  have hsum_inv : (∑ p ∈ (Finset.Icc z₁ P_max).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2)) ≤
      1 / ((z₁ : ℝ) - 1) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (sum_inv_sq_Icc_le_local (by omega))
  have hcard_p : (((Finset.Icc z₁ P_max).filter Nat.Prime).card : ℝ) ≤ (P_max : ℝ) := by
    have h1 : ((Finset.Icc z₁ P_max).filter Nat.Prime).card ≤ (Finset.Icc z₁ P_max).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Icc] at h1
    exact_mod_cast (by omega : ((Finset.Icc z₁ P_max).filter Nat.Prime).card ≤ P_max)
  have hstep_sum : (∑ p ∈ (Finset.Icc z₁ P_max).filter Nat.Prime,
        ∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n), (boxRoughCount X z₀ n : ℝ)) ≤
      ∑ p ∈ (Finset.Icc z₁ P_max).filter Nat.Prime,
        ((2 * (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ) + (boxK X : ℝ) * (boxP2 X : ℝ)) *
          ((1 : ℝ) / ((p : ℝ) ^ 2)) + 2 * ((boxRoughs X z₀).card : ℝ)) :=
    Finset.sum_le_sum fun p hp => by have := hsingle p hp; rwa [mul_one_div]
  refine hstep_sum.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hsum_inv
    (show (0 : ℝ) ≤ 2 * (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ) + (boxK X : ℝ) * (boxP2 X : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hcard_p
    (show (0 : ℝ) ≤ 2 * ((boxRoughs X z₀).card : ℝ) by positivity)
  have hrew : (2 * (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ) + (boxK X : ℝ) * (boxP2 X : ℝ)) *
        (1 / ((z₁ : ℝ) - 1)) + (P_max : ℝ) * (2 * ((boxRoughs X z₀).card : ℝ)) =
      (2 * (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ) + (boxK X : ℝ) * (boxP2 X : ℝ)) /
        ((z₁ : ℝ) - 1) + 2 * (P_max : ℝ) * ((boxRoughs X z₀).card : ℝ) := by ring
  linarith only [h1, h2, hrew]

/-- Pointwise bound on `rhoCM n` when `n` is `z₁`-rough (`n ≤ X`, `X < z₁ ^ R`):
every prime factor of `n` is `≥ z₁`, so `n` has at most `R` prime factors (with multiplicity),
hence `rhoCM n ≤ 2 ^ R`. -/
lemma rhoCM_le_two_pow_of_rough {X z₁ R n : ℕ} (hn1 : 1 ≤ n) (hnX : n ≤ X)
    (hz₁ : 2 ≤ z₁) (hpow : X < z₁ ^ R)
    (hrough : ∀ q : ℕ, Nat.Prime q → q < z₁ → ¬ q ∣ n) :
    rhoCM n ≤ 2 ^ R := by
  have hlen : n.primeFactorsList.length ≤ R := by
    by_contra hgt; push Not at hgt
    have hprod_eq : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList (by omega)
    have hge : z₁ ^ n.primeFactorsList.length ≤ n.primeFactorsList.prod := by
      have hall : ∀ q ∈ n.primeFactorsList, z₁ ≤ q := fun q hq => by
        have hpr : Nat.Prime q := Nat.prime_of_mem_primeFactorsList hq
        have hdvd : q ∣ n := Nat.dvd_of_mem_primeFactorsList hq
        by_contra hlt; push Not at hlt
        exact hrough q hpr hlt hdvd
      have hgen : ∀ l : List ℕ, (∀ q ∈ l, z₁ ≤ q) → z₁ ^ l.length ≤ l.prod := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro h; simp only [List.length_cons, List.prod_cons, pow_succ']
          exact Nat.mul_le_mul (h a List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem a hq))
      exact hgen _ hall
    have hpow_le : z₁ ^ R ≤ z₁ ^ n.primeFactorsList.length := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  unfold rhoCM
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.pow_le_pow_right (by norm_num) hlen
  · exact Nat.zero_le _

set_option maxHeartbeats 400000 in
/-- Sum of `boxModel X z₀ n` over `z₁`-rough multiples of `p^2` (`p ∈ [z₁, P_max]` prime):
bounded by `2^(R+1) * (boxK X / (z₁ - 1) + P_max) * |boxRoughs X z₀|` whenever `X < z₁ ^ R`. -/
lemma sum_sq_prime_dvd_boxModel_rough_le {X z₀ z₁ P_max R : ℕ}
    (hz₁ : 3 ≤ z₁) (hpow : X < z₁ ^ R) :
    (∑ p ∈ (Finset.Icc z₁ P_max).filter Nat.Prime,
      ∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n ∧ ∀ q, Nat.Prime q → q < z₁ → ¬ q ∣ n),
        boxModel X z₀ n) ≤
      6 * (2 : ℝ) ^ R * ((boxK X : ℝ) / ((z₁ : ℝ) - 1) + (P_max : ℝ)) *
        ((boxRoughs X z₀).card : ℝ) := by
  have hC2_ge : (1 : ℝ) / 6 ≤ C2Const := C2Const_bounds.1
  have hC2_pos : 0 < C2Const := by linarith
  have hsingle : ∀ p ∈ (Finset.Icc z₁ P_max).filter Nat.Prime,
      (∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n ∧ ∀ q, Nat.Prime q → q < z₁ → ¬ q ∣ n),
        boxModel X z₀ n) ≤
      6 * (2 : ℝ) ^ R * ((boxK X : ℝ) / ((p : ℝ) ^ 2) + 1) * ((boxRoughs X z₀).card : ℝ) := by
    intro p hp
    have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp2_pos : 1 ≤ p ^ 2 := by have := hpr.two_le; nlinarith
    have hpoint : ∀ n ∈ (Finset.Icc 2 X).filter
        (fun n => p ^ 2 ∣ n ∧ ∀ q, Nat.Prime q → q < z₁ → ¬ q ∣ n),
        boxModel X z₀ n ≤ 6 * (2 : ℝ) ^ R * boxProfileWeight X z₀ n := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, _, hrough⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn2, hnX⟩
      unfold boxModel
      have hrho : (rhoCM n : ℝ) ≤ (2 : ℝ) ^ R := by
        exact_mod_cast rhoCM_le_two_pow_of_rough (by omega) hnX (by omega) hpow hrough
      have hdiv : (rhoCM n : ℝ) / C2Const ≤ 6 * (2 : ℝ) ^ R := by
        rw [div_le_iff₀ hC2_pos]
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ R by positivity]
      exact mul_le_mul_of_nonneg_right hdiv (boxProfileWeight_nonneg X z₀ n)
    have hsub_sum : (∑ n ∈ (Finset.Icc 2 X).filter
          (fun n => p ^ 2 ∣ n ∧ ∀ q, Nat.Prime q → q < z₁ → ¬ q ∣ n),
          boxProfileWeight X z₀ n) ≤
        ∑ m ∈ Finset.Icc 1 (X / p ^ 2), boxProfileWeight X z₀ (p ^ 2 * m) := by
      have hbij : (∑ m ∈ Finset.Icc 1 (X / p ^ 2), boxProfileWeight X z₀ (p ^ 2 * m)) =
          ∑ n ∈ (Finset.Icc 1 (X / p ^ 2)).image (fun m => p ^ 2 * m), boxProfileWeight X z₀ n := by
        symm
        exact Finset.sum_image fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by omega) h
      rw [hbij]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => boxProfileWeight_nonneg X z₀ _)
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, ⟨m, rfl⟩, _⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn2, hnX⟩
      have hm1 : 1 ≤ m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hn2; omega
      refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, ?_⟩, rfl⟩
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    calc _ ≤ ∑ n ∈ (Finset.Icc 2 X).filter
              (fun n => p ^ 2 ∣ n ∧ ∀ q, Nat.Prime q → q < z₁ → ¬ q ∣ n),
              6 * (2 : ℝ) ^ R * boxProfileWeight X z₀ n := Finset.sum_le_sum hpoint
      _ = 6 * (2 : ℝ) ^ R * ∑ n ∈ (Finset.Icc 2 X).filter
              (fun n => p ^ 2 ∣ n ∧ ∀ q, Nat.Prime q → q < z₁ → ¬ q ∣ n),
              boxProfileWeight X z₀ n := (Finset.mul_sum _ _ _).symm
      _ ≤ 6 * (2 : ℝ) ^ R * ∑ m ∈ Finset.Icc 1 (X / p ^ 2),
              boxProfileWeight X z₀ (p ^ 2 * m) := mul_le_mul_of_nonneg_left hsub_sum (by positivity)
      _ ≤ 6 * (2 : ℝ) ^ R * (((boxK X : ℝ) / ((p ^ 2 : ℕ) : ℝ) + 1) *
              ((boxRoughs X z₀).card : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_boxProfileWeight_mul_le hp2_pos) (by positivity)
      _ = 6 * (2 : ℝ) ^ R * ((boxK X : ℝ) / ((p : ℝ) ^ 2) + 1) * ((boxRoughs X z₀).card : ℝ) := by
            push_cast; ring
  have hsum_inv : (∑ p ∈ (Finset.Icc z₁ P_max).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2)) ≤
      1 / ((z₁ : ℝ) - 1) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (sum_inv_sq_Icc_le_local (by omega))
  have hcard_p : (((Finset.Icc z₁ P_max).filter Nat.Prime).card : ℝ) ≤ (P_max : ℝ) := by
    have h1 : ((Finset.Icc z₁ P_max).filter Nat.Prime).card ≤ (Finset.Icc z₁ P_max).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Icc] at h1
    exact_mod_cast (by omega : ((Finset.Icc z₁ P_max).filter Nat.Prime).card ≤ P_max)
  have h1 : (∑ p ∈ (Finset.Icc z₁ P_max).filter Nat.Prime,
        ∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n ∧ ∀ q, Nat.Prime q → q < z₁ → ¬ q ∣ n),
          boxModel X z₀ n) ≤
      6 * (2 : ℝ) ^ R * ((boxRoughs X z₀).card : ℝ) *
        ∑ p ∈ (Finset.Icc z₁ P_max).filter Nat.Prime, ((boxK X : ℝ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hs := hsingle p hp
    have heq : 6 * (2 : ℝ) ^ R * ((boxK X : ℝ) / ((p : ℝ) ^ 2) + 1) * ((boxRoughs X z₀).card : ℝ) =
        6 * (2 : ℝ) ^ R * ((boxRoughs X z₀).card : ℝ) * ((boxK X : ℝ) * (1 / (p : ℝ) ^ 2) + 1) := by ring
    linarith only [hs, heq]
  refine h1.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : (boxK X : ℝ) * (∑ p ∈ (Finset.Icc z₁ P_max).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2)) +
      (((Finset.Icc z₁ P_max).filter Nat.Prime).card : ℝ) ≤
      (boxK X : ℝ) / ((z₁ : ℝ) - 1) + (P_max : ℝ) := by
    have h2a := mul_le_mul_of_nonneg_left hsum_inv (Nat.cast_nonneg (boxK X))
    rw [mul_one_div] at h2a
    linarith only [h2a, hcard_p]
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 6 * (2 : ℝ) ^ R * ((boxRoughs X z₀).card : ℝ) by positivity)
  linarith only [h3]

end SupportAndSquareBounds

section ShiftedRosserSieve

/-- Type I remainder sum for a shifted odd squarefree modulus `d` over `z₁`-smooth odd squarefree
moduli `e <= D_d` (so every `d * e` is odd squarefree when all prime factors of `d` are `>= z₁`). -/
noncomputable def shiftedSqfTypeIErr (X d z₁ D_d : ℕ) (f : ℕ → ℝ) (M_X : ℝ) : ℝ :=
  ∑ e ∈ (oddSqfModuli D_d).filter (fun e => ∀ q : ℕ, Nat.Prime q → q ∣ e → q < z₁),
    |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d * e ∣ n), f n) -
      ((rho (d * e) : ℝ) / ((d * e : ℕ) : ℝ)) * M_X|

lemma rho_mul_of_coprime_odd_sqf {a b : ℕ} (ha_odd : Odd a) (ha_sqf : Squarefree a)
    (hb_odd : Odd b) (hb_sqf : Squarefree b) (hcop : Nat.Coprime a b) :
    rho (a * b) = rho a * rho b := by
  have hab_odd : Odd (a * b) := ha_odd.mul hb_odd
  have hab_sqf : Squarefree (a * b) := (Nat.squarefree_mul hcop).mpr ⟨ha_sqf, hb_sqf⟩
  rw [← rhoCM_eq_rho_of_odd_sqf hab_odd hab_sqf,
    ← rhoCM_eq_rho_of_odd_sqf ha_odd ha_sqf,
    ← rhoCM_eq_rho_of_odd_sqf hb_odd hb_sqf, rhoCM_mul]

lemma sum_shifted_sqf_dvd_eq {X d e : ℕ} (hd : 1 ≤ d) (_he : 1 ≤ e)
    (f : ℕ → ℝ) (hfd : d = 1 ∨ f d = 0) :
    (∑ m ∈ (Finset.Icc 2 (X / d)).filter (fun m => e ∣ m), f (d * m)) =
      ∑ n ∈ (Finset.Icc 2 X).filter (fun n => d * e ∣ n), f n := by
  by_cases hd1 : d = 1
  · subst hd1; simp only [Nat.div_one, one_mul]
  · have hfd0 : f d = 0 := hfd.resolve_left hd1
    have hsplit : (∑ m ∈ (Finset.Icc 1 (X / d)).filter (fun m => e ∣ m), f (d * m)) =
        (if e = 1 ∧ 1 ≤ X / d then f d else 0) +
        ∑ m ∈ (Finset.Icc 2 (X / d)).filter (fun m => e ∣ m), f (d * m) := by
      by_cases h1 : e = 1 ∧ 1 ≤ X / d
      · rw [ite_eq_left h1]
        have hset : (Finset.Icc 1 (X / d)).filter (fun m => e ∣ m) =
            insert 1 ((Finset.Icc 2 (X / d)).filter (fun m => e ∣ m)) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
          constructor
          · rintro ⟨⟨hm1, hmX⟩, hem⟩
            by_cases hm_eq : m = 1
            · exact Or.inl hm_eq
            · exact Or.inr ⟨⟨by omega, hmX⟩, hem⟩
          · rintro (rfl | ⟨⟨hm2, hmX⟩, hem⟩)
            · exact ⟨⟨le_rfl, h1.2⟩, by rw [h1.1]⟩
            · exact ⟨⟨by omega, hmX⟩, hem⟩
        rw [hset, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega), mul_one]
      · rw [ite_eq_right h1, zero_add]
        congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hm1, hmX⟩, hem⟩
          have hne1 : m ≠ 1 := by
            intro hm; subst hm
            exact h1 ⟨Nat.dvd_one.mp hem, hmX⟩
          exact ⟨⟨by omega, hmX⟩, hem⟩
        · rintro ⟨⟨hm2, hmX⟩, hem⟩; exact ⟨⟨by omega, hmX⟩, hem⟩
    have hif0 : (if e = 1 ∧ 1 ≤ X / d then f d else 0) = 0 := by rw [hfd0, ite_self]
    rw [hif0, zero_add] at hsplit
    rw [← hsplit]
    have hd2 : 2 ≤ d := by omega
    refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hem⟩
      rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmX⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, mul_dvd_mul_left d hem⟩
      exact (Nat.le_div_iff_mul_le (by omega)).mp hmX |> fun h => by linarith
    · intro _ _ _ _ h; exact Nat.eq_of_mul_eq_mul_left (by omega) h
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hde⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn2, hnX⟩
      rcases hde with ⟨k, hk⟩
      refine ⟨e * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right e k⟩, ?_⟩
      · have hpos : 0 < e * k := by
          by_contra h0; push Not at h0
          have : e * k = 0 := by omega
          have : n = 0 := by rw [hk, mul_assoc, this, mul_zero]
          omega
        omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, ← mul_assoc, ← hk]; exact hnX)
      · rw [← mul_assoc, ← hk]
    · intro _ _; rfl

/-- General shifted two-stage Rosser-Iwaniec upper and lower bounds for `m ↦ f (d * m)`
sifted by `z₁`, for any odd squarefree `d ≥ 1` whose prime factors are all `≥ z₁`. -/
theorem two_stage_rosser_shifted_sqf_bounds {X d y₀ z₁ D_d : ℕ}
    (hd1 : 1 ≤ d) (hd_odd : Odd d) (hd_sqf : Squarefree d)
    (hd_rough : ∀ q : ℕ, Nat.Prime q → q ∣ d → z₁ ≤ q)
    (hy₀ : 3 ≤ y₀) (hz₁ : y₀ ≤ z₁) (hDP₀ : (oddPrimesList y₀).prod ≤ D_d)
    (f : ℕ → ℝ) (hf_nn : ∀ n, 0 ≤ f n) (hf_even : ∀ n, 2 ∣ n → f n = 0)
    (hfd : d = 1 ∨ f d = 0) (M_X : ℝ) :
    M_X * ((rho d : ℝ) / (d : ℝ)) * sieveProd y₀ *
        rosserSum false (D_d / (oddPrimesList y₀).prod) (oddPrimesListBetween y₀ z₁) -
      shiftedSqfTypeIErr X d z₁ D_d f M_X ≤
      (∑ m ∈ siftSet (X / d) z₁, f (d * m)) ∧
    (∑ m ∈ siftSet (X / d) z₁, f (d * m)) ≤
      M_X * ((rho d : ℝ) / (d : ℝ)) * sieveProd y₀ *
        rosserSum true (D_d / (oddPrimesList y₀).prod) (oddPrimesListBetween y₀ z₁) +
      shiftedSqfTypeIErr X d z₁ D_d f M_X := by
  classical
  set ps_lo := oddPrimesList y₀
  set ps_hi := oddPrimesListBetween y₀ z₁
  set P₀ := ps_lo.prod
  set D' := D_d / P₀
  set M_d : ℝ := ((rho d : ℝ) / (d : ℝ)) * M_X
  have hP₀_pos : 0 < P₀ := by
    have hpos : ∀ l : List ℕ, (∀ q ∈ l, 0 < q) → 0 < l.prod := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro h; rw [List.prod_cons]
        exact Nat.mul_pos (h a List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem a hq))
    exact hpos ps_lo fun q hq => (oddPrimesList_props hq).1.pos
  have hD'_pos : 1 ≤ D' := Nat.div_pos hDP₀ hP₀_pos
  have hnd_lo : ps_lo.Nodup := oddPrimesList_nodup y₀
  have hpr_lo : ∀ q ∈ ps_lo, Nat.Prime q := fun q hq => (oddPrimesList_props hq).1
  have hnd_hi : ps_hi.Nodup := oddPrimesListBetween_nodup y₀ z₁
  have hpr_hi : ∀ q ∈ ps_hi, Nat.Prime q := fun q hq => (oddPrimesListBetween_props hq).2.2.1
  have htoF_lo : ps_lo.toFinset = oddPrimesLt y₀ := by
    unfold ps_lo oddPrimesList; exact Finset.sort_toFinset _ _
  have htoF_hi : ps_hi.toFinset = oddPrimesBetween y₀ z₁ := by
    unfold ps_hi oddPrimesListBetween; exact Finset.sort_toFinset _ _
  have hsift_eq : (∑ m ∈ siftSet (X / d) z₁, f (d * m)) =
      ∑ m ∈ Finset.Icc 2 (X / d), f (d * m) * (indCoprimeList ps_hi m * indCoprimeList ps_lo m) := by
    unfold siftSet
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h2m : 2 ∣ m
    · have hf0 : f (d * m) = 0 := hf_even (d * m) (dvd_mul_of_dvd_right h2m d)
      rw [hf0, zero_mul, ite_eq_right (fun h => h 2 Nat.prime_two (by omega) h2m)]
    · by_cases hall : ∀ q : ℕ, Nat.Prime q → q < z₁ → ¬ q ∣ m
      · rw [ite_eq_left hall]
        have hhi : ∀ q ∈ ps_hi, ¬ q ∣ m := fun q hq => by
          have hq' := oddPrimesListBetween_props hq; exact hall q hq'.2.2.1 hq'.2.1
        have hlo : ∀ q ∈ ps_lo, ¬ q ∣ m := fun q hq => by
          have hq' := oddPrimesList_props hq; exact hall q hq'.1 (lt_of_lt_of_le hq'.2.2 hz₁)
        unfold indCoprimeList; rw [ite_eq_left hhi, ite_eq_left hlo, mul_one, mul_one]
      · rw [ite_eq_right hall]
        have hnot_both : ¬ ((∀ q ∈ ps_hi, ¬ q ∣ m) ∧ (∀ q ∈ ps_lo, ¬ q ∣ m)) := by
          rintro ⟨hhi, hlo⟩; apply hall; intro q hq hqz hqm
          by_cases hq2 : q = 2
          · subst hq2; exact h2m hqm
          · have hq3 : 3 ≤ q := by have := hq.two_le; omega
            by_cases hqy : q < y₀
            · exact hlo q (by
                rw [← List.mem_toFinset, htoF_lo]; unfold oddPrimesLt
                simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hq3, by omega⟩, hq⟩) hqm
            · exact hhi q (by
                rw [← List.mem_toFinset, htoF_hi, mem_oddPrimesBetween]
                exact ⟨by omega, hqz, hq, hq3⟩) hqm
        unfold indCoprimeList
        by_cases hhi : ∀ q ∈ ps_hi, ¬ q ∣ m
        · rw [ite_eq_left hhi, ite_eq_right (fun h => hnot_both ⟨hhi, h⟩), mul_zero, mul_zero]
        · rw [ite_eq_right hhi, zero_mul, mul_zero]
  have hmain_and_err : ∀ b : Bool,
      |(∑ m ∈ Finset.Icc 2 (X / d),
          f (d * m) * (evalRosserList (rosserList b D' ps_hi) m * indCoprimeList ps_lo m)) -
        M_d * sieveProd y₀ * rosserSum b D' ps_hi| ≤ shiftedSqfTypeIErr X d z₁ D_d f M_X := by
    intro b
    set F_hi : Finset (Finset ℕ) := ((rosserList b D' ps_hi).map List.toFinset).toFinset
    set F_lo : Finset (Finset ℕ) := ps_lo.toFinset.powerset
    have hT_props : ∀ T ∈ F_hi, T ⊆ oddPrimesBetween y₀ z₁ ∧ ∏ q ∈ T, q ≤ D' := by
      intro T hT
      rcases List.mem_map.mp (List.mem_toFinset.mp hT) with ⟨L, hL, rfl⟩
      have hsub := rosserList_sublist ps_hi b D' L hL
      have hndL : L.Nodup := hnd_hi.sublist hsub
      have hprodL : ∏ q ∈ L.toFinset, q = L.prod := by
        simpa using List.prod_toFinset (fun q => q) hndL
      refine ⟨fun q hq => by
        rw [← htoF_hi]; exact List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hq)), ?_⟩
      rw [hprodL]; exact rosserList_prod_le ps_hi b D' hD'_pos L hL
    have hS_props : ∀ S ∈ F_lo, S ⊆ oddPrimesLt y₀ ∧ ∏ q ∈ S, q ≤ P₀ := by
      intro S hS
      have hsub : S ⊆ oddPrimesLt y₀ := by rw [← htoF_lo]; exact Finset.mem_powerset.mp hS
      refine ⟨hsub, ?_⟩
      have hP0_eq : P₀ = ∏ q ∈ oddPrimesLt y₀, q := by
        dsimp only [P₀]; rw [← htoF_lo]; simpa using (List.prod_toFinset (fun q => q) hnd_lo).symm
      rw [hP0_eq]
      exact Nat.le_of_dvd (Finset.prod_pos fun q hq => by
        unfold oddPrimesLt at hq; exact (Finset.mem_filter.mp hq).2.pos)
        (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    have hTS_disj : ∀ T ∈ F_hi, ∀ S ∈ F_lo, Disjoint T S := by
      intro T hT S hS
      rw [Finset.disjoint_left]
      intro q hqT hqS
      have h1 := mem_oddPrimesBetween.mp ((hT_props T hT).1 hqT)
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ((hS_props S hS).1 hqS)).1).2
      omega
    have hTS_cop : ∀ T ∈ F_hi, ∀ S ∈ F_lo, Nat.Coprime (∏ q ∈ T, q) (∏ q ∈ S, q) := by
      intro T hT S hS
      refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      have hp' := mem_oddPrimesBetween.mp ((hT_props T hT).1 hp)
      have hq' := Finset.mem_filter.mp ((hS_props S hS).1 hq)
      have hne : p ≠ q := fun heq => Finset.disjoint_left.mp (hTS_disj T hT S hS) hp (heq ▸ hq)
      exact (Nat.coprime_primes hp'.2.2.1 hq'.2).mpr hne
    have hTS_odd_sqf : ∀ T ∈ F_hi, ∀ S ∈ F_lo,
        let e := (∏ q ∈ T, q) * (∏ q ∈ S, q)
        Odd e ∧ Squarefree e ∧ 1 ≤ e ∧ e ≤ D_d ∧ ∀ q, Nat.Prime q → q ∣ e → q < z₁ := by
      intro T hT S hS
      have hT_sub := (hT_props T hT).1
      have hS_sub := (hS_props S hS).1
      have hT_sub_all : T ⊆ oddPrimesLt z₁ := fun q hq => by
        have hq' := mem_oddPrimesBetween.mp (hT_sub hq)
        unfold oddPrimesLt; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hq'.2.2.2, by omega⟩, hq'.2.2.1⟩
      have hS_sub_all : S ⊆ oddPrimesLt z₁ := fun q hq => by
        have hq' := Finset.mem_filter.mp (hS_sub hq)
        have hI := Finset.mem_Icc.mp hq'.1
        unfold oddPrimesLt; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hI.1, by omega⟩, hq'.2⟩
      have hU_sub : T ∪ S ⊆ oddPrimesLt z₁ := Finset.union_subset hT_sub_all hS_sub_all
      have hprod_eq : (∏ q ∈ T, q) * (∏ q ∈ S, q) = ∏ q ∈ T ∪ S, q :=
        (Finset.prod_union (hTS_disj T hT S hS)).symm
      have hprops := prod_oddPrimesLt_props hU_sub
      dsimp only
      refine ⟨hprod_eq ▸ hprops.1, hprod_eq ▸ hprops.2.1, hprod_eq ▸ hprops.2.2.1, ?_, ?_⟩
      · calc (∏ q ∈ T, q) * (∏ q ∈ S, q) ≤ D' * P₀ :=
              Nat.mul_le_mul (hT_props T hT).2 (hS_props S hS).2
          _ ≤ D_d := Nat.div_mul_le_self D_d P₀
      · intro q hq hqdvd
        rw [hprod_eq] at hqdvd
        have hex : ∀ s : Finset ℕ, q ∣ ∏ r ∈ s, r → ∃ r ∈ s, q ∣ r := by
          intro s; induction s using Finset.induction_on with
          | empty => intro h; simp at h; exact absurd h hq.ne_one
          | @insert x t hx ih =>
            intro h; rw [Finset.prod_insert hx] at h
            rcases hq.dvd_mul.mp h with h1 | h2
            · exact ⟨x, Finset.mem_insert_self x t, h1⟩
            · rcases ih h2 with ⟨r, hr, hqr⟩; exact ⟨r, Finset.mem_insert_of_mem hr, hqr⟩
        obtain ⟨r, hrU, hqr⟩ := hex (T ∪ S) hqdvd
        have hr' := Finset.mem_filter.mp (hU_sub hrU)
        have hreq : q = r := (hr'.2.eq_one_or_self_of_dvd q hqr).resolve_left hq.ne_one
        have hI := Finset.mem_Icc.mp hr'.1
        omega
    have hexpand : (∑ m ∈ Finset.Icc 2 (X / d),
          f (d * m) * (evalRosserList (rosserList b D' ps_hi) m * indCoprimeList ps_lo m)) =
        ∑ TS ∈ F_hi ×ˢ F_lo,
          (-1 : ℝ) ^ (TS.1.card + TS.2.card) *
            ∑ n ∈ (Finset.Icc 2 X).filter (fun n => d * ((∏ q ∈ TS.1, q) * (∏ q ∈ TS.2, q)) ∣ n),
              f n := by
      have hpw : ∀ m ∈ Finset.Icc 2 (X / d),
          f (d * m) * (evalRosserList (rosserList b D' ps_hi) m * indCoprimeList ps_lo m) =
          ∑ TS ∈ F_hi ×ˢ F_lo,
            if ((∏ q ∈ TS.1, q) * (∏ q ∈ TS.2, q)) ∣ m then
              (-1 : ℝ) ^ (TS.1.card + TS.2.card) * f (d * m) else 0 := by
        intro m _
        rw [evalRosserList_eq_finset_sum hnd_hi b D' m, indCoprimeList_eq_powerset_sum ps_lo hnd_lo hpr_lo m,
          Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hcop := hTS_cop T hT S hS
        have hdvd_iff : ((∏ q ∈ T, q) * (∏ q ∈ S, q)) ∣ m ↔
            (∏ q ∈ T, q) ∣ m ∧ (∏ q ∈ S, q) ∣ m :=
          ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
           fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
        by_cases h1 : (∏ q ∈ T, q) ∣ m
        · by_cases h2 : (∏ q ∈ S, q) ∣ m
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hdvd_iff.mpr ⟨h1, h2⟩), pow_add]; ring
          · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, mul_zero, ite_eq_right (fun h => h2 (hdvd_iff.mp h).2)]
        · rw [ite_eq_right h1, zero_mul, mul_zero, ite_eq_right (fun h => h1 (hdvd_iff.mp h).1)]
      rw [Finset.sum_congr rfl hpw, Finset.sum_comm]
      refine Finset.sum_congr rfl fun TS hTS => ?_
      rcases Finset.mem_product.mp hTS with ⟨hT, hS⟩
      have he_pos := (hTS_odd_sqf TS.1 hT TS.2 hS).2.2.1
      rw [← Finset.sum_filter, ← Finset.mul_sum,
        sum_shifted_sqf_dvd_eq hd1 he_pos f hfd]
    have hmain_expand : M_d * sieveProd y₀ * rosserSum b D' ps_hi =
        ∑ TS ∈ F_hi ×ˢ F_lo,
          (-1 : ℝ) ^ (TS.1.card + TS.2.card) *
            (((rho (d * ((∏ q ∈ TS.1, q) * (∏ q ∈ TS.2, q))) : ℝ) /
              ((d * ((∏ q ∈ TS.1, q) * (∏ q ∈ TS.2, q)) : ℕ) : ℝ)) * M_X) := by
      have hsieve_eq : sieveProd y₀ =
          ∑ S ∈ F_lo, (-1 : ℝ) ^ S.card * ((rho (∏ q ∈ S, q) : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ)) := by
        unfold sieveProd
        have hrew : (∏ p ∈ oddPrimesLt y₀, (1 - (rho p : ℝ) / (p : ℝ))) =
            ∏ p ∈ oddPrimesLt y₀, (1 + -((rho p : ℝ) / (p : ℝ))) :=
          Finset.prod_congr rfl fun _ _ => sub_eq_add_neg _ _
        rw [hrew, Finset.prod_one_add]
        dsimp only [F_lo]; rw [htoF_lo]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hsub : S ⊆ oddPrimesLt y₀ := Finset.mem_powerset.mp hS
        have hprops := prod_oddPrimesLt_props hsub
        have hrho_prod : (rho (∏ q ∈ S, q) : ℝ) = ∏ q ∈ S, (rho q : ℝ) := by
          rw [← rhoCM_eq_rho_of_odd_sqf hprops.1 hprops.2.1]
          have hcm : ∀ s : Finset ℕ, s ⊆ oddPrimesLt y₀ →
              (rhoCM (∏ q ∈ s, q) : ℝ) = ∏ q ∈ s, (rho q : ℝ) := by
            intro s; induction s using Finset.induction_on with
            | empty => intro _; simp [rhoCM_one]
            | @insert x t hx ih =>
              intro hst
              have hx_mem := hst (Finset.mem_insert_self x t)
              have hx_pr : Nat.Prime x := (Finset.mem_filter.mp hx_mem).2
              have hx_odd : Odd x := by
                have h3 : 3 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx_mem).1).1
                exact hx_pr.odd_of_ne_two (by omega)
              rw [Finset.prod_insert hx, Finset.prod_insert hx, rhoCM_mul, Nat.cast_mul,
                rhoCM_eq_rho_of_odd_sqf hx_odd hx_pr.squarefree,
                ih fun q hq => hst (Finset.mem_insert_of_mem hq)]
          exact hcm S hsub
        rw [Finset.prod_neg, Finset.prod_div_distrib, ← hrho_prod, ← Nat.cast_prod]
      have hros_eq : rosserSum b D' ps_hi =
          ∑ T ∈ F_hi, (-1 : ℝ) ^ T.card * ((rho (∏ q ∈ T, q) : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ)) := by
        unfold rosserSum
        have hndL : (rosserList b D' ps_hi).Nodup := rosserList_nodup ps_hi b D' hnd_hi
        have hmap_nd : ((rosserList b D' ps_hi).map List.toFinset).Nodup := by
          rw [List.nodup_map_iff_inj_on hndL]
          exact fun T₁ hT₁ T₂ hT₂ h => rosserList_toFinset_injOn hnd_hi b D' T₁ hT₁ T₂ hT₂ h
        dsimp only [F_hi]
        rw [List.sum_toFinset _ hmap_nd, List.map_map]
        congr 1; apply List.map_congr_left
        intro L hL
        have hndL' : L.Nodup := hnd_hi.sublist (rosserList_sublist ps_hi b D' L hL)
        have hprodL : ∏ q ∈ L.toFinset, q = L.prod := by
          simpa using List.prod_toFinset (fun q => q) hndL'
        simp only [Function.comp_apply, List.toFinset_card_of_nodup hndL', hprodL]
      rw [hsieve_eq, hros_eq, Finset.mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S hS => ?_
      have he_props := hTS_odd_sqf T hT S hS
      have hT_props_all := prod_oddPrimesLt_props (z := z₁) (fun q hq => by
        have hq' := mem_oddPrimesBetween.mp ((hT_props T hT).1 hq)
        unfold oddPrimesLt; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hq'.2.2.2, by omega⟩, hq'.2.2.1⟩)
      have hS_props_all := prod_oddPrimesLt_props (hS_props S hS).1
      have hcop_TS := hTS_cop T hT S hS
      have hcop_de : Nat.Coprime d ((∏ q ∈ T, q) * (∏ q ∈ S, q)) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        set r := (Nat.gcd d ((∏ q ∈ T, q) * (∏ q ∈ S, q))).minFac
        have hr_pr : Nat.Prime r := Nat.minFac_prime hne
        have hr_d : r ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
        have hr_e : r ∣ (∏ q ∈ T, q) * (∏ q ∈ S, q) := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
        have h1 := hd_rough r hr_pr hr_d
        have h2 := he_props.2.2.2.2 r hr_pr hr_e
        omega
      have hrho_e : rho ((∏ q ∈ T, q) * (∏ q ∈ S, q)) = rho (∏ q ∈ T, q) * rho (∏ q ∈ S, q) :=
        rho_mul_of_coprime_odd_sqf hT_props_all.1 hT_props_all.2.1 hS_props_all.1 hS_props_all.2.1 hcop_TS
      have hrho_de : rho (d * ((∏ q ∈ T, q) * (∏ q ∈ S, q))) =
          rho d * (rho (∏ q ∈ T, q) * rho (∏ q ∈ S, q)) := by
        rw [rho_mul_of_coprime_odd_sqf hd_odd hd_sqf he_props.1 he_props.2.1 hcop_de, hrho_e]
      rw [hrho_de]; dsimp only [M_d]; push_cast; rw [pow_add]; ring
    rw [hexpand, hmain_expand, ← Finset.sum_sub_distrib]
    have htri : |∑ TS ∈ F_hi ×ˢ F_lo,
          ((-1 : ℝ) ^ (TS.1.card + TS.2.card) *
              ∑ n ∈ (Finset.Icc 2 X).filter (fun n => d * ((∏ q ∈ TS.1, q) * (∏ q ∈ TS.2, q)) ∣ n), f n -
           (-1 : ℝ) ^ (TS.1.card + TS.2.card) *
              (((rho (d * ((∏ q ∈ TS.1, q) * (∏ q ∈ TS.2, q))) : ℝ) /
                ((d * ((∏ q ∈ TS.1, q) * (∏ q ∈ TS.2, q)) : ℕ) : ℝ)) * M_X))| ≤
        ∑ TS ∈ F_hi ×ˢ F_lo,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d * ((∏ q ∈ TS.1, q) * (∏ q ∈ TS.2, q)) ∣ n), f n) -
            ((rho (d * ((∏ q ∈ TS.1, q) * (∏ q ∈ TS.2, q))) : ℝ) /
              ((d * ((∏ q ∈ TS.1, q) * (∏ q ∈ TS.2, q)) : ℕ) : ℝ)) * M_X| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun TS _ => ?_)
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine htri.trans ?_
    let g : Finset ℕ × Finset ℕ → ℕ := fun TS => (∏ q ∈ TS.1, q) * (∏ q ∈ TS.2, q)
    have hinj : Set.InjOn g (↑(F_hi ×ˢ F_lo) : Set (Finset ℕ × Finset ℕ)) := by
      intro TS₁ h1 TS₂ h2 heq
      rcases Finset.mem_product.mp h1 with ⟨hT1, hS1⟩
      rcases Finset.mem_product.mp h2 with ⟨hT2, hS2⟩
      have hU1 : ∏ q ∈ TS₁.1 ∪ TS₁.2, q = g TS₁ := Finset.prod_union (hTS_disj TS₁.1 hT1 TS₁.2 hS1)
      have hU2 : ∏ q ∈ TS₂.1 ∪ TS₂.2, q = g TS₂ := Finset.prod_union (hTS_disj TS₂.1 hT2 TS₂.2 hS2)
      have hpr1 : ∀ q ∈ TS₁.1 ∪ TS₁.2, Nat.Prime q := fun q hq => by
        rcases Finset.mem_union.mp hq with hqT | hqS
        · exact (mem_oddPrimesBetween.mp ((hT_props TS₁.1 hT1).1 hqT)).2.2.1
        · exact (Finset.mem_filter.mp ((hS_props TS₁.2 hS1).1 hqS)).2
      have hpr2 : ∀ q ∈ TS₂.1 ∪ TS₂.2, Nat.Prime q := fun q hq => by
        rcases Finset.mem_union.mp hq with hqT | hqS
        · exact (mem_oddPrimesBetween.mp ((hT_props TS₂.1 hT2).1 hqT)).2.2.1
        · exact (Finset.mem_filter.mp ((hS_props TS₂.2 hS2).1 hqS)).2
      have hUeq : TS₁.1 ∪ TS₁.2 = TS₂.1 ∪ TS₂.2 :=
        finset_primes_inj_on_prod hpr1 hpr2 (by rw [hU1, hU2, heq])
      have hT_eq : TS₁.1 = TS₂.1 := by
        ext q; constructor <;> intro hq
        · have hq1 := mem_oddPrimesBetween.mp ((hT_props TS₁.1 hT1).1 hq)
          have hqU : q ∈ TS₂.1 ∪ TS₂.2 := hUeq ▸ Finset.mem_union_left _ hq
          rcases Finset.mem_union.mp hqU with h | h
          · exact h
          · exfalso; have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ((hS_props TS₂.2 hS2).1 h)).1).2; omega
        · have hq2 := mem_oddPrimesBetween.mp ((hT_props TS₂.1 hT2).1 hq)
          have hqU : q ∈ TS₁.1 ∪ TS₁.2 := hUeq.symm ▸ Finset.mem_union_left _ hq
          rcases Finset.mem_union.mp hqU with h | h
          · exact h
          · exfalso; have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ((hS_props TS₁.2 hS1).1 h)).1).2; omega
      have hS_eq : TS₁.2 = TS₂.2 := by
        ext q; constructor <;> intro hq
        · have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ((hS_props TS₁.2 hS1).1 hq)).1).2
          have hqU : q ∈ TS₂.1 ∪ TS₂.2 := hUeq ▸ Finset.mem_union_right _ hq
          rcases Finset.mem_union.mp hqU with h | h
          · exfalso; have h2 := (mem_oddPrimesBetween.mp ((hT_props TS₂.1 hT2).1 h)).1; omega
          · exact h
        · have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ((hS_props TS₂.2 hS2).1 hq)).1).2
          have hqU : q ∈ TS₁.1 ∪ TS₁.2 := hUeq.symm ▸ Finset.mem_union_right _ hq
          rcases Finset.mem_union.mp hqU with h | h
          · exfalso; have h1 := (mem_oddPrimesBetween.mp ((hT_props TS₁.1 hT1).1 h)).1; omega
          · exact h
      exact Prod.ext hT_eq hS_eq
    have hsub_img : (F_hi ×ˢ F_lo).image g ⊆
        (oddSqfModuli D_d).filter (fun e => ∀ q : ℕ, Nat.Prime q → q ∣ e → q < z₁) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨TS, hTS, rfl⟩
      rcases Finset.mem_product.mp hTS with ⟨hT, hS⟩
      have hp := hTS_odd_sqf TS.1 hT TS.2 hS
      refine Finset.mem_filter.mpr ⟨?_, hp.2.2.2.2⟩
      unfold oddSqfModuli
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.2.2.1, hp.2.2.2.1⟩, hp.1, hp.2.1⟩
    rw [← Finset.sum_image (f := fun e =>
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d * e ∣ n), f n) -
          ((rho (d * e) : ℝ) / ((d * e : ℕ) : ℝ)) * M_X|) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => abs_nonneg _)
  have hlo_pt : (∑ m ∈ Finset.Icc 2 (X / d),
        f (d * m) * (evalRosserList (rosserList false D' ps_hi) m * indCoprimeList ps_lo m)) ≤
      ∑ m ∈ siftSet (X / d) z₁, f (d * m) := by
    rw [hsift_eq]
    refine Finset.sum_le_sum fun m _ => ?_
    have hpt := (rosser_pointwise_bounds ps_hi hnd_hi hpr_hi D' m).1
    have hind_nn : 0 ≤ indCoprimeList ps_lo m := by unfold indCoprimeList; split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpt hind_nn) (hf_nn (d * m))
  have hhi_pt : (∑ m ∈ siftSet (X / d) z₁, f (d * m)) ≤
      ∑ m ∈ Finset.Icc 2 (X / d),
        f (d * m) * (evalRosserList (rosserList true D' ps_hi) m * indCoprimeList ps_lo m) := by
    rw [hsift_eq]
    refine Finset.sum_le_sum fun m _ => ?_
    have hpt := (rosser_pointwise_bounds ps_hi hnd_hi hpr_hi D' m).2
    have hind_nn : 0 ≤ indCoprimeList ps_lo m := by unfold indCoprimeList; split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpt hind_nn) (hf_nn (d * m))
  have hlo_err := (abs_le.mp (hmain_and_err false)).1
  have hhi_err := (abs_le.mp (hmain_and_err true)).2
  dsimp only [M_d, D', P₀, ps_lo, ps_hi] at hlo_err hhi_err hlo_pt hhi_pt ⊢
  constructor <;> linarith

/-- Exact injectivity of `(d, e) ↦ d * e` when `d` has all prime factors `>= z₁` and `e` has
all prime factors `< z₁`: summing `shiftedSqfTypeIErr X d z₁ (D / d) f M_X` over ANY finset `S`
of `z₁`-rough odd squarefree moduli `<= D` is bounded by a SINGLE Type I error sum up to `D`! -/
theorem sum_shiftedSqfTypeIErr_le {X z₁ D : ℕ} (S : Finset ℕ)
    (hS : ∀ d ∈ S, 1 ≤ d ∧ d ≤ D ∧ Odd d ∧ Squarefree d ∧ ∀ q, Nat.Prime q → q ∣ d → z₁ ≤ q)
    (f : ℕ → ℝ) (M_X : ℝ) :
    (∑ d ∈ S, shiftedSqfTypeIErr X d z₁ (D / d) f M_X) ≤
      ∑ m ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => m ∣ n), f n) -
          ((rho m : ℝ) / (m : ℝ)) * M_X| := by
  classical
  let E : ℕ → Finset ℕ := fun d =>
    (oddSqfModuli (D / d)).filter (fun e => ∀ q : ℕ, Nat.Prime q → q ∣ e → q < z₁)
  let F : ℕ → ℝ := fun m =>
    |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => m ∣ n), f n) - ((rho m : ℝ) / (m : ℝ)) * M_X|
  change (∑ d ∈ S, ∑ e ∈ E d, F (d * e)) ≤ ∑ m ∈ oddSqfModuli D, F m
  have hsig : (∑ d ∈ S, ∑ e ∈ E d, F (d * e)) = ∑ p ∈ S.sigma E, F (p.1 * p.2) :=
    Finset.sum_sigma' S E (fun d e => F (d * e))
  rw [hsig]
  have hinj : Set.InjOn (fun p : Σ _ : ℕ, ℕ => p.1 * p.2) (↑(S.sigma E) : Set (Σ _ : ℕ, ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    rcases Finset.mem_sigma.mp hp₁ with ⟨hd₁, he₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hd₂, he₂⟩
    have hd1p := hS p₁.1 hd₁
    have hd2p := hS p₂.1 hd₂
    rcases Finset.mem_filter.mp he₁ with ⟨he1m, he1lt⟩
    rcases Finset.mem_filter.mp he₂ with ⟨he2m, he2lt⟩
    have hcop1 : Nat.Coprime p₁.1 p₂.2 := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      set r := (Nat.gcd p₁.1 p₂.2).minFac
      have hr : Nat.Prime r := Nat.minFac_prime hne
      have h1 := hd1p.2.2.2.2 r hr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _))
      have h2 := he2lt r hr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))
      omega
    have hcop2 : Nat.Coprime p₂.1 p₁.2 := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      set r := (Nat.gcd p₂.1 p₁.2).minFac
      have hr : Nat.Prime r := Nat.minFac_prime hne
      have h1 := hd2p.2.2.2.2 r hr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _))
      have h2 := he1lt r hr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))
      omega
    have hd1_dvd_d2 : p₁.1 ∣ p₂.1 := hcop1.dvd_of_dvd_mul_right ⟨p₁.2, by linarith⟩
    have hd2_dvd_d1 : p₂.1 ∣ p₁.1 := hcop2.dvd_of_dvd_mul_right ⟨p₂.2, by linarith⟩
    have hfst : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1_dvd_d2 hd2_dvd_d1
    have hsnd : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p₁.1) (by rw [heq, hfst])
    cases p₁; cases p₂; dsimp only at hfst hsnd; subst hfst hsnd; rfl
  have hsub : (S.sigma E).image (fun p => p.1 * p.2) ⊆ oddSqfModuli D := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨⟨d, e⟩, hp, rfl⟩
    rcases Finset.mem_sigma.mp hp with ⟨hd, he⟩
    have hdp := hS d hd
    rcases Finset.mem_filter.mp he with ⟨hem, helt⟩
    simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hem ⊢
    rcases hem with ⟨⟨he1, heD⟩, he_odd, he_sqf⟩
    have hcop : Nat.Coprime d e := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      set r := (Nat.gcd d e).minFac
      have hr : Nat.Prime r := Nat.minFac_prime hne
      have h1 := hdp.2.2.2.2 r hr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _))
      have h2 := helt r hr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))
      omega
    refine ⟨⟨by nlinarith, ?_⟩, hdp.2.2.1.mul he_odd, (Nat.squarefree_mul hcop).mpr ⟨hdp.2.2.2.1, he_sqf⟩⟩
    exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp heD |> fun h => by linarith
  rw [← Finset.sum_image (f := F) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)

/-- Harmonic weight bound for any finset `S` of odd squarefree integers with all prime factors
in `[z₁, B)`: `sum_{d in S} rho(d) / d <= sieveProd z₁ / sieveProd B`. -/
lemma sum_rho_div_rough_le {z₁ B : ℕ} (hz₁ : 3 ≤ z₁) (hB : z₁ ≤ B) (S : Finset ℕ)
    (hS : ∀ d ∈ S, 1 ≤ d ∧ Odd d ∧ Squarefree d ∧
      ∀ q, Nat.Prime q → q ∣ d → z₁ ≤ q ∧ q < B) :
    (∑ d ∈ S, (rho d : ℝ) / (d : ℝ)) ≤ sieveProd z₁ / sieveProd B := by
  set P := (Finset.Icc z₁ (B - 1)).filter Nat.Prime
  have hsub : S ⊆ P.powerset.image (fun T => ∏ p ∈ T, p) := by
    intro d hd
    have hdp := hS d hd
    refine Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro q hq
      have hq' := Nat.mem_primeFactors.mp hq
      have hqb := hdp.2.2.2 q hq'.1 hq'.2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqb.1, by omega⟩, hq'.1⟩
    · exact Nat.prod_primeFactors_of_squarefree hdp.2.2.1
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (↑P.powerset : Set (Finset ℕ)) :=
    fun T₁ h1 T₂ h2 h => finset_primes_inj_on_prod
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp h1 hp)).2)
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp h2 hp)).2) h
  have hpow_eq : (∑ T ∈ P.powerset, (rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) =
      ∏ p ∈ P, (1 + (rho p : ℝ) / (p : ℝ)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hsubT : T ⊆ oddPrimesLt B := fun p hp => by
      have hp' := Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)
      have hpI := Finset.mem_Icc.mp hp'.1
      unfold oddPrimesLt; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hpI.2⟩, hp'.2⟩
    have hprops := prod_oddPrimesLt_props hsubT
    have hrho_prod : (rho (∏ p ∈ T, p) : ℝ) = ∏ p ∈ T, (rho p : ℝ) := by
      rw [← rhoCM_eq_rho_of_odd_sqf hprops.1 hprops.2.1]
      have hcm : ∀ s : Finset ℕ, s ⊆ oddPrimesLt B →
          (rhoCM (∏ p ∈ s, p) : ℝ) = ∏ p ∈ s, (rho p : ℝ) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp [rhoCM_one]
        | @insert x t hx ih =>
          intro hst
          have hx_m := hst (Finset.mem_insert_self x t)
          have hx_pr := (Finset.mem_filter.mp hx_m).2
          have hx_odd : Odd x := hx_pr.odd_of_ne_two (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx_m).1).1; omega)
          rw [Finset.prod_insert hx, Finset.prod_insert hx, rhoCM_mul, Nat.cast_mul,
            rhoCM_eq_rho_of_odd_sqf hx_odd hx_pr.squarefree,
            ih fun q hq => hst (Finset.mem_insert_of_mem hq)]
      exact hcm T hsubT
    rw [hrho_prod, Nat.cast_prod, Finset.prod_div_distrib]
  have hprod_le : (∏ p ∈ P, (1 + (rho p : ℝ) / (p : ℝ))) ≤
      ∏ p ∈ P, (1 - (rho p : ℝ) / (p : ℝ))⁻¹ := by
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
    have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp3 : 3 ≤ p := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega
    have hpos : 0 < 1 - (rho p : ℝ) / (p : ℝ) := by
      have hrho : (rho p : ℝ) ≤ 2 := by exact_mod_cast rho_prime_le_two hpr
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have : (rho p : ℝ) / (p : ℝ) ≤ 2 / 3 := by
        rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 3)]
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        nlinarith
      linarith
    rw [← one_div, le_div_iff₀ hpos]
    nlinarith [sq_nonneg ((rho p : ℝ) / (p : ℝ))]
  have hdiv_eq : (∏ p ∈ P, (1 - (rho p : ℝ) / (p : ℝ))⁻¹) = sieveProd z₁ / sieveProd B := by
    rw [Finset.prod_inv_distrib, ← sieveProd_div_eq_prod hz₁ hB, inv_div]
  calc (∑ d ∈ S, (rho d : ℝ) / (d : ℝ))
      ≤ ∑ d ∈ P.powerset.image (fun T => ∏ p ∈ T, p), (rho d : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ T ∈ P.powerset, (rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) :=
        Finset.sum_image hinj
    _ = ∏ p ∈ P, (1 + (rho p : ℝ) / (p : ℝ)) := hpow_eq
    _ ≤ ∏ p ∈ P, (1 - (rho p : ℝ) / (p : ℝ))⁻¹ := hprod_le
    _ = sieveProd z₁ / sieveProd B := hdiv_eq

/-- Mertens harmonic sum bound over primes in `[a, b]` (`5 <= a <= b`):
`sum_{p in [a, b] prime} (rho p / p) <= sieveProd a / sieveProd (b + 1) - 1`. -/
lemma sum_rho_div_primes_Icc_le {a b : ℕ} (ha : 5 ≤ a) (hab : a ≤ b) :
    (∑ p ∈ (Finset.Icc a b).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) ≤
      sieveProd a / sieveProd (b + 1) - 1 := by
  set P := (Finset.Icc a b).filter Nat.Prime
  have h1 : 1 + ∑ p ∈ P, (rho p : ℝ) / (p : ℝ) ≤ ∏ p ∈ P, (1 + (rho p : ℝ) / (p : ℝ)) := by
    have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, (0 : ℝ) ≤ (rho p : ℝ) / (p : ℝ)) →
        1 + ∑ p ∈ s, (rho p : ℝ) / (p : ℝ) ≤ ∏ p ∈ s, (1 + (rho p : ℝ) / (p : ℝ)) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert x t hx ih =>
        intro h
        rw [Finset.sum_insert hx, Finset.prod_insert hx]
        have hx_nn := h x (Finset.mem_insert_self x t)
        have ht_nn : 0 ≤ ∑ p ∈ t, (rho p : ℝ) / (p : ℝ) :=
          Finset.sum_nonneg fun p hp => h p (Finset.mem_insert_of_mem hp)
        have iht := ih fun p hp => h p (Finset.mem_insert_of_mem hp)
        nlinarith
    exact hgen P fun _ _ => by positivity
  have h2 : (∏ p ∈ P, (1 + (rho p : ℝ) / (p : ℝ))) ≤ sieveProd a / sieveProd (b + 1) := by
    have hsub : (∏ p ∈ P, (1 + (rho p : ℝ) / (p : ℝ))) ≤
        ∏ p ∈ P, (1 - (rho p : ℝ) / (p : ℝ))⁻¹ := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2
      have hp3 : 3 ≤ p := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega
      have hpos : 0 < 1 - (rho p : ℝ) / (p : ℝ) := by
        have hrho : (rho p : ℝ) ≤ 2 := by exact_mod_cast rho_prime_le_two hpr
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have : (rho p : ℝ) / (p : ℝ) ≤ 2 / 3 := by
          rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 3)]
          have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          nlinarith
        linarith
      rw [← one_div, le_div_iff₀ hpos]; nlinarith [sq_nonneg ((rho p : ℝ) / (p : ℝ))]
    have heq : (∏ p ∈ P, (1 - (rho p : ℝ) / (p : ℝ))⁻¹) = sieveProd a / sieveProd (b + 1) := by
      rw [Finset.prod_inv_distrib]
      have hdiv := sieveProd_div_eq_prod (y := a) (z := b + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hdiv
      rw [← hdiv, inv_div]
    exact hsub.trans_eq heq
  linarith

end ShiftedRosserSieve

section IteratedBuchstabTree

/-- Sifting threshold for a Buchstab node `d`: `z₃` at root `d = 1`, and `d.minFac` for `d > 1`. -/
def buchstabThr (z₃ d : ℕ) : ℕ :=
  if d = 1 then z₃ else d.minFac

/-- Active Buchstab tree nodes at depth `r`: products of `r` strictly decreasing primes in
`[z₁, z₃)` whose product is strictly less than `U`. -/
def buchstabActive (z₁ U z₃ : ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | r + 1 =>
      (buchstabActive z₁ U z₃ r).biUnion fun d =>
        (((Finset.Icc z₁ (buchstabThr z₃ d - 1)).filter Nat.Prime).filter (fun p => d * p < U)).image
          (fun p => d * p)

/-- Type II leaf nodes at depth `r + 1`: `d * p ∈ [U, z₃]` where `d ∈ buchstabActive r`
and `p ∈ [z₁, buchstabThr z₃ d)` is prime. -/
def buchstabTypeII (z₁ U z₃ r : ℕ) : Finset ℕ :=
  (buchstabActive z₁ U z₃ r).biUnion fun d =>
    (((Finset.Icc z₁ (buchstabThr z₃ d - 1)).filter Nat.Prime).filter
      (fun p => U ≤ d * p ∧ d * p ≤ z₃)).image (fun p => d * p)

/-- Corner overflow leaf nodes (`z₃ < d * p` at depth `r + 1`). -/
def buchstabCornerAt (z₁ U z₃ r : ℕ) : Finset ℕ :=
  (buchstabActive z₁ U z₃ r).biUnion fun d =>
    (((Finset.Icc z₁ (buchstabThr z₃ d - 1)).filter Nat.Prime).filter
      (fun p => z₃ < d * p)).image (fun p => d * p)

/-- Properties of every node `d ∈ buchstabActive z₁ U z₃ r`. -/
lemma buchstabActive_props {z₁ U z₃ : ℕ} (hz₁ : 3 ≤ z₁) (hU : 2 ≤ U) :
    ∀ r : ℕ, ∀ d ∈ buchstabActive z₁ U z₃ r,
      1 ≤ d ∧ d < U ∧ Odd d ∧ Squarefree d ∧ d.primeFactors.card = r ∧
      (∀ q, Nat.Prime q → q ∣ d → z₁ ≤ q ∧ q < z₃) ∧
      z₁ ^ r ≤ d := by
  intro r
  induction r with
  | zero =>
    intro d hd
    simp only [buchstabActive, Finset.mem_singleton] at hd
    subst hd
    refine ⟨le_rfl, hU, odd_one, squarefree_one, by simp, ?_, by simp⟩
    intro q hq hq1; exact absurd (Nat.dvd_one.mp hq1) hq.ne_one
  | succ r ih =>
    intro d hd
    rcases Finset.mem_biUnion.mp hd with ⟨d', hd', hd_img⟩
    rcases Finset.mem_image.mp hd_img with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpP, hltU⟩
    rcases Finset.mem_filter.mp hpP with ⟨hpI, hpr⟩
    rcases Finset.mem_Icc.mp hpI with ⟨hpz1, hp_lt⟩
    have hdp := ih d' hd'
    have hp3 : 3 ≤ p := by omega
    have hp_odd : Odd p := hpr.odd_of_ne_two (by omega)
    have hp_lt_z3 : p < z₃ := by
      unfold buchstabThr at hp_lt
      split_ifs at hp_lt with h1
      · omega
      · have hmf_dvd : d'.minFac ∣ d' := Nat.minFac_dvd d'
        have hmf_pr : Nat.Prime d'.minFac := Nat.minFac_prime h1
        have := (hdp.2.2.2.2.2.1 d'.minFac hmf_pr hmf_dvd).2
        omega
    have hcop : Nat.Coprime d' p := by
      refine (hpr.coprime_iff_not_dvd.mpr fun hpd => ?_).symm
      by_cases h1 : d' = 1
      · subst h1; exact hpr.not_dvd_one hpd
      · unfold buchstabThr at hp_lt; rw [ite_eq_right h1] at hp_lt
        have hle := Nat.minFac_le_of_dvd hpr.two_le hpd
        omega
    have hpf : (d' * p).primeFactors.card = r + 1 := by
      rw [Nat.primeFactors_mul (by omega) hpr.ne_zero,
        Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hcop),
        hpr.primeFactors, Finset.card_singleton, hdp.2.2.2.2.1]
    refine ⟨by nlinarith, hltU, hdp.2.2.1.mul hp_odd,
      (Nat.squarefree_mul hcop).mpr ⟨hdp.2.2.2.1, hpr.squarefree⟩, hpf, ?_, ?_⟩
    · intro q hq hqdvd
      rcases hq.dvd_mul.mp hqdvd with h1 | h2
      · exact hdp.2.2.2.2.2.1 q hq h1
      · have hqp : q = p := (hpr.eq_one_or_self_of_dvd q h2).resolve_left hq.ne_one
        subst hqp; exact ⟨hpz1, hp_lt_z3⟩
    · rw [pow_succ]; exact Nat.mul_le_mul hdp.2.2.2.2.2.2 hpz1

lemma minFac_mul_eq_of_buchstab {z₁ U z₃ r d p : ℕ}
    (hz₁ : 3 ≤ z₁) (hU : 2 ≤ U) (hd : d ∈ buchstabActive z₁ U z₃ r)
    (hp : p ∈ (Finset.Icc z₁ (buchstabThr z₃ d - 1)).filter Nat.Prime) :
    (d * p).minFac = p := by
  rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
  rcases Finset.mem_Icc.mp hpI with ⟨_, hp_lt⟩
  have hdp := buchstabActive_props hz₁ hU r d hd
  by_cases h1 : d = 1
  · subst h1; rw [one_mul]; exact hpr.minFac_eq
  · unfold buchstabThr at hp_lt; rw [ite_eq_right h1] at hp_lt
    have hne1 : d * p ≠ 1 := by have := hpr.two_le; nlinarith [hdp.1]
    have hmf_pr : Nat.Prime (d * p).minFac := Nat.minFac_prime hne1
    have hmf_le : (d * p).minFac ≤ p := Nat.minFac_le_of_dvd hpr.two_le (dvd_mul_left p d)
    rcases hmf_pr.dvd_mul.mp (Nat.minFac_dvd (d * p)) with hmd | hmp
    · have := Nat.minFac_le_of_dvd hmf_pr.two_le hmd; omega
    · exact (hpr.eq_one_or_self_of_dvd _ hmp).resolve_left hmf_pr.ne_one

lemma buchstabActive_empty_of_pow_ge {z₁ U z₃ r : ℕ} (hz₁ : 3 ≤ z₁) (hU : 2 ≤ U)
    (hpow : U ≤ z₁ ^ r) : buchstabActive z₁ U z₃ r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro d hd
  have hdp := buchstabActive_props hz₁ hU r d hd
  omega

/-- Corner overflow `z₃ < d * p` is EMPTY for every `r ≠ 1` whenever `U ^ 3 ≤ z₃ ^ 2` and `U ≤ z₃`! -/
lemma buchstabCornerAt_empty_of_ne_one {z₁ U z₃ r : ℕ} (hz₁ : 3 ≤ z₁) (hU : 2 ≤ U)
    (hUz3 : U ≤ z₃) (hU3 : U ^ 3 ≤ z₃ ^ 2) (hr : r ≠ 1) :
    buchstabCornerAt z₁ U z₃ r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  rcases Finset.mem_biUnion.mp hn with ⟨d, hd, hni⟩
  rcases Finset.mem_image.mp hni with ⟨p, hp, rfl⟩
  rcases Finset.mem_filter.mp hp with ⟨hpP, hgt⟩
  rcases Finset.mem_filter.mp hpP with ⟨hpI, hpr⟩
  rcases Finset.mem_Icc.mp hpI with ⟨_, hp_lt⟩
  have hdp := buchstabActive_props hz₁ hU r d hd
  by_cases hr0 : r = 0
  · subst hr0
    simp only [buchstabActive, Finset.mem_singleton] at hd
    subst hd; unfold buchstabThr at hp_lt; simp only [ite_true] at hp_lt; omega
  · have hr2 : 2 ≤ r := by omega
    have hd1 : d ≠ 1 := by intro h; subst h; simp at hdp; omega
    unfold buchstabThr at hp_lt; rw [ite_eq_right hd1] at hp_lt
    have hp_sq_le_d : p ^ 2 ≤ d := by
      have hcard : 2 ≤ d.primeFactors.card := by omega
      obtain ⟨q₁, hq1, q₂, hq2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < d.primeFactors.card)
      have hq1p := Nat.mem_primeFactors.mp hq1
      have hq2p := Nat.mem_primeFactors.mp hq2
      have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq1p.1 hq2p.1).mpr hne
      have hmul_dvd : q₁ * q₂ ∣ d := hcop.mul_dvd_of_dvd_of_dvd hq1p.2.1 hq2p.2.1
      have hmul_le : q₁ * q₂ ≤ d := Nat.le_of_dvd (by omega) hmul_dvd
      have h1 : d.minFac ≤ q₁ := Nat.minFac_le_of_dvd hq1p.1.two_le hq1p.2.1
      have h2 : d.minFac ≤ q₂ := Nat.minFac_le_of_dvd hq2p.1.two_le hq2p.2.1
      have hp1 : p ≤ q₁ := by omega
      have hp2 : p ≤ q₂ := by omega
      calc p ^ 2 = p * p := sq p
        _ ≤ q₁ * q₂ := Nat.mul_le_mul hp1 hp2
        _ ≤ d := hmul_le
    have hdp_sq : (d * p) ^ 2 ≤ U ^ 3 := by
      have hd_le : d ≤ U := hdp.2.1.le
      have h1 : (d * p) ^ 2 = d ^ 2 * p ^ 2 := by ring
      rw [h1]
      calc d ^ 2 * p ^ 2 ≤ U ^ 2 * d := Nat.mul_le_mul (Nat.pow_le_pow_left hd_le 2) hp_sq_le_d
        _ ≤ U ^ 2 * U := Nat.mul_le_mul_left _ hd_le
        _ = U ^ 3 := by ring
    nlinarith

/-- One-step Buchstab expansion on depth `r` of `buchstabActive`: splits every active node's
sifted sum into its `z₁`-sifted bottom leaf plus depth `r + 1` active, Type II, and corner sums. -/
lemma buchstab_level_step {X z₁ U z₃ r : ℕ}
    (hz₁ : 3 ≤ z₁) (hU : 2 ≤ U) (hUz3 : U ≤ z₃) (hz1_le_z3 : z₁ ≤ z₃) (_hz3_le_X : z₃ ≤ X)
    (Δ : ℕ → ℝ) (hΔ_small : ∀ n ≤ U * z₃, Δ n = 0) :
    (∑ d ∈ buchstabActive z₁ U z₃ r, ∑ m ∈ siftSet (X / d) (buchstabThr z₃ d), Δ (d * m)) =
      (∑ d ∈ buchstabActive z₁ U z₃ r, ∑ m ∈ siftSet (X / d) z₁, Δ (d * m)) -
      (∑ d ∈ buchstabActive z₁ U z₃ (r + 1), ∑ m ∈ siftSet (X / d) (buchstabThr z₃ d), Δ (d * m)) -
      (∑ d ∈ buchstabTypeII z₁ U z₃ r, ∑ m ∈ siftSet (X / d) d.minFac, Δ (d * m)) -
      (∑ d ∈ buchstabCornerAt z₁ U z₃ r, ∑ m ∈ siftSet (X / d) d.minFac, Δ (d * m)) := by
  classical
  let P_of : ℕ → Finset ℕ := fun d => (Finset.Icc z₁ (buchstabThr z₃ d - 1)).filter Nat.Prime
  have hstep1 : ∀ d ∈ buchstabActive z₁ U z₃ r,
      (∑ m ∈ siftSet (X / d) (buchstabThr z₃ d), Δ (d * m)) =
        (∑ m ∈ siftSet (X / d) z₁, Δ (d * m)) -
        ∑ p ∈ P_of d, ∑ m ∈ siftSet (X / (d * p)) p, Δ (d * p * m) := by
    intro d hd
    have hdp := buchstabActive_props hz₁ hU r d hd
    have hthr_ge : z₁ ≤ buchstabThr z₃ d := by
      unfold buchstabThr; split_ifs with h1
      · exact hz1_le_z3
      · exact (hdp.2.2.2.2.2.1 d.minFac (Nat.minFac_prime h1) (Nat.minFac_dvd d)).1
    have hb := buchstab_identity (X / d) z₁ (buchstabThr z₃ d) (by omega) hthr_ge (fun m => Δ (d * m))
    have hinner : (∑ p ∈ P_of d, ∑ m ∈ roughSet ((X / d) / p) p, Δ (d * (p * m))) =
        ∑ p ∈ P_of d, ∑ m ∈ siftSet (X / (d * p)) p, Δ (d * p * m) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
      have hp_lt_z3 : p < z₃ := by
        have hp_le := (Finset.mem_Icc.mp hpI).2
        unfold buchstabThr at hp_le; split_ifs at hp_le with h1
        · omega
        · have := (hdp.2.2.2.2.2.1 d.minFac (Nat.minFac_prime h1) (Nat.minFac_dvd d)).2; omega
      have hdiv_eq : (X / d) / p = X / (d * p) := Nat.div_div_eq_div_mul X d p
      rw [hdiv_eq]
      by_cases hdpX : d * p ≤ X
      · have hp_le_Xd : p ≤ X / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        rw [← hdiv_eq, sum_roughSet_eq_siftSet_add_one hpr.pos hp_le_Xd (fun m => Δ (d * m)), hdiv_eq]
        have hzero : Δ (d * p) = 0 := hΔ_small (d * p) (Nat.mul_le_mul hdp.2.1.le hp_lt_z3.le)
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun m _ => by rw [mul_assoc]
      · have h0 : X / (d * p) = 0 := Nat.div_eq_of_lt (by omega)
        rw [h0]
        have hr0 : roughSet 0 p = ∅ := by ext m; simp [roughSet]
        have hs0 : siftSet 0 p = ∅ := by ext m; simp [siftSet]
        rw [hr0, hs0, Finset.sum_empty, Finset.sum_empty]
    linarith
  have hsum_step : (∑ d ∈ buchstabActive z₁ U z₃ r, ∑ m ∈ siftSet (X / d) (buchstabThr z₃ d), Δ (d * m)) =
      (∑ d ∈ buchstabActive z₁ U z₃ r, ∑ m ∈ siftSet (X / d) z₁, Δ (d * m)) -
      ∑ d ∈ buchstabActive z₁ U z₃ r, ∑ p ∈ P_of d, ∑ m ∈ siftSet (X / (d * p)) p, Δ (d * p * m) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hstep1
  -- Partition `P_of d` into `< U`, `[U, z₃]`, and `> z₃`, and push via exact bijection `(d, p) ↦ d * p`
  have hbiUnion_eq : ∀ (cond : ℕ → ℕ → Prop) [∀ d, DecidablePred (cond d)],
      (∑ d ∈ buchstabActive z₁ U z₃ r,
        ∑ p ∈ (P_of d).filter (fun p => cond d p), ∑ m ∈ siftSet (X / (d * p)) p, Δ (d * p * m)) =
      ∑ n ∈ (buchstabActive z₁ U z₃ r).biUnion (fun d => ((P_of d).filter (fun p => cond d p)).image (fun p => d * p)),
        ∑ m ∈ siftSet (X / n) n.minFac, Δ (n * m) := by
    intro cond _
    have hsig : (∑ d ∈ buchstabActive z₁ U z₃ r,
        ∑ p ∈ (P_of d).filter (fun p => cond d p), ∑ m ∈ siftSet (X / (d * p)) p, Δ (d * p * m)) =
        ∑ dp ∈ (buchstabActive z₁ U z₃ r).sigma (fun d => (P_of d).filter (fun p => cond d p)),
          ∑ m ∈ siftSet (X / (dp.1 * dp.2)) dp.2, Δ (dp.1 * dp.2 * m) :=
      Finset.sum_sigma' _ _ (fun d p => ∑ m ∈ siftSet (X / (d * p)) p, Δ (d * p * m))
    rw [hsig]
    have hinj : Set.InjOn (fun dp : Σ _ : ℕ, ℕ => dp.1 * dp.2)
        (↑((buchstabActive z₁ U z₃ r).sigma (fun d => (P_of d).filter (fun p => cond d p))) : Set (Σ _ : ℕ, ℕ)) := by
      intro dp₁ h1 dp₂ h2 heq
      dsimp only at heq
      rcases Finset.mem_sigma.mp h1 with ⟨hd1, hp1⟩
      rcases Finset.mem_sigma.mp h2 with ⟨hd2, hp2⟩
      have hm1 := minFac_mul_eq_of_buchstab hz₁ hU hd1 (Finset.mem_filter.mp hp1).1
      have hm2 := minFac_mul_eq_of_buchstab hz₁ hU hd2 (Finset.mem_filter.mp hp2).1
      have hsnd : dp₁.2 = dp₂.2 := by rw [← hm1, heq, hm2]
      have hp1_pos : 0 < dp₁.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2.pos
      have hfst : dp₁.1 = dp₂.1 := Nat.eq_of_mul_eq_mul_right hp1_pos (by rw [heq, hsnd])
      cases dp₁; cases dp₂; dsimp only at hfst hsnd; subst hfst hsnd; rfl
    have himg : ((buchstabActive z₁ U z₃ r).sigma (fun d => (P_of d).filter (fun p => cond d p))).image
          (fun dp => dp.1 * dp.2) =
        (buchstabActive z₁ U z₃ r).biUnion (fun d => ((P_of d).filter (fun p => cond d p)).image (fun p => d * p)) := by
      ext n; simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_biUnion, Sigma.exists]
      constructor
      · rintro ⟨d, p, ⟨hd, hp⟩, rfl⟩; exact ⟨d, hd, p, hp, rfl⟩
      · rintro ⟨d, hd, p, hp, rfl⟩; exact ⟨d, p, ⟨hd, hp⟩, rfl⟩
    rw [← himg, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun dp hdp => ?_
    rcases Finset.mem_sigma.mp hdp with ⟨hd, hp⟩
    rw [minFac_mul_eq_of_buchstab hz₁ hU hd (Finset.mem_filter.mp hp).1]
  have hpart : ∀ d ∈ buchstabActive z₁ U z₃ r,
      (∑ p ∈ P_of d, ∑ m ∈ siftSet (X / (d * p)) p, Δ (d * p * m)) =
      (∑ p ∈ (P_of d).filter (fun p => d * p < U), ∑ m ∈ siftSet (X / (d * p)) p, Δ (d * p * m)) +
      (∑ p ∈ (P_of d).filter (fun p => U ≤ d * p ∧ d * p ≤ z₃), ∑ m ∈ siftSet (X / (d * p)) p, Δ (d * p * m)) +
      (∑ p ∈ (P_of d).filter (fun p => z₃ < d * p), ∑ m ∈ siftSet (X / (d * p)) p, Δ (d * p * m)) := by
    intro d _
    have h1 := (Finset.sum_filter_add_sum_filter_not (P_of d) (fun p => d * p < U)
      (fun p => ∑ m ∈ siftSet (X / (d * p)) p, Δ (d * p * m))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not ((P_of d).filter (fun p => ¬ d * p < U))
      (fun p => d * p ≤ z₃) (fun p => ∑ m ∈ siftSet (X / (d * p)) p, Δ (d * p * m))).symm
    have hf1 : ((P_of d).filter (fun p => ¬ d * p < U)).filter (fun p => d * p ≤ z₃) =
        (P_of d).filter (fun p => U ≤ d * p ∧ d * p ≤ z₃) := by
      ext p; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hp, h1⟩, h2⟩; exact ⟨hp, by omega, h2⟩
      · rintro ⟨hp, h1, h2⟩; exact ⟨⟨hp, by omega⟩, h2⟩
    have hf2 : ((P_of d).filter (fun p => ¬ d * p < U)).filter (fun p => ¬ d * p ≤ z₃) =
        (P_of d).filter (fun p => z₃ < d * p) := by
      ext p; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hp, _⟩, hgt⟩; exact ⟨hp, by omega⟩
      · rintro ⟨hp, hgt⟩; exact ⟨⟨hp, by omega⟩, by omega⟩
    rw [hf1, hf2] at h2
    linarith
  have hact_thr : (∑ n ∈ buchstabActive z₁ U z₃ (r + 1), ∑ m ∈ siftSet (X / n) (buchstabThr z₃ n), Δ (n * m)) =
      ∑ n ∈ buchstabActive z₁ U z₃ (r + 1), ∑ m ∈ siftSet (X / n) n.minFac, Δ (n * m) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnp := buchstabActive_props hz₁ hU (r + 1) n hn
    have hne1 : n ≠ 1 := by intro h; subst h; simp at hnp
    unfold buchstabThr; rw [ite_eq_right hne1]
  have hsum_part : (∑ d ∈ buchstabActive z₁ U z₃ r, ∑ p ∈ P_of d, ∑ m ∈ siftSet (X / (d * p)) p, Δ (d * p * m)) =
      (∑ d ∈ buchstabActive z₁ U z₃ (r + 1), ∑ m ∈ siftSet (X / d) (buchstabThr z₃ d), Δ (d * m)) +
      (∑ d ∈ buchstabTypeII z₁ U z₃ r, ∑ m ∈ siftSet (X / d) d.minFac, Δ (d * m)) +
      (∑ d ∈ buchstabCornerAt z₁ U z₃ r, ∑ m ∈ siftSet (X / d) d.minFac, Δ (d * m)) := by
    rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, Finset.sum_add_distrib, hact_thr]
    have h1 := hbiUnion_eq (fun d p => d * p < U)
    have h2 := hbiUnion_eq (fun d p => U ≤ d * p ∧ d * p ≤ z₃)
    have h3 := hbiUnion_eq (fun d p => z₃ < d * p)
    have hr1 : (buchstabActive z₁ U z₃ r).biUnion (fun d => ((P_of d).filter (fun p => d * p < U)).image (fun p => d * p)) =
        buchstabActive z₁ U z₃ (r + 1) := by ext n; simp [buchstabActive, P_of]
    have hr2 : (buchstabActive z₁ U z₃ r).biUnion (fun d => ((P_of d).filter (fun p => U ≤ d * p ∧ d * p ≤ z₃)).image (fun p => d * p)) =
        buchstabTypeII z₁ U z₃ r := by ext n; simp [buchstabTypeII, P_of]
    have hr3 : (buchstabActive z₁ U z₃ r).biUnion (fun d => ((P_of d).filter (fun p => z₃ < d * p)).image (fun p => d * p)) =
        buchstabCornerAt z₁ U z₃ r := by ext n; simp [buchstabCornerAt, P_of]
    have h1' : (∑ d ∈ buchstabActive z₁ U z₃ r, ∑ p ∈ (P_of d).filter (fun p => d * p < U),
          ∑ m ∈ siftSet (X / (d * p)) p, Δ (d * p * m)) =
        ∑ n ∈ buchstabActive z₁ U z₃ (r + 1), ∑ m ∈ siftSet (X / n) n.minFac, Δ (n * m) :=
      h1.trans (Finset.sum_congr hr1 fun _ _ => rfl)
    have h2' : (∑ d ∈ buchstabActive z₁ U z₃ r, ∑ p ∈ (P_of d).filter (fun p => U ≤ d * p ∧ d * p ≤ z₃),
          ∑ m ∈ siftSet (X / (d * p)) p, Δ (d * p * m)) =
        ∑ n ∈ buchstabTypeII z₁ U z₃ r, ∑ m ∈ siftSet (X / n) n.minFac, Δ (n * m) :=
      h2.trans (Finset.sum_congr hr2 fun _ _ => rfl)
    have h3' : (∑ d ∈ buchstabActive z₁ U z₃ r, ∑ p ∈ (P_of d).filter (fun p => z₃ < d * p),
          ∑ m ∈ siftSet (X / (d * p)) p, Δ (d * p * m)) =
        ∑ n ∈ buchstabCornerAt z₁ U z₃ r, ∑ m ∈ siftSet (X / n) n.minFac, Δ (n * m) :=
      h3.trans (Finset.sum_congr hr3 fun _ _ => rfl)
    rw [h1', h2', h3']
  linarith

/-- Full iterated Buchstab tree identity of depth `R` (`U ≤ z₁ ^ R`, `U ^ 3 ≤ z₃ ^ 2`). -/
theorem iterated_buchstab_identity {X z₁ U z₃ R : ℕ}
    (hz₁ : 3 ≤ z₁) (hU : 2 ≤ U) (hUz3 : U ≤ z₃) (hz1_le_z3 : z₁ ≤ z₃) (hz3_le_X : z₃ ≤ X)
    (hR2 : 2 ≤ R) (hpow : U ≤ z₁ ^ R) (hU3 : U ^ 3 ≤ z₃ ^ 2)
    (Δ : ℕ → ℝ) (hΔ_small : ∀ n ≤ U * z₃, Δ n = 0) :
    (∑ n ∈ siftSet X z₃, Δ n) =
      (∑ r ∈ Finset.range R, (-1 : ℝ) ^ r *
        ∑ d ∈ buchstabActive z₁ U z₃ r, ∑ m ∈ siftSet (X / d) z₁, Δ (d * m)) -
      (∑ r ∈ Finset.range R, (-1 : ℝ) ^ r *
        ∑ d ∈ buchstabTypeII z₁ U z₃ r, ∑ m ∈ siftSet (X / d) d.minFac, Δ (d * m)) +
      (∑ d ∈ buchstabCornerAt z₁ U z₃ 1, ∑ m ∈ siftSet (X / d) d.minFac, Δ (d * m)) := by
  let A : ℕ → ℝ := fun r =>
    ∑ d ∈ buchstabActive z₁ U z₃ r, ∑ m ∈ siftSet (X / d) (buchstabThr z₃ d), Δ (d * m)
  let B : ℕ → ℝ := fun r =>
    ∑ d ∈ buchstabActive z₁ U z₃ r, ∑ m ∈ siftSet (X / d) z₁, Δ (d * m)
  let T : ℕ → ℝ := fun r =>
    ∑ d ∈ buchstabTypeII z₁ U z₃ r, ∑ m ∈ siftSet (X / d) d.minFac, Δ (d * m)
  let C : ℕ → ℝ := fun r =>
    ∑ d ∈ buchstabCornerAt z₁ U z₃ r, ∑ m ∈ siftSet (X / d) d.minFac, Δ (d * m)
  have hrec : ∀ k : ℕ, A 0 =
      (∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * (B r - T r - C r)) + (-1 : ℝ) ^ k * A k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hst : A k = B k - A (k + 1) - T k - C k :=
        buchstab_level_step hz₁ hU hUz3 hz1_le_z3 hz3_le_X Δ hΔ_small
      rw [hst, pow_succ]; ring
  have hA0 : A 0 = ∑ n ∈ siftSet X z₃, Δ n := by
    dsimp only [A, buchstabActive, buchstabThr]
    simp only [Finset.sum_singleton, ite_true, Nat.div_one, one_mul]
  have hAR : A R = 0 := by
    dsimp only [A]; rw [buchstabActive_empty_of_pow_ge hz₁ hU hpow, Finset.sum_empty]
  have hC_sum : (∑ r ∈ Finset.range R, (-1 : ℝ) ^ r * C r) = -C 1 := by
    rw [Finset.sum_eq_single 1]
    · norm_num
    · intro r _ hr1
      have hem := buchstabCornerAt_empty_of_ne_one hz₁ hU hUz3 hU3 hr1
      dsimp only [C]; rw [hem, Finset.sum_empty, mul_zero]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  have hR := hrec R
  rw [hA0, hAR, mul_zero, add_zero] at hR
  have hsplit : (∑ r ∈ Finset.range R, (-1 : ℝ) ^ r * (B r - T r - C r)) =
      (∑ r ∈ Finset.range R, (-1 : ℝ) ^ r * B r) -
      (∑ r ∈ Finset.range R, (-1 : ℝ) ^ r * T r) -
      (∑ r ∈ Finset.range R, (-1 : ℝ) ^ r * C r) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, hC_sum] at hR
  dsimp only [B, T, C] at hR
  linarith

end IteratedBuchstabTree

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
