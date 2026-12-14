import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Hyperbola

namespace LargeBaseDigits
noncomputable section
open Maynard2019PrimesMissingDecimalDigit Finset Filter
open scoped Classical

namespace Sieving

structure Profile where
  radix : ℕ
  large : 16 ≤ radix
  mass : ℕ → ℝ
  pos : ∀ k, 0 < mass k
  weight : ℕ → ℕ → ℝ
  small :
    ∀ {ε C_w : ℝ} (hε : 0 < ε) (hCw : 0 ≤ C_w),
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ (S : Finset ℕ) (α : ℕ → ℝ),
        (∀ d ∈ S, d < radix ^ (k - k / 30000) ∧ |α d| ≤ C_w) →
        |∑ d ∈ S, α d * weight k d| ≤ ε * (mass k / (k : ℝ))
  baseSift :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      let z₀ : ℕ := ⌊((radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2000)⌋₊
      ∀ (D_max : ℕ) (C_w : ℝ) (c_d : ℕ → ℝ),
        0 ≤ C_w →
        (D_max : ℝ) ≤ ((radix ^ k : ℕ) : ℝ) ^ ((576 : ℝ) / 1000) →
        (∀ d ∈ Finset.Icc 1 D_max, |c_d d| ≤ C_w) →
        (∀ d ∈ Finset.Icc 1 D_max, c_d d ≠ 0 → isRough z₀ d) →
        |∑ d ∈ Finset.Icc 1 D_max, c_d d * siftSum (weight k) (radix ^ k) d z₀| ≤
          (1 / (10 : ℝ) ^ 10) * (mass k / (k : ℝ)) * (∑ d ∈ Finset.Icc 1 D_max, |c_d d| / (d : ℝ)) +
            C_w * mass k / (k : ℝ) ^ 3
  diagonal :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ (D_max z : ℕ) (C_w : ℝ) (c_d : ℕ → ℝ),
        0 ≤ C_w →
        (D_max : ℝ) ≤ ((radix ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000) →
        ((radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) →
        (∀ d ∈ Finset.Icc 1 D_max, 0 ≤ c_d d ∧ c_d d ≤ C_w) →
        (∀ d ∈ Finset.Icc 1 D_max, c_d d ≠ 0 → isRough z d) →
        ∑ d ∈ Finset.Icc 1 D_max,
          c_d d * ∑ n ∈ siftSet (radix ^ k) d z, |weight k (d * n)| ≤
          2 * (10 : ℝ) ^ 9 * (mass k / (k : ℝ)) * (∑ d ∈ Finset.Icc 1 D_max, c_d d / (d : ℝ)) +
            2 * C_w * mass k / (k : ℝ) ^ 3
  tripleSift :
    ∀ {ε C_w C_mult C_UV : ℝ} (hε : 0 < ε) (hCw : 1 ≤ C_w) (hCmult : 1 ≤ C_mult) (hCUV : 1 ≤ C_UV),
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ (z L : ℕ) (U_set V_set : Finset ℕ) (α_u β_v : ℕ → ℝ),
        ((radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) →
        z ≤ L →
        ((∀ u ∈ U_set, ((radix ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (u : ℝ) ∧
            (u : ℝ) ≤ ((radix ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
         (∀ u ∈ U_set, ((radix ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ (u : ℝ) ∧
            (u : ℝ) ≤ ((radix ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))) →
        (∀ u ∈ U_set, 1 ≤ u ∧ isRough z u ∧ |α_u u| ≤ C_w) →
        (∀ v ∈ V_set, 1 ≤ v ∧ isRough z v ∧ |β_v v| ≤ C_w) →
        (∀ m : ℕ, m < radix ^ k →
          ∑ v ∈ V_set.filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough L (m / v)), |β_v v| ≤ C_mult) →
        (∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ C_UV →
        (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ C_UV →
        |∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (radix ^ k) (u * v) L).erase 1,
            α_u u * β_v v * weight k (u * v * n)| ≤
          ε * (mass k / (k : ℝ))

theorem harmanWeight_small_d_sum_le (cfg : Profile) {ε C_w : ℝ} (hε : 0 < ε) (hCw : 0 ≤ C_w) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ (S : Finset ℕ) (α : ℕ → ℝ),
        (∀ d ∈ S, d < cfg.radix ^ (k - k / 30000) ∧ |α d| ≤ C_w) →
        |∑ d ∈ S, α d * cfg.weight k d| ≤ ε * (cfg.mass k / (k : ℝ)) :=
  cfg.small hε hCw

theorem brun_harmanWeight_sum_le (cfg : Profile) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      let z₀ : ℕ := ⌊((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2000)⌋₊
      ∀ (D_max : ℕ) (C_w : ℝ) (c_d : ℕ → ℝ),
        0 ≤ C_w →
        (D_max : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((576 : ℝ) / 1000) →
        (∀ d ∈ Finset.Icc 1 D_max, |c_d d| ≤ C_w) →
        (∀ d ∈ Finset.Icc 1 D_max, c_d d ≠ 0 → isRough z₀ d) →
        |∑ d ∈ Finset.Icc 1 D_max, c_d d * siftSum (cfg.weight k) (cfg.radix ^ k) d z₀| ≤
          (1 / (10 : ℝ) ^ 10) * (cfg.mass k / (k : ℝ)) * (∑ d ∈ Finset.Icc 1 D_max, |c_d d| / (d : ℝ)) +
            C_w * cfg.mass k / (k : ℝ) ^ 3 :=
  cfg.baseSift

theorem brun_diag_harmanWeight_le (cfg : Profile) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ (D_max z : ℕ) (C_w : ℝ) (c_d : ℕ → ℝ),
        0 ≤ C_w →
        (D_max : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000) →
        ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) →
        (∀ d ∈ Finset.Icc 1 D_max, 0 ≤ c_d d ∧ c_d d ≤ C_w) →
        (∀ d ∈ Finset.Icc 1 D_max, c_d d ≠ 0 → isRough z d) →
        ∑ d ∈ Finset.Icc 1 D_max,
          c_d d * ∑ n ∈ siftSet (cfg.radix ^ k) d z, |cfg.weight k (d * n)| ≤
          2 * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) * (∑ d ∈ Finset.Icc 1 D_max, c_d d / (d : ℝ)) +
            2 * C_w * cfg.mass k / (k : ℝ) ^ 3 :=
  cfg.diagonal

theorem typeII_uncoupled_siftSet_le (cfg : Profile) {ε C_w C_mult C_UV : ℝ} (hε : 0 < ε) (hCw : 1 ≤ C_w) (hCmult : 1 ≤ C_mult) (hCUV : 1 ≤ C_UV) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ (z L : ℕ) (U_set V_set : Finset ℕ) (α_u β_v : ℕ → ℝ),
        ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) →
        z ≤ L →
        ((∀ u ∈ U_set, ((cfg.radix ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (u : ℝ) ∧
            (u : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
         (∀ u ∈ U_set, ((cfg.radix ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ (u : ℝ) ∧
            (u : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))) →
        (∀ u ∈ U_set, 1 ≤ u ∧ isRough z u ∧ |α_u u| ≤ C_w) →
        (∀ v ∈ V_set, 1 ≤ v ∧ isRough z v ∧ |β_v v| ≤ C_w) →
        (∀ m : ℕ, m < cfg.radix ^ k →
          ∑ v ∈ V_set.filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough L (m / v)), |β_v v| ≤ C_mult) →
        (∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ C_UV →
        (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ C_UV →
        |∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (cfg.radix ^ k) (u * v) L).erase 1,
            α_u u * β_v v * cfg.weight k (u * v * n)| ≤
          ε * (cfg.mass k / (k : ℝ)) :=
  cfg.tripleSift hε hCw hCmult hCUV

noncomputable def bucketEdge (X M j : ℕ) : ℕ :=
  ⌊(X : ℝ) ^ ((j : ℝ) / (M : ℝ))⌋₊

lemma bucketEdge_mono {X M j₁ j₂ : ℕ} (hX : 1 ≤ X) (hM : 1 ≤ M) (hj : j₁ ≤ j₂) :
    bucketEdge X M j₁ ≤ bucketEdge X M j₂ := by
  unfold bucketEdge
  apply Nat.floor_mono
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX)
    (div_le_div_of_nonneg_right (by exact_mod_cast hj) (by positivity))

lemma bucketEdge_zero {X M : ℕ} : bucketEdge X M 0 = 1 := by
  unfold bucketEdge; simp

lemma bucketEdge_self {X M : ℕ} (hM : 1 ≤ M) : bucketEdge X M M = X := by
  unfold bucketEdge
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  rw [div_self hM0, Real.rpow_one, Nat.floor_natCast]

lemma isRough_mul {z a b : ℕ} (ha : isRough z a) (hb : isRough z b) : isRough z (a * b) := by
  intro p hp hdvd
  rcases hp.dvd_mul.mp hdvd with h | h
  · exact ha p hp h
  · exact hb p hp h

lemma siftSet_erase_one_eq_empty_of_ge {Y d L : ℕ} (_hd : 1 ≤ d) (hge : Y ≤ d * L) :
    (siftSet Y d L).erase 1 = ∅ := sift_empty hge

lemma eventually_poly_le_pow10_rpow (cfg : Profile) (C : ℝ) (B : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → C * (k : ℝ) ^ B ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ c := by
  have hq : (1:ℝ) < cfg.radix := by
    exact_mod_cast (show 1 < cfg.radix by have := cfg.large;omega)
  have hp := Real.one_lt_rpow hq hc
  have h : Tendsto (fun k : ℕ => C * ((k:ℝ)^B/((cfg.radix:ℝ)^c)^k)) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_const_div_const_pow_of_one_lt B hp).const_mul C
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨K, fun k hk => ?_⟩
  have hh := hK k hk
  rw [← mul_div_assoc,div_lt_one (by positivity)] at hh
  rw [Nat.cast_pow,scale_power _ (by positivity)]
  exact hh.le

end Sieving

end
end LargeBaseDigits
