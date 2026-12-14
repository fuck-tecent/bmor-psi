import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Shared
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Lattice3
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Characters

/-!
# Hecke L-Series, Euler Product, Logarithmic Derivative, and 3-4-1 Inequality on `Cyc5`

Foundational Dirichlet-series layer on `Re(s) > 1` for Pillar 3:
* Norm-bucketed primary Dirichlet series `hecke_LSeries q χ m k1 k2 s` and absolute convergence
  on `Re(s) > 1`.
* Unique primary factorization in the PID `Cyc5`, Euler product `hecke_euler_product`,
  exponential representation `hecke_LSeries = exp ∘ hecke_logSum`, and non-vanishing on `Re(s) > 1`.
* Logarithmic derivative `-(L'/L) = hecke_vonMangoldtSeries` and the 3-4-1 trigonometric inequality
  `hecke_three_four_one`.
* Character lifting `hecke_liftChar` across moduli with exact Euler-factor ratio.
* Nonnegativity of Taylor derivatives at `s = 2` for 2-factor and 4-factor real quadratic products
  (used by `Cyc5Siegel.lean`).
-/

namespace Cyc5Mitsui

open Complex Real Finset

/-! ### Section 1: Norm-Bucketed Primary Coefficients and `hecke_LSeries` -/

lemma hecke_isPrimary_one : IsPrimary (1 : Cyc5) := by
  refine ⟨one_ne_zero, ?_, ?_, ?_⟩
  · simp
  · simp only [map_one, norm_one, mul_one]
    have h := phi_gt_one
    nlinarith
  · have harg : arg2Pi (emb1 (1 : Cyc5)) = 0 := by
      rw [map_one]
      unfold arg2Pi
      simp [Complex.arg_one]
    rw [harg]
    positivity

/-- All primary elements of `Cyc5` with algebraic norm equal to `n`. -/
noncomputable def hecke_normSlice (n : ℕ) : Finset Cyc5 := by
  classical
  exact (cPrimaryBall n).filter (fun x => cyc5Norm x = n)

lemma mem_hecke_normSlice {n : ℕ} {x : Cyc5} :
    x ∈ hecke_normSlice n ↔ IsPrimary x ∧ cyc5Norm x = n := by
  classical
  simp only [hecke_normSlice, Finset.mem_filter, mem_cPrimaryBall]
  exact ⟨fun ⟨⟨hp, _⟩, h⟩ => ⟨hp, h⟩, fun ⟨hp, h⟩ => ⟨⟨hp, h.le⟩, h⟩⟩

lemma hecke_normSlice_zero : hecke_normSlice 0 = ∅ := by
  ext x
  simp only [mem_hecke_normSlice, Finset.notMem_empty, iff_false]
  rintro ⟨hp, h0⟩
  exact hp.1 ((cyc5Norm_eq_zero_iff x).mp h0)

lemma hecke_normSlice_one : hecke_normSlice 1 = {1} := by
  ext x
  simp only [mem_hecke_normSlice, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h1⟩
    have hu : IsUnit x := (isUnit_iff_cyc5Norm_eq_one x).mpr h1
    have hass : Associated (1 : Cyc5) x := ⟨hu.unit, by rw [one_mul, hu.unit_spec]⟩
    have huniq := toPrimary_eq_of_associated hass
    rw [toPrimary_eq_self hecke_isPrimary_one, toPrimary_eq_self hp] at huniq
    exact huniq.symm
  · rintro rfl
    exact ⟨hecke_isPrimary_one, cyc5Norm_one⟩

lemma hecke_sum_cPrimaryBall_eq_sum_normSlice {E : Type*} [AddCommMonoid E]
    (N : ℕ) (f : Cyc5 → E) :
    ∑ x ∈ cPrimaryBall N, f x = ∑ n ∈ Finset.Icc 1 N, ∑ x ∈ hecke_normSlice n, f x := by
  classical
  rw [← Finset.sum_biUnion]
  · congr 1
    ext x
    simp only [mem_cPrimaryBall, Finset.mem_biUnion, Finset.mem_Icc, mem_hecke_normSlice]
    constructor
    · rintro ⟨hp, hle⟩
      exact ⟨cyc5Norm x, ⟨cyc5Norm_pos hp.1, hle⟩, hp, rfl⟩
    · rintro ⟨n, ⟨_, hle⟩, hp, rfl⟩
      exact ⟨hp, hle⟩
  · intro m _ n _ hmn
    show Disjoint (hecke_normSlice m) (hecke_normSlice n)
    rw [Finset.disjoint_left]
    intro x hxm hxn
    rw [mem_hecke_normSlice] at hxm hxn
    exact hmn (hxm.2.symm.trans hxn.2)

lemma hecke_card_cPrimaryBall_eq_sum_normSlice (N : ℕ) :
    (cPrimaryBall N).card = ∑ n ∈ Finset.Icc 1 N, (hecke_normSlice n).card := by
  simpa using hecke_sum_cPrimaryBall_eq_sum_normSlice N (fun _ => (1 : ℕ))

/-- Dirichlet coefficient `a_n(χ, m, k1, k2) = ∑_{x primary, N(x) = n} ψ(x)`. -/
noncomputable def hecke_coeff (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) (n : ℕ) : ℂ :=
  ∑ x ∈ hecke_normSlice n, hecke_grossen q χ m k1 k2 x

lemma hecke_coeff_zero (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) :
    hecke_coeff q χ m k1 k2 0 = 0 := by
  simp [hecke_coeff, hecke_normSlice_zero]

lemma hecke_coeff_one (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) :
    hecke_coeff q χ m k1 k2 1 = 1 := by
  simp [hecke_coeff, hecke_normSlice_one]

lemma hecke_norm_coeff_le_card (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (n : ℕ) :
    ‖hecke_coeff q χ m k1 k2 n‖ ≤ ((hecke_normSlice n).card : ℝ) := by
  unfold hecke_coeff
  calc ‖∑ x ∈ hecke_normSlice n, hecke_grossen q χ m k1 k2 x‖
      ≤ ∑ x ∈ hecke_normSlice n, ‖hecke_grossen q χ m k1 k2 x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ hecke_normSlice n, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => hecke_grossen_norm_le_one q χ m k1 k2 x
    _ = ((hecke_normSlice n).card : ℝ) := by simp

lemma hecke_sum_coeff_eq_sum_cPrimaryBall (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, hecke_coeff q χ m k1 k2 n =
      ∑ x ∈ cPrimaryBall N, hecke_grossen q χ m k1 k2 x :=
  (hecke_sum_cPrimaryBall_eq_sum_normSlice N (hecke_grossen q χ m k1 k2)).symm

/-- Absolute convergence of `∑ n, #(hecke_normSlice n) * n^(-σ)` for `σ > 1`. -/
lemma hecke_summable_normSlice_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-σ)) := by
  obtain ⟨C, hC, hball⟩ := card_cPrimaryBall_le
  have hnonneg : ∀ n : ℕ, 0 ≤ ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-σ) :=
    fun n => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hgeo_r : (2 : ℝ) ^ (1 - σ) < 1 := by
    have hlt : 1 - σ < 0 := by linarith
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
  have hgeo_nn : 0 ≤ (2 : ℝ) ^ (1 - σ) := by positivity
  -- Bound every finite sum up to 2^K by 2 * C / (1 - 2^(1 - σ))
  have hbound : ∀ K : ℕ,
      ∑ n ∈ Finset.range (2 ^ K), ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-σ) ≤
        2 * C / (1 - (2 : ℝ) ^ (1 - σ)) := by
    intro K
    have hdyadic : ∀ k : ℕ,
        ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-σ) ≤
          2 * C * ((2 : ℝ) ^ (1 - σ)) ^ k := by
      intro k
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hle_term : ∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-σ) ≤
            ((hecke_normSlice n).card : ℝ) * ((2 : ℝ) ^ k) ^ (-σ) := by
        intro n hn
        have hlo : 2 ^ k ≤ n := (Finset.mem_Ico.mp hn).1
        have hloR : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hlo
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos h2k_pos hloR (by linarith)) (Nat.cast_nonneg _)
      have hsub : Finset.Ico (2 ^ k) (2 ^ (k + 1)) ⊆ Finset.Icc 1 (2 ^ (k + 1)) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        rw [Finset.mem_Icc]
        exact ⟨Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hn.1), hn.2.le⟩
      calc ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-σ)
          ≤ ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
              ((hecke_normSlice n).card : ℝ) * ((2 : ℝ) ^ k) ^ (-σ) :=
            Finset.sum_le_sum hle_term
        _ = (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ((hecke_normSlice n).card : ℝ)) *
              ((2 : ℝ) ^ k) ^ (-σ) := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ n ∈ Finset.Icc 1 (2 ^ (k + 1)), ((hecke_normSlice n).card : ℝ)) *
              ((2 : ℝ) ^ k) ^ (-σ) :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _)
              (Real.rpow_nonneg h2k_pos.le _)
        _ = ((cPrimaryBall (2 ^ (k + 1))).card : ℝ) * ((2 : ℝ) ^ k) ^ (-σ) := by
            rw [hecke_card_cPrimaryBall_eq_sum_normSlice]; push_cast; rfl
        _ ≤ (C * ((2 ^ (k + 1) : ℕ) : ℝ)) * ((2 : ℝ) ^ k) ^ (-σ) :=
            mul_le_mul_of_nonneg_right (hball _) (Real.rpow_nonneg h2k_pos.le _)
        _ = 2 * C * ((2 : ℝ) ^ (1 - σ)) ^ k := by
            have hpow1 : ((2 : ℝ) ^ k) ^ (-σ) = ((2 : ℝ) ^ (-σ)) ^ k := by
              rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((2 : ℝ) ^ (-σ)) k, ← Real.rpow_mul (by norm_num), mul_comm]
            have hpow2 : ((2 : ℝ) ^ (1 - σ)) ^ k = (2 : ℝ) ^ k * ((2 : ℝ) ^ (-σ)) ^ k := by
              rw [← mul_pow]
              congr 1
              rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
            rw [hpow1, hpow2]; push_cast; rw [pow_succ]; ring
    have hsplit : ∀ m : ℕ,
        ∑ n ∈ Finset.range (2 ^ m), ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-σ) =
          ∑ k ∈ Finset.range m,
            ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-σ) := by
      intro m
      induction m with
      | zero => simp [hecke_normSlice_zero]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih, ← Finset.sum_union]
        · congr 1
          ext n
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          have hle : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
          omega
        · rw [Finset.disjoint_left]
          intro n hn1 hn2
          rw [Finset.mem_range] at hn1
          rw [Finset.mem_Ico] at hn2
          omega
    rw [hsplit K]
    calc ∑ k ∈ Finset.range K,
          ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-σ)
        ≤ ∑ k ∈ Finset.range K, (2 * C * ((2 : ℝ) ^ (1 - σ)) ^ k) :=
          Finset.sum_le_sum fun k _ => hdyadic k
      _ = 2 * C * ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (1 - σ)) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * C * (1 - (2 : ℝ) ^ (1 - σ))⁻¹ := by
          gcongr
          rw [geom_sum_eq hgeo_r.ne]
          have hpos : 0 < 1 - (2 : ℝ) ^ (1 - σ) := by linarith
          have hneg : ((2 : ℝ) ^ (1 - σ)) ^ K - 1 = -(1 - ((2 : ℝ) ^ (1 - σ)) ^ K) := by ring
          have hneg2 : (2 : ℝ) ^ (1 - σ) - 1 = -(1 - (2 : ℝ) ^ (1 - σ)) := by ring
          rw [hneg, hneg2, neg_div_neg_eq, div_eq_mul_inv]
          calc (1 - ((2 : ℝ) ^ (1 - σ)) ^ K) * (1 - (2 : ℝ) ^ (1 - σ))⁻¹
              ≤ 1 * (1 - (2 : ℝ) ^ (1 - σ))⁻¹ :=
                mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hgeo_nn K]) (inv_nonneg.mpr hpos.le)
            _ = (1 - (2 : ℝ) ^ (1 - σ))⁻¹ := one_mul _
      _ = 2 * C / (1 - (2 : ℝ) ^ (1 - σ)) := by rw [div_eq_mul_inv]
  refine summable_of_sum_range_le hnonneg (c := 2 * C / (1 - (2 : ℝ) ^ (1 - σ))) fun N => ?_
  have hle : N ≤ 2 ^ N := (Nat.lt_two_pow_self (n := N)).le
  calc ∑ n ∈ Finset.range N, ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-σ)
      ≤ ∑ n ∈ Finset.range (2 ^ N), ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-σ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun _ _ _ => hnonneg _
    _ ≤ 2 * C / (1 - (2 : ℝ) ^ (1 - σ)) := hbound N

/-- Helper: `∑ n, #(hecke_normSlice n) * (log n)^k * n^(-σ)` is summable for any `k : ℕ`, `σ > 1`. -/
lemma hecke_summable_normSlice_log_pow_rpow {σ : ℝ} (hσ : 1 < σ) (k : ℕ) :
    Summable (fun n : ℕ => ((hecke_normSlice n).card : ℝ) * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-σ)) := by
  let δ : ℝ := (σ - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hσ' : 1 < σ - δ := by dsimp [δ]; linarith
  have hbase := hecke_summable_normSlice_rpow hσ'
  -- For all n ≥ 1, (log n)^k ≤ (k / δ)^k * n^δ (via log(n^(δ/k)) ≤ n^(δ/k))
  let B : ℝ := ((k : ℝ) / δ) ^ k
  have hB : 0 ≤ B := by positivity
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (Real.log_natCast_nonneg n) k)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (fun n => ?_) (hbase.mul_left B)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hecke_normSlice_zero]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog_le : (Real.log (n : ℝ)) ^ k ≤ B * (n : ℝ) ^ δ := by
      cases k with
      | zero =>
        simp only [pow_zero, B, one_mul]
        exact Real.one_le_rpow (by exact_mod_cast hn) hδ.le
      | succ k' =>
        have hkpos : (0 : ℝ) < (k' + 1 : ℝ) := by positivity
        have hstep : Real.log (n : ℝ) ≤ ((k' + 1 : ℝ) / δ) * (n : ℝ) ^ (δ / (k' + 1 : ℝ)) := by
          have h1 : (δ / (k' + 1 : ℝ)) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (δ / (k' + 1 : ℝ)) := by
            have hle := Real.add_one_le_exp ((δ / (k' + 1 : ℝ)) * Real.log (n : ℝ))
            have hexp : Real.exp ((δ / (k' + 1 : ℝ)) * Real.log (n : ℝ)) =
                (n : ℝ) ^ (δ / (k' + 1 : ℝ)) := by
              rw [Real.rpow_def_of_pos hn_pos, mul_comm]
            linarith
          have hpos : 0 < δ / (k' + 1 : ℝ) := div_pos hδ hkpos
          have h2 := (le_div_iff₀' hpos).mpr h1
          calc Real.log (n : ℝ) ≤ (n : ℝ) ^ (δ / (k' + 1 : ℝ)) / (δ / (k' + 1 : ℝ)) := h2
            _ = ((k' + 1 : ℝ) / δ) * (n : ℝ) ^ (δ / (k' + 1 : ℝ)) := by field_simp
        have hpow := pow_le_pow_left₀ (Real.log_natCast_nonneg n) hstep (k' + 1)
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le] at hpow
        have hmul : δ / (k' + 1 : ℝ) * ((k' + 1 : ℕ) : ℝ) = δ := by
          push_cast; field_simp
        rw [hmul] at hpow
        simpa [B] using hpow
    have hrpow : (n : ℝ) ^ δ * (n : ℝ) ^ (-σ) = (n : ℝ) ^ (-(σ - δ)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc ((hecke_normSlice n).card : ℝ) * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-σ)
        ≤ ((hecke_normSlice n).card : ℝ) * (B * (n : ℝ) ^ δ) * (n : ℝ) ^ (-σ) := by gcongr
      _ = B * (((hecke_normSlice n).card : ℝ) * ((n : ℝ) ^ δ * (n : ℝ) ^ (-σ))) := by ring
      _ = B * (((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-(σ - δ))) := by rw [hrpow]

/-- Dirichlet series of the 3-parameter Hecke Grossencharakter `hecke_grossen q χ m k1 k2`. -/
noncomputable def hecke_LSeries (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, hecke_coeff q χ m k1 k2 n * (n : ℂ) ^ (-s)

lemma hecke_norm_natCast_cpow (n : ℕ) (hn : 0 < n) (s : ℂ) :
    ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]

lemma hecke_LSeries_summable (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => hecke_coeff q χ m k1 k2 n * (n : ℂ) ^ (-s)) := by
  refine Summable.of_norm_bounded (hecke_summable_normSlice_rpow hs) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hecke_coeff_zero, hecke_normSlice_zero]
  · rw [norm_mul, hecke_norm_natCast_cpow n hn s]
    exact mul_le_mul_of_nonneg_right (hecke_norm_coeff_le_card q χ m k1 k2 n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma hecke_LSeries_tendsto_partial (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    Filter.Tendsto
      (fun N : ℕ => ∑ x ∈ cPrimaryBall N,
        hecke_grossen q χ m k1 k2 x * (cyc5Norm x : ℂ) ^ (-s))
      Filter.atTop (nhds (hecke_LSeries q χ m k1 k2 s)) := by
  have hsum := (hecke_LSeries_summable q χ m k1 k2 hs).hasSum.tendsto_sum_nat
  have hshift := hsum.comp (Filter.tendsto_add_atTop_nat 1)
  refine hshift.congr fun N => ?_
  dsimp only [Function.comp_apply]
  rw [hecke_sum_cPrimaryBall_eq_sum_normSlice]
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), hecke_coeff_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold hecke_coeff
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(mem_hecke_normSlice.mp hx).2]

private lemma hecke_dirichlet_hasDerivAt {a : ℕ → ℂ} {u : ℕ → ℝ} {s : ℂ} {σ₀ : ℝ}
    (ha0 : a 0 = 0) (hσ₀ : σ₀ < s.re) (hu : Summable u)
    (hsum : Summable (fun n : ℕ => a n * (n : ℂ) ^ (-s)))
    (hu0 : 0 ≤ u 0)
    (hbound : ∀ n : ℕ, 1 ≤ n → Real.log (n : ℝ) * ‖a n‖ * (n : ℝ) ^ (-σ₀) ≤ u n) :
    HasDerivAt (fun z : ℂ => ∑' n : ℕ, a n * (n : ℂ) ^ (-z))
      (∑' n : ℕ, -(Real.log (n : ℝ) : ℂ) * a n * (n : ℂ) ^ (-s)) s := by
  have hs_in : s ∈ {z : ℂ | σ₀ < z.re} := hσ₀
  have hopen : IsOpen {z : ℂ | σ₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hprec : IsPreconnected {z : ℂ | σ₀ < z.re} := (convex_halfSpace_re_gt σ₀).isPreconnected
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n z => a n * (n : ℂ) ^ (-z))
    (g' := fun n z => -(Real.log (n : ℝ) : ℂ) * a n * (n : ℂ) ^ (-z))
    hu hopen hprec ?_ ?_ hs_in hsum hs_in
  · intro n z _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [ha0, zero_mul, Nat.cast_zero, Real.log_zero, Complex.ofReal_zero, neg_zero]
      exact hasDerivAt_const z (0 : ℂ)
    · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hcpow : HasDerivAt (fun w : ℂ => (n : ℂ) ^ (-w))
          ((n : ℂ) ^ (-z) * Complex.log (n : ℂ) * (-1)) z :=
        (hasDerivAt_neg z).const_cpow (Or.inl hn0)
      have hmul := hcpow.const_mul (a n)
      have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
      rw [hlog] at hmul
      refine hmul.congr_deriv ?_
      ring
  · intro n z hz
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [ha0] using hu0
    · have hz_re : σ₀ < z.re := hz
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_natCast_nonneg n), hecke_norm_natCast_cpow n hn z]
      have hrpow_le : (n : ℝ) ^ (-z.re) ≤ (n : ℝ) ^ (-σ₀) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
      calc Real.log (n : ℝ) * ‖a n‖ * (n : ℝ) ^ (-z.re)
          ≤ Real.log (n : ℝ) * ‖a n‖ * (n : ℝ) ^ (-σ₀) :=
            mul_le_mul_of_nonneg_left hrpow_le
              (mul_nonneg (Real.log_natCast_nonneg n) (norm_nonneg _))
        _ ≤ u n := hbound n hn

private lemma hecke_sum_add_tsum_compl {α E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : α → E} (hf : Summable f) (F : Finset α) :
    (∑ x ∈ F, f x) + (∑' x : ((F : Set α)ᶜ : Set α), f x.1) = ∑' x, f x := by
  have h := (hf.subtype (· ∈ (F : Set α))).tsum_add_tsum_compl (hf.subtype (· ∈ (F : Set α)ᶜ))
  rw [← h]
  congr 1
  rw [tsum_fintype]
  exact (Finset.sum_coe_sort F f).symm

lemma hecke_LSeries_hasDerivAt (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (hecke_LSeries q χ m k1 k2)
      (∑' n : ℕ, -(Real.log (n : ℝ) : ℂ) * hecke_coeff q χ m k1 k2 n * (n : ℂ) ^ (-s)) s := by
  let σ₀ : ℝ := (1 + s.re) / 2
  have hσ₀ : 1 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_lt : σ₀ < s.re := by dsimp [σ₀]; linarith
  exact hecke_dirichlet_hasDerivAt (hecke_coeff_zero q χ m k1 k2) hσ₀_lt
    (hecke_summable_normSlice_log_pow_rpow hσ₀ 1) (hecke_LSeries_summable q χ m k1 k2 hs)
    (by simp [hecke_normSlice_zero]) (fun n hn => by
      rw [pow_one]
      have h1 := hecke_norm_coeff_le_card q χ m k1 k2 n
      have h2 := Real.log_natCast_nonneg n
      have h3 := Real.rpow_nonneg (Nat.cast_nonneg n) (-σ₀)
      calc Real.log (n : ℝ) * ‖hecke_coeff q χ m k1 k2 n‖ * (n : ℝ) ^ (-σ₀)
          ≤ Real.log (n : ℝ) * ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-σ₀) := by gcongr
        _ = ((hecke_normSlice n).card : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-σ₀) := by ring)

lemma hecke_LSeries_differentiableOn (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) :
    DifferentiableOn ℂ (hecke_LSeries q χ m k1 k2) {s : ℂ | 1 < s.re} :=
  fun _ hs => (hecke_LSeries_hasDerivAt q χ m k1 k2 hs).differentiableAt.differentiableWithinAt

/-! ### Section 2: Unique Primary Factorization, Euler Product, and `exp ∘ hecke_logSum` -/

lemma hecke_toPrimary_mul_assoc (x y : Cyc5) :
    Associated (toPrimary (x * y)) (x * y) := by
  by_cases h : x * y = 0
  · rw [h, toPrimary_zero]
  · exact (toPrimary_associated h).symm

lemma hecke_toPrimary_mul_left (x y : Cyc5) :
    toPrimary (toPrimary x * y) = toPrimary (x * y) := by
  by_cases hx : x = 0
  · subst hx; simp [toPrimary_zero]
  · exact toPrimary_eq_of_associated ((toPrimary_associated hx).symm.mul_right y)

lemma hecke_toPrimary_mul_right (x y : Cyc5) :
    toPrimary (x * toPrimary y) = toPrimary (x * y) := by
  by_cases hy : y = 0
  · subst hy; simp [toPrimary_zero]
  · exact toPrimary_eq_of_associated ((toPrimary_associated hy).symm.mul_left x)

lemma hecke_cLambda_prime_pow {p : Cyc5} (hp : Prime p) {k : ℕ} (hk : 1 ≤ k) :
    cLambda (toPrimary (p ^ k)) = Real.log (cyc5Norm p : ℝ) := by
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  rw [cLambda_of_associated (toPrimary_associated hne).symm]
  classical
  have hex : ∃ q : Cyc5, ∃ m : ℕ, Prime q ∧ 1 ≤ m ∧ Associated (p ^ k) (q ^ m) :=
    ⟨p, k, hp, hk, Associated.refl _⟩
  unfold cLambda
  rw [dif_pos hex]
  obtain ⟨m, hq, hm, hass⟩ := Classical.choose_spec hex
  have hdvd : Classical.choose hex ∣ p :=
    hq.dvd_of_dvd_pow ((dvd_pow_self _ (by omega : m ≠ 0)).trans hass.symm.dvd)
  obtain ⟨c, hc⟩ := hdvd
  rcases hp.irreducible.isUnit_or_isUnit hc with hu | hu
  · exact absurd hu hq.not_isUnit
  · have hqp : Associated (Classical.choose hex) p :=
      ⟨hu.unit, by rw [hu.unit_spec]; exact hc.symm⟩
    rw [cyc5Norm_of_associated hqp]

lemma hecke_prime_pow_unique {p₁ p₂ : Cyc5} (hp₁ : IsPrimary p₁) (hpr₁ : Prime p₁)
    (hp₂ : IsPrimary p₂) (hpr₂ : Prime p₂) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (heq : toPrimary (p₁ ^ k₁) = toPrimary (p₂ ^ k₂)) :
    p₁ = p₂ ∧ k₁ = k₂ := by
  have hass : Associated (p₁ ^ k₁) (p₂ ^ k₂) :=
    (toPrimary_associated (pow_ne_zero k₁ hpr₁.ne_zero)).trans
      (heq ▸ (toPrimary_associated (pow_ne_zero k₂ hpr₂.ne_zero)).symm)
  have hdvd : p₁ ∣ p₂ :=
    hpr₁.dvd_of_dvd_pow ((dvd_pow_self _ (by omega : k₁ ≠ 0)).trans hass.dvd)
  obtain ⟨c, hc⟩ := hdvd
  rcases hpr₂.irreducible.isUnit_or_isUnit hc with hu | hu
  · exact absurd hu hpr₁.not_isUnit
  · have hp_ass : Associated p₁ p₂ := ⟨hu.unit, by rw [hu.unit_spec]; exact hc.symm⟩
    have hp_eq : p₁ = p₂ := by
      have h := toPrimary_eq_of_associated hp_ass
      rwa [toPrimary_eq_self hp₁, toPrimary_eq_self hp₂] at h
    subst hp_eq
    have hnorm : cyc5Norm p₁ ^ k₁ = cyc5Norm p₁ ^ k₂ := by
      rw [← cyc5Norm_pow, ← cyc5Norm_pow]
      exact cyc5Norm_of_associated hass
    have h5 := five_le_cyc5Norm_of_prime hpr₁
    have hk_eq : k₁ = k₂ := Nat.pow_right_injective (by omega : 2 ≤ cyc5Norm p₁) hnorm
    exact ⟨rfl, hk_eq⟩

/-- Logarithm Dirichlet coefficient `b_n = ∑_{x primary, N(x)=n} (Λ(x)/log N(x)) ψ(x)`. -/
noncomputable def hecke_logCoeff (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) (n : ℕ) : ℂ :=
  ∑ x ∈ hecke_normSlice n,
    ((cLambda x / Real.log (cyc5Norm x : ℝ) : ℝ) : ℂ) * hecke_grossen q χ m k1 k2 x

/-- Logarithm series `log L(s, ψ) = ∑' n, b_n * n^(-s)` on `Re(s) > 1`. -/
noncomputable def hecke_logSum (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, hecke_logCoeff q χ m k1 k2 n * (n : ℂ) ^ (-s)

/-- von Mangoldt Dirichlet coefficient `Λ_n = ∑_{x primary, N(x)=n} Λ(x) ψ(x)`. -/
noncomputable def hecke_vonMangoldtCoeff (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) (n : ℕ) : ℂ :=
  ∑ x ∈ hecke_normSlice n, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x

/-- von Mangoldt Dirichlet series `-(L'/L)(s, ψ) = ∑' n, Λ_n * n^(-s)` on `Re(s) > 1`. -/
noncomputable def hecke_vonMangoldtSeries (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, hecke_vonMangoldtCoeff q χ m k1 k2 n * (n : ℂ) ^ (-s)

lemma hecke_logCoeff_zero (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) :
    hecke_logCoeff q χ m k1 k2 0 = 0 := by
  simp [hecke_logCoeff, hecke_normSlice_zero]

lemma hecke_logCoeff_one (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) :
    hecke_logCoeff q χ m k1 k2 1 = 0 := by
  simp [hecke_logCoeff, hecke_normSlice_one, cyc5Norm_one]

lemma hecke_vonMangoldtCoeff_zero (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) :
    hecke_vonMangoldtCoeff q χ m k1 k2 0 = 0 := by
  simp [hecke_vonMangoldtCoeff, hecke_normSlice_zero]

lemma hecke_cLambda_div_log_le_one (x : Cyc5) :
    0 ≤ cLambda x / Real.log (cyc5Norm x : ℝ) ∧ cLambda x / Real.log (cyc5Norm x : ℝ) ≤ 1 := by
  by_cases h1 : cyc5Norm x ≤ 1
  · have hlog0 : Real.log (cyc5Norm x : ℝ) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1'
      · simp [h0]
      · simp [h1']
    rw [hlog0, div_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · push Not at h1
    have hlog_pos : 0 < Real.log (cyc5Norm x : ℝ) := Real.log_pos (by exact_mod_cast h1)
    exact ⟨div_nonneg (cLambda_nonneg x) hlog_pos.le,
           (div_le_one hlog_pos).mpr (cLambda_le_log_cyc5Norm x)⟩

lemma hecke_norm_logCoeff_le_card (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (n : ℕ) :
    ‖hecke_logCoeff q χ m k1 k2 n‖ ≤ ((hecke_normSlice n).card : ℝ) := by
  unfold hecke_logCoeff
  calc ‖∑ x ∈ hecke_normSlice n,
          ((cLambda x / Real.log (cyc5Norm x : ℝ) : ℝ) : ℂ) * hecke_grossen q χ m k1 k2 x‖
      ≤ ∑ x ∈ hecke_normSlice n,
          ‖((cLambda x / Real.log (cyc5Norm x : ℝ) : ℝ) : ℂ) * hecke_grossen q χ m k1 k2 x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _x ∈ hecke_normSlice n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hecke_cLambda_div_log_le_one x).1]
        calc (cLambda x / Real.log (cyc5Norm x : ℝ)) * ‖hecke_grossen q χ m k1 k2 x‖
            ≤ 1 * 1 := mul_le_mul (hecke_cLambda_div_log_le_one x).2
              (hecke_grossen_norm_le_one q χ m k1 k2 x) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = ((hecke_normSlice n).card : ℝ) := by simp

lemma hecke_norm_vonMangoldtCoeff_le (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (n : ℕ) :
    ‖hecke_vonMangoldtCoeff q χ m k1 k2 n‖ ≤ ((hecke_normSlice n).card : ℝ) * Real.log (n : ℝ) := by
  unfold hecke_vonMangoldtCoeff
  calc ‖∑ x ∈ hecke_normSlice n, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x‖
      ≤ ∑ x ∈ hecke_normSlice n, ‖(cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _x ∈ hecke_normSlice n, Real.log (n : ℝ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cLambda_nonneg x)]
        have hnx : cyc5Norm x = n := (mem_hecke_normSlice.mp hx).2
        calc cLambda x * ‖hecke_grossen q χ m k1 k2 x‖
            ≤ cLambda x * 1 := mul_le_mul_of_nonneg_left
              (hecke_grossen_norm_le_one q χ m k1 k2 x) (cLambda_nonneg x)
          _ = cLambda x := mul_one _
          _ ≤ Real.log (cyc5Norm x : ℝ) := cLambda_le_log_cyc5Norm x
          _ = Real.log (n : ℝ) := by rw [hnx]
    _ = ((hecke_normSlice n).card : ℝ) * Real.log (n : ℝ) := by simp

lemma hecke_logSum_summable (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => hecke_logCoeff q χ m k1 k2 n * (n : ℂ) ^ (-s)) := by
  refine Summable.of_norm_bounded (hecke_summable_normSlice_rpow hs) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hecke_logCoeff_zero, hecke_normSlice_zero]
  · rw [norm_mul, hecke_norm_natCast_cpow n hn s]
    exact mul_le_mul_of_nonneg_right (hecke_norm_logCoeff_le_card q χ m k1 k2 n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma hecke_vonMangoldtSeries_summable (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => hecke_vonMangoldtCoeff q χ m k1 k2 n * (n : ℂ) ^ (-s)) := by
  refine Summable.of_norm_bounded (hecke_summable_normSlice_log_pow_rpow hs 1) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hecke_vonMangoldtCoeff_zero, hecke_normSlice_zero]
  · rw [norm_mul, hecke_norm_natCast_cpow n hn s, pow_one]
    exact mul_le_mul_of_nonneg_right (hecke_norm_vonMangoldtCoeff_le q χ m k1 k2 n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma hecke_hasDerivAt_logSum (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (hecke_logSum q χ m k1 k2) (-hecke_vonMangoldtSeries q χ m k1 k2 s) s := by
  let σ₀ : ℝ := (1 + s.re) / 2
  have hσ₀ : 1 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_lt : σ₀ < s.re := by dsimp [σ₀]; linarith
  have hderiv_eq : ∀ n : ℕ,
      -(Real.log (n : ℝ) : ℂ) * hecke_logCoeff q χ m k1 k2 n =
        -hecke_vonMangoldtCoeff q χ m k1 k2 n := by
    intro n
    rcases le_or_gt n 1 with hn | hn
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · simp [hecke_logCoeff_zero, hecke_vonMangoldtCoeff_zero]
      · have h1 : cLambda (1 : Cyc5) = 0 := by
          have := cLambda_le_log_cyc5Norm (1 : Cyc5)
          rw [cyc5Norm_one, Nat.cast_one, Real.log_one] at this
          linarith [cLambda_nonneg (1 : Cyc5)]
        simp [hecke_logCoeff_one, hecke_vonMangoldtCoeff, hecke_normSlice_one, h1]
    · unfold hecke_logCoeff hecke_vonMangoldtCoeff
      rw [neg_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have hnx : cyc5Norm x = n := (mem_hecke_normSlice.mp hx).2
      rw [hnx, ← mul_assoc, ← Complex.ofReal_mul,
        mul_div_cancel₀ _ (Real.log_pos (by exact_mod_cast hn)).ne']
  have htsum_eq :
      ∑' n : ℕ, -(Real.log (n : ℝ) : ℂ) * hecke_logCoeff q χ m k1 k2 n * (n : ℂ) ^ (-s) =
        -hecke_vonMangoldtSeries q χ m k1 k2 s := by
    unfold hecke_vonMangoldtSeries
    rw [← tsum_neg]
    congr 1; ext n; rw [hderiv_eq n, neg_mul]
  rw [← htsum_eq]
  exact hecke_dirichlet_hasDerivAt (hecke_logCoeff_zero q χ m k1 k2) hσ₀_lt
    (hecke_summable_normSlice_log_pow_rpow hσ₀ 1) (hecke_logSum_summable q χ m k1 k2 hs)
    (by simp [hecke_normSlice_zero]) (fun n hn => by
      rw [pow_one]
      have h1 := hecke_norm_logCoeff_le_card q χ m k1 k2 n
      have h2 := Real.log_natCast_nonneg n
      have h3 := Real.rpow_nonneg (Nat.cast_nonneg n) (-σ₀)
      calc Real.log (n : ℝ) * ‖hecke_logCoeff q χ m k1 k2 n‖ * (n : ℝ) ^ (-σ₀)
          ≤ Real.log (n : ℝ) * ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-σ₀) := by gcongr
        _ = ((hecke_normSlice n).card : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-σ₀) := by ring)

/-! #### Unique factorization of smooth primary elements for the Euler product -/

lemma hecke_prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → Cyc5} {p : Cyc5}
    (hp : Prime p) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd (isUnit_of_dvd_one h) hp.not_isUnit
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_or_dvd h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hid⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

/-- Set of primary elements whose primary prime divisors all lie in a finite set `S` of primary primes. -/
def hecke_smoothPrimary (S : Finset Cyc5) : Set Cyc5 :=
  {x : Cyc5 | IsPrimary x ∧ ∀ p : Cyc5, IsPrimary p → Prime p → p ∣ x → p ∈ S}

private lemma hecke_factor_smooth {S : Finset Cyc5}
    (hS : ∀ p ∈ S, IsPrimary p ∧ Prime p) :
    ∀ x : Cyc5, x ∈ hecke_smoothPrimary S →
      ∃! e : S → ℕ, x = toPrimary (∏ p : S, p.1 ^ (e p)) := by
  -- Helper: strong induction on cyc5Norm x for existence
  have hex : ∀ N : ℕ, ∀ x : Cyc5, cyc5Norm x ≤ N → x ∈ hecke_smoothPrimary S →
      ∃ e : S → ℕ, x = toPrimary (∏ p : S, p.1 ^ (e p)) := by
    intro N
    induction N with
    | zero =>
      intro x hle hx
      have hpos := cyc5Norm_pos hx.1.1
      omega
    | succ N ih =>
      intro x hle hx
      by_cases hu : IsUnit x
      · refine ⟨fun _ => 0, ?_⟩
        simp only [pow_zero, Finset.prod_const_one]
        have hass : Associated (1 : Cyc5) x := ⟨hu.unit, by rw [one_mul, hu.unit_spec]⟩
        have h := toPrimary_eq_of_associated hass
        rw [toPrimary_eq_self hx.1] at h
        exact h.symm
      · -- Since Cyc5 is a UFD and x is a nonzero non-unit, x has a prime factor p0
        obtain ⟨p0, hp0_irr, hp0_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hx.1.1
        have hp0_prime : Prime p0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp0_irr
        let p : Cyc5 := toPrimary p0
        have hp_prim : IsPrimary p := isPrimary_toPrimary hp0_prime.ne_zero
        have hp_ass : Associated p0 p := toPrimary_associated hp0_prime.ne_zero
        have hp_prime : Prime p := hp_ass.prime hp0_prime
        have hp_dvd : p ∣ x := hp_ass.symm.dvd.trans hp0_dvd
        have hp_mem : p ∈ S := hx.2 p hp_prim hp_prime hp_dvd
        obtain ⟨y0, hy0⟩ := hp_dvd
        have hy0_ne : y0 ≠ 0 := right_ne_zero_of_mul (hy0 ▸ hx.1.1)
        let y : Cyc5 := toPrimary y0
        have hy_prim : IsPrimary y := isPrimary_toPrimary hy0_ne
        have hy_ass : Associated y0 y := toPrimary_associated hy0_ne
        have hy_norm : cyc5Norm y ≤ N := by
          have hnx : cyc5Norm x = cyc5Norm p * cyc5Norm y := by
            rw [hy0, cyc5Norm_mul, cyc5Norm_of_associated hy_ass]
          have hp5 := five_le_cyc5Norm_of_prime hp_prime
          have hy_pos := cyc5Norm_pos hy_prim.1
          nlinarith
        have hy_smooth : y ∈ hecke_smoothPrimary S := by
          refine ⟨hy_prim, fun q hq_prim hq_pr hq_dvd => hx.2 q hq_prim hq_pr ?_⟩
          exact (hq_dvd.trans hy_ass.symm.dvd).trans ⟨p, by rw [mul_comm]; exact hy0⟩
        obtain ⟨e0, he0⟩ := ih y hy_norm hy_smooth
        classical
        let e : S → ℕ := fun r => if r = ⟨p, hp_mem⟩ then e0 r + 1 else e0 r
        refine ⟨e, ?_⟩
        have hprod : (∏ r : S, r.1 ^ (e r)) = p * (∏ r : S, r.1 ^ (e0 r)) := by
          have hmem_univ : (⟨p, hp_mem⟩ : S) ∈ (Finset.univ : Finset S) := Finset.mem_univ _
          rw [← Finset.mul_prod_erase _ _ hmem_univ, ← Finset.mul_prod_erase _ _ hmem_univ]
          have hrest : ∏ r ∈ Finset.univ.erase ⟨p, hp_mem⟩, r.1 ^ (e r) =
              ∏ r ∈ Finset.univ.erase ⟨p, hp_mem⟩, r.1 ^ (e0 r) := by
            refine Finset.prod_congr rfl fun r hr => ?_
            have hne : r ≠ ⟨p, hp_mem⟩ := (Finset.mem_erase.mp hr).1
            simp [e, hne]
          rw [hrest]
          simp only [e, ite_true, pow_succ]
          ring
        rw [hprod, ← hecke_toPrimary_mul_right, ← he0]
        have hx_ass : Associated (p * y0) x := ⟨1, by rw [Units.val_one, mul_one]; exact hy0.symm⟩
        have hpx : Associated (p * y) x := (hy_ass.symm.mul_left p).trans hx_ass
        have htp := toPrimary_eq_of_associated hpx
        rw [toPrimary_eq_self hx.1] at htp
        exact htp.symm
  -- Uniqueness via prime divisibility of product
  have huniq : ∀ e₁ e₂ : S → ℕ,
      toPrimary (∏ p : S, p.1 ^ (e₁ p)) = toPrimary (∏ p : S, p.1 ^ (e₂ p)) → e₁ = e₂ := by
    intro e₁ e₂ heq
    have hne1 : ∏ p : S, p.1 ^ (e₁ p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (hS p.1 p.2).2.ne_zero
    have hne2 : ∏ p : S, p.1 ^ (e₂ p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (hS p.1 p.2).2.ne_zero
    have hass : Associated (∏ p : S, p.1 ^ (e₁ p)) (∏ p : S, p.1 ^ (e₂ p)) :=
      (toPrimary_associated hne1).trans (heq ▸ (toPrimary_associated hne2).symm)
    ext q
    have hq_pr : Prime q.1 := (hS q.1 q.2).2
    have hq_prim : IsPrimary q.1 := (hS q.1 q.2).1
    -- For every r ≠ q, ¬ q.1 ∣ r.1
    have hndvd : ∀ r : S, r ≠ q → ¬ q.1 ∣ r.1 := by
      intro r hr hqr
      obtain ⟨c, hc⟩ := hqr
      rcases (hS r.1 r.2).2.irreducible.isUnit_or_isUnit hc with hu | hu
      · exact hq_pr.not_isUnit hu
      · have hr_ass : Associated q.1 r.1 := ⟨hu.unit, by rw [hu.unit_spec]; exact hc.symm⟩
        have htp := toPrimary_eq_of_associated hr_ass
        rw [toPrimary_eq_self hq_prim, toPrimary_eq_self (hS r.1 r.2).1] at htp
        exact hr (Subtype.ext htp.symm)
    -- q.1 ^ k ∣ ∏ p, p ^ e p ↔ k ≤ e q
    have hdvd_iff : ∀ (e : S → ℕ) (k : ℕ), q.1 ^ k ∣ ∏ p : S, p.1 ^ (e p) ↔ k ≤ e q := by
      intro e k
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
      constructor
      · intro h
        by_contra hlt
        push Not at hlt
        have hq_pow : q.1 ^ (e q + 1) ∣ q.1 ^ (e q) * ∏ p ∈ Finset.univ.erase q, p.1 ^ (e p) :=
          (pow_dvd_pow q.1 hlt).trans h
        rw [pow_succ] at hq_pow
        have hq_dvd_rest : q.1 ∣ ∏ p ∈ Finset.univ.erase q, p.1 ^ (e p) :=
          (mul_dvd_mul_iff_left (pow_ne_zero (e q) hq_pr.ne_zero)).mp hq_pow
        obtain ⟨r, hr_mem, hr_dvd⟩ := hecke_prime_dvd_finset_prod hq_pr hq_dvd_rest
        exact hndvd r (Finset.mem_erase.mp hr_mem).1 (hq_pr.dvd_of_dvd_pow hr_dvd)
      · intro hk
        exact (pow_dvd_pow q.1 hk).trans (dvd_mul_right _ _)
    have hle1 : e₁ q ≤ e₂ q := (hdvd_iff e₂ (e₁ q)).mp (((hdvd_iff e₁ (e₁ q)).mpr le_rfl).trans hass.dvd)
    have hle2 : e₂ q ≤ e₁ q := (hdvd_iff e₁ (e₂ q)).mp (((hdvd_iff e₂ (e₂ q)).mpr le_rfl).trans hass.symm.dvd)
    omega
  intro x hx
  obtain ⟨e, he⟩ := hex (cyc5Norm x) x le_rfl hx
  exact ⟨e, he, fun e' he' => huniq e' e (he'.symm.trans he)⟩

/-- Helper: `Complex.exp (∑' k, z^(k+1)/(k+1)) = (1 - z)⁻¹` for `‖z‖ < 1`. -/
lemma hecke_exp_tsum_log_eq_inv {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.exp (∑' k : ℕ, z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) = (1 - z)⁻¹ := by
  have hsum := Complex.hasSum_taylorSeries_neg_log' hz
  have heq : (∑' k : ℕ, z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) = -Complex.log (1 - z) := by
    convert hsum.tsum_eq using 1
    congr 1; ext k; push_cast; rfl
  rw [heq, Complex.exp_neg]
  have h1z : 1 - z ≠ 0 := by
    intro h0
    have : z = 1 := by linear_combination -h0
    rw [this, norm_one] at hz
    exact lt_irrefl 1 hz
  rw [Complex.exp_log h1z]

private lemma hecke_summable_prod_mul_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  classical
  refine summable_of_sum_le (fun p => mul_nonneg (hf0 p.1) (hg0 p.2))
    (c := (∑' a, f a) * (∑' b, g b)) fun F => ?_
  have hsub : F ⊆ (F.image Prod.fst) ×ˢ (F.image Prod.snd) := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc ∑ p ∈ F, f p.1 * g p.2
      ≤ ∑ p ∈ (F.image Prod.fst) ×ˢ (F.image Prod.snd), f p.1 * g p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (hf0 p.1) (hg0 p.2)
    _ = (∑ a ∈ F.image Prod.fst, f a) * (∑ b ∈ F.image Prod.snd, g b) := by
        rw [Finset.sum_product]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (∑' a, f a) * (∑' b, g b) :=
        mul_le_mul (hf.sum_le_tsum _ fun a _ => hf0 a) (hg.sum_le_tsum _ fun b _ => hg0 b)
          (Finset.sum_nonneg fun b _ => hg0 b) (tsum_nonneg hf0)

private def hecke_insertFunEquiv {α : Type*} [DecidableEq α] (a : α) (S : Finset α) (ha : a ∉ S) :
    (↥(insert a S) → ℕ) ≃ ℕ × (↥S → ℕ) where
  toFun e := (e ⟨a, Finset.mem_insert_self a S⟩, fun b => e ⟨b.1, Finset.mem_insert_of_mem b.2⟩)
  invFun p r :=
    if h : r.1 = a then p.1
    else p.2 ⟨r.1, (Finset.mem_insert.mp r.2).resolve_left h⟩
  left_inv e := by
    funext ⟨r, hr⟩
    by_cases hra : r = a
    · subst hra; simp
    · simp [hra]
  right_inv p := by
    rcases p with ⟨k, e⟩
    apply Prod.ext
    · simp
    · funext b
      have hba : b.1 ≠ a := fun h => ha (h ▸ b.2)
      simp [hba]

private lemma hecke_insertFunEquiv_prod {α : Type*} [DecidableEq α] {M : Type*} [CommMonoid M]
    (a : α) (S : Finset α) (ha : a ∉ S) (g : α → M) (p : ℕ × (↥S → ℕ)) :
    (∏ b : ↥(insert a S), (g b.1) ^ ((hecke_insertFunEquiv a S ha).symm p b)) =
      (g a) ^ p.1 * ∏ b : ↥S, (g b.1) ^ (p.2 b) := by
  rcases p with ⟨k, e⟩
  let a0 : ↥(insert a S) := ⟨a, Finset.mem_insert_self a S⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0)]
  have ha0 : (hecke_insertFunEquiv a S ha).symm (k, e) a0 = k := by
    simp [hecke_insertFunEquiv, a0]
  rw [ha0]
  congr 1
  refine Finset.prod_bij (fun (b : ↥(insert a S)) hb =>
    (⟨b.1, (Finset.mem_insert.mp b.2).resolve_left
      (fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h))⟩ : ↥S))
    (fun _ _ => Finset.mem_univ _)
    (fun ⟨b1, hb1⟩ _ ⟨b2, hb2⟩ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
    (fun ⟨b, hb⟩ _ => ⟨⟨b, Finset.mem_insert_of_mem hb⟩,
      Finset.mem_erase.mpr ⟨fun h => ha (by
        have hba : b = a := by simpa [a0] using congrArg Subtype.val h
        exact hba ▸ hb), Finset.mem_univ _⟩,
      Subtype.ext rfl⟩)
    (fun ⟨b, hb⟩ hber => by
      have hba : b ≠ a := fun h => (Finset.mem_erase.mp hber).1 (Subtype.ext h)
      simp [hecke_insertFunEquiv, hba])

set_option maxHeartbeats 600000 in
private lemma hecke_finset_prod_summable_norm {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℂ) (hf : ∀ a ∈ S, ‖f a‖ < 1) :
    Summable (fun e : ↥S → ℕ => ‖∏ a : ↥S, (f a.1) ^ (e a)‖) := by
  induction S using Finset.induction_on with
  | empty =>
    haveI : Fintype (↥(∅ : Finset α) → ℕ) :=
      Fintype.ofEquiv Unit ⟨fun _ a => absurd a.2 (Finset.notMem_empty _), fun _ => (),
        fun _ => rfl, fun e => funext fun a => absurd a.2 (Finset.notMem_empty _)⟩
    exact (hasSum_fintype _).summable
  | @insert a S ha ih =>
    have hfa : ‖f a‖ < 1 := hf a (Finset.mem_insert_self a S)
    have hfS : ∀ b ∈ S, ‖f b‖ < 1 := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    let eqv := hecke_insertFunEquiv a S ha
    have hcomp : Summable (fun p : ℕ × (↥S → ℕ) => ‖∏ b : ↥(insert a S), (f b.1) ^ (eqv.symm p b)‖) := by
      have hcongr : (fun p : ℕ × (↥S → ℕ) => ‖∏ b : ↥(insert a S), (f b.1) ^ (eqv.symm p b)‖) =
          (fun p : ℕ × (↥S → ℕ) => ‖f a‖ ^ p.1 * ‖∏ b : ↥S, (f b.1) ^ (p.2 b)‖) := by
        ext p
        rw [hecke_insertFunEquiv_prod a S ha f p, norm_mul, norm_pow]
      rw [hcongr]
      exact hecke_summable_prod_mul_nonneg (summable_geometric_of_lt_one (norm_nonneg _) hfa)
        (ih hfS) (fun _ => pow_nonneg (norm_nonneg _) _) (fun _ => norm_nonneg _)
    exact eqv.symm.summable_iff.mp hcomp

set_option maxHeartbeats 600000 in
/-- Finite product of geometric series over a `Finset` equals the `tsum` over exponent functions. -/
private lemma hecke_finset_prod_tsum_geom {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℂ) (hf : ∀ a ∈ S, ‖f a‖ < 1) :
    (∏ a ∈ S, (1 - f a)⁻¹) = ∑' e : ↥S → ℕ, ∏ a : ↥S, (f a.1) ^ (e a) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    let e0 : ↥(∅ : Finset α) → ℕ := fun a => absurd a.2 (Finset.notMem_empty _)
    have huniq : ∀ e : ↥(∅ : Finset α) → ℕ, e = e0 :=
      fun e => funext fun a => absurd a.2 (Finset.notMem_empty _)
    haveI : Unique (↥(∅ : Finset α) → ℕ) := ⟨⟨e0⟩, huniq⟩
    rw [tsum_fintype, Fintype.sum_unique]
    simp
  | @insert a S ha ih =>
    have hfS : ∀ b ∈ S, ‖f b‖ < 1 := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hfa : ‖f a‖ < 1 := hf a (Finset.mem_insert_self a S)
    rw [Finset.prod_insert ha, ih hfS, ← tsum_geometric_of_norm_lt_one hfa]
    have hsum1 : Summable (fun k : ℕ => (f a) ^ k) := summable_geometric_of_norm_lt_one hfa
    have hsum2 : Summable (fun e : ↥S → ℕ => ‖∏ b : ↥S, (f b.1) ^ (e b)‖) :=
      hecke_finset_prod_summable_norm S f hfS
    have hprod_sum : Summable (fun p : ℕ × (↥S → ℕ) => (f a) ^ p.1 * ∏ b : ↥S, (f b.1) ^ (p.2 b)) := by
      refine Summable.of_norm ?_
      have hcongr : (fun p : ℕ × (↥S → ℕ) => ‖(f a) ^ p.1 * ∏ b : ↥S, (f b.1) ^ (p.2 b)‖) =
          (fun p : ℕ × (↥S → ℕ) => ‖f a‖ ^ p.1 * ‖∏ b : ↥S, (f b.1) ^ (p.2 b)‖) := by
        ext p; rw [norm_mul, norm_pow]
      rw [hcongr]
      exact hecke_summable_prod_mul_nonneg (summable_geometric_of_lt_one (norm_nonneg _) hfa) hsum2
        (fun _ => pow_nonneg (norm_nonneg _) _) (fun _ => norm_nonneg _)
    rw [hsum1.tsum_mul_tsum hsum2.of_norm hprod_sum]
    let eqv := hecke_insertFunEquiv a S ha
    rw [← eqv.symm.tsum_eq]
    refine tsum_congr fun p => ?_
    exact (hecke_insertFunEquiv_prod a S ha f p).symm

/-- Summability over all primary elements `{x : Cyc5 // IsPrimary x}` for `1 < s.re`. -/
lemma hecke_summable_primary_norm {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun x : {x : Cyc5 // IsPrimary x} => (cyc5Norm x.1 : ℝ) ^ (-σ)) := by
  have hbase := hecke_summable_normSlice_rpow hσ
  refine summable_of_sum_le (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (c := ∑' n : ℕ, ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-σ)) fun F => ?_
  let M : ℕ := F.sup (fun x => cyc5Norm x.1)
  have hsub : F.image Subtype.val ⊆ cPrimaryBall M := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨x, hxp⟩, hxF, rfl⟩
    exact mem_cPrimaryBall.mpr ⟨hxp, Finset.le_sup (f := fun y : {y : Cyc5 // IsPrimary y} => cyc5Norm y.1) hxF⟩
  calc ∑ x ∈ F, (cyc5Norm x.1 : ℝ) ^ (-σ)
      = ∑ x ∈ F.image Subtype.val, (cyc5Norm x : ℝ) ^ (-σ) := by
        rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
    _ ≤ ∑ x ∈ cPrimaryBall M, (cyc5Norm x : ℝ) ^ (-σ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ = ∑ n ∈ Finset.Icc 1 M, ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-σ) := by
        rw [hecke_sum_cPrimaryBall_eq_sum_normSlice]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hcongr : ∑ x ∈ hecke_normSlice n, (cyc5Norm x : ℝ) ^ (-σ) =
            ∑ _x ∈ hecke_normSlice n, (n : ℝ) ^ (-σ) :=
          Finset.sum_congr rfl fun x hx => by rw [(mem_hecke_normSlice.mp hx).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑' n : ℕ, ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-σ) :=
        hbase.sum_le_tsum _ fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma hecke_LSeries_eq_tsum_primary (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    hecke_LSeries q χ m k1 k2 s =
      ∑' x : {x : Cyc5 // IsPrimary x},
        hecke_grossen q χ m k1 k2 x.1 * (cyc5Norm x.1 : ℂ) ^ (-s) := by
  have hsum_prim : Summable (fun x : {x : Cyc5 // IsPrimary x} =>
      hecke_grossen q χ m k1 k2 x.1 * (cyc5Norm x.1 : ℂ) ^ (-s)) := by
    refine Summable.of_norm_bounded (hecke_summable_primary_norm hs) fun x => ?_
    rw [norm_mul, hecke_norm_natCast_cpow _ (cyc5Norm_pos x.2.1) s]
    calc ‖hecke_grossen q χ m k1 k2 x.1‖ * (cyc5Norm x.1 : ℝ) ^ (-s.re)
        ≤ 1 * (cyc5Norm x.1 : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hecke_grossen_norm_le_one q χ m k1 k2 x.1)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (cyc5Norm x.1 : ℝ) ^ (-s.re) := one_mul _
  -- Both sides are limits of finite sums over cPrimaryBall N!
  have h1 := hecke_LSeries_tendsto_partial q χ m k1 k2 hs
  have h2 : Filter.Tendsto
      (fun N : ℕ => ∑ x ∈ cPrimaryBall N,
        hecke_grossen q χ m k1 k2 x * (cyc5Norm x : ℂ) ^ (-s))
      Filter.atTop (nhds (∑' x : {x : Cyc5 // IsPrimary x},
        hecke_grossen q χ m k1 k2 x.1 * (cyc5Norm x.1 : ℂ) ^ (-s))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hhas := (hecke_summable_primary_norm hs).hasSum
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhas
    obtain ⟨F, hF⟩ := hhas (ε / 2) (by positivity)
    let N0 : ℕ := F.sup (fun x => cyc5Norm x.1)
    refine ⟨N0, fun N hN => ?_⟩
    let BN : Finset {x : Cyc5 // IsPrimary x} :=
      (cPrimaryBall N).attach.map ⟨fun x => ⟨x.1, (mem_cPrimaryBall.mp x.2).1⟩,
        fun ⟨a, _⟩ ⟨b, _⟩ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hF_sub : F ⊆ BN := by
      intro x hx
      rw [Finset.mem_map]
      have hmem : x.1 ∈ cPrimaryBall N :=
        mem_cPrimaryBall.mpr ⟨x.2,
          (Finset.le_sup (f := fun y : {y : Cyc5 // IsPrimary y} => cyc5Norm y.1) hx).trans hN⟩
      exact ⟨⟨x.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    have hsum_BN : ∑ x ∈ cPrimaryBall N, hecke_grossen q χ m k1 k2 x * (cyc5Norm x : ℂ) ^ (-s) =
        ∑ x ∈ BN, hecke_grossen q χ m k1 k2 x.1 * (cyc5Norm x.1 : ℂ) ^ (-s) := by
      simp only [BN, Finset.sum_map, Function.Embedding.coeFn_mk]
      exact (Finset.sum_attach (cPrimaryBall N)
        (fun x => hecke_grossen q χ m k1 k2 x * (cyc5Norm x : ℂ) ^ (-s))).symm
    rw [hsum_BN, dist_eq_norm, ← hecke_sum_add_tsum_compl hsum_prim BN, sub_add_cancel_left, norm_neg]
    have htail : ‖∑' x : ((BN : Set {x : Cyc5 // IsPrimary x})ᶜ : Set {x : Cyc5 // IsPrimary x}),
          hecke_grossen q χ m k1 k2 x.1.1 * (cyc5Norm x.1.1 : ℂ) ^ (-s)‖ ≤
        ∑' x : ((BN : Set {x : Cyc5 // IsPrimary x})ᶜ : Set {x : Cyc5 // IsPrimary x}), (cyc5Norm x.1.1 : ℝ) ^ (-s.re) := by
      refine (norm_tsum_le_tsum_norm (hsum_prim.subtype _).norm).trans ?_
      refine Summable.tsum_le_tsum (fun x => ?_) (hsum_prim.subtype _).norm
        ((hecke_summable_primary_norm hs).subtype _)
      dsimp only [Function.comp_apply]
      rw [norm_mul, hecke_norm_natCast_cpow _ (cyc5Norm_pos x.1.2.1) s]
      calc ‖hecke_grossen q χ m k1 k2 x.1.1‖ * (cyc5Norm x.1.1 : ℝ) ^ (-s.re)
          ≤ 1 * (cyc5Norm x.1.1 : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (hecke_grossen_norm_le_one q χ m k1 k2 x.1.1)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = (cyc5Norm x.1.1 : ℝ) ^ (-s.re) := one_mul _
    have htail_eq :
        ∑' x : ((BN : Set {x : Cyc5 // IsPrimary x})ᶜ : Set {x : Cyc5 // IsPrimary x}), (cyc5Norm x.1.1 : ℝ) ^ (-s.re) =
          (∑' x : {x : Cyc5 // IsPrimary x}, (cyc5Norm x.1 : ℝ) ^ (-s.re)) -
          ∑ x ∈ BN, (cyc5Norm x.1 : ℝ) ^ (-s.re) := by
      have := hecke_sum_add_tsum_compl (hecke_summable_primary_norm hs) BN
      linarith
    have hBN_close := hF BN hF_sub
    rw [Real.dist_eq, abs_lt] at hBN_close
    linarith
  exact tendsto_nhds_unique h1 h2

/-- Euler product for `hecke_LSeries` on `Re(s) > 1`. -/
theorem hecke_euler_product (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    Filter.Tendsto
      (fun X : ℕ => ∏ p ∈ cPrimaryPrimes X,
        (1 - hecke_grossen q χ m k1 k2 p * (cyc5Norm p : ℂ) ^ (-s))⁻¹)
      Filter.atTop (nhds (hecke_LSeries q χ m k1 k2 s)) := by
  rw [hecke_LSeries_eq_tsum_primary q χ m k1 k2 hs, Metric.tendsto_atTop]
  intro ε hε
  have hsum_prim : Summable (fun x : {x : Cyc5 // IsPrimary x} =>
      hecke_grossen q χ m k1 k2 x.1 * (cyc5Norm x.1 : ℂ) ^ (-s)) := by
    refine Summable.of_norm_bounded (hecke_summable_primary_norm hs) fun x => ?_
    rw [norm_mul, hecke_norm_natCast_cpow _ (cyc5Norm_pos x.2.1) s]
    calc ‖hecke_grossen q χ m k1 k2 x.1‖ * (cyc5Norm x.1 : ℝ) ^ (-s.re)
        ≤ 1 * (cyc5Norm x.1 : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hecke_grossen_norm_le_one q χ m k1 k2 x.1)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (cyc5Norm x.1 : ℝ) ^ (-s.re) := one_mul _
  have hhas := (hecke_summable_primary_norm hs).hasSum
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhas
  obtain ⟨F, hF⟩ := hhas (ε / 2) (by positivity)
  let X0 : ℕ := F.sup (fun x => cyc5Norm x.1)
  refine ⟨X0, fun X hX => ?_⟩
  let S := cPrimaryPrimes X
  have hS : ∀ p ∈ S, IsPrimary p ∧ Prime p := fun p hp =>
    ⟨(mem_cPrimaryPrimes.mp hp).1, (mem_cPrimaryPrimes.mp hp).2.1⟩
  have hf_lt : ∀ p ∈ S, ‖hecke_grossen q χ m k1 k2 p * (cyc5Norm p : ℂ) ^ (-s)‖ < 1 := by
    intro p hp
    have h5 := five_le_cyc5Norm_of_prime (hS p hp).2
    rw [norm_mul, hecke_norm_natCast_cpow _ (by omega) s]
    have hrpow : (cyc5Norm p : ℝ) ^ (-s.re) < 1 := by
      have h1 : (1 : ℝ) < (cyc5Norm p : ℝ) := by exact_mod_cast (by omega : 1 < cyc5Norm p)
      simpa using Real.rpow_lt_rpow_of_exponent_lt h1 (by linarith : -s.re < 0)
    calc ‖hecke_grossen q χ m k1 k2 p‖ * (cyc5Norm p : ℝ) ^ (-s.re)
        ≤ 1 * (cyc5Norm p : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hecke_grossen_norm_le_one q χ m k1 k2 p)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (cyc5Norm p : ℝ) ^ (-s.re) := one_mul _
      _ < 1 := hrpow
  rw [hecke_finset_prod_tsum_geom S _ hf_lt]
  -- Reindex the exponent sum over the subtype T_X ⊆ {x // IsPrimary x} of S-smooth primary elements
  let TX : Set {x : Cyc5 // IsPrimary x} := {x | x.1 ∈ hecke_smoothPrimary S}
  have hbij : Function.Bijective (fun e : S → ℕ =>
      (⟨⟨toPrimary (∏ p : S, p.1 ^ (e p)),
        isPrimary_toPrimary (Finset.prod_ne_zero_iff.mpr fun p _ =>
          pow_ne_zero _ (hS p.1 p.2).2.ne_zero)⟩, by
        refine ⟨isPrimary_toPrimary (Finset.prod_ne_zero_iff.mpr fun p _ =>
          pow_ne_zero _ (hS p.1 p.2).2.ne_zero), fun r hr_prim hr_pr hr_dvd => ?_⟩
        have hne : ∏ p : S, p.1 ^ (e p) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (hS p.1 p.2).2.ne_zero
        have hr_prod : r ∣ ∏ p : S, p.1 ^ (e p) :=
          hr_dvd.trans (toPrimary_associated hne).symm.dvd
        obtain ⟨p, _, hp_dvd⟩ := hecke_prime_dvd_finset_prod hr_pr hr_prod
        have hr_p : r ∣ p.1 := hr_pr.dvd_of_dvd_pow hp_dvd
        obtain ⟨c, hc⟩ := hr_p
        rcases (hS p.1 p.2).2.irreducible.isUnit_or_isUnit hc with hu | hu
        · exact absurd hu hr_pr.not_isUnit
        · have hass : Associated r p.1 := ⟨hu.unit, by rw [hu.unit_spec]; exact hc.symm⟩
          have htp := toPrimary_eq_of_associated hass
          rw [toPrimary_eq_self hr_prim, toPrimary_eq_self (hS p.1 p.2).1] at htp
          rw [htp]; exact p.2⟩ : TX)) := by
    constructor
    · intro e₁ e₂ h
      have hv : toPrimary (∏ p : S, p.1 ^ (e₁ p)) = toPrimary (∏ p : S, p.1 ^ (e₂ p)) :=
        congrArg (fun z : TX => z.1.1) h
      have hx : toPrimary (∏ p : S, p.1 ^ (e₁ p)) ∈ hecke_smoothPrimary S := by
        refine ⟨isPrimary_toPrimary (Finset.prod_ne_zero_iff.mpr fun p _ =>
          pow_ne_zero _ (hS p.1 p.2).2.ne_zero), fun r hr_prim hr_pr hr_dvd => ?_⟩
        have hne : ∏ p : S, p.1 ^ (e₁ p) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (hS p.1 p.2).2.ne_zero
        obtain ⟨p, _, hp_dvd⟩ := hecke_prime_dvd_finset_prod hr_pr
          (hr_dvd.trans (toPrimary_associated hne).symm.dvd)
        obtain ⟨c, hc⟩ := hr_pr.dvd_of_dvd_pow hp_dvd
        rcases (hS p.1 p.2).2.irreducible.isUnit_or_isUnit hc with hu | hu
        · exact absurd hu hr_pr.not_isUnit
        · have htp := toPrimary_eq_of_associated (⟨hu.unit, by rw [hu.unit_spec]; exact hc.symm⟩ : Associated r p.1)
          rw [toPrimary_eq_self hr_prim, toPrimary_eq_self (hS p.1 p.2).1] at htp
          rw [htp]; exact p.2
      obtain ⟨e0, _, huniq⟩ := hecke_factor_smooth hS _ hx
      exact (huniq e₁ rfl).trans (huniq e₂ hv).symm
    · intro ⟨⟨x, hxp⟩, hxs⟩
      obtain ⟨e, he, _⟩ := hecke_factor_smooth hS x hxs
      exact ⟨e, Subtype.ext (Subtype.ext he.symm)⟩
  have hterm : ∀ e : S → ℕ,
      ∏ p : S, (hecke_grossen q χ m k1 k2 p.1 * (cyc5Norm p.1 : ℂ) ^ (-s)) ^ (e p) =
        hecke_grossen q χ m k1 k2 (toPrimary (∏ p : S, p.1 ^ (e p))) *
          (cyc5Norm (toPrimary (∏ p : S, p.1 ^ (e p))) : ℂ) ^ (-s) := by
    intro e
    have hne : ∏ p : S, p.1 ^ (e p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (hS p.1 p.2).2.ne_zero
    rw [hecke_grossen_of_associated q χ m k1 k2 (toPrimary_associated hne).symm,
      cyc5Norm_toPrimary]
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib]
    congr 1
    · have hprod_gr : ∀ T : Finset S,
          hecke_grossen q χ m k1 k2 (∏ p ∈ T, p.1 ^ (e p)) =
            ∏ p ∈ T, (hecke_grossen q χ m k1 k2 p.1) ^ (e p) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a T ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, hecke_grossen_mul,
            hecke_grossen_pow, ih]
      exact (hprod_gr Finset.univ).symm
    · have hprod_norm : ∀ T : Finset S,
          (cyc5Norm (∏ p ∈ T, p.1 ^ (e p)) : ℂ) ^ (-s) =
            ∏ p ∈ T, ((cyc5Norm p.1 : ℂ) ^ (-s)) ^ (e p) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp [cyc5Norm_one]
        | @insert a T ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, cyc5Norm_mul, cyc5Norm_pow,
            Nat.cast_mul, ← Complex.ofReal_natCast (cyc5Norm a.1 ^ e a),
            ← Complex.ofReal_natCast (cyc5Norm (∏ x ∈ T, x.1 ^ e x)),
            Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          simp only [Complex.ofReal_natCast]
          rw [ih]
          congr 1
          have hpos : (0 : ℝ) < (cyc5Norm a.1 : ℝ) := by
            exact_mod_cast cyc5Norm_pos (hS a.1 a.2).2.ne_zero
          rw [Nat.cast_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
            Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos hpos (e a)).ne'),
            Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'),
            ← Complex.exp_nat_mul]
          congr 1
          rw [← Complex.ofReal_log (pow_nonneg hpos.le _), ← Complex.ofReal_log hpos.le,
            Real.log_pow]
          push_cast; ring
      exact (hprod_norm Finset.univ).symm
  have htsum_TX :
      (∑' e : S → ℕ, ∏ p : S, (hecke_grossen q χ m k1 k2 p.1 * (cyc5Norm p.1 : ℂ) ^ (-s)) ^ (e p)) =
        ∑' x : TX, hecke_grossen q χ m k1 k2 x.1.1 * (cyc5Norm x.1.1 : ℂ) ^ (-s) := by
    simp_rw [hterm]
    exact (Equiv.ofBijective _ hbij).tsum_eq
      (fun x : TX => hecke_grossen q χ m k1 k2 x.1.1 * (cyc5Norm x.1.1 : ℂ) ^ (-s))
  rw [htsum_TX, dist_eq_norm]
  -- Split the full tsum over TX and TXᶜ!
  have hsplit := (hsum_prim.subtype (· ∈ TX)).tsum_add_tsum_compl (hsum_prim.subtype (· ∈ TXᶜ))
  have hdiff : (∑' x : TX, hecke_grossen q χ m k1 k2 x.1.1 * (cyc5Norm x.1.1 : ℂ) ^ (-s)) -
      (∑' x : {x : Cyc5 // IsPrimary x},
        hecke_grossen q χ m k1 k2 x.1 * (cyc5Norm x.1 : ℂ) ^ (-s)) =
      -(∑' x : (TXᶜ : Set {x : Cyc5 // IsPrimary x}),
        hecke_grossen q χ m k1 k2 x.1.1 * (cyc5Norm x.1.1 : ℂ) ^ (-s)) := by
    linear_combination hsplit
  rw [hdiff, norm_neg]
  -- Notice F ⊆ TX!
  have hF_sub_TX : (F : Set {x : Cyc5 // IsPrimary x}) ⊆ TX := by
    intro x hxF
    refine ⟨x.2, fun p hp_prim hp_pr hp_dvd => ?_⟩
    rw [mem_cPrimaryPrimes]
    refine ⟨hp_prim, hp_pr, ?_⟩
    obtain ⟨c, hc⟩ := hp_dvd
    have hc_ne : c ≠ 0 := right_ne_zero_of_mul (hc ▸ x.2.1)
    have hp_le_x : cyc5Norm p ≤ cyc5Norm x.1 := by
      rw [hc, cyc5Norm_mul]
      exact Nat.le_mul_of_pos_right _ (cyc5Norm_pos hc_ne)
    exact hp_le_x.trans ((Finset.le_sup (f := fun y : {y : Cyc5 // IsPrimary y} => cyc5Norm y.1) hxF).trans hX)
  have htail : ‖∑' x : (TXᶜ : Set {x : Cyc5 // IsPrimary x}),
        hecke_grossen q χ m k1 k2 x.1.1 * (cyc5Norm x.1.1 : ℂ) ^ (-s)‖ ≤
      ∑' x : (TXᶜ : Set {x : Cyc5 // IsPrimary x}), (cyc5Norm x.1.1 : ℝ) ^ (-s.re) := by
    refine (norm_tsum_le_tsum_norm (hsum_prim.subtype _).norm).trans ?_
    refine Summable.tsum_le_tsum (fun x => ?_) (hsum_prim.subtype _).norm
      ((hecke_summable_primary_norm hs).subtype _)
    dsimp only [Function.comp_apply]
    rw [norm_mul, hecke_norm_natCast_cpow _ (cyc5Norm_pos x.1.2.1) s]
    calc ‖hecke_grossen q χ m k1 k2 x.1.1‖ * (cyc5Norm x.1.1 : ℝ) ^ (-s.re)
        ≤ 1 * (cyc5Norm x.1.1 : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hecke_grossen_norm_le_one q χ m k1 k2 x.1.1)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (cyc5Norm x.1.1 : ℝ) ^ (-s.re) := one_mul _
  have hcompl_le :
      ∑' x : (TXᶜ : Set {x : Cyc5 // IsPrimary x}), (cyc5Norm x.1.1 : ℝ) ^ (-s.re) ≤
        ∑' x : ((F : Set {x : Cyc5 // IsPrimary x})ᶜ : Set {x : Cyc5 // IsPrimary x}),
          (cyc5Norm x.1.1 : ℝ) ^ (-s.re) := by
    have h1 := ((hecke_summable_primary_norm hs).subtype (· ∈ TX)).tsum_add_tsum_compl
      ((hecke_summable_primary_norm hs).subtype (· ∈ TXᶜ))
    have h2 := hecke_sum_add_tsum_compl (hecke_summable_primary_norm hs) F
    have hF_le_TX : ∑ x ∈ F, (cyc5Norm x.1 : ℝ) ^ (-s.re) ≤
        ∑' x : TX, (cyc5Norm x.1.1 : ℝ) ^ (-s.re) := by
      let FT : Finset TX := F.attach.map ⟨fun x => ⟨x.1, hF_sub_TX x.2⟩,
        fun ⟨a, _⟩ ⟨b, _⟩ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      have hFT : ∑ x ∈ F, (cyc5Norm x.1 : ℝ) ^ (-s.re) = ∑ x ∈ FT, (cyc5Norm x.1.1 : ℝ) ^ (-s.re) := by
        simp only [FT, Finset.sum_map, Function.Embedding.coeFn_mk]
        exact (Finset.sum_attach F (fun x : {x : Cyc5 // IsPrimary x} => (cyc5Norm x.1 : ℝ) ^ (-s.re))).symm
      rw [hFT]
      exact ((hecke_summable_primary_norm hs).subtype (· ∈ TX)).sum_le_tsum FT
        fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith
  have hF_close := hF F le_rfl
  rw [Real.dist_eq, abs_lt] at hF_close
  have h2 := hecke_sum_add_tsum_compl (hecke_summable_primary_norm hs) F
  linarith

/-- Exponential representation `hecke_LSeries = exp ∘ hecke_logSum` on `Re(s) > 1`. -/
theorem hecke_LSeries_eq_exp_logSum (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    hecke_LSeries q χ m k1 k2 s = Complex.exp (hecke_logSum q χ m k1 k2 s) := by
  have heuler := hecke_euler_product q χ m k1 k2 hs
  -- Show ∑_{p ∈ cPrimaryPrimes X} ∑' k, (ψ(p) N(p)^(-s))^(k+1)/(k+1) → hecke_logSum q χ m k1 k2 s
  have hlog_tendsto : Filter.Tendsto
      (fun X : ℕ => ∑ p ∈ cPrimaryPrimes X,
        ∑' k : ℕ, (hecke_grossen q χ m k1 k2 p * (cyc5Norm p : ℂ) ^ (-s)) ^ (k + 1) /
          ((k + 1 : ℕ) : ℂ))
      Filter.atTop (nhds (hecke_logSum q χ m k1 k2 s)) := by
    -- Express hecke_logSum as tsum over primary elements
    have hlog_prim_sum : Summable (fun x : {x : Cyc5 // IsPrimary x} =>
        ((cLambda x.1 / Real.log (cyc5Norm x.1 : ℝ) : ℝ) : ℂ) *
          hecke_grossen q χ m k1 k2 x.1 * (cyc5Norm x.1 : ℂ) ^ (-s)) := by
      refine Summable.of_norm_bounded (hecke_summable_primary_norm hs) fun x => ?_
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hecke_cLambda_div_log_le_one x.1).1,
        hecke_norm_natCast_cpow _ (cyc5Norm_pos x.2.1) s]
      calc (cLambda x.1 / Real.log (cyc5Norm x.1 : ℝ)) * ‖hecke_grossen q χ m k1 k2 x.1‖ *
            (cyc5Norm x.1 : ℝ) ^ (-s.re)
          ≤ 1 * 1 * (cyc5Norm x.1 : ℝ) ^ (-s.re) := by
            gcongr
            · exact (hecke_cLambda_div_log_le_one x.1).2
            · exact hecke_grossen_norm_le_one q χ m k1 k2 x.1
        _ = (cyc5Norm x.1 : ℝ) ^ (-s.re) := by ring
    have hlog_eq_prim : hecke_logSum q χ m k1 k2 s =
        ∑' x : {x : Cyc5 // IsPrimary x},
          ((cLambda x.1 / Real.log (cyc5Norm x.1 : ℝ) : ℝ) : ℂ) *
            hecke_grossen q χ m k1 k2 x.1 * (cyc5Norm x.1 : ℂ) ^ (-s) := by
      have h1 : Filter.Tendsto (fun N : ℕ => ∑ x ∈ cPrimaryBall N,
          ((cLambda x / Real.log (cyc5Norm x : ℝ) : ℝ) : ℂ) *
            hecke_grossen q χ m k1 k2 x * (cyc5Norm x : ℂ) ^ (-s))
          Filter.atTop (nhds (hecke_logSum q χ m k1 k2 s)) := by
        have hsum := (hecke_logSum_summable q χ m k1 k2 hs).hasSum.tendsto_sum_nat
        refine (hsum.comp (Filter.tendsto_add_atTop_nat 1)).congr fun N => ?_
        dsimp only [Function.comp_apply]
        rw [hecke_sum_cPrimaryBall_eq_sum_normSlice]
        have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
          ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange, Finset.sum_insert (by simp), hecke_logCoeff_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold hecke_logCoeff
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => by rw [(mem_hecke_normSlice.mp hx).2]
      have h2 : Filter.Tendsto (fun N : ℕ => ∑ x ∈ cPrimaryBall N,
          ((cLambda x / Real.log (cyc5Norm x : ℝ) : ℝ) : ℂ) *
            hecke_grossen q χ m k1 k2 x * (cyc5Norm x : ℂ) ^ (-s))
          Filter.atTop (nhds (∑' x : {x : Cyc5 // IsPrimary x},
            ((cLambda x.1 / Real.log (cyc5Norm x.1 : ℝ) : ℝ) : ℂ) *
              hecke_grossen q χ m k1 k2 x.1 * (cyc5Norm x.1 : ℂ) ^ (-s))) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hhas := (hecke_summable_primary_norm hs).hasSum
        rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhas
        obtain ⟨F, hF⟩ := hhas (ε / 2) (by positivity)
        refine ⟨F.sup (fun x => cyc5Norm x.1), fun N hN => ?_⟩
        let BN : Finset {x : Cyc5 // IsPrimary x} :=
          (cPrimaryBall N).attach.map ⟨fun x => ⟨x.1, (mem_cPrimaryBall.mp x.2).1⟩,
            fun ⟨a, _⟩ ⟨b, _⟩ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
        have hF_sub : F ⊆ BN := fun x hx => Finset.mem_map.mpr
          ⟨⟨x.1, mem_cPrimaryBall.mpr ⟨x.2,
            (Finset.le_sup (f := fun y : {y : Cyc5 // IsPrimary y} => cyc5Norm y.1) hx).trans hN⟩⟩,
            Finset.mem_attach _ _, Subtype.ext rfl⟩
        have hsum_BN : ∑ x ∈ cPrimaryBall N,
            ((cLambda x / Real.log (cyc5Norm x : ℝ) : ℝ) : ℂ) *
              hecke_grossen q χ m k1 k2 x * (cyc5Norm x : ℂ) ^ (-s) =
            ∑ x ∈ BN, ((cLambda x.1 / Real.log (cyc5Norm x.1 : ℝ) : ℝ) : ℂ) *
              hecke_grossen q χ m k1 k2 x.1 * (cyc5Norm x.1 : ℂ) ^ (-s) := by
          simp only [BN, Finset.sum_map, Function.Embedding.coeFn_mk]
          exact (Finset.sum_attach (cPrimaryBall N)
            (fun x => ((cLambda x / Real.log (cyc5Norm x : ℝ) : ℝ) : ℂ) *
              hecke_grossen q χ m k1 k2 x * (cyc5Norm x : ℂ) ^ (-s))).symm
        rw [hsum_BN, dist_eq_norm, ← hecke_sum_add_tsum_compl hlog_prim_sum BN, sub_add_cancel_left, norm_neg]
        have htail : ‖∑' x : ((BN : Set {x : Cyc5 // IsPrimary x})ᶜ : Set {x : Cyc5 // IsPrimary x}),
              ((cLambda x.1.1 / Real.log (cyc5Norm x.1.1 : ℝ) : ℝ) : ℂ) *
                hecke_grossen q χ m k1 k2 x.1.1 * (cyc5Norm x.1.1 : ℂ) ^ (-s)‖ ≤
            ∑' x : ((BN : Set {x : Cyc5 // IsPrimary x})ᶜ : Set {x : Cyc5 // IsPrimary x}), (cyc5Norm x.1.1 : ℝ) ^ (-s.re) := by
          refine (norm_tsum_le_tsum_norm (hlog_prim_sum.subtype _).norm).trans ?_
          refine Summable.tsum_le_tsum (fun x => ?_) (hlog_prim_sum.subtype _).norm
            ((hecke_summable_primary_norm hs).subtype _)
          dsimp only [Function.comp_apply]
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hecke_cLambda_div_log_le_one x.1.1).1,
            hecke_norm_natCast_cpow _ (cyc5Norm_pos x.1.2.1) s]
          calc (cLambda x.1.1 / Real.log (cyc5Norm x.1.1 : ℝ)) * ‖hecke_grossen q χ m k1 k2 x.1.1‖ *
                (cyc5Norm x.1.1 : ℝ) ^ (-s.re)
              ≤ 1 * 1 * (cyc5Norm x.1.1 : ℝ) ^ (-s.re) := by
                gcongr
                · exact (hecke_cLambda_div_log_le_one x.1.1).2
                · exact hecke_grossen_norm_le_one q χ m k1 k2 x.1.1
            _ = (cyc5Norm x.1.1 : ℝ) ^ (-s.re) := by ring
        have hBN_close := hF BN hF_sub
        rw [Real.dist_eq, abs_lt] at hBN_close
        have htot := hecke_sum_add_tsum_compl (hecke_summable_primary_norm hs) BN
        linarith
      exact tendsto_nhds_unique h1 h2
    rw [hlog_eq_prim, Metric.tendsto_atTop]
    intro ε hε
    have hhas := (hecke_summable_primary_norm hs).hasSum
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhas
    obtain ⟨F, hF⟩ := hhas (ε / 2) (by positivity)
    refine ⟨F.sup (fun x => cyc5Norm x.1), fun X hX => ?_⟩
    -- Identify the finite sum over p ∈ cPrimaryPrimes X, k : ℕ with the tsum over prime powers from cPrimaryPrimes X
    let PP : Set {x : Cyc5 // IsPrimary x} :=
      {x | ∃ p ∈ cPrimaryPrimes X, ∃ k : ℕ, x.1 = toPrimary (p ^ (k + 1))}
    have hpp_eq :
        (∑ p ∈ cPrimaryPrimes X,
          ∑' k : ℕ, (hecke_grossen q χ m k1 k2 p * (cyc5Norm p : ℂ) ^ (-s)) ^ (k + 1) /
            ((k + 1 : ℕ) : ℂ)) =
        ∑' x : PP, ((cLambda x.1.1 / Real.log (cyc5Norm x.1.1 : ℝ) : ℝ) : ℂ) *
          hecke_grossen q χ m k1 k2 x.1.1 * (cyc5Norm x.1.1 : ℂ) ^ (-s) := by
      let f_pk : cPrimaryPrimes X × ℕ → PP := fun ⟨p, k⟩ =>
        ⟨⟨toPrimary (p.1 ^ (k + 1)),
          isPrimary_toPrimary (pow_ne_zero _ (mem_cPrimaryPrimes.mp p.2).2.1.ne_zero)⟩,
          ⟨p.1, p.2, k, rfl⟩⟩
      have hbij : Function.Bijective f_pk := by
        constructor
        · rintro ⟨⟨p1, hp1⟩, k1⟩ ⟨⟨p2, hp2⟩, k2⟩ h
          have hv : toPrimary (p1 ^ (k1 + 1)) = toPrimary (p2 ^ (k2 + 1)) :=
            congrArg (fun z : PP => z.1.1) h
          have h1 := mem_cPrimaryPrimes.mp hp1
          have h2 := mem_cPrimaryPrimes.mp hp2
          obtain ⟨hp_eq, hk_eq⟩ := hecke_prime_pow_unique h1.1 h1.2.1 h2.1 h2.2.1
            (Nat.succ_pos k1) (Nat.succ_pos k2) hv
          ext
          · exact hp_eq
          · omega
        · rintro ⟨⟨x, hxp⟩, ⟨p, hp, k, hxk⟩⟩
          exact ⟨⟨⟨p, hp⟩, k⟩, Subtype.ext (Subtype.ext hxk.symm)⟩
      rw [← (Equiv.ofBijective f_pk hbij).tsum_eq]
      have hterm_pk : ∀ pk : cPrimaryPrimes X × ℕ,
          ((cLambda (f_pk pk).1.1 / Real.log (cyc5Norm (f_pk pk).1.1 : ℝ) : ℝ) : ℂ) *
            hecke_grossen q χ m k1 k2 (f_pk pk).1.1 * (cyc5Norm (f_pk pk).1.1 : ℂ) ^ (-s) =
          (hecke_grossen q χ m k1 k2 pk.1.1 * (cyc5Norm pk.1.1 : ℂ) ^ (-s)) ^ (pk.2 + 1) /
            ((pk.2 + 1 : ℕ) : ℂ) := by
        rintro ⟨⟨p, hp⟩, k⟩
        have hp_spec := mem_cPrimaryPrimes.mp hp
        have hne : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp_spec.2.1.ne_zero
        have h5 := five_le_cyc5Norm_of_prime hp_spec.2.1
        have hlogp : Real.log (cyc5Norm p : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast (by omega : 1 < cyc5Norm p))).ne'
        have hdiv : cLambda (toPrimary (p ^ (k + 1))) / Real.log (cyc5Norm (toPrimary (p ^ (k + 1))) : ℝ) =
            1 / ((k + 1 : ℕ) : ℝ) := by
          rw [hecke_cLambda_prime_pow hp_spec.2.1 (Nat.succ_pos k), cyc5Norm_toPrimary,
            cyc5Norm_pow, Nat.cast_pow, Real.log_pow]
          field_simp [hlogp]
        change ((cLambda (toPrimary (p ^ (k + 1))) / Real.log (cyc5Norm (toPrimary (p ^ (k + 1))) : ℝ) : ℝ) : ℂ) *
          hecke_grossen q χ m k1 k2 (toPrimary (p ^ (k + 1))) *
          (cyc5Norm (toPrimary (p ^ (k + 1))) : ℂ) ^ (-s) = _
        rw [hdiv, hecke_grossen_of_associated q χ m k1 k2 (toPrimary_associated hne).symm,
          hecke_grossen_pow, cyc5Norm_toPrimary, cyc5Norm_pow]
        have hcpow : ((cyc5Norm p ^ (k + 1) : ℕ) : ℂ) ^ (-s) =
            ((cyc5Norm p : ℂ) ^ (-s)) ^ (k + 1) := by
          have hpos : (0 : ℝ) < (cyc5Norm p : ℝ) := by exact_mod_cast (by omega : 0 < cyc5Norm p)
          rw [Nat.cast_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
            Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos hpos (k + 1)).ne'),
            Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'),
            ← Complex.exp_nat_mul]
          congr 1
          rw [← Complex.ofReal_log (pow_nonneg hpos.le _), ← Complex.ofReal_log hpos.le, Real.log_pow]
          push_cast; ring
        rw [hcpow, mul_pow]
        push_cast; ring
      simp_rw [Equiv.ofBijective_apply, hterm_pk]
      have hsum_prod : Summable (fun pk : cPrimaryPrimes X × ℕ =>
          (hecke_grossen q χ m k1 k2 pk.1.1 * (cyc5Norm pk.1.1 : ℂ) ^ (-s)) ^ (pk.2 + 1) /
            ((pk.2 + 1 : ℕ) : ℂ)) := by
        simp_rw [← hterm_pk]
        exact (Equiv.ofBijective f_pk hbij).summable_iff.mpr (hlog_prim_sum.subtype (· ∈ PP))
      rw [hsum_prod.tsum_prod', tsum_fintype, ← Finset.sum_attach (cPrimaryPrimes X)]
      · rfl
      · intro b
        exact hsum_prod.comp_injective (fun k1 k2 h => congrArg Prod.snd h)
    rw [hpp_eq, dist_eq_norm]
    have hsplit := (hlog_prim_sum.subtype (· ∈ PP)).tsum_add_tsum_compl (hlog_prim_sum.subtype (· ∈ PPᶜ))
    have hdiff : (∑' x : PP, ((cLambda x.1.1 / Real.log (cyc5Norm x.1.1 : ℝ) : ℝ) : ℂ) *
          hecke_grossen q χ m k1 k2 x.1.1 * (cyc5Norm x.1.1 : ℂ) ^ (-s)) -
        (∑' x : {x : Cyc5 // IsPrimary x},
          ((cLambda x.1 / Real.log (cyc5Norm x.1 : ℝ) : ℝ) : ℂ) *
            hecke_grossen q χ m k1 k2 x.1 * (cyc5Norm x.1 : ℂ) ^ (-s)) =
        -(∑' x : (PPᶜ : Set {x : Cyc5 // IsPrimary x}),
          ((cLambda x.1.1 / Real.log (cyc5Norm x.1.1 : ℝ) : ℝ) : ℂ) *
            hecke_grossen q χ m k1 k2 x.1.1 * (cyc5Norm x.1.1 : ℂ) ^ (-s)) := by
      linear_combination hsplit
    rw [hdiff, norm_neg]
    -- Every x ∈ F with cLambda x ≠ 0 lies in PP!
    have hzero_on_F : ∀ x : (PPᶜ : Set {x : Cyc5 // IsPrimary x}), x.1 ∈ F →
        ((cLambda x.1.1 / Real.log (cyc5Norm x.1.1 : ℝ) : ℝ) : ℂ) *
          hecke_grossen q χ m k1 k2 x.1.1 * (cyc5Norm x.1.1 : ℂ) ^ (-s) = 0 := by
      intro ⟨x, hx_not_PP⟩ hxF
      have hlam0 : cLambda x.1 = 0 := by
        by_contra hne
        have hpos : 0 < cLambda x.1 := lt_of_le_of_ne (cLambda_nonneg x.1) (Ne.symm hne)
        obtain ⟨p0, k0, hp0, hk0, hass⟩ := (cLambda_pos_iff x.1).mp hpos
        let p := toPrimary p0
        have hp_prim : IsPrimary p := isPrimary_toPrimary hp0.ne_zero
        have hp_ass : Associated p0 p := toPrimary_associated hp0.ne_zero
        have hp_pr : Prime p := hp_ass.prime hp0
        have hpk_ass : Associated x.1 (p ^ k0) :=
          hass.trans (by rcases hp_ass with ⟨u, hu⟩; exact ⟨u ^ k0, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]⟩)
        have hx_eq : x.1 = toPrimary (p ^ k0) := by
          have h := toPrimary_eq_of_associated hpk_ass
          rwa [toPrimary_eq_self x.2] at h
        have hp_le_x : cyc5Norm p ≤ cyc5Norm x.1 := by
          rw [cyc5Norm_of_associated hpk_ass, cyc5Norm_pow]
          exact Nat.le_self_pow (by omega) _
        have hp_mem : p ∈ cPrimaryPrimes X :=
          mem_cPrimaryPrimes.mpr ⟨hp_prim, hp_pr,
            hp_le_x.trans ((Finset.le_sup (f := fun y : {y : Cyc5 // IsPrimary y} => cyc5Norm y.1) hxF).trans hX)⟩
        apply hx_not_PP
        exact ⟨p, hp_mem, k0 - 1, by rw [Nat.sub_add_cancel hk0]; exact hx_eq⟩
      simp [hlam0]
    have htail : ‖∑' x : (PPᶜ : Set {x : Cyc5 // IsPrimary x}),
          ((cLambda x.1.1 / Real.log (cyc5Norm x.1.1 : ℝ) : ℝ) : ℂ) *
            hecke_grossen q χ m k1 k2 x.1.1 * (cyc5Norm x.1.1 : ℂ) ^ (-s)‖ ≤
        ∑' x : ((F : Set {x : Cyc5 // IsPrimary x})ᶜ : Set {x : Cyc5 // IsPrimary x}),
          (cyc5Norm x.1.1 : ℝ) ^ (-s.re) := by
      refine (norm_tsum_le_tsum_norm (hlog_prim_sum.subtype _).norm).trans ?_
      have hterm_le : ∀ x : (PPᶜ : Set {x : Cyc5 // IsPrimary x}),
          ‖((cLambda x.1.1 / Real.log (cyc5Norm x.1.1 : ℝ) : ℝ) : ℂ) *
            hecke_grossen q χ m k1 k2 x.1.1 * (cyc5Norm x.1.1 : ℂ) ^ (-s)‖ ≤
          if x.1 ∈ F then 0 else (cyc5Norm x.1.1 : ℝ) ^ (-s.re) := by
        intro x
        split_ifs with hxF
        · rw [hzero_on_F x hxF, norm_zero]
        · rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hecke_cLambda_div_log_le_one x.1.1).1,
            hecke_norm_natCast_cpow _ (cyc5Norm_pos x.1.2.1) s]
          calc (cLambda x.1.1 / Real.log (cyc5Norm x.1.1 : ℝ)) * ‖hecke_grossen q χ m k1 k2 x.1.1‖ *
                (cyc5Norm x.1.1 : ℝ) ^ (-s.re)
              ≤ 1 * 1 * (cyc5Norm x.1.1 : ℝ) ^ (-s.re) := by
                gcongr
                · exact (hecke_cLambda_div_log_le_one x.1.1).2
                · exact hecke_grossen_norm_le_one q χ m k1 k2 x.1.1
            _ = (cyc5Norm x.1.1 : ℝ) ^ (-s.re) := by ring
      have hsum_ite : Summable (fun x : (PPᶜ : Set {x : Cyc5 // IsPrimary x}) =>
          if x.1 ∈ F then (0 : ℝ) else (cyc5Norm x.1.1 : ℝ) ^ (-s.re)) :=
        Summable.of_nonneg_of_le
          (fun x => by by_cases hx : x.1 ∈ F <;> simp [hx, Real.rpow_nonneg])
          (fun x => by by_cases hx : x.1 ∈ F <;> simp [hx, Real.rpow_nonneg])
          ((hecke_summable_primary_norm hs).subtype _)
      refine (Summable.tsum_le_tsum hterm_le (hlog_prim_sum.subtype _).norm hsum_ite).trans ?_
      have hsum_all : Summable (fun x : {x : Cyc5 // IsPrimary x} =>
          if x ∈ F then (0 : ℝ) else (cyc5Norm x.1 : ℝ) ^ (-s.re)) :=
        Summable.of_nonneg_of_le
          (fun x => by by_cases hx : x ∈ F <;> simp [hx, Real.rpow_nonneg])
          (fun x => by by_cases hx : x ∈ F <;> simp [hx, Real.rpow_nonneg])
          (hecke_summable_primary_norm hs)
      have hfull : ∑' x : (PPᶜ : Set {x : Cyc5 // IsPrimary x}),
            (if x.1 ∈ F then (0 : ℝ) else (cyc5Norm x.1.1 : ℝ) ^ (-s.re)) ≤
          ∑' x : {x : Cyc5 // IsPrimary x},
            (if x ∈ F then (0 : ℝ) else (cyc5Norm x.1 : ℝ) ^ (-s.re)) := by
        have hsp := (hsum_all.subtype (· ∈ PP)).tsum_add_tsum_compl (hsum_all.subtype (· ∈ PPᶜ))
        have hnn : 0 ≤ ∑' x : PP, (if x.1 ∈ F then (0 : ℝ) else (cyc5Norm x.1.1 : ℝ) ^ (-s.re)) :=
          tsum_nonneg fun x => by by_cases hx : x.1 ∈ F <;> simp [hx, Real.rpow_nonneg]
        linarith
      refine hfull.trans_eq ?_
      rw [← hecke_sum_add_tsum_compl hsum_all F]
      have hF0 : ∑ x ∈ F, (if x ∈ F then (0 : ℝ) else (cyc5Norm x.1 : ℝ) ^ (-s.re)) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [hx]
      rw [hF0, zero_add]
      refine tsum_congr fun ⟨x, hx⟩ => ?_
      have hnot : x ∉ F := hx
      simp [hnot]
    have hF_close := hF F le_rfl
    rw [Real.dist_eq, abs_lt] at hF_close
    have htot := hecke_sum_add_tsum_compl (hecke_summable_primary_norm hs) F
    linarith
  have hexp_tendsto := (Complex.continuous_exp.tendsto _).comp hlog_tendsto
  have hcongr : ∀ X : ℕ,
      Complex.exp (∑ p ∈ cPrimaryPrimes X,
        ∑' k : ℕ, (hecke_grossen q χ m k1 k2 p * (cyc5Norm p : ℂ) ^ (-s)) ^ (k + 1) /
          ((k + 1 : ℕ) : ℂ)) =
      ∏ p ∈ cPrimaryPrimes X,
        (1 - hecke_grossen q χ m k1 k2 p * (cyc5Norm p : ℂ) ^ (-s))⁻¹ := by
    intro X
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h5 := five_le_cyc5Norm_of_prime (mem_cPrimaryPrimes.mp hp).2.1
    apply hecke_exp_tsum_log_eq_inv
    rw [norm_mul, hecke_norm_natCast_cpow _ (by omega) s]
    have hrpow : (cyc5Norm p : ℝ) ^ (-s.re) < 1 := by
      have h1 : (1 : ℝ) < (cyc5Norm p : ℝ) := by exact_mod_cast (by omega : 1 < cyc5Norm p)
      simpa using Real.rpow_lt_rpow_of_exponent_lt h1 (by linarith : -s.re < 0)
    calc ‖hecke_grossen q χ m k1 k2 p‖ * (cyc5Norm p : ℝ) ^ (-s.re)
        ≤ 1 * (cyc5Norm p : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hecke_grossen_norm_le_one q χ m k1 k2 p)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (cyc5Norm p : ℝ) ^ (-s.re) := one_mul _
      _ < 1 := hrpow
  have hexp_tendsto' := hexp_tendsto.congr hcongr
  exact tendsto_nhds_unique heuler hexp_tendsto'

lemma hecke_LSeries_ne_zero (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    hecke_LSeries q χ m k1 k2 s ≠ 0 := by
  rw [hecke_LSeries_eq_exp_logSum q χ m k1 k2 hs]
  exact Complex.exp_ne_zero _

/-- Logarithmic derivative identity `-(L'/L)(s, ψ) = hecke_vonMangoldtSeries s` on `Re(s) > 1`. -/
theorem hecke_neg_logDeriv_eq_vonMangoldt (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    -(deriv (hecke_LSeries q χ m k1 k2) s / hecke_LSeries q χ m k1 k2 s) =
      hecke_vonMangoldtSeries q χ m k1 k2 s := by
  have heq_ev : hecke_LSeries q χ m k1 k2 =ᶠ[nhds s]
      (fun z => Complex.exp (hecke_logSum q χ m k1 k2 z)) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact hecke_LSeries_eq_exp_logSum q χ m k1 k2 hz
  have hd_exp : HasDerivAt (fun z => Complex.exp (hecke_logSum q χ m k1 k2 z))
      (Complex.exp (hecke_logSum q χ m k1 k2 s) * (-hecke_vonMangoldtSeries q χ m k1 k2 s)) s :=
    (hecke_hasDerivAt_logSum q χ m k1 k2 hs).cexp
  have hd : HasDerivAt (hecke_LSeries q χ m k1 k2)
      (hecke_LSeries q χ m k1 k2 s * (-hecke_vonMangoldtSeries q χ m k1 k2 s)) s := by
    rw [hecke_LSeries_eq_exp_logSum q χ m k1 k2 hs]
    exact hd_exp.congr_of_eventuallyEq heq_ev
  rw [hd.deriv, mul_div_cancel_left₀ _ (hecke_LSeries_ne_zero q χ m k1 k2 hs), neg_neg]

end Cyc5Mitsui
