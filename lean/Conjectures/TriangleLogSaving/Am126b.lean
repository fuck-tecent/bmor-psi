import Mathlib

open scoped BigOperators Real FourierTransform
open Finset MeasureTheory Set Filter Asymptotics

namespace Conjectures.TriangleLogSaving.Am126bAux

noncomputable section

private def expKern (a x : ℝ) : ℂ :=
  Complex.exp ((-(a * |x|) : ℝ) : ℂ)

private lemma fourier_expKern (a : ℝ) (ha : 0 < a) (v : ℝ) :
    𝓕 (expKern a) v = ((2 * a / (a ^ 2 + (2 * Real.pi * v) ^ 2) : ℝ) : ℂ) := by
  let b : ℝ := 2 * Real.pi * v
  let c : ℂ := (a : ℂ) - (b : ℂ) * Complex.I
  let d : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  let g : ℝ → ℂ := fun x => Complex.exp (((-2 * Real.pi * x * v : ℝ) : ℂ) * Complex.I) • expKern a x
  have hc : 0 < c.re := by simp [c, ha]
  have hd : (-d).re < 0 := by simp [d, ha]
  have hc_ne : c ≠ 0 := fun h => by rw [h, Complex.zero_re] at hc; exact lt_irrefl _ hc
  have hd_ne : d ≠ 0 := fun h => by rw [h, neg_zero, Complex.zero_re] at hd; exact lt_irrefl _ hd
  have hL : EqOn g (fun x : ℝ => Complex.exp (c * (x : ℂ))) (Iic 0) := by
    intro x hx
    simp only [g, expKern, smul_eq_mul, ← Complex.exp_add, abs_of_nonpos (Set.mem_Iic.mp hx)]
    congr 1; simp only [c, b]; push_cast; ring
  have hR : EqOn g (fun x : ℝ => Complex.exp (-d * (x : ℂ))) (Ioi 0) := by
    intro x hx
    simp only [g, expKern, smul_eq_mul, ← Complex.exp_add, abs_of_pos (Set.mem_Ioi.mp hx)]
    congr 1; simp only [d, b]; push_cast; ring
  have hiL : IntegrableOn g (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic hc 0).congr_fun hL.symm measurableSet_Iic
  have hiR : IntegrableOn g (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hd 0).congr_fun hR.symm measurableSet_Ioi
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi 0) :=
    disjoint_left.mpr fun x h1 h2 => not_lt_of_ge (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)
  have hsum := setIntegral_union hdisj measurableSet_Ioi hiL hiR
  rw [Iic_union_Ioi, setIntegral_univ] at hsum
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x : ℝ, g x) = _
  rw [hsum, setIntegral_congr_fun measurableSet_Iic hL, setIntegral_congr_fun measurableSet_Ioi hR,
    integral_exp_mul_complex_Iic hc, integral_exp_mul_complex_Ioi hd]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  rw [div_add_div _ _ hc_ne hd_ne]
  have hprod : c * d = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    dsimp only [c, d]
    rw [mul_comm, ← sq_sub_sq, mul_pow, Complex.I_sq]
    ring
  rw [hprod]
  push_cast
  dsimp only [c, d, b]
  push_cast
  ring

private lemma expKern_decay (L : ℝ) (hL : 2 ≤ L) :
    expKern (2 * L) =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2 : ℝ)) := by
  have hL_pos : 0 < L := by linarith
  refine isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with x hx
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  rw [expKern, Complex.norm_exp, Complex.ofReal_re, Real.exp_neg,
    Real.norm_eq_abs, Real.rpow_neg hx_pos.le, Real.rpow_two,
    abs_of_pos (by positivity : 0 < (|x| ^ 2)⁻¹)]
  have h := Real.pow_div_factorial_le_exp |x| hx_pos.le 2
  norm_num [Nat.factorial] at h
  have h1 : x ^ 2 / 2 ≤ Real.exp (2 * L * |x|) :=
    h.trans (Real.exp_le_exp.mpr (by nlinarith))
  rw [sq_abs, inv_eq_one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma fourier_expKern_decay (L : ℝ) (hL : 2 ≤ L) :
    𝓕 (expKern (2 * L)) =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2 : ℝ)) := by
  have hL_pos : 0 < L := by linarith
  refine isBigO_iff.mpr ⟨4 * L, ?_⟩
  filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with x hx
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  rw [fourier_expKern _ (by positivity), Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), Real.norm_eq_abs, Real.rpow_neg hx_pos.le, Real.rpow_two,
    abs_of_pos (by positivity), ← div_eq_mul_inv, sq_abs, show 2 * (2 * L) = 4 * L by ring]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have hpi : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right hpi (sq_nonneg x)]

private lemma poisson_exp_zero (L : ℝ) (hL : 2 ≤ L) :
    HasSum (fun k : ℤ => 4 * Real.cos (2 * Real.pi / L * (k : ℝ) * 0) /
        (4 + (2 * Real.pi / L * (k : ℝ)) ^ 2))
      (L * ∑' m : ℤ, Real.exp (-2 * |(0 : ℝ) - (m : ℝ) * L|)) := by
  have hL_pos : 0 < L := by linarith
  have hft_sum : Summable (fun k : ℤ => 𝓕 (expKern (2 * L)) (k : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
      ((fourier_expKern_decay L hL).comp_tendsto Int.tendsto_coe_cofinite)
  have hcont : Continuous (expKern (2 * L)) := by
    unfold expKern; fun_prop
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    hcont (by norm_num : (1 : ℝ) < 2) (expKern_decay L hL) hft_sum 0
  have hf0 : ∀ k : ℤ, fourier k (↑(0 : ℝ) : UnitAddCircle) = 1 := fun k => by
    rw [fourier_coe_apply]; simp
  have hlhs : (∑' m : ℤ, expKern (2 * L) ((0 : ℝ) + (m : ℝ))) =
      Complex.ofReal (∑' m : ℤ, Real.exp (-2 * |(0 : ℝ) - (m : ℝ) * L|)) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun m => ?_
    simp only [expKern, zero_add, zero_sub, abs_neg, abs_mul, abs_of_pos hL_pos, Complex.ofReal_exp]
    congr 2; ring
  have hrhs_pt : ∀ k : ℤ, 𝓕 (expKern (2 * L)) (k : ℝ) =
      Complex.ofReal (4 / (4 + (2 * Real.pi / L * (k : ℝ)) ^ 2) / L) := by
    intro k
    rw [fourier_expKern _ (by positivity)]
    congr 1
    field_simp [ne_of_gt hL_pos]
    ring
  have hsum_real : Summable (fun k : ℤ => 4 / (4 + (2 * Real.pi / L * (k : ℝ)) ^ 2) / L) := by
    have h1 := Complex.hasSum_re hft_sum.hasSum
    refine h1.summable.congr fun k => ?_
    rw [hrhs_pt k, Complex.ofReal_re]
  have heq : (∑' m : ℤ, Real.exp (-2 * |(0 : ℝ) - (m : ℝ) * L|)) =
      ∑' k : ℤ, 4 / (4 + (2 * Real.pi / L * (k : ℝ)) ^ 2) / L := by
    have hpois' : Complex.ofReal (∑' m : ℤ, Real.exp (-2 * |(0 : ℝ) - (m : ℝ) * L|)) =
        Complex.ofReal (∑' k : ℤ, 4 / (4 + (2 * Real.pi / L * (k : ℝ)) ^ 2) / L) := by
      rw [← hlhs, hpois, Complex.ofReal_tsum]
      refine tsum_congr fun k => ?_
      rw [hf0 k, mul_one, hrhs_pt k]
    exact Complex.ofReal_injective hpois'
  have hhs := (hsum_real.hasSum.mul_left L)
  rw [← heq] at hhs
  refine hhs.congr_fun fun k => ?_
  simp only [mul_zero, Real.cos_zero, mul_one]
  field_simp [ne_of_gt hL_pos]

private lemma sum_inv_sq_Ico_le (M K : ℕ) (hM : 2 ≤ M) :
    ∑ n ∈ Finset.Ico M K, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 / (M : ℝ) := by
  by_cases hMK : M ≤ K
  · have hstep : ∀ n ∈ Finset.Ico M K,
        (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
      intro n hn
      simp only [Finset.mem_Ico] at hn
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hpos1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hpos2 : (0 : ℝ) < (n : ℝ) := by linarith
      have heq : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
        field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
        ring
      rw [heq]
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      nlinarith
    have htele : ∀ K', M ≤ K' → ∑ n ∈ Finset.Ico M K', (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
        1 / ((M : ℝ) - 1) - 1 / ((K' : ℝ) - 1) := by
      intro K' hMK'
      induction K', hMK' using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk, ih]
        have hk1 : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
        rw [hk1]
        ring
    calc
      ∑ n ∈ Finset.Ico M K, (1 : ℝ) / (n : ℝ) ^ 2
          ≤ ∑ n ∈ Finset.Ico M K, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := Finset.sum_le_sum hstep
      _ = 1 / ((M : ℝ) - 1) - 1 / ((K : ℝ) - 1) := htele K hMK
      _ ≤ 1 / ((M : ℝ) - 1) := by
            have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_trans hM hMK)
            have : (0 : ℝ) ≤ 1 / ((K : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
            linarith
      _ ≤ 2 / (M : ℝ) := by
            have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            linarith
  · have : Finset.Ico M K = ∅ := Finset.Ico_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    positivity

private lemma tsum_inv_sq_shift_le (K : ℕ) (hK : 2 ≤ K) :
    Summable (fun m : ℕ => (1 : ℝ) / ((K + m : ℕ) : ℝ) ^ 2) ∧
    (∑' m : ℕ, (1 : ℝ) / ((K + m : ℕ) : ℝ) ^ 2) ≤ 2 / (K : ℝ) := by
  have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N, (1 : ℝ) / ((K + m : ℕ) : ℝ) ^ 2 ≤ 2 / (K : ℝ) := by
    intro N
    have hbij : ∑ m ∈ Finset.range N, (1 : ℝ) / ((K + m : ℕ) : ℝ) ^ 2 =
        ∑ n ∈ Finset.Ico K (K + N), (1 : ℝ) / (n : ℝ) ^ 2 := by
      refine Finset.sum_bij (fun m _ => K + m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range, Finset.mem_Ico] at hm ⊢; omega
      · intro m1 _ m2 _ h; omega
      · intro n hn
        simp only [Finset.mem_Ico] at hn
        exact ⟨n - K, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij]
    exact sum_inv_sq_Ico_le K (K + N) hK
  have hsum : Summable (fun m : ℕ => (1 : ℝ) / ((K + m : ℕ) : ℝ) ^ 2) :=
    summable_of_sum_range_le (fun _ => by positivity) hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

private lemma harmonic_sub_log_abs_le (M K : ℕ) (hM : 1 ≤ M) (hMK : M ≤ K) :
    |(∑ n ∈ Finset.Ico M K, (1 : ℝ) / (n : ℝ)) - Real.log ((K : ℝ) / (M : ℝ))| ≤ 1 := by
  have hlog_step : ∀ n : ℕ, 1 ≤ n →
      1 / ((n : ℝ) + 1) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ∧
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    constructor
    · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) by positivity)
      rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt (by linarith))] at h1
      have h2 : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < (n : ℝ) + 1)]
        ring
      linarith
    · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ) by positivity)
      rw [Real.log_div (ne_of_gt (by linarith)) (ne_of_gt hn_pos)] at h1
      have h2 : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
        field_simp [ne_of_gt hn_pos]
        ring
      linarith
  have htele : ∑ n ∈ Finset.Ico M K, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
      Real.log ((K : ℝ) / (M : ℝ)) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    rw [Real.log_div (ne_of_gt hK_pos) (ne_of_gt hM_pos)]
    have hsum : ∀ K', M ≤ K' →
        ∑ n ∈ Finset.Ico M K', (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
          Real.log (K' : ℝ) - Real.log (M : ℝ) := by
      intro K' hMK'
      induction K', hMK' using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk, ih]
        ring
    exact hsum K hMK
  have hlo : Real.log ((K : ℝ) / (M : ℝ)) ≤ ∑ n ∈ Finset.Ico M K, (1 : ℝ) / (n : ℝ) := by
    rw [← htele]
    refine Finset.sum_le_sum fun n hn => ?_
    simp only [Finset.mem_Ico] at hn
    exact (hlog_step n (by omega)).2
  have hhi : ∑ n ∈ Finset.Ico M K, (1 : ℝ) / (n : ℝ) ≤ Real.log ((K : ℝ) / (M : ℝ)) + 1 := by
    have h1 : ∑ n ∈ Finset.Ico M K, (1 : ℝ) / ((n : ℝ) + 1) ≤ Real.log ((K : ℝ) / (M : ℝ)) := by
      rw [← htele]
      refine Finset.sum_le_sum fun n hn => ?_
      simp only [Finset.mem_Ico] at hn
      exact (hlog_step n (by omega)).1
    have hdiff : (∑ n ∈ Finset.Ico M K, (1 : ℝ) / (n : ℝ)) -
        (∑ n ∈ Finset.Ico M K, (1 : ℝ) / ((n : ℝ) + 1)) ≤ 1 := by
      rw [← Finset.sum_sub_distrib]
      have hsub : ∀ K', M ≤ K' →
          ∑ n ∈ Finset.Ico M K', ((1 : ℝ) / (n : ℝ) - 1 / ((n : ℝ) + 1)) =
            1 / (M : ℝ) - 1 / (K' : ℝ) := by
        intro K' hMK'
        induction K', hMK' using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Ico_succ_top hk, ih]
          push_cast
          ring
      rw [hsub K hMK]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have h1M : 1 / (M : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; exact hM1
      have h1K : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
      linarith
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma pair_sum_zero_eq (K : ℕ) (a : ℕ → ℝ) :
    (∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K, a (Int.natAbs ((j : ℤ) - (k : ℤ)))) =
      (K : ℝ) * a 0 + 2 * ∑ n ∈ Finset.Ico 1 K, ((K - n : ℕ) : ℝ) * a n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hrow : ∀ j ∈ Finset.range K,
        (∑ k ∈ Finset.range (K + 1), a (Int.natAbs ((j : ℤ) - (k : ℤ)))) =
          (∑ k ∈ Finset.range K, a (Int.natAbs ((j : ℤ) - (k : ℤ)))) + a (K - j) := by
      intro j hj
      rw [Finset.sum_range_succ]
      congr 2
      have hjK : j < K := Finset.mem_range.mp hj
      omega
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ih]
    rw [Finset.sum_range_succ]
    have hdiag : Int.natAbs ((K : ℤ) - (K : ℤ)) = 0 := by simp
    rw [hdiag]
    have hlast : ∑ k ∈ Finset.range K, a (Int.natAbs ((K : ℤ) - (k : ℤ))) =
        ∑ j ∈ Finset.range K, a (K - j) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkK : k < K := Finset.mem_range.mp hk
      congr 1
      omega
    rw [hlast]
    have hbij : ∑ j ∈ Finset.range K, a (K - j) = ∑ n ∈ Finset.Ico 1 (K + 1), a n := by
      refine Finset.sum_bij (fun j _ => K - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 h
        simp only [Finset.mem_range] at hj1 hj2; omega
      · intro n hn
        simp only [Finset.mem_Ico] at hn
        exact ⟨K - n, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij]
    have hstep : ∑ n ∈ Finset.Ico 1 (K + 1), ((K + 1 - n : ℕ) : ℝ) * a n =
        (∑ n ∈ Finset.Ico 1 K, ((K - n : ℕ) : ℝ) * a n) + ∑ n ∈ Finset.Ico 1 (K + 1), a n := by
      cases K with
      | zero => simp
      | succ K' =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ K' + 1)]
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ K' + 1)]
        have h1 : ∀ n ∈ Finset.Ico 1 (K' + 1),
            ((K' + 1 + 1 - n : ℕ) : ℝ) * a n = ((K' + 1 - n : ℕ) : ℝ) * a n + a n := by
          intro n hn
          simp only [Finset.mem_Ico] at hn
          have : K' + 1 + 1 - n = (K' + 1 - n) + 1 := by omega
          rw [this]
          push_cast
          ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        simp
        ring
    rw [hstep]
    push_cast
    ring

private lemma tsum_int_even_eq {f : ℕ → ℝ} {S : ℝ}
    (hf : HasSum (fun k : ℤ => f (Int.natAbs k)) S) :
    Summable f ∧ S = f 0 + 2 * (∑' n : ℕ, f (n + 1)) := by
  have hsum_int : Summable (fun k : ℤ => f (Int.natAbs k)) := hf.summable
  have hsum_nat : Summable f := by
    have h1 := hsum_int.comp_injective (show Function.Injective (fun n : ℕ => (n : ℤ)) from
      fun _ _ h => Int.ofNat.inj h)
    simpa [Function.comp_def] using h1
  have hsum_succ : Summable (fun n : ℕ => f (n + 1)) :=
    hsum_nat.comp_injective (fun _ _ h => Nat.succ.inj h)
  refine ⟨hsum_nat, ?_⟩
  rw [← hf.tsum_eq]
  have hneg_fn : (fun n : ℕ => f (Int.natAbs (-((n : ℤ) + 1)))) = (fun n : ℕ => f (n + 1)) := by
    funext n
    congr 1
  have hsplit := tsum_of_nat_of_neg_add_one (f := fun k : ℤ => f (Int.natAbs k))
    (by simpa using hsum_nat)
    (by rw [hneg_fn]; exact hsum_succ)
  rw [hsplit]
  have hpos : (∑' n : ℕ, f (Int.natAbs (n : ℤ))) = f 0 + ∑' n : ℕ, f (n + 1) := by
    have hrew : (fun n : ℕ => f (Int.natAbs (n : ℤ))) = f := by funext n; simp
    rw [hrew, hsum_nat.tsum_eq_zero_add]
  rw [hpos, hneg_fn]
  ring

private lemma tail_bound (L : ℝ) (K : ℕ) (hL : 2 ≤ L) (hLK : L ≤ K)
    (ha_sum : Summable (fun n : ℕ => 4 / (4 + ((2 * Real.pi / L) * (n : ℝ)) ^ 2))) :
    0 ≤ 2 * (K : ℝ) * (∑' m : ℕ, 4 / (4 + ((2 * Real.pi / L) * ((K + m : ℕ) : ℝ)) ^ 2)) ∧
    2 * (K : ℝ) * (∑' m : ℕ, 4 / (4 + ((2 * Real.pi / L) * ((K + m : ℕ) : ℝ)) ^ 2)) ≤ L ^ 2 := by
  set d : ℝ := 2 * Real.pi / L
  have hL_pos : 0 < L := by linarith
  have hK2 : 2 ≤ K := by
    have : (2 : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast this
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hd_pos : 0 < d := by positivity
  have h4_div_d2 : 4 / d ^ 2 = (L / Real.pi) ^ 2 := by
    dsimp only [d]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [ne_of_gt hL_pos, hpi]
    ring
  refine ⟨?_, ?_⟩
  · have : 0 ≤ ∑' m : ℕ, 4 / (4 + (d * ((K + m : ℕ) : ℝ)) ^ 2) :=
      tsum_nonneg fun m => by positivity
    positivity
  · obtain ⟨hinv_sum, hinv_le⟩ := tsum_inv_sq_shift_le K hK2
    have ha_shift_sum : Summable (fun m : ℕ => 4 / (4 + (d * ((K + m : ℕ) : ℝ)) ^ 2)) :=
      ha_sum.comp_injective (fun _ _ h => Nat.add_left_cancel h)
    have hle_pt : ∀ m : ℕ, 4 / (4 + (d * ((K + m : ℕ) : ℝ)) ^ 2) ≤
        (L / Real.pi) ^ 2 * (1 / ((K + m : ℕ) : ℝ) ^ 2) := by
      intro m
      have hkm_pos : (0 : ℝ) < ((K + m : ℕ) : ℝ) := by positivity
      calc
        4 / (4 + (d * ((K + m : ℕ) : ℝ)) ^ 2)
            ≤ 4 / (d * ((K + m : ℕ) : ℝ)) ^ 2 :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        _ = (4 / d ^ 2) * (1 / ((K + m : ℕ) : ℝ) ^ 2) := by
              rw [mul_pow]; field_simp [ne_of_gt hd_pos, ne_of_gt hkm_pos]
        _ = (L / Real.pi) ^ 2 * (1 / ((K + m : ℕ) : ℝ) ^ 2) := by rw [h4_div_d2]
    have htsum_le : (∑' m : ℕ, 4 / (4 + (d * ((K + m : ℕ) : ℝ)) ^ 2)) ≤
        (L / Real.pi) ^ 2 * (2 / (K : ℝ)) := by
      calc
        (∑' m : ℕ, 4 / (4 + (d * ((K + m : ℕ) : ℝ)) ^ 2))
            ≤ ∑' m : ℕ, (L / Real.pi) ^ 2 * (1 / ((K + m : ℕ) : ℝ) ^ 2) :=
              ha_shift_sum.tsum_le_tsum hle_pt (hinv_sum.mul_left _)
        _ = (L / Real.pi) ^ 2 * ∑' m : ℕ, (1 : ℝ) / ((K + m : ℕ) : ℝ) ^ 2 := tsum_mul_left
        _ ≤ (L / Real.pi) ^ 2 * (2 / (K : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    have h1 : 2 * (K : ℝ) * (∑' m : ℕ, 4 / (4 + (d * ((K + m : ℕ) : ℝ)) ^ 2)) ≤
        4 * (L / Real.pi) ^ 2 := by
      have := mul_le_mul_of_nonneg_left htsum_le (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ))
      have hsimp : 2 * (K : ℝ) * ((L / Real.pi) ^ 2 * (2 / (K : ℝ))) = 4 * (L / Real.pi) ^ 2 := by
        field_simp [ne_of_gt hK_pos]
        ring
      linarith
    have h2 : 4 * (L / Real.pi) ^ 2 ≤ L ^ 2 := by
      rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < Real.pi ^ 2)]
      nlinarith [sq_nonneg L]
    linarith

private lemma high_bound (L : ℝ) (M K : ℕ) (hL : 2 ≤ L) (hLM : L ≤ (M : ℝ)) :
    0 ≤ 2 * (L / Real.pi) ^ 2 * (∑ n ∈ Finset.Ico M K, (1 : ℝ) / (n : ℝ)) -
        2 * ∑ n ∈ Finset.Ico M K, (n : ℝ) * (4 / (4 + ((2 * Real.pi / L) * (n : ℝ)) ^ 2)) ∧
    2 * (L / Real.pi) ^ 2 * (∑ n ∈ Finset.Ico M K, (1 : ℝ) / (n : ℝ)) -
        2 * ∑ n ∈ Finset.Ico M K, (n : ℝ) * (4 / (4 + ((2 * Real.pi / L) * (n : ℝ)) ^ 2)) ≤ L ^ 2 := by
  set d : ℝ := 2 * Real.pi / L
  have hL_pos : 0 < L := by linarith
  have hd_pos : 0 < d := by positivity
  have hM2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have h4_div_d2 : 4 / d ^ 2 = (L / Real.pi) ^ 2 := by
    dsimp only [d]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [ne_of_gt hL_pos, hpi]
    ring
  have hrew : 2 * (L / Real.pi) ^ 2 * (∑ n ∈ Finset.Ico M K, (1 : ℝ) / (n : ℝ)) -
        2 * ∑ n ∈ Finset.Ico M K, (n : ℝ) * (4 / (4 + (d * (n : ℝ)) ^ 2)) =
      ∑ n ∈ Finset.Ico M K,
        (2 * (L / Real.pi) ^ 2 * (1 / (n : ℝ)) - 2 * ((n : ℝ) * (4 / (4 + (d * (n : ℝ)) ^ 2)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hrew]
  have hterm : ∀ n ∈ Finset.Ico M K,
      0 ≤ 2 * (L / Real.pi) ^ 2 * (1 / (n : ℝ)) - 2 * ((n : ℝ) * (4 / (4 + (d * (n : ℝ)) ^ 2))) ∧
      2 * (L / Real.pi) ^ 2 * (1 / (n : ℝ)) - 2 * ((n : ℝ) * (4 / (4 + (d * (n : ℝ)) ^ 2))) ≤
        2 * (L / Real.pi) ^ 4 / (M : ℝ) * (1 / (n : ℝ) ^ 2) := by
    intro n hn
    simp only [Finset.mem_Ico] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hdiff_eq : 2 * (L / Real.pi) ^ 2 * (1 / (n : ℝ)) -
          2 * ((n : ℝ) * (4 / (4 + (d * (n : ℝ)) ^ 2))) =
        32 / (d ^ 2 * (n : ℝ) * (4 + (d * (n : ℝ)) ^ 2)) := by
      rw [← h4_div_d2]
      field_simp [ne_of_gt hd_pos, ne_of_gt hn_pos,
        ne_of_gt (by positivity : (0 : ℝ) < 4 + (d * (n : ℝ)) ^ 2)]
      ring
    rw [hdiff_eq]
    refine ⟨by positivity, ?_⟩
    calc
      32 / (d ^ 2 * (n : ℝ) * (4 + (d * (n : ℝ)) ^ 2))
          ≤ 32 / (d ^ 2 * (n : ℝ) * (d * (n : ℝ)) ^ 2) := by
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            have h1 : (d * (n : ℝ)) ^ 2 ≤ 4 + (d * (n : ℝ)) ^ 2 := by linarith
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * (4 / d ^ 2) ^ 2 / (n : ℝ) * (1 / (n : ℝ) ^ 2) := by
            field_simp [ne_of_gt hd_pos, ne_of_gt hn_pos]
            ring
      _ = 2 * (L / Real.pi) ^ 4 / (n : ℝ) * (1 / (n : ℝ) ^ 2) := by
            rw [h4_div_d2]; ring
      _ ≤ 2 * (L / Real.pi) ^ 4 / (M : ℝ) * (1 / (n : ℝ) ^ 2) := by
            gcongr
  refine ⟨Finset.sum_nonneg fun n hn => (hterm n hn).1, ?_⟩
  calc
    ∑ n ∈ Finset.Ico M K,
        (2 * (L / Real.pi) ^ 2 * (1 / (n : ℝ)) - 2 * ((n : ℝ) * (4 / (4 + (d * (n : ℝ)) ^ 2))))
        ≤ ∑ n ∈ Finset.Ico M K, (2 * (L / Real.pi) ^ 4 / (M : ℝ) * (1 / (n : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun n hn => (hterm n hn).2
    _ = 2 * (L / Real.pi) ^ 4 / (M : ℝ) * ∑ n ∈ Finset.Ico M K, (1 : ℝ) / (n : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
    _ ≤ 2 * (L / Real.pi) ^ 4 / (M : ℝ) * (2 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le M K hM2) (by positivity)
    _ = 4 * (L / Real.pi) ^ 4 / (M : ℝ) ^ 2 := by ring
    _ ≤ 4 * (L / Real.pi) ^ 4 / L ^ 2 := by gcongr
    _ = 4 / Real.pi ^ 4 * L ^ 2 := by
          rw [div_pow]
          field_simp [ne_of_gt hL_pos, ne_of_gt Real.pi_pos]
    _ ≤ L ^ 2 := by
          have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have hpi4 : (4 : ℝ) ≤ Real.pi ^ 4 := by
            have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
            nlinarith
          have hfrac : 4 / Real.pi ^ 4 ≤ 1 := (div_le_one (by positivity)).mpr hpi4
          nlinarith [sq_nonneg L]

private lemma harm_log_bound (L : ℝ) (M K : ℕ) (hL : 2 ≤ L) (hLM : L ≤ (M : ℝ))
    (hML1 : (M : ℝ) < L + 1) (hMK : M ≤ K) :
    |2 * (L / Real.pi) ^ 2 * (∑ n ∈ Finset.Ico M K, (1 : ℝ) / (n : ℝ)) -
      2 * (L / Real.pi) ^ 2 * Real.log ((K : ℝ) / L)| ≤ L ^ 2 := by
  have hL_pos : 0 < L := by linarith
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < M) hMK)
  have h1 := harmonic_sub_log_abs_le M K hM1 hMK
  have hlog_shift : 0 ≤ Real.log ((K : ℝ) / L) - Real.log ((K : ℝ) / (M : ℝ)) ∧
      Real.log ((K : ℝ) / L) - Real.log ((K : ℝ) / (M : ℝ)) ≤ 1 := by
    have heq : Real.log ((K : ℝ) / L) - Real.log ((K : ℝ) / (M : ℝ)) = Real.log ((M : ℝ) / L) := by
      rw [Real.log_div (ne_of_gt hK_pos) (ne_of_gt hL_pos),
        Real.log_div (ne_of_gt hK_pos) (ne_of_gt hM_pos),
        Real.log_div (ne_of_gt hM_pos) (ne_of_gt hL_pos)]
      ring
    rw [heq]
    refine ⟨Real.log_nonneg ((one_le_div hL_pos).mpr hLM), ?_⟩
    have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (M : ℝ) / L by positivity)
    have hfrac : (M : ℝ) / L - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hL_pos]
      linarith
    linarith
  have htot : |(∑ n ∈ Finset.Ico M K, (1 : ℝ) / (n : ℝ)) - Real.log ((K : ℝ) / L)| ≤ 2 := by
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  have hfac : 2 * (L / Real.pi) ^ 2 * (∑ n ∈ Finset.Ico M K, (1 : ℝ) / (n : ℝ)) -
      2 * (L / Real.pi) ^ 2 * Real.log ((K : ℝ) / L) =
      (2 * (L / Real.pi) ^ 2) * ((∑ n ∈ Finset.Ico M K, (1 : ℝ) / (n : ℝ)) - Real.log ((K : ℝ) / L)) := by
    ring
  rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  have hcoeff : 4 * (L / Real.pi) ^ 2 ≤ L ^ 2 := by
    rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < Real.pi ^ 2)]
    nlinarith [sq_nonneg L]
  have hmul : 2 * (L / Real.pi) ^ 2 *
      |(∑ n ∈ Finset.Ico M K, (1 : ℝ) / (n : ℝ)) - Real.log ((K : ℝ) / L)| ≤
      2 * (L / Real.pi) ^ 2 * 2 :=
    mul_le_mul_of_nonneg_left htot (by positivity)
  linarith

theorem main
    (hseries : ∀ (L : ℝ), 2 ≤ L →
      HasSum (fun k : ℤ => 4 * Real.cos (2 * Real.pi / L * (k : ℝ) * 0) /
          (4 + (2 * Real.pi / L * (k : ℝ)) ^ 2))
        (L * ∑' m : ℤ, Real.exp (-2 * |(0 : ℝ) - (m : ℝ) * L|))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (K : ℕ), 2 ≤ L → L ≤ K →
      let d := 2 * Real.pi / L
      let F := fun s : ℝ => ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
        4 * Real.cos (d * ((j : ℝ) - k) * s) / (4 + (d * ((j : ℝ) - k)) ^ 2)
      let w := fun (s : ℝ) (m : ℤ) => Real.exp (-2 * |s - (m : ℝ) * L|)
      let D := fun s : ℝ => K * L * (∑' m : ℤ, w s m) - F s
      |D 0 - 2 * (L / Real.pi) ^ 2 * Real.log ((K : ℝ) / L)| ≤ C * L ^ 2 := by
  refine ⟨20, by norm_num, fun L K hL hLK => ?_⟩
  dsimp only
  set d : ℝ := 2 * Real.pi / L
  have hL_pos : 0 < L := by linarith
  have hK2 : 2 ≤ K := by
    have : (2 : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast this
  let a : ℕ → ℝ := fun n => 4 / (4 + (d * (n : ℝ)) ^ 2)
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n => by dsimp only [a]; positivity
  have hser0 : HasSum (fun k : ℤ => a (Int.natAbs k))
      (L * ∑' m : ℤ, Real.exp (-2 * |(0 : ℝ) - (m : ℝ) * L|)) := by
    have h := hseries L hL
    refine h.congr_fun fun k => ?_
    simp only [mul_zero, Real.cos_zero, mul_one, a, d]
    have hsq : ((Int.natAbs k : ℕ) : ℝ) ^ 2 = (k : ℝ) ^ 2 := by simp
    congr 2
    rw [mul_pow, mul_pow, hsq]
  obtain ⟨ha_sum, hLW⟩ := tsum_int_even_eq hser0
  have hF0 : (∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
        4 * Real.cos (d * ((j : ℝ) - (k : ℝ)) * 0) / (4 + (d * ((j : ℝ) - (k : ℝ))) ^ 2)) =
      (K : ℝ) * a 0 + 2 * ∑ n ∈ Finset.Ico 1 K, ((K - n : ℕ) : ℝ) * a n := by
    have hrew : (∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
          4 * Real.cos (d * ((j : ℝ) - (k : ℝ)) * 0) / (4 + (d * ((j : ℝ) - (k : ℝ))) ^ 2)) =
        ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K, a (Int.natAbs ((j : ℤ) - (k : ℤ))) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [mul_zero, Real.cos_zero, mul_one, a]
      have hsq : ((Int.natAbs ((j : ℤ) - (k : ℤ)) : ℕ) : ℝ) ^ 2 = ((j : ℝ) - (k : ℝ)) ^ 2 := by
        simp
      congr 2
      rw [mul_pow, mul_pow, hsq]
    rw [hrew]
    exact pair_sum_zero_eq K a
  have ha_succ_sum : Summable (fun n : ℕ => a (n + 1)) :=
    ha_sum.comp_injective (fun _ _ h => Nat.succ.inj h)
  have hsplit_tsum : (∑' n : ℕ, a (n + 1)) =
      (∑ n ∈ Finset.Ico 1 K, a n) + (∑' m : ℕ, a (K + m)) := by
    have h1 := ha_succ_sum.sum_add_tsum_nat_add (K - 1)
    rw [← h1]
    congr 1
    · refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
      · intro i1 _ i2 _ h; omega
      · intro n hn
        simp only [Finset.mem_Ico] at hn
        exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    · congr 1; funext m; congr 1; omega
  have hD0_eq :
      (K : ℝ) * L * (∑' m : ℤ, Real.exp (-2 * |(0 : ℝ) - (m : ℝ) * L|)) -
        (∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
          4 * Real.cos (d * ((j : ℝ) - (k : ℝ)) * 0) / (4 + (d * ((j : ℝ) - (k : ℝ))) ^ 2)) =
      2 * (∑ n ∈ Finset.Ico 1 K, (n : ℝ) * a n) + 2 * (K : ℝ) * (∑' m : ℕ, a (K + m)) := by
    rw [mul_assoc, hLW, hF0, hsplit_tsum]
    have hsub : (K : ℝ) * (∑ n ∈ Finset.Ico 1 K, a n) -
        ∑ n ∈ Finset.Ico 1 K, ((K - n : ℕ) : ℝ) * a n =
        ∑ n ∈ Finset.Ico 1 K, (n : ℝ) * a n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_Ico] at hn
      rw [Nat.cast_sub (by omega : n ≤ K)]
      ring
    linarith
  rw [hD0_eq]
  obtain ⟨htail_nn, htail_le⟩ := tail_bound L K hL hLK ha_sum
  set M : ℕ := ⌈L⌉₊
  have hLM : L ≤ (M : ℝ) := Nat.le_ceil L
  have hML1 : (M : ℝ) < L + 1 := Nat.ceil_lt_add_one hL_pos.le
  have hM2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have hMK : M ≤ K := Nat.ceil_le.mpr hLK
  have hsplit_main : (∑ n ∈ Finset.Ico 1 K, (n : ℝ) * a n) =
      (∑ n ∈ Finset.Ico 1 M, (n : ℝ) * a n) + (∑ n ∈ Finset.Ico M K, (n : ℝ) * a n) :=
    (Finset.sum_Ico_consecutive (fun n => (n : ℝ) * a n) (by omega) hMK).symm
  have hlow_nn : 0 ≤ 2 * ∑ n ∈ Finset.Ico 1 M, (n : ℝ) * a n := by
    have : 0 ≤ ∑ n ∈ Finset.Ico 1 M, (n : ℝ) * a n :=
      Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg n) (ha_nonneg n)
    linarith
  have hlow_le : 2 * ∑ n ∈ Finset.Ico 1 M, (n : ℝ) * a n ≤ 6 * L ^ 2 := by
    have hpt : ∀ n ∈ Finset.Ico 1 M, (n : ℝ) * a n ≤ (M : ℝ) := by
      intro n hn
      simp only [Finset.mem_Ico] at hn
      have ha1 : a n ≤ 1 := by
        dsimp only [a]
        rw [div_le_one (by positivity)]
        nlinarith
      have hnM : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : n ≤ M)
      nlinarith
    have hsum_le : ∑ n ∈ Finset.Ico 1 M, (n : ℝ) * a n ≤ (M : ℝ) ^ 2 := by
      calc
        ∑ n ∈ Finset.Ico 1 M, (n : ℝ) * a n
            ≤ ∑ _n ∈ Finset.Ico 1 M, (M : ℝ) := Finset.sum_le_sum hpt
        _ = ((M - 1 : ℕ) : ℝ) * (M : ℝ) := by simp
        _ ≤ (M : ℝ) * (M : ℝ) := by gcongr; exact_mod_cast Nat.sub_le M 1
        _ = (M : ℝ) ^ 2 := by ring
    nlinarith
  obtain ⟨hhi1, hhi2⟩ := high_bound L M K hL hLM
  obtain ⟨hhl1, hhl2⟩ := abs_le.mp (harm_log_bound L M K hL hLM hML1 hMK)
  rw [hsplit_main, mul_add]
  rw [abs_le]
  constructor <;> linarith

theorem am126b :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (K : ℕ), 2 ≤ L → L ≤ K →
      let d := 2 * Real.pi / L
      let F := fun s : ℝ => ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
        4 * Real.cos (d * ((j : ℝ) - k) * s) / (4 + (d * ((j : ℝ) - k)) ^ 2)
      let w := fun (s : ℝ) (m : ℤ) => Real.exp (-2 * |s - (m : ℝ) * L|)
      let D := fun s : ℝ => K * L * (∑' m : ℤ, w s m) - F s
      |D 0 - 2 * (L / Real.pi) ^ 2 * Real.log ((K : ℝ) / L)| ≤ C * L ^ 2 :=
  main poisson_exp_zero

end

end Conjectures.TriangleLogSaving.Am126bAux

theorem Conjectures.TriangleLogSaving.Am126b : (open MeasureTheory in
open scoped Classical in
∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (K : ℕ), 2 ≤ L → L ≤ K →
 let d := 2*Real.pi/L
 let F := fun s : ℝ => ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
   4*Real.cos (d*((j:ℝ)-k)*s)/(4+(d*((j:ℝ)-k))^2)
 let w := fun (s : ℝ) (m : ℤ) => Real.exp (-2*|s-(m:ℝ)*L|)
 let D := fun s : ℝ => K*L*(∑' m : ℤ, w s m) - F s
 |D 0 - 2*(L/Real.pi)^2*Real.log ((K:ℝ)/L)| ≤ C*L^2) :=
  Conjectures.TriangleLogSaving.Am126bAux.am126b
