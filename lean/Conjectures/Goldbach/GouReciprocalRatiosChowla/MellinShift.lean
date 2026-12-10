import Mathlib
import Conjectures.Goldbach.GouReciprocalRatiosChowla.ZetaInv
import Conjectures.Goldbach.GouReciprocalRatiosChowla.Kernel

open Complex Real Set Filter Topology MeasureTheory
open scoped BigOperators Classical

namespace GouChowla

noncomputable section

/-! ### Part 1: Smoothed Möbius and truncated Liouville sums -/

/-- Smoothed Möbius sum `F_μ(m, ρ, y) = ∑_{1 ≤ n ≤ y e^{mρ}} μ(n) Φ_{m,ρ}(log(y/n))`. -/
def smoothMobius (m : ℕ) (ρ y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y * Real.exp ((m : ℝ) * ρ)⌋₊,
    ((ArithmeticFunction.moebius n : ℤ) : ℝ) * boxcarConv m ρ (Real.log (y / (n : ℝ)))

/-- Truncated Liouville function `λ_K(n) = ∑_{1 ≤ k ≤ K, k^2 ∣ n} μ(n / k^2)`. -/
def truncLiouville (K n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 K, if k ^ 2 ∣ n then ArithmeticFunction.moebius (n / k ^ 2) else 0

/-- Smoothed truncated Liouville sum `F_{λ,K}(m, ρ, y) = ∑_{k=1}^K F_μ(m, ρ, y / k^2)`. -/
def smoothTruncLiouville (K m : ℕ) (ρ y : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, smoothMobius m ρ (y / (k : ℝ) ^ 2)

lemma truncLiouville_one (n : ℕ) : truncLiouville 1 n = ArithmeticFunction.moebius n := by
  unfold truncLiouville
  simp

lemma abs_moebius_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℤ)| ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    have : |(-1 : ℤ) ^ ArithmeticFunction.cardFactors n| = 1 := by simp [abs_pow]
    omega
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    norm_num

lemma abs_truncLiouville_le (K n : ℕ) : |(truncLiouville K n : ℝ)| ≤ (K : ℝ) := by
  unfold truncLiouville
  push_cast
  calc
    |∑ k ∈ Finset.Icc 1 K,
        if k ^ 2 ∣ n then ((ArithmeticFunction.moebius (n / k ^ 2) : ℤ) : ℝ) else 0|
      ≤ ∑ k ∈ Finset.Icc 1 K,
          |if k ^ 2 ∣ n then ((ArithmeticFunction.moebius (n / k ^ 2) : ℤ) : ℝ) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 K, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs
        · exact_mod_cast abs_moebius_le_one (n / k ^ 2)
        · simp
    _ = (K : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]

lemma boxcarConv_log_div_eq_zero_of_gt {m : ℕ} (hm : 1 ≤ m) {ρ y : ℝ} (hρ : 0 < ρ) (hy : 0 < y)
    {n : ℕ} (hn : ⌊y * Real.exp ((m : ℝ) * ρ)⌋₊ < n) :
    boxcarConv m ρ (Real.log (y / (n : ℝ))) = 0 := by
  have hgt : y * Real.exp ((m : ℝ) * ρ) < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) < y * Real.exp ((m : ℝ) * ρ) := by positivity
    linarith
  have hdiv : y / (n : ℝ) < Real.exp (-((m : ℝ) * ρ)) := by
    rw [div_lt_iff₀ hn0, Real.exp_neg]
    have hexp : 0 < Real.exp ((m : ℝ) * ρ) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right hgt (inv_pos.mpr hexp)
    rwa [mul_assoc, mul_inv_cancel₀ hexp.ne', mul_one, ← mul_comm] at hmul
  have hlog : Real.log (y / (n : ℝ)) < -((m : ℝ) * ρ) := by
    have := Real.log_lt_log (by positivity) hdiv
    rwa [Real.log_exp] at this
  have habs : (m : ℝ) * ρ < |Real.log (y / (n : ℝ))| := by
    have hle : -Real.log (y / (n : ℝ)) ≤ |Real.log (y / (n : ℝ))| := neg_le_abs _
    linarith
  exact boxcarConv_eq_zero_of_abs_gt hm hρ habs

lemma smoothMobius_eq_sum_of_ge {m : ℕ} (hm : 1 ≤ m) {ρ y : ℝ} (hρ : 0 < ρ) (hy : 0 < y)
    {N : ℕ} (hN : ⌊y * Real.exp ((m : ℝ) * ρ)⌋₊ ≤ N) :
    smoothMobius m ρ y =
      ∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) * boxcarConv m ρ (Real.log (y / (n : ℝ))) := by
  unfold smoothMobius
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun n hn hnot => ?_
  simp only [Finset.mem_Icc] at hn hnot
  have hgt : ⌊y * Real.exp ((m : ℝ) * ρ)⌋₊ < n := by omega
  rw [boxcarConv_log_div_eq_zero_of_gt hm hρ hy hgt, mul_zero]

lemma hasSum_smoothMobius {m : ℕ} (hm : 1 ≤ m) {ρ y : ℝ} (hρ : 0 < ρ) (hy : 0 < y) :
    HasSum (fun n : ℕ =>
      if n = 0 then (0 : ℂ)
      else ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
        (boxcarConv m ρ (Real.log (y / (n : ℝ))) : ℂ)) (smoothMobius m ρ y : ℂ) := by
  let N : ℕ := ⌊y * Real.exp ((m : ℝ) * ρ)⌋₊
  have hfin : ∀ n : ℕ, n ∉ Finset.Icc 1 N →
      (if n = 0 then (0 : ℂ)
       else ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
         (boxcarConv m ρ (Real.log (y / (n : ℝ))) : ℂ)) = 0 := by
    intro n hn
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      simp only [Finset.mem_Icc, not_and, not_le] at hn
      have hgt : N < n := hn (Nat.pos_of_ne_zero h0)
      rw [boxcarConv_log_div_eq_zero_of_gt hm hρ hy hgt, Complex.ofReal_zero, mul_zero]
  have hsum : HasSum (fun n : ℕ =>
      if n = 0 then (0 : ℂ)
      else ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
        (boxcarConv m ρ (Real.log (y / (n : ℝ))) : ℂ))
      (∑ n ∈ Finset.Icc 1 N,
        if n = 0 then (0 : ℂ)
        else ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
          (boxcarConv m ρ (Real.log (y / (n : ℝ))) : ℂ)) :=
    hasSum_sum_of_ne_finset_zero hfin
  convert hsum using 1
  unfold smoothMobius
  push_cast
  refine Finset.sum_congr rfl fun n hn => ?_
  have h0 : n ≠ 0 := by simp only [Finset.mem_Icc] at hn; omega
  simp [h0]

lemma smoothTruncLiouville_eq_sum (K m : ℕ) {ρ y : ℝ} (hy : 0 < y) :
    smoothTruncLiouville K m ρ y =
      ∑ n ∈ Finset.Icc 1 ⌊y * Real.exp ((m : ℝ) * ρ)⌋₊,
        (truncLiouville K n : ℝ) * boxcarConv m ρ (Real.log (y / (n : ℝ))) := by
  let N : ℕ := ⌊y * Real.exp ((m : ℝ) * ρ)⌋₊
  have hstep : ∀ k ∈ Finset.Icc 1 K,
      smoothMobius m ρ (y / (k : ℝ) ^ 2) =
        ∑ n ∈ Finset.Icc 1 N,
          ((if k ^ 2 ∣ n then ArithmeticFunction.moebius (n / k ^ 2) else 0 : ℤ) : ℝ) *
            boxcarConv m ρ (Real.log (y / (n : ℝ))) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk2_pos : 0 < k ^ 2 := by positivity
    have hk2_rpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    let Nk : ℕ := ⌊(y / (k : ℝ) ^ 2) * Real.exp ((m : ℝ) * ρ)⌋₊
    unfold smoothMobius
    have hfilt :
        ∑ n ∈ Finset.Icc 1 N,
          ((if k ^ 2 ∣ n then ArithmeticFunction.moebius (n / k ^ 2) else 0 : ℤ) : ℝ) *
            boxcarConv m ρ (Real.log (y / (n : ℝ))) =
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => k ^ 2 ∣ n),
          ((ArithmeticFunction.moebius (n / k ^ 2) : ℤ) : ℝ) *
            boxcarConv m ρ (Real.log (y / (n : ℝ))) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    rw [hfilt]
    refine Finset.sum_bij (fun q _ => k ^ 2 * q) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_Icc] at hq
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right _ _⟩
      have hq_le : (q : ℝ) ≤ (y / (k : ℝ) ^ 2) * Real.exp ((m : ℝ) * ρ) :=
        Nat.le_floor_iff (by positivity) |>.mp hq.2
      have hmul : ((k ^ 2 * q : ℕ) : ℝ) ≤ y * Real.exp ((m : ℝ) * ρ) := by
        push_cast
        have h1 := mul_le_mul_of_nonneg_left hq_le hk2_rpos.le
        have h2 : (k : ℝ) ^ 2 * (y / (k : ℝ) ^ 2 * Real.exp ((m : ℝ) * ρ)) =
            y * Real.exp ((m : ℝ) * ρ) := by field_simp [hk2_rpos.ne']
        linarith
      exact (Nat.le_floor_iff (by positivity)).mpr hmul
    · intro q₁ _ q₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hk2_pos heq
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨hn1, hnN⟩, q, rfl⟩ := hn
      refine ⟨q, ?_, rfl⟩
      simp only [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · by_contra hq0
        have : q = 0 := by omega
        subst this; simp at hn1
      · have hle : ((k ^ 2 * q : ℕ) : ℝ) ≤ y * Real.exp ((m : ℝ) * ρ) :=
          (Nat.le_floor_iff (by positivity)).mp hnN
        push_cast at hle
        have hq_le : (q : ℝ) ≤ (y / (k : ℝ) ^ 2) * Real.exp ((m : ℝ) * ρ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hk2_rpos]
          linarith
        exact (Nat.le_floor_iff (by positivity)).mpr hq_le
    · intro q _
      rw [Nat.mul_div_cancel_left q hk2_pos]
      congr 2
      push_cast
      rw [div_div]
  unfold smoothTruncLiouville
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  unfold truncLiouville
  push_cast
  rfl

/-! ### Part 2: Mellin representation on `Re s = 2` and contour shift to `Re s = 1/2 + η` -/

lemma cpow_div_nat_eq_exp_log {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 0 < n) (s : ℂ) :
    (y : ℂ) ^ s * (n : ℂ) ^ (-s) = Complex.exp (s * (Real.log (y / (n : ℝ)) : ℂ)) := by
  have hyne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnpos.ne'
  have hlogn : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hnpos.le]
  rw [Complex.cpow_def_of_ne_zero hyne, Complex.cpow_def_of_ne_zero hnne, ← Complex.exp_add,
    ← Complex.ofReal_log hy.le, hlogn, Real.log_div hy.ne' hnpos.ne']
  congr 1
  push_cast
  ring

lemma smoothMobius_eq_vertical_two {m : ℕ} (hm : 2 ≤ m) {ρ y : ℝ} (hρ : 0 < ρ) (hy : 0 < y) :
    (smoothMobius m ρ y : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, invZeta ((2 : ℂ) + (t : ℂ) * Complex.I) *
          (sincC ((ρ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) ^ m *
          ((y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
  let f : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0
    else ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) *
      ((sincC ((ρ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) ^ m *
        ((y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)))
  have hpoint : ∀ t : ℝ,
      invZeta ((2 : ℂ) + (t : ℂ) * Complex.I) *
        (sincC ((ρ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) ^ m *
        ((y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      ∑' n : ℕ, f n t := by
    intro t
    have hre : 1 < ((2 : ℂ) + (t : ℂ) * Complex.I).re := by simp
    have hsum := (hasSum_moebius_eq_invZeta hre).mul_right
      ((sincC ((ρ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) ^ m *
        ((y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)))
    rw [mul_assoc, ← hsum.tsum_eq]
    refine tsum_congr fun n => ?_
    dsimp [f]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]
  simp_rw [hpoint]
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) volume := by
    intro n
    by_cases hn : n = 0
    · simp only [f, hn, ↓reduceIte]; exact aestronglyMeasurable_const
    · have hcont : Continuous (f n) := by
        have hfn : f n = fun t : ℝ =>
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
              (sincC ((ρ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) ^ m *
              Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) * (Real.log (y / (n : ℝ)) : ℂ)) := by
          funext t
          dsimp [f]
          simp only [hn, ↓reduceIte]
          have hcp := cpow_div_nat_eq_exp_log hy (Nat.pos_of_ne_zero hn) ((2 : ℂ) + (t : ℂ) * Complex.I)
          rw [← hcp]; ring
        rw [hfn]
        exact ((continuous_const.mul ((differentiable_sincC.continuous.comp
          (continuous_const.mul (continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const)))).pow m)).mul
          (Complex.continuous_exp.comp ((continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const)))
      exact hcont.aestronglyMeasurable
  have hint_sinc : Integrable (fun t : ℝ =>
      ‖(sincC ((ρ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) ^ m‖) volume :=
    (integrable_sincC_pow_vertical hm hρ 2).norm
  have hlint_fin : ∫⁻ t : ℝ, ‖(sincC ((ρ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ₑ ≠ ⊤ :=
    (integrable_sincC_pow_vertical hm hρ 2).2.ne
  have hf_tsum : ∑' n : ℕ, ∫⁻ t : ℝ, ‖f n t‖ₑ ≠ ⊤ := by
    have hbound : ∀ n : ℕ, ∫⁻ t : ℝ, ‖f n t‖ₑ ≤
        ENNReal.ofReal (y ^ 2 * ((n : ℝ) ^ (-(2 : ℝ)))) *
          ∫⁻ t : ℝ, ‖(sincC ((ρ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ₑ := by
      intro n
      by_cases hn : n = 0
      · simp [f, hn]
      · rw [← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
        refine lintegral_mono fun t => ?_
        dsimp [f]
        simp only [hn, ↓reduceIte]
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hmu : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast abs_moebius_le_one n
        have hnp : ‖(n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))‖ = (n : ℝ) ^ (-(2 : ℝ)) := by
          rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
          simp
        have hyp : ‖(y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)‖ = y ^ (2 : ℝ) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
          simp
        have hnorm : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ) *
            (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) *
            ((sincC ((ρ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) ^ m *
              (y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
            (y ^ 2 * (n : ℝ) ^ (-(2 : ℝ))) *
              ‖(sincC ((ρ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ := by
          rw [norm_mul, norm_mul, norm_mul, hnp, hyp, Real.rpow_two]
          have hnn : 0 ≤ (n : ℝ) ^ (-(2 : ℝ)) *
              (‖(sincC ((ρ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ * y ^ 2) := by
            positivity
          nlinarith
        rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm]
        calc
          (‖_‖₊ : ENNReal) = ENNReal.ofReal ‖_‖ := (ENNReal.ofReal_eq_coe_nnreal _).symm
          _ ≤ ENNReal.ofReal ((y ^ 2 * (n : ℝ) ^ (-(2 : ℝ))) *
                ‖(sincC ((ρ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) ^ m‖) :=
              ENNReal.ofReal_le_ofReal hnorm
          _ = ENNReal.ofReal (y ^ 2 * (n : ℝ) ^ (-(2 : ℝ))) *
                ENNReal.ofReal ‖(sincC ((ρ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ :=
              ENNReal.ofReal_mul (by positivity)
          _ = ENNReal.ofReal (y ^ 2 * (n : ℝ) ^ (-(2 : ℝ))) *
                (‖(sincC ((ρ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) ^ m‖₊ : ENNReal) := by
              congr 1; exact ENNReal.ofReal_eq_coe_nnreal _
    have hsum_le : (∑' n : ℕ, ∫⁻ t : ℝ, ‖f n t‖ₑ) ≤
        (∑' n : ℕ, ENNReal.ofReal (y ^ 2 * (n : ℝ) ^ (-(2 : ℝ)))) *
          ∫⁻ t : ℝ, ‖(sincC ((ρ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ₑ := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum hbound
    have hs_real : Summable (fun n : ℕ => y ^ 2 * (n : ℝ) ^ (-(2 : ℝ))) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) := by
        have h2 := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
        refine h2.congr fun n => ?_
        rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]
      exact h1.mul_left (y ^ 2)
    have hs_fin : (∑' n : ℕ, ENNReal.ofReal (y ^ 2 * (n : ℝ) ^ (-(2 : ℝ)))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs_real]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hs_fin hlint_fin) hsum_le
  rw [MeasureTheory.integral_tsum hf_meas hf_tsum, ← tsum_mul_left]
  have hterm : ∀ n : ℕ,
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, f n t =
      if n = 0 then (0 : ℂ)
      else ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
        (boxcarConv m ρ (Real.log (y / (n : ℝ))) : ℂ) := by
    intro n
    by_cases hn : n = 0
    · simp [f, hn]
    · simp only [hn, ↓reduceIte]
      have hfn : ∀ t : ℝ, f n t =
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
            ((sincC ((ρ : ℂ) * ((2 : ℂ) + (t : ℂ) * Complex.I))) ^ m *
              Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) * (Real.log (y / (n : ℝ)) : ℂ))) := by
        intro t
        dsimp [f]
        simp only [hn, ↓reduceIte]
        have hcp := cpow_div_nat_eq_exp_log hy (Nat.pos_of_ne_zero hn) ((2 : ℂ) + (t : ℂ) * Complex.I)
        rw [← hcp]; ring
      simp_rw [hfn]
      have hinv := boxcarConv_vertical_inversion hm hρ 2 (Real.log (y / (n : ℝ)))
      have h2c : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
      rw [h2c] at hinv
      rw [integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * Real.pi) : ℂ), mul_assoc, hinv]
  simp_rw [hterm]
  exact (hasSum_smoothMobius (by omega) hρ hy).tsum_eq.symm

/-- Integrability of `invZeta (σ + it) * (sincC (ρ * (σ + it)))^m * y^(σ + it)` on a vertical line
when `‖invZeta‖ ≤ C_z (1 + |t|)^E` and `E + 2 ≤ m`. -/
lemma integrable_invZeta_sincC_vertical {σ C_z E ρ y : ℝ} {m : ℕ}
    (hC_z : 0 < C_z) (hE : 0 ≤ E) (hρ : 0 < ρ) (hy : 0 < y) (hm : E + 2 ≤ (m : ℝ))
    (hcont : Continuous (fun t : ℝ => invZeta ((σ : ℂ) + (t : ℂ) * Complex.I)))
    (hbd : ∀ t : ℝ, ‖invZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_z * (1 + |t|) ^ E) :
    Integrable (fun t : ℝ =>
      invZeta ((σ : ℂ) + (t : ℂ) * Complex.I) *
        (sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) ^ m *
        ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I))) := by
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  let K₁ : ℝ := 2 * C_z * 2 ^ E * Real.exp ((m : ℝ) * ρ * |σ|) * y ^ σ
  let K₂ : ℝ := 2 * C_z * 2 ^ E * (Real.exp (ρ * |σ|) / ρ) ^ m * y ^ σ
  let K : ℝ := max K₁ K₂
  have hK : 0 ≤ K := le_trans (by positivity) (le_max_left K₁ K₂)
  refine (integrable_inv_one_add_sq.const_mul K).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · have hc : Continuous (fun t : ℝ =>
        invZeta ((σ : ℂ) + (t : ℂ) * Complex.I) *
          (sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) ^ m *
          ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I))) := by
      refine (hcont.mul ((differentiable_sincC.continuous.comp
        (continuous_const.mul (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const)))).pow m)).mul ?_
      have hyne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      have heq : (fun t : ℝ => (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) =
          fun t : ℝ => Complex.exp (Complex.log (y : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
        funext t; exact Complex.cpow_def_of_ne_zero hyne _
      rw [heq]
      exact Complex.continuous_exp.comp (continuous_const.mul
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
    exact hc.aestronglyMeasurable
  · rw [norm_mul, norm_mul]
    have hyp : ‖(y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ = y ^ σ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp
    rw [hyp]
    have hiz := hbd t
    by_cases ht : |t| ≤ 1
    · have htsq : 1 + t ^ 2 ≤ 2 := by
        have : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
        linarith [sq_abs t]
      have h1t : (1 + |t|) ^ E ≤ 2 ^ E :=
        Real.rpow_le_rpow (by positivity) (by linarith) hE
      have hsinc := norm_sincC_pow_vertical_le_exp (m := m) hρ σ t
      have hinv : (2 : ℝ)⁻¹ ≤ (1 + t ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) htsq
      calc
        ‖invZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖(sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ * y ^ σ
          ≤ (C_z * 2 ^ E) * Real.exp ((m : ℝ) * ρ * |σ|) * y ^ σ := by
            have hiz' : ‖invZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_z * 2 ^ E :=
              hiz.trans (mul_le_mul_of_nonneg_left h1t hC_z.le)
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hiz' hsinc (norm_nonneg _) (by positivity)) (by positivity)
        _ = K₁ * (2 : ℝ)⁻¹ := by dsimp [K₁]; ring
        _ ≤ K₁ * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ ≤ K * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have ht1 : 1 < |t| := lt_of_not_ge ht
      have htne : t ≠ 0 := by intro h; subst h; simp at ht1; linarith
      have h1t : (1 + |t|) ^ E ≤ (2 * |t|) ^ E :=
        Real.rpow_le_rpow (by positivity) (by linarith) hE
      rw [Real.mul_rpow (by norm_num) (abs_nonneg t)] at h1t
      have hsinc' : ‖(sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ ≤
          (Real.exp (ρ * |σ|) / ρ) ^ m * |t| ^ (-(m : ℝ)) := by
        have hrew : Real.exp (ρ * |σ|) / (ρ * |t|) = (Real.exp (ρ * |σ|) / ρ) * |t|⁻¹ := by
          field_simp [hρ.ne', (abs_pos.mpr htne).ne']
        have hs0 := norm_sincC_pow_vertical_le_div (m := m) hρ σ htne
        rw [hrew, mul_pow, inv_pow, ← Real.rpow_natCast |t| m, ← Real.rpow_neg (abs_nonneg t)] at hs0
        exact hs0
      have hpow_le : |t| ^ E * |t| ^ (-(m : ℝ)) ≤ |t| ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add (abs_pos.mpr htne)]
        exact Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      have htsq : 1 + t ^ 2 ≤ 2 * t ^ 2 := by
        have : 1 ≤ |t| ^ 2 := by nlinarith
        linarith [sq_abs t]
      have hinv : |t| ^ (-(2 : ℝ)) ≤ 2 * (1 + t ^ 2)⁻¹ := by
        rw [Real.rpow_neg (abs_nonneg t), Real.rpow_two, sq_abs]
        rw [le_mul_inv_iff₀ (by positivity)]
        have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero htne
        have hmul : (t ^ 2)⁻¹ * (1 + t ^ 2) ≤ (t ^ 2)⁻¹ * (2 * t ^ 2) :=
          mul_le_mul_of_nonneg_left htsq (by positivity)
        have h2 : (t ^ 2)⁻¹ * (2 * t ^ 2) = 2 := by field_simp [ht2.ne']
        linarith
      calc
        ‖invZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖(sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ * y ^ σ
          ≤ (C_z * (2 ^ E * |t| ^ E)) * ((Real.exp (ρ * |σ|) / ρ) ^ m * |t| ^ (-(m : ℝ))) * y ^ σ := by
            have hiz' : ‖invZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_z * (2 ^ E * |t| ^ E) :=
              hiz.trans (mul_le_mul_of_nonneg_left h1t hC_z.le)
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hiz' hsinc' (norm_nonneg _) (by positivity)) (by positivity)
        _ = (C_z * 2 ^ E * (Real.exp (ρ * |σ|) / ρ) ^ m * y ^ σ) *
              (|t| ^ E * |t| ^ (-(m : ℝ))) := by ring
        _ ≤ (C_z * 2 ^ E * (Real.exp (ρ * |σ|) / ρ) ^ m * y ^ σ) * |t| ^ (-(2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ ≤ (C_z * 2 ^ E * (Real.exp (ρ * |σ|) / ρ) ^ m * y ^ σ) * (2 * (1 + t ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = K₂ * (1 + t ^ 2)⁻¹ := by dsimp [K₂]; ring
        _ ≤ K * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma horiz_edge_tendsto_zero {η C_z E ρ y : ℝ} {m : ℕ}
    (hη : 0 < η) (hηu : η ≤ 1 / 16)
    (hC_z : 0 < C_z) (hE : 0 ≤ E)
    (hpoly : ∀ s : ℂ, 1 / 2 + η ≤ s.re → ‖invZeta s‖ ≤ C_z * (1 + |s.im|) ^ E)
    (hρ : 0 < ρ) (hy : 0 < y) (hm : E + 2 ≤ (m : ℝ)) (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun T : ℝ =>
      ∫ σ in (1 / 2 + η)..(2 : ℝ),
        invZeta ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) *
          (sincC ((ρ : ℂ) * ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))) ^ m *
          ((y : ℂ) ^ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)))
      atTop (nhds 0) := by
  let σ₀ : ℝ := 1 / 2 + η
  have hσ₀_lt2 : σ₀ < 2 := by dsimp [σ₀]; linarith
  let M : ℝ := 2 * C_z * 2 ^ E * (Real.exp (2 * ρ) / ρ) ^ m * max (y ^ σ₀) (y ^ (2 : ℝ))
  have hbound : ∀ᶠ T : ℝ in atTop,
      ‖∫ σ in σ₀..(2 : ℝ),
        invZeta ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) *
          (sincC ((ρ : ℂ) * ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))) ^ m *
          ((y : ℂ) ^ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))‖ ≤ M * T ^ (-(2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT0 : 0 < T := by linarith
    have hst : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos hT0]
    have hst_ne : sgn * T ≠ 0 := by intro h; rw [h, abs_zero] at hst; linarith
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := σ₀) (b := 2) (C := (M / 2) * T ^ (-(2 : ℝ)))
      (f := fun σ : ℝ =>
        invZeta ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) *
          (sincC ((ρ : ℂ) * ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))) ^ m *
          ((y : ℂ) ^ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))) fun σ hσ => by
        rw [Set.uIoc_of_le hσ₀_lt2.le] at hσ
        have hσ_ge : 1 / 2 + η ≤ σ := hσ.1.le
        have hσ_le : σ ≤ 2 := hσ.2
        have hσ_abs : |σ| ≤ 2 := abs_le.mpr ⟨by linarith, hσ_le⟩
        rw [norm_mul, norm_mul]
        have hiz : ‖invZeta ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
            C_z * 2 ^ E * T ^ E := by
          have h1 := hpoly ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) (by simpa using hσ_ge)
          have him : |((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).im| = T := by simpa using hst
          rw [him] at h1
          have h2 : (1 + T) ^ E ≤ (2 * T) ^ E :=
            Real.rpow_le_rpow (by positivity) (by linarith) hE
          rw [Real.mul_rpow (by norm_num) hT0.le] at h2
          calc
            ‖invZeta ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖
              ≤ C_z * (1 + T) ^ E := h1
            _ ≤ C_z * (2 ^ E * T ^ E) := mul_le_mul_of_nonneg_left h2 hC_z.le
            _ = C_z * 2 ^ E * T ^ E := by ring
        have hsinc : ‖(sincC ((ρ : ℂ) * ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))) ^ m‖ ≤
            (Real.exp (2 * ρ) / ρ) ^ m * T ^ (-(m : ℝ)) := by
          have h1 := norm_sincC_pow_vertical_le_div (m := m) hρ σ hst_ne
          rw [hst] at h1
          have hre1 : Real.exp (ρ * |σ|) ≤ Real.exp (2 * ρ) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hdiv1 : Real.exp (ρ * |σ|) / (ρ * T) ≤ (Real.exp (2 * ρ) / ρ) * T⁻¹ := by
            rw [show (Real.exp (2 * ρ) / ρ) * T⁻¹ = Real.exp (2 * ρ) / (ρ * T) by
              field_simp [hρ.ne', hT0.ne']]
            exact div_le_div_of_nonneg_right hre1 (by positivity)
          have h2 := h1.trans (pow_le_pow_left₀ (by positivity) hdiv1 m)
          rwa [mul_pow, inv_pow, ← Real.rpow_natCast T m, ← Real.rpow_neg hT0.le] at h2
        have hyp : ‖(y : ℂ) ^ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
            max (y ^ σ₀) (y ^ (2 : ℝ)) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
          have hre_eq : ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).re = σ := by simp
          rw [hre_eq]
          by_cases hy1 : 1 ≤ y
          · exact (Real.rpow_le_rpow_of_exponent_le hy1 hσ_le).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_exponent_ge hy (le_of_not_ge hy1) hσ.1.le).trans
              (le_max_left _ _)
        have hpow : T ^ E * T ^ (-(m : ℝ)) ≤ T ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_add hT0]
          exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
        calc
          ‖invZeta ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ *
              ‖(sincC ((ρ : ℂ) * ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))) ^ m‖ *
              ‖(y : ℂ) ^ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖
            ≤ (C_z * 2 ^ E * T ^ E) * ((Real.exp (2 * ρ) / ρ) ^ m * T ^ (-(m : ℝ))) *
                max (y ^ σ₀) (y ^ (2 : ℝ)) :=
              mul_le_mul (mul_le_mul hiz hsinc (norm_nonneg _) (by positivity))
                hyp (norm_nonneg _) (by positivity)
          _ = (M / 2) * (T ^ E * T ^ (-(m : ℝ))) := by dsimp [M]; ring
          _ ≤ (M / 2) * T ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hlen : |(2 : ℝ) - σ₀| ≤ 2 := by
      rw [abs_of_pos (by linarith)]
      dsimp [σ₀]; linarith
    calc
      ‖∫ σ in σ₀..(2 : ℝ),
          invZeta ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) *
            (sincC ((ρ : ℂ) * ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))) ^ m *
            ((y : ℂ) ^ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))‖
        ≤ ((M / 2) * T ^ (-(2 : ℝ))) * |(2 : ℝ) - σ₀| := hint_le
      _ ≤ ((M / 2) * T ^ (-(2 : ℝ))) * 2 :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = M * T ^ (-(2 : ℝ)) := by ring
  have htend_rhs : Tendsto (fun T : ℝ => M * T ^ (-(2 : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun T : ℝ => T ^ (-(2 : ℝ))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)
    simpa using h1.const_mul M
  exact squeeze_zero_norm' hbound htend_rhs

/-- Abstract vertical contour shift on `[σ₀, σ₁] × ℝ` for a holomorphic function whose
horizontal boundary integrals vanish as `T → ∞` and whose vertical lines are integrable. -/
private lemma vertical_integral_shift_eq {Φ : ℂ → ℂ} {σ₀ σ₁ δ : ℝ}
    (hσ : σ₀ < σ₁) (hδ : 0 < δ)
    (hΦ_diff : DifferentiableOn ℂ Φ {s : ℂ | σ₀ - δ < s.re})
    (hhoriz_neg : Tendsto (fun T : ℝ =>
      ∫ σ in σ₀..σ₁, Φ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) atTop (nhds 0))
    (hhoriz_pos : Tendsto (fun T : ℝ =>
      ∫ σ in σ₀..σ₁, Φ ((σ : ℂ) + (T : ℂ) * Complex.I)) atTop (nhds 0))
    (hint₁ : Integrable (fun t : ℝ => Φ ((σ₁ : ℂ) + (t : ℂ) * Complex.I)))
    (hint₀ : Integrable (fun t : ℝ => Φ ((σ₀ : ℂ) + (t : ℂ) * Complex.I))) :
    ∫ t : ℝ, Φ ((σ₁ : ℂ) + (t : ℂ) * Complex.I) =
      ∫ t : ℝ, Φ ((σ₀ : ℂ) + (t : ℂ) * Complex.I) := by
  have hrect : ∀ T : ℝ, 0 < T →
      ((∫ σ in σ₀..σ₁, Φ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        ∫ σ in σ₀..σ₁, Φ ((σ : ℂ) + (T : ℂ) * Complex.I)) +
      Complex.I * (∫ t in (-T)..T, Φ ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I * (∫ t in (-T)..T, Φ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
    intro T _hT
    let z : ℂ := (σ₀ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
    let w : ℂ := (σ₁ : ℂ) + (T : ℂ) * Complex.I
    have hzre : z.re = σ₀ := by simp [z]
    have hwre : w.re = σ₁ := by simp [w]
    have hzim : z.im = -T := by simp [z]
    have hwim : w.im = T := by simp [w]
    have hsub : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im ⊆ {s : ℂ | σ₀ - δ < s.re} := by
      intro s hs
      rw [hzre, hwre, Set.uIcc_of_le hσ.le] at hs
      change σ₀ - δ < s.re
      linarith [hs.1.1]
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ z w (hΦ_diff.mono hsub)
    rw [hzre, hwre, hzim, hwim, smul_eq_mul, smul_eq_mul] at h
    exact h
  have hvert₁ : Tendsto (fun T : ℝ => ∫ t in (-T)..T, Φ ((σ₁ : ℂ) + (t : ℂ) * Complex.I))
      atTop (nhds (∫ t : ℝ, Φ ((σ₁ : ℂ) + (t : ℂ) * Complex.I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint₁ tendsto_neg_atTop_atBot tendsto_id
  have hvert₀ : Tendsto (fun T : ℝ => ∫ t in (-T)..T, Φ ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
      atTop (nhds (∫ t : ℝ, Φ ((σ₀ : ℂ) + (t : ℂ) * Complex.I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint₀ tendsto_neg_atTop_atBot tendsto_id
  have hcomb := ((hhoriz_neg.sub hhoriz_pos).add (hvert₁.const_mul Complex.I)).sub
    (hvert₀.const_mul Complex.I)
  have hzero_lim : Tendsto (fun T : ℝ =>
      ((∫ σ in σ₀..σ₁, Φ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        ∫ σ in σ₀..σ₁, Φ ((σ : ℂ) + (T : ℂ) * Complex.I)) +
      Complex.I * (∫ t in (-T)..T, Φ ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I * (∫ t in (-T)..T, Φ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)))
      atTop (nhds 0) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT; exact (hrect T hT).symm)
  have heq0 := tendsto_nhds_unique hcomb hzero_lim
  rw [sub_self, zero_add] at heq0
  exact mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp heq0)

private def mellinIntegrand (m : ℕ) (ρ y : ℝ) (s : ℂ) : ℂ :=
  invZeta s * (sincC ((ρ : ℂ) * s)) ^ m * ((y : ℂ) ^ s)

/-- Contour shift of `smoothMobius m ρ y` from `Re s = 2` to `Re s = 1/2 + η`. -/
lemma smoothMobius_eq_vertical_half_add_eta {η δ C_z E ρ y : ℝ} {m : ℕ}
    (hη : 0 < η) (hηu : η ≤ 1 / 16) (hδ : 0 < δ)
    (hzero : ∀ z : ℂ, 1 / 2 + η - δ ≤ z.re → z ≠ 1 → riemannZeta z ≠ 0)
    (hC_z : 0 < C_z) (hE : 0 ≤ E)
    (hpoly : ∀ s : ℂ, 1 / 2 + η ≤ s.re → ‖invZeta s‖ ≤ C_z * (1 + |s.im|) ^ E)
    (hρ : 0 < ρ) (hy : 0 < y) (hm : E + 2 ≤ (m : ℝ)) :
    (smoothMobius m ρ y : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) *
          (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))) ^ m *
          ((y : ℂ) ^ ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I)) := by
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  rw [smoothMobius_eq_vertical_two hm2 hρ hy]
  refine congrArg ((1 / (2 * Real.pi) : ℂ) * ·) ?_
  let σ₀ : ℝ := 1 / 2 + η
  have hσ₀_lt2 : σ₀ < 2 := by dsimp [σ₀]; linarith
  have hσ₀_cast : (σ₀ : ℂ) = (1 / 2 + η : ℂ) := by dsimp [σ₀]; push_cast; ring
  have h2_cast : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  have hΦ_diff : DifferentiableOn ℂ (mellinIntegrand m ρ y) {s : ℂ | σ₀ - δ < s.re} := by
    have h1 : DifferentiableOn ℂ invZeta {s : ℂ | σ₀ - δ < s.re} :=
      differentiableOn_invZeta fun z hz hne => hzero z (by dsimp [σ₀] at hz; linarith) hne
    have h2 : Differentiable ℂ (fun s : ℂ => (sincC ((ρ : ℂ) * s)) ^ m) :=
      (differentiable_sincC.comp (differentiable_id.const_mul (ρ : ℂ))).pow m
    have hyne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have h3 : Differentiable ℂ (fun s : ℂ => (y : ℂ) ^ s) := by
      have heq : (fun s : ℂ => (y : ℂ) ^ s) = fun s : ℂ => Complex.exp (Complex.log (y : ℂ) * s) := by
        funext s; exact Complex.cpow_def_of_ne_zero hyne s
      rw [heq]
      exact Complex.differentiable_exp.comp (differentiable_id.const_mul _)
    exact (h1.mul h2.differentiableOn).mul h3.differentiableOn
  have hhoriz_neg : Tendsto (fun T : ℝ =>
      ∫ σ in σ₀..(2 : ℝ), mellinIntegrand m ρ y ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      atTop (nhds 0) := by
    have h := horiz_edge_tendsto_zero hη hηu hC_z hE hpoly hρ hy hm (-1) (by norm_num)
    refine h.congr fun T => intervalIntegral.integral_congr fun σ _ => ?_
    have harg : (-1 : ℝ) * T = -T := by ring
    rw [harg]; rfl
  have hhoriz_pos : Tendsto (fun T : ℝ =>
      ∫ σ in σ₀..(2 : ℝ), mellinIntegrand m ρ y ((σ : ℂ) + (T : ℂ) * Complex.I))
      atTop (nhds 0) := by
    have h := horiz_edge_tendsto_zero hη hηu hC_z hE hpoly hρ hy hm 1 (by norm_num)
    refine h.congr fun T => intervalIntegral.integral_congr fun σ _ => ?_
    have harg : (1 : ℝ) * T = T := by ring
    rw [harg]; rfl
  have hcont_line : ∀ σ : ℝ, 1 / 2 + η ≤ σ →
      Continuous (fun t : ℝ => invZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    intro σ hσ
    have hdiff : DifferentiableOn ℂ invZeta {s : ℂ | 1 / 2 + η - δ < s.re} :=
      differentiableOn_invZeta fun z hz hne => hzero z hz.le hne
    have hopen : IsOpen {s : ℂ | 1 / 2 + η - δ < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    rw [continuous_iff_continuousAt]
    intro t
    have hmem : (σ : ℂ) + (t : ℂ) * Complex.I ∈ {s : ℂ | 1 / 2 + η - δ < s.re} := by
      change 1 / 2 + η - δ < ((σ : ℂ) + (t : ℂ) * Complex.I).re
      simp; linarith
    have hcat : ContinuousAt invZeta ((σ : ℂ) + (t : ℂ) * Complex.I) :=
      (hdiff.differentiableAt (hopen.mem_nhds hmem)).continuousAt
    exact ContinuousAt.comp (g := invZeta) (f := fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I)
      hcat (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  have hint_2 : Integrable (fun t : ℝ => mellinIntegrand m ρ y (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
    integrable_invZeta_sincC_vertical (σ := 2) hC_z hE hρ hy hm
      (hcont_line 2 (by linarith)) fun t => by
        simpa using hpoly (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) (by simp; linarith)
  have hint_σ₀ : Integrable (fun t : ℝ => mellinIntegrand m ρ y ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) :=
    integrable_invZeta_sincC_vertical (σ := σ₀) hC_z hE hρ hy hm (hcont_line σ₀ le_rfl) fun t => by
      simpa using hpoly ((σ₀ : ℂ) + (t : ℂ) * Complex.I) (by simp [σ₀])
  have hshift := vertical_integral_shift_eq hσ₀_lt2 hδ hΦ_diff hhoriz_neg hhoriz_pos hint_2 hint_σ₀
  rw [h2_cast, hσ₀_cast] at hshift
  unfold mellinIntegrand at hshift
  exact hshift

lemma cpow_div_sq_nat {y : ℝ} (hy : 0 < y) {k : ℕ} (hk : 1 ≤ k) (η t : ℝ) :
    ((y / (k : ℝ) ^ 2 : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) =
      ((y : ℂ) ^ ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I)) *
        (((k : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) *
        ((k : ℂ) ^ (-2 * Complex.I * (t : ℂ))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hykpos : 0 < y / (k : ℝ) ^ 2 := by positivity
  have hyne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hkne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkpos.ne'
  have hykne : ((y / (k : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hykpos.ne'
  have hlogk : Complex.log (k : ℂ) = (Real.log (k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hkpos.le]
  rw [Complex.cpow_def_of_ne_zero hykne, Complex.cpow_def_of_ne_zero hyne,
    Complex.cpow_def_of_ne_zero hkne, Real.rpow_def_of_pos hkpos,
    Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.ofReal_log hykpos.le, ← Complex.ofReal_log hy.le, hlogk,
    Real.log_div hy.ne' (by positivity), Real.log_pow]
  congr 1
  push_cast
  ring

lemma smoothTruncLiouville_eq_vertical_half_add_eta (K : ℕ) {η δ C_z E ρ y : ℝ} {m : ℕ}
    (hη : 0 < η) (hηu : η ≤ 1 / 16) (hδ : 0 < δ)
    (hzero : ∀ z : ℂ, 1 / 2 + η - δ ≤ z.re → z ≠ 1 → riemannZeta z ≠ 0)
    (hC_z : 0 < C_z) (hE : 0 ≤ E)
    (hpoly : ∀ s : ℂ, 1 / 2 + η ≤ s.re → ‖invZeta s‖ ≤ C_z * (1 + |s.im|) ^ E)
    (hρ : 0 < ρ) (hy : 0 < y) (hm : E + 2 ≤ (m : ℝ)) :
    (smoothTruncLiouville K m ρ y : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∑ k ∈ Finset.Icc 1 K,
          (((k : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) *
            ∫ t : ℝ, invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) *
              (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))) ^ m *
              ((y : ℂ) ^ ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I)) *
              ((k : ℂ) ^ (-2 * Complex.I * (t : ℂ))) := by
  unfold smoothTruncLiouville
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hyk : 0 < y / (k : ℝ) ^ 2 := by positivity
  rw [smoothMobius_eq_vertical_half_add_eta hη hηu hδ hzero hC_z hE hpoly hρ hyk hm]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [cpow_div_sq_nat hy hk1 η t]
  ring

/-! ### Part 3: `L²`, `L¹`, and weighted tail bounds for `invZeta` from the Ratios hypothesis -/

/-- The square-twisted reciprocal ratios hypothesis from the theorem statement. -/
def RatiosHyp (η ω θ ν A B : ℝ) : Prop :=
  let Z := fun (a : ℂ) (x : ℝ) => riemannZeta (1 / 2 + a + (x : ℂ) * Complex.I)
  let D := fun (s : ℂ) => riemannZeta (1 + s) / riemannZeta (2 + 2 * s)
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U →
    ∀ a b : ℂ, a.re = η → b.re = η → |a.im| ≤ U ^ θ → |b.im| ≤ U ^ θ →
    ∀ k l : ℕ, 1 ≤ k → 1 ≤ l → (k : ℝ) ≤ U ^ ν → (l : ℝ) ≤ U ^ ν →
      let f := fun x : ℝ => ((l : ℂ) / k) ^ (2 * Complex.I * (x : ℂ)) / (Z a x * Z b (-x))
      IntervalIntegrable f MeasureTheory.volume 0 U ∧
      ‖(∫ x in (0 : ℝ)..U, f x) - (if k = l then (U : ℂ) * D (a + b) else 0)‖ ≤
        C * U ^ (1 - ω + ε) * ((k : ℝ) * l) ^ A * (1 + |a.im| + |b.im|) ^ B

lemma invZeta_L2_interval_bound {η ω θ ν A B : ℝ}
    (hη : 0 < η) (hηu : η ≤ 1 / 16) (hω : 0 < ω) (hν : 0 < ν)
    (hR : RatiosHyp η ω θ ν A B) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U →
      IntervalIntegrable (fun x : ℝ => ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2) volume 0 U ∧
      ∫ x in (0 : ℝ)..U, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2 ≤ C * U := by
  obtain ⟨C_R, hCR_pos, hCR⟩ := hR (ω / 2) (by linarith)
  let Dval : ℂ := riemannZeta (1 + ((η : ℂ) + (η : ℂ))) / riemannZeta (2 + 2 * ((η : ℂ) + (η : ℂ)))
  let C : ℝ := ‖Dval‖ + C_R + 1
  refine ⟨C, by positivity, fun U hU => ?_⟩
  have hU1 : 1 ≤ U := by linarith
  have h1θ : |(η : ℂ).im| ≤ U ^ θ := by
    simp only [Complex.ofReal_im, abs_zero]
    positivity
  have h1ν : (1 : ℝ) ≤ U ^ ν := Real.one_le_rpow hU1 hν.le
  obtain ⟨hint, hbd⟩ := hCR U hU (η : ℂ) (η : ℂ) (by simp) (by simp) h1θ h1θ 1 1 le_rfl le_rfl
    (by simpa using h1ν) (by simpa using h1ν)
  have hf_eq : ∀ x : ℝ,
      ((1 : ℂ) / 1) ^ (2 * Complex.I * (x : ℂ)) /
        (riemannZeta (1 / 2 + (η : ℂ) + (x : ℂ) * Complex.I) *
          riemannZeta (1 / 2 + (η : ℂ) + ((-x : ℝ) : ℂ) * Complex.I)) =
      ((‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    have hs1 : (1 / 2 + (η : ℂ) + (x : ℂ) * Complex.I) ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    have hconj : 1 / 2 + (η : ℂ) + ((-x : ℝ) : ℂ) * Complex.I =
        starRingEnd ℂ (1 / 2 + (η : ℂ) + (x : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    rw [div_self one_ne_zero, Complex.one_cpow, hconj, riemannZeta_conj]
    have hinv : invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I) =
        (riemannZeta (1 / 2 + (η : ℂ) + (x : ℂ) * Complex.I))⁻¹ := by
      have heq : (1 / 2 + η : ℂ) + (x : ℂ) * Complex.I = 1 / 2 + (η : ℂ) + (x : ℂ) * Complex.I := by
        ring
      rw [heq, invZeta_of_ne_one hs1]
    rw [hinv, Complex.mul_conj, Complex.normSq_eq_norm_sq, one_div, norm_inv, inv_pow]
    exact (Complex.ofReal_inv _).symm
  have hint_real : IntervalIntegrable
      (fun x : ℝ => ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2) volume 0 U := by
    have h1 : IntervalIntegrable
        (fun x : ℝ => ((‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) volume 0 U := by
      refine hint.congr fun x _ => ?_
      dsimp only
      simpa using hf_eq x
    have hre : IntervalIntegrable
        (fun x : ℝ => Complex.reCLM (((‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)))
        volume 0 U :=
      ⟨Complex.reCLM.integrable_comp h1.1, Complex.reCLM.integrable_comp h1.2⟩
    exact hre.congr fun x _ => by simp only [Complex.reCLM_apply, Complex.ofReal_re]
  refine ⟨hint_real, ?_⟩
  have hval : (∫ x in (0 : ℝ)..U,
      ((1 : ℂ) / 1) ^ (2 * Complex.I * (x : ℂ)) /
        (riemannZeta (1 / 2 + (η : ℂ) + (x : ℂ) * Complex.I) *
          riemannZeta (1 / 2 + (η : ℂ) + ((-x : ℝ) : ℂ) * Complex.I))) =
      ((∫ x in (0 : ℝ)..U, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (∫ x in (0 : ℝ)..U,
        ((1 : ℂ) / 1) ^ (2 * Complex.I * (x : ℂ)) /
          (riemannZeta (1 / 2 + (η : ℂ) + (x : ℂ) * Complex.I) *
            riemannZeta (1 / 2 + (η : ℂ) + ((-x : ℝ) : ℂ) * Complex.I))) =
        ∫ x in (0 : ℝ)..U, Complex.ofRealCLM (‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2) :=
      intervalIntegral.integral_congr fun x _ => by simpa using hf_eq x
    rw [h1, Complex.ofRealCLM.intervalIntegral_comp_comm hint_real]
    rfl
  simp only [↓reduceIte, Nat.cast_one, mul_one, Complex.ofReal_im, abs_zero, add_zero,
    Real.one_rpow] at hbd
  rw [hval] at hbd
  have htri : ‖((∫ x in (0 : ℝ)..U, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)‖ ≤
      ‖(U : ℂ) * Dval‖ + C_R * U ^ (1 - ω + ω / 2) := by
    have h1 := norm_le_norm_sub_add
      ((∫ x in (0 : ℝ)..U, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)
      ((U : ℂ) * Dval)
    linarith
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..U, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  rw [Complex.norm_real, Real.norm_of_nonneg hnn, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ U)] at htri
  have hUexp : U ^ (1 - ω + ω / 2) ≤ U := by
    calc
      U ^ (1 - ω + ω / 2) ≤ U ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
      _ = U := Real.rpow_one U
  have hCR_U : C_R * U ^ (1 - ω + ω / 2) ≤ C_R * U := mul_le_mul_of_nonneg_left hUexp hCR_pos.le
  dsimp [C]
  nlinarith

lemma invZeta_L1_interval_bound {η ω θ ν A B : ℝ}
    (hη : 0 < η) (hηu : η ≤ 1 / 16) (hω : 0 < ω) (hν : 0 < ν)
    (hR : RatiosHyp η ω θ ν A B)
    (hcont : Continuous (fun x : ℝ => invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I))) :
    ∃ C : ℝ, 0 < C ∧
      (∀ U : ℝ, 2 ≤ U →
        ∫ x in (0 : ℝ)..U, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ≤ C * U) ∧
      (∀ U : ℝ, 0 ≤ U →
        ∫ x in (-U)..U, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ≤ 4 * C * (1 + U)) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := invZeta_L2_interval_bound hη hηu hω hν hR
  refine ⟨C₂ + 1, by positivity, ?_, ?_⟩
  · intro U hU
    have h1 := (hC₂ U hU).2
    have hle : ∀ x : ℝ, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ≤
        1 + ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2 := fun x => by
      nlinarith [sq_nonneg (‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ - 1)]
    calc
      ∫ x in (0 : ℝ)..U, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖
        ≤ ∫ x in (0 : ℝ)..U, (1 + ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith) (hcont.norm.intervalIntegrable _ _)
            (intervalIntegrable_const.add (hC₂ U hU).1) fun x _ => hle x
      _ = (∫ _x in (0 : ℝ)..U, (1 : ℝ)) +
            ∫ x in (0 : ℝ)..U, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2 :=
          intervalIntegral.integral_add intervalIntegrable_const (hC₂ U hU).1
      _ ≤ U + C₂ * U := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]; linarith
      _ = (C₂ + 1) * U := by ring
  · intro U hU
    have heven : ∀ x : ℝ, ‖invZeta ((1 / 2 + η : ℂ) + ((-x : ℝ) : ℂ) * Complex.I)‖ =
        ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ := by
      intro x
      have hconj : (1 / 2 + η : ℂ) + ((-x : ℝ) : ℂ) * Complex.I =
          starRingEnd ℂ ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp
      rw [hconj, invZeta_conj, Complex.norm_conj]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.norm.intervalIntegrable (-U) 0) (hcont.norm.intervalIntegrable 0 U)
    have hneg : ∫ x in (-U)..(0 : ℝ), ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ =
        ∫ x in (0 : ℝ)..U, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ := by
      have h1 := intervalIntegral.integral_comp_neg
        (f := fun x : ℝ => ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖) (a := 0) (b := U)
      simp only [neg_zero] at h1
      rw [← h1]
      exact intervalIntegral.integral_congr fun x _ => heven x
    rw [← hsplit, hneg]
    let V : ℝ := max U 2
    have hV2 : 2 ≤ V := le_max_right _ _
    have hUV : U ≤ V := le_max_left _ _
    have hmono : ∫ x in (0 : ℝ)..U, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ≤
        ∫ x in (0 : ℝ)..V, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ :=
      intervalIntegral.integral_mono_interval le_rfl hU hUV
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hcont.norm.intervalIntegrable 0 V)
    have hVbd : ∫ x in (0 : ℝ)..V, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ≤
        (C₂ + 1) * V := by
      have h1 := (hC₂ V hV2).2
      have hle : ∀ x : ℝ, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ≤
          1 + ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2 := fun x => by
        nlinarith [sq_nonneg (‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ - 1)]
      calc
        ∫ x in (0 : ℝ)..V, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖
          ≤ ∫ x in (0 : ℝ)..V, (1 + ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2) :=
            intervalIntegral.integral_mono_on (by linarith) (hcont.norm.intervalIntegrable _ _)
              (intervalIntegrable_const.add (hC₂ V hV2).1) fun x _ => hle x
        _ = (∫ _x in (0 : ℝ)..V, (1 : ℝ)) +
              ∫ x in (0 : ℝ)..V, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2 :=
            intervalIntegral.integral_add intervalIntegrable_const (hC₂ V hV2).1
        _ ≤ V + C₂ * V := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]; linarith
        _ = (C₂ + 1) * V := by ring
    have hVle : V ≤ 2 * (1 + U) := max_le (by linarith) (by linarith)
    nlinarith

/-- Weighted tail bound `∫_{|x| ≥ U} ‖invZeta(1/2+η+ix)‖ * |x|^{-m} dx ≤ C * U^{1-m}` for `m ≥ 2`. -/
lemma invZeta_L1_tail_bound {η : ℝ} {m : ℕ} (hm : 2 ≤ m) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hcont : Continuous (fun x : ℝ => invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)))
    (hL1 : ∀ U : ℝ, 2 ≤ U →
      ∫ x in (0 : ℝ)..U, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ≤ C₁ * U)
    {U : ℝ} (hU : 2 ≤ U)
    (hint : IntegrableOn (fun x : ℝ =>
      ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ * |x| ^ (-(m : ℝ)))
      {x : ℝ | U ≤ |x|}) :
    ∫ x in {x : ℝ | U ≤ |x|},
      ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ * |x| ^ (-(m : ℝ)) ≤
      8 * C₁ * U ^ (1 - (m : ℝ)) := by
  let g : ℝ → ℝ := fun x => ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ * |x| ^ (-(m : ℝ))
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x => mul_nonneg (norm_nonneg _) (by positivity)
  have hg_even : ∀ x : ℝ, g (-x) = g x := by
    intro x
    dsimp [g]
    have hconj : (1 / 2 + η : ℂ) + ((-x : ℝ) : ℂ) * Complex.I =
        starRingEnd ℂ ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    rw [hconj, invZeta_conj, Complex.norm_conj, abs_neg]
  have hset : {x : ℝ | U ≤ |x|} = Set.Iic (-U) ∪ Set.Ici U := by
    ext x; simp [le_abs]
    constructor
    · rintro (h | h); exact Or.inr h; exact Or.inl (by linarith)
    · rintro (h | h); exact Or.inr (by linarith); exact Or.inl h
  have hdisj : Disjoint (Set.Iic (-U)) (Set.Ici U) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    simp only [Set.mem_Iic, Set.mem_Ici] at hx1 hx2; linarith
  have hint_pos : IntegrableOn g (Set.Ici U) := hint.mono_set (by rw [hset]; exact Set.subset_union_right)
  have hint_neg : IntegrableOn g (Set.Iic (-U)) := hint.mono_set (by rw [hset]; exact Set.subset_union_left)
  have hneg_eq : ∫ x in Set.Iic (-U), g x = ∫ x in Set.Ici U, g x := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← integral_neg_eq_self (Set.indicator (Set.Iic (-U)) g)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : U ≤ x
    · have hx1 : -x ∈ Set.Iic (-U) := by simp; linarith
      have hx2 : x ∈ Set.Ici U := hx
      rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2, hg_even x]
    · have hx1 : -x ∉ Set.Iic (-U) := by simp; linarith
      have hx2 : x ∉ Set.Ici U := hx
      rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2]
  have hsplit : ∫ x in {x : ℝ | U ≤ |x|}, g x = 2 * ∫ x in Set.Ici U, g x := by
    rw [hset, setIntegral_union hdisj measurableSet_Ici hint_neg hint_pos, hneg_eq]; ring
  rw [hsplit]
  -- Bound `∫ x in Ici U, g x` by dyadic blocks `Ico (2^j * U) (2^(j+1) * U)`
  have hIci_eq : Set.Ici U = ⋃ j : ℕ, Set.Ico ((2 : ℝ) ^ j * U) ((2 : ℝ) ^ (j + 1) * U) := by
    ext x
    simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · intro hx
      have hxU : 1 ≤ x / U := (one_le_div (by linarith)).mpr hx
      let j : ℕ := Nat.floor (Real.logb 2 (x / U))
      have hlog_nn : 0 ≤ Real.logb 2 (x / U) := Real.logb_nonneg (by norm_num) hxU
      refine ⟨j, ?_, ?_⟩
      · have hj : (j : ℝ) ≤ Real.logb 2 (x / U) := Nat.floor_le hlog_nn
        have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hj
        rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at hpow
        exact (le_div_iff₀ (by linarith)).mp hpow
      · have hj : Real.logb 2 (x / U) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
        have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hj
        rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
          show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at hpow
        exact (div_lt_iff₀ (by linarith)).mp hpow
    · rintro ⟨j, h1, _⟩
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      nlinarith
  have hpw_disj : Pairwise (Function.onFun Disjoint fun j : ℕ => Set.Ico ((2 : ℝ) ^ j * U) ((2 : ℝ) ^ (j + 1) * U)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (by omega)).symm
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [hxi.2, hxj.1]
  have hpiece : ∀ j : ℕ,
      ∫ x in Set.Ico ((2 : ℝ) ^ j * U) ((2 : ℝ) ^ (j + 1) * U), g x ≤
        (2 * C₁ * U ^ (1 - (m : ℝ))) * ((2 : ℝ) ^ (1 - (m : ℝ))) ^ j := by
    intro j
    have ha : 0 < (2 : ℝ) ^ j * U := by positivity
    have hab : (2 : ℝ) ^ j * U ≤ (2 : ℝ) ^ (j + 1) * U := by
      have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    have hb2 : 2 ≤ (2 : ℝ) ^ (j + 1) * U := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hae : (Set.Ico ((2 : ℝ) ^ j * U) ((2 : ℝ) ^ (j + 1) * U) : Set ℝ) =ᵐ[volume]
        Set.Ioc ((2 : ℝ) ^ j * U) ((2 : ℝ) ^ (j + 1) * U) :=
      Ico_ae_eq_Ioc
    rw [setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hab]
    have hpt : ∀ x ∈ Set.Icc ((2 : ℝ) ^ j * U) ((2 : ℝ) ^ (j + 1) * U),
        g x ≤ ((2 : ℝ) ^ j * U) ^ (-(m : ℝ)) *
          ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ := by
      intro x hx
      dsimp [g]
      have hxpos : 0 < x := by linarith [hx.1]
      rw [abs_of_pos hxpos, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact Real.rpow_le_rpow_of_nonpos ha hx.1 (neg_nonpos.mpr (Nat.cast_nonneg m))
    have hint_g : IntervalIntegrable g volume ((2 : ℝ) ^ j * U) ((2 : ℝ) ^ (j + 1) * U) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact hint_pos.mono_set fun x hx => by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        change U ≤ x; nlinarith [hx.1]
    have hmono1 : ∫ x in ((2 : ℝ) ^ j * U)..((2 : ℝ) ^ (j + 1) * U), g x ≤
        ∫ x in ((2 : ℝ) ^ j * U)..((2 : ℝ) ^ (j + 1) * U),
          ((2 : ℝ) ^ j * U) ^ (-(m : ℝ)) *
            ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ :=
      intervalIntegral.integral_mono_on hab hint_g
        ((hcont.norm.intervalIntegrable _ _).const_mul _) hpt
    rw [intervalIntegral.integral_const_mul] at hmono1
    have hmono2 : ∫ x in ((2 : ℝ) ^ j * U)..((2 : ℝ) ^ (j + 1) * U),
        ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ≤
        ∫ x in (0 : ℝ)..((2 : ℝ) ^ (j + 1) * U),
          ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ :=
      intervalIntegral.integral_mono_interval ha.le hab le_rfl
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hcont.norm.intervalIntegrable 0 _)
    have hL1j := hL1 ((2 : ℝ) ^ (j + 1) * U) hb2
    have hcalc : ((2 : ℝ) ^ j * U) ^ (-(m : ℝ)) * (C₁ * ((2 : ℝ) ^ (j + 1) * U)) =
        (2 * C₁ * U ^ (1 - (m : ℝ))) * ((2 : ℝ) ^ (1 - (m : ℝ))) ^ j := by
      rw [Real.mul_rpow (by positivity) (by linarith : 0 ≤ U),
        ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        pow_succ, ← Real.rpow_natCast (2 : ℝ) j,
        ← Real.rpow_natCast ((2 : ℝ) ^ (1 - (m : ℝ))) j,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hUeq : U ^ (-(m : ℝ)) * U = U ^ (1 - (m : ℝ)) := by
        nth_rw 2 [← Real.rpow_one U]
        rw [← Real.rpow_add (by linarith : 0 < U)]; congr 1; ring
      have h2eq : (2 : ℝ) ^ ((j : ℝ) * -(m : ℝ)) * (2 : ℝ) ^ (j : ℝ) =
          (2 : ℝ) ^ ((1 - (m : ℝ)) * (j : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      calc
        (2 : ℝ) ^ ((j : ℝ) * -(m : ℝ)) * U ^ (-(m : ℝ)) * (C₁ * ((2 : ℝ) ^ (j : ℝ) * 2 * U))
          = (2 * C₁) * (U ^ (-(m : ℝ)) * U) * ((2 : ℝ) ^ ((j : ℝ) * -(m : ℝ)) * (2 : ℝ) ^ (j : ℝ)) := by ring
        _ = (2 * C₁ * U ^ (1 - (m : ℝ))) * (2 : ℝ) ^ ((1 - (m : ℝ)) * (j : ℝ)) := by rw [hUeq, h2eq]
    calc
      ∫ x in ((2 : ℝ) ^ j * U)..((2 : ℝ) ^ (j + 1) * U), g x
        ≤ ((2 : ℝ) ^ j * U) ^ (-(m : ℝ)) *
            ∫ x in ((2 : ℝ) ^ j * U)..((2 : ℝ) ^ (j + 1) * U),
              ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ := hmono1
      _ ≤ ((2 : ℝ) ^ j * U) ^ (-(m : ℝ)) * (C₁ * ((2 : ℝ) ^ (j + 1) * U)) :=
          mul_le_mul_of_nonneg_left (hmono2.trans hL1j) (by positivity)
      _ = (2 * C₁ * U ^ (1 - (m : ℝ))) * ((2 : ℝ) ^ (1 - (m : ℝ))) ^ j := hcalc
  have hr_lt : (2 : ℝ) ^ (1 - (m : ℝ)) ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ^ (1 - (m : ℝ)) ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith)
    rw [Real.rpow_neg_one, ← one_div] at h1
    exact h1
  have hr_nn : 0 ≤ (2 : ℝ) ^ (1 - (m : ℝ)) := by positivity
  have hsum_geom : Summable (fun j : ℕ =>
      (2 * C₁ * U ^ (1 - (m : ℝ))) * ((2 : ℝ) ^ (1 - (m : ℝ))) ^ j) :=
    (summable_geometric_of_lt_one hr_nn (by linarith)).mul_left _
  have hsum_int : ∫ x in Set.Ici U, g x =
      ∑' j : ℕ, ∫ x in Set.Ico ((2 : ℝ) ^ j * U) ((2 : ℝ) ^ (j + 1) * U), g x := by
    rw [hIci_eq]
    exact MeasureTheory.integral_iUnion (fun _ => measurableSet_Ico) hpw_disj
      (by rwa [← hIci_eq])
  have hsum_piece : Summable (fun j : ℕ =>
      ∫ x in Set.Ico ((2 : ℝ) ^ j * U) ((2 : ℝ) ^ (j + 1) * U), g x) :=
    Summable.of_nonneg_of_le (fun j => setIntegral_nonneg measurableSet_Ico fun x _ => hg_nn x)
      hpiece hsum_geom
  have hIci_le : ∫ x in Set.Ici U, g x ≤ 4 * C₁ * U ^ (1 - (m : ℝ)) := by
    rw [hsum_int]
    calc
      ∑' j : ℕ, ∫ x in Set.Ico ((2 : ℝ) ^ j * U) ((2 : ℝ) ^ (j + 1) * U), g x
        ≤ ∑' j : ℕ, (2 * C₁ * U ^ (1 - (m : ℝ))) * ((2 : ℝ) ^ (1 - (m : ℝ))) ^ j :=
          hsum_piece.tsum_le_tsum hpiece hsum_geom
      _ = (2 * C₁ * U ^ (1 - (m : ℝ))) * (1 - (2 : ℝ) ^ (1 - (m : ℝ)))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn (by linarith)]
      _ ≤ (2 * C₁ * U ^ (1 - (m : ℝ))) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
      _ = 4 * C₁ * U ^ (1 - (m : ℝ)) := by ring
  linarith

end

end GouChowla
