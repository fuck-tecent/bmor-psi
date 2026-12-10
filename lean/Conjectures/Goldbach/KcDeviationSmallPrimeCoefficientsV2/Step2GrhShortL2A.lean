import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.GridMeanSquare
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.SingularWheel

namespace KcDeviationSpcV2

open scoped BigOperators
open Finset Complex Real MeasureTheory KcDev.SingularWheel

noncomputable section

/-- Additive character `e(y) = exp(2 * π * i * y)`. -/
def eC (y : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))

lemma norm_eC (y : ℝ) : ‖eC y‖ = 1 := by
  unfold eC
  have h : 2 * Real.pi * Complex.I * (y : ℂ) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eC_zero : eC 0 = 1 := by simp [eC]

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eC_neg (x : ℝ) : eC (-x) = starRingEnd ℂ (eC x) := by
  unfold eC; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
  ring

lemma eC_int (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  have h : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma eC_nat_mul (k : ℕ) (x : ℝ) : eC ((k : ℝ) * x) = (eC x) ^ k := by
  unfold eC; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma continuous_eC : Continuous eC := by unfold eC; fun_prop

lemma continuous_sum_aux {ι E : Type*} [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma intervalIntegral_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ u in a..b, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun u => ∑ j ∈ s, f j u) volume a b := by
      convert IntervalIntegrable.sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj)) using 1
      ext u; simp
    rw [intervalIntegral.integral_add h1 h2, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

lemma integral_eC_int (m : ℤ) :
    (∫ x in (0 : ℝ)..1, eC ((m : ℝ) * x)) = if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [eC_zero]
  · simp only [hm, ite_false]
    have hc : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 := by
      have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hmC
    have hfn : (fun x : ℝ => eC ((m : ℝ) * x)) =
        (fun x : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ))) := by
      ext x; unfold eC; congr 1; push_cast; ring
    rw [hfn, integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
      rw [show 2 * Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h1, sub_self, zero_div]

/-- Elementary Bessel inequality on `[0, 1]` for continuous functions. -/
theorem bessel_unit_interval (G : ℝ → ℂ) (hG : Continuous G) (S : Finset ℕ) :
    ∑ n ∈ S, ‖∫ x in (0 : ℝ)..1, G x * eC (-(n : ℝ) * x)‖ ^ 2 ≤
      ∫ x in (0 : ℝ)..1, ‖G x‖ ^ 2 := by
  let c : ℕ → ℂ := fun n => ∫ x in (0 : ℝ)..1, G x * eC (-(n : ℝ) * x)
  let P : ℝ → ℂ := fun x => ∑ n ∈ S, c n * eC ((n : ℝ) * x)
  have hP : Continuous P := continuous_sum_aux S (fun n x => c n * eC ((n : ℝ) * x))
    (fun n _ => continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id)))
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, ‖G x - P x‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
  have hexp : ∀ x : ℝ,
      ‖G x - P x‖ ^ 2 = ‖G x‖ ^ 2 - 2 * (G x * starRingEnd ℂ (P x)).re + ‖P x‖ ^ 2 := by
    intro x
    have h := Complex.normSq_sub (G x) (P x)
    simp only [Complex.normSq_eq_norm_sq] at h
    rw [h]
    have hre : (G x * starRingEnd ℂ (P x)).re = (G x).re * (P x).re + (G x).im * (P x).im := by
      simp [Complex.mul_re]
    linarith
  have h1 : IntervalIntegrable (fun x => ‖G x‖ ^ 2) volume 0 1 :=
    (hG.norm.pow 2).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x => 2 * (G x * starRingEnd ℂ (P x)).re) volume 0 1 :=
    (continuous_const.mul (Complex.continuous_re.comp (hG.mul (Complex.continuous_conj.comp hP)))).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun x => ‖P x‖ ^ 2) volume 0 1 :=
    (hP.norm.pow 2).intervalIntegrable 0 1
  have hint_eq : (∫ x in (0 : ℝ)..1, ‖G x - P x‖ ^ 2) =
      (∫ x in (0 : ℝ)..1, ‖G x‖ ^ 2) -
      2 * (∫ x in (0 : ℝ)..1, (G x * starRingEnd ℂ (P x)).re) +
      (∫ x in (0 : ℝ)..1, ‖P x‖ ^ 2) := by
    simp_rw [hexp]
    rw [intervalIntegral.integral_add (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  have hcross : (∫ x in (0 : ℝ)..1, (G x * starRingEnd ℂ (P x)).re) = ∑ n ∈ S, ‖c n‖ ^ 2 := by
    have hcont_c : Continuous (fun x => G x * starRingEnd ℂ (P x)) :=
      hG.mul (Complex.continuous_conj.comp hP)
    have hre_int : (∫ x in (0 : ℝ)..1, (G x * starRingEnd ℂ (P x)).re) =
        (∫ x in (0 : ℝ)..1, G x * starRingEnd ℂ (P x)).re := by
      simpa using (Complex.reCLM.intervalIntegral_comp_comm (hcont_c.intervalIntegrable 0 1))
    rw [hre_int]
    have hsum_eq : (fun x => G x * starRingEnd ℂ (P x)) =
        fun x => ∑ n ∈ S, starRingEnd ℂ (c n) * (G x * eC (-(n : ℝ) * x)) := by
      ext x
      simp only [P, map_sum, map_mul, Finset.mul_sum, ← eC_neg]
      refine Finset.sum_congr rfl fun n _ => ?_
      have : -((n : ℝ) * x) = -(n : ℝ) * x := by ring
      rw [this]; ring
    rw [hsum_eq, intervalIntegral_finset_sum_aux]
    · simp_rw [intervalIntegral.integral_const_mul]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      change (starRingEnd ℂ (c n) * c n).re = ‖c n‖ ^ 2
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    · intro n _
      exact (continuous_const.mul (hG.mul (continuous_eC.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  have hPnorm : (∫ x in (0 : ℝ)..1, ‖P x‖ ^ 2) = ∑ n ∈ S, ‖c n‖ ^ 2 := by
    have hpt : ∀ x : ℝ, (‖P x‖ ^ 2 : ℝ) = (P x * starRingEnd ℂ (P x)).re := by
      intro x
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hpt]
    have hcont_P : Continuous (fun x => P x * starRingEnd ℂ (P x)) :=
      hP.mul (Complex.continuous_conj.comp hP)
    have hre_int : (∫ x in (0 : ℝ)..1, (P x * starRingEnd ℂ (P x)).re) =
        (∫ x in (0 : ℝ)..1, P x * starRingEnd ℂ (P x)).re := by
      simpa using (Complex.reCLM.intervalIntegral_comp_comm (hcont_P.intervalIntegrable 0 1))
    rw [hre_int]
    have hprod : (fun x => P x * starRingEnd ℂ (P x)) =
        fun x => ∑ n ∈ S, ∑ m ∈ S, (c n * starRingEnd ℂ (c m)) * eC (((n : ℤ) - (m : ℤ) : ℤ) * x) := by
      ext x
      simp only [P, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← eC_neg]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      have he : eC ((n : ℝ) * x) * eC (-((m : ℝ) * x)) = eC (((n : ℤ) - (m : ℤ) : ℤ) * x) := by
        rw [← eC_add]; congr 1; push_cast; ring
      rw [mul_mul_mul_comm, he]
    rw [hprod, intervalIntegral_finset_sum_aux]
    · have hinner_int : ∀ n ∈ S,
          (∫ x in (0 : ℝ)..1, ∑ m ∈ S, (c n * starRingEnd ℂ (c m)) * eC (((n : ℤ) - (m : ℤ) : ℤ) * x)) =
          c n * starRingEnd ℂ (c n) := by
        intro n hn
        rw [intervalIntegral_finset_sum_aux]
        · simp_rw [intervalIntegral.integral_const_mul, integral_eC_int]
          have hcond : ∀ m ∈ S,
              c n * starRingEnd ℂ (c m) * (if (n : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0) =
              if m = n then c n * starRingEnd ℂ (c m) else 0 := by
            intro m _
            by_cases hmn : m = n
            · subst hmn; simp
            · have : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
              simp [hmn, this]
          rw [Finset.sum_congr rfl hcond, Finset.sum_ite_eq' S n, if_pos hn]
        · intro m _
          exact (continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      rw [Finset.sum_congr rfl hinner_int, Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    · intro n _
      exact (continuous_sum_aux S (fun m x => (c n * starRingEnd ℂ (c m)) * eC (((n : ℤ) - (m : ℤ) : ℤ) * x))
        (fun m _ => continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  rw [hcross, hPnorm] at hint_eq
  linarith

/-- Convert any real interval filter `TS` on `Icc 1 ⌊h⌋₊` into an `Ioc x1 x2` with `|x2 - x1 - (hi - lo)| ≤ 2`. -/
lemma interval_filter_eq_Ioc {h lo hi : ℝ} {lc rc : Bool}
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ h) :
    let TS := (Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
      (if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
      (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
    ∃ x1 x2 : ℕ, x1 ≤ x2 ∧ x2 ≤ Nat.floor h ∧
      TS = Finset.Ioc x1 x2 ∧ |((x2 : ℝ) - (x1 : ℝ)) - (hi - lo)| ≤ 2 := by
  intro TS
  by_cases hne : TS.Nonempty
  · let m := TS.min' hne
    let M := TS.max' hne
    have hm_mem : m ∈ TS := Finset.min'_mem TS hne
    have hM_mem : M ∈ TS := Finset.max'_mem TS hne
    have hm_le_M : m ≤ M := Finset.min'_le TS M hM_mem
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).1
    have hM_le_h : M ≤ Nat.floor h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).2
    refine ⟨m - 1, M, by omega, hM_le_h, ?_, ?_⟩
    · ext t
      simp only [Finset.mem_Ioc]
      constructor
      · intro ht
        have h1 : m ≤ t := Finset.min'_le TS t ht
        have h2 : t ≤ M := Finset.le_max' TS t ht
        omega
      · rintro ⟨ht1, ht2⟩
        have hmt : m ≤ t := by omega
        have hm_f := (Finset.mem_filter.mp hm_mem).2
        have hM_f := (Finset.mem_filter.mp hM_mem).2
        simp only [TS, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
        · cases lc <;> simp at hm_f ⊢
          · exact lt_of_lt_of_le hm_f.1 (by exact_mod_cast hmt)
          · exact le_trans hm_f.1 (by exact_mod_cast hmt)
        · cases rc <;> simp at hM_f ⊢
          · exact lt_of_le_of_lt (by exact_mod_cast ht2) hM_f.2
          · exact le_trans (by exact_mod_cast ht2) hM_f.2
    · have hm_f := (Finset.mem_filter.mp hm_mem).2
      have hM_f := (Finset.mem_filter.mp hM_mem).2
      have hlo_le_m : lo ≤ (m : ℝ) := by cases lc <;> simp at hm_f <;> linarith
      have hm1_le_lo : ((m - 1 : ℕ) : ℝ) ≤ lo := by
        by_cases hm_eq1 : m = 1
        · rw [hm_eq1]; simp; exact hlo
        · have hnot : m - 1 ∉ TS := fun h => by have := Finset.min'_le TS (m - 1) h; omega
          by_contra hlt
          push Not at hlt
          apply hnot
          simp only [TS, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
          · cases lc <;> simp <;> linarith
          · have hle : ((m - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show m - 1 ≤ M by omega)
            cases rc <;> simp at hM_f ⊢ <;> linarith
      have hM_le_hi : (M : ℝ) ≤ hi := by cases rc <;> simp at hM_f <;> linarith
      have hhi_le_M1 : hi ≤ (M : ℝ) + 1 := by
        by_cases hM_top : M = Nat.floor h
        · rw [hM_top]; linarith [Nat.lt_floor_add_one h]
        · have hnot : M + 1 ∉ TS := fun h => by have := Finset.le_max' TS (M + 1) h; omega
          by_contra hlt
          push Not at hlt
          apply hnot
          simp only [TS, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
          · have hge : (m : ℝ) ≤ (M : ℝ) + 1 := by
              have : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm_le_M
              linarith
            cases lc <;> simp at hm_f ⊢ <;> linarith
          · cases rc <;> simp <;> linarith
      have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
      rw [abs_le]; constructor <;> linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, 0, le_rfl, Nat.zero_le _, by simp [hne], ?_⟩
    have hlen : hi - lo ≤ 2 := by
      by_contra hgt
      push Not at hgt
      let t0 := Nat.floor lo + 1
      have ht0_mem : t0 ∈ TS := by
        have ht0_gt : lo < (t0 : ℝ) := by
          simp only [t0, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one lo
        have ht0_le : (t0 : ℝ) ≤ lo + 1 := by
          simp only [t0, Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le hlo]
        have ht0_le_h : t0 ≤ Nat.floor h := Nat.le_floor (by linarith)
        simp only [TS, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, ht0_le_h⟩, ?_, ?_⟩
        · cases lc <;> simp <;> linarith
        · cases rc <;> simp <;> linarith
      rw [hne] at ht0_mem
      exact Finset.notMem_empty t0 ht0_mem
    rw [abs_le]; constructor <;> norm_num <;> linarith

/-- Lower bound `‖eC y - 1‖ ≥ 4 * |y|` for `|y| ≤ 1 / 2`. -/
lemma norm_eC_sub_one_ge {y : ℝ} (hy : |y| ≤ 1 / 2) :
    4 * |y| ≤ ‖eC y - 1‖ := by
  have hnorm : ‖eC y - 1‖ = 2 * |Real.sin (Real.pi * y)| := by
    have h1 : eC y - 1 = eC (y / 2) * (eC (y / 2) - eC (-(y / 2))) := by
      rw [mul_sub, ← eC_add, ← eC_add]
      have : y / 2 + y / 2 = y := by ring
      have h0 : y / 2 + -(y / 2) = 0 := by ring
      rw [this, h0, eC_zero]
    rw [h1, norm_mul, norm_eC, one_mul]
    have h2 : eC (y / 2) - eC (-(y / 2)) = 2 * Complex.I * (Real.sin (Real.pi * y) : ℂ) := by
      unfold eC
      have ha : 2 * Real.pi * Complex.I * ((y / 2 : ℝ) : ℂ) = ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hb : 2 * Real.pi * Complex.I * ((-(y / 2) : ℝ) : ℂ) = ((-(Real.pi * y) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
      ring
    rw [h2, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hpi_y : 0 ≤ Real.pi * |y| := mul_nonneg Real.pi_pos.le (abs_nonneg y)
  have hpi_le : Real.pi * |y| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin hpi_y hpi_le
  have hsin_nn : 0 ≤ Real.sin (Real.pi * |y|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpi_y (by linarith [Real.pi_pos])
  have habs_sin : |Real.sin (Real.pi * y)| = Real.sin (Real.pi * |y|) := by
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hsin_nn ⊢
      exact abs_of_nonneg hsin_nn
    · rw [abs_of_neg hy0] at hsin_nn ⊢
      rw [mul_neg, Real.sin_neg] at hsin_nn
      rw [abs_of_nonpos (by linarith), mul_neg, Real.sin_neg]
  rw [habs_sin]
  have hcancel : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by field_simp [Real.pi_ne_zero]
  linarith

/-- Bound on a finite geometric progression of unit-modulus phases `eC (m * y)`. -/
lemma norm_sum_Ico_eC_le {a c : ℕ} {y : ℝ} (hy0 : y ≠ 0) (hy : |y| ≤ 1 / 2) :
    ‖∑ m ∈ Finset.Ico a c, eC ((m : ℝ) * y)‖ ≤ 1 / (2 * |y|) := by
  by_cases hac : a < c
  · have hsum : (∑ m ∈ Finset.Ico a c, eC ((m : ℝ) * y)) * (eC y - 1) =
        eC ((c : ℝ) * y) - eC ((a : ℝ) * y) := by
      simp_rw [eC_nat_mul]
      exact geom_sum_Ico_mul (eC y) (le_of_lt hac)
    have hnorm_lhs : ‖∑ m ∈ Finset.Ico a c, eC ((m : ℝ) * y)‖ * ‖eC y - 1‖ ≤ 2 := by
      rw [← norm_mul, hsum]
      calc
        ‖eC ((c : ℝ) * y) - eC ((a : ℝ) * y)‖ ≤ ‖eC ((c : ℝ) * y)‖ + ‖eC ((a : ℝ) * y)‖ :=
          norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_eC, norm_eC]
        _ = 2 := by norm_num
    have hden := norm_eC_sub_one_ge hy
    have hpos : 0 < 4 * |y| := by have := abs_pos.mpr hy0; positivity
    have h1 : ‖∑ m ∈ Finset.Ico a c, eC ((m : ℝ) * y)‖ * (4 * |y|) ≤ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hden (norm_nonneg _)) hnorm_lhs
    rw [le_div_iff₀ (by positivity)]
    linarith
  · have hemp : Finset.Ico a c = ∅ := Finset.Ico_eq_empty hac
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity

lemma coprime_mod_iff (t q : ℕ) : Nat.Coprime (Nat.mod t q) q ↔ Nat.Coprime t q := by
  simp only [Nat.Coprime]
  change Nat.gcd (t % q) q = 1 ↔ Nat.gcd t q = 1
  rw [← Nat.gcd_rec q t, Nat.gcd_comm]

/-- Kernel decay bound `‖∑_{t ∈ TS'} eC(sgn * t * (b/q + u))‖ ≤ 1 / (2 * |u|)` for `0 < |u| ≤ 1/(2q)`. -/
theorem norm_kernel_coprime_le {q x1 x2 b : ℕ} (hq : 1 ≤ q) {sgn u : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hu0 : u ≠ 0) (hu : |u| ≤ 1 / (2 * (q : ℝ))) :
    let TS' := (Finset.Ioc x1 x2).filter (fun t => Nat.Coprime t q)
    ‖∑ t ∈ TS', eC (sgn * (t : ℝ) * ((b : ℝ) / (q : ℝ) + u))‖ ≤ 1 / (2 * |u|) := by
  intro TS'
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  let U := (Finset.range q).filter (fun r => Nat.Coprime r q)
  have hgroup :
      (∑ t ∈ TS', eC (sgn * (t : ℝ) * ((b : ℝ) / (q : ℝ) + u))) =
      ∑ r ∈ U, ∑ t ∈ TS'.filter (fun t => Nat.mod t q = r),
        eC (sgn * (t : ℝ) * ((b : ℝ) / (q : ℝ) + u)) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (g := fun t => Nat.mod t q) ?_ _
    intro t ht
    have hcop : Nat.Coprime t q := (Finset.mem_filter.mp ht).2
    simp only [U, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt t hqpos, (coprime_mod_iff t q).mpr hcop⟩
  rw [hgroup]
  have hterm : ∀ r ∈ U,
      ‖∑ t ∈ TS'.filter (fun t => Nat.mod t q = r),
        eC (sgn * (t : ℝ) * ((b : ℝ) / (q : ℝ) + u))‖ ≤ 1 / (2 * (q : ℝ) * |u|) := by
    intro r hr
    let Sr := TS'.filter (fun t => Nat.mod t q = r)
    by_cases hne : Sr.Nonempty
    · have hr_lt : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hr_cop : Nat.Coprime r q := (Finset.mem_filter.mp hr).2
      let m1 := (Sr.min' hne) / q
      let m2 := (Sr.max' hne) / q
      have hSr_eq : Sr = (Finset.Ico m1 (m2 + 1)).image (fun m => r + m * q) := by
        ext t
        simp only [Finset.mem_image, Finset.mem_Ico]
        constructor
        · intro ht
          have hmod : Nat.mod t q = r := (Finset.mem_filter.mp ht).2
          have h1 : Sr.min' hne ≤ t := Finset.min'_le Sr t ht
          have h2 : t ≤ Sr.max' hne := Finset.le_max' Sr t ht
          refine ⟨t / q, ⟨Nat.div_le_div_right h1, Nat.lt_succ_of_le (Nat.div_le_div_right h2)⟩, ?_⟩
          have hdiv := Nat.div_add_mod t q
          change q * (t / q) + Nat.mod t q = t at hdiv
          rw [hmod, mul_comm] at hdiv
          omega
        · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
          have hmin_mem : Sr.min' hne ∈ Sr := Finset.min'_mem Sr hne
          have hmax_mem : Sr.max' hne ∈ Sr := Finset.max'_mem Sr hne
          have hmin_mod : Nat.mod (Sr.min' hne) q = r := (Finset.mem_filter.mp hmin_mem).2
          have hmax_mod : Nat.mod (Sr.max' hne) q = r := (Finset.mem_filter.mp hmax_mem).2
          have hmin_eq : Sr.min' hne = r + m1 * q := by
            have hd := Nat.div_add_mod (Sr.min' hne) q
            change q * m1 + Nat.mod (Sr.min' hne) q = Sr.min' hne at hd
            rw [hmin_mod, mul_comm] at hd; omega
          have hmax_eq : Sr.max' hne = r + m2 * q := by
            have hd := Nat.div_add_mod (Sr.max' hne) q
            change q * m2 + Nat.mod (Sr.max' hne) q = Sr.max' hne at hd
            rw [hmax_mod, mul_comm] at hd; omega
          have hmin_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmin_mem).1).1
          have hmax_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmax_mem).1).1
          have hm_le : m ≤ m2 := by omega
          have hge_min : Sr.min' hne ≤ r + m * q := by
            rw [hmin_eq]; exact Nat.add_le_add_left (Nat.mul_le_mul_right q hm1) r
          have hle_max : r + m * q ≤ Sr.max' hne := by
            rw [hmax_eq]; exact Nat.add_le_add_left (Nat.mul_le_mul_right q hm_le) r
          have hmod_eq : Nat.mod (r + m * q) q = r := by
            change (r + m * q) % q = r
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          have hcop_rm : Nat.Coprime (r + m * q) q := by
            rw [← coprime_mod_iff, hmod_eq]
            exact hr_cop
          simp only [Sr, TS', Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨⟨by omega, by omega⟩, hcop_rm⟩, hmod_eq⟩
      have hinj : Set.InjOn (fun m : ℕ => r + m * q) (Finset.Ico m1 (m2 + 1) : Set ℕ) := by
        intro a _ c _ heq
        dsimp only at heq
        exact Nat.eq_of_mul_eq_mul_right hqpos (Nat.add_left_cancel heq)
      change ‖∑ t ∈ Sr, eC (sgn * (t : ℝ) * ((b : ℝ) / (q : ℝ) + u))‖ ≤ 1 / (2 * (q : ℝ) * |u|)
      rw [hSr_eq, Finset.sum_image hinj]
      have hfactor :
          (∑ m ∈ Finset.Ico m1 (m2 + 1), eC (sgn * ((r + m * q : ℕ) : ℝ) * ((b : ℝ) / (q : ℝ) + u))) =
          eC (sgn * (r : ℝ) * ((b : ℝ) / (q : ℝ) + u)) *
            ∑ m ∈ Finset.Ico m1 (m2 + 1), eC ((m : ℝ) * (sgn * (q : ℝ) * u)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← eC_add]
        have hqne : (q : ℝ) ≠ 0 := hqR.ne'
        rcases hsgn with rfl | rfl
        · have hphase : 1 * ((r + m * q : ℕ) : ℝ) * ((b : ℝ) / (q : ℝ) + u) =
              (1 * (r : ℝ) * ((b : ℝ) / (q : ℝ) + u) + (m : ℝ) * (1 * (q : ℝ) * u)) +
              (((m * b : ℕ) : ℤ) : ℝ) := by
            push_cast; field_simp [hqne]; ring
          rw [hphase, eC_add, eC_int, mul_one]
        · have hphase : (-1 : ℝ) * ((r + m * q : ℕ) : ℝ) * ((b : ℝ) / (q : ℝ) + u) =
              ((-1 : ℝ) * (r : ℝ) * ((b : ℝ) / (q : ℝ) + u) + (m : ℝ) * ((-1 : ℝ) * (q : ℝ) * u)) +
              ((-((m * b : ℕ) : ℤ) : ℤ) : ℝ) := by
            push_cast; field_simp [hqne]; ring
          rw [hphase, eC_add, eC_int, mul_one]
      rw [hfactor, norm_mul, norm_eC, one_mul]
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hy_abs : |sgn * (q : ℝ) * u| = (q : ℝ) * |u| := by
        rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hqR]
      have hy0 : sgn * (q : ℝ) * u ≠ 0 := by
        intro h
        have : |sgn * (q : ℝ) * u| = 0 := by rw [h, abs_zero]
        rw [hy_abs] at this
        have : 0 < (q : ℝ) * |u| := mul_pos hqR (abs_pos.mpr hu0)
        linarith
      have hy_le : |sgn * (q : ℝ) * u| ≤ 1 / 2 := by
        rw [hy_abs]
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ))).mp hu
        linarith
      have hgeo := norm_sum_Ico_eC_le (a := m1) (c := m2 + 1) hy0 hy_le
      rw [hy_abs] at hgeo
      linarith [show 1 / (2 * ((q : ℝ) * |u|)) = 1 / (2 * (q : ℝ) * |u|) by ring]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      change ‖∑ t ∈ Sr, eC (sgn * (t : ℝ) * ((b : ℝ) / (q : ℝ) + u))‖ ≤ 1 / (2 * (q : ℝ) * |u|)
      rw [hne, Finset.sum_empty, norm_zero]
      positivity
  have hU_card : (U.card : ℝ) ≤ (q : ℝ) := by
    have hsub : U ⊆ Finset.range q := Finset.filter_subset _ _
    have hc : U.card ≤ (Finset.range q).card := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    exact_mod_cast hc
  calc
    ‖∑ r ∈ U, ∑ t ∈ TS'.filter (fun t => Nat.mod t q = r),
        eC (sgn * (t : ℝ) * ((b : ℝ) / (q : ℝ) + u))‖
      ≤ ∑ r ∈ U, ‖∑ t ∈ TS'.filter (fun t => Nat.mod t q = r),
          eC (sgn * (t : ℝ) * ((b : ℝ) / (q : ℝ) + u))‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ U, (1 / (2 * (q : ℝ) * |u|)) := Finset.sum_le_sum hterm
    _ = (U.card : ℝ) * (1 / (2 * (q : ℝ) * |u|)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) * (1 / (2 * (q : ℝ) * |u|)) := by gcongr
    _ = 1 / (2 * |u|) := by field_simp [hqR.ne']

/-- Elementary bound `‖exp w - 1‖ ≤ ‖w‖ * exp ‖w‖` via FTC on `[0, 1]`. -/
lemma norm_exp_sub_one_le_mul_exp (w : ℂ) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * w)) (w * Complex.exp ((t : ℂ) * w)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) (1 * w) t :=
      (Complex.ofRealCLM.hasDerivAt).mul_const w
    simpa [one_mul, mul_comm] using h1.cexp
  have hcont : Continuous (fun s : ℝ => w * Complex.exp ((s : ℂ) * w)) := by fun_prop
  have hint : Complex.exp w - 1 = ∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h
    exact h.symm
  rw [hint]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖w * Complex.exp ((t : ℂ) * w)‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [norm_mul, Complex.norm_exp]
    gcongr
    have hre : ((t : ℂ) * w).re = t * w.re := by simp [Complex.mul_re]
    rw [hre]
    calc
      t * w.re ≤ t * ‖w‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm w) ht.1.le
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
      _ = ‖w‖ := one_mul _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- Elementary bound `‖exp w - 1 - w‖ ≤ ‖w‖^2 * exp ‖w‖` via FTC on `[0, 1]`. -/
lemma norm_exp_sub_one_sub_le_sq_exp (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * w) - (s : ℂ) * w)
        (w * (Complex.exp ((t : ℂ) * w) - 1)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) (1 * w) t :=
      (Complex.ofRealCLM.hasDerivAt).mul_const w
    have h2 := h1.cexp.sub h1
    convert h2 using 1
    ring
  have hcont : Continuous (fun s : ℝ => w * (Complex.exp ((s : ℂ) * w) - 1)) := by fun_prop
  have hint : Complex.exp w - 1 - w = ∫ t in (0 : ℝ)..1, w * (Complex.exp ((t : ℂ) * w) - 1) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero] at h
    rw [h]; ring
  rw [hint]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖w * (Complex.exp ((t : ℂ) * w) - 1)‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [norm_mul]
    have htw : ‖(t : ℂ) * w‖ ≤ ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)).trans (by rw [one_mul])
    have h1 := norm_exp_sub_one_le_mul_exp ((t : ℂ) * w)
    have h2 : ‖(t : ℂ) * w‖ * Real.exp ‖(t : ℂ) * w‖ ≤ ‖w‖ * Real.exp ‖w‖ := by gcongr
    calc
      ‖w‖ * ‖Complex.exp ((t : ℂ) * w) - 1‖ ≤ ‖w‖ * (‖w‖ * Real.exp ‖w‖) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg w)
      _ = ‖w‖ ^ 2 * Real.exp ‖w‖ := by ring
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- Lower bound `‖1 - exp(-ζ)‖ ≥ ‖ζ‖ / π` for `0 < Re(ζ) ≤ 1/2` and `|Im(ζ)| ≤ π`. -/
lemma norm_one_sub_exp_neg_ge {ζ : ℂ} (hre0 : 0 < ζ.re) (hre1 : ζ.re ≤ 1 / 2)
    (him : |ζ.im| ≤ Real.pi) :
    ‖ζ‖ / Real.pi ≤ ‖1 - Complex.exp (-ζ)‖ := by
  set x := ζ.re
  set y := ζ.im
  have hexp_ge_half : (1 : ℝ) / 2 ≤ Real.exp (-x) := by
    have h1 : Real.exp x ≤ 2 := by
      have hsq : Real.exp x * Real.exp x = Real.exp (2 * x) := by rw [← Real.exp_add]; ring_nf
      have h2x : Real.exp (2 * x) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos x]
    rw [Real.exp_neg]
    exact one_div_le_one_div_of_le (Real.exp_pos x) h1 |>.trans_eq (by rw [one_div])
  have h1_sub_exp : x / 2 ≤ 1 - Real.exp (-x) := by
    have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h2 : Real.exp (-x) ≤ 1 / (1 + x) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) h1
    have h3 : x / 2 ≤ 1 - 1 / (1 + x) := by
      rw [show 1 - 1 / (1 + x) = x / (1 + x) by field_simp [show (1 + x : ℝ) ≠ 0 by linarith]; ring]
      exact div_le_div_of_nonneg_left hre0.le (by linarith) (by linarith)
    linarith
  have hsin_ge : |y| / Real.pi ≤ |Real.sin (y / 2)| := by
    have hy0 : 0 ≤ |y| / 2 := by positivity
    have hy1 : |y| / 2 ≤ Real.pi / 2 := by linarith
    have hsin := Real.mul_le_sin hy0 hy1
    have hsin_nn : 0 ≤ Real.sin (|y| / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_pos])
    have habs : |Real.sin (y / 2)| = Real.sin (|y| / 2) := by
      rcases le_or_gt 0 y with h0 | h0
      · rw [abs_of_nonneg h0] at hsin_nn ⊢
        exact abs_of_nonneg hsin_nn
      · rw [abs_of_neg h0] at hsin_nn ⊢
        rw [neg_div, Real.sin_neg] at hsin_nn
        rw [abs_of_nonpos (by linarith), neg_div, Real.sin_neg]
    rw [habs]
    have hcancel : 2 / Real.pi * (|y| / 2) = |y| / Real.pi := by field_simp [Real.pi_ne_zero]
    linarith
  have hnsq : ‖1 - Complex.exp (-ζ)‖ ^ 2 =
      (1 - Real.exp (-x)) ^ 2 + 4 * Real.exp (-x) * (Real.sin (y / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre_e : (Complex.exp (-ζ)).re = Real.exp (-x) * Real.cos y := by
      rw [Complex.exp_re]; simp [x, y]
    have him_e : (Complex.exp (-ζ)).im = -Real.exp (-x) * Real.sin y := by
      rw [Complex.exp_im]; simp [x, y]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hre_e, him_e, zero_sub]
    have hcos : Real.cos y = 1 - 2 * (Real.sin (y / 2)) ^ 2 := by
      have h := Real.cos_two_mul (y / 2)
      have hsc := Real.sin_sq_add_cos_sq (y / 2)
      have h2y : 2 * (y / 2) = y := by ring
      rw [h2y] at h
      linarith
    have hsc2 := Real.sin_sq_add_cos_sq y
    calc
      (1 - Real.exp (-x) * Real.cos y) * (1 - Real.exp (-x) * Real.cos y) +
          -(-Real.exp (-x) * Real.sin y) * -(-Real.exp (-x) * Real.sin y)
        = 1 - 2 * Real.exp (-x) * Real.cos y + (Real.exp (-x)) ^ 2 * ((Real.sin y) ^ 2 + (Real.cos y) ^ 2) := by ring
      _ = 1 - 2 * Real.exp (-x) * Real.cos y + (Real.exp (-x)) ^ 2 := by rw [hsc2, mul_one]
      _ = (1 - Real.exp (-x)) ^ 2 + 2 * Real.exp (-x) * (1 - Real.cos y) := by ring
      _ = (1 - Real.exp (-x)) ^ 2 + 4 * Real.exp (-x) * (Real.sin (y / 2)) ^ 2 := by rw [hcos]; ring
  have hpi2 : (Real.pi : ℝ) ^ 2 ≥ 4 := by have := Real.pi_gt_three; nlinarith
  have hsq_ge : (‖ζ‖ / Real.pi) ^ 2 ≤ ‖1 - Complex.exp (-ζ)‖ ^ 2 := by
    rw [hnsq, div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1 : (x / 2) ^ 2 ≤ (1 - Real.exp (-x)) ^ 2 := by nlinarith
    have h2 : (|y| / Real.pi) ^ 2 ≤ (Real.sin (y / 2)) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hsin_ge 2
      rwa [sq_abs] at h
    have h3 : 2 * (|y| / Real.pi) ^ 2 ≤ 4 * Real.exp (-x) * (Real.sin (y / 2)) ^ 2 := by
      have hnn : 0 ≤ (|y| / Real.pi) ^ 2 := sq_nonneg _
      nlinarith
    have h4 : (x * x + y * y) / Real.pi ^ 2 ≤ (x / 2) ^ 2 + 2 * (|y| / Real.pi) ^ 2 := by
      have hx : x * x / Real.pi ^ 2 ≤ (x / 2) ^ 2 := by
        rw [show (x / 2) ^ 2 = x * x / 4 by ring]
        exact div_le_div_of_nonneg_left (mul_self_nonneg x) (by norm_num) hpi2
      have hy : y * y / Real.pi ^ 2 ≤ 2 * (|y| / Real.pi) ^ 2 := by
        rw [div_pow, sq_abs]
        have : 0 ≤ y ^ 2 / Real.pi ^ 2 := by positivity
        nlinarith [show y * y / Real.pi ^ 2 = y ^ 2 / Real.pi ^ 2 by ring]
      linarith [show (x * x + y * y) / Real.pi ^ 2 = x * x / Real.pi ^ 2 + y * y / Real.pi ^ 2 by ring]
    linarith
  nlinarith [norm_nonneg (1 - Complex.exp (-ζ)), div_nonneg (norm_nonneg ζ) Real.pi_pos.le]

/-- Pointwise bound on `exp(-a * w_u) / (1 - exp(-q * w_u)) - 1 / (q * w_u)`. -/
lemma norm_geom_model_diff_le {N : ℝ} (hN : 3 ≤ N) {q a : ℕ} (hq : 1 ≤ q)
    (hqN : (q : ℝ) ≤ N / 2) (ha : a < q) {u : ℝ} (hu : |u| ≤ 1 / (2 * (q : ℝ))) :
    let wu : ℂ := ((N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ))
    ‖Complex.exp (-((a : ℂ) * wu)) / (1 - Complex.exp (-((q : ℂ) * wu))) -
      1 / ((q : ℂ) * wu)‖ ≤ 400 := by
  intro wu
  set ζ : ℂ := (q : ℂ) * wu
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hN0 : 0 < N := by linarith
  have hre : ζ.re = (q : ℝ) / N := by
    simp only [ζ, wu, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.sub_re, Complex.sub_im, Complex.inv_re, Complex.inv_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, mul_zero]
    simp [Complex.normSq_ofReal]
    field_simp [hN0.ne']
  have him : ζ.im = -(2 * Real.pi * (q : ℝ) * u) := by
    have hwu_im : wu.im = -(2 * Real.pi * u) := by simp [wu]
    have hq_im : (q : ℂ).im = 0 := Complex.natCast_im q
    have hq_re : (q : ℂ).re = (q : ℝ) := Complex.natCast_re q
    rw [show ζ = (q : ℂ) * wu from rfl, Complex.mul_im, hq_re, hq_im, hwu_im]
    ring
  have hre0 : 0 < ζ.re := by rw [hre]; positivity
  have hre1 : ζ.re ≤ 1 / 2 := by rw [hre]; rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
  have him_le : |ζ.im| ≤ Real.pi := by
    rw [him, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
      abs_of_pos hqR]
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ))).mp hu
    nlinarith [Real.pi_pos]
  have hζ_norm_le : ‖ζ‖ ≤ 4 := by
    have h1 : ‖ζ‖ ≤ |ζ.re| + |ζ.im| := Complex.norm_le_abs_re_add_abs_im ζ
    rw [abs_of_pos hre0] at h1
    linarith [Real.pi_lt_d2]
  have hζ_ne : ζ ≠ 0 := by intro h; rw [h, Complex.zero_re] at hre0; linarith
  have hden_ge := norm_one_sub_exp_neg_ge hre0 hre1 him_le
  have hden_ne : 1 - Complex.exp (-ζ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hden_ge
    have : 0 < ‖ζ‖ / Real.pi := div_pos (norm_pos_iff.mpr hζ_ne) Real.pi_pos
    linarith
  have ha_eq : -((a : ℂ) * wu) = -(((a : ℝ) / (q : ℝ) : ℝ) : ℂ) * ζ := by
    simp only [ζ]
    push_cast
    field_simp [show (q : ℂ) ≠ 0 by exact_mod_cast hqR.ne']
  have hfrac : Complex.exp (-((a : ℂ) * wu)) / (1 - Complex.exp (-ζ)) - 1 / ζ =
      (ζ * (Complex.exp (-((a : ℂ) * wu)) - 1) + (Complex.exp (-ζ) - 1 + ζ)) /
      (ζ * (1 - Complex.exp (-ζ))) := by
    field_simp [hζ_ne, hden_ne]; ring
  rw [hfrac, norm_div, norm_mul]
  have hθ_le : ‖-((a : ℂ) * wu)‖ ≤ ‖ζ‖ := by
    rw [ha_eq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg a) hqR.le)]
    have h1 : (a : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hqR).mpr (by exact_mod_cast ha.le)
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg ζ)).trans (by rw [one_mul])
  have hnum1 : ‖ζ * (Complex.exp (-((a : ℂ) * wu)) - 1)‖ ≤ ‖ζ‖ ^ 2 * Real.exp 4 := by
    rw [norm_mul]
    have h1 := norm_exp_sub_one_le_mul_exp (-((a : ℂ) * wu))
    have h2 : ‖-((a : ℂ) * wu)‖ * Real.exp ‖-((a : ℂ) * wu)‖ ≤ ‖ζ‖ * Real.exp 4 := by
      gcongr
      exact hθ_le.trans hζ_norm_le
    calc
      ‖ζ‖ * ‖Complex.exp (-((a : ℂ) * wu)) - 1‖ ≤ ‖ζ‖ * (‖ζ‖ * Real.exp 4) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg ζ)
      _ = ‖ζ‖ ^ 2 * Real.exp 4 := by ring
  have hnum2 : ‖Complex.exp (-ζ) - 1 + ζ‖ ≤ ‖ζ‖ ^ 2 * Real.exp 4 := by
    have h1 := norm_exp_sub_one_sub_le_sq_exp (-ζ)
    rw [sub_neg_eq_add, norm_neg] at h1
    have h2 : Real.exp ‖ζ‖ ≤ Real.exp 4 := Real.exp_le_exp.mpr hζ_norm_le
    calc
      ‖Complex.exp (-ζ) - 1 + ζ‖ ≤ ‖ζ‖ ^ 2 * Real.exp ‖ζ‖ := h1
      _ ≤ ‖ζ‖ ^ 2 * Real.exp 4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hnum : ‖ζ * (Complex.exp (-((a : ℂ) * wu)) - 1) + (Complex.exp (-ζ) - 1 + ζ)‖ ≤
      2 * Real.exp 4 * ‖ζ‖ ^ 2 := by
    calc
      _ ≤ ‖ζ * (Complex.exp (-((a : ℂ) * wu)) - 1)‖ + ‖Complex.exp (-ζ) - 1 + ζ‖ := norm_add_le _ _
      _ ≤ ‖ζ‖ ^ 2 * Real.exp 4 + ‖ζ‖ ^ 2 * Real.exp 4 := add_le_add hnum1 hnum2
      _ = 2 * Real.exp 4 * ‖ζ‖ ^ 2 := by ring
  have hden : ‖ζ‖ ^ 2 / Real.pi ≤ ‖ζ‖ * ‖1 - Complex.exp (-ζ)‖ := by
    have := mul_le_mul_of_nonneg_left hden_ge (norm_nonneg ζ)
    linarith [show ‖ζ‖ * (‖ζ‖ / Real.pi) = ‖ζ‖ ^ 2 / Real.pi by ring]
  have hζ2_pos : 0 < ‖ζ‖ ^ 2 / Real.pi := by
    have : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ_ne
    positivity
  have hdiv_le : ‖ζ * (Complex.exp (-((a : ℂ) * wu)) - 1) + (Complex.exp (-ζ) - 1 + ζ)‖ /
      (‖ζ‖ * ‖1 - Complex.exp (-ζ)‖) ≤ 2 * Real.exp 4 * Real.pi := by
    calc
      _ ≤ (2 * Real.exp 4 * ‖ζ‖ ^ 2) / (‖ζ‖ ^ 2 / Real.pi) :=
        div_le_div₀ (by positivity) hnum hζ2_pos hden
      _ = 2 * Real.exp 4 * Real.pi := by
        have : ‖ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hζ_ne)
        field_simp [this, Real.pi_ne_zero]
  have he4 : Real.exp 4 < 60 := by
    have h1 := Real.exp_one_lt_d9
    have hp1 : 0 < Real.exp 1 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have he2 : Real.exp 2 < 7.5 := by nlinarith
    have hp2 : 0 < Real.exp 2 := Real.exp_pos 2
    nlinarith
  have hpi : Real.pi < 3.2 := by linarith [Real.pi_lt_d2]
  have hp4 : 0 < Real.exp 4 := Real.exp_pos 4
  nlinarith

/-- Splitting a `tsum` over `ℕ` by residue classes mod `q`. -/
lemma tsum_nat_split_mod {q : ℕ} (hq : 0 < q) (f : ℕ → ℂ) (hf : Summable f) :
    (∑' k : ℕ, f k) = ∑ a ∈ Finset.range q, ∑' m : ℕ, f (a + m * q) := by
  let e : ℕ ≃ Fin q × ℕ :=
    { toFun := fun k => (⟨Nat.mod k q, Nat.mod_lt k hq⟩, k / q)
      invFun := fun p => p.1.1 + p.2 * q
      left_inv := fun k => by
        dsimp only
        have hd := Nat.div_add_mod k q
        change q * (k / q) + Nat.mod k q = k at hd
        rw [mul_comm] at hd; omega
      right_inv := fun ⟨⟨a, ha⟩, m⟩ => by
        ext
        · change (a + m * q) % q = a
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
        · change (a + m * q) / q = m
          rw [Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt ha, zero_add] }
  have hsum_e : Summable (fun p : Fin q × ℕ => f (e.symm p)) :=
    (e.symm.summable_iff).mpr hf
  have hsum_row : ∀ b : Fin q, Summable (fun c : ℕ => f (e.symm (b, c))) := by
    intro b
    exact hsum_e.comp_injective (fun c1 c2 h => by simpa using congrArg Prod.snd h)
  rw [← e.symm.tsum_eq f, hsum_e.tsum_prod' hsum_row, tsum_fintype]
  exact Fin.sum_univ_eq_sum_range (fun a => ∑' m : ℕ, f (a + m * q)) q

/-- Summability of `c k * exp(-k/N)` with polynomially bounded coefficients. -/
lemma summable_exp_decay_complex {N : ℝ} (hN : 0 < N) (c : ℕ → ℂ) {B : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ B * ((k : ℝ) + 1)) :
    Summable (fun k : ℕ => c k * Real.exp (-(k : ℝ) / N)) := by
  let r : ℝ := Real.exp (-1 / (2 * N))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    apply Real.exp_lt_one_iff.mpr
    have hpos : 0 < 1 / (2 * N) := div_pos one_pos (mul_pos two_pos hN)
    linarith [show -1 / (2 * N) = -(1 / (2 * N)) by ring]
  have hdom : ∀ k : ℕ, ‖c k * Real.exp (-(k : ℝ) / N)‖ ≤ (2 * N * max B 0 + max B 0) * r ^ k := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp_split : Real.exp (-(k : ℝ) / N) = Real.exp (-(k : ℝ) / (2 * N)) * r ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    have hke : (k : ℝ) * Real.exp (-(k : ℝ) / (2 * N)) ≤ 2 * N := by
      have h1 : (k : ℝ) / (2 * N) ≤ Real.exp ((k : ℝ) / (2 * N)) := by
        linarith [Real.add_one_le_exp ((k : ℝ) / (2 * N))]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(k : ℝ) / (2 * N))).le
      rw [← Real.exp_add, show (k : ℝ) / (2 * N) + -(k : ℝ) / (2 * N) = 0 by ring, Real.exp_zero] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * N)
      have hlhs : 2 * N * ((k : ℝ) / (2 * N) * Real.exp (-(k : ℝ) / (2 * N))) =
          (k : ℝ) * Real.exp (-(k : ℝ) / (2 * N)) := by field_simp [hN.ne']
      linarith
    have he_le1 : Real.exp (-(k : ℝ) / (2 * N)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hnn : 0 ≤ (k : ℝ) / (2 * N) := by positivity
      linarith [show -(k : ℝ) / (2 * N) = -((k : ℝ) / (2 * N)) by ring]
    rw [hexp_split]
    have hck : ‖c k‖ ≤ max B 0 * ((k : ℝ) + 1) :=
      (hc k).trans (mul_le_mul_of_nonneg_right (le_max_left B 0) (by positivity))
    have hprod : ‖c k‖ * Real.exp (-(k : ℝ) / (2 * N)) ≤ 2 * N * max B 0 + max B 0 := by
      calc
        ‖c k‖ * Real.exp (-(k : ℝ) / (2 * N))
          ≤ max B 0 * ((k : ℝ) + 1) * Real.exp (-(k : ℝ) / (2 * N)) :=
            mul_le_mul_of_nonneg_right hck (Real.exp_pos _).le
        _ = max B 0 * ((k : ℝ) * Real.exp (-(k : ℝ) / (2 * N))) +
            max B 0 * Real.exp (-(k : ℝ) / (2 * N)) := by ring
        _ ≤ max B 0 * (2 * N) + max B 0 * 1 := by gcongr
        _ = 2 * N * max B 0 + max B 0 := by ring
    calc
      ‖c k‖ * (Real.exp (-(k : ℝ) / (2 * N)) * r ^ k)
        = (‖c k‖ * Real.exp (-(k : ℝ) / (2 * N))) * r ^ k := by ring
      _ ≤ (2 * N * max B 0 + max B 0) * r ^ k := mul_le_mul_of_nonneg_right hprod (pow_nonneg hr0 k)
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left _) hdom

/-- Model comparison `‖M_q(b/q + u) - s_b(u)‖ ≤ 400 * q` for `|u| ≤ 1/(2q)`. -/
theorem norm_M_sub_s_le {N : ℝ} (hN : 3 ≤ N) {q b : ℕ} (hq : 1 ≤ q)
    (hqN : (q : ℝ) ≤ N / 2) {u : ℝ} (hu : |u| ≤ 1 / (2 * (q : ℝ))) :
    let wu : ℂ := ((N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ))
    let Mq := ((q : ℂ) / (q.totient : ℂ)) * ∑' k : ℕ,
      (if Nat.Coprime k q then (1 : ℂ) else 0) * Real.exp (-(k : ℝ) / N) *
        eC ((k : ℝ) * ((b : ℝ) / (q : ℝ) + u))
    let sb := (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        eC ((a : ℝ) * (b : ℝ) / (q : ℝ))) / ((q.totient : ℂ) * wu)
    ‖Mq - sb‖ ≤ 400 * (q : ℝ) := by
  intro wu Mq sb
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hN0 : 0 < N := by linarith
  have hphi_pos : 0 < q.totient := Nat.totient_pos.mpr hqpos
  have hphi_R : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast hphi_pos
  have hphi_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  let f : ℕ → ℂ := fun k =>
    (if Nat.Coprime k q then (1 : ℂ) else 0) * Real.exp (-(k : ℝ) / N) *
      eC ((k : ℝ) * ((b : ℝ) / (q : ℝ) + u))
  have hf_sum : Summable f := by
    have h1 := summable_exp_decay_complex hN0
      (fun k => (if Nat.Coprime k q then (1 : ℂ) else 0) * eC ((k : ℝ) * ((b : ℝ) / (q : ℝ) + u)))
      (B := 1) (fun k => by
        rw [norm_mul, norm_eC, mul_one]
        split_ifs <;> simp <;> positivity)
    refine h1.congr fun k => ?_
    dsimp only [f]; ring
  have hsplit := tsum_nat_split_mod hqpos f hf_sum
  have hnorm_r : ‖Complex.exp (-((q : ℂ) * wu))‖ < 1 := by
    rw [Complex.norm_exp]
    have hre : (-((q : ℂ) * wu)).re = -((q : ℝ) / N) := by
      simp only [wu, Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        Complex.sub_re, Complex.sub_im, Complex.inv_re, Complex.inv_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, mul_zero]
      simp [Complex.normSq_ofReal]
      field_simp [hN0.ne']
    rw [hre]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hinner : ∀ a ∈ Finset.range q,
      (∑' m : ℕ, f (a + m * q)) =
      if Nat.Coprime a q then
        eC ((a : ℝ) * (b : ℝ) / (q : ℝ)) *
          (Complex.exp (-((a : ℂ) * wu)) / (1 - Complex.exp (-((q : ℂ) * wu))))
      else 0 := by
    intro a _
    have hcop_iff : ∀ m : ℕ, Nat.Coprime (a + m * q) q ↔ Nat.Coprime a q := fun m =>
      Nat.coprime_add_mul_right_left a q m
    by_cases hca : Nat.Coprime a q
    · rw [if_pos hca]
      have hterm : ∀ m : ℕ, f (a + m * q) =
          (eC ((a : ℝ) * (b : ℝ) / (q : ℝ)) * Complex.exp (-((a : ℂ) * wu))) *
            (Complex.exp (-((q : ℂ) * wu))) ^ m := by
        intro m
        dsimp only [f]
        rw [if_pos ((hcop_iff m).mpr hca), one_mul]
        rw [← Complex.exp_nat_mul]
        have hphase_split : eC (((a + m * q : ℕ) : ℝ) * ((b : ℝ) / (q : ℝ) + u)) =
            eC ((a : ℝ) * (b : ℝ) / (q : ℝ)) * eC ((a : ℝ) * u) * eC ((m : ℝ) * (q : ℝ) * u) := by
          have h1 : ((a + m * q : ℕ) : ℝ) * ((b : ℝ) / (q : ℝ) + u) =
              ((a : ℝ) * (b : ℝ) / (q : ℝ) + (a : ℝ) * u + (m : ℝ) * (q : ℝ) * u) +
              (((m * b : ℕ) : ℤ) : ℝ) := by
            push_cast; field_simp [hqR.ne']; ring
          rw [h1, eC_add, eC_int, mul_one, eC_add, eC_add]
        rw [hphase_split]
        have hexp_r : (Real.exp (-((a + m * q : ℕ) : ℝ) / N) : ℂ) =
            Complex.exp (-((a : ℂ) * (N : ℂ)⁻¹)) * Complex.exp (-((m : ℂ) * ((q : ℂ) * (N : ℂ)⁻¹))) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hexp_r]
        have ha_w : Complex.exp (-((a : ℂ) * wu)) =
            Complex.exp (-((a : ℂ) * (N : ℂ)⁻¹)) * eC ((a : ℝ) * u) := by
          unfold eC; rw [← Complex.exp_add]; congr 1; dsimp only [wu]; push_cast; ring
        have hm_w : Complex.exp ((m : ℂ) * -((q : ℂ) * wu)) =
            Complex.exp (-((m : ℂ) * ((q : ℂ) * (N : ℂ)⁻¹))) * eC ((m : ℝ) * (q : ℝ) * u) := by
          unfold eC; rw [← Complex.exp_add]; congr 1; dsimp only [wu]; push_cast; ring
        rw [ha_w, hm_w]
        ring
      simp_rw [hterm]
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm_r, mul_assoc]
      congr 1
    · rw [if_neg hca]
      have hz : ∀ m : ℕ, f (a + m * q) = 0 := by
        intro m; dsimp only [f]; have hne : ¬ Nat.Coprime (a + m * q) q := mt (hcop_iff m).mp hca
        rw [if_neg hne, zero_mul, zero_mul]
      simp_rw [hz]; exact tsum_zero
  have hMq_eq : Mq = ((q : ℂ) / (q.totient : ℂ)) *
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        eC ((a : ℝ) * (b : ℝ) / (q : ℝ)) *
          (Complex.exp (-((a : ℂ) * wu)) / (1 - Complex.exp (-((q : ℂ) * wu)))) := by
    dsimp only [Mq]
    rw [show (∑' k : ℕ, (if Nat.Coprime k q then (1 : ℂ) else 0) * Real.exp (-(k : ℝ) / N) *
        eC ((k : ℝ) * ((b : ℝ) / (q : ℝ) + u))) = ∑' k : ℕ, f k from rfl]
    rw [hsplit, Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hsb_eq : sb = ((q : ℂ) / (q.totient : ℂ)) *
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        eC ((a : ℝ) * (b : ℝ) / (q : ℝ)) * (1 / ((q : ℂ) * wu)) := by
    dsimp only [sb]
    rw [← Finset.sum_mul, mul_comm ((q : ℂ) / (q.totient : ℂ)), mul_assoc]
    have h1 : (1 / ((q : ℂ) * wu)) * ((q : ℂ) / (q.totient : ℂ)) = 1 / ((q.totient : ℂ) * wu) := by
      field_simp [hq_ne, hphi_ne]
    rw [h1, mul_one_div]
  rw [hMq_eq, hsb_eq, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div,
    Complex.norm_natCast, Complex.norm_natCast]
  have hU_card : (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) = (q.totient : ℝ) := by
    have h1 : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      refine Finset.card_bij (fun a _ => a) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
        exact ⟨ha.1, ha.2.symm⟩
      · intro _ _ _ _ h; exact h
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
        exact ⟨a, ⟨ha.1, ha.2.symm⟩, rfl⟩
    exact_mod_cast h1
  have hsum_le :
      ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          (eC ((a : ℝ) * (b : ℝ) / (q : ℝ)) *
            (Complex.exp (-((a : ℂ) * wu)) / (1 - Complex.exp (-((q : ℂ) * wu)))) -
          eC ((a : ℝ) * (b : ℝ) / (q : ℝ)) * (1 / ((q : ℂ) * wu)))‖ ≤
      (q.totient : ℝ) * 400 := by
    calc
      _ ≤ ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ‖eC ((a : ℝ) * (b : ℝ) / (q : ℝ)) *
              (Complex.exp (-((a : ℂ) * wu)) / (1 - Complex.exp (-((q : ℂ) * wu))) -
                1 / ((q : ℂ) * wu))‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
          rw [← mul_sub]
      _ ≤ ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), (400 : ℝ) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [norm_mul, norm_eC, one_mul]
          exact norm_geom_model_diff_le hN hq hqN (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) hu
      _ = (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) * 400 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (q.totient : ℝ) * 400 := by rw [hU_card]
  calc
    (q : ℝ) / (q.totient : ℝ) * _ ≤ (q : ℝ) / (q.totient : ℝ) * ((q.totient : ℝ) * 400) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 400 * (q : ℝ) := by field_simp [hphi_R.ne']

/-- Dyadic shell integration lemma: integrates `g(u) * K_sq(u)` against `∫_{-ξ}^ξ g ≤ A * ξ`. -/
theorem dyadic_shell_integral_le {g K_sq : ℝ → ℝ} (hg : Continuous g) (hK : Continuous K_sq)
    (hg_nn : ∀ u, 0 ≤ g u) (hK_nn : ∀ u, 0 ≤ K_sq u)
    {R ξ0 A : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) (hξ0 : 0 < ξ0) (hA : 0 ≤ A)
    (hK_cap : ∀ u, K_sq u ≤ (1 / ξ0) ^ 2)
    (hK_decay : ∀ u, u ≠ 0 → |u| ≤ R → K_sq u ≤ 1 / (4 * u ^ 2))
    (hgrid : ∀ ξ, 0 < ξ → ξ ≤ 2 → (∫ u in (-ξ)..ξ, g u) ≤ A * ξ) :
    (∫ u in (-R)..R, g u * K_sq u) ≤ 2 * A / ξ0 := by
  have hind : ∀ (m : ℕ) (r : ℝ), 0 < r → r ≤ R → r ≤ (2 : ℝ) ^ m * ξ0 →
      (∫ u in (-r)..r, g u * K_sq u) ≤ (2 - 1 / (2 : ℝ) ^ m) * (A / ξ0) := by
    intro m
    induction m with
    | zero =>
      intro r hr0 hrR hr_le
      simp only [pow_zero, one_mul, div_one] at hr_le ⊢
      have h1 : (∫ u in (-r)..r, g u * K_sq u) ≤ ∫ u in (-r)..r, (1 / ξ0) ^ 2 * g u := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((hg.mul hK).intervalIntegrable _ _)
          ((continuous_const.mul hg).intervalIntegrable _ _) fun u _ => ?_
        have := mul_le_mul_of_nonneg_left (hK_cap u) (hg_nn u)
        linarith
      rw [intervalIntegral.integral_const_mul] at h1
      have h2 := hgrid r hr0 (by linarith)
      calc
        ∫ u in (-r)..r, g u * K_sq u ≤ (1 / ξ0) ^ 2 * (A * r) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
        _ ≤ (1 / ξ0) ^ 2 * (A * ξ0) := by gcongr
        _ = (2 - 1) * (A / ξ0) := by field_simp [hξ0.ne']; ring
    | succ m ih =>
      intro r hr0 hrR hr_le
      let r' : ℝ := (2 : ℝ) ^ m * ξ0
      by_cases hle : r ≤ r'
      · have h1 := ih r hr0 hrR hle
        have hpow : (1 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ 1 / (2 : ℝ) ^ m := by
          apply one_div_le_one_div_of_le (by positivity)
          rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
        have hnn : 0 ≤ A / ξ0 := by positivity
        nlinarith
      · push Not at hle
        have hr'0 : 0 < r' := by positivity
        have hr'R : r' ≤ R := by linarith
        have hr_le2 : r ≤ 2 * r' := by
          dsimp only [r']; rw [pow_succ] at hr_le; linarith
        have hint_gK : ∀ a b : ℝ, IntervalIntegrable (fun u => g u * K_sq u) volume a b :=
          fun a b => (hg.mul hK).intervalIntegrable a b
        have hsplit : (∫ u in (-r)..r, g u * K_sq u) =
            (∫ u in (-r)..(-r'), g u * K_sq u) + (∫ u in (-r')..r', g u * K_sq u) +
            (∫ u in r'..r, g u * K_sq u) := by
          symm
          rw [intervalIntegral.integral_add_adjacent_intervals (hint_gK (-r) (-r')) (hint_gK (-r') r'),
            intervalIntegral.integral_add_adjacent_intervals (hint_gK (-r) r') (hint_gK r' r)]
        rw [hsplit]
        have hmid := ih r' hr'0 hr'R le_rfl
        have hleft : (∫ u in (-r)..(-r'), g u * K_sq u) ≤ (1 / (4 * r' ^ 2)) * ∫ u in (-r)..(-r'), g u := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on (by linarith) (hint_gK _ _)
            ((continuous_const.mul hg).intervalIntegrable _ _) fun u hu => ?_
          have hu_ne : u ≠ 0 := by linarith [hu.2]
          have hu_abs : |u| ≤ R := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
          have hu2 : r' ^ 2 ≤ u ^ 2 := by nlinarith [hu.2]
          have hK_u : K_sq u ≤ 1 / (4 * r' ^ 2) :=
            (hK_decay u hu_ne hu_abs).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
          have := mul_le_mul_of_nonneg_left hK_u (hg_nn u)
          linarith
        have hright : (∫ u in r'..r, g u * K_sq u) ≤ (1 / (4 * r' ^ 2)) * ∫ u in r'..r, g u := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on (by linarith) (hint_gK _ _)
            ((continuous_const.mul hg).intervalIntegrable _ _) fun u hu => ?_
          have hu_ne : u ≠ 0 := by linarith [hu.1]
          have hu_abs : |u| ≤ R := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
          have hu2 : r' ^ 2 ≤ u ^ 2 := by nlinarith [hu.1]
          have hK_u : K_sq u ≤ 1 / (4 * r' ^ 2) :=
            (hK_decay u hu_ne hu_abs).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
          have := mul_le_mul_of_nonneg_left hK_u (hg_nn u)
          linarith
        have houter_g : (∫ u in (-r)..(-r'), g u) + (∫ u in r'..r, g u) ≤ ∫ u in (-r)..r, g u := by
          have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
          have hsp : (∫ u in (-r)..r, g u) =
              (∫ u in (-r)..(-r'), g u) + (∫ u in (-r')..r', g u) + (∫ u in r'..r, g u) := by
            symm
            rw [intervalIntegral.integral_add_adjacent_intervals (hg_int (-r) (-r')) (hg_int (-r') r'),
              intervalIntegral.integral_add_adjacent_intervals (hg_int (-r) r') (hg_int r' r)]
          have hmid_nn : 0 ≤ ∫ u in (-r')..r', g u :=
            intervalIntegral.integral_nonneg (by linarith) (fun u _ => hg_nn u)
          linarith
        have houter : (∫ u in (-r)..(-r'), g u * K_sq u) + (∫ u in r'..r, g u * K_sq u) ≤
            (1 / (2 : ℝ) ^ (m + 1)) * (A / ξ0) := by
          calc
            _ ≤ (1 / (4 * r' ^ 2)) * ((∫ u in (-r)..(-r'), g u) + (∫ u in r'..r, g u)) := by linarith
            _ ≤ (1 / (4 * r' ^ 2)) * (∫ u in (-r)..r, g u) :=
                mul_le_mul_of_nonneg_left houter_g (by positivity)
            _ ≤ (1 / (4 * r' ^ 2)) * (A * r) :=
                mul_le_mul_of_nonneg_left (hgrid r hr0 (by linarith)) (by positivity)
            _ ≤ (1 / (4 * r' ^ 2)) * (A * (2 * r')) := by gcongr
            _ = (1 / (2 : ℝ) ^ (m + 1)) * (A / ξ0) := by
                dsimp only [r']; rw [pow_succ]; field_simp [hξ0.ne', show (2 : ℝ) ^ m ≠ 0 by positivity]; ring
        have hcomb : (2 - 1 / (2 : ℝ) ^ m) * (A / ξ0) + (1 / (2 : ℝ) ^ (m + 1)) * (A / ξ0) =
            (2 - 1 / (2 : ℝ) ^ (m + 1)) * (A / ξ0) := by
          rw [pow_succ]; field_simp [hξ0.ne', show (2 : ℝ) ^ m ≠ 0 by positivity]; ring
        linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, R ≤ (2 : ℝ) ^ m * ξ0 := by
    refine ⟨Nat.ceil (R / ξ0), ?_⟩
    have h1 : R / ξ0 ≤ (Nat.ceil (R / ξ0) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (R / ξ0) : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (R / ξ0)) := by
      have : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Nat.cast_add, Nat.cast_one]
          have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          linarith
      exact this _
    have h3 : R / ξ0 ≤ (2 : ℝ) ^ (Nat.ceil (R / ξ0)) := h1.trans h2
    exact (div_le_iff₀ hξ0).mp h3
  have hres := hind m R hR0 le_rfl hm
  have hpos_m : 0 ≤ (1 / (2 : ℝ) ^ m) * (A / ξ0) := by positivity
  linarith [show (2 - 1 / (2 : ℝ) ^ m) * (A / ξ0) = 2 * A / ξ0 - (1 / (2 : ℝ) ^ m) * (A / ξ0) by ring]

/-- Periodicity decomposition `∫_0^1 f = ∑_{b < q} ∫_{-1/(2q)}^{1/(2q)} f(b/q + u)` for 1-periodic continuous `f`. -/
lemma integral_unit_eq_sum_grid {q : ℕ} (hq : 1 ≤ q) (f : ℝ → ℝ)
    (hf : Continuous f) (hper : ∀ x, f (x + 1) = f x) :
    (∫ x in (0 : ℝ)..1, f x) =
      ∑ b ∈ Finset.range q, ∫ u in (-1 / (2 * (q : ℝ)))..(1 / (2 * (q : ℝ))),
        f ((b : ℝ) / (q : ℝ) + u) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  let δ : ℝ := 1 / (2 * (q : ℝ))
  have hshift : (∫ x in (0 : ℝ)..1, f x) = ∫ x in (-δ)..(1 - δ), f x := by
    have h1 : Function.Periodic f 1 := hper
    have h2 := h1.intervalIntegral_add_eq (-δ) 0
    simp only [zero_add] at h2
    rw [← h2]
    congr 1; ring
  rw [hshift]
  have hstep : ∀ k : ℕ,
      (∫ x in (-δ)..((k : ℝ) / (q : ℝ) - δ), f x) =
      ∑ b ∈ Finset.range k, ∫ u in (-δ)..δ, f ((b : ℝ) / (q : ℝ) + u) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hsub : (∫ u in (-δ)..δ, f ((k : ℝ) / (q : ℝ) + u)) =
          ∫ x in ((k : ℝ) / (q : ℝ) - δ)..(((k + 1 : ℕ) : ℝ) / (q : ℝ) - δ), f x := by
        rw [intervalIntegral.integral_comp_add_left f ((k : ℝ) / (q : ℝ))]
        have hlo_e : (k : ℝ) / (q : ℝ) + -δ = (k : ℝ) / (q : ℝ) - δ := by ring
        have hhi_e : (k : ℝ) / (q : ℝ) + δ = ((k + 1 : ℕ) : ℝ) / (q : ℝ) - δ := by
          push_cast; dsimp only [δ]; field_simp [hqR.ne']; ring
        rw [hlo_e, hhi_e]
      rw [hsub, intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have hq_end : (q : ℝ) / (q : ℝ) - δ = 1 - δ := by rw [div_self hqR.ne']
  have hres := hstep q
  rw [hq_end] at hres
  simpa only [δ, neg_div] using hres

/-- Count of proper prime powers `p^k` (`k ≥ 2`) in `[1, M]` is at most `12 * √M`. -/
lemma card_proper_prime_powers_le (M : ℕ) :
    (((Finset.Icc 1 M).filter (fun m => ¬ Nat.Prime m ∧ IsPrimePow m)).card : ℝ) ≤
      16 * Real.sqrt (M : ℝ) := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let S := (Finset.Icc 1 M).filter (fun m => ¬ Nat.Prime m ∧ IsPrimePow m)
  let S2 := (Finset.Icc 1 (Nat.sqrt M)).image (fun p => p ^ 2)
  let K := Nat.clog 2 (M + 1)
  let S3 := (Finset.Icc 2 (Nat.floor ((M : ℝ) ^ (1 / 3 : ℝ)))).biUnion
      (fun p => (Finset.Icc 3 K).image (fun k => p ^ k))
  have hsub : S ⊆ S2 ∪ S3 := by
    intro m hm
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm1, hmM⟩, hnp, hpp⟩ := hm
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk0, rfl⟩ := hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; simp at hnp; exact hnp hp
    rw [Finset.mem_union]
    by_cases hk_eq2 : k = 2
    · left
      subst hk_eq2
      simp only [S2, Finset.mem_image, Finset.mem_Icc]
      exact ⟨p, ⟨hp.one_le, Nat.le_sqrt.mpr (by simpa [sq] using hmM)⟩, rfl⟩
    · right
      have hk3 : 3 ≤ k := by omega
      simp only [S3, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
      have hp3_le : p ^ 3 ≤ M := (Nat.pow_le_pow_right hp.pos hk3).trans hmM
      have hp_le_cube : p ≤ Nat.floor ((M : ℝ) ^ (1 / 3 : ℝ)) := by
        apply Nat.le_floor
        have h1 : ((p : ℝ) ^ (3 : ℕ)) ≤ (M : ℝ) := by exact_mod_cast hp3_le
        have h2 : (p : ℝ) ^ (3 : ℝ) ≤ (M : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h1
        have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_mul (by positivity)] at h3
        norm_num at h3
        exact h3
      have hk_le_K : k ≤ K := by
        have h2k : 2 ^ k ≤ M := (Nat.pow_le_pow_left hp.two_le k).trans hmM
        have hlt : 2 ^ k < 2 ^ (K + 1) := by
          have : M + 1 ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) (M + 1)
          have hpow : 2 ^ K < 2 ^ (K + 1) := by rw [pow_succ]; omega
          omega
        by_contra hgt
        have hge : K + 1 ≤ k := by omega
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hge
        omega
      exact ⟨p, ⟨hp.two_le, hp_le_cube⟩, k, ⟨hk3, hk_le_K⟩, rfl⟩
  have hS2_card : (S2.card : ℝ) ≤ Real.sqrt (M : ℝ) := by
    have h1 : S2.card ≤ (Finset.Icc 1 (Nat.sqrt M)).card := Finset.card_image_le
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    have h2 : (Nat.sqrt M : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hMpos.le, sq]
      exact_mod_cast Nat.sqrt_le M
    exact (Nat.cast_le.mpr h1).trans h2
  have hS3_card : (S3.card : ℝ) ≤ 15 * Real.sqrt (M : ℝ) := by
    have h1 : S3.card ≤ (Finset.Icc 2 (Nat.floor ((M : ℝ) ^ (1 / 3 : ℝ)))).card *
        (Finset.Icc 3 K).card := by
      calc
        S3.card ≤ ∑ p ∈ Finset.Icc 2 (Nat.floor ((M : ℝ) ^ (1 / 3 : ℝ))),
            ((Finset.Icc 3 K).image (fun k => p ^ k)).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ Finset.Icc 2 (Nat.floor ((M : ℝ) ^ (1 / 3 : ℝ))), (Finset.Icc 3 K).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have hc1 : ((Finset.Icc 2 (Nat.floor ((M : ℝ) ^ (1 / 3 : ℝ)))).card : ℝ) ≤ (M : ℝ) ^ (1 / 3 : ℝ) := by
      have : (Finset.Icc 2 (Nat.floor ((M : ℝ) ^ (1 / 3 : ℝ)))).card ≤ Nat.floor ((M : ℝ) ^ (1 / 3 : ℝ)) := by
        rw [Nat.card_Icc]; omega
      exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
    have hc2 : ((Finset.Icc 3 K).card : ℝ) ≤ 15 * (M : ℝ) ^ (1 / 6 : ℝ) := by
      have hK_le : (Finset.Icc 3 K).card ≤ K := by rw [Nat.card_Icc]; omega
      have hK_r : (K : ℝ) ≤ 15 * (M : ℝ) ^ (1 / 6 : ℝ) := by
        by_cases hK0 : K = 0
        · rw [hK0]; simp; positivity
        · have h2K : 2 ^ (K - 1) < M + 1 := by
            by_contra hle
            push Not at hle
            have : K ≤ K - 1 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
            omega
          have h2Kr : (2 : ℝ) ^ (K - 1) ≤ 2 * (M : ℝ) := by
            have : 2 ^ (K - 1) ≤ 2 * M := by omega
            exact_mod_cast this
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have : Real.exp (1 / 2) ≤ 2 := by
              have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
                rw [← Real.exp_add]; norm_num
              have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
              nlinarith [Real.exp_pos (1 / 2)]
            have := Real.log_le_log (Real.exp_pos (1 / 2)) this
            rwa [Real.log_exp] at this
          have hK_log : ((K - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * (M : ℝ)) := by
            have h1 := Real.log_le_log (by positivity) h2Kr
            rwa [Real.log_pow] at h1
          have hlog_2M : Real.log (2 * (M : ℝ)) ≤ 1 + 6 * (M : ℝ) ^ (1 / 6 : ℝ) := by
            rw [Real.log_mul (by norm_num) hMpos.ne']
            have hl2 : Real.log 2 ≤ 1 := by
              have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              have := Real.log_le_log (by norm_num) this
              rwa [Real.log_exp] at this
            have hlM : Real.log (M : ℝ) ≤ 6 * (M : ℝ) ^ (1 / 6 : ℝ) := by
              have h1 : Real.log ((M : ℝ) ^ (1 / 6 : ℝ)) ≤ (M : ℝ) ^ (1 / 6 : ℝ) := by
                linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hMpos (1 / 6 : ℝ))]
              rw [Real.log_rpow hMpos] at h1; linarith
            linarith
          have hM16_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 6 : ℝ) :=
            Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) (by norm_num)
          have hK_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hK_cast] at hK_log
          nlinarith
      exact (Nat.cast_le.mpr hK_le).trans hK_r
    calc
      (S3.card : ℝ) ≤ ((Finset.Icc 2 (Nat.floor ((M : ℝ) ^ (1 / 3 : ℝ)))).card : ℝ) *
          ((Finset.Icc 3 K).card : ℝ) := by exact_mod_cast h1
      _ ≤ (M : ℝ) ^ (1 / 3 : ℝ) * (15 * (M : ℝ) ^ (1 / 6 : ℝ)) :=
          mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)
      _ = 15 * ((M : ℝ) ^ (1 / 3 : ℝ) * (M : ℝ) ^ (1 / 6 : ℝ)) := by ring
      _ = 15 * (M : ℝ) ^ ((1 / 3 : ℝ) + (1 / 6 : ℝ)) := by rw [← Real.rpow_add hMpos]
      _ = 15 * Real.sqrt (M : ℝ) := by rw [show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hcard_le : S.card ≤ S2.card + S3.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le S2 S3)
  have hcard_r : (S.card : ℝ) ≤ (S2.card : ℝ) + (S3.card : ℝ) := by exact_mod_cast hcard_le
  linarith



/-- Generalized kernel decay bound for ANY residue subset `U ⊆ Finset.range q`:
`‖∑ t ∈ (Ioc x1 x2).filter (fun t => t % q ∈ U), eC(sgn * t * (b/q + v))‖ ≤ 1 / (2 * |v|)`
for `1 ≤ q`, `sgn = ±1`, `0 < |v| ≤ 1/(2q)`. -/
theorem norm_kernel_mod_set_le {q x1 x2 b : ℕ} (hq : 1 ≤ q) (U : Finset ℕ) (hU : U ⊆ Finset.range q)
    {sgn v : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (hv0 : v ≠ 0) (hv : |v| ≤ 1 / (2 * (q : ℝ))) :
    let JS := (Finset.Ioc x1 x2).filter (fun t => t % q ∈ U)
    ‖∑ t ∈ JS, eC (sgn * (t : ℝ) * ((b : ℝ) / (q : ℝ) + v))‖ ≤ 1 / (2 * |v|) := by
  intro JS
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hgroup :
      (∑ t ∈ JS, eC (sgn * (t : ℝ) * ((b : ℝ) / (q : ℝ) + v))) =
      ∑ r ∈ U, ∑ t ∈ JS.filter (fun t => t % q = r),
        eC (sgn * (t : ℝ) * ((b : ℝ) / (q : ℝ) + v)) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (g := fun t => t % q) ?_ _
    intro t ht
    exact (Finset.mem_filter.mp ht).2
  rw [hgroup]
  have hterm : ∀ r ∈ U,
      ‖∑ t ∈ JS.filter (fun t => t % q = r),
        eC (sgn * (t : ℝ) * ((b : ℝ) / (q : ℝ) + v))‖ ≤ 1 / (2 * (q : ℝ) * |v|) := by
    intro r hr
    let Sr := JS.filter (fun t => t % q = r)
    by_cases hne : Sr.Nonempty
    · have hr_lt : r < q := Finset.mem_range.mp (hU hr)
      let m1 := (Sr.min' hne) / q
      let m2 := (Sr.max' hne) / q
      have hSr_eq : Sr = (Finset.Ico m1 (m2 + 1)).image (fun m => r + m * q) := by
        ext t
        simp only [Finset.mem_image, Finset.mem_Ico]
        constructor
        · intro ht
          have hmod : t % q = r := (Finset.mem_filter.mp ht).2
          have h1 : Sr.min' hne ≤ t := Finset.min'_le Sr t ht
          have h2 : t ≤ Sr.max' hne := Finset.le_max' Sr t ht
          refine ⟨t / q, ⟨Nat.div_le_div_right h1, Nat.lt_succ_of_le (Nat.div_le_div_right h2)⟩, ?_⟩
          have hdiv := Nat.div_add_mod t q
          rw [hmod, mul_comm] at hdiv
          omega
        · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
          have hmin_mem : Sr.min' hne ∈ Sr := Finset.min'_mem Sr hne
          have hmax_mem : Sr.max' hne ∈ Sr := Finset.max'_mem Sr hne
          have hmin_mod : (Sr.min' hne) % q = r := (Finset.mem_filter.mp hmin_mem).2
          have hmax_mod : (Sr.max' hne) % q = r := (Finset.mem_filter.mp hmax_mem).2
          have hmin_eq : Sr.min' hne = r + m1 * q := by
            have hd := Nat.div_add_mod (Sr.min' hne) q
            change q * m1 + (Sr.min' hne) % q = Sr.min' hne at hd
            rw [hmin_mod, mul_comm] at hd; omega
          have hmax_eq : Sr.max' hne = r + m2 * q := by
            have hd := Nat.div_add_mod (Sr.max' hne) q
            change q * m2 + (Sr.max' hne) % q = Sr.max' hne at hd
            rw [hmax_mod, mul_comm] at hd; omega
          have hmin_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmin_mem).1).1
          have hmax_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmax_mem).1).1
          have hm_le : m ≤ m2 := by omega
          have hge_min : Sr.min' hne ≤ r + m * q := by
            rw [hmin_eq]; exact Nat.add_le_add_left (Nat.mul_le_mul_right q hm1) r
          have hle_max : r + m * q ≤ Sr.max' hne := by
            rw [hmax_eq]; exact Nat.add_le_add_left (Nat.mul_le_mul_right q hm_le) r
          have hmod_eq : (r + m * q) % q = r := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          simp only [Sr, JS, Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨⟨by omega, by omega⟩, by rwa [hmod_eq]⟩, hmod_eq⟩
      have hinj : Set.InjOn (fun m : ℕ => r + m * q) (Finset.Ico m1 (m2 + 1) : Set ℕ) := by
        intro a _ c _ heq
        dsimp only at heq
        exact Nat.eq_of_mul_eq_mul_right hqpos (Nat.add_left_cancel heq)
      change ‖∑ t ∈ Sr, eC (sgn * (t : ℝ) * ((b : ℝ) / (q : ℝ) + v))‖ ≤ 1 / (2 * (q : ℝ) * |v|)
      rw [hSr_eq, Finset.sum_image hinj]
      have hfactor :
          (∑ m ∈ Finset.Ico m1 (m2 + 1), eC (sgn * ((r + m * q : ℕ) : ℝ) * ((b : ℝ) / (q : ℝ) + v))) =
          eC (sgn * (r : ℝ) * ((b : ℝ) / (q : ℝ) + v)) *
            ∑ m ∈ Finset.Ico m1 (m2 + 1), eC ((m : ℝ) * (sgn * (q : ℝ) * v)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← eC_add]
        have hqne : (q : ℝ) ≠ 0 := hqR.ne'
        rcases hsgn with rfl | rfl
        · have hphase : 1 * ((r + m * q : ℕ) : ℝ) * ((b : ℝ) / (q : ℝ) + v) =
              (1 * (r : ℝ) * ((b : ℝ) / (q : ℝ) + v) + (m : ℝ) * (1 * (q : ℝ) * v)) +
              (((m * b : ℕ) : ℤ) : ℝ) := by
            push_cast; field_simp [hqne]; ring
          rw [hphase, eC_add, eC_int, mul_one]
        · have hphase : (-1 : ℝ) * ((r + m * q : ℕ) : ℝ) * ((b : ℝ) / (q : ℝ) + v) =
              ((-1 : ℝ) * (r : ℝ) * ((b : ℝ) / (q : ℝ) + v) + (m : ℝ) * ((-1 : ℝ) * (q : ℝ) * v)) +
              ((-((m * b : ℕ) : ℤ) : ℤ) : ℝ) := by
            push_cast; field_simp [hqne]; ring
          rw [hphase, eC_add, eC_int, mul_one]
      rw [hfactor, norm_mul, norm_eC, one_mul]
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hy_abs : |sgn * (q : ℝ) * v| = (q : ℝ) * |v| := by
        rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hqR]
      have hy0 : sgn * (q : ℝ) * v ≠ 0 := by
        intro h
        have : |sgn * (q : ℝ) * v| = 0 := by rw [h, abs_zero]
        rw [hy_abs] at this
        have : 0 < (q : ℝ) * |v| := mul_pos hqR (abs_pos.mpr hv0)
        linarith
      have hy_le : |sgn * (q : ℝ) * v| ≤ 1 / 2 := by
        rw [hy_abs]
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ))).mp hv
        linarith
      have hgeo := norm_sum_Ico_eC_le (a := m1) (c := m2 + 1) hy0 hy_le
      rw [hy_abs] at hgeo
      linarith [show 1 / (2 * ((q : ℝ) * |v|)) = 1 / (2 * (q : ℝ) * |v|) by ring]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      change ‖∑ t ∈ Sr, eC (sgn * (t : ℝ) * ((b : ℝ) / (q : ℝ) + v))‖ ≤ 1 / (2 * (q : ℝ) * |v|)
      rw [hne, Finset.sum_empty, norm_zero]
      positivity
  have hU_card : (U.card : ℝ) ≤ (q : ℝ) := by
    have hc : U.card ≤ (Finset.range q).card := Finset.card_le_card hU
    rw [Finset.card_range] at hc
    exact_mod_cast hc
  calc
    ‖∑ r ∈ U, ∑ t ∈ JS.filter (fun t => t % q = r),
        eC (sgn * (t : ℝ) * ((b : ℝ) / (q : ℝ) + v))‖
      ≤ ∑ r ∈ U, ‖∑ t ∈ JS.filter (fun t => t % q = r),
          eC (sgn * (t : ℝ) * ((b : ℝ) / (q : ℝ) + v))‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ U, (1 / (2 * (q : ℝ) * |v|)) := Finset.sum_le_sum hterm
    _ = (U.card : ℝ) * (1 / (2 * (q : ℝ) * |v|)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) * (1 / (2 * (q : ℝ) * |v|)) := by gcongr
    _ = 1 / (2 * |v|) := by field_simp [hqR.ne']

/-- AP-stepped kernel decay bound: for `A ≥ 1`, `V_B ≥ 1`, `b : ℕ`, `0 < |u| ≤ 1 / (2 * A * V_B)`:
`‖∑ j ∈ (Ioc j1 j2).filter (fun j => Nat.Coprime (B * j + p0) V_B), eC (sgn * A * j * (b / (A * V_B) + u))‖ ≤ 1 / (2 * A * |u|)`. -/
theorem norm_kernel_ap_coprime_le {A B p0 Vb j1 j2 b : ℕ} (hA : 1 ≤ A) (hVb : 1 ≤ Vb)
    {sgn u : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (hu0 : u ≠ 0) (hu : |u| ≤ 1 / (2 * ((A * Vb : ℕ) : ℝ))) :
    let J' := (Finset.Ioc j1 j2).filter (fun j => Nat.Coprime (B * j + p0) Vb)
    ‖∑ j ∈ J', eC (sgn * ((A * j : ℕ) : ℝ) * ((b : ℝ) / ((A * Vb : ℕ) : ℝ) + u))‖ ≤
      1 / (2 * (A : ℝ) * |u|) := by
  intro J'
  have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hVbR : (0 : ℝ) < (Vb : ℝ) := by exact_mod_cast hVb
  let U := (Finset.range Vb).filter (fun r => Nat.Coprime (B * r + p0) Vb)
  have hJ'_eq : J' = (Finset.Ioc j1 j2).filter (fun j => j % Vb ∈ U) := by
    ext j
    simp only [J', U, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hjI, hcop⟩
      refine ⟨hjI, Nat.mod_lt j (by omega), ?_⟩
      have hmod : (B * (j % Vb) + p0) % Vb = (B * j + p0) % Vb := by
        simp [Nat.add_mod, Nat.mul_mod]
      rw [← coprime_mod_iff]
      change Nat.Coprime ((B * (j % Vb) + p0) % Vb) Vb
      rw [hmod]
      exact (coprime_mod_iff _ _).mpr hcop
    · rintro ⟨hjI, _, hcop⟩
      refine ⟨hjI, ?_⟩
      have hmod : (B * (j % Vb) + p0) % Vb = (B * j + p0) % Vb := by
        simp [Nat.add_mod, Nat.mul_mod]
      rw [← coprime_mod_iff]
      change Nat.Coprime ((B * j + p0) % Vb) Vb
      rw [← hmod]
      exact (coprime_mod_iff _ _).mpr hcop
  have hphase : ∀ j : ℕ,
      sgn * ((A * j : ℕ) : ℝ) * ((b : ℝ) / ((A * Vb : ℕ) : ℝ) + u) =
      sgn * (j : ℝ) * ((b : ℝ) / (Vb : ℝ) + (A : ℝ) * u) := by
    intro j
    rw [Nat.cast_mul, Nat.cast_mul]
    field_simp [hAR.ne', hVbR.ne']
  rw [hJ'_eq]
  simp_rw [hphase]
  have hv0 : (A : ℝ) * u ≠ 0 := mul_ne_zero hAR.ne' hu0
  have hv_abs : |(A : ℝ) * u| = (A : ℝ) * |u| := by rw [abs_mul, abs_of_pos hAR]
  have hv_le : |(A : ℝ) * u| ≤ 1 / (2 * (Vb : ℝ)) := by
    rw [hv_abs]
    have h1 : |u| ≤ 1 / (2 * ((A : ℝ) * (Vb : ℝ))) := by simpa [Nat.cast_mul] using hu
    rw [le_div_iff₀ (by positivity)] at h1 ⊢
    linarith
  have hres := norm_kernel_mod_set_le (x1 := j1) (x2 := j2) (b := b) hVb U (Finset.filter_subset _ _) hsgn hv0 hv_le
  rw [hv_abs] at hres
  linarith [show 1 / (2 * ((A : ℝ) * |u|)) = 1 / (2 * (A : ℝ) * |u|) by ring]

/-- Fourier coefficient of `D(x) * K_A(x)` equals the `A`-stepped convolution
`∑_{j ∈ J'} a(if sgn then m + A*j else m - A*j) * exp(-(...)/M)`.
(`sgn = false`: minus `m - A*j`, `sgn = true`: plus `m + A*j`). -/
lemma fourier_coeff_mul_kernel_stepA {M : ℝ} (hM : 0 < M) (a : ℕ → ℝ) {B0 : ℝ}
    (ha : ∀ k, |a k| ≤ B0 * ((k : ℝ) + 1)) (A : ℕ) (J' : Finset ℕ) (sgn : Bool) (m : ℕ)
    (hm : ∀ j ∈ J', A * j ≤ m) :
    let D : ℝ → ℂ := fun x => ∑' k : ℕ, (a k : ℂ) * Real.exp (-(k : ℝ) / M) * eC ((k : ℝ) * x)
    let K : ℝ → ℂ := fun x => ∑ j ∈ J', eC ((if sgn then -((A * j : ℕ) : ℝ) else ((A * j : ℕ) : ℝ)) * x)
    (∫ x in (0 : ℝ)..1, (D x * K x) * eC (-(m : ℝ) * x)) =
      ∑ j ∈ J', ((a (if sgn then m + A * j else m - A * j) : ℝ) : ℂ) *
        Real.exp (-(((if sgn then m + A * j else m - A * j : ℕ) : ℝ)) / M) := by
  intro D K
  have hsum_bd : ∀ k : ℕ, ∀ x : ℝ,
      ‖(a k : ℂ) * Real.exp (-(k : ℝ) / M) * eC ((k : ℝ) * x)‖ ≤
        |a k| * Real.exp (-(k : ℝ) / M) := by
    intro k x
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eC, mul_one]
  have hsum_norm : Summable (fun k : ℕ => |a k| * Real.exp (-(k : ℝ) / M)) := by
    have h1 := summable_exp_decay_complex hM (fun k => ((|a k| : ℝ) : ℂ)) (B := B0) (fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_abs]; exact ha k)
    exact (h1.norm).congr fun k => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hexp_int : (fun x : ℝ => (D x * K x) * eC (-(m : ℝ) * x)) =
      fun x => ∑ j ∈ J', D x * (eC ((if sgn then -((A * j : ℕ) : ℝ) else ((A * j : ℕ) : ℝ)) * x) * eC (-(m : ℝ) * x)) := by
    ext x; dsimp only [K]; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hD_cont : Continuous D := by
    refine continuous_tsum
      (fun k => continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id)))
      hsum_norm (fun k x => hsum_bd k x)
  rw [hexp_int, intervalIntegral_finset_sum_aux]
  · refine Finset.sum_congr rfl fun j hj => ?_
    let ph : ℝ → ℂ := fun x => eC ((if sgn then -((A * j : ℕ) : ℝ) else ((A * j : ℕ) : ℝ)) * x) * eC (-(m : ℝ) * x)
    have hmul_eq : (fun x : ℝ => D x * ph x) =
        fun x => ∑' k : ℕ, ((a k : ℂ) * Real.exp (-(k : ℝ) / M)) *
          eC (((k : ℤ) + (if sgn then -((A * j : ℕ) : ℤ) else ((A * j : ℕ) : ℤ)) - (m : ℤ) : ℤ) * x) := by
      ext x
      dsimp only [D, ph]
      rw [← tsum_mul_right]
      refine tsum_congr fun k => ?_
      rw [mul_assoc, ← eC_add, ← eC_add]
      congr 2
      cases sgn <;> simp <;> push_cast <;> ring
    rw [hmul_eq]
    have hterm_int : ∀ k : ℕ,
        IntegrableOn (fun x : ℝ => ((a k : ℂ) * Real.exp (-(k : ℝ) / M)) *
          eC (((k : ℤ) + (if sgn then -((A * j : ℕ) : ℤ) else ((A * j : ℕ) : ℤ)) - (m : ℤ) : ℤ) * x))
          (Set.Ioc 0 1) volume :=
      fun k => (Continuous.continuousOn
        (continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id)))).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hsum_int : Summable (fun k : ℕ => ∫ x in Set.Ioc (0 : ℝ) 1,
        ‖((a k : ℂ) * Real.exp (-(k : ℝ) / M)) *
          eC (((k : ℤ) + (if sgn then -((A * j : ℕ) : ℤ) else ((A * j : ℕ) : ℤ)) - (m : ℤ) : ℤ) * x)‖) := by
      refine Summable.of_nonneg_of_le (fun k => setIntegral_nonneg measurableSet_Ioc (fun _ _ => norm_nonneg _))
        (fun k => ?_) hsum_norm
      have hpt : ∀ x : ℝ, ‖((a k : ℂ) * Real.exp (-(k : ℝ) / M)) *
          eC (((k : ℤ) + (if sgn then -((A * j : ℕ) : ℤ) else ((A * j : ℕ) : ℤ)) - (m : ℤ) : ℤ) * x)‖ =
          |a k| * Real.exp (-(k : ℝ) / M) := by
        intro x
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eC, mul_one]
      simp_rw [hpt]
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
      norm_num
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [integral_tsum (fun k => (hterm_int k).aestronglyMeasurable) (by
      have h1 : ∀ k, ∫⁻ x in Set.Ioc (0 : ℝ) 1,
          ‖((a k : ℂ) * Real.exp (-(k : ℝ) / M)) *
            eC (((k : ℤ) + (if sgn then -((A * j : ℕ) : ℤ) else ((A * j : ℕ) : ℤ)) - (m : ℤ) : ℤ) * x)‖ₑ =
          ENNReal.ofReal (∫ x in Set.Ioc (0 : ℝ) 1,
            ‖((a k : ℂ) * Real.exp (-(k : ℝ) / M)) *
              eC (((k : ℤ) + (if sgn then -((A * j : ℕ) : ℤ) else ((A * j : ℕ) : ℤ)) - (m : ℤ) : ℤ) * x)‖) := by
        intro k
        rw [ofReal_integral_norm_eq_lintegral_eNorm (hterm_int k)]
      simp_rw [h1]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => setIntegral_nonneg measurableSet_Ioc (fun _ _ => norm_nonneg _)) hsum_int]
      exact ENNReal.ofReal_ne_top)]
    have hterm_eval : ∀ k : ℕ,
        (∫ x in Set.Ioc (0 : ℝ) 1, ((a k : ℂ) * Real.exp (-(k : ℝ) / M)) *
          eC (((k : ℤ) + (if sgn then -((A * j : ℕ) : ℤ) else ((A * j : ℕ) : ℤ)) - (m : ℤ) : ℤ) * x)) =
        if k = (if sgn then m + A * j else m - A * j) then
          ((a k : ℝ) : ℂ) * Real.exp (-(k : ℝ) / M)
        else 0 := by
      intro k
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_const_mul, integral_eC_int]
      have hjm : A * j ≤ m := hm j hj
      have hiff : ((k : ℤ) + (if sgn then -((A * j : ℕ) : ℤ) else ((A * j : ℕ) : ℤ)) - (m : ℤ) = 0) ↔
          k = (if sgn then m + A * j else m - A * j) := by
        cases sgn <;> simp <;> omega
      by_cases hk : k = (if sgn then m + A * j else m - A * j)
      · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk, mul_one]
      · rw [ite_eq_right (mt hiff.mp hk), ite_eq_right hk, mul_zero]
    simp_rw [hterm_eval]
    rw [tsum_ite_eq]
  · intro j _
    exact (hD_cont.mul ((continuous_eC.comp (continuous_const.mul continuous_id)).mul
      (continuous_eC.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1

end

end KcDeviationSpcV2
