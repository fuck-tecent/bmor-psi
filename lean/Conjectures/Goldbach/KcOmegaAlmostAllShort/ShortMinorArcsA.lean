import Mathlib
import Conjectures.Goldbach.KcOmegaAlmostAllShort.Defs

namespace KcAAS
namespace SMA

noncomputable section

open Finset Filter MeasureTheory Goldbach GoldbachSmoothing
open scoped BigOperators Interval Classical


def eC (x : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))


lemma eC_eq_exp_mul_I (x : ℝ) :
    eC x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
  unfold eC; congr 1; push_cast; ring


lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  rw [eC_eq_exp_mul_I, Complex.norm_exp_ofReal_mul_I]


lemma eC_zero : eC 0 = 1 := by simp [eC]


lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring


lemma eC_neg (x : ℝ) : eC (-x) = starRingEnd ℂ (eC x) := by
  rw [eC_eq_exp_mul_I, eC_eq_exp_mul_I, ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring


lemma eC_int (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]


lemma eC_periodic (n : ℤ) : Function.Periodic (fun ϑ : ℝ => eC ((n : ℝ) * ϑ)) 1 := fun x => by
  dsimp only; rw [mul_add, mul_one, eC_add, eC_int, mul_one]


lemma eC_continuous : Continuous eC := by unfold eC; fun_prop


lemma two_mul_abs_le_abs_sin_pi_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    2 * |u| ≤ |Real.sin (Real.pi * u)| := by
  have hpi := Real.pi_pos.le
  have habs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    rcases le_or_gt 0 u with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi h0) (by nlinarith [abs_of_nonneg h0])
    · have hnn : 0 ≤ Real.sin (Real.pi * (-u)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi (by linarith)) (by nlinarith [abs_of_neg h0])
      rw [mul_neg, Real.sin_neg] at hnn
      rw [abs_of_neg h0, mul_neg, Real.sin_neg, abs_of_nonpos (by linarith)]
  rw [habs, show Real.pi * |u| = Real.pi / 2 * (2 * |u|) by ring]
  exact Real.le_sin_mul (by positivity) (by linarith)


lemma norm_eC_sub_one_ge {u : ℝ} (hu : |u| ≤ 1 / 2) : 4 * |u| ≤ ‖eC u - 1‖ := by
  have h1 : eC u - 1 = eC (u / 2) * (eC (u / 2) - eC (-(u / 2))) := by
    rw [mul_sub, ← eC_add, ← eC_add, show u / 2 + u / 2 = u by ring, show u / 2 + -(u / 2) = 0 by ring, eC_zero]
  have h2 : eC (u / 2) - eC (-(u / 2)) = 2 * Complex.I * ((Real.sin (Real.pi * u) : ℝ) : ℂ) := by
    rw [eC_eq_exp_mul_I, eC_eq_exp_mul_I, show (2 * Real.pi * (u / 2) : ℝ) = Real.pi * u by ring,
      show (2 * Real.pi * -(u / 2) : ℝ) = -(Real.pi * u) by ring, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]; ring
  rw [h1, h2, norm_mul, norm_eC, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  linarith [two_mul_abs_le_abs_sin_pi_mul hu]


lemma norm_geom_eC_le {u : ℝ} (hu0 : u ≠ 0) (hu : |u| ≤ 1 / 2) (N : ℕ) :
    ‖∑ k ∈ range N, eC ((k : ℝ) * u)‖ ≤ 1 / (2 * |u|) := by
  have hpow : ∀ k : ℕ, eC ((k : ℝ) * u) = (eC u) ^ k := fun k => by
    induction k with
    | zero => simp [eC_zero]
    | succ k ih => rw [pow_succ, ← ih, ← eC_add]; congr 1; push_cast; ring
  simp_rw [hpow]
  have hne : eC u ≠ 1 := fun h => by
    have := norm_eC_sub_one_ge hu; rw [h, sub_self, norm_zero] at this; linarith [abs_pos.mpr hu0]
  rw [geom_sum_eq hne, norm_div]
  have hnum : ‖(eC u) ^ N - 1‖ ≤ 2 := by
    calc ‖(eC u) ^ N - 1‖ ≤ ‖(eC u) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_eC, one_pow, norm_one]; norm_num
  calc ‖(eC u) ^ N - 1‖ / ‖eC u - 1‖ ≤ 2 / (4 * |u|) :=
        div_le_div₀ (by norm_num) hnum (by have := abs_pos.mpr hu0; positivity) (norm_eC_sub_one_ge hu)
    _ = 1 / (2 * |u|) := by ring


lemma integral_Ico_eC_int (k : ℤ) :
    ∫ ϑ in Set.Ico (0 : ℝ) 1, eC ((k : ℝ) * ϑ) = if k = 0 then 1 else 0 := by
  rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  by_cases hk : k = 0
  · subst hk; simp [eC_zero]
  · simp only [hk, ite_false]
    set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (eC ((k : ℝ) * x)) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h3 := (HasDerivAt.cexp h1).div_const c
      rwa [mul_div_cancel_right₀ _ hc, (show Complex.exp (c * (x : ℂ)) = eC ((k : ℝ) * x) by
        unfold eC; congr 1; dsimp [c]; push_cast; ring)] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((eC_continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    have h1 : Complex.exp c = 1 := by
      rw [show c = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by dsimp [c]; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    simp [h1]


lemma expSum_eq_sum_of_subset {c : ℤ → ℂ} {S : Finset ℤ}
    (hS : Function.support c ⊆ (S : Set ℤ)) (ϑ : ℝ) :
    expSum c ϑ = ∑ n ∈ S, c n * eC ((n : ℝ) * ϑ) := by
  unfold expSum
  rw [tsum_eq_sum]
  · refine sum_congr rfl fun n _ => ?_; unfold eC; congr 2; push_cast; ring
  · intro n hn; have h0 : c n = 0 := by_contra fun h => hn (hS h); simp [h0]


lemma cont_finset_sum {ι α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    rw [show (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x from
      funext fun x => sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))


lemma expSum_continuous {c : ℤ → ℂ} (hc : (Function.support c).Finite) :
    Continuous (expSum c) := by
  rw [show expSum c = fun ϑ => ∑ n ∈ hc.toFinset, c n * eC ((n : ℝ) * ϑ) from
    funext fun ϑ => expSum_eq_sum_of_subset (fun _ hx => hc.mem_toFinset.mpr hx) ϑ]
  exact cont_finset_sum _ _ fun _ _ => continuous_const.mul (eC_continuous.comp (continuous_const.mul continuous_id))


lemma expSum_periodic {c : ℤ → ℂ} (hc : (Function.support c).Finite) :
    Function.Periodic (expSum c) 1 := fun ϑ => by
  have hS : Function.support c ⊆ (hc.toFinset : Set ℤ) := fun _ hx => hc.mem_toFinset.mpr hx
  rw [expSum_eq_sum_of_subset hS, expSum_eq_sum_of_subset hS]
  exact sum_congr rfl fun n _ => by simpa using congrArg (c n * ·) (eC_periodic n ϑ)


lemma ofReal_integral_eq {μ : Measure ℝ} (F : ℝ → ℝ) :
    ((∫ x, F x ∂μ : ℝ) : ℂ) = ∫ x, (F x : ℂ) ∂μ := by
  simpa using (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := F)).symm


lemma expSum_parseval {c : ℤ → ℂ} (hc : (Function.support c).Finite) :
    ∫ ϑ in Set.Ico (0 : ℝ) 1, ‖expSum c ϑ‖ ^ 2 = ∑' n : ℤ, ‖c n‖ ^ 2 := by
  set S := hc.toFinset
  have hS : Function.support c ⊆ (S : Set ℤ) := fun _ hx => hc.mem_toFinset.mpr hx
  rw [tsum_eq_sum (s := S) (fun n hn => by have : c n = 0 := by_contra fun h => hn (hS h); simp [this])]
  refine Complex.ofReal_injective ?_
  rw [ofReal_integral_eq, Complex.ofReal_sum]
  have hpt : ∀ ϑ : ℝ, ((‖expSum c ϑ‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ l ∈ S, c m * starRingEnd ℂ (c l) * eC (((m - l : ℤ) : ℝ) * ϑ) := fun ϑ => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, expSum_eq_sum_of_subset hS, map_sum, sum_mul]
    refine sum_congr rfl fun m _ => ?_; rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [map_mul, ← eC_neg]
    calc c m * eC ((m : ℝ) * ϑ) * (starRingEnd ℂ (c l) * eC (-((l : ℝ) * ϑ)))
        = c m * starRingEnd ℂ (c l) * (eC ((m : ℝ) * ϑ) * eC (-((l : ℝ) * ϑ))) := by ring
      _ = c m * starRingEnd ℂ (c l) * eC (((m - l : ℤ) : ℝ) * ϑ) := by
          rw [← eC_add]; congr 2; push_cast; ring
  simp_rw [hpt]
  have hint : ∀ m ∈ S, ∀ l ∈ S, IntegrableOn (fun ϑ : ℝ => c m * starRingEnd ℂ (c l) * eC (((m - l : ℤ) : ℝ) * ϑ))
      (Set.Ico (0 : ℝ) 1) volume := fun _ _ _ _ =>
    (continuous_const.mul (eC_continuous.comp (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self
  rw [integral_finsetSum _ fun m hm => integrable_finsetSum _ fun l hl => hint m hm l hl]
  refine sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum _ fun l hl => hint m hm l hl]
  have hinner : (∑ l ∈ S, ∫ ϑ in Set.Ico (0 : ℝ) 1, c m * starRingEnd ℂ (c l) * eC (((m - l : ℤ) : ℝ) * ϑ)) =
      ∑ l ∈ S, if m = l then c m * starRingEnd ℂ (c l) else 0 := sum_congr rfl fun l _ => by
    rw [integral_const_mul, integral_Ico_eC_int (m - l)]
    by_cases hml : m = l
    · subst hml; simp
    · simp [hml, sub_ne_zero.mpr hml]
  rw [hinner, sum_ite_eq S m, ite_eq_left hm, Complex.mul_conj, Complex.normSq_eq_norm_sq]


lemma expSum_conv_integral {f0 g0 : ℤ → ℂ}
    (hf : (Function.support f0).Finite) (hg : (Function.support g0).Finite) (N : ℤ) :
    (∑' n : ℤ, f0 n * g0 (N - n)) =
      ∫ ϑ in Set.Ico (0 : ℝ) 1, expSum f0 ϑ * expSum g0 ϑ *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (ϑ : ℂ)) := by
  set Sf := hf.toFinset; set Sg := hg.toFinset
  have hSf : Function.support f0 ⊆ (Sf : Set ℤ) := fun _ hx => hf.mem_toFinset.mpr hx
  have hSg : Function.support g0 ⊆ (Sg : Set ℤ) := fun _ hx => hg.mem_toFinset.mpr hx
  rw [tsum_eq_sum (s := Sf) (fun n hn => by have : f0 n = 0 := by_contra fun h => hn (hSf h); simp [this])]
  have hpt : ∀ ϑ : ℝ, expSum f0 ϑ * expSum g0 ϑ * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (ϑ : ℂ)) =
      ∑ m ∈ Sf, ∑ l ∈ Sg, f0 m * g0 l * eC (((m + l - N : ℤ) : ℝ) * ϑ) := fun ϑ => by
    rw [expSum_eq_sum_of_subset hSf, expSum_eq_sum_of_subset hSg, sum_mul, sum_mul]
    refine sum_congr rfl fun m _ => ?_; rw [mul_sum, sum_mul]
    refine sum_congr rfl fun l _ => ?_
    have he : eC ((m : ℝ) * ϑ) * eC ((l : ℝ) * ϑ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (ϑ : ℂ)) =
        eC (((m + l - N : ℤ) : ℝ) * ϑ) := by
      unfold eC; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = f0 m * g0 l * (eC ((m : ℝ) * ϑ) * eC ((l : ℝ) * ϑ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (ϑ : ℂ))) := by ring
      _ = _ := by rw [he]
  simp_rw [hpt]
  have hint : ∀ m ∈ Sf, ∀ l ∈ Sg, IntegrableOn (fun ϑ : ℝ => f0 m * g0 l * eC (((m + l - N : ℤ) : ℝ) * ϑ))
      (Set.Ico (0 : ℝ) 1) volume := fun _ _ _ _ =>
    (continuous_const.mul (eC_continuous.comp (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self
  rw [integral_finsetSum _ fun m hm => integrable_finsetSum _ fun l hl => hint m hm l hl]
  refine sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum _ fun l hl => hint m hm l hl]
  have hinner : (∑ l ∈ Sg, ∫ ϑ in Set.Ico (0 : ℝ) 1, f0 m * g0 l * eC (((m + l - N : ℤ) : ℝ) * ϑ)) =
      ∑ l ∈ Sg, if l = N - m then f0 m * g0 l else 0 := sum_congr rfl fun l _ => by
    rw [integral_const_mul, integral_Ico_eC_int (m + l - N)]
    by_cases hlm : l = N - m
    · rw [ite_eq_left (by omega : m + l - N = 0), mul_one, ite_eq_left hlm]
    · rw [ite_eq_right (by omega : m + l - N ≠ 0), mul_zero, ite_eq_right hlm]
  rw [hinner, sum_ite_eq' Sg (N - m)]
  by_cases hmem : N - m ∈ Sg
  · simp [hmem]
  · have h0 : g0 (N - m) = 0 := by_contra fun h => hmem (hSg h); simp [hmem, h0]


lemma cauchy_schwarz_setIntegral {s : Set ℝ} {f g : ℝ → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf2 : IntegrableOn (fun x => (f x) ^ 2) s volume)
    (hg2 : IntegrableOn (fun x => (g x) ^ 2) s volume)
    (hfg : IntegrableOn (fun x => f x * g x) s volume) :
    (∫ x in s, f x * g x) ≤ Real.sqrt (∫ x in s, (f x) ^ 2) * Real.sqrt (∫ x in s, (g x) ^ 2) := by
  set A := ∫ x in s, (f x) ^ 2; set B := ∫ x in s, f x * g x; set C := ∫ x in s, (g x) ^ 2
  have hA : 0 ≤ A := setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _)
  have hB : 0 ≤ B := setIntegral_nonneg_of_ae (Eventually.of_forall fun x => mul_nonneg (hf0 x) (hg0 x))
  have hC : 0 ≤ C := setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t => by
    have h0 : 0 ≤ ∫ x in s, (t * f x - g x) ^ 2 := setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _)
    have h1 : IntegrableOn (fun x => t ^ 2 * (f x) ^ 2) s volume := hf2.const_mul (t ^ 2)
    have h2 : IntegrableOn (fun x => 2 * t * (f x * g x)) s volume := hfg.const_mul (2 * t)
    have h12 : IntegrableOn (fun x => t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x)) s volume := h1.sub h2
    rw [show (fun x => (t * f x - g x) ^ 2) = fun x => (t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x)) + (g x) ^ 2 from
      funext fun _ => by ring, integral_add h12 hg2, integral_sub h1 h2, integral_const_mul, integral_const_mul] at h0
    exact h0
  have hsq : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · by_contra hgt; push Not at hgt; rw [hA0, zero_mul] at hgt
      have hBp : 0 < B := by nlinarith
      have hq := hquad ((C + 1) / (2 * B)); rw [hA0, mul_zero, zero_sub] at hq
      have : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBp.ne']
      linarith
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hq := hquad (B / A)
      rw [show (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A by field_simp [hAp.ne']; ring] at hq
      linarith [(div_le_iff₀ hAp).mp (by linarith : B ^ 2 / A ≤ C)]
  rw [← Real.sqrt_mul hA]; exact (Real.le_sqrt hB (mul_nonneg hA hC)).mpr hsq


lemma telescoping_inv_sq_sum_le (N : ℕ) :
    ∑ k ∈ Icc (1 : ℕ) N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  cases N with
  | zero => simp
  | succ n =>
    cases n with
    | zero => norm_num
    | succ m =>
      have hle : ∑ k ∈ Icc (1 : ℕ) (m + 2), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / ((m + 2 : ℕ) : ℝ) := by
        induction m with
        | zero => rw [sum_Icc_succ_top (by omega)]; norm_num
        | succ r ihr =>
          rw [sum_Icc_succ_top (by omega)]
          have h2 : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
          have h3 : (0 : ℝ) < ((r + 3 : ℕ) : ℝ) := by positivity
          have hstep : (1 : ℝ) / ((r + 3 : ℕ) : ℝ) ^ 2 ≤ 1 / ((r + 2 : ℕ) : ℝ) - 1 / ((r + 3 : ℕ) : ℝ) := by
            rw [div_sub_div _ _ h2.ne' h3.ne', show 1 * ((r + 3 : ℕ) : ℝ) - ((r + 2 : ℕ) : ℝ) * 1 = 1 by push_cast; ring]
            exact div_le_div_of_nonneg_left zero_le_one (mul_pos h2 h3)
              (by rw [sq]; exact mul_le_mul_of_nonneg_right (by push_cast; linarith) h3.le)
          linarith
      linarith [show (0 : ℝ) ≤ 1 / ((m + 2 : ℕ) : ℝ) by positivity]


lemma setIntegral_finset_biUnion_le {ι : Type*} (s : Finset ι) (C : ι → Set ℝ) (F : ℝ → ℝ)
    (hF_nn : ∀ x, 0 ≤ F x) (hCm : ∀ i ∈ s, MeasurableSet (C i))
    (hCi : ∀ i ∈ s, IntegrableOn F (C i) volume) :
    ∫ x in (⋃ i ∈ s, C i), F x ≤ ∑ i ∈ s, ∫ x in C i, F x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [set_biUnion_insert, sum_insert ha]
    have hA := hCi a (mem_insert_self a s)
    have hB : IntegrableOn F (⋃ i ∈ s, C i) volume :=
      integrableOn_finset_iUnion.mpr fun i hi => hCi i (mem_insert_of_mem hi)
    have hBm : MeasurableSet (⋃ i ∈ s, C i) := measurableSet_biUnion s fun i hi => hCm i (mem_insert_of_mem hi)
    have hsplit : C a ∪ (⋃ i ∈ s, C i) = (C a \ ⋃ i ∈ s, C i) ∪ (⋃ i ∈ s, C i) := by ext x; simp
    rw [hsplit, setIntegral_union Set.disjoint_sdiff_left hBm (hA.mono_set Set.sdiff_subset) hB]
    have hmono := setIntegral_mono_set hA (Eventually.of_forall hF_nn)
      (Eventually.of_forall (Set.sdiff_subset (s := C a) (t := ⋃ i ∈ s, C i)))
    linarith [ih (fun i hi => hCm i (mem_insert_of_mem hi)) (fun i hi => hCi i (mem_insert_of_mem hi))]


lemma setIntegral_Iio_neg_eq_Ioi (f : ℝ → ℝ) (r : ℝ) :
    ∫ x in Set.Iio (-r), f (-x) = ∫ x in Set.Ioi r, f x := by
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
    ← integral_neg_eq_self (fun x => (Set.Ioi r).indicator f x) volume]
  congr 1; funext x
  by_cases h : x < -r
  · rw [Set.indicator_of_mem (show x ∈ Set.Iio (-r) from h), Set.indicator_of_mem (show -x ∈ Set.Ioi r by show r < -x; linarith)]
  · rw [Set.indicator_of_notMem (show x ∉ Set.Iio (-r) from h), Set.indicator_of_notMem (show -x ∉ Set.Ioi r by show ¬ r < -x; linarith)]


lemma fBlock_support_subset {X' : ℝ} (hX'pos : 0 < X') :
    Function.support (fBlock X') ⊆ (((Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).image (fun n : ℕ => (n : ℤ))) : Set ℤ) := by
  intro z hz
  simp only [Function.mem_support, fBlock, ne_eq, ite_eq_right_iff, not_forall] at hz
  rcases hz with ⟨⟨h1, h2⟩, _⟩
  have hz0 : 0 ≤ z := by exact_mod_cast (lt_trans hX'pos h1).le
  have hzn : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz0
  exact mem_coe.mpr (mem_image.mpr ⟨z.toNat, mem_Ioc.mpr ⟨(Nat.floor_lt hX'pos.le).mpr (by rwa [hzn]),
    Nat.le_floor (by rwa [hzn])⟩, Int.toNat_of_nonneg hz0⟩)


lemma fBlock_support_finite {X' : ℝ} (hX'pos : 0 < X') :
    (Function.support (fBlock X')).Finite :=
  ((Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).image (fun n : ℕ => (n : ℤ))).finite_toSet.subset (fBlock_support_subset hX'pos)


lemma gaussian_conv_L2_le (f : ℝ → ℂ) (hf1 : Integrable f) (hf2 : Integrable (fun x : ℝ => ‖f x‖ ^ 2)) :
    ∫ p : ℝ × ℝ, ‖f p.1‖ * ‖f p.2‖ * Real.exp (-((p.1 - p.2) ^ 2) / 2) ∂(volume.prod volume) ≤
      Real.sqrt (2 * Real.pi) * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have hG_cont : Continuous (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) :=
    Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 2)
  have hG_int : Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) := by
    convert integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) using 1; funext u; congr 1; ring
  have hG_val : ∀ x : ℝ, ∫ y : ℝ, Real.exp (-((x - y) ^ 2) / 2) = Real.sqrt (2 * Real.pi) := fun x => by
    rw [integral_sub_left_eq_self (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) volume x,
      show (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) = fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2) from
        funext fun _ => by congr 1; ring,
      integral_gaussian (1 / 2 : ℝ)]
    congr 1; ring
  have h1_int : Integrable (fun p : ℝ × ℝ => (‖f p.1‖ ^ 2 / 2) * Real.exp (-((p.1 - p.2) ^ 2) / 2)) (volume.prod volume) := by
    rw [integrable_prod_iff]
    · constructor
      · filter_upwards with x
        exact (hG_int.comp_sub_left x).const_mul (‖f x‖ ^ 2 / 2)
      · have heq : (fun x : ℝ => ∫ y : ℝ, ‖(‖f x‖ ^ 2 / 2) * Real.exp (-((x - y) ^ 2) / 2)‖) =
            fun x => (‖f x‖ ^ 2 / 2) * Real.sqrt (2 * Real.pi) := funext fun x => by
          have hnn : ∀ y : ℝ, ‖(‖f x‖ ^ 2 / 2) * Real.exp (-((x - y) ^ 2) / 2)‖ =
              (‖f x‖ ^ 2 / 2) * Real.exp (-((x - y) ^ 2) / 2) := fun _ =>
            abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
          simp_rw [hnn]; rw [integral_const_mul, hG_val x]
        rw [heq]; exact (hf2.div_const 2).mul_const _
    · exact ((hf2.div_const 2).aestronglyMeasurable.comp_fst).mul
        (hG_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  have h2_int : Integrable (fun p : ℝ × ℝ => (‖f p.2‖ ^ 2 / 2) * Real.exp (-((p.1 - p.2) ^ 2) / 2)) (volume.prod volume) := by
    convert ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr h1_int using 1
    funext p; simp only [Function.comp_apply, Prod.swap]; congr 2; ring
  have hmid_int : Integrable (fun p : ℝ × ℝ => ‖f p.1‖ * ‖f p.2‖ * Real.exp (-((p.1 - p.2) ^ 2) / 2)) (volume.prod volume) :=
    (h1_int.add h2_int).mono'
      ((hf1.norm.aestronglyMeasurable.comp_fst.mul hf1.norm.aestronglyMeasurable.comp_snd).mul
        (hG_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le)]
        dsimp only [Pi.add_apply]
        have : ‖f p.1‖ * ‖f p.2‖ ≤ ‖f p.1‖ ^ 2 / 2 + ‖f p.2‖ ^ 2 / 2 := by nlinarith [sq_nonneg (‖f p.1‖ - ‖f p.2‖)]
        have := mul_le_mul_of_nonneg_right this (Real.exp_pos (-((p.1 - p.2) ^ 2) / 2)).le
        linarith)
  have h1_val : ∫ p : ℝ × ℝ, (‖f p.1‖ ^ 2 / 2) * Real.exp (-((p.1 - p.2) ^ 2) / 2) ∂(volume.prod volume) =
      (Real.sqrt (2 * Real.pi) / 2) * ∫ x : ℝ, ‖f x‖ ^ 2 := by
    rw [integral_prod _ h1_int]; simp_rw [integral_const_mul, hG_val]; rw [integral_mul_const, integral_div]; ring
  have h2_val : ∫ p : ℝ × ℝ, (‖f p.2‖ ^ 2 / 2) * Real.exp (-((p.1 - p.2) ^ 2) / 2) ∂(volume.prod volume) =
      (Real.sqrt (2 * Real.pi) / 2) * ∫ x : ℝ, ‖f x‖ ^ 2 := by
    rw [integral_prod_symm _ h2_int]
    have hsym : ∀ y : ℝ, ∫ x : ℝ, Real.exp (-((x - y) ^ 2) / 2) = Real.sqrt (2 * Real.pi) := fun y => by
      rw [show (fun x => Real.exp (-((x - y) ^ 2) / 2)) = fun x => Real.exp (-((y - x) ^ 2) / 2) from
        funext fun _ => by congr 2; ring, hG_val y]
    simp_rw [integral_const_mul, hsym]; rw [integral_mul_const, integral_div]; ring
  calc ∫ p : ℝ × ℝ, ‖f p.1‖ * ‖f p.2‖ * Real.exp (-((p.1 - p.2) ^ 2) / 2) ∂(volume.prod volume)
      ≤ ∫ p : ℝ × ℝ, ((‖f p.1‖ ^ 2 / 2) * Real.exp (-((p.1 - p.2) ^ 2) / 2) +
          (‖f p.2‖ ^ 2 / 2) * Real.exp (-((p.1 - p.2) ^ 2) / 2)) ∂(volume.prod volume) :=
        integral_mono hmid_int (h1_int.add h2_int) fun p => by
          have : ‖f p.1‖ * ‖f p.2‖ ≤ ‖f p.1‖ ^ 2 / 2 + ‖f p.2‖ ^ 2 / 2 := by nlinarith [sq_nonneg (‖f p.1‖ - ‖f p.2‖)]
          have := mul_le_mul_of_nonneg_right this (Real.exp_pos (-((p.1 - p.2) ^ 2) / 2)).le
          linarith
    _ = Real.sqrt (2 * Real.pi) * ∫ x : ℝ, ‖f x‖ ^ 2 := by rw [integral_add h1_int h2_int, h1_val, h2_val]; ring


lemma gaussian_plancherel_le (f : ℝ → ℂ) (hf1 : Integrable f)
    (hf2 : Integrable (fun x : ℝ => ‖f x‖ ^ 2)) :
    ∫ u : ℝ, Real.exp (-(u ^ 2) / 2) *
      ‖∫ x : ℝ, f x * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))‖ ^ 2 ≤
      2 * Real.pi * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  let G : ℝ → ℝ := fun u => Real.exp (-(u ^ 2) / 2)
  let g : ℝ → ℂ := fun u => ∫ x : ℝ, f x * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))
  have hnorm_e : ∀ x u : ℝ, ‖Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))‖ = 1 := fun x u => by
    rw [show Complex.I * (x : ℂ) * (u : ℂ) = ((x * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hG_cont : Continuous G := Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 2)
  have hG_int : Integrable G := by
    convert integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) using 1; funext u; dsimp [G]; congr 1; ring
  have hLHS_nn : 0 ≤ ∫ u : ℝ, G u * ‖g u‖ ^ 2 := integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  let K : ℝ → ℝ × ℝ → ℂ := fun u p =>
    (G u : ℂ) * (f p.1 * starRingEnd ℂ (f p.2)) * Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (u : ℂ))
  have hK_int : Integrable (Function.uncurry K) (volume.prod (volume.prod volume)) := by
    refine (hG_int.mul_prod (hf1.norm.mul_prod hf1.norm)).mono' ?_ (Eventually.of_forall fun q => le_of_eq (by
      dsimp [Function.uncurry, K, G]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        norm_mul, RCLike.norm_conj, hnorm_e, mul_one]))
    exact (((Complex.continuous_ofReal.comp (hG_cont.comp continuous_fst)).aestronglyMeasurable).mul
      ((hf1.aestronglyMeasurable.comp_fst.mul
        ((Complex.continuous_conj.comp_aestronglyMeasurable hf1.aestronglyMeasurable).comp_snd)).comp_snd)).mul
      (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)))).mul
        (Complex.continuous_ofReal.comp continuous_fst))).aestronglyMeasurable
  have hInner_eq : ∀ u : ℝ, ((G u * ‖g u‖ ^ 2 : ℝ) : ℂ) = ∫ p : ℝ × ℝ, K u p := fun u => by
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hconj : starRingEnd ℂ (g u) = ∫ y : ℝ, starRingEnd ℂ (f y) * Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) := by
      dsimp [g]; rw [← integral_conj]
      exact integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only; rw [map_mul, ← Complex.exp_conj]; congr 2; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal])
    rw [hconj]
    have hprod := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := fun x : ℝ => f x * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ)))
      (g := fun y : ℝ => starRingEnd ℂ (f y) * Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)))
    change (G u : ℂ) * ((∫ x : ℝ, _) * (∫ y : ℝ, _)) = _
    rw [← hprod, ← integral_const_mul, Measure.volume_eq_prod]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp [K]
    have he : Complex.exp (Complex.I * (p.1 : ℂ) * (u : ℂ)) * Complex.exp (-Complex.I * (p.2 : ℂ) * (u : ℂ)) =
        Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (u : ℂ)) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = (G u : ℂ) * (f p.1 * starRingEnd ℂ (f p.2)) *
          (Complex.exp (Complex.I * (p.1 : ℂ) * (u : ℂ)) * Complex.exp (-Complex.I * (p.2 : ℂ) * (u : ℂ))) := by ring
      _ = _ := by rw [he]
  have hC_eq : ((∫ u : ℝ, G u * ‖g u‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, (f p.1 * starRingEnd ℂ (f p.2)) * ((Real.sqrt (2 * Real.pi) : ℂ) * (G (p.1 - p.2) : ℂ)) ∂(volume.prod volume) := by
    rw [ofReal_integral_eq]; simp_rw [hInner_eq, Measure.volume_eq_prod]; rw [integral_integral_swap hK_int]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_); dsimp only
    have hK_re : (fun u : ℝ => K u p) = fun u : ℝ => (f p.1 * starRingEnd ℂ (f p.2)) *
        Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2 + (Complex.I * ((p.1 - p.2 : ℝ) : ℂ)) * (u : ℂ) + 0) := funext fun u => by
      dsimp [K, G]; rw [add_zero, Complex.exp_add, (show (Real.exp (-(u ^ 2) / 2) : ℂ) = Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2) by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring)]; ring
    rw [hK_re, integral_const_mul, integral_cexp_quadratic (b := -(1 / 2 : ℂ)) (by norm_num)]
    congr 1; congr 1
    · rw [show (Real.pi : ℂ) / -(-(1 / 2 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; norm_num
    · dsimp [G]; rw [Complex.ofReal_exp]; congr 1; rw [mul_pow, Complex.I_sq]; push_cast; ring
  have hnorm_le : ∫ u : ℝ, G u * ‖g u‖ ^ 2 ≤ Real.sqrt (2 * Real.pi) *
      ∫ p : ℝ × ℝ, ‖f p.1‖ * ‖f p.2‖ * Real.exp (-((p.1 - p.2) ^ 2) / 2) ∂(volume.prod volume) := by
    rw [show ∫ u : ℝ, G u * ‖g u‖ ^ 2 = ‖((∫ u : ℝ, G u * ‖g u‖ ^ 2 : ℝ) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLHS_nn], hC_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_); dsimp only [G]
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]; ring
  calc ∫ u : ℝ, G u * ‖g u‖ ^ 2
      ≤ Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) * ∫ x : ℝ, ‖f x‖ ^ 2) :=
        hnorm_le.trans (mul_le_mul_of_nonneg_left (gaussian_conv_L2_le f hf1 hf2) (Real.sqrt_nonneg _))
    _ = 2 * Real.pi * ∫ x : ℝ, ‖f x‖ ^ 2 := by rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]


lemma Mset_measurable (X' U V : ℝ) : MeasurableSet (Mset X' U V) := by
  have hEq : Mset X' U V = ⋃ (a : ℤ), ⋃ (d : ℕ), ⋃ (_ : 1 ≤ d ∧ (d : ℝ) ≤ (Real.log X') ^ U ∧
      Nat.Coprime (Int.natAbs a) d), {ϑ : ℝ | |ϑ - (a : ℝ) / (d : ℝ)| ≤ (Real.log X') ^ V / X'} := by
    ext ϑ; simp only [Mset, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨a, d, h1, h2, h3, h4⟩ => ⟨a, d, ⟨h1, h2, h3⟩, h4⟩, fun ⟨a, d, ⟨h1, h2, h3⟩, h4⟩ => ⟨a, d, h1, h2, h3, h4⟩⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet


lemma Mset_periodic (X' U V : ℝ) (x : ℝ) : x + 1 ∈ Mset X' U V ↔ x ∈ Mset X' U V := by
  have hshift : ∀ y : ℝ, ∀ k : ℤ, y ∈ Mset X' U V → y + (k : ℝ) ∈ Mset X' U V := by
    rintro y k ⟨a, d, hd1, hdU, hcop, hdist⟩
    refine ⟨a + k * (d : ℤ), d, hd1, hdU, ?_, ?_⟩
    · exact (show Int.gcd (a + k * (d : ℤ)) (d : ℤ) = Int.gcd a (d : ℤ) from Int.gcd_add_mul_right_left ..).trans hcop
    · have hd0 : (d : ℝ) ≠ 0 := by positivity
      rwa [show (y + (k : ℝ)) - ((a + k * (d : ℤ) : ℤ) : ℝ) / (d : ℝ) = y - (a : ℝ) / (d : ℝ) by push_cast; field_simp [hd0]; ring]
  exact ⟨fun h => by simpa using hshift (x + 1) (-1) h, fun h => by simpa using hshift x 1 h⟩


def fejerKernel (M : ℕ) (u : ℝ) : ℝ :=
  (1 / (M : ℝ)) * ‖∑ k ∈ range M, eC ((k : ℝ) * u)‖ ^ 2


lemma fejerKernel_nonneg (M : ℕ) (u : ℝ) : 0 ≤ fejerKernel M u := by unfold fejerKernel; positivity


lemma fejerKernel_continuous (M : ℕ) : Continuous (fejerKernel M) :=
  continuous_const.mul ((cont_finset_sum _ _ fun _ _ => eC_continuous.comp (continuous_const.mul continuous_id)).norm.pow 2)


lemma fejerKernel_periodic (M : ℕ) : Function.Periodic (fejerKernel M) 1 := fun u => by
  unfold fejerKernel; congr 3; exact sum_congr rfl fun k _ => by simpa using eC_periodic (k : ℤ) u


lemma fejerKernel_le_self {M : ℕ} (hM : 0 < M) (u : ℝ) : fejerKernel M u ≤ (M : ℝ) := by
  unfold fejerKernel
  have hsum : ‖∑ k ∈ range M, eC ((k : ℝ) * u)‖ ≤ (M : ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp [norm_eC])
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  calc (1 / (M : ℝ)) * ‖∑ k ∈ range M, eC ((k : ℝ) * u)‖ ^ 2 ≤ (1 / (M : ℝ)) * (M : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsum 2) (by positivity)
    _ = (M : ℝ) := by field_simp [hMpos.ne']


lemma fejerKernel_le_inv_sq {M : ℕ} (hM : 0 < M) {u : ℝ} (hu0 : u ≠ 0) (hu : |u| ≤ 1 / 2) :
    fejerKernel M u ≤ 1 / (4 * (M : ℝ) * u ^ 2) := by
  unfold fejerKernel
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  calc _ ≤ (1 / (M : ℝ)) * (1 / (2 * |u|)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_geom_eC_le hu0 hu M) 2) (by positivity)
    _ = 1 / (4 * (M : ℝ) * u ^ 2) := by rw [div_pow, one_pow, mul_pow, sq_abs]; ring


lemma fejerKernel_eq_sum {m : ℕ} (u : ℝ) :
    ((fejerKernel (m + 1) u : ℝ) : ℂ) =
      ∑ h ∈ Icc (-(m : ℤ)) (m : ℤ), (((1 : ℝ) - (|h| : ℝ) / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * eC ((h : ℝ) * u) := by
  set M : ℕ := m + 1
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  unfold fejerKernel
  rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
  have hexp : (∑ k ∈ range M, eC ((k : ℝ) * u) * ∑ l ∈ range M, starRingEnd ℂ (eC ((l : ℝ) * u))) =
      ∑ p ∈ (range M) ×ˢ (range M), eC ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * u) := by
    rw [sum_product]
    refine sum_congr rfl fun k _ => by
      rw [mul_sum]; exact sum_congr rfl fun l _ => by rw [← eC_neg, ← eC_add]; congr 1; push_cast; ring
  rw [hexp, ← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
    (t := Icc (-(m : ℤ)) (m : ℤ)) (fun p hp => by
      rcases mem_product.mp hp with ⟨h1, h2⟩; rw [mem_range] at h1 h2; rw [mem_Icc]; omega), mul_sum]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2], sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hcard : (((range M) ×ˢ (range M)).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = h)).card = M - h.natAbs := by
    rcases le_or_gt 0 h with h0 | h0
    · rw [← card_range (M - h.natAbs)]
      exact card_bij (fun p _ => p.2)
        (fun p hp => by rcases mem_filter.mp hp with ⟨hm, _⟩; rcases mem_product.mp hm with ⟨h1, h2⟩; rw [mem_range] at h1 h2 ⊢; omega)
        (fun _ hp₁ _ hp₂ _ => by have := (mem_filter.mp hp₁).2; have := (mem_filter.mp hp₂).2; ext <;> omega)
        (fun l hl => ⟨(l + h.natAbs, l), by rw [mem_range] at hl; rw [mem_filter, mem_product, mem_range, mem_range]; exact ⟨⟨by omega, by omega⟩, by omega⟩, rfl⟩)
    · rw [← card_range (M - h.natAbs)]
      exact card_bij (fun p _ => p.1)
        (fun p hp => by rcases mem_filter.mp hp with ⟨hm, _⟩; rcases mem_product.mp hm with ⟨h1, h2⟩; rw [mem_range] at h1 h2 ⊢; omega)
        (fun _ hp₁ _ hp₂ _ => by have := (mem_filter.mp hp₁).2; have := (mem_filter.mp hp₂).2; ext <;> omega)
        (fun k hk => ⟨(k, k + h.natAbs), by rw [mem_range] at hk; rw [mem_filter, mem_product, mem_range, mem_range]; exact ⟨⟨by omega, by omega⟩, by omega⟩, rfl⟩)
  have hle : h.natAbs ≤ M := by rcases mem_Icc.mp hh with ⟨_, _⟩; omega
  rw [hcard, show (|h| : ℝ) = (h.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast], Nat.cast_sub hle]
  dsimp [M] at hM0 ⊢; push_cast; field_simp [hM0]


lemma setIntegral_periodic_Icc {F : ℝ → ℝ} (hP : Function.Periodic F 1) (a : ℝ) :
    ∫ x in Set.Icc a (a + 1), F x = ∫ x in Set.Ico (0 : ℝ) 1, F x := by
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by linarith),
    setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  simpa using hP.intervalIntegral_add_eq a 0


lemma fejer_major_minor_sum_bound
    (f0 g0 : ℤ → ℂ) (hf : (Function.support f0).Finite) (hg : (Function.support g0).Finite)
    (M0 : Set ℝ) (hM0_meas : MeasurableSet M0) (hM0_per : ∀ x : ℝ, x + 1 ∈ M0 ↔ x ∈ M0)
    (H0 : ℝ) (hH0 : 1 ≤ H0) (N0 : ℤ) (Ups : ℝ) (hUps0 : 0 ≤ Ups)
    (hUps : ∀ ϑ0 : ℝ,
      ∫ ϑ in M0ᶜ ∩ Set.Icc (ϑ0 - 1 / (2 * H0)) (ϑ0 + 1 / (2 * H0)), ‖expSum f0 ϑ‖ ^ 2 ≤ Ups ^ 2) :
    ∑ N ∈ Icc (N0 - ⌊H0⌋) (N0 + ⌊H0⌋),
      ‖(∑' n : ℤ, f0 n * g0 (N - n)) -
        ∫ ϑ in M0 ∩ Set.Ico (0 : ℝ) 1, expSum f0 ϑ * expSum g0 ϑ *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (ϑ : ℂ))‖ ^ 2 ≤
      40 * H0 * Ups * Real.sqrt (∑' n : ℤ, ‖f0 n‖ ^ 2) * (∑' n : ℤ, ‖g0 n‖ ^ 2) := by
  set D : Set ℝ := M0ᶜ ∩ Set.Ico (0 : ℝ) 1
  have hD_meas : MeasurableSet D := hM0_meas.compl.inter measurableSet_Ico
  have hD_sub : D ⊆ Set.Icc (0 : ℝ) 1 := Set.inter_subset_right.trans Set.Ico_subset_Icc_self
  set Φ : ℝ → ℂ := fun ϑ => expSum f0 ϑ * expSum g0 ϑ
  have hΦ_cont : Continuous Φ := (expSum_continuous hf).mul (expSum_continuous hg)
  have hΦ_per : Function.Periodic Φ 1 := fun ϑ => by dsimp [Φ]; rw [expSum_periodic hf ϑ, expSum_periodic hg ϑ]
  set E : ℤ → ℂ := fun N => ∫ ϑ in D, Φ ϑ * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (ϑ : ℂ))
  have hE_eq : ∀ N : ℤ, (∑' n : ℤ, f0 n * g0 (N - n)) -
      ∫ ϑ in M0 ∩ Set.Ico (0 : ℝ) 1, expSum f0 ϑ * expSum g0 ϑ *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (ϑ : ℂ)) = E N := fun N => by
    rw [expSum_conv_integral hf hg N]
    set F : ℝ → ℂ := fun ϑ => Φ ϑ * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (ϑ : ℂ))
    have hF_int : IntegrableOn F (Set.Ico (0 : ℝ) 1) volume :=
      (hΦ_cont.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn.integrableOn_Icc.mono_set
        Set.Ico_subset_Icc_self
    have hdisj : Disjoint (M0 ∩ Set.Ico (0 : ℝ) 1) D := Set.disjoint_left.mpr fun _ h1 h2 => h2.1 h1.1
    have hsplit := setIntegral_union hdisj hD_meas
      (hF_int.mono_set Set.inter_subset_right) (hF_int.mono_set Set.inter_subset_right)
    rw [show (M0 ∩ Set.Ico (0 : ℝ) 1) ∪ D = Set.Ico (0 : ℝ) 1 by ext x; simp [D]; tauto] at hsplit
    change (∫ ϑ in Set.Ico (0 : ℝ) 1, F ϑ) - (∫ ϑ in M0 ∩ Set.Ico (0 : ℝ) 1, F ϑ) = E N
    rw [hsplit]; dsimp [E, D, F]; ring
  simp_rw [hE_eq]
  set m : ℕ := 2 * ⌊H0⌋₊ + 1; set M : ℕ := m + 1
  have hM_pos : 0 < M := Nat.succ_pos m
  have hM_le : (M : ℝ) ≤ 4 * H0 := by have := Nat.floor_le (by linarith : 0 ≤ H0); dsimp [M, m]; push_cast; linarith
  have hM_gt : 2 * H0 < (M : ℝ) := by have := Nat.lt_floor_add_one H0; dsimp [M, m]; push_cast; linarith
  have hfl_eq : ⌊H0⌋ = (⌊H0⌋₊ : ℤ) := (Int.natCast_floor_eq_floor (by linarith)).symm
  have hsum_le : ∑ N ∈ Icc (N0 - ⌊H0⌋) (N0 + ⌊H0⌋), ‖E N‖ ^ 2 ≤
      2 * ∑ h ∈ Icc (-(m : ℤ)) (m : ℤ), (1 - (|h| : ℝ) / (M : ℝ)) * ‖E (N0 + h)‖ ^ 2 := by
    have hshift : ∑ N ∈ Icc (N0 - ⌊H0⌋) (N0 + ⌊H0⌋), ‖E N‖ ^ 2 = ∑ h ∈ Icc (-⌊H0⌋) ⌊H0⌋, ‖E (N0 + h)‖ ^ 2 :=
      sum_bij (fun N _ => N - N0) (fun _ hN => by rw [mem_Icc] at hN ⊢; omega) (fun _ _ _ _ _ => by omega)
        (fun h hh => ⟨N0 + h, by rw [mem_Icc] at hh ⊢; omega, by ring⟩) (fun N _ => by rw [show N0 + (N - N0) = N by ring])
    rw [hshift, mul_sum]
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    calc ∑ h ∈ Icc (-⌊H0⌋) ⌊H0⌋, ‖E (N0 + h)‖ ^ 2
        ≤ ∑ h ∈ Icc (-⌊H0⌋) ⌊H0⌋, 2 * ((1 - (|h| : ℝ) / (M : ℝ)) * ‖E (N0 + h)‖ ^ 2) :=
          sum_le_sum fun h hh => by
            rw [mem_Icc] at hh
            have habs : (|h| : ℝ) ≤ (⌊H0⌋₊ : ℝ) := by exact_mod_cast (abs_le.mpr (by omega) : |h| ≤ (⌊H0⌋₊ : ℤ))
            have hle : (|h| : ℝ) / (M : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hMpos (by norm_num)]; dsimp [M, m]; push_cast; linarith
            nlinarith [sq_nonneg ‖E (N0 + h)‖]
      _ ≤ ∑ h ∈ Icc (-(m : ℤ)) (m : ℤ), 2 * ((1 - (|h| : ℝ) / (M : ℝ)) * ‖E (N0 + h)‖ ^ 2) :=
          sum_le_sum_of_subset_of_nonneg (fun _ hh => by rw [mem_Icc] at hh ⊢; dsimp [m]; omega) fun h hh _ => by
            rw [mem_Icc] at hh
            have habs : (|h| : ℝ) ≤ (M : ℝ) := by exact_mod_cast (abs_le.mpr (by dsimp [M]; omega) : |h| ≤ (M : ℤ))
            exact mul_nonneg (by norm_num) (mul_nonneg (by linarith [(div_le_one hMpos).mpr habs]) (sq_nonneg _))
  have houter_nint : IntegrableOn (fun ϑ : ℝ => ‖Φ ϑ‖ * ∫ ϑ' in D, ‖Φ ϑ'‖ * fejerKernel M (ϑ' - ϑ)) D volume := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) hΦ_cont.continuousOn
    have hcont_in : Continuous (fun ϑ : ℝ => ∫ ϑ' in D, ‖Φ ϑ'‖ * fejerKernel M (ϑ' - ϑ)) :=
      continuous_of_dominated (bound := fun _ : ℝ => max B 0 * (M : ℝ))
        (fun _ => (hΦ_cont.norm.mul ((fejerKernel_continuous M).comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
        (fun _ => by
          filter_upwards [ae_restrict_mem hD_meas] with ϑ' hϑ'
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (fejerKernel_nonneg M _))]
          exact mul_le_mul ((hB ϑ' (Set.Ico_subset_Icc_self hϑ'.2)).trans (le_max_left _ _))
            (fejerKernel_le_self hM_pos _) (fejerKernel_nonneg M _) (le_max_right _ _))
        (integrableOn_const (hs := ((measure_mono hD_sub).trans_lt measure_Icc_lt_top).ne))
        (Eventually.of_forall fun _ => continuous_const.mul ((fejerKernel_continuous M).comp (continuous_const.sub continuous_id)))
    exact (hΦ_cont.norm.mul hcont_in).continuousOn.integrableOn_Icc.mono_set hD_sub
  have hfejer_sum : ∑ h ∈ Icc (-(m : ℤ)) (m : ℤ), (1 - (|h| : ℝ) / (M : ℝ)) * ‖E (N0 + h)‖ ^ 2 ≤
      ∫ ϑ in D, ‖Φ ϑ‖ * ∫ ϑ' in D, ‖Φ ϑ'‖ * fejerKernel M (ϑ' - ϑ) := by
    let w : ℤ → ℂ := fun h => (((1 : ℝ) - (|h| : ℝ) / (M : ℝ) : ℝ) : ℂ)
    let ψ : ℝ → ℝ → ℂ := fun ϑ ϑ' => Φ ϑ * starRingEnd ℂ (Φ ϑ') * eC (-((N0 : ℝ) * (ϑ - ϑ')))
    have hconj : ∀ h : ℤ, starRingEnd ℂ (E (N0 + h)) = ∫ ϑ' in D, starRingEnd ℂ (Φ ϑ') * eC (((N0 + h : ℤ) : ℝ) * ϑ') := fun h => by
      dsimp [E]; rw [← integral_conj]
      refine setIntegral_congr_fun hD_meas fun ϑ' _ => ?_
      rw [map_mul, ← Complex.exp_conj, eC_eq_exp_mul_I]
      congr 2; simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]; push_cast; ring
    have hterm : ∀ h : ℤ, ((‖E (N0 + h)‖ ^ 2 : ℝ) : ℂ) = ∫ ϑ in D, ∫ ϑ' in D, ψ ϑ ϑ' * eC ((h : ℝ) * (ϑ' - ϑ)) := fun h => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hconj h]; dsimp [E]; rw [← integral_mul_const]
      refine setIntegral_congr_fun hD_meas fun ϑ _ => ?_; rw [← integral_const_mul]
      refine setIntegral_congr_fun hD_meas fun ϑ' _ => ?_
      have he : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((N0 + h : ℤ) : ℂ) * (ϑ : ℂ)) * eC (((N0 + h : ℤ) : ℝ) * ϑ') =
          eC (-((N0 : ℝ) * (ϑ - ϑ'))) * eC ((h : ℝ) * (ϑ' - ϑ)) := by
        unfold eC; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      dsimp [ψ]
      calc _ = Φ ϑ * starRingEnd ℂ (Φ ϑ') *
            (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((N0 + h : ℤ) : ℂ) * (ϑ : ℂ)) * eC (((N0 + h : ℤ) : ℝ) * ϑ')) := by ring
        _ = _ := by rw [he]; ring
    have hinner_int : ∀ h : ℤ, ∀ ϑ : ℝ, IntegrableOn (fun ϑ' => w h * (ψ ϑ ϑ' * eC ((h : ℝ) * (ϑ' - ϑ)))) D volume := fun _ _ =>
      (continuous_const.mul (((continuous_const.mul (Complex.continuous_conj.comp hΦ_cont)).mul
        (eC_continuous.comp (continuous_const.mul (continuous_const.sub continuous_id)).neg)).mul
        (eC_continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))))).continuousOn.integrableOn_Icc.mono_set hD_sub
    have houter_cont : ∀ h : ℤ, Continuous (fun ϑ => ∫ ϑ' in D, w h * (ψ ϑ ϑ' * eC ((h : ℝ) * (ϑ' - ϑ)))) := fun h => by
      have hfact : ∀ ϑ, (∫ ϑ' in D, w h * (ψ ϑ ϑ' * eC ((h : ℝ) * (ϑ' - ϑ)))) =
          w h * (Φ ϑ * eC (-(((N0 + h : ℤ) : ℝ) * ϑ))) * ∫ ϑ' in D, starRingEnd ℂ (Φ ϑ') * eC (((N0 + h : ℤ) : ℝ) * ϑ') := fun ϑ => by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hD_meas fun ϑ' _ => ?_
        have he : eC (-((N0 : ℝ) * (ϑ - ϑ'))) * eC ((h : ℝ) * (ϑ' - ϑ)) =
            eC (-(((N0 + h : ℤ) : ℝ) * ϑ)) * eC (((N0 + h : ℤ) : ℝ) * ϑ') := by rw [← eC_add, ← eC_add]; congr 1; push_cast; ring
        dsimp [ψ]
        calc _ = w h * (Φ ϑ * starRingEnd ℂ (Φ ϑ')) * (eC (-((N0 : ℝ) * (ϑ - ϑ'))) * eC ((h : ℝ) * (ϑ' - ϑ))) := by ring
          _ = _ := by rw [he]; ring
      simp_rw [hfact]
      exact (continuous_const.mul (hΦ_cont.mul (eC_continuous.comp (continuous_const.mul continuous_id).neg))).mul continuous_const
    have hinner_sum : ∀ ϑ, (∑ h ∈ Icc (-(m : ℤ)) (m : ℤ), ∫ ϑ' in D, w h * (ψ ϑ ϑ' * eC ((h : ℝ) * (ϑ' - ϑ)))) =
        ∫ ϑ' in D, ψ ϑ ϑ' * ((fejerKernel M (ϑ' - ϑ) : ℝ) : ℂ) := fun ϑ => by
      rw [← integral_finsetSum _ fun h _ => hinner_int h ϑ]
      refine setIntegral_congr_fun hD_meas fun ϑ' _ => ?_
      rw [fejerKernel_eq_sum (ϑ' - ϑ), mul_sum]; exact sum_congr rfl fun _ _ => by dsimp [w]; ring
    have hCsum : ((∑ h ∈ Icc (-(m : ℤ)) (m : ℤ), (1 - (|h| : ℝ) / (M : ℝ)) * ‖E (N0 + h)‖ ^ 2 : ℝ) : ℂ) =
        ∫ ϑ in D, ∫ ϑ' in D, ψ ϑ ϑ' * ((fejerKernel M (ϑ' - ϑ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; simp_rw [Complex.ofReal_mul, hterm]
      have hpush : ∀ h : ℤ, w h * (∫ ϑ in D, ∫ ϑ' in D, ψ ϑ ϑ' * eC ((h : ℝ) * (ϑ' - ϑ))) =
          ∫ ϑ in D, ∫ ϑ' in D, w h * (ψ ϑ ϑ' * eC ((h : ℝ) * (ϑ' - ϑ))) := fun h => by
        rw [← integral_const_mul]; exact setIntegral_congr_fun hD_meas fun _ _ => (integral_const_mul ..).symm
      change ∑ h ∈ Icc (-(m : ℤ)) (m : ℤ), w h * _ = _
      simp_rw [hpush]
      rw [← integral_finsetSum _ fun h _ => (houter_cont h).continuousOn.integrableOn_Icc.mono_set hD_sub]
      exact setIntegral_congr_fun hD_meas fun ϑ _ => hinner_sum ϑ
    have hre := congrArg Complex.re hCsum; simp only [Complex.ofReal_re] at hre; rw [hre]
    refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    have hcont_c : Continuous (fun ϑ => ∫ ϑ' in D, ψ ϑ ϑ' * ((fejerKernel M (ϑ' - ϑ) : ℝ) : ℂ)) := by
      simp_rw [← hinner_sum]; exact cont_finset_sum _ _ fun h _ => houter_cont h
    refine setIntegral_mono_on (hcont_c.norm.continuousOn.integrableOn_Icc.mono_set hD_sub) houter_nint hD_meas fun ϑ _ => ?_
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hD_meas fun ϑ' _ => by
      dsimp [ψ]; rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, norm_eC, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fejerKernel_nonneg M _), mul_assoc]
  have hinner_bound : ∀ ϑ : ℝ, ∫ ϑ' in D, ‖Φ ϑ'‖ * fejerKernel M (ϑ' - ϑ) ≤
      20 * H0 * Ups * Real.sqrt (∑' n : ℤ, ‖g0 n‖ ^ 2) := fun ϑ => by
    let F : ℝ → ℝ := M0ᶜ.indicator (fun ϑ' => ‖Φ ϑ'‖ * fejerKernel M (ϑ' - ϑ))
    have hF_per : Function.Periodic F 1 := fun x => by
      dsimp [F]; have hm : x + 1 ∈ M0ᶜ ↔ x ∈ M0ᶜ := by simp [hM0_per x]
      by_cases hx : x ∈ M0ᶜ
      · rw [Set.indicator_of_mem (hm.mpr hx), Set.indicator_of_mem hx, hΦ_per x,
          show x + 1 - ϑ = (x - ϑ) + 1 by ring, fejerKernel_periodic M (x - ϑ)]
      · rw [Set.indicator_of_notMem (fun h => hx (hm.mp h)), Set.indicator_of_notMem hx]
    have hD_to_Icc : ∫ ϑ' in D, ‖Φ ϑ'‖ * fejerKernel M (ϑ' - ϑ) = ∫ ϑ' in Set.Icc (ϑ - 1 / 2) (ϑ + 1 / 2), F ϑ' := by
      rw [show ∫ ϑ' in D, ‖Φ ϑ'‖ * fejerKernel M (ϑ' - ϑ) = ∫ ϑ' in Set.Ico (0 : ℝ) 1, F ϑ' by
        dsimp [F, D]; rw [setIntegral_indicator hM0_meas.compl, Set.inter_comm], ← setIntegral_periodic_Icc hF_per (ϑ - 1 / 2),
        show ϑ - 1 / 2 + 1 = ϑ + 1 / 2 by ring]
    rw [hD_to_Icc]
    set K : ℕ := ⌈H0⌉₊
    have hK_ge : H0 ≤ (K : ℝ) := Nat.le_ceil H0
    let Bset : ℤ → Set ℝ := fun k => Set.Icc (ϑ + (2 * (k : ℝ) - 1) / (2 * H0)) (ϑ + (2 * (k : ℝ) + 1) / (2 * H0))
    let Cset : ℤ → Set ℝ := fun k => Bset k ∩ Set.Icc (ϑ - 1 / 2) (ϑ + 1 / 2)
    have hcover : Set.Icc (ϑ - 1 / 2) (ϑ + 1 / 2) ⊆ ⋃ k ∈ Icc (-(K : ℤ)) (K : ℤ), Cset k := by
      intro x hx; rw [Set.mem_Icc] at hx
      set t : ℝ := (x - ϑ) * H0; set k : ℤ := ⌊t + 1 / 2⌋
      have hk_lo := Int.floor_le (t + 1 / 2); have hk_hi := Int.lt_floor_add_one (t + 1 / 2)
      have hxB : x ∈ Bset k := ⟨(by
          have : (2 * (k : ℝ) - 1) / (2 * H0) ≤ x - ϑ := by rw [div_le_iff₀ (by linarith)]; dsimp [t] at hk_lo; linarith
          linarith),
        (by
          have : x - ϑ ≤ (2 * (k : ℝ) + 1) / (2 * H0) := by rw [le_div_iff₀ (by linarith)]; dsimp [t] at hk_hi; linarith
          linarith)⟩
      have hk_mem : k ∈ Icc (-(K : ℤ)) (K : ℤ) := by
        have ht_abs : |t| ≤ H0 / 2 := by
          dsimp [t]; rw [abs_mul, abs_of_pos (by linarith : 0 < H0)]
          nlinarith [abs_le.mpr (⟨by linarith, by linarith⟩ : -(1 / 2) ≤ x - ϑ ∧ x - ϑ ≤ 1 / 2)]
        have ht_lo := (abs_le.mp ht_abs).1; have ht_hi := (abs_le.mp ht_abs).2
        have hlo : (-(K : ℤ) : ℤ) - 1 < k := by exact_mod_cast (show ((-(K : ℤ) - 1 : ℤ) : ℝ) < (k : ℝ) by push_cast; linarith)
        have hhi : (k : ℝ) ≤ (K : ℝ) := by linarith
        exact mem_Icc.mpr ⟨by omega, by exact_mod_cast hhi⟩
      exact Set.mem_biUnion hk_mem ⟨hxB, hx⟩
    have hF_nn : ∀ x : ℝ, 0 ≤ F x := fun x => Set.indicator_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (fejerKernel_nonneg M _)) x
    have hF_int : ∀ s : Set ℝ, s ⊆ Set.Icc (ϑ - 1 / 2) (ϑ + 1 / 2) → IntegrableOn F s volume := fun _ hs =>
      ((hΦ_cont.norm.mul ((fejerKernel_continuous M).comp (continuous_id.sub continuous_const))).continuousOn.integrableOn_Icc.indicator
        hM0_meas.compl).mono_set hs
    have hsum_cover : ∫ x in Set.Icc (ϑ - 1 / 2) (ϑ + 1 / 2), F x ≤ ∑ k ∈ Icc (-(K : ℤ)) (K : ℤ), ∫ x in Cset k, F x :=
      (setIntegral_mono_set (integrableOn_finset_iUnion.mpr fun k _ => hF_int (Cset k) Set.inter_subset_right)
        (Eventually.of_forall hF_nn) (Eventually.of_forall hcover)).trans
        (setIntegral_finset_biUnion_le _ Cset F hF_nn (fun _ _ => measurableSet_Icc.inter measurableSet_Icc)
          fun k _ => hF_int (Cset k) Set.inter_subset_right)
    have hblock_bound : ∀ k : ℤ, ∫ x in Cset k, F x ≤
        (if k = 0 then 4 * H0 else 4 * H0 / (k : ℝ) ^ 2) * (Ups * Real.sqrt (∑' n : ℤ, ‖g0 n‖ ^ 2)) := fun k => by
      set wk : ℝ := if k = 0 then 4 * H0 else 4 * H0 / (k : ℝ) ^ 2
      have hwk_nn : 0 ≤ wk := by dsimp [wk]; split_ifs <;> positivity
      have hF_le : ∀ x ∈ Cset k, F x ≤ wk * M0ᶜ.indicator (fun y => ‖expSum f0 y‖ * ‖expSum g0 y‖) x := fun x hx => by
        dsimp [F]
        by_cases hxM : x ∈ M0ᶜ
        · rw [Set.indicator_of_mem hxM, Set.indicator_of_mem hxM, norm_mul]
          have hK_le : fejerKernel M (x - ϑ) ≤ wk := by
            dsimp [wk]
            by_cases hk0 : k = 0
            · rw [ite_eq_left hk0]; exact (fejerKernel_le_self hM_pos _).trans hM_le
            · rw [ite_eq_right hk0]
              have hhalf : |x - ϑ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
              have hdist : (|k| : ℝ) / (2 * H0) ≤ |x - ϑ| := by
                rcases lt_or_gt_of_ne hk0 with hkn | hkp
                · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
                  have habs_k : (|k| : ℝ) = -(k : ℝ) := by rw [← Int.cast_abs, abs_of_neg hkn, Int.cast_neg]
                  have hx_neg : x - ϑ ≤ -((|k| : ℝ) / (2 * H0)) := by
                    rw [habs_k, neg_div, neg_neg]
                    exact (by linarith [hx.1.2] : x - ϑ ≤ (2 * (k : ℝ) + 1) / (2 * H0)).trans
                      (div_le_div_of_nonneg_right (by linarith) (by linarith))
                  linarith [neg_le_abs (x - ϑ)]
                · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
                  have habs_k : (|k| : ℝ) = (k : ℝ) := by rw [← Int.cast_abs, abs_of_pos hkp]
                  have hnum : (k : ℝ) / (2 * H0) ≤ (2 * (k : ℝ) - 1) / (2 * H0) :=
                    div_le_div_of_nonneg_right (by linarith) (by linarith)
                  have hx_pos : (|k| : ℝ) / (2 * H0) ≤ x - ϑ := by
                    rw [habs_k]; exact hnum.trans (by linarith [hx.1.1])
                  exact hx_pos.trans (le_abs_self _)
              have hdist_pos : 0 < (|k| : ℝ) / (2 * H0) := by
                have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk0)
                positivity
              have hxne : x - ϑ ≠ 0 := fun h0 => by rw [h0, abs_zero] at hdist; linarith
              have hsq : ((|k| : ℝ) / (2 * H0)) ^ 2 ≤ (x - ϑ) ^ 2 := by
                rw [← sq_abs (x - ϑ)]; exact pow_le_pow_left₀ hdist_pos.le hdist 2
              have hden : 8 * H0 * ((|k| : ℝ) / (2 * H0)) ^ 2 ≤ 4 * (M : ℝ) * (x - ϑ) ^ 2 :=
                (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hsq (by positivity))
              have hsimp : 1 / (8 * H0 * ((|k| : ℝ) / (2 * H0)) ^ 2) = H0 / (2 * (k : ℝ) ^ 2) := by
                rw [div_pow, sq_abs]; field_simp [Int.cast_ne_zero.mpr hk0, (show H0 ≠ 0 by linarith)]; ring
              have hfinal : H0 / (2 * (k : ℝ) ^ 2) ≤ 4 * H0 / (k : ℝ) ^ 2 := by
                have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk0)
                rw [div_le_div_iff₀ (by positivity) hk2]; nlinarith
              exact (fejerKernel_le_inv_sq hM_pos hxne hhalf).trans
                ((div_le_div_of_nonneg_left zero_le_one (by positivity) hden).trans (hsimp.le.trans hfinal))
          nlinarith [mul_le_mul_of_nonneg_left hK_le (mul_nonneg (norm_nonneg (expSum f0 x)) (norm_nonneg (expSum g0 x)))]
        · rw [Set.indicator_of_notMem hxM, Set.indicator_of_notMem hxM, mul_zero]
      have hG_int_B : IntegrableOn (M0ᶜ.indicator (fun y => ‖expSum f0 y‖ * ‖expSum g0 y‖)) (Bset k) volume :=
        ((expSum_continuous hf).norm.mul (expSum_continuous hg).norm).continuousOn.integrableOn_Icc.indicator hM0_meas.compl
      have hstep1 : ∫ x in Cset k, F x ≤ wk * ∫ x in M0ᶜ ∩ Bset k, ‖expSum f0 x‖ * ‖expSum g0 x‖ := by
        calc ∫ x in Cset k, F x ≤ ∫ x in Cset k, wk * M0ᶜ.indicator (fun y => ‖expSum f0 y‖ * ‖expSum g0 y‖) x :=
              setIntegral_mono_on (hF_int (Cset k) Set.inter_subset_right)
                ((hG_int_B.mono_set Set.inter_subset_left).const_mul wk) (measurableSet_Icc.inter measurableSet_Icc) hF_le
          _ = wk * ∫ x in Cset k, M0ᶜ.indicator (fun y => ‖expSum f0 y‖ * ‖expSum g0 y‖) x := integral_const_mul _ _
          _ ≤ wk * ∫ x in Bset k, M0ᶜ.indicator (fun y => ‖expSum f0 y‖ * ‖expSum g0 y‖) x :=
              mul_le_mul_of_nonneg_left (setIntegral_mono_set hG_int_B
                (Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _)
                (Eventually.of_forall Set.inter_subset_left)) hwk_nn
          _ = wk * ∫ x in M0ᶜ ∩ Bset k, ‖expSum f0 x‖ * ‖expSum g0 x‖ := by rw [setIntegral_indicator hM0_meas.compl, Set.inter_comm]
      have hCS : ∫ x in M0ᶜ ∩ Bset k, ‖expSum f0 x‖ * ‖expSum g0 x‖ ≤ Ups * Real.sqrt (∑' n : ℤ, ‖g0 n‖ ^ 2) := by
        have h1 := cauchy_schwarz_setIntegral (s := M0ᶜ ∩ Bset k) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
          (((expSum_continuous hf).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.inter_subset_right)
          (((expSum_continuous hg).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.inter_subset_right)
          (((expSum_continuous hf).norm.mul (expSum_continuous hg).norm).continuousOn.integrableOn_Icc.mono_set Set.inter_subset_right)
        have hf_bd : Real.sqrt (∫ x in M0ᶜ ∩ Bset k, ‖expSum f0 x‖ ^ 2) ≤ Ups := by
          have hB_eq : Bset k = Set.Icc ((ϑ + (k : ℝ) / H0) - 1 / (2 * H0)) ((ϑ + (k : ℝ) / H0) + 1 / (2 * H0)) := by
            dsimp [Bset]; congr 1
            · field_simp [(show H0 ≠ 0 by linarith)]; ring
            · field_simp [(show H0 ≠ 0 by linarith)]; ring
          rw [hB_eq]
          exact (Real.sqrt_le_sqrt (hUps (ϑ + (k : ℝ) / H0))).trans_eq (Real.sqrt_sq hUps0)
        have hg_bd : Real.sqrt (∫ x in M0ᶜ ∩ Bset k, ‖expSum g0 x‖ ^ 2) ≤ Real.sqrt (∑' n : ℤ, ‖g0 n‖ ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          set a0 : ℝ := ϑ + (2 * (k : ℝ) - 1) / (2 * H0)
          have hsub1 : M0ᶜ ∩ Bset k ⊆ Set.Icc a0 (a0 + 1) := fun x hx => ⟨hx.2.1, by
            have hlen : (2 * (k : ℝ) + 1) / (2 * H0) - (2 * (k : ℝ) - 1) / (2 * H0) = 1 / H0 := by
              field_simp [(show H0 ≠ 0 by linarith)]; ring
            have := (div_le_one (by linarith : 0 < H0)).mpr hH0; dsimp [a0]; linarith [hx.2.2]⟩
          calc ∫ x in M0ᶜ ∩ Bset k, ‖expSum g0 x‖ ^ 2 ≤ ∫ x in Set.Icc a0 (a0 + 1), ‖expSum g0 x‖ ^ 2 :=
                setIntegral_mono_set ((expSum_continuous hg).norm.pow 2).continuousOn.integrableOn_Icc
                  (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsub1)
            _ = ∫ x in Set.Ico (0 : ℝ) 1, ‖expSum g0 x‖ ^ 2 :=
                setIntegral_periodic_Icc (fun x => by rw [expSum_periodic hg x]) a0
            _ = ∑' n : ℤ, ‖g0 n‖ ^ 2 := expSum_parseval hg
        exact h1.trans (mul_le_mul hf_bd hg_bd (Real.sqrt_nonneg _) hUps0)
      exact hstep1.trans (mul_le_mul_of_nonneg_left hCS hwk_nn)
    have hwt_sum : ∑ k ∈ Icc (-(K : ℤ)) (K : ℤ), (if k = 0 then 4 * H0 else 4 * H0 / (k : ℝ) ^ 2) ≤ 20 * H0 := by
      have h0mem : (0 : ℤ) ∈ Icc (-(K : ℤ)) (K : ℤ) := mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← add_sum_erase _ _ h0mem, ite_eq_left rfl,
        show (Icc (-(K : ℤ)) (K : ℤ)).erase 0 = Icc (1 : ℤ) (K : ℤ) ∪ Icc (-(K : ℤ)) (-1) by
          ext k; simp only [mem_erase, mem_Icc, mem_union]; omega,
        sum_union (disjoint_left.mpr fun _ h1 h2 => by rw [mem_Icc] at h1 h2; omega)]
      have hpos_s : ∑ k ∈ Icc (1 : ℤ) (K : ℤ), (if k = 0 then 4 * H0 else 4 * H0 / (k : ℝ) ^ 2) =
          ∑ j ∈ Icc (1 : ℕ) K, 4 * H0 / (j : ℝ) ^ 2 :=
        sum_bij (fun k _ => k.toNat) (fun _ hk => by rw [mem_Icc] at hk ⊢; omega)
          (fun _ h1 _ h2 _ => by rw [mem_Icc] at h1 h2; omega)
          (fun j hj => ⟨(j : ℤ), by rw [mem_Icc] at hj ⊢; omega, by simp⟩)
          (fun k hk => by rw [mem_Icc] at hk; rw [ite_eq_right (by omega), show (k : ℝ) = (k.toNat : ℝ) by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm])
      have hneg_s : ∑ k ∈ Icc (-(K : ℤ)) (-1), (if k = 0 then 4 * H0 else 4 * H0 / (k : ℝ) ^ 2) =
          ∑ j ∈ Icc (1 : ℕ) K, 4 * H0 / (j : ℝ) ^ 2 :=
        sum_bij (fun k _ => (-k).toNat) (fun _ hk => by rw [mem_Icc] at hk ⊢; omega)
          (fun _ h1 _ h2 _ => by rw [mem_Icc] at h1 h2; omega)
          (fun j hj => ⟨-(j : ℤ), by rw [mem_Icc] at hj ⊢; omega, by simp⟩)
          (fun k hk => by
            rw [mem_Icc] at hk; rw [ite_eq_right (by omega)]
            have hR : -(k : ℝ) = ((-k).toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
            rw [← hR, neg_sq])
      have htel : ∑ j ∈ Icc (1 : ℕ) K, 4 * H0 / (j : ℝ) ^ 2 ≤ 8 * H0 := by
        rw [show ∑ j ∈ Icc (1 : ℕ) K, 4 * H0 / (j : ℝ) ^ 2 = 4 * H0 * ∑ j ∈ Icc (1 : ℕ) K, (1 : ℝ) / (j : ℝ) ^ 2 by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
        nlinarith [telescoping_inv_sq_sum_le K]
      rw [hpos_s, hneg_s]; linarith
    calc ∫ x in Set.Icc (ϑ - 1 / 2) (ϑ + 1 / 2), F x ≤ ∑ k ∈ Icc (-(K : ℤ)) (K : ℤ), ∫ x in Cset k, F x := hsum_cover
      _ ≤ (∑ k ∈ Icc (-(K : ℤ)) (K : ℤ), if k = 0 then 4 * H0 else 4 * H0 / (k : ℝ) ^ 2) *
            (Ups * Real.sqrt (∑' n : ℤ, ‖g0 n‖ ^ 2)) := by
          rw [sum_mul]; exact sum_le_sum fun k _ => hblock_bound k
      _ ≤ 20 * H0 * (Ups * Real.sqrt (∑' n : ℤ, ‖g0 n‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hwt_sum (mul_nonneg hUps0 (Real.sqrt_nonneg _))
      _ = 20 * H0 * Ups * Real.sqrt (∑' n : ℤ, ‖g0 n‖ ^ 2) := by ring
  have houter_bound : ∫ ϑ in D, ‖Φ ϑ‖ ≤ Real.sqrt (∑' n : ℤ, ‖f0 n‖ ^ 2) * Real.sqrt (∑' n : ℤ, ‖g0 n‖ ^ 2) := by
    have h1 : ∫ ϑ in D, ‖Φ ϑ‖ ≤ ∫ ϑ in Set.Ico (0 : ℝ) 1, ‖expSum f0 ϑ‖ * ‖expSum g0 ϑ‖ := by
      rw [show (fun ϑ => ‖Φ ϑ‖) = fun ϑ => ‖expSum f0 ϑ‖ * ‖expSum g0 ϑ‖ from funext fun _ => norm_mul _ _]
      exact setIntegral_mono_set
        (((expSum_continuous hf).norm.mul (expSum_continuous hg).norm).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
        (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Eventually.of_forall Set.inter_subset_right)
    have hCS := cauchy_schwarz_setIntegral (s := Set.Ico (0 : ℝ) 1) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (((expSum_continuous hf).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
      (((expSum_continuous hg).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
      (((expSum_continuous hf).norm.mul (expSum_continuous hg).norm).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
    rw [expSum_parseval hf, expSum_parseval hg] at hCS
    exact h1.trans hCS
  set C0 : ℝ := 20 * H0 * Ups * Real.sqrt (∑' n : ℤ, ‖g0 n‖ ^ 2)
  have hdouble : ∫ ϑ in D, ‖Φ ϑ‖ * ∫ ϑ' in D, ‖Φ ϑ'‖ * fejerKernel M (ϑ' - ϑ) ≤
      20 * H0 * Ups * Real.sqrt (∑' n : ℤ, ‖f0 n‖ ^ 2) * (∑' n : ℤ, ‖g0 n‖ ^ 2) := by
    calc ∫ ϑ in D, ‖Φ ϑ‖ * ∫ ϑ' in D, ‖Φ ϑ'‖ * fejerKernel M (ϑ' - ϑ)
        ≤ ∫ ϑ in D, ‖Φ ϑ‖ * C0 := setIntegral_mono_on houter_nint
            ((hΦ_cont.norm.mul continuous_const).continuousOn.integrableOn_Icc.mono_set hD_sub) hD_meas
            fun ϑ _ => mul_le_mul_of_nonneg_left (hinner_bound ϑ) (norm_nonneg _)
      _ = (∫ ϑ in D, ‖Φ ϑ‖) * C0 := integral_mul_const _ _
      _ ≤ (Real.sqrt (∑' n : ℤ, ‖f0 n‖ ^ 2) * Real.sqrt (∑' n : ℤ, ‖g0 n‖ ^ 2)) * C0 :=
          mul_le_mul_of_nonneg_right houter_bound (by dsimp [C0]; positivity)
      _ = 20 * H0 * Ups * Real.sqrt (∑' n : ℤ, ‖f0 n‖ ^ 2) *
            (Real.sqrt (∑' n : ℤ, ‖g0 n‖ ^ 2) * Real.sqrt (∑' n : ℤ, ‖g0 n‖ ^ 2)) := by dsimp [C0]; ring
      _ = _ := by rw [Real.mul_self_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  calc ∑ N ∈ Icc (N0 - ⌊H0⌋) (N0 + ⌊H0⌋), ‖E N‖ ^ 2
      ≤ 2 * (20 * H0 * Ups * Real.sqrt (∑' n : ℤ, ‖f0 n‖ ^ 2) * (∑' n : ℤ, ‖g0 n‖ ^ 2)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left (hfejer_sum.trans hdouble) (by norm_num))
    _ = _ := by ring


def kKern (δ δs : ℝ) (s : ℂ) : ℂ := kernel (1 + δ) δs s - kernel 1 δs s


lemma kernel_scale {t x h : ℝ} (ht : 0 < t) (hx : 0 < x) (hh : 0 < h) (s : ℂ) :
    kernel (t * x) (t * h) s = (t : ℂ) ^ s * kernel x h s := by
  unfold kernel
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [show t * x + t * h = t * (x + h) by ring, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg ht.le (by positivity), Complex.mul_cpow_ofReal_nonneg ht.le hx.le,
    Complex.cpow_add _ _ htC, Complex.cpow_one, Complex.ofReal_mul]
  by_cases hs0 : s = 0; · simp [hs0]
  by_cases hs1 : s + 1 = 0; · simp [hs1]
  field_simp [htC, Complex.ofReal_ne_zero.mpr hh.ne', hs0, hs1]


lemma kernel_diff_eq_cpow_mul_kKern {t δ δs : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hδs : 0 < δs) (s : ℂ) :
    kernel (t * (1 + δ)) (t * δs) s - kernel t (t * δs) s = (t : ℂ) ^ s * kKern δ δs s := by
  unfold kKern
  have h2 := kernel_scale ht zero_lt_one hδs s; rw [mul_one] at h2
  rw [kernel_scale ht (by linarith) hδs s, h2, mul_sub]


lemma kKern_at_one {δ δs : ℝ} (hδs : 0 < δs) : kKern δ δs 1 = (δ : ℂ) := by
  unfold kKern; rw [kernel_at_one hδs, kernel_at_one hδs]; push_cast; ring


lemma norm_kKern_le_delta {δ δs : ℝ} (hδ : 0 < δ) (hδs : 0 < δs) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re ≤ 1) :
    ‖kKern δ δs s‖ ≤ δ := by
  have hsne : s ≠ 0 := fun h => by simp [h] at hs0
  have hcpow_cont : ∀ a : ℝ, 0 < a → ContinuousOn (fun v : ℝ => ((v + a : ℝ) : ℂ) ^ s) (Set.uIcc 0 δs) := fun a ha => by
    have hlog : ContinuousOn (fun v : ℝ => Real.log (v + a)) (Set.uIcc 0 δs) :=
      Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn fun v hv => by
        rw [Set.uIcc_of_le hδs.le] at hv; exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (by linarith [hv.1]))
    refine (Complex.continuous_exp.continuousOn.comp
      ((Complex.continuous_ofReal.continuousOn.comp hlog (Set.mapsTo_univ _ _)).mul (continuousOn_const (c := s)))
      (Set.mapsTo_univ _ _)).congr fun v hv => ?_
    rw [Set.uIcc_of_le hδs.le] at hv
    have hp : 0 < v + a := by linarith [hv.1]
    simp only [Function.comp_apply, Pi.mul_apply, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'), Complex.ofReal_log hp.le]
  have hrep : kKern δ δs s = (∫ v in (0 : ℝ)..δs, ∫ y in (1 + v)..(1 + v + δ), (y : ℂ) ^ (s - 1)) / (δs : ℂ) := by
    unfold kKern; rw [kernel_eq_interval hs0, kernel_eq_interval hs0, ← sub_div]
    have hs1' : (∫ y in (1 + δ)..(1 + δ + δs), (y : ℂ) ^ s) = ∫ v in (0 : ℝ)..δs, ((v + (1 + δ) : ℝ) : ℂ) ^ s := by
      simpa [add_comm, add_left_comm] using (intervalIntegral.integral_comp_add_right (fun y : ℝ => (y : ℂ) ^ s) (1 + δ) (a := 0) (b := δs)).symm
    have hs2' : (∫ y in (1 : ℝ)..(1 + δs), (y : ℂ) ^ s) = ∫ v in (0 : ℝ)..δs, ((v + 1 : ℝ) : ℂ) ^ s := by
      simpa [add_comm] using (intervalIntegral.integral_comp_add_right (fun y : ℝ => (y : ℂ) ^ s) (1 : ℝ) (a := 0) (b := δs)).symm
    rw [hs1', hs2', ← intervalIntegral.integral_sub (hcpow_cont (1 + δ) (by linarith)).intervalIntegrable
      (hcpow_cont 1 zero_lt_one).intervalIntegrable]
    have hinner : ∀ v ∈ Set.uIcc (0 : ℝ) δs, ((v + (1 + δ) : ℝ) : ℂ) ^ s - ((v + 1 : ℝ) : ℂ) ^ s =
        s * ∫ y in (1 + v)..(1 + v + δ), (y : ℂ) ^ (s - 1) := fun v _ => by
      rw [integral_cpow (Or.inl (by simp; linarith)), show s - 1 + 1 = s by ring, mul_div_cancel₀ _ hsne,
        show 1 + v + δ = v + (1 + δ) by ring, show 1 + v = v + 1 by ring]
    rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hδs.ne', hsne]
  rw [hrep, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδs]
  have houter : ‖∫ v in (0 : ℝ)..δs, ∫ y in (1 + v)..(1 + v + δ), (y : ℂ) ^ (s - 1)‖ ≤ δ * δs := by
    have hbd : ∀ v ∈ Set.uIoc (0 : ℝ) δs, ‖∫ y in (1 + v)..(1 + v + δ), (y : ℂ) ^ (s - 1)‖ ≤ δ := fun v hv => by
      rw [Set.uIoc_of_le hδs.le] at hv
      have hy_bd : ∀ y ∈ Set.uIoc (1 + v) (1 + v + δ), ‖(y : ℂ) ^ (s - 1)‖ ≤ 1 := fun y hy => by
        rw [Set.uIoc_of_le (by linarith : 1 + v ≤ 1 + v + δ)] at hy
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hv.1, hy.1]), Complex.sub_re, Complex.one_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hv.1, hy.1]) (by linarith)
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hy_bd
      rwa [show 1 + v + δ - (1 + v) = δ by ring, abs_of_pos hδ, one_mul] at h1
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rwa [sub_zero, abs_of_pos hδs] at hi
  exact (div_le_div_of_nonneg_right houter hδs.le).trans_eq (mul_div_cancel_right₀ δ hδs.ne')


lemma norm_kKern_le_four_div_norm {δ δs : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hδs : 0 < δs) (hδs_le : δs ≤ δ)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re ≤ 1) : ‖kKern δ δs s‖ ≤ 4 / ‖s‖ := by
  have hb : ∀ b : ℝ, 0 ≤ b → b ≤ 2 → b ^ s.re ≤ 2 := fun b h0 h2 =>
    (Real.rpow_le_rpow h0 h2 hs0.le).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1).trans_eq (Real.rpow_one 2))
  calc ‖kKern δ δs s‖ ≤ ‖kernel (1 + δ) δs s‖ + ‖kernel 1 δs s‖ := norm_sub_le _ _
    _ ≤ (1 + δ + δs) ^ s.re / ‖s‖ + (1 + δs) ^ s.re / ‖s‖ := by
        exact add_le_add (norm_kernel_le (by linarith) hδs hs0) (norm_kernel_le zero_lt_one hδs hs0)
    _ ≤ 2 / ‖s‖ + 2 / ‖s‖ := add_le_add (div_le_div_of_nonneg_right (hb _ (by linarith) (by linarith)) (norm_nonneg _))
        (div_le_div_of_nonneg_right (hb _ (by linarith) (by linarith)) (norm_nonneg _))
    _ = 4 / ‖s‖ := by ring


lemma norm_kKern_le_tail {δ δs : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hδs : 0 < δs) (hδs_le : δs ≤ δ)
    {s : ℂ} (hs0 : 0 < s.re) (hs2 : s.re ≤ 2) : ‖kKern δ δs s‖ ≤ 32 / (δs * ‖s‖ * ‖s + 1‖) := by
  have hp : ∀ b : ℝ, 0 ≤ b → b ≤ 2 → b ^ (s.re + 1) ≤ 8 := fun b h0 h2 =>
    (Real.rpow_le_rpow h0 h2 (by linarith)).trans
      ((Real.rpow_le_rpow_of_exponent_le (x := 2) (y := s.re + 1) (z := 3) (by norm_num) (by linarith)).trans_eq (by norm_num))
  calc ‖kKern δ δs s‖ ≤ ‖kernel (1 + δ) δs s‖ + ‖kernel 1 δs s‖ := norm_sub_le _ _
    _ ≤ ((1 + δ + δs) ^ (s.re + 1) + (1 + δ) ^ (s.re + 1)) / (δs * ‖s‖ * ‖s + 1‖) +
        ((1 + δs) ^ (s.re + 1) + (1 : ℝ) ^ (s.re + 1)) / (δs * ‖s‖ * ‖s + 1‖) := by
        exact add_le_add (norm_kernel_le_tail (by linarith) hδs) (norm_kernel_le_tail zero_lt_one hδs)
    _ ≤ (8 + 8) / (δs * ‖s‖ * ‖s + 1‖) + (8 + 8) / (δs * ‖s‖ * ‖s + 1‖) := by
        exact add_le_add (div_le_div_of_nonneg_right (add_le_add (hp _ (by linarith) (by linarith)) (hp _ (by linarith) (by linarith))) (by positivity))
          (div_le_div_of_nonneg_right (add_le_add (hp _ (by linarith) (by linarith)) (hp _ zero_le_one (by norm_num))) (by positivity))
    _ = 32 / (δs * ‖s‖ * ‖s + 1‖) := by ring


def smoothedDiff {q : ℕ} (χ : DirichletCharacter ℂ q) (δ δs t : ℝ) : ℂ :=
  (∑' n : ℕ, twistedCoefficient χ n * (cutoff (t * (1 + δ)) (t * δs) n - cutoff t (t * δs) n)) -
    principalFlag χ * (t : ℂ) * (δ : ℂ)


lemma log_hundred_gt_four : (4 : ℝ) < Real.log 100 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num), show Real.exp 4 = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := by gcongr
    _ < 100 := by norm_num


lemma log_le_four_rpow_quarter {u : ℝ} (hu : 0 < u) : Real.log u ≤ 4 * u ^ ((1 : ℝ) / 4) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu ((1 : ℝ) / 4))
  rw [Real.log_rpow hu] at h1; linarith


lemma grh_contourLog_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (L x y : ℝ),
      4 ≤ L → 1 / 2 + 1 / L ≤ x → x ≤ 2 → 1 / 4 ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I - 1‖ →
      ‖contourLog χ ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * logHeight q y * (1 + L) := by
  obtain ⟨Cld, hCld, hld⟩ := uniform_dirichlet_log_control
  refine ⟨Cld + 4, by linarith, fun q _ χ L x y hL hxlo hxhi hdist => ?_⟩
  have hsep : ∀ ρ : ℂ, 0 < ρ.re → regularizedL χ ρ = 0 → 1 / L ≤ ‖((x : ℂ) + (y : ℂ) * Complex.I) - ρ‖ := fun ρ hρ hz => by
    have hre := regularizedL_zero_line χ grh_all hρ hz
    have : (((x : ℂ) + (y : ℂ) * Complex.I) - ρ).re = x - 1 / 2 := by simp [hre]
    calc 1 / L ≤ x - 1 / 2 := by linarith
      _ ≤ |x - 1 / 2| := le_abs_self _
      _ = |(((x : ℂ) + (y : ℂ) * Complex.I) - ρ).re| := by rw [this]
      _ ≤ _ := Complex.abs_re_le_norm _
  have h1 := hld q χ x y (1 / L) ⟨by linarith [div_pos zero_lt_one (by linarith : 0 < L)], hxhi⟩ (by positivity) hsep
  rw [one_div, inv_inv] at h1
  have hflag : ‖principalFlag χ‖ ≤ 1 := by unfold principalFlag; split_ifs <;> simp
  have h2 : ‖principalFlag χ / ((x : ℂ) + (y : ℂ) * Complex.I - 1)‖ ≤ 4 := by
    rw [norm_div]; exact (div_le_div₀ zero_le_one hflag (by norm_num) hdist).trans_eq (by norm_num)
  have hlog1 := logHeight_ge_one q y
  calc ‖contourLog χ ((x : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ ‖-logDeriv (regularizedL χ) ((x : ℂ) + (y : ℂ) * Complex.I)‖ + ‖principalFlag χ / ((x : ℂ) + (y : ℂ) * Complex.I - 1)‖ :=
        norm_add_le _ _
    _ ≤ Cld * logHeight q y * (1 + L) + 4 := by rw [norm_neg]; exact add_le_add h1 h2
    _ ≤ (Cld + 4) * logHeight q y * (1 + L) := by nlinarith


lemma log_div_sq_integrable (q : ℕ) [NeZero q] {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun γ : ℝ => logHeight q γ / (σ ^ 2 + γ ^ 2)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne q))
  have hbase : Integrable (fun γ : ℝ => (1 + |γ|) ^ (-(7 : ℝ) / 4)) := by
    simpa only [Real.norm_eq_abs, show -(7 : ℝ) / 4 = -((7 : ℝ) / 4) by ring] using
      integrable_one_add_norm (E := ℝ) (μ := volume) (r := 7 / 4) (by norm_num)
  set C0 : ℝ := 8 * (2 * (q : ℝ)) ^ ((1 : ℝ) / 4) * (2 / σ ^ 2 + 2)
  refine (hbase.const_mul C0).mono' ?_ (Eventually.of_forall fun γ => ?_)
  · have hc1 : Continuous (fun γ : ℝ => 2 * (q : ℝ) * (2 + |γ|)) := continuous_const.mul (continuous_const.add continuous_abs)
    have hc2 : Continuous (fun γ : ℝ => σ ^ 2 + γ ^ 2) := continuous_const.add (continuous_pow 2)
    exact ((hc1.log fun γ => ne_of_gt (by nlinarith only [hq1, abs_nonneg γ])).div hc2
      fun γ => ne_of_gt (by nlinarith only [hσ, sq_nonneg γ])).aestronglyMeasurable
  · have hden_pos : 0 < σ ^ 2 + γ ^ 2 := by nlinarith only [hσ, sq_nonneg γ]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [logHeight_ge_one q γ]) hden_pos.le)]
    have hlog := log_le_four_rpow_quarter (show 0 < 2 * (q : ℝ) * (2 + |γ|) by positivity)
    rw [Real.mul_rpow (by positivity) (by linarith [abs_nonneg γ])] at hlog
    have h2le : (2 + |γ|) ^ ((1 : ℝ) / 4) ≤ 2 * (1 + |γ|) ^ ((1 : ℝ) / 4) := by
      calc (2 + |γ|) ^ ((1 : ℝ) / 4) ≤ (2 * (1 + |γ|)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by linarith [abs_nonneg γ]) (by linarith [abs_nonneg γ]) (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * (1 + |γ|) ^ ((1 : ℝ) / 4) := Real.mul_rpow (by norm_num) (by linarith [abs_nonneg γ])
        _ ≤ 2 * (1 + |γ|) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)) (by positivity)
    have hden : (1 + |γ|) ^ 2 ≤ (2 / σ ^ 2 + 2) * (σ ^ 2 + γ ^ 2) := by
      have h1 : (1 + |γ|) ^ 2 ≤ 2 + 2 * γ ^ 2 := by rw [← sq_abs γ]; nlinarith only [sq_nonneg (1 - |γ|)]
      have h2 : (2 / σ ^ 2) * σ ^ 2 = 2 := by field_simp [hσ.ne']
      nlinarith only [h1, h2, show (0 : ℝ) ≤ (2 / σ ^ 2) * γ ^ 2 + 2 * σ ^ 2 by positivity]
    have hfrac : (1 + |γ|) ^ ((1 : ℝ) / 4) / (σ ^ 2 + γ ^ 2) ≤ (2 / σ ^ 2 + 2) * (1 + |γ|) ^ (-(7 : ℝ) / 4) := by
      rw [div_le_iff₀ hden_pos]
      calc (1 + |γ|) ^ ((1 : ℝ) / 4) = (1 + |γ|) ^ (-(7 : ℝ) / 4) * (1 + |γ|) ^ (2 : ℝ) := by
            rw [← Real.rpow_add (by linarith [abs_nonneg γ])]; congr 1; norm_num
        _ = (1 + |γ|) ^ (-(7 : ℝ) / 4) * (1 + |γ|) ^ 2 := by norm_cast
        _ ≤ (1 + |γ|) ^ (-(7 : ℝ) / 4) * ((2 / σ ^ 2 + 2) * (σ ^ 2 + γ ^ 2)) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
        _ = (2 / σ ^ 2 + 2) * (1 + |γ|) ^ (-(7 : ℝ) / 4) * (σ ^ 2 + γ ^ 2) := by ring
    calc logHeight q γ / (σ ^ 2 + γ ^ 2)
        ≤ (4 * ((2 * (q : ℝ)) ^ ((1 : ℝ) / 4) * (2 * (1 + |γ|) ^ ((1 : ℝ) / 4)))) / (σ ^ 2 + γ ^ 2) :=
          div_le_div_of_nonneg_right (hlog.trans (by gcongr)) hden_pos.le
      _ = 8 * (2 * (q : ℝ)) ^ ((1 : ℝ) / 4) * ((1 + |γ|) ^ ((1 : ℝ) / 4) / (σ ^ 2 + γ ^ 2)) := by ring
      _ ≤ 8 * (2 * (q : ℝ)) ^ ((1 : ℝ) / 4) * ((2 / σ ^ 2 + 2) * (1 + |γ|) ^ (-(7 : ℝ) / 4)) := by gcongr
      _ = C0 * (1 + |γ|) ^ (-(7 : ℝ) / 4) := by dsimp [C0]; ring


lemma contourLog_continuousOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : Set ℂ} (hs_re : ∀ z ∈ s, (1 / 2 : ℝ) < z.re) (hs_ne1 : ∀ z ∈ s, z ≠ 1) :
    ContinuousOn (contourLog χ) s := by
  have hF_an := analytic_regularizedL χ
  have hF_diff : Differentiable ℂ (regularizedL χ) := fun z => (hF_an z (Set.mem_univ z)).differentiableAt
  have hderiv_cont : Continuous (deriv (regularizedL χ)) :=
    continuous_iff_continuousAt.mpr fun z => (hF_an z (Set.mem_univ z)).deriv.continuousAt
  have hF_ne : ∀ z ∈ s, regularizedL χ z ≠ 0 := fun z hz h0 => by
    linarith [regularizedL_zero_line χ grh_all (by linarith [hs_re z hz]) h0, hs_re z hz]
  have hld : ContinuousOn (fun z : ℂ => -logDeriv (regularizedL χ) z) s := by
    change ContinuousOn (fun z : ℂ => -(deriv (regularizedL χ) z / regularizedL χ z)) s
    exact (hderiv_cont.continuousOn.div hF_diff.continuous.continuousOn hF_ne).neg
  have hpole : ContinuousOn (fun z : ℂ => principalFlag χ / (z - 1)) s :=
    (continuousOn_const (c := principalFlag χ)).div (continuousOn_id.sub (continuousOn_const (c := (1 : ℂ))))
      fun z hz => sub_ne_zero.mpr (hs_ne1 z hz)
  exact hld.add hpole


lemma smoothedDiff_eq_left_vertical
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {X' δ δs t : ℝ}
    (hX' : 100 ≤ X') (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hδs : 0 < δs) (hδs_le : δs ≤ δ) (ht : 2 ≤ t) :
    let σ : ℝ := 1 / 2 + 1 / Real.log X'
    Integrable (fun γ : ℝ => contourLog χ ((σ : ℂ) + (γ : ℂ) * Complex.I) * kKern δ δs ((σ : ℂ) + (γ : ℂ) * Complex.I)) ∧
    smoothedDiff χ δ δs t = (1 / (2 * Real.pi)) • ∫ γ : ℝ,
      contourLog χ ((σ : ℂ) + (γ : ℂ) * Complex.I) *
        ((t : ℂ) ^ ((σ : ℂ) + (γ : ℂ) * Complex.I) * kKern δ δs ((σ : ℂ) + (γ : ℂ) * Complex.I)) := by
  intro σ
  set L : ℝ := Real.log X'
  have hL4 : 4 < L := lt_of_lt_of_le log_hundred_gt_four (Real.log_le_log (by norm_num) hX')
  have hσ_gt : 1 / 2 < σ := by dsimp [σ]; linarith [div_pos zero_lt_one (by linarith : 0 < L)]
  have hσ_lt : σ < 3 / 4 := by have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 4) hL4; dsimp [σ]; linarith
  have hσ_pos : 0 < σ := by linarith
  have htpos : 0 < t := by linarith
  obtain ⟨C_G, hC_G, hG_bd⟩ := grh_contourLog_bound
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne q))
  have hline : Continuous (fun γ : ℝ => (σ : ℂ) + (γ : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hG_cont_left : Continuous (fun γ : ℝ => contourLog χ ((σ : ℂ) + (γ : ℂ) * Complex.I)) :=
    (contourLog_continuousOn χ (s := {z : ℂ | 1 / 2 < z.re ∧ z ≠ 1}) (fun _ h => h.1) (fun _ h => h.2)).comp_continuous
      hline fun γ => ⟨by simp; linarith, fun h => by have := congrArg Complex.re h; simp at this; linarith⟩
  have hk_an : AnalyticOnNhd ℂ (kKern δ δs) {s | 0 < s.re} := fun s hs =>
    (kernel_analytic (by linarith) hδs s hs).sub (kernel_analytic zero_lt_one hδs s hs)
  have hk_cont_left : Continuous (fun γ : ℝ => kKern δ δs ((σ : ℂ) + (γ : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun γ => (hk_an _ (by simp; linarith)).continuousAt.comp hline.continuousAt
  have hGk_int : Integrable (fun γ : ℝ => contourLog χ ((σ : ℂ) + (γ : ℂ) * Complex.I) * kKern δ δs ((σ : ℂ) + (γ : ℂ) * Complex.I)) := by
    refine ((log_div_sq_integrable q hσ_pos).const_mul (C_G * (1 + L) * (32 / δs))).mono'
      (hG_cont_left.mul hk_cont_left).aestronglyMeasurable (Eventually.of_forall fun γ => ?_)
    set z : ℂ := (σ : ℂ) + (γ : ℂ) * Complex.I
    have hzre : z.re = σ := by simp [z]
    have hzim : z.im = γ := by simp [z]
    have hz1 : 1 / 4 ≤ ‖z - 1‖ := by
      have : (z - 1).re = σ - 1 := by simp [z]
      calc (1 / 4 : ℝ) ≤ |σ - 1| := by rw [abs_of_neg (by linarith)]; linarith
        _ = |(z - 1).re| := by rw [this]
        _ ≤ ‖z - 1‖ := Complex.abs_re_le_norm _
    have hsq : σ ^ 2 + γ ^ 2 ≤ ‖z‖ * ‖z + 1‖ := by
      have hz2 : ‖z‖ ^ 2 = σ ^ 2 + γ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]; ring
      have hz12 : ‖z + 1‖ ^ 2 = (σ + 1) ^ 2 + γ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [hzre, hzim]; ring
      have hle : ‖z‖ ≤ ‖z + 1‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hz2, hz12]; nlinarith)
      rw [← hz2, sq]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    have hk2 : ‖kKern δ δs z‖ ≤ (32 / δs) / (σ ^ 2 + γ ^ 2) :=
      (norm_kKern_le_tail hδ hδ4 hδs hδs_le (by rw [hzre]; linarith) (by rw [hzre]; linarith)).trans
        (by rw [show 32 / (δs * ‖z‖ * ‖z + 1‖) = (32 / δs) / (‖z‖ * ‖z + 1‖) by ring]
            exact div_le_div_of_nonneg_left (by positivity) (by nlinarith only [hσ_pos, sq_nonneg γ]) hsq)
    rw [norm_mul]
    calc ‖contourLog χ z‖ * ‖kKern δ δs z‖ ≤ (C_G * logHeight q γ * (1 + L)) * ((32 / δs) / (σ ^ 2 + γ ^ 2)) :=
          mul_le_mul (hG_bd q χ L σ γ hL4.le le_rfl (by linarith) hz1) hk2 (norm_nonneg _) (by have := logHeight_ge_one q γ; positivity)
      _ = C_G * (1 + L) * (32 / δs) * (logHeight q γ / (σ ^ 2 + γ ^ 2)) := by ring
  refine ⟨hGk_int, ?_⟩
  let K : ℂ → ℂ := fun s => kernel (t * (1 + δ)) (t * δs) s - kernel t (t * δs) s
  have hK_eq : ∀ s : ℂ, K s = (t : ℂ) ^ s * kKern δ δs s := kernel_diff_eq_cpow_mul_kKern htpos hδ hδs
  have hK_at_one : K 1 = (t : ℂ) * (δ : ℂ) := by rw [hK_eq 1, Complex.cpow_one, kKern_at_one hδs]
  have hK_an : AnalyticOnNhd ℂ K {s | 0 < s.re} := fun s hs =>
    (kernel_analytic (by positivity) (by positivity) s hs).sub (kernel_analytic htpos (by positivity) s hs)
  have hld2 : ∀ γ : ℝ, -logDeriv (DirichletCharacter.LFunction χ) (2 + (γ : ℂ) * Complex.I) =
      contourLog χ (2 + (γ : ℂ) * Complex.I) := fun γ => by
    have hz1 : (2 : ℂ) + (γ : ℂ) * Complex.I ≠ 1 := fun h => by have := congrArg Complex.re h; norm_num at this
    dsimp [contourLog]
    rw [logDeriv_regularizedL_eq χ hz1 (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hz1) (by norm_num))]
    ring
  have hsumm : ∀ x > 0, Summable (fun n : ℕ => twistedCoefficient χ n * cutoff x (t * δs) n) := fun x _ =>
    summable_of_ne_finset_zero (s := range (⌊x + t * δs⌋₊ + 1)) fun n hn => by
      rw [mem_range] at hn
      have hge : x + t * δs ≤ (n : ℝ) := by
        have hlt := Nat.lt_floor_add_one (x + t * δs)
        have : (⌊x + t * δs⌋₊ + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show _ ≤ n by omega)
        linarith
      rw [cutoff_eq_zero (by positivity) hge, mul_zero]
  have hsm_right : (∑' n : ℕ, twistedCoefficient χ n * (cutoff (t * (1 + δ)) (t * δs) n - cutoff t (t * δs) n)) =
      (1 / (2 * Real.pi)) • ∫ γ : ℝ, contourLog χ (2 + (γ : ℂ) * Complex.I) * K (2 + (γ : ℂ) * Complex.I) := by
    simp_rw [mul_sub]
    rw [(hsumm (t * (1 + δ)) (by positivity)).tsum_sub (hsumm t htpos),
      smoothed_twist_eq_vertical χ (by positivity) (by positivity), smoothed_twist_eq_vertical χ htpos (by positivity),
      ← smul_sub, ← integral_sub (integrable_twist_vertical χ (by positivity) (by positivity))
        (integrable_twist_vertical χ htpos (by positivity))]
    exact congrArg ((1 / (2 * Real.pi)) • ·) (integral_congr_ae (Eventually.of_forall fun γ => by
      dsimp [K]; rw [← hld2 γ]; ring))
  have hint_right : Integrable (fun γ : ℝ => contourLog χ (2 + (γ : ℂ) * Complex.I) * K (2 + (γ : ℂ) * Complex.I)) :=
    ((integrable_twist_vertical χ (x := t * (1 + δ)) (h := t * δs) (by positivity) (by positivity)).sub
      (integrable_twist_vertical χ (x := t) (h := t * δs) htpos (by positivity))).congr
      (Eventually.of_forall fun γ => by dsimp [K]; rw [← hld2 γ]; ring)
  have hint_left : Integrable (fun γ : ℝ => contourLog χ ((σ : ℂ) + (γ : ℂ) * Complex.I) * K ((σ : ℂ) + (γ : ℂ) * Complex.I)) :=
    (hGk_int.norm.const_mul (t ^ σ)).mono'
      (hG_cont_left.mul (continuous_iff_continuousAt.mpr fun γ => (hK_an _ (by simp; linarith)).continuousAt.comp hline.continuousAt)).aestronglyMeasurable
      (Eventually.of_forall fun γ => by
        rw [hK_eq, ← mul_assoc, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos,
          show ((σ : ℂ) + (γ : ℂ) * Complex.I).re = σ by simp, norm_mul]
        exact le_of_eq (by ring))
  have hrect : ∀ T : ℝ, 1 ≤ T →
      (∫ γ in (-T)..T, contourLog χ (2 + (γ : ℂ) * Complex.I) * K (2 + (γ : ℂ) * Complex.I)) =
      (∫ γ in (-T)..T, contourLog χ ((σ : ℂ) + (γ : ℂ) * Complex.I) * K ((σ : ℂ) + (γ : ℂ) * Complex.I)) +
      2 * (Real.pi : ℂ) * (principalFlag χ * ((t : ℂ) * (δ : ℂ))) +
      Complex.I * ((∫ x in σ..2, contourLog χ ((x : ℂ) + (-T : ℂ) * Complex.I) * K ((x : ℂ) + (-T : ℂ) * Complex.I)) -
        (∫ x in σ..2, contourLog χ ((x : ℂ) + (T : ℂ) * Complex.I) * K ((x : ℂ) + (T : ℂ) * Complex.I))) := fun T hT => by
    have hbd := rectBoundaryIntegral_neg_logDeriv_add_pole_mul (a := σ) (b := 2) (c := -T) (d := T)
      (regularizedL χ) K ∅ (principalFlag χ) (by linarith) (by norm_num) (by linarith) (by linarith)
      ((analytic_regularizedL χ).mono (Set.subset_univ _))
      (hK_an.mono fun z hz => lt_of_lt_of_le hσ_pos (Complex.mem_reProdIm.mp hz).1.1)
      (fun z hz => by
        simp only [notMem_empty, iff_false]; intro h0
        have hr := (Complex.mem_reProdIm.mp hz).1
        linarith [regularizedL_zero_line χ grh_all (lt_of_lt_of_le hσ_pos hr.1) h0, hr.1])
      (by simp) (by simp) (regularizedL_ne_zero_at_one χ)
    simp only [sum_empty, sub_zero, hK_at_one] at hbd
    simpa only [contourLog, Complex.ofReal_ofNat, Complex.ofReal_neg] using right_vertical_integral_of_rect hbd
  have hhoriz : ∀ (u : ℝ → ℝ), Tendsto (fun T => |u T|) atTop atTop →
      Tendsto (fun T : ℝ => ∫ x in σ..2, contourLog χ ((x : ℂ) + (u T : ℂ) * Complex.I) * K ((x : ℂ) + (u T : ℂ) * Complex.I))
        atTop (nhds 0) := fun u hu => by
    have hbd_u : ∀ᶠ T in atTop, ∀ x ∈ Set.Icc σ (2 : ℝ),
        ‖contourLog χ ((x : ℂ) + (u T : ℂ) * Complex.I)‖ ≤ (C_G * (1 + L)) * Real.log (2 * (q : ℝ) * (2 + |u T|)) ^ 2 := by
      filter_upwards [hu.eventually_ge_atTop (1 : ℝ)] with T hT x hx
      have hd : 1 / 4 ≤ ‖(x : ℂ) + (u T : ℂ) * Complex.I - 1‖ := by
        have him : ((x : ℂ) + (u T : ℂ) * Complex.I - 1).im = u T := by simp
        calc (1 / 4 : ℝ) ≤ |u T| := by linarith
          _ = |((x : ℂ) + (u T : ℂ) * Complex.I - 1).im| := by rw [him]
          _ ≤ _ := Complex.abs_im_le_norm _
      have h1 := hG_bd q χ L x (u T) hL4.le hx.1 hx.2 hd
      have hl1 := logHeight_ge_one q (u T)
      have hsq : logHeight q (u T) ≤ logHeight q (u T) ^ 2 := by nlinarith
      calc ‖contourLog χ ((x : ℂ) + (u T : ℂ) * Complex.I)‖ ≤ (C_G * (1 + L)) * logHeight q (u T) := by linarith
        _ ≤ (C_G * (1 + L)) * logHeight q (u T) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    have hlim_one : ∀ x0 : ℝ, 2 ≤ x0 → Tendsto (fun T => ∫ x in σ..2, contourLog χ ((x : ℂ) + (u T : ℂ) * Complex.I) *
        kernel x0 (t * δs) ((x : ℂ) + (u T : ℂ) * Complex.I)) atTop (nhds 0) := fun x0 hx0 =>
      tendsto_horizontal_kernel_integral_zero hx0 (by positivity) (by linarith) hq1 (by positivity) (contourLog χ) u hu hbd_u
    have hsub := (hlim_one (t * (1 + δ)) (by nlinarith)).sub (hlim_one t ht)
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [hu.eventually_ge_atTop (1 : ℝ)] with T hT
    have hcont_h : ∀ x0 : ℝ, 0 < x0 → ContinuousOn (fun x : ℝ => contourLog χ ((x : ℂ) + (u T : ℂ) * Complex.I) *
        kernel x0 (t * δs) ((x : ℂ) + (u T : ℂ) * Complex.I)) (Set.uIcc σ 2) := fun x0 hx0 => by
      have hseg : Continuous (fun x : ℝ => (x : ℂ) + (u T : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      have hGc : ContinuousOn (fun x : ℝ => contourLog χ ((x : ℂ) + (u T : ℂ) * Complex.I)) (Set.uIcc σ 2) :=
        (contourLog_continuousOn χ (s := {z : ℂ | 1 / 2 < z.re ∧ z ≠ 1}) (fun _ h => h.1) (fun _ h => h.2)).comp
          hseg.continuousOn fun x hx => by
            rw [Set.uIcc_of_le (by linarith)] at hx
            exact ⟨by simp; linarith [hx.1], fun h => by have := congrArg Complex.im h; simp at this; rw [this, abs_zero] at hT; linarith⟩
      have hKc : ContinuousOn (fun x : ℝ => kernel x0 (t * δs) ((x : ℂ) + (u T : ℂ) * Complex.I)) (Set.uIcc σ 2) := fun x hx => by
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact ((kernel_analytic hx0 (by positivity) _ (by simp; linarith [hx.1])).continuousAt.comp hseg.continuousAt).continuousWithinAt
      exact hGc.mul hKc
    rw [← intervalIntegral.integral_sub (hcont_h (t * (1 + δ)) (by positivity)).intervalIntegrable
      (hcont_h t htpos).intervalIntegrable]
    exact intervalIntegral.integral_congr fun x _ => by dsimp [K]; ring
  have hlim_r := intervalIntegral_tendsto_integral hint_right tendsto_neg_atTop_atBot tendsto_id
  have hlim_l := intervalIntegral_tendsto_integral hint_left tendsto_neg_atTop_atBot tendsto_id
  have hbot := hhoriz (fun T => -T) (by simpa [abs_neg] using tendsto_abs_atTop_atTop)
  have htop := hhoriz id tendsto_abs_atTop_atTop
  have hlim_eq : (∫ γ : ℝ, contourLog χ (2 + (γ : ℂ) * Complex.I) * K (2 + (γ : ℂ) * Complex.I)) =
      (∫ γ : ℝ, contourLog χ ((σ : ℂ) + (γ : ℂ) * Complex.I) * K ((σ : ℂ) + (γ : ℂ) * Complex.I)) +
        2 * (Real.pi : ℂ) * (principalFlag χ * ((t : ℂ) * (δ : ℂ))) := by
    refine tendsto_nhds_unique hlim_r ?_
    have hcomb := ((hlim_l.add (tendsto_const_nhds (x := 2 * (Real.pi : ℂ) * (principalFlag χ * ((t : ℂ) * (δ : ℂ)))))).add
      (((by simpa using hbot : Tendsto (fun T : ℝ => ∫ x in σ..2, contourLog χ ((x : ℂ) + (-T : ℂ) * Complex.I) *
        K ((x : ℂ) + (-T : ℂ) * Complex.I)) atTop (nhds 0)).sub htop).const_mul Complex.I))
    have hcomb' : Tendsto (fun T : ℝ =>
        (∫ γ in (-T)..T, contourLog χ ((σ : ℂ) + (γ : ℂ) * Complex.I) * K ((σ : ℂ) + (γ : ℂ) * Complex.I)) +
          2 * (Real.pi : ℂ) * (principalFlag χ * ((t : ℂ) * (δ : ℂ))) +
          Complex.I * ((∫ x in σ..2, contourLog χ ((x : ℂ) + (-T : ℂ) * Complex.I) * K ((x : ℂ) + (-T : ℂ) * Complex.I)) -
            (∫ x in σ..2, contourLog χ ((x : ℂ) + (T : ℂ) * Complex.I) * K ((x : ℂ) + (T : ℂ) * Complex.I))))
        atTop (nhds ((∫ γ : ℝ, contourLog χ ((σ : ℂ) + (γ : ℂ) * Complex.I) * K ((σ : ℂ) + (γ : ℂ) * Complex.I)) +
          2 * (Real.pi : ℂ) * (principalFlag χ * ((t : ℂ) * (δ : ℂ))))) := by
      simpa using hcomb
    refine hcomb'.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT; exact (hrect T hT).symm
  unfold smoothedDiff
  rw [hsm_right, hlim_eq, smul_add, show (1 / (2 * Real.pi)) • (2 * (Real.pi : ℂ) * (principalFlag χ * ((t : ℂ) * (δ : ℂ)))) =
    principalFlag χ * (t : ℂ) * (δ : ℂ) by
      rw [Complex.real_smul]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'], add_sub_cancel_right]
  exact congrArg ((1 / (2 * Real.pi)) • ·) (integral_congr_ae (Eventually.of_forall fun γ => by dsimp only; rw [hK_eq]))


lemma smoothedDiff_sq_continuousOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X' δ δs : ℝ} (hX' : 100 ≤ X') (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hδs : 0 < δs) (hδs_le : δs ≤ δ) :
    ContinuousOn (fun t : ℝ => ‖smoothedDiff χ δ δs t‖ ^ 2) (Set.Icc X' (2 * X')) := by
  set σ : ℝ := 1 / 2 + 1 / Real.log X'
  let F0 : ℝ → ℂ := fun γ => contourLog χ ((σ : ℂ) + (γ : ℂ) * Complex.I) * kKern δ δs ((σ : ℂ) + (γ : ℂ) * Complex.I)
  have hrep := fun t (ht : 2 ≤ t) => smoothedDiff_eq_left_vertical χ hX' hδ hδ4 hδs hδs_le ht
  have hF0_int : Integrable F0 := (hrep X' (by linarith)).1
  have hσ_pos : 0 < σ := by
    have := lt_of_lt_of_le log_hundred_gt_four (Real.log_le_log (by norm_num) hX'); dsimp [σ]; positivity
  have hcont_c : ContinuousOn (fun t : ℝ => smoothedDiff χ δ δs t) (Set.Icc X' (2 * X')) := fun t0 ht0 => by
    refine ContinuousAt.continuousWithinAt ?_
    have ht0_gt2 : 2 < t0 := by linarith [ht0.1]
    have hEq_nhds : (fun t : ℝ => smoothedDiff χ δ δs t) =ᶠ[nhds t0]
        fun t : ℝ => (1 / (2 * Real.pi)) • ∫ γ : ℝ, ((t : ℂ) ^ ((σ : ℂ) + (γ : ℂ) * Complex.I)) * F0 γ := by
      filter_upwards [Ioi_mem_nhds ht0_gt2] with t ht
      rw [(hrep t ht.le).2]
      exact congrArg ((1 / (2 * Real.pi)) • ·) (integral_congr_ae (Eventually.of_forall fun _ => by dsimp [F0, σ]; ring))
    refine ContinuousAt.congr ?_ hEq_nhds.symm
    have hcont_int : ContinuousAt (fun t : ℝ => ∫ γ : ℝ, ((t : ℂ) ^ ((σ : ℂ) + (γ : ℂ) * Complex.I)) * F0 γ) t0 :=
      continuousAt_of_dominated (bound := fun γ => (t0 + 1) ^ σ * ‖F0 γ‖)
        (by
          filter_upwards [Ioo_mem_nhds (show 0 < t0 by linarith) (show t0 < t0 + 1 by linarith)] with t ht
          have hpc : Continuous (fun γ : ℝ => (t : ℂ) ^ ((σ : ℂ) + (γ : ℂ) * Complex.I)) := by
            rw [show (fun γ : ℝ => (t : ℂ) ^ ((σ : ℂ) + (γ : ℂ) * Complex.I)) =
              fun γ : ℝ => Complex.exp (((Real.log t : ℝ) : ℂ) * ((σ : ℂ) + (γ : ℂ) * Complex.I)) from (funext fun _ => by
                rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne'), Complex.ofReal_log ht.1.le])]
            exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
          exact hpc.aestronglyMeasurable.mul hF0_int.aestronglyMeasurable)
        (by
          filter_upwards [Ioo_mem_nhds (show 0 < t0 by linarith) (show t0 < t0 + 1 by linarith)] with t ht
          filter_upwards with γ
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, show ((σ : ℂ) + (γ : ℂ) * Complex.I).re = σ by simp]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.1.le ht.2.le hσ_pos.le) (norm_nonneg _))
        (hF0_int.norm.const_mul _)
        (Eventually.of_forall fun γ => by
          have heq_t : (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) + (γ : ℂ) * Complex.I)) =ᶠ[nhds t0]
              fun t : ℝ => Complex.exp (((Real.log t : ℝ) : ℂ) * ((σ : ℂ) + (γ : ℂ) * Complex.I)) := by
            filter_upwards [Ioi_mem_nhds (show 0 < t0 by linarith)] with t ht
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le]
          have hpc : ContinuousAt (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) + (γ : ℂ) * Complex.I)) t0 :=
            (Complex.continuous_exp.continuousAt.comp
              ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log (by linarith))).mul continuousAt_const)).congr heq_t.symm
          exact hpc.mul continuousAt_const)
    exact hcont_int.const_smul (1 / (2 * Real.pi) : ℝ)
  exact (continuous_pow 2).continuousOn.comp (continuous_norm.continuousOn.comp hcont_c (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)


lemma half_le_exp_neg_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (Real.exp_pos _) ?_
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  nlinarith only [hsq, lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4), Real.exp_pos (1 / 2 : ℝ)]


lemma integrable_exp_neg_sq_div_two : Integrable (fun v : ℝ => Real.exp (-(v ^ 2) / 2)) := by
  convert integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) using 1; funext v; congr 1; ring

end
end SMA
end KcAAS
