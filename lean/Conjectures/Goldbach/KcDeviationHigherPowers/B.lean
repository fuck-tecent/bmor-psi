import Mathlib
import Main
import Conjectures.Goldbach.SingleNPrimeKthPowerGrh
import Conjectures.Goldbach.KcDeviationMomentInequality
import Conjectures.Goldbach.KcDeviationSquaresCount
import Conjectures.Goldbach.KcDeviationHigherPowers.A


open Finset Real MeasureTheory
open SingleN2sMain
open scoped BigOperators
noncomputable section
namespace KcHP

-- @@ ts_main

lemma ts_main_continuous_VS (X : ℕ) : Continuous (VS X) := by
  unfold VS e; fun_prop

lemma ts_main_VS_mul (X : ℕ) (θ : ℝ) :
    VS X θ * (e θ - 1) = e (((X : ℝ) + 1) * θ) - e θ := by
  induction X with
  | zero => simp [VS]
  | succ m ih =>
    unfold VS at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]
    have h : e (((m + 1 : ℕ) : ℝ) * θ) * e θ = e ((((m + 1 : ℕ) : ℝ) + 1) * θ) := by
      rw [← e_add]; congr 1; ring
    push_cast at h ⊢
    linear_combination h

lemma ts_main_e_neg_mul (θ : ℝ) : e θ * e (-θ) = 1 := by
  rw [← e_add, add_neg_cancel, e_zero]

lemma ts_main_four_sin_sq (θ : ℝ) :
    (((4 * Real.sin (Real.pi * θ) ^ 2 : ℝ)) : ℂ) = 2 - e θ - e (-θ) := by
  have h1 : e θ + e (-θ) = ((2 * Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) := by
    unfold e
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    have hc : Complex.cos (2 * ↑Real.pi * -(θ : ℂ)) = Complex.cos (2 * ↑Real.pi * (θ : ℂ)) := by
      rw [show (2 * (Real.pi : ℂ) * -(θ : ℂ)) = -(2 * (Real.pi : ℂ) * (θ : ℂ)) by ring, Complex.cos_neg]
    have hs : Complex.sin (2 * ↑Real.pi * -(θ : ℂ)) = -Complex.sin (2 * ↑Real.pi * (θ : ℂ)) := by
      rw [show (2 * (Real.pi : ℂ) * -(θ : ℂ)) = -(2 * (Real.pi : ℂ) * (θ : ℂ)) by ring, Complex.sin_neg]
    rw [hc, hs]; ring
  have h2 : 4 * Real.sin (Real.pi * θ) ^ 2 = 2 - 2 * Real.cos (2 * Real.pi * θ) := by
    have := Real.cos_sq_add_sin_sq (Real.pi * θ)
    rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.cos_two_mul]
    linarith
  rw [h2]
  have h3 : e θ + e (-θ) = 2 * ((Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) := by rw [h1]; push_cast; ring
  push_cast at h3 ⊢
  linear_combination h3

lemma ts_main_VS_sq_id (X n : ℕ) (θ : ℝ) (hs : Real.sin (Real.pi * θ) ≠ 0) :
    VS X θ ^ 2 * e (-((n : ℝ) * θ)) =
      ((1 / Real.sin (Real.pi * θ) ^ 2 : ℝ) : ℂ) *
        ((2 * e (((X : ℝ) + 1 - (n : ℝ)) * θ) - e ((2 * (X : ℝ) + 1 - (n : ℝ)) * θ) -
          e ((1 - (n : ℝ)) * θ)) / 4) := by
  set w := e θ with hw
  set u := e (-θ) with hu
  set A := e (((X : ℝ) + 1) * θ) with hA
  set B := e (-((n : ℝ) * θ)) with hB
  have hwu : w * u = 1 := ts_main_e_neg_mul θ
  have hVS : VS X θ * (w - 1) = A - w := ts_main_VS_mul X θ
  have hS4 := ts_main_four_sin_sq θ
  have hM2 : e (((X : ℝ) + 1 - (n : ℝ)) * θ) = A * B := by
    rw [hA, hB, ← e_add]; congr 1; ring
  have hM1 : e ((2 * (X : ℝ) + 1 - (n : ℝ)) * θ) = A * A * B * u := by
    rw [hA, hB, hu, ← e_add, ← e_add, ← e_add]; congr 1; ring
  have hM3 : e ((1 - (n : ℝ)) * θ) = w * B := by
    rw [hw, hB, ← e_add]; congr 1; ring
  rw [hM1, hM2, hM3]
  have key : VS X θ ^ 2 * B * (2 - w - u) = 2 * (A * B) - A * A * B * u - w * B := by
    linear_combination (-B * u * (VS X θ * (w - 1) + (A - w))) * hVS +
      (VS X θ ^ 2 * B * (w - 2) + 2 * A * B - w * B) * hwu
  rw [← hS4] at key
  have hs2 : ((Real.sin (Real.pi * θ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  rw [Complex.ofReal_mul, Complex.ofReal_pow] at key
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
  generalize ((Real.sin (Real.pi * θ) : ℝ) : ℂ) = S at key hs2 ⊢
  field_simp
  push_cast at key
  linear_combination key

lemma ts_main_sin_pos {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 1 / 2) : 0 < Real.sin (Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

lemma ts_main_cos_nonneg {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 1 / 2) : 0 ≤ Real.cos (Real.pi * x) :=
  Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

lemma ts_main_g_deriv {x : ℝ} (hs : Real.sin (Real.pi * x) ≠ 0) :
    HasDerivAt (fun y : ℝ => 1 / Real.sin (Real.pi * y) ^ 2)
      (-(2 * Real.pi * Real.cos (Real.pi * x)) / Real.sin (Real.pi * x) ^ 3) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.sin (Real.pi * y)) (Real.cos (Real.pi * x) * (Real.pi * 1)) x :=
    (Real.hasDerivAt_sin (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
  have h2 := (h1.pow 2)
  have h3 := (hasDerivAt_const x (1 : ℝ)).div h2 (pow_ne_zero 2 hs)
  convert h3 using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma ts_main_e_deriv (M x : ℝ) (hM : M ≠ 0) :
    HasDerivAt (fun y : ℝ => e (M * y) / (((2 * Real.pi * M : ℝ) : ℂ) * Complex.I)) (e (M * x)) x := by
  have hne : (((2 * Real.pi * M : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hM))
      Complex.I_ne_zero
  set c : ℂ := ((2 * Real.pi * M : ℝ) : ℂ) * Complex.I
  have hfun : (fun y : ℝ => e (M * y) / c) = fun y : ℝ => Complex.exp (c * (y : ℂ)) / c := by
    funext y; unfold e; congr 2; dsimp only [c]; push_cast; ring
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) (c * 1) x :=
    ((hasDerivAt_id x).ofReal_comp).const_mul c
  have h2 := (h1.cexp).div_const c
  convert h2 using 1
  unfold e; field_simp [hne]; congr 1; dsimp only [c]; push_cast; ring

lemma ts_main_ibp (M b : ℝ) (hM : M ≠ 0) (hb : 0 < b) (hb2 : b ≤ 1 / 2) :
    ‖∫ θ in b..(1 / 2 : ℝ), ((1 / Real.sin (Real.pi * θ) ^ 2 : ℝ) : ℂ) * e (M * θ)‖ ≤
      1 / (|M| * Real.sin (Real.pi * b) ^ 2) := by
  have hpos : ∀ x ∈ Set.uIcc b (1 / 2 : ℝ), 0 < Real.sin (Real.pi * x) := by
    intro x hx; rw [Set.uIcc_of_le hb2] at hx
    exact ts_main_sin_pos (lt_of_lt_of_le hb hx.1) hx.2
  set c : ℂ := ((2 * Real.pi * M : ℝ) : ℂ) * Complex.I with hc
  have hMpos : 0 < |M| := abs_pos.mpr hM
  have hcnorm : ‖c‖ = 2 * Real.pi * |M| := by
    rw [hc, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos Real.pi_pos]; norm_num
  have hu : ∀ x ∈ Set.uIcc b (1 / 2 : ℝ), HasDerivAt (fun y : ℝ => ((1 / Real.sin (Real.pi * y) ^ 2 : ℝ) : ℂ))
      (((-(2 * Real.pi * Real.cos (Real.pi * x)) / Real.sin (Real.pi * x) ^ 3 : ℝ) : ℂ)) x :=
    fun x hx => (ts_main_g_deriv (hpos x hx).ne').ofReal_comp
  have hv : ∀ x ∈ Set.uIcc b (1 / 2 : ℝ), HasDerivAt (fun y : ℝ => e (M * y) / c) (e (M * x)) x :=
    fun x _ => ts_main_e_deriv M x hM
  have hcont' : ContinuousOn (fun x : ℝ => -(2 * Real.pi * Real.cos (Real.pi * x)) / Real.sin (Real.pi * x) ^ 3)
      (Set.uIcc b (1 / 2 : ℝ)) := by
    have hc1 : Continuous (fun x : ℝ => -(2 * Real.pi * Real.cos (Real.pi * x))) := by fun_prop
    have hc2 : Continuous (fun x : ℝ => Real.sin (Real.pi * x) ^ 3) := by fun_prop
    exact hc1.continuousOn.div hc2.continuousOn fun x hx => pow_ne_zero 3 (hpos x hx).ne'
  have hu' : IntervalIntegrable (fun x : ℝ =>
      (((-(2 * Real.pi * Real.cos (Real.pi * x)) / Real.sin (Real.pi * x) ^ 3 : ℝ) : ℂ))) MeasureTheory.volume b (1 / 2) :=
    (Complex.continuous_ofReal.comp_continuousOn hcont').intervalIntegrable
  have hv' : IntervalIntegrable (fun x : ℝ => e (M * x)) MeasureTheory.volume b (1 / 2) :=
    (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv']
  set g : ℝ → ℝ := fun y => 1 / Real.sin (Real.pi * y) ^ 2 with hg
  have hsb := hpos b Set.left_mem_uIcc
  have hgb : 1 ≤ g b := by
    dsimp only [g]; rw [le_div_iff₀ (by positivity), one_mul]
    have := Real.sin_le_one (Real.pi * b)
    nlinarith
  have hg_half : g (1 / 2) = 1 := by
    dsimp only [g]; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
  have hnv : ∀ x : ℝ, ‖e (M * x) / c‖ = 1 / (2 * Real.pi * |M|) := by
    intro x; rw [norm_div, norm_e, hcnorm]
  -- boundary terms
  have hB1 : ‖((g (1 / 2) : ℝ) : ℂ) * (e (M * (1 / 2)) / c)‖ ≤ g b / (2 * Real.pi * |M|) := by
    rw [norm_mul, hnv, Complex.norm_real, hg_half, norm_one, one_mul]
    exact div_le_div_of_nonneg_right hgb (by positivity)
  have hB2 : ‖((g b : ℝ) : ℂ) * (e (M * b) / c)‖ = g b / (2 * Real.pi * |M|) := by
    rw [norm_mul, hnv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; ring
  -- the remaining integral
  have hI : ‖∫ x in b..(1 / 2 : ℝ), (((-(2 * Real.pi * Real.cos (Real.pi * x)) / Real.sin (Real.pi * x) ^ 3 : ℝ) : ℂ)) *
      (e (M * x) / c)‖ ≤ g b / (2 * Real.pi * |M|) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hb2).trans ?_
    have hcongr : Set.EqOn (fun x : ℝ => ‖(((-(2 * Real.pi * Real.cos (Real.pi * x)) / Real.sin (Real.pi * x) ^ 3 : ℝ) : ℂ)) *
        (e (M * x) / c)‖)
        (fun x : ℝ => (1 / (2 * Real.pi * |M|)) * (-(-(2 * Real.pi * Real.cos (Real.pi * x)) / Real.sin (Real.pi * x) ^ 3)))
        (Set.uIcc b (1 / 2 : ℝ)) := by
      intro x hx
      have hsx := hpos x hx
      have hx' := hx; rw [Set.uIcc_of_le hb2] at hx'
      have hcx := ts_main_cos_nonneg (lt_of_lt_of_le hb hx'.1) hx'.2
      simp only
      rw [norm_mul, hnv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos]
      · ring
      · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) (by positivity)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_neg]
    have hderiv : ∀ x ∈ Set.uIcc b (1 / 2 : ℝ), HasDerivAt g
        (-(2 * Real.pi * Real.cos (Real.pi * x)) / Real.sin (Real.pi * x) ^ 3) x :=
      fun x hx => ts_main_g_deriv (hpos x hx).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont'.intervalIntegrable), hg_half]
    rw [div_eq_mul_one_div (g b), mul_comm (g b)]
    refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have htot : ‖((g (1 / 2) : ℝ) : ℂ) * (e (M * (1 / 2)) / c) - ((g b : ℝ) : ℂ) * (e (M * b) / c) -
      ∫ x in b..(1 / 2 : ℝ), (((-(2 * Real.pi * Real.cos (Real.pi * x)) / Real.sin (Real.pi * x) ^ 3 : ℝ) : ℂ)) *
        (e (M * x) / c)‖ ≤ 3 * (g b / (2 * Real.pi * |M|)) := by
    set P := ((g (1 / 2) : ℝ) : ℂ) * (e (M * (1 / 2)) / c)
    set Qb := ((g b : ℝ) : ℂ) * (e (M * b) / c)
    set I := ∫ x in b..(1 / 2 : ℝ), (((-(2 * Real.pi * Real.cos (Real.pi * x)) / Real.sin (Real.pi * x) ^ 3 : ℝ) : ℂ)) *
        (e (M * x) / c)
    have h1 : ‖P - Qb - I‖ ≤ ‖P - Qb‖ + ‖I‖ := norm_sub_le _ _
    have h2 : ‖P - Qb‖ ≤ ‖P‖ + ‖Qb‖ := norm_sub_le _ _
    rw [hB2] at h2; linarith
  refine htot.trans ?_
  have hgb' : g b = 1 / Real.sin (Real.pi * b) ^ 2 := rfl
  rw [hgb']
  have hpi : (3 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  rw [show 3 * (1 / Real.sin (Real.pi * b) ^ 2 / (2 * Real.pi * |M|)) =
    (3 / (2 * Real.pi)) * (1 / (|M| * Real.sin (Real.pi * b) ^ 2)) by field_simp]
  have h1 : 3 / (2 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h2 : 0 ≤ 1 / (|M| * Real.sin (Real.pi * b) ^ 2) := by positivity
  nlinarith

lemma ts_main_gint (M b : ℝ) (hb : 0 < b) (hb2 : b ≤ 1 / 2) :
    IntervalIntegrable (fun θ : ℝ => ((1 / Real.sin (Real.pi * θ) ^ 2 : ℝ) : ℂ) * e (M * θ))
      MeasureTheory.volume b (1 / 2) := by
  have hpos : ∀ x ∈ Set.uIcc b (1 / 2 : ℝ), 0 < Real.sin (Real.pi * x) := by
    intro x hx; rw [Set.uIcc_of_le hb2] at hx
    exact ts_main_sin_pos (lt_of_lt_of_le hb hx.1) hx.2
  have hc2 : Continuous (fun x : ℝ => Real.sin (Real.pi * x) ^ 2) := by fun_prop
  have hg : ContinuousOn (fun x : ℝ => 1 / Real.sin (Real.pi * x) ^ 2) (Set.uIcc b (1 / 2 : ℝ)) :=
    continuousOn_const.div hc2.continuousOn fun x hx => pow_ne_zero 2 (hpos x hx).ne'
  have hgc := Complex.continuous_ofReal.comp_continuousOn hg
  exact (hgc.mul (continuous_e.comp (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable

lemma ts_main_ibp' (M b X : ℝ) (hX : 0 < X) (hM : X / 5 ≤ |M|) (hb : 0 < b) (hb2 : b ≤ 1 / 2) :
    ‖∫ θ in b..(1 / 2 : ℝ), ((1 / Real.sin (Real.pi * θ) ^ 2 : ℝ) : ℂ) * e (M * θ)‖ ≤
      5 / (X * Real.sin (Real.pi * b) ^ 2) := by
  have hMpos : 0 < |M| := by linarith
  have hM0 : M ≠ 0 := abs_pos.mp hMpos
  refine (ts_main_ibp M b hM0 hb hb2).trans ?_
  have hs := ts_main_sin_pos hb hb2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 < Real.sin (Real.pi * b) ^ 2 := by positivity
  nlinarith

lemma ts_main_tail (X n : ℕ) (hX : 100 ≤ X) (h1 : X ≤ 4 * n) (h2 : 4 * n ≤ 3 * X) (b : ℝ)
    (hb : 0 < b) (hb2 : b ≤ 1 / 2) :
    ‖∫ θ in b..(1 / 2 : ℝ), VS X θ ^ 2 * e (-((n : ℝ) * θ))‖ ≤ 2 / ((X : ℝ) * b ^ 2) := by
  have hpos : ∀ x ∈ Set.uIcc b (1 / 2 : ℝ), 0 < Real.sin (Real.pi * x) := by
    intro x hx; rw [Set.uIcc_of_le hb2] at hx
    exact ts_main_sin_pos (lt_of_lt_of_le hb hx.1) hx.2
  set G : ℝ → ℝ → ℂ := fun M θ => ((1 / Real.sin (Real.pi * θ) ^ 2 : ℝ) : ℂ) * e (M * θ) with hG
  set M1 : ℝ := 2 * (X : ℝ) + 1 - (n : ℝ)
  set M2 : ℝ := (X : ℝ) + 1 - (n : ℝ)
  set M3 : ℝ := 1 - (n : ℝ)
  have hcongr : Set.EqOn (fun θ : ℝ => VS X θ ^ 2 * e (-((n : ℝ) * θ)))
      (fun θ : ℝ => (1 / 2 : ℂ) * G M2 θ - (1 / 4 : ℂ) * G M1 θ - (1 / 4 : ℂ) * G M3 θ)
      (Set.uIcc b (1 / 2 : ℝ)) := by
    intro θ hθ
    simp only [hG]
    rw [ts_main_VS_sq_id X n θ (hpos θ hθ).ne']
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hi : ∀ M : ℝ, IntervalIntegrable (G M) MeasureTheory.volume b (1 / 2) :=
    fun M => ts_main_gint M b hb hb2
  rw [intervalIntegral.integral_sub ((hi M2).const_mul _ |>.sub ((hi M1).const_mul _)) ((hi M3).const_mul _),
    intervalIntegral.integral_sub ((hi M2).const_mul _) ((hi M1).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hXR : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have h1R : (X : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast h1
  have h2R : 4 * (n : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast h2
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hb1 : ‖∫ θ in b..(1 / 2 : ℝ), G M1 θ‖ ≤ 5 / ((X : ℝ) * Real.sin (Real.pi * b) ^ 2) :=
    ts_main_ibp' M1 b X hXpos (by rw [abs_of_pos (by dsimp only [M1]; linarith)]; dsimp only [M1]; linarith) hb hb2
  have hb2' : ‖∫ θ in b..(1 / 2 : ℝ), G M2 θ‖ ≤ 5 / ((X : ℝ) * Real.sin (Real.pi * b) ^ 2) :=
    ts_main_ibp' M2 b X hXpos (by rw [abs_of_pos (by dsimp only [M2]; linarith)]; dsimp only [M2]; linarith) hb hb2
  have hb3 : ‖∫ θ in b..(1 / 2 : ℝ), G M3 θ‖ ≤ 5 / ((X : ℝ) * Real.sin (Real.pi * b) ^ 2) :=
    ts_main_ibp' M3 b X hXpos (by rw [abs_of_neg (by dsimp only [M3]; linarith)]; dsimp only [M3]; linarith) hb hb2
  set B := 5 / ((X : ℝ) * Real.sin (Real.pi * b) ^ 2)
  have htri : ‖(1 / 2 : ℂ) * (∫ θ in b..(1 / 2 : ℝ), G M2 θ) - (1 / 4 : ℂ) * (∫ θ in b..(1 / 2 : ℝ), G M1 θ) -
      (1 / 4 : ℂ) * (∫ θ in b..(1 / 2 : ℝ), G M3 θ)‖ ≤ B := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le ((1 / 2 : ℂ) * (∫ θ in b..(1 / 2 : ℝ), G M2 θ)) ((1 / 4 : ℂ) * (∫ θ in b..(1 / 2 : ℝ), G M1 θ))
    rw [norm_mul, norm_mul] at this
    rw [norm_mul]
    have e2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have e4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [e2, e4] at this; rw [e4]
    nlinarith [norm_nonneg (∫ θ in b..(1 / 2 : ℝ), G M2 θ)]
  refine htri.trans ?_
  -- sin (pi b) ≥ 2 b
  have hs := ts_main_sin_pos hb hb2
  have hsin_ge : 2 * b ≤ Real.sin (Real.pi * b) := by
    have hpi_le : Real.pi * b ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have h1 := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * b) hpi_le
    have h2 : (2 / Real.pi) * (Real.pi * b) = 2 * b := by field_simp
    linarith
  have hsq : 4 * b ^ 2 ≤ Real.sin (Real.pi * b) ^ 2 := by nlinarith
  dsimp only [B]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hsq hXpos.le]

lemma ts_main_VS_neg (X : ℕ) (θ : ℝ) : VS X (-θ) = starRingEnd ℂ (VS X θ) := by
  unfold VS; rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← e_neg]; congr 1; ring

lemma ts_main_tail_left (X n : ℕ) (hX : 100 ≤ X) (h1 : X ≤ 4 * n) (h2 : 4 * n ≤ 3 * X) (a : ℝ)
    (ha : a < 0) (ha2 : -(1 / 2) ≤ a) :
    ‖∫ θ in (-1 / 2 : ℝ)..a, VS X θ ^ 2 * e (-((n : ℝ) * θ))‖ ≤ 2 / ((X : ℝ) * a ^ 2) := by
  have hch := intervalIntegral.integral_comp_neg (f := fun θ : ℝ => VS X θ ^ 2 * e (-((n : ℝ) * θ)))
    (a := -a) (b := 1 / 2)
  rw [neg_neg, show -(1 / 2 : ℝ) = -1 / 2 by ring] at hch
  rw [← hch]
  have hpt : ∀ θ : ℝ, VS X (-θ) ^ 2 * e (-((n : ℝ) * -θ)) =
      starRingEnd ℂ (VS X θ ^ 2 * e (-((n : ℝ) * θ))) := by
    intro θ
    rw [ts_main_VS_neg, map_mul, map_pow, ← e_neg]
    congr 2; ring
  simp_rw [hpt]
  have hle : -a ≤ 1 / 2 := by linarith
  rw [intervalIntegral.integral_of_le hle, integral_conj, Complex.norm_conj,
    ← intervalIntegral.integral_of_le hle]
  have := ts_main_tail X n hX h1 h2 (-a) (by linarith) hle
  rwa [neg_sq] at this

lemma ts_main_if_pos {α : Type*} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

lemma ts_main_if_neg {α : Type*} {c : Prop} [Decidable c] (h : ¬c) {a b : α} :
    (if c then a else b) = b := by simp [h]

lemma ts_main_count (X n : ℕ) (hn2 : 2 ≤ n) (hnX : n ≤ X + 1) :
    ∑ m₁ ∈ Finset.Icc 1 X, ∑ m₂ ∈ Finset.Icc 1 X, (if m₁ + m₂ = n then (1 : ℂ) else 0) =
      ((((n : ℝ) - 1) : ℝ) : ℂ) := by
  have hin : ∀ m₁ ∈ Finset.Icc 1 X, ∑ m₂ ∈ Finset.Icc 1 X, (if m₁ + m₂ = n then (1 : ℂ) else 0) =
      if m₁ < n then 1 else 0 := by
    intro m₁ hm₁
    have hm := Finset.mem_Icc.mp hm₁
    by_cases hlt : m₁ < n
    · rw [ts_main_if_pos hlt]
      have hc : ∀ m₂ ∈ Finset.Icc 1 X, (if m₁ + m₂ = n then (1 : ℂ) else 0) =
          if m₂ = n - m₁ then 1 else 0 := by
        intro m₂ _
        by_cases h : m₂ = n - m₁
        · rw [ts_main_if_pos h, ts_main_if_pos (by omega)]
        · rw [ts_main_if_neg h, ts_main_if_neg (by omega)]
      rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq']
      rw [ts_main_if_pos (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    · rw [ts_main_if_neg hlt]
      refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
      have := (Finset.mem_Icc.mp hm₂).1
      rw [ts_main_if_neg (by omega)]
  rw [Finset.sum_congr rfl hin, Finset.sum_boole]
  have hf : (Finset.Icc 1 X).filter (fun m₁ => m₁ < n) = Finset.Icc 1 (n - 1) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hf, Nat.card_Icc]
  have : n - 1 + 1 - 1 = n - 1 := by omega
  rw [this, Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast; ring

lemma ts_main_full (X n : ℕ) (hn2 : 2 ≤ n) (hnX : n ≤ X + 1) :
    ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), VS X θ ^ 2 * e (-((n : ℝ) * θ)) = ((((n : ℝ) - 1) : ℝ) : ℂ) := by
  have hper : Function.Periodic (fun θ : ℝ => VS X θ ^ 2 * e (-((n : ℝ) * θ))) 1 := fun θ => by
    dsimp only
    have hv1 : VS X (θ + 1) = VS X θ := by
      unfold VS; refine Finset.sum_congr rfl fun m _ => by rw [mul_add, mul_one, ← Int.cast_natCast m, e_periodic]
    have he1 : e (-((n : ℝ) * (θ + 1))) = e (-((n : ℝ) * θ)) := by
      rw [show -((n : ℝ) * (θ + 1)) = -((n : ℝ) * θ) + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, e_periodic]
    rw [hv1, he1]
  have hshift : ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), VS X θ ^ 2 * e (-((n : ℝ) * θ)) =
      ∫ θ in (0 : ℝ)..1, VS X θ ^ 2 * e (-((n : ℝ) * θ)) := by
    have h1 := hper.intervalIntegral_add_eq (-1 / 2) 0
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, zero_add] at h1
    exact h1
  rw [hshift]
  have hexp : ∀ θ : ℝ, VS X θ ^ 2 * e (-((n : ℝ) * θ)) =
      ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
        e (((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * θ) := fun θ => by
    unfold VS; rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [← e_add, ← e_add]; apply congrArg e; push_cast; ring
  have hint_t : ∀ n₁ n₂ : ℕ, IntervalIntegrable
      (fun θ : ℝ => e (((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * θ)) MeasureTheory.volume 0 1 := fun n₁ n₂ =>
    (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  simp_rw [hexp]
  rw [intervalIntegral_sum_finset _ _ 0 1 fun n₁ _ =>
    intervalIntegrable_sum_finset _ _ 0 1 fun n₂ _ => hint_t n₁ n₂]
  rw [← ts_main_count X n hn2 hnX]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [intervalIntegral_sum_finset _ _ 0 1 fun n₂ _ => hint_t n₁ n₂]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  rw [integral_e_int]
  by_cases h : n₁ + n₂ = n
  · rw [ts_main_if_pos (by omega), ts_main_if_pos h]
  · rw [ts_main_if_neg (by omega), ts_main_if_neg h]

lemma ts_main_continuous_MS (X a q c r : ℕ) : Continuous (MS X a q c r) := by
  unfold MS
  refine continuous_const.mul (continuous_sum_finset _ _ fun j _ => ?_)
  exact (continuous_const.mul (((ts_main_continuous_VS X).comp (continuous_id.div_const _)).pow 2)).mul
    (continuous_e.comp (continuous_const.mul (continuous_const.add (continuous_id.div_const _))).neg)

lemma ts_main_GMS_eq_base_of_mem {X a q Q : ℕ} {α : ℝ}
    (h1 : -(1 / ((Q : ℝ) + 1)) ≤ α) (h2 : α < 1 - 1 / ((Q : ℝ) + 1)) :
    GMS X a q Q α = GMSbase X a q Q α := by
  unfold GMS
  have hfl : ⌊α + 1 / ((Q : ℝ) + 1)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  rw [hfl]; simp

/-- Helper: on each Farey arc `t`, `G_M_base` equals `M_arc` on `Set.Ico t.2.2.1 t.2.2.2`. -/
lemma ts_main_GMSbase_eq_on_arc {X a q Q : ℕ} (hQ : 1 ≤ Q) {t : ℕ × ℕ × ℝ × ℝ} (ht : t ∈ fareyArcs Q)
    {α : ℝ} (hα : α ∈ Set.Ico t.2.2.1 t.2.2.2) :
    GMSbase X a q Q α = MS X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ)) := by
  have hp := fareyArcs_props hQ
  -- Because fareyArcs Q is a contiguous chain of strictly increasing intervals (R_i - L_i > 0), the Ico's are pairwise disjoint!
  have hpos_len : ∀ u ∈ fareyArcs Q, u.2.2.1 < u.2.2.2 := fun u hu => by
    have hv := hp.valid u hu
    have hu1 : (0 : ℝ) < (u.2.1 : ℝ) := by exact_mod_cast hv.1
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have h1 : (0 : ℝ) < 1 / (2 * (u.2.1 : ℝ) * (Q : ℝ)) := by positivity
    linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
  have hdisj : (fareyArcs Q).Pairwise (fun u v => u.2.2.2 ≤ v.2.2.1) := by
    have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
        (∀ u ∈ L, u.2.2.1 < u.2.2.2) → L.IsChain (fun u v => u.2.2.2 = v.2.2.1) →
        L.Pairwise (fun u v => u.2.2.2 ≤ v.2.2.1) := by
      intro L
      induction L with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons u us ih =>
        intro hpl hc
        cases us with
        | nil => simp
        | cons v vs =>
          have hrel := List.isChain_cons_cons.mp hc
          have hpw := ih (fun w hw => hpl w (List.mem_cons_of_mem _ hw)) hrel.2
          rw [List.pairwise_cons]
          refine ⟨fun w hw => ?_, hpw⟩
          rcases List.mem_cons.mp hw with rfl | hws
          · exact le_of_eq hrel.1
          · have hvw := (List.pairwise_cons.mp hpw).1 w hws
            have hv := hpl v (List.mem_cons_of_mem _ List.mem_cons_self)
            linarith [hrel.1]
    exact haux (fareyArcs Q) hpos_len hp.chain
  -- General list sum of pairwise-disjoint indicators equals the unique matching term!
  have hsum_single : ∀ (L : List (ℕ × ℕ × ℝ × ℝ)),
      L.Pairwise (fun u v => u.2.2.2 ≤ v.2.2.1) →
      ∀ u ∈ L, α ∈ Set.Ico u.2.2.1 u.2.2.2 →
      (L.map fun v => (Set.Ico v.2.2.1 v.2.2.2).indicator (fun x => MS X a q v.1 v.2.1 (x - (v.1 : ℝ) / (v.2.1 : ℝ))) α).sum =
        MS X a q u.1 u.2.1 (α - (u.1 : ℝ) / (u.2.1 : ℝ)) := by
    intro L
    induction L with
    | nil => intro _ _ hu; simp at hu
    | cons v vs ih =>
      intro hpw u hu hαu
      have hpw_c := List.pairwise_cons.mp hpw
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hu with rfl | huvs
      · rw [Set.indicator_of_mem hαu]
        have htail0 : (vs.map fun w => (Set.Ico w.2.2.1 w.2.2.2).indicator
            (fun x => MS X a q w.1 w.2.1 (x - (w.1 : ℝ) / (w.2.1 : ℝ))) α).sum = 0 := by
          refine List.sum_eq_zero fun z hz => ?_
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
          have hvw := hpw_c.1 w hw
          exact Set.indicator_of_notMem (fun hmem => by linarith [hαu.2, hmem.1]) _
        rw [htail0, add_zero]
      · have hvu := hpw_c.1 u huvs
        rw [Set.indicator_of_notMem (fun hmem => by linarith [hmem.2, hαu.1]), zero_add]
        exact ih hpw_c.2 u huvs hαu
  exact hsum_single (fareyArcs Q) hdisj t ht hα


lemma ts_main_term_le (u n : ℕ) (hu : 1 ≤ u) :
    ‖(((ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum u n‖ ≤
      (ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) := by
  have htot : (0 : ℝ) < (Nat.totient u : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hu
  by_cases hsq : Squarefree u
  · rw [ramanujanSum_squarefree hsq n]
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Nat.abs_cast]
    have hg : Nat.gcd u n ∣ u := Nat.gcd_dvd_left u n
    have hφ : (Nat.totient (Nat.gcd u n) : ℝ) ≤ (Nat.totient u : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hu) (Nat.totient_dvd_of_dvd hg)
    have hμ : |(ArithmeticFunction.moebius (u / Nat.gcd u n) : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := u / Nat.gcd u n)
      exact_mod_cast this
    have h1 : |(ArithmeticFunction.moebius (u / Nat.gcd u n) : ℝ)| * (Nat.totient (Nat.gcd u n) : ℝ) ≤
        (Nat.totient u : ℝ) := by
      nlinarith [abs_nonneg ((ArithmeticFunction.moebius (u / Nat.gcd u n) : ℝ)),
        (Nat.cast_nonneg (Nat.totient (Nat.gcd u n)) : (0 : ℝ) ≤ _)]
    calc (ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 2 *
          (|(ArithmeticFunction.moebius (u / Nat.gcd u n) : ℝ)| * (Nat.totient (Nat.gcd u n) : ℝ))
        ≤ (ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 2 * (Nat.totient u : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp

lemma ts_main_lss_le {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    |localSingSeries q n| ≤ 12 * Real.log (q : ℝ) := by
  unfold localSingSeries
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∑ u ∈ q.divisors,
      ‖(((ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum u n‖ ≤
      ∑ u ∈ q.divisors, (ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) :=
    Finset.sum_le_sum fun u hu => ts_main_term_le u n (Nat.pos_of_mem_divisors hu)
  refine h1.trans ((Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => by positivity).trans
    (sum_mu_sq_div_totient_le hq))
  intro u hu
  exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hu, Nat.divisor_le hu⟩

lemma ts_main_list_norm (L : List (ℕ × ℕ × ℝ × ℝ)) (f : ℕ × ℕ × ℝ × ℝ → ℂ) :
    ‖(L.map f).sum‖ ≤ (L.map fun t => ‖f t‖).sum := by
  induction L with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons]; exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

lemma ts_main_list_mono (L : List (ℕ × ℕ × ℝ × ℝ)) (f g : ℕ × ℕ × ℝ × ℝ → ℝ)
    (hle : ∀ t ∈ L, f t ≤ g t) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hle t List.mem_cons_self, ih fun u hu => hle u (List.mem_cons_of_mem _ hu)]

/-- Tail of one arc: the arc interval in the variable theta contains the window of half-width
1/(2 q r Q) around 0 and lies in [-1/2, 1/2]. -/
lemma ts_main_arc_tail {X n q Q : ℕ} (hX : 100 ≤ X) (h1 : X ≤ 4 * n) (h2 : 4 * n ≤ 3 * X)
    (hq2 : 2 ≤ q) (hQ1 : 1 ≤ Q) {t : ℕ × ℕ × ℝ × ℝ} (ht : t ∈ fareyArcs Q) :
    ‖(∫ θ in ((t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))..((t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)),
        VS X θ ^ 2 * e (-((n : ℝ) * θ))) -
      ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), VS X θ ^ 2 * e (-((n : ℝ) * θ))‖ ≤
      16 * ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 2 / (X : ℝ) := by
  have hp := fareyArcs_props hQ1
  have hv := hp.valid t ht
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hQ1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hr1 : (1 : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hv.1
  have hrpos : (0 : ℝ) < (t.2.1 : ℝ) := by linarith
  set a₁ : ℝ := (t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)
  set b₁ : ℝ := (t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)
  have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have ha₁_lo : -1 / 2 ≤ a₁ := by
    dsimp only [a₁]
    have h1 : (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) := hv.2.2.2.2.2.1
    have h2 : 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hr1, hQ1R]
    rw [le_div_iff₀ hqpos]; nlinarith only [h1, h2, hq2R]
  have ha₁_hi : a₁ ≤ -(1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) := by
    dsimp only [a₁]
    have h1 : 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 := hv.2.2.2.2.1
    rw [div_le_iff₀ hqpos]
    have h2 : -(1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) * (q : ℝ) = -(1 / (2 * (t.2.1 : ℝ) * (Q : ℝ))) := by
      field_simp [hqpos.ne', hrpos.ne', hQpos.ne']
    linarith
  have hb₁_lo : 1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ≤ b₁ := by
    dsimp only [b₁]
    have h1 : 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) := hv.2.2.2.2.2.2.1
    rw [le_div_iff₀ hqpos]
    have h2 : 1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) * (q : ℝ) = 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
      field_simp [hqpos.ne', hrpos.ne', hQpos.ne']
    linarith
  have hb₁_hi : b₁ ≤ 1 / 2 := by
    dsimp only [b₁]
    have h1 : t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) := hv.2.2.2.2.2.2.2.1
    have h2 : 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hr1, hQ1R]
    rw [div_le_iff₀ hqpos]; nlinarith only [h1, h2, hq2R]
  have hcont : Continuous (fun θ : ℝ => VS X θ ^ 2 * e (-((n : ℝ) * θ))) :=
    ((ts_main_continuous_VS X).pow 2).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)
  have hsplit : (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), VS X θ ^ 2 * e (-((n : ℝ) * θ))) =
      (∫ θ in (-1 / 2 : ℝ)..a₁, VS X θ ^ 2 * e (-((n : ℝ) * θ))) +
      (∫ θ in a₁..b₁, VS X θ ^ 2 * e (-((n : ℝ) * θ))) +
      (∫ θ in b₁..(1 / 2 : ℝ), VS X θ ^ 2 * e (-((n : ℝ) * θ))) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  rw [hsplit]
  set δ : ℝ := 1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) with hδ
  have hδpos : 0 < δ := by positivity
  have hL := ts_main_tail_left X n hX h1 h2 a₁ (by linarith) (by linarith)
  have hR := ts_main_tail X n hX h1 h2 b₁ (by linarith) hb₁_hi
  have hL' : 2 / ((X : ℝ) * a₁ ^ 2) ≤ 2 / ((X : ℝ) * δ ^ 2) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    refine mul_le_mul_of_nonneg_left ?_ hXpos.le
    nlinarith
  have hR' : 2 / ((X : ℝ) * b₁ ^ 2) ≤ 2 / ((X : ℝ) * δ ^ 2) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    refine mul_le_mul_of_nonneg_left ?_ hXpos.le
    nlinarith
  have hval : 2 / ((X : ℝ) * δ ^ 2) = 8 * ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 2 / (X : ℝ) := by
    rw [hδ]; field_simp; ring
  set IL := ∫ θ in (-1 / 2 : ℝ)..a₁, VS X θ ^ 2 * e (-((n : ℝ) * θ))
  set IA := ∫ θ in a₁..b₁, VS X θ ^ 2 * e (-((n : ℝ) * θ))
  set IR := ∫ θ in b₁..(1 / 2 : ℝ), VS X θ ^ 2 * e (-((n : ℝ) * θ))
  have heq : IA - (IL + IA + IR) = -IL - IR := by ring
  rw [heq]
  have htri : ‖-IL - IR‖ ≤ ‖IL‖ + ‖IR‖ := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_neg]
  have h16 : 16 * ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 2 / (X : ℝ) =
      8 * ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 2 / (X : ℝ) + 8 * ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 2 / (X : ℝ) := by
    ring
  rw [h16, ← hval]
  linarith

theorem ts_main_core : ∃ C : ℝ, 0 < C ∧ ∀ (X a q Q : ℕ) (k : ℤ) (n : ℕ),
    100 ≤ X → 2 ≤ q → Even q → 1 ≤ Q → q * Q ≤ X →
    (n : ℤ) = (a : ℤ) + (q : ℤ) * k → X ≤ 4 * n → 4 * n ≤ 3 * X →
    ‖(∫ β in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), GMS X a q Q β * e (-((k : ℝ) * β))) -
        ((((n : ℝ) - 1) * Strunc q Q n : ℝ) : ℂ)‖ ≤
      C * Real.log (X : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ 4 / (X : ℝ) := by
  refine ⟨576, by norm_num, ?_⟩
  intro X a q Q k n hX hq2 _hq_even hQ1 hqQX hnZ h4a h4b
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hp := fareyArcs_props hQ1
  have harc_eq : ∀ t ∈ fareyArcs Q,
      ∫ α in t.2.2.1..t.2.2.2, GMS X a q Q α * e (-((k : ℝ) * α)) =
      ∫ α in t.2.2.1..t.2.2.2, MS X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ)) * e (-((k : ℝ) * α)) := by
    intro t ht
    have hv := hp.valid t ht
    have hlt : t.2.2.1 ≤ t.2.2.2 := by
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
        positivity
      linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ α ∂volume, α ≠ t.2.2.2 := by rw [ae_iff]; simp
    filter_upwards [hne] with α hne' hα
    rw [Set.uIoc_of_le hlt] at hα
    have hmem : α ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hα.1.le, lt_of_le_of_ne hα.2 hne'⟩
    rw [ts_main_GMS_eq_base_of_mem (hv.2.2.2.2.2.2.2.2.1.trans hmem.1) (lt_of_lt_of_le hmem.2 hv.2.2.2.2.2.2.2.2.2),
      ts_main_GMSbase_eq_on_arc hQ1 ht hmem]
  have harc_int : ∀ t ∈ fareyArcs Q,
      IntervalIntegrable (fun α => GMS X a q Q α * e (-((k : ℝ) * α))) volume t.2.2.1 t.2.2.2 := by
    intro t ht
    have hv := hp.valid t ht
    have hlt : t.2.2.1 ≤ t.2.2.2 := by
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
        positivity
      linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
    have hcont : IntervalIntegrable (fun α => MS X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ)) * e (-((k : ℝ) * α))) volume t.2.2.1 t.2.2.2 :=
      (((ts_main_continuous_MS X a q t.1 t.2.1).comp (continuous_id.sub continuous_const)).mul
        (continuous_e.comp (continuous_const.mul continuous_id).neg)).intervalIntegrable _ _
    refine hcont.congr_ae ?_
    have hne : ∀ᵐ α ∂volume, α ≠ t.2.2.2 := by rw [ae_iff]; simp
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hne] with α hne' hα
    rw [Set.uIoc_of_le hlt] at hα
    have hmem : α ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hα.1.le, lt_of_le_of_ne hα.2 hne'⟩
    rw [ts_main_GMS_eq_base_of_mem (hv.2.2.2.2.2.2.2.2.1.trans hmem.1) (lt_of_lt_of_le hmem.2 hv.2.2.2.2.2.2.2.2.2),
      ts_main_GMSbase_eq_on_arc hQ1 ht hmem]
  rw [integral_eq_list_sum_of_chain (fun α => GMS X a q Q α * e (-((k : ℝ) * α))) (fareyArcs Q) _ _
    harc_int hp.nonempty hp.head_left hp.last_right hp.chain]
  -- Evaluate each arc integral explicitly:
  -- For (c, r, L, R): = (∑_{j<q} combCoef^2 * e(-n(c+rj)/(qr))) * ∫_{(L-c/r)/q}^{(R-c/r)/q} VS X θ ^ 2 * e(-n θ) dθ!
  let I_full : ℂ := ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), VS X θ ^ 2 * e (-((n : ℝ) * θ))
  let I_arc (t : ℕ × ℕ × ℝ × ℝ) : ℂ :=
    ∫ θ in ((t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))..((t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)),
      VS X θ ^ 2 * e (-((n : ℝ) * θ))
  have harc_eval : ∀ t ∈ fareyArcs Q,
      ∫ α in t.2.2.1..t.2.2.2, GMS X a q Q α * e (-((k : ℝ) * α)) =
      (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
        e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_arc t := by
    intro t ht
    rw [harc_eq t ht]
    have hv := hp.valid t ht
    have hrR : (t.2.1 : ℝ) ≠ 0 := by exact_mod_cast (show t.2.1 ≠ 0 by omega)
    have hrew : ∀ α : ℝ,
        MS X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ)) * e (-((k : ℝ) * α)) =
        ((1 / (q : ℝ) : ℝ) : ℂ) *
          (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) *
          (VS X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
            e (-((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))))) := by
      intro α; unfold MS
      rw [mul_assoc, Finset.sum_mul, mul_assoc, Finset.sum_mul]
      apply congrArg (((1 / (q : ℝ) : ℝ) : ℂ) * ·)
      refine Finset.sum_congr rfl fun j _ => ?_
      have hphase : e (-((a : ℝ) * ((((t.1 + t.2.1 * j : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)) + (α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)))) *
          e (-((k : ℝ) * α)) =
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ))) *
          e (-((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)))) := by
        rw [← e_add, ← e_add]
        have hnR : (n : ℝ) = (a : ℝ) + (q : ℝ) * (k : ℝ) := by exact_mod_cast hnZ
        have harg : -((a : ℝ) * ((((t.1 + t.2.1 * j : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)) + (α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))) + -((k : ℝ) * α) =
            (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)) + -((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)))) +
            ((k * (j : ℤ) : ℤ) : ℝ) := by
          push_cast; rw [hnR]; field_simp [hqpos.ne', hrR]; ring
        rw [harg, e_periodic]
      calc _ = (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) * VS X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
            (e (-((a : ℝ) * ((((t.1 + t.2.1 * j : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)) + (α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)))) * e (-((k : ℝ) * α))) := by ring
        _ = _ := by rw [hphase]; ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul]
    have hsub : ((1 / (q : ℝ) : ℝ) : ℂ) * ∫ α in t.2.2.1..t.2.2.2,
        VS X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
          e (-((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)))) = I_arc t := by
      have hc1 := intervalIntegral.integral_comp_sub_right
        (f := fun β : ℝ => VS X (β / (q : ℝ)) ^ 2 * e (-((n : ℝ) * (β / (q : ℝ)))))
        (a := t.2.2.1) (b := t.2.2.2) ((t.1 : ℝ) / (t.2.1 : ℝ))
      have hc2 := intervalIntegral.integral_comp_div
        (f := fun θ : ℝ => VS X θ ^ 2 * e (-((n : ℝ) * θ)))
        (a := t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) (b := t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) (c := (q : ℝ))
      rw [hc1, hc2 hqpos.ne', Complex.real_smul]
      have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
      rw [← mul_assoc, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, one_div_mul_cancel hqC, one_mul]
    calc ((1 / (q : ℝ) : ℝ) : ℂ) *
            (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
              e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) *
            ∫ α in t.2.2.1..t.2.2.2,
              VS X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
                e (-((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))))
        = (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
              e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) *
            (((1 / (q : ℝ) : ℝ) : ℂ) * ∫ α in t.2.2.1..t.2.2.2,
              VS X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
                e (-((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))))) := by ring
      _ = _ := by rw [hsub]
  -- Bound the tail ‖I_arc t - I_full‖ ≤ 40 * (q * r * Q)^3 / X^2 on EVERY Farey arc!
  have hsum_split :
      ((fareyArcs Q).map fun t => ∫ α in t.2.2.1..t.2.2.2, GMS X a q Q α * e (-((k : ℝ) * α))).sum =
      ((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_full).sum +
      ((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * (I_arc t - I_full)).sum := by
    have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
        (∀ t ∈ L, ∫ α in t.2.2.1..t.2.2.2, GMS X a q Q α * e (-((k : ℝ) * α)) =
          (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_arc t) →
        (L.map fun t => ∫ α in t.2.2.1..t.2.2.2, GMS X a q Q α * e (-((k : ℝ) * α))).sum =
        (L.map fun t => (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_full).sum +
        (L.map fun t => (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * (I_arc t - I_full)).sum := by
      intro L hev
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, hev t List.mem_cons_self]
        rw [ih fun u hu => hev u (List.mem_cons_of_mem _ hu)]; ring
    exact haux (fareyArcs Q) harc_eval
  rw [hsum_split]
  let CR : Finset (ℕ × ℕ) := (Finset.range (Q + 1) ×ˢ Finset.Icc 1 Q).filter (fun p => p.1 < p.2 ∧ Nat.Coprime p.1 p.2)
  have hmain_eq :
      ((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_full).sum =
      (localSingSeries q n : ℂ) *
        (∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
          (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n) * I_full := by
    have hmap : ((fareyArcs Q).map fun t =>
          (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_full) =
        (((fareyArcs Q).map fun t => (t.1, t.2.1)).map fun p =>
          (∑ j ∈ Finset.range q, (((combCoef q p.2 p.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (p.1 + p.2 * j) : ℕ) : ℝ) / ((q * p.2 : ℕ) : ℝ)))) * I_full) := by
      rw [List.map_map]; rfl
    have htoF : ((fareyArcs Q).map fun t => (t.1, t.2.1)).toFinset = CR := by
      ext ⟨c, r⟩
      simp only [List.mem_toFinset, CR, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, hp.mem_cr]
      constructor
      · rintro ⟨hr1, hrQ, hcr, hcop⟩; exact ⟨⟨by omega, ⟨hr1, hrQ⟩⟩, hcr, hcop⟩
      · rintro ⟨⟨_, hr1, hrQ⟩, hcr, hcop⟩; exact ⟨hr1, hrQ, hcr, hcop⟩
    rw [hmap, ← List.sum_toFinset _ hp.nodup_cr, htoF, ← Finset.sum_mul]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.Icc 1 Q) (fun p hp' =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).2)]
    have hinner_r : ∀ r ∈ Finset.Icc 1 Q,
        ∑ p ∈ CR.filter (fun p => p.2 = r), ∑ j ∈ Finset.range q,
          (((combCoef q p.2 p.1 j) ^ 2 : ℝ) : ℂ) * e (-(((n * (p.1 + p.2 * j) : ℕ) : ℝ) / ((q * p.2 : ℕ) : ℝ))) =
        if Nat.Coprime r q then
          (localSingSeries q n : ℂ) * ((((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n)
        else 0 := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrQ : r ≤ Q := (Finset.mem_Icc.mp hr).2
      split_ifs with hcop
      · obtain ⟨q', hcop_q', _, _⟩ := comb_sing_series_factor hq2 hr1 hcop.symm (Nat.coprime_one_left r) n
        -- Actually pick ONE q' independent of c!
        have : NeZero r := ⟨by omega⟩
        have hu_qr : IsUnit (q : ZMod r) := (ZMod.isUnit_iff_coprime q r).mpr hcop.symm
        let q₀' : ℕ := ((hu_qr.unit⁻¹ : (ZMod r)ˣ) : ZMod r).val
        have hcongr_p : ∀ p ∈ CR.filter (fun p => p.2 = r),
            ∑ j ∈ Finset.range q, (((combCoef q p.2 p.1 j) ^ 2 : ℝ) : ℂ) *
              e (-(((n * (p.1 + p.2 * j) : ℕ) : ℝ) / ((q * p.2 : ℕ) : ℝ))) =
            (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) *
              (localSingSeries q n : ℂ) * e (-(((n * (p.1 * q₀') : ℕ) : ℝ) / (r : ℝ))) := by
          intro p hp'
          have hpf := Finset.mem_filter.mp hp'
          have hcr := (Finset.mem_filter.mp hpf.1).2.2
          rw [hpf.2] at hcr ⊢
          obtain ⟨q₁', _, hqq₁, hfac⟩ := comb_sing_series_factor hq2 hr1 hcop.symm hcr n
          rw [hfac]
          have hqeq : e (-(((n * (p.1 * q₁') : ℕ) : ℝ) / (r : ℝ))) = e (-(((n * (p.1 * q₀') : ℕ) : ℝ) / (r : ℝ))) := by
            have hqq₀ : (q * q₀') % r = 1 % r := by
              have hZ : ((q * q₀' : ℕ) : ZMod r) = (1 : ZMod r) := by
                push_cast; dsimp only [q₀']; rw [ZMod.natCast_zmod_val]
                have h1 : ((hu_qr.unit : (ZMod r)ˣ) : ZMod r) * ((hu_qr.unit⁻¹ : (ZMod r)ˣ) : ZMod r) = 1 := Units.mul_inv hu_qr.unit
                rwa [hu_qr.unit_spec] at h1
              have h1 := congrArg ZMod.val hZ
              have hv1 : (1 : ZMod r).val = 1 % r := by rw [← Nat.cast_one, ZMod.val_natCast]
              rw [ZMod.val_natCast, hv1] at h1; exact h1
            have hmod : q₁' % r = q₀' % r := by
              have hZ : (q : ZMod r) * (q₁' : ZMod r) = (q : ZMod r) * (q₀' : ZMod r) := by
                have h1 : ((q * q₁' : ℕ) : ZMod r) = ((q * q₀' : ℕ) : ZMod r) :=
                  (ZMod.natCast_eq_natCast_iff' _ _ r).mpr (hqq₁.trans hqq₀.symm)
                simpa using h1
              have h2 : (q₁' : ZMod r) = (q₀' : ZMod r) := hu_qr.mul_left_cancel hZ
              exact (ZMod.natCast_eq_natCast_iff' _ _ r).mp h2
            have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
            set t : ℤ := ((q₁' / r : ℕ) : ℤ) - ((q₀' / r : ℕ) : ℤ)
            have ht : (q₁' : ℤ) - (q₀' : ℤ) = (r : ℤ) * t := by
              have h1 : (q₁' : ℤ) = ((q₁' % r : ℕ) : ℤ) + (r : ℤ) * ((q₁' / r : ℕ) : ℤ) := by
                exact_mod_cast (Nat.mod_add_div q₁' r).symm
              have h2 : (q₀' : ℤ) = ((q₀' % r : ℕ) : ℤ) + (r : ℤ) * ((q₀' / r : ℕ) : ℤ) := by
                exact_mod_cast (Nat.mod_add_div q₀' r).symm
              dsimp only [t]; rw [h1, h2, hmod]; ring
            set sh : ℤ := -(((n * p.1 : ℕ) : ℤ) * t)
            have harg : -(((n * (p.1 * q₁') : ℕ) : ℝ) / (r : ℝ)) =
                -(((n * (p.1 * q₀') : ℕ) : ℝ) / (r : ℝ)) + (sh : ℝ) := by
              have htR : (q₁' : ℝ) - (q₀' : ℝ) = (r : ℝ) * (t : ℝ) := by exact_mod_cast ht
              dsimp only [sh]
              rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
              field_simp [hrR]
              linear_combination -((n : ℝ) * (p.1 : ℝ)) * htR
            rw [harg, e_periodic]
          rw [hqeq]; ring
        rw [Finset.sum_congr rfl hcongr_p, ← Finset.mul_sum]
        have hsum_e : ∑ p ∈ CR.filter (fun p => p.2 = r), e (-(((n * (p.1 * q₀') : ℕ) : ℝ) / (r : ℝ))) =
            ramanujanSum r n := by
          rw [ramanujanSum_eq_ofReal_re hr1 n, ← Complex.conj_ofReal, ← ramanujanSum_eq_ofReal_re hr1 n]
          unfold ramanujanSum; rw [map_sum]
          have hcop_q₀ : Nat.Coprime q₀' r := by
            refine (ZMod.isUnit_iff_coprime q₀' r).mp ?_
            dsimp only [q₀']; rw [ZMod.natCast_zmod_val]; exact (hu_qr.unit⁻¹).isUnit
          let uq₀ : (ZMod r)ˣ := ZMod.unitOfCoprime q₀' hcop_q₀
          refine Finset.sum_bij (fun p _ => if (p.1 * q₀') % r = 0 then r else (p.1 * q₀') % r)
            (fun p hp' => ?_) (fun a ha b hb hab => ?_) (fun b hb => ?_) (fun p _ => ?_)
          · have hpf := Finset.mem_filter.mp hp'
            have hcr := (Finset.mem_filter.mp hpf.1).2.2
            rw [hpf.2] at hcr
            have hcop_prod : Nat.Coprime (p.1 * q₀') r := hcr.mul_left hcop_q₀
            have hcop_mod : Nat.Coprime ((p.1 * q₀') % r) r := by
              unfold Nat.Coprime
              rw [← Nat.gcd_rec, Nat.gcd_comm]
              exact hcop_prod
            split_ifs with h0
            · rw [h0] at hcop_mod
              have hr_eq : r = 1 := (Nat.coprime_zero_left r).mp hcop_mod
              rw [hr_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, Nat.coprime_one_left 1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Nat.mod_lt _ hr1).le⟩, hcop_mod⟩
          · have haf := Finset.mem_filter.mp ha
            have hbf := Finset.mem_filter.mp hb
            have haI := (Finset.mem_filter.mp haf.1).2.1
            have hbI := (Finset.mem_filter.mp hbf.1).2.1
            rw [haf.2] at haI; rw [hbf.2] at hbI
            have hmod_eq : (a.1 * q₀') % r = (b.1 * q₀') % r := by
              have hlt1 := Nat.mod_lt (a.1 * q₀') hr1
              have hlt2 := Nat.mod_lt (b.1 * q₀') hr1
              split_ifs at hab <;> omega
            have hZ : (a.1 : ZMod r) * (q₀' : ZMod r) = (b.1 : ZMod r) * (q₀' : ZMod r) := by
              have := (ZMod.natCast_eq_natCast_iff' (a.1 * q₀') (b.1 * q₀') r).mpr hmod_eq
              simpa using this
            have ha1 : (a.1 : ZMod r) = (b.1 : ZMod r) :=
              ((ZMod.isUnit_iff_coprime q₀' r).mpr hcop_q₀).mul_right_cancel hZ
            have hval := congrArg ZMod.val ha1
            rw [ZMod.val_natCast_of_lt haI, ZMod.val_natCast_of_lt hbI] at hval
            exact Prod.ext hval (haf.2.trans hbf.2.symm)
          · have hbf := Finset.mem_filter.mp hb
            have hbI := Finset.mem_Icc.mp hbf.1
            let cZ : ZMod r := (b : ZMod r) * (uq₀⁻¹ : (ZMod r)ˣ)
            have hc_cop : Nat.Coprime cZ.val r := by
              refine (ZMod.isUnit_iff_coprime cZ.val r).mp ?_
              rw [ZMod.natCast_zmod_val]; exact ((ZMod.isUnit_iff_coprime b r).mpr hbf.2).mul (uq₀⁻¹).isUnit
            have hclt : cZ.val < r := ZMod.val_lt cZ
            refine ⟨(cZ.val, r), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by omega), hr⟩, hclt, hc_cop⟩, rfl⟩, ?_⟩
            have hprodZ : ((cZ.val * q₀' : ℕ) : ZMod r) = (b : ZMod r) := by
              push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [cZ]
              have hq₀_eq : (q₀' : ZMod r) = (uq₀ : (ZMod r)ˣ) := by simp [uq₀]
              rw [hq₀_eq, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
            have hval := congrArg ZMod.val hprodZ
            rw [ZMod.val_natCast] at hval
            by_cases hbr : b = r
            · subst hbr; rw [ZMod.natCast_self, ZMod.val_zero] at hval; simp [hval]
            · rw [ZMod.val_natCast_of_lt (by omega)] at hval
              rw [hval, ts_main_if_neg (by omega)]
          · rw [← e_neg]
            have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
            set A : ℕ := p.1 * q₀'
            have hdiv : (A : ℝ) = ((A % r : ℕ) : ℝ) + (r : ℝ) * ((A / r : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mod_add_div A r).symm
            split_ifs with h0
            · set sh : ℤ := (n : ℤ) - ((n * (A / r) : ℕ) : ℤ)
              have harg : -(((n * A : ℕ) : ℝ) / (r : ℝ)) =
                  -(((r * n : ℕ) : ℝ) / (r : ℝ)) + (sh : ℝ) := by
                dsimp only [sh]
                rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul n A, hdiv, h0,
                  Nat.cast_zero, zero_add, Nat.cast_mul r n, Nat.cast_mul n (A / r)]
                field_simp [hrR]; ring
              rw [harg, e_periodic]
            · set sh : ℤ := -((n * (A / r) : ℕ) : ℤ)
              have harg : -(((n * A : ℕ) : ℝ) / (r : ℝ)) =
                  -((((A % r) * n : ℕ) : ℝ) / (r : ℝ)) + (sh : ℝ) := by
                dsimp only [sh]
                rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul n A, hdiv, Nat.cast_mul (A % r) n, Nat.cast_mul n (A / r)]
                field_simp [hrR]; ring
              rw [harg, e_periodic]
        rw [hsum_e]; ring
      · refine Finset.sum_eq_zero fun p hp' => Finset.sum_eq_zero fun j _ => ?_
        have hpf := Finset.mem_filter.mp hp'
        have hcr := (Finset.mem_filter.mp hpf.1).2.2
        rw [hpf.2] at hcr ⊢
        rw [combCoef_eq_zero_of_not_coprime hq1 hr1 hcr (fun hc => hcop hc.symm) j, zero_pow two_ne_zero]; simp
    rw [Finset.sum_congr rfl hinner_r, ← Finset.sum_filter, ← Finset.mul_sum]
  -- Bound the real part of the main sum: ≥ localSingSeries q n * (1/2) * (1/10000) * X!
  have hn2 : 2 ≤ n := by omega
  have hnX : n ≤ X + 1 := by omega
  have hI_full : I_full = ((((n : ℝ) - 1) : ℝ) : ℂ) := ts_main_full X n hn2 hnX
  have hmain_val :
      ((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_full).sum =
      ((((n : ℝ) - 1) * Strunc q Q n : ℝ) : ℂ) := by
    rw [hmain_eq, hI_full]
    unfold Strunc
    have hsum : (∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
          (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n) =
        (((∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
          (ArithmeticFunction.moebius r : ℝ) ^ 2 * (ramanujanSum r n).re / (Nat.totient r : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      rw [ramanujanSum_eq_ofReal_re hr1 n]
      simp only [Complex.ofReal_re]
      push_cast; ring
    rw [hsum]
    push_cast; ring
  rw [hmain_val, add_sub_cancel_left]
  set LSS := localSingSeries q n with hLSS
  have hqX : q ≤ X := le_trans (Nat.le_mul_of_pos_right q (by omega)) hqQX
  have hLSS_le : |LSS| ≤ 12 * Real.log (X : ℝ) := by
    refine (ts_main_lss_le hq2 n).trans ?_
    have : Real.log (q : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log hqpos (by exact_mod_cast hqX)
    linarith
  refine (ts_main_list_norm _ _).trans ?_
  have hterm_le : ∀ t ∈ fareyArcs Q,
      ‖(∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
        e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * (I_arc t - I_full)‖ ≤
      |LSS| * (((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) *
          (16 * ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 2 / (X : ℝ))) := by
    intro t ht
    have hv := hp.valid t ht
    have htl := ts_main_arc_tail (n := n) hX h4a h4b hq2 hQ1 ht
    rw [norm_mul]
    by_cases hcop : Nat.Coprime q t.2.1
    · obtain ⟨q', _, _, hfac⟩ := comb_sing_series_factor hq2 hv.1 hcop hv.2.2.2.1 n
      rw [hfac, norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_left htl (by positivity : (0 : ℝ) ≤
        ((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) * |LSS|)
      have hIe : I_arc t - I_full = (∫ θ in ((t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))..((t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)),
          VS X θ ^ 2 * e (-((n : ℝ) * θ))) -
          ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), VS X θ ^ 2 * e (-((n : ℝ) * θ)) := rfl
      rw [hIe]
      linarith
    · have hz : ∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ))) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          rw [combCoef_eq_zero_of_not_coprime hq1 hv.1 hv.2.2.2.1 hcop j, zero_pow two_ne_zero]; simp
      rw [hz, norm_zero, zero_mul]; positivity
  refine (ts_main_list_mono _ _ _ hterm_le).trans ?_
  have hmap : ((fareyArcs Q).map fun t => |LSS| *
        (((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) *
          (16 * ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 2 / (X : ℝ)))) =
      (((fareyArcs Q).map fun t => (t.1, t.2.1)).map fun p => |LSS| *
        (((ArithmeticFunction.moebius p.2 : ℝ) ^ 2 / (Nat.totient p.2 : ℝ) ^ 2) *
          (16 * ((q : ℝ) * (p.2 : ℝ) * (Q : ℝ)) ^ 2 / (X : ℝ)))) := by
    rw [List.map_map]; rfl
  have htoF : ((fareyArcs Q).map fun t => (t.1, t.2.1)).toFinset = CR := by
    ext ⟨c, r⟩
    simp only [List.mem_toFinset, CR, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, hp.mem_cr]
    constructor
    · rintro ⟨hr1, hrQ, hcr, hcop⟩; exact ⟨⟨by omega, ⟨hr1, hrQ⟩⟩, hcr, hcop⟩
    · rintro ⟨⟨_, hr1, hrQ⟩, hcr, hcop⟩; exact ⟨hr1, hrQ, hcr, hcop⟩
  rw [hmap, ← List.sum_toFinset _ hp.nodup_cr, htoF, ← Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.Icc 1 Q) (fun p hp' =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).2)]
  have hinner_r : ∀ r ∈ Finset.Icc 1 Q,
      ∑ p ∈ CR.filter (fun p => p.2 = r),
        (((ArithmeticFunction.moebius p.2 : ℝ) ^ 2 / (Nat.totient p.2 : ℝ) ^ 2) *
          (16 * ((q : ℝ) * (p.2 : ℝ) * (Q : ℝ)) ^ 2 / (X : ℝ))) ≤
      (16 * (q : ℝ) ^ 2 * (Q : ℝ) ^ 3 / (X : ℝ)) *
        (((ArithmeticFunction.moebius r : ℝ) ^ 2) * (r : ℝ) / (Nat.totient r : ℝ)) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrQ : r ≤ Q := (Finset.mem_Icc.mp hr).2
    have hcongr : ∀ p ∈ CR.filter (fun p => p.2 = r),
        (((ArithmeticFunction.moebius p.2 : ℝ) ^ 2 / (Nat.totient p.2 : ℝ) ^ 2) *
          (16 * ((q : ℝ) * (p.2 : ℝ) * (Q : ℝ)) ^ 2 / (X : ℝ))) =
        (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2) *
          (16 * ((q : ℝ) * (r : ℝ) * (Q : ℝ)) ^ 2 / (X : ℝ))) := fun p hp' => by
      rw [(Finset.mem_filter.mp hp').2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : (CR.filter (fun p => p.2 = r)).card = Nat.totient r := by
      rw [Nat.totient_eq_card_coprime]
      refine Finset.card_bij (fun p _ => p.1) (fun p hp' => ?_) (fun a ha b hb hab => ?_) (fun c hc => ?_)
      · have hpf := Finset.mem_filter.mp hp'
        have hpC := (Finset.mem_filter.mp hpf.1).2; rw [hpf.2] at hpC
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpC.1, hpC.2.symm⟩
      · exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      · have hcf := Finset.mem_filter.mp hc
        have hcr := Finset.mem_range.mp hcf.1
        exact ⟨(c, r), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), hr⟩, hcr, hcf.2.symm⟩, rfl⟩, rfl⟩
    rw [hcard]
    have htot_ne : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr1).ne'
    have hr_le_Q : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hrQ
    have heq : (Nat.totient r : ℝ) * (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2) *
        (16 * ((q : ℝ) * (r : ℝ) * (Q : ℝ)) ^ 2 / (X : ℝ))) =
        (16 * (q : ℝ) ^ 2 * (Q : ℝ) ^ 2 * (r : ℝ) / (X : ℝ)) *
          (((ArithmeticFunction.moebius r : ℝ) ^ 2) * (r : ℝ) / (Nat.totient r : ℝ)) := by
      field_simp
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine div_le_div_of_nonneg_right ?_ hXpos.le
    have hnn : 0 ≤ 16 * (q : ℝ) ^ 2 * (Q : ℝ) ^ 2 := by positivity
    calc 16 * (q : ℝ) ^ 2 * (Q : ℝ) ^ 2 * (r : ℝ) ≤ 16 * (q : ℝ) ^ 2 * (Q : ℝ) ^ 2 * (Q : ℝ) :=
          mul_le_mul_of_nonneg_left hr_le_Q hnn
      _ = 16 * (q : ℝ) ^ 2 * (Q : ℝ) ^ 3 := by ring
  have hsum1 := Finset.sum_le_sum hinner_r
  rw [← Finset.mul_sum] at hsum1
  have hsum_r := sum_mu_sq_mul_self_div_totient_le Q
  have hsum2 : ∑ r ∈ Finset.Icc 1 Q,
      ∑ p ∈ CR.filter (fun p => p.2 = r),
        (((ArithmeticFunction.moebius p.2 : ℝ) ^ 2 / (Nat.totient p.2 : ℝ) ^ 2) *
          (16 * ((q : ℝ) * (p.2 : ℝ) * (Q : ℝ)) ^ 2 / (X : ℝ))) ≤
      48 * (q : ℝ) ^ 2 * (Q : ℝ) ^ 4 / (X : ℝ) := by
    refine hsum1.trans ?_
    calc (16 * (q : ℝ) ^ 2 * (Q : ℝ) ^ 3 / (X : ℝ)) *
          ∑ r ∈ Finset.Icc 1 Q, ((ArithmeticFunction.moebius r : ℝ) ^ 2) * (r : ℝ) / (Nat.totient r : ℝ)
        ≤ (16 * (q : ℝ) ^ 2 * (Q : ℝ) ^ 3 / (X : ℝ)) * (3 * (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_r (by positivity)
      _ = 48 * (q : ℝ) ^ 2 * (Q : ℝ) ^ 4 / (X : ℝ) := by ring
  have hS0 : 0 ≤ ∑ r ∈ Finset.Icc 1 Q,
      ∑ p ∈ CR.filter (fun p => p.2 = r),
        (((ArithmeticFunction.moebius p.2 : ℝ) ^ 2 / (Nat.totient p.2 : ℝ) ^ 2) *
          (16 * ((q : ℝ) * (p.2 : ℝ) * (Q : ℝ)) ^ 2 / (X : ℝ))) :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun p _ => by positivity
  have hfin := mul_le_mul hLSS_le hsum2 hS0 (by have := abs_nonneg LSS; linarith)
  calc _ ≤ 12 * Real.log (X : ℝ) * (48 * (q : ℝ) ^ 2 * (Q : ℝ) ^ 4 / (X : ℝ)) := hfin
    _ = 576 * Real.log (X : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ 4 / (X : ℝ) := by ring


/-- Main term of the sharp Farey model, with the arc-truncation tail. -/
theorem gms_main : ∃ C : ℝ, 0 < C ∧ ∀ (X a q Q : ℕ) (k : ℤ) (n : ℕ),
    100 ≤ X → 2 ≤ q → Even q → 1 ≤ Q → q * Q ≤ X →
    (n : ℤ) = (a : ℤ) + (q : ℤ) * k → X ≤ 4 * n → 4 * n ≤ 3 * X →
    ‖(∫ β in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), GMS X a q Q β * e (-((k : ℝ) * β))) -
        ((((n : ℝ) - 1) * Strunc q Q n : ℝ) : ℂ)‖ ≤
      C * Real.log (X : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ 4 / (X : ℝ) := by
  exact ts_main_core

end KcHP
end
