import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace Conjectures.TriangleLogSaving.Mbr04Proof

open scoped Classical BigOperators
open MeasureTheory intervalIntegral

noncomputable section

def ρ (y : ℝ) : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I

def E (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

def K (N y v : ℝ) : ℂ :=
  Complex.Gamma (ρ y) * Complex.Gamma (ρ v) * E ((y + v) * Real.log N) /
    Complex.Gamma (1 + ρ y + ρ v)

def G (T : ℕ) (n : ℕ) (X : Fin n → ℝ) : ℝ :=
  2 * (∑ i : Fin n, ∑ j : Fin n, K ((T : ℝ) ^ 3) (X i) (X j)).re

/-! ### Basic properties of E -/

lemma norm_E (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  unfold E
  push_cast
  rw [mul_add, Complex.exp_add]

lemma E_sub (x y : ℝ) : E (x - y) = E x * starRingEnd ℂ (E y) := by
  unfold E
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma E_neg (x : ℝ) : E (-x) = starRingEnd ℂ (E x) := by
  unfold E
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

lemma E_zero : E 0 = 1 := by
  simp [E]

lemma E_two_pi_mul_int (k : ℤ) : E ((k : ℝ) * (2 * Real.pi)) = 1 := by
  unfold E
  rw [show Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma norm_E_sub_one_le (x : ℝ) : ‖E x - 1‖ ≤ |x| := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => E s) (Complex.I * E t) t := by
    intro t _
    unfold E
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) (Complex.I * 1) t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    simpa [mul_comm] using h1.cexp
  have hcont : Continuous (fun t : ℝ => Complex.I * E t) := by
    unfold E; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 x)
  rw [E_zero] at hftc
  rw [← hftc]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) x, ‖Complex.I * E t‖ ≤ 1 := by
    intro t _
    rw [norm_mul, Complex.norm_I, norm_E, mul_one]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa using hnorm

lemma norm_E_sub_E_le (x y : ℝ) : ‖E x - E y‖ ≤ |x - y| := by
  have h : E x - E y = E y * (E (x - y) - 1) := by
    rw [mul_sub, mul_one, ← E_add, add_sub_cancel]
  rw [h, norm_mul, norm_E, one_mul]
  exact norm_E_sub_one_le (x - y)

/-! ### Part 1: Exact Beta integral representation of K -/

lemma cpow_rho_sub_one {u : ℝ} (hu : 0 < u) (y : ℝ) :
    ((u : ℂ) ^ (ρ y - 1)) = ((1 / Real.sqrt u : ℝ) : ℂ) * E (y * Real.log u) := by
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  rw [Complex.cpow_def_of_ne_zero huC, ← Complex.ofReal_log hu.le]
  unfold ρ E
  have hsplit : (Real.log u : ℂ) * ((1 / 2 : ℂ) + (y : ℂ) * Complex.I - 1) =
      ((-(1 / 2 : ℝ) * Real.log u : ℝ) : ℂ) + Complex.I * ((y * Real.log u : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp]
  congr 1
  rw [show -(1 / 2 : ℝ) * Real.log u = -(Real.log u * (1 / 2 : ℝ)) by ring, Real.exp_neg,
      ← Real.rpow_def_of_pos hu, ← Real.sqrt_eq_rpow, one_div]

lemma K_eq_beta_integral {N : ℝ} (_hN : 0 < N) (y v : ℝ) :
    K N y v = (1 / (1 + ((y + v : ℝ) : ℂ) * Complex.I)) *
      ∫ u in (0 : ℝ)..1,
        ((1 / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
          E (y * (Real.log N + Real.log u)) * E (v * (Real.log N + Real.log (1 - u))) := by
  unfold K
  have hre_y : 0 < (ρ y).re := by simp [ρ]
  have hre_v : 0 < (ρ v).re := by simp [ρ]
  have hre_yv : 0 < (ρ y + ρ v).re := by simp [ρ]
  have hsum_eq : ρ y + ρ v = 1 + ((y + v : ℝ) : ℂ) * Complex.I := by
    unfold ρ; push_cast; ring
  have hne_yv : ρ y + ρ v ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp [ρ] at this
  have hGne : Complex.Gamma (ρ y + ρ v) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre_yv
  have hG1 : Complex.Gamma (1 + ρ y + ρ v) = (ρ y + ρ v) * Complex.Gamma (ρ y + ρ v) := by
    rw [show 1 + ρ y + ρ v = (ρ y + ρ v) + 1 by ring, Complex.Gamma_add_one _ hne_yv]
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral hre_y hre_v
  rw [hG1, hbeta]
  have hcancel : Complex.Gamma (ρ y + ρ v) * Complex.betaIntegral (ρ y) (ρ v) *
      E ((y + v) * Real.log N) / ((ρ y + ρ v) * Complex.Gamma (ρ y + ρ v)) =
      (1 / (ρ y + ρ v)) * (E ((y + v) * Real.log N) * Complex.betaIntegral (ρ y) (ρ v)) := by
    field_simp [hGne, hne_yv]
  rw [hcancel, hsum_eq]
  congr 1
  unfold Complex.betaIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hne01 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 ∧ u ≠ 1 := by
    have h0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
      rw [ae_iff]; simp
    have h1 : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by
      rw [ae_iff]; simp
    exact h0.and h1
  filter_upwards [hne01] with u ⟨hu0, hu1⟩ huI
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at huI
  have hu_pos : 0 < u := huI.1
  have h1u_pos : 0 < 1 - u := lt_of_le_of_ne (sub_nonneg.mpr huI.2) (sub_ne_zero.mpr hu1.symm).symm
  rw [show (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; rfl]
  rw [cpow_rho_sub_one hu_pos y, cpow_rho_sub_one h1u_pos v]
  have hsqrt : (1 / Real.sqrt u : ℝ) * (1 / Real.sqrt (1 - u)) = 1 / Real.sqrt (u * (1 - u)) := by
    rw [Real.sqrt_mul hu_pos.le]; ring
  have hEcomb : E ((y + v) * Real.log N) * E (y * Real.log u) * E (v * Real.log (1 - u)) =
      E (y * (Real.log N + Real.log u)) * E (v * (Real.log N + Real.log (1 - u))) := by
    rw [← E_add, ← E_add, ← E_add]
    congr 1; ring
  calc
    E ((y + v) * Real.log N) *
        ((((1 / Real.sqrt u : ℝ) : ℂ) * E (y * Real.log u)) *
          (((1 / Real.sqrt (1 - u) : ℝ) : ℂ) * E (v * Real.log (1 - u))))
      = (((1 / Real.sqrt u : ℝ) * (1 / Real.sqrt (1 - u)) : ℝ) : ℂ) *
          (E ((y + v) * Real.log N) * E (y * Real.log u) * E (v * Real.log (1 - u))) := by
        push_cast; ring
    _ = ((1 / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
          E (y * (Real.log N + Real.log u)) * E (v * (Real.log N + Real.log (1 - u))) := by
        rw [hsqrt, hEcomb]; ring

/-! ### Part 2: Smooth C^2 cutoff and 2-IBP tail bounds -/

lemma hasDerivAt_ite_le {f g : ℝ → ℝ} {c d : ℝ} (heq : f c = g c)
    (hf : HasDerivAt f d c) (hg : HasDerivAt g d c) :
    HasDerivAt (fun x => if x ≤ c then f x else g x) d c := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf hg ⊢
  rw [Metric.tendsto_nhds] at hf hg ⊢
  intro ε hε
  filter_upwards [hf ε hε, hg ε hε] with t hft hgt
  by_cases ht : t ≤ 0
  · have hle : c + t ≤ c := by linarith
    have hval : (if c + t ≤ c then f (c + t) else g (c + t)) = f (c + t) := ite_eq_left hle
    have hval0 : (if c ≤ c then f c else g c) = f c := ite_eq_left le_rfl
    rw [hval, hval0]
    exact hft
  · have hgt_c : ¬ (c + t ≤ c) := by linarith
    have hval : (if c + t ≤ c then f (c + t) else g (c + t)) = g (c + t) := ite_eq_right hgt_c
    have hval0 : (if c ≤ c then f c else g c) = g c := by rw [ite_eq_left le_rfl, heq]
    rw [hval, hval0]
    exact hgt

def ramp (s : ℝ) : ℝ := 6 * s ^ 5 - 15 * s ^ 4 + 10 * s ^ 3

def ramp1 (s : ℝ) : ℝ := 30 * s ^ 2 * (1 - s) ^ 2

def ramp2 (s : ℝ) : ℝ := 60 * s * (1 - s) * (1 - 2 * s)

lemma hasDerivAt_ramp (s : ℝ) : HasDerivAt ramp (ramp1 s) s := by
  unfold ramp ramp1
  have h1 : HasDerivAt (fun x : ℝ => 6 * x ^ 5 - 15 * x ^ 4 + 10 * x ^ 3)
      (6 * (5 * s ^ 4) - 15 * (4 * s ^ 3) + 10 * (3 * s ^ 2)) s := by
    have p5 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * s ^ 4) s := by simpa using hasDerivAt_pow 5 s
    have p4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * s ^ 3) s := by simpa using hasDerivAt_pow 4 s
    have p3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
    exact ((p5.const_mul 6).sub (p4.const_mul 15)).add (p3.const_mul 10)
  refine h1.congr_deriv ?_
  ring

lemma hasDerivAt_ramp1 (s : ℝ) : HasDerivAt ramp1 (ramp2 s) s := by
  unfold ramp1 ramp2
  have hrew : (fun x : ℝ => 30 * x ^ 2 * (1 - x) ^ 2) =
      fun x : ℝ => 30 * x ^ 4 - 60 * x ^ 3 + 30 * x ^ 2 := by
    ext x; ring
  rw [hrew]
  have h1 : HasDerivAt (fun x : ℝ => 30 * x ^ 4 - 60 * x ^ 3 + 30 * x ^ 2)
      (30 * (4 * s ^ 3) - 60 * (3 * s ^ 2) + 30 * (2 * s ^ 1)) s := by
    have p4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * s ^ 3) s := by simpa using hasDerivAt_pow 4 s
    have p3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
    have p2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s ^ 1) s := by simpa using hasDerivAt_pow 2 s
    exact ((p4.const_mul 30).sub (p3.const_mul 60)).add (p2.const_mul 30)
  refine h1.congr_deriv ?_
  ring

lemma ramp_symm (s : ℝ) : ramp (1 - s) = 1 - ramp s := by
  unfold ramp; ring

lemma ramp_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ ramp s ∧ ramp s ≤ 1 ∧ |ramp1 s| ≤ 2 ∧ |ramp2 s| ≤ 60 := by
  have h1 : 0 ≤ ramp s := by
    unfold ramp
    have hfac : 6 * s ^ 5 - 15 * s ^ 4 + 10 * s ^ 3 = s ^ 3 * (6 * (s - 1) ^ 2 + 3 * (1 - s) + 1) := by
      ring
    rw [hfac]
    have h1a : 0 ≤ s ^ 3 := pow_nonneg hs0 3
    have h1b : 0 ≤ 6 * (s - 1) ^ 2 + 3 * (1 - s) + 1 := by nlinarith
    exact mul_nonneg h1a h1b
  have h2 : ramp s ≤ 1 := by
    have hs' : 0 ≤ ramp (1 - s) := by
      unfold ramp
      have hfac : 6 * (1 - s) ^ 5 - 15 * (1 - s) ^ 4 + 10 * (1 - s) ^ 3 =
          (1 - s) ^ 3 * (6 * s ^ 2 + 3 * s + 1) := by ring
      rw [hfac]
      exact mul_nonneg (pow_nonneg (by linarith) 3) (by nlinarith)
    rw [ramp_symm] at hs'
    linarith
  have h3 : |ramp1 s| ≤ 2 := by
    unfold ramp1
    have hnn : 0 ≤ 30 * s ^ 2 * (1 - s) ^ 2 := by positivity
    rw [abs_of_nonneg hnn]
    have hprod : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    have hsq : (s * (1 - s)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg hs0 (show 0 ≤ 1 - s by linarith)]
    nlinarith [show 30 * s ^ 2 * (1 - s) ^ 2 = 30 * (s * (1 - s)) ^ 2 by ring]
  have h4 : |ramp2 s| ≤ 60 := by
    unfold ramp2
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 60),
        abs_of_nonneg hs0, abs_of_nonneg (by linarith : 0 ≤ 1 - s)]
    have h12 : |1 - 2 * s| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hprod : s * (1 - s) ≤ 1 := by nlinarith
    have hnn : 0 ≤ s * (1 - s) := mul_nonneg hs0 (by linarith)
    nlinarith
  exact ⟨h1, h2, h3, h4⟩

def χL (u : ℝ) : ℝ :=
  if u ≤ 1 / 8 then 0 else if u ≤ 1 / 4 then ramp (8 * u - 1) else 1

def χL1 (u : ℝ) : ℝ :=
  if u ≤ 1 / 8 then 0 else if u ≤ 1 / 4 then 8 * ramp1 (8 * u - 1) else 0

def χL2 (u : ℝ) : ℝ :=
  if u ≤ 1 / 8 then 0 else if u ≤ 1 / 4 then 64 * ramp2 (8 * u - 1) else 0

def χ (u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then χL u else χL (1 - u)

lemma χ_symm (u : ℝ) : χ (1 - u) = χ u := by
  unfold χ
  by_cases h1 : u < 1 / 2
  · rw [ite_eq_right (by linarith : ¬ (1 - u ≤ 1 / 2)), ite_eq_left h1.le, sub_sub_cancel]
  · by_cases h2 : u = 1 / 2
    · subst h2; norm_num
    · have hgt : 1 / 2 < u := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      rw [ite_eq_left (by linarith : 1 - u ≤ 1 / 2), ite_eq_right (not_le.mpr hgt)]

lemma χ_eq_χL_of_le_half {u : ℝ} (hu : u ≤ 1 / 2) : χ u = χL u := ite_eq_left hu

lemma χ_eq_one_of_Icc {u : ℝ} (h1 : 1 / 4 ≤ u) (h2 : u ≤ 3 / 4) : χ u = 1 := by
  unfold χ χL
  by_cases hu : u ≤ 1 / 2
  · rw [ite_eq_left hu, ite_eq_right (by linarith : ¬ (u ≤ 1 / 8))]
    by_cases hq : u ≤ 1 / 4
    · have heq : u = 1 / 4 := le_antisymm hq h1
      subst heq; norm_num [ramp]
    · rw [ite_eq_right hq]
  · rw [ite_eq_right hu, ite_eq_right (by linarith : ¬ (1 - u ≤ 1 / 8))]
    by_cases hq : 1 - u ≤ 1 / 4
    · have heq : u = 3 / 4 := by linarith
      subst heq; norm_num [ramp]
    · rw [ite_eq_right hq]

lemma χ_eq_zero_of_le_eighth {u : ℝ} (hu : u ≤ 1 / 8) : χ u = 0 := by
  unfold χ χL
  rw [ite_eq_left (by linarith : u ≤ 1 / 2), ite_eq_left hu]

lemma χ_eq_zero_of_ge_seven_eighths {u : ℝ} (hu : 7 / 8 ≤ u) : χ u = 0 := by
  rw [← χ_symm]
  exact χ_eq_zero_of_le_eighth (by linarith)

lemma χ_bounds (u : ℝ) : 0 ≤ χ u ∧ χ u ≤ 1 := by
  have hL : ∀ x : ℝ, 0 ≤ χL x ∧ χL x ≤ 1 := by
    intro x
    unfold χL
    split_ifs with h1 h2
    · norm_num
    · have hb := ramp_bounds (by linarith : 0 ≤ 8 * x - 1) (by linarith : 8 * x - 1 ≤ 1)
      exact ⟨hb.1, hb.2.1⟩
    · norm_num
  unfold χ
  split_ifs
  · exact hL u
  · exact hL (1 - u)

lemma hasDerivAt_χL (u : ℝ) : HasDerivAt χL (χL1 u) u := by
  have hmid : ∀ x : ℝ, HasDerivAt (fun t => ramp (8 * t - 1)) (8 * ramp1 (8 * x - 1)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => 8 * t - 1) 8 x :=
      (((hasDerivAt_id' x).const_mul 8).sub_const 1).congr_deriv (by ring)
    have h1 : HasDerivAt (fun t : ℝ => 6 * (8 * t - 1) ^ 5 - 15 * (8 * t - 1) ^ 4 + 10 * (8 * t - 1) ^ 3)
        (6 * (5 * (8 * x - 1) ^ 4 * 8) - 15 * (4 * (8 * x - 1) ^ 3 * 8) + 10 * (3 * (8 * x - 1) ^ 2 * 8)) x :=
      (((hlin.pow 5).const_mul 6).sub ((hlin.pow 4).const_mul 15)).add ((hlin.pow 3).const_mul 10)
    exact h1.congr_deriv (by unfold ramp1; ring)
  by_cases h1 : u < 1 / 8
  · have hev : χL =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds h1] with x hx
      dsimp only [χL]; exact ite_eq_left hx.le
    rw [show χL1 u = 0 by dsimp only [χL1]; exact ite_eq_left h1.le]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h1e : u = 1 / 8
    · subst h1e
      have hev : χL =ᶠ[nhds (1 / 8 : ℝ)] fun x => if x ≤ 1 / 8 then 0 else ramp (8 * x - 1) := by
        filter_upwards [eventually_lt_nhds (by norm_num : (1 / 8 : ℝ) < 1 / 4)] with x hx
        dsimp only [χL]
        by_cases hx8 : x ≤ 1 / 8
        · rw [ite_eq_left hx8, ite_eq_left hx8]
        · rw [ite_eq_right hx8, ite_eq_right hx8, ite_eq_left hx.le]
      rw [show χL1 (1 / 8) = 0 by dsimp only [χL1]; exact ite_eq_left le_rfl]
      refine (hasDerivAt_ite_le (by norm_num [ramp]) (hasDerivAt_const _ 0) ?_).congr_of_eventuallyEq hev
      exact (hmid (1 / 8)).congr_deriv (by norm_num [ramp1])
    · by_cases h2 : u < 1 / 4
      · have hgt : 1 / 8 < u := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1e)
        have hev : χL =ᶠ[nhds u] fun x => ramp (8 * x - 1) := by
          filter_upwards [eventually_gt_nhds hgt, eventually_lt_nhds h2] with x hx1 hx2
          dsimp only [χL]; rw [ite_eq_right (not_le.mpr hx1), ite_eq_left hx2.le]
        rw [show χL1 u = 8 * ramp1 (8 * u - 1) by
          dsimp only [χL1]; rw [ite_eq_right (not_le.mpr hgt), ite_eq_left h2.le]]
        exact (hmid u).congr_of_eventuallyEq hev
      · by_cases h2e : u = 1 / 4
        · subst h2e
          have hev : χL =ᶠ[nhds (1 / 4 : ℝ)] fun x => if x ≤ 1 / 4 then ramp (8 * x - 1) else 1 := by
            filter_upwards [eventually_gt_nhds (by norm_num : (1 / 8 : ℝ) < 1 / 4)] with x hx
            dsimp only [χL]; rw [ite_eq_right (not_le.mpr hx)]
          rw [show χL1 (1 / 4) = 0 by
            dsimp only [χL1]; rw [ite_eq_right (by norm_num), ite_eq_left le_rfl]; norm_num [ramp1]]
          refine (hasDerivAt_ite_le (by norm_num [ramp]) ?_ (hasDerivAt_const _ 1)).congr_of_eventuallyEq hev
          exact (hmid (1 / 4)).congr_deriv (by norm_num [ramp1])
        · have hgt : 1 / 4 < u := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h2e)
          have hev : χL =ᶠ[nhds u] fun _ => (1 : ℝ) := by
            filter_upwards [eventually_gt_nhds hgt] with x hx
            dsimp only [χL]; rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hx)]
          rw [show χL1 u = 0 by
            dsimp only [χL1]; rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt)]]
          exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev

lemma hasDerivAt_χL1 (u : ℝ) : HasDerivAt χL1 (χL2 u) u := by
  have hmid : ∀ x : ℝ, HasDerivAt (fun t => 8 * ramp1 (8 * t - 1)) (64 * ramp2 (8 * x - 1)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => 8 * t - 1) 8 x :=
      (((hasDerivAt_id' x).const_mul 8).sub_const 1).congr_deriv (by ring)
    have hrew : (fun t : ℝ => 8 * ramp1 (8 * t - 1)) =
        fun t : ℝ => 240 * (8 * t - 1) ^ 4 - 480 * (8 * t - 1) ^ 3 + 240 * (8 * t - 1) ^ 2 := by
      ext t; unfold ramp1; ring
    rw [hrew]
    have h1 : HasDerivAt (fun t : ℝ => 240 * (8 * t - 1) ^ 4 - 480 * (8 * t - 1) ^ 3 + 240 * (8 * t - 1) ^ 2)
        (240 * (4 * (8 * x - 1) ^ 3 * 8) - 480 * (3 * (8 * x - 1) ^ 2 * 8) + 240 * (2 * (8 * x - 1) ^ 1 * 8)) x :=
      (((hlin.pow 4).const_mul 240).sub ((hlin.pow 3).const_mul 480)).add ((hlin.pow 2).const_mul 240)
    exact h1.congr_deriv (by unfold ramp2; ring)
  by_cases h1 : u < 1 / 8
  · have hev : χL1 =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds h1] with x hx
      dsimp only [χL1]; exact ite_eq_left hx.le
    rw [show χL2 u = 0 by dsimp only [χL2]; exact ite_eq_left h1.le]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h1e : u = 1 / 8
    · subst h1e
      have hev : χL1 =ᶠ[nhds (1 / 8 : ℝ)] fun x => if x ≤ 1 / 8 then 0 else 8 * ramp1 (8 * x - 1) := by
        filter_upwards [eventually_lt_nhds (by norm_num : (1 / 8 : ℝ) < 1 / 4)] with x hx
        dsimp only [χL1]
        by_cases hx8 : x ≤ 1 / 8
        · rw [ite_eq_left hx8, ite_eq_left hx8]
        · rw [ite_eq_right hx8, ite_eq_right hx8, ite_eq_left hx.le]
      rw [show χL2 (1 / 8) = 0 by dsimp only [χL2]; exact ite_eq_left le_rfl]
      refine (hasDerivAt_ite_le (by norm_num [ramp1]) (hasDerivAt_const _ 0) ?_).congr_of_eventuallyEq hev
      exact (hmid (1 / 8)).congr_deriv (by norm_num [ramp2])
    · by_cases h2 : u < 1 / 4
      · have hgt : 1 / 8 < u := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1e)
        have hev : χL1 =ᶠ[nhds u] fun x => 8 * ramp1 (8 * x - 1) := by
          filter_upwards [eventually_gt_nhds hgt, eventually_lt_nhds h2] with x hx1 hx2
          dsimp only [χL1]; rw [ite_eq_right (not_le.mpr hx1), ite_eq_left hx2.le]
        rw [show χL2 u = 64 * ramp2 (8 * u - 1) by
          dsimp only [χL2]; rw [ite_eq_right (not_le.mpr hgt), ite_eq_left h2.le]]
        exact (hmid u).congr_of_eventuallyEq hev
      · by_cases h2e : u = 1 / 4
        · subst h2e
          have hev : χL1 =ᶠ[nhds (1 / 4 : ℝ)] fun x => if x ≤ 1 / 4 then 8 * ramp1 (8 * x - 1) else 0 := by
            filter_upwards [eventually_gt_nhds (by norm_num : (1 / 8 : ℝ) < 1 / 4)] with x hx
            dsimp only [χL1]; rw [ite_eq_right (not_le.mpr hx)]
          rw [show χL2 (1 / 4) = 0 by
            dsimp only [χL2]; rw [ite_eq_right (by norm_num), ite_eq_left le_rfl]; norm_num [ramp2]]
          refine (hasDerivAt_ite_le (by norm_num [ramp1]) ?_ (hasDerivAt_const _ 0)).congr_of_eventuallyEq hev
          exact (hmid (1 / 4)).congr_deriv (by norm_num [ramp2])
        · have hgt : 1 / 4 < u := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h2e)
          have hev : χL1 =ᶠ[nhds u] fun _ => (0 : ℝ) := by
            filter_upwards [eventually_gt_nhds hgt] with x hx
            dsimp only [χL1]; rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hx)]
          rw [show χL2 u = 0 by
            dsimp only [χL2]; rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt)]]
          exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

lemma continuous_χL : Continuous χL := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_χL u).continuousAt
lemma continuous_χL1 : Continuous χL1 := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_χL1 u).continuousAt

lemma continuous_χL2 : Continuous χL2 := by
  have h1 : Continuous (fun u : ℝ => if u ≤ 1 / 4 then 64 * ramp2 (8 * u - 1) else 0) :=
    Continuous.if_le (by unfold ramp2; fun_prop) continuous_const continuous_id continuous_const
      (fun u hu => by subst hu; norm_num [ramp2])
  have h2 : Continuous (fun u : ℝ => if u ≤ 1 / 8 then 0 else if u ≤ 1 / 4 then 64 * ramp2 (8 * u - 1) else 0) :=
    Continuous.if_le continuous_const h1 continuous_id continuous_const
      (fun u hu => by subst hu; norm_num [ramp2])
  exact h2

lemma continuous_χ : Continuous χ := by
  unfold χ
  exact Continuous.if_le continuous_χL (continuous_χL.comp (continuous_const.sub continuous_id))
    continuous_id continuous_const (fun u hu => by subst hu; norm_num)

lemma χL_deriv_bounds (u : ℝ) : |1 - χL u| ≤ 1 ∧ |χL1 u| ≤ 16 ∧ |χL2 u| ≤ 4000 := by
  have hb0 : 0 ≤ χL u ∧ χL u ≤ 1 := by
    unfold χL
    split_ifs with h1 h2
    · norm_num
    · have hb := ramp_bounds (by linarith : 0 ≤ 8 * u - 1) (by linarith : 8 * u - 1 ≤ 1)
      exact ⟨hb.1, hb.2.1⟩
    · norm_num
  refine ⟨by rw [abs_le]; constructor <;> linarith, ?_, ?_⟩
  · unfold χL1
    split_ifs with h1 h2
    · norm_num
    · have hb := ramp_bounds (by linarith : 0 ≤ 8 * u - 1) (by linarith : 8 * u - 1 ≤ 1)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
      linarith [hb.2.2.1]
    · norm_num
  · unfold χL2
    split_ifs with h1 h2
    · norm_num
    · have hb := ramp_bounds (by linarith : 0 ≤ 8 * u - 1) (by linarith : 8 * u - 1 ≤ 1)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)]
      linarith [hb.2.2.2]
    · norm_num

/-! ### Auxiliary functions for 2-IBP on [0, 1/4] -/

def aFn (u : ℝ) : ℝ := (1 - χL u) * Real.sqrt (1 - u)

def aFn1 (u : ℝ) : ℝ :=
  -χL1 u * Real.sqrt (1 - u) - (1 - χL u) / (2 * Real.sqrt (1 - u))

def aFn2 (u : ℝ) : ℝ :=
  -χL2 u * Real.sqrt (1 - u) + χL1 u / Real.sqrt (1 - u) -
    (1 - χL u) / (4 * (1 - u) * Real.sqrt (1 - u))

def c1Fn (u : ℝ) : ℝ := (1 - u) * (aFn u / 2 + u * aFn1 u)

def c1Fn1 (u : ℝ) : ℝ := -(aFn u / 2 + u * aFn1 u) + (1 - u) * (3 / 2 * aFn1 u + u * aFn2 u)

def c2Fn (u : ℝ) : ℝ := (1 - u) * u * aFn u

def c2Fn1 (u : ℝ) : ℝ := (1 - 2 * u) * aFn u + (1 - u) * u * aFn1 u

def d1Fn (u : ℝ) : ℝ := c1Fn u / 2 + u * c1Fn1 u

def d2Fn (u : ℝ) : ℝ := 2 * u * c1Fn u + c2Fn u / 2 + u * c2Fn1 u

def d3Fn (u : ℝ) : ℝ := 3 * u * c2Fn u

def QFn (y v u : ℝ) : ℝ := y * (1 - u) - v * u

def h2Fn (y v u : ℝ) : ℝ :=
  d1Fn u / QFn y v u ^ 2 + (y + v) * d2Fn u / QFn y v u ^ 3 +
    (y + v) ^ 2 * d3Fn u / QFn y v u ^ 4

lemma hasDerivAt_sqrt_one_sub {u : ℝ} (hu : u < 1) :
    HasDerivAt (fun t => Real.sqrt (1 - t)) (-1 / (2 * Real.sqrt (1 - u))) u := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
  have h2 := h1.sqrt (show 1 - u ≠ 0 by linarith)
  refine h2.congr_deriv ?_; ring

lemma hasDerivAt_aFn {u : ℝ} (hu : u < 1) : HasDerivAt aFn (aFn1 u) u := by
  unfold aFn aFn1
  have h1 : HasDerivAt (fun t => 1 - χL t) (-χL1 u) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_χL u)).congr_deriv (by ring)
  have h2 := h1.mul (hasDerivAt_sqrt_one_sub hu)
  refine h2.congr_deriv ?_; ring

lemma hasDerivAt_aFn1 {u : ℝ} (hu : u < 1) : HasDerivAt aFn1 (aFn2 u) u := by
  unfold aFn1 aFn2
  have hs_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hA : HasDerivAt (fun t => -χL1 t * Real.sqrt (1 - t))
      (-χL2 u * Real.sqrt (1 - u) + (-χL1 u) * (-1 / (2 * Real.sqrt (1 - u)))) u :=
    (hasDerivAt_χL1 u).neg.mul (hasDerivAt_sqrt_one_sub hu)
  have hB1 : HasDerivAt (fun t => 1 - χL t) (-χL1 u) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_χL u)).congr_deriv (by ring)
  have hB2 : HasDerivAt (fun t => 2 * Real.sqrt (1 - t))
      (2 * (-1 / (2 * Real.sqrt (1 - u)))) u :=
    (hasDerivAt_sqrt_one_sub hu).const_mul 2
  have hB := hB1.div hB2 (by positivity)
  have hsub := hA.sub hB
  refine hsub.congr_deriv ?_
  have hs_ne : Real.sqrt (1 - u) ≠ 0 := hs_pos.ne'
  have h1u_ne : 1 - u ≠ 0 := by linarith
  field_simp [hs_ne, h1u_ne]
  rw [hsq]
  ring

lemma hasDerivAt_c1Fn {u : ℝ} (hu : u < 1) : HasDerivAt c1Fn (c1Fn1 u) u := by
  unfold c1Fn c1Fn1
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t => aFn t / 2 + t * aFn1 t)
      (aFn1 u / 2 + (1 * aFn1 u + u * aFn2 u)) u :=
    ((hasDerivAt_aFn hu).div_const 2).add ((hasDerivAt_id u).mul (hasDerivAt_aFn1 hu))
  refine (h1.mul h2).congr_deriv ?_; ring

lemma hasDerivAt_c2Fn {u : ℝ} (hu : u < 1) : HasDerivAt c2Fn (c2Fn1 u) u := by
  unfold c2Fn c2Fn1
  have h1 : HasDerivAt (fun t : ℝ => (1 - t) * t) (1 - 2 * u) u := by
    have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
    refine (ha.mul (hasDerivAt_id u)).congr_deriv ?_
    simp only [id_eq]; ring
  refine (h1.mul (hasDerivAt_aFn hu)).congr_deriv ?_; ring

lemma aFn_at_quarter : aFn (1 / 4) = 0 ∧ aFn1 (1 / 4) = 0 ∧ c1Fn (1 / 4) = 0 ∧ c2Fn (1 / 4) = 0 := by
  have h0 : χL (1 / 4) = 1 := by norm_num [χL, ramp]
  have h1 : χL1 (1 / 4) = 0 := by norm_num [χL1, ramp1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold aFn; rw [h0]; ring
  · unfold aFn1; rw [h0, h1]; ring
  · unfold c1Fn aFn aFn1; rw [h0, h1]; ring
  · unfold c2Fn aFn; rw [h0]; ring

lemma dFn_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    |aFn u| ≤ 1 ∧ |c1Fn u| ≤ 5 ∧ |c2Fn u| ≤ 1 ∧
    |d1Fn u| ≤ 300 ∧ |d2Fn u| ≤ 5 ∧ |d3Fn u| ≤ 1 := by
  have hχ := χL_deriv_bounds u
  have hs_le : Real.sqrt (1 - u) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hs_ge : 1 / 2 ≤ Real.sqrt (1 - u) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hs_pos : 0 < Real.sqrt (1 - u) := by linarith
  have ha : |aFn u| ≤ 1 := by
    unfold aFn
    rw [abs_mul, abs_of_pos hs_pos]
    nlinarith [hχ.1]
  have ha1 : |aFn1 u| ≤ 17 := by
    unfold aFn1
    have t1 : |-χL1 u * Real.sqrt (1 - u)| ≤ 16 := by
      rw [abs_mul, abs_neg, abs_of_pos hs_pos]; nlinarith [hχ.2.1]
    have t2 : |(1 - χL u) / (2 * Real.sqrt (1 - u))| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (1 - u)), div_le_iff₀ (by positivity)]
      linarith [hχ.1]
    linarith [abs_sub (-χL1 u * Real.sqrt (1 - u)) ((1 - χL u) / (2 * Real.sqrt (1 - u)))]
  have ha2 : |aFn2 u| ≤ 4040 := by
    unfold aFn2
    have t1 : |-χL2 u * Real.sqrt (1 - u)| ≤ 4000 := by
      rw [abs_mul, abs_neg, abs_of_pos hs_pos]; nlinarith [hχ.2.2]
    have t2 : |χL1 u / Real.sqrt (1 - u)| ≤ 32 := by
      rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]; linarith [hχ.2.1]
    have h1u_pos : 0 < 1 - u := by linarith
    have t3 : |(1 - χL u) / (4 * (1 - u) * Real.sqrt (1 - u))| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * (1 - u) * Real.sqrt (1 - u)),
          div_le_iff₀ (by positivity)]
      nlinarith [hχ.1]
    have htri := abs_sub (-χL2 u * Real.sqrt (1 - u) + χL1 u / Real.sqrt (1 - u))
        ((1 - χL u) / (4 * (1 - u) * Real.sqrt (1 - u)))
    have htri2 := abs_add_le (-χL2 u * Real.sqrt (1 - u)) (χL1 u / Real.sqrt (1 - u))
    linarith
  have hc1 : |c1Fn u| ≤ 5 := by
    unfold c1Fn
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - u)]
    have htri := abs_add_le (aFn u / 2) (u * aFn1 u)
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, abs_of_nonneg hu0] at htri
    nlinarith [abs_nonneg (aFn u / 2 + u * aFn1 u)]
  have hc1p : |c1Fn1 u| ≤ 1100 := by
    unfold c1Fn1
    have hA : |-(aFn u / 2 + u * aFn1 u)| ≤ 5 := by
      rw [abs_neg]
      have htri := abs_add_le (aFn u / 2) (u * aFn1 u)
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, abs_of_nonneg hu0] at htri
      nlinarith
    have hB : |(1 - u) * (3 / 2 * aFn1 u + u * aFn2 u)| ≤ 1040 := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - u)]
      have htri := abs_add_le (3 / 2 * aFn1 u) (u * aFn2 u)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), abs_mul, abs_of_nonneg hu0] at htri
      nlinarith [abs_nonneg (3 / 2 * aFn1 u + u * aFn2 u)]
    linarith [abs_add_le (-(aFn u / 2 + u * aFn1 u)) ((1 - u) * (3 / 2 * aFn1 u + u * aFn2 u))]
  have hc2 : |c2Fn u| ≤ 1 / 4 := by
    unfold c2Fn
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - u), abs_of_nonneg hu0]
    have h1 : (1 - u) * u ≤ 1 / 4 := by nlinarith
    nlinarith [abs_nonneg (aFn u)]
  have hc2p : |c2Fn1 u| ≤ 6 := by
    unfold c2Fn1
    have hA : |(1 - 2 * u) * aFn u| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * u)]; nlinarith
    have hB : |(1 - u) * u * aFn1 u| ≤ 5 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - u), abs_of_nonneg hu0]
      have h1 : (1 - u) * u ≤ 1 / 4 := by nlinarith
      nlinarith [abs_nonneg (aFn1 u)]
    linarith [abs_add_le ((1 - 2 * u) * aFn u) ((1 - u) * u * aFn1 u)]
  have hd1 : |d1Fn u| ≤ 300 := by
    unfold d1Fn
    have htri := abs_add_le (c1Fn u / 2) (u * c1Fn1 u)
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, abs_of_nonneg hu0] at htri
    nlinarith
  have hd2 : |d2Fn u| ≤ 5 := by
    unfold d2Fn
    have htri1 := abs_add_le (2 * u * c1Fn u + c2Fn u / 2) (u * c2Fn1 u)
    have htri2 := abs_add_le (2 * u * c1Fn u) (c2Fn u / 2)
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * u)] at htri2
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri2
    rw [abs_mul, abs_of_nonneg hu0] at htri1
    nlinarith
  have hd3 : |d3Fn u| ≤ 1 := by
    unfold d3Fn
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 3 * u)]
    nlinarith
  exact ⟨ha, hc1, by linarith, hd1, hd2, hd3⟩

lemma QFn_ge {T y v u : ℝ} (hT : 0 < T) (hy : y ∈ Set.Icc T (2 * T)) (hv : v ∈ Set.Icc T (2 * T))
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    T / 4 ≤ QFn y v u := by
  unfold QFn
  nlinarith [hy.1, hy.2, hv.1, hv.2]

lemma hasDerivAt_F_ibp {T y v u : ℝ} (hT : 0 < T) (hy : y ∈ Set.Icc T (2 * T))
    (hv : v ∈ Set.Icc T (2 * T)) (hu0 : 0 < u) (hu1 : u ≤ 1 / 4) :
    HasDerivAt
      (fun t : ℝ =>
        (((((Real.sqrt t * aFn t / QFn y v t : ℝ) : ℂ) / Complex.I) +
          ((Real.sqrt t * (c1Fn t / QFn y v t ^ 2 + (y + v) * c2Fn t / QFn y v t ^ 3) : ℝ) : ℂ)) *
          E (y * Real.log t + v * Real.log (1 - t))))
      ((((1 - χL u) / Real.sqrt (u * (1 - u)) + h2Fn y v u / Real.sqrt u : ℝ) : ℂ) *
        E (y * Real.log u + v * Real.log (1 - u))) u := by
  have hQpos : 0 < QFn y v u := by linarith [QFn_ge hT hy hv hu0.le hu1]
  have hQne : QFn y v u ≠ 0 := hQpos.ne'
  have hu_lt1 : u < 1 := by linarith
  have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hsu_ne : Real.sqrt u ≠ 0 := hsu_pos.ne'
  have hs1u_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (by linarith)
  have hs1u_ne : Real.sqrt (1 - u) ≠ 0 := hs1u_pos.ne'
  have hQ_d : HasDerivAt (QFn y v) (-(y + v)) u := by
    unfold QFn
    have h1 : HasDerivAt (fun t : ℝ => y * (1 - t)) (-y) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul y
    have h2 : HasDerivAt (fun t : ℝ => v * t) v u := by
      simpa using (hasDerivAt_id u).const_mul v
    refine (h1.sub h2).congr_deriv ?_; ring
  have hsu_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := by
    simpa using (hasDerivAt_id u).sqrt hu0.ne'
  have hφ_d : HasDerivAt (fun t : ℝ => y * Real.log t + v * Real.log (1 - t))
      (QFn y v u / (u * (1 - u))) u := by
    have h1 : HasDerivAt (fun t => y * Real.log t) (y * u⁻¹) u :=
      (Real.hasDerivAt_log hu0.ne').const_mul y
    have h2 : HasDerivAt (fun t => v * Real.log (1 - t)) (v * ((1 - u)⁻¹ * (-1))) u := by
      have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
      exact ((Real.hasDerivAt_log (show 1 - u ≠ 0 by linarith)).comp u ha).const_mul v
    refine (h1.add h2).congr_deriv ?_
    unfold QFn
    have h1u_ne : 1 - u ≠ 0 := by linarith
    field_simp [hu0.ne', h1u_ne]
    ring
  have hE_d : HasDerivAt (fun t => E (y * Real.log t + v * Real.log (1 - t)))
      (Complex.I * ((QFn y v u / (u * (1 - u)) : ℝ) : ℂ) *
        E (y * Real.log u + v * Real.log (1 - u))) u := by
    unfold E
    have h1 := (hφ_d.ofReal_comp).const_mul Complex.I
    refine h1.cexp.congr_deriv ?_
    ring
  -- Derivative of P1(t) = sqrt(t) * aFn(t) / QFn(y, v, t)
  have hP1_d : HasDerivAt (fun t => Real.sqrt t * aFn t / QFn y v t)
      (((aFn u / 2 + u * aFn1 u) / QFn y v u + (y + v) * u * aFn u / QFn y v u ^ 2) /
        Real.sqrt u) u := by
    have hnum := hsu_d.mul (hasDerivAt_aFn hu_lt1)
    refine (hnum.div hQ_d hQne).congr_deriv ?_
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
    change _ = _
    simp only [Pi.mul_apply]
    field_simp [hQne, hsu_ne]
    rw [hsq]
    ring
  -- Derivative of P2(t) = sqrt(t) * (c1(t)/Q^2 + (y+v)*c2(t)/Q^3)
  have hP2_d : HasDerivAt
      (fun t => Real.sqrt t * (c1Fn t / QFn y v t ^ 2 + (y + v) * c2Fn t / QFn y v t ^ 3))
      (h2Fn y v u / Real.sqrt u) u := by
    have hQ2 : HasDerivAt (fun t => QFn y v t ^ 2) (2 * QFn y v u * (-(y + v))) u :=
      (hQ_d.pow 2).congr_deriv (by ring)
    have hQ3 : HasDerivAt (fun t => QFn y v t ^ 3) (3 * QFn y v u ^ 2 * (-(y + v))) u :=
      (hQ_d.pow 3).congr_deriv (by ring)
    have hterm1 := (hasDerivAt_c1Fn hu_lt1).div hQ2 (pow_ne_zero 2 hQne)
    have hterm2 := ((hasDerivAt_c2Fn hu_lt1).const_mul (y + v)).div hQ3 (pow_ne_zero 3 hQne)
    refine (hsu_d.mul (hterm1.add hterm2)).congr_deriv ?_
    unfold h2Fn d1Fn d2Fn d3Fn
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
    simp only [Pi.add_apply, Pi.div_apply]
    field_simp [hQne, hsu_ne]
    rw [hsq]
    ring
  have hP1C := (hP1_d.ofReal_comp).div_const Complex.I
  have hP2C := hP2_d.ofReal_comp
  have htot := (hP1C.add hP2C).mul hE_d
  refine htot.congr_deriv ?_
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hsq_u : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
  have hsq_1u : Real.sqrt (1 - u) * Real.sqrt (1 - u) = 1 - u := Real.mul_self_sqrt (by linarith)
  have hsqrt_mul : Real.sqrt (u * (1 - u)) = Real.sqrt u * Real.sqrt (1 - u) :=
    Real.sqrt_mul hu0.le (1 - u)
  -- Check cancellation algebraically:
  have hfactor : ((((((aFn u / 2 + u * aFn1 u) / QFn y v u +
        (y + v) * u * aFn u / QFn y v u ^ 2) / Real.sqrt u : ℝ) : ℂ) / Complex.I) +
      ((h2Fn y v u / Real.sqrt u : ℝ) : ℂ)) +
      ((((Real.sqrt u * aFn u / QFn y v u : ℝ) : ℂ) / Complex.I) +
        ((Real.sqrt u * (c1Fn u / QFn y v u ^ 2 + (y + v) * c2Fn u / QFn y v u ^ 3) : ℝ) : ℂ)) *
        (Complex.I * ((QFn y v u / (u * (1 - u)) : ℝ) : ℂ)) =
      (((1 - χL u) / Real.sqrt (u * (1 - u)) + h2Fn y v u / Real.sqrt u : ℝ) : ℂ) := by
    have h1u_ne : 1 - u ≠ 0 := by linarith
    have hQC : (QFn y v u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQne
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have h1uC : ((1 - u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1u_ne
    have hsuC : (Real.sqrt u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsu_ne
    have hs1uC : (Real.sqrt (1 - u) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs1u_ne
    rw [hsqrt_mul]
    unfold c1Fn c2Fn
    unfold aFn
    push_cast
    have hsq_uC : (Real.sqrt u : ℂ) ^ 2 = (u : ℂ) := by exact_mod_cast Real.sq_sqrt hu0.le
    have hsq_1uC : (Real.sqrt (1 - u) : ℂ) ^ 2 = 1 - (u : ℂ) := by
      have := Real.sq_sqrt (show 0 ≤ 1 - u by linarith)
      exact_mod_cast this
    have h1uC' : (1 : ℂ) - (u : ℂ) ≠ 0 := by exact_mod_cast h1u_ne
    field_simp [hI, hQC, huC, h1uC', hsuC, hs1uC]
    rw [hsq_uC, show (1 : ℂ) - (u : ℂ) = (Real.sqrt (1 - u) : ℂ) ^ 2 from hsq_1uC.symm]
    ring_nf
    rw [hI2]
    ring
  calc
    (((((aFn u / 2 + u * aFn1 u) / QFn y v u +
          (y + v) * u * aFn u / QFn y v u ^ 2) / Real.sqrt u : ℝ) : ℂ) / Complex.I +
        ((h2Fn y v u / Real.sqrt u : ℝ) : ℂ)) *
        E (y * Real.log u + v * Real.log (1 - u)) +
      (((Real.sqrt u * aFn u / QFn y v u : ℝ) : ℂ) / Complex.I +
        ((Real.sqrt u * (c1Fn u / QFn y v u ^ 2 + (y + v) * c2Fn u / QFn y v u ^ 3) : ℝ) : ℂ)) *
        (Complex.I * ((QFn y v u / (u * (1 - u)) : ℝ) : ℂ) *
          E (y * Real.log u + v * Real.log (1 - u)))
      = ((((((aFn u / 2 + u * aFn1 u) / QFn y v u +
            (y + v) * u * aFn u / QFn y v u ^ 2) / Real.sqrt u : ℝ) : ℂ) / Complex.I) +
          ((h2Fn y v u / Real.sqrt u : ℝ) : ℂ) +
        ((((Real.sqrt u * aFn u / QFn y v u : ℝ) : ℂ) / Complex.I) +
          ((Real.sqrt u * (c1Fn u / QFn y v u ^ 2 + (y + v) * c2Fn u / QFn y v u ^ 3) : ℝ) : ℂ)) *
          (Complex.I * ((QFn y v u / (u * (1 - u)) : ℝ) : ℂ))) *
        E (y * Real.log u + v * Real.log (1 - u)) := by ring
    _ = (((1 - χL u) / Real.sqrt (u * (1 - u)) + h2Fn y v u / Real.sqrt u : ℝ) : ℂ) *
          E (y * Real.log u + v * Real.log (1 - u)) := by rw [hfactor]

lemma h2Fn_bound {T y v u : ℝ} (hT : 0 < T) (hy : y ∈ Set.Icc T (2 * T))
    (hv : v ∈ Set.Icc T (2 * T)) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    |h2Fn y v u| ≤ 12000 / T ^ 2 := by
  have hd := dFn_bounds hu0 hu1
  have hQ := QFn_ge hT hy hv hu0 hu1
  have hQpos : 0 < QFn y v u := by linarith
  have hyv : 0 ≤ y + v ∧ y + v ≤ 4 * T := ⟨by linarith [hy.1, hv.1], by linarith [hy.2, hv.2]⟩
  unfold h2Fn
  have t1 : |d1Fn u / QFn y v u ^ 2| ≤ 4800 / T ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos hQpos 2), div_le_div_iff₀ (pow_pos hQpos 2) (pow_pos hT 2)]
    have hQ2 : (T / 4) ^ 2 ≤ QFn y v u ^ 2 := pow_le_pow_left₀ (by positivity) hQ 2
    nlinarith [hd.2.2.2.1]
  have t2 : |(y + v) * d2Fn u / QFn y v u ^ 3| ≤ 1280 / T ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg hyv.1, abs_of_pos (pow_pos hQpos 3),
        div_le_div_iff₀ (pow_pos hQpos 3) (pow_pos hT 2)]
    have hQ3 : (T / 4) ^ 3 ≤ QFn y v u ^ 3 := pow_le_pow_left₀ (by positivity) hQ 3
    have hnum : (y + v) * |d2Fn u| ≤ 20 * T := by nlinarith [hd.2.2.2.2.1]
    have hmul := mul_le_mul_of_nonneg_right hnum (pow_nonneg hT.le 2)
    nlinarith [show 1280 * (T / 4) ^ 3 = 20 * T * T ^ 2 by ring]
  have t3 : |(y + v) ^ 2 * d3Fn u / QFn y v u ^ 4| ≤ 4096 / T ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (pow_pos hQpos 4),
        div_le_div_iff₀ (pow_pos hQpos 4) (pow_pos hT 2)]
    have hQ4 : (T / 4) ^ 4 ≤ QFn y v u ^ 4 := pow_le_pow_left₀ (by positivity) hQ 4
    have hnum : (y + v) ^ 2 * |d3Fn u| ≤ 16 * T ^ 2 := by nlinarith [hd.2.2.2.2.2]
    have hmul := mul_le_mul_of_nonneg_right hnum (pow_nonneg hT.le 2)
    nlinarith [show 4096 * (T / 4) ^ 4 = 16 * T ^ 2 * T ^ 2 by ring]
  have htri1 := abs_add_le (d1Fn u / QFn y v u ^ 2 + (y + v) * d2Fn u / QFn y v u ^ 3)
      ((y + v) ^ 2 * d3Fn u / QFn y v u ^ 4)
  have htri2 := abs_add_le (d1Fn u / QFn y v u ^ 2) ((y + v) * d2Fn u / QFn y v u ^ 3)
  have hsum : 4800 / T ^ 2 + 1280 / T ^ 2 + 4096 / T ^ 2 ≤ 12000 / T ^ 2 := by
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hT.le 2)
  linarith

lemma h2Fn_lip {T y1 v1 y2 v2 u : ℝ} (hT : 0 < T)
    (hy1 : y1 ∈ Set.Icc T (2 * T)) (hv1 : v1 ∈ Set.Icc T (2 * T))
    (hy2 : y2 ∈ Set.Icc T (2 * T)) (hv2 : v2 ∈ Set.Icc T (2 * T))
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    |h2Fn y1 v1 u - h2Fn y2 v2 u| ≤ 1000000 / T ^ 3 * (|y1 - y2| + |v1 - v2|) := by
  have hd := dFn_bounds hu0 hu1
  have hQ1 := QFn_ge hT hy1 hv1 hu0 hu1
  have hQ2 := QFn_ge hT hy2 hv2 hu0 hu1
  have hQ1p : 0 < QFn y1 v1 u := by linarith
  have hQ2p : 0 < QFn y2 v2 u := by linarith
  set q1 := QFn y1 v1 u
  set q2 := QFn y2 v2 u
  have hq1p : 0 < q1 := hQ1p
  have hq2p : 0 < q2 := hQ2p
  set D := |y1 - y2| + |v1 - v2|
  have hDnn : 0 ≤ D := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hqdiff : |q1 - q2| ≤ D := by
    have heq : q1 - q2 = (y1 - y2) * (1 - u) - (v1 - v2) * u := by unfold q1 q2 QFn; ring
    rw [heq]
    have htri := abs_sub ((y1 - y2) * (1 - u)) ((v1 - v2) * u)
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - u), abs_mul, abs_of_nonneg hu0] at htri
    nlinarith [abs_nonneg (y1 - y2), abs_nonneg (v1 - v2)]
  have hinv_diff : |1 / q1 - 1 / q2| ≤ 16 * D / T ^ 2 := by
    rw [show 1 / q1 - 1 / q2 = (q2 - q1) / (q1 * q2) by field_simp [hQ1p.ne', hQ2p.ne']]
    rw [abs_div, abs_sub_comm, abs_of_pos (mul_pos hQ1p hQ2p),
        div_le_div_iff₀ (mul_pos hQ1p hQ2p) (pow_pos hT 2)]
    have hprod : T ^ 2 / 16 ≤ q1 * q2 := by nlinarith
    nlinarith [hqdiff]
  have hinv_le1 : 1 / q1 ≤ 4 / T := by
    rw [div_le_div_iff₀ hQ1p hT]; linarith
  have hinv_le2 : 1 / q2 ≤ 4 / T := by
    rw [div_le_div_iff₀ hQ2p hT]; linarith
  have hinv_pow : ∀ k : ℕ, 1 ≤ k →
      |(1 / q1) ^ k - (1 / q2) ^ k| ≤ (k : ℝ) * (4 / T) ^ (k - 1) * (16 * D / T ^ 2) := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simpa using hinv_diff
      · have hm1 : 1 ≤ m := by omega
        have hstep : (1 / q1) ^ (m + 1) - (1 / q2) ^ (m + 1) =
            (1 / q1) ^ m * (1 / q1 - 1 / q2) + ((1 / q1) ^ m - (1 / q2) ^ m) * (1 / q2) := by ring
        rw [hstep]
        have htri := abs_add_le ((1 / q1) ^ m * (1 / q1 - 1 / q2))
            (((1 / q1) ^ m - (1 / q2) ^ m) * (1 / q2))
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / q1) m),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / q2)] at htri
        have h1 : (1 / q1) ^ m * |1 / q1 - 1 / q2| ≤ (4 / T) ^ m * (16 * D / T ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hinv_le1 m) hinv_diff (abs_nonneg _)
            (by positivity)
        have h2 : |(1 / q1) ^ m - (1 / q2) ^ m| * (1 / q2) ≤
            (m : ℝ) * (4 / T) ^ (m - 1) * (16 * D / T ^ 2) * (4 / T) :=
          mul_le_mul (ih hm1) hinv_le2 (by positivity) (by positivity)
        have hpow_m : (4 / T) ^ (m - 1) * (4 / T) = (4 / T) ^ m := by
          conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [Nat.add_sub_cancel, hcast]
        have h2' : |(1 / q1) ^ m - (1 / q2) ^ m| * (1 / q2) ≤ (m : ℝ) * (4 / T) ^ m * (16 * D / T ^ 2) := by
          have heq : (m : ℝ) * (4 / T) ^ (m - 1) * (16 * D / T ^ 2) * (4 / T) =
              (m : ℝ) * ((4 / T) ^ (m - 1) * (4 / T)) * (16 * D / T ^ 2) := by ring
          rw [hpow_m] at heq
          linarith
        linarith [show (4 / T) ^ m * (16 * D / T ^ 2) + (m : ℝ) * (4 / T) ^ m * (16 * D / T ^ 2) =
          ((m : ℝ) + 1) * (4 / T) ^ m * (16 * D / T ^ 2) by ring]
  have hs1 : 0 ≤ y1 + v1 ∧ y1 + v1 ≤ 4 * T := ⟨by linarith [hy1.1, hv1.1], by linarith [hy1.2, hv1.2]⟩
  have hs2 : 0 ≤ y2 + v2 ∧ y2 + v2 ≤ 4 * T := ⟨by linarith [hy2.1, hv2.1], by linarith [hy2.2, hv2.2]⟩
  have hsdiff : |(y1 + v1) - (y2 + v2)| ≤ D := by
    rw [show (y1 + v1) - (y2 + v2) = (y1 - y2) + (v1 - v2) by ring]
    exact abs_add_le _ _
  -- Term 1: d1 * (1/q1^2 - 1/q2^2)
  have ht1 : |d1Fn u / q1 ^ 2 - d1Fn u / q2 ^ 2| ≤ 38400 * D / T ^ 3 := by
    rw [show d1Fn u / q1 ^ 2 - d1Fn u / q2 ^ 2 = d1Fn u * ((1 / q1) ^ 2 - (1 / q2) ^ 2) by ring,
        abs_mul]
    have h := hinv_pow 2 (by omega)
    have hmul := mul_le_mul hd.2.2.2.1 h (abs_nonneg _) (by norm_num)
    have hsimp : (300 : ℝ) * ((2 : ℕ) * (4 / T) ^ (2 - 1) * (16 * D / T ^ 2)) = 38400 * D / T ^ 3 := by
      norm_num; ring
    linarith
  -- Term 2: d2 * ((y1+v1)/q1^3 - (y2+v2)/q2^3)
  have ht2 : |(y1 + v1) * d2Fn u / q1 ^ 3 - (y2 + v2) * d2Fn u / q2 ^ 3| ≤ 16000 * D / T ^ 3 := by
    have hrew : (y1 + v1) * d2Fn u / q1 ^ 3 - (y2 + v2) * d2Fn u / q2 ^ 3 =
        d2Fn u * (((y1 + v1) - (y2 + v2)) * (1 / q1) ^ 3 +
          (y2 + v2) * ((1 / q1) ^ 3 - (1 / q2) ^ 3)) := by ring
    rw [hrew, abs_mul]
    have ha : |((y1 + v1) - (y2 + v2)) * (1 / q1) ^ 3| ≤ D * (4 / T) ^ 3 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / q1) 3)]
      exact mul_le_mul hsdiff (pow_le_pow_left₀ (by positivity) hinv_le1 3) (by positivity) hDnn
    have hb : |(y2 + v2) * ((1 / q1) ^ 3 - (1 / q2) ^ 3)| ≤
        (4 * T) * ((3 : ℕ) * (4 / T) ^ (3 - 1) * (16 * D / T ^ 2)) := by
      rw [abs_mul, abs_of_nonneg hs2.1]
      exact mul_le_mul hs2.2 (hinv_pow 3 (by omega)) (abs_nonneg _) (by positivity)
    have htri := abs_add_le (((y1 + v1) - (y2 + v2)) * (1 / q1) ^ 3)
        ((y2 + v2) * ((1 / q1) ^ 3 - (1 / q2) ^ 3))
    have htot : |((y1 + v1) - (y2 + v2)) * (1 / q1) ^ 3 +
        (y2 + v2) * ((1 / q1) ^ 3 - (1 / q2) ^ 3)| ≤ 3136 * D / T ^ 3 := by
      have hsimp : D * (4 / T) ^ 3 + (4 * T) * ((3 : ℕ) * (4 / T) ^ (3 - 1) * (16 * D / T ^ 2)) =
          3136 * D / T ^ 3 := by
        norm_num; field_simp [hT.ne']; ring
      linarith
    have hmul := mul_le_mul hd.2.2.2.2.1 htot (abs_nonneg _) (by norm_num)
    have hle : 5 * (3136 * D / T ^ 3) ≤ 16000 * D / T ^ 3 := by
      have : 0 ≤ D / T ^ 3 := by positivity
      linarith [show 5 * (3136 * D / T ^ 3) = 15680 * (D / T ^ 3) by ring,
                show 16000 * D / T ^ 3 = 16000 * (D / T ^ 3) by ring]
    linarith
  -- Term 3: d3 * ((y1+v1)^2/q1^4 - (y2+v2)^2/q2^4)
  have ht3 : |(y1 + v1) ^ 2 * d3Fn u / q1 ^ 4 - (y2 + v2) ^ 2 * d3Fn u / q2 ^ 4| ≤ 70000 * D / T ^ 3 := by
    have hrew : (y1 + v1) ^ 2 * d3Fn u / q1 ^ 4 - (y2 + v2) ^ 2 * d3Fn u / q2 ^ 4 =
        d3Fn u * (((y1 + v1) ^ 2 - (y2 + v2) ^ 2) * (1 / q1) ^ 4 +
          (y2 + v2) ^ 2 * ((1 / q1) ^ 4 - (1 / q2) ^ 4)) := by ring
    rw [hrew, abs_mul]
    have hsqdiff : |(y1 + v1) ^ 2 - (y2 + v2) ^ 2| ≤ 8 * T * D := by
      rw [show (y1 + v1) ^ 2 - (y2 + v2) ^ 2 = ((y1 + v1) + (y2 + v2)) * ((y1 + v1) - (y2 + v2)) by ring,
          abs_mul, abs_of_nonneg (by linarith [hs1.1, hs2.1])]
      exact mul_le_mul (by linarith [hs1.2, hs2.2]) hsdiff (abs_nonneg _) (by positivity)
    have ha : |((y1 + v1) ^ 2 - (y2 + v2) ^ 2) * (1 / q1) ^ 4| ≤ (8 * T * D) * (4 / T) ^ 4 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / q1) 4)]
      exact mul_le_mul hsqdiff (pow_le_pow_left₀ (by positivity) hinv_le1 4) (by positivity) (by positivity)
    have hb : |(y2 + v2) ^ 2 * ((1 / q1) ^ 4 - (1 / q2) ^ 4)| ≤
        (16 * T ^ 2) * ((4 : ℕ) * (4 / T) ^ (4 - 1) * (16 * D / T ^ 2)) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (by nlinarith [hs2.1, hs2.2]) (hinv_pow 4 (by omega)) (abs_nonneg _) (by positivity)
    have htri := abs_add_le (((y1 + v1) ^ 2 - (y2 + v2) ^ 2) * (1 / q1) ^ 4)
        ((y2 + v2) ^ 2 * ((1 / q1) ^ 4 - (1 / q2) ^ 4))
    have htot : |((y1 + v1) ^ 2 - (y2 + v2) ^ 2) * (1 / q1) ^ 4 +
        (y2 + v2) ^ 2 * ((1 / q1) ^ 4 - (1 / q2) ^ 4)| ≤ 67584 * D / T ^ 3 := by
      have hsimp : (8 * T * D) * (4 / T) ^ 4 +
          (16 * T ^ 2) * ((4 : ℕ) * (4 / T) ^ (4 - 1) * (16 * D / T ^ 2)) =
          67584 * D / T ^ 3 := by
        norm_num; field_simp [hT.ne']; ring
      linarith
    have hmul := mul_le_mul hd.2.2.2.2.2 htot (abs_nonneg _) (by norm_num)
    have hle : 1 * (67584 * D / T ^ 3) ≤ 70000 * D / T ^ 3 := by
      have : 0 ≤ D / T ^ 3 := by positivity
      linarith [show 67584 * D / T ^ 3 = 67584 * (D / T ^ 3) by ring,
                show 70000 * D / T ^ 3 = 70000 * (D / T ^ 3) by ring]
    linarith
  have hsub_split : h2Fn y1 v1 u - h2Fn y2 v2 u =
      (d1Fn u / q1 ^ 2 - d1Fn u / q2 ^ 2) +
      ((y1 + v1) * d2Fn u / q1 ^ 3 - (y2 + v2) * d2Fn u / q2 ^ 3) +
      ((y1 + v1) ^ 2 * d3Fn u / q1 ^ 4 - (y2 + v2) ^ 2 * d3Fn u / q2 ^ 4) := by
    unfold h2Fn q1 q2; ring
  rw [hsub_split]
  have htri1 := abs_add_le
      ((d1Fn u / q1 ^ 2 - d1Fn u / q2 ^ 2) +
        ((y1 + v1) * d2Fn u / q1 ^ 3 - (y2 + v2) * d2Fn u / q2 ^ 3))
      ((y1 + v1) ^ 2 * d3Fn u / q1 ^ 4 - (y2 + v2) ^ 2 * d3Fn u / q2 ^ 4)
  have htri2 := abs_add_le (d1Fn u / q1 ^ 2 - d1Fn u / q2 ^ 2)
      ((y1 + v1) * d2Fn u / q1 ^ 3 - (y2 + v2) * d2Fn u / q2 ^ 3)
  have hfinal : 38400 * D / T ^ 3 + 16000 * D / T ^ 3 + 70000 * D / T ^ 3 ≤
      1000000 / T ^ 3 * D := by
    have : 0 ≤ D / T ^ 3 := by positivity
    linarith [show 38400 * D / T ^ 3 = 38400 * (D / T ^ 3) by ring,
              show 16000 * D / T ^ 3 = 16000 * (D / T ^ 3) by ring,
              show 70000 * D / T ^ 3 = 70000 * (D / T ^ 3) by ring,
              show 1000000 / T ^ 3 * D = 1000000 * (D / T ^ 3) by ring]
  linarith

def tailLeft (y v : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..(1 / 4),
    (((1 - χL u) / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * E (y * Real.log u + v * Real.log (1 - u))

lemma tailLeft_eq_ibp {T y v : ℝ} (hT : 0 < T)
    (hy : y ∈ Set.Icc T (2 * T)) (hv : v ∈ Set.Icc T (2 * T)) :
    tailLeft y v = - ∫ u in (0 : ℝ)..(1 / 4),
      ((h2Fn y v u / Real.sqrt u : ℝ) : ℂ) * E (y * Real.log u + v * Real.log (1 - u)) := by
  let f1 : ℝ → ℂ := fun u =>
    (((1 - χL u) / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * E (y * Real.log u + v * Real.log (1 - u))
  let f2 : ℝ → ℂ := fun u =>
    ((h2Fn y v u / Real.sqrt u : ℝ) : ℂ) * E (y * Real.log u + v * Real.log (1 - u))
  let F : ℝ → ℂ := fun t =>
    (((((Real.sqrt t * aFn t / QFn y v t : ℝ) : ℂ) / Complex.I) +
      ((Real.sqrt t * (c1Fn t / QFn y v t ^ 2 + (y + v) * c2Fn t / QFn y v t ^ 3) : ℝ) : ℂ)) *
      E (y * Real.log t + v * Real.log (1 - t)))
  -- Integrability of f1 and f2 on [0, 1/4]
  have hint_rpow : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 (1 / 4) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_f1 : IntervalIntegrable f1 volume 0 (1 / 4) := by
    refine (hint_rpow.const_mul 2).mono_fun' ?_ ?_
    · have hmeas : Measurable f1 := by
        unfold f1 E
        have h1 : Measurable χL := continuous_χL.measurable
        fun_prop
      exact hmeas.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hu
      dsimp only [f1]
      rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hu.1.le]
      have h1u : 1 / 2 ≤ Real.sqrt (1 - u) := by
        rw [Real.le_sqrt (by norm_num) (by linarith [hu.2])]; norm_num; linarith [hu.2]
      have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu.1
      have hχ := (χL_deriv_bounds u).1
      rw [Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow]
      rw [div_le_iff₀ (by positivity)]
      have hmul : 2 * (Real.sqrt u)⁻¹ * (Real.sqrt u * Real.sqrt (1 - u)) =
          2 * Real.sqrt (1 - u) := by field_simp [hsu.ne']
      linarith
  have hint_f2 : IntervalIntegrable f2 volume 0 (1 / 4) := by
    refine (hint_rpow.const_mul (12000 / T ^ 2)).mono_fun' ?_ ?_
    · have hmeas : Measurable f2 := by
        unfold f2 h2Fn d1Fn d2Fn d3Fn c1Fn c1Fn1 c2Fn c2Fn1 aFn aFn1 aFn2 QFn E
        have h1 : Measurable χL := continuous_χL.measurable
        have h2 : Measurable χL1 := continuous_χL1.measurable
        have h3 : Measurable χL2 := continuous_χL2.measurable
        fun_prop
      exact hmeas.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hu
      dsimp only [f2]
      rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow,
          ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (h2Fn_bound hT hy hv hu.1.le hu.2) (Real.sqrt_nonneg u)
  -- For every ε ∈ (0, 1/4), FTC gives ∫_ε^{1/4} (f1 + f2) = F(1/4) - F(ε) = -F(ε)
  have hFTC : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4),
      (∫ u in ε..(1 / 4), f1 u) + (∫ u in ε..(1 / 4), f2 u) = - F ε := by
    intro ε hε
    have hε_mem : ε ∈ Set.uIcc (0 : ℝ) (1 / 4) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]; exact ⟨hε.1.le, hε.2.le⟩
    have h1_sub : IntervalIntegrable f1 volume ε (1 / 4) :=
      hint_f1.mono_set (Set.uIcc_subset_uIcc hε_mem Set.right_mem_uIcc)
    have h2_sub : IntervalIntegrable f2 volume ε (1 / 4) :=
      hint_f2.mono_set (Set.uIcc_subset_uIcc hε_mem Set.right_mem_uIcc)
    rw [← intervalIntegral.integral_add h1_sub h2_sub]
    have hderiv : ∀ u ∈ Set.uIcc ε (1 / 4), HasDerivAt F (f1 u + f2 u) u := by
      intro u hu
      rw [Set.uIcc_of_le hε.2.le] at hu
      have hd := hasDerivAt_F_ibp hT hy hv (lt_of_lt_of_le hε.1 hu.1) hu.2
      refine hd.congr_deriv ?_
      dsimp only [f1, f2]; push_cast; ring
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (h1_sub.add h2_sub)
    have hF4 : F (1 / 4) = 0 := by
      dsimp only [F]
      have hq := aFn_at_quarter
      rw [hq.1, hq.2.2.1, hq.2.2.2]
      simp
    rw [hEq, hF4, zero_sub]
  -- Take limit as ε → 0⁺
  have htend_f1' : Filter.Tendsto (fun ε => ∫ u in ε..(1 / 4), f1 u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ u in (0 : ℝ)..(1 / 4), f1 u)) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval' hint_f1 Set.right_mem_uIcc
    have h1 := ((hcont 0 Set.left_mem_uIcc).tendsto).neg
    have hrew : (fun ε => - ∫ x in (1 / 4 : ℝ)..ε, f1 x) = fun ε => ∫ u in ε..(1 / 4), f1 u := by
      ext ε; rw [intervalIntegral.integral_symm, neg_neg]
    rw [hrew, intervalIntegral.integral_symm, neg_neg] at h1
    refine h1.mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact ⟨hx.1.le, hx.2.le⟩
  have htend_f2' : Filter.Tendsto (fun ε => ∫ u in ε..(1 / 4), f2 u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ u in (0 : ℝ)..(1 / 4), f2 u)) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval' hint_f2 Set.right_mem_uIcc
    have h1 := ((hcont 0 Set.left_mem_uIcc).tendsto).neg
    have hrew : (fun ε => - ∫ x in (1 / 4 : ℝ)..ε, f2 x) = fun ε => ∫ u in ε..(1 / 4), f2 u := by
      ext ε; rw [intervalIntegral.integral_symm, neg_neg]
    rw [hrew, intervalIntegral.integral_symm, neg_neg] at h1
    refine h1.mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact ⟨hx.1.le, hx.2.le⟩
  have htend_F : Filter.Tendsto (fun ε => -F ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hCpos : (0 : ℝ) < 4 / T + 80 / T ^ 2 + 256 / T ^ 2 := by positivity
    set C := 4 / T + 80 / T ^ 2 + 256 / T ^ 2
    filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 4)
      (pow_pos (div_pos hδ hCpos) 2))] with ε hε
    have hε14 : ε < 1 / 4 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hεsq : ε < (δ / C) ^ 2 := lt_of_lt_of_le hε.2 (min_le_right _ _)
    rw [dist_zero_right, norm_neg]
    dsimp only [F]
    rw [norm_mul, norm_E, mul_one]
    have hQ := QFn_ge hT hy hv hε.1.le hε14.le
    have hQpos : 0 < QFn y v ε := by linarith
    have hd := dFn_bounds hε.1.le hε14.le
    have h1 : ‖(((Real.sqrt ε * aFn ε / QFn y v ε : ℝ) : ℂ) / Complex.I)‖ ≤
        Real.sqrt ε * (4 / T) := by
      rw [norm_div, Complex.norm_I, div_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hQpos]
      rw [div_le_iff₀ hQpos]
      have hmul := mul_le_mul_of_nonneg_left hd.1 (Real.sqrt_nonneg ε)
      have hmul2 : Real.sqrt ε * (4 / T) * QFn y v ε ≥ Real.sqrt ε := by
        have : 1 ≤ (4 / T) * QFn y v ε := by
          rw [show (4 / T) * QFn y v ε = QFn y v ε / (T / 4) by ring, one_le_div (by positivity)]
          exact hQ
        nlinarith [Real.sqrt_nonneg ε]
      linarith
    have h2 : ‖((Real.sqrt ε * (c1Fn ε / QFn y v ε ^ 2 +
          (y + v) * c2Fn ε / QFn y v ε ^ 3) : ℝ) : ℂ)‖ ≤
        Real.sqrt ε * (80 / T ^ 2 + 256 / T ^ 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg ε)
      have ha : |c1Fn ε / QFn y v ε ^ 2| ≤ 80 / T ^ 2 := by
        rw [abs_div, abs_of_pos (pow_pos hQpos 2),
            div_le_div_iff₀ (pow_pos hQpos 2) (pow_pos hT 2)]
        have hQ2 : (T / 4) ^ 2 ≤ QFn y v ε ^ 2 := pow_le_pow_left₀ (by positivity) hQ 2
        nlinarith [hd.2.1]
      have hb : |(y + v) * c2Fn ε / QFn y v ε ^ 3| ≤ 256 / T ^ 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg (by linarith [hy.1, hv.1] : 0 ≤ y + v),
            abs_of_pos (pow_pos hQpos 3), div_le_div_iff₀ (pow_pos hQpos 3) (pow_pos hT 2)]
        have hQ3 : (T / 4) ^ 3 ≤ QFn y v ε ^ 3 := pow_le_pow_left₀ (by positivity) hQ 3
        have hnum : (y + v) * |c2Fn ε| ≤ 4 * T := by
          nlinarith [hy.1, hy.2, hv.1, hv.2, hd.2.2.1, abs_nonneg (c2Fn ε)]
        have hmul := mul_le_mul_of_nonneg_right hnum (pow_nonneg hT.le 2)
        nlinarith [show 256 * (T / 4) ^ 3 = 4 * T * T ^ 2 by ring]
      linarith [abs_add_le (c1Fn ε / QFn y v ε ^ 2) ((y + v) * c2Fn ε / QFn y v ε ^ 3)]
    have hnorm_sum := norm_add_le
        ((((Real.sqrt ε * aFn ε / QFn y v ε : ℝ) : ℂ) / Complex.I))
        ((Real.sqrt ε * (c1Fn ε / QFn y v ε ^ 2 + (y + v) * c2Fn ε / QFn y v ε ^ 3) : ℝ) : ℂ)
    have hsqrt_lt : Real.sqrt ε < δ / C := by
      rw [Real.sqrt_lt' (div_pos hδ hCpos)]
      exact hεsq
    have hCmul : Real.sqrt ε * C < δ := (lt_div_iff₀ hCpos).mp hsqrt_lt
    linarith [show Real.sqrt ε * (4 / T) + Real.sqrt ε * (80 / T ^ 2 + 256 / T ^ 2) =
      Real.sqrt ε * C by dsimp only [C]; ring]
  have hsum_tend := htend_f1'.add htend_f2'
  have hsum_tend0 : Filter.Tendsto (fun ε => (∫ u in ε..(1 / 4), f1 u) + (∫ u in ε..(1 / 4), f2 u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine htend_F.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
    exact (hFTC ε hε).symm
  have hzero : (∫ u in (0 : ℝ)..(1 / 4), f1 u) + (∫ u in (0 : ℝ)..(1 / 4), f2 u) = 0 :=
    tendsto_nhds_unique hsum_tend hsum_tend0
  exact eq_neg_of_add_eq_zero_left hzero

lemma norm_tailLeft_le {T y v : ℝ} (hT : 0 < T)
    (hy : y ∈ Set.Icc T (2 * T)) (hv : v ∈ Set.Icc T (2 * T)) :
    ‖tailLeft y v‖ ≤ 12000 / T ^ 2 := by
  rw [tailLeft_eq_ibp hT hy hv, norm_neg]
  have hint : IntervalIntegrable (fun u : ℝ => (12000 / T ^ 2) * u ^ (-(1 / 2 : ℝ))) volume 0 (1 / 4) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hle : ‖∫ u in (0 : ℝ)..(1 / 4),
        ((h2Fn y v u / Real.sqrt u : ℝ) : ℂ) * E (y * Real.log u + v * Real.log (1 - u))‖ ≤
      ∫ u in (0 : ℝ)..(1 / 4), (12000 / T ^ 2) * u ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ hint
    refine Filter.Eventually.of_forall fun u hu => ?_
    rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow,
        ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (h2Fn_bound hT hy hv hu.1.le hu.2) (Real.sqrt_nonneg u)
  have heval : (∫ u in (0 : ℝ)..(1 / 4), (12000 / T ^ 2) * u ^ (-(1 / 2 : ℝ))) = 12000 / T ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    have hpow : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 1 / 2 := by
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      have : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [Real.zero_rpow (by norm_num), sub_zero, hpow]
    norm_num
  linarith

lemma abs_log_le_four_rpow {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |Real.log u| ≤ 4 * u ^ (-(1 / 4 : ℝ)) := by
  have hle0 : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  rw [abs_of_nonpos hle0]
  have h1 : -(Real.log u) = 4 * Real.log (u ^ (-(1 / 4 : ℝ))) := by
    rw [Real.log_rpow hu0]; ring
  rw [h1]
  have hpos : 0 < u ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hu0 _
  have hlog := Real.log_le_sub_one_of_pos hpos
  linarith

lemma tailLeft_lip {T y1 v1 y2 v2 : ℝ} (hT : 100 ≤ T)
    (hy1 : y1 ∈ Set.Icc T (2 * T)) (hv1 : v1 ∈ Set.Icc T (2 * T))
    (hy2 : y2 ∈ Set.Icc T (2 * T)) (hv2 : v2 ∈ Set.Icc T (2 * T)) :
    ‖tailLeft y1 v1 - tailLeft y2 v2‖ ≤ 250000 / T ^ 2 * (|y1 - y2| + |v1 - v2|) := by
  have hTpos : 0 < T := by linarith
  rw [tailLeft_eq_ibp hTpos hy1 hv1, tailLeft_eq_ibp hTpos hy2 hv2]
  rw [show - (∫ u in (0 : ℝ)..(1 / 4), ((h2Fn y1 v1 u / Real.sqrt u : ℝ) : ℂ) *
          E (y1 * Real.log u + v1 * Real.log (1 - u))) -
        (- (∫ u in (0 : ℝ)..(1 / 4), ((h2Fn y2 v2 u / Real.sqrt u : ℝ) : ℂ) *
          E (y2 * Real.log u + v2 * Real.log (1 - u)))) =
      (∫ u in (0 : ℝ)..(1 / 4), ((h2Fn y2 v2 u / Real.sqrt u : ℝ) : ℂ) *
          E (y2 * Real.log u + v2 * Real.log (1 - u))) -
      (∫ u in (0 : ℝ)..(1 / 4), ((h2Fn y1 v1 u / Real.sqrt u : ℝ) : ℂ) *
          E (y1 * Real.log u + v1 * Real.log (1 - u))) by ring]
  have hint_fn : ∀ (y v : ℝ), y ∈ Set.Icc T (2 * T) → v ∈ Set.Icc T (2 * T) →
      IntervalIntegrable (fun u : ℝ =>
        ((h2Fn y v u / Real.sqrt u : ℝ) : ℂ) * E (y * Real.log u + v * Real.log (1 - u)))
        volume 0 (1 / 4) := by
    intro y v hy hv
    refine ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2))).const_mul
      (12000 / T ^ 2)).mono_fun' ?_ ?_
    · have h1 : Measurable χL := continuous_χL.measurable
      have h2 : Measurable χL1 := continuous_χL1.measurable
      have h3 : Measurable χL2 := continuous_χL2.measurable
      unfold h2Fn d1Fn d2Fn d3Fn c1Fn c1Fn1 c2Fn c2Fn1 aFn aFn1 aFn2 QFn E
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hu
      rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow,
          ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (h2Fn_bound hTpos hy hv hu.1.le hu.2) (Real.sqrt_nonneg u)
  rw [← intervalIntegral.integral_sub (hint_fn y2 v2 hy2 hv2) (hint_fn y1 v1 hy1 hv1)]
  set D := |y1 - y2| + |v1 - v2|
  have hDnn : 0 ≤ D := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hint_dom : IntervalIntegrable
      (fun u : ℝ => (1000000 / T ^ 3 * D) * u ^ (-(1 / 2 : ℝ)) +
        (60000 / T ^ 2 * D) * u ^ (-(3 / 4 : ℝ))) volume 0 (1 / 4) :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _).add
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _)
  have hle : ‖∫ u in (0 : ℝ)..(1 / 4),
      (((h2Fn y2 v2 u / Real.sqrt u : ℝ) : ℂ) * E (y2 * Real.log u + v2 * Real.log (1 - u)) -
        ((h2Fn y1 v1 u / Real.sqrt u : ℝ) : ℂ) * E (y1 * Real.log u + v1 * Real.log (1 - u)))‖ ≤
      ∫ u in (0 : ℝ)..(1 / 4),
        ((1000000 / T ^ 3 * D) * u ^ (-(1 / 2 : ℝ)) + (60000 / T ^ 2 * D) * u ^ (-(3 / 4 : ℝ))) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ hint_dom
    refine Filter.Eventually.of_forall fun u hu => ?_
    have hsplit : (((h2Fn y2 v2 u / Real.sqrt u : ℝ) : ℂ) *
            E (y2 * Real.log u + v2 * Real.log (1 - u)) -
          ((h2Fn y1 v1 u / Real.sqrt u : ℝ) : ℂ) * E (y1 * Real.log u + v1 * Real.log (1 - u))) =
        ((((h2Fn y2 v2 u - h2Fn y1 v1 u) / Real.sqrt u : ℝ) : ℂ) *
          E (y1 * Real.log u + v1 * Real.log (1 - u))) +
        (((h2Fn y2 v2 u / Real.sqrt u : ℝ) : ℂ) *
          (E (y2 * Real.log u + v2 * Real.log (1 - u)) -
            E (y1 * Real.log u + v1 * Real.log (1 - u)))) := by
      push_cast; ring
    rw [hsplit]
    have hA : ‖((((h2Fn y2 v2 u - h2Fn y1 v1 u) / Real.sqrt u : ℝ) : ℂ) *
          E (y1 * Real.log u + v1 * Real.log (1 - u)))‖ ≤
        (1000000 / T ^ 3 * D) * u ^ (-(1 / 2 : ℝ)) := by
      rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_comm, Real.rpow_neg hu.1.le,
          ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (h2Fn_lip hTpos hy1 hv1 hy2 hv2 hu.1.le hu.2)
        (Real.sqrt_nonneg u)
    have hB : ‖(((h2Fn y2 v2 u / Real.sqrt u : ℝ) : ℂ) *
          (E (y2 * Real.log u + v2 * Real.log (1 - u)) -
            E (y1 * Real.log u + v1 * Real.log (1 - u))))‖ ≤
        (60000 / T ^ 2 * D) * u ^ (-(3 / 4 : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hE : ‖E (y2 * Real.log u + v2 * Real.log (1 - u)) -
          E (y1 * Real.log u + v1 * Real.log (1 - u))‖ ≤ 5 * D * u ^ (-(1 / 4 : ℝ)) := by
        refine (norm_E_sub_E_le _ _).trans ?_
        rw [show (y2 * Real.log u + v2 * Real.log (1 - u)) - (y1 * Real.log u + v1 * Real.log (1 - u)) =
            (y2 - y1) * Real.log u + (v2 - v1) * Real.log (1 - u) by ring]
        have htri := abs_add_le ((y2 - y1) * Real.log u) ((v2 - v1) * Real.log (1 - u))
        rw [abs_mul, abs_mul, abs_sub_comm y2 y1, abs_sub_comm v2 v1] at htri
        have hlog1 : |Real.log u| ≤ 4 * u ^ (-(1 / 4 : ℝ)) := abs_log_le_four_rpow hu.1 (by linarith [hu.2])
        have hlog2 : |Real.log (1 - u)| ≤ 1 := by
          have h1 : 3 / 4 ≤ 1 - u := by linarith [hu.2]
          have hle0 : Real.log (1 - u) ≤ 0 := Real.log_nonpos (by linarith) (by linarith [hu.1])
          rw [abs_of_nonpos hle0]
          have h2 : Real.log (1 - u) ≥ 1 - 1 / (1 - u) := by
            have := Real.log_le_sub_one_of_pos (show 0 < (1 - u)⁻¹ by positivity)
            rw [Real.log_inv] at this
            rw [one_div]; linarith
          have h3 : 1 / (1 - u) ≤ 4 / 3 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          linarith
        have hu14 : 1 ≤ u ^ (-(1 / 4 : ℝ)) := by
          rw [Real.rpow_neg hu.1.le, one_le_inv₀ (Real.rpow_pos_of_pos hu.1 _)]
          exact Real.rpow_le_one hu.1.le (by linarith [hu.2]) (by norm_num)
        nlinarith [abs_nonneg (y1 - y2), abs_nonneg (v1 - v2)]
      have hmul := mul_le_mul
        (div_le_div_of_nonneg_right (h2Fn_bound hTpos hy2 hv2 hu.1.le hu.2) (Real.sqrt_nonneg u))
        hE (norm_nonneg _) (by positivity)
      have hpow_comb : (1 / Real.sqrt u) * u ^ (-(1 / 4 : ℝ)) = u ^ (-(3 / 4 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hu.1.le, ← Real.rpow_add hu.1]
        norm_num
      have hrew : 12000 / T ^ 2 / Real.sqrt u * (5 * D * u ^ (-(1 / 4 : ℝ))) =
          (60000 / T ^ 2 * D) * ((1 / Real.sqrt u) * u ^ (-(1 / 4 : ℝ))) := by ring
      rw [hrew, hpow_comb] at hmul
      exact hmul
    exact (norm_add_le _ _).trans (add_le_add hA hB)
  have heval1 : (∫ u in (0 : ℝ)..(1 / 4), (1000000 / T ^ 3 * D) * u ^ (-(1 / 2 : ℝ))) =
      1000000 / T ^ 3 * D := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    have hpow : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 1 / 2 := by
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.zero_rpow (by norm_num), sub_zero, hpow]
    norm_num
  have heval2 : (∫ u in (0 : ℝ)..(1 / 4), (60000 / T ^ 2 * D) * u ^ (-(3 / 4 : ℝ))) ≤
      240000 / T ^ 2 * D := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    rw [Real.zero_rpow (by norm_num), sub_zero]
    have hpow : (1 / 4 : ℝ) ^ (-(3 / 4 : ℝ) + 1) ≤ 1 := by
      rw [show -(3 / 4 : ℝ) + 1 = 1 / 4 by norm_num]
      exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have hfrac : (1 / 4 : ℝ) ^ (-(3 / 4 : ℝ) + 1) / (-(3 / 4 : ℝ) + 1) ≤ 4 := by
      rw [show -(3 / 4 : ℝ) + 1 = 1 / 4 by norm_num] at hpow ⊢
      linarith
    have hmul := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ 60000 / T ^ 2 * D)
    linarith [show 60000 / T ^ 2 * D * 4 = 240000 / T ^ 2 * D by ring]
  have hadd_eval : (∫ u in (0 : ℝ)..(1 / 4),
      ((1000000 / T ^ 3 * D) * u ^ (-(1 / 2 : ℝ)) + (60000 / T ^ 2 * D) * u ^ (-(3 / 4 : ℝ)))) =
      (∫ u in (0 : ℝ)..(1 / 4), (1000000 / T ^ 3 * D) * u ^ (-(1 / 2 : ℝ))) +
      (∫ u in (0 : ℝ)..(1 / 4), (60000 / T ^ 2 * D) * u ^ (-(3 / 4 : ℝ))) :=
    intervalIntegral.integral_add
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _)
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _)
  have h100 : 1000000 / T ^ 3 * D ≤ 10000 / T ^ 2 * D := by
    have h1 : 1000000 / T ^ 3 ≤ 10000 / T ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hTpos 3) (pow_pos hTpos 2)]
      nlinarith
    exact mul_le_mul_of_nonneg_right h1 hDnn
  linarith [show 10000 / T ^ 2 * D + 240000 / T ^ 2 * D = 250000 / T ^ 2 * D by ring]


end

end Conjectures.TriangleLogSaving.Mbr04Proof
