import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part000
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part001B

-- 来源单元：GammaHexIntegral
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped Real
namespace GammaMeasure.HexPeriod
open intervalIntegral in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem integral_cpow_div_one_add_cpow (a b : ℂ) :
    ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (a - 1) / (1 + (t : ℂ)) ^ (a + b) =
      betaIntegral a b := by
  
  set f : ℝ → ℝ := fun t => t / (1 + t) with hf
  set f' : ℝ → ℝ := fun t => 1 / (1 + t) ^ 2 with hf'
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ioi 0) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp ht])
    have hd : HasDerivAt f (f' t) t := by
      convert (hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) h1 using 1
      · rfl
      · simp only [hf', id]
        ring
    exact hd.hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hx' : 1 + x ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp hx])
    have hy' : 1 + y ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp hy])
    simp only [hf] at hxy
    field_simp at hxy
    linarith
  have himage : f '' Set.Ioi 0 = Set.Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : 0 < t := ht
      refine ⟨by positivity, ?_⟩
      rw [hf, div_lt_one (by linarith)]
      linarith
    · rintro ⟨h0, h1⟩
      refine ⟨u / (1 - u), div_pos h0 (sub_pos.mpr h1), ?_⟩
      have : 1 - u ≠ 0 := ne_of_gt (sub_pos.mpr h1)
      simp only [hf]
      field_simp
      ring
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ => (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (b - 1))
  rw [himage] at key
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    key]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  have ht1 : 0 < 1 + t := by linarith
  have hft : 0 < f t := by simp only [hf]; positivity
  have hcpow (x : ℝ) (hx : 0 < x) (s : ℂ) :
      (x : ℂ) ^ s = Complex.exp (Real.log x * s) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_log hx.le]
  have hlogf : Real.log (f t) = Real.log t - Real.log (1 + t) := by
    simp only [hf]
    exact Real.log_div ht0.ne' ht1.ne'
  have h1f : 1 - f t = (1 + t)⁻¹ := by
    simp only [hf]
    field_simp
    ring
  have habs : |f' t| = Real.exp (-2 * Real.log (1 + t)) := by
    rw [abs_of_pos (by simp only [hf']; positivity),
      show -2 * Real.log (1 + t) = -(Real.log (1 + t) + Real.log (1 + t)) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log ht1]
    simp only [hf']
    ring
  have e2 : (1 + (t : ℂ)) ^ (a + b) = Complex.exp (Real.log (1 + t) * (a + b)) := by
    rw [← hcpow _ ht1]
    push_cast
    rfl
  have e4 : (1 - ((f t : ℝ) : ℂ)) ^ (b - 1) = Complex.exp (-Real.log (1 + t) * (b - 1)) := by
    rw [show (1 - ((f t : ℝ) : ℂ)) = ((1 - f t : ℝ) : ℂ) by push_cast; rfl,
      hcpow _ (by rw [h1f]; positivity), h1f, Real.log_inv]
    push_cast
    rfl
  rw [hcpow _ ht0, e2, hcpow _ hft, e4, habs, Complex.real_smul, Complex.ofReal_exp, hlogf,
    ← Complex.exp_sub, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma gamma_half_sixth_div :
    Real.Gamma (1 / 2) * Real.Gamma (1 / 6) / Real.Gamma (2 / 3) =
      3 * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) ^ 3 / (4 * π) := by
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 6)
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1 : ℝ) / 6 + 1 / 2 = 2 / 3 by norm_num, show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at hdup
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show π * (1 / 3) = π / 3 by ring,
    Real.sin_pi_div_three] at hrefl
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqπ : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have hg23 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hg13 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  rw [Real.Gamma_one_half_eq, div_eq_div_iff hg23.ne' (by positivity)]
  have hπ := Real.pi_pos
  have hs3 : 0 < Real.sqrt 3 := by positivity
  
  have hG : Real.Gamma (2 / 3) * (Real.sqrt 3 * Real.Gamma (1 / 3)) = 2 * π := by
    field_simp at hrefl
    linear_combination hrefl
  
  have h6 : Real.Gamma (1 / 6) * Real.Gamma (2 / 3) =
      Real.Gamma (1 / 3) * 2 ^ (2 / 3 : ℝ) * Real.sqrt π := hdup
  apply mul_right_cancel₀ hg23.ne'
  linear_combination 4 * π * Real.sqrt π * h6 +
    4 * π * Real.Gamma (1 / 3) * (2 : ℝ) ^ (2 / 3 : ℝ) * hsqπ -
    (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) *
      (Real.Gamma (2 / 3) * (Real.sqrt 3 * Real.Gamma (1 / 3)) + 2 * π) * hG +
    (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) ^ 3 * Real.Gamma (2 / 3) ^ 2 * hsq3



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma integral_Ioi_rpow_mul_one_add_rpow :
    ∫ y in Ioi (0 : ℝ), y ^ (-(1 / 2) : ℝ) * (1 + y) ^ (-(2 / 3) : ℝ) =
      Real.Gamma (1 / 2) * Real.Gamma (1 / 6) / Real.Gamma (2 / 3) := by
  have h := integral_cpow_div_one_add_cpow (1 / 2) (1 / 6)
  have hB := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := 1 / 2) (t := 1 / 6) (by norm_num)
    (by norm_num)
  have hcongr :
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 / 2 : ℂ) - 1) / (1 + (t : ℂ)) ^ ((1 / 2 : ℂ) + 1 / 6)
      = ∫ t : ℝ in Ioi 0, ((t ^ (-(1 / 2) : ℝ) * (1 + t) ^ (-(2 / 3) : ℝ) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) ≤ t := le_of_lt ht
    have h1 : (0 : ℝ) ≤ 1 + t := by linarith
    rw [show (1 / 2 : ℂ) - 1 = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) + 1 / 6 = ((2 / 3 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow ht', show (1 : ℂ) + t = ((1 + t : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow h1, Real.rpow_neg h1, ← div_eq_mul_inv]
    push_cast; ring
  rw [hcongr, integral_complex_ofReal] at h
  have hG : betaIntegral (1 / 2) (1 / 6) =
      ((Real.Gamma (1 / 2) * Real.Gamma (1 / 6) / Real.Gamma (2 / 3) : ℝ) : ℂ) := by
    have hg : Complex.Gamma (1 / 2 + 1 / 6) ≠ 0 := by
      rw [show (1 / 2 + 1 / 6 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
      exact_mod_cast (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
    have hB' : betaIntegral (1 / 2) (1 / 6) =
        Complex.Gamma (1 / 2) * Complex.Gamma (1 / 6) / Complex.Gamma (1 / 2 + 1 / 6) := by
      rw [eq_div_iff hg, mul_comm]; exact hB.symm
    rw [hB']
    rw [show (1 / 2 + 1 / 6 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by push_cast; ring]
    simp only [Complex.Gamma_ofReal]
    push_cast; ring
  rw [hG] at h
  exact_mod_cast h


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma integral_Ioi_one_div_sqrt_cube_sub {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi c, 1 / Real.sqrt (u ^ 3 - c ^ 3) =
      1 / (3 * Real.sqrt c) * (Real.Gamma (1 / 2) * Real.Gamma (1 / 6) / Real.Gamma (2 / 3)) := by
  set φ : ℝ → ℝ := fun y => c * (1 + y) ^ ((3 : ℝ)⁻¹) with hφ
  set φ' : ℝ → ℝ := fun y => c * (1 * (3 : ℝ)⁻¹ * (1 + y) ^ ((3 : ℝ)⁻¹ - 1)) with hφ'
  have hcube : ∀ y : ℝ, 0 ≤ 1 + y → ((1 + y) ^ ((3 : ℝ)⁻¹)) ^ 3 = 1 + y := fun y hy => by
    simpa using Real.rpow_inv_natCast_pow hy (n := 3) (by norm_num)
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' y) (Ioi 0) y := by
    intro y hy
    have hy' : (0 : ℝ) < 1 + y := by have := mem_Ioi.mp hy; linarith
    exact ((((hasDerivAt_id y).const_add 1).rpow_const (Or.inl hy'.ne')).const_mul c)
      |>.hasDerivWithinAt
  have hinj : InjOn φ (Ioi 0) := by
    intro x hx y hy hxy
    have h1 := congrArg (fun w => (w / c) ^ 3) hxy
    simp only [hφ, mul_div_cancel_left₀ _ hc.ne'] at h1
    rw [hcube x (by have := mem_Ioi.mp hx; linarith),
      hcube y (by have := mem_Ioi.mp hy; linarith)] at h1
    linarith
  have himg : φ '' Ioi 0 = Ioi c := by
    ext u
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : 1 < (1 + y) ^ ((3 : ℝ)⁻¹) :=
        Real.one_lt_rpow (by have := mem_Ioi.mp hy; linarith) (by norm_num)
      change c < c * (1 + y) ^ ((3 : ℝ)⁻¹)
      nlinarith
    · intro hu
      have hu' : c < u := hu
      refine ⟨(u / c) ^ 3 - 1, ?_, ?_⟩
      · have : 1 < u / c := (one_lt_div hc).mpr hu'
        change 0 < (u / c) ^ 3 - 1
        nlinarith [one_lt_pow₀ this (by norm_num : (3 : ℕ) ≠ 0)]
      · change c * (1 + ((u / c) ^ 3 - 1)) ^ ((3 : ℝ)⁻¹) = u
        rw [show 1 + ((u / c) ^ 3 - 1) = (u / c) ^ 3 by ring]
        have := Real.pow_rpow_inv_natCast (x := u / c) (n := 3) (div_pos (hc.trans hu') hc).le
          (by norm_num)
        simp only [Nat.cast_ofNat] at this
        rw [this]; field_simp
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  rw [← integral_Ioi_rpow_mul_one_add_rpow, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : (0 : ℝ) < y := hy
  have hy1 : (0 : ℝ) < 1 + y := by linarith
  have h3 : φ y ^ 3 - c ^ 3 = c ^ 3 * y := by
    simp only [hφ]; rw [mul_pow, hcube y hy1.le]; ring
  simp only [smul_eq_mul]
  rw [h3, Real.sqrt_mul (by positivity), show c ^ 3 = c ^ 2 * c by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
  simp only [hφ']
  rw [show (3 : ℝ)⁻¹ - 1 = -(2 / 3) by norm_num, Real.rpow_neg hy1.le,
    abs_of_pos (by positivity), Real.rpow_neg hy0.le, ← Real.sqrt_eq_rpow]
  have := Real.sqrt_pos.mpr hc
  have := Real.sqrt_pos.mpr hy0
  field_simp



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integral_Ioi_one_div_sqrt_cube_sub_eq {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi c, 1 / Real.sqrt (u ^ 3 - c ^ 3) =
      (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) ^ 3 / (4 * π * Real.sqrt c) := by
  rw [integral_Ioi_one_div_sqrt_cube_sub hc, gamma_half_sixth_div]
  have := Real.sqrt_pos.mpr hc
  field_simp

end GammaMeasure.HexPeriod

end
end

-- 来源单元：GammaHexLattice
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
open Complex PeriodPair MeasureTheory Set Filter Topology LSG.Weierstrass
open scoped Real ComplexConjugate
namespace GammaMeasure.HexPeriod


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure HalfPeriods where
  
  ω₁ : ℂ
  
  ω₃ : ℂ
  
  ω₁_ne_zero : ω₁ ≠ 0
  
  im_div_pos : 0 < (ω₃ / ω₁).im

namespace HalfPeriods

variable (H : HalfPeriods)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ω₂ : ℂ := -H.ω₁ - H.ω₃


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem linearIndependent_two_mul :
    LinearIndependent ℝ ![2 * H.ω₁, 2 * H.ω₃] := by
  refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
  have h1 := H.ω₁_ne_zero
  have key : (s : ℂ) + t * (H.ω₃ / H.ω₁) = 0 := by
    have : (2 * H.ω₁) * ((s : ℂ) + t * (H.ω₃ / H.ω₁)) = 0 := by
      rw [← hst]; simp only [Complex.real_smul]; field_simp
    simpa [h1] using this
  have hi := congrArg Complex.im key
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add,
    Complex.zero_im] at hi
  have ht : t = 0 := by
    rcases mul_eq_zero.mp hi with h | h
    · exact h
    · exact absurd h (ne_of_gt H.im_div_pos)
  subst ht
  simpa using key


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def periodPair : PeriodPair := ⟨2 * H.ω₁, 2 * H.ω₃, H.linearIndependent_two_mul⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem periodPair_ω₁ : H.periodPair.ω₁ = 2 * H.ω₁ := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem periodPair_ω₂ : H.periodPair.ω₂ = 2 * H.ω₃ := rfl


abbrev lattice : Submodule ℤ ℂ := H.periodPair.lattice


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def halfPeriod : ℕ → ℂ
  | 1 => H.ω₁
  | 2 => H.ω₂
  | 3 => H.ω₃
  | _ => 0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem halfPeriod_one : H.halfPeriod 1 = H.ω₁ := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem halfPeriod_two : H.halfPeriod 2 = H.ω₂ := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem halfPeriod_three : H.halfPeriod 3 = H.ω₃ := rfl


abbrev weierstrassP (z : ℂ) : ℂ := ℘[H.periodPair] z

abbrev derivWeierstrassP (z : ℂ) : ℂ := ℘'[H.periodPair] z

abbrev g₂ : ℂ := H.periodPair.g₂

abbrev g₃ : ℂ := H.periodPair.g₃


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def e (j : ℕ) : ℂ := H.weierstrassP (H.halfPeriod j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mem_lattice_iff {z : ℂ} : z ∈ H.lattice ↔ ∃ m n : ℤ, z = 2 * m * H.ω₁ + 2 * n * H.ω₃ := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by simp; ring⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by simp; ring⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem two_mul_ω₁_mem : 2 * H.ω₁ ∈ H.lattice := H.periodPair.ω₁_mem_lattice

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem two_mul_ω₃_mem : 2 * H.ω₃ ∈ H.lattice := H.periodPair.ω₂_mem_lattice

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem two_mul_ω₂_mem : 2 * H.ω₂ ∈ H.lattice := by
  have : 2 * H.ω₂ = -(2 * H.ω₁) - 2 * H.ω₃ := by simp [ω₂]; ring
  rw [this]
  exact sub_mem (neg_mem H.two_mul_ω₁_mem) H.two_mul_ω₃_mem


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem two_mul_halfPeriod_mem {j : ℕ} (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    2 * H.halfPeriod j ∈ H.lattice := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  exacts [H.two_mul_ω₁_mem, H.two_mul_ω₂_mem, H.two_mul_ω₃_mem]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem halfPeriod_notMem {j : ℕ} (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    H.halfPeriod j ∉ H.lattice := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · simpa using H.periodPair.ω₁_div_two_notMem_lattice
  · intro h
    have h' : ((-1 / 2 : ℚ) : ℂ) * H.periodPair.ω₁ + ((-1 / 2 : ℚ) : ℂ) * H.periodPair.ω₂ ∈
        H.periodPair.lattice := by
      convert h using 1; simp [ω₂]; ring
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice).mp h'
    norm_num at this
  · simpa using H.periodPair.ω₂_div_two_notMem_lattice


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weierstrassP_add_two_mul_halfPeriod (z : ℂ) {j : ℕ}
    (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    H.weierstrassP (z + 2 * H.halfPeriod j) = H.weierstrassP z :=
  H.periodPair.weierstrassP_add_coe z ⟨_, H.two_mul_halfPeriod_mem hj⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem derivWeierstrassP_halfPeriod {j : ℕ} (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    H.derivWeierstrassP (H.halfPeriod j) = 0 := by
  have h1 := H.periodPair.derivWeierstrassP_add_coe (-H.halfPeriod j)
    ⟨_, H.two_mul_halfPeriod_mem hj⟩
  have h2 := H.periodPair.derivWeierstrassP_neg (H.halfPeriod j)
  simp only at h1
  rw [show -H.halfPeriod j + 2 * H.halfPeriod j = H.halfPeriod j by ring, h2] at h1
  exact CharZero.eq_neg_self_iff.mp h1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e_root_cubic {j : ℕ} (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    4 * H.e j ^ 3 - H.g₂ * H.e j - H.g₃ = 0 := by
  have h := H.periodPair.derivWeierstrassP_sq (H.halfPeriod j) (H.halfPeriod_notMem hj)
  have h0 := H.derivWeierstrassP_halfPeriod hj
  simp only [HalfPeriods.derivWeierstrassP] at h0
  rw [h0] at h
  simp only [e, HalfPeriods.weierstrassP]
  linear_combination -h


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma e_ne_of_halfPeriod_add_not_mem {j k : ℕ} (hj : j ∈ ({1, 2, 3} : Finset ℕ))
    (hk : k ∈ ({1, 2, 3} : Finset ℕ))
    (hjk : H.halfPeriod k + H.halfPeriod j ∉ H.lattice) : H.e k ≠ H.e j :=
  by
    intro he
    rcases (weierstrassP_eq_iff H.periodPair (H.halfPeriod_notMem hj)
      (H.halfPeriod_notMem hk)).mp he with hm | hm
    · have := add_mem hm (H.two_mul_halfPeriod_mem hj)
      exact hjk (by convert this using 1; ring)
    · exact hjk hm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e_distinct : H.e 1 ≠ H.e 2 ∧ H.e 2 ≠ H.e 3 ∧ H.e 1 ≠ H.e 3 := by
  have hneg : ∀ j ∈ ({1, 2, 3} : Finset ℕ), -H.halfPeriod j ∉ H.lattice := fun j hj h =>
    H.halfPeriod_notMem hj (by simpa using neg_mem h)
  refine ⟨H.e_ne_of_halfPeriod_add_not_mem (j := 2) (k := 1) (by simp) (by simp) ?_,
    H.e_ne_of_halfPeriod_add_not_mem (j := 3) (k := 2) (by simp) (by simp) ?_,
    H.e_ne_of_halfPeriod_add_not_mem (j := 3) (k := 1) (by simp) (by simp) ?_⟩
  · rw [show H.halfPeriod 1 + H.halfPeriod 2 = -H.halfPeriod 3 by simp [ω₂]; ring]
    exact hneg 3 (by simp)
  · rw [show H.halfPeriod 2 + H.halfPeriod 3 = -H.halfPeriod 1 by simp [ω₂]]
    exact hneg 1 (by simp)
  · rw [show H.halfPeriod 1 + H.halfPeriod 3 = -H.halfPeriod 2 by simp [ω₂]; ring]
    exact hneg 2 (by simp)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e_sum : H.e 1 + H.e 2 + H.e 3 = 0 := by
  obtain ⟨h12, h23, h13⟩ := H.e_distinct
  have r1 := H.e_root_cubic (j := 1) (by simp)
  have r2 := H.e_root_cubic (j := 2) (by simp)
  have r3 := H.e_root_cubic (j := 3) (by simp)
  
  have a12 : 4 * (H.e 1 ^ 2 + H.e 1 * H.e 2 + H.e 2 ^ 2) = H.g₂ := by
    have : (H.e 1 - H.e 2) * (4 * (H.e 1 ^ 2 + H.e 1 * H.e 2 + H.e 2 ^ 2) - H.g₂) = 0 := by
      linear_combination r1 - r2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h12
    · linear_combination h
  have a13 : 4 * (H.e 1 ^ 2 + H.e 1 * H.e 3 + H.e 3 ^ 2) = H.g₂ := by
    have : (H.e 1 - H.e 3) * (4 * (H.e 1 ^ 2 + H.e 1 * H.e 3 + H.e 3 ^ 2) - H.g₂) = 0 := by
      linear_combination r1 - r3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h13
    · linear_combination h
  have : (H.e 2 - H.e 3) * (4 * (H.e 1 + H.e 2 + H.e 3)) = 0 := by
    linear_combination a12 - a13
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) h23
  · linear_combination h / 4


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma four_mul_e_sq_add_eq_g₂ : 4 * (H.e 1 ^ 2 + H.e 1 * H.e 2 + H.e 2 ^ 2) = H.g₂ := by
  obtain ⟨h12, -, -⟩ := H.e_distinct
  have r1 := H.e_root_cubic (j := 1) (by simp)
  have r2 := H.e_root_cubic (j := 2) (by simp)
  have : (H.e 1 - H.e 2) * (4 * (H.e 1 ^ 2 + H.e 1 * H.e 2 + H.e 2 ^ 2) - H.g₂) = 0 := by
    linear_combination r1 - r2
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) h12
  · linear_combination h


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g₂_eq_e : H.g₂ = 2 * (H.e 1 ^ 2 + H.e 2 ^ 2 + H.e 3 ^ 2) ∧
    H.g₂ = -4 * (H.e 2 * H.e 3 + H.e 3 * H.e 1 + H.e 1 * H.e 2) := by
  have hs := H.e_sum
  have hg := H.four_mul_e_sq_add_eq_g₂
  have h3 : H.e 3 = -H.e 1 - H.e 2 := by linear_combination hs
  rw [h3] at ⊢
  constructor <;> linear_combination -hg


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g₃_eq_e : H.g₃ = 4 * H.e 1 * H.e 2 * H.e 3 ∧
    H.g₃ = 4 / 3 * (H.e 1 ^ 3 + H.e 2 ^ 3 + H.e 3 ^ 3) := by
  have hs := H.e_sum
  have hg := H.four_mul_e_sq_add_eq_g₂
  have r1 := H.e_root_cubic (j := 1) (by simp)
  have h3 : H.e 3 = -H.e 1 - H.e 2 := by linear_combination hs
  rw [h3]
  constructor
  · linear_combination -r1 + H.e 1 * hg
  · linear_combination -r1 + H.e 1 * hg


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cubic_eq_mul (x : ℂ) :
    4 * x ^ 3 - H.g₂ * x - H.g₃ = 4 * (x - H.e 1) * (x - H.e 2) * (x - H.e 3) := by
  have hs := H.e_sum
  have h2 := (H.g₂_eq_e).2
  have h3 := (H.g₃_eq_e).1
  rw [h2, h3]
  linear_combination (4 * x ^ 2) * hs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem derivWeierstrassP_sq_eq_prod {z : ℂ} (hz : z ∉ H.lattice) :
    H.derivWeierstrassP z ^ 2 = 4 * (H.weierstrassP z - H.e 1) *
      (H.weierstrassP z - H.e 2) * (H.weierstrassP z - H.e 3) := by
  rw [H.periodPair.derivWeierstrassP_sq z hz, H.cubic_eq_mul]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def IsEquianharmonic : Prop :=
  H.ω₁.im = 0 ∧ 0 < H.ω₁.re ∧ H.ω₃ = cexp (π * I / 3) * H.ω₁


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exp_pi_I_div_three_eq : cexp (π * I / 3) = (1 + Real.sqrt 3 * I) / 2 := by
  rw [show (π : ℂ) * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weierstrassP_mul_of_lattice_invariant (c : ℂ) (hc : c ≠ 0)
    (hinv : ∀ z, z ∈ H.lattice ↔ z / c ∈ H.lattice) (z : ℂ) :
    H.weierstrassP (c * z) = c⁻¹ ^ 2 * H.weierstrassP z := by
  have h : LSG.CM.IsLatUnit H.periodPair c := ⟨hc,
    fun w hw ↦ (hinv _).2 (by simpa [hc] using hw),
    fun w hw ↦ by simpa [div_eq_inv_mul] using (hinv w).1 hw⟩
  simpa [inv_pow] using LSG.CM.weierstrassP_mul _ h z

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weierstrassP_real (hinv : ∀ z, z ∈ H.lattice → conj z ∈ H.lattice) (t : ℝ) :
    (H.weierstrassP t).im = 0 := by
  let e : H.lattice ≃ H.lattice := {
    toFun := fun z ↦ ⟨conj z, hinv z z.property⟩
    invFun := fun z ↦ ⟨conj z, hinv z z.property⟩
    left_inv := fun z ↦ Subtype.ext (by simp)
    right_inv := fun z ↦ Subtype.ext (by simp) }
  apply Complex.conj_eq_iff_im.mp
  change conj (∑' w : H.lattice, (1 / ((t : ℂ) - w) ^ 2 - 1 / (w : ℂ) ^ 2)) = _
  rw [Complex.conj_tsum]
  simp only [map_sub, map_div₀, map_one, map_pow, conj_ofReal]
  exact e.tsum_eq (fun w : H.lattice ↦ 1 / ((t : ℂ) - w) ^ 2 - 1 / (w : ℂ) ^ 2)




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hasDerivAt_re_weierstrassP_comp {γ : ℝ → ℂ} {v : ℂ} (hv : ‖v‖ = 1)
    (hγ : ∀ t, HasDerivAt γ v t) {α β : ℝ}
    (hL : ∀ t ∈ Ioo α β, γ t ∉ H.lattice ∧ 2 * γ t ∉ H.lattice)
    (hR : ∀ t ∈ Ioo α β, (H.weierstrassP (γ t)).im = 0) {t : ℝ} (ht : t ∈ Ioo α β) :
    HasDerivAt (fun s => (H.weierstrassP (γ s)).re) (H.derivWeierstrassP (γ t) * v).re t ∧
      (H.derivWeierstrassP (γ t) * v).re ≠ 0 ∧
      |(H.derivWeierstrassP (γ t) * v).re| = 2 * Real.sqrt
        ‖(H.weierstrassP (γ t) - H.e 1) * (H.weierstrassP (γ t) - H.e 2) *
          (H.weierstrassP (γ t) - H.e 3)‖ := by
  obtain ⟨h1, h2⟩ := hL t ht
  have hF : HasDerivAt (fun s => H.weierstrassP (γ s)) (H.derivWeierstrassP (γ t) * v) t :=
    (hasDerivAt_weierstrassP H.periodPair h1).comp t (hγ t)
  set D := H.derivWeierstrassP (γ t) * v with hD
  have hre : HasDerivAt (fun s => (H.weierstrassP (γ s)).re) D.re t := by
    exact (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t hF
  have him : HasDerivAt (fun s => (H.weierstrassP (γ s)).im) D.im t := by
    exact (Complex.imCLM.hasFDerivAt).comp_hasDerivAt t hF
  have him0 : D.im = 0 := by
    have hc : HasDerivAt (fun s => (H.weierstrassP (γ s)).im) 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hR s hs
    exact him.unique hc
  have hnorm : ‖D‖ = |D.re| := (Complex.abs_re_eq_norm.mpr him0).symm
  have hP : H.derivWeierstrassP (γ t) ≠ 0 :=
    derivWeierstrassP_ne_zero H.periodPair h2
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hD0 : D ≠ 0 := mul_ne_zero hP hv0
  refine ⟨hre, ?_, ?_⟩
  · intro h0; apply hD0; rw [← norm_eq_zero, hnorm, h0, abs_zero]
  · have hsq := H.derivWeierstrassP_sq_eq_prod h1
    have hn : |D.re| ^ 2 = 4 * ‖(H.weierstrassP (γ t) - H.e 1) *
        (H.weierstrassP (γ t) - H.e 2) * (H.weierstrassP (γ t) - H.e 3)‖ := by
      rw [← hnorm, hD, norm_mul, hv, mul_one, ← norm_pow, hsq,
        show ∀ x y z : ℂ, 4 * x * y * z = 4 * (x * y * z) by intros; ring, norm_mul]
      norm_num
    rw [← Real.sqrt_sq (abs_nonneg D.re), hn, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem continuousAt_re_weierstrassP_comp {γ : ℝ → ℂ} {v : ℂ} (hγ : ∀ t, HasDerivAt γ v t)
    {t : ℝ} (ht : γ t ∉ H.lattice) : ContinuousAt (fun s => (H.weierstrassP (γ s)).re) t :=
  Complex.continuous_re.continuousAt.comp
    ((hasDerivAt_weierstrassP H.periodPair ht).comp t (hγ t)).continuousAt

end HalfPeriods

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tendsto_re_weierstrassP_ofReal_nhdsGT_zero (L : PeriodPair) :
    Tendsto (fun t : ℝ => (℘[L] (t : ℂ)).re) (𝓝[>] 0) atTop := by
  have hg : ContinuousAt (fun x : ℂ ↦ ℘[L] x - 1 / (x - 0) ^ 2) 0 := by
    simp_rw [sub_zero, weierstrassP_eq_except_zero L, add_sub_cancel_right]
    exact continuousAt_weierstrassPExcept_zero L
  have h1 : ContinuousAt (fun t : ℝ => ℘[L] t - 1 / ((t : ℂ) - 0) ^ 2) 0 :=
    hg.comp_of_eq Complex.continuous_ofReal.continuousAt (by simp)
  obtain ⟨C, hgc⟩ : ∃ C, Tendsto (fun t : ℝ => (℘[L] t - 1 / ((t : ℂ) - 0) ^ 2).re)
      (𝓝[>] 0) (𝓝 C) :=
    ⟨_, (Complex.continuous_re.continuousAt.comp h1).tendsto.mono_left nhdsWithin_le_nhds⟩
  have hinf : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) (𝓝[>] 0) atTop := by
    have := (tendsto_pow_atTop (two_ne_zero)).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    simpa [Function.comp_def, inv_pow] using this
  refine (hinf.atTop_add hgc).congr' ?_
  filter_upwards with t
  have : (1 / ((t : ℂ) - 0) ^ 2) = (((t ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  simp only [this, sub_re, ofReal_re]
  ring

end GammaMeasure.HexPeriod

end
end

-- 来源单元：GammaHexPeriod
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section

namespace GammaMeasure.HexPeriod


open Set Filter Topology


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem injOn_Icc_of_hasDerivAt_ne_zero {f f' : ℝ → ℝ} {α β : ℝ} (hc : ContinuousOn f (Icc α β))
    (hd : ∀ t ∈ Ioo α β, HasDerivAt f (f' t) t) (hne : ∀ t ∈ Ioo α β, f' t ≠ 0) :
    InjOn f (Icc α β) := by
  have key : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, x < y → f x ≠ f y := by
    intro x hx y hy hxy hfxy
    obtain ⟨c, hc', hc0⟩ := exists_hasDerivAt_eq_zero hxy (hc.mono (Icc_subset_Icc hx.1 hy.2))
      hfxy (fun t ht => hd t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩)
    exact hne c ⟨hx.1.trans_lt hc'.1, hc'.2.trans_le hy.2⟩ hc0
  intro x hx y hy hxy
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with h | h
  · exact key x hx y hy h hxy
  · exact key y hy x hx h hxy.symm


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem image_Ioo_of_strictAntiOn_Icc {f : ℝ → ℝ} {lo hi y : ℝ}
    (hc : ContinuousOn f (Icc lo hi)) (ha : StrictAntiOn f (Icc lo hi)) (hy : y ∈ Icc lo hi) :
    f '' Ioo lo y = Ioo (f y) (f lo) := by
  have hlo : lo ∈ Icc lo hi := ⟨le_rfl, hy.1.trans hy.2⟩
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    have htI : t ∈ Icc lo hi := ⟨ht.1.le, ht.2.le.trans hy.2⟩
    exact ⟨ha htI hy ht.2, ha hlo htI ht.1⟩
  · intro hu
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' hy.1 (hc.mono (Icc_subset_Icc le_rfl hy.2))
      ⟨hu.1.le, hu.2.le⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    · rintro rfl; exact hu.2.ne rfl
    · rintro rfl; exact hu.1.ne' rfl


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem image_Ioo_of_strictMonoOn_Icc {f : ℝ → ℝ} {lo hi y : ℝ}
    (hc : ContinuousOn f (Icc lo hi)) (ha : StrictMonoOn f (Icc lo hi)) (hy : y ∈ Icc lo hi) :
    f '' Ioo lo y = Ioo (f lo) (f y) := by
  have hlo : lo ∈ Icc lo hi := ⟨le_rfl, hy.1.trans hy.2⟩
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    have htI : t ∈ Icc lo hi := ⟨ht.1.le, ht.2.le.trans hy.2⟩
    exact ⟨ha hlo htI ht.1, ha htI hy ht.2⟩
  · intro hu
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hy.1 (hc.mono (Icc_subset_Icc le_rfl hy.2))
      ⟨hu.1.le, hu.2.le⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    · rintro rfl; exact hu.1.ne rfl
    · rintro rfl; exact hu.2.ne rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem strictAntiOn_Ioc_of_tendsto_atTop {f f' : ℝ → ℝ} {c : ℝ}
    (hcont : ∀ t ∈ Ioc 0 c, ContinuousAt f t) (hd : ∀ t ∈ Ioo 0 c, HasDerivAt f (f' t) t)
    (hne : ∀ t ∈ Ioo 0 c, f' t ≠ 0) (hlim : Tendsto f (𝓝[>] 0) atTop) :
    StrictAntiOn f (Ioc 0 c) ∧ ∀ x ∈ Ioc 0 c, f '' Ioo 0 x = Ioi (f x) := by
  
  have hanti : ∀ ε ∈ Ioo 0 c, f c ≤ f ε → StrictAntiOn f (Icc ε c) := by
    intro ε hε hfε
    have hcI : ContinuousOn f (Icc ε c) := fun t ht =>
      (hcont t ⟨hε.1.trans_le ht.1, ht.2⟩).continuousWithinAt
    exact hcI.strictAntiOn_of_injOn_Icc hε.2.le hfε (injOn_Icc_of_hasDerivAt_ne_zero hcI
      (fun t ht => hd t ⟨hε.1.trans ht.1, ht.2⟩) (fun t ht => hne t ⟨hε.1.trans ht.1, ht.2⟩))
  
  have hsmall : ∀ M : ℝ, ∀ s > 0, ∃ ε ∈ Ioo 0 s, M < f ε := by
    intro M s hs
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), M < f t := hlim.eventually (eventually_gt_atTop M)
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 s := Ioo_mem_nhdsGT hs
    obtain ⟨ε, h1, h2⟩ := (h1.and h2).exists
    exact ⟨ε, h2, h1⟩
  have hSA : StrictAntiOn f (Ioc 0 c) := by
    intro s hs t ht hst
    obtain ⟨ε, hε, hfε⟩ := hsmall (f c) s hs.1
    have hεc : ε ∈ Ioo 0 c := ⟨hε.1, hε.2.trans_le hs.2⟩
    exact hanti ε hεc hfε.le ⟨hε.2.le, hs.2⟩ ⟨hε.2.le.trans hst.le, ht.2⟩ hst
  refine ⟨hSA, fun x hx => ?_⟩
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact hSA ⟨ht.1, ht.2.le.trans hx.2⟩ hx ht.2
  · intro hu
    obtain ⟨ε, hε, hfε⟩ := hsmall u x hx.1
    have hcI : ContinuousOn f (Icc ε x) := fun t ht =>
      (hcont t ⟨hε.1.trans_le ht.1, ht.2.trans hx.2⟩).continuousWithinAt
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' hε.2.le hcI ⟨(mem_Ioi.mp hu).le, hfε.le⟩
    refine ⟨t, ⟨hε.1.trans_le ht.1, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    rintro rfl; exact (mem_Ioi.mp hu).ne rfl


open Set

open MeasureTheory



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem integral_image_one_div_sqrt {s : Set ℝ} (hs : MeasurableSet s) {f f' Q : ℝ → ℝ}
    (hf : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x) (hinj : InjOn f s)
    (hQ : ∀ x ∈ s, 0 < Q (f x)) (hd : ∀ x ∈ s, |f' x| = 2 * Real.sqrt (Q (f x))) :
    ∫ u in f '' s, 1 / Real.sqrt (Q u) = 2 * volume.real s := by
  rw [integral_image_eq_integral_abs_deriv_smul hs hf hinj]
  rw [setIntegral_congr_fun hs (g := fun _ => (2 : ℝ)) (fun x hx => ?_)]
  · rw [setIntegral_const, smul_eq_mul, mul_comm]
  · have := Real.sqrt_pos.mpr (hQ x hx)
    simp only [smul_eq_mul]
    rw [hd x hx]
    field_simp



open Complex PeriodPair MeasureTheory Set Filter Topology LSG.Weierstrass
open scoped Real
namespace HalfPeriods

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma false_of_eq_int_mul_of_lt {c t : ℝ} (hc : 0 < c) {m : ℤ} (h : t = m * c)
    (h0 : 0 < t) (h1 : t < c) : False := by
  subst h
  have hm0 : (0 : ℝ) < m := by
    by_contra hh; rw [not_lt] at hh; nlinarith
  have hm1 : (m : ℝ) < 1 := by
    by_contra hh; rw [not_lt] at hh; nlinarith
  have : (0 : ℤ) < m := by exact_mod_cast hm0
  have : m < 1 := by exact_mod_cast hm1
  omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma mem_lattice_iff_div_rho {H : HalfPeriods} (h3 : H.ω₃ = cexp (π * I / 3) * H.ω₁) :
    ∀ z, z ∈ H.lattice ↔ z / cexp (π * I / 3) ∈ H.lattice := by
  set ρ := cexp (π * I / 3) with hρ
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hρ2 : ρ ^ 2 = ρ - 1 := by
    rw [hρ, exp_pi_I_div_three_eq]; ring_nf; rw [I_sq, hs]; ring
  have hρ0 : ρ ≠ 0 := Complex.exp_ne_zero _
  have hρi : ρ⁻¹ = 1 - ρ := by
    apply inv_eq_of_mul_eq_one_right; linear_combination -hρ2
  intro z
  simp only [H.mem_lattice_iff, h3]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m + n, -m, ?_⟩
    rw [div_eq_mul_inv, hρi]; push_cast; linear_combination (-2 * n * H.ω₁) * hρ2
  · rintro ⟨m, n, hmn⟩
    refine ⟨-n, m + n, ?_⟩
    have : z = ρ * (2 * m * H.ω₁ + 2 * n * (ρ * H.ω₁)) := by rw [← hmn]; field_simp
    rw [this]; push_cast; linear_combination (2 * n * H.ω₁) * hρ2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma equianharmonic_e {H : HalfPeriods} (h3 : H.ω₃ = cexp (π * I / 3) * H.ω₁) :
    H.e 3 = -cexp (π * I / 3) * H.e 1 ∧ H.e 2 = (cexp (π * I / 3) - 1) * H.e 1 := by
  set ρ := cexp (π * I / 3) with hρ
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hρ2 : ρ ^ 2 = ρ - 1 := by
    rw [hρ, exp_pi_I_div_three_eq]; ring_nf; rw [I_sq, hs]; ring
  have hρ0 : ρ ≠ 0 := Complex.exp_ne_zero _
  have hρi : ρ⁻¹ = 1 - ρ := by
    apply inv_eq_of_mul_eq_one_right; linear_combination -hρ2
  have hp := H.weierstrassP_mul_of_lattice_invariant ρ hρ0 (mem_lattice_iff_div_rho h3)
  have e3 : H.e 3 = ρ⁻¹ ^ 2 * H.e 1 := by
    rw [HalfPeriods.e, HalfPeriods.e, HalfPeriods.halfPeriod_three, HalfPeriods.halfPeriod_one,
      h3, hp]
  have e2 : H.e 2 = ρ⁻¹ ^ 2 * H.e 3 := by
    have h1 := hp (ρ * H.ω₁)
    have hper : H.weierstrassP (ρ * (ρ * H.ω₁)) = H.weierstrassP H.ω₂ := by
      have hz : ρ * (ρ * H.ω₁) = -H.ω₂ - 2 * H.halfPeriod 1 := by
        rw [HalfPeriods.halfPeriod_one, HalfPeriods.ω₂, h3]; linear_combination H.ω₁ * hρ2
      have := H.weierstrassP_add_two_mul_halfPeriod (-H.ω₂ - 2 * H.halfPeriod 1) (j := 1)
        (by simp)
      rw [hz, ← this, show -H.ω₂ - 2 * H.halfPeriod 1 + 2 * H.halfPeriod 1 = -H.ω₂ by ring]
      exact H.periodPair.weierstrassP_neg H.ω₂
    have : H.e 3 = H.weierstrassP (ρ * H.ω₁) := by
      rw [HalfPeriods.e, HalfPeriods.halfPeriod_three, h3]
    rw [this, ← h1, hper]; rfl
  have hsq : ρ⁻¹ ^ 2 = -ρ := by rw [hρi]; linear_combination hρ2
  rw [hsq] at e2 e3
  refine ⟨e3, ?_⟩
  rw [e2, e3]; linear_combination (H.e 1) * hρ2



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem IsEquianharmonic.roots {H : HalfPeriods} (h : H.IsEquianharmonic) :
    H.e 1 = cexp (2 * π * I / 3) * H.e 3 ∧ H.e 1 = cexp (-(2 * π * I / 3)) * H.e 2 ∧
      H.e 1 = (Real.Gamma (1 / 3) : ℂ) ^ 6 / ((2 : ℂ) ^ (14 / 3 : ℂ) * π ^ 2 * H.ω₁ ^ 2) := by
  obtain ⟨h1im, h1re, h3⟩ := h
  obtain ⟨e3, e2⟩ := equianharmonic_e h3
  set ρ := cexp (π * I / 3) with hρ
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hρ2 : ρ ^ 2 = ρ - 1 := by
    rw [hρ, exp_pi_I_div_three_eq]; ring_nf; rw [I_sq, hs]; ring
  have hρ0 : ρ ≠ 0 := Complex.exp_ne_zero _
  have hA : cexp (2 * π * I / 3) = ρ ^ 2 := by
    rw [hρ, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hB : cexp (-(2 * π * I / 3)) = -ρ := by
    have h1 : cexp (-(2 * π * I / 3)) * ρ ^ 2 = 1 := by
      rw [← hA, ← Complex.exp_add]; simp
    have h2 : ρ ^ 2 * (-ρ) = 1 := by linear_combination (-(ρ + 1)) * hρ2
    exact mul_right_cancel₀ (pow_ne_zero 2 hρ0) (by rw [h1]; linear_combination -h2)
  refine ⟨by rw [hA, e3]; linear_combination (H.e 1 * (ρ + 1)) * hρ2,
    by rw [hB, e2]; linear_combination (H.e 1) * hρ2, ?_⟩
  
  set a := H.ω₁.re with ha_def
  have ha : 0 < a := h1re
  have hω₁ : H.ω₁ = (a : ℂ) := Complex.ext rfl (by simp [h1im])
  have hρv : ρ = (1 + Real.sqrt 3 * I) / 2 := by rw [hρ]; exact exp_pi_I_div_three_eq
  have hs3 : 0 < Real.sqrt 3 := by positivity
  
  have hcoord : ∀ z ∈ H.lattice, ∃ n : ℤ, z.im = n * (a * Real.sqrt 3) ∧
      (z.im = 0 → ∃ m : ℤ, z.re = m * (2 * a)) := by
    intro z hz
    obtain ⟨m, n, rfl⟩ := H.mem_lattice_iff.mp hz
    rw [h3, hω₁, hρv]
    refine ⟨n, by simp; ring, fun h0 => ⟨m, ?_⟩⟩
    have hn0 : (n : ℝ) = 0 := by
      simp only [add_im, mul_im, mul_re, re_ofNat, intCast_re, im_ofNat, intCast_im, mul_zero,
          sub_zero, ofReal_im, zero_mul, add_zero, ofReal_re, div_ofNat_re, add_re, one_re,
          I_re, I_im, mul_one, sub_self, one_div, div_ofNat_im, one_im, zero_add, mul_eq_zero,
          OfNat.ofNat_ne_zero, Int.cast_eq_zero, false_or, div_eq_zero_iff, Nat.ofNat_nonneg,
          Real.sqrt_eq_zero, or_self] at h0
      rcases h0 with h | h
      · simp [h]
      · exact absurd h ha.ne'
    simp [hn0]; ring
  have hinv : ∀ z, z ∈ H.periodPair.lattice → (starRingEnd ℂ) z ∈ H.periodPair.lattice := by
    intro z hz
    obtain ⟨m, n, rfl⟩ := H.mem_lattice_iff.mp hz
    refine H.mem_lattice_iff.mpr ⟨m + n, -n, ?_⟩
    have hcρ : (starRingEnd ℂ) ρ = 1 - ρ := by
      rw [hρv, map_div₀, map_add, map_one, map_mul, conj_ofReal, conj_I, map_ofNat]; ring
    rw [h3, hω₁]
    simp only [map_add, map_mul, conj_ofReal, map_intCast, map_ofNat, hcρ]
    push_cast; ring
  have hR : ∀ t : ℝ, (H.weierstrassP (t : ℂ)).im = 0 := fun t =>
    H.weierstrassP_real hinv t
  have hnotR : ∀ t : ℝ, 0 < t → t < 2 * a → (t : ℂ) ∉ H.lattice := by
    intro t ht0 ht1 hm
    obtain ⟨-, -, hm⟩ := hcoord _ hm
    obtain ⟨m, hm⟩ := hm (by simp)
    have hm' : t = m * (2 * a) := by simpa using hm
    exact false_of_eq_int_mul_of_lt (by linarith) hm' ht0 ht1
  set f : ℝ → ℝ := fun s => (H.weierstrassP (s : ℂ)).re with hf
  have hL : ∀ t ∈ Ioo 0 a, (t : ℂ) ∉ H.lattice ∧ 2 * (t : ℂ) ∉ H.lattice := fun t ht =>
    ⟨hnotR t ht.1 (by linarith [ht.2]), by
      have := hnotR (2 * t) (by linarith [ht.1]) (by linarith [ht.2])
      push_cast at this; exact this⟩
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := fun t => by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hPF : ∀ t ∈ Ioo 0 a, HasDerivAt f (H.derivWeierstrassP (t : ℂ) * 1).re t ∧
      (H.derivWeierstrassP (t : ℂ) * 1).re ≠ 0 ∧
      |(H.derivWeierstrassP (t : ℂ) * 1).re| = 2 * Real.sqrt
        ‖(H.weierstrassP (t : ℂ) - H.e 1) * (H.weierstrassP (t : ℂ) - H.e 2) *
          (H.weierstrassP (t : ℂ) - H.e 3)‖ :=
    fun t ht => H.hasDerivAt_re_weierstrassP_comp (by simp) hγ hL (fun t _ => hR t) ht
  have hcont : ∀ t ∈ Ioc 0 a, ContinuousAt f t := fun t ht =>
    H.continuousAt_re_weierstrassP_comp hγ (hnotR t ht.1 (by linarith [ht.2]))
  obtain ⟨hSA, himg⟩ := strictAntiOn_Ioc_of_tendsto_atTop (c := a) hcont
    (fun t ht => (hPF t ht).1) (fun t ht => (hPF t ht).2.1)
    (tendsto_re_weierstrassP_ofReal_nhdsGT_zero H.periodPair)
  set c := (H.e 1).re with hc_def
  have he1 : H.e 1 = (c : ℂ) := by
    refine Complex.ext rfl ?_
    have := hR a
    simpa [HalfPeriods.e, hω₁] using this
  have hfa : f a = c := by simp [hf, hc_def, HalfPeriods.e, hω₁]
  have hc0 : c ≠ 0 := by
    intro h0
    obtain ⟨-, -, d13⟩ := H.e_distinct
    apply d13; rw [e3, he1, h0]; simp
  have himρ : ∀ t : ℝ, (ρ * (t : ℂ)).im = Real.sqrt 3 / 2 * t := fun t => by
    rw [hρv]; simp
  have hcpos : 0 < c := by
    by_contra hneg
    have hneg' : c < 0 := lt_of_le_of_ne (not_lt.mp hneg) hc0
    have h0 : (0 : ℝ) ∈ f '' Ioo 0 a := by rw [himg a ⟨ha, le_rfl⟩, hfa]; exact hneg'
    obtain ⟨t0, ht0, hft0⟩ := h0
    have hP0 : H.weierstrassP (t0 : ℂ) = 0 := Complex.ext hft0 (hR t0)
    have hnt0 : (t0 : ℂ) ∉ H.lattice := (hL t0 ht0).1
    
    have himpos : ∀ z ∈ H.lattice, z.im = Real.sqrt 3 / 2 * t0 ∨
        z.im = -(Real.sqrt 3 / 2 * t0) → False := by
      intro z hz hzim
      obtain ⟨n, hn, -⟩ := hcoord z hz
      rcases hzim with h | h
      · have : Real.sqrt 3 * t0 = Real.sqrt 3 * (n * (2 * a)) := by linarith
        exact false_of_eq_int_mul_of_lt (by linarith) (mul_left_cancel₀ hs3.ne' this) ht0.1
          (by linarith [ht0.2])
      · have : Real.sqrt 3 * t0 = Real.sqrt 3 * (((-n : ℤ) : ℝ) * (2 * a)) := by
          push_cast; linarith
        exact false_of_eq_int_mul_of_lt (by linarith) (mul_left_cancel₀ hs3.ne' this) ht0.1
          (by linarith [ht0.2])
    have hnρ : ρ * (t0 : ℂ) ∉ H.lattice := fun hm => himpos _ hm (Or.inl (himρ t0))
    have hp := H.weierstrassP_mul_of_lattice_invariant ρ hρ0 (mem_lattice_iff_div_rho h3) t0
    rw [hP0, mul_zero] at hp
    rcases (weierstrassP_eq_iff H.periodPair hnρ hnt0).mp (hP0.trans hp.symm) with hm | hm
    · exact himpos _ hm (Or.inr (by rw [sub_im, himρ]; simp))
    · exact himpos _ hm (Or.inl (by rw [add_im, himρ]; simp))
  have hlt : ∀ t ∈ Ioo 0 a, c < f t := fun t ht => by
    have := hSA ⟨ht.1, ht.2.le⟩ ⟨ha, le_rfl⟩ ht.2
    rwa [hfa] at this
  have key := integral_image_one_div_sqrt (s := Ioo 0 a) measurableSet_Ioo (f := f)
    (f' := fun t => (H.derivWeierstrassP (t : ℂ) * 1).re) (Q := fun u => u ^ 3 - c ^ 3)
    (fun t (ht : t ∈ Ioo 0 a) => (hPF t ht).1.hasDerivWithinAt)
    (hSA.injOn.mono Ioo_subset_Ioc_self)
    (fun t (ht : t ∈ Ioo 0 a) =>
      sub_pos.mpr (pow_lt_pow_left₀ (hlt t ht) hcpos.le (by norm_num)))
    (fun t (ht : t ∈ Ioo 0 a) => by
      rw [(hPF t ht).2.2]
      have hPr : H.weierstrassP (t : ℂ) = (f t : ℂ) := Complex.ext rfl (by simp [hR t])
      rw [hPr, e2, e3, he1,
        show ((f t : ℂ) - c) * (f t - (ρ - 1) * c) * (f t - -ρ * c) = ((f t ^ 3 - c ^ 3 : ℝ) : ℂ) by
          push_cast; linear_combination (-((f t : ℂ) - c) * (c : ℂ) ^ 2) * hρ2,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr (pow_lt_pow_left₀ (hlt t ht) hcpos.le (by norm_num)))])
  rw [himg a ⟨ha, le_rfl⟩, hfa, Real.volume_real_Ioo_of_le ha.le,
    integral_Ioi_one_div_sqrt_cube_sub_eq hcpos] at key
  
  set p : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) with hp
  have hp3 : p ^ 3 = 4 := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hppos : 0 < p := by positivity
  have h214 : (2 : ℂ) ^ (14 / 3 : ℂ) = ((16 * p : ℝ) : ℂ) := by
    rw [show (14 / 3 : ℂ) = ((14 / 3 : ℝ) : ℂ) by push_cast; ring,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2),
      show (14 / 3 : ℝ) = 4 + 2 / 3 by norm_num,
      Real.rpow_add (by norm_num), hp]
    norm_num
  rw [he1, hω₁, h214]
  have hsc := Real.sq_sqrt hcpos.le
  have hsc0 := Real.sqrt_pos.mpr hcpos
  have hG := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
  have hreal : c = Real.Gamma (1 / 3) ^ 6 / (16 * p * π ^ 2 * a ^ 2) := by
    rw [eq_div_iff (by positivity)]
    have k2 : p * Real.Gamma (1 / 3) ^ 3 = 8 * π * a * Real.sqrt c := by
      field_simp at key; linarith
    apply mul_left_cancel₀ (pow_ne_zero 2 hppos.ne')
    linear_combination (16 * π ^ 2 * a ^ 2 * c) * hp3 - (64 * π ^ 2 * a ^ 2) * hsc -
      (p * Real.Gamma (1 / 3) ^ 3 + 8 * π * a * Real.sqrt c) * k2
  rw [hreal]
  push_cast
  ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem IsEquianharmonic.invariants {H : HalfPeriods} (h : H.IsEquianharmonic) :
    H.g₂ = 0 ∧ H.g₃ = (Real.Gamma (1 / 3) : ℂ) ^ 18 / (4 * π * H.ω₁) ^ 6 := by
  obtain ⟨-, -, hv⟩ := h.roots
  obtain ⟨e3, e2⟩ := equianharmonic_e h.2.2
  set ρ := cexp (π * I / 3) with hρ
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hρ2 : ρ ^ 2 = ρ - 1 := by
    rw [hρ, exp_pi_I_div_three_eq]; ring_nf; rw [I_sq, hs]; ring
  refine ⟨by rw [H.g₂_eq_e.2, e2, e3]; linear_combination (4 * H.e 1 ^ 2) * hρ2, ?_⟩
  have h2 : ((2 : ℂ) ^ (14 / 3 : ℂ)) ^ 3 = 2 ^ 14 := by
    rw [← Complex.cpow_nat_mul, show ((3 : ℕ) : ℂ) * (14 / 3) = ((14 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast]
  have h4 : 4 * H.e 1 * ((ρ - 1) * H.e 1) * (-ρ * H.e 1) = 4 * H.e 1 ^ 3 := by
    linear_combination (-4 * H.e 1 ^ 3) * hρ2
  have hω := H.ω₁_ne_zero
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [H.g₃_eq_e.1, e2, e3, h4, hv, div_pow, mul_pow, mul_pow, h2]
  field_simp
  ring


end HalfPeriods
end GammaMeasure.HexPeriod

end
end

-- 来源单元：GammaTorsionValues
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
open Complex PeriodPair LSG.Weierstrass LSG.LemniscateIndep
open scoped Real

namespace GammaMeasure.CM

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_invariants : lemniscatic.g₂ = 4 ∧ lemniscatic.g₃ = 0 :=
  ⟨g₂_eq_four_of _ rfl rfl, g₃_eq_zero_of _ rfl rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_torsion :
    lemniscatic.weierstrassP (lemniscatic.ω₁ / 2) = 1 ∧
    lemniscatic.derivWeierstrassP (lemniscatic.ω₁ / 2) = 0 := by
  let S : Sq lemniscatic varpi := ⟨varpi_pos, rfl, rfl⟩
  constructor
  · rw [S.half_eq, S.P_ofReal, S.rP_half_eq, div_self varpi_ne_zero]
    norm_num
  · exact (derivWeierstrassP_eq_zero_iff _ lemniscatic.ω₁_div_two_notMem_lattice).2
      (by rw [show 2 * (lemniscatic.ω₁ / 2) = lemniscatic.ω₁ by
        ring]; exact lemniscatic.ω₁_mem_lattice)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hexHalf : HexPeriod.HalfPeriods where
  ω₁ := (omegaRho : ℂ) / 2
  ω₃ := (1 + rho) * ((omegaRho : ℂ) / 2)
  ω₁_ne_zero := div_ne_zero omegaRho_ne_zero' two_ne_zero
  im_div_pos := by
    rw [mul_div_cancel_right₀ _ (div_ne_zero omegaRho_ne_zero' two_ne_zero)]
    simp [rho,r3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_shape : hexHalf.IsEquianharmonic := by
  refine ⟨by simp [hexHalf], by simpa [hexHalf] using half_pos omegaRho_pos, ?_⟩
  change (1 + rho) * _ = _ * _
  rw [HexPeriod.HalfPeriods.exp_pi_I_div_three_eq]
  simp only [rho,r3,hexHalf]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_lattice : hexHalf.periodPair.lattice = equianharmonic.lattice := by
  ext z
  rw [hexHalf.mem_lattice_iff, PeriodPair.mem_lattice]
  change (∃ m n : ℤ, z = 2 * m * ((omegaRho : ℂ) / 2) +
      2 * n * ((1 + rho) * ((omegaRho : ℂ) / 2))) ↔
    ∃ m n : ℤ, m * (omegaRho : ℂ) + n * (rho * omegaRho) = z
  constructor
  · rintro ⟨m,n,rfl⟩
    exact ⟨m+n,n,by push_cast; ring⟩
  · rintro ⟨m,n,rfl⟩
    exact ⟨m-n,n,by push_cast; ring⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_invariants : equianharmonic.g₂ = 0 ∧ equianharmonic.g₃ = 1 := by
  have hG (n : ℕ) : hexHalf.periodPair.G n = equianharmonic.G n := by
    unfold PeriodPair.G
    rw [hex_lattice]
  obtain ⟨h₂,h₃⟩ := hex_shape.invariants
  change 60 * hexHalf.periodPair.G 4 = 0 at h₂
  change 140 * hexHalf.periodPair.G 6 = _ at h₃
  rw [hG] at h₂ h₃
  refine ⟨h₂, h₃.trans ?_⟩
  change _ / (4 * (Real.pi : ℂ) * ((omegaRho : ℂ) / 2)) ^ 6 = 1
  have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΓ := ofReal_ne_zero.mpr
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1/3)).ne'
  simp only [omegaRho,ofReal_div,ofReal_mul,ofReal_pow,ofReal_ofNat]
  field_simp
  ; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hexNode : ℂ := (2 * equianharmonic.ω₁ + equianharmonic.ω₂) / 3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_rotation : rho * hexNode = hexNode - equianharmonic.ω₁ := by
  change rho * ((2 * (omegaRho : ℂ) + rho * omegaRho) / 3) = _
  unfold hexNode equianharmonic
  linear_combination (omegaRho : ℂ) / 3 * rho_sq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_node_regular : hexNode ∉ equianharmonic.lattice := by
  intro hm
  have h : ((2 / 3 : ℚ) : ℂ) * equianharmonic.ω₁ +
      ((1 / 3 : ℚ) : ℂ) * equianharmonic.ω₂ ∈ equianharmonic.lattice := by
    convert hm using 1 ; unfold hexNode ; push_cast ; ring
  have := equianharmonic.mul_ω₁_add_mul_ω₂_mem_lattice.mp h
  norm_num at this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_torsion :
    equianharmonic.weierstrassP hexNode = 0 ∧
    (equianharmonic.derivWeierstrassP hexNode = I ∨
     equianharmonic.derivWeierstrassP hexNode = -I) := by
  have h := LSG.CM.weierstrassP_mul equianharmonic cmRho.unit hexNode
  rw [hex_rotation, sub_eq_add_neg, equianharmonic.weierstrassP_add_coe hexNode
    ⟨-equianharmonic.ω₁, neg_mem equianharmonic.ω₁_mem_lattice⟩] at h
  have hn : rho ^ 2 ≠ 1 := by
    intro he
    have hr : rho = -2 := by linear_combination rho_sq - he
    rw [hr] at he
    norm_num at he
  have hz : equianharmonic.weierstrassP hexNode = 0 := by
    field_simp [rho_ne_zero] at h
    apply (mul_eq_zero.mp (show (rho ^ 2 - 1) * equianharmonic.weierstrassP hexNode = 0 by
      linear_combination h)).resolve_left (sub_ne_zero.mpr hn)
  refine ⟨hz, ?_⟩
  have he := equianharmonic.derivWeierstrassP_sq hexNode hex_node_regular
  rw [hz, hex_invariants.2] at he
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [I_sq] using he :
    equianharmonic.derivWeierstrassP hexNode ^ 2 = I ^ 2))

end GammaMeasure.CM

end
end

-- 来源单元：GammaConversionEndpoint
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
open Real Polynomial
namespace GammaMeasure

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def quarterXi : ℝ := sqrt (2*π) / Real.Gamma (1/4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def thirdXi : ℝ := sqrt 3 * π / Real.Gamma (1/3)^2



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gamma_chord {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.Gamma (a*u+b*v) ≤ a*Real.Gamma u+b*Real.Gamma v :=
  Real.convexOn_Gamma.2 hu hv ha hb hab

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gamma_half_bounds :
    7/8 < Real.Gamma (3/2) ∧ Real.Gamma (3/2) < 1 := by
  refine ⟨?_,Real.Gamma_three_div_two_lt_one⟩
  rw [show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
  nlinarith [Real.pi_gt_d2,Real.sq_sqrt Real.pi_pos.le,Real.sqrt_nonneg Real.pi]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quarter_inputs :
    (0 ≤ quarterXi ∧ quarterXi ≤ 1) ∧ |Real.Gamma (1/4)| < 4 := by
  have h := gamma_half_bounds
  have hu := gamma_chord (u:=1) (v:=3/2) (a:=1/2) (b:=1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl := gamma_chord (u:=1/4+1) (v:=2) (a:=2/3) (b:=1/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num only [Real.Gamma_one,Real.Gamma_two] at hu hl
  rw [show (5/4:ℝ)=1/4+1 by norm_num,Real.Gamma_add_one (by norm_num)] at hu hl
  have hp := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/4)
  refine ⟨⟨by unfold quarterXi; positivity, (div_le_one hp).mpr ?_⟩,?_⟩
  · apply (Real.sqrt_le_iff).mpr
    exact ⟨hp.le,by nlinarith [Real.pi_lt_four]⟩
  · rw [abs_of_pos hp]; linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem third_inputs :
    (0 ≤ thirdXi ∧ thirdXi ≤ 1) ∧ |Real.Gamma (1/3)| < 4 := by
  have h := gamma_half_bounds
  have hu := gamma_chord (u:=1) (v:=3/2) (a:=1/3) (b:=2/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl := gamma_chord (u:=1/3+1) (v:=2) (a:=3/4) (b:=1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num only [Real.Gamma_one,Real.Gamma_two] at hu hl
  rw [show (4/3:ℝ)=1/3+1 by norm_num,Real.Gamma_add_one (by norm_num)] at hu hl
  have hp := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/3)
  refine ⟨⟨by unfold thirdXi; positivity, (div_le_one (sq_pos_of_pos hp)).mpr ?_⟩,?_⟩
  · have h₃ : sqrt 3 ≤ 7/4 := (Real.sqrt_le_iff).mpr (by norm_num)
    have hπ : π ≤ 22/7 := by linarith [Real.pi_lt_d4]
    have hG : 5/2 ≤ Real.Gamma (1/3) := by linarith [h.1]
    nlinarith [mul_le_mul h₃ hπ Real.pi_pos.le (by norm_num),
      sq_nonneg (Real.Gamma (1/3)-5/2)]
  · rw [abs_of_pos hp]; linarith [h.2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quarter_chart :
    quarterXi^3 * Real.Gamma (1/4) = π/CM.varpi ∧
    2*quarterXi^4 = π/CM.varpi^2 := by
  have hg := (Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/4)).ne'
  have hs := sq_sqrt (by positivity : 0 ≤ 2*π)
  unfold quarterXi CM.varpi LSG.LemniscateIndep.varpi
  constructor <;> field_simp [hg,Real.pi_ne_zero] <;> grind

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem third_chart :
    2*thirdXi^2*Real.Gamma (1/3)/3 = π/CM.omegaRho ∧
    8*thirdXi^3/9 = 2*π/(sqrt 3*CM.omegaRho^2) := by
  have hg := (Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/3)).ne'
  have hs := sq_sqrt (by norm_num : (0:ℝ)≤3)
  unfold thirdXi CM.omegaRho
  constructor <;> field_simp [hg,Real.pi_ne_zero] <;> grind


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def DiazAt (x : ℝ) : Prop :=
  ∀ Q : Polynomial ℤ, Irreducible Q → 0 < Q.natDegree →
      |Q.eval₂ (Int.castRingHom ℝ) x| ≤ 1 → ∃ z : ℂ, Q.eval₂ (Int.castRingHom ℂ) z = 0 ∧
      ‖(x:ℂ)-z‖^6 ≤ |Q.eval₂ (Int.castRingHom ℝ) x|^3*(2:ℝ)^(3*Q.natDegree)*
        (Q.natDegree:ℝ)^((Q.natDegree:ℝ)/2)*
        Real.exp (Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)*Q.natDegree)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def RootSeparation (D : ℕ) (square : Bool) (x y v m h K c : ℝ) : Prop :=
  ∀ (Q : Polynomial ℤ) (z : ℂ), Irreducible Q → 0 < Q.natDegree → Q.natDegree ≤ D →
    Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure) ≤ m*h → Q.eval₂ (Int.castRingHom ℂ) z = 0 →
    Real.exp (-(K*Q.natDegree*(h+10)+c*K*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤
      chartDistance square z x v y

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem conversion_log (x : ℝ) (hx : 0 < x) (h : x ≤ 2 ^ 40) : log x ≤ 40 := by
  have h₁ := Real.log_le_log hx h
  rw [Real.log_pow] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at h₁ h₂
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem concrete_conversion (D : ℕ) (K U c m J x y v h : ℝ) (square : Bool)
    (hD : 1 ≤ D) (hm : 10 ^ 9 ≤ m) (hd : (D : ℝ) + 1 ≤ 2 ^ 40) (hH : 1000000 ≤ h)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hU : K ≤ U)
    (height : 10 * K + 100 ≤ (U - K) * 1000000)
    (acc : J < 208 / 625 * D * m) (hJ : J = U * D + c * K * m + 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : |y| ≤ 4)
    (diaz : DiazAt x) (separate : RootSeparation D square x y v m h K c) :
    exp (-J*h) < |v-y| := by
  have dpos : (0:ℝ) < D := by exact_mod_cast hD
  have dge : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hlog := conversion_log _ (by positivity : (0:ℝ)<D+1) hd
  have hlog' := conversion_log _ dpos ((by linarith : (D:ℝ)≤D+1).trans hd)
  have hl₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hl₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)
  have mh : (10:ℝ)^15 ≤ m*h := by
    calc (10:ℝ)^15 = 10^9*1000000 := by norm_num
         _ ≤ _ := mul_le_mul hm hH (by norm_num) (by linarith)
  rw [hJ,neg_mul]
  apply separation_to_approximation D square x y v m h (999/1000) (208/625) U K c hy hD hx hx'
    (by linarith) (by linarith) (by norm_num) hK hc (hK.trans hU) _ _ (hJ ▸ acc) _ diaz separate
  · rw [Real.log_mul (by norm_num) (by positivity),Real.log_sqrt (by positivity)]
    have hq : log ((D:ℝ)+1)/D ≤ 40 := (div_le_iff₀ dpos).mpr (by linarith)
    linarith
  · have hbud := mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr hU)
    linarith
  · have hquot : (log 2 + log D/6)/(m*h) < 1/10000000 := by
      rw [div_lt_iff₀ (show 0 < m * h by linarith)]
      linarith
    linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quarter_effective_of_separation (v h : ℝ) (hh : 1000000 ≤ h)
    (diaz : DiazAt quarterXi)
    (sep : RootSeparation 51798194527 true quarterXi (Real.Gamma (1 / 4)) v 40719172165 h
        3269750364 4) :
    exp (-(701934971139715373915:ℝ)*h) < |v-Real.Gamma (1/4)| := by
  apply concrete_conversion 51798194527 3269750364 3269783062 4 40719172165 _ _ _ _ _ true
    (by decide) (by norm_num) (by norm_num) hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) quarter_inputs.1.1 quarter_inputs.1.2
        quarter_inputs.2.le diaz sep

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem third_effective_of_separation (v h : ℝ) (hh : 1000000 ≤ h)
    (diaz : DiazAt thirdXi)
    (sep : RootSeparation 30285331547 false thirdXi (Real.Gamma (1 / 3)) v 31660276516 h
        2547390562 3) :
    exp (-(319102607999910413669:ℝ)*h) < |v-Real.Gamma (1/3)| := by
  apply concrete_conversion 30285331547 2547390562 2547416036 3 31660276516 _ _ _ _ _ false
    (by decide) (by norm_num) (by norm_num) hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) third_inputs.1.1 third_inputs.1.2
        third_inputs.2.le diaz sep


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rationalLogHeight (a : ℤ) (q : ℕ) : ℝ := log (max |(a:ℝ)| (q:ℝ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def RationalRootSeparation (D : ℕ) (square : Bool) (x y m K c : ℝ) : Prop :=
  ∀ (a : ℤ) (q : ℕ), a.natAbs.Coprime q → 0 < q → 1000000 ≤ rationalLogHeight a q →
    RootSeparation D square x y ((a:ℝ)/q) m (rationalLogHeight a q) K c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quarter_exponent_of_separation (diaz : DiazAt quarterXi)
    (sep : RationalRootSeparation 51798194527 true quarterXi (Real.Gamma (1 / 4))
      40719172165 3269750364 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((701934971139715373915:ℝ)+ε)) < |Real.Gamma (1/4)-(a:ℝ)/q| := by
  apply eventual_exponent (H₀:=1000000) quarter_inputs.2 (by norm_num) _ ε hε
  intro a q hred hq hh
  rw [abs_sub_comm]
  exact quarter_effective_of_separation _ _ hh diaz (sep a q hred hq hh)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem third_exponent_of_separation (diaz : DiazAt thirdXi)
    (sep : RationalRootSeparation 30285331547 false thirdXi (Real.Gamma (1 / 3))
      31660276516 2547390562 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((319102607999910413669:ℝ)+ε)) < |Real.Gamma (1/3)-(a:ℝ)/q| := by
  apply eventual_exponent (H₀:=1000000) third_inputs.2 (by norm_num) _ ε hε
  intro a q hred hq hh
  rw [abs_sub_comm]
  exact third_effective_of_separation _ _ hh diaz (sep a q hred hq hh)

end GammaMeasure

end
end

-- 来源单元：GammaPlaceHeight
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace GammaMeasure
open Finset NumberField Height





























section AffineHeight



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def affineLift {R : Type*} [One R] {α : Type*} (c : α → R) : Option α → R :=
  Option.elim' 1 c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma affineLift_ne_zero {K : Type*} [Field K] {ι : Type*} (c : ι → K) :
    affineLift c ≠ 0 := by
  intro h
  have h0 : affineLift c none = 0 := congrFun h none
  simp [affineLift] at h0

section BasicBounds

variable {K : Type*} [Field K] {ι : Type*} [Finite ι]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma one_le_iSup_affineLift (v : AbsoluteValue K ℝ) (c : ι → K) :
    1 ≤ ⨆ i, v (affineLift c i) := by
  simpa [affineLift] using Finite.le_ciSup_of_le (f := fun i ↦ v (affineLift c i)) none le_rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma apply_le_iSup_affineLift (v : AbsoluteValue K ℝ) (c : ι → K) (i : ι) :
    v (c i) ≤ ⨆ k, v (affineLift c k) := by
  simpa [affineLift] using Finite.le_ciSup_of_le (f := fun k ↦ v (affineLift c k)) (some i) le_rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iSup_affineLift_nonneg (v : AbsoluteValue K ℝ) (c : ι → K) :
    0 ≤ ⨆ i, v (affineLift c i) :=
  zero_le_one.trans (one_le_iSup_affineLift v c)

end BasicBounds

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def mulAffHeight (c : ι → K) : ℝ :=
  Height.mulHeight (affineLift c)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def relAffLogHeight (c : ι → K) : ℝ :=
  Height.logHeight (affineLift c)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def absAffLogHeight (c : ι → K) : ℝ :=
  relAffLogHeight c / (Module.finrank ℚ K : ℝ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma relAffLogHeight_eq_log_mulAffHeight (c : ι → K) :
    relAffLogHeight c = Real.log (mulAffHeight c) :=
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma relAffLogHeight_eq_finrank_mul_abs (c : ι → K) :
    relAffLogHeight c = (Module.finrank ℚ K : ℝ) * absAffLogHeight c := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  dsimp [absAffLogHeight]
  field_simp [hd]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mulAffHeight_eq (c : ι → K) :
    mulAffHeight c =
      (∏ v : InfinitePlace K, (⨆ i, v (affineLift c i)) ^ v.mult) *
        ∏ᶠ v : FinitePlace K, ⨆ i, v (affineLift c i) :=
  NumberField.mulHeight_eq (affineLift_ne_zero c)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma one_le_mulAffHeight [Finite ι] (c : ι → K) : 1 ≤ mulAffHeight c := by
  rw [mulAffHeight_eq]
  have hinf : (1 : ℝ) ≤ ∏ v : InfinitePlace K, (⨆ i, v (affineLift c i)) ^ v.mult :=
    Finset.prod_induction _ (fun x : ℝ ↦ (1 : ℝ) ≤ x)
      (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      (fun v _ ↦ one_le_pow₀ (one_le_iSup_affineLift v.val c))
  exact one_le_mul_of_one_le_of_one_le hinf
    (one_le_finprod fun v ↦ one_le_iSup_affineLift v.val c)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mulAffHeight_pos [Finite ι] (c : ι → K) : 0 < mulAffHeight c :=
  zero_lt_one.trans_le (one_le_mulAffHeight c)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zero_le_relAffLogHeight [Finite ι] (c : ι → K) : 0 ≤ relAffLogHeight c :=
  Real.log_nonneg (one_le_mulAffHeight c)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zero_le_absAffLogHeight [Finite ι] (c : ι → K) : 0 ≤ absAffLogHeight c :=
  div_nonneg (zero_le_relAffLogHeight c) (Nat.cast_nonneg _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasFiniteMulSupport_iSup_affineLift [Finite ι] (c : ι → K) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K ↦ ⨆ i, v (affineLift c i)) := by
  classical
  have hsub :
      Function.mulSupport (fun v : FinitePlace K ↦ ⨆ i, v (affineLift c i)) ⊆
        ⋃ i : ι, {v : FinitePlace K | c i ≠ 0 ∧ v (c i) ≠ 1} := by
    intro v hv
    simp only [Function.mem_mulSupport] at hv
    have hgt : 1 < ⨆ k, v (affineLift c k) :=
      lt_of_le_of_ne (one_le_iSup_affineLift v.val c) (Ne.symm hv)
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ v (affineLift c k))
    rw [← hk] at hgt
    cases k with
    | none =>
      simp [affineLift] at hgt
    | some i =>
      simp only [affineLift, Option.elim'_some] at hgt
      refine Set.mem_iUnion.mpr ⟨i, ?_, ne_of_gt hgt⟩
      intro hci
      rw [hci, map_zero] at hgt
      linarith
  refine Set.Finite.subset (Set.finite_iUnion fun i ↦ ?_) hsub
  by_cases hci : c i = 0
  · simp [hci]
  · refine (FinitePlace.hasFiniteMulSupport hci).subset fun v hv ↦ ?_
    exact hv.2

end AffineHeight

section ArchimedeanHadamard

open InnerProductSpace in



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hadamard_det_norm_le {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ) (C : Fin L → ℝ)
    (hC : ∀ j, 0 ≤ C j) (hM : ∀ i j, ‖M i j‖ ≤ C j) :
    ‖M.det‖ ≤ (Real.sqrt L) ^ L * ∏ j, C j := by
  let b := EuclideanSpace.basisFun (Fin L) ℂ
  let f : Fin L → EuclideanSpace ℂ (Fin L) := fun j ↦ WithLp.toLp 2 (fun i ↦ M i j)
  have hmat : b.toBasis.toMatrix f = M := by
    ext i j
    rw [b.toBasis.toMatrix_apply]
    rfl
  have hdet : b.toBasis.det f = M.det := by
    rw [b.toBasis.det_apply, hmat]
  have hd : Module.finrank ℂ (EuclideanSpace ℂ (Fin L)) = Fintype.card (Fin L) := by
    simp
  have hproj (j : Fin L) :
      ‖inner ℂ ((gramSchmidtOrthonormalBasis hd f) j) (f j)‖ ≤ Real.sqrt L * C j := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) ((gramSchmidtOrthonormalBasis hd f) j) (f j)
    have hunit : ‖(gramSchmidtOrthonormalBasis hd f) j‖ = 1 :=
      (gramSchmidtOrthonormalBasis hd f).orthonormal.norm_eq_one j
    rw [hunit, one_mul] at hcs
    refine hcs.trans ?_
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin L, ‖(f j).ofLp i‖ ^ 2 ≤ (L : ℝ) * (C j) ^ 2 := by
      calc
        ∑ i : Fin L, ‖(f j).ofLp i‖ ^ 2
            ≤ ∑ _i : Fin L, (C j) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hij : ‖M i j‖ ≤ C j := hM i j
              simpa [f] using pow_le_pow_left₀ (norm_nonneg _) hij 2
        _ = (L : ℝ) * (C j) ^ 2 := by simp
    calc
      Real.sqrt (∑ i : Fin L, ‖(f j).ofLp i‖ ^ 2)
          ≤ Real.sqrt ((L : ℝ) * (C j) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt L * Real.sqrt ((C j) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg L) _
      _ = Real.sqrt L * C j := by rw [Real.sqrt_sq (hC j)]
  have hpd := projected_determinant b f hd (fun j ↦ Real.sqrt L * C j) hproj
  rw [hdet, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hpd
  exact hpd



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem infinitePlace_det_le {K : Type*} [Field K] [NumberField K] {L : ℕ}
    (v : InfinitePlace K) (A : Matrix (Fin L) (Fin L) K) :
    v A.det ≤ (Real.sqrt L) ^ L * ∏ j, ⨆ i, v (affineLift (fun r ↦ A r j) i) := by
  rw [← InfinitePlace.norm_embedding_eq, RingHom.map_det]
  refine hadamard_det_norm_le (v.embedding.mapMatrix A)
    (fun j ↦ ⨆ i, v (affineLift (fun r ↦ A r j) i))
    (fun j ↦ iSup_affineLift_nonneg v.val _) (fun i j ↦ ?_)
  change ‖v.embedding (A i j)‖ ≤ _
  rw [InfinitePlace.norm_embedding_eq]
  exact apply_le_iSup_affineLift v.val (fun r ↦ A r j) i

end ArchimedeanHadamard

section FinitePlaces

variable {K : Type*} [Field K] [NumberField K]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finitePlace_finset_sum_le {α : Type*} (v : FinitePlace K) (s : Finset α)
    (g : α → K) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ a ∈ s, v (g a) ≤ B) :
    v (∑ a ∈ s, g a) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans
      (max_le (hg a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)))



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finitePlace_det_le {L : ℕ} (v : FinitePlace K) (A : Matrix (Fin L) (Fin L) K) :
    v A.det ≤ ∏ j, ⨆ i, v (affineLift (fun r ↦ A r j) i) := by
  rw [Matrix.det_apply]
  have hprod_nonneg : 0 ≤ ∏ j : Fin L, ⨆ i, v (affineLift (fun r ↦ A r j) i) :=
    Finset.prod_nonneg fun j _ ↦ iSup_affineLift_nonneg v.val _
  refine finitePlace_finset_sum_le v Finset.univ _ _ hprod_nonneg fun σ _ ↦ ?_
  have hsign : v (Equiv.Perm.sign σ • ∏ j : Fin L, A (σ j) j) = v (∏ j : Fin L, A (σ j) j) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, map_prod]
  exact Finset.prod_le_prod₀ (fun j _ ↦ apply_nonneg v.val _)
    (fun j _ ↦ apply_le_iSup_affineLift v.val (fun r ↦ A r j) (σ j))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finprod_finitePlace_det_le {L : ℕ} (A : Matrix (Fin L) (Fin L) K) (hA : A.det ≠ 0) :
    (∏ᶠ v : FinitePlace K, v A.det) ≤
      ∏ j, ∏ᶠ v : FinitePlace K, ⨆ i, v (affineLift (fun r ↦ A r j) i) := by
  have hsupp : ∀ j : Fin L,
      Function.HasFiniteMulSupport (fun v : FinitePlace K ↦ ⨆ i, v (affineLift (fun r ↦
        A r j) i)) :=
    fun j ↦ hasFiniteMulSupport_iSup_affineLift (fun r ↦ A r j)
  have hprod_supp :
      Function.HasFiniteMulSupport
        (fun v : FinitePlace K ↦ ∏ j : Fin L, ⨆ i, v (affineLift (fun r ↦ A r j) i)) :=
    Function.HasFiniteMulSupport.prod hsupp Finset.univ
  calc
    (∏ᶠ v : FinitePlace K, v A.det)
        ≤ ∏ᶠ v : FinitePlace K, ∏ j : Fin L, ⨆ i, v (affineLift (fun r ↦ A r j) i) :=
          finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hA)
            (fun v ↦ apply_nonneg v.val _) hprod_supp (fun v ↦ finitePlace_det_le v A)
    _ = ∏ j : Fin L, ∏ᶠ v : FinitePlace K, ⨆ i, v (affineLift (fun r ↦ A r j) i) :=
          finprod_prod_comm Finset.univ _ (fun j _ ↦ hsupp j)

end FinitePlaces

section ProductFormulaLower

variable {K : Type*} [Field K] [NumberField K]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma sqrt_pow_mul_eq_exp (L m : ℕ) :
    ((Real.sqrt L) ^ L) ^ m = Real.exp ((m : ℝ) / 2 * (L : ℝ) * Real.log L) := by
  by_cases hL : L = 0
  · simp [hL]
  · have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hLpos.le, ← Real.rpow_mul hLpos.le, Real.rpow_def_of_pos hLpos]
    congr 1
    ring

open scoped Classical in


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem other_places_det_le {L : ℕ} (w : InfinitePlace K) (A : Matrix (Fin L) (Fin L) K)
    (hA : A.det ≠ 0) :
    (∏ v ∈ univ.erase w, v A.det ^ v.mult) * (∏ᶠ v : FinitePlace K, v A.det) ≤
      Real.exp (((Module.finrank ℚ K - w.mult : ℕ) : ℝ) / 2 * L * Real.log L +
        ∑ j, relAffLogHeight (fun i ↦ A i j)) := by
  classical
  have hsum_mult : ∑ v ∈ univ.erase w, v.mult = Module.finrank ℚ K - w.mult := by
    have h := Finset.sum_erase_add (univ : Finset (InfinitePlace K)) (fun v ↦ v.mult) (mem_univ w)
    rw [InfinitePlace.sum_mult_eq] at h
    omega
  have harch :
      ∏ v ∈ univ.erase w, v A.det ^ v.mult ≤
        ((Real.sqrt L) ^ L) ^ (Module.finrank ℚ K - w.mult) *
          ∏ j : Fin L, ∏ v : InfinitePlace K, (⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult := by
    calc
      ∏ v ∈ univ.erase w, v A.det ^ v.mult
          ≤ ∏ v ∈ univ.erase w,
              ((Real.sqrt L) ^ L * ∏ j : Fin L, ⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult :=
            Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (apply_nonneg v.val _) _)
              (fun v _ ↦ pow_le_pow_left₀ (apply_nonneg v.val _) (infinitePlace_det_le v A) _)
      _ = (∏ v ∈ univ.erase w, ((Real.sqrt L) ^ L) ^ v.mult) *
            ∏ v ∈ univ.erase w, (∏ j : Fin L, ⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult := by
            simp_rw [mul_pow, Finset.prod_mul_distrib]
      _ = ((Real.sqrt L) ^ L) ^ (Module.finrank ℚ K - w.mult) *
            ∏ j : Fin L, ∏ v ∈ univ.erase w,
              (⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult := by
            rw [Finset.prod_pow_eq_pow_sum, hsum_mult]
            congr 1
            simp_rw [← Finset.prod_pow]
            exact Finset.prod_comm
      _ ≤ ((Real.sqrt L) ^ L) ^ (Module.finrank ℚ K - w.mult) *
            ∏ j : Fin L, ∏ v : InfinitePlace K,
              (⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.prod_le_prod₀ (fun j _ ↦ Finset.prod_nonneg fun v _ ↦
              pow_nonneg (iSup_affineLift_nonneg v.val _) _) fun j _ ↦ ?_
            have hsplit := Finset.prod_erase_mul (univ : Finset (InfinitePlace K))
              (fun v ↦ (⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult) (mem_univ w)
            rw [← hsplit]
            exact le_mul_of_one_le_right
              (Finset.prod_nonneg fun v _ ↦ pow_nonneg (iSup_affineLift_nonneg v.val _) _)
              (one_le_pow₀ (one_le_iSup_affineLift w.val _))
  have hfin := finprod_finitePlace_det_le A hA
  have hfin_nonneg : 0 ≤ ∏ᶠ v : FinitePlace K, v A.det :=
    finprod_nonneg fun v ↦ apply_nonneg v.val _
  have hcomb := mul_le_mul harch hfin hfin_nonneg (by
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦
      Finset.prod_nonneg fun v _ ↦ pow_nonneg (iSup_affineLift_nonneg v.val _) _))
  refine hcomb.trans_eq ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [← mulAffHeight_eq]
  rw [sqrt_pow_mul_eq_exp, Real.exp_add, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [relAffLogHeight_eq_log_mulAffHeight, Real.exp_log (mulAffHeight_pos _)]




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem det_distinguished_place_lower_rel {L : ℕ} (w : InfinitePlace K)
    (A : Matrix (Fin L) (Fin L) K) (hA : A.det ≠ 0) :
    -(∑ j, relAffLogHeight (fun i ↦ A i j)) -
        ((Module.finrank ℚ K - w.mult : ℕ) : ℝ) / 2 * L * Real.log L ≤
      Real.log (w A.det) := by
  let H := ((Module.finrank ℚ K - w.mult : ℕ) : ℝ) / 2 * L * Real.log L +
    ∑ j, relAffLogHeight (fun i ↦ A i j)
  have hLlog : 0 ≤ (L : ℝ) * Real.log L := by
    by_cases hL : L = 0
    · simp [hL]
    · exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hL))
  have hH : 0 ≤ H := by
    dsimp [H]
    refine add_nonneg ?_ (Finset.sum_nonneg fun j _ ↦ zero_le_relAffLogHeight _)
    rw [mul_assoc]
    exact mul_nonneg (by positivity) hLlog
  have hlow := distinguished_place_lower w A.det hA H hH (other_places_det_le w A hA)
  dsimp [H] at hlow
  linarith





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem det_distinguished_place_lower {L : ℕ} (w : InfinitePlace K)
    (A : Matrix (Fin L) (Fin L) K) (hA : A.det ≠ 0) (d : ℝ)
    (hd : (Module.finrank ℚ K : ℝ) ≤ d) :
    -d * (∑ j, absAffLogHeight (fun i ↦ A i j)) - d / 2 * L * Real.log L ≤
      Real.log (w A.det) := by
  have hrel := det_distinguished_place_lower_rel w A hA
  have hsum_eq :
      ∑ j : Fin L, relAffLogHeight (fun i ↦ A i j) =
        (Module.finrank ℚ K : ℝ) * ∑ j : Fin L, absAffLogHeight (fun i ↦ A i j) := by
    simp_rw [relAffLogHeight_eq_finrank_mul_abs, ← Finset.mul_sum]
  have hsum_nonneg : 0 ≤ ∑ j : Fin L, absAffLogHeight (fun i ↦ A i j) :=
    Finset.sum_nonneg fun j _ ↦ zero_le_absAffLogHeight _
  have hLlog : 0 ≤ (L : ℝ) * Real.log L := by
    by_cases hL : L = 0
    · simp [hL]
    · exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hL))
  have hdeg : ((Module.finrank ℚ K - w.mult : ℕ) : ℝ) ≤ d :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hd
  have hterm1 :
      (Module.finrank ℚ K : ℝ) * (∑ j : Fin L, absAffLogHeight (fun i ↦ A i j)) ≤
        d * (∑ j : Fin L, absAffLogHeight (fun i ↦ A i j)) :=
    mul_le_mul_of_nonneg_right hd hsum_nonneg
  have hterm2 :
      ((Module.finrank ℚ K - w.mult : ℕ) : ℝ) / 2 * L * Real.log L ≤
        d / 2 * L * Real.log L := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdeg (by norm_num)) hLlog
  rw [hsum_eq] at hrel
  linarith



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lemma4_det_lower {L : ℕ} (w : InfinitePlace K) (A : Matrix (Fin L) (Fin L) K)
    (hA : A.det ≠ 0) (d Φ₀ Φ : ℝ) (hd : (Module.finrank ℚ K : ℝ) ≤ d)
    (I₀ : Finset (Fin L))
    (h₀ : ∀ j ∈ I₀, absAffLogHeight (fun i ↦ A i j) ≤ Φ₀)
    (h₁ : ∀ j, j ∉ I₀ → absAffLogHeight (fun i ↦ A i j) ≤ Φ) :
    -d * ((I₀.card : ℝ) * Φ₀ + ((L : ℝ) - I₀.card) * Φ) - d / 2 * L * Real.log L ≤
      Real.log (w A.det) := by
  classical
  have hd0 : 0 ≤ d := (Nat.cast_nonneg _).trans hd
  have hsplit :
      ∑ j : Fin L, absAffLogHeight (fun i ↦ A i j) =
        (∑ j ∈ I₀, absAffLogHeight (fun i ↦ A i j)) +
          (∑ j ∈ univ \ I₀, absAffLogHeight (fun i ↦ A i j)) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (subset_univ I₀)]
  have hs0 : ∑ j ∈ I₀, absAffLogHeight (fun i ↦ A i j) ≤ (I₀.card : ℝ) * Φ₀ := by
    calc
      ∑ j ∈ I₀, absAffLogHeight (fun i ↦ A i j)
          ≤ ∑ _j ∈ I₀, Φ₀ := Finset.sum_le_sum h₀
      _ = (I₀.card : ℝ) * Φ₀ := by simp
  have hcard : ((univ \ I₀).card : ℝ) = (L : ℝ) - I₀.card := by
    have hle : I₀.card ≤ L := by
      simpa using Finset.card_le_univ I₀
    rw [Finset.card_sdiff_of_subset (subset_univ I₀), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hle]
  have hs1 : ∑ j ∈ univ \ I₀, absAffLogHeight (fun i ↦ A i j) ≤ ((L : ℝ) - I₀.card) * Φ := by
    calc
      ∑ j ∈ univ \ I₀, absAffLogHeight (fun i ↦ A i j)
          ≤ ∑ _j ∈ univ \ I₀, Φ :=
            Finset.sum_le_sum fun j hj ↦ h₁ j (Finset.mem_sdiff.mp hj).2
      _ = ((univ \ I₀).card : ℝ) * Φ := by simp
      _ = ((L : ℝ) - I₀.card) * Φ := by rw [hcard]
  have hsum :
      ∑ j : Fin L, absAffLogHeight (fun i ↦ A i j) ≤
        (I₀.card : ℝ) * Φ₀ + ((L : ℝ) - I₀.card) * Φ := by
    rw [hsplit]
    exact add_le_add hs0 hs1
  have hbase := det_distinguished_place_lower w A hA d hd
  nlinarith [mul_le_mul_of_nonneg_left hsum hd0]

end ProductFormulaLower

end GammaMeasure

end
end

-- 来源单元：GammaDiazVandermonde
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace GammaMeasure
open Finset Matrix


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem diaz_vandermonde_tail {n : ℕ} (v : Fin n → ℂ) :
    ‖(vandermonde v).det‖ ≤ (Real.sqrt n) ^ n * ∏ j, (max 1 ‖v j‖) ^ (n - 1) := by
  rw [← Matrix.det_transpose]
  apply hadamard_det_norm_le
  · intro j
    positivity
  · intro i j
    rw [transpose_apply, vandermonde_apply, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left 1 _) (by omega : i.val ≤ n - 1))



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem diaz_three_distances {n : ℕ} (x z₁ z₂ z₃ : ℂ) (v : Fin n → ℂ)
    (h₁₂ : ‖x - z₁‖ ≤ ‖x - z₂‖) (h₂₃ : ‖x - z₂‖ ≤ ‖x - z₃‖)
    (hv : ∀ j, ‖x - z₃‖ ≤ ‖x - v j‖) :
    ‖x - z₁‖ ^ 6 * (‖z₂ - z₁‖ * ‖z₃ - z₁‖ * ‖z₃ - z₂‖ *
      ∏ j, (‖v j - z₁‖ * ‖v j - z₂‖ * ‖v j - z₃‖)) ≤
    2 ^ (3 * n + 3) * (‖x - z₁‖ * ‖x - z₂‖ * ‖x - z₃‖ * ∏ j, ‖x - v j‖) ^ 3 := by
  have near (a b : ℂ) (h : ‖x - a‖ ≤ ‖x - b‖) : ‖b - a‖ ≤ 2 * ‖x - b‖ := by
    calc ‖b - a‖ ≤ ‖b - x‖ + ‖x - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
         _ ≤ 2 * ‖x - b‖ := by rw [norm_sub_rev b]; linarith
  have tail : (∏ j, (‖v j - z₁‖ * ‖v j - z₂‖ * ‖v j - z₃‖)) ≤
      ∏ j, ((2 * ‖x - v j‖) ^ 3) := by
    apply prod_le_prod₀ (fun _ _ ↦ by positivity)
    intro j _
    rw [pow_succ, pow_two]
    gcongr
    · exact near _ _ (h₁₂.trans (h₂₃.trans (hv j)))
    · exact near _ _ (h₂₃.trans (hv j))
    · exact near _ _ (hv j)
  have first : ‖x - z₁‖ ^ 6 ≤ ‖x - z₁‖ ^ 3 * ‖x - z₂‖ ^ 2 * ‖x - z₃‖ := by
    calc _ = ‖x - z₁‖ ^ 3 * ‖x - z₁‖ ^ 2 * ‖x - z₁‖ := by ring
         _ ≤ _ := by
           gcongr
           exact h₁₂.trans h₂₃
  calc
    _ ≤ (‖x - z₁‖ ^ 3 * ‖x - z₂‖ ^ 2 * ‖x - z₃‖) *
        ((2 * ‖x - z₂‖) * (2 * ‖x - z₃‖) * (2 * ‖x - z₃‖) * ∏ j, (2 * ‖x - v j‖)^3) := by
          gcongr
          · exact near _ _ h₁₂
          · exact near _ _ (h₁₂.trans h₂₃)
          · exact near _ _ h₂₃
    _ = _ := by
      rw [prod_pow, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pow_add,
        Nat.mul_comm 3 n, pow_mul]
      ring
end GammaMeasure

end
end

-- 来源单元：GammaDiazRoots
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Polynomial Finset Matrix


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pair_product (n : ℕ) (v : Fin n → ℂ) :
    (∏ i, ∏ j, (if i = j then 1 else ‖v i - v j‖)) = ‖(vandermonde v).det‖^2 := by
  classical
  let f (i j : Fin n) : ℝ := if i < j then ‖v j - v i‖ else 1
  have fac (i j : Fin n) : (if i = j then 1 else ‖v i - v j‖) = f i j * f j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f, h, h.ne, h.not_gt, norm_sub_rev]
    · subst j; simp [f]
    · simp [f, h, h.ne', h.not_gt]
  have vdet : (∏ i, ∏ j, f i j) = ‖(vandermonde v).det‖ := by
    rw [det_vandermonde, norm_prod]
    apply prod_congr rfl
    intro i _
    rw [norm_prod]
    change (∏ j : Fin n, if i < j then _ else 1) = _
    rw [← prod_filter]
    congr 1
    ext j
    simp
  simp_rw [fac, prod_mul_distrib]
  rw [prod_comm (f := fun i j ↦ f j i), vdet, pow_two]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem separable_complex {Q : ℤ[X]} (hi : Irreducible Q) (hd : 0 < Q.natDegree) :
    (Q.map (Int.castRingHom ℂ)).Separable := by
  have prim := hi.isPrimitive hd.ne'
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast prim).mp hi
  simpa only [Polynomial.map_map, show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) =
    Int.castRingHom ℂ from Subsingleton.elim _ _] using (h.separable.map (f := Rat.castHom ℂ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem enumerate_roots {P : ℂ[X]} (hp : P.Separable) (x : ℂ) :
    ∃ v : Fin P.natDegree → ℂ, Function.Injective v ∧
      Monotone (fun i ↦ ‖x-v i‖) ∧ P.roots = univ.val.map v := by
  classical
  have hn := nodup_roots hp
  have hc : Fintype.card P.roots.toFinset = P.natDegree := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hn,
      ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let π := Tuple.sort (fun i ↦ ‖x-(e i : ℂ)‖)
  let f := π.trans e
  refine ⟨(fun i ↦ (f i : ℂ)), Subtype.val_injective.comp f.injective,
    Tuple.monotone_sort (fun i ↦ ‖x-(e i : ℂ)‖), ?_⟩
  apply (Multiset.Nodup.ext hn (univ.nodup.map (Subtype.val_injective.comp f.injective))).2
  · intro y
    simp only [Multiset.mem_map, mem_val, mem_univ, true_and]
    constructor
    · intro hy
      exact ⟨f.symm ⟨y, by simpa using hy⟩, by simp⟩
    · rintro ⟨i,rfl⟩
      exact Multiset.mem_toFinset.mp (f i).property

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem norm_eval_root_derivative {P : ℂ[X]} {n : ℕ} {v : Fin n → ℂ}
    (roots : P.roots = univ.val.map v) (i : Fin n) :
    ‖P.derivative.eval (v i)‖ =
      ‖P.leadingCoeff‖ * ∏ j, (if i = j then 1 else ‖v i-v j‖) := by
  classical
  have hi : v i ∈ P.roots := by simp [roots]
  have deriv : P.derivative.eval (v i) =
      P.leadingCoeff * ((P.roots.erase (v i)).map (fun t ↦ v i - t)).prod := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
    rw [derivative_C_mul, eval_mul, eval_C, eval_multiset_prod_X_sub_C_derivative hi]
  rw [deriv, norm_mul, roots]
  congr 1
  rw [← Multiset.map_erase_of_mem _ _ (by simp : i ∈ (univ : Finset (Fin n)).val)]
  simp only [Multiset.map_map]
  change ‖∏ j ∈ univ.erase i, (v i - v j)‖ = _
  rw [norm_prod, ← mul_prod_erase univ (fun j ↦ if i = j then 1 else ‖v i-v j‖) (mem_univ i)]
  simp only [one_mul, ↓reduceIte]
  apply prod_congr rfl
  intro j hj
  simp [(mem_erase.mp hj).1.symm]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem det_head {n : ℕ} (v : Fin (n + 1) → ℂ) :
    ‖(vandermonde v).det‖ = (∏ j : Fin n, ‖v j.succ - v 0‖) * ‖(vandermonde (Fin.tail v)).det‖ := by
  simp only [det_vandermonde, norm_prod, Fin.tail_def]
  rw [Fin.prod_univ_succ]
  simp [Fin.Ioi_zero_eq_map, Fin.prod_Ioi_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem vander_lower {Q : ℤ[X]} (hi : Irreducible Q) (hd : 0 < Q.natDegree)
    {n : ℕ} (hn : Q.natDegree = n) (v : Fin n → ℂ)
    (roots : (Q.map (Int.castRingHom ℂ)).roots = univ.val.map v) :
    1 ≤ ‖((Q.leadingCoeff : ℤ) : ℂ)‖ ^ n * ‖(vandermonde v).det‖ := by
  classical
  let P := Q.map (Int.castRingHom ℂ)
  let A := ‖P.leadingCoeff‖
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have deg : P.natDegree = n := (natDegree_map_eq_of_injective hinj Q).trans hn
  have lc : P.leadingCoeff = (Q.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective hinj _
  have age : 1 ≤ A := by
    rw [show A = _ from congrArg norm lc, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hi.ne_zero)
  let R := resultant Q Q.derivative Q.natDegree (Q.natDegree-1)
  have castR : (R : ℂ) = resultant P P.derivative P.natDegree (P.natDegree-1) := by
    dsimp only [R, P]
    rw [derivative_map, resultant_map_map, natDegree_map_eq_of_injective hinj]
    rfl
  have sep := separable_complex hi hd
  have nz : R ≠ 0 := by
    intro h
    have := resultant_ne_zero P P.derivative sep
    apply this
    rw [natDegree_derivative, ← castR, h, Int.cast_zero]
  have low : 1 ≤ ‖(R : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs nz
  have eqR : ‖(R : ℂ)‖ = (A^(n-1)*A^n) * ‖(vandermonde v).det‖^2 := by
    rw [castR, resultant_eq_prod_eval _ _ _ (by simp [natDegree_derivative]) (IsAlgClosed.splits P),
      deg, roots, Multiset.map_map, norm_mul, norm_pow]
    change _ * ‖∏ j, P.derivative.eval (v j)‖ = _
    rw [norm_prod]
    change A^(n-1) * (∏ j, ‖P.derivative.eval (v j)‖) = _
    simp_rw [norm_eval_root_derivative (P := P) roots]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pair_product, mul_assoc]
  change 1 ≤ ‖(Q.leadingCoeff : ℂ)‖ ^ n * ‖(vandermonde v).det‖
  rw [← lc]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [one_pow, mul_pow, sq (‖P.leadingCoeff‖ ^ n)]
  exact (low.trans_eq eqR).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ age (Nat.sub_le n 1)) (by positivity))
    (sq_nonneg _))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem three_roots_bound {n : ℕ} (x : ℂ) (v : Fin (n + 3) → ℂ)
    (mon : Monotone fun i ↦ ‖x - v i‖) (A : ℝ) (ha : 1 ≤ A)
    (lower : 1 ≤ A ^ (n + 3) * ‖(vandermonde v).det‖) :
    ‖x-v 0‖^6 ≤ (A * ∏ i, ‖x-v i‖)^3 * (2:ℝ)^(3*(n+3)) *
      ((n+3:ℕ):ℝ)^(((n+3:ℕ):ℝ)/2) * (A * ∏ i, max 1 ‖v i‖)^(n+3) := by
  classical
  let z₁ := v 0
  let z₂ := Fin.tail v 0
  let z₃ := Fin.tail (Fin.tail v) 0
  let u := Fin.tail (Fin.tail (Fin.tail v))
  let H := ∏ j, max 1 ‖u j‖
  let X := ∏ i, ‖x-v i‖
  let M := ∏ i, max 1 ‖v i‖
  have small := diaz_three_distances x z₁ z₂ z₃ u
    (mon (Fin.zero_le _))
    (mon (show (0 : Fin (n+2)).succ ≤ (0 : Fin (n+1)).succ.succ by change (1:ℕ) ≤ 2; decide))
    (fun j ↦ mon (show (0 : Fin (n+1)).succ.succ ≤ j.succ.succ.succ by
      change 2 ≤ j.val + 3; omega))
  let U := ‖z₂-z₁‖ * ‖z₃-z₁‖ * ‖z₃-z₂‖ *
    ∏ j, (‖u j-z₁‖ * ‖u j-z₂‖ * ‖u j-z₃‖)
  have hx : ‖x-z₁‖^6 * U ≤ 2^(3*n+3) * X^3 := by
    convert small using 2
    dsimp only [X, z₁, z₂, z₃, u]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (n := n+1), Fin.prod_univ_succ (n := n)]
    simp [Fin.tail_def, mul_assoc]
  have dv : ‖(vandermonde v).det‖ = U * ‖(vandermonde u).det‖ := by
    rw [det_head v, det_head (Fin.tail v), det_head (Fin.tail (Fin.tail v))]
    dsimp only [U, z₁, z₂, z₃, u]
    rw [Fin.prod_univ_succ (n := n+1), Fin.prod_univ_succ (n := n),
      Fin.prod_univ_succ (n := n)]
    simp only [Fin.tail_def, prod_mul_distrib]
    ring
  have htail : ‖(vandermonde u).det‖ ≤ (Real.sqrt n)^n * H^(n-1) := by
    simpa only [H, prod_pow] using diaz_vandermonde_tail u
  have hH : 1 ≤ H := one_le_prod₀ fun j _ ↦ le_max_left _ _
  have hM : H ≤ M := by
    dsimp only [M]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (n := n+1), Fin.prod_univ_succ (n := n)]
    change H ≤ max 1 _ * (max 1 _ * (max 1 _ * H))
    exact (le_mul_of_one_le_left (by linarith) (le_max_left ..)).trans
      ((le_mul_of_one_le_left (by positivity) (le_max_left ..)).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left ..)))
  have qH : H^(n-1) ≤ M^(n+3) :=
    (pow_le_pow_left₀ (by linarith) hM _).trans (pow_le_pow_right₀ (hH.trans hM) (by omega))
  have q2 : (2:ℝ)^(3*n+3) ≤ 2^(3*(n+3)) := pow_le_pow_right₀ (by norm_num) (by omega)
  have qn : (Real.sqrt n)^n ≤ ((n+3:ℕ):ℝ)^(((n+3:ℕ):ℝ)/2) := by
    have h1 : 1 ≤ Real.sqrt ((n+3:ℕ):ℝ) := by rw [Real.one_le_sqrt]; push_cast; linarith
    calc
      _ ≤ (Real.sqrt ((n+3:ℕ):ℝ))^n := by gcongr; exact_mod_cast (by omega : n ≤ n+3)
      _ ≤ (Real.sqrt ((n+3:ℕ):ℝ))^(n+3) := pow_le_pow_right₀ h1 (by omega)
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]; congr 1; ring
  have x0 : 0 ≤ X := prod_nonneg fun _ _ ↦ norm_nonneg _
  have xa : X^3 ≤ (A*X)^3 :=
    pow_le_pow_left₀ x0 (le_mul_of_one_le_left x0 ha) _
  change ‖x-z₁‖^6 ≤ _ * _ * _ * (A*M)^(n+3)
  calc
    _ ≤ ‖x-z₁‖^6 * (A^(n+3)*‖(vandermonde v).det‖) :=
      le_mul_of_one_le_right (by positivity) lower
    _ = (‖x-z₁‖^6 * U) * ‖(vandermonde u).det‖ * A^(n+3) := by rw [dv]; ring
    _ ≤ (2^(3*n+3) * X^3) * ((Real.sqrt n)^n * H^(n-1)) * A^(n+3) := by
      gcongr
    _ ≤ (2^(3*(n+3)) * (A*X)^3) * (((n+3:ℕ):ℝ)^(((n+3:ℕ):ℝ)/2) * M^(n+3)) * A^(n+3) := by
      gcongr
    _ = _ := by rw [mul_pow]; ring


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem selected_root {n : ℕ} (x : ℂ) (v : Fin n → ℂ)
    (hn : 0 < n) (mon : Monotone fun i ↦ ‖x - v i‖) (A : ℝ) (ha : 1 ≤ A)
    (he : A * (∏ i, ‖x - v i‖) ≤ 1) (lower : 1 ≤ A ^ n * ‖(vandermonde v).det‖) :
    ∃ i, ‖x-v i‖^6 ≤ (A * ∏ j, ‖x-v j‖)^3 * (2:ℝ)^(3*n) *
      (n:ℝ)^((n:ℝ)/2) * (A * ∏ j, max 1 ‖v j‖)^n := by
  by_cases big : 3 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' big
    exact ⟨0, three_roots_bound x v mon A ha lower⟩
  let i : Fin n := ⟨0,hn⟩
  let t := ‖x-v i‖
  let E := A * ∏ j, ‖x-v j‖
  have hE : t^n ≤ E := by
    calc
      t^n = ∏ _j : Fin n, t := by simp
      _ ≤ ∏ j, ‖x-v j‖ := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun j _ ↦ mon (show i ≤ j from Nat.zero_le _))
      _ ≤ E := le_mul_of_one_le_left (prod_nonneg fun _ _ ↦ norm_nonneg _) ha
  have ht : t ≤ 1 := le_of_pow_le_pow_left₀ hn.ne' zero_le_one (by simpa using hE.trans he)
  have tn : 0 ≤ t := norm_nonneg _
  have h₆ : t^6 ≤ E^3 := by
    calc
      _ ≤ t^(n*3) := pow_le_pow_of_le_one tn ht (by omega)
      _ = (t^n)^3 := pow_mul _ _ _
      _ ≤ E^3 := pow_le_pow_left₀ (pow_nonneg tn _) hE _
  have nd : (1:ℝ) ≤ n := by exact_mod_cast hn
  have cp : 1 ≤ (n:ℝ)^((n:ℝ)/2) := Real.one_le_rpow nd (by positivity)
  have mp : 1 ≤ A * ∏ j, max 1 ‖v j‖ := one_le_mul_of_one_le_of_one_le ha
    (one_le_prod₀ fun _ _ ↦ le_max_left ..)
  refine ⟨i,h₆.trans ?_⟩
  change E^3 ≤ E^3 * _ * _ * _
  calc
    E^3 ≤ E^3 * (2:ℝ)^(3*n) :=
      le_mul_of_one_le_right (by dsimp [E]; positivity) (one_le_pow₀ (by norm_num))
    _ ≤ _ := (le_mul_of_one_le_right (by dsimp [E]; positivity) cp).trans
      (le_mul_of_one_le_right (by dsimp [E]; positivity) (one_le_pow₀ mp))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem diazAt_all (x : ℝ) : DiazAt x := by
  classical
  intro Q hi hd he
  let P := Q.map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have deg : P.natDegree = Q.natDegree := natDegree_map_eq_of_injective hinj _
  have lc : P.leadingCoeff = (Q.leadingCoeff : ℂ) := leadingCoeff_map_of_injective hinj _
  obtain ⟨v, _, mon, roots⟩ := enumerate_roots (separable_complex hi hd) (x:ℂ)
  have ev : ‖P.eval (x:ℂ)‖ = |Q.eval₂ (Int.castRingHom ℝ) x| := by
    have coe : P.eval (x:ℂ) = (Q.eval₂ (Int.castRingHom ℝ) x : ℝ) := by
      change (Q.map (Int.castRingHom ℂ)).eval (x:ℂ) = Complex.ofRealHom _
      rw [eval_map, hom_eval₂, show Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ
          from Subsingleton.elim _ _, Complex.ofRealHom_eq_coe]
    rw [coe, Complex.norm_real, Real.norm_eq_abs]
  have value : ‖P.eval (x:ℂ)‖ = ‖P.leadingCoeff‖ * ∏ i, ‖(x:ℂ)-v i‖ := by
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots, roots, Multiset.map_map, norm_mul]
    exact congrArg (_ * ·) (norm_prod _ _)
  have measure : P.mahlerMeasure = ‖P.leadingCoeff‖ * ∏ i, max 1 ‖v i‖ := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, roots, Multiset.map_map]
    rfl
  have ha : 1 ≤ ‖P.leadingCoeff‖ := by
    rw [lc, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hi.ne_zero)
  have low := vander_lower hi hd deg.symm v roots
  rw [← lc] at low
  obtain ⟨i,bound⟩ := selected_root (x:ℂ) v (deg ▸ hd) mon _ ha
    (by rwa [← value, ev]) low
  refine ⟨v i, ?_, ?_⟩
  · have hr : v i ∈ P.roots := by rw [roots]; simp
    simpa only [P, IsRoot, eval_map] using (isRoot_of_mem_roots hr)
  · have pos := (zero_lt_one.trans_le (Polynomial.one_le_mahlerMeasure_of_ne_zero hi.ne_zero))
    rw [← value, ev, ← measure, deg] at bound
    rw [mul_comm (Real.log _) _, Real.exp_nat_mul, Real.exp_log pos]
    exact bound

end GammaMeasure

end
end

-- 来源单元：GammaScalarArithmetic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure.Scalar
open Real

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Value where
  val : ℝ
  lo : ℚ
  hi : ℚ
  ok : Bool
  sound : ok = true → (lo : ℝ) ≤ val ∧ val ≤ hi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rat (q : ℚ) : Value := ⟨q,q,q,true,fun _ => ⟨le_rfl,le_rfl⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def plus (a b : Value) : Value :=
  ⟨a.val+b.val,a.lo+b.lo,a.hi+b.hi,a.ok && b.ok,by
    intro h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    push_cast
    exact ⟨add_le_add (a.sound ha).1 (b.sound hb).1,add_le_add (a.sound ha).2 (b.sound hb).2⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def minus (a b : Value) : Value :=
  ⟨a.val-b.val,a.lo-b.hi,a.hi-b.lo,a.ok && b.ok,by
    intro h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    push_cast
    exact ⟨sub_le_sub (a.sound ha).1 (b.sound hb).2,sub_le_sub (a.sound ha).2 (b.sound hb).1⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def times (a b : Value) : Value :=
  ⟨a.val*b.val,
    min (a.lo*b.lo) (a.lo*b.hi) + (a.hi-a.lo)*min 0 b.lo,
    max (a.lo*b.lo) (a.lo*b.hi) + (a.hi-a.lo)*max 0 b.hi, a.ok && b.ok, by
    intro h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨al,au⟩ := a.sound ha
    obtain ⟨bl,bu⟩ := b.sound hb
    push_cast
    have pre : min ((a.lo:ℝ)*b.lo) (a.lo*b.hi) ≤ a.lo*b.val ∧
        (a.lo:ℝ)*b.val ≤ max ((a.lo:ℝ)*b.lo) ((a.lo:ℝ)*b.hi) := by
      by_cases s : 0 ≤ (a.lo:ℝ)
      · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_left bl s),
          (mul_le_mul_of_nonneg_left bu s).trans (le_max_right ..)⟩
      · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_left bu (le_of_not_ge s)),
          (mul_le_mul_of_nonpos_left bl (le_of_not_ge s)).trans (le_max_left ..)⟩
    have low := mul_le_mul_of_nonneg_left ((min_le_right 0 (b.lo:ℝ)).trans bl) (sub_nonneg.mpr al)
    have high := mul_le_mul_of_nonneg_left (bu.trans (le_max_right 0 (b.hi:ℝ))) (sub_nonneg.mpr al)
    constructor
    · nlinarith only [pre.1,low,mul_le_mul_of_nonpos_right (sub_le_sub_right au (a.lo:ℝ))
        (min_le_left 0 (b.lo:ℝ))]
    · nlinarith only [pre.2,high,mul_le_mul_of_nonneg_right (sub_le_sub_right au (a.lo:ℝ))
        (le_max_left 0 (b.hi:ℝ))]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def inv (a : Value) : Value :=
  ⟨a.val⁻¹,a.hi⁻¹,a.lo⁻¹,a.ok && decide (0 < a.lo),by
    intro h
    obtain ⟨ok,pos⟩ := Bool.and_eq_true_iff.mp h
    have p : (0:ℝ) < a.lo := by exact_mod_cast of_decide_eq_true pos
    have ⟨l,u⟩ := a.sound ok
    push_cast
    exact ⟨inv_anti₀ (p.trans_le l) u,inv_anti₀ p l⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def divide (a b : Value) := times a (inv b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maximum (a b : Value) : Value :=
  ⟨max a.val b.val,max a.lo b.lo,max a.hi b.hi,a.ok && b.ok,by
    intro h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    push_cast
    exact ⟨max_le_max (a.sound ha).1 (b.sound hb).1,max_le_max (a.sound ha).2 (b.sound hb).2⟩⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def enclose (a : Value) (lo hi : ℚ) : Value :=
  ⟨a.val,lo,hi,a.ok && decide (lo ≤ a.lo ∧ a.hi ≤ hi),by
    intro h
    obtain ⟨ok,cmp⟩ := Bool.and_eq_true_iff.mp h
    have ⟨l,u⟩ := of_decide_eq_true cmp
    exact ⟨(by exact_mod_cast l : (lo:ℝ) ≤ a.lo).trans (a.sound ok).1,
      (a.sound ok).2.trans (by exact_mod_cast u)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def precision : ℕ := 10^12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rounded (a : Value) : Value :=
  enclose a (⌊a.lo*precision⌋ / (precision:ℚ)) (⌈a.hi*precision⌉ / (precision:ℚ))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def root (a : Value) : Value :=
  let floorRoot (q : ℚ) := (⌊q*precision^2⌋₊.sqrt : ℚ) / precision
  let l := floorRoot a.lo
  let u := floorRoot a.hi + 1/precision
  ⟨sqrt a.val,l,u,a.ok && decide (0 ≤ l ∧ 0 ≤ u ∧ l^2 ≤ a.lo ∧ a.hi ≤ u^2),by
    intro h
    obtain ⟨ok,cmp⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,up,low,high⟩ := of_decide_eq_true cmp
    have ⟨al,au⟩ := a.sound ok
    have ls : (l:ℝ)^2 ≤ a.lo := by exact_mod_cast low
    refine ⟨le_sqrt_of_sq_le (ls.trans al),(sqrt_le_iff).2 ⟨by exact_mod_cast up,?_⟩⟩
    exact au.trans (by exact_mod_cast high)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def piBox : Value := ⟨π,3.141592653589793,3.141592653589794,true,by
  intro _
  norm_num
  constructor <;> linarith [pi_gt_d20,pi_lt_d20]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def logTwo : Value := ⟨log 2,0.6931471803,0.6931471808,true,by
  intro _
  norm_num
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9]⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance : Add Value := ⟨plus⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance : Sub Value := ⟨minus⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance : Mul Value := ⟨times⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance : Div Value := ⟨divide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance (n : ℕ) : OfNat Value n := ⟨rat n⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def powN (a : Value) : ℕ → Value
  | 0 => rat 1
  | n + 1 => powN a n * a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance : HPow Value ℕ Value := ⟨powN⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem rat_val (q : ℚ) : (rat q).val = q := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem val_num (n : ℕ) : (ofNat(n) : Value).val = n := by
  change ((n:ℚ):ℝ) = n
  norm_cast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem val_add (a b : Value) : (a+b).val = a.val+b.val := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem val_sub (a b : Value) : (a-b).val = a.val-b.val := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem val_mul (a b : Value) : (a*b).val = a.val*b.val := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem val_div (a b : Value) : (a/b).val = a.val/b.val := by
  change a.val * b.val⁻¹ = _
  rw [div_eq_mul_inv]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem val_pow (a : Value) (n : ℕ) : (a^n).val = a.val^n := by
  induction n with
  | zero => change ((1:ℚ):ℝ) = _; simp
  | succ n ih => exact (congrArg (· * a.val) ih).trans (pow_succ _ _).symm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem val_rounded (a : Value) : (rounded a).val = a.val := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def logSeries (z : ℚ) := ∑ i ∈ Finset.range 12, z^(2*i+1) / (2*(i:ℚ)+1)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def logMantissa (y : ℚ) : Value :=
  let z := (y-1)/(y+1)
  let s := logSeries z
  ⟨log y,2*s,2*(s+z^25/(1-z^2)),decide (0 ≤ z ∧ z < 1 ∧ (1+z)/(1-z) = y),by
    intro h
    obtain ⟨p,u,eq⟩ := of_decide_eq_true h
    have p' : (0:ℝ) ≤ z := by exact_mod_cast p
    have u' : (z:ℝ) < 1 := by exact_mod_cast u
    have eq' : (1+(z:ℝ))/(1-z) = y := by exact_mod_cast eq
    have l := sum_range_le_log_div p' u' 12
    have r := log_div_le_sum_range_add p' u' 12
    rw [eq'] at l r
    dsimp only [s,logSeries]
    push_cast
    norm_num1 at r
    constructor <;> linarith⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def logRat (q : ℚ) : Value :=
  let k₀ : ℤ := (q.num.natAbs.log2:ℤ) - q.den.log2
  let k := if q < (2:ℚ)^k₀ then k₀-1 else k₀
  let y := q/(2:ℚ)^k
  let v := plus (times (rat k) logTwo) (logMantissa y)
  ⟨log q,v.lo,v.hi,v.ok && decide (0 < q),by
    intro h
    obtain ⟨ok,pos⟩ := Bool.and_eq_true_iff.mp h
    have qp : (0:ℝ) < q := by exact_mod_cast of_decide_eq_true pos
    have hval : v.val = log q := by
      change ((k:ℚ):ℝ)*log 2 + log (y:ℝ) = _
      dsimp only [y]
      push_cast
      rw [Real.log_div qp.ne' (by positivity), Real.log_zpow]
      ring
    exact hval ▸ v.sound ok⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def logarithm (a : Value) : Value :=
  let l := logRat a.lo
  let u := logRat a.hi
  rounded ⟨log a.val,l.lo,u.hi,(a.ok && l.ok && u.ok) && decide (0 < a.lo),by
    intro h
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    obtain ⟨⟨⟨av,lv⟩,uv⟩,p⟩ := h
    have p' : (0:ℝ) < a.lo := by exact_mod_cast p
    have ⟨al,au⟩ := a.sound av
    exact ⟨(l.sound lv).1.trans (log_le_log p' al),
      (log_le_log (p'.trans_le al) au).trans (u.sound uv).2⟩⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sinSmall (x : Value) : Value :=
  let p := x - (x^(3:ℕ))/6
  let m := max |x.lo| |x.hi|
  let e := m^5/100
  ⟨sin x.val,p.lo-e,p.hi+e,(x.ok && p.ok) && decide (m ≤ 1),by
    intro h
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    obtain ⟨⟨hx,hp⟩,hm⟩ := h
    have mm : |x.val| ≤ (m:ℝ) := by
      dsimp only [m]
      push_cast
      apply abs_le.mpr
      constructor
      · exact (neg_le_neg (le_max_left ..)).trans ((neg_abs_le _).trans (x.sound hx).1)
      · exact (x.sound hx).2.trans ((le_abs_self _).trans (le_max_right ..))
    have ht := abs_le.mp (sin_bound (mm.trans (by exact_mod_cast hm)))
    have bd := pow_le_pow_left₀ (abs_nonneg _) mm 5
    have ⟨l,u⟩ := p.sound hp
    simp only [p,val_sub,val_div,val_pow,val_num] at l u
    dsimp only [e]
    push_cast
    constructor <;> linarith⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def triple (a : Value) := rounded (3*a - 4*(a^(3:ℕ)))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sine (x : Value) : Value :=
  let y := x / 243
  let s := triple (triple (triple (triple (triple (rounded (sinSmall y))))))
  ⟨sin x.val,s.lo,s.hi,s.ok,by
    intro ok
    have tri (a : Value) : (triple a).val = 3*a.val-4*a.val^3 := by
      norm_num [triple,val_rounded,val_sub,val_mul,val_num,val_pow]
    have hs : s.val = sin x.val := by
      dsimp only [s]
      repeat rw [tri]
      rw [show (rounded (sinSmall y)).val = sin (x.val / 243) by change sin (x / 243).val = _; simp]
      repeat rw [← sin_three_mul]
      congr 1
      ring
    exact hs ▸ s.sound ok⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def arcsine (x : Value) (l u : ℚ) : Value :=
  let sl := sine (rat l)
  let su := sine (rat u)
  ⟨arcsin x.val,l,u,(x.ok && sl.ok && su.ok) && decide
    (0 ≤ l ∧ l ≤ 3/2 ∧ 0 ≤ u ∧ u ≤ 3/2 ∧ -1 ≤ x.lo ∧ x.hi ≤ 1 ∧
       sl.hi ≤ x.lo ∧ x.hi ≤ su.lo),by
    intro h
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hx,hl⟩,hu⟩,lp,lu,up,uu,xl,xu,slx,xsu⟩ := h
    have ang (q : ℚ) (p : 0 ≤ q) (b : q ≤ 3/2) :
        (q:ℝ) ∈ Set.Icc (-(π/2)) (π/2) := by
      have p' : (0:ℝ) ≤ q := by exact_mod_cast p
      have b' : (q:ℝ) ≤ 3/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr b
      constructor <;> linarith [pi_gt_three]
    have ⟨lo,hi⟩ := x.sound hx
    have ran : x.val ∈ Set.Icc (-1:ℝ) 1 :=
      ⟨(by exact_mod_cast xl : (-1:ℝ) ≤ x.lo).trans lo, hi.trans (by exact_mod_cast xu)⟩
    exact ⟨(le_arcsin_iff_sin_le (ang _ lp lu) ran).2
        ((sl.sound hl).2.trans ((by exact_mod_cast slx : (sl.hi:ℝ) ≤ x.lo).trans lo)),
      (arcsin_le_iff_le_sin ran (ang _ up uu)).2
        (hi.trans ((by exact_mod_cast xsu : (x.hi:ℝ) ≤ su.lo).trans (su.sound hu).1))⟩⟩

end GammaMeasure.Scalar

end
end

-- 来源单元：GammaLatticePacking
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Finset Real Set
open scoped Interval

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quarter_circle_integral :
    (∫ x : ℝ in 0..1, sqrt (1-x^2)) = π/4 := by
  let f := fun x : ℝ => sqrt (1-x^2)
  have h : Continuous f := by unfold f; fun_prop
  have reflection : (∫ x : ℝ in -1..0, f x) = ∫ x : ℝ in 0..1, f x := by
    have sub := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := 0) f
    simpa [f] using sub
  have sum := intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (μ := MeasureTheory.volume) (-1) 0) (h.intervalIntegrable 0 1)
  rw [reflection] at sum
  change _ + _ = ∫ x : ℝ in -1..1, sqrt (1-x^2) at sum
  rw [integral_sqrt_one_sub_sq] at sum
  change (∫ x : ℝ in 0..1, f x) = π/4
  linarith



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lattice_chord_sum {R v : ℝ} (hr : 0 < R) (hv : 0 < v) {n : ℕ} (hn : v * n ≤ R) :
    ∑ k ∈ range n, sqrt (R^2-(v*(k+1:ℝ))^2) ≤ π*R^2/(4*v) := by
  let c := v/R
  let f := fun x : ℝ => sqrt (1-x^2)
  have hc : 0<c := div_pos hv hr
  have h : Continuous f := by unfold f; fun_prop
  have hcn : c*n≤1 := by dsimp [c]; rw [div_mul_eq_mul_div,div_le_one hr]; exact hn
  have anti : AntitoneOn (fun x : ℝ => f (c*x)) (Icc 0 (0+n)) := by
    intro x hx y _ hxy
    apply Real.sqrt_le_sqrt
    exact sub_le_sub_left (pow_le_pow_left₀ (mul_nonneg hc.le hx.1) (mul_le_mul_of_nonneg_left
        hxy hc.le) 2) 1
  have sum := anti.sum_le_integral
  simp only [zero_add,Nat.cast_add,Nat.cast_one] at sum
  have comp := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := (n:ℝ)) (f := f) c
  rw [mul_zero] at comp
  have mono : (∫ x in (0:ℝ)..c*n, f x) ≤ ∫ x in (0:ℝ)..1, f x := by
    apply intervalIntegral.integral_mono_interval le_rfl (by positivity) hcn
    · exact Filter.Eventually.of_forall (fun _ => Real.sqrt_nonneg _)
    · exact h.intervalIntegrable 0 1
  have expr (q : ℝ) : sqrt (R^2-(v*q)^2) = R*f (c*q) := by
    rw [show R^2-(v*q)^2 = R^2*(1-(c*q)^2) by dsimp [c]; field_simp]
    rw [Real.sqrt_mul (sq_nonneg R),Real.sqrt_sq hr.le]
  simp_rw [expr,← mul_sum]
  have hi : c*(∑ k ∈ range n, f (c*((k:ℝ)+1))) ≤ π/4 := by
    calc _ ≤ c*(∫ x in (0:ℝ)..n, f (c*x)) := mul_le_mul_of_nonneg_left sum hc.le
         _ = _ := comp
         _ ≤ _ := mono
         _ = _ := quarter_circle_integral
  apply (le_div_iff₀ (by positivity : 0<4*v)).mpr
  have cv : c*R=v := div_mul_cancel₀ _ hr.ne'
  nlinarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg (2*R)),
    congrArg (fun x : ℝ => (4*R)*(∑ k ∈ range n, f (c*((k:ℝ)+1)))*x) cv]




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shifted_row_card (I : Finset ℤ) (x w : ℝ) (hw : 0 ≤ w)
    (positions : ∀ j ∈ I, |(j : ℝ) - x| ≤ w) : (I.card:ℝ) ≤ 2*w+1 := by
  by_cases h : I.Nonempty
  · let a := I.min' h
    let b := I.max' h
    have sub : I ⊆ Finset.Icc a b := fun i hi =>
      Finset.mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
    have ab : a≤b := le_max' _ _ (min'_mem _ h)
    have count : (I.card:ℤ) ≤ b+1-a := by
      rw [← Int.card_Icc_of_le a b (by omega)]
      exact_mod_cast Finset.card_le_card sub
    have count' : (I.card:ℝ) ≤ (b:ℝ)+1-a := by exact_mod_cast count
    have lo := (abs_le.mp (positions a (min'_mem _ h))).1
    have hi := (abs_le.mp (positions b (max'_mem _ h))).2
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp; linarith




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lattice_disk_count (I : Finset (ℤ × ℤ)) (offset : ℤ → ℝ)
    {R v : ℝ} (hr : 0 < R) (hv : 0 < v) (hv' : v ≤ 1)
    (inside : ∀ i ∈ I, ((i.1 : ℝ) - offset i.2) ^ 2 + (v * i.2) ^ 2 ≤ R ^ 2) :
    (I.card:ℝ) ≤ π/v*(R+9/10)^2 := by
  let n := ⌊R/v⌋₊
  have dn : v*n≤R := by
    have bound := Nat.floor_le (div_nonneg hr.le hv.le)
    exact (by simpa [mul_comm,n] using (le_div_iff₀ hv).mp bound)
  let w := fun j : ℤ => sqrt (R^2-(v*j)^2)
  let f := fun j : ℤ => 2*w j+1
  have symm : f.Even := by intro j; simp [f,w]
  have Maps : (I:Set (ℤ × ℤ)).MapsTo Prod.snd (Finset.Icc (-(n:ℤ)) n) := by
    intro i hi
    have hit := inside i hi
    have half : v*(i.2.natAbs:ℝ) ≤ R := by
      rw [Nat.cast_natAbs,Int.cast_abs,← abs_of_pos hv,← abs_mul]
      exact (sq_le_sq.mp (by nlinarith [sq_nonneg ((i.1:ℝ)-offset i.2)] :
          (v*(i.2:ℝ))^2 ≤ R^2)).trans_eq (abs_of_pos hr)
    have bound : i.2.natAbs≤n := Nat.le_floor ((le_div_iff₀ hv).mpr (by linarith))
    apply Finset.mem_Icc.mpr
    omega
  have row (j : ℤ) : ((I.filter (fun i => i.2=j)).card:ℝ) ≤ f j := by
    let S := I.filter (fun i => i.2=j)
    have inject : Set.InjOn Prod.fst (S:Set (ℤ × ℤ)) := by
      intro i hi k hk h
      exact Prod.ext h ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
    rw [← card_image_of_injOn inject]
    apply shifted_row_card _ (offset j) (w j) (Real.sqrt_nonneg _)
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    obtain ⟨hit,rfl⟩ := mem_filter.mp hi
    apply Real.abs_le_sqrt
    linarith [inside i hit]
  have all : (I.card:ℝ) ≤ ∑ j ∈ Finset.Icc (-(n:ℤ)) n, f j := by
    exact (by simpa only [← Nat.cast_sum, ← card_eq_sum_card_fiberwise Maps] using
      sum_le_sum (fun j (_ : j ∈ Finset.Icc (-(n:ℤ)) n) => row j))
  rw [sum_Icc_of_even_eq_range symm, sum_range_succ'] at all
  simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one,
      sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one,
      CharP.cast_eq_zero, Int.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, Real.sqrt_sq hr.le, smul_add, Nat.cast_ofNat, f,
      w] at all
  have chords := lattice_chord_sum hr hv dn
  have upper : v*(I.card:ℝ) ≤ π*R^2 + (2*v+2)*R+v := by
    nlinarith [mul_le_mul_of_nonneg_left all hv.le,(le_div_iff₀ (by positivity : 0<4*v)).mp chords]
  rw [div_mul_eq_mul_div,le_div_iff₀ hv]
  have linear : (2*v+2)*R ≤ ((18/10:ℝ)*π)*R := by
    gcongr; linarith [Real.pi_gt_three]
  nlinarith [Real.pi_gt_three]
end GammaMeasure

end
end

