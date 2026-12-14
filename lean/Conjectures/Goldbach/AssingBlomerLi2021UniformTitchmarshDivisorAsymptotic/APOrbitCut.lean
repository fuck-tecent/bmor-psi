import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitReg

/-! The majorant on the long variable, a smooth substitute for division, and an exponential of bounded derivatives. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open MeasureTheory

def long : ContDiffBump (1:ℝ) := ⟨1/2,3/4,by norm_num,by norm_num⟩

def big (t : ℝ) : ℂ := long t

theorem long_one {x : ℝ} (hx : 1/2 ≤ x) (hu : x ≤ 1) : long x = 1 := by
  apply long.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  change -(1/2:ℝ) ≤ x - 1 ∧ x - 1 ≤ 1/2
  constructor <;> linarith

theorem long_support {x : ℝ} (hx : long x ≠ 0) : 1/4 < x ∧ x < 2 := by
  have hm : x ∈ Function.support long := hx
  rw [long.support_eq,Metric.mem_ball,Real.dist_eq,abs_lt] at hm
  change -(3/4:ℝ) < x-1 ∧ x-1 < 3/4 at hm
  constructor <;> linarith [hm.1,hm.2]

theorem big_support : Supported big := by
  intro x hx
  have ht := long_support (x:=x) (fun h => hx (by simp [big,h]))
  constructor <;> linarith [ht.1,ht.2]

theorem big_smooth : ContDiff ℝ ∞ big := Complex.ofRealCLM.contDiff.comp long.contDiff

theorem big_compact : HasCompactSupport big := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a:=(0:ℝ)) (b:=4)) fun x hx => ?_
  exact ⟨(big_support x hx).1.le,(big_support x hx).2⟩

def majorant : 𝓢(ℝ,ℂ) := big_compact.toSchwartzMap big_smooth

def majorHat : ℝ → ℂ := 𝓕 big

theorem major_hat (x : ℝ) : 𝓕 majorant x = majorHat x := rfl

private def cap : ContDiffBump (7/4:ℝ) := ⟨5/4,3/2,by norm_num,by norm_num⟩

def invp (t : ℝ) : ℝ := cap t * t⁻¹

theorem invp_eq {x : ℝ} (hx : x ∈ Set.Icc (1/2:ℝ) 3) : invp x = x⁻¹ := by
  rw [invp,cap.one_of_mem_closedBall,one_mul]
  rw [Metric.mem_closedBall, Real.dist_eq,abs_le]
  change -(5/4:ℝ) ≤ x - 7/4 ∧ x - 7/4 ≤ 5/4
  constructor <;> linarith [hx.1,hx.2]

theorem invp_compact : HasCompactSupport invp := cap.hasCompactSupport.mul_right

theorem invp_smooth : ContDiff ℝ ∞ invp := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)] with y hy
    have hc : cap y = 0 := by
      by_contra h
      have hm : y ∈ Function.support cap := h
      rw [cap.support_eq,Metric.mem_ball,Real.dist_eq,abs_lt] at hm
      change -(3/2:ℝ) < y-7/4 ∧ y-7/4 < 3/2 at hm
      linarith [hm.1]
    simp [invp,hc]
  exact cap.contDiffAt.mul (contDiffAt_id.inv hx)

theorem invp_reg (n : ℕ) : ∃ C : ℝ, Reg n C 1 invp :=
  reg_schwartz (invp_compact.toSchwartzMap invp_smooth) n

theorem invp_c_reg (n : ℕ) : ∃ C : ℝ, Reg n C 1 (fun t => (invp t : ℂ)) := by
  have hc : HasCompactSupport (fun t => (invp t : ℂ)) := by
    refine invp_compact.mono ?_
    exact fun x h => fun hh => h (by simp [hh])
  exact reg_schwartz (hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp invp_smooth)) n

theorem reg_exp (n : ℕ) : ∃ C : ℝ, Reg n C 1 expo := by
  let d : ℂ := 2 * Real.pi * Complex.I
  have he : ∀ j : ℕ, iteratedDeriv j expo = fun t => d^j * expo t := by
    intro j
    induction j with
    | zero => simp
    | succ i ih =>
      rw [iteratedDeriv_succ,ih]
      funext t
      have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := by
        simpa using! (Complex.ofRealCLM.hasDerivAt (x := t))
      rw [show expo = (fun t : ℝ => Complex.exp (d*t)) by rfl,
        ((h.const_mul d).cexp.const_mul (d^i)).deriv]
      ring
  refine ⟨(max 1 ‖d‖)^n,(contDiff_const.mul Complex.ofRealCLM.contDiff).cexp,
    one_le_pow₀ (le_max_left _ _), le_rfl, ?_⟩
  intro x j hj
  rw [he,norm_mul,norm_pow,norm_expo,mul_one,one_pow,mul_one]
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖d‖) j).trans
    (pow_le_pow_right₀ (le_max_left _ _) hj)

end TDAP.Complete
end
