import Mathlib.Data.Finset.Functor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Module
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
namespace TopAiry
open Finset
noncomputable section
open scoped Classical

def wave (u : ℝ) : ℂ := Complex.exp (Complex.I*u)

def airy (u x : ℝ) : ℂ := wave (2*Real.pi*(x^3/3+2*u*x))

def cube (K : ℕ) : ℝ := (K:ℝ)^(1/3:ℝ)

def sixth (K : ℕ) : ℝ := (K:ℝ)^(1/6:ℝ)

def count (K : ℕ) : ℕ := ⌈Real.sqrt K⌉₊

def param (K : ℕ) (b u : ℝ) : ℝ := b + u / cube K

def phase (K : ℕ) (b u x : ℝ) : ℝ :=
  ((K:ℝ) + param K b u)^2 * Real.log ((K:ℝ)/((K:ℝ)-x)) -
    (((K:ℝ)+2*b)*x+x^2/2)

def atom (K : ℕ) (b u : ℝ) (m : ℕ) : ℂ := wave (2*Real.pi*phase K b u m)

def block (K : ℕ) (b u : ℝ) : ℂ := (∑ m ∈ range (count K), atom K b u m) / (cube K:ℂ)

def top (K : ℕ) : Finset ℝ := (Finset.Icc 1 K).filter (fun n => (K:ℝ)-Real.sqrt K < n)

def energy (K : ℕ) (p : ℝ) : ℝ :=
  let t := 2*Real.pi*((K:ℝ)+p)^2
  let A := ∑ n ∈ top K, wave (t*Real.log ((K:ℝ)/n)) / (Real.sqrt n:ℂ)
  ‖A‖^2 / (∑ n ∈ top K, 1/(n:ℝ))

end
end TopAiry

namespace TopAiry
open Filter Finset
noncomputable section

theorem cube_pow (K : ℕ) : (cube K)^3 = (K:ℝ) := by
  rw [cube,←Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem sixth_pow (K : ℕ) : (sixth K)^2 = cube K := by
  rw [sixth,cube,←Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem root_eq (K : ℕ) : Real.sqrt K = sixth K * cube K := by
  rw [←sixth_pow,←pow_succ',sixth,←Real.rpow_mul_natCast (by positivity),Real.sqrt_eq_rpow]
  norm_num

theorem cube_sq (K : ℕ) : (cube K)^2 = Real.sqrt K * sixth K := by
  rw [root_eq,←sixth_pow]
  ring

theorem sixth_lim : Tendsto sixth atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp tendsto_natCast_atTop_atTop

theorem cube_lim : Tendsto cube atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop

structure Big (K : ℕ) (U R : ℝ) : Prop where
  up : 0 ≤ U
  room : 4*(U+1) ≤ R
  growth : 8*R^2 ≤ sixth K

def first (K : ℕ) (R : ℝ) : ℕ := ⌈R * cube K⌉₊

def last (K : ℕ) (R : ℝ) : ℕ := ⌊Real.sqrt K - cube K/R⌋₊

variable {K : ℕ} {U R b u : ℝ}

theorem Big.r4 (h : Big K U R) : 4 ≤ R := by linarith [h.room,h.up]

theorem Big.rp (h : Big K U R) : 0 < R := by linarith [h.r4]

theorem Big.sr (h : Big K U R) : 8*R ≤ sixth K := by
  apply le_trans _ h.growth
  nlinarith [h.r4]

theorem Big.s4 (h : Big K U R) : 4 ≤ sixth K := by linarith [h.sr,h.r4]

theorem Big.cs (h : Big K U R) : sixth K ≤ cube K := by
  rw [←sixth_pow]
  nlinarith [h.s4]

theorem Big.cp (h : Big K U R) : 0 < cube K := by linarith [h.s4,h.cs]

theorem Big.c1 (h : Big K U R) : 1 ≤ cube K := by linarith [h.s4,h.cs]

theorem Big.hc (h : Big K U R) : cube K ≤ Real.sqrt K := by
  rw [root_eq]
  exact le_mul_of_one_le_left h.cp.le (by linarith [h.s4])

theorem Big.h4 (h : Big K U R) : 4 ≤ Real.sqrt K := h.s4.trans (h.cs.trans h.hc)

theorem Big.hp (h : Big K U R) : 0 < Real.sqrt K := by linarith [h.h4]

theorem Big.kp (h : Big K U R) : 0 < (K:ℝ) := by
  exact Real.sqrt_pos.mp h.hp

theorem Big.hk (h : Big K U R) : 2 * Real.sqrt K ≤ K := by
  nlinarith [h.h4,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) K)]

theorem Big.lt (h : Big K U R) : Real.sqrt K < K := by linarith [h.hk,h.hp]

theorem Big.param_bounds (h : Big K U R) (hb : b = 1/4 ∨ b = 3/4) (hu : |u| ≤ U) :
    0 ≤ param K b u ∧ param K b u ≤ 1 := by
  have hu' : |u/cube K| ≤ 1/4 := by
    rw [abs_div,abs_of_pos h.cp,div_le_iff₀ h.cp]
    linarith [h.room,h.sr,h.cs,h.up]
  unfold param
  rcases hb with rfl|rfl <;> constructor <;> linarith [(abs_le.mp hu').1,(abs_le.mp hu').2]

theorem Big.d1 (h : Big K U R) : 1 ≤ cube K/R := by
  rw [le_div_iff₀ h.rp]
  linarith [h.sr,h.cs,h.r4]

theorem Big.dhi (h : Big K U R) : cube K/R ≤ cube K :=
  div_le_self h.cp.le (by linarith [h.r4])

theorem Big.spacing (h : Big K U R) :
    (R+2*U)*sixth K + 2 ≤ cube K/R := by
  have hs : 0 ≤ sixth K := by linarith [h.s4]
  have hs' := mul_le_mul_of_nonneg_right h.growth hs
  have hru : R+2*U ≤ 2*R := by linarith [h.room,h.up]
  have h₁ := mul_le_mul_of_nonneg_right hru hs
  have h₂ : 1 ≤ R * sixth K := one_le_mul_of_one_le_of_one_le
    (by linarith [h.r4]) (by linarith [h.s4])
  rw [le_div_iff₀ h.rp,←sixth_pow]
  have h₃ := mul_le_mul_of_nonneg_right (show (R+2*U)*sixth K + 2 ≤ 8*R*sixth K by
    linarith) h.rp.le
  nlinarith only [h₃,hs']

theorem Big.first_le (h : Big K U R) : (first K R:ℝ) ≤ R*cube K + 1 :=
  (Nat.ceil_lt_add_one (mul_nonneg h.rp.le h.cp.le)).le

theorem Big.first_start (_h : Big K U R) : R*cube K ≤ (first K R:ℝ) := Nat.le_ceil _

theorem Big.last_le (h : Big K U R) : (last K R:ℝ) ≤ Real.sqrt K - cube K/R :=
  Nat.floor_le (sub_nonneg.mpr (h.dhi.trans h.hc))

theorem Big.first_last (h : Big K U R) : first K R ≤ last K R := by
  apply Nat.le_floor
  have h₁ := mul_le_mul_of_nonneg_right (show R+2 ≤ sixth K by linarith [h.sr,h.r4]) h.cp.le
  rw [root_eq]
  linarith [h.first_le,h.dhi,h.c1]

theorem Big.last_count (h : Big K U R) : last K R ≤ count K := by
  have hh : Real.sqrt K ≤ (count K:ℝ) := Nat.le_ceil _
  exact_mod_cast (show (last K R:ℝ) ≤ (count K:ℝ) by linarith [h.last_le,h.d1])

theorem Big.back_width (h : Big K U R) : ((count K - last K R : ℕ):ℝ) ≤ 3*(cube K/R) := by
  rw [Nat.cast_sub h.last_count]
  have h₁ : (count K:ℝ) < Real.sqrt K + 1 := Nat.ceil_lt_add_one h.hp.le
  have h₂ : Real.sqrt K - cube K/R < (last K R:ℝ) + 1 := Nat.lt_floor_add_one _
  linarith [h.d1]

end
end TopAiry

noncomputable section
namespace AiryArc
open Real Finset
open scoped ComplexConjugate

def wave (t : ℝ) := Complex.exp (↑(2*π*t) * Complex.I)
lemma wave_add (a b : ℝ) : wave (a+b) = wave a * wave b := by
  unfold wave
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma wave_sub (a b : ℝ) : wave (a-b) = wave a * conj (wave b) := by
  unfold wave
  rw [mul_sub,Complex.ofReal_sub,sub_mul,sub_eq_add_neg,Complex.exp_add]
  simp [← Complex.exp_conj,map_ofNat]

lemma wave_nat (n : ℕ) : wave n = 1 := by
  unfold wave
  rw [show ↑(2*π*(n:ℝ)) * Complex.I = (n:ℂ) * (2*π*Complex.I) by push_cast; ring,
    Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]

lemma wave_zero : wave 0 = 1 := by simpa using wave_nat 0

lemma wave_norm (a : ℝ) : ‖wave a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma wave_cts : Continuous wave := by unfold wave; fun_prop

def cotan (x : ℝ) := cos (π*x) / sin (π*x)
def scale (x : ℝ) : ℂ := 1/2 + (cotan x:ℂ) * Complex.I / 2

lemma sin_low {R x : ℝ} (hR : 0 < R) (hx : 1/R ≤ x) (hy : x ≤ 1-1/R) :
    2/R ≤ sin (π*x) := by
  have aux (z : ℝ) (hz : 1/R ≤ z) (hl : z ≤ 1/2) : 2/R ≤ sin (π*z) := by
    have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz
    have ht := Real.mul_le_sin (show 0 ≤ π*z by positivity)
      (by nlinarith only [mul_le_mul_of_nonneg_left hl pi_pos.le])
    rw [show (2:ℝ) / π * (π*z) = 2*z by field_simp] at ht
    rw [show (2:ℝ)/R = 2*(1/R) by ring]
    linarith
  rcases le_total x (1/2) with h|h
  · exact aux x hx h
  · have h' := aux (1-x) (by linarith) (by linarith)
    rwa [mul_sub,mul_one,Real.sin_pi_sub] at h'

lemma cotan_bound {R x : ℝ} (hR : 0 < R) (hx : 1/R ≤ x) (hy : x ≤ 1-1/R) :
    |cotan x| ≤ R := by
  have hs := sin_low hR hx hy
  have hp : 0 < sin (π*x) := lt_of_lt_of_le (by positivity) hs
  rw [cotan,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [div_le_iff₀ hR] at hs
  linarith [abs_cos_le_one (π*x)]

lemma cotan_down {R x y : ℝ} (hR : 0 < R) (hx : 1/R ≤ x) (h : x ≤ y) (hy : y ≤ 1-1/R) :
    cotan y ≤ cotan x := by
  have h0 : 0 < 2/R := by positivity
  rw [cotan,cotan,div_le_div_iff₀ (h0.trans_le (sin_low hR (hx.trans h) hy))
    (h0.trans_le (sin_low hR hx (h.trans hy)))]
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy1 : y ≤ 1 := by linarith [show 0 < 1/R by positivity]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ π*y-π*x from sub_nonneg.mpr (mul_le_mul_of_nonneg_left h pi_pos.le))
    (by nlinarith only [mul_le_mul_of_nonneg_left hy1 pi_pos.le,mul_nonneg pi_pos.le hx0.le])
  rw [Real.sin_sub] at hs
  linarith

lemma scale_id {x : ℝ} (hx : sin (π*x) ≠ 0) : scale x * (1-wave x) = 1 := by
  have hc : (sin (π*x) : ℂ)^2 + (cos (π*x) : ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (π*x)
  have hs : (sin (π*x) : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [scale,cotan,Complex.ofReal_div,wave,Complex.exp_mul_I,← Complex.ofReal_cos,
    ← Complex.ofReal_sin,show 2*π*x = 2*(π*x) by ring,Real.sin_two_mul,Real.cos_two_mul]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
  field_simp
  linear_combination (2*(cos (π*x):ℂ)*Complex.I) * (-hc) -
    2 * (cos (π*x):ℂ)^2 * (sin (π*x):ℂ) * Complex.I_sq

lemma scale_bound {R x : ℝ} (hR : 1 ≤ R) (hx : 1/R ≤ x) (hy : x ≤ 1-1/R) :
    ‖scale x‖ ≤ R := by
  have hb := cotan_bound (by linarith : 0 < R) hx hy
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_one,norm_div,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  linarith

lemma scale_change {x y : ℝ} (h : cotan y ≤ cotan x) :
    ‖scale y - scale x‖ = (cotan x - cotan y)/2 := by
  rw [show scale y - scale x = -((↑(cotan x - cotan y):ℂ)*Complex.I/2) by
    unfold scale; push_cast; ring, norm_neg,norm_div,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)]
  norm_num

lemma step_sum (a b : ℕ) (h : a < b) (u v : ℕ → ℂ) :
    ∑ i ∈ Ico a b, u i * (v i - v (i+1)) =
      u a*v a - u (b-1)*v b + ∑ i ∈ Ico a (b-1), (u (i+1)-u i)*v (i+1) := by
  have hab : a ≤ b-1 := by omega
  have hm := sum_Ico_sub (fun i => u i * v i) hab
  have he (i : ℕ) : u i * (v i - v (i+1)) =
      (u (i+1)-u i)*v (i+1) - (u (i+1)*v (i+1) - u i*v i) := by ring
  have hp := sum_Ico_succ_top hab (fun i => u i*(v i - v (i+1)))
  rw [show b-1+1=b by omega] at hp
  rw [hp,sum_congr rfl (fun i _ => he i),sum_sub_distrib,hm]
  ring

lemma arc_sum {a b : ℕ} (hab : a ≤ b) {R : ℝ} (hR : 1 ≤ R) (y : ℕ → ℂ) (v : ℕ → ℝ)
    (hn : ∀ d, ‖y d‖ = 1)
    (hv : ∀ i ∈ Ico a b, 1/R ≤ v i ∧ v i ≤ 1-1/R ∧ y (i+1) = y i * wave (v i))
    (hm : ∀ i ∈ Ico a (b-1), v i ≤ v (i+1)) : ‖∑ i ∈ Ico a b, y i‖ ≤ 3*R := by
  rcases hab.eq_or_lt with hab|hab
  · rw [hab,Ico_self,sum_empty,norm_zero]; linarith
  have ha := hv a (mem_Ico.mpr ⟨le_rfl,hab⟩)
  have hb := hv (b-1) (mem_Ico.mpr ⟨by omega,by omega⟩)
  have hr : 0 < R := by linarith
  have he : (∑ i ∈ Ico a b, y i) =
      ∑ i ∈ Ico a b, scale (v i)*(y i - y (i+1)) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨h1,h2,h3⟩ := hv i hi
    have hs := scale_id (x := v i) (ne_of_gt (lt_of_lt_of_le (by positivity) (sin_low hr h1 h2)))
    rw [h3,← mul_one_sub,mul_left_comm,hs,mul_one]
  rw [he,step_sum a b hab (fun i => scale (v i)) y]
  apply (norm_add_le _ _).trans
  have hA := scale_bound hR ha.1 ha.2.1
  have hB := scale_bound hR hb.1 hb.2.1
  have hE := norm_sub_le (scale (v a)*y a) (scale (v (b-1))*y b)
  rw [norm_mul,norm_mul,hn,hn,mul_one,mul_one] at hE
  have hF : ‖∑ i ∈ Ico a (b-1), (scale (v (i+1))-scale (v i))*y (i+1)‖ ≤ R := by
    apply (norm_sum_le _ _).trans
    have hchange : ∀ i ∈ Ico a (b-1), ‖(scale (v (i+1))-scale (v i))*y (i+1)‖ =
        (cotan (v i) - cotan (v (i+1)))/2 := by
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      rw [norm_mul, hn, mul_one, scale_change (cotan_down hr
        (hv i (mem_Ico.mpr ⟨hl,by omega⟩)).1 (hm i hi)
        (hv (i+1) (mem_Ico.mpr ⟨by omega, by omega⟩)).2.1)]
    rw [sum_congr rfl hchange, ← sum_div,
      show (∑ i ∈ Ico a (b-1), (cotan (v i)-cotan (v (i+1)))) =
        cotan (v a)-cotan (v (b-1)) by
        have hh := sum_Ico_sub (fun i => cotan (v i)) (show a ≤ b-1 by omega)
        rw [sum_sub_distrib] at hh ⊢; linarith]
    linarith [(abs_le.mp (cotan_bound hr ha.1 ha.2.1)).2,
      (abs_le.mp (cotan_bound hr hb.1 hb.2.1)).1]
  linarith only [hE,hA,hB,hF]

end AiryArc
end

namespace TopAiry
open Finset
noncomputable section

def rate (K : ℕ) (b u x : ℝ) : ℝ :=
  2*u/cube K + (x + param K b u)^2 / ((K:ℝ)-x)

def step (K : ℕ) (b u : ℝ) (m : ℕ) : ℝ :=
  phase K b u ((m:ℝ)+1) - phase K b u m

variable {K : ℕ} {U R b u x y : ℝ}

theorem rate_deriv (hK : 0 < (K:ℝ)) (hx : x < (K:ℝ)) (b u : ℝ) :
    HasDerivAt (phase K b u) (rate K b u x) x := by
  have hd := hasDerivAt_id' x
  have hn := sub_pos.mpr hx
  have hlog := (((hasDerivAt_const x (K:ℝ)).div (hd.const_sub (K:ℝ)) hn.ne').log
    (div_pos hK hn).ne')
  have hf := (hlog.const_mul (((K:ℝ)+param K b u)^2)).sub
    ((hd.const_mul ((K:ℝ)+2*b)).add ((hd.pow 2).div_const 2))
  convert hf using 1
  · rfl
  unfold rate param
  simp only [Pi.div_apply]
  have hc : 0 < cube K := by unfold cube; positivity
  field_simp
  ring

theorem rate_mono (hp : 0 ≤ param K b u) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < (K:ℝ)) :
    rate K b u x ≤ rate K b u y := by
  unfold rate
  apply add_le_add_right
  apply div_le_div₀
  · exact sq_nonneg _
  · exact pow_le_pow_left₀ (add_nonneg hx hp) (by linarith) 2
  · exact sub_pos.mpr hy
  · linarith

theorem Big.pick (h : Big K U R) {m : ℕ} (hm : m < last K R) (b u : ℝ) :
    ∃ x ∈ Set.Ioo (m:ℝ) (m+1), step K b u m = rate K b u x := by
  have hu : (m:ℝ)+1 ≤ last K R := by exact_mod_cast hm
  have hd : ∀ x ∈ Set.Icc (m:ℝ) (m+1), HasDerivAt (phase K b u) (rate K b u x) x :=
    fun x hx => rate_deriv h.kp (by linarith [hx.2,h.last_le,h.d1,h.lt]) b u
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ _
    (by linarith : (m:ℝ) < m+1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Set.Ioo_subset_Icc_self hx))
  refine ⟨x,hx,?_⟩
  rw [he,show (m:ℝ)+1-m=1 by ring,div_one]
  rfl

theorem Big.rate_lower (h : Big K U R) (hu : |u| ≤ U) (hp : 0 ≤ param K b u)
    (hx : R*cube K ≤ x) (hy : x < (K:ℝ)) :
    1 / (cube K / R) ≤ rate K b u x := by
  have hx0 : 0 ≤ x := (mul_nonneg h.rp.le h.cp.le).trans hx
  have hd := sub_pos.mpr hy
  have h₁ : (R*cube K)^2 / (K:ℝ) ≤ (x + param K b u)^2 / ((K:ℝ)-x) := by
    apply div_le_div₀
    · exact sq_nonneg _
    · exact pow_le_pow_left₀ (mul_nonneg h.rp.le h.cp.le) (by linarith) 2
    · exact hd
    · linarith
  have h₂ : (R*cube K)^2 / (K:ℝ) = R^2 / cube K := by
    have hc := h.cp
    rw [←cube_pow K]
    field_simp
  unfold rate
  apply le_trans _ (add_le_add_right h₁ _)
  rw [h₂,←add_div,one_div,inv_div]
  apply div_le_div_of_nonneg_right _ h.cp.le
  nlinarith [h.r4,h.room,(abs_le.mp hu).1]

theorem Big.rate_upper (h : Big K U R) (hu : |u| ≤ U)
    (hp : 0 ≤ param K b u ∧ param K b u ≤ 1) (hx : 0 ≤ x)
    (hy : x ≤ Real.sqrt K - cube K/R) :
    rate K b u x ≤ 1 - 1 / (cube K / R) := by
  have hxk : x ≤ Real.sqrt K := by linarith [h.d1]
  have hd : 0 < (K:ℝ)-x := by linarith [h.lt]
  have ht : (x+param K b u)^2 ≤ (K:ℝ) - (cube K/R-1)*Real.sqrt K := by
    have h₁ : x+param K b u ≤ Real.sqrt K := by linarith [hp.2,h.d1]
    have h₂ : x+param K b u ≤ Real.sqrt K - (cube K/R-1) := by linarith [hp.2]
    have hh := mul_le_mul h₂ h₁ (add_nonneg hx hp.1)
      ((add_nonneg hx hp.1).trans h₂)
    nlinarith only [hh,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) K)]
  have hv : ((R+2*U)/cube K)*((K:ℝ)-x) ≤ (cube K/R-2)*Real.sqrt K := by
    have hc := h.cp
    have hu₀ := h.up
    have hr := h.rp
    calc
      _ ≤ ((R+2*U)/cube K)*(K:ℝ) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ hx) (by positivity)
      _ = (R+2*U)*sixth K*Real.sqrt K := by
        have hk : (K:ℝ) = (sixth K*cube K)*Real.sqrt K := by
          rw [←root_eq,←sq,Real.sq_sqrt (Nat.cast_nonneg _)]
        conv_lhs => rhs; rw [hk]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [h.spacing]) h.hp.le
  have ht' : (x+param K b u)^2 / ((K:ℝ)-x) ≤ 1 - (R+2*U)/cube K := by
    rw [div_le_iff₀ hd]
    linarith only [hv,ht,hxk]
  have hu' : 2*u/cube K ≤ 2*U/cube K :=
    div_le_div_of_nonneg_right (by linarith [(abs_le.mp hu).2]) h.cp.le
  unfold rate
  rw [one_div,inv_div]
  apply (add_le_add hu' ht').trans
  exact le_of_eq (by ring)

end
end TopAiry

namespace TopAiry
open Finset
noncomputable section

theorem as_arc (K : ℕ) (b u : ℝ) (m : ℕ) :
    atom K b u m = AiryArc.wave (phase K b u m) := by
  unfold atom wave AiryArc.wave
  rw [mul_comm]

theorem atom_norm (K : ℕ) (b u : ℝ) (m : ℕ) : ‖atom K b u m‖ = 1 := by
  rw [as_arc,AiryArc.wave_norm]

theorem atom_step (K : ℕ) (b u : ℝ) (m : ℕ) :
    atom K b u (m+1) = atom K b u m * AiryArc.wave (step K b u m) := by
  rw [as_arc,as_arc,←AiryArc.wave_add,step,Nat.cast_add,Nat.cast_one,add_sub_cancel]

variable {K : ℕ} {U R b u : ℝ}

theorem Big.arc_bound (h : Big K U R) (hb : b = 1/4 ∨ b = 3/4) (hu : |u| ≤ U) :
    ‖∑ m ∈ Ico (first K R) (last K R), atom K b u m‖ ≤ 3 * (cube K/R) := by
  have hp := h.param_bounds hb hu
  apply AiryArc.arc_sum h.first_last h.d1 _ (step K b u) (atom_norm K b u)
  · intro m hm
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm
    obtain ⟨x,hx,he⟩ := h.pick h₂ b u
    have hl : R*cube K ≤ x :=
      h.first_start.trans ((Nat.cast_le.mpr h₁).trans hx.1.le)
    have hr : x ≤ Real.sqrt K - cube K/R :=
      hx.2.le.trans ((show (m:ℝ)+1 ≤ last K R by exact_mod_cast h₂).trans h.last_le)
    refine ⟨?_,?_,atom_step K b u m⟩
    · rw [he]
      exact h.rate_lower hu hp.1 hl (by linarith [h.lt,h.d1])
    · rw [he]
      exact h.rate_upper hu hp ((Nat.cast_nonneg m).trans hx.1.le) hr
  · intro m hm
    have he := (mem_Ico.mp hm).2
    obtain ⟨x,hx,h₁⟩ := h.pick (show m < last K R by omega) b u
    obtain ⟨y,hy,h₂⟩ := h.pick (show m+1 < last K R by omega) b u
    rw [h₁,h₂]
    push_cast at hy
    apply rate_mono hp.1 ((Nat.cast_nonneg m).trans hx.1.le) (hx.2.le.trans hy.1.le)
    have h₃ : (m:ℝ) + 1 + 1 ≤ last K R :=
      by exact_mod_cast (show m+1+1 ≤ last K R by omega)
    linarith [hy.2,h.last_le,h.d1,h.lt]

def headBlock (K : ℕ) (R b u : ℝ) : ℂ :=
  (∑ m ∈ range (first K R), atom K b u m) / (cube K:ℂ)

theorem Big.tail_bound (h : Big K U R) (hb : b = 1/4 ∨ b = 3/4) (hu : |u| ≤ U) :
    ‖block K b u - headBlock K R b u‖ ≤ 6/R := by
  have hback : ‖∑ m ∈ Ico (last K R) (count K), atom K b u m‖ ≤ 3*(cube K/R) := by
    apply (norm_sum_le _ _).trans
    simp only [atom_norm,sum_const,nsmul_eq_mul,Nat.card_Ico,mul_one]
    exact h.back_width
  have he : (∑ m ∈ range (count K), atom K b u m) - (∑ m ∈ range (first K R), atom K b u m) =
      (∑ m ∈ Ico (first K R) (last K R), atom K b u m) +
      (∑ m ∈ Ico (last K R) (count K), atom K b u m) := by
    rw [sum_Ico_eq_sub _ h.first_last,sum_Ico_eq_sub _ h.last_count]
    ring
  rw [block,headBlock,←sub_div,he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.cp]
  rw [div_le_iff₀ h.cp]
  apply (norm_add_le _ _).trans
  exact (add_le_add (h.arc_bound hb hu) hback).trans (le_of_eq (by ring))

end
end TopAiry

namespace TopAiry
open MeasureTheory Set intervalIntegral
noncomputable section

def cubic (u x : ℝ) : ℝ := 2*Real.pi*(x^3/3+2*u*x)

def speed (u x : ℝ) : ℝ := 2*Real.pi*(x^2+2*u)

theorem norm_airy (u x : ℝ) : ‖airy u x‖=1 := by
  change ‖wave (cubic u x)‖ = 1
  unfold wave
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem airy_cont (u : ℝ) : Continuous (airy u) := by
  unfold airy wave
  fun_prop

theorem speed_cont (u : ℝ) : Continuous (speed u) := by
  unfold speed
  fun_prop

theorem cubic_deriv (u x : ℝ) : HasDerivAt (cubic u) (speed u x) x := by
  have h := (((hasDerivAt_id x).pow 3).div_const 3).add
    ((hasDerivAt_id x).const_mul (2*u))
  convert h.const_mul (2*Real.pi) using 1
  · rfl
  · dsimp [speed]
    ring

theorem airy_deriv (u x : ℝ) :
    HasDerivAt (airy u) (Complex.I*(speed u x:ℂ)*airy u x) x := by
  have h := ((cubic_deriv u x).ofReal_comp.const_mul Complex.I).cexp
  change HasDerivAt (fun t => Complex.exp (Complex.I*(cubic u t:ℂ)))
    (Complex.I*(speed u x:ℂ)*Complex.exp (Complex.I*(cubic u x:ℂ))) x
  simpa only [mul_comm,mul_left_comm,mul_assoc] using h

theorem speed_deriv (u x : ℝ) : HasDerivAt (speed u) (4*Real.pi*x) x := by
  have h := ((hasDerivAt_id x).pow 2).add_const (2*u)
  convert h.const_mul (2*Real.pi) using 1
  · rfl
  · simp only [id_eq]
    ring

theorem airy_tail {u R T : ℝ} (hR : 0 ≤ R) (hRT : R ≤ T) (hp : 0 < R^2+2*u) :
    ‖∫ x in R..T, airy u x‖ ≤ 2 / speed u R := by
  let g (x : ℝ) : ℝ := (speed u x)⁻¹
  let vg (x : ℝ) : ℂ := (g x : ℂ)
  let g' (x : ℝ) : ℝ := -(4*Real.pi*x)/(speed u x)^2
  let vg' (x : ℝ) : ℂ := (g' x : ℂ)
  let E' (x : ℝ) : ℂ := Complex.I*(speed u x:ℂ)*airy u x
  have hRx (x : ℝ) (hx : x ∈ uIcc R T) : R ≤ x := by
    rw [uIcc_of_le hRT] at hx
    exact hx.1
  have hpos (x : ℝ) (hx : x ∈ uIcc R T) : 0 < speed u x := by
    have hsq := pow_le_pow_left₀ hR (hRx x hx) 2
    unfold speed
    exact mul_pos (by positivity) (by linarith)
  have hg (x : ℝ) (hx : x ∈ uIcc R T) : HasDerivAt g (g' x) x := by
    convert (speed_deriv u x).inv (hpos x hx).ne' using 1
  have hvg (x : ℝ) (hx : x ∈ uIcc R T) : HasDerivAt vg (vg' x) x := (hg x hx).ofReal_comp
  have hg' : ContinuousOn g' (uIcc R T) := by
    have h₀ : Continuous (fun x : ℝ => -(4*Real.pi*x)) := by fun_prop
    unfold g'
    exact h₀.continuousOn.div ((speed_cont u).pow 2).continuousOn
      (fun x hx => pow_ne_zero _ (hpos x hx).ne')
  have hvg' : IntervalIntegrable vg' volume R T :=
    (Complex.continuous_ofReal.comp_continuousOn hg').intervalIntegrable
  have hE' : IntervalIntegrable E' volume R T := by
    have hc : Continuous (fun x : ℝ => (speed u x:ℂ)) := Complex.continuous_ofReal.comp (speed_cont u)
    exact ((continuous_const.mul hc).mul (airy_cont u)).intervalIntegrable _ _
  have hIb := intervalIntegral.integral_mul_deriv_eq_deriv_mul hvg
    (fun x _ => airy_deriv u x) hvg' hE'
  have hI : (∫ x in R..T, vg x*E' x) = Complex.I*(∫ x in R..T, airy u x) := by
    have he : ∀ x ∈ uIcc R T, vg x*E' x = Complex.I*airy u x := by
      intro x hx
      have hz : (speed u x:ℂ) ≠ 0 := by exact_mod_cast (hpos x hx).ne'
      dsimp [vg,g,E']
      push_cast
      rw [show (speed u x:ℂ)⁻¹*(Complex.I*(speed u x:ℂ)*airy u x) =
           Complex.I*(((speed u x:ℂ)⁻¹*(speed u x:ℂ))*airy u x) by ring,
        inv_mul_cancel₀ hz,one_mul]
    rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const_mul]
  rw [hI] at hIb
  have hgInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hg hg'.intervalIntegrable
  have hnormb : ‖∫ x in R..T, vg' x * airy u x‖ ≤ g R - g T := by
    have hbd : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioc R T →
        ‖vg' x*airy u x‖ ≤ -g' x := ae_of_all _ (by
      intro x hx
      have hx' : x ∈ uIcc R T := by
        rw [uIcc_of_le hRT]
        exact Ioc_subset_Icc_self hx
      have hx0 : 0 ≤ x := hR.trans (hRx x hx')
      have hn : g' x ≤ 0 := by
        unfold g'
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
      change ‖(g' x:ℂ)*airy u x‖ ≤ -g' x
      rw [norm_mul,norm_airy,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos hn])
    have hgint : IntervalIntegrable (fun x => -g' x) volume R T := hg'.neg.intervalIntegrable
    have hi := intervalIntegral.norm_integral_le_of_norm_le hRT hbd hgint
    rw [intervalIntegral.integral_neg,hgInt] at hi
    linarith
  have hNorm (x : ℝ) (hx : x ∈ uIcc R T) : ‖vg x*airy u x‖ = g x := by
    have hg0 : 0 ≤ g x := inv_nonneg.mpr (hpos x hx).le
    change ‖(g x:ℂ)*airy u x‖ = g x
    rw [norm_mul,norm_airy,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg0]
  calc
    _ = ‖Complex.I*(∫ x in R..T, airy u x)‖ := by rw [norm_mul,Complex.norm_I,one_mul]
    _ ≤ ‖vg T*airy u T‖+‖vg R*airy u R‖+(g R-g T) := by
      rw [hIb]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) hnormb)
    _ = _ := by
      rw [hNorm T right_mem_uIcc,hNorm R left_mem_uIcc]
      dsimp [g]
      ring

end
end TopAiry

namespace TopAiry
open MeasureTheory Set Filter intervalIntegral
open scoped Topology
noncomputable section

def profile (u R : ℝ) : ℂ := ∫ x in (0:ℝ)..R, airy u x

theorem profile_sub {u S T : ℝ} : profile u T-profile u S = ∫ x in S..T, airy u x := by
  have h₁ : IntervalIntegrable (airy u) volume 0 S := (airy_cont u).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (airy u) volume S T := (airy_cont u).intervalIntegrable _ _
  have he := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  unfold profile
  rw [← he,add_sub_cancel_left]

theorem profile_pair (U ε : ℝ) (hU : 0 < U) (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ S T : ℝ, R ≤ S → R ≤ T → ∀ u : ℝ, |u| ≤ U →
      ‖profile u T-profile u S‖ ≤ ε := by
  let R : ℝ := 1+2*U+1/(Real.pi*ε)
  have h₀ : 0 < 1/(Real.pi*ε) := by positivity
  have hR : 1 ≤ R := by dsimp [R];linarith
  refine ⟨R,hR,?_⟩
  have hmain (S T u : ℝ) (hS : R ≤ S) (hst : S ≤ T) (hu : |u| ≤ U) :
      ‖profile u T-profile u S‖ ≤ ε := by
    have hs₀ : 1 ≤ S := hR.trans hS
    have hs₁ : 0 ≤ S := by linarith
    have hsq : S ≤ S^2 := by nlinarith only [mul_nonneg hs₁ (sub_nonneg.mpr hs₀)]
    have hb : 1/(Real.pi*ε) ≤ S^2+2*u := by
      have hu' := (abs_le.mp hu).1
      dsimp [R] at hS
      linarith
    have hp : 0 < S^2+2*u := h₀.trans_le hb
    rw [profile_sub]
    apply (airy_tail hs₁ hst hp).trans
    unfold speed
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := (div_le_iff₀ (mul_pos Real.pi_pos he)).mp hb
    nlinarith only [hh]
  intro S T hS hT u hu
  rcases le_total S T with hst | hts
  · exact hmain S T u hS hst hu
  · rw [norm_sub_rev]
    exact hmain T S u hT hts hu

theorem profile_limit (u : ℝ) : ∃ A : ℂ, Tendsto (profile u) atTop (nhds A) := by
  apply cauchySeq_tendsto_of_complete
  rw [cauchySeq_iff_tendsto_dist_atTop_0,Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R,_,hR⟩ := profile_pair (|u|+1) (ε/2) (by positivity) (by positivity)
  refine ⟨(R,R),?_⟩
  intro T hT
  have h₁ : R ≤ T.1 := hT.1
  have h₂ : R ≤ T.2 := hT.2
  have h₃ := hR T.2 T.1 h₂ h₁ u (by linarith)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_eq_norm]
  linarith

theorem limit_nz {A : ℂ} (hA : Tendsto (profile 0) atTop (nhds A)) : A ≠ 0 := by
  have htail : ∀ T ≥ 1, ‖profile 0 T - profile 0 1‖ ≤ 1/Real.pi := by
    intro T hT
    rw [profile_sub]
    have he := airy_tail (u:=0) (R:=1) (T:=T) (by norm_num) hT (by norm_num)
    refine he.trans_eq ?_
    dsimp [speed]
    ring
  have hln : ‖A - profile 0 1‖ ≤ 1/Real.pi :=
    le_of_tendsto (hA.sub tendsto_const_nhds).norm
      ((eventually_ge_atTop (1:ℝ)).mono htail)
  have hre (x : ℝ) : (airy 0 x).re = Real.cos (2*Real.pi*x^3/3) := by
    simp only [airy,wave,zero_mul,add_zero,Complex.exp_re,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,
      sub_zero,Real.exp_zero,one_mul,zero_add]
    congr 1
    ring
  have hInt : (profile 0 1).re = ∫ x in (0:ℝ)..1, Real.cos (2*Real.pi*x^3/3) := by
    unfold profile
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have hf : Integrable (airy 0) (volume.restrict (Ioc 0 1)) :=
      ((airy_cont 0).intervalIntegrable 0 1).1
    calc
      _ = ∫ x in Ioc (0:ℝ) 1, (airy 0 x).re := (integral_re hf).symm
      _ = _ := integral_congr_ae (ae_of_all _ hre)
  have hlower : 1-(2*Real.pi/3)^2/14 ≤ (profile 0 1).re := by
    rw [hInt]
    calc
      _ = ∫ x in (0:ℝ)..1, 1 - ((2*Real.pi/3)^2/2)*x^6 := by
        have hi : IntervalIntegrable (fun x : ℝ => ((2*Real.pi/3)^2/2)*x^6) volume 0 1 :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub (intervalIntegrable_const) hi,
          intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow]
        norm_num
        ring
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
        intro x _
        have h := Real.one_sub_sq_div_two_le_cos (x:=2*Real.pi*x^3/3)
        convert h using 1
        ring
  have hπsq : Real.pi^2 < 16 := by
    have := mul_pos (sub_pos.mpr Real.pi_lt_four) (show 0 < 4+Real.pi by positivity)
    nlinarith
  have hthird : (1/3:ℝ) < 1-(2*Real.pi/3)^2/14 := by nlinarith
  have hinv : 1/Real.pi < (1/3:ℝ) := one_div_lt_one_div_of_lt (by norm_num) Real.pi_gt_three
  intro hzero
  rw [hzero,zero_sub,norm_neg] at hln
  exact (hinv.trans (hthird.trans_le (hlower.trans (Complex.re_le_norm _)))).not_ge hln

theorem airy_exists : ∃ A : ℝ → ℂ,
    (∀ u : ℝ, Tendsto (fun R : ℝ => ∫ x in (0:ℝ)..R, airy u x) atTop (nhds (A u))) ∧
    A 0 ≠ 0 ∧ ∀ U ε : ℝ, 0 < U → 0 < ε → ∃ R : ℝ, 1 ≤ R ∧
      ∀ T : ℝ, R ≤ T → ∀ u : ℝ, |u| ≤ U →
        ‖(∫ x in (0:ℝ)..T, airy u x) - A u‖ ≤ ε := by
  choose A hA using profile_limit
  refine ⟨A,hA,limit_nz (hA 0),?_⟩
  intro U ε hU hε
  obtain ⟨R,hR,hpair⟩ := profile_pair U ε hU hε
  refine ⟨R,hR,?_⟩
  intro T hT u hu
  exact le_of_tendsto (tendsto_const_nhds.sub (hA u)).norm
    ((eventually_ge_atTop R).mono (fun S hS => hpair S T hS hT u hu))

end
end TopAiry

namespace TopAiry
open Finset
noncomputable section

def drift (K : ℕ) (b u x : ℝ) : ℝ :=
  phase K b u x - ((x/cube K)^3/3+2*u*(x/cube K))

def driftRate (K : ℕ) (b u x : ℝ) : ℝ :=
  (2*x*param K b u+(param K b u)^2+x^3/K) / ((K:ℝ)-x)

def factor (R : ℝ) : ℝ := 2 * (2*R+1+R^3)

variable {K : ℕ} {U R b u x y : ℝ}

theorem drift_deriv (hK : 0 < (K:ℝ)) (hx : x < (K:ℝ)) (b u : ℝ) :
    HasDerivAt (drift K b u) (driftRate K b u x) x := by
  have hd := (hasDerivAt_id' x).div_const (cube K)
  have hf := (rate_deriv hK hx b u).sub
    (((hd.pow 3).div_const 3).add (hd.const_mul (2*u)))
  convert hf using 1
  · rfl
  have hc : 0 < cube K := by unfold cube; positivity
  have h₁ : 0 < (cube K)^3 - x := by rw [cube_pow]; linarith
  unfold rate driftRate
  rw [←cube_pow K]
  norm_num
  field_simp
  ring

theorem Big.first_root (h : Big K U R) : R * cube K ≤ Real.sqrt K := by
  rw [root_eq]
  exact mul_le_mul_of_nonneg_right (by linarith [h.sr,h.r4]) h.cp.le

theorem Big.drift_rate (h : Big K U R) (hp : 0 ≤ param K b u ∧ param K b u ≤ 1)
    (hx : x ∈ Set.Icc 0 (R * cube K)) : ‖driftRate K b u x‖ ≤ factor R / (cube K)^2 := by
  have hx₀ := hx.1
  have hx₁ := hx.2
  have hd : 0 < (K:ℝ)-x := by linarith [h.first_root,h.lt]
  have hp₀ := hp.1
  have h₃ : x^3/(K:ℝ) ≤ R^3 := by
    rw [div_le_iff₀ h.kp]
    have ht := pow_le_pow_left₀ hx₀ hx₁ 3
    rwa [mul_pow,cube_pow] at ht
  have hnum : 2*x*param K b u + (param K b u)^2 + x^3/K ≤ (2*R+1+R^3)*cube K := by
    have h₁ := mul_le_mul_of_nonneg_left hp.2 (show 0 ≤ 2*x by positivity)
    have h₂ := pow_le_pow_left₀ hp.1 hp.2 2
    have h₄ := le_mul_of_one_le_right (show 0 ≤ 1+R^3 by have := h.rp; positivity) h.c1
    linarith
  have hc := h.cp
  have hr := h.rp
  have hk := h.kp
  rw [Real.norm_eq_abs,driftRate,abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((2*R+1+R^3)*cube K) / ((K:ℝ)/2) :=
      div_le_div₀ (by positivity) hnum (by positivity) (by linarith [h.hk,h.first_root])
    _ = _ := by
      rw [←cube_pow K]
      unfold factor
      field_simp

theorem Big.drift_bound (h : Big K U R) (hp : 0 ≤ param K b u ∧ param K b u ≤ 1)
    (hx : x ∈ Set.Icc 0 (R * cube K)) : |drift K b u x| ≤ R * factor R / cube K := by
  have h₀ : (0:ℝ) ∈ Set.Icc 0 (R*cube K) := ⟨le_rfl,hx.1.trans hx.2⟩
  have hd : ∀ z ∈ Set.Icc 0 (R*cube K), HasDerivWithinAt (drift K b u)
      (driftRate K b u z) (Set.Icc 0 (R*cube K)) z :=
    fun z hz => (drift_deriv h.kp (hz.2.trans_lt (h.first_root.trans_lt h.lt)) b u).hasDerivWithinAt
  have h₁ := (convex_Icc (0:ℝ) (R*cube K)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun _ hz => h.drift_rate hp hz) h₀ hx
  have hzero : drift K b u 0 = 0 := by simp [drift,phase,div_self h.kp.ne']
  rw [hzero,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx.1] at h₁
  have hr := h.rp
  have hc := h.cp
  apply h₁.trans
  apply (mul_le_mul_of_nonneg_left hx.2 (by unfold factor; positivity :
    0 ≤ factor R / (cube K)^2)).trans
  exact le_of_eq (by field_simp)

theorem wave_lip (x y : ℝ) : ‖wave x - wave y‖ ≤ |x-y| := by
  have hd : ∀ z ∈ (Set.univ : Set ℝ), HasDerivWithinAt wave
      (Complex.I*wave z) Set.univ z := by
    intro z _
    apply HasDerivAt.hasDerivWithinAt
    have ht := ((hasDerivAt_id' z).ofReal_comp.const_mul Complex.I).cexp
    simpa [wave,mul_comm] using! ht
  have h₁ : ∀ z ∈ (Set.univ : Set ℝ), ‖Complex.I*wave z‖ ≤ (1:ℝ) := by
    intro z _
    simp [wave,Complex.norm_exp]
  simpa [Real.norm_eq_abs] using (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd h₁ (Set.mem_univ y) (Set.mem_univ x)

theorem airy_lip (hu : |u| ≤ U) (hx : x ∈ Set.Icc 0 (R+1)) (hy : y ∈ Set.Icc 0 (R+1)) :
    ‖airy u x - airy u y‖ ≤ (2*Real.pi*((R+1)^2+2*U))*|x-y| := by
  have hd : ∀ z ∈ Set.Icc 0 (R+1), HasDerivWithinAt (airy u)
      (Complex.I*(speed u z:ℂ)*airy u z) (Set.Icc 0 (R+1)) z :=
    fun z _ => (airy_deriv u z).hasDerivWithinAt
  have h₁ : ∀ z ∈ Set.Icc 0 (R+1), ‖Complex.I*(speed u z:ℂ)*airy u z‖ ≤
      2*Real.pi*((R+1)^2+2*U) := by
    intro z hz
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,norm_airy,mul_one,Complex.norm_real,
      Real.norm_eq_abs,speed,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (sq_nonneg z),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact add_le_add (pow_le_pow_left₀ hz.1 hz.2 2) (by linarith)
  rw [←Real.norm_eq_abs]
  exact (convex_Icc (0:ℝ) (R+1)).norm_image_sub_le_of_norm_hasDerivWithin_le hd h₁ hy hx

end
end TopAiry

namespace TopAiry
open Finset MeasureTheory
noncomputable section

def edge (K m : ℕ) : ℝ := (m:ℝ)/cube K

def reach (K : ℕ) (R : ℝ) : ℝ := edge K (first K R)

def cost (U R : ℝ) : ℝ :=
  2*Real.pi*(R*factor R) + 2*Real.pi*((R+1)^2+2*U)

variable {K m : ℕ} {U R b u x : ℝ}

theorem across (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

theorem edge_width (K m : ℕ) : edge K (m+1) - edge K m = 1/cube K := by
  unfold edge
  push_cast
  ring

theorem Big.reach_bounds (h : Big K U R) : R ≤ reach K R ∧ reach K R ≤ R+1 := by
  unfold reach edge
  rw [le_div_iff₀ h.cp,div_le_iff₀ h.cp]
  exact ⟨h.first_start,by linarith [h.first_le,h.c1]⟩

theorem Big.atom_edge (h : Big K U R) (hb : b = 1/4 ∨ b = 3/4) (hu : |u| ≤ U)
    (hm : m < first K R) :
    ‖atom K b u m - airy u (edge K m)‖ ≤ 2*Real.pi*(R*factor R)/cube K := by
  have hm' : (m:ℝ) < R*cube K := Nat.lt_ceil.mp hm
  have hd := h.drift_bound (h.param_bounds hb hu) ⟨Nat.cast_nonneg m,hm'.le⟩
  unfold atom airy edge
  apply (wave_lip _ _).trans
  rw [←mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

theorem Big.cell_bound (h : Big K U R) (hb : b = 1/4 ∨ b = 3/4) (hu : |u| ≤ U)
    (hm : m < first K R) (hx : x ∈ Set.uIoc (edge K m) (edge K (m+1))) :
    ‖atom K b u m - airy u x‖ ≤ cost U R / cube K := by
  have h₀ : 0 ≤ edge K m := div_nonneg (Nat.cast_nonneg m) h.cp.le
  have he : edge K m ≤ edge K (m+1) :=
    sub_nonneg.mp (by rw [edge_width]; exact (one_div_pos.mpr h.cp).le)
  have hh : edge K (m+1) ≤ reach K R :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) h.cp.le
  rw [Set.uIoc_of_le he] at hx
  have hx₀ := h₀.trans hx.1.le
  have hx₁ := hx.2.trans (hh.trans h.reach_bounds.2)
  have hw : |edge K m-x| ≤ 1/cube K := by
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hx.1),←edge_width K m]
    exact sub_le_sub_right hx.2 _
  have ht := airy_lip hu ⟨h₀,hx.1.le.trans hx₁⟩ ⟨hx₀,hx₁⟩
  have hU := h.up
  apply (across _ (airy u (edge K m)) _).trans
  apply (add_le_add (h.atom_edge hb hu hm) (ht.trans
    (mul_le_mul_of_nonneg_left hw (by positivity)))).trans
  exact le_of_eq (by unfold cost; ring)

theorem Big.cell_error (h : Big K U R) (hb : b = 1/4 ∨ b = 3/4) (hu : |u| ≤ U)
    (hm : m < first K R) :
    ‖atom K b u m / (cube K:ℂ) - ∫ x in edge K m..edge K (m+1), airy u x‖ ≤
      cost U R / cube K * (1/cube K) := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=edge K m) (b:=edge K (m+1)) (f:=fun x => atom K b u m - airy u x)
    (C:=cost U R / cube K) (fun _ hx => h.cell_bound hb hu hm hx)
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((airy_cont u).intervalIntegrable _ _), intervalIntegral.integral_const, edge_width,
    abs_of_pos (one_div_pos.mpr h.cp), Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,
    one_div,inv_mul_eq_div] at hh
  exact hh

theorem Big.head_bound (h : Big K U R) (hb : b = 1/4 ∨ b = 3/4) (hu : |u| ≤ U) :
    ‖headBlock K R b u - profile u (reach K R)‖ ≤ (R+1)*cost U R/cube K := by
  have hh := intervalIntegral.sum_integral_adjacent_intervals (a:=edge K) (n:=first K R)
    (f:=airy u) (μ:=volume) (fun _ _ => (airy_cont u).intervalIntegrable _ _)
  have h₀ : edge K 0 = 0 := by simp [edge]
  rw [h₀] at hh
  rw [headBlock,profile,reach,←hh,Finset.sum_div,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun m hm => h.cell_error hb hu (mem_range.mp hm))).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  have hr := h.rp
  have hc := h.cp
  have hu' := h.up
  have ht := mul_le_mul_of_nonneg_right h.reach_bounds.2
    (show 0 ≤ cost U R/cube K by unfold cost factor; positivity)
  unfold reach edge at ht
  convert ht using 1 <;> ring

end
end TopAiry

namespace TopAiry
open Finset
open scoped Classical
noncomputable section

def natTop (K : ℕ) : Finset ℕ :=
  (Icc 1 K).filter (fun n : ℕ => (K:ℝ)-Real.sqrt K < (n:ℝ))

theorem top_eq_image (K : ℕ) : top K = (natTop K).image (fun n : ℕ => (n:ℝ)) := by
  unfold top natTop
  simp only [Finset.bind_def,Finset.pure_def,Finset.sup_eq_biUnion,
    Finset.biUnion_singleton,Finset.filter_image]

theorem m_lt_sqrt {K m : ℕ} (hm : m ∈ range (count K)) : (m:ℝ) < Real.sqrt K :=
  Nat.lt_ceil.mp (mem_range.mp hm)

theorem m_lt_K {K m : ℕ} {U R : ℝ} (h : Big K U R) (hm : m ∈ range (count K)) : m < K :=
  by exact_mod_cast (m_lt_sqrt hm).trans h.lt

theorem edge_sum {A : Type*} [AddCommMonoid A] {K : ℕ} {U R : ℝ} (h : Big K U R)
    (f : ℝ → A) :
    ∑ n ∈ top K, f n = ∑ m ∈ range (count K), f ((K:ℝ)-m) := by
  rw [top_eq_image,sum_image (Nat.cast_injective.injOn : Set.InjOn
    (fun n : ℕ => (n:ℝ)) (natTop K : Set ℕ))]
  symm
  refine sum_bij (fun m _ => K-m) ?_ ?_ ?_ ?_
  · intro m hm
    have hlt := m_lt_K h hm
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨by omega,Nat.sub_le _ _⟩,
      by rw [Nat.cast_sub hlt.le];linarith [m_lt_sqrt hm]⟩
  · intro m hm n hn he
    have hm' := m_lt_K h hm
    have hn' := m_lt_K h hn
    omega
  · intro n hn
    obtain ⟨hmem,hx⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hmem
    refine ⟨K-n,mem_range.mpr (Nat.lt_ceil.mpr ?_),?_⟩
    · rw [Nat.cast_sub h₂]
      linarith
    · omega
  · intro m hm
    rw [Nat.cast_sub (m_lt_K h hm).le]

theorem wave_plus_a (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp only [wave,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem wave_period_nat (a : ℝ) (j : ℕ) : wave (a+2*Real.pi*j)=wave a := by
  rw [wave_plus_a]
  have he : wave (2*Real.pi*j)=1 := by
    unfold wave
    push_cast
    rw [show Complex.I*(2*(Real.pi:ℂ)*j)=(j:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I]
  rw [he,mul_one]

theorem phase_correction (K m : ℕ) {b : ℝ} (hb : b=1/4 ∨ b=3/4) :
    ∃ j : ℕ, ((K:ℝ)+2*b)*m+(m:ℝ)^2/2=j := by
  obtain ⟨j,hj⟩ := Nat.even_mul_succ_self m
  have hJ : (m:ℝ)*((m:ℝ)+1) = (j:ℝ)+(j:ℝ) := by exact_mod_cast hj
  rcases hb with rfl|rfl
  · refine ⟨K*m+j,?_⟩
    push_cast
    nlinarith only [hJ]
  · refine ⟨K*m+j+m,?_⟩
    push_cast
    nlinarith only [hJ]

theorem raw_phase_eq (K m : ℕ) {b u : ℝ} (hb : b=1/4 ∨ b=3/4) :
    wave (2*Real.pi*((((K:ℝ)+param K b u)^2)*Real.log ((K:ℝ)/((K:ℝ)-m)))) =
      atom K b u m := by
  obtain ⟨j,hj⟩ := phase_correction K m hb
  have he : (((K:ℝ)+param K b u)^2)*Real.log ((K:ℝ)/((K:ℝ)-m)) =
      phase K b u m+j := by unfold phase;rw [←hj];ring
  rw [he,mul_add,wave_period_nat]
  rfl

def ratSquare (K m : ℕ) : ℝ := (K:ℝ)/((K:ℝ)-m)

def ratRoot (K m : ℕ) : ℝ := Real.sqrt K / Real.sqrt ((K:ℝ)-m)

theorem middle_pos {K m : ℕ} {U R : ℝ} (h : Big K U R) (hm : m ∈ range (count K)) :
    0 < (K:ℝ)-(m:ℝ) := by
  have hm' : (m:ℝ)<K := by exact_mod_cast m_lt_K h hm
  linarith

theorem root_middle_pos {K m : ℕ} {U R : ℝ} (h : Big K U R) (hm : m ∈ range (count K)) :
    0 < Real.sqrt ((K:ℝ)-(m:ℝ)) := Real.sqrt_pos_of_pos (middle_pos h hm)

theorem square_ratio {K m : ℕ} {U R : ℝ} (h : Big K U R) (hm : m ∈ range (count K)) :
    1 ≤ ratSquare K m ∧ ratSquare K m ≤ 1+2/Real.sqrt K := by
  have hk := middle_pos h hm
  have hm0 : 0 ≤ (m:ℝ) := by positivity
  constructor
  · rw [ratSquare,le_div_iff₀ hk]
    linarith
  · have hS := h.hp
    have hsq := Real.sq_sqrt h.kp.le
    have hmS := m_lt_sqrt hm
    have hmul : (m:ℝ)*Real.sqrt K ≤ K := by
      have hh := mul_le_mul_of_nonneg_right hmS.le hS.le
      nlinarith only [hh,hsq]
    have hZ := h.hk
    have hgoal : (m:ℝ)/((K:ℝ)-m) ≤ 2/Real.sqrt K := by
      rw [div_le_div_iff₀ hk hS]
      linarith [hmS,hmul]
    have he : ratSquare K m = 1+(m:ℝ)/((K:ℝ)-m) := by
      unfold ratSquare
      field_simp
      ring
    linarith

theorem root_ratio {K m : ℕ} {U R : ℝ} (h : Big K U R) (hm : m ∈ range (count K)) :
    1 ≤ ratRoot K m ∧ ratRoot K m ≤ 1+2/Real.sqrt K := by
  have hs := root_middle_pos h hm
  have hr : 1 ≤ ratRoot K m := by
    rw [ratRoot,le_div_iff₀ hs,one_mul]
    exact Real.sqrt_le_sqrt (sub_le_self _ (by positivity))
  have hsq : (ratRoot K m)^2 = ratSquare K m := by
    rw [ratRoot,ratSquare,div_pow,Real.sq_sqrt h.kp.le,Real.sq_sqrt (middle_pos h hm).le]
  have hrr : ratRoot K m ≤ (ratRoot K m)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ ratRoot K m by linarith) (sub_nonneg.mpr hr)]
  exact ⟨hr,hrr.trans (hsq ▸ (square_ratio h hm).2)⟩

theorem energy_reduction {K : ℕ} {U R b u : ℝ} (h : Big K U R) (hb : b=1/4 ∨ b=3/4) :
    ∃ Z : ℂ, ∃ D : ℝ, ‖Z-block K b u‖ ≤ 8/cube K ∧ 1 ≤ D ∧ D ≤ 1+8/cube K ∧
        energy K (param K b u) / sixth K = ‖Z‖^2 / D := by
  let s := Real.sqrt K
  let c := cube K
  let L := ((K:ℝ)+param K b u)^2
  let A : ℂ := ∑ n ∈ top K, wave (2*Real.pi*L*Real.log ((K:ℝ)/n))/(Real.sqrt n:ℂ)
  let S : ℝ := ∑ n ∈ top K, 1/n
  let Z : ℂ := (s:ℂ)/(c:ℂ)*A
  let D : ℝ := s*S
  have hs : 0 < s := h.hp
  have hc : 0 < c := h.cp
  have hm0 : s ≤ (count K:ℝ) := Nat.le_ceil _
  have hm1 : (count K:ℝ) ≤ s+1 := (Nat.ceil_lt_add_one hs.le).le
  have hm2 : (count K:ℝ) ≤ 2*s := by have := h.h4;dsimp [s] at *;linarith
  have hA : A = ∑ m ∈ range (count K), atom K b u m / (Real.sqrt ((K:ℝ)-m):ℂ) := by
    unfold A
    rw [edge_sum h]
    exact sum_congr rfl (fun m _ => by rw [mul_assoc]; exact congrArg (fun w => w / (Real.sqrt ((K:ℝ)-m):ℂ)) (raw_phase_eq K m (u := u) hb))
  have hz : Z = (∑ m ∈ range (count K), (ratRoot K m:ℂ)*atom K b u m)/(c:ℂ) := by
    dsimp only [Z]
    rw [hA,mul_sum,sum_div]
    apply sum_congr rfl
    intro m hm
    have h₁ : (Real.sqrt ((K:ℝ)-m):ℂ) ≠ 0 := by exact_mod_cast (root_middle_pos h hm).ne'
    have h₂ : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    unfold ratRoot s
    push_cast
    field_simp
  have hd : D = (∑ m ∈ range (count K), ratSquare K m)/s := by
    dsimp only [D,S]
    rw [edge_sum h,mul_sum,sum_div]
    apply sum_congr rfl
    intro m hm
    have h₁ := middle_pos h hm
    have hs2 : s^2 = (K:ℝ) := Real.sq_sqrt h.kp.le
    unfold ratSquare
    field_simp
    nlinarith only [hs2]
  have hD₁ : 1 ≤ D := by
    rw [hd,le_div_iff₀ hs,one_mul]
    exact hm0.trans (by simpa only [sum_const,nsmul_eq_mul,card_range,mul_one] using
      (sum_le_sum (fun m hm => (square_ratio h hm).1) :
        (∑ m ∈ range (count K), (1:ℝ)) ≤ ∑ m ∈ range (count K), ratSquare K m))
  have hcnt : (count K:ℝ)*(2/s) ≤ 4 := by
    rw [←mul_div_assoc,div_le_iff₀ hs]
    linarith
  have hD₂ : D ≤ 1+8/c := by
    have hsum : (∑ m ∈ range (count K), ratSquare K m) ≤ (count K:ℝ)*(1+2/s) := by
      simpa only [sum_const,nsmul_eq_mul,card_range] using
        (sum_le_sum (fun m hm => (square_ratio h hm).2) :
          (∑ m ∈ range (count K), ratSquare K m) ≤ ∑ m ∈ range (count K), (1+2/s))
    have hbnd : (∑ m ∈ range (count K), ratSquare K m) ≤ s+5 := by
      rw [mul_add,mul_one] at hsum
      linarith
    have hcs : c≤s := h.hc
    have h5 : 5/s ≤ 8/c := by
      rw [div_le_div_iff₀ hs hc]
      linarith
    rw [hd]
    apply (div_le_div_of_nonneg_right hbnd hs.le).trans
    rw [add_div,div_self hs.ne']
    linarith
  have hw : ‖Z-block K b u‖ ≤ 8/c := by
    rw [hz,block,←sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,←sum_sub_distrib]
    apply div_le_div_of_nonneg_right _ hc.le
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ m ∈ range (count K), 2/s := by
        apply sum_le_sum
        intro m hm
        have hv := root_ratio h hm
        have he : (ratRoot K m:ℂ) * atom K b u m - atom K b u m =
            ((ratRoot K m-1:ℝ):ℂ)*atom K b u m := by push_cast;ring
        have ha : ‖atom K b u m‖=1 := by
          unfold atom wave
          rw [Complex.norm_exp]
          simp [Complex.mul_re]
        rw [he,norm_mul,ha,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hv.1)]
        dsimp [s]
        linarith only [hv.2]
      _ ≤ _ := by
        rw [sum_const,card_range,nsmul_eq_mul]
        exact hcnt.trans (by norm_num)
  refine ⟨Z,D,hw,hD₁,hD₂,?_⟩
  have hsix : 0 < sixth K := by linarith [h.s4]
  have hS : 0 < S := by
    have hpos : 0 < D := by linarith
    dsimp [D] at hpos
    exact pos_of_mul_pos_right hpos hs.le
  have hZ : ‖Z‖ = s/c*‖A‖ := by
    dsimp only [Z]
    rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hs,abs_of_pos hc]
  change ‖A‖^2/S/sixth K = _
  dsimp only [D]
  rw [hZ,mul_pow,div_pow]
  have hcsq : c^2=s*sixth K := cube_sq K
  rw [hcsq]
  field_simp

end
end TopAiry

namespace TopAiry

theorem energy_close {Z A : ℂ} {M D δ : ℝ} (hM : 1 ≤ M) (hA : ‖A‖ ≤ M)
    (hZ : ‖Z-A‖ ≤ 2*δ) (hd0 : 0 < δ) (hd : δ ≤ 1) (h1 : 1 ≤ D) (h2 : D ≤ 1+δ) :
    |‖Z‖^2/D - ‖A‖^2| ≤ (2*(2*M+2)+M^2)*δ := by
  have hp : 0 < D := lt_of_lt_of_le zero_lt_one h1
  have ha : 0 ≤ ‖A‖ := norm_nonneg _
  have hz : 0 ≤ ‖Z‖ := norm_nonneg _
  have hza : |‖Z‖-‖A‖| ≤ 2*δ := (abs_norm_sub_norm_le Z A).trans hZ
  have ht : ‖Z‖+‖A‖ ≤ 2*M+2 := by linarith [(abs_le.mp hza).2]
  have hsq : |‖Z‖^2-‖A‖^2| ≤ (2*δ)*(2*M+2) := by
    rw [show ‖Z‖^2-‖A‖^2=(‖Z‖-‖A‖)*(‖Z‖+‖A‖) by ring,
      abs_mul,abs_of_nonneg (add_nonneg hz ha)]
    apply mul_le_mul hza ht (add_nonneg hz ha)
    positivity
  have hDs : |(1-D)*‖A‖^2| ≤ δ*M^2 := by
    rw [abs_mul,abs_of_nonpos (by linarith : 1-D ≤ 0),abs_of_nonneg (sq_nonneg _)]
    apply mul_le_mul (show -(1-D) ≤ δ by linarith) _ (sq_nonneg _) hd0.le
    nlinarith only [mul_nonneg (show 0 ≤ M+‖A‖ by linarith) (sub_nonneg.mpr hA)]
  have har : ‖Z‖^2/D-‖A‖^2 = ((‖Z‖^2-‖A‖^2)+(1-D)*‖A‖^2)/D := by
    field_simp
    ring
  rw [har,abs_div,abs_of_pos hp]
  apply (div_le_self (abs_nonneg _) h1).trans
  exact (abs_add_le _ _).trans (by linarith [add_le_add hsq hDs])

end TopAiry

namespace TopAiry
open Filter MeasureTheory
noncomputable section

def TailOk (A : ℝ → ℂ) : Prop :=
  ∀ U ε : ℝ, 0 < U → 0 < ε → ∃ R : ℝ, 1 ≤ R ∧
      ∀ T : ℝ, R ≤ T → ∀ u : ℝ, |u| ≤ U → ‖profile u T - A u‖ ≤ ε

variable {A : ℝ → ℂ} {U δ ε : ℝ}

theorem TailOk.bounded (ha : TailOk A) (hU : 0 < U) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ u, |u| ≤ U → ‖A u‖ ≤ M := by
  obtain ⟨R,hR,ht⟩ := ha U 1 hU one_pos
  refine ⟨R+1,by linarith,?_⟩
  intro u hu
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=airy u) (C:=1) (a:=0) (b:=R) (fun _ _ => (norm_airy _ _).le)
  rw [sub_zero,abs_of_nonneg (by linarith : 0 ≤ R),one_mul] at hh
  have hp : ‖profile u R‖ ≤ R := hh
  have he := ht R le_rfl u hu
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add (A u) (profile u R)).trans (by linarith)

theorem TailOk.uniform (ha : TailOk A) (hU : 0 < U) (hd : 0 < δ) :
    ∃ R : ℝ, ∃ N : ℕ, 2 ≤ N ∧ ∀ K : ℕ, N ≤ K →
      Big K U R ∧ 8/cube K ≤ δ ∧
      ∀ b : ℝ, b = 1/4 ∨ b = 3/4 → ∀ u : ℝ, |u| ≤ U →
        ‖block K b u-A u‖ ≤ δ := by
  have hd' : 0 < δ/3 := by positivity
  obtain ⟨R₀,_,ht⟩ := ha U (δ/3) hU hd'
  let R := max R₀ (max (4*(U+1)) (18/δ))
  have hr₀ : R₀ ≤ R := le_max_left _ _
  have hr₁ : 4*(U+1) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hr₂ : 18/δ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hr : 0 < R := by linarith
  have ht₁ : 6/R ≤ δ/3 := by
    rw [div_le_iff₀ hr]
    linarith [(div_le_iff₀ hd).mp hr₂]
  have hg : ∀ᶠ K : ℕ in atTop, 2 ≤ K ∧ 8*R^2 ≤ sixth K ∧
      (R+1)*cost U R/(δ/3) ≤ cube K ∧ 8/δ ≤ cube K := by
    filter_upwards [eventually_ge_atTop 2, sixth_lim.eventually (eventually_ge_atTop (8*R^2)),
      cube_lim.eventually (eventually_ge_atTop ((R+1)*cost U R/(δ/3))),
      cube_lim.eventually (eventually_ge_atTop (8/δ))]
      with K hk h₁ h₂ h₃ using ⟨hk,h₁,h₂,h₃⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hg
  refine ⟨R,N,(hN N le_rfl).1,?_⟩
  intro K hK
  obtain ⟨_,hs,h₁,h₂⟩ := hN K hK
  have h : Big K U R := ⟨hU.le,hr₁,hs⟩
  have h₃ : (R+1)*cost U R/cube K ≤ δ/3 := by
    rw [div_le_iff₀ h.cp,mul_comm (δ/3)]
    exact (div_le_iff₀ hd').mp h₁
  have h₄ : 8/cube K ≤ δ := by
    rw [div_le_iff₀ h.cp,mul_comm δ]
    exact (div_le_iff₀ hd).mp h₂
  refine ⟨h,h₄,?_⟩
  intro b hb u hu
  have ha₁ := (h.tail_bound hb hu).trans ht₁
  have ha₂ := (h.head_bound hb hu).trans h₃
  have ha₃ := ht _ (hr₀.trans h.reach_bounds.1) u hu
  have ha₄ := across (headBlock K R b u) (profile u (reach K R)) (A u)
  apply (across _ (headBlock K R b u) _).trans
  linarith only [ha₁,ha₂,ha₃,ha₄]

theorem TailOk.energy_limit (ha : TailOk A) (hU : 0 < U) (he : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ K : ℕ, N ≤ K →
      ∀ b : ℝ, b = 1/4 ∨ b = 3/4 → ∀ u : ℝ, |u| ≤ U →
        |energy K (param K b u)/sixth K-‖A u‖^2| ≤ ε := by
  obtain ⟨M,hM,hbnd⟩ := ha.bounded hU
  have hm : 0 < M := by linarith
  have hd₁ : 0 < 2*(2*M+2)+M^2 := by positivity
  let δ := min 1 (ε/(2*(2*M+2)+M^2))
  have hd : 0 < δ := lt_min one_pos (div_pos he hd₁)
  have hd₂ : δ ≤ 1 := min_le_left _ _
  have hd₃ : (2*(2*M+2)+M^2)*δ ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hd₁).mp (min_le_right _ _)
  obtain ⟨R,N,hN,hyp⟩ := ha.uniform hU hd
  refine ⟨N,hN,?_⟩
  intro K hK b hb u hu
  obtain ⟨h,h₁,h₂⟩ := hyp K hK
  obtain ⟨Z,D,hZ,hD,hD',hE⟩ := energy_reduction (u:=u) h hb
  rw [hE]
  have hz : ‖Z-A u‖ ≤ 2*δ := by
    apply (across _ (block K b u) _).trans
    linarith only [hZ,h₁,h₂ b hb u hu]
  exact (energy_close hM (hbnd u hu) hz hd hd₂ hD
    (hD'.trans (add_le_add_right h₁ 1))).trans hd₃

theorem complete : ∃ A : ℝ → ℂ,
    (∀ u : ℝ, Tendsto (fun R : ℝ => ∫ x in (0:ℝ)..R, airy u x) atTop (nhds (A u))) ∧
      A 0 ≠ 0 ∧ ∀ U ε : ℝ, 0 < U → 0 < ε → ∃ N : ℕ, 2 ≤ N ∧
      ∀ K : ℕ, N ≤ K → ∀ b : ℝ, b = 1/4 ∨ b = 3/4 → ∀ u : ℝ, |u| ≤ U →
        |energy K (param K b u)/sixth K-‖A u‖^2| ≤ ε := by
  obtain ⟨A,hA,hnz,ht⟩ := airy_exists
  have ha : TailOk A := ht
  exact ⟨A,hA,hnz,fun _ _ hU he => ha.energy_limit hU he⟩

end
end TopAiry
