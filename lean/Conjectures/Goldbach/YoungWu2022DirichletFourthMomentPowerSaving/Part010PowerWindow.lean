import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part001SymmetricContour
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Fourier.PoissonSummation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part003SwitchedDivisorRectangle
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack29
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Group.Tannery

-- PowerWindow
section
section

open Finset Complex MeasureTheory
open scoped SchwartzMap FourierTransform
namespace YoungWu

private noncomputable def stretch (f : 𝓢(ℝ,ℂ)) {u : ℝ} (hu : 0<u) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 u⁻¹ (inv_ne_zero hu.ne')) : ℝ ≃L[ℝ] ℝ) f

end YoungWu

end

section

open Finset Complex
open scoped SchwartzMap FourierTransform ContDiff
namespace YoungWu

noncomputable def windowSchwartz : 𝓢(ℝ,ℂ) := by
  let f (x : ℝ) : ℂ := (dyadicWindow x:ℂ)
  have hs : HasCompactSupport f := HasCompactSupport.intro (K := Set.Icc (1/2:ℝ) 2)
    isCompact_Icc (by
      intro x hx
      by_cases hw : dyadicWindow x=0
      · simp [f,hw]
      exact (hx (Set.Ioo_subset_Icc_self (window_support hw))).elim)
  have hf : ContDiff ℝ ∞ dyadicWindow := by
    unfold dyadicWindow
    exact (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 2-x))).sub
      (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 2-2*x)))
  exact hs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)

@[simp] lemma windowSchwartz_apply (x : ℝ) : windowSchwartz x = (dyadicWindow x:ℂ) := rfl

end YoungWu

end

section

open Complex Finset
open scoped SchwartzMap
namespace YoungWu

end YoungWu

end

section

open Complex Finset Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap FourierTransform
namespace YoungWu

noncomputable def twistedWindow (s : ℂ) : 𝓢(ℝ,ℂ) := by
  let f (x : ℝ) := windowSchwartz x*(x:ℂ)^s
  have hS : Function.support f ⊆ Set.Ioo (1/2) 2 := by
    intro x hx
    apply window_support
    exact fun he => hx (by simp [f,he])
  have hc : HasCompactSupport f := HasCompactSupport.intro (K := Set.Icc (1/2:ℝ) 2)
    isCompact_Icc (fun x hx => by by_contra he; exact hx (Set.Ioo_subset_Icc_self (hS he)))
  have hsm : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr; intro x
    by_cases hx : 0 < x
    · have hp : AnalyticAt ℂ (fun z : ℂ => z^s) (x:ℂ) :=
        analyticAt_id.cpow analyticAt_const (by simpa using hx)
      have hpow : ContDiffAt ℝ ∞ (fun y : ℝ => (y:ℂ)^s) x :=
        (hp.contDiffAt.restrict_scalars ℝ).comp x Complex.ofRealCLM.contDiff.contDiffAt
      exact windowSchwartz.smooth'.contDiffAt.mul hpow
    · have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [gt_mem_nhds (show x < 1/2 by linarith)] with y hy
        simp [f,window_zero_left hy.le]
      exact contDiffAt_const.congr_of_eventuallyEq he
  exact hc.toSchwartzMap hsm

@[simp] lemma twistedWindow_apply (s : ℂ) (x : ℝ) :
    twistedWindow s x = (dyadicWindow x:ℂ)*(x:ℂ)^s := rfl

end YoungWu

end
end

-- LongFactorSampled
section
open Complex Finset
open scoped SchwartzMap FourierTransform

namespace YoungWu

private theorem long_physical_collect {p : ℕ} [Fact p.Prime] (S : Finset ℕ)
    (f : ℕ→ℂ) (nz : ∀ a∈S,(a:ZMod p)≠0) (g : ZMod p→ℂ) :
    (∑ x : (ZMod p)ˣ,oppositeResidueWeight S f (x:ZMod p)*g x)=∑ a∈S,f a*g (a:ZMod p) := by
  classical
  let F (x : ZMod p) := oppositeResidueWeight S f x*g x
  have split := Fintype.sum_eq_add_sum_subtype_ne F 0
  have u : (∑ x : (ZMod p)ˣ,F x)=∑ x : {x : ZMod p // x≠0},F x :=
    (unitsEquivNeZero (G₀:=ZMod p)).sum_comp (fun x => F x)
  have z : F 0=0 := by
    dsimp [F,oppositeResidueWeight];rw [sum_eq_zero (fun a ha => ite_eq_right (nz a ha)),zero_mul]
  rw [←u,z,zero_add] at split
  change (∑ x : (ZMod p)ˣ,F x)=_
  rw [←split]
  dsimp only [F,oppositeResidueWeight]
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl;intro a _;simp

private theorem long_collect_indicator {p : ℕ} [Fact p.Prime] (w : (ZMod p)ˣ)
    (S B : Finset ℕ) (f g : ℕ→ℂ) (nz : ∀ a∈S,(a:ZMod p)≠0) :
    (∑ x : (ZMod p)ˣ,oppositeResidueWeight S f (x:ZMod p)*oppositeResidueWeight B g ((w:ZMod p)*(↑x⁻¹:ZMod p)))=
      ∑ a∈S,∑ b∈B,if (a:ZMod p)*(b:ZMod p)=w then f a*g b else 0 := by
  classical
  have eq : (∑ x : (ZMod p)ˣ,oppositeResidueWeight S f (x:ZMod p)*oppositeResidueWeight B g ((w:ZMod p)*(↑x⁻¹:ZMod p)))=
      ∑ a∈S,f a*oppositeResidueWeight B g ((w:ZMod p)*(a:ZMod p)⁻¹) := by
    simpa only [Units.val_inv_eq_inv_val] using long_physical_collect S f nz
      (fun x => oppositeResidueWeight B g ((w:ZMod p)*x⁻¹))
  rw [eq]
  apply sum_congr rfl;intro a ha
  simp only [oppositeResidueWeight,mul_sum,mul_ite,mul_zero]
  apply sum_congr rfl;intro b _
  have cond : (b:ZMod p)=(w:ZMod p)*(a:ZMod p)⁻¹ ↔ (a:ZMod p)*(b:ZMod p)=w := by
    rw [←div_eq_mul_inv,eq_div_iff (nz a ha),mul_comm]
  simp only [cond]

end YoungWu
end

-- HardQuadrilinearParity
section
open Finset Complex
open scoped ComplexConjugate

namespace YoungWu

theorem hard_collected_dft {p : ℕ} [NeZero p] (S : Finset ℕ) (f : ℕ→ℂ) (h : ZMod p) :
    ZMod.dft (oppositeResidueWeight S f) h=∑ n∈S,f n*ZMod.stdAddChar (-((n:ZMod p)*(h:ZMod p))) := by
  classical
  rw [ZMod.dft_apply]
  simp_rw [smul_eq_mul,oppositeResidueWeight,mul_sum]
  rw [sum_comm];apply sum_congr rfl;intro n _
  simp [mul_ite,mul_comm (f n)]

end YoungWu
end

-- HeckeDoubleCompletion
section
open Complex Finset
open scoped Classical
namespace YoungWu
private theorem hecke_dft_invert {q : ℕ} [NeZero q] (f : ZMod q→ℂ) (x : ZMod q) :
    (∑ h : ZMod q,ZMod.dft f h*ZMod.stdAddChar (x*h))=(q:ℂ)*f x := by
  have a := congrFun (ZMod.dft_dft f) (-x)
  simpa only [ZMod.dft_apply (ZMod.dft f),smul_eq_mul,neg_neg,mul_neg,mul_comm] using a

noncomputable def hurwitzHeckeDoubleDft {q : ℕ} [NeZero q]
    (W : ZMod q → ZMod q → ℂ) (r s : ZMod q) : ℂ :=
  ZMod.dft (fun y=>ZMod.dft (fun x=>W x y) r) s

theorem hurwitz_hecke_double_invert {q : ℕ} [NeZero q]
    (W : ZMod q → ZMod q → ℂ) (x y : ZMod q) :
    (∑ r:ZMod q,∑ s:ZMod q,hurwitzHeckeDoubleDft W r s*
      (ZMod.stdAddChar (x*r)*ZMod.stdAddChar (y*s)))=(q:ℂ)^2*W x y := by
  have row (r:ZMod q) :
      (∑ s:ZMod q,hurwitzHeckeDoubleDft W r s*
        (ZMod.stdAddChar (x*r)*ZMod.stdAddChar (y*s))) =
      (q:ℂ)*(ZMod.dft (fun u=>W u y) r*ZMod.stdAddChar (x*r)) := by
    rw [show (∑ s:ZMod q,hurwitzHeckeDoubleDft W r s*(ZMod.stdAddChar (x*r)*ZMod.stdAddChar (y*s)))=
      (∑ s:ZMod q,hurwitzHeckeDoubleDft W r s*ZMod.stdAddChar (y*s))*ZMod.stdAddChar (x*r) by
        rw [sum_mul];apply sum_congr rfl;intro s _;ring]
    simp only [hurwitzHeckeDoubleDft,hecke_dft_invert]
    ring
  simp_rw [row]
  rw [←mul_sum,hecke_dft_invert]
  ring

theorem hurwitz_hecke_double_completion {q : ℕ} [NeZero q] (t : ZMod q)
    (W : ZMod q → ZMod q → ℂ) :
    (q:ℂ)^2*(∑ x:(ZMod q)ˣ,W x (t*(↑x⁻¹:ZMod q))) =
    ∑ r:ZMod q,∑ s:ZMod q,hurwitzHeckeDoubleDft W r s*estKloosterman r (t*s) := by
  classical
  have expand (r s:ZMod q) : estKloosterman r (t*s)=
      ∑ x:(ZMod q)ˣ,ZMod.stdAddChar ((x:ZMod q)*r)*ZMod.stdAddChar ((t*(↑x⁻¹:ZMod q))*s) := by
    unfold estKloosterman
    apply sum_congr rfl
    intro x _
    rw [←AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [expand,mul_sum]
  simp_rw [sum_comm (s:=(univ:Finset (ZMod q))) (t:=(univ:Finset (ZMod q)ˣ))]
  simp only [hurwitz_hecke_double_invert]

noncomputable def hurwitzHeckeResidueWeight {q : ℕ} [NeZero q]
    (S : Finset (ℤ×ℤ)) (w : ℤ×ℤ→ℂ) (x y : ZMod q) : ℂ :=
  ∑ z∈S, if (z.1:ZMod q)=x ∧ (z.2:ZMod q)=y then w z else 0

theorem hurwitz_hecke_integer_completion {q : ℕ} [NeZero q] (t : (ZMod q)ˣ)
    (S : Finset (ℤ×ℤ)) (w : ℤ×ℤ→ℂ) :
    (q:ℂ)^2*(∑ z∈S,if (z.1:ZMod q)*z.2=t then w z else 0)=
    ∑ r:ZMod q,∑ s:ZMod q,hurwitzHeckeDoubleDft (hurwitzHeckeResidueWeight S w) r s*
      estKloosterman r ((t:ZMod q)*s) := by
  classical
  rw [←hurwitz_hecke_double_completion]
  apply congrArg ((q:ℂ)^2* ·)
  simp only [hurwitzHeckeResidueWeight]
  rw [sum_comm (s:=(univ:Finset (ZMod q)ˣ)) (t:=S)]
  apply sum_congr rfl
  intro z _
  by_cases e : (z.1:ZMod q)*z.2=t
  · have u : IsUnit (z.1:ZMod q) := IsUnit.of_mul_eq_one ((z.2:ZMod q)*(↑t⁻¹:ZMod q)) (by
      rw [←mul_assoc,e,Units.mul_inv])
    obtain ⟨x,ex⟩:=u
    have ey : (z.2:ZMod q)=(t:ZMod q)*(↑x⁻¹:ZMod q) := by
      rw [←e,←ex]
      calc
        _ = ((x:ZMod q)*(↑x⁻¹:ZMod q))*(z.2:ZMod q) := by simp
        _ = _ := by ring
    rw [ite_eq_left e,sum_eq_single x]
    · exact (ite_eq_left ⟨ex.symm,ey⟩).symm
    · intro a _ ax
      apply ite_eq_right
      intro eq
      exact ax (Units.ext (eq.1.symm.trans ex.symm))
    · simp
  · rw [ite_eq_right e]
    symm
    apply sum_eq_zero
    intro x _
    apply ite_eq_right
    rintro ⟨hx,hy⟩
    apply e
    rw [hx,hy]
    calc
      _ = (t:ZMod q)*((x:ZMod q)*(↑x⁻¹:ZMod q)) := by ring
      _ = _ := by simp

end YoungWu
end

-- HeckeIntegerPhase
section
open Complex Finset
open scoped Classical ContDiff
namespace YoungWu

theorem hurwitz_hecke_dft_kernel {q:ℕ} [NeZero q] (W:ZMod q→ZMod q→ℂ)
    (r s:ZMod q) :
    hurwitzHeckeDoubleDft W r s =
    ∑ y:ZMod q,∑ x:ZMod q,ZMod.stdAddChar (-(x*r+y*s))*W x y := by
  simp only [hurwitzHeckeDoubleDft,ZMod.dft_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [←mul_assoc,←AddChar.map_add_eq_mul]
  congr 2
  ring

theorem hurwitz_hecke_dft_integer_char {q:ℕ} [NeZero q]
    (S : Finset (ℤ×ℤ)) (w:ℤ×ℤ→ℂ) (r s:ZMod q) :
    hurwitzHeckeDoubleDft (hurwitzHeckeResidueWeight S w) r s =
    ∑ z∈S, ZMod.stdAddChar (-((z.1:ZMod q)*r+(z.2:ZMod q)*s))*w z := by
  rw [hurwitz_hecke_dft_kernel]
  simp only [hurwitzHeckeResidueWeight,mul_sum]
  simp_rw [sum_comm (s:=(univ:Finset (ZMod q))) (t:=S)]
  apply sum_congr rfl
  intro z _
  have row (y:ZMod q) :
      (∑ x:ZMod q,ZMod.stdAddChar (-(x*r+y*s))*
       (if (z.1:ZMod q)=x ∧ (z.2:ZMod q)=y then w z else 0)) =
      if (z.2:ZMod q)=y then ZMod.stdAddChar (-((z.1:ZMod q)*r+y*s))*w z else 0 := by
    by_cases yy:(z.2:ZMod q)=y
    · simp [yy,mul_ite]
    · simp [yy]
  simp_rw [row]
  simp

noncomputable def hurwitzHeckeIntegerPhase (S:Finset (ℤ×ℤ)) (w:ℤ×ℤ→ℝ→ℂ)
    (m n:ℤ) (D:ℝ) : ℂ :=
  ∑ z∈S, Complex.exp (2*(Real.pi:ℂ)*I*((-(z.1*m+z.2*n):ℤ):ℂ)/(D:ℂ))*w z D

theorem hurwitz_hecke_dft_integer_phase {q:ℕ} [NeZero q] (S:Finset (ℤ×ℤ))
    (w:ℤ×ℤ→ℝ→ℂ) (m n:ℤ) :
    hurwitzHeckeDoubleDft (hurwitzHeckeResidueWeight S (fun z=>w z q)) (m:ZMod q) (n:ZMod q) =
    hurwitzHeckeIntegerPhase S w m n q := by
  rw [hurwitz_hecke_dft_integer_char,hurwitzHeckeIntegerPhase]
  apply sum_congr rfl
  intro z _
  congr 1
  rw [←Int.cast_mul,←Int.cast_mul,←Int.cast_add,←Int.cast_neg,ZMod.stdAddChar_coe]
  simp

end YoungWu
end

-- HeckeSmoothDifferences
section
open Set
open scoped ContDiff
namespace YoungWu

noncomputable def hurwitzHeckeStep (u : ℝ) (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => f
  | n+1 => fun x => hurwitzHeckeStep u f n (x+u) - hurwitzHeckeStep u f n x

private theorem step_derivative (u : ℝ) {f : ℝ → ℂ} (hd : Differentiable ℝ f)
    (n : ℕ) (x : ℝ) : HasDerivAt (hurwitzHeckeStep u f n) (hurwitzHeckeStep u (deriv f) n x) x := by
  induction n generalizing x with
  | zero => exact (hd x).hasDerivAt
  | succ n ih =>
    exact ((ih (x+u)).comp_add_const x u).sub (ih x)

theorem hurwitz_hecke_smooth_difference (u : ℝ) (n : ℕ) (f : ℝ → ℂ)
    (hd : ContDiff ℝ ∞ f) {C : ℝ} (bd : ∀ x, ‖iteratedDeriv n f x‖ ≤ C) (x : ℝ) :
    ‖hurwitzHeckeStep u f n x‖ ≤ C * |u|^n := by
  induction n generalizing f x with
  | zero => simpa [hurwitzHeckeStep] using bd x
  | succ n ih =>
    have df : Differentiable ℝ f := hd.differentiable (by simp)
    have dx := step_derivative u df n
    have bound (y : ℝ) : ‖deriv (hurwitzHeckeStep u f n) y‖ ≤ C*|u|^n := by
      rw [(dx y).deriv]
      exact ih (deriv f) (contDiff_infty_iff_deriv.mp hd).2 (by simpa only [←iteratedDeriv_succ'] using bd) y
    have mv := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y (_ : y ∈ (univ : Set ℝ)) => (dx y).differentiableAt)
      (fun y _ => bound y) (convex_univ : Convex ℝ (univ : Set ℝ))
      (mem_univ x) (mem_univ (x+u))
    simpa [hurwitzHeckeStep,Real.norm_eq_abs,pow_succ,mul_assoc] using mv

end YoungWu
end

-- HeckeSignedFrequencies
section
open Finset Complex
namespace YoungWu

theorem hurwitz_hecke_signed_multiplier {q : ℕ} [NeZero q] (m : ℤ)
    (hm : 2*|(m:ℝ)| ≤ (q:ℝ)) :
    4*|(m:ℝ)|/q ≤ ‖ZMod.stdAddChar (m:ZMod q)-1‖ := by
  have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  let θ := Real.pi*(m:ℝ)/q
  have ie : 2*(Real.pi:ℂ)*I*(m:ℂ)/(q:ℂ)=I*((2*θ:ℝ):ℂ) := by dsimp only [θ];push_cast;ring
  have ab : |θ|=Real.pi*|(m:ℝ)|/q := by
    dsimp only [θ];rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos qp]
  have small : |θ| ≤ Real.pi/2 := by
    rw [ab,div_le_div_iff₀ qp (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_mul_of_nonneg_left hm Real.pi_pos.le]
  rw [ZMod.stdAddChar_coe,ie,Complex.norm_exp_I_mul_ofReal_sub_one]
  have scale : 2*θ/2=θ := by ring
  rw [scale,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ = 2*(2/Real.pi*|θ|) := by rw [ab];field_simp [Real.pi_ne_zero];ring
    _ ≤ _ := by gcongr;exact Real.mul_abs_le_abs_sin small

end YoungWu
end

-- HeckeSampledFourier
section
open Finset Complex
open scoped ContDiff
namespace YoungWu

theorem hurwitz_hecke_sampled_fourier {q : ℕ} [NeZero q] (m : ℤ) (j N : ℕ)
    (u : ℝ) (f : ℝ → ℂ) (hd : ContDiff ℝ ∞ f) {C : ℝ}
    (bd : ∀ x, ‖iteratedDeriv j f x‖ ≤ C)
    (hz : ∀ a : ℤ, a ∉ Icc (-(N:ℤ)) N → f (u*a) = 0)
    (hm : 2*|(m:ℝ)| ≤ q) :
    (4*|(m:ℝ)|/q)^j *
      ‖∑ a ∈ Icc (-(N:ℤ)) N, ZMod.stdAddChar (-((a:ZMod q)*(m:ZMod q)))*f (u*a)‖ ≤
    (2*(N:ℝ)+j+1)*C*|u|^j := by
  let V := fun (n : ℕ) (a : ℤ) => hurwitzHeckeStep u f n (u*a)
  let E := fun a : ℤ => ZMod.stdAddChar (-((a:ZMod q)*(m:ZMod q)))
  let A := ZMod.stdAddChar (m:ZMod q)
  let S := fun n : ℕ => Icc (-(N:ℤ)-n) (N:ℤ)
  have vs (n : ℕ) (a : ℤ) : V (n+1) a = V n (a+1) - V n a := by
    dsimp only [V,hurwitzHeckeStep]
    rw [Int.cast_add,Int.cast_one,mul_add,mul_one]
  have outside (n : ℕ) (a : ℤ) (ha : a ∉ S n) : V n a = 0 := by
    induction n generalizing a with
    | zero => exact hz a (by simpa [S] using ha)
    | succ n ih =>
      rw [vs, ih (a+1) (by simp only [S,mem_Icc, Int.natCast_succ] at *;omega),
        ih a (by simp only [S,mem_Icc, Int.natCast_succ] at *;omega),sub_self]
  have sm (n : ℕ) : Summable (fun a : ℤ => E a * V n a) :=
    summable_of_ne_finset_zero (s:=S n) (fun a ha => by rw [outside n a ha,mul_zero])
  have ep (a : ℤ) : E a = A * E (a+1) := by
    dsimp only [E,A]
    rw [←AddChar.map_add_eq_mul,Int.cast_add,Int.cast_one];congr 1;ring
  have shift (n : ℕ) :
      (∑' a : ℤ, E a * V n (a+1)) = A*(∑' a : ℤ,E a*V n a) := by
    have pt (a : ℤ) : E a * V n (a+1) = A*(E (a+1)*V n (a+1)) := by
      rw [ep a,mul_assoc]
    simp_rw [pt]
    rw [tsum_mul_left]
    exact congrArg (A * ·) ((Equiv.addRight (1:ℤ)).tsum_eq (fun a : ℤ => E a*V n a))
  have idn (n : ℕ) : (∑' a : ℤ,E a*V n a) = (A-1)^n*(∑' a : ℤ,E a * V 0 a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have sm1 : Summable (fun a : ℤ => E a*V n (a+1)) := by
        apply summable_of_ne_finset_zero (s:= S (n+1))
        intro a ha
        rw [outside n (a+1) (by simp only [S,mem_Icc,Int.natCast_succ] at *;omega),mul_zero]
      simp_rw [vs,mul_sub]
      rw [sm1.tsum_sub (sm n),shift,ih,pow_succ];ring
  have finite (n : ℕ) : (∑' a : ℤ,E a*V n a) = ∑ a ∈ S n,E a*V n a :=
    tsum_eq_sum (fun a ha => by rw [outside n a ha,mul_zero])
  have e := idn j
  rw [finite,finite] at e
  have cn : 0 ≤ C := (norm_nonneg _).trans (bd 0)
  have budget : ‖∑ a ∈ S j,E a*V j a‖ ≤ (2*(N:ℝ)+j+1)*C*|u|^j := by
    apply (norm_sum_le _ _).trans
    have card : ((S j).card : ℝ)=2*(N:ℝ)+j+1 := by
      simp only [S,Int.card_Icc]
      have e : ((N:ℤ)+1-(-(N:ℤ)-j)).toNat=2*N+j+1 := by omega
      rw [e];push_cast;ring
    calc
      _ ≤ ∑ _a ∈ S j,C*|u|^j := by
        apply sum_le_sum;intro a _
        rw [norm_mul, show ‖E a‖ = 1 from Circle.norm_coe _,one_mul]
        exact hurwitz_hecke_smooth_difference u j f hd bd _
      _ = _ := by rw [sum_const,nsmul_eq_mul,card];ring
  rw [e,norm_mul,norm_pow] at budget
  have smult : 4*|(m:ℝ)|/q ≤ ‖A-1‖ := hurwitz_hecke_signed_multiplier m hm
  have b := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) smult j) (norm_nonneg (∑ a ∈ S 0,E a*V 0 a))).trans budget
  simpa only [S,E,V,hurwitzHeckeStep,Nat.cast_zero,sub_zero] using b

end YoungWu
end

-- HeckeSampledRows
section
open Finset Complex
open scoped ContDiff
namespace YoungWu

def hurwitzHeckeAxisPair (swap:Bool) (a b:ℤ):ℤ×ℤ := if swap then (b,a) else (a,b)

private theorem rect_rows {q:ℕ} [NeZero q] (T U:Finset ℤ) (W:ℤ×ℤ→ℂ) (r s:ZMod q) :
    hurwitzHeckeDoubleDft (hurwitzHeckeResidueWeight (T×ˢU) W) r s =
    ∑ b∈U,ZMod.stdAddChar (-((b:ZMod q)*s))*
      ∑ a∈T,ZMod.stdAddChar (-((a:ZMod q)*r))*W (a,b) := by
  rw [hurwitz_hecke_dft_integer_char,sum_product,sum_comm]
  apply sum_congr rfl;intro b _;rw [mul_sum];apply sum_congr rfl;intro a _
  rw [←mul_assoc,←AddChar.map_add_eq_mul];congr 2;ring

private theorem rect_cols {q:ℕ} [NeZero q] (T U:Finset ℤ) (W:ℤ×ℤ→ℂ) (r s:ZMod q) :
    hurwitzHeckeDoubleDft (hurwitzHeckeResidueWeight (T×ˢU) W) r s =
    ∑ b∈T,ZMod.stdAddChar (-((b:ZMod q)*r))*
      ∑ a∈U,ZMod.stdAddChar (-((a:ZMod q)*s))*W (b,a) := by
  rw [hurwitz_hecke_dft_integer_char,sum_product]
  apply sum_congr rfl;intro b _;rw [mul_sum];apply sum_congr rfl;intro a _
  rw [←mul_assoc,←AddChar.map_add_eq_mul];congr 2;ring

theorem hurwitz_hecke_two_sampled_axes {q:ℕ} [NeZero q] (swap:Bool) (r s:ZMod q)
    (U:Finset ℤ) (N j:ℕ) (W:ℤ×ℤ→ℂ) (f:ℤ→ℝ→ℂ) (u C:ℝ) (L:ℂ) (m:ℤ)
    (ident:(m:ZMod q)=(if swap then s else r)) (hm:2*|(m:ℝ)|≤q)
    (eqn:∀b∈U,∀a:ℤ,W (hurwitzHeckeAxisPair swap a b)=L*f b (u*a))
    (diff:∀ b∈U,ContDiff ℝ ∞ (f b))
    (supp:∀ b∈U,∀a:ℤ,a∉Icc (-(N:ℤ)) N→f b (u*a)=0)
    (bd:∀ b∈U,∀ x:ℝ,‖iteratedDeriv j (f b) x‖≤C) :
    let T:=Icc (-(N:ℤ)) (N:ℤ)
    let S:=if swap then U×ˢ T else T×ˢ U
    (4*|(m:ℝ)|/q)^j * ‖hurwitzHeckeDoubleDft (hurwitzHeckeResidueWeight S W) r s‖ ≤
    U.card*‖L‖*((2*(N:ℝ)+j+1)*C*|u|^j) := by
  intro T S
  let χ:=fun b:ℤ=>ZMod.stdAddChar (-((b:ZMod q)*(if swap then r else s)))
  let G:=fun b:ℤ=>∑ a∈T,ZMod.stdAddChar (-((a:ZMod q)*(m:ZMod q)))*W (hurwitzHeckeAxisPair swap a b)
  have data : hurwitzHeckeDoubleDft (hurwitzHeckeResidueWeight S W) r s = ∑ b∈U,χ b*G b := by
    cases swap
    · simpa [S,χ,G,hurwitzHeckeAxisPair,ident] using rect_rows T U W r s
    · simpa [S,χ,G,hurwitzHeckeAxisPair,ident] using rect_cols U T W r s
  rw [data]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le U (fun b=>χ b*G b)) (by positivity)).trans
  rw [mul_sum]
  let Y:=(2*(N:ℝ)+j+1)*C*|u|^j
  calc
    _ ≤ ∑ _b∈U, ‖L‖*Y := by
      apply sum_le_sum;intro b hb
      have gb : G b=L*∑ a∈T,ZMod.stdAddChar (-((a:ZMod q)*(m:ZMod q)))*f b (u*a) := by
        dsimp [G];rw [mul_sum];apply sum_congr rfl;intro a _;rw [eqn b hb];ring
      rw [norm_mul,show ‖χ b‖=1 from Circle.norm_coe _,one_mul,gb,norm_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hurwitz_hecke_sampled_fourier m j N u (f b) (diff b hb) (bd b hb) (supp b hb) hm) (norm_nonneg L)
    _ = _ := by rw [sum_const,nsmul_eq_mul];dsimp only [Y];ring

end YoungWu
end

-- AngleSine
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open scoped SchwartzMap FourierTransform

noncomputable def sineOf (f:𝓢(ℝ, ℂ)) (y:ℝ) : ℂ:=
  ∫ t:ℝ, (sin (2*π*t*y):ℂ)*f t

noncomputable def dualSine (B:𝓢(ℝ, ℂ)):𝓢(ℝ, ℂ):=
  (2*Complex.I) • (𝓕 B)

def Inside (B:ℝ→ℂ):Prop:=∀y:ℝ, y<4 ∨ 7< y → B y=0

theorem sine_unit (t:ℝ) : ‖(sin t:ℂ)‖≤1:=by
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact abs_sin_le_one _

theorem sine_int (f:𝓢(ℝ, ℂ)) {g:ℝ→ℝ} (gc:Continuous g):
    Integrable fun t:ℝ=>(sin (g t):ℂ)*f t:=by
  refine (f.integrable (μ:=volume)).norm.mono'
    ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp gc)).mul f.continuous).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun t=> by
    rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (sine_unit _))

theorem exp_int (f:𝓢(ℝ, ℂ)) (y:ℝ):
    Integrable fun t:ℝ=> Complex.exp ((-2*π*t*y:ℝ)*Complex.I) * f t:=by
  refine (f.integrable (μ:=volume)).norm.mono' (by apply Continuous.aestronglyMeasurable;fun_prop) ?_
  exact Filter.Eventually.of_forall (fun t=> by rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul])

theorem sine_inv (B:𝓢(ℝ, ℂ)) (y:ℝ):
    sineOf (dualSine B) y=B y-B (-y):=by
  have inv (z:ℝ) : B z=∫t:ℝ,Complex.exp ((-2*π*t*(-z):ℝ)*Complex.I)*(𝓕 B) t:=by
    have h:𝓕⁻ (𝓕 B:𝓢(ℝ, ℂ))=B:=FourierTransform.fourierInv_fourier_eq B
    have e:=congrArg (fun g:𝓢(ℝ, ℂ)=> g z) h.symm
    apply e.trans
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
    simp [smul_eq_mul]
  rw [sineOf,inv y,inv (-y),←integral_sub (exp_int (𝓕 B) _) (exp_int (𝓕 B) _)]
  apply integral_congr_ae
  filter_upwards with t
  have g : dualSine B t=(2*Complex.I)*(𝓕 B) t:=rfl
  rw [g,Complex.ofReal_sin,Complex.sin,
    show -2*π*t*(-y)=2*π*t*y by ring,show -2*π*t*(- -y)=-(2*π*t*y) by ring,Complex.ofReal_neg]
  generalize Complex.exp _ = a
  generalize Complex.exp _ = b
  linear_combination ((a-b)*(𝓕 B) t)*Complex.I_sq

end YoungWu.Angle
end

-- AngleJacobi
section
namespace YoungWu.Angle

theorem jacobi_sin_form (u v : ℂ) :
    (Complex.exp (Complex.I * u * -v) - Complex.exp (Complex.I * u * v)) *
      (Complex.I / 2) = Complex.sin (u * v) := by
  rw [Complex.sin, show Complex.I * u * -v = -(u * v) * Complex.I by ring,
    show Complex.I * u * v = u * v * Complex.I by ring]
  ring

theorem jacobi_int (X t : ℝ) :
    HasSum (fun n : ℤ => (Real.sin ((n : ℝ) * t) : ℂ) * Complex.besselJ (n : ℂ) (X : ℂ))
      (Real.sin (X * Real.sin t) : ℂ) := by
  have h := ((BlueMod.FI.PLBessel.hasSum_jacobiAnger (X : ℂ) (-t)).sub
    (BlueMod.FI.PLBessel.hasSum_jacobiAnger (X : ℂ) t)).mul_right (Complex.I / 2)
  simp only [Real.sin_neg, Complex.ofReal_neg] at h
  rw [jacobi_sin_form, ← Complex.ofReal_mul, ← Complex.ofReal_sin] at h
  refine h.congr_fun ?_
  intro n
  rw [← mul_sub, mul_assoc, jacobi_sin_form, Complex.ofReal_sin, Complex.ofReal_mul,
    Complex.ofReal_intCast, mul_comm]

theorem jacobi_pair (X t : ℝ) :
    HasSum (fun n : ℕ => (1 - (-1 : ℂ) ^ n) * (Real.sin ((n : ℝ) * t) : ℂ) *
      Complex.besselJ (n : ℂ) (X : ℂ)) (Real.sin (X * Real.sin t) : ℂ) := by
  have h := (jacobi_int X t).nat_add_neg
  simp only [Int.cast_zero, zero_mul, Real.sin_zero, Complex.ofReal_zero, add_zero] at h
  refine h.congr_fun ?_
  intro n
  rw [Int.cast_neg, Int.cast_neg, Complex.besselJ_neg_int, zpow_natCast]
  simp only [Int.cast_natCast, neg_mul, Real.sin_neg, Complex.ofReal_neg]
  ring

theorem jacobi (X t : ℝ) :
    HasSum (fun w : ℕ => if w = 0 then (0 : ℂ) else
      2 * (Real.sin (((2 * w - 1 : ℕ) : ℝ) * t) : ℂ) *
        Complex.besselJ ((2 * w - 1 : ℕ) : ℂ) (X : ℂ))
      (Real.sin (X * Real.sin t) : ℂ) := by
  let f : ℕ → ℂ := fun n => (1 - (-1 : ℂ) ^ n) * (Real.sin ((n : ℝ) * t) : ℂ) *
    Complex.besselJ (n : ℂ) (X : ℂ)
  have inj : Function.Injective (fun w : ℕ => 2 * w - 1) := by
    intro w v he
    dsimp at he
    omega
  have hzero : ∀ n : ℕ, n ∉ Set.range (fun w : ℕ => 2 * w - 1) → f n = 0 := by
    intro n hn
    have he : n = 2 * (n / 2) := by
      by_contra hne
      exact hn ⟨n / 2 + 1, by dsimp; omega⟩
    have hs : (-1 : ℂ) ^ n = 1 := by rw [he, pow_mul]; norm_num
    simp only [f, hs, sub_self, zero_mul]
  have h := (inj.hasSum_iff hzero).mpr (jacobi_pair X t)
  refine h.congr_fun ?_
  intro w
  cases w with
  | zero => simp [f]
  | succ w =>
    have hs : (-1 : ℂ) ^ (2 * (w + 1) - 1) = -1 := by
      rw [show 2 * (w + 1) - 1 = 2 * w + 1 by omega, pow_succ, pow_mul]
      norm_num
    simp only [Function.comp_apply, f, ite_eq_right (Nat.succ_ne_zero w), hs]
    norm_num

end YoungWu.Angle
end

-- AngleCurve
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open scoped SchwartzMap FourierTransform

noncomputable def curved (f:𝓢(ℝ, ℂ)) (K:ℕ) (X:ℝ) : ℂ:=
   ∫ t:ℝ,(sin (X*sin (2*π*t/K)):ℂ)*f t

noncomputable def sineCost (f:𝓢(ℝ, ℂ)) : ℝ:=
  ((2*π)^3/6) * ∫ t:ℝ, ‖t‖^3*‖f t‖

theorem sineCost_nonneg (f:𝓢(ℝ, ℂ)) : 0≤ sineCost f :=
  mul_nonneg (by positivity) (integral_nonneg (fun _=> by positivity))

theorem curved_gap (f:𝓢(ℝ, ℂ)) (K:ℕ) {X:ℝ} (xp:0≤ X) :
    ‖sineOf f (X/K)-curved f K X‖ ≤ sineCost f * X / (K:ℝ)^3:=by
  have a:=sine_int f (g:=fun t:ℝ=>2*π*t*(X/K)) (by fun_prop)
  have b:=sine_int f (g:=fun t:ℝ=> X*sin (2*π*t/K)) (by fun_prop)
  let F:=((2*π)^3/6) * X / (K:ℝ)^3
  rw [sineOf,curved,←integral_sub a b]
  apply (norm_integral_le_integral_norm _).trans
  rw [show sineCost f * X / (K:ℝ)^3=F*∫ t:ℝ, ‖t‖^3*‖f t‖ by dsimp [sineCost,F];ring,
    ←integral_const_mul]
  apply integral_mono (a.sub b).norm ((f.integrable_pow_mul volume 3).const_mul F)
  intro t
  simp only [Pi.sub_apply]
  rw [←sub_mul,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,←mul_assoc F]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (abs_sin_sub_sin_le ..).trans
  rw [show 2*π*t*(X/K)=X*(2*π*t/K) by ring,←mul_sub,abs_mul,abs_of_nonneg xp]
  apply (mul_le_mul_of_nonneg_left (abs_sub_sin_le _) xp).trans_eq
  dsimp [F]
  rw [abs_div,abs_mul,abs_of_pos (show 0<2*π by positivity),show |(K:ℝ)|=(K:ℝ) from abs_of_nonneg (Nat.cast_nonneg K),
    div_pow,mul_pow]
  ring

theorem bessel_sum (X:ℝ) :
    Summable fun w:ℕ=> ‖Complex.besselJ ((2*w-1:ℕ):ℂ) (X:ℂ)‖:=by
  have inj:Function.Injective (fun w:ℕ=>((2*w-1:ℕ):ℤ)):=by
    intro a b h;dsimp only at h;omega
  have e:=(BlueMod.FI.PLBessel.hasSum_jacobiAnger (X:ℂ) 0).summable.norm.comp_injective inj
  simpa [Function.comp_def] using e

end YoungWu.Angle
end

-- AngleExpand
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open scoped SchwartzMap FourierTransform

noncomputable def degree (w:ℕ):ℝ:=((2*w-1:ℕ):ℝ)
noncomputable def jTerm (w:ℕ) (X:ℝ):ℂ:=Complex.besselJ ((2*w-1:ℕ):ℂ) (X:ℂ)

theorem jacobi_row (X t:ℝ):
    HasSum (fun w:ℕ=>(2*jTerm w X)*(sin (degree w*t):ℂ))
      (sin (X*sin t):ℂ):=by
  apply (jacobi X t).congr_fun
  intro w
  dsimp only [degree,jTerm]
  by_cases z:w=0
  · simp [z]
  simp only [ite_eq_right z];ring

theorem curved_sum (f:𝓢(ℝ, ℂ)) (K:ℕ) (X:ℝ):
    HasSum (fun w:ℕ=>(2*jTerm w X)*sineOf f (degree w/K)) (curved f K X):=by
  let F (w:ℕ) (t:ℝ):ℂ:=(2*jTerm w X)*((sin (2*π*t*(degree w/K)):ℂ)*f t)
  have ii (w:ℕ):Integrable (F w):=
    (sine_int f (g:=fun t=>2*π*t*(degree w/K)) (by fun_prop)).const_mul _
  have s:Summable fun w:ℕ=>∫ t:ℝ,‖F w t‖:=by
    have g:=((bessel_sum X).mul_left 2).mul_right (∫ t:ℝ,‖f t‖)
    apply Summable.of_nonneg_of_le _ _ g
    · exact fun _=> integral_nonneg fun _=> norm_nonneg _
    intro w
    rw [←integral_const_mul]
    apply integral_mono (ii w).norm ((f.integrable (μ:=volume)).norm.const_mul _)
    intro t
    dsimp only [F,jTerm]
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (sine_unit _)) (by positivity)
  have z (t:ℝ): (∑' w:ℕ,F w t)=(sin (X*sin (2*π*t/K)):ℂ)*f t:=by
    refine HasSum.tsum_eq (((jacobi_row X (2*π*t/K)).mul_right (f t)).congr_fun ?_)
    intro w
    dsimp only [F]
    rw [show degree w*(2*π*t/K)=2*π*t*(degree w/K) by ring];ring
  have e:=hasSum_integral_of_summable_integral_norm ii s
  simp only [z] at e
  refine e.congr_fun ?_
  intro w
  dsimp only [F,sineOf]
  rw [integral_const_mul]

end YoungWu.Angle
end

-- AngleReverse
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open scoped SchwartzMap FourierTransform

noncomputable def coef (B:ℝ→ℂ) (K w:ℕ):ℂ:=
  (-1:ℂ)^w * 2 * B (degree w/K)

noncomputable def synthesis (B:ℝ→ℂ) (K:ℕ) (X:ℝ):ℂ:=
  ∑ w∈Icc (2*K) (4*K),coef B K w * signedJ w X

variable {B:𝓢(ℝ, ℂ)} {K:ℕ}

theorem coef_identity (B:ℝ→ℂ) (w K:ℕ) (X:ℝ):
    (2*jTerm w X)*B (degree w/K)=coef B K w * signedJ w X:=by
  have e:(-Complex.I)^(2*w)=(-1:ℂ)^w:=by rw [pow_mul,neg_sq, Complex.I_sq]
  have p: (-1:ℂ)^w*(-1:ℂ)^w=1:=by rw [←mul_pow];simp
  rw [coef,signedJ,e,jTerm]
  linear_combination -2*B (degree w/K)*Complex.besselJ ((2*w-1:ℕ):ℂ) (X:ℂ)*p

theorem no_coef (ib:Inside B) (kp:0< K) (w:ℕ) (out:w∉Icc (2*K) (4*K)):
    B (degree w/K)=0:=by
  apply ib
  simp only [mem_Icc,not_and_or,not_le] at out
  rcases out with a|a
  · left
    rw [degree,div_lt_iff₀ (by positivity)]
    exact_mod_cast (show 2*w-1<4*K by omega)
  · right
    rw [degree,lt_div_iff₀ (by positivity)]
    exact_mod_cast (show 7*K<2*w-1 by omega)

theorem synthesis_eq (ib:Inside B) (kp:0< K) (X:ℝ):
    synthesis B K X=curved (dualSine B) K X:=by
  have h (w:ℕ):sineOf (dualSine B) (degree w/K)=B (degree w/K):=by
    have a:0≤ degree w/K:=by unfold degree;positivity
    rw [sine_inv,ib _ (Or.inl (by linarith: -(degree w/K)<4)),sub_zero]
  have e:=curved_sum (dualSine B) K X
  simp only [h,coef_identity] at e
  refine HasSum.unique (hasSum_sum_of_ne_finset_zero ?_) e
  intro w hw
  simp [coef,no_coef ib kp w hw]

theorem reverse (ib:Inside B) (kp:0< K) {X:ℝ} (xp:0≤ X):
    ‖B (X/K) - synthesis B K X‖ ≤ sineCost (dualSine B) * X / (K:ℝ)^3:=by
  have a:0≤ X/K:=by positivity
  have h:=curved_gap (dualSine B) K xp
  rw [sine_inv,ib _ (Or.inl (by linarith: -(X/K)<4)),sub_zero] at h
  rw [synthesis_eq ib kp]
  exact h

end YoungWu.Angle
end

-- RAIncline
section
open MeasureTheory Real
open scoped SchwartzMap

namespace YoungWu.Angle.RA

noncomputable def dCos (a X t : ℝ) : ℂ :=
  (cos (X*(a*t)) : ℂ) - (cos (X*sin (a*t)) : ℂ)

noncomputable def dSin (a X t : ℝ) : ℂ :=
  (sin (X*(a*t)) : ℂ) - (cos (a*t) : ℂ) * (sin (X*sin (a*t)) : ℂ)

theorem cos_unit (t : ℝ) : ‖(cos t : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_cos_le_one t

theorem dCos_deriv (a X t : ℝ) :
    HasDerivAt (dCos a X) (-((X*a : ℝ) : ℂ) * dSin a X t) t := by
  have h : HasDerivAt (fun y : ℝ => a*y) a t := hasDerivAt_const_mul a
  convert! (h.const_mul X).cos.ofReal_comp.sub (h.sin.const_mul X).cos.ofReal_comp using 1
  rw [dSin]
  push_cast
  ring

theorem bounded_product (f : 𝓢(ℝ, ℂ)) {g : ℝ → ℂ} (gc : Continuous g)
    (gb : ∀ t, ‖g t‖ ≤ 2) :
    Integrable (fun t => g t * f t) := by
  refine ((f.integrable (μ := volume)).norm.const_mul (2:ℝ)).mono'
    (gc.mul f.continuous).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (gb t) (norm_nonneg _)

theorem cos_product (f : 𝓢(ℝ, ℂ)) (a X : ℝ) :
    Integrable (fun t => dCos a X t * f t) := by
  refine bounded_product f (by unfold dCos; fun_prop) fun t => ?_
  rw [dCos]
  exact (norm_sub_le ..).trans ((add_le_add (cos_unit _) (cos_unit _)).trans_eq (by norm_num))

theorem sin_product (f : 𝓢(ℝ, ℂ)) (a X : ℝ) :
    Integrable (fun t => dSin a X t * f t) := by
  refine bounded_product f (by unfold dSin; fun_prop) fun t => ?_
  rw [dSin]
  apply (norm_sub_le ..).trans
  rw [norm_mul]
  exact (add_le_add (sine_unit _) (mul_le_mul (cos_unit _) (sine_unit _)
    (norm_nonneg _) zero_le_one)).trans_eq (by norm_num)

theorem parts (f : 𝓢(ℝ, ℂ)) (a X : ℝ) :
    (∫ t : ℝ, dCos a X t * deriv f t) =
      ((X*a : ℝ) : ℂ) * ∫ t : ℝ, dSin a X t * f t := by
  have h : Integrable (fun t => (-((X*a : ℝ):ℂ) * dSin a X t) * f t) := by
    simp_rw [mul_assoc]
    exact (sin_product f a X).const_mul _
  have b := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := dCos a X) (v := ⇑f) (u' := fun t => -((X*a : ℝ):ℂ) * dSin a X t)
    (v' := deriv f) (fun t _ => dCos_deriv a X t) (fun t _ => f.hasDerivAt t)
    (cos_product (SchwartzMap.derivCLM ℝ ℂ f) a X) h (cos_product f a X)
  simp only [mul_assoc, integral_neg, integral_const_mul, neg_mul, neg_neg] at b
  exact b

end YoungWu.Angle.RA
namespace YoungWu.Angle.RA

noncomputable def costDeriv (f : 𝓢(ℝ, ℂ)) : ℝ :=
  (∫ t : ℝ, ‖t‖^3 * ‖deriv f t‖) / 6

noncomputable def costTwo (f : 𝓢(ℝ, ℂ)) : ℝ :=
  (∫ t : ℝ, ‖t‖^2 * ‖f t‖) / 2

theorem costDeriv_nonneg (f : 𝓢(ℝ, ℂ)) : 0 ≤ costDeriv f :=
  div_nonneg (integral_nonneg (fun _ => by positivity)) (by norm_num)

theorem costTwo_nonneg (f : 𝓢(ℝ, ℂ)) : 0 ≤ costTwo f :=
  div_nonneg (integral_nonneg (fun _ => by positivity)) (by norm_num)

theorem dCos_norm {a X : ℝ} (ap : 0 < a) (xp : 0 ≤ X) (t : ℝ) :
    ‖dCos a X t‖ ≤ X*a^3/6 * ‖t‖^3 := by
  rw [dCos, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  apply (abs_cos_sub_cos_le ..).trans
  rw [← mul_sub, abs_mul, abs_of_nonneg xp]
  apply (mul_le_mul_of_nonneg_left (abs_sub_sin_le _) xp).trans_eq
  rw [abs_mul, abs_of_pos ap, mul_pow, Real.norm_eq_abs t]
  ring

theorem sin_parts_bound (f : 𝓢(ℝ, ℂ)) {a X : ℝ} (ap : 0 < a) (xp : 0 < X) :
    ‖∫ t : ℝ, dSin a X t * f t‖ ≤ a^2 * costDeriv f := by
  let g := SchwartzMap.derivCLM ℝ ℂ f
  apply (mul_le_mul_iff_right₀ (show 0 < X*a by positivity)).mp
  rw [show X*a * ‖∫ t : ℝ, dSin a X t * f t‖ =
      ‖((X*a : ℝ):ℂ) * ∫ t : ℝ, dSin a X t * f t‖ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos xp ap)],
    ← parts]
  apply (norm_integral_le_integral_norm _).trans
  rw [show X*a * (a^2 * costDeriv f) =
      X*a^3/6 * ∫ t : ℝ, ‖t‖^3 * ‖deriv f t‖ by unfold costDeriv; ring,
    ← integral_const_mul]
  apply integral_mono (cos_product g a X).norm ((g.integrable_pow_mul volume 3).const_mul _)
  intro t
  dsimp only
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (dCos_norm ap xp.le t) (norm_nonneg _)

noncomputable def tilt (a X t : ℝ) : ℂ :=
  (((cos (a*t) - 1 : ℝ):ℂ)) * (sin (X*sin (a*t)) : ℂ)

theorem tilt_int (f : 𝓢(ℝ, ℂ)) (a X : ℝ) :
    Integrable (fun t => tilt a X t * f t) := by
  refine bounded_product f (by unfold tilt; fun_prop) fun t => ?_
  rw [tilt, norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (sine_unit _)).trans
  rw [Complex.ofReal_sub, Complex.ofReal_one]
  apply (norm_sub_le ..).trans
  rw [norm_one]
  exact (add_le_add (cos_unit _) le_rfl).trans_eq (by norm_num)

theorem tilt_bound (f : 𝓢(ℝ, ℂ)) (a X : ℝ) :
    ‖∫ t : ℝ, tilt a X t * f t‖ ≤ a^2 * costTwo f := by
  apply (norm_integral_le_integral_norm _).trans
  rw [show a^2 * costTwo f = a^2/2 * ∫ t : ℝ, ‖t‖^2 * ‖f t‖ by unfold costTwo; ring,
    ← integral_const_mul]
  apply integral_mono (tilt_int f a X).norm ((f.integrable_pow_mul volume 2).const_mul _)
  intro t
  dsimp only
  rw [norm_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [tilt, norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (sine_unit _)).trans
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (cos_le_one _)),
    Real.norm_eq_abs, sq_abs]
  have h : 1 - (a*t)^2/2 ≤ cos (a*t) := one_sub_sq_div_two_le_cos
  nlinarith only [h]

end YoungWu.Angle.RA
namespace YoungWu.Angle.RA

noncomputable def flatCost (f : 𝓢(ℝ, ℂ)) : ℝ :=
  (2*π)^2 * (costDeriv f + costTwo f)

noncomputable def price (B : 𝓢(ℝ, ℂ)) : ℝ :=
  sineCost (dualSine B) + flatCost (dualSine B)

theorem flatCost_nonneg (f : 𝓢(ℝ, ℂ)) : 0 ≤ flatCost f :=
  mul_nonneg (sq_nonneg _) (add_nonneg (costDeriv_nonneg f) (costTwo_nonneg f))

theorem price_nonneg (B : 𝓢(ℝ, ℂ)) : 0 ≤ price B := add_nonneg (sineCost_nonneg _) (flatCost_nonneg _)

theorem gap_eq (f : 𝓢(ℝ, ℂ)) (K : ℕ) (X : ℝ) :
    sineOf f (X/K) - curved f K X =
      (∫ t : ℝ, dSin (2*π/K) X t * f t) + ∫ t : ℝ, tilt (2*π/K) X t * f t := by
  have u := sine_int f (g := fun t => 2*π*t*(X/K)) (by fun_prop)
  have v := sine_int f (g := fun t => X*sin (2*π*t/K)) (by fun_prop)
  rw [sineOf, curved, ← integral_sub u v, ← integral_add (sin_product f _ _) (tilt_int f _ _)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [dSin, tilt, Complex.ofReal_sub, Complex.ofReal_one]
  rw [show 2*π*t*(X/K) = X*(2*π/K*t) by ring,
    show 2*π*t/K = 2*π/K*t by ring]
  ring

theorem curved_uniform (f : 𝓢(ℝ, ℂ)) {K : ℕ} (kp : 0 < K) {X : ℝ} (xp : 0 ≤ X) :
    ‖sineOf f (X/K) - curved f K X‖ ≤ flatCost f / (K : ℝ)^2 := by
  rcases xp.eq_or_lt with h|h
  · apply (curved_gap f K xp).trans
    rw [← h, mul_zero, zero_div]
    exact div_nonneg (flatCost_nonneg _) (sq_nonneg _)
  rw [gap_eq]
  apply (norm_add_le ..).trans
  apply (add_le_add (sin_parts_bound f (by positivity : 0 < 2*π/K) h)
    (tilt_bound f (2*π/K) X)).trans_eq
  rw [flatCost]
  ring

variable {K : ℕ} {B : 𝓢(ℝ, ℂ)} {X : ℝ}

theorem reverse_uniform (ib : Inside B) (kp : 0 < K) (xp : 0 ≤ X) :
    ‖B (X/K) - synthesis B K X‖ ≤ flatCost (dualSine B) / (K : ℝ)^2 := by
  have h := curved_uniform (dualSine B) kp xp
  have a : 0 ≤ X/K := by positivity
  rw [sine_inv, ib _ (Or.inl (by linarith : -(X/K) < 4)), sub_zero] at h
  rw [synthesis_eq ib kp]
  exact h

theorem reverse_power (ib : Inside B) (kp : 0 < K) (xp : 0 ≤ X)
    {z : ℝ} (zp : 0 ≤ z) (zu : z ≤ 1) :
    ‖B (X/K) - synthesis B K X‖ ≤ price B * X^z / (K : ℝ)^(2+z) := by
  have pr := price_nonneg B
  have kr : 0 < (K:ℝ) := by positivity
  rw [rpow_add kr, rpow_two,
      show price B * X^z / ((K:ℝ)^2 * (K:ℝ)^z) =
         price B / (K:ℝ)^2 * (X / K)^z by rw [div_rpow xp kr.le]; ring]
  rcases le_total 1 (X/K) with s|s
  · apply (reverse_uniform ib kp xp).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_rpow s zp))
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sineCost_nonneg _)) (by positivity)
  have u : X/K ≤ (X/K)^z := by
    rcases xp.eq_or_lt with e|e
    · rw [← e, zero_div]
      exact Real.rpow_nonneg (by norm_num) _
    simpa using rpow_le_rpow_of_exponent_ge (by positivity : 0 < X/K) s zu
  apply (YoungWu.Angle.reverse ib kp xp).trans
  rw [show sineCost (dualSine B) * X / (K:ℝ)^3 =
      (sineCost (dualSine B) / (K:ℝ)^2) * (X/K) by ring]
  exact mul_le_mul
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right (flatCost_nonneg _)) (by positivity))
    u (by positivity) (by positivity)

end YoungWu.Angle.RA
end

-- RAWeil
section
open Finset Real YoungWu.Divided

namespace YoungWu.Angle.RA

variable {a b c : ℕ}

theorem kl_divisor (cp : 0 < c) (a b : ℕ) :
    ‖kl c a b‖ ≤ (c.divisors.card : ℝ) * √(c.gcd b) * √c := by
  let _ : NeZero c := ⟨cp.ne'⟩
  rw [kl, dite_eq_right cp.ne', Erdos287.MaassPoincare.kloostermanSum_eq_project,
    Erdos287.Kloosterman.sum_intCast]
  simp only [Int.cast_natCast]
  have h := Erdos287.Kloosterman.completeKloosterman_weil_zmod c (a : ZMod c) (b : ℤ)
  simp only [Int.natAbs_natCast] at h
  apply h.trans
  have g : c.gcd ((a : ZMod c).val.gcd b) ≤ c.gcd b :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b cp)
      (Nat.dvd_gcd (Nat.gcd_dvd_left c _) ((Nat.gcd_dvd_right c _).trans
        (Nat.gcd_dvd_right _ b)))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr g)) (by positivity))
    (by positivity)

noncomputable def seriesWeight (n : ℕ) : ℝ := 1 / (n : ℝ) ^ (21/20 : ℝ)

noncomputable def major (b c : ℕ) : ℝ := seriesWeight (c / c.gcd b)

theorem series_summable : Summable seriesWeight :=
  Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 21/20)

theorem major_nonneg (b c : ℕ) : 0 ≤ major b c := by
  unfold major seriesWeight
  positivity

theorem major_range (bp : 0 < b) (N : ℕ) :
    (∑ c ∈ range N, major b c) ≤ b.divisors.card * ∑' n, seriesWeight n := by
  let e (c : ℕ) := (c.gcd b, c / c.gcd b)
  have d (c : ℕ) : (e c).1 * (e c).2 = c := Nat.mul_div_cancel' (Nat.gcd_dvd_left c b)
  have u : (∑ c ∈ range N, major b c) ≤
      ∑ q ∈ b.divisors ×ˢ range N, seriesWeight q.2 := by
    refine sum_le_sum_of_injOn e ?_ ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => by unfold seriesWeight; positivity)
    · intro i _ j _ he
      exact (d i).symm.trans ((congrArg (fun z : ℕ × ℕ => z.1*z.2) he).trans (d j))
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right c b, bp.ne'⟩,
        mem_range.mpr ((Nat.div_le_self _ _).trans_lt (mem_range.mp hc))⟩
  apply u.trans
  simp only [sum_product, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (series_summable.sum_le_tsum _ (fun _ _ => by unfold seriesWeight; positivity))
    (by positivity)

theorem major_sum (bp : 0 < b) :
    Summable (major b) ∧ (∑' c, major b c) ≤ b.divisors.card * ∑' n, seriesWeight n :=
  ⟨summable_of_sum_range_le (major_nonneg b) (major_range bp),
    Real.tsum_le_of_sum_range_le (major_nonneg b) (major_range bp)⟩

theorem major_gcd (cp : 0 < c) (b : ℕ) :
    √(c.gcd b) / (c : ℝ) ^ (21/20 : ℝ) ≤ major b c := by
  let g := c.gcd b
  have gp : (1 : ℝ) ≤ g := by exact_mod_cast Nat.gcd_pos_of_pos_left b cp
  have hp : 0 < (g : ℝ) := lt_of_lt_of_le zero_lt_one gp
  have r : (↑(c / g) : ℝ) = (c:ℝ) / g := by
    rw [eq_div_iff hp.ne', ← Nat.cast_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left c b)]
  change √(g : ℝ) / (c:ℝ) ^ (21/20 : ℝ) ≤ 1 / (↑(c / g) : ℝ) ^ (21/20 : ℝ)
  rw [r, Real.div_rpow (by positivity) hp.le, one_div_div, sqrt_eq_rpow]
  exact div_le_div_of_nonneg_right
    (rpow_le_rpow_of_exponent_le gp (by norm_num)) (by positivity)

theorem kl_budget :
    ∃ V : ℝ, 0 < V ∧ ∀ {c : ℕ}, 0 < c → ∀ a b : ℕ,
      ‖kl c a b‖ / c / (c : ℝ) ^ (3/5 : ℝ) ≤ V * major b c := by
  obtain ⟨V, vp, v⟩ := divisor_uniform (show (0:ℝ) < 1/20 by norm_num)
  refine ⟨V+1, by positivity, fun {c} cp a b => ?_⟩
  have cr : 0 < (c : ℝ) := by positivity
  have dc : (c.divisors.card : ℝ) ≤ (V+1) * (c : ℝ) ^ (1/20 : ℝ) :=
    (v c c cp le_rfl).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  calc
    _ ≤ (((V+1) * (c:ℝ) ^ (1/20:ℝ) * √(c.gcd b) * √c) / c) / (c:ℝ) ^ (3/5:ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply div_le_div_of_nonneg_right _ cr.le
      exact (kl_divisor cp a b).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right dc (by positivity)) (by positivity))
    _ = (V+1) * (√(c.gcd b) / (c : ℝ) ^ (21/20 : ℝ)) := by
      have e : (c:ℝ) ^ (1/20:ℝ) * √c * (c:ℝ) ^ (21/20:ℝ) =
          (c:ℝ) * (c:ℝ) ^ (3/5:ℝ) := by
        rw [sqrt_eq_rpow, ← rpow_add cr, ← rpow_add cr,
          show (1/20:ℝ)+1/2+21/20 = 1+3/5 by norm_num, rpow_add cr, rpow_one]
      calc
        _ = (V+1) * (√(c.gcd b) / (c : ℝ) ^ (21/20 : ℝ)) *
            (((c:ℝ) ^ (1/20:ℝ) * √c * (c:ℝ) ^ (21/20:ℝ)) /
             ((c:ℝ) * (c:ℝ) ^ (3/5:ℝ))) := by field_simp
        _ = _ := by rw [e, div_self (by positivity), mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (major_gcd cp b) (by positivity)

end YoungWu.Angle.RA
end

-- AngleTone
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle

theorem gate_price {D:ℕ} (dd:0< D) {B:ℝ} {f:ℝ→ℂ} (h:∀t, ‖f t‖≤ B*‖gate D t‖^2):
    ‖(2*(π:ℂ))⁻¹ * ∫ t in -π..π, f t‖ ≤ B/D:=by
  have b : Continuous (fun t=> B*‖gate D t‖^2) :=
    continuous_const.mul ((gate_cont D).norm.pow 2)
  rw [norm_mul,norm_inv,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos pi_pos]
  have v:‖∫ t in -π..π,f t‖≤∫ t in -π..π,B*‖gate D t‖^2:=
    intervalIntegral.norm_integral_le_of_norm_le (neg_le_self pi_pos.le)
      (ae_of_all _ (fun t _=> h t)) (b.intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul,gate_mass dd] at v
  apply (mul_le_mul_of_nonneg_left v (by positivity:(0:ℝ)≤(2*π)⁻¹)).trans_eq
  have:=pi_pos
  field_simp

theorem avgJ_decay (s:ℕ) :
    ∃ B:ℝ, 0< B ∧ ∀ {K D:ℕ},0< D→3*s<2*K-1→ ∀ X:ℝ, 0≤ X→
      ‖avgJ K D (2*s+2) X‖≤ B*(3*K+1:ℝ)*(X/D^2)^s / D:=by
  obtain ⟨B,bp,h⟩:=two_end s
  refine ⟨B,bp,?_⟩
  intro K D dd sk X xp
  obtain ⟨b,hb⟩:=h X xp
  rw [avgJ_drop D _ X b sk]
  apply gate_price dd
  intro t
  rw [norm_mul]
  have e:=hb (sin t) ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩
  have v:=(pulse_simple (show 0< K by omega) dd s t).2
  apply (mul_le_mul_of_nonneg_left e (norm_nonneg _)).trans
  rw [←mul_assoc,mul_comm ‖_‖,mul_assoc]
  apply (mul_le_mul_of_nonneg_left v (by positivity:(0:ℝ)≤ B*X^s)).trans_eq
  rw [div_eq_mul_inv,mul_pow,←inv_pow,pow_mul]
  ring

end YoungWu.Angle
end

-- AngleSeries
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided

noncomputable def ray (a b c:ℕ):ℝ:=4*π*sqrt ((a:ℝ)*b)/c

noncomputable def arc (K D s a b c:ℕ):ℂ:=
  kl c a b * ((2*π/(c:ℝ):ℝ):ℂ) * avgJ K D (2*s+2) (ray a b c)

noncomputable def series (K D s a b:ℕ):ℂ:= ∑' c:ℕ, arc K D s a b c

theorem arc_window (K D s a b c:ℕ):
    arc K D s a b c=window K D (2*s+2) (fun w=> term w a b c):=by
  simp only [arc,term,avgJ,ray,window_mul]

theorem arc_sum {K:ℕ} (hk:2≤ K) (D s a b:ℕ):
    HasSum (arc K D s a b) (window K D (2*s+2) (fun w=>∑' c:ℕ, term w a b c)):=by
  have h (w:ℕ) (hw:w∈band K D (2*s+2)):
      HasSum (fun c=> term w a b c*wt K D (2*s+2) w)
        ((∑' c,term w a b c)*wt K D (2*s+2) w):=
    (term_summable (hk.trans (mem_Icc.mp hw).1) a b).hasSum.mul_right _
  have u:(arc K D s a b)=(fun c=>∑ w∈band K D (2*s+2),
      term w a b c*wt K D (2*s+2) w):=by
    funext c
    rw [arc_window,expand]
  rw [u,expand]
  exact hasSum_sum h

theorem arc_summable {K:ℕ} (hk:2≤ K) (D s a b:ℕ):
    Summable (arc K D s a b):=(arc_sum hk D s a b).summable

theorem pet_window {K D:ℕ} (hk:2≤ K) (dd:0< D) (s a b:ℕ):
    window K D (2*s+2) (fun w=> pet w a b)=
      (if a=b then ((3*K+1:ℕ):ℂ) else 0) +series K D s a b:=by
  rw [series,(arc_sum hk D s a b).tsum_eq]
  have e:(if a=b then ((3*K+1:ℕ):ℂ) else 0)=
      window K D (2*s+2) (fun _=> if a=b then 1 else 0):=by
    split
    next => rw [window_one K dd]
    next => simp [expand]
  rw [e]
  simp only [pet,expand,add_mul,sum_add_distrib]

theorem ray_square (p a c:ℕ) : ray a (p^2) c=4*π*p*sqrt a/c:=by
  simp only [ray,Nat.cast_pow,sqrt_mul (Nat.cast_nonneg _),sqrt_sq (Nat.cast_nonneg _)]
  ring

theorem arc_zero (K D s a b:ℕ):arc K D s a b 0=0:=by simp [arc]

end YoungWu.Angle
end

-- RAGeometry
section
open MeasureTheory Finset Real
open scoped SchwartzMap

namespace YoungWu.Angle.RA

open YoungWu.Divided

noncomputable def geometric (a b K : ℕ) (B : ℝ → ℂ) (c : ℕ) : ℂ :=
  kl c a b * ((2*π/(c:ℝ):ℝ):ℂ) * B (ray a b c/K)

noncomputable def spectral (a b K : ℕ) (B : ℝ → ℂ) : ℂ :=
  ∑ w ∈ Icc (2*K) (4*K), coef B K w * pet w a b

noncomputable def errorTerm (a b K : ℕ) (B : ℝ → ℂ) (c : ℕ) : ℂ :=
  geometric a b K B c -
    ∑ w ∈ Icc (2*K) (4*K), coef B K w * term w a b c

noncomputable def row (a b K : ℕ) (B : 𝓢(ℝ, ℂ)) : ℝ :=
  2*π * (4*π)^(3/5:ℝ) * price B * ((a:ℝ)*b)^(3/10:ℝ) / (K:ℝ)^(13/5:ℝ)

variable {K a b c : ℕ} {B : 𝓢(ℝ, ℂ)}

theorem row_nonneg (a b K : ℕ) (B : 𝓢(ℝ, ℂ)) : 0 ≤ row a b K B := by
  have p := price_nonneg B
  unfold row
  positivity

theorem errorTerm_eq (a b K : ℕ) (B : ℝ → ℂ) (c : ℕ) :
    errorTerm a b K B c = kl c a b * ((2*π/(c:ℝ):ℝ):ℂ) *
      (B (ray a b c/K) - synthesis B K (ray a b c)) := by
  rw [errorTerm, geometric, synthesis, mul_sub, mul_sum]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [term, ray]
  ring

theorem ray_power (a b c : ℕ) :
    (ray a b c)^(3/5:ℝ) =
      (4*π)^(3/5:ℝ) * ((a:ℝ)*b)^(3/10:ℝ) / (c:ℝ)^(3/5:ℝ) := by
  rw [ray, div_rpow (by positivity) (by positivity), Real.mul_rpow
    (by positivity) (by positivity), sqrt_eq_rpow, ← rpow_mul (by positivity),
    show (1/2:ℝ)*(3/5) = 3/10 by norm_num]

theorem errorTerm_bound (ib : Inside B) (kp : 0 < K) (a b c : ℕ) :
    ‖errorTerm a b K B c‖ ≤ row a b K B * (‖kl c a b‖ / c / (c:ℝ)^(3/5:ℝ)) := by
  rw [errorTerm_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have h := reverse_power ib kp (show 0 ≤ ray a b c by unfold ray; positivity)
    (show (0:ℝ) ≤ 3/5 by norm_num) (by norm_num)
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖kl c a b‖ * (2*π/(c:ℝ)))).trans_eq
  rw [ray_power, row, show (2:ℝ)+3/5 = 13/5 by norm_num]
  ring

theorem errorTerm_major :
    ∃ V : ℝ, 0 < V ∧ ∀ {K : ℕ} {B : 𝓢(ℝ, ℂ)}, Inside B → 0 < K →
      ∀ a b c : ℕ, ‖errorTerm a b K B c‖ ≤ V * row a b K B * major b c := by
  obtain ⟨V, vp, h⟩ := kl_budget
  refine ⟨V, vp, fun {K B} ib kp a b c => ?_⟩
  have nn := row_nonneg a b K B
  apply (errorTerm_bound ib kp a b c).trans
  rw [mul_comm V, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ nn
  rcases Nat.eq_zero_or_pos c with z|cp
  · rw [z, Nat.cast_zero, div_zero, zero_div]
    exact mul_nonneg vp.le (major_nonneg ..)
  exact h cp a b

theorem geometric_hasSum (kp : 0 < K) (ab : a ≠ b)
    (s : Summable (errorTerm a b K B)) :
    HasSum (geometric a b K B) ((∑' c, errorTerm a b K B c) + spectral a b K B) := by
  have h (w : ℕ) (hw : w ∈ Icc (2*K) (4*K)) :
      HasSum (fun c => coef B K w * term w a b c) (coef B K w * pet w a b) := by
    have k := (mem_Icc.mp hw).1
    rw [pet, ite_eq_right ab, zero_add]
    exact (term_summable (by omega) _ _).hasSum.mul_left _
  refine (s.hasSum.add (hasSum_sum h)).congr_fun ?_
  intro c
  simp only [errorTerm, sub_add_cancel]

theorem geometry_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b K : ℕ} {B : 𝓢(ℝ, ℂ)}, Inside B → 0 < K → 0 < b →
      a ≠ b → Summable (geometric a b K B) ∧
      ‖(∑' c, geometric a b K B c) - spectral a b K B‖ ≤
        C * price B * ((a:ℝ)*b)^(3/10:ℝ) * b.divisors.card / (K:ℝ)^(13/5:ℝ) := by
  obtain ⟨V, vp, h⟩ := errorTerm_major
  let Z := ∑' n, seriesWeight n
  have zn : 0 ≤ Z := tsum_nonneg fun _ => by unfold seriesWeight; positivity
  refine ⟨V * 2 * π * (4*π)^(3/5:ℝ) * (1+Z), by positivity, ?_⟩
  intro a b K B ib kp bp ab
  obtain ⟨s, u⟩ := major_sum bp
  have sm := s.mul_left (V * row a b K B)
  have e := Summable.of_norm_bounded sm (h ib kp a b)
  have geo := geometric_hasSum kp ab e
  refine ⟨geo.summable, ?_⟩
  rw [geo.tsum_eq, add_sub_cancel_right]
  apply (norm_tsum_le_tsum_norm e.norm).trans
  apply (e.norm.tsum_le_tsum (h ib kp a b) sm).trans
  rw [tsum_mul_left]
  have pn := row_nonneg a b K B
  have zz : (∑' c, major b c) ≤ b.divisors.card * (1+Z) := u.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  apply (mul_le_mul_of_nonneg_left zz (mul_nonneg vp.le pn)).trans_eq
  rw [row]
  ring

end YoungWu.Angle.RA
end

-- RAUniform
section
open MeasureTheory Real Filter
open scoped SchwartzMap FourierTransform Topology ContDiff

namespace YoungWu.Angle.RA

variable {B : 𝓢(ℝ, ℂ)} {M : ℝ} {m n : ℕ}

def Cfive (f : ℝ → ℂ) (M : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ 5 → ∀ x : ℝ, x ∈ Set.Icc (4:ℝ) 7 → ‖iteratedDeriv n f x‖ ≤ M

theorem outside_zero {f : ℝ → ℂ} (ib : Inside f) {x : ℝ} (h : x ∉ Set.Icc (4:ℝ) 7) :
    f =ᶠ[𝓝 x] (fun _ => (0:ℂ)) := by
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with t ht
  exact ib t (by simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at ht; exact ht)

theorem outside_deriv {f : ℝ → ℂ} (ib : Inside f) (n : ℕ) {x : ℝ}
    (h : x ∉ Set.Icc (4:ℝ) 7) : iteratedDeriv n f x = 0 := by
  rw [(outside_zero ib h).iteratedDeriv_eq n, iteratedDeriv_const, ite_self]

theorem integral_major {g : ℝ → ℝ} {R : ℝ} (h : Integrable g)
    (b : ∀ t, (1+t^2)*g t ≤ R) : (∫ t : ℝ, g t) ≤ π*R := by
  rw [← integral_univ_inv_one_add_sq, ← integral_mul_const]
  refine integral_mono h (integrable_inv_one_add_sq.mul_const R) fun t => ?_
  exact (le_inv_mul_iff₀ (show 0 < 1+t^2 by positivity)).mpr (b t)

theorem input_integral (ib : Inside B) (mn : 0 ≤ M) (h : Cfive B M)
    (hm : m ≤ 1) (hn : n ≤ 5) :
    (∫ x : ℝ, ‖x‖^m * ‖iteratedFDeriv ℝ n B x‖) ≤ π * (350*M) := by
  apply integral_major (B.integrable_pow_mul_iteratedFDeriv volume m n)
  intro x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  by_cases hx : x ∈ Set.Icc (4:ℝ) 7
  · obtain ⟨lo,hi⟩ := hx
    have a : ‖x‖ ^ m ≤ 7 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x)]
      exact (pow_le_pow_right₀ (by linarith : 1 ≤ x) hm).trans (by simpa)
    have b : 1+x^2 ≤ 50 := by nlinarith only [lo,hi]
    calc
      _ ≤ 50 * (7*M) := mul_le_mul b
        (mul_le_mul a (h n hn x ⟨lo,hi⟩) (norm_nonneg _) (by norm_num))
        (by positivity) (by norm_num)
      _ = _ := by ring
  · rw [outside_deriv ib n hx, norm_zero, mul_zero, mul_zero]
    positivity

noncomputable def freqConst : ℝ := (2*π) * 4^5 * 12 * (π*350)

theorem freqConst_pos : 0 < freqConst := by unfold freqConst; positivity

theorem fourier_bound (ib : Inside B) (mn : 0 ≤ M) (h : Cfive B M)
    (hm : m ≤ 1) (hn : n ≤ 5) (x : ℝ) :
    ‖x‖^n * ‖iteratedDeriv m (𝓕 B : 𝓢(ℝ,ℂ)) x‖ ≤ freqConst*M := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, SchwartzMap.fourier_coe]
  apply (Real.pow_mul_norm_iteratedFDeriv_fourier_le
    (K := ⊤) (k := m) (n := n) (B.smooth ⊤)
    (fun k j _ _ => B.integrable_pow_mul_iteratedFDeriv volume k j) le_top le_top x).trans
  let S := Finset.range (m+1) ×ˢ Finset.range (n+1)
  have card : (S.card : ℝ) ≤ 12 := by
    rw [show S.card = (m+1)*(n+1) by simp [S]]
    exact_mod_cast (show (m+1)*(n+1) ≤ 12 by nlinarith)
  have a : (2*π)^m ≤ 2*π :=
    (pow_le_pow_right₀ (by linarith [Real.pi_gt_three] : 1 ≤ 2*π) hm).trans_eq (pow_one _)
  have b : (2*(m:ℝ)+2)^n ≤ (4:ℝ)^5 := by
    have mr : (m:ℝ) ≤ 1 := by exact_mod_cast hm
    exact (pow_le_pow_left₀ (by positivity) (by linarith : 2*(m:ℝ)+2 ≤ 4) n).trans
      (pow_le_pow_right₀ (by norm_num) hn)
  have c : (∑ p ∈ S, ∫ v : ℝ, ‖v‖^p.1 * ‖iteratedFDeriv ℝ p.2 B v‖) ≤
      12*(π*(350*M)) := by
    apply le_trans (b := ∑ _ ∈ S, π*(350*M))
    · apply Finset.sum_le_sum
      intro p hp
      simp only [S, Finset.mem_product, Finset.mem_range] at hp
      exact input_integral ib mn h (by omega) (by omega)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right card (by positivity)
  refine (mul_le_mul (mul_le_mul a b (by positivity) (by positivity)) c
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity)
    (by positivity)).trans_eq ?_
  unfold freqConst
  ring

theorem dual_bound (ib : Inside B) (mn : 0 ≤ M) (h : Cfive B M)
    (hm : m ≤ 1) (hn : n ≤ 5) (x : ℝ) :
    ‖x‖^n * ‖iteratedDeriv m (dualSine B) x‖ ≤ 2 * (freqConst*M) := by
  change ‖x‖^n * ‖iteratedDeriv m (fun u => 2*Complex.I * (𝓕 B : 𝓢(ℝ,ℂ)) u) x‖ ≤ _
  rw [iteratedDeriv_const_mul_field, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat,
    mul_one, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (fourier_bound ib mn h hm hn x) (by norm_num)

theorem dual_integral (ib : Inside B) (mn : 0 ≤ M) (h : Cfive B M)
    (hm : m ≤ 1) (hn : n ≤ 3) :
    (∫ x : ℝ, ‖x‖^n * ‖iteratedDeriv m (dualSine B) x‖) ≤ π * (4 * (freqConst*M)) := by
  have hi := (dualSine B).integrable_pow_mul_iteratedFDeriv volume n m
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hi
  apply integral_major hi
  intro x
  have e : ‖x‖^(n+2) = x^2 * ‖x‖^n := by rw [pow_add, Real.norm_eq_abs, sq_abs, mul_comm]
  have d := dual_bound ib mn h hm (by omega : n+2 ≤ 5) x
  rw [e] at d
  nlinarith only [d, dual_bound ib mn h hm (by omega : n ≤ 5) x]

theorem price_five :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : 𝓢(ℝ, ℂ)} {M : ℝ}, Inside B → 0 ≤ M → Cfive B M →
      price B ≤ C*M := by
  have fp := freqConst_pos
  refine ⟨((2*π)^3/6+(2*π)^2*(1/6+1/2))*π*4*freqConst, by positivity, ?_⟩
  intro B M ib mn h
  have a := dual_integral ib mn h (le_refl 1) (le_refl 3)
  have b := dual_integral ib mn h (Nat.zero_le 1) (le_refl 3)
  have c := dual_integral ib mn h (Nat.zero_le 1) (by decide : 2 ≤ 3)
  rw [iteratedDeriv_one] at a
  rw [iteratedDeriv_zero] at b c
  unfold price sineCost flatCost costDeriv costTwo
  apply (add_le_add (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (2*π)^3/6))
    (mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right a (by norm_num : (0:ℝ) ≤ 6))
                  (div_le_div_of_nonneg_right c (by norm_num : (0:ℝ) ≤ 2)))
      (sq_nonneg (2*π)))).trans_eq
  ring

end YoungWu.Angle.RA

open Real
open scoped SchwartzMap ContDiff

namespace YoungWu.Angle.RA

variable {B : 𝓢(ℝ, ℂ)} {M t : ℝ} {f : ℝ → ℂ}

noncomputable def theta (f : ℝ → ℂ) (x : ℝ) : ℂ := (x:ℂ) * deriv f x

theorem theta_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (theta f) :=
  Complex.ofRealCLM.contDiff.mul (contDiff_infty_iff_deriv.mp hf).2

theorem theta_exp (hf : ContDiff ℝ ∞ f) :
    theta f ∘ exp = deriv (f ∘ exp) := by
  ext x : 1
  have h := ((contDiff_infty_iff_deriv.mp hf).1 (exp x)).hasDerivAt.scomp x (hasDerivAt_exp x)
  rw [h.deriv, Complex.real_smul]
  rfl

theorem iterated_diff (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    Differentiable ℝ (iteratedDeriv n f) := by
  rw [iteratedDeriv_eq_iterate]
  exact (contDiff_infty_iff_deriv.mp (hf.iterate_deriv n)).1

theorem theta_deriv (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (theta f) =
      fun x : ℝ => (x:ℂ) * iteratedDeriv (n+1) f x + (n:ℂ) * iteratedDeriv n f x := by
  induction n with
  | zero =>
    simp [iteratedDeriv_one]
    rfl
  | succ n ih =>
    rw [iteratedDeriv_succ (f := theta f), ih]
    funext x
    have a : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 x := by
      simpa using (hasDerivAt_id' x).ofReal_comp
    have b := (iterated_diff hf (n+1) x).hasDerivAt
    have c := (iterated_diff hf n x).hasDerivAt
    apply ((a.mul b).add (c.const_mul (n:ℂ))).deriv.trans
    rw [← iteratedDeriv_succ, ← iteratedDeriv_succ, Nat.cast_succ]
    ring

theorem from_log_point (n : ℕ) (tp : 1 ≤ exp t)
    (hf : ContDiff ℝ ∞ f) (h : ∀ j : ℕ, j ≤ n → ‖iteratedDeriv j (f ∘ exp) t‖ ≤ M) :
    ‖iteratedDeriv n f (exp t)‖ ≤ (n.factorial:ℝ)*M := by
  induction n generalizing f with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    have a := ih hf (fun j hj => h j (by omega))
    have b := ih (theta_smooth hf) (fun j hj => by
      rw [theta_exp hf, ← iteratedDeriv_succ']
      exact h _ (by omega))
    have e : (↑(exp t) : ℂ) * iteratedDeriv (n+1) f (exp t) =
        iteratedDeriv n (theta f) (exp t) - (n:ℂ) * iteratedDeriv n f (exp t) := by
      rw [theta_deriv hf]
      simp
    calc
      _ ≤ ‖(↑(exp t) : ℂ) * iteratedDeriv (n+1) f (exp t)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact le_mul_of_one_le_left (norm_nonneg _) tp
      _ ≤ _ := by
        rw [e]
        apply (norm_sub_le ..).trans
        rw [norm_mul, Complex.norm_natCast]
        apply (add_le_add b (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _))).trans_eq
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        ring

def logFive (F : ℝ → ℂ) (M : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ 5 → ∀ t ∈ Set.Icc (log 4) (log 7), ‖iteratedDeriv n F t‖ ≤ M

theorem five_of_log (hf : ContDiff ℝ ∞ f) (mn : 0 ≤ M) (h : logFive (f ∘ exp) M) :
    Cfive f (120*M) := by
  intro n hn x hx
  obtain ⟨lo,hi⟩ := hx
  have xp : 0 < x := by linarith
  have l : log x ∈ Set.Icc (log 4) (log 7) :=
    ⟨log_le_log (by norm_num) lo, log_le_log xp hi⟩
  have r := from_log_point n (t := log x) (by rw [exp_log xp]; linarith) hf
    (fun j hj => h j (by omega) _ l)
  rw [exp_log xp] at r
  apply r.trans
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.factorial_le hn).trans (show Nat.factorial 5 ≤ 120 by decide)) mn

theorem price_log :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : 𝓢(ℝ, ℂ)} {M : ℝ}, Inside B → 0 ≤ M →
      logFive (B ∘ exp) M → price B ≤ C*M := by
  obtain ⟨C, cp, h⟩ := price_five
  refine ⟨C*120, by positivity, ?_⟩
  intro B M ib mn hh
  rw [mul_assoc]
  exact h ib (by positivity) (five_of_log (B.smooth ⊤) mn hh)

end YoungWu.Angle.RA
end

-- RALog
section
open Real Finset
open scoped SchwartzMap ContDiff

namespace YoungWu.Angle.RA

variable {b : 𝓢(ℝ, ℂ)} {f g W G : ℝ → ℂ} {M N : ℝ}

theorem smooth_to_order (hf : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ n f :=
  hf.of_le (mod_cast le_top)

theorem logFive.mul (h : logFive f M) (h' : logFive g N)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (mp : 0 ≤ M) (np : 0 ≤ N) :
    logFive (f*g) (32*M*N) := by
  intro n hn x hx
  rw [iteratedDeriv_mul (smooth_to_order hf n).contDiffAt (smooth_to_order hg n).contDiffAt]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ i ∈ range (n+1), (n.choose i:ℝ)*M*N := by
      apply sum_le_sum
      intro i hi
      have lo := mem_range.mp hi
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h i (by omega) x hx) (by positivity))
        (h' (n-i) (by omega) x hx) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      have e : (2:ℕ)^n ≤ 32 := (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans (by decide)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast e : ((2 ^ n:ℕ):ℝ) ≤ 32) mp) np

theorem logFive_of_smooth (hf : ContDiff ℝ ∞ f) : ∃ M : ℝ, 0 < M ∧ logFive f M := by
  have h (n : ℕ) : ∃ C : ℝ, ∀ t ∈ Set.Icc (log 4) (log 7), ‖iteratedDeriv n f t‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn (smooth_to_order hf n).continuous_iteratedDeriv'.continuousOn
  choose A ha using h
  refine ⟨1+∑ j ∈ range 6, |A j|, by positivity, ?_⟩
  intro n hn t ht
  exact ((ha n t ht).trans (le_abs_self _)).trans
    ((single_le_sum (f := fun j => |A j|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (by omega : n < 6))).trans (le_add_of_nonneg_left zero_le_one))

theorem log_packet_smooth (ib : Inside b) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => b x * f (log x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Set.Icc (4:ℝ) 7
  · have xp : x ≠ 0 := by linarith [hx.1]
    exact (b.contDiffAt ⊤).mul (hf.contDiffAt.comp x (contDiffAt_log.mpr xp))
  · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [outside_zero ib hx] with y hy
    simp [hy]

theorem log_packet_compact (ib : Inside b) (f : ℝ → ℂ) :
    HasCompactSupport (fun x => b x * f (log x)) := by
  refine HasCompactSupport.intro' (isCompact_Icc : IsCompact (Set.Icc (4:ℝ) 7)) isClosed_Icc ?_
  intro x hx
  rw [(outside_zero ib hx).eq_of_nhds, zero_mul]

noncomputable def logPacket (ib : Inside b) (hf : ContDiff ℝ ∞ f) : 𝓢(ℝ, ℂ) :=
  (log_packet_compact ib f).toSchwartzMap (log_packet_smooth ib hf)

@[simp] theorem logPacket_apply (ib : Inside b) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    logPacket ib hf x = b x * f (log x) := rfl

theorem logPacket_inside (ib : Inside b) (hf : ContDiff ℝ ∞ f) :
    Inside (logPacket ib hf) := by
  intro x hx
  rw [logPacket_apply, ib _ hx, zero_mul]

theorem logPacket_price (ib : Inside b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {M : ℝ},
      0 ≤ M → logFive f M → price (logPacket ib hf) ≤ C*M := by
  obtain ⟨C, cp, h⟩ := price_log
  have bs : ContDiff ℝ ∞ (b ∘ exp) := (b.smooth ⊤).comp contDiff_exp
  obtain ⟨D, dp, hd⟩ := logFive_of_smooth bs
  refine ⟨C*(32*D), by positivity, ?_⟩
  intro f hf M mp H
  have e : logPacket ib hf ∘ exp = (b ∘ exp)*f := by
    funext t
    simp only [Function.comp_apply, logPacket_apply, log_exp, Pi.mul_apply]
  rw [mul_assoc]
  refine h (logPacket_inside ib hf) (by positivity) ?_
  rw [e]
  exact hd.mul H bs hf dp.le mp

end YoungWu.Angle.RA
namespace YoungWu.Angle.RA

variable {b : 𝓢(ℝ, ℂ)} {f g W G : ℝ → ℂ} {M N c₀ c₁ c₂ : ℝ}

noncomputable def plus (f : ℝ → ℂ) (c t : ℝ) : ℂ := f (c+2*t)
noncomputable def minus (f : ℝ → ℂ) (c t : ℝ) : ℂ := f (c-2*t)

theorem plus_smooth (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ContDiff ℝ ∞ (plus f c) :=
  hf.comp (show ContDiff ℝ ∞ (fun t : ℝ => c+2*t) by fun_prop)

theorem minus_smooth (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ContDiff ℝ ∞ (minus f c) :=
  hf.comp (show ContDiff ℝ ∞ (fun t : ℝ => c-2*t) by fun_prop)

theorem plus_deriv (hf : ContDiff ℝ ∞ f) (n : ℕ) (c t : ℝ) :
    iteratedDeriv n (plus f c) t = (2:ℝ)^n • iteratedDeriv n f (c+2*t) := by
  have e := (smooth_to_order hf n).comp
    (show ContDiff ℝ n (fun t : ℝ => c+t) by fun_prop)
  change iteratedDeriv n (fun y => (f ∘ (fun z : ℝ => c+z)) (2*y)) t = _
  rw [iteratedDeriv_comp_const_smul e]
  simp only [Function.comp_def, iteratedDeriv_comp_const_add]

theorem minus_deriv (hf : ContDiff ℝ ∞ f) (n : ℕ) (c t : ℝ) :
    iteratedDeriv n (minus f c) t = (2:ℝ)^n • ((-1:ℝ)^n • iteratedDeriv n f (c-2*t)) := by
  have e := (smooth_to_order hf n).comp
    (show ContDiff ℝ n (fun t : ℝ => c-t) by fun_prop)
  change iteratedDeriv n (fun y => (f ∘ (fun z : ℝ => c-z)) (2*y)) t = _
  rw [iteratedDeriv_comp_const_smul e]
  simp only [Function.comp_def, iteratedDeriv_comp_const_sub]

def ShortControl (W : ℝ → ℂ) (c M : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ 5 → ∀ t ∈ Set.Icc (log 4) (log 7), ‖iteratedDeriv n W (c-2*t)‖ ≤ M

def GapControl (G : ℝ → ℂ) (a b M : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ 5 → ∀ t ∈ Set.Icc (log 4) (log 7),
    ‖iteratedDeriv n G (a+2*t) - iteratedDeriv n G (b+2*t)‖ ≤ M

theorem short_five (hw : ContDiff ℝ ∞ W) (h : ShortControl W c₀ M) :
    logFive (minus W c₀) (32*M) := by
  intro n hn t ht
  rw [minus_deriv hw, norm_smul, norm_smul, norm_pow, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn).trans_eq (by norm_num))
    (h n hn t ht) (norm_nonneg _) (by norm_num)

theorem gap_five (hg : ContDiff ℝ ∞ G) (h : GapControl G c₁ c₂ N) :
    logFive (plus G c₁ - plus G c₂) (32*N) := by
  intro n hn t ht
  rw [iteratedDeriv_sub (smooth_to_order (plus_smooth hg _) n).contDiffAt
    (smooth_to_order (plus_smooth hg _) n).contDiffAt, plus_deriv hg, plus_deriv hg,
    ← smul_sub, norm_smul, norm_pow, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn).trans_eq (by norm_num))
    (h n hn t ht) (norm_nonneg _) (by norm_num)

noncomputable def window (ib : Inside b) (hw : ContDiff ℝ ∞ W) (hg : ContDiff ℝ ∞ G)
    (c₀ c₁ c₂ : ℝ) : 𝓢(ℝ, ℂ) :=
  logPacket ib ((minus_smooth hw c₀).mul ((plus_smooth hg c₁).sub (plus_smooth hg c₂)))

theorem window_apply (ib : Inside b) (hw : ContDiff ℝ ∞ W) (hg : ContDiff ℝ ∞ G)
    (c₀ c₁ c₂ y : ℝ) :
    window ib hw hg c₀ c₁ c₂ y =
      b y * W (c₀-2*log y) * (G (c₁+2*log y) - G (c₂+2*log y)) := by
  rw [mul_assoc]
  rfl

theorem window_inside (ib : Inside b) (hw : ContDiff ℝ ∞ W) (hg : ContDiff ℝ ∞ G)
    (c₀ c₁ c₂ : ℝ) : Inside (window ib hw hg c₀ c₁ c₂) :=
  logPacket_inside ib _

theorem window_price (ib : Inside b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {W G : ℝ → ℂ} (hw : ContDiff ℝ ∞ W) (hg : ContDiff ℝ ∞ G)
      {c₀ c₁ c₂ M N : ℝ}, 0 ≤ M → 0 ≤ N → ShortControl W c₀ M → GapControl G c₁ c₂ N →
      price (window ib hw hg c₀ c₁ c₂) ≤ C*M*N := by
  obtain ⟨C, cp, h⟩ := logPacket_price ib
  refine ⟨C*32*32*32, by positivity, ?_⟩
  intro W G hw hg c₀ c₁ c₂ M N mp np hW hG
  have r := (short_five hw hW).mul (gap_five hg hG) (minus_smooth hw c₀)
    ((plus_smooth hg c₁).sub (plus_smooth hg c₂)) (by positivity) (by positivity)
  unfold window
  apply (h _ (by positivity : 0 ≤ 32*(32*M)*(32*N)) r).trans_eq
  ring

end YoungWu.Angle.RA

open Real Finset
open scoped SchwartzMap

namespace YoungWu.Angle.RA

noncomputable def powerWeight (i : ℕ × ℕ × ℕ) : ℝ :=
  1/(i.1:ℝ)^(27/10:ℝ) *
    (1/(i.2.1:ℝ)^(21/20:ℝ) * (1/(i.2.2:ℝ)^(41/40:ℝ)))

theorem powerWeight_nonneg (i : ℕ × ℕ × ℕ) : 0 ≤ powerWeight i := by
  unfold powerWeight
  positivity

theorem powerWeight_summable : Summable powerWeight := by
  have h := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 27/10)
  have r := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 21/20)
  have l := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 41/40)
  have nn (a : ℝ) : (0 : ℕ → ℝ) ≤ fun n : ℕ => 1/(n:ℝ)^a := by
    intro n
    change 0 ≤ 1/(n:ℝ)^a
    positivity
  have rl := r.mul_of_nonneg l (nn _) (nn _)
  have all := h.mul_of_nonneg rl (nn _) (fun i => mul_nonneg (nn (21/20) i.1) (nn (41/40) i.2))
  exact all

noncomputable def scale (p K : ℕ) : ℝ :=
  1/(p:ℝ)^(1/5:ℝ) * (1/(K:ℝ)^(1/20:ℝ))

noncomputable def charge (p h r l : ℕ) : ℝ :=
  l.divisors.card / ((h:ℝ) * √((p:ℝ)*r*l))

noncomputable def shortPower (K h l : ℕ) : ℝ :=
  ((K:ℝ)^2 / ((h:ℝ)^2*l))^(17/20:ℝ)

noncomputable def longPower (K r : ℕ) : ℝ := ((K:ℝ)/r)^(17/20:ℝ)

theorem collect_powers {p K h r l : ℝ} (pp : 0 < p) (kp : 0 < K) (hp : 0 < h)
    (rp : 0 < r) (lp : 0 < l) (A C D U V : ℝ) :
    (D*l^(1/80:ℝ) / (h*√(p*r*l))) *
        (C*(A*(U*(K^2/(h^2*l))^(17/20:ℝ))*(V*(K/r)^(17/20:ℝ))) *
          (p*r*l)^(3/10:ℝ) * (D*l^(1/80:ℝ)) / K^(13/5:ℝ)) =
    (D*D*C*A*U*V) * (1/p^(1/5:ℝ)*(1/K^(1/20:ℝ))) *
      (1/h^(27/10:ℝ)*(1/r^(21/20:ℝ)*(1/l^(41/40:ℝ)))) := by
  have e₁ : √(p*r*l) = (p*r*l)^(3/10:ℝ) * (p^(1/5:ℝ)*r^(1/5:ℝ)*l^(1/5:ℝ)) := by
    rw [sqrt_eq_rpow, ← Real.mul_rpow pp.le rp.le, ← Real.mul_rpow (by positivity) lp.le,
      ← rpow_add (by positivity), show (3/10:ℝ)+1/5 = 1/2 by norm_num]
  have e₂ : K^(13/5:ℝ) = (K^2)^(17/20:ℝ)*K^(17/20:ℝ)*K^(1/20:ℝ) := by
    rw [← rpow_natCast_mul kp.le, ← rpow_add kp, ← rpow_add kp]
    norm_num
  have e₃ : h^(27/10:ℝ) = h*(h^2)^(17/20:ℝ) := by
    rw [← rpow_natCast_mul hp.le, show (27/10:ℝ) = 1+(↑(2:ℕ):ℝ)*(17/20) by norm_num,
      rpow_add hp, rpow_one]
  have e₄ : r^(21/20:ℝ) = r^(1/5:ℝ)*r^(17/20:ℝ) := by
    rw [← rpow_add rp]
    norm_num
  have e₅ : l^(17/20:ℝ) =
      l^(41/40:ℝ)*l^(1/80:ℝ)*l^(1/80:ℝ) / l^(1/5:ℝ) := by
    rw [← rpow_add lp, ← rpow_add lp, ← rpow_sub lp]
    norm_num
  rw [div_rpow (by positivity : 0 ≤ K^2) (by positivity),
    div_rpow kp.le rp.le, mul_rpow (by positivity : 0 ≤ h^2) lp.le,
    e₁, e₂, e₃, e₄, e₅]
  field_simp

end YoungWu.Angle.RA
namespace YoungWu.Angle.RA

noncomputable def rowDiff (p K h r l : ℕ) (B : 𝓢(ℝ, ℂ)) : ℂ :=
  (charge p h r l : ℂ) *
    ((∑' c, geometric (p*r) l K B c) - spectral (p*r) l K B)

theorem scale_nonneg (p K : ℕ) : 0 ≤ scale p K := by unfold scale; positivity

theorem rowDiff_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {p K h r l : ℕ} {B : 𝓢(ℝ, ℂ)} {A : ℝ},
      0 < p → 0 < K → 0 < h → 0 < r → 0 < l → p*r ≠ l → Inside B → 0 ≤ A →
      price B ≤ A * shortPower K h l * longPower K r →
      ‖rowDiff p K h r l B‖ ≤ C*A*scale p K*powerWeight (h,r,l) := by
  obtain ⟨C, cp, geo⟩ := geometry_gap
  obtain ⟨D, dp, hD⟩ := divisor_uniform (by norm_num : (0:ℝ) < 1/80)
  refine ⟨(D+1)*(D+1)*C, by positivity, ?_⟩
  intro p K h r l B A pp kp hp rp lp ab ib ap hA
  have ld : (l.divisors.card:ℝ) ≤ (D+1)*(l:ℝ)^(1/80:ℝ) :=
    (hD l l lp le_rfl).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have pr := price_nonneg B
  have h₁ : charge p h r l ≤ (D+1)*(l:ℝ)^(1/80:ℝ) / ((h:ℝ)*√((p:ℝ)*r*l)) :=
    div_le_div_of_nonneg_right ld (by positivity)
  have h₂ := (geo ib kp lp ab).2
  rw [Nat.cast_mul] at h₂
  have sz : 0 ≤ A * shortPower K h l * longPower K r := pr.trans hA
  have h₃ := h₂.trans (div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA cp.le)
      (by positivity : 0 ≤ ((p:ℝ)*r*l)^(3/10:ℝ)))
    ld (by positivity) (by positivity)) (by positivity))
  rw [rowDiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by unfold charge; positivity : 0 ≤ charge p h r l)]
  apply (mul_le_mul h₁ h₃ (norm_nonneg _) (by positivity)).trans_eq
  simpa only [one_mul, mul_one, shortPower, longPower, powerWeight, scale] using
    collect_powers (by positivity : 0 < (p:ℝ)) (by positivity : 0 < (K:ℝ))
      (by positivity : 0 < (h:ℝ)) (by positivity : 0 < (r:ℝ)) (by positivity : 0 < (l:ℝ))
      A C (D+1) 1 1

theorem sum_major {F : ℕ × ℕ × ℕ → ℂ} {A : ℝ}
    (h : ∀ i, ‖F i‖ ≤ A * powerWeight i) :
    Summable F ∧ (∑' i, ‖F i‖) ≤ A * ∑' i, powerWeight i := by
  have m := powerWeight_summable.mul_left A
  have s := Summable.of_norm_bounded m h
  exact ⟨s, (s.norm.tsum_le_tsum h m).trans_eq (tsum_mul_left ..)⟩

end YoungWu.Angle.RA
end

-- AngleCharge
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open scoped SchwartzMap FourierTransform

noncomputable def price (B:𝓢(ℝ, ℂ)):ℝ:=
  1+sineCost (dualSine B)+6*(∫ t:ℝ,‖dualSine B t‖)

variable {K:ℕ} {B:𝓢(ℝ, ℂ)} {X:ℝ}

end YoungWu.Angle
end

-- AngleWidth
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided

structure Width (p K D s:ℕ) (M:ℝ) : Prop where
  pp : 1≤(p:ℝ)
  kk : 2≤ K
  ku : (K:ℝ)≤(p:ℝ)^(3/7:ℝ)
  kd : (K:ℝ)≤(4*s+4:ℝ)*D
  kl : (p:ℝ)^(1/3:ℝ)≤ K
  dd : 0< D
  gap : 3*s<2*K-1
  hs : 12≤ s
  mp : 1≤ M
  mc : M≤(p:ℝ)
  ms : (p:ℝ)^4≤ M^(s-2)

variable {p K D s L C i:ℕ} {M:ℝ}

end YoungWu.Angle
end

-- AngleCut
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided

def levels (p:ℕ) := Nat.log 2 (p^4)+1
variable {p K D s L m:ℕ} {M:ℝ}

end YoungWu.Angle
end

-- AnglePositive
section
open Finset
open scoped ComplexConjugate
open Erdos287.MaassPoincare Erdos287.HolomorphicPoincare
open YoungWu.Divided

namespace YoungWu.Angle

theorem term_modulus (w n m : ℕ) (q : Modulus 1) :
    term w n m q.val =
      kloostermanSum q.val n m * normalizedBesselKernel (2 * w) n m q.val := by
  rw [term, kl, dite_eq_right q.property.1.ne', signedJ, normalizedBesselKernel]
  simp only [mul_assoc]

theorem term_modulus_tsum (w n m : ℕ) :
    (∑' q : Modulus 1, kloostermanSum q.val n m * normalizedBesselKernel (2 * w) n m q.val) =
      ∑' c : ℕ, term w n m c := by
  rw [tsum_congr (fun q => (term_modulus w n m q).symm)]
  apply Function.Injective.tsum_eq (g := fun q : Modulus 1 => q.val) Subtype.val_injective
  intro c hc
  have h : c ≠ 0 := by
    intro he
    exact hc (by simp [term, he])
  exact ⟨⟨c, Nat.pos_of_ne_zero h, one_dvd c⟩, rfl⟩

theorem pet_hasSum {w n m : ℕ} (B : NativeSpectralBasis 1 (2 * w))
    (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    HasSum (fun i : B.index => ((2 * w - 2).factorial : ℂ) *
      (spectralCoefficient (B.forms i) n * conj (spectralCoefficient (B.forms i) m)))
      (pet w n m) := by
  rw [pet, ← term_modulus_tsum]
  exact B.hasSum_normalized_petersson_trace hw hn hm

theorem pet_matrix_hasSum {w : ℕ} (B : NativeSpectralBasis 1 (2 * w))
    (hw : 1 ≤ w) (S T : Finset ℕ) (n m : ℕ → ℕ) (a b : ℕ → ℂ)
    (hn : ∀ j ∈ S, 0 < n j) (hm : ∀ l ∈ T, 0 < m l) :
    HasSum (fun i : B.index => ((2 * w - 2).factorial : ℂ) *
        ((∑ j ∈ S, a j * spectralCoefficient (B.forms i) (n j)) *
          conj (∑ l ∈ T, b l * spectralCoefficient (B.forms i) (m l))))
      (∑ j ∈ S, ∑ l ∈ T, a j * conj (b l) * pet w (n j) (m l)) := by
  have h := hasSum_sum fun j (hj : j ∈ S) => hasSum_sum fun l (hl : l ∈ T) =>
    (pet_hasSum B hw (hn j hj) (hm l hl)).mul_left (a j * conj (b l))
  refine h.congr_fun ?_
  intro i
  rw [map_sum, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [map_mul]
  ac_rfl

theorem pet_square_hasSum {w : ℕ} (B : NativeSpectralBasis 1 (2 * w))
    (hw : 1 ≤ w) (S : Finset ℕ) (n : ℕ → ℕ) (a : ℕ → ℂ) (hp : ∀ j ∈ S, 0 < n j) :
    HasSum (fun i : B.index =>
      ((((2 * w - 2).factorial : ℝ) *
        ‖∑ j ∈ S, a j * spectralCoefficient (B.forms i) (n j)‖ ^ 2 : ℝ) : ℂ))
      (∑ j ∈ S, ∑ l ∈ S, a j * conj (a l) * pet w (n j) (n l)) := by
  refine (pet_matrix_hasSum B hw S S n n a a hp hp).congr_fun ?_
  intro i
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.mul_conj']

theorem pet_square {w : ℕ} (B : NativeSpectralBasis 1 (2 * w))
    (hw : 1 ≤ w) (S : Finset ℕ) (n : ℕ → ℕ) (a : ℕ → ℂ) (hp : ∀ j ∈ S, 0 < n j) :
    (∑ j ∈ S, ∑ l ∈ S, a j * conj (a l) * pet w (n j) (n l)).re =
      ∑' i : B.index, ((2 * w - 2).factorial : ℝ) *
        ‖∑ j ∈ S, a j * spectralCoefficient (B.forms i) (n j)‖ ^ 2 := by
  exact (Complex.hasSum_re (pet_square_hasSum B hw S n a hp)).tsum_eq.symm

theorem positive {w : ℕ} (hw : 1 ≤ w) (S : Finset ℕ) (n : ℕ → ℕ) (a : ℕ → ℂ)
    (hp : ∀ j ∈ S, 0 < n j) :
    0 ≤ (∑ j ∈ S, ∑ l ∈ S, a j * conj (a l) * pet w (n j) (n l)).re := by
  rw [pet_square (nAtiveSpectralBasis 1 (2 * w)) hw S n a hp]
  exact tsum_nonneg (fun _ => by positivity)

end YoungWu.Angle
end

-- AngleProfile
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

noncomputable def profile (L:ℝ) (B ψ:ℝ→ℂ) (x:ℝ):ℂ:=
  ((L/(2*sqrt x):ℝ):ℂ) * B (L*sqrt x)*ψ x

theorem profile_zero (L:ℝ) (B ψ:ℝ→ℂ) {x:ℝ} (hx:x≤0):
    profile L B ψ x=0:=by simp [profile,sqrt_eq_zero_of_nonpos hx]

theorem profile_schwartz {L:ℝ} (lp:0< L) {B:𝓢(ℝ, ℂ)} (ib:Inside B)
    (ψ:𝓢(ℝ, ℂ)):
    ∃g:𝓢(ℝ, ℂ),∀x:ℝ,g x=profile L B ψ x:=by
  have cc:HasCompactSupport (profile L B ψ):=by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(0:ℝ)) (b:=(7/L)^2))
    intro x hx
    have xp:0< x:=lt_of_not_ge (fun h=> hx (profile_zero L B ψ h))
    have a:L*sqrt x≤7:=by
      by_contra! h
      exact hx (by simp [profile,ib _ (Or.inr h)])
    have b:sqrt x≤7/L:=(le_div_iff₀ lp).mpr (by rwa [mul_comm])
    exact ⟨xp.le, (Real.sq_sqrt xp.le) ▸ pow_le_pow_left₀ (sqrt_nonneg x) b 2⟩
  have df:ContDiff ℝ ∞ (profile L B ψ):=by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases le_or_gt x 0 with xn|xp
    · have q : Continuous (fun t:ℝ=> L*sqrt t):=by fun_prop
      have u:L*sqrt x<4:=by rw [sqrt_eq_zero_of_nonpos xn,mul_zero];norm_num
      apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      filter_upwards [q.continuousAt.eventually (gt_mem_nhds u)] with t ht
      have h:L*sqrt t<4:=ht
      simp [profile,ib _ (Or.inl h)]
    have d : ContDiffAt ℝ ∞ (fun t:ℝ=> L*sqrt t) x:=
      contDiffAt_const.mul (Real.contDiffAt_sqrt xp.ne')
    have b:= (B.smooth ⊤).contDiffAt.comp x d
    have f:ContDiffAt ℝ ∞ (fun t:ℝ=> L/(2*sqrt t)) x:=
      contDiffAt_const.div (contDiffAt_const.mul (Real.contDiffAt_sqrt xp.ne')) (by positivity)
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp x f).mul b).mul (ψ.smooth ⊤).contDiffAt
  exact ⟨cc.toSchwartzMap df,fun _=> rfl⟩

end YoungWu.Angle
end

-- AnglePoisson
section
open Finset
open scoped Classical ComplexConjugate FourierTransform SchwartzMap
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput

namespace YoungWu.Angle

open YoungWu.Divided

noncomputable def invZ (v : ℕ) [NeZero v] (m u : ℤ) : ℂ :=
  if IsUnit (u : ZMod v) then ZMod.stdAddChar ((m : ZMod v) * (u : ZMod v)⁻¹) else 0

theorem invZ_fourier (v : ℕ) [NeZero v] (m : ℤ) (n : ℕ) :
    (∑ a ∈ range v, invZ v m a * fourier (n : ℤ) (((a : ℝ) / v : ℝ) : UnitAddCircle)) =
      kl v n m := by
  have e := open_kl (fun _ => 1) (fun _ => m) (NeZero.pos v) n
  rw [one_mul] at e
  refine Eq.trans ?_ e
  refine sum_congr rfl fun a _ => ?_
  simp only [invZ, Int.cast_natCast, inverseW, dite_eq_right (NeZero.ne v), one_mul]
  congr 1
  rw [fourier_coe_apply, eK]
  congr 1
  push_cast
  ring

theorem poisson_int_summable (f : 𝓢(ℝ, ℂ)) : Summable (fun n : ℤ => f (n : ℝ)) :=
  summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
    ((f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)

theorem poisson_shift_summable (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Summable (fun j : ℤ => f (x + j)) := by
  simpa only [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, add_comm x] using
    poisson_int_summable (f.compSubConstCLM ℂ (-x))

theorem poisson_shift (g : 𝓢(ℝ, ℂ)) (h : ∀ x : ℝ, x ≤ 0 → g x = 0) (x : ℝ) :
    HasSum (fun j : ℤ => (𝓕⁻ g : 𝓢(ℝ, ℂ)) (x + j))
      (∑' n : ℕ, g (n : ℝ) * fourier (n : ℤ) (x : UnitAddCircle)) := by
  have e := (poisson_shift_summable (𝓕⁻ g : 𝓢(ℝ, ℂ)) x).hasSum
  rw [SchwartzMap.tsum_eq_tsum_fourier, FourierTransform.fourier_fourierInv_eq] at e
  let F : ℤ → ℂ := fun n => g (n : ℝ) * fourier n (x : UnitAddCircle)
  have sub : Function.support F ⊆ Set.range (fun n : ℕ => (n : ℤ)) := by
    intro n hn
    have np : 0 ≤ n := by
      by_contra hn0
      exact hn (by dsimp [F]; rw [h n (by exact_mod_cast (not_le.mp hn0).le), zero_mul])
    exact ⟨n.toNat, Int.toNat_of_nonneg np⟩
  have inj : Function.Injective (fun n : ℕ => (n : ℤ)) := Nat.cast_injective
  change HasSum _ (∑' n : ℤ, F n) at e
  rw [← inj.tsum_eq sub] at e
  simpa only [F, Int.cast_natCast] using e

theorem poisson_class (v : ℕ) [NeZero v] (a : ℕ) (g : 𝓢(ℝ, ℂ))
    (h : ∀ x : ℝ, x ≤ 0 → g x = 0) :
    HasSum (fun u : ℤ => if (u : ZMod v) = (a : ZMod v) then
      (𝓕⁻ g : 𝓢(ℝ, ℂ)) ((u : ℝ) / v) else 0)
      (∑' n : ℕ, g (n : ℝ) * fourier (n : ℤ) (((a : ℝ) / v : ℝ) : UnitAddCircle)) := by
  let k : ℤ → ℤ := fun j => (a : ℤ) + v * j
  have vz : (v : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne v
  have vr : (v : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne v
  have inj : Function.Injective k := by
    intro j l he
    exact mul_left_cancel₀ vz (add_left_cancel he)
  refine (inj.hasSum_iff ?_).mp ?_
  · intro u hu
    have hne : (u : ZMod v) ≠ (a : ZMod v) := by
      intro he
      have d : (v : ℤ) ∣ u - (a : ℤ) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub (a : ℤ) u v).mp
          (by rw [Int.cast_natCast]; exact he.symm)
      obtain ⟨j, hj⟩ := d
      exact hu ⟨j, by dsimp [k]; linarith⟩
    rw [ite_eq_right hne]
  · refine (poisson_shift g h ((a : ℝ) / v)).congr_fun ?_
    intro j
    have r : (k j : ZMod v) = (a : ZMod v) := by simp [k]
    rw [Function.comp_apply, ite_eq_left r]
    congr 1
    dsimp [k]
    push_cast
    field_simp

theorem poisson_kl (v : ℕ) [NeZero v] (m : ℤ) (g : 𝓢(ℝ, ℂ)) :
    HasSum (fun n : ℕ => kl v n m * g (n : ℝ))
      (∑ a ∈ range v, invZ v m a *
        (∑' n : ℕ, g (n : ℝ) * fourier (n : ℤ) (((a : ℝ) / v : ℝ) : UnitAddCircle))) := by
  have inj : Function.Injective (fun n : ℕ => (n : ℤ)) := Nat.cast_injective
  have sn : Summable (fun n : ℕ => g (n : ℝ)) := by
    simpa only [Function.comp_def, Int.cast_natCast] using
      (poisson_int_summable g).comp_injective inj
  have sh (a : ℕ) :
      Summable (fun n : ℕ => g (n : ℝ) * fourier (n : ℤ) (((a : ℝ) / v : ℝ) : UnitAddCircle)) := by
    have norm (n : ℕ) : ‖fourier (n : ℤ) (((a : ℝ) / v : ℝ) : UnitAddCircle)‖ = 1 :=
      Circle.norm_coe _
    apply Summable.of_norm
    simpa only [norm_mul, norm, mul_one] using sn.norm
  have hz := hasSum_sum fun a (_ : a ∈ range v) => (sh a).hasSum.mul_left (invZ v m a)
  refine hz.congr_fun ?_
  intro n
  rw [← invZ_fourier v m n, sum_mul]
  exact sum_congr rfl fun a _ => by ring

theorem poisson (v : ℕ) [NeZero v] (m : ℤ) (g : 𝓢(ℝ, ℂ))
    (h : ∀ x : ℝ, x ≤ 0 → g x = 0) :
    HasSum (fun u : ℤ => invZ v m u * (𝓕⁻ g : 𝓢(ℝ, ℂ)) ((u : ℝ) / v))
      (∑' n : ℕ, kl v n m * g (n : ℝ)) := by
  have hz := hasSum_sum fun a (_ : a ∈ range v) =>
    (poisson_class v a g h).mul_left (invZ v m a)
  rw [(poisson_kl v m g).tsum_eq]
  refine hz.congr_fun ?_
  intro u
  rw [sum_eq_single (u : ZMod v).val]
  · simp only [invZ, Int.cast_natCast, ZMod.natCast_zmod_val, ite_true]
  · intro a ha hn
    have hne : (u : ZMod v) ≠ (a : ZMod v) := by
      intro he
      exact hn (by rw [he, ZMod.val_natCast_of_lt (mem_range.mp ha)])
    rw [ite_eq_right hne, mul_zero]
  · intro hn
    exact (hn (mem_range.mpr (ZMod.val_lt _))).elim

end YoungWu.Angle
end

-- AngleRescale
section
open MeasureTheory
open scoped SchwartzMap FourierTransform

namespace YoungWu.Angle

theorem scaled_sqrt_integral {L : ℝ} (lp : 0 < L) (F : ℝ → ℂ)
    (h : ∀ x : ℝ, x ≤ 0 → F x = 0) :
    (∫ z : ℝ, F z) =
      ∫ x in Set.Ioi (0 : ℝ), (L / (2 * Real.sqrt x)) • F (L * Real.sqrt x) := by
  let φ : ℝ → ℝ := fun x => L * Real.sqrt x
  have der : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (L / (2 * Real.sqrt x)) (Set.Ioi (0 : ℝ)) x := by
    intro x hx
    have xp : 0 < x := hx
    simpa only [φ, mul_one_div] using
      ((Real.hasDerivAt_sqrt xp.ne').const_mul L).hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
  have mono : MonotoneOn φ (Set.Ioi 0) :=
    fun _ _ _ _ le => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt le) lp.le
  have image : φ '' Set.Ioi 0 = Set.Ioi 0 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mul_pos lp (Real.sqrt_pos.2 hx)
    · intro hz
      have zp : 0 < z / L := div_pos hz lp
      refine ⟨(z / L) ^ 2, Set.mem_Ioi.mpr (pow_pos zp 2), ?_⟩
      dsimp [φ]
      rw [Real.sqrt_sq zp.le, mul_div_cancel₀ _ lp.ne']
  have e := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    der mono F
  rw [image, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => h x (not_lt.mp hx))] at e
  exact e

theorem scaled_support {L : ℝ} {B ψ g : 𝓢(ℝ, ℂ)}
    (hg : ∀ x : ℝ, g x = ((L / (2 * Real.sqrt x) : ℝ) : ℂ) *
      B (L * Real.sqrt x) * ψ x) : ∀ x : ℝ, x ≤ 0 → g x = 0 := by
  intro x hx
  rw [hg, Real.sqrt_eq_zero_of_nonpos hx]
  simp

theorem scaled_inv {L : ℝ} (lp : 0 < L) {B ψ g : 𝓢(ℝ, ℂ)} (ib : Inside B)
    (hg : ∀ x : ℝ, g x = ((L / (2 * Real.sqrt x) : ℝ) : ℂ) *
      B (L * Real.sqrt x) * ψ x) (y : ℝ) :
    (𝓕⁻ g : 𝓢(ℝ, ℂ)) y =
      ∫ z : ℝ, Complex.exp ((2 * Real.pi * ((z / L) ^ 2) * y : ℝ) * Complex.I) *
        B z * ψ ((z / L) ^ 2) := by
  let F : ℝ → ℂ := fun z =>
    Complex.exp ((2 * Real.pi * ((z / L) ^ 2) * y : ℝ) * Complex.I) * B z * ψ ((z / L) ^ 2)
  have hz : ∀ z : ℝ, z ≤ 0 → F z = 0 := by
    intro z z0
    dsimp [F]
    rw [ib z (.inl (z0.trans_lt (by norm_num))), mul_zero, zero_mul]
  change _ = ∫ z : ℝ, F z
  rw [scaled_sqrt_integral lp F hz, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  have neg : ∀ x : ℝ, x ∉ Set.Ioi (0 : ℝ) →
      Complex.exp ((-2 * Real.pi * x * -y : ℝ) * Complex.I) • g x = 0 := by
    intro x hx
    rw [scaled_support hg x (not_lt.mp hx), smul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero neg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have xp : 0 < x := hx
  have idn : (L * Real.sqrt x / L) ^ 2 = x := by
    rw [mul_div_cancel_left₀ _ lp.ne', Real.sq_sqrt xp.le]
  dsimp [F]
  rw [hg, idn, show -2 * Real.pi * x * -y = 2 * Real.pi * x * y by ring]
  ring

end YoungWu.Angle
end

-- AngleHeatPoisson
section
open MeasureTheory Real Filter Asymptotics Finset
open scoped Topology FourierTransform ComplexConjugate

namespace YoungWu.Angle.Heat
open YoungWu.Divided

def Quadratic (g : ℝ → ℂ) : Prop :=
  IsBigO (cocompact ℝ) g (fun x : ℝ => |x| ^ (-(2:ℝ)))

variable {g : ℝ → ℂ}

end YoungWu.Angle.Heat
end
