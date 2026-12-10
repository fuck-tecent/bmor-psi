import Mathlib

section
/-!
# Mellin transform of the concentrated triangular selector

We evaluate the triangle transform at arbitrary real frequencies, move the
degree into the Mellin parameter, and keep the resulting Gamma recurrence as
a finite product.  The triangle has mass one, so no factor of two is lost.

Adapted from the Goldbach project (Apache-2.0), with changes to the rate,
frequency range, weight and Mellin parameter:
* galanodelz, RedBGouRatiosTruePrimePairFloor/ArithmeticAux1 (b073bab28),
  triangle_integral and the interval calculation in fejer_integral.
* kronos-00, GouRatiosPointwiseContinuation/Laplace (a606aaa77), transform_eq and
  oscillatory_fubini_weighted.
* dts0, AlpogeRouteRatiosExplicitDoubleMellinDecay (d980e3cc5), rate_pow and
  DoubleMellinBoundary.line_bound.
* seancorliss39-maker, AlpogeRouteRatiosSqrtMellinEnvelope (7a31a2ea0),
  the Gamma comparison on the strip [1,2].
-/

open scoped Topology ComplexConjugate
open Set Filter MeasureTheory Complex
namespace ConcentratedKernel84
noncomputable section

theorem triangle_integral : ∫ ξ in (-1 : ℝ)..1, (1 - |ξ|) = 1 := by
  have hc : Continuous fun ξ : ℝ => 1 - |ξ| := continuous_const.sub continuous_abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1)]
  have h1 : ∫ ξ in (-1 : ℝ)..0, (1 - |ξ|) = ∫ ξ in (-1 : ℝ)..0, (1 + ξ) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hξ
    simp only [abs_of_nonpos hξ.2]
    ring
  have h2 : ∫ ξ in (0 : ℝ)..1, (1 - |ξ|) = ∫ ξ in (0 : ℝ)..1, (1 - ξ) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hξ
    simp only [abs_of_nonneg hξ.1]
  have h3 : ∫ ξ in (-1 : ℝ)..0, (1 + ξ) = 1 / 2 := by
    have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt (fun y : ℝ => y + y * y / 2) (1 + x) x := by
      intro x _
      have h := (hasDerivAt_id' x).add (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2)
      exact h.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.add continuous_id).intervalIntegrable _ _)]
    norm_num
  have h4 : ∫ ξ in (0 : ℝ)..1, (1 - ξ) = 1 / 2 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => y - y * y / 2) (1 - x) x := by
      intro x _
      have h := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2)
      exact h.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    norm_num
  rw [h1, h2, h3, h4]
  norm_num

theorem continuous_fejer_integrand (a : ℂ) :
    Continuous fun ξ : ℝ => ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) :=
  (Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)).mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

/-- Fourier–Laplace transform of the triangle away from zero. -/
theorem fejer_integral (a : ℂ) (ha : a ≠ 0) :
    ∫ ξ in (-1 : ℝ)..1, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) =
      (Complex.exp a + Complex.exp (-a) - 2) / a ^ 2 := by
  have hc := continuous_fejer_integrand a
  have hE : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (a * (y : ℂ)))
      (a * Complex.exp (a * (ξ : ℂ))) ξ := by
    intro ξ
    have h1 : HasDerivAt (fun y : ℝ => a * (y : ℂ)) a ξ := by
      simpa using ((hasDerivAt_id' ξ).ofReal_comp).const_mul a
    simpa [mul_comm] using h1.cexp
  have hLp : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ => ((1 + y : ℝ) : ℂ)) 1 ξ := by
    intro ξ
    simpa using ((hasDerivAt_id' ξ).const_add 1).ofReal_comp
  have hLm : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ => ((1 - y : ℝ) : ℂ)) (-1) ξ := by
    intro ξ
    simpa using ((hasDerivAt_id' ξ).const_sub 1).ofReal_comp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1)]
  have hI1 : ∫ ξ in (-1 : ℝ)..0, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) =
      ∫ ξ in (-1 : ℝ)..0, ((1 + ξ : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hξ
    simp only [abs_of_nonpos hξ.2, sub_neg_eq_add]
  have hI2 : ∫ ξ in (0 : ℝ)..1, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) =
      ∫ ξ in (0 : ℝ)..1, ((1 - ξ : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hξ
    simp only [abs_of_nonneg hξ.1]
  have hcp : Continuous fun ξ : ℝ => ((1 + ξ : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hcm : Continuous fun ξ : ℝ => ((1 - ξ : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hd1 : ∀ x ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt
      (fun y : ℝ => ((1 + y : ℝ) : ℂ) * Complex.exp (a * (y : ℂ)) / a -
        Complex.exp (a * (y : ℂ)) / a ^ 2)
      (((1 + x : ℝ) : ℂ) * Complex.exp (a * (x : ℂ))) x := by
    intro x _
    have h := (((hLp x).mul (hE x)).div_const a).sub ((hE x).div_const (a ^ 2))
    convert h using 1
    field_simp
    ring
  have hd2 : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun y : ℝ => ((1 - y : ℝ) : ℂ) * Complex.exp (a * (y : ℂ)) / a +
        Complex.exp (a * (y : ℂ)) / a ^ 2)
      (((1 - x : ℝ) : ℂ) * Complex.exp (a * (x : ℂ))) x := by
    intro x _
    have h := (((hLm x).mul (hE x)).div_const a).add ((hE x).div_const (a ^ 2))
    convert h using 1
    field_simp
    ring
  rw [hI1, hI2, intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hcp.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hcm.intervalIntegrable _ _)]
  have e1 : a * ((-1 : ℝ) : ℂ) = -a := by push_cast; ring
  have e2 : a * ((1 : ℝ) : ℂ) = a := by push_cast; ring
  have e3 : a * ((0 : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [e1, e2, e3, Complex.exp_zero]
  push_cast
  field_simp
  ring


end
end ConcentratedKernel84
end

section
open Set MeasureTheory Complex ConcentratedKernel84
namespace DyadicSelector
noncomputable section

/- 三角核的傅里叶公式取自 ConcentratedAngularSincMeanSquare 的
triangle_sinc 与 mean_phase；零频质量由 triangle_integral 给出。 -/
private def weight (θ : ℝ) : ℂ := ((1 - |θ| : ℝ) : ℂ)
def phase (θ x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * θ * x : ℝ) : ℂ) * I)

private lemma triangle_sinc (r : ℝ) :
    (∫ θ : ℝ in Icc (-1 : ℝ) 1,
      weight θ * Complex.exp (2 * (r : ℂ) * I * (θ : ℂ))) =
      (Real.sinc r : ℂ) ^ 2 := by
  unfold weight
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  by_cases hr : r = 0
  · subst r
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      Real.sinc_zero, Complex.ofReal_one, one_pow]
    rw [intervalIntegral.integral_ofReal, triangle_integral, Complex.ofReal_one]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [fejer_integral _ (by exact mul_ne_zero (mul_ne_zero two_ne_zero hr') I_ne_zero)]
  rw [← neg_mul, ← Complex.two_cos, Complex.cos_two_mul_eq_one_sub,
      Real.sinc_of_ne_zero hr, Complex.ofReal_div, Complex.ofReal_sin]
  rw [mul_pow (2 * (r : ℂ)) I, Complex.I_sq]
  field_simp
  ring

private lemma mean_phase (x : ℝ) :
    (∫ θ : ℝ in Icc (-1 : ℝ) 1, weight θ * phase θ x) =
      ((Real.sinc (Real.pi * x) ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← triangle_sinc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ _
  unfold phase
  push_cast
  ring_nf


lemma phase_norm (θ x : ℝ) : ‖phase θ x‖ = 1 := by simp [phase,Complex.norm_exp]

def series {ι : Type*} (c : ι → ℂ) (v : ι → ℝ) (θ : ℝ) :=
  ∑' i, c i * phase θ (v i)

theorem finite_series {ι κ : Type*} (s : Finset κ) (c : κ → ι → ℂ)
    (hc : ∀ k ∈ s, Summable (fun i => ‖c k i‖)) (v : ι → ℝ) (θ : ℝ) :
    Summable (fun i => ‖∑ k ∈ s, c k i‖) ∧
    series (fun i => ∑ k ∈ s, c k i) v θ = ∑ k ∈ s, series (c k) v θ := by
  classical
  have hmajor : Summable (fun i => ∑ k ∈ s, ‖c k i‖) := summable_sum hc
  refine ⟨hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_sum_le ..),?_⟩
  unfold series
  simp_rw [Finset.sum_mul]
  apply Summable.tsum_finsetSum
  intro k hk
  apply (hc k hk).of_norm_bounded
  intro i
  simp [phase_norm]

theorem angular {ι : Type*} [Countable ι] (c : ι → ℂ) (hc : Summable (fun i => ‖c i‖))
    (v : ι → ℝ) :
    (∫ θ : ℝ in Icc (-1:ℝ) 1, (1-|θ|)*(series c v θ).re) =
      (∑' i, c i*((Real.sinc (Real.pi*v i)^2:ℝ):ℂ)).re := by
  let μ := volume.restrict (Icc (-1:ℝ) 1)
  let term := fun i θ => c i*(weight θ*phase θ (v i))
  have hterm (i : ι) : Continuous (term i) := by unfold term weight phase;fun_prop
  have hs : Continuous (series c v) := by
    apply continuous_tsum (fun i => ?_) hc
    · intro i x; simp [phase_norm]
    · unfold phase;fun_prop
  have hint (i : ι) : Integrable (term i) μ := (hterm i).integrableOn_Icc
  have bound : Summable fun i => ∫ θ, ‖term i θ‖ ∂μ := by
    simpa only [term,norm_mul,phase_norm,mul_one,integral_const_mul] using
      hc.mul_right (∫ θ, ‖weight θ‖ ∂μ)
  have hsum (θ : ℝ) : weight θ*series c v θ = ∑' i, term i θ := by
    rw [series,← tsum_mul_left]
    exact tsum_congr (fun i => by unfold term;ring)
  have int (i : ι) : (∫ θ, term i θ ∂μ) = c i*((Real.sinc (Real.pi*v i)^2:ℝ):ℂ) := by
    simp only [term,integral_const_mul,μ,mean_phase]
  have hswap := (integral_tsum_of_summable_integral_norm hint bound).symm
  simp_rw [← hsum,int] at hswap
  have hcont : Continuous (fun θ => weight θ*series c v θ) :=
    (show Continuous weight by unfold weight;fun_prop).mul hs
  have hre := integral_re (μ:=μ) hcont.integrableOn_Icc
  rw [hswap] at hre
  simpa [μ,weight,Complex.mul_re] using hre
end
end DyadicSelector
end

section
namespace DyadicSelector
open Complex
noncomputable section

def freq (N : ℕ) (p : ℕ × ℕ) : ℝ := ((p.1:ℝ)+(p.2:ℝ))/(N:ℝ)-1
def scalar (a b : ℕ → ℂ) (p : ℕ × ℕ) := a p.1 * star (b p.2)
def kernel {q : ℕ} (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ) :=
  χ (-1:ZMod q) * χ (p.1:ZMod q) * star (χ (p.2:ZMod q))
def line (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (θ : ℝ) :=
  ∑' n : ℕ, a n*χ (n:ZMod q)*phase θ ((n:ℝ)/(N:ℝ))

theorem abs_char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b : ℕ → ℂ)
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖)) :
    Summable (fun p => ‖scalar a b p * kernel χ p‖) := by
  have h := summable_mul_of_summable_norm (f:=fun n => ‖a n‖) (g:=fun n => ‖b n‖)
    (by simpa using ha) (by simpa using hb)
  apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro p
  simp only [scalar,kernel,norm_mul,norm_star]
  apply mul_le_of_le_one_right (by positivity)
  exact mul_le_one₀ (mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) (χ.norm_le_one _))
    (norm_nonneg _) (χ.norm_le_one _)

private lemma phases (N : ℕ) (p : ℕ × ℕ) (θ : ℝ) :
    phase θ (-1) * phase θ ((p.1:ℝ)/(N:ℝ)) * star (phase (-θ) ((p.2:ℝ)/(N:ℝ))) =
      phase θ (freq N p) := by
  simp only [phase,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add]
  congr 1
  unfold freq
  push_cast
  ring

theorem char_series (N : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖))
    (θ : ℝ) :
    phase θ (-1)*(χ (-1:ZMod q)*line N χ a θ*star (line N χ b (-θ))) =
      series (fun p => scalar a b p*kernel χ p) (freq N) θ := by
  let term (u : ℕ → ℂ) (t : ℝ) (n : ℕ) := u n*χ (n:ZMod q)*phase t ((n:ℝ)/(N:ℝ))
  have hs (u : ℕ → ℂ) (hu : Summable (fun n => ‖u n‖)) (t : ℝ) :
      Summable (fun n => ‖term u t n‖) := by
    apply hu.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    simp only [term,norm_mul,phase_norm,mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
  change phase θ (-1)*(χ (-1:ZMod q)*(∑' n, term a θ n)*star (∑' n, term b (-θ) n)) = _
  rw [tsum_star,mul_assoc (χ _),tsum_mul_tsum_of_summable_norm (hs a ha θ)
    (by simpa only [norm_star] using hs b hb (-θ)),← mul_assoc,← tsum_mul_left]
  apply tsum_congr
  intro p
  change _ = _ * phase θ (freq N p)
  rw [← phases]
  simp only [term,scalar,kernel,star_mul]
  ring
end
end DyadicSelector
end

section
open Set Filter MeasureTheory Complex
open scoped ComplexConjugate

/-!
# The normalized triangular transform on a stretched interval

The unit-band calculation below adapts `triangle_sinc` from the Goldbach
project's `AlpogeRouteRatiosSqrtConcentratedMellinKernel.lean` (b564aee400f1),
using its `fejer_integral` and `triangle_integral`. Dilation cancels the
normalizing denominator before the unit-band identity is applied.
-/

open ConcentratedKernel84

private lemma triangle_sinc (r : ℝ) :
    (∫ θ : ℝ in Icc (-1 : ℝ) 1,
      ((1 - |θ| : ℝ) : ℂ) * Complex.exp (2 * (r : ℂ) * I * (θ : ℂ))) =
      (Real.sinc r : ℂ) ^ 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  by_cases hr : r = 0
  · subst r
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      Real.sinc_zero, Complex.ofReal_one, one_pow]
    rw [intervalIntegral.integral_ofReal, triangle_integral, Complex.ofReal_one]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [fejer_integral _ (by exact mul_ne_zero (mul_ne_zero two_ne_zero hr') I_ne_zero)]
  rw [← neg_mul, ← Complex.two_cos, Complex.cos_two_mul_eq_one_sub,
      Real.sinc_of_ne_zero hr, Complex.ofReal_div, Complex.ofReal_sin]
  rw [mul_pow (2 * (r : ℂ)) I, Complex.I_sq]
  field_simp
  ring

theorem ProjInput.angularSelector : (by
  classical
  exact
    let selector := fun (k : ℕ) (r : ℝ) =>
      Real.sinc (Real.pi*(k : ℝ)*(r-1))^2
    ∀ (k : ℕ) (r : ℝ), 0 < k →
      (∫ θ : ℝ in Set.Icc (-(k : ℝ)) (k : ℝ),
        (((1-|θ|/(k : ℝ))/(k : ℝ) : ℝ) : ℂ)*
          Complex.exp (((2*Real.pi*θ*(r-1) : ℝ) : ℂ)*Complex.I)) =
        (selector k r : ℂ)) := by
  intro selector k r hk
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  let f := fun θ : ℝ => (((1-|θ|/(k : ℝ))/(k : ℝ) : ℝ) : ℂ) *
    Complex.exp (((2*Real.pi*θ*(r-1) : ℝ) : ℂ)*Complex.I)
  have sub := intervalIntegral.smul_integral_comp_mul_left (a := (-1:ℝ)) (b := 1) f (k : ℝ)
  rw [mul_neg_one, mul_one, Complex.real_smul, ← intervalIntegral.integral_const_mul] at sub
  change (∫ θ in Icc (-(k:ℝ)) (k:ℝ), f θ) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), ← sub]
  unfold selector
  rw [Complex.ofReal_pow, ← triangle_sinc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only [f]
  rw [abs_mul, abs_of_pos hp, mul_div_cancel_left₀ _ hp.ne', ← mul_assoc,
    ← Complex.ofReal_mul, mul_div_cancel₀ _ hp.ne']
  push_cast
  ring_nf
end

section
namespace Proj
noncomputable section
open Classical

def w := fun u : ℝ =>
      u^64*Real.exp (84*(1-u))*(Real.sinc (2*Real.pi*(u-1)))^2

def Λ := ArithmeticFunction.vonMangoldt

def integralMain := (Real.pi/8)*(∫ u : ℝ in Set.Ioi (0 : ℝ), u^2*w u)

def count := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N*((p.2 : ℝ)/N))*Λ p.1*Λ p.2*
        w (((p.1 : ℝ)+(p.2 : ℝ))/N)

def anchor := fun (η : ℝ) (n : ℕ) => if n = 0 then (0 : ℝ) else 1-(n : ℝ)^(η-5/2)

def coprimeCount := fun (N : ℕ) (η : ℝ) (p : ℕ × ℕ) =>
      if N.Coprime (p.1*p.2) then count N p*anchor η p.1*anchor η p.2 else 0

def prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)

def P0 := fun (N : ℕ) (η : ℝ) =>
      (∑' p : ℕ × ℕ, coprimeCount N η p)/((N : ℝ)*(N.totient : ℝ))

def coeff := fun (N j n : ℕ) (η : ℝ) =>
      if N.Coprime n then
        Λ n/Real.sqrt (n : ℝ)*anchor η n*((n : ℝ)/(N : ℝ))^(j+1)*
          Real.exp (-84*(n : ℝ)/(N : ℝ))
      else 0

def F := fun (q N j : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η θ : ℝ) =>
      ∑' n : ℕ, (coeff N j n η : ℂ)*χ (n : ZMod q)*
        Complex.exp (((2*Real.pi*θ*(n : ℝ)/(N : ℝ) : ℝ) : ℂ)*Complex.I)

def spectrum := fun (q N : ℕ) [NeZero q] (η : ℝ) =>
      ∫ θ : ℝ in Set.Icc (-2 : ℝ) 2,
        ((1-|θ|/2)/2)*(Complex.exp (-((2*Real.pi*θ : ℝ) : ℂ)*Complex.I)*
          (∑ χ ∈ prim q, χ (-1 : ZMod q)*∑ j ∈ Finset.range 65,
            (Nat.choose 64 j : ℂ)*F q N j χ η θ*star (F q N (64-j) χ η (-θ)))).re

def remaining := fun (N : ℕ) (η : ℝ) =>
      Real.exp 84/(N.totient : ℝ)*(∑ q ∈ (N/2).divisors.filter (fun q => 2 ≤ q),
        if hq : q = 0 then 0 else @spectrum q N ⟨hq⟩ η)

def mass := fun (N : ℕ) (η : ℝ) =>
      ∑ n ∈ Finset.range (N+1),
        if N.Coprime n then
          Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2*
            Λ n*Λ (N-n)*anchor η n*anchor η (N-n)
        else 0

end
end Proj
end

section
namespace Proj

open Finset
open scoped Classical

/-- The parity kernel of the primitive characters. A value at zero lets the
divisor sum use an ordinary natural-number index. -/
noncomputable def kernel (q n m : ℕ) : ℂ := if hq : q = 0 then 0 else
  letI : NeZero q := ⟨hq⟩
  ∑ χ ∈ prim q, χ (-1 : ZMod q) * χ (n : ZMod q) * star (χ (m : ZMod q))

theorem kernel_pos (q n m : ℕ) [NeZero q] : kernel q n m =
    ∑ χ ∈ prim q, χ (-1 : ZMod q) * χ (n : ZMod q) * star (χ (m : ZMod q)) := by
  simp only [kernel, dite_eq_right (NeZero.ne q)]

/- The conductor partition follows DeletedPrimeProjection.clean from
Conjectures/Goldbach/AlpogeRouteRatiosPrimitiveProjectionDeletedPrimes.lean in this repository,
which credits AlpogeRoutePostGrhPrimitiveMixedProjection/Proof.lean (Apache-2.0). -/
theorem kernel_divisor_sum {Q : ℕ} [NeZero Q] (m n : ℕ) (hcop : (m*n).Coprime Q) :
    (∑ d ∈ Q.divisors, kernel d m n) = if Q ∣ m+n then (Q.totient:ℂ) else 0 := by
  classical
  have hm := (Nat.coprime_mul_iff_left.mp hcop).1
  have hn := (Nat.coprime_mul_iff_left.mp hcop).2
  let u : ∀ d : ℕ, d ∣ Q → (ZMod d)ˣ := fun d hd =>
    (-1 : (ZMod d)ˣ) * ZMod.unitOfCoprime m (hm.coprime_dvd_right hd) *
      (ZMod.unitOfCoprime n (hn.coprime_dvd_right hd))⁻¹
  have hu_map : ∀ {c d : ℕ} (hcd : c ∣ d) (hd : d ∣ Q),
      ZMod.unitsMap hcd (u d hd) = u c (hcd.trans hd) := by
    intro c d hcd hd
    have h1 : ZMod.unitsMap hcd (-1 : (ZMod d)ˣ) = (-1 : (ZMod c)ˣ) := by
      apply Units.ext
      rw [ZMod.unitsMap_val, Units.val_neg, Units.val_one, Units.val_neg, Units.val_one]
      have hm1 := map_neg (ZMod.castHom hcd (ZMod c)) (1 : ZMod d)
      rw [map_one] at hm1
      simpa [ZMod.castHom_apply] using hm1
    have h2 : ZMod.unitsMap hcd (ZMod.unitOfCoprime m (hm.coprime_dvd_right hd)) =
        ZMod.unitOfCoprime m (hm.coprime_dvd_right (hcd.trans hd)) := by
      apply Units.ext
      rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hcd]
    have h3 : ZMod.unitsMap hcd (ZMod.unitOfCoprime n (hn.coprime_dvd_right hd)) =
        ZMod.unitOfCoprime n (hn.coprime_dvd_right (hcd.trans hd)) := by
      apply Units.ext
      rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hcd]
    simp only [u, map_mul, map_inv, h1, h2, h3]
  have hu_eval : ∀ {d : ℕ} (hd : d ∣ Q) (χ : DirichletCharacter ℂ d),
      χ (-1 : ZMod d) * χ (m : ZMod d) * (χ⁻¹) (n : ZMod d) = χ (u d hd : ZMod d) := by
    intro d hd χ
    have hn_unit : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr (hn.coprime_dvd_right hd)
    have hinv : (χ⁻¹) (n : ZMod d) =
        χ (((ZMod.unitOfCoprime n (hn.coprime_dvd_right hd))⁻¹ : (ZMod d)ˣ) : ZMod d) := by
      have hcoe : (n : ZMod d) = (ZMod.unitOfCoprime n (hn.coprime_dvd_right hd) : ZMod d) := by
        rw [ZMod.coe_unitOfCoprime]
      rw [hcoe, MulChar.inv_apply, Ring.inverse_unit]
    rw [hinv, show (m : ZMod d) = (ZMod.unitOfCoprime m (hm.coprime_dvd_right hd) : ZMod d) from
      (ZMod.coe_unitOfCoprime _ _).symm,
      show (-1 : ZMod d) = ((-1 : (ZMod d)ˣ) : ZMod d) by simp,
      ← map_mul, ← map_mul]
    rfl
  have hu_one_iff : ∀ {d : ℕ} (hd : d ∣ Q), ((u d hd : ZMod d) = 1) ↔ d ∣ m + n := by
    intro d hd
    set un : (ZMod d)ˣ := ZMod.unitOfCoprime n (hn.coprime_dvd_right hd)
    have hun_val : (un : ZMod d) = (n : ZMod d) := ZMod.coe_unitOfCoprime _ _
    have hu_val : (u d hd : ZMod d) = (-(m : ZMod d)) * (un⁻¹ : (ZMod d)ˣ) := by
      simp [u, un, ZMod.coe_unitOfCoprime]
    rw [hu_val]
    constructor
    · intro h
      have hmul := congrArg (fun x : ZMod d => x * (un : ZMod d)) h
      rw [mul_assoc, Units.inv_mul, mul_one, one_mul, hun_val] at hmul
      have hsum : ((m + n : ℕ) : ZMod d) = 0 := by
        rw [Nat.cast_add, ← hmul, add_neg_cancel]
      exact (ZMod.natCast_eq_zero_iff (m + n) d).mp hsum
    · intro hdvd
      have hsum : ((m + n : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (m + n) d).mpr hdvd
      have hmn : -(m : ZMod d) = (n : ZMod d) := by
        rw [Nat.cast_add] at hsum
        linear_combination -hsum
      rw [hmn, ← hun_val, Units.mul_inv]
  let f : ℕ → ℂ := fun d =>
    if hd : d ∣ Q then
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
        χ (u d hd : ZMod d)
    else 0
  let g : ℕ → ℂ := fun d =>
    if hd : d ∣ Q then
      ∑ χ : DirichletCharacter ℂ d, χ (u d hd : ZMod d)
    else 0
  have hsum_fg : ∀ d > 0, d ∈ {k : ℕ | k ∣ Q} → ∑ c ∈ d.divisors, f c = g d := by
    intro d _ hd
    change d ∣ Q at hd
    have : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) hd⟩
    simp only [g, dite_eq_left hd]
    have hpart :
        (∑ χ : DirichletCharacter ℂ d, χ (u d hd : ZMod d)) =
          ∑ c ∈ d.divisors, ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = c),
            χ (u d hd : ZMod d) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun χ _ => Nat.mem_divisors.mpr ⟨DirichletCharacter.conductor_dvd_level χ, NeZero.ne d⟩) _
    rw [hpart]
    apply Finset.sum_congr rfl
    intro c hc_mem
    have hcd : c ∣ d := (Nat.mem_divisors.mp hc_mem).1
    have hc : c ∣ Q := hcd.trans hd
    have : NeZero c := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne d) hcd⟩
    simp only [f, dite_eq_left hc]
    refine Finset.sum_bij (fun ψ _ => DirichletCharacter.changeLevel hcd ψ) ?_ ?_ ?_ ?_
    · intro ψ hψ
      have hprim : ψ.IsPrimitive := (Finset.mem_filter.mp hψ).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [DirichletCharacter.conductor_changeLevel ψ hcd]
      exact hprim
    · intro ψ₁ _ ψ₂ _ heq
      exact DirichletCharacter.changeLevel_injective hcd heq
    · intro χ hχ
      have hcon : χ.conductor = c := (Finset.mem_filter.mp hχ).2
      have hcc : χ.conductor ∣ c := dvd_of_eq hcon
      let ψ : DirichletCharacter ℂ c := DirichletCharacter.changeLevel hcc χ.primitiveCharacter
      refine ⟨ψ, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        show ψ.conductor = c
        rw [DirichletCharacter.conductor_changeLevel χ.primitiveCharacter hcc]
        have hp := χ.primitiveCharacter_isPrimitive
        rw [DirichletCharacter.isPrimitive_def] at hp
        rw [hp, hcon]
      · dsimp only [ψ]
        rw [← DirichletCharacter.changeLevel_trans χ.primitiveCharacter hcc hcd]
        exact χ.changeLevel_primitiveCharacter
    · intro ψ _
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hcd (u d hd),
        ← ZMod.unitsMap_val hcd (u d hd), hu_map hcd hd]
  have he := hsum_fg Q (Nat.pos_of_ne_zero (NeZero.ne Q)) (dvd_refl Q)
  calc
    _ = ∑ c ∈ Q.divisors, f c := by
      apply sum_congr rfl
      intro c hc
      obtain ⟨hcq,_⟩ := Nat.mem_divisors.mp hc
      have hc0 := ne_zero_of_dvd_ne_zero (NeZero.ne Q) hcq
      simp only [kernel, prim, dite_eq_right hc0, ← MulChar.star_apply, f, dite_eq_left hcq, MulChar.star_eq_inv]
      apply sum_congr rfl
      intro χ _
      exact hu_eval hcq χ
    _ = g Q := he
    _ = _ := by simp only [g, dite_eq_left (dvd_refl Q), DirichletCharacter.sum_characters_eq ℂ,hu_one_iff]

/-- For modulus one the unique character contributes one to every pair. -/
theorem kernel_one (n m : ℕ) : kernel 1 n m = 1 := by
  simpa using kernel_divisor_sum (Q := 1) n m (Nat.coprime_one_right _)

theorem kernel_divisor_sum_real {Q : ℕ} [NeZero Q] (n m : ℕ) (hcop : (n*m).Coprime Q) :
    (∑ q ∈ Q.divisors, (kernel q n m).re) = if Q ∣ n + m then (Q.totient : ℝ) else 0 := by
  have h := congrArg Complex.re (kernel_divisor_sum n m hcop)
  split_ifs at h ⊢ <;> simpa using h

/-- Separating the modulus-one term matches the residual conductor range in the spectrum. -/
theorem sum_divisors_split_one {A : Type*} [AddCommMonoid A] {Q : ℕ} (hQ : Q ≠ 0)
    (f : ℕ → A) : f 1 + (∑ q ∈ Q.divisors.filter (fun q => 2 ≤ q), f q) =
      ∑ q ∈ Q.divisors, f q := by
  classical
  have he : Q.divisors.filter (fun q => 2 ≤ q) = Q.divisors.erase 1 := by
    ext q
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hq, hq2⟩
      exact ⟨by omega, hq⟩
    · rintro ⟨hq1, hq⟩
      have hq0 := Nat.pos_of_mem_divisors hq
      exact ⟨hq, by omega⟩
  rw [he, add_sum_erase _ f (Nat.mem_divisors.mpr ⟨one_dvd Q, hQ⟩)]

/-- The principal term supplies the missing unit contribution pointwise. -/
theorem one_add_kernel_tail {Q : ℕ} [NeZero Q] (n m : ℕ) (hcop : (n*m).Coprime Q) :
    1 + (∑ q ∈ Q.divisors.filter (fun q => 2 ≤ q), (kernel q n m).re) =
      if Q ∣ n + m then (Q.totient : ℝ) else 0 := by
  simpa only [kernel_one, Complex.one_re] using
    (sum_divisors_split_one (NeZero.ne Q) (fun q => (kernel q n m).re)).trans
      (kernel_divisor_sum_real n m hcop)

end Proj
end

section
namespace Proj

/- The lattice reduction specializes the integer-multiple argument of
`AlpogeRouteRatiosSqrtIntegerStretchedSincLatticeAux.lattice` in
`Conjectures/Goldbach/AlpogeRouteRatiosSqrtIntegerStretchedSincLattice.lean`,
at repository revision 6899cb456301ea6cf25c19f1a1198a6be4a8b56a. -/
private theorem w_zero_half_lattice {N s : ℕ} (hN : 0 < N) (he : Even N)
    (hd : N / 2 ∣ s) (hne : s ≠ N) : w ((s : ℝ) / N) = 0 := by
  obtain ⟨k, hk⟩ := hd
  have hn : N = 2 * (N / 2) := (Nat.mul_div_cancel' he.two_dvd).symm
  have hNr : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hn
  have hsr : (s : ℝ) = ((N / 2 : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hk
  have harg : 2 * Real.pi * ((s : ℝ) / N - 1) = (((k : ℤ) - 2 : ℤ) : ℝ) * Real.pi := by
    push_cast
    field_simp [show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne']
    rw [hsr, hNr]
    ring
  have hk2 : (k : ℤ) - 2 ≠ 0 := by
    intro hz
    have hk' : k = 2 := by omega
    apply hne
    rw [hk, hk', mul_comm, ← hn]
  have hz : (((k : ℤ) - 2 : ℤ) : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hk2) Real.pi_ne_zero
  rw [w, harg, Real.sinc_of_ne_zero hz, Real.sin_int_mul_pi, zero_div]
  ring

theorem coprimeCount_project {N : ℕ} (hN : 0 < N) (he : Even N) (η : ℝ) :
    (∑' p : ℕ × ℕ, if N / 2 ∣ p.1 + p.2 then coprimeCount N η p else 0) =
      (N : ℝ) * mass N η := by
  classical
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hdN : N / 2 ∣ N := ⟨2, by rw [mul_comm, Nat.mul_div_cancel' he.two_dvd]⟩
  have hoff (p : ℕ × ℕ) (hp : p ∉ Finset.HasAntidiagonal.antidiagonal N) :
      (if N / 2 ∣ p.1 + p.2 then coprimeCount N η p else 0) = 0 := by
    by_cases hd : N / 2 ∣ p.1 + p.2
    · have hne : p.1 + p.2 ≠ N := fun h => hp (Finset.HasAntidiagonal.mem_antidiagonal.mpr h)
      have hz := w_zero_half_lattice hN he hd hne
      rw [Nat.cast_add] at hz
      simp [hd, coprimeCount, count, hz]
    · simp only [hd, ↓reduceIte]
  rw [tsum_eq_sum hoff]
  calc
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, coprimeCount N η p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.HasAntidiagonal.mem_antidiagonal.mp hp, hdN, ↓reduceIte]
    _ = ∑ n ∈ Finset.range (N + 1), coprimeCount N η (n, N - n) :=
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (coprimeCount N η) N
    _ = _ := by
      rw [mass, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnN := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      have harg : ((n : ℝ) + ((N - n : ℕ) : ℝ)) / N = 1 := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hnN, div_self hN0]
      have hw1 : w 1 = 1 := by simp [w]
      have hc : N.Coprime (n * (N - n)) ↔ N.Coprime n := by
        rw [Nat.coprime_mul_iff_right, Nat.coprime_self_sub_right hnN, and_self]
      simp only [coprimeCount, count, hc, harg, hw1, mul_one]
      split_ifs
      · rw [show (n : ℝ) / N * (((N - n : ℕ) : ℝ) / N) =
            (n : ℝ) * ((N - n : ℕ) : ℝ) / (N : ℝ) ^ 2 by ring,
          Real.sqrt_div (by positivity), Real.sqrt_sq (Nat.cast_nonneg N)]
        field_simp [hN0]
      · simp

theorem coprimeCount_project_totient {N : ℕ} (hN : 0 < N) (he : Even N) (η : ℝ) :
    (∑' p : ℕ × ℕ, coprimeCount N η p *
      (if N / 2 ∣ p.1 + p.2 then ((N / 2).totient : ℝ) else 0)) =
      ((N / 2).totient : ℝ) * ((N : ℝ) * mass N η) := by
  rw [← coprimeCount_project hN he, ← tsum_mul_left]
  apply tsum_congr
  intro p
  split_ifs <;> simp [mul_comm]

end Proj
end

section
open Finset Real
namespace Proj

theorem coeff_sum {N : ℕ} (hN : 0 < N) {η : ℝ} (he : η ≤ 1/16) (j : ℕ) :
    Summable (fun n => ‖coeff N j n η‖) := by
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (Real.summable_pow_mul_exp_neg_nat_mul
    (j+2) (show 0 < 84/(N:ℝ) by positivity))
  intro n
  rw [coeff]
  split_ifs with hc
  · by_cases hn : n = 0
    · subst n; simp [anchor]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have ha0 : 0 ≤ anchor η n := by
      simp only [anchor, if_neg hn, sub_nonneg]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have ha : anchor η n ≤ 1 := by simp [anchor, hn, Real.rpow_nonneg]
    have hl : Λ n ≤ n := (ArithmeticFunction.vonMangoldt_le_log).trans (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ))])
    have h1 : Λ n / Real.sqrt (n:ℝ) ≤ n :=
      (div_le_self (ArithmeticFunction.vonMangoldt_nonneg) (Real.one_le_sqrt.mpr hn1)).trans hl
    have h2 : (n:ℝ)/N ≤ n := div_le_self (by positivity) hNr
    have h3 : 0 ≤ Λ n / Real.sqrt (n:ℝ) := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    rw [Real.norm_of_nonneg (by positivity), show -(84/(N:ℝ)) * n = -84*(n:ℝ)/N by ring]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    calc
      _ ≤ (n:ℝ) * 1 * (n:ℝ)^(j+1) := by gcongr
      _ = _ := by rw [mul_one, pow_succ (n:ℝ) (j+1)]; ring
  · rw [norm_zero]; positivity

private theorem coeff_split {N n : ℕ} (hn : N.Coprime n) (j : ℕ) (η : ℝ) :
    coeff N j n η = ((Λ n * anchor η n * Real.sqrt n / N) * Real.exp (-84*(n:ℝ)/N)) *
      ((n:ℝ)/N)^j := by
  by_cases h : n=0
  · subst n; simp [coeff, hn, anchor]
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hp : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [coeff, if_pos hn, pow_succ]
  have hnS : (n:ℝ) / Real.sqrt n = Real.sqrt n := (div_eq_iff hp.ne').mpr (by nlinarith only [hs])
  calc
    _ = Λ n * anchor η n * ((n:ℝ)/Real.sqrt n) / N * Real.exp (-84*(n:ℝ)/N) * ((n:ℝ)/N)^j := by ring
    _ = _ := by rw [hnS]
end Proj
namespace Proj
open Finset
theorem bin_point {N : ℕ} (hN : 0 < N) (η : ℝ) (p : ℕ × ℕ) :
    Real.exp 84 * (∑ j ∈ range 65, (Nat.choose 64 j : ℝ) *
        coeff N j p.1 η * coeff N (64-j) p.2 η) *
      Real.sinc (2*Real.pi*(((p.1:ℝ)+(p.2:ℝ))/N-1))^2 = coprimeCount N η p / N := by
  obtain ⟨n,m⟩ := p
  dsimp only
  by_cases hc : N.Coprime (n*m)
  · obtain ⟨hn, hm⟩ := Nat.coprime_mul_iff_right.mp hc
    let A (i : ℕ) := (Λ i * anchor η i * Real.sqrt i / N) * Real.exp (-84*(i:ℝ)/N)
    have hbin : (∑ j ∈ range 65, (Nat.choose 64 j:ℝ)*coeff N j n η*coeff N (64-j) m η) =
        (A n * A m) * (((n:ℝ)/N)+((m:ℝ)/N))^64 := by
      rw [add_pow, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [coeff_split hn, coeff_split hm]
      dsimp [A]
      ring
    rw [hbin]
    simp only [coprimeCount, ite_eq_left hc, count, w]
    have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
    have hrt : Real.sqrt (((n:ℝ)/N)*((m:ℝ)/N)) =
        Real.sqrt n * Real.sqrt m / N := by
      rw [div_mul_div_comm, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        ← sq, Real.sqrt_sq hNr.le]
    rw [hrt, ← add_div]
    have he : Real.exp (84*(1-((n:ℝ)+(m:ℝ))/N)) =
        Real.exp 84 * Real.exp (-84*(n:ℝ)/N) * Real.exp (-84*(m:ℝ)/N) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [he]
    dsimp [A]
    ring
  · have hh := mt Nat.coprime_mul_iff_right.mpr hc
    push_neg at hh
    by_cases hn : N.Coprime n
    · have hm := hh hn
      simp [coeff, hn, hm, coprimeCount, hc]
    · simp [coeff, hn, coprimeCount, hc]
end Proj
end

section
namespace Proj
noncomputable section

open MeasureTheory Set Complex Finset
open DyadicSelector (phase phase_norm freq scalar line series finite_series char_series abs_char)

def bin (N : ℕ) (η : ℝ) (p : ℕ × ℕ) : ℝ :=
  ∑ j ∈ range 65, (Nat.choose 64 j : ℝ) * coeff N j p.1 η * coeff N (64-j) p.2 η

def sel (N : ℕ) (p : ℕ × ℕ) : ℝ :=
  Real.sinc (2*Real.pi*(((p.1 : ℝ)+(p.2 : ℝ))/(N : ℝ)-1))^2

private def tent (θ : ℝ) : ℂ := (((1-|θ|/2)/2 : ℝ) : ℂ)

private theorem tent_phase (x : ℝ) :
    (∫ θ : ℝ in Icc (-2 : ℝ) 2, tent θ * phase θ x) =
      ((Real.sinc (2*Real.pi*x)^2 : ℝ) : ℂ) := by
  have h := ProjInput.angularSelector
    2 (x + 1) (by decide)
  simpa only [Nat.cast_ofNat, add_sub_cancel_right, tent, phase, mul_comm Real.pi (2:ℝ)] using h

/- Adapted from DyadicSelector.angular in
AlpogeRouteRatiosSqrtDyadicPrimeSpectrumSelector/Angle.lean, using the normalized
measure on the doubled band and the published stretched transform. -/
private theorem angular_two {ι : Type*} [Countable ι] (c : ι → ℂ)
    (hc : Summable (fun i => ‖c i‖)) (v : ι → ℝ) :
    (∫ θ : ℝ in Icc (-2:ℝ) 2, ((1-|θ|/2)/2)*(series c v θ).re) =
      (∑' i, c i*((Real.sinc (2*Real.pi*v i)^2:ℝ):ℂ)).re := by
  let μ := volume.restrict (Icc (-2:ℝ) 2)
  let term := fun i θ => c i*(tent θ*phase θ (v i))
  have hterm (i : ι) : Continuous (term i) := by unfold term tent phase; fun_prop
  have hs : Continuous (series c v) := by
    apply continuous_tsum (fun i => ?_) hc
    · intro i x; simp [phase_norm]
    · unfold phase; fun_prop
  have hint (i : ι) : Integrable (term i) μ := (hterm i).integrableOn_Icc
  have bound : Summable fun i => ∫ θ, ‖term i θ‖ ∂μ := by
    simpa only [term,norm_mul,phase_norm,mul_one,integral_const_mul] using
      hc.mul_right (∫ θ, ‖tent θ‖ ∂μ)
  have hsum (θ : ℝ) : tent θ*series c v θ = ∑' i, term i θ := by
    rw [series,← tsum_mul_left]
    exact tsum_congr (fun i => by unfold term; ring)
  have int (i : ι) : (∫ θ, term i θ ∂μ) = c i*((Real.sinc (2*Real.pi*v i)^2:ℝ):ℂ) := by
    simp only [term,integral_const_mul,μ,tent_phase]
  have hswap := (integral_tsum_of_summable_integral_norm hint bound).symm
  simp_rw [← hsum,int] at hswap
  have hcont : Continuous (fun θ => tent θ*series c v θ) :=
    (show Continuous tent by unfold tent; fun_prop).mul hs
  have hre := integral_re (μ:=μ) hcont.integrableOn_Icc
  rw [hswap] at hre
  simpa [μ,tent,Complex.mul_re] using hre

theorem spectrum_series (q N : ℕ) [NeZero q] (η : ℝ)
    (hcoef : ∀ j, Summable (fun n => ‖coeff N j n η‖)) :
    Summable (fun p : ℕ × ℕ => (bin N η p : ℂ)*kernel q p.1 p.2*(sel N p : ℂ)) ∧
    spectrum q N η = (∑' p : ℕ × ℕ, (bin N η p : ℂ)*kernel q p.1 p.2*(sel N p : ℂ)).re := by
  classical
  let a (j n : ℕ) : ℂ := coeff N j n η
  let b (χ : DirichletCharacter ℂ q) (j : ℕ) (p : ℕ × ℕ) : ℂ :=
    (Nat.choose 64 j : ℂ) * (scalar (a j) (a (64-j)) p * DyadicSelector.kernel χ p)
  let d (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ) := ∑ j ∈ range 65, b χ j p
  let c (p : ℕ × ℕ) := ∑ χ ∈ prim q, d χ p
  have ha (j : ℕ) : Summable (fun n => ‖a j n‖) := by simpa [a] using hcoef j
  have hb (χ : DirichletCharacter ℂ q) (j : ℕ) : Summable (fun p => ‖b χ j p‖) := by
    simpa only [b, norm_mul] using
      (abs_char χ (a j) (a (64-j)) (ha j) (ha (64-j))).mul_left ‖(Nat.choose 64 j : ℂ)‖
  have hd (χ : DirichletCharacter ℂ q) (θ : ℝ) := finite_series (range 65) (b χ)
    (fun j _ => hb χ j) (freq N) θ
  have hc (θ : ℝ) := finite_series (prim q) d (fun χ _ => (hd χ θ).1) (freq N) θ
  have hF (j : ℕ) (χ : DirichletCharacter ℂ q) (θ : ℝ) :
      F q N j χ η θ = line N χ (a j) θ := by
    apply tsum_congr
    intro n
    simp [a, phase, div_eq_mul_inv, mul_assoc]
  have hj (χ : DirichletCharacter ℂ q) (j : ℕ) (θ : ℝ) :
      phase θ (-1) * (χ (-1 : ZMod q) *
        ((Nat.choose 64 j : ℂ) * F q N j χ η θ * star (F q N (64-j) χ η (-θ)))) =
        series (b χ j) (freq N) θ := by
    rw [hF,hF]
    have h := char_series N χ (a j) (a (64-j)) (ha j) (ha (64-j)) θ
    have hscale : series (b χ j) (freq N) θ =
        (Nat.choose 64 j : ℂ) * series
          (fun p => scalar (a j) (a (64-j)) p * DyadicSelector.kernel χ p) (freq N) θ := by
      unfold series
      rw [← tsum_mul_left]
      exact tsum_congr (fun p => by dsimp only [b]; ring)
    rw [hscale, ← h]
    ring
  have hχ (χ : DirichletCharacter ℂ q) (θ : ℝ) :
      phase θ (-1) * (χ (-1 : ZMod q) * ∑ j ∈ range 65,
        (Nat.choose 64 j : ℂ)*F q N j χ η θ*star (F q N (64-j) χ η (-θ))) =
        series (d χ) (freq N) θ := by
    simp only [Finset.mul_sum]
    exact (Finset.sum_congr rfl (fun j _ => hj χ j θ)).trans (hd χ θ).2.symm
  have hcenter (θ : ℝ) : Complex.exp (-((2*Real.pi*θ:ℝ):ℂ)*I) = phase θ (-1) := by
    simp [phase]
  have hleft (θ : ℝ) : phase θ (-1)*(∑ χ ∈ prim q, χ (-1 : ZMod q)*∑ j ∈ range 65,
      (Nat.choose 64 j : ℂ)*F q N j χ η θ*star (F q N (64-j) χ η (-θ))) =
      series c (freq N) θ := by
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl (fun χ _ => hχ χ θ)).trans (hc θ).2.symm
  have heq (p : ℕ × ℕ) : c p = (bin N η p : ℂ) * kernel q p.1 p.2 := by
    rw [kernel_pos, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    simp only [d, bin, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [b,a,scalar,DyadicSelector.kernel,Complex.star_def,Complex.conj_ofReal]
    ring
  have hnorm : Summable (fun p : ℕ × ℕ => ‖c p‖) := (hc 0).1
  constructor
  · apply hnorm.of_norm_bounded
    intro p
    have hs : ‖(sel N p : ℂ)‖ ≤ 1 := by
      simpa [sel,abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one
        (2*Real.pi*(((p.1:ℝ)+(p.2:ℝ))/(N:ℝ)-1))) 2
    rw [← heq, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hs
  · unfold spectrum
    simp_rw [hcenter,hleft]
    rw [angular_two c hnorm]
    simp only [heq, freq, sel]

theorem spectrum_scaled (q N : ℕ) [NeZero q] (η : ℝ)
    (hcoef : ∀ j, Summable (fun n => ‖coeff N j n η‖))
    (hp : ∀ p, Real.exp 84 * bin N η p * sel N p = coprimeCount N η p/(N : ℝ)) :
    Summable (fun p : ℕ × ℕ => (coprimeCount N η p/(N:ℝ))*(kernel q p.1 p.2).re) ∧
    Real.exp 84 * spectrum q N η =
      ∑' p : ℕ × ℕ, (coprimeCount N η p/(N:ℝ))*(kernel q p.1 p.2).re := by
  obtain ⟨hs,heq⟩ := spectrum_series q N η hcoef
  have h (p : ℕ × ℕ) : Real.exp 84 *
      ((bin N η p : ℂ)*kernel q p.1 p.2*(sel N p : ℂ)).re =
      (coprimeCount N η p/(N:ℝ))*(kernel q p.1 p.2).re := by
    rw [← hp p]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
    ring
  constructor
  · simpa only [h] using (Complex.hasSum_re hs.hasSum).summable.mul_left (Real.exp 84)
  · rw [heq, Complex.re_tsum hs, ← tsum_mul_left]
    exact tsum_congr h

end
end Proj
end

section
namespace Proj

/-- Assemble the primitive kernels and evaluate the resulting divisibility projection. -/
theorem assemble {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) (η : ℝ)
    (hs : ∀ (q : ℕ) [NeZero q], Summable
      (fun p : ℕ × ℕ => coprimeCount N η p * (kernel q p.1 p.2).re))
    (hv : ∀ (q : ℕ) [NeZero q], Real.exp 84 * spectrum q N η =
      (∑' p : ℕ × ℕ, coprimeCount N η p * (kernel q p.1 p.2).re) / (N : ℝ))
    (hm : (∑' p : ℕ × ℕ, if N/2 ∣ p.1 + p.2 then coprimeCount N η p else 0) =
      (N : ℝ) * mass N η) :
    P0 N η + remaining N η = ((N/2).totient : ℝ) / (N.totient : ℝ) * mass N η := by
  classical
  let Q := N / 2
  have hQ0 : Q ≠ 0 := by dsimp [Q]; omega
  let : NeZero Q := ⟨hQ0⟩
  have hQN : Q ∣ N := Nat.div_dvd_of_dvd (even_iff_two_dvd.mp hEven)
  let D := Q.divisors.filter (fun q => 2 ≤ q)
  let A := coprimeCount N η
  let S (q : ℕ) : ℝ := ∑' p : ℕ × ℕ, A p * (kernel q p.1 p.2).re
  have hP : P0 N η = S 1 / ((N : ℝ) * (N.totient : ℝ)) := by
    simp only [P0, S, kernel_one, Complex.one_re, mul_one, A]
  have hR : remaining N η = (∑ q ∈ D, S q) / ((N : ℝ) * (N.totient : ℝ)) := by
    change Real.exp 84 / (N.totient : ℝ) * (∑ q ∈ D,
      if hq : q = 0 then 0 else @spectrum q N ⟨hq⟩ η) = _
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro q hq
    have hq0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hq).1).ne'
    let : NeZero q := ⟨hq0⟩
    rw [dite_eq_right hq0]
    have hspec : Real.exp 84 * spectrum q N η = S q / (N : ℝ) := hv q
    calc
      _ = (Real.exp 84 * spectrum q N η) / (N.totient : ℝ) := by ring
      _ = _ := by rw [hspec, div_div]
  have hinner (p : ℕ × ℕ) :
      (∑ q ∈ Q.divisors, A p * (kernel q p.1 p.2).re) =
        (Q.totient : ℝ) * (if Q ∣ p.1 + p.2 then A p else 0) := by
    rw [← Finset.mul_sum]
    by_cases hc : N.Coprime (p.1*p.2)
    · rw [kernel_divisor_sum_real _ _ (hc.symm.coprime_dvd_right hQN)]
      split_ifs <;> ring
    · have hA : A p = 0 := by simp [A, coprimeCount, hc]
      rw [hA]
      split_ifs <;> ring
  have hmass : (∑ q ∈ Q.divisors, S q) = (Q.totient : ℝ) * ((N : ℝ) * mass N η) := by
    calc
      _ = ∑' p : ℕ × ℕ, ∑ q ∈ Q.divisors, A p * (kernel q p.1 p.2).re := by
        refine (Summable.tsum_finsetSum fun q hq => ?_).symm
        let : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
        exact hs q
      _ = ∑' p : ℕ × ℕ, (Q.totient : ℝ) * (if Q ∣ p.1 + p.2 then A p else 0) :=
        tsum_congr hinner
      _ = _ := by rw [tsum_mul_left, hm]
  rw [hP, hR, ← add_div, sum_divisors_split_one hQ0 S, hmass]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hφ0 : (N.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < N by omega)).ne'
  change _ = (Q.totient : ℝ) / (N.totient : ℝ) * _
  field_simp

end Proj
end

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledCoprimeResidualProjection : (by
  classical
  exact
    let w := fun u : ℝ =>
      u^64*Real.exp (84*(1-u))*(Real.sinc (2*Real.pi*(u-1)))^2
    let Λ := ArithmeticFunction.vonMangoldt
    let integralMain := (Real.pi/8)*(∫ u : ℝ in Set.Ioi (0 : ℝ), u^2*w u)
    let count := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N*((p.2 : ℝ)/N))*Λ p.1*Λ p.2*
        w (((p.1 : ℝ)+(p.2 : ℝ))/N)
    let anchor := fun (η : ℝ) (n : ℕ) => if n = 0 then (0 : ℝ) else 1-(n : ℝ)^(η-5/2)
    let coprimeCount := fun (N : ℕ) (η : ℝ) (p : ℕ × ℕ) =>
      if N.Coprime (p.1*p.2) then count N p*anchor η p.1*anchor η p.2 else 0
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let P0 := fun (N : ℕ) (η : ℝ) =>
      (∑' p : ℕ × ℕ, coprimeCount N η p)/((N : ℝ)*(N.totient : ℝ))
    let coeff := fun (N j n : ℕ) (η : ℝ) =>
      if N.Coprime n then
        Λ n/Real.sqrt (n : ℝ)*anchor η n*((n : ℝ)/(N : ℝ))^(j+1)*
          Real.exp (-84*(n : ℝ)/(N : ℝ))
      else 0
    let F := fun (q N j : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η θ : ℝ) =>
      ∑' n : ℕ, (coeff N j n η : ℂ)*χ (n : ZMod q)*
        Complex.exp (((2*Real.pi*θ*(n : ℝ)/(N : ℝ) : ℝ) : ℂ)*Complex.I)
    let spectrum := fun (q N : ℕ) [NeZero q] (η : ℝ) =>
      ∫ θ : ℝ in Set.Icc (-2 : ℝ) 2,
        ((1-|θ|/2)/2)*(Complex.exp (-((2*Real.pi*θ : ℝ) : ℂ)*Complex.I)*
          (∑ χ ∈ prim q, χ (-1 : ZMod q)*∑ j ∈ Finset.range 65,
            (Nat.choose 64 j : ℂ)*F q N j χ η θ*star (F q N (64-j) χ η (-θ)))).re
    let remaining := fun (N : ℕ) (η : ℝ) =>
      Real.exp 84/(N.totient : ℝ)*(∑ q ∈ (N/2).divisors.filter (fun q => 2 ≤ q),
        if hq : q = 0 then 0 else @spectrum q N ⟨hq⟩ η)
    let mass := fun (N : ℕ) (η : ℝ) =>
      ∑ n ∈ Finset.range (N+1),
        if N.Coprime n then
          Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2*
            Λ n*Λ (N-n)*anchor η n*anchor η (N-n)
        else 0
    ∀ (N : ℕ), 4 ≤ N → Even N →
      ∀ η : ℝ, 0 < η → η ≤ 1/16 →
        P0 N η+remaining N η = ((N/2).totient : ℝ)/(N.totient : ℝ)*mass N η) := by
  dsimp only
  intro N hN he η hη hη'
  have hpos : 0 < N := by omega
  have hr : (N : ℝ) ≠ 0 := by positivity
  have hq (q : ℕ) [NeZero q] := Proj.spectrum_scaled q N η (Proj.coeff_sum hpos hη')
    (fun p => Proj.bin_point hpos η p)
  have scale (q : ℕ) (p : ℕ × ℕ) :
      (Proj.coprimeCount N η p / (N:ℝ) * (Proj.kernel q p.1 p.2).re) * N =
        Proj.coprimeCount N η p * (Proj.kernel q p.1 p.2).re := by field_simp
  apply Proj.assemble hN he η
  · intro q _
    simpa only [scale] using (hq q).1.mul_right (N:ℝ)
  · intro q _
    rw [(hq q).2, eq_div_iff hr, ← tsum_mul_right]
    exact tsum_congr (scale q)
  · exact Proj.coprimeCount_project hpos he η
