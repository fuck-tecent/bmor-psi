import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part019
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part018
import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Identity
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.FourierKloosterman
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.KloostermanSum
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.LargeXKl
import Conjectures.SieveParity.KloostermanGeneralWeilBound

section
-- Ported from AnalyticNumberTheory.DirichletSeries.LogWeightedInversion in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.DirichletSeries

def logPerronTrace (F : ℂ → ℂ) (σ x t : ℝ) : ℂ :=
  F ((σ : ℂ)+t*I) * logPerronKernel σ (Real.log x) t

def logPerronIntegral (F : ℂ → ℂ) (σ x : ℝ) : ℂ :=
  (∫ t : ℝ, logPerronTrace F σ x t)/(2*Real.pi)

theorem logPerronTrace_eq_cpow (F : ℂ → ℂ) (σ : ℝ) {x : ℝ} (hx : 0<x) (t : ℝ) :
    logPerronTrace F σ x t =
      F ((σ : ℂ)+t*I)*(x : ℂ)^((σ : ℂ)+t*I)/(((σ : ℂ)+t*I)^2) := by
  rw [logPerronTrace, logPerronKernel, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, mul_comm ((σ : ℂ)+t*I), mul_div_assoc]

theorem logWeightedSum_eq_logPerronIntegral {a : ℕ → ℂ} {x σ : ℝ} (hx : 0<x) (hσ : 0<σ)
    (h : LSeriesSummable a (σ : ℂ)) : logWeightedSum a x = logPerronIntegral (LSeries a) σ x := by
  rw [logWeightedSum_eq_perron hx hσ h, logPerronIntegral]
  simp_rw [logPerronTrace_eq_cpow _ _ hx]

theorem integrable_logPerronTrace_LSeries {a : ℕ → ℂ} {σ : ℝ} (hσ : 0<σ)
    (h : LSeriesSummable a (σ : ℂ)) (x : ℝ) : Integrable (logPerronTrace (LSeries a) σ x) := by
  have H := DirichletFrequency.logarithmic.integrable_sum_logPerron (fun n => a (n+1)) hσ
    ((DirichletFrequency.logarithmic_absConvergesAt a _).mpr h) (Real.log x)
  apply H.congr (ae_of_all _ fun t => ?_)
  change DirichletFrequency.logarithmic.sum (fun n => a (n+1)) ((σ : ℂ)+t*I) * _ = _
  rw [DirichletFrequency.logarithmic_sum a, logPerronTrace,
    (h.of_re_le_re (by simp : (σ : ℂ).re ≤ ((σ : ℂ)+t*I).re)).dirichletSum_eq_LSeries]

theorem norm_logPerronTrace (F : ℂ → ℂ) (σ x t : ℝ) :
    ‖logPerronTrace F σ x t‖ = Real.exp (σ*Real.log x) * (‖F ((σ : ℂ)+t*I)‖ / ‖(σ : ℂ)+t*I‖^2) := by
  have hre : (((σ : ℂ)+t*I)*(Real.log x : ℝ)).re = σ*Real.log x := by simp [Complex.mul_re]
  rw [logPerronTrace, logPerronKernel, norm_mul, norm_div, norm_pow, Complex.norm_exp, hre]
  ring

theorem integrable_logPerronTrace_of_norm {F : ℂ → ℂ} {σ : ℝ} (hσ : 0<σ)
    (hc : Continuous fun t : ℝ => F ((σ : ℂ)+t*I))
    (hi : Integrable fun t : ℝ => ‖F ((σ : ℂ)+t*I)‖ / ‖(σ : ℂ)+t*I‖^2)
    (x : ℝ) : Integrable (logPerronTrace F σ x) := by
  have hm : AEStronglyMeasurable (logPerronTrace F σ x) volume :=
    (hc.mul (continuous_logPerronKernel hσ (Real.log x))).aestronglyMeasurable
  exact (hi.const_mul (Real.exp (σ*Real.log x))).mono' hm
    (ae_of_all _ fun t => (norm_logPerronTrace F σ x t).le)

theorem logPerronIntegral_shift {F : ℂ → ℂ} {a b x C : ℝ} (ha : 0<a) (hab : a≤b)
    (hf : DifferentiableOn ℂ F {z : ℂ | z.re ∈ Icc a b}) (hC : 0≤C)
    (growth : ∀ z : ℂ, z.re ∈ Icc a b → ‖F z‖ ≤ C*(1+‖z‖))
    (left : Integrable (logPerronTrace F a x)) (right : Integrable (logPerronTrace F b x)) :
    logPerronIntegral F a x = logPerronIntegral F b x := by
  let u := Real.log x
  let G (z : ℂ) := F z * (Complex.exp (z*u) / z^2)
  let K := C*(b+2)*Real.exp (b*|u|)
  have hg : DifferentiableOn ℂ G {z : ℂ | z.re ∈ Icc a b} := by
    have he : Differentiable ℂ (fun z : ℂ => Complex.exp (z*(u : ℂ))) := by fun_prop
    have hpow : Differentiable ℂ (fun z : ℂ => z^2) := differentiable_id.pow 2
    exact hf.mul (he.differentiableOn.div hpow.differentiableOn (fun z hz =>
      pow_ne_zero _ fun h => (ha.trans_le hz.1).ne' (by rw [h]; rfl)))
  have li : Integrable (fun t : ℝ => G ((a : ℂ)+t*I)) := left
  have ri : Integrable (fun t : ℝ => G ((b : ℂ)+t*I)) := right
  have H := integral_verticalLine_eq_of_boundary_decay (F := G) hab hg li ri
    (w := fun T : ℝ => K/T) (tendsto_const_nhds.div_atTop tendsto_id) (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      intro v hv y hy
      have hy' : |y|=T := by rcases hy with h|h <;> simp_all [abs_of_nonneg (by linarith : 0≤T)]
      let z := (v : ℂ)+y*I
      have hv₀ := ha.le.trans hv.1
      have hT₀ := zero_lt_one.trans_le hT
      have hn : ‖z‖ ≤ v+T := (norm_add_le ..).trans_eq (by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv₀, hy'])
      have hlin : 1+‖z‖ ≤ (b+2)*T := by
        nlinarith only [hn, hv.2, hT, mul_nonneg ((ha.le.trans hab)) (sub_nonneg.mpr hT)]
      have hE : Real.exp (v*u) ≤ Real.exp (b*|u|) :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self u) hv₀)).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hv.2 (abs_nonneg u)))
      have hnorm : T ≤ ‖z‖ := by simpa [z, hy'] using Complex.abs_im_le_norm z
      have hden := pow_le_pow_left₀ hT₀.le hnorm 2
      change ‖F z * (Complex.exp (z*u)/z^2)‖ ≤ _
      rw [norm_mul, norm_div, norm_pow, Complex.norm_exp, ← mul_div_assoc]
      have hre : (z*(u : ℂ)).re = v*u := by simp [z, Complex.mul_re]
      rw [hre]
      calc
        _ ≤ (C*((b+2)*T)*Real.exp (b*|u|)) / T^2 := by
          exact div_le_div₀ (by positivity [ha.le.trans hab])
            (mul_le_mul ((growth z (by simpa [z] using hv)).trans (mul_le_mul_of_nonneg_left hlin hC)) hE
              (Real.exp_pos _).le (by positivity [ha.le.trans hab])) (sq_pos_of_pos hT₀) hden
        _ = K/T := by dsimp only [K]; field_simp)
  exact congrArg (fun v : ℂ => v/(2*Real.pi)) H

theorem logWeightedSum_eq_of_logPerronContinuation {c : ℕ → ℂ} {F : ℂ → ℂ} {a b x C : ℝ}
    (hx : 0<x) (ha : 0<a) (hab : a≤b) (h : LSeriesSummable c (b : ℂ))
    (hf : DifferentiableOn ℂ F {z : ℂ | z.re ∈ Icc a b}) (hC : 0≤C)
    (growth : ∀ z : ℂ, z.re ∈ Icc a b → ‖F z‖ ≤ C*(1+‖z‖))
    (right : ∀ t : ℝ, F ((b : ℂ)+t*I) = LSeries c ((b : ℂ)+t*I))
    (left : Integrable (logPerronTrace F a x)) :
    logWeightedSum c x = logPerronIntegral F a x := by
  have hb := ha.trans_le hab
  have eq : logPerronTrace F b x = logPerronTrace (LSeries c) b x :=
    funext fun t => by simp only [logPerronTrace, right]
  have hi := integrable_logPerronTrace_LSeries hb h x
  have shift := logPerronIntegral_shift ha hab hf hC growth left (eq ▸ hi)
  rw [shift, logWeightedSum_eq_logPerronIntegral hx hb h, logPerronIntegral, logPerronIntegral, eq]

end AnalyticNumberTheory.DirichletSeries

end

end

section


noncomputable section

open Complex Set MeasureTheory
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletSeries

theorem logWeightedSum_eq_of_laplaceTransform {a : ℕ → ℂ} {G : ℝ → ℂ} {σ x : ℝ}
    (hσ : 0 < σ) (ha : LSeriesSummable a (σ:ℂ)) (hx : 1 < x)
    (hc : ContinuousAt G (Real.log x))
    (hi : IntegrableOn (fun u : ℝ => Complex.exp (-(σ:ℂ)*u)*G u) (Ioi 0))
    (H : ∀ t : ℝ, laplaceTransform G ((σ:ℂ)+t*I) = LSeries a ((σ:ℂ)+t*I)/((σ:ℂ)+t*I)^2) :
    logWeightedSum a x = G (Real.log x) := by
  have hx₀ := zero_lt_one.trans hx
  have htrace : Integrable fun t : ℝ => laplaceTransform G ((σ:ℂ)+t*I) := by
    apply (integrable_logPerronTrace_LSeries hσ ha 1).congr
    apply ae_of_all _ fun t => ?_
    dsimp only
    rw [logPerronTrace_eq_cpow _ _ zero_lt_one,H]
    simp
  have h := laplace_inversion (σ := σ) (Real.log_pos hx) hc hi htrace
  rw [←h,logWeightedSum_eq_perron hx₀ hσ ha,bromwichIntegral]
  congr 1
  apply integral_congr_ae
  apply ae_of_all _ fun t => ?_
  dsimp only
  rw [H,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx₀.ne'),
    ←Complex.ofReal_log hx₀.le,mul_comm ((σ:ℂ)+t*I)]
  ring

end AnalyticNumberTheory.DirichletSeries

end

end
end

section
/- One logarithmic smoothing step gives a Weyl-type sum from the
square-root-height resolvent bound. The real-variable unsmoothing is kept
separate from the continuation and from the modulus endpoint. -/

section
namespace KuznetsovSharp.DivisorGrowth

-- Divisor growth adapted from Crescent12138, ArithmeticDivisorConstantsKit, Apache-2.0.

open scoped BigOperators

namespace LinnikK3Outside.MinorDivisorBounds

/-! ### Section 1: Explicit divisor-function growth `τ(n) ≤ C(δ) · n^δ` -/

private lemma real_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have hale := hle a (Finset.mem_insert_self a s)
    have hsle := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hale hsle hs0 (ha0.trans hale)

private lemma real_prod_le_prod_of_subset {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℝ)
    (h0 : ∀ i ∈ t, 0 ≤ f i) (h1 : ∀ i ∈ t, f i ≤ 1) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  classical
  have hsplit : ∏ i ∈ t, f i = (∏ i ∈ s, f i) * (∏ i ∈ t \ s, f i) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hst]
  rw [hsplit]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (hst hi)
  have hrem1 : ∏ i ∈ t \ s, f i ≤ 1 :=
    real_prod_le_one (t \ s) f (fun i hi => h0 i (Finset.mem_sdiff.mp hi).1)
      (fun i hi => h1 i (Finset.mem_sdiff.mp hi).1)
  nlinarith

/-- For any prime `p`, exponent `k`, and `δ > 0` with `2 ≤ p ^ δ`, we have `k + 1 ≤ (p ^ k) ^ δ`. -/
theorem prime_pow_divisor_div_rpow_le_one {p k : ℕ} {δ : ℝ} (hp : p.Prime)
    (h2 : (2 : ℝ) ≤ (p : ℝ) ^ δ) :
    ((k + 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ δ ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) ^ δ :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (pow_pos hp.pos k)) δ
  rw [div_le_one hpk_pos]
  have hpow : ((p ^ k : ℕ) : ℝ) ^ δ = ((p : ℝ) ^ δ) ^ k := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_comm,
      Real.rpow_mul hp_pos.le, Real.rpow_natCast]
  rw [hpow]
  have h2k : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    have hnat : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        linarith
    exact_mod_cast hnat k
  exact h2k.trans (pow_le_pow_left₀ (by norm_num) h2 k)

/-- Universal per-prime-power divisor ratio bound: for every prime `p`, `k : ℕ`, and `δ > 0`,
`(k + 1) / (p ^ k) ^ δ ≤ 1 + 1 / (δ * log 2)`. -/
theorem prime_pow_divisor_div_rpow_le_const {p k : ℕ} {δ : ℝ} (hp : p.Prime) (hδ : 0 < δ) :
    ((k + 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ δ ≤ 1 + 1 / (δ * Real.log 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogp : Real.log (2 : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hden_pos : 0 < δ * Real.log 2 := mul_pos hδ hlog2
  have hpk_ge : (1 : ℝ) + (k : ℝ) * (δ * Real.log 2) ≤ ((p ^ k : ℕ) : ℝ) ^ δ := by
    have heq : ((p ^ k : ℕ) : ℝ) ^ δ = Real.exp ((k : ℝ) * δ * Real.log (p : ℝ)) := by
      rw [Nat.cast_pow, Real.rpow_def_of_pos (pow_pos hp_pos k), Real.log_pow]
      ring_nf
    rw [heq]
    have h1 := Real.add_one_le_exp ((k : ℝ) * δ * Real.log (p : ℝ))
    have h2 : (k : ℝ) * (δ * Real.log 2) ≤ (k : ℝ) * δ * Real.log (p : ℝ) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have : (k : ℝ) * (δ * Real.log 2) = ((k : ℝ) * δ) * Real.log 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hlogp (mul_nonneg hk0 hδ.le)
    linarith
  have h1_pos : (0 : ℝ) < 1 + (k : ℝ) * (δ * Real.log 2) := by positivity
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) ^ δ := lt_of_lt_of_le h1_pos hpk_ge
  have hstep1 : ((k + 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ δ ≤
      ((k + 1 : ℕ) : ℝ) / (1 + (k : ℝ) * (δ * Real.log 2)) :=
    div_le_div_of_nonneg_left (by positivity) h1_pos hpk_ge
  refine hstep1.trans ?_
  rw [div_le_iff₀ h1_pos]
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hmul : (1 + 1 / (δ * Real.log 2)) * (1 + (k : ℝ) * (δ * Real.log 2)) =
      1 + (k : ℝ) + (k : ℝ) * (δ * Real.log 2) + 1 / (δ * Real.log 2) := by
    field_simp [hden_pos.ne']
    ring
  rw [hmul]
  have hnonneg : (0 : ℝ) ≤ (k : ℝ) * (δ * Real.log 2) + 1 / (δ * Real.log 2) := by positivity
  linarith

/-- Explicit subpolynomial divisor bound: for every `δ > 0`, there is `C > 0` such that
`n.divisors.card ≤ C * n ^ δ` for all `n ≥ 1`. -/
theorem divisor_card_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  let B : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊
  let S : Finset ℕ := (Finset.Icc 2 B).filter Nat.Prime
  let K : ℝ := 1 + 1 / (δ * Real.log 2)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hK1 : 1 ≤ K := by
    dsimp only [K]
    have : 0 ≤ 1 / (δ * Real.log 2) := by positivity
    linarith
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  refine ⟨K ^ S.card, pow_pos hKpos S.card, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hnpos δ
  rw [← div_le_iff₀ hrpow_pos]
  have hcard : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0, Nat.cast_prod]
  have hn_rpow : (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ^ δ := by
    have hfac := Nat.prod_factorization_pow_eq_self hn0
    have hprod : (n.factorization.prod fun p k => p ^ k) =
        ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      rw [Finsupp.prod, Nat.support_factorization]
    rw [hprod] at hfac
    conv_lhs => rw [← hfac]
    rw [Nat.cast_prod]
    have hprod_rpow : ∀ (t : Finset ℕ) (g : ℕ → ℝ), (∀ x ∈ t, 0 ≤ g x) →
        (∏ x ∈ t, g x) ^ δ = ∏ x ∈ t, (g x) ^ δ := by
      intro t g hg
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hg a (Finset.mem_insert_self a t))
            (Finset.prod_nonneg fun x hx => hg x (Finset.mem_insert_of_mem hx)),
          ih fun x hx => hg x (Finset.mem_insert_of_mem hx)]
    exact hprod_rpow _ _ (fun p _ => Nat.cast_nonneg _)
  rw [hcard, hn_rpow, ← Finset.prod_div_distrib]
  let f : ℕ → ℝ := fun p =>
    ((n.factorization p + 1 : ℕ) : ℝ) / ((p ^ n.factorization p : ℕ) : ℝ) ^ δ
  change ∏ p ∈ n.primeFactors, f p ≤ K ^ S.card
  have hf_nonneg : ∀ p ∈ n.primeFactors, 0 ≤ f p := fun p _ => by
    dsimp only [f]; positivity
  have hsplit : ∏ p ∈ n.primeFactors, f p =
      (∏ p ∈ n.primeFactors ∩ S, f p) * (∏ p ∈ n.primeFactors \ S, f p) := by
    rw [← Finset.prod_union disjoint_inf_sdiff, Finset.union_comm, Finset.sdiff_union_inter]
  rw [hsplit]
  have htail : ∏ p ∈ n.primeFactors \ S, f p ≤ 1 := by
    refine real_prod_le_one _ _ (fun p hp => hf_nonneg p (Finset.mem_sdiff.mp hp).1) fun p hp => ?_
    have hpmem : p ∈ n.primeFactors := (Finset.mem_sdiff.mp hp).1
    have hpnotS : p ∉ S := (Finset.mem_sdiff.mp hp).2
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hgtB : B < p := by
      by_contra hle
      have hle' : p ≤ B := not_lt.mp hle
      exact hpnotS (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.two_le, hle'⟩, hprime⟩)
    have h2le : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
      have h1 : (2 : ℝ) ^ (1 / δ) ≤ (B : ℝ) := Nat.le_ceil _
      have h2 : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgtB.le
      have h3 : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := h1.trans h2
      have h4 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h3 hδ.le
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one] at h4
    exact prime_pow_divisor_div_rpow_le_one hprime h2le
  have hhead : ∏ p ∈ n.primeFactors ∩ S, f p ≤ K ^ S.card := by
    have h1 : ∏ p ∈ n.primeFactors ∩ S, f p ≤ ∏ _p ∈ n.primeFactors ∩ S, K := by
      refine real_prod_le_prod _ _ _ (fun p hp => hf_nonneg p (Finset.mem_inter.mp hp).1) fun p hp => ?_
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1
      exact prime_pow_divisor_div_rpow_le_const hprime hδ
    rw [Finset.prod_const] at h1
    have hcard_le : (n.primeFactors ∩ S).card ≤ S.card :=
      Finset.card_le_card Finset.inter_subset_right
    exact h1.trans (pow_le_pow_right₀ hK1 hcard_le)
  have hhead_nn : 0 ≤ ∏ p ∈ n.primeFactors ∩ S, f p :=
    Finset.prod_nonneg fun p hp => hf_nonneg p (Finset.mem_inter.mp hp).1
  calc (∏ p ∈ n.primeFactors ∩ S, f p) * (∏ p ∈ n.primeFactors \ S, f p)
      ≤ (∏ p ∈ n.primeFactors ∩ S, f p) * 1 := mul_le_mul_of_nonneg_left htail hhead_nn
    _ = ∏ p ∈ n.primeFactors ∩ S, f p := mul_one _
    _ ≤ K ^ S.card := hhead

end LinnikK3Outside.MinorDivisorBounds
end KuznetsovSharp.DivisorGrowth
end

section
open Complex MeasureTheory
namespace KloostermanPerron

private theorem line_norm {a:ℝ} (ha:0<a) (ha1:a≤1) (t:ℝ) :
    ‖(a:ℂ)+t*I‖≤1+|t| ∧ 1+|t| ≤ (1+1/a)*‖(a:ℂ)+t*I‖ := by
  let s:ℂ:=(a:ℂ)+t*I
  have r :s.re=a:=by simp [s]
  have i :s.im=t:=by simp [s]
  have x:a≤‖s‖:=r ▸ Complex.re_le_norm s
  have y:|t|≤‖s‖:=i ▸ Complex.abs_im_le_norm s
  constructor
  · exact (norm_add_le ..).trans (by simp [norm_mul,Real.norm_eq_abs,abs_of_pos ha];linarith)
  · have z : 1≤(1/a)*‖s‖ := by rw [one_div,←div_eq_inv_mul,le_div_iff₀ ha,one_mul];exact x
    change _≤(1+1/a)*‖s‖;linarith

/-- Fractional gain in the spacing h of two logarithmic Perron cutoffs.
This bound deliberately gives up an arbitrarily small Hölder exponent so
that no height-dependent truncation is needed. -/
theorem exp_line_increment {a h κ:ℝ} (ha:0<a) (ha1:a≤1) (hh:0<h) (hh1:h≤1)
    (hk:0<κ) (hk1:κ≤1) (t:ℝ) :
    ‖Complex.exp (((a:ℂ)+t*I)*(h:ℂ))-1‖ ≤ 4*(h*(1+|t|))^κ := by
  let s:ℂ:=(a:ℂ)+t*I
  let z:=h*(1+|t|)
  have zn : 0≤z := mul_nonneg hh.le (by positivity)
  have sh : ‖s*(h:ℂ)‖ ≤ z := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    simpa only [z,mul_comm h] using mul_le_mul_of_nonneg_right (line_norm ha ha1 t).1 hh.le
  change ‖Complex.exp (s*(h:ℂ))-1‖ ≤ 4*z^κ
  by_cases hz:z≤1
  · have hp : z≤z^κ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (show 0<z from mul_pos hh (by positivity)) hz hk1
    have hn:=Complex.norm_exp_sub_one_le (sh.trans hz)
    linarith only [hn,sh,hp,zn]
  · have re : (s*(h:ℂ)).re=a*h:=by simp [s,Complex.mul_re]
    have ah:a*h≤1:=by nlinarith only [mul_nonneg (sub_nonneg.mpr ha1) hh.le,hh1]
    have hn:‖Complex.exp (s*(h:ℂ))-1‖≤4 := by
      apply (norm_sub_le ..).trans
      rw [Complex.norm_exp,norm_one,re]
      linarith only [Real.exp_le_exp.mpr ah,Real.exp_one_lt_d9]
    exact hn.trans (by linarith only [Real.one_le_rpow (le_of_not_ge hz) hk.le])

/-- The Mellin finite-difference kernel against a function growing as the
square root of its height has an integrable, cutoff-independent majorant. -/
theorem line_kernel_majorant {a h κ B:ℝ} (ha:0<a) (ha1:a≤1) (hh:0<h) (hh1:h≤1)
    (hk:0<κ) (hk1:κ<1/2) (hB:0≤B) (t:ℝ) (z:ℂ)
    (hz:‖z‖≤B*(1+|t|)^(1/2:ℝ)) :
    ‖z*(Complex.exp (((a:ℂ)+t*I)*(h:ℂ))-1)/(((a:ℂ)+t*I)^2)‖ ≤
      (4*B*(1+1/a)^2)*h^κ * (1+|t|)^(κ-3/2) := by
  let s:ℂ:=(a:ℂ)+t*I
  let v:=1+|t|
  let K:=1+1/a
  have hv:0<v := by dsimp [v];positivity
  have hn : 0<‖s‖:= by
    have r:s.re=a:=by simp [s]
    exact ha.trans_le (r ▸ Complex.re_le_norm s)
  have hbound:v≤K*‖s‖ := (line_norm ha ha1 t).2
  have hnum:=mul_le_mul hz (exp_line_increment ha ha1 hh hh1 hk (by linarith) t) (norm_nonneg _) (mul_nonneg hB (Real.rpow_nonneg hv.le _))
  rw [norm_div,norm_pow,norm_mul]
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  apply hnum.trans
  change B*v^(1/2:ℝ)*(4*(h*v)^κ)≤4*B*K^2*h^κ*v^(κ-3/2)*‖s‖^2
  rw [Real.mul_rpow hh.le hv.le]
  have hvpow : v^(1/2:ℝ)*v^κ=v^(κ-3/2)*v^2 := by
    rw [←Real.rpow_add hv,←Real.rpow_natCast v 2,←Real.rpow_add hv]
    congr 1;norm_num;ring
  have qs:=pow_le_pow_left₀ hv.le hbound 2
  rw [mul_pow] at qs
  calc
    _ = (4*B*h^κ*v^(κ-3/2))*v^2 := by linear_combination (4*B*h^κ)*hvpow
    _ ≤ (4*B*h^κ*v^(κ-3/2))*(K^2*‖s‖^2) := mul_le_mul_of_nonneg_left qs (by positivity)
    _ = _ := by ring

end KloostermanPerron
end

section
open Complex MeasureTheory
namespace KloostermanPerron

noncomputable def trace (F:ℂ→ℂ) (a x t:ℝ):ℂ :=
  F ((a:ℂ)+t*I) * (Complex.exp (((a:ℂ)+t*I)*(Real.log x:ℝ))/(((a:ℂ)+t*I)^2))

theorem integrable_power_height {v:ℝ} (hv:v < -1) :
    Integrable (fun t:ℝ=>(1+|t|)^v) := by
  have bound:(Module.finrank ℝ ℝ:ℝ)< -v := by simp;linarith
  simpa only [Real.norm_eq_abs,neg_neg] using (integrable_one_add_norm (E:=ℝ) bound)

theorem trace_integrable {F:ℂ→ℂ} {a B:ℝ} (ha:0<a) (hB:0≤B)
    (continuousF:Continuous (fun t:ℝ=>F ((a:ℂ)+t*I)))
    (growth:∀t:ℝ,‖F ((a:ℂ)+t*I)‖≤B*(1+|t|)^(1/2:ℝ)) (x:ℝ) :
    Integrable (trace F a x) := by
  let K:=1+1/a
  let J:=Real.exp (a*Real.log x)*B*K^2
  have hi:Integrable (fun t:ℝ=>J*(1+|t|)^(-(3/2):ℝ)) :=
    (integrable_power_height (by norm_num : -(3/2:ℝ) < -1)).const_mul _
  have nz (t:ℝ) : (a:ℂ)+t*I≠0 := by
    intro h; have := congrArg Complex.re h; simp at this;linarith
  have cont:Continuous (trace F a x) := by
    have sl:Continuous (fun t:ℝ=>(a:ℂ)+t*I) := by fun_prop
    have num:Continuous (fun t:ℝ=>Complex.exp (((a:ℂ)+t*I)*(Real.log x:ℝ))) := by fun_prop
    exact continuousF.mul (num.div (sl.pow 2) (fun t=>pow_ne_zero 2 (nz t)))
  apply hi.mono' cont.aestronglyMeasurable (ae_of_all _ (fun t=>?_))
  let s:ℂ:=(a:ℂ)+t*I
  let v:=1+|t|
  have hv:0<v:=by dsimp [v];positivity
  have hsl: 0<‖s‖ := norm_pos_iff.mpr (nz t)
  have rs:s.re=a:=by simp [s]
  have is:s.im=t:=by simp [s]
  have ha' : a≤‖s‖:=rs ▸ Complex.re_le_norm s
  have hi' : |t|≤‖s‖:=is ▸ Complex.abs_im_le_norm s
  have va : 1≤ (1/a)*‖s‖ := by rw [one_div,←div_eq_inv_mul,le_div_iff₀ ha,one_mul];exact ha'
  have low : v≤K*‖s‖ := by dsimp [v,K];linarith
  have q:=pow_le_pow_left₀ hv.le low 2
  rw [mul_pow] at q
  have ep : ‖Complex.exp (s*(Real.log x:ℝ))‖=Real.exp (a*Real.log x) := by simp [Complex.norm_exp,s,Complex.mul_re]
  change ‖F s*(Complex.exp (s*(Real.log x:ℝ))/s^2)‖≤J*v^(-(3/2):ℝ)
  rw [norm_mul,norm_div,norm_pow,ep,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hsl)]
  have ve : v^(1/2:ℝ) = v^(-(3/2):ℝ)*v^2 := by
    rw [←Real.rpow_natCast v 2,←Real.rpow_add hv];norm_num
  have g:=growth t
  change ‖F s‖≤B*v^(1/2:ℝ) at g
  rw [ve] at g
  apply (mul_le_mul_of_nonneg_right g (Real.exp_pos _).le).trans
  dsimp only [J]
  linear_combination (B*v^(-(3/2):ℝ)*Real.exp (a*Real.log x))*q

/-- Difference of logarithmic means with multiplicatively adjacent endpoints. -/
theorem trace_increment_integral {F:ℂ→ℂ} {a κ B:ℝ} (ha:0<a) (ha1:a≤1)
    (hk:0<κ) (hk1:κ<1/2) (hB:0≤B) (continuousF:Continuous (fun t:ℝ=>F ((a:ℂ)+t*I)))
    (growth:∀t:ℝ,‖F ((a:ℂ)+t*I)‖≤B*(1+|t|)^(1/2:ℝ)) :
    ∃ C:ℝ, 0<C ∧ ∀ x h:ℝ, 0<x → 0<h → h≤1 →
      ‖(∫t:ℝ,trace F a (x*Real.exp h) t) - ∫t:ℝ,trace F a x t‖ ≤ C*x^a*h^κ := by
  let J:=4*B*(1+1/a)^2
  let intg:=∫ t:ℝ,(1+|t|)^(κ-3/2)
  have Jn:0≤J:=by dsimp [J];positivity
  have In:0 ≤ intg:=integral_nonneg (fun _=>Real.rpow_nonneg (by positivity) _)
  refine ⟨1+J*intg,by positivity,?_⟩
  intro x h hx hh hh1
  let f (t:ℝ):=trace F a (x*Real.exp h) t - trace F a x t
  have bound (t:ℝ) : ‖f t‖ ≤ (x^a*(J*h^κ))*(1+|t|)^(κ-3/2) := by
    let s:ℂ:=(a:ℂ)+t*I
    have eq : f t=Complex.exp (s*(Real.log x:ℝ)) * (F s*(Complex.exp (s*(h:ℂ))-1)/s^2) := by
      dsimp only [f,trace,s]
      rw [Real.log_mul hx.ne' (Real.exp_pos _).ne',Real.log_exp,Complex.ofReal_add,mul_add,Complex.exp_add]
      ring
    rw [eq,norm_mul,Complex.norm_exp]
    have red : (s*(Real.log x:ℝ)).re=a*Real.log x := by simp [s,Complex.mul_re]
    rw [red,mul_comm a,←Real.rpow_def_of_pos hx]
    exact (mul_le_mul_of_nonneg_left (line_kernel_majorant ha ha1 hh hh1 hk hk1 hB t _ (growth t)) (Real.rpow_nonneg hx.le _)).trans_eq (by ring)
  rw [←integral_sub (trace_integrable ha hB continuousF growth _) (trace_integrable ha hB continuousF growth _)]
  change ‖∫t:ℝ,f t‖ ≤ _
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_of_nonneg (ae_of_all _ (fun t=>norm_nonneg (f t)))
    ((integrable_power_height (by linarith : κ-3/2 < -1)).const_mul (x^a*(J*h^κ))) (ae_of_all _ bound)).trans
  rw [integral_const_mul]
  change _*intg≤_
  nlinarith only [mul_nonneg (Real.rpow_nonneg hx.le a) (Real.rpow_nonneg hh.le κ)]

end KloostermanPerron
end

section
open Finset
namespace KloostermanPerron

/-- The spacing h=X^(-1/3) leaves X^(2/3) possible endpoint terms; the
Weil bound individually therefore costs X^(1/6+e). -/
theorem weil_smoothing_edge (a:ℕ→ℂ) (e K:ℝ) (he:e≤1/2) (hK:0≤K)
    (coeff:∀ n:ℕ, 1≤n → ‖a n‖≤K*(n:ℝ)^(-1/2+e)) (X:ℕ) (hX:1≤X) :
    let x:ℝ:=X
    let h:=x^(-(1/3):ℝ)
    ∑ n∈Finset.Ioc X ⌊x*Real.exp h⌋₊,‖a n‖ ≤ 2*K*x^(1/6+e) := by
  intro x h
  have x1:1≤x:=by change 1≤(X:ℝ);exact_mod_cast hX
  have xp:0<x:=zero_lt_one.trans_le x1
  have hp:0<h:=Real.rpow_pos_of_pos xp _
  have h1:h≤1:=Real.rpow_le_one_of_one_le_of_nonpos x1 (by norm_num)
  have expb: Real.exp h-1≤2*h := by
    have ct:‖(h:ℂ)‖≤1:=by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] using h1
    have bound:=Complex.norm_exp_sub_one_le ct
    rw [←Complex.ofReal_exp,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at bound
    exact (le_abs_self _).trans bound
  let y:=x*Real.exp h
  have yx:x≤y:=by dsimp [y];exact le_mul_of_one_le_right xp.le (Real.one_le_exp hp.le)
  have yN:X≤⌊y⌋₊:=(Nat.le_floor_iff (xp.trans_le yx).le).mpr yx
  have card:((Ioc X ⌊y⌋₊).card:ℝ)≤x*(2*h):=by
    rw [Nat.card_Ioc,Nat.cast_sub yN]
    change (⌊y⌋₊:ℝ)-x≤_
    have hfloor': (⌊y⌋₊:ℝ)≤y:=Nat.floor_le (xp.trans_le yx).le
    dsimp only [y] at hfloor'
    nlinarith only [hfloor',mul_le_mul_of_nonneg_left expb xp.le]
  have each (n:ℕ) (hn:n∈Ioc X ⌊y⌋₊):‖a n‖≤K*x^(-1/2+e) := by
    have low:= (mem_Ioc.mp hn).1
    exact (coeff n (by omega)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos xp (by change (X:ℝ)≤(n:ℝ);exact_mod_cast low.le : x≤(n:ℝ)) (by linarith)) hK)
  calc
    _ ≤ ∑ _n∈Ioc X ⌊y⌋₊,K*x^(-1/2+e) := sum_le_sum each
    _ = ((Ioc X ⌊y⌋₊).card:ℝ)*(K*x^(-1/2+e)) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ (x*(2*h))*(K*x^(-1/2+e)) := mul_le_mul_of_nonneg_right card (by positivity)
    _ = _ := by
      have merge:x*h*x^(-1/2+e)=x^(1/6+e) := by
        change x*x^(-(1/3):ℝ)*x^(-1/2+e)=_
        calc
          _ = x^(1:ℝ)*x^(-(1/3):ℝ)*x^(-1/2+e) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add xp,←Real.rpow_add xp];congr 1;ring
      linear_combination (2*K)*merge

end KloostermanPerron
end

section
open Complex MeasureTheory Finset Set
open AnalyticNumberTheory.DirichletSeries
namespace KloostermanPerron

/-- A square-root-growth continued Dirichlet series with square-root-size
normalized coefficients admits the hard one-sixth bound for every epsilon. -/
theorem hard_one_sixth_of_continuation (v:ℕ→ℂ) (F:ℂ→ℂ)
    (absconv:LSeriesSummable v (2:ℂ))
    (holo:DifferentiableOn ℂ F {z:ℂ | 0<z.re ∧ z.re<3})
    (line:∀t:ℝ,F ((2:ℂ)+t*I)=LSeries v ((2:ℂ)+t*I))
    (growth:∀a:ℝ, 0<a → a≤1 → ∃B:ℝ, 0≤B ∧ ∀z:ℂ,z.re∈Icc a 2 → ‖F z‖≤B*(1+|z.im|)^(1/2:ℝ))
    (coeff:∀e:ℝ, 0<e → ∃K:ℝ, 0≤K ∧ ∀ n:ℕ, 1≤n → ‖v n‖≤K*(n:ℝ)^(-1/2+e))
    (ε:ℝ) (hε:0<ε) :
    ∃ C:ℝ,0<C ∧ ∀X:ℕ,1≤X → ‖∑n∈Finset.Icc 1 X,v n‖≤C*(X:ℝ)^(1/6+ε) := by
  let e:=min (ε/4) (1/8:ℝ)
  let κ:=1/2-e
  have he:0<e:=lt_min (by positivity) (by norm_num)
  have he' : e≤ε/4:=min_le_left .. 
  have he1 : e≤1/8:=min_le_right ..
  have hk:0<κ:=by dsimp [κ];linarith
  have hk1:κ<1/2:=by dsimp [κ];linarith
  obtain ⟨B,hB,hg⟩:=growth e he (by linarith)
  obtain ⟨K,hK,hv⟩:=coeff e he
  have gf (t:ℝ):‖F ((e:ℂ)+t*I)‖≤B*(1+|t|)^(1/2:ℝ):=by
    simpa using hg ((e:ℂ)+t*I) (by simp;linarith)
  have hf:DifferentiableOn ℂ F {z:ℂ | z.re∈Set.Icc e 2}:=
    holo.mono (fun z hz=>⟨he.trans_le hz.1,hz.2.trans_lt (by norm_num)⟩)
  have cont:Continuous (fun t:ℝ=>F ((e:ℂ)+t*I)) :=
    hf.continuousOn.comp_continuous (by fun_prop) (fun _=>by simp;linarith)
  obtain ⟨C,hC,incr⟩:=trace_increment_integral he (by linarith) hk hk1 hB cont gf
  have sd (x:ℝ) (hx:0<x): logWeightedSum v x = (∫t:ℝ,trace F e x t) / (2*Real.pi) := by
    apply logWeightedSum_eq_of_logPerronContinuation (a:=e) (b:=2) (C:=B) hx he (by linarith)
      absconv hf hB _ line (trace_integrable he hB cont gf x)
    intro z hz
    have z1:1≤1+|z.im|:=by linarith only [abs_nonneg z.im]
    have small : (1+|z.im|)^(1/2:ℝ)≤1+‖z‖ := by
      apply le_trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le z1 (by norm_num : (1/2:ℝ)≤1))
      linarith only [Complex.abs_im_le_norm z]
    exact (hg z hz).trans (mul_le_mul_of_nonneg_left small hB)
  refine ⟨C+2*K,by linarith,?_⟩
  intro X hX
  let x:ℝ:=X
  have xp:0<x:=Nat.cast_pos.mpr hX
  have x1:1≤x:=by change 1≤(X:ℝ); exact_mod_cast hX
  let h:=x^(-(1/3):ℝ)
  have hp:0<h:=Real.rpow_pos_of_pos xp _
  have h1:h≤1:=Real.rpow_le_one_of_one_le_of_nonpos x1 (by norm_num)
  let y:=x*Real.exp h
  have yp:0<y:=mul_pos xp (Real.exp_pos _)
  have yx:x≤y:=le_mul_of_one_le_right xp.le (Real.one_le_exp hp.le)
  have logr:Real.log (y/x)=h:=by dsimp only [y];rw [mul_div_cancel_left₀ _ xp.ne',Real.log_exp]
  have logdiff:‖logWeightedSum v y-logWeightedSum v x‖≤ C*x^e*h^κ := by
    rw [sd y yp,sd x xp,←sub_div,norm_div]
    have den:(1:ℝ)≤‖(2*Real.pi:ℂ)‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos];norm_num;linarith only [Real.pi_gt_three]
    exact (div_le_self (norm_nonneg _) den).trans (incr x h xp hp h1)
  have rem:=norm_logWeightedSum_sub_sub_le v xp yx
  have floorx : ⌊x⌋₊=X := Nat.floor_natCast X
  rw [logr,floorx] at rem
  have unsmooth:‖coeffPartialSum v X * (h:ℂ)‖ ≤
      ‖logWeightedSum v y-logWeightedSum v x‖+
        (∑n∈Finset.Ioc X ⌊y⌋₊,‖v n‖)*h := by
    have nt:=norm_sub_le (logWeightedSum v y-logWeightedSum v x)
      (logWeightedSum v y-logWeightedSum v x-coeffPartialSum v X*(h:ℂ))
    rw [sub_sub_cancel] at nt
    exact nt.trans (add_le_add (le_refl _) rem)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at unsmooth
  have edge:=weil_smoothing_edge v e K (by linarith only [he1]) hK hv X hX
  change ∑n∈Finset.Ioc X ⌊y⌋₊,‖v n‖ ≤2*K*x^(1/6+e) at edge
  have geom : x^e*h^κ ≤ x^(1/6+ε)*h := by
    dsimp only [h]
    rw [←Real.rpow_mul xp.le,←Real.rpow_add xp,←Real.rpow_add xp]
    apply Real.rpow_le_rpow_of_exponent_le x1
    dsimp only [κ];linarith only [he',hε]
  have xe:=Real.rpow_le_rpow_of_exponent_le x1 (show (1/6:ℝ)+e≤1/6+ε by linarith only [he',hε])
  have main:=mul_le_mul_of_nonneg_left geom hC.le
  have ed:=mul_le_mul_of_nonneg_left xe (show 0≤2*K by positivity)
  change ‖coeffPartialSum v X‖≤(C+2*K)*x^(1/6+ε)
  apply (mul_le_mul_iff_left₀ hp).mp
  apply unsmooth.trans
  apply (add_le_add logdiff (mul_le_mul_of_nonneg_right (edge.trans ed) hp.le)).trans
  nlinarith only [main]

end KloostermanPerron
end

section
open Finset
namespace SmoothKloosterman
noncomputable def ordinary (m n c:ℕ):ℂ :=
  ∑ d ∈ (Finset.Icc 1 c).filter (fun d : ℕ => Nat.Coprime d c),
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((m * d + n * (d : ZMod c)⁻¹.val : ℕ) : ℝ) : ℂ) / (c : ℂ))

theorem ordinary_eq_kl (m n c:ℕ) (hc:1≤c) : ordinary m n c=DISoft.kl m n c := by
  classical
  let _ : NeZero c := ⟨by omega⟩
  let inv (x:ℕ):ℤ:=((x:ZMod c)⁻¹.val:ℕ)
  have hi (x:ℕ) (hx:Nat.Coprime x c) : (x:ℤ)*inv x≡1 [ZMOD c] := by
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    dsimp [inv];push_cast;rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one x hx
  have coephase (x:ℕ) :
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(((m*x+n*(x:ZMod c)⁻¹.val:ℕ):ℝ):ℂ)/(c:ℂ))=
      DISoft.klPsi c ((m:ℤ)*x + (n:ℤ)*inv x) := by
    unfold DISoft.klPsi
    dsimp [inv];push_cast
    congr 1;ring
  unfold ordinary
  simp_rw [coephase]
  by_cases one : c=1
  · subst c
    rw [DISoft.kl_one]
    have lone : ((Finset.Icc 1 1).filter (fun x=>Nat.Coprime x 1))={1} := by decide
    rw [lone,Finset.sum_singleton]
    have hz : (m:ℤ)*(1:ℕ)+(n:ℤ)*inv (1:ℕ) ≡ 0 [ZMOD (1:ℕ)] := Int.modEq_one
    rw [DISoft.klPsi_congr hz]
    simp [DISoft.klPsi]
  · have sets : (Finset.Icc 1 c).filter (fun x=>Nat.Coprime x c)=DISoft.klRes c := by
      ext x
      simp only [mem_filter,mem_Icc,DISoft.mem_klS]
      constructor
      · rintro ⟨⟨h,h'⟩,cop⟩
        refine ⟨lt_of_le_of_ne h' ?_,cop⟩
        rintro rfl;exact one (by simpa using cop)
      · rintro ⟨lt,cop⟩
        refine ⟨⟨?_,lt.le⟩,cop⟩
        by_contra! z
        have : x=0 := by omega
        exact one (by simpa [this] using cop)
    rw [sets,DISoft.kl_eq_sum_inv m n c inv hi]

end SmoothKloosterman
end

section
open Finset
namespace KuznetsovSharp

theorem kl_weil (m n c:ℕ) (hc:1≤c) :
    ‖DISoft.kl m n c‖ ≤ (c.divisors.card:ℝ) * Real.sqrt (((m.gcd n).gcd c:ℕ)*(c:ℝ)) := by
  classical
  let _ : NeZero c := ⟨by omega⟩
  have H := Conjectures.SieveParity.KloostermanGeneralWeilBound c m n hc
  dsimp only at H
  simp only [dite_eq_right (show c ≠ 0 by omega)] at H
  apply le_trans (le_of_eq (congrArg norm ?_)) H
  rw [DISoft.kl_eq_sum_units]
  apply sum_congr rfl
  intro u _
  have h := DISoft.klPsi_eq_psiZ (by omega : c≠0)
    (((m*(u:ZMod c).val+n*((u⁻¹ : (ZMod c)ˣ):ZMod c).val:ℕ):ℤ))
  push_cast at h
  simp only [ZMod.natCast_zmod_val] at h
  exact h.symm

theorem kl_coefficient_decay (m n : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε:0<ε) :
    ∃ B:ℝ, 0<B ∧ ∀ c:ℕ, 1≤c →
      ‖(1/(c:ℂ))*DISoft.kl m n c‖ ≤ B*(c:ℝ)^(-(1:ℝ)/2+ε) := by
  obtain ⟨C,hC,htau⟩ :=
    KuznetsovSharp.DivisorGrowth.LinnikK3Outside.MinorDivisorBounds.divisor_card_le_rpow hε
  have hm0 : 0<(m:ℝ) := by exact_mod_cast hm
  refine ⟨C*Real.sqrt m,by positivity,?_⟩
  intro c hc
  have hc0 : 0<(c:ℝ) := by exact_mod_cast hc
  have hg : (m.gcd n).gcd c ≤ m := Nat.le_of_dvd hm ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  have sq := Real.sqrt_le_sqrt (show (((m.gcd n).gcd c:ℕ):ℝ) ≤ m by exact_mod_cast hg)
  rw [norm_mul,norm_div,norm_one,Complex.norm_natCast]
  calc 1/(c:ℝ)*‖DISoft.kl m n c‖ ≤
         1/(c:ℝ)*((c.divisors.card:ℝ) * Real.sqrt (((m.gcd n).gcd c:ℕ)*(c:ℝ))) := by
             gcongr;exact kl_weil _ _ _ hc
       _ ≤ 1/(c:ℝ)*((C*(c:ℝ)^ε) * (Real.sqrt m * Real.sqrt c)) := by
             rw [Real.sqrt_mul (by positivity : 0 ≤ (((m.gcd n).gcd c:ℕ):ℝ))]
             gcongr;exact htau c hc
       _ = _ := by
             rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow, one_div (c:ℝ),←Real.rpow_neg_one,Real.rpow_add hc0]
             rw [show (-(1:ℝ)/2) = -1 + 1/2 by norm_num,Real.rpow_add hc0]
             ring

end KuznetsovSharp
end

section
open scoped InnerProductSpace
namespace DISoft.SR
theorem spectral_height_ratio {δ : ℝ} (hδ : 0 < δ) {s : ℂ}
    (hlo : 1/2 + δ ≤ s.re) (hhi : s.re ≤ 3/2) :
    ‖s‖ / slitDist (1/4) (s*(1-s)) ≤ max (3 / δ^2) (3 / (2*δ)) := by
  have hre : |s.re| ≤ 3/2 := abs_le.mpr ⟨by linarith,hhi⟩
  have hs := (Complex.norm_le_abs_re_add_abs_im s).trans (add_le_add_left hre _)
  have hσ : 0 < s.re - 1/2 := by linarith
  by_cases ht : |s.im| ≤ 1
  · apply le_trans _ (le_max_left _ _)
    apply div_le_div₀ (by norm_num) (by linarith) (by positivity)
    exact (pow_le_pow_left₀ hδ.le (by linarith : δ ≤ s.re-1/2) 2).trans
      (sq_le_slitDist_lam (by linarith))
  · apply le_trans _ (le_max_right _ _)
    have ha : s.re - 1/2 ≤ |s.im| := by linarith
    rw [mul_one_sub_eq_lamT,slitDist_lamT hσ,if_pos ha]
    have him : 0 < |s.im| := by linarith
    have hpos : 0 < 2 * δ * |s.im| := by positivity
    calc _ ≤ (3*|s.im|)/(2*δ*|s.im|) := by
              apply div_le_div₀ (by positivity) (by linarith) hpos
              gcongr; linarith
      _ = _ := by field_simp

theorem resolvent_pair_height {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : ℂ) (L : E →L[ℂ] E) (u v : E) {U V B : ℝ}
    (hu : ‖u‖≤U) (hv : ‖v‖≤V) (hb : ‖s‖*‖L‖≤B) :
    ‖4*(Real.pi:ℂ)*s*⟪v,L u⟫_ℂ‖ ≤ 4*Real.pi*(V*U)*B := by
  have hU : 0 ≤ U := (norm_nonneg _).trans hu
  have hV : 0 ≤ V := (norm_nonneg _).trans hv
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
    show ‖(4:ℂ)‖=4 by norm_num]
  calc _ ≤ 4*Real.pi*‖s‖*(V*(‖L‖*U)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact (norm_inner_le_norm _ _).trans (mul_le_mul hv
              ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
              (norm_nonneg _) hV)
    _ = (4*Real.pi*(V*U))*(‖s‖*‖L‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

end DISoft.SR
end

section
open Finset
namespace DIHard

theorem uniform_remainder {term : ℕ → ℕ → ℂ → ℕ → ℂ}
    (bound : ∀ m n s, 1/2 < s.re → ∀ c, ‖term m n s c‖ ≤
      Real.pi * ((m*n:ℕ):ℝ) * ((c+1:ℕ):ℝ)^(-2:ℝ))
    (M N : ℕ) (a b : ℕ → ℂ) :
    ∃ R : ℝ, ∀ s : ℂ, 1/2 < s.re → s.re ≤ 3/2 →
      ‖∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
        a m * b n * ((m*n:ℕ):ℂ) ^ (s - 1/2) * ∑' c, term m n s c‖ ≤ R := by
  let weight (m n : ℕ) := Real.pi*((m*n:ℕ):ℝ)*(∑' j:ℕ, ((j+1:ℕ):ℝ)^(-2:ℝ))
  have hz : Summable (fun j:ℕ => ((j+1:ℕ):ℝ)^(-2:ℝ)) :=
    (summable_nat_add_iff (f:=fun n:ℕ => (n:ℝ)^(-2:ℝ)) 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num))
  have hrow (m n : ℕ) {s : ℂ} (hs : 1/2 < s.re) : ‖∑' j, term m n s j‖ ≤ weight m n := by
    have hmajor := hz.mul_left (Real.pi*((m*n:ℕ):ℝ))
    have hsn := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) (bound m n s hs)
    calc _ ≤ _ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' j:ℕ, Real.pi*((m*n:ℕ):ℝ)*((j+1:ℕ):ℝ)^(-2:ℝ) :=
        hsn.tsum_le_tsum (bound m n s hs) hmajor
      _ = _ := by rw [tsum_mul_left]
  refine ⟨∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, ‖a m‖*‖b n‖*((m*n:ℕ):ℝ)*weight m n,
    fun s hs hhi => ?_⟩
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  have hmn : 1 ≤ m*n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
    (by have := (mem_Icc.mp hm).1;omega) (by have := (mem_Icc.mp hn).1;omega))
  simp only [norm_mul]
  apply mul_le_mul _ (hrow m n hs) (norm_nonneg _) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < m*n)]
  apply (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hmn) (z:=1) ?_).trans_eq (Real.rpow_one _)
  simp;linarith

end DIHard
end

section
namespace DIHard
theorem coefficient_term (v : ℕ → ℂ) (c : ℕ) (w : ℂ) :
    LSeries.term (fun n => v n / n) w (c+1) =
      v (c+1) * ((c+1:ℕ):ℂ)^(-2*((1+w)/2)) := by
  have hn : ((c+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero c
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero c),
    show (-2*((1+w)/2))= -(1:ℂ) + -w by ring,
    Complex.cpow_add _ _ hn, Complex.cpow_neg_one, Complex.cpow_neg]
  ring

theorem agrees_with_series (v : ℕ → ℂ) (w : ℂ)
    (h : Summable fun c : ℕ => v (c+1) * ((c+1:ℕ):ℂ)^(-2*((1+w)/2))) :
    LSeriesSummable (fun n => v n / n) w ∧
      (∑' c:ℕ, v (c+1) * ((c+1:ℕ):ℂ)^(-2*((1+w)/2))) = LSeries (fun n=>v n/n) w := by
  have hs : LSeriesSummable (fun n=>v n/n) w := by
    unfold LSeriesSummable
    apply (summable_nat_add_iff (k:=1)).mp
    simpa only [coefficient_term] using h
  refine ⟨hs,?_⟩
  unfold LSeries
  rw [hs.tsum_eq_zero_add]
  simp only [LSeries.term_zero,zero_add,coefficient_term]

theorem mapped_re (w : ℂ) : ((1+w)/2).re = (1+w.re)/2 := by simp
theorem mapped_im (w : ℂ) : ((1+w)/2).im = w.im/2 := by simp
noncomputable def normalized (k : ℕ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  (k:ℂ)^(-(w/2)) * F ((1+w)/2)

theorem normalized_diff {k : ℕ} (hk : k ≠ 0) {F : ℂ→ℂ}
    (h : DifferentiableOn ℂ F {s : ℂ | 1/2 < s.re ∧ s.re < 2}) :
    DifferentiableOn ℂ (normalized k F) {w : ℂ | 0 < w.re ∧ w.re < 3} := by
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  apply DifferentiableOn.mul
  · exact (Differentiable.const_cpow (by fun_prop) (Or.inl hkc)).differentiableOn
  · apply h.comp (by fun_prop)
    intro z hz
    rcases hz with ⟨hz,hz'⟩
    change 1/2 < ((1+z)/2).re ∧ ((1+z)/2).re < 2
    rw [mapped_re]
    constructor <;> linarith

theorem normalized_growth {k : ℕ} (hk : 1 ≤ k) {F : ℂ→ℂ} {a C : ℝ}
    (ha : 0 < a)
    (h : ∀ s : ℂ, 1/2 + a/2 ≤ s.re → s.re ≤ 3/2 →
      ‖F s‖ ≤ C*(1+|s.im|)^(1/2:ℝ)) :
    ∀ w : ℂ, w.re ∈ Set.Icc a 2 →
      ‖normalized k F w‖ ≤ |C| *(1+|w.im|)^(1/2:ℝ) := by
  intro w hw
  have hnorm : ‖(k:ℂ)^(-(w/2))‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < k)]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · exact_mod_cast hk
    · simp; linarith [hw.1]
  have hs := h ((1+w)/2) (by rw [mapped_re];linarith [hw.1]) (by rw [mapped_re];linarith [hw.2])
  rw [normalized,norm_mul]
  calc _ ≤ 1*‖F ((1+w)/2)‖ := by gcongr
    _ ≤ C*(1+|((1+w)/2).im|)^(1/2:ℝ) := by simpa using hs
    _ ≤ _ := by
      apply mul_le_mul (le_abs_self _) _ (by positivity) (abs_nonneg _)
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      rw [mapped_im,abs_div]
      norm_num

end DIHard
end

section
open scoped InnerProductSpace ComplexConjugate
namespace DISoft.SR

private theorem height_times_res {δ : ℝ} (hδ : 0 < δ) {s : ℂ}
    (hlo : 1/2 + δ ≤ s.re) (hhi : s.re ≤ 3/2) :
    ‖s‖ * ‖res Tc (lam s)‖ ≤ max (3 / δ^2) (3 / (2*δ)) := by
  have hr := norm_res_Tc_le (lam_mem_slit (s:=s) (by linarith))
  calc ‖s‖ * ‖res Tc (lam s)‖ ≤ ‖s‖ * (1 / slitDist (1/4) (s*(1-s))) :=
          mul_le_mul_of_nonneg_left hr (norm_nonneg _)
    _ = ‖s‖ / slitDist (1/4) (s*(1-s)) := by rw [mul_one_div]
    _ ≤ _ := spectral_height_ratio hδ hlo hhi

theorem sharp_Fstar_strip (M N : ℕ) (a b : ℕ → ℂ) (_hM : 1 ≤ M) (_hN : 1 ≤ N)
    {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ s : ℂ, 1/2 + δ ≤ s.re → s.re ≤ 3/2 →
      ‖Fstar M N a b rKl s‖ ≤ C * (1 + |s.im|)^(1/2 : ℝ) := by
  obtain ⟨CA,hCA,hgamma⟩ := DISoft.A_inv_bound_sqrt
  obtain ⟨R,hrem⟩ := DIHard.uniform_remainder (term:=remTerm)
    (fun m n s hs c => norm_remTerm_le_unif m n hs c) M N a b
  let U := Real.sqrt ((625 / (1/2 : ℝ)) * (M:ℝ)^(1+(1/2:ℝ))) * l2n M a
  let V := Real.sqrt ((625 / (1/2 : ℝ)) * (N:ℝ)^(1+(1/2:ℝ))) * l2n N b
  let D := 24 * ‖∑ n ∈ Finset.Icc 1 (min M N), a n * b n‖
  let B := max (3/δ^2) (3/(2*δ))
  refine ⟨CA*(4*Real.pi*(V*U)*B+D+R),fun s hlo hhi => ?_⟩
  have hU : ‖Uv M a s‖ ≤ U := by
    exact norm_Uv_le' M a (κ:=1/2) (by norm_num) le_rfl (by linarith) (by linarith)
  have hV : ‖Hp N b (conj s)‖ ≤ V := by
    exact norm_Hp_le' N b (κ:=1/2) (by norm_num) le_rfl (by rw [Complex.conj_re];linarith) (by rw [Complex.conj_re];linarith)
  have hR : ‖RemR M N a b rKl s‖ ≤ R := hrem s (by linarith) hhi
  have hD : ‖Diag M N a b s‖ ≤ D := by
    unfold Diag
    rw [norm_mul, show (-2*s-1)=(-(2*s)-1) by ring]
    exact mul_le_mul (DISoft.diag_factor_bound s (by linarith) (by linarith))
      (le_refl _) (norm_nonneg _) (by norm_num)
  have hmain : ‖4 * (Real.pi : ℂ) * s * ⟪Hp N b (conj s), res Tc (lam s) (Uv M a s)⟫_ℂ‖ ≤
      4*Real.pi*(V*U)*B := by
    exact resolvent_pair_height s (res Tc (lam s)) (Uv M a s) (Hp N b (conj s))
      hU hV (height_times_res hδ hlo hhi)
  unfold Fstar
  rw [norm_mul]
  calc _ ≤ (CA*(1+|s.im|)^(1/2:ℝ))*(4*Real.pi*(V*U)*B+D+R) :=
        mul_le_mul (hgamma s (by linarith) (by linarith)) (norm_sub_le_of_le (norm_sub_le_of_le hmain hD) hR)
          (norm_nonneg _) (by positivity)
    _ = _ := by ring

end DISoft.SR
end

section
open Finset
namespace DISoft.SR

noncomputable def hardKlCoeffs (m n c : ℕ) : ℂ := klT m n c / c

private def atom (n k : ℕ) : ℂ := if k = n then 1 else 0

noncomputable def hardKlContinuation (m n : ℕ) (w : ℂ) : ℂ :=
  DIHard.normalized (m*n) (Fstar m n (atom m) (atom n) rKl) w

private theorem hardKl_shifted (m n : ℕ) {w : ℂ} (hw : 1 < w.re) :
    LSeriesSummable (hardKlCoeffs m n) w ∧ Zkl m n ((1+w)/2) = LSeries (hardKlCoeffs m n) w :=
  DIHard.agrees_with_series (klT m n) w (summable_Zkl m n (by rw [DIHard.mapped_re];linarith))

theorem hardKl_summable (m n : ℕ) {w : ℂ} (hw : 1 < w.re) :
    LSeriesSummable (hardKlCoeffs m n) w := (hardKl_shifted m n hw).1

theorem hardKl_agrees (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) {w : ℂ} (hw : 1 < w.re) :
    hardKlContinuation m n w = LSeries (hardKlCoeffs m n) w := by
  have hS : 1 < ((1+w)/2).re := by rw [DIHard.mapped_re];linarith
  have him : m ∈ Icc 1 m := mem_Icc.mpr ⟨hm,le_rfl⟩
  have hin : n ∈ Icc 1 n := mem_Icc.mpr ⟨hn,le_rfl⟩
  have he : Fser m n (atom m) (atom n) ((1+w)/2) =
      ((m*n:ℕ):ℂ)^(w/2)*Zkl m n ((1+w)/2) := by
    unfold Fser
    rw [sum_eq_single m]
    · rw [sum_eq_single n]
      · rw [show ((1+w)/2-1/2:ℂ)=w/2 by ring]
        simp [atom]
      · intro j _ hj; simp [atom,hj]
      · exact fun h => (h hin).elim
    · intro i _ hi; simp [atom,hi]
    · exact fun h => (h him).elim
  have hmn : ((m*n:ℕ):ℂ)≠0 := by exact_mod_cast Nat.mul_ne_zero (by omega : m ≠ 0) (by omega : n ≠ 0)
  have hker : AkerIdentity rKl := by
    intro m n hm hn s hs
    exact aker_mul_Zkl hm hn hs
  unfold hardKlContinuation DIHard.normalized
  rw [← Fser_eq_Fstar m n (atom m) (atom n) hker hS, he, ← mul_assoc, ← Complex.cpow_add _ _ hmn, neg_add_cancel, Complex.cpow_zero, one_mul]
  exact (hardKl_shifted m n hw).2

theorem hardKl_diff (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    DifferentiableOn ℂ (hardKlContinuation m n) {w : ℂ | 0 < w.re ∧ w.re < 3} :=
  DIHard.normalized_diff (Nat.mul_ne_zero (by omega) (by omega))
    (differentiableOn_Fstar_rKl m n (atom m) (atom n))

theorem hardKl_growth (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.re ∈ Set.Icc a 2 →
      ‖hardKlContinuation m n w‖ ≤ C*(1+|w.im|)^(1/2:ℝ) := by
  obtain ⟨C,hC⟩ := sharp_Fstar_strip m n (atom m) (atom n) hm hn (δ:=a/2) (by linarith)
  exact ⟨|C|, abs_nonneg _, DIHard.normalized_growth
    (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) ha hC⟩

end DISoft.SR
end

section
theorem Conjectures.Goldbach.DeshouillersIwaniec1982KuznetsovModulusSumOneSixth : (
letI := Classical.propDecidable;
∀ (ε : ℝ) (m n : ℕ), 0 < ε → 1 ≤ m → 1 ≤ n →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (X : ℕ), 1 ≤ X →
      ‖∑ c ∈ Finset.Icc 1 X,
          ((1 / (c : ℝ) : ℝ) : ℂ) *
            (∑ d ∈ (Finset.Icc 1 c).filter (fun d : ℕ => Nat.Coprime d c),
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((m * d + n * (d : ZMod c)⁻¹.val : ℕ) : ℝ) : ℂ) / (c : ℂ)))‖ ≤
        C * ((X : ℝ) ^ (((1 : ℝ) / 6) + ε))) := by
  intro ε m n hε hm hn
  have eqv (c:ℕ) : DISoft.SR.hardKlCoeffs m n c = (1/(c:ℂ))*DISoft.kl m n c := by
    change DISoft.kl m n c / (c:ℂ) = _
    ring
  have coeff (e:ℝ) (he:0<e) : ∃K:ℝ,0≤K ∧ ∀c:ℕ,1≤c →
      ‖DISoft.SR.hardKlCoeffs m n c‖ ≤ K*(c:ℝ)^(-1/2+e) := by
    obtain ⟨K,hK,H⟩ := KuznetsovSharp.kl_coefficient_decay m n hm e he
    exact ⟨K,hK.le,fun c hc=>by rw [eqv]; exact H c hc⟩
  obtain ⟨C,hC,H⟩:=KloostermanPerron.hard_one_sixth_of_continuation
    (DISoft.SR.hardKlCoeffs m n) (DISoft.SR.hardKlContinuation m n)
    (DISoft.SR.hardKl_summable m n (by norm_num))
    (DISoft.SR.hardKl_diff m n hm hn)
    (fun t => DISoft.SR.hardKl_agrees m n hm hn (by simp))
    (fun _ ha _ => DISoft.SR.hardKl_growth m n hm hn ha) coeff ε hε
  refine ⟨C,hC,?_⟩
  intro X hX
  convert H X hX using 2
  apply Finset.sum_congr rfl
  intro c hc
  rw [eqv,←SmoothKloosterman.ordinary_eq_kl m n c (Finset.mem_Icc.mp hc).1]
  unfold SmoothKloosterman.ordinary
  push_cast
  congr 2
  ext d
  simp
end
end

section
namespace DiAdditiveResearch.Signed
open Real Complex DISoft DISoft.SR
open scoped UpperHalfPlane
noncomputable section

set_option maxHeartbeats 700000 in
def singleCoeff (m j : ℕ) : ℂ := if j=m then 1 else 0

set_option maxHeartbeats 700000 in
theorem single_l2 {m : ℕ} (hm : 1 ≤ m) : l2n m (singleCoeff m) = 1 := by
  have he : ∑ j ∈ Finset.Icc 1 m, ‖singleCoeff m j‖^2 = 1 := by
    rw [Finset.sum_eq_single m]
    · simp [singleCoeff]
    · intro j _ hj; simp [singleCoeff,hj]
    · intro H; exact (H (Finset.mem_Icc.mpr ⟨hm,le_rfl⟩)).elim
  unfold l2n
  rw [he,Real.sqrt_one]

set_option maxHeartbeats 700000 in
theorem sqrt_size_single {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt ((625/(1/2:ℝ))*(m:ℝ)^(1+(1/2:ℝ))) * l2n m (singleCoeff m) ≤ 36*(m:ℝ) := by
  rw [single_l2 hm,mul_one]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp := Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1+1/2:ℝ) ≤ 2)
  rw [Real.rpow_two] at hp
  nlinarith [sq_nonneg (m:ℝ)]

set_option maxHeartbeats 700000 in
theorem norm_PL2_single {m : ℕ} (hm : 1 ≤ m) {w : ℂ} (hw1 : 3/2 ≤ w.re) (hw2 : w.re ≤ 7/2) :
    ‖PL2 m w‖ ≤ 36*(m:ℝ) := by
  have he := (norm_PL2comb_le (κ:=1/2) (by norm_num) le_rfl (cosetMajorant (1/2) (by norm_num) (by norm_num))
    hw1 hw2 m (singleCoeff m)).trans (sqrt_size_single hm)
  rw [Finset.sum_eq_single m] at he
  · simp only [singleCoeff,ite_true,one_mul,norm_smul] at he
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hp : 1 ≤ ‖(m:ℂ)^(w-1/2:ℂ)‖ := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < m)]
      apply Real.one_le_rpow hm1
      simp; linarith
    exact (le_mul_of_one_le_left (norm_nonneg _) hp).trans he
  · intro j _ hj; simp [singleCoeff,hj]
  · intro H; exact (H (Finset.mem_Icc.mpr ⟨hm,le_rfl⟩)).elim

set_option maxHeartbeats 700000 in
theorem opposite_remainder_mass {m n : ℕ} {s : ℂ} (hs : 1/2 < s.re) :
    ‖∑' c, oppRemTerm m (-(n:ℤ)) ((m:ℝ)*n) c s‖ ≤ Real.pi*(m:ℝ)*n*
      (∑' j : ℕ, ((j+1:ℕ):ℝ)^(-2:ℝ)) := by
  have hsum : Summable (fun j : ℕ => ((j+1:ℕ):ℝ)^(-2:ℝ)) :=
    (summable_nat_add_iff (f:=fun j : ℕ => (j:ℝ)^(-2:ℝ)) 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  have hk (q : ℕ) [NeZero q] : ‖signedKl q m (-(n:ℤ))‖ ≤ q := by
    unfold signedKl
    refine (norm_sum_le ..).trans ?_
    simp only [DISoft.norm_klPsi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,ZMod.card_units_eq_totient]
    exact_mod_cast Nat.totient_le q
  have HB (c : ℕ) : ‖oppRemTerm m (-(n:ℤ)) ((m:ℝ)*n) c s‖ ≤ Real.pi*m*n*((c+1:ℕ):ℝ)^(-2:ℝ) := by
    let q := c+1
    have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.succ_pos c
    have hE := norm_oppKernel_sub_A (s:=s) hs (by positivity : 0 ≤ ((m:ℝ)*n)/(q:ℝ)^2)
    unfold oppRemTerm
    simp only [norm_mul,Complex.norm_natCast_cpow_of_pos (Nat.succ_pos c),show (-2*s).re = -2*s.re by simp]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right (hk q) (Real.rpow_nonneg hq.le (-2*s.re))) hE (norm_nonneg _) (by positivity)
    refine hh.trans ?_
    have hpow := Real.rpow_le_rpow_of_exponent_le hq1 (show -2*s.re ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at hpow
    calc _ ≤ ((q:ℝ)*(q:ℝ)⁻¹)*(Real.pi*((m:ℝ)*n/q^2)) := by gcongr
         _ = _ := by rw [mul_inv_cancel₀ hq.ne',one_mul,Real.rpow_neg (by positivity),Real.rpow_two]; dsimp only [q]; ring
  have ht := (hsum.mul_left (Real.pi*(m:ℝ)*n)).of_nonneg_of_le (fun _ => norm_nonneg _) HB
  exact (norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum HB (hsum.mul_left _)).trans_eq (tsum_mul_left))
end
end DiAdditiveResearch.Signed
end
