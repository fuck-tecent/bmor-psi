import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinShortenedExterior.Assembly
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinReflectedTail
import Conjectures.Goldbach.AlpogeRouteWeightedConductorBudget

/-!
GRH-conditional shortened exterior estimate for the square-root Mellin integral,
using `GrhLogDeriv.nonprincipal_grh_logDeriv_le` from
`AlpogeRouteRatiosSqrtPrimitiveMellinInversion`, `AlpogeRouteRatiosSqrtMellinEnvelope`,
`AlpogeRouteRatiosSqrtMellinReflectedTail`, and `ShortCutCombine`/`ShortCutConductor`
from `AlpogeRouteRatiosSqrtMellinShortenedExterior.Assembly`.
-/

namespace SqrtPointwiseActualTail
noncomputable section

open scoped Classical Topology BigOperators
open Complex Real Set Filter MeasureTheory Finset
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv

def sincR (x : ℝ) : ℝ :=
  if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))

def wR (x : ℝ) : ℝ := Real.exp (20 * (1 - x)) * (sincR x) ^ 2

def wC (x : ℝ) : ℂ := ((wR x : ℝ) : ℂ)

def WC (s t : ℂ) : ℂ :=
  Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) /
    Complex.Gamma (s + t + 1) * mellin wC (s + t + 1)

def lineC (η y : ℝ) : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * Complex.I

def Ssum (q : ℕ) [NeZero q] (s t : ℂ) : ℂ :=
  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
    χ (-1 : ZMod q) * (deriv χ.LFunction s / χ.LFunction s) *
      (deriv (χ⁻¹).LFunction t / (χ⁻¹).LFunction t)

lemma lineC_re (η y : ℝ) : (lineC η y).re = 1 / 2 + η := by
  simp [lineC, Complex.mul_re]

lemma lineC_im (η y : ℝ) : (lineC η y).im = y := by
  simp [lineC, Complex.mul_im]

/-! ### Cubic exponential tail moment (k = 5/4) -/

def polyC (L : ℝ × ℝ) (x : ℝ) : ℝ := (1 + x) * (1 + 4 * x) * (L.1 + L.2 * x)

def tailAC (k : ℝ) (L : ℝ × ℝ) (x : ℝ) : ℝ :=
  L.1 / k + (5 * L.1 + L.2) * (x / k + 1 / k ^ 2) +
    (4 * L.1 + 5 * L.2) * (x ^ 2 / k + 2 * x / k ^ 2 + 2 / k ^ 3) +
    4 * L.2 * (x ^ 3 / k + 3 * x ^ 2 / k ^ 2 + 6 * x / k ^ 3 + 6 / k ^ 4)

def profileC (k : ℝ) (L : ℝ × ℝ) (x : ℝ) : ℝ := polyC L |x| * Real.exp (-k * |x|)

private def rawC (k : ℝ) (L : ℝ × ℝ) (x : ℝ) : ℝ := polyC L x * Real.exp (-k * x)

private def antiC (k : ℝ) (L : ℝ × ℝ) (x : ℝ) : ℝ := -(Real.exp (-k * x) * tailAC k L x)

private def c0 (k : ℝ) (L : ℝ × ℝ) : ℝ := tailAC k L 0
private def c1 (k : ℝ) (L : ℝ × ℝ) : ℝ :=
  (5 * L.1 + L.2) / k + 2 * (4 * L.1 + 5 * L.2) / k ^ 2 + 24 * L.2 / k ^ 3
private def c2 (k : ℝ) (L : ℝ × ℝ) : ℝ := (4 * L.1 + 5 * L.2) / k + 12 * L.2 / k ^ 2
private def c3 (k : ℝ) (L : ℝ × ℝ) : ℝ := 4 * L.2 / k

private lemma expand_tail (k : ℝ) (L : ℝ × ℝ) (x : ℝ) :
    tailAC k L x = c0 k L + c1 k L * x + c2 k L * x ^ 2 + c3 k L * x ^ 3 := by
  unfold c0 c1 c2 c3 tailAC
  ring

private lemma deriv_antiC {k : ℝ} (hk : 0 < k) (L : ℝ × ℝ) (x : ℝ) :
    HasDerivAt (antiC k L) (rawC k L x) x := by
  have he := ((hasDerivAt_id x).const_mul (-k)).exp
  have ha := ((((hasDerivAt_id x).const_mul (c1 k L)).const_add (c0 k L)).add
    (((hasDerivAt_id x).pow 2).const_mul (c2 k L))).add (((hasDerivAt_id x).pow 3).const_mul (c3 k L))
  convert (he.mul ha).neg using 1
  · funext y
    simp [antiC, expand_tail]
  · dsimp [rawC, polyC, c0, c1, c2, c3, tailAC]
    field_simp [hk.ne']
    ring

private lemma antiC_tendsto {k : ℝ} (hk : 0 < k) (L : ℝ × ℝ) :
    Tendsto (antiC k L) atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => Real.exp (-k * x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 k hk
  have hx : Tendsto (fun x : ℝ => x * Real.exp (-k * x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 k hk
  have hpow (n : ℕ) : Tendsto (fun x : ℝ => x ^ n * Real.exp (-k * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) k hk
  have hh := ((((he.const_mul (c0 k L)).add (hx.const_mul (c1 k L))).add
    ((hpow 2).const_mul (c2 k L))).add ((hpow 3).const_mul (c3 k L))).neg
  convert hh using 1
  · funext x
    simp [antiC, expand_tail]
    ring
  · simp

private lemma rawC_nonneg (k : ℝ) {L : ℝ × ℝ} {x : ℝ}
    (hL : 0 ≤ L.1 ∧ 0 ≤ L.2) (hx : 0 ≤ x) : 0 ≤ rawC k L x := by
  obtain ⟨ha, hb⟩ := hL
  unfold rawC polyC
  positivity

private lemma one_sideC {k T : ℝ} {L : ℝ × ℝ} (hk : 0 < k) (hL : 0 ≤ L.1 ∧ 0 ≤ L.2) (hT : 0 ≤ T) :
    IntegrableOn (rawC k L) (Ioi T) ∧ (∫ x in Ioi T, rawC k L x) = Real.exp (-k * T) * tailAC k L T := by
  have h := integrableOn_Ioi_deriv_of_nonneg' (a := T) (fun x _ => deriv_antiC hk L x)
    (fun x hx => rawC_nonneg k hL (hT.trans (mem_Ioi.mp hx).le)) (antiC_tendsto hk L)
  refine ⟨h, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => deriv_antiC hk L x) h (antiC_tendsto hk L)]
  simp [antiC]

lemma profileC_integrable {k : ℝ} {L : ℝ × ℝ} (hk : 0 < k) (hL : 0 ≤ L.1 ∧ 0 ≤ L.2) :
    Integrable (profileC k L) := by
  have hf : IntegrableOn (profileC k L) (Ioi 0) :=
    (one_sideC hk hL le_rfl).1.congr_fun
      (fun x hx => by simp [rawC, profileC, abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have hleft : IntegrableOn (profileC k L) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have m : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, profileC, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf
  simpa only [IntegrableOn, Iic_union_Ioi, Measure.restrict_univ] using hleft.union hf

def productC (k : ℝ) (L : ℝ × ℝ) (p : ℝ × ℝ) : ℝ := profileC k L p.1 * profileC k L p.2

def outsideC (T : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | T < |p.1| ∨ T < |p.2|}

lemma productC_integrable {k : ℝ} {L : ℝ × ℝ} (hk : 0 < k) (hL : 0 ≤ L.1 ∧ 0 ≤ L.2) :
    Integrable (productC k L) := by
  rw [Measure.volume_eq_prod]
  exact (profileC_integrable hk hL).mul_prod (profileC_integrable hk hL)

lemma outsideC_bound {k T : ℝ} {L : ℝ × ℝ} (hk : 0 < k) (hL : 0 ≤ L.1 ∧ 0 ≤ L.2) (hT : 0 ≤ T) :
    (∫ p in outsideC T, productC k L p) ≤ 8 * Real.exp (-k * T) * tailAC k L 0 * tailAC k L T := by
  let far : Set ℝ := {x : ℝ | T < |x|}
  have hfar_m : MeasurableSet far := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hout_m : MeasurableSet (outsideC T) :=
    (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).measurableSet.union
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
  let left : Set (ℝ × ℝ) := far ×ˢ univ
  let right : Set (ℝ × ℝ) := univ ×ˢ far
  have hLeft : MeasurableSet left := hfar_m.prod MeasurableSet.univ
  have hRight : MeasurableSet right := MeasurableSet.univ.prod hfar_m
  have hP := productC_integrable hk hL
  have hfull : (∫ x : ℝ, profileC k L x) = 2 * tailAC k L 0 := by
    change (∫ x : ℝ, rawC k L |x|) = _
    rw [integral_comp_abs, (one_sideC hk hL le_rfl).2]
    simp
  have hfar_int : (∫ x in far, profileC k L x) = 2 * Real.exp (-k * T) * tailAC k L T := by
    rw [← integral_indicator hfar_m]
    have h : far.indicator (profileC k L) = fun x => (Ioi T).indicator (rawC k L) |x| := by
      funext x
      by_cases hx : T < |x| <;> simp [far, Set.indicator, profileC, rawC, hx]
    rw [h, integral_comp_abs, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
      max_eq_right hT, (one_sideC hk hL hT).2]
    ring
  have hdom : ∀ p : ℝ × ℝ, (outsideC T).indicator (productC k L) p ≤
      left.indicator (productC k L) p + right.indicator (productC k L) p := by
    intro p
    have hp : 0 ≤ productC k L p := mul_nonneg (rawC_nonneg k hL (abs_nonneg _))
      (rawC_nonneg k hL (abs_nonneg _))
    by_cases hu : T < |p.1| <;> by_cases hv : T < |p.2| <;>
      simp [outsideC, left, right, far, Set.indicator, hu, hv, hp]
  have hi := integral_mono (hP.indicator hout_m) ((hP.indicator hLeft).add (hP.indicator hRight)) hdom
  change (∫ p : ℝ × ℝ, (outsideC T).indicator (productC k L) p) ≤
    (∫ p : ℝ × ℝ, left.indicator (productC k L) p + right.indicator (productC k L) p) at hi
  rw [integral_indicator hout_m, integral_add (hP.indicator hLeft) (hP.indicator hRight),
    integral_indicator hLeft, integral_indicator hRight] at hi
  have hleft_eq : (∫ p in left, productC k L p) = (∫ x in far, profileC k L x) * (∫ x : ℝ, profileC k L x) := by
    unfold left productC
    rw [Measure.volume_eq_prod, setIntegral_prod_mul, setIntegral_univ]
  have hright_eq : (∫ p in right, productC k L p) = (∫ x : ℝ, profileC k L x) * (∫ x in far, profileC k L x) := by
    unfold right productC
    rw [Measure.volume_eq_prod, setIntegral_prod_mul, setIntegral_univ]
  rw [hleft_eq, hright_eq, hfar_int, hfull] at hi
  exact hi.trans_eq (by ring)

/-! ### Explicit GRH log-derivative and shortened exterior bound -/

lemma grhLogDerivConst_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    grhLogDerivConst η ≤ 187628 / η := by
  have hlog47 : (1 / 47 : ℝ) ≤ Real.log (47 / 46) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 46 / 47 by norm_num)
    have h2 : Real.log (47 / 46 : ℝ) = -Real.log (46 / 47 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  have hlog48 : Real.log (48 : ℝ) ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he4]
    calc
      (48 : ℝ) ≤ (2.718 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
  have h1 : 1440 * Real.log 48 + 1 / η ≤ 361 / η := by
    have h16 : (1 : ℝ) ≤ 1 / (16 * η) := by
      rw [one_le_div (by positivity)]; linarith
    have h5760 : 1440 * Real.log 48 ≤ 360 / η := by
      calc
        1440 * Real.log 48 ≤ 1440 * 4 := by linarith
        _ = 5760 * 1 := by ring
        _ ≤ 5760 * (1 / (16 * η)) := by linarith
        _ = 360 / η := by ring
    rw [show (361 : ℝ) / η = 360 / η + 1 / η by ring]
    linarith
  have h2 : (1440 * Real.log 48 + 1 / η) / Real.log (47 / 46) ≤ 16967 / η := by
    calc
      (1440 * Real.log 48 + 1 / η) / Real.log (47 / 46)
          ≤ (361 / η) / (1 / 47) := by
            exact div_le_div₀ (by positivity) h1 (by norm_num) hlog47
      _ = 16967 / η := by ring
  have h3 : (1440 : ℝ) ≤ 90 / η := by
    rw [le_div_iff₀ hη]; linarith
  have h4 : (8 : ℝ) ≤ 1 / η := by
    rw [le_div_iff₀ hη]; linarith
  unfold grhLogDerivConst
  rw [show (187628 : ℝ) / η = (90 / η + 16967 / η) * 11 + 1 / η by ring]
  linarith

lemma log_q_two_add_abs_le {q : ℕ} (hq : 3 ≤ q) (x : ℝ) :
    Real.log ((q : ℝ) * (2 + |x|)) ≤ Real.log (2 * (q : ℝ)) + (1 / 2) * |x| := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hfac : (q : ℝ) * (2 + |x|) = (2 * (q : ℝ)) * (1 + |x| / 2) := by ring
  rw [hfac, Real.log_mul (by positivity) (by positivity)]
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + |x| / 2 by positivity)
  linarith

private lemma tailAC_T_le {A T : ℝ} (hA : (3 / 2 : ℝ) ≤ A) (hT : (60 : ℝ) ≤ T) :
    tailAC (5 / 4) (A, 1 / 2) T ≤ 2 * (T + 1) ^ 3 * A := by
  dsimp only [tailAC]
  have hA0 : 0 ≤ A := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hT2 : 60 * T ≤ T ^ 2 := by nlinarith
  have hT3 : 60 * T ^ 2 ≤ T ^ 3 := by nlinarith [sq_nonneg T]
  have h1 : A / (5 / 4 : ℝ) ≤ A := by linarith
  have h2 : (5 * A + 1 / 2) * (T / (5 / 4 : ℝ) + 1 / (5 / 4 : ℝ) ^ 2) ≤ 6 * A * T := by
    have ha : 5 * A + 1 / 2 ≤ 6 * A := by linarith
    have hb : T / (5 / 4 : ℝ) + 1 / (5 / 4 : ℝ) ^ 2 ≤ T := by norm_num; linarith
    exact mul_le_mul ha hb (by positivity) (by positivity)
  have h3 : (4 * A + 5 / 2) * (T ^ 2 / (5 / 4 : ℝ) + 2 * T / (5 / 4 : ℝ) ^ 2 + 2 / (5 / 4 : ℝ) ^ 3) ≤
      6 * A * T ^ 2 := by
    have ha : 4 * A + 5 / 2 ≤ 6 * A := by linarith
    have hb : T ^ 2 / (5 / 4 : ℝ) + 2 * T / (5 / 4 : ℝ) ^ 2 + 2 / (5 / 4 : ℝ) ^ 3 ≤ T ^ 2 := by
      norm_num; nlinarith
    exact mul_le_mul ha hb (by positivity) (by positivity)
  have h4 : 4 * (1 / 2 : ℝ) * (T ^ 3 / (5 / 4 : ℝ) + 3 * T ^ 2 / (5 / 4 : ℝ) ^ 2 +
      6 * T / (5 / 4 : ℝ) ^ 3 + 6 / (5 / 4 : ℝ) ^ 4) ≤ (6 / 5 : ℝ) * A * T ^ 3 := by
    have hb : T ^ 3 / (5 / 4 : ℝ) + 3 * T ^ 2 / (5 / 4 : ℝ) ^ 2 +
        6 * T / (5 / 4 : ℝ) ^ 3 + 6 / (5 / 4 : ℝ) ^ 4 ≤ (9 / 10 : ℝ) * T ^ 3 := by
      norm_num; linarith
    have hba : 2 * ((9 / 10 : ℝ) * T ^ 3) ≤ (6 / 5 : ℝ) * A * T ^ 3 := by
      have hT30 : 0 ≤ T ^ 3 := by positivity
      nlinarith
    linarith
  have h6AT : 6 * A * T ≤ (1 / 10 : ℝ) * A * T ^ 3 := by
    have : 60 * T ≤ T ^ 3 := by linarith
    nlinarith
  have h6AT2 : 6 * A * T ^ 2 ≤ (1 / 10 : ℝ) * A * T ^ 3 := by
    nlinarith
  have hexp_cube : A + (7 / 5 : ℝ) * A * T ^ 3 ≤ 2 * (T + 1) ^ 3 * A := by
    have hcube : T ^ 3 + 1 ≤ (T + 1) ^ 3 := by nlinarith [sq_nonneg T]
    have hT30 : 0 ≤ T ^ 3 := by positivity
    nlinarith
  linarith

private lemma actual_exterior_const :
    (11 / 4 : ℝ) ^ 20 * (1 / 400) * 187628 ^ 2 * 8 * (14 * 2 * 71 ^ 3 * 1024) ≤
      256 * (2 : ℝ) ^ 35 * (3 : ℝ) ^ 32 := by
  have h1 : (11 : ℝ) ^ 20 * 187628 ^ 2 * 8 * (14 * 2 * 71 ^ 3 * 1024) ≤
      400 * (4 : ℝ) ^ 20 * 256 * (2 : ℝ) ^ 35 * (3 : ℝ) ^ 32 := by norm_num
  have hpos : (0 : ℝ) < (4 : ℝ) ^ 20 * 400 := by positivity
  rw [div_pow]
  have heq : (11 : ℝ) ^ 20 / (4 : ℝ) ^ 20 * (1 / 400) * 187628 ^ 2 * 8 * (14 * 2 * 71 ^ 3 * 1024) =
      ((11 : ℝ) ^ 20 * 187628 ^ 2 * 8 * (14 * 2 * 71 ^ 3 * 1024)) / ((4 : ℝ) ^ 20 * 400) := by
    ring
  rw [heq, div_le_iff₀ hpos]
  linarith

private lemma actual_exterior_final {q η P : ℝ} (hqR : 3 ≤ q) (hη : 0 < η) (hP : 0 < P) :
    ((11 / 4 : ℝ) ^ 20 * (1 / 400) * q * (187628 / η) ^ 2) *
      (8 * (1 / (256 * P * (2 * q) ^ 37)) * (14 * 2 * 71 ^ 3 * 1024 * (2 * q) ^ 2)) ≤
      1 / (P * q ^ 2 * η ^ 2) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have h2_35 : (0 : ℝ) < (2 : ℝ) ^ 35 := pow_pos (by norm_num) 35
  have hq32 : (3 : ℝ) ^ 32 ≤ q ^ 32 := pow_le_pow_left₀ (by norm_num) hqR 32
  have hconst_q : (11 / 4 : ℝ) ^ 20 * (1 / 400) * 187628 ^ 2 * 8 * (14 * 2 * 71 ^ 3 * 1024) ≤
      256 * (2 : ℝ) ^ 35 * q ^ 32 :=
    actual_exterior_const.trans (mul_le_mul_of_nonneg_left hq32 (by positivity))
  have hden_pos : (0 : ℝ) < 256 * (2 : ℝ) ^ 35 * q ^ 32 := by positivity
  have hfrac : (11 / 4 : ℝ) ^ 20 * (1 / 400) * 187628 ^ 2 * 8 * (14 * 2 * 71 ^ 3 * 1024) /
      (256 * (2 : ℝ) ^ 35 * q ^ 32) ≤ 1 := by
    rw [div_le_one hden_pos]
    exact hconst_q
  have hrew : ((11 / 4 : ℝ) ^ 20 * (1 / 400) * q * (187628 / η) ^ 2) *
        (8 * (1 / (256 * P * (2 * q) ^ 37)) * (14 * 2 * 71 ^ 3 * 1024 * (2 * q) ^ 2)) =
      ((11 / 4 : ℝ) ^ 20 * (1 / 400) * 187628 ^ 2 * 8 * (14 * 2 * 71 ^ 3 * 1024) /
        (256 * (2 : ℝ) ^ 35 * q ^ 32)) / (P * q ^ 2 * η ^ 2) := by
    have hpowq : (2 * q) ^ 37 = (2 : ℝ) ^ 35 * q ^ 32 * (2 * q) ^ 2 * (q ^ 2 * q) := by ring
    rw [hpowq]
    field_simp [hq0.ne', hη.ne', hP.ne', h2_35.ne']
  rw [hrew]
  exact div_le_div_of_nonneg_right hfrac (by positivity)

private lemma actual_exterior_numeric {q η : ℝ} (hqR : 3 ≤ q) (hη : 0 < η) :
    let R := 2 * q
    let T := 30 * Real.log R + 60
    let L : ℝ × ℝ := (Real.log R, 1 / 2)
    let M := Real.exp 20 * (1 / 400) * q * (187628 / η) ^ 2
    M * (8 * Real.exp (-(5 / 4 : ℝ) * T) * tailAC (5 / 4) L 0 * tailAC (5 / 4) L T) ≤
      1 / ((2 : ℝ) ^ 100 * q ^ 2 * η ^ 2) := by
  intro R T L M
  have hq0 : (0 : ℝ) < q := by linarith
  have hR6 : (6 : ℝ) ≤ R := by dsimp [R]; linarith
  have hR0 : (0 : ℝ) < R := by linarith
  have hlogR_ge : (3 / 2 : ℝ) ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le hR0]
    have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have h3 : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 ≤ R ^ 2 := by
      rw [h3]
      calc
        (Real.exp 1) ^ 3 ≤ (2.72 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
        _ ≤ 6 ^ 2 := by norm_num
        _ ≤ R ^ 2 := pow_le_pow_left₀ (by norm_num) hR6 2
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  have hlogR0 : 0 ≤ Real.log R := by linarith
  have hT_ge : (60 : ℝ) ≤ T := by dsimp [T]; linarith
  have htail0 : tailAC (5 / 4) L 0 ≤ 14 * Real.log R := by
    unfold tailAC L
    norm_num
    linarith
  have htailT : tailAC (5 / 4) L T ≤ 2 * (T + 1) ^ 3 * Real.log R :=
    tailAC_T_le hlogR_ge hT_ge
  have hTp1 : T + 1 ≤ 71 * Real.log R := by
    dsimp [T]; linarith
  have hlogR5 : (Real.log R) ^ 5 ≤ 1024 * R ^ 2 := by
    have hlogR_rpow : Real.log R ≤ 4 * R ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_rpow hR0 (1 / 4 : ℝ)
      have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hR0 (1 / 4 : ℝ))
      linarith
    have h5 : (Real.log R) ^ 5 ≤ (4 * R ^ (1 / 4 : ℝ)) ^ 5 :=
      pow_le_pow_left₀ hlogR0 hlogR_rpow 5
    have hpow : (R ^ (1 / 4 : ℝ)) ^ 5 ≤ R ^ 2 := by
      rw [← Real.rpow_natCast (R ^ (1 / 4 : ℝ)) 5, ← Real.rpow_mul hR0.le,
        ← Real.rpow_natCast R 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc
      (Real.log R) ^ 5 ≤ 4 ^ 5 * (R ^ (1 / 4 : ℝ)) ^ 5 := by rwa [mul_pow] at h5
      _ ≤ 1024 * R ^ 2 := by
        have : (4 : ℝ) ^ 5 = 1024 := by norm_num
        rw [this]
        exact mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hexp20 : Real.exp 20 ≤ (11 / 4 : ℝ) ^ 20 := by
    have h1 : Real.exp 1 ≤ 11 / 4 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 20 = (Real.exp 1) ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le h1 20
  have hdecay : Real.exp (-(5 / 4 : ℝ) * T) ≤ 1 / ((2 : ℝ) ^ 108 * R ^ 37) :=
    ShortCutDecay.bound R (by linarith)
  have hprod_tail : tailAC (5 / 4) L 0 * tailAC (5 / 4) L T ≤ 14 * 2 * 71 ^ 3 * 1024 * R ^ 2 := by
    have htT_nn : 0 ≤ tailAC (5 / 4) L T := by unfold tailAC L; positivity
    calc
      tailAC (5 / 4) L 0 * tailAC (5 / 4) L T
          ≤ (14 * Real.log R) * (2 * (T + 1) ^ 3 * Real.log R) :=
            mul_le_mul htail0 htailT htT_nn (by positivity)
      _ ≤ (14 * Real.log R) * (2 * (71 * Real.log R) ^ 3 * Real.log R) := by
            have h3 := pow_le_pow_left₀ (by linarith) hTp1 3
            gcongr
      _ = 14 * 2 * 71 ^ 3 * (Real.log R) ^ 5 := by ring
      _ ≤ 14 * 2 * 71 ^ 3 * (1024 * R ^ 2) := by gcongr
      _ = 14 * 2 * 71 ^ 3 * 1024 * R ^ 2 := by ring
  have hstep : M * (8 * Real.exp (-(5 / 4 : ℝ) * T) * tailAC (5 / 4) L 0 * tailAC (5 / 4) L T) ≤
      ((11 / 4 : ℝ) ^ 20 * (1 / 400) * q * (187628 / η) ^ 2) *
        (8 * (1 / ((2 : ℝ) ^ 108 * R ^ 37)) * (14 * 2 * 71 ^ 3 * 1024 * R ^ 2)) := by
    have ht0_nn : 0 ≤ tailAC (5 / 4) L 0 := by unfold tailAC L; positivity
    have htT_nn : 0 ≤ tailAC (5 / 4) L T := by unfold tailAC L; positivity
    have hM_le : M ≤ (11 / 4 : ℝ) ^ 20 * (1 / 400) * q * (187628 / η) ^ 2 := by
      unfold M; gcongr
    rw [show 8 * Real.exp (-(5 / 4 : ℝ) * T) * tailAC (5 / 4) L 0 * tailAC (5 / 4) L T =
        8 * Real.exp (-(5 / 4 : ℝ) * T) * (tailAC (5 / 4) L 0 * tailAC (5 / 4) L T) by ring]
    exact mul_le_mul hM_le (mul_le_mul (mul_le_mul_of_nonneg_left hdecay (by norm_num))
      hprod_tail (mul_nonneg ht0_nn htT_nn) (by positivity)) (by positivity) (by positivity)
  refine hstep.trans ?_
  have h108 : (2 : ℝ) ^ 108 = 256 * (2 : ℝ) ^ (100 : ℝ) := by
    rw [← Real.rpow_natCast, show ((108 : ℕ) : ℝ) = (8 : ℝ) + (100 : ℝ) by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have h8 : (2 : ℝ) ^ (8 : ℝ) = 256 := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h8]
  have h100 : (2 : ℝ) ^ 100 = (2 : ℝ) ^ (100 : ℝ) := by
    rw [← Real.rpow_natCast]
    norm_num
  have hR_eq : R = 2 * q := rfl
  rw [h108, h100, hR_eq]
  exact actual_exterior_final hqR hη (Real.rpow_pos_of_pos (by norm_num) (100 : ℝ))

lemma actual_exterior_bound (hGRH : GRH) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    let T := 30 * Real.log (2 * (q : ℝ)) + 60
    let fa := fun p : ℝ × ℝ => WC (lineC η p.1) (lineC η p.2) * Ssum q (lineC η p.1) (lineC η p.2)
    Integrable fa ∧ (∫ p : ℝ × ℝ in outsideC T, ‖fa p‖) ≤ 1 / ((2 : ℝ) ^ 100 * (q : ℝ) ^ 2 * η ^ 2) := by
  intro T fa
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  let R : ℝ := 2 * (q : ℝ)
  have hR0 : (0 : ℝ) < R := by dsimp [R]; linarith
  have hlogR0 : 0 ≤ Real.log R := Real.log_nonneg (by dsimp [R]; linarith)
  have hT0 : 0 ≤ T := by dsimp [T]; linarith
  let L : ℝ × ℝ := (Real.log R, 1 / 2)
  have hL : 0 ≤ L.1 ∧ 0 ≤ L.2 := ⟨hlogR0, by norm_num⟩
  let M : ℝ := Real.exp 20 * (1 / 400) * (q : ℝ) * (187628 / η) ^ 2
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  -- Pointwise domination
  have hdom : ∀ p : ℝ × ℝ, ‖fa p‖ ≤ M * productC (5 / 4) L p := by
    intro p
    have hW := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope (lineC η p.1) (lineC η p.2)
      (by rw [lineC_re]; linarith) (by rw [lineC_re]; linarith)
      (by rw [lineC_re]; linarith) (by rw [lineC_re]; linarith)
    change ‖WC (lineC η p.1) (lineC η p.2)‖ ≤ _ at hW
    have hre : -((lineC η p.1 + lineC η p.2).re + 1) = -2 - 2 * η := by simp [lineC_re]; ring
    rw [hre, Complex.add_im, lineC_im, lineC_im] at hW
    have h20 : (20 : ℝ) ^ (-2 - 2 * η) ≤ 1 / 400 := by
      calc
        (20 : ℝ) ^ (-2 - 2 * η) ≤ (20 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 400 := by rw [Real.rpow_neg (by norm_num)]; norm_num
    have hsq (x : ℝ) : Real.sqrt (1 + |x| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |x|) ≤
        (1 + |x|) * (1 + 4 * |x|) := by
      have h1 : Real.sqrt (1 + |x| ^ 2) ≤ 1 + |x| := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith [abs_nonneg x]
      have h2 : Real.sqrt (1 + 2 * Real.pi * |x|) ≤ 1 + 4 * |x| := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (abs_nonneg x), sq_nonneg |x|]
      exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    have hexp : Real.exp (-(Real.pi / 2) * (|p.1| + |p.2|) +
        Real.arctan (Real.pi / 10) * |p.1 + p.2|) ≤
        Real.exp (-(5 / 4 : ℝ) * |p.1|) * Real.exp (-(5 / 4 : ℝ) * |p.2|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha : 0 ≤ Real.arctan (Real.pi / 10) := Real.arctan_nonneg.mpr (by positivity)
      have hθ := Real.arctan_le_self (show 0 ≤ Real.pi / 10 by positivity)
      have hd : (5 / 4 : ℝ) ≤ Real.pi / 2 - Real.arctan (Real.pi / 10) := by
        linarith [Real.pi_gt_d2]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr (abs_add_le p.1 p.2)),
        mul_nonneg (sub_nonneg.mpr hd) (add_nonneg (abs_nonneg p.1) (abs_nonneg p.2))]
    have hW_le : ‖WC (lineC η p.1) (lineC η p.2)‖ ≤
        Real.exp 20 * (1 / 400) * ((1 + |p.1|) * (1 + 4 * |p.1|)) *
          ((1 + |p.2|) * (1 + 4 * |p.2|)) *
          (Real.exp (-(5 / 4 : ℝ) * |p.1|) * Real.exp (-(5 / 4 : ℝ) * |p.2|)) := by
      refine hW.trans ?_
      have hs1 := mul_le_mul_of_nonneg_left h20 (Real.exp_pos 20).le
      have hs2 := mul_le_mul hs1 (hsq p.1) (by positivity) (by positivity)
      have hs3 := mul_le_mul hs2 (hsq p.2) (by positivity) (by positivity)
      exact mul_le_mul hs3 hexp (Real.exp_pos _).le (by positivity)
    have hS_le : ‖Ssum q (lineC η p.1) (lineC η p.2)‖ ≤
        (q : ℝ) * (187628 / η) ^ 2 * (L.1 + L.2 * |p.1|) * (L.1 + L.2 * |p.2|) := by
      unfold Ssum
      have hC := grhLogDerivConst_le hη hη1
      have hcard : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card : ℝ) ≤ (q : ℝ) := by
        have h1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card ≤
            Fintype.card (DirichletCharacter ℂ q) := Finset.card_le_univ _
        rw [← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at h1
        exact_mod_cast h1.trans (Nat.totient_le q)
      calc
        ‖∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            χ (-1 : ZMod q) * (deriv χ.LFunction (lineC η p.1) / χ.LFunction (lineC η p.1)) *
              (deriv (χ⁻¹).LFunction (lineC η p.2) / (χ⁻¹).LFunction (lineC η p.2))‖
            ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
                ‖χ (-1 : ZMod q) * (deriv χ.LFunction (lineC η p.1) / χ.LFunction (lineC η p.1)) *
                  (deriv (χ⁻¹).LFunction (lineC η p.2) / (χ⁻¹).LFunction (lineC η p.2))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              ((187628 / η) * (L.1 + L.2 * |p.1|)) * ((187628 / η) * (L.1 + L.2 * |p.2|)) := by
            refine Finset.sum_le_sum fun χ hχ => ?_
            have hprim : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
            have hne1 : χ ≠ 1 := primitive_ne_one hq hprim
            have hne2 : χ⁻¹ ≠ 1 := by
              rw [← MulChar.star_eq_inv]; exact star_primitive_ne_one hq hprim
            have hb1 := nonprincipal_grh_logDeriv_le hGRH hq χ hne1 hη
              (z := lineC η p.1) (by rw [lineC_re]) (by rw [lineC_re]; linarith)
            have hb2 := nonprincipal_grh_logDeriv_le hGRH hq χ⁻¹ hne2 hη
              (z := lineC η p.2) (by rw [lineC_re]) (by rw [lineC_re]; linarith)
            rw [lineC_im] at hb1 hb2
            have hl1 : grhLogDerivConst η * Real.log ((q : ℝ) * (2 + |p.1|)) ≤
                (187628 / η) * (L.1 + L.2 * |p.1|) := by
              have hnn : 0 ≤ Real.log ((q : ℝ) * (2 + |p.1|)) :=
                Real.log_nonneg (by nlinarith [abs_nonneg p.1])
              exact mul_le_mul hC (log_q_two_add_abs_le hq p.1) hnn (by positivity)
            have hl2 : grhLogDerivConst η * Real.log ((q : ℝ) * (2 + |p.2|)) ≤
                (187628 / η) * (L.1 + L.2 * |p.2|) := by
              have hnn : 0 ≤ Real.log ((q : ℝ) * (2 + |p.2|)) :=
                Real.log_nonneg (by nlinarith [abs_nonneg p.2])
              exact mul_le_mul hC (log_q_two_add_abs_le hq p.2) hnn (by positivity)
            rw [norm_mul, norm_mul]
            exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hb1.trans hl1))
              (hb2.trans hl2) (norm_nonneg _) (by positivity)
        _ = ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card : ℝ) *
              (((187628 / η) * (L.1 + L.2 * |p.1|)) * ((187628 / η) * (L.1 + L.2 * |p.2|))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (q : ℝ) * (((187628 / η) * (L.1 + L.2 * |p.1|)) * ((187628 / η) * (L.1 + L.2 * |p.2|))) := by
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
    dsimp only [fa]
    rw [norm_mul]
    refine (mul_le_mul hW_le hS_le (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold M productC profileC polyC
    ring
  -- Continuity / integrability of fa
  have hfa_int : Integrable fa := by
    have hcont_line : Continuous (lineC η) := by unfold lineC; fun_prop
    have hcont_S : Continuous (fun p : ℝ × ℝ => Ssum q (lineC η p.1) (lineC η p.2)) := by
      unfold Ssum
      refine continuous_finsetSum _ fun χ hχ => ?_
      have hprim : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
      have hne1 : χ ≠ 1 := primitive_ne_one hq hprim
      have hne2 : χ⁻¹ ≠ 1 := by rw [← MulChar.star_eq_inv]; exact star_primitive_ne_one hq hprim
      have hc1 : Continuous (fun y : ℝ => deriv χ.LFunction (lineC η y) / χ.LFunction (lineC η y)) := by
        refine continuous_iff_continuousAt.mpr fun y => ?_
        have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
        have hmem : lineC η y ∈ {s : ℂ | 1 / 2 < s.re} := by simp [lineC_re, hη]
        have hd := (nonprincipal_logDeriv_differentiableOn hGRH χ hne1).differentiableAt (hopen.mem_nhds hmem)
        exact hd.continuousAt.comp hcont_line.continuousAt
      have hc2 : Continuous (fun y : ℝ => deriv (χ⁻¹).LFunction (lineC η y) / (χ⁻¹).LFunction (lineC η y)) := by
        refine continuous_iff_continuousAt.mpr fun y => ?_
        have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
        have hmem : lineC η y ∈ {s : ℂ | 1 / 2 < s.re} := by simp [lineC_re, hη]
        have hd := (nonprincipal_logDeriv_differentiableOn hGRH χ⁻¹ hne2).differentiableAt (hopen.mem_nhds hmem)
        exact hd.continuousAt.comp hcont_line.continuousAt
      exact ((continuous_const.mul (hc1.comp continuous_fst)).mul (hc2.comp continuous_snd))
    have hmeas_W' : Measurable (fun p : ℝ × ℝ => WC (lineC η p.1) (lineC η p.2)) := by
      have hF : Continuous (fun z : ℂ × (ℝ × ℝ) =>
          Complex.exp (-(DoubleMellinMix.freq z.2 : ℂ) * Complex.I) *
            ((20 : ℂ) - (DoubleMellinMix.freq z.2 : ℂ) * Complex.I) ^ (-z.1)) := by
        have h1 : Continuous (fun z : ℂ × (ℝ × ℝ) =>
            Complex.exp (-(DoubleMellinMix.freq z.2 : ℂ) * Complex.I)) := by
          unfold DoubleMellinMix.freq; fun_prop
        have h2 : Continuous (fun z : ℂ × (ℝ × ℝ) =>
            (20 : ℂ) - (DoubleMellinMix.freq z.2 : ℂ) * Complex.I) := by
          unfold DoubleMellinMix.freq; fun_prop
        exact h1.mul (h2.cpow continuous_fst.neg fun _ => Or.inl (by simp))
      have hmix_meas : Measurable DoubleMellinMix.mixing := by
        have hi := hF.stronglyMeasurable.integral_prod_right' (ν := DoubleMellinMix.box)
        exact (stronglyMeasurable_const.mul hi).measurable
      have hw_eq : wC = fun x : ℝ => (GouExactSelector.select x : ℂ) := by
        funext x
        unfold wC wR sincR GouExactSelector.select
        by_cases hx : x = 1
        · simp [hx]
        · rw [ite_eq_right hx, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]
      have hW_eq : (fun p : ℝ × ℝ => WC (lineC η p.1) (lineC η p.2)) =
          fun p => Complex.Gamma (lineC η p.1 + 1 / 2) * Complex.Gamma (lineC η p.2 + 1 / 2) *
            DoubleMellinMix.mixing (lineC η p.1 + lineC η p.2 + 1) := by
        funext p
        unfold WC
        have hre : 0 < (lineC η p.1 + lineC η p.2 + 1).re := by simp [lineC_re]; linarith
        rw [hw_eq, DoubleMellinMix.selector_split _ hre]
        field_simp [Complex.Gamma_ne_zero_of_re_pos hre]
      rw [hW_eq]
      have hG : Continuous (fun y : ℝ => Complex.Gamma (lineC η y + 1 / 2)) := by
        refine continuous_iff_continuousAt.mpr fun y => ?_
        have hd : DifferentiableAt ℂ Complex.Gamma (lineC η y + 1 / 2) := by
          apply Complex.differentiableAt_Gamma
          intro n hn
          have hr := congrArg Complex.re hn
          simp only [Complex.add_re, lineC_re, Complex.div_ofNat_re, Complex.one_re,
            Complex.neg_re, Complex.natCast_re] at hr
          linarith [Nat.cast_nonneg (α := ℝ) n]
        exact hd.continuousAt.comp (f := fun y : ℝ => lineC η y + 1 / 2)
          (hcont_line.add continuous_const).continuousAt
      exact (((hG.measurable.comp measurable_fst).mul (hG.measurable.comp measurable_snd)).mul
        (hmix_meas.comp ((((hcont_line.comp continuous_fst).add
          (hcont_line.comp continuous_snd)).add continuous_const).measurable)))
    have hdom_int := (productC_integrable (show (0 : ℝ) < 5 / 4 by norm_num) hL).const_mul M
    exact hdom_int.mono' (hmeas_W'.mul hcont_S.measurable).aestronglyMeasurable
      (Eventually.of_forall hdom)
  refine ⟨hfa_int, ?_⟩
  -- Numerical bound on the exterior integral
  have hdom_int := (productC_integrable (show (0 : ℝ) < 5 / 4 by norm_num) hL).const_mul M
  have hint_le : (∫ p in outsideC T, ‖fa p‖) ≤
      M * (8 * Real.exp (-(5 / 4 : ℝ) * T) * tailAC (5 / 4) L 0 * tailAC (5 / 4) L T) := by
    calc
      (∫ p in outsideC T, ‖fa p‖) ≤ ∫ p in outsideC T, M * productC (5 / 4) L p :=
        integral_mono hfa_int.norm.integrableOn hdom_int.integrableOn hdom
      _ = M * (∫ p in outsideC T, productC (5 / 4) L p) := integral_const_mul _ _
      _ ≤ M * (8 * Real.exp (-(5 / 4 : ℝ) * T) * tailAC (5 / 4) L 0 * tailAC (5 / 4) L T) :=
        mul_le_mul_of_nonneg_left (outsideC_bound (by norm_num) hL hT0) hM0
  exact hint_le.trans (actual_exterior_numeric hqR hη)

theorem shortened_exterior_of_GRH (hGRH : GRH) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (N : ℕ) (hN : 4000000000000000000 ≤ N) :
    let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let K := fun (q : ℕ) (s t : ℂ) =>
      ζq q (2 - s - t) * ζq q (s + t) * Aq q (1 - t) (1 - s) s t /
        (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℂ))) ^ 2
    let X := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) *
      Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let num := fun (q : ℕ) [NeZero q] (e : ℕ) =>
      (Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
        χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let exterior := fun (q : ℕ) [NeZero q] =>
      let T := 30 * Real.log (2 * (q : ℝ)) + 60
      ∫ p : ℝ × ℝ in outsideC T,
        let s := lineC η p.1
        let t := lineC η p.2
        ‖WC s t * Ssum q s t‖ +
        ‖WC s t * ((num q 0 : ℂ) * X q 0 s * X q 0 t -
          (num q 1 : ℂ) * X q 1 s * X q 1 t) * K q s t‖
    (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
      (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
        if hq : q = 0 then 0 else @exterior q ⟨hq⟩) ≤ (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 := by
  intro ζq Aq K X num exterior
  let F (q : ℕ) : ℝ := if hq : q = 0 then 0 else @exterior q ⟨hq⟩
  have hF (q : ℕ) (hq : 3 ≤ q) : F q ≤ (2 : ℝ) ^ (-94 : ℝ) / ((q : ℝ) ^ 2 * η ^ 2) := by
    have hne : q ≠ 0 := by omega
    let : NeZero q := ⟨hne⟩
    simp only [F, dite_eq_right hne]
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
    let T := 30 * Real.log (2 * (q : ℝ)) + 60
    have hT : 0 ≤ T := by
      dsimp [T]
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (q : ℝ) by linarith)]
    let c₀ : ℂ := (num q 0 : ℕ)
    let c₁ : ℂ := -((num q 1 : ℕ) : ℂ)
    have hactual := actual_exterior_bound hGRH hη hη1 q hq
    have hreflected := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinReflectedTail
      q hq η T hη hη1 hT c₀ c₁
    have hn : ‖c₀‖ + ‖c₁‖ ≤ (q : ℝ) := ShortCutCombine.norm_parity_coefficients_le q
    have hB := ShortCutCombine.euler_bound q (by omega) (by positivity : (0 : ℝ) ≤ 2 * η) (by linarith)
    have hRb := hreflected.2.trans (ShortCutReflected.bound hqR hη hη1 (by positivity) hn hB.1 hB.2)
    have hsum := ShortCutCombine.exterior_le hactual.1 hreflected.1 hq0 hη hactual.2 hRb
    change (∫ p in outsideC T,
      ‖WC (lineC η p.1) (lineC η p.2) * Ssum q (lineC η p.1) (lineC η p.2)‖ +
      ‖WC (lineC η p.1) (lineC η p.2) *
        ((num q 0 : ℂ) * X q 0 (lineC η p.1) * X q 0 (lineC η p.2) -
          (num q 1 : ℂ) * X q 1 (lineC η p.1) * X q 1 (lineC η p.2)) *
        K q (lineC η p.1) (lineC η p.2)‖) ≤ _
    simp_rw [ShortCutCombine.reflected_eq]
    exact hsum
  exact ShortCutConductor.total N (by omega) hη hη1 F
    (Conjectures.Goldbach.AlpogeRouteWeightedConductorBudget N (by omega) (1 / 2) le_rfl) hF

end
end SqrtPointwiseActualTail
