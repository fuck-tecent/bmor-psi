import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.LabordeWeight
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.LinearSieveBridge
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.SelbergTwoDim
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.ProfileDecomp
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.MertensSum
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.MainTermEval

open Finset BigOperators MeasureTheory
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace IwaniecLaborde

noncomputable section

/-! ### 1. Exact perturbed rational parameters and certified main-term margin -/

def epsSelb : ℝ := 1 / 50000
def epsLin : ℝ := 1 / 100000
def deltaFinal : ℝ := ilDelta - 3 * epsLin
def thetaFinal : ℝ := ilTheta - epsSelb
def d1Final : ℝ := ilD1Exp - 2 * epsSelb
def bFinal : ℝ := ilB
def cFinal : ℝ := 6 / deltaFinal - 1 - bFinal
def rFinal : ℕ := ⌈4 / epsLin⌉₊ + 4

lemma rFinal_ge_one : 1 ≤ rFinal := by
  unfold rFinal; omega

lemma rFinal_ge_selb : ⌈3 / epsSelb⌉₊ + 4 ≤ rFinal := by
  unfold rFinal epsSelb epsLin
  have h1 : (3 / (1 / 50000 : ℝ)) ≤ 4 / (1 / 100000 : ℝ) := by norm_num
  have h2 : ⌈(3 / (1 / 50000 : ℝ))⌉₊ ≤ ⌈(4 / (1 / 100000 : ℝ))⌉₊ := Nat.ceil_mono h1
  omega

private lemma log_one_add_ge_quad {w : ℝ} (hw : 0 ≤ w) :
    w - w ^ 2 / 2 ≤ Real.log (1 + w) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (t ^ 2 / (1 + t)) t := by
    intro t ht
    have ht1 : (1 + t) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have h1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log ht1
    have h2 : HasDerivAt (fun u : ℝ => u - u ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      convert (hasDerivAt_id' t).sub (hsq.div_const 2) using 1
      ring
    convert h1.sub h2 using 1
    field_simp [ht1]
    ring
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv t (Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp ht)))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
      rw [(hderiv t (Set.mem_Ici.mpr ht0)).deriv]
      positivity
  have h0 : g 0 ≤ g w := hmono (Set.mem_Ici.mpr le_rfl) hw hw
  simp only [g, add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_self] at h0
  linarith

theorem certified_margin_final :
    (1 / 500 : ℝ) ≤
      idealW1 bFinal cFinal (thetaFinal / deltaFinal) -
      idealW2 cFinal (thetaFinal / deltaFinal) (d1Final / deltaFinal) := by
  have hi4 : idealI4 bFinal cFinal (thetaFinal / deltaFinal) ≤ (1055 / 100000 : ℝ) := by
    rw [idealI4_eq (by norm_num [bFinal, ilB])
      (by norm_num [bFinal, thetaFinal, deltaFinal, epsSelb, epsLin, ilB, ilTheta, ilDelta])
      (by norm_num [thetaFinal, deltaFinal, epsSelb, epsLin, ilTheta, ilDelta])]
    have ha_pos : 0 < 6 * (thetaFinal / deltaFinal) / bFinal := by
      norm_num [bFinal, thetaFinal, deltaFinal, epsSelb, epsLin, ilB, ilTheta, ilDelta]
    have hlog1 : Real.log (6 * (thetaFinal / deltaFinal) / bFinal) ≤
        6 * (thetaFinal / deltaFinal) / bFinal - 1 := Real.log_le_sub_one_of_pos ha_pos
    set u : ℝ := (6 - bFinal) / (6 * (1 - thetaFinal / deltaFinal)) - 1
    have hu_nonneg : 0 ≤ u := by
      dsimp [u]
      norm_num [bFinal, thetaFinal, deltaFinal, epsSelb, epsLin, ilB, ilTheta, ilDelta]
    have hinv : 6 * (1 - thetaFinal / deltaFinal) / (6 - bFinal) = (1 + u)⁻¹ := by
      dsimp [u]
      have h1u : 1 + ((6 - bFinal) / (6 * (1 - thetaFinal / deltaFinal)) - 1) =
          (6 - bFinal) / (6 * (1 - thetaFinal / deltaFinal)) := by ring
      rw [h1u, inv_div]
    have hlog2 : Real.log (6 * (1 - thetaFinal / deltaFinal) / (6 - bFinal)) ≤
        -(u - u ^ 2 / 2) := by
      rw [hinv, Real.log_inv]
      linarith [log_one_add_ge_quad hu_nonneg]
    have hcpos : 0 ≤ cFinal / 3 := by
      norm_num [cFinal, bFinal, deltaFinal, epsLin, ilB, ilDelta]
    have h6mc : 0 ≤ (6 - cFinal) / 3 := by
      norm_num [cFinal, bFinal, deltaFinal, epsLin, ilB, ilDelta]
    have hcomb :
        (cFinal / 3) * Real.log (6 * (thetaFinal / deltaFinal) / bFinal) +
        ((6 - cFinal) / 3) * Real.log (6 * (1 - thetaFinal / deltaFinal) / (6 - bFinal)) ≤
        (cFinal / 3) * (6 * (thetaFinal / deltaFinal) / bFinal - 1) +
        ((6 - cFinal) / 3) * (-(u - u ^ 2 / 2)) := by
      gcongr
    have hnum : (cFinal / 3) * (6 * (thetaFinal / deltaFinal) / bFinal - 1) +
        ((6 - cFinal) / 3) * (-(u - u ^ 2 / 2)) ≤ (1055 / 100000 : ℝ) := by
      dsimp [u]
      norm_num [cFinal, bFinal, thetaFinal, deltaFinal, epsSelb, epsLin, ilB, ilTheta, ilDelta]
    linarith
  unfold idealW1 idealI1 idealW2
  have hf6 := fnorm_six_lower
  have hj1 := idealJ1_ilB_upper
  have hi2 := idealI2_ilB_upper
  have hi3 := idealI3_ilB_upper
  change (1 / 500 : ℝ) ≤
    (2 * cFinal - bFinal - 1) * fnorm 6 - (cFinal - bFinal) * idealJ1 bFinal -
      idealI2 bFinal - idealI3 bFinal -
      idealI4 bFinal cFinal (thetaFinal / deltaFinal) -
      (2 * (cFinal / 6 - thetaFinal / deltaFinal) / (d1Final / deltaFinal)) ^ 2
  have hb_eq : bFinal = ilB := rfl
  rw [hb_eq] at hi4 ⊢
  have hw2 : (2 * (cFinal / 6 - thetaFinal / deltaFinal) / (d1Final / deltaFinal)) ^ 2 <
      (4650 / 100000 : ℝ) := by
    norm_num [cFinal, bFinal, thetaFinal, deltaFinal, d1Final, epsSelb, epsLin,
      ilB, ilTheta, ilDelta, ilD1Exp]
  have h2c : 0 ≤ 2 * cFinal - ilB - 1 := by
    norm_num [cFinal, bFinal, deltaFinal, epsLin, ilDelta, ilB]
  have hcb : 0 ≤ cFinal - ilB := by
    norm_num [cFinal, bFinal, deltaFinal, epsLin, ilDelta, ilB]
  have hprod1 : (2 * cFinal - ilB - 1) * (56136653 / 100000000 : ℝ) ≤
      (2 * cFinal - ilB - 1) * fnorm 6 := mul_le_mul_of_nonneg_left hf6 h2c
  have hprod2 : (cFinal - ilB) * idealJ1 ilB ≤
      (cFinal - ilB) * (112365172 / 100000000 : ℝ) := mul_le_mul_of_nonneg_left hj1 hcb
  have hlin : (1 / 500 : ℝ) ≤
      (2 * cFinal - ilB - 1) * (56136653 / 100000000 : ℝ) -
      (cFinal - ilB) * (112365172 / 100000000 : ℝ) -
      (91552529 / 100000000 : ℝ) - (119794694 / 100000000 : ℝ) -
      (1055 / 100000 : ℝ) - (4650 / 100000 : ℝ) := by
    norm_num [cFinal, bFinal, deltaFinal, epsLin, ilDelta, ilB]
  linarith

/-! ### 2. `e^{-γ}` cancellation, uniform `Fnorm` shift, and integrability helpers -/

lemma exp_neg_gamma_mul_suzukiUpper {s : ℝ} (hs : 1 < s) (hs' : s ≤ 5) :
    Real.exp (-Real.eulerMascheroniConstant) * suzukiContinuousUpperFactor s = Fnorm s := by
  rw [suzukiUpperFactor_eq_half_amplitude_mul_Fnorm hs hs',
    Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Sieve.suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
      jr1965Section13HatSourceContract]
  have hexp : Real.exp (-Real.eulerMascheroniConstant) * Real.exp Real.eulerMascheroniConstant = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination Fnorm s * hexp

lemma exp_neg_gamma_mul_suzukiLower {s : ℝ} (hs : 4 ≤ s) (hs' : s ≤ 6) :
    Real.exp (-Real.eulerMascheroniConstant) * suzukiContinuousLowerFactor s = fnorm s := by
  rw [suzukiLowerFactor_eq_half_amplitude_mul_fnorm hs hs',
    Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Sieve.suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
      jr1965Section13HatSourceContract]
  have hexp : Real.exp (-Real.eulerMascheroniConstant) * Real.exp Real.eulerMascheroniConstant = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination fnorm s * hexp

lemma rpow_le_self_of_one_lt {D e : ℝ} (hD : 1 < D) (he : e ≤ 1) : D ^ e ≤ D := by
  simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD.le he

lemma rpow_lt_self_of_one_lt {D e : ℝ} (hD : 1 < D) (he : e < 1) : D ^ e < D := by
  simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hD he

lemma rpow_eventually_ge_final (α B : ℝ) (hα : 0 < α) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → B ≤ x ^ α := by
  let X₀ : ℝ := max 16 ((max 1 B) ^ (1 / α))
  refine ⟨X₀, le_max_left _ _, fun x hx => ?_⟩
  have hx1 : (max 1 B) ^ (1 / α) ≤ x := (le_max_right _ _).trans hx
  have hpow := Real.rpow_le_rpow (by positivity) hx1 hα.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hpow
  exact (le_max_right 1 B).trans hpow

lemma log_ceil_rpow_diff {D s : ℝ} (hD : 1 < D) (hs : 1 / 6 ≤ s) (hDs : 2 ≤ D ^ s) :
    s * Real.log D ≤ Real.log (⌈D ^ s⌉₊ : ℝ) ∧
    Real.log (⌈D ^ s⌉₊ : ℝ) - s * Real.log D ≤ 1 / D ^ (1 / 6 : ℝ) := by
  have hDs_pos : 0 < D ^ s := by positivity
  have hle : D ^ s ≤ (⌈D ^ s⌉₊ : ℝ) := Nat.le_ceil (D ^ s)
  have hlt : (⌈D ^ s⌉₊ : ℝ) < D ^ s + 1 := Nat.ceil_lt_add_one hDs_pos.le
  constructor
  · have h := Real.log_le_log hDs_pos hle
    rwa [Real.log_rpow (by linarith)] at h
  · have hdiv : (⌈D ^ s⌉₊ : ℝ) / D ^ s ≤ 1 + 1 / D ^ s := by
      rw [div_le_iff₀ hDs_pos]
      have : (1 + 1 / D ^ s) * D ^ s = D ^ s + 1 := by field_simp [hDs_pos.ne']
      linarith
    have hlog_div : Real.log ((⌈D ^ s⌉₊ : ℝ) / D ^ s) =
        Real.log (⌈D ^ s⌉₊ : ℝ) - s * Real.log D := by
      rw [Real.log_div (by linarith) hDs_pos.ne', Real.log_rpow (by linarith)]
    rw [← hlog_div]
    have h1 : Real.log ((⌈D ^ s⌉₊ : ℝ) / D ^ s) ≤ (⌈D ^ s⌉₊ : ℝ) / D ^ s - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) hDs_pos)
    have h2 : D ^ (1 / 6 : ℝ) ≤ D ^ s := Real.rpow_le_rpow_of_exponent_le hD.le hs
    have h3 : 1 / D ^ s ≤ 1 / D ^ (1 / 6 : ℝ) :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _) h2
    linarith

private lemma arg_ceil_shift_bound {D s p : ℝ} (hD : 2 ≤ D) (hs1 : 1 / 6 ≤ s) (_hs2 : s ≤ 1 / 2)
    (hDs : 2 ≤ D ^ s) (hp1 : D ^ s ≤ p) (hp2 : p < D) :
    let u_act := Real.log (D / p) / Real.log (⌈D ^ s⌉₊ : ℝ)
    let u_id := (1 - Real.log p / Real.log D) / s
    u_act ≤ u_id ∧ u_id - u_act ≤ 72 / D ^ (1 / 6 : ℝ) := by
  intro u_act u_id
  have hD1 : 1 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hlogD_ge : 1 / 2 ≤ Real.log D := by
    have : Real.log 2 ≤ Real.log D := Real.log_le_log (by norm_num) hD
    linarith [Real.log_two_gt_d9]
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp1
  have hnum_nonneg : 0 ≤ Real.log (D / p) := Real.log_nonneg ((one_le_div hp_pos).mpr hp2.le)
  have hnum_le : Real.log (D / p) ≤ Real.log D := by
    rw [Real.log_div (by linarith) hp_pos.ne']
    have hp_ge1 : 1 ≤ p := le_trans (by linarith) hp1
    linarith [Real.log_nonneg hp_ge1]
  have hnum_eq : Real.log (D / p) = (1 - Real.log p / Real.log D) * Real.log D := by
    rw [Real.log_div (by linarith) hp_pos.ne']
    field_simp [hlogD.ne']
  have ⟨hlog_ge, hlog_diff⟩ := log_ceil_rpow_diff hD1 hs1 hDs
  have hslogD_pos : 0 < s * Real.log D := by positivity
  have hceil_log_pos : 0 < Real.log (⌈D ^ s⌉₊ : ℝ) := lt_of_lt_of_le hslogD_pos hlog_ge
  have huid_eq : u_id = Real.log (D / p) / (s * Real.log D) := by
    dsimp [u_id]; rw [hnum_eq]; field_simp [hlogD.ne']
  constructor
  · rw [huid_eq]
    exact div_le_div_of_nonneg_left hnum_nonneg hslogD_pos hlog_ge
  · rw [huid_eq]
    have hsub : Real.log (D / p) / (s * Real.log D) - Real.log (D / p) / Real.log (⌈D ^ s⌉₊ : ℝ) =
        Real.log (D / p) * (Real.log (⌈D ^ s⌉₊ : ℝ) - s * Real.log D) /
          (s * Real.log D * Real.log (⌈D ^ s⌉₊ : ℝ)) := by
      field_simp [hslogD_pos.ne', hceil_log_pos.ne']
    rw [hsub]
    have hden : (1 / 72 : ℝ) * Real.log D ≤ s * Real.log D * Real.log (⌈D ^ s⌉₊ : ℝ) := by
      have h1 : (1 / 6 : ℝ) * Real.log D ≤ s * Real.log D := by nlinarith
      have h2 : (1 / 12 : ℝ) ≤ s * Real.log D := by nlinarith
      have h3 : (1 / 12 : ℝ) ≤ Real.log (⌈D ^ s⌉₊ : ℝ) := le_trans h2 hlog_ge
      nlinarith
    have hnum_ub : Real.log (D / p) * (Real.log (⌈D ^ s⌉₊ : ℝ) - s * Real.log D) ≤
        Real.log D * (1 / D ^ (1 / 6 : ℝ)) :=
      mul_le_mul hnum_le hlog_diff (by linarith) hlogD.le
    calc
      Real.log (D / p) * (Real.log (⌈D ^ s⌉₊ : ℝ) - s * Real.log D) /
          (s * Real.log D * Real.log (⌈D ^ s⌉₊ : ℝ))
          ≤ (Real.log D * (1 / D ^ (1 / 6 : ℝ))) / ((1 / 72 : ℝ) * Real.log D) := by
            refine div_le_div₀ (by positivity) hnum_ub (by positivity) hden
      _ = 72 / D ^ (1 / 6 : ℝ) := by field_simp [hlogD.ne']

lemma Fnorm_uniform_shift {η : ℝ} (hη : 0 < η) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∀ s p : ℝ, 1 / 6 ≤ s → s ≤ 1 / 2 → (x ^ deltaFinal) ^ s ≤ p → p < x ^ deltaFinal →
          102 / 100 ≤ (1 - Real.log p / Real.log (x ^ deltaFinal)) / s →
          (1 - Real.log p / Real.log (x ^ deltaFinal)) / s ≤ 5 →
          101 / 100 ≤ Real.log (x ^ deltaFinal / p) / Real.log (⌈(x ^ deltaFinal) ^ s⌉₊ : ℝ) ∧
          Real.log (x ^ deltaFinal / p) / Real.log (⌈(x ^ deltaFinal) ^ s⌉₊ : ℝ) ≤ 5 ∧
          Fnorm (Real.log (x ^ deltaFinal / p) / Real.log (⌈(x ^ deltaFinal) ^ s⌉₊ : ℝ)) ≤
            Fnorm ((1 - Real.log p / Real.log (x ^ deltaFinal)) / s) + η := by
  have huc : UniformContinuousOn Fnorm (Set.Icc (101 / 100 : ℝ) 5) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_Fnorm (by norm_num))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ_uc, hδ_uc, huc_spec⟩ := huc η hη
  set δ_use : ℝ := min δ_uc (1 / 100)
  have hδ_use : 0 < δ_use := lt_min hδ_uc (by norm_num)
  have hα : 0 < deltaFinal / 6 := by norm_num [deltaFinal, epsLin, ilDelta]
  obtain ⟨X₁, hX₁, hpow1⟩ := rpow_eventually_ge_final (deltaFinal / 6) (max 2 (144 / δ_use)) hα
  refine ⟨X₁, hX₁, fun x hx s p hs1 hs2 hp1 hp2 huid_lo huid_hi => ?_⟩
  set D : ℝ := x ^ deltaFinal
  have hx0 : 0 < x := by linarith
  have hD6 : max 2 (144 / δ_use) ≤ D ^ (1 / 6 : ℝ) := by
    dsimp [D]
    rw [← Real.rpow_mul hx0.le, show deltaFinal * (1 / 6 : ℝ) = deltaFinal / 6 by ring]
    exact hpow1 x hx
  have hD6_ge2 : 2 ≤ D ^ (1 / 6 : ℝ) := le_trans (le_max_left _ _) hD6
  have hD_ge2 : 2 ≤ D := by
    have hD1 : 1 < D :=
      Real.one_lt_rpow (by linarith) (by norm_num [deltaFinal, epsLin, ilDelta])
    exact le_trans hD6_ge2 (rpow_le_self_of_one_lt hD1 (by norm_num))
  have hDs_ge2 : 2 ≤ D ^ s :=
    le_trans hD6_ge2 (Real.rpow_le_rpow_of_exponent_le (by linarith) hs1)
  have ⟨hact_le, hdiff⟩ := arg_ceil_shift_bound hD_ge2 hs1 hs2 hDs_ge2 hp1 hp2
  have hdiff_lt : 72 / D ^ (1 / 6 : ℝ) < δ_use := by
    have h144 : 144 / δ_use ≤ D ^ (1 / 6 : ℝ) := le_trans (le_max_right _ _) hD6
    have hD6_pos : 0 < D ^ (1 / 6 : ℝ) := by linarith
    rw [div_lt_iff₀ hD6_pos]
    have h144' : 144 ≤ δ_use * D ^ (1 / 6 : ℝ) := by
      rwa [div_le_iff₀ hδ_use, mul_comm] at h144
    linarith
  have hdiff_lt100 : (1 - Real.log p / Real.log D) / s -
      Real.log (D / p) / Real.log (⌈D ^ s⌉₊ : ℝ) < 1 / 100 :=
    lt_of_le_of_lt hdiff (lt_of_lt_of_le hdiff_lt (min_le_right _ _))
  have hact_lo : 101 / 100 ≤ Real.log (D / p) / Real.log (⌈D ^ s⌉₊ : ℝ) := by linarith
  have hact_hi : Real.log (D / p) / Real.log (⌈D ^ s⌉₊ : ℝ) ≤ 5 := le_trans hact_le huid_hi
  refine ⟨hact_lo, hact_hi, ?_⟩
  have hdist : dist (Real.log (D / p) / Real.log (⌈D ^ s⌉₊ : ℝ))
      ((1 - Real.log p / Real.log D) / s) < δ_uc := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith [min_le_left δ_uc (1 / 100)]
  have hFdist := huc_spec
    (Real.log (D / p) / Real.log (⌈D ^ s⌉₊ : ℝ)) ⟨hact_lo, hact_hi⟩
    ((1 - Real.log p / Real.log D) / s) ⟨by linarith, huid_hi⟩ hdist
  rw [Real.dist_eq] at hFdist
  linarith [le_abs_self (Fnorm (Real.log (D / p) / Real.log (⌈D ^ s⌉₊ : ℝ)) -
    Fnorm ((1 - Real.log p / Real.log D) / s))]

lemma prime_filter_Icc_eq {N : ℕ} {D a b : ℝ} (hDbN : D ^ b ≤ (N : ℝ)) :
    (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ D ^ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ b) =
    (Finset.Icc 1 ⌊D ^ b⌋₊).filter (fun p : ℕ => p.Prime ∧ D ^ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ b) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, hp, ha, hb⟩
    exact ⟨⟨h1, Nat.le_floor hb⟩, hp, ha, hb⟩
  · rintro ⟨⟨h1, h2⟩, hp, ha, hb⟩
    exact ⟨⟨h1, le_trans h2 (Nat.floor_le_of_le hDbN)⟩, hp, ha, hb⟩

lemma prime_filter_Icc_lt_eq {N : ℕ} {D a b : ℝ} (hDbN : D ^ b ≤ (N : ℝ)) :
    (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ D ^ a ≤ (p : ℝ) ∧ (p : ℝ) < D ^ b) =
    (Finset.Icc 1 ⌊D ^ b⌋₊).filter (fun p : ℕ => p.Prime ∧ D ^ a ≤ (p : ℝ) ∧ (p : ℝ) < D ^ b) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, hp, ha, hb⟩
    exact ⟨⟨h1, Nat.le_floor hb.le⟩, hp, ha, hb⟩
  · rintro ⟨⟨h1, h2⟩, hp, ha, hb⟩
    exact ⟨⟨h1, le_trans h2 (Nat.floor_le_of_le hDbN)⟩, hp, ha, hb⟩

private lemma siftSum_antitone_z {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (Nmax p : ℕ) :
    Antitone (fun z : ℕ => siftSum f Nmax p z) := by
  intro z₁ z₂ hle
  unfold siftSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => hf _)
  intro m hm
  rw [Finset.mem_filter] at hm ⊢
  refine ⟨hm.1, hm.2.1, ?_⟩
  have hdvd : primorial z₁ ∣ primorial z₂ := by
    unfold primorial
    refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
    intro q hq
    rw [Finset.mem_filter, Finset.mem_range] at hq ⊢
    exact ⟨lt_of_lt_of_le hq.1 hle, hq.2⟩
  exact hm.2.2.coprime_dvd_right hdvd

lemma labordeTerm2_integrable {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (Nmax : ℕ)
    {D : ℝ} (hD : 1 < D) (b : ℝ) :
    IntervalIntegrable (fun s : ℝ =>
      ∑ p ∈ (Finset.Icc 1 Nmax).filter
        (fun p : ℕ => p.Prime ∧ D ^ s ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((b + 1) / 6 - s)),
        siftSum f Nmax p ⌈D ^ s⌉₊) volume (1 / 6 : ℝ) ((b + 1) / 12) := by
  have heq : (fun s : ℝ =>
      ∑ p ∈ (Finset.Icc 1 Nmax).filter
        (fun p : ℕ => p.Prime ∧ D ^ s ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((b + 1) / 6 - s)),
        siftSum f Nmax p ⌈D ^ s⌉₊) =
      fun s => ∑ p ∈ Finset.Icc 1 Nmax,
        if p.Prime ∧ D ^ s ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((b + 1) / 6 - s) then
          siftSum f Nmax p ⌈D ^ s⌉₊ else 0 := by
    ext s; exact Finset.sum_filter _ _
  rw [heq]
  have hsum_int : IntervalIntegrable (∑ p ∈ Finset.Icc 1 Nmax, fun s : ℝ =>
      if p.Prime ∧ D ^ s ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((b + 1) / 6 - s) then
        siftSum f Nmax p ⌈D ^ s⌉₊ else 0) volume (1 / 6 : ℝ) ((b + 1) / 12) := by
    refine IntervalIntegrable.sum (Finset.Icc 1 Nmax) fun p _ => ?_
    have hanti : Antitone (fun s : ℝ =>
        if p.Prime ∧ D ^ s ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((b + 1) / 6 - s) then
          siftSum f Nmax p ⌈D ^ s⌉₊ else 0) := by
      intro s₁ s₂ hs
      have hmon1 : D ^ s₁ ≤ D ^ s₂ := Real.rpow_le_rpow_of_exponent_le hD.le hs
      have hmon2 : D ^ ((b + 1) / 6 - s₂) ≤ D ^ ((b + 1) / 6 - s₁) :=
        Real.rpow_le_rpow_of_exponent_le hD.le (by linarith)
      dsimp only
      split_ifs with h2 h1
      · exact siftSum_antitone_z hf Nmax p (Nat.ceil_mono hmon1)
      · exfalso; exact h1 ⟨h2.1, le_trans hmon1 h2.2.1, le_trans h2.2.2 hmon2⟩
      · unfold siftSum; exact Finset.sum_nonneg fun m _ => hf _
      · exact le_rfl
    exact hanti.intervalIntegrable
  exact hsum_int.congr_ae (Filter.Eventually.of_forall fun s => by simp [Finset.sum_apply])

private lemma profilePrimitive_monotone :
    MonotoneOn Dyadic2k.RI.profilePrimitive (Set.Ici (0 : ℝ)) := by
  intro a ha b hb hab
  unfold Dyadic2k.RI.profilePrimitive
  have hcont : ContinuousOn Dyadic2k.RI.profileDensity (Set.Icc 0 b) := by
    unfold Dyadic2k.RI.profileDensity
    have hc1 : Continuous (fun u : ℝ => (1 : ℝ) + u) := continuous_const.add continuous_id
    have hc2 : Continuous (fun u : ℝ => (2 : ℝ) + u) := continuous_const.add continuous_id
    refine ContinuousOn.div ?_ hc2.continuousOn ?_
    · exact hc1.continuousOn.log fun u hu => by
        have h0 : 0 ≤ u := hu.1
        linarith
    · intro u hu
      change (2 : ℝ) + u ≠ 0
      have h0 : 0 ≤ u := hu.1
      linarith
  have hint1 : IntervalIntegrable Dyadic2k.RI.profileDensity volume 0 a :=
    (hcont.mono (Set.Icc_subset_Icc_right hab)).intervalIntegrable_of_Icc ha
  have hint2 : IntervalIntegrable Dyadic2k.RI.profileDensity volume a b :=
    (hcont.mono (Set.Icc_subset_Icc_left ha)).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hnn : 0 ≤ ∫ u in a..b, Dyadic2k.RI.profileDensity u := by
    refine intervalIntegral.integral_nonneg hab fun u hu => ?_
    unfold Dyadic2k.RI.profileDensity
    have hu0 : 0 ≤ u := le_trans ha hu.1
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  linarith

lemma idealI2_integrand_integrable {b : ℝ} (hb3 : 3 ≤ b) (hb5 : b < 5) :
    IntervalIntegrable (fun s : ℝ =>
      (∫ t in s..((b + 1) / 6 - s), Fnorm ((1 - t) / s) / t) / s)
      volume (1 / 6 : ℝ) ((b + 1) / 12) := by
  set B1 : ℝ := (b + 1) / 6
  have hB1_hi : B1 < 1 := by dsimp [B1]; linarith
  have hle : (1 / 6 : ℝ) ≤ (b + 1) / 12 := by linarith
  have hanti : AntitoneOn (fun s : ℝ =>
      (∫ t in s..((b + 1) / 6 - s), Fnorm ((1 - t) / s) / t) / s)
      (Set.Icc (1 / 6 : ℝ) ((b + 1) / 12)) := by
    intro s₁ hs₁ s₂ hs₂ hs
    have hs1_pos : 0 < s₁ := by linarith [hs₁.1]
    have hrew : ∀ s ∈ Set.Icc (1 / 6 : ℝ) ((b + 1) / 12),
        (∫ t in s..(B1 - s), Fnorm ((1 - t) / s) / t) / s =
        ∫ t in s..(B1 - s),
          (2 + 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3))) / (t * (1 - t)) := by
      intro s hsm
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by dsimp [B1]; linarith [hsm.2])] at ht
      have hs0 : s ≠ 0 := by linarith [hsm.1]
      have ht0 : t ≠ 0 := by linarith [ht.1, hsm.1]
      have ht1 : 1 - t ≠ 0 := by linarith [ht.2, hsm.1, hB1_hi]
      rw [Fnorm_eq_split]
      field_simp [hs0, ht0, ht1]
    change (∫ t in s₂..(B1 - s₂), Fnorm ((1 - t) / s₂) / t) / s₂ ≤
      (∫ t in s₁..(B1 - s₁), Fnorm ((1 - t) / s₁) / t) / s₁
    rw [hrew s₁ hs₁, hrew s₂ hs₂]
    have hcont_g : ∀ s ∈ Set.Icc (1 / 6 : ℝ) ((b + 1) / 12),
        ContinuousOn (fun t : ℝ =>
          (2 + 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3))) / (t * (1 - t)))
          (Set.Icc s₁ (B1 - s₁)) := by
      intro s hsm
      have hcomp : Continuous (fun t : ℝ =>
          Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3))) :=
        continuous_profilePrimitive_max.comp ((continuous_const.sub continuous_id).div_const s)
      refine (continuous_const.add (continuous_const.mul hcomp)).continuousOn.div
        (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn ?_
      intro t ht
      exact mul_ne_zero (by linarith [ht.1, hs₁.1]) (by linarith [ht.2, hs₁.1, hB1_hi])
    have hs2_mid : s₂ ≤ B1 - s₂ := by dsimp [B1]; linarith [hs₂.2]
    have hint1_left : IntervalIntegrable (fun t : ℝ =>
        (2 + 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s₁ - 3))) / (t * (1 - t)))
        volume s₁ s₂ :=
      ((hcont_g s₁ hs₁).mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hs
    have hint1_mid : IntervalIntegrable (fun t : ℝ =>
        (2 + 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s₁ - 3))) / (t * (1 - t)))
        volume s₂ (B1 - s₂) :=
      ((hcont_g s₁ hs₁).mono (Set.Icc_subset_Icc hs (by linarith))).intervalIntegrable_of_Icc hs2_mid
    have hint1_right : IntervalIntegrable (fun t : ℝ =>
        (2 + 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s₁ - 3))) / (t * (1 - t)))
        volume (B1 - s₂) (B1 - s₁) :=
      ((hcont_g s₁ hs₁).mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hint2_mid : IntervalIntegrable (fun t : ℝ =>
        (2 + 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s₂ - 3))) / (t * (1 - t)))
        volume s₂ (B1 - s₂) :=
      ((hcont_g s₂ hs₂).mono (Set.Icc_subset_Icc hs (by linarith))).intervalIntegrable_of_Icc hs2_mid
    have hnn_g1 : ∀ t ∈ Set.Icc s₁ (B1 - s₁),
        0 ≤ (2 + 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s₁ - 3))) / (t * (1 - t)) := by
      intro t ht
      have hpp : 0 ≤ Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s₁ - 3)) := by
        have h0 : Dyadic2k.RI.profilePrimitive 0 = 0 := by
          unfold Dyadic2k.RI.profilePrimitive; simp
        have hle0 : (0 : ℝ) ≤ max 0 ((1 - t) / s₁ - 3) := le_max_left _ _
        have hmono := profilePrimitive_monotone (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hle0) hle0
        linarith
      have hden : 0 < t * (1 - t) := mul_pos (by linarith [ht.1, hs₁.1]) (by linarith [ht.2, hs₁.1, hB1_hi])
      positivity
    have hmid : (∫ t in s₂..(B1 - s₂),
          (2 + 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s₂ - 3))) / (t * (1 - t))) ≤
        (∫ t in s₂..(B1 - s₂),
          (2 + 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s₁ - 3))) / (t * (1 - t))) := by
      refine intervalIntegral.integral_mono_on hs2_mid hint2_mid hint1_mid ?_
      intro t ht
      have hden : 0 < t * (1 - t) :=
        mul_pos (by linarith [ht.1, hs₂.1]) (by linarith [ht.2, hs₂.1, hB1_hi])
      refine div_le_div_of_nonneg_right ?_ hden.le
      have hdiv_le : (1 - t) / s₂ ≤ (1 - t) / s₁ :=
        div_le_div_of_nonneg_left (by linarith [ht.2, hs₂.1, hB1_hi]) hs1_pos hs
      have hmax : max (0 : ℝ) ((1 - t) / s₂ - 3) ≤ max (0 : ℝ) ((1 - t) / s₁ - 3) :=
        max_le_max_left 0 (by linarith)
      have hpp := profilePrimitive_monotone
        (Set.mem_Ici.mpr (le_max_left (0 : ℝ) ((1 - t) / s₂ - 3)))
        (Set.mem_Ici.mpr (le_max_left (0 : ℝ) ((1 - t) / s₁ - 3))) hmax
      linarith
    have hsplit : (∫ t in s₁..(B1 - s₁),
          (2 + 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s₁ - 3))) / (t * (1 - t))) =
        (∫ t in s₁..s₂,
          (2 + 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s₁ - 3))) / (t * (1 - t))) +
        (∫ t in s₂..(B1 - s₂),
          (2 + 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s₁ - 3))) / (t * (1 - t))) +
        (∫ t in (B1 - s₂)..(B1 - s₁),
          (2 + 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s₁ - 3))) / (t * (1 - t))) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hint1_left hint1_mid,
        intervalIntegral.integral_add_adjacent_intervals (hint1_left.trans hint1_mid) hint1_right]
    have hleft_nn : 0 ≤ ∫ t in s₁..s₂,
        (2 + 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s₁ - 3))) / (t * (1 - t)) :=
      intervalIntegral.integral_nonneg hs fun t ht =>
        hnn_g1 t ⟨ht.1, by linarith [ht.2]⟩
    have hright_nn : 0 ≤ ∫ t in (B1 - s₂)..(B1 - s₁),
        (2 + 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s₁ - 3))) / (t * (1 - t)) :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht =>
        hnn_g1 t ⟨by linarith [ht.1], ht.2⟩
    linarith
  rw [← Set.uIcc_of_le hle] at hanti
  exact hanti.intervalIntegrable

lemma sum_inv_prime_crude :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∀ S : Finset ℕ,
          (∀ p ∈ S, p.Prime ∧ (x ^ deltaFinal) ^ (1 / 6 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ^ deltaFinal) →
          ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ 3 := by
  obtain ⟨C_mert, _hC1, hmert⟩ := prime_reciprocal_interval_le
  have hα : 0 < deltaFinal / 6 := by norm_num [deltaFinal, epsLin, ilDelta]
  obtain ⟨X₁, hX₁, hpow1⟩ := rpow_eventually_ge_final (deltaFinal / 6) 2 hα
  let X₂ : ℝ := max X₁ (Real.exp (6 * C_mert / deltaFinal))
  refine ⟨X₂, le_trans hX₁ (le_max_left _ _), fun x hx S hS => ?_⟩
  set D : ℝ := x ^ deltaFinal
  have hx16 : 16 ≤ x := le_trans (le_trans hX₁ (le_max_left _ _)) hx
  have hx0 : 0 < x := by linarith
  have hD6 : 2 ≤ D ^ (1 / 6 : ℝ) := by
    dsimp [D]
    rw [← Real.rpow_mul hx0.le, show deltaFinal * (1 / 6 : ℝ) = deltaFinal / 6 by ring]
    exact hpow1 x (le_trans (le_max_left _ _) hx)
  have hD1 : 1 < D :=
    Real.one_lt_rpow (by linarith) (by norm_num [deltaFinal, epsLin, ilDelta])
  have hsub : S ⊆ (Finset.Icc 1 ⌊D ^ (1 : ℝ)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ D ^ (1 / 6 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ (1 : ℝ)) := by
    intro p hp
    obtain ⟨hpP, hlo, hhi⟩ := hS p hp
    rw [Real.rpow_one]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_lt.le, Nat.le_floor hhi⟩,
      hpP, hlo, hhi⟩
  have hsum_le : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ (Finset.Icc 1 ⌊D ^ (1 : ℝ)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ D ^ (1 / 6 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ (1 : ℝ)),
        (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hm := hmert hD1 (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num : (1 / 6 : ℝ) ≤ 1) hD6
  have hlogD_ge : 6 * C_mert ≤ Real.log D := by
    dsimp [D]; rw [Real.log_rpow hx0]
    have hlogx : 6 * C_mert / deltaFinal ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right X₁ _) hx)
      rwa [Real.log_exp] at this
    have hδ : 0 < deltaFinal := by norm_num [deltaFinal, epsLin, ilDelta]
    have := mul_le_mul_of_nonneg_left hlogx hδ.le
    rwa [mul_div_cancel₀ _ hδ.ne'] at this
  have herr : C_mert / ((1 / 6 : ℝ) * Real.log D) ≤ 1 := by
    rw [div_le_one (by have := Real.log_pos hD1; positivity)]
    linarith
  have hlog6 : Real.log ((1 : ℝ) / (1 / 6)) ≤ 2 := by
    have h6 : (1 : ℝ) / (1 / 6) = 6 := by norm_num
    rw [h6]
    have : Real.log 6 ≤ Real.log (Real.exp 2) := by
      refine Real.log_le_log (by norm_num) ?_
      have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    rwa [Real.log_exp] at this
  linarith

/-! ### 3. Common algebraic properties of `(x, y, D, yCut)` -/

lemma x_params_basic {x : ℝ} (hx16 : 16 ≤ x) :
    let y : ℝ := x ^ ((9 : ℝ) / 20)
    let D : ℝ := x ^ deltaFinal
    let yCut : ℝ := x ^ thetaFinal
    x ^ ((2 : ℝ) / 5) ≤ y ∧
    y ≤ x ^ ((1 : ℝ) / 2) ∧
    D = y ^ 2 * x ^ (-(5 : ℝ) / 14 - 3 * epsLin) ∧
    1 < D ∧
    Real.log D = deltaFinal * Real.log x ∧
    x ^ ((1 : ℝ) / 20) ≤ D ^ ((1 : ℝ) / 6) ∧
    yCut = y * x ^ (-2 * epsLin) ∧
    yCut = D ^ (thetaFinal / deltaFinal) ∧
    y / Real.log x ≤ (y / 2) * (6 / Real.log D) ∧
    D ≤ (⌊x⌋₊ : ℝ) := by
  intro y D yCut
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hD1 : 1 < D := Real.one_lt_rpow hx1 (by norm_num [deltaFinal, epsLin, ilDelta])
  have hlogD_eq : Real.log D = deltaFinal * Real.log x := Real.log_rpow hx0 _
  refine ⟨Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num), ?_, hD1, hlogD_eq, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [D, y]
    rw [← Real.rpow_natCast (x ^ ((9 : ℝ) / 20)) 2, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    congr 1; norm_num [deltaFinal, ilDelta]; ring
  · dsimp [D]
    rw [← Real.rpow_mul hx0.le, show deltaFinal * (1 / 6 : ℝ) = deltaFinal / 6 by ring]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num [deltaFinal, epsLin, ilDelta])
  · dsimp [yCut, y]; rw [← Real.rpow_add hx0]
    congr 1; norm_num [thetaFinal, epsSelb, epsLin, ilTheta]
  · dsimp [yCut, D]; rw [← Real.rpow_mul hx0.le,
      mul_div_cancel₀ _ (by norm_num [deltaFinal, epsLin, ilDelta])]
  · rw [hlogD_eq]
    have hδ0 : deltaFinal ≠ 0 := by norm_num [deltaFinal, epsLin, ilDelta]
    have hδ_le : deltaFinal ≤ 3 := by norm_num [deltaFinal, epsLin, ilDelta]
    have h1 : y / Real.log x = (y / 2) * (6 / (deltaFinal * Real.log x)) * (deltaFinal / 3) := by
      field_simp [hlogx.ne', hδ0]; ring
    rw [h1]
    have hpos : 0 < (y / 2) * (6 / (deltaFinal * Real.log x)) := by
      have : 0 < deltaFinal := by norm_num [deltaFinal, epsLin, ilDelta]
      positivity
    nlinarith
  · have h1 : D ≤ x ^ ((3 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num [deltaFinal, epsLin, ilDelta])
    have h2 : (2 : ℝ) ≤ x ^ ((2 : ℝ) / 5) := by
      have h16 : (2 : ℝ) ^ (5 : ℕ) ≤ (16 : ℝ) ^ (2 : ℕ) := by norm_num
      have h16' : (2 : ℝ) ^ (5 : ℝ) ≤ (16 : ℝ) ^ (2 : ℝ) := by exact_mod_cast h16
      have hpow := Real.rpow_le_rpow (by positivity) h16' (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hpow
      norm_num at hpow
      exact le_trans hpow (Real.rpow_le_rpow (by norm_num) hx16 (by norm_num))
    have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hx0 ((3 : ℝ) / 5)).le
    rw [← Real.rpow_add hx0] at hmul
    norm_num at hmul
    linarith [Nat.lt_floor_add_one x]

/-! ### 4. Standalone bounds on `S(A, D^{1/6})`, `labordeTerm1`, and `labordeTerm2` -/

theorem bound_main_lower (hBil : BilinearRemProp) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        let y : ℝ := x ^ ((9 : ℝ) / 20)
        let D : ℝ := x ^ deltaFinal
        ((y / 2) * (6 / Real.log D)) * (fnorm 6 - 1 / 100000) ≤
          siftSum (fWeight rFinal x y) ⌊x⌋₊ 1 ⌈D ^ ((1 : ℝ) / 6)⌉₊ := by
  let η : ℝ := (1 / 100000) / Real.exp (-Real.eulerMascheroniConstant)
  have hη : 0 < η := div_pos (by norm_num) (Real.exp_pos _)
  obtain ⟨X₀, hX₀, hS⟩ := siftSum_one_lower hBil epsLin η
    (by norm_num [epsLin]) (by norm_num [epsLin]) hη
  refine ⟨X₀, hX₀, fun x hx => ?_⟩
  intro y D
  have hbas := x_params_basic (le_trans hX₀ hx)
  have hD1 : 1 < D := hbas.2.2.2.1
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have h := hS x y D hx hbas.1 hbas.2.1 hbas.2.2.1
  have hlog6 : Real.log (D ^ ((1 : ℝ) / 6)) = Real.log D / 6 := by
    rw [Real.log_rpow (by linarith)]; ring
  have hfac : Real.exp (-Real.eulerMascheroniConstant) *
      (suzukiContinuousLowerFactor 6 - η) = fnorm 6 - 1 / 100000 := by
    rw [mul_sub, exp_neg_gamma_mul_suzukiLower (by norm_num) (by norm_num)]
    dsimp [η]; rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hrew : ((y / 2) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log (D ^ ((1 : ℝ) / 6)))) *
      (suzukiContinuousLowerFactor 6 - η) =
      ((y / 2) * (6 / Real.log D)) * (fnorm 6 - 1 / 100000) := by
    rw [← hfac, hlog6]; field_simp [hlogD.ne']
  rwa [hrew] at h

theorem bound_term1 (hBil : BilinearRemProp) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        let y : ℝ := x ^ ((9 : ℝ) / 20)
        let D : ℝ := x ^ deltaFinal
        labordeTerm1 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal ≤
          ((y / 2) * (6 / Real.log D)) * (idealI1 bFinal cFinal + 1 / 10000) := by
  let η : ℝ := min (1 / 500000) ((1 / 500000) / Real.exp (-Real.eulerMascheroniConstant))
  have hη : 0 < η := lt_min (by norm_num) (div_pos (by norm_num) (Real.exp_pos _))
  have hη_le : η ≤ 1 / 500000 := min_le_left _ _
  have hη_exp : Real.exp (-Real.eulerMascheroniConstant) * η ≤ 1 / 500000 := by
    have hmr : η ≤ (1 / 500000) / Real.exp (-Real.eulerMascheroniConstant) :=
      min_le_right (1 / 500000 : ℝ) _
    have hexp_pos : 0 < Real.exp (-Real.eulerMascheroniConstant) :=
      Real.exp_pos (-Real.eulerMascheroniConstant)
    have hmul := mul_le_mul_of_nonneg_left hmr hexp_pos.le
    rwa [mul_div_cancel₀ _ hexp_pos.ne'] at hmul
  obtain ⟨X_hi, hX_hi, hS_hi⟩ := siftSum_weighted_upper hBil epsLin η
    (by norm_num [epsLin]) (by norm_num [epsLin]) hη
  obtain ⟨X_fn, hX_fn, hFn⟩ := Fnorm_uniform_shift (η := 1 / 500000) (by norm_num)
  obtain ⟨X_pr, hX_pr, hPr⟩ := sum_inv_prime_crude
  obtain ⟨D_m, _hD_m, hMert1⟩ := prime_sum_continuous_upper_lt
    (α := 1 / 6) (β := bFinal / 6) (η := 1 / 100000)
    (by norm_num) (by norm_num [bFinal, ilB]) (by norm_num)
    (g := fun t => Fnorm (6 - 6 * t))
    (by
      refine (continuousOn_Fnorm (a := 6 - bFinal) (b := 5) (by norm_num [bFinal, ilB])).comp
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn ?_
      intro t ht; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht => Fnorm_nonneg (by
      have hb6 : bFinal < 6 := by norm_num [bFinal, ilB]
      linarith [ht.2]))
  obtain ⟨X_D, hX_D, hpow_D⟩ := rpow_eventually_ge_final deltaFinal (max 16 D_m)
    (by norm_num [deltaFinal, epsLin, ilDelta])
  obtain ⟨X_z, hX_z, hpow_z⟩ := rpow_eventually_ge_final (deltaFinal / 6) 2
    (by norm_num [deltaFinal, epsLin, ilDelta])
  let X₀ : ℝ := max (max X_hi X_fn) (max X_pr (max X_D X_z))
  have hX₀ : 16 ≤ X₀ := le_trans hX_hi (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨X₀, hX₀, fun x hx => ?_⟩
  intro y D
  have hbas := x_params_basic (le_trans hX₀ hx)
  have hx0 : 0 < x := by linarith [le_trans hX₀ hx]
  have hD1 : 1 < D := hbas.2.2.2.1
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hD6_ge2 : 2 ≤ D ^ ((1 : ℝ) / 6) := by
    dsimp [D]; rw [← Real.rpow_mul hx0.le, show deltaFinal * (1 / 6 : ℝ) = deltaFinal / 6 by ring]
    exact hpow_z x (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx)
  set scale : ℝ := (y / 2) * (6 / Real.log D)
  have hscale_pos : 0 < scale := by positivity
  unfold labordeTerm1
  set S1 := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun p : ℕ => p.Prime ∧ D ^ ((1 : ℝ) / 6) ≤ (p : ℝ) ∧ (p : ℝ) < D ^ (bFinal / 6))
  have hcb_pos : 0 < cFinal - bFinal := by norm_num [cFinal, bFinal, deltaFinal, epsLin, ilDelta, ilB]
  have hcb_le1 : cFinal - bFinal ≤ 1 := by norm_num [cFinal, bFinal, deltaFinal, epsLin, ilDelta, ilB]
  have hXhi : X_hi ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hXfn : X_fn ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hXpr : X_pr ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hmem_fn : ∀ p ∈ S1,
      101 / 100 ≤ Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ) ∧
      Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ) ≤ 5 ∧
      Fnorm (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) ≤
        Fnorm (6 - 6 * (Real.log (p : ℝ) / Real.log D)) + 1 / 500000 := by
    intro p hp
    obtain ⟨_, hpP, hplo, hphi⟩ := Finset.mem_filter.mp hp
    have hp_ltD : (p : ℝ) < D :=
      lt_of_lt_of_le hphi (rpow_le_self_of_one_lt hD1 (by norm_num [bFinal, ilB]))
    have hlp_hi : Real.log (p : ℝ) / Real.log D ≤ bFinal / 6 := by
      rw [div_le_iff₀ hlogD]
      have := Real.log_le_log (by exact_mod_cast hpP.pos) hphi.le
      rwa [Real.log_rpow (by linarith)] at this
    have hlp_lo : 1 / 6 ≤ Real.log (p : ℝ) / Real.log D := by
      rw [le_div_iff₀ hlogD]
      have := Real.log_le_log (by positivity) hplo
      rwa [Real.log_rpow (by linarith)] at this
    have h6mb : 102 / 100 < 6 - bFinal := by norm_num [bFinal, ilB]
    have hres := hFn x hXfn (1 / 6) (p : ℝ) le_rfl (by norm_num) hplo hp_ltD
      (by linarith) (by linarith)
    have harg : (1 - Real.log (p : ℝ) / Real.log D) / (1 / 6 : ℝ) =
        6 - 6 * (Real.log (p : ℝ) / Real.log D) := by ring
    rwa [harg] at hres
  have h1 : ∑ p ∈ S1, (cFinal - bFinal) *
        siftSum (fWeight rFinal x y) ⌊x⌋₊ p ⌈D ^ ((1 : ℝ) / 6)⌉₊ ≤
      (∑ p ∈ S1, (cFinal - bFinal) * (((y / 2) / (p : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) + η))) +
      η * 1 * (y / Real.log x) := by
    refine hS_hi x y D hXhi hbas.1 hbas.2.1 hbas.2.2.1 S1
      (fun _ => cFinal - bFinal) (fun _ => ⌈D ^ ((1 : ℝ) / 6)⌉₊) 1 (by norm_num) ?_
    intro p hp
    obtain ⟨_, hpP, hplo, hphi⟩ := Finset.mem_filter.mp hp
    have hfn := hmem_fn p hp
    have hp_yCut : (p : ℝ) ≤ y * x ^ (-2 * epsLin) := by
      rw [← hbas.2.2.2.2.2.2.1, hbas.2.2.2.2.2.2.2.1]
      exact le_trans hphi.le (Real.rpow_le_rpow_of_exponent_le hD1.le
        (by norm_num [bFinal, thetaFinal, deltaFinal, epsSelb, epsLin, ilB, ilTheta, ilDelta]))
    exact ⟨hpP, hp_yCut, hcb_pos.le, hcb_le1,
      by exact_mod_cast le_trans hD6_ge2 (Nat.le_ceil _),
      Nat.ceil_le.mpr hplo,
      le_trans hbas.2.2.2.2.2.1 (Nat.le_ceil _), hfn.1, hfn.2.1⟩
  rw [← Finset.mul_sum] at h1
  have hlog_ge : (1 / 6 : ℝ) * Real.log D ≤ Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ) :=
    (log_ceil_rpow_diff hD1 le_rfl hD6_ge2).1
  have hinv_le : 1 / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ) ≤ 6 / Real.log D := by
    rw [show (6 : ℝ) / Real.log D = 1 / ((1 / 6 : ℝ) * Real.log D) by field_simp [hlogD.ne']]
    exact one_div_le_one_div_of_le (by positivity) hlog_ge
  have h2 : ∑ p ∈ S1, (cFinal - bFinal) * (((y / 2) / (p : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) + η)) ≤
      scale * ((cFinal - bFinal) * ((∑ p ∈ S1, Fnorm (6 - 6 * (Real.log (p : ℝ) / Real.log D)) / (p : ℝ)) +
        (2 / 500000) * ∑ p ∈ S1, (1 : ℝ) / (p : ℝ))) := by
    have hrhs : scale * ((cFinal - bFinal) *
        ((∑ p ∈ S1, Fnorm (6 - 6 * (Real.log (p : ℝ) / Real.log D)) / (p : ℝ)) +
         (2 / 500000) * ∑ p ∈ S1, (1 : ℝ) / (p : ℝ))) =
        ∑ p ∈ S1, (cFinal - bFinal) * ((y / 2) / (p : ℝ)) * (6 / Real.log D) *
          (Fnorm (6 - 6 * (Real.log (p : ℝ) / Real.log D)) + 2 / 500000) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by dsimp [scale]; ring
    rw [hrhs]
    refine Finset.sum_le_sum fun p hp => ?_
    have hfn := hmem_fn p hp
    have hprod_le : Real.exp (-Real.eulerMascheroniConstant) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) + η) ≤
        Fnorm (6 - 6 * (Real.log (p : ℝ) / Real.log D)) + 2 / 500000 := by
      rw [mul_add, exp_neg_gamma_mul_suzukiUpper (by linarith [hfn.1]) hfn.2.1]
      linarith [hfn.2.2, hη_exp]
    have hnn : 0 ≤ Real.exp (-Real.eulerMascheroniConstant) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) + η) := by
      rw [mul_add, exp_neg_gamma_mul_suzukiUpper (by linarith [hfn.1]) hfn.2.1]
      have hFn0 := Fnorm_nonneg (s := Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ))
        (by linarith [hfn.1])
      have hexp0 := Real.exp_pos (-Real.eulerMascheroniConstant)
      positivity
    have hrew_l : (cFinal - bFinal) * (((y / 2) / (p : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) + η)) =
        (cFinal - bFinal) * ((y / 2) / (p : ℝ)) * (1 / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) *
          (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) + η)) := by
      ring
    rw [hrew_l]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by positivity)) hprod_le hnn (by positivity)
  have hS1_eq : S1 = (Finset.Icc 1 ⌊D ^ (bFinal / 6)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ D ^ ((1 : ℝ) / 6) ≤ (p : ℝ) ∧ (p : ℝ) < D ^ (bFinal / 6)) :=
    prime_filter_Icc_lt_eq (le_trans (rpow_le_self_of_one_lt hD1 (by norm_num [bFinal, ilB]))
      hbas.2.2.2.2.2.2.2.2.2)
  have hm1 : ∑ p ∈ S1, Fnorm (6 - 6 * (Real.log (p : ℝ) / Real.log D)) / (p : ℝ) ≤
      idealJ1 bFinal + 1 / 100000 := by
    rw [hS1_eq]
    exact hMert1 D (le_trans (le_max_right 16 D_m)
      (hpow_D x (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx)))
  have hpr1 : ∑ p ∈ S1, (1 : ℝ) / (p : ℝ) ≤ 3 := by
    refine hPr x hXpr S1 fun p hp => ?_
    obtain ⟨_, hpP, hlo, hhi⟩ := Finset.mem_filter.mp hp
    exact ⟨hpP, hlo, le_trans hhi.le (rpow_le_self_of_one_lt hD1 (by norm_num [bFinal, ilB]))⟩
  unfold idealI1
  have hyx : y / Real.log x ≤ scale := hbas.2.2.2.2.2.2.2.2.1
  have hsub1 : (cFinal - bFinal) * ((∑ p ∈ S1, Fnorm (6 - 6 * (Real.log (p : ℝ) / Real.log D)) / (p : ℝ)) +
      (2 / 500000) * ∑ p ∈ S1, (1 : ℝ) / (p : ℝ)) ≤
      (cFinal - bFinal) * idealJ1 bFinal + 1 / 40000 := by
    have hA : (∑ p ∈ S1, Fnorm (6 - 6 * (Real.log (p : ℝ) / Real.log D)) / (p : ℝ)) +
        (2 / 500000) * ∑ p ∈ S1, (1 : ℝ) / (p : ℝ) ≤ idealJ1 bFinal + 1 / 40000 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hA hcb_pos.le, hcb_le1]
  have hmul_s := mul_le_mul_of_nonneg_left hsub1 hscale_pos.le
  have hy_pos_log : 0 ≤ y / Real.log x := by have := Real.log_pos (by linarith : (1 : ℝ) < x); positivity
  have htail_err : η * 1 * (y / Real.log x) ≤ (1 / 500000) * scale := by
    have hA := mul_le_mul_of_nonneg_right hη_le hy_pos_log
    nlinarith [hyx]
  linarith [h1, h2, hmul_s, htail_err, hscale_pos]

theorem bound_term2 (hBil : BilinearRemProp) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        let y : ℝ := x ^ ((9 : ℝ) / 20)
        let D : ℝ := x ^ deltaFinal
        labordeTerm2 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal ≤
          ((y / 2) * (6 / Real.log D)) * (idealI2 bFinal + 1 / 10000) := by
  let η : ℝ := min (1 / 500000) ((1 / 500000) / Real.exp (-Real.eulerMascheroniConstant))
  have hη : 0 < η := lt_min (by norm_num) (div_pos (by norm_num) (Real.exp_pos _))
  have hη_le : η ≤ 1 / 500000 := min_le_left _ _
  have hη_exp : Real.exp (-Real.eulerMascheroniConstant) * η ≤ 1 / 500000 := by
    have hmr : η ≤ (1 / 500000) / Real.exp (-Real.eulerMascheroniConstant) :=
      min_le_right (1 / 500000 : ℝ) _
    have hexp_pos : 0 < Real.exp (-Real.eulerMascheroniConstant) :=
      Real.exp_pos (-Real.eulerMascheroniConstant)
    have hmul := mul_le_mul_of_nonneg_left hmr hexp_pos.le
    rwa [mul_div_cancel₀ _ hexp_pos.ne'] at hmul
  obtain ⟨X_hi, hX_hi, hS_hi⟩ := siftSum_weighted_upper hBil epsLin η
    (by norm_num [epsLin]) (by norm_num [epsLin]) hη
  obtain ⟨X_fn, hX_fn, hFn⟩ := Fnorm_uniform_shift (η := 1 / 500000) (by norm_num)
  obtain ⟨X_pr, hX_pr, hPr⟩ := sum_inv_prime_crude
  obtain ⟨D_m, _hD_m, hMert2⟩ := prime_sum_idealI2_inner_uniform
    (b := bFinal) (η := 1 / 100000) (by norm_num [bFinal, ilB]) (by norm_num [bFinal, ilB])
    (by norm_num)
  obtain ⟨X_D, hX_D, hpow_D⟩ := rpow_eventually_ge_final deltaFinal (max 16 D_m)
    (by norm_num [deltaFinal, epsLin, ilDelta])
  obtain ⟨X_z, hX_z, hpow_z⟩ := rpow_eventually_ge_final (deltaFinal / 6) 2
    (by norm_num [deltaFinal, epsLin, ilDelta])
  let X₀ : ℝ := max (max X_hi X_fn) (max X_pr (max X_D X_z))
  have hX₀ : 16 ≤ X₀ := le_trans hX_hi (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨X₀, hX₀, fun x hx => ?_⟩
  intro y D
  have hbas := x_params_basic (le_trans hX₀ hx)
  have hx0 : 0 < x := by linarith [le_trans hX₀ hx]
  have hx1 : 1 < x := by linarith [le_trans hX₀ hx]
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hD1 : 1 < D := hbas.2.2.2.1
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hD6_ge2 : 2 ≤ D ^ ((1 : ℝ) / 6) := by
    dsimp [D]; rw [← Real.rpow_mul hx0.le, show deltaFinal * (1 / 6 : ℝ) = deltaFinal / 6 by ring]
    exact hpow_z x (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx)
  have hXhi : X_hi ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hXfn : X_fn ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hXpr : X_pr ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hD_ge_m : D_m ≤ D := le_trans (le_max_right 16 D_m)
    (hpow_D x (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx))
  set scale : ℝ := (y / 2) * (6 / Real.log D)
  have hscale_pos : 0 < scale := by positivity
  unfold labordeTerm2
  have hf0 : ∀ t, 0 ≤ fWeight rFinal x y t := (fWeight_props rFinal_ge_one hy_pos).1
  have hle_ab : (1 / 6 : ℝ) ≤ (bFinal + 1) / (2 * 6) := by norm_num [bFinal, ilB]
  have hpt : ∀ s ∈ Set.Icc (1 / 6 : ℝ) ((bFinal + 1) / (2 * 6)),
      (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ D ^ s ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((bFinal + 1) / 6 - s)),
        siftSum (fWeight rFinal x y) ⌊x⌋₊ p ⌈D ^ s⌉₊) ≤
      ((y / 2) / Real.log D) *
        ((∫ t in s..((bFinal + 1) / 6 - s), Fnorm ((1 - t) / s) / t) / s + 1 / 4000) := by
    intro s hs
    have hs1 : 1 / 6 ≤ s := hs.1
    have hs2 : s ≤ 1 / 2 := by
      have : (bFinal + 1) / (2 * 6) ≤ 1 / 2 := by norm_num [bFinal, ilB]
      linarith [hs.2]
    have hs0 : 0 < s := by linarith
    set S2 := (Finset.Icc 1 ⌊x⌋₊).filter
      (fun p : ℕ => p.Prime ∧ D ^ s ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((bFinal + 1) / 6 - s))
    have hDs_ge2 : 2 ≤ D ^ s :=
      le_trans hD6_ge2 (Real.rpow_le_rpow_of_exponent_le hD1.le hs1)
    have hmem_fn : ∀ p ∈ S2,
        101 / 100 ≤ Real.log (D / (p : ℝ)) / Real.log (⌈D ^ s⌉₊ : ℝ) ∧
        Real.log (D / (p : ℝ)) / Real.log (⌈D ^ s⌉₊ : ℝ) ≤ 5 ∧
        Fnorm (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ s⌉₊ : ℝ)) ≤
          Fnorm ((1 - Real.log (p : ℝ) / Real.log D) / s) + 1 / 500000 := by
      intro p hp
      obtain ⟨_, hpP, hplo, hphi⟩ := Finset.mem_filter.mp hp
      have hp_ltD : (p : ℝ) < D := lt_of_le_of_lt hphi
        (rpow_lt_self_of_one_lt hD1 (by
          have : bFinal < 5 := by norm_num [bFinal, ilB]
          linarith))
      have hlp_hi : Real.log (p : ℝ) / Real.log D ≤ (bFinal + 1) / 6 - s := by
        rw [div_le_iff₀ hlogD]
        have := Real.log_le_log (by exact_mod_cast hpP.pos) hphi
        rwa [Real.log_rpow (by linarith)] at this
      have hlp_lo : s ≤ Real.log (p : ℝ) / Real.log D := by
        rw [le_div_iff₀ hlogD]
        have := Real.log_le_log (by positivity) hplo
        rwa [Real.log_rpow (by linarith)] at this
      have huid_lo : 102 / 100 ≤ (1 - Real.log (p : ℝ) / Real.log D) / s := by
        have hstep1 : (5 - bFinal) / (6 * s) + 1 ≤ (1 - Real.log (p : ℝ) / Real.log D) / s := by
          rw [show (5 - bFinal) / (6 * s) + 1 = (1 - ((bFinal + 1) / 6 - s)) / s by
            field_simp [hs0.ne']; ring]
          exact div_le_div_of_nonneg_right (by linarith) hs0.le
        have hstep2 : 2 * (5 - bFinal) / (bFinal + 1) + 1 ≤ (5 - bFinal) / (6 * s) + 1 := by
          have h5mb : 0 ≤ 5 - bFinal := by norm_num [bFinal, ilB]
          have h6s : 6 * s ≤ (bFinal + 1) / 2 := by linarith [hs.2]
          have hdiv := div_le_div_of_nonneg_left h5mb (by positivity : 0 < 6 * s) h6s
          rw [show (5 - bFinal) / ((bFinal + 1) / 2) = 2 * (5 - bFinal) / (bFinal + 1) by
            norm_num [bFinal, ilB]] at hdiv
          linarith
        have h102 : 102 / 100 < 2 * (5 - bFinal) / (bFinal + 1) + 1 := by norm_num [bFinal, ilB]
        linarith
      have huid_hi : (1 - Real.log (p : ℝ) / Real.log D) / s ≤ 5 := by
        rw [div_le_iff₀ hs0]; linarith
      exact hFn x hXfn s (p : ℝ) hs1 hs2 hplo hp_ltD huid_lo huid_hi
    have h1 : ∑ p ∈ S2, (1 : ℝ) * siftSum (fWeight rFinal x y) ⌊x⌋₊ p ⌈D ^ s⌉₊ ≤
        (∑ p ∈ S2, (1 : ℝ) * (((y / 2) / (p : ℝ)) *
          (Real.exp (-Real.eulerMascheroniConstant) / Real.log (⌈D ^ s⌉₊ : ℝ)) *
          (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ s⌉₊ : ℝ)) + η))) +
        η * 1 * (y / Real.log x) := by
      refine hS_hi x y D hXhi hbas.1 hbas.2.1 hbas.2.2.1 S2 (fun _ => 1) (fun _ => ⌈D ^ s⌉₊) 1
        (by norm_num) ?_
      intro p hp
      obtain ⟨_, hpP, hplo, hphi⟩ := Finset.mem_filter.mp hp
      have hfn := hmem_fn p hp
      have hp_yCut : (p : ℝ) ≤ y * x ^ (-2 * epsLin) := by
        rw [← hbas.2.2.2.2.2.2.1, hbas.2.2.2.2.2.2.2.1]
        have hexp : (bFinal + 1) / 6 - s ≤ thetaFinal / deltaFinal := by
          have : bFinal / 6 < thetaFinal / deltaFinal := by
            norm_num [bFinal, thetaFinal, deltaFinal, epsSelb, epsLin, ilB, ilTheta, ilDelta]
          linarith
        exact le_trans hphi (Real.rpow_le_rpow_of_exponent_le hD1.le hexp)
      exact ⟨hpP, hp_yCut, by norm_num, le_rfl,
        by exact_mod_cast le_trans hDs_ge2 (Nat.le_ceil _),
        Nat.ceil_le.mpr hplo,
        le_trans hbas.2.2.2.2.2.1
          (le_trans (Real.rpow_le_rpow_of_exponent_le hD1.le hs1) (Nat.le_ceil _)),
        hfn.1, hfn.2.1⟩
    simp only [one_mul] at h1
    have hlog_ge : s * Real.log D ≤ Real.log (⌈D ^ s⌉₊ : ℝ) :=
      (log_ceil_rpow_diff hD1 hs1 hDs_ge2).1
    have hinv_le : 1 / Real.log (⌈D ^ s⌉₊ : ℝ) ≤ 1 / (s * Real.log D) :=
      one_div_le_one_div_of_le (by positivity) hlog_ge
    have h2 : ∑ p ∈ S2, (((y / 2) / (p : ℝ)) *
          (Real.exp (-Real.eulerMascheroniConstant) / Real.log (⌈D ^ s⌉₊ : ℝ)) *
          (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ s⌉₊ : ℝ)) + η)) ≤
        ((y / 2) / (s * Real.log D)) *
          ((∑ p ∈ S2, Fnorm ((1 - Real.log (p : ℝ) / Real.log D) / s) / (p : ℝ)) +
           (2 / 500000) * ∑ p ∈ S2, (1 : ℝ) / (p : ℝ)) := by
      have hrhs : ((y / 2) / (s * Real.log D)) *
          ((∑ p ∈ S2, Fnorm ((1 - Real.log (p : ℝ) / Real.log D) / s) / (p : ℝ)) +
           (2 / 500000) * ∑ p ∈ S2, (1 : ℝ) / (p : ℝ)) =
          ∑ p ∈ S2, ((y / 2) / (p : ℝ)) * (1 / (s * Real.log D)) *
            (Fnorm ((1 - Real.log (p : ℝ) / Real.log D) / s) + 2 / 500000) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hrhs]
      refine Finset.sum_le_sum fun p hp => ?_
      have hfn := hmem_fn p hp
      have hprod_le : Real.exp (-Real.eulerMascheroniConstant) *
          (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ s⌉₊ : ℝ)) + η) ≤
          Fnorm ((1 - Real.log (p : ℝ) / Real.log D) / s) + 2 / 500000 := by
        rw [mul_add, exp_neg_gamma_mul_suzukiUpper (by linarith [hfn.1]) hfn.2.1]
        linarith [hfn.2.2, hη_exp]
      have hnn : 0 ≤ Real.exp (-Real.eulerMascheroniConstant) *
          (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ s⌉₊ : ℝ)) + η) := by
        rw [mul_add, exp_neg_gamma_mul_suzukiUpper (by linarith [hfn.1]) hfn.2.1]
        have hFn0 := Fnorm_nonneg (s := Real.log (D / (p : ℝ)) / Real.log (⌈D ^ s⌉₊ : ℝ))
          (by linarith [hfn.1])
        have hexp0 := Real.exp_pos (-Real.eulerMascheroniConstant)
        positivity
      have hrew_l : ((y / 2) / (p : ℝ)) *
          (Real.exp (-Real.eulerMascheroniConstant) / Real.log (⌈D ^ s⌉₊ : ℝ)) *
          (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ s⌉₊ : ℝ)) + η) =
          ((y / 2) / (p : ℝ)) * (1 / Real.log (⌈D ^ s⌉₊ : ℝ)) *
          (Real.exp (-Real.eulerMascheroniConstant) *
            (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ s⌉₊ : ℝ)) + η)) := by
        ring
      rw [hrew_l]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by positivity)) hprod_le hnn (by positivity)
    have hS2_eq : S2 = (Finset.Icc 1 ⌊D ^ ((bFinal + 1) / 6 - s)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ D ^ s ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((bFinal + 1) / 6 - s)) :=
      prime_filter_Icc_eq (le_trans
        (rpow_le_self_of_one_lt hD1 (by
          have : bFinal < 5 := by norm_num [bFinal, ilB]
          linarith))
        hbas.2.2.2.2.2.2.2.2.2)
    have hm2 : ∑ p ∈ S2, Fnorm ((1 - Real.log (p : ℝ) / Real.log D) / s) / (p : ℝ) ≤
        (∫ t in s..((bFinal + 1) / 6 - s), Fnorm ((1 - t) / s) / t) + 1 / 100000 := by
      rw [hS2_eq]
      exact hMert2 D hD_ge_m s ⟨hs.1, by linarith [hs.2]⟩
    have hpr2 : ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) ≤ 3 := by
      refine hPr x hXpr S2 fun p hp => ?_
      obtain ⟨_, hpP, hlo, hhi⟩ := Finset.mem_filter.mp hp
      exact ⟨hpP, le_trans (Real.rpow_le_rpow_of_exponent_le hD1.le hs1) hlo,
        le_trans hhi (rpow_le_self_of_one_lt hD1 (by
          have : bFinal < 5 := by norm_num [bFinal, ilB]
          linarith))⟩
    have herr_s : (1 / 100000 + (2 / 500000) * 3) / s ≤ 1 / 6000 := by
      rw [div_le_iff₀ hs0]; linarith
    have hyx_bd : η * (y / Real.log x) ≤ ((y / 2) / Real.log D) * (1 / 12000) := by
      have h1' : η * (y / Real.log x) ≤ (1 / 500000) * (y / Real.log x) :=
        mul_le_mul_of_nonneg_right hη_le (by positivity)
      rw [hbas.2.2.2.2.1]
      have hδ0 : deltaFinal ≠ 0 := by norm_num [deltaFinal, epsLin, ilDelta]
      have hδ_le : deltaFinal ≤ 1 := by norm_num [deltaFinal, epsLin, ilDelta]
      have hrew : (y / 2) / (deltaFinal * Real.log x) = (y / Real.log x) / (2 * deltaFinal) := by
        field_simp [hlogx.ne', hδ0]
      rw [hrew]
      have h2d : 1 / 2 ≤ 1 / (2 * deltaFinal) :=
        one_div_le_one_div_of_le (by norm_num [deltaFinal, epsLin, ilDelta]) (by linarith)
      have hpos : 0 < y / Real.log x := div_pos hy_pos hlogx
      have hmul_d : (1 / 2 : ℝ) * (y / Real.log x) ≤ (y / Real.log x) / (2 * deltaFinal) := by
        rw [show (y / Real.log x) / (2 * deltaFinal) = (1 / (2 * deltaFinal)) * (y / Real.log x) by ring]
        exact mul_le_mul_of_nonneg_right h2d hpos.le
      linarith
    have hstep_m := mul_le_mul_of_nonneg_left (show
      (∑ p ∈ S2, Fnorm ((1 - Real.log (p : ℝ) / Real.log D) / s) / (p : ℝ)) +
        (2 / 500000) * ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) ≤
      (∫ t in s..((bFinal + 1) / 6 - s), Fnorm ((1 - t) / s) / t) +
        (1 / 100000 + (2 / 500000) * 3) by linarith)
      (show 0 ≤ (y / 2) / (s * Real.log D) by positivity)
    have hrew_fin : ((y / 2) / (s * Real.log D)) *
        ((∫ t in s..((bFinal + 1) / 6 - s), Fnorm ((1 - t) / s) / t) +
          (1 / 100000 + (2 / 500000) * 3)) + ((y / 2) / Real.log D) * (1 / 12000) =
        ((y / 2) / Real.log D) *
          ((∫ t in s..((bFinal + 1) / 6 - s), Fnorm ((1 - t) / s) / t) / s +
            (1 / 100000 + (2 / 500000) * 3) / s + 1 / 12000) := by ring
    have hfinal := mul_le_mul_of_nonneg_left (show
      (∫ t in s..((bFinal + 1) / 6 - s), Fnorm ((1 - t) / s) / t) / s +
        (1 / 100000 + (2 / 500000) * 3) / s + 1 / 12000 ≤
      (∫ t in s..((bFinal + 1) / 6 - s), Fnorm ((1 - t) / s) / t) / s + 1 / 4000 by linarith)
      (show 0 ≤ (y / 2) / Real.log D by positivity)
    linarith
  have hint_lhs : IntervalIntegrable (fun s : ℝ =>
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter
        (fun p : ℕ => p.Prime ∧ D ^ s ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((bFinal + 1) / 6 - s)),
        siftSum (fWeight rFinal x y) ⌊x⌋₊ p ⌈D ^ s⌉₊)
      volume (1 / 6 : ℝ) ((bFinal + 1) / (2 * 6)) := by
    rw [show (bFinal + 1) / (2 * 6) = (bFinal + 1) / 12 by ring]
    exact labordeTerm2_integrable hf0 ⌊x⌋₊ hD1 bFinal
  have hint_id : IntervalIntegrable (fun s : ℝ =>
      (∫ t in s..((bFinal + 1) / 6 - s), Fnorm ((1 - t) / s) / t) / s)
      volume (1 / 6 : ℝ) ((bFinal + 1) / (2 * 6)) := by
    rw [show (bFinal + 1) / (2 * 6) = (bFinal + 1) / 12 by ring]
    exact idealI2_integrand_integrable (by norm_num [bFinal, ilB]) (by norm_num [bFinal, ilB])
  have hint_rhs : IntervalIntegrable (fun s : ℝ =>
      ((y / 2) / Real.log D) *
        ((∫ t in s..((bFinal + 1) / 6 - s), Fnorm ((1 - t) / s) / t) / s + 1 / 4000))
      volume (1 / 6 : ℝ) ((bFinal + 1) / (2 * 6)) :=
    (hint_id.add intervalIntegrable_const).const_mul _
  have hmono := intervalIntegral.integral_mono_on hle_ab hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hint_id intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen : ((bFinal + 1) / (2 * 6) - 1 / 6 : ℝ) * (1 / 4000) ≤ 1 / 10000 := by
    norm_num [bFinal, ilB]
  have h6 : 6 * (((y / 2) / Real.log D) *
      ((∫ s in (1 / 6 : ℝ)..((bFinal + 1) / (2 * 6)),
          (∫ t in s..((bFinal + 1) / 6 - s), Fnorm ((1 - t) / s) / t) / s) +
        ((bFinal + 1) / (2 * 6) - 1 / 6) * (1 / 4000))) =
      scale * (idealI2 bFinal + ((bFinal + 1) / (2 * 6) - 1 / 6) * (1 / 4000)) := by
    unfold idealI2; dsimp [scale]
    rw [show (bFinal + 1) / (2 * 6) = (bFinal + 1) / 12 by ring]
    ring
  have hmul6 := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 6)
  have hle_s := mul_le_mul_of_nonneg_left (show idealI2 bFinal +
      ((bFinal + 1) / (2 * 6) - 1 / 6) * (1 / 4000) ≤ idealI2 bFinal + 1 / 10000 by linarith)
    hscale_pos.le
  linarith

end

end IwaniecLaborde
