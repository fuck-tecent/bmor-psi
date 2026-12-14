import Conjectures.Tfc.Tf027.AlphaZeroTrialVariation
import Conjectures.Tfc.Tf093SmoothTests.Energy

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal

noncomputable section

namespace Tf093

abbrev X := EuclideanSpace ℝ (Fin 3)
def σ : ℝ := 4 * Real.pi
def ψ (x : ℝ) : ℝ := deriv Real.Gamma x / Real.Gamma x
def κ : ℝ := -(ψ (3 / 2) + ψ 1) / 2 - Real.log 2
def W (x : X) : ℝ := 1 + Real.log (2 + ‖x‖)

def H (f : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : X, if 0 < ‖z‖ ∧ ‖z‖ < 1 then
    ENNReal.ofReal (‖z‖ ^ (-(3 : ℝ)) * (∫ x : X, (f (x + z) - f x) ^ 2)) else 0

def area (f : X → ℝ) : ℝ := ∫ x : X, (f x) ^ 2
def Ent (f : X → ℝ) : ℝ := ∫ x : X, (f x) ^ 2 * Real.log (f x)
def M (f : X → ℝ) : ℝ := ∫ x : X, (f x * Real.log (f x)) ^ 2

def J (f : X → ℝ) : ℝ :=
  κ * area f - (H f).toReal / (2 * σ) +
    (∫ z : X, if 1 < ‖z‖ then ‖z‖ ^ (-(3 : ℝ)) * (∫ x : X, f x * f (x + z)) else 0) / σ

def A (f : X → ℝ) : Prop :=
  AEMeasurable f volume ∧ (∀ᵐ x ∂volume, 0 ≤ f x) ∧ H f ≠ ⊤ ∧
    Integrable (fun x => W x * (f x) ^ 2) volume ∧ area f = 1 ∧ Ent f = 0 ∧
    Integrable (fun x => (f x * Real.log (f x)) ^ 2) volume

def F (s : ℝ) (f : X → ℝ) : ℝ := J f - s * M f / 2
def S (s : ℝ) : ℝ := sSup {a : ℝ | ∃ f, A f ∧ a = F s f}
def R : ℝ := ((volume (Metric.ball (0 : X) 1)).toReal) ^ (-(1 : ℝ) / 3)
def B (x : X) : ℝ := if ‖x‖ < R then (1 : ℝ) else 0
def K (x : X) : ℝ := κ + Real.log (R ^ 2 - ‖x‖ ^ 2) / 2
def Q (x : X) : ℝ := B x * (K x - J B)
def c : ℝ := area Q
def H₀ (x : X) : ℝ := if R ≤ ‖x‖ ∧ ‖x‖ < (2 : ℝ) ^ ((1 : ℝ) / 3) * R then (1 : ℝ) else 0
def C : ℝ := (J (fun x => B x + H₀ x) - J B - J H₀) / 2

def restore (g : X → ℝ) (x : X) : ℝ :=
  let b := area g
  let d := Real.exp ((-2 / 3) * (Ent g / b - Real.log b / 2))
  d ^ ((3 : ℝ) / 2) * g (d • x) / Real.sqrt b

def BJ (f g : X → ℝ) : ℝ := (J (fun x => f x + g x) - J f - J g) / 2

lemma σ_pos : 0 < σ := by unfold σ; positivity

lemma H_eq_tf082 (f : X → ℝ) : H f = Tf093E.H f := rfl
lemma area_eq_tf082 (f : X → ℝ) : area f = Tf093E.A f := rfl
lemma Ent_eq_tf082 (f : X → ℝ) : Ent f = Tf093E.Ent f := rfl
lemma M_eq_tf082 (f : X → ℝ) : M f = Tf093E.M f := rfl
lemma σ_eq_tf082 : σ = Tf093E.σ := rfl
lemma J_eq_tf082 (f : X → ℝ) : J f = Tf093E.J κ f := rfl

lemma sphereCoefficient_three : TfcTf000.AlphaZero.sphereCoefficient 3 = σ := by
  unfold TfcTf000.AlphaZero.sphereCoefficient σ
  have hG : Real.Gamma ((3 : ℝ) / 2) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hpi : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  norm_num [hG, hpi]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq]
  ring

lemma firstCoefficient_three : TfcTf000.AlphaZero.firstCoefficient 3 = κ := by
  unfold TfcTf000.AlphaZero.firstCoefficient
  have hG32 : 0 < Real.Gamma ((3 : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hG1 : Real.Gamma 1 = 1 := Real.Gamma_one
  have hdiff32 : DifferentiableAt ℝ Real.Gamma ((3 : ℝ) / 2) := by
    apply Real.differentiableAt_Gamma
    intro n; have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
  have hdiff1 : DifferentiableAt ℝ Real.Gamma 1 := by
    apply Real.differentiableAt_Gamma
    intro n; have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
  have harg1 : HasDerivAt (fun a : ℝ => ((3 : ℝ) - a) / 2) ((-1 : ℝ) / 2) 0 := by
    have hsub : HasDerivAt (fun a : ℝ => (3 : ℝ) - a) (-1 : ℝ) 0 := by
      have := (hasDerivAt_id (0 : ℝ)).const_sub (3 : ℝ)
      simpa using this
    exact hsub.div_const 2
  have harg2 : HasDerivAt (fun a : ℝ => 1 + a / 2) ((1 : ℝ) / 2) 0 := by
    have hd : HasDerivAt (fun a : ℝ => a / 2) ((1 : ℝ) / 2) 0 :=
      (hasDerivAt_id (0 : ℝ)).div_const 2
    exact hd.const_add (1 : ℝ)
  have hnum_d : DifferentiableAt ℝ (fun a : ℝ => Real.Gamma (((3 : ℝ) - a) / 2)) 0 :=
    DifferentiableAt.comp (g := Real.Gamma) (f := fun a : ℝ => ((3 : ℝ) - a) / 2) (0 : ℝ)
      (by simpa only [sub_zero] using hdiff32) harg1.differentiableAt
  have hnum_v : deriv (fun a : ℝ => Real.Gamma (((3 : ℝ) - a) / 2)) 0 =
      deriv Real.Gamma (3 / 2) * ((-1 : ℝ) / 2) := by
    change deriv (Real.Gamma ∘ fun a : ℝ => ((3 : ℝ) - a) / 2) 0 = _
    rw [deriv_comp (0 : ℝ) (by simpa only [sub_zero] using hdiff32) harg1.differentiableAt,
      harg1.deriv, sub_zero]
  have hG1a_d : DifferentiableAt ℝ (fun a : ℝ => Real.Gamma (1 + a / 2)) 0 :=
    DifferentiableAt.comp (g := Real.Gamma) (f := fun a : ℝ => 1 + a / 2) (0 : ℝ)
      (by simpa only [zero_div, add_zero] using hdiff1) harg2.differentiableAt
  have hG1a_v : deriv (fun a : ℝ => Real.Gamma (1 + a / 2)) 0 =
      deriv Real.Gamma 1 * ((1 : ℝ) / 2) := by
    change deriv (Real.Gamma ∘ fun a : ℝ => 1 + a / 2) 0 = _
    rw [deriv_comp (0 : ℝ) (by simpa only [zero_div, add_zero] using hdiff1) harg2.differentiableAt,
      harg2.deriv, zero_div, add_zero]
  have hpow_h : HasDerivAt (fun a : ℝ => (2 : ℝ) ^ a) ((2 : ℝ) ^ (0 : ℝ) * Real.log 2) 0 :=
    (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 2) (0 : ℝ)).hasDerivAt
  have hpow_d : DifferentiableAt ℝ (fun a : ℝ => (2 : ℝ) ^ a) 0 := hpow_h.differentiableAt
  have hpow_v : deriv (fun a : ℝ => (2 : ℝ) ^ a) 0 = Real.log 2 := by
    rw [hpow_h.deriv, Real.rpow_zero, one_mul]
  have hden1_d : DifferentiableAt ℝ (fun a : ℝ => Real.Gamma ((3 : ℝ) / 2) * (2 : ℝ) ^ a) 0 :=
    hpow_d.const_mul _
  have hden1_v : deriv (fun a : ℝ => Real.Gamma ((3 : ℝ) / 2) * (2 : ℝ) ^ a) 0 =
      Real.Gamma ((3 : ℝ) / 2) * Real.log 2 := by
    rw [deriv_const_mul _ hpow_d, hpow_v]
  have hden_d : DifferentiableAt ℝ
      (fun a : ℝ => Real.Gamma ((3 : ℝ) / 2) * (2 : ℝ) ^ a * Real.Gamma (1 + a / 2)) 0 :=
    hden1_d.mul hG1a_d
  have hden_v : deriv
      (fun a : ℝ => Real.Gamma ((3 : ℝ) / 2) * (2 : ℝ) ^ a * Real.Gamma (1 + a / 2)) 0 =
      Real.Gamma ((3 : ℝ) / 2) * Real.log 2 +
        Real.Gamma ((3 : ℝ) / 2) * (deriv Real.Gamma 1 * ((1 : ℝ) / 2)) := by
    rw [deriv_fun_mul hden1_d hG1a_d, hden1_v, hG1a_v]
    simp only [Real.rpow_zero, mul_one, zero_div, add_zero, hG1]
  have hden0 : Real.Gamma ((3 : ℝ) / 2) * (2 : ℝ) ^ (0 : ℝ) * Real.Gamma (1 + (0 : ℝ) / 2) ≠ 0 := by
    simpa only [Real.rpow_zero, mul_one, zero_div, add_zero, hG1] using hG32.ne'
  have heq : TfcTf000.AlphaZero.kernelMassFactor 3 =
      fun a : ℝ => Real.Gamma (((3 : ℝ) - a) / 2) /
        (Real.Gamma ((3 : ℝ) / 2) * (2 : ℝ) ^ a * Real.Gamma (1 + a / 2)) := by
    funext a
    simp [TfcTf000.AlphaZero.kernelMassFactor]
  rw [heq, deriv_fun_div hnum_d hden_d hden0, hnum_v, hden_v]
  unfold κ ψ
  simp only [sub_zero, zero_div, add_zero, Real.rpow_zero, mul_one, hG1, div_one]
  field_simp [hG32.ne']
  ring

lemma unitVolume_three_eq :
    TfcTf000.AlphaZero.unitVolume 3 = (volume (Metric.ball (0 : X) 1)).toReal := rfl

lemma unitRadius_three : TfcTf000.AlphaZero.unitRadius 3 = R := by
  unfold TfcTf000.AlphaZero.unitRadius R
  rw [unitVolume_three_eq]
  have hpos : 0 < (volume (Metric.ball (0 : X) 1)).toReal :=
    TfcTf000.AlphaZero.unitVolume_pos 3
  rw [one_div, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
  congr 1
  norm_num

lemma R_pos : 0 < R := by
  rw [← unitRadius_three]
  exact TfcTf000.AlphaZero.unitRadius_pos 3

lemma ballTrial_three : TfcTf000.AlphaZero.ballTrial 3 = B := by
  funext x
  unfold TfcTf000.AlphaZero.ballTrial TfcTf000.ballIndicator B
  rw [unitRadius_three]
  by_cases hx : ‖x‖ < R
  · have hm : x ∈ Metric.ball (0 : X) R := by simpa [Metric.mem_ball] using hx
    simp [indicator_of_mem hm, hx]
  · have hm : x ∉ Metric.ball (0 : X) R := by simpa [Metric.mem_ball] using hx
    simp [indicator_of_notMem hm, hx]

lemma ballLogValue_three : TfcTf000.AlphaZero.ballLogValue 3 = K := by
  funext x
  unfold TfcTf000.AlphaZero.ballLogValue K
  rw [firstCoefficient_three, unitRadius_three]

lemma B_add_H₀_eq_scaledBall :
    (fun x => B x + H₀ x) = TfcTf000.AlphaZero.scaledBall 3 ((2 : ℝ) ^ ((1 : ℝ) / 3)) := by
  funext x
  unfold B H₀ TfcTf000.AlphaZero.scaledBall TfcTf000.ballIndicator
  rw [unitRadius_three]
  have h2 : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have hR2 : R < (2 : ℝ) ^ ((1 : ℝ) / 3) * R := by nlinarith [R_pos]
  by_cases h1 : ‖x‖ < R
  · have h2x : ‖x‖ < (2 : ℝ) ^ ((1 : ℝ) / 3) * R := h1.trans hR2
    have hm : x ∈ Metric.ball (0 : X) ((2 : ℝ) ^ ((1 : ℝ) / 3) * R) := by
      simpa [Metric.mem_ball] using h2x
    rw [if_pos h1, if_neg (fun h => h1.not_ge h.1), add_zero, indicator_of_mem hm]
  · have hge : R ≤ ‖x‖ := not_lt.mp h1
    by_cases h2x : ‖x‖ < (2 : ℝ) ^ ((1 : ℝ) / 3) * R
    · have hm : x ∈ Metric.ball (0 : X) ((2 : ℝ) ^ ((1 : ℝ) / 3) * R) := by
        simpa [Metric.mem_ball] using h2x
      rw [if_neg h1, if_pos ⟨hge, h2x⟩, zero_add, indicator_of_mem hm]
    · have hm : x ∉ Metric.ball (0 : X) ((2 : ℝ) ^ ((1 : ℝ) / 3) * R) := by
        simpa [Metric.mem_ball] using h2x
      rw [if_neg h1, if_neg (fun h => h2x h.2), add_zero, indicator_of_notMem hm]

lemma H₀_eq_sub :
    H₀ = fun x => TfcTf000.AlphaZero.scaledBall 3 ((2 : ℝ) ^ ((1 : ℝ) / 3)) x - B x := by
  funext x
  have h := congrFun B_add_H₀_eq_scaledBall x
  change B x + H₀ x = TfcTf000.AlphaZero.scaledBall 3 ((2 : ℝ) ^ ((1 : ℝ) / 3)) x at h
  linarith

lemma B_mul_H₀ (x : X) : B x * H₀ x = 0 := by
  unfold B H₀
  split_ifs with h1 h2
  · exfalso; linarith [h2.1]
  · ring
  · ring
  · ring

lemma area_B : area B = 1 := by
  rw [← ballTrial_three]
  have h := TfcTf000.AlphaZero.ballTrial_massL2 (N := 3) (by decide)
  simpa [area, TfcTf000.massL2, TfcTf000.lebesgue, sq_abs] using h

lemma area_B_add_H₀ : area (fun x => B x + H₀ x) = 2 := by
  rw [B_add_H₀_eq_scaledBall]
  have hk : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have h := TfcTf000.AlphaZero.scaledBall_integral (N := 3) (by decide) hk
  have hsq : ∀ x : X, (TfcTf000.AlphaZero.scaledBall 3 ((2 : ℝ) ^ ((1 : ℝ) / 3)) x) ^ 2 =
      TfcTf000.AlphaZero.scaledBall 3 ((2 : ℝ) ^ ((1 : ℝ) / 3)) x := by
    intro x
    unfold TfcTf000.AlphaZero.scaledBall TfcTf000.ballIndicator
    by_cases hx : x ∈ Metric.ball (0 : X) ((2 : ℝ) ^ ((1 : ℝ) / 3) * TfcTf000.AlphaZero.unitRadius 3)
    · rw [indicator_of_mem hx]; norm_num
    · rw [indicator_of_notMem hx]; norm_num
  unfold area
  simp_rw [hsq]
  change (∫ x, TfcTf000.AlphaZero.scaledBall 3 ((2 : ℝ) ^ ((1 : ℝ) / 3)) x ∂TfcTf000.lebesgue 3) = 2
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma area_H₀ : area H₀ = 1 := by
  have hB : Integrable (fun x => (B x) ^ 2) volume := by
    rw [← ballTrial_three]
    exact (TfcTf000.AlphaZero.ballTrial_memLp 3 2).integrable_sq
  have hBH : Integrable (fun x => (B x + H₀ x) ^ 2) volume := by
    have h := (TfcTf000.AlphaZero.scaledBall_memLp 3 ((2 : ℝ) ^ ((1 : ℝ) / 3)) 2).integrable_sq
    refine h.congr (.of_forall fun x => ?_)
    have he := congrFun B_add_H₀_eq_scaledBall x
    change B x + H₀ x = TfcTf000.AlphaZero.scaledBall 3 ((2 : ℝ) ^ ((1 : ℝ) / 3)) x at he
    change TfcTf000.AlphaZero.scaledBall 3 ((2 : ℝ) ^ ((1 : ℝ) / 3)) x ^ 2 = (B x + H₀ x) ^ 2
    rw [he]
  have heq : (fun x => (H₀ x) ^ 2) = fun x => (B x + H₀ x) ^ 2 - (B x) ^ 2 := by
    funext x
    have h0 := B_mul_H₀ x
    nlinarith
  unfold area
  rw [heq, integral_sub hBH hB]
  change area (fun x => B x + H₀ x) - area B = 1
  rw [area_B_add_H₀, area_B]
  norm_num

/-- Vector space of compactly supported L2 functions with finite near energy. -/
structure Nice (f : X → ℝ) : Prop where
  mem : MemLp f 2 volume
  near : Integrable (Tf093E.nr 1 f) volume
  supp : ∃ R₀, Tf093E.supp f R₀

lemma Nice.fr_int {f : X → ℝ} (hf : Nice f) : Integrable (Tf093E.fr 1 f) volume := by
  obtain ⟨R₀, hR₀⟩ := hf.supp
  exact Tf093E.fr_int hf.mem hR₀

lemma Nice.H_ne_top {f : X → ℝ} (hf : Nice f) : H f ≠ ⊤ :=
  (Tf093E.H_val hf.near).1

lemma Nice.H_toReal {f : X → ℝ} (hf : Nice f) : (H f).toReal = ∫ z, Tf093E.nr 1 f z :=
  (Tf093E.H_val hf.near).2

lemma Nice.J_expanded {f : X → ℝ} (hf : Nice f) :
    J f = κ * area f - (∫ z, Tf093E.nr 1 f z) / (2 * σ) + (∫ z, Tf093E.fr 1 f z) / σ := by
  unfold J
  rw [hf.H_toReal]
  rfl

lemma Nice.const_mul {f : X → ℝ} (hf : Nice f) (a : ℝ) : Nice (fun x => a * f x) := by
  refine ⟨hf.mem.const_mul a, ?_, ?_⟩
  · have hnr : Tf093E.nr 1 (fun x => a * f x) = fun z => a ^ 2 * Tf093E.nr 1 f z := by
      funext z
      unfold Tf093E.nr Tf093E.inc
      split_ifs
      · have hinc : (∫ x, (a * f (x + z) - a * f x) ^ 2) = a ^ 2 * ∫ x, (f (x + z) - f x) ^ 2 := by
          rw [← integral_const_mul]
          congr 1; funext x; ring
        rw [hinc]; ring
      · ring
    rw [hnr]
    exact hf.near.const_mul (a ^ 2)
  · obtain ⟨R₀, hR₀⟩ := hf.supp
    refine ⟨R₀, ?_⟩
    filter_upwards [hR₀] with x hx hgt
    rw [hx hgt, mul_zero]

lemma Nice.add {f g : X → ℝ} (hf : Nice f) (hg : Nice g) : Nice (fun x => f x + g x) := by
  have hmem : MemLp (fun x => f x + g x) 2 volume := hf.mem.add hg.mem
  refine ⟨hmem, ?_, ?_⟩
  · have hdom : Integrable (fun z => 2 * Tf093E.nr 1 f z + 2 * Tf093E.nr 1 g z) volume :=
      (hf.near.const_mul 2).add (hg.near.const_mul 2)
    refine hdom.mono' (Tf093E.nr_meas hmem.aestronglyMeasurable 1) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Tf093E.nr_nn _ _ _)]
    unfold Tf093E.nr
    split_ifs
    · have hf' : MemLp (fun x => f (x + z) - f x) 2 volume :=
        (hf.mem.comp_measurePreserving (measurePreserving_add_right volume z)).sub hf.mem
      have hg' : MemLp (fun x => g (x + z) - g x) 2 volume :=
        (hg.mem.comp_measurePreserving (measurePreserving_add_right volume z)).sub hg.mem
      have hinc : Tf093E.inc (fun x => f x + g x) z ≤ 2 * Tf093E.inc f z + 2 * Tf093E.inc g z := by
        unfold Tf093E.inc
        have h1 : Integrable (fun x => ((f (x + z) + g (x + z)) - (f x + g x)) ^ 2) volume := by
          refine (hf'.add hg').integrable_sq.congr (.of_forall fun x => ?_)
          change ((f (x + z) - f x) + (g (x + z) - g x)) ^ 2 = _
          ring
        have h2 : Integrable (fun x => 2 * (f (x + z) - f x) ^ 2 + 2 * (g (x + z) - g x) ^ 2) volume :=
          (hf'.integrable_sq.const_mul 2).add (hg'.integrable_sq.const_mul 2)
        calc
          _ ≤ ∫ x, (2 * (f (x + z) - f x) ^ 2 + 2 * (g (x + z) - g x) ^ 2) := by
            refine integral_mono h1 h2 fun x => ?_
            nlinarith [sq_nonneg ((f (x + z) - f x) - (g (x + z) - g x))]
          _ = 2 * (∫ x, (f (x + z) - f x) ^ 2) + 2 * (∫ x, (g (x + z) - g x) ^ 2) := by
            rw [integral_add (hf'.integrable_sq.const_mul 2) (hg'.integrable_sq.const_mul 2),
              integral_const_mul, integral_const_mul]
      have hk := Tf093E.kpos z
      nlinarith
    · norm_num
  · obtain ⟨R₁, hR₁⟩ := hf.supp
    obtain ⟨R₂, hR₂⟩ := hg.supp
    refine ⟨max R₁ R₂, ?_⟩
    filter_upwards [hR₁, hR₂] with x hx₁ hx₂ hgt
    rw [hx₁ ((le_max_left _ _).trans_lt hgt), hx₂ ((le_max_right _ _).trans_lt hgt), add_zero]

lemma Nice.sub {f g : X → ℝ} (hf : Nice f) (hg : Nice g) : Nice (fun x => f x - g x) := by
  have heq : (fun x => f x - g x) = fun x => f x + (-1 : ℝ) * g x := by funext x; ring
  rw [heq]
  exact hf.add (hg.const_mul (-1))

/-- Bilinear cross-increment and cross-correlation for J. -/
def incCross (f g : X → ℝ) (z : X) : ℝ :=
  ∫ x : X, (f (x + z) - f x) * (g (x + z) - g x)

def corrCross (f g : X → ℝ) (z : X) : ℝ :=
  ∫ x : X, f x * g (x + z)

def nrCross (f g : X → ℝ) (z : X) : ℝ :=
  if 0 < ‖z‖ ∧ ‖z‖ < 1 then Tf093E.kernel z * incCross f g z else 0

def frCross (f g : X → ℝ) (z : X) : ℝ :=
  if 1 < ‖z‖ then Tf093E.kernel z * corrCross f g z else 0

def bilin (f g : X → ℝ) : ℝ :=
  κ * (∫ x : X, f x * g x) - (∫ z : X, nrCross f g z) / (2 * σ) +
    (∫ z : X, frCross f g z) / σ

lemma nrCross_integrable {f g : X → ℝ} (hf : Nice f) (hg : Nice g) :
    Integrable (nrCross f g) volume := by
  have hfg := hf.add hg
  have heq : nrCross f g = fun z => (Tf093E.nr 1 (fun x => f x + g x) z -
      Tf093E.nr 1 f z - Tf093E.nr 1 g z) / 2 := by
    funext z
    unfold nrCross Tf093E.nr
    split_ifs
    · have hf' : MemLp (fun x => f (x + z) - f x) 2 volume :=
        (hf.mem.comp_measurePreserving (measurePreserving_add_right volume z)).sub hf.mem
      have hg' : MemLp (fun x => g (x + z) - g x) 2 volume :=
        (hg.mem.comp_measurePreserving (measurePreserving_add_right volume z)).sub hg.mem
      have h1 : Integrable (fun x => (f (x + z) - f x) ^ 2) volume := hf'.integrable_sq
      have h2 : Integrable (fun x => (g (x + z) - g x) ^ 2) volume := hg'.integrable_sq
      have h12 : Integrable (fun x => (f (x + z) - f x) * (g (x + z) - g x)) volume :=
        hf'.integrable_mul hg'
      have hinc : Tf093E.inc (fun x => f x + g x) z =
          Tf093E.inc f z + 2 * incCross f g z + Tf093E.inc g z := by
        unfold Tf093E.inc incCross
        have hsum1 : Integrable (fun x => (f (x + z) - f x) ^ 2 +
            2 * ((f (x + z) - f x) * (g (x + z) - g x))) volume :=
          h1.add (h12.const_mul 2)
        calc
          _ = ∫ x, ((f (x + z) - f x) ^ 2 + 2 * ((f (x + z) - f x) * (g (x + z) - g x)) +
                (g (x + z) - g x) ^ 2) := by
            congr 1; funext x; ring
          _ = _ := by
            rw [integral_add hsum1 h2, integral_add h1 (h12.const_mul 2), integral_const_mul]
      rw [hinc]; ring
    · ring
  rw [heq]
  exact ((hfg.near.sub hf.near).sub hg.near).div_const 2

lemma corrCross_symm_neg (f g : X → ℝ) (z : X) :
    corrCross g f z = corrCross f g (-z) := by
  unfold corrCross
  calc
    _ = ∫ x, f (x + z) * g x := by congr 1; funext x; ring
    _ = ∫ x, f x * g (x + (-z)) := by
      have h := integral_add_right_eq_self (μ := volume) (fun x => f x * g (x + (-z))) z
      simpa [add_assoc] using h

lemma frCross_integrable {f g : X → ℝ} (hf : Nice f) (hg : Nice g) :
    Integrable (frCross f g) volume := by
  obtain ⟨R₁, hR₁⟩ := hf.supp
  obtain ⟨R₂, hR₂⟩ := hg.supp
  let M₀ := (area f + area g) / 2
  have ha : AEStronglyMeasurable (fun zx : X × X => g (zx.1 + zx.2)) (volume.prod volume) :=
    hg.mem.aestronglyMeasurable.comp_snd.comp_quasiMeasurePreserving
      (measurePreserving_prod_add volume volume).quasiMeasurePreserving
  have hb : AEStronglyMeasurable (corrCross f g) volume := by
    unfold corrCross
    simp_rw [add_comm _ _]
    exact (hf.mem.aestronglyMeasurable.comp_snd.mul ha).integral_prod_right'
  have hk : Measurable Tf093E.kernel := by unfold Tf093E.kernel; fun_prop
  have hm : AEStronglyMeasurable (frCross f g) volume :=
    (hk.aestronglyMeasurable.mul hb).indicator (s := {z : X | 1 < ‖z‖}) (by measurability)
  have hdom : Integrable ((closedBall (0 : X) (R₁ + R₂)).indicator (fun _ => M₀)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hM0 : 0 ≤ M₀ := by
    dsimp [M₀]; unfold area
    exact div_nonneg (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)) (by norm_num)
  refine hdom.mono' hm (.of_forall fun z => ?_)
  have hbound : |corrCross f g z| ≤ M₀ := by
    have hz : MemLp (fun x => g (x + z)) 2 volume :=
      hg.mem.comp_measurePreserving (measurePreserving_add_right volume z)
    have hi : Integrable (fun x => f x * g (x + z)) volume := hf.mem.integrable_mul hz
    have h1 := hf.mem.integrable_sq
    have h2 := hg.mem.integrable_sq.comp_add_right z
    have h12 : Integrable (fun x => (f x ^ 2 + g (x + z) ^ 2) / 2) volume :=
      (h1.add h2).div_const 2
    apply abs_integral_le_integral_abs.trans
    apply (integral_mono hi.abs h12 fun x => ?_).trans_eq
    · rw [integral_div, integral_add h1 h2, integral_add_right_eq_self (fun x => g x ^ 2)]
      rfl
    · change |f x * g (x + z)| ≤ (f x ^ 2 + g (x + z) ^ 2) / 2
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (f x + g (x + z)), sq_nonneg (f x - g (x + z))]
  by_cases hz : ‖z‖ ≤ R₁ + R₂
  · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hz), Real.norm_eq_abs]
    unfold frCross
    split_ifs with h1
    · rw [abs_mul, abs_of_nonneg (Tf093E.kpos z)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Tf093E.kle z h1.le)).trans hbound
    · simpa using hM0
  · have hzero : corrCross f g z = 0 := by
      unfold corrCross
      have h0 : (fun x => f x * g (x + z)) =ᵐ[volume] fun _ => (0 : ℝ) := by
        filter_upwards [hR₁, (measurePreserving_add_right volume z).quasiMeasurePreserving.ae hR₂]
          with x hx hy
        change R₂ < ‖x + z‖ → g (x + z) = 0 at hy
        by_cases h : R₁ < ‖x‖
        · rw [hx h, zero_mul]
        · have ht := norm_sub_le (x + z) x
          rw [add_sub_cancel_left] at ht
          rw [hy (by linarith), mul_zero]
      rw [integral_congr_ae h0, integral_zero]
    simp [indicator_of_notMem (show z ∉ closedBall (0 : X) (R₁ + R₂) by
      simpa [mem_closedBall_zero_iff] using hz), frCross, hzero]

lemma bilin_self {f : X → ℝ} (hf : Nice f) : bilin f f = J f := by
  rw [hf.J_expanded]
  unfold bilin area nrCross frCross Tf093E.nr Tf093E.fr
  have h1 : (∫ x : X, f x * f x) = ∫ x : X, f x ^ 2 := by
    congr 1; funext x; ring
  have h2 : (∫ z : X, if 0 < ‖z‖ ∧ ‖z‖ < 1 then Tf093E.kernel z * incCross f f z else 0) =
      ∫ z : X, if 0 < ‖z‖ ∧ ‖z‖ < 1 then Tf093E.kernel z * Tf093E.inc f z else 0 := by
    congr 1; funext z; split_ifs <;> simp [incCross, Tf093E.inc, sq]
  rw [h1, h2]
  rfl

lemma bilin_symm {f g : X → ℝ} : bilin f g = bilin g f := by
  unfold bilin
  have h1 : (∫ x : X, f x * g x) = ∫ x : X, g x * f x := by
    congr 1; funext x; ring
  have h2 : (∫ z : X, nrCross f g z) = ∫ z : X, nrCross g f z := by
    congr 1; funext z
    unfold nrCross incCross
    split_ifs
    · congr 1; congr 1; funext x; ring
    · rfl
  have h3 : (∫ z : X, frCross f g z) = ∫ z : X, frCross g f z := by
    have hneg := integral_neg_eq_self (frCross f g) volume
    rw [← hneg]
    congr 1; funext z
    unfold frCross Tf093E.kernel
    rw [norm_neg, corrCross_symm_neg, neg_neg]
  rw [h1, h2, h3]

lemma bilin_add_left {f₁ f₂ g : X → ℝ} (hf₁ : Nice f₁) (hf₂ : Nice f₂) (hg : Nice g) :
    bilin (fun x => f₁ x + f₂ x) g = bilin f₁ g + bilin f₂ g := by
  unfold bilin
  have harea : (∫ x, (f₁ x + f₂ x) * g x) = (∫ x, f₁ x * g x) + ∫ x, f₂ x * g x := by
    have h1 : Integrable (fun x => f₁ x * g x) volume := hf₁.mem.integrable_mul hg.mem
    have h2 : Integrable (fun x => f₂ x * g x) volume := hf₂.mem.integrable_mul hg.mem
    rw [← integral_add h1 h2]
    congr 1; funext x; ring
  have hnr : (∫ z, nrCross (fun x => f₁ x + f₂ x) g z) =
      (∫ z, nrCross f₁ g z) + ∫ z, nrCross f₂ g z := by
    rw [← integral_add (nrCross_integrable hf₁ hg) (nrCross_integrable hf₂ hg)]
    congr 1; funext z
    unfold nrCross
    split_ifs
    · have hf1' : MemLp (fun x => f₁ (x + z) - f₁ x) 2 volume :=
        (hf₁.mem.comp_measurePreserving (measurePreserving_add_right volume z)).sub hf₁.mem
      have hf2' : MemLp (fun x => f₂ (x + z) - f₂ x) 2 volume :=
        (hf₂.mem.comp_measurePreserving (measurePreserving_add_right volume z)).sub hf₂.mem
      have hg' : MemLp (fun x => g (x + z) - g x) 2 volume :=
        (hg.mem.comp_measurePreserving (measurePreserving_add_right volume z)).sub hg.mem
      have hi1 : Integrable (fun x => (f₁ (x + z) - f₁ x) * (g (x + z) - g x)) volume :=
        hf1'.integrable_mul hg'
      have hi2 : Integrable (fun x => (f₂ (x + z) - f₂ x) * (g (x + z) - g x)) volume :=
        hf2'.integrable_mul hg'
      have hi : incCross (fun x => f₁ x + f₂ x) g z = incCross f₁ g z + incCross f₂ g z := by
        unfold incCross
        rw [← integral_add hi1 hi2]
        congr 1; funext x; ring
      rw [hi]; ring
    · ring
  have hfr : (∫ z, frCross (fun x => f₁ x + f₂ x) g z) =
      (∫ z, frCross f₁ g z) + ∫ z, frCross f₂ g z := by
    rw [← integral_add (frCross_integrable hf₁ hg) (frCross_integrable hf₂ hg)]
    congr 1; funext z
    unfold frCross
    split_ifs
    · have hgz : MemLp (fun x => g (x + z)) 2 volume :=
        hg.mem.comp_measurePreserving (measurePreserving_add_right volume z)
      have hc1 : Integrable (fun x => f₁ x * g (x + z)) volume := hf₁.mem.integrable_mul hgz
      have hc2 : Integrable (fun x => f₂ x * g (x + z)) volume := hf₂.mem.integrable_mul hgz
      have hc : corrCross (fun x => f₁ x + f₂ x) g z = corrCross f₁ g z + corrCross f₂ g z := by
        unfold corrCross
        rw [← integral_add hc1 hc2]
        congr 1; funext x; ring
      rw [hc]; ring
    · ring
  rw [harea, hnr, hfr]
  ring

lemma bilin_smul_left (a : ℝ) (f g : X → ℝ) :
    bilin (fun x => a * f x) g = a * bilin f g := by
  unfold bilin
  have h1 : (∫ x, (a * f x) * g x) = a * ∫ x, f x * g x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have h2 : (∫ z, nrCross (fun x => a * f x) g z) = a * ∫ z, nrCross f g z := by
    rw [← integral_const_mul]
    congr 1; funext z
    unfold nrCross
    split_ifs
    · have hi : incCross (fun x => a * f x) g z = a * incCross f g z := by
        unfold incCross
        rw [← integral_const_mul]; congr 1; funext x; ring
      rw [hi]; ring
    · ring
  have h3 : (∫ z, frCross (fun x => a * f x) g z) = a * ∫ z, frCross f g z := by
    rw [← integral_const_mul]
    congr 1; funext z
    unfold frCross
    split_ifs
    · have hc : corrCross (fun x => a * f x) g z = a * corrCross f g z := by
        unfold corrCross
        rw [← integral_const_mul]; congr 1; funext x; ring
      rw [hc]; ring
    · ring
  rw [h1, h2, h3]
  ring

lemma bilin_add_right {f g₁ g₂ : X → ℝ} (hf : Nice f) (hg₁ : Nice g₁) (hg₂ : Nice g₂) :
    bilin f (fun x => g₁ x + g₂ x) = bilin f g₁ + bilin f g₂ := by
  rw [bilin_symm, bilin_add_left hg₁ hg₂ hf, bilin_symm, bilin_symm (f := g₂)]

lemma bilin_smul_right (a : ℝ) (f g : X → ℝ) :
    bilin f (fun x => a * g x) = a * bilin f g := by
  rw [bilin_symm, bilin_smul_left, bilin_symm]

lemma BJ_eq_bilin {f g : X → ℝ} (hf : Nice f) (hg : Nice g) : BJ f g = bilin f g := by
  unfold BJ
  rw [← bilin_self (hf.add hg), ← bilin_self hf, ← bilin_self hg,
    bilin_add_left hf hg (hf.add hg), bilin_add_right hf hf hg, bilin_add_right hg hf hg,
    bilin_symm (f := g) (g := f)]
  ring

lemma J_triple_expand {f₁ f₂ f₃ : X → ℝ} (h1 : Nice f₁) (h2 : Nice f₂) (h3 : Nice f₃)
    (a b : ℝ) :
    J (fun x => f₁ x + a * f₂ x + b * f₃ x) =
      J f₁ + 2 * a * BJ f₁ f₂ + 2 * b * BJ f₁ f₃ +
        a ^ 2 * J f₂ + 2 * a * b * BJ f₂ f₃ + b ^ 2 * J f₃ := by
  have ha2 := h2.const_mul a
  have hb3 := h3.const_mul b
  have h12 := h1.add ha2
  have h123 := h12.add hb3
  rw [← bilin_self h123, bilin_add_left h12 hb3 h123,
    bilin_add_right h12 h12 hb3, bilin_add_right hb3 h12 hb3,
    bilin_add_left h1 ha2 h12, bilin_add_right h1 h1 ha2, bilin_add_right ha2 h1 ha2,
    bilin_add_left h1 ha2 hb3, bilin_add_right hb3 h1 ha2,
    bilin_smul_left, bilin_smul_right, bilin_smul_left, bilin_smul_right,
    bilin_smul_left, bilin_smul_right, bilin_smul_left, bilin_smul_right,
    bilin_smul_left, bilin_smul_right, bilin_smul_left, bilin_smul_right,
    bilin_self h1, bilin_self h2, bilin_self h3,
    bilin_symm (f := f₂) (g := f₁), bilin_symm (f := f₃) (g := f₁),
    bilin_symm (f := f₃) (g := f₂),
    ← BJ_eq_bilin h1 h2, ← BJ_eq_bilin h1 h3, ← BJ_eq_bilin h2 h3]
  ring

/-- Bridge from linear translationError to Nice. -/
lemma nice_of_linear {f : X → ℝ} (hf : Measurable f) (h2 : MemLp f 2 volume)
    (hsupp : ∃ R₀, Tf093E.supp f R₀) {K₀ : ℝ}
    (hlin : ∀ z, TfcTf000.AlphaZero.translationError f z ≤ K₀ * ‖z‖) : Nice f := by
  refine ⟨h2, ?_, hsupp⟩
  have hI : Integrable (fun z : X => TfcTf000.AlphaZero.criticalNearKernel 3 0 z *
      TfcTf000.AlphaZero.translationError f z) volume :=
    TfcTf000.AlphaZero.fixedTrial_zero_near_integrable (N := 3) (by decide) hf h2 hlin
  have hneg : Integrable (fun z : X => TfcTf000.AlphaZero.criticalNearKernel 3 0 (-z) *
      TfcTf000.AlphaZero.translationError f (-z)) volume :=
    hI.comp_neg
  refine hneg.congr ?_
  have hne : ∀ᵐ z ∂volume, z ≠ (0 : X) := volume.ae_ne (0 : X)
  filter_upwards [hne] with z hz0
  have htr : TfcTf000.AlphaZero.translationError f (-z) = Tf093E.inc f z := by
    unfold TfcTf000.AlphaZero.translationError TfcTf000.massL2 TfcTf000.translate Tf093E.inc
    congr 1; funext x
    simp only [Pi.sub_apply, sub_neg_eq_add, sq_abs]
    ring
  rw [htr]
  unfold TfcTf000.AlphaZero.criticalNearKernel Tf093E.nr Tf093E.kernel
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  by_cases h1 : ‖z‖ < 1
  · have hm : -z ∈ Metric.ball (0 : X) 1 := by simpa [Metric.mem_ball, norm_neg] using h1
    rw [indicator_of_mem hm, if_pos ⟨hpos, h1⟩, norm_neg]
    norm_num
  · have hm : -z ∉ Metric.ball (0 : X) 1 := by simpa [Metric.mem_ball, norm_neg] using h1
    rw [indicator_of_notMem hm, zero_mul, if_neg (fun h => h1 h.2)]

lemma nice_B : Nice B := by
  rw [← ballTrial_three]
  refine nice_of_linear (TfcTf000.AlphaZero.ballTrial_measurable 3)
    (TfcTf000.AlphaZero.ballTrial_memLp 3 2) ⟨R, .of_forall fun x hx => ?_⟩
    (TfcTf000.AlphaZero.ballTrial_translationError_linear (N := 3) (by decide))
  rw [ballTrial_three]
  unfold B
  rw [if_neg (not_lt.mpr hx.le)]

lemma nice_B_add_H₀ : Nice (fun x => B x + H₀ x) := by
  rw [B_add_H₀_eq_scaledBall]
  have hk : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  refine nice_of_linear (TfcTf000.AlphaZero.scaledBall_measurable 3 _)
    (TfcTf000.AlphaZero.scaledBall_memLp 3 _ 2)
    ⟨(2 : ℝ) ^ ((1 : ℝ) / 3) * R, .of_forall fun x hx => ?_⟩
    (TfcTf000.AlphaZero.scaledBall_translationError_linear (N := 3) (by decide) hk)
  unfold TfcTf000.AlphaZero.scaledBall TfcTf000.ballIndicator
  rw [unitRadius_three]
  have hm : x ∉ Metric.ball (0 : X) ((2 : ℝ) ^ ((1 : ℝ) / 3) * R) := by
    simpa [Metric.mem_ball] using hx.le
  rw [indicator_of_notMem hm]

lemma nice_H₀ : Nice H₀ := by
  have heq : H₀ = fun x => (B x + H₀ x) - B x := by funext x; ring
  rw [heq]
  exact nice_B_add_H₀.sub nice_B

/-- Bridge between J and criticalForm for measurable L1/L2 functions with linear translationError. -/
lemma J_eq_criticalForm {f : X → ℝ} (hf : Measurable f) (h2 : MemLp f 2 volume)
    (hsupp : ∃ R₀, Tf093E.supp f R₀) {K₀ : ℝ}
    (hlin : ∀ z, TfcTf000.AlphaZero.translationError f z ≤ K₀ * ‖z‖) :
    J f = TfcTf000.AlphaZero.criticalForm f := by
  have hnice := nice_of_linear hf h2 hsupp hlin
  rw [hnice.J_expanded]
  unfold TfcTf000.AlphaZero.criticalForm
  rw [firstCoefficient_three, sphereCoefficient_three]
  have hmass : TfcTf000.massL2 f = area f := by
    unfold TfcTf000.massL2 area TfcTf000.lebesgue
    congr 1; funext x; exact sq_abs (f x)
  have hnear : TfcTf000.AlphaZero.nearTranslationIntegral 0 f = ∫ z, Tf093E.nr 1 f z := by
    unfold TfcTf000.AlphaZero.nearTranslationIntegral
    change (∫ z, TfcTf000.AlphaZero.criticalNearKernel 3 0 z *
      TfcTf000.AlphaZero.translationError f z) = _
    rw [← integral_neg_eq_self _ volume]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0 : X)] with z hz0
    have htr : TfcTf000.AlphaZero.translationError f (-z) = Tf093E.inc f z := by
      unfold TfcTf000.AlphaZero.translationError TfcTf000.massL2 TfcTf000.translate Tf093E.inc
      congr 1; funext x; simp only [Pi.sub_apply, sub_neg_eq_add, sq_abs]; ring
    rw [htr]
    unfold TfcTf000.AlphaZero.criticalNearKernel Tf093E.nr Tf093E.kernel
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    by_cases h1 : ‖z‖ < 1
    · have hm : -z ∈ Metric.ball (0 : X) 1 := by simpa [Metric.mem_ball, norm_neg] using h1
      rw [indicator_of_mem hm, if_pos ⟨hpos, h1⟩, norm_neg]
      norm_num
    · have hm : -z ∉ Metric.ball (0 : X) 1 := by simpa [Metric.mem_ball, norm_neg] using h1
      rw [indicator_of_notMem hm, zero_mul, if_neg (fun h => h1 h.2)]
  have hfar : TfcTf000.AlphaZero.farCorrelationIntegral 0 f = ∫ z, Tf093E.fr 1 f z := by
    unfold TfcTf000.AlphaZero.farCorrelationIntegral
    change (∫ z, TfcTf000.AlphaZero.criticalFarKernel 3 0 z *
      TfcTf000.AlphaZero.correlation f z) = _
    rw [← integral_neg_eq_self _ volume]
    have hsphere : (volume : Measure X) (Metric.sphere (0 : X) 1) = 0 :=
      Measure.addHaar_sphere (volume : Measure X) (0 : X) 1
    have hset : {z : X | ¬‖z‖ ≠ 1} = Metric.sphere (0 : X) 1 := by
      ext z; simp [Metric.mem_sphere]
    have hae : ∀ᵐ z ∂(volume : Measure X), ‖z‖ ≠ 1 := by
      rw [ae_iff, hset]; exact hsphere
    apply integral_congr_ae
    filter_upwards [hae] with z hz1
    have hcr : TfcTf000.AlphaZero.correlation f (-z) = Tf093E.corr f z := by
      unfold TfcTf000.AlphaZero.correlation Tf093E.corr TfcTf000.lebesgue
      congr 1; funext x; simp [sub_neg_eq_add]
    rw [hcr]
    unfold TfcTf000.AlphaZero.criticalFarKernel Tf093E.fr Tf093E.kernel
    by_cases h1 : 1 < ‖z‖
    · have hm : -z ∈ (Metric.ball (0 : X) 1)ᶜ := by
        simpa [Metric.mem_ball, norm_neg] using h1.le
      simp [indicator_of_mem hm, h1, norm_neg]
    · have hlt : ‖z‖ < 1 := lt_of_le_of_ne (not_lt.mp h1) hz1
      have hm : -z ∉ (Metric.ball (0 : X) 1)ᶜ := by
        simpa [Metric.mem_ball, norm_neg] using hlt
      simp [indicator_of_notMem hm, h1]
  rw [hmass, hnear, hfar]

/-- Goal 1: C > 0 via disjointness of B and H₀. -/
lemma C_pos : 0 < C := by
  have hC : C = bilin B H₀ := BJ_eq_bilin nice_B nice_H₀
  rw [hC]
  unfold bilin
  have hprod : (∫ x : X, B x * H₀ x) = 0 := by
    simp_rw [B_mul_H₀, integral_zero]
  have hB0 : ∀ x, 0 ≤ B x := fun x => by unfold B; split_ifs <;> norm_num
  have hH0 : ∀ x, 0 ≤ H₀ x := fun x => by unfold H₀; split_ifs <;> norm_num
  have hcc_nn : ∀ z, 0 ≤ corrCross B H₀ z := fun z =>
    integral_nonneg fun x => mul_nonneg (hB0 x) (hH0 (x + z))
  have hcc_nn' : ∀ z, 0 ≤ corrCross H₀ B z := fun z =>
    integral_nonneg fun x => mul_nonneg (hH0 x) (hB0 (x + z))
  have hfr_nn : 0 ≤ ∫ z : X, frCross B H₀ z := by
    apply integral_nonneg
    intro z
    unfold frCross
    split_ifs
    · exact mul_nonneg (Tf093E.kpos z) (hcc_nn z)
    · exact le_rfl
  have hnr_eq : ∀ z, -nrCross B H₀ z =
      if 0 < ‖z‖ ∧ ‖z‖ < 1 then Tf093E.kernel z * (corrCross B H₀ z + corrCross H₀ B z) else 0 := by
    intro z
    unfold nrCross
    split_ifs
    · have hi : -incCross B H₀ z = corrCross B H₀ z + corrCross H₀ B z := by
        unfold incCross corrCross
        have h1 : Integrable (fun x => B x * H₀ (x + z)) volume :=
          nice_B.mem.integrable_mul
            (nice_H₀.mem.comp_measurePreserving (measurePreserving_add_right volume z))
        have h2 : Integrable (fun x => H₀ x * B (x + z)) volume :=
          nice_H₀.mem.integrable_mul
            (nice_B.mem.comp_measurePreserving (measurePreserving_add_right volume z))
        rw [← integral_neg, ← integral_add h1 h2]
        congr 1; funext x
        have hxz := B_mul_H₀ (x + z)
        have hx := B_mul_H₀ x
        nlinarith
      rw [← mul_neg, hi]
    · ring
  have hneg_int : Integrable (fun z => -nrCross B H₀ z) volume :=
    (nrCross_integrable nice_B nice_H₀).neg
  have hneg_nn : ∀ z, 0 ≤ -nrCross B H₀ z := by
    intro z; rw [hnr_eq z]
    split_ifs
    · exact mul_nonneg (Tf093E.kpos z) (add_nonneg (hcc_nn z) (hcc_nn' z))
    · exact le_rfl
  -- Exhibit a ball of z with 0 < ‖z‖ < 1 where corrCross B H₀ z > 0.
  let e0 : X := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have h2 : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  let r0 : ℝ := min (1 / 4) (min (R / 4) (((2 : ℝ) ^ ((1 : ℝ) / 3) - 1) * R / 4))
  have hr0 : 0 < r0 := by
    dsimp [r0]
    refine lt_min (by norm_num) (lt_min (by linarith [R_pos]) ?_)
    have : 0 < (2 : ℝ) ^ ((1 : ℝ) / 3) - 1 := sub_pos.mpr h2
    have hR := R_pos
    positivity
  have hr0_1 : r0 ≤ 1 / 4 := min_le_left _ _
  have hr0_R : r0 ≤ R / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr0_shell : r0 ≤ ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1) * R / 4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  let x0 : X := (R - r0) • e0
  let z0 : X := (2 * r0) • e0
  have hx0_norm : ‖x0‖ = R - r0 := by
    rw [norm_smul, he0, mul_one, Real.norm_of_nonneg (by linarith)]
  have hz0_norm : ‖z0‖ = 2 * r0 := by
    rw [norm_smul, he0, mul_one, Real.norm_of_nonneg (by linarith)]
  have hxz0_norm : ‖x0 + z0‖ = R + r0 := by
    have : x0 + z0 = (R + r0) • e0 := by
      dsimp [x0, z0]; rw [← add_smul]; congr 1; ring
    rw [this, norm_smul, he0, mul_one, Real.norm_of_nonneg (by linarith [R_pos])]
  have hv_pos : 0 < volume.real (Metric.ball x0 (r0 / 4)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x0 (by positivity)).ne' measure_ball_lt_top.ne
  have hvz_pos : 0 < volume.real (Metric.ball z0 (r0 / 4)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume z0 (by positivity)).ne' measure_ball_lt_top.ne
  have hlow_z : ∀ z ∈ Metric.ball z0 (r0 / 4),
      (9 * r0 / 4) ^ (-(3 : ℝ)) * volume.real (Metric.ball x0 (r0 / 4)) ≤ -nrCross B H₀ z := by
    intro z hz
    have hdz : ‖z - z0‖ < r0 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hz_hi : ‖z‖ < 9 * r0 / 4 := by
      have := norm_le_norm_add_norm_sub' z z0
      linarith
    have hz_lo : 7 * r0 / 4 < ‖z‖ := by
      have := norm_sub_norm_le z0 z
      rw [norm_sub_rev] at this
      linarith
    have hz_in : 0 < ‖z‖ ∧ ‖z‖ < 1 := ⟨by linarith, by linarith⟩
    rw [hnr_eq z, if_pos hz_in]
    have hk_low : (9 * r0 / 4) ^ (-(3 : ℝ)) ≤ Tf093E.kernel z := by
      unfold Tf093E.kernel
      exact Real.rpow_le_rpow_of_nonpos hz_in.1 hz_hi.le (by norm_num)
    have hcc_low : volume.real (Metric.ball x0 (r0 / 4)) ≤ corrCross B H₀ z := by
      have h1 : Integrable (fun x => B x * H₀ (x + z)) volume :=
        nice_B.mem.integrable_mul
          (nice_H₀.mem.comp_measurePreserving (measurePreserving_add_right volume z))
      have h2 : Integrable ((Metric.ball x0 (r0 / 4)).indicator (fun _ => (1 : ℝ))) volume :=
        (integrable_indicator_iff measurableSet_ball).mpr
          (integrableOn_const measure_ball_lt_top.ne)
      calc
        volume.real (Metric.ball x0 (r0 / 4)) =
            ∫ x, (Metric.ball x0 (r0 / 4)).indicator (fun _ => (1 : ℝ)) x := by
          rw [integral_indicator_const (1 : ℝ) measurableSet_ball, smul_eq_mul, mul_one]
        _ ≤ corrCross B H₀ z := by
          refine integral_mono h2 h1 fun x => ?_
          by_cases hx : x ∈ Metric.ball x0 (r0 / 4)
          · rw [indicator_of_mem hx]
            have hdx : ‖x - x0‖ < r0 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
            have hx_hi : ‖x‖ < R := by
              have := norm_le_norm_add_norm_sub' x x0
              linarith
            have hdxz : ‖(x + z) - (x0 + z0)‖ < r0 / 2 := by
              have : (x + z) - (x0 + z0) = (x - x0) + (z - z0) := by abel
              rw [this]
              exact (norm_add_le _ _).trans_lt (by linarith)
            have hxz_lo : R ≤ ‖x + z‖ := by
              have := norm_sub_norm_le (x0 + z0) (x + z)
              rw [norm_sub_rev] at this
              linarith
            have hxz_hi : ‖x + z‖ < (2 : ℝ) ^ ((1 : ℝ) / 3) * R := by
              have := norm_le_norm_add_norm_sub' (x + z) (x0 + z0)
              linarith
            rw [B, H₀, ite_eq_left hx_hi, ite_eq_left ⟨hxz_lo, hxz_hi⟩, mul_one]
          · rw [indicator_of_notMem hx]
            exact mul_nonneg (hB0 x) (hH0 (x + z))
    have hsum : volume.real (Metric.ball x0 (r0 / 4)) ≤ corrCross B H₀ z + corrCross H₀ B z := by
      linarith [hcc_nn' z]
    exact mul_le_mul hk_low hsum hv_pos.le (Tf093E.kpos z)
  let c0 := (9 * r0 / 4) ^ (-(3 : ℝ)) * volume.real (Metric.ball x0 (r0 / 4))
  have hc0 : 0 < c0 := mul_pos (Real.rpow_pos_of_pos (by positivity) _) hv_pos
  have hdom_ball : Integrable ((Metric.ball z0 (r0 / 4)).indicator (fun _ => c0)) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have hnr_pos : 0 < ∫ z : X, -nrCross B H₀ z := by
    have hle : c0 * volume.real (Metric.ball z0 (r0 / 4)) ≤ ∫ z : X, -nrCross B H₀ z := by
      calc
        c0 * volume.real (Metric.ball z0 (r0 / 4)) =
            ∫ z, (Metric.ball z0 (r0 / 4)).indicator (fun _ => c0) z := by
          rw [integral_indicator_const c0 measurableSet_ball, smul_eq_mul, mul_comm]
        _ ≤ ∫ z : X, -nrCross B H₀ z := by
          refine integral_mono hdom_ball hneg_int fun z => ?_
          by_cases hz : z ∈ Metric.ball z0 (r0 / 4)
          · rw [indicator_of_mem hz]; exact hlow_z z hz
          · rw [indicator_of_notMem hz]; exact hneg_nn z
    exact lt_of_lt_of_le (mul_pos hc0 hvz_pos) hle
  have hnr_neg : (∫ z : X, nrCross B H₀ z) < 0 := by
    rw [integral_neg] at hnr_pos
    linarith
  rw [hprod, mul_zero, zero_sub]
  have h1 : 0 < -(∫ z : X, nrCross B H₀ z) / (2 * σ) :=
    div_pos (neg_pos.mpr hnr_neg) (mul_pos two_pos σ_pos)
  rw [neg_div] at h1
  have h2 : 0 ≤ (∫ z : X, frCross B H₀ z) / σ := div_nonneg hfr_nn σ_pos.le
  linarith

/-- Exact annulus integral of ‖z‖^(-3) in R^3 via Tf027's cutoffBallIntegral_exact. -/
lemma annulus_kernel_integral {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) :
    Integrable ({z : X | r₁ < ‖z‖ ∧ ‖z‖ < r₂}.indicator Tf093E.kernel) volume ∧
    (∫ z : X, {z : X | r₁ < ‖z‖ ∧ ‖z‖ < r₂}.indicator Tf093E.kernel z) =
      σ * Real.log (r₂ / r₁) := by
  have heq : {z : X | r₁ < ‖z‖ ∧ ‖z‖ < r₂}.indicator Tf093E.kernel =
      TfcTf000.AlphaZero.cutoffBallIntegrand 3 r₂ r₁ (0 : X) := by
    funext z
    unfold TfcTf000.AlphaZero.cutoffBallIntegrand Tf093E.kernel
    by_cases h : r₁ < ‖z‖ ∧ ‖z‖ < r₂
    · have hm1 : z ∈ {z : X | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := h
      have hm2 : z ∈ {z : X | r₁ < ‖z‖ ∧ ‖(0 : X) - z‖ < r₂} := by
        simpa [zero_sub, norm_neg] using h
      rw [indicator_of_mem hm1, indicator_of_mem hm2]
      norm_num
    · have hm1 : z ∉ {z : X | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := h
      have hm2 : z ∉ {z : X | r₁ < ‖z‖ ∧ ‖(0 : X) - z‖ < r₂} := by
        simpa [zero_sub, norm_neg] using h
      rw [indicator_of_notMem hm1, indicator_of_notMem hm2]
  rw [heq]
  refine ⟨TfcTf000.AlphaZero.cutoffBallIntegrand_integrable hr₁ (0 : X), ?_⟩
  change TfcTf000.AlphaZero.cutoffBallIntegral 3 r₂ r₁ (0 : X) = _
  have h0lt : ‖(0 : X)‖ < r₂ := by simpa [norm_zero] using hr₁.trans h12
  have hclear : r₁ < r₂ - ‖(0 : X)‖ := by simpa [norm_zero, sub_zero] using h12
  have h := TfcTf000.AlphaZero.cutoffBallIntegral_exact (N := 3) (by decide)
    (hr₁.trans h12) hr₁ h0lt hclear
  rw [h, sphereCoefficient_three, norm_zero, zero_pow (by decide), sub_zero,
    Real.log_pow, Real.log_div (hr₁.trans h12).ne' hr₁.ne']
  push_cast
  ring

/-- Exact scaling law of J under dilation a d for any d > 0, a > 0, and Nice f. -/
lemma J_dilation_exact {f : X → ℝ} (hf : Nice f) {a d : ℝ} (hd : 0 < d) :
    Nice (Tf093E.dilation a d f) ∧
    J (Tf093E.dilation a d f) = (a ^ 2 / d ^ 3) * (J f - area f * Real.log d) := by
  have hmem : MemLp (Tf093E.dilation a d f) 2 volume := by
    unfold Tf093E.dilation
    have hsmul : MemLp (fun x : X => f (d • x)) 2 volume := by
      have hm : AEStronglyMeasurable (fun x : X => f (d • x)) volume :=
        hf.mem.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure X)) hd.ne')
      exact (memLp_two_iff_integrable_sq hm).mpr (hf.mem.integrable_sq.comp_smul hd.ne')
    exact hsmul.const_mul a
  have hsupp : ∃ R₀, Tf093E.supp (Tf093E.dilation a d f) R₀ := by
    obtain ⟨R₁, hR₁⟩ := hf.supp
    refine ⟨max 0 R₁ / d, ?_⟩
    have hqmp := Measure.quasiMeasurePreserving_smul (μ := (volume : Measure X)) hd.ne'
    filter_upwards [hqmp.ae hR₁] with x hx hgt
    unfold Tf093E.dilation
    have hnorm : R₁ < ‖d • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hd.le]
      have h1 : max 0 R₁ < d * ‖x‖ := (div_lt_iff₀' hd).mp hgt
      exact (le_max_right 0 R₁).trans_lt h1
    rw [hx hnorm, mul_zero]
  have hscale_J : Integrable (Tf093E.nr d f) volume ∧ Integrable (Tf093E.fr d f) volume ∧
      -(∫ w, Tf093E.nr d f w) / (2 * σ) + (∫ w, Tf093E.fr d f w) / σ =
        -(∫ w, Tf093E.nr 1 f w) / (2 * σ) + (∫ w, Tf093E.fr 1 f w) / σ -
          area f * Real.log d := by
    rcases lt_trichotomy d 1 with hd1 | rfl | hd1
    · -- Case 0 < d < 1
      obtain ⟨hann_int, hann_val⟩ := annulus_kernel_integral hd hd1
      have hhs : (volume : Measure X) (Metric.sphere (0 : X) d) = 0 :=
        Measure.addHaar_sphere (volume : Measure X) (0 : X) d
      have haed : ∀ᵐ w ∂(volume : Measure X), ‖w‖ ≠ d := by
        rw [ae_iff, show {w : X | ¬‖w‖ ≠ d} = Metric.sphere (0 : X) d by
          ext w; simp [Metric.mem_sphere]]
        exact hhs
      have hhs1 : (volume : Measure X) (Metric.sphere (0 : X) 1) = 0 :=
        Measure.addHaar_sphere (volume : Measure X) (0 : X) 1
      have hae1 : ∀ᵐ w ∂(volume : Measure X), ‖w‖ ≠ 1 := by
        rw [ae_iff, show {w : X | ¬‖w‖ ≠ 1} = Metric.sphere (0 : X) 1 by
          ext w; simp [Metric.mem_sphere]]
        exact hhs1
      have hnr_d : Integrable (Tf093E.nr d f) volume := by
        refine hf.near.mono' (Tf093E.nr_meas hf.mem.aestronglyMeasurable d) (.of_forall fun w => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Tf093E.nr_nn f d w)]
        unfold Tf093E.nr
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; exact h2 ⟨h1.1, h1.2.trans hd1⟩
        · exact mul_nonneg (Tf093E.kpos w) (integral_nonneg fun _ => sq_nonneg _)
        · exact le_rfl
      have hfr_diff : Integrable (fun w => Tf093E.fr d f w - Tf093E.fr 1 f w) volume := by
        have hdom : Integrable (fun w => area f *
            {z : X | d < ‖z‖ ∧ ‖z‖ < 1}.indicator Tf093E.kernel w) volume :=
          hann_int.const_mul (area f)
        refine hdom.mono' ((Tf093E.fr_meas hf.mem.aestronglyMeasurable d).sub
          (Tf093E.fr_meas hf.mem.aestronglyMeasurable 1)) ?_
        filter_upwards [hae1] with w hw1
        rw [Real.norm_eq_abs]
        unfold Tf093E.fr
        by_cases h1 : 1 < ‖w‖
        · have hdw : d < ‖w‖ := hd1.trans h1
          simp only [h1, hdw, ite_true, sub_self, abs_zero]
          have hA : 0 ≤ area f := integral_nonneg fun _ => sq_nonneg _
          exact mul_nonneg hA (indicator_nonneg (fun z _ => Tf093E.kpos z) w)
        · have hwlt : ‖w‖ < 1 := lt_of_le_of_ne (not_lt.mp h1) hw1
          by_cases hdw : d < ‖w‖
          · have hm : w ∈ {z : X | d < ‖z‖ ∧ ‖z‖ < 1} := ⟨hdw, hwlt⟩
            simp only [hdw, h1, ite_true, ite_false, sub_zero, indicator_of_mem hm,
              abs_mul, abs_of_nonneg (Tf093E.kpos w)]
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (Tf093E.corr_le hf.mem w) (Tf093E.kpos w)
          · simp only [hdw, h1, ite_false, sub_self, abs_zero]
            have hA : 0 ≤ area f := integral_nonneg fun _ => sq_nonneg _
            exact mul_nonneg hA (indicator_nonneg (fun z _ => Tf093E.kpos z) w)
      have hfr_d : Integrable (Tf093E.fr d f) volume := by
        apply (hfr_diff.add hf.fr_int).congr
        exact .of_forall fun w => by simp
      refine ⟨hnr_d, hfr_d, ?_⟩
      have hcomb : (fun w => -(Tf093E.nr d f w - Tf093E.nr 1 f w) / (2 * σ) +
          (Tf093E.fr d f w - Tf093E.fr 1 f w) / σ) =ᵐ[volume]
          fun w => (area f / σ) * {z : X | d < ‖z‖ ∧ ‖z‖ < 1}.indicator Tf093E.kernel w := by
        filter_upwards [haed, hae1] with w hwd hw1
        unfold Tf093E.nr Tf093E.fr
        by_cases h1 : 1 < ‖w‖
        · have hdw : d < ‖w‖ := hd1.trans h1
          have hnm : w ∉ {z : X | d < ‖z‖ ∧ ‖z‖ < 1} := fun h => h1.not_ge h.2.le
          simp [h1, hdw, not_lt.mpr h1.le, not_lt.mpr hdw.le, indicator_of_notMem hnm]
        · have hwlt : ‖w‖ < 1 := lt_of_le_of_ne (not_lt.mp h1) hw1
          by_cases hdw : d < ‖w‖
          · have hm : w ∈ {z : X | d < ‖z‖ ∧ ‖z‖ < 1} := ⟨hdw, hwlt⟩
            have hpos : 0 < ‖w‖ := hd.trans hdw
            rw [ite_eq_right (fun h => hdw.not_ge h.2.le), ite_eq_left ⟨hpos, hwlt⟩,
              ite_eq_left hdw, ite_eq_right h1, indicator_of_mem hm, Tf093E.inc_eq hf.mem w]
            change -(0 - Tf093E.kernel w * (2 * area f - 2 * Tf093E.corr f w)) / (2 * σ) +
              (Tf093E.kernel w * Tf093E.corr f w - 0) / σ = _
            have hσ := σ_pos.ne'
            field_simp [hσ]
            ring
          · have hwlt_d : ‖w‖ < d := lt_of_le_of_ne (not_lt.mp hdw) hwd
            have hnm : w ∉ {z : X | d < ‖z‖ ∧ ‖z‖ < 1} := fun h => hdw h.1
            by_cases hpos : 0 < ‖w‖
            · simp [hpos, hwlt_d, hwlt, hdw, h1]
            · simp [hpos, hdw, h1]
      have hL1 : Integrable (fun w => -(Tf093E.nr d f w - Tf093E.nr 1 f w) / (2 * σ)) volume :=
        (hnr_d.sub hf.near).neg.div_const (2 * σ)
      have hL2 : Integrable (fun w => (Tf093E.fr d f w - Tf093E.fr 1 f w) / σ) volume :=
        hfr_diff.div_const σ
      have hIeq := integral_congr_ae hcomb
      rw [integral_add hL1 hL2, integral_div, integral_neg, integral_sub hnr_d hf.near,
        integral_div, integral_sub hfr_d hf.fr_int,
        integral_const_mul, hann_val, one_div, Real.log_inv] at hIeq
      have hσ := σ_pos.ne'
      have : (area f / σ) * (σ * -Real.log d) = -(area f * Real.log d) := by
        field_simp [hσ]
      rw [this] at hIeq
      field_simp [hσ] at hIeq ⊢
      linarith
    · -- Case d = 1
      refine ⟨hf.near, hf.fr_int, ?_⟩
      simp
    · -- Case 1 < d
      obtain ⟨hann_int, hann_val⟩ := annulus_kernel_integral zero_lt_one hd1
      have hhs : (volume : Measure X) (Metric.sphere (0 : X) d) = 0 :=
        Measure.addHaar_sphere (volume : Measure X) (0 : X) d
      have haed : ∀ᵐ w ∂(volume : Measure X), ‖w‖ ≠ d := by
        rw [ae_iff, show {w : X | ¬‖w‖ ≠ d} = Metric.sphere (0 : X) d by
          ext w; simp [Metric.mem_sphere]]
        exact hhs
      have hhs1 : (volume : Measure X) (Metric.sphere (0 : X) 1) = 0 :=
        Measure.addHaar_sphere (volume : Measure X) (0 : X) 1
      have hae1 : ∀ᵐ w ∂(volume : Measure X), ‖w‖ ≠ 1 := by
        rw [ae_iff, show {w : X | ¬‖w‖ ≠ 1} = Metric.sphere (0 : X) 1 by
          ext w; simp [Metric.mem_sphere]]
        exact hhs1
      have hnr_d : Integrable (Tf093E.nr d f) volume :=
        (Tf093E.total_err hd1.le hf.near (Tf093E.nr_meas hf.mem.aestronglyMeasurable d)
          (Tf093E.nr_err hf.mem hd1.le)).1
      have hfr_d : Integrable (Tf093E.fr d f) volume :=
        (Tf093E.total_err hd1.le hf.fr_int (Tf093E.fr_meas hf.mem.aestronglyMeasurable d)
          (Tf093E.fr_err hf.mem hd1.le)).1
      refine ⟨hnr_d, hfr_d, ?_⟩
      have hcomb : (fun w => -(Tf093E.nr d f w - Tf093E.nr 1 f w) / (2 * σ) +
          (Tf093E.fr d f w - Tf093E.fr 1 f w) / σ) =ᵐ[volume]
          fun w => -(area f / σ) * {z : X | 1 < ‖z‖ ∧ ‖z‖ < d}.indicator Tf093E.kernel w := by
        filter_upwards [haed, hae1] with w hwd hw1
        unfold Tf093E.nr Tf093E.fr
        by_cases hdw : d < ‖w‖
        · have h1 : 1 < ‖w‖ := hd1.trans hdw
          have hnm : w ∉ {z : X | 1 < ‖z‖ ∧ ‖z‖ < d} := fun h => hdw.not_ge h.2.le
          simp [h1, hdw, not_lt.mpr h1.le, not_lt.mpr hdw.le, indicator_of_notMem hnm]
        · have hwlt_d : ‖w‖ < d := lt_of_le_of_ne (not_lt.mp hdw) hwd
          by_cases h1 : 1 < ‖w‖
          · have hm : w ∈ {z : X | 1 < ‖z‖ ∧ ‖z‖ < d} := ⟨h1, hwlt_d⟩
            have hpos : 0 < ‖w‖ := zero_lt_one.trans h1
            rw [ite_eq_left ⟨hpos, hwlt_d⟩, ite_eq_right (fun h => h1.not_ge h.2.le),
              ite_eq_right hdw, ite_eq_left h1, indicator_of_mem hm, Tf093E.inc_eq hf.mem w]
            change -(Tf093E.kernel w * (2 * area f - 2 * Tf093E.corr f w) - 0) / (2 * σ) +
              (0 - Tf093E.kernel w * Tf093E.corr f w) / σ = _
            have hσ := σ_pos.ne'
            field_simp [hσ]
            ring
          · have hwlt1 : ‖w‖ < 1 := lt_of_le_of_ne (not_lt.mp h1) hw1
            have hnm : w ∉ {z : X | 1 < ‖z‖ ∧ ‖z‖ < d} := fun h => h1 h.1
            by_cases hpos : 0 < ‖w‖
            · simp [hpos, hwlt_d, hwlt1, hdw, h1]
            · simp [hpos, hdw, h1]
      have hL1 : Integrable (fun w => -(Tf093E.nr d f w - Tf093E.nr 1 f w) / (2 * σ)) volume :=
        (hnr_d.sub hf.near).neg.div_const (2 * σ)
      have hL2 : Integrable (fun w => (Tf093E.fr d f w - Tf093E.fr 1 f w) / σ) volume :=
        (hfr_d.sub hf.fr_int).div_const σ
      have hIeq := integral_congr_ae hcomb
      rw [integral_add hL1 hL2, integral_div, integral_neg, integral_sub hnr_d hf.near,
        integral_div, integral_sub hfr_d hf.fr_int,
        integral_const_mul, hann_val, div_one] at hIeq
      have hσ := σ_pos.ne'
      have : -(area f / σ) * (σ * Real.log d) = -(area f * Real.log d) := by
        field_simp [hσ]
      rw [this] at hIeq
      field_simp [hσ] at hIeq ⊢
      linarith
  obtain ⟨hnr_d, hfr_d, hdiff_eq⟩ := hscale_J
  have hdnr : Integrable (Tf093E.nr 1 (Tf093E.dilation a d f)) volume := by
    rw [Tf093E.nr_dil hd]
    exact (hnr_d.comp_smul hd.ne').const_mul (a ^ 2)
  have hnice_dil : Nice (Tf093E.dilation a d f) := ⟨hmem, hdnr, hsupp⟩
  refine ⟨hnice_dil, ?_⟩
  rw [hnice_dil.J_expanded, hf.J_expanded, Tf093E.nr_dil hd, Tf093E.fr_dil hd,
    integral_const_mul, integral_const_mul, Tf093E.swap_scale hd (Tf093E.nr d f),
    Tf093E.swap_scale hd (Tf093E.fr d f), area_eq_tf082, Tf093E.A_dil hd]
  change κ * (a ^ 2 / d ^ 3 * area f) -
      a ^ 2 * ((d ^ 3)⁻¹ * ∫ w, Tf093E.nr d f w) / (2 * σ) +
      a ^ 2 * ((d ^ 3)⁻¹ * ∫ w, Tf093E.fr d f w) / σ = _
  have hcalc : κ * (a ^ 2 / d ^ 3 * area f) -
      a ^ 2 * ((d ^ 3)⁻¹ * ∫ w, Tf093E.nr d f w) / (2 * σ) +
      a ^ 2 * ((d ^ 3)⁻¹ * ∫ w, Tf093E.fr d f w) / σ =
      (a ^ 2 / d ^ 3) * (κ * area f + (-(∫ w, Tf093E.nr d f w) / (2 * σ) +
        (∫ w, Tf093E.fr d f w) / σ)) := by ring
  rw [hcalc, hdiff_eq]
  ring

/-- Restore as a Tf093E.dilation, and its exact identities for bounded compactly supported Nice g. -/
lemma restore_eq_dilation (g : X → ℝ) :
    let b := area g
    let d := Real.exp ((-2 / 3) * (Ent g / b - Real.log b / 2))
    restore g = Tf093E.dilation (d ^ ((3 : ℝ) / 2) / Real.sqrt b) d g := by
  intro b d
  funext x
  unfold restore Tf093E.dilation
  dsimp only [b, d]
  ring

lemma restore_props {g : X → ℝ} (hg : Nice g) (hnn : ∀ x, 0 ≤ g x)
    (hb : 0 < area g) (hEnt : Integrable (fun x => (g x) ^ 2 * Real.log (g x)) volume)
    (hM : Integrable (fun x => (g x * Real.log (g x)) ^ 2) volume) :
    A (restore g) ∧
    J (restore g) = J g / area g + (2 / 3) * (Ent g / area g - Real.log (area g) / 2) ∧
    M (restore g) = M g / area g - (Ent g / area g) ^ 2 := by
  set b := area g
  set d := Real.exp ((-2 / 3) * (Ent g / b - Real.log b / 2))
  set a := d ^ ((3 : ℝ) / 2) / Real.sqrt b
  have hd : 0 < d := Real.exp_pos _
  have hsqb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have ha : 0 < a := div_pos (Real.rpow_pos_of_pos hd _) hsqb
  have ha2d3 : a ^ 2 / d ^ 3 = 1 / b := by
    dsimp [a]
    rw [div_pow, Real.sq_sqrt hb.le, ← Real.rpow_natCast (d ^ ((3 : ℝ) / 2)),
      ← Real.rpow_mul hd.le]
    norm_num
    have hd3 : d ^ 3 ≠ 0 := (pow_pos hd 3).ne'
    field_simp [hd3, hb.ne']
  have hlogd : Real.log d = (-2 / 3) * (Ent g / b - Real.log b / 2) := Real.log_exp _
  have hloga : Real.log a = -(Ent g / b) := by
    dsimp [a]
    rw [Real.log_div (Real.rpow_pos_of_pos hd _).ne' hsqb.ne',
      Real.log_rpow hd, Real.log_sqrt hb.le, hlogd]
    ring
  have hrest : restore g = Tf093E.dilation a d g := restore_eq_dilation g
  obtain ⟨hnice_r, hJ_r⟩ := J_dilation_exact hg (a := a) hd
  rw [← hrest] at hnice_r hJ_r
  have harea_r : area (restore g) = 1 := by
    rw [hrest, area_eq_tf082, Tf093E.A_dil hd, ha2d3]
    change (1 / b) * b = 1
    field_simp [hb.ne']
  have hEnt_int : Integrable (fun x => Tf093E.ent (a * g x)) volume ∧
      (∫ x, Tf093E.ent (a * g x)) = a ^ 2 * (Ent g + Real.log a * b) := by
    simp_rw [Tf093E.scale_ent ha]
    have hE' : Integrable (fun x => Tf093E.ent (g x)) volume := hEnt
    have hA' : Integrable (fun x => Real.log a * (g x) ^ 2) volume :=
      hg.mem.integrable_sq.const_mul (Real.log a)
    refine ⟨(hE'.add hA').const_mul (a ^ 2), ?_⟩
    rw [integral_const_mul, integral_add hE' hA', integral_const_mul]
    rfl
  have hEnt_r : Ent (restore g) = 0 := by
    rw [hrest]
    unfold Ent Tf093E.dilation
    change (∫ x, Tf093E.ent (a * g (d • x))) = 0
    rw [Tf093E.swap_scale hd (fun x => Tf093E.ent (a * g x)), hEnt_int.2, hloga]
    have hbne := hb.ne'
    field_simp [hbne]
    ring
  have hM_int : Integrable (fun x => Tf093E.mom (a * g x)) volume ∧
      (∫ x, Tf093E.mom (a * g x)) =
        a ^ 2 * (M g + 2 * Real.log a * Ent g + (Real.log a) ^ 2 * b) := by
    simp_rw [Tf093E.scale_mom ha]
    have hM' : Integrable (fun x => Tf093E.mom (g x)) volume := hM
    have hE' : Integrable (fun x => 2 * Real.log a * Tf093E.ent (g x)) volume :=
      hEnt.const_mul (2 * Real.log a)
    have hME : Integrable (fun x => Tf093E.mom (g x) + 2 * Real.log a * Tf093E.ent (g x)) volume :=
      hM'.add hE'
    have hA' : Integrable (fun x => (Real.log a) ^ 2 * (g x) ^ 2) volume :=
      hg.mem.integrable_sq.const_mul ((Real.log a) ^ 2)
    refine ⟨(hME.add hA').const_mul (a ^ 2), ?_⟩
    rw [integral_const_mul, integral_add hME hA', integral_add hM' hE',
      integral_const_mul, integral_const_mul]
    rfl
  have hM_r_int : Integrable (fun x => (restore g x * Real.log (restore g x)) ^ 2) volume := by
    rw [hrest]
    exact hM_int.1.comp_smul hd.ne'
  have hM_r : M (restore g) = M g / b - (Ent g / b) ^ 2 := by
    have h1 : M (restore g) = (d ^ 3)⁻¹ * ∫ x, Tf093E.mom (a * g x) := by
      rw [hrest]
      unfold M Tf093E.dilation
      change (∫ x, Tf093E.mom (a * g (d • x))) = _
      exact Tf093E.swap_scale hd (fun x => Tf093E.mom (a * g x))
    rw [h1, hM_int.2, hloga]
    have hd3 : (d ^ 3)⁻¹ * (a ^ 2 * (M g + 2 * -(Ent g / b) * Ent g + (-(Ent g / b)) ^ 2 * b)) =
        (a ^ 2 / d ^ 3) * (M g + 2 * -(Ent g / b) * Ent g + (-(Ent g / b)) ^ 2 * b) := by ring
    rw [hd3, ha2d3]
    have hbne := hb.ne'
    field_simp [hbne]
    ring
  have hW_int : Integrable (fun x => W x * (restore g x) ^ 2) volume := by
    obtain ⟨R₁, hR₁⟩ := hnice_r.supp
    let R₂ := max R₁ 0
    have hW_meas : Measurable W := by
      unfold W; exact measurable_const.add (measurable_const.add measurable_norm).log
    have hW_bdd : ∀ᵐ x ∂volume, ‖W x * (restore g x) ^ 2‖ ≤
        (1 + Real.log (2 + R₂)) * (restore g x) ^ 2 := by
      filter_upwards [hR₁] with x hx
      by_cases hgt : R₁ < ‖x‖
      · rw [hx hgt]; simp
      · have hle : ‖x‖ ≤ R₂ := (not_lt.mp hgt).trans (le_max_left _ _)
        have hWnn : 0 ≤ W x := by
          unfold W
          have : 0 ≤ Real.log (2 + ‖x‖) := Real.log_nonneg (by linarith [norm_nonneg x])
          linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hWnn (sq_nonneg _))]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        unfold W
        have hlog : Real.log (2 + ‖x‖) ≤ Real.log (2 + R₂) :=
          Real.log_le_log (by linarith [norm_nonneg x]) (by linarith)
        linarith
    exact (hnice_r.mem.integrable_sq.const_mul (1 + Real.log (2 + R₂))).mono'
      (hW_meas.aestronglyMeasurable.mul hnice_r.mem.integrable_sq.aestronglyMeasurable) hW_bdd
  have hA : A (restore g) := by
    refine ⟨hnice_r.mem.aestronglyMeasurable.aemeasurable, .of_forall fun x => ?_,
      hnice_r.H_ne_top, hW_int, harea_r, hEnt_r, hM_r_int⟩
    rw [hrest]
    exact mul_nonneg ha.le (hnn (d • x))
  have hJ_final : J (restore g) = J g / b + (2 / 3) * (Ent g / b - Real.log b / 2) := by
    rw [hJ_r, ha2d3, hlogd]
    have hbne := hb.ne'
    field_simp [hbne]
    ring
  exact ⟨hA, hJ_final, hM_r⟩

end Tf093
