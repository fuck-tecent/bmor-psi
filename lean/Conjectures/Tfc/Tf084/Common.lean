import Conjectures.Tfc.Tf042.CriticalValue
import Conjectures.Tfc.Tf051.Fourier
import Conjectures.Tfc.Tf082SmoothTests.Maximizer
import Conjectures.Tfc.Tf086Part03SmoothTests.Bubble

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal

noncomputable section

namespace TF084

def target := fun (N : ℕ) (α p q : ℝ) =>
  let X := EuclideanSpace ℝ (Fin N);
  let K : X → ℝ := fun z => if z = 0 then 0 else
    Real.Gamma (((N : ℝ) - α) / 2) /
      (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
  let potential : (X → ℝ) → X → ℝ := fun u x =>
    ∫ y : X, K (x-y) * |u y|^p;
  let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
  let C : (X → ℝ) → ℝ := fun u =>
    (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
  let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
  let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
  let admissible : (X → ℝ) → Prop := fun u =>
    MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
      ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
  let ground : (X → ℝ) → Prop := fun u =>
    admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
    (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
    (∀ w, admissible w → E u ≤ E w);
  ground

abbrev X := EuclideanSpace ℝ (Fin 3)
def σ : ℝ := 4 * Real.pi
def ψ : ℝ → ℝ := fun x : ℝ => deriv Real.Gamma x / Real.Gamma x
def κ : ℝ := -(ψ (3/2) + ψ 1) / 2 - Real.log 2
def W : X → ℝ := fun x : X => 1 + Real.log (2 + ‖x‖)
def H : (X → ℝ) → ℝ≥0∞ := fun (f : X → ℝ) => ∫⁻ z : X, if 0 < ‖z‖ ∧ ‖z‖ < 1 then
  ENNReal.ofReal (‖z‖^(-(3:ℝ)) * (∫ x : X, (f (x+z) - f x)^2)) else 0
def area : (X → ℝ) → ℝ := fun (f : X → ℝ) => ∫ x : X, (f x)^2
def Ent : (X → ℝ) → ℝ := fun (f : X → ℝ) => ∫ x : X, (f x)^2 * Real.log (f x)
def M : (X → ℝ) → ℝ := fun (f : X → ℝ) => ∫ x : X, (f x * Real.log (f x))^2
def J : (X → ℝ) → ℝ := fun (f : X → ℝ) => κ * area f - (H f).toReal / (2 * σ) +
  (∫ z : X, if 1 < ‖z‖ then ‖z‖^(-(3:ℝ)) * (∫ x : X, f x * f (x+z)) else 0) / σ
def A : (X → ℝ) → Prop := fun (f : X → ℝ) => AEMeasurable f MeasureTheory.volume ∧
  (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ f x) ∧
  H f ≠ ⊤ ∧ MeasureTheory.Integrable (fun x => W x * (f x)^2) MeasureTheory.volume ∧
  area f = 1 ∧ Ent f = 0 ∧
  MeasureTheory.Integrable (fun x => (f x * Real.log (f x))^2) MeasureTheory.volume
def F : ℝ → (X → ℝ) → ℝ := fun (s : ℝ) (f : X → ℝ) => J f - s * M f / 2
def S : ℝ → ℝ := fun (s : ℝ) => sSup {a : ℝ | ∃ f, A f ∧ a = F s f}
def centered : (X → ℝ) → Prop := fun (u : X → ℝ) =>
  ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x = f ‖x‖)
def G : ℝ → (X → ℝ) → Prop := fun (s : ℝ) (f : X → ℝ) =>
  A f ∧ centered f ∧ (∀ g, A g → F s g ≤ F s f)
def R : ℝ := ((MeasureTheory.volume (Metric.ball (0 : X) 1)).toReal)^(-(1:ℝ)/3)
def B : X → ℝ := fun x : X => if ‖x‖ < R then (1:ℝ) else 0
def K : X → ℝ := fun x : X => κ + Real.log (R^2 - ‖x‖^2) / 2
def Q : X → ℝ := fun x : X => B x * (K x - J B)
def c : ℝ := area Q
def vol : Set X → ℝ := fun (E : Set X) => (MeasureTheory.volume E).toReal
def tend : (ℕ → ℝ) → ℝ → Prop := fun (v : ℕ → ℝ) (a : ℝ) => Filter.Tendsto v Filter.atTop (nhds a)
def strong : ℝ → (ℕ → X → ℝ) → (X → ℝ) → Prop := fun (s : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
  Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x - b x)
    (ENNReal.ofReal s) MeasureTheory.volume) Filter.atTop (nhds 0)

def density : ℝ → (X → ℝ) → X → X → ℝ := fun (p : ℝ) (u : X → ℝ) (y : X) (x : X) =>
  let f := fun z : X => |u (y+z)|^p;
  let g := fun z : X => f z / Real.sqrt (area f);
  let L := Real.exp (-2 * Ent g / 3); L^((3:ℝ)/2) * g (L • x)

def interact : ℝ → (X → ℝ) → ℝ := fun (α : ℝ) (f : X → ℝ) =>
  let c := Real.Gamma ((3-α)/2) / (Real.pi^((3:ℝ)/2) * (2 : ℝ)^α * Real.Gamma (α/2));
  ∫ x : X, (∫ y : X, (if x = y then 0 else c * ‖x-y‖^(α-3)) * f y) * f x

def ea : ℝ → ℝ → ℝ := fun (e t : ℝ) => t/(1+t) + 2*e/(3*(1+t)) + t*e^2/(3*(1+t))
def eb : ℝ → ℝ → ℝ := fun (e t : ℝ) => 1/(1+t) - 2*e/(3*(1+t)) + e^2/(3*(1+t))
def quotient : ℝ → ℝ → (X → ℝ) → ℝ := fun (e t : ℝ) (f : X → ℝ) =>
  interact (e^2) f / ((∫ x : X, |f x|^(2-e))^(ea e t) * (∫ x : X, |f x|^(2+t*e))^(eb e t))
def tuple : ℝ → ℝ → (X → ℝ) → Prop := fun (e t : ℝ) (u : X → ℝ) =>
  let p := 2/(2-e); target 3 (e^2) p (p*(2+t*e)) u

abbrev Y := EuclideanSpace ℝ (Fin 4)
def ω : ℝ := 4 * (MeasureTheory.volume (Metric.ball (0 : Y) 1)).toReal
def b₀ : X → ℝ := fun x : X => ω^(-(1:ℝ)/2) * (2 / (1 + ‖x‖^2))^((3:ℝ)/2)
def d : ℝ := Real.exp (-2 * Ent b₀ / 3)
def bEnt : X → ℝ := fun x : X => d^((3:ℝ)/2) * b₀ (d • x)
def CH : ℝ → ℝ := fun α : ℝ =>
  Real.Gamma ((3-α)/2) / ((2:ℝ)^α * Real.pi^(α/2) * Real.Gamma ((3+α)/2)) *
    (Real.Gamma 3 / Real.Gamma (3/2))^(α/3)
def ft : (X → ℝ) → X → ℂ := fun (f : X → ℝ) (ξ : X) => by
  classical
  exact
    let g := fun x : X => ((f x : ℝ) : ℂ);
    if h : MeasureTheory.MemLp g 2 MeasureTheory.volume then
      ((2 * Real.pi)^(-(3:ℝ)/2) : ℝ) •
        ((MeasureTheory.Lp.fourierTransformₗᵢ X ℂ (h.toLp g)) ((2 * Real.pi)⁻¹ • ξ))
    else 0

theorem A_iff_valid (f : X → ℝ) : A f ↔ TF082.valid f := Iff.rfl

theorem A_iff_valid86 (f : X → ℝ) : A f ↔ Tf086Part03Proof.TF082.valid f := Iff.rfl

theorem J_eq_tf082 (f : X → ℝ) : J f = TF082.J κ f := rfl

theorem F_eq_tf082 (t : ℝ) (f : X → ℝ) : F t f = TF082.J κ f - t * TF082.M f / 2 := rfl

theorem centered_iff_tf082 (u : X → ℝ) : centered u ↔ TF082.centered u := Iff.rfl

theorem centered_decreasing {u : X → ℝ} (hu : centered u) : TF082.decreasing u := by
  rcases hu with ⟨f, hf, he⟩
  exact ⟨f, hf.mono Set.Ioi_subset_Ici_self, he⟩

theorem ft_eq_U (f : X → ℝ) : ft f = Dot051Fourier.U 3 f := by
  funext ξ
  classical
  unfold ft Dot051Fourier.U Dot051Fourier.freqScale
  rfl

theorem interact_eq_intK (α : ℝ) (f : X → ℝ) : interact α f = Tf051Proof.intK α f := by
  unfold interact Tf051Proof.intK TfcTf000.rieszConstant
  norm_num

theorem sphere_eq : TfcTf000.AlphaZero.sphereCoefficient 3 = σ := by
  unfold TfcTf000.AlphaZero.sphereCoefficient σ
  have hg : Real.Gamma (3 / 2 : ℝ) = (1 / 2) * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hp : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  norm_num [hg, hp]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  ring

theorem first_eq : TfcTf000.AlphaZero.firstCoefficient 3 = κ := by
  have h := Dot042.offset_eq (N := 3) (by decide : 1 ≤ 3)
  unfold Dot042.offset Dot042.psi at h
  unfold κ ψ
  rw [Real.Gamma_one, div_one]
  norm_num at h
  linarith

theorem R_eq_unitRadius : R = TfcTf000.AlphaZero.unitRadius 3 := by
  unfold R TfcTf000.AlphaZero.unitRadius TfcTf000.AlphaZero.unitVolume TfcTf000.lebesgue
  simp only [Measure.real]
  have hv : 0 < (volume (Metric.ball (0 : X) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  rw [one_div, Real.inv_rpow hv.le, ← Real.rpow_neg hv.le]
  congr 1
  norm_num

theorem B_eq_ballTrial : B = TfcTf000.AlphaZero.ballTrial 3 := by
  funext x
  unfold B TfcTf000.AlphaZero.ballTrial TfcTf000.ballIndicator
  rw [R_eq_unitRadius]
  by_cases h : ‖x‖ < TfcTf000.AlphaZero.unitRadius 3
  · simp [h]
  · simp [h]

theorem ω_eq_area3 : ω = Dot042.area 3 := by
  unfold ω Dot042.area
  norm_num

theorem ω_val : ω = 2 * Real.pi ^ 2 := by
  rw [ω_eq_area3]
  have h := Dot042.area_gamma 3 (by decide)
  have hg3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hg32 : Real.Gamma ((3 : ℝ) / 2) = (1 / 2) * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hp : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  norm_num [hg3, hg32, hp] at h
  have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  nlinarith [Real.pi_pos]

theorem b₀_eq_base : b₀ = Dot042.base 3 := by
  funext x
  unfold b₀ Dot042.base
  rw [ω_eq_area3]
  norm_num

theorem bEnt_eq_bubble : bEnt = Dot042.bubble 3 := by
  funext x
  unfold bEnt Dot042.bubble d Dot042.scale Ent Dot042.entropy
  rw [b₀_eq_base]
  norm_num

theorem b₀_eq_unitBubble : b₀ = Tf086Part03Proof.DotSpherical.unitBubble := by
  funext x
  unfold b₀ Tf086Part03Proof.DotSpherical.unitBubble
  rw [Tf086Part03Proof.DotSpherical.unitProfile_eq, ω_val]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hc : (2 * Real.pi ^ 2) ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 / Real.pi := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
    norm_num
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one]
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hpi.ne', h2]
  rw [Real.div_rpow (by positivity) h1.le, ← mul_div_assoc, hc,
    show ((3 : ℝ) / 2) = (1 / 2) * (3 : ℝ) by norm_num,
    Real.rpow_mul h1.le, ← Real.sqrt_eq_rpow, Real.rpow_ofNat]

theorem bEnt_eq_trialBubble : bEnt = Tf086Part03Proof.DotSpherical.trialBubble := by
  funext x
  unfold bEnt Tf086Part03Proof.DotSpherical.trialBubble Tf086Part03Proof.TF082.dilation
    Tf086Part03Proof.DotSpherical.trialAmp Tf086Part03Proof.DotSpherical.trialScale d
  rw [b₀_eq_unitBubble]
  have he : Ent Tf086Part03Proof.DotSpherical.unitBubble =
      Tf086Part03Proof.TF082.Ent Tf086Part03Proof.DotSpherical.unitBubble := rfl
  rw [he, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 2
  ring

theorem CH_eq_sharp {α : ℝ} (hα : 0 < α) (hα3 : α < 3) : CH α = Dot042.sharp 3 α := by
  rw [Dot042.sharp_eq (by decide : 1 ≤ 3) hα (by exact_mod_cast hα3)]
  unfold CH Dot042.factor Dot042.width Dot042.height
  have hs : 0 < Dot042.scale 3 := Real.exp_pos _
  have ha : 0 < Dot042.area 3 := Dot042.area_pos 3
  have hpi : 0 < Real.pi := Real.pi_pos
  have hg3 : 0 < Real.Gamma 3 := Real.Gamma_pos_of_pos (by norm_num)
  have hg32 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hga : 0 < Real.Gamma ((3 + α) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h1 : (Dot042.scale 3)⁻¹ ^ α *
      ((Dot042.scale 3 ^ ((3 : ℝ) / 2) * Dot042.area 3 ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ ((3 : ℝ) / 2)) ^
        (2 * α / (3 : ℝ))) =
      ((2 : ℝ) ^ 3 / Dot042.area 3) ^ (α / 3) := by
    rw [Real.inv_rpow hs.le, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hs.le, ← Real.rpow_mul ha.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have e1 : (3 : ℝ) / 2 * (2 * α / 3) = α := by ring
    have e2 : (-(1 : ℝ) / 2) * (2 * α / 3) = -(α / 3) := by ring
    rw [e1, e2, Real.rpow_neg ha.le, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hs α).ne', one_mul,
      Real.div_rpow (by positivity) ha.le, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have e3 : ((3 : ℕ) : ℝ) * (α / 3) = α := by norm_num; ring
    rw [e3, mul_comm, ← div_eq_mul_inv]
  have h2 : (2 : ℝ) ^ 3 / Dot042.area 3 =
      Real.Gamma 3 / (Real.pi ^ ((3 : ℝ) / 2) * Real.Gamma (3 / 2)) := by
    have h := Dot042.area_gamma 3 (by decide)
    have hN : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [hN] at h
    field_simp [ha.ne', hpi.ne', hg32.ne']
    linarith
  have h3 : ((2 : ℝ) ^ 3 / Dot042.area 3) ^ (α / 3) =
      (Real.pi ^ (α / 2))⁻¹ * (Real.Gamma 3 / Real.Gamma (3 / 2)) ^ (α / 3) := by
    rw [h2, show Real.Gamma 3 / (Real.pi ^ ((3 : ℝ) / 2) * Real.Gamma (3 / 2)) =
      (Real.pi ^ ((3 : ℝ) / 2))⁻¹ * (Real.Gamma 3 / Real.Gamma (3 / 2)) by ring,
      Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_mul hpi.le]
    have e4 : (3 : ℝ) / 2 * (α / 3) = α / 2 := by ring
    rw [e4]
  have hN : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
  rw [hN]
  calc
    Real.Gamma ((3 - α) / 2) / ((2 : ℝ) ^ α * Real.pi ^ (α / 2) * Real.Gamma ((3 + α) / 2)) *
        (Real.Gamma 3 / Real.Gamma (3 / 2)) ^ (α / 3)
      = Real.Gamma ((3 - α) / 2) / ((2 : ℝ) ^ α * Real.Gamma ((3 + α) / 2)) *
          ((Real.pi ^ (α / 2))⁻¹ * (Real.Gamma 3 / Real.Gamma (3 / 2)) ^ (α / 3)) := by
            field_simp [hga.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α).ne',
              (Real.rpow_pos_of_pos hpi (α / 2)).ne']
    _ = Real.Gamma ((3 - α) / 2) / ((2 : ℝ) ^ α * Real.Gamma ((3 + α) / 2)) *
          ((2 : ℝ) ^ 3 / Dot042.area 3) ^ (α / 3) := by rw [← h3]
    _ = Real.Gamma ((3 - α) / 2) / ((2 : ℝ) ^ α * Real.Gamma ((3 + α) / 2)) *
          ((Dot042.scale 3)⁻¹ ^ α *
            ((Dot042.scale 3 ^ ((3 : ℝ) / 2) * Dot042.area 3 ^ (-(1 : ℝ) / 2) *
              (2 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 * α / 3))) := by rw [← h1]
    _ = (Dot042.scale 3)⁻¹ ^ α *
          (Real.Gamma ((3 - α) / 2) / ((2 : ℝ) ^ α * Real.Gamma ((3 + α) / 2))) *
          (Dot042.scale 3 ^ ((3 : ℝ) / 2) * Dot042.area 3 ^ (-(1 : ℝ) / 2) *
            (2 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 * α / 3) := by ring

theorem CH_eq_sharpExt {α : ℝ} (hα : 0 < α) (hα3 : α < 3) : CH α = Dot042.sharpExt 3 α := by
  rw [CH_eq_sharp hα hα3, Dot042.sharp_eq (by decide : 1 ≤ 3) hα (by exact_mod_cast hα3)]
  rfl

theorem A_bEnt : A bEnt := by
  rw [A_iff_valid86, bEnt_eq_trialBubble]
  exact Tf086Part03Proof.DotSpherical.trialBubble_valid

theorem translationError_neg_eq (f : X → ℝ) (z : X) :
    TfcTf000.AlphaZero.translationError f (-z) = ∫ x : X, (f (x + z) - f x) ^ 2 := by
  unfold TfcTf000.AlphaZero.translationError TfcTf000.massL2 TfcTf000.translate TfcTf000.lebesgue
  congr 1
  funext x
  simp only [Pi.sub_apply, sub_neg_eq_add, sq_abs]
  ring

theorem correlation_neg_eq (f : X → ℝ) (z : X) :
    TfcTf000.AlphaZero.correlation f (-z) = ∫ x : X, f x * f (x + z) := by
  unfold TfcTf000.AlphaZero.correlation TfcTf000.lebesgue
  congr 1
  funext x
  simp [sub_neg_eq_add]

theorem J_eq_criticalForm {f : X → ℝ} (hf : A f) :
    J f = TfcTf000.AlphaZero.criticalForm f := by
  unfold J TfcTf000.AlphaZero.criticalForm
  rw [first_eq, sphere_eq]
  have harea : area f = TfcTf000.massL2 f := by
    unfold area TfcTf000.massL2 TfcTf000.lebesgue
    congr 1
    funext x
    rw [sq_abs]
  have hnear : (H f).toReal = TfcTf000.AlphaZero.nearTranslationIntegral 0 f := by
    have hv : TF082.valid f := (A_iff_valid f).mp hf
    have hHval : (H f).toReal = ∫ z : X, TF082.nr 1 f z :=
      (TF082.H_val (TF082.H_int hv.1.aestronglyMeasurable hv.2.2.1)).2
    rw [hHval]
    unfold TfcTf000.AlphaZero.nearTranslationIntegral TfcTf000.lebesgue
    rw [← MeasureTheory.integral_neg_eq_self (f := fun z : X =>
      TfcTf000.AlphaZero.criticalNearKernel 3 0 z * TfcTf000.AlphaZero.translationError f z)]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0 : X)] with z hz
    have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [translationError_neg_eq]
    unfold TF082.nr TF082.kernel TF082.inc TfcTf000.AlphaZero.criticalNearKernel
    by_cases h1 : ‖z‖ < 1
    · simp [hzp, h1]
    · simp [hzp, h1]
  have hfar : (∫ z : X, if 1 < ‖z‖ then ‖z‖ ^ (-(3 : ℝ)) * (∫ x : X, f x * f (x + z)) else 0) =
      TfcTf000.AlphaZero.farCorrelationIntegral 0 f := by
    unfold TfcTf000.AlphaZero.farCorrelationIntegral TfcTf000.lebesgue
    rw [← MeasureTheory.integral_neg_eq_self (f := fun z : X =>
      TfcTf000.AlphaZero.criticalFarKernel 3 0 z * TfcTf000.AlphaZero.correlation f z)]
    apply integral_congr_ae
    have hs : volume (Metric.sphere (0 : X) 1) = 0 := Measure.addHaar_sphere volume 0 1
    have hne1 : ∀ᵐ z : X ∂volume, ‖z‖ ≠ 1 := by
      rw [ae_iff]
      have hset : {z : X | ¬ ‖z‖ ≠ 1} = Metric.sphere (0 : X) 1 := by
        ext z
        simp
      rw [hset]
      exact hs
    filter_upwards [hne1] with z hz
    rw [correlation_neg_eq]
    unfold TfcTf000.AlphaZero.criticalFarKernel
    by_cases h1 : 1 < ‖z‖
    · have hm : -z ∈ (Metric.ball (0 : X) 1)ᶜ := by
        simp [Metric.mem_ball, dist_zero_right, h1.le]
      simp [h1, Set.indicator_of_mem hm]
    · have hlt : ‖z‖ < 1 := lt_of_le_of_ne (not_lt.mp h1) hz
      have hm : -z ∉ (Metric.ball (0 : X) 1)ᶜ := by
        simp [Metric.mem_ball, dist_zero_right, hlt]
      simp [h1, Set.indicator_of_notMem hm]
  rw [harea, hnear, hfar]

theorem A_B : A B := by
  have hB := B_eq_ballTrial
  have hmeas : Measurable B := hB ▸ TfcTf000.AlphaZero.ballTrial_measurable 3
  have hnn : ∀ x, 0 ≤ B x := fun x => by
    unfold B; split <;> norm_num
  have h2 : MemLp B 2 volume := hB ▸ TfcTf000.AlphaZero.ballTrial_memLp 3 2
  have harea : area B = 1 := by
    have hm := TfcTf000.AlphaZero.ballTrial_massL2 (N := 3) (by decide)
    unfold TfcTf000.massL2 TfcTf000.lebesgue at hm
    rw [← hB] at hm
    unfold area
    simpa [sq_abs] using hm
  have hlog0 : ∀ x, Real.log (B x) = 0 := fun x => by
    unfold B; split <;> simp
  have hEnt : Ent B = 0 := by
    unfold Ent; simp [hlog0]
  have hM : Integrable (fun x => (B x * Real.log (B x)) ^ 2) volume := by
    simp [hlog0]
  have hW : Integrable (fun x => W x * (B x) ^ 2) volume := by
    have hR : 0 < R := by rw [R_eq_unitRadius]; exact TfcTf000.AlphaZero.unitRadius_pos 3
    have hbdd : Integrable ((Metric.ball (0 : X) R).indicator (fun _ => 1 + Real.log (2 + R))) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
    refine hbdd.mono' (by
      have hmW : Measurable W := by unfold W; fun_prop
      exact (hmW.mul (hmeas.pow_const 2)).aestronglyMeasurable) ?_
    filter_upwards with x
    by_cases hx : ‖x‖ < R
    · have hmem : x ∈ Metric.ball (0 : X) R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      rw [Set.indicator_of_mem hmem]
      simp only [B, hx, ite_true, one_pow, mul_one, W, Real.norm_eq_abs]
      have hpos : 0 ≤ 1 + Real.log (2 + ‖x‖) := by
        have : 0 ≤ Real.log (2 + ‖x‖) := Real.log_nonneg (by linarith [norm_nonneg x])
        linarith
      rw [abs_of_nonneg hpos]
      gcongr
    · have hmem : x ∉ Metric.ball (0 : X) R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      rw [Set.indicator_of_notMem hmem]
      simp [B, hx]
  have hH : H B ≠ ⊤ := by
    have hC := TfcTf000.AlphaZero.ballTrial_translationError_linear (N := 3) (by decide)
    have hint := TfcTf000.AlphaZero.fixedTrial_zero_near_integrable (N := 3) (by decide)
      (TfcTf000.AlphaZero.ballTrial_measurable 3) (TfcTf000.AlphaZero.ballTrial_memLp 3 2) hC
    have hint' : Integrable (fun z : X =>
        TfcTf000.AlphaZero.criticalNearKernel 3 0 z *
          TfcTf000.AlphaZero.translationError (TfcTf000.AlphaZero.ballTrial 3) z) volume := hint
    have hint_neg : Integrable (fun z : X =>
        TfcTf000.AlphaZero.criticalNearKernel 3 0 (-z) *
          TfcTf000.AlphaZero.translationError (TfcTf000.AlphaZero.ballTrial 3) (-z)) volume :=
      hint'.comp_neg
    have hnr : Integrable (TF082.nr 1 B) volume := by
      refine hint_neg.congr ?_
      filter_upwards [volume.ae_ne (0 : X)] with z hz
      have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
      rw [← hB, translationError_neg_eq]
      unfold TF082.nr TF082.kernel TF082.inc TfcTf000.AlphaZero.criticalNearKernel
      by_cases h1 : ‖z‖ < 1
      · simp [hzp, h1]
      · simp [hzp, h1]
    rw [show H B = TF082.H B from rfl, TF082.H_eq]
    exact ((hasFiniteIntegral_iff_ofReal (.of_forall (TF082.nr_nn B 1))).mp hnr.hasFiniteIntegral).ne
  exact ⟨hmeas.aemeasurable, .of_forall hnn, hH, hW, harea, hEnt, hM⟩

end TF084

end
