import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.NormNum

open Finset MeasureTheory
open scoped Interval
namespace WeightedTwists

theorem norm_weighted_interval_sum_le (c : ℕ → ℂ) (f : ℝ → ℂ) {a b M : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hM : 0 ≤ M)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc a b))
    (hfa : f a = 0) (hfb : f b = 0)
    (hc : ∀ t ∈ Set.Icc a b, ‖∑ k ∈ Icc 0 ⌊t⌋₊, c k‖ ≤ M) :
    ‖∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k‖ ≤ M * ∫ t in a..b, ‖deriv f t‖ := by
  rw [sum_mul_eq_sub_sub_integral_mul c ha hab hf_diff hf_int, hfa, hfb,
    zero_mul, zero_mul, sub_self, zero_sub, norm_neg, ← intervalIntegral.integral_of_le hab]
  have hj : IntervalIntegrable (fun t => M * ‖deriv f t‖) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hf_int.norm.const_mul _)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hab _ hj
  rw [← ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hc t ⟨ht.1.le, ht.2⟩) (norm_nonneg _)

end WeightedTwists

namespace WeightedTwists
noncomputable def expTwist (v t : ℝ) : ℂ :=
    Complex.exp ((t : ℂ) * ((2*Real.pi*v : ℝ) : ℂ) * Complex.I)

theorem hasDerivAt_expTwist (v t : ℝ) :
    HasDerivAt (expTwist v) (((2*Real.pi*v : ℝ) : ℂ) * Complex.I * expTwist v t) t := by
  have ht := (hasDerivAt_id t).ofReal_comp
  have hu := ((ht.mul_const (((2*Real.pi*v : ℝ) : ℂ))).mul_const Complex.I).cexp
  unfold expTwist
  simpa [mul_comm, mul_left_comm, mul_assoc] using hu

@[simp] theorem norm_expTwist (v t : ℝ) : ‖expTwist v t‖ = 1 := by
  simp [expTwist, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem deriv_norm_twisted_le (w : ℝ → ℂ) {t v : ℝ}
    (hw : DifferentiableAt ℝ w t) :
    ‖deriv (fun u => w u * expTwist v u) t‖ ≤
      ‖deriv w t‖ + (2*Real.pi*|v|) * ‖w t‖ := by
  change ‖deriv (w * expTwist v) t‖ ≤ _
  rw [(hw.hasDerivAt.mul (hasDerivAt_expTwist v t)).deriv]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_expTwist, mul_one, Complex.norm_I, Complex.norm_real]
  simp only [Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  ring_nf
  exact le_rfl

end WeightedTwists
namespace WeightedTwists
open Finset MeasureTheory
open scoped Interval

noncomputable def scaledTwist (w : ℝ → ℂ) (X v t : ℝ) : ℂ :=
  w (t/X) * expTwist (v/X) t

theorem scaledTwist_controls (w : ℝ → ℂ)
    {X v A B : ℝ} (hX : 0 < X) (hw : ContDiff ℝ 1 w)
    (h0 : w 0 = 0) (h1 : w 1 = 0)
    (hw' : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖deriv w u‖ ≤ A)
    (hwB : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖w u‖ ≤ B) :
    ContDiff ℝ 1 (scaledTwist w X v) ∧
      scaledTwist w X v 0 = 0 ∧ scaledTwist w X v X = 0 ∧
      (∫ t in (0:ℝ)..X, ‖deriv (scaledTwist w X v) t‖) ≤
        A + 2*Real.pi*|v| * B := by
  let g : ℝ → ℂ := fun t => w (t/X)
  let f := scaledTwist w X v
  have hwD := hw.differentiable (by norm_num)
  have hgD (t : ℝ) : HasDerivAt g (X⁻¹ • deriv w (t/X)) t := by
    have h := (hasDerivAt_id t).div_const X
    simpa only [g, Function.comp_def, id_eq, one_div] using (hwD (t/X)).hasDerivAt.scomp t h
  have hfD (t : ℝ) := (hgD t).mul (hasDerivAt_expTwist (v/X) t)
  have hgC : Continuous (deriv g) := by
    have he : deriv g = fun t => X⁻¹ • deriv w (t/X) := funext fun t => (hgD t).deriv
    rw [he]
    exact ((hw.continuous_deriv (by norm_num)).comp (continuous_id.div_const X)).const_smul X⁻¹
  have hg0 : Continuous g := hw.continuous.comp (continuous_id.div_const X)
  have hp : Continuous (expTwist (v/X)) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_expTwist (v/X) t).continuousAt
  have hfdC : Continuous (deriv f) := by
    have he : deriv f = fun t =>
        deriv g t * expTwist (v/X) t +
          g t * ((((2*Real.pi*(v/X) : ℝ) : ℂ) * Complex.I) * expTwist (v/X) t) := by
      funext t
      rw [(hgD t).deriv]
      exact (hfD t).deriv
    rw [he]
    exact (hgC.mul hp).add (hg0.mul (continuous_const.mul hp))
  have hf0 : f 0 = 0 := by simp [f, scaledTwist, h0]
  have hfX : f X = 0 := by simp [f, scaledTwist, hX.ne', h1]
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (hfD t).differentiableAt, hfdC⟩, hf0, hfX, ?_⟩
  let C := A+2*Real.pi*|v| *B
  have hder : ∀ t ∈ Set.Icc (0:ℝ) X, ‖deriv f t‖ ≤ C/X := by
    intro t ht
    have hu : t/X ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg ht.1 hX.le, (div_le_iff₀ hX).mpr (by simpa using ht.2)⟩
    have haux : ‖deriv g t‖ ≤ A / X := by
      rw [(hgD t).deriv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hX.le)]
      simpa only [div_eq_inv_mul A X] using mul_le_mul_of_nonneg_left (hw' (t/X) hu) (inv_nonneg.mpr hX.le)
    have hf := deriv_norm_twisted_le g (v := v/X) (hgD t).differentiableAt
    change ‖deriv f t‖ ≤ _ at hf
    refine hf.trans ?_
    have hgb := mul_le_mul_of_nonneg_left (hwB (t/X) hu)
      (show 0 ≤ 2*Real.pi*|v/X| by positivity)
    change 2*Real.pi*|v/X| *‖g t‖ ≤ _ at hgb
    apply (add_le_add haux hgb).trans
    rw [abs_div, abs_of_pos hX]
    unfold C
    ring_nf
    exact le_rfl
  have hI : IntervalIntegrable (fun u => ‖deriv f u‖) volume 0 X :=
    (hfdC.norm).intervalIntegrable _ _
  calc
    _ ≤ ∫ u in (0:ℝ)..X, C/X := intervalIntegral.integral_mono_on hX.le hI
      (continuous_const.intervalIntegrable _ _) hder
    _ = C := by simp [intervalIntegral.integral_const, hX.ne']

end WeightedTwists

namespace WeightedTwists
open Finset MeasureTheory
open scoped Interval

theorem linear_principal_weighted_error (c : ℕ → ℂ) (f : ℝ → ℂ)
    (m : ℂ) {X E : ℝ} (hX : 0 ≤ X) (hf : ContDiff ℝ 1 f)
    (h0 : f 0 = 0) (h1 : f X = 0)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) X,
      ‖(∑ k ∈ Icc 0 ⌊t⌋₊, c k) - m * (t : ℂ)‖ ≤ E) :
    ‖(∑ k ∈ Ioc 0 ⌊X⌋₊, f k * c k) -
      m * (∫ t in (0:ℝ)..X, f t)‖ ≤ E * (∫ t in (0:ℝ)..X, ‖deriv f t‖) := by
  let L : ℝ → ℂ := fun t => m * (t : ℂ)
  let S : ℝ → ℂ := fun t => ∑ k ∈ Icc 0 ⌊t⌋₊, c k
  have hLC : Continuous L := continuous_const.mul Complex.continuous_ofReal
  have hf' := hf.continuous_deriv (by norm_num)
  have hd (t : ℝ) : HasDerivAt L m t := by
    simpa [L] using (((hasDerivAt_id t).ofReal_comp).const_mul m)
  have hParts := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt hf.continuous.continuousOn
    hLC.continuousOn (fun t _ => (hf.differentiable (by norm_num) t).hasDerivAt)
    (fun t _ => hd t) (hf'.intervalIntegrable 0 X) (continuous_const.intervalIntegrable 0 X)
  simp only [h0,h1,zero_mul,sub_self] at hParts
  have hSL : IntervalIntegrable (fun t => deriv f t * S t) volume 0 X :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hX).mpr
      (integrableOn_mul_sum_Icc c le_rfl hf'.integrableOn_Icc)
  have hLL : IntervalIntegrable (fun t => deriv f t * L t) volume 0 X :=
    (hf'.mul hLC).intervalIntegrable 0 X
  have hFM : IntervalIntegrable (fun t => f t * m) volume 0 X :=
    (hf.continuous.mul continuous_const).intervalIntegrable 0 X
  rw [intervalIntegral.integral_add hLL hFM, intervalIntegral.integral_mul_const] at hParts
  have hM : m * (∫ t in (0:ℝ)..X, f t) = -(∫ t in (0:ℝ)..X, deriv f t * L t) := by
    have hh := eq_neg_of_add_eq_zero_right hParts
    simpa only [mul_comm m] using hh
  have hsum := sum_mul_eq_sub_sub_integral_mul c (show (0:ℝ) ≤ 0 by rfl) hX
      (fun t _ => hf.differentiable (by norm_num) t) hf'.integrableOn_Icc
  simp only [Nat.floor_zero, h0,h1,zero_mul,sub_self,zero_sub] at hsum
  change (∑ k ∈ Ioc 0 ⌊X⌋₊, f k * c k) = -(∫ t in Set.Ioc 0 X, deriv f t * S t) at hsum
  rw [← intervalIntegral.integral_of_le hX] at hsum
  rw [hsum, hM, neg_sub_neg, ← neg_sub, norm_neg, ← intervalIntegral.integral_sub hSL hLL]
  simp_rw [← mul_sub]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hX _
    ((continuous_const.mul hf'.norm).intervalIntegrable 0 X)
  apply Filter.Eventually.of_forall
  intro t ht
  simp only [norm_mul, Pi.mul_apply]
  rw [mul_comm E]
  exact mul_le_mul_of_nonneg_left (hc t ⟨ht.1.le, ht.2⟩) (norm_nonneg _)

end WeightedTwists

namespace WeightedTwists
open Finset MeasureTheory
open scoped Interval

theorem integral_scaledTwist {X v : ℝ} (hX : 0 < X) (w : ℝ → ℂ) :
    (∫ t in (0:ℝ)..X, scaledTwist w X v t) =
      (X : ℂ) * (∫ u in (0:ℝ)..1, w u * expTwist v u) := by
  let F : ℝ → ℂ := fun u => w u * expTwist v u
  have he : scaledTwist w X v = fun t => F (t/X) := by
    funext t
    unfold scaledTwist F expTwist
    congr 2
    push_cast
    ring
  rw [he, intervalIntegral.integral_comp_div F hX.ne', zero_div, div_self hX.ne']
  rfl

theorem scaled_linear_principal_weighted_error
    (c : ℕ → ℂ) (w : ℝ → ℂ) (m : ℂ) {X v E A B : ℝ}
    (hX : 0 < X) (hE : 0 ≤ E) (hw : ContDiff ℝ 1 w)
    (h0 : w 0 = 0) (h1 : w 1 = 0)
    (hw' : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖deriv w u‖ ≤ A)
    (hwB : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖w u‖ ≤ B)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) X,
      ‖(∑ k ∈ Icc 0 ⌊t⌋₊, c k) - m * (t : ℂ)‖ ≤ E) :
    ‖(∑ k ∈ Ioc 0 ⌊X⌋₊, scaledTwist w X v k * c k) -
      m * ((X : ℂ) * (∫ t in (0:ℝ)..1, w t * expTwist v t))‖ ≤
      E * (A + 2*Real.pi*|v| * B) := by
  obtain ⟨hC, hfa, hfb, hD⟩ := scaledTwist_controls (v := v) w hX hw h0 h1 hw' hwB
  have h := linear_principal_weighted_error c (scaledTwist w X v) m hX.le hC hfa hfb hc
  rw [integral_scaledTwist hX] at h
  exact h.trans (mul_le_mul_of_nonneg_left hD hE)

end WeightedTwists
