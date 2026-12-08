import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit14
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit30
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit32
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit36
import Conjectures.Erdos.P408.Unit37
import Conjectures.Erdos.P408.Unit38
import Conjectures.Erdos.P408.Unit39
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit40
import Conjectures.Erdos.P408.Unit43
import Conjectures.Erdos.P408.Unit44
import Conjectures.Erdos.P408.Unit45
import Conjectures.Erdos.P408.Unit46
import Conjectures.Erdos.P408.Unit47
import Conjectures.Erdos.P408.Unit48
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Star
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Order.Interval.Set.Nat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.UniformSpace.Uniformizable

section
noncomputable section
open scoped BigOperators ContDiff
open MeasureTheory
namespace Erdos821.P5Energy
open Blueprint.Analytic
theorem localConvolution_eq_zero_off {s: Finset ℕ} {a: ℕ → ℂ} {Y H v: ℝ}
    (hH : 0 < H) (hHY : H ≤ Y / 10) (hs : ∀ n ∈ s, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    (hv : v ∉ Set.Icc (Y / 2) (5 * Y / 2)) : localConvolution s a H v = 0 := by
  unfold localConvolution
  apply Finset.sum_eq_zero
  intro n hn
  obtain ⟨hn1, hn2⟩ := hs n hn
  unfold localConvolutionTerm
  rw [localKernel_eq_zero_of_far, Complex.ofReal_zero, mul_zero]
  rw [abs_div, abs_of_pos hH, le_div_iff₀ hH]
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
  rcases hv with hv | hv
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [abs_of_neg (by linarith)]; linarith
theorem norm_sq_le_two (x y: ℂ): ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by
  have h : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    calc ‖x‖ = ‖y + (x - y)‖ := by ring_nf
      _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
  have h0 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖y‖ - ‖x - y‖)]
theorem log_range_subset {u: ℝ} (hu: u ∈ Set.uIcc (Real.log (1 / 2)) (Real.log (5 / 2))) :
    |u| ≤ 1 := by
  have hlo : -1 ≤ Real.log (1 / 2) := by
    rw [one_div, Real.log_inv]
    have := Real.log_two_lt_d9
    linarith
  have hhi : Real.log (5 / 2) ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  have hle : Real.log (1 / 2) ≤ Real.log (5 / 2) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Set.uIcc_of_le hle] at hu
  rw [abs_le]
  constructor <;> linarith [hu.1, hu.2]
set_option maxHeartbeats 800000 in
theorem localLogConvolution_exp {s: Finset ℕ} {a: ℕ → ℂ} {Y H: ℝ} (hY: 0 < Y) (hH: 0 < H)
    (hns : ∀ n ∈ s, 0 < (n : ℝ)) (u : ℝ) :
    localLogConvolution s a H (Y * Real.exp u) =
      ((H / (2 * Real.pi * (Y * Real.exp u)) : ℝ) : ℂ) *
        ∫ t : ℝ, ampE (H / Y) t u * (phase (-(t * Real.log Y)) * dp s a t) := by
  rw [localLogConvolution_fourier s a H (Y * Real.exp u) hH (by positivity) hns]
  apply congrArg (fun z : ℂ => ((H / (2 * Real.pi * (Y * Real.exp u)) : ℝ) : ℂ) * z)
  apply integral_congr_ae
  filter_upwards with t
  have harg : H / (2 * Real.pi * (Y * Real.exp u)) * t = H / Y * t / (2 * Real.pi) * Real.exp (-u) := by
    rw [Real.exp_neg]; field_simp
  have hmel : Blueprint.Analytic.mellin (Y * Real.exp u) (-t) = phase (-(t * u)) * phase (-(t * Real.log Y)) := by
    unfold Blueprint.Analytic.mellin phase
    rw [← Complex.exp_add, Real.log_mul hY.ne' (Real.exp_pos u).ne', Real.log_exp]
    congr 1
    push_cast
    ring
  rw [harg, hmel]
  unfold ampE amp
  ring
theorem continuous_dp (s: Finset ℕ) (a: ℕ → ℂ): Continuous (dp s a) := by
  unfold dp Blueprint.Analytic.mellin
  fun_prop
theorem logCutoff_hasCompactSupport: HasCompactSupport logCutoff :=
  logCutoffBump.hasCompactSupport
theorem logKernel_energy_le {s: Finset ℕ} {a: ℕ → ℂ} {Y H: ℝ} (hY: 0 < Y) (hH: 0 < H)
    (hns : ∀ n ∈ s, 0 < (n : ℝ)) :
    ∫ v in (Y / 2)..(5 * Y / 2), ‖localLogConvolution s a H v‖ ^ 2 ≤
      H ^ 2 / (4 * Real.pi ^ 2 * Y) * ∫ u : ℝ, logCutoff u * Real.exp (-u) *
        ‖∫ t : ℝ, ampE (H / Y) t u * (phase (-(t * Real.log Y)) * dp s a t)‖ ^ 2 := by
  set g : ℝ → ℝ := fun v => ‖localLogConvolution s a H v‖ ^ 2 with hg
  set f : ℝ → ℝ := fun u => Y * Real.exp u with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hcov := intervalIntegral.integral_comp_mul_deriv' (a := Real.log (1 / 2))
    (b := Real.log (5 / 2)) (f := f) (f' := f) (g := g)
    (fun x _ => by simpa [hf] using (Real.hasDerivAt_exp x).const_mul Y)
    hfc.continuousOn
    (by
      apply ContinuousOn.pow
      apply ContinuousOn.norm
      apply (localLogConvolution_continuousOn s a H).mono
      rintro _ ⟨x, -, rfl⟩
      exact mul_pos hY (Real.exp_pos x))
  have hfa : f (Real.log (1 / 2)) = Y / 2 := by
    simp only [hf]; rw [Real.exp_log (by norm_num)]; ring
  have hfb : f (Real.log (5 / 2)) = 5 * Y / 2 := by
    simp only [hf]; rw [Real.exp_log (by norm_num)]; ring
  rw [hfa, hfb] at hcov
  rw [← hcov]
  set Φ : ℝ → ℝ := fun u => logCutoff u * (g (f u) * f u) with hΦ
  have hΦcont : Continuous Φ := by
    have hgf : Continuous (fun u => g (f u)) := by
      simp only [hg, hf]
      apply Continuous.pow
      apply Continuous.norm
      apply (localLogConvolution_continuousOn s a H).comp_continuous (by fun_prop)
      intro x; exact mul_pos hY (Real.exp_pos x)
    exact logCutoff_contDiff.continuous.mul (hgf.mul (by simp only [hf]; fun_prop))
  have hΦint : Integrable Φ :=
    hΦcont.integrable_of_hasCompactSupport (logCutoff_hasCompactSupport.mul_right)
  have hle : Real.log (1 / 2) ≤ Real.log (5 / 2) := Real.log_le_log (by norm_num) (by norm_num)
  have heq_on : ∫ x in Real.log (1 / 2)..Real.log (5 / 2), (g ∘ f) x * f x =
      ∫ x in Real.log (1 / 2)..Real.log (5 / 2), Φ x := by
    apply intervalIntegral.integral_congr
    intro u hu
    simp only [Function.comp, hΦ, logCutoff_eq_one u (log_range_subset hu), one_mul]
  rw [heq_on, intervalIntegral.integral_of_le hle]
  have hΦnn : ∀ u, 0 ≤ Φ u := fun u => by
    simp only [hΦ, hg, hf]
    exact mul_nonneg (logCutoff_nonneg u) (mul_nonneg (sq_nonneg _) (by positivity))
  refine (setIntegral_le_integral hΦint (Filter.Eventually.of_forall hΦnn)).trans_eq ?_
  rw [← integral_const_mul]
  congr 1
  funext u
  simp only [hΦ, hg, hf]
  rw [localLogConvolution_exp hY hH hns u, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  generalize ‖∫ (t : ℝ), ampE (H / Y) t u * (phase (-(t * Real.log Y)) * dp s a t)‖ = X
  rw [Real.exp_neg]
  field_simp
  ring
theorem local_mellin_energy (j: ℕ) (hj: 2 ≤ j): ∃ K: ℝ, 0 < K ∧
    ∀ (Y H : ℝ) (s : Finset ℕ) (a : ℕ → ℂ),
      10 ≤ Y → 1 ≤ H → H ≤ Y / 10 →
      (∀ n ∈ s, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
      (∫ θ in (-1 / H)..(1 / H), ‖P5Core.localAdditivePolynomial s a θ‖ ^ 2) ≤
        K / Y * (∫ t : ℝ, (1 + |H / Y * t|) ^ (-(j : ℤ)) * ‖dp s a t‖ ^ 2) +
        K * (H / Y) ^ 2 * sqNorm s a := by
  obtain ⟨C, hC, hW⟩ := weighted_energy_bound j hj
  obtain ⟨L, hL⟩ := localKernel_lipschitz
  refine ⟨2 * C / Real.pi ^ 2 + 48 * (L : ℝ) ^ 2 + 1, by positivity, ?_⟩
  intro Y H s a hY10 hH1 hHY hs
  have hY : 0 < Y := by linarith
  have hH : 0 < H := by linarith
  have hns : ∀ n ∈ s, 0 < (n : ℝ) := fun n hn => hY.trans_le (hs n hn).1
  have hab : Y / 2 ≤ 5 * Y / 2 := by linarith
  set X := ∫ t : ℝ, (1 + |H / Y * t|) ^ (-(j : ℤ)) * ‖dp s a t‖ ^ 2 with hX
  have hA := localConvolution_energy_bound s a H hH
  have hsupp : ∫ v : ℝ, ‖localConvolution s a H v‖ ^ 2 =
      ∫ v in (Y / 2)..(5 * Y / 2), ‖localConvolution s a H v‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro v hv
    rw [localConvolution_eq_zero_off hH hHY hs hv]
    simp
  have hsubset : Set.uIcc (Y / 2) (5 * Y / 2) ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le hab]; intro x hx; exact lt_of_lt_of_le (show 0 < Y / 2 by linarith) hx.1
  have c1 : ContinuousOn (fun v => ‖localConvolution s a H v‖ ^ 2) (Set.uIcc (Y / 2) (5 * Y / 2)) :=
    ((localConvolution_contDiff s a H).continuous.norm.pow 2).continuousOn
  have c2 : ContinuousOn (fun v => ‖localLogConvolution s a H v‖ ^ 2)
      (Set.uIcc (Y / 2) (5 * Y / 2)) :=
    ((localLogConvolution_continuousOn s a H).mono hsubset).norm.pow 2
  have c3 : ContinuousOn
      (fun v => ‖localConvolution s a H v - localLogConvolution s a H v‖ ^ 2)
      (Set.uIcc (Y / 2) (5 * Y / 2)) :=
    (((localConvolution_contDiff s a H).continuous.continuousOn.sub
      ((localLogConvolution_continuousOn s a H).mono hsubset)).norm).pow 2
  have hsplit : ∫ v in (Y / 2)..(5 * Y / 2), ‖localConvolution s a H v‖ ^ 2 ≤
      2 * (∫ v in (Y / 2)..(5 * Y / 2), ‖localLogConvolution s a H v‖ ^ 2) +
      2 * (∫ v in (Y / 2)..(5 * Y / 2),
        ‖localConvolution s a H v - localLogConvolution s a H v‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (c2.intervalIntegrable.const_mul 2)
        (c3.intervalIntegrable.const_mul 2)]
    exact intervalIntegral.integral_mono_on hab c1.intervalIntegrable
      ((c2.intervalIntegrable.const_mul 2).add (c3.intervalIntegrable.const_mul 2))
      (fun v _ => norm_sq_le_two _ _)
  have hlog := logKernel_energy_le (s := s) (a := a) hY hH hns
  have hJ := hW (H / Y) (div_pos hH hY) (fun t => phase (-(t * Real.log Y)) * dp s a t)
    (∑ n ∈ s, ‖a n‖) ((continuous_phase.comp (by fun_prop)).mul (continuous_dp s a))
    (fun t => by rw [norm_mul, norm_phase, one_mul]; exact norm_dp_le s a t)
  have hωX : ∫ t, omega (H / Y) j t * ‖phase (-(t * Real.log Y)) * dp s a t‖ ^ 2 = X := by
    rw [hX]; congr 1; funext t
    rw [norm_mul, norm_phase, one_mul, omega, zpow_neg, zpow_natCast]
  rw [hωX] at hJ
  have herr := error_energy hL s a hY hH1 hHY hs
  have hX0 : 0 ≤ X := integral_nonneg (fun t => by positivity)
  have hsq0 : 0 ≤ sqNorm s a := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have hlogJ : ∫ v in (Y / 2)..(5 * Y / 2), ‖localLogConvolution s a H v‖ ^ 2 ≤
      H ^ 2 / (4 * Real.pi ^ 2 * Y) * (C * X) :=
    hlog.trans (mul_le_mul_of_nonneg_left hJ (by positivity))
  have hconv : ∫ v : ℝ, ‖localConvolution s a H v‖ ^ 2 ≤
      2 * (H ^ 2 / (4 * Real.pi ^ 2 * Y) * (C * X)) +
      2 * (6 * (L : ℝ) ^ 2 * (H / Y) ^ 2 * H ^ 2 * sqNorm s a) := by
    rw [hsupp]
    refine hsplit.trans ?_
    linarith
  have hK1 : 2 * C / Real.pi ^ 2 ≤ 2 * C / Real.pi ^ 2 + 48 * (L : ℝ) ^ 2 + 1 := by
    have : 0 ≤ 48 * (L : ℝ) ^ 2 := by positivity
    linarith
  have hK2 : 48 * (L : ℝ) ^ 2 ≤ 2 * C / Real.pi ^ 2 + 48 * (L : ℝ) ^ 2 + 1 := by
    have : 0 ≤ 2 * C / Real.pi ^ 2 := by positivity
    linarith
  calc (∫ θ in (-1 / H)..(1 / H), ‖P5Core.localAdditivePolynomial s a θ‖ ^ 2)
      ≤ 4 / H ^ 2 * ∫ v : ℝ, ‖localConvolution s a H v‖ ^ 2 := hA
    _ ≤ 4 / H ^ 2 * (2 * (H ^ 2 / (4 * Real.pi ^ 2 * Y) * (C * X)) +
        2 * (6 * (L : ℝ) ^ 2 * (H / Y) ^ 2 * H ^ 2 * sqNorm s a)) :=
        mul_le_mul_of_nonneg_left hconv (by positivity)
    _ = 2 * C / Real.pi ^ 2 / Y * X + 48 * (L : ℝ) ^ 2 * (H / Y) ^ 2 * sqNorm s a := by
        field_simp
        ring
    _ ≤ (2 * C / Real.pi ^ 2 + 48 * (L : ℝ) ^ 2 + 1) / Y * X +
        (2 * C / Real.pi ^ 2 + 48 * (L : ℝ) ^ 2 + 1) * (H / Y) ^ 2 * sqNorm s a := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK1 hY.le) hX0
        · apply mul_le_mul_of_nonneg_right _ hsq0
          exact mul_le_mul_of_nonneg_right hK2 (by positivity)
end Erdos821.P5Energy
namespace Erdos821.P5Core
theorem LocalMellinEnergyTask_proof: LocalMellinEnergyTask :=
  Erdos821.P5Energy.local_mellin_energy
end Erdos821.P5Core
end
end

section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory
namespace Erdos821.P5Core
open Blueprint.Analytic
def integerAdditivePolynomial (s: Finset ℤ) (a: ℤ → ℂ) (θ: ℝ): ℂ :=
  ∑ n ∈ s, a n * e (θ * n)
def FourierArcTask: Prop :=
  (∀ (s t : Finset ℤ) (a b : ℤ → ℂ) (d : ℤ),
    (∑ n ∈ s, ∑ m ∈ t, if m = n + d then star (a n) * b m else 0) =
      ∫ θ in (0 : ℝ)..1,
        star (integerAdditivePolynomial s a θ) * integerAdditivePolynomial t b θ *
          e (-θ * d)) ∧
  (∀ (s : Finset ℤ) (a : ℤ → ℂ),
    (∫ θ in (0 : ℝ)..1, ‖integerAdditivePolynomial s a θ‖ ^ 2) =
      ∑ n ∈ s, ‖a n‖ ^ 2) ∧
  (∀ (F G M : ℝ → ℂ) (centers : Finset ℝ) (Δ A B E ε : ℝ),
    Continuous F → Continuous G → Continuous M →
    0 ≤ Δ → 0 ≤ A → 0 ≤ B → 0 ≤ E → 0 ≤ ε →
    (∫ θ in (0 : ℝ)..1, ‖F θ‖ ^ 2) ≤ A →
    (∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2) ≤ B →
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖M θ‖ ≤ 1) →
    (∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (∀ c ∈ centers, Δ < |θ - c|) → ‖M θ‖ ≤ ε) →
    (∀ c ∈ centers, (∫ θ in (c - Δ)..(c + Δ), ‖F θ‖ ^ 2) ≤ E) →
    ‖∫ θ in (0 : ℝ)..1, star (F θ) * G θ * M θ‖ ≤
      ε * Real.sqrt A * Real.sqrt B +
        (centers.card : ℝ) * Real.sqrt E * Real.sqrt B)
end Erdos821.P5Core
end
end

section
namespace Erdos408
open Filter Finset Real
private lemma primesIoc_natCast (m n: ℕ) :
    primesIoc m n = (Ioc m n).filter Nat.Prime := by
  simp [primesIoc]
private lemma exists_sum_F_div_le: ∃ V: ℝ, 0 ≤ V ∧ ∀ y t: ℝ, 1 ≤ y → y ≤ t → t ≤ 2 * y →
    ∑ q ∈ primesIoc y t, (F q : ℝ) / q ≤ V := by
  obtain ⟨E, hE0, hE⟩ := mertens_first
  have hl2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨(log 2 + E) / log 2, by positivity, fun y t hy hyt ht => ?_⟩
  calc ∑ q ∈ primesIoc y t, (F q : ℝ) / q
      ≤ ∑ q ∈ primesIoc y t, log q / q / log 2 := by
        refine sum_le_sum fun q hq => ?_
        have hq := (mem_primesIoc.1 hq).1
        rw [div_right_comm]
        gcongr
        exact F_le_log_div_log_two hq.ne_zero
    _ = (∑ q ∈ primesIoc y t, log q / q) / log 2 := by rw [sum_div]
    _ ≤ (log 2 + E) / log 2 := by
        gcongr
        have h1 := (abs_le.1 (hE y t hy hyt)).2
        have h2 : log (t / y) ≤ log 2 :=
          log_le_log (div_pos (by linarith) (by linarith)) ((div_le_iff₀ (by linarith)).2 ht)
        linarith
private lemma exists_harmonicF_bounds: ∃ E: ℝ, ∀ x: ℝ, 1 ≤ x →
    (log x - E) / log 3 ≤ harmonicF x ∧ harmonicF x ≤ (log x + E) / log 2 := by
  obtain ⟨E, hE0, hE⟩ := mertens_first
  refine ⟨E, fun x hx => ?_⟩
  have h := abs_le.1 (hE 1 x le_rfl hx)
  rw [div_one] at h
  have hsum : ∀ c : ℝ, ∑ q ∈ primesIoc 1 x, log q / q / c =
      (∑ q ∈ primesIoc 1 x, log q / q) / c := fun c => by rw [sum_div]
  constructor
  · calc (log x - E) / log 3 ≤ (∑ q ∈ primesIoc 1 x, log q / q) / log 3 := by
          gcongr; linarith
      _ = ∑ q ∈ primesIoc 1 x, log q / q / log 3 := (hsum _).symm
      _ ≤ harmonicF x := by
          refine sum_le_sum fun q hq => ?_
          have hq := (mem_primesIoc.1 hq).1
          rw [div_right_comm]
          gcongr
          exact log_div_log_three_le_F hq.ne_zero
  · calc harmonicF x ≤ ∑ q ∈ primesIoc 1 x, log q / q / log 2 := by
          refine sum_le_sum fun q hq => ?_
          have hq := (mem_primesIoc.1 hq).1
          rw [div_right_comm]
          gcongr
          exact F_le_log_div_log_two hq.ne_zero
      _ = (∑ q ∈ primesIoc 1 x, log q / q) / log 2 := hsum _
      _ ≤ (log x + E) / log 2 := by gcongr; linarith
private lemma sum_Ico_le_sub {a g: ℕ → ℝ} {m n: ℕ} (hmn: m ≤ n)
    (h : ∀ k, m ≤ k → k < n → a k ≤ g (k + 1) - g k) : ∑ k ∈ Ico m n, a k ≤ g n - g m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [sum_Ico_succ_top hmn]
    have h1 := ih fun k hk hkn => h k hk (by omega)
    have h2 := h n hmn (by omega)
    linarith
private lemma exists_abs_sub_le {u ρ: ℕ → ℝ} {N: ℕ} (hρ: Tendsto ρ atTop (nhds 0))
    (h : ∀ n, N ≤ n → ∀ m, n ≤ m → |u m - u n| ≤ ρ n) :
    ∃ a, ∀ n, N ≤ n → |u n - a| ≤ ρ n := by
  have hu : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨n, hn, hnN⟩ := ((hρ.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop N)).exists
    exact ⟨n, fun m hm => (h n hnN m hm).trans_lt hn⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨a, fun n hn => ?_⟩
  rw [abs_sub_comm]
  exact le_of_tendsto ((ha.sub_const _).abs) (eventually_atTop.2 ⟨n, fun m hm => h n hn m hm⟩)
private lemma eventually_log_pow_le (n: ℕ): ∀ᶠ x: ℝ in atTop, log x ^ n ≤ x := by
  filter_upwards [isLittleO_pow_log_id_atTop.bound one_pos, eventually_ge_atTop 1] with x hx hx1
  rwa [norm_of_nonneg (pow_nonneg (log_nonneg hx1) _), id, norm_of_nonneg (by linarith),
    one_mul] at hx
private lemma eventually_log_pow_le_nat (n: ℕ): ∀ᶠ k: ℕ in atTop, log k ^ n ≤ k :=
  tendsto_natCast_atTop_atTop.eventually (eventually_log_pow_le n)
private lemma tendsto_log_nat: Tendsto (fun k: ℕ => log k) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
private lemma tendsto_log_log_pow (n: ℕ) (hn: n ≠ 0) :
    Tendsto (fun x : ℝ => log (log x) ^ n) atTop atTop :=
  (tendsto_pow_atTop hn).comp (tendsto_log_atTop.comp tendsto_log_atTop)
private lemma pow_five_sub_bounds {x y: ℝ} (hx: 0 ≤ x) (hxy: x ≤ y) :
    5 * x ^ 4 * (y - x) ≤ y ^ 5 - x ^ 5 ∧ y ^ 5 - x ^ 5 ≤ 5 * y ^ 4 * (y - x) := by
  have hy : 0 ≤ y := hx.trans hxy
  have e : y ^ 5 - x ^ 5 = (y - x) * (y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4) := by
    ring
  have h1 := pow_le_pow_left₀ hx hxy 2
  have h2 := pow_le_pow_left₀ hx hxy 3
  have h3 := pow_le_pow_left₀ hx hxy 4
  have hs1 : 5 * x ^ 4 ≤ y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right h2 hx, mul_le_mul_of_nonneg_right h1 (sq_nonneg x),
      mul_le_mul_of_nonneg_right hxy (pow_nonneg hx 3)]
  have hs2 : y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4 ≤ 5 * y ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hxy (pow_nonneg hy 3),
      mul_le_mul_of_nonneg_left h1 (sq_nonneg y), mul_le_mul_of_nonneg_left h2 hy]
  have hyx : 0 ≤ y - x := by linarith
  rw [e]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hs1 hyx]
  · nlinarith [mul_le_mul_of_nonneg_left hs2 hyx]
private lemma log_succ_bounds {k: ℕ} (hk: 3 ≤ k) :
    1 ≤ log k ∧ log k ≤ log (k + 1) ∧ log (k + 1) ≤ 2 * log k ∧
      1 / (2 * k) ≤ log (k + 1) - log k ∧ log (k + 1) - log k ≤ 1 / k := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  refine ⟨?_, log_le_log hk0 (by linarith), ?_, ?_, ?_⟩
  · rw [le_log_iff_exp_le hk0]
    linarith [exp_one_lt_d9]
  · rw [← log_rpow hk0, show ((k : ℝ) ^ (2 : ℝ)) = k * k by rw [rpow_two, sq]]
    exact log_le_log (by linarith) (by nlinarith)
  · rw [← log_div (by linarith) hk0.ne']
    have := one_sub_inv_le_log_of_pos (x := (k + 1) / k) (by positivity)
    have e : 1 - ((k + 1) / k : ℝ)⁻¹ = 1 / (k + 1) := by field_simp; ring
    rw [e] at this
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans this
  · rw [← log_div (by linarith) hk0.ne']
    have := log_le_sub_one_of_pos (x := (k + 1) / k) (by positivity)
    rw [add_div, div_self hk0.ne'] at this ⊢
    linarith
private lemma one_div_mul_log_pow_six_le {k: ℕ} (hk: 3 ≤ k) :
    1 / (k * log k ^ 6) ≤ 13 / log k ^ 5 - 13 / log (k + 1) ^ 5 := by
  obtain ⟨hx1, hxy, hy2, hd1, -⟩ := log_succ_bounds hk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  set x := log k
  set y := log (k + 1)
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h5 := (pow_five_sub_bounds hx0.le hxy).1
  have hy5 : y ^ 5 ≤ 32 * x ^ 5 := by
    calc y ^ 5 ≤ (2 * x) ^ 5 := pow_le_pow_left₀ hy0.le hy2 5
      _ = 32 * x ^ 5 := by ring
  have hkd : 1 ≤ (y - x) * (2 * k) := (div_le_iff₀ (by positivity)).1 hd1
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ k * x ^ 6),
    mul_le_mul_of_nonneg_left hy5 (by positivity : (0 : ℝ) ≤ x ^ 5),
    mul_le_mul_of_nonneg_left hkd (by positivity : (0 : ℝ) ≤ x ^ 10),
    mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ x ^ 10) (by linarith : 0 ≤ y - x))
      hk0.le]
private lemma one_div_log_pow_five_le {k: ℕ} (hk: 3 ≤ k) (hlog: 160 ≤ log k) :
    1 / log k ^ 5 ≤ 64 * (k + 1) / log (k + 1) ^ 5 - 64 * k / log k ^ 5 := by
  obtain ⟨hx1, hxy, hy2, -, hd2⟩ := log_succ_bounds hk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  set x := log k
  set y := log (k + 1)
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h5 := (pow_five_sub_bounds hx0.le hxy).2
  have hy4 : y ^ 4 ≤ 16 * x ^ 4 := by
    calc y ^ 4 ≤ (2 * x) ^ 4 := pow_le_pow_left₀ hy0.le hy2 4
      _ = 16 * x ^ 4 := by ring
  have hy5 : y ^ 5 ≤ 32 * x ^ 5 := by
    calc y ^ 5 ≤ (2 * x) ^ 5 := pow_le_pow_left₀ hy0.le hy2 5
      _ = 32 * x ^ 5 := by ring
  have hkd : (y - x) * k ≤ 1 := (le_div_iff₀ hk0).1 (by simpa using hd2)
  have hA : k * (y ^ 5 - x ^ 5) ≤ 80 * x ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left h5 hk0.le,
      mul_le_mul_of_nonneg_left hkd (by positivity : (0 : ℝ) ≤ 5 * y ^ 4)]
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ x ^ 5),
    mul_le_mul_of_nonneg_left hy5 (by positivity : (0 : ℝ) ≤ x ^ 5),
    mul_nonneg (by positivity : (0 : ℝ) ≤ x ^ 9) (by linarith : (0 : ℝ) ≤ x - 160)]
private lemma dyad_log_bounds {k: ℕ} (hk: 3 ≤ k) {t: ℝ} (ht: 2 ^ k ≤ t)
    (ht' : t ≤ 2 ^ (k + 1)) :
    k * log 2 ≤ log t ∧ log t ≤ (k + 1) * log 2 ∧ log k / 2 ≤ log (log t) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hl2 := log_two_gt_d9
  have hk0 : (0 : ℝ) < k := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hkl : 0 < k * log 2 := mul_pos hk0 (log_pos one_lt_two)
  have h1 : k * log 2 ≤ log t := by
    rw [← log_pow]
    exact log_le_log (by positivity) ht
  refine ⟨h1, ?_, ?_⟩
  · rw [← Nat.cast_succ, ← log_pow]
    exact log_le_log ht0 ht'
  · have h22 : (1 : ℝ) / 3 ≤ log 2 ^ 2 := by nlinarith
    have h2 : log k ≤ log ((k * log 2) ^ 2) := by
      refine log_le_log hk0 ?_
      calc (k : ℝ) = k * (3 * (1 / 3)) := by ring
        _ ≤ k * (k * log 2 ^ 2) := by gcongr
        _ = (k * log 2) ^ 2 := by ring
    rw [log_pow, Nat.cast_ofNat] at h2
    have h3 : log (k * log 2) ≤ log (log t) := log_le_log hkl h1
    linarith
noncomputable def dyadH (k : ℕ) : ℝ :=
  ∑ p ∈ primesIoc (2 ^ k) (2 ^ (k + 1)), (1 : ℝ) / p
noncomputable def dyadP (K : ℕ) : ℝ :=
  ∏ j ∈ range K, (1 + dyadH j)
private lemma dyadH_nonneg (k: ℕ): 0 ≤ dyadH k :=
  sum_nonneg fun _ _ => by positivity
private lemma dyadP_pos (K: ℕ): 0 < dyadP K :=
  prod_pos fun j _ => by linarith [dyadH_nonneg j]
private lemma dyadP_succ (K: ℕ): dyadP (K + 1) = dyadP K * (1 + dyadH K) :=
  prod_range_succ _ _
private lemma sum_Ico_dyad (g: ℕ → ℝ) {K K' : ℕ} (hKK' : K ≤ K') :
    ∑ j ∈ Ico K K', ∑ p ∈ primesIoc (2 ^ j) (2 ^ (j + 1)), g p =
      ∑ p ∈ primesIoc (2 ^ K) (2 ^ K'), g p := by
  induction K', hKK' using Nat.le_induction with
  | base => simp [primesIoc, Finset.Ioc_self]
  | succ K' hKK' ih =>
    rw [sum_Ico_succ_top hKK', ih, sum_primesIoc_add _ (pow_le_pow_right₀ one_le_two hKK')
      (pow_le_pow_right₀ one_le_two K'.le_succ)]
private lemma exists_abs_sum_Ico_dyadH_sub_le: ∃ E: ℝ, 0 ≤ E ∧ ∀ K K' : ℕ, 1 ≤ K → K ≤ K' →
    |∑ j ∈ Ico K K', dyadH j - (log K' - log K)| ≤ E / K := by
  obtain ⟨E, hE0, hE⟩ := mertens_second
  have hl2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨E / log 2, by positivity, fun K K' hK hKK' => ?_⟩
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hK'0 : (0 : ℝ) < K' := Nat.cast_pos.2 (by omega)
  have h := hE (2 ^ K) (2 ^ K') (by simpa using pow_le_pow_right₀ one_le_two hK)
    (pow_le_pow_right₀ one_le_two hKK')
  rw [log_pow, log_pow, mul_div_mul_right _ _ hl2.ne', log_div hK'0.ne' hK0.ne'] at h
  unfold dyadH
  rw [sum_Ico_dyad _ hKK', div_div, mul_comm]
  exact h
private lemma exists_dyadH_le: ∃ c: ℝ, 0 ≤ c ∧ ∀ k: ℕ, 1 ≤ k → dyadH k ≤ c / k := by
  obtain ⟨E, hE0, hE⟩ := exists_abs_sum_Ico_dyadH_sub_le
  refine ⟨1 + E, by positivity, fun k hk => ?_⟩
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h := (abs_le.1 (hE k (k + 1) hk k.le_succ)).2
  rw [Nat.Ico_succ_singleton, sum_singleton, Nat.cast_succ, ← log_div (by positivity) hk0.ne']
    at h
  rw [add_div, div_self hk0.ne'] at h
  have hlog := log_le_sub_one_of_pos (x := (k + 1) / k) (by positivity)
  rw [add_div, div_self hk0.ne', add_sub_cancel_left] at hlog
  rw [add_div]
  linarith
private lemma exists_dyadP_sub: ∃ c E: ℝ, 0 < c ∧ 0 ≤ E ∧
    ∀ᶠ K : ℕ in atTop, |dyadP K - c * K| ≤ E ∧ c * K / 2 ≤ dyadP K := by
  obtain ⟨E, hE0, hE⟩ := exists_abs_sum_Ico_dyadH_sub_le
  obtain ⟨ch, hch0, hch⟩ := exists_dyadH_le
  set Ev := E + 2 * ch ^ 2
  have hlogP (K : ℕ) : log (dyadP K) = ∑ j ∈ range K, log (1 + dyadH j) :=
    log_prod fun j _ => by linarith [dyadH_nonneg j]
  set v : ℕ → ℝ := fun K => log (dyadP K) - log K
  have hv : ∀ K, 1 ≤ K → ∀ K', K ≤ K' → |v K' - v K| ≤ Ev / K := by
    intro K hK K' hKK'
    have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have hsplit : v K' - v K = (∑ j ∈ Ico K K', dyadH j - (log K' - log K)) -
        ∑ j ∈ Ico K K', (dyadH j - log (1 + dyadH j)) := by
      simp only [v, hlogP, sum_sub_distrib, sum_Ico_eq_sub _ hKK']
      ring
    have h2 : ∑ j ∈ Ico K K', (dyadH j - log (1 + dyadH j)) ≤ 2 * ch ^ 2 / K := by
      have := sum_Ico_le_sub (a := fun j => dyadH j - log (1 + dyadH j))
          (g := fun j : ℕ => -(2 * ch ^ 2 / j)) hKK' fun j hj _ => by
        have hj0 : (0 : ℝ) < j := Nat.cast_pos.2 (by omega)
        have hh0 := dyadH_nonneg j
        have hhj := hch j (by omega)
        have hlog := one_sub_inv_le_log_of_pos (x := 1 + dyadH j) (by linarith)
        have e : 1 - (1 + dyadH j)⁻¹ = dyadH j - dyadH j ^ 2 / (1 + dyadH j) := by
          field_simp; ring
        have h1 : dyadH j ^ 2 / (1 + dyadH j) ≤ dyadH j ^ 2 :=
          div_le_self (sq_nonneg _) (by linarith)
        have h3 : dyadH j ^ 2 ≤ (ch / j) ^ 2 := pow_le_pow_left₀ hh0 hhj 2
        have h4 : (ch / j) ^ 2 ≤ 2 * ch ^ 2 / j - 2 * ch ^ 2 / (j + 1) := by
          rw [div_pow, div_sub_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ch) hj0.le) (by linarith : (0 : ℝ) ≤ j - 1)]
        push_cast
        linarith
      have hK'0 : (0 : ℝ) ≤ 2 * ch ^ 2 / K' := by positivity
      linarith
    have h3 : 0 ≤ ∑ j ∈ Ico K K', (dyadH j - log (1 + dyadH j)) :=
      sum_nonneg fun j _ => by
        have := log_le_sub_one_of_pos (x := 1 + dyadH j) (by linarith [dyadH_nonneg j])
        linarith
    have h1 := hE K K' hK hKK'
    rw [hsplit, show Ev / K = E / K + 2 * ch ^ 2 / K by rw [add_div]]
    exact (abs_sub _ _).trans (add_le_add h1 (by rw [abs_of_nonneg h3]; exact h2))
  obtain ⟨c₀, hc₀⟩ := exists_abs_sub_le (tendsto_const_div_atTop_nhds_zero_nat Ev) hv
  have hEv : 0 ≤ Ev := by positivity
  refine ⟨exp c₀, 2 * exp c₀ * Ev, exp_pos _, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * Ev)] with K hK hKE
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hδ := hc₀ K hK
  have hδ1 : |v K - c₀| ≤ 1 := hδ.trans ((div_le_one hK0).2 (by linarith))
  have hPK : dyadP K - exp c₀ * K = K * exp c₀ * (exp (v K - c₀) - 1) := by
    simp only [v]
    rw [exp_sub, exp_sub, exp_log (dyadP_pos K), exp_log hK0]
    field_simp
  have hbound : |dyadP K - exp c₀ * K| ≤ 2 * exp c₀ * Ev := by
    rw [hPK, abs_mul, abs_of_pos (by positivity)]
    calc K * exp c₀ * |exp (v K - c₀) - 1| ≤ K * exp c₀ * (2 * (Ev / K)) := by
          gcongr
          exact (abs_exp_sub_one_le hδ1).trans (by linarith)
      _ = 2 * exp c₀ * Ev := by field_simp
  refine ⟨hbound, ?_⟩
  have := (abs_le.1 hbound).1
  nlinarith [exp_pos c₀]
private lemma exists_sum_dyadH_le: ∃ E: ℝ, 0 ≤ E ∧ ∀ K: ℕ, 1 ≤ K →
    ∑ k ∈ range K, dyadH k ≤ log K + E ∧ |∑ k ∈ range K, k * dyadH k - K| ≤ log K + E := by
  obtain ⟨E₁, hE₁0, hE₁⟩ := mertens_first
  obtain ⟨E₂, hE₂0, hE₂⟩ := exists_abs_sum_Ico_dyadH_sub_le
  have hl2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨dyadH 0 + E₂ + E₁ / log 2, by linarith [dyadH_nonneg 0, div_nonneg hE₁0 hl2.le],
    fun K hK => ?_⟩
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hlogK : 0 ≤ log K := log_nonneg (Nat.one_le_cast.2 hK)
  have hS : ∑ k ∈ range K, dyadH k ≤ log K + (dyadH 0 + E₂) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hK]
    have := (abs_le.1 (hE₂ 1 K le_rfl hK)).2
    simp only [Nat.cast_one, log_one, sub_zero, div_one] at this
    linarith
  set L : ℕ → ℝ := fun k => ∑ p ∈ primesIoc (2 ^ k) (2 ^ (k + 1)), log p / p
  have hL (k : ℕ) : k * dyadH k ≤ L k / log 2 ∧ L k / log 2 ≤ k * dyadH k + dyadH k := by
    simp only [L, dyadH, mul_sum, sum_div, ← sum_add_distrib]
    constructor <;> refine sum_le_sum fun p hp => ?_ <;>
      obtain ⟨hp, hlo, hhi⟩ := mem_primesIoc.1 hp <;>
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    · have : k * log 2 ≤ log p := by rw [← log_pow]; exact log_le_log (by positivity) hlo.le
      rw [mul_one_div, div_right_comm]
      gcongr
      rwa [le_div_iff₀ hl2]
    · have : log p ≤ (k + 1) * log 2 := by
        rw [← Nat.cast_succ, ← log_pow]; exact log_le_log hp0 hhi
      rw [mul_one_div, div_right_comm, ← add_div]
      gcongr
      rwa [div_le_iff₀ hl2]
  have hsumL : |∑ k ∈ range K, L k / log 2 - K| ≤ E₁ / log 2 := by
    have h := hE₁ 1 (2 ^ K) le_rfl (one_le_pow₀ one_le_two)
    rw [div_one, log_pow] at h
    rw [← sum_div, range_eq_Ico]
    simp only [L]
    rw [sum_Ico_dyad _ (Nat.zero_le K), pow_zero, show (K : ℝ) = K * log 2 / log 2 by
      field_simp, ← sub_div, abs_div, abs_of_pos hl2]
    gcongr
  have h1 := sum_le_sum fun k (_ : k ∈ range K) => (hL k).1
  have h2 := sum_le_sum fun k (_ : k ∈ range K) => (hL k).2
  rw [sum_add_distrib] at h2
  have h3 := abs_le.1 hsumL
  refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith [dyadH_nonneg 0]⟩⟩
private lemma div_dyadP_eq {X f: ℕ → ℝ} {k₀: ℕ}
    (hX : ∀ k, k₀ ≤ k → X (k + 1) = X k * (1 + dyadH k) + f k) {K : ℕ} (hK : k₀ ≤ K) :
    X K / dyadP K = X k₀ / dyadP k₀ + ∑ k ∈ Ico k₀ K, f k / dyadP (k + 1) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    have h1 : 0 < 1 + dyadH K := by linarith [dyadH_nonneg K]
    have h2 := dyadP_pos K
    rw [sum_Ico_succ_top hK, ← add_assoc, ← ih, hX K hK, dyadP_succ]
    field_simp
private lemma renewal_abs_sum_Ioc_mul_leFromRenewal {a w: ℕ → ℝ} {m n: ℕ} {M: ℝ} (hmn: m ≤ n)
    (hw : ∀ i, m < i → w (i + 1) ≤ w i) (hw0 : 0 ≤ w (n + 1))
    (hS : ∀ j, m ≤ j → j ≤ n → |∑ i ∈ Ioc m j, a i| ≤ M) :
    |∑ i ∈ Ioc m n, a i * w i| ≤ M * w (m + 1) := by
  have key : ∀ j, m ≤ j → j ≤ n →
      |∑ i ∈ Ioc m j, a i * w i - (∑ i ∈ Ioc m j, a i) * w (j + 1)| ≤
        M * (w (m + 1) - w (j + 1)) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; simp [Finset.Ioc_self]
    | succ j hj ih =>
      intro hjn
      have e : ∑ i ∈ Ioc m (j + 1), a i * w i - (∑ i ∈ Ioc m (j + 1), a i) * w (j + 1 + 1) =
          (∑ i ∈ Ioc m j, a i * w i - (∑ i ∈ Ioc m j, a i) * w (j + 1)) +
            (∑ i ∈ Ioc m (j + 1), a i) * (w (j + 1) - w (j + 1 + 1)) := by
        rw [sum_Ioc_succ_top hj, sum_Ioc_succ_top hj]
        ring
      have hwj : 0 ≤ w (j + 1) - w (j + 1 + 1) := by linarith [hw (j + 1) (by omega)]
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hwj]
      have := mul_le_mul_of_nonneg_right (hS (j + 1) (by omega) hjn) hwj
      linarith [ih (by omega)]
  have h1 := key n hmn le_rfl
  have h2 := mul_le_mul_of_nonneg_right (hS n hmn le_rfl) hw0
  rw [← abs_of_nonneg hw0, ← abs_mul] at h2
  calc |∑ i ∈ Ioc m n, a i * w i|
      ≤ |∑ i ∈ Ioc m n, a i * w i - (∑ i ∈ Ioc m n, a i) * w (n + 1)| +
        |(∑ i ∈ Ioc m n, a i) * w (n + 1)| := by
          have := abs_add_le (∑ i ∈ Ioc m n, a i * w i - (∑ i ∈ Ioc m n, a i) * w (n + 1))
            ((∑ i ∈ Ioc m n, a i) * w (n + 1))
          rwa [sub_add_cancel] at this
    _ ≤ M * w (m + 1) := by rw [abs_of_nonneg hw0] at h2; linarith
private lemma abs_sum_dyad_sub_le {K₀: ℝ} (hK₀: 0 ≤ K₀)
    (hπ : ∀ x : ℝ, 2 ≤ x → ((primesIoc 1 x).card : ℝ) ≤ K₀ * x / log x)
    {g : ℕ → ℝ} {Φ : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) {ε V : ℝ}
    (hA : ∀ t : ℝ, 2 ^ k ≤ t → t ≤ 2 ^ (k + 1) →
      |∑ p ∈ primesIoc 1 t, g p - (primesIoc 1 t).card * Φ t| ≤ 2 ^ k * ε)
    (hV : ∀ t : ℝ, 2 ^ k ≤ t → t ≤ 2 ^ (k + 1) → |Φ t - Φ (2 ^ k)| ≤ V) :
    |∑ p ∈ primesIoc (2 ^ k) (2 ^ (k + 1)), (g p - Φ (2 ^ k)) / p| ≤
      2 * ε + 4 * K₀ * V / (k * log 2) := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hV0 : 0 ≤ V := by
    have := hV (2 ^ k) le_rfl (by rw [pow_succ]; linarith)
    rwa [sub_self, abs_zero] at this
  set φ := Φ (2 ^ k)
  set M := 2 ^ k * ε + K₀ * 2 ^ (k + 1) * V / (k * log 2)
  have hM : ∀ t : ℝ, 2 ^ k ≤ t → t ≤ 2 ^ (k + 1) →
      |∑ p ∈ primesIoc 1 t, (g p - φ)| ≤ M := by
    intro t ht ht'
    have hlog : k * log 2 ≤ log t := by
      rw [← log_pow]; exact log_le_log h2k ht
    have hπt : ((primesIoc 1 t).card : ℝ) ≤ K₀ * 2 ^ (k + 1) / (k * log 2) :=
      (hπ t (le_trans (by simpa using pow_le_pow_right₀ one_le_two hk) ht)).trans
        (div_le_div₀ (by positivity) (by gcongr) (by positivity) hlog)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul,
      show ∑ p ∈ primesIoc 1 t, g p - (primesIoc 1 t).card * φ =
        (∑ p ∈ primesIoc 1 t, g p - (primesIoc 1 t).card * Φ t) +
          (primesIoc 1 t).card * (Φ t - φ) by ring]
    refine (abs_add_le _ _).trans (add_le_add (hA t ht ht') ?_)
    rw [abs_mul, Nat.abs_cast, mul_div_right_comm]
    exact mul_le_mul hπt (hV t ht ht') (abs_nonneg _) (by positivity)
  set N := 2 ^ k
  have hN : ((2 : ℝ) ^ k) = (N : ℝ) := by simp [N]
  have hN' : ((2 : ℝ) ^ (k + 1)) = ((2 * N : ℕ) : ℝ) := by simp [N, pow_succ, mul_comm]
  set a : ℕ → ℝ := fun i => if i.Prime then g i - φ else 0
  have hsum : ∑ p ∈ primesIoc (2 ^ k) (2 ^ (k + 1)), (g p - φ) / p =
      ∑ i ∈ Ioc N (2 * N), a i * (1 / (i : ℝ)) := by
    rw [hN, hN', primesIoc_natCast, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [a]
    split_ifs <;> simp [div_eq_mul_inv]
  have hpartial : ∀ j, N ≤ j → j ≤ 2 * N → |∑ i ∈ Ioc N j, a i| ≤ 2 * M := by
    intro j hj hj'
    have hjr : (2 : ℝ) ^ k ≤ j := by rw [hN]; exact_mod_cast hj
    have hjr' : (j : ℝ) ≤ 2 ^ (k + 1) := by rw [hN']; exact_mod_cast hj'
    have e : ∑ i ∈ Ioc N j, a i =
        ∑ p ∈ primesIoc 1 (j : ℝ), (g p - φ) - ∑ p ∈ primesIoc 1 (2 ^ k), (g p - φ) := by
      rw [← sum_primesIoc_add _ (one_le_pow₀ one_le_two) hjr, add_sub_cancel_left, hN,
        primesIoc_natCast, sum_filter]
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith [hM j hjr hjr', hM (2 ^ k) le_rfl (by rw [pow_succ]; linarith)]
  rw [hsum]
  have hNpos : (0 : ℝ) < N := by rw [← hN]; exact h2k
  have hN2 : N ≤ 2 * N := by rw [two_mul]; exact Nat.le_add_left N N
  refine (renewal_abs_sum_Ioc_mul_leFromRenewal hN2 (fun i hi => ?_) (by positivity) hpartial).trans ?_
  · have : (0 : ℝ) < i := Nat.cast_pos.2 (Nat.zero_lt_of_lt hi)
    push_cast
    gcongr
    linarith
  · have hM0 : 0 ≤ 2 * M := (abs_nonneg _).trans (hpartial N le_rfl hN2)
    calc 2 * M * (1 / ((N + 1 : ℕ) : ℝ)) ≤ 2 * M * (1 / N) := by
          gcongr; linarith
      _ = 2 * ε + 4 * K₀ * V / (k * log 2) := by
          rw [← hN]; simp only [M, pow_succ]; field_simp; ring
private lemma eventually_dyad {P: ℝ → Prop} (h: ∀ᶠ t: ℝ in atTop, P t) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℝ, 2 ^ k ≤ t → P t := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 h
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop t₀]
    with k hk t ht using ht₀ t (hk.trans ht)
private lemma exists_of_dyadic {G: ℝ → ℝ} {n: ℕ} {C: ℝ}
    (h : ∀ᶠ K : ℕ in atTop, ∀ x : ℝ, 2 ^ K ≤ x → x < 2 ^ (K + 1) →
      |G x| ≤ C * K ^ n / log K ^ 5) :
    ∃ K' : ℝ, ∀ᶠ x : ℝ in atTop, |G x| ≤ K' * log x ^ n / log (log x) ^ 5 := by
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 h
  have hl2 := log_two_gt_d9
  have hl2' := log_two_lt_d9
  refine ⟨32 * |C| / log 2 ^ n, ?_⟩
  filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ max K₁ 3)] with x hx
  have hx8 : (2 : ℝ) ^ 3 ≤ x := le_trans (pow_le_pow_right₀ one_le_two (le_max_right _ _)) hx
  have hfl0 : ⌊x⌋₊ ≠ 0 := (Nat.floor_pos.2 (by linarith)).ne'
  set K := Nat.log 2 ⌊x⌋₊
  have hKK : max K₁ 3 ≤ K :=
    Nat.le_log_of_pow_le one_lt_two (Nat.le_floor (by exact_mod_cast hx))
  have hlo : (2 : ℝ) ^ K ≤ x :=
    le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hfl0) (Nat.floor_le (by linarith))
  have hhi : x < 2 ^ (K + 1) := by
    have h' : (⌊x⌋₊ : ℝ) + 1 ≤ 2 ^ (K + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two ⌊x⌋₊
    linarith [Nat.lt_floor_add_one x]
  have hK3 : 3 ≤ K := le_of_max_le_right hKK
  have hK3' : (3 : ℝ) ≤ K := by exact_mod_cast hK3
  have hG := hK₁ K (le_of_max_le_left hKK) x hlo hhi
  obtain ⟨hlx, hlx', hT⟩ := dyad_log_bounds hK3 hlo hhi.le
  have hlogK := (log_succ_bounds hK3).1
  have hT0 : 0 < log (log x) := by linarith
  have hT2 : log (log x) / 2 ≤ log K := by
    have : log (log x) ≤ log ((K : ℝ) ^ 2) :=
      log_le_log (by nlinarith) (by nlinarith)
    rw [log_pow] at this
    push_cast at this
    linarith
  have hKx : (K : ℝ) ≤ log x / log 2 := (le_div_iff₀ (by linarith)).2 hlx
  have hlx0 : 0 < log x := by nlinarith
  calc |G x| ≤ C * K ^ n / log K ^ 5 := hG
    _ ≤ |C| * K ^ n / log K ^ 5 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
          (pow_pos (by linarith) 5).le
    _ ≤ |C| * (log x / log 2) ^ n / (log (log x) / 2) ^ 5 :=
        div_le_div₀ (mul_nonneg (abs_nonneg C) (pow_nonneg (div_nonneg hlx0.le (by linarith)) n))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg K) hKx n) (abs_nonneg C))
          (pow_pos (by linarith) 5) (pow_le_pow_left₀ (by linarith) hT2 5)
    _ = 32 * |C| / log 2 ^ n * log x ^ n / log (log x) ^ 5 := by
        rw [div_pow, div_pow]
        field_simp
        ring
private lemma abs_harmonicF_sub_le {V: ℝ}
    (hV : ∀ y t : ℝ, 1 ≤ y → y ≤ t → t ≤ 2 * y → ∑ q ∈ primesIoc y t, (F q : ℝ) / q ≤ V)
    {k : ℕ} {t : ℝ} (ht : 2 ^ k ≤ t) (ht' : t ≤ 2 ^ (k + 1)) :
    |harmonicF t - harmonicF (2 ^ k)| ≤ V := by
  have hsplit := sum_primesIoc_add (fun q => (F q : ℝ) / q) (one_le_pow₀ one_le_two) ht
  have hpos : 0 ≤ ∑ q ∈ primesIoc (2 ^ k) t, (F q : ℝ) / q := sum_nonneg fun _ _ => by
    positivity
  simp only [harmonicF] at hsplit ⊢
  rw [← hsplit, add_sub_cancel_left, abs_of_nonneg hpos]
  exact hV _ t (one_le_pow₀ one_le_two) ht (by rw [← pow_succ']; exact ht')
private lemma exists_harmonicF_step {K: ℝ}
    (h : ∀ᶠ t : ℝ in atTop,
      |primeF t - (primesIoc 1 t).card * harmonicF t| ≤ K * t / log (log t) ^ 6) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      |harmonicF (2 ^ (k + 1)) - harmonicF (2 ^ k) * (1 + dyadH k)| ≤ C / log k ^ 6 := by
  obtain ⟨V, hV0, hV⟩ := exists_sum_F_div_le
  obtain ⟨K₀, hK₀, hπ⟩ := card_primesIoc_le
  have hl2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨256 * |K| + 4 * K₀ * V / log 2, by positivity, ?_⟩
  filter_upwards [eventually_dyad h, eventually_ge_atTop 3, eventually_log_pow_le_nat 6]
    with k hk hk3 hlog6
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hlogk := (log_succ_bounds hk3).1
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have h2k' : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ one_le_two k.le_succ
  have e : harmonicF (2 ^ (k + 1)) - harmonicF (2 ^ k) * (1 + dyadH k) =
      ∑ q ∈ primesIoc (2 ^ k) (2 ^ (k + 1)), ((F q : ℝ) - harmonicF (2 ^ k)) / q := by
    have hsplit : harmonicF (2 ^ (k + 1)) = harmonicF (2 ^ k) +
        ∑ q ∈ primesIoc (2 ^ k) (2 ^ (k + 1)), (F q : ℝ) / q :=
      (sum_primesIoc_add _ h2k h2k').symm
    rw [hsplit, dyadH, mul_add, mul_one, mul_sum, add_sub_add_left_eq_sub, ← sum_sub_distrib]
    exact sum_congr rfl fun q _ => by ring
  rw [e]
  refine (abs_sum_dyad_sub_le hK₀ hπ (g := fun q => (F q : ℝ)) (by omega)
    (ε := 128 * |K| / log k ^ 6) (V := V) (fun t ht ht' => ?_) (fun t ht ht' => ?_)).trans ?_
  · obtain ⟨-, -, hT⟩ := dyad_log_bounds hk3 ht ht'
    calc _ ≤ K * t / log (log t) ^ 6 := hk t ht
      _ ≤ |K| * 2 ^ (k + 1) / (log k / 2) ^ 6 :=
          div_le_div₀ (by positivity) (mul_le_mul (le_abs_self K) ht' (by linarith)
            (abs_nonneg K)) (by positivity) (pow_le_pow_left₀ (by positivity) hT 6)
      _ = 2 ^ k * (128 * |K| / log k ^ 6) := by
          rw [pow_succ, div_pow]
          field_simp
          ring
  · exact abs_harmonicF_sub_le hV ht ht'
  · have h1 : 1 / (k : ℝ) ≤ 1 / log k ^ 6 :=
      one_div_le_one_div_of_le (by positivity) hlog6
    have h2 : 4 * K₀ * V / (k * log 2) = 4 * K₀ * V / log 2 * (1 / k) := by
      field_simp
    have h3 : 0 ≤ 4 * K₀ * V / log 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    rw [h2, add_div]
    simp only [mul_one_div] at h4 ⊢
    linarith [show 2 * (128 * |K| / log k ^ 6) = 256 * |K| / log k ^ 6 by ring]
theorem first_renewal {K: ℝ}
    (h : ∀ᶠ t : ℝ in Filter.atTop,
      |primeF t - (primesIoc 1 t).card * harmonicF t| ≤ K * t / Real.log (Real.log t) ^ 6) :
    ∃ α K' : ℝ, 1 / Real.log 3 ≤ α ∧ α ≤ 1 / Real.log 2 ∧ ∀ᶠ x : ℝ in Filter.atTop,
      |harmonicF x - α * Real.log x| ≤ K' * Real.log x / Real.log (Real.log x) ^ 5 := by
  obtain ⟨c, EP, hc, hEP, hP⟩ := exists_dyadP_sub
  obtain ⟨C, hC0, hC⟩ := exists_harmonicF_step h
  obtain ⟨V, hV0, hV⟩ := exists_sum_F_div_le
  have hl2 : 0 < log 2 := log_pos one_lt_two
  set B : ℕ → ℝ := fun k => harmonicF (2 ^ k)
  set e : ℕ → ℝ := fun k => B (k + 1) - B k * (1 + dyadH k)
  set C₃ := 2 * C / c
  have hC₃ : 0 ≤ C₃ := by positivity
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 ((eventually_ge_atTop 3).and
    (hC.and ((tendsto_add_atTop_nat 1).eventually hP)))
  have hterm : ∀ k, k₁ ≤ k →
      |e k| / dyadP (k + 1) ≤ C₃ * (13 / log k ^ 5 - 13 / log (k + 1) ^ 5) := by
    intro k hk
    obtain ⟨hk3, hek, -, hPk⟩ := hk₁ k hk
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hlk : 0 < log k := by linarith [(log_succ_bounds hk3).1]
    push_cast at hPk
    calc |e k| / dyadP (k + 1) ≤ C / log k ^ 6 / (c * k / 2) :=
          div_le_div₀ (by positivity) hek (by positivity) (by nlinarith)
      _ = C₃ * (1 / (k * log k ^ 6)) := by simp only [C₃]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_mul_log_pow_six_le hk3) hC₃
  have hw : ∀ N, k₁ ≤ N → ∀ N', N ≤ N' →
      |B N' / dyadP N' - B N / dyadP N| ≤ 13 * C₃ / log N ^ 5 := by
    intro N hN N' hNN'
    rw [div_dyadP_eq (f := e) (fun k _ => by simp only [e]; ring) hNN', add_sub_cancel_left]
    have hsum := sum_Ico_le_sub (a := fun k => |e k| / dyadP (k + 1))
      (g := fun k : ℕ => -(13 * C₃ / log k ^ 5)) hNN' fun k hk _ => by
        have := hterm k (hN.trans hk)
        push_cast
        linarith [show C₃ * (13 / log k ^ 5 - 13 / log (k + 1) ^ 5) =
          13 * C₃ / log k ^ 5 - 13 * C₃ / log (k + 1) ^ 5 by ring]
    have hN'0 : 0 ≤ 13 * C₃ / log N' ^ 5 := by
      have := log_nonneg (Nat.one_le_cast.2 (show 1 ≤ N' by have := (hk₁ N hN).1; omega))
      positivity
    calc |∑ k ∈ Ico N N', e k / dyadP (k + 1)| ≤ ∑ k ∈ Ico N N', |e k| / dyadP (k + 1) := by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
          rw [abs_div, abs_of_pos (dyadP_pos _)]
      _ ≤ 13 * C₃ / log N ^ 5 := by linarith
  have hρ : Tendsto (fun N : ℕ => 13 * C₃ / log N ^ 5) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp tendsto_log_nat)
  obtain ⟨β, hβ⟩ := exists_abs_sub_le hρ hw
  set α := c * β / log 2
  set C₅ := V + 13 * C₃ * (c + EP) + |β| * EP + |α| * log 2
  have hdy : ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, 2 ^ N ≤ x → x < 2 ^ (N + 1) →
      |harmonicF x - α * log x| ≤ C₅ * N ^ 1 / log N ^ 5 := by
    filter_upwards [eventually_ge_atTop k₁, hP, eventually_log_pow_le_nat 6] with N hN hPN hlog6
    intro x hx hx'
    have hN3 := (hk₁ N hN).1
    have hlN := (log_succ_bounds hN3).1
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    set u := (N : ℝ) / log N ^ 5
    have hl5 : 1 ≤ log N ^ 5 := one_le_pow₀ hlN
    have hu : log N ≤ u := by
      rw [le_div_iff₀ (by positivity), ← pow_succ']
      exact hlog6
    have hu1 : 1 ≤ u := hlN.trans hu
    have hinv : 1 / log N ^ 5 ≤ u := ((div_le_one (by positivity)).2 hl5).trans hu1
    obtain ⟨hlx, hlx', -⟩ := dyad_log_bounds hN3 hx hx'.le
    have h1 := abs_harmonicF_sub_le hV hx hx'.le
    have h2 : |B N - c * β * N| ≤ (c * N + EP) * (13 * C₃ / log N ^ 5) + |β| * EP := by
      have hPpos := dyadP_pos N
      have e2 : B N - c * β * N = dyadP N * (B N / dyadP N - β) + β * (dyadP N - c * N) := by
        field_simp
        ring
      rw [e2]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos hPpos]
        exact mul_le_mul (by linarith [(abs_le.1 hPN.1).2]) (hβ N hN) (abs_nonneg _)
          (by positivity)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hPN.1 (abs_nonneg _)
    have h3 : |c * β * N - α * log x| ≤ |α| * log 2 := by
      rw [show c * β * N - α * log x = α * (N * log 2 - log x) by simp only [α]; field_simp,
        abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
    have e3 : (c * N + EP) * (13 * C₃ / log N ^ 5) =
        13 * C₃ * c * u + 13 * C₃ * EP * (1 / log N ^ 5) := by
      simp only [u]; ring
    have h4 := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 13 * C₃ * EP)
    have h5 := le_mul_of_one_le_right hV0 hu1
    have h6 := le_mul_of_one_le_right (by positivity : 0 ≤ |β| * EP) hu1
    have h7 := le_mul_of_one_le_right (by positivity : 0 ≤ |α| * log 2) hu1
    have e4 : C₅ * N ^ 1 / log N ^ 5 = C₅ * u := by simp only [u]; ring
    rw [e4]
    calc |harmonicF x - α * log x|
        ≤ |harmonicF x - B N| + |B N - c * β * N| + |c * β * N - α * log x| := by
          have := abs_add_three (harmonicF x - B N) (B N - c * β * N) (c * β * N - α * log x)
          ring_nf at this ⊢
          linarith
      _ ≤ C₅ * u := by simp only [C₅]; nlinarith
  obtain ⟨K', hK'⟩ := exists_of_dyadic hdy
  obtain ⟨E, hE⟩ := exists_harmonicF_bounds
  have hK'' : ∀ᶠ x : ℝ in atTop,
      |harmonicF x - α * log x| ≤ K' * log x / log (log x) ^ 5 := by
    simpa only [pow_one] using hK'
  have hf (a : ℝ) : Tendsto (fun x => a / log x + K' / log (log x) ^ 5) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_log_atTop).add
      (tendsto_const_nhds.div_atTop (tendsto_log_log_pow 5 (by norm_num)))
  refine ⟨α, K', ?_, ?_, hK''⟩
  · have := ge_of_tendsto (hf (E / log 3)) (b := 1 / log 3 - α) ?_
    · linarith
    filter_upwards [hK'', eventually_ge_atTop (exp 1)] with x hx hx1
    have hlx : 1 ≤ log x := (le_log_iff_exp_le (by linarith [exp_pos 1])).2 hx1
    have hb := (hE x (by linarith [add_one_le_exp 1])).1
    have hx' := (abs_le.1 hx).2
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < log x)
    rw [add_mul, div_mul_cancel₀ _ (by linarith), div_mul_eq_mul_div]
    have : (log x - E) / log 3 = log x / log 3 - E / log 3 := sub_div _ _ _
    rw [sub_mul, one_div_mul_eq_div]
    linarith
  · have := ge_of_tendsto (hf (E / log 2)) (b := α - 1 / log 2) ?_
    · linarith
    filter_upwards [hK'', eventually_ge_atTop (exp 1)] with x hx hx1
    have hlx : 1 ≤ log x := (le_log_iff_exp_le (by linarith [exp_pos 1])).2 hx1
    have hb := (hE x (by linarith [add_one_le_exp 1])).2
    have hx' := (abs_le.1 hx).1
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < log x)
    rw [add_mul, div_mul_cancel₀ _ (by linarith), div_mul_eq_mul_div]
    have : (log x + E) / log 2 = log x / log 2 + E / log 2 := add_div _ _ _
    rw [sub_mul, one_div_mul_eq_div]
    linarith
private lemma abs_harmonicFSq_sub_le {V: ℝ}
    (hV : ∀ y t : ℝ, 1 ≤ y → y ≤ t → t ≤ 2 * y → ∑ q ∈ primesIoc y t, (F q : ℝ) / q ≤ V)
    {k : ℕ} {t : ℝ} (ht : 2 ^ k ≤ t) (ht' : t ≤ 2 ^ (k + 1)) :
    |harmonicFSq t - harmonicFSq (2 ^ k)| ≤ (k + 1) * V := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hsplit := sum_primesIoc_add (fun q => (F q : ℝ) ^ 2 / q) (one_le_pow₀ one_le_two) ht
  have hpos : 0 ≤ ∑ q ∈ primesIoc (2 ^ k) t, (F q : ℝ) ^ 2 / q := sum_nonneg fun _ _ => by
    positivity
  simp only [harmonicFSq] at hsplit ⊢
  rw [← hsplit, add_sub_cancel_left, abs_of_nonneg hpos]
  calc ∑ q ∈ primesIoc (2 ^ k) t, (F q : ℝ) ^ 2 / q
      ≤ ∑ q ∈ primesIoc (2 ^ k) t, (k + 1) * ((F q : ℝ) / q) := sum_le_sum fun q hq => by
        obtain ⟨hq, -, hqt⟩ := mem_primesIoc.1 hq
        have hlq : log q ≤ (k + 1) * log 2 := by
          rw [← Nat.cast_succ, ← log_pow]
          exact log_le_log (by exact_mod_cast hq.pos) (hqt.trans ht')
        have hF : (F q : ℝ) ≤ k + 1 :=
          (F_le_log_div_log_two hq.ne_zero).trans ((div_le_iff₀ hl2).2 hlq)
        rw [sq, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hF (by positivity)
    _ = (k + 1) * ∑ q ∈ primesIoc (2 ^ k) t, (F q : ℝ) / q := (mul_sum _ _ _).symm
    _ ≤ (k + 1) * V :=
        mul_le_mul_of_nonneg_left (hV _ t (one_le_pow₀ one_le_two) ht
          (by rw [← pow_succ']; exact ht')) (by positivity)
private lemma exists_harmonicFSq_step {α K: ℝ}
    (h : ∀ᶠ t : ℝ in atTop,
      |primeFSq t - (primesIoc 1 t).card * (harmonicFSq t + harmonicFPair t)| ≤
        K * t * log t / log (log t) ^ 6)
    (hD : ∀ᶠ x : ℝ in atTop,
      |harmonicFPair x - α ^ 2 / 2 * log x ^ 2| ≤ K * log x ^ 2 / log (log x) ^ 5) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      |harmonicFSq (2 ^ (k + 1)) - harmonicFSq (2 ^ k) * (1 + dyadH k) -
        harmonicFPair (2 ^ k) * dyadH k| ≤ C * k / log k ^ 5 := by
  obtain ⟨V, hV0, hV⟩ := exists_sum_F_div_le
  obtain ⟨K₀, hK₀, hπ⟩ := card_primesIoc_le
  have hl2 : 0 < log 2 := log_pos one_lt_two
  set a := α ^ 2 / 2
  have ha : 0 ≤ a := by positivity
  set W := 2 * V + 256 * |K| * log 2 ^ 2 + 3 * a * log 2 ^ 2
  refine ⟨512 * |K| * log 2 + 4 * K₀ * W / log 2, by positivity, ?_⟩
  filter_upwards [eventually_dyad h, eventually_dyad hD, eventually_ge_atTop 3,
    eventually_log_pow_le_nat 6] with k hk hDk hk3 hlog6
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hlogk := (log_succ_bounds hk3).1
  have hL0 : 0 < log k := by linarith
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have h2k' : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ one_le_two k.le_succ
  set u := (k : ℝ) / log k ^ 5
  have hu : log k ≤ u := by
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact hlog6
  have hu1 : 1 ≤ u := hlogk.trans hu
  have e : harmonicFSq (2 ^ (k + 1)) - harmonicFSq (2 ^ k) * (1 + dyadH k) -
        harmonicFPair (2 ^ k) * dyadH k =
      ∑ q ∈ primesIoc (2 ^ k) (2 ^ (k + 1)),
        ((F q : ℝ) ^ 2 - (harmonicFSq (2 ^ k) + harmonicFPair (2 ^ k))) / q := by
    have hsplit : harmonicFSq (2 ^ (k + 1)) = harmonicFSq (2 ^ k) +
        ∑ q ∈ primesIoc (2 ^ k) (2 ^ (k + 1)), (F q : ℝ) ^ 2 / q :=
      (sum_primesIoc_add _ h2k h2k').symm
    rw [hsplit, dyadH, mul_add, mul_one, mul_sum, mul_sum, add_sub_add_left_eq_sub,
      ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun q _ => by ring
  have hDb : ∀ s : ℝ, 2 ^ k ≤ s → s ≤ 2 ^ (k + 1) →
      |harmonicFPair s - a * log s ^ 2| ≤ 128 * |K| * log 2 ^ 2 * k * u := by
    intro s hs hs'
    obtain ⟨hls, hls', hT⟩ := dyad_log_bounds hk3 hs hs'
    have hk1 : ((k : ℝ) + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
    calc _ ≤ K * log s ^ 2 / log (log s) ^ 5 := hDk s hs
      _ ≤ |K| * ((k + 1) * log 2) ^ 2 / (log k / 2) ^ 5 :=
          div_le_div₀ (by positivity) (mul_le_mul (le_abs_self K)
            (pow_le_pow_left₀ (le_trans (by positivity) hls) hls' 2) (sq_nonneg _)
            (abs_nonneg K))
            (by positivity) (pow_le_pow_left₀ (by positivity) hT 5)
      _ = 32 * |K| * log 2 ^ 2 * ((k + 1) ^ 2 / log k ^ 5) := by
          rw [div_pow]; field_simp; ring
      _ ≤ 32 * |K| * log 2 ^ 2 * (4 * k ^ 2 / log k ^ 5) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk1 (by positivity))
            (by positivity)
      _ = 128 * |K| * log 2 ^ 2 * k * u := by simp only [u]; ring
  have hkL : ((k : ℝ) + 1) / log k ^ 6 ≤ 2 * u :=
    calc ((k : ℝ) + 1) / log k ^ 6 ≤ 2 * k / log k ^ 6 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 2 * k / log k ^ 5 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ hlogk (by norm_num))
      _ = 2 * u := by simp only [u]; ring
  rw [e]
  refine (abs_sum_dyad_sub_le hK₀ hπ (g := fun q => (F q : ℝ) ^ 2)
    (Φ := fun t => harmonicFSq t + harmonicFPair t) (by omega)
    (ε := 256 * |K| * log 2 * u) (V := W * k * u) (fun t ht ht' => ?_)
    (fun t ht ht' => ?_)).trans ?_
  · obtain ⟨hlt, hlt', hT⟩ := dyad_log_bounds hk3 ht ht'
    calc _ ≤ K * t * log t / log (log t) ^ 6 := hk t ht
      _ ≤ |K| * 2 ^ (k + 1) * ((k + 1) * log 2) / (log k / 2) ^ 6 :=
          div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul (le_abs_self K) ht'
            (by linarith) (abs_nonneg K)) hlt' (le_trans (by positivity) hlt) (by positivity))
            (by positivity) (pow_le_pow_left₀ (by positivity) hT 6)
      _ = 2 ^ k * (128 * |K| * log 2) * (((k : ℝ) + 1) / log k ^ 6) := by
          rw [div_pow, pow_succ]; field_simp; ring
      _ ≤ 2 ^ k * (128 * |K| * log 2) * (2 * u) :=
          mul_le_mul_of_nonneg_left hkL (by positivity)
      _ = 2 ^ k * (256 * |K| * log 2 * u) := by ring
  · obtain ⟨hlt, hlt', -⟩ := dyad_log_bounds hk3 ht ht'
    have hC := abs_harmonicFSq_sub_le hV ht ht'
    have hD1 := hDb t ht ht'
    have hD2 := hDb (2 ^ k) le_rfl h2k'
    rw [log_pow] at hD2
    have hlt0 : 0 ≤ log t := le_trans (by positivity) hlt
    have hsq : a * log t ^ 2 - a * (k * log 2) ^ 2 ≤ 3 * a * log 2 ^ 2 * k := by
      have h1 := pow_le_pow_left₀ hlt0 hlt' 2
      have h2 := mul_le_mul_of_nonneg_right (by linarith : 2 * (k : ℝ) + 1 ≤ 3 * k)
        (sq_nonneg (log 2))
      have : log t ^ 2 - (k * log 2) ^ 2 ≤ 3 * log 2 ^ 2 * k := by nlinarith
      calc a * log t ^ 2 - a * (k * log 2) ^ 2 = a * (log t ^ 2 - (k * log 2) ^ 2) := by ring
        _ ≤ a * (3 * log 2 ^ 2 * k) := mul_le_mul_of_nonneg_left this ha
        _ = 3 * a * log 2 ^ 2 * k := by ring
    have hsq0 : 0 ≤ a * log t ^ 2 - a * (k * log 2) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlt 2
      rw [← mul_sub]
      exact mul_nonneg ha (by linarith)
    have hCu : ((k : ℝ) + 1) * V ≤ 2 * V * k * u := by
      have h1 := mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ 2 * k) hV0
      have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * V * k) hu1
      linarith
    have h3u : 3 * a * log 2 ^ 2 * k ≤ 3 * a * log 2 ^ 2 * k * u :=
      le_mul_of_one_le_right (by positivity) hu1
    show |harmonicFSq t + harmonicFPair t - (harmonicFSq (2 ^ k) + harmonicFPair (2 ^ k))| ≤
      W * k * u
    rw [show harmonicFSq t + harmonicFPair t - (harmonicFSq (2 ^ k) + harmonicFPair (2 ^ k)) =
      (harmonicFSq t - harmonicFSq (2 ^ k)) + ((harmonicFPair t - a * log t ^ 2) -
        (harmonicFPair (2 ^ k) - a * (k * log 2) ^ 2) +
          (a * log t ^ 2 - a * (k * log 2) ^ 2)) by ring]
    have t1 := abs_add_le (harmonicFSq t - harmonicFSq (2 ^ k))
      ((harmonicFPair t - a * log t ^ 2) - (harmonicFPair (2 ^ k) - a * (k * log 2) ^ 2) +
        (a * log t ^ 2 - a * (k * log 2) ^ 2))
    have t2 := abs_add_le ((harmonicFPair t - a * log t ^ 2) -
      (harmonicFPair (2 ^ k) - a * (k * log 2) ^ 2)) (a * log t ^ 2 - a * (k * log 2) ^ 2)
    have t3 := abs_sub (harmonicFPair t - a * log t ^ 2)
      (harmonicFPair (2 ^ k) - a * (k * log 2) ^ 2)
    rw [abs_of_nonneg hsq0] at t2
    simp only [W]
    linarith
  · have e2 : 4 * K₀ * (W * k * u) / (k * log 2) = 4 * K₀ * W / log 2 * u := by
      field_simp
    rw [e2, show (512 * |K| * log 2 + 4 * K₀ * W / log 2) * k / log k ^ 5 =
      (512 * |K| * log 2 + 4 * K₀ * W / log 2) * u by simp only [u]; ring]
    linarith
private lemma eventually_abs_harmonicFPair_sub_le {α K: ℝ}
    (hD : ∀ᶠ x : ℝ in atTop,
      |harmonicFPair x - α ^ 2 / 2 * log x ^ 2| ≤ K * log x ^ 2 / log (log x) ^ 5) :
    ∀ᶠ k : ℕ in atTop, |harmonicFPair (2 ^ k) - α ^ 2 / 2 * log 2 ^ 2 * k ^ 2| ≤
      32 * |K| * log 2 ^ 2 * (k ^ 2 / log k ^ 5) := by
  filter_upwards [eventually_dyad hD, eventually_ge_atTop 3] with k hk hk3
  obtain ⟨-, -, hT⟩ := dyad_log_bounds hk3 le_rfl (pow_le_pow_right₀ one_le_two k.le_succ)
  have hL0 : 0 < log k := by linarith [(log_succ_bounds hk3).1]
  have hl2k : log ((2 : ℝ) ^ k) = k * log 2 := log_pow _ _
  rw [show α ^ 2 / 2 * log 2 ^ 2 * k ^ 2 = α ^ 2 / 2 * log ((2 : ℝ) ^ k) ^ 2 by
    rw [hl2k]; ring]
  calc _ ≤ K * log ((2 : ℝ) ^ k) ^ 2 / log (log ((2 : ℝ) ^ k)) ^ 5 := hk _ le_rfl
    _ ≤ |K| * log ((2 : ℝ) ^ k) ^ 2 / (log k / 2) ^ 5 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (le_abs_self K)
          (sq_nonneg _)) (by positivity) (pow_le_pow_left₀ (by positivity) hT 5)
    _ = 32 * |K| * log 2 ^ 2 * (k ^ 2 / log k ^ 5) := by
        rw [hl2k, div_pow]; field_simp; norm_num
private lemma abs_renewal_term_le {a c EP ch C₂ K₃ D e: ℝ} {k: ℕ} (ha: 0 ≤ a) (hc: 0 < c)
    (hEP : 0 ≤ EP) (hch0 : 0 ≤ ch) (hC₂0 : 0 ≤ C₂) (hK₃ : 0 ≤ K₃) (hk : 1 ≤ k)
    (hL0 : 0 < log k) (hhk : dyadH k ≤ ch / k) (hek : |e| ≤ C₂ * k / log k ^ 5)
    (hDkk : |D - a * k ^ 2| ≤ K₃ * (k ^ 2 / log k ^ 5))
    (hPk : |dyadP (k + 1) - c * (k + 1)| ≤ EP) (hPk' : c * (k + 1) / 2 ≤ dyadP (k + 1)) :
    |(D * dyadH k + e) / dyadP (k + 1) - a / c * (k * dyadH k)| ≤
      (2 * ch * K₃ / c + 2 * C₂ / c) / log k ^ 5 + 2 * a * (c + EP) / c ^ 2 * dyadH k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hP0 := dyadP_pos (k + 1)
  have hPk'' : c * k / 2 ≤ dyadP (k + 1) := by nlinarith
  have hh0 := dyadH_nonneg k
  have e1 : (D * dyadH k + e) / dyadP (k + 1) - a / c * (k * dyadH k) =
      dyadH k * ((D - a * k ^ 2) / dyadP (k + 1)) +
        a / c * dyadH k * (k * (c * k - dyadP (k + 1)) / dyadP (k + 1)) +
          e / dyadP (k + 1) := by
    field_simp
    ring
  have b1 : |dyadH k * ((D - a * k ^ 2) / dyadP (k + 1))| ≤ 2 * ch * K₃ / c / log k ^ 5 := by
    rw [abs_mul, abs_div, abs_of_nonneg hh0, abs_of_pos hP0]
    calc dyadH k * (|D - a * k ^ 2| / dyadP (k + 1))
        ≤ ch / k * (K₃ * (k ^ 2 / log k ^ 5) / (c * k / 2)) :=
          mul_le_mul hhk (div_le_div₀ (by positivity) hDkk (by positivity) hPk'')
            (by positivity) (by positivity)
      _ = 2 * ch * K₃ / c / log k ^ 5 := by field_simp
  have b2 : |a / c * dyadH k * (k * (c * k - dyadP (k + 1)) / dyadP (k + 1))| ≤
      2 * a * (c + EP) / c ^ 2 * dyadH k := by
    have hck : |c * k - dyadP (k + 1)| ≤ c + EP := by
      have := abs_le.1 hPk
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a / c), abs_of_nonneg hh0,
      abs_div, abs_mul, abs_of_pos hP0, abs_of_pos hk0]
    calc a / c * dyadH k * (k * |c * k - dyadP (k + 1)| / dyadP (k + 1))
        ≤ a / c * dyadH k * (k * (c + EP) / (c * k / 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hck hk0.le) (by positivity) hPk'') (by positivity)
      _ = 2 * a * (c + EP) / c ^ 2 * dyadH k := by field_simp
  have b3 : |e / dyadP (k + 1)| ≤ 2 * C₂ / c / log k ^ 5 := by
    rw [abs_div, abs_of_pos hP0]
    calc |e| / dyadP (k + 1) ≤ C₂ * k / log k ^ 5 / (c * k / 2) :=
          div_le_div₀ (by positivity) hek (by positivity) hPk''
      _ = 2 * C₂ / c / log k ^ 5 := by field_simp
  rw [e1, add_div]
  have t1 := abs_add_le (dyadH k * ((D - a * k ^ 2) / dyadP (k + 1)) +
    a / c * dyadH k * (k * (c * k - dyadP (k + 1)) / dyadP (k + 1))) (e / dyadP (k + 1))
  have t2 := abs_add_le (dyadH k * ((D - a * k ^ 2) / dyadP (k + 1)))
    (a / c * dyadH k * (k * (c * k - dyadP (k + 1)) / dyadP (k + 1)))
  linarith
private lemma exists_harmonicFSq_dyad {α K: ℝ}
    (h : ∀ᶠ t : ℝ in atTop,
      |primeFSq t - (primesIoc 1 t).card * (harmonicFSq t + harmonicFPair t)| ≤
        K * t * log t / log (log t) ^ 6)
    (hD : ∀ᶠ x : ℝ in atTop,
      |harmonicFPair x - α ^ 2 / 2 * log x ^ 2| ≤ K * log x ^ 2 / log (log x) ^ 5) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      |harmonicFSq (2 ^ N) - α ^ 2 / 2 * log 2 ^ 2 * N ^ 2| ≤ C * (N * (N / log N ^ 5)) := by
  obtain ⟨c, EP, hc, hEP, hP⟩ := exists_dyadP_sub
  obtain ⟨ch, hch0, hch⟩ := exists_dyadH_le
  obtain ⟨Es, hEs0, hEs⟩ := exists_sum_dyadH_le
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_harmonicFSq_step h hD
  have hl2 : 0 < log 2 := log_pos one_lt_two
  set a := α ^ 2 / 2 * log 2 ^ 2
  have ha : 0 ≤ a := by positivity
  set X : ℕ → ℝ := fun k => harmonicFSq (2 ^ k)
  set Dk : ℕ → ℝ := fun k => harmonicFPair (2 ^ k)
  set e : ℕ → ℝ := fun k => X (k + 1) - X k * (1 + dyadH k) - Dk k * dyadH k
  set K₃ := 32 * |K| * log 2 ^ 2
  have hDk : ∀ᶠ k : ℕ in atTop, |Dk k - a * k ^ 2| ≤ K₃ * (k ^ 2 / log k ^ 5) :=
    eventually_abs_harmonicFPair_sub_le hD
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 ((eventually_ge_atTop 3).and
    ((tendsto_log_nat.eventually_ge_atTop 160).and (hC₂.and (hDk.and
      ((tendsto_add_atTop_nat 1).eventually hP)))))
  set C₅ := 2 * ch * K₃ / c + 2 * C₂ / c
  set C₆ := 2 * a * (c + EP) / c ^ 2
  have hr : ∀ k, k₁ ≤ k →
      |(Dk k * dyadH k + e k) / dyadP (k + 1) - a / c * (k * dyadH k)| ≤
        C₅ / log k ^ 5 + C₆ * dyadH k := by
    intro k hk
    obtain ⟨hk3, hlk, hek, hDkk, hPk, hPk'⟩ := hk₁ k hk
    push_cast at hPk hPk'
    exact abs_renewal_term_le ha hc hEP hch0 hC₂0 (by positivity) (by omega) (by linarith)
      (hch k (by omega)) hek hDkk hPk hPk'
  set S₀ := ∑ k ∈ range k₁, k * dyadH k
  set R₀ := |X k₁ / dyadP k₁ - a / c * S₀|
  set C₇ := R₀ + a / c * (1 + Es) + 64 * C₅ + C₆ * (1 + Es)
  refine ⟨(c + EP) * C₇ + a / c * EP, ?_⟩
  filter_upwards [eventually_ge_atTop k₁, hP, eventually_log_pow_le_nat 6] with N hN hPN hlog6
  have hN3 := (hk₁ N hN).1
  have hlN := (log_succ_bounds hN3).1
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (by omega)
  set u := (N : ℝ) / log N ^ 5
  have hu : log N ≤ u := by
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact hlog6
  have hu1 : 1 ≤ u := hlN.trans hu
  have hsum5 : ∑ k ∈ Ico k₁ N, 1 / log k ^ 5 ≤ 64 * u := by
    have := sum_Ico_le_sub (a := fun k => 1 / log k ^ 5) (g := fun k : ℕ => 64 * k / log k ^ 5)
      hN fun k hk _ => by
        obtain ⟨hk3, hlk, -⟩ := hk₁ k hk
        push_cast
        exact one_div_log_pow_five_le hk3 hlk
    have h0 : 0 ≤ 64 * (k₁ : ℝ) / log k₁ ^ 5 := by
      have := (log_succ_bounds (hk₁ k₁ le_rfl).1).1
      positivity
    have e2 : 64 * (N : ℝ) / log N ^ 5 = 64 * u := by simp only [u]; ring
    linarith
  have hsumh : ∑ k ∈ Ico k₁ N, dyadH k ≤ log N + Es := by
    have := sum_range_add_sum_Ico dyadH hN
    have := sum_nonneg fun k (_ : k ∈ range k₁) => dyadH_nonneg k
    linarith [(hEs N (by omega)).1]
  have hmain : |X N / dyadP N - a / c * N| ≤ C₇ * u := by
    rw [div_dyadP_eq (f := fun k => Dk k * dyadH k + e k) (fun k _ => by simp only [e]; ring) hN]
    have e2 : X k₁ / dyadP k₁ + ∑ k ∈ Ico k₁ N, (Dk k * dyadH k + e k) / dyadP (k + 1) -
        a / c * N = (X k₁ / dyadP k₁ - a / c * S₀) +
          a / c * (∑ k ∈ range N, k * dyadH k - N) +
            ∑ k ∈ Ico k₁ N, ((Dk k * dyadH k + e k) / dyadP (k + 1) -
              a / c * (k * dyadH k)) := by
      have hS : ∑ k ∈ Ico k₁ N, (k : ℝ) * dyadH k = ∑ k ∈ range N, k * dyadH k - S₀ :=
        sum_Ico_eq_sub _ hN
      rw [sum_sub_distrib, ← mul_sum, hS]
      ring
    rw [e2]
    have hR := abs_sum_le_sum_abs (fun k => (Dk k * dyadH k + e k) / dyadP (k + 1) -
      a / c * (k * dyadH k)) (Ico k₁ N)
    have hR' := sum_le_sum fun k (hk : k ∈ Ico k₁ N) => hr k (mem_Ico.1 hk).1
    have e5 : ∑ k ∈ Ico k₁ N, C₅ / log k ^ 5 = C₅ * ∑ k ∈ Ico k₁ N, 1 / log k ^ 5 := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [sum_add_distrib, e5, ← mul_sum] at hR'
    have h5 := mul_le_mul_of_nonneg_left hsum5 (by positivity : 0 ≤ C₅)
    have h6 := mul_le_mul_of_nonneg_left hsumh (by positivity : 0 ≤ C₆)
    have hK := hEs N (by omega)
    have h7 : |a / c * (∑ k ∈ range N, k * dyadH k - N)| ≤ a / c * (log N + Es) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hK.2 (by positivity)
    have t1 := abs_add_le (X k₁ / dyadP k₁ - a / c * S₀ +
      a / c * (∑ k ∈ range N, k * dyadH k - N))
      (∑ k ∈ Ico k₁ N, ((Dk k * dyadH k + e k) / dyadP (k + 1) - a / c * (k * dyadH k)))
    have t2 := abs_add_le (X k₁ / dyadP k₁ - a / c * S₀)
      (a / c * (∑ k ∈ range N, k * dyadH k - N))
    have h8 : a / c * (log N + Es) ≤ a / c * (1 + Es) * u := by
      have := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ a / c)
      have := mul_le_mul_of_nonneg_left hu1 (by positivity : 0 ≤ a / c * Es)
      linarith
    have h9 : C₆ * (log N + Es) ≤ C₆ * (1 + Es) * u := by
      have := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ C₆)
      have := mul_le_mul_of_nonneg_left hu1 (by positivity : 0 ≤ C₆ * Es)
      linarith
    have h10 : R₀ ≤ R₀ * u := le_mul_of_one_le_right (abs_nonneg _) hu1
    simp only [C₇]
    linarith
  have hPpos := dyadP_pos N
  have e3 : X N - a * N ^ 2 = dyadP N * (X N / dyadP N - a / c * N) +
      a / c * N * (dyadP N - c * N) := by
    field_simp
    ring
  show |X N - a * N ^ 2| ≤ _
  rw [e3]
  have t1 := abs_add_le (dyadP N * (X N / dyadP N - a / c * N)) (a / c * N * (dyadP N - c * N))
  have hC₇ : 0 ≤ C₇ * u := (abs_nonneg _).trans hmain
  have b1 : |dyadP N * (X N / dyadP N - a / c * N)| ≤ (c + EP) * C₇ * (N * u) := by
    rw [abs_mul, abs_of_pos hPpos]
    have hPN' : dyadP N ≤ (c + EP) * N := by
      have := le_mul_of_one_le_right hEP hN1
      linarith [(abs_le.1 hPN.1).2]
    calc dyadP N * |X N / dyadP N - a / c * N| ≤ ((c + EP) * N) * (C₇ * u) :=
          mul_le_mul hPN' hmain (abs_nonneg _) (by positivity)
      _ = (c + EP) * C₇ * (N * u) := by ring
  have b2 : |a / c * N * (dyadP N - c * N)| ≤ a / c * EP * (N * u) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc a / c * N * |dyadP N - c * N| ≤ a / c * N * EP :=
          mul_le_mul_of_nonneg_left hPN.1 (by positivity)
      _ ≤ a / c * N * EP * u := le_mul_of_one_le_right (by positivity) hu1
      _ = a / c * EP * (N * u) := by ring
  linarith
theorem second_renewal {α K: ℝ}
    (h : ∀ᶠ t : ℝ in Filter.atTop,
      |primeFSq t - (primesIoc 1 t).card * (harmonicFSq t + harmonicFPair t)| ≤
        K * t * Real.log t / Real.log (Real.log t) ^ 6)
    (hD : ∀ᶠ x : ℝ in Filter.atTop,
      |harmonicFPair x - α ^ 2 / 2 * Real.log x ^ 2| ≤
        K * Real.log x ^ 2 / Real.log (Real.log x) ^ 5) :
    ∃ K' : ℝ, ∀ᶠ x : ℝ in Filter.atTop,
      |harmonicFSq x - α ^ 2 / 2 * Real.log x ^ 2| ≤
        K' * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 := by
  obtain ⟨C, hC⟩ := exists_harmonicFSq_dyad h hD
  obtain ⟨V, hV0, hV⟩ := exists_sum_F_div_le
  have hl2 : 0 < log 2 := log_pos one_lt_two
  set a := α ^ 2 / 2 * log 2 ^ 2
  have ha : 0 ≤ a := by positivity
  refine exists_of_dyadic (C := C + 2 * V + 3 * a) ?_
  filter_upwards [hC, eventually_ge_atTop 3, eventually_log_pow_le_nat 6] with N hN hN3 hlog6
  intro x hx hx'
  have hlN := (log_succ_bounds hN3).1
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  set u := (N : ℝ) / log N ^ 5
  have hu : log N ≤ u := by
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact hlog6
  have hu1 : 1 ≤ u := hlN.trans hu
  obtain ⟨hlx, hlx', -⟩ := dyad_log_bounds hN3 hx hx'.le
  have h1 := abs_harmonicFSq_sub_le hV hx hx'.le
  have h3 : |a * N ^ 2 - α ^ 2 / 2 * log x ^ 2| ≤ 3 * a * N := by
    have hlx0 : 0 ≤ N * log 2 := by positivity
    have hsq := pow_le_pow_left₀ hlx0 hlx 2
    have hsq' := pow_le_pow_left₀ (hlx0.trans hlx) hlx' 2
    have e1 : a * N ^ 2 - α ^ 2 / 2 * log x ^ 2 =
        -(α ^ 2 / 2 * (log x ^ 2 - (N * log 2) ^ 2)) := by simp only [a]; ring
    rw [e1, abs_neg, abs_of_nonneg (by have := sq_nonneg α; nlinarith)]
    have h2 := mul_le_mul_of_nonneg_right (by linarith : 2 * (N : ℝ) + 1 ≤ 3 * N)
      (sq_nonneg (log 2))
    calc α ^ 2 / 2 * (log x ^ 2 - (N * log 2) ^ 2) ≤
          α ^ 2 / 2 * (((N + 1) * log 2) ^ 2 - (N * log 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = α ^ 2 / 2 * ((2 * N + 1) * log 2 ^ 2) := by ring
      _ ≤ α ^ 2 / 2 * (3 * N * log 2 ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 3 * a * N := by simp only [a]; ring
  have t1 := abs_add_three (harmonicFSq x - harmonicFSq (2 ^ N))
    (harmonicFSq (2 ^ N) - a * N ^ 2) (a * N ^ 2 - α ^ 2 / 2 * log x ^ 2)
  have h4 : ((N : ℝ) + 1) * V ≤ 2 * V * (N * u) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) + 1 ≤ 2 * N) hV0
    have := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * V * N) hu1
    nlinarith
  have h5 : 3 * a * N ≤ 3 * a * (N * u) := by
    have := le_mul_of_one_le_right (by positivity : 0 ≤ 3 * a * N) hu1
    linarith
  rw [show (C + 2 * V + 3 * a) * N ^ 2 / log N ^ 5 =
    C * (N * u) + 2 * V * (N * u) + 3 * a * (N * u) by simp only [u]; ring]
  have e4 : harmonicFSq x - α ^ 2 / 2 * log x ^ 2 = harmonicFSq x - harmonicFSq (2 ^ N) +
      (harmonicFSq (2 ^ N) - a * N ^ 2) + (a * N ^ 2 - α ^ 2 / 2 * log x ^ 2) := by ring
  rw [e4]
  linarith
end Erdos408
end

section
namespace Erdos408
open Filter
open scoped Topology
theorem tendsto_log_log_atTop: Tendsto (fun x: ℝ => Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
theorem harmonic_moments (hR: RectangleInput) :
    ∃ α K : ℝ, 1 / Real.log 3 ≤ α ∧ α ≤ 1 / Real.log 2 ∧ ∀ᶠ x : ℝ in atTop,
      |harmonicF x - α * Real.log x| ≤ K * Real.log x / Real.log (Real.log x) ^ 5 ∧
        |harmonicFSq x + harmonicFPair x - α ^ 2 * Real.log x ^ 2| ≤
          K * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 := by
  obtain ⟨K₀, h₀⟩ := dyadic_moments hR
  obtain ⟨K₁, h₁⟩ := cumulative_moments h₀
  obtain ⟨α, K₂, hα₃, hα₂, hB⟩ := first_renewal (h₁.mono fun t ht => ht.1)
  obtain ⟨K₃, hD⟩ := cross_term hB
  have hT := tendsto_log_log_atTop.eventually_ge_atTop 0
  have h₁' : ∀ᶠ t : ℝ in atTop,
      |primeFSq t - (primesIoc 1 t).card * (harmonicFSq t + harmonicFPair t)| ≤
        max K₁ K₃ * t * Real.log t / Real.log (Real.log t) ^ 6 := by
    filter_upwards [h₁, eventually_ge_atTop 1] with t ht ht₁
    have : 0 ≤ t * Real.log t := mul_nonneg (by linarith) (Real.log_nonneg ht₁)
    refine ht.2.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  have hD' : ∀ᶠ x : ℝ in atTop,
      |harmonicFPair x - α ^ 2 / 2 * Real.log x ^ 2| ≤
        max K₁ K₃ * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 := by
    filter_upwards [hD, hT] with x hx hTx
    exact hx.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (pow_nonneg hTx 5))
  obtain ⟨K₄, hC⟩ := second_renewal h₁' hD'
  refine ⟨α, max K₂ (K₄ + max K₁ K₃), hα₃, hα₂, ?_⟩
  filter_upwards [hB, hC, hD', hT, eventually_ge_atTop 1] with x hBx hCx hDx hTx hx₁
  have hL := Real.log_nonneg hx₁
  refine ⟨hBx.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hL) (pow_nonneg hTx 5)), ?_⟩
  calc |harmonicFSq x + harmonicFPair x - α ^ 2 * Real.log x ^ 2|
      = |(harmonicFSq x - α ^ 2 / 2 * Real.log x ^ 2) +
          (harmonicFPair x - α ^ 2 / 2 * Real.log x ^ 2)| := by ring_nf
    _ ≤ K₄ * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 +
          max K₁ K₃ * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 :=
        (abs_add_le _ _).trans (add_le_add hCx hDx)
    _ = (K₄ + max K₁ K₃) * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 := by ring
    _ ≤ max K₂ (K₄ + max K₁ K₃) * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (pow_nonneg hTx 5)
theorem variance_F (hR: RectangleInput) :
    ∃ α K : ℝ, 1 / Real.log 3 ≤ α ∧ α ≤ 1 / Real.log 2 ∧ ∀ᶠ x : ℝ in atTop,
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((F n : ℝ) - α * Real.log x) ^ 2 ≤
        K * (x * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 + x * Real.log x) := by
  obtain ⟨α, K, hα₃, hα₂, hBC⟩ := harmonic_moments hR
  obtain ⟨K₁, hK₁⟩ := integer_first_moment
  obtain ⟨K₂, hK₂⟩ := integer_second_moment
  refine ⟨α, 5 * |K| + |K₂| + 4 * |K₁|, hα₃, hα₂, ?_⟩
  filter_upwards [hBC, tendsto_log_log_atTop.eventually_ge_atTop 0, eventually_ge_atTop 2]
    with x ⟨hB, hCD⟩ hT hx
  set L := Real.log x
  set T := Real.log L
  set N := ⌊x⌋₊
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hT5 : 0 ≤ T ^ 5 := pow_nonneg hT 5
  have hα₀ : 0 ≤ α := le_trans (by positivity) hα₃
  have hα : α ≤ 2 := by
    refine hα₂.trans ?_
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    linarith [Real.log_two_gt_d9]
  have hN₁ : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hid : ∑ n ∈ Finset.Icc 1 N, ((F n : ℝ) - α * L) ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, (F n : ℝ) ^ 2 - 2 * (α * L) * ∑ n ∈ Finset.Icc 1 N, (F n : ℝ) +
        (α * L) ^ 2 * N := by
    rw [Finset.sum_congr rfl fun n _ => show ((F n : ℝ) - α * L) ^ 2 =
        (F n : ℝ) ^ 2 - 2 * (α * L) * F n + (α * L) ^ 2 by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    ring
  rw [hid]
  set S₁ := ∑ n ∈ Finset.Icc 1 N, (F n : ℝ)
  set S₂ := ∑ n ∈ Finset.Icc 1 N, (F n : ℝ) ^ 2
  set δ₁ := harmonicF x - α * L
  set δ₂ := harmonicFSq x + harmonicFPair x - α ^ 2 * L ^ 2
  have he₁ : |S₁ - x * harmonicF x| ≤ K₁ * x := hK₁ x hx
  have he₂ : |S₂ - x * (harmonicFSq x + harmonicFPair x)| ≤ K₂ * x * L := hK₂ x hx
  replace he₁ := abs_le.mp he₁
  replace he₂ := abs_le.mp he₂
  have hδ₁ := abs_le.mp hB
  have hδ₂ := abs_le.mp hCD
  have hexp : S₂ - 2 * (α * L) * S₁ + (α * L) ^ 2 * N =
      x * δ₂ - 2 * α * L * x * δ₁ + (S₂ - x * (harmonicFSq x + harmonicFPair x)) -
        2 * α * L * (S₁ - x * harmonicF x) - (α * L) ^ 2 * (x - N) := by
    ring
  rw [hexp]
  have hx₀ : 0 ≤ x := by linarith
  have h₁ : x * δ₂ ≤ |K| * (x * L ^ 2 / T ^ 5) := by
    have : δ₂ ≤ |K| * (L ^ 2 / T ^ 5) := by
      refine hδ₂.2.trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self K) (div_nonneg (sq_nonneg _) hT5)
    calc x * δ₂ ≤ x * (|K| * (L ^ 2 / T ^ 5)) := mul_le_mul_of_nonneg_left this hx₀
      _ = |K| * (x * L ^ 2 / T ^ 5) := by ring
  have h₂ : -(2 * α * L * x * δ₁) ≤ 4 * |K| * (x * L ^ 2 / T ^ 5) := by
    have : -δ₁ ≤ |K| * (L / T ^ 5) := by
      have := hδ₁.1
      have : K * L / T ^ 5 ≤ |K| * (L / T ^ 5) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self K) (div_nonneg hL hT5)
      linarith
    have h2αLx : 0 ≤ 2 * α * L * x := by positivity
    calc -(2 * α * L * x * δ₁) = 2 * α * L * x * -δ₁ := by ring
      _ ≤ 2 * α * L * x * (|K| * (L / T ^ 5)) := mul_le_mul_of_nonneg_left this h2αLx
      _ ≤ 2 * 2 * L * x * (|K| * (L / T ^ 5)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (div_nonneg hL hT5))
          nlinarith [mul_le_mul_of_nonneg_right hα (mul_nonneg hL hx₀)]
      _ = 4 * |K| * (x * L ^ 2 / T ^ 5) := by ring
  have h₃ : S₂ - x * (harmonicFSq x + harmonicFPair x) ≤ |K₂| * (x * L) := by
    refine he₂.2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hx₀ hL)
  have h₄ : -(2 * α * L * (S₁ - x * harmonicF x)) ≤ 4 * |K₁| * (x * L) := by
    have : -(S₁ - x * harmonicF x) ≤ |K₁| * x := by
      linarith [mul_le_mul_of_nonneg_right (le_abs_self K₁) hx₀]
    calc -(2 * α * L * (S₁ - x * harmonicF x)) = 2 * α * L * -(S₁ - x * harmonicF x) := by ring
      _ ≤ 2 * α * L * (|K₁| * x) := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 2 * 2 * L * (|K₁| * x) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) hx₀)
          nlinarith
      _ = 4 * |K₁| * (x * L) := by ring
  have h₅ : 0 ≤ (α * L) ^ 2 * (x - N) := mul_nonneg (sq_nonneg _) (by linarith)
  have ha : 0 ≤ x * L ^ 2 / T ^ 5 := div_nonneg (mul_nonneg hx₀ (sq_nonneg _)) hT5
  have hb : 0 ≤ x * L := mul_nonneg hx₀ hL
  nlinarith [mul_nonneg (abs_nonneg K) hb, mul_nonneg (abs_nonneg K₂) ha,
    mul_nonneg (abs_nonneg K₁) ha]
theorem sq_le_exp_half {u: ℝ} (hu: 0 ≤ u): u ^ 2 ≤ 16 * Real.exp (u / 2) := by
  have h := Real.add_one_le_exp (u / 4)
  have he : Real.exp (u / 2) = Real.exp (u / 4) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [he]
  nlinarith
theorem sum_inv_sqrt_le (N: ℕ): ∑ n ∈ Finset.Icc 1 N, 1 / √(n: ℝ) ≤ 2 * √(N: ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have ha := Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    have hb := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N + 1)
    have hb₀ : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have : 1 / √((N : ℝ) + 1) ≤ 2 * √((N : ℝ) + 1) - 2 * √(N : ℝ) := by
      rw [div_le_iff₀ hb₀]
      nlinarith [sq_nonneg (√(N : ℝ) - √((N : ℝ) + 1))]
    linarith
theorem sum_log_div_sq_le {x: ℝ} (hx: 0 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (x / n) ^ 2 ≤ 32 * x := by
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (x / n) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 16 * √x * (1 / √(n : ℝ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_Icc] at hn
        have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
        have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hn.2
        have hpos : 0 < x / n := div_pos (by linarith) (by linarith)
        have h := sq_le_exp_half (Real.log_nonneg ((one_le_div (by linarith)).mpr hnx))
        rw [Real.exp_half, Real.exp_log hpos, Real.sqrt_div' _ (by linarith)] at h
        exact h.trans_eq (by ring)
    _ = 16 * √x * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 1 / √(n : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 16 * √x * (2 * √x) := by
        gcongr
        exact (sum_inv_sqrt_le _).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hx)) (by norm_num))
    _ = 32 * x := by
        rw [show 16 * √x * (2 * √x) = 32 * (√x * √x) by ring, Real.mul_self_sqrt hx]
theorem variance_f (hR: RectangleInput) :
    ∃ α : ℝ, 1 / Real.log 3 ≤ α ∧ α ≤ 1 / Real.log 2 ∧ ∃ K : ℝ, ∀ᶠ x : ℝ in atTop,
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((f n : ℝ) - α * Real.log n) ^ 2 ≤
        K * x * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 := by
  obtain ⟨α, K, hα₃, hα₂, hV⟩ := variance_F hR
  refine ⟨α, hα₃, hα₂, 8 * |K| + 514, ?_⟩
  have hTL : ∀ᶠ x : ℝ in atTop, Real.log (Real.log x) ^ 5 ≤ Real.log x := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).def
      one_pos, Real.tendsto_log_atTop.eventually_ge_atTop 0] with x hx hL
    simp only [Real.norm_eq_abs, Function.comp_apply, id_eq, one_mul, abs_of_nonneg hL] at hx
    exact (le_abs_self _).trans hx
  filter_upwards [hV, hTL, tendsto_log_log_atTop.eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1] with x hVx hTLx hT hL hx
  set L := Real.log x
  set T := Real.log L
  set N := ⌊x⌋₊
  have hx₀ : 0 ≤ x := by linarith
  have hT5 : 0 < T ^ 5 := pow_pos hT 5
  have hα₀ : 0 ≤ α := le_trans (by positivity) hα₃
  have hα : α ≤ 2 := by
    refine hα₂.trans ?_
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    linarith [Real.log_two_gt_d9]
  have hpt : ∀ n ∈ Finset.Icc 1 N, ((f n : ℝ) - α * Real.log n) ^ 2 ≤
      4 * ((F n : ℝ) - α * L) ^ 2 + 16 * Real.log (x / n) ^ 2 + 2 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hfF := abs_le.mp (abs_f_sub_F_le_one hn.1)
    have hlog : Real.log n = L - Real.log (x / n) := by
      rw [Real.log_div (by linarith) (by linarith)]
      ring
    rw [hlog]
    have hα2 : α ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg ((f n : ℝ) - F n - ((F n : ℝ) - α * (L - Real.log (x / n)))),
      sq_nonneg ((F n : ℝ) - α * L - α * Real.log (x / n)),
      mul_le_mul_of_nonneg_right hα2 (sq_nonneg (Real.log (x / n)))]
  have hN : (N : ℝ) ≤ x := Nat.floor_le hx₀
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul] at hsum
  have hlog := sum_log_div_sq_le hx₀
  have hb : x * L ≤ x * L ^ 2 / T ^ 5 := by
    rw [le_div_iff₀ hT5]
    nlinarith [mul_le_mul_of_nonneg_left hTLx (mul_nonneg hx₀ (by linarith : (0 : ℝ) ≤ L))]
  have hxL : x ≤ x * L := le_mul_of_one_le_right hx₀ hL
  have hK : K * (x * L ^ 2 / T ^ 5 + x * L) ≤ |K| * (2 * (x * L ^ 2 / T ^ 5)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg K))
  have : (8 * |K| + 514) * x * L ^ 2 / T ^ 5 =
      8 * |K| * (x * L ^ 2 / T ^ 5) + 514 * (x * L ^ 2 / T ^ 5) := by ring
  rw [this]
  linarith
theorem card_le_sum_div {s t: Finset ℕ} {g: ℕ → ℝ} {c: ℝ} (hts: t ⊆ s)
    (hg : ∀ n ∈ s, 0 ≤ g n) (hc : 0 < c) (ht : ∀ n ∈ t, c ≤ g n) :
    (t.card : ℝ) ≤ (∑ n ∈ s, g n) / c := by
  rw [le_div_iff₀ hc]
  calc (t.card : ℝ) * c = ∑ n ∈ t, c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ t, g n := Finset.sum_le_sum ht
    _ ≤ ∑ n ∈ s, g n := Finset.sum_le_sum_of_subset_of_nonneg hts fun n hn _ => hg n hn
theorem ncard_setOf_inter_Iio (p: ℕ → Prop) [DecidablePred p] (b: ℕ) :
    ({n | p n} ∩ Set.Iio b).ncard = ((Finset.range b).filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp [and_comm]
theorem parts_ii_proved (hR: RectangleInput) :
    ∃ α : ℝ, ∀ ε > (0 : ℝ),
      HasDensity {n : ℕ | |(f n : ℝ) / Real.log n - α| < ε} 1 := by
  classical
  obtain ⟨α, -, -, K, hK⟩ := variance_f hR
  refine ⟨α, fun ε hε => ?_⟩
  set P : ℕ → Prop := fun n => |(f n : ℝ) / Real.log n - α| < ε
  set c := 4 * |K| / ε ^ 2
  set g : ℝ → ℝ := fun y => (√y)⁻¹ + y⁻¹ + c * (Real.log (Real.log y) ^ 5)⁻¹
  have hg : Tendsto g atTop (𝓝 0) := by
    have := ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).add
      tendsto_inv_atTop_zero).add ((tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num : 5 ≠ 0)).comp tendsto_log_log_atTop)).const_mul c)
    simpa using this
  have hbad : ∀ᶠ b : ℕ in atTop,
      (((Finset.range b).filter fun n => ¬ P n).card : ℝ) ≤ b * g b := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hK,
      tendsto_natCast_atTop_atTop.eventually (tendsto_log_log_atTop.eventually_gt_atTop 0),
      tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_gt_atTop 0),
      eventually_ge_atTop 1] with b hKb hT hL hb
    rw [Nat.floor_natCast] at hKb
    set L := Real.log b
    set T := Real.log L
    have hb₀ : (0 : ℝ) < b := by exact_mod_cast hb
    have hsq := Real.sqrt_nonneg (b : ℝ)
    set s := (Finset.range b).filter fun n => ¬ P n
    rw [← Finset.card_filter_add_card_filter_not (fun n : ℕ => √(b : ℝ) < n) (s := s)]
    push_cast
    have hlow : ((s.filter fun n : ℕ => ¬ √(b : ℝ) < n).card : ℝ) ≤ √b + 1 := by
      have : s.filter (fun n : ℕ => ¬ √(b : ℝ) < n) ⊆ Finset.range (⌊√(b : ℝ)⌋₊ + 1) := by
        intro n hn
        simp only [Finset.mem_filter, not_lt] at hn
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hn.2))
      refine (Nat.cast_le.mpr (Finset.card_le_card this)).trans ?_
      rw [Finset.card_range]
      push_cast
      linarith [Nat.floor_le hsq]
    have hhigh : ((s.filter fun n : ℕ => √(b : ℝ) < n).card : ℝ) ≤
        b * (c * (T ^ 5)⁻¹) := by
      have hc : 0 < (ε * L / 2) ^ 2 := by positivity
      have hsub : s.filter (fun n : ℕ => √(b : ℝ) < n) ⊆ Finset.Icc 1 b := by
        intro n hn
        simp only [s, Finset.mem_filter, Finset.mem_range] at hn
        have : (0 : ℝ) < n := hsq.trans_lt hn.2
        exact Finset.mem_Icc.mpr ⟨by exact_mod_cast this, hn.1.1.le⟩
      refine (card_le_sum_div hsub (fun n _ => sq_nonneg ((f n : ℝ) - α * Real.log n)) hc
        ?_).trans ?_
      · intro n hn
        simp only [s, Finset.mem_filter, Finset.mem_range, P, not_lt] at hn
        obtain ⟨⟨-, hP⟩, hsn⟩ := hn
        have hlo : L / 2 < Real.log n := by
          rw [← Real.log_sqrt hb₀.le]
          exact Real.log_lt_log (Real.sqrt_pos.mpr hb₀) hsn
        have hlog₀ : 0 < Real.log n := by linarith
        have h₁ : ε * L / 2 ≤ |(f n : ℝ) - α * Real.log n| := by
          rw [show (f n : ℝ) - α * Real.log n = ((f n : ℝ) / Real.log n - α) * Real.log n by
            field_simp, abs_mul, abs_of_pos hlog₀]
          nlinarith
        have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
        rwa [sq_abs] at h₂
      · rw [div_le_iff₀ hc]
        calc ∑ n ∈ Finset.Icc 1 b, ((f n : ℝ) - α * Real.log n) ^ 2
            ≤ K * b * L ^ 2 / T ^ 5 := hKb
          _ ≤ |K| * b * L ^ 2 / T ^ 5 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self K) hb₀.le) (sq_nonneg _)) (pow_pos hT 5).le
          _ = b * (c * (T ^ 5)⁻¹) * (ε * L / 2) ^ 2 := by
            simp only [c]
            field_simp
            ring
    have : (b : ℝ) * g b = √b + 1 + b * (c * (T ^ 5)⁻¹) := by
      simp only [g, mul_add]
      rw [← div_eq_mul_inv, Real.div_sqrt, mul_inv_cancel₀ hb₀.ne']
    rw [this]
    linarith
  have hratio : ∀ᶠ b : ℕ in atTop,
      ((({n | P n} ∩ Set.Iio b).ncard : ℝ) / (Set.Iio b).ncard) =
        1 - (((Finset.range b).filter fun n => ¬ P n).card : ℝ) / b := by
    filter_upwards [eventually_ge_atTop 1] with b hb
    have hb₀ : (0 : ℝ) < b := by exact_mod_cast hb
    have := Finset.card_filter_add_card_filter_not P (s := Finset.range b)
    rw [Finset.card_range] at this
    rw [ncard_setOf_inter_Iio, Set.ncard_Iio_nat, eq_sub_iff_add_eq, ← add_div,
      div_eq_one_iff_eq hb₀.ne']
    exact_mod_cast this
  have h₀ : Tendsto (fun b : ℕ => (((Finset.range b).filter fun n => ¬ P n).card : ℝ) / b)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hg.comp tendsto_natCast_atTop_atTop) (Eventually.of_forall fun b => by positivity) ?_
    filter_upwards [hbad, eventually_ge_atTop 1] with b hb hb₁
    rw [Function.comp_apply, div_le_iff₀ (by exact_mod_cast hb₁), mul_comm]
    exact hb
  have : Tendsto (fun b : ℕ => 1 - (((Finset.range b).filter fun n => ¬ P n).card : ℝ) / b)
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h₀
  rw [sub_zero] at this
  exact this.congr' (hratio.mono fun b hb => hb.symm)
theorem ncard_inter_Iio_le {S S' : Set ℕ} (h: S ⊆ S') (b: ℕ) :
    ((S ∩ Set.Iio b).ncard : ℝ) / (Set.Iio b).ncard ≤
      ((S' ∩ Set.Iio b).ncard : ℝ) / (Set.Iio b).ncard :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard
    (Set.inter_subset_inter_left _ h) ((Set.finite_Iio b).inter_of_right _))) (Nat.cast_nonneg _)
theorem parts_i_proved (hR: RectangleInput) :
    ∃ F : ℝ → ℝ, Monotone F ∧ Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧
      ∀ c : ℝ, ContinuousAt F c →
        HasDensity {n : ℕ | (f n : ℝ) / Real.log n ≤ c} (F c) := by
  obtain ⟨α, hα⟩ := parts_ii_proved hR
  refine ⟨fun c => if c < α then 0 else 1, fun a b hab => ?_,
    tendsto_const_nhds.congr' ((eventually_lt_atBot α).mono fun c hc => (ite_eq_left hc).symm),
    tendsto_const_nhds.congr' ((eventually_ge_atTop α).mono fun c hc =>
      (ite_eq_right (not_lt.mpr hc)).symm), fun c hc => ?_⟩
  · dsimp only
    split_ifs with ha hb hb <;> first | exact absurd (hab.trans_lt hb) ha | norm_num
  have hcα : c ≠ α := by
    rintro rfl
    have h₁ := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio c))
    have h₀ : Tendsto (fun c' : ℝ => if c' < c then (0 : ℝ) else 1) (𝓝[<] c) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (ite_eq_left hy).symm)
    rw [ite_eq_right (lt_irrefl c)] at h₁
    exact one_ne_zero (tendsto_nhds_unique h₁ h₀)
  dsimp only
  rcases lt_or_gt_of_ne hcα with h | h
  ·
    rw [ite_eq_left h]
    have hA := hα (α - c) (by linarith)
    set A := {n : ℕ | |(f n : ℝ) / Real.log n - α| < α - c}
    set S := {n : ℕ | (f n : ℝ) / Real.log n ≤ c}
    have hdisj : Disjoint S A := by
      rw [Set.disjoint_left]
      intro n hS hA
      simp only [S, A, Set.mem_ofPred_eq] at hS hA
      linarith [(abs_lt.mp hA).1]
    have hle : ∀ b : ℕ, 0 < b → ((S ∩ Set.Iio b).ncard : ℝ) / (Set.Iio b).ncard ≤
        1 - ((A ∩ Set.Iio b).ncard : ℝ) / (Set.Iio b).ncard := by
      intro b hb
      have hfin := Set.finite_Iio b
      have hunion := Set.ncard_union_eq (hdisj.mono Set.inter_subset_left Set.inter_subset_left)
        (hfin.inter_of_right S) (hfin.inter_of_right A)
      have hsub := Set.ncard_le_ncard (Set.union_subset (Set.inter_subset_right (s := S))
        (Set.inter_subset_right (s := A))) hfin
      rw [hunion] at hsub
      rw [Set.ncard_Iio_nat] at hsub ⊢
      have hb₀ : (0 : ℝ) < b := by exact_mod_cast hb
      rw [le_sub_iff_add_le, ← add_div, div_le_one hb₀]
      exact_mod_cast hsub
    have : Tendsto (fun b : ℕ => 1 - ((A ∩ Set.Iio b).ncard : ℝ) / (Set.Iio b).ncard) atTop
        (𝓝 (1 - 1)) := tendsto_const_nhds.sub hA
    rw [sub_self] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
      (Eventually.of_forall fun b => by positivity)
      ((eventually_gt_atTop 0).mono fun b hb => hle b hb)
  ·
    rw [ite_eq_right (not_lt.mpr h.le)]
    have hA := hα (c - α) (by linarith)
    have hsub : {n : ℕ | |(f n : ℝ) / Real.log n - α| < c - α} ⊆
        {n : ℕ | (f n : ℝ) / Real.log n ≤ c} := by
      intro n hn
      simp only [Set.mem_ofPred_eq] at hn ⊢
      linarith [(abs_lt.mp hn).2]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hA tendsto_const_nhds
      (ncard_inter_Iio_le hsub) fun b => ?_
    have := ncard_inter_Iio_le (Set.subset_univ {n : ℕ | (f n : ℝ) / Real.log n ≤ c}) b
    rw [Set.univ_inter] at this
    exact this.trans (div_self_le_one _)
end Erdos408
end

section
namespace Erdos408.Graph
open Erdos821.Blueprint.Graph
noncomputable abbrev fixedData (q₀ c₀ C₀ vlo vhi : ℝ) (hq₀ : 0 < q₀) (hq₁ : q₀ < 1)
    (hc₀ : 0 < c₀) (hvlo : 0 < vlo) : FixedData where
  a := 0.27
  b := 0.36
  c := 0.39
  d := 0.46
  c₀ := c₀
  C₀ := max C₀ 1
  vMin := vlo
  vMax := max vhi 1
  q := q₀
  ell := 1
  a_pos := by norm_num
  ab := by norm_num
  bc := by norm_num
  cd := by norm_num
  d_lt := by norm_num
  c₀_pos := hc₀
  C₀_pos := lt_max_of_lt_right one_pos
  vMin_pos := hvlo
  vMax_pos := lt_max_of_lt_right one_pos
  q_pos := hq₀
  q_lt := hq₁
  ell_pos := le_rfl
abbrev primeGroups {n: ℕ} (P: Fin n → Finset ℕ) (big: Finset (Fin n))
    (hP : ∀ g p, p ∈ P g → p.Prime) (hd : ∀ g h, g ≠ h → Disjoint (P g) (P h)) :
    PrimeGroups where
  count := n
  primes := P
  big g := decide (g ∈ big)
  prime := hP
  disjoint := hd
lemma mem_primesIcc {a b: ℝ} {p: ℕ} (hp: p ∈ primesIcc a b) :
    p.Prime ∧ a ≤ p ∧ (p : ℝ) ≤ b := by
  rw [primesIcc, Finset.mem_filter, Finset.mem_Icc] at hp
  exact ⟨hp.2, Nat.ceil_le.mp hp.1.1, (Nat.le_floor_iff' hp.2.ne_zero).mp hp.1.2⟩
lemma mem_primesIcc_iff {a b: ℝ} {p: ℕ} :
    p ∈ primesIcc a b ↔ p.Prime ∧ a ≤ p ∧ (p : ℝ) ≤ b := by
  refine ⟨mem_primesIcc, fun ⟨hp, ha, hb⟩ => ?_⟩
  rw [primesIcc, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨Nat.ceil_le.mpr ha, (Nat.le_floor_iff' hp.ne_zero).mpr hb⟩, hp⟩
section
variable {n: ℕ} {P: Fin n → Finset ℕ} {big: Finset (Fin n)}
  {hP : ∀ g p, p ∈ P g → p.Prime} {hd : ∀ g h, g ≠ h → Disjoint (P g) (P h)}
lemma smallGroups_primeGroups :
    (primeGroups P big hP hd).smallGroups = Finset.univ \ big := by
  ext g
  change g ∈ Finset.univ.filter (fun g : Fin n => decide (g ∈ big) = false) ↔ _
  simp
lemma bigGroups_primeGroups: (primeGroups P big hP hd).bigGroups = big := by
  ext g
  change g ∈ Finset.univ.filter (fun g : Fin n => decide (g ∈ big) = true) ↔ _
  simp
lemma V_primeGroups (g: Fin n): (primeGroups P big hP hd).V g = harmonicMass (P g) := by
  simp [PrimeGroups.V, harmonicMass]
lemma intervalBigGroups_primeGroups (h: ∀ g ∈ big, ∃ y z: ℝ, P g = primesIcc y z) :
    intervalBigGroups (primeGroups P big hP hd) := by
  rintro ⟨g, hg⟩
  have hg' : g ∈ big := by simpa [primeGroups] using hg
  obtain ⟨y, z, hyz⟩ := h g hg'
  exact ⟨y, z, fun p => by simp only [hyz]; exact mem_primesIcc_iff⟩
lemma admissible {q₀ c₀ C₀ vlo vhi: ℝ} {hq₀: 0 < q₀} {hq₁: q₀ < 1} {hc₀: 0 < c₀}
    {hvlo : 0 < vlo} {x : ℝ} (hT : 0 ≤ Real.log (Real.log x))
    (hs₁ : c₀ * Real.log (Real.log x) ≤ (Finset.univ \ big).card)
    (hs₂ : ((Finset.univ \ big).card : ℝ) ≤ C₀ * Real.log (Real.log x))
    (hb₁ : c₀ * Real.log (Real.log x) ≤ big.card)
    (hb₂ : (big.card : ℝ) ≤ C₀ * Real.log (Real.log x))
    (hV : ∀ g, vlo ≤ harmonicMass (P g) ∧ harmonicMass (P g) ≤ vhi)
    (hsmall : ∀ g ∉ big, P g ⊆ primesIcc (Real.exp (Real.log x ^ (0.27 : ℝ)))
      (Real.exp (Real.log x ^ (0.36 : ℝ))))
    (hbig : ∀ g ∈ big, P g ⊆ primesIcc (Real.exp (Real.log x ^ (0.39 : ℝ)))
      (Real.exp (Real.log x ^ (0.46 : ℝ)))) :
    (primeGroups P big hP hd).Admissible (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo) x := by
  have hC : C₀ * Real.log (Real.log x) ≤ max C₀ 1 * Real.log (Real.log x) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hT
  refine ⟨?_, ?_, ?_, ?_, fun g => ?_, fun g p hp => ?_⟩
  · rw [smallGroups_primeGroups]; exact hs₁
  · rw [smallGroups_primeGroups]; exact hs₂.trans hC
  · rw [bigGroups_primeGroups]; exact hb₁
  · rw [bigGroups_primeGroups]; exact hb₂.trans hC
  · change vlo ≤ (primeGroups P big hP hd).V g ∧ (primeGroups P big hP hd).V g ≤ max vhi 1
    rw [V_primeGroups]
    exact ⟨(hV g).1, (hV g).2.trans (le_max_left _ _)⟩
  · change p ∈ P g at hp
    change if decide (g ∈ big) = true then _ else _
    by_cases hg : g ∈ big
    · rw [ite_eq_left (decide_eq_true hg)]
      exact (mem_primesIcc (hbig g hg hp)).2
    · rw [ite_eq_right (by simpa using hg)]
      exact (mem_primesIcc (hsmall g hg hp)).2
end
end Erdos408.Graph
end

section
namespace Erdos408.Graph
open Erdos821.Blueprint.Graph
variable {G: PrimeGroups}
def vals {M: ℕ} (a: G.Labels M): Fin G.count → Fin M → ℕ :=
  fun g i => (a g i).val
def trim {J: ℕ} (C: Fin G.count → Finset (Fin J)) (u: G.Aux J) :
    Fin G.count → Fin J → ℕ :=
  fun g i => if i ∈ C g then (u g i).val else 1
lemma V_eq_harmonicMass (g: G.Group): G.V g = harmonicMass (G.primes g) := by
  simp [PrimeGroups.V, harmonicMass]
lemma sum_vals {M: ℕ} {R: Type*} [AddCommMonoid R] (Φ: (Fin G.count → Fin M → ℕ) → R) :
    ∑ a : G.Labels M, Φ (vals a) =
      ∑ p ∈ Fintype.piFinset (fun g => Fintype.piFinset fun _ : Fin M => G.primes g), Φ p := by
  refine Finset.sum_bij' (fun a _ => vals a)
    (fun p hp g i => ⟨p g i, Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hp g) i⟩)
    (fun a _ => ?_) (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)
  simp only [Fintype.mem_piFinset]
  exact fun g i => (a g i).property
lemma sum_mass_trim_eq {J: ℕ} (C: Fin G.count → Finset (Fin J))
    (hV : ∀ g, G.V g ≠ 0) {w : Fin G.count → Fin J → ℕ} (hw : w ∈ auxLabels G.primes C) :
    ∑ u : G.Aux J, (if trim C u = w then ∏ g, ∏ i, G.mu g (u g i) else 0) =
      ∏ g, ∏ i ∈ C g, (harmonicMass (G.primes g) * w g i)⁻¹ := by
  have hw' : ∀ g i, w g i ∈ if i ∈ C g then G.primes g else {1} := fun g i =>
    Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hw g) i
  have hsplit : ∀ u : G.Aux J, (if trim C u = w then ∏ g, ∏ i, G.mu g (u g i) else 0) =
      ∏ g, ∏ i, (if (if i ∈ C g then (u g i).val else 1) = w g i then G.mu g (u g i)
        else 0) := by
    intro u
    by_cases h : trim C u = w
    · rw [ite_eq_left h]
      refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
      exact (ite_eq_left (congrFun (congrFun h g) i)).symm
    · rw [ite_eq_right h]
      obtain ⟨g, i, hgi⟩ : ∃ g i, trim C u g i ≠ w g i := by
        simpa only [funext_iff, not_forall] using h
      exact (Finset.prod_eq_zero (Finset.mem_univ g)
        (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hgi))).symm
  simp_rw [hsplit]
  rw [← Fintype.prod_sum (fun g (y : Fin J → G.Prime g) => ∏ i,
    (if (if i ∈ C g then (y i).val else 1) = w g i then G.mu g (y i) else 0))]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [← Fintype.prod_sum (fun i (y : G.Prime g) =>
    (if (if i ∈ C g then y.val else 1) = w g i then G.mu g y else 0))]
  have hC := Finset.prod_ite_mem Finset.univ (C g)
    fun i => (harmonicMass (G.primes g) * w g i)⁻¹
  rw [Finset.univ_inter] at hC
  rw [← hC]
  · refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ C g
    · have hwi : w g i ∈ G.primes g := by simpa [hi] using hw' g i
      rw [ite_eq_left hi]
      simp only [ite_eq_left hi]
      rw [Fintype.sum_eq_single ⟨w g i, hwi⟩ fun x hx => ite_eq_right fun h => hx (Subtype.ext h)]
      simp [PrimeGroups.mu, V_eq_harmonicMass]
    · have hwi : w g i = 1 := by simpa [hi] using hw' g i
      rw [ite_eq_right hi]
      simp only [ite_eq_right hi, hwi, ite_true]
      have hsum : ∑ j : G.Prime g, G.mu g j = ∑ p ∈ G.primes g, (G.V g * p)⁻¹ :=
        Finset.sum_coe_sort (G.primes g) fun p : ℕ => (G.V g * p)⁻¹
      rw [hsum]
      simp_rw [mul_inv]
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ (hV g)
lemma sum_trim {J: ℕ} (C: Fin G.count → Finset (Fin J)) (hV: ∀ g, G.V g ≠ 0)
    (Φ : (Fin G.count → Fin J → ℕ) → ℂ) :
    ∑ u : G.Aux J, Φ (trim C u) * ((∏ g, ∏ i, G.mu g (u g i) : ℝ) : ℂ) =
      ∑ w ∈ auxLabels G.primes C,
        Φ w * ((∏ g, ∏ i ∈ C g, (harmonicMass (G.primes g) * w g i)⁻¹ : ℝ) : ℂ) := by
  have hmem : ∀ u : G.Aux J, trim C u ∈ auxLabels G.primes C := by
    intro u
    simp only [auxLabels, Fintype.mem_piFinset]
    intro g i
    by_cases hi : i ∈ C g <;> simp [trim, hi]
  calc ∑ u : G.Aux J, Φ (trim C u) * ((∏ g, ∏ i, G.mu g (u g i) : ℝ) : ℂ)
      = ∑ u : G.Aux J, ∑ w ∈ auxLabels G.primes C,
          Φ w * (((if trim C u = w then ∏ g, ∏ i, G.mu g (u g i) else 0) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        simp_rw [apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_zero, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq, ite_eq_left (hmem u)]
    _ = ∑ w ∈ auxLabels G.primes C,
          Φ w * ((∏ g, ∏ i ∈ C g, (harmonicMass (G.primes g) * w g i)⁻¹ : ℝ) : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [← Finset.mul_sum, ← Complex.ofReal_sum, sum_mass_trim_eq C hV hw]
end Erdos408.Graph
end

section
namespace Erdos408.Graph
open Erdos821.Blueprint.Graph
open scoped Classical
variable {G: PrimeGroups}
section Conditions
variable {M J m: ℕ}
lemma physical_iff (n: ℕ) (a: G.Labels M) :
    G.physical M (n : ℤ) a ↔ ∀ g, Function.Injective (vals a g) ∧ ∀ i, vals a g i ∣ n := by
  refine forall_congr' fun g => and_congr ?_ (forall_congr' fun _ => Int.natCast_dvd_natCast)
  exact (Function.Injective.of_comp_iff Subtype.val_injective (a g)).symm
lemma compatible_iff (ν: Pattern G J 1 m) (a b: G.Labels (J + 1)) :
    ν.compatible a b ↔
      ∀ g, ∀ i : Fin J, i ∉ ν.changed g → vals b g i.castSucc = vals a g i.castSucc := by
  constructor
  · intro h g i hi
    exact congrArg Subtype.val (h g i.castSucc ⟨i, rfl, hi⟩).symm
  · rintro h g _ ⟨j, rfl, hj⟩
    exact Subtype.ext (h g j hj).symm
lemma ban_iff (ν: Pattern G J 1 m) (a b: G.Labels (J + 1)) (u: G.Aux J) :
    ν.ban a b u ↔ ∀ g, ∀ i ∈ ν.changed g, ∀ j,
      trim ν.changed u g i ≠ vals a g j ∧ trim ν.changed u g i ≠ vals b g j := by
  refine forall_congr' fun g => forall_congr' fun i => forall_congr' fun hi =>
    forall_congr' fun j => ?_
  rw [show trim ν.changed u g i = (u g i).val from ite_eq_left hi]
  exact and_congr (not_congr Subtype.ext_iff) (not_congr Subtype.ext_iff)
lemma D_eq (ν: Pattern G J 1 m) (a: G.Labels (J + 1)) (u: G.Aux J) :
    ν.D a u = edgeProduct ν.changed (vals a) (trim ν.changed u) := by
  simp only [Pattern.D, edgeProduct]
  refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ ν.changed g
  · simp [trim, hi]
  · simp only [hi, ite_false, vals]
    rfl
lemma edgeProduct_pos {C: Fin G.count → Finset (Fin J)} (a: G.Labels (J + 1))
    (u : G.Aux J) : 0 < edgeProduct C (vals a) (trim C u) := by
  refine Finset.prod_pos fun g _ => Finset.prod_pos fun i _ => ?_
  by_cases hi : i ∈ C g
  · simp only [trim, hi, ite_true]
    exact (G.prime g _ (u g i).property).pos
  · simp only [hi, ite_false]
    exact (G.prime g _ (a g i.castSucc).property).pos
lemma omega_eq (n: ℕ): G.omega (n: ℤ) = groupPrimeCount G.primes n := by
  simp only [PrimeGroups.omega, PrimeGroups.omegaGroup, groupPrimeCount, primeCount,
    Int.natCast_dvd_natCast]
lemma le_groupPrimeCount {ι: Type*} [Fintype ι] {P: ι → Finset ℕ} {n: ℕ}
    {p : ι → Fin M → ℕ} (hmem : ∀ g i, p g i ∈ P g)
    (hp : ∀ g, Function.Injective (p g) ∧ ∀ i, p g i ∣ n) :
    M * Fintype.card ι ≤ groupPrimeCount P n := by
  rw [groupPrimeCount, mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun g _ => ?_
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin M)))
    (t := (P g).filter (· ∣ n)) (p g)
    (fun i _ => Finset.mem_filter.mpr ⟨hmem g i, (hp g).2 i⟩) ((hp g).1.injOn)
  simpa [primeCount] using this
lemma damping_eq {F: FixedData} (hF: F.ell = 1) (A: Model F G J m) (n: ℕ)
    (hn : (J + 1) * G.count ≤ groupPrimeCount G.primes n) :
    A.damping (n : ℤ) = Real.sqrt F.q ^ (groupPrimeCount G.primes n - (J + 1) * G.count) := by
  rw [Model.damping, omega_eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul F.q_pos.le, Nat.cast_sub hn, hF]
  push_cast
  ring_nf
end Conditions
noncomputable def patternRaw {F : FixedData} {J m : ℕ} (A : Model F G J m)
    (v : Fin A.patternCount) (z z' : A.State) : ℂ :=
  if G.physical (J + F.ell) z.1 z.2 ∧ G.physical (J + F.ell) z'.1 z'.2 then
    ∑ u : G.Aux J,
      if (A.pattern v).compatible z.2 z'.2 ∧ (A.pattern v).ban z.2 z'.2 u ∧
          z'.1 = z.1 + A.k * ((A.pattern v).D z.2 u : ℤ) then
        ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass * A.damping z.1 *
            A.damping z'.1 : ℝ) *
          ((A.pattern v).coefficient (G.restrictBig z.2) (G.restrictBig z'.2)
              (fun g => u g.val) *
            imaginaryPower ((A.pattern v).D z.2 u) A.zeta)
      else 0
  else 0
lemma physicalRaw_eq_sum {F: FixedData} {J m: ℕ} (A: Model F G J m) (z z' : A.State) :
    A.physicalRaw false z z' = ∑ v, patternRaw A v z z' := by
  unfold Model.physicalRaw patternRaw
  simp only [Bool.false_eq_true, ite_false]
  split_ifs <;> simp
noncomputable def rawPairing {F : FixedData} {J m : ℕ} (A : Model F G J m)
    (v : Fin A.patternCount) (S S' : Finset ℕ) (f g : ℕ → ℂ) : ℂ :=
  ∑ n ∈ S, ∑ a : G.Labels (J + F.ell), ∑ n' ∈ S', ∑ b : G.Labels (J + F.ell),
    (A.stateMass ((n : ℤ), a) : ℂ) * star (f n) *
      patternRaw A v ((n : ℤ), a) ((n' : ℤ), b) * g n'
noncomputable def pairTerm {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ)
    (q₀ : ℝ) {J : ℕ} (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ) (ζ : ℝ)
    (f g : ℕ → ℂ) (n : ℕ) (p p' : ι → Fin (J + 1) → ℕ) (a : ι → Fin J → ℕ) : ℂ :=
  if (∀ h, Function.Injective (p h) ∧ ∀ i, p h i ∣ n) ∧
      (∀ h, Function.Injective (p' h) ∧ ∀ i, p' h i ∣ n + edgeProduct C p a) ∧
      ∀ h, (∀ i, i ∉ C h → p' h i.castSucc = p h i.castSucc) ∧
        ∀ i ∈ C h, ∀ j, a h i ≠ p h j ∧ a h i ≠ p' h j then
    ((∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) * (harmonicMass (P h))⁻¹ ^ ((C h).card + 1) :
        ℝ) : ℂ) *
      starRingEnd ℂ (f n) * K p p' a * ((edgeProduct C p a : ℂ) ^ ((ζ : ℂ) * Complex.I)) *
      ((Real.sqrt q₀ ^ (groupPrimeCount P n - (J + 1) * Fintype.card ι) *
        Real.sqrt q₀ ^ (groupPrimeCount P (n + edgeProduct C p a) -
          (J + 1) * Fintype.card ι) : ℝ) : ℂ) *
      g (n + edgeProduct C p a)
  else 0
lemma patternPairing_eq_sum {ι: Type*} [Fintype ι] [DecidableEq ι] (P: ι → Finset ℕ)
    (q₀ : ℝ) {J : ℕ} (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ) (ζ : ℝ)
    (S : Finset ℕ) (f g : ℕ → ℂ) :
    patternPairing P q₀ C K ζ S f g =
      ∑ n ∈ S, ∑ p ∈ Fintype.piFinset (fun h => Fintype.piFinset fun _ : Fin (J + 1) => P h),
        ∑ a ∈ auxLabels P C,
          ∑ p' ∈ Fintype.piFinset (fun h => Fintype.piFinset fun _ : Fin (J + 1) => P h),
            pairTerm P q₀ C K ζ f g n p p' a *
              ((∏ h, ∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹ : ℝ) : ℂ) := by
  unfold patternPairing physicalLists
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : ∀ h, Function.Injective (p h) ∧ ∀ i, p h i ∣ n
  · rw [ite_eq_left hp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p' _ => ?_
    unfold pairTerm
    by_cases hp' : (∀ h, Function.Injective (p' h) ∧ ∀ i, p' h i ∣ n + edgeProduct C p a) ∧
        ∀ h, (∀ i, i ∉ C h → p' h i.castSucc = p h i.castSucc) ∧
          ∀ i ∈ C h, ∀ j, a h i ≠ p h j ∧ a h i ≠ p' h j
    · rw [ite_eq_left hp', ite_eq_left ⟨hp, hp'⟩]
      simp only [Finset.prod_mul_distrib]
      push_cast
      ring
    · rw [ite_eq_right hp', ite_eq_right fun h => hp' h.2, zero_mul]
  · rw [ite_eq_right hp]
    refine (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun p' _ => ?_).symm
    unfold pairTerm
    rw [ite_eq_right fun h => hp h.1, zero_mul]
lemma sum_labels_aux {J: ℕ} (C: Fin G.count → Finset (Fin J)) (hV: ∀ g, G.V g ≠ 0)
    (Φ : (Fin G.count → Fin (J + 1) → ℕ) → (Fin G.count → Fin (J + 1) → ℕ) →
      (Fin G.count → Fin J → ℕ) → ℂ) :
    ∑ a : G.Labels (J + 1), ∑ b : G.Labels (J + 1), ∑ u : G.Aux J,
        Φ (vals a) (vals b) (trim C u) * ((∏ g, ∏ i, G.mu g (u g i) : ℝ) : ℂ) =
      ∑ p ∈ Fintype.piFinset (fun h => Fintype.piFinset fun _ : Fin (J + 1) => G.primes h),
        ∑ w ∈ auxLabels G.primes C,
          ∑ p' ∈ Fintype.piFinset (fun h => Fintype.piFinset fun _ : Fin (J + 1) => G.primes h),
            Φ p p' w * ((∏ h, ∏ i ∈ C h, (harmonicMass (G.primes h) * w h i)⁻¹ : ℝ) : ℂ) := by
  calc _ = ∑ a : G.Labels (J + 1), ∑ b : G.Labels (J + 1), ∑ w ∈ auxLabels G.primes C,
          Φ (vals a) (vals b) w *
            ((∏ h, ∏ i ∈ C h, (harmonicMass (G.primes h) * w h i)⁻¹ : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          sum_trim C hV (Φ (vals a) (vals b))
    _ = ∑ a : G.Labels (J + 1), ∑ w ∈ auxLabels G.primes C, ∑ b : G.Labels (J + 1),
          Φ (vals a) (vals b) w *
            ((∏ h, ∏ i ∈ C h, (harmonicMass (G.primes h) * w h i)⁻¹ : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
        refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ =>
          sum_vals fun p' => Φ (vals a) p' w *
            ((∏ h, ∏ i ∈ C h, (harmonicMass (G.primes h) * w h i)⁻¹ : ℝ) : ℂ)) ?_
        exact sum_vals fun p => ∑ w ∈ auxLabels G.primes C,
          ∑ p' ∈ Fintype.piFinset (fun h => Fintype.piFinset fun _ : Fin (J + 1) => G.primes h),
            Φ p p' w * ((∏ h, ∏ i ∈ C h, (harmonicMass (G.primes h) * w h i)⁻¹ : ℝ) : ℂ)
lemma imaginaryPower_eq {D: ℕ} (hD: D ≠ 0) (ζ: ℝ) :
    imaginaryPower D ζ = (D : ℂ) ^ ((ζ : ℂ) * Complex.I) := by
  rw [imaginaryPower, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hD),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]
  ring_nf
lemma markMass_eq (M: ℕ): G.markMass M = ∏ g, (harmonicMass (G.primes g))⁻¹ ^ M := by
  simp [PrimeGroups.markMass, V_eq_harmonicMass, zpow_neg, inv_pow]
lemma physicalTargetMass_eq {J m: ℕ} (ν: Pattern G J 1 m) :
    ν.physicalTargetMass = ∏ g, (harmonicMass (G.primes g))⁻¹ ^ ((ν.changed g).card + 1) := by
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [Pattern.t, V_eq_harmonicMass, zpow_neg, zpow_natCast, inv_pow, add_comm]
section Identity
variable {q₀ c₀ C₀ vlo vhi: ℝ} {hq₀: 0 < q₀} {hq₁: q₀ < 1} {hc₀: 0 < c₀} {hvlo: 0 < vlo}
  {J m : ℕ}
lemma le_groupPrimeCount_of_physical {M n: ℕ} {a: G.Labels M}
    (h : G.physical M (n : ℤ) a) : M * G.count ≤ groupPrimeCount G.primes n := by
  have := le_groupPrimeCount (P := G.primes) (fun g i => (a g i).property)
    ((physical_iff n a).mp h)
  rwa [Fintype.card_fin] at this
theorem rawPairing_eq (B: Family (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo) G J m)
    (ζ : ℝ) (v : Fin B.count)
    (K : (Fin G.count → Fin (J + 1) → ℕ) → (Fin G.count → Fin (J + 1) → ℕ) →
      (Fin G.count → Fin J → ℕ) → ℂ)
    (hK : ∀ a b u, (B.pattern v).coefficient (G.restrictBig a) (G.restrictBig b)
      (fun g => u g.val) = K (vals a) (vals b) (trim (B.pattern v).changed u))
    (hV : ∀ g, G.V g ≠ 0) (S S' : Finset ℕ) (f g : ℕ → ℂ) (hg : ∀ n ∉ S', g n = 0) :
    rawPairing (B.model 1 ζ) v S S' f g =
      patternPairing G.primes q₀ (B.pattern v).changed K ζ S f g := by
  rw [patternPairing_eq_sum]
  unfold rawPairing
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← sum_labels_aux (B.pattern v).changed hV
    (pairTerm G.primes q₀ (B.pattern v).changed K ζ f g n)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hraw : ∀ n' : ℕ, patternRaw (B.model 1 ζ) v ((n : ℤ), a) ((n' : ℤ), b) =
      ∑ u : G.Aux J,
        if G.physical (J + 1) (n : ℤ) a ∧ G.physical (J + 1) (n' : ℤ) b then
          (if (B.pattern v).compatible a b ∧ (B.pattern v).ban a b u ∧
              (n' : ℤ) = n + 1 * ((B.pattern v).D a u : ℤ) then
            (((B.pattern v).auxMass u * (B.pattern v).physicalTargetMass *
                (B.model 1 ζ).damping n * (B.model 1 ζ).damping n' : ℝ) : ℂ) *
              ((B.pattern v).coefficient (G.restrictBig a) (G.restrictBig b)
                  (fun g => u g.val) *
                imaginaryPower ((B.pattern v).D a u) ζ)
          else 0)
        else 0 := by
    intro n'
    unfold patternRaw
    split_ifs <;> simp [Family.model]
  simp_rw [hraw, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hE := D_eq (B.pattern v) a u
  set N := n + edgeProduct (B.pattern v).changed (vals a) (trim (B.pattern v).changed u)
    with hN
  rw [Finset.sum_eq_single N (fun n' _ hn' => ?_) (fun hN' => ?_)]
  · unfold pairTerm
    have hiff : ((∀ h, Function.Injective (vals a h) ∧ ∀ i, vals a h i ∣ n) ∧
        (∀ h, Function.Injective (vals b h) ∧ ∀ i, vals b h i ∣ N) ∧
        ∀ h, (∀ i, i ∉ (B.pattern v).changed h → vals b h i.castSucc = vals a h i.castSucc) ∧
          ∀ i ∈ (B.pattern v).changed h, ∀ j, trim (B.pattern v).changed u h i ≠ vals a h j ∧
            trim (B.pattern v).changed u h i ≠ vals b h j) ↔
        G.physical (J + 1) (n : ℤ) a ∧ G.physical (J + 1) (N : ℤ) b ∧
          (B.pattern v).compatible a b ∧ (B.pattern v).ban a b u := by
      rw [physical_iff, physical_iff, compatible_iff, ban_iff]
      exact and_congr Iff.rfl (and_congr Iff.rfl forall_and)
    by_cases hc : G.physical (J + 1) (n : ℤ) a ∧ G.physical (J + 1) (N : ℤ) b ∧
        (B.pattern v).compatible a b ∧ (B.pattern v).ban a b u
    · rw [ite_eq_left ⟨hc.1, hc.2.1⟩,
        ite_eq_left ⟨hc.2.2.1, hc.2.2.2, by rw [hE, hN]; push_cast; ring⟩,
        ite_eq_left (hiff.mpr hc), Model.stateMass, ite_eq_left hc.1,
        damping_eq rfl _ n (le_groupPrimeCount_of_physical hc.1),
        damping_eq rfl _ N (le_groupPrimeCount_of_physical hc.2.1), hK,
        imaginaryPower_eq (by rw [hE]; exact (edgeProduct_pos a u).ne'), hE, markMass_eq,
        physicalTargetMass_eq, Fintype.card_fin]
      simp only [Pattern.auxMass, Finset.prod_mul_distrib, starRingEnd_apply]
      push_cast
      ring
    · rw [ite_eq_right (mt hiff.mp hc), zero_mul]
      split_ifs with h₁ h₂
      · exact absurd ⟨h₁.1, h₁.2, h₂.1, h₂.2.1⟩ hc
      all_goals simp
  · split_ifs with h₁ h₂
    · exact absurd h₂.2.2 (by rw [hE]; rw [hN] at hn'; omega)
    all_goals simp
  · rw [hg N hN', mul_zero]
end Identity
end Erdos408.Graph
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
theorem average_matLine_eq_lineAverage (x: ℝ) (d: Data K) {P: Finset ℕ}
    (hP : P ⊆ bandPrimes x d) (S : ℕ) [NeZero S] (hS : ∏ p ∈ P, p = S) (G : (ℕ → ℕ) → ℂ)
    (hG : ∀ ℓ ℓ' : ℕ → ℕ, (∀ p ∈ P, ℓ p = ℓ' p) → G ℓ = G ℓ') :
    ((Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℂ))⁻¹ *
        ∑ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod S), G (fun p => matLine p g.1) =
      lineAverage x d G := by
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => by
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 (hP hp)
    exact prime_of_mem_band hi
  set ρ : (ℕ → ℕ) → ℕ → ℕ := fun ℓ p => if p ∈ P then ℓ p else 0
  have hρ : ∀ ℓ, G (ρ ℓ) = G ℓ := fun ℓ => hG _ _ fun p hp => by simp [ρ, hp]
  have hρmem : ∀ ℓ : ℕ → ℕ, (∀ p ∈ P, ℓ p ≤ p) → ρ ℓ ∈ lineSet P := fun ℓ h =>
    mem_lineSet.2 ⟨fun p hp => by simpa [ρ, hp] using h p hp, fun p hp => by simp [ρ, hp]⟩
  have hρeq : ∀ ℓ m : ℕ → ℕ, m ∈ lineSet P → (ρ ℓ = m ↔ ∀ p ∈ P, ℓ p = m p) := by
    intro ℓ m hm
    constructor
    · rintro rfl p hp
      simp [ρ, hp]
    · intro h
      funext p
      by_cases hp : p ∈ P
      · simp [ρ, hp, h p hp]
      · simp [ρ, hp, (mem_lineSet.1 hm).2 p hp]
  have h₁ : ((Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℂ))⁻¹ *
      ∑ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod S), G (fun p => matLine p g.1) =
        ((#(lineSet P) : ℂ))⁻¹ * ∑ m ∈ lineSet P, G m := by
    rw [← card_univ, ← sum_congr rfl fun g _ => hρ (fun p => matLine p g.1)]
    refine average_comp_eq (fun g _ => hρmem _ fun p hp => ?_) (N := S * ∏ p ∈ P, (p - 1))
      (fun m hm => ?_) ?_ G
    · have : NeZero p := ⟨(hPp p hp).ne_zero⟩
      rw [matLine_eq]
      exact localLine_le _
    · rw [← card_matLine_eq hPp hS (mem_lineSet.1 hm).1]
      exact congrArg card (filter_congr fun g _ => hρeq _ m hm)
    · refine mul_ne_zero (NeZero.ne S) (prod_ne_zero_iff.2 fun p hp => ?_)
      have := (hPp p hp).two_le
      omega
  have h₂ : lineAverage x d G = ((#(lineSet P) : ℂ))⁻¹ * ∑ m ∈ lineSet P, G m := by
    rw [lineAverage, lineAssignments_eq_lineSet, ← sum_congr rfl fun ℓ _ => hρ ℓ]
    refine average_comp_eq (fun ℓ hℓ => hρmem ℓ fun p hp => (mem_lineSet.1 hℓ).1 p (hP hp))
      (N := #(lineSet (bandPrimes x d \ P))) (fun m hm => ?_)
      (card_ne_zero_of_mem (s := lineSet (bandPrimes x d \ P)) (a := 0)
        (mem_lineSet.2 ⟨fun p _ => Nat.zero_le p, fun _ _ => rfl⟩)) G
    have hm' := mem_lineSet.1 hm
    refine card_nbij' (fun ℓ p => if p ∈ P then 0 else ℓ p) (fun k p => if p ∈ P then m p else k p)
      (fun ℓ hℓ => ?_) (fun k hk => ?_) (fun ℓ hℓ => ?_) (fun k hk => ?_)
    · obtain ⟨hℓ, -⟩ := mem_filter.1 hℓ
      refine mem_coe.2 (mem_lineSet.2 ⟨fun p hp => ?_, fun p hp => ?_⟩)
      · simp [(mem_sdiff.1 hp).2, (mem_lineSet.1 hℓ).1 p (mem_sdiff.1 hp).1]
      · by_cases hpP : p ∈ P
        · simp [hpP]
        · simp only [hpP, ↓reduceIte]
          exact (mem_lineSet.1 hℓ).2 p fun h => hp (mem_sdiff.2 ⟨h, hpP⟩)
    · have hk' := mem_lineSet.1 (mem_coe.1 hk)
      refine mem_coe.2 (mem_filter.2 ⟨mem_lineSet.2 ⟨fun p hp => ?_, fun p hp => ?_⟩, ?_⟩)
      · by_cases hpP : p ∈ P
        · simpa [hpP] using hm'.1 p hpP
        · simpa [hpP] using hk'.1 p (mem_sdiff.2 ⟨hp, hpP⟩)
      · have hpP : p ∉ P := fun h => hp (hP h)
        simpa [hpP] using hk'.2 p fun h => hp (mem_sdiff.1 h).1
      · funext p
        by_cases hpP : p ∈ P
        · simp [ρ, hpP]
        · simp [ρ, hpP, hm'.2 p hpP]
    · obtain ⟨-, hρℓ⟩ := mem_filter.1 (mem_coe.1 hℓ)
      funext p
      by_cases hpP : p ∈ P
      · simp only [hpP, ↓reduceIte]
        rw [← hρℓ]
        simp [ρ, hpP]
      · simp [hpP]
    · have hk' := mem_lineSet.1 (mem_coe.1 hk)
      funext p
      by_cases hpP : p ∈ P
      · simp [hpP, hk'.2 p fun h => (mem_sdiff.1 h).2 hpP]
      · simp [hpP]
  rw [h₁, h₂]
end Erdos408.OneSided
end
end

section
namespace Erdos408.Graph
open Erdos821.Blueprint.Graph
open Erdos821.Blueprint.Analytic (cell charValue primitiveCharacters CharacterIndex)
open scoped Classical
variable {G: PrimeGroups} {J m: ℕ}
def side (block: G.BigGroup → Bool) (g: G.Group): Bool :=
  if hg : G.big g = true then block ⟨g, hg⟩ else true
def blockSlots (ν: Pattern G J 1 m) (block: G.BigGroup → Bool) (s: Bool) (g: G.Group) :
    Finset (Fin J) :=
  if side block g = s then ν.changed g else ∅
lemma prod_block_eq (ν: Pattern G J 1 m) (block: G.BigGroup → Bool) (s: Bool)
    (x : Fin G.count → Fin J → ℕ) :
    ∏ g : G.BigGroup, ∏ i : Fin J, (if block g = s ∧ i ∈ ν.changed g.val then x g i else 1) =
      slotProduct (blockSlots ν block s) x := by
  unfold slotProduct
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun g : G.Group => G.big g = true)]
  have hsmall : ∏ g : {g : G.Group // ¬ G.big g = true}, ∏ i ∈ blockSlots ν block s g.val,
      x g i = 1 := by
    refine Finset.prod_eq_one fun g _ => ?_
    have : ν.changed g.val = ∅ := ν.small g.val (by simpa using g.property)
    simp [blockSlots, this]
  rw [hsmall, mul_one]
  refine Finset.prod_congr rfl fun g _ => ?_
  have hside : side block g.val = block g := by simp [side, g.property]
  by_cases hb : block g = s
  · simp only [blockSlots, hside, hb, true_and, ite_true]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  · simp [blockSlots, hside, hb]
lemma selectedProduct_eq (ν: Pattern G J 1 m) (block: G.BigGroup → Bool) (s: Bool)
    (u : G.Aux J) :
    selectedProduct ν block s (fun g => u g.val) =
      slotProduct (blockSlots ν block s) (trim ν.changed u) := by
  rw [selectedProduct, ← prod_block_eq]
  refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases h : block g = s ∧ i ∈ ν.changed g.val
  · rw [ite_eq_left h, ite_eq_left h, trim, ite_eq_left h.2]
  · rw [ite_eq_right h, ite_eq_right h]
lemma selectedEndpoint_eq (ν: Pattern G J 1 m) (block: G.BigGroup → Bool) (s: Bool)
    (a : G.Labels (J + 1)) :
    selectedEndpoint ν block s (G.restrictBig a) =
      slotProduct (blockSlots ν block s) fun h i => vals a h i.castSucc := by
  rw [selectedEndpoint, ← prod_block_eq]
  rfl
lemma blockSlots_disjoint_union (ν: Pattern G J 1 m) (block: G.BigGroup → Bool)
    (g : G.Group) :
    Disjoint (blockSlots ν block false g) (blockSlots ν block true g) ∧
      blockSlots ν block false g ∪ blockSlots ν block true g = ν.changed g := by
  cases h : side block g <;> simp [blockSlots, h]
noncomputable def goodCells (ν : Pattern G J 1 m) (block : G.BigGroup → Bool) (s : Bool)
    (h ξ : ℝ) : Finset ℤ :=
  (Finset.univ.image fun u : G.BigAux J => Erdos821.Blueprint.Analytic.cell h (selectedProduct ν block s u)).filter
    fun j => ξ ≤ selectedCellMass ν block s h j
lemma sum_bigAuxMass (ν: Pattern G J 1 m) (hV: ∀ g, G.V g ≠ 0) :
    ∑ u : G.BigAux J, ν.bigAuxMass u = 1 := by
  unfold Pattern.bigAuxMass
  calc _ = ∏ g : G.BigGroup, ∑ y : Fin J → G.Prime g.val, ∏ i, G.mu g.val (y i) := by
        convert (Fintype.prod_sum fun (g : G.BigGroup) (y : Fin J → G.Prime g.val) =>
          ∏ i, G.mu g.val (y i)).symm
    _ = 1 := by
        refine Finset.prod_eq_one fun g _ => ?_
        rw [← Fintype.prod_sum (fun i (y : G.Prime g.val) => G.mu g.val y)]
        refine Finset.prod_eq_one fun i _ => ?_
        have hsum : ∑ y : G.Prime g.val, G.mu g.val y =
            ∑ p ∈ G.primes g.val, (G.V g.val * p)⁻¹ :=
          Finset.sum_coe_sort (G.primes g.val) fun p : ℕ => (G.V g.val * p)⁻¹
        rw [hsum]
        simp_rw [mul_inv]
        rw [← Finset.mul_sum]
        exact inv_mul_cancel₀ (hV g.val)
lemma selectedCellMass_nonneg (ν: Pattern G J 1 m) (block: G.BigGroup → Bool) (s: Bool)
    (h : ℝ) (j : ℤ) : 0 ≤ selectedCellMass ν block s h j := by
  refine Finset.sum_nonneg fun u _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun g _ => Finset.prod_nonneg fun i _ =>
      inv_nonneg.mpr (mul_nonneg (Finset.sum_nonneg fun p _ => by positivity) (by positivity))
  · exact le_rfl
lemma mem_image_of_selectedCellMass_pos {ν: Pattern G J 1 m} {block: G.BigGroup → Bool}
    {s : Bool} {h : ℝ} {j : ℤ} (hj : 0 < selectedCellMass ν block s h j) :
    j ∈ Finset.univ.image fun u : G.BigAux J => Erdos821.Blueprint.Analytic.cell h (selectedProduct ν block s u) := by
  by_contra hc
  refine hj.ne' (Finset.sum_eq_zero fun u _ => ite_eq_right fun hu => hc ?_)
  exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩
lemma card_goodCells_le (ν: Pattern G J 1 m) (block: G.BigGroup → Bool) (s: Bool)
    {h ξ : ℝ} (hξ : 0 < ξ) (hV : ∀ g, G.V g ≠ 0) :
    ((goodCells ν block s h ξ).card : ℝ) ≤ ξ⁻¹ := by
  have hsum : ∑ j ∈ Finset.univ.image (fun u : G.BigAux J => Erdos821.Blueprint.Analytic.cell h (selectedProduct ν block s u)),
      selectedCellMass ν block s h j = 1 := by
    rw [← sum_bigAuxMass ν hV]
    unfold selectedCellMass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ u))]
  have hle : (goodCells ν block s h ξ).card • ξ ≤ 1 := by
    refine (Finset.card_nsmul_le_sum _ _ _ fun j hj => (Finset.mem_filter.mp hj).2).trans ?_
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => selectedCellMass_nonneg ν block s h j
  rw [nsmul_eq_mul] at hle
  rw [← one_div, le_div_iff₀ hξ]
  exact hle
noncomputable def cellTest (h : ℝ) {Q : ℕ} (j : ℤ) (χ : CharacterIndex Q) (n : ℕ) : ℂ :=
  if 0 < n ∧ Erdos821.Blueprint.Analytic.cell h n = j then star (charValue χ n) else 0
noncomputable def cellMark (h : ℝ) {Q : ℕ} (j : ℤ) (χ : CharacterIndex Q) (n : ℕ) : ℂ :=
  if Erdos821.Blueprint.Analytic.cell h n = j then charValue χ n else 0
end Erdos408.Graph
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
