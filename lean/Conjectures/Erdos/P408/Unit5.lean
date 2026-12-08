import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.RingTheory.SimpleRing.Principal

section
namespace Real
open Filter Asymptotics
theorem inv_log_eq_o_one: (fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)) := by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp
end Real
section Issue1584
open MeasureTheory Set Filter Topology
private lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun v : ℝ => Real.log v * Real.exp (-v)) (Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  ·
    have hlog : IntegrableOn (fun v : ℝ => Real.log v) (Ioc 0 1) volume := by
      have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)] at this
    apply Integrable.mono' hlog.norm
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      have h2 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.1])
      rw [h1]
      nlinarith [abs_nonneg (Real.log v), Real.exp_pos (-v)]
  ·
    have hexp : IntegrableOn (fun v : ℝ => (2 : ℝ) * Real.exp ((-1/2) * v)) (Ioi 1) volume := by
      exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 1).const_mul 2
    apply Integrable.mono' hexp
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1 : (1 : ℝ) ≤ v := le_of_lt hv
      have hvpos : (0 : ℝ) < v := by linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hlogabs : |Real.log v| = Real.log v :=
        abs_of_nonneg (Real.log_nonneg hv1)
      have hexpabs : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      rw [hlogabs, hexpabs]
      have hlogv : Real.log v ≤ v := (Real.log_le_sub_one_of_pos hvpos).trans (by linarith)
      have hvexp : v ≤ 2 * Real.exp (v/2) := by
        have := Real.add_one_le_exp (v/2)
        nlinarith [Real.exp_pos (v/2)]
      have hstep : Real.log v * Real.exp (-v) ≤ 2 * Real.exp (v/2) * Real.exp (-v) := by
        apply mul_le_mul_of_nonneg_right (hlogv.trans hvexp) (le_of_lt (Real.exp_pos _))
      have heq : 2 * Real.exp (v/2) * Real.exp (-v) = 2 * Real.exp ((-1/2) * v) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      rw [heq] at hstep
      exact hstep
private lemma integral_log_mul_exp_neg_eq_deriv_Gamma :
    ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) = deriv Real.Gamma 1 := by
  set I : ℝ := ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) with hI
  have h1 := Complex.hasDerivAt_GammaIntegral (s := (1 : ℂ)) (by norm_num)
  have hval : (∫ t : ℝ in Ioi 0, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t))))
      = (I : ℂ) := by
    have key : ∀ t : ℝ, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t)))
        = ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
      intro t
      rw [sub_self, Complex.cpow_zero, one_mul, Complex.ofReal_mul]
    simp_rw [key]
    rw [integral_complex_ofReal, hI]
  rw [hval] at h1
  have h2 : HasDerivAt Complex.Gamma (I : ℂ) 1 := by
    apply h1.congr_of_eventuallyEq
    filter_upwards [(show IsOpen {z : ℂ | (0 : ℝ) < z.re} from isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
    exact Complex.Gamma_eq_integral hz
  have h3 := h2.real_of_complex
  have h4 : HasDerivAt Real.Gamma I 1 := by
    have hcongr : (fun x : ℝ => (Complex.Gamma ↑x).re) = Real.Gamma := by
      funext x
      rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    rw [hcongr, Complex.ofReal_re] at h3
    exact h3
  rw [← h4.deriv]
private theorem mul_integ_log_log_eq_aux (s: ℝ) (hs: 1 < s) :
    (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) =
      - Real.log (s - 1) + deriv Real.Gamma 1 := by
  have hs0 : 0 < s - 1 := by linarith
  set f : ℝ → ℝ := fun x => (s - 1) * Real.log x with hf_def
  set f' : ℝ → ℝ := fun x => (s - 1) / x with hf'_def
  set g : ℝ → ℝ := fun u => (Real.log u - Real.log (s - 1)) * Real.exp (-u) with hg_def
  have hf1 : f 1 = 0 := by simp [hf_def]
  have hf_cont : ContinuousOn f (Ici 1) := by
    apply ContinuousOn.mul continuousOn_const
    apply Real.continuousOn_log.mono
    intro x hx
    simp only [mem_Ici] at hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith
  have hft : Tendsto f atTop atTop := by
    apply Filter.Tendsto.const_mul_atTop hs0
    exact Real.tendsto_log_atTop
  have hff' : ∀ x ∈ Ioi (1:ℝ), HasDerivWithinAt f (f' x) (Ioi x) x := by
    intro x hx
    simp only [mem_Ioi] at hx
    have hxne : x ≠ 0 := by linarith
    have := (Real.hasDerivAt_log hxne).const_mul (s - 1)
    have h2 : HasDerivAt f ((s - 1) * x⁻¹) x := this
    have : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
    rw [this] at h2
    exact h2.hasDerivWithinAt
  have hmono : StrictMonoOn f (Ici 1) := by
    intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    apply mul_lt_mul_of_pos_left _ hs0
    exact Real.log_lt_log (by linarith) hab
  have himg_Ioi : f '' Ioi 1 = Ioi 0 := by
    ext y
    simp only [Set.mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 < Real.log x := Real.log_pos hx
      positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_lt_exp_iff.mpr (div_pos hy hs0)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have himg_Ici : f '' Ici 1 = Ici 0 := by
    ext y
    simp only [Set.mem_image, mem_Ici]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 ≤ Real.log x := Real.log_nonneg hx
      rw [hf_def]; positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_le_exp_iff.mpr (div_nonneg hy hs0.le)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have hg_cont : ContinuousOn g (f '' Ioi 1) := by
    rw [himg_Ioi]
    apply ContinuousOn.mul
    · apply ContinuousOn.sub _ continuousOn_const
      apply Real.continuousOn_log.mono
      intro u hu
      simp only [mem_Ioi] at hu
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  have hg1 : IntegrableOn g (f '' Ici 1) := by
    rw [himg_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have : g = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [this]
    exact e1.sub e2
  have hg2 : IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici 1) := by
    have hff'_Ici : ∀ x ∈ Ici (1:ℝ), HasDerivWithinAt f (f' x) (Ici 1) x := by
      intro x hx
      simp only [mem_Ici] at hx
      have hxne : x ≠ 0 := by linarith
      have hd : HasDerivAt f ((s - 1) * x⁻¹) x := (Real.hasDerivAt_log hxne).const_mul (s - 1)
      have heq : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
      rw [heq] at hd
      exact hd.hasDerivWithinAt
    have hinj : InjOn f (Ici 1) := hmono.injOn
    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ici (1:ℝ)) (f := f) (f' := f') measurableSet_Ici hff'_Ici hinj g
    rw [hiff] at hg1
    apply hg1.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with x hx
    simp only [mem_Ici] at hx
    have hxpos : (0:ℝ) < x := by linarith
    have hf'pos : 0 < f' x := by rw [hf'_def]; positivity
    simp only [smul_eq_mul, Function.comp, abs_of_pos hf'pos]
    ring
  have hcov := integral_comp_mul_deriv_Ioi hf_cont hft hff' hg_cont hg1 hg2
  rw [hf1] at hcov
  have hrhs : ∫ u in Ioi (0:ℝ), g u = deriv Real.Gamma 1 - Real.log (s - 1) := by
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hsplit : (fun u => g u)
        = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [show (∫ u in Ioi (0:ℝ), g u)
        = ∫ u in Ioi (0:ℝ), (Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u))
        from by rw [hsplit]]
    rw [integral_sub e1 e2, integral_log_mul_exp_neg_eq_deriv_Gamma]
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have hlhs : ∫ x in Ioi (1:ℝ), (g ∘ f) x * f' x
      = (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) := by
    have hpt : ∀ x ∈ Ioi (1:ℝ), (g ∘ f) x * f' x
        = (s - 1) * (Real.log (Real.log x) * x ^ (-s)) := by
      intro x hx
      simp only [mem_Ioi] at hx
      have hxpos : (0:ℝ) < x := by linarith
      have hlogpos : 0 < Real.log x := Real.log_pos hx
      have hlogne : Real.log x ≠ 0 := ne_of_gt hlogpos
      have hs1ne : s - 1 ≠ 0 := ne_of_gt hs0
      simp only [Function.comp, hf_def, hg_def, hf'_def]
      rw [Real.log_mul hs1ne hlogne]
      have hexp : Real.exp (-((s - 1) * Real.log x)) = x ^ (-(s - 1)) := by
        rw [Real.rpow_def_of_pos hxpos]
        ring_nf
      rw [hexp]
      have hx1 : x ^ (-(s - 1)) * ((s - 1) / x) = (s - 1) * x ^ (-s) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one x]
        rw [show x ^ (-(s - 1)) * ((s - 1) * x ^ (-1 : ℝ))
            = (s - 1) * (x ^ (-(s - 1)) * x ^ (-1 : ℝ)) by ring]
        rw [← Real.rpow_add hxpos]
        ring_nf
      rw [show (Real.log (s - 1) + Real.log (Real.log x) - Real.log (s - 1))
          = Real.log (Real.log x) by ring]
      linear_combination Real.log (Real.log x) * hx1
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  rw [hlhs, hrhs] at hcov
  rw [hcov]
  ring
end Issue1584
namespace Mertens
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log
lemma sum_Ioc_one_eq_sum_Ioc_zero {f: ℕ → ℝ} {x: ℕ} (hx: 1 ≤ x) (hf: f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa
theorem sum_log_le {x: ℝ} (hx: 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)
lemma integral_log_le {a b: ℝ} (ha: 1 ≤ a) (hab: a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
theorem sum_log_ge {x: ℝ} (hx: 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]
theorem sum_log_eq_sum_mangoldt {x: ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]
noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
theorem sum_mangoldt_div_eq (x: ℝ): ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind
theorem E₁Λ.ge {x: ℝ} (hx: 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring
theorem E₁Λ.le {x: ℝ} (hx: 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
theorem sum_mangoldt_div_eq_log {x: ℝ} (hx: 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]
theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ sum_mangoldt_div_eq_log hx⟩
noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
theorem sum_log_prime_div_eq (x: ℝ): ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind
theorem E₁p.le_E₁Λ (x: ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity
theorem E₁p.le {x: ℝ} (hx: 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]
noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
lemma E₁.summand_nonneg (p: ℕ): 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl
theorem E₁.summable: Summable (fun p: ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity
private lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]
private lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)
private lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith
private lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
private lemma integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq
private lemma integral_log_div_sq :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
  ring_nf
private lemma summable_log_div_sq :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg
private lemma sum_log_div_sq_le :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _ = _ := by
    exact integral_log_div_sq
theorem E₁.le: E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [sum_log_div_sq_le]
    ring_nf
    rfl
theorem E₁.nonneg: E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg
theorem E₁Λ.le_E₁p_add_E₁ {x: ℝ} (hx: 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p
theorem E₁p.ge {x: ℝ} (hx: 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]
theorem sum_log_prime_div_eq_log {x: ℝ} (hx: 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]
theorem E₁p.bounded: ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ sum_log_prime_div_eq_log  hx⟩
noncomputable abbrev γ : ℝ := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)
noncomputable abbrev E₂Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ
lemma sum_Ioc_one_eq_sum_Icc_zero {f: ℕ → ℝ} {x: ℕ} (hx: 1 ≤ x) (hf1: f 1 = 0) (hf0: f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
private theorem sum_div_log_eq {x: ℝ} (hx: 2 ≤ x) (f: ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
private theorem integrable_const_div_mul_log_sq {x: ℝ} (c: ℝ) (hx: 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)

private theorem integrable_E₁Λ_div_mul_log_sq {x: ℝ} (hx: 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
private theorem integrable_E₁p_div_mul_log_sq {x: ℝ} (hx: 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
lemma deriv_log_log {x: ℝ} (hx: 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field
lemma integral_one_div_mul_log {x: ℝ} (hx: 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)
lemma intervalIntegrable_one_div_mul_log {x: ℝ} (hx: 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)
theorem E₂Λ.eq {x: ℝ} (hx: 2 ≤ x) :
    E₂Λ x = E₁Λ x / log x - ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) := by
  unfold E₂Λ
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field : Λ n / (n * log n) = (Λ n / n) / log n)]
  rw [sum_div_log_eq hx]
  rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, Λ n / n) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁Λ t / (t * log t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x / log x + (∫ (x : ℝ) in 2..x, E₁Λ x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁Λ t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁Λ_div_mul_log_sq (by rfl)) (integrable_E₁Λ_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁Λ_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)
private theorem integ_div_mul_log_sq {x: ℝ} (c: ℝ) (hx: 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp
theorem E₂Λ.abs_le {x: ℝ} (hx: 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂Λ.eq hx, abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≥ - 2 / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2) hx)
            (integrable_E₁Λ_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁Λ_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind
theorem E₂Λ.bound: E₂Λ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6, 2
    intro x hx
    convert E₂Λ.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]
theorem E₂Λ.bound' : E₂Λ =o[atTop] (fun _ ↦ (1:ℝ)) := E₂Λ.bound.trans_isLittleO inv_log_eq_o_one
theorem log_zeta_eq_sum (s: ℝ) (hs: 1 < s) :
    log (riemannZeta (s:ℂ)).re = ∑' n, Λ n / (n^s * log n) := by
  have hsc : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs
  have hep := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) hsc
  set S : ℂ := ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) with hS
  have hcpow : ∀ p : Nat.Primes, (p : ℂ) ^ (-(s : ℂ)) = (((p : ℝ) ^ (-s) : ℝ) : ℂ) := by
    intro p
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  set z : Nat.Primes → ℝ := fun p => (p : ℝ) ^ (-s) with hz
  have hz_pos : ∀ p : Nat.Primes, 0 < z p := fun p => by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    positivity
  have hz_lt_one : ∀ p : Nat.Primes, z p < 1 := by
    intro p
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    change (p : ℝ) ^ (-s) < 1
    rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
    right
    exact (Real.one_lt_rpow_iff_of_pos (by positivity)).mpr (Or.inl ⟨hp1, by linarith⟩)
  have hterm : ∀ p : Nat.Primes,
      -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) = ((-Real.log (1 - z p) : ℝ) : ℂ) := by
    intro p
    rw [hcpow p]
    have h1z : (0 : ℝ) < 1 - z p := by have := hz_lt_one p; linarith
    rw [show (1 : ℂ) - ((z p : ℝ) : ℂ) = (((1 - z p : ℝ)) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_log h1z.le]
    push_cast; ring
  set Sr : ℝ := ∑' p : Nat.Primes, -Real.log (1 - z p) with hSr
  have hSeq : S = (Sr : ℂ) := by
    rw [hS, hSr, Complex.ofReal_tsum]
    exact tsum_congr hterm
  have hSim : S.im = 0 := by rw [hSeq]; exact Complex.ofReal_im _
  have hSre : S.re = Sr := by rw [hSeq]; exact Complex.ofReal_re _
  have hlog_zeta : Complex.log (riemannZeta (s : ℂ)) = S := by
    rw [← hep, Complex.log_exp (by rw [hSim]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [hSim]; exact Real.pi_pos.le)]
  have hkey : Real.log (riemannZeta (s : ℂ)).re = Sr := by
    have hζim : (riemannZeta (s : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hs
    have hζeq : riemannZeta (s : ℂ) = ((riemannZeta (s : ℂ)).re : ℂ) := by
      apply Complex.ext <;> simp [hζim]
    have : Real.log (riemannZeta (s : ℂ)).re
        = (Complex.log (riemannZeta (s : ℂ))).re := by
      conv_rhs => rw [hζeq]
      rw [Complex.log_ofReal_re]
    rw [this, hlog_zeta, hSre]
  rw [hkey]
  have habs : ∀ p : Nat.Primes, |z p| < 1 := by
    intro p
    rw [abs_of_pos (hz_pos p)]; exact hz_lt_one p
  have htaylor : ∀ p : Nat.Primes,
      HasSum (fun n : ℕ => (z p) ^ (n + 1) / (n + 1)) (-Real.log (1 - z p)) :=
    fun p => hasSum_pow_div_log_of_abs_lt_one (habs p)
  have hSr_double : Sr = ∑' (p : Nat.Primes) (n : ℕ), (z p) ^ (n + 1) / (n + 1) := by
    rw [hSr]
    exact tsum_congr fun p => ((htaylor p).tsum_eq).symm
  have hsummable_z : Summable z := Nat.Primes.summable_rpow.mpr (by linarith)
  have hsummable_prime : Summable (fun p : Nat.Primes => -Real.log (1 - z p)) := by
    have := Real.summable_log_one_add_of_summable hsummable_z.neg
    convert! this.neg using 1
  have hg_nonneg : ∀ pk : Nat.Primes × ℕ, 0 ≤ (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1) := by
    intro pk; positivity [hz_pos pk.1]
  have hsummable_g : Summable (fun pk : Nat.Primes × ℕ => (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1)) := by
    rw [summable_prod_of_nonneg hg_nonneg]
    refine ⟨fun p => (htaylor p).summable, ?_⟩
    refine hsummable_prime.congr (fun p => ?_)
    exact ((htaylor p).tsum_eq).symm
  have hpoint : ∀ (p : Nat.Primes) (n : ℕ),
      Λ ((p : ℕ) ^ (n + 1)) /
        ((((p : ℕ) ^ (n + 1) : ℕ) : ℝ) ^ s * Real.log (((p : ℕ) ^ (n + 1) : ℕ) : ℝ))
      = (z p) ^ (n + 1) / (n + 1) := by
    intro p n
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero n), vonMangoldt_apply_prime p.prop]
    have hcast : (((p : ℕ) ^ (n + 1) : ℕ) : ℝ) = (p : ℝ) ^ (n + 1) := by push_cast; ring
    rw [hcast, Real.log_pow]
    rw [show (z p) ^ (n + 1) = ((p : ℝ) ^ (n + 1)) ^ (-s) by
      rw [hz]; rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) (n + 1),
        ← Real.rpow_natCast ((p : ℝ)) (n + 1), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]; ring_nf]
    rw [Real.rpow_neg (by positivity)]
    field_simp
    push_cast
    ring
  set F : ℕ → ℝ := fun n => Λ n / ((n : ℝ) ^ s * Real.log n) with hF
  have hsupp : Function.support F ⊆ {n : ℕ | IsPrimePow n} := by
    intro n hn
    rw [Function.mem_support] at hn
    simp only [Set.mem_ofPred_eq]
    by_contra hpp
    apply hn
    simp only [hF, vonMangoldt_eq_zero_iff.mpr hpp, zero_div]
  have hprod_eq : (∑' pk : Nat.Primes × ℕ, (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1))
      = ∑' m : {n : ℕ // IsPrimePow n}, F m.val := by
    rw [← Equiv.tsum_eq Nat.Primes.prodNatEquiv (fun m : {n : ℕ // IsPrimePow n} => F m.val)]
    apply tsum_congr
    intro pk
    rw [Nat.Primes.coe_prodNatEquiv_apply, hF]
    exact (hpoint pk.1 pk.2).symm
  rw [hSr_double, ← hsummable_g.tsum_prod' (fun p => (htaylor p).summable), hprod_eq]
  exact tsum_subtype_eq_of_support_subset hsupp
section
open MeasureTheory Set
namespace LogZetaInteg
private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)
private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x
@[simp] private lemma c_zero : c 0 = 0 := by simp [c]
@[simp] private lemma c_one : c 1 = 0 := by simp [c, vonMangoldt_apply_one]
private lemma c_nonneg (d: ℕ): 0 ≤ c d := by
  unfold c
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · apply div_nonneg vonMangoldt_nonneg
    have : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
    have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity
private lemma summable_log_rpow_div_rpow (a: ℝ) {s: ℝ} (hs: 1 < s) :
    Summable (fun n : ℕ => (Real.log n) ^ a / (n:ℝ) ^ s) := by
  have hε : (0:ℝ) < (s - 1) / 2 := by linarith
  refine summable_of_isBigO_nat (g := fun n : ℕ => (n:ℝ) ^ ((s - 1) / 2 - s)) ?_ ?_
  · rw [Real.summable_nat_rpow]; linarith
  · have ho : (fun x : ℝ => (Real.log x) ^ a) =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2)) :=
      (isLittleO_log_rpow_rpow_atTop a hε).isBigO
    have hmul : (fun x : ℝ => (Real.log x) ^ a / x ^ s)
        =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s) := by
      simpa only [div_eq_mul_inv] using ho.mul (isBigO_refl (fun x : ℝ => (x ^ s)⁻¹) atTop)
    have heq : (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s)
        =ᶠ[atTop] (fun x : ℝ => x ^ ((s - 1) / 2 - s)) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
    exact (hmul.trans_eventuallyEq heq).natCast_atTop
private lemma summable_vonMangoldt_div_rpow (s: ℝ) (hs: 1 < s) :
    Summable (fun n : ℕ => (Λ n : ℝ) / (n:ℝ) ^ s) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg (by positivity)) ?_
    (summable_log_rpow_div_rpow 1 hs)
  intro n
  rw [Real.rpow_one]
  gcongr
  exact vonMangoldt_le_log
private lemma summable_c_term (s: ℝ) (hs: 1 < s) :
    Summable (fun d : ℕ => c d * ((d:ℝ) ^ (1 - s) / (s - 1))) := by
  have hs1 : (0:ℝ) < s - 1 := by linarith
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((summable_vonMangoldt_div_rpow s hs).mul_left (1 / (Real.log 2 * (s - 1))))
  ·
    refine mul_nonneg (c_nonneg d) (div_nonneg ?_ hs1.le)
    rcases eq_or_ne (d:ℝ) 0 with hd | hd
    · rw [hd, Real.zero_rpow (by linarith : (1 - s) ≠ 0)]
    · positivity
  ·
    rcases lt_or_ge d 2 with hd | hd
    · have hc : c d = 0 := by interval_cases d <;> simp
      rw [hc, zero_mul]
      exact mul_nonneg (by positivity) (div_nonneg vonMangoldt_nonneg (by positivity))
    · have hd2 : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      have hd0 : (0:ℝ) < (d:ℝ) := by linarith
      have hlogge : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd2
      have hds : (0:ℝ) < (d:ℝ) ^ s := Real.rpow_pos_of_pos hd0 s
      have hkey : c d * ((d:ℝ) ^ (1 - s) / (s - 1)) = Λ d / ((d:ℝ) ^ s * Real.log d * (s - 1)) := by
        unfold c
        rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hd0, Real.rpow_one, Real.rpow_neg hd0.le]
        field_simp
      have hcb : (d:ℝ) ^ s * Real.log 2 * (s - 1) ≤ (d:ℝ) ^ s * Real.log d * (s - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogge hds.le) hs1.le
      rw [hkey, show (1 / (Real.log 2 * (s - 1))) * ((Λ d : ℝ) / (d:ℝ) ^ s)
          = Λ d / ((d:ℝ) ^ s * Real.log 2 * (s - 1)) from by field_simp]
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) hcb
theorem log_zeta_eq_integ_aux (s: ℝ) (hs: 1 < s) :
    Real.log (riemannZeta (s:ℂ)).re =
      (s - 1) * ∫ x in Set.Ioi 1, (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) := by
  rw [Mertens.log_zeta_eq_sum s hs]
  symm
  have hstep1 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s)
        = (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, c d) * x ^ (-s) := by
    intro x hx
    simp only [Mertens.E₂Λ, c]
    ring
  have hstep2 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) = ∑' d : ℕ, f s d x := by
    intro x hx
    rw [hstep1 x hx]
    simp only [f]
    rw [Finset.sum_mul]
    have hx0 : (0:ℝ) ≤ x := by have := hx; simp only [Set.mem_Ioi] at this; linarith
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊) ?_]
    · apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Ioc] at hd
      have hdx : (d:ℝ) ≤ x := by
        rw [← Nat.le_floor_iff hx0]; exact hd.2
      rw [Set.indicator_of_mem (by simpa using hdx)]
    · intro d hd
      simp only [Finset.mem_Ioc, not_and, not_le] at hd
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0; simp
      · have hfloor : ⌊x⌋₊ < d := hd hd0
        have hdx : x < (d:ℝ) := by
          rw [← Nat.floor_lt hx0]; exact hfloor
        rw [Set.indicator_of_notMem (by simpa using not_le.mpr hdx)]
        ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hstep2]
  have hperterm : ∀ d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0; simp [f]
    simp only [f]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    congr 1
    have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd0
    have hdR0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    set A : Set ℝ := Set.Ioi (1:ℝ) ∩ Set.Ici (d:ℝ) with hA
    have hae : A =ᵐ[volume] Set.Ioi (d:ℝ) := by
      have h1 : A =ᵐ[volume] (Set.Ici (1:ℝ) ∩ Set.Ici (d:ℝ) : Set ℝ) :=
        MeasureTheory.ae_eq_set_inter MeasureTheory.Ioi_ae_eq_Ici (by filter_upwards with x <;> rfl)
      rw [Set.Ici_inter_Ici, max_eq_right hdR] at h1
      exact h1.trans MeasureTheory.Ioi_ae_eq_Ici.symm
    rw [MeasureTheory.setIntegral_congr_set hae]
    rw [integral_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) hdR0,
      show (-s + 1 : ℝ) = 1 - s by ring]
    have hs1 : (1 - s) ≠ 0 := by linarith
    have hs2 : (s - 1) ≠ 0 := by linarith
    field_simp
    ring
  have hint : ∀ d : ℕ, MeasureTheory.IntegrableOn (f s d) (Set.Ioi (1:ℝ)) := by
    intro d
    unfold f
    apply MeasureTheory.Integrable.const_mul
    rw [show MeasureTheory.Integrable ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
        (volume.restrict (Set.Ioi (1:ℝ)))
      ↔ MeasureTheory.IntegrableOn ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
          (Set.Ioi (1:ℝ)) volume from Iff.rfl,
      MeasureTheory.integrableOn_indicator_iff (measurableSet_Ici.nullMeasurableSet)]
    apply MeasureTheory.IntegrableOn.mono_set
      (integrableOn_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) (by norm_num : (0:ℝ) < 1/2))
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi] at hx ⊢
    linarith [hx.2]
  have hnorm_int : ∀ d : ℕ,
      ∫ x in Set.Ioi (1:ℝ), ‖f s d x‖ = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rw [← hperterm d]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hfnn : 0 ≤ f s d x := by
      simp only [f]
      apply mul_nonneg (c_nonneg d)
      by_cases hxd : (d:ℝ) ≤ x
      · rw [Set.indicator_of_mem (by simpa using hxd)]
        exact le_of_lt (Real.rpow_pos_of_pos (by linarith) _)
      · rw [Set.indicator_of_notMem (by simpa using hxd)]
    change ‖f s d x‖ = f s d x
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
  have hinterchange : ∫ x in Set.Ioi (1:ℝ), ∑' d : ℕ, f s d x
      = ∑' d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x := by
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm hint ?_).symm
    apply (summable_c_term s hs).congr
    intro d
    exact (hnorm_int d).symm
  rw [hinterchange]
  simp_rw [hperterm]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro d
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0; simp
  · have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    have hsub : (d:ℝ) ^ (1 - s) = (d:ℝ) ^ (-s) * (d:ℝ) := by
      rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hdR, Real.rpow_one]
    have hs1 : s - 1 ≠ 0 := by linarith
    have hneg : (d:ℝ) ^ (-s) = ((d:ℝ) ^ s)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hdR)]
    unfold c
    rw [hsub, hneg]
    field_simp
end LogZetaInteg
end
private theorem log_zeta_eq_integ (s: ℝ) (hs: 1 < s) :
    log (riemannZeta (s:ℂ)).re = (s - 1) * ∫ x in .Ioi 1, (log (log x) + γ + E₂Λ x) * x^(-s) :=
  LogZetaInteg.log_zeta_eq_integ_aux s hs
private theorem mul_integ_log_log_eq (s: ℝ) (hs: 1 < s) :
    (s - 1) * ∫ x in .Ioi 1, log (log x) * x^(-s) = - log (s - 1) + deriv Gamma 1 :=
  mul_integ_log_log_eq_aux s hs
private theorem mul_integ_gamma_eq (s) (hs: 1 < s): (s - 1) * ∫ x in .Ioi 1, γ * x^(-s) = γ := by
  rw [MeasureTheory.integral_const_mul γ (· ^ (-s)), @integral_Ioi_rpow_of_lt (-s), one_rpow] <;>
    grind
private theorem integrableOn_Ioi_mul_rpow_neg_of_abs_le
    {c B a s : ℝ} (hc : 0 < c) (has : a + 1 < s) {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ x ∈ Set.Ioi c, |f x| ≤ B * x ^ a) :
    MeasureTheory.IntegrableOn (fun x => f x * x ^ (-s)) (Set.Ioi c) := by
  have hg : MeasureTheory.IntegrableOn (fun x => B * x ^ (a - s)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : a - s < -1) hc).const_mul B
  refine MeasureTheory.Integrable.mono' hg
    (hf.mul (measurable_id.pow_const (-s))).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : (0:ℝ) < x := hc.trans hx
  have hxs : (0:ℝ) < x ^ (-s) := Real.rpow_pos_of_pos hxpos _
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos hxs]
  calc |f x| * x ^ (-s) ≤ B * x ^ a * x ^ (-s) :=
        mul_le_mul_of_nonneg_right (hbound x hx) hxs.le
    _ = B * x ^ (a - s) := by rw [mul_assoc, ← Real.rpow_add hxpos, sub_eq_add_neg]
private theorem integrableOn_log_log_mul_rpow (s: ℝ) (hs: 1 < s) :
    MeasureTheory.IntegrableOn (fun x => log (log x) * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 2)]
  apply MeasureTheory.IntegrableOn.union
  ·
    have hll : MeasureTheory.IntegrableOn (fun x => log (log x)) (Set.Ioc 1 2) := by
      have h : IntervalIntegrable (log ∘ log) MeasureTheory.volume 1 2 := by
        apply MeromorphicOn.intervalIntegrable_log
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
        exact (analyticAt_log (by linarith [hx.1] : 0 < x)).meromorphicAt
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h
    have hmul : MeasureTheory.IntegrableOn (fun x => x ^ (-s) * log (log x)) (Set.Ioc 1 2) := by
      apply hll.bdd_mul (c := 1)
      · fun_prop
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x) _)]
        calc x ^ (-s) ≤ (1:ℝ) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1.le (by linarith)
          _ = 1 := Real.one_rpow _
    simpa [mul_comm] using hmul
  ·
    set ε := (s - 1) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := ε) (B := 1 / ε + |log (log 2)|)
      (by norm_num) (by rw [hε]; linarith) (Real.measurable_log.comp Real.measurable_log) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx1 : (1:ℝ) ≤ x ^ ε := Real.one_le_rpow (by linarith) hεpos.le
    have hlogx : 0 < log x := Real.log_pos (by linarith)
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hmono : log 2 ≤ log x := Real.log_le_log (by norm_num) (by linarith)
    have hub : log (log x) ≤ x ^ ε / ε :=
      calc log (log x) ≤ log x := (Real.log_le_sub_one_of_pos hlogx).trans (by linarith)
        _ ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hεpos
    have hlb : log (log 2) ≤ log (log x) := Real.log_le_log hlog2 hmono
    have hxε : 0 ≤ x ^ ε / ε := by positivity
    calc |log (log x)| ≤ x ^ ε / ε + |log (log 2)| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (log (log 2))],
            by linarith [abs_nonneg (log (log 2))]⟩
      _ ≤ (1 / ε + |log (log 2)|) * x ^ ε := by
          have h2 : |log (log 2)| ≤ |log (log 2)| * x ^ ε := le_mul_of_one_le_right (abs_nonneg _) hx1
          have h1 : x ^ ε / ε = 1 / ε * x ^ ε := by ring
          rw [add_mul]; linarith
private theorem integrableOn_γ_mul_rpow (s: ℝ) (hs: 1 < s) :
    MeasureTheory.IntegrableOn (fun x => γ * x ^ (-s)) (Set.Ioi 1) := by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) one_pos).const_mul γ
private theorem integrableOn_E₂Λ_mul_rpow (s: ℝ) (hs: 1 < s) :
    MeasureTheory.IntegrableOn (fun x => E₂Λ x * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num : (1:ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  ·
    have hsub : Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1 := fun x hx => hx.1
    have h1 := (integrableOn_γ_mul_rpow s hs).mono_set hsub
    have h2 := (integrableOn_log_log_mul_rpow s hs).mono_set hsub
    have hb : MeasureTheory.IntegrableOn
        (fun x => -(log (log x) * x ^ (-s)) - γ * x ^ (-s)) (Set.Ioo 1 2) :=
      h2.neg.sub h1
    apply hb.congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [Set.mem_Ioo] at hx
    have hfloor : ⌊ x ⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
    have hsum : (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / ((d:ℝ) * log d)) = 0 := by rw [hfloor]; norm_num
    change -(log (log x) * x ^ (-s)) - γ * x ^ (-s)
        = (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ) * x ^ (-s)
    rw [hsum]; ring
  ·
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := 0) (B := (log 4 + 6) / log 2)
      (by norm_num) (by linarith) (by fun_prop) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hc : 0 ≤ log 4 + 6 := by positivity
    rw [Real.rpow_zero, mul_one]
    have hb2 : (log 4 + 6) / log x ≤ (log 4 + 6) / log 2 :=
      div_le_div_of_nonneg_left hc hlog2 (Real.log_le_log (by norm_num) (le_of_lt hx))
    exact (E₂Λ.abs_le (le_of_lt hx)).trans hb2
private theorem log_zeta_eq (s: ℝ) (hs: 1 < s) :
    log (riemannZeta (s:ℂ)).re = - log (s - 1) + deriv Gamma 1 + γ + (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x^(-s) := by
  rw [log_zeta_eq_integ s hs]
  have key : (∫ x in Set.Ioi 1, (log (log x) + γ + E₂Λ x) * x ^ (-s))
      = (∫ x in Set.Ioi 1, log (log x) * x ^ (-s))
        + (∫ x in Set.Ioi 1, γ * x ^ (-s))
        + (∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)) := by
    rw [← MeasureTheory.integral_add (integrableOn_log_log_mul_rpow s hs)
      (integrableOn_γ_mul_rpow s hs)]
    rw [← MeasureTheory.integral_add (f := fun x => log (log x) * x ^ (-s) + γ * x ^ (-s))
      (g := fun x => E₂Λ x * x ^ (-s))
      ((integrableOn_log_log_mul_rpow s hs).add (integrableOn_γ_mul_rpow s hs))
      (integrableOn_E₂Λ_mul_rpow s hs)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring
  rw [key, mul_add, mul_add, mul_integ_log_log_eq s hs, mul_integ_gamma_eq s hs]
private lemma zeta_pole_mul_re_tendsto_one :
    Filter.Tendsto (fun s : ℝ => (s - 1) * (riemannZeta (s : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  have hofReal :
      Filter.Tendsto (fun s : ℝ => (s : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin (1 : ℂ) ({1} : Set ℂ)ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_compl_singleton_iff.mpr (by
        norm_num
        exact ne_of_gt (Set.mem_Ioi.mp hs))
  have hcomplex :
      Filter.Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta (s : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    riemannZeta_residue_one.comp hofReal
  have hreal :
      Filter.Tendsto
        (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)).re)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 : ℝ)) :=
    (Complex.continuous_re.tendsto (1 : ℂ)).comp hcomplex
  simpa [Complex.ofReal_sub, Complex.ofReal_mul] using hreal
private theorem log_zeta_limit :
    Filter.Tendsto
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hlog :
      Filter.Tendsto
        (fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
      zeta_pole_mul_re_tendsto_one
  have hEq :
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos : 0 < s - 1 := sub_pos.mpr (Set.mem_Ioi.mp hs)
    have hzpos : 0 < (riemannZeta (s : ℂ)).re :=
      riemannZeta_re_pos_of_one_lt (Set.mem_Ioi.mp hs)
    rw [Real.log_mul hspos.ne' hzpos.ne']
    ring
  simpa using hlog.congr' (hEq.mono fun s hs => hs.symm)
section
open MeasureTheory Set
private lemma measurable_E₂Λ: Measurable E₂Λ := by fun_prop
private lemma E₂Λ_eq_on_Ioo {x: ℝ} (hx: x ∈ Set.Ioo (1: ℝ) 2) :
    E₂Λ x = - log (log x) - γ := by
  obtain ⟨h1, h2⟩ := hx
  have hf : ⌊x⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
  unfold E₂Λ
  rw [hf]
  simp
private lemma abs_E₂Λ_le_on_Ioo {x: ℝ} (hx: x ∈ Set.Ioo (1: ℝ) 2) :
    |E₂Λ x| ≤ |log (x - 1)| + log 2 + |γ| := by
  obtain ⟨hx1, hx2⟩ := hx
  have hloglog : |log (log x)| ≤ |log (x - 1)| + log 2 := by
    have hxpos : (0:ℝ) < x := by linarith
    have hlogx_pos : 0 < log x := Real.log_pos hx1
    have hxm1 : 0 < x - 1 := by linarith
    have hub : log x ≤ x - 1 := by have := Real.log_le_sub_one_of_pos hxpos; linarith
    have hlb2 : (x - 1) / 2 ≤ log x := by
      have h := Real.log_le_sub_one_of_pos (x := 1 / x) (by positivity)
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one] at h
      simp only [zero_sub] at h
      have h12 : (x - 1) / 2 ≤ 1 - 1 / x := by
        rw [← sub_nonneg]
        have e : (1 - 1 / x) - (x - 1) / 2 = (3 * x - 2 - x ^ 2) / (2 * x) := by field_simp; ring
        rw [e]; exact div_nonneg (by nlinarith [hx1, hx2]) (by positivity)
      linarith
    have hupper : log (log x) ≤ log (x - 1) := Real.log_le_log hlogx_pos hub
    have hlower : log (x - 1) - log 2 ≤ log (log x) := by
      have := Real.log_le_log (show (0:ℝ) < (x - 1) / 2 by positivity) hlb2
      rwa [Real.log_div (by linarith) (by norm_num)] at this
    have h2 : (0:ℝ) ≤ log 2 := Real.log_nonneg (by norm_num)
    rw [abs_le]
    exact ⟨by have := neg_abs_le (log (x - 1)); linarith,
          by have := le_abs_self (log (x - 1)); linarith⟩
  rw [E₂Λ_eq_on_Ioo ⟨hx1, hx2⟩]
  have htri : |(- log (log x) - γ)| ≤ |log (log x)| + |γ| := by
    have h := abs_sub (-log (log x)) γ
    rwa [abs_neg] at h
  linarith
private lemma abs_E₂Λ_le_const {x: ℝ} (hx: 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log 2 :=
  (E₂Λ.abs_le hx).trans <| div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)
private lemma integrableOn_log_sub_one_bound :
    IntegrableOn (fun x => |log (x - 1)| + log 2 + |γ|) (Set.Ioo 1 2) volume := by
  have hlog : IntegrableOn (fun x => |log (x - 1)|) (Set.Ioo 1 2) volume := by
    have h0 : IntervalIntegrable (fun x => log x) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'
    have h1 : IntervalIntegrable (fun x => log (x - 1)) volume (0 + 1) (1 + 1) :=
      h0.comp_sub_right 1
    norm_num at h1
    exact (h1.1.mono_set Set.Ioo_subset_Ioc_self).abs
  have hc : IntegrableOn (fun _ : ℝ => log 2 + |γ|) (Set.Ioo (1 : ℝ) 2) volume :=
    integrableOn_const (measure_Ioo_lt_top).ne (by finiteness)
  have hsum : IntegrableOn (fun x => |log (x - 1)| + (log 2 + |γ|)) (Set.Ioo 1 2) volume :=
    hlog.add hc
  exact hsum.congr_fun (fun x _ => by ring) measurableSet_Ioo
private lemma integrableOn_E₂Λ_Ioo {X: ℝ} (_hX: 2 ≤ X) :
    IntegrableOn E₂Λ (Set.Ioo 1 X) volume := by
  have hsub : Set.Ioo (1 : ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X := by
    intro x hx; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Icc] at *
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2.le⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · have hg := integrableOn_log_sub_one_bound
    refine Integrable.mono' hg measurable_E₂Λ.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_on_Ioo hx
  · refine Integrable.mono' (g := fun _ => (log 4 + 6) / log 2) ?_
      measurable_E₂Λ.aestronglyMeasurable ?_
    · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_const hx.1
private lemma sub_one_mul_integral_E₂Λ_tendsto :
    Filter.Tendsto (fun s : ℝ => (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨X₀, hX₀⟩ : ∃ X, ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := by
    have := E₂Λ.bound'.def (by positivity : (0:ℝ) < ε / 2)
    simp only [Real.norm_eq_abs, abs_one, mul_one] at this
    rw [Filter.eventually_atTop] at this; exact this
  set X := max X₀ 2 with hXdef
  have hX2 : 2 ≤ X := le_max_right _ _
  have hXge : ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := fun x hx => hX₀ x (le_trans (le_max_left _ _) hx)
  set B := ∫ x in Set.Ioo 1 X, |E₂Λ x| with hBdef
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo (fun x _ => abs_nonneg _)
  refine ⟨min 1 (ε / 2 / (B + 1)), by positivity, ?_⟩
  intro s hs hdist
  simp only [Set.mem_Ioi] at hs
  rw [Real.dist_eq] at hdist
  have hs1 : s - 1 < min 1 (ε / 2 / (B + 1)) := by
    rw [abs_of_pos (by linarith)] at hdist; exact hdist
  have hsm1 : 0 < s - 1 := by linarith
  have hintAbs : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi 1) volume := by
    have h2 : IntegrableOn (fun x => |E₂Λ x * x ^ (-s)|) (Set.Ioi 1) volume :=
      (integrableOn_E₂Λ_mul_rpow s hs).abs
    refine h2.congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only [Set.mem_Ioi] at hx
    change |E₂Λ x * x ^ (-s)| = |E₂Λ x| * x ^ (-s)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hintAbsIoc : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioc 1 X) volume :=
    hintAbs.mono_set Set.Ioc_subset_Ioi_self
  have hintAbsIoiX : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi X) volume :=
    hintAbs.mono_set (Set.Ioi_subset_Ioi (by linarith))
  have hsplit : ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) =
      (∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s)) + ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) := by
    have hu : Set.Ioi (1:ℝ) = Set.Ioc 1 X ∪ Set.Ioi X :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hu, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_left))
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_right))]
  have hp1 : ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ B := by
    rw [hBdef]
    have ha : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioo 1 X) volume := (integrableOn_E₂Λ_Ioo hX2).abs
    have habsIoc : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioc 1 X) volume :=
      ha.congr_set_ae (Ioo_ae_eq_Ioc).symm
    rw [← integral_Ioc_eq_integral_Ioo]
    apply setIntegral_mono_on hintAbsIoc habsIoc measurableSet_Ioc
    intro x hx
    have hx1 : (1:ℝ) ≤ x := by have := hx.1; linarith
    have hle1 : x ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    calc |E₂Λ x| * x ^ (-s) ≤ |E₂Λ x| * 1 := by gcongr
      _ = |E₂Λ x| := mul_one _
  have hp2 : ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ (ε / 2) * (X ^ (1 - s) / (s - 1)) := by
    have hrpow_int : IntegrableOn (fun x : ℝ => x ^ (-s)) (Set.Ioi X) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X)
    have hval : ∫ x in Set.Ioi X, x ^ (-s) = X ^ (1 - s) / (s - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X),
        show -s + 1 = 1 - s by ring, show (1:ℝ) - s = -(s - 1) by ring]
      rw [div_neg, neg_div, neg_neg]
    rw [← hval, ← integral_const_mul]
    apply setIntegral_mono_on hintAbsIoiX (hrpow_int.const_mul (ε / 2)) measurableSet_Ioi
    intro x hx
    have hxpos : (0:ℝ) < x := by simp only [Set.mem_Ioi] at hx; linarith
    have hnn : 0 ≤ x ^ (-s) := Real.rpow_nonneg hxpos.le _
    have hb : |E₂Λ x| ≤ ε / 2 := hXge x (by simp only [Set.mem_Ioi] at hx; linarith)
    gcongr
  have hXpow : X ^ (1 - s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hbound : (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B + ε / 2 := by
    rw [hsplit, mul_add]
    have ht2 : (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ ε / 2 := by
      calc (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s)
          ≤ (s - 1) * ((ε / 2) * (X ^ (1 - s) / (s - 1))) :=
            mul_le_mul_of_nonneg_left hp2 hsm1.le
        _ = (ε / 2) * X ^ (1 - s) := by
              have hne : s - 1 ≠ 0 := by linarith
              field_simp
        _ ≤ (ε / 2) * 1 := by gcongr
        _ = ε / 2 := mul_one _
    have ht1 : (s - 1) * ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B :=
      mul_le_mul_of_nonneg_left hp1 hsm1.le
    linarith
  have habs_le : |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := by
    rw [abs_mul, abs_of_pos hsm1]
    gcongr
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [Set.mem_Ioi] at hx
    change ‖E₂Λ x * x ^ (-s)‖ = |E₂Λ x| * x ^ (-s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rw [Real.dist_eq, sub_zero]
  have hfin : (s - 1) * B + ε / 2 < ε := by
    have hlt : s - 1 < ε / 2 / (B + 1) := lt_of_lt_of_le hs1 (min_le_right _ _)
    have hBp : 0 < B + 1 := by linarith
    have h1 : (s - 1) * B ≤ (s - 1) * (B + 1) := by nlinarith
    have h2 : (s - 1) * (B + 1) < (ε / 2 / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hlt hBp
    have h3 : (ε / 2 / (B + 1)) * (B + 1) = ε / 2 := by field_simp
    linarith
  calc |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := habs_le
    _ ≤ (s - 1) * B + ε / 2 := hbound
    _ < ε := hfin
end
theorem deriv_gamma_add_γ_eq_zero: deriv Gamma 1 + γ = 0 := by
  have key : ∀ s : ℝ, 1 < s →
      (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s) = deriv Gamma 1 + γ := by
    intro s hs
    have h := log_zeta_eq s hs
    linarith
  have hconst : Filter.Tendsto
      (fun s : ℝ => (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (deriv Gamma 1 + γ)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (key s hs).symm
  have hlim := log_zeta_limit.sub sub_one_mul_integral_E₂Λ_tendsto
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hconst hlim
theorem γ.eq_eulerMascheroni: γ = eulerMascheroniConstant := by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv, deriv_gamma_add_γ_eq_zero]
noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
theorem M.le: M ≤ (log 4 + 4) / log 2 + 1 - log (log 2) := calc
    _ ≤ (∫ t in Set.Ioi 2, (log 4 + 4) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.le (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]
noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
theorem sum_prime_div_eq (x: ℝ): ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p = log (log x) + M + E₂p x := by
    ring
theorem E₂p.eq {x: ℝ} (hx: 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [sum_log_prime_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter, sum_log_prime_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl)) (integrable_E₁p_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁p_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)
theorem E₂p.abs_le {x: ℝ} (hx: 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2 - E₁) hx)
            (integrable_E₁p_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁p_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind
theorem E₂p.bound: E₂p =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6 + E₁, 2
    intro x hx
    convert E₂p.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]
theorem E₂p.bound' : E₂p =o[atTop] (fun _ ↦ (1:ℝ)) := E₂p.bound.trans_isLittleO inv_log_eq_o_one
theorem sum_prime_div_eq_log_log: ∃ C, ∀ x, 2 ≤ x →
    |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ) / p - log (log x)| ≤ C := by
    use |M| + (log 4 + 6 + E₁) / log 2
    intro x hx
    rw [sum_prime_div_eq]
    calc
      _ = |M + E₂p x| := by ring_nf
      _ ≤ |M| + (log 4 + 6 + E₁) / log x := by grw [abs_add_le, E₂p.abs_le hx]
      _ ≤ _ := by
        gcongr
        have : 0 < log 4 := by apply log_pos; norm_num
        linarith [E₁.nonneg]
lemma HasSum_log_one_sub_one_div_prime {p: ℕ} (hp: p.Prime) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) / (( n + 1) * p ^ (n + 1))) (log (1 - 1 / p)) := by
  convert! Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / p) _|>.neg using 1
  · ext
    rw [div_pow, one_pow, div_div]
    ring
  · ring
  · simp only [one_div, abs_inv, Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)
lemma E₂Λ_sub_E₂p_tendsto :
    Tendsto (E₂Λ - E₂p) atTop (nhds 0) := by
  exact isLittleO_one_iff ℝ|>.mp <| E₂Λ.bound'.sub E₂p.bound'
noncomputable abbrev M_eq_f (n : ℕ) :=
    if ¬n.Prime then Λ n /(n * log n) else 0
lemma E₂Λ_sub_E₂p_eq (x: ℝ) :
    E₂Λ x - E₂p x = ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n - (γ - M) := by
  calc
  _ = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (n * log n) - ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p - (γ - M) := by ring
  _ = _ := by
    rw [sum_filter, ← sum_sub_distrib]
    congr
    ext n
    split_ifs with hn
    · rw [vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · ring
lemma M_eq_f.sum_tendsto :
    Tendsto (fun (x : ℝ) ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n) atTop (nhds (γ - M)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  convert E₂Λ_sub_E₂p_tendsto using 1
  ext
  rw [← E₂Λ_sub_E₂p_eq]
  simp
lemma M_eq_f.sum_tendsto' :
    Tendsto (fun (N : ℕ) ↦ ∑ n ∈ range N, M_eq_f n) atTop (nhds (γ - M)) := by
  have : Tendsto (fun (N : ℕ) ↦ (∑ n ∈ Ioc 0 ⌊(N : ℝ)⌋₊, M_eq_f n)) atTop (nhds (γ - M)) := M_eq_f.sum_tendsto.comp tendsto_natCast_atTop_atTop
  simp_rw [Nat.floor_natCast] at this
  apply (this.comp (tendsto_sub_atTop_nat 1)).congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  rw [Nat.range_eq_Icc_zero_sub_one, ← add_sum_Ioc_eq_sum_Icc] <;> grind
lemma M_eq_f.HasSum :
    HasSum M_eq_f (γ - M) := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) _|>.mpr M_eq_f.sum_tendsto'
  unfold M_eq_f
  split_ifs with hn
  · rfl
  · exact div_nonneg vonMangoldt_nonneg (by positivity)
lemma M_eq_f.sum_primes :
    ∑' (p : Nat.Primes), M_eq_f p = 0 := by
  convert! tsum_zero with p
  grind
lemma tsum_primes_eq_tsum_ite (f: ℕ → ℝ) :
    ∑' (n : Nat.Primes), f n = ∑' (n : ℕ), if n.Prime then f n else 0 := by
  convert! tsum_subtype (setOf Nat.Prime) f using 2
  ext
  simp [Set.indicator]
  congr
lemma tsum_M_eq_f_eq_tsum :
    -∑' (n : ℕ), M_eq_f n = ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers M_eq_f.HasSum.summable
    (fun n hn ↦ (by simp_all [vonMangoldt_ne_zero_iff])), M_eq_f.sum_primes, zero_add,
    tsum_primes_eq_tsum_ite (fun p ↦ ∑' (k : ℕ), M_eq_f (p ^ (k + 2))), ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · rw [← HasSum_log_one_sub_one_div_prime hn|>.tsum_eq, HasSum_log_one_sub_one_div_prime hn|>.summable.tsum_eq_zero_add]
    simp only [ite_not, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_ofNat, CharP.cast_eq_zero,
      zero_add, pow_one, one_mul, Nat.cast_one, one_div]
    trans -∑' (k : ℕ), (1 : ℝ) / ((k + 2) * n ^ (k + 2))
    · congr
      ext k
      have : ¬(Nat.Prime (n ^ (k + 2))) := by exact Nat.Prime.not_prime_pow (by grind)
      simp only [this, ↓reduceIte, one_div, mul_inv_rev]
      rw [vonMangoldt_apply_pow (by grind), vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · rw [← tsum_neg]
      ring_nf
      congr
      ext
      ring_nf
  · ring
theorem M.eq: M = γ + ∑' p: ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [← tsum_M_eq_f_eq_tsum, M_eq_f.HasSum.tsum_eq]
  ring
noncomputable def E₃ (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, log (1 - (1:ℝ) / p) + log (log x) + eulerMascheroniConstant
theorem prod_one_minus_div_prime_eq {x: ℝ} (hx: 1 < x) :
    ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1 : ℝ) / p) =
      exp (-eulerMascheroniConstant) * exp (E₃ x) / log x := by
  have hlog : 0 < log x := log_pos hx
  have hpos : ∀ {p : ℕ}, p.Prime → (0 : ℝ) < 1 - 1 / p := fun {p} hp ↦ by
    have : (2 : ℝ) ≤ p := mod_cast hp.two_le
    grind [one_div_le_one_div_of_le two_pos this]
  rw [E₃, exp_add, exp_add, exp_sum, exp_log hlog, exp_neg,
    prod_congr rfl fun p hp ↦ exp_log (hpos (mem_filter.mp hp).2)]
  field_simp
noncomputable abbrev M_eq_summand (p : ℕ) := if p.Prime then log (1 - 1 / p) + 1 / p else 0
lemma M_eq_summand_bound (n: ℕ) :
    |M_eq_summand n| ≤ 2 / n ^ 2 := by
  unfold M_eq_summand
  split_ifs with h
  · trans 1 / n ^ 2 / (1 - 1 / n)
    · convert abs_log_sub_add_sum_range_le (x := 1 / n) _ 1 using 1
      · rw [add_comm]
        simp
      · rw [abs_of_nonneg (by simp)]
        ring
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast h.one_lt)
    rw [(by ring : (2 : ℝ) / n ^ 2 = 1 / n ^ 2 / (1 / 2))]
    gcongr
    suffices (1 : ℝ) / n ≤ 1 / 2 by linarith
    gcongr
    exact_mod_cast h.two_le
  · rw [abs_zero]
    positivity
lemma M_eq_summable: Summable M_eq_summand := by
  apply Summable.of_abs
  exact Summable.of_nonneg_of_le (by simp) M_eq_summand_bound (Summable.const_div (by simp) _)
lemma tsum_M_eq_summand_eq :
    ∑' (n : ℕ), M_eq_summand n = M - γ := by
  rw [M.eq]
  grind
lemma sum_one_div_sq_le {N: ℝ} (hN: 1 ≤ N) :
    ∑' (n : ℕ), (1 : ℝ) / (n + N) ^ 2 ≤ 2 / N := by
  grw [AntitoneOn.tsum_le_integral (f := (fun t ↦ 1 / (t + N) ^ 2))]
  · have hd : ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ -1 / (t + N)) (1 / (x + N) ^ 2) x := by
      intro t ht
      convert! HasDerivAt.fun_div (d' := (1 : ℝ)) (hasDerivAt_const ..) _ _ using 1
      · ring
      · simpa using hasDerivAt_id' t
      · simp at ht
        linarith
    have lim : Tendsto (fun t ↦ -1 / (t + N)) atTop (nhds 0) := by
      exact (tendsto_atTop_add_const_right atTop N tendsto_id).const_div_atTop _
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ ↦ (by positivity)) lim]
    ring_nf
    rw [mul_two]
    gcongr
    field_simp
    exact hN
  · unfold AntitoneOn
    intro a ha b hb h
    beta_reduce
    simp at ha hb
    gcongr
  · convert! integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1) (by linarith : -N < 0) using 2
    simp
  · exact fun _ _ ↦ (by positivity)
lemma sum_M_eq_summand_le {N: ℕ} (hN: 0 < N) :
    |∑ n ∈ range N, M_eq_summand n - (M - γ)| ≤ 4 / N := by
  rw [← tsum_M_eq_summand_eq, ← M_eq_summable.sum_add_tsum_nat_add N]
  simp only [sub_add_cancel_left, abs_neg]
  rw [← norm_eq_abs]
  have summable := summable_nat_add_iff N|>.mpr M_eq_summable.norm
  apply norm_tsum_le_tsum_norm summable|>.trans
  apply Summable.tsum_le_tsum (fun _ ↦ M_eq_summand_bound _) summable _|>.trans
  · conv => lhs; arg 1; ext; rw [← mul_one_div]
    rw [tsum_mul_left]
    push_cast
    grw [sum_one_div_sq_le (mod_cast hN)]
    ring_nf
    rfl
  · exact (summable_nat_add_iff N|>.mpr (summable_one_div_nat_pow.mpr one_lt_two))|>.const_div _
lemma sum_M_eq_summand_le' {x: ℝ} (hx: 2 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_summand n - (M - γ)| ≤ 4 / x := by
  have := sum_M_eq_summand_le (by grind : 0 < ⌊x⌋₊ + 1)
  rw [Nat.range_eq_Icc_zero_sub_one _ (by grind), ← add_sum_Ioc_eq_sum_Icc (by grind),
    (by simp : M_eq_summand 0 = 0), zero_add] at this
  simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one] at this
  grw [this]
  gcongr
  exact Nat.lt_floor_add_one _|>.le
theorem E₃.abs_le: ∃ C, ∀ x, 2 ≤ x → |E₃ x| ≤ C / log x := by
  unfold E₃
  refine ⟨4 + (log 4 + 6 + E₁), fun x hx ↦ ?_⟩
  calc
  _ = |(∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_summand n - (M - γ)) - E₂p x| := by
    unfold E₂p
    have (n : ℕ) : M_eq_summand n = (if n.Prime then log (1 - 1 / n) else 0) + (if n.Prime then (1 : ℝ) / n else 0) := by
      unfold M_eq_summand
      split_ifs
      · rfl
      · ring
    simp_rw [this]
    rw [sum_filter, sum_filter, sum_add_distrib, γ.eq_eulerMascheroni]
    ring_nf
  _ ≤ _ := by
    grw [abs_sub, E₂p.abs_le hx, sum_M_eq_summand_le' hx]
    have : 4 / x ≤ 4 / log x := by
      gcongr
      · exact log_pos (by linarith)
      · exact log_le_self (by linarith)
    grw [this]
    rw [← add_div]
theorem E₃.bound: E₃ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [isBigO_iff, norm_eq_abs, eventually_atTop]
    obtain ⟨ C, hC ⟩ := E₃.abs_le
    use C, 2
    convert hC using 3 with x hx
    have : 0 < log x := by apply log_pos; linarith
    have : 0 < 1 / log x := by positivity
    grind [abs_of_pos this]
end Mertens
end

section
namespace Erdos408
open Finset Real
private lemma sum_primesIoc_eq (f: ℕ → ℝ) {y z: ℝ} (hyz: y ≤ z) :
    ∑ p ∈ primesIoc y z, f p =
      ∑ p ∈ Ioc 0 ⌊z⌋₊ with p.Prime, f p - ∑ p ∈ Ioc 0 ⌊y⌋₊ with p.Prime, f p := by
  have h := sum_Ioc_consecutive (fun p ↦ if p.Prime then f p else 0) (Nat.zero_le ⌊y⌋₊)
    (Nat.floor_le_floor hyz)
  simp only [primesIoc, sum_filter] at *
  linarith
private lemma primesIoc_one (x: ℝ): primesIoc 1 x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  simp only [primesIoc, Nat.floor_one, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨-, h⟩, hp⟩
    exact ⟨⟨hp.pos, h⟩, hp⟩
  · rintro ⟨⟨-, h⟩, hp⟩
    exact ⟨⟨hp.one_lt, h⟩, hp⟩
theorem mertens_first: ∃ E: ℝ, 0 ≤ E ∧ ∀ y z: ℝ, 1 ≤ y → y ≤ z →
    |∑ p ∈ primesIoc y z, Real.log p / p - Real.log (z / y)| ≤ E := by
  obtain ⟨c, hc, hE⟩ := Mertens.E₁p.bounded
  refine ⟨2 * c, by linarith, fun y z hy hyz ↦ ?_⟩
  rw [sum_primesIoc_eq _ hyz, Mertens.sum_log_prime_div_eq, Mertens.sum_log_prime_div_eq,
    log_div (by linarith) (by linarith)]
  have hy' := hE y hy
  have hz' := hE z (by linarith)
  rw [abs_le] at *
  constructor <;> linarith
theorem mertens_second: ∃ E: ℝ, 0 ≤ E ∧ ∀ y z: ℝ, 2 ≤ y → y ≤ z →
    |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤
      E / Real.log y := by
  have hK : 0 ≤ Real.log 4 + 6 + Mertens.E₁ := by
    have := Mertens.E₁.nonneg
    have : 0 ≤ Real.log 4 := log_nonneg (by norm_num)
    linarith
  refine ⟨2 * (Real.log 4 + 6 + Mertens.E₁), by linarith, fun y z hy hyz ↦ ?_⟩
  have hly : 0 < Real.log y := log_pos (by linarith)
  have hlyz : Real.log y ≤ Real.log z := log_le_log (by linarith) hyz
  rw [sum_primesIoc_eq _ hyz, Mertens.sum_prime_div_eq, Mertens.sum_prime_div_eq,
    log_div (by linarith) hly.ne']
  have hy' := Mertens.E₂p.abs_le hy
  have hz' := (Mertens.E₂p.abs_le (hy.trans hyz)).trans
    (div_le_div_of_nonneg_left hK hly hlyz)
  rw [mul_div_assoc, two_mul]
  calc _ = |Mertens.E₂p z - Mertens.E₂p y| := by ring_nf
    _ ≤ |Mertens.E₂p z| + |Mertens.E₂p y| := abs_sub _ _
    _ ≤ _ := add_le_add hz' hy'
theorem card_primesIoc_le: ∃ K: ℝ, 0 ≤ K ∧ ∀ x: ℝ, 2 ≤ x →
    ((primesIoc 1 x).card : ℝ) ≤ K * x / Real.log x := by
  have h4 : 0 ≤ Real.log 4 := log_nonneg (by norm_num)
  refine ⟨2 * Real.log 4 + 2, by linarith, fun x hx ↦ ?_⟩
  have hlx : 0 < Real.log x := log_pos (by linarith)
  have hcard : (primesIoc 1 x).card = Nat.primeCounting ⌊x⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting, primesIoc_one]
    congr 1
    ext p
    simp only [mem_filter, mem_Ioc, Nat.primesLE, Nat.primesBelow, mem_range]
    constructor
    · rintro ⟨⟨-, h⟩, hp⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨h, hp⟩
      exact ⟨⟨hp.pos, by omega⟩, hp⟩
  have hpi := Chebyshev.pi_le_log4_mul_div (x := x) (by linarith)
  rw [log_sqrt (by linarith)] at hpi
  have hsx : 0 < √x := sqrt_pos.mpr (by linarith)
  have hlog : Real.log x ≤ 2 * √x := by
    have h := log_le_sub_one_of_pos hsx
    rw [log_sqrt (by linarith)] at h
    linarith
  have hsqrt : √x ≤ 2 * x / Real.log x := by
    rw [le_div_iff₀ hlx]
    have := mul_self_sqrt (show 0 ≤ x by linarith)
    nlinarith
  rw [hcard]
  calc (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ Real.log 4 * x / (Real.log x / 2) + √x := hpi
    _ ≤ Real.log 4 * x / (Real.log x / 2) + 2 * x / Real.log x := by gcongr
    _ = _ := by field_simp
theorem sum_log_primesIoc_le {x: ℝ} (hx: 0 ≤ x) :
    ∑ p ∈ primesIoc 1 x, Real.log p ≤ Real.log 4 * x := by
  rw [primesIoc_one]
  exact Chebyshev.theta_le_log4_mul_x hx
theorem dyadicPrimes_card_pos {x: ℝ} (hx: 1 ≤ x): 0 < (dyadicPrimes x).card := by
  have hn : ⌊x⌋₊ ≠ 0 := (Nat.floor_pos.mpr hx).ne'
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊ hn
  have h2 : 2 * ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le (show 0 ≤ x by linarith)]
  exact card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlt, hle.trans h2⟩, hp⟩⟩
end Erdos408
end

section
namespace Erdos408
open Finset Filter Real
lemma mem_primesIcc {a b: ℝ} {q: ℕ}: q ∈ primesIcc a b ↔ q.Prime ∧ a ≤ q ∧ (q: ℝ) ≤ b := by
  simp only [primesIcc, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨ha, hb⟩, hq⟩
    exact ⟨hq, Nat.ceil_le.1 ha, (Nat.le_floor_iff' hq.ne_zero).1 hb⟩
  · rintro ⟨hq, ha, hb⟩
    exact ⟨⟨Nat.ceil_le.2 ha, (Nat.le_floor_iff' hq.ne_zero).2 hb⟩, hq⟩
lemma mem_dyadicGroup {y: ℝ} {q: ℕ} :
    q ∈ dyadicGroup y ↔ q.Prime ∧ Real.exp y ≤ q ∧ (q : ℝ) < Real.exp (2 * y) := by
  rw [dyadicGroup, mem_primesIcc, Nat.cast_le,
    Nat.le_sub_one_iff_lt (Nat.ceil_pos.2 (exp_pos _)), Nat.lt_ceil]
lemma band_eq_primesIcc (x a: ℝ) :
    band x a = primesIcc (Real.exp (Real.log x ^ a)) (Real.exp (2 * Real.log x ^ a)) :=
  rfl
lemma exists_of_mem_doublingGroups {x a b: ℝ} {g: Finset ℕ} (hg: g ∈ doublingGroups x a b) :
    ∃ i : ℕ, g = dyadicGroup (2 ^ i * Real.log x ^ a) ∧
      2 * (2 ^ i * Real.log x ^ a) ≤ Real.log x ^ b := by
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hg
  refine ⟨i, rfl, ?_⟩
  have := (mem_filter.1 hi).2
  rw [pow_succ] at this
  linarith
lemma card_doublingGroups_le {x: ℝ} (hx: 1 ≤ Real.log x) {a b: ℝ} (hab: a ≤ b) :
    ((doublingGroups x a b).card : ℝ) ≤ (b - a) * logLog x / Real.log 2 := by
  have hlog : Real.logb 2 (Real.log x ^ (b - a)) = (b - a) * logLog x / Real.log 2 := by
    rw [Real.logb, Real.log_rpow (by linarith), logLog]
  have hnn : 0 ≤ Real.logb 2 (Real.log x ^ (b - a)) :=
    Real.logb_nonneg (by norm_num) (Real.one_le_rpow hx (by linarith))
  calc ((doublingGroups x a b).card : ℝ)
      ≤ (⌊Real.logb 2 (Real.log x ^ (b - a))⌋₊ : ℝ) := by
        exact_mod_cast card_image_le.trans ((card_filter_le _ _).trans (card_range _).le)
    _ ≤ _ := hlog ▸ Nat.floor_le hnn
lemma disjoint_dyadicGroup {y y' : ℝ} (h: 2 * y ≤ y') :
    Disjoint (dyadicGroup y) (dyadicGroup y') := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  have h1 := (mem_dyadicGroup.1 hq).2.2
  have h2 := (mem_dyadicGroup.1 hq').2.1
  have := exp_le_exp.2 h
  linarith
private lemma exp_sub_one_ge {y: ℝ} (hy: 2 ≤ Real.exp y) :
    Real.exp (y - 1) ≤ Real.exp y - 1 := by
  rw [exp_sub]
  have he : 2 ≤ Real.exp 1 := by linarith [exp_one_gt_d9]
  rw [div_le_iff₀ (exp_pos 1)]
  nlinarith
lemma harmonicMass_dyadicGroup: ∃ Y₀: ℝ, ∀ y: ℝ, Y₀ ≤ y →
    1 / 2 ≤ harmonicMass (dyadicGroup y) ∧ harmonicMass (dyadicGroup y) ≤ 3 := by
  obtain ⟨E, hE, hM⟩ := mertens_second
  refine ⟨6 * (E + 2) + 4, fun y hy => ?_⟩
  have hy4 : 4 ≤ y := by linarith
  have hey : 2 ≤ Real.exp y - 1 := by
    have := add_one_le_exp y
    linarith
  have he2y : Real.exp y ≤ Real.exp (2 * y) - 1 := by
    have h := exp_add y y
    rw [show y + y = 2 * y by ring] at h
    have := add_one_le_exp y
    nlinarith
  have hlog1 : y - 1 ≤ Real.log (Real.exp y - 1) := by
    rw [← log_exp (y - 1)]
    exact log_le_log (exp_pos _) (exp_sub_one_ge (by linarith))
  have hlog2 : 2 * y - 1 ≤ Real.log (Real.exp (2 * y) - 1) := by
    rw [← log_exp (2 * y - 1)]
    exact log_le_log (exp_pos _) (exp_sub_one_ge (by linarith))
  constructor
  ·
    have hsub : primesIoc (Real.exp y) (Real.exp (2 * y) - 1) ⊆ dyadicGroup y := by
      intro q hq
      obtain ⟨hp, h1, h2⟩ := mem_primesIoc.1 hq
      exact mem_dyadicGroup.2 ⟨hp, h1.le, by linarith⟩
    have hS := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (1 : ℝ) / q) hsub
      fun q _ _ => by positivity
    have hm := (abs_le.1 (hM (Real.exp y) (Real.exp (2 * y) - 1) (by linarith) he2y)).1
    rw [log_exp] at hm
    have hl : Real.log 2 - 1 / y ≤ Real.log (Real.log (Real.exp (2 * y) - 1) / y) := by
      have h1 : 2 - 1 / y ≤ Real.log (Real.exp (2 * y) - 1) / y := by
        rw [le_div_iff₀ (by linarith)]
        field_simp
        linarith
      have h2 : Real.log (2 - 1 / y) ≤ Real.log (Real.log (Real.exp (2 * y) - 1) / y) :=
        log_le_log (by
          have : 1 / y ≤ 1 / 4 := by gcongr
          linarith) h1
      have h3 : Real.log 2 - 1 / y ≤ Real.log (2 - 1 / y) := by
        have h4 : 2 - 1 / y = 2 * (1 - 1 / (2 * y)) := by field_simp
        have h5 : 0 < 1 - 1 / (2 * y) := by
          have : 1 / (2 * y) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          linarith
        rw [h4, log_mul (by norm_num) h5.ne']
        have h6 := one_sub_inv_le_log_of_pos h5
        have h7 : -(1 / y) ≤ 1 - (1 - 1 / (2 * y))⁻¹ := by
          have h8 : (1 - 1 / (2 * y))⁻¹ = 1 + 1 / (2 * y - 1) := by
            have : 2 * y - 1 ≠ 0 := by linarith
            field_simp
            ring
          rw [h8]
          have : 1 / (2 * y - 1) ≤ 1 / y :=
            one_div_le_one_div_of_le (by linarith) (by linarith)
          linarith
        linarith
      linarith
    have hE' : E / y ≤ (E + 1) / y := by gcongr; linarith
    have hEy : (E + 1) / y + 1 / y ≤ 1 / 6 := by
      rw [← add_div, div_le_iff₀ (by linarith)]
      linarith
    have := log_two_gt_d9
    unfold harmonicMass
    linarith
  ·
    have hsub : dyadicGroup y ⊆ primesIoc (Real.exp y - 1) (Real.exp (2 * y)) := by
      intro q hq
      obtain ⟨hp, h1, h2⟩ := mem_dyadicGroup.1 hq
      exact mem_primesIoc.2 ⟨hp, by linarith, h2.le⟩
    have hS := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (1 : ℝ) / q) hsub
      fun q _ _ => by positivity
    have hexp : Real.exp y - 1 ≤ Real.exp (2 * y) := by
      have := exp_le_exp.2 (show y ≤ 2 * y by linarith)
      linarith
    have hm := (abs_le.1 (hM (Real.exp y - 1) (Real.exp (2 * y)) hey hexp)).2
    rw [log_exp] at hm
    have hl0 : 0 < Real.log (Real.exp y - 1) := by linarith
    have hl : Real.log (2 * y / Real.log (Real.exp y - 1)) ≤ 2 := by
      calc _ ≤ 2 * y / Real.log (Real.exp y - 1) - 1 := log_le_sub_one_of_pos (by positivity)
        _ ≤ 2 * y / (y - 1) - 1 := by gcongr; linarith
        _ ≤ 2 := by
          rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
          linarith
    have hE' : E / Real.log (Real.exp y - 1) ≤ 1 := by
      rw [div_le_one hl0]
      linarith
    unfold harmonicMass
    linarith
lemma exists_scale_of_mem_doublingGroups {x a b: ℝ} (hx: 1 ≤ Real.log x) {g: Finset ℕ}
    (hg : g ∈ doublingGroups x a b) :
    ∃ y : ℝ, g = dyadicGroup y ∧ Real.log x ^ a ≤ y ∧ 2 * y ≤ Real.log x ^ b := by
  obtain ⟨i, rfl, hi⟩ := exists_of_mem_doublingGroups hg
  refine ⟨_, rfl, ?_, hi⟩
  have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have : 0 < Real.log x ^ a := rpow_pos_of_pos (by linarith) a
  nlinarith
lemma disjoint_of_mem_doublingGroups {x a b: ℝ} (hx: 1 ≤ Real.log x) {g g' : Finset ℕ}
    (hg : g ∈ doublingGroups x a b) (hg' : g' ∈ doublingGroups x a b) (hne : g ≠ g') :
    Disjoint g g' := by
  obtain ⟨i, rfl, -⟩ := exists_of_mem_doublingGroups hg
  obtain ⟨i', rfl, -⟩ := exists_of_mem_doublingGroups hg'
  have hL : 0 < Real.log x ^ a := rpow_pos_of_pos (by linarith) a
  have key : ∀ i i' : ℕ, i < i' → 2 * (2 ^ i * Real.log x ^ a) ≤ 2 ^ i' * Real.log x ^ a := by
    intro i i' h
    rw [← mul_assoc, ← pow_succ']
    gcongr
    · norm_num
    · exact h
  rcases lt_trichotomy i i' with h | rfl | h
  · exact disjoint_dyadicGroup (key i i' h)
  · exact absurd rfl hne
  · exact (disjoint_dyadicGroup (key i' i h)).symm
lemma exists_scale_of_mem_smallGroups {x: ℝ} (hx: 1 ≤ Real.log x) {g: Finset ℕ}
    (hg : g ∈ smallGroups x) : ∃ y : ℝ, g = dyadicGroup y ∧
      Real.log x ^ (28 / 100 : ℝ) ≤ y ∧ 2 * y ≤ Real.log x ^ (35 / 100 : ℝ) :=
  exists_scale_of_mem_doublingGroups hx hg
lemma exists_scale_of_mem_bigGroups {x: ℝ} (hx: 1 ≤ Real.log x) {g: Finset ℕ}
    (hg : g ∈ bigGroups x) : ∃ y : ℝ, g = dyadicGroup y ∧
      Real.log x ^ (40 / 100 : ℝ) ≤ y ∧ 2 * y ≤ Real.log x ^ (45 / 100 : ℝ) :=
  exists_scale_of_mem_doublingGroups hx hg
lemma exists_scale_of_mem_candidateGroups {x: ℝ} (hx: 1 ≤ Real.log x) {g: Finset ℕ}
    (hg : g ∈ candidateGroups x) : ∃ y : ℝ, g = dyadicGroup y ∧
      Real.log x ^ (28 / 100 : ℝ) ≤ y ∧ 2 * y ≤ Real.log x ^ (45 / 100 : ℝ) := by
  rcases mem_union.1 hg with hg | hg
  · obtain ⟨y, rfl, h1, h2⟩ := exists_scale_of_mem_smallGroups hx hg
    exact ⟨y, rfl, h1, h2.trans (rpow_le_rpow_of_exponent_le hx (by norm_num))⟩
  · obtain ⟨y, rfl, h1, h2⟩ := exists_scale_of_mem_bigGroups hx hg
    exact ⟨y, rfl, (rpow_le_rpow_of_exponent_le hx (by norm_num)).trans h1, h2⟩
lemma disjoint_of_mem_small_of_mem_big {x: ℝ} (hx: 1 ≤ Real.log x) {g g' : Finset ℕ}
    (hg : g ∈ smallGroups x) (hg' : g' ∈ bigGroups x) : Disjoint g g' := by
  obtain ⟨y, rfl, -, h⟩ := exists_scale_of_mem_smallGroups hx hg
  obtain ⟨y', rfl, h', -⟩ := exists_scale_of_mem_bigGroups hx hg'
  exact disjoint_dyadicGroup (h.trans ((rpow_le_rpow_of_exponent_le hx (by norm_num)).trans h'))
lemma pairwiseDisjoint_candidateGroups {x: ℝ} (hx: 1 ≤ Real.log x) :
    (candidateGroups x : Set (Finset ℕ)).PairwiseDisjoint id := by
  intro g hg g' hg' hne
  rcases mem_union.1 hg with hg | hg <;> rcases mem_union.1 hg' with hg' | hg'
  · exact disjoint_of_mem_doublingGroups hx hg hg' hne
  · exact disjoint_of_mem_small_of_mem_big hx hg hg'
  · exact (disjoint_of_mem_small_of_mem_big hx hg' hg).symm
  · exact disjoint_of_mem_doublingGroups hx hg hg' hne
lemma exists_eq_primesIcc_of_mem_bigGroups {x: ℝ} {g: Finset ℕ} (hg: g ∈ bigGroups x) :
    ∃ y z : ℝ, g = primesIcc y z := by
  obtain ⟨i, rfl, -⟩ := exists_of_mem_doublingGroups hg
  exact ⟨_, _, rfl⟩
lemma eventually_candidateGroups: ∀ᶠ x: ℝ in atTop,
    (∀ g ∈ candidateGroups x, 1 / 2 ≤ harmonicMass g ∧ harmonicMass g ≤ 3) ∧
    Disjoint (smallGroups x) (bigGroups x) ∧
    (∀ g ∈ smallGroups x, g ⊆ primesIcc (Real.exp (Real.log x ^ (0.27 : ℝ)))
      (Real.exp (Real.log x ^ (0.36 : ℝ)))) ∧
    (∀ g ∈ bigGroups x, g ⊆ primesIcc (Real.exp (Real.log x ^ (0.39 : ℝ)))
      (Real.exp (Real.log x ^ (0.46 : ℝ)))) ∧
    ((smallGroups x).card : ℝ) ≤ logLog x ∧ ((bigGroups x).card : ℝ) ≤ logLog x ∧
    ∀ p ∈ candidatePrimes x, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p := by
  obtain ⟨Y₀, hY₀⟩ := harmonicMass_dyadicGroup
  have hL : Tendsto (fun x : ℝ => Real.log x ^ (28 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_log_atTop
  filter_upwards [hL.eventually_ge_atTop Y₀, eventually_le_log 1] with x hY hx
  have hmass : ∀ g ∈ candidateGroups x, 1 / 2 ≤ harmonicMass g ∧ harmonicMass g ≤ 3 := by
    intro g hg
    obtain ⟨y, rfl, h1, -⟩ := exists_scale_of_mem_candidateGroups hx hg
    exact hY₀ y (hY.trans h1)
  have hcard : ∀ a b : ℝ, a ≤ b → b - a ≤ 1 / 2 →
      ((doublingGroups x a b).card : ℝ) ≤ logLog x := by
    intro a b hab hba
    have hT : 0 ≤ logLog x := Real.log_nonneg hx
    refine (card_doublingGroups_le hx hab).trans ?_
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    have := log_two_gt_d9
    nlinarith
  refine ⟨hmass, ?_, ?_, ?_, hcard _ _ (by norm_num) (by norm_num),
    hcard _ _ (by norm_num) (by norm_num), ?_⟩
  · rw [Finset.disjoint_left]
    intro g hg hg'
    have h := disjoint_of_mem_small_of_mem_big hx hg hg'
    rw [disjoint_self, bot_eq_empty] at h
    have := (hmass g (mem_union_left _ hg)).1
    simp [h, harmonicMass] at this
    linarith
  · intro g hg q hq
    obtain ⟨y, rfl, h1, h2⟩ := exists_scale_of_mem_smallGroups hx hg
    obtain ⟨hp, h3, h4⟩ := mem_dyadicGroup.1 hq
    refine mem_primesIcc.2 ⟨hp, le_trans (exp_le_exp.2 ?_) h3, le_trans h4.le (exp_le_exp.2 ?_)⟩
    · exact (rpow_le_rpow_of_exponent_le hx (by norm_num)).trans h1
    · exact h2.trans (rpow_le_rpow_of_exponent_le hx (by norm_num))
  · intro g hg q hq
    obtain ⟨y, rfl, h1, h2⟩ := exists_scale_of_mem_bigGroups hx hg
    obtain ⟨hp, h3, h4⟩ := mem_dyadicGroup.1 hq
    refine mem_primesIcc.2 ⟨hp, le_trans (exp_le_exp.2 ?_) h3, le_trans h4.le (exp_le_exp.2 ?_)⟩
    · exact (rpow_le_rpow_of_exponent_le hx (by norm_num)).trans h1
    · exact h2.trans (rpow_le_rpow_of_exponent_le hx (by norm_num))
  · intro p hp
    obtain ⟨g, hg, hpg⟩ := mem_biUnion.1 hp
    obtain ⟨y, rfl, h1, -⟩ := exists_scale_of_mem_candidateGroups hx hg
    exact (exp_le_exp.2 h1).trans (mem_dyadicGroup.1 hpg).2.1
def GroupFacts (x: ℝ): Prop :=
  (∀ g ∈ candidateGroups x, 1 / 2 ≤ harmonicMass g ∧ harmonicMass g ≤ 3) ∧
    Disjoint (smallGroups x) (bigGroups x) ∧
    (∀ g ∈ smallGroups x, g ⊆ primesIcc (Real.exp (Real.log x ^ (0.27 : ℝ)))
      (Real.exp (Real.log x ^ (0.36 : ℝ)))) ∧
    (∀ g ∈ bigGroups x, g ⊆ primesIcc (Real.exp (Real.log x ^ (0.39 : ℝ)))
      (Real.exp (Real.log x ^ (0.46 : ℝ)))) ∧
    ((smallGroups x).card : ℝ) ≤ logLog x ∧ ((bigGroups x).card : ℝ) ≤ logLog x ∧
    ∀ p ∈ candidatePrimes x, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p
lemma sum_one_div_candidatePrimes_le {x: ℝ} (hx: 1 ≤ Real.log x) (hg: GroupFacts x) :
    ∑ p ∈ candidatePrimes x, (1 : ℝ) / p ≤ 6 * logLog x := by
  obtain ⟨hmass, -, -, -, hcs, hcb, -⟩ := hg
  rw [candidatePrimes, show smallGroups x ∪ bigGroups x = candidateGroups x from rfl,
    sum_biUnion (pairwiseDisjoint_candidateGroups hx)]
  have hcard : ((candidateGroups x).card : ℝ) ≤ 2 * logLog x := by
    have := card_union_le (smallGroups x) (bigGroups x)
    have : ((candidateGroups x).card : ℝ) ≤ (smallGroups x).card + (bigGroups x).card := by
      exact_mod_cast this
    linarith
  calc ∑ g ∈ candidateGroups x, ∑ p ∈ id g, (1 : ℝ) / p
      ≤ ∑ _g ∈ candidateGroups x, (3 : ℝ) := sum_le_sum fun g hg => (hmass g hg).2
    _ = 3 * (candidateGroups x).card := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 6 * logLog x := by linarith
lemma disjoint_band {x a a' : ℝ} (hx: 1 ≤ Real.log x) (h: 1 ≤ (a' - a) * logLog x) :
    Disjoint (band x a) (band x a') := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  rw [band_eq_primesIcc, mem_primesIcc] at hq hq'
  have hL : 0 < Real.log x := by linarith
  have h2 : 2 < Real.log x ^ (a' - a) := by
    rw [rpow_def_of_pos hL, mul_comm]
    have := exp_one_gt_d9
    have := exp_le_exp.2 h
    rw [logLog] at this
    linarith
  have h3 : Real.log x ^ a' = Real.log x ^ a * Real.log x ^ (a' - a) := by
    rw [← rpow_add hL]
    ring_nf
  have h4 : 0 < Real.log x ^ a := rpow_pos_of_pos hL a
  have h5 : Real.exp (2 * Real.log x ^ a) < Real.exp (Real.log x ^ a') :=
    exp_lt_exp.2 (by rw [h3]; nlinarith)
  linarith [hq.2.2, hq'.2.1]
lemma eventually_harmonicMass_band: ∀ᶠ x: ℝ in atTop,
    ∀ a : ℝ, 11 / 100 ≤ a → 1 / 2 ≤ harmonicMass (band x a) := by
  obtain ⟨E, hE, hM⟩ := mertens_second
  have hL : Tendsto (fun x : ℝ => Real.log x ^ (11 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_log_atTop
  filter_upwards [hL.eventually_ge_atTop (6 * (E + 1)), eventually_le_log 1] with x hY hx a ha
  have hLa : 6 * (E + 1) ≤ Real.log x ^ a :=
    hY.trans (rpow_le_rpow_of_exponent_le hx ha)
  have hLa0 : 0 < Real.log x ^ a := by linarith
  have hsub : primesIoc (Real.exp (Real.log x ^ a)) (Real.exp (2 * Real.log x ^ a)) ⊆
      band x a := by
    intro q hq
    obtain ⟨hp, h1, h2⟩ := mem_primesIoc.1 hq
    exact band_eq_primesIcc x a ▸ mem_primesIcc.2 ⟨hp, h1.le, h2⟩
  have hS := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (1 : ℝ) / q) hsub
    fun q _ _ => by positivity
  have h2 : 2 ≤ Real.exp (Real.log x ^ a) := by
    have := add_one_le_exp (Real.log x ^ a)
    linarith
  have hm := (abs_le.1 (hM _ _ h2
    (exp_le_exp.2 (by linarith : Real.log x ^ a ≤ 2 * Real.log x ^ a)))).1
  rw [log_exp, log_exp, mul_div_assoc, div_self hLa0.ne', mul_one] at hm
  have hE' : E / Real.log x ^ a ≤ 1 / 6 := by
    rw [div_le_iff₀ hLa0]
    linarith
  have := log_two_gt_d9
  unfold harmonicMass
  linarith
private lemma natCeil_le_max_add_one (y: ℝ): (⌈y⌉₊ : ℝ) ≤ max y 0 + 1 :=
  (Nat.cast_le.2 (Nat.ceil_mono (le_max_left y 0))).trans
    (Nat.ceil_lt_add_one (le_max_right y 0)).le
lemma inertPerCluster_le {K: ℕ} (hK: 1 ≤ K) (CN: ℝ) {x: ℝ} (hs: 0 ≤ logLogLog x) :
    (inertPerCluster K CN x : ℝ) ≤ max CN 0 * logLogLog x / K + 1 := by
  refine (natCeil_le_max_add_one _).trans ?_
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  gcongr
  refine max_le ?_ (by positivity)
  gcongr
  exact le_max_left _ _
lemma eventually_inertBands {K: ℕ} (hK: 1 ≤ K) (CN: ℝ): ∀ᶠ x: ℝ in atTop,
    (∀ p ∈ range K ×ˢ range (inertPerCluster K CN x),
      11 / 100 ≤ inertExponent K x p.1 p.2 ∧ inertExponent K x p.1 p.2 ≤ 39 / 200) ∧
    (∀ p ∈ range K ×ˢ range (inertPerCluster K CN x),
      ∀ p' ∈ range K ×ˢ range (inertPerCluster K CN x), p ≠ p' →
        Disjoint (band x (inertExponent K x p.1 p.2)) (band x (inertExponent K x p'.1 p'.2))) ∧
    ((K * inertPerCluster K CN x : ℕ) : ℝ) ≤ K + max CN 0 * logLogLog x := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hε : 0 < min (1 / 200 : ℝ) (1 / (25 * K)) := lt_min (by norm_num) (by positivity)
  filter_upwards [eventually_mul_logLogLog_le (2 * max CN 0) hε,
    eventually_le_logLog (25 * K + Real.exp 1), eventually_le_log 1] with x hsT hT hx
  have he1 : 1 ≤ Real.exp 1 := one_le_exp zero_le_one
  have hT1 : 1 ≤ logLog x := by nlinarith
  have hT0 : 0 < logLog x := by linarith
  have hs : 0 ≤ logLogLog x := by
    rw [logLogLog]
    exact Real.log_nonneg hT1
  have hN := inertPerCluster_le hK CN hs
  set N := inertPerCluster K CN x
  have hoff : ∀ i < N, (i : ℝ) * (2 / logLog x) ≤ min (1 / 200 : ℝ) (1 / (25 * K)) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have h1 : (i : ℝ) ≤ max CN 0 * logLogLog x / K := by linarith
    have h2 : max CN 0 * logLogLog x / K ≤ max CN 0 * logLogLog x := by
      rw [div_le_iff₀ hK0]
      have : 0 ≤ max CN 0 * logLogLog x := mul_nonneg (le_max_right _ _) hs
      have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
      nlinarith
    rw [mul_div_assoc', div_le_iff₀ hT0]
    nlinarith
  have hcl : ∀ c < K, (c : ℝ) * (8 / 100 / K) ≤ 8 / 100 - 8 / 100 / K := by
    intro c hc
    have : (c : ℝ) + 1 ≤ K := by exact_mod_cast hc
    rw [show (8 / 100 : ℝ) - 8 / 100 / K = (K - 1) * (8 / 100 / K) by field_simp]
    gcongr
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, i⟩ hp
    simp only [mem_product, mem_range] at hp
    have h1 := hoff i hp.2
    have h2 := hcl c hp.1
    have h3 : min (1 / 200 : ℝ) (1 / (25 * K)) ≤ 1 / 200 := min_le_left _ _
    have h4 : 0 ≤ (c : ℝ) * (8 / 100 / K) := by positivity
    have h5 : 0 ≤ (i : ℝ) * (2 / logLog x) := by positivity
    have h6 : 0 ≤ 8 / 100 / (K : ℝ) := by positivity
    simp only [inertExponent]
    constructor <;> linarith
  ·
    have key : ∀ p ∈ range K ×ˢ range N, ∀ p' ∈ range K ×ˢ range N,
        p.1 < p'.1 ∨ (p.1 = p'.1 ∧ p.2 < p'.2) →
        1 ≤ (inertExponent K x p'.1 p'.2 - inertExponent K x p.1 p.2) * logLog x := by
      rintro ⟨c, i⟩ hp ⟨c', i'⟩ hp' h
      simp only [mem_product, mem_range] at hp hp'
      simp only [inertExponent]
      rcases h with h | ⟨rfl, h⟩
      · have h1 := hoff i hp.2
        have h2 : (c : ℝ) + 1 ≤ c' := by exact_mod_cast h
        have h3 : min (1 / 200 : ℝ) (1 / (25 * K)) ≤ 1 / (25 * K) := min_le_right _ _
        have h4 : 0 ≤ (i' : ℝ) * (2 / logLog x) := by positivity
        have h5 : (c' : ℝ) * (8 / 100 / K) - c * (8 / 100 / K) ≥ 8 / 100 / K := by
          rw [← sub_mul]
          have : (1 : ℝ) ≤ c' - c := by linarith
          have : 0 ≤ 8 / 100 / (K : ℝ) := by positivity
          nlinarith
        have h6 : 1 ≤ (8 / 100 / K - 1 / (25 * K)) * logLog x := by
          rw [show (8 / 100 / K - 1 / (25 * K) : ℝ) = 1 / (25 * K) by field_simp; ring,
            one_div_mul_eq_div, le_div_iff₀ (by positivity)]
          linarith
        nlinarith
      · have h2 : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
        have : (11 / 100 + c * (8 / 100 / K) + i' * (2 / logLog x) -
            (11 / 100 + c * (8 / 100 / K) + i * (2 / logLog x))) * logLog x =
            2 * (i' - i) := by
          field_simp
          ring
        rw [this]
        linarith
    intro p hp p' hp' hne
    have hlex : p.1 < p'.1 ∨ (p.1 = p'.1 ∧ p.2 < p'.2) ∨ p'.1 < p.1 ∨
        (p'.1 = p.1 ∧ p'.2 < p.2) := by
      rcases lt_trichotomy p.1 p'.1 with h | h | h
      · exact Or.inl h
      · rcases lt_trichotomy p.2 p'.2 with h' | h' | h'
        · exact Or.inr (Or.inl ⟨h, h'⟩)
        · exact absurd (Prod.ext h h') hne
        · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h'⟩))
      · exact Or.inr (Or.inr (Or.inl h))
    rcases hlex with h | h | h | h
    · exact disjoint_band hx (key p hp p' hp' (Or.inl h))
    · exact disjoint_band hx (key p hp p' hp' (Or.inr h))
    · exact (disjoint_band hx (key p' hp' p hp (Or.inl h))).symm
    · exact (disjoint_band hx (key p' hp' p hp (Or.inr h))).symm
  · push_cast
    have : (K : ℝ) * N ≤ K * (max CN 0 * logLogLog x / K + 1) := by gcongr
    rw [mul_add, mul_div_cancel₀ _ hK0.ne', mul_one] at this
    linarith
end Erdos408
end

section
namespace Erdos408
open Finset Real
lemma sum_inv_le_prod_of_factored (S: Finset ℕ) (F: Finset ℕ)
    (hF : ∀ n ∈ F, n ∈ Nat.factoredNumbers S) :
    ∑ n ∈ F, (1 : ℝ) / n ≤ ∏ p ∈ S with p.Prime, (1 - (1 : ℝ) / p)⁻¹ := by
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → (1 : ℝ) / (m * n : ℕ) = 1 / m * (1 / n) := by
    intro m n _
    push_cast
    rw [one_div_mul_one_div]
  have hsum : ∀ {p : ℕ}, p.Prime → Summable fun n : ℕ => ‖(1 : ℝ) / (p ^ n : ℕ)‖ := by
    intro p hp
    have h1 : (1 : ℝ) / p < 1 := by
      rw [div_lt_one (by exact_mod_cast hp.pos)]
      exact_mod_cast hp.one_lt
    refine (summable_geometric_of_lt_one (by positivity) h1).congr fun n => ?_
    rw [norm_of_nonneg (by positivity)]
    push_cast
    rw [one_div_pow]
  obtain ⟨-, hhas⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := fun n : ℕ => (1 : ℝ) / n) (by simp) hmul hsum S
  have hgeom : ∀ p ∈ S.filter Nat.Prime, ∑' n : ℕ, (1 : ℝ) / (p ^ n : ℕ) = (1 - (1 : ℝ) / p)⁻¹ := by
    intro p hp
    have hp := (mem_filter.1 hp).2
    have h1 : (1 : ℝ) / p < 1 := by
      rw [div_lt_one (by exact_mod_cast hp.pos)]
      exact_mod_cast hp.one_lt
    rw [← tsum_geometric_of_lt_one (by positivity) h1]
    exact tsum_congr fun n => by push_cast; rw [one_div_pow]
  rw [prod_congr rfl hgeom] at hhas
  have hle := sum_le_hasSum (F.subtype (· ∈ Nat.factoredNumbers S))
    (fun i _ => by positivity) hhas
  rw [Finset.sum_subtype_eq_sum_filter (f := fun n : ℕ => (1 : ℝ) / n),
    filter_true_of_mem hF] at hle
  exact hle
lemma inv_one_sub_le_exp {p: ℝ} (hp: 2 ≤ p): (1 - 1 / p)⁻¹ ≤ Real.exp (2 / p) := by
  have ht : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
  have ht0 : 0 < 1 / p := by positivity
  rw [inv_le_comm₀ (by linarith) (exp_pos _), ← exp_neg]
  have h1 : Real.exp (-(2 / p)) ≤ 1 / (1 + 2 / p) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (2 / p)])
  have h2 : 1 / (1 + 2 / p) ≤ 1 - 1 / p := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 / p = 2 * (1 / p) := by ring
    rw [this]
    nlinarith
  linarith
lemma prod_inv_one_sub_le_exp (S: Finset ℕ) :
    ∏ p ∈ S with p.Prime, (1 - (1 : ℝ) / p)⁻¹ ≤
      Real.exp (2 * ∑ p ∈ S with p.Prime, (1 : ℝ) / p) := by
  rw [mul_sum, exp_sum]
  refine prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
  · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
    have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact (inv_pos.2 (by linarith)).le
  · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
    rw [mul_one_div]
    exact inv_one_sub_le_exp h2
lemma exists_prod_one_sub_ge: ∃ C₁: ℝ, 0 < C₁ ∧ ∀ Y: ℝ, 2 ≤ Y →
    C₁ / Real.log Y ≤ ∏ p ∈ primesIcc 2 Y, (1 - (1 : ℝ) / p) := by
  obtain ⟨E, hE, hM⟩ := mertens_second
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 * Real.exp (-(5 / 2 + E / Real.log 2)), by positivity, fun Y hY => ?_⟩
  have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hp2 : ∀ p ∈ primesIcc 2 Y, (2 : ℝ) ≤ p := fun p hp => by
    have := (mem_filter.1 hp).1
    rw [mem_Icc, Nat.ceil_le] at this
    exact this.1
  have hpos : ∀ p ∈ primesIcc 2 Y, 0 < 1 - (1 : ℝ) / p := fun p hp => by
    have := hp2 p hp
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have hlog : ∀ p ∈ primesIcc 2 Y, -(1 : ℝ) / p - 2 * ((p : ℝ) ^ 2)⁻¹ ≤ Real.log (1 - 1 / p) := by
    intro p hp
    have h2 := hp2 p hp
    have ht : |(1 : ℝ) / p| < 1 := by
      rw [abs_of_pos (by positivity), div_lt_one (by linarith)]
      linarith
    have h := abs_le.1 (Real.abs_log_sub_add_sum_range_le ht 1)
    simp only [range_one, sum_singleton, pow_one, Nat.cast_zero, zero_add, div_one] at h
    have hq : |(1 : ℝ) / p| ^ (1 + 1) / (1 - |(1 : ℝ) / p|) ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := by
      set t := (1 : ℝ) / p with htdef
      have ht0 : 0 < t := by positivity
      have ht2 : t ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      have hpt : ((p : ℝ) ^ 2)⁻¹ = t ^ 2 := by rw [htdef, one_div_pow, one_div]
      rw [abs_of_pos ht0, hpt, div_le_iff₀ (by linarith), show t ^ (1 + 1) = t ^ 2 by norm_num]
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2 * t by linarith)]
    have : -(1 : ℝ) / p = -(1 / p) := by ring
    linarith [h.1]
  have hsum1 : ∑ p ∈ primesIcc 2 Y, (1 : ℝ) / p ≤ 1 / 2 + Real.log (Real.log Y / Real.log 2) +
      E / Real.log 2 := by
    have hsplit : primesIcc 2 Y ⊆ insert 2 (primesIoc 2 Y) := by
      intro p hp
      obtain ⟨hpr, h1, h2⟩ := (mem_primesIcc.1 hp)
      rcases eq_or_lt_of_le (show (2 : ℝ) ≤ p from h1) with h | h
      · rw [show p = 2 by exact_mod_cast h.symm]
        exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_primesIoc.2 ⟨hpr, h, h2⟩)
    calc ∑ p ∈ primesIcc 2 Y, (1 : ℝ) / p ≤ ∑ p ∈ insert 2 (primesIoc 2 Y), (1 : ℝ) / p :=
          sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ => by positivity
      _ = 1 / 2 + ∑ p ∈ primesIoc 2 Y, (1 : ℝ) / p := by
          rw [sum_insert (by simp [mem_primesIoc])]
          norm_num
      _ ≤ _ := by
          have := (abs_le.1 (hM 2 Y le_rfl hY)).2
          linarith
  have hsum2 : ∑ p ∈ primesIcc 2 Y, ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
    have hsub : primesIcc 2 Y ⊆ Ioo 1 (⌊Y⌋₊ + 1) := by
      intro p hp
      obtain ⟨hpr, -, h2⟩ := mem_primesIcc.1 hp
      exact mem_Ioo.2 ⟨hpr.one_lt, Nat.lt_succ_of_le (Nat.le_floor h2)⟩
    calc ∑ p ∈ primesIcc 2 Y, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Ioo 1 (⌊Y⌋₊ + 1), ((i : ℝ) ^ 2)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 2 / ((1 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le 1 _
      _ = 1 := by norm_num
  have hprod_pos : 0 < ∏ p ∈ primesIcc 2 Y, (1 - (1 : ℝ) / p) := prod_pos hpos
  have hlogprod : -(5 / 2 + E / Real.log 2) - Real.log (Real.log Y / Real.log 2) ≤
      Real.log (∏ p ∈ primesIcc 2 Y, (1 - (1 : ℝ) / p)) := by
    rw [Real.log_prod fun p hp => (hpos p hp).ne']
    calc -(5 / 2 + E / Real.log 2) - Real.log (Real.log Y / Real.log 2)
        ≤ ∑ p ∈ primesIcc 2 Y, (-(1 : ℝ) / p - 2 * ((p : ℝ) ^ 2)⁻¹) := by
          rw [sum_sub_distrib, ← mul_sum]
          simp only [neg_div, sum_neg_distrib]
          linarith
      _ ≤ _ := sum_le_sum hlog
  rw [← exp_log hprod_pos]
  calc Real.log 2 * Real.exp (-(5 / 2 + E / Real.log 2)) / Real.log Y
      = Real.exp (-(5 / 2 + E / Real.log 2) - Real.log (Real.log Y / Real.log 2)) := by
        rw [exp_sub, exp_log (div_pos hlY hl2)]
        field_simp
    _ ≤ _ := exp_le_exp.2 hlogprod
end Erdos408
end

section
namespace Erdos408
open Finset
theorem abs_sum_le_of_decomp {W: Finset ℕ} {F Aw Gt S Fl: ℕ → ℝ} {Λ Bd: ℝ}
    (Pbad Pnear : ℕ → Prop) [DecidablePred Pbad] [DecidablePred Pnear] (hBd : 0 ≤ Bd)
    (hΛ : 0 < Λ) (hF : ∀ w ∈ W, |F w| ≤ Bd) (hFz : ∀ w ∈ W, ¬ Pnear w → F w = 0)
    (hA : ∀ w ∈ W, 0 ≤ Aw w ∧ Aw w ≤ Gt w) (hAeq : ∀ w ∈ W, ¬ Pbad w → Aw w = Gt w)
    (hS : ∀ w ∈ W, 0 ≤ S w ∧ S w ≤ 1) (hSF : ∀ w ∈ W, S w + Fl w = 1)
    (hFl : ∀ w ∈ W, 0 ≤ Fl w) :
    |∑ w ∈ W, F w * Aw w| ≤ |∑ w ∈ W, F w * min (Gt w) Λ * S w| +
      Bd * (∑ w ∈ W, Gt w ^ 2) / Λ + Bd * ∑ w ∈ W with Pbad w, Gt w +
        Bd * ∑ w ∈ W with Pnear w, Aw w * Fl w := by
  have hsplit : ∑ w ∈ W, F w * Aw w = ∑ w ∈ W, F w * min (Gt w) Λ * S w +
      (∑ w ∈ W, F w * (Gt w - min (Gt w) Λ) * S w - ∑ w ∈ W, F w * (Gt w - Aw w) * S w +
        ∑ w ∈ W, F w * Aw w * Fl w) := by
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    have := hSF w hw
    have : Fl w = 1 - S w := by linarith
    rw [this]
    ring
  have hG : ∀ w ∈ W, 0 ≤ Gt w := fun w hw => (hA w hw).1.trans (hA w hw).2
  have hBd' : ∀ w ∈ W, |F w| * |S w| ≤ Bd := fun w hw => by
    rw [abs_of_nonneg (hS w hw).1]
    have := hF w hw
    have := hS w hw
    nlinarith [abs_nonneg (F w)]
  have h1 : |∑ w ∈ W, F w * (Gt w - min (Gt w) Λ) * S w| ≤ Bd * (∑ w ∈ W, Gt w ^ 2) / Λ := by
    rw [mul_div_assoc, sum_div, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w hw => ?_)
    have hm : 0 ≤ Gt w - min (Gt w) Λ := sub_nonneg.2 (min_le_left _ _)
    have hq : Gt w - min (Gt w) Λ ≤ Gt w ^ 2 / Λ := by
      rcases le_total (Gt w) Λ with h | h
      · rw [min_eq_left h, sub_self]
        positivity
      · rw [min_eq_right h, le_div_iff₀ hΛ]
        nlinarith [hG w hw]
    rw [abs_mul, abs_mul, abs_of_nonneg hm]
    calc |F w| * (Gt w - min (Gt w) Λ) * |S w| = |F w| * |S w| * (Gt w - min (Gt w) Λ) := by
          ring
      _ ≤ Bd * (Gt w ^ 2 / Λ) := mul_le_mul (hBd' w hw) hq hm hBd
  have h2 : |∑ w ∈ W, F w * (Gt w - Aw w) * S w| ≤ Bd * ∑ w ∈ W with Pbad w, Gt w := by
    rw [sum_filter, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w hw => ?_)
    by_cases hb : Pbad w
    · simp only [hb, ↓reduceIte]
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 (hA w hw).2)]
      calc |F w| * (Gt w - Aw w) * |S w| = |F w| * |S w| * (Gt w - Aw w) := by ring
        _ ≤ Bd * Gt w := mul_le_mul (hBd' w hw) (by linarith [(hA w hw).1])
            (sub_nonneg.2 (hA w hw).2) hBd
    · simp only [hb, ↓reduceIte]
      rw [hAeq w hw hb, sub_self, mul_zero, zero_mul, abs_zero, mul_zero]
  have h3 : |∑ w ∈ W, F w * Aw w * Fl w| ≤ Bd * ∑ w ∈ W with Pnear w, Aw w * Fl w := by
    rw [sum_filter, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w hw => ?_)
    by_cases hb : Pnear w
    · simp only [hb, ↓reduceIte]
      rw [abs_mul, abs_mul, abs_of_nonneg (hA w hw).1, abs_of_nonneg (hFl w hw), mul_assoc]
      exact mul_le_mul_of_nonneg_right (hF w hw) (mul_nonneg (hA w hw).1 (hFl w hw))
    · simp only [hb, ↓reduceIte]
      rw [hFz w hw hb, zero_mul, zero_mul, abs_zero, mul_zero]
  rw [hsplit]
  calc _ ≤ |∑ w ∈ W, F w * min (Gt w) Λ * S w| +
        (|∑ w ∈ W, F w * (Gt w - min (Gt w) Λ) * S w| +
          |∑ w ∈ W, F w * (Gt w - Aw w) * S w| + |∑ w ∈ W, F w * Aw w * Fl w|) := by
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by linarith
lemma sum_filter_le_sqrt {s: Finset ℕ} {f: ℕ → ℝ} (P: ℕ → Prop) [DecidablePred P] :
    ∑ w ∈ s with P w, f w ≤ Real.sqrt ((s.filter P).card * ∑ w ∈ s, f w ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  calc (∑ w ∈ s with P w, f w) ^ 2 = (∑ w ∈ s with P w, 1 * f w) ^ 2 := by simp
    _ ≤ (∑ w ∈ s with P w, (1 : ℝ) ^ 2) * ∑ w ∈ s with P w, f w ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (s.filter P).card * ∑ w ∈ s, f w ^ 2 := by
        rw [one_pow, sum_const, nsmul_eq_mul, mul_one]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun w _ _ => sq_nonneg _) (Nat.cast_nonneg _)
lemma card_filter_sq_dvd_le (S: Finset ℕ) (M: ℕ) :
    (((Icc 1 M).filter fun w => ∃ p ∈ S, p * p ∣ w + 1).card : ℝ) ≤
      ∑ p ∈ S, ((M : ℝ) + 1) / (p * p) := by
  have hsub : (Icc 1 M).filter (fun w => ∃ p ∈ S, p * p ∣ w + 1) ⊆
      S.biUnion fun p => (Icc 1 M).filter fun w => p * p ∣ w + 1 := by
    intro w hw
    obtain ⟨hw, p, hp, hdvd⟩ := mem_filter.1 hw
    exact mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨hw, hdvd⟩⟩
  refine (Nat.cast_le.2 ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  push_cast
  refine sum_le_sum fun p _ => ?_
  have hcard : ((Icc 1 M).filter fun w => p * p ∣ w + 1).card ≤ (M + 1) / (p * p) := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    refine card_le_card_of_injOn (· + 1) (fun w hw => ?_) fun a _ b _ h => by simpa using h
    obtain ⟨hw, hdvd⟩ := mem_filter.1 (mem_coe.1 hw)
    rw [mem_Icc] at hw
    exact mem_coe.2 (mem_filter.2 ⟨mem_Ioc.2 ⟨Nat.succ_pos w, Nat.succ_le_succ hw.2⟩, hdvd⟩)
  calc (((Icc 1 M).filter fun w => p * p ∣ w + 1).card : ℝ) ≤ ((M + 1) / (p * p) : ℕ) := by
        exact_mod_cast hcard
    _ ≤ ((M : ℝ) + 1) / (p * p) := by
        have := Nat.cast_div_le (α := ℝ) (m := M + 1) (n := p * p)
        push_cast at this
        exact this
end Erdos408
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2
abbrev CycleChoices {a: ℕ} (π: Finset (Finset (Fin a))) :=
  (B : π) → {c : Equiv.Perm (Fin a) // c ∈ cyclesOn B.val}
lemma cycleChoice_spec {a: ℕ} {π: Finset (Finset (Fin a))}
    (τ : CycleChoices π) (B : π) : (τ B).val.IsCycle ∧ (τ B).val.support = B.val :=
  (Finset.mem_filter.mp (τ B).property).2
def cycleSelection {a: ℕ} {π: Finset (Finset (Fin a))} (τ: CycleChoices π) :
    Finset (Equiv.Perm (Fin a)) := Finset.univ.image (fun B : π => (τ B).val)
lemma cycleSelection_disjoint {a: ℕ} {π: Finset (Finset (Fin a))}
    (hπ : BirthCollection π) (τ : CycleChoices π) :
    (cycleSelection τ : Set (Equiv.Perm (Fin a))).Pairwise Equiv.Perm.Disjoint := by
  intro c hc d hd hcd
  obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hd
  have hBC : B.val ≠ C.val := by
    intro h
    exact hcd (congrArg (fun B : π => (τ B).val) (Subtype.ext h))
  apply Equiv.Perm.disjoint_iff_disjoint_support.mpr
  rw [(cycleChoice_spec τ B).2, (cycleChoice_spec τ C).2]
  exact hπ.2 B.property C.property hBC
def cycleProduct {a: ℕ} {π: Finset (Finset (Fin a))}
    (hπ : BirthCollection π) (τ : CycleChoices π) : Equiv.Perm (Fin a) :=
  (cycleSelection τ).noncommProd id ((cycleSelection_disjoint hπ τ).mono' fun _ _ h => h.commute)
lemma cycleProduct_factors {a: ℕ} {π: Finset (Finset (Fin a))}
    (hπ : BirthCollection π) (τ : CycleChoices π) :
    (cycleProduct hπ τ).cycleFactorsFinset = cycleSelection τ := by
  apply Equiv.Perm.cycleFactorsFinset_eq_finset.mpr
  constructor
  · intro c hc
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hc
    exact (cycleChoice_spec τ B).1
  · exact ⟨cycleSelection_disjoint hπ τ, rfl⟩
lemma cycleProduct_blocks {a: ℕ} {π: Finset (Finset (Fin a))}
    (hπ : BirthCollection π) (τ : CycleChoices π) :
    cycleBirthBlocks (cycleProduct hπ τ) = π := by
  unfold cycleBirthBlocks
  rw [cycleProduct_factors]
  ext B
  constructor
  · intro hB
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hc
    simpa only [(cycleChoice_spec τ C).2] using C.property
  · intro hB
    let C : π := ⟨B, hB⟩
    exact Finset.mem_image.mpr ⟨(τ C).val,
      Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩, (cycleChoice_spec τ C).2⟩
lemma cycleProduct_injective {a: ℕ} {π: Finset (Finset (Fin a))}
    (hπ : BirthCollection π) : Function.Injective (cycleProduct hπ) := by
  intro τ τ' h
  have hsets : cycleSelection τ = cycleSelection τ' := by
    rw [← cycleProduct_factors hπ τ, ← cycleProduct_factors hπ τ', h]
  funext B
  apply Subtype.ext
  have hc : (τ B).val ∈ cycleSelection τ' := by
    rw [← hsets]
    exact Finset.mem_image.mpr ⟨B, Finset.mem_univ _, rfl⟩
  obtain ⟨C, _, hC⟩ := Finset.mem_image.mp hc
  have hCB : C = B := by
    apply Subtype.ext
    have hs := congrArg Equiv.Perm.support hC
    simpa only [(cycleChoice_spec τ' C).2, (cycleChoice_spec τ B).2] using hs
  subst C
  exact hC.symm
lemma exists_cycleChoices {a: ℕ} {π: Finset (Finset (Fin a))}
    (hπ : BirthCollection π) (σ : Equiv.Perm (Fin a))
    (hσ : cycleBirthBlocks σ = π) : ∃ τ : CycleChoices π, cycleProduct hπ τ = σ := by
  have hex : ∀ B : π, ∃ c : Equiv.Perm (Fin a),
      c ∈ σ.cycleFactorsFinset ∧ c.support = B.val := by
    intro B
    have hB : B.val ∈ cycleBirthBlocks σ := by rw [hσ]; exact B.property
    exact Finset.mem_image.mp hB
  choose c hc hs using hex
  let τ : CycleChoices π := fun B => ⟨c B, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (hc B)).1, hs B⟩⟩
  have hsel : cycleSelection τ = σ.cycleFactorsFinset := by
    ext d
    constructor
    · intro hd
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hd
      exact hc B
    · intro hd
      let B : π := ⟨d.support, by rw [← hσ]; exact Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
      have he : c B = d := cycleFactors_support_injective σ (hc B) hd (hs B)
      exact Finset.mem_image.mpr ⟨B, Finset.mem_univ _, he⟩
  refine ⟨τ, ?_⟩
  apply Equiv.Perm.cycleFactorsFinset_injective
  exact (cycleProduct_factors hπ τ).trans hsel
def permutationsWithBlocks {a: ℕ} (π: Finset (Finset (Fin a))) :
    Finset (Equiv.Perm (Fin a)) := Finset.univ.filter (fun σ => cycleBirthBlocks σ = π)
theorem permutationsWithBlocks_card {a: ℕ} (π: Finset (Finset (Fin a)))
    (hπ : BirthCollection π) :
    (permutationsWithBlocks π).card = ∏ B ∈ π, (B.card - 1).factorial := by
  have himage : Finset.univ.image (cycleProduct hπ) = permutationsWithBlocks π := by
    ext σ
    constructor
    · intro h
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cycleProduct_blocks hπ τ⟩
    · intro h
      obtain ⟨_, hσ⟩ := Finset.mem_filter.mp h
      obtain ⟨τ, rfl⟩ := exists_cycleChoices hπ σ hσ
      exact Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, rfl⟩
  rw [← himage, Finset.card_image_of_injOn (cycleProduct_injective hπ).injOn, Finset.card_univ]
  calc
    Fintype.card (CycleChoices π) = ∏ B : π, (cyclesOn B.val).card := by
      simp only [CycleChoices, Fintype.card_pi, Fintype.card_coe]
    _ = ∏ B : π, (B.val.card - 1).factorial := by
      apply Finset.prod_congr rfl
      intro B _
      exact cyclesOn_card B.val (hπ.1 B.val B.property)
    _ = ∏ B ∈ π, (B.card - 1).factorial := by
      exact Finset.prod_coe_sort π (fun B => (B.card - 1).factorial)
end Erdos821.S2
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2

end Erdos821.S2
end
end

section
namespace Erdos408
open Finset Filter Real
noncomputable section
def IsYRough (Y: ℝ) (n: ℕ): Prop :=
  ∀ p ∈ n.primeFactors, Y < p
instance (Y : ℝ) : DecidablePred (IsYRough Y) := fun _ => Classical.dec _
lemma IsYRough.of_dvd {Y: ℝ} {a b: ℕ} (hb: IsYRough Y b) (hb0: b ≠ 0) (hab: a ∣ b) :
    IsYRough Y a := fun p hp => hb p (Nat.primeFactors_mono hab hb0 hp)
lemma rpow_cardFactors_le {Y: ℝ} (hY: 1 ≤ Y) {n: ℕ} (hn: n ≠ 0) (hr: IsYRough Y n) :
    Y ^ ArithmeticFunction.cardFactors n ≤ n := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, ← prod_pow_eq_pow_sum]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.cast_prod]
  refine prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
  rw [Nat.support_factorization] at hp
  push_cast
  exact pow_le_pow_left₀ (by linarith) (hr p hp).le _
lemma one_le_prod_candidate (x: ℝ) {j: ℕ} (hj: 1 ≤ j) :
    1 ≤ ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ := by
  have hj1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj)
  refine one_le_prod₀ fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_candidatePrimes hp).two_le
  have h0 : 0 ≤ (j : ℝ)⁻¹ / p := by positivity
  have h1 : (j : ℝ)⁻¹ / p < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  exact one_le_inv₀ (by linarith) |>.2 (by linarith)
end
end Erdos408
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
