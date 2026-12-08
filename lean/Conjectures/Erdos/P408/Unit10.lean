import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.RingTheory.SimpleRing.Principal

section
namespace Erdos408
open Filter Classical
namespace PNT
section Perron
open Complex ArithmeticFunction DirichletCharacter
noncomputable def perronIntegrand {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℝ)
    (s : ℂ) : ℂ :=
  -(deriv (LFunction χ) s / LFunction χ s) * ((x : ℂ) ^ s / (s * (s + 1)))
open MeasureTheory Set LSeries

theorem neg_logDeriv_LFunction_eq {N: ℕ} [NeZero N] (χ: DirichletCharacter ℂ N) {s: ℂ}
    (hs : 1 < s.re) :
    -(deriv (LFunction χ) s / LFunction χ s) = LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) s := by
  rw [deriv_LFunction_eq_deriv_LSeries χ hs, LFunction_eq_LSeries χ hs,
    LSeries_twist_vonMangoldt_eq χ hs, neg_div]
theorem norm_term_twist_vonMangoldt_le {N: ℕ} (χ: DirichletCharacter ℂ N) {s: ℂ}
    (hs : s.re = 2) (n : ℕ) : ‖term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) s n‖ ≤ ‖term (fun n : ℕ ↦ (Λ n : ℂ)) 2 n‖ := by
  rw [norm_term_eq, norm_term_eq, hs, show (2 : ℂ).re = 2 by simp]
  split_ifs
  · rfl
  have hχ : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
  gcongr
  simpa [norm_mul] using mul_le_of_le_one_left (abs_nonneg (Λ n)) hχ
theorem summable_norm_term_vonMangoldt: Summable fun n ↦ ‖term (fun n: ℕ ↦ (Λ n: ℂ)) 2 n‖ :=
  summable_norm_iff.mpr (LSeriesSummable_vonMangoldt (by norm_num))
theorem norm_neg_logDeriv_LFunction_le {N: ℕ} [NeZero N] (χ: DirichletCharacter ℂ N)
    {s : ℂ} (hs : s.re = 2) :
    ‖-(deriv (LFunction χ) s / LFunction χ s)‖ ≤ ∑' n, ‖term (fun n : ℕ ↦ (Λ n : ℂ)) 2 n‖ := by
  have hle := norm_term_twist_vonMangoldt_le χ hs
  have hsum : Summable fun n ↦ ‖term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) s n‖ :=
    summable_norm_term_vonMangoldt.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  rw [neg_logDeriv_LFunction_eq χ (by rw [hs]; norm_num), LSeries]
  exact (norm_tsum_le_tsum_norm hsum).trans
    (Summable.tsum_le_tsum hle hsum summable_norm_term_vonMangoldt)
theorem norm_perron_f_le {x: ℝ} (hx: 0 < x) {t: ℝ} (ht: t ≠ 0) :
    ‖Perron.f x ((2 : ℝ) + t * I)‖ ≤ x ^ 2 / t ^ 2 := by
  set s : ℂ := (2 : ℝ) + t * I
  have hs : ‖s‖ * ‖s + 1‖ = ‖s * (s + 1)‖ := (norm_mul _ _).symm
  have h1 : |t| ≤ ‖s‖ := by simpa [s] using abs_im_le_norm s
  have h2 : |t| ≤ ‖s + 1‖ := by simpa [s] using abs_im_le_norm (s + 1)
  have h3 : t ^ 2 ≤ ‖s * (s + 1)‖ := by
    rw [← hs, ← sq_abs]
    nlinarith [abs_nonneg t]
  rw [Perron.f, norm_div, norm_cpow_eq_rpow_re_of_pos hx]
  simp only [s, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, Real.rpow_two]
  gcongr
theorem norm_perronIntegrand_le {N: ℕ} [NeZero N] (χ: DirichletCharacter ℂ N) (x t: ℝ) :
    ‖perronIntegrand χ x ((2 : ℝ) + t * I)‖ ≤
      (∑' n, ‖term (fun n : ℕ ↦ (Λ n : ℂ)) 2 n‖) * ‖Perron.f x ((2 : ℝ) + t * I)‖ := by
  rw [perronIntegrand, norm_mul]
  gcongr
  exact norm_neg_logDeriv_LFunction_le χ (by simp)
theorem integrable_perronIntegrand {N: ℕ} [NeZero N] (χ: DirichletCharacter ℂ N) {x: ℝ}
    (hx : 0 < x) : Integrable fun t : ℝ ↦ perronIntegrand χ x ((2 : ℝ) + t * I) := by
  have hf : Integrable fun t : ℝ ↦ Perron.f x ((2 : ℝ) + t * I) :=
    Perron.isIntegrable hx (by norm_num) (by norm_num)
  have hline : Continuous fun t : ℝ ↦ ((2 : ℝ) : ℂ) + t * I := by fun_prop
  have hL : Continuous fun t : ℝ ↦ LFunction χ ((2 : ℝ) + t * I) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    refine ((differentiableAt_LFunction χ _ (Or.inl fun h ↦ ?_)).continuousAt).comp
      hline.continuousAt
    simpa using congrArg re h
  have hmeas : AEStronglyMeasurable fun t : ℝ ↦ perronIntegrand χ x ((2 : ℝ) + t * I) :=
    ((((measurable_deriv (LFunction χ)).comp hline.measurable).div
      hL.measurable).neg.aestronglyMeasurable).mul hf.aestronglyMeasurable
  exact (hf.norm.const_mul _).mono' hmeas
    (Filter.Eventually.of_forall fun t ↦ norm_perronIntegrand_le χ x t)
theorem term_mul_perron_f_eq (f: ℕ → ℂ) {x: ℝ} (hx: 0 < x) {n: ℕ} (hn: n ≠ 0) (s: ℂ) :
    term f s n * Perron.f x s = f n * Perron.f (x / n) s := by
  have h := Perron.f_mul_eq_f hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) s
  rw [ofReal_natCast, cpow_neg] at h
  rw [term_of_ne_zero hn, ← h]
  ring
theorem integral_perron_f_of_one_lt {y: ℝ} (hy: 1 < y) :
    ∫ t : ℝ, Perron.f y ((2 : ℝ) + t * I) = 2 * Real.pi * (1 - 1 / y) := by
  have h := Perron.formulaGtOne (σ := 2) hy (by norm_num)
  rw [VerticalIntegral', VerticalIntegral, smul_eq_mul, smul_eq_mul] at h
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  change 1 / (2 * Real.pi * I) * (I * ∫ t : ℝ, Perron.f y ((2 : ℝ) + t * I)) = _ at h
  generalize ∫ t : ℝ, Perron.f y ((2 : ℝ) + t * I) = J at h ⊢
  rw [← h]
  field_simp
theorem integral_perron_f_of_lt_one {y: ℝ} (hy0: 0 < y) (hy: y < 1) :
    ∫ t : ℝ, Perron.f y ((2 : ℝ) + t * I) = 0 := by
  have h := Perron.formulaLtOne (σ := 2) hy0 hy (by norm_num)
  rw [VerticalIntegral, smul_eq_mul] at h
  simpa using h
theorem norm_setIntegral_Ioi_le {g: ℝ → ℂ} {B T: ℝ} (hT: 0 < T)
    (hg : IntegrableOn g (Ioi T)) (hgB : ∀ t, T < t → ‖g t‖ ≤ B / t ^ 2) :
    ‖∫ t in Ioi T, g t‖ ≤ B / T := by
  have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  have hle : ∀ t ∈ Ioi T, ‖g t‖ ≤ B * t ^ (-2 : ℝ) := by
    intro t ht
    have ht0 : 0 < t := hT.trans ht
    rw [Real.rpow_neg ht0.le, Real.rpow_two, ← div_eq_mul_inv]
    exact hgB t ht
  calc ‖∫ t in Ioi T, g t‖
      ≤ ∫ t in Ioi T, ‖g t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi T, B * t ^ (-2 : ℝ) :=
        setIntegral_mono_on hg.norm (hrpow.const_mul B) measurableSet_Ioi hle
    _ = B / T := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT]
        norm_num [Real.rpow_neg_one, div_eq_mul_inv]
theorem verticalIntegral_perronIntegrand {N: ℕ} [NeZero N] (χ: DirichletCharacter ℂ N)
    {x : ℝ} (hx : 1 < x) (hxN : ∀ m : ℕ, (m : ℝ) ≠ x) :
    VerticalIntegral (perronIntegrand χ x) 2 =
      2 * Real.pi * I * ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (Λ m : ℂ) * χ m * (1 - m / x) := by
  have hx0 : 0 < x := by linarith
  set g : ℕ → ℝ → ℂ := fun n t ↦
    term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) ((2 : ℝ) + t * I) n * Perron.f x ((2 : ℝ) + t * I) with hg
  have hsum : ∀ t : ℝ, perronIntegrand χ x ((2 : ℝ) + t * I) = ∑' n, g n t := by
    intro t
    rw [perronIntegrand, neg_logDeriv_LFunction_eq χ (by simp), LSeries, ← tsum_mul_right]
  have hg_eq : ∀ n, n ≠ 0 → ∀ t,
      g n t = ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) n * Perron.f (x / n) ((2 : ℝ) + t * I) :=
    fun n hn t ↦ term_mul_perron_f_eq _ hx0 hn _
  have hg_int : ∀ n, Integrable (g n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hg]
    · rw [funext (hg_eq n hn)]
      have hxn : 0 < x / n := div_pos hx0 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      exact (Perron.isIntegrable hxn (by norm_num) (by norm_num)).const_mul _
  have hg_norm : ∀ n, ∫ t, ‖g n t‖ =
      ‖term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) 2 n‖ * ∫ t : ℝ, ‖Perron.f x ((2 : ℝ) + t * I)‖ := by
    intro n
    rw [← integral_const_mul]
    congr 1 with t
    rw [hg, norm_mul, norm_term_eq, norm_term_eq]
    simp
  have hg_sum : Summable fun n ↦ ∫ t, ‖g n t‖ := by
    simp_rw [hg_norm]
    have hχΛ : LSeriesSummable ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) 2 :=
      LSeriesSummable_twist_vonMangoldt χ (by norm_num)
    exact (summable_norm_iff.mpr hχΛ).mul_right _
  have hg_val : ∀ n, ∫ t, g n t = if n ∈ Finset.Icc 1 ⌊x⌋₊ then
      2 * Real.pi * ((Λ n : ℂ) * χ n * (1 - n / x)) else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hg]
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [funext (hg_eq n hn), integral_const_mul]
    split_ifs with hmem
    · have hnx : (n : ℝ) < x :=
        lt_of_le_of_ne ((Nat.le_floor_iff hx0.le).mp (Finset.mem_Icc.mp hmem).2) (hxN n)
      rw [integral_perron_f_of_one_lt ((one_lt_div hn0).mpr hnx)]
      push_cast
      rw [one_div_div]
      simp only [Pi.mul_apply]
      ring
    · have hxn : x < n := (Nat.floor_lt hx0.le).mp (by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hmem
        omega)
      rw [integral_perron_f_of_lt_one (div_pos hx0 hn0) ((div_lt_one hn0).mpr hxn), mul_zero]
  rw [VerticalIntegral, smul_eq_mul, funext hsum,
    ← integral_tsum_of_summable_integral_norm hg_int hg_sum, tsum_congr hg_val,
    tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) (fun n hn ↦ ite_eq_right hn),
    Finset.sum_congr rfl (fun n hn ↦ ite_eq_left hn), ← Finset.mul_sum]
  ring
theorem exists_norm_verticalIntegral_sub_le :
    ∃ C : ℝ, ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {x T : ℝ}, 1 ≤ x → 1 ≤ T →
      ‖VerticalIntegral (perronIntegrand χ x) 2 -
          VIntegral (perronIntegrand χ x) 2 (-T) T‖ ≤ C * x ^ 2 / T := by
  refine ⟨2 * ∑' n, ‖term (fun n : ℕ ↦ (Λ n : ℂ)) 2 n‖, fun χ x T hx hT ↦ ?_⟩
  set A := ∑' n, ‖term (fun n : ℕ ↦ (Λ n : ℂ)) 2 n‖
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  set F : ℝ → ℂ := fun t ↦ perronIntegrand χ x ((2 : ℝ) + t * I)
  have hF_int : Integrable F := integrable_perronIntegrand χ hx0
  have hA : 0 ≤ A := tsum_nonneg fun _ ↦ norm_nonneg _
  have hF_le : ∀ t : ℝ, t ≠ 0 → ‖F t‖ ≤ A * x ^ 2 / t ^ 2 := by
    intro t ht
    rw [mul_div_assoc]
    exact (norm_perronIntegrand_le χ x t).trans
      (mul_le_mul_of_nonneg_left (norm_perron_f_le hx0 ht) hA)
  have hupper : ‖∫ t in Ici T, F t‖ ≤ A * x ^ 2 / T := by
    rw [integral_Ici_eq_integral_Ioi]
    exact norm_setIntegral_Ioi_le hT0 hF_int.integrableOn
      fun t ht ↦ hF_le t (hT0.trans ht).ne'
  have hlower : ‖∫ t in Iic (-T), F t‖ ≤ A * x ^ 2 / T := by
    rw [← integral_comp_neg_Ioi]
    refine norm_setIntegral_Ioi_le hT0 hF_int.comp_neg.integrableOn fun t ht ↦ ?_
    rw [← neg_sq t]
    exact hF_le (-t) (neg_ne_zero.mpr (hT0.trans ht).ne')
  rw [verticalIntegral_split_three (-T) T hF_int, add_right_comm, add_sub_cancel_right]
  calc ‖I • (∫ t in Iic (-T), F t) + I • ∫ t in Ici T, F t‖
      ≤ ‖∫ t in Iic (-T), F t‖ + ‖∫ t in Ici T, F t‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        simp
    _ ≤ A * x ^ 2 / T + A * x ^ 2 / T := add_le_add hlower hupper
    _ = 2 * A * x ^ 2 / T := by ring
end Perron
section Edges
open Complex
lemma one_add_abs_im_sq_le_norm_mul {s: ℂ} (hs: 1 / 16 ≤ s.re) :
    (1 + |s.im|) ^ 2 ≤ 64 * ‖s * (s + 1)‖ := by
  have h₁ : |s.im| ≤ ‖s‖ := abs_im_le_norm s
  have h₂ : s.re ≤ ‖s‖ := re_le_norm s
  have h₃ : |(s + 1).im| ≤ ‖s + 1‖ := abs_im_le_norm _
  have h₄ : (s + 1).re ≤ ‖s + 1‖ := re_le_norm _
  simp only [add_im, one_im, add_zero, add_re, one_re] at h₃ h₄
  have h₅ : 1 + |s.im| ≤ 32 * ‖s‖ := by linarith
  have h₆ : 1 + |s.im| ≤ 2 * ‖s + 1‖ := by linarith
  calc (1 + |s.im|) ^ 2 ≤ (32 * ‖s‖) * (2 * ‖s + 1‖) := by
        rw [sq]; exact mul_le_mul h₅ h₆ (by positivity) (by positivity)
    _ = 64 * ‖s * (s + 1)‖ := by rw [norm_mul]; ring
lemma norm_cpow_div_le {x: ℝ} (hx: 0 < x) {s: ℂ} (hs: 1 / 16 ≤ s.re) :
    ‖(x : ℂ) ^ s / (s * (s + 1))‖ ≤ 64 * x ^ s.re / (1 + |s.im|) ^ 2 := by
  have h := one_add_abs_im_sq_le_norm_mul hs
  have hpos : 0 < ‖s * (s + 1)‖ := by
    have : 0 < (1 + |s.im|) ^ 2 := by positivity
    linarith
  rw [norm_div, norm_cpow_eq_rpow_re_of_pos hx, div_le_div_iff₀ hpos (by positivity)]
  have := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le s.re)
  linarith
lemma norm_cpow_div_le_of_im_ne_zero {x: ℝ} (hx: 0 < x) {s: ℂ} (hs: s.im ≠ 0) :
    ‖(x : ℂ) ^ s / (s * (s + 1))‖ ≤ x ^ s.re / s.im ^ 2 := by
  have h₁ : |s.im| ≤ ‖s‖ := abs_im_le_norm s
  have h₃ : |(s + 1).im| ≤ ‖s + 1‖ := abs_im_le_norm _
  simp only [add_im, one_im, add_zero] at h₃
  have h : s.im ^ 2 ≤ ‖s * (s + 1)‖ := by
    rw [norm_mul, ← sq_abs, sq]
    exact mul_le_mul h₁ h₃ (abs_nonneg _) (norm_nonneg _)
  have hpos : 0 < s.im ^ 2 := by positivity
  rw [norm_div, norm_cpow_eq_rpow_re_of_pos hx]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) hpos h
lemma one_add_log_le_rpow (t: ℝ) :
    1 + Real.log (|t| + 3) ≤ 5 * (1 + |t|) ^ (1 / 2 : ℝ) := by
  have hu : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have h₁ : Real.log (|t| + 3) ≤ Real.log 3 + Real.log (1 + |t|) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by positivity) (by linarith [abs_nonneg t])
  have h₂ : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have h₃ : Real.log (1 + |t|) ≤ (1 + |t|) ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div (by linarith) (by norm_num)
  have h₄ : 1 ≤ (1 + |t|) ^ (1 / 2 : ℝ) := Real.one_le_rpow hu (by norm_num)
  linarith
lemma norm_hIntegral_le {F: ℂ → ℂ} {a b y C: ℝ} (hab: a ≤ b)
    (hF : ∀ σ ∈ Set.Icc a b, ‖F (σ + y * I)‖ ≤ C) : ‖HIntegral F a b y‖ ≤ C * (b - a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
    (f := fun σ : ℝ ↦ F (σ + y * I)) fun σ hσ ↦ by
      rw [Set.uIoc_of_le hab] at hσ
      exact hF σ (Set.Ioc_subset_Icc_self hσ)
  rwa [abs_of_nonneg (by linarith)] at h
lemma norm_vIntegral_le {F: ℂ → ℂ} {σ T c: ℝ} (hT: 0 ≤ T)
    (hF : ∀ t : ℝ, ‖F (σ + t * I)‖ ≤ c * (1 + |t|) ^ (-(3 / 2) : ℝ)) :
    ‖VIntegral F σ (-T) T‖ ≤ c * ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2) : ℝ) := by
  have hint : MeasureTheory.Integrable fun t : ℝ ↦ c * (1 + |t|) ^ (-(3 / 2) : ℝ) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := MeasureTheory.volume) (r := 3 / 2)
      (by simp; norm_num)
    simpa [Real.norm_eq_abs] using h.const_mul c
  have hc : 0 ≤ c := by simpa using (norm_nonneg _).trans (hF 0)
  rw [VIntegral, norm_smul, norm_I, one_mul, ← MeasureTheory.integral_const_mul]
  calc ‖∫ t in -T..T, F (σ + t * I)‖
      ≤ ∫ t in -T..T, c * (1 + |t|) ^ (-(3 / 2) : ℝ) :=
        intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          (Filter.Eventually.of_forall fun t _ ↦ hF t) hint.intervalIntegrable
    _ ≤ ∫ t, c * (1 + |t|) ^ (-(3 / 2) : ℝ) := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact MeasureTheory.setIntegral_le_integral hint
          (Filter.Eventually.of_forall fun t ↦ by positivity)
end Edges
section NearOne
open Complex DirichletCharacter Metric

lemma norm_logDeriv_le_of_near_one {g: ℂ → ℂ} {M: ℝ} (hg: Differentiable ℂ g)
    (hg₀ : ∀ w : ℂ, 7 / 8 < w.re → g w ≠ 0)
    (hM : ∀ w : ℂ, 29 / 32 < w.re → w.re < 4 → |w.im| < 3 → ‖g w‖ ≤ M)
    (hm : ∀ t : ℝ, |t| ≤ 1 → 1 / 2 ≤ ‖g (2 + t * I)‖) {z : ℂ} (hz₁ : 15 / 16 ≤ z.re)
    (hz₂ : z.re ≤ 2) (hz : |z.im| ≤ 1) :
    ‖deriv g z / g z‖ ≤ 8832 * Real.log (2 * M) := by
  set c : ℂ := 2 + z.im * I
  have hball : ∀ w ∈ ball c (35 / 32), 29 / 32 < w.re ∧ w.re < 4 ∧ |w.im| < 3 := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h₁ := (abs_re_le_norm (w - c)).trans_lt hw
    have h₂ := (abs_im_le_norm (w - c)).trans_lt hw
    simp only [c, sub_re, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, sub_im, add_im,
      mul_im] at h₁ h₂
    norm_num at h₁ h₂
    obtain ⟨h₁, h₁'⟩ := abs_lt.mp h₁
    obtain ⟨h₂, h₂'⟩ := abs_lt.mp h₂
    obtain ⟨h₃, h₃'⟩ := abs_le.mp hz
    exact ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hcb : c ∈ ball c (35 / 32) := mem_ball_self (by norm_num)
  have hgc : 1 / 2 ≤ ‖g c‖ := hm z.im hz
  have hgc₀ : g c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hMc : ‖g c‖ ≤ M := by
    obtain ⟨h₁, h₂, h₃⟩ := hball c hcb
    exact hM c h₁ h₂ h₃
  obtain ⟨h, hh, he, hh₀⟩ := exists_holomorphic_log (c := c) (R := 35 / 32) (by norm_num)
    (hg.differentiableOn.div_const (g c))
    (fun w hw ↦ div_ne_zero (hg₀ w (by linarith [(hball w hw).1])) hgc₀) (div_self hgc₀)
  set B := Real.log M - Real.log ‖g c‖ with hB
  have hB₀ : 0 ≤ B := sub_nonneg.mpr (Real.log_le_log (by linarith) hMc)
  have hre : ∀ w ∈ ball c (35 / 32), (h w).re ≤ B := by
    intro w hw
    obtain ⟨h₁, h₂, h₃⟩ := hball w hw
    have hgw : g w ≠ 0 := hg₀ w (by linarith)
    have hew : Complex.exp (h w) = g w / g c := he hw
    have hlog : (h w).re = Real.log ‖g w‖ - Real.log ‖g c‖ := by
      rw [← Real.log_exp (h w).re, ← Complex.norm_exp, hew, norm_div,
        Real.log_div (norm_ne_zero_iff.mpr hgw) (norm_ne_zero_iff.mpr hgc₀)]
    rw [hlog, hB]
    gcongr
    exact hM w h₁ h₂ h₃
  have hzc : z ∈ closedBall c (17 / 16) := by
    rw [mem_closedBall, dist_eq_norm]
    have hzc' : z - c = ((z.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [c]
    rw [hzc', norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hzb : z ∈ ball c (35 / 32) := closedBall_subset_ball (by norm_num) hzc
  have hderiv : deriv h z = deriv g z / g z := by
    have hhz : DifferentiableAt ℂ h z := hh.differentiableAt (isOpen_ball.mem_nhds hzb)
    have hev : (fun w ↦ Complex.exp (h w)) =ᶠ[nhds z] fun w ↦ g w / g c :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hzb) fun w hw ↦ he hw
    have h₁ := hev.deriv_eq
    have hez : Complex.exp (h z) = g z / g c := he hzb
    rw [deriv_cexp hhz, deriv_div_const, hez] at h₁
    have hgz : g z ≠ 0 := hg₀ z (by linarith)
    field_simp at h₁ ⊢
    linear_combination h₁
  rw [← hderiv]
  refine (norm_deriv_le_of_re_le (by norm_num) (by norm_num) hB₀ hh hh₀ hre hzc).trans ?_
  have hM₀ : 0 < M := by linarith
  have hlog2 : B ≤ Real.log (2 * M) := by
    rw [Real.log_mul (by norm_num) hM₀.ne', hB]
    have : Real.log (1 / 2) ≤ Real.log ‖g c‖ := Real.log_le_log (by norm_num) hgc
    rw [one_div, Real.log_inv] at this
    linarith
  norm_num
  linarith
noncomputable def zetaReg : ℂ → ℂ :=
  Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1
lemma differentiable_zetaReg: Differentiable ℂ zetaReg := by
  have hne : ∀ w : ℂ, w ≠ 1 → DifferentiableAt ℂ zetaReg w := by
    intro w hw
    have hev : zetaReg =ᶠ[nhds w] fun s ↦ (s - 1) * riemannZeta s := by
      filter_upwards [eventually_ne_nhds hw] with v hv
      simp [zetaReg, Function.update_of_ne hv]
    exact ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta hw)).congr_of_eventuallyEq hev
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · exact hne s hs
  refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
  · filter_upwards [self_mem_nhdsWithin] with w hw using hne w hw
  · simpa only [zetaReg, continuousAt_update_same] using riemannZeta_residue_one
noncomputable def trivReg (k : ℕ) : ℂ → ℂ :=
  fun s ↦ (∏ p ∈ k.primeFactors, (1 - (p : ℂ) ^ (-s))) * zetaReg s
lemma trivReg_eq {k: ℕ} [NeZero k] {s: ℂ} (hs: s ≠ 1) :
    trivReg k s = (s - 1) * LFunction (1 : DirichletCharacter ℂ k) s := by
  have h := LFunctionTrivChar_eq_mul_riemannZeta (N := k) hs
  simp only [LFunctionTrivChar] at h
  rw [trivReg, zetaReg, Function.update_of_ne hs, h]
  ring
lemma differentiable_trivReg (k: ℕ): Differentiable ℂ (trivReg k) := by
  intro s
  refine DifferentiableAt.mul (DifferentiableAt.fun_finsetProd fun p hp ↦ ?_)
    (differentiable_zetaReg s)
  have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact (differentiableAt_neg_iff.mpr differentiableAt_id).const_cpow (Or.inl hp₀)
    |>.const_sub 1
lemma norm_prod_one_sub_le {k: ℕ} [NeZero k] {s: ℂ} (hs: 0 ≤ s.re) :
    ‖∏ p ∈ k.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ k := by
  rw [norm_prod]
  calc ∏ p ∈ k.primeFactors, ‖1 - (p : ℂ) ^ (-s)‖
      ≤ ∏ p ∈ k.primeFactors, (p : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
        have hp := Nat.prime_of_mem_primeFactors hp
        have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_natCast_cpow_of_pos hp.pos]
        have : (p : ℝ) ^ (-s).re ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simpa using hs)
        linarith
    _ ≤ k := by
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd (NeZero.pos k) (Nat.prod_primeFactors_dvd k)
lemma trivReg_ne_zero {k: ℕ} [NeZero k] {s: ℂ} (hs: 7 / 8 < s.re): trivReg k s ≠ 0 := by
  rcases ne_or_eq s 1 with h | rfl
  · rw [trivReg_eq h]
    exact mul_ne_zero (sub_ne_zero.mpr h)
      (LFunction_ne_zero_of_seven_eighths_lt_re 1 hs fun h' ↦ h h'.2)
  · rw [trivReg, zetaReg, Function.update_self, mul_one]
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    have hp := Nat.prime_of_mem_primeFactors hp
    rw [cpow_neg_one, sub_ne_zero]
    intro h
    have : (1 : ℂ) = p := by simpa using congrArg (·⁻¹) h
    exact hp.one_lt.ne (by exact_mod_cast this)
lemma logDeriv_LFunction_one_eq {k: ℕ} [NeZero k] {s: ℂ} (hs: s ≠ 1)
    (hL : LFunction (1 : DirichletCharacter ℂ k) s ≠ 0) :
    deriv (LFunction (1 : DirichletCharacter ℂ k)) s / LFunction (1 : DirichletCharacter ℂ k) s =
      deriv (trivReg k) s / trivReg k s - 1 / (s - 1) := by
  have hev : trivReg k =ᶠ[nhds s] fun w ↦ (w - 1) * LFunction (1 : DirichletCharacter ℂ k) w := by
    filter_upwards [eventually_ne_nhds hs] with w hw using trivReg_eq hw
  have hd : HasDerivAt (fun w ↦ (w - 1) * LFunction (1 : DirichletCharacter ℂ k) w)
      (1 * LFunction (1 : DirichletCharacter ℂ k) s +
        (s - 1) * deriv (LFunction (1 : DirichletCharacter ℂ k)) s) s :=
    ((hasDerivAt_id s).sub_const 1).mul
      (differentiableAt_LFunction 1 s (Or.inl hs)).hasDerivAt
  rw [hev.deriv_eq, hd.deriv, trivReg_eq hs]
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp
  ring
lemma log_mul_le_mul_rpow {k: ℝ} (hk: 1 ≤ k) (t: ℝ) :
    Real.log (k * (|t| + 3)) ≤ 6 * k * (1 + |t|) ^ (1 / 2 : ℝ) := by
  have h₁ := one_add_log_le_rpow t
  have h₂ : Real.log k ≤ k := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h₃ : 1 ≤ (1 + |t|) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith [abs_nonneg t])
    (by norm_num)
  rw [Real.log_mul (by linarith) (by linarith [abs_nonneg t])]
  nlinarith
theorem exists_norm_logDeriv_le_left: ∃ A: ℝ, ∀ (k: ℕ) [NeZero k]
    (χ : DirichletCharacter ℂ k) (t : ℝ),
    ‖deriv (LFunction χ) (15 / 16 + t * I) / LFunction χ (15 / 16 + t * I)‖ ≤
      A * k * (1 + |t|) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := norm_logDeriv_LFunction_le
  obtain ⟨C₂, hC₂⟩ := norm_LFunction_le_poly
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (1 : ℂ) 1).exists_bound_of_continuousOn
    differentiable_zetaReg.continuous.continuousOn
  set A₁ := 8832 * 2 * (36 * |C₂| + |M₀| + 1) + 16
  refine ⟨6 * |C₁| + 8832 * 16 + A₁, fun k _ χ t ↦ ?_⟩
  set s : ℂ := 15 / 16 + t * I
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (NeZero.pos k)
  have hr : 1 ≤ (1 + |t|) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith [abs_nonneg t])
    (by norm_num)
  have hre : s.re = 15 / 16 := by simp [s]
  have him : s.im = t := by simp [s]
  have hA₁ : 0 ≤ A₁ := by positivity
  by_cases hfar : 1 ≤ ‖s - 1‖
  ·
    have h := hC₁ k χ s (by rw [hre]) (by rw [hre]; norm_num) hfar
    rw [him] at h
    have hlog := log_mul_le_mul_rpow hk t
    have hlog₀ : 0 ≤ Real.log (k * (|t| + 3)) :=
      Real.log_nonneg (by nlinarith [abs_nonneg t])
    calc _ ≤ C₁ * Real.log (k * (|t| + 3)) := h
      _ ≤ |C₁| * (6 * k * (1 + |t|) ^ (1 / 2 : ℝ)) :=
          mul_le_mul (le_abs_self _) hlog hlog₀ (abs_nonneg _)
      _ ≤ (6 * |C₁| + 8832 * 16 + A₁) * k * (1 + |t|) ^ (1 / 2 : ℝ) := by
          have : 0 ≤ (8832 * 16 + A₁) * k * (1 + |t|) ^ (1 / 2 : ℝ) := by positivity
          nlinarith
  have ht : |t| ≤ 1 := by
    have := abs_im_le_norm (s - 1)
    rw [sub_im, him, one_im, sub_zero] at this
    linarith
  have hs₁ : s ≠ 1 := fun h ↦ by rw [h, one_re] at hre; norm_num at hre
  have hz₁ : 15 / 16 ≤ s.re := hre.ge
  have hz₂ : s.re ≤ 2 := by rw [hre]; norm_num
  have hz : |s.im| ≤ 1 := by rwa [him]
  suffices hnear : ‖deriv (LFunction χ) s / LFunction χ s‖ ≤ (8832 * 16 + A₁) * k by
    calc _ ≤ (8832 * 16 + A₁) * k := hnear
      _ ≤ (6 * |C₁| + 8832 * 16 + A₁) * k * (1 + |t|) ^ (1 / 2 : ℝ) := by
          have : 0 ≤ (8832 * 16 + A₁) * k := by positivity
          have : 0 ≤ 6 * |C₁| * k := by positivity
          nlinarith
  by_cases hχ : χ = 1
  · subst hχ
    have hM : ∀ w : ℂ, 29 / 32 < w.re → w.re < 4 → |w.im| < 3 →
        ‖trivReg k w‖ ≤ (36 * |C₂| + |M₀| + 1) * k := by
      intro w h₁ h₂ h₃
      by_cases hw : ‖w - 1‖ ≤ 1
      · rw [trivReg, norm_mul]
        have hP := norm_prod_one_sub_le (k := k) (s := w) (by linarith)
        have hZ := (hM₀ w (by rwa [mem_closedBall, dist_eq_norm])).trans (le_abs_self M₀)
        calc _ ≤ (k : ℝ) * |M₀| := mul_le_mul hP hZ (norm_nonneg _) (by positivity)
          _ ≤ (36 * |C₂| + |M₀| + 1) * k := by nlinarith [abs_nonneg C₂]
      · have hw₁ : w ≠ 1 := fun h ↦ hw (by simp [h])
        rw [trivReg_eq hw₁, norm_mul]
        have hL := hC₂ k 1 w (by linarith) (by linarith)
        have hn : ‖w - 1‖ ≤ 6 := by
          refine (norm_le_abs_re_add_abs_im _).trans ?_
          rw [sub_re, one_re, sub_im, one_im, sub_zero]
          have := abs_lt.mpr (⟨by linarith, by linarith⟩ : -3 < w.re - 1 ∧ w.re - 1 < 3)
          linarith
        have hL' : ‖LFunction (1 : DirichletCharacter ℂ k) w‖ ≤ |C₂| * k * 6 := by
          refine hL.trans ?_
          have : C₂ * k ≤ |C₂| * k := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          have : 0 ≤ |C₂| * k := by positivity
          nlinarith [abs_nonneg w.im]
        calc _ ≤ 6 * (|C₂| * k * 6) := mul_le_mul hn hL' (norm_nonneg _) (by norm_num)
          _ ≤ (36 * |C₂| + |M₀| + 1) * k := by nlinarith [abs_nonneg M₀, abs_nonneg C₂]
    have hm : ∀ t : ℝ, |t| ≤ 1 → 1 / 2 ≤ ‖trivReg k (2 + t * I)‖ := by
      intro t _
      have hne : (2 + t * I : ℂ) ≠ 1 := fun h ↦ by simpa using congrArg re h
      rw [trivReg_eq hne, norm_mul]
      have h₁ : 1 ≤ ‖(2 + t * I : ℂ) - 1‖ := by
        have := re_le_norm ((2 + t * I : ℂ) - 1)
        simp only [sub_re, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, one_re] at this
        norm_num at this
        linarith
      have h₂ := le_norm_LFunction (1 : DirichletCharacter ℂ k) (s := 2 + t * I) (by simp)
      have hre₂ : (2 + t * I : ℂ).re = 2 := by simp
      rw [hre₂] at h₂
      norm_num at h₂
      nlinarith
    have hB := norm_logDeriv_le_of_near_one (differentiable_trivReg k)
      (fun w hw ↦ trivReg_ne_zero hw) hM hm hz₁ hz₂ hz
    have hL₀ : LFunction (1 : DirichletCharacter ℂ k) s ≠ 0 :=
      LFunction_ne_zero_of_seven_eighths_lt_re 1 (by rw [hre]; norm_num) fun h ↦ hs₁ h.2
    rw [logDeriv_LFunction_one_eq hs₁ hL₀]
    have hinv : ‖1 / (s - 1)‖ ≤ 16 := by
      have h₁ : 1 / 16 ≤ ‖s - 1‖ := by
        have := abs_re_le_norm (s - 1)
        rw [sub_re, hre, one_re] at this
        norm_num at this
        linarith
      rw [norm_div, norm_one]
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hlog : Real.log (2 * ((36 * |C₂| + |M₀| + 1) * k)) ≤ 2 * ((36 * |C₂| + |M₀| + 1) * k) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc _ ≤ ‖deriv (trivReg k) s / trivReg k s‖ + ‖1 / (s - 1)‖ := norm_sub_le _ _
      _ ≤ 8832 * (2 * ((36 * |C₂| + |M₀| + 1) * k)) + 16 := by linarith
      _ ≤ (8832 * 16 + A₁) * k := by
          have : (16 : ℝ) ≤ 16 * k := by linarith
          simp only [A₁]
          nlinarith
  ·
    have hM : ∀ w : ℂ, 29 / 32 < w.re → w.re < 4 → |w.im| < 3 →
        ‖LFunction χ w‖ ≤ 8 * k := by
      intro w h₁ h₂ h₃
      refine (norm_LFunction_le_of_ne_one hχ (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      have hn : ‖w‖ ≤ 7 := by
        refine (norm_le_abs_re_add_abs_im _).trans ?_
        rw [abs_of_pos (by linarith)]
        linarith
      nlinarith
    have hm : ∀ t : ℝ, |t| ≤ 1 → 1 / 2 ≤ ‖LFunction χ (2 + t * I)‖ := by
      intro t _
      have h₂ := le_norm_LFunction χ (s := 2 + t * I) (by simp)
      have hre₂ : (2 + t * I : ℂ).re = 2 := by simp
      rw [hre₂] at h₂
      norm_num at h₂
      linarith
    have hB := norm_logDeriv_le_of_near_one (differentiable_LFunction hχ)
      (fun w hw ↦ LFunction_ne_zero_of_seven_eighths_lt_re χ hw fun h ↦ hχ h.1) hM hm hz₁ hz₂ hz
    have hlog : Real.log (2 * (8 * k)) ≤ 2 * (8 * k) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc _ ≤ 8832 * Real.log (2 * (8 * k)) := hB
      _ ≤ 8832 * (2 * (8 * k)) := by linarith
      _ ≤ (8832 * 16 + A₁) * k := by nlinarith
end NearOne
section Smoothed
open Complex ArithmeticFunction DirichletCharacter
lemma vIntegral_eq_rectangleIntegral (F: ℂ → ℂ) (U: ℝ) :
    VIntegral F 2 (-U) U = RectangleIntegral F (15 / 16 - U * I) (2 + U * I) -
      HIntegral F (15 / 16) 2 (-U) + HIntegral F (15 / 16) 2 U +
        VIntegral F (15 / 16) (-U) U := by
  simp only [RectangleIntegral, sub_re, add_re, sub_im, add_im, mul_re, mul_im, ofReal_re,
    ofReal_im, I_re, I_im]
  norm_num
  abel
lemma differentiableOn_kernel {x: ℝ} (hx: 0 < x) :
    DifferentiableOn ℂ (fun s : ℂ ↦ (x : ℂ) ^ s / (s * (s + 1))) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs₀ : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hs₁ : s + 1 ≠ 0 := fun h ↦ by
    have := congrArg re h
    simp at this hs
    linarith
  have h₁ : DifferentiableAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) s :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  have h₂ : DifferentiableAt ℂ (fun s : ℂ ↦ s * (s + 1)) s := by fun_prop
  exact (h₁.div h₂ (mul_ne_zero hs₀ hs₁)).differentiableWithinAt
lemma rectangle_subset_re_gt (U: ℝ) :
    Rectangle (15 / 16 - U * I) (2 + U * I) ⊆ {s : ℂ | 7 / 8 < s.re} := by
  intro s hs
  rw [Rectangle, mem_reProdIm] at hs
  have h := hs.1
  simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im] at h
  norm_num [Set.uIcc_of_le] at h
  exact lt_of_lt_of_le (show (7 / 8 : ℝ) < 15 / 16 by norm_num) h.1
theorem rectangleIntegral_perronIntegrand {k: ℕ} [NeZero k] (χ: DirichletCharacter ℂ k)
    {x : ℝ} (hx : 0 < x) {U : ℝ} (hU : 0 < U) :
    RectangleIntegral (perronIntegrand χ x) (15 / 16 - U * I) (2 + U * I) =
      if χ = 1 then 2 * Real.pi * I * (x / 2) else 0 := by
  set K : ℂ → ℂ := fun s ↦ (x : ℂ) ^ s / (s * (s + 1))
  have hKd := differentiableOn_kernel hx
  have hKΩ : ∀ s : ℂ, 7 / 8 < s.re → DifferentiableAt ℂ K s := fun s hs ↦
    hKd.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
      (show (0 : ℝ) < s.re by linarith))
  split_ifs with hχ
  · subst hχ
    set g := trivReg k
    have hg := differentiable_trivReg k
    set H : ℂ → ℂ := fun s ↦ -(deriv g s / g s) * K s + dslope K 1 s
    have hre : (15 / 16 - U * I : ℂ).re ≤ (2 + U * I : ℂ).re := by simp; norm_num
    have him : (15 / 16 - U * I : ℂ).im ≤ (2 + U * I : ℂ).im := by simp; linarith
    have hnhds : Rectangle (15 / 16 - U * I) (2 + U * I) ∈ nhds (1 : ℂ) := by
      rw [rectangle_mem_nhds_iff, mem_reProdIm, Set.uIoo_of_le hre, Set.uIoo_of_le him]
      simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, sub_im, add_im,
        mul_im, one_re, one_im]
      norm_num
      exact hU
    have hH : HolomorphicOn H (Rectangle (15 / 16 - U * I) (2 + U * I)) := by
      intro s hs
      have hs' : 7 / 8 < s.re := rectangle_subset_re_gt U hs
      have hdg : DifferentiableAt ℂ (deriv g) s := ((hg.analyticAt s).deriv).differentiableAt
      have hslope : DifferentiableAt ℂ (dslope K 1) s := by
        have h₁ : {s : ℂ | 0 < s.re} ∈ nhds (1 : ℂ) :=
          (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
        exact ((differentiableOn_dslope h₁).mpr hKd).differentiableAt
          ((isOpen_lt continuous_const continuous_re).mem_nhds
            (show (0 : ℝ) < s.re by linarith))
      exact (((hdg.div (hg s) (trivReg_ne_zero hs')).neg.mul (hKΩ s hs')).add
        hslope).differentiableWithinAt
    have hpart : Set.EqOn (perronIntegrand (1 : DirichletCharacter ℂ k) x - fun s ↦ K 1 / (s - 1)) H
        (Rectangle (15 / 16 - U * I) (2 + U * I) \ {1}) := by
      intro s ⟨hs, hs₁⟩
      have hs' : 7 / 8 < s.re := rectangle_subset_re_gt U hs
      have hs₁' : s ≠ 1 := hs₁
      have hL : LFunction (1 : DirichletCharacter ℂ k) s ≠ 0 :=
        LFunction_ne_zero_of_seven_eighths_lt_re 1 hs' fun h ↦ hs₁' h.2
      have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs₁'
      simp only [Pi.sub_apply, perronIntegrand, H, logDeriv_LFunction_one_eq hs₁' hL,
        dslope_of_ne _ hs₁', slope_def_field]
      change -(deriv g s / g s - 1 / (s - 1)) * K s - K 1 / (s - 1) = _
      field_simp
      ring
    have h := ResidueTheoremOnRectangleWithSimplePole hre him hnhds hH hpart
    rw [RectangleIntegral', smul_eq_mul] at h
    have hπ : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hK1 : K 1 = x / 2 := by simp [K]; ring
    rw [← hK1, ← h]
    field_simp
  · have hF : HolomorphicOn (perronIntegrand χ x) {s : ℂ | 7 / 8 < s.re} := by
      intro s hs
      have hs' : 7 / 8 < s.re := hs
      have hLd := differentiable_LFunction hχ
      have hdL : DifferentiableAt ℂ (deriv (LFunction χ)) s :=
        ((hLd.analyticAt s).deriv).differentiableAt
      have hL : LFunction χ s ≠ 0 :=
        LFunction_ne_zero_of_seven_eighths_lt_re χ hs' fun h ↦ hχ h.1
      exact ((hdL.div (hLd s) hL).neg.mul (hKΩ s hs')).differentiableWithinAt
    exact hF.vanishesOnRectangle (rectangle_subset_re_gt U)
theorem exists_norm_smoothed_sub_le: ∃ B: ℝ, ∀ (k: ℕ) [NeZero k]
    (χ : DirichletCharacter ℂ k) (x : ℝ), 2 ≤ x → (∀ m : ℕ, (m : ℝ) ≠ x) →
      ‖∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (Λ m : ℂ) * χ m * (1 - m / x) -
          (if χ = 1 then (x : ℂ) / 2 else 0)‖ ≤ B * k * x ^ (15 / 16 : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_verticalIntegral_sub_le
  obtain ⟨C₂, hC₂⟩ := norm_logDeriv_LFunction_le
  obtain ⟨A, hA⟩ := exists_norm_logDeriv_le_left
  set I₀ := ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2) : ℝ)
  have hI₀ : 0 ≤ I₀ := MeasureTheory.integral_nonneg fun t ↦ by positivity
  refine ⟨|C₁| + 12 * |C₂| + 64 * |A| * I₀, ?_⟩
  intro k _ χ x hx hxN
  set U := x ^ 2 with hUdef
  set L := LFunction χ
  set F := perronIntegrand χ x
  set Kx : ℂ → ℂ := fun s ↦ (x : ℂ) ^ s / (s * (s + 1))
  set S := ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (Λ m : ℂ) * χ m * (1 - m / x)
  set P : ℂ := if χ = 1 then (x : ℂ) / 2 else 0
  have hx₀ : 0 < x := by linarith
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (NeZero.pos k)
  have hU : 4 ≤ U := by nlinarith
  have hnormF : ∀ s, ‖F s‖ = ‖deriv L s / L s‖ * ‖Kx s‖ := fun s ↦ by
    simp only [F, perronIntegrand, norm_mul, norm_neg, L, Kx]
  have hR : RectangleIntegral F (15 / 16 - U * I) (2 + U * I) = 2 * Real.pi * I * P := by
    rw [rectangleIntegral_perronIntegrand χ hx₀ (by linarith)]
    split_ifs <;> simp [P, *]
  have hH : ∀ τ ∈ ({U, -U} : Set ℝ), ‖HIntegral F (15 / 16) 2 τ‖ ≤ 6 * |C₂| * k := by
    intro τ hτ
    have hτ₂ : |τ| = U := by
      rcases hτ with rfl | rfl
      · exact abs_of_pos (by linarith)
      · rw [abs_neg]; exact abs_of_pos (by linarith)
    have hlog : Real.log (k * (U + 3)) ≤ 3 * k * U := by
      rw [Real.log_mul (by linarith) (by linarith)]
      have h₁ : Real.log k ≤ k := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h₂ : Real.log (U + 3) ≤ U + 2 :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      nlinarith
    have hpt : ∀ σ ∈ Set.Icc (15 / 16 : ℝ) 2, ‖F (σ + τ * I)‖ ≤ 3 * |C₂| * k := by
      intro σ hσ
      have hre : (σ + τ * I : ℂ).re = σ := by simp
      have him : (σ + τ * I : ℂ).im = τ := by simp
      have hfar : 1 ≤ ‖(σ + τ * I : ℂ) - 1‖ := by
        have := abs_im_le_norm ((σ + τ * I : ℂ) - 1)
        rw [sub_im, him, one_im, sub_zero, hτ₂] at this
        linarith
      have h₁ := hC₂ k χ (σ + τ * I) (by rw [hre]; exact hσ.1) (by rw [hre]; exact hσ.2) hfar
      rw [him, hτ₂] at h₁
      have h₂ : ‖Kx (σ + τ * I)‖ ≤ 1 / U := by
        have h := norm_cpow_div_le_of_im_ne_zero hx₀ (s := σ + τ * I)
          (by rw [him]; intro h; rw [h, abs_zero] at hτ₂; linarith)
        rw [hre, him] at h
        have hxσ : x ^ σ ≤ x ^ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hσ.2
          rwa [Real.rpow_two] at this
        refine h.trans ?_
        rw [← sq_abs τ, hτ₂, hUdef, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hlog₀ : 0 ≤ Real.log (k * (U + 3)) := Real.log_nonneg (by nlinarith)
      rw [hnormF]
      calc ‖deriv L (σ + τ * I) / L (σ + τ * I)‖ * ‖Kx (σ + τ * I)‖
          ≤ (|C₂| * (3 * k * U)) * (1 / U) := by
            refine mul_le_mul (h₁.trans ?_) h₂ (norm_nonneg _) (by positivity)
            exact mul_le_mul (le_abs_self _) hlog hlog₀ (abs_nonneg _)
        _ = 3 * |C₂| * k := by field_simp
    refine (norm_hIntegral_le (by norm_num) hpt).trans ?_
    have : 0 ≤ |C₂| * k := by positivity
    nlinarith
  have hV : ‖VIntegral F (15 / 16) (-U) U‖ ≤ 64 * |A| * k * x ^ (15 / 16 : ℝ) * I₀ := by
    refine norm_vIntegral_le (by linarith) fun t ↦ ?_
    have hs : (((15 / 16 : ℝ) : ℂ) + t * I) = 15 / 16 + t * I := by push_cast; ring
    have h₁ := (hA k χ t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)) (by positivity))
    have hre : (15 / 16 + t * I : ℂ).re = 15 / 16 := by simp
    have him : (15 / 16 + t * I : ℂ).im = t := by simp
    have h₂ := norm_cpow_div_le hx₀ (s := 15 / 16 + t * I) (by rw [hre]; norm_num)
    rw [hre, him] at h₂
    have hu : 0 < 1 + |t| := by positivity
    have h₃ : (1 + |t|) ^ (-(3 / 2) : ℝ) = (1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2 := by
      rw [show (-(3 / 2) : ℝ) = 1 / 2 - (2 : ℕ) by norm_num, Real.rpow_sub hu,
        Real.rpow_natCast]
    rw [hs, hnormF, h₃]
    calc ‖deriv L (15 / 16 + t * I) / L (15 / 16 + t * I)‖ * ‖Kx (15 / 16 + t * I)‖
        ≤ (|A| * k * (1 + |t|) ^ (1 / 2 : ℝ)) * (64 * x ^ (15 / 16 : ℝ) / (1 + |t|) ^ 2) :=
          mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
      _ = 64 * |A| * k * x ^ (15 / 16 : ℝ) * ((1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2) := by
          ring
  have hC : ‖VerticalIntegral F 2 - VIntegral F 2 (-U) U‖ ≤ |C₁| := by
    refine (hC₁ χ (by linarith) (by linarith)).trans ?_
    rw [← hUdef, mul_div_assoc, div_self (by positivity), mul_one]
    exact le_abs_self _
  have hS : VerticalIntegral F 2 = 2 * Real.pi * I * S :=
    verticalIntegral_perronIntegrand χ (by linarith) hxN
  have hsplit : 2 * Real.pi * I * (S - P) = (VerticalIntegral F 2 - VIntegral F 2 (-U) U) +
      (-HIntegral F (15 / 16) 2 (-U) + HIntegral F (15 / 16) 2 U +
        VIntegral F (15 / 16) (-U) U) := by
    rw [vIntegral_eq_rectangleIntegral, hR, hS]
    ring
  have hnorm : ‖2 * Real.pi * I * (S - P)‖ = 2 * Real.pi * ‖S - P‖ := by
    simp [abs_of_pos Real.pi_pos]
  have hle : ‖2 * Real.pi * I * (S - P)‖ ≤
      |C₁| + (6 * |C₂| * k + 6 * |C₂| * k + 64 * |A| * k * x ^ (15 / 16 : ℝ) * I₀) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add hC ?_)
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ?_ (hH U (by simp)))) hV)
    rw [norm_neg]
    exact hH (-U) (by simp)
  have hxr : 1 ≤ x ^ (15 / 16 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h₄ : ‖S - P‖ ≤ 2 * Real.pi * ‖S - P‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.two_le_pi])
  have h₅ : |C₁| ≤ |C₁| * k * x ^ (15 / 16 : ℝ) := by
    have : 1 ≤ k * x ^ (15 / 16 : ℝ) := one_le_mul_of_one_le_of_one_le hk hxr
    nlinarith [abs_nonneg C₁]
  have h₆ : 12 * |C₂| * k ≤ 12 * |C₂| * k * x ^ (15 / 16 : ℝ) := by
    have : 0 ≤ 12 * |C₂| * k := by positivity
    nlinarith
  have h₇ : (|C₁| + 12 * |C₂| + 64 * |A| * I₀) * k * x ^ (15 / 16 : ℝ) =
      |C₁| * k * x ^ (15 / 16 : ℝ) + 12 * |C₂| * k * x ^ (15 / 16 : ℝ) +
        64 * |A| * k * x ^ (15 / 16 : ℝ) * I₀ := by ring
  rw [h₇]
  linarith
end Smoothed
section Unsmoothing
open Complex
lemma norm_sum_sub_sum_sub_le {a: ℕ → ℂ} (ha: ∀ n, ‖a n‖ ≤ Real.log n) {x: ℝ}
    (hx : 0 ≤ x) (h : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, a n * (((x + h : ℝ) : ℂ) - n) -
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x : ℂ) - n) -
          h * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤ h ^ 2 * Real.log (x + h) := by
  have hI : ∀ n, Finset.Icc 1 n = Finset.Ioc 0 n := fun n ↦ by ext; simp; omega
  have hmx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hxm : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  rw [Nat.floor_add_natCast hx, hI, hI]
  generalize ⌊x⌋₊ = m at hmx hxm ⊢
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le m) (Nat.le_add_right m h)]
  have hcancel : ∑ n ∈ Finset.Ioc 0 m, a n * (((x + h : ℝ) : ℂ) - n) -
      ∑ n ∈ Finset.Ioc 0 m, a n * ((x : ℂ) - n) - h * ∑ n ∈ Finset.Ioc 0 m, a n = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    push_cast
    ring
  rw [show ∀ A B C D : ℂ, A + B - C - D = (A - C - D) + B by intros; ring, hcancel, zero_add]
  have hterm : ∀ n ∈ Finset.Ioc m (m + h),
      ‖a n * (((x + h : ℝ) : ℂ) - n)‖ ≤ h * Real.log (x + h) := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ioc.mp hn
    have hn₁' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hn₁
    have hn₂' : (n : ℝ) ≤ m + h := by exact_mod_cast hn₂
    have hn₀ : (0 : ℝ) < n := by linarith
    rw [norm_mul, mul_comm]
    have h₁ : ‖((x + h : ℝ) : ℂ) - n‖ ≤ h := by
      rw [show ((x + h : ℝ) : ℂ) - n = ((x + h - n : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have h₂ : ‖a n‖ ≤ Real.log (x + h) :=
      (ha n).trans (Real.log_le_log hn₀ (by linarith))
    exact mul_le_mul h₁ h₂ (norm_nonneg _) (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]
  exact le_of_eq (by ring)
end Unsmoothing
end PNT
open Complex PNT
set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem sum_vonMangoldt_mul_char_sub_le: ∃ c > (0: ℝ), ∃ C: ℝ, ∀ (k: ℕ) [NeZero k]
    (χ : DirichletCharacter ℂ k) (y : ℝ), 2 ≤ y →
    ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n -
        (if χ = 1 then (y : ℂ) else 0)‖ ≤ C * (k : ℝ) ^ C * y ^ (1 - c) := by
  obtain ⟨B, hB⟩ := exists_norm_smoothed_sub_le
  set C₀ := 32 * |B| + 520
  refine ⟨1 / 64, by norm_num, C₀, fun k _ χ y hy ↦ ?_⟩
  set a : ℕ → ℂ := fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) * χ n
  have ha : ∀ n, ‖a n‖ ≤ Real.log n := fun n ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
      (DirichletCharacter.norm_le_one χ n)).trans ArithmeticFunction.vonMangoldt_le_log
  set I₁ : ℂ := if χ = 1 then 1 else 0
  have hI₁ : ‖I₁‖ ≤ 1 := by simp only [I₁]; split_ifs <;> simp
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (NeZero.pos k)
  have hy₀ : 0 < y := by linarith
  set r := y ^ (1 / 64 : ℝ) with hr
  have hr₀ : 0 < r := Real.rpow_pos_of_pos hy₀ _
  have hr₁ : 1 ≤ r := Real.one_le_rpow (by linarith) (by norm_num)
  have hpow : ∀ n : ℕ, y ^ ((n : ℝ) / 64) = r ^ n := fun n ↦ by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hy₀.le]
    congr 1
    ring
  have hy64 : y = r ^ 64 := by rw [← hpow 64]; norm_num
  have hy60 : y ^ (15 / 16 : ℝ) = r ^ 60 := by rw [← hpow 60]; norm_num
  have hy62 : y ^ (31 / 32 : ℝ) = r ^ 62 := by rw [← hpow 62]; norm_num
  have hy63 : y ^ (1 - 1 / 64 : ℝ) = r ^ 63 := by rw [← hpow 63]; norm_num
  have hr62 : r ^ 62 ≤ r ^ 63 := pow_le_pow_right₀ hr₁ (by norm_num)
  have hr63 : r ^ 63 ≤ r ^ 64 := pow_le_pow_right₀ hr₁ (by norm_num)
  have hr1 : 1 ≤ r ^ 62 := one_le_pow₀ hr₁
  set m := ⌊y⌋₊
  set x : ℝ := m + 1 / 2
  have hmy : (m : ℝ) ≤ y := Nat.floor_le hy₀.le
  have hym : y < m + 1 := Nat.lt_floor_add_one y
  have hx : 2 ≤ x := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hy)
    simp only [x]
    linarith
  have hxfloor : ⌊x⌋₊ = m := by
    rw [Nat.floor_eq_iff (by linarith)]
    constructor <;> simp only [x] <;> linarith
  set h := ⌈y ^ (31 / 32 : ℝ)⌉₊
  have hh₁ : r ^ 62 ≤ h := hy62 ▸ Nat.le_ceil _
  have hh₂ : (h : ℝ) ≤ 2 * r ^ 62 := by
    have h₁ : (h : ℝ) < y ^ (31 / 32 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (show 0 ≤ y ^ (31 / 32 : ℝ) by positivity)
    rw [hy62] at h₁
    linarith
  have hh₀ : (0 : ℝ) < h := by linarith
  have hhalf : ∀ n : ℕ, ∀ j : ℕ, (n : ℝ) ≠ j + 1 / 2 := by
    intro n j hn
    have : ((2 * n : ℕ) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective this
    omega
  have hxN : ∀ n : ℕ, (n : ℝ) ≠ x := fun n ↦ hhalf n m
  have hxhN : ∀ n : ℕ, (n : ℝ) ≠ x + h := fun n hn ↦ hhalf n (m + h) (by rw [hn]; push_cast; ring)
  have hxh : x + h ≤ 4 * r ^ 64 := by
    simp only [x]
    nlinarith
  have hW : ∀ z : ℝ, 2 ≤ z → (∀ n : ℕ, (n : ℝ) ≠ z) → z ≤ 4 * r ^ 64 →
      ‖∑ n ∈ Finset.Icc 1 ⌊z⌋₊, a n * ((z : ℂ) - n) - I₁ * ((z : ℂ) ^ 2 / 2)‖ ≤
        16 * |B| * k * r ^ 124 := by
    intro z hz hzN hz₄
    have hz₀ : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    have h₁ := hB k χ z hz hzN
    have heq : ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, a n * ((z : ℂ) - n) - I₁ * ((z : ℂ) ^ 2 / 2) =
        (z : ℂ) * (∑ m ∈ Finset.Icc 1 ⌊z⌋₊,
          (ArithmeticFunction.vonMangoldt m : ℂ) * χ m * (1 - m / z) -
            (if χ = 1 then (z : ℂ) / 2 else 0)) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [a]
        field_simp
      · simp only [I₁]
        split_ifs <;> ring
    rw [heq, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hz15 : z ^ (15 / 16 : ℝ) ≤ 4 * r ^ 60 := by
      calc z ^ (15 / 16 : ℝ) ≤ (4 * y) ^ (15 / 16 : ℝ) :=
            Real.rpow_le_rpow (by linarith) (by rw [hy64]; exact hz₄) (by norm_num)
        _ = 4 ^ (15 / 16 : ℝ) * r ^ 60 := by
            rw [Real.mul_rpow (by norm_num) hy₀.le, hy60]
        _ ≤ 4 * r ^ 60 := by
            gcongr
            calc (4 : ℝ) ^ (15 / 16 : ℝ) ≤ 4 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 4 := Real.rpow_one 4
    have h₂ : ‖_‖ ≤ |B| * k * (4 * r ^ 60) :=
      h₁.trans (by gcongr; exact le_abs_self B)
    calc z * ‖_‖ ≤ (4 * r ^ 64) * (|B| * k * (4 * r ^ 60)) :=
          mul_le_mul hz₄ h₂ (norm_nonneg _) (by positivity)
      _ = 16 * |B| * k * r ^ 124 := by ring
  have hWx := hW x hx hxN (by linarith)
  have hWxh := hW (x + h) (by linarith) hxhN hxh
  have hR := norm_sum_sub_sum_sub_le ha (by linarith : (0 : ℝ) ≤ x) h
  have hlog : Real.log (x + h) ≤ 256 * r := by
    have h₁ := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x + h) (by norm_num : (0 : ℝ) < 1 / 64)
    have h₂ : (x + h) ^ (1 / 64 : ℝ) ≤ 4 * r := by
      calc (x + h) ^ (1 / 64 : ℝ) ≤ (4 * y) ^ (1 / 64 : ℝ) :=
            Real.rpow_le_rpow (by linarith) (by rw [hy64]; exact hxh) (by norm_num)
        _ = 4 ^ (1 / 64 : ℝ) * r := by rw [Real.mul_rpow (by norm_num) hy₀.le]
        _ ≤ 4 * r := by
            gcongr
            calc (4 : ℝ) ^ (1 / 64 : ℝ) ≤ 4 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 4 := Real.rpow_one 4
    calc Real.log (x + h) ≤ (x + h) ^ (1 / 64 : ℝ) / (1 / 64) := h₁
      _ ≤ 4 * r / (1 / 64) := by gcongr
      _ = 256 * r := by ring
  set S := ∑ n ∈ Finset.Icc 1 m, a n
  set Wx := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x : ℂ) - n)
  set Wxh := ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, a n * (((x + h : ℝ) : ℂ) - n)
  have hid : (h : ℂ) * (S - I₁ * y) = (Wxh - I₁ * (((x + h : ℝ) : ℂ) ^ 2 / 2)) -
      (Wx - I₁ * ((x : ℂ) ^ 2 / 2)) - (Wxh - Wx - h * S) +
        I₁ * (h * ((x : ℂ) - y + h / 2)) := by
    push_cast
    ring
  have hxy : ‖(x : ℂ) - y + h / 2‖ ≤ 1 / 2 + h / 2 := by
    rw [show (x : ℂ) - y + h / 2 = ((x - y + h / 2 : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_eq_abs, abs_le]
    simp only [x]
    constructor <;> linarith
  have hmain : (h : ℝ) * ‖S - I₁ * y‖ ≤ 32 * |B| * k * r ^ 124 +
      h ^ 2 * (256 * r) + h * (1 / 2 + h / 2) := by
    have h₁ : ‖(h : ℂ) * (S - I₁ * y)‖ = h * ‖S - I₁ * y‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [← h₁, hid]
    have h₂ : ‖I₁ * (h * ((x : ℂ) - y + h / 2))‖ ≤ h * (1 / 2 + h / 2) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc ‖I₁‖ * (h * ‖(x : ℂ) - y + h / 2‖) ≤ 1 * (h * (1 / 2 + h / 2)) := by
            gcongr
        _ = h * (1 / 2 + h / 2) := one_mul _
    have h₃ : ‖Wxh - Wx - h * S‖ ≤ h ^ 2 * (256 * r) := by
      rw [hxfloor] at hR
      refine hR.trans ?_
      gcongr
    have h₄ := norm_add_le ((Wxh - I₁ * (((x + h : ℝ) : ℂ) ^ 2 / 2)) -
      (Wx - I₁ * ((x : ℂ) ^ 2 / 2)) - (Wxh - Wx - h * S)) (I₁ * (h * ((x : ℂ) - y + h / 2)))
    have h₅ := norm_sub_le ((Wxh - I₁ * (((x + h : ℝ) : ℂ) ^ 2 / 2)) -
      (Wx - I₁ * ((x : ℂ) ^ 2 / 2))) (Wxh - Wx - h * S)
    have h₆ := norm_sub_le (Wxh - I₁ * (((x + h : ℝ) : ℂ) ^ 2 / 2)) (Wx - I₁ * ((x : ℂ) ^ 2 / 2))
    linarith
  have hfinal : ‖S - I₁ * y‖ ≤ C₀ * k * r ^ 63 := by
    refine le_of_mul_le_mul_left (hmain.trans ?_) hh₀
    have hB₀ : 0 ≤ |B| * k := by positivity
    have e₁ : 32 * |B| * k * r ^ 124 ≤ h * (32 * |B| * k * r ^ 63) := by
      have : r ^ 124 ≤ r ^ 62 * r ^ 63 := by
        rw [← pow_add]; exact pow_le_pow_right₀ hr₁ (by norm_num)
      calc 32 * |B| * k * r ^ 124 ≤ 32 * |B| * k * (r ^ 62 * r ^ 63) := by gcongr
        _ ≤ 32 * |B| * k * (h * r ^ 63) := by gcongr
        _ = h * (32 * |B| * k * r ^ 63) := by ring
    have e₂ : (h : ℝ) ^ 2 * (256 * r) ≤ h * (512 * r ^ 63) := by
      have : (h : ℝ) * r ≤ 2 * r ^ 63 := by
        calc (h : ℝ) * r ≤ 2 * r ^ 62 * r := by gcongr
          _ = 2 * r ^ 63 := by ring
      nlinarith
    have e₃ : (h : ℝ) * (1 / 2 + h / 2) ≤ h * (2 * r ^ 63) := by
      gcongr
      linarith
    have e₄ : 32 * |B| * k * r ^ 63 + 512 * r ^ 63 + 2 * r ^ 63 ≤ C₀ * k * r ^ 63 := by
      have h₁ : (514 : ℝ) * r ^ 63 ≤ 520 * k * r ^ 63 := by
        have : 0 ≤ r ^ 63 := by positivity
        nlinarith
      have h₂ : C₀ * k * r ^ 63 = 32 * |B| * k * r ^ 63 + 520 * k * r ^ 63 := by
        simp only [C₀]; ring
      linarith
    calc 32 * |B| * k * r ^ 124 + (h : ℝ) ^ 2 * (256 * r) + h * (1 / 2 + h / 2)
        ≤ h * (32 * |B| * k * r ^ 63) + h * (512 * r ^ 63) + h * (2 * r ^ 63) := by
          linarith
      _ = h * (32 * |B| * k * r ^ 63 + 512 * r ^ 63 + 2 * r ^ 63) := by ring
      _ ≤ h * (C₀ * k * r ^ 63) := mul_le_mul_of_nonneg_left e₄ hh₀.le
  have hS : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n -
      (if χ = 1 then (y : ℂ) else 0) = S - I₁ * y := by
    simp only [S, I₁, a, m]
    split_ifs <;> ring
  have hC₀ : 1 ≤ C₀ := by simp only [C₀]; linarith [abs_nonneg B]
  have hkC : (k : ℝ) ≤ (k : ℝ) ^ C₀ := by
    calc (k : ℝ) = (k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (k : ℝ) ^ C₀ := Real.rpow_le_rpow_of_exponent_le hk hC₀
  rw [hS, hy63]
  calc ‖S - I₁ * y‖ ≤ C₀ * k * r ^ 63 := hfinal
    _ ≤ C₀ * (k : ℝ) ^ C₀ * r ^ 63 := by gcongr
end Erdos408
end

section
open scoped BigOperators
noncomputable section
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {P: PrimeGroups}
theorem slotPrimes_eq_val_map {M: ℕ} {g: P.Group}
    (a : Fin M → P.Prime g) (s : Finset (Fin M)) :
    slotPrimes a s = s.val.map (fun i => a i) := by
  unfold slotPrimes
  rw [Finset.sum_eq_multiset_sum]
  have h : s.1.map (fun i => ({a i} : Multiset (P.Prime g)))
      = (s.1.map (fun i => a i)).map (fun p => ({p} : Multiset (P.Prime g))) := by
    rw [Multiset.map_map]
    rfl
  rw [h, Multiset.sum_map_singleton]
theorem activePrimes_eq_slotPrimes_univ {M: ℕ} (a: P.Labels M) (g: P.Group) :
    activePrimes a g = slotPrimes (a g) Finset.univ :=
  rfl
theorem pendingPrimes_translate (delta: ℤ) {g: P.Group} (w: P.Memory g) :
    pendingPrimes (translateMemory delta w) = pendingPrimes w := by
  unfold pendingPrimes translateMemory
  rw [Multiset.map_map]
  have h : ((fun u : P.Particle g => u.1) ∘ translateParticle delta)
      = (fun u : P.Particle g => u.1) := by
    funext u
    rfl
  rw [h]
theorem pendingPrimes_add {g: P.Group} (a b: P.Memory g) :
    pendingPrimes (a + b) = pendingPrimes a + pendingPrimes b :=
  Multiset.map_add _ _ _
theorem pendingPrimes_stored {M: ℕ} {g: P.Group}
    (a : Fin M → P.Prime g) (B : Finset (Fin M)) :
    pendingPrimes (storedMemory (P := P) a B) = slotPrimes a B := by
  unfold pendingPrimes storedMemory
  have hlist : ((B.toList.map (fun i => (⟨a i, 0⟩ : P.Particle g))).map (fun u => u.1))
      = B.toList.map (fun i => a i) := by
    rw [List.map_map]
    rfl
  have hmap : Multiset.map (fun u : P.Particle g => u.1)
      ((B.toList.map (fun i => (⟨a i, 0⟩ : P.Particle g)) : List (P.Particle g)) : Multiset (P.Particle g))
      = ((B.toList.map (fun i => (⟨a i, 0⟩ : P.Particle g))).map (fun u => u.1) : List (P.Prime g)) := by
    rw [Multiset.map_coe]
  rw [hmap, hlist]
  have hcoe : ((B.toList.map (fun i => a i) : List (P.Prime g)) : Multiset (P.Prime g))
      = B.val.map (fun i => a i) := by
    rw [← Multiset.map_coe, Finset.coe_toList]
  rw [hcoe, ← slotPrimes_eq_val_map]
theorem pendingPrimes_delete_add {g: P.Group} (z: P.Memory g)
    (B : Finset (Fin z.card)) :
    pendingPrimes z =
      pendingPrimes (deleteMemoryIndices z B)
        + B.val.map (fun k => (memoryEntry z k).1) := by
  classical
  set f : Fin z.card → P.Prime g := fun k => (memoryEntry z k).1 with hf
  have hsrc : pendingPrimes z = slotPrimes f Finset.univ := by
    have he := memoryEntry_enumeration (P := P) z
    unfold pendingPrimes
    have h1 : z.map (fun u : P.Particle g => u.1)
        = (Finset.univ.val.map (memoryEntry z)).map (fun u : P.Particle g => u.1) := by
      rw [he]
    rw [h1, Multiset.map_map]
    rw [← slotPrimes_eq_val_map]
    rfl
  have hdel : pendingPrimes (deleteMemoryIndices z B) =
      slotPrimes f (Finset.univ \ B) := by
    have hd := deleteMemoryIndices_eq_map (P := P) z B
    unfold pendingPrimes
    rw [hd, Multiset.map_map]
    rw [← slotPrimes_eq_val_map]
    rfl
  have hret : B.val.map (fun k => (memoryEntry z k).1) = slotPrimes f B := by
    rw [slotPrimes_eq_val_map]
  rw [hsrc, hdel, hret]
  exact (Finset.sum_sdiff (Finset.subset_univ B)).symm
theorem promoted_eq_retrieved {M: ℕ} {s: P.MemoryState M}
    (c : TransferChoice s) (g : P.BigGroup)
    (Tact : Fin M → P.Prime g.val)
    (hInj : Function.Injective (c.2.2 g))
    (hRet : ∀ i : {i : Fin M // i ∈ c.2.1 g},
      (memoryEntry (s.2.2 g) (c.2.2 g i)).1 = Tact i.val) :
    slotPrimes Tact (c.2.1 g)
      = (retrievedIndices c g).val.map (fun k => (memoryEntry (s.2.2 g) k).1) := by
  classical
  have hdef : retrievedIndices c g = Finset.univ.image (c.2.2 g) := rfl
  rw [hdef, ← slotPrimes_eq_val_map]
  have hInjOn : Set.InjOn (c.2.2 g) (↑(Finset.univ : Finset {i : Fin M // i ∈ c.2.1 g})) := by
    exact hInj.injOn
  have himage : slotPrimes (fun k : Fin (s.2.2 g).card => (memoryEntry (s.2.2 g) k).1)
      (Finset.univ.image (c.2.2 g))
      = ∑ j : {i : Fin M // i ∈ c.2.1 g},
        ({(memoryEntry (s.2.2 g) (c.2.2 g j)).1} : Multiset (P.Prime g.val)) := by
    unfold slotPrimes
    rw [Finset.sum_image hInjOn]
  rw [himage]
  have hval : (∑ j : {i : Fin M // i ∈ c.2.1 g},
        ({(memoryEntry (s.2.2 g) (c.2.2 g j)).1} : Multiset (P.Prime g.val)))
      = (∑ j : {i : Fin M // i ∈ c.2.1 g},
        ({Tact j.val} : Multiset (P.Prime g.val))) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hRet j]
  rw [hval]
  have hatt : (Finset.univ : Finset {i : Fin M // i ∈ c.2.1 g}) = (c.2.1 g).attach :=
    rfl
  rw [hatt]
  exact (Finset.sum_attach (c.2.1 g) (fun i => ({Tact i} : Multiset (P.Prime g.val)))).symm
theorem EdgeLiveConservationTask_proof: EdgeLiveConservationTask := by
  classical
  intro F P J m A ν forward u s t c hvalid g
  obtain ⟨_, _, hcompat, _, _, hg⟩ := hvalid
  obtain ⟨hStores, hPromMem, hInj, hRetFull, hMemEq⟩ := hg g
  have hRet : ∀ i : {i : Fin (J + F.ell) // i ∈ c.2.1 g},
      (memoryEntry (s.2.2 g) (c.2.2 g i)).1 = t.2.1 g.val i.val := by
    intro i
    exact (hRetFull i).1
  set Shared : Finset (Fin (J + F.ell)) :=
    Finset.univ.filter (ν.shared g.val) with hSharedDef
  set Unshared : Finset (Fin (J + F.ell)) :=
    Finset.univ.filter (fun i => ¬ ν.shared g.val i) with hUnsharedDef
  set Ds : Finset (Fin (J + F.ell)) :=
    unsharedDroppedSlots ν g.val (c.1 g) with hDsDef
  set Dt : Finset (Fin (J + F.ell)) :=
    unsharedDroppedSlots ν g.val (c.2.1 g) with hDtDef
  have hStoresSub : c.1 g ⊆ Unshared := by
    intro i hi
    rw [hUnsharedDef]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hStores i hi).1
  have hPromSub : c.2.1 g ⊆ Unshared := by
    intro i hi
    rw [hUnsharedDef]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hPromMem i hi
  have hDsEq : Unshared \ c.1 g = Ds := by
    rw [hDsDef, hUnsharedDef]
    unfold unsharedDroppedSlots
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hDtEq : Unshared \ c.2.1 g = Dt := by
    rw [hDtDef, hUnsharedDef]
    unfold unsharedDroppedSlots
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hSharedEq : slotPrimes (s.2.1 g.val) Shared
      = slotPrimes (t.2.1 g.val) Shared := by
    show (∑ i ∈ Shared, ({s.2.1 g.val i} : Multiset _))
      = (∑ i ∈ Shared, ({t.2.1 g.val i} : Multiset _))
    apply Finset.sum_congr rfl
    intro i hi
    have hmem : ν.shared g.val i := by
      rw [hSharedDef] at hi
      simpa using (Finset.mem_filter.mp hi).2
    have heq : s.2.1 g.val i = t.2.1 g.val i := hcompat g.val i hmem
    rw [heq]
  have hS_split : slotPrimes (s.2.1 g.val) Shared
        + slotPrimes (s.2.1 g.val) Unshared
      = slotPrimes (s.2.1 g.val) Finset.univ := by
    show (∑ i ∈ Shared, ({s.2.1 g.val i} : Multiset _))
        + (∑ i ∈ Unshared, ({s.2.1 g.val i} : Multiset _))
      = (∑ i ∈ (Finset.univ : Finset (Fin (J + F.ell))),
        ({s.2.1 g.val i} : Multiset _))
    rw [hSharedDef, hUnsharedDef]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hT_split : slotPrimes (t.2.1 g.val) Shared
        + slotPrimes (t.2.1 g.val) Unshared
      = slotPrimes (t.2.1 g.val) Finset.univ := by
    show (∑ i ∈ Shared, ({t.2.1 g.val i} : Multiset _))
        + (∑ i ∈ Unshared, ({t.2.1 g.val i} : Multiset _))
      = (∑ i ∈ (Finset.univ : Finset (Fin (J + F.ell))),
        ({t.2.1 g.val i} : Multiset _))
    rw [hSharedDef, hUnsharedDef]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hS_unshared : slotPrimes (s.2.1 g.val) Unshared
      = slotPrimes (s.2.1 g.val) (c.1 g) + slotPrimes (s.2.1 g.val) Ds := by
    show (∑ i ∈ Unshared, ({s.2.1 g.val i} : Multiset _))
      = (∑ i ∈ c.1 g, ({s.2.1 g.val i} : Multiset _))
        + (∑ i ∈ Ds, ({s.2.1 g.val i} : Multiset _))
    have h : (∑ i ∈ Unshared \ c.1 g, ({s.2.1 g.val i} : Multiset (P.Prime g.val)))
        + (∑ i ∈ c.1 g, ({s.2.1 g.val i} : Multiset (P.Prime g.val)))
        = (∑ i ∈ Unshared, ({s.2.1 g.val i} : Multiset (P.Prime g.val))) :=
      Finset.sum_sdiff hStoresSub
    rw [hDsEq] at h
    rw [add_comm] at h
    exact h.symm.trans (by rw [add_comm])
  have hT_unshared : slotPrimes (t.2.1 g.val) Unshared
      = slotPrimes (t.2.1 g.val) (c.2.1 g) + slotPrimes (t.2.1 g.val) Dt := by
    show (∑ i ∈ Unshared, ({t.2.1 g.val i} : Multiset _))
      = (∑ i ∈ c.2.1 g, ({t.2.1 g.val i} : Multiset _))
        + (∑ i ∈ Dt, ({t.2.1 g.val i} : Multiset _))
    have h : (∑ i ∈ Unshared \ c.2.1 g, ({t.2.1 g.val i} : Multiset (P.Prime g.val)))
        + (∑ i ∈ c.2.1 g, ({t.2.1 g.val i} : Multiset (P.Prime g.val)))
        = (∑ i ∈ Unshared, ({t.2.1 g.val i} : Multiset (P.Prime g.val))) :=
      Finset.sum_sdiff hPromSub
    rw [hDtEq] at h
    rw [add_comm] at h
    exact h.symm.trans (by rw [add_comm])
  have hSP : pendingPrimes (s.2.2 g)
      = pendingPrimes (deleteMemoryIndices (s.2.2 g) (retrievedIndices c g))
        + slotPrimes (t.2.1 g.val) (c.2.1 g) := by
    have hdel := pendingPrimes_delete_add (s.2.2 g) (retrievedIndices c g)
    have hprom := promoted_eq_retrieved c g (t.2.1 g.val) hInj hRet
    rw [← hprom] at hdel
    exact hdel
  have hTP : pendingPrimes (t.2.2 g)
      = pendingPrimes (deleteMemoryIndices (s.2.2 g) (retrievedIndices c g))
        + slotPrimes (s.2.1 g.val) (c.1 g) := by
    rw [hMemEq, pendingPrimes_translate, pendingPrimes_add,
      pendingPrimes_stored]
  have hSA : activePrimes s.2.1 g.val = slotPrimes (s.2.1 g.val) Finset.univ := rfl
  have hTA : activePrimes t.2.1 g.val = slotPrimes (t.2.1 g.val) Finset.univ := rfl
  rw [hSA, hTA]
  rw [← hS_split, ← hT_split, hS_unshared, hT_unshared, hSP, hTP, hSharedEq]
  ac_rfl
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem sum_fin_through {R: Type*} [AddCommMonoid R] (n: ℕ) (f: Fin n → R) (i: Fin n) :
    (∑ j : Fin n, if j.val ≤ i.val then f j else 0) =
      (∑ j : Fin n, if j.val < i.val then f j else 0) + f i := by
  calc
    _ = ∑ j : Fin n, ((if j.val < i.val then f j else 0) + (if j = i then f i else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : j = i
      · subst j; simp
      · have hv : j.val ≠ i.val := fun hv => he (Fin.ext hv)
        by_cases hl : j.val < i.val
        · simp [he, hl, Nat.le_of_lt hl]
        · have hn : ¬ j.val ≤ i.val := by omega
          simp [he, hl, hn]
    _ = _ := by simp [Finset.sum_add_distrib]
theorem finite_multiset_growth (n: ℕ) (initial: Multiset ℕ)
    (before after ghost : Fin (n + 1) → Multiset ℕ) (fresh : Fin n → Multiset ℕ)
    (hzero : before 0 = initial)
    (hghost : ∀ i, after i ≤ before i + ghost i)
    (hedge : ∀ i : Fin n, before i.succ ≤ after i.castSucc + fresh i) :
    ∀ i, before i ≤ initial + (∑ j, if j.val < i.val then ghost j else 0) +
        (∑ e : Fin n, if e.val < i.val then fresh e else 0) ∧
      after i ≤ initial + (∑ j, if j.val ≤ i.val then ghost j else 0) +
        (∑ e : Fin n, if e.val < i.val then fresh e else 0) := by
  have hG (i : Fin n) : (∑ j : Fin (n + 1), if j.val < i.succ.val then ghost j else 0) =
      ∑ j : Fin (n + 1), if j.val ≤ i.castSucc.val then ghost j else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
  have hE (i : Fin n) : (∑ e : Fin n, if e.val < i.succ.val then fresh e else 0) =
      (∑ e : Fin n, if e.val < i.castSucc.val then fresh e else 0) + fresh i := by
    simpa only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff] using sum_fin_through n fresh i
  intro i
  induction i using Fin.induction with
  | zero =>
      constructor
      · simp [hzero]
      · rw [sum_fin_through]
        simpa [hzero] using hghost 0
  | succ i ih =>
      have hb : before i.succ ≤ initial + (∑ j : Fin (n + 1), if j.val < i.succ.val then ghost j else 0) +
          (∑ e : Fin n, if e.val < i.succ.val then fresh e else 0) := by
        calc
          _ ≤ after i.castSucc + fresh i := hedge i
          _ ≤ (initial + (∑ j : Fin (n + 1), if j.val ≤ i.castSucc.val then ghost j else 0) +
              (∑ e : Fin n, if e.val < i.castSucc.val then fresh e else 0)) + fresh i := add_le_add ih.2 (le_refl _)
          _ = _ := by rw [hG, hE]; ac_rfl
      constructor
      · exact hb
      · calc
          _ ≤ before i.succ + ghost i.succ := hghost i.succ
          _ ≤ (initial + (∑ j : Fin (n + 1), if j.val < i.succ.val then ghost j else 0) +
              (∑ e : Fin n, if e.val < i.succ.val then fresh e else 0)) + ghost i.succ := add_le_add hb (le_refl _)
          _ = _ := by rw [sum_fin_through]; ac_rfl
theorem groupLivePrimes_nodup {M: ℕ} (s: P.MemoryState M) (hs: (liveValues s).Nodup)
    (g : P.BigGroup) : (groupLivePrimes s g).Nodup := by
  have hg : (groupLivePrimes s g).map Subtype.val ≤ liveValues s := by
    unfold liveValues
    exact Finset.single_le_sum (f := fun h => (groupLivePrimes s h).map Subtype.val)
      (fun _ _ => zero_le) (Finset.mem_univ g)
  exact Multiset.Nodup.of_map Subtype.val (Multiset.nodup_of_le hg hs)
theorem big_live_structure {M: ℕ} (s: P.MemoryState M) (hs: (liveValues s).Nodup) (g: P.BigGroup) :
    Function.Injective (s.2.1 g.val) ∧ (pendingPrimes (s.2.2 g)).Nodup ∧
      Disjoint (activePrimes s.2.1 g.val) (pendingPrimes (s.2.2 g)) := by
  have hg := Multiset.nodup_add.mp (groupLivePrimes_nodup s hs g)
  refine ⟨?_, hg.2⟩
  have ha : ((Finset.univ : Finset (Fin M)).val.map (s.2.1 g.val)).Nodup := by
    rw [← sum_singletons_eq_map]
    exact hg.1
  intro i j he
  exact Multiset.inj_on_of_nodup_map ha i (Finset.mem_univ i) j (Finset.mem_univ j) he
namespace MemoryHistory
variable {A: Model F P J m} {n: ℕ} (H: MemoryHistory A n)
theorem initial_liveValues (hH: H.Valid): liveValues (H.before 0) = H.initialBirthValues := by
  simp only [liveValues, groupLivePrimes, hH.1, pendingPrimes, Multiset.map_zero, add_zero,
    activePrimes, multiset_map_sum, Multiset.map_singleton, initialBirthValues]
theorem liveValues_le_births (hTask: EdgeLiveConservationTask) (hH: H.Valid) (i: Fin (n + 1)) :
    liveValues (H.before i) ≤ H.birthValues ∧ liveValues (H.after i) ≤ H.birthValues := by
  have he := finite_multiset_growth n H.initialBirthValues
    (fun i => liveValues (H.before i)) (fun i => liveValues (H.after i))
    H.ghostBirthValues H.freshBirthValues (H.initial_liveValues hH)
    (H.ghost_liveValues_le hH) (H.edge_liveValues_le hTask hH) i
  have hg₁ : (∑ j : Fin (n + 1), if j.val < i.val then H.ghostBirthValues j else 0) ≤
      ∑ j, H.ghostBirthValues j := by
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> simp
  have hg₂ : (∑ j : Fin (n + 1), if j.val ≤ i.val then H.ghostBirthValues j else 0) ≤
      ∑ j, H.ghostBirthValues j := by
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> simp
  have hf : (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0) ≤
      ∑ e, H.freshBirthValues e := by
    apply Finset.sum_le_sum
    intro e _
    split_ifs <;> simp
  exact ⟨he.1.trans (add_le_add (add_le_add (le_refl _) hg₁) hf),
    he.2.trans (add_le_add (add_le_add (le_refl _) hg₂) hf)⟩
theorem liveValues_nodup (hTask: EdgeLiveConservationTask) (hH: H.Valid) (hd: H.DistinctBirths)
    (i : Fin (n + 1)) : (liveValues (H.before i)).Nodup ∧ (liveValues (H.after i)).Nodup :=
  ⟨Multiset.nodup_of_le (H.liveValues_le_births hTask hH i).1 hd,
    Multiset.nodup_of_le (H.liveValues_le_births hTask hH i).2 hd⟩
theorem big_active_injective (hTask: EdgeLiveConservationTask) (hH: H.Valid) (hd: H.DistinctBirths)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    Function.Injective ((H.before i).2.1 g.val) ∧ Function.Injective ((H.after i).2.1 g.val) :=
  ⟨(big_live_structure (H.before i) (H.liveValues_nodup hTask hH hd i).1 g).1,
    (big_live_structure (H.after i) (H.liveValues_nodup hTask hH hd i).2 g).1⟩
theorem liveValues_nodup_of_distinct (hH: H.Valid) (hd: H.DistinctBirths) (i: Fin (n + 1)) :
    (liveValues (H.before i)).Nodup ∧ (liveValues (H.after i)).Nodup :=
  H.liveValues_nodup EdgeLiveConservationTask_proof hH hd i

end MemoryHistory
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
structure ResiduePath (A : Model F P J m) (n : ℕ) where
  labels : Fin (n + 1) → P.Labels (J + F.ell)
  sourcePerm : Fin n → P.Permutations (J + F.ell)
  targetPerm : Fin n → P.Permutations (J + F.ell)
  pattern : Fin n → Fin A.patternCount
  free : Fin n → P.Aux J
instance (A : Model F P J m) (n : ℕ) : Fintype (ResiduePath A n) := by
  classical
  exact Fintype.ofEquiv
    ((Fin (n + 1) → P.Labels (J + F.ell)) ×
      (Fin n → P.Permutations (J + F.ell)) ×
      (Fin n → P.Permutations (J + F.ell)) ×
      (Fin n → Fin A.patternCount) × (Fin n → P.Aux J))
    { toFun := fun v => ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2⟩
      invFun := fun Q => ⟨Q.labels, Q.sourcePerm, Q.targetPerm, Q.pattern, Q.free⟩
      left_inv := fun v => by rcases v with ⟨a, b, c, d, e⟩; rfl
      right_inv := fun Q => by cases Q; rfl }
namespace ResiduePath
variable {A: Model F P J m} {n: ℕ} (Q: ResiduePath A n)
def source (i: Fin n): P.Labels (J + F.ell) := P.act (Q.sourcePerm i) (Q.labels i.castSucc)
def target (i: Fin n): P.Labels (J + F.ell) := P.act (Q.targetPerm i) (Q.labels i.succ)
def step (i: Fin n): ℤ := edgeDelta A (A.pattern (Q.pattern i)) (edgeForward i) (Q.source i) (Q.free i)
def offset (i: Fin (n + 1)): ℤ := ∑ e: Fin n, if e.val < i.val then Q.step e else 0
def active (i: Fin (n + 1)): Finset ℕ :=
  Finset.univ.biUnion (fun g : P.Group => Finset.univ.image (fun h => (Q.labels i g h).val))
def Valid: Prop :=
  (∀ i g, Function.Injective (Q.labels i g)) ∧
  (∀ i, (A.pattern (Q.pattern i)).compatible (Q.source i) (Q.target i) ∧
    (A.pattern (Q.pattern i)).ban (Q.source i) (Q.target i) (Q.free i))
def edgeCoefficient (theta: ℝ) (i: Fin n): ℂ :=
  let ν := A.pattern (Q.pattern i)
  let D := ν.D (Q.source i) (Q.free i)
  let uBig : P.BigAux J := fun g => Q.free i g.val
  let z := ν.coefficient (P.restrictBig (Q.source i)) (P.restrictBig (Q.target i)) uBig *
    imaginaryPower D A.zeta
  let zr := star (ν.coefficient (P.restrictBig (Q.target i)) (P.restrictBig (Q.source i)) uBig *
    imaginaryPower D A.zeta)
  (edgeSymmetryFactor P (J + F.ell) * ν.auxMass (Q.free i) * ν.physicalTargetMass : ℝ) *
    (if edgeForward i then z else zr) * phase (theta * (Q.step i : ℝ))
def Weight (theta: ℝ): ℂ :=
  (P.markMass (J + F.ell) : ℂ) * (∏ i, Q.edgeCoefficient theta i) *
    (P.residueExpectation n (visitQ F.q n) Q.offset Q.active : ℂ)
theorem offset_zero: Q.offset 0 = 0 := by
  simp [offset]
theorem active_subset (i: Fin (n + 1)): Q.active i ⊆ P.allPrimes := by
  intro p hp
  obtain ⟨g, _, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, (Q.labels i g h).property⟩
theorem active_card_le (i: Fin (n + 1)): (Q.active i).card ≤ (J + F.ell) * P.count := by
  calc
    _ ≤ ∑ g : P.Group, (Finset.univ.image (fun h => (Q.labels i g h).val)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _g : P.Group, (J + F.ell) := by
      apply Finset.sum_le_sum
      intro g _
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin (J + F.ell))))
        (f := fun h => (Q.labels i g h).val)
    _ = _ := by simp [PrimeGroups.Group, Nat.mul_comm]
end ResiduePath
def residueExpression (A: Model F P J m) (n: ℕ) (theta: ℝ): ℂ :=
  ∑ Q : ResiduePath A n, if Q.Valid then Q.Weight theta else 0
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem smallPhysical_act_iff {M: ℕ} (y: P.SmallResidues) (π: P.Permutations M) (a: P.Labels M) :
    P.smallPhysical y (P.act π a) ↔ P.smallPhysical y a := by
  constructor
  · intro hs g
    constructor
    · intro i j he
      have he' : (P.act π a) g.val ((π g.val).symm i) = (P.act π a) g.val ((π g.val).symm j) := by
        simpa only [PrimeGroups.act, Equiv.apply_symm_apply] using he
      exact (π g.val).symm.injective ((hs g).1 he')
    · intro i
      have he : (P.act π a) g.val ((π g.val).symm i) = a g.val i := by
        simp [PrimeGroups.act]
      exact Eq.mp (congrArg (fun p : P.Prime g.val => y g p = 0) he)
        ((hs g).2 ((π g.val).symm i))
  · intro hs g
    exact ⟨(hs g).1.comp (π g.val).injective, fun i => (hs g).2 (π g.val i)⟩
theorem translateSmallResidues_zero (y: P.SmallResidues): translateSmallResidues 0 y = y := by
  funext g p
  simp [translateSmallResidues]
theorem translateSmallResidues_add (delta epsilon: ℤ) (y: P.SmallResidues) :
    translateSmallResidues (delta + epsilon) y =
      translateSmallResidues epsilon (translateSmallResidues delta y) := by
  funext g p
  simp only [translateSmallResidues, Int.cast_add, add_assoc]
theorem residuePath_offset_succ {A: Model F P J m} {n: ℕ} (Q: ResiduePath A n) (i: Fin n) :
    Q.offset i.succ = Q.offset i.castSucc + Q.step i := by
  simpa only [ResiduePath.offset, Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff] using
    sum_fin_through n Q.step i
namespace MemoryHistory
variable {A: Model F P J m} {n: ℕ} (H: MemoryHistory A n)
def toResiduePath: ResiduePath A n where
  labels := fun i => (H.before i).2.1
  sourcePerm := fun i => (H.edge i).1
  targetPerm := fun i => (H.edge i).2.1
  pattern := fun i => (H.edge i).2.2.1
  free := fun i => (H.edge i).2.2.2.1
theorem smallPhysical_before (hn: 0 < n) (hH: H.Valid) (i: Fin (n + 1)) :
    P.smallPhysical (H.before i).1 (H.before i).2.1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · let e : Fin n := ⟨0, hn⟩
    have hs := (hH.2.2.2 e).1.1
    have hp : P.smallPhysical (H.after 0).1 (H.after 0).2.1 :=
      (smallPhysical_act_iff (H.after 0).1 (H.edge e).1 (H.after 0).2.1).mp hs
    rw [(hH.2.2.1 0).1, (hH.2.2.1 0).2.1]
    exact hp
  · have hs := (hH.2.2.2 j).1.2.1
    exact (smallPhysical_act_iff (H.before j.succ).1 (H.edge j).2.1 (H.before j.succ).2.1).mp hs
theorem toResiduePath_valid (hTask: EdgeLiveConservationTask) (hn: 0 < n)
    (hH : H.Valid) (hd : H.DistinctBirths) : H.toResiduePath.Valid := by
  constructor
  · intro i g
    by_cases hg : P.big g = true
    · exact (H.big_active_injective hTask hH hd i ⟨g, hg⟩).1
    · have hs : P.big g = false := by cases he : P.big g <;> simp_all
      exact (H.smallPhysical_before hn hH i ⟨g, hs⟩).1
  · intro i
    dsimp only [toResiduePath, ResiduePath.source, ResiduePath.target]
    rw [(hH.2.2.1 i.castSucc).2.1]
    exact ⟨(hH.2.2.2 i).1.2.2.1, (hH.2.2.2 i).1.2.2.2.1⟩
theorem toResiduePath_valid_of_distinct (hn: 0 < n) (hH: H.Valid) (hd: H.DistinctBirths) :
    H.toResiduePath.Valid := H.toResiduePath_valid EdgeLiveConservationTask_proof hn hH hd
theorem small_residue_step (hH: H.Valid) (i: Fin n) :
    (H.before i.succ).1 = translateSmallResidues (H.toResiduePath.step i) (H.before i.castSucc).1 := by
  have he := (hH.2.2.2 i).1.2.2.2.2.1
  dsimp only [permuteActive] at he
  rw [← (hH.2.2.1 i.castSucc).1, ← (hH.2.2.1 i.castSucc).2.1] at he
  exact he
theorem small_residue_translation (hH: H.Valid) (i: Fin (n + 1)) :
    (H.before i).1 = translateSmallResidues (H.toResiduePath.offset i) (H.before 0).1 := by
  induction i using Fin.induction with
  | zero => rw [ResiduePath.offset_zero, translateSmallResidues_zero]
  | succ i ih =>
      calc
        _ = translateSmallResidues (H.toResiduePath.step i) (H.before i.castSucc).1 := H.small_residue_step hH i
        _ = translateSmallResidues (H.toResiduePath.step i)
            (translateSmallResidues (H.toResiduePath.offset i.castSucc) (H.before 0).1) :=
          congrArg (translateSmallResidues (H.toResiduePath.step i)) ih
        _ = translateSmallResidues (H.toResiduePath.offset i.castSucc + H.toResiduePath.step i) (H.before 0).1 :=
          (translateSmallResidues_add _ _ _).symm
        _ = _ := by rw [residuePath_offset_succ]
end MemoryHistory
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem multiset_card_sum {α ι: Type*} (s: Finset ι) (f: ι → Multiset α) :
    (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, Multiset.card_add]
theorem group_prime_mem_all (g: P.Group) (p: P.Prime g): p.val ∈ P.allPrimes :=
  Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, p.property⟩
theorem bounded_multiset_finite (α: Type*) [Finite α] (B: ℕ) :
    Finite {z : Multiset α // z.card ≤ B} := by
  classical
  let mk : (Σ b : Fin (B + 1), Fin b.val → α) → {z : Multiset α // z.card ≤ B} :=
    fun v => ⟨(List.ofFn v.2 : Multiset α), by simpa using Nat.le_of_lt_succ v.1.isLt⟩
  apply Finite.of_surjective mk
  intro z
  let v : List.Vector α z.val.card := ⟨z.val.toList, Multiset.length_toList z.val⟩
  refine ⟨⟨⟨z.val.card, Nat.lt_succ_of_le z.property⟩, v.get⟩, ?_⟩
  apply Subtype.ext
  change (List.ofFn v.get : Multiset α) = z.val
  rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]
  exact Multiset.coe_toList z.val
abbrev BoundedMemoryState (P: PrimeGroups) (M B: ℕ) :=
  {s : P.MemoryState M // P.memorySize s ≤ B}
theorem bounded_memoryState_finite (P: PrimeGroups) (M B: ℕ) :
    Finite (BoundedMemoryState P M B) := by
  classical
  let (g : P.BigGroup) : Finite {z : P.Memory g.val // z.card ≤ B} :=
    bounded_multiset_finite (P.Particle g.val) B
  let enc : BoundedMemoryState P M B →
      P.SmallResidues × P.Labels M × ((g : P.BigGroup) → {z : P.Memory g.val // z.card ≤ B}) :=
    fun s => (s.val.1, s.val.2.1, fun g => ⟨s.val.2.2 g, by
      have hg : (s.val.2.2 g).card ≤ P.memorySize s.val := by
        unfold PrimeGroups.memorySize
        exact Finset.single_le_sum (f := fun h => (s.val.2.2 h).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
      exact hg.trans s.property⟩)
  apply Finite.of_injective enc
  intro s t he
  apply Subtype.ext
  have hy : s.val.1 = t.val.1 := congrArg (fun z => z.1) he
  have ha : s.val.2.1 = t.val.2.1 := congrArg (fun z => z.2.1) he
  have hz : s.val.2.2 = t.val.2.2 := by
    funext g
    exact congrArg (fun z => (z.2.2 g).val) he
  exact Prod.ext hy (Prod.ext ha hz)
abbrev BoundedHistoryData (A: Model F P J m) (n B: ℕ) :=
  Σ before : Fin (n + 1) → BoundedMemoryState P (J + F.ell) B,
    Σ after : Fin (n + 1) → BoundedMemoryState P (J + F.ell) B,
      ((i : Fin (n + 1)) → GhostChoice (before i).val (after i).val) ×
        ((i : Fin n) → EdgeChoice A (after i.castSucc).val)
theorem truncated_history_finite (A: Model F P J m) (n B: ℕ) :
    Finite {H : MemoryHistory A n // H.Truncated B} := by
  classical
  let : Finite (BoundedMemoryState P (J + F.ell) B) := bounded_memoryState_finite P _ B
  let : Fintype (BoundedMemoryState P (J + F.ell) B) := Fintype.ofFinite _
  let (s t : P.MemoryState (J + F.ell)) : Fintype (GhostChoice s t) := inferInstance
  let (s : P.MemoryState (J + F.ell)) : Fintype (EdgeChoice A s) := inferInstance
  let : Fintype (BoundedHistoryData A n B) := by
    unfold BoundedHistoryData
    infer_instance
  let mk : BoundedHistoryData A n B → {H : MemoryHistory A n // H.Truncated B} :=
    fun d => ⟨⟨(fun i => (d.1 i).val), (fun i => (d.2.1 i).val), d.2.2.1, d.2.2.2⟩,
      fun i => ⟨(d.1 i).property, (d.2.1 i).property⟩⟩
  apply Finite.of_surjective mk
  intro H
  refine ⟨⟨(fun i => ⟨H.val.before i, (H.property i).1⟩),
    (fun i => ⟨H.val.after i, (H.property i).2⟩), H.val.ghost, H.val.edge⟩, ?_⟩
  apply Subtype.ext
  rfl
namespace MemoryHistory
variable {A: Model F P J m} {n: ℕ} (H: MemoryHistory A n)
theorem ghostBirthValues_card (i: Fin (n + 1)): (H.ghostBirthValues i).card = ghostBirthCount (H.ghost i) := by
  simp [ghostBirthValues, ghostBirthCount]
theorem totalGhostBirths_le_card: H.totalGhostBirths ≤ H.birthValues.card := by
  simp only [birthValues, Multiset.card_add, multiset_card_sum, H.ghostBirthValues_card, totalGhostBirths]
  omega
theorem birthValues_subset_allprimes: H.birthValues ⊆ P.allPrimes.val := by
  intro p hp
  simp only [birthValues, Multiset.mem_add] at hp
  rcases hp with (hp | hp) | hp
  · simp only [initialBirthValues, Multiset.mem_sum, Finset.mem_univ, true_and,
      Multiset.mem_singleton] at hp
    obtain ⟨g, i, rfl⟩ := hp
    exact group_prime_mem_all g.val ((H.before 0).2.1 g.val i)
  · simp only [Multiset.mem_sum, Finset.mem_univ, true_and, ghostBirthValues,
      Multiset.mem_singleton] at hp
    obtain ⟨i, g, h, rfl⟩ := hp
    exact group_prime_mem_all g.val ((H.ghost i).2.2 g h)
  · simp only [Multiset.mem_sum, Finset.mem_univ, true_and, freshBirthValues,
      Multiset.mem_singleton] at hp
    obtain ⟨i, g, h, _, rfl⟩ := hp
    exact group_prime_mem_all g.val ((permuteActive (H.edge i).2.1 (H.before i.succ)).2.1 g.val h)
theorem birthValues_card_le (hH: H.DistinctBirths): H.birthValues.card ≤ P.allPrimes.card := by
  have he : H.birthValues ≤ P.allPrimes.val :=
    (Multiset.le_iff_subset hH).mpr H.birthValues_subset_allprimes
  exact Multiset.card_le_card he
theorem distinct_truncated (hH: H.Valid) (hd: H.DistinctBirths) :
    H.Truncated (P.allPrimes.card + n * ((J + F.ell) * Fintype.card P.BigGroup)) := by
  intro i
  have hb := H.size_le_births_stores hH i
  have ht := H.totalGhostBirths_le_card.trans (H.birthValues_card_le hd)
  have hi : i.val ≤ n := by omega
  have hc := Nat.mul_le_mul_right ((J + F.ell) * Fintype.card P.BigGroup) hi
  constructor <;> omega
theorem valid_distinct_finite (A: Model F P J m) (n: ℕ) :
    Finite {H : MemoryHistory A n // H.Valid ∧ H.DistinctBirths} := by
  classical
  let B := P.allPrimes.card + n * ((J + F.ell) * Fintype.card P.BigGroup)
  let := truncated_history_finite A n B
  let enc : {H : MemoryHistory A n // H.Valid ∧ H.DistinctBirths} →
      {H : MemoryHistory A n // H.Truncated B} :=
    fun H => ⟨H.val, H.val.distinct_truncated H.property.1 H.property.2⟩
  apply Finite.of_injective enc
  intro H K he
  apply Subtype.ext
  exact congrArg (fun z : {H : MemoryHistory A n // H.Truncated B} => z.val) he
end MemoryHistory
theorem distinct_history_hasFiniteSupport {β: Type*} [Zero β]
    (A : Model F P J m) (n : ℕ) (f : MemoryHistory A n → β) :
    Function.HasFiniteSupport (fun H => if H.Valid ∧ H.DistinctBirths then f H else 0) := by
  let : Finite {H : MemoryHistory A n // H.Valid ∧ H.DistinctBirths} :=
    MemoryHistory.valid_distinct_finite A n
  have hf : Set.Finite {H : MemoryHistory A n | H.Valid ∧ H.DistinctBirths} :=
    @Set.toFinite (MemoryHistory A n) {H | H.Valid ∧ H.DistinctBirths}
      (MemoryHistory.valid_distinct_finite A n)
  apply hf.subset
  intro H hH
  change (if H.Valid ∧ H.DistinctBirths then f H else 0) ≠ 0 at hH
  by_contra hn
  exact hH (ite_eq_right hn)


abbrev ValidDistinctHistory (A: Model F P J m) (n: ℕ) :=
  {H : MemoryHistory A n // H.Valid ∧ H.DistinctBirths}
instance (A : Model F P J m) (n : ℕ) : Finite (ValidDistinctHistory A n) :=
  MemoryHistory.valid_distinct_finite A n
instance (A : Model F P J m) (n : ℕ) : Fintype (ValidDistinctHistory A n) := Fintype.ofFinite _
theorem distinctMemoryExpression_eq_finite_sum (A: Model F P J m) (n: ℕ) (rho theta: ℝ) :
    distinctMemoryExpression A n rho theta = ∑ H : ValidDistinctHistory A n, H.val.Weight rho theta := by
  have hs : Function.support (fun H : MemoryHistory A n =>
      if H.Valid ∧ H.DistinctBirths then H.Weight rho theta else 0) ⊆
      {H | H.Valid ∧ H.DistinctBirths} := by
    intro H hH
    change (if H.Valid ∧ H.DistinctBirths then H.Weight rho theta else 0) ≠ 0 at hH
    by_contra hn
    exact hH (ite_eq_right hn)
  unfold distinctMemoryExpression
  rw [← tsum_subtype_eq_of_support_subset hs]
  change (∑' H : ValidDistinctHistory A n,
    if H.val.Valid ∧ H.val.DistinctBirths then H.val.Weight rho theta else 0) = _
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro H _
  exact ite_eq_left H.property
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
namespace MemoryHistory
variable {A: Model F P J m} {n: ℕ} (H: MemoryHistory A n)
def birthBound (_H: MemoryHistory A n): ℕ := P.allPrimes.card + n * ((J + F.ell) * Fintype.card P.BigGroup)
def birthOffset: BirthAddress P (J + F.ell) n H.birthBound → ℤ
  | .inl _ => 0
  | .inr (.inl (i, _, _)) => H.toResiduePath.offset i.succ
  | .inr (.inr (i, _, _)) => H.toResiduePath.offset i
def anchorOffset (p: ℕ): ℤ :=
  if h : ∃ a : BirthAddress P (J + F.ell) n H.birthBound,
      H.addressPerformed H.birthBound a ∧ H.addressValue H.birthBound a = p then
    H.birthOffset (Classical.choose h)
  else 0
theorem anchorOffset_eq_birth (hH: H.Valid) (hd: H.DistinctBirths)
    (a : BirthAddress P (J + F.ell) n H.birthBound) (p : ℕ)
    (ha : H.addressPerformed H.birthBound a) (hp : H.addressValue H.birthBound a = p) :
    H.anchorOffset p = H.birthOffset a := by
  have hx : ∃ a : BirthAddress P (J + F.ell) n H.birthBound,
      H.addressPerformed H.birthBound a ∧ H.addressValue H.birthBound a = p := ⟨a, ha, hp⟩
  rw [anchorOffset, dite_eq_left hx]
  have hs := Classical.choose_spec hx
  have ht : H.Truncated H.birthBound := H.distinct_truncated hH hd
  have hi := (H.distinctBirths_iff_addresses H.birthBound ht).mp hd
  have he : Classical.choose hx = a := hi
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) (hs.2.trans hp.symm)
  exact congrArg H.birthOffset he
theorem anchorOffset_initial (hH: H.Valid) (hd: H.DistinctBirths) (g: P.BigGroup) (i: Fin (J + F.ell)) :
    H.anchorOffset ((H.before 0).2.1 g.val i).val = 0 :=
  H.anchorOffset_eq_birth hH hd (.inl (g, i)) _ True.intro rfl
def AnchorInvariant (i: Fin (n + 1)) (s: P.MemoryState (J + F.ell)): Prop :=
  (∀ g : P.BigGroup, ∀ j : Fin (J + F.ell),
    (H.toResiduePath.offset i : ZMod (s.2.1 g.val j).val) =
      (H.anchorOffset (s.2.1 g.val j).val : ZMod (s.2.1 g.val j).val)) ∧
  (∀ g : P.BigGroup, ∀ z ∈ s.2.2 g,
    z.2 = ((H.toResiduePath.offset i - H.anchorOffset z.1.val : ℤ) : ZMod z.1.val))
theorem anchorInvariant_initial (hH: H.Valid) (hd: H.DistinctBirths): H.AnchorInvariant 0 (H.before 0) := by
  constructor
  · intro g j
    rw [ResiduePath.offset_zero, H.anchorOffset_initial hH hd]
  · intro g z hz
    rw [hH.1 g] at hz
    have hz' : False := by simp at hz
    exact hz'.elim
end MemoryHistory
def HistoryAnchorTask: Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (H : MemoryHistory A n), H.Valid → H.DistinctBirths →
      ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i)
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
abbrev PrimeSpan (n: ℕ) := Option (Fin (n + 1) × Fin (n + 1))
namespace ResiduePath
variable {A: Model F P J m} {n: ℕ} (Q: ResiduePath A n)
def activeVisits (g: P.BigGroup) (p: P.Prime g.val): Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i => ∃ j : Fin (J + F.ell), Q.labels i g.val j = p)
def spanValid (g: P.BigGroup) (p: P.Prime g.val): PrimeSpan n → Prop
  | none => Q.activeVisits g p = ∅
  | some (birth, stop) =>
      birth ≤ stop ∧ (Q.activeVisits g p = ∅ → birth < stop) ∧
      (∀ i ∈ Q.activeVisits g p, birth ≤ i ∧ i ≤ stop) ∧
      ((Q.offset stop - Q.offset birth : ℤ) : ZMod p.val) = 0 ∧
      (∀ i ∈ Q.activeVisits g p, ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0)
def pendingBefore (g: P.BigGroup) (p: P.Prime g.val) (span: PrimeSpan n) (i: Fin (n + 1)): Prop :=
  match span with
  | none => False
  | some (birth, stop) => birth < i ∧ i ≤ stop ∧ i ∉ Q.activeVisits g p
def pendingAfter (g: P.BigGroup) (p: P.Prime g.val) (span: PrimeSpan n) (i: Fin (n + 1)): Prop :=
  match span with
  | none => False
  | some (birth, stop) => birth ≤ i ∧ i < stop ∧ i ∉ Q.activeVisits g p
def ghostBirthAt (g: P.BigGroup) (p: P.Prime g.val) (span: PrimeSpan n) (i: Fin (n + 1)): Prop :=
  match span with
  | none => False
  | some (birth, _) => birth = i ∧ i ∉ Q.activeVisits g p
def ghostStopAt (g: P.BigGroup) (p: P.Prime g.val) (span: PrimeSpan n) (i: Fin (n + 1)): Prop :=
  match span with
  | none => False
  | some (_, stop) => stop = i ∧ i ∉ Q.activeVisits g p
def spanAnchor: PrimeSpan n → ℤ
  | none => 0
  | some (birth, _) => Q.offset birth
def activeRunStarts (g: P.BigGroup) (p: P.Prime g.val): Finset (Fin (n + 1)) :=
  (Q.activeVisits g p).filter (fun i => ¬ ∃ j ∈ Q.activeVisits g p, j.val + 1 = i.val)
def spanWeight (g: P.BigGroup) (p: P.Prime g.val) (span: PrimeSpan n): ℝ :=
  match span with
  | none => if Q.activeVisits g p = ∅ then 1 else 0
  | some (birth, stop) =>
      if Q.spanValid g p span then
        (p.val * baselinePrime F n p.val : ℝ)⁻¹ *
        (if birth ∈ Q.activeVisits g p then 1 else -eta F n birth) *
        (if stop ∈ Q.activeVisits g p then 1 else -eta F n stop) *
        ∏ i ∈ Finset.univ.filter (fun i => birth < i ∧ i < stop ∧ i ∉ Q.activeVisits g p),
          (1 - eta F n i * if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 then 1 else 0)
      else 0
end ResiduePath
abbrev LifespanAssignment (P: PrimeGroups) (n: ℕ) := (g: P.BigGroup) → P.Prime g.val → PrimeSpan n
namespace ResiduePath
variable {A: Model F P J m} {n: ℕ} (Q: ResiduePath A n)
def lifespanValid (S: LifespanAssignment P n): Prop := ∀ g p, Q.spanValid g p (S g p)
def memoryBefore (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup): P.Memory g.val :=
  ∑ p : P.Prime g.val, if Q.pendingBefore g p (S g p) i then
    {(⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)} else 0
def memoryAfter (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup): P.Memory g.val :=
  ∑ p : P.Prime g.val, if Q.pendingAfter g p (S g p) i then
    {(⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)} else 0
def stateBefore (S: LifespanAssignment P n) (y: P.SmallResidues) (i: Fin (n + 1)) :
    P.MemoryState (J + F.ell) :=
  (translateSmallResidues (Q.offset i) y, Q.labels i, Q.memoryBefore S i)
def stateAfter (S: LifespanAssignment P n) (y: P.SmallResidues) (i: Fin (n + 1)) :
    P.MemoryState (J + F.ell) :=
  (translateSmallResidues (Q.offset i) y, Q.labels i, Q.memoryAfter S i)
def pendingBeforePrimes (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup): Finset (P.Prime g.val) :=
  Finset.univ.filter (fun p => Q.pendingBefore g p (S g p) i)
def pendingAfterPrimes (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup): Finset (P.Prime g.val) :=
  Finset.univ.filter (fun p => Q.pendingAfter g p (S g p) i)
def ghostBirthPrimes (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup): Finset (P.Prime g.val) :=
  Finset.univ.filter (fun p => Q.ghostBirthAt g p (S g p) i)
def ghostStopPrimes (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup): Finset (P.Prime g.val) :=
  Finset.univ.filter (fun p => Q.ghostStopAt g p (S g p) i)
theorem memoryBefore_eq_map (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup) :
    Q.memoryBefore S i g = (Q.pendingBeforePrimes S i g).val.map
      (fun p => (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
  rw [memoryBefore, ← Finset.sum_filter, sum_singletons_eq_map]
  rfl
theorem memoryAfter_eq_map (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup) :
    Q.memoryAfter S i g = (Q.pendingAfterPrimes S i g).val.map
      (fun p => (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
  rw [memoryAfter, ← Finset.sum_filter, sum_singletons_eq_map]
  rfl
theorem pendingPrimes_memoryBefore (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup) :
    pendingPrimes (Q.memoryBefore S i g) = (Q.pendingBeforePrimes S i g).val := by
  rw [memoryBefore_eq_map]
  simp only [pendingPrimes, Multiset.map_map]
  exact Multiset.map_id _
theorem pendingPrimes_memoryAfter (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup) :
    pendingPrimes (Q.memoryAfter S i g) = (Q.pendingAfterPrimes S i g).val := by
  rw [memoryAfter_eq_map]
  simp only [pendingPrimes, Multiset.map_map]
  exact Multiset.map_id _
theorem memoryBefore_card (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup) :
    (Q.memoryBefore S i g).card = (Q.pendingBeforePrimes S i g).card := by
  rw [memoryBefore_eq_map, Multiset.card_map]
  rfl
theorem memoryAfter_card (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup) :
    (Q.memoryAfter S i g).card = (Q.pendingAfterPrimes S i g).card := by
  rw [memoryAfter_eq_map, Multiset.card_map]
  rfl
theorem pendingBefore_zero (g: P.BigGroup) (p: P.Prime g.val) (span: PrimeSpan n) :
    ¬ Q.pendingBefore g p span 0 := by
  rcases span with _ | ⟨birth, stop⟩
  · simp [pendingBefore]
  · simp [pendingBefore]
theorem pendingAfter_last (g: P.BigGroup) (p: P.Prime g.val) (span: PrimeSpan n) :
    ¬ Q.pendingAfter g p span (Fin.last n) := by
  rcases span with _ | ⟨birth, stop⟩
  · simp [pendingAfter]
  · intro hs
    have hlt := hs.2.1
    change n < stop.val at hlt
    have hstop := stop.isLt
    omega
theorem memoryBefore_zero (S: LifespanAssignment P n) (g: P.BigGroup): Q.memoryBefore S 0 g = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  exact ite_eq_right (Q.pendingBefore_zero g p (S g p))
theorem memoryAfter_last (S: LifespanAssignment P n) (g: P.BigGroup) :
    Q.memoryAfter S (Fin.last n) g = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  exact ite_eq_right (Q.pendingAfter_last g p (S g p))
theorem coincident_span_active (g: P.BigGroup) (p: P.Prime g.val) (birth stop: Fin (n + 1))
    (hs : Q.spanValid g p (some (birth, stop))) (he : birth = stop) : birth ∈ Q.activeVisits g p := by
  have hn : Q.activeVisits g p ≠ ∅ := by
    intro hn
    have hlt := hs.2.1 hn
    rw [he] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  have hc := hs.2.2.1 i hi
  have hie : i = birth := le_antisymm (he.symm ▸ hc.2) hc.1
  exact hie ▸ hi
theorem ghost_occupancy_update (g: P.BigGroup) (p: P.Prime g.val) (span: PrimeSpan n)
    (hs : Q.spanValid g p span) (i : Fin (n + 1)) :
    ((Q.pendingBefore g p span i ∧ ¬ Q.ghostStopAt g p span i) ∨ Q.ghostBirthAt g p span i) ↔
      Q.pendingAfter g p span i := by
  rcases span with _ | ⟨birth, stop⟩
  · simp [pendingBefore, pendingAfter, ghostStopAt, ghostBirthAt]
  · by_cases hi : i ∈ Q.activeVisits g p
    · simp [pendingBefore, pendingAfter, ghostStopAt, ghostBirthAt, hi]
    · have hord := hs.1
      have hbad : ¬ (birth = stop ∧ birth = i) := by
        rintro ⟨he, rfl⟩
        exact hi (Q.coincident_span_active g p birth stop hs he)
      simp only [pendingBefore, pendingAfter, ghostStopAt, ghostBirthAt, hi, not_false_eq_true, and_true]
      omega
theorem ghostBirthPrimes_subset (S: LifespanAssignment P n) (hS: Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) : Q.ghostBirthPrimes S i g ⊆ Q.pendingAfterPrimes S i g := by
  intro p hp
  have hb := (Finset.mem_filter.mp hp).2
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, (Q.ghost_occupancy_update g p (S g p) (hS g p) i).mp (Or.inr hb)⟩
theorem ghostStopPrimes_subset (S: LifespanAssignment P n) (hS: Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) : Q.ghostStopPrimes S i g ⊆ Q.pendingBeforePrimes S i g := by
  intro p hp
  have hb := (Finset.mem_filter.mp hp).2
  have hs := hS g p
  rcases he : S g p with _ | ⟨birth, stop⟩
  · simp only [he, ghostStopAt] at hb
  · rw [he] at hs hb
    change stop = i ∧ i ∉ Q.activeVisits g p at hb
    obtain ⟨rfl, hnot⟩ := hb
    have hne : birth ≠ stop := by
      intro heq
      exact hnot (heq ▸ Q.coincident_span_active g p birth stop hs heq)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [he]
    exact ⟨lt_of_le_of_ne hs.1 hne, le_refl _, hnot⟩
theorem ghostBirthPrimes_card_le (S: LifespanAssignment P n) (hS: Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) : (Q.ghostBirthPrimes S i g).card ≤ (Q.memoryAfter S i g).card := by
  rw [memoryAfter_card]
  exact Finset.card_le_card (Q.ghostBirthPrimes_subset S hS i g)
end ResiduePath
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {P: PrimeGroups}
theorem pendingPrimes_enumeration {g: P.Group} (z: P.Memory g) :
    pendingPrimes z = (Finset.univ : Finset (Fin z.card)).val.map (fun i => (memoryEntry z i).1) := by
  have he := congrArg pendingPrimes (memoryEntry_enumeration z)
  simpa only [pendingPrimes, Multiset.map_map, Function.comp_def] using he.symm
theorem memoryEntry_mem {g: P.Group} (z: P.Memory g) (i: Fin z.card): memoryEntry z i ∈ z := by
  have he : memoryEntry z i ∈ (Finset.univ : Finset (Fin z.card)).val.map (memoryEntry z) :=
    Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rwa [memoryEntry_enumeration] at he
theorem pendingPrime_mem_iff {g: P.Group} (z: P.Memory g) (p: P.Prime g) :
    p ∈ pendingPrimes z ↔ ∃ i : Fin z.card, (memoryEntry z i).1 = p := by
  rw [pendingPrimes_enumeration]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
theorem memoryEntry_prime_injective {g: P.Group} (z: P.Memory g) (hz: (pendingPrimes z).Nodup) :
    Function.Injective (fun i : Fin z.card => (memoryEntry z i).1) := by
  rw [pendingPrimes_enumeration] at hz
  intro i j he
  exact Multiset.inj_on_of_nodup_map hz i (Finset.mem_univ i) j (Finset.mem_univ j) he
def primeIndex {g: P.Group} (z: P.Memory g) (p: P.Prime g) (hp: p ∈ pendingPrimes z): Fin z.card :=
  Classical.choose ((pendingPrime_mem_iff z p).mp hp)
theorem primeIndex_spec {g: P.Group} (z: P.Memory g) (p: P.Prime g) (hp: p ∈ pendingPrimes z) :
    (memoryEntry z (primeIndex z p hp)).1 = p :=
  Classical.choose_spec ((pendingPrime_mem_iff z p).mp hp)
theorem primeIndex_unique {g: P.Group} (z: P.Memory g) (hz: (pendingPrimes z).Nodup)
    (p : P.Prime g) (hp : p ∈ pendingPrimes z) (i : Fin z.card) (hi : (memoryEntry z i).1 = p) :
    primeIndex z p hp = i :=
  memoryEntry_prime_injective z hz ((primeIndex_spec z p hp).trans hi.symm)

theorem deleteMemoryIndices_filter {g: P.Group} (z: P.Memory g) (R: P.Particle g → Prop) :
    deleteMemoryIndices z (Finset.univ.filter (fun i => R (memoryEntry z i))) =
      z.filter (fun u => ¬ R u) := by
  have hs : (Finset.univ : Finset (Fin z.card)) \ Finset.univ.filter (fun i => R (memoryEntry z i)) =
      Finset.univ.filter (fun i => ¬ R (memoryEntry z i)) := by
    ext i
    simp
  rw [deleteMemoryIndices_eq_map, hs]
  calc
    _ = ((Finset.univ : Finset (Fin z.card)).val.map (memoryEntry z)).filter (fun u => ¬ R u) := by
      rw [Multiset.filter_map]
      rfl
    _ = _ := by rw [memoryEntry_enumeration]
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
namespace ResiduePath
variable {A: Model F P J m} {n: ℕ} (Q: ResiduePath A n)
theorem memoryBefore_member_form (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup)
    (z : P.Particle g.val) (hz : z ∈ Q.memoryBefore S i g) :
    ∃ p ∈ Q.pendingBeforePrimes S i g,
      z = (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val) := by
  have he := Q.memoryBefore_eq_map S i g
  have hm := Eq.mp (congrArg (fun m : P.Memory g.val => z ∈ m) he) hz
  obtain ⟨p, hp, he⟩ := Multiset.mem_map.mp hm
  exact ⟨p, hp, he.symm⟩
def ghostBatchLabels (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup)
    (h : Fin (Q.ghostBirthPrimes S i g).card) : P.Prime g.val :=
  (Q.ghostBirthPrimes S i g).toList.get ⟨h.val, by simp⟩
theorem ghostBatchLabels_enumeration (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup) :
    List.ofFn (Q.ghostBatchLabels S i g) = (Q.ghostBirthPrimes S i g).toList := by
  let v : List.Vector (P.Prime g.val) (Q.ghostBirthPrimes S i g).card :=
    ⟨(Q.ghostBirthPrimes S i g).toList, Finset.length_toList _⟩
  have he : Q.ghostBatchLabels S i g = v.get := by funext h; rfl
  rw [he, ← List.Vector.toList_ofFn, List.Vector.ofFn_get]
  rfl
theorem ghostBatch_eq_map (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup) :
    zeroBirthBatch (Q.ghostBatchLabels S i g) = (Q.ghostBirthPrimes S i g).val.map
      (fun p => (⟨p, 0⟩ : P.Particle g.val)) := by
  unfold zeroBirthBatch
  rw [List.ofFn_comp' (Q.ghostBatchLabels S i g) (fun p => (⟨p, 0⟩ : P.Particle g.val))]
  rw [Q.ghostBatchLabels_enumeration]
  rw [← Multiset.map_coe, Finset.coe_toList]
def ghostTerminationIndices (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup) :
    Finset (Fin (Q.memoryBefore S i g).card) :=
  Finset.univ.filter (fun h => (memoryEntry (Q.memoryBefore S i g) h).1 ∈ Q.ghostStopPrimes S i g)
def reconstructedGhostChoice (S: LifespanAssignment P n) (hS: Q.lifespanValid S)
    (y : P.SmallResidues) (i : Fin (n + 1)) : GhostChoice (Q.stateBefore S y i) (Q.stateAfter S y i) :=
  ⟨Q.ghostTerminationIndices S i,
    ⟨(fun g : P.BigGroup => (⟨(Q.ghostBirthPrimes S i g).card,
      Nat.lt_succ_of_le (Q.ghostBirthPrimes_card_le S hS i g)⟩ : Fin ((Q.memoryAfter S i g).card + 1))),
      Q.ghostBatchLabels S i⟩⟩
theorem ghostStop_residue_zero (S: LifespanAssignment P n) (hS: Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) (p : P.Prime g.val) (hp : p ∈ Q.ghostStopPrimes S i g) :
    ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0 := by
  have hb := (Finset.mem_filter.mp hp).2
  have hs := hS g p
  rcases he : S g p with _ | ⟨birth, stop⟩
  · simp only [he, ghostStopAt] at hb
  · rw [he] at hb hs
    obtain ⟨rfl, _⟩ := hb
    exact hs.2.2.2.1
theorem ghostTerminationIndices_zero (S: LifespanAssignment P n) (hS: Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    Q.ghostTerminationIndices S i g ⊆ zeroMemoryIndices (Q.memoryBefore S i g) := by
  intro h hh
  have hs := (Finset.mem_filter.mp hh).2
  have hm := Q.memoryBefore_member_form S i g (memoryEntry (Q.memoryBefore S i g) h)
    (memoryEntry_mem (Q.memoryBefore S i g) h)
  obtain ⟨p, _, he⟩ := hm
  have hp : p ∈ Q.ghostStopPrimes S i g := by simpa only [he] using hs
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [he]
  exact Q.ghostStop_residue_zero S hS i g p hp
theorem ghost_pending_sets (S: LifespanAssignment P n) (hS: Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    (Q.pendingBeforePrimes S i g \ Q.ghostStopPrimes S i g) ∪ Q.ghostBirthPrimes S i g =
      Q.pendingAfterPrimes S i g := by
  ext p
  simp only [Finset.mem_union, Finset.mem_sdiff, pendingBeforePrimes, pendingAfterPrimes,
    ghostStopPrimes, ghostBirthPrimes, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Q.ghost_occupancy_update g p (S g p) (hS g p) i
theorem ghost_pending_disjoint (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup) :
    Disjoint (Q.pendingBeforePrimes S i g \ Q.ghostStopPrimes S i g) (Q.ghostBirthPrimes S i g) := by
  apply Finset.disjoint_left.mpr
  intro p hp hb
  have hpre := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have hborn := (Finset.mem_filter.mp hb).2
  rcases he : S g p with _ | ⟨birth, stop⟩
  · simp only [he, pendingBefore] at hpre
  · rw [he] at hpre hborn
    obtain ⟨rfl, _⟩ := hborn
    exact lt_irrefl _ hpre.1
theorem ghostBorn_particle_zero (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup)
    (p : P.Prime g.val) (hp : p ∈ Q.ghostBirthPrimes S i g) :
    (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val) = ⟨p, 0⟩ := by
  have hb := (Finset.mem_filter.mp hp).2
  rcases he : S g p with _ | ⟨birth, stop⟩
  · simp only [he, ghostBirthAt] at hb
  · rw [he] at hb
    obtain ⟨rfl, _⟩ := hb
    simp only [spanAnchor, sub_self, Int.cast_zero]
theorem ghostDeleted_eq_map (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup) :
    deleteMemoryIndices (Q.memoryBefore S i g) (Q.ghostTerminationIndices S i g) =
      (Q.pendingBeforePrimes S i g \ Q.ghostStopPrimes S i g).val.map
        (fun p => (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
  let R : P.Particle g.val → Prop := fun z => z.1 ∈ Q.ghostStopPrimes S i g
  have hi : Q.ghostTerminationIndices S i g = Finset.univ.filter
      (fun h => R (memoryEntry (Q.memoryBefore S i g) h)) := by
    ext h
    simp only [ghostTerminationIndices, Finset.mem_filter, Finset.mem_univ, true_and, R]
  have hd := deleteMemoryIndices_filter (P := P) (g := g.val) (Q.memoryBefore S i g) R
  rw [hi]
  calc
    _ = (Q.memoryBefore S i g).filter (fun z => ¬ R z) := by
      convert hd using 1
      · congr 1
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · apply Multiset.ext.mpr
        intro z
        by_cases hz : ¬ R z
        · simp only [Multiset.count_filter, ite_eq_left hz]
        · simp only [Multiset.count_filter, ite_eq_right hz]
    _ = _ := by
      rw [memoryBefore_eq_map, Multiset.filter_map]
      change ((Q.pendingBeforePrimes S i g).filter (fun p => p ∉ Q.ghostStopPrimes S i g)).val.map _ = _
      congr 2
      ext p
      simp
theorem reconstructed_ghost_memory (S: LifespanAssignment P n) (hS: Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    deleteMemoryIndices (Q.memoryBefore S i g) (Q.ghostTerminationIndices S i g) +
      zeroBirthBatch (Q.ghostBatchLabels S i g) = Q.memoryAfter S i g := by
  rw [ghostDeleted_eq_map, ghostBatch_eq_map, memoryAfter_eq_map]
  have hb : (Q.ghostBirthPrimes S i g).val.map (fun p => (⟨p, 0⟩ : P.Particle g.val)) =
      (Q.ghostBirthPrimes S i g).val.map
        (fun p => (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
    apply Multiset.map_congr rfl
    intro p hp
    exact (Q.ghostBorn_particle_zero S i g p hp).symm
  have hu : (Q.pendingBeforePrimes S i g \ Q.ghostStopPrimes S i g).val +
      (Q.ghostBirthPrimes S i g).val = (Q.pendingAfterPrimes S i g).val := by
    rw [← Q.ghost_pending_sets S hS i g, Finset.union_val]
    apply Multiset.add_eq_union_iff_disjoint.mpr
    apply Multiset.disjoint_left.mpr
    intro p hp ht
    exact Finset.disjoint_left.mp (Q.ghost_pending_disjoint S i g) hp ht
  rw [hb, ← Multiset.map_add, hu]
theorem reconstructedGhostChoice_valid (S: LifespanAssignment P n) (hS: Q.lifespanValid S)
    (y : P.SmallResidues) (i : Fin (n + 1)) : ghostChoiceValid (Q.reconstructedGhostChoice S hS y i) := by
  intro g
  exact ⟨Q.ghostTerminationIndices_zero S hS i g, Q.reconstructed_ghost_memory S hS i g⟩
end ResiduePath
end Erdos821.S2Core
end
end

section
open scoped BigOperators
namespace Erdos821.Blueprint.Graph
theorem ghost_factorial (k t: ℕ) :
    (((k + t).factorial : ℝ)⁻¹ * ((k + t).choose t : ℝ)) =
      (k.factorial : ℝ)⁻¹ * (t.factorial : ℝ)⁻¹ := by
  have hle : t ≤ k + t := Nat.le_add_left t k
  have h := Nat.choose_mul_factorial_mul_factorial hle
  have hsub : k + t - t = k := Nat.add_sub_cancel k t
  rw [hsub] at h
  have hR : ((k + t).choose t : ℝ) * (t.factorial : ℝ) * (k.factorial : ℝ)
      = ((k + t).factorial : ℝ) := by
    exact_mod_cast h
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have ht : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  have hkt : ((k + t).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + t))
  field_simp
  linear_combination hR
example : @Erdos821.Blueprint.Graph.ghost_factorial =
    @Erdos821.Blueprint.Graph.ghost_factorial := rfl
theorem edge_factorial (j a b: ℕ) (ha: a ≤ j) :
    (j.descFactorial a : ℝ) / (j.factorial : ℝ) = ((j - a).factorial : ℝ)⁻¹ ∧
      (((j - a + b).descFactorial b : ℝ) / ((j - a + b).factorial : ℝ)) =
        ((j - a).factorial : ℝ)⁻¹ := by
  have h1 := Nat.factorial_mul_descFactorial ha
  have h1R : ((j - a).factorial : ℝ) * (j.descFactorial a : ℝ) = (j.factorial : ℝ) := by
    exact_mod_cast h1
  have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hja : ((j - a).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - a))
  have hb : b ≤ j - a + b := Nat.le_add_left b (j - a)
  have h2 := Nat.factorial_mul_descFactorial hb
  have hsub : j - a + b - b = j - a := Nat.add_sub_cancel (j - a) b
  rw [hsub] at h2
  have h2R : ((j - a).factorial : ℝ) * ((j - a + b).descFactorial b : ℝ)
      = ((j - a + b).factorial : ℝ) := by
    exact_mod_cast h2
  have hjb : ((j - a + b).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - a + b))
  constructor
  · rw [div_eq_iff hj]
    field_simp
    linear_combination h1R
  · rw [div_eq_iff hjb]
    field_simp
    linear_combination h2R
example : @Erdos821.Blueprint.Graph.edge_factorial =
    @Erdos821.Blueprint.Graph.edge_factorial := rfl
theorem lifespan_weight (V p b: ℝ) (r: ℕ) (hr: 0 < r)
    (hV : V ≠ 0) (hp : p ≠ 0) (hb : b ≠ 0) :
    (V * p * b)⁻¹ * (V⁻¹) ^ (r - 1) = V ^ (-(r : ℤ)) / (p * b) ∧
      (p * b)⁻¹ * (V⁻¹) ^ r = V ^ (-(r : ℤ)) / (p * b) := by
  have _hV : V ≠ 0 := hV
  have _hpb : p * b ≠ 0 := mul_ne_zero hp hb
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hVinv_r : (V⁻¹) ^ r = V ^ (-(r : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have hsplit : (V * p * b)⁻¹ = V⁻¹ * (p * b)⁻¹ := by
    rw [show V * p * b = V * (p * b) from by ring, mul_inv_rev, mul_comm]
  have hcomb : V⁻¹ * (V⁻¹) ^ (r - 1) = (V⁻¹) ^ r := by
    conv_lhs => rw [mul_comm]
    rw [← pow_succ, hr1]
  constructor
  · rw [hsplit, div_eq_mul_inv, ← hVinv_r]
    calc V⁻¹ * (p * b)⁻¹ * (V⁻¹) ^ (r - 1)
        = (V⁻¹ * (V⁻¹) ^ (r - 1)) * (p * b)⁻¹ := by ring
      _ = (V⁻¹) ^ r * (p * b)⁻¹ := by rw [hcomb]
  · rw [div_eq_mul_inv, ← hVinv_r, mul_comm]
example : @Erdos821.Blueprint.Graph.lifespan_weight =
    @Erdos821.Blueprint.Graph.lifespan_weight := rfl
theorem tilted_density_bound (p e: ℝ) (hp: 0 < p) (he: 0 ≤ e) (he' : 2 * e ≤ p) :
    0 < 1 - e / p ∧ 1 ≤ (1 - e / p)⁻¹ ∧ (1 - e / p)⁻¹ ≤ 1 + 2 * e / p := by
  have hep_nonneg : 0 ≤ e / p := div_nonneg he (le_of_lt hp)
  have hep_le : e / p ≤ 1 / 2 := by
    rw [div_le_iff₀ hp]
    linarith
  have h1 : 0 < 1 - e / p := by linarith
  refine ⟨h1, ?_, ?_⟩
  · rw [one_le_inv_iff₀]
    exact ⟨h1, by linarith⟩
  · rw [inv_le_iff_one_le_mul₀ h1]
    have hexpand : (1 + 2 * e / p) * (1 - e / p) = 1 + (e / p) * (1 - 2 * (e / p)) := by
      ring
    have h2t : 0 ≤ (e / p) * (1 - 2 * (e / p)) := by
      apply mul_nonneg hep_nonneg
      linarith
    rw [hexpand]
    linarith
example : @Erdos821.Blueprint.Graph.tilted_density_bound =
    @Erdos821.Blueprint.Graph.tilted_density_bound := rfl
theorem active_both_divides_step (p: ℕ) (n k D: ℤ) (hp: Nat.Prime p)
    (hn : (p : ℤ) ∣ n) (hn' : (p : ℤ) ∣ n + k * D) (hk : ¬ (p : ℤ) ∣ k) :
    (p : ℤ) ∣ D := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hsub : (p : ℤ) ∣ (n + k * D) - n := dvd_sub hn' hn
  have heq : (n + k * D) - n = k * D := by ring
  rw [heq] at hsub
  rw [Prime.dvd_mul hprime] at hsub
  rcases hsub with h | h
  · exact absurd h hk
  · exact h
example : @Erdos821.Blueprint.Graph.active_both_divides_step =
    @Erdos821.Blueprint.Graph.active_both_divides_step := rfl
end Erdos821.Blueprint.Graph
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {P: PrimeGroups} {J ell m: ℕ}
theorem prime_group_eq {g h: P.Group} (p: P.Prime g) (q: P.Prime h) (he: p.val = q.val): g = h := by
  by_contra hgh
  exact Finset.disjoint_left.mp (P.disjoint g h hgh) p.property (he.symm ▸ q.property)
theorem source_label_dvd_D_iff (ν: Pattern P J ell m) (a b: P.Labels (J + ell)) (u: P.Aux J)
    (hinj : ∀ g, Function.Injective (a g)) (hban : ν.ban a b u) (g : P.Group) (i : Fin (J + ell)) :
    (a g i).val ∣ ν.D a u ↔ ν.shared g i := by
  constructor
  · intro hd
    have hp := P.prime g (a g i).val (a g i).property
    unfold Pattern.D at hd
    obtain ⟨h, _, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨j, _, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    by_cases hj : j ∈ ν.changed h
    · rw [ite_eq_left hj] at hd
      have he := (Nat.prime_dvd_prime_iff_eq hp (P.prime h _ (u h j).property)).mp hd
      have hg := prime_group_eq (a g i) (u h j) he
      subst h
      exact False.elim ((hban g j hj i).1 (Subtype.ext he.symm))
    · rw [ite_eq_right hj] at hd
      have he := (Nat.prime_dvd_prime_iff_eq hp (P.prime h _ (a h (ν.slot j)).property)).mp hd
      have hg := prime_group_eq (a g i) (a h (ν.slot j)) he
      subst h
      exact ⟨j, (hinj g (Subtype.ext he)).symm, hj⟩
  · rintro ⟨j, hj, hc⟩
    rw [← hj]
    have h1 := Finset.dvd_prod_of_mem
      (fun j : Fin J => if j ∈ ν.changed g then (u g j).val else (a g (ν.slot j)).val)
      (Finset.mem_univ j)
    have h2 := Finset.dvd_prod_of_mem
      (fun h : P.Group => ∏ j : Fin J,
        if j ∈ ν.changed h then (u h j).val else (a h (ν.slot j)).val)
      (Finset.mem_univ g)
    simpa only [ite_eq_right hc, Pattern.D] using h1.trans h2
theorem compatible_D_eq (ν: Pattern P J ell m) (a b: P.Labels (J + ell)) (u: P.Aux J)
    (hc : ν.compatible a b) : ν.D a u = ν.D b u := by
  unfold Pattern.D
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j ∈ ν.changed g
  · simp only [ite_eq_left hj]
  · simp only [ite_eq_right hj]
    exact congrArg Subtype.val (hc g (ν.slot j) ⟨j, rfl, hj⟩)
theorem target_label_dvd_D_iff (ν: Pattern P J ell m) (a b: P.Labels (J + ell)) (u: P.Aux J)
    (hinj : ∀ g, Function.Injective (b g)) (hcompat : ν.compatible a b)
    (hban : ν.ban a b u) (g : P.Group) (i : Fin (J + ell)) :
    (b g i).val ∣ ν.D a u ↔ ν.shared g i := by
  rw [compatible_D_eq ν a b u hcompat]
  apply source_label_dvd_D_iff ν b a u hinj
  intro h j hj i
  exact ⟨(hban h j hj i).2, (hban h j hj i).1⟩
theorem active_both_shared (ν: Pattern P J ell m) (a b: P.Labels (J + ell)) (u: P.Aux J)
    (hinjA : ∀ g, Function.Injective (a g)) (hinjB : ∀ g, Function.Injective (b g))
    (hcompat : ν.compatible a b) (hban : ν.ban a b u)
    (g : P.Group) (i j : Fin (J + ell)) (he : a g i = b g j)
    (n k : ℤ) (hn : ((a g i).val : ℤ) ∣ n)
    (hn' : ((a g i).val : ℤ) ∣ n + k * (ν.D a u : ℤ))
    (hk : ¬ ((a g i).val : ℤ) ∣ k) :
    ν.shared g i ∧ ν.shared g j ∧ i = j := by
  have hp := P.prime g (a g i).val (a g i).property
  have hdZ := active_both_divides_step (a g i).val n k (ν.D a u) hp hn hn' hk
  have hd : (a g i).val ∣ ν.D a u := by exact_mod_cast hdZ
  have hshared := (source_label_dvd_D_iff ν a b u hinjA hban g i).mp hd
  have hij : i = j := hinjB g ((hcompat g i hshared).symm.trans he)
  exact ⟨hshared, hij ▸ hshared, hij⟩
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
namespace ResiduePath
variable {A: Model F P J m} {n: ℕ} (Q: ResiduePath A n)
def storeSlots (S: LifespanAssignment P n) (i: Fin n) (g: P.BigGroup): Finset (Fin (J + F.ell)) :=
  Finset.univ.filter (fun j => ¬ (A.pattern (Q.pattern i)).shared g.val j ∧
    Q.pendingBefore g (Q.source i g.val j) (S g (Q.source i g.val j)) i.succ)
def promotionSlots (S: LifespanAssignment P n) (i: Fin n) (g: P.BigGroup): Finset (Fin (J + F.ell)) :=
  Finset.univ.filter (fun j => ¬ (A.pattern (Q.pattern i)).shared g.val j ∧
    Q.target i g.val j ∈ Q.pendingAfterPrimes S i.castSucc g)
theorem promotion_prime_mem (S: LifespanAssignment P n) (i: Fin n) (g: P.BigGroup)
    (j : {j : Fin (J + F.ell) // j ∈ Q.promotionSlots S i g}) :
    Q.target i g.val j.val ∈ pendingPrimes (Q.memoryAfter S i.castSucc g) := by
  rw [pendingPrimes_memoryAfter]
  exact (Finset.mem_filter.mp j.property).2.2
def promotionIndex (S: LifespanAssignment P n) (i: Fin n) (g: P.BigGroup)
    (j : {j : Fin (J + F.ell) // j ∈ Q.promotionSlots S i g}) : Fin (Q.memoryAfter S i.castSucc g).card :=
  primeIndex (Q.memoryAfter S i.castSucc g) (Q.target i g.val j.val) (Q.promotion_prime_mem S i g j)
theorem promotionIndex_spec (S: LifespanAssignment P n) (i: Fin n) (g: P.BigGroup)
    (j : {j : Fin (J + F.ell) // j ∈ Q.promotionSlots S i g}) :
    (memoryEntry (Q.memoryAfter S i.castSucc g) (Q.promotionIndex S i g j)).1 = Q.target i g.val j.val :=
  primeIndex_spec _ _ _
theorem target_injective (hq: Q.Valid) (i: Fin n) (g: P.Group): Function.Injective (Q.target i g) :=
  (hq.1 i.succ g).comp (Q.targetPerm i g).injective
theorem source_injective (hq: Q.Valid) (i: Fin n) (g: P.Group): Function.Injective (Q.source i g) :=
  (hq.1 i.castSucc g).comp (Q.sourcePerm i g).injective
theorem promotionIndex_injective (S: LifespanAssignment P n) (hq: Q.Valid) (i: Fin n) (g: P.BigGroup) :
    Function.Injective (Q.promotionIndex S i g) := by
  intro j k he
  apply Subtype.ext
  apply Q.target_injective hq i g.val
  calc
    _ = (memoryEntry (Q.memoryAfter S i.castSucc g) (Q.promotionIndex S i g j)).1 :=
      (Q.promotionIndex_spec S i g j).symm
    _ = (memoryEntry (Q.memoryAfter S i.castSucc g) (Q.promotionIndex S i g k)).1 :=
      congrArg (fun h => (memoryEntry (Q.memoryAfter S i.castSucc g) h).1) he
    _ = _ := Q.promotionIndex_spec S i g k
def reconstructedTransferChoice (S: LifespanAssignment P n) (y: P.SmallResidues) (i: Fin n) :
    TransferChoice (Q.stateAfter S y i.castSucc) :=
  ⟨Q.storeSlots S i, ⟨Q.promotionSlots S i, Q.promotionIndex S i⟩⟩
theorem store_slot_allowed (S: LifespanAssignment P n) (hq: Q.Valid)
    (i : Fin n) (g : P.BigGroup) (j : Fin (J + F.ell)) (hj : j ∈ Q.storeSlots S i g) :
    ¬ (A.pattern (Q.pattern i)).shared g.val j ∧
      ¬ (Q.source i g.val j).val ∣ (A.pattern (Q.pattern i)).D (Q.source i) (Q.free i) := by
  have hs := (Finset.mem_filter.mp hj).2.1
  refine ⟨hs, ?_⟩
  intro hd
  exact hs ((source_label_dvd_D_iff (A.pattern (Q.pattern i)) (Q.source i) (Q.target i) (Q.free i)
    (Q.source_injective hq i) (hq.2 i).2 g.val j).mp hd)
theorem promotion_slot_allowed (S: LifespanAssignment P n) (hq: Q.Valid)
    (i : Fin n) (g : P.BigGroup) (j : {j : Fin (J + F.ell) // j ∈ Q.promotionSlots S i g}) :
    ¬ (A.pattern (Q.pattern i)).shared g.val j.val ∧
      ¬ (Q.target i g.val j.val).val ∣ (A.pattern (Q.pattern i)).D (Q.source i) (Q.free i) := by
  have hs := (Finset.mem_filter.mp j.property).2.1
  refine ⟨hs, ?_⟩
  intro hd
  exact hs ((target_label_dvd_D_iff (A.pattern (Q.pattern i)) (Q.source i) (Q.target i) (Q.free i)
    (Q.target_injective hq i) (hq.2 i).1 (hq.2 i).2 g.val j.val).mp hd)
theorem memoryAfter_member_form (S: LifespanAssignment P n) (i: Fin (n + 1)) (g: P.BigGroup)
    (z : P.Particle g.val) (hz : z ∈ Q.memoryAfter S i g) :
    ∃ p ∈ Q.pendingAfterPrimes S i g,
      z = (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val) := by
  have he := Q.memoryAfter_eq_map S i g
  have hm := Eq.mp (congrArg (fun m : P.Memory g.val => z ∈ m) he) hz
  obtain ⟨p, hp, he⟩ := Multiset.mem_map.mp hm
  exact ⟨p, hp, he.symm⟩
theorem source_activeVisit (i: Fin n) (g: P.BigGroup) (j: Fin (J + F.ell)) :
    i.castSucc ∈ Q.activeVisits g (Q.source i g.val j) := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, ⟨Q.sourcePerm i g.val j, rfl⟩⟩
theorem target_activeVisit (i: Fin n) (g: P.BigGroup) (j: Fin (J + F.ell)) :
    i.succ ∈ Q.activeVisits g (Q.target i g.val j) := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, ⟨Q.targetPerm i g.val j, rfl⟩⟩
theorem span_active_hit (S: LifespanAssignment P n) (hS: Q.lifespanValid S)
    (i : Fin (n + 1)) (g : P.BigGroup) (p : P.Prime g.val) (hi : i ∈ Q.activeVisits g p) :
    ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0 := by
  have hs := hS g p
  rcases he : S g p with _ | ⟨birth, stop⟩
  · rw [he] at hs
    rw [hs] at hi
    exact False.elim (Finset.notMem_empty i hi)
  · rw [he] at hs
    exact hs.2.2.2.2 i hi
theorem promotion_translated_zero (S: LifespanAssignment P n) (hS: Q.lifespanValid S)
    (i : Fin n) (g : P.BigGroup) (j : {j : Fin (J + F.ell) // j ∈ Q.promotionSlots S i g}) :
    let z := memoryEntry (Q.memoryAfter S i.castSucc g) (Q.promotionIndex S i g j)
    z.2 + (Q.step i : ZMod z.1.val) = 0 := by
  have hm := Q.memoryAfter_member_form S i.castSucc g _
    (memoryEntry_mem (Q.memoryAfter S i.castSucc g) (Q.promotionIndex S i g j))
  obtain ⟨p, _, he⟩ := hm
  have hp : p = Q.target i g.val j.val := by
    have hspec := Q.promotionIndex_spec S i g j
    rw [he] at hspec
    exact hspec
  subst p
  dsimp only
  rw [he]
  have hh := Q.span_active_hit S hS i.succ g (Q.target i g.val j.val) (Q.target_activeVisit i g j.val)
  rw [residuePath_offset_succ] at hh
  simp only [Int.cast_sub, Int.cast_add] at hh ⊢
  linear_combination hh
end ResiduePath
end Erdos821.S2Core
end
end

section
noncomputable section
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def SpanEdgeMemoryTask: Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : ResiduePath A n) (S : LifespanAssignment P n), Q.Valid → Q.lifespanValid S →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) →
    ∀ i : Fin n, ∀ g : P.BigGroup,
      Q.memoryBefore S i.succ g = translateMemory (Q.step i)
        (deleteMemoryIndices (Q.memoryAfter S i.castSucc g)
          (retrievedIndices (Q.reconstructedTransferChoice S (fun _ _ => 0) i) g) +
          storedMemory (Q.source i g.val) (Q.storeSlots S i g))
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
namespace ResiduePath
variable {A: Model F P J m} {n: ℕ} (Q: ResiduePath A n)
def SmallCompatible (y: P.SmallResidues): Prop :=
  ∀ i, P.smallPhysical (translateSmallResidues (Q.offset i) y) (Q.labels i)
theorem reconstructedTransferChoice_valid (hMem: SpanEdgeMemoryTask)
    (S : LifespanAssignment P n) (hq : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (y : P.SmallResidues) (hy : Q.SmallCompatible y) (i : Fin n) :
    rawEdgeValid A (A.pattern (Q.pattern i)) (edgeForward i) (Q.free i)
      (permuteActive (Q.sourcePerm i) (Q.stateAfter S y i.castSucc))
      (permuteActive (Q.targetPerm i) (Q.stateBefore S y i.succ))
      (Q.reconstructedTransferChoice S y i) := by
  dsimp only [rawEdgeValid, permuteActive, stateAfter, stateBefore, reconstructedTransferChoice]
  refine ⟨?_, ?_, (hq.2 i).1, (hq.2 i).2, ?_, ?_⟩
  · exact (smallPhysical_act_iff _ _ _).mpr (hy i.castSucc)
  · exact (smallPhysical_act_iff _ _ _).mpr (hy i.succ)
  · change translateSmallResidues (Q.offset i.succ) y =
      translateSmallResidues (Q.step i) (translateSmallResidues (Q.offset i.castSucc) y)
    rw [residuePath_offset_succ, translateSmallResidues_add]
  · intro g
    refine ⟨?_, ?_, Q.promotionIndex_injective S hq i g, ?_, ?_⟩
    · intro j hj
      exact Q.store_slot_allowed S hq i g j hj
    · intro j hj
      exact (Q.promotion_slot_allowed S hq i g ⟨j, hj⟩).1
    · intro j
      refine ⟨Q.promotionIndex_spec S i g j, Q.promotion_translated_zero S hS i g j, ?_⟩
      have he := Q.promotionIndex_spec S i g j
      rw [he]
      exact (Q.promotion_slot_allowed S hq i g j).2
    · exact hMem F P J m n A Q S hq hS hk i g
end ResiduePath
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
namespace ResiduePath
variable {A: Model F P J m} {n: ℕ} (Q: ResiduePath A n)
def reconstructedHistory (S: LifespanAssignment P n) (hS: Q.lifespanValid S)
    (y : P.SmallResidues) : MemoryHistory A n where
  before := Q.stateBefore S y
  after := Q.stateAfter S y
  ghost := Q.reconstructedGhostChoice S hS y
  edge := fun i => ⟨Q.sourcePerm i, Q.targetPerm i, Q.pattern i, Q.free i,
    Q.reconstructedTransferChoice S y i⟩
theorem reconstructedHistory_valid (hMem: SpanEdgeMemoryTask)
    (S : LifespanAssignment P n) (hq : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (y : P.SmallResidues) (hy : Q.SmallCompatible y) :
    (Q.reconstructedHistory S hS y).Valid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    exact Q.memoryBefore_zero S g
  · intro g
    exact Q.memoryAfter_last S g
  · intro i
    exact ⟨rfl, rfl, Q.reconstructedGhostChoice_valid S hS y i⟩
  · intro i
    exact ⟨Q.reconstructedTransferChoice_valid hMem S hq hS hk y hy i, trivial⟩
theorem reconstructedHistory_projection (S: LifespanAssignment P n)
    (hS : Q.lifespanValid S) (y : P.SmallResidues) :
    (Q.reconstructedHistory S hS y).toResiduePath = Q := by
  cases Q
  rfl
end ResiduePath
end Erdos821.S2Core
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
