import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit3
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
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
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.RingTheory.SimpleRing.Principal

section
namespace Erdos408
namespace PrimeTwist
open Complex ArithmeticFunction DirichletCharacter MeasureTheory Set LSeries
theorem norm_twistIntegrand_le {k: ℕ} [NeZero k] (χ: DirichletCharacter ℂ k) (u y t: ℝ) :
    ‖twistIntegrand χ u y ((2 : ℝ) + t * I)‖ ≤
      (∑' n, ‖term (fun n : ℕ ↦ (Λ n : ℂ)) 2 n‖) * ‖Perron.f y ((2 : ℝ) + t * I)‖ := by
  rw [twistIntegrand, norm_mul, norm_neg]
  gcongr
  have h := norm_logDeriv_LFunction_le_tsum χ (s := (2 : ℝ) + t * I - u * I) (by simp)
  simpa using h
theorem integrable_twistIntegrand {k: ℕ} [NeZero k] (χ: DirichletCharacter ℂ k) (u: ℝ)
    {y : ℝ} (hy : 0 < y) : Integrable fun t : ℝ ↦ twistIntegrand χ u y ((2 : ℝ) + t * I) := by
  have hf : Integrable fun t : ℝ ↦ Perron.f y ((2 : ℝ) + t * I) :=
    Perron.isIntegrable hy (by norm_num) (by norm_num)
  have hline : Continuous fun t : ℝ ↦ ((2 : ℝ) : ℂ) + t * I - u * I := by fun_prop
  have hL : Continuous fun t : ℝ ↦ LFunction χ ((2 : ℝ) + t * I - u * I) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    refine ((differentiableAt_LFunction χ _ (Or.inl fun h ↦ ?_)).continuousAt).comp
      hline.continuousAt
    simpa using congrArg re h
  have hmeas : AEStronglyMeasurable fun t : ℝ ↦ twistIntegrand χ u y ((2 : ℝ) + t * I) :=
    ((((measurable_deriv (LFunction χ)).comp hline.measurable).div
      hL.measurable).neg.aestronglyMeasurable).mul hf.aestronglyMeasurable
  exact (hf.norm.const_mul _).mono' hmeas
    (Filter.Eventually.of_forall fun t ↦ norm_twistIntegrand_le χ u y t)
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
theorem verticalIntegral_twistIntegrand {k: ℕ} [NeZero k] (χ: DirichletCharacter ℂ k)
    (u : ℝ) {y : ℝ} (hy : 1 < y) (hyN : ∀ m : ℕ, (m : ℝ) ≠ y) :
    VerticalIntegral (twistIntegrand χ u y) 2 =
      2 * Real.pi * I * ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, twistCoeff χ u m * (1 - m / y) := by
  have hy0 : 0 < y := by linarith
  set g : ℕ → ℝ → ℂ := fun n t ↦
    term (twistCoeff χ u) ((2 : ℝ) + t * I) n * Perron.f y ((2 : ℝ) + t * I) with hg
  have hsum : ∀ t : ℝ, twistIntegrand χ u y ((2 : ℝ) + t * I) = ∑' n, g n t := by
    intro t
    rw [twistIntegrand, neg_logDeriv_LFunction_sub_eq χ u (by simp), LSeries,
      ← tsum_mul_right]
  have hg_eq : ∀ n, n ≠ 0 → ∀ t,
      g n t = twistCoeff χ u n * Perron.f (y / n) ((2 : ℝ) + t * I) :=
    fun n hn t ↦ term_mul_perron_f_eq _ hy0 hn _
  have hg_int : ∀ n, Integrable (g n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hg]
    · rw [funext (hg_eq n hn)]
      have hyn : 0 < y / n := div_pos hy0 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      exact (Perron.isIntegrable hyn (by norm_num) (by norm_num)).const_mul _
  have hg_norm : ∀ n, ∫ t, ‖g n t‖ =
      ‖term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) 2 n‖ * ∫ t : ℝ, ‖Perron.f y ((2 : ℝ) + t * I)‖ := by
    intro n
    rw [← integral_const_mul]
    congr 1 with t
    rw [hg, norm_mul, term_twistCoeff, norm_term_eq, norm_term_eq]
    simp
  have hg_sum : Summable fun n ↦ ∫ t, ‖g n t‖ := by
    simp_rw [hg_norm]
    have hχΛ : LSeriesSummable ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) 2 :=
      LSeriesSummable_twist_vonMangoldt χ (by norm_num)
    exact (summable_norm_iff.mpr hχΛ).mul_right _
  have hg_val : ∀ n, ∫ t, g n t = if n ∈ Finset.Icc 1 ⌊y⌋₊ then
      2 * Real.pi * (twistCoeff χ u n * (1 - n / y)) else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hg]
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [funext (hg_eq n hn), integral_const_mul]
    split_ifs with hmem
    · have hny : (n : ℝ) < y :=
        lt_of_le_of_ne ((Nat.le_floor_iff hy0.le).mp (Finset.mem_Icc.mp hmem).2) (hyN n)
      rw [integral_perron_f_of_one_lt ((one_lt_div hn0).mpr hny)]
      push_cast
      rw [one_div_div]
      ring
    · have hyn : y < n := (Nat.floor_lt hy0.le).mp (by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hmem
        omega)
      rw [integral_perron_f_of_lt_one (div_pos hy0 hn0) ((div_lt_one hn0).mpr hyn), mul_zero]
  rw [VerticalIntegral, smul_eq_mul, funext hsum,
    ← integral_tsum_of_summable_integral_norm hg_int hg_sum, tsum_congr hg_val,
    tsum_eq_sum (s := Finset.Icc 1 ⌊y⌋₊) (fun n hn ↦ ite_eq_right hn),
    Finset.sum_congr rfl (fun n hn ↦ ite_eq_left hn), ← Finset.mul_sum]
  ring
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
theorem exists_norm_verticalIntegral_twist_sub_le :
    ∃ C : ℝ, ∀ {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) (u : ℝ) {y T : ℝ}, 1 ≤ y →
      1 ≤ T → ‖VerticalIntegral (twistIntegrand χ u y) 2 -
          VIntegral (twistIntegrand χ u y) 2 (-T) T‖ ≤ C * y ^ 2 / T := by
  refine ⟨2 * ∑' n, ‖term (fun n : ℕ ↦ (Λ n : ℂ)) 2 n‖, fun χ u y T hy hT ↦ ?_⟩
  set A := ∑' n, ‖term (fun n : ℕ ↦ (Λ n : ℂ)) 2 n‖
  have hy0 : 0 < y := by linarith
  have hT0 : 0 < T := by linarith
  set F : ℝ → ℂ := fun t ↦ twistIntegrand χ u y ((2 : ℝ) + t * I)
  have hF_int : Integrable F := integrable_twistIntegrand χ u hy0
  have hA : 0 ≤ A := tsum_nonneg fun _ ↦ norm_nonneg _
  have hF_le : ∀ t : ℝ, t ≠ 0 → ‖F t‖ ≤ A * y ^ 2 / t ^ 2 := by
    intro t ht
    rw [mul_div_assoc]
    exact (norm_twistIntegrand_le χ u y t).trans
      (mul_le_mul_of_nonneg_left (norm_perron_f_le hy0 ht) hA)
  have hupper : ‖∫ t in Ici T, F t‖ ≤ A * y ^ 2 / T := by
    rw [integral_Ici_eq_integral_Ioi]
    exact norm_setIntegral_Ioi_le hT0 hF_int.integrableOn
      fun t ht ↦ hF_le t (hT0.trans ht).ne'
  have hlower : ‖∫ t in Iic (-T), F t‖ ≤ A * y ^ 2 / T := by
    rw [← integral_comp_neg_Ioi]
    refine norm_setIntegral_Ioi_le hT0 hF_int.comp_neg.integrableOn fun t ht ↦ ?_
    rw [← neg_sq t]
    exact hF_le (-t) (neg_ne_zero.mpr (hT0.trans ht).ne')
  rw [verticalIntegral_split_three (-T) T hF_int, add_right_comm, add_sub_cancel_right]
  calc ‖I • (∫ t in Iic (-T), F t) + I • ∫ t in Ici T, F t‖
      ≤ ‖∫ t in Iic (-T), F t‖ + ‖∫ t in Ici T, F t‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        simp
    _ ≤ A * y ^ 2 / T + A * y ^ 2 / T := add_le_add hlower hupper
    _ = 2 * A * y ^ 2 / T := by ring
theorem differentiableAt_twistIntegrand {k: ℕ} [NeZero k] (χ: DirichletCharacter ℂ k)
    (u : ℝ) {y : ℝ} (hy : 0 < y) {w : ℂ} (hw : 7 / 8 < w.re) (hw1 : w - u * I ≠ 1) :
    DifferentiableAt ℂ (twistIntegrand χ u y) w := by
  have hopen : IsOpen {s : ℂ | s ≠ 1} := isOpen_ne
  have hL : DifferentiableOn ℂ (LFunction χ) {s : ℂ | s ≠ 1} :=
    fun s hs ↦ (differentiableAt_LFunction χ s (Or.inl hs)).differentiableWithinAt
  have hshift : DifferentiableAt ℂ (fun w : ℂ ↦ w - u * I) w := by fun_prop
  have hD' : DifferentiableAt ℂ (deriv (LFunction χ)) (w - u * I) :=
    (hL.deriv hopen).differentiableAt (hopen.mem_nhds hw1)
  have hD : DifferentiableAt ℂ (deriv (LFunction χ) ∘ fun w ↦ w - u * I) w :=
    hD'.comp w hshift
  have hLw : DifferentiableAt ℂ (LFunction χ ∘ fun w ↦ w - u * I) w :=
    (differentiableAt_LFunction χ _ (Or.inl hw1)).comp w hshift
  have hne : LFunction χ (w - u * I) ≠ 0 :=
    LFunction_ne_zero_of_seven_eighths_lt_re χ (by simpa using hw) fun h ↦ hw1 h.2
  have hw0 : w ≠ 0 := fun h ↦ by
    rw [h, zero_re] at hw
    linarith
  have hw1' : w + 1 ≠ 0 := fun h ↦ by
    have := congrArg re h
    rw [add_re, one_re, zero_re] at this
    linarith
  have hK : DifferentiableAt ℂ (Perron.f y) w := by
    have h₁ : DifferentiableAt ℂ (fun s : ℂ ↦ (y : ℂ) ^ s) w :=
      DifferentiableAt.const_cpow differentiableAt_id (Or.inl (ofReal_ne_zero.mpr hy.ne'))
    have h₂ : DifferentiableAt ℂ (fun s : ℂ ↦ s * (s + 1)) w := by fun_prop
    exact h₁.div h₂ (mul_ne_zero hw0 hw1')
  exact ((hD.div hLw hne).neg).mul hK
theorem mem_rectangle_iff {a b c d: ℝ} (hab: a ≤ b) (hcd: c ≤ d) {p: ℂ} :
    p ∈ Rectangle (a + c * I) (b + d * I) ↔ p.re ∈ Icc a b ∧ p.im ∈ Icc c d := by
  simp [Rectangle, mem_reProdIm, uIcc_of_le hab, uIcc_of_le hcd]
theorem rectangleIntegral_eq (f: ℂ → ℂ) (a b c d: ℝ) :
    RectangleIntegral f (a + c * I) (b + d * I) =
      HIntegral f a b c - HIntegral f a b d + VIntegral f b c d - VIntegral f a c d := by
  simp [RectangleIntegral]
theorem rectangleIntegral_twistIntegrand_eq_zero {k: ℕ} [NeZero k]
    (χ : DirichletCharacter ℂ k) (u : ℝ) {y : ℝ} (hy : 0 < y) {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (ha : 7 / 8 < a)
    (hpole : ∀ p : ℂ, a ≤ p.re → p.re ≤ b → c ≤ p.im → p.im ≤ d → p - u * I ≠ 1) :
    RectangleIntegral (twistIntegrand χ u y) (a + c * I) (b + d * I) = 0 := by
  refine HolomorphicOn.vanishesOnRectangle (U := Rectangle (a + c * I) (b + d * I))
    (fun p hp ↦ ?_) subset_rfl
  rw [mem_rectangle_iff hab hcd] at hp
  exact (differentiableAt_twistIntegrand χ u hy (by linarith [hp.1.1])
    (hpole p hp.1.1 hp.1.2 hp.2.1 hp.2.2)).differentiableWithinAt
theorem norm_perron_f_le_div_sq {y: ℝ} (hy: 0 < y) {w: ℂ} (hw: 0 ≤ w.re) :
    ‖Perron.f y w‖ ≤ y ^ w.re / ‖w‖ ^ 2 := by
  rw [Perron.f, norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hy]
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hsq : ‖w‖ ^ 2 ≤ ‖w + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, add_zero]
    nlinarith
  have hle : ‖w‖ ≤ ‖w + 1‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
  refine div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le _) (by positivity) ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
theorem norm_sq_eq_re_sq_add_im_sq (w: ℂ): ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]
  ring
theorem norm_twistIntegrand_le_mul {k: ℕ} [NeZero k] (χ: DirichletCharacter ℂ k)
    {u y : ℝ} (hy : 0 < y) {w : ℂ} (hw : 0 ≤ w.re) {B : ℝ}
    (hB : ‖deriv (LFunction χ) (w - u * I) / LFunction χ (w - u * I)‖ ≤ B) :
    ‖twistIntegrand χ u y w‖ ≤ B * (y ^ w.re / ‖w‖ ^ 2) := by
  rw [twistIntegrand, norm_mul, norm_neg]
  exact mul_le_mul hB (norm_perron_f_le_div_sq hy hw) (norm_nonneg _)
    ((norm_nonneg _).trans hB)
theorem norm_term_vonMangoldt_succ_le {η: ℝ} (hη: 0 < η) (n: ℕ) :
    ‖term (fun n : ℕ ↦ (Λ n : ℂ)) ((1 + η : ℝ) : ℂ) (n + 1)‖ ≤ 2 / η * (1 / ((n : ℝ) + 1) ^ (1 + η / 2)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [norm_term_eq]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, ofReal_re, Complex.norm_real,
    Real.norm_of_nonneg vonMangoldt_nonneg]
  push_cast
  have hlog : Λ (n + 1) ≤ ((n : ℝ) + 1) ^ (η / 2) / (η / 2) := by
    refine vonMangoldt_le_log.trans ?_
    exact_mod_cast Real.log_le_rpow_div hn.le (by linarith)
  have hsplit : ((n : ℝ) + 1) ^ (1 + η) =
      ((n : ℝ) + 1) ^ (η / 2) * ((n : ℝ) + 1) ^ (1 + η / 2) := by
    rw [← Real.rpow_add hn]
    ring_nf
  rw [hsplit, div_le_iff₀ (by positivity)]
  calc Λ (n + 1) ≤ ((n : ℝ) + 1) ^ (η / 2) / (η / 2) := hlog
    _ = 2 / η * (1 / ((n : ℝ) + 1) ^ (1 + η / 2)) *
        (((n : ℝ) + 1) ^ (η / 2) * ((n : ℝ) + 1) ^ (1 + η / 2)) := by
      field_simp
theorem tsum_norm_term_vonMangoldt_le {η: ℝ} (hη: 0 < η) (hη1: η ≤ 1) :
    ∑' n, ‖term (fun n : ℕ ↦ (Λ n : ℂ)) ((1 + η : ℝ) : ℂ) n‖ ≤ 6 / η ^ 2 := by
  have hsum : Summable fun n ↦ ‖term (fun n : ℕ ↦ (Λ n : ℂ)) ((1 + η : ℝ) : ℂ) n‖ :=
    summable_norm_iff.mpr (LSeriesSummable_vonMangoldt (by simp; linarith))
  have hs : 1 < 1 + η / 2 := by linarith
  have hζ : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (1 + η / 2) := by
    exact_mod_cast (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
  have hterm := norm_term_vonMangoldt_succ_le hη
  have hζle : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + η / 2) ≤ 2 / η + 1 := by
    have h := ZetaAsymptotics.zeta_limit_aux1 hs
    have h0 : 0 ≤ ZetaAsymptotics.termTSum (1 + η / 2) :=
      tsum_nonneg fun n ↦ ZetaAsymptotics.term_nonneg (n + 1) _
    have h2 : 1 / (1 + η / 2 - 1) = 2 / η := by
      rw [show 1 + η / 2 - 1 = η / 2 by ring, one_div_div]
    have h3 : 0 ≤ (1 + η / 2) * ZetaAsymptotics.termTSum (1 + η / 2) :=
      mul_nonneg (by linarith) h0
    rw [h2] at h
    linarith
  rw [hsum.tsum_eq_zero_add]
  simp only [term_zero, norm_zero, zero_add]
  calc ∑' n : ℕ, ‖term (fun n : ℕ ↦ (Λ n : ℂ)) ((1 + η : ℝ) : ℂ) (n + 1)‖
      ≤ ∑' n : ℕ, 2 / η * (1 / ((n : ℝ) + 1) ^ (1 + η / 2)) :=
        Summable.tsum_le_tsum hterm
          (hsum.comp_injective (add_left_injective 1)) (hζ.mul_left _)
    _ = 2 / η * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + η / 2) := tsum_mul_left
    _ ≤ 2 / η * (2 / η + 1) := by gcongr
    _ = 4 / η ^ 2 + 2 / η := by ring
    _ ≤ 4 / η ^ 2 + 2 / η ^ 2 := by
        gcongr
        exact pow_le_of_le_one hη.le hη1 two_ne_zero
    _ = 6 / η ^ 2 := by ring
theorem norm_hIntegral_le {F: ℂ → ℂ} {a b τ B: ℝ} (hab: a ≤ b)
    (hF : ∀ σ ∈ Icc a b, ‖F (σ + τ * I)‖ ≤ B) : ‖HIntegral F a b τ‖ ≤ B * (b - a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := B)
    (f := fun σ : ℝ ↦ F (σ + τ * I)) fun σ hσ ↦ by
      rw [uIoc_of_le hab] at hσ
      exact hF σ (Ioc_subset_Icc_self hσ)
  rwa [abs_of_nonneg (by linarith)] at h
theorem norm_vIntegral_le {F: ℂ → ℂ} {σ a b B: ℝ} (hab: a ≤ b)
    (hF : ∀ t ∈ Icc a b, ‖F (σ + t * I)‖ ≤ B) : ‖VIntegral F σ a b‖ ≤ B * (b - a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := B)
    (f := fun t : ℝ ↦ F (σ + t * I)) fun t ht ↦ by
      rw [uIoc_of_le hab] at ht
      exact hF t (Ioc_subset_Icc_self ht)
  rw [VIntegral, norm_smul, norm_I, one_mul]
  rwa [abs_of_nonneg (by linarith)] at h
theorem norm_vIntegral_le_mul_pi {F: ℂ → ℂ} {σ a b B: ℝ} (hab: a ≤ b)
    (hF : ∀ t ∈ Icc a b, ‖F (σ + t * I)‖ ≤ B * (1 + t ^ 2)⁻¹) :
    ‖VIntegral F σ a b‖ ≤ B * Real.pi := by
  have hB : 0 ≤ B := by
    have h := (norm_nonneg _).trans (hF a ⟨le_rfl, hab⟩)
    exact nonneg_of_mul_nonneg_left h (by positivity)
  have hint : IntervalIntegrable (fun t : ℝ ↦ B * (1 + t ^ 2)⁻¹) volume a b :=
    (Continuous.intervalIntegrable (by
      exact continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀
        fun t ↦ (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t)).ne')) _ _)
  rw [VIntegral, norm_smul, norm_I, one_mul]
  calc ‖∫ t in a..b, F (σ + t * I)‖
      ≤ ∫ t in a..b, B * (1 + t ^ 2)⁻¹ :=
        intervalIntegral.norm_integral_le_of_norm_le hab
          (Filter.Eventually.of_forall fun t ht ↦ hF t (Ioc_subset_Icc_self ht)) hint
    _ = B * (Real.arctan b - Real.arctan a) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_one_add_sq]
    _ ≤ B * Real.pi := by
        gcongr
        linarith [Real.arctan_lt_pi_div_two b, Real.neg_pi_div_two_lt_arctan a]
theorem sq_div_four_le_sq {u t: ℝ} (hu: 4 ≤ |u|) (ht: |t - u| ≤ 2): u ^ 2 / 4 ≤ t ^ 2 := by
  have h₁ : |u| ≤ |t| + |t - u| := by
    have := abs_sub_abs_le_abs_sub u t
    rw [abs_sub_comm] at this
    linarith [abs_sub_comm u t]
  have h₂ : |u| / 2 ≤ |t| := by linarith
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [div_pow, sq_abs, sq_abs] at h₃
  linarith
theorem vIntegral_two_twistIntegrand_eq {k: ℕ} [NeZero k] (χ: DirichletCharacter ℂ k)
    {u y T η : ℝ} (hy0 : 0 < y) (hη : 0 < η) (hη1 : η ≤ 1) (hT₁ : u + 2 ≤ T)
    (hT₂ : -T ≤ u - 2) :
    VIntegral (twistIntegrand χ u y) 2 (-T) T =
      VIntegral (twistIntegrand χ u y) (15 / 16) (-T) (u - 2) -
        HIntegral (twistIntegrand χ u y) (15 / 16) (1 + η) (-T) +
        HIntegral (twistIntegrand χ u y) (15 / 16) (1 + η) (u - 2) +
        VIntegral (twistIntegrand χ u y) (1 + η) (u - 2) (u + 2) +
        VIntegral (twistIntegrand χ u y) (15 / 16) (u + 2) T -
        HIntegral (twistIntegrand χ u y) (15 / 16) (1 + η) (u + 2) +
        HIntegral (twistIntegrand χ u y) (15 / 16) (1 + η) T -
        HIntegral (twistIntegrand χ u y) (1 + η) 2 (-T) +
        HIntegral (twistIntegrand χ u y) (1 + η) 2 T := by
  set G := twistIntegrand χ u y with hG
  set σ₁ := 1 + η with hσ₁
  have hσ₁2 : σ₁ ≤ 2 := by linarith
  have hσ₁1 : 1 < σ₁ := by linarith
  have hRA := rectangleIntegral_twistIntegrand_eq_zero χ u hy0 (a := σ₁) (b := 2) (c := -T)
    (d := T) hσ₁2 (by linarith) (by linarith) fun p hp _ _ _ h ↦ by
      have := congrArg re h
      simp at this
      linarith
  have hRB := rectangleIntegral_twistIntegrand_eq_zero χ u hy0 (a := 15 / 16) (b := σ₁)
    (c := u + 2) (d := T) (by linarith) (by linarith) (by norm_num)
    fun p _ _ hp _ h ↦ by
      have := congrArg im h
      simp at this
      linarith
  have hRC := rectangleIntegral_twistIntegrand_eq_zero χ u hy0 (a := 15 / 16) (b := σ₁)
    (c := -T) (d := u - 2) (by linarith) (by linarith) (by norm_num)
    fun p _ _ _ hp h ↦ by
      have := congrArg im h
      simp at this
      linarith
  rw [rectangleIntegral_eq] at hRA hRB hRC
  have hcont : Continuous fun t : ℝ ↦ G (σ₁ + t * I) := by
    have hline : Continuous fun t : ℝ ↦ (σ₁ : ℂ) + t * I := by fun_prop
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    refine ((differentiableAt_twistIntegrand χ u hy0 (by simp; linarith)
      fun h ↦ ?_).continuousAt).comp hline.continuousAt
    have := congrArg re h
    simp at this
    linarith
  have hsplit : VIntegral G σ₁ (-T) T = VIntegral G σ₁ (-T) (u - 2) +
      VIntegral G σ₁ (u - 2) (u + 2) + VIntegral G σ₁ (u + 2) T := by
    simp only [VIntegral, ← smul_add]
    rw [intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hid : VIntegral G 2 (-T) T =
      VIntegral G (15 / 16) (-T) (u - 2) - HIntegral G (15 / 16) σ₁ (-T) +
        HIntegral G (15 / 16) σ₁ (u - 2) + VIntegral G σ₁ (u - 2) (u + 2) +
        VIntegral G (15 / 16) (u + 2) T - HIntegral G (15 / 16) σ₁ (u + 2) +
        HIntegral G (15 / 16) σ₁ T - HIntegral G σ₁ 2 (-T) + HIntegral G σ₁ 2 T := by
    linear_combination hRA + hsplit + hRB + hRC
  exact hid
theorem norm_vIntegral_two_twistIntegrand_le {k: ℕ} [NeZero k] (χ: DirichletCharacter ℂ k)
    {C : ℝ} (hC0 : 0 ≤ C) (hLog : ∀ s : ℂ, 15 / 16 ≤ s.re → s.re ≤ 2 → 1 ≤ ‖s - 1‖ →
      ‖deriv (LFunction χ) s / LFunction χ s‖ ≤ C * Real.log (k * (|s.im| + 3)))
    {u y T η : ℝ} (hu : 4 ≤ |u|) (hT : |u| + 3 ≤ T) (hy : 2 ≤ y) (hη : 0 < η) (hη1 : η ≤ 1) :
    ‖VIntegral (twistIntegrand χ u y) 2 (-T) T‖ ≤
      10 * (C * Real.log (k * (T + |u| + 3)) * y ^ (15 / 16 : ℝ)) +
        6 * (C * Real.log (k * (T + |u| + 3)) * (y ^ 2 / T ^ 2)) +
        16 * (C * Real.log (k * (T + |u| + 3)) * (y ^ (1 + η) / u ^ 2)) +
        96 * (y ^ (1 + η) / (η ^ 2 * u ^ 2)) := by
  set G := twistIntegrand χ u y with hG
  set σ₁ := 1 + η with hσ₁
  set M := Real.log (k * (T + |u| + 3)) with hM
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hM0 : 0 ≤ M := Real.log_nonneg (by nlinarith [abs_nonneg u])
  have hT0 : 0 < T := by linarith [abs_nonneg u]
  have hu2 : 0 < u ^ 2 := by
    have : 0 < |u| := by linarith
    rw [← sq_abs]
    positivity
  have hCM : 0 ≤ C * M := mul_nonneg hC0 hM0
  have hσ₁2 : σ₁ ≤ 2 := by linarith
  have hLL : ∀ w : ℂ, 15 / 16 ≤ w.re → w.re ≤ 2 → 1 ≤ |w.im - u| → |w.im - u| ≤ T + |u| →
      ‖deriv (LFunction χ) (w - u * I) / LFunction χ (w - u * I)‖ ≤ C * M := by
    intro w h₁ h₂ h₃ h₄
    have hre : (w - u * I).re = w.re := by simp
    have him : (w - u * I).im = w.im - u := by simp
    have hs1 : 1 ≤ ‖w - u * I - 1‖ := by
      refine h₃.trans ?_
      have := abs_im_le_norm (w - u * I - 1)
      simpa using this
    refine (hLog _ (by rw [hre]; exact h₁) (by rw [hre]; exact h₂) hs1).trans ?_
    rw [him]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hC0
    gcongr
  have hpt : ∀ w : ℂ, 15 / 16 ≤ w.re → w.re ≤ 2 → 1 ≤ |w.im - u| → |w.im - u| ≤ T + |u| →
      ‖G w‖ ≤ C * M * (y ^ w.re / ‖w‖ ^ 2) := fun w h₁ h₂ h₃ h₄ ↦
    norm_twistIntegrand_le_mul χ hy0 (by linarith) (hLL w h₁ h₂ h₃ h₄)
  have hedgeT : ∀ τ : ℝ, |τ| = T → ∀ σ ∈ Icc (15 / 16 : ℝ) 2,
      ‖G (σ + τ * I)‖ ≤ C * M * (y ^ 2 / T ^ 2) := by
    intro τ hτ σ hσ
    have hre : ((σ : ℂ) + τ * I).re = σ := by simp
    have him : ((σ : ℂ) + τ * I).im = τ := by simp
    have h₁ : 1 ≤ |τ - u| := by linarith [abs_sub_abs_le_abs_sub τ u]
    have h₂ : |τ - u| ≤ T + |u| := by linarith [abs_sub τ u]
    refine (hpt _ (by rw [hre]; exact hσ.1) (by rw [hre]; exact hσ.2) (by rw [him]; exact h₁)
      (by rw [him]; exact h₂)).trans ?_
    rw [hre]
    gcongr
    · rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hy1 hσ.2
    · have := abs_im_le_norm ((σ : ℂ) + τ * I)
      rwa [him, hτ] at this
  have hedgeU : ∀ τ : ℝ, |τ - u| = 2 → ∀ σ ∈ Icc (15 / 16 : ℝ) σ₁,
      ‖G (σ + τ * I)‖ ≤ C * M * (4 * (y ^ σ₁ / u ^ 2)) := by
    intro τ hτ σ hσ
    have hre : ((σ : ℂ) + τ * I).re = σ := by simp
    have him : ((σ : ℂ) + τ * I).im = τ := by simp
    have h₂ : |τ - u| ≤ T + |u| := by linarith [abs_nonneg u]
    refine (hpt _ (by rw [hre]; exact hσ.1) (by rw [hre]; linarith [hσ.2])
      (by rw [him, hτ]; norm_num) (by rw [him]; exact h₂)).trans ?_
    rw [hre]
    have hτu := sq_div_four_le_sq hu hτ.le
    have hw : u ^ 2 / 4 ≤ ‖(σ : ℂ) + τ * I‖ ^ 2 := by
      rw [norm_sq_eq_re_sq_add_im_sq, him]
      nlinarith
    have hyσ : y ^ σ ≤ y ^ σ₁ := Real.rpow_le_rpow_of_exponent_le hy1 hσ.2
    gcongr
    calc y ^ σ / ‖(σ : ℂ) + τ * I‖ ^ 2 ≤ y ^ σ₁ / (u ^ 2 / 4) :=
          div_le_div₀ (by positivity) hyσ (by positivity) hw
      _ = 4 * (y ^ σ₁ / u ^ 2) := by ring
  have hnotch : ∀ t ∈ Icc (u - 2) (u + 2),
      ‖G (σ₁ + t * I)‖ ≤ 6 / η ^ 2 * (4 * (y ^ σ₁ / u ^ 2)) := by
    intro t ht
    have hre : ((σ₁ : ℂ) + t * I).re = σ₁ := by simp
    have him : ((σ₁ : ℂ) + t * I).im = t := by simp
    have hsre : ((σ₁ : ℂ) + t * I - u * I).re = 1 + η := by simp [hσ₁]
    have hL := norm_logDeriv_LFunction_le_tsum χ (s := (σ₁ : ℂ) + t * I - u * I)
      (by rw [hsre]; linarith)
    rw [hsre] at hL
    refine (norm_twistIntegrand_le_mul χ hy0 (by rw [hre]; linarith)
      (hL.trans (tsum_norm_term_vonMangoldt_le hη hη1))).trans ?_
    rw [hre]
    have htu : |t - u| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hτu := sq_div_four_le_sq hu htu
    have hw : u ^ 2 / 4 ≤ ‖(σ₁ : ℂ) + t * I‖ ^ 2 := by
      rw [norm_sq_eq_re_sq_add_im_sq, him]
      nlinarith
    gcongr
    calc y ^ σ₁ / ‖(σ₁ : ℂ) + t * I‖ ^ 2 ≤ y ^ σ₁ / (u ^ 2 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hw
      _ = 4 * (y ^ σ₁ / u ^ 2) := by ring
  have hleft : ∀ t : ℝ, |t| ≤ T → 2 ≤ |t - u| →
      ‖G ((15 / 16 : ℝ) + t * I)‖ ≤ C * M * y ^ (15 / 16 : ℝ) * (256 / 225) * (1 + t ^ 2)⁻¹ := by
    intro t ht htu
    have hre : (((15 / 16 : ℝ) : ℂ) + t * I).re = 15 / 16 := by simp
    have him : (((15 / 16 : ℝ) : ℂ) + t * I).im = t := by simp
    refine (hpt _ (by rw [hre]) (by rw [hre]; norm_num) (by rw [him]; linarith)
      (by rw [him]; linarith [abs_sub t u])).trans ?_
    rw [hre, norm_sq_eq_re_sq_add_im_sq, hre, him]
    have h₁ : 0 < (15 / 16 : ℝ) ^ 2 + t ^ 2 := by positivity
    rw [mul_assoc (C * M * _), mul_assoc (C * M)]
    gcongr
    rw [div_eq_mul_inv]
    gcongr
    rw [← one_div, ← one_div, div_mul_div_comm, div_le_div_iff₀ h₁ (by positivity)]
    nlinarith
  rw [vIntegral_two_twistIntegrand_eq χ hy0 hη hη1 (by linarith [le_abs_self u])
    (by linarith [neg_abs_le u])]
  have hb₁ : ‖VIntegral G (15 / 16) (-T) (u - 2)‖ ≤
      C * M * y ^ (15 / 16 : ℝ) * (256 / 225) * Real.pi :=
    norm_vIntegral_le_mul_pi (by linarith [neg_abs_le u]) fun t ht ↦
      hleft t (abs_le.mpr ⟨ht.1, by linarith [ht.2, le_abs_self u]⟩)
        (le_abs.mpr (Or.inr (by linarith [ht.2])))
  have hb₂ : ‖VIntegral G (15 / 16) (u + 2) T‖ ≤
      C * M * y ^ (15 / 16 : ℝ) * (256 / 225) * Real.pi :=
    norm_vIntegral_le_mul_pi (by linarith [le_abs_self u]) fun t ht ↦
      hleft t (abs_le.mpr ⟨by linarith [ht.1, neg_abs_le u], ht.2⟩)
        (le_abs.mpr (Or.inl (by linarith [ht.1])))
  have hTabs : |T| = T := abs_of_pos hT0
  have hTabs' : |-T| = T := by rw [abs_neg, hTabs]
  have hh₁ : ‖HIntegral G (15 / 16) σ₁ (-T)‖ ≤ C * M * (y ^ 2 / T ^ 2) * (σ₁ - 15 / 16) :=
    norm_hIntegral_le (by linarith) fun σ hσ ↦ hedgeT (-T) hTabs' σ ⟨hσ.1, by linarith [hσ.2]⟩
  have hh₂ : ‖HIntegral G (15 / 16) σ₁ T‖ ≤ C * M * (y ^ 2 / T ^ 2) * (σ₁ - 15 / 16) :=
    norm_hIntegral_le (by linarith) fun σ hσ ↦ hedgeT T hTabs σ ⟨hσ.1, by linarith [hσ.2]⟩
  have hh₃ : ‖HIntegral G σ₁ 2 (-T)‖ ≤ C * M * (y ^ 2 / T ^ 2) * (2 - σ₁) :=
    norm_hIntegral_le hσ₁2 fun σ hσ ↦ hedgeT (-T) hTabs' σ ⟨by linarith [hσ.1], hσ.2⟩
  have hh₄ : ‖HIntegral G σ₁ 2 T‖ ≤ C * M * (y ^ 2 / T ^ 2) * (2 - σ₁) :=
    norm_hIntegral_le hσ₁2 fun σ hσ ↦ hedgeT T hTabs σ ⟨by linarith [hσ.1], hσ.2⟩
  have hh₅ : ‖HIntegral G (15 / 16) σ₁ (u - 2)‖ ≤
      C * M * (4 * (y ^ σ₁ / u ^ 2)) * (σ₁ - 15 / 16) :=
    norm_hIntegral_le (by linarith) (hedgeU (u - 2) (by norm_num [show u - 2 - u = -2 by ring]))
  have hh₆ : ‖HIntegral G (15 / 16) σ₁ (u + 2)‖ ≤
      C * M * (4 * (y ^ σ₁ / u ^ 2)) * (σ₁ - 15 / 16) :=
    norm_hIntegral_le (by linarith) (hedgeU (u + 2) (by norm_num))
  have hn : ‖VIntegral G σ₁ (u - 2) (u + 2)‖ ≤
      6 / η ^ 2 * (4 * (y ^ σ₁ / u ^ 2)) * (u + 2 - (u - 2)) :=
    norm_vIntegral_le (by linarith) hnotch
  set b := y ^ 2 / T ^ 2
  set c := y ^ σ₁ / u ^ 2
  set d := y ^ (15 / 16 : ℝ)
  set e := y ^ σ₁ / (η ^ 2 * u ^ 2)
  have hn' : 6 / η ^ 2 * (4 * c) * (u + 2 - (u - 2)) = 96 * e := by
    simp only [c, e]
    field_simp
    ring
  have hπ : C * M * d * (256 / 225) * Real.pi ≤ 5 * (C * M * d) := by
    have := Real.pi_le_four
    have h0 : 0 ≤ C * M * d := by positivity
    nlinarith
  have hCMb : 0 ≤ C * M * b := by positivity
  have hb₃ : C * M * b * (σ₁ - 15 / 16) ≤ C * M * b * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) hCMb
  have hb₄ : C * M * b * (2 - σ₁) ≤ C * M * b * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) hCMb
  have hb₅ : C * M * (4 * c) * (σ₁ - 15 / 16) ≤ C * M * (4 * c) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [hn'] at hn
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
  have h₁ := norm_sub_le (VIntegral G (15 / 16) (-T) (u - 2) - HIntegral G (15 / 16) σ₁ (-T) +
    HIntegral G (15 / 16) σ₁ (u - 2) + VIntegral G σ₁ (u - 2) (u + 2) +
    VIntegral G (15 / 16) (u + 2) T) (HIntegral G (15 / 16) σ₁ (u + 2))
  have h₂ := norm_add_le (VIntegral G (15 / 16) (-T) (u - 2) - HIntegral G (15 / 16) σ₁ (-T) +
    HIntegral G (15 / 16) σ₁ (u - 2) + VIntegral G σ₁ (u - 2) (u + 2))
    (VIntegral G (15 / 16) (u + 2) T)
  have h₃ := norm_add_le (VIntegral G (15 / 16) (-T) (u - 2) - HIntegral G (15 / 16) σ₁ (-T) +
    HIntegral G (15 / 16) σ₁ (u - 2)) (VIntegral G σ₁ (u - 2) (u + 2))
  have h₄ := norm_add_le (VIntegral G (15 / 16) (-T) (u - 2) - HIntegral G (15 / 16) σ₁ (-T))
    (HIntegral G (15 / 16) σ₁ (u - 2))
  have h₅ := norm_sub_le (VIntegral G (15 / 16) (-T) (u - 2)) (HIntegral G (15 / 16) σ₁ (-T))
  linarith
theorem exists_norm_twistCesaro_le: ∃ K: ℝ, 0 ≤ K ∧ ∀ {k: ℕ} [NeZero k]
    (χ : DirichletCharacter ℂ k) {u y T η : ℝ}, 4 ≤ |u| → |u| + 3 ≤ T → 2 ≤ y →
    (∀ m : ℕ, (m : ℝ) ≠ y) → 0 < η → η ≤ 1 →
    ‖∑ m ∈ Finset.Icc 1 ⌊y⌋₊, twistCoeff χ u m * (1 - m / y)‖ ≤
      K * (y ^ 2 / T + Real.log (k * (T + |u| + 3)) *
        (y ^ 2 / T ^ 2 + y ^ (1 + η) / u ^ 2 + y ^ (15 / 16 : ℝ)) +
        y ^ (1 + η) / (η ^ 2 * u ^ 2)) := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_verticalIntegral_twist_sub_le
  obtain ⟨C₂, hC₂⟩ := norm_logDeriv_LFunction_le
  set C := max C₂ 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  refine ⟨|C₁| + 16 * C + 96, by positivity, ?_⟩
  intro k _ χ u y T η hu hT hy hyN hη hη1
  have hLog : ∀ s : ℂ, 15 / 16 ≤ s.re → s.re ≤ 2 → 1 ≤ ‖s - 1‖ →
      ‖deriv (LFunction χ) s / LFunction χ s‖ ≤ C * Real.log (k * (|s.im| + 3)) := by
    intro s h₁ h₂ h₃
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
    refine (hC₂ k χ s h₁ h₂ h₃).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact Real.log_nonneg (by nlinarith [abs_nonneg s.im])
  have hV := norm_vIntegral_two_twistIntegrand_le χ hC0 hLog hu hT hy hη hη1
  set G := twistIntegrand χ u y with hG
  set M := Real.log (k * (T + |u| + 3)) with hM
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hM0 : 0 ≤ M := Real.log_nonneg (by nlinarith [abs_nonneg u])
  have hT0 : 0 < T := by linarith [abs_nonneg u]
  have htr := hC₁ χ u (y := y) (T := T) hy1 (by linarith [abs_nonneg u])
  have hVI : ‖VerticalIntegral G 2‖ ≤
      ‖VerticalIntegral G 2 - VIntegral G 2 (-T) T‖ + ‖VIntegral G 2 (-T) T‖ := by
    have := norm_sub_norm_le (VerticalIntegral G 2) (VIntegral G 2 (-T) T)
    linarith
  have hS : ‖∑ m ∈ Finset.Icc 1 ⌊y⌋₊, twistCoeff χ u m * (1 - m / y)‖ ≤
      ‖VerticalIntegral G 2‖ := by
    rw [hG, verticalIntegral_twistIntegrand χ u (by linarith) hyN, norm_mul]
    have : (1 : ℝ) ≤ ‖2 * (Real.pi : ℂ) * I‖ := by
      simp [abs_of_pos Real.pi_pos]
      linarith [Real.pi_gt_three]
    exact le_mul_of_one_le_left (norm_nonneg _) this
  set a := y ^ 2 / T
  set b := y ^ 2 / T ^ 2
  set c := y ^ (1 + η) / u ^ 2
  set d := y ^ (15 / 16 : ℝ)
  set e := y ^ (1 + η) / (η ^ 2 * u ^ 2)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hc : 0 ≤ c := by positivity
  have hd : 0 ≤ d := by positivity
  have he : 0 ≤ e := by positivity
  have htr' : C₁ * y ^ 2 / T ≤ |C₁| * a := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) ha
  have h₁ : 0 ≤ (16 * C + 96) * a := by positivity
  have h₂ : 0 ≤ (|C₁| + 96) * (M * (b + c + d)) := by positivity
  have h₃ : 0 ≤ (|C₁| + 16 * C) * e := by positivity
  have h₄ : 0 ≤ C * M * d := by positivity
  have h₅ : 0 ≤ C * M * b := by positivity
  have key : (|C₁| + 16 * C + 96) * (a + M * (b + c + d) + e) -
      (|C₁| * a + (10 * (C * M * d) + 6 * (C * M * b) + 16 * (C * M * c) + 96 * e)) =
      (16 * C + 96) * a + (|C₁| + 96) * (M * (b + c + d)) + 6 * (C * M * d) +
        10 * (C * M * b) + (|C₁| + 16 * C) * e := by ring
  linarith
theorem one_lt_log_three: 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith
theorem cesaro_algebra {K y z M u T η ℓ S: ℝ} (hK0: 0 ≤ K) (hy: 3 ≤ y) (hz0: 0 < z)
    (hyz : 1 ≤ y * z) (hM0 : 0 ≤ M) (hu : 4 ≤ |u|) (hT : T = y ^ 2 + |u| + 3) (hlog : 1 < ℓ)
    (hη : η = 1 / ℓ)
    (h : S ≤ K * (y ^ 2 / T + M * (y ^ 2 / T ^ 2 + y * Real.exp 1 / u ^ 2 + y * z) +
      y * Real.exp 1 / (η ^ 2 * u ^ 2))) :
    y * S ≤ 3 * K * y ^ 2 * ((M + 1) * (z + (1 + ℓ ^ 2) / u ^ 2)) := by
  have hy0 : 0 < y := by linarith
  have hexp : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hu2 : 0 < u ^ 2 := by
    have : 0 < |u| := by linarith
    rw [← sq_abs]
    positivity
  have hyT : y ^ 2 ≤ T := by rw [hT]; linarith [abs_nonneg u]
  have hT0 : 0 < T := by rw [hT]; positivity
  have hq₁ : y ^ 2 / T ≤ 1 := div_le_one_of_le₀ hyT hT0.le
  have hy1 : 1 ≤ y := by linarith
  have hq₂ : y ^ 2 / T ^ 2 ≤ 1 / y := by
    rw [div_le_div_iff₀ (by positivity) hy0]
    have h₁ : y ^ 3 ≤ (y ^ 2) ^ 2 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hy1 (by norm_num)
    have h₂ : (y ^ 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hyT 2
    calc y ^ 2 * y = y ^ 3 := by ring
      _ ≤ 1 * T ^ 2 := by linarith
  have hy2z : y ≤ y ^ 2 * z := by
    calc y = y * 1 := (mul_one y).symm
      _ ≤ y * (y * z) := mul_le_mul_of_nonneg_left hyz hy0.le
      _ = y ^ 2 * z := by ring
  have hq₃ : y * (y ^ 2 / T) ≤ y ^ 2 * z :=
    (mul_le_of_le_one_right hy0.le hq₁).trans hy2z
  have hq₄ : y * (M * (y ^ 2 / T ^ 2)) ≤ M * (y ^ 2 * z) := by
    have h₁ : y * (y ^ 2 / T ^ 2) ≤ 1 := by
      calc y * (y ^ 2 / T ^ 2) ≤ y * (1 / y) := by gcongr
        _ = 1 := by field_simp
    calc y * (M * (y ^ 2 / T ^ 2)) = M * (y * (y ^ 2 / T ^ 2)) := by ring
      _ ≤ M * (y ^ 2 * z) := mul_le_mul_of_nonneg_left (h₁.trans (hy1.trans hy2z)) hM0
  have hq₅ : y * (M * (y * Real.exp 1 / u ^ 2)) ≤ 3 * M * (y ^ 2 / u ^ 2) := by
    rw [show y * (M * (y * Real.exp 1 / u ^ 2)) = Real.exp 1 * (M * (y ^ 2 / u ^ 2)) by ring]
    have : 0 ≤ M * (y ^ 2 / u ^ 2) := by positivity
    nlinarith
  have hq₆ : y * (y * Real.exp 1 / (η ^ 2 * u ^ 2)) ≤ 3 * (ℓ ^ 2 * (y ^ 2 / u ^ 2)) := by
    have hη2 : η ^ 2 * u ^ 2 = u ^ 2 / ℓ ^ 2 := by rw [hη]; field_simp
    rw [hη2, show y * (y * Real.exp 1 / (u ^ 2 / ℓ ^ 2)) =
      Real.exp 1 * (ℓ ^ 2 * (y ^ 2 / u ^ 2)) by field_simp]
    have : 0 ≤ ℓ ^ 2 * (y ^ 2 / u ^ 2) := by positivity
    nlinarith
  have hmain : y * S ≤
      K * (y ^ 2 * z + M * (y ^ 2 * z) + 3 * M * (y ^ 2 / u ^ 2) + M * (y ^ 2 * z) +
        3 * (ℓ ^ 2 * (y ^ 2 / u ^ 2))) := by
    refine (mul_le_mul_of_nonneg_left h hy0.le).trans ?_
    rw [show y * (K * (y ^ 2 / T + M * (y ^ 2 / T ^ 2 + y * Real.exp 1 / u ^ 2 + y * z) +
        y * Real.exp 1 / (η ^ 2 * u ^ 2))) = K * (y * (y ^ 2 / T) + y * (M * (y ^ 2 / T ^ 2)) +
        y * (M * (y * Real.exp 1 / u ^ 2)) + M * (y ^ 2 * z) +
        y * (y * Real.exp 1 / (η ^ 2 * u ^ 2))) by ring]
    gcongr
  have hw : 0 ≤ y ^ 2 / u ^ 2 := by positivity
  have hyz2 : 0 ≤ y ^ 2 * z := by positivity
  have key : 3 * (y ^ 2 * ((M + 1) * (z + (1 + ℓ ^ 2) / u ^ 2))) -
      (y ^ 2 * z + M * (y ^ 2 * z) + 3 * M * (y ^ 2 / u ^ 2) + M * (y ^ 2 * z) +
        3 * (ℓ ^ 2 * (y ^ 2 / u ^ 2))) =
      2 * (y ^ 2 * z) + M * (y ^ 2 * z) + 3 * (y ^ 2 / u ^ 2) +
        3 * (M * ℓ ^ 2 * (y ^ 2 / u ^ 2)) := by ring
  have h₁ : 0 ≤ M * ℓ ^ 2 * (y ^ 2 / u ^ 2) := by positivity
  have h₂ : 0 ≤ M * (y ^ 2 * z) := mul_nonneg hM0 hyz2
  calc y * S
      ≤ K * (3 * (y ^ 2 * ((M + 1) * (z + (1 + ℓ ^ 2) / u ^ 2)))) :=
        hmain.trans (mul_le_mul_of_nonneg_left (by linarith) hK0)
    _ = 3 * K * y ^ 2 * ((M + 1) * (z + (1 + ℓ ^ 2) / u ^ 2)) := by ring
theorem exists_mul_norm_twistCesaro_le: ∃ K: ℝ, 0 ≤ K ∧ ∀ {k: ℕ} [NeZero k]
    (χ : DirichletCharacter ℂ k) {u y : ℝ}, 4 ≤ |u| → 3 ≤ y → (∀ m : ℕ, (m : ℝ) ≠ y) →
    y * ‖∑ m ∈ Finset.Icc 1 ⌊y⌋₊, twistCoeff χ u m * (1 - m / y)‖ ≤
      K * y ^ 2 * ((Real.log (k * (y ^ 2 + 2 * |u| + 6)) + 1) *
        (y ^ (-(1 / 16) : ℝ) + (1 + Real.log y ^ 2) / u ^ 2)) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_twistCesaro_le
  refine ⟨3 * K, by positivity, ?_⟩
  intro k _ χ u y hu hy hyN
  have hy0 : 0 < y := by linarith
  have hlog : 1 < Real.log y :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hy)
  set ℓ := Real.log y with hℓ
  set η := 1 / ℓ with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one (by linarith)]; linarith
  set T := y ^ 2 + |u| + 3 with hT
  have h := hK χ (T := T) (η := η) hu (by nlinarith [abs_nonneg u]) (by linarith) hyN hη0 hη1
  have hTu : T + |u| + 3 = y ^ 2 + 2 * |u| + 6 := by ring
  rw [hTu] at h
  set M := Real.log (k * (y ^ 2 + 2 * |u| + 6)) with hM
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hM0 : 0 ≤ M := Real.log_nonneg (by nlinarith [abs_nonneg u])
  have he : y ^ (1 + η) = y * Real.exp 1 := by
    rw [Real.rpow_add hy0, Real.rpow_one, Real.rpow_def_of_pos hy0, ← hℓ, hη,
      mul_one_div_cancel (by linarith)]
  have h1516 : y ^ (15 / 16 : ℝ) = y * y ^ (-(1 / 16) : ℝ) := by
    rw [← Real.rpow_one_add' hy0.le (by norm_num)]
    norm_num
  rw [he, h1516] at h
  set z := y ^ (-(1 / 16) : ℝ) with hz
  have hz0 : 0 < z := by positivity
  have hyz : 1 ≤ y * z := by
    rw [hz, ← Real.rpow_one_add' hy0.le (by norm_num)]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  exact cesaro_algebra hK0 hy hz0 hyz hM0 hu hT hlog hη h
theorem norm_twistCoeff_le {k: ℕ} (χ: DirichletCharacter ℂ k) (u: ℝ) (n: ℕ) :
    ‖twistCoeff χ u n‖ ≤ Λ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [twistCoeff]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [twistCoeff, norm_mul, norm_mul, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    Real.rpow_zero, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
  calc ‖χ n‖ * Λ n ≤ 1 * Λ n := by
        gcongr
        exact DirichletCharacter.norm_le_one χ n
    _ = Λ n := one_mul _
theorem Icc_one_eq_Ioc_zero (N: ℕ): Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega
theorem norm_sum_twistCoeff_le {k: ℕ} (χ: DirichletCharacter ℂ k) (u: ℝ) (N m: ℕ)
    (hm : 1 ≤ m) :
    ‖∑ n ∈ Finset.Icc 1 N, twistCoeff χ u n‖ ≤
      (((N : ℝ) + 1 / 2 + m) * ‖∑ n ∈ Finset.Icc 1 ⌊(N : ℝ) + 1 / 2 + m⌋₊,
          twistCoeff χ u n * (1 - n / (((N : ℝ) + 1 / 2 + m : ℝ) : ℂ))‖ +
        ((N : ℝ) + 1 / 2) * ‖∑ n ∈ Finset.Icc 1 ⌊(N : ℝ) + 1 / 2⌋₊,
          twistCoeff χ u n * (1 - n / (((N : ℝ) + 1 / 2 : ℝ) : ℂ))‖) / m +
        m * Real.log (N + m) := by
  set a := twistCoeff χ u
  set y₀ : ℝ := N + 1 / 2 with hy₀
  set y₁ : ℝ := N + 1 / 2 + m with hy₁
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hy₀0 : 0 < y₀ := by positivity
  have hy₁0 : 0 < y₁ := by positivity
  have hfl₀ : ⌊y₀⌋₊ = N := by
    rw [Nat.floor_eq_iff hy₀0.le]
    constructor <;> linarith
  have hfl₁ : ⌊y₁⌋₊ = N + m := by
    rw [Nat.floor_eq_iff hy₁0.le, hy₁]
    push_cast
    constructor <;> linarith
  have hΦ : ∀ y : ℝ, 0 < y → (y : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n * (1 - n / y) =
      ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n * ((y : ℂ) - n) := by
    intro y hy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
    field_simp
  set R := ∑ n ∈ Finset.Ioc N (N + m), a n * ((y₁ : ℂ) - n) with hR
  have hid : (m : ℂ) * ∑ n ∈ Finset.Icc 1 N, a n =
      (y₁ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊y₁⌋₊, a n * (1 - n / y₁) -
        (y₀ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊y₀⌋₊, a n * (1 - n / y₀) - R := by
    rw [hΦ y₁ hy₁0, hΦ y₀ hy₀0, hfl₀, hfl₁, Icc_one_eq_Ioc_zero, Icc_one_eq_Ioc_zero,
      ← Finset.sum_Ioc_consecutive _ (Nat.zero_le N) (Nat.le_add_right N m), hR,
      show ∀ X Y Z : ℂ, X + Y - Z - Y = X - Z from fun X Y Z ↦ by ring,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hy₁, hy₀]
    push_cast
    ring
  have hRle : ‖R‖ ≤ m * (m * Real.log (N + m)) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
    have hlog : 0 ≤ Real.log (N + m) := Real.log_nonneg (by linarith)
    calc ‖R‖ ≤ ∑ n ∈ Finset.Ioc N (N + m), ‖a n * ((y₁ : ℂ) - n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc N (N + m), m * Real.log (N + m) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Ioc] at hn
          have hn₁ : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn.1
          have hn₂ : (n : ℝ) ≤ N + m := by exact_mod_cast hn.2
          have hyn : ‖(y₁ : ℂ) - n‖ ≤ m := by
            rw [show (y₁ : ℂ) - n = ((y₁ - n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            linarith
          have han : ‖a n‖ ≤ Real.log (N + m) :=
            (norm_twistCoeff_le χ u n).trans (vonMangoldt_le_log.trans
              (Real.log_le_log (by linarith) hn₂))
          rw [norm_mul, mul_comm (m : ℝ)]
          exact mul_le_mul han hyn (norm_nonneg _) hlog
      _ = m * (m * Real.log (N + m)) := by
          rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]
  have hnorm := congrArg norm hid
  rw [norm_mul, Complex.norm_natCast] at hnorm
  have h₁ := norm_sub_le ((y₁ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊y₁⌋₊, a n * (1 - n / y₁) -
    (y₀ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊y₀⌋₊, a n * (1 - n / y₀)) R
  have h₂ := norm_sub_le ((y₁ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊y₁⌋₊, a n * (1 - n / y₁))
    ((y₀ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊y₀⌋₊, a n * (1 - n / y₀))
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hy₁0.le,
    Real.norm_of_nonneg hy₀0.le] at h₂
  rw [div_add' _ _ _ hm0.ne', le_div_iff₀ hm0]
  linarith
noncomputable def primeCoeff {k : ℕ} (χ : DirichletCharacter ℂ k) (u : ℝ) (n : ℕ) : ℂ :=
  if n.Prime then χ n * (n : ℂ) ^ ((u : ℂ) * I) * Real.log n else 0
theorem norm_sum_twistCoeff_sub_primeCoeff_le {k: ℕ} (χ: DirichletCharacter ℂ k) (u: ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ n ∈ Finset.Icc 1 N, twistCoeff χ u n - ∑ n ∈ Finset.Icc 1 N, primeCoeff χ u n‖ ≤
      2 * √N * Real.log N := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n, ‖twistCoeff χ u n - primeCoeff χ u n‖ ≤ if n.Prime then 0 else Λ n := by
    intro n
    by_cases hn : n.Prime
    · simp only [hn, primeCoeff, twistCoeff, vonMangoldt_apply_prime hn, ↓reduceIte,
        norm_le_zero_iff]
      push_cast
      ring
    · simp only [hn, primeCoeff, ↓reduceIte, sub_zero]
      exact norm_twistCoeff_le χ u n
  refine (Finset.sum_le_sum fun n _ ↦ hterm n).trans ?_
  have hψθ := Chebyshev.psi_sub_theta_eq_sum_not_prime (N : ℝ)
  rw [Nat.floor_natCast, Finset.sum_filter] at hψθ
  rw [Icc_one_eq_Ioc_zero]
  calc ∑ n ∈ Finset.Ioc 0 N, (if n.Prime then 0 else Λ n)
      = ∑ n ∈ Finset.Ioc 0 N, (if ¬n.Prime then Λ n else 0) :=
        Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> rfl
    _ = Chebyshev.psi N - Chebyshev.theta N := hψθ.symm
    _ ≤ 2 * √N * Real.log N := Chebyshev.psi_sub_theta_le (by exact_mod_cast hN)
theorem norm_sum_mul_le_of_antitone {w: ℕ → ℝ} {c: ℕ → ℂ} {m n: ℕ} {B: ℝ} (hB0: 0 ≤ B)
    (hw : ∀ i, m < i → w (i + 1) ≤ w i) (hw0 : ∀ i, 0 ≤ w i)
    (hB : ∀ j, m ≤ j → j ≤ n → ‖∑ i ∈ Finset.Ioc m j, c i‖ ≤ B) :
    ‖∑ i ∈ Finset.Ioc m n, (w i : ℂ) * c i‖ ≤ B * w (m + 1) := by
  rcases lt_or_ge n m with hnm | hmn
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    exact mul_nonneg hB0 (hw0 _)
  have key : ∀ j, m ≤ j → j ≤ n → ‖∑ i ∈ Finset.Ioc m j, (w i : ℂ) * c i -
      (w (j + 1) : ℂ) * ∑ i ∈ Finset.Ioc m j, c i‖ ≤ B * (w (m + 1) - w (j + 1)) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp [Finset.Ioc_eq_empty_of_le le_rfl]
    | succ j hj ih =>
      intro hjn
      have ih := ih (by omega)
      rw [Finset.sum_Ioc_succ_top hj, Finset.sum_Ioc_succ_top hj]
      have hrw : ∑ i ∈ Finset.Ioc m j, (w i : ℂ) * c i + (w (j + 1) : ℂ) * c (j + 1) -
          (w (j + 1 + 1) : ℂ) * (∑ i ∈ Finset.Ioc m j, c i + c (j + 1)) =
          (∑ i ∈ Finset.Ioc m j, (w i : ℂ) * c i - (w (j + 1) : ℂ) * ∑ i ∈ Finset.Ioc m j, c i) +
            ((w (j + 1) - w (j + 1 + 1) : ℝ) : ℂ) * (∑ i ∈ Finset.Ioc m j, c i + c (j + 1)) := by
        push_cast
        ring
      rw [hrw]
      refine (norm_add_le _ _).trans ?_
      have hwj : 0 ≤ w (j + 1) - w (j + 1 + 1) := sub_nonneg.mpr (hw _ (by omega))
      have hC : ‖∑ i ∈ Finset.Ioc m j, c i + c (j + 1)‖ ≤ B := by
        rw [← Finset.sum_Ioc_succ_top hj]
        exact hB _ (by omega) hjn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwj]
      nlinarith
  have h := key n hmn le_rfl
  have hn := hB n hmn le_rfl
  have h₁ := norm_sub_norm_le (∑ i ∈ Finset.Ioc m n, (w i : ℂ) * c i)
    ((w (n + 1) : ℂ) * ∑ i ∈ Finset.Ioc m n, c i)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 _)] at h₁
  nlinarith [hw0 (n + 1)]
theorem sum_prime_eq_sum_primeCoeff {k: ℕ} (χ: DirichletCharacter ℂ k) (u: ℝ) (a b: ℕ) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, χ p * (p : ℂ) ^ ((-1 : ℂ) + (u : ℂ) * I) =
      ∑ n ∈ Finset.Ioc a b, (((n : ℝ) * Real.log n)⁻¹ : ℝ) * primeCoeff χ u n := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [primeCoeff]
  split_ifs with hn
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
    have hlog : (Real.log n : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hn.one_lt)).ne'
    have hlog' : Complex.log n ≠ 0 := by
      rwa [← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg n)]
    rw [cpow_add _ _ hn0, cpow_neg_one]
    push_cast
    field_simp
  · rw [mul_zero]
theorem natCast_ne_add_half (j n: ℕ): (n: ℝ) ≠ j + 1 / 2 := by
  intro h
  have h₂ : ((2 * n : ℕ) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have := Nat.cast_injective h₂
  omega
theorem exists_norm_sum_primeCoeff_le: ∃ K: ℝ, 0 ≤ K ∧ ∀ {k: ℕ} [NeZero k]
    (χ : DirichletCharacter ℂ k) {u : ℝ} {j m : ℕ} {D : ℝ}, 4 ≤ |u| → 3 ≤ j → 1 ≤ m →
    (∀ y : ℝ, (j : ℝ) ≤ y → y ≤ j + m + 1 →
      (Real.log (k * (y ^ 2 + 2 * |u| + 6)) + 1) *
        (y ^ (-(1 / 16) : ℝ) + (1 + Real.log y ^ 2) / u ^ 2) ≤ D) →
    ‖∑ n ∈ Finset.Icc 1 j, primeCoeff χ u n‖ ≤
      2 * K * ((j : ℝ) + m + 1) ^ 2 * D / m + m * Real.log (j + m) +
        2 * √j * Real.log j := by
  obtain ⟨K, hK0, hK⟩ := exists_mul_norm_twistCesaro_le
  refine ⟨K, hK0, ?_⟩
  intro k _ χ u j m D hu hj hm hD
  have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hS : ∀ y : ℝ, (j : ℝ) ≤ y → y ≤ j + m + 1 → (∀ n : ℕ, (n : ℝ) ≠ y) →
      y * ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, twistCoeff χ u n * (1 - n / (y : ℂ))‖ ≤
        K * ((j : ℝ) + m + 1) ^ 2 * D := by
    intro y hy₁ hy₂ hyN
    refine (hK χ hu (by linarith) hyN).trans ?_
    have hΔ := hD y hy₁ hy₂
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
    have hΔ0 : 0 ≤ (Real.log (k * (y ^ 2 + 2 * |u| + 6)) + 1) *
        (y ^ (-(1 / 16) : ℝ) + (1 + Real.log y ^ 2) / u ^ 2) := by
      have : 0 ≤ Real.log (k * (y ^ 2 + 2 * |u| + 6)) :=
        Real.log_nonneg (by nlinarith [abs_nonneg u, sq_nonneg y])
      have : 0 < y := by linarith
      positivity
    rw [mul_assoc, mul_assoc]
    gcongr
    linarith
  have h₀ := hS ((j : ℝ) + 1 / 2) (by linarith) (by linarith) (fun n ↦ natCast_ne_add_half j n)
  have h₁ := hS ((j : ℝ) + 1 / 2 + m) (by linarith) (by linarith) (fun n ↦ by
    have := natCast_ne_add_half (j + m) n
    push_cast at this
    rwa [add_right_comm] at this)
  have hdiff := norm_sum_twistCoeff_le χ u j m hm
  have hpp := norm_sum_twistCoeff_sub_primeCoeff_le χ u (N := j) (by omega)
  have hsum := norm_sub_le (∑ n ∈ Finset.Icc 1 j, twistCoeff χ u n)
    (∑ n ∈ Finset.Icc 1 j, twistCoeff χ u n - ∑ n ∈ Finset.Icc 1 j, primeCoeff χ u n)
  rw [sub_sub_cancel] at hsum
  have hdiv : (((j : ℝ) + 1 / 2 + m) * ‖∑ n ∈ Finset.Icc 1 ⌊(j : ℝ) + 1 / 2 + m⌋₊,
        twistCoeff χ u n * (1 - n / (((j : ℝ) + 1 / 2 + m : ℝ) : ℂ))‖ +
      ((j : ℝ) + 1 / 2) * ‖∑ n ∈ Finset.Icc 1 ⌊(j : ℝ) + 1 / 2⌋₊,
        twistCoeff χ u n * (1 - n / (((j : ℝ) + 1 / 2 : ℝ) : ℂ))‖) / m ≤
      2 * K * ((j : ℝ) + m + 1) ^ 2 * D / m := by
    gcongr
    linarith
  linarith
theorem norm_sum_prime_le {k: ℕ} (χ: DirichletCharacter ℂ k) (u: ℝ) {a b: ℕ} {B: ℝ}
    (ha : 1 ≤ a) (hB0 : 0 ≤ B)
    (hB : ∀ j, a ≤ j → j ≤ b → ‖∑ n ∈ Finset.Icc 1 j, primeCoeff χ u n‖ ≤ B) :
    ‖∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, χ p * (p : ℂ) ^ ((-1 : ℂ) + (u : ℂ) * I)‖ ≤
      2 * B * (((a + 1 : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ))⁻¹ := by
  rw [sum_prime_eq_sum_primeCoeff]
  refine norm_sum_mul_le_of_antitone (by positivity) (fun i hi ↦ ?_) (fun i ↦ ?_)
    (fun j hj hjb ↦ ?_)
  · have hi1 : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
    have hpos : 0 < (i : ℝ) * Real.log i :=
      mul_pos (by linarith) (Real.log_pos (by linarith))
    refine inv_anti₀ hpos ?_
    push_cast
    exact mul_le_mul (by linarith) (Real.log_le_log (by linarith) (by linarith))
      (Real.log_nonneg (by linarith)) (by linarith)
  · exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  · have hsplit : ∑ n ∈ Finset.Ioc a j, primeCoeff χ u n =
        ∑ n ∈ Finset.Icc 1 j, primeCoeff χ u n - ∑ n ∈ Finset.Icc 1 a, primeCoeff χ u n := by
      rw [Icc_one_eq_Ioc_zero, Icc_one_eq_Ioc_zero,
        ← Finset.sum_Ioc_consecutive _ (Nat.zero_le a) hj, add_sub_cancel_left]
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    linarith [hB j hj hjb, hB a le_rfl (hj.trans hjb)]
theorem cesaroError_le {A l x H y u: ℝ} {k: ℕ} (hA: 1 ≤ A) (hL: 3 ≤ l) (hx: 20 ≤ x)
    (hLx : l = Real.log x) (hk : 1 ≤ k) (hkx : (k : ℝ) ≤ x)
    (hHQ : l ^ (2 * A + 2) ≤ H ^ (1 / 32 : ℝ)) (hH : 16 ≤ H) (hHx : H ≤ x) (hy₁ : H - 1 ≤ y)
    (hy₂ : y ≤ 4 * H) (hu : l ^ (A + 2) ≤ |u|) (hux : |u| ≤ x ^ 3) :
    (Real.log (k * (y ^ 2 + 2 * |u| + 6)) + 1) *
      (y ^ (-(1 / 16) : ℝ) + (1 + Real.log y ^ 2) / u ^ 2) ≤ 36 * (l ^ (-A)) ^ 2 := by
  have hL0 : 0 < l := by linarith
  have hy0 : 0 < y := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set P := l ^ A with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow (by linarith) (by linarith)
  have hPA : l ^ (2 * A + 2) = l ^ 2 * P ^ 2 := by
    rw [show 2 * A + 2 = A + A + 2 by ring, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_two]
    ring
  have hPE : l ^ (A + 2) = l ^ 2 * P := by
    rw [Real.rpow_add hL0, Real.rpow_two]
    ring
  rw [Real.rpow_neg hL0.le, ← hP]
  have hM : Real.log (k * (y ^ 2 + 2 * |u| + 6)) + 1 ≤ 6 * l := by
    have hy4 : y ^ 2 ≤ 16 * x ^ 2 := by
      have := pow_le_pow_left₀ hy0.le (show y ≤ 4 * x by linarith) 2
      linarith [show (4 * x) ^ 2 = 16 * x ^ 2 by ring]
    have hpoly : k * (y ^ 2 + 2 * |u| + 6) ≤ x ^ 5 := by
      calc k * (y ^ 2 + 2 * |u| + 6) ≤ x * (16 * x ^ 2 + 2 * x ^ 3 + 6) := by
            gcongr
          _ = 2 * x ^ 4 + 16 * x ^ 3 + 6 * x := by ring
          _ ≤ x ^ 5 := by
            have hx0 : 0 < x := by linarith
            have h3 := pow_pos hx0 3
            have h4 := pow_pos hx0 4
            have e1 : 16 * x ^ 3 ≤ x ^ 4 := by nlinarith
            have e2 : 6 * x ≤ x ^ 4 := by nlinarith
            have e3 : 4 * x ^ 4 ≤ x ^ 5 := by nlinarith
            linarith
    have hlog : Real.log (k * (y ^ 2 + 2 * |u| + 6)) ≤ 5 * l := by
      have h5 : Real.log (x ^ 5) = 5 * Real.log x := by
        rw [Real.log_pow]
        norm_num
      rw [hLx, ← h5]
      exact Real.log_le_log (mul_pos (by linarith) (by positivity)) (by exact_mod_cast hpoly)
    linarith
  have hz : y ^ (-(1 / 16) : ℝ) ≤ (l ^ 2 * P ^ 2)⁻¹ := by
    have hsq : H ^ (1 / 2 : ℝ) ≤ y := by
      rw [← Real.sqrt_eq_rpow]
      have h4 : 4 ≤ √H := by
        rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
        exact Real.sqrt_le_sqrt hH
      have := Real.sq_sqrt (show 0 ≤ H by linarith)
      have h₂ : 4 * √H ≤ √H * √H := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg H)
      nlinarith
    have h1 : H ^ (1 / 32 : ℝ) ≤ y ^ (1 / 16 : ℝ) := by
      calc H ^ (1 / 32 : ℝ) = (H ^ (1 / 2 : ℝ)) ^ (1 / 16 : ℝ) := by
            rw [← Real.rpow_mul (by linarith)]
            norm_num
        _ ≤ y ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) hsq (by norm_num)
    rw [Real.rpow_neg hy0.le, ← hPA]
    exact inv_anti₀ (by positivity) (hHQ.trans h1)
  have hlogy : 1 + Real.log y ^ 2 ≤ 5 * l ^ 2 := by
    have h₁ : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have h₂ : Real.log y ≤ 2 * l := by
      have h4 : Real.log 4 ≤ l := by
        rw [hLx]
        exact Real.log_le_log (by norm_num) (by linarith)
      calc Real.log y ≤ Real.log (4 * x) := Real.log_le_log hy0 (by linarith)
        _ = Real.log 4 + l := by rw [Real.log_mul (by norm_num) (by linarith), hLx]
        _ ≤ 2 * l := by linarith
    nlinarith
  have hu2 : (l ^ 2 * P) ^ 2 ≤ u ^ 2 := by
    rw [← hPE, ← sq_abs u]
    exact pow_le_pow_left₀ (by positivity) hu 2
  have hw : (1 + Real.log y ^ 2) / u ^ 2 ≤ 5 * l ^ 2 / (l ^ 2 * P) ^ 2 :=
    div_le_div₀ (by positivity) hlogy (by positivity) hu2
  have hM0 : 0 ≤ Real.log (k * (y ^ 2 + 2 * |u| + 6)) + 1 := by
    have : 0 ≤ Real.log (k * (y ^ 2 + 2 * |u| + 6)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hk1 (by nlinarith [abs_nonneg u]))
    linarith
  calc (Real.log (k * (y ^ 2 + 2 * |u| + 6)) + 1) *
        (y ^ (-(1 / 16) : ℝ) + (1 + Real.log y ^ 2) / u ^ 2)
      ≤ 6 * l * ((l ^ 2 * P ^ 2)⁻¹ + 5 * l ^ 2 / (l ^ 2 * P) ^ 2) :=
        mul_le_mul hM (add_le_add hz hw) (by positivity) (by positivity)
    _ = 36 * (P⁻¹) ^ 2 / l := by
        field_simp
        ring
    _ ≤ 36 * (P⁻¹) ^ 2 := div_le_self (by positivity) (by linarith)
theorem log_mul_le_two_mul_log {c H: ℝ} (hc: 0 < c) (hcH: c ≤ H) :
    Real.log (c * H) ≤ 2 * Real.log H := by
  have hH : 0 < H := hc.trans_le hcH
  rw [Real.log_mul hc.ne' hH.ne', two_mul]
  linarith [Real.log_le_log hc hcH]
theorem partial_bound_aux {K H ε j m: ℝ} (hK0: 0 ≤ K) (hH16: 16 ≤ H) (hε0: 0 < ε)
    (hHε : 1 ≤ H * ε) (hsqrtHε : √H ≤ H * ε) (hj₁' : H - 1 ≤ j) (hj₂' : j ≤ 2 * H)
    (hmlo : H * ε ≤ m) (hm2 : m ≤ 2 * (H * ε)) (hmH : m ≤ H) (hlogH : 1 ≤ Real.log H) :
    2 * K * (j + m + 1) ^ 2 * (36 * ε ^ 2) / m + m * Real.log (j + m) +
        2 * √j * Real.log j ≤ (1152 * K + 12) * (H * ε * Real.log H) := by
  have hH0 : 0 < H := by linarith
  have hm0 : 0 < m := by linarith
  have hT₁ : 2 * K * ((j : ℝ) + m + 1) ^ 2 * (36 * ε ^ 2) / m ≤
      1152 * K * (H * ε * Real.log H) := by
    have hjm : ((j : ℝ) + m + 1) ^ 2 ≤ (4 * H) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc 2 * K * ((j : ℝ) + m + 1) ^ 2 * (36 * ε ^ 2) / m
        ≤ 2 * K * (4 * H) ^ 2 * (36 * ε ^ 2) / (H * ε) := by
          gcongr
      _ = 1152 * K * (H * ε) := by
          field_simp
          ring
      _ ≤ 1152 * K * (H * ε * Real.log H) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hlogH)
            (by positivity)
  have hT₂ : (m : ℝ) * Real.log (j + m) ≤ 4 * (H * ε * Real.log H) := by
    have hlog : Real.log (j + m) ≤ 2 * Real.log H :=
      (Real.log_le_log (by linarith) (by linarith : (j : ℝ) + m ≤ 3 * H)).trans
        (log_mul_le_two_mul_log (by norm_num) (by linarith))
    calc (m : ℝ) * Real.log (j + m) ≤ (2 * (H * ε)) * (2 * Real.log H) :=
          mul_le_mul hm2 hlog (Real.log_nonneg (by linarith)) (by positivity)
      _ = 4 * (H * ε * Real.log H) := by ring
  have hT₃ : 2 * √j * Real.log j ≤ 8 * (H * ε * Real.log H) := by
    have hsj : √(j : ℝ) ≤ 2 * √H := by
      calc √(j : ℝ) ≤ √(2 * H) := Real.sqrt_le_sqrt hj₂'
        _ = √2 * √H := Real.sqrt_mul (by norm_num) H
        _ ≤ 2 * √H := by
            gcongr
            rw [Real.sqrt_le_left (by norm_num)]
            norm_num
    have hlj : Real.log j ≤ 2 * Real.log H :=
      (Real.log_le_log (by linarith) hj₂').trans
        (log_mul_le_two_mul_log (by norm_num) (by linarith))
    calc 2 * √j * Real.log j ≤ 2 * (2 * √H) * (2 * Real.log H) := by
          gcongr
          exact Real.log_nonneg (by linarith)
      _ = 8 * (√H * Real.log H) := by ring
      _ ≤ 8 * (H * ε * Real.log H) := by gcongr
  linarith
theorem exists_norm_sum_prime_le_of_large: ∃ κ: ℝ, ∀ {A l x H lo hi u: ℝ} {k: ℕ}
    [NeZero k] (χ : DirichletCharacter ℂ k), 1 ≤ A → 3 ≤ l → 20 ≤ x → l = Real.log x →
    (k : ℝ) ≤ x → l ^ (2 * A + 2) ≤ H ^ (1 / 32 : ℝ) → 1 ≤ H → H ≤ x → H ≤ lo →
    hi ≤ 2 * H → l ^ (A + 2) ≤ |u| → |u| ≤ x ^ 3 →
    ‖∑ p ∈ (Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime,
        χ p * (p : ℂ) ^ ((-1 : ℂ) + (u : ℂ) * I)‖ ≤ κ * l ^ (-A) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_sum_primeCoeff_le
  refine ⟨2304 * K + 24, ?_⟩
  intro A l x H lo hi u k _ χ hA hl hx hlx hkx hHQ hH1 hHx hlo hhi hu hux
  have hl0 : 0 < l := by linarith
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  set P := l ^ A with hP
  have hlP : l ≤ P := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ l) hA
    rwa [Real.rpow_one] at this
  have hPA : l ^ (2 * A + 2) = l ^ 2 * P ^ 2 := by
    rw [show 2 * A + 2 = A + A + 2 by ring, Real.rpow_add hl0, Real.rpow_add hl0, Real.rpow_two]
    ring
  have hPE : l ^ (A + 2) = l ^ 2 * P := by
    rw [Real.rpow_add hl0, Real.rpow_two]
    ring
  set ε := l ^ (-A) with hε
  have hεP : ε = P⁻¹ := by rw [hε, Real.rpow_neg hl0.le]
  have hP0 : 0 < P := by linarith
  have hε0 : 0 < ε := by rw [hεP]; positivity
  have hQH : H ^ (1 / 32 : ℝ) ≤ √H := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
  have hsqrtH : √H ≤ H := by
    rw [Real.sqrt_le_left (by linarith)]
    exact le_self_pow₀ hH1 two_ne_zero
  have hbig : l ^ 2 * P ^ 2 ≤ √H := hPA ▸ (hHQ.trans hQH)
  have hl9 : 9 ≤ l ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hl 2
    norm_num at this
    exact this
  have hP9 : 9 ≤ P ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) (hl.trans hlP) 2
    norm_num at this
    exact this
  have hP2 : P ≤ l ^ 2 * P ^ 2 := by
    have h₁ : P ≤ P ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
    have h₂ : P ^ 2 ≤ l ^ 2 * P ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    linarith
  have hPsq : P ≤ √H := hP2.trans hbig
  have h81 : 81 ≤ l ^ 2 * P ^ 2 := by
    have := mul_le_mul hl9 hP9 (by norm_num) (by linarith)
    linarith
  have hH16 : 16 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have hHε : 1 ≤ H * ε := by
    rw [hεP, ← div_eq_mul_inv, le_div_iff₀ hP0]
    linarith
  have hsqrtHε : √H ≤ H * ε := by
    rw [hεP, ← div_eq_mul_inv, le_div_iff₀ hP0]
    calc √H * P ≤ √H * √H := mul_le_mul_of_nonneg_left hPsq (Real.sqrt_nonneg H)
      _ = H := Real.mul_self_sqrt hH0.le
  have hε3 : ε ≤ 1 / 3 := by
    rw [hεP]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hlogH : 1 ≤ Real.log H := by
    have := one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by linarith : (3 : ℝ) ≤ H))
    linarith
  set m := ⌈H * ε⌉₊ with hm
  have hmlo : H * ε ≤ m := Nat.le_ceil _
  have hmhi : (m : ℝ) < H * ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm1 : 1 ≤ m := Nat.one_le_ceil_iff.mpr (by positivity)
  have hm2 : (m : ℝ) ≤ 2 * (H * ε) := by linarith
  have hmH : (m : ℝ) ≤ H := by
    have := mul_le_mul_of_nonneg_left hε3 hH0.le
    linarith
  have hlo0 : 0 ≤ lo := by linarith
  have hN₁ : H < (⌊lo⌋₊ : ℝ) + 1 := hlo.trans_lt (Nat.lt_floor_add_one lo)
  have hN₁15 : 15 ≤ ⌊lo⌋₊ := by
    have : (14 : ℝ) < ⌊lo⌋₊ := by linarith
    exact_mod_cast this
  have hN₂ : ∀ j : ℕ, j ≤ ⌊hi⌋₊ → (j : ℝ) ≤ 2 * H := fun j hj ↦ by
    have : (j : ℝ) ≤ ⌊hi⌋₊ := by exact_mod_cast hj
    rcases le_or_gt 0 hi with h | h
    · linarith [Nat.floor_le h]
    · rw [Nat.floor_of_nonpos h.le, Nat.cast_zero] at this
      linarith
  set B₀ := (1152 * K + 12) * (H * ε * Real.log H) with hB₀
  have hB : ∀ j, ⌊lo⌋₊ ≤ j → j ≤ ⌊hi⌋₊ → ‖∑ n ∈ Finset.Icc 1 j, primeCoeff χ u n‖ ≤ B₀ := by
    intro j hj₁ hj₂
    have hj₁' : H - 1 ≤ (j : ℝ) := by
      have : (⌊lo⌋₊ : ℝ) ≤ j := by exact_mod_cast hj₁
      linarith
    have hj₂' := hN₂ j hj₂
    have hj3 : 3 ≤ j := by
      have : (2 : ℝ) < j := by linarith
      exact_mod_cast this
    have hu4 : 4 ≤ |u| := by
      rw [hPE] at hu
      have := mul_le_mul hl9 (hl.trans hlP) (by norm_num) (by linarith)
      linarith
    have h := hK χ (u := u) (j := j) (m := m) (D := 36 * ε ^ 2) hu4 hj3 hm1 fun y hy₁ hy₂ ↦
      cesaroError_le hA hl hx hlx hk hkx hHQ hH16 hHx (by linarith) (by linarith) hu hux
    refine h.trans ?_
    exact partial_bound_aux hK0 hH16 hε0 hHε hsqrtHε hj₁' hj₂' hmlo hm2 hmH hlogH
  have hB0 : 0 ≤ B₀ := by positivity
  refine (norm_sum_prime_le χ u (by omega) hB0 hB).trans ?_
  have hw : (((⌊lo⌋₊ + 1 : ℕ) : ℝ) * Real.log ((⌊lo⌋₊ + 1 : ℕ) : ℝ))⁻¹ ≤ (H * Real.log H)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    push_cast
    exact mul_le_mul hN₁.le (Real.log_le_log hH0 hN₁.le) (by linarith) (by linarith)
  calc 2 * B₀ * (((⌊lo⌋₊ + 1 : ℕ) : ℝ) * Real.log ((⌊lo⌋₊ + 1 : ℕ) : ℝ))⁻¹
      ≤ 2 * B₀ * (H * Real.log H)⁻¹ := by gcongr
    _ = (2304 * K + 24) * ε := by
        rw [hB₀]
        field_simp
        ring
open Filter in
theorem eventually_log_bounds (Cm B: ℝ) (hB: 0 < B): ∀ᶠ x: ℝ in atTop,
    3 ≤ Real.log x ∧ Real.log x ^ Cm ≤ x ∧
      Real.log x ^ B ≤ Real.exp (Real.log x / Real.log (Real.log x) ^ 22 / 32) := by
  have hlog := Real.tendsto_log_atTop
  have h₁ := (Real.isLittleO_log_id_atTop.comp_tendsto hlog).bound
    (c := 1 / (|Cm| + 1)) (by positivity)
  have h₂ := ((Real.isLittleO_pow_log_id_atTop (n := 23)).comp_tendsto hlog).bound
    (c := 1 / (32 * B + 1)) (by positivity)
  filter_upwards [hlog.eventually_ge_atTop 3, eventually_ge_atTop 1, h₁, h₂]
    with x hL hx hx₁ hx₂
  simp only [Function.comp_apply, id, Real.norm_eq_abs] at hx₁ hx₂
  have hL0 : 0 < Real.log x := by linarith
  have hT : 1 < Real.log (Real.log x) :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hL)
  rw [abs_of_pos hL0, abs_of_pos (by linarith : (0 : ℝ) < Real.log (Real.log x))] at hx₁
  rw [abs_of_pos hL0, abs_of_pos (pow_pos (by linarith) 23)] at hx₂
  set l := Real.log x with hLdef
  set T := Real.log l with hTdef
  refine ⟨hL, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos hL0, ← hTdef]
    calc Real.exp (T * Cm) ≤ Real.exp l := by
          refine Real.exp_le_exp.mpr ?_
          have h₃ : T * Cm ≤ T * |Cm| := mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
          have h₄ : T * |Cm| ≤ l := by
            have := mul_le_mul_of_nonneg_left hx₁ (abs_nonneg Cm)
            rw [show |Cm| * (1 / (|Cm| + 1) * l) = |Cm| / (|Cm| + 1) * l by ring] at this
            have h₅ : |Cm| / (|Cm| + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]
              linarith
            rw [mul_comm]
            exact this.trans (mul_le_of_le_one_left hL0.le h₅)
          linarith
      _ = x := Real.exp_log (by linarith)
  · rw [Real.rpow_def_of_pos hL0, ← hTdef]
    refine Real.exp_le_exp.mpr ?_
    rw [div_div, le_div_iff₀ (by positivity)]
    have h₃ : 32 * B * T ^ 23 ≤ l := by
      have := mul_le_mul_of_nonneg_left hx₂ (by positivity : (0 : ℝ) ≤ 32 * B)
      rw [show 32 * B * (1 / (32 * B + 1) * l) = 32 * B / (32 * B + 1) * l by ring] at this
      have h₅ : 32 * B / (32 * B + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      exact this.trans (mul_le_of_le_one_left hL0.le h₅)
    calc T * B * (T ^ 22 * 32) = 32 * B * T ^ 23 := by ring
      _ ≤ l := h₃
end PrimeTwist
open PrimeTwist
open Filter in
theorem eventually_primeTwistBound (A Cm: ℝ) :
    ∃ E κ : ℝ, ∀ᶠ x : ℝ in atTop, PrimeTwistBound x A E Cm κ := by
  obtain ⟨κ, hκ⟩ := exists_norm_sum_prime_le_of_large
  set A' := max A 1 with hA'
  have hA'1 : 1 ≤ A' := le_max_right _ _
  refine ⟨A' + 2, max κ 0, ?_⟩
  filter_upwards [eventually_log_bounds Cm (2 * A' + 2) (by positivity),
    eventually_ge_atTop 20] with x hx hx20
  obtain ⟨hL3, hLCm, hLB⟩ := hx
  intro H lo hi hH hHx hlo hhi k hk1 hkL χ u huL hux
  have : NeZero k := ⟨by omega⟩
  set l := Real.log x with hLdef
  have hL0 : 0 < l := by linarith
  set T := Real.log l with hTdef
  have hT : 0 < T := Real.log_pos (by linarith)
  have hH0 : 0 ≤ l / T ^ 22 := by positivity
  have hH1 : 1 ≤ H := (Real.one_le_exp hH0).trans hH
  have hHQ : l ^ (2 * A' + 2) ≤ H ^ (1 / 32 : ℝ) := by
    refine hLB.trans ?_
    calc Real.exp (l / T ^ 22 / 32) = Real.exp (l / T ^ 22) ^ (1 / 32 : ℝ) := by
          rw [← Real.exp_mul]
          ring_nf
      _ ≤ H ^ (1 / 32 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hH (by norm_num)
  have h := hκ χ hA'1 hL3 hx20 hLdef (hkL.trans hLCm) hHQ hH1 hHx hlo hhi huL hux
  refine h.trans ?_
  have hLA : l ^ (-A') ≤ l ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (le_max_left _ _))
  calc κ * l ^ (-A') ≤ max κ 0 * l ^ (-A') :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max κ 0 * l ^ (-A) := mul_le_mul_of_nonneg_left hLA (le_max_right _ _)
end Erdos408
end

section
noncomputable section
open scoped BigOperators
open Filter
open scoped Classical
namespace Erdos821.Blueprint.Graph
structure Family (F : FixedData) (P : PrimeGroups) (J m : ℕ) where
  count : ℕ
  pattern : Fin count → Pattern P J F.ell m
def Family.model {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (B : Family F P J m) (k : ℤ) (ζ : ℝ) : Model F P J m :=
  { patternCount := B.count, pattern := B.pattern, k := k, zeta := ζ }
def intervalBigGroups (P: PrimeGroups): Prop :=
  ∀ g : P.BigGroup, ∃ lo hi : ℝ, ∀ p : ℕ,
    p ∈ P.primes g.val ↔ p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi
def selectedProduct {P: PrimeGroups} {J ell m: ℕ} (ν: Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (u : P.BigAux J) : ℕ :=
  ∏ g : P.BigGroup, ∏ i : Fin J,
    if block g = side ∧ i ∈ ν.changed g.val then (u g i).val else 1
def selectedEndpoint {P: PrimeGroups} {J ell m: ℕ} (ν: Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (a : P.BigLabels (J + ell)) : ℕ :=
  ∏ g : P.BigGroup, ∏ i : Fin J,
    if block g = side ∧ i ∈ ν.changed g.val then (a g (ν.slot i)).val else 1
def selectedCellMass {P: PrimeGroups} {J ell m: ℕ} (ν: Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (h : ℝ) (j : ℤ) : ℝ :=
  ∑ u : P.BigAux J, if Analytic.cell h (selectedProduct ν block side u) = j
    then ν.bigAuxMass u else 0
def selectedKernel {P: PrimeGroups} {J ell m: ℕ} (ν: Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (Q : ℕ) (h ξ : ℝ) (D X : ℕ) : ℂ :=
  let v := selectedCellMass ν block side h (Analytic.cell h X)
  if Analytic.cell h D = Analytic.cell h X ∧ ξ ≤ v then
    (v : ℂ)⁻¹ * ∑ χ ∈ Analytic.primitiveCharacters Q,
      star (Analytic.charValue χ D) * Analytic.charValue χ X
  else 0
def Family.Residual {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (B : Family F P J m) (Q : ℕ) (h ξ : ℝ) : Prop :=
  ∃ raw : Fin B.count, ∃ block : P.BigGroup → Bool,
    (∀ g, (B.pattern raw).changed g = ∅) ∧
    (∀ a b u, (B.pattern raw).coefficient a b u = 1) ∧
    (∀ v, v ≠ raw →
      (∀ g i, i ∈ (B.pattern v).changed g → i.val < m) ∧
      (∀ side : Bool, ∃ g : P.BigGroup,
        block g = side ∧ ((B.pattern v).changed g.val).Nonempty) ∧
      ∀ a b u,
        let ν := B.pattern v
        ν.coefficient a b u =
          -((-1 : ℂ) ^ (∑ g, (ν.changed g).card)) *
          selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
            (selectedEndpoint ν block false b) *
          selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
            (selectedEndpoint ν block true a))
def IdealConstruction: Prop :=
  ∀ F : FixedData, ∀ E C₄ : ℝ, 0 < E → 0 ≤ C₄ →
    ∃ m J₀ : ℕ, ∃ C₁ qexp hexp ξexp : ℝ,
      0 < qexp ∧ 0 < hexp ∧ 0 < ξexp ∧
      ∀ J : ℕ, J₀ ≤ J → ∀ᶠ x : ℝ in atTop,
        ∀ P : PrimeGroups, P.Admissible F x → intervalBigGroups P →
          ∃ B : Family F P J m,
            B.Residual ⌊L x ^ qexp⌋₊ (L x ^ (-hexp)) (L x ^ (-ξexp)) ∧
            (B.model 1 0).patternMass ≤ L x ^ C₁ ∧
            ∀ θ ζ : ℝ, |ζ| ≤ L x ^ C₄ →
              NormBound (P.idealMass (M := J + F.ell))
                ((B.model 1 ζ).idealKernel θ) (L x ^ (-E))
end Erdos821.Blueprint.Graph
namespace Erdos821.Blueprint
def ComparisonEstimate: Prop :=
  ∀ (P : Analytic.Geometry) (m : ℕ) (A C₄ : ℝ), 0 < A → 0 ≤ C₄ →
    ∃ qexp hexp ξexp : ℝ, 0 < qexp ∧ 0 < hexp ∧ 0 < ξexp ∧
      ∀ᶠ x in atTop, ∀ G : Analytic.PrimeGroups, Analytic.Admissible P x G →
        ∀ a b, Analytic.bigSlots G a m → Analytic.bigSlots G b m →
          ∀ (α ζ : ℝ) (f : Analytic.Tuple G b → ℂ) (g : Analytic.Tuple G a → ℂ),
            |ζ| ≤ Analytic.L x ^ C₄ →
            ‖Analytic.comparisonError G a b ⌊Analytic.L x ^ qexp⌋₊
                (Analytic.L x ^ (-hexp)) (Analytic.L x ^ (-ξexp)) α ζ f g‖ ≤
              Analytic.L x ^ (-A) * Analytic.tupleNorm G b f * Analytic.tupleNorm G a g
structure IdealInputs : Prop where
  comparison : ComparisonEstimate
  construction : Graph.IdealConstruction
abbrev ideal_inputs_statement: Prop :=
  ∀ (_hc : ClassicalInputs),
    IdealInputs
end Erdos821.Blueprint
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {P: PrimeGroups}
def memoryEntry {g: P.Group} (z: P.Memory g) (i: Fin z.card): P.Particle g :=
  z.toList.get ⟨i.val, by simp⟩
def zeroMemoryIndices {g: P.Group} (z: P.Memory g): Finset (Fin z.card) :=
  Finset.univ.filter (fun i => (memoryEntry z i).2 = 0)
def deleteMemoryIndices {g: P.Group} (z: P.Memory g) (A: Finset (Fin z.card)): P.Memory g :=
  ((Finset.univ \ A).toList.map (memoryEntry z) : List (P.Particle g))
def zeroBirthBatch {g: P.Group} {b: ℕ} (p: Fin b → P.Prime g): P.Memory g :=
  (List.ofFn (fun i => (⟨p i, 0⟩ : P.Particle g)) : List (P.Particle g))
abbrev GhostChoice {M: ℕ} (s t: P.MemoryState M) :=
  ((g : P.BigGroup) → Finset (Fin (s.2.2 g).card)) ×
    ((b : (g : P.BigGroup) → Fin ((t.2.2 g).card + 1)) ×
      ((g : P.BigGroup) → Fin (b g).val → P.Prime g.val))
def ghostChoiceValid {M: ℕ} {s t: P.MemoryState M} (c: GhostChoice s t): Prop :=
  ∀ g : P.BigGroup,
    c.1 g ⊆ zeroMemoryIndices (s.2.2 g) ∧
    deleteMemoryIndices (s.2.2 g) (c.1 g) + zeroBirthBatch (c.2.2 g) = t.2.2 g
def ghostChoiceWeight (F: FixedData) (n: ℕ) (rho: ℝ) (i: Fin (n + 1))
    {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t) : ℝ :=
  ∏ g : P.BigGroup,
    (-eta F n i / rho) ^ (c.1 g).card *
    (visitQ F.q n i / rho ^ (2 : ℕ)) ^
      ((zeroMemoryIndices (s.2.2 g)).card - (c.1 g).card) *
    ((c.2.1 g).val.factorial : ℝ)⁻¹ *
    (-eta F n i * P.V g.val / rho) ^ (c.2.1 g).val *
    ∏ h : Fin (c.2.1 g).val, tiltedMu F P n g.val (c.2.2 g h)
def memoryGhostKernel (F: FixedData) (J n: ℕ) (rho: ℝ) (i: Fin (n + 1))
    (phi : (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℂ)
    (s t : P.MemoryState (J + F.ell)) : ℂ :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t,
      if ghostChoiceValid c then (ghostChoiceWeight F n rho i c : ℂ) * phi s t c else 0
  else 0
def absoluteMemoryGhostKernel (F: FixedData) (J n: ℕ) (rho: ℝ) (i: Fin (n + 1))
    (s t : P.MemoryState (J + F.ell)) : ℝ :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t, if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| else 0
  else 0
def ghostBirthCount {M: ℕ} {s t: P.MemoryState M} (c: GhostChoice s t): ℕ :=
  ∑ g : P.BigGroup, (c.2.1 g).val
def absoluteScaledMemoryGhostKernel (F: FixedData) (J n: ℕ) (rho d: ℝ)
    (i : Fin (n + 1)) (s t : P.MemoryState (J + F.ell)) : ℝ :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t,
      if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| * d ^ ghostBirthCount c else 0
  else 0
def ghostReversalFactor (d: ℝ) {M: ℕ} (s t: P.MemoryState M): ℝ :=
  ∏ g : P.BigGroup, (d * P.V g.val) ^
    (((s.2.2 g).card : ℤ) - ((t.2.2 g).card : ℤ))
theorem memoryGhostKernel_norm_le (F: FixedData) (J n: ℕ) (rho: ℝ) (i: Fin (n + 1))
    (phi : (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℂ)
    (hphi : ∀ s t c, ‖phi s t c‖ ≤ 1) (s t : P.MemoryState (J + F.ell)) :
    ‖memoryGhostKernel F J n rho i phi s t‖ ≤ absoluteMemoryGhostKernel F J n rho i s t := by
  by_cases h : s.1 = t.1 ∧ s.2.1 = t.2.1
  · simp only [memoryGhostKernel, absoluteMemoryGhostKernel, ite_eq_left h]
    calc
      _ ≤ ∑ c : GhostChoice s t,
          ‖if ghostChoiceValid c then (ghostChoiceWeight F n rho i c : ℂ) * phi s t c else 0‖ :=
        norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro c _
        by_cases hc : ghostChoiceValid c
        · simp only [ite_eq_left hc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (hphi s t c) (abs_nonneg (ghostChoiceWeight F n rho i c))
        · simp only [ite_eq_right hc, norm_zero, le_refl]
  · simp only [memoryGhostKernel, absoluteMemoryGhostKernel, ite_eq_right h, norm_zero, le_refl]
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
inductive TransferMode where
  | all
  | clean
  | dirty
  deriving DecidableEq
def translateParticle (delta: ℤ) {g: P.Group} (z: P.Particle g): P.Particle g :=
  ⟨z.1, z.2 + (delta : ZMod z.1.val)⟩
def translateMemory (delta: ℤ) {g: P.Group} (z: P.Memory g): P.Memory g :=
  z.map (translateParticle delta)
def translateSmallResidues (delta: ℤ) (y: P.SmallResidues): P.SmallResidues :=
  fun g p => y g p + (delta : ZMod p.val)
def permuteActive {M: ℕ} (π: P.Permutations M) (s: P.MemoryState M): P.MemoryState M :=
  (s.1, P.act π s.2.1, s.2.2)
abbrev TransferChoice {M: ℕ} (s: P.MemoryState M) :=
  ((g : P.BigGroup) → Finset (Fin M)) ×
    ((A : (g : P.BigGroup) → Finset (Fin M)) ×
      ((g : P.BigGroup) → (i : {i : Fin M // i ∈ A g}) → Fin (s.2.2 g).card))
abbrev EdgeChoice (A: Model F P J m) (s: P.MemoryState (J + F.ell)) :=
  P.Permutations (J + F.ell) × P.Permutations (J + F.ell) ×
    Fin A.patternCount × P.Aux J × TransferChoice s
def transferModeAccept {M: ℕ} {s: P.MemoryState M} (mode: TransferMode)
    (c : TransferChoice s) : Prop :=
  match mode with
  | .all => True
  | .clean => ∀ g, c.1 g = ∅ ∧ c.2.1 g = ∅
  | .dirty => ∃ g, c.1 g ≠ ∅ ∨ c.2.1 g ≠ ∅
def storedMemory {M: ℕ} {g: P.Group} (a: Fin M → P.Prime g)
    (B : Finset (Fin M)) : P.Memory g :=
  (B.toList.map (fun i => (⟨a i, 0⟩ : P.Particle g)) : List (P.Particle g))
def retrievedIndices {M: ℕ} {s: P.MemoryState M} (c: TransferChoice s) (g: P.BigGroup) :
    Finset (Fin (s.2.2 g).card) := Finset.univ.image (c.2.2 g)
def edgeForward {n: ℕ} (i: Fin n): Bool := i.val % 2 == 0
def edgeDelta (A: Model F P J m) (ν: Pattern P J F.ell m)
    (forward : Bool) (a : P.Labels (J + F.ell)) (u : P.Aux J) : ℤ :=
  if forward then A.k * (ν.D a u : ℤ) else -(A.k * (ν.D a u : ℤ))
def smallOmega (y: P.SmallResidues): ℕ :=
  ∑ g : P.SmallGroup, (Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card
def smallDamping (F: FixedData) (J: ℕ) (y: P.SmallResidues): ℝ :=
  F.q ^ (((smallOmega y : ℝ) - (J + F.ell) * Fintype.card P.SmallGroup) / 2)
def smallTargetFactor (F: FixedData): ℝ :=
  ∏ g : P.SmallGroup, (P.V g.val) ^ (-(F.ell : ℤ))
def freshBigFactor (F: FixedData) (n: ℕ) (ν: Pattern P J F.ell m)
    (prom : P.BigGroup → Finset (Fin (J + F.ell)))
    (a : P.Labels (J + F.ell)) : ℝ :=
  ∏ g : P.BigGroup, ∏ i : Fin (J + F.ell),
    if ν.shared g.val i ∨ i ∈ prom g then 1 else tiltedMu F P n g.val (a g.val i)
def rawEdgeValid (A: Model F P J m) (ν: Pattern P J F.ell m) (forward: Bool)
    (u : P.Aux J) (s t : P.MemoryState (J + F.ell)) (c : TransferChoice s) : Prop :=
  let delta := edgeDelta A ν forward s.2.1 u
  P.smallPhysical s.1 s.2.1 ∧ P.smallPhysical t.1 t.2.1 ∧
  ν.compatible s.2.1 t.2.1 ∧ ν.ban s.2.1 t.2.1 u ∧
  t.1 = translateSmallResidues delta s.1 ∧
  ∀ g : P.BigGroup,
    (∀ i ∈ c.1 g, ¬ ν.shared g.val i ∧ ¬ (s.2.1 g.val i).val ∣ ν.D s.2.1 u) ∧
    (∀ i ∈ c.2.1 g, ¬ ν.shared g.val i) ∧
    Function.Injective (c.2.2 g) ∧
    (∀ i : {i : Fin (J + F.ell) // i ∈ c.2.1 g},
      let z := memoryEntry (s.2.2 g) (c.2.2 g i)
      z.1 = t.2.1 g.val i.val ∧ z.2 + (delta : ZMod z.1.val) = 0 ∧
      ¬ z.1.val ∣ ν.D s.2.1 u) ∧
    t.2.2 g = translateMemory delta
      (deleteMemoryIndices (s.2.2 g) (retrievedIndices c g) + storedMemory (s.2.1 g.val) (c.1 g))
def rawEdgeWeight (_A: Model F P J m) (n: ℕ) (rho: ℝ)
    (ν : Pattern P J F.ell m) (u : P.Aux J)
    (s t : P.MemoryState (J + F.ell)) (c : TransferChoice s) : ℝ :=
  ν.auxMass u * freshBigFactor F n ν c.2.1 t.2.1 *
    (∏ g : P.BigGroup, (P.V g.val) ^ (-((c.2.1 g).card : ℤ))) *
    smallTargetFactor (P := P) F * smallDamping F J s.1 * smallDamping F J t.1 *
    rho ^ ((∑ g : P.BigGroup, (zeroMemoryIndices (s.2.2 g)).card) +
      (∑ g : P.BigGroup, (zeroMemoryIndices (t.2.2 g)).card))
def edgeChoiceCoefficient (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) : ℂ :=
  let ss := permuteActive c.1 s
  let tt := permuteActive c.2.1 t
  let ν := A.pattern c.2.2.1
  let u := c.2.2.2.1
  let transfers := c.2.2.2.2
  let forward := edgeForward i
  let D := ν.D ss.2.1 u
  let z := ν.coefficient (P.restrictBig ss.2.1) (P.restrictBig tt.2.1) (fun g => u g.val) *
    imaginaryPower D A.zeta
  let zr := star (ν.coefficient (P.restrictBig tt.2.1) (P.restrictBig ss.2.1) (fun g => u g.val) *
    imaginaryPower D A.zeta)
  (rawEdgeWeight A n rho ν u ss tt transfers : ℂ) * (if forward then z else zr) *
    phase (theta * (edgeDelta A ν forward ss.2.1 u : ℝ))
def edgeChoiceValid (A: Model F P J m) (mode: TransferMode) {n: ℕ} (i: Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) : Prop :=
  rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1
    (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 ∧
  transferModeAccept mode c.2.2.2.2
def edgeSymmetryFactor (P: PrimeGroups) (M: ℕ): ℝ :=
  ((Fintype.card (P.Permutations M) : ℝ) ^ (2 : ℕ))⁻¹
def memoryEdgeKernel (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n) (mode: TransferMode)
    (phi : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℂ)
    (s t : P.MemoryState (J + F.ell)) : ℂ :=
  (edgeSymmetryFactor P (J + F.ell) : ℂ) * ∑ c : EdgeChoice A s,
    if edgeChoiceValid A mode i s t c then edgeChoiceCoefficient A n rho theta i s t c * phi s t c else 0
def absoluteMemoryEdgeKernel (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n)
    (mode : TransferMode) (s t : P.MemoryState (J + F.ell)) : ℝ :=
  edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
    if edgeChoiceValid A mode i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0
theorem edgeSymmetryFactor_nonneg (P: PrimeGroups) (M: ℕ) :
    0 ≤ edgeSymmetryFactor P M := by
  unfold edgeSymmetryFactor
  positivity
theorem translateMemory_card (delta: ℤ) {g: P.Group} (z: P.Memory g) :
    (translateMemory delta z).card = z.card := Multiset.card_map _ _
theorem deleteMemoryIndices_card {g: P.Group} (z: P.Memory g)
    (B : Finset (Fin z.card)) :
    (deleteMemoryIndices z B).card = z.card - B.card := by
  simp [deleteMemoryIndices, Finset.card_sdiff_of_subset (Finset.subset_univ B)]
theorem storedMemory_card {M: ℕ} {g: P.Group} (a: Fin M → P.Prime g)
    (B : Finset (Fin M)) : (storedMemory a B).card = B.card := by
  simp [storedMemory]
theorem retrievedIndices_card {M: ℕ} {s: P.MemoryState M}
    (c : TransferChoice s) (g : P.BigGroup) (hc : Function.Injective (c.2.2 g)) :
    (retrievedIndices c g).card = (c.2.1 g).card := by
  simp [retrievedIndices, Finset.card_image_of_injective _ hc]
theorem rawEdgeValid_memory_card (A: Model F P J m) (ν: Pattern P J F.ell m)
    (forward : Bool) (u : P.Aux J) (s t : P.MemoryState (J + F.ell))
    (c : TransferChoice s) (hc : rawEdgeValid A ν forward u s t c) (g : P.BigGroup) :
    (t.2.2 g).card = (s.2.2 g).card - (c.2.1 g).card + (c.1 g).card := by
  obtain ⟨_, _, _, _, _, hg⟩ := hc
  obtain ⟨_, _, hi, _, ht⟩ := hg g
  rw [ht, translateMemory_card, Multiset.card_add, deleteMemoryIndices_card,
    storedMemory_card, retrievedIndices_card c g hi]
theorem transferModeAccept_dirty_iff {M: ℕ} {s: P.MemoryState M}
    (c : TransferChoice s) :
    transferModeAccept .dirty c ↔ ¬ transferModeAccept .clean c := by
  change (∃ g, c.1 g ≠ ∅ ∨ c.2.1 g ≠ ∅) ↔ ¬ (∀ g, c.1 g = ∅ ∧ c.2.1 g = ∅)
  simp only [not_forall, not_and_or]
theorem memoryEdgeKernel_norm_le (A: Model F P J m) (n: ℕ) (rho theta: ℝ)
    (i : Fin n) (mode : TransferMode)
    (phi : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℂ)
    (hphi : ∀ s t c, ‖phi s t c‖ ≤ 1) (s t : P.MemoryState (J + F.ell)) :
    ‖memoryEdgeKernel A n rho theta i mode phi s t‖ ≤
      absoluteMemoryEdgeKernel A n rho theta i mode s t := by
  simp only [memoryEdgeKernel, absoluteMemoryEdgeKernel, norm_mul,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (edgeSymmetryFactor_nonneg P (J + F.ell))]
  apply mul_le_mul_of_nonneg_left _ (edgeSymmetryFactor_nonneg P (J + F.ell))
  calc
    _ ≤ ∑ c : EdgeChoice A s,
        ‖if edgeChoiceValid A mode i s t c then
          edgeChoiceCoefficient A n rho theta i s t c * phi s t c else 0‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _
      by_cases hc : edgeChoiceValid A mode i s t c
      · simp only [ite_eq_left hc, norm_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hphi s t c)
          (norm_nonneg (edgeChoiceCoefficient A n rho theta i s t c))
      · simp only [ite_eq_right hc, norm_zero, le_refl]
theorem memoryEdgeKernel_all (A: Model F P J m) (n: ℕ) (rho theta: ℝ)
    (i : Fin n)
    (phi : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℂ)
    (s t : P.MemoryState (J + F.ell)) :
    memoryEdgeKernel A n rho theta i .all phi s t =
      memoryEdgeKernel A n rho theta i .clean phi s t +
        memoryEdgeKernel A n rho theta i .dirty phi s t := by
  simp only [memoryEdgeKernel, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  simp only [edgeChoiceValid, transferModeAccept, and_true]
  by_cases hv : rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1
    (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2
  · have hd := transferModeAccept_dirty_iff c.2.2.2.2
    change (∃ g, c.2.2.2.2.1 g ≠ ∅ ∨ c.2.2.2.2.2.1 g ≠ ∅) ↔
      ¬ (∀ g, c.2.2.2.2.1 g = ∅ ∧ c.2.2.2.2.2.1 g = ∅) at hd
    by_cases hclean : ∀ g, c.2.2.2.2.1 g = ∅ ∧ c.2.2.2.2.2.1 g = ∅
    · have hdirty := hd.not.mpr (not_not.mpr hclean)
      simp only [hv, ite_true, true_and, ite_eq_left hclean, ite_eq_right hdirty, add_zero]
    · have hdirty := hd.mpr hclean
      simp only [hv, ite_true, true_and, ite_eq_right hclean, ite_eq_left hdirty, zero_add]
  · simp [hv]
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
structure MemoryHistory (A : Model F P J m) (n : ℕ) where
  before : Fin (n + 1) → P.MemoryState (J + F.ell)
  after : Fin (n + 1) → P.MemoryState (J + F.ell)
  ghost : (i : Fin (n + 1)) → GhostChoice (before i) (after i)
  edge : (i : Fin n) → EdgeChoice A (after i.castSucc)
namespace MemoryHistory
variable {A: Model F P J m} {n: ℕ} (H: MemoryHistory A n)
def Valid: Prop :=
  (∀ g, (H.before 0).2.2 g = 0) ∧
  (∀ g, (H.after (Fin.last n)).2.2 g = 0) ∧
  (∀ i, (H.before i).1 = (H.after i).1 ∧
    (H.before i).2.1 = (H.after i).2.1 ∧ ghostChoiceValid (H.ghost i)) ∧
  (∀ i, edgeChoiceValid A .all i (H.after i.castSucc) (H.before i.succ) (H.edge i))
def Truncated (B: ℕ): Prop :=
  ∀ i, P.memorySize (H.before i) ≤ B ∧ P.memorySize (H.after i) ≤ B
def initialBirthValues: Multiset ℕ :=
  ∑ g : P.BigGroup, ∑ i : Fin (J + F.ell), {((H.before 0).2.1 g.val i).val}
def ghostBirthValues (i: Fin (n + 1)): Multiset ℕ :=
  ∑ g : P.BigGroup, ∑ h : Fin ((H.ghost i).2.1 g).val, {((H.ghost i).2.2 g h).val}
def freshTargetSlots (i: Fin n) (g: P.BigGroup): Finset (Fin (J + F.ell)) :=
  Finset.univ.filter (fun h => ¬ (A.pattern (H.edge i).2.2.1).shared g.val h ∧
    h ∉ (H.edge i).2.2.2.2.2.1 g)
def freshBirthValues (i: Fin n): Multiset ℕ :=
  ∑ g : P.BigGroup, ∑ h ∈ H.freshTargetSlots i g,
    {((permuteActive (H.edge i).2.1 (H.before i.succ)).2.1 g.val h).val}
def birthValues: Multiset ℕ :=
  H.initialBirthValues + ∑ i, H.ghostBirthValues i + ∑ i, H.freshBirthValues i
def DistinctBirths: Prop := H.birthValues.Nodup
def totalGhostBirths: ℕ := ∑ i, ghostBirthCount (H.ghost i)
def Weight (rho theta: ℝ): ℂ :=
  (P.memoryMass F J n (H.before 0) : ℂ) *
    (∏ i : Fin (n + 1), (ghostChoiceWeight F n rho i (H.ghost i) : ℂ)) *
    (∏ i : Fin n, (edgeSymmetryFactor P (J + F.ell) : ℂ) *
      edgeChoiceCoefficient A n rho theta i (H.after i.castSucc) (H.before i.succ) (H.edge i))
end MemoryHistory
def distinctMemoryExpression (A: Model F P J m) (n: ℕ) (rho theta: ℝ): ℂ :=
  ∑' H : MemoryHistory A n, if H.Valid ∧ H.DistinctBirths then H.Weight rho theta else 0
abbrev BirthAddress (P: PrimeGroups) (M n B: ℕ) :=
  (P.BigGroup × Fin M) ⊕ ((Fin n × P.BigGroup × Fin M) ⊕
    (Fin (n + 1) × P.BigGroup × Fin B))
namespace MemoryHistory
variable {A: Model F P J m} {n: ℕ} (H: MemoryHistory A n)
def addressPerformed (B: ℕ): BirthAddress P (J + F.ell) n B → Prop
  | .inl _ => True
  | .inr (.inl (i, g, h)) => h ∈ H.freshTargetSlots i g
  | .inr (.inr (i, g, h)) => h.val < ((H.ghost i).2.1 g).val
def addressValue (B: ℕ): BirthAddress P (J + F.ell) n B → ℕ
  | .inl (g, h) => ((H.before 0).2.1 g.val h).val
  | .inr (.inl (i, g, h)) =>
      ((permuteActive (H.edge i).2.1 (H.before i.succ)).2.1 g.val h).val
  | .inr (.inr (i, g, h)) =>
      if hh : h.val < ((H.ghost i).2.1 g).val then ((H.ghost i).2.2 g ⟨h.val, hh⟩).val else 0
end MemoryHistory
theorem birthAddress_card (P: PrimeGroups) (M n B: ℕ) :
    Fintype.card (BirthAddress P M n B) =
      M * Fintype.card P.BigGroup * (n + 1) +
        (n + 1) * Fintype.card P.BigGroup * B := by
  simp only [BirthAddress, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring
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
theorem zeroBirthBatch_card {g: P.Group} {b: ℕ} (p: Fin b → P.Prime g) :
    (zeroBirthBatch p).card = b := by
  simp [zeroBirthBatch]
theorem ghostChoiceValid_memory_card {M: ℕ} {s t: P.MemoryState M}
    (c : GhostChoice s t) (hc : ghostChoiceValid c) (g : P.BigGroup) :
    (t.2.2 g).card = (s.2.2 g).card - (c.1 g).card + (c.2.1 g).val := by
  have he := congrArg Multiset.card (hc g).2
  simp only [Multiset.card_add, deleteMemoryIndices_card, zeroBirthBatch_card] at he
  exact he.symm
theorem ghostChoiceValid_size_le {M: ℕ} {s t: P.MemoryState M}
    (c : GhostChoice s t) (hc : ghostChoiceValid c) :
    P.memorySize t ≤ P.memorySize s + ghostBirthCount c := by
  simp only [PrimeGroups.memorySize, ghostBirthCount, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g _
  have he := ghostChoiceValid_memory_card c hc g
  omega
theorem edgeChoiceValid_size_le (A: Model F P J m) {n: ℕ} (i: Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s)
    (hc : edgeChoiceValid A .all i s t c) :
    P.memorySize t ≤ P.memorySize s + (J + F.ell) * Fintype.card P.BigGroup := by
  have hg := rawEdgeValid_memory_card A (A.pattern c.2.2.1) (edgeForward i)
    c.2.2.2.1 (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 hc.1
  simp only [PrimeGroups.memorySize]
  calc
    _ ≤ ∑ g : P.BigGroup, ((s.2.2 g).card + (J + F.ell)) := by
      apply Finset.sum_le_sum
      intro g _
      have he := hg g
      simp only [permuteActive] at he
      have hstore := Finset.card_le_univ (c.2.2.2.2.1 g)
      simp only [Fintype.card_fin] at hstore
      omega
    _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]
theorem finite_growth_bound (n C: ℕ) (before after births: Fin (n + 1) → ℕ)
    (hzero : before 0 = 0)
    (hghost : ∀ i, after i ≤ before i + births i)
    (hedge : ∀ i : Fin n, before i.succ ≤ after i.castSucc + C) :
    ∀ i, before i ≤ (∑ j : Fin (n + 1), if j.val < i.val then births j else 0) + i.val * C ∧
      after i ≤ (∑ j : Fin (n + 1), if j.val ≤ i.val then births j else 0) + i.val * C := by
  have prefix_step (i : Fin (n + 1)) :
      (∑ j : Fin (n + 1), if j.val ≤ i.val then births j else 0) =
        (∑ j : Fin (n + 1), if j.val < i.val then births j else 0) + births i := by
    calc
      _ = ∑ j : Fin (n + 1), ((if j.val < i.val then births j else 0) +
          (if j = i then births i else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = i
        · subst j; simp
        · have hv : j.val ≠ i.val := fun hv => h (Fin.ext hv)
          by_cases hl : j.val < i.val
          · simp [hl, h, Nat.le_of_lt hl]
          · have hle : ¬ j.val ≤ i.val := by omega
            simp [hl, h, hle]
      _ = _ := by simp [Finset.sum_add_distrib]
  intro i
  induction i using Fin.induction with
  | zero =>
      constructor
      · simp [hzero]
      · simpa [prefix_step, hzero] using hghost 0
  | succ i ih =>
      have hp : (∑ j : Fin (n + 1), if j.val < i.succ.val then births j else 0) =
          ∑ j : Fin (n + 1), if j.val ≤ i.castSucc.val then births j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
      have hb : before i.succ ≤
          (∑ j : Fin (n + 1), if j.val < i.succ.val then births j else 0) + i.succ.val * C := by
        calc
          _ ≤ after i.castSucc + C := hedge i
          _ ≤ ((∑ j : Fin (n + 1), if j.val ≤ i.castSucc.val then births j else 0) +
              i.castSucc.val * C) + C := Nat.add_le_add_right ih.2 C
          _ = _ := by
            rw [hp]
            simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_mul, Nat.one_mul]
            omega
      exact ⟨hb, by rw [prefix_step]; have hg := hghost i.succ; omega⟩
namespace MemoryHistory
variable {A: Model F P J m} {n: ℕ} (H: MemoryHistory A n)
theorem size_le_births_stores (hH: H.Valid) (i: Fin (n + 1)) :
    P.memorySize (H.before i) ≤ H.totalGhostBirths + i.val * ((J + F.ell) * Fintype.card P.BigGroup) ∧
    P.memorySize (H.after i) ≤ H.totalGhostBirths + i.val * ((J + F.ell) * Fintype.card P.BigGroup) := by
  have hz : P.memorySize (H.before 0) = 0 := by
    simp [PrimeGroups.memorySize, hH.1]
  have hg (i : Fin (n + 1)) := ghostChoiceValid_size_le (H.ghost i) (hH.2.2.1 i).2.2
  have he (i : Fin n) := edgeChoiceValid_size_le A i (H.after i.castSucc)
    (H.before i.succ) (H.edge i) (hH.2.2.2 i)
  have hr := finite_growth_bound n ((J + F.ell) * Fintype.card P.BigGroup)
    (fun i => P.memorySize (H.before i)) (fun i => P.memorySize (H.after i))
    (fun i => ghostBirthCount (H.ghost i)) hz hg he i
  constructor
  · apply hr.1.trans
    apply Nat.add_le_add_right
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> omega
  · apply hr.2.trans
    apply Nat.add_le_add_right
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> omega
theorem ghostBatch_le (B: ℕ) (hH: H.Truncated B) (i: Fin (n + 1)) (g: P.BigGroup) :
    ((H.ghost i).2.1 g).val ≤ B := by
  have hb := ((H.ghost i).2.1 g).isLt
  have hg : ((H.after i).2.2 g).card ≤ P.memorySize (H.after i) := by
    unfold PrimeGroups.memorySize
    exact Finset.single_le_sum (f := fun h : P.BigGroup => ((H.after i).2.2 h).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
  have hsize := (hH i).2
  omega
theorem tail_requires_births (B: ℕ) (hH: H.Valid) (htail: ¬ H.Truncated B) :
    B < H.totalGhostBirths + n * ((J + F.ell) * Fintype.card P.BigGroup) := by
  by_contra h
  apply htail
  intro i
  have hi : i.val ≤ n := by omega
  have hc := Nat.mul_le_mul_right ((J + F.ell) * Fintype.card P.BigGroup) hi
  have hg := H.size_le_births_stores hH i
  constructor <;> omega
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
variable {P: PrimeGroups}
theorem memoryEntry_enumeration {g: P.Group} (z: P.Memory g) :
    (Finset.univ : Finset (Fin z.card)).val.map (memoryEntry z) = z := by
  let v : List.Vector (P.Particle g) z.card := ⟨z.toList, Multiset.length_toList z⟩
  have he : memoryEntry z = v.get := by funext i; rfl
  have hl : List.ofFn (memoryEntry z) = z.toList := by
    rw [he, ← List.Vector.toList_ofFn, List.Vector.ofFn_get]
    rfl
  rw [Finset.val_univ_fin, Multiset.map_coe, ← List.ofFn_eq_map, hl, Multiset.coe_toList]
theorem deleteMemoryIndices_eq_map {g: P.Group} (z: P.Memory g)
    (B : Finset (Fin z.card)) :
    deleteMemoryIndices z B = (Finset.univ \ B).val.map (memoryEntry z) := by
  simp only [deleteMemoryIndices, ← Multiset.map_coe, Finset.coe_toList]
theorem zeroMemoryIndices_card {g: P.Group} (z: P.Memory g) :
    (zeroMemoryIndices z).card = (z.filter (fun u => u.2 = 0)).card := by
  calc
    _ = (((Finset.univ : Finset (Fin z.card)).val.map (memoryEntry z)).filter
        (fun u => u.2 = 0)).card := by
      simp only [Multiset.filter_map, Multiset.card_map]
      rfl
    _ = _ := by rw [memoryEntry_enumeration]
theorem zeroMemoryIndices_delete_card {g: P.Group} (z: P.Memory g)
    (B : Finset (Fin z.card)) (hB : B ⊆ zeroMemoryIndices z) :
    (zeroMemoryIndices (deleteMemoryIndices z B)).card =
      (zeroMemoryIndices z).card - B.card := by
  rw [zeroMemoryIndices_card, deleteMemoryIndices_eq_map,
    Multiset.filter_map, Multiset.card_map]
  have he : (Finset.univ \ B).filter (fun i => (memoryEntry z i).2 = 0) =
      zeroMemoryIndices z \ B := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, zeroMemoryIndices]
    tauto
  change ((Finset.univ \ B).filter (fun i => (memoryEntry z i).2 = 0)).card = _
  rw [he, Finset.card_sdiff_of_subset hB]
theorem zeroMemoryIndices_add_card {g: P.Group} (z w: P.Memory g) :
    (zeroMemoryIndices (z + w)).card = (zeroMemoryIndices z).card + (zeroMemoryIndices w).card := by
  simp only [zeroMemoryIndices_card, Multiset.filter_add, Multiset.card_add]
theorem zeroMemoryIndices_birth_card {g: P.Group} {b: ℕ} (p: Fin b → P.Prime g) :
    (zeroMemoryIndices (zeroBirthBatch p)).card = b := by
  rw [zeroMemoryIndices_card]
  have he : (zeroBirthBatch p).filter (fun u => u.2 = 0) = zeroBirthBatch p := by
    apply Multiset.filter_eq_self.mpr
    intro u hu
    unfold zeroBirthBatch at hu
    simp only [Multiset.mem_coe, List.mem_ofFn] at hu
    obtain ⟨i, rfl⟩ := hu
    rfl
  rw [he, zeroBirthBatch_card]
theorem ghostChoiceValid_zero_card {M: ℕ} {s t: P.MemoryState M}
    (c : GhostChoice s t) (hc : ghostChoiceValid c) (g : P.BigGroup) :
    (zeroMemoryIndices (t.2.2 g)).card =
      (zeroMemoryIndices (s.2.2 g)).card - (c.1 g).card + (c.2.1 g).val := by
  have he := congrArg (fun z => (zeroMemoryIndices z).card) (hc g).2
  simpa only [zeroMemoryIndices_add_card,
    zeroMemoryIndices_delete_card _ _ (hc g).1, zeroMemoryIndices_birth_card] using he.symm
theorem local_rho_cancellation (rho q eta V: ℝ) (hρ: rho ≠ 0)
    (Z t b : ℕ) (ht : t ≤ Z) :
    rho ^ Z * (-eta / rho) ^ t * (q / rho ^ (2 : ℕ)) ^ (Z - t) *
      (-eta * V / rho) ^ b * rho ^ (Z - t + b) =
      (-eta) ^ t * q ^ (Z - t) * (-eta * V) ^ b := by
  have hZ : Z = (Z - t) + t := (Nat.sub_add_cancel ht).symm
  rw [show rho ^ Z = rho ^ (Z - t) * rho ^ t by rw [← pow_add, ← hZ]]
  simp only [div_pow, pow_add]
  field_simp [hρ]
  ring
theorem ghostChoiceWeight_rho_cancel (F: FixedData) (n: ℕ) (rho: ℝ) (hρ: rho ≠ 0)
    (i : Fin (n + 1)) {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t)
    (hc : ghostChoiceValid c) :
    rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices (s.2.2 g)).card) *
      ghostChoiceWeight F n rho i c *
      rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices (t.2.2 g)).card) =
        ghostChoiceWeight F n 1 i c := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  simp only [ghostChoiceWeight, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  have hn := congrArg (fun Z => rho ^ Z) (ghostChoiceValid_zero_card c hc g)
  have ht : (c.1 g).card ≤ (zeroMemoryIndices (s.2.2 g)).card := Finset.card_le_card (hc g).1
  simp only [div_one, one_pow]
  calc
    _ = (rho ^ (zeroMemoryIndices (s.2.2 g)).card * (-eta F n i / rho) ^ (c.1 g).card *
        (visitQ F.q n i / rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices (s.2.2 g)).card - (c.1 g).card) *
        (-eta F n i * P.V g.val / rho) ^ (c.2.1 g).val *
        rho ^ ((zeroMemoryIndices (t.2.2 g)).card)) *
        (((c.2.1 g).val.factorial : ℝ)⁻¹ *
          ∏ h : Fin (c.2.1 g).val, tiltedMu F P n g.val (c.2.2 g h)) := by ring
    _ = _ := by
      rw [hn, local_rho_cancellation rho (visitQ F.q n i) (eta F n i) (P.V g.val) hρ _ _ _ ht]
      ring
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
def activePrimes {M: ℕ} (a: P.Labels M) (g: P.Group): Multiset (P.Prime g) :=
  ∑ i : Fin M, {a g i}
def pendingPrimes {g: P.Group} (z: P.Memory g): Multiset (P.Prime g) := z.map (fun u => u.1)
def slotPrimes {M: ℕ} {g: P.Group} (a: Fin M → P.Prime g) (slots: Finset (Fin M)): Multiset (P.Prime g) :=
  ∑ i ∈ slots, {a i}
def unsharedDroppedSlots {J ell m: ℕ} (ν: Pattern P J ell m) (g: P.Group)
    (stores : Finset (Fin (J + ell))) : Finset (Fin (J + ell)) :=
  Finset.univ.filter (fun i => ¬ ν.shared g i ∧ i ∉ stores)
def EdgeLiveConservationTask: Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m : ℕ) (A : Model F P J m)
    (ν : Pattern P J F.ell m) (forward : Bool) (u : P.Aux J)
    (s t : P.MemoryState (J + F.ell)) (c : TransferChoice s),
    rawEdgeValid A ν forward u s t c → ∀ g : P.BigGroup,
      activePrimes t.2.1 g.val + pendingPrimes (t.2.2 g) +
        slotPrimes (s.2.1 g.val) (unsharedDroppedSlots ν g.val (c.1 g)) =
      activePrimes s.2.1 g.val + pendingPrimes (s.2.2 g) +
        slotPrimes (t.2.1 g.val) (unsharedDroppedSlots ν g.val (c.2.1 g))
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open Filter
open scoped Classical
namespace Erdos821.S2
def L (x: ℝ): ℝ := Real.log x
def T (x: ℝ): ℝ := Real.log (L x)
def W (x: ℝ): ℝ := Real.exp (Real.sqrt (L x))
def phase (t: ℝ): ℂ := Complex.exp (2 * Real.pi * t * Complex.I)
def imaginaryPower (n: ℕ) (ζ: ℝ): ℂ := Complex.exp (ζ * Real.log n * Complex.I)
structure FixedData where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  c₀ : ℝ
  C₀ : ℝ
  vMin : ℝ
  vMax : ℝ
  q : ℝ
  ell : ℕ
  a_pos : 0 < a
  ab : a < b
  bc : b < c
  cd : c < d
  d_lt : d < (47 : ℝ) / 100
  c₀_pos : 0 < c₀
  C₀_pos : 0 < C₀
  vMin_pos : 0 < vMin
  vMax_pos : 0 < vMax
  q_pos : 0 < q
  q_lt : q < 1
structure PrimeGroups where
  count : ℕ
  primes : Fin count → Finset ℕ
  big : Fin count → Bool
  prime : ∀ g p, p ∈ primes g → Nat.Prime p
  disjoint : ∀ g h, g ≠ h → Disjoint (primes g) (primes h)
namespace PrimeGroups
variable (P: PrimeGroups)
abbrev Group := Fin P.count
abbrev Prime (g: P.Group) := {p: ℕ // p ∈ P.primes g}
def smallGroups: Finset P.Group := Finset.univ.filter (fun g => P.big g = false)
def bigGroups: Finset P.Group := Finset.univ.filter (fun g => P.big g = true)
def allPrimes: Finset ℕ := Finset.univ.biUnion P.primes
def V (g: P.Group): ℝ := ∑ p ∈ P.primes g, (p: ℝ)⁻¹
def mu (g: P.Group) (p: P.Prime g): ℝ := (P.V g * p.val)⁻¹
def omegaGroup (g: P.Group) (n: ℤ): ℕ := (P.primes g |>.filter (fun p: ℕ => (p: ℤ) ∣ n)).card
def omega (n: ℤ): ℕ := ∑ g, P.omegaGroup g n
def Admissible (F: FixedData) (x: ℝ): Prop :=
  F.c₀ * T x ≤ (P.smallGroups.card : ℝ) ∧
  (P.smallGroups.card : ℝ) ≤ F.C₀ * T x ∧
  F.c₀ * T x ≤ (P.bigGroups.card : ℝ) ∧
  (P.bigGroups.card : ℝ) ≤ F.C₀ * T x ∧
  (∀ g, F.vMin ≤ P.V g ∧ P.V g ≤ F.vMax) ∧
  (∀ g p, p ∈ P.primes g →
    if P.big g then Real.exp ((L x) ^ F.c) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp ((L x) ^ F.d)
    else Real.exp ((L x) ^ F.a) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp ((L x) ^ F.b))
abbrev Labels (M: ℕ) := (g: P.Group) → Fin M → P.Prime g
abbrev BigGroup := {g: P.Group // P.big g = true}
abbrev BigLabels (M: ℕ) := (g: P.BigGroup) → Fin M → P.Prime g.val
abbrev Aux (J: ℕ) := (g: P.Group) → Fin J → P.Prime g
abbrev BigAux (J: ℕ) := (g: P.BigGroup) → Fin J → P.Prime g.val
abbrev Permutations (M: ℕ) := P.Group → Equiv.Perm (Fin M)
abbrev BigPermutations (M: ℕ) := P.BigGroup → Equiv.Perm (Fin M)
def restrictBig {M: ℕ} (a: P.Labels M): P.BigLabels M := fun g => a g.val
def physical (M: ℕ) (n: ℤ) (a: P.Labels M): Prop :=
  ∀ g, Function.Injective (a g) ∧ ∀ i, ((a g i).val : ℤ) ∣ n
def markMass (M: ℕ): ℝ := ∏ g, (P.V g) ^ (-(M: ℤ))
def idealMass {M: ℕ} (a: P.BigLabels M): ℝ := ∏ g, ∏ i, P.mu g.val (a g i)
def act {M: ℕ} (π: P.Permutations M) (a: P.Labels M): P.Labels M :=
  fun g i => a g (π g i)
def actBig {M: ℕ} (π: P.BigPermutations M) (a: P.BigLabels M): P.BigLabels M :=
  fun g i => a g (π g i)
end PrimeGroups
structure Pattern (P : PrimeGroups) (J ell m : ℕ) where
  changed : P.Group → Finset (Fin J)
  small : ∀ g, P.big g = false → changed g = ∅
  bound : ∀ g, (changed g).card ≤ m
  coefficient : P.BigLabels (J + ell) → P.BigLabels (J + ell) → P.BigAux J → ℂ
  coefficient_aux_ext : ∀ a b u v,
    (∀ g i, i ∈ changed g.val → u g i = v g i) → coefficient a b u = coefficient a b v
namespace Pattern
variable {P: PrimeGroups} {J ell m: ℕ} (ν: Pattern P J ell m)
def slot (_ν: Pattern P J ell m) (i: Fin J): Fin (J + ell) := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right J ell)⟩
def shared (g: P.Group) (i: Fin (J + ell)): Prop :=
  ∃ j : Fin J, ν.slot j = i ∧ j ∉ ν.changed g
def t (g: P.Group): ℕ := ell + (ν.changed g).card
def D (a: P.Labels (J + ell)) (u: P.Aux J): ℕ :=
  ∏ g, ∏ i : Fin J, if i ∈ ν.changed g then (u g i).val else (a g (ν.slot i)).val
def DBig (a: P.BigLabels (J + ell)) (u: P.BigAux J): ℕ :=
  ∏ g, ∏ i : Fin J, if i ∈ ν.changed g.val then (u g i).val else (a g (ν.slot i)).val
def compatible (a b: P.Labels (J + ell)): Prop :=
  ∀ g i, ν.shared g i → a g i = b g i
def matchesBig (a b: P.BigLabels (J + ell)): Prop :=
  ∀ g i, ν.shared g.val i → a g i = b g i
def ban (a b: P.Labels (J + ell)) (u: P.Aux J): Prop :=
  ∀ g i, i ∈ ν.changed g → ∀ j, u g i ≠ a g j ∧ u g i ≠ b g j
def auxMass (_ν: Pattern P J ell m) (u: P.Aux J): ℝ := ∏ g, ∏ i, P.mu g (u g i)
def bigAuxMass (_ν: Pattern P J ell m) (u: P.BigAux J): ℝ := ∏ g, ∏ i, P.mu g.val (u g i)
def freshMass (b: P.BigLabels (J + ell)): ℝ :=
  ∏ g, ∏ i, if ν.shared g.val i then 1 else P.mu g.val (b g i)
def physicalTargetMass: ℝ := ∏ g, (P.V g) ^ (-(ν.t g: ℤ))
end Pattern
structure Model (F : FixedData) (P : PrimeGroups) (J m : ℕ) where
  patternCount : ℕ
  pattern : Fin patternCount → Pattern P J F.ell m
  k : ℤ
  zeta : ℝ
namespace Model
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ} (A: Model F P J m)
abbrev Labels (_A: Model F P J m) := P.Labels (J + F.ell)
abbrev BigLabels (_A: Model F P J m) := P.BigLabels (J + F.ell)
abbrev State := ℤ × A.Labels
def idealRaw (θ: ℝ) (a b: A.BigLabels): ℂ :=
  ∑ v, ∑ u : P.BigAux J,
    if (A.pattern v).matchesBig a b then
      ((A.pattern v).bigAuxMass u * (A.pattern v).freshMass b : ℝ) *
      (A.pattern v).coefficient a b u * imaginaryPower ((A.pattern v).DBig a u) A.zeta *
      phase (θ * (A.pattern v).DBig a u)
    else 0
def idealKernel (θ: ℝ) (a b: A.BigLabels): ℂ :=
  ((Fintype.card (P.BigPermutations (J + F.ell)) : ℂ) ^ 2)⁻¹ *
    ∑ π : P.BigPermutations (J + F.ell), ∑ τ : P.BigPermutations (J + F.ell),
      A.idealRaw θ (P.actBig π a) (P.actBig τ b)
def damping (_A: Model F P J m) (n: ℤ): ℝ := F.q ^ (((P.omega n: ℝ) - (J + F.ell) * P.count) / 2)
def physicalRaw (absolute: Bool) (z z' : A.State): ℂ :=
  if P.physical (J + F.ell) z.1 z.2 ∧ P.physical (J + F.ell) z'.1 z'.2 then
    ∑ v, ∑ u : P.Aux J,
      if (A.pattern v).compatible z.2 z'.2 ∧ (A.pattern v).ban z.2 z'.2 u ∧
          z'.1 = z.1 + A.k * ((A.pattern v).D z.2 u : ℤ) then
        let c := (A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
          (fun g => u g.val) * imaginaryPower ((A.pattern v).D z.2 u) A.zeta
        ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
          A.damping z.1 * A.damping z'.1 : ℝ) * (if absolute then (‖c‖ : ℂ) else c)
      else 0
  else 0
def physicalKernel (absolute: Bool) (z z' : A.State): ℂ :=
  ((Fintype.card (P.Permutations (J + F.ell)) : ℂ) ^ 2)⁻¹ *
    ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell),
      A.physicalRaw absolute (z.1, P.act π z.2) (z'.1, P.act τ z'.2)
def stateMass (z: A.State): ℝ :=
  if P.physical (J + F.ell) z.1 z.2 then P.markMass (J + F.ell) else 0
def patternMass: ℝ := ∑ v, sSup (Set.range (fun (z: A.BigLabels × A.BigLabels × P.BigAux J) =>
  ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))
end Model
def dyad (X: ℝ): Finset ℤ := Finset.Ico ⌈X⌉ ⌈2 * X⌉
def R (x: ℝ): ℕ := ⌈(L x) ^ ((52: ℝ) / 100)⌉₊
def N (x: ℝ): ℕ := 2 * R x
def kernelComp {α: Type*} (K H: α → α → ℂ) (a b: α): ℂ := ∑' z, K a z * H z b
def kernelPower {α: Type*} (K: α → α → ℂ): ℕ → α → α → ℂ
  | 0, a, b => if a = b then 1 else 0
  | n + 1, a, b => kernelComp K (kernelPower K n) a b
namespace Model
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ} (A: Model F P J m)
def adjointKernel (a b: A.State): ℂ := star (A.physicalKernel false b a)
def rootMoment (r: ℕ) (n: ℤ): ℝ :=
  (∑ a : A.Labels, ∑ b : A.Labels, (A.stateMass (n, a) : ℂ) *
    kernelPower (kernelComp (A.physicalKernel false) A.adjointKernel) r (n, a) (n, b)).re
def averageMoment (x X: ℝ): ℝ :=
  ((dyad X).card : ℝ)⁻¹ * ∑ n ∈ dyad X, A.rootMoment (R x) n
def pair (s t: Finset A.State) (f g: A.State → ℂ): ℂ :=
  ∑ a ∈ s, ∑ b ∈ t, (A.stateMass a : ℂ) * star (f a) * A.physicalKernel false a b * g b
def normSq (s: Finset A.State) (f: A.State → ℂ): ℝ :=
  ∑ z ∈ s, A.stateMass z * ‖f z‖ ^ 2
end Model
namespace PrimeGroups
variable (P: PrimeGroups)
abbrev GroupPrime := {p: ℕ // p ∈ P.allPrimes}
abbrev Residues := (p: P.GroupPrime) → Fin p.val
def pathFactor (n: ℕ) (q: Fin (n + 1) → ℝ) (h: Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (z : ℤ) : ℝ :=
  ∏ p ∈ P.allPrimes, ∏ i : Fin (n + 1),
    if p ∈ active i then (if (p : ℤ) ∣ z + h i then 1 else 0)
    else if (p : ℤ) ∣ z + h i then q i else 1
def residuePathFactor (n: ℕ) (q: Fin (n + 1) → ℝ) (h: Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (y : P.Residues) : ℝ :=
  ∏ p : P.GroupPrime, ∏ i : Fin (n + 1),
    if p.val ∈ active i then (if (p.val : ℤ) ∣ (y p).val + h i then 1 else 0)
    else if (p.val : ℤ) ∣ (y p).val + h i then q i else 1
def residueExpectation (n: ℕ) (q: Fin (n + 1) → ℝ) (h: Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) : ℝ :=
  (Fintype.card P.Residues : ℝ)⁻¹ * ∑ y : P.Residues, P.residuePathFactor n q h active y
end PrimeGroups
def visitQ (q: ℝ) (n: ℕ) (i: Fin (n + 1)): ℝ :=
  if i.val = 0 ∨ i.val = n then Real.sqrt q else q
def NormBound {α: Type*} (mass: α → ℝ) (K: α → α → ℂ) (C: ℝ): Prop :=
  ∀ (s t : Finset α) (f g : α → ℂ),
    ‖∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) * K a b * g b‖ ≤
      C * Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
        Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2)
def eta (F: FixedData) (n: ℕ) (i: Fin (n + 1)): ℝ := 1 - visitQ F.q n i
def baselinePrime (F: FixedData) (n p: ℕ): ℝ :=
  1 - (p : ℝ)⁻¹ * ∑ i : Fin (n + 1), eta F n i
def tiltedMu (F: FixedData) (P: PrimeGroups) (n: ℕ) (g: P.Group) (p: P.Prime g): ℝ :=
  (P.V g * p.val * baselinePrime F n p.val)⁻¹
def bigBaseline (F: FixedData) (P: PrimeGroups) (n: ℕ): ℝ :=
  ∏ g ∈ P.bigGroups, ∏ p ∈ P.primes g, baselinePrime F n p
def omissionNumber (F: FixedData) (P: PrimeGroups) (J: ℕ): ℕ :=
  Nat.choose (J + F.ell) F.ell ^ P.smallGroups.card
def memoryCutoff (x: ℝ): ℕ := ⌈(L x) ^ (2: ℕ)⌉₊
namespace PrimeGroups
variable (P: PrimeGroups)
abbrev SmallGroup := {g: P.Group // P.big g = false}
instance primeNeZero (g : P.Group) (p : P.Prime g) : NeZero p.val :=
  ⟨(P.prime g p.val p.property).ne_zero⟩
abbrev SmallResidues := (g: P.SmallGroup) → (p: P.Prime g.val) → ZMod p.val
abbrev Particle (g: P.Group) := (p: P.Prime g) × ZMod p.val
abbrev Memory (g: P.Group) := Multiset (P.Particle g)
abbrev MemoryState (M: ℕ) := P.SmallResidues × P.Labels M × ((g: P.BigGroup) → P.Memory g.val)
def smallPhysical {M: ℕ} (y: P.SmallResidues) (a: P.Labels M): Prop :=
  ∀ g : P.SmallGroup, Function.Injective (a g.val) ∧ ∀ i, y g (a g.val i) = 0
def memorySize {M: ℕ} (z: P.MemoryState M): ℕ := ∑ g, (z.2.2 g).card
def memoryWeight {M: ℕ} (v: ℝ) (z: P.MemoryState M): ℝ := v ^ P.memorySize z
def emptyBoundary {M: ℕ} (z: P.MemoryState M): ℂ :=
  if ∀ g, z.2.2 g = 0 then 1 else 0
def groupMemoryMass (F: FixedData) (n: ℕ) (g: P.Group) (z: P.Memory g): ℝ :=
  (z.map (fun u => tiltedMu F P n g u.1)).prod /
    ∏ u ∈ z.toFinset, ((z.count u).factorial : ℝ)
def memoryMass (F: FixedData) (J n: ℕ) (z: P.MemoryState (J + F.ell)): ℝ :=
  if P.smallPhysical z.1 z.2.1 then
    (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
      (∏ g : P.BigGroup, ∏ i, tiltedMu F P n g.val (z.2.1 g.val i)) *
      ∏ g : P.BigGroup, P.groupMemoryMass F n g.val (z.2.2 g)
  else 0
end PrimeGroups
def WeightedBounds {α: Type*} (mass w: α → ℝ) (K: α → α → ℂ) (C: ℝ): Prop :=
  (∀ a, Summable (fun b => ‖K a b‖ * w b) ∧
    ∑' b, ‖K a b‖ * w b ≤ C * w a) ∧
  (∀ b, Summable (fun a => mass a * ‖K a b‖ * w a) ∧
    ∑' a, mass a * ‖K a b‖ * w a ≤ C * mass b * w b)
def projectKernel {α: Type*} (keep: α → Prop) (K: α → α → ℂ) (a b: α): ℂ :=
  if keep a ∧ keep b then K a b else 0
def BirthCollection {a: ℕ} (π: Finset (Finset (Fin a))): Prop :=
  (∀ B ∈ π, 2 ≤ B.card) ∧ (π : Set (Finset (Fin a))).Pairwise Disjoint
def birthRank {a: ℕ} (π: Finset (Finset (Fin a))): ℕ := ∑ B ∈ π, (B.card - 1)
def birthMobius {a: ℕ} (π: Finset (Finset (Fin a))): ℤ :=
  ∏ B ∈ π, (-1 : ℤ) ^ (B.card - 1) * (Nat.factorial (B.card - 1) : ℤ)
def birthEvent {a: ℕ} (performed: Finset (Fin a)) (value: Fin a → ℕ)
    (π : Finset (Finset (Fin a))) : Prop :=
  ∀ B ∈ π, B ⊆ performed ∧ ∀ i ∈ B, ∀ j ∈ B, value i = value j
end Erdos821.S2
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2
def cycleBirthBlocks {a: ℕ} (σ: Equiv.Perm (Fin a)): Finset (Finset (Fin a)) :=
  σ.cycleFactorsFinset.image Equiv.Perm.support
theorem cycleBirthBlocks_collection {a: ℕ} (σ: Equiv.Perm (Fin a)) :
    BirthCollection (cycleBirthBlocks σ) := by
  classical
  constructor
  · intro B hB
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
  · intro B hB C hC hBC
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hC
    have hcd : c ≠ d := fun h => hBC (congrArg Equiv.Perm.support h)
    exact (σ.cycleFactorsFinset_pairwise_disjoint hc hd hcd).disjoint_support
theorem cycleBirthBlocks_union {a: ℕ} (σ: Equiv.Perm (Fin a)) :
    (cycleBirthBlocks σ).biUnion id = σ.support := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨B, hB, hi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    exact (Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset).mpr ⟨c, hc, hi⟩
  · intro hi
    obtain ⟨c, hc, hi⟩ := (Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset).mp hi
    exact Finset.mem_biUnion.mpr ⟨c.support, Finset.mem_image.mpr ⟨c, hc, rfl⟩, hi⟩
theorem cycleBirthBlocks_event {a: ℕ} (σ: Equiv.Perm (Fin a))
    (performed : Finset (Fin a)) (value : Fin a → ℕ) :
    birthEvent performed value (cycleBirthBlocks σ) ↔
      σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i := by
  classical
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨c, hc, hi⟩ :=
        Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hi
      exact (h c.support (Finset.mem_image.mpr ⟨c, hc, rfl⟩)).1 hi
    · intro i
      by_cases hi : σ i = i
      · rw [hi]
      · obtain ⟨c, hc, hic⟩ :=
          Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp
            (Equiv.Perm.mem_support.mpr hi)
        have hci := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 i hic
        rw [← hci]
        exact (h c.support (Finset.mem_image.mpr ⟨c, hc, rfl⟩)).2
          (c i) (Equiv.Perm.apply_mem_support.mpr hic) i hic
  · rintro ⟨hs, hv⟩ B hB
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    constructor
    · exact (Equiv.Perm.mem_cycleFactorsFinset_support_le hc).trans hs
    · intro i hi j hj
      have hcv : ∀ x, value (c x) = value x := by
        intro x
        by_cases hx : x ∈ c.support
        · rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hx]
          exact hv x
        · rw [Equiv.Perm.notMem_support.mp hx]
      have hp : ∀ n : ℕ, ∀ x, value ((c ^ n) x) = value x := by
        intro n
        induction n with
        | zero => intro x; rfl
        | succ n ih =>
          intro x
          rw [pow_succ, Equiv.Perm.mul_apply, ih, hcv]
      obtain ⟨n, hn⟩ :=
        ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.sameCycle
          (Equiv.Perm.mem_support.mp hi) (Equiv.Perm.mem_support.mp hj)).exists_nat_pow_eq
      rw [← hn]
      exact (hp n i).symm
theorem birth_support_le {a: ℕ} (π: Finset (Finset (Fin a))) (hπ: BirthCollection π) :
    (π.biUnion id).card ≤ 2 * birthRank π := by
  classical
  calc
    (π.biUnion id).card ≤ ∑ B ∈ π, B.card := Finset.card_biUnion_le
    _ ≤ ∑ B ∈ π, 2 * (B.card - 1) := by
      apply Finset.sum_le_sum
      intro B hB
      have hB' := hπ.1 B hB
      omega
    _ = 2 * birthRank π := by
      unfold birthRank
      exact (Finset.mul_sum π (fun B => B.card - 1) 2).symm
end Erdos821.S2
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2
variable {α: Type*} [Fintype α] [DecidableEq α]
def cyclesOn (B: Finset α): Finset (Equiv.Perm α) :=
  Finset.univ.filter (fun c => c.IsCycle ∧ c.support = B)
def tailOrders (B: Finset α) (x: α): Finset (List α) :=
  (B.erase x).toList.permutations.toFinset
omit [Fintype α] in
lemma tailOrders_properties (B: Finset α) (x: α) (hx: x ∈ B)
    (l : List α) (hl : l ∈ tailOrders B x) :
    l.Nodup ∧ x ∉ l ∧ l.toFinset = B.erase x ∧ l.length = B.card - 1 := by
  have hp := List.mem_permutations.mp (List.mem_toFinset.mp hl)
  have hn : l.Nodup := hp.nodup_iff.mpr (B.erase x).nodup_toList
  have hs : l.toFinset = B.erase x := by
    ext y
    simpa only [List.mem_toFinset, Finset.mem_toList] using
      (hp.mem_iff : y ∈ l ↔ y ∈ (B.erase x).toList)
  refine ⟨hn, ?_, hs, ?_⟩
  · intro hxl
    have hxm : x ∈ l.toFinset := List.mem_toFinset.mpr hxl
    rw [hs] at hxm
    exact Finset.notMem_erase x B hxm
  · rw [hp.length_eq, Finset.length_toList, Finset.card_erase_of_mem hx]
lemma anchoredCycle_properties (B: Finset α) (x: α) (hx: x ∈ B)
    (hB : 2 ≤ B.card) (l : List α) (hl : l ∈ tailOrders B x) :
    (x :: l).Nodup ∧ 2 ≤ (x :: l).length ∧
      (x :: l).formPerm.IsCycle ∧ (x :: l).formPerm.support = B ∧
      (x :: l).formPerm.toList x = x :: l := by
  obtain ⟨hn, hxl, hs, hlen⟩ := tailOrders_properties B x hx l hl
  have hn' : (x :: l).Nodup := List.nodup_cons.mpr ⟨hxl, hn⟩
  have hlen' : 2 ≤ (x :: l).length := by simp only [List.length_cons, hlen]; omega
  have hs' : (x :: l).toFinset = B := by
    simp only [List.toFinset_cons, hs, Finset.insert_erase hx]
  refine ⟨hn', hlen', List.isCycle_formPerm hn' hlen', ?_, ?_⟩
  · rw [List.support_formPerm_of_nodup _ hn', hs']
    intro y hy
    have := congrArg List.length hy
    simp only [List.length_cons, List.length_nil] at this
    omega
  · simpa using Equiv.Perm.toList_formPerm_nontrivial (x :: l) hlen' hn'
lemma anchoredCycle_image (B: Finset α) (x: α) (hx: x ∈ B)
    (hB : 2 ≤ B.card) :
    (tailOrders B x).image (fun l => (x :: l).formPerm) = cyclesOn B := by
  ext c
  constructor
  · intro hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
    have hp := anchoredCycle_properties B x hx hB l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2.1, hp.2.2.2.1⟩
  · intro hc
    obtain ⟨_, hcyc, hs⟩ := Finset.mem_filter.mp hc
    have hx' : x ∈ c.support := by simpa only [hs] using hx
    have hlist : (c.toList x).toFinset = B := by
      rw [← hs]
      ext y
      simp only [List.mem_toFinset, Equiv.Perm.mem_toList_iff]
      constructor
      · rintro ⟨hxy, _⟩
        exact hxy.mem_support_iff.mp hx'
      · intro hy
        exact ⟨hcyc.sameCycle (Equiv.Perm.mem_support.mp hx')
          (Equiv.Perm.mem_support.mp hy), hx'⟩
    cases heq : c.toList x with
    | nil =>
      have := Equiv.Perm.toList_eq_nil_iff.mp heq
      exact False.elim (this hx')
    | cons y l =>
      have hy : y = x := by
        simpa only [heq, List.getElem_cons_zero] using c.toList_getElem_zero x hx'
      subst y
      have hnodup : (x :: l).Nodup := by simpa only [heq] using c.nodup_toList x
      have hn : l.Nodup := (List.nodup_cons.mp hnodup).2
      have hxl : x ∉ l := (List.nodup_cons.mp hnodup).1
      have hs' : insert x l.toFinset = B := by
        simpa only [heq, List.toFinset_cons] using hlist
      have htail : l.toFinset = B.erase x := by
        rw [← hs']
        simp only [Finset.erase_insert_eq_erase]
        exact (Finset.erase_eq_of_notMem (by simpa using hxl)).symm
      have hl : l ∈ tailOrders B x := by
        apply List.mem_toFinset.mpr
        apply List.mem_permutations.mpr
        apply List.perm_of_nodup_nodup_toFinset_eq hn (B.erase x).nodup_toList
        simpa only [Finset.toList_toFinset] using htail
      have hcform : (x :: l).formPerm = c := by
        rw [← heq, Equiv.Perm.formPerm_toList, hcyc.cycleOf_eq (Equiv.Perm.mem_support.mp hx')]
      exact Finset.mem_image.mpr ⟨l, hl, hcform⟩
lemma anchoredCycle_injective (B: Finset α) (x: α) (hx: x ∈ B)
    (hB : 2 ≤ B.card) :
    Set.InjOn (fun l : List α => (x :: l).formPerm) (tailOrders B x) := by
  intro l hl l' hl' h
  have h1 := (anchoredCycle_properties B x hx hB l hl).2.2.2.2
  have h2 := (anchoredCycle_properties B x hx hB l' hl').2.2.2.2
  have he := congrArg (fun c : Equiv.Perm α => c.toList x) h
  rw [h1, h2] at he
  exact List.cons.inj he |>.2
theorem cyclesOn_card (B: Finset α) (hB: 2 ≤ B.card) :
    (cyclesOn B).card = (B.card - 1).factorial := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  rw [← anchoredCycle_image B x hx hB,
    Finset.card_image_of_injOn (anchoredCycle_injective B x hx hB)]
  unfold tailOrders
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (B.erase x).nodup_toList),
    List.length_permutations, Finset.length_toList, Finset.card_erase_of_mem hx]
end Erdos821.S2
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2
theorem birthRank_add_card {a: ℕ} (π: Finset (Finset (Fin a)))
    (hπ : BirthCollection π) :
    birthRank π + π.card = (π.biUnion id).card := by
  classical
  have he : (∑ B ∈ π, B.card) = birthRank π + π.card := by
    calc
      (∑ B ∈ π, B.card) = ∑ B ∈ π, (B.card - 1 + 1) := by
        apply Finset.sum_congr rfl
        intro B hB
        have := hπ.1 B hB
        omega
      _ = birthRank π + π.card := by
        simp [birthRank, Finset.sum_add_distrib]
  exact he.symm.trans (Finset.card_biUnion hπ.2).symm
theorem cycleFactors_support_injective {a: ℕ} (σ: Equiv.Perm (Fin a)) :
    Set.InjOn (fun c : Equiv.Perm (Fin a) => c.support)
      (σ.cycleFactorsFinset : Set (Equiv.Perm (Fin a))) := by
  classical
  intro c hc d hd hsd
  by_contra hcd
  have hdis := (σ.cycleFactorsFinset_pairwise_disjoint hc hd hcd).disjoint_support
  have hempty : c.support = ∅ := by
    have hdis' : Disjoint c.support c.support := by simpa only [← hsd] using hdis
    exact disjoint_self.mp hdis'
  have hcard := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
  simp [hempty] at hcard
theorem cycleBirthBlocks_card {a: ℕ} (σ: Equiv.Perm (Fin a)) :
    (cycleBirthBlocks σ).card = σ.cycleFactorsFinset.card := by
  classical
  exact Finset.card_image_of_injOn (cycleFactors_support_injective σ)
theorem cycleBirthBlocks_rank_add_card {a: ℕ} (σ: Equiv.Perm (Fin a)) :
    birthRank (cycleBirthBlocks σ) + σ.cycleFactorsFinset.card = σ.support.card := by
  simpa only [cycleBirthBlocks_card, cycleBirthBlocks_union] using
    birthRank_add_card (cycleBirthBlocks σ) (cycleBirthBlocks_collection σ)
theorem cycleBirthBlocks_sign {a: ℕ} (σ: Equiv.Perm (Fin a)) :
    (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ birthRank (cycleBirthBlocks σ) := by
  classical
  have hs : (Equiv.Perm.sign σ : ℤ) =
      (-1 : ℤ) ^ (σ.support.card + σ.cycleFactorsFinset.card) := by
    have hp := congrArg (fun u : ℤˣ => (u : ℤ)) (Equiv.Perm.sign_of_cycleType σ)
    rw [Equiv.Perm.sum_cycleType] at hp
    simpa [Equiv.Perm.cycleType] using hp
  have he : σ.support.card + σ.cycleFactorsFinset.card =
      birthRank (cycleBirthBlocks σ) + 2 * σ.cycleFactorsFinset.card := by
    have := cycleBirthBlocks_rank_add_card σ
    omega
  rw [hs, he, pow_add, pow_mul]
  simp
end Erdos821.S2
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
