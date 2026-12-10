import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.Defs
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.KernelAux2

/-!
Auxiliary lemmas for `Kernel.lean`, part 3: weighted moments of `phiR`.
-/

namespace GouLegendre

namespace KernelAux

open Complex MeasureTheory

noncomputable section

/-! ### Elementary comparison functions -/

lemma integrable_T : Integrable fun s : ℝ => Real.exp (-(1 / 16) * s ^ 2) :=
  integrable_exp_neg_mul_sq (by norm_num)

lemma integral_T_le : ∫ s : ℝ, Real.exp (-(1 / 16) * s ^ 2) ≤ 8 := by
  rw [integral_gaussian (1 / 16), Real.sqrt_le_iff]
  constructor
  · norm_num
  · have h := Real.pi_le_four
    have h2 : Real.pi / (1 / 16) = 16 * Real.pi := by ring
    rw [h2]
    nlinarith

lemma integral_tail_bound {K : ℝ} (hK : 0 ≤ K) :
    ∫ s : ℝ, K * Real.exp (-(1 / 16) * s ^ 2) ≤ 8 * K := by
  rw [MeasureTheory.integral_const_mul]
  nlinarith [integral_T_le]

lemma one_add_abs_sq_le (s : ℝ) :
    (1 + |s|) ^ 2 ≤ Real.exp 16 * Real.exp ((1 / 16) * s ^ 2) := by
  have h1 : 1 + |s| ≤ Real.exp |s| := by linarith [Real.add_one_le_exp |s|]
  have h2 : (1 + |s|) ^ 2 ≤ (Real.exp |s|) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (Real.exp |s|) ^ 2 = Real.exp (2 * |s|) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h4 : 2 * |s| ≤ 16 + (1 / 16) * s ^ 2 := by
    have h5 := sq_nonneg (|s| - 16)
    have h6 : |s| ^ 2 = s ^ 2 := sq_abs s
    nlinarith
  calc (1 + |s|) ^ 2 ≤ (Real.exp |s|) ^ 2 := h2
    _ = Real.exp (2 * |s|) := h3
    _ ≤ Real.exp (16 + (1 / 16) * s ^ 2) := Real.exp_le_exp.mpr h4
    _ = Real.exp 16 * Real.exp ((1 / 16) * s ^ 2) := Real.exp_add _ _

lemma rpow_le_sq {a : ℝ} (ha : a ≤ 2) (s : ℝ) : (1 + |s|) ^ a ≤ (1 + |s|) ^ 2 := by
  have h1 : (1 : ℝ) ≤ 1 + |s| := by linarith [abs_nonneg s]
  calc (1 + |s|) ^ a ≤ (1 + |s|) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 ha
    _ = (1 + |s|) ^ 2 := Real.rpow_two _

lemma continuous_one_add_abs_rpow (a : ℝ) : Continuous fun s : ℝ => (1 + |s|) ^ a :=
  (continuous_const.add continuous_abs).rpow_const fun s =>
    Or.inl (add_pos_of_pos_of_nonneg one_pos (abs_nonneg s)).ne'

/-! ### Pointwise bounds for the weighted function -/

lemma tail_pointwise {M s a : ℝ} (hM : 0 < M) (hs : 2 * M ≤ |s|) (ha : a ≤ 2) :
    phiR M s * (1 + |s|) ^ a ≤
      M * Real.exp 16 * Real.exp (-M ^ 2 / 2) * Real.exp (-(1 / 16) * s ^ 2) := by
  have h1 := phiR_tail' hM hs
  have h2 : (1 + |s|) ^ a ≤ Real.exp 16 * Real.exp ((1 / 16) * s ^ 2) :=
    (rpow_le_sq ha s).trans (one_add_abs_sq_le s)
  have h0 : 0 ≤ (1 + |s|) ^ a := Real.rpow_nonneg (by positivity) _
  have hs2 : 4 * M ^ 2 ≤ s ^ 2 := by
    have h3 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * M) hs 2
    rw [sq_abs] at h3
    nlinarith
  calc phiR M s * (1 + |s|) ^ a
      ≤ (M * Real.exp (-s ^ 2 / 4)) * (Real.exp 16 * Real.exp ((1 / 16) * s ^ 2)) :=
        mul_le_mul h1 h2 h0 (by positivity)
    _ = M * Real.exp 16 * (Real.exp (-s ^ 2 / 4) * Real.exp ((1 / 16) * s ^ 2)) := by ring
    _ = M * Real.exp 16 * Real.exp (-s ^ 2 / 4 + (1 / 16) * s ^ 2) := by rw [Real.exp_add]
    _ ≤ M * Real.exp 16 * Real.exp (-M ^ 2 / 2 + -(1 / 16) * s ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        linarith
    _ = M * Real.exp 16 * Real.exp (-M ^ 2 / 2) * Real.exp (-(1 / 16) * s ^ 2) := by
        rw [Real.exp_add]
        ring

lemma global_pointwise {M a : ℝ} (hM : 0 < M) (ha : a ≤ 2) (s : ℝ) :
    phiR M s * (1 + |s|) ^ a ≤
      (M + Real.exp (M ^ 2)) * Real.exp 16 * Real.exp (-(1 / 16) * s ^ 2) := by
  have hT : 0 < Real.exp (-(1 / 16) * s ^ 2) := Real.exp_pos _
  have h16 : 0 < Real.exp 16 := Real.exp_pos _
  have hEM : 0 < Real.exp (M ^ 2) := Real.exp_pos _
  rcases le_or_gt (2 * M) |s| with hs | hs
  · have h1 := tail_pointwise hM hs ha
    have hE : Real.exp (-M ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg M])
    have h2 : M * Real.exp 16 * Real.exp (-M ^ 2 / 2) ≤ (M + Real.exp (M ^ 2)) * Real.exp 16 := by
      calc M * Real.exp 16 * Real.exp (-M ^ 2 / 2) ≤ M * Real.exp 16 * 1 :=
            mul_le_mul_of_nonneg_left hE (by positivity)
        _ ≤ (M + Real.exp (M ^ 2)) * Real.exp 16 := by nlinarith [mul_pos hEM h16]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hT.le)
  · have h0 : 0 ≤ (1 + |s|) ^ a := Real.rpow_nonneg (by positivity) _
    have h2 : (1 + |s|) ^ a ≤ Real.exp 16 * Real.exp ((1 / 16) * s ^ 2) :=
      (rpow_le_sq ha s).trans (one_add_abs_sq_le s)
    have hs2 : s ^ 2 ≤ 4 * M ^ 2 := by
      have h3 := pow_le_pow_left₀ (abs_nonneg s) hs.le 2
      rw [sq_abs] at h3
      nlinarith
    calc phiR M s * (1 + |s|) ^ a ≤ 1 * (Real.exp 16 * Real.exp ((1 / 16) * s ^ 2)) :=
          mul_le_mul (phiR_le_one' hM s) h2 h0 (by norm_num)
      _ = Real.exp 16 * Real.exp ((1 / 16) * s ^ 2) := one_mul _
      _ ≤ Real.exp 16 * Real.exp (M ^ 2 + -(1 / 16) * s ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ h16.le
          apply Real.exp_le_exp.mpr
          nlinarith [sq_nonneg M]
      _ = Real.exp (M ^ 2) * Real.exp 16 * Real.exp (-(1 / 16) * s ^ 2) := by
          rw [Real.exp_add]
          ring
      _ ≤ (M + Real.exp (M ^ 2)) * Real.exp 16 * Real.exp (-(1 / 16) * s ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ hT.le
          apply mul_le_mul_of_nonneg_right _ h16.le
          linarith

lemma central_pointwise {M s a : ℝ} (hM : 1 ≤ M) (ha : 0 ≤ a) (ha' : a ≤ 2)
    (hs : |s| ≤ 2 * M) : phiR M s * (1 + |s|) ^ a ≤ 9 * M ^ a := by
  have hM0 : 0 < M := by linarith
  have h0 : 0 ≤ (1 + |s|) ^ a := Real.rpow_nonneg (by positivity) _
  have hMa : 0 ≤ M ^ a := Real.rpow_nonneg hM0.le _
  calc phiR M s * (1 + |s|) ^ a ≤ 1 * (1 + |s|) ^ a :=
        mul_le_mul_of_nonneg_right (phiR_le_one' hM0 s) h0
    _ = (1 + |s|) ^ a := one_mul _
    _ ≤ (3 * M) ^ a := Real.rpow_le_rpow (by positivity) (by linarith) ha
    _ = 3 ^ a * M ^ a := Real.mul_rpow (by norm_num) hM0.le
    _ ≤ 9 * M ^ a := by
        apply mul_le_mul_of_nonneg_right _ hMa
        calc (3 : ℝ) ^ a ≤ 3 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha'
          _ = 9 := by rw [Real.rpow_two]; norm_num

/-! ### Integrability -/

theorem phiR_moment_integrable' {M a : ℝ} (hM : 0 < M) (ha' : a ≤ 2) :
    Integrable fun s : ℝ => phiR M s * (1 + |s|) ^ a := by
  have hg : Integrable (fun s : ℝ =>
      (M + Real.exp (M ^ 2)) * Real.exp 16 * Real.exp (-(1 / 16) * s ^ 2)) :=
    integrable_T.const_mul _
  refine hg.mono' ?_ (Filter.Eventually.of_forall fun s => ?_)
  · exact ((phiR_continuous' M).mul (continuous_one_add_abs_rpow a)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg
      (mul_nonneg (phiR_nonneg' hM s) (Real.rpow_nonneg (by positivity) a))]
    exact global_pointwise hM ha' s

/-! ### Splitting an integral into a central part and a tail -/

lemma integral_split_le {f : ℝ → ℝ} {L A B : ℝ} (hL : 0 ≤ L) (hf : Integrable f)
    (hc : ∫ s in (-L)..L, f s ≤ A) (g : ℝ → ℝ) (hg : Integrable g) (hg0 : ∀ s, 0 ≤ g s)
    (hfg : ∀ s, L ≤ |s| → f s ≤ g s) (hB : ∫ s, g s ≤ B) : ∫ s, f s ≤ A + B := by
  rw [← integral_add_compl (measurableSet_Ioc (a := -L) (b := L)) hf]
  have h1 : ∫ s in Set.Ioc (-L) L, f s = ∫ s in (-L)..L, f s :=
    (intervalIntegral.integral_of_le (by linarith)).symm
  have h2 : ∫ s in (Set.Ioc (-L) L)ᶜ, f s ≤ ∫ s in (Set.Ioc (-L) L)ᶜ, g s := by
    apply setIntegral_mono_on hf.integrableOn hg.integrableOn measurableSet_Ioc.compl
    intro s hs
    apply hfg
    simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
    rcases hs with h | h
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  have h3 : ∫ s in (Set.Ioc (-L) L)ᶜ, g s ≤ ∫ s, g s :=
    setIntegral_le_integral hg (Filter.Eventually.of_forall hg0)
  linarith

/-! ### Moments with nonnegative exponent -/

theorem phiR_moments' :
    ∃ C : ℝ, 0 < C ∧ ∀ M a : ℝ, 1 ≤ M → 0 ≤ a → a ≤ 2 →
      (∫ s : ℝ, phiR M s * (1 + |s|) ^ a ≤ C * M ^ (1 + a)) ∧
      (∫ s in {s : ℝ | 2 * M < |s|}, phiR M s * (1 + |s|) ^ a ≤
        C * M ^ (1 + a) * Real.exp (-M ^ 2 / 2)) := by
  refine ⟨36 + 8 * Real.exp 16, by positivity, ?_⟩
  intro M a hM ha ha'
  have hM0 : 0 < M := by linarith
  have h16 : 0 < Real.exp 16 := Real.exp_pos _
  have hE0 : 0 < Real.exp (-M ^ 2 / 2) := Real.exp_pos _
  have hE : Real.exp (-M ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg M])
  have hMa : M ≤ M ^ (1 + a) := by
    calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
      _ ≤ M ^ (1 + a) := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  have hMa0 : 0 ≤ M ^ (1 + a) := Real.rpow_nonneg hM0.le _
  have hMa' : M * M ^ a = M ^ (1 + a) := by rw [Real.rpow_add hM0, Real.rpow_one]
  have hf := phiR_moment_integrable' (M := M) (a := a) hM0 ha'
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = M * Real.exp 16 * Real.exp (-M ^ 2 / 2) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hg : Integrable fun s : ℝ => K * Real.exp (-(1 / 16) * s ^ 2) := integrable_T.const_mul K
  have hg0 : ∀ s : ℝ, 0 ≤ K * Real.exp (-(1 / 16) * s ^ 2) :=
    fun s => mul_nonneg hK0 (Real.exp_pos _).le
  have htp : ∀ s : ℝ, 2 * M ≤ |s| →
      phiR M s * (1 + |s|) ^ a ≤ K * Real.exp (-(1 / 16) * s ^ 2) := by
    intro s hs
    rw [hK]
    exact tail_pointwise hM0 hs ha'
  have h8 := integral_tail_bound hK0
  constructor
  · have hc : ∫ s in (-(2 * M))..(2 * M), phiR M s * (1 + |s|) ^ a ≤ 36 * M ^ (1 + a) := by
      have h1 : ∫ s in (-(2 * M))..(2 * M), phiR M s * (1 + |s|) ^ a ≤
          ∫ _ in (-(2 * M))..(2 * M), 9 * M ^ a := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · exact hf.intervalIntegrable
        · exact intervalIntegrable_const
        · intro s hs
          exact central_pointwise hM ha ha' (abs_le.mpr ⟨hs.1, hs.2⟩)
      have h2 : ∫ _ in (-(2 * M))..(2 * M), 9 * M ^ a = 36 * M ^ (1 + a) := by
        rw [intervalIntegral.integral_const, ← hMa', smul_eq_mul]
        ring
      linarith
    have h3 := integral_split_le (L := 2 * M) (by linarith) hf hc _ hg hg0 htp h8
    have hK' : K ≤ Real.exp 16 * M ^ (1 + a) := by
      calc K = Real.exp 16 * (M * Real.exp (-M ^ 2 / 2)) := by rw [hK]; ring
        _ ≤ Real.exp 16 * (M ^ (1 + a) * 1) := by
            apply mul_le_mul_of_nonneg_left _ h16.le
            exact mul_le_mul hMa hE hE0.le hMa0
        _ = Real.exp 16 * M ^ (1 + a) := by ring
    calc ∫ s : ℝ, phiR M s * (1 + |s|) ^ a ≤ 36 * M ^ (1 + a) + 8 * K := h3
      _ ≤ 36 * M ^ (1 + a) + 8 * (Real.exp 16 * M ^ (1 + a)) := by linarith
      _ = (36 + 8 * Real.exp 16) * M ^ (1 + a) := by ring
  · have hS : MeasurableSet {s : ℝ | 2 * M < |s|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    have h1 : ∫ s in {s : ℝ | 2 * M < |s|}, phiR M s * (1 + |s|) ^ a ≤
        ∫ s in {s : ℝ | 2 * M < |s|}, K * Real.exp (-(1 / 16) * s ^ 2) := by
      apply setIntegral_mono_on hf.integrableOn hg.integrableOn hS
      intro s hs
      exact htp s (le_of_lt hs)
    have h2 : ∫ s in {s : ℝ | 2 * M < |s|}, K * Real.exp (-(1 / 16) * s ^ 2) ≤
        ∫ s, K * Real.exp (-(1 / 16) * s ^ 2) :=
      setIntegral_le_integral hg (Filter.Eventually.of_forall hg0)
    have e1 : 8 * Real.exp 16 * M ≤ 8 * Real.exp 16 * M ^ (1 + a) :=
      mul_le_mul_of_nonneg_left hMa (by positivity)
    have e2 : 0 ≤ 36 * M ^ (1 + a) := by positivity
    calc ∫ s in {s : ℝ | 2 * M < |s|}, phiR M s * (1 + |s|) ^ a ≤ 8 * K := by linarith
      _ = 8 * Real.exp 16 * M * Real.exp (-M ^ 2 / 2) := by rw [hK]; ring
      _ ≤ (36 + 8 * Real.exp 16) * M ^ (1 + a) * Real.exp (-M ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_right _ hE0.le
          linarith

/-! ### Moments with exponent in `(-1, 0]` -/

lemma integral_one_add_abs_rpow {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    ∫ s in (-L)..L, (1 + |s|) ^ (a - 1) = 2 * (((1 + L) ^ a - 1) / a) := by
  have hcont : Continuous fun s : ℝ => (1 + |s|) ^ (a - 1) := continuous_one_add_abs_rpow (a - 1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-L) 0)
    (hcont.intervalIntegrable 0 L)]
  have hpow : ∀ p q : ℝ, ∫ x in p..q, x ^ (a - 1) = (q ^ a - p ^ a) / a := by
    intro p q
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel]
  have hr : ∫ s in (0 : ℝ)..L, (1 + |s|) ^ (a - 1) = ((1 + L) ^ a - 1) / a := by
    have h1 : ∫ s in (0 : ℝ)..L, (1 + |s|) ^ (a - 1) = ∫ s in (0 : ℝ)..L, (1 + s) ^ (a - 1) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le hL] at hs
      simp only [abs_of_nonneg hs.1]
    have h2 : ∫ s in (0 : ℝ)..L, (1 + s) ^ (a - 1) = ∫ x in (1 + 0)..(1 + L), x ^ (a - 1) :=
      intervalIntegral.integral_comp_add_left (fun x : ℝ => x ^ (a - 1)) 1
    rw [h1, h2, hpow, add_zero, Real.one_rpow]
  have hl : ∫ s in (-L)..0, (1 + |s|) ^ (a - 1) = ((1 + L) ^ a - 1) / a := by
    have h1 : ∫ s in (-L)..0, (1 + |s|) ^ (a - 1) = ∫ s in (-L)..0, (1 - s) ^ (a - 1) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      simp only [abs_of_nonpos hs.2, sub_eq_add_neg]
    have h2 : ∫ s in (-L)..0, (1 - s) ^ (a - 1) = ∫ x in (1 - 0)..(1 - -L), x ^ (a - 1) :=
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (a - 1)) 1
    rw [h1, h2, hpow, sub_zero, sub_neg_eq_add, Real.one_rpow]
  rw [hl, hr]
  ring

theorem phiR_moment_neg' :
    ∃ C : ℝ, 0 < C ∧ ∀ M a : ℝ, 1 ≤ M → 0 < a → a ≤ 1 →
      ∫ s : ℝ, phiR M s * (1 + |s|) ^ (a - 1) ≤ C / a * M ^ a := by
  refine ⟨6 + 8 * Real.exp 16, by positivity, ?_⟩
  intro M a hM ha ha'
  have hM0 : 0 < M := by linarith
  have h16 : 0 < Real.exp 16 := Real.exp_pos _
  have hf := phiR_moment_integrable' (M := M) (a := a - 1) hM0 (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = M * Real.exp 16 * Real.exp (-M ^ 2 / 2) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hK1 : K ≤ Real.exp 16 := by
    have h1 : M * Real.exp (-M ^ 2 / 2) ≤ 1 := by
      have h2 : M ≤ Real.exp (M ^ 2 / 2) := by
        have h3 := Real.add_one_le_exp (M ^ 2 / 2)
        nlinarith [sq_nonneg (M - 1)]
      have h3 : Real.exp (-M ^ 2 / 2) = (Real.exp (M ^ 2 / 2))⁻¹ := by
        rw [← Real.exp_neg]
        congr 1
        ring
      rw [h3, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact h2
    calc K = (M * Real.exp (-M ^ 2 / 2)) * Real.exp 16 := by rw [hK]; ring
      _ ≤ 1 * Real.exp 16 := mul_le_mul_of_nonneg_right h1 h16.le
      _ = Real.exp 16 := one_mul _
  have hg : Integrable fun s : ℝ => K * Real.exp (-(1 / 16) * s ^ 2) := integrable_T.const_mul K
  have hg0 : ∀ s : ℝ, 0 ≤ K * Real.exp (-(1 / 16) * s ^ 2) :=
    fun s => mul_nonneg hK0 (Real.exp_pos _).le
  have htp : ∀ s : ℝ, 2 * M ≤ |s| →
      phiR M s * (1 + |s|) ^ (a - 1) ≤ K * Real.exp (-(1 / 16) * s ^ 2) := by
    intro s hs
    rw [hK]
    exact tail_pointwise hM0 hs (by linarith)
  have hMa1 : 1 ≤ M ^ a := Real.one_le_rpow hM ha.le
  have hMa0 : 0 ≤ M ^ a := by linarith
  have hc : ∫ s in (-(2 * M))..(2 * M), phiR M s * (1 + |s|) ^ (a - 1) ≤ 6 / a * M ^ a := by
    have hcont : Continuous fun s : ℝ => (1 + |s|) ^ (a - 1) :=
      continuous_one_add_abs_rpow (a - 1)
    have h1 : ∫ s in (-(2 * M))..(2 * M), phiR M s * (1 + |s|) ^ (a - 1) ≤
        ∫ s in (-(2 * M))..(2 * M), (1 + |s|) ^ (a - 1) := by
      apply intervalIntegral.integral_mono_on (by linarith)
      · exact hf.intervalIntegrable
      · exact hcont.intervalIntegrable _ _
      · intro s _
        have h0 : 0 ≤ (1 + |s|) ^ (a - 1) := Real.rpow_nonneg (by positivity) _
        calc phiR M s * (1 + |s|) ^ (a - 1) ≤ 1 * (1 + |s|) ^ (a - 1) :=
              mul_le_mul_of_nonneg_right (phiR_le_one' hM0 s) h0
          _ = (1 + |s|) ^ (a - 1) := one_mul _
    rw [integral_one_add_abs_rpow ha (by linarith : (0 : ℝ) ≤ 2 * M)] at h1
    have h2 : (1 + 2 * M) ^ a ≤ 3 * M ^ a := by
      calc (1 + 2 * M) ^ a ≤ (3 * M) ^ a := Real.rpow_le_rpow (by positivity) (by linarith) ha.le
        _ = 3 ^ a * M ^ a := Real.mul_rpow (by norm_num) hM0.le
        _ ≤ 3 * M ^ a := by
            apply mul_le_mul_of_nonneg_right _ hMa0
            calc (3 : ℝ) ^ a ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha'
              _ = 3 := Real.rpow_one 3
    have h3 : ((1 + 2 * M) ^ a - 1) / a ≤ (3 * M ^ a) / a := by
      rw [div_le_div_iff_of_pos_right ha]
      linarith
    calc ∫ s in (-(2 * M))..(2 * M), phiR M s * (1 + |s|) ^ (a - 1)
        ≤ 2 * (((1 + 2 * M) ^ a - 1) / a) := h1
      _ ≤ 2 * ((3 * M ^ a) / a) := by linarith
      _ = 6 / a * M ^ a := by ring
  have h4 := integral_split_le (L := 2 * M) (by linarith) hf hc _ hg hg0 htp
    (integral_tail_bound hK0)
  have h8 : 8 * Real.exp 16 ≤ 8 * Real.exp 16 / a * M ^ a := by
    have h5 : 1 ≤ M ^ a / a := by
      rw [le_div_iff₀ ha]
      linarith
    calc 8 * Real.exp 16 = 8 * Real.exp 16 * 1 := (mul_one _).symm
      _ ≤ 8 * Real.exp 16 * (M ^ a / a) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 8 * Real.exp 16 / a * M ^ a := by ring
  calc ∫ s : ℝ, phiR M s * (1 + |s|) ^ (a - 1) ≤ 6 / a * M ^ a + 8 * K := h4
    _ ≤ 6 / a * M ^ a + 8 * Real.exp 16 / a * M ^ a := by linarith
    _ = (6 + 8 * Real.exp 16) / a * M ^ a := by ring

end

end KernelAux

end GouLegendre
