import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Main
import Mathlib

/- WeightedMellinPrefix. Adapted from the public goldbach-proofs AlpogeWangPrimeBoxGrhSingleMellinMainTerm proof. -/
section
namespace HalfGapWeightedMellin

open scoped BigOperators Topology Interval
open Complex Real Set Filter MeasureTheory ArithmeticFunction DirichletCharacter
open GoldbachDensityProgression GoldbachDensity

noncomputable def phase (t y : ℝ) : ℂ :=
  Complex.exp (((-t * Real.log y : ℝ) : ℂ) * Complex.I)

private theorem norm_phase (t y : ℝ) : ‖phase t y‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

private theorem phase_eq_cpow (t : ℝ) {y : ℝ} (hy : 0 < y) :
    phase t y = (y : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  have hne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hy.le]
  unfold phase
  congr 1
  push_cast
  ring

private noncomputable def mainPhasePrimitive (t x : ℝ) : ℂ :=
  ((x : ℂ) ^ ((1 : ℂ) - (t : ℂ) * Complex.I)) / ((1 : ℂ) - (t : ℂ) * Complex.I)

private theorem mainPhasePrimitive_sub_eq_integral (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    mainPhasePrimitive t b - mainPhasePrimitive t a = ∫ y : ℝ in a..b, phase t y := by
  have hr : (-1 : ℝ) < (-(t : ℂ) * Complex.I).re := by simp
  have hcp := integral_cpow (a := a) (b := b) (r := -(t : ℂ) * Complex.I) (Or.inl hr)
  have hcongr :
      (∫ y : ℝ in a..b, phase t y) = ∫ y : ℝ in a..b, (y : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    exact phase_eq_cpow t (ha.trans_le hy.1)
  rw [hcongr, hcp]
  have hexp : -(t : ℂ) * Complex.I + 1 = (1 : ℂ) - (t : ℂ) * Complex.I := by ring
  rw [hexp, sub_div]
  rfl

private theorem unitPerronKernel_sub_mainPhasePrimitive_le {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖unitPerronKernel x ((1 : ℂ) - (t : ℂ) * Complex.I) - mainPhasePrimitive t x‖ ≤ 1 := by
  let s : ℂ := (1 : ℂ) - (t : ℂ) * Complex.I
  have hsre : s.re = 1 := by simp [s]
  have hcp := integral_cpow (a := x) (b := x + 1) (r := s) (Or.inl (by rw [hsre]; norm_num))
  have huk : unitPerronKernel x s = ∫ y : ℝ in x..(x + 1), (y : ℂ) ^ s / s := by
    rw [intervalIntegral.integral_div, hcp]
    unfold unitPerronKernel
    rw [div_div, mul_comm s (s + 1)]
  have hconst : mainPhasePrimitive t x = ∫ _y : ℝ in x..(x + 1), (x : ℂ) ^ s / s := by
    simp [mainPhasePrimitive, s]
  have hint1 : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ s / s) volume x (x + 1) := by
    have heq : Set.EqOn (fun y : ℝ => (y : ℂ) ^ s / s)
        (fun y : ℝ => Complex.exp ((Real.log y : ℂ) * s) / s) (Set.uIcc x (x + 1)) := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      have hypos : 0 < y := hx.trans_le hy.1
      dsimp only
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hypos.ne'),
        ← Complex.ofReal_log hypos.le]
    have hcont : ContinuousOn (fun y : ℝ => Complex.exp ((Real.log y : ℂ) * s) / s)
        (Set.uIcc x (x + 1)) := by
      have hlog : ContinuousOn Real.log (Set.uIcc x (x + 1)) :=
        Real.continuousOn_log.mono fun y hy => by
          rw [Set.uIcc_of_le (by linarith)] at hy
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          linarith [hy.1]
      exact (Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn hlog).mul continuousOn_const)).div_const s
    exact (hcont.congr heq).intervalIntegrable
  have hint2 : IntervalIntegrable (fun _y : ℝ => (x : ℂ) ^ s / s) volume x (x + 1) :=
    intervalIntegrable_const
  have hdiff :
      unitPerronKernel x s - mainPhasePrimitive t x =
        ∫ y : ℝ in x..(x + 1), ((y : ℂ) ^ s / s - (x : ℂ) ^ s / s) := by
    rw [huk, hconst, ← intervalIntegral.integral_sub hint1 hint2]
  rw [show unitPerronKernel x ((1 : ℂ) - (t : ℂ) * Complex.I) = unitPerronKernel x s from rfl, hdiff]
  calc
    ‖∫ y : ℝ in x..(x + 1), ((y : ℂ) ^ s / s - (x : ℂ) ^ s / s)‖
        ≤ 1 * |(x + 1) - x| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      have hsub : (y : ℂ) ^ s / s - (x : ℂ) ^ s / s = ∫ w : ℝ in x..y, phase t w :=
        mainPhasePrimitive_sub_eq_integral t hx hy.1.le
      rw [hsub]
      calc
        ‖∫ w : ℝ in x..y, phase t w‖ ≤ 1 * |y - x| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro w _
          rw [norm_phase]
        _ = y - x := by rw [one_mul, abs_of_pos (sub_pos.mpr hy.1)]
        _ ≤ 1 := by linarith [hy.2]
    _ = 1 := by norm_num

private theorem changeLevel_phase_twisted_sum_sub_le {d q : ℕ} (hd : d ∣ q) (hq : 0 < q)
    (ψ : DirichletCharacter ℂ d) (t : ℝ) (M : ℕ) (hM : 0 < M) :
    ‖(∑ n ∈ Finset.range (M + 1),
        (DirichletCharacter.changeLevel hd ψ) (n : ZMod q) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) -
      (∑ n ∈ Finset.range (M + 1),
        ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ))‖ ≤
      (Real.log (q : ℝ) / Real.log 2) * Real.log (M : ℝ) := by
  classical
  let χ := DirichletCharacter.changeLevel hd ψ
  let δ (n : ℕ) : ℂ :=
    χ (n : ZMod q) * (vonMangoldt n : ℂ) * phase t (n : ℝ) -
      ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)
  have hterm (n : ℕ) : ‖δ n‖ ≤ if ¬ n.Coprime q then vonMangoldt n else 0 := by
    by_cases hn : n.Coprime q
    · have hi : IsCoprime (n : ℤ) (q : ℤ) := hn.cast
      have heq : χ (n : ZMod q) = ψ (n : ZMod d) := by
        simpa [χ] using ψ.changeLevel_eq_cast_of_dvd' hd hi
      simp [δ, heq, hn]
    · have hz : χ (n : ZMod q) = 0 :=
        MulChar.map_nonunit χ (fun hu => hn ((ZMod.isUnit_iff_coprime n q).mp hu))
      simp only [δ, hz, zero_mul, zero_sub, norm_neg, norm_mul, norm_phase, mul_one,
        Complex.norm_of_nonneg (vonMangoldt_nonneg (n := n)), ite_eq_left hn]
      exact mul_le_of_le_one_left vonMangoldt_nonneg (ψ.norm_le_one _)
  calc
    _ = ‖∑ n ∈ Finset.range (M + 1), δ n‖ := by rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ n ∈ Finset.range (M + 1), ‖δ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range (M + 1), (if ¬ n.Coprime q then vonMangoldt n else 0) :=
      Finset.sum_le_sum fun n _ => hterm n
    _ = ∑ n ∈ (Finset.range (M + 1)).filter (fun n => ¬ n.Coprime q), vonMangoldt n := by
      rw [Finset.sum_filter]
    _ ≤ (Real.log (q : ℝ) / Real.log 2) * Real.log (M : ℝ) :=
      sum_vonMangoldt_not_coprime_le_logs q M hq hM

private noncomputable def shiftedTriangularTwist {d : ℕ}
    (ψ : DirichletCharacter ℂ d) (t : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1),
    ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ) * ((N : ℂ) - n)

private theorem shiftedTriangularTwist_unit_difference {d : ℕ}
    (ψ : DirichletCharacter ℂ d) (t : ℝ) (N : ℕ) :
    shiftedTriangularTwist ψ t (N + 1) - shiftedTriangularTwist ψ t N =
      ∑ n ∈ Finset.range (N + 1),
        ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ) := by
  unfold shiftedTriangularTwist
  rw [Finset.sum_range_succ]
  simp only [sub_self, mul_zero, add_zero, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  push_cast
  ring

private theorem one_div_cpow_neg_mul {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) * ((1 / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ (s + 1) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h1x : ((1 / x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (one_div_pos.mpr hx).ne'
  have hlog : Complex.log ((1 / x : ℝ) : ℂ) = -Complex.log (x : ℂ) := by
    rw [← Complex.ofReal_log (one_div_pos.mpr hx).le, ← Complex.ofReal_log hx.le,
      one_div, Real.log_inv, Complex.ofReal_neg]
  have hpow : ((1 / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero h1x, Complex.cpow_def_of_ne_zero hx0, hlog]
    congr 1
    ring
  rw [hpow, Complex.cpow_add _ _ hx0, Complex.cpow_one, mul_comm]

private theorem inv_line_norm_bound (τ : ℝ) :
    1 + τ ^ 2 ≤ ‖(2 : ℂ) + (τ : ℂ) * Complex.I‖ * ‖((2 : ℂ) + (τ : ℂ) * Complex.I) + 1‖ := by
  let s : ℂ := (2 : ℂ) + (τ : ℂ) * Complex.I
  have h1 : ‖s‖ ^ 2 = 2 * 2 + τ * τ := by
    simpa [s, Complex.normSq_apply] using Complex.sq_norm s
  have h2 : ‖s + 1‖ ^ 2 = (2 + 1) * (2 + 1) + τ * τ := by
    simpa [s, Complex.normSq_apply] using Complex.sq_norm (s + 1)
  have hn : ‖s‖ ≤ ‖s + 1‖ := by nlinarith [norm_nonneg (s + 1)]
  nlinarith [mul_le_mul_of_nonneg_left hn (norm_nonneg s)]

private theorem shifted_perron_term_integrable {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun τ : ℝ =>
      negLogL ψ (verticalPoint 2 (τ + t)) *
        ((x : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
          (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)))) := by
  have hcont : Continuous (fun τ : ℝ =>
      negLogL ψ (verticalPoint 2 (τ + t)) *
        ((x : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
          (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)))) := by
    have h1 : Continuous (fun τ : ℝ => negLogL ψ (verticalPoint 2 (τ + t))) :=
      (negLogL_continuous_right ψ).comp (continuous_id.add continuous_const)
    have h2 : Continuous (fun τ : ℝ => (x : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hx.ne'))
    have h3 : Continuous (fun τ : ℝ =>
        ((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)) := by
      fun_prop
    have hne : ∀ τ : ℝ,
        ((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) ≠ 0 := by
      intro τ
      apply mul_ne_zero
      · intro h
        have := congrArg Complex.re h
        norm_num at this
      · intro h
        have := congrArg Complex.re h
        norm_num at this
    exact h1.mul (h2.div h3 hne)
  apply (integrable_inv_one_add_sq.const_mul (rightLineBound * x ^ (3 : ℝ))).mono'
    hcont.aestronglyMeasurable
  apply Eventually.of_forall
  intro τ
  have hre : (verticalPoint 2 (τ + t)).re = 2 := by simp [verticalPoint]
  have hL : ‖negLogL ψ (verticalPoint 2 (τ + t))‖ ≤ rightLineBound :=
    negLogL_bound_right ψ hre
  have hpow : ‖(x : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)‖ = x ^ (3 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    norm_num
  have hden : 1 + τ ^ 2 ≤ ‖(2 : ℂ) + (τ : ℂ) * Complex.I‖ * ‖((2 : ℂ) + (τ : ℂ) * Complex.I) + 1‖ :=
    inv_line_norm_bound τ
  rw [norm_mul, norm_div, norm_mul, hpow]
  have hinv :
      x ^ (3 : ℝ) / (‖(2 : ℂ) + (τ : ℂ) * Complex.I‖ * ‖((2 : ℂ) + (τ : ℂ) * Complex.I) + 1‖) ≤
        x ^ (3 : ℝ) * (1 + τ ^ 2)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (by positivity)
  calc
    ‖negLogL ψ (verticalPoint 2 (τ + t))‖ *
        (x ^ (3 : ℝ) / (‖(2 : ℂ) + (τ : ℂ) * Complex.I‖ * ‖((2 : ℂ) + (τ : ℂ) * Complex.I) + 1‖))
        ≤ rightLineBound * (x ^ (3 : ℝ) * (1 + τ ^ 2)⁻¹) :=
      mul_le_mul hL hinv (by positivity) rightLineBound_nonneg
    _ = rightLineBound * x ^ (3 : ℝ) * (1 + τ ^ 2)⁻¹ := by ring

private theorem shiftedTriangularTwist_eq_integral {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (t : ℝ) (N : ℕ) (hN : 0 < N) :
    shiftedTriangularTwist ψ t N =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ τ : ℝ,
          negLogL ψ (verticalPoint 2 (τ + t)) *
            (((N : ℝ) : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
              (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))) := by
  let a (n : ℕ) : ℂ := ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)
  have ha₀ : a 0 = 0 := by simp [a]
  have ha : LSeriesSummable a 2 := by
    have hbase := (LSeriesSummable_twist_vonMangoldt ψ (s := 2) (by norm_num)).norm
    apply Summable.of_norm
    refine hbase.congr fun n => ?_
    simp only [LSeries.norm_term_eq, Pi.mul_apply, a, norm_mul, norm_phase, mul_one]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hLs (τ : ℝ) :
      LSeries a ((2 : ℂ) + (τ : ℂ) * Complex.I) =
        negLogL ψ (verticalPoint 2 (τ + t)) := by
    have hterm (n : ℕ) :
        LSeries.term a ((2 : ℂ) + (τ : ℂ) * Complex.I) n =
          LSeries.term ((fun k : ℕ => ψ (k : ZMod d)) * (fun k : ℕ => (vonMangoldt k : ℂ)))
            (verticalPoint 2 (τ + t)) n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
        rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0]
        dsimp only [a, Pi.mul_apply, verticalPoint]
        rw [phase_eq_cpow t hn1, Complex.ofReal_natCast]
        have hexp : ((2 : ℝ) : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I =
            ((2 : ℂ) + (τ : ℂ) * Complex.I) + (t : ℂ) * Complex.I := by
          push_cast
          ring
        have hpow : (n : ℂ) ^ (((2 : ℝ) : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) =
            (n : ℂ) ^ ((2 : ℂ) + (τ : ℂ) * Complex.I) * (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
          rw [hexp, Complex.cpow_add _ _ hnc]
        rw [hpow,
          show -(t : ℂ) * Complex.I = -((t : ℂ) * Complex.I) by ring,
          Complex.cpow_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
    have hsum :
        LSeries a ((2 : ℂ) + (τ : ℂ) * Complex.I) =
          LSeries ((fun k : ℕ => ψ (k : ZMod d)) * (fun k : ℕ => (vonMangoldt k : ℂ)))
            (verticalPoint 2 (τ + t)) := by
      unfold LSeries
      exact tsum_congr hterm
    have hre : 1 < (verticalPoint 2 (τ + t)).re := by
      simp [verticalPoint]
    rw [hsum, LSeries_twist_vonMangoldt_eq ψ hre,
      ← deriv_LFunction_eq_deriv_LSeries ψ hre, ← LFunction_eq_LSeries ψ hre]
    rfl
  have hperron := smoothed_lseries_perron a ha₀ ha (one_div_pos.mpr hNpos)
  have htsum :
      (∑' n : ℕ, a n * perronWeight ((n : ℝ) * (1 / (N : ℝ)))) =
        ∑ n ∈ Finset.Icc 1 N, a n * (1 - (n : ℂ) / (N : ℂ)) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun n hn => ?_)]
    · apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hnp, hnf⟩ := Finset.mem_Icc.mp hn
      have hnℝ : 0 < (n : ℝ) := Nat.cast_pos.mpr hnp
      have hnx : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnf
      have hm : (n : ℝ) * (1 / (N : ℝ)) ∈ Set.Ioc (0 : ℝ) 1 := by
        rw [mul_one_div]
        exact ⟨div_pos hnℝ hNpos, (div_le_one hNpos).mpr hnx⟩
      rw [perronWeight, Set.indicator_of_mem hm]
      simp only [mul_one_div, Complex.ofReal_div, Complex.ofReal_natCast]
    · by_cases hz : n = 0
      · simp [hz, ha₀]
      · have hn' : N < n := by
          by_contra! h
          exact hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hz, h⟩)
        have hx : (N : ℝ) < (n : ℝ) := by exact_mod_cast hn'
        have hm : (n : ℝ) * (1 / (N : ℝ)) ∉ Set.Ioc (0 : ℝ) 1 := by
          intro h
          rw [mul_one_div] at h
          exact (not_le.mpr hx) ((div_le_one hNpos).mp h.2)
        rw [perronWeight, Set.indicator_of_notMem hm, mul_zero]
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have htri : shiftedTriangularTwist ψ t N =
      (N : ℂ) * mellinInv 2 (fun s => LSeries a s * (1 / (s * (s + 1)))) (1 / (N : ℝ)) := by
    rw [hperron, htsum, Finset.mul_sum]
    calc
      shiftedTriangularTwist ψ t N = ∑ n ∈ Finset.Icc 1 N, a n * ((N : ℂ) - n) := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (by omega)]
        simp [shiftedTriangularTwist, a]
      _ = ∑ n ∈ Finset.Icc 1 N, (N : ℂ) * (a n * (1 - (n : ℂ) / (N : ℂ))) := by
        apply Finset.sum_congr rfl
        intro n _
        field_simp [hNne]
  rw [htri]
  unfold mellinInv
  rw [mul_smul_comm]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro τ
  simp only [Complex.ofReal_ofNat, smul_eq_mul, hLs τ]
  have hcp := one_div_cpow_neg_mul hNpos ((2 : ℂ) + (τ : ℂ) * Complex.I)
  rw [Complex.ofReal_natCast]
  calc
    (N : ℂ) *
        (((1 / (N : ℝ) : ℝ) : ℂ) ^ (-((2 : ℂ) + (τ : ℂ) * Complex.I)) *
          (negLogL ψ (verticalPoint 2 (τ + t)) *
            (1 / (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)))))
        = negLogL ψ (verticalPoint 2 (τ + t)) *
            (((N : ℂ) * ((1 / (N : ℝ) : ℝ) : ℂ) ^ (-((2 : ℂ) + (τ : ℂ) * Complex.I))) /
              (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))) := by
      ring
    _ = negLogL ψ (verticalPoint 2 (τ + t)) *
          ((N : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
            (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))) := by
      rw [← Complex.ofReal_natCast, hcp, Complex.ofReal_natCast]

private theorem shifted_sharp_eq_right_integral {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (t : ℝ) (N : ℕ) (hN : 0 < N) :
    let F : ℂ → ℂ := fun s =>
      -logDeriv ψ.LFunction s * unitPerronKernel (N : ℝ) (s - (t : ℂ) * Complex.I)
    Integrable (fun y : ℝ => F ((2 : ℂ) + (y : ℂ) * Complex.I)) ∧
      (∑ n ∈ Finset.range (N + 1),
        ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) =
        (1 / (2 * Real.pi) : ℝ) • ∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * Complex.I) := by
  intro F
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1pos : (0 : ℝ) < ((N : ℝ) + 1) := by linarith
  have hi1 := shifted_perron_term_integrable ψ t hN1pos
  have hi0 := shifted_perron_term_integrable ψ t hNpos
  have hsubInt : Integrable (fun τ : ℝ => F ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I)) := by
    refine (hi1.sub hi0).congr (Eventually.of_forall fun τ => ?_)
    have hneg : -logDeriv ψ.LFunction ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) =
        negLogL ψ (verticalPoint 2 (τ + t)) := by
      simp [logDeriv_apply, negLogL, verticalPoint, neg_div]
    have hshift :
        ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) - (t : ℂ) * Complex.I =
          (2 : ℂ) + (τ : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp only [F]
    simp only [Pi.sub_apply]
    rw [hneg, hshift, unitPerronKernel]
    ring
  have hshiftInt : Integrable (fun y : ℝ => F ((2 : ℂ) + (y : ℂ) * Complex.I)) := by
    have hcomp := hsubInt.comp_sub_right t
    refine hcomp.congr (Eventually.of_forall fun y => ?_)
    simp
  refine ⟨hshiftInt, ?_⟩
  rw [← shiftedTriangularTwist_unit_difference ψ t N,
    shiftedTriangularTwist_eq_integral ψ t (N + 1) (by omega),
    shiftedTriangularTwist_eq_integral ψ t N hN, ← smul_sub]
  congr 1
  simp only [Nat.cast_add_one]
  rw [← integral_sub hi1 hi0]
  have heq :
      (∫ τ : ℝ,
        (negLogL ψ (verticalPoint 2 (τ + t)) *
            ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
              (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))) -
          negLogL ψ (verticalPoint 2 (τ + t)) *
            (((N : ℝ) : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
              (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))))) =
        ∫ τ : ℝ, F ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro τ
    have hneg : -logDeriv ψ.LFunction ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) =
        negLogL ψ (verticalPoint 2 (τ + t)) := by
      simp [logDeriv_apply, negLogL, verticalPoint, neg_div]
    have hshift :
        ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) - (t : ℂ) * Complex.I =
          (2 : ℂ) + (τ : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp only [F]
    rw [hneg, hshift, unitPerronKernel]
    ring
  rw [heq]
  exact integral_add_right_eq_self (fun y : ℝ => F ((2 : ℂ) + (y : ℂ) * Complex.I)) t

private theorem shifted_primitive_reciprocal_zero_sum {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (hprim : ψ.IsPrimitive) {t T : ℝ}
    (hT : 2 ≤ T) (htT : 2 * |t| ≤ T) (Z : Finset ℂ)
    (hGRH : ∀ z : ℂ, 0 < z.re → z.re < 1 → ψ.LFunction z = 0 → z.re = 1 / 2)
    (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T + 1 ∧ ψ.LFunction z = 0) :
    (∑ z ∈ Z, (analyticOrderNatAt ψ.LFunction z : ℝ) / ‖z - (t : ℂ) * Complex.I‖) ≤
      (120 / Real.log (23 / 22)) * (Real.log (4 * (d : ℝ) * (T + 2))) ^ 2 := by
  classical
  let A : ℝ := 10 / Real.log (23 / 22)
  have hA : 0 ≤ A := div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  let w (z : ℂ) : ℝ := analyticOrderNatAt ψ.LFunction z
  let level (z : ℂ) : ℕ := ⌊|z.im - t|⌋₊
  let J : ℕ := ⌊2 * T + 1⌋₊ + 1
  let shell (j : ℕ) := Z.filter (fun z => level z = j)
  let L : ℝ := Real.log (4 * (d : ℝ) * (T + 2))
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from d.pos_of_neZero)
  have hLhalf : 1 / 2 ≤ L := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show 2 ≤ 4 * (d : ℝ) * (T + 2) by nlinarith)
    dsimp only [L]
    linarith only [hh, Real.log_two_gt_d9]
  have hL : 0 ≤ L := by linarith
  have hjT {j : ℕ} (hj : j < J) : (j : ℝ) ≤ 2 * T + 1 := by
    have hj' : j ≤ ⌊2 * T + 1⌋₊ := Nat.le_of_lt_succ hj
    exact (Nat.cast_le.mpr hj').trans (Nat.floor_le (by linarith))
  have hmaps (z : ℂ) (hz : z ∈ Z) : level z ∈ Finset.range J := by
    have him : |z.im - t| ≤ 2 * T + 1 := by
      have h1 := (hZ z hz).2.2.1
      have h2 := abs_sub z.im t
      linarith
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono him))
  have hloc {j : ℕ} {z : ℂ} (hz : z ∈ shell j) :
      z ∈ Z ∧ (j : ℝ) ≤ |z.im - t| ∧ |z.im - t| < (j : ℝ) + 1 := by
    obtain ⟨hzZ, hj⟩ := Finset.mem_filter.mp hz
    rw [← hj]
    exact ⟨hzZ, Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have hcount (j : ℕ) (hj : j < J) : (∑ z ∈ shell j, w z) ≤ 2 * A * L := by
    have hw (S : Finset ℂ) (c : ℝ) (hc : |c| ≤ |t| + (j : ℝ))
        (hS : ∀ z ∈ S, z ∈ Z ∧ |z.im - c| ≤ 1) : (∑ z ∈ S, w z) ≤ A * L := by
      have hlog : Real.log ((d : ℝ) * (2 + |c|)) ≤ L := by
        apply Real.log_le_log (by positivity)
        have hstep : 2 + |c| ≤ 4 * (T + 2) := by linarith [hjT hj]
        calc
          (d : ℝ) * (2 + |c|) ≤ (d : ℝ) * (4 * (T + 2)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = 4 * (d : ℝ) * (T + 2) := by ring
      have hc' := primitive_character_window_count ψ hprim c S hGRH (fun z hz =>
        let v := hZ z (hS z hz).1
        ⟨v.1, v.2.1, v.2.2.2, (hS z hz).2⟩)
      exact hc'.trans (mul_le_mul_of_nonneg_left hlog hA)
    have hj0 : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
    have hp : (∑ z ∈ (shell j).filter (fun z => 0 ≤ z.im - t), w z) ≤ A * L := by
      apply hw _ (t + (j : ℝ))
      · calc
          |t + (j : ℝ)| ≤ |t| + |(j : ℝ)| := abs_add_le _ _
          _ = |t| + (j : ℝ) := by rw [hj0]
      · intro z hz
        obtain ⟨hs, him⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzZ, hlo, hhi⟩ := hloc hs
        rw [abs_of_nonneg him] at hlo hhi
        exact ⟨hzZ, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hn : (∑ z ∈ (shell j).filter (fun z => ¬ 0 ≤ z.im - t), w z) ≤ A * L := by
      apply hw _ (t - (j : ℝ))
      · calc
          |t - (j : ℝ)| ≤ |t| + |(j : ℝ)| := abs_sub _ _
          _ = |t| + (j : ℝ) := by rw [hj0]
      · intro z hz
        obtain ⟨hs, him⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzZ, hlo, hhi⟩ := hloc hs
        rw [abs_of_neg (lt_of_not_ge him)] at hlo hhi
        exact ⟨hzZ, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    rw [← Finset.sum_filter_add_sum_filter_not (shell j) (fun z => 0 ≤ z.im - t) w]
    linarith only [hp, hn]
  have hbin (j : ℕ) (hj : j < J) :
      (∑ z ∈ shell j, w z / ‖z - (t : ℂ) * Complex.I‖) ≤
        (4 * A * L) * ((j : ℝ) + 1)⁻¹ := by
    have hjpos : 0 < (j : ℝ) + 1 := by positivity
    have hi (z : ℂ) (hz : z ∈ shell j) :
        ‖z - (t : ℂ) * Complex.I‖⁻¹ ≤ 2 / ((j : ℝ) + 1) := by
      obtain ⟨hzZ, hlo, _⟩ := hloc hz
      obtain ⟨hz0, hz1, _, hroot⟩ := hZ z hzZ
      have hre := Complex.abs_re_le_norm (z - (t : ℂ) * Complex.I)
      have hre' : (z - (t : ℂ) * Complex.I).re = 1 / 2 := by
        simp [hGRH z hz0 hz1 hroot]
      rw [hre'] at hre
      norm_num at hre
      have him := Complex.abs_im_le_norm (z - (t : ℂ) * Complex.I)
      have him' : (z - (t : ℂ) * Complex.I).im = z.im - t := by simp
      rw [him'] at him
      have hnorm : 0 < ‖z - (t : ℂ) * Complex.I‖ := by linarith
      rw [← one_div, div_le_div_iff₀ hnorm hjpos]
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · norm_num
        linarith
      · have hj1 : 1 ≤ (j : ℝ) := by exact_mod_cast hj'
        linarith only [hj1, hlo, him]
    calc
      ∑ z ∈ shell j, w z / ‖z - (t : ℂ) * Complex.I‖
          ≤ ∑ z ∈ shell j, w z * (2 / ((j : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro z hz
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (hi z hz) (Nat.cast_nonneg _)
      _ = (∑ z ∈ shell j, w z) * (2 / ((j : ℝ) + 1)) := (Finset.sum_mul ..).symm
      _ ≤ (2 * A * L) * (2 / ((j : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (hcount j hj) (by positivity)
      _ = (4 * A * L) * ((j : ℝ) + 1)⁻¹ := by ring
  have hJ : (J : ℝ) ≤ 4 * (d : ℝ) * (T + 2) := by
    have hf := Nat.floor_le (show 0 ≤ 2 * T + 1 by linarith)
    dsimp only [J]
    rw [Nat.cast_add_one]
    nlinarith
  have hharm : (harmonic J : ℝ) ≤ 3 * L := by
    have hJpos : (0 : ℝ) < J := by dsimp [J]; positivity
    have hlJ : Real.log (J : ℝ) ≤ L := Real.log_le_log hJpos hJ
    linarith only [harmonic_le_one_add_log J, hlJ, hLhalf]
  calc
    ∑ z ∈ Z, w z / ‖z - (t : ℂ) * Complex.I‖
        = ∑ j ∈ Finset.range J, ∑ z ∈ shell j, w z / ‖z - (t : ℂ) * Complex.I‖ :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun z => w z / ‖z - (t : ℂ) * Complex.I‖)).symm
    _ ≤ ∑ j ∈ Finset.range J, (4 * A * L) * ((j : ℝ) + 1)⁻¹ :=
      Finset.sum_le_sum fun j hj => hbin j (Finset.mem_range.mp hj)
    _ = (4 * A * L) * (harmonic J : ℝ) := by
      rw [← Finset.mul_sum]
      simp [harmonic]
    _ ≤ (4 * A * L) * (3 * L) := mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = (120 / Real.log (23 / 22)) * L ^ 2 := by dsimp only [A]; ring

private theorem shifted_unitPerronKernel_zero_sum {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (hprim : ψ.IsPrimitive) {x t T : ℝ}
    (hx : 0 < x) (hT : 2 ≤ T) (htT : 2 * |t| ≤ T) (Z : Finset ℂ)
    (hGRH : ∀ z : ℂ, 0 < z.re → z.re < 1 → ψ.LFunction z = 0 → z.re = 1 / 2)
    (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T + 1 ∧ ψ.LFunction z = 0) :
    ‖∑ z ∈ Z, (analyticOrderNatAt ψ.LFunction z : ℂ) *
        unitPerronKernel x (z - (t : ℂ) * Complex.I)‖ ≤
      Real.sqrt (x + 1) * ((120 / Real.log (23 / 22)) * (Real.log (4 * (d : ℝ) * (T + 2))) ^ 2) := by
  have H := shifted_primitive_reciprocal_zero_sum ψ hprim hT htT Z hGRH hZ
  calc
    _ ≤ ∑ z ∈ Z, ‖(analyticOrderNatAt ψ.LFunction z : ℂ) *
          unitPerronKernel x (z - (t : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ ≤ ∑ z ∈ Z, Real.sqrt (x + 1) *
          ((analyticOrderNatAt ψ.LFunction z : ℝ) / ‖z - (t : ℂ) * Complex.I‖) := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨h₀, h₁, _, hL⟩ := hZ z hz
      have hre : (z - (t : ℂ) * Complex.I).re = 1 / 2 := by
        simp [hGRH z h₀ h₁ hL]
      have h := unitPerronKernel_norm (s := z - (t : ℂ) * Complex.I) hx (by rw [hre]; norm_num)
      rw [hre, ← Real.sqrt_eq_rpow] at h
      rw [norm_mul, Complex.norm_natCast]
      calc
        (analyticOrderNatAt ψ.LFunction z : ℝ) *
            ‖unitPerronKernel x (z - (t : ℂ) * Complex.I)‖
            ≤ (analyticOrderNatAt ψ.LFunction z : ℝ) *
              (Real.sqrt (x + 1) / ‖z - (t : ℂ) * Complex.I‖) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ = Real.sqrt (x + 1) *
              ((analyticOrderNatAt ψ.LFunction z : ℝ) / ‖z - (t : ℂ) * Complex.I‖) := by
          ring
    _ = Real.sqrt (x + 1) *
          ∑ z ∈ Z, (analyticOrderNatAt ψ.LFunction z : ℝ) / ‖z - (t : ℂ) * Complex.I‖ :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg _)

private theorem inv_sq_integral_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ z : ℝ in Set.Ioi a, ((z ^ 2)⁻¹ : ℝ)) = a⁻¹ := by
  have heq : ∀ z ∈ Set.Ioi a, ((z ^ 2)⁻¹ : ℝ) = z ^ (-2 : ℝ) := by
    intro z hz
    have hz0 : 0 < z := ha.trans hz
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hz0.le, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha]
  norm_num
  rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_one]

private theorem inv_sq_integrable_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) (Set.Ioi a) := by
  have heq : ∀ z ∈ Set.Ioi a, ((z ^ 2)⁻¹ : ℝ) = z ^ (-2 : ℝ) := by
    intro z hz
    have hz0 : 0 < z := ha.trans hz
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hz0.le, Real.rpow_natCast]
  exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha).congr_fun
    (fun z hz => (heq z hz).symm) measurableSet_Ioi

private theorem right_tail_bound {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) {N : ℕ} (hN : 1 ≤ N) {t u v T : ℝ}
    (hT : 2 ≤ T) (hu : u ≤ t - T / 2) (hv : t + T / 2 ≤ v)
    (hNT : ((N : ℝ) + 1) ^ 3 ≤ T)
    (hInt : Integrable (fun y : ℝ =>
      -logDeriv ψ.LFunction ((2 : ℂ) + (y : ℂ) * Complex.I) *
        unitPerronKernel (N : ℝ) (((2 : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ) * Complex.I))) :
    let F : ℂ → ℂ := fun s =>
      -logDeriv ψ.LFunction s * unitPerronKernel (N : ℝ) (s - (t : ℂ) * Complex.I)
    ‖(∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ in u..v, F ((2 : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      8 * rightLineBound := by
  intro F
  let g (y : ℝ) : ℂ := F ((2 : ℂ) + (y : ℂ) * Complex.I)
  have huv : u ≤ v := by linarith
  have hsplit : (∫ y : ℝ, g y) - (∫ y : ℝ in u..v, g y) = ∫ y : ℝ in (Set.Ioc u v)ᶜ, g y := by
    rw [intervalIntegral.integral_of_le huv, ← integral_add_compl measurableSet_Ioc hInt]
    ring
  have hcompl : (Set.Ioc u v)ᶜ = Set.Iic u ∪ Set.Ioi v := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro h
      by_cases hy : y ≤ u
      · exact Or.inl hy
      · exact Or.inr (lt_of_not_ge (fun hv' => h ⟨lt_of_not_ge hy, hv'⟩))
    · rintro (hy | hy) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Set.Iic u) (Set.Ioi v) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    simp only [Set.mem_Iic, Set.mem_Ioi] at hy1 hy2
    linarith
  have hM : 0 ≤ rightLineBound * (2 * ((N : ℝ) + 1) ^ 3) := by
    have := rightLineBound_nonneg
    positivity
  have hpw (y : ℝ) (hy : y ≠ t) :
      ‖g y‖ ≤ (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (((y - t) ^ 2)⁻¹ : ℝ) := by
    have hre : ((2 : ℂ) + (y : ℂ) * Complex.I).re = 2 := by simp
    have hneg : -logDeriv ψ.LFunction ((2 : ℂ) + (y : ℂ) * Complex.I) =
        negLogL ψ ((2 : ℂ) + (y : ℂ) * Complex.I) := by
      simp [logDeriv_apply, negLogL, neg_div]
    have hL : ‖-logDeriv ψ.LFunction ((2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ rightLineBound := by
      rw [hneg]
      exact negLogL_bound_right ψ hre
    let s : ℂ := ((2 : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ) * Complex.I
    have hsre : s.re = 2 := by simp [s]
    have hsim : s.im = y - t := by simp [s]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have hnum : ‖(((N : ℝ) + 1 : ℝ) : ℂ) ^ (s + 1) - ((N : ℝ) : ℂ) ^ (s + 1)‖ ≤
        2 * ((N : ℝ) + 1) ^ 3 := by
      have h1 : ‖(((N : ℝ) + 1 : ℝ) : ℂ) ^ (s + 1)‖ = ((N : ℝ) + 1) ^ (3 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hN1pos]
        simp [hsre]
        norm_num
      have h2 : ‖((N : ℝ) : ℂ) ^ (s + 1)‖ = (N : ℝ) ^ (3 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
        simp [hsre]
        norm_num
      have hle' : (N : ℝ) ^ (3 : ℕ) ≤ ((N : ℝ) + 1) ^ (3 : ℕ) :=
        pow_le_pow_left₀ hNpos.le (by linarith) 3
      calc
        ‖(((N : ℝ) + 1 : ℝ) : ℂ) ^ (s + 1) - ((N : ℝ) : ℂ) ^ (s + 1)‖
            ≤ ‖(((N : ℝ) + 1 : ℝ) : ℂ) ^ (s + 1)‖ + ‖((N : ℝ) : ℂ) ^ (s + 1)‖ :=
          norm_sub_le _ _
        _ = ((N : ℝ) + 1) ^ (3 : ℕ) + (N : ℝ) ^ (3 : ℕ) := by
          rw [h1, h2]
          norm_cast
        _ ≤ 2 * ((N : ℝ) + 1) ^ 3 := by linarith
    have hden : (y - t) ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
      have h1 : |y - t| ≤ ‖s‖ := by simpa [hsim] using Complex.abs_im_le_norm s
      have h2 : |y - t| ≤ ‖s + 1‖ := by
        have him1 : (s + 1).im = y - t := by simp [hsim]
        simpa [him1] using Complex.abs_im_le_norm (s + 1)
      have hsq : |y - t| * |y - t| = (y - t) ^ 2 := by rw [← sq, sq_abs]
      calc
        (y - t) ^ 2 = |y - t| * |y - t| := hsq.symm
        _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    have hyt : 0 < (y - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
    have hker : ‖unitPerronKernel (N : ℝ) s‖ ≤ (2 * ((N : ℝ) + 1) ^ 3) * ((y - t) ^ 2)⁻¹ := by
      rw [unitPerronKernel, norm_div, norm_mul, div_eq_mul_inv]
      exact mul_le_mul hnum (inv_anti₀ hyt hden) (by positivity) (by positivity)
    dsimp only [g, F]
    rw [norm_mul]
    calc
      ‖-logDeriv ψ.LFunction ((2 : ℂ) + (y : ℂ) * Complex.I)‖ * ‖unitPerronKernel (N : ℝ) s‖
          ≤ rightLineBound * ((2 * ((N : ℝ) + 1) ^ 3) * ((y - t) ^ 2)⁻¹) :=
        mul_le_mul hL hker (norm_nonneg _) rightLineBound_nonneg
      _ = (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (((y - t) ^ 2)⁻¹ : ℝ) := by ring
  have hshift_Ioi :
      (∫ y : ℝ in Set.Ioi v, (((y - t) ^ 2)⁻¹ : ℝ)) = (v - t)⁻¹ := by
    have hvpos : 0 < v - t := by linarith
    rw [← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ t]
    have hfun : (fun z : ℝ => (Set.Ioi v).indicator (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) (z + t)) =
        (Set.Ioi (v - t)).indicator (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) := by
      funext z
      by_cases hz : z ∈ Set.Ioi (v - t)
      · have hz' : z + t ∈ Set.Ioi v := by simp only [Set.mem_Ioi] at hz ⊢; linarith
        simp [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
      · have hz' : z + t ∉ Set.Ioi v := by simp only [Set.mem_Ioi] at hz ⊢; linarith
        simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
    rw [hfun, integral_indicator measurableSet_Ioi, inv_sq_integral_Ioi hvpos]
  have hInt_Ioi : IntegrableOn (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) (Set.Ioi v) := by
    have hvpos : 0 < v - t := by linarith
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have hbase := (integrable_indicator_iff measurableSet_Ioi).mpr (inv_sq_integrable_Ioi hvpos)
    have hcomp := hbase.comp_sub_right t
    refine hcomp.congr (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Set.Ioi v
    · have hy' : y - t ∈ Set.Ioi (v - t) := by simp only [Set.mem_Ioi] at hy ⊢; linarith
      simp [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    · have hy' : y - t ∉ Set.Ioi (v - t) := by simp only [Set.mem_Ioi] at hy ⊢; linarith
      simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  have hshift_Iic :
      (∫ y : ℝ in Set.Iic u, (((y - t) ^ 2)⁻¹ : ℝ)) = (t - u)⁻¹ := by
    have hupos : 0 < t - u := by linarith
    rw [← integral_indicator measurableSet_Iic, ← integral_add_right_eq_self _ t,
      ← integral_neg_eq_self]
    have hfun : (fun z : ℝ =>
        (Set.Iic u).indicator (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) (-z + t)) =
        (Set.Ici (t - u)).indicator (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) := by
      funext z
      by_cases hz : z ∈ Set.Ici (t - u)
      · have hz' : -z + t ∈ Set.Iic u := by simp only [Set.mem_Ici, Set.mem_Iic] at hz ⊢; linarith
        simp [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
      · have hz' : -z + t ∉ Set.Iic u := by simp only [Set.mem_Ici, Set.mem_Iic] at hz ⊢; linarith
        simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
    rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      inv_sq_integral_Ioi hupos]
  have hInt_Iic : IntegrableOn (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) (Set.Iic u) := by
    have hupos : 0 < t - u := by linarith
    rw [← integrable_indicator_iff measurableSet_Iic]
    have hbase0 : IntegrableOn (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) (Set.Ici (t - u)) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr (inv_sq_integrable_Ioi hupos)
    have hbase := (integrable_indicator_iff measurableSet_Ici).mpr hbase0
    have hcomp := (hbase.comp_neg).comp_sub_right t
    refine hcomp.congr (Eventually.of_forall fun y => ?_)
    have hneg : -(y - t) = t - y := by ring
    change (Set.Ici (t - u)).indicator (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) (-(y - t)) =
      (Set.Iic u).indicator (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) y
    rw [hneg]
    by_cases hy : y ∈ Set.Iic u
    · have hy' : t - y ∈ Set.Ici (t - u) := by simp only [Set.mem_Iic, Set.mem_Ici] at hy ⊢; linarith
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
      ring
    · have hy' : t - y ∉ Set.Ici (t - u) := by simp only [Set.mem_Iic, Set.mem_Ici] at hy ⊢; linarith
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  have hIoi_le :
      ‖∫ y : ℝ in Set.Ioi v, g y‖ ≤
        (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := by
    calc
      ‖∫ y : ℝ in Set.Ioi v, g y‖
          ≤ ∫ y : ℝ in Set.Ioi v, (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (((y - t) ^ 2)⁻¹ : ℝ) := by
        apply norm_integral_le_of_norm_le (hInt_Ioi.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact hpw y (by simp only [Set.mem_Ioi] at hy; linarith)
      _ = (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (v - t)⁻¹ := by
        rw [integral_const_mul, hshift_Ioi]
      _ ≤ (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := by
        apply mul_le_mul_of_nonneg_left _ hM
        rw [show (2 : ℝ) / T = (T / 2)⁻¹ by field_simp]
        exact inv_anti₀ (by linarith) (by linarith)
  have hIic_le :
      ‖∫ y : ℝ in Set.Iic u, g y‖ ≤
        (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := by
    calc
      ‖∫ y : ℝ in Set.Iic u, g y‖
          ≤ ∫ y : ℝ in Set.Iic u, (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (((y - t) ^ 2)⁻¹ : ℝ) := by
        apply norm_integral_le_of_norm_le (hInt_Iic.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
        exact hpw y (by simp only [Set.mem_Iic] at hy; linarith)
      _ = (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (t - u)⁻¹ := by
        rw [integral_const_mul, hshift_Iic]
      _ ≤ (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := by
        apply mul_le_mul_of_nonneg_left _ hM
        rw [show (2 : ℝ) / T = (T / 2)⁻¹ by field_simp]
        exact inv_anti₀ (by linarith) (by linarith)
  change ‖(∫ y : ℝ, g y) - (∫ y : ℝ in u..v, g y)‖ ≤ 8 * rightLineBound
  rw [hsplit, hcompl, setIntegral_union hdisj measurableSet_Ioi hInt.integrableOn hInt.integrableOn]
  have hratio : ((N : ℝ) + 1) ^ 3 / T ≤ 1 := (div_le_one (by linarith)).2 hNT
  calc
    ‖(∫ y : ℝ in Set.Iic u, g y) + (∫ y : ℝ in Set.Ioi v, g y)‖
        ≤ ‖∫ y : ℝ in Set.Iic u, g y‖ + ‖∫ y : ℝ in Set.Ioi v, g y‖ := norm_add_le _ _
    _ ≤ (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) +
          (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := add_le_add hIic_le hIoi_le
    _ = 8 * rightLineBound * (((N : ℝ) + 1) ^ 3 / T) := by ring
    _ ≤ 8 * rightLineBound * 1 :=
      mul_le_mul_of_nonneg_left hratio (by linarith [rightLineBound_nonneg])
    _ = 8 * rightLineBound := by ring

private noncomputable def primTwistedConst : ℝ :=
  120 / Real.log (23 / 22) + 10 * contourLogDerivBound +
    8 * contourLogDerivBound * (8 + 3 * (10 / Real.log (23 / 22))) +
    32 * rightLineBound + 12

private theorem primTwistedConst_pos : 0 < primTwistedConst := by
  unfold primTwistedConst
  have h1 : 0 < Real.log (23 / 22) := Real.log_pos (by norm_num)
  have h2 : 0 < contourLogDerivBound := contourLogDerivBound_pos
  have h3 : 0 ≤ rightLineBound := rightLineBound_nonneg
  positivity

private theorem shifted_left_edge_bound {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) {N : ℕ} (hN : 1 ≤ N) {t T u v : ℝ}
    (hT : 2 ≤ T) (htT : 2 * |t| ≤ T)
    (hu : u ∈ Set.Icc (-T - 1) (-T)) (hv : v ∈ Set.Icc T (T + 1))
    (hleft_ld : ∀ s : ℂ, s.re = 1 / 4 → s.im ∈ Set.Icc u v →
      ‖logDeriv ψ.LFunction s‖ ≤ contourLogDerivBound * Real.log ((d : ℝ) * (2 + (T + 1)))) :
    let F : ℂ → ℂ := fun s =>
      -logDeriv ψ.LFunction s * unitPerronKernel (N : ℝ) (s - (t : ℂ) * Complex.I)
    let L : ℝ := Real.log (4 * (d : ℝ) * (T + 2))
    ‖∫ y : ℝ in u..v, F (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (10 * contourLogDerivBound) * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
  intro F L
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d from d.pos_of_neZero)
  have hL : 0 ≤ L := Real.log_nonneg (by nlinarith)
  have h1t := abs_le.mp (show |t| ≤ T / 2 by linarith)
  have hut : u - t ≤ 0 := by linarith [hu.2, h1t.1]
  have hvt : 0 ≤ v - t := by linarith [hv.1, h1t.2]
  have hY0_le : Real.log ((d : ℝ) * (2 + (T + 1))) ≤ L := by
    apply Real.log_le_log (by positivity)
    have hstep : 2 + (T + 1) ≤ 4 * (T + 2) := by linarith
    calc
      (d : ℝ) * (2 + (T + 1)) ≤ (d : ℝ) * (4 * (T + 2)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 4 * (d : ℝ) * (T + 2) := by ring
  have hrootq : ((N : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsub_eq :
      (∫ y : ℝ in u..v, F (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ τ : ℝ in (u - t)..(v - t),
          (-logDeriv ψ.LFunction (((1 / 4 : ℂ) + (τ : ℂ) * Complex.I) + (t : ℂ) * Complex.I)) *
            unitPerronKernel (N : ℝ) ((1 / 4 : ℂ) + (τ : ℂ) * Complex.I) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun y : ℝ => F (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) t (a := u - t) (b := v - t)
    simp only [sub_add_cancel] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro τ _
    dsimp only [F]
    have h1 : ((1 / 4 : ℝ) : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I =
        ((1 / 4 : ℂ) + (τ : ℂ) * Complex.I) + (t : ℂ) * Complex.I := by
      push_cast
      ring
    have h2 : (((1 / 4 : ℂ) + (τ : ℂ) * Complex.I) + (t : ℂ) * Complex.I) - (t : ℂ) * Complex.I =
        (1 / 4 : ℂ) + (τ : ℂ) * Complex.I := by ring
    rw [h1, h2]
  rw [hsub_eq]
  have hM_edge : 0 ≤ contourLogDerivBound * L := mul_nonneg contourLogDerivBound_pos.le hL
  have hedge := unit_kernel_left_edge
    (fun s => -logDeriv ψ.LFunction (s + (t : ℂ) * Complex.I)) hNpos hut hvt hM_edge (by
      intro τ hτ
      let s : ℂ := ((1 / 4 : ℂ) + (τ : ℂ) * Complex.I) + (t : ℂ) * Complex.I
      have hre : s.re = 1 / 4 := by simp [s]
      have him : s.im ∈ Set.Icc u v := by
        have him' : s.im = τ + t := by simp [s]
        rw [him']
        exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      rw [norm_neg]
      exact (hleft_ld s hre him).trans
        (mul_le_mul_of_nonneg_left hY0_le contourLogDerivBound_pos.le))
  have hlog_u : Real.log (1 + |u - t|) ≤ L := by
    apply Real.log_le_log (by linarith [abs_nonneg (u - t)])
    have habs : |u - t| ≤ 2 * T + 1 := by
      rw [abs_of_nonpos hut]
      linarith [hu.1, h1t.2]
    nlinarith only [hd1, hT, habs]
  have hlog_v : Real.log (1 + (v - t)) ≤ L := by
    apply Real.log_le_log (by linarith)
    nlinarith only [hd1, hT, hv.2, h1t.1]
  apply hedge.trans
  calc
    (5 * (contourLogDerivBound * L) * ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) *
        (Real.log (1 + |u - t|) + Real.log (1 + (v - t)))
        ≤ (5 * (contourLogDerivBound * L) * Real.sqrt ((N : ℝ) + 1)) * (L + L) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hrootq (by linarith)
      · exact add_le_add hlog_u hlog_v
      · exact add_nonneg (Real.log_nonneg (by linarith [abs_nonneg (u - t)]))
          (Real.log_nonneg (by linarith))
      · positivity [contourLogDerivBound_pos]
    _ = (10 * contourLogDerivBound) * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by ring

private theorem shifted_horizontal_edge_bound {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) {N : ℕ} (hN : 1 ≤ N) {t T y : ℝ}
    (hT : 2 ≤ T) (hyt : T / 2 ≤ |y - t|) (hNT2 : ((N : ℝ) + 1) ^ 2 ≤ T)
    (hhor : ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 2 → s.im = y →
      ‖logDeriv ψ.LFunction s‖ ≤
        contourLogDerivBound * (1 + 3 * ((10 / Real.log (23 / 22)) *
          Real.log ((d : ℝ) * (2 + (T + 1))) + 1)) *
          Real.log ((d : ℝ) * (2 + (T + 1)))) :
    let F : ℂ → ℂ := fun s =>
      -logDeriv ψ.LFunction s * unitPerronKernel (N : ℝ) (s - (t : ℂ) * Complex.I)
    let L : ℝ := Real.log (4 * (d : ℝ) * (T + 2))
    let D : ℝ := 10 / Real.log (23 / 22)
    ‖∫ σ : ℝ in (1 / 4 : ℝ)..2, F ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (4 * contourLogDerivBound * (8 + 3 * D)) * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
  intro F L D
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d from d.pos_of_neZero)
  have hD : 0 < D := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hLhalf : 1 / 2 ≤ L := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show 2 ≤ 4 * (d : ℝ) * (T + 2) by nlinarith only [hd1, hT])
    dsimp only [L]
    linarith only [hh, Real.log_two_gt_d9]
  have hL : 0 ≤ L := by linarith only [hLhalf]
  have hroot1 : 1 ≤ Real.sqrt ((N : ℝ) + 1) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hY0_le : Real.log ((d : ℝ) * (2 + (T + 1))) ≤ L := by
    apply Real.log_le_log (by positivity)
    have hstep : 2 + (T + 1) ≤ 4 * (T + 2) := by linarith
    calc
      (d : ℝ) * (2 + (T + 1)) ≤ (d : ℝ) * (4 * (T + 2)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 4 * (d : ℝ) * (T + 2) := by ring
  have hyt_ne : y - t ≠ 0 := by
    intro heq
    rw [heq, abs_zero] at hyt
    linarith
  have hfun :
      (∫ σ : ℝ in (1 / 4 : ℝ)..2, F ((σ : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ σ : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv ψ.LFunction (((σ : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I) + (t : ℂ) * Complex.I)) *
            unitPerronKernel (N : ℝ) ((σ : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro σ _
    dsimp only [F]
    have h1 : ((σ : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I) + (t : ℂ) * Complex.I =
        (σ : ℂ) + (y : ℂ) * Complex.I := by
      push_cast
      ring
    have h2 : ((σ : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ) * Complex.I =
        (σ : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, h2]
  rw [hfun]
  let M_hor : ℝ := contourLogDerivBound * (8 + 3 * D) * L ^ 2
  have hM_hor : 0 ≤ M_hor := by dsimp only [M_hor]; positivity [contourLogDerivBound_pos]
  have hedge := unit_kernel_horizontal_edge
    (fun s => -logDeriv ψ.LFunction (s + (t : ℂ) * Complex.I)) hNpos hyt_ne hM_hor (by
      intro σ hσ
      let s : ℂ := ((σ : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I) + (t : ℂ) * Complex.I
      have hre : s.re = σ := by simp [s]
      have him : s.im = y := by simp [s]
      rw [norm_neg]
      have hb := hhor s (hre ▸ hσ.1) (hre ▸ hσ.2) him
      have hY0_nn : 0 ≤ Real.log ((d : ℝ) * (2 + (T + 1))) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le hd1 (by linarith))
      have hfac : 1 + 3 * (D * Real.log ((d : ℝ) * (2 + (T + 1))) + 1) ≤ (8 + 3 * D) * L := by
        have hmul := mul_le_mul_of_nonneg_left hY0_le hD.le
        linarith only [hLhalf, hmul]
      apply hb.trans
      calc
        contourLogDerivBound * (1 + 3 * (D * Real.log ((d : ℝ) * (2 + (T + 1))) + 1)) *
            Real.log ((d : ℝ) * (2 + (T + 1)))
            ≤ contourLogDerivBound * ((8 + 3 * D) * L) * L := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hfac contourLogDerivBound_pos.le
          · exact hY0_le
          · exact hY0_nn
          · positivity [contourLogDerivBound_pos]
        _ = M_hor := by dsimp only [M_hor]; ring)
  apply hedge.trans
  have hdiv : ((N : ℝ) + 1) ^ 2 / |y - t| ≤ 2 := by
    have h1 : ((N : ℝ) + 1) ^ 2 / |y - t| ≤ ((N : ℝ) + 1) ^ 2 / (T / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hyt
    have h2 : ((N : ℝ) + 1) ^ 2 / (T / 2) = 2 * (((N : ℝ) + 1) ^ 2 / T) := by ring
    have h3 : ((N : ℝ) + 1) ^ 2 / T ≤ 1 := (div_le_one (by linarith)).2 hNT2
    linarith only [h1, h2, h3]
  calc
    2 * M_hor * ((N : ℝ) + 1) ^ 2 / |y - t|
        = 2 * M_hor * (((N : ℝ) + 1) ^ 2 / |y - t|) := by ring
    _ ≤ 2 * M_hor * 2 := mul_le_mul_of_nonneg_left hdiv (by linarith)
    _ = 4 * M_hor * 1 := by ring
    _ ≤ 4 * M_hor * Real.sqrt ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hroot1 (by linarith)
    _ = (4 * contourLogDerivBound * (8 + 3 * D)) * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
      dsimp only [M_hor]; ring

private theorem primitive_twisted_vonMangoldt_bound {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (hprim : ψ.IsPrimitive)
    {N : ℕ} (hN : 1 ≤ N) (t : ℝ)
    (hGRH : ∀ z : ℂ, 0 < z.re → z.re < 1 → ψ.LFunction z = 0 → z.re = 1 / 2) :
    let T : ℝ := 2 * |t| + ((N : ℝ) + 2) ^ 3 + 2
    ‖(∑ n ∈ Finset.range (N + 1),
        ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) -
      (if ψ = 1 then mainPhasePrimitive t (N : ℝ) else 0)‖ ≤
      primTwistedConst * Real.sqrt ((N : ℝ) + 1) *
        (Real.log (4 * (d : ℝ) * (T + 2))) ^ 2 := by
  classical
  intro T
  let F : ℂ → ℂ := fun s =>
    -logDeriv ψ.LFunction s * unitPerronKernel (N : ℝ) (s - (t : ℂ) * Complex.I)
  let L : ℝ := Real.log (4 * (d : ℝ) * (T + 2))
  let D : ℝ := 10 / Real.log (23 / 22)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d from d.pos_of_neZero)
  have hT : 2 ≤ T := by
    dsimp only [T]
    have h1 : 0 ≤ 2 * |t| := by positivity
    have h2 : 0 ≤ ((N : ℝ) + 2) ^ 3 := by positivity
    linarith only [h1, h2]
  have htT : 2 * |t| ≤ T := by
    dsimp only [T]
    have h2 : 0 ≤ ((N : ℝ) + 2) ^ 3 := by positivity
    linarith only [h2]
  have hNT3 : ((N : ℝ) + 1) ^ 3 ≤ T := by
    have hle : ((N : ℝ) + 1) ^ 3 ≤ ((N : ℝ) + 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    dsimp only [T]
    linarith only [hle, abs_nonneg t]
  have hNT2 : ((N : ℝ) + 1) ^ 2 ≤ T := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
    have hsq : ((N : ℝ) + 1) ^ 2 ≤ ((N : ℝ) + 1) ^ 3 := by nlinarith only [h1]
    exact hsq.trans hNT3
  have hLhalf : 1 / 2 ≤ L := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show 2 ≤ 4 * (d : ℝ) * (T + 2) by nlinarith only [hd1, hT])
    dsimp only [L]
    linarith only [hh, Real.log_two_gt_d9]
  have hroot1 : 1 ≤ Real.sqrt ((N : ℝ) + 1) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  obtain ⟨hInt, hsharp⟩ := shifted_sharp_eq_right_integral ψ t N (by omega)
  obtain ⟨u, hu, v, hv, hsafe, hhor, hleft_ld⟩ := primitive_good_contour ψ hprim T hT hGRH
  have hu0 : u < 0 := by linarith only [hu.2, hT]
  have hv0 : 0 < v := by linarith only [hv.1, hT]
  have h1t := abs_le.mp (show |t| ≤ T / 2 by linarith only [htT])
  have hut : u ≤ t - T / 2 := by linarith only [hu.2, h1t.1]
  have hvt : t + T / 2 ≤ v := by linarith only [hv.1, h1t.2]
  have hW : ∀ s : ℂ, 0 < s.re →
      AnalyticAt ℂ (fun z => unitPerronKernel (N : ℝ) (z - (t : ℂ) * Complex.I)) s := by
    intro s hs
    have hshift : AnalyticAt ℂ (fun z : ℂ => z - (t : ℂ) * Complex.I) s := by fun_prop
    exact (unitPerronKernel_analyticAt hNpos (by simpa using hs)).comp hshift
  obtain ⟨Z, hZ, hrect⟩ := character_weighted_rectangle_of_GRH ψ
    (fun z => unitPerronKernel (N : ℝ) (z - (t : ℂ) * Complex.I)) hW
    (a := 1 / 4) (b := 2) (by norm_num) (by norm_num) (by norm_num) hu0 hv0 hGRH hsafe
  let W1 : ℂ := unitPerronKernel (N : ℝ) ((1 : ℂ) - (t : ℂ) * Complex.I)
  let S : ℝ := (120 / Real.log (23 / 22)) * Real.sqrt ((N : ℝ) + 1) * L ^ 2
  have hres : ‖rectangleBoundary (1 / 4) 2 u v F / (2 * Real.pi * Complex.I) -
      (if ψ = 1 then (W1 - 1 / 2) + 1 / 2 else 0)‖ ≤ S := by
    have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hrect' : rectangleBoundary (1 / 4) 2 u v F =
        (2 * Real.pi * Complex.I) *
          ((if ψ = 1 then W1 else 0) -
            ∑ z ∈ Z, (analyticOrderNatAt ψ.LFunction z : ℂ) *
              unitPerronKernel (N : ℝ) (z - (t : ℂ) * Complex.I)) := by
      simpa only [F, W1] using hrect
    rw [hrect', mul_div_cancel_left₀ _ hc, sub_add_cancel, sub_sub_cancel_left, norm_neg]
    have hzs := shifted_unitPerronKernel_zero_sum ψ hprim hNpos hT htT Z hGRH (fun z hz => by
      obtain ⟨h₀, h₁, hlo, hhi, hzero⟩ := (hZ z).1 hz
      exact ⟨h₀, h₁, abs_le.mpr ⟨by linarith only [hu.1, hlo], by linarith only [hv.2, hhi]⟩, hzero⟩)
    apply hzs.trans_eq
    dsimp only [S, L]
    ring
  have htail := right_tail_bound ψ hN hT hut hvt hNT3 hInt
  let A_edge : ℝ := (10 * contourLogDerivBound) * Real.sqrt ((N : ℝ) + 1) * L ^ 2
  have hleft : ‖∫ y : ℝ in u..v, F (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ A_edge :=
    shifted_left_edge_bound ψ hN hT htT hu hv hleft_ld
  let B_edge : ℝ :=
    (4 * contourLogDerivBound * (8 + 3 * D)) * Real.sqrt ((N : ℝ) + 1) * L ^ 2
  have hbot : ‖∫ σ : ℝ in (1 / 4 : ℝ)..2, F ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ B_edge := by
    have hut_abs : T / 2 ≤ |u - t| := by
      rw [abs_of_nonpos (by linarith only [hut, hT])]
      linarith only [hut]
    exact shifted_horizontal_edge_bound ψ hN hT hut_abs hNT2
      (fun s hs0 hs1 him => hhor s hs0 hs1 (Or.inl him))
  have htop : ‖∫ σ : ℝ in (1 / 4 : ℝ)..2, F ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤ B_edge := by
    have hvt_abs : T / 2 ≤ |v - t| := by
      rw [abs_of_nonneg (by linarith only [hvt, hT])]
      linarith only [hvt]
    exact shifted_horizontal_edge_bound ψ hN hT hvt_abs hNT2
      (fun s hs0 hs1 him => hhor s hs0 hs1 (Or.inr him))
  have hmain := sharp_sum_error_of_rectangle F (ψ = 1) (x := W1 - 1 / 2) (a := 1 / 4) (b := 2)
    (u := u) (v := v) (S := S) (R := 8 * rightLineBound) (A := A_edge) (B := B_edge)
    (by simpa only [Complex.ofReal_ofNat] using hsharp) hres
    (by simpa only [Complex.ofReal_ofNat] using htail) hleft hbot htop
  have hW_diff :
      ‖(if ψ = 1 then W1 - 1 / 2 else 0) - (if ψ = 1 then mainPhasePrimitive t (N : ℝ) else 0)‖ ≤
        2 := by
    by_cases h1 : ψ = 1
    · rw [ite_eq_left h1, ite_eq_left h1]
      have hrearr : (W1 - 1 / 2) - mainPhasePrimitive t (N : ℝ) =
          (W1 - mainPhasePrimitive t (N : ℝ)) - 1 / 2 := by ring
      rw [hrearr]
      have h1' := unitPerronKernel_sub_mainPhasePrimitive_le hNpos t
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have htri := norm_sub_le (W1 - mainPhasePrimitive t (N : ℝ)) (1 / 2 : ℂ)
      linarith only [htri, h1', hhalf]
    · rw [ite_eq_right h1, ite_eq_right h1, sub_self, norm_zero]
      norm_num
  have hcomb :
      ‖(∑ n ∈ Finset.range (N + 1),
          ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) -
        (if ψ = 1 then mainPhasePrimitive t (N : ℝ) else 0)‖ ≤
        S + 8 * rightLineBound + A_edge + 2 * B_edge + 3 := by
    have htri := norm_add_le
      ((∑ n ∈ Finset.range (N + 1),
          ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) -
        (if ψ = 1 then W1 - 1 / 2 else 0))
      ((if ψ = 1 then W1 - 1 / 2 else 0) -
        (if ψ = 1 then mainPhasePrimitive t (N : ℝ) else 0))
    rw [sub_add_sub_cancel] at htri
    linarith only [htri, hmain, hW_diff]
  have hLsq : 1 / 4 ≤ L ^ 2 := by nlinarith only [hLhalf]
  have h1_le : 1 ≤ 4 * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
    have hmul := mul_le_mul hroot1 hLsq (by norm_num) (Real.sqrt_nonneg _)
    linarith only [hmul]
  have hR_le : 8 * rightLineBound ≤ 32 * rightLineBound * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1_le (show 0 ≤ 8 * rightLineBound by
      linarith only [rightLineBound_nonneg])
    linarith only [hmul]
  apply hcomb.trans
  have hsum_eq :
      S + 32 * rightLineBound * Real.sqrt ((N : ℝ) + 1) * L ^ 2 + A_edge + 2 * B_edge +
          12 * Real.sqrt ((N : ℝ) + 1) * L ^ 2 =
        primTwistedConst * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
    dsimp only [S, A_edge, B_edge, D, primTwistedConst]
    ring
  linarith only [h1_le, hR_le, hsum_eq]

private theorem character_twisted_vonMangoldt_bound
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2)
    {X Y t : ℝ} {q m : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hX : 2 ≤ X) (hY : 2 ≤ Y) (hYX : Y ≤ 2 * X) (hqX : (q : ℝ) ≤ X) (ht : |t| ≤ 8 * X ^ 3)
    (hm1 : 1 ≤ m) (hmY : (m : ℝ) ≤ 2 * Y) :
    ‖(∑ n ∈ Finset.range (m + 1),
        χ (n : ZMod q) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) -
      (if χ = 1 then mainPhasePrimitive t (m : ℝ) else 0)‖ ≤
      (200 * primTwistedConst + 2 / Real.log 2) * Real.sqrt Y * (1 + Real.log (2 * X)) ^ 2 := by
  classical
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hXpos : (0 : ℝ) < X := by linarith
  have hsqrtY_ge1 : 1 ≤ Real.sqrt Y := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  let LX : ℝ := 1 + Real.log (2 * X)
  have hlog2X_nn : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hLX_pos : 0 < LX := by dsimp only [LX]; linarith
  have hm_4X : (m : ℝ) ≤ 4 * X := hmY.trans (by linarith)
  let d := χ.conductor
  let ψ := χ.primitiveCharacter
  let : NeZero d := ⟨χ.conductor_ne_zero⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd_le_q : d ≤ q := Nat.le_of_dvd hq_pos χ.conductor_dvd_level
  have hd_le_X : (d : ℝ) ≤ X := (Nat.cast_le.mpr hd_le_q).trans hqX
  have hψ_iff : ψ = 1 ↔ χ = 1 := by
    conv_rhs => rw [← χ.changeLevel_primitiveCharacter]
    exact (DirichletCharacter.changeLevel_eq_one_iff χ.conductor_dvd_level).symm
  have hprim := primitive_twisted_vonMangoldt_bound ψ
    χ.primitiveCharacter_isPrimitive hm1 t (fun z h0 h1 hL => hGRH d ψ z h0 h1 hL)
  have hM_eq :
      (if ψ = 1 then mainPhasePrimitive t (m : ℝ) else 0) =
        (if χ = 1 then mainPhasePrimitive t (m : ℝ) else 0) := by
    by_cases h1 : ψ = 1
    · rw [ite_eq_left h1, ite_eq_left (hψ_iff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hψ_iff.mpr h))]
  rw [hM_eq] at hprim
  have hsqrt_m : Real.sqrt ((m : ℝ) + 1) ≤ 2 * Real.sqrt Y := by
    have hm4Y : (m : ℝ) + 1 ≤ 4 * Y := by linarith
    calc
      Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt (4 * Y) := Real.sqrt_le_sqrt hm4Y
      _ = Real.sqrt 4 * Real.sqrt Y := Real.sqrt_mul (by norm_num) Y
      _ = 2 * Real.sqrt Y := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog_arg :
      Real.log (4 * (d : ℝ) * ((2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2)) ≤ 10 * LX := by
    have hm2 : (m : ℝ) + 2 ≤ 5 * X := by linarith
    have hcube : ((m : ℝ) + 2) ^ 3 ≤ 125 * X ^ 3 := by
      have h1 := pow_le_pow_left₀ (by positivity) hm2 3
      linarith [show (5 * X) ^ 3 = 125 * X ^ 3 by ring]
    have h4X3 : (4 : ℝ) ≤ X ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hX 3
      norm_num at this
      linarith
    have hinner : (2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2 ≤ 142 * X ^ 3 := by linarith
    have hX4_le : X ^ 4 ≤ X ^ 10 := by
      have h1 : (1 : ℝ) ≤ X := by linarith
      exact pow_le_pow_right₀ h1 (by norm_num)
    have hprod : 4 * (d : ℝ) * ((2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2) ≤ (2 * X) ^ 10 := by
      calc
        4 * (d : ℝ) * ((2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2)
            ≤ 4 * X * (142 * X ^ 3) := by
          apply mul_le_mul
          · linarith
          · exact hinner
          · positivity
          · positivity
        _ = 568 * X ^ 4 := by ring
        _ ≤ 1024 * X ^ 10 := by nlinarith [pow_nonneg hXpos.le 4]
        _ = (2 * X) ^ 10 := by ring
    have hargpos : 0 < 4 * (d : ℝ) * ((2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2) := by
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      positivity
    calc
      Real.log (4 * (d : ℝ) * ((2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2))
          ≤ Real.log ((2 * X) ^ 10) := Real.log_le_log hargpos hprod
      _ = 10 * Real.log (2 * X) := by rw [Real.log_pow]; norm_num
      _ ≤ 10 * LX := by dsimp only [LX]; linarith
  have hlog_nn : 0 ≤ Real.log (4 * (d : ℝ) * ((2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2)) := by
    apply Real.log_nonneg
    have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have h0 : 0 ≤ 2 * |t| + ((m : ℝ) + 2) ^ 3 := by positivity
    nlinarith
  have hprim_bound :
      ‖(∑ n ∈ Finset.range (m + 1),
          ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) -
        (if χ = 1 then mainPhasePrimitive t (m : ℝ) else 0)‖ ≤
        (200 * primTwistedConst) * Real.sqrt Y * LX ^ 2 := by
    apply hprim.trans
    have hsq :
        (Real.log (4 * (d : ℝ) * ((2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2))) ^ 2 ≤
          (10 * LX) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_arg 2
    calc
      primTwistedConst * Real.sqrt ((m : ℝ) + 1) *
          (Real.log (4 * (d : ℝ) * ((2 * |t| + ((m : ℝ) + 2) ^ 3 + 2) + 2))) ^ 2
          ≤ primTwistedConst * (2 * Real.sqrt Y) * (10 * LX) ^ 2 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hsqrt_m primTwistedConst_pos.le
        · exact hsq
        · positivity
        · positivity [primTwistedConst_pos]
      _ = (200 * primTwistedConst) * Real.sqrt Y * LX ^ 2 := by ring
  have hchg := changeLevel_phase_twisted_sum_sub_le
    χ.conductor_dvd_level hq_pos ψ t m hm1
  rw [χ.changeLevel_primitiveCharacter] at hchg
  have hlogq : Real.log (q : ℝ) ≤ LX := by
    have h1 : Real.log (q : ℝ) ≤ Real.log (2 * X) :=
      Real.log_le_log (by exact_mod_cast hq_pos) (by linarith)
    dsimp only [LX]
    linarith
  have hlogm : Real.log (m : ℝ) ≤ 2 * LX := by
    have hm_sq : (m : ℝ) ≤ (2 * X) ^ 2 := by nlinarith
    have h1 : Real.log (m : ℝ) ≤ Real.log ((2 * X) ^ 2) :=
      Real.log_le_log (by exact_mod_cast hm1) hm_sq
    rw [Real.log_pow] at h1
    dsimp only [LX]
    norm_num at h1
    linarith
  have hchg_bound :
      (Real.log (q : ℝ) / Real.log 2) * Real.log (m : ℝ) ≤
        (2 / Real.log 2) * Real.sqrt Y * LX ^ 2 := by
    have h1 : (Real.log (q : ℝ) / Real.log 2) * Real.log (m : ℝ) ≤
        (LX / Real.log 2) * (2 * LX) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right hlogq hlog2pos.le
      · exact hlogm
      · exact Real.log_nonneg (by exact_mod_cast hm1)
      · positivity
    calc
      (Real.log (q : ℝ) / Real.log 2) * Real.log (m : ℝ)
          ≤ 1 * ((2 / Real.log 2) * LX ^ 2) := by
        linarith [show (LX / Real.log 2) * (2 * LX) = 1 * ((2 / Real.log 2) * LX ^ 2) by ring]
      _ ≤ Real.sqrt Y * ((2 / Real.log 2) * LX ^ 2) :=
        mul_le_mul_of_nonneg_right hsqrtY_ge1 (by positivity)
      _ = (2 / Real.log 2) * Real.sqrt Y * LX ^ 2 := by ring
  have htri := norm_add_le
    ((∑ n ∈ Finset.range (m + 1),
        χ (n : ZMod q) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) -
      (∑ n ∈ Finset.range (m + 1),
        ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)))
    ((∑ n ∈ Finset.range (m + 1),
        ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t (n : ℝ)) -
      (if χ = 1 then mainPhasePrimitive t (m : ℝ) else 0))
  rw [sub_add_sub_cancel] at htri
  have htot := htri.trans (add_le_add (hchg.trans hchg_bound) hprim_bound)
  apply htot.trans_eq
  dsimp only [LX]
  ring

private theorem log_prime_correction :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q l u : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖(∑ n ∈ (Finset.Ioc l u).filter Nat.Prime,
          χ (n : ZMod q) * (Real.log n : ℂ) * phase t n) -
        (∑ n ∈ Finset.Ioc l u, χ (n : ZMod q) * (vonMangoldt n : ℂ) * phase t n)‖ ≤
      D * Real.sqrt u := by
  classical
  obtain ⟨D,hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max D 0,le_max_right _ _,?_⟩
  intro q l u _ χ t
  have hs := Chebyshev.psi_sub_theta_eq_sum_not_prime (u:ℝ)
  rw [Nat.floor_natCast] at hs
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ n ∈ Finset.Ioc l u, if ¬ n.Prime then vonMangoldt n else 0 := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hp : n.Prime
      · simp [hp, vonMangoldt_apply_prime hp]
      · simp only [hp, ite_false, zero_sub, norm_neg, not_false_eq_true, ite_true, norm_mul,
          norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
        exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)
    _ = _ := (Finset.sum_filter ..).symm
    _ ≤ ∑ n ∈ (Finset.Ioc 0 u).filter (fun n : ℕ => ¬ n.Prime), vonMangoldt n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨hn,hp⟩ := Finset.mem_filter.mp hn
        obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hn
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (by omega),hp⟩
      · intros; exact vonMangoldt_nonneg
    _ = _ := hs.symm
    _ ≤ D * Real.sqrt u := hD _
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)

theorem prime_log_mellin_prefix :
    ∃ C : ℝ, 0 < C ∧ ∀ (X l u q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      2 ≤ X → 1 ≤ l → l ≤ u → u ≤ 4*X → q ≤ X → |t| ≤ 8*(X:ℝ)^3 →
      ‖(∑ n ∈ (Finset.Ioc l u).filter Nat.Prime,
          χ (n : ZMod q) * (Real.log n : ℂ) * phase t n) -
        (if χ = 1 then (∫ y in Set.Ioc (l:ℝ) (u:ℝ), phase t y) else 0)‖ ≤
        C * Real.sqrt X * (1 + Real.log (2*(X:ℝ)))^2 := by
  classical
  obtain ⟨D,hD,hcorr⟩ := log_prime_correction
  let K := 200 * primTwistedConst + 2 / Real.log 2
  have hK : 0 < K := by dsimp [K]; positivity [primTwistedConst_pos, Real.log_pos (by norm_num : (1:ℝ)<2)]
  refine ⟨4*K+2*D,by positivity,?_⟩
  intro X l u q _ χ t hX hl hlu hu hq ht
  let f (n:ℕ) := χ (n : ZMod q) * (vonMangoldt n : ℂ) * phase t n
  let S (m:ℕ) := ∑ n ∈ Finset.range (m+1), f n
  let A (m:ℕ) : ℂ := if χ = 1 then mainPhasePrimitive t m else 0
  let L := 1 + Real.log (2*(X:ℝ))
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg (by linarith : 1 ≤ 2*(X:ℝ))]
  have hL2 : 1 ≤ L^2 := by nlinarith [sq_nonneg (L-1)]
  have hr {m:ℕ} (h1 : 1 ≤ m) (hm : m ≤ u) : ‖S m - A m‖ ≤ K * Real.sqrt (2*(X:ℝ)) * L^2 := by
    apply character_twisted_vonMangoldt_bound LFunction_eq_zero_re χ hx (by linarith) le_rfl
      (by exact_mod_cast hq) ht h1
    have hm' : (m:ℝ) ≤ 4*X := by exact_mod_cast (hm.trans hu)
    linarith
  have hinterval : (∑ n ∈ Finset.Ioc l u, f n) = S u - S l := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc]
    exact Finset.sum_Ico_eq_sub f (by omega)
  have hmain : (if χ = 1 then (∫ y in Set.Ioc (l:ℝ) (u:ℝ), phase t y) else 0) = A u - A l := by
    dsimp only [A]
    by_cases hc : χ = 1
    · simp only [ite_eq_left hc]
      rw [mainPhasePrimitive_sub_eq_integral t (by exact_mod_cast (show 0<l by omega))
        (by exact_mod_cast hlu), intervalIntegral.integral_of_le (by exact_mod_cast hlu)]
    · simp [hc]
  have hs : ∀ y : ℝ, y ≤ 4*X → Real.sqrt y ≤ 2*Real.sqrt X := by
    intro y hy
    calc
      _ ≤ Real.sqrt (4*(X:ℝ)) := Real.sqrt_le_sqrt hy
      _ = _ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  have huv : (u:ℝ) ≤ 4*X := by exact_mod_cast hu
  have hpart : ‖(∑ n ∈ Finset.Ioc l u, f n) - (A u - A l)‖ ≤
      (K * Real.sqrt (2*(X:ℝ)) * L^2) + (K * Real.sqrt (2*(X:ℝ)) * L^2) := by
    rw [hinterval, show S u - S l - (A u - A l) = (S u - A u) - (S l - A l) by ring]
    exact (norm_sub_le ..).trans (add_le_add (hr (hl.trans hlu) le_rfl) (hr hl hlu))
  have hci := hcorr q l u χ t
  rw [hmain]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ n ∈ Finset.Ioc l u, f n) _).trans ?_
  apply (add_le_add hci hpart).trans
  change D * Real.sqrt u + _ ≤ (4*K+2*D) * Real.sqrt X * L^2
  have hDX : D*Real.sqrt u ≤ (2*D)*Real.sqrt X*L^2 := calc
    _ ≤ D*(2*Real.sqrt X) := mul_le_mul_of_nonneg_left (hs _ huv) hD
    _ = (2*D)*Real.sqrt X := by ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hL2
  have hKX : K*Real.sqrt (2*(X:ℝ))*L^2 ≤ (2*K)*Real.sqrt X*L^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc
      _ ≤ K*(2*Real.sqrt X) := mul_le_mul_of_nonneg_left (hs _ (by linarith)) hK.le
      _ = _ := by ring
  linarith only [hDX,hKX, show (4*K+2*D) * Real.sqrt X * L^2 =
    (2*D)*Real.sqrt X*L^2 + 2*((2*K)*Real.sqrt X*L^2) by ring]

end HalfGapWeightedMellin
end
