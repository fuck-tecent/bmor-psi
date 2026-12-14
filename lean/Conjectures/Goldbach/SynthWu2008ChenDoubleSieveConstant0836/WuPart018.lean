import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart009
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart011
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart012
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart013
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart014

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DirichLTwistedSmoothedConductorLogEdges

open Set Function Filter Complex Real MeasureTheory

open scoped ArithmeticFunction.Moebius

namespace AnalyticNumberTheory.LargeSieve

open DirichletLGlobalConductorLogValueBound

open DirichletLGlobalConductorLogDerivativeBound

noncomputable def dirichletLTwistedSmoothedConductorLogEdgeWidth
    (q : ℕ) (T : ℝ) : ℝ :=
  1 / (4398046511104 * (dirichletLTwistedSmoothedConductorLogLM q T) ^ 9)

noncomputable def dirichletLTwistedSmoothedConductorLogFinalLeft
    (q : ℕ) (T : ℝ) : ℝ :=
  1 - dirichletLTwistedSmoothedConductorLogEdgeWidth q T / 4

def dirichletLTwistedSmoothedConductorLogRight (d : ℝ) : ℝ := 1 + d

noncomputable def dirichletLTwistedSmoothedConductorLogEdgeRectangle
    (q : ℕ) (T d : ℝ) : Set ℂ :=
  ((dirichletLTwistedSmoothedConductorLogFinalLeft q T : ℂ) - I * T).Rectangle
    (dirichletLTwistedSmoothedConductorLogRight d + I * T)

private theorem wu123_edge_parameters
    {q : ℕ} [NeZero q] {T : ℝ} (hT : 3 ≤ T) :
    let LM := dirichletLTwistedSmoothedConductorLogLM q T
    let w := dirichletLTwistedSmoothedConductorLogEdgeWidth q T
    1 < LM ∧ 0 < w ∧ w ≤ 1 / 2 := by
  let M := dirichletLTwistedSmoothedConductorLogCutoff q T
  let LM := dirichletLTwistedSmoothedConductorLogLM q T
  let w := dirichletLTwistedSmoothedConductorLogEdgeWidth q T
  have hM : 4 ≤ M := by
    simpa only [M, dirichletLTwistedSmoothedConductorLogCutoff] using
      four_le_dirichletLNonquadraticConductorLogCutoff hT
  have hlogM : 0 < Real.log (M : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have hLM : 1 < LM := by
    dsimp only [LM, dirichletLTwistedSmoothedConductorLogLM, M]
    linarith
  have hw : 0 < w := by
    dsimp only [w, dirichletLTwistedSmoothedConductorLogEdgeWidth]
    positivity
  have hw2 : w ≤ 1 / 2 := by
    dsimp only [w, dirichletLTwistedSmoothedConductorLogEdgeWidth]
    rw [div_le_iff₀ (show 0 < 4398046511104 * LM ^ 9 by positivity)]
    have hp : 1 ≤ LM ^ 9 := one_le_pow₀ hLM.le
    nlinarith
  exact ⟨hLM, hw, hw2⟩

theorem dirichletLTwistedSmoothedConductorLogEdgeRectangle_subset
    (q : ℕ) [NeZero q] (T d : ℝ) (hT : 3 ≤ T) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    dirichletLTwistedSmoothedConductorLogEdgeRectangle q T d ⊆
      dirichletLTwistedSmoothedConductorLogRectangle q T := by
  obtain ⟨hLM, hw, hw2⟩ := wu123_edge_parameters (q := q) hT
  have hleft : dirichletLTwistedSmoothedConductorLogLeftEdge q T ≤
      dirichletLTwistedSmoothedConductorLogFinalLeft q T := by
    dsimp only [dirichletLTwistedSmoothedConductorLogLeftEdge,
      dirichletLTwistedSmoothedConductorLogLM,
      dirichletLTwistedSmoothedConductorLogFinalLeft]
    change 1 - dirichletLTwistedSmoothedConductorLogEdgeWidth q T ≤
      1 - dirichletLTwistedSmoothedConductorLogEdgeWidth q T / 4
    linarith
  have hfinalright : dirichletLTwistedSmoothedConductorLogFinalLeft q T ≤
      dirichletLTwistedSmoothedConductorLogRight d := by
    dsimp only [dirichletLTwistedSmoothedConductorLogFinalLeft,
      dirichletLTwistedSmoothedConductorLogRight]
    linarith
  have hright : dirichletLTwistedSmoothedConductorLogRight d ≤ 2 := by
    dsimp only [dirichletLTwistedSmoothedConductorLogRight]
    linarith
  have holdright : dirichletLTwistedSmoothedConductorLogLeftEdge q T ≤ 2 :=
    hleft.trans (hfinalright.trans hright)
  intro s hs
  rw [dirichletLTwistedSmoothedConductorLogEdgeRectangle, Complex.Rectangle,
    Complex.mem_reProdIm] at hs
  norm_num at hs
  rw [Set.uIcc_of_le hfinalright] at hs
  rw [dirichletLTwistedSmoothedConductorLogRectangle, Complex.Rectangle,
    Complex.mem_reProdIm]
  norm_num
  rw [Set.uIcc_of_le holdright]
  exact ⟨⟨hleft.trans hs.1.1, hs.1.2.trans hright⟩, hs.2⟩

theorem twistedSmoothedPerronIntegrand_holomorphicOn_conductorLogEdgeRectangle
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hχsq : χ ^ 2 ≠ 1) (hT : 3 ≤ T) (hd0 : 0 < d) (hd1 : d ≤ 1)
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1)
    {X : ℝ} (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) :
    HolomorphicOn (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X)
      (dirichletLTwistedSmoothedConductorLogEdgeRectangle q T d) :=
  (twistedSmoothedPerronIntegrand_holomorphicOn_conductorLogRectangle
    χ hχsq hT diffν νpos suppν mass_one X_pos εpos ε_lt_one).mono
      (dirichletLTwistedSmoothedConductorLogEdgeRectangle_subset
        q T d hT hd0 hd1)

theorem dirichletLTwistedSmoothedPerron_conductorLogEdgeRectangleIntegral_eq_zero
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hχsq : χ ^ 2 ≠ 1) (hT : 3 ≤ T) (hd0 : 0 < d) (hd1 : d ≤ 1)
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1)
    {X : ℝ} (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) :
    RectangleIntegral
      (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X)
      ((dirichletLTwistedSmoothedConductorLogFinalLeft q T : ℂ) - I * T)
      (dirichletLTwistedSmoothedConductorLogRight d + I * T) = 0 :=
  (twistedSmoothedPerronIntegrand_holomorphicOn_conductorLogEdgeRectangle
    χ hχsq hT hd0 hd1 diffν νpos suppν mass_one X_pos εpos ε_lt_one).vanishesOnRectangle
      (by rfl)

theorem dirichletLTwistedSmoothedPerron_conductorLogEdgeFiniteContourIdentity
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hχsq : χ ^ 2 ≠ 1) (hT : 3 ≤ T) (hd0 : 0 < d) (hd1 : d ≤ 1)
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1)
    {X : ℝ} (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) :
    VIntegral (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X)
        (dirichletLTwistedSmoothedConductorLogRight d) (-T) T -
      VIntegral (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X)
        (dirichletLTwistedSmoothedConductorLogFinalLeft q T) (-T) T =
      HIntegral (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X)
        (dirichletLTwistedSmoothedConductorLogFinalLeft q T)
          (dirichletLTwistedSmoothedConductorLogRight d) T -
      HIntegral (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X)
        (dirichletLTwistedSmoothedConductorLogFinalLeft q T)
          (dirichletLTwistedSmoothedConductorLogRight d) (-T) := by
  have hz := dirichletLTwistedSmoothedPerron_conductorLogEdgeRectangleIntegral_eq_zero
    χ hχsq hT hd0 hd1 diffν νpos suppν mass_one X_pos εpos ε_lt_one
  norm_num [RectangleIntegral] at hz
  linear_combination hz

theorem norm_dirichletLFunction_ge_sub_one_div
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ t : ℝ} (hσ : 1 < σ) :
    (σ - 1) / σ ≤ ‖χ.LFunction (σ + I * t)‖ := by
  let s : ℂ := σ + I * t
  have hs : 1 < s.re := by
    dsimp only [s]
    norm_num
    exact hσ
  have hχsum : LSeriesSummable (fun n : ℕ => (χ n : ℂ)) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hμsum : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hmul : LSeries (fun n : ℕ => (χ n : ℂ)) s *
      LSeries ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))) s = 1 := by
    rw [← LSeries_convolution' hχsum (DirichletCharacter.LSeriesSummable_mul χ hμsum),
      DirichletCharacter.convolution_mul_moebius, LSeries_delta, Pi.one_apply]
  have hsum : LSeriesSummable ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))) s :=
    DirichletCharacter.LSeriesSummable_mul χ hμsum
  have hnormsum : ‖LSeries ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))) s‖ ≤
      1 + 1 / (σ - 1) := by
    have hnorm := norm_tsum_le_tsum_norm hsum.norm
    refine hnorm.trans ((hsum.norm).tsum_le_tsum (fun n => ?_)
      (Real.summable_nat_rpow.mpr (by linarith : -σ < -1)) |>.trans
        (tsum_nat_rpow_neg_le σ hσ))
    by_cases hn : n = 0
    · subst n
      simp [LSeries.term, Real.zero_rpow (by linarith : -σ ≠ 0)]
    · rw [LSeries.term, ite_eq_right hn, norm_div,
        norm_natCast_cpow_of_re_ne_zero n (by
          dsimp only [s]
          norm_num
          linarith)]
      simp only [Pi.mul_apply, norm_mul]
      have hμ : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
        rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
      have hχ := χ.norm_le_one n
      norm_num [s]
      calc
        ‖χ n‖ * |((ArithmeticFunction.moebius n : ℤ) : ℝ)| / (n : ℝ) ^ σ
            ≤ 1 / (n : ℝ) ^ σ := by
              apply div_le_div_of_nonneg_right
              · simpa only [one_mul] using
                  (mul_le_mul hχ hμ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))
              · positivity
        _ = (n : ℝ) ^ (-σ) := by
          rw [Real.rpow_neg (Nat.cast_nonneg n)]
          simp only [one_div]
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hprod : ‖LSeries (fun n : ℕ => (χ n : ℂ)) s‖ * ‖LSeries ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))) s‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  have hσ0 : 0 < σ := lt_trans zero_lt_one hσ
  have hd : 0 < σ - 1 := sub_pos.mpr hσ
  have hmajor : 1 + 1 / (σ - 1) = σ / (σ - 1) := by field_simp; ring
  rw [hmajor] at hnormsum
  have hscaled := mul_le_mul_of_nonneg_left hnormsum (norm_nonneg (LSeries (fun n : ℕ => (χ n : ℂ)) s))
  rw [hprod] at hscaled
  have hscaled' : 1 ≤ ‖LSeries (fun n : ℕ => (χ n : ℂ)) s‖ * σ / (σ - 1) := by
    simpa only [mul_div_assoc] using hscaled
  have hscaled'' : σ - 1 ≤ ‖LSeries (fun n : ℕ => (χ n : ℂ)) s‖ * σ := by
    simpa only [one_mul] using (le_div_iff₀ hd).mp hscaled'
  rw [div_le_iff₀ hσ0]
  simpa only [mul_comm] using hscaled''

theorem norm_logDeriv_LFunction_le_on_conductorLogEdgeRectangle
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d η σ : ℝ}
    (hχsq : χ ^ 2 ≠ 1) (hT : 3 ≤ T) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hη : |η| ≤ T)
    (hσleft : dirichletLTwistedSmoothedConductorLogFinalLeft q T ≤ σ)
    (hσright : σ ≤ dirichletLTwistedSmoothedConductorLogRight d) :
    ‖deriv χ.LFunction (σ + I * η) / χ.LFunction (σ + I * η)‖ ≤
      2251799813685248 * (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 := by
  let m := dirichletLConductorHeightCutoff q η
  let M := dirichletLTwistedSmoothedConductorLogCutoff q T
  let Lm : ℝ := 1 + Real.log m
  let LM : ℝ := 1 + Real.log M
  let w : ℝ := 1 / (4398046511104 * LM ^ 9)
  let a : ℝ := 1 - w / 4
  have hχ : χ ≠ 1 := by
    intro h
    apply hχsq
    rw [h, one_pow]
  have hm : 2 ≤ m := by
    simpa only [m] using two_le_conductorHeightCutoff χ hχ η
  have hM : 4 ≤ M := by
    simpa only [M, dirichletLTwistedSmoothedConductorLogCutoff] using
      four_le_dirichletLNonquadraticConductorLogCutoff hT
  have hmM : m ≤ M := by
    simpa only [m, M, dirichletLTwistedSmoothedConductorLogCutoff] using
      dirichletLConductorHeightCutoff_le_fixedHeightCutoff hη
  have hlogm : 0 < Real.log (m : ℝ) := by
    simpa only [m] using log_conductorHeightCutoff_pos χ hχ η
  have hlogle : Real.log (m : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hm))
      (by exact_mod_cast hmM)
  have hLm : 1 < Lm := by dsimp only [Lm]; linarith
  have hLM : 1 < LM := by dsimp only [LM]; linarith
  have hLmLM : Lm ≤ LM := by dsimp only [Lm, LM]; linarith
  have hw : 0 < w := by dsimp only [w]; positivity
  have hw2 : w ≤ 1 / 2 := by
    dsimp only [w]
    rw [div_le_iff₀ (show 0 < 4398046511104 * LM ^ 9 by positivity)]
    nlinarith [one_le_pow₀ hLM.le (n := 9)]
  have hxlog : 1 / (4398046511104 * Lm ^ 9) ≤ 1 / Real.log m := by
    have hlogLm : Real.log (m : ℝ) < Lm := by dsimp only [Lm]; linarith
    calc
      1 / (4398046511104 * Lm ^ 9) ≤ 1 / Lm := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        have hp : Lm ≤ Lm ^ 9 := by
          calc Lm = Lm ^ 1 := by ring
               _ ≤ Lm ^ 9 := pow_le_pow_right₀ hLm.le (by norm_num)
        nlinarith [pow_pos (by linarith : 0 < Lm) 9]
      _ ≤ 1 / Real.log m := one_div_le_one_div_of_le hlogm hlogLm.le
  have hwlocal : w ≤ 1 / (4398046511104 * Lm ^ 9) := by
    dsimp only [w]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have ha_def : a = dirichletLTwistedSmoothedConductorLogFinalLeft q T := by
    rfl
  have ha_half : 1 / 2 ≤ a := by dsimp only [a]; linarith
  have ha_one : a < 1 := by dsimp only [a]; linarith
  have ha_strip : a ∈ Set.Ico
      (1 - 1 / (4398046511104 * Lm ^ 9)) 1 := by
    refine ⟨?_, ha_one⟩
    dsimp only [a]
    linarith
  have hanchorRaw : 128 * Lm ^ 2 *
      (1 / (4398046511104 * Lm ^ 9)) ≤ ‖χ.LFunction (a + I * η)‖ := by
    simpa only [Lm, m] using
      norm_LFunction_lower_of_nonquadratic_conductorLog χ hχsq ha_strip
  have hinv7 : 1 / (4398046511104 * LM ^ 7) ≤
      1 / (4398046511104 * Lm ^ 7) := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hanchor : 128 * LM ^ 2 * w ≤ ‖χ.LFunction (a + I * η)‖ := by
    have hlocalId : 128 * Lm ^ 2 *
        (1 / (4398046511104 * Lm ^ 9)) =
        128 * (1 / (4398046511104 * Lm ^ 7)) := by
      field_simp [ne_of_gt hLm]
    have hglobalId : 128 * LM ^ 2 * w =
        128 * (1 / (4398046511104 * LM ^ 7)) := by
      dsimp only [w]
      field_simp [ne_of_gt hLM]
    rw [hglobalId]
    calc
      128 * (1 / (4398046511104 * LM ^ 7)) ≤
          128 * (1 / (4398046511104 * Lm ^ 7)) :=
        mul_le_mul_of_nonneg_left hinv7 (by norm_num)
      _ = 128 * Lm ^ 2 * (1 / (4398046511104 * Lm ^ 9)) := hlocalId.symm
      _ ≤ ‖χ.LFunction (a + I * η)‖ := hanchorRaw
  have hσtwo : σ ≤ 2 := by
    dsimp only [dirichletLTwistedSmoothedConductorLogRight] at hσright
    linarith
  have ha_near : 1 - 1 / Real.log m ≤ a := by
    dsimp only [a]
    linarith

  have hderivOnSegment (u : ℝ) (hau : a ≤ u) (huσ : u ≤ σ) :
      ‖deriv χ.LFunction (u + I * η)‖ ≤ 64 * LM ^ 2 := by
    have hd := norm_deriv_LFunction_le_sixtyfour_mul_one_add_log_sq_conductorHeightCutoff
      χ hχ (σ := u) (t := η) (ha_half.trans hau) (huσ.trans hσtwo)
      (by simpa only [m] using ha_near.trans hau)
    calc
      _ ≤ 64 * Lm ^ 2 := by simpa only [Lm, m] using hd
      _ ≤ 64 * LM ^ 2 := by gcongr
  have hderiv : ‖deriv χ.LFunction (σ + I * η)‖ ≤ 64 * LM ^ 2 :=
    hderivOnSegment σ (ha_def ▸ hσleft) le_rfl
  by_cases hbranch : σ ≤ 1 + w / 4
  · have haσ : a ≤ σ := by simpa only [ha_def] using hσleft
    have hdist : σ - a ≤ w / 2 := by dsimp only [a] at *; linarith
    have hdiff : ‖χ.LFunction (σ + I * η) - χ.LFunction (a + I * η)‖ ≤
        64 * LM ^ 2 * (σ - a) := by
      have heq := DirichletLWeakStripDifferenceBound.integral_deriv_LFunction_eq_sub
        χ hχ a σ η
      have heq' : (∫ u in a..σ, deriv χ.LFunction (u + I * η)) =
          χ.LFunction (σ + I * η) - χ.LFunction (a + I * η) := by
        simpa only [mul_comm] using heq
      rw [← heq']
      convert intervalIntegral.norm_integral_le_of_norm_le_const ?_ using 1
      · rw [abs_eq_self.mpr (sub_nonneg.mpr haσ)]
      · intro u hu
        rw [uIoc_of_le haσ, mem_Ioc] at hu
        exact hderivOnSegment u hu.1.le hu.2
    have hdiff' : ‖χ.LFunction (σ + I * η) - χ.LFunction (a + I * η)‖ ≤
        32 * LM ^ 2 * w := by
      calc
        _ ≤ 64 * LM ^ 2 * (σ - a) := hdiff
        _ ≤ 64 * LM ^ 2 * (w / 2) := by gcongr
        _ = 32 * LM ^ 2 * w := by ring
    have hlower : 96 * LM ^ 2 * w ≤ ‖χ.LFunction (σ + I * η)‖ := by
      have htri : ‖χ.LFunction (a + I * η)‖ ≤
          ‖χ.LFunction (σ + I * η) - χ.LFunction (a + I * η)‖ +
            ‖χ.LFunction (σ + I * η)‖ := by
        simpa only [sub_add_cancel, norm_sub_rev] using norm_add_le
          (χ.LFunction (a + I * η) - χ.LFunction (σ + I * η))
          (χ.LFunction (σ + I * η))
      rw [norm_sub_rev] at hdiff'
      nlinarith
    have hden : 0 < 96 * LM ^ 2 * w := by positivity
    rw [norm_div]
    calc
      _ ≤ (64 * LM ^ 2) / (96 * LM ^ 2 * w) :=
        div_le_div₀ (by positivity) hderiv hden hlower
      _ ≤ 2251799813685248 * LM ^ 11 := by
        dsimp only [w]
        field_simp [ne_of_gt hLM]
        nlinarith [one_le_pow₀ hLM.le (n := 11)]
      _ = 2251799813685248 *
          (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 := by rfl
  · have hσthreshold : 1 + w / 4 < σ := lt_of_not_ge hbranch
    have hrhp := norm_dirichletLFunction_ge_sub_one_div χ (t := η)
      (by linarith : 1 < σ)
    have hlower : w / 8 ≤ ‖χ.LFunction (σ + I * η)‖ := by
      have hσpos : 0 < σ := by linarith
      have hratio : w / 8 ≤ (σ - 1) / σ := by
        rw [div_le_div_iff₀ (by norm_num) hσpos]
        nlinarith
      exact hratio.trans hrhp
    have hden : 0 < w / 8 := by positivity
    rw [norm_div]
    calc
      _ ≤ (64 * LM ^ 2) / (w / 8) :=
        div_le_div₀ (by positivity) hderiv hden hlower
      _ = 2251799813685248 * LM ^ 11 := by
        dsimp only [w]
        field_simp [ne_of_gt hLM]
        ring
      _ = 2251799813685248 *
          (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 := by rfl

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DirichLTwistedSmoothedContourNormBounds

open Set Function Filter Complex Real MeasureTheory

namespace AnalyticNumberTheory.LargeSieve

private theorem wu124_conductorLog_parameters_pos
    {q : ℕ} [NeZero q] {T : ℝ} (hT : 3 ≤ T) :
    0 < dirichletLTwistedSmoothedConductorLogLM q T ∧
      0 < dirichletLTwistedSmoothedConductorLogEdgeWidth q T := by
  have hM : 4 ≤ dirichletLTwistedSmoothedConductorLogCutoff q T := by
    simpa only [dirichletLTwistedSmoothedConductorLogCutoff] using
      four_le_dirichletLNonquadraticConductorLogCutoff hT
  have hlog : 0 < Real.log (dirichletLTwistedSmoothedConductorLogCutoff q T : ℝ) :=
    Real.log_pos (by exact_mod_cast
      (show 1 < dirichletLTwistedSmoothedConductorLogCutoff q T by omega))
  have hLM : 0 < dirichletLTwistedSmoothedConductorLogLM q T := by
    dsimp only [dirichletLTwistedSmoothedConductorLogLM]
    linarith
  refine ⟨hLM, ?_⟩
  dsimp only [dirichletLTwistedSmoothedConductorLogEdgeWidth]
  positivity

private theorem wu124_one_half_lt_conductorLogFinalLeft
    {q : ℕ} [NeZero q] {T : ℝ} (hT : 3 ≤ T) :
    (1 / 2 : ℝ) < dirichletLTwistedSmoothedConductorLogFinalLeft q T := by
  have hold := one_half_lt_dirichletLTwistedSmoothedConductorLogLeftEdge
    (q := q) (T := T) hT
  have hw := (wu124_conductorLog_parameters_pos (q := q) hT).2
  have hle : dirichletLTwistedSmoothedConductorLogLeftEdge q T ≤
      dirichletLTwistedSmoothedConductorLogFinalLeft q T := by
    change 1 - dirichletLTwistedSmoothedConductorLogEdgeWidth q T ≤
      1 - dirichletLTwistedSmoothedConductorLogEdgeWidth q T / 4
    linarith
  exact hold.trans_le hle

theorem norm_twistedSmoothedPerron_horizontal_le_of_logDeriv_bound
    {ν : ℝ → ℝ} {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    (hMellin : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 2 →
      ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤ M * (ε * ‖s‖ ^ 2)⁻¹)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a b T t X J : ℝ} (ha : (1 / 2 : ℝ) ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2) (hT : 1 ≤ T) (ht : |t| = T) (hX : 1 ≤ X) (hJ : 0 ≤ J)
    (hlog : ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖deriv χ.LFunction (σ + t * I) / χ.LFunction (σ + t * I)‖ ≤ J) :
    ‖HIntegral (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X) a b t‖ ≤
      4 * M * J * X ^ b / (ε * (1 + T ^ 2)) := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hT0 : 0 < T := by linarith
  have hpoint (σ : ℝ) (hσa : a ≤ σ) (hσb : σ ≤ b) :
      ‖DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X (σ + t * I)‖ ≤
        J * (2 * M / (ε * (1 + T ^ 2))) * X ^ b := by
    have hm := hMellin (σ + t * I) (by simp; linarith) (by simp; exact hσb.trans hb)
    have hnormsq : T ^ 2 ≤ ‖(σ : ℂ) + t * I‖ ^ 2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply]
      have ht2 := congrArg (fun u : ℝ => u ^ 2) ht
      rw [sq_abs] at ht2
      nlinarith [sq_nonneg σ]
    have hinvDen : (T ^ 2)⁻¹ ≤ 2 * (1 + T ^ 2)⁻¹ := by
      rw [show (T ^ 2)⁻¹ = 1 / T ^ 2 by rw [one_div],
        show 2 * (1 + T ^ 2)⁻¹ = 2 / (1 + T ^ 2) by rw [div_eq_mul_inv]]
      rw [div_le_div_iff₀ (sq_pos_of_pos hT0) (by positivity)]
      nlinarith [sq_nonneg T]
    have hm' : ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I)‖ ≤
        2 * M / (ε * (1 + T ^ 2)) := by
      calc
        _ ≤ M * (ε * ‖(σ : ℂ) + t * I‖ ^ 2)⁻¹ := hm
        _ ≤ M * (2 / (ε * (1 + T ^ 2))) := by
          gcongr
          rw [mul_inv_rev]
          calc
            (‖(σ : ℂ) + t * I‖ ^ 2)⁻¹ * ε⁻¹ ≤
                (2 * (1 + T ^ 2)⁻¹) * ε⁻¹ := by
              gcongr
              exact (inv_anti₀ (sq_pos_of_pos hT0) hnormsq).trans hinvDen
            _ = 2 / (ε * (1 + T ^ 2)) := by field_simp [hε.ne']
        _ = 2 * M / (ε * (1 + T ^ 2)) := by ring
    have hXnorm : ‖(X : ℂ) ^ ((σ : ℂ) + t * I)‖ = X ^ σ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]
      simp
    have hXpow : X ^ σ ≤ X ^ b := Real.rpow_le_rpow_of_exponent_le hX hσb
    have hlog' : ‖-deriv χ.LFunction (σ + t * I) / χ.LFunction (σ + t * I)‖ ≤ J := by
      simpa only [neg_div, norm_neg] using hlog σ hσa hσb
    dsimp only [DirichletCharacter.twistedSmoothedPerronIntegrand]
    rw [norm_mul, norm_mul, hXnorm]
    calc
      _ ≤ J * (2 * M / (ε * (1 + T ^ 2))) * X ^ σ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hlog' hm' (norm_nonneg _) hJ) (Real.rpow_nonneg hX0.le _)
      _ ≤ _ := by gcongr
  rw [HIntegral]
  calc
    _ ≤ (J * (2 * M / (ε * (1 + T ^ 2))) * X ^ b) * |b - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro σ hσ
      rw [uIoc_of_le hab] at hσ
      exact hpoint σ hσ.1.le hσ.2
    _ ≤ (J * (2 * M / (ε * (1 + T ^ 2))) * X ^ b) * 2 := by
      have hlen : |b - a| ≤ 2 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hab)]
        linarith
      gcongr
    _ = _ := by ring

theorem exists_dirichletLTwistedSmoothedContourNormBounds
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : support ν ⊆ Icc (1 / 2) 2) :
    ∃ C > 0, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      {T d ε X : ℝ}, χ ^ 2 ≠ 1 → 3 ≤ T → 0 < d → d ≤ 1 →
      0 < ε → ε < 1 → 1 ≤ X →
      ‖VIntegral (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X)
          (dirichletLTwistedSmoothedConductorLogFinalLeft q T) (-T) T‖ ≤
        C * T * (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 *
          X ^ (dirichletLTwistedSmoothedConductorLogFinalLeft q T) / ε ∧
      ‖HIntegral (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X)
          (dirichletLTwistedSmoothedConductorLogFinalLeft q T)
          (dirichletLTwistedSmoothedConductorLogRight d) T‖ ≤
        C * (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 * X ^ (1 + d) /
          (ε * (1 + T ^ 2)) ∧
      ‖HIntegral (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X)
          (dirichletLTwistedSmoothedConductorLogFinalLeft q T)
          (dirichletLTwistedSmoothedConductorLogRight d) (-T)‖ ≤
        C * (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 * X ^ (1 + d) /
          (ε * (1 + T ^ 2)) := by
  obtain ⟨A, hA, hMellin⟩ := MellinOfSmooth1b diffν suppν
  refine ⟨36028797018963968 * A, by positivity, ?_⟩
  intro q _ χ T d ε X hχsq hT hd hd1 hε hε1 hX
  let LM := dirichletLTwistedSmoothedConductorLogLM q T
  let a := dirichletLTwistedSmoothedConductorLogFinalLeft q T
  let b := dirichletLTwistedSmoothedConductorLogRight d
  obtain ⟨hLM, hwidth⟩ := wu124_conductorLog_parameters_pos (q := q) hT
  change 0 < LM at hLM
  have ha : (1 / 2 : ℝ) < a := by
    simpa only [a] using wu124_one_half_lt_conductorLogFinalLeft (q := q) hT
  have hab : a ≤ b := by
    dsimp only [a, b, dirichletLTwistedSmoothedConductorLogFinalLeft,
      dirichletLTwistedSmoothedConductorLogRight]
    linarith
  have hb2 : b ≤ 2 := by
    simp only [b, dirichletLTwistedSmoothedConductorLogRight]
    linarith
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have verticalPoint (t : ℝ) (ht : |t| ≤ T) :
      ‖DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X (a + t * I)‖ ≤
        2251799813685248 * LM ^ 11 * (4 * A / ε) * X ^ a := by
    have hlog := norm_logDeriv_LFunction_le_on_conductorLogEdgeRectangle
      χ hχsq hT hd hd1 ht (le_refl a) hab
    have hm := hMellin (1 / 2) (by norm_num) (a + t * I)
      (by simp; norm_num at ha ⊢; exact ha.le)
      (by simp; exact (hab.trans hb2)) ε hε hε1
    have hnormsq : (1 / 4 : ℝ) ≤ ‖(a : ℂ) + t * I‖ ^ 2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply]
      nlinarith [sq_nonneg t]
    have hinv : (ε * ‖(a : ℂ) + t * I‖ ^ 2)⁻¹ ≤ 4 / ε := by
      rw [mul_inv_rev]
      have hi : (‖(a : ℂ) + t * I‖ ^ 2)⁻¹ ≤ (4 : ℝ) := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hnormsq
        norm_num at this ⊢
        exact this
      calc
        (‖(a : ℂ) + t * I‖ ^ 2)⁻¹ * ε⁻¹ ≤ 4 * ε⁻¹ :=
          mul_le_mul_of_nonneg_right hi (inv_nonneg.mpr hε.le)
        _ = 4 / ε := by rw [div_eq_mul_inv]
    have hm' : ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (a + t * I)‖ ≤ 4 * A / ε := by
      calc
        _ ≤ A * (ε * ‖(a : ℂ) + t * I‖ ^ 2)⁻¹ := hm
        _ ≤ A * (4 / ε) := mul_le_mul_of_nonneg_left hinv hA.le
        _ = 4 * A / ε := by ring
    have hXnorm : ‖(X : ℂ) ^ ((a : ℂ) + t * I)‖ = X ^ a := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]
      simp
    have hlog' :
        ‖-deriv χ.LFunction (a + t * I) / χ.LFunction (a + t * I)‖ ≤
          2251799813685248 * LM ^ 11 := by
      simpa only [neg_div, norm_neg, LM, mul_comm] using hlog
    dsimp only [DirichletCharacter.twistedSmoothedPerronIntegrand]
    rw [norm_mul, norm_mul, hXnorm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hlog' hm' (norm_nonneg _) (by positivity)) (Real.rpow_nonneg hX0.le _)
  have hvertical :
      ‖VIntegral (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X)
          a (-T) T‖ ≤
        (36028797018963968 * A) * T * LM ^ 11 * X ^ a / ε := by
    rw [VIntegral, norm_smul, norm_I, one_mul]
    calc
      ‖∫ t in -T..T,
          DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X (a + t * I)‖
          ≤ (2251799813685248 * LM ^ 11 * (4 * A / ε) * X ^ a) *
              |T - (-T)| := by
            apply intervalIntegral.norm_integral_le_of_norm_le_const
            intro t ht
            rw [uIoc_of_le (by linarith)] at ht
            apply verticalPoint t
            rw [abs_le]
            exact ⟨ht.1.le, ht.2⟩
      _ ≤ (36028797018963968 * A) * T * LM ^ 11 * X ^ a / ε := by
        rw [abs_of_nonneg (by linarith)]
        field_simp [hε.ne']
        nlinarith [Real.rpow_nonneg hX0.le a, pow_pos hLM 11]
  have horizontalBound (η : ℝ) (hη : |η| ≤ T) (hηsq : η ^ 2 = T ^ 2) :
      ‖HIntegral (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X)
          a b η‖ ≤
        (36028797018963968 * A) * LM ^ 11 * X ^ (1 + d) /
          (ε * (1 + T ^ 2)) := by
    have ht : |η| = T := by
      nlinarith [sq_abs η, abs_nonneg η]
    have hbound := norm_twistedSmoothedPerron_horizontal_le_of_logDeriv_bound hA.le hε
      (fun s hs hs2 => hMellin (1 / 2) (by norm_num) s hs hs2 ε hε hε1)
      χ ha.le hab hb2 (by linarith) ht hX
      (show 0 ≤ 2251799813685248 * LM ^ 11 by positivity)
      (fun σ hσa hσb => by
        simpa only [LM, mul_comm] using
          norm_logDeriv_LFunction_le_on_conductorLogEdgeRectangle
            χ hχsq hT hd hd1 hη hσa hσb)
    calc
      _ ≤ 4 * A * (2251799813685248 * LM ^ 11) * X ^ b /
          (ε * (1 + T ^ 2)) := hbound
      _ ≤ _ := by
        dsimp only [b, dirichletLTwistedSmoothedConductorLogRight]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [mul_nonneg (mul_nonneg hA.le (pow_nonneg hLM.le 11))
          (Real.rpow_nonneg hX0.le (1 + d))]
  simpa only [a, b, LM] using
    ⟨hvertical, horizontalBound T (by simp [abs_of_nonneg hT0.le]) (by rfl),
      horizontalBound (-T) (by rw [abs_neg, abs_of_nonneg hT0.le]) (by ring)⟩

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticHarmonicTruncation

open Complex Finset

namespace DirichletCharacter

open DirichletLAbelWeightVariation DirichletLConditionalValueSeries

variable {q : ℕ} [NeZero q]

noncomputable def quadraticHarmonicTruncation
    (χ : DirichletCharacter ℂ q) (m : ℕ) : ℝ :=
  (∑ n ∈ range m, cpowWeight (1 : ℂ) n * χ n).re

theorem norm_LFunction_one_sub_harmonic_sum_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {m : ℕ} (hm : 1 ≤ m) :
    ‖χ.LFunction 1 - ∑ n ∈ range m, cpowWeight (1 : ℂ) n * χ n‖ ≤
      2 * (q : ℝ) / (m : ℝ) := by
  have htail := norm_orderedValueSeries_sub_sum_range_le
    χ hχ (1 : ℂ) (by norm_num) hm
  rw [orderedValueSeries_eq_LFunction_of_re_pos χ hχ (1 : ℂ) (by norm_num)] at htail
  calc
    _ ≤ (q : ℝ) * ((m : ℝ)⁻¹ + (m : ℝ)⁻¹) := by
      simpa [Real.rpow_neg_one] using htail
    _ = 2 * (q : ℝ) / (m : ℝ) := by
      rw [div_eq_mul_inv]
      ring

theorem abs_LFunction_one_re_sub_quadraticHarmonicTruncation_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    |(χ.LFunction 1).re - quadraticHarmonicTruncation χ m| ≤
      2 * (q : ℝ) / (m : ℝ) := by
  have hnorm := norm_LFunction_one_sub_harmonic_sum_le χ hχ hm
  have hre := Complex.abs_re_le_norm
    (χ.LFunction 1 - ∑ n ∈ range m, cpowWeight (1 : ℂ) n * χ n)
  have hre' :
      |(χ.LFunction 1).re - quadraticHarmonicTruncation χ m| ≤
        ‖χ.LFunction 1 - ∑ n ∈ range m, cpowWeight (1 : ℂ) n * χ n‖ := by
    simpa [quadraticHarmonicTruncation] using hre
  exact hre'.trans hnorm

end DirichletCharacter

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DirichLTwistedSmoothedRightTailQuantitative

open Set Function Filter Complex Real MeasureTheory

open ArithmeticFunction (vonMangoldt)

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

noncomputable def twistedVonMangoldtRightMajorant
    (χ : DirichletCharacter ℂ q) (δ t : ℝ) : ℝ :=
  ∑' n : ℕ,
    ‖twistedVonMangoldtCoeff χ n /
      (n : ℂ) ^ ((1 + δ : ℝ) + t * I)‖

omit [NeZero q] in

theorem twistedVonMangoldtRightMajorant_le
    (χ : DirichletCharacter ℂ q) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ) :
    twistedVonMangoldtRightMajorant χ δ t ≤ 6 * (1 + δ⁻¹ ^ 2) := by
  let s : ℂ := (1 + δ : ℝ) + t * I
  have hs : 1 < s.re := by simp [s]; linarith
  have hright : Summable (fun n : ℕ =>
      (2 / δ) * (n : ℝ) ^ (-(1 + δ / 2))) := by
    apply Summable.mul_left
    exact Real.summable_nat_rpow.mpr (by linarith)
  have hterm (n : ℕ) :
      ‖twistedVonMangoldtCoeff χ n / (n : ℂ) ^ s‖ ≤
        (2 / δ) * (n : ℝ) ^ (-(1 + δ / 2)) := by
    by_cases hn : n = 0
    · subst n
      rw [show twistedVonMangoldtCoeff χ 0 = 0 by
        simp [twistedVonMangoldtCoeff]]
      simp only [zero_div, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hlog := Real.log_natCast_le_rpow_div n (show 0 < δ / 2 by positivity)
    have hΛlog : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    have hpow :
        (n : ℝ) ^ (δ / 2) / (δ / 2) / (n : ℝ) ^ (1 + δ) =
          (2 / δ) * (n : ℝ) ^ (-(1 + δ / 2)) := by
      calc
        (n : ℝ) ^ (δ / 2) / (δ / 2) / (n : ℝ) ^ (1 + δ) =
            (2 / δ) * ((n : ℝ) ^ (δ / 2) / (n : ℝ) ^ (1 + δ)) := by
              field_simp [hδ.ne']
        _ = (2 / δ) * (n : ℝ) ^ (δ / 2 - (1 + δ)) := by
              rw [Real.rpow_sub hnpos]
        _ = _ := by congr 2; ring
    rw [norm_div, twistedVonMangoldtCoeff, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_re_ne_zero n]
    · simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      calc
        ArithmeticFunction.vonMangoldt n * ‖χ n‖ / (n : ℝ) ^ (1 + δ) ≤
            ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + δ) := by
              exact div_le_div_of_nonneg_right
                (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
                  (norm_le_one χ n)) (Real.rpow_nonneg hnpos.le _)
        _ ≤ Real.log n / (n : ℝ) ^ (1 + δ) := by gcongr
        _ ≤ ((n : ℝ) ^ (δ / 2) / (δ / 2)) / (n : ℝ) ^ (1 + δ) := by
              gcongr
        _ = _ := hpow
    · simp [s]
      linarith
  have hleft : Summable (fun n : ℕ =>
      ‖twistedVonMangoldtCoeff χ n / (n : ℂ) ^ s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hright
  have hseries : twistedVonMangoldtRightMajorant χ δ t ≤
      (2 / δ) * (1 + 1 / ((1 + δ / 2) - 1)) := by
    unfold twistedVonMangoldtRightMajorant
    change (∑' n : ℕ, ‖twistedVonMangoldtCoeff χ n / (n : ℂ) ^ s‖) ≤ _
    calc
      _ ≤ ∑' n : ℕ, (2 / δ) * (n : ℝ) ^ (-(1 + δ / 2)) :=
        hleft.tsum_le_tsum hterm hright
      _ = (2 / δ) * ∑' n : ℕ, (n : ℝ) ^ (-(1 + δ / 2)) :=
        tsum_mul_left
      _ ≤ (2 / δ) * (1 + 1 / ((1 + δ / 2) - 1)) := by
        gcongr
        exact AnalyticNumberTheory.LargeSieve.tsum_nat_rpow_neg_le
          (1 + δ / 2) (by linarith)
  calc
    twistedVonMangoldtRightMajorant χ δ t
        ≤ (2 / δ) * (1 + 1 / ((1 + δ / 2) - 1)) := hseries
    _ = 2 / δ + 4 / δ ^ 2 := by field_simp [hδ.ne']; ring
    _ ≤ 6 * (1 + δ⁻¹ ^ 2) := by
      have hinv : 1 ≤ δ⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hδ]
        simpa using hδ1
      have hinv0 : 0 ≤ δ⁻¹ := le_of_lt (inv_pos.mpr hδ)
      have hdivsq : 4 / δ ^ 2 = 4 * δ⁻¹ ^ 2 := by
        field_simp [hδ.ne']
      rw [div_eq_mul_inv, hdivsq]
      nlinarith [sq_nonneg (δ⁻¹ - 1)]

private theorem wu60_integral_right_inv_one_add_sq_le_inv
    {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in Ici T, (1 + t ^ 2)⁻¹ ≤ T⁻¹ := by
  rw [integral_Ici_eq_integral_Ioi]
  have hmono : ∀ᵐ t ∂volume.restrict (Ioi T),
      (1 + t ^ 2)⁻¹ ≤ t ^ (-2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := (lt_of_lt_of_le zero_lt_one hT).trans ht
    rw [Real.rpow_neg (le_of_lt ht0), Real.rpow_two]
    exact inv_anti₀ (sq_pos_of_pos ht0) (by nlinarith)
  calc
    ∫ t in Ioi T, (1 + t ^ 2)⁻¹ ≤ ∫ t in Ioi T, t ^ (-2 : ℝ) := by
      refine integral_mono_ae integrable_inv_one_add_sq.integrableOn
        (integrableOn_Ioi_rpow_of_lt (by norm_num) (lt_of_lt_of_le zero_lt_one hT)) hmono
    _ = T⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) (lt_of_lt_of_le zero_lt_one hT)]
      norm_num [Real.rpow_neg_one]

private theorem wu60_integral_left_inv_one_add_sq_le_inv
    {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in Iic (-T), (1 + t ^ 2)⁻¹ ≤ T⁻¹ := by
  calc
    ∫ t in Iic (-T), (1 + t ^ 2)⁻¹ =
        ∫ t in Ioi T, (1 + t ^ 2)⁻¹ := by
          rw [integral_Iic_inv_one_add_sq, integral_Ioi_inv_one_add_sq,
            Real.arctan_neg]
          ring
    _ ≤ T⁻¹ := by
      simpa [integral_Ici_eq_integral_Ioi] using
        wu60_integral_right_inv_one_add_sq_le_inv hT

theorem twistedSmoothedPerron_right_tails_quantitative
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) :
    ∃ c > 0, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      {δ ε X T : ℝ}, 0 < δ → δ ≤ 1 → 0 < ε → ε < 1 → 0 < X → 1 ≤ T →
      ‖∫ t in Iic (-T),
          twistedSmoothedPerronIntegrand χ ν ε X (((1 + δ : ℝ) : ℂ) + t * I)‖ ≤
          c * X ^ (1 + δ) * (1 + δ⁻¹ ^ 2) / (ε * T) ∧
      ‖∫ t in Ici T,
          twistedSmoothedPerronIntegrand χ ν ε X (((1 + δ : ℝ) : ℂ) + t * I)‖ ≤
          c * X ^ (1 + δ) * (1 + δ⁻¹ ^ 2) / (ε * T) := by
  obtain ⟨C, Cpos, hC⟩ := MellinOfSmooth1b diffν suppν
  refine ⟨6 * C, by positivity, ?_⟩
  intro q _ χ δ ε X T hδ hδ1 hε hε1 hX hT
  have hσ : 1 < 1 + δ := by linarith
  have hσ2 : 1 + δ ≤ 2 := by linarith
  let f : ℝ → ℂ := fun t =>
    twistedSmoothedPerronIntegrand χ ν ε X (((1 + δ : ℝ) : ℂ) + t * I)
  let g : ℝ → ℝ := fun t =>
    6 * (1 + δ⁻¹ ^ 2) * C / ε * X ^ (1 + δ) * (1 + t ^ 2)⁻¹
  have hf : Integrable f := by
    simpa only [f] using
      (twistedSmoothedPerronIntegrand_integrable_right (q := q) (σ := 1 + δ)
        (X := X) (ε := ε) χ diffν νpos suppν mass_one hX hε hε1 hσ hσ2)
  have hg : Integrable g := by
    dsimp [g]
    exact integrable_inv_one_add_sq.const_mul _
  have hpoint (t : ℝ) : ‖f t‖ ≤ g t := by
    have hsre : 1 < (((1 + δ : ℝ) : ℂ) + t * I).re := by simp; linarith
    have hsum : Summable (fun n : ℕ =>
        twistedVonMangoldtCoeff χ n /
          (n : ℂ) ^ (((1 + δ : ℝ) : ℂ) + t * I)) := by
      have h := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hsre
      rw [LSeriesSummable] at h
      convert h using 1
      ext n
      by_cases hn : n = 0
      · simp [LSeries.term, twistedVonMangoldtCoeff, hn]
      · simp [LSeries.term, twistedVonMangoldtCoeff, hn, mul_comm]
    have hseries := norm_tsum_le_tsum_norm hsum.norm
    have hmellin := hC ((1 + δ) / 2) (by positivity)
      (((1 + δ : ℝ) : ℂ) + t * I) (by simp; linarith) (by simp; linarith)
      ε hε hε1
    have hmaj := twistedVonMangoldtRightMajorant_le χ hδ hδ1 t
    dsimp [f, g, twistedSmoothedPerronIntegrand]
    rw [neg_logDeriv_LFunction_eq_tsum_twistedVonMangoldtCoeff χ hsre,
      norm_mul, norm_mul]
    have hseries' :
        ‖∑' n : ℕ, twistedVonMangoldtCoeff χ n /
          (n : ℂ) ^ (((1 + δ : ℝ) : ℂ) + t * I)‖ ≤
          twistedVonMangoldtRightMajorant χ δ t := by
      simpa [twistedVonMangoldtRightMajorant] using hseries
    have hmajor0 : 0 ≤ twistedVonMangoldtRightMajorant χ δ t :=
      tsum_nonneg fun _ => norm_nonneg _
    have hmellinR0 :
        0 ≤ C * (ε * ‖(((1 + δ : ℝ) : ℂ) + t * I)‖ ^ 2)⁻¹ := by positivity
    have hXnorm :
        ‖(X : ℂ) ^ (((1 + δ : ℝ) : ℂ) + t * I)‖ = X ^ (1 + δ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]
      simp
    have hXpow0 : 0 ≤ X ^ (1 + δ) := Real.rpow_nonneg hX.le _
    have hfirst :
        ‖∑' n : ℕ, twistedVonMangoldtCoeff χ n /
          (n : ℂ) ^ (((1 + δ : ℝ) : ℂ) + t * I)‖ *
            ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (((1 + δ : ℝ) : ℂ) + t * I)‖ ≤
          twistedVonMangoldtRightMajorant χ δ t *
            (C * (ε * ‖(((1 + δ : ℝ) : ℂ) + t * I)‖ ^ 2)⁻¹) := by
      calc
        _ ≤ twistedVonMangoldtRightMajorant χ δ t *
            ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (((1 + δ : ℝ) : ℂ) + t * I)‖ :=
          mul_le_mul_of_nonneg_right hseries' (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hmellin hmajor0
    have hnormsq : 1 + t ^ 2 ≤ ‖(((1 + δ : ℝ) : ℂ) + t * I)‖ ^ 2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply]
      nlinarith
    have hinvnorm :
        (ε * ‖(((1 + δ : ℝ) : ℂ) + t * I)‖ ^ 2)⁻¹ ≤
          ε⁻¹ * (1 + t ^ 2)⁻¹ := by
      rw [mul_inv_rev]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right
        (inv_anti₀ (by nlinarith [sq_nonneg t]) hnormsq) (inv_nonneg.mpr hε.le)
    calc
      ‖∑' n : ℕ, twistedVonMangoldtCoeff χ n /
          (n : ℂ) ^ (((1 + δ : ℝ) : ℂ) + t * I)‖ *
            ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (((1 + δ : ℝ) : ℂ) + t * I)‖ *
              ‖(X : ℂ) ^ (((1 + δ : ℝ) : ℂ) + t * I)‖
          ≤ (twistedVonMangoldtRightMajorant χ δ t *
            (C * (ε * ‖(((1 + δ : ℝ) : ℂ) + t * I)‖ ^ 2)⁻¹)) *
              X ^ (1 + δ) := by rw [← hXnorm]; gcongr
      _ ≤ (6 * (1 + δ⁻¹ ^ 2) *
            (C * (ε * ‖(((1 + δ : ℝ) : ℂ) + t * I)‖ ^ 2)⁻¹)) *
              X ^ (1 + δ) := by
                gcongr
      _ ≤ (6 * (1 + δ⁻¹ ^ 2) * (C * (ε⁻¹ * (1 + t ^ 2)⁻¹))) *
              X ^ (1 + δ) := by
                gcongr
      _ = 6 * (1 + δ⁻¹ ^ 2) * C / ε * X ^ (1 + δ) * (1 + t ^ 2)⁻¹ := by
        ring
  have htail (s : Set ℝ)
      (hdecay : ∫ t in s, (1 + t ^ 2)⁻¹ ≤ T⁻¹) :
      ‖∫ t in s, f t‖ ≤ 6 * C * X ^ (1 + δ) * (1 + δ⁻¹ ^ 2) / (ε * T) := by
    calc
      ‖∫ t in s, f t‖ ≤ ∫ t in s, ‖f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in s, g t :=
        integral_mono_ae hf.norm.integrableOn hg.integrableOn (Filter.Eventually.of_forall hpoint)
      _ = (6 * (1 + δ⁻¹ ^ 2) * C / ε * X ^ (1 + δ)) *
          ∫ t in s, (1 + t ^ 2)⁻¹ := by
        dsimp only [g]
        rw [integral_const_mul]
      _ ≤ (6 * (1 + δ⁻¹ ^ 2) * C / ε * X ^ (1 + δ)) * T⁻¹ :=
        mul_le_mul_of_nonneg_left hdecay (by positivity)
      _ = _ := by ring
  exact ⟨htail (Iic (-T)) (wu60_integral_left_inv_one_add_sq_le_inv hT),
    htail (Ici T) (wu60_integral_right_inv_one_add_sq_le_inv hT)⟩

end DirichletCharacter

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DirichLTwistedSmoothedNonquadraticErrorAssembly

open Set Function Filter Complex Real MeasureTheory

namespace AnalyticNumberTheory.LargeSieve

theorem integral_lower_middle_upper
    (f : ℝ → ℂ) {T : ℝ} (hf : Integrable f) (hT : 0 ≤ T) :
    (∫ t in Iic (-T), f t) + (∫ t in Ioc (-T) T, f t) +
        (∫ t in Ici T, f t) = ∫ t, f t := by
  have h₁ := integral_add_compl (μ := volume) (s := Iic (-T)) measurableSet_Iic hf
  have h₂ := integral_add_compl (μ := volume.restrict (Ioi (-T)))
    (s := Iic T) measurableSet_Iic hf.integrableOn
  rw [integral_Ici_eq_integral_Ioi]
  simp only [compl_Iic] at h₁ h₂
  have hi : Iic T ∩ Ioi (-T) = Ioc (-T) T := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_Ioc]
    tauto
  have hc : Ioi T ∩ Ioi (-T) = Ioi T := by
    ext x
    simp only [mem_inter_iff, mem_Ioi]
    constructor
    · exact fun hx => hx.1
    · intro hx
      exact ⟨hx, by linarith⟩
  rw [Measure.restrict_restrict measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Ioi] at h₂
  rw [hi, hc] at h₂
  linear_combination h₁ + h₂

theorem norm_verticalIntegral'_le_of_finite_contour_bounds
    (F : ℂ → ℂ) {a b T Vl Hu Hl Tl Tu : ℝ} (hT : 0 ≤ T)
    (hf : Integrable (fun t : ℝ => F ((b : ℂ) + t * I)))
    (hshift : VIntegral F b (-T) T - VIntegral F a (-T) T =
      HIntegral F a b T - HIntegral F a b (-T))
    (hleft : ‖VIntegral F a (-T) T‖ ≤ Vl)
    (htop : ‖HIntegral F a b T‖ ≤ Hu)
    (hbottom : ‖HIntegral F a b (-T)‖ ≤ Hl)
    (htlow : ‖∫ t in Iic (-T), F ((b : ℂ) + t * I)‖ ≤ Tl)
    (htupper : ‖∫ t in Ici T, F ((b : ℂ) + t * I)‖ ≤ Tu) :
    ‖VerticalIntegral' F b‖ ≤ Tl + (Vl + Hu + Hl) + Tu := by
  have hsplit := integral_lower_middle_upper
    (fun t : ℝ => F ((b : ℂ) + t * I)) hf hT
  have hmid :
      ‖∫ t in Ioc (-T) T, F ((b : ℂ) + t * I)‖ =
        ‖VIntegral F b (-T) T‖ := by
    rw [VIntegral, norm_smul, norm_I, one_mul,
      intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hv : ‖VIntegral F b (-T) T‖ ≤ Vl + Hu + Hl := by
    have heq : VIntegral F b (-T) T =
        VIntegral F a (-T) T + HIntegral F a b T - HIntegral F a b (-T) := by
      linear_combination hshift
    rw [heq]
    exact ((norm_sub_le _ _).trans
      (add_le_add (norm_add_le _ _) (le_refl _))).trans
        (add_le_add (add_le_add hleft htop) hbottom)
  have hfull : ‖∫ t : ℝ, F ((b : ℂ) + t * I)‖ ≤ Tl + (Vl + Hu + Hl) + Tu := by
    rw [← hsplit]
    calc
      _ ≤ ‖∫ t in Iic (-T), F ((b : ℂ) + t * I)‖ +
          ‖∫ t in Ioc (-T) T, F ((b : ℂ) + t * I)‖ +
          ‖∫ t in Ici T, F ((b : ℂ) + t * I)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
      _ ≤ _ := by
        rw [hmid]
        exact add_le_add (add_le_add htlow hv) htupper
  have hnorm : ‖(1 / (2 * (Real.pi : ℂ) * I) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, norm_I]
    norm_num
    have hinv : Real.pi⁻¹ ≤ 1 :=
      (inv_le_one₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three])
    nlinarith [inv_nonneg.mpr Real.pi_pos.le]
  have hnormalized : ‖VerticalIntegral' F b‖ ≤
      ‖∫ t : ℝ, F ((b : ℂ) + t * I)‖ := by
    rw [VerticalIntegral', VerticalIntegral, norm_smul, norm_smul, norm_I, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hnorm
  exact hnormalized.trans hfull

theorem exists_dirichletLTwistedSmoothedNonquadraticErrorAssembly
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) :
    ∃ K > 0, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      {T d ε X : ℝ}, χ ^ 2 ≠ 1 → 3 ≤ T → 0 < d → d ≤ 1 →
      0 < ε → ε < 1 → 1 ≤ X →
      ‖DirichletCharacter.twistedSmoothedPsi χ ν ε X‖ ≤
        K * (T * (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 *
              X ^ (dirichletLTwistedSmoothedConductorLogFinalLeft q T) / ε +
          (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 * X ^ (1 + d) /
              (ε * (1 + T ^ 2)) +
          X ^ (1 + d) * (1 + d⁻¹ ^ 2) / (ε * T)) := by
  obtain ⟨C, hC, hcontour⟩ :=
    exists_dirichletLTwistedSmoothedContourNormBounds diffν suppν
  obtain ⟨c, hc, htails⟩ :=
    DirichletCharacter.twistedSmoothedPerron_right_tails_quantitative
      diffν νpos suppν mass_one
  refine ⟨2 * (C + c), by positivity, ?_⟩
  intro q _ χ T d ε X hχsq hT hd hd1 hε hε1 hX
  let F := DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X
  let a := dirichletLTwistedSmoothedConductorLogFinalLeft q T
  let b := dirichletLTwistedSmoothedConductorLogRight d
  let LM := dirichletLTwistedSmoothedConductorLogLM q T
  let A := T * LM ^ 11 * X ^ a / ε
  let B := LM ^ 11 * X ^ (1 + d) / (ε * (1 + T ^ 2))
  let D := X ^ (1 + d) * (1 + d⁻¹ ^ 2) / (ε * T)
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hT1 : 1 ≤ T := by linarith

  have hf : Integrable (fun t : ℝ => F ((b : ℂ) + t * I)) := by
    simpa only [F, b, dirichletLTwistedSmoothedConductorLogRight] using
      (DirichletCharacter.twistedSmoothedPerronIntegrand_integrable_right
        (q := q) (σ := 1 + d) (X := X) (ε := ε) χ diffν νpos suppν mass_one
        hX0 hε hε1 (by linarith) (by linarith))
  have hp := DirichletCharacter.twistedSmoothedPerron χ diffν νpos suppν mass_one
    hX0 hε hε1 (σ := 1 + d) (by linarith) (by linarith)
  have ht := htails χ hd hd1 hε hε1 hX0 hT1
  have hct := hcontour χ hχsq hT hd hd1 hε hε1 hX
  have hshift := dirichletLTwistedSmoothedPerron_conductorLogEdgeFiniteContourIdentity
    χ hχsq hT hd hd1 diffν νpos suppν mass_one hX0 hε hε1
  have htlow : ‖∫ t in Iic (-T), F ((b : ℂ) + t * I)‖ ≤ c * D := by
    dsimp only [F, b, D, dirichletLTwistedSmoothedConductorLogRight]
    convert ht.1 using 1
    ring
  have htupper : ‖∫ t in Ici T, F ((b : ℂ) + t * I)‖ ≤ c * D := by
    dsimp only [F, b, D, dirichletLTwistedSmoothedConductorLogRight]
    convert ht.2 using 1
    ring
  have hleft : ‖VIntegral F a (-T) T‖ ≤ C * A := by
    dsimp only [F, a, A, LM]
    convert hct.1 using 1
    ring
  have htop : ‖HIntegral F a b T‖ ≤ C * B := by
    dsimp only [F, a, b, B, LM]
    convert hct.2.1 using 1
    ring
  have hbottom : ‖HIntegral F a b (-T)‖ ≤ C * B := by
    dsimp only [F, a, b, B, LM]
    convert hct.2.2 using 1
    ring
  have hfull := norm_verticalIntegral'_le_of_finite_contour_bounds F hT0.le hf
    hshift hleft htop hbottom htlow htupper
  have hLM0 : 0 < LM := by
    have hM : 4 ≤ dirichletLTwistedSmoothedConductorLogCutoff q T := by
      simpa only [dirichletLTwistedSmoothedConductorLogCutoff] using
        four_le_dirichletLNonquadraticConductorLogCutoff hT
    have hlog : 0 < Real.log (dirichletLTwistedSmoothedConductorLogCutoff q T : ℝ) :=
      Real.log_pos (by exact_mod_cast
        (show 1 < dirichletLTwistedSmoothedConductorLogCutoff q T by omega))
    dsimp only [LM, dirichletLTwistedSmoothedConductorLogLM]
    positivity
  have hA0 : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hD0 : 0 ≤ D := by
    dsimp only [D]
    positivity
  rw [hp]
  change ‖VerticalIntegral' F b‖ ≤ _
  calc
    ‖VerticalIntegral' F b‖ ≤ c * D + (C * A + C * B + C * B) + c * D := hfull
    _ ≤ 2 * (C + c) * (A + B + D) := by
      nlinarith [mul_nonneg hC.le hA0, mul_nonneg hC.le hB0,
        mul_nonneg hC.le hD0, mul_nonneg hc.le hA0,
        mul_nonneg hc.le hB0, mul_nonneg hc.le hD0]
    _ = _ := by rfl

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Normalization

private theorem wu212_wuSubtypeProductNormalization (s : Set ℕ) (f : ℕ → ℝ) :
    (∏' n : s, f n) = ∏' n : ℕ, s.mulIndicator f n :=
  tprod_subtype s f


namespace Wu2008DoubleSieve

open Finset

open MathlibNt.SieveTheory.SingularSeries

open scoped Classical

def OddPrimes : Set ℕ := {p | p.Prime ∧ 2 < p}

private theorem wu212_oddPrime_indicator (p : ℕ) :
    OddPrimes.mulIndicator (fun q : ℕ => 1 - 1 / ((q : ℝ) - 1) ^ 2) p =
      1 + liuBaseDeviation p := by
  by_cases hp : p ∈ OddPrimes
  · rw [Set.mulIndicator_of_mem hp]
    exact (one_add_liuBaseDeviation_eq_baseFactor hp.1 hp.2).symm
  · rw [Set.mulIndicator_of_notMem hp]
    change ¬(p.Prime ∧ 2 < p) at hp
    simp [liuBaseDeviation, hp]

theorem wu_universal_product_eq_liu :
    (∏' p : OddPrimes, (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) = liuUniversalProduct := by
  calc
    _ = ∏' p : ℕ, OddPrimes.mulIndicator
        (fun q : ℕ => (1 : ℝ) - 1 / ((q : ℝ) - 1) ^ 2) p :=
      wu212_wuSubtypeProductNormalization OddPrimes (fun q : ℕ => (1 : ℝ) - 1 / ((q : ℝ) - 1) ^ 2)
    _ = _ := tprod_congr wu212_oddPrime_indicator

theorem oddPrimeDivisors_eq (N : ℕ) (hN : 0 < N) :
    (range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N) =
      N.primeFactors.filter (fun p => 2 < p) := by
  ext p
  simp only [mem_filter, mem_range, Nat.mem_primeFactors]
  constructor
  · rintro ⟨_, hp, hp2, hpdvd⟩
    exact ⟨⟨hp, hpdvd, hN.ne'⟩, hp2⟩
  · rintro ⟨⟨hp, hpdvd, _⟩, hp2⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hN hpdvd), hp, hp2, hpdvd⟩

noncomputable def wuSingularSeries (N : ℕ) : ℝ :=
  (∏' p : OddPrimes, (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) *
    ∏ p ∈ (range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N),
      ((p : ℝ) - 1) / ((p : ℝ) - 2)

theorem wuSingularSeries_eq_liu (N : ℕ) (hN : 0 < N) :
    wuSingularSeries N = liuSingularSeries N := by
  rw [wuSingularSeries, wu_universal_product_eq_liu, oddPrimeDivisors_eq N hN]
  exact mul_comm _ _

theorem wuSingularSeries_pos (N : ℕ) (hN : 0 < N) :
    0 < wuSingularSeries N := by
  rw [wuSingularSeries_eq_liu N hN]
  exact liuSingularSeries_pos N

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthSwitchingCofactor

namespace Wu2008DoubleSieve

open Finset

theorem ninth_cofactor_one_or_prime {N a b r : ℕ}
    (hN : 4 ≤ N) (he : Even N) (ha : a.Prime) (hb : b.Prime)
    (hr : r ∈ sieveCarrier N (a * b) (N * a)
      (Real.sqrt ((N : ℝ) / ((a : ℝ) * b))))
    (hrN : ¬ r ∣ N) (ha2 : ¬ a ^ 2 ∣ N - r) :
    (N - r) / (a * b) = 1 ∨ ((N - r) / (a * b)).Prime := by
  classical
  obtain ⟨hrange, hrp, hd, hs⟩ := mem_filter.mp hr
  have hrle : r ≤ N := by have := mem_range.mp hrange; omega
  have hn : 0 < N - r := complement_pos_of_even hN he hrle hrp
  have hab : 0 < a * b := Nat.mul_pos ha.pos hb.pos
  have hm : 0 < (N - r) / (a * b) := Nat.div_pos (Nat.le_of_dvd hn hd) hab
  by_cases hm1 : (N - r) / (a * b) = 1
  · exact Or.inl hm1
  right
  by_contra hnp
  let q := ((N - r) / (a * b)).minFac
  have hqp : q.Prime := Nat.minFac_prime hm1
  have hqd : q ∣ (N - r) / (a * b) := Nat.minFac_dvd _
  have hqn : q ∣ N - r := by
    rw [← Nat.mul_div_cancel' hd]
    exact hqd.trans (dvd_mul_left _ _)
  have hqN : ¬ q ∣ N := by
    intro h
    have hqr : q ∣ r := by
      have hsub := Nat.dvd_sub h hqn
      simpa only [Nat.sub_sub_self hrle] using hsub
    rcases (Nat.dvd_prime hrp).mp hqr with h1 | heq
    · exact hqp.ne_one h1
    · exact hrN (heq ▸ h)
  have hqa : q ≠ a := by
    intro h
    have had : a ∣ (N - r) / (a * b) := h ▸ hqd
    obtain ⟨k, hk⟩ := had
    apply ha2
    refine ⟨b * k, ?_⟩
    rw [← Nat.mul_div_cancel' hd, hk]
    ring
  have hcop : q.Coprime (N * a) := Nat.coprime_mul_iff_right.mpr
    ⟨(hqp.coprime_iff_not_dvd).mpr hqN, (Nat.coprime_primes hqp ha).mpr hqa⟩
  have hq2 : (q : ℝ) ^ 2 ≤ ((N - r) / (a * b) : ℕ) := by
    exact_mod_cast Nat.minFac_sq_le_self hm hnp
  have habR : 0 < (a : ℝ) * b := by exact_mod_cast hab
  have hmul : ((a : ℝ) * b) * ((N - r) / (a * b) : ℕ) = (N - r : ℕ) := by
    exact_mod_cast Nat.mul_div_cancel' hd
  have hnlt : ((N - r : ℕ) : ℝ) < N := by
    exact_mod_cast Nat.sub_lt (by omega : 0 < N) hrp.pos
  have hmY : (((N - r) / (a * b) : ℕ) : ℝ) < (N : ℝ) / ((a : ℝ) * b) := by
    apply (lt_div_iff₀ habR).mpr
    nlinarith
  have hqY : (q : ℝ) < Real.sqrt ((N : ℝ) / ((a : ℝ) * b)) := by
    have hy := Real.sq_sqrt (div_nonneg (Nat.cast_nonneg N) habR.le)
    have hy0 := Real.sqrt_nonneg ((N : ℝ) / ((a : ℝ) * b))
    by_contra h
    have hle := le_of_not_gt h
    nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  exact hs q hqp hcop hqY hqd

theorem ninth_small_cofactor_complement_le {N a b c : ℕ} {κ : ℝ}
    (hN : 1 < N) (hκ : 1 / 14 ≤ κ)
    (hpair : a * b ^ 2 < N)
    (ha : (a : ℝ) < (N : ℝ) ^ (1 / 2 - 3 * κ))
    (hc : (c : ℝ) < (N : ℝ) ^ (1 / 2 - 3 * κ)) :
    (a : ℝ) * b * c ≤ (N : ℝ) ^ (1 - κ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hu : 0 ≤ (N : ℝ) ^ (1 / 2 - 3 * κ) := Real.rpow_nonneg hN0.le _
  have hc2 : (c : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 2 - 3 * κ)) ^ 2 :=
    (sq_le_sq₀ (Nat.cast_nonneg c) hu).mpr hc.le
  have hac : (a : ℝ) * c ^ 2 ≤ ((N : ℝ) ^ (1 / 2 - 3 * κ)) ^ 3 := by
    calc
      (a : ℝ) * c ^ 2 ≤ (N : ℝ) ^ (1 / 2 - 3 * κ) *
          ((N : ℝ) ^ (1 / 2 - 3 * κ)) ^ 2 :=
        mul_le_mul ha.le hc2 (sq_nonneg _) hu
      _ = _ := by ring
  have hp : (a : ℝ) * b ^ 2 ≤ N := by exact_mod_cast hpair.le
  have hprod : ((a : ℝ) * b * c) ^ 2 ≤
      (N : ℝ) * ((N : ℝ) ^ (1 / 2 - 3 * κ)) ^ 3 := by
    calc
      ((a : ℝ) * b * c) ^ 2 = ((a : ℝ) * c ^ 2) * ((a : ℝ) * b ^ 2) := by ring
      _ ≤ ((N : ℝ) ^ (1 / 2 - 3 * κ)) ^ 3 * N :=
        mul_le_mul hac hp (by positivity) (by positivity)
      _ = _ := by ring
  have hpow : (N : ℝ) * ((N : ℝ) ^ (1 / 2 - 3 * κ)) ^ 3 ≤
      ((N : ℝ) ^ (1 - κ)) ^ 2 := by
    calc
      (N : ℝ) * ((N : ℝ) ^ (1 / 2 - 3 * κ)) ^ 3 =
          (N : ℝ) ^ (1 + (1 / 2 - 3 * κ) * 3) := by
        rw [Real.rpow_add hN0, Real.rpow_one, Real.rpow_mul hN0.le]
        norm_num
      _ ≤ (N : ℝ) ^ ((1 - κ) * 2) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = ((N : ℝ) ^ (1 - κ)) ^ 2 := by
        rw [Real.rpow_mul hN0.le]
        norm_num
  exact (sq_le_sq₀ (by positivity) (Real.rpow_nonneg hN0.le _)).mp
    (hprod.trans hpow)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthSwitchingCountCarriers

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

abbrev NinthLabel := Sigma (fun _ : ℕ × ℕ => ℕ)

noncomputable def ninthPairs (N : ℕ) (w u : ℝ) : Finset (ℕ × ℕ) :=
  (lowerPairs N N w u).filter (fun t => (t.1 : ℝ) < u)

noncomputable def ninthAtoms (N : ℕ) (w u : ℝ) : Finset NinthLabel :=
  (ninthPairs N w u).sigma (fun t =>
    sieveCarrier N (t.1 * t.2) (N * t.1)
      (Real.sqrt ((N : ℝ) / ((t.1 : ℝ) * t.2))))

noncomputable def T9 (N : ℕ) (w u : ℝ) : Finset NinthLabel :=
  (ninthPairs N w u).sigma (fun t =>
    (range (N + 1)).filter (fun c =>
      c.Prime ∧ u ≤ (c : ℝ) ∧ t.1 * t.2 * c < N ∧
        (N - t.1 * t.2 * c).Prime))

theorem mem_T9 {N : ℕ} {w u : ℝ} {x : NinthLabel} :
    x ∈ T9 N w u ↔ x.1 ∈ ninthPairs N w u ∧
      x.2.Prime ∧ u ≤ (x.2 : ℝ) ∧ x.1.1 * x.1.2 * x.2 < N ∧
        (N - x.1.1 * x.1.2 * x.2).Prime := by
  simp only [T9, mem_sigma, mem_filter, mem_range]
  constructor
  · rintro ⟨ht, _, hc⟩
    exact ⟨ht, hc⟩
  · rintro ⟨ht, hc⟩
    obtain ⟨ha, hb, _⟩ :=
      mem_lowerPairs_source.mp (mem_filter.mp ht).1
    have hab : 1 ≤ x.1.1 * x.1.2 := Nat.succ_le_of_lt (Nat.mul_pos ha.pos hb.pos)
    have hcle : x.2 ≤ x.1.1 * x.1.2 * x.2 := by
      simpa only [one_mul] using Nat.mul_le_mul_right x.2 hab
    exact ⟨ht, by omega, hc⟩

def ninthCofactor (N : ℕ) (x : NinthLabel) : ℕ :=
  (N - x.2) / (x.1.1 * x.1.2)

theorem ninthAtoms_card (N : ℕ) (w u : ℝ) :
    ((ninthAtoms N w u).card : ℝ) = (variableS3Main N w u : ℝ) := by
  simp only [ninthAtoms, card_sigma, Nat.cast_sum, variableS3Main,
    sieveCount, Int.cast_sum, Int.cast_natCast, ninthPairs]

theorem mem_ninthAtoms {N : ℕ} {w u : ℝ} {x : NinthLabel} :
    x ∈ ninthAtoms N w u ↔ x.1 ∈ ninthPairs N w u ∧
      x.2 ∈ sieveCarrier N (x.1.1 * x.1.2) (N * x.1.1)
        (Real.sqrt ((N : ℝ) / ((x.1.1 : ℝ) * x.1.2))) := by
  exact mem_sigma

theorem ninthAtom_index {N : ℕ} {w u : ℝ} {x : NinthLabel}
    (hx : x ∈ ninthAtoms N w u) : x.2 ∈ primeIndices N := by
  obtain ⟨hrange, hp, _⟩ := mem_filter.mp (mem_ninthAtoms.mp hx).2
  exact mem_primeIndices.mpr ⟨by have := mem_range.mp hrange; omega, hp⟩

theorem ninthAtom_dvd {N : ℕ} {w u : ℝ} {x : NinthLabel}
    (hx : x ∈ ninthAtoms N w u) : x.1.1 * x.1.2 ∣ N - x.2 :=
  (mem_filter.mp (mem_ninthAtoms.mp hx).2).2.2.1

theorem ninthAtom_mul_cofactor {N : ℕ} {w u : ℝ} {x : NinthLabel}
    (hx : x ∈ ninthAtoms N w u) :
    x.1.1 * x.1.2 * ninthCofactor N x = N - x.2 :=
  Nat.mul_div_cancel' (ninthAtom_dvd hx)

theorem ninthAtom_pair_divisors {N : ℕ} {w u : ℝ} {x : NinthLabel}
    (hx : x ∈ ninthAtoms N w u) (hn : 0 < N - x.2) :
    x.1 ∈ largePrimeDivisors (N - x.2) w ×ˢ largePrimeDivisors (N - x.2) w := by
  obtain ⟨ht, _⟩ := mem_filter.mp (mem_ninthAtoms.mp hx).1
  obtain ⟨ha, hb, _, hwa, _, hab, _⟩ := mem_lowerPairs_source.mp ht
  have hwb : w ≤ (x.1.2 : ℝ) :=
    hwa.trans (by exact_mod_cast hab.le)
  have hd := ninthAtom_dvd hx
  exact mem_product.mpr
    ⟨mem_largePrimeDivisors.mpr
      ⟨ha, (dvd_mul_right _ _).trans hd, Nat.ne_of_gt hn, hwa⟩,
     mem_largePrimeDivisors.mpr
      ⟨hb, (dvd_mul_left _ _).trans hd, Nat.ne_of_gt hn, hwb⟩⟩

theorem ninth_pair_budget {N n : ℕ} {k : ℝ}
    (hN : 1 < N) (hn : 0 < n) (hnN : n ≤ N) (hk : 0 < k) :
    ((largePrimeDivisors n ((N : ℝ) ^ k) ×ˢ
      largePrimeDivisors n ((N : ℝ) ^ k)).card : ℝ) ≤ 1 / k ^ 2 := by
  have h := largePrimeDivisors_card_le_inv hN hn hnN hk
  rw [card_product, Nat.cast_mul, ← pow_two]
  simpa only [div_pow, one_pow] using
    pow_le_pow_left₀ (Nat.cast_nonneg _) h 2

theorem ninth_atoms_card_le_indices {N : ℕ} {k u : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hk : 0 < k)
    {A : Finset NinthLabel} (hA : A ⊆ ninthAtoms N ((N : ℝ) ^ k) u)
    {S : Finset ℕ} (hS : S ⊆ primeIndices N)
    (hindex : ∀ x ∈ A, x.2 ∈ S) :
    (A.card : ℝ) ≤ (1 / k ^ 2) * S.card := by
  let F := fun r => largePrimeDivisors (N - r) ((N : ℝ) ^ k)
  have hinj : A.card ≤ (S.sigma (fun r => F r ×ˢ F r)).card := by
    apply card_le_card_of_injOn (fun x : NinthLabel =>
      (⟨x.2, x.1⟩ : Sigma (fun _ : ℕ => ℕ × ℕ)))
    · intro x hx
      have hr := mem_primeIndices.mp (ninthAtom_index (hA hx))
      exact mem_sigma.mpr ⟨hindex x hx,
        ninthAtom_pair_divisors (hA hx) (complement_pos_of_even hN he hr.1 hr.2)⟩
    · intro x _ y _ h
      have hr := congrArg Sigma.fst h
      have ht := congrArg (fun z : Sigma (fun _ : ℕ => ℕ × ℕ) => z.2) h
      exact Sigma.ext ht (heq_of_eq hr)
  calc
    (A.card : ℝ) ≤ ((S.sigma (fun r => F r ×ˢ F r)).card : ℝ) := by
      exact_mod_cast hinj
    _ = ∑ r ∈ S, ((F r ×ˢ F r).card : ℝ) := by
      rw [card_sigma, Nat.cast_sum]
    _ ≤ ∑ _r ∈ S, (1 / k ^ 2 : ℝ) := by
      apply sum_le_sum
      intro r hr
      obtain ⟨hrN, hrp⟩ := mem_primeIndices.mp (hS hr)
      exact ninth_pair_budget (by omega)
        (complement_pos_of_even hN he hrN hrp) (Nat.sub_le N r) hk
    _ = (1 / k ^ 2) * S.card := by
      simp only [sum_const, nsmul_eq_mul, mul_comm]

theorem ninth_atoms_card_le_complements {N : ℕ} {k u : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hk : 0 < k)
    {A : Finset NinthLabel} (hA : A ⊆ ninthAtoms N ((N : ℝ) ^ k) u)
    {E : Finset ℕ} (hcomp : ∀ x ∈ A, N - x.2 ∈ E) :
    (A.card : ℝ) ≤ (1 / k ^ 2) * E.card := by
  have h := ninth_atoms_card_le_indices hN he hk hA
    (S := (primeIndices N).filter (fun r => N - r ∈ E))
    (filter_subset _ _) (fun x hx =>
      mem_filter.mpr ⟨ninthAtom_index (hA hx), hcomp x hx⟩)
  exact h.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast primeComplement_filter_card_le N E) (by positivity))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthSwitchingCountExceptions

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def ninthDivisorAtoms (N : ℕ) (w u : ℝ) : Finset NinthLabel :=
  (ninthAtoms N w u).filter (fun x => x.2 ∣ N)

noncomputable def ninthSquareAtoms (N : ℕ) (w u : ℝ) : Finset NinthLabel :=
  (ninthAtoms N w u).filter (fun x => x.1.1 ^ 2 ∣ N - x.2)

noncomputable def ninthSmallAtoms (N : ℕ) (w u : ℝ) : Finset NinthLabel :=
  (ninthAtoms N w u).filter (fun x => (ninthCofactor N x : ℝ) < u)

theorem ninthDivisorAtoms_card_le {N : ℕ} {k u : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hk : 0 < k) :
    ((ninthDivisorAtoms N ((N : ℝ) ^ k) u).card : ℝ) ≤
      (1 / k ^ 2) * (Real.sqrt N + 1) := by
  have h := ninth_atoms_card_le_indices hN he hk
    (A := ninthDivisorAtoms N ((N : ℝ) ^ k) u) (filter_subset _ _)
    (S := N.primeFactors)
    (by
      intro r hr
      obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
      exact mem_primeIndices.mpr ⟨Nat.le_of_dvd (by omega) hrd, hrp⟩)
    (by
      intro x hx
      obtain ⟨hx, hd⟩ := mem_filter.mp hx
      exact Nat.mem_primeFactors.mpr
        ⟨(mem_primeIndices.mp (ninthAtom_index hx)).2, hd, by omega⟩)
  exact h.trans (mul_le_mul_of_nonneg_left
    (primeFactors_card_le_sqrt_add_one N) (by positivity))

theorem ninthSquareAtoms_card_le {N : ℕ} {k u : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hk : 0 < k)
    (hw : 2 ≤ (N : ℝ) ^ k) :
    ((ninthSquareAtoms N ((N : ℝ) ^ k) u).card : ℝ) ≤
      (2 / k ^ 2) * (N : ℝ) ^ (1 - k) := by
  have h := ninth_atoms_card_le_complements hN he hk
    (A := ninthSquareAtoms N ((N : ℝ) ^ k) u) (filter_subset _ _)
    (E := largePrimeSquareExceptions N ((N : ℝ) ^ k))
    (by
      intro x hx
      obtain ⟨hx, hd⟩ := mem_filter.mp hx
      obtain ⟨hrN, hrp⟩ := mem_primeIndices.mp (ninthAtom_index hx)
      obtain ⟨ha, _, _, hwa, _⟩ :=
        mem_lowerPairs_source.mp (mem_filter.mp (mem_ninthAtoms.mp hx).1).1
      exact mem_largePrimeSquareExceptions.mpr
        ⟨complement_pos_of_even hN he hrN hrp, Nat.sub_le N x.2,
          x.1.1, ha, hwa, hd⟩)
  calc
    _ ≤ (1 / k ^ 2) *
        ((largePrimeSquareExceptions N ((N : ℝ) ^ k)).card : ℝ) := h
    _ ≤ (1 / k ^ 2) * (2 * (N : ℝ) ^ (1 - k)) :=
      mul_le_mul_of_nonneg_left
        (largePrimeSquareExceptions_card_le_rpow (by omega) hw) (by positivity)
    _ = _ := by ring

theorem ninthSmallAtom_complement_le {N : ℕ} {k w : ℝ}
    (hN : 1 < N) (hk : 1 / 14 ≤ k) {x : NinthLabel}
    (hx : x ∈ ninthSmallAtoms N w ((N : ℝ) ^ (1 / 2 - 3 * k))) :
    ((N - x.2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - k) := by
  obtain ⟨hx, hc⟩ := mem_filter.mp hx
  obtain ⟨ht, hau⟩ := mem_filter.mp (mem_ninthAtoms.mp hx).1
  obtain ⟨ha, _, _, _, _, _, hsize⟩ := mem_lowerPairs_source.mp ht
  have h := ninth_small_cofactor_complement_le hN hk
    ((lower_pair_size_iff ha.pos).mpr hsize) hau hc
  have hm : (x.1.1 : ℝ) * x.1.2 * ninthCofactor N x = (N - x.2 : ℕ) := by
    exact_mod_cast ninthAtom_mul_cofactor hx
  rwa [hm] at h

theorem ninthSmallAtoms_card_le {N : ℕ} {k1 k2 : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hk1 : 1 / 14 ≤ k1) (hk2 : 0 < k2) :
    ((ninthSmallAtoms N ((N : ℝ) ^ k2)
      ((N : ℝ) ^ (1 / 2 - 3 * k1))).card : ℝ) ≤
        (1 / k2 ^ 2) * (N : ℝ) ^ (1 - k1) := by
  have h := ninth_atoms_card_le_complements hN he hk2
    (A := ninthSmallAtoms N ((N : ℝ) ^ k2) ((N : ℝ) ^ (1 / 2 - 3 * k1)))
    (filter_subset _ _) (E := Icc 1 ⌊(N : ℝ) ^ (1 - k1)⌋₊)
    (by
      intro x hx
      obtain ⟨hrN, hrp⟩ := mem_primeIndices.mp
        (ninthAtom_index (mem_filter.mp hx).1)
      exact mem_Icc.mpr
        ⟨complement_pos_of_even hN he hrN hrp,
          Nat.le_floor (ninthSmallAtom_complement_le (by omega) hk1 hx)⟩)
  have hcard : ((Icc 1 ⌊(N : ℝ) ^ (1 - k1)⌋₊).card : ℝ) ≤
      (N : ℝ) ^ (1 - k1) := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1 - k1))
  exact h.trans (mul_le_mul_of_nonneg_left hcard (by positivity))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthSwitchingCount

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def ninthGoodAtoms (N : ℕ) (w u : ℝ) : Finset NinthLabel :=
  (ninthAtoms N w u).filter (fun x =>
    ¬x.2 ∣ N ∧ ¬x.1.1 ^ 2 ∣ N - x.2 ∧ u ≤ (ninthCofactor N x : ℝ))

def ninthSwitch (N : ℕ) (x : NinthLabel) : NinthLabel :=
  ⟨x.1, ninthCofactor N x⟩

theorem ninthGoodAtoms_card_le_T9 {N : ℕ} (hN : 4 ≤ N) (he : Even N)
    (w u : ℝ) :
    (ninthGoodAtoms N w u).card ≤ (T9 N w u).card := by
  apply card_le_card_of_injOn (ninthSwitch N)
  · intro x hx
    obtain ⟨hx, hrnot, hsnot, hmu⟩ := mem_filter.mp hx
    obtain ⟨ht, hr⟩ := mem_ninthAtoms.mp hx
    obtain ⟨hpair, hau⟩ := mem_filter.mp ht
    obtain ⟨ha, hb, _⟩ := mem_lowerPairs_source.mp hpair
    obtain ⟨hrN, hrp⟩ := mem_primeIndices.mp (ninthAtom_index hx)
    have hm : (ninthCofactor N x).Prime := by
      rcases ninth_cofactor_one_or_prime hN he ha hb hr hrnot hsnot with h1 | hp
      · have ha2 : (2 : ℝ) ≤ x.1.1 := by exact_mod_cast ha.two_le
        have hc1 : (ninthCofactor N x : ℝ) = 1 := by exact_mod_cast h1
        linarith
      · exact hp
    have hmul := ninthAtom_mul_cofactor hx
    apply mem_T9.mpr
    refine ⟨ht, hm, hmu, ?_, ?_⟩
    · change x.1.1 * x.1.2 * ninthCofactor N x < N
      rw [hmul]
      exact Nat.sub_lt (by omega) hrp.pos
    · change (N - x.1.1 * x.1.2 * ninthCofactor N x).Prime
      rwa [hmul, Nat.sub_sub_self hrN]
  · intro x hx y hy h
    have hxA := (mem_filter.mp hx).1
    have hyA := (mem_filter.mp hy).1
    have ht := congrArg (fun z : NinthLabel => z.1) h
    change x.1 = y.1 at ht
    have hc : ninthCofactor N x = ninthCofactor N y :=
      congrArg (fun z : NinthLabel => z.2) h
    have hn : N - x.2 = N - y.2 := by
      calc
        N - x.2 = x.1.1 * x.1.2 * ninthCofactor N x :=
          (ninthAtom_mul_cofactor hxA).symm
        _ = y.1.1 * y.1.2 * ninthCofactor N y := by rw [hc, ht]
        _ = N - y.2 := ninthAtom_mul_cofactor hyA
    have hxN := (mem_primeIndices.mp (ninthAtom_index hxA)).1
    have hyN := (mem_primeIndices.mp (ninthAtom_index hyA)).1
    exact Sigma.ext ht (heq_of_eq (by omega))

theorem ninthAtoms_card_le_parts (N : ℕ) (w u : ℝ) :
    (ninthAtoms N w u).card ≤
      (ninthGoodAtoms N w u).card + (ninthDivisorAtoms N w u).card +
        (ninthSquareAtoms N w u).card + (ninthSmallAtoms N w u).card := by
  let A := ninthAtoms N w u
  let G := ninthGoodAtoms N w u
  let D := ninthDivisorAtoms N w u
  let S := ninthSquareAtoms N w u
  let M := ninthSmallAtoms N w u
  have hcover : A ⊆ ((G ∪ D) ∪ S) ∪ M := by
    intro x hx
    simp only [mem_union]
    by_cases hd : x.2 ∣ N
    · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hx, hd⟩)))
    by_cases hs : x.1.1 ^ 2 ∣ N - x.2
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨hx, hs⟩))
    by_cases hm : (ninthCofactor N x : ℝ) < u
    · exact Or.inr (mem_filter.mpr ⟨hx, hm⟩)
    exact Or.inl (Or.inl (Or.inl
      (mem_filter.mpr ⟨hx, hd, hs, le_of_not_gt hm⟩)))
  have h0 := card_le_card hcover
  have h1 := card_union_le (s := (G ∪ D) ∪ S) (t := M)
  have h2 := card_union_le (s := G ∪ D) (t := S)
  have h3 := card_union_le (s := G) (t := D)
  change A.card ≤ G.card + D.card + S.card + M.card
  omega

theorem variableS3Main_le_T9_add_finite_budget {N : ℕ} {k1 k2 : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hk1 : 1 / 14 ≤ k1)
    (hk2 : 0 < k2) (hw : 2 ≤ (N : ℝ) ^ k2) :
    (variableS3Main N ((N : ℝ) ^ k2) ((N : ℝ) ^ (1 / 2 - 3 * k1)) : ℝ) ≤
      ((T9 N ((N : ℝ) ^ k2) ((N : ℝ) ^ (1 / 2 - 3 * k1))).card : ℝ) +
        (1 / k2 ^ 2) * (Real.sqrt N + 1) +
        (2 / k2 ^ 2) * (N : ℝ) ^ (1 - k2) +
        (1 / k2 ^ 2) * (N : ℝ) ^ (1 - k1) := by
  let w := (N : ℝ) ^ k2
  let u := (N : ℝ) ^ (1 / 2 - 3 * k1)
  have hparts :
      ((ninthAtoms N w u).card : ℝ) ≤
        ((ninthGoodAtoms N w u).card : ℝ) + (ninthDivisorAtoms N w u).card +
          (ninthSquareAtoms N w u).card + (ninthSmallAtoms N w u).card := by
    exact_mod_cast ninthAtoms_card_le_parts N w u
  rw [ninthAtoms_card] at hparts
  have hg : ((ninthGoodAtoms N w u).card : ℝ) ≤ (T9 N w u).card := by
    exact_mod_cast ninthGoodAtoms_card_le_T9 hN he w u
  have hd := ninthDivisorAtoms_card_le (u := u) hN he hk2
  have hs := ninthSquareAtoms_card_le (u := u) hN he hk2 hw
  have hm := ninthSmallAtoms_card_le hN he hk1 hk2
  dsimp only [w, u] at hparts hg hd hs
  linarith

theorem ninth_sqrt_budget_le {N : ℕ} {k : ℝ}
    (hN : 1 ≤ N) (hk : k ≤ 1 / 3) :
    Real.sqrt N + 1 ≤ 2 * (N : ℝ) ^ (1 - k) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : Real.sqrt N ≤ (N : ℝ) ^ (1 - k) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - k) := by
    have h := Real.rpow_le_rpow_of_exponent_le hN1
      (show (0 : ℝ) ≤ 1 - k by linarith)
    simpa only [Real.rpow_zero] using h
  linarith

theorem variableS3Main_le_T9_add_error {N : ℕ} {k1 k2 : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hk1 : 1 / 14 ≤ k1)
    (hk1_upper : k1 ≤ 1 / 3) (h12 : k1 ≤ k2)
    (hw : 2 ≤ (N : ℝ) ^ k2) :
    (variableS3Main N ((N : ℝ) ^ k2) ((N : ℝ) ^ (1 / 2 - 3 * k1)) : ℝ) ≤
      ((T9 N ((N : ℝ) ^ k2) ((N : ℝ) ^ (1 / 2 - 3 * k1))).card : ℝ) +
        (5 / k2 ^ 2) * (N : ℝ) ^ (1 - k1) := by
  have hk2 : 0 < k2 := by linarith
  have h := variableS3Main_le_T9_add_finite_budget hN he hk1 hk2 hw
  have hs := mul_le_mul_of_nonneg_left
    (ninth_sqrt_budget_le (by omega : 1 ≤ N) hk1_upper)
    (show (0 : ℝ) ≤ 1 / k2 ^ 2 by positivity)
  have hp := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N by omega) : (1 : ℝ) ≤ N)
      (show 1 - k2 ≤ 1 - k1 by linarith))
    (show (0 : ℝ) ≤ 2 / k2 ^ 2 by positivity)
  calc
    _ ≤ ((T9 N ((N : ℝ) ^ k2) ((N : ℝ) ^ (1 / 2 - 3 * k1))).card : ℝ) +
        (1 / k2 ^ 2) * (2 * (N : ℝ) ^ (1 - k1)) +
        (2 / k2 ^ 2) * (N : ℝ) ^ (1 - k1) +
        (1 / k2 ^ 2) * (N : ℝ) ^ (1 - k1) := by linarith
    _ = _ := by ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ElevenTermAssembly

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem sum_s3_orderedTriples_descending (N : ℕ) (z w : ℝ)
    (f : ℕ × ℕ × ℕ → ℤ) :
    ∑ t ∈ orderedTriples (primeWindow N z w), f t =
      ∑ c ∈ primeWindow N z w, ∑ b ∈ primeWindow N z (c : ℝ),
        ∑ a ∈ primeWindow N z (b : ℝ), f (a, b, c) := by
  rw [sum_sigma']
  rw [sum_sigma']
  apply sum_bij (fun t _ => ⟨⟨t.2.2, t.2.1⟩, t.1⟩)
  · rintro ⟨a, b, c⟩ ht
    obtain ⟨ha, haN, hza, hb, hbN, hc, hcN, hcw, hab, hbc⟩ :=
      mem_s3_ordered_triples.mp ht
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
    exact mem_sigma.mpr ⟨mem_sigma.mpr
      ⟨mem_primeWindow.mpr ⟨hc, hcN, (hza.trans hab'.le).trans hbc'.le, hcw⟩,
        mem_primeWindow.mpr ⟨hb, hbN, hza.trans hab'.le, hbc'⟩⟩,
      mem_primeWindow.mpr ⟨ha, haN, hza, hab'⟩⟩
  · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h
    have hc := congrArg (fun t => t.1.1) h
    have hb := congrArg (fun t => t.1.2) h
    have ha := congrArg (fun t => t.2) h
    dsimp only at hc hb ha
    subst a'; subst b'; subst c'
    rfl
  · rintro ⟨⟨c, b⟩, a⟩ ht
    obtain ⟨hcb, ha⟩ := mem_sigma.mp ht
    obtain ⟨hc, hb⟩ := mem_sigma.mp hcb
    obtain ⟨ha, haN, hza, hab⟩ := mem_primeWindow.mp ha
    obtain ⟨hb, hbN, _, hbc⟩ := mem_primeWindow.mp hb
    obtain ⟨hc, hcN, _, hcw⟩ := mem_primeWindow.mp hc
    exact ⟨(a, b, c), mem_s3_ordered_triples.mpr
      ⟨ha, haN, hza, hb, hbN, hc, hcN, hcw,
        by exact_mod_cast hab, by exact_mod_cast hbc⟩, rfl⟩
  · intro t _
    rfl

theorem sum_s3SecondRange_descending (N : ℕ) (z w u : ℝ)
    (f : ℕ × ℕ × ℕ → ℤ) :
    ∑ t ∈ s3SecondRange N z w u, f t =
      ∑ c ∈ primeWindow N w u, ∑ b ∈ primeWindow N z w,
        ∑ a ∈ primeWindow N z (b : ℝ), f (a, b, c) := by
  rw [sum_sigma', sum_sigma']
  apply sum_bij (fun t _ => ⟨⟨t.2.2, t.2.1⟩, t.1⟩)
  · rintro ⟨a, b, c⟩ ht
    obtain ⟨ht, hbw, hwc⟩ := mem_filter.mp ht
    obtain ⟨ha, haN, hza, hb, hbN, hc, hcN, hcu, hab, _⟩ :=
      mem_s3_ordered_triples.mp ht
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    exact mem_sigma.mpr ⟨mem_sigma.mpr
      ⟨mem_primeWindow.mpr ⟨hc, hcN, hwc, hcu⟩,
        mem_primeWindow.mpr ⟨hb, hbN, hza.trans hab'.le, hbw⟩⟩,
      mem_primeWindow.mpr ⟨ha, haN, hza, hab'⟩⟩
  · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h
    have hc := congrArg (fun t => t.1.1) h
    have hb := congrArg (fun t => t.1.2) h
    have ha := congrArg (fun t => t.2) h
    dsimp only at hc hb ha
    subst a'; subst b'; subst c'
    rfl
  · rintro ⟨⟨c, b⟩, a⟩ ht
    obtain ⟨hcb, ha⟩ := mem_sigma.mp ht
    obtain ⟨hc, hb⟩ := mem_sigma.mp hcb
    obtain ⟨ha, haN, hza, hab⟩ := mem_primeWindow.mp ha
    obtain ⟨hb, hbN, _, hbw⟩ := mem_primeWindow.mp hb
    obtain ⟨hc, hcN, hwc, hcu⟩ := mem_primeWindow.mp hc
    refine ⟨(a, b, c), mem_filter.mpr ⟨mem_s3_ordered_triples.mpr
      ⟨ha, haN, hza, hb, hbN, hc, hcN, hcu,
        by exact_mod_cast hab, by exact_mod_cast hbw.trans_le hwc⟩, hbw, hwc⟩, rfl⟩
  · intro t _
    rfl

theorem sum_primeWindow_split (N : ℕ) {z w u : ℝ} (hzw : z ≤ w) (hwu : w ≤ u)
    (f : ℕ → ℤ) :
    (∑ p ∈ primeWindow N z u, f p) =
      (∑ p ∈ primeWindow N z w, f p) + ∑ p ∈ primeWindow N w u, f p := by
  have he : primeWindow N z u = primeWindow N z w ∪ primeWindow N w u := by
    ext p
    simp only [mem_union, mem_primeWindow]
    constructor
    · rintro ⟨hp, hcop, hz, hu⟩
      by_cases hw : (p : ℝ) < w
      · exact Or.inl ⟨hp, hcop, hz, hw⟩
      · exact Or.inr ⟨hp, hcop, le_of_not_gt hw, hu⟩
    · rintro (⟨hp, hcop, hz, hw⟩ | ⟨hp, hcop, hw, hu⟩)
      · exact ⟨hp, hcop, hz, hw.trans_le hwu⟩
      · exact ⟨hp, hcop, hzw.trans hw, hu⟩
  rw [he, sum_union]
  exact disjoint_left.mpr (fun p hp hq =>
    (not_lt_of_ge (mem_primeWindow.mp hq).2.2.1) (mem_primeWindow.mp hp).2.2.2)

noncomputable def finiteElevenExpression (N : ℕ) (z w u v V : ℝ)
    (S : ℕ → ℕ → ℝ → ℤ) (Q : ℕ → ℝ → ℤ) : ℤ :=
  3 * S 1 N z + S 1 N w -
    (∑ p ∈ primeWindow N z v, S p N z) -
    (∑ p ∈ primeWindow N z u, S p N z) +
    (∑ c ∈ primeWindow N z w, ∑ b ∈ primeWindow N z (c : ℝ), S (b * c) N z) +
    (∑ c ∈ primeWindow N w u, ∑ b ∈ primeWindow N z w, S (b * c) N z) -
    2 * (∑ t ∈ (lowerPairs N N w u).filter (fun t => u ≤ (t.1 : ℝ)),
      S (t.1 * t.2) (N * t.1) (t.2 : ℝ)) -
    (∑ t ∈ (lowerPairs N N z v).filter (fun t => (t.1 : ℝ) < v),
      S (t.1 * t.2) (N * t.1) (t.2 : ℝ)) -
    (∑ t ∈ (lowerPairs N N w u).filter (fun t => (t.1 : ℝ) < u),
      S (t.1 * t.2) (N * t.1)
        (Real.sqrt ((N : ℝ) / ((t.1 : ℝ) * t.2)))) -
    (∑ t ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w)),
      Q (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) (t.2.1 : ℝ)) -
    ∑ t ∈ s3Upsilon11Range N z w V,
      Q (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) (t.2.1 : ℝ)

noncomputable def finiteElevenMixed (N : ℕ) (z w u v V : ℝ) : ℤ :=
  finiteElevenExpression N z w u v V (sieveCount N)
    (fun d y => sourceSieveCount N d (d * N) y)

noncomputable def s3PairRepeatedBudget (N : ℕ) (z w : ℝ) : ℤ :=
  ∑ t ∈ lowerPairs N N z w,
    ((sieveEndpointLoss N (t.1 * t.2) (N * t.1) (t.2 : ℝ)).card : ℤ)

noncomputable def s3VariableSlack (N : ℕ) (z w : ℝ) : ℤ :=
  variableS3Main N z w + variableS3Triples N z w +
    s3PairRepeatedBudget N z w - lowerS3 N z w

theorem s3VariableSlack_nonneg (N : ℕ) (z w : ℝ) :
    0 ≤ s3VariableSlack N z w :=
  sub_nonneg.mpr (lowerS3_le_variable_add_square_error N z w)

theorem finiteElevenMixed_exact_lower_weights (N : ℕ) (z w u v V : ℝ)
    (hzw : z ≤ w) (hwu : w ≤ u) :
    lowerWeightRHS N w u + lowerWeightRHS N z v =
      finiteElevenMixed N z w u v V + s3Delta2Quotient N z w u v +
        s3FourSourceMajorant N (orderedTriples (primeWindow N z w)) +
        s3Upsilon11Source N z w V +
        (∑ t ∈ orderedTriples (primeWindow N w u), s3PositiveTripleTerm N t) +
        s3VariableSlack N w u - s3PairRepeatedBudget N w u -
        2 * lowerS2 N z v := by
  have hbase := goldbach_buchstab_threefold N 1 N hzw
  have hsingle := goldbach_buchstab_large_prime_sum (u := u) N 1 N hzw
  have hsplit := sum_primeWindow_split N hzw hwu (fun p => sieveCount N p N z)
  have hA := sum_s3_orderedTriples_descending N z w
    (fun t => sieveCount N (t.1 * t.2.1 * t.2.2) N (t.1 : ℝ))
  have hB := sum_s3SecondRange_descending N z w u
    (fun t => sieveCount N (t.1 * t.2.1 * t.2.2) N (t.1 : ℝ))
  simp only [one_mul] at hbase hsingle
  simp only [mul_comm, mul_left_comm] at hbase hsingle hA hB
  unfold lowerWeightRHS finiteElevenMixed finiteElevenExpression s3Delta2Quotient
    s3VariableSlack s3FourSourceMajorant s3Upsilon11Source s3FourSourceTerm
    s3PositiveTripleTerm lowerS2 lowerS3 variableS3Main
  change _ = _
  simp only [mul_comm, mul_left_comm] at hsplit ⊢
  omega

theorem lowerS2_eq_zero_of_cubic_cutoff {N : ℕ} {z v : ℝ}
    (hv : 0 ≤ v) (hNv : (N : ℝ) ≤ v ^ 3) :
    lowerS2 N z v = 0 := by
  apply sum_eq_zero
  intro t ht
  obtain ⟨ht, hva⟩ := mem_filter.mp ht
  have hsize := (mem_filter.mp ht).2.2
  have hab := (mem_filter.mp ht).2.1
  have hvb : v ≤ (t.2 : ℝ) :=
    hva.trans (by exact_mod_cast hab.le)
  have hmul := mul_le_mul hva (pow_le_pow_left₀ hv hvb 2)
    (sq_nonneg v) (Nat.cast_nonneg t.1)
  have hsize' : (t.1 : ℝ) * (t.2 : ℝ) ^ 2 < N := by exact_mod_cast hsize
  nlinarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourModulusTransportCount

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem fourModulus_divisor_fibre_le {N n : ℕ} {κ w V : ℝ}
    (hN : 1 < N) (hn : 0 < n) (hnN : n ≤ N) (hκ : 0 < κ) :
    (((fourModulusDomain N ((N : ℝ) ^ κ) w V).filter
      (fun t => fourModulusProduct t ∣ n)).card : ℝ) ≤ (1 / κ) ^ 4 := by
  let F := largePrimeDivisors n ((N : ℝ) ^ κ)
  have hsub : (fourModulusDomain N ((N : ℝ) ^ κ) w V).filter
      (fun t => fourModulusProduct t ∣ n) ⊆ F ×ˢ (F ×ˢ (F ×ˢ F)) := by
    rintro ⟨a, b, c, d⟩ ht
    obtain ⟨ht, hD⟩ := mem_filter.mp ht
    obtain ⟨ha, _, hza, hb, _, hc, _, hd, _, hab, hbc, hcd⟩ :=
      fourModulusDomain_labels ht
    change a * b * c * d ∣ n at hD
    have han : a ∣ n := (((dvd_mul_right a b).trans
      (dvd_mul_right (a * b) c)).trans (dvd_mul_right (a * b * c) d)).trans hD
    have hbn : b ∣ n := (((dvd_mul_left b a).trans
      (dvd_mul_right (a * b) c)).trans (dvd_mul_right (a * b * c) d)).trans hD
    have hcn : c ∣ n := ((dvd_mul_left c (a * b)).trans
      (dvd_mul_right (a * b * c) d)).trans hD
    have hdn : d ∣ n := (dvd_mul_left d (a * b * c)).trans hD
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab.le
    have hbc' : (b : ℝ) ≤ c := by exact_mod_cast hbc.le
    have hcd' : (c : ℝ) ≤ d := by exact_mod_cast hcd.le
    exact mem_product.mpr
      ⟨mem_largePrimeDivisors.mpr ⟨ha, han, hn.ne', hza⟩,
        mem_product.mpr
          ⟨mem_largePrimeDivisors.mpr ⟨hb, hbn, hn.ne', hza.trans hab'⟩,
            mem_product.mpr
              ⟨mem_largePrimeDivisors.mpr ⟨hc, hcn, hn.ne', (hza.trans hab').trans hbc'⟩,
                mem_largePrimeDivisors.mpr
                  ⟨hd, hdn, hn.ne', ((hza.trans hab').trans hbc').trans hcd'⟩⟩⟩⟩
  calc
    _ ≤ ((F ×ˢ (F ×ˢ (F ×ˢ F))).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = (F.card : ℝ) ^ 4 := by simp only [card_product, Nat.cast_mul]; ring
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (largePrimeDivisors_card_le_inv hN hn hnN hκ) 4

theorem fourModulusGain_eq_two_sums (N : ℕ) (z w V : ℝ) :
    fourModulusGain N z w V =
      (∑ t ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w)),
        (s3FourSourceTerm N t - fourModulusQuotientTerm N t)) +
      ∑ t ∈ s3Upsilon11Range N z w V,
        (s3FourSourceTerm N t - fourModulusQuotientTerm N t) := by
  exact sum_union (fourModulus_domains_disjoint N z w V)

theorem fourModulusGain_eq_source_sub_quotient (N : ℕ) (z w V : ℝ) :
    fourModulusGain N z w V =
      s3FourSourceMajorant N (orderedTriples (primeWindow N z w)) +
        s3Upsilon11Source N z w V -
        (∑ t ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w)),
          fourModulusQuotientTerm N t) -
        ∑ t ∈ s3Upsilon11Range N z w V, fourModulusQuotientTerm N t := by
  rw [fourModulusGain_eq_two_sums]
  simp only [sum_sub_distrib, s3FourSourceMajorant, s3Upsilon11Source, s3FourSourceTerm]
  ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourModulusTransport

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def fourModulusQuotientEleven (N : ℕ) (z w u v V : ℝ) : ℤ :=
  finiteElevenExpression N z w u v V (sieveCount N) (fun D y => sieveCount N D N y)

theorem fourModulus_eleven_difference (N : ℕ) (z w u v V : ℝ) :
    fourModulusQuotientEleven N z w u v V - finiteElevenMixed N z w u v V =
      fourModulusGain N z w V := by
  rw [fourModulusGain_eq_source_sub_quotient]
  unfold fourModulusQuotientEleven finiteElevenMixed finiteElevenExpression
    s3FourSourceMajorant s3Upsilon11Source s3FourSourceTerm
    fourModulusQuotientTerm fourModulusProduct
  ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthCarriers

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def truncatedSixthPairs (N : ℕ) (z w u : ℝ) : Finset (ℕ × ℕ) :=
  primeWindow N z w ×ˢ primeWindow N w u

noncomputable def truncatedSixthKept (N : ℕ) (z w u V : ℝ) : Finset (ℕ × ℕ) :=
  (truncatedSixthPairs N z w u).filter (fun t => (t.1 : ℝ) * t.2 < V)

noncomputable def truncatedSixthOmitted (N : ℕ) (z w u V : ℝ) : Finset (ℕ × ℕ) :=
  (truncatedSixthPairs N z w u).filter (fun t => V ≤ (t.1 : ℝ) * t.2)

noncomputable def truncatedSixthFullMass (N : ℕ) (z w u : ℝ) : ℤ :=
  ∑ t ∈ truncatedSixthPairs N z w u, sieveCount N (t.1 * t.2) N z

noncomputable def truncatedSixthMass (N : ℕ) (z w u V : ℝ) : ℤ :=
  ∑ t ∈ truncatedSixthKept N z w u V, sieveCount N (t.1 * t.2) N z

noncomputable def truncatedSixthOmittedMass (N : ℕ) (z w u V : ℝ) : ℤ :=
  ∑ t ∈ truncatedSixthOmitted N z w u V, sieveCount N (t.1 * t.2) N z

noncomputable def truncatedSixthExpression (N : ℕ) (z w u v V : ℝ) : ℤ :=
  fourModulusQuotientEleven N z w u v V -
    (truncatedSixthFullMass N z w u - truncatedSixthMass N z w u V)

noncomputable def truncatedSixthExcessMass (N : ℕ) (z w u V : ℝ) : ℤ :=
  ∑ t ∈ s3Upsilon11Excess N z w u V, fourModulusQuotientTerm N t

noncomputable def truncatedSixthExcessAtoms (N : ℕ) (z w u V : ℝ) :
    Finset ((_t : ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  (s3Upsilon11Excess N z w u V).sigma
    (fun t => sieveCarrier N (fourModulusProduct t) N (t.2.1 : ℝ))

noncomputable def truncatedSixthOmittedAtoms (N : ℕ) (z w u V : ℝ) :
    Finset ((_t : ℕ × ℕ) × ℕ) :=
  (truncatedSixthOmitted N z w u V).sigma
    (fun t => sieveCarrier N (t.1 * t.2) N z)

theorem truncatedSixth_full_eq_original (N : ℕ) (z w u : ℝ) :
    truncatedSixthFullMass N z w u =
      ∑ d ∈ primeWindow N w u, ∑ c ∈ primeWindow N z w,
        sieveCount N (c * d) N z := by
  unfold truncatedSixthFullMass truncatedSixthPairs
  rw [sum_product, sum_comm]

theorem truncatedSixth_full_sub_kept (N : ℕ) (z w u V : ℝ) :
    truncatedSixthFullMass N z w u - truncatedSixthMass N z w u V =
      truncatedSixthOmittedMass N z w u V := by
  have h := sum_filter_add_sum_filter_not (truncatedSixthPairs N z w u)
    (fun t : ℕ × ℕ => (t.1 : ℝ) * t.2 < V)
    (fun t => sieveCount N (t.1 * t.2) N z)
  simp only [not_lt] at h
  change truncatedSixthMass N z w u V + truncatedSixthOmittedMass N z w u V =
    truncatedSixthFullMass N z w u at h
  omega

theorem truncatedSixthExcessAtoms_card (N : ℕ) (z w u V : ℝ) :
    ((truncatedSixthExcessAtoms N z w u V).card : ℤ) =
      truncatedSixthExcessMass N z w u V := by
  simp only [truncatedSixthExcessAtoms, card_sigma, Nat.cast_sum,
    truncatedSixthExcessMass, fourModulusQuotientTerm, sieveCount]

theorem truncatedSixthOmittedAtoms_card (N : ℕ) (z w u V : ℝ) :
    ((truncatedSixthOmittedAtoms N z w u V).card : ℤ) =
      truncatedSixthOmittedMass N z w u V := by
  simp only [truncatedSixthOmittedAtoms, card_sigma, Nat.cast_sum,
    truncatedSixthOmittedMass, sieveCount]

theorem truncatedSixth_moving_subset_rectangle {N : ℕ} {z w u V : ℝ}
    (hu : 0 ≤ u) (hV : V ≤ z * u) :
    s3Upsilon11Range N z w V ⊆ s3DistinctQuadruples N (s3SecondRange N z w u) := by
  rintro ⟨a, b, c, d⟩ ht
  obtain ⟨ha, haN, hza, hb, hbN, hc, hcN, hd, hdN, hab, hbc, hcw, hwd, hdV⟩ :=
    mem_s3Upsilon11Range.mp ht
  have hcd : c < d := by exact_mod_cast hcw.trans_le hwd
  have hzc : z ≤ (c : ℝ) :=
    hza.trans (by exact_mod_cast (hab.trans hbc).le)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc.pos
  have hdu : (d : ℝ) < u := by
    have hprod := (lt_div_iff₀ hc0).mp hdV
    have hzu := mul_le_mul_of_nonneg_right hzc hu
    nlinarith
  exact mem_s3_second_quadruples.mpr
    ⟨ha, haN, hza, hb, hbN, hc, hcN, hd, hdN, hdu, hab, hbc, hcd, hcw, hwd⟩

theorem truncatedSixth_rectangle_split {N : ℕ} {z w u V : ℝ}
    (hu : 0 ≤ u) (hV : V ≤ z * u) :
    (∑ t ∈ s3DistinctQuadruples N (s3SecondRange N z w u),
      fourModulusQuotientTerm N t) =
      (∑ t ∈ s3Upsilon11Range N z w V, fourModulusQuotientTerm N t) +
        truncatedSixthExcessMass N z w u V := by
  have h := sum_sdiff (f := fourModulusQuotientTerm N)
    (truncatedSixth_moving_subset_rectangle (N := N) (w := w) hu hV)
  unfold truncatedSixthExcessMass
  rw [s3Upsilon11Excess_eq_sdiff]
  omega

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqBuchstabBands

open Filter

open scoped BigOperators Topology

namespace LiLiuPrereqBuchstab

noncomputable def buchstabRemainder (y : ℝ) : ℝ :=
  primeErrorEnvelope y + 1 / Real.log y

theorem buchstabRemainder_nonneg {y : ℝ} (hy : primeErrorStart ≤ y) :
    0 ≤ buchstabRemainder y := by
  have hl : 0 < Real.log y := lt_of_lt_of_le zero_lt_one (one_le_log_of_start_le hy)
  exact add_nonneg (primeErrorEnvelope_nonneg y) (by positivity)

theorem antitoneOn_buchstabRemainder :
    AntitoneOn buchstabRemainder (Set.Ici primeErrorStart) := by
  intro a ha b _ hab
  change primeErrorStart ≤ a at ha
  apply add_le_add (antitone_primeErrorEnvelope hab)
  have ha0 : 0 < a := by linarith [primeErrorStart_spec.1]
  exact one_div_le_one_div_of_le
    (lt_of_lt_of_le zero_lt_one (one_le_log_of_start_le ha))
    (Real.log_le_log ha0 hab)

theorem tendsto_buchstabRemainder :
    Tendsto buchstabRemainder atTop (𝓝 0) := by
  unfold buchstabRemainder
  simpa only [add_zero] using
    tendsto_primeErrorEnvelope.add
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop :
        Tendsto (fun y : ℝ => 1 / Real.log y) atTop (𝓝 0))

private theorem wu609_bands_pos {y : ℝ} (hy : primeErrorStart ≤ y) :
    0 < y ∧ 0 < Real.log y := by
  exact ⟨by linarith [primeErrorStart_spec.1],
    lt_of_lt_of_le zero_lt_one (one_le_log_of_start_le hy)⟩

theorem buchstabRemainder_inv_log_le {y : ℝ} :
    1 / Real.log y ≤ buchstabRemainder y := by
  unfold buchstabRemainder
  linarith [primeErrorEnvelope_nonneg y]

theorem buchstabRemainder_envelope_le {y : ℝ} (hy : primeErrorStart ≤ y) :
    primeErrorEnvelope y ≤ buchstabRemainder y := by
  have hl := (wu609_bands_pos hy).2
  unfold buchstabRemainder
  have h : 0 ≤ 1 / Real.log y := by positivity
  linarith

theorem buchstabRemainder_log_sq_bound {x y : ℝ}
    (hy : primeErrorStart ≤ y) (hx : 0 ≤ x) :
    x / Real.log y ^ 2 ≤ buchstabRemainder y * (x / Real.log y) := by
  calc
    _ = (1 / Real.log y) * (x / Real.log y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right buchstabRemainder_inv_log_le
      (div_nonneg hx (wu609_bands_pos hy).2.le)

theorem sievingPrimes_sqrt_eq_primesIco {x y : ℝ}
    (hx : 1 ≤ x) :
    sievingPrimes x y (Real.sqrt x) = primesIco y (Real.sqrt x) := by
  ext p
  rw [mem_sievingPrimes, mem_primesIco (Real.sqrt_nonneg x)]
  constructor
  · rintro ⟨hp, _, hpy, hpb⟩
    exact ⟨hp, hpy, hpb⟩
  · rintro ⟨hp, hpy, hpb⟩
    have hs : Real.sqrt x ≤ x := by
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ x), Real.sqrt_nonneg x]
    exact ⟨hp, hpb.le.trans hs, hpy, hpb⟩

theorem roughCount_buchstab_sqrt {x y : ℝ}
    (hx : 1 ≤ x) (hy : y ≤ Real.sqrt x) :
    (roughCount x y : ℝ) = (roughCount x (Real.sqrt x) : ℝ) +
      ∑ p ∈ primesIco y (Real.sqrt x), (roughCount (x / p) p : ℝ) := by
  rw [roughCount_buchstab hy, sievingPrimes_sqrt_eq_primesIco hx]
  push_cast
  rfl

theorem buchstabPrimeKernel_eq_subproblem {x p : ℝ}
    (hx : 0 < x) (hp : 1 < p) :
    buchstabPrimeKernel x p =
      (x / p) * buchstab (Real.log (x / p) / Real.log p) / Real.log p := by
  have hl := (Real.log_pos hp).ne'
  rw [Real.log_div hx.ne' (by linarith : p ≠ 0)]
  have he : (Real.log x - Real.log p) / Real.log p =
      Real.log x / Real.log p - 1 := by field_simp
  rw [he]
  unfold buchstabPrimeKernel
  ring

private theorem wu609_primesIco_subset_primesIcc {y b : ℝ} (hb : 0 ≤ b) :
    primesIco y b ⊆ primesIcc y b := by
  intro p hp
  obtain ⟨hp, hyp, hpb⟩ := (mem_primesIco hb).1 hp
  exact (mem_primesIcc hb).2 ⟨hp, hyp, hpb.le⟩

theorem sum_primesIco_inv_mul_log_le {y b : ℝ}
    (hy : primeErrorStart ≤ y) (hyb : y ≤ b) :
    ∑ p ∈ primesIco y b, 1 / ((p : ℝ) * Real.log p) ≤ 5 / Real.log y := by
  have hb0 := (wu609_bands_pos (hy.trans hyb)).1.le
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (wu609_primesIco_subset_primesIcc hb0) ?_).trans
      (sum_primesIcc_inv_mul_log_le hy hyb)
  intro p hp _
  have hpl := (wu609_bands_pos (hy.trans ((mem_primesIcc hb0).1 hp).2.1)).2
  positivity

theorem sum_primesIco_div_log_le {y b : ℝ}
    (hy : primeErrorStart ≤ y) (hyb : y ≤ b) :
    ∑ p ∈ primesIco y b, (p : ℝ) / Real.log p ≤ 2 * b ^ 2 / Real.log b ^ 2 := by
  have hb0 := (wu609_bands_pos (hy.trans hyb)).1.le
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (wu609_primesIco_subset_primesIcc hb0) ?_).trans
      (sum_primesIcc_div_log_le hy (hy.trans hyb))
  intro p hp _
  have hpl := (wu609_bands_pos (hy.trans ((mem_primesIcc hb0).1 hp).2.1)).2
  positivity

private theorem wu609_bands_log_sq_mono {x y b : ℝ}
    (hy : primeErrorStart ≤ y) (hyb : y ≤ b) (hx : 0 ≤ x) :
    x / Real.log b ^ 2 ≤ x / Real.log y ^ 2 := by
  have hly := (wu609_bands_pos hy).2
  have hlog := Real.log_le_log (wu609_bands_pos hy).1 hyb
  apply div_le_div_of_nonneg_left hx (sq_pos_of_pos hly)
  nlinarith

theorem roughCount_sqrt_error_le {x y : ℝ}
    (hy : primeErrorStart ≤ y) (hxy : y ^ 2 ≤ x) :
    |(roughCount x (Real.sqrt x) : ℝ) - x / Real.log x| ≤
      5 * (buchstabRemainder y * (x / Real.log y)) := by
  have hy0 := (wu609_bands_pos hy).1
  have hly := (wu609_bands_pos hy).2
  have hy1 : 1 < y := by linarith [primeErrorStart_spec.1]
  have hx0 : 0 ≤ x := (sq_nonneg y).trans hxy
  have hyb : y ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hxy
  have hb := hy.trans hyb
  have hb0 := (wu609_bands_pos hb).1
  have hlb := (wu609_bands_pos hb).2
  have hb2 := Real.sq_sqrt hx0
  have hbx : Real.sqrt x ≤ x := by nlinarith
  have hyx := hyb.trans hbx
  have hlog := Real.log_le_log hy0 hyx
  have hbase := roughCount_base_error hb hbx hb2.ge
  have herr :
      primeErrorEnvelope (Real.sqrt x) * (x / Real.log x) ≤
        buchstabRemainder y * (x / Real.log y) := by
    apply mul_le_mul
      ((antitone_primeErrorEnvelope hyb).trans (buchstabRemainder_envelope_le hy))
      (div_le_div_of_nonneg_left hx0 hly hlog)
      (div_nonneg hx0 (hly.le.trans hlog))
      (buchstabRemainder_nonneg hy)
  have hboundary : Real.sqrt x / Real.log (Real.sqrt x) ≤
      buchstabRemainder y * (x / Real.log y) := by
    calc
      _ = (Real.sqrt x * Real.log (Real.sqrt x)) / Real.log (Real.sqrt x) ^ 2 := by
        field_simp
      _ ≤ x / Real.log (Real.sqrt x) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        have hh := Real.log_le_sub_one_of_pos hb0
        nlinarith
      _ ≤ x / Real.log y ^ 2 := wu609_bands_log_sq_mono hy hyb hx0
      _ ≤ _ := buchstabRemainder_log_sq_bound hy hx0
  linarith

theorem sum_buchstabRemainder_errors_le {x y : ℝ}
    (hy : primeErrorStart ≤ y) (hxy : y ^ 2 ≤ x) :
    ∑ p ∈ primesIco y (Real.sqrt x),
      (buchstabRemainder p * ((x / p) / Real.log p) + (p : ℝ) / Real.log p) ≤
        7 * (buchstabRemainder y * (x / Real.log y)) := by
  have hx0 : 0 ≤ x := (sq_nonneg y).trans hxy
  have hyb : y ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hxy
  have hly := (wu609_bands_pos hy).2
  have hr := buchstabRemainder_nonneg hy
  have hfirst :
      ∑ p ∈ primesIco y (Real.sqrt x), buchstabRemainder p * ((x / p) / Real.log p) ≤
        5 * (buchstabRemainder y * (x / Real.log y)) := by
    calc
      _ ≤ ∑ p ∈ primesIco y (Real.sqrt x),
          (buchstabRemainder y * x) * (1 / ((p : ℝ) * Real.log p)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hyp := ((mem_primesIco (Real.sqrt_nonneg x)).1 hp).2.1
        have hpl := (wu609_bands_pos (hy.trans hyp)).2
        have hrem := antitoneOn_buchstabRemainder hy (hy.trans hyp) hyp
        have hh := mul_le_mul_of_nonneg_right hrem
          (show 0 ≤ (x / p) / Real.log p by positivity)
        convert hh using 1
        ring
      _ = (buchstabRemainder y * x) *
          ∑ p ∈ primesIco y (Real.sqrt x), 1 / ((p : ℝ) * Real.log p) := by
        rw [Finset.mul_sum]
      _ ≤ (buchstabRemainder y * x) * (5 / Real.log y) :=
        mul_le_mul_of_nonneg_left (sum_primesIco_inv_mul_log_le hy hyb) (mul_nonneg hr hx0)
      _ = _ := by ring
  have hsecond :
      ∑ p ∈ primesIco y (Real.sqrt x), (p : ℝ) / Real.log p ≤
        2 * (buchstabRemainder y * (x / Real.log y)) := by
    calc
      _ ≤ 2 * Real.sqrt x ^ 2 / Real.log (Real.sqrt x) ^ 2 :=
        sum_primesIco_div_log_le hy hyb
      _ = 2 * (x / Real.log (Real.sqrt x) ^ 2) := by rw [Real.sq_sqrt hx0]; ring
      _ ≤ 2 * (x / Real.log y ^ 2) :=
        mul_le_mul_of_nonneg_left (wu609_bands_log_sq_mono hy hyb hx0) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (buchstabRemainder_log_sq_bound hy hx0) (by norm_num)
  rw [Finset.sum_add_distrib]
  linarith

theorem buchstab_subproblem_band {x y : ℝ} {k p : ℕ}
    (hy : primeErrorStart ≤ y) (hxy : x ≤ y ^ (k + 1))
    (hp : p ∈ primesIco y (Real.sqrt x)) :
    primeErrorStart ≤ (p : ℝ) ∧ (p : ℝ) ≤ x / p ∧ x / p ≤ (p : ℝ) ^ k := by
  obtain ⟨_, hyp, hpb⟩ := (mem_primesIco (Real.sqrt_nonneg x)).1 hp
  have hp0 := (wu609_bands_pos (hy.trans hyp)).1
  have hy0 := (wu609_bands_pos hy).1
  have hx0 : 0 ≤ x := by
    by_contra hx
    have hs : Real.sqrt x = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [hs] at hpb
    linarith
  refine ⟨hy.trans hyp, ?_, ?_⟩
  · apply (le_div_iff₀ hp0).2
    nlinarith [Real.sq_sqrt hx0]
  · apply (div_le_iff₀ hp0).2
    calc
      x ≤ y ^ (k + 1) := hxy
      _ ≤ (p : ℝ) ^ (k + 1) := pow_le_pow_left₀ hy0.le hyp _
      _ = (p : ℝ) ^ k * p := pow_succ _ _

private theorem wu609_buchstab_main_decomposition {x y : ℝ}
    (hx : 1 < x) (hy : 1 < y) :
    x * buchstab (Real.log x / Real.log y) / Real.log y =
      x / Real.log x + x / Real.log x *
        ((Real.log x / Real.log y) * buchstab (Real.log x / Real.log y) - 1) := by
  have hlx := (Real.log_pos hx).ne'
  have hly := (Real.log_pos hy).ne'
  field_simp
  ring

def buchstabBandConstant (k : ℕ) : ℝ := 112 * 8 ^ k

theorem buchstabBandConstant_ge (k : ℕ) : 112 ≤ buchstabBandConstant k := by
  have h : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
  unfold buchstabBandConstant
  linarith

theorem buchstabBandConstant_succ (k : ℕ) :
    buchstabBandConstant (k + 1) = 8 * buchstabBandConstant k := by
  unfold buchstabBandConstant
  rw [pow_succ]
  ring

theorem roughCount_base_remainder_error {x y : ℝ}
    (hy : primeErrorStart ≤ y) (hyx : y ≤ x) (hxy : x ≤ y ^ 2) :
    |(roughCount x y : ℝ) -
        x * buchstab (Real.log x / Real.log y) / Real.log y| ≤
      4 * (buchstabRemainder y * (x / Real.log y) + y / Real.log y) := by
  have hx0 := ((wu609_bands_pos hy).1.trans_le hyx).le
  have hxlog : 0 ≤ x / Real.log y := div_nonneg hx0 (wu609_bands_pos hy).2.le
  have hr := mul_le_mul_of_nonneg_right (buchstabRemainder_envelope_le hy) hxlog
  have hn := mul_nonneg (buchstabRemainder_nonneg hy) hxlog
  have hh := roughCount_base_buchstab_error hy hyx hxy
  linarith

private theorem wu609_roughCount_base_band_error (n : ℕ) {x y : ℝ}
    (hy : primeErrorStart ≤ y) (hyx : y ≤ x) (hsq : x ≤ y ^ 2) :
    |(roughCount x y : ℝ) -
        x * buchstab (Real.log x / Real.log y) / Real.log y| ≤
      buchstabBandConstant n *
        (buchstabRemainder y * (x / Real.log y) + y / Real.log y) := by
  have hy0 := (wu609_bands_pos hy).1
  have hly := (wu609_bands_pos hy).2
  have hx0 := hy0.trans_le hyx
  have hr := buchstabRemainder_nonneg hy
  exact (roughCount_base_remainder_error hy hyx hsq).trans
    (mul_le_mul_of_nonneg_right (by linarith [buchstabBandConstant_ge n]) (by positivity))

theorem roughCount_buchstab_band_error_unrestricted (k : ℕ) {x y : ℝ}
    (hy : primeErrorStart ≤ y) (hyx : y ≤ x) (hxy : x ≤ y ^ k) :
    |(roughCount x y : ℝ) -
        x * buchstab (Real.log x / Real.log y) / Real.log y| ≤
      buchstabBandConstant k *
        (buchstabRemainder y * (x / Real.log y) + y / Real.log y) := by
  induction k generalizing x y with
  | zero =>
    apply wu609_roughCount_base_band_error 0 hy hyx
    have hy1 : 1 ≤ y := by linarith [primeErrorStart_spec.1]
    exact hxy.trans (pow_le_pow_right₀ hy1 (by omega))
  | succ k ih =>
    by_cases hsq : x ≤ y ^ 2
    · exact wu609_roughCount_base_band_error (k + 1) hy hyx hsq
    have hxy2 : y ^ 2 ≤ x := (lt_of_not_ge hsq).le
    have hy0 := (wu609_bands_pos hy).1
    have hly := (wu609_bands_pos hy).2
    have hy1 : 1 < y := by linarith [primeErrorStart_spec.1]
    have hx1 := hy1.trans_le hyx
    have hx0 : 0 < x := hy0.trans_le hyx
    have hyb : y ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hxy2
    have hC : 0 ≤ buchstabBandConstant k := by linarith [buchstabBandConstant_ge k]
    have hr := buchstabRemainder_nonneg hy
    have hcommon : 0 ≤ buchstabRemainder y * (x / Real.log y) := by positivity
    have hrec :
        |(∑ p ∈ primesIco y (Real.sqrt x), (roughCount (x / p) p : ℝ)) -
          ∑ p ∈ primesIco y (Real.sqrt x), buchstabPrimeKernel x p| ≤
        buchstabBandConstant k * (7 * (buchstabRemainder y * (x / Real.log y))) := by
      calc
        _ = |∑ p ∈ primesIco y (Real.sqrt x),
            ((roughCount (x / p) p : ℝ) - buchstabPrimeKernel x p)| := by
          rw [Finset.sum_sub_distrib]
        _ ≤ ∑ p ∈ primesIco y (Real.sqrt x),
            |(roughCount (x / p) p : ℝ) - buchstabPrimeKernel x p| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ primesIco y (Real.sqrt x), buchstabBandConstant k *
            (buchstabRemainder p * ((x / p) / Real.log p) + (p : ℝ) / Real.log p) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hpstart, hpx, hxp⟩ := buchstab_subproblem_band hy hxy hp
          have hp1 : 1 < (p : ℝ) := by linarith [primeErrorStart_spec.1]
          rw [buchstabPrimeKernel_eq_subproblem hx0 hp1]
          exact ih hpstart hpx hxp
        _ = buchstabBandConstant k *
            ∑ p ∈ primesIco y (Real.sqrt x),
              (buchstabRemainder p * ((x / p) / Real.log p) + (p : ℝ) / Real.log p) := by
          rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_buchstabRemainder_errors_le hy hxy2) hC
    have hterminal := roughCount_sqrt_error_le hy hxy2
    have hkernel := buchstabPrimeKernel_sum_Ico_error_le_unrestricted hy hxy2
    change _ ≤ 106 * buchstabRemainder y * (x / Real.log y) at hkernel
    have he :
        (roughCount x y : ℝ) - x * buchstab (Real.log x / Real.log y) / Real.log y =
        ((roughCount x (Real.sqrt x) : ℝ) - x / Real.log x) +
        ((∑ p ∈ primesIco y (Real.sqrt x), (roughCount (x / p) p : ℝ)) -
          ∑ p ∈ primesIco y (Real.sqrt x), buchstabPrimeKernel x p) +
        ((∑ p ∈ primesIco y (Real.sqrt x), buchstabPrimeKernel x p) -
          x / Real.log x *
            ((Real.log x / Real.log y) * buchstab (Real.log x / Real.log y) - 1)) := by
      rw [roughCount_buchstab_sqrt hx1.le hyb, wu609_buchstab_main_decomposition hx1 hy1]
      ring
    have htotal :
        |(roughCount x y : ℝ) -
          x * buchstab (Real.log x / Real.log y) / Real.log y| ≤
        (7 * buchstabBandConstant k + 111) *
          (buchstabRemainder y * (x / Real.log y)) := by
      rw [he]
      calc
        _ ≤ |(roughCount x (Real.sqrt x) : ℝ) - x / Real.log x| +
            |(∑ p ∈ primesIco y (Real.sqrt x), (roughCount (x / p) p : ℝ)) -
              ∑ p ∈ primesIco y (Real.sqrt x), buchstabPrimeKernel x p| +
            |(∑ p ∈ primesIco y (Real.sqrt x), buchstabPrimeKernel x p) -
              x / Real.log x *
                ((Real.log x / Real.log y) * buchstab (Real.log x / Real.log y) - 1)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ 5 * (buchstabRemainder y * (x / Real.log y)) +
            buchstabBandConstant k * (7 * (buchstabRemainder y * (x / Real.log y))) +
            106 * buchstabRemainder y * (x / Real.log y) := by
          exact add_le_add (add_le_add hterminal hrec) hkernel
        _ = _ := by ring
    apply htotal.trans
    rw [buchstabBandConstant_succ]
    have hboundary : 0 ≤ y / Real.log y := by positivity
    have hconstant := buchstabBandConstant_ge k
    nlinarith

end LiLiuPrereqBuchstab

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalContinuousRectangle

namespace Wu2008DoubleSieve

open Set MeasureTheory

open scoped BigOperators

def continuousRectangle {n : ℕ} (A B : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun i => Icc (A i) (B i))

theorem continuousRectangle_integrable {n : ℕ} (A B : Fin n → ℝ)
    (hA : ∀ i, 1 / 10 ≤ A i) :
    IntegrableOn continuousDensity (continuousRectangle A B) := by
  change Integrable _ ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict _)
  rw [continuousRectangle, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (fun i => continuousReciprocal_integrable (hA i))

theorem continuousRectangle_factorization {n : ℕ} (A B : Fin n → ℝ)
    (hAB : ∀ i, A i ≤ B i) :
    (∫ t in continuousRectangle A B, continuousDensity t) =
      ∏ i, ∫ x in A i..B i, 1 / x := by
  change (∫ t, continuousDensity t ∂((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict _)) = _
  rw [continuousRectangle, Measure.restrict_pi_pi]
  unfold continuousDensity
  rw [integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (hAB i)]

theorem continuousReciprocal_nonneg {A B : ℝ} (hA : 1 / 10 ≤ A) :
    0 ≤ ∫ x in Icc A B, 1 / x := by
  apply setIntegral_nonneg measurableSet_Icc
  intro x hx
  exact div_nonneg zero_le_one (by linarith [hx.1])

theorem continuousReciprocal_le {A B : ℝ} (hA : 1 / 10 ≤ A) (hAB : A ≤ B) :
    (∫ x in Icc A B, 1 / x) ≤ 10 * (B - A) := by
  calc
    _ ≤ ∫ _x in Icc A B, (10 : ℝ) := by
      apply setIntegral_mono_on (continuousReciprocal_integrable hA)
        (continuousOn_const.integrableOn_Icc) measurableSet_Icc
      intro x hx
      apply (div_le_iff₀ (by linarith [hx.1] : 0 < x)).mpr
      linarith [hx.1]
    _ = _ := by rw [setIntegral_const, Real.volume_real_Icc_of_le hAB]; simp [mul_comm]

theorem continuousCube_integral_eq_pow (n : ℕ) :
    (∫ t in continuousCube n, continuousDensity t) =
      (∫ x in Icc (1 / 10 : ℝ) (1 / 2), 1 / x) ^ n := by
  change (∫ t, continuousDensity t ∂((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict _)) = _
  rw [continuousCube, Measure.restrict_pi_pi]
  unfold continuousDensity
  rw [integral_fintype_prod_eq_prod]
  simp

theorem continuousCube_integral_bounds (n : ℕ) :
    0 ≤ (∫ t in continuousCube n, continuousDensity t) ∧
      (∫ t in continuousCube n, continuousDensity t) ≤ (4 : ℝ) ^ n := by
  rw [continuousCube_integral_eq_pow]
  have h0 := continuousReciprocal_nonneg (A := (1 / 10 : ℝ)) (B := 1 / 2) (le_refl _)
  have h4 := continuousReciprocal_le (A := (1 / 10 : ℝ)) (B := 1 / 2) (le_refl _) (by norm_num)
  norm_num only [show (10 : ℝ) * (1 / 2 - 1 / 10) = 4 by norm_num] at h4
  exact ⟨pow_nonneg h0 _, pow_le_pow_left₀ h0 h4 _⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalPrimeRectangleIntegral

namespace Wu2008DoubleSieve

open Set Filter Real MeasureTheory LiLiuPrereqBuchstab

open scoped Topology

theorem primeRectangle_integral_threshold (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ A B : Fin n → ℝ,
      (∀ i, 1 / 10 ≤ A i) → (∀ i, A i ≤ B i) → (∀ i, B i ≤ 1 / 2) →
      IntegrableOn continuousDensity (continuousRectangle A B) ∧
        |primeRectangleMass R A B -
          ∫ t in continuousRectangle A B, continuousDensity t| < ε := by
  obtain ⟨T, hT, h⟩ := primeRectangle_uniform_threshold n ε hε
  refine ⟨T, hT, ?_⟩
  intro R hR A B hA hAB hB
  refine ⟨continuousRectangle_integrable A B hA, ?_⟩
  rw [continuousRectangle_factorization A B hAB]
  exact h R hR A B hA hAB hB

end Wu2008DoubleSieve

end
