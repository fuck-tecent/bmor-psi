import Mathlib
import Conjectures.Goldbach.LiLiuHypothesisSRefutation
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.LiLiuOddCharacterProjection

open ConditionalGoldbach GoldbachSpectral435 MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BPC

/-! ### The objects of the statement -/

def yv (u : ℝ) : ℝ := 8 * (u - 1 / 2)

def bfun : ℝ → ℝ := by
  classical
  exact fun u => if |yv u| < 1 then Real.exp (-1 / (1 - yv u ^ 2)) else 0

def bMass : ℝ := ∫ u : ℝ, bfun u ^ 2

def bmean : ℝ := (∫ u : ℝ, yv u ^ 2 * bfun u ^ 2) / bMass

def gfun (u : ℝ) : ℝ := (yv u ^ 2 - bmean) * bfun u

def gMass : ℝ := ∫ u : ℝ, gfun u ^ 2

def f0 (u : ℝ) : ℝ := bfun u / Real.sqrt bMass

def f1 (u : ℝ) : ℝ := gfun u / Real.sqrt gMass

def Dop (f : ℝ → ℝ) (u : ℝ) : ℝ := f u / 2 - u * deriv f u

def Uc : ℝ := Real.exp 2 / (2 * Real.pi) *
  ((∫ u in Set.Ioi (0 : ℝ), Dop f0 u ^ 2) + ∫ u in Set.Ioi (0 : ℝ), Dop f1 u ^ 2)

def XX (N m : ℕ) : ℝ := ((N : ℝ) ^ m) ^ 2

def taper : ℝ → ℕ → ℝ := by
  classical
  exact fun X n =>
    if (n : ℝ) ≤ Real.sqrt X then 1
    else if (n : ℝ) ≤ X then Real.log (X / n) / Real.log (Real.sqrt X)
    else 0

def gramColumn (N : ℕ) [NeZero N] (m : ℕ) (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊XX N m⌋₊,
    (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n * (n : ℂ) ^ (-(1 / 2 + s)) *
      (↑(taper (XX N m) n) : ℂ)

def twin : ℕ → ℝ := by
  classical
  exact fun p => if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def sigma : ℕ → ℝ := by
  classical
  exact fun N => 2 * (∏' p : ℕ, twin p) *
    ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))

def diagonal : ℕ → ℂ → ℕ → ℂ := by
  classical
  exact fun N w n =>
    if 0 < n ∧ Nat.Coprime n N then
      (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0

def euler : ℕ → ℂ → ℕ → ℂ := by
  classical
  exact fun N w p =>
    if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1

def gammaRatio : ℂ → ℂ := fun s =>
  Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)

def logDerivL (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)

def fullKernel (N : ℕ) [NeZero N] (s z : ℂ) : ℂ := by
  classical
  exact
    let w := s + star z
    let P := (2 / (N.totient : ℂ)) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
        logDerivL N χ s * star (logDerivL N χ z)
    let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
      (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
    (P - (∑' n : ℕ, diagonal N w n) - M) / ((1 + s) * (1 + star z))

def cutKernel (N : ℕ) [NeZero N] (m : ℕ) (s z : ℂ) : ℂ := by
  classical
  exact
    let w := s + star z
    let P := (2 / (N.totient : ℂ)) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
        gramColumn N m χ s * star (gramColumn N m χ z)
    let diag := ∑ n ∈ Finset.Icc 1 ⌊XX N m⌋₊,
      (↑(taper (XX N m) n) : ℂ) ^ 2 * diagonal N w n
    let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
      (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
    (P - diag - M) / ((1 + s) * (1 + star z))

def rieszP (N : ℕ) (f : ℝ → ℝ) (v : HardySpace (alpha N) beta) : Prop :=
  Filter.EventuallyEq (MeasureTheory.ae (hardyMeasure (alpha N) beta)) (fun τ : ℝ => v τ)
    (fun τ : ℝ =>
      let u := Real.exp (-τ) / N
      (↑(Real.sqrt u * Dop f u / (Real.sqrt (2 * Real.pi) * hardyWeight (alpha N) beta τ)) : ℂ))

/-! ### Generic lemmas on the Hardy space -/

theorem line_re_im (s : ℂ) : line s.re s.im = s := by
  unfold line
  exact Complex.re_add_im s

theorem line_re (x t : ℝ) : (line x t).re = x := by simp [line]

theorem line_im (x t : ℝ) : (line x t).im = t := by simp [line]

theorem one_add_ne_zero {s : ℂ} (hs : 0 ≤ s.re) : (1 : ℂ) + s ≠ 0 := by
  intro h
  have h2 := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h2
  linarith

theorem inner_eval {a b : ℝ} {s : ℂ} (hs : s ∈ strip a b) (ψ : HardySpace a b) :
    inner ℂ (evaluationVector s) ψ = fourierLaplace ψ s :=
  (evaluationVector_spec hs ψ).symm

theorem quarter_bound {a b : ℝ} (ha0 : 0 < a) (g : ℂ → ℂ) (B : ℝ)
    (hbound : ∀ s : ℂ, s.re ∈ Icc a b → ‖g s‖ ≤ B * (1 + |s.im|) ^ (1 / 4 : ℝ)) :
    ∀ x ∈ Icc a b, ∀ t : ℝ,
      ‖g (line x t) / (1 + line x t)‖ ^ 2 ≤ 4 * B ^ 2 * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  intro x hx t
  have h1 := hbound (line x t) (by rw [line_re]; exact hx)
  rw [line_im] at h1
  have h2 := one_add_line_norm_lower (lt_of_lt_of_le ha0 hx.1).le t
  have hpos : 0 < 1 + |t| := by positivity
  have h3 : 0 < ‖1 + line x t‖ := lt_of_lt_of_le (by positivity) h2
  change ‖g (line x t) / (1 + line x t)‖ ^ 2 ≤ _
  rw [norm_div, div_pow, div_le_iff₀ (by positivity)]
  have h4 : ‖g (line x t)‖ ^ 2 ≤ B ^ 2 * (1 + |t|) ^ (1 / 2 : ℝ) := by
    have h5 : ‖g (line x t)‖ ^ 2 ≤ (B * (1 + |t|) ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h6 : ((1 + |t|) ^ (1 / 4 : ℝ)) ^ 2 = (1 + |t|) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      norm_num
    rw [mul_pow, h6] at h5
    exact h5
  have h5 : ((1 + |t|) / 2) ^ 2 ≤ ‖1 + line x t‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h6 : (1 + |t|) ^ (-(3 / 2 : ℝ)) * (1 + |t|) ^ 2 = (1 + |t|) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (1 + |t|) 2, ← Real.rpow_add hpos]
    norm_num
  calc ‖g (line x t)‖ ^ 2 ≤ B ^ 2 * (1 + |t|) ^ (1 / 2 : ℝ) := h4
    _ = 4 * B ^ 2 * (1 + |t|) ^ (-(3 / 2 : ℝ)) * ((1 + |t|) / 2) ^ 2 := by
      rw [← h6]
      ring
    _ ≤ 4 * B ^ 2 * (1 + |t|) ^ (-(3 / 2 : ℝ)) * ‖1 + line x t‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left h5
      positivity

theorem colvec_exists {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g {s : ℂ | 0 < s.re}) (B : ℝ)
    (hbound : ∀ s : ℂ, s.re ∈ Icc a b → ‖g s‖ ≤ B * (1 + |s.im|) ^ (1 / 4 : ℝ)) :
    ∃ ψ : HardySpace a b, (∀ s ∈ strip a b, fourierLaplace ψ s = g s / (1 + s)) ∧
      ‖ψ‖ ^ 2 = (∫ t : ℝ, ‖g (line a t) / (1 + line a t)‖ ^ 2) +
        ∫ t : ℝ, ‖g (line b t) / (1 + line b t)‖ ^ 2 := by
  have hdiff : DifferentiableOn ℂ (fun s => g s / (1 + s)) {s : ℂ | 0 < s.re} := by
    apply hg.div
    · exact (differentiableOn_const _).add differentiableOn_id
    · exact fun s hs => one_add_ne_zero (le_of_lt hs)
  have hhol : DifferentiableOn ℂ (fun s => g s / (1 + s)) (strip a b) :=
    hdiff.mono (fun s hs => lt_trans ha0 hs.1)
  have hc : ContinuousOn (fun s => g s / (1 + s)) {s : ℂ | s.re ∈ Icc a b} :=
    hdiff.continuousOn.mono (fun s hs => lt_of_lt_of_le ha0 hs.1)
  have hM : Integrable (fun t : ℝ => 4 * B ^ 2 * (1 + |t|) ^ (-(3 / 2 : ℝ))) :=
    hardy_decay_integrable.const_mul _
  have hbd : ∀ x ∈ Icc a b, ∀ t : ℝ,
      ‖(fun s => g s / (1 + s)) (line x t)‖ ^ 2 ≤ 4 * B ^ 2 * (1 + |t|) ^ (-(3 / 2 : ℝ)) :=
    quarter_bound ha0 g B hbound
  obtain ⟨ψ, hψ, h1, h2⟩ := hardy_column_of_closedStrip_majorant hab hhol hc hM hbd
  refine ⟨ψ, hψ, ?_⟩
  rw [boundaryTraces_norm_sq hab ψ, l2_norm_sq_integral, l2_norm_sq_integral]
  congr 1
  · apply integral_congr_ae
    filter_upwards [h1] with t ht
    rw [ht]
  · apply integral_congr_ae
    filter_upwards [h2] with t ht
    rw [ht]

def colvec (a b : ℝ) (g : ℂ → ℂ) : HardySpace a b := by
  classical
  exact if h : ∃ ψ : HardySpace a b, (∀ s ∈ strip a b, fourierLaplace ψ s = g s / (1 + s)) ∧
      ‖ψ‖ ^ 2 = (∫ t : ℝ, ‖g (line a t) / (1 + line a t)‖ ^ 2) +
        ∫ t : ℝ, ‖g (line b t) / (1 + line b t)‖ ^ 2
    then Classical.choose h else 0

theorem colvec_spec {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g {s : ℂ | 0 < s.re}) (B : ℝ)
    (hbound : ∀ s : ℂ, s.re ∈ Icc a b → ‖g s‖ ≤ B * (1 + |s.im|) ^ (1 / 4 : ℝ)) :
    (∀ s ∈ strip a b, fourierLaplace (colvec a b g) s = g s / (1 + s)) ∧
      ‖colvec a b g‖ ^ 2 = (∫ t : ℝ, ‖g (line a t) / (1 + line a t)‖ ^ 2) +
        ∫ t : ℝ, ‖g (line b t) / (1 + line b t)‖ ^ 2 := by
  have h := colvec_exists ha0 hab g hg B hbound
  unfold colvec
  rw [dite_eq_left h]
  exact Classical.choose_spec h

def Jdecay : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))

theorem Jdecay_nonneg : 0 ≤ Jdecay := integral_nonneg (fun t => by positivity)

theorem colvec_norm_le {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g {s : ℂ | 0 < s.re}) (B : ℝ)
    (hbound : ∀ s : ℂ, s.re ∈ Icc a b → ‖g s‖ ≤ B * (1 + |s.im|) ^ (1 / 4 : ℝ)) :
    ‖colvec a b g‖ ^ 2 ≤ 8 * B ^ 2 * Jdecay := by
  rw [(colvec_spec ha0 hab g hg B hbound).2]
  have hq := quarter_bound ha0 g B hbound
  have hi : Integrable (fun t : ℝ => 4 * B ^ 2 * (1 + |t|) ^ (-(3 / 2 : ℝ))) :=
    hardy_decay_integrable.const_mul _
  have h1 : (∫ t : ℝ, ‖g (line a t) / (1 + line a t)‖ ^ 2) ≤ 4 * B ^ 2 * Jdecay := by
    rw [Jdecay, ← integral_const_mul]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => by positivity)) hi
      (Filter.Eventually.of_forall (hq a ⟨le_rfl, hab.le⟩))
  have h2 : (∫ t : ℝ, ‖g (line b t) / (1 + line b t)‖ ^ 2) ≤ 4 * B ^ 2 * Jdecay := by
    rw [Jdecay, ← integral_const_mul]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => by positivity)) hi
      (Filter.Eventually.of_forall (hq b ⟨hab.le, le_rfl⟩))
  linarith

theorem logDeriv_quarter (N : ℕ) [NeZero N] (hN4 : 4 ≤ N) (grh : GRH N) {a b : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ χ : Character N, χ ≠ 1 → ∀ s : ℂ, s.re ∈ Icc a b →
      ‖logDerivative χ s‖ ≤ B * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := logDerivative_uniform_bound a b ha0 hab
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  refine ⟨C * (64 * (2 * (N : ℝ)) ^ (1 / 4 : ℝ)), by positivity, ?_⟩
  intro χ hχ s hs
  have h1 := h N inferInstance hN4 grh χ hχ s.re hs s.im
  rw [line_re_im] at h1
  calc ‖logDerivative χ s‖ ≤ C * Real.log (N * (|s.im| + 2)) ^ 2 := h1
    _ ≤ C * ((64 * (2 * (N : ℝ)) ^ (1 / 4 : ℝ)) * (1 + |s.im|) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (logarithm_square_le_quarter_power hN1 s.im) hC.le
    _ = _ := by ring

theorem logDeriv_diffOn (N : ℕ) [NeZero N] (grh : GRH N) (χ : Character N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (logDerivative χ) {s : ℂ | 0 < s.re} := fun s hs =>
  (logDerivative_analyticAt_of_GRH grh χ hχ hs).differentiableAt.differentiableWithinAt

/-! ### The frozen kernel and uniqueness of the realizing operator -/

theorem fullKernel_eq (N : ℕ) [NeZero N] (s z : ℂ) : fullKernel N s z = weightedKernel N s z := by
  have hzeta : (1 : ℂ) - s - starRingEnd ℂ z = 1 - (s + starRingEnd ℂ z) := sub_sub ..
  rw [weightedKernel, ConditionalGoldbach.residual, characterKernel, continuedModel,
    GoldbachSpectral435.original_series, starRingEnd_self_apply, hzeta]
  rfl

theorem T_unique (N : ℕ) [NeZero N] (even : Even N) (big : Real.exp 10 < (N : ℝ)) (grh : GRH N)
    (ha : alpha N < beta) (T : HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta)
    (hT : ∀ s z : ℂ, s ∈ strip (alpha N) beta → z ∈ strip (alpha N) beta →
      ∃ k : HardySpace (alpha N) beta, (∀ v, fourierLaplace v z = inner ℂ k v) ∧
        fourierLaplace (T k) s = fullKernel N s z) (hTsa : IsSelfAdjoint T) :
    T = residualOperator ha N := by
  have hR : IsSelfAdjoint (residualOperator ha N) := (proposition_5_3 N even big grh ha).2.2.2.1
  have key : ∀ z ∈ strip (alpha N) beta,
      T (evaluationVector z) = residualOperator ha N (evaluationVector z) := by
    intro z hz
    apply fourierLaplace_injective_strip ha
    intro s hs
    obtain ⟨k, hk, hTk⟩ := hT s z hs hz
    have hkz : k = evaluationVector z := by
      apply ext_inner_right ℂ
      intro v
      exact (hk v).symm.trans (inner_eval hz v).symm
    rw [hkz] at hTk
    rw [hTk, fullKernel_eq, proposition_5_4_kernel_pairing N even big grh ha s z hs hz]
    exact (evaluationVector_spec hs _).symm
  have symm : ∀ (S : HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta),
      IsSelfAdjoint S → ∀ x y, inner ℂ x (S y) = inner ℂ (S x) y := by
    intro S hS x y
    have h := ContinuousLinearMap.adjoint_inner_left S y x
    rw [hS.adjoint_eq] at h
    exact h.symm
  apply ContinuousLinearMap.ext
  intro h
  apply fourierLaplace_injective_strip ha
  intro s hs
  rw [← inner_eval hs, ← inner_eval hs, symm T hTsa, symm _ hR, key s hs]

/-! ### The taper -/

theorem XX_sqrt (N m : ℕ) : Real.sqrt (XX N m) = (N : ℝ) ^ m := by
  unfold XX
  exact Real.sqrt_sq (by positivity)

theorem XX_floor (N m : ℕ) : ⌊XX N m⌋₊ = (N ^ m) ^ 2 := by
  have h : XX N m = (((N ^ m) ^ 2 : ℕ) : ℝ) := by
    unfold XX
    push_cast
    ring
  rw [h, Nat.floor_natCast]

theorem XX_gt_one {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) : 1 < XX N m := by
  have h2 : (2 : ℝ) ≤ (N : ℝ) ^ m := by
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    calc (2 : ℝ) ≤ N := hN'
      _ = (N : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (N : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
  unfold XX
  nlinarith

theorem taper_of_le {X : ℝ} {n : ℕ} (h : (n : ℝ) ≤ Real.sqrt X) : taper X n = 1 := by
  unfold taper
  rw [if_pos h]

theorem taper_of_gt {X : ℝ} (hX : 1 < X) {n : ℕ} (h : X < (n : ℝ)) : taper X n = 0 := by
  have hs : Real.sqrt X ≤ X := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  unfold taper
  rw [if_neg (not_le.mpr (lt_of_le_of_lt hs h)), if_neg (not_le.mpr h)]

theorem taper_mem {X : ℝ} (hX : 1 < X) (n : ℕ) : 0 ≤ taper X n ∧ taper X n ≤ 1 := by
  have hs1 : 1 < Real.sqrt X := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hX)
  unfold taper
  by_cases h1 : (n : ℝ) ≤ Real.sqrt X
  · rw [if_pos h1]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [if_neg h1]
    by_cases h2 : (n : ℝ) ≤ X
    · rw [if_pos h2]
      have hn : Real.sqrt X < n := not_le.mp h1
      have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hn
      have hlogpos : 0 < Real.log (Real.sqrt X) := Real.log_pos hs1
      have hXn : 1 ≤ X / n := by
        rw [le_div_iff₀ hnpos]
        linarith
      have hXn2 : X / n ≤ Real.sqrt X := by
        rw [div_le_iff₀ hnpos]
        calc X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt (by linarith)).symm
          _ ≤ Real.sqrt X * n := mul_le_mul_of_nonneg_left hn.le (Real.sqrt_nonneg _)
      constructor
      · exact div_nonneg (Real.log_nonneg hXn) hlogpos.le
      · rw [div_le_one hlogpos]
        exact Real.log_le_log (by linarith) hXn2
    · rw [if_neg h2]
      exact ⟨le_rfl, zero_le_one⟩

/-! ### Column vectors -/

def cpowg (n : ℕ) (s : ℂ) : ℂ := (n : ℂ) ^ (-(1 / 2 + s))

theorem cpowg_diff (n : ℕ) (hn : 0 < n) : Differentiable ℂ (cpowg n) := by
  unfold cpowg
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  exact Differentiable.const_cpow (by fun_prop) (Or.inl hn0)

theorem cpowg_norm (n : ℕ) (hn : 0 < n) (s : ℂ) : ‖cpowg n s‖ = (n : ℝ) ^ (-(1 / 2 + s.re)) := by
  unfold cpowg
  rw [Complex.norm_natCast_cpow_of_pos hn]
  congr 1
  simp

theorem cpowg_bound (n : ℕ) (hn : 0 < n) {a : ℝ} (s : ℂ) (hs : a ≤ s.re) :
    ‖cpowg n s‖ ≤ (n : ℝ) ^ (-(1 / 2 + a)) * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
  rw [cpowg_norm n hn]
  have h1 : (n : ℝ) ^ (-(1 / 2 + s.re)) ≤ (n : ℝ) ^ (-(1 / 2 + a)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  have h2 : (1 : ℝ) ≤ (1 + |s.im|) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
  have h3 : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 + a)) := by positivity
  nlinarith

def cvec (N n : ℕ) : HardySpace (alpha N) beta := colvec (alpha N) beta (cpowg n)

theorem cvec_spec (N : ℕ) (big : Real.exp 10 < (N : ℝ)) (n : ℕ) (hn : 0 < n) :
    (∀ s ∈ strip (alpha N) beta, fourierLaplace (cvec N n) s = cpowg n s / (1 + s)) ∧
      ‖cvec N n‖ ^ 2 ≤ 8 * ((n : ℝ) ^ (-(1 / 2 + alpha N))) ^ 2 * Jdecay := by
  have ha0 := large_alpha_pos big
  have ha := (large_parameters big).2.2
  have hb : ∀ s : ℂ, s.re ∈ Icc (alpha N) beta →
      ‖cpowg n s‖ ≤ (n : ℝ) ^ (-(1 / 2 + alpha N)) * (1 + |s.im|) ^ (1 / 4 : ℝ) :=
    fun s hs => cpowg_bound n hn s hs.1
  exact ⟨(colvec_spec ha0 ha _ (cpowg_diff n hn).differentiableOn _ hb).1,
    colvec_norm_le ha0 ha _ (cpowg_diff n hn).differentiableOn _ hb⟩

def avec (N : ℕ) [NeZero N] (χ : Character N) : HardySpace (alpha N) beta :=
  colvec (alpha N) beta (logDerivative χ)

theorem avec_spec (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (grh : GRH N)
    (χ : Character N) (hχ : χ ≠ 1) :
    ∀ s ∈ strip (alpha N) beta, fourierLaplace (avec N χ) s = logDerivative χ s / (1 + s) := by
  have ha0 := large_alpha_pos big
  have ha := (large_parameters big).2.2
  obtain ⟨B, _, hB⟩ := logDeriv_quarter N (large_parameters big).1 grh ha0 ha.le
  exact (colvec_spec ha0 ha _ (logDeriv_diffOn N grh χ hχ) B (hB χ hχ)).1

def bvec (N : ℕ) [NeZero N] (m : ℕ) (χ : Character N) : HardySpace (alpha N) beta :=
  ∑ n ∈ Finset.Icc 1 ⌊XX N m⌋₊,
    ((↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n * (↑(taper (XX N m) n) : ℂ)) • cvec N n

theorem bvec_spec (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (m : ℕ) (χ : Character N) :
    ∀ s ∈ strip (alpha N) beta,
      fourierLaplace (bvec N m χ) s = gramColumn N m χ s / (1 + s) := by
  intro s hs
  rw [← inner_eval hs]
  unfold bvec gramColumn
  rw [inner_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [inner_smul_right, inner_eval hs, (cvec_spec N big n hn0).1 s hs]
  unfold cpowg
  ring

/-! ### The difference operator: rank-one pieces -/

def Dp (N : ℕ) [NeZero N] (m : ℕ) : HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta :=
  ∑ χ ∈ oddCharacters N, (((2 / (N.totient : ℝ) : ℝ)) : ℂ) •
    (InnerProductSpace.rankOne ℂ (avec N χ) (avec N χ) -
      InnerProductSpace.rankOne ℂ (bvec N m χ) (bvec N m χ))

def tw (N m n : ℕ) : ℝ := by
  classical
  exact (1 - taper (XX N m) n ^ 2) *
    (if 0 < n ∧ Nat.Coprime n N then ArithmeticFunction.vonMangoldt n ^ 2 else 0)

def Dd (N m : ℕ) : HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta :=
  ∑' n : ℕ, ((tw N m n : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (cvec N n) (cvec N n)

def Aop (N : ℕ) [NeZero N] (m : ℕ) (ha : alpha N < beta) :
    HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta :=
  residualOperator ha N - Dp N m + Dd N m

theorem sa_ofReal (r : ℝ) : IsSelfAdjoint ((r : ℝ) : ℂ) := by
  rw [isSelfAdjoint_iff]
  exact Complex.conj_ofReal r

theorem sa_rank {a b : ℝ} (x : HardySpace a b) :
    IsSelfAdjoint (InnerProductSpace.rankOne ℂ x x) :=
  (InnerProductSpace.isPositive_rankOne_self x).isSelfAdjoint

theorem Dp_sa (N : ℕ) [NeZero N] (m : ℕ) : IsSelfAdjoint (Dp N m) := by
  unfold Dp
  refine isSelfAdjoint_sum
    (R := HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta) _ ?_
  intro χ _
  exact (sa_ofReal _).smul ((sa_rank _).sub (sa_rank _))

theorem Dd_sa (N m : ℕ) : IsSelfAdjoint (Dd N m) := by
  unfold Dd
  rw [isSelfAdjoint_iff]
  have h := tsum_star (α := HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta)
    (L := SummationFilter.unconditional ℕ) (f := fun n : ℕ => ((tw N m n : ℝ) : ℂ) •
      InnerProductSpace.rankOne ℂ (cvec N n) (cvec N n))
  rw [h]
  congr 1
  funext n
  exact ((sa_ofReal _).smul (sa_rank _)).star_eq

theorem tw_nonneg {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (n : ℕ) : 0 ≤ tw N m n := by
  obtain ⟨h0, h1⟩ := taper_mem (XX_gt_one hN hm) n
  unfold tw
  apply mul_nonneg
  · nlinarith
  · split_ifs
    · positivity
    · exact le_rfl

theorem tw_le {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (n : ℕ) :
    tw N m n ≤ ArithmeticFunction.vonMangoldt n ^ 2 := by
  obtain ⟨h0, h1⟩ := taper_mem (XX_gt_one hN hm) n
  have hL : 0 ≤ ArithmeticFunction.vonMangoldt n ^ 2 := by positivity
  unfold tw
  split_ifs
  · nlinarith
  · simp only [mul_zero]
    exact hL

theorem tw_eq_zero_of_not {N m n : ℕ} (h : ¬ (0 < n ∧ Nat.Coprime n N)) : tw N m n = 0 := by
  unfold tw
  rw [ite_eq_right h, mul_zero]

theorem tw_eq_zero_of_le {N m n : ℕ} (h : (n : ℝ) ≤ (N : ℝ) ^ m) : tw N m n = 0 := by
  unfold tw
  rw [taper_of_le (by rw [XX_sqrt]; exact h)]
  norm_num

theorem diag_norm (N : ℕ) (w : ℂ) (n : ℕ) :
    ‖diagonal N w n‖ = if 0 < n ∧ Nat.Coprime n N then
      ‖(mangoldt n : ℂ) ^ 2 / (n : ℂ) ^ (1 + w)‖ else 0 := by
  unfold diagonal
  split_ifs
  · rfl
  · exact norm_zero

theorem diag_summable (N : ℕ) {w : ℂ} (hw : 0 < w.re) : Summable (diagonal N w) := by
  apply Summable.of_norm
  simp only [diag_norm]
  exact diagonalSeries_summable N hw

theorem Dd_summable (N : ℕ) (big : Real.exp 10 < (N : ℝ)) (m : ℕ) (hm : 1 ≤ m) :
    Summable (fun n : ℕ => ((tw N m n : ℝ) : ℂ) •
      InnerProductSpace.rankOne ℂ (cvec N n) (cvec N n)) := by
  have hN4 := (large_parameters big).1
  have ha0 := large_alpha_pos big
  apply Summable.of_norm
  have hw : 0 < (((2 * alpha N : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith
  have hs := (diagonalSeries_summable N hw).mul_left (8 * Jdecay)
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hs
  rw [norm_smul, InnerProductSpace.norm_rankOne, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tw_nonneg (by omega) hm n)]
  by_cases hc : 0 < n ∧ Nat.Coprime n N
  · rw [ite_eq_left hc]
    have hn := hc.1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := (cvec_spec N big n hn).2
    have h2 := tw_le (N := N) (by omega) hm n
    have h3 := tw_nonneg (N := N) (by omega) hm n
    have hnorm : ‖(mangoldt n : ℂ) ^ 2 / (n : ℂ) ^ (1 + ((2 * alpha N : ℝ) : ℂ))‖ =
        ArithmeticFunction.vonMangoldt n ^ 2 * ((n : ℝ) ^ (-(1 / 2 + alpha N))) ^ 2 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Complex.norm_natCast_cpow_of_pos hn, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 + alpha N))) 2,
        ← Real.rpow_mul hnR.le, div_eq_mul_inv, ← Real.rpow_neg hnR.le]
      congr 2
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
      push_cast
      ring
    rw [hnorm]
    have h4 : 0 ≤ ((n : ℝ) ^ (-(1 / 2 + alpha N))) ^ 2 := by positivity
    have h5 : 0 ≤ ‖cvec N n‖ := norm_nonneg _
    have h6 := Jdecay_nonneg
    calc tw N m n * (‖cvec N n‖ * ‖cvec N n‖) = tw N m n * ‖cvec N n‖ ^ 2 := by ring
      _ ≤ tw N m n * (8 * ((n : ℝ) ^ (-(1 / 2 + alpha N))) ^ 2 * Jdecay) :=
        mul_le_mul_of_nonneg_left h1 h3
      _ ≤ ArithmeticFunction.vonMangoldt n ^ 2 *
          (8 * ((n : ℝ) ^ (-(1 / 2 + alpha N))) ^ 2 * Jdecay) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  · rw [ite_eq_right hc, tw_eq_zero_of_not hc]
    simp

theorem Dd_hasSum (N : ℕ) (big : Real.exp 10 < (N : ℝ)) (m : ℕ) (hm : 1 ≤ m)
    (x : HardySpace (alpha N) beta) :
    HasSum (fun n : ℕ => ((tw N m n : ℝ) : ℂ) • (inner ℂ (cvec N n) x • cvec N n))
      (Dd N m x) := by
  have h := (Dd_summable N big m hm).hasSum
  have h2 := (ContinuousLinearMap.apply ℂ (HardySpace (alpha N) beta) x).hasSum h
  simp only [ContinuousLinearMap.apply_apply, smul_apply,
    InnerProductSpace.rankOne_apply] at h2
  exact h2

/-! ### Kernels of the rank-one pieces -/

def Mterm (N : ℕ) (s z : ℂ) : ℂ :=
  (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ (s + star z) *
    (∏' p : ℕ, euler N (s + star z) p) * riemannZeta (1 - (s + star z)) *
    gammaRatio s * gammaRatio (star z)

theorem fullKernel_form (N : ℕ) [NeZero N] (s z : ℂ) :
    fullKernel N s z = ((2 / (N.totient : ℂ)) *
        ∑ χ ∈ oddCharacters N, logDerivative χ s * star (logDerivative χ z) -
      (∑' n : ℕ, diagonal N (s + star z) n) - Mterm N s z) / ((1 + s) * (1 + star z)) := rfl

theorem cutKernel_form (N : ℕ) [NeZero N] (m : ℕ) (s z : ℂ) :
    cutKernel N m s z = ((2 / (N.totient : ℂ)) *
        ∑ χ ∈ oddCharacters N, gramColumn N m χ s * star (gramColumn N m χ z) -
      (∑ n ∈ Finset.Icc 1 ⌊XX N m⌋₊, (↑(taper (XX N m) n) : ℂ) ^ 2 * diagonal N (s + star z) n) -
      Mterm N s z) / ((1 + s) * (1 + star z)) := rfl

theorem inner_col_eval {a b : ℝ} {z : ℂ} (hz : z ∈ strip a b) (ψ : HardySpace a b) :
    inner ℂ ψ (evaluationVector z) = star (fourierLaplace ψ z) := by
  rw [← inner_eval hz, ← inner_conj_symm ψ (evaluationVector z)]
  rfl

theorem Dp_eval (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (grh : GRH N) (m : ℕ)
    (s z : ℂ) (hs : s ∈ strip (alpha N) beta) (hz : z ∈ strip (alpha N) beta) :
    fourierLaplace (Dp N m (evaluationVector z)) s =
      ((2 / (N.totient : ℂ)) *
          ∑ χ ∈ oddCharacters N, logDerivative χ s * star (logDerivative χ z) -
        (2 / (N.totient : ℂ)) *
          ∑ χ ∈ oddCharacters N, gramColumn N m χ s * star (gramColumn N m χ z)) /
        ((1 + s) * (1 + star z)) := by
  rw [← inner_eval hs]
  unfold Dp
  rw [ContinuousLinearMap.sum_apply, inner_sum]
  have hterm : ∀ χ ∈ oddCharacters N,
      inner ℂ (evaluationVector s) (((((2 / (N.totient : ℝ) : ℝ)) : ℂ) •
        (InnerProductSpace.rankOne ℂ (avec N χ) (avec N χ) -
          InnerProductSpace.rankOne ℂ (bvec N m χ) (bvec N m χ))) (evaluationVector z)) =
      (2 / (N.totient : ℂ)) * (logDerivative χ s * star (logDerivative χ z) -
        gramColumn N m χ s * star (gramColumn N m χ z)) / ((1 + s) * (1 + star z)) := by
    intro χ hχ
    have hχ1 : χ ≠ 1 := odd_character_ne_one χ (Finset.mem_filter.mp hχ).2
    rw [smul_apply, sub_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_smul_right, inner_sub_right, inner_smul_right,
      inner_smul_right, inner_eval hs, inner_eval hs, inner_col_eval hz, inner_col_eval hz,
      avec_spec N big grh χ hχ1 s hs, avec_spec N big grh χ hχ1 z hz,
      bvec_spec N big m χ s hs, bvec_spec N big m χ z hz, star_div₀, star_div₀, star_add,
      star_one, div_mul_div_comm, div_mul_div_comm]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib,
    mul_sub]

theorem cpowg_mul_star (n : ℕ) (hn : 0 < n) (s z : ℂ) :
    cpowg n s * star (cpowg n z) = 1 / (n : ℂ) ^ (1 + (s + star z)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold cpowg
  have h1 : star ((n : ℂ) ^ (-(1 / 2 + z))) = (n : ℂ) ^ (-(1 / 2 + star z)) := by
    have h := conj_natCast_cpow n (-(1 / 2 + z))
    rw [starRingEnd_apply, starRingEnd_apply] at h
    rw [h]
    congr 1
    simp only [star_neg, star_add, star_div₀, star_one, star_ofNat]
  have h2 : (1 : ℂ) / (n : ℂ) ^ (1 + (s + star z)) = (n : ℂ) ^ (-(1 + (s + star z))) := by
    rw [Complex.cpow_neg, one_div]
  rw [h1, ← Complex.cpow_add _ _ hn0, h2]
  congr 1
  ring

theorem Dd_eval (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (m : ℕ) (hm : 1 ≤ m)
    (s z : ℂ) (hs : s ∈ strip (alpha N) beta) (hz : z ∈ strip (alpha N) beta) :
    fourierLaplace (Dd N m (evaluationVector z)) s =
      ((∑' n : ℕ, diagonal N (s + star z) n) -
        ∑ n ∈ Finset.Icc 1 ⌊XX N m⌋₊,
          (↑(taper (XX N m) n) : ℂ) ^ 2 * diagonal N (s + star z) n) /
        ((1 + s) * (1 + star z)) := by
  have hN2 : 2 ≤ N := by have := (large_parameters big).1; omega
  have hX := XX_gt_one hN2 hm
  have ha0 := large_alpha_pos big
  have hw : 0 < (s + star z).re := by
    have hzRe : (star z).re = z.re := rfl
    rw [Complex.add_re, hzRe]
    linarith [hs.1, hz.1]
  have h1 := Dd_hasSum N big m hm (evaluationVector z)
  have h2 := (innerSL ℂ (evaluationVector s)).hasSum h1
  simp only [innerSL_apply_apply, inner_smul_right] at h2
  simp only [inner_eval hs] at h2
  have hterm : ∀ n : ℕ, (↑(tw N m n) : ℂ) *
      (inner ℂ (cvec N n) (evaluationVector z) * fourierLaplace (cvec N n) s) =
      ((1 - (↑(taper (XX N m) n) : ℂ) ^ 2) * diagonal N (s + star z) n) /
        ((1 + s) * (1 + star z)) := by
    intro n
    by_cases hc : 0 < n ∧ Nat.Coprime n N
    · have hn := hc.1
      rw [inner_col_eval hz, (cvec_spec N big n hn).1 s hs, (cvec_spec N big n hn).1 z hz,
        star_div₀, star_add, star_one]
      have h3 := cpowg_mul_star n hn s z
      have h4 : diagonal N (s + star z) n =
          (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + (s + star z)) := by
        unfold diagonal
        rw [ite_eq_left hc]
      have h5 : (↑(tw N m n) : ℂ) = (1 - (↑(taper (XX N m) n) : ℂ) ^ 2) *
          (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 := by
        unfold tw
        rw [ite_eq_left hc]
        push_cast
        ring
      rw [h4, h5, div_mul_div_comm, mul_comm (star (cpowg n z)) (cpowg n s), h3]
      ring
    · have h4 : diagonal N (s + star z) n = 0 := by
        unfold diagonal
        rw [ite_eq_right hc]
      rw [tw_eq_zero_of_not hc, h4]
      simp
  simp only [hterm] at h2
  have hsd := diag_summable N hw
  have hfin : ∀ n ∉ Finset.Icc 1 ⌊XX N m⌋₊,
      (↑(taper (XX N m) n) : ℂ) ^ 2 * diagonal N (s + star z) n = 0 := by
    intro n hn
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases hn with hn | hn
    · have hn0 : n = 0 := by omega
      have h4 : diagonal N (s + star z) n = 0 := by
        unfold diagonal
        rw [ite_eq_right (by rw [hn0]; simp)]
      rw [h4, mul_zero]
    · have hgt : XX N m < (n : ℝ) := by
        have := Nat.lt_of_floor_lt (not_le.mp hn)
        exact this
      rw [taper_of_gt hX hgt]
      simp
  have hst : Summable (fun n : ℕ => (↑(taper (XX N m) n) : ℂ) ^ 2 * diagonal N (s + star z) n) :=
    summable_of_ne_finset_zero hfin
  have hsum : (∑' n : ℕ, (1 - (↑(taper (XX N m) n) : ℂ) ^ 2) * diagonal N (s + star z) n) =
      (∑' n : ℕ, diagonal N (s + star z) n) -
        ∑ n ∈ Finset.Icc 1 ⌊XX N m⌋₊,
          (↑(taper (XX N m) n) : ℂ) ^ 2 * diagonal N (s + star z) n := by
    rw [← tsum_eq_sum (L := SummationFilter.unconditional ℕ) hfin, ← hsd.tsum_sub hst]
    congr 1
    funext n
    ring
  rw [← hsum, ← tsum_div_const]
  exact h2.tsum_eq.symm

theorem Aop_realizes (N : ℕ) [NeZero N] (even : Even N) (big : Real.exp 10 < (N : ℝ))
    (grh : GRH N) (m : ℕ) (hm : 1 ≤ m) (ha : alpha N < beta) (s z : ℂ)
    (hs : s ∈ strip (alpha N) beta) (hz : z ∈ strip (alpha N) beta) :
    fourierLaplace (Aop N m ha (evaluationVector z)) s = cutKernel N m s z := by
  have hR : fourierLaplace (residualOperator ha N (evaluationVector z)) s = fullKernel N s z := by
    rw [fullKernel_eq, proposition_5_4_kernel_pairing N even big grh ha s z hs hz]
    exact evaluationVector_spec hs _
  rw [← inner_eval hs]
  unfold Aop
  rw [add_apply, sub_apply, inner_add_right,
    inner_sub_right, inner_eval hs, inner_eval hs, inner_eval hs, Dp_eval N big grh m s z hs hz,
    Dd_eval N big m hm s z hs hz, hR, fullKernel_form, cutKernel_form]
  ring

theorem Aop_sa (N : ℕ) [NeZero N] (even : Even N) (big : Real.exp 10 < (N : ℝ))
    (grh : GRH N) (m : ℕ) (ha : alpha N < beta) : IsSelfAdjoint (Aop N m ha) := by
  have hR : IsSelfAdjoint (residualOperator ha N) := (proposition_5_3 N even big grh ha).2.2.2.1
  have h1 : IsSelfAdjoint (residualOperator ha N - Dp N m) :=
    IsSelfAdjoint.sub (R := HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta)
      hR (Dp_sa N m)
  unfold Aop
  exact IsSelfAdjoint.add (R := HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta)
    h1 (Dd_sa N m)

/-! ### The fixed weights -/

theorem bfun_eq (u : ℝ) : bfun u = expNegInvGlue (1 - yv u ^ 2) := by
  unfold bfun
  by_cases h : |yv u| < 1
  · rw [ite_eq_left h]
    have hp : 0 < 1 - yv u ^ 2 := by
      have := (sq_lt_one_iff_abs_lt_one (yv u)).mpr h
      linarith
    rw [expNegInvGlue, ite_eq_right (not_le.mpr hp)]
    congr 1
    rw [neg_div, one_div]
  · rw [ite_eq_right h]
    have hp : 1 - yv u ^ 2 ≤ 0 := by
      have := (sq_lt_one_iff_abs_lt_one (yv u)).not.mpr h
      linarith
    rw [expNegInvGlue.zero_of_nonpos hp]

theorem yv_contDiff : ContDiff ℝ ∞ yv := by
  unfold yv
  fun_prop

theorem bfun_contDiff : ContDiff ℝ ∞ bfun := by
  have h : bfun = fun u => expNegInvGlue (1 - yv u ^ 2) := funext bfun_eq
  rw [h]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (yv_contDiff.pow 2))

theorem bfun_nonneg (u : ℝ) : 0 ≤ bfun u := by
  rw [bfun_eq]
  exact expNegInvGlue.nonneg _

theorem bfun_supp {u : ℝ} (h : bfun u ≠ 0) : u ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
  by_contra hc
  apply h
  unfold bfun
  apply ite_eq_right
  intro habs
  apply hc
  have h2 := abs_lt.mp habs
  unfold yv at h2
  constructor <;> linarith [h2.1, h2.2]

theorem bfun_pos_of {u : ℝ} (h : |yv u| < 1) : 0 < bfun u := by
  rw [bfun_eq]
  apply expNegInvGlue.pos_of_pos
  have := (sq_lt_one_iff_abs_lt_one (yv u)).mpr h
  linarith

theorem yv_symm (u : ℝ) : yv (1 - u) = -yv u := by
  unfold yv
  ring

theorem bfun_symm (u : ℝ) : bfun (1 - u) = bfun u := by
  rw [bfun_eq, bfun_eq, yv_symm]
  congr 1
  ring

theorem gfun_contDiff : ContDiff ℝ ∞ gfun := by
  unfold gfun
  exact ((yv_contDiff.pow 2).sub contDiff_const).mul bfun_contDiff

theorem gfun_supp {u : ℝ} (h : gfun u ≠ 0) : u ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
  unfold gfun at h
  exact bfun_supp (mul_ne_zero_iff.mp h).2

theorem gfun_symm (u : ℝ) : gfun (1 - u) = gfun u := by
  unfold gfun
  rw [bfun_symm, yv_symm]
  ring

theorem cs_of_supp {f : ℝ → ℝ} (hs : ∀ u, f u ≠ 0 → u ∈ Ioo (3 / 8 : ℝ) (5 / 8)) :
    HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (3 / 8 : ℝ)) (b := 5 / 8))
    (fun _ hu => ⟨(hs _ hu).1.le, (hs _ hu).2.le⟩)

theorem sq_int_pos {f : ℝ → ℝ} (hc : Continuous f)
    (hs : ∀ u, f u ≠ 0 → u ∈ Ioo (3 / 8 : ℝ) (5 / 8)) (x : ℝ) (hx : f x ≠ 0) :
    0 < ∫ u : ℝ, f u ^ 2 := by
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x)
    (hc.pow 2) (by simp only [pow_two]; exact (cs_of_supp hs).mul_right)
    (fun u => sq_nonneg (f u))
  exact pow_ne_zero 2 hx

theorem half_abs : |yv (1 / 2)| < 1 := by
  unfold yv
  norm_num

theorem bMass_pos : 0 < bMass :=
  sq_int_pos bfun_contDiff.continuous (fun _ h => bfun_supp h) (1 / 2) (bfun_pos_of half_abs).ne'

theorem gMass_pos : 0 < gMass := by
  by_cases hm : bmean = 0
  · have h9 : |yv (9 / 16)| < 1 := by
      unfold yv
      rw [abs_lt]
      constructor <;> norm_num
    refine sq_int_pos gfun_contDiff.continuous (fun _ h => gfun_supp h) (9 / 16) ?_
    unfold gfun
    rw [hm]
    apply mul_ne_zero
    · unfold yv
      norm_num
    · exact (bfun_pos_of h9).ne'
  · refine sq_int_pos gfun_contDiff.continuous (fun _ h => gfun_supp h) (1 / 2) ?_
    unfold gfun
    apply mul_ne_zero
    · unfold yv
      simpa using hm
    · exact (bfun_pos_of half_abs).ne'

theorem f0_contDiff : ContDiff ℝ ∞ f0 := by
  unfold f0
  exact bfun_contDiff.div_const _

theorem f1_contDiff : ContDiff ℝ ∞ f1 := by
  unfold f1
  exact gfun_contDiff.div_const _

theorem f0_supp {u : ℝ} (h : f0 u ≠ 0) : u ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
  unfold f0 at h
  exact bfun_supp (div_ne_zero_iff.mp h).1

theorem f1_supp {u : ℝ} (h : f1 u ≠ 0) : u ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
  unfold f1 at h
  exact gfun_supp (div_ne_zero_iff.mp h).1

theorem f0_symm (u : ℝ) : f0 (1 - u) = f0 u := by
  unfold f0
  rw [bfun_symm]

theorem f1_symm (u : ℝ) : f1 (1 - u) = f1 u := by
  unfold f1
  rw [gfun_symm]

def mkW (f : ℝ → ℝ) (h : ContDiff ℝ ∞ f) (hs : ∀ u, f u ≠ 0 → u ∈ Ioo (3 / 8 : ℝ) (5 / 8)) :
    FiniteModelWeight f :=
  ⟨h.of_le (by norm_num), 3 / 8, 5 / 8, by norm_num, by norm_num, by norm_num,
    fun u hu => ⟨(hs u hu).1.le, (hs u hu).2.le⟩⟩

def w0 : FiniteModelWeight f0 := mkW f0 f0_contDiff (fun _ h => f0_supp h)

def w1 : FiniteModelWeight f1 := mkW f1 f1_contDiff (fun _ h => f1_supp h)

theorem Dop_zero_off {f : ℝ → ℝ} (hs : ∀ u, f u ≠ 0 → u ∈ Ioo (3 / 8 : ℝ) (5 / 8)) {u : ℝ}
    (hu : u ∉ Icc (3 / 8 : ℝ) (5 / 8)) : Dop f u = 0 := by
  have hopen : IsOpen (Icc (3 / 8 : ℝ) (5 / 8))ᶜ := isClosed_Icc.isOpen_compl
  have hev : f =ᶠ[nhds u] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hu] with v hv
    by_contra hne
    exact hv ⟨(hs v hne).1.le, (hs v hne).2.le⟩
  unfold Dop
  rw [hev.deriv_eq, hev.eq_of_nhds]
  simp

theorem Dop_continuous {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : Continuous (Dop f) := by
  unfold Dop
  exact (h.continuous.div_const 2).sub (continuous_id.mul (h.continuous_deriv (by simp)))

theorem Dop_int_nonneg (f : ℝ → ℝ) : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), Dop f u ^ 2 :=
  setIntegral_nonneg measurableSet_Ioi (fun _ _ => sq_nonneg _)

theorem deriv_symm_half {f : ℝ → ℝ} (hsym : ∀ u, f (1 - u) = f u) : deriv f (1 / 2) = 0 := by
  have h1 : deriv (fun u => f (1 - u)) (1 / 2) = deriv f (1 / 2) := by
    congr 1
    funext u
    exact hsym u
  rw [deriv_comp_const_sub] at h1
  norm_num at h1
  linarith

theorem Uc_pos : 0 < Uc := by
  have hf0 : f0 (1 / 2) ≠ 0 := by
    unfold f0
    exact div_ne_zero (bfun_pos_of half_abs).ne' (Real.sqrt_pos.mpr bMass_pos).ne'
  have hD : Dop f0 (1 / 2) ≠ 0 := by
    unfold Dop
    rw [deriv_symm_half f0_symm]
    simpa using hf0
  have hsupp : ∀ u, Dop f0 u ^ 2 ≠ 0 → u ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    intro u hu
    by_contra hc
    exact hu (by rw [Dop_zero_off (fun _ h => f0_supp h) hc]; norm_num)
  have hset : (∫ u in Set.Ioi (0 : ℝ), Dop f0 u ^ 2) = ∫ u : ℝ, Dop f0 u ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    by_contra hne
    have h1 := (hsupp u hne).1
    exact hu (by rw [Set.mem_Ioi]; linarith)
  have hpos : 0 < ∫ u in Set.Ioi (0 : ℝ), Dop f0 u ^ 2 := by
    rw [hset]
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (1 / 2 : ℝ))
      ((Dop_continuous f0_contDiff).pow 2)
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := (3 / 8 : ℝ)) (b := 5 / 8)) (fun u hu => hsupp u hu))
      (fun u => sq_nonneg _)
    exact pow_ne_zero 2 hD
  unfold Uc
  have h1 := Dop_int_nonneg f1
  have h2 : 0 < Real.exp 2 / (2 * Real.pi) := by positivity
  exact mul_pos h2 (by linarith)

/-! ### Riesz vectors of the fixed weights -/

def tvec (N : ℕ) [NeZero N] (f : ℝ → ℝ) (sf : FiniteModelWeight f) : HardySpace (alpha N) beta :=
  testVector N N (NeZero.pos N) f sf

theorem line_mem (N : ℕ) (lar : Real.exp 10 < (N : ℝ)) : sigmaStar ∈ Ioo (alpha N) beta := by
  have log10 : 10 < Real.log (N : ℝ) := by simpa using Real.log_lt_log (Real.exp_pos _) lar
  unfold sigmaStar alpha beta
  constructor
  · exact (one_div_lt_one_div_of_lt (by norm_num) (by linarith))
  · norm_num

theorem line_strip (N : ℕ) (lar : Real.exp 10 < (N : ℝ)) (t : ℝ) :
    line sigmaStar t ∈ strip (alpha N) beta := by
  have hl := line_mem N lar
  constructor
  · rw [line_re]
    exact hl.1
  · rw [line_re]
    exact hl.2

theorem density_companion' {f : ℝ → ℝ} (hf : Differentiable ℝ f) {u : ℝ} (hu : 0 < u) :
    mellinD (companion f) u = Real.sqrt u * Dop f u := by
  have de := (Real.hasDerivAt_sqrt hu.ne').mul (hf u).hasDerivAt
  have sq := Real.sq_sqrt hu.le
  have nz := (Real.sqrt_pos.mpr hu).ne'
  unfold mellinD Dop companion
  have d : deriv (fun v => Real.sqrt v * f v) u =
      1 / (2 * Real.sqrt u) * f u + Real.sqrt u * deriv f u := de.deriv
  rw [d]
  field_simp
  nlinarith only [sq,
    show (Real.sqrt u) ^ 2 * f u = u * f u by rw [sq],
    show (Real.sqrt u) ^ 2 * u * deriv f u = u * u * deriv f u by rw [sq]]

theorem riesz_tvec (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (f : ℝ → ℝ)
    (sf : FiniteModelWeight f) (v : HardySpace (alpha N) beta) (hv : rieszP N f v) :
    v = tvec N f sf := by
  have np := NeZero.pos N
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let g : ℝ → ℝ := fun t => c * mellinD (companion f) (Real.exp (-t) / (N : ℝ))
  have cf : ContDiff ℝ 3 (companion f) := (FiniteModel.companion_contDiff sf).of_le (by norm_num)
  have support := FiniteModel.companion_support_subset sf
  have cg : Continuous g := by
    apply Continuous.const_mul
    apply (mellinD_contDiff_finite 2 cf).continuous.comp
    fun_prop
  have gs : HasCompactSupport g :=
    (finite_derivativeDensity_hasCompactSupport N np _ _ _ sf.lower_pos support).mul_left
  have htv : tvec N f sf = weightedTestVector (alpha N) beta g cg gs := by
    apply ext_inner_right ℂ
    intro ψ
    have rep := testVector_rep N N np f sf sigmaStar (by norm_num [sigmaStar]) (line_mem N big) ψ
    change paperInner ψ (testVector N N np f sf) =
      paperInner ψ (weightedTestVector (alpha N) beta g cg gs)
    rw [← rep, finiteFunctionalValue_density N np _ cf _ _ support sigmaStar
      (by norm_num [sigmaStar]) (line_mem N big), weightedTestVector_pairing]
    dsimp [g, c]
    push_cast
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    ring
  rw [htv]
  apply Lp.ext
  have hcoe := (weighted_test_memLp (alpha N) beta g cg gs).coeFn_toLp
  refine Filter.EventuallyEq.trans hv ?_
  unfold weightedTestVector
  refine Filter.EventuallyEq.trans ?_ hcoe.symm
  filter_upwards [] with τ
  have hu : 0 < Real.exp (-τ) / (N : ℝ) := div_pos (Real.exp_pos _) (by exact_mod_cast np)
  have hd := density_companion' (f := f) (sf.smooth.differentiable (by norm_num)) hu
  have hw := (hardyWeight_pos (alpha N) beta τ).ne'
  have h2 := (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne'
  dsimp only [g, c]
  rw [hd]
  congr 1
  field_simp

theorem pair_tvec (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (f : ℝ → ℝ)
    (sf : FiniteModelWeight f) (ψ : HardySpace (alpha N) beta) (g : ℂ → ℂ)
    (hψ : ∀ s ∈ strip (alpha N) beta, fourierLaplace ψ s = g s / (1 + s)) :
    inner ℂ (tvec N f sf) ψ = verticalMellin sigmaStar
      (fun s => (N : ℂ) ^ s * mellin (fun u => (companion f u : ℂ)) s * g s) := by
  have rep := testVector_rep N N (NeZero.pos N) f sf sigmaStar (by norm_num [sigmaStar])
    (line_mem N big) ψ
  have h1 : inner ℂ (tvec N f sf) ψ = finiteFunctionalValue N (companion f) sigmaStar ψ :=
    rep.symm
  rw [h1]
  unfold finiteFunctionalValue verticalMellin
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  have hne : (1 : ℂ) + line sigmaStar t ≠ 0 :=
    one_add_ne_zero (by rw [line_re]; norm_num [sigmaStar])
  rw [hψ _ (line_strip N big t)]
  field_simp

theorem pair_a (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (grh : GRH N) (f : ℝ → ℝ)
    (sf : FiniteModelWeight f) (χ : Character N) (hχ : χ ≠ 1) :
    inner ℂ (tvec N f sf) (avec N χ) = -characterSample χ N (companion f) := by
  rw [pair_tvec N big f sf _ _ (avec_spec N big grh χ hχ)]
  have h := nonprincipal_sampling (large_parameters big).1 grh χ hχ N le_rfl (companion f)
    ((FiniteModel.companion_contDiff sf).of_le (by norm_num))
    (FiniteModel.companion_support_subset sf) sigmaStar (by norm_num [sigmaStar])
    (by norm_num [sigmaStar])
  exact h.2

theorem comp_zero {f : ℝ → ℝ} (sf : FiniteModelWeight f) {x : ℝ} (hx : 1 ≤ x) :
    companion f x = 0 := by
  by_contra h
  have h2 := FiniteModel.companion_support_subset sf (Function.mem_support.mpr h)
  linarith [h2.2, sf.upper_lt_one]

theorem pair_c (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (f : ℝ → ℝ)
    (sf : FiniteModelWeight f) (n : ℕ) (hn : 0 < n) :
    inner ℂ (tvec N f sf) (cvec N n) =
      (companion f ((n : ℝ) / N) : ℂ) / (n : ℂ) ^ (1 / 2 : ℂ) := by
  have np := NeZero.pos N
  rw [pair_tvec N big f sf _ _ (cvec_spec N big n hn).1]
  have hfun : (fun s : ℂ => (N : ℂ) ^ s * mellin (fun u => (companion f u : ℂ)) s * cpowg n s) =
      (fun s : ℂ => mellin (fun u => (companion f u : ℂ)) s *
        ((((n : ℝ) / N : ℝ)) : ℂ) ^ (-s) * (1 / (n : ℂ) ^ (1 / 2 : ℂ))) := by
    funext s
    have h := mellin_dirichlet_rescale n N hn np s 1
    unfold cpowg
    rw [Complex.cpow_neg]
    set Mf := mellin (fun u => (companion f u : ℂ)) s
    calc (N : ℂ) ^ s * Mf * ((n : ℂ) ^ (1 / 2 + s))⁻¹
        = Mf * ((N : ℂ) ^ s * (1 / (n : ℂ) ^ (1 / 2 + s))) := by ring
      _ = Mf * (1 / (n : ℂ) ^ (1 / 2 : ℂ) * ((((n : ℝ) / N : ℝ)) : ℂ) ^ (-s)) := by rw [h]
      _ = _ := by ring
  have hpos : 0 < (n : ℝ) / N := div_pos (by exact_mod_cast hn) (by exact_mod_cast np)
  rw [hfun, verticalMellin_mul_const,
    ← compact_mellin_finite_inversion (companion f)
      ((FiniteModel.companion_contDiff sf).of_le (by norm_num)) _ _
      (FiniteModel.companion_support_subset sf) sigmaStar (by norm_num [sigmaStar]) _ hpos]
  ring

theorem sum_Icc_one (K : ℕ) (g : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 K, g n = ∑ i ∈ Finset.range K, g (i + 1) := by
  have h : Finset.Icc 1 K = Finset.Ico 1 (K + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [h, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm]

theorem N_le_floor {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) : N ≤ ⌊XX N m⌋₊ := by
  rw [XX_floor]
  have h1 : N ≤ N ^ m := Nat.le_self_pow (by omega) N
  have h2 : N ^ m ≤ (N ^ m) ^ 2 := Nat.le_self_pow (by norm_num) _
  omega

theorem cast_lt_pow {N m n : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (h : n < N) :
    (n : ℝ) ≤ (N : ℝ) ^ m := by
  have h1 : N ≤ N ^ m := Nat.le_self_pow (by omega) N
  have h2 : n ≤ N ^ m := by omega
  exact_mod_cast h2

theorem pair_b (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (m : ℕ) (hm : 1 ≤ m)
    (f : ℝ → ℝ) (sf : FiniteModelWeight f) (χ : Character N) :
    inner ℂ (tvec N f sf) (bvec N m χ) = characterSample χ N (companion f) := by
  have np := NeZero.pos N
  let h : ℕ → ℂ := fun n => (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n /
    (n : ℂ) ^ (1 / 2 : ℂ) * (companion f ((n : ℝ) / N) : ℂ)
  have hzero : ∀ n : ℕ, N ≤ n → h n = 0 := by
    intro n hn
    have hx : (1 : ℝ) ≤ (n : ℝ) / N := by
      rw [le_div_iff₀ (by exact_mod_cast np)]
      simpa using (show (N : ℝ) ≤ n by exact_mod_cast hn)
    simp only [h, comp_zero sf hx, Complex.ofReal_zero, mul_zero]
  have hcs : characterSample χ N (companion f) = ∑' i : ℕ, h (i + 1) := by
    unfold characterSample
    apply tsum_congr
    intro i
    simp only [h, mangoldt]
    push_cast
    ring
  have hK := N_le_floor (N := N) (m := m) (by omega) hm
  have htsum : (∑' i : ℕ, h (i + 1)) = ∑ i ∈ Finset.range ⌊XX N m⌋₊, h (i + 1) := by
    apply tsum_eq_sum
    intro i hi
    rw [Finset.mem_range, not_lt] at hi
    exact hzero (i + 1) (by omega)
  rw [hcs, htsum, ← sum_Icc_one]
  unfold bvec
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [inner_smul_right, pair_c N big f sf n hn0]
  by_cases hnN : n < N
  · rw [taper_of_le (by rw [XX_sqrt]; exact cast_lt_pow (by omega) hm hnN)]
    simp only [h]
    push_cast
    ring
  · have hx : (1 : ℝ) ≤ (n : ℝ) / N := by
      rw [le_div_iff₀ (by exact_mod_cast np)]
      simpa using (show (N : ℝ) ≤ n by exact_mod_cast (not_lt.mp hnN))
    rw [hzero n (not_lt.mp hnN), comp_zero sf hx]
    simp

/-! ### The difference operator on a Riesz vector -/

theorem Dd_tvec (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (m : ℕ) (hm : 1 ≤ m)
    (f : ℝ → ℝ) (sf : FiniteModelWeight f) : Dd N m (tvec N f sf) = 0 := by
  have np := NeZero.pos N
  have h := Dd_hasSum N big m hm (tvec N f sf)
  have hz : ∀ n : ℕ, ((tw N m n : ℝ) : ℂ) •
      (inner ℂ (cvec N n) (tvec N f sf) • cvec N n) = 0 := by
    intro n
    by_cases hle : (n : ℝ) ≤ (N : ℝ) ^ m
    · rw [tw_eq_zero_of_le hle]
      simp
    · have hn : N ≤ n := by
        by_contra hc
        exact hle (cast_lt_pow (by omega) hm (not_le.mp hc))
      have hx : (1 : ℝ) ≤ (n : ℝ) / N := by
        rw [le_div_iff₀ (by exact_mod_cast np)]
        simpa using (show (N : ℝ) ≤ n by exact_mod_cast hn)
      have h0 : inner ℂ (cvec N n) (tvec N f sf) = 0 := by
        rw [← inner_conj_symm, pair_c N big f sf n (by omega), comp_zero sf hx]
        simp
      rw [h0]
      simp
  simp only [hz] at h
  exact h.unique hasSum_zero

theorem Dp_tvec (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (grh : GRH N) (m : ℕ)
    (hm : 1 ≤ m) (f : ℝ → ℝ) (sf : FiniteModelWeight f) :
    Dp N m (tvec N f sf) = -∑ χ ∈ oddCharacters N,
      ((((2 / (N.totient : ℝ) : ℝ)) : ℂ) * star (characterSample χ N (companion f))) •
        (avec N χ + bvec N m χ) := by
  unfold Dp
  rw [ContinuousLinearMap.sum_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro χ hχ
  have hχ1 := odd_character_ne_one χ (Finset.mem_filter.mp hχ).2
  have ha : inner ℂ (avec N χ) (tvec N f sf) = -star (characterSample χ N (companion f)) := by
    rw [← inner_conj_symm, pair_a N big grh f sf χ hχ1, map_neg]
    rfl
  have hb : inner ℂ (bvec N m χ) (tvec N f sf) = star (characterSample χ N (companion f)) := by
    rw [← inner_conj_symm, pair_b N big m hm f sf χ]
    rfl
  rw [smul_apply, sub_apply, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
    ha, hb]
  module

theorem odd_count (N : ℕ) [NeZero N] (even : Even N) (hN4 : 4 ≤ N) :
    ∑ _χ ∈ oddCharacters N, (2 / (N.totient : ℝ)) = 1 := by
  have h := lemma_3_1_odd_orthogonality N even hN4 1 1
  have hcop : Nat.Coprime (1 * 1) N := by simp
  have h1 : ((1 : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := rfl
  have h2 : ¬ (((1 : ℕ) : ZMod N) = -((1 : ℕ) : ZMod N)) := by
    intro hc
    have h3 : ((2 : ℕ) : ZMod N) = 0 := by
      have h4 : ((1 : ℕ) : ZMod N) + ((1 : ℕ) : ZMod N) = 0 := by
        nth_rewrite 1 [hc]
        exact neg_add_cancel _
      have h5 : ((2 : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) + ((1 : ℕ) : ZMod N) := by
        push_cast
        norm_num
      rw [h5, h4]
    have h6 := (ZMod.natCast_eq_zero_iff 2 N).mp h3
    have h7 := Nat.le_of_dvd (by norm_num) h6
    omega
  rw [ite_eq_left hcop, ite_eq_left h1, ite_eq_right h2, sub_zero] at h
  have h8 : ∀ χ ∈ oddCharacters N, χ ((1 : ℕ) : ZMod N) * (starRingEnd ℂ) (χ ((1 : ℕ) : ZMod N)) = 1 := by
    intro χ _
    simp
  rw [Finset.sum_congr rfl h8, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [Finset.sum_const, nsmul_eq_mul]
  have h9 : ((((oddCharacters N).card : ℝ) * (2 / (N.totient : ℝ)) : ℝ) : ℂ) = 1 := by
    push_cast
    rw [← h]
    ring
  exact_mod_cast h9

theorem characterSample_eq (N : ℕ) [NeZero N] (f : ℝ → ℝ) (sf : FiniteModelWeight f)
    (χ : Character N) :
    characterSample χ N (companion f) = (1 / Real.sqrt (N : ℝ)) *
      ∑ n ∈ Finset.Icc 1 N, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ (n : ZMod N) *
        ((f ((n : ℝ) / N) : ℝ) : ℂ) := by
  have np := NeZero.pos N
  rw [finite_character_sample χ N np f sf, Finset.mul_sum, sum_Icc_one]
  have hlast : f ((N : ℝ) / N) = 0 := by
    have h1 : (N : ℝ) / N = 1 := div_self (by exact_mod_cast np.ne')
    rw [h1]
    by_contra hne
    have h2 := sf.support_subset (Function.mem_support.mpr hne)
    linarith [h2.2, sf.upper_lt_one]
  have hstep : ∀ K : ℕ, ∑ n ∈ Finset.range K, (sampleValue N n f : ℂ) * χ n =
      (∑ i ∈ Finset.range K, (1 / (Real.sqrt (N : ℝ)) : ℂ) *
        ((↑(ArithmeticFunction.vonMangoldt (i + 1)) : ℂ) * χ ((i + 1 : ℕ) : ZMod N) *
          ((f (((i + 1 : ℕ) : ℝ) / N) : ℝ) : ℂ))) -
      (sampleValue N K f : ℂ) * χ K := by
    intro K
    induction K with
    | zero => simp [sampleValue, mangoldt]
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp only [sampleValue, mangoldt]
      push_cast
      ring
  rw [hstep N]
  have hz : (sampleValue N N f : ℂ) = 0 := by
    simp only [sampleValue, hlast]
    simp
  rw [hz, zero_mul, sub_zero]

theorem sample_bound (N : ℕ) [NeZero N] (even : Even N) (big : Real.exp 10 < (N : ℝ))
    (f : ℝ → ℝ) (sf : FiniteModelWeight f) (hs : ∀ u, f u ≠ 0 → u ∈ Ioo (3 / 8 : ℝ) (5 / 8))
    (hsym : ∀ u, f (1 - u) = f u) (B : ℝ) (hB : ∀ u, |f u| ≤ B) :
    ∑ χ ∈ oddCharacters N, (2 / (N.totient : ℝ)) * ‖characterSample χ N (companion f)‖ ^ 2 ≤
      B ^ 2 * (Real.log 4 + 4) * Real.log N := by
  classical
  have hN4 := (large_parameters big).1
  have np := NeZero.pos N
  have hNR : (0 : ℝ) < N := by exact_mod_cast np
  have hlogN : 0 < Real.log (N : ℝ) := (large_parameters big).2.1
  let w : ℕ → ℝ := fun n => f ((n : ℝ) / N)
  have hw : ∀ n : ℕ, w n ≠ 0 → 3 * n ≥ N ∧ 3 * n ≤ 2 * N := by
    intro n hn
    have h1 := hs _ hn
    have h2 : (3 / 8 : ℝ) * N < n := by
      have := h1.1
      rwa [lt_div_iff₀ hNR] at this
    have h3 : (n : ℝ) < 5 / 8 * N := by
      have := h1.2
      rwa [div_lt_iff₀ hNR] at this
    constructor
    · have : (N : ℝ) ≤ 3 * n := by linarith
      exact_mod_cast this
    · have : (3 * n : ℝ) ≤ 2 * N := by linarith
      exact_mod_cast this
  have ocp := Conjectures.Goldbach.LiLiuOddCharacterProjection N w even hN4 hw
  have hlhs : ∑ χ ∈ oddCharacters N, (2 / (N.totient : ℝ)) *
      ‖characterSample χ N (companion f)‖ ^ 2 =
      (2 / (N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N, (if χ (-1 : ZMod N) = -1 then
          ‖(1 / Real.sqrt (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) * (w n : ℂ)‖ ^ 2 else 0) := by
    rw [← Finset.mul_sum]
    congr 1
    unfold oddCharacters
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro χ _
    split_ifs
    · rw [characterSample_eq N f sf χ]
    · rfl
  have hgold : 0 ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
      (if Nat.Coprime (n * (N - n)) N then
        (ArithmeticFunction.vonMangoldt n : ℝ) * (ArithmeticFunction.vonMangoldt (N - n) : ℝ) *
          w n * w (N - n) else 0) := by
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro n hn
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    split_ifs
    · have hwn : w (N - n) = w n := by
        simp only [w]
        rw [Nat.cast_sub hnN, sub_div, div_self hNR.ne']
        exact hsym _
      rw [hwn]
      have h1 : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have h2 : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt (N - n) :=
        ArithmeticFunction.vonMangoldt_nonneg
      have h3 : 0 ≤ w n * w n := mul_self_nonneg _
      calc (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n) *
            (w n * w n) := by positivity
        _ = _ := by ring
    · exact le_rfl
  have hdiag : (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (if Nat.Coprime n N then
      (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 * (w n) ^ 2 else 0) ≤
      B ^ 2 * (Real.log 4 + 4) * Real.log N := by
    have hterm : ∀ n ∈ Finset.Icc 1 N, (if Nat.Coprime n N then
        (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 * (w n) ^ 2 else 0) ≤
        (B ^ 2 * Real.log N) * ArithmeticFunction.vonMangoldt n := by
      intro n hn
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hnN := (Finset.mem_Icc.mp hn).2
      have h1 : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have h2 : ArithmeticFunction.vonMangoldt n ≤ Real.log N :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN))
      have h3 : (w n) ^ 2 ≤ B ^ 2 := by
        have := hB ((n : ℝ) / N)
        exact sq_le_sq' (by linarith [abs_le.mp this]) (abs_le.mp this).2
      have h4 : (0 : ℝ) ≤ B ^ 2 := sq_nonneg _
      have h5 : (0 : ℝ) ≤ (w n) ^ 2 := sq_nonneg _
      split_ifs
      · calc (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 * (w n) ^ 2
            = ArithmeticFunction.vonMangoldt n * (w n) ^ 2 * ArithmeticFunction.vonMangoldt n := by ring
          _ ≤ Real.log N * B ^ 2 * ArithmeticFunction.vonMangoldt n := by
            apply mul_le_mul_of_nonneg_right _ h1
            exact mul_le_mul h2 h3 h5 hlogN.le
          _ = _ := by ring
      · positivity
    have hpsi : ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℝ) ≤
        (Real.log 4 + 4) * N := by
      have h1 := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) hNR.le
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at h1
      refine le_trans ?_ h1
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        rw [Finset.mem_Icc] at hn ⊢
        exact ⟨by omega, hn.2⟩
      · intro n _ _
        exact ArithmeticFunction.vonMangoldt_nonneg
    calc (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (if Nat.Coprime n N then
          (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 * (w n) ^ 2 else 0)
        ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
            (B ^ 2 * Real.log N) * ArithmeticFunction.vonMangoldt n :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = (1 / (N : ℝ)) * ((B ^ 2 * Real.log N) *
            ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / (N : ℝ)) * ((B ^ 2 * Real.log N) * ((Real.log 4 + 4) * N)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hpsi (by positivity)
      _ = B ^ 2 * (Real.log 4 + 4) * Real.log N := by
          field_simp
  rw [hlhs]
  linarith [ocp, hgold, hdiag]

/-! ### Mean square of the logarithmic derivative near the critical line -/

theorem cauchy_integrable {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) :
    Integrable (fun t : ℝ => (δ ^ 2 + (t - γ) ^ 2)⁻¹) := by
  have h1 : Integrable (fun x : ℝ => (1 + (x / δ) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div hδ.ne'
  have h2 := (h1.comp_sub_right γ).const_mul (δ ^ 2)⁻¹
  refine h2.congr (Filter.Eventually.of_forall (fun t => ?_))
  have hd : δ ^ 2 ≠ 0 := by positivity
  have hpos : 0 < δ ^ 2 + (t - γ) ^ 2 := by positivity
  field_simp

theorem cauchy_integral {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) :
    ∫ t : ℝ, (δ ^ 2 + (t - γ) ^ 2)⁻¹ = Real.pi / δ := by
  have h0 : ∀ t : ℝ, (δ ^ 2 + (t - γ) ^ 2)⁻¹ =
      (δ ^ 2)⁻¹ * (fun x : ℝ => (1 + (x / δ) ^ 2)⁻¹) (t - γ) := by
    intro t
    have hd : δ ^ 2 ≠ 0 := by positivity
    have hpos : 0 < δ ^ 2 + (t - γ) ^ 2 := by positivity
    field_simp
  simp_rw [h0]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => (1 + (x / δ) ^ 2)⁻¹) γ,
    MeasureTheory.Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) δ, integral_univ_inv_one_add_sq,
    abs_of_pos hδ]
  simp only [smul_eq_mul]
  field_simp

theorem ws_cs {ι : Type*} (s : Finset ι) (w g : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * g i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * g i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * g i)
  have e1 : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * g i) = ∑ i ∈ s, w i * g i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have e2 : ∑ i ∈ s, Real.sqrt (w i) ^ 2 = ∑ i ∈ s, w i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.sq_sqrt (hw i hi)]
  have e3 : ∑ i ∈ s, (Real.sqrt (w i) * g i) ^ 2 = ∑ i ∈ s, w i * g i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [e1, e2, e3] at h
  exact h

def logB (N : ℕ) (t₀ : ℝ) : ℝ := Real.log (100 * (N : ℝ) * (5 + |t₀|) ^ 2)

theorem logDeriv_line_cont (N : ℕ) [NeZero N] (grh : GRH N) (χ : Character N) (hχ : χ ≠ 1)
    {δ : ℝ} (hδ : 0 < δ) : Continuous (fun t : ℝ => logDerivative χ (line δ t)) := by
  apply (logDeriv_diffOn N grh χ hχ).continuousOn.comp_continuous
  · unfold line
    fun_prop
  · intro t
    change 0 < (line δ t).re
    rw [line_re]
    exact hδ


end BPC
end
