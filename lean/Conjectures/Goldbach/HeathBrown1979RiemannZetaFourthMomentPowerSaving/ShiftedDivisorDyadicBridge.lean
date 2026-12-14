import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.SingleGaussOffDiag
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorMainTerm
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorDyadicWindow
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace HeathBrown1979

open Real MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

noncomputable section

/-- Oscillatory shifted-divisor asymptotic on one smooth dyadic block. -/
def HasPerShiftOscWeil : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ (h : ℕ) (M t A : ℝ) (W : ℝ → ℂ),
      1 ≤ h → 4 ≤ M → (h : ℝ) ≤ M ^ (1 / 3 : ℝ) → 4 ≤ t → 0 ≤ A →
      ContDiff ℝ 4 W →
      (∀ x : ℝ, x ∉ Icc (M / 2) (4 * M) → W x = 0) →
      (∀ k : ℕ, k ≤ 4 → ∀ x : ℝ, ‖iteratedDeriv k W x‖ ≤ A * M ^ (-(k : ℝ))) →
      ‖(∑ m ∈ Finset.Icc 1 ⌊4 * M⌋₊,
          ((m.divisors.card * (m + h).divisors.card : ℕ) : ℂ) * W (m : ℝ) *
            ((((m : ℝ) + (h : ℝ)) / (m : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) -
        ∫ x in (M / 2)..(4 * M),
          W x * ((((x + (h : ℝ)) / x : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
            ((estermannC2 h : ℂ) * (Real.log x) ^ 2 +
              (estermannC1 h : ℂ) * Real.log x + (estermannC0 h : ℂ))‖
      ≤ C * (A * M) * M ^ (-(1 / 4 : ℝ) + δ) * (1 + t * (h : ℝ) / M)

theorem singleGaussWindowIntegral_eq_gaussWinMain (T : ℝ) (f : ℝ → ℝ) :
    singleGaussWindowIntegral T f =
      ∫ t in (T / 4)..(2 * T), gaussWinMain (T / 2) T (T ^ (7 / 8 : ℝ)) t * f t := rfl

/-- The unrestricted log formula also takes nonzero values on the negative axis:
`Real.log (-x) = Real.log x`. It cannot be used as a supported test on `ℝ`. -/
theorem dyadic_raw_weight_support_counterexample :
    ∃ t : ℝ, 4 ≤ t ∧ ∃ x : ℝ, x ∉ Icc (4 / 2 : ℝ) (4 * 4) ∧
      (dyadPhi 2 (Real.log x / Real.log 2) : ℂ) *
        (gCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * x * (x + 1)))) : ℂ) /
          (Real.sqrt (x * (x + 1)) : ℂ) ≠ 0 := by
  have hpi := Real.pi_gt_three
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)
  have hp := Real.sqrt_nonneg 12
  have hs1 : 1 ≤ Real.sqrt 12 := by nlinarith
  have hc := gCDF_add_neg 0
  have hw := w0_add_neg 0
  simp only [neg_zero] at hc hw
  have hlog : Real.log (-4) / Real.log 2 = 2 := by
    rw [Real.log_neg_eq_log, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    norm_num
  have hphi : dyadPhi 2 2 = 1 / 2 := by
    norm_num [dyadPhi, w0_eq_zero_of_ge (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    linarith
  refine ⟨2 * Real.pi * Real.sqrt 12, by nlinarith [mul_le_mul_of_nonneg_left hs1 Real.pi_pos.le],
    -4, by norm_num, ?_⟩
  have hratio : (2 * Real.pi * Real.sqrt 12) ^ 2 /
      (4 * Real.pi ^ 2 * (-4) * (-4 + 1)) = 1 := by
    field_simp [Real.pi_ne_zero]
    nlinarith only [hs]
  rw [hlog, hphi, hratio, Real.log_one, show gCDF 0 = 1 / 2 by linarith]
  norm_num

theorem gCDF_contDiff : ContDiff ℝ (⊤ : ℕ∞) gCDF := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (hasDerivAt_gCDF x).differentiableAt, ?_⟩
  rw [show deriv gCDF = _ from funext fun x => (hasDerivAt_gCDF x).deriv]
  fun_prop

private lemma dbGaussianMonomial (k : ℕ) (x : ℝ) :
    |x| ^ k * Real.exp (-(x ^ 2) / 4) ≤ k.factorial * Real.exp 1 := by
  have h := (Finset.single_le_sum (f := fun n : ℕ => |x| ^ n / n.factorial)
    (fun n _ => by positivity) (Finset.mem_range_succ_iff.mpr (le_refl k))).trans
      (Real.sum_le_exp_of_nonneg (abs_nonneg x) (k + 1))
  have h' := (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp h
  have hab : |x| - x ^ 2 / 4 ≤ 1 := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]; nlinarith only [sq_nonneg (x - 2)]
    · rw [abs_of_neg hx]; nlinarith only [sq_nonneg (x + 2)]
  calc _ ≤ (Real.exp |x| * k.factorial) * Real.exp (-(x ^ 2) / 4) := by gcongr
    _ = k.factorial * Real.exp (|x| - x ^ 2 / 4) := by
      rw [neg_div, Real.exp_sub, Real.exp_neg]
      ring
    _ ≤ _ := by gcongr

private lemma dbGaussianPolynomial (P : Polynomial ℝ) :
    ∃ B : ℝ, ∀ z : ℝ, |P.eval z * Real.exp (-(z^2) / 4)| ≤ B := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨A,hA⟩ := hp
    obtain ⟨B,hB⟩ := hq
    refine ⟨A+B, fun z => ?_⟩
    rw [Polynomial.eval_add, add_mul]
    exact (abs_add_le ..).trans (add_le_add (hA z) (hB z))
  | monomial n a =>
    refine ⟨|a| * (n.factorial * Real.exp 1), fun z => ?_⟩
    rw [Polynomial.eval_monomial, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (dbGaussianMonomial n z) (abs_nonneg _)

private lemma dbGaussianJet (k : ℕ) :
    ∃ P : Polynomial ℝ, iteratedDeriv (k+1) gCDF = fun z =>
      P.eval z * Real.exp (-(z^2) / 4) := by
  induction k with
  | zero =>
    refine ⟨Polynomial.C (1 / (2 * Real.sqrt Real.pi)), funext fun z => ?_⟩
    simpa using (hasDerivAt_gCDF z).deriv
  | succ k ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨P.derivative - Polynomial.C (1/2) * Polynomial.X * P, ?_⟩
    rw [iteratedDeriv_succ, hP]
    funext z
    have he := (((hasDerivAt_pow 2 z).neg.div_const 4).exp)
    have hd : HasDerivAt (fun v : ℝ => P.eval v * Real.exp (-(v^2) / 4)) _ z :=
      (P.hasDerivAt z).mul he
    rw [hd.deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring

private def dbEnvelope (B : ℕ → ℝ) (n : ℕ) : ℝ := 1 + ∑ k ∈ Finset.range (n+1), |B k|

private lemma dbEnvelope_pos (B : ℕ → ℝ) (n : ℕ) : 0 < dbEnvelope B n := by
  unfold dbEnvelope
  positivity

private lemma dbEnvelope_le (B : ℕ → ℝ) {k n : ℕ} (hk : k ≤ n) : B k ≤ dbEnvelope B n := by
  apply (le_abs_self _).trans
  have h := Finset.single_le_sum (f := fun k => |B k|) (fun k _ => abs_nonneg (B k))
    (Finset.mem_range_succ_iff.mpr hk)
  unfold dbEnvelope
  linarith

/-- Every fixed finite jet of the Gaussian CDF is uniformly bounded on the entire real line. -/
theorem gCDF_uniform_jet (n : ℕ) : ∃ B : ℝ, 0 < B ∧
    ∀ k : ℕ, k ≤ n → ∀ z : ℝ, ‖iteratedDeriv k gCDF z‖ ≤ B := by
  have step (k : ℕ) : ∃ B : ℝ, ∀ z : ℝ, ‖iteratedDeriv k gCDF z‖ ≤ B := by
    cases k with
    | zero =>
      exact ⟨1, fun z => by simpa [Real.norm_eq_abs, abs_of_nonneg (gCDF_bounds z).1]
        using (gCDF_bounds z).2⟩
    | succ k =>
      obtain ⟨P,hP⟩ := dbGaussianJet k
      simpa only [hP,Real.norm_eq_abs] using dbGaussianPolynomial P
  choose B hB using step
  exact ⟨dbEnvelope B n, dbEnvelope_pos .., fun k hk z => (hB k z).trans (dbEnvelope_le B hk)⟩

/-! Rescale `x = M y`, `a = h / M`. Only `a` is compact: the translation
`L = log(t²/(4π²M²))` of the Gaussian CDF can be arbitrarily large or small. -/

private structure DBJets (F : ℝ × ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ p, ContDiff ℝ 4 (F p)
  bound : ∃ B : ℝ, 0 < B ∧ ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 (1/4) →
    ∀ x ∈ Icc (1/2 : ℝ) 4, ∀ k : ℕ, k ≤ 4 → ‖iteratedDeriv k (F p) x‖ ≤ B

private lemma dbJets_translate (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (a : ℝ × ℝ → ℝ) (ha : ∀ p, p.1 ∈ Icc 0 (1/4) → a p ∈ Icc 0 (1/4)) :
    DBJets (fun p y => f (y + a p)) := by
  refine ⟨fun p => (hf.of_le (by simp)).comp (contDiff_id.add contDiff_const), ?_⟩
  have step (k : ℕ) := (isCompact_Icc (a := (0 : ℝ)) (b := 5)).exists_bound_of_continuousOn
    (hf.continuous_iteratedDeriv k (by simp)).continuousOn
  choose B hB using step
  refine ⟨dbEnvelope B 4, dbEnvelope_pos .., fun p hp x hx k hk => ?_⟩
  rw [iteratedDeriv_comp_add_const]
  exact (hB k (x + a p) ⟨by linarith only [hx.1,(ha p hp).1],
    by linarith only [hx.2,(ha p hp).2]⟩).trans (dbEnvelope_le B hk)

private lemma dbJets_fixed (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    DBJets (fun _ y => f y) := by
  simpa only [add_zero] using dbJets_translate f hf (fun _ => 0) (by intro; norm_num)

private lemma DBJets.add {F H : ℝ × ℝ → ℝ → ℝ} (hf : DBJets F) (hh : DBJets H) :
    DBJets (fun p x => F p x + H p x) := by
  obtain ⟨A,hA,hf'⟩ := hf.bound
  obtain ⟨B,hB,hh'⟩ := hh.bound
  refine ⟨fun p => (hf.smooth p).add (hh.smooth p), A+B, by positivity, ?_⟩
  intro p hp x hx k hk
  have hle : (k : ℕ∞ω) ≤ 4 := by exact_mod_cast hk
  change ‖iteratedDeriv k (F p + H p) x‖ ≤ _
  rw [iteratedDeriv_add ((hf.smooth p).of_le hle).contDiffAt ((hh.smooth p).of_le hle).contDiffAt]
  exact (norm_add_le ..).trans (add_le_add (hf' p hp x hx k hk) (hh' p hp x hx k hk))

private lemma DBJets.mul {F H : ℝ × ℝ → ℝ → ℝ} (hf : DBJets F) (hh : DBJets H) :
    DBJets (fun p x => F p x * H p x) := by
  obtain ⟨A,hA,hf'⟩ := hf.bound
  obtain ⟨B,hB,hh'⟩ := hh.bound
  let c (k : ℕ) := ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * A * B
  refine ⟨fun p => (hf.smooth p).mul (hh.smooth p), dbEnvelope c 4, dbEnvelope_pos .., ?_⟩
  intro p hp x hx k hk
  have hle : (k : ℕ∞ω) ≤ 4 := by exact_mod_cast hk
  have h := norm_iteratedFDeriv_mul_le (hf.smooth p) (hh.smooth p) x hle
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  refine h.trans ((Finset.sum_le_sum (g := fun i => (k.choose i : ℝ) * A * B) ?_).trans
    (dbEnvelope_le c hk))
  intro i hi
  have hi' := Finset.mem_range_succ_iff.mp hi
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hf' p hp x hx i (hi'.trans hk)) (by positivity))
    (hh' p hp x hx (k-i) (by omega)) (norm_nonneg _) (by positivity)

private lemma DBJets.translate_comp {F : ℝ × ℝ → ℝ → ℝ} (hf : DBJets F) {g : ℝ → ℝ}
    (hs' : ContDiff ℝ 4 g)
    (hj : ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, k ≤ 4 → ∀ z : ℝ, ‖iteratedDeriv k g z‖ ≤ B) :
    DBJets (fun p x => g (p.2 - F p x)) := by
  obtain ⟨A,hA,hf'⟩ := hf.bound
  obtain ⟨B,hB,hg⟩ := hj
  let D := max 1 A
  let c (k : ℕ) := (k.factorial : ℝ) * B * D^k
  have hD : 1 ≤ D := le_max_left ..
  have hs (p : ℝ × ℝ) : ContDiff ℝ 4 (fun v : ℝ => g (p.2 - v)) :=
    hs'.comp (contDiff_const.sub contDiff_id)
  refine ⟨fun p => (hs p).comp (hf.smooth p), dbEnvelope c 4, dbEnvelope_pos .., ?_⟩
  intro p hp x hx k hk
  have hle : (k : ℕ∞ω) ≤ 4 := by exact_mod_cast hk
  change ‖iteratedDeriv k ((fun v : ℝ => g (p.2 - v)) ∘ F p) x‖ ≤ _
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (norm_iteratedFDeriv_comp_le (hs p) (hf.smooth p) hle x (C := B) (D := D) ?_ ?_).trans
    (dbEnvelope_le c hk)
  · intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_comp_const_sub]
    simpa [norm_smul] using hg i (hi.trans hk) (p.2 - F p x)
  · intro i hi hik
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (hf' p hp x hx i (hik.trans hk)).trans ((le_max_right 1 A).trans ?_)
    change D ≤ D^i
    simpa only [pow_one] using pow_le_pow_right₀ hD hi

private lemma DBJets.gauss {F : ℝ × ℝ → ℝ → ℝ} (hf : DBJets F) :
    DBJets (fun p x => gCDF (p.2 - F p x)) :=
  hf.translate_comp (gCDF_contDiff.of_le (by simp)) (gCDF_uniform_jet 4)

private def dbSafe (y : ℝ) : ℝ := 1/4 + (y-1/4) * (1 - w0 (8*y-5/2))

private lemma dbSafe_low {y : ℝ} (hy : y ≤ 1/4) : dbSafe y = 1/4 := by
  simp [dbSafe,w0_eq_one_of_le (by linarith : 8*y-5/2 ≤ -1/2)]

private lemma dbSafe_high {y : ℝ} (hy : 3/8 ≤ y) : dbSafe y = y := by
  rw [dbSafe,w0_eq_zero_of_ge (by linarith : 1/2 ≤ 8*y-5/2)]
  ring

private lemma dbSafe_pos (y : ℝ) : 0 < dbSafe y := by
  rcases le_or_gt y (1/4) with hy | hy
  · rw [dbSafe_low hy]; norm_num
  · unfold dbSafe
    linarith only [mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr (w0_le_one (8*y-5/2)))]

private lemma dbSafe_le_half {y : ℝ} (hy : y ≤ 1/2) : dbSafe y ≤ 1/2 := by
  rcases le_or_gt y (1/4) with hy' | hy'
  · rw [dbSafe_low hy']; norm_num
  · unfold dbSafe
    nlinarith only [hy,mul_nonneg (sub_nonneg.mpr hy'.le) (w0_nonneg (8*y-5/2))]

private lemma dbSafe_smooth : ContDiff ℝ (⊤ : ℕ∞) dbSafe := by
  unfold dbSafe
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (contDiff_const.sub (w0_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))))

private def dbLog (y : ℝ) := Real.log (dbSafe y)
private def dbInv (y : ℝ) := (Real.sqrt (dbSafe y))⁻¹
private def dbBump (y : ℝ) := dyadPhi 1 (dbLog y / Real.log 2)

private lemma dbLog_smooth : ContDiff ℝ (⊤ : ℕ∞) dbLog :=
  dbSafe_smooth.log fun y => (dbSafe_pos y).ne'

private lemma dbInv_smooth : ContDiff ℝ (⊤ : ℕ∞) dbInv :=
  (dbSafe_smooth.sqrt fun y => (dbSafe_pos y).ne').inv fun y =>
    (Real.sqrt_pos.mpr (dbSafe_pos y)).ne'

private lemma dbBump_smooth : ContDiff ℝ (⊤ : ℕ∞) dbBump := by
  exact (dyadPhi_contDiff 1).comp (dbLog_smooth.div_const _)

private lemma dbBump_low {y : ℝ} (hy : y ≤ 1/2) : dbBump y = 0 := by
  apply dyadPhi_eq_zero_of_le
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  have h := Real.log_le_log (dbSafe_pos y) (dbSafe_le_half hy)
  rw [one_div,Real.log_inv] at h
  change Real.log (dbSafe y) ≤ _
  norm_num
  linarith only [h, Real.log_pos (by norm_num : (1:ℝ)<2)]

private lemma dbBump_high {y : ℝ} (hy : 4 ≤ y) : dbBump y = 0 := by
  apply dyadPhi_eq_zero_of_ge
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  have h := Real.log_le_log (by norm_num : (0:ℝ)<4) hy
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at h
  rw [dbLog,dbSafe_high (by linarith)]
  norm_num at h ⊢
  linarith only [h, Real.log_pos (by norm_num : (1:ℝ)<2)]

private def dbProfile (p : ℝ × ℝ) (y : ℝ) :=
  dbBump y * dbInv y * dbInv (y+p.1) * gCDF (p.2 - (dbLog y + dbLog (y+p.1)))

private lemma dbProfile_jets : DBJets dbProfile :=
  (((dbJets_fixed dbBump dbBump_smooth).mul (dbJets_fixed dbInv dbInv_smooth)).mul
    (dbJets_translate dbInv dbInv_smooth Prod.fst (fun _ hp => hp))).mul
    (((dbJets_fixed dbLog dbLog_smooth).add
      (dbJets_translate dbLog dbLog_smooth Prod.fst (fun _ hp => hp))).gauss)

private lemma dbProfile_zero (p : ℝ × ℝ) {y : ℝ} (hy : y ∉ Icc (1/2 : ℝ) 4) :
    dbProfile p y = 0 := by
  rcases not_and_or.mp hy with hl | hr
  · simp [dbProfile,dbBump_low (le_of_not_ge hl)]
  · simp [dbProfile,dbBump_high (le_of_not_ge hr)]

/-- The positive-axis dyadic test at scale `M = 2^j`. In the indexing of
`ShiftedDivisorCore` the partition factor for this scale is `dyadPhi (j+1)`. -/
def dyadicGaussWeight (j : ℤ) (t h x : ℝ) : ℂ :=
  let M := (2 : ℝ)^j
  ((M⁻¹ * dbProfile (h / M, Real.log (t^2 / (4 * Real.pi^2 * M^2))) (M⁻¹*x) : ℝ) : ℂ)

theorem dyadicGaussWeight_contDiff (j : ℤ) (t h : ℝ) :
    ContDiff ℝ 4 (dyadicGaussWeight j t h) := by
  unfold dyadicGaussWeight
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    ((dbProfile_jets.smooth _).comp (contDiff_const.mul contDiff_id)))

theorem dyadicGaussWeight_support (j : ℤ) (t h : ℝ) :
    ∀ x : ℝ, x ∉ Icc ((2:ℝ)^j / 2) (4*(2:ℝ)^j) → dyadicGaussWeight j t h x = 0 := by
  intro x hx
  let M := (2 : ℝ)^j
  have hM : 0 < M := by dsimp [M]; positivity
  have hy : M⁻¹*x ∉ Icc (1/2 : ℝ) 4 := by
    intro hy
    apply hx
    change M/2 ≤ x ∧ x ≤ 4*M
    rw [← div_eq_inv_mul] at hy
    exact ⟨(by linarith only [(le_div_iff₀ hM).mp hy.1]), (div_le_iff₀ hM).mp hy.2⟩
  change ((M⁻¹ * dbProfile _ (M⁻¹*x) : ℝ) : ℂ) = 0
  rw [dbProfile_zero _ hy,mul_zero,Complex.ofReal_zero]

/-- One constant works for every order through four, every dyad, every time,
and every shift in the per-shift Weil range. -/
theorem dyadicGaussWeight_derivatives :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℤ) (t h : ℝ), 0 ≤ h → h ≤ (2:ℝ)^j / 4 →
      ∀ k : ℕ, k ≤ 4 → ∀ x : ℝ,
        ‖iteratedDeriv k (dyadicGaussWeight j t h) x‖ ≤
          (C / (2:ℝ)^j) * ((2:ℝ)^j) ^ (-(k:ℝ)) := by
  obtain ⟨C,hC,hjet⟩ := dbProfile_jets.bound
  refine ⟨C,hC,?_⟩
  intro j t h hh hh' k hk x
  let M := (2 : ℝ)^j
  let p : ℝ × ℝ := (h/M, Real.log (t^2 / (4*Real.pi^2*M^2)))
  have hM : 0 < M := by dsimp [M]; positivity
  have hp : p.1 ∈ Icc 0 (1/4) :=
    ⟨div_nonneg hh hM.le, (div_le_iff₀ hM).mpr (by change h ≤ 1/4*M; linarith only [hh'])⟩
  have hle : (k : ℕ∞ω) ≤ 4 := by exact_mod_cast hk
  have hs : ContDiff ℝ 4 (fun v : ℝ => M⁻¹ * dbProfile p (M⁻¹*v)) :=
    contDiff_const.mul ((dbProfile_jets.smooth p).comp (contDiff_const.mul contDiff_id))
  have hj : ‖iteratedDeriv k (dbProfile p) (M⁻¹*x)‖ ≤ C := by
    by_cases hy : M⁻¹*x ∈ Icc (1/2 : ℝ) 4
    · exact hjet p hp _ hy k hk
    · have he : dbProfile p =ᶠ[𝓝 (M⁻¹*x)] fun _ => 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with v hv
        exact dbProfile_zero p hv
      rw [he.iteratedDeriv_eq k]
      simpa [iteratedDeriv_const] using hC.le
  change ‖iteratedDeriv k (Complex.ofRealLI ∘ fun v : ℝ => M⁻¹ * dbProfile p (M⁻¹*v)) x‖ ≤
    (C/M) * M ^ (-(k:ℝ))
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    hs.contDiffAt hle, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul ((dbProfile_jets.smooth p).of_le hle),
    norm_mul, norm_mul, norm_pow, Real.norm_eq_abs (M⁻¹), abs_of_pos (inv_pos.mpr hM),
    Real.rpow_neg hM.le, Real.rpow_natCast, ← inv_pow]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (by positivity)) (by positivity)).trans_eq
    (by ring)

private lemma dbPhi_shift (j : ℤ) (y : ℝ) :
    dyadPhi (j+1) (y + (j:ℝ)) = dyadPhi 1 y := by
  simp only [dyadPhi,Int.cast_add,Int.cast_one,add_sub_cancel_right,sub_self,Int.cast_zero,sub_zero]
  ring_nf

private lemma dbPhi_low {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1/2) :
    dyadPhi 1 (Real.log y / Real.log 2) = 0 := by
  apply dyadPhi_eq_zero_of_le
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  have h := Real.log_le_log hy hy'
  rw [one_div,Real.log_inv] at h
  norm_num
  linarith only [h, Real.log_pos (by norm_num : (1:ℝ)<2)]

theorem dyadicGaussWeight_eq_of_pos (j : ℤ) {t h x : ℝ} (ht : 0 < t) (hh : 0 ≤ h) (hx : 0 < x) :
    dyadicGaussWeight j t h x =
      (dyadPhi (j+1) (Real.log x / Real.log 2) : ℂ) *
        (gCDF (Real.log (t^2 / (4 * Real.pi^2 * x * (x+h)))) : ℂ) /
          (Real.sqrt (x*(x+h)) : ℂ) := by
  let M := (2 : ℝ)^j
  let y := M⁻¹*x
  let a := h/M
  let L := Real.log (t^2/(4*Real.pi^2*M^2))
  have hM : 0 < M := by dsimp [M]; positivity
  have hy : 0 < y := mul_pos (inv_pos.mpr hM) hx
  have ha : 0 ≤ a := div_nonneg hh hM.le
  have hya : 0 < y+a := add_pos_of_pos_of_nonneg hy ha
  have hMx : M*y = x := by dsimp [y]; field_simp
  have hMh : M*a = h := by dsimp [a]; field_simp
  have hlog : Real.log x / Real.log 2 = Real.log y / Real.log 2 + (j:ℝ) := by
    rw [← hMx,Real.log_mul hM.ne' hy.ne',show Real.log M = (j:ℝ)*Real.log 2 from Real.log_zpow 2 j]
    field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
    ring
  rw [hlog,dbPhi_shift]
  change ((M⁻¹ * dbProfile (a,L) y : ℝ) : ℂ) = _
  by_cases hsmall : y ≤ 1/2
  · simp [dbProfile,dbBump_low hsmall,dbPhi_low hy hsmall]
  have hsy := dbSafe_high (by linarith only [not_le.mp hsmall] : 3/8 ≤ y)
  have hsa := dbSafe_high (by linarith only [not_le.mp hsmall,ha] : 3/8 ≤ y+a)
  have hprod : x*(x+h) = M^2 * (y*(y+a)) := by rw [← hMx,← hMh]; ring
  have hroot : Real.sqrt (x*(x+h)) = M * (Real.sqrt y * Real.sqrt (y+a)) := by
    rw [hprod,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hM.le,Real.sqrt_mul hy.le]
  have hArg : Real.log (t^2/(4*Real.pi^2*x*(x+h))) = L - (Real.log y + Real.log (y+a)) := by
    have heq : t^2/(4*Real.pi^2*x*(x+h)) = (t^2/(4*Real.pi^2*M^2))/(y*(y+a)) := by
      rw [← div_mul_eq_div_div, show 4*Real.pi^2*x*(x+h) = 4*Real.pi^2*(x*(x+h)) by ring,
        hprod]
      ring
    rw [heq,Real.log_div (by positivity) (by positivity),Real.log_mul hy.ne' hya.ne']
  rw [hArg,hroot, dbProfile]
  simp only [dbBump,dbInv,dbLog,hsy,hsa,Complex.ofReal_mul,Complex.ofReal_inv]
  simp [div_eq_mul_inv]
  ring

/-- Even on the positive axis the *unshifted* bump for `j=2` protrudes below
`2^j/2`. This is independent of the behavior of `Real.log` on negatives. -/
theorem dyadic_raw_weight_positive_support_counterexample :
    ∃ x ∈ Ioo (0:ℝ) 2,
      (dyadPhi 2 (Real.log x / Real.log 2) : ℂ) *
        (gCDF (Real.log (4^2 / (4 * Real.pi ^ 2 * x * (x + 1)))) : ℂ) /
          (Real.sqrt (x*(x+1)) : ℂ) ≠ 0 := by
  have hw := w0_add_neg 0
  simp only [neg_zero] at hw
  have hone : dyadPhi 2 1 ≠ 0 := by
    norm_num [dyadPhi,w0_eq_one_of_le (by norm_num : (-1:ℝ) ≤ -1/2)]
    linarith
  have hex : ∃ z ∈ Ioo (0:ℝ) 1, dyadPhi 2 z ≠ 0 := by
    by_contra! h
    have he : EqOn (dyadPhi 2) (fun _ => 0) (Ioo (0:ℝ) 1) := fun z hz => h z hz
    have he' := he.closure (dyadPhi_contDiff 2).continuous continuous_const
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at he'
    exact hone (he' (by norm_num : (1:ℝ) ∈ Icc 0 1))
  obtain ⟨z,hz,hz'⟩ := hex
  let x := (2:ℝ)^z
  have hx : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  have hx' : x < 2 := (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hz.2).trans_eq
    (Real.rpow_one 2)
  have hlog : Real.log x / Real.log 2 = z := by
    rw [show Real.log x = z * Real.log 2 from Real.log_rpow (by norm_num) _]
    exact mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have hm : StrictMono gCDF := strictMono_of_deriv_pos fun v => by
    rw [(hasDerivAt_gCDF v).deriv]; positivity
  have hg (L : ℝ) : 0 < gCDF L := (gCDF_bounds (L-1)).1.trans_lt (hm (by linarith : L-1<L))
  refine ⟨x, ⟨hx,hx'⟩, ?_⟩
  rw [hlog]
  exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hz') (Complex.ofReal_ne_zero.mpr
    (hg _).ne')) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')

/-- Linear functional on the spatial test, before either time smoothing.
The signs and parentheses are definitionally those of `HasPerShiftOscWeil`. -/
def perShiftWeilError (h : ℕ) (M t : ℝ) (W : ℝ → ℂ) : ℂ :=
  (∑ m ∈ Finset.Icc 1 ⌊4 * M⌋₊,
    ((m.divisors.card * (m + h).divisors.card : ℕ) : ℂ) * W (m : ℝ) *
      ((((m : ℝ) + (h : ℝ)) / (m : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) -
  ∫ x in (M / 2)..(4 * M), W x * ((((x + (h : ℝ)) / x : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
    ((estermannC2 h : ℂ) * (Real.log x) ^ 2 + (estermannC1 h : ℂ) * Real.log x + (estermannC0 h : ℂ))

private lemma dbQuarterOfCube {M : ℝ} {h : ℕ} (hM : 4 ≤ M) (hh : (h:ℝ) ≤ M^(1/3:ℝ)) :
    (h:ℝ) ≤ M/4 := by
  by_cases h1 : h ≤ 1
  · linarith only [hM,(by exact_mod_cast h1 : (h:ℝ) ≤ 1)]
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast (by omega : 2 ≤ h)
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg h) hh 3
  rw [← Real.rpow_natCast (M^(1/3:ℝ)),← Real.rpow_mul (by linarith only [hM] : 0 ≤ M)] at hpow
  norm_num at hpow
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 2) (Nat.cast_nonneg h)
  nlinarith only [hpow,hs]

theorem HasPerShiftOscWeil.dyadic_pointwise (H : HasPerShiftOscWeil) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (j : ℤ) (h : ℕ) (t : ℝ),
      let M := (2 : ℝ)^j
      1 ≤ h → 4 ≤ M → (h:ℝ) ≤ M^(1/3:ℝ) → 4 ≤ t →
      ‖perShiftWeilError h M t (dyadicGaussWeight j t h)‖ ≤
        B * M ^ (-(1/4:ℝ)+δ) * (1+t*(h:ℝ)/M) := by
  obtain ⟨C,hC,hW⟩ := H δ hδ
  obtain ⟨A,hA,hjet⟩ := dyadicGaussWeight_derivatives
  refine ⟨C*A,by positivity,?_⟩
  intro j h t M hh hM hh' ht
  have hM0 : 0 < M := by linarith only [hM]
  simpa only [perShiftWeilError,div_mul_cancel₀ _ hM0.ne'] using hW h M t (A/M) (dyadicGaussWeight j t h)
    hh hM hh' ht (by positivity) (dyadicGaussWeight_contDiff ..) (dyadicGaussWeight_support j t h)
    (hjet j t h (Nat.cast_nonneg _) (dbQuarterOfCube hM hh'))

private lemma dbGaussianMass {a b G : ℝ} (hab : a ≤ b) (hG : 0 < G) (u : ℝ) :
    (∫ t in a..b, Real.exp (-((t-u)/G)^2)) ≤ Real.sqrt Real.pi*G := by
  have he (t : ℝ) : -((t-u)/G)^2 = -(1/G^2)*(t-u)^2 := by ring
  simp_rw [he, intervalIntegral.integral_of_le hab]
  have hi := (integrable_exp_neg_mul_sq (by positivity : 0 < 1/G^2)).comp_sub_right u
  refine (MeasureTheory.setIntegral_le_integral hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)).trans_eq ?_
  rw [MeasureTheory.integral_sub_right_eq_self (fun t : ℝ => Real.exp (-(1/G^2)*t^2)) u, integral_gaussian]
  rw [show Real.pi/(1/G^2) = Real.pi*G^2 by simp [div_eq_mul_inv],Real.sqrt_mul Real.pi_pos.le,
    Real.sqrt_sq hG.le]

private lemma dbGaussianNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b G B : ℝ} (hab : a ≤ b) (hG : 0 < G) (u : ℝ) (hB : 0 ≤ B)
    {f : ℝ → E} (hf : ∀ t ∈ Icc a b, ‖f t‖ ≤ B) :
    ‖∫ t in a..b, Real.exp (-((t-u)/G)^2) • f t‖ ≤ Real.sqrt Real.pi * G * B := by
  let g (t : ℝ) := Real.exp (-((t-u)/G)^2)
  have hi : IntervalIntegrable (fun t => g t * B) volume a b :=
    (by dsimp [g]; fun_prop : Continuous (fun t => g t * B)).intervalIntegrable _ _
  have hi' := intervalIntegral.norm_integral_le_of_norm_le (f := fun t => g t • f t) hab
    (Eventually.of_forall fun t ht => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hf t ⟨ht.1.le,ht.2⟩) (Real.exp_pos _).le) hi
  rw [intervalIntegral.integral_mul_const] at hi'
  exact hi'.trans (mul_le_mul_of_nonneg_right (dbGaussianMass hab hG u) hB)

/-- Time-smoothed error for a full spatial dyad. No divisibility or frequency cut is imposed inside
the test. Thus applying the per-shift input does not require differentiating a sharp cutoff. -/
theorem HasPerShiftOscWeil.singleGauss_block (H : HasPerShiftOscWeil) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (j : ℤ) (h : ℕ) (T u : ℝ),
      let M := (2 : ℝ)^j
      let G := T^(7/8:ℝ)
      32 ≤ T → 1 ≤ h → 4 ≤ M → (h:ℝ) ≤ M^(1/3:ℝ) →
      ‖∫ t in (T/8)..(3*T), (Real.exp (-((t-u)/G)^2):ℂ) *
        perShiftWeilError h M t (dyadicGaussWeight j t h)‖ ≤
        B * G * M^(-(1/4:ℝ)+δ) * (1+T*(h:ℝ)/M) := by
  obtain ⟨C,hC,hpt⟩ := H.dyadic_pointwise hδ
  refine ⟨3*Real.sqrt Real.pi*C,by positivity,?_⟩
  intro j h T u M G hT hh hM hh'
  have hM0 : 0 < M := by linarith only [hM]
  have hT0 : 0 < T := by linarith only [hT]
  have hG : 0 < G := Real.rpow_pos_of_pos hT0 _
  let E := M^(-(1/4:ℝ)+δ)
  have hE : 0 < E := Real.rpow_pos_of_pos hM0 _
  have HB : 0 ≤ C*E*(1+3*T*(h:ℝ)/M) := by positivity
  have he := dbGaussianNorm (E := ℂ) (a := T/8) (b := 3*T) (by linarith only [hT]) hG u HB
    (f := fun t => perShiftWeilError h M t (dyadicGaussWeight j t h)) (fun t ht =>
      (hpt j h t hh hM hh' (by linarith only [hT,ht.1])).trans (by
        change C*E*(1+t*(h:ℝ)/M) ≤ _
        gcongr; exact ht.2))
  change ‖∫ t in (T/8)..(3*T), Real.exp (-((t-u)/G)^2) •
    perShiftWeilError h M t (dyadicGaussWeight j t h)‖ ≤ _
  refine he.trans ?_
  change Real.sqrt Real.pi*G*(C*E*(1+3*T*(h:ℝ)/M)) ≤ 3*Real.sqrt Real.pi*C*G*E*(1+T*(h:ℝ)/M)
  calc _ = (Real.sqrt Real.pi*G*C*E)*(1+3*(T*(h:ℝ)/M)) := by ring
    _ ≤ (Real.sqrt Real.pi*G*C*E)*(3*(1+T*(h:ℝ)/M)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

def dyadicEstermannSum (α T t : ℝ) : ℝ :=
  4 * (∑ h ∈ Finset.Icc 1 ⌊T^α⌋₊,
    offDiagMainTerm estermannC2 estermannC1 estermannC0 t h).re

def dyadicEstermannPoly (t : ℝ) : ℝ :=
  mainPolyCoeff2 estermannC2 * (Real.log t)^2 +
    mainPolyCoeff1 estermannC2 estermannC1 * Real.log t +
    mainPolyCoeff0 estermannC2 estermannC1 estermannC0

private lemma dbQuadraticGrowth (b₂ b₁ b₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T t : ℝ}, 32 ≤ T → t ∈ Icc (T/8) (3*T) →
      |b₂ * (Real.log t)^2 + b₁ * Real.log t + b₀| ≤ B * T^η := by
  let r := η/2
  let D := (3:ℝ)^r / r
  have hr : 0 < r := half_pos hη
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨|b₂| * D^2 + |b₁| * D + |b₀| + 1, by positivity, ?_⟩
  intro T t hT ht
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  have ht1 : 1 ≤ t := by linarith only [hT,ht.1]
  have hlog : |Real.log t| ≤ D*T^r := by
    rw [abs_of_nonneg (Real.log_nonneg ht1)]
    refine (Real.log_le_rpow_div (zero_le_one.trans ht1) hr).trans ?_
    calc t^r/r ≤ (3*T)^r/r := by gcongr; exact ht.2
      _ = D*T^r := by rw [Real.mul_rpow (by norm_num) hT0.le]; dsimp [D]; ring
  have he : (T^r)^2 = T^η := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hT0.le]
    congr 1; dsimp [r]; ring
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hlog 2
  rw [mul_pow,he] at hsq
  have hl := hlog.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hT1 (by dsimp [r]; linarith only [hη] : r ≤ η)) hD.le)
  have hsum := (abs_add_le (b₂*(Real.log t)^2+b₁*Real.log t) b₀).trans (add_le_add
    (abs_add_le (b₂*(Real.log t)^2) (b₁*Real.log t)) (le_refl |b₀|))
  rw [abs_mul, abs_mul, abs_pow] at hsum
  refine hsum.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsq (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hl (abs_nonneg _)))
      (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hT1 hη.le))).trans ?_)
  nlinarith only [Real.rpow_nonneg hT0.le η]

/-- Uniform Gaussian mass bound for the complete Estermann main term; it is the real
sum including the conventional factor four, not the norm of the complex main term. -/
theorem estermannMain_singleGauss_bound {α η : ℝ} (hα : 1/8 ≤ α) (hα' : α ≤ 5/24) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T u : ℝ}, 32 ≤ T →
      let G := T^(7/8:ℝ)
      |∫ t in (T/8)..(3*T), Real.exp (-((t-u)/G)^2)*dyadicEstermannSum α T t| ≤ B*G*T^η := by
  obtain ⟨C,hC,hmain⟩ := estermannMain_pointwise_asymp hα hα' hη
  obtain ⟨K,hK,hpoly⟩ := dbQuadraticGrowth (mainPolyCoeff2 estermannC2)
    (mainPolyCoeff1 estermannC2 estermannC1) (mainPolyCoeff0 estermannC2 estermannC1 estermannC0) hη
  refine ⟨Real.sqrt Real.pi*(C+K),by positivity,?_⟩
  intro T u hT G
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  have hG : 0 < G := Real.rpow_pos_of_pos hT0 _
  have hpt (t) (ht : t ∈ Icc (T/8) (3*T)) : ‖dyadicEstermannSum α T t‖ ≤ (C+K)*T^η := by
    have h := hmain T (by linarith only [hT]) t ht
    change |dyadicEstermannSum α T t - dyadicEstermannPoly t| ≤ _ at h
    have h' : |dyadicEstermannPoly t| ≤ K*T^η := hpoly hT ht
    have h'' := h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : -(1/8:ℝ)+η ≤ η)) hC.le)
    rw [Real.norm_eq_abs]
    calc _ = |(dyadicEstermannSum α T t - dyadicEstermannPoly t) + dyadicEstermannPoly t| := by
          rw [sub_add_cancel]
      _ ≤ |dyadicEstermannSum α T t - dyadicEstermannPoly t| + |dyadicEstermannPoly t| := abs_add_le ..
      _ ≤ C*T^η+K*T^η := add_le_add h'' h'
      _ = _ := by ring
  simpa only [smul_eq_mul,Real.norm_eq_abs] using (dbGaussianNorm
    (by linarith only [hT] : T/8 ≤ 3*T) hG u (by positivity) hpt).trans_eq
    (show Real.sqrt Real.pi*G*((C+K)*T^η) = Real.sqrt Real.pi*(C+K)*G*T^η by ring)

theorem estermannMain_singleGaussWindow_bound {α η : ℝ}
    (hα : 1/8 ≤ α) (hα' : α ≤ 5/24) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 4 ≤ T →
      |singleGaussWindowIntegral T (dyadicEstermannSum α T) -
        singleGaussWindowIntegral T dyadicEstermannPoly| ≤ B*T^((7/8:ℝ)+η) :=
  estermannMain_gaussWindow_asymp hα hα' hη

/-- Dyadic partition labels, not scales: label `i` uses the full test at scale `2^(i-1)`. -/
def shiftedDivisorDyads (T δ : ℝ) : Finset ℤ :=
  Finset.Icc 0 (⌈Real.log (T^(1+δ)) / Real.log 2⌉ + 1)

/-- Clip the upper end of a support interval by the global product cutoff. The smooth
spatial test is still on the *full* dyad. Only the integer shifts use this clipped scale. -/
def shiftedDivisorScale (T δ : ℝ) (i : ℤ) := min (4*(2:ℝ)^(i-1)) (T^(1+δ))

def shiftedDivisorShifts (T δ : ℝ) (i : ℤ) : Finset ℕ :=
  Finset.Icc 1 ⌊shiftedDivisorScale T δ i / T^(7/8:ℝ) * T^δ⌋₊

theorem shiftedDivisorDyads_count {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {T : ℝ}, 1 ≤ T → ((shiftedDivisorDyads T δ).card : ℝ) ≤ L*T^δ := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let c := (1+δ)/Real.log 2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c/δ + 3,by positivity,?_⟩
  intro T hT
  have hT0 := zero_lt_one.trans_le hT
  let y := Real.log (T^(1+δ)) / Real.log 2
  have hy : 0 ≤ y := div_nonneg (Real.log_nonneg (Real.one_le_rpow hT (by linarith))) hl.le
  have hJ : 0 ≤ ⌈y⌉ := Int.ceil_nonneg hy
  have hcard : ((shiftedDivisorDyads T δ).card : ℤ) = ⌈y⌉+2 := by
    change ((Finset.Icc (0:ℤ) (⌈y⌉+1)).card : ℤ) = _
    rw [Int.card_Icc_of_le (a := 0) (b := ⌈y⌉+1) (by omega)]; omega
  have hcard' : ((shiftedDivisorDyads T δ).card : ℝ) = (⌈y⌉:ℝ)+2 := by exact_mod_cast hcard
  have he : y = c * Real.log T := by dsimp [y,c]; rw [Real.log_rpow hT0]; ring
  have h1 := Int.ceil_lt_add_one y
  rw [hcard']
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hT0.le hδ) hc.le
  rw [← he] at h2
  calc _ ≤ c*(T^δ/δ)+3 := by linarith only [h1,h2]
    _ ≤ c*(T^δ/δ)+3*T^δ := by linarith only [Real.one_le_rpow hT hδ.le]
    _ = _ := by ring

private lemma dbScale_bounds {T : ℝ} (hT : 0 < T) (δ : ℝ) (i : ℤ) :
    0 < shiftedDivisorScale T δ i ∧ shiftedDivisorScale T δ i ≤ T^(1+δ) := by
  exact ⟨lt_min (by positivity) (Real.rpow_pos_of_pos hT _), min_le_right ..⟩

private lemma dbShifts_bounds {T δ : ℝ} (hT : 0 < T) {i : ℤ} {h : ℕ}
    (hh : h ∈ shiftedDivisorShifts T δ i) :
    1 ≤ h ∧ (h:ℝ) ≤ shiftedDivisorScale T δ i / T^(7/8:ℝ) * T^δ := by
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hh
  exact ⟨h1,(by exact_mod_cast h2 : (h:ℝ) ≤ (⌊_⌋₊:ℕ)).trans
    (Nat.floor_le (mul_nonneg (div_nonneg (dbScale_bounds hT δ i).1.le (by positivity)) (by positivity)))⟩

theorem shiftedDivisorDyads_cover_real {T δ m : ℝ} (hT : 1 ≤ T) (hδ : 0 ≤ δ) {h : ℕ}
    (hm1 : 1 ≤ m) (hh : 1 ≤ h) (hU : m ≤ T^(1+δ)) (hfreq : (h:ℝ) ≤ m/T^(7/8:ℝ)*T^δ) :
    (∑ i ∈ shiftedDivisorDyads T δ, dyadPhi i (Real.log m/Real.log 2)) = 1 ∧
    ∀ i ∈ shiftedDivisorDyads T δ, dyadPhi i (Real.log m/Real.log 2) ≠ 0 →
      h ∈ shiftedDivisorShifts T δ i := by
  have hT0 := zero_lt_one.trans_le hT
  have hG := Real.rpow_pos_of_pos hT0 (7/8:ℝ)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hm0 := zero_lt_one.trans_le hm1
  let y := Real.log (T^(1+δ)) / Real.log 2
  have hy : 0 ≤ y := div_nonneg (Real.log_nonneg (Real.one_le_rpow hT (by linarith))) hl.le
  have hJ : 0 ≤ ⌈y⌉ := Int.ceil_nonneg hy
  have hle : Real.log (m:ℝ)/Real.log 2 ≤ y :=
    div_le_div_of_nonneg_right (Real.log_le_log hm0 hU) hl.le
  refine ⟨dyadPhi_sum_eq_one (by change 0 ≤ ⌈y⌉+1; omega) (by
    norm_num
    linarith only [div_nonneg (Real.log_nonneg hm1) hl.le]) (by
    change _ ≤ ((⌈y⌉+1:ℤ):ℝ)-1/2
    push_cast; linarith only [hle,Int.le_ceil y]), ?_⟩
  intro i _ hphi
  have hhlog : Real.log (m:ℝ)/Real.log 2 < (i:ℝ)+1/2 :=
    lt_of_not_ge fun hc => hphi (dyadPhi_eq_zero_of_ge i hc)
  have hlocal : (m:ℝ) ≤ (2:ℝ)^(i+1) := by
    apply (Real.le_zpow_iff_log_le hm0 (by norm_num)).mpr
    push_cast
    exact (div_le_iff₀ hl).mp (by linarith only [hhlog])
  have hpow : (2:ℝ)^(i+1) = 4*(2:ℝ)^(i-1) := by
    rw [show i+1 = (i-1)+2 by omega, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    ring
  have hs : (m:ℝ) ≤ shiftedDivisorScale T δ i := le_min (hpow ▸ hlocal) hU
  exact Finset.mem_Icc.mpr ⟨hh,Nat.le_floor (hfreq.trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs hG.le) (Real.rpow_nonneg hT0.le _)))⟩

theorem shiftedDivisorDyads_cover {T δ : ℝ} (hT : 1 ≤ T) (hδ : 0 ≤ δ) {m h : ℕ}
    (hp : (m,h) ∈ singleGaussRange T (8*δ)) :
    (∑ i ∈ shiftedDivisorDyads T δ, dyadPhi i (Real.log (m:ℝ)/Real.log 2)) = 1 ∧
    ∀ i ∈ shiftedDivisorDyads T δ, dyadPhi i (Real.log (m:ℝ)/Real.log 2) ≠ 0 →
      h ∈ shiftedDivisorShifts T δ i := by
  obtain ⟨hm,hh,hbox,hfreq⟩ := mem_singleGaussRange.mp hp
  have hT0 := zero_lt_one.trans_le hT
  have hU := (singleGauss_surviving_range hT0 (Real.rpow_pos_of_pos hT0 _) hh hbox hfreq).2
  rw [show 8*δ/8 = δ by ring] at hU hfreq
  exact shiftedDivisorDyads_cover_real hT hδ (by exact_mod_cast hm) hh hU hfreq

private lemma dbAdmissibleShift {T δ : ℝ} (hT : 32 ≤ T) (hδ' : δ ≤ 1/16)
    {i : ℤ} {h : ℕ} (hh : h ∈ shiftedDivisorShifts T δ i) :
    1 ≤ h ∧ 4 ≤ (2:ℝ)^(i-1) ∧ (h:ℝ) ≤ (2:ℝ)^(i-1)/4 := by
  let M := (2:ℝ)^(i-1)
  let G := T^(7/8:ℝ)
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  have hG : 0 < G := Real.rpow_pos_of_pos hT0 _
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨h1,hs⟩ := dbShifts_bounds hT0 hh
  have h32 : (32:ℝ)^(4/5:ℝ) = 16 := by
    rw [show (32:ℝ) = 2^(5:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h16 : 16 ≤ T^(7/8-δ) :=
    h32 ▸ (Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 32) hT (by norm_num : (0:ℝ) ≤ 4/5)).trans
      (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith only [hδ']))
  rw [Real.rpow_sub hT0] at h16
  have hle := (le_div_iff₀ (Real.rpow_pos_of_pos hT0 δ)).mp h16
  have hratio : T^δ/G ≤ 1/16 := (div_le_iff₀ hG).mpr (by dsimp [G]; linarith only [hle])
  have hsm : shiftedDivisorScale T δ i ≤ 4*M := min_le_left ..
  have hs' : (h:ℝ) ≤ M/4 := calc
    _ ≤ shiftedDivisorScale T δ i * (T^δ/G) := hs.trans_eq (by ring)
    _ ≤ (4*M)*(1/16) := mul_le_mul hsm hratio (by positivity) (by positivity)
    _ = _ := by ring
  exact ⟨h1, by change 4 ≤ M; linarith only [hs',(by exact_mod_cast h1 : (1:ℝ) ≤ h)], hs'⟩

/-- Local frequency clipping gives one factor of `M`; the global product cutoff supplies
the other two factors of `h`. Thus the cubic shift restriction already holds for `T ≥ 32`. -/
theorem shiftedDivisorShifts_le_cuberoot {T δ : ℝ} (hT : 32 ≤ T) (hδ' : δ ≤ 1/40)
    {i : ℤ} {h : ℕ} (hh : h ∈ shiftedDivisorShifts T δ i) :
    (h:ℝ) ≤ ((2:ℝ)^(i-1))^(1/3:ℝ) := by
  let M := (2:ℝ)^(i-1)
  let S := shiftedDivisorScale T δ i
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  have hM : 0 < M := by dsimp [M]; positivity
  have hS : S ≤ 4*M := min_le_left ..
  have hS' : S ≤ T^(1+δ) := min_le_right ..
  have hfreq := (dbShifts_bounds hT0 hh).2
  have hf : (h:ℝ) ≤ S*T^(δ-7/8) := by
    rw [Real.rpow_sub hT0]
    exact hfreq.trans_eq (by ring)
  have hloc := hf.trans (mul_le_mul_of_nonneg_right hS (Real.rpow_nonneg hT0.le _))
  have hglob : (h:ℝ) ≤ T^(1/8+2*δ) := by
    refine (hf.trans (mul_le_mul_of_nonneg_right hS' (Real.rpow_nonneg hT0.le _))).trans_eq ?_
    rw [← Real.rpow_add hT0]; congr 1; ring
  have he : T^(δ-7/8)*(T^(1/8+2*δ))^2 = T^(-5/8+5*δ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hT0.le,← Real.rpow_add hT0]
    congr 1; push_cast; ring
  have hdec : T^(-5/8+5*δ) ≤ 1/4 := by
    refine (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith only [hδ'] : -5/8+5*δ ≤ -(1/2))).trans ?_
    rw [Real.rpow_neg hT0.le,← Real.sqrt_eq_rpow,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((Real.le_sqrt (by norm_num) hT0.le).mpr (by linarith only [hT]))
  have hcube : (h:ℝ)^3 ≤ M := calc
    _ = (h:ℝ)*(h:ℝ)^2 := by ring
    _ ≤ (4*M*T^(δ-7/8))*(T^(1/8+2*δ))^2 := mul_le_mul hloc
      (pow_le_pow_left₀ (Nat.cast_nonneg h) hglob _) (sq_nonneg _) (by positivity)
    _ = 4*M*T^(-5/8+5*δ) := by rw [mul_assoc,he]
    _ ≤ 4*M*(1/4) := mul_le_mul_of_nonneg_left hdec (by positivity)
    _ = _ := by ring
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ (h:ℝ)^3) hcube (by norm_num : (0:ℝ)≤1/3)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg h)] at hr
  norm_num at hr
  exact hr

private lemma dbRebudget {δ G S M X : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4)
    (hG : 0 ≤ G) (hS : 0 < S) (hM : 0 < M) (hSM : S ≤ 4*M) (hX : 0 ≤ X) :
    G * M^(-(1/4:ℝ)+δ) * (1+X/M) ≤ 16 * G * S^(-(1/4:ℝ)+δ) * (1+X/S) := by
  let e := -(1/4:ℝ)+δ
  have he : e ≤ 0 := by dsimp [e]; linarith only [hδ']
  have hp : M^e ≤ 4*S^e := calc
    M^e ≤ (S/4)^e := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hSM]) he
    _ = S^e*4^(-e) := by rw [Real.div_rpow hS.le (by norm_num),Real.rpow_neg (by norm_num)]; ring
    _ ≤ S^e*4 := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hS.le _)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) (by dsimp [e]; linarith only [hδ] : -e≤1)).trans_eq
        (Real.rpow_one _)
    _ = _ := mul_comm ..
  have hq : X/M ≤ 4*(X/S) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hM hS]
    exact (mul_le_mul_of_nonneg_left hSM hX).trans_eq (by ring)
  have hq' : 1+X/M ≤ 4*(1+X/S) := by linarith only [hq]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hp hG) hq' (by positivity) (by positivity)).trans_eq (by ring)

def singleGaussDyadicError (T u : ℝ) (i : ℤ) (h : ℕ) : ℂ :=
  let M := (2:ℝ)^(i-1)
  ∫ t in (T/8)..(3*T), (Real.exp (-((t-u)/T^(7/8:ℝ))^2):ℂ) *
    perShiftWeilError h M t (dyadicGaussWeight (i-1) t h)

/-- Actual `SingleGaussWeilBlocks` for the integrated, uncut per-shift discrepancies. -/
theorem HasPerShiftOscWeil.singleGauss_blocks (H : HasPerShiftOscWeil) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/40) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ {T u : ℝ}, 32 ≤ T →
      ∃ b : SingleGaussWeilBlocks T δ C L,
        b.dyads = shiftedDivisorDyads T δ ∧ b.scale = shiftedDivisorScale T δ ∧
        b.shifts = shiftedDivisorShifts T δ ∧ b.error = singleGaussDyadicError T u := by
  obtain ⟨A,hA,herr⟩ := H.singleGauss_block hδ
  obtain ⟨L,hL,hcount⟩ := shiftedDivisorDyads_count hδ
  refine ⟨16*A,L,by positivity,hL,?_⟩
  intro T u hT
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  have hw (i : ℤ) (h : ℕ) (hh : h ∈ shiftedDivisorShifts T δ i) :
      let S := shiftedDivisorScale T δ i
      let G := T^(7/8:ℝ)
      ‖singleGaussDyadicError T u i h‖ ≤ 16*A * max G (S/(h:ℝ)) *
        S^(-(1/4:ℝ)+δ) * (1+T*(h:ℝ)/S) := by
    intro S G
    let M := (2:ℝ)^(i-1)
    obtain ⟨hh1,hM,_⟩ := dbAdmissibleShift hT (by linarith only [hδ']) hh
    have hhM := shiftedDivisorShifts_le_cuberoot hT hδ' hh
    have hM0 : 0 < M := by dsimp [M]; positivity
    have hG : 0 < G := Real.rpow_pos_of_pos hT0 _
    have hS : 0 < S := (dbScale_bounds hT0 δ i).1
    have hr := dbRebudget hδ.le (by linarith only [hδ'] : δ ≤ 1/4) hG.le hS hM0
      (min_le_left .. : S ≤ 4*M) (mul_nonneg hT0.le (Nat.cast_nonneg h))
    have he := herr (i-1) h T u hT hh1 hM hhM
    calc ‖singleGaussDyadicError T u i h‖
      ≤ A*G*M^(-(1/4:ℝ)+δ)*(1+T*(h:ℝ)/M) := he
      _ = A*(G*M^(-(1/4:ℝ)+δ)*(1+T*(h:ℝ)/M)) := by ring
      _ ≤ A*(16*G*S^(-(1/4:ℝ)+δ)*(1+T*(h:ℝ)/S)) := mul_le_mul_of_nonneg_left hr hA.le
      _ = 16*A*G*S^(-(1/4:ℝ)+δ)*(1+T*(h:ℝ)/S) := by ring
      _ ≤ _ := by gcongr; exact le_max_left ..
  exact ⟨{
    dyads := shiftedDivisorDyads T δ
    scale := shiftedDivisorScale T δ
    shifts := shiftedDivisorShifts T δ
    error := singleGaussDyadicError T u
    count := hcount hT1
    scale_bounds := fun i _ => dbScale_bounds hT0 δ i
    shift_bounds := fun _ _ _ hh => dbShifts_bounds hT0 hh
    weil := fun i _ h hh => hw i h hh }, rfl, rfl, rfl, rfl⟩

/-- The integrated kernel is the same at the atoms in the divisor sum and at the real
spatial points in the Estermann integral. This is important at the edges of a dyad. -/
def shiftedGaussKernel (T u h x : ℝ) : ℂ :=
  ∫ t in (T/8)..(3*T), (Real.exp (-((t-u)/T^(7/8:ℝ))^2):ℂ) *
    V0 1 t (x*(x+h)) * ((((x+h)/x : ℝ):ℂ)^((t:ℂ)*Complex.I))

def shiftedGaussGood (T δ h x : ℝ) : Prop :=
  x*(x+h) ≤ T^(2+2*δ) ∧ h ≤ x/T^(7/8:ℝ)*T^δ

private lemma dbKernelLargeProduct {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T t X : ℝ}, 1 ≤ T → 0 < t → t ≤ 3*T → T^(2+2*δ) < X →
      ‖V0 1 t X‖ ≤ B * T^(-12:ℝ) / X := by
  let k := 7/δ
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨A,hA,hv⟩ := norm_V0_le (by linarith only [hk] : 0 < 1+k)
  refine ⟨A*9^(1+k),by positivity,?_⟩
  intro T t X hT ht ht' hX
  have hT0 := zero_lt_one.trans_le hT
  have hX0 := (Real.rpow_pos_of_pos hT0 _).trans hX
  have hratio : T^2/X ≤ T^(-(2*δ)) := by
    rw [Real.rpow_neg hT0.le,← one_div,div_le_div_iff₀ hX0 (Real.rpow_pos_of_pos hT0 _),
      one_mul,← Real.rpow_two,← Real.rpow_add hT0]
    exact hX.le
  have hr : t^2/X ≤ 9*(T^2/X) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ ht.le ht' 2).trans_eq (by ring)) hX0.le
  have hkE : (-(2*δ))*k = -14 := by dsimp [k]; field_simp; ring
  have he : T^2 * T^(-14:ℝ) = T^(-12:ℝ) := by rw [← Real.rpow_two,← Real.rpow_add hT0]; norm_num
  rw [V0_eq_of_pos zero_lt_one (by linarith only [hk] : 0 < 1+k) ht hX0]
  calc _ ≤ A*(t^2/X)^(1+k) := hv ht hX0
    _ ≤ A*(9*(T^2/X))^(1+k) := by gcongr
    _ = A*9^(1+k)*((T^2/X)*(T^2/X)^k) := by
      rw [Real.mul_rpow (by norm_num) (by positivity),Real.rpow_add (x := T^2/X) (by positivity),Real.rpow_one]
      ring
    _ ≤ A*9^(1+k)*((T^2/X)*(T^(-(2*δ)))^k) := by gcongr
    _ = _ := by rw [← Real.rpow_mul hT0.le,hkE,← he]; ring

/-- The complement saved by the single-center time integration is uniform also at real
`x`, with sufficient decay in `x` for subsequent integration of a logarithmic polynomial. -/
theorem shiftedGaussKernel_discard {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T u h x : ℝ}, 32 ≤ T → T/4 ≤ u → u ≤ 2*T →
      0 < h → 0 < x → ¬ shiftedGaussGood T δ h x →
      ‖shiftedGaussKernel T u h x‖ ≤ C*T^(-10:ℝ)/(x*(x+h)) := by
  obtain ⟨B,hB,hbox⟩ := dbKernelLargeProduct hδ
  obtain ⟨F,hF,hfreq⟩ := singleGauss_frequency_cutoff (by positivity : 0 < 8*δ) 14
  refine ⟨3*B+F,by positivity,?_⟩
  intro T u h x hT hu hu' hh hx hnot
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  have hX : 0 < x*(x+h) := by positivity
  have hab : T/8 ≤ 3*T := by linarith only [hT]
  by_cases hb : x*(x+h) ≤ T^(2+2*δ)
  · have hh' : x/T^(7/8:ℝ)*T^((8*δ)/8) < h := by
      rw [show (8*δ)/8 = δ by ring]
      exact lt_of_not_ge fun hc => hnot ⟨hb,hc⟩
    have H := hfreq (by linarith only [hT] : 4 ≤ T) hu hu' hx hh hX hh'
    have hpow : T^(-14:ℝ)*T^(4:ℝ) = T^(-10:ℝ) := by rw [← Real.rpow_add hT0]; norm_num
    have hprod := hb.trans (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith only [hδ'] : 2+2*δ ≤ 4))
    refine H.trans ((le_div_iff₀ hX).mpr ?_)
    calc F*T^(-14:ℝ)*(x*(x+h)) ≤ F*T^(-14:ℝ)*T^(4:ℝ) := by gcongr
      _ = F*T^(-10:ℝ) := by rw [mul_assoc,hpow]
      _ ≤ _ := by gcongr; linarith only [hB]
  · have hr := div_pos (add_pos hx hh) hx
    have ht (t : ℝ) (ht : t ∈ uIoc (T/8) (3*T)) :
        ‖(Real.exp (-((t-u)/T^(7/8:ℝ))^2):ℂ)*V0 1 t (x*(x+h)) *
          ((((x+h)/x:ℝ):ℂ)^((t:ℂ)*Complex.I))‖ ≤ B*T^(-12:ℝ)/(x*(x+h)) := by
      rw [uIoc_of_le hab] at ht
      rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hr,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      simp only [Complex.mul_I_re,Complex.ofReal_im,neg_zero,Real.rpow_zero,mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))).trans
        (hbox hT1 (by linarith only [hT,ht.1]) ht.2 (lt_of_not_ge hb))
    have H := intervalIntegral.norm_integral_le_of_norm_le_const ht
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at H
    have he : T^(-12:ℝ)*T = T^(-11:ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one T]
      rw [← Real.rpow_add hT0]; norm_num
    refine H.trans ?_
    calc B*T^(-12:ℝ)/(x*(x+h))*(3*T-T/8) ≤ B*T^(-12:ℝ)/(x*(x+h))*(3*T) := by gcongr; linarith only [hT]
      _ = 3*B*T^(-11:ℝ)/(x*(x+h)) := by rw [← he]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul (by linarith only [hF] : 3*B ≤ 3*B+F)
        (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (-11:ℝ) ≤ -10)) (by positivity) (by positivity)) hX.le

def shiftedGaussCover (T δ : ℝ) (h : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ shiftedDivisorDyads T δ,
    if h ∈ shiftedDivisorShifts T δ i then dyadPhi i (Real.log x / Real.log 2) else 0

theorem shiftedGaussCover_eq_one {T δ x : ℝ} {h : ℕ} (hT : 1 ≤ T) (hδ : 0 ≤ δ)
    (hx : 1 ≤ x) (hh : 1 ≤ h) (hg : shiftedGaussGood T δ h x) :
    shiftedGaussCover T δ h x = 1 := by
  have hU : x ≤ T^(1+δ) := by
    have hpow : (T^(1+δ))^2 = T^(2+2*δ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hT)]; congr 1; push_cast; ring
    nlinarith only [Real.rpow_nonneg (zero_le_one.trans hT) (1+δ),
      mul_nonneg (zero_le_one.trans hx) (Nat.cast_nonneg h),hpow,hg.1]
  obtain ⟨hs,hsh⟩ := shiftedDivisorDyads_cover_real hT hδ hx hh hU hg.2
  refine (Finset.sum_congr rfl fun i hi => ?_).trans hs
  by_cases hm : h ∈ shiftedDivisorShifts T δ i
  · simp [hm]
  · simp [hm,not_not.mp (mt (hsh i hi) hm)]

private lemma dbPhi_abs (i : ℤ) (x : ℝ) : |dyadPhi i x| ≤ 1 := by
  unfold dyadPhi
  rw [abs_le]
  constructor <;> linarith only [w0_nonneg (x-(i:ℝ)),w0_le_one (x-(i:ℝ)),
    w0_nonneg (x-((i-1:ℤ):ℝ)),w0_le_one (x-((i-1:ℤ):ℝ))]

theorem shiftedGaussCover_abs (T δ : ℝ) (h : ℕ) (x : ℝ) :
    |shiftedGaussCover T δ h x| ≤ (shiftedDivisorDyads T δ).card := by
  unfold shiftedGaussCover
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc _ ≤ ∑ _i ∈ shiftedDivisorDyads T δ, (1:ℝ) := Finset.sum_le_sum fun i _ => by
          split_ifs; exact dbPhi_abs ..; norm_num
    _ = _ := by simp

theorem shiftedGaussCover_kernel_error {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T u x : ℝ} {h : ℕ}, 32 ≤ T → T/4 ≤ u → u ≤ 2*T →
      1 ≤ h → 1 ≤ x →
      ‖((1 - shiftedGaussCover T δ h x : ℝ):ℂ)*shiftedGaussKernel T u h x‖ ≤
        B*T^(-9:ℝ)/(x*(x+h)) := by
  obtain ⟨C,hC,hdisc⟩ := shiftedGaussKernel_discard hδ hδ'
  obtain ⟨L,hL,hcard⟩ := shiftedDivisorDyads_count hδ
  refine ⟨(1+L)*C,by positivity,?_⟩
  intro T u x h hT hu hu' hh hx
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  have hx0 := zero_lt_one.trans_le hx
  by_cases hg : shiftedGaussGood T δ h x
  · rw [shiftedGaussCover_eq_one hT1 hδ.le hx hh hg,sub_self,Complex.ofReal_zero,zero_mul,norm_zero]
    positivity
  have he := hdisc hT hu hu' (by exact_mod_cast (by omega : 0 < h)) hx0 hg
  have hcv := (abs_sub 1 (shiftedGaussCover T δ h x)).trans (add_le_add (le_refl _)
    ((shiftedGaussCover_abs ..).trans (hcard hT1)))
  rw [abs_one] at hcv
  have hp := (Real.rpow_le_rpow_of_exponent_le hT1 hδ').trans_eq (Real.rpow_one _)
  have hc' : |1-shiftedGaussCover T δ h x| ≤ (1+L)*T :=
    hcv.trans (by linarith only [hT1,mul_le_mul_of_nonneg_left hp hL.le])
  have hp' : T * T^(-10:ℝ) = T^(-9:ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one T]
    rw [← Real.rpow_add hT0]; norm_num
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul hc' he (norm_nonneg _) (by positivity)).trans_eq (by rw [← hp']; ring)

private def dbPoly (h : ℕ) (x : ℝ) : ℝ :=
  estermannC2 h * (Real.log x)^2 + estermannC1 h * Real.log x + estermannC0 h

private def dbMainCoeff (h : ℕ) (x : ℝ) : ℂ :=
  ((dbPoly h x : ℝ):ℂ) / (Real.sqrt (x*(x+h)) : ℂ)

private def dbDiscCoeff (m h : ℕ) : ℂ :=
  ((m.divisors.card * (m+h).divisors.card : ℕ):ℂ) /
    (Real.sqrt ((m:ℝ)*((m:ℝ)+(h:ℝ))) : ℂ)

theorem singleGaussModelIntegral_eq_shiftedGaussKernel (T u : ℝ) {m h : ℕ}
    (hm : 1 ≤ m) (hh : 1 ≤ h) :
    singleGaussModelIntegral T u (m,h) = dbDiscCoeff m h * shiftedGaussKernel T u h m := by
  simp only [singleGaussModelIntegral, Nat.ne_of_gt (show 0<m by omega), Nat.ne_of_gt (show 0<h by omega),
    or_self, ↓reduceIte]
  unfold shiftedGaussKernel
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [offDiagTerm0,dbDiscCoeff,Nat.cast_mul,Nat.cast_add]
  ring

private lemma dbMainCoeff_bound (h : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ‖dbMainCoeff h x‖ ≤ (|estermannC2 h|+|estermannC1 h|+|estermannC0 h|)*(1+Real.log x)^2 := by
  have hlog := Real.log_nonneg hx
  have hroot : 1 ≤ Real.sqrt (x*(x+(h:ℝ))) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith only [hx,mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hx,
      mul_nonneg (zero_le_one.trans hx) (Nat.cast_nonneg h)]
  rw [dbMainCoeff,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (div_le_self (abs_nonneg _) hroot).trans ?_
  unfold dbPoly
  have hp := (abs_add_le .. : |estermannC2 h*(Real.log x)^2+estermannC1 h*Real.log x+estermannC0 h| ≤ _).trans
    (add_le_add (abs_add_le ..) (le_refl |estermannC0 h|))
  rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg hlog] at hp
  refine hp.trans ?_
  calc _ ≤ |estermannC2 h| * (1+Real.log x)^2 + |estermannC1 h| * (1+Real.log x)^2 +
          |estermannC0 h| * (1+Real.log x)^2 := by
            apply add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog (by linarith) 2) (abs_nonneg _)
            · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); nlinarith only [sq_nonneg (Real.log x),hlog]
            · apply le_mul_of_one_le_right (abs_nonneg _); nlinarith only [sq_nonneg (Real.log x),hlog]
    _ = _ := by ring

private def dbCsum (h : ℕ) := |estermannC2 h|+|estermannC1 h|+|estermannC0 h|
private def dbLogWeight (x : ℝ) := (1+Real.log x)^2 / x^2

private lemma dbLogWeight_integral :
    IntegrableOn dbLogWeight (Ici 1) ∧ (∫ x in Ici (1:ℝ), dbLogWeight x) ≤ 5 := by
  obtain ⟨hi,hb⟩ := integrableOn_log_div_sq (r := 2) (by norm_num) (a := 1) le_rfl
  refine ⟨hi.congr_set_ae Ioi_ae_eq_Ici.symm, ?_⟩
  rw [integral_Ici_eq_integral_Ioi]
  simpa [dbLogWeight] using hb

private lemma dbCsum_uniform :
    ∃ B : ℝ, 0 < B ∧ ∀ {T : ℝ} {h : ℕ}, 1 ≤ h → (h:ℝ) ≤ T → dbCsum h ≤ B*T^3 := by
  obtain ⟨K,hK,hs⟩ := abs_estermannC_le
  refine ⟨3*K,by positivity,?_⟩
  intro T h hh hT
  have hh1 : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hpos := zero_lt_one.trans_le hh1
  have hd : (h.divisors.card:ℝ) ≤ T := (by exact_mod_cast Nat.card_divisors_le_self h : (h.divisors.card:ℝ) ≤ h).trans hT
  have hL : 1 + Real.log (h:ℝ) ≤ T := by linarith only [Real.log_le_sub_one_of_pos hpos,hT]
  have hL0 : 0 ≤ 1 + Real.log (h:ℝ) := by linarith only [Real.log_nonneg hh1]
  obtain ⟨h₂,h₁,h₀⟩ := hs h hh
  have hle : K*h.divisors.card*(1+Real.log (h:ℝ))^2 ≤ K*T^3 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hd hK.le) (pow_le_pow_left₀ hL0 hL 2)
      (sq_nonneg _) (mul_nonneg hK.le (hpos.le.trans hT))).trans_eq (by ring)
  unfold dbCsum
  linarith only [h₂.trans hle,h₁.trans hle,h₀.trans hle]

def shiftedGaussMainRemainder (T δ u : ℝ) (h : ℕ) : ℂ :=
  ∫ x in Ici (1:ℝ), ((1-shiftedGaussCover T δ h x:ℝ):ℂ)*shiftedGaussKernel T u h x*dbMainCoeff h x

theorem shiftedGaussMainRemainder_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/40) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T u : ℝ}, 32 ≤ T → T/4 ≤ u → u ≤ 2*T →
      ‖∑ h ∈ Finset.Icc 1 ⌊T^(1/8+2*δ)⌋₊, shiftedGaussMainRemainder T δ u h‖ ≤ B*T^(-5:ℝ) := by
  obtain ⟨A,hA,hcov⟩ := shiftedGaussCover_kernel_error hδ (by linarith only [hδ'])
  obtain ⟨C,hC,hcoef⟩ := dbCsum_uniform
  refine ⟨5*A*C,by positivity,?_⟩
  intro T u hT hu hu'
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  let H := ⌊T^(1/8+2*δ)⌋₊
  have hH : (H:ℝ) ≤ T := (Nat.floor_le (Real.rpow_nonneg hT0.le _)).trans
    ((Real.rpow_le_rpow_of_exponent_le hT1 (by linarith only [hδ'] : 1/8+2*δ ≤ 1)).trans_eq (Real.rpow_one _))
  have he : T^(-9:ℝ)*T^3 = T^(-6:ℝ) := by
    rw [← Real.rpow_natCast T 3,← Real.rpow_add hT0]; norm_num
  have hterm (h : ℕ) (hh : h ∈ Finset.Icc 1 H) : ‖shiftedGaussMainRemainder T δ u h‖ ≤ 5*A*C*T^(-6:ℝ) := by
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hh
    have hcoef' := hcoef h1 ((Nat.cast_le.mpr h2).trans hH)
    let b := A*C*T^(-6:ℝ)
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hi := dbLogWeight_integral.1.const_mul b
    unfold shiftedGaussMainRemainder
    refine (norm_integral_le_of_norm_le hi ?_).trans ?_
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (1:ℝ)))] with x hx
      have hx0 : 0 < x := zero_lt_one.trans_le (mem_Ici.mp hx)
      have hX : x^2 ≤ x*(x+(h:ℝ)) := by nlinarith only [mul_nonneg hx0.le (Nat.cast_nonneg h)]
      have hke := (hcov hT hu hu' h1 hx).trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hx0) hX)
      have hd := (dbMainCoeff_bound h hx).trans (mul_le_mul_of_nonneg_right hcoef' (sq_nonneg _))
      rw [norm_mul]
      exact (mul_le_mul hke hd (norm_nonneg _) (by positivity)).trans_eq
        (by dsimp [b,dbLogWeight]; rw [← he]; ring)
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left dbLogWeight_integral.2 hb).trans_eq (by dsimp [b]; ring)
  have hp : T*T^(-6:ℝ) = T^(-5:ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one T]
    rw [← Real.rpow_add hT0]; norm_num
  calc _ ≤ ∑ h ∈ Finset.Icc 1 H, ‖shiftedGaussMainRemainder T δ u h‖ := norm_sum_le _ _
    _ ≤ ∑ _h ∈ Finset.Icc 1 H, 5*A*C*T^(-6:ℝ) := Finset.sum_le_sum hterm
    _ = (H:ℝ)*(5*A*C*T^(-6:ℝ)) := by simp [Nat.card_Icc,nsmul_eq_mul]
    _ ≤ T*(5*A*C*T^(-6:ℝ)) := mul_le_mul_of_nonneg_right hH (by positivity)
    _ = _ := by rw [← hp]; ring

private def dbPhi (i : ℤ) (x : ℝ) : ℂ := dyadPhi i (Real.log x / Real.log 2)

private def dbGauss (T u t : ℝ) : ℂ := Real.exp (-((t-u)/T^(7/8:ℝ))^2)

private def dbPhase (h : ℕ) (t x : ℝ) : ℂ :=
  (((x+(h:ℝ))/x : ℝ):ℂ)^((t:ℂ)*Complex.I)

private def dbK (T u : ℝ) (h : ℕ) (t x : ℝ) : ℂ :=
  dbGauss T u t * V0 1 t (x*(x+h)) * dbPhase h t x

private lemma dbPhi_cont (i : ℤ) : ContinuousOn (dbPhi i) (Ici 1) :=
  Complex.continuous_ofReal.comp_continuousOn ((dyadPhi_contDiff i).continuous.comp_continuousOn
    ((Real.continuousOn_log.mono fun _ hx => (zero_lt_one.trans_le (mem_Ici.mp hx)).ne').div_const _))

private lemma dbPhi_norm (i : ℤ) (x : ℝ) : ‖dbPhi i x‖ ≤ 1 := by
  simpa only [dbPhi,Complex.norm_real,Real.norm_eq_abs] using dbPhi_abs i (Real.log x/Real.log 2)

private lemma dbPhase_norm (h : ℕ) (t : ℝ) {x : ℝ} (hx : 0 < x) : ‖dbPhase h t x‖ = 1 := by
  rw [dbPhase, Complex.norm_cpow_eq_rpow_re_of_pos (div_pos (by positivity) hx)]
  simp

private lemma dbK_cont {T : ℝ} (hT : 0 < T) (u : ℝ) (h : ℕ) :
    ContinuousOn (Function.uncurry (dbK T u h)) (Icc (T/8) (3*T) ×ˢ Ici 1) := by
  intro ⟨t,x⟩ ⟨ht,hx⟩
  have ht0 : 0 < t := (div_pos hT (by norm_num : (0:ℝ)<8)).trans_le ht.1
  have hx0 : 0 < x := zero_lt_one.trans_le (mem_Ici.mp hx)
  have hx' : 0 < x+(h:ℝ) := by positivity
  let F (p : ℝ × ℝ) := dbGauss T u p.1 *
    (gCDF (Real.log (p.1^2/(4*Real.pi^2*(p.2*(p.2+h))))) : ℂ) *
    Complex.exp (((Real.log ((p.2+h)/p.2):ℝ):ℂ)*((p.1:ℂ)*Complex.I))
  have hc : ContinuousAt F (t,x) := by
    dsimp [F,dbGauss]
    apply ContinuousAt.mul (ContinuousAt.mul ?_ ?_) (Complex.continuous_exp.continuousAt.comp ?_)
    · apply Complex.continuous_ofReal.continuousAt.comp
      fun_prop
    · apply Complex.continuous_ofReal.continuousAt.comp
      apply gCDF_contDiff.continuous.continuousAt.comp
      fun_prop (disch := (dsimp; positivity))
    · apply ContinuousAt.mul (Complex.continuous_ofReal.continuousAt.comp ?_)
        ((Complex.continuous_ofReal.continuousAt.comp continuous_fst.continuousAt).mul continuousAt_const)
      fun_prop (disch := (dsimp; positivity))
  apply hc.continuousWithinAt.congr
  · intro ⟨v,y⟩ ⟨hv,hy⟩
    have hv0 := (div_pos hT (by norm_num : (0:ℝ)<8)).trans_le hv.1
    have hy0 : 0 < y := zero_lt_one.trans_le (mem_Ici.mp hy)
    have hr : 0 < (y+(h:ℝ))/y := by positivity
    simp only [Function.uncurry,dbK,dbPhase,F,V0_eq_gCDF hv0 (by positivity : 0 < y*(y+(h:ℝ))),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),Complex.ofReal_log hr.le]
  · have hr : 0 < (x+(h:ℝ))/x := by positivity
    simp only [Function.uncurry,dbK,dbPhase,F,V0_eq_gCDF ht0 (mul_pos hx0 hx'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),Complex.ofReal_log hr.le]

private lemma dbCoeff_cont (h : ℕ) : ContinuousOn (dbMainCoeff h) (Ici 1) := by
  intro x hx
  have hx0 : 0 < x := zero_lt_one.trans_le (mem_Ici.mp hx)
  unfold dbMainCoeff dbPoly
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.div (Complex.continuous_ofReal.continuousAt.comp ?_)
    (Complex.continuous_ofReal.continuousAt.comp ?_) (Complex.ofReal_ne_zero.mpr (by positivity))
  · fun_prop (disch := positivity)
  · fun_prop

private def dbSpatial (T u : ℝ) (h : ℕ) (f : ℝ → ℂ) (t x : ℝ) :=
  f x * dbK T u h t x * dbMainCoeff h x

private lemma dbSpatial_int {T : ℝ} (hT : 0 < T) (u : ℝ) (h : ℕ)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Ici 1)) (hfb : ∀ x ∈ Ici 1, ‖f x‖ ≤ 1) :
    Integrable (Function.uncurry (dbSpatial T u h f))
      ((volume.restrict (Ioc (T/8) (3*T))).prod (volume.restrict (Ici 1))) := by
  obtain ⟨A,hA,hv⟩ := norm_V0_le (c := 1) zero_lt_one
  let D := A*(3*T)^2*dbCsum h
  have hi := (dbLogWeight_integral.1.const_mul D).comp_snd (volume.restrict (Ioc (T/8) (3*T)))
  apply hi.mono'
  · rw [Measure.prod_restrict]
    have hc : ContinuousOn (Function.uncurry (dbSpatial T u h f)) (Icc (T/8) (3*T) ×ˢ Ici 1) :=
      ((hf.comp continuous_snd.continuousOn
        (fun _ (hp : _ ∈ Icc (T/8) (3*T) ×ˢ Ici (1:ℝ)) => hp.2)).mul (dbK_cont hT u h)).mul
        ((dbCoeff_cont h).comp continuous_snd.continuousOn
          fun _ (hp : _ ∈ Icc (T/8) (3*T) ×ˢ Ici (1:ℝ)) => hp.2)
    exact (hc.mono (prod_mono Ioc_subset_Icc_self (Subset.rfl))).aestronglyMeasurable
      (measurableSet_Ioc.prod measurableSet_Ici)
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (μ := volume.prod volume) (measurableSet_Ioc.prod measurableSet_Ici)]
      with ⟨t,x⟩ ⟨ht,hx⟩
    have ht0 := (div_pos hT (by norm_num : (0:ℝ)<8)).trans ht.1
    have hx0 : 0 < x := zero_lt_one.trans_le (mem_Ici.mp hx)
    have hX : 0 < x*(x+(h:ℝ)) := by positivity
    have hsq : x^2 ≤ x*(x+(h:ℝ)) := by nlinarith only [mul_nonneg hx0.le (Nat.cast_nonneg h)]
    have hval := (hv ht0 hX).trans_eq (by rw [Real.rpow_one])
    have hval' := hval.trans (mul_le_mul_of_nonneg_left
      (div_le_div₀ (sq_nonneg (3*T)) (pow_le_pow_left₀ ht0.le ht.2 2) (sq_pos_of_pos hx0) hsq) hA.le)
    change ‖f x * (dbGauss T u t * V0 1 t _ * dbPhase h t x) * dbMainCoeff h x‖ ≤ _
    simp only [norm_mul,dbPhase_norm h t hx0,mul_one,dbGauss,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have h1 := mul_le_of_le_one_left (norm_nonneg (V0 1 t (x*(x+h))))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg ((t-u)/T^(7/8:ℝ)))))
    have h2 := mul_le_of_le_one_left (mul_nonneg (Real.exp_pos (-((t-u)/T^(7/8:ℝ))^2)).le
      (norm_nonneg (V0 1 t (x*(x+h))))) (hfb x hx)
    exact (mul_le_mul (h2.trans (h1.trans hval')) (dbMainCoeff_bound h hx) (norm_nonneg _)
      (by positivity)).trans_eq (by dsimp [D,dbCsum,dbLogWeight]; ring)

private def dbMainK (T u : ℝ) (h : ℕ) (x : ℝ) := shiftedGaussKernel T u h x * dbMainCoeff h x

private lemma dbFubini {T : ℝ} (hT : 0 < T) (u : ℝ) (h : ℕ)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Ici 1)) (hfb : ∀ x ∈ Ici 1, ‖f x‖ ≤ 1) :
    (∫ t in (T/8)..(3*T), ∫ x in Ici 1, dbSpatial T u h f t x) =
      ∫ x in Ici 1, f x * dbMainK T u h x := by
  have hab : T/8 ≤ 3*T := by linarith
  rw [intervalIntegral.integral_of_le hab,integral_integral_swap (dbSpatial_int hT u h hf hfb)]
  apply setIntegral_congr_fun measurableSet_Ici
  intro x _
  change (∫ t in Ioc (T/8) (3*T), (f x * dbK T u h t x) * dbMainCoeff h x) =
    f x * ((∫ t in (T/8)..(3*T), dbK T u h t x) * dbMainCoeff h x)
  rw [integral_mul_const,integral_const_mul,intervalIntegral.integral_of_le hab,mul_assoc]

private lemma dbMainK_int {T : ℝ} (hT : 0 < T) (u : ℝ) (h : ℕ)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Ici 1)) (hfb : ∀ x ∈ Ici 1, ‖f x‖ ≤ 1) :
    IntegrableOn (fun x => f x * dbMainK T u h x) (Ici 1) := by
  have hi := (dbSpatial_int hT u h hf hfb).integral_prod_right
  apply hi.congr
  filter_upwards with x
  change (∫ t in Ioc (T/8) (3*T), (f x * dbK T u h t x) * dbMainCoeff h x) =
    f x * ((∫ t in (T/8)..(3*T), dbK T u h t x) * dbMainCoeff h x)
  rw [integral_mul_const,integral_const_mul,intervalIntegral.integral_of_le (by linarith : T/8 ≤ 3*T),mul_assoc]

private lemma dbWeight_pos (i : ℤ) (h : ℕ) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    dyadicGaussWeight (i-1) t h x =
      dbPhi i x * V0 1 t (x*(x+h)) / (Real.sqrt (x*(x+h)) : ℂ) := by
  rw [dyadicGaussWeight_eq_of_pos _ ht (Nat.cast_nonneg _) hx,V0_eq_gCDF ht (by positivity)]
  simp only [sub_add_cancel, dbPhi, mul_assoc]

private def dbDiscK (T u : ℝ) (h m : ℕ) := dbDiscCoeff m h * shiftedGaussKernel T u h m

private def dbDiscBlock (T u : ℝ) (i : ℤ) (h : ℕ) :=
  ∑ m ∈ Finset.Icc 1 ⌊4*(2:ℝ)^(i-1)⌋₊, dbPhi i m * dbDiscK T u h m

private def dbMainBlock (T u : ℝ) (i : ℤ) (h : ℕ) :=
  ∫ x in Ici 1, dbPhi i x * dbMainK T u h x

private lemma dbBlock_eq {T : ℝ} (hT : 0 < T) (u : ℝ) (i : ℤ) (h : ℕ)
    (hM : 4 ≤ (2:ℝ)^(i-1)) :
    singleGaussDyadicError T u i h = dbDiscBlock T u i h - dbMainBlock T u i h := by
  let M := (2:ℝ)^(i-1)
  have hM0 : 0 < M := by dsimp [M]; positivity
  let S := Finset.Icc 1 ⌊4*M⌋₊
  let J := Icc (T/8) (3*T)
  have hab : T/8 ≤ 3*T := by linarith
  have hpos {t} (ht : t ∈ J) : 0 < t := (div_pos hT (by norm_num : (0:ℝ)<8)).trans_le ht.1
  let F (m : ℕ) (t : ℝ) := dbPhi i m * dbDiscCoeff m h * dbK T u h t m
  let Q (t : ℝ) := ∫ x in Ici 1, dbSpatial T u h (dbPhi i) t x
  have hpoint {t : ℝ} (ht : t ∈ J) :
      dbGauss T u t * perShiftWeilError h M t (dyadicGaussWeight (i-1) t h) =
        (∑ m ∈ S, F m t) - Q t := by
    unfold perShiftWeilError
    rw [mul_sub,Finset.mul_sum,← intervalIntegral.integral_const_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro m hm
      have hm0 : 0 < (m:ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
      rw [dbWeight_pos _ _ (hpos ht) hm0]
      dsimp [F,dbDiscCoeff,dbK,dbPhase]; push_cast; ring
    · let f (x : ℝ) := dbGauss T u t *
          (dyadicGaussWeight (i-1) t h x * dbPhase h t x *
            ((estermannC2 h : ℂ)*(Real.log x)^2+(estermannC1 h : ℂ)*Real.log x+(estermannC0 h : ℂ)))
      change (∫ x in (M/2)..(4*M), f x) = _
      rw [intervalIntegral.integral_of_le (by linarith : M/2 ≤ 4*M),← integral_Icc_eq_integral_Ioc]
      have he := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume) (f := f)
        measurableSet_Ici.nullMeasurableSet (show Icc (M/2) (4*M) ⊆ Ici 1 from
          fun x hx => by change 1 ≤ x; change 4 ≤ M at hM; linarith only [hx.1,hM])
        (Eventually.of_forall fun x hx => by simp [f,dyadicGaussWeight_support _ _ _ x hx.2])
      rw [← he]
      apply setIntegral_congr_fun measurableSet_Ici
      intro x hx
      dsimp [f,dbSpatial,dbMainCoeff,dbPoly,dbK]
      rw [dbWeight_pos _ _ (hpos ht) (zero_lt_one.trans_le hx)]
      push_cast; ring
  have hF (m : ℕ) (hm : m ∈ S) : IntervalIntegrable (F m) volume (T/8) (3*T) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    have hx : (m:ℝ) ∈ Ici 1 := by change 1 ≤ (m:ℝ); exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact (continuousOn_const.mul ((dbK_cont hT u h).comp (continuousOn_id.prodMk continuousOn_const)
      fun _ ht => ⟨ht,hx⟩)).integrableOn_Icc
  have hQ : IntervalIntegrable Q volume (T/8) (3*T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (dbSpatial_int hT u h (dbPhi_cont i) (fun x _ => dbPhi_norm i x)).integral_prod_left
  change (∫ t in (T/8)..(3*T), dbGauss T u t * perShiftWeilError h M t _) = _
  rw [intervalIntegral.integral_congr (fun t ht => hpoint (by simpa only [J,uIcc_of_le hab] using ht)),
    intervalIntegral.integral_sub (by
      rw [show (fun t => ∑ m ∈ S, F m t) = ∑ m ∈ S, F m from funext fun _ => (Finset.sum_apply ..).symm]
      exact IntervalIntegrable.sum S hF) hQ,
    intervalIntegral.integral_finsetSum hF]
  change (∑ m ∈ S, ∫ t in (T/8)..(3*T), F m t) - (∫ t in (T/8)..(3*T), Q t) = _
  have he := dbFubini hT u h (dbPhi_cont i) (fun x _ => dbPhi_norm i x)
  change (∫ t in (T/8)..(3*T), Q t) = dbMainBlock T u i h at he
  rw [he]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by
    dsimp [F,dbDiscK,shiftedGaussKernel,dbK,dbGauss,dbPhase]
    rw [intervalIntegral.integral_const_mul,mul_assoc]

private def dbH (T δ : ℝ) := Finset.Icc 1 ⌊T^(1/8+2*δ)⌋₊
private def dbN (T δ : ℝ) := Finset.Icc 1 ⌊8*T^(1+δ)⌋₊

private lemma dbShifts_sub {T : ℝ} (hT : 0 < T) (δ : ℝ) (i : ℤ) :
    shiftedDivisorShifts T δ i ⊆ dbH T δ := by
  intro h hh
  obtain ⟨hl,hu⟩ := dbShifts_bounds hT hh
  refine Finset.mem_Icc.mpr ⟨hl,Nat.le_floor (hu.trans ?_)⟩
  calc _ ≤ T^(1+δ)/T^(7/8:ℝ)*T^δ := by gcongr; exact min_le_right ..
    _ = _ := by rw [← Real.rpow_sub hT,← Real.rpow_add hT]; congr 1; ring

private lemma dbM_upper {T : ℝ} (hT : 0 < T) (δ : ℝ) {i : ℤ} (hi : i ∈ shiftedDivisorDyads T δ) :
    (2:ℝ)^(i-1) ≤ 2*T^(1+δ) := by
  let U := T^(1+δ)
  have hU : 0 < U := Real.rpow_pos_of_pos hT _
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hi' : ((i-1:ℤ):ℝ) ≤ (⌈Real.log U / Real.log 2⌉:ℝ) := by
    exact_mod_cast (show i-1 ≤ ⌈Real.log U / Real.log 2⌉ from by
      have hb : i ≤ ⌈Real.log U/Real.log 2⌉+1 := (Finset.mem_Icc.mp hi).2
      omega)
  change (2:ℝ)^(i-1) ≤ 2*U
  apply (Real.zpow_le_iff_le_log (by norm_num) (by positivity)).mpr
  rw [Real.log_mul (by norm_num) hU.ne']
  have hc := (hi'.trans (Int.ceil_lt_add_one (Real.log U/Real.log 2)).le)
  have hh := mul_le_mul_of_nonneg_right hc hl.le
  rw [add_mul,div_mul_cancel₀ _ hl.ne',one_mul] at hh
  linarith only [hh]

private lemma dbM_sub {T : ℝ} (hT : 0 < T) (δ : ℝ) {i : ℤ} (hi : i ∈ shiftedDivisorDyads T δ) :
    Finset.Icc 1 ⌊4*(2:ℝ)^(i-1)⌋₊ ⊆ dbN T δ := by
  have hle := dbM_upper hT δ hi
  exact fun m hm => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
    (Finset.mem_Icc.mp hm).2.trans (Nat.floor_mono (by change 4*(2:ℝ)^(i-1) ≤ 8*T^(1+δ); linarith only [hle]))⟩

private lemma dbPhi_zero_above (i : ℤ) {m : ℕ} (hm : 1 ≤ m) (hm' : ⌊4*(2:ℝ)^(i-1)⌋₊ < m) :
    dbPhi i m = 0 := by
  have hpos : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : (2:ℝ)^(i+1) = 4*(2:ℝ)^(i-1) := by
    rw [show i+1 = (i-1)+2 by omega,zpow_add₀ (by norm_num : (2:ℝ)≠0)]; ring
  have hlog := (Real.zpow_le_iff_le_log (by norm_num) hpos).mp
    (hp ▸ (lt_of_not_ge (fun hc => hm'.not_ge (Nat.le_floor hc))).le)
  unfold dbPhi
  rw [dyadPhi_eq_zero_of_ge i,Complex.ofReal_zero]
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  push_cast at hlog
  nlinarith only [hlog, Real.log_pos (by norm_num : (1:ℝ)<2)]

private lemma dbRange_sub {T δ : ℝ} (hT : 1 ≤ T) :
    singleGaussRange T (8*δ) ⊆ dbN T δ ×ˢ dbH T δ := by
  intro ⟨m,h⟩ hp
  obtain ⟨hm,hh,hbox,hfreq⟩ := mem_singleGaussRange.mp hp
  have hT0 := zero_lt_one.trans_le hT
  obtain ⟨hhu,hmu⟩ := singleGauss_surviving_range hT0 (Real.rpow_pos_of_pos hT0 _) hh hbox hfreq
  rw [show 8*δ/8 = δ by ring] at hmu hfreq
  refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm,Nat.le_floor (hmu.trans ?_)⟩,
    Finset.mem_Icc.mpr ⟨hh,Nat.le_floor (hfreq.trans ?_)⟩⟩
  · linarith only [Real.rpow_pos_of_pos hT0 (1+δ)]
  · calc _ ≤ T^(1+δ)/T^(7/8:ℝ)*T^δ := by gcongr
         _ = _ := by rw [← Real.rpow_sub hT0,← Real.rpow_add hT0]; congr 1; ring

private lemma dbCover_mul (T δ : ℝ) (h : ℕ) (x : ℝ) (z : ℂ) :
    (shiftedGaussCover T δ h x:ℂ)*z = ∑ i ∈ shiftedDivisorDyads T δ,
      if h ∈ shiftedDivisorShifts T δ i then dbPhi i x*z else 0 := by
  unfold shiftedGaussCover
  rw [Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp [dbPhi]

private lemma dbPad {ι : Type*} [DecidableEq ι] {s r : Finset ι} (hs : s ⊆ r) (f : ι → ℂ) :
    (∑ x ∈ s, f x) = ∑ x ∈ r, if x ∈ s then f x else 0 :=
  Finset.sum_subset_zero_on_sdiff hs (fun _ hx => ite_eq_right (Finset.mem_sdiff.mp hx).2)
    (fun _ hx => (ite_eq_left hx).symm)

private lemma dbDiscTotal {T : ℝ} (hT : 0 < T) (δ u : ℝ) :
    (∑ i ∈ shiftedDivisorDyads T δ, ∑ h ∈ shiftedDivisorShifts T δ i, dbDiscBlock T u i h) =
      ∑ p ∈ dbN T δ ×ˢ dbH T δ, (shiftedGaussCover T δ p.2 p.1:ℂ)*dbDiscK T u p.2 p.1 := by
  classical
  simp_rw [dbCover_mul]
  rw [Finset.sum_comm (s := dbN T δ ×ˢ dbH T δ)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.sum_product,Finset.sum_comm,dbPad (dbShifts_sub hT δ i)]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hh : h ∈ shiftedDivisorShifts T δ i
  · simp only [hh,ite_true]
    exact Finset.sum_subset_zero_on_sdiff (dbM_sub hT δ hi)
      (fun m hm => by
        obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hm
        have hl := (Finset.mem_Icc.mp h1).1
        rw [dbPhi_zero_above _ hl (lt_of_not_ge fun hc => h2 (Finset.mem_Icc.mpr ⟨hl,hc⟩)),zero_mul])
      (fun _ _ => rfl)
  · simp [hh]

private lemma dbMainTotal {T : ℝ} (hT : 0 < T) (δ u : ℝ) :
    (∑ i ∈ shiftedDivisorDyads T δ, ∑ h ∈ shiftedDivisorShifts T δ i, dbMainBlock T u i h) =
      ∑ h ∈ dbH T δ, ∫ x in Ici 1, (shiftedGaussCover T δ h x:ℂ)*dbMainK T u h x := by
  classical
  simp_rw [dbPad (dbShifts_sub hT δ _) (dbMainBlock T u _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  simp_rw [dbCover_mul]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => by by_cases hh : h ∈ shiftedDivisorShifts T δ i <;> simp [hh,dbMainBlock]
  · intro i _
    by_cases hh : h ∈ shiftedDivisorShifts T δ i
    · simpa only [hh,ite_true,IntegrableOn] using dbMainK_int hT u h (dbPhi_cont i) (fun x _ => dbPhi_norm i x)
    · simp [hh]

private lemma dbDiscCoeff_le {m h : ℕ} (hm : 1 ≤ m) :
    ‖dbDiscCoeff m h‖ ≤ (m:ℝ)*((m:ℝ)+(h:ℝ)) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn : (1:ℝ) ≤ (m:ℝ)+h := by linarith only [hm',(Nat.cast_nonneg h : (0:ℝ) ≤ h)]
  have hs : 1 ≤ Real.sqrt ((m:ℝ)*((m:ℝ)+h)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    simpa using mul_le_mul hm' hn (by norm_num) (Nat.cast_nonneg _)
  rw [dbDiscCoeff,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (div_le_self (Nat.cast_nonneg _) hs).trans ?_
  exact_mod_cast Nat.mul_le_mul (Nat.card_divisors_le_self m) (Nat.card_divisors_le_self (m+h))

private lemma dbDiskError {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/40) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T u : ℝ}, 32 ≤ T → T/4 ≤ u → u ≤ 2*T →
      ‖(∑ p ∈ singleGaussRange T (8*δ), singleGaussModelIntegral T u p) -
        ∑ i ∈ shiftedDivisorDyads T δ, ∑ h ∈ shiftedDivisorShifts T δ i, dbDiscBlock T u i h‖ ≤ B := by
  classical
  obtain ⟨C,hC,hdisc⟩ := shiftedGaussKernel_discard hδ (by linarith only [hδ'])
  obtain ⟨L,hL,hcard⟩ := shiftedDivisorDyads_count hδ
  refine ⟨8*L*C,by positivity,?_⟩
  intro T u hT hu hu'
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  let r := singleGaussRange T (8*δ)
  let s := dbN T δ ×ˢ dbH T δ
  have hcard' : (s.card:ℝ) ≤ 8*T^3 := by
    dsimp [s,dbN,dbH]
    simp only [Finset.card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
    have h1 := (Nat.floor_le (by positivity : 0 ≤ 8*T^(1+δ))).trans
      (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hT1
        (by linarith only [hδ'] : 1+δ ≤ 2)).trans_eq (Real.rpow_two _)) (by norm_num))
    have h2 := (Nat.floor_le (Real.rpow_nonneg hT0.le (1/8+2*δ))).trans
      ((Real.rpow_le_rpow_of_exponent_le hT1 (by linarith only [hδ'] : 1/8+2*δ ≤ 1)).trans_eq (Real.rpow_one _))
    exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hpt (p : ℕ × ℕ) (hp : p ∈ s) :
      ‖(if p ∈ r then singleGaussModelIntegral T u p else 0) -
        (shiftedGaussCover T δ p.2 p.1:ℂ)*dbDiscK T u p.2 p.1‖ ≤ L*C*T^(-9:ℝ) := by
    obtain ⟨m,h⟩ := p
    obtain ⟨hm',hh'⟩ := Finset.mem_product.mp hp
    have hm := (Finset.mem_Icc.mp hm').1
    have hh := (Finset.mem_Icc.mp hh').1
    have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have hm0 := zero_lt_one.trans_le hm1
    have hX : 0 < (m:ℝ)*((m:ℝ)+(h:ℝ)) := by positivity
    have hgood : (m,h) ∈ r ↔ shiftedGaussGood T δ h m := by
      simp only [r,mem_singleGaussRange,hm,hh,true_and,shiftedGaussGood,Nat.cast_mul,Nat.cast_add,
        show 8*δ/4=2*δ by ring, show 8*δ/8=δ by ring]
    by_cases hg : (m,h) ∈ r
    · rw [ite_eq_left hg,shiftedGaussCover_eq_one hT1 hδ.le hm1 hh (hgood.mp hg),
        Complex.ofReal_one,one_mul,singleGaussModelIntegral_eq_shiftedGaussKernel T u hm hh]
      simp only [dbDiscK,sub_self,norm_zero]; positivity
    · have hker := hdisc hT hu hu' (by exact_mod_cast (by omega : 0<h)) hm0 (mt hgood.mpr hg)
      have hk := (mul_le_mul (dbDiscCoeff_le hm) hker (norm_nonneg _) hX.le).trans_eq
        (show _ = C*T^(-10:ℝ) by field_simp)
      have hcv := (shiftedGaussCover_abs T δ h m).trans ((hcard hT1).trans
        (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hT1 (by linarith only [hδ'] : δ≤1)).trans_eq
          (Real.rpow_one T)) hL.le))
      rw [ite_eq_right hg,zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,dbDiscK,norm_mul]
      have he : T*T^(-10:ℝ) = T^(-9:ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one T]
        rw [← Real.rpow_add hT0]; norm_num
      exact (mul_le_mul hcv hk (by positivity) (by positivity)).trans_eq (by rw [← he]; ring)
  rw [dbDiscTotal hT0,dbPad (dbRange_sub hT1 : r ⊆ s),← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
  simp only [Finset.sum_const,nsmul_eq_mul]
  have he : T^3*T^(-9:ℝ) = T^(-6:ℝ) := by
    rw [← Real.rpow_natCast T 3,← Real.rpow_add hT0]; norm_num
  calc _ ≤ 8*T^3*(L*C*T^(-9:ℝ)) := mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ = (8*L*C)*T^(-6:ℝ) := by rw [← he]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hT1 (by norm_num))

private def dbMean (T u : ℝ) (f : ℝ → ℝ) :=
  ∫ t in (T/8)..(3*T), Real.exp (-((t-u)/T^(7/8:ℝ))^2)*f t

private def dbErrors (T δ u : ℝ) :=
  ∑ i ∈ shiftedDivisorDyads T δ, ∑ h ∈ shiftedDivisorShifts T δ i, singleGaussDyadicError T u i h

private lemma dbMain_intvalue {T : ℝ} (hT : 0 < T) (u : ℝ) (h : ℕ) :
    (∫ x in Ici 1, dbMainK T u h x) =
      ∫ t in (T/8)..(3*T), dbGauss T u t * offDiagMainTerm estermannC2 estermannC1 estermannC0 t h := by
  have he := dbFubini hT u h (f := fun _ => 1) continuousOn_const (by simp)
  simp only [one_mul] at he
  rw [← he]
  apply intervalIntegral.integral_congr
  intro t _
  change (∫ x in Ici 1, dbSpatial T u h (fun _ => 1) t x) =
    dbGauss T u t * (∫ x in Ici 1, dbMainCoeff h x * (dbPhase h t x * V0 1 t (x*(x+h))))
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ici
  intro x _
  dsimp [dbSpatial,dbMainK,dbK,dbMainCoeff,dbPoly,dbPhase]
  ring

private lemma dbMain_mean {T : ℝ} (hT : 0 < T) (δ u : ℝ) :
    4*(∑ h ∈ dbH T δ, ∫ x in Ici 1, dbMainK T u h x).re =
      dbMean T u (dyadicEstermannSum (1/8+2*δ) T) := by
  let F (h : ℕ) (t : ℝ) := dbGauss T u t * offDiagMainTerm estermannC2 estermannC1 estermannC0 t h
  have hab : T/8 ≤ 3*T := by linarith
  have hi (h : ℕ) : IntervalIntegrable (F h) volume (T/8) (3*T) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    refine (ContinuousOn.mul ?_ (continuousOn_offDiagMainTerm _ _ _ _ (by positivity))).integrableOn_Icc
    exact (Complex.continuous_ofReal.comp (by fun_prop : Continuous
      (fun t : ℝ => Real.exp (-((t-u)/T^(7/8:ℝ))^2)))).continuousOn
  simp_rw [dbMain_intvalue hT u]
  change 4*(∑ h ∈ dbH T δ, ∫ t in (T/8)..(3*T), F h t).re = _
  rw [← intervalIntegral.integral_finsetSum (fun h _ => hi h)]
  have hi' : IntervalIntegrable (fun t => ∑ h ∈ dbH T δ, F h t) volume (T/8) (3*T) := by
    rw [show (fun t => ∑ h ∈ dbH T δ, F h t) = ∑ h ∈ dbH T δ, F h from funext fun _ => (Finset.sum_apply ..).symm]
    exact IntervalIntegrable.sum _ (fun h _ => hi h)
  rw [show (∫ t in (T/8)..(3*T), ∑ h ∈ dbH T δ, F h t).re =
        ∫ t in (T/8)..(3*T), (∑ h ∈ dbH T δ, F h t).re from
      (Complex.reCLM.intervalIntegral_comp_comm hi').symm,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [F,dbGauss,dyadicEstermannSum,dbH]
  rw [← Finset.mul_sum,Complex.re_ofReal_mul]
  ring

private lemma dbMain_rem {T : ℝ} (hT : 0 < T) (δ u : ℝ) (h : ℕ) :
    (∫ x in Ici 1, (shiftedGaussCover T δ h x:ℂ)*dbMainK T u h x) =
      (∫ x in Ici 1, dbMainK T u h x) - shiftedGaussMainRemainder T δ u h := by
  have hf := dbMainK_int hT u h (f := fun _ => 1) continuousOn_const (by simp)
  simp only [one_mul] at hf
  have hc : IntegrableOn (fun x => (shiftedGaussCover T δ h x:ℂ)*dbMainK T u h x) (Ici 1) := by
    simp_rw [dbCover_mul]
    apply integrable_finsetSum
    intro i _
    by_cases hm : h ∈ shiftedDivisorShifts T δ i
    · simpa only [hm,ite_true,IntegrableOn] using dbMainK_int hT u h (dbPhi_cont i) (fun x _ => dbPhi_norm i x)
    · simp [hm]
  have he : shiftedGaussMainRemainder T δ u h =
      (∫ x in Ici 1, dbMainK T u h x) - ∫ x in Ici 1, (shiftedGaussCover T δ h x:ℂ)*dbMainK T u h x := by
    rw [← integral_sub hf hc]
    apply setIntegral_congr_fun measurableSet_Ici
    intro x _
    dsimp [dbMainK]
    push_cast; ring
  rw [he,sub_sub_cancel]

private lemma dbModel_comparison {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/40) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T u : ℝ}, 32 ≤ T → T/4 ≤ u → u ≤ 2*T →
      |singleGaussModel T (8*δ) u - 4*(dbErrors T δ u).re -
        dbMean T u (dyadicEstermannSum (1/8+2*δ) T)| ≤ B := by
  obtain ⟨A,hA,hdisc⟩ := dbDiskError hδ hδ'
  obtain ⟨C,hC,hrem⟩ := shiftedGaussMainRemainder_bound hδ hδ'
  refine ⟨4*(A+C),by positivity,?_⟩
  intro T u hT hu hu'
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  let D := ∑ i ∈ shiftedDivisorDyads T δ, ∑ h ∈ shiftedDivisorShifts T δ i, dbDiscBlock T u i h
  let P := ∑ h ∈ dbH T δ, ∫ x in Ici 1, dbMainK T u h x
  let R := ∑ h ∈ dbH T δ, shiftedGaussMainRemainder T δ u h
  let F := ∑ p ∈ singleGaussRange T (8*δ), singleGaussModelIntegral T u p
  have he : dbErrors T δ u = D-(P-R) := by
    unfold dbErrors
    calc _ = ∑ i ∈ shiftedDivisorDyads T δ, ∑ h ∈ shiftedDivisorShifts T δ i,
          (dbDiscBlock T u i h-dbMainBlock T u i h) := Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun h hh => dbBlock_eq hT0 u i h
              (dbAdmissibleShift hT (by linarith only [hδ']) hh).2.1
      _ = _ := by
        simp only [Finset.sum_sub_distrib, dbMainTotal hT0, dbMain_rem hT0, D,P,R]
  have hr : ‖R‖ ≤ C := (hrem hT hu hu').trans
    (mul_le_of_le_one_right hC.le (Real.rpow_le_one_of_one_le_of_nonpos hT1 (by norm_num)))
  have hd : ‖F-D‖ ≤ A := hdisc hT hu hu'
  have hf : singleGaussModel T (8*δ) u = 4*F.re := rfl
  rw [hf,he,← dbMain_mean hT0]
  change |4*F.re-4*(D-(P-R)).re-4*P.re| ≤ _
  calc _ = 4*|(F-D-R).re| := by
          rw [← abs_of_pos (by norm_num : (0:ℝ)<4),← abs_mul]
          congr 1; simp only [Complex.sub_re]; ring
    _ ≤ 4*(A+C) := mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans ((norm_sub_le ..).trans (add_le_add hd hr))) (by norm_num)

/-- The averaged off-diagonal bound, conditional only on the per-shift dyadic estimate. -/
theorem single_gauss_offDiag_of_perShiftWeil (H : HasPerShiftOscWeil) :
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ T u : ℝ, 4 ≤ T → T / 4 ≤ u → u ≤ 2 * T →
          let G := T ^ ((7 : ℝ) / 8)
          |∫ t in (T / 8)..(3 * T), Real.exp (-((t - u) / G) ^ 2) * offDiagSum t| ≤
            C * G * T ^ ε := by
  intro ε hε
  let δ := min (ε/8) (1/40)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1/40 := min_le_right ..
  have hdε : 8*δ ≤ ε := by linarith only [min_le_left (ε/8) (1/40)]
  obtain ⟨C,L,hC,hL,hb⟩ := H.singleGauss_blocks hd hd'
  obtain ⟨A,hA,hmodel⟩ := dbModel_comparison hd hd'
  obtain ⟨B,hB,hmain⟩ := estermannMain_singleGauss_bound
    (α := 1/8+2*δ) (by linarith only [hd]) (by linarith only [hd']) (η := 8*δ) (by positivity)
  refine singleGauss_offDiag_of_weil hd (by linarith only [hd']) hdε hC.le hL.le
    (B := A+B) (by positivity) ?_
  intro T u hT hu hu'
  obtain ⟨b,he,_,hs,hf⟩ := hb (u := u) hT
  refine ⟨b,?_⟩
  have ht : b.total = dbErrors T δ u := by simp only [SingleGaussWeilBlocks.total,he,hs,hf,dbErrors]
  have ham := hmodel hT hu hu'
  have hbm := hmain (u := u) hT
  change |dbMean T u (dyadicEstermannSum (1/8+2*δ) T)| ≤ _ at hbm
  have hT1 : 1 ≤ T := by linarith only [hT]
  have ha := (le_mul_of_one_le_right hA.le (Real.one_le_rpow hT1 (by norm_num : (0:ℝ)≤7/8))).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hT1 (show 0≤8*δ by positivity)))
  rw [ht]
  unfold singleGaussModel at ham
  rw [abs_le] at ham hbm ⊢
  constructor <;> nlinarith only [ham.1,ham.2,hbm.1,hbm.2,ha,
    mul_nonneg (mul_nonneg (add_nonneg hA.le hB.le) (Real.rpow_nonneg (zero_le_one.trans hT1) (7/8)))
      (Real.rpow_nonneg (zero_le_one.trans hT1) (8*δ))]

private def dbRatio (z : ℝ × ℝ) :=
  dbSafe z.2 * dyadicLogMean (dbSafe (1 + z.1/dbSafe z.2))

private lemma dbRatio_smooth : ContDiff ℝ (⊤ : ℕ∞) dbRatio := by
  have hr : ContDiff ℝ (⊤ : ℕ∞) (dyadicLogMean ∘ dbSafe) :=
    contDiff_iff_contDiffAt.mpr fun x => (dyadicLogMean_smooth (dbSafe_pos x)).comp x dbSafe_smooth.contDiffAt
  exact (dbSafe_smooth.comp contDiff_snd).mul (hr.comp
    (contDiff_const.add (contDiff_fst.div (dbSafe_smooth.comp contDiff_snd) fun p => (dbSafe_pos p.2).ne')))

private lemma dbRatio_jets : DBJets (fun p y => dbRatio (p.1,y)) := by
  choose C hC using dyadicWindow_partial_bound dbRatio_smooth
  exact ⟨fun p => (dbRatio_smooth.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id),
    dbEnvelope C 4,dbEnvelope_pos ..,fun p hp y hy k hk => (hC k _ hp _ hy).trans (dbEnvelope_le C hk)⟩

private def dbWinBase (a y : ℝ) := dbBump y * dbInv y * dbInv (y+a) * dbRatio (a,y)
private def dbWinProfile (g : ℝ → ℝ) (p : ℝ × ℝ) (y : ℝ) :=
  dbWinBase p.1 y * g (p.2-(dbLog y+dbLog (y+p.1)))

private def dbWinTest (g : ℝ → ℝ) (M h t x : ℝ) : ℂ :=
  (h⁻¹ * dbWinProfile g (h/M, Real.log (t^2/(4*Real.pi^2*M^2))) (M⁻¹*x) : ℝ)

private def dbBoundedJets (g : ℝ → ℝ) : Prop := ContDiff ℝ 4 g ∧
  ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, k ≤ 4 → ∀ z : ℝ, ‖iteratedDeriv k g z‖ ≤ B

private lemma dbCDF_jet : dbBoundedJets gCDF :=
  ⟨gCDF_contDiff.of_le (by simp),gCDF_uniform_jet 4⟩

private lemma dbDensity_jet : dbBoundedJets (deriv gCDF) := by
  obtain ⟨B,hB,h⟩ := gCDF_uniform_jet 5
  exact ⟨(contDiff_infty_iff_deriv.mp gCDF_contDiff).2.of_le (by simp),B,hB,
    fun k hk z => by rw [← iteratedDeriv_succ']; exact h _ (by omega) z⟩

private lemma dbWinProfile_jets {g : ℝ → ℝ} (hg : dbBoundedJets g) : DBJets (dbWinProfile g) :=
  ((((dbJets_fixed dbBump dbBump_smooth).mul (dbJets_fixed dbInv dbInv_smooth)).mul
    (dbJets_translate dbInv dbInv_smooth Prod.fst (fun _ hp => hp))).mul dbRatio_jets).mul
    (((dbJets_fixed dbLog dbLog_smooth).add
      (dbJets_translate dbLog dbLog_smooth Prod.fst (fun _ hp => hp))).translate_comp hg.1 hg.2)

private lemma dbWinProfile_zero (g : ℝ → ℝ) (p : ℝ × ℝ) {y : ℝ} (hy : y ∉ Icc (1/2:ℝ) 4) :
    dbWinProfile g p y = 0 := by
  rcases not_and_or.mp hy with hl | hr
  · simp [dbWinProfile,dbWinBase,dbBump_low (le_of_not_ge hl)]
  · simp [dbWinProfile,dbWinBase,dbBump_high (le_of_not_ge hr)]

private lemma dbWinTest_estimate (H : HasPerShiftOscWeil) {δ : ℝ} (hδ : 0 < δ)
    {g : ℝ → ℝ} (hg : dbBoundedJets g) :
    ∃ B : ℝ, 0 < B ∧ ∀ {M t : ℝ} {h : ℕ}, 4 ≤ M → 1 ≤ h → (h:ℝ) ≤ M^(1/3:ℝ) → 4 ≤ t →
      ‖perShiftWeilError h M t (dbWinTest g M h t)‖ ≤ B*(M/h)*M^(-(1/4:ℝ)+δ)*(1+t*h/M) := by
  obtain ⟨C,hC,hW⟩ := H δ hδ
  obtain ⟨A,hA,hj⟩ := (dbWinProfile_jets hg).bound
  refine ⟨C*A,by positivity,?_⟩
  intro M t h hM hh hcube ht
  have hM0 : 0 < M := by linarith
  have hh0 : 0 < (h:ℝ) := by exact_mod_cast (by omega : 0<h)
  let p : ℝ × ℝ := (h/M,Real.log (t^2/(4*Real.pi^2*M^2)))
  have hp : p.1 ∈ Icc 0 (1/4) := ⟨div_nonneg hh0.le hM0.le,(div_le_iff₀ hM0).mpr
    (by change (h:ℝ) ≤ 1/4*M; linarith only [dbQuarterOfCube hM hcube])⟩
  have hs := (dbWinProfile_jets hg).smooth p
  have he := hW h M t ((h:ℝ)⁻¹*A) (dbWinTest g M h t) hh hM hcube ht (by positivity)
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hs.comp (contDiff_const.mul contDiff_id)))) (by
      intro x hx
      have hy : M⁻¹*x ∉ Icc (1/2:ℝ) 4 := by
        intro hy; rw [← div_eq_inv_mul] at hy
        exact hx ⟨by linarith only [(le_div_iff₀ hM0).mp hy.1],(div_le_iff₀ hM0).mp hy.2⟩
      simp [dbWinTest,dbWinProfile_zero _ _ hy]) (fun k hk x => dyadicWindow_rescale_deriv hs hA.le
        (inv_nonneg.mpr hh0.le) hM0 (fun _ hy => dbWinProfile_zero g p hy) (hj p hp) hk x)
  exact he.trans_eq (by ring)

private lemma dbWinBase_cont (a : ℝ) : Continuous (dbWinBase a) :=
  (((dbBump_smooth.continuous.mul dbInv_smooth.continuous).mul
    (dbInv_smooth.continuous.comp (continuous_id.add continuous_const))).mul
      (dbRatio_smooth.continuous.comp (continuous_const.prodMk continuous_id)))

private lemma dbWinTest_cont {a b M : ℝ} (ha : 0 < a) (hM : 0 < M) (h : ℕ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ContinuousOn (Function.uncurry (dbWinTest g M h)) (Icc a b ×ˢ Ici 1) := by
  intro ⟨t,x⟩ ht
  have ht0 : 0 < t := ha.trans_le ht.1.1
  apply ContinuousAt.continuousWithinAt
  apply Complex.continuous_ofReal.continuousAt.comp
  apply ContinuousAt.mul continuousAt_const
  apply ContinuousAt.mul ((dbWinBase_cont _).continuousAt.comp (continuous_const.mul continuous_snd).continuousAt)
  apply hg.continuousAt.comp
  apply ContinuousAt.sub ?_ (ContinuousAt.add (dbLog_smooth.continuous.continuousAt.comp
    (continuous_const.mul continuous_snd).continuousAt) (dbLog_smooth.continuous.continuousAt.comp
      ((continuous_const.mul continuous_snd).add continuous_const).continuousAt))
  fun_prop (disch := (dsimp; positivity))

private lemma dbWinTest_deriv {M t : ℝ} (hM : 0 < M) (ht : 0 < t) (h x : ℝ) :
    HasDerivAt (fun v => dbWinTest gCDF M h v x) ((2/t:ℝ)*dbWinTest (deriv gCDF) M h t x) t := by
  let y := M⁻¹*x
  let a := h/M
  let L (v : ℝ) := Real.log (v^2/(4*Real.pi^2*M^2))-(dbLog y+dbLog (y+a))
  have hd : HasDerivAt L (2/t) t := by
    have h := ((((hasDerivAt_pow 2 t).div_const (4*Real.pi^2*M^2)).log (by positivity)).sub_const
      (dbLog y+dbLog (y+a)))
    apply h.congr_deriv
    field_simp [Real.pi_ne_zero,hM.ne',ht.ne']; ring
  have hc := (((gCDF_contDiff.differentiable (by simp) _).hasDerivAt.comp t hd).const_mul
    (dbWinBase a y)).const_mul h⁻¹
  exact (Complex.ofRealCLM.hasDerivAt.scomp t hc).congr_deriv (by
    dsimp [dbWinTest,dbWinProfile,L,a,y]; push_cast; simp; ring)

private lemma dbWinTest_cancel (j : ℤ) (t : ℝ) {x : ℝ} {h : ℕ} (hx : 1 ≤ x) (hh : 1 ≤ h) :
    let M := (2:ℝ)^j
    dyadicGaussWeight j t h x = (Real.log ((x+h)/x):ℂ)*dbWinTest gCDF M h t x := by
  intro M
  let y := M⁻¹*x
  let a := (h:ℝ)/M
  have hM : 0 < M := by dsimp [M]; positivity
  have hh0 : 0 < (h:ℝ) := by exact_mod_cast (by omega : 0<h)
  have hx0 := zero_lt_one.trans_le hx
  have hy : 0 < y := mul_pos (inv_pos.mpr hM) hx0
  let p : ℝ × ℝ := (a,Real.log (t^2/(4*Real.pi^2*M^2)))
  change ((M⁻¹*dbProfile p y:ℝ):ℂ) = _*((((h:ℝ)⁻¹ * dbWinProfile gCDF p y):ℝ):ℂ)
  by_cases hb : y ∈ Icc (1/2:ℝ) 4
  · have hratio : (x+(h:ℝ))/x = 1+a/y := by dsimp [a,y]; field_simp
    have hr : 1 < 1+a/y := lt_add_of_pos_right _ (div_pos (div_pos hh0 hM) hy)
    have hq : dbRatio (a,y)*Real.log ((x+(h:ℝ))/x) = a := by
      simp only [dbRatio,dbSafe_high (by linarith only [hb.1] : 3/8≤y),hratio,
        dbSafe_high (by linarith only [hr] : 3/8≤1+a/y),mul_assoc,dyadicLogMean_mul_log hr]
      field_simp; ring
    rw [← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    dsimp only [dbProfile,dbWinProfile,dbWinBase, p, Prod.fst, Prod.snd]
    have he : (h:ℝ)⁻¹*(dbRatio (a,y)*Real.log ((x+h)/x)) = M⁻¹ := by rw [hq]; dsimp [a]; field_simp
    linear_combination -(dbBump y*dbInv y*dbInv (y+a)*gCDF (p.2-(dbLog y+dbLog (y+a))))*he
  · simp [dbProfile_zero p hb,dbWinProfile_zero _ p hb]

private lemma dbAct_eq (h : ℕ) (M t : ℝ) (W : ℝ → ℝ → ℂ) :
    dyadicWindowAct h M W t = perShiftWeilError h M t (W t) := by
  simp only [dyadicWindowAct,dyadicWindowFunctional,dyadicWindowPhase,perShiftWeilError,mul_assoc]

private def dbNorm (T : ℝ) := 1/(Real.sqrt Real.pi*T^(7/8:ℝ))
private def dbWindowError (T : ℝ) (i : ℤ) (h : ℕ) :=
  (4:ℂ)*((dbNorm T : ℂ)*∫ u in (T/2)..T, singleGaussDyadicError T u i h)

private lemma dbWindow_block (H : HasPerShiftOscWeil) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {i : ℤ} {T : ℝ} {h : ℕ},
      let M := (2:ℝ)^(i-1)
      32 ≤ T → 4 ≤ M → 1 ≤ h → (h:ℝ) ≤ M^(1/3:ℝ) →
      ContinuousOn (fun u => singleGaussDyadicError T u i h) (Icc (T/2) T) ∧
      ‖dbWindowError T i h‖ ≤ B*(M/h)*M^(-(1/4:ℝ)+δ)*(1+T*h/M) := by
  obtain ⟨C,hC,hQ⟩ := dbWinTest_estimate H hδ dbCDF_jet
  obtain ⟨D,hD,hV⟩ := dbWinTest_estimate H hδ dbDensity_jet
  refine ⟨600*(C+D),by positivity,?_⟩
  intro i T h M hT hM hh hcube
  have hM0 : 0 < M := by linarith only [hM]
  have hT0 : 0 < T := by linarith only [hT]
  have hh0 : 0 < (h:ℝ) := by exact_mod_cast (by omega : 0<h)
  let J := Icc (T/8) (3*T)
  let W := fun t => dyadicGaussWeight (i-1) t h
  let Q := dbWinTest gCDF M h
  let V := dbWinTest (deriv gCDF) M h
  let dQ (t x : ℝ) := ((2/t:ℝ):ℂ)*V t x
  let freq (x : ℝ) := (Real.log ((x+(h:ℝ))/x):ℂ)
  have ht4 (t : ℝ) (ht : t ∈ J) : 4 ≤ t := by linarith only [ht.1,hT]
  have he (t : ℝ) (_ht : t ∈ J) (x : ℝ) (hx : x ∈ Ici 1) : W t x = freq x*Q t x :=
    dbWinTest_cancel _ t hx hh
  have hcQ := dbWinTest_cont (b := 3*T) (by positivity : 0<T/8) hM0 h gCDF_contDiff.continuous
  have hcV := dbWinTest_cont (b := 3*T) (by positivity : 0<T/8) hM0 h dbDensity_jet.1.continuous
  have hω : ContinuousOn freq (Ici 1) := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    apply ContinuousAt.continuousWithinAt
    apply Complex.continuous_ofReal.continuousAt.comp
    fun_prop (disch := positivity)
  have hcW : ContinuousOn (Function.uncurry W) (J ×ˢ Ici 1) :=
    ((hω.comp continuous_snd.continuousOn (fun _ (hp : _ ∈ J ×ˢ Ici (1:ℝ)) => hp.2)).mul hcQ).congr
      fun z hz => he z.1 hz.1 z.2 hz.2
  have hcdQ : ContinuousOn (Function.uncurry dQ) (J ×ˢ Ici 1) := by
    apply ContinuousOn.mul _ hcV
    apply Complex.continuous_ofReal.comp_continuousOn
    exact continuousOn_const.div continuous_fst.continuousOn fun z hz => (by linarith only [ht4 _ hz.1] : 0<z.1).ne'
  let K := (C+D)*(M/h)*M^(-(1/4:ℝ)+δ)*(1+3*T*h/M)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbudget {c t : ℝ} (hc : c ≤ C+D) (ht : t ∈ J) :
      c*(M/h)*M^(-(1/4:ℝ)+δ)*(1+t*h/M) ≤ K := by
    have ht0 : 0 < t := by linarith only [ht4 t ht]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
      (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 (Nat.cast_nonneg h))
        hM0.le) 1) (by positivity) (by positivity)
  have hq (t) (ht : t ∈ J) : ‖dyadicWindowAct h M Q t‖ ≤ K := by
    rw [dbAct_eq]
    exact (hQ hM hh hcube (ht4 t ht)).trans (hbudget (by linarith only [hD]) ht)
  have hv (t) (ht : t ∈ J) : ‖dyadicWindowAct h M dQ t‖ ≤ (16/T)*K := by
    have ht0 : 0 < t := by linarith only [ht4 t ht]
    have hv' : ‖dyadicWindowAct h M V t‖ ≤ K := by
      rw [dbAct_eq]
      exact (hV hM hh hcube (ht4 t ht)).trans (hbudget (by linarith only [hC]) ht)
    rw [show dyadicWindowAct h M dQ t = ((2/t:ℝ):ℂ)*dyadicWindowAct h M V t from
      dyadicWindowAct_const_mul h M t V (fun t => ((2/t:ℝ):ℂ)),
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact mul_le_mul ((div_le_div_iff₀ ht0 hT0).mpr (by linarith only [ht.1])) hv' (norm_nonneg _) (by positivity)
  have hw := dyadicWindow_normalized_block hT0 hM hh hcW hcQ hcdQ he
    (fun t ht x _ => dbWinTest_deriv hM0 (by linarith only [ht4 t ht]) _ x) hK hq hv
  simp only [dbAct_eq] at hw
  refine ⟨hw.1,?_⟩
  unfold dbWindowError
  rw [norm_mul,show ‖(4:ℂ)‖=4 by norm_num]
  refine (mul_le_mul_of_nonneg_left hw.2 (by norm_num : (0:ℝ)≤4)).trans ?_
  let R := (C+D)*(M/h)*M^(-(1/4:ℝ)+δ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  change 4*(50*(R*(1+3*T*h/M))) ≤ _
  calc _ ≤ 4*(50*(R*(3*(1+T*h/M)))) := by
          gcongr
          rw [show 3*T*h/M=3*(T*h/M) by ring,mul_add,mul_one]
          linarith
    _ = _ := by dsimp [R]; ring

private lemma dbWindow_blocks (H : HasPerShiftOscWeil) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/40) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ {T : ℝ}, 32 ≤ T →
      ∃ b : SingleGaussWeilBlocks T δ C L,
        b.total.re = dbNorm T * ∫ u in (T/2)..T, 4*(dbErrors T δ u).re ∧
        ContinuousOn (fun u => 4*(dbErrors T δ u).re) (Icc (T/2) T) := by
  obtain ⟨B,hB,hblock⟩ := dbWindow_block H hδ
  obtain ⟨L,hL,hcard⟩ := shiftedDivisorDyads_count hδ
  refine ⟨32*B,L,by positivity,hL,?_⟩
  intro T hT
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  have hab : T/2 ≤ T := by linarith only [hT]
  have hw (i : ℤ) (h : ℕ) (hh : h ∈ shiftedDivisorShifts T δ i) := by
    obtain ⟨h1,hM,_⟩ := dbAdmissibleShift hT (by linarith only [hδ']) hh
    exact hblock (i := i) hT hM h1 (shiftedDivisorShifts_le_cuberoot hT hδ' hh)
  have hc : ContinuousOn (dbErrors T δ) (Icc (T/2) T) := continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun h hh => (hw i h hh).1
  refine ⟨{ dyads := shiftedDivisorDyads T δ, scale := shiftedDivisorScale T δ, shifts := shiftedDivisorShifts T δ,
            error := dbWindowError T, count := hcard hT1, scale_bounds := fun i _ => dbScale_bounds hT0 δ i,
            shift_bounds := fun _ _ _ hh => dbShifts_bounds hT0 hh, weil := ?_ }, ?_,
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hc)⟩
  · intro i hi h hh
    let M := (2:ℝ)^(i-1)
    let S := shiftedDivisorScale T δ i
    let G := T^(7/8:ℝ)
    have hS : 0<S := (dbScale_bounds hT0 δ i).1
    have hM : 0<M := by dsimp [M]; positivity
    have hMS : M ≤ 2*S := by
      dsimp [S,shiftedDivisorScale]; rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
      exact le_min (by change M≤2*(4*M); linarith only [hM]) (dbM_upper hT0 δ hi)
    have hr := dbRebudget hδ.le (by linarith only [hδ']) (show 0≤M/h by positivity) hS hM
      (min_le_left .. : S≤4*M) (mul_nonneg hT0.le (Nat.cast_nonneg h))
    have hq : M/h ≤ 2*max G (S/h) := (div_le_div_of_nonneg_right hMS (Nat.cast_nonneg h)).trans
      (by rw [mul_div_assoc]; gcongr; exact le_max_right ..)
    refine (hw i h hh).2.trans ?_
    calc B*(M/h)*M^(-(1/4:ℝ)+δ)*(1+T*h/M) = B*((M/h)*M^(-(1/4:ℝ)+δ)*(1+T*h/M)) := by ring
      _ ≤ B*(16*(M/h)*S^(-(1/4:ℝ)+δ)*(1+T*h/S)) := mul_le_mul_of_nonneg_left hr hB.le
      _ ≤ B*(16*(2*max G (S/h))*S^(-(1/4:ℝ)+δ)*(1+T*h/S)) := by gcongr
      _ = _ := by ring
  · have hi (i : ℤ) (h : ℕ) (hh : h ∈ shiftedDivisorShifts T δ i) :
        IntervalIntegrable (fun u => singleGaussDyadicError T u i h) volume (T/2) T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hw i h hh).1.integrableOn_Icc
    have hi' (i : ℤ) : IntervalIntegrable (fun u => ∑ h ∈ shiftedDivisorShifts T δ i,
        singleGaussDyadicError T u i h) volume (T/2) T := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (continuousOn_finsetSum _ (fun h hh => (hw i h hh).1)).integrableOn_Icc
    have hiE : IntervalIntegrable (dbErrors T δ) volume (T/2) T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hc.integrableOn_Icc
    rw [intervalIntegral.integral_const_mul,show (∫ u in (T/2)..T, (dbErrors T δ u).re) =
      (∫ u in (T/2)..T, dbErrors T δ u).re from Complex.reCLM.intervalIntegral_comp_comm hiE]
    simp only [dbErrors,intervalIntegral.integral_finsetSum (fun i _ => hi' i),
      intervalIntegral.integral_finsetSum (fun h hh => hi _ h hh),SingleGaussWeilBlocks.total,
      dbWindowError,← Finset.mul_sum,Complex.mul_re]
    simp; ring

private lemma dbCenterModel_cont {T : ℝ} (hT : 32 ≤ T) (δ : ℝ) :
    ContinuousOn (singleGaussModel T δ) (Icc (T/2) T) := by
  have hab : T/8 ≤ 3*T := by linarith
  apply ContinuousOn.mul continuousOn_const
  apply Complex.continuous_re.comp_continuousOn
  apply continuousOn_finsetSum
  intro p _
  by_cases hz : p.1=0 ∨ p.2=0
  · simp only [singleGaussModelIntegral,hz,↓reduceIte]; exact continuousOn_const
  · simp only [singleGaussModelIntegral,hz,↓reduceIte]
    apply dyadicWindow_center_cont hab
    have hc := (continuousOn_offDiagTerm0 p.1 p.2).mono
      (show Icc (T/8) (3*T) ⊆ Ici 2 from fun t ht => by change 2 ≤ t; linarith only [hT,ht.1])
    simpa only [hz,↓reduceIte] using hc

private lemma dbSum_cont {T : ℝ} (hT : 0 < T) (α : ℝ) :
    ContinuousOn (dyadicEstermannSum α T) (Icc (T/8) (3*T)) :=
  continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
    (continuousOn_finsetSum _ fun h _ => continuousOn_offDiagMainTerm _ _ _ h (by positivity)))

private lemma dbMean_cont {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hc : ContinuousOn f (Icc (T/8) (3*T))) :
    ContinuousOn (fun u => dbMean T u f) (Icc (T/2) T) := by
  have he := dyadicWindow_center_cont (A := T/2) (B := T) (G := T^(7/8:ℝ))
    (by linarith : T/8 ≤ 3*T) (Complex.continuous_ofReal.comp_continuousOn hc)
  have hr := Complex.continuous_re.comp_continuousOn he
  simpa only [Function.comp_def,← Complex.ofReal_mul,intervalIntegral.integral_ofReal,Complex.ofReal_re,dbMean] using hr

private lemma dbMainWindow_extended {α : ℝ} (ha : 1/8 ≤ α) (ha' : α ≤ 5/24) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T : ℝ}, 32 ≤ T →
      |singleGaussWindowIntegral T (dyadicEstermannSum α T) -
        dbNorm T*∫ u in (T/2)..T, dbMean T u (dyadicEstermannSum α T)| ≤ B*T^(-4:ℝ) := by
  obtain ⟨C,hC,hmain⟩ := estermannMain_pointwise_asymp ha ha' (ε := 1/8) (by norm_num)
  obtain ⟨K,hK,hpoly⟩ := dbQuadraticGrowth (mainPolyCoeff2 estermannC2)
    (mainPolyCoeff1 estermannC2 estermannC1) (mainPolyCoeff0 estermannC2 estermannC1 estermannC0)
    (η := 1) zero_lt_one
  obtain ⟨B,hB,hwin⟩ := singleGauss_window_extended 1 (B := C+K) (by positivity)
  refine ⟨B,hB,?_⟩
  intro T hT
  apply hwin (by linarith only [hT]) (dbSum_cont (by linarith only [hT]) α)
  intro t ht
  have hm := hmain T (by linarith only [hT]) t ht
  change |dyadicEstermannSum α T t-dyadicEstermannPoly t| ≤ _ at hm
  have hp : |dyadicEstermannPoly t| ≤ K*T^((1:ℝ)) := hpoly hT ht
  norm_num at hm hp ⊢
  have h := abs_sub_abs_le_abs_sub (dyadicEstermannSum α T t) (dyadicEstermannPoly t)
  nlinarith only [h,hm,hp,mul_le_mul_of_nonneg_left (by linarith only [hT] : 1≤T) hC.le]

/-- The Gaussian-window off-diagonal polynomial with the same per-shift input as the
single-center theorem. Its coefficients are independent of the exponent loss. -/
theorem shifted_divisor_gauss_window_of_perShiftWeil (H : HasPerShiftOscWeil) :
    ∃ b2 b1 b0 : ℝ,
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ T : ℝ, 4 ≤ T →
            let G := T ^ ((7 : ℝ) / 8)
            |(∫ t in (T / 4)..(2 * T), gaussWinMain (T / 2) T G t * offDiagSum t) -
              (∫ t in (T / 4)..(2 * T), gaussWinMain (T / 2) T G t *
                (b2 * (Real.log t) ^ 2 + b1 * Real.log t + b0))| ≤
              C * T ^ (((7 : ℝ) / 8) + ε) := by
  refine ⟨mainPolyCoeff2 estermannC2,mainPolyCoeff1 estermannC2 estermannC1,
    mainPolyCoeff0 estermannC2 estermannC1 estermannC0,?_⟩
  intro ε hε
  let δ := min (ε/8) (1/40)
  let α := 1/8+2*δ
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1/40 := min_le_right ..
  have hdε : 8*δ ≤ ε := by linarith only [min_le_left (ε/8) (1/40)]
  have ha : 1/8 ≤ α := by dsimp [α]; linarith only [hd]
  have ha' : α ≤ 5/24 := by dsimp [α]; linarith only [hd']
  obtain ⟨C,L,hC,hL,hb⟩ := dbWindow_blocks H hd hd'
  obtain ⟨A,hA,hmodel⟩ := dbModel_comparison hd hd'
  obtain ⟨B,hB,hmain⟩ := estermannMain_singleGaussWindow_bound ha ha' hε
  obtain ⟨D,hD,hext⟩ := dbMainWindow_extended ha ha'
  have hp : ContinuousOn dyadicEstermannPoly (Icc 1 64) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht.1
    unfold dyadicEstermannPoly
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  refine singleGauss_window_of_weil hd (by linarith only [hd']) hdε hC.le hL.le
    (B := A/Real.sqrt Real.pi+B+D) (by positivity) dyadicEstermannPoly hp ?_
  intro T hT
  obtain ⟨b,hval,herr⟩ := hb hT
  refine ⟨b,?_⟩
  let U := T^((7/8:ℝ)+ε)
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hT0 := zero_lt_one.trans_le hT1
  have hn : 0 ≤ dbNorm T := by dsimp [dbNorm]; positivity
  have hab : T/2 ≤ T := by linarith
  have hi {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (T/2) T)) : IntervalIntegrable f volume (T/2) T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf.integrableOn_Icc
  let f := singleGaussModel T (8*δ)
  let e (u : ℝ) := 4*(dbErrors T δ u).re
  let m (u : ℝ) := dbMean T u (dyadicEstermannSum α T)
  have hf : IntervalIntegrable f volume (T/2) T := hi (dbCenterModel_cont hT _)
  have he : IntervalIntegrable e volume (T/2) T := hi herr
  have hm : IntervalIntegrable m volume (T/2) T := hi (dbMean_cont hT0 (dbSum_cont hT0 α))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := A)
    (f := fun u => f u-e u-m u) (fun u (hu : u ∈ uIoc (T/2) T) => by
      rw [uIoc_of_le hab] at hu
      exact (Real.norm_eq_abs _).le.trans (hmodel hT (by linarith only [hT,hu.1]) (by linarith only [hT,hu.2])))
  rw [intervalIntegral.integral_sub (hf.sub he) hm,intervalIntegral.integral_sub hf he,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at h
  have h' := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
    (show T-T/2 ≤ T by linarith only [hT]) hA.le)) hn
  rw [← abs_of_nonneg hn,← abs_mul,mul_sub,mul_sub] at h'
  have hid : dbNorm T*(A*T) = A/Real.sqrt Real.pi*T^(1/8:ℝ) := by
    have ht : T/T^(7/8:ℝ)=T^(1/8:ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one T]
      rw [← Real.rpow_sub hT0]; congr 1; norm_num
    rw [← ht]; dsimp [dbNorm]; ring
  rw [abs_of_nonneg hn,hid] at h'
  have hc' := h'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith only [hε] : 1/8 ≤ 7/8+ε)) (by positivity))
  have hx := (hext hT).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith only [hε] : -4 ≤ 7/8+ε)) hD.le)
  have hpol := hmain T (by linarith only [hT])
  change |singleGaussWindowIntegral T (dyadicEstermannSum α T)-dbNorm T*∫ u in (T/2)..T, m u| ≤ D*U at hx
  change |singleGaussWindowIntegral T (dyadicEstermannSum α T)-singleGaussWindowIntegral T dyadicEstermannPoly| ≤ B*U at hpol
  rw [hval]
  change |dbNorm T*(∫ u in (T/2)..T, f u)-singleGaussWindowIntegral T dyadicEstermannPoly -
    dbNorm T*(∫ u in (T/2)..T, e u)| ≤ (A/Real.sqrt Real.pi+B+D)*U
  change |dbNorm T*(∫ u in (T/2)..T, f u)-dbNorm T*(∫ u in (T/2)..T, e u)-
    dbNorm T*(∫ u in (T/2)..T, m u)| ≤ A/Real.sqrt Real.pi*U at hc'
  rw [abs_le] at hc' hx hpol ⊢
  constructor <;> linarith only [hc'.1,hc'.2,hx.1,hx.2,hpol.1,hpol.2]

end

end HeathBrown1979
