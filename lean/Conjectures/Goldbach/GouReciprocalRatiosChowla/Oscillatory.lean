import Mathlib
import Conjectures.Goldbach.GouReciprocalRatiosChowla.MellinShift

open Complex Real Set Filter Topology MeasureTheory
open scoped BigOperators Classical

namespace GouChowla

noncomputable section

/-! ### Part 1: Iterated boxcar smooth bump weight `smoothBump` -/

/-- One-step boxcar average `(A_ρ f)(u) = (1 / (2 ρ)) ∫_{u - ρ}^{u + ρ} f(v) dv`. -/
def boxcarAvg (ρ : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 / (2 * ρ)) * ∫ v in (u - ρ)..(u + ρ), f v

/-- `r`-fold boxcar smoothing of the indicator `1_{[a, b]}`. -/
def smoothBump : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0, _, a, b, u => if a ≤ u ∧ u ≤ b then 1 else 0
  | r + 1, ρ, a, b, u => boxcarAvg ρ (smoothBump r ρ a b) u

lemma smoothBump_zero_intervalIntegrable (ρ a b c d : ℝ) :
    IntervalIntegrable (smoothBump 0 ρ a b) volume c d := by
  have heq : smoothBump 0 ρ a b = Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) := by
    funext u; simp only [smoothBump, Set.indicator, Set.mem_Icc]
  rw [heq]
  exact ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
    measurableSet_Icc).intervalIntegrable

lemma boxcarAvg_continuous {ρ : ℝ} {f : ℝ → ℝ}
    (hf : ∀ c d : ℝ, IntervalIntegrable f volume c d) :
    Continuous (boxcarAvg ρ f) := by
  have heq : boxcarAvg ρ f =
      fun u : ℝ => (1 / (2 * ρ)) * ((∫ v in (0 : ℝ)..(u + ρ), f v) - ∫ v in (0 : ℝ)..(u - ρ), f v) := by
    funext u
    unfold boxcarAvg
    congr 1
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf 0 (u - ρ)) (hf (u - ρ) (u + ρ))
    linarith
  rw [heq]
  have hprim : Continuous (fun w : ℝ => ∫ v in (0 : ℝ)..w, f v) :=
    intervalIntegral.continuous_primitive (fun c d => hf c d) 0
  exact continuous_const.mul
    ((hprim.comp (continuous_id.add continuous_const)).sub
      (hprim.comp (continuous_id.sub continuous_const)))

lemma boxcarAvg_hasDerivAt {ρ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) :
    HasDerivAt (boxcarAvg ρ f) ((1 / (2 * ρ)) * (f (u + ρ) - f (u - ρ))) u := by
  unfold boxcarAvg
  have heq : (fun w : ℝ => ∫ v in (w - ρ)..(w + ρ), f v) =
      fun w : ℝ => (∫ v in (0 : ℝ)..(w + ρ), f v) - ∫ v in (0 : ℝ)..(w - ρ), f v := by
    funext w
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable 0 (w - ρ)) (hf.intervalIntegrable (w - ρ) (w + ρ))
    linarith
  have hd_prim : ∀ t : ℝ, HasDerivAt (fun w : ℝ => ∫ v in (0 : ℝ)..w, f v) (f t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have h1 : HasDerivAt (fun w : ℝ => ∫ v in (0 : ℝ)..(w + ρ), f v) (f (u + ρ)) u := by
    have h := (hd_prim (u + ρ)).comp u ((hasDerivAt_id u).add_const ρ)
    rw [mul_one] at h
    exact h
  have h2 : HasDerivAt (fun w : ℝ => ∫ v in (0 : ℝ)..(w - ρ), f v) (f (u - ρ)) u := by
    have h := (hd_prim (u - ρ)).comp u ((hasDerivAt_id u).sub_const ρ)
    rw [mul_one] at h
    exact h
  have hsub : HasDerivAt (fun w : ℝ => ∫ v in (w - ρ)..(w + ρ), f v) (f (u + ρ) - f (u - ρ)) u := by
    rw [heq]; exact h1.sub h2
  exact hsub.const_mul (1 / (2 * ρ))

lemma smoothBump_intervalIntegrable (r : ℕ) {ρ : ℝ} (a b c d : ℝ) :
    IntervalIntegrable (smoothBump r ρ a b) volume c d := by
  cases r with
  | zero => exact smoothBump_zero_intervalIntegrable ρ a b c d
  | succ k =>
    have hcont : Continuous (smoothBump (k + 1) ρ a b) :=
      boxcarAvg_continuous fun c' d' => smoothBump_intervalIntegrable k a b c' d'
    exact hcont.intervalIntegrable c d

lemma smoothBump_continuous (r : ℕ) (ρ a b : ℝ) :
    Continuous (smoothBump (r + 1) ρ a b) :=
  boxcarAvg_continuous fun c d => smoothBump_intervalIntegrable r a b c d

lemma smoothBump_bounds (r : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (a b u : ℝ) :
    0 ≤ smoothBump r ρ a b u ∧ smoothBump r ρ a b u ≤ 1 := by
  induction r generalizing u with
  | zero =>
    unfold smoothBump
    split_ifs <;> constructor <;> norm_num
  | succ k ih =>
    change 0 ≤ boxcarAvg ρ (smoothBump k ρ a b) u ∧ boxcarAvg ρ (smoothBump k ρ a b) u ≤ 1
    unfold boxcarAvg
    have hle : u - ρ ≤ u + ρ := by linarith
    have hint := smoothBump_intervalIntegrable k (ρ := ρ) a b (u - ρ) (u + ρ)
    constructor
    · refine mul_nonneg (by positivity) ?_
      exact intervalIntegral.integral_nonneg hle fun v _ => (ih v).1
    · have hmono : ∫ v in (u - ρ)..(u + ρ), smoothBump k ρ a b v ≤
          ∫ _v in (u - ρ)..(u + ρ), (1 : ℝ) :=
        intervalIntegral.integral_mono_on hle hint intervalIntegrable_const fun v _ => (ih v).2
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
      have hlen : (u + ρ) - (u - ρ) = 2 * ρ := by ring
      rw [hlen] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1 / (2 * ρ))
      have h1 : (1 / (2 * ρ)) * (2 * ρ) = 1 := by field_simp [hρ.ne']
      linarith

lemma smoothBump_eq_zero_of_lt (r : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {a b u : ℝ}
    (hu : u < a - (r : ℝ) * ρ) : smoothBump r ρ a b u = 0 := by
  induction r generalizing u with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hu
    unfold smoothBump
    have : ¬ (a ≤ u ∧ u ≤ b) := fun h => by linarith [h.1]
    simp only [this, ↓reduceIte]
  | succ k ih =>
    change (1 / (2 * ρ)) * ∫ v in (u - ρ)..(u + ρ), smoothBump k ρ a b v = 0
    have hzero : ∫ v in (u - ρ)..(u + ρ), smoothBump k ρ a b v = ∫ _v in (u - ρ)..(u + ρ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le (by linarith : u - ρ ≤ u + ρ)] at hv
      refine ih ?_
      push_cast at hu
      linarith [hv.2]
    rw [hzero, intervalIntegral.integral_zero, mul_zero]

lemma smoothBump_eq_zero_of_gt (r : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {a b u : ℝ}
    (hu : b + (r : ℝ) * ρ < u) : smoothBump r ρ a b u = 0 := by
  induction r generalizing u with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hu
    unfold smoothBump
    have : ¬ (a ≤ u ∧ u ≤ b) := fun h => by linarith [h.2]
    simp only [this, ↓reduceIte]
  | succ k ih =>
    change (1 / (2 * ρ)) * ∫ v in (u - ρ)..(u + ρ), smoothBump k ρ a b v = 0
    have hzero : ∫ v in (u - ρ)..(u + ρ), smoothBump k ρ a b v = ∫ _v in (u - ρ)..(u + ρ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le (by linarith : u - ρ ≤ u + ρ)] at hv
      refine ih ?_
      push_cast at hu
      linarith [hv.1]
    rw [hzero, intervalIntegral.integral_zero, mul_zero]

lemma smoothBump_eq_one (r : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {a b u : ℝ}
    (hu1 : a + (r : ℝ) * ρ ≤ u) (hu2 : u ≤ b - (r : ℝ) * ρ) :
    smoothBump r ρ a b u = 1 := by
  induction r generalizing u with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero] at hu1 hu2
    unfold smoothBump
    simp [hu1, hu2]
  | succ k ih =>
    change (1 / (2 * ρ)) * ∫ v in (u - ρ)..(u + ρ), smoothBump k ρ a b v = 1
    have hone : ∫ v in (u - ρ)..(u + ρ), smoothBump k ρ a b v = ∫ _v in (u - ρ)..(u + ρ), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le (by linarith : u - ρ ≤ u + ρ)] at hv
      push_cast at hu1 hu2
      exact ih (by linarith [hv.1]) (by linarith [hv.2])
    rw [hone, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hlen : (u + ρ) - (u - ρ) = 2 * ρ := by ring
    rw [hlen]
    field_simp [hρ.ne']

lemma smoothBump_deriv_eq (r : ℕ) (ρ a b : ℝ) :
    deriv (smoothBump (r + 2) ρ a b) =
      fun u : ℝ => (1 / (2 * ρ)) * (smoothBump (r + 1) ρ a b (u + ρ) - smoothBump (r + 1) ρ a b (u - ρ)) := by
  funext u
  exact (boxcarAvg_hasDerivAt (smoothBump_continuous r ρ a b) u).deriv

lemma smoothBump_contDiff (r : ℕ) (ρ a b : ℝ) :
    ContDiff ℝ (r : WithTop ℕ∞) (smoothBump (r + 1) ρ a b) := by
  induction r with
  | zero =>
    simpa [contDiff_zero] using smoothBump_continuous 0 ρ a b
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast]
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun u => (boxcarAvg_hasDerivAt (smoothBump_continuous k ρ a b) u).differentiableAt,
      by simp, ?_⟩
    rw [smoothBump_deriv_eq k ρ a b]
    have h1 : ContDiff ℝ (k : WithTop ℕ∞) (fun u : ℝ => smoothBump (k + 1) ρ a b (u + ρ)) :=
      ih.comp (contDiff_id.add contDiff_const)
    have h2 : ContDiff ℝ (k : WithTop ℕ∞) (fun u : ℝ => smoothBump (k + 1) ρ a b (u - ρ)) :=
      ih.comp (contDiff_id.sub contDiff_const)
    exact contDiff_const.mul (h1.sub h2)

lemma smoothBump_iteratedDeriv_bound (r : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (a b : ℝ) :
    ∀ j : ℕ, j ≤ r → ∀ u : ℝ,
      |iteratedDeriv j (smoothBump (r + 1) ρ a b) u| ≤ (1 / ρ) ^ j := by
  induction r with
  | zero =>
    intro j hj u
    have hj0 : j = 0 := by omega
    subst hj0
    rw [iteratedDeriv_zero, pow_zero]
    have hb := smoothBump_bounds 1 hρ a b u
    rw [abs_of_nonneg hb.1]
    exact hb.2
  | succ k ih =>
    intro j hj u
    cases j with
    | zero =>
      rw [iteratedDeriv_zero, pow_zero]
      have hb := smoothBump_bounds (k + 2) hρ a b u
      rw [abs_of_nonneg hb.1]
      exact hb.2
    | succ j' =>
      have hj' : j' ≤ k := by omega
      rw [iteratedDeriv_succ', smoothBump_deriv_eq k ρ a b]
      have hcd : ContDiff ℝ (j' : WithTop ℕ∞) (smoothBump (k + 1) ρ a b) :=
        (smoothBump_contDiff k ρ a b).of_le (by exact_mod_cast hj')
      have hcd1 : ContDiffAt ℝ (j' : WithTop ℕ∞) (fun w : ℝ => smoothBump (k + 1) ρ a b (w + ρ)) u :=
        (hcd.comp (contDiff_id.add contDiff_const)).contDiffAt
      have hcd2 : ContDiffAt ℝ (j' : WithTop ℕ∞) (fun w : ℝ => smoothBump (k + 1) ρ a b (w - ρ)) u :=
        (hcd.comp (contDiff_id.sub contDiff_const)).contDiffAt
      rw [iteratedDeriv_const_mul (1 / (2 * ρ)) (hcd1.sub hcd2)]
      have hsub_eq : iteratedDeriv j' (fun w : ℝ =>
            smoothBump (k + 1) ρ a b (w + ρ) - smoothBump (k + 1) ρ a b (w - ρ)) u =
          iteratedDeriv j' (fun w : ℝ => smoothBump (k + 1) ρ a b (w + ρ)) u -
          iteratedDeriv j' (fun w : ℝ => smoothBump (k + 1) ρ a b (w - ρ)) u :=
        iteratedDeriv_sub hcd1 hcd2
      rw [hsub_eq]
      have hshift1 : iteratedDeriv j' (fun w : ℝ => smoothBump (k + 1) ρ a b (w + ρ)) u =
          iteratedDeriv j' (smoothBump (k + 1) ρ a b) (u + ρ) :=
        congrFun (iteratedDeriv_comp_add_const j' (smoothBump (k + 1) ρ a b) ρ) u
      have hshift2 : iteratedDeriv j' (fun w : ℝ => smoothBump (k + 1) ρ a b (w - ρ)) u =
          iteratedDeriv j' (smoothBump (k + 1) ρ a b) (u - ρ) := by
        have h := congrFun (iteratedDeriv_comp_add_const j' (smoothBump (k + 1) ρ a b) (-ρ)) u
        simpa [sub_eq_add_neg] using h
      rw [hshift1, hshift2, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * ρ))]
      have hb1 := ih j' hj' (u + ρ)
      have hb2 := ih j' hj' (u - ρ)
      have htri : |iteratedDeriv j' (smoothBump (k + 1) ρ a b) (u + ρ) -
          iteratedDeriv j' (smoothBump (k + 1) ρ a b) (u - ρ)| ≤ 2 * (1 / ρ) ^ j' := by
        have h := abs_sub (iteratedDeriv j' (smoothBump (k + 1) ρ a b) (u + ρ))
          (iteratedDeriv j' (smoothBump (k + 1) ρ a b) (u - ρ))
        linarith
      calc
        (1 / (2 * ρ)) * |iteratedDeriv j' (smoothBump (k + 1) ρ a b) (u + ρ) -
            iteratedDeriv j' (smoothBump (k + 1) ρ a b) (u - ρ)|
          ≤ (1 / (2 * ρ)) * (2 * (1 / ρ) ^ j') :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (1 / ρ) ^ (j' + 1) := by
            rw [pow_succ]; field_simp [hρ.ne']

/-! ### Part 2: `C^r` derivative bounds on logistic and shifted power factors -/

/-- Logistic factor `α e^{-u} / (1 + α e^{-u})`. -/
def logistic (α u : ℝ) : ℝ :=
  α * Real.exp (-u) / (1 + α * Real.exp (-u))

/-- Shifted power `(1 + α e^{-u}) ^ s` written via `Complex.exp`. -/
def shiftPow (α : ℝ) (s : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (s * (Real.log (1 + α * Real.exp (-u)) : ℂ))

lemma logistic_pos {α : ℝ} (hα : 0 < α) (u : ℝ) : 0 < logistic α u := by
  unfold logistic; positivity

lemma logistic_le_one {α : ℝ} (hα : 0 < α) (u : ℝ) : logistic α u ≤ 1 := by
  unfold logistic
  rw [div_le_one (by positivity)]
  linarith

lemma logistic_le_mul_exp {α : ℝ} (hα : 0 < α) (u : ℝ) :
    logistic α u ≤ α * Real.exp (-u) := by
  unfold logistic
  refine div_le_self (by positivity) ?_
  have : 0 ≤ α * Real.exp (-u) := by positivity
  linarith

lemma logistic_contDiff {α : ℝ} (hα : 0 < α) : ContDiff ℝ (⊤ : WithTop ℕ∞) (logistic α) := by
  unfold logistic
  have hnum : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun u : ℝ => α * Real.exp (-u)) :=
    contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)
  have hden : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun u : ℝ => 1 + α * Real.exp (-u)) :=
    contDiff_const.add hnum
  exact hnum.div hden fun u => by positivity

lemma logistic_hasDerivAt {α : ℝ} (hα : 0 < α) (u : ℝ) :
    HasDerivAt (logistic α) (-logistic α u + logistic α u * logistic α u) u := by
  unfold logistic
  have h1 : HasDerivAt (fun w : ℝ => α * Real.exp (-w)) (-(α * Real.exp (-u))) u := by
    have he := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    simpa [mul_neg, neg_mul] using he.const_mul α
  have h2 : HasDerivAt (fun w : ℝ => 1 + α * Real.exp (-w)) (-(α * Real.exp (-u))) u :=
    h1.const_add 1
  have hden : 1 + α * Real.exp (-u) ≠ 0 := by positivity
  have hd := h1.div h2 hden
  convert hd using 1
  field_simp [hden]
  ring

/-- Closed-form bound constant `2^n * n!` dominating `iteratedDeriv n` of both `logistic` and `shiftPow`. -/
def facBound (n : ℕ) : ℝ := (2 : ℝ) ^ n * (n.factorial : ℝ)

lemma facBound_pos (n : ℕ) : 0 < facBound n := by
  unfold facBound; positivity

lemma sum_choose_facBound (K : ℕ) :
    ∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ) * facBound i * facBound (K - i) =
      ((K + 1 : ℕ) : ℝ) * (2 : ℝ) ^ K * (K.factorial : ℝ) := by
  have hterm : ∀ i ∈ Finset.range (K + 1),
      (K.choose i : ℝ) * facBound i * facBound (K - i) = (2 : ℝ) ^ K * (K.factorial : ℝ) := by
    intro i hi
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    unfold facBound
    have hfac : (K.choose i : ℝ) * (i.factorial : ℝ) * ((K - i).factorial : ℝ) = (K.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hiK
    have hpow : (2 : ℝ) ^ i * (2 : ℝ) ^ (K - i) = (2 : ℝ) ^ K := by
      rw [← pow_add, Nat.add_sub_of_le hiK]
    calc
      (K.choose i : ℝ) * ((2 : ℝ) ^ i * (i.factorial : ℝ)) * ((2 : ℝ) ^ (K - i) * ((K - i).factorial : ℝ))
        = ((2 : ℝ) ^ i * (2 : ℝ) ^ (K - i)) * ((K.choose i : ℝ) * (i.factorial : ℝ) * ((K - i).factorial : ℝ)) := by
          ring
      _ = (2 : ℝ) ^ K * (K.factorial : ℝ) := by rw [hpow, hfac]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

lemma iteratedDeriv_ofReal (n : ℕ) (f : ℝ → ℝ) (u : ℝ) :
    iteratedDeriv n (fun w : ℝ => (f w : ℂ)) u = ((iteratedDeriv n f u : ℝ) : ℂ) := by
  induction n generalizing u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun w : ℝ => (f w : ℂ)) =
        fun w : ℝ => ((iteratedDeriv k f w : ℝ) : ℂ) := funext ih
    rw [heq]
    set g : ℝ → ℝ := iteratedDeriv k f
    by_cases hd : DifferentiableAt ℝ g u
    · have h1 : HasDerivAt (fun w : ℝ => (g w : ℂ)) ((deriv g u : ℝ) : ℂ) u :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hd.hasDerivAt
      exact h1.deriv
    · have hnd : ¬ DifferentiableAt ℝ (fun w : ℝ => (g w : ℂ)) u := by
        intro hc
        apply hd
        have h := Complex.reCLM.differentiableAt.comp u hc
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp)
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd,
        Complex.ofReal_zero]

lemma iteratedDeriv_logistic_bound {α : ℝ} (hα : 0 < α) (N : ℕ) :
    ∀ n ≤ N, ∀ u : ℝ, |iteratedDeriv n (logistic α) u| ≤ facBound n * logistic α u := by
  induction N with
  | zero =>
    intro n hn u
    have : n = 0 := by omega
    subst this
    rw [iteratedDeriv_zero]
    unfold facBound
    simp [abs_of_pos (logistic_pos hα u)]
  | succ K ih =>
    intro n hn u
    by_cases h : n ≤ K
    · exact ih n h u
    · have heq : n = K + 1 := by omega
      subst heq
      rw [iteratedDeriv_succ']
      have hder : deriv (logistic α) = -logistic α + logistic α * logistic α := by
        funext w; exact (logistic_hasDerivAt hα w).deriv
      rw [hder]
      have hcd : ContDiff ℝ (K : WithTop ℕ∞) (logistic α) := (logistic_contDiff hα).of_le le_top
      have hadd : iteratedDeriv K (-logistic α + logistic α * logistic α) u =
          iteratedDeriv K (-logistic α) u + iteratedDeriv K (logistic α * logistic α) u :=
        iteratedDeriv_add (hcd.neg.contDiffAt) ((hcd.mul hcd).contDiffAt)
      rw [hadd, iteratedDeriv_neg, iteratedDeriv_mul hcd.contDiffAt hcd.contDiffAt]
      have h1 : |-iteratedDeriv K (logistic α) u| ≤ facBound K * logistic α u := by
        rw [abs_neg]; exact ih K le_rfl u
      have h2 : |∑ i ∈ Finset.range (K + 1),
          (K.choose i : ℝ) * iteratedDeriv i (logistic α) u * iteratedDeriv (K - i) (logistic α) u| ≤
          (∑ i ∈ Finset.range (K + 1),
            (K.choose i : ℝ) * facBound i * facBound (K - i)) * logistic α u := by
        calc
          |∑ i ∈ Finset.range (K + 1),
              (K.choose i : ℝ) * iteratedDeriv i (logistic α) u * iteratedDeriv (K - i) (logistic α) u|
            ≤ ∑ i ∈ Finset.range (K + 1),
                |(K.choose i : ℝ) * iteratedDeriv i (logistic α) u * iteratedDeriv (K - i) (logistic α) u| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range (K + 1),
                ((K.choose i : ℝ) * facBound i * facBound (K - i)) * logistic α u := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              have ha := ih i hiK u
              have hb := ih (K - i) (by omega) u
              have hlg_pos := logistic_pos hα u
              have hlg_le1 := logistic_le_one hα u
              have hsq : logistic α u * logistic α u ≤ logistic α u := by nlinarith
              calc
                (K.choose i : ℝ) * |iteratedDeriv i (logistic α) u| * |iteratedDeriv (K - i) (logistic α) u|
                  ≤ (K.choose i : ℝ) * (facBound i * logistic α u) * (facBound (K - i) * logistic α u) := by
                    have hbi := facBound_pos i
                    refine mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) hb
                      (abs_nonneg _) (by positivity)
                _ = ((K.choose i : ℝ) * facBound i * facBound (K - i)) *
                      (logistic α u * logistic α u) := by ring
                _ ≤ ((K.choose i : ℝ) * facBound i * facBound (K - i)) * logistic α u := by
                    have hbi := facBound_pos i
                    have hbk := facBound_pos (K - i)
                    exact mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (∑ i ∈ Finset.range (K + 1),
                (K.choose i : ℝ) * facBound i * facBound (K - i)) * logistic α u := by
              rw [Finset.sum_mul]
      have htri := abs_add_le (-iteratedDeriv K (logistic α) u)
        (∑ i ∈ Finset.range (K + 1),
          (K.choose i : ℝ) * iteratedDeriv i (logistic α) u * iteratedDeriv (K - i) (logistic α) u)
      have hrec : facBound K + ∑ i ∈ Finset.range (K + 1),
          (K.choose i : ℝ) * facBound i * facBound (K - i) ≤ facBound (K + 1) := by
        rw [sum_choose_facBound K]
        unfold facBound
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        have hpos : 0 ≤ (2 : ℝ) ^ K * (K.factorial : ℝ) := by positivity
        nlinarith
      have hlg_nn : 0 ≤ logistic α u := (logistic_pos hα u).le
      calc
        |-iteratedDeriv K (logistic α) u +
            ∑ i ∈ Finset.range (K + 1),
              (K.choose i : ℝ) * iteratedDeriv i (logistic α) u * iteratedDeriv (K - i) (logistic α) u|
          ≤ facBound K * logistic α u +
              (∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ) * facBound i * facBound (K - i)) * logistic α u := by
            linarith
        _ = (facBound K + ∑ i ∈ Finset.range (K + 1),
              (K.choose i : ℝ) * facBound i * facBound (K - i)) * logistic α u := by ring
        _ ≤ facBound (K + 1) * logistic α u := mul_le_mul_of_nonneg_right hrec hlg_nn

lemma shiftPow_contDiff {α : ℝ} (hα : 0 < α) (s : ℂ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (shiftPow α s) := by
  unfold shiftPow
  have h1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun u : ℝ => 1 + α * Real.exp (-u)) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg))
  have hlog : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun u : ℝ => Real.log (1 + α * Real.exp (-u))) :=
    h1.log fun u => by positivity
  exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hlog))

lemma shiftPow_hasDerivAt {α : ℝ} (hα : 0 < α) (s : ℂ) (u : ℝ) :
    HasDerivAt (shiftPow α s) ((-s * (logistic α u : ℂ)) * shiftPow α s u) u := by
  unfold shiftPow
  have h1 : HasDerivAt (fun w : ℝ => 1 + α * Real.exp (-w)) (-(α * Real.exp (-u))) u := by
    have he := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    simpa [mul_neg, neg_mul] using (he.const_mul α).const_add 1
  have hlog : HasDerivAt (fun w : ℝ => Real.log (1 + α * Real.exp (-w))) (-logistic α u) u := by
    have h := h1.log (by positivity : 1 + α * Real.exp (-u) ≠ 0)
    convert h using 1
    unfold logistic; ring
  have hcoe : HasDerivAt (fun w : ℝ => (Real.log (1 + α * Real.exp (-w)) : ℂ))
      ((-logistic α u : ℝ) : ℂ) u :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hlog
  have hmul : HasDerivAt (fun w : ℝ => s * (Real.log (1 + α * Real.exp (-w)) : ℂ))
      (-s * (logistic α u : ℂ)) u := by
    have h := hcoe.const_mul s
    convert h using 1
    push_cast; ring
  have hexp := hmul.cexp
  simpa [mul_comm] using hexp

lemma iteratedDeriv_shiftPow_bound {α M : ℝ} {s : ℂ}
    (hα : 0 < α) (hM1 : 1 ≤ M) (hsM : ‖s‖ * (α * Real.exp 1) ≤ M) (N : ℕ) :
    ∀ n ≤ N, ∀ u : ℝ, -1 ≤ u →
      ‖iteratedDeriv n (shiftPow α s) u‖ ≤ facBound n * M ^ n * ‖shiftPow α s u‖ := by
  induction N with
  | zero =>
    intro n hn u _
    have : n = 0 := by omega
    subst this
    rw [iteratedDeriv_zero, pow_zero]
    unfold facBound
    simp
  | succ K ih =>
    intro n hn u hu
    by_cases h : n ≤ K
    · exact ih n h u hu
    · have heq : n = K + 1 := by omega
      subst heq
      rw [iteratedDeriv_succ']
      have hder : deriv (shiftPow α s) =
          (fun w : ℝ => -s * (logistic α w : ℂ)) * shiftPow α s := by
        funext w; exact (shiftPow_hasDerivAt hα s w).deriv
      rw [hder]
      have hcd1 : ContDiff ℝ (K : WithTop ℕ∞) (fun w : ℝ => -s * (logistic α w : ℂ)) :=
        contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (logistic_contDiff hα)).of_le le_top)
      have hcd2 : ContDiff ℝ (K : WithTop ℕ∞) (shiftPow α s) :=
        (shiftPow_contDiff hα s).of_le le_top
      rw [iteratedDeriv_mul hcd1.contDiffAt hcd2.contDiffAt]
      have hcoe_deriv : ∀ i : ℕ,
          iteratedDeriv i (fun w : ℝ => -s * (logistic α w : ℂ)) u =
          -s * ((iteratedDeriv i (logistic α) u : ℝ) : ℂ) := by
        intro i
        have hcdl : ContDiffAt ℝ (i : WithTop ℕ∞) (fun w : ℝ => (logistic α w : ℂ)) u :=
          (Complex.ofRealCLM.contDiff.comp (logistic_contDiff hα)).of_le le_top |>.contDiffAt
        rw [iteratedDeriv_const_mul (-s) hcdl, iteratedDeriv_ofReal]
      have hrec : ∑ i ∈ Finset.range (K + 1),
          (K.choose i : ℝ) * facBound i * facBound (K - i) ≤ facBound (K + 1) := by
        rw [sum_choose_facBound K]
        unfold facBound
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        have hpos : 0 ≤ ((K : ℝ) + 1) * (2 : ℝ) ^ K * (K.factorial : ℝ) := by positivity
        nlinarith
      calc
        ‖∑ i ∈ Finset.range (K + 1),
            (K.choose i : ℂ) * iteratedDeriv i (fun w : ℝ => -s * (logistic α w : ℂ)) u *
              iteratedDeriv (K - i) (shiftPow α s) u‖
          ≤ ∑ i ∈ Finset.range (K + 1),
              ‖(K.choose i : ℂ) * iteratedDeriv i (fun w : ℝ => -s * (logistic α w : ℂ)) u *
                iteratedDeriv (K - i) (shiftPow α s) u‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (K + 1),
              ((K.choose i : ℝ) * facBound i * facBound (K - i)) *
                M ^ (K + 1) * ‖shiftPow α s u‖ := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [hcoe_deriv i, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_natCast,
              Complex.norm_real, Real.norm_eq_abs]
            have hlg_bd := iteratedDeriv_logistic_bound hα K i hiK u
            have hlg_e : logistic α u ≤ α * Real.exp 1 :=
              (logistic_le_mul_exp hα u).trans
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hα.le)
            have h1 : ‖s‖ * |iteratedDeriv i (logistic α) u| ≤ facBound i * M := by
              have hbi := facBound_pos i
              calc
                ‖s‖ * |iteratedDeriv i (logistic α) u|
                  ≤ ‖s‖ * (facBound i * logistic α u) :=
                    mul_le_mul_of_nonneg_left hlg_bd (norm_nonneg s)
                _ ≤ ‖s‖ * (facBound i * (α * Real.exp 1)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlg_e hbi.le) (norm_nonneg s)
                _ = facBound i * (‖s‖ * (α * Real.exp 1)) := by ring
                _ ≤ facBound i * M := mul_le_mul_of_nonneg_left hsM hbi.le
            have h2 := ih (K - i) (by omega) u hu
            have hMpow : M * M ^ (K - i) ≤ M ^ (K + 1) := by
              rw [← pow_succ']
              exact pow_le_pow_right₀ hM1 (by omega)
            have hbi := facBound_pos i
            have hpi := facBound_pos (K - i)
            calc
              (K.choose i : ℝ) * (‖s‖ * |iteratedDeriv i (logistic α) u|) *
                  ‖iteratedDeriv (K - i) (shiftPow α s) u‖
                ≤ (K.choose i : ℝ) * (facBound i * M) *
                    (facBound (K - i) * M ^ (K - i) * ‖shiftPow α s u‖) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                    (norm_nonneg _) (by positivity)
              _ = ((K.choose i : ℝ) * facBound i * facBound (K - i)) *
                    (M * M ^ (K - i)) * ‖shiftPow α s u‖ := by ring
              _ ≤ ((K.choose i : ℝ) * facBound i * facBound (K - i)) *
                    M ^ (K + 1) * ‖shiftPow α s u‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hMpow (by positivity)) (norm_nonneg _)
        _ = (∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ) * facBound i * facBound (K - i)) *
              M ^ (K + 1) * ‖shiftPow α s u‖ := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ facBound (K + 1) * M ^ (K + 1) * ‖shiftPow α s u‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hrec (by positivity)) (norm_nonneg _)

/-! ### Part 3: `r`-fold linear oscillatory IBP and `oscKernel` bounds -/

lemma iteratedDeriv_eq_zero_of_notMem_Icc {g : ℝ → ℂ} {a b : ℝ}
    (hsupp : ∀ u : ℝ, u ∉ Set.Icc a b → g u = 0) (k : ℕ) :
    ∀ u : ℝ, u ∉ Set.Icc a b → iteratedDeriv k g u = 0 := by
  induction k with
  | zero => intro u hu; rw [iteratedDeriv_zero]; exact hsupp u hu
  | succ j ih =>
    intro u hu
    rw [iteratedDeriv_succ]
    have hopen : IsOpen (Set.Icc a b)ᶜ := isClosed_Icc.isOpen_compl
    have hev : iteratedDeriv j g =ᶠ[nhds u] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds hu] with w hw
      exact ih w hw
    rw [hev.deriv_eq, deriv_const]

lemma differentiable_iteratedDeriv_of_contDiff (k : ℕ) {g : ℝ → ℂ}
    (h : ContDiff ℝ (((k + 1 : ℕ) : WithTop ℕ∞)) g) :
    Differentiable ℝ (iteratedDeriv k g) := by
  induction k generalizing g with
  | zero =>
    rw [iteratedDeriv_zero]
    exact h.differentiable (by norm_num)
  | succ j ih =>
    rw [iteratedDeriv_succ']
    rw [show (((j + 1 + 1 : ℕ) : WithTop ℕ∞)) = (((j + 1 : ℕ) : WithTop ℕ∞)) + 1 by norm_cast] at h
    exact ih (contDiff_succ_iff_deriv.mp h).2.2

lemma integral_mul_exp_I_ibp (r : ℕ) {g : ℝ → ℂ} {a b τ : ℝ} (hτ : τ ≠ 0)
    (hcd : ContDiff ℝ (r : WithTop ℕ∞) g)
    (hsupp : ∀ u : ℝ, u ∉ Set.Icc a b → g u = 0) :
    ∫ u : ℝ, g u * Complex.exp ((τ : ℂ) * Complex.I * (u : ℂ)) =
      (-(1 / ((τ : ℂ) * Complex.I))) ^ r *
        ∫ u : ℝ, iteratedDeriv r g u * Complex.exp ((τ : ℂ) * Complex.I * (u : ℂ)) := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hcdk : ContDiff ℝ (k : WithTop ℕ∞) g := hcd.of_le (by exact_mod_cast Nat.le_succ k)
    rw [ih hcdk, pow_succ]
    have hτI : (τ : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ) Complex.I_ne_zero
    let ufn : ℝ → ℂ := iteratedDeriv k g
    let ufn' : ℝ → ℂ := iteratedDeriv (k + 1) g
    let vfn : ℝ → ℂ := fun t => Complex.exp ((τ : ℂ) * Complex.I * (t : ℂ)) / ((τ : ℂ) * Complex.I)
    let vfn' : ℝ → ℂ := fun t => Complex.exp ((τ : ℂ) * Complex.I * (t : ℂ))
    have hu_diff : ∀ t : ℝ, HasDerivAt ufn (ufn' t) t := by
      intro t
      have hd : Differentiable ℝ (iteratedDeriv k g) :=
        differentiable_iteratedDeriv_of_contDiff k hcd
      simpa [ufn, ufn', iteratedDeriv_succ] using (hd t).hasDerivAt
    have hv_diff : ∀ t : ℝ, HasDerivAt vfn (vfn' t) t := by
      intro t
      have h1 : HasDerivAt (fun w : ℝ => (τ : ℂ) * Complex.I * (w : ℂ)) ((τ : ℂ) * Complex.I) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((τ : ℂ) * Complex.I)
      have h2 := (h1.cexp).div_const ((τ : ℂ) * Complex.I)
      rwa [mul_div_cancel_right₀ _ hτI] at h2
    have hcont_u : Continuous ufn := hcd.continuous_iteratedDeriv k (by exact_mod_cast Nat.le_succ k)
    have hcont_u' : Continuous ufn' := hcd.continuous_iteratedDeriv (k + 1) le_rfl
    have hcont_v : Continuous vfn :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div_const _
    have hcont_v' : Continuous vfn' :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hint_of_supp : ∀ (F : ℝ → ℂ), Continuous F → (∀ t, t ∉ Set.Icc a b → F t = 0) →
        Integrable F volume := by
      intro F hFc hFs
      have heq : F = Set.indicator (Set.Icc a b) F := by
        funext t; by_cases ht : t ∈ Set.Icc a b
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht, hFs t ht]
      rw [heq]
      exact (hFc.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
    have huv' : Integrable (ufn * vfn') volume :=
      hint_of_supp (ufn * vfn') (hcont_u.mul hcont_v') fun t ht => by
        simp [ufn, iteratedDeriv_eq_zero_of_notMem_Icc hsupp k t ht]
    have hu'v : Integrable (ufn' * vfn) volume :=
      hint_of_supp (ufn' * vfn) (hcont_u'.mul hcont_v) fun t ht => by
        simp [ufn', iteratedDeriv_eq_zero_of_notMem_Icc hsupp (k + 1) t ht]
    have huv : Integrable (ufn * vfn) volume :=
      hint_of_supp (ufn * vfn) (hcont_u.mul hcont_v) fun t ht => by
        simp [ufn, iteratedDeriv_eq_zero_of_notMem_Icc hsupp k t ht]
    have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ => hu_diff t) (fun t _ => hv_diff t) huv' hu'v huv
    have hrhs : ∫ t : ℝ, ufn' t * vfn t =
        (1 / ((τ : ℂ) * Complex.I)) * ∫ t : ℝ, ufn' t * vfn' t := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp [vfn, vfn']; ring
    rw [hrhs] at hibp
    calc
      (-(1 / ((τ : ℂ) * Complex.I))) ^ k * ∫ u : ℝ, ufn u * vfn' u
        = (-(1 / ((τ : ℂ) * Complex.I))) ^ k * (-((1 / ((τ : ℂ) * Complex.I)) * ∫ u : ℝ, ufn' u * vfn' u)) := by
          rw [hibp]
      _ = (-(1 / ((τ : ℂ) * Complex.I))) ^ k * (-(1 / ((τ : ℂ) * Complex.I))) *
            ∫ u : ℝ, ufn' u * vfn' u := by ring

lemma norm_integral_mul_exp_I_le {r : ℕ} {g : ℝ → ℂ} {a b τ : ℝ}
    (hab : a ≤ b) (hτ : τ ≠ 0)
    (hcd : ContDiff ℝ (r : WithTop ℕ∞) g)
    (hsupp : ∀ u : ℝ, u ∉ Set.Icc a b → g u = 0) :
    ‖∫ u : ℝ, g u * Complex.exp ((τ : ℂ) * Complex.I * (u : ℂ))‖ ≤
      (∫ u in a..b, ‖iteratedDeriv r g u‖) / |τ| ^ r := by
  rw [integral_mul_exp_I_ibp r hτ hcd hsupp, norm_mul, norm_pow, norm_neg, norm_div, norm_one,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, one_div, inv_pow,
    ← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (abs_nonneg τ) r)
  have heq : (fun u : ℝ => iteratedDeriv r g u * Complex.exp ((τ : ℂ) * Complex.I * (u : ℂ))) =
      Set.indicator (Set.Icc a b)
        (fun u : ℝ => iteratedDeriv r g u * Complex.exp ((τ : ℂ) * Complex.I * (u : ℂ))) := by
    funext u; by_cases hu : u ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, iteratedDeriv_eq_zero_of_notMem_Icc hsupp r u hu, zero_mul]
  rw [heq, integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le hab]
  have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab
    (f := fun u : ℝ => iteratedDeriv r g u * Complex.exp ((τ : ℂ) * Complex.I * (u : ℂ)))
  refine hle.trans (le_of_eq (intervalIntegral.integral_congr fun u _ => ?_))
  rw [norm_mul, Complex.norm_exp]
  have hre : ((τ : ℂ) * Complex.I * (u : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero, mul_one]

/-- Oscillatory kernel for the smoothed dyadic pair integral. -/
def oscKernel (W : ℝ → ℝ) (η X h x τ : ℝ) : ℂ :=
  ((X : ℂ) ^ ((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I)) *
    ∫ u : ℝ, (W u : ℂ) * Complex.exp (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ)) *
      shiftPow (h / X) ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) u

lemma oscKernel_integrand_eq {η X h x τ u : ℝ} (hX : 0 < X) (hh : 0 < h) :
    ((X : ℂ) ^ ((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I)) *
      (Complex.exp (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ)) *
        shiftPow (h / X) ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) u) =
    (((X * Real.exp u : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I)) *
      (((X * Real.exp u + h : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I)) := by
  have hy1 : 0 < X * Real.exp u := by positivity
  have hy2 : 0 < X * Real.exp u + h := by positivity
  have h1a : 0 < 1 + h / X * Real.exp (-u) := by positivity
  have hXne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hy1ne : ((X * Real.exp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy1.ne'
  have hy2ne : ((X * Real.exp u + h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy2.ne'
  unfold shiftPow
  rw [Complex.cpow_def_of_ne_zero hXne, Complex.cpow_def_of_ne_zero hy1ne,
    Complex.cpow_def_of_ne_zero hy2ne, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.ofReal_log hX.le, ← Complex.ofReal_log hy1.le, ← Complex.ofReal_log hy2.le]
  congr 1
  have hlog1 : Real.log (X * Real.exp u) = Real.log X + u := by
    rw [Real.log_mul hX.ne' (Real.exp_pos u).ne', Real.log_exp]
  have hlog2 : Real.log (X * Real.exp u + h) =
      Real.log X + u + Real.log (1 + h / X * Real.exp (-u)) := by
    have hprod : X * Real.exp u + h = (X * Real.exp u) * (1 + h / X * Real.exp (-u)) := by
      rw [mul_add, mul_one]
      have : X * Real.exp u * (h / X * Real.exp (-u)) = h := by
        rw [show X * Real.exp u * (h / X * Real.exp (-u)) =
          (X * (h / X)) * (Real.exp u * Real.exp (-u)) by ring,
          mul_div_cancel₀ h hX.ne', ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      linarith
    rw [hprod, Real.log_mul hy1.ne' h1a.ne', hlog1]
  rw [hlog1, hlog2]
  push_cast
  ring

lemma norm_shiftPow_le {α : ℝ} {s : ℂ} (hα : 0 < α) (hs1 : s.re ≤ 1)
    {u : ℝ} (hu : -1 / 4 ≤ u) :
    ‖shiftPow α s u‖ ≤ 1 + 2 * α := by
  unfold shiftPow
  rw [Complex.norm_exp]
  have hre : (s * (Real.log (1 + α * Real.exp (-u)) : ℂ)).re = s.re * Real.log (1 + α * Real.exp (-u)) := by
    simp
  rw [hre]
  have hpos : 0 < 1 + α * Real.exp (-u) := by positivity
  have hge1 : 1 ≤ 1 + α * Real.exp (-u) := by
    have : 0 ≤ α * Real.exp (-u) := by positivity
    linarith
  have hlog_nn : 0 ≤ Real.log (1 + α * Real.exp (-u)) := Real.log_nonneg hge1
  have h1 : Real.exp (s.re * Real.log (1 + α * Real.exp (-u))) ≤
      Real.exp (1 * Real.log (1 + α * Real.exp (-u))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs1 hlog_nn)
  rw [one_mul, Real.exp_log hpos] at h1
  have hexp : Real.exp (-u) ≤ 2 := by
    have h2 : Real.exp (-u) ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have hpow : Real.exp (1 / 4 : ℝ) ^ 4 ≤ 2 ^ 4 := by
        rw [← Real.exp_nat_mul]
        have : (4 : ℕ) * (1 / 4 : ℝ) = 1 := by norm_num
        rw [this]; linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num : (0 : ℝ) ≤ 2) hpow
    linarith
  nlinarith

lemma norm_oscKernel_le {r : ℕ} {δ η X h : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hη : 0 < η) (hηu : η ≤ 1 / 16) (hX : 1 ≤ X) (hh : 0 < h) (x τ : ℝ) :
    ‖oscKernel (smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)) η X h x τ‖ ≤
      40 * (1 + h / X) * X ^ (1 + 2 * η) := by
  let ρ : ℝ := δ / ((r + 1 : ℕ) : ℝ)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let W : ℝ → ℝ := smoothBump (r + 1) ρ 0 (Real.log 2)
  have hsupp : ∀ u : ℝ, u ∉ Set.Icc (-1 / 4 : ℝ) 1 → W u = 0 := by
    intro u hu
    simp only [Set.mem_Icc, not_and_or, not_le] at hu
    have hmul : ((r + 1 : ℕ) : ℝ) * ρ = δ := by dsimp [ρ]; field_simp
    rcases hu with hlt | hgt
    · exact smoothBump_eq_zero_of_lt (r + 1) hρ (by rw [hmul]; linarith)
    · have hlog2 : Real.log 2 ≤ 3 / 4 := by
        have := Real.log_two_lt_d9; linarith
      exact smoothBump_eq_zero_of_gt (r + 1) hρ (by rw [hmul]; linarith)
  unfold oscKernel
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < X)]
  have hXre : ((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I).re = 1 + 2 * η := by simp
  rw [hXre]
  have hind : (fun u : ℝ => (W u : ℂ) * Complex.exp (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ)) *
        shiftPow (h / X) ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) u) =
      Set.indicator (Set.Icc (-1 / 4 : ℝ) 1)
        (fun u : ℝ => (W u : ℂ) * Complex.exp (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ)) *
          shiftPow (h / X) ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) u) := by
    funext u; by_cases hu : u ∈ Set.Icc (-1 / 4 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, hsupp u hu, Complex.ofReal_zero, zero_mul, zero_mul]
  rw [hind, integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1)]
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -1 / 4) (b := 1) (C := 20 * (1 + h / X))
    (f := fun u : ℝ => (W u : ℂ) * Complex.exp (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ)) *
      shiftPow (h / X) ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) u) fun u hu => by
      rw [Set.uIoc_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1)] at hu
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hWb := smoothBump_bounds (r + 1) hρ 0 (Real.log 2) u
      have hW1 : |W u| ≤ 1 := by rw [abs_of_nonneg hWb.1]; exact hWb.2
      have hre : (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ)).re = (1 + 2 * η) * u := by simp
      rw [hre]
      have hexp : Real.exp ((1 + 2 * η) * u) ≤ 10 := by
        have h1 : (1 + 2 * η) * u ≤ 2 := by nlinarith [hu.1, hu.2]
        have h2 : Real.exp 2 ≤ 10 := by
          have := Real.exp_one_lt_d9
          have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [heq]; nlinarith [Real.exp_pos 1]
        exact (Real.exp_le_exp.mpr h1).trans h2
      have hsp := norm_shiftPow_le (α := h / X) (s := (1 / 2 + η : ℂ) - (x : ℂ) * Complex.I)
        (by positivity) (by simp; linarith) hu.1.le
      have hsp2 : 1 + 2 * (h / X) ≤ 2 * (1 + h / X) := by linarith
      calc
        |W u| * Real.exp ((1 + 2 * η) * u) *
            ‖shiftPow (h / X) ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) u‖
          ≤ 1 * 10 * (2 * (1 + h / X)) :=
            mul_le_mul (mul_le_mul hW1 hexp (Real.exp_nonneg _) zero_le_one)
              (hsp.trans hsp2) (norm_nonneg _) (by norm_num)
        _ = 20 * (1 + h / X) := by ring
  have hlen : |(1 : ℝ) - (-1 / 4 : ℝ)| ≤ 2 := by norm_num
  have hbd : ‖∫ u in (-1 / 4 : ℝ)..1,
      (W u : ℂ) * Complex.exp (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ)) *
        shiftPow (h / X) ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) u‖ ≤ 40 * (1 + h / X) := by
    calc
      ‖_‖ ≤ 20 * (1 + h / X) * |(1 : ℝ) - (-1 / 4 : ℝ)| := hint_le
      _ ≤ 20 * (1 + h / X) * 2 := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 40 * (1 + h / X) := by ring
  calc
    X ^ (1 + 2 * η) * ‖_‖ ≤ X ^ (1 + 2 * η) * (40 * (1 + h / X)) :=
      mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = 40 * (1 + h / X) * X ^ (1 + 2 * η) := by ring

lemma hasDerivAt_and_norm_deriv_oscKernel_x {r : ℕ} {δ η X h : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hη : 0 < η) (hηu : η ≤ 1 / 16) (hX : 1 ≤ X) (hh : 0 < h) (x τ : ℝ) :
    DifferentiableAt ℝ (fun y : ℝ =>
      oscKernel (smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)) η X h y τ) x ∧
    ‖deriv (fun y : ℝ =>
      oscKernel (smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)) η X h y τ) x‖ ≤
      80 * (h / X) * (1 + h / X) * X ^ (1 + 2 * η) := by
  let ρ : ℝ := δ / ((r + 1 : ℕ) : ℝ)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let W : ℝ → ℝ := smoothBump (r + 1) ρ 0 (Real.log 2)
  have hW_cont : Continuous W := smoothBump_continuous r ρ 0 (Real.log 2)
  have hsupp : ∀ u : ℝ, u ∉ Set.Icc (-1 / 4 : ℝ) 1 → W u = 0 := by
    intro u hu
    simp only [Set.mem_Icc, not_and_or, not_le] at hu
    have hmul : ((r + 1 : ℕ) : ℝ) * ρ = δ := by dsimp [ρ]; field_simp
    rcases hu with hlt | hgt
    · exact smoothBump_eq_zero_of_lt (r + 1) hρ (by rw [hmul]; linarith)
    · have hlog2 : Real.log 2 ≤ 3 / 4 := by have := Real.log_two_lt_d9; linarith
      exact smoothBump_eq_zero_of_gt (r + 1) hρ (by rw [hmul]; linarith)
  let A : ℝ → ℂ := fun u =>
    (W u : ℂ) * Complex.exp (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ))
  let F : ℝ → ℝ → ℂ := fun y u =>
    A u * shiftPow (h / X) ((1 / 2 + η : ℂ) - (y : ℂ) * Complex.I) u
  let F' : ℝ → ℝ → ℂ := fun y u =>
    A u * ((-Complex.I * (Real.log (1 + h / X * Real.exp (-u)) : ℂ)) *
      shiftPow (h / X) ((1 / 2 + η : ℂ) - (y : ℂ) * Complex.I) u)
  have hA_cont : Continuous A :=
    (Complex.continuous_ofReal.comp hW_cont).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hX0 : 0 < X := by linarith
  have hlog_cont : Continuous (fun u : ℝ => Real.log (1 + h / X * Real.exp (-u))) :=
    (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).log
      fun u => ne_of_gt (by change 0 < 1 + h / X * Real.exp (-u); positivity)
  have hF_cont : ∀ y : ℝ, Continuous (F y) := fun y =>
    hA_cont.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp hlog_cont)))
  have hF'_cont : ∀ y : ℝ, Continuous (F' y) := fun y =>
    hA_cont.mul ((continuous_const.mul (Complex.continuous_ofReal.comp hlog_cont)).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp hlog_cont))))
  have hF_int : Integrable (F x) volume := by
    have heq : F x = Set.indicator (Set.Icc (-1 / 4 : ℝ) 1) (F x) := by
      funext u; by_cases hu : u ∈ Set.Icc (-1 / 4 : ℝ) 1
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]; simp [F, A, hsupp u hu]
    rw [heq]
    exact ((hF_cont x).continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  let B : ℝ → ℝ := Set.indicator (Set.Icc (-1 / 4 : ℝ) 1) (fun _ => 40 * (h / X) * (1 + h / X))
  have hB_int : Integrable B volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hF'_bd : ∀ u : ℝ, ∀ y : ℝ, ‖F' y u‖ ≤ B u := by
    intro u y
    dsimp [B]
    by_cases hu : u ∈ Set.Icc (-1 / 4 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
      dsimp [F', A]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hWb := smoothBump_bounds (r + 1) hρ 0 (Real.log 2) u
      have hW1 : |W u| ≤ 1 := by rw [abs_of_nonneg hWb.1]; exact hWb.2
      have hre : (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ)).re = (1 + 2 * η) * u := by simp
      rw [hre]
      have hexp : Real.exp ((1 + 2 * η) * u) ≤ 10 := by
        have h1 : (1 + 2 * η) * u ≤ 2 := by nlinarith [hu.1, hu.2]
        have h2 : Real.exp 2 ≤ 10 := by
          have := Real.exp_one_lt_d9
          have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [heq]; nlinarith [Real.exp_pos 1]
        exact (Real.exp_le_exp.mpr h1).trans h2
      have hsp := norm_shiftPow_le (α := h / X) (s := (1 / 2 + η : ℂ) - (y : ℂ) * Complex.I)
        (by positivity) (by simp; linarith) hu.1
      have hlog_bd : |Real.log (1 + h / X * Real.exp (-u))| ≤ 2 * (h / X) := by
        have hpos : 0 < 1 + h / X * Real.exp (-u) := by positivity
        have hnn : 0 ≤ Real.log (1 + h / X * Real.exp (-u)) :=
          Real.log_nonneg (by linarith [show 0 ≤ h / X * Real.exp (-u) by positivity])
        rw [abs_of_nonneg hnn]
        have hle := Real.log_le_sub_one_of_pos hpos
        have hexpu : Real.exp (-u) ≤ 2 := by
          have h1 : Real.exp (-u) ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr (by linarith [hu.1])
          have h2 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
            have := Real.exp_one_lt_d9
            have hpow : Real.exp (1 / 4 : ℝ) ^ 4 ≤ 2 ^ 4 := by
              rw [← Real.exp_nat_mul]
              have : (4 : ℕ) * (1 / 4 : ℝ) = 1 := by norm_num
              rw [this]; linarith
            exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num : (0 : ℝ) ≤ 2) hpow
          linarith
        nlinarith [show 0 < h / X by positivity]
      have hsp2 : 1 + 2 * (h / X) ≤ 2 * (1 + h / X) := by linarith
      calc
        |W u| * Real.exp ((1 + 2 * η) * u) *
            (|Real.log (1 + h / X * Real.exp (-u))| *
              ‖shiftPow (h / X) ((1 / 2 + η : ℂ) - (y : ℂ) * Complex.I) u‖)
          ≤ 1 * 10 * (2 * (h / X) * (2 * (1 + h / X))) :=
            mul_le_mul (mul_le_mul hW1 hexp (Real.exp_nonneg _) zero_le_one)
              (mul_le_mul hlog_bd (hsp.trans hsp2) (norm_nonneg _) (by positivity))
              (by positivity) (by norm_num)
        _ = 40 * (h / X) * (1 + h / X) := by ring
    · rw [Set.indicator_of_notMem hu]; simp [F', A, hsupp u hu]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := x) (s := Set.univ)
    Filter.univ_mem (Filter.Eventually.of_forall fun y => (hF_cont y).aestronglyMeasurable)
    hF_int (hF'_cont x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u y _ => hF'_bd u y) hB_int
    (Filter.Eventually.of_forall fun u y _ => by
      dsimp [F, F', shiftPow]
      have hlin : HasDerivAt (fun w : ℝ =>
          ((1 / 2 + η : ℂ) - (w : ℂ) * Complex.I) * (Real.log (1 + h / X * Real.exp (-u)) : ℂ))
          (-Complex.I * (Real.log (1 + h / X * Real.exp (-u)) : ℂ)) y := by
        have h1 : HasDerivAt (fun w : ℝ => (w : ℂ) * Complex.I) Complex.I y := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I
        have h2 : HasDerivAt (fun w : ℝ => (1 / 2 + η : ℂ) - (w : ℂ) * Complex.I) (-Complex.I) y :=
          h1.const_sub _
        exact h2.mul_const _
      have hexp := hlin.cexp
      simpa [mul_comm] using hexp.const_mul (A u))
  have hd_full : HasDerivAt (fun y : ℝ => oscKernel W η X h y τ)
      (((X : ℂ) ^ ((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I)) * ∫ u : ℝ, F' x u) x :=
    hd.2.const_mul _
  refine ⟨hd_full.differentiableAt, ?_⟩
  rw [hd_full.deriv, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < X)]
  have hXre : ((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I).re = 1 + 2 * η := by simp
  rw [hXre]
  have hint_le : ‖∫ u : ℝ, F' x u‖ ≤ 80 * (h / X) * (1 + h / X) := by
    calc
      ‖∫ u : ℝ, F' x u‖ ≤ ∫ u : ℝ, ‖F' x u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, B u := integral_mono hd.1.norm hB_int fun u => hF'_bd u x
      _ = (40 * (h / X) * (1 + h / X)) * (1 - (-1 / 4 : ℝ)) := by
          dsimp [B]
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1)]
          ring
      _ ≤ 80 * (h / X) * (1 + h / X) := by nlinarith [show 0 < h / X by positivity]
  calc
    X ^ (1 + 2 * η) * ‖∫ u : ℝ, F' x u‖ ≤ X ^ (1 + 2 * η) * (80 * (h / X) * (1 + h / X)) :=
      mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = 80 * (h / X) * (1 + h / X) * X ^ (1 + 2 * η) := by ring

/-- `r`-fold oscillatory integration-by-parts bound on `oscKernel`. -/
lemma norm_oscKernel_ibp_le (r : ℕ) :
    ∃ C_r : ℝ, 0 < C_r ∧
      ∀ {δ η X h x τ M : ℝ},
        0 < δ → δ ≤ 1 / 4 → 0 < η → η ≤ 1 / 16 → 1 ≤ X → 0 < h → τ ≠ 0 →
        1 ≤ M → ((r + 1 : ℕ) : ℝ) / δ ≤ M → (1 + |x|) * (h * Real.exp 1 / X) ≤ M →
        ‖oscKernel (smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)) η X h x τ‖ ≤
          C_r * (1 + h / X) * X ^ (1 + 2 * η) * (M / |τ|) ^ r := by
  let S_r : ℝ := ∑ i ∈ Finset.range (r + 1),
    (r.choose i : ℝ) *
      (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (2 : ℝ) ^ (i - j)) *
      facBound (r - i)
  have hSr_pos : 0 < S_r := by
    have hmem : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.succ_pos r)
    have h0 : 0 < (r.choose 0 : ℝ) *
        (∑ j ∈ Finset.range (0 + 1), ((0 : ℕ).choose j : ℝ) * (2 : ℝ) ^ (0 - j)) *
        facBound (r - 0) := by
      have hp := facBound_pos r
      simp; linarith
    have hle := Finset.single_le_sum
      (f := fun i => (r.choose i : ℝ) *
        (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (2 : ℝ) ^ (i - j)) *
        facBound (r - i))
      (fun i hi => by
        have hp := facBound_pos (r - i)
        have hinner : 0 ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (2 : ℝ) ^ (i - j) :=
          Finset.sum_nonneg fun _ _ => by positivity
        positivity) hmem
    linarith
  refine ⟨40 * S_r, by positivity, ?_⟩
  intro δ η X h x τ M hδ hδ4 hη hηu hX hh hτ hM1 hMδ hMx
  let ρ : ℝ := δ / ((r + 1 : ℕ) : ℝ)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let W : ℝ → ℝ := smoothBump (r + 1) ρ 0 (Real.log 2)
  let s : ℂ := (1 / 2 + η : ℂ) - (x : ℂ) * Complex.I
  let f1 : ℝ → ℂ := fun u => (W u : ℂ)
  let f2 : ℝ → ℂ := fun u => Complex.exp ((1 + 2 * η : ℂ) * (u : ℂ))
  let f3 : ℝ → ℂ := shiftPow (h / X) s
  let g : ℝ → ℂ := fun u => (f1 u * f2 u) * f3 u
  have hsuppW : ∀ u : ℝ, u ∉ Set.Icc (-1 / 4 : ℝ) 1 → W u = 0 := by
    intro u hu
    simp only [Set.mem_Icc, not_and_or, not_le] at hu
    have hmul : ((r + 1 : ℕ) : ℝ) * ρ = δ := by dsimp [ρ]; field_simp
    rcases hu with hlt | hgt
    · exact smoothBump_eq_zero_of_lt (r + 1) hρ (by rw [hmul]; linarith)
    · have hlog2 : Real.log 2 ≤ 3 / 4 := by have := Real.log_two_lt_d9; linarith
      exact smoothBump_eq_zero_of_gt (r + 1) hρ (by rw [hmul]; linarith)
  have hsupp_g : ∀ u : ℝ, u ∉ Set.Icc (-1 / 4 : ℝ) 1 → g u = 0 := fun u hu => by
    simp [g, f1, hsuppW u hu]
  have hcd1 : ContDiff ℝ (r : WithTop ℕ∞) f1 :=
    Complex.ofRealCLM.contDiff.comp (smoothBump_contDiff r ρ 0 (Real.log 2))
  have hcd2 : ContDiff ℝ (r : WithTop ℕ∞) f2 :=
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).of_le le_top
  have hcd3 : ContDiff ℝ (r : WithTop ℕ∞) f3 := (shiftPow_contDiff (by positivity) s).of_le le_top
  have hcd_g : ContDiff ℝ (r : WithTop ℕ∞) g := (hcd1.mul hcd2).mul hcd3
  have hf2_deriv : ∀ k : ℕ, ∀ u : ℝ,
      iteratedDeriv k f2 u = ((1 + 2 * η : ℂ) ^ k) * f2 u := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ j ih =>
      intro u
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv j f2 = fun w : ℝ => ((1 + 2 * η : ℂ) ^ j) * f2 w := funext ih
      rw [heq]
      have hd : HasDerivAt (fun w : ℝ => ((1 + 2 * η : ℂ) ^ j) * f2 w)
          (((1 + 2 * η : ℂ) ^ (j + 1)) * f2 u) u := by
        have hlin : HasDerivAt (fun w : ℝ => (1 + 2 * η : ℂ) * (w : ℂ)) (1 + 2 * η : ℂ) u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (1 + 2 * η : ℂ)
        have h1 := (hlin.cexp).const_mul ((1 + 2 * η : ℂ) ^ j)
        convert h1 using 1
        dsimp [f2]; rw [pow_succ]; ring
      exact hd.deriv
  have hs_norm : ‖s‖ ≤ 1 + |x| := by
    dsimp [s]
    have htri := norm_sub_le (1 / 2 + η : ℂ) ((x : ℂ) * Complex.I)
    have h1 : ‖(1 / 2 + η : ℂ)‖ ≤ 1 := by
      have heq : (1 / 2 + η : ℂ) = ((1 / 2 + η : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have h2 : ‖(x : ℂ) * Complex.I‖ = |x| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    linarith
  have hsM : ‖s‖ * (h / X * Real.exp 1) ≤ M := by
    have h1 : h / X * Real.exp 1 = h * Real.exp 1 / X := by ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hs_norm (by positivity)).trans hMx
  have h1ρM : 1 / ρ ≤ M := by
    have : 1 / ρ = ((r + 1 : ℕ) : ℝ) / δ := by dsimp [ρ]; field_simp [hδ.ne']
    linarith
  have hg_deriv_bd : ∀ u ∈ Set.Icc (-1 / 4 : ℝ) 1,
      ‖iteratedDeriv r g u‖ ≤ 20 * S_r * (1 + h / X) * M ^ r := by
    intro u hu
    have hcd12 : ContDiff ℝ (r : WithTop ℕ∞) (f1 * f2) := hcd1.mul hcd2
    have heq_g : g = (f1 * f2) * f3 := rfl
    rw [heq_g, iteratedDeriv_mul hcd12.contDiffAt hcd3.contDiffAt]
    have hexp10 : ‖f2 u‖ ≤ 10 := by
      dsimp [f2]; rw [Complex.norm_exp]
      have hre : ((1 + 2 * η : ℂ) * (u : ℂ)).re = (1 + 2 * η) * u := by simp
      rw [hre]
      have h1 : (1 + 2 * η) * u ≤ 2 := by nlinarith [hu.1, hu.2]
      have h2 : Real.exp 2 ≤ 10 := by
        have := Real.exp_one_lt_d9
        have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [heq]; nlinarith [Real.exp_pos 1]
      exact (Real.exp_le_exp.mpr h1).trans h2
    have hsp2 : ‖f3 u‖ ≤ 2 * (1 + h / X) := by
      have h1 := norm_shiftPow_le (α := h / X) (s := s) (by positivity)
        (by dsimp [s]; simp; linarith) hu.1
      linarith
    have hf12_bd : ∀ i ≤ r,
        ‖iteratedDeriv i (f1 * f2) u‖ ≤
          (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (2 : ℝ) ^ (i - j)) * 10 * M ^ i := by
      intro i hir
      have h1i : ContDiffAt ℝ (i : WithTop ℕ∞) f1 u :=
        (hcd1.of_le (by exact_mod_cast hir)).contDiffAt
      have h2i : ContDiffAt ℝ (i : WithTop ℕ∞) f2 u :=
        (hcd2.of_le (by exact_mod_cast hir)).contDiffAt
      rw [iteratedDeriv_mul h1i h2i]
      calc
        ‖∑ j ∈ Finset.range (i + 1), (i.choose j : ℂ) * iteratedDeriv j f1 u * iteratedDeriv (i - j) f2 u‖
          ≤ ∑ j ∈ Finset.range (i + 1),
              ‖(i.choose j : ℂ) * iteratedDeriv j f1 u * iteratedDeriv (i - j) f2 u‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (i + 1), ((i.choose j : ℝ) * (2 : ℝ) ^ (i - j)) * (10 * M ^ i) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [norm_mul, norm_mul, Complex.norm_natCast, hf2_deriv (i - j) u, norm_mul, norm_pow]
            have hf1_j : ‖iteratedDeriv j f1 u‖ ≤ M ^ j := by
              dsimp [f1]
              rw [iteratedDeriv_ofReal, Complex.norm_real, Real.norm_eq_abs]
              exact (smoothBump_iteratedDeriv_bound r hρ 0 (Real.log 2) j (hji.trans hir) u).trans
                (pow_le_pow_left₀ (by positivity) h1ρM j)
            have h12η : ‖(1 + 2 * η : ℂ)‖ ≤ 2 := by
              have heq : (1 + 2 * η : ℂ) = ((1 + 2 * η : ℝ) : ℂ) := by push_cast; ring
              rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
            have hMj : M ^ j ≤ M ^ i := pow_le_pow_right₀ hM1 hji
            calc
              (i.choose j : ℝ) * ‖iteratedDeriv j f1 u‖ * (‖(1 + 2 * η : ℂ)‖ ^ (i - j) * ‖f2 u‖)
                ≤ (i.choose j : ℝ) * M ^ i * ((2 : ℝ) ^ (i - j) * 10) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hf1_j.trans hMj) (Nat.cast_nonneg _))
                    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h12η _) hexp10
                      (norm_nonneg _) (by positivity))
                    (by positivity) (by positivity)
              _ = ((i.choose j : ℝ) * (2 : ℝ) ^ (i - j)) * (10 * M ^ i) := by ring
        _ = (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (2 : ℝ) ^ (i - j)) * 10 * M ^ i := by
            rw [← Finset.sum_mul]; ring
    calc
      ‖∑ i ∈ Finset.range (r + 1), (r.choose i : ℂ) * iteratedDeriv i (f1 * f2) u * iteratedDeriv (r - i) f3 u‖
        ≤ ∑ i ∈ Finset.range (r + 1),
            ‖(r.choose i : ℂ) * iteratedDeriv i (f1 * f2) u * iteratedDeriv (r - i) f3 u‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (r + 1),
            ((r.choose i : ℝ) *
              (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (2 : ℝ) ^ (i - j)) *
              facBound (r - i)) * (20 * (1 + h / X) * M ^ r) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have h1 := hf12_bd i hir
          have h2 := iteratedDeriv_shiftPow_bound (α := h / X) (M := M) (s := s)
            (by positivity) hM1 hsM r (r - i) (by omega) u (by linarith [hu.1])
          have h2' : ‖iteratedDeriv (r - i) f3 u‖ ≤
              facBound (r - i) * M ^ (r - i) * (2 * (1 + h / X)) :=
            h2.trans (mul_le_mul_of_nonneg_left hsp2 (by
              have := facBound_pos (r - i); positivity))
          have hMexp : M ^ i * M ^ (r - i) = M ^ r := by
            rw [← pow_add, Nat.add_sub_of_le hir]
          have hinner_nn : 0 ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (2 : ℝ) ^ (i - j) :=
            Finset.sum_nonneg fun _ _ => by positivity
          calc
            (r.choose i : ℝ) * ‖iteratedDeriv i (f1 * f2) u‖ * ‖iteratedDeriv (r - i) f3 u‖
              ≤ (r.choose i : ℝ) *
                  ((∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (2 : ℝ) ^ (i - j)) * 10 * M ^ i) *
                  (facBound (r - i) * M ^ (r - i) * (2 * (1 + h / X))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2'
                  (norm_nonneg _) (by positivity)
            _ = ((r.choose i : ℝ) *
                  (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (2 : ℝ) ^ (i - j)) *
                  facBound (r - i)) * (20 * (1 + h / X) * (M ^ i * M ^ (r - i))) := by ring
            _ = _ := by rw [hMexp]
      _ = 20 * S_r * (1 + h / X) * M ^ r := by
          rw [← Finset.sum_mul]; dsimp [S_r]; ring
  unfold oscKernel
  have heq_int : (∫ u : ℝ, (W u : ℂ) * Complex.exp (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ)) *
        shiftPow (h / X) s u) =
      ∫ u : ℝ, g u * Complex.exp ((τ : ℂ) * Complex.I * (u : ℂ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp [g, f1, f2, f3]
    have hexp : Complex.exp (((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ)) =
        Complex.exp ((1 + 2 * η : ℂ) * (u : ℂ)) * Complex.exp ((τ : ℂ) * Complex.I * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [heq_int, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < X)]
  have hXre : ((1 + 2 * η : ℂ) + (τ : ℂ) * Complex.I).re = 1 + 2 * η := by simp
  rw [hXre]
  have hibp := norm_integral_mul_exp_I_le (r := r) (g := g) (a := -1 / 4) (b := 1) (τ := τ)
    (by norm_num) hτ hcd_g hsupp_g
  have hint_le : ∫ u in (-1 / 4 : ℝ)..1, ‖iteratedDeriv r g u‖ ≤ 40 * S_r * (1 + h / X) * M ^ r := by
    have hcont_r : Continuous (fun u : ℝ => ‖iteratedDeriv r g u‖) :=
      (hcd_g.continuous_iteratedDeriv r le_rfl).norm
    calc
      ∫ u in (-1 / 4 : ℝ)..1, ‖iteratedDeriv r g u‖
        ≤ ∫ _u in (-1 / 4 : ℝ)..1, (20 * S_r * (1 + h / X) * M ^ r) :=
          intervalIntegral.integral_mono_on (by norm_num) (hcont_r.intervalIntegrable _ _)
            intervalIntegrable_const fun u hu => hg_deriv_bd u hu
      _ = (20 * S_r * (1 + h / X) * M ^ r) * (1 - (-1 / 4 : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ 40 * S_r * (1 + h / X) * M ^ r := by
          have : 0 ≤ 20 * S_r * (1 + h / X) * M ^ r := by positivity
          nlinarith
  have hfinal : ‖∫ u : ℝ, g u * Complex.exp ((τ : ℂ) * Complex.I * (u : ℂ))‖ ≤
      40 * S_r * (1 + h / X) * (M / |τ|) ^ r := by
    calc
      ‖∫ u : ℝ, g u * Complex.exp ((τ : ℂ) * Complex.I * (u : ℂ))‖
        ≤ (∫ u in (-1 / 4 : ℝ)..1, ‖iteratedDeriv r g u‖) / |τ| ^ r := hibp
      _ ≤ (40 * S_r * (1 + h / X) * M ^ r) / |τ| ^ r :=
          div_le_div_of_nonneg_right hint_le (by positivity)
      _ = 40 * S_r * (1 + h / X) * (M / |τ|) ^ r := by rw [div_pow]; ring
  calc
    X ^ (1 + 2 * η) * ‖∫ u : ℝ, g u * Complex.exp ((τ : ℂ) * Complex.I * (u : ℂ))‖
      ≤ X ^ (1 + 2 * η) * (40 * S_r * (1 + h / X) * (M / |τ|) ^ r) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = 40 * S_r * (1 + h / X) * X ^ (1 + 2 * η) * (M / |τ|) ^ r := by ring

/-! ### Part 4: Exact square-part identity for `truncLiouville` and elementary Liouville tail -/

lemma truncLiouville_eq_ite_liouville (K : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ m ^ 2 ∣ n ∧
      truncLiouville K n = if m ≤ K then ArithmeticFunction.liouville n else 0 := by
  obtain ⟨s, m, hs0, hm0, hsm, hsqf⟩ := Nat.sq_mul_squarefree_of_pos hn
  refine ⟨m, hm0, ⟨s, by rw [← hsm]⟩, ?_⟩
  have honly : ∀ k : ℕ, 1 ≤ k → k ^ 2 ∣ n → k ≠ m →
      ArithmeticFunction.moebius (n / k ^ 2) = 0 := by
    intro k hk1 hkd hne
    have hkm : k ∣ m := by
      have hk0 : k ≠ 0 := by omega
      have hm_ne : m ≠ 0 := hm0.ne'
      rw [← Nat.factorization_le_iff_dvd hk0 hm_ne]
      intro p
      by_cases hp : p.Prime
      · have hle := (Nat.factorization_le_iff_dvd (by positivity : k ^ 2 ≠ 0) hn.ne').mpr hkd p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← hsm,
          Nat.factorization_mul (by positivity : m ^ 2 ≠ 0) hs0.ne', Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
        have hsp : s.factorization p ≤ 1 := hsqf.natFactorization_le_one p
        omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    obtain ⟨q, rfl⟩ := hkm
    have hq_ne1 : q ≠ 1 := by intro h; subst h; apply hne; ring
    have hq_gt1 : 1 < q := by
      have : q ≠ 0 := by intro h; subst h; simp at hm0
      omega
    have hdiv : n / k ^ 2 = q ^ 2 * s := by
      have h1 : n = k ^ 2 * (q ^ 2 * s) := by rw [← hsm]; ring
      rw [h1, Nat.mul_div_cancel_left _ (by positivity)]
    rw [hdiv]
    refine ArithmeticFunction.moebius_eq_zero_of_not_squarefree ?_
    intro hsq
    have hqsq : Squarefree (q ^ 2) := hsq.of_mul_left
    have hq1 := hqsq q (by rw [sq])
    exact hq_ne1 (Nat.isUnit_iff.mp hq1)
  have hm_val : ArithmeticFunction.moebius (n / m ^ 2) = ArithmeticFunction.liouville n := by
    have hdiv : n / m ^ 2 = s := by
      rw [← hsm, Nat.mul_div_cancel_left s (by positivity)]
    rw [hdiv, ArithmeticFunction.moebius_apply_of_squarefree hsqf,
      ArithmeticFunction.liouville_apply hn.ne']
    have hcf : ArithmeticFunction.cardFactors n =
        2 * ArithmeticFunction.cardFactors m + ArithmeticFunction.cardFactors s := by
      rw [← hsm, ArithmeticFunction.cardFactors_mul (by positivity) hs0.ne',
        sq, ArithmeticFunction.cardFactors_mul hm0.ne' hm0.ne']
      ring
    rw [hcf, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul]
  unfold truncLiouville
  by_cases hmK : m ≤ K
  · simp only [hmK, ↓reduceIte]
    have hmem : m ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hm0, hmK⟩
    rw [Finset.sum_eq_single m]
    · simp [show m ^ 2 ∣ n from ⟨s, by rw [← hsm]⟩, hm_val]
    · intro k hk hne
      split_ifs with hkd
      · exact honly k (Finset.mem_Icc.mp hk).1 hkd hne
      · rfl
    · intro hnot; exact absurd hmem hnot
  · simp only [hmK, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk => ?_
    split_ifs with hkd
    · have hne : k ≠ m := by
        have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
        omega
      exact honly k (Finset.mem_Icc.mp hk).1 hkd hne
    · rfl

lemma abs_truncLiouville_le_one (K : ℕ) {n : ℕ} (hn : 0 < n) :
    |(truncLiouville K n : ℝ)| ≤ 1 := by
  obtain ⟨m, _, _, hm⟩ := truncLiouville_eq_ite_liouville K hn
  rw [hm]
  split_ifs
  · rw [ArithmeticFunction.liouville_apply hn.ne']
    push_cast; simp [abs_pow]
  · simp

lemma card_sq_div_le (N K : ℕ) (hK : 1 ≤ K) :
    (((Finset.Icc 1 N).filter (fun n => ∃ m : ℕ, K < m ∧ m ^ 2 ∣ n)).card : ℝ) ≤ (N : ℝ) / (K : ℝ) := by
  let S := (Finset.Icc 1 N).filter (fun n => ∃ m : ℕ, K < m ∧ m ^ 2 ∣ n)
  have hsub : S ⊆ (Finset.Icc (K + 1) N).biUnion (fun m => (Finset.Icc 1 N).filter (fun n => m ^ 2 ∣ n)) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, m, hmK, hmd⟩ := hn
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    have hmN : m ≤ N := by
      have hm2N : m ^ 2 ≤ n := Nat.le_of_dvd (by omega) hmd
      have : m ≤ m ^ 2 := by nlinarith
      omega
    exact ⟨m, ⟨by omega, hmN⟩, ⟨hn1, hnN⟩, hmd⟩
  have hcard_le : S.card ≤ ∑ m ∈ Finset.Icc (K + 1) N, ((Finset.Icc 1 N).filter (fun n => m ^ 2 ∣ n)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hpiece : ∀ m : ℕ, 1 ≤ m →
      (((Finset.Icc 1 N).filter (fun n => m ^ 2 ∣ n)).card : ℝ) ≤ (N : ℝ) / ((m : ℝ) ^ 2) := by
    intro m hm1
    have hbij : ((Finset.Icc 1 N).filter (fun n => m ^ 2 ∣ n)).card ≤ (Finset.Icc 1 (N / m ^ 2)).card := by
      refine Finset.card_le_card_of_injOn (fun n => n / m ^ 2) ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_coe] at hn ⊢
        obtain ⟨⟨hn1, hnN⟩, q, rfl⟩ := hn
        rw [Nat.mul_div_cancel_left q (by positivity)]
        refine ⟨?_, ?_⟩
        · by_contra hq0; have : q = 0 := by omega
          subst this; simp at hn1
        · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hnN)
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_filter, Finset.mem_coe] at hn₁ hn₂
        dsimp only at heq
        have h1 := Nat.mul_div_cancel' hn₁.2
        have h2 := Nat.mul_div_cancel' hn₂.2
        rw [← h1, ← h2, heq]
    have hnat : ((Finset.Icc 1 N).filter (fun n => m ^ 2 ∣ n)).card ≤ N / m ^ 2 := by
      simpa [Nat.card_Icc] using hbij
    have hreal : ((N / m ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / ((m : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self N (m ^ 2)
    exact (Nat.cast_le.mpr hnat).trans hreal
  have htel : ∀ a b : ℕ, 1 ≤ a →
      ∑ m ∈ Finset.Icc (a + 1) b, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
    intro a b ha
    have hle : ∑ m ∈ Finset.Icc (a + 1) b, (1 : ℝ) / ((m : ℝ) ^ 2) ≤
        ∑ m ∈ Finset.Icc (a + 1) b, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm2 : a + 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hcast]
      have hdiff : 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / (((m : ℝ) - 1) * (m : ℝ)) := by
        field_simp [hm_pos.ne', (show (m : ℝ) - 1 ≠ 0 by linarith)]
        ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    refine hle.trans ?_
    by_cases hab : a + 1 ≤ b
    · have hsum_tel : ∀ k : ℕ,
          ∑ m ∈ Finset.Icc (a + 1) (a + k), (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
          1 / (a : ℝ) - 1 / ((a + k : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ j ih =>
          have hIcc : Finset.Icc (a + 1) (a + (j + 1)) =
              insert (a + j + 1) (Finset.Icc (a + 1) (a + j)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : a + j + 1 ∉ Finset.Icc (a + 1) (a + j) := by simp
          rw [hIcc, Finset.sum_insert hnot, ih]
          have hsub : a + j + 1 - 1 = a + j := by omega
          rw [hsub]
          have : a + (j + 1) = a + j + 1 := by omega
          rw [this]; ring
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ b)
      rw [hsum_tel k]
      have : (0 : ℝ) ≤ 1 / ((a + k : ℕ) : ℝ) := by positivity
      linarith
    · have hemp : Finset.Icc (a + 1) b = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      positivity
  calc
    (S.card : ℝ)
      ≤ ∑ m ∈ Finset.Icc (K + 1) N, (((Finset.Icc 1 N).filter (fun n => m ^ 2 ∣ n)).card : ℝ) := by
        exact_mod_cast hcard_le
    _ ≤ ∑ m ∈ Finset.Icc (K + 1) N, (N : ℝ) / ((m : ℝ) ^ 2) :=
        Finset.sum_le_sum fun m hm => hpiece m (by have := (Finset.mem_Icc.mp hm).1; omega)
    _ = (N : ℝ) * ∑ m ∈ Finset.Icc (K + 1) N, (1 : ℝ) / ((m : ℝ) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ (N : ℝ) * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left (htel K N hK) (Nat.cast_nonneg N)
    _ = (N : ℝ) / (K : ℝ) := by ring

lemma liouville_trunc_dyadic_tail {K h : ℕ} (hK : 1 ≤ K) {X : ℝ} (hX : 1 ≤ X) :
    |(∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (n + h) : ℝ)) -
      (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ))| ≤
      2 * (4 * X + (h : ℝ)) / (K : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  let N : ℕ := ⌊2 * X⌋₊
  let S₁ := (Finset.Icc 1 N).filter (fun n => ∃ m : ℕ, K < m ∧ m ^ 2 ∣ n)
  let S₂ := (Finset.Icc 1 (N + h)).filter (fun n => ∃ m : ℕ, K < m ∧ m ^ 2 ∣ n)
  have hterm : ∀ n ∈ Finset.Ioc ⌊X⌋₊ N,
      |(ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (n + h) : ℝ) -
        (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)| ≤
      (if n ∈ S₁ then (2 : ℝ) else 0) + (if n + h ∈ S₂ then (2 : ℝ) else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := by
      have hfl : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hX)
      have := (Finset.mem_Ioc.mp hn).1
      omega
    have hnN : n ≤ N := (Finset.mem_Ioc.mp hn).2
    obtain ⟨m₁, hm₁0, hm₁d, htl1⟩ := truncLiouville_eq_ite_liouville K (by omega : 0 < n)
    obtain ⟨m₂, hm₂0, hm₂d, htl2⟩ := truncLiouville_eq_ite_liouville K (by omega : 0 < n + h)
    by_cases h1 : m₁ ≤ K
    · by_cases h2 : m₂ ≤ K
      · simp only [h1, h2, ↓reduceIte] at htl1 htl2
        rw [htl1, htl2, sub_self, abs_zero]
        split_ifs <;> norm_num
      · have hmem2 : n + h ∈ S₂ := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨m₂, by omega, hm₂d⟩⟩
        simp only [hmem2, ↓reduceIte]
        have hbd1 : |(ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (n + h) : ℝ)| = 1 := by
          rw [abs_mul, ArithmeticFunction.liouville_apply (by omega),
            ArithmeticFunction.liouville_apply (by omega)]
          push_cast; simp [abs_pow]
        have hbd2 : |(truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)| ≤ 1 := by
          rw [abs_mul]
          have a1 := abs_truncLiouville_le_one K (by omega : 0 < n)
          have a2 := abs_truncLiouville_le_one K (by omega : 0 < n + h)
          nlinarith [abs_nonneg (truncLiouville K n : ℝ), abs_nonneg (truncLiouville K (n + h) : ℝ)]
        have htri := abs_sub ((ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (n + h) : ℝ))
          ((truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ))
        split_ifs <;> linarith
    · have hmem1 : n ∈ S₁ := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hn1, hnN⟩, ⟨m₁, by omega, hm₁d⟩⟩
      simp only [hmem1, ↓reduceIte]
      have hbd1 : |(ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (n + h) : ℝ)| = 1 := by
        rw [abs_mul, ArithmeticFunction.liouville_apply (by omega),
          ArithmeticFunction.liouville_apply (by omega)]
        push_cast; simp [abs_pow]
      have hbd2 : |(truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)| ≤ 1 := by
        rw [abs_mul]
        have a1 := abs_truncLiouville_le_one K (by omega : 0 < n)
        have a2 := abs_truncLiouville_le_one K (by omega : 0 < n + h)
        nlinarith [abs_nonneg (truncLiouville K n : ℝ), abs_nonneg (truncLiouville K (n + h) : ℝ)]
      have htri := abs_sub ((ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (n + h) : ℝ))
        ((truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ))
      split_ifs <;> linarith
  have hsum1 : ∑ n ∈ Finset.Ioc ⌊X⌋₊ N, (if n ∈ S₁ then (2 : ℝ) else 0) ≤ 2 * (S₁.card : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsub : Finset.Ioc ⌊X⌋₊ N ∩ S₁ ⊆ S₁ := Finset.inter_subset_right
    have := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)
    linarith
  have hsum2 : ∑ n ∈ Finset.Ioc ⌊X⌋₊ N, (if n + h ∈ S₂ then (2 : ℝ) else 0) ≤ 2 * (S₂.card : ℝ) := by
    have h1 : ∑ n ∈ Finset.Ioc ⌊X⌋₊ N, (if n + h ∈ S₂ then (2 : ℝ) else 0) =
        ∑ m ∈ (Finset.Ioc ⌊X⌋₊ N).image (· + h), (if m ∈ S₂ then (2 : ℝ) else 0) := by
      rw [Finset.sum_image]
      intro a _ b _ hab; dsimp only at hab; omega
    rw [h1, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsub : (Finset.Ioc ⌊X⌋₊ N).image (· + h) ∩ S₂ ⊆ S₂ := Finset.inter_subset_right
    have := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)
    linarith
  have hN_le : (N : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hS1 := card_sq_div_le N K hK
  have hS2 := card_sq_div_le (N + h) K hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  calc
    |∑ n ∈ Finset.Ioc ⌊X⌋₊ N,
        ((ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (n + h) : ℝ) -
          (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ))|
      ≤ ∑ n ∈ Finset.Ioc ⌊X⌋₊ N,
          |(ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (n + h) : ℝ) -
            (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Ioc ⌊X⌋₊ N,
          ((if n ∈ S₁ then (2 : ℝ) else 0) + (if n + h ∈ S₂ then (2 : ℝ) else 0)) :=
        Finset.sum_le_sum hterm
    _ = (∑ n ∈ Finset.Ioc ⌊X⌋₊ N, (if n ∈ S₁ then (2 : ℝ) else 0)) +
          (∑ n ∈ Finset.Ioc ⌊X⌋₊ N, (if n + h ∈ S₂ then (2 : ℝ) else 0)) :=
        Finset.sum_add_distrib
    _ ≤ 2 * (S₁.card : ℝ) + 2 * (S₂.card : ℝ) := by linarith
    _ ≤ 2 * ((N : ℝ) / (K : ℝ)) + 2 * (((N + h : ℕ) : ℝ) / (K : ℝ)) := by linarith
    _ ≤ 2 * (4 * X + (h : ℝ)) / (K : ℝ) := by
        push_cast
        rw [show 2 * ((N : ℝ) / (K : ℝ)) + 2 * (((N : ℝ) + (h : ℝ)) / (K : ℝ)) =
            2 * (2 * (N : ℝ) + (h : ℝ)) / (K : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hKpos.le

end

end GouChowla
