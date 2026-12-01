import Mathlib
import Main
import Conjectures.Cuts.Task7d8c4c70f1744c13a4165978

/-!
# Large-wheel two-shift floor (L-goldbach-cut-759995ea2af944e177ace407)

Route A assembly:
  major floor with explicit constant 1/144 (ported from the verified sibling)
  + minor one-sided floor at fixed scale δ = (1/144 - 1/1000)/2   [CORE A]
  + full-circle orthogonality identity                            [CORE B]
  + prime-power correction R ≥ r₂ - O(√n log²n)                   [CORE C]
  + CRT-injection product bound W·#U ≤ φ(W)²·gcdFactor(W.gcd N)
  + final arithmetic (gcdFactor ≥ 1).
GRH premise discharged by `import Main` (LFunction_eq_zero_re).
-/

open GoldbachTwoShift GoldbachMajorArc Finset MeasureTheory Complex Filter
open scoped BigOperators

namespace WheelFloor

noncomputable section

/-- Prime-log weight, matching the frozen `w`. -/
def w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

/-- Prime-log representation count, matching the frozen `R`. -/
def R (n : ℕ) : ℝ := ∑ p ∈ range (n + 1), w p * w (n - p)

/-- Admissible residues, matching the frozen `U`. -/
def U (W n : ℕ) : Finset ℕ :=
  (range W).filter (fun a => a.Coprime W ∧ (n + W - a).Coprime W)

/-- von Mangoldt weight (real). -/
def Λ (k : ℕ) : ℝ := ArithmeticFunction.vonMangoldt k

/-- Λ-weighted representation count at target `m`, cutoff `X ≥ m`. -/
def r2 (X m : ℕ) : ℝ := ∑ a ∈ range (X + 1), Λ a * Λ (m - a)

/-- The two-shift integrand at cutoff `X = N + W`. -/
def integrand (N W : ℕ) (t : ℝ) : ℂ :=
  mangoldtSum (N + W) t ^ 2 * (phase (-(N : ℝ) * t) + phase (-((N + W : ℕ) : ℝ) * t))

/-- Major region at the frozen parameters. -/
def major (N : ℕ) : Set ℝ := majorRegion (wheelCutoff N) (wheelWidth N)

/-! ### Explicit major-arc floor (constant 1/144)

Ported from the verified module `Conjectures.Cuts.Task7d8c4c70f1744c13a4165978`
(namespace `GoldbachTwoShift`), whose exported theorem packages the constant
existentially.  All helpers used here are public in that module; the argument is
reproduced so the constant is explicit in this file. -/

theorem uniform_actual_model_error' (hGRH : DirichletGRH) :
    ∀ᶠ N : ℕ in atTop, ∀ W m : ℕ, 2 ≤ W → W ^ 12 ≤ N →
      ‖(∫ t in (0 : ℝ)..1, (major N).indicator (actualOnArc (N + W) m) t) -
        ∑ q ∈ Finset.Icc 1 (wheelCutoff N), ∑ a ∈ centers q,
          ∫ β in clippedLeft (wheelWidth N) q a..clippedRight (wheelWidth N) q a,
            modelOnCell (N + W) m q a β‖ ≤ (N : ℝ) / 288 := by
  obtain ⟨C, hC, hArc⟩ := mangoldt_arc_approximation hGRH
  have hLargeC : 0 < 32640 * 288 * C := by positivity
  filter_upwards [wheel_width_eventually,
    eventual_log_envelope 10 hLargeC (by norm_num : (0 : ℝ) < 1 / 5)]
    with N hScale hBudget W m hW hWN
  obtain ⟨hN₂, hWidthLo, hSepScale⟩ := hScale
  let Q := wheelCutoff N
  let h := wheelWidth N
  let X := N + W
  let L := 1 + Real.log (N : ℝ)
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hWQ : W ≤ Q := wheel_le_cutoff (by omega) hWN
  have hQN : Q ≤ N := wheelCutoff_le N (by omega)
  have hQ : 1 ≤ Q := by omega
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hX : 2 ≤ X := by dsimp [X]; omega
  have hXU : (X : ℝ) ≤ 2 * N := by dsimp [X]; exact_mod_cast (show N + W ≤ 2 * N by omega)
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hXpos : 0 < (X : ℝ) := by linarith
  have hh : 0 ≤ h := (show 0 ≤ 1 / (N : ℝ) by positivity).trans hWidthLo
  have hsep : 2 * h * (Q : ℝ) ^ 2 < 1 := hSepScale.trans_lt (by norm_num)
  have hℓ : 1 ≤ L := by unfold L; linarith [Real.log_nonneg hN₁]
  have hLog4 : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have hsqrt : Real.sqrt (X : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have hxx : (Real.sqrt (X : ℝ)) ^ 2 ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hXpos.le, mul_pow, Real.sq_sqrt hNpos.le]
      linarith
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 hxx
  let E := 544 * C * (Q : ℝ) * Real.sqrt (N : ℝ) * L ^ 6
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hLog4pow : Real.log (N : ℝ) ^ 4 ≤ L ^ 4 :=
    pow_le_pow_left₀ (Real.log_nonneg hN₁) (by unfold L; linarith) _
  have hConstPi : (2 * Real.pi : ℝ) ≤ 8 := by linarith [Real.pi_lt_four]
  have hAmplification : 1 + 2 * Real.pi * (X : ℝ) * h ≤ 17 * L ^ 4 := by
    have hL4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ hℓ
    have hWidth : (X : ℝ) * h ≤ 2 * Real.log (N : ℝ) ^ 4 := by
      unfold h wheelWidth
      rw [← mul_div_assoc, div_le_iff₀ hNpos]
      nlinarith only [mul_le_mul_of_nonneg_right hXU (show 0 ≤ Real.log (N : ℝ) ^ 4 by positivity)]
    have hp : 2 * Real.pi * ((X : ℝ) * h) ≤ 8 * (2 * Real.log (N : ℝ) ^ 4) :=
      mul_le_mul hConstPi hWidth (mul_nonneg hXpos.le hh) (by norm_num)
    linarith only [hLog4pow, hL4, hp]
  have hError (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) (a : ℕ) (_ha : a ∈ centers q)
      (β : ℝ) (hβ : |β| ≤ h) :
      ‖mangoldtSum X (rationalCenter q a + β) - unitMean q a * kernel X β‖ ≤ E := by
    obtain ⟨hq₀, hqQ⟩ := Finset.mem_Icc.mp hq
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq₀
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq₀
    have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have hqN : (q : ℝ) ≤ N := by exact_mod_cast hqQ.trans hQN
    have hLq : 1 + Real.log (2 * (q : ℝ) * X) ≤ 4 * L := by
      have ha : 2 * (q : ℝ) * (X : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by
        calc
          _ ≤ 2 * (N : ℝ) * (2 * N) := by gcongr
          _ = _ := by ring
      have hl := Real.log_le_log (by positivity : 0 < 2 * (q : ℝ) * X) ha
      rw [Real.log_mul (by norm_num) (by positivity : (N : ℝ) ^ 2 ≠ 0), Real.log_pow] at hl
      norm_num only [Nat.cast_ofNat] at hl
      unfold L
      linarith only [hl, hLog4, Real.log_nonneg hN₁]
    have hLq₀ : 0 ≤ 1 + Real.log (2 * (q : ℝ) * X) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (q : ℝ) * X by nlinarith)]
    have hScaleQ : progressionScale X q ≤ (2 * Real.sqrt (N : ℝ)) * (4 * L) ^ 2 := by
      unfold progressionScale
      exact mul_le_mul hsqrt (pow_le_pow_left₀ hLq₀ hLq 2) (sq_nonneg _) (by positivity)
    have hScaleQ₀ : 0 ≤ progressionScale X q := by unfold progressionScale; positivity
    have hm : 1 + 2 * Real.pi * (X : ℝ) * |β| ≤ 17 * L ^ 4 := by
      refine le_trans ?_ hAmplification
      gcongr
    have hArc' := hArc X q a hX hq₀ β
    refine hArc'.trans ?_
    calc
      _ ≤ C * (Q : ℝ) * ((2 * Real.sqrt (N : ℝ)) * (4 * L) ^ 2) * (17 * L ^ 4) := by
        gcongr
      _ = _ := by unfold E; ring
  have hBound (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) (a : ℕ) (_ha : a ∈ centers q)
      (β : ℝ) (_hβ : |β| ≤ h) :
      ‖mangoldtSum X (rationalCenter q a + β)‖ + ‖unitMean q a * kernel X β‖ ≤ 15 * (N : ℝ) := by
    have hq₀ : 0 < q := (Finset.mem_Icc.mp hq).1
    have h₁ := mangoldtSum_linear_bound X (rationalCenter q a + β)
    have h₂ : ‖unitMean q a * kernel X β‖ ≤ (X : ℝ) + 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (unitMean_norm_le hq₀ a)).trans (kernel_bound X β)
    nlinarith only [h₁, h₂, hN₁, hXU, mul_le_mul_of_nonneg_right hLog4 hXpos.le]
  have hCompare := norm_actual_sub_model hQ hh hsep hE (show 0 ≤ 15 * (N : ℝ) by positivity)
    X m hError hBound
  refine hCompare.trans ?_
  have hQ3 : (Q : ℝ) ^ 3 ≤ (N : ℝ) ^ (3 / 10 : ℝ) := by simpa using wheelCutoff_pow N 3
  have hPower : (Q : ℝ) ^ 3 * Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (4 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    refine (mul_le_mul_of_nonneg_right hQ3 (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hNpos]
    norm_num
  have hBudget' : (32640 * 288 * C) * L ^ 10 ≤ (N : ℝ) ^ (1 / 5 : ℝ) := hBudget
  have hRpow : (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_add hNpos]
    norm_num
  have hBudget'' := mul_le_mul_of_nonneg_right hBudget' (by positivity : 0 ≤ (N : ℝ) ^ (4 / 5 : ℝ))
  rw [hRpow] at hBudget''
  calc
    _ = 32640 * C * ((Q : ℝ) ^ 3 * Real.sqrt N) * (Real.log (N : ℝ) ^ 4 * L ^ 6) := by
      dsimp only [h, E, wheelWidth]
      field_simp <;> ring
    _ ≤ 32640 * C * ((N : ℝ) ^ (4 / 5 : ℝ)) * (L ^ 4 * L ^ 6) := by
      gcongr
    _ ≤ _ := by
      rw [← pow_add]
      norm_num only [Nat.reduceAdd]
      nlinarith only [hBudget'']

theorem major_floor_144 (hGRH : DirichletGRH) :
    ∃ N₀ : ℕ, ∀ N W : ℕ, N₀ ≤ N → Even N → 2 ≤ W → Even W → Squarefree W → W ^ 12 ≤ N →
      (1 / 144 : ℝ) * (N : ℝ) * gcdFactor (W.gcd N) ≤
        (∫ t in (0 : ℝ)..1, (major N).indicator (integrand N W) t).re := by
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp ((uniform_actual_model_error' hGRH).and wheel_width_eventually)
  refine ⟨N₀, ?_⟩
  intro N W hN hn hW hw _hsq hWN
  obtain ⟨hCompare, hScale⟩ := hN₀ N hN
  obtain ⟨hN₂, hWidthLo, hSepScale⟩ := hScale
  let X := N + W
  let Q := wheelCutoff N
  let h := wheelWidth N
  let d := W.gcd N
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hX : 0 < X := by dsimp [X]; omega
  have hX' : 0 < (X : ℝ) := by exact_mod_cast hX
  have hXn : N ≤ X := Nat.le_add_right N W
  have hd : 0 < d := Nat.gcd_pos_of_pos_right W (by omega)
  have hdN : d ∣ N := Nat.gcd_dvd_right W N
  have hdW : d ∣ W := Nat.gcd_dvd_left W N
  have hdX : d ∣ X := dvd_add hdN hdW
  have hWQ : W ≤ Q := wheel_le_cutoff (by omega) hWN
  have hQ : 1 ≤ Q := by omega
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hdQ : d ≤ Q := (Nat.le_of_dvd (by omega : 0 < W) hdW).trans hWQ
  have hh : 0 ≤ h := (show 0 ≤ 1 / (N : ℝ) by positivity).trans hWidthLo
  have hsep : 2 * h * (Q : ℝ) ^ 2 < 1 := hSepScale.trans_lt (by norm_num)
  have hMin : 1 / (6 * (X : ℝ)) ≤ h :=
    (one_div_le_one_div_of_le hN' (by exact_mod_cast (show N ≤ 6 * X by omega))).trans hWidthLo
  have hWsmall : (W : ℝ) * h ≤ 1 / 6 := by
    have hWQ' : (W : ℝ) ≤ Q := by exact_mod_cast hWQ
    have hq2 : (Q : ℝ) ≤ (Q : ℝ) ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hQ') (show 0 ≤ (Q : ℝ) by positivity)]
    have hmul : (W : ℝ) * h ≤ (Q : ℝ) ^ 2 * h :=
      mul_le_mul_of_nonneg_right (hWQ'.trans hq2) hh
    linarith only [hmul, hSepScale, mul_nonneg (sq_nonneg (Q : ℝ)) hh]
  have hGcd := gcdFactor_one_le d
  have hOne (m : ℕ) (hm : m ≤ X) (hEven : Even m) (hdm : d ∣ m)
      (hShift : ((X : ℝ) - m) * h ≤ 1 / 6) :
      ((N : ℝ) * gcdFactor d) / 288 ≤
        (∫ t in (0 : ℝ)..1, (major N).indicator (actualOnArc X m) t).re := by
    let a := ∫ t in (0 : ℝ)..1, (major N).indicator (actualOnArc X m) t
    let b := ∑ q ∈ Finset.Icc 1 Q, ∑ j ∈ centers q,
      ∫ β in clippedLeft h q j..clippedRight h q j, modelOnCell X m q j β
    have hA : (X : ℝ) * gcdFactor d / 144 ≤ b.re :=
      model_sum_lower hX hm hEven hd hdm hdQ h hh hsep hMin hShift
    have hE : ‖a - b‖ ≤ (N : ℝ) / 288 := hCompare W m hW hWN
    have hDiff : (b - a).re ≤ (N : ℝ) / 288 :=
      (Complex.re_le_norm (b - a)).trans (by rwa [norm_sub_rev])
    rw [Complex.sub_re] at hDiff
    have hGpos : 0 ≤ gcdFactor d := by linarith
    have hNX : (N : ℝ) ≤ X := by exact_mod_cast hXn
    change _ ≤ a.re
    nlinarith only [hA, hDiff, mul_le_mul_of_nonneg_right hNX hGpos,
      mul_le_mul_of_nonneg_left hGcd hN'.le]
  have hLeft := hOne N hXn hn hdN (by simpa [X] using hWsmall)
  have hRight := hOne X le_rfl (hn.add hw) hdX (by simp)
  have hadd (t : ℝ) : mangoldtSum X t ^ 2 *
      (phase (-(N : ℝ) * t) + phase (-(X : ℝ) * t)) = actualOnArc X N t + actualOnArc X X t := by
    rw [mul_add, actualOnArc, actualOnArc]
  change (1 / 144 : ℝ) * (N : ℝ) * gcdFactor d ≤
    (∫ t in (0 : ℝ)..1, (major N).indicator (fun t => mangoldtSum X t ^ 2 *
      (phase (-(N : ℝ) * t) + phase (-(X : ℝ) * t))) t).re
  have hSum : (major N).indicator (fun t => mangoldtSum X t ^ 2 *
      (phase (-(N : ℝ) * t) + phase (-(X : ℝ) * t))) =
      fun t => (major N).indicator (actualOnArc X N) t +
        (major N).indicator (actualOnArc X X) t := by
    funext t
    by_cases ht : t ∈ major N
    · simpa only [Set.indicator_of_mem ht] using hadd t
    · simp [ht]
  rw [hSum]
  have hs := majorRegion_measurable Q h
  have hI (m : ℕ) : IntervalIntegrable ((major N).indicator (actualOnArc X m)) volume 0 1 :=
    ⟨((actualOnArc_continuous X m).intervalIntegrable 0 1).1.indicator hs,
      ((actualOnArc_continuous X m).intervalIntegrable 0 1).2.indicator hs⟩
  rw [intervalIntegral.integral_add (hI N) (hI X), Complex.add_re]
  linarith only [hLeft, hRight]

/-! ### Core B: full-circle identity (orthogonality)

Orthogonality lemmas ported from the verified b1-b1 dossier (`B1B1Port`). -/

theorem integral_phase_int (k : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((k : ℝ) * t)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [phase]
  · have hc : ((2 * Real.pi * Complex.I) * (k : ℂ)) ≠ 0 := by
      apply mul_ne_zero
      · exact mul_ne_zero (by norm_num) Complex.I_ne_zero
      · exact_mod_cast hk
    rw [if_neg hk]
    have hcongr : ∀ t : ℝ,
        phase ((k : ℝ) * t) = Complex.exp (((2 * Real.pi * Complex.I) * (k : ℂ)) * (t : ℂ)) := by
      intro t
      unfold phase
      congr 1
      push_cast
      ring
    simp_rw [hcongr]
    rw [integral_exp_mul_complex hc]
    have htop : Complex.exp (((2 * Real.pi * Complex.I) * (k : ℂ)) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show ((2 * Real.pi * Complex.I) * (k : ℂ)) * ((1 : ℝ) : ℂ)
          = (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hbot : Complex.exp (((2 * Real.pi * Complex.I) * (k : ℂ)) * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [htop, hbot, sub_self, zero_div]

theorem integral_phase_mul_neg (a m : ℕ) :
    (∫ t in (0 : ℝ)..1, phase ((a : ℝ) * t) * phase (-(m : ℝ) * t)) =
      if a = m then 1 else 0 := by
  have hcomb : ∀ t : ℝ, phase ((a : ℝ) * t) * phase (-(m : ℝ) * t) =
      phase ((((a : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) := by
    intro t
    rw [← phase_additive]
    congr 1
    push_cast
    ring
  simp_rw [hcomb, integral_phase_int]
  by_cases hab : a = m
  · simp [hab]
  · rw [if_neg hab]
    have hne : ((a : ℤ) - (m : ℤ) : ℤ) ≠ 0 := by
      intro h
      apply hab
      exact_mod_cast (sub_eq_zero.mp h)
    simp [hne]

theorem continuous_phase' : Continuous phase := by
  show Continuous (fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
  continuity

theorem full_circle_identity (N W : ℕ) :
    (∫ t in (0 : ℝ)..1, integrand N W t) =
      (r2 (N + W) N : ℂ) + (r2 (N + W) (N + W) : ℂ) := by
  let X := N + W
  have hph (c : ℝ) : Continuous (fun t : ℝ => phase (c * t)) :=
    continuous_phase'.comp (continuous_const.mul continuous_id)
  have hC (a b : ℕ) : Continuous (fun t : ℝ =>
      phase ((a : ℝ) * t) * phase ((b : ℝ) * t) *
        (phase (-(N : ℝ) * t) + phase (-(X : ℝ) * t))) :=
    ((hph _).mul (hph _)).mul ((hph _).add (hph _))
  have hC' (a b m : ℕ) : Continuous (fun t : ℝ =>
      phase ((a : ℝ) * t) * phase ((b : ℝ) * t) * phase (-(m : ℝ) * t)) :=
    ((hph _).mul (hph _)).mul (hph _)
  have hpoint (t : ℝ) : integrand N W t =
      ∑ a ∈ range (X + 1), ∑ b ∈ range (X + 1),
        ((Λ a * Λ b : ℝ) : ℂ) *
          (phase ((a : ℝ) * t) * phase ((b : ℝ) * t) *
            (phase (-(N : ℝ) * t) + phase (-(X : ℝ) * t))) := by
    simp only [integrand, mangoldtSum, Λ, X, pow_two]
    rw [Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    push_cast
    ring
  have hcomb (a b m : ℕ) (t : ℝ) :
      phase ((a : ℝ) * t) * phase ((b : ℝ) * t) * phase (-(m : ℝ) * t) =
        phase ((((a : ℤ) + (b : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) := by
    rw [← phase_additive, ← phase_additive]
    congr 1
    push_cast
    ring
  have hcollapse (m : ℕ) (hm : m ≤ X) :
      (∑ a ∈ range (X + 1), ∑ b ∈ range (X + 1),
        ((Λ a * Λ b : ℝ) : ℂ) * (if a + b = m then 1 else 0)) = (r2 X m : ℂ) := by
    have hin (a : ℕ) :
        (∑ b ∈ range (X + 1), ((Λ a * Λ b : ℝ) : ℂ) * (if a + b = m then 1 else 0)) =
          (Λ a : ℂ) * (if a ≤ m then (Λ (m - a) : ℂ) else 0) := by
      by_cases ham : a ≤ m
      · have hfilter : (range (X + 1)).filter (fun b => a + b = m) = {m - a} := by
          ext b
          simp only [mem_filter, mem_range, mem_singleton]
          constructor <;> intro h <;> omega
        calc (∑ b ∈ range (X + 1), ((Λ a * Λ b : ℝ) : ℂ) * (if a + b = m then 1 else 0))
          _ = ∑ b ∈ (range (X + 1)).filter (fun b => a + b = m), ((Λ a * Λ b : ℝ) : ℂ) := by
            simp_rw [mul_ite, mul_one, mul_zero]
            rw [← Finset.sum_filter]
          _ = ((Λ a * Λ (m - a) : ℝ) : ℂ) := by rw [hfilter]; simp
          _ = (Λ a : ℂ) * (if a ≤ m then (Λ (m - a) : ℂ) else 0) := by simp [ham]
      · have hz : ∀ b : ℕ, (if a + b = m then (1 : ℂ) else 0) = 0 := by
          intro b
          rw [if_neg (by omega)]
        simp_rw [hz, mul_zero, Finset.sum_const_zero, ham, ite_false, mul_zero]
    calc (∑ a ∈ range (X + 1), ∑ b ∈ range (X + 1),
        ((Λ a * Λ b : ℝ) : ℂ) * (if a + b = m then 1 else 0))
      _ = ∑ a ∈ range (X + 1), (Λ a : ℂ) * (if a ≤ m then (Λ (m - a) : ℂ) else 0) := by
        apply Finset.sum_congr rfl; intro a _; exact hin a
      _ = ∑ a ∈ range (X + 1), ((Λ a * Λ (m - a) : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl; intro a _
        by_cases ham : a ≤ m
        · simp [ham]
        · have h0 : Λ (m - a) = 0 := by
            have hma : m - a = 0 := by omega
            rw [hma]
            show Λ 0 = 0
            rw [Λ, ArithmeticFunction.vonMangoldt_eq_zero_iff]
            exact not_isPrimePow_zero
          simp [ham, h0]
      _ = (r2 X m : ℂ) := by simp only [r2, Λ]; push_cast; rfl
  calc (∫ t in (0 : ℝ)..1, integrand N W t)
    _ = ∑ a ∈ range (X + 1), ∑ b ∈ range (X + 1), ((Λ a * Λ b : ℝ) : ℂ) *
        (∫ t in (0 : ℝ)..1, phase ((a : ℝ) * t) * phase ((b : ℝ) * t) *
          (phase (-(N : ℝ) * t) + phase (-(X : ℝ) * t))) := by
      simp_rw [hpoint]
      rw [intervalIntegral.integral_finsetSum
        (fun a _ => (by continuity : Continuous (fun t : ℝ => ∑ b ∈ range (X + 1),
          ((Λ a * Λ b : ℝ) : ℂ) * (phase ((a : ℝ) * t) * phase ((b : ℝ) * t) *
            (phase (-(N : ℝ) * t) + phase (-(X : ℝ) * t))))).intervalIntegrable 0 1)]
      apply Finset.sum_congr rfl; intro a _
      rw [intervalIntegral.integral_finsetSum
        (fun b _ => ((hC a b).const_mul _).intervalIntegrable 0 1)]
      apply Finset.sum_congr rfl; intro b _
      rw [intervalIntegral.integral_const_mul]
    _ = ∑ a ∈ range (X + 1), ∑ b ∈ range (X + 1), ((Λ a * Λ b : ℝ) : ℂ) *
        ((if a + b = N then (1 : ℂ) else 0) + (if a + b = X then (1 : ℂ) else 0)) := by
      have hinterm (a b m : ℕ) :
          (∫ t in (0 : ℝ)..1, phase ((a : ℝ) * t) * phase ((b : ℝ) * t) *
            phase (-(m : ℝ) * t)) = if a + b = m then 1 else 0 := by
        simp_rw [hcomb, integral_phase_int]
        by_cases h : a + b = m <;>
          simp [h, show ((a : ℤ) + (b : ℤ) - (m : ℤ) = 0) ↔ a + b = m by omega]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      have hsplit : (∫ t in (0 : ℝ)..1, phase ((a : ℝ) * t) * phase ((b : ℝ) * t) *
          (phase (-(N : ℝ) * t) + phase (-(X : ℝ) * t))) =
          (∫ t in (0 : ℝ)..1, phase ((a : ℝ) * t) * phase ((b : ℝ) * t) * phase (-(N : ℝ) * t)) +
          (∫ t in (0 : ℝ)..1, phase ((a : ℝ) * t) * phase ((b : ℝ) * t) * phase (-(X : ℝ) * t)) := by
        have hfun : (fun t => phase ((a : ℝ) * t) * phase ((b : ℝ) * t) *
            (phase (-(N : ℝ) * t) + phase (-(X : ℝ) * t))) =
            (fun t => phase ((a : ℝ) * t) * phase ((b : ℝ) * t) * phase (-(N : ℝ) * t) +
              phase ((a : ℝ) * t) * phase ((b : ℝ) * t) * phase (-(X : ℝ) * t)) := by
          funext t
          ring
        rw [hfun, intervalIntegral.integral_add
          ((hC' a b N).intervalIntegrable 0 1) ((hC' a b X).intervalIntegrable 0 1)]
      rw [hsplit, hinterm a b N, hinterm a b X]
    _ = (∑ a ∈ range (X + 1), ∑ b ∈ range (X + 1),
        ((Λ a * Λ b : ℝ) : ℂ) * (if a + b = N then 1 else 0)) +
      (∑ a ∈ range (X + 1), ∑ b ∈ range (X + 1),
        ((Λ a * Λ b : ℝ) : ℂ) * (if a + b = X then 1 else 0)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    _ = (r2 (N + W) N : ℂ) + (r2 (N + W) (N + W) : ℂ) := by
      rw [hcollapse N (Nat.le_add_right N W), hcollapse X le_rfl]

/-! ### Core C: prime-power correction -/

/-- δ = (1/144 - 1/1000)/2 ≈ 0.00297 -/
def δ : ℝ := (1 / 144 - 1 / 1000) / 2

theorem delta_pos : 0 < δ := by norm_num [δ]

theorem log_natCast_nonneg (m : ℕ) : 0 ≤ Real.log (m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast h)

theorem w_le_Λ (k : ℕ) : w k ≤ Λ k := by
  simp only [w, Λ]
  split_ifs with hp
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem Λ_le_log_self (k : ℕ) : Λ k ≤ Real.log (k : ℝ) + 1 := by
  rw [Λ, ArithmeticFunction.vonMangoldt_apply]
  split_ifs with hpp
  · have hk0 : 0 < k := by
      apply Nat.pos_of_ne_zero
      intro h; subst h; exact not_isPrimePow_zero hpp
    have hle : (Nat.minFac k : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.minFac_le hk0
    have hlog : Real.log (Nat.minFac k : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by exact_mod_cast Nat.minFac_pos k) hle
    linarith
  · linarith [log_natCast_nonneg k]

theorem Λ_le_log_add_one (k m : ℕ) (hkm : k ≤ m) : Λ k ≤ Real.log (m : ℝ) + 1 := by
  have h₁ := Λ_le_log_self k
  by_cases hk : k = 0
  · have hΛ0 : Λ 0 = 0 := by
      rw [Λ, ArithmeticFunction.vonMangoldt_eq_zero_iff]
      exact not_isPrimePow_zero
    simp [hk, hΛ0]
    linarith [log_natCast_nonneg m]
  · have hlog : Real.log (k : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hkm)
    linarith

theorem r2_sub_R_le_psi_theta (X m : ℕ) (hm : m ≤ X) :
    r2 X m - R m ≤
      2 * (Real.log (m : ℝ) + 1) * (Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)) := by
  have hr2 : r2 X m = ∑ a ∈ range (m + 1), Λ a * Λ (m - a) := by
    simp only [r2]
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ X + 1)]
    have hz : ∑ a ∈ Ico (m + 1) (X + 1), Λ a * Λ (m - a) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have hma : m - a = 0 := by simp only [mem_Ico] at ha; omega
      have hΛ0 : Λ 0 = 0 := by
        rw [Λ, ArithmeticFunction.vonMangoldt_eq_zero_iff]
        exact not_isPrimePow_zero
      simp [hma, hΛ0]
    rw [hz, add_zero]
  rw [hr2]
  simp only [R]
  rw [← Finset.sum_sub_distrib]
  have hpt (a : ℕ) (ha : a ∈ range (m + 1)) :
      Λ a * Λ (m - a) - w a * w (m - a) ≤
        (Λ a - w a) * (Real.log (m : ℝ) + 1) +
          (Λ (m - a) - w (m - a)) * (Real.log (m : ℝ) + 1) := by
    have ham : a ≤ m := by simp only [mem_range] at ha; omega
    have hΛma := Λ_le_log_add_one (m - a) m (by omega)
    have hwa : w a ≤ Λ a := w_le_Λ a
    have hwma : w (m - a) ≤ Λ (m - a) := w_le_Λ (m - a)
    have hwm : w a ≤ Real.log (m : ℝ) + 1 := by linarith [Λ_le_log_add_one a m ham]
    have hid : Λ a * Λ (m - a) - w a * w (m - a) =
        (Λ a - w a) * Λ (m - a) + w a * (Λ (m - a) - w (m - a)) := by ring
    rw [hid]
    have h1 : (Λ a - w a) * Λ (m - a) ≤ (Λ a - w a) * (Real.log (m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hΛma (sub_nonneg.mpr hwa)
    have h2 : w a * (Λ (m - a) - w (m - a)) ≤
        (Real.log (m : ℝ) + 1) * (Λ (m - a) - w (m - a)) :=
      mul_le_mul_of_nonneg_right hwm (sub_nonneg.mpr hwma)
    linarith
  calc (∑ a ∈ range (m + 1), (Λ a * Λ (m - a) - w a * w (m - a)))
    _ ≤ ∑ a ∈ range (m + 1), ((Λ a - w a) * (Real.log (m : ℝ) + 1) +
        (Λ (m - a) - w (m - a)) * (Real.log (m : ℝ) + 1)) := Finset.sum_le_sum hpt
    _ = (Real.log (m : ℝ) + 1) * ((∑ a ∈ range (m + 1), (Λ a - w a)) +
        ∑ a ∈ range (m + 1), (Λ (m - a) - w (m - a))) := by
      simp_rw [← add_mul]
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      ring
    _ = (Real.log (m : ℝ) + 1) * (2 * (∑ k ∈ range (m + 1), (Λ k - w k))) := by
      have hrefl : (∑ a ∈ range (m + 1), (Λ (m - a) - w (m - a))) =
          ∑ k ∈ range (m + 1), (Λ k - w k) := by
        have h := Finset.sum_range_reflect (fun k => Λ k - w k) (m + 1)
        have h' : (∑ a ∈ range (m + 1), (Λ (m - a) - w (m - a))) =
            ∑ j ∈ range (m + 1), (Λ (m + 1 - 1 - j) - w (m + 1 - 1 - j)) := by
          simp only [show m + 1 - 1 = m by omega]
        exact h'.trans h
      rw [hrefl]
      ring
    _ = 2 * (Real.log (m : ℝ) + 1) *
        (Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)) := by
      have hpsi : Chebyshev.psi (m : ℝ) = ∑ k ∈ range (m + 1), Λ k := by
        rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
        rw [show Finset.Icc 0 m = Finset.range (m + 1) from by ext k; simp]
        rfl
      have htheta : Chebyshev.theta (m : ℝ) = ∑ k ∈ range (m + 1), w k := by
        rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range,
          Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        simp [w]
      rw [hpsi, htheta, ← Finset.sum_sub_distrib]
      ring

/-- The total prime-power correction at both targets is eventually `≤ δ·N`. -/
theorem correction_budget :
    ∃ N₂ : ℕ, ∀ N W : ℕ, N₂ ≤ N → 2 ≤ W → W ^ 12 ≤ N →
      (r2 (N + W) N - R N) + (r2 (N + W) (N + W) - R (N + W)) ≤ δ * (N : ℝ) := by
  obtain ⟨A₀, hA₀⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let A := max 0 A₀
  have hA : 0 ≤ A := le_max_left ..
  have hψθ (x : ℝ) : Chebyshev.psi x - Chebyshev.theta x ≤ A * Real.sqrt x := by
    have h1 := hA₀ x
    have h2 : A₀ * Real.sqrt x ≤ A * Real.sqrt x :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    linarith
  have hδpos : 0 < δ := delta_pos
  have hCpos : 0 < 10 * A / δ + 1 := by
    have : 0 ≤ 10 * A / δ := div_nonneg (by positivity) hδpos.le
    linarith
  have henv := eventual_log_envelope (k := 1) (C := 10 * A / δ + 1) (r := 1 / 2)
    hCpos (by norm_num)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp henv
  refine ⟨max N₂ 16, ?_⟩
  intro N W hN hW hWN
  have hN2 : N₂ ≤ N := le_trans (le_max_left _ _) hN
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hbud := hN₂ N hN2
  simp only [pow_one] at hbud
  have hWle : W ≤ N := le_trans (Nat.le_self_pow (by omega) W) hWN
  have hNW : N + W ≤ 2 * N := by omega
  have hNpos : 0 < (N : ℝ) := by positivity
  have hsqrt : Real.sqrt ((N + W : ℕ) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have : ((N + W : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hNW
      nlinarith [Real.sq_sqrt (show 0 ≤ (N : ℝ) by positivity)]
  have hlog : Real.log ((N + W : ℕ) : ℝ) + 1 ≤ 2 * (Real.log (N : ℝ) + 1) := by
    have h1 : Real.log ((N + W : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hNW)
    have h2 : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) (by positivity)
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith [log_natCast_nonneg N]
  have hcN := r2_sub_R_le_psi_theta (N + W) N (Nat.le_add_right N W)
  have hcX := r2_sub_R_le_psi_theta (N + W) (N + W) le_rfl
  have hψN := hψθ (N : ℝ)
  have hψX := hψθ ((N + W : ℕ) : ℝ)
  have hnnN : 0 ≤ Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi _)
  have hnnX : 0 ≤ Chebyshev.psi ((N + W : ℕ) : ℝ) - Chebyshev.theta ((N + W : ℕ) : ℝ) :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi _)
  have h1 : r2 (N + W) N - R N ≤
      2 * (A * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1)) := by
    calc r2 (N + W) N - R N
      _ ≤ 2 * (Real.log (N : ℝ) + 1) *
          (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) := hcN
      _ ≤ 2 * (Real.log (N : ℝ) + 1) * (A * Real.sqrt (N : ℝ)) := by gcongr
      _ = _ := by ring
  have h2 : r2 (N + W) (N + W) - R (N + W) ≤
      8 * (A * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1)) := by
    calc r2 (N + W) (N + W) - R (N + W)
      _ ≤ 2 * (Real.log ((N + W : ℕ) : ℝ) + 1) *
          (Chebyshev.psi ((N + W : ℕ) : ℝ) - Chebyshev.theta ((N + W : ℕ) : ℝ)) := hcX
      _ ≤ 2 * (2 * (Real.log (N : ℝ) + 1)) *
          (A * Real.sqrt ((N + W : ℕ) : ℝ)) := by gcongr
      _ ≤ 2 * (2 * (Real.log (N : ℝ) + 1)) * (A * (2 * Real.sqrt (N : ℝ))) := by gcongr
      _ = _ := by ring
  have hsum : (r2 (N + W) N - R N) + (r2 (N + W) (N + W) - R (N + W)) ≤
      10 * (A * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1)) := by linarith
  have hb : (10 * A / δ + 1) * (Real.log (N : ℝ) + 1) ≤ Real.sqrt (N : ℝ) := by
    have h1 : (10 * A / δ + 1) * (1 + Real.log (N : ℝ)) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := hbud
    have h2 : (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (N : ℝ) := by rw [Real.sqrt_eq_rpow]
    rw [h2] at h1
    convert h1 using 1
    ring
  have hmul : 10 * A * (Real.log (N : ℝ) + 1) ≤ δ * Real.sqrt (N : ℝ) := by
    have hcoef : 10 * A ≤ δ * (10 * A / δ + 1) := by
      field_simp; linarith
    have hlognn : 0 ≤ Real.log (N : ℝ) + 1 := by linarith [log_natCast_nonneg N]
    calc 10 * A * (Real.log (N : ℝ) + 1)
      _ ≤ δ * (10 * A / δ + 1) * (Real.log (N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hcoef hlognn
      _ = δ * ((10 * A / δ + 1) * (Real.log (N : ℝ) + 1)) := by ring
      _ ≤ δ * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_left hb hδpos.le
  have hfinal : 10 * (A * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1)) ≤ δ * (N : ℝ) := by
    calc 10 * (A * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1))
      _ = Real.sqrt (N : ℝ) * (10 * A * (Real.log (N : ℝ) + 1)) := by ring
      _ ≤ Real.sqrt (N : ℝ) * (δ * Real.sqrt (N : ℝ)) := by gcongr
      _ = δ * (N : ℝ) := by
        rw [show Real.sqrt (N : ℝ) * (δ * Real.sqrt (N : ℝ)) =
            δ * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) by ring]
        rw [Real.mul_self_sqrt (by positivity)]
  linarith

/-! ### Product bound via CRT injection (no exact residue count needed) -/

theorem card_U_le_prod (W n : ℕ) (hW : 2 ≤ W) (hsq : Squarefree W) :
    ((U W n).card : ℝ) ≤ ∏ p ∈ W.primeFactors, (p - 1 - if p ∣ n then 0 else 1 : ℝ) := by
  let allowed (p : ℕ) : Finset ℕ := (range p).filter (fun r => r ≠ 0 ∧ r ≠ n % p)
  have hallowed (p : ℕ) (hp : p ∈ W.primeFactors) :
      (allowed p).card = p - 1 - if p ∣ n then 0 else 1 := by
    have hp2 : 2 ≤ p := Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp)
    by_cases hpn : p ∣ n
    · have hn0 : n % p = 0 := Nat.mod_eq_zero_of_dvd hpn
      have heq : allowed p = (range p).erase 0 := by
        ext r
        simp only [allowed, Finset.mem_filter, Finset.mem_range, Finset.mem_erase, hn0]
        constructor
        · rintro ⟨hlt, h0, _⟩; exact ⟨h0, hlt⟩
        · rintro ⟨h0, hlt⟩; exact ⟨hlt, h0, h0⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega))]
      simp only [card_range, hpn, ite_true]
      omega
    · have hn0 : n % p ≠ 0 := by intro h; exact hpn (Nat.dvd_of_mod_eq_zero h)
      have hnp : n % p < p := Nat.mod_lt n (by omega)
      have heq : allowed p = ((range p).erase 0).erase (n % p) := by
        ext r
        simp only [allowed, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
        constructor
        · rintro ⟨hlt, h0, hne⟩; exact ⟨hne, h0, hlt⟩
        · rintro ⟨hne, h0, hlt⟩; exact ⟨hlt, h0, hne⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hn0, Finset.mem_range.mpr hnp⟩),
        Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega))]
      simp only [card_range, hpn, ite_false]
  have hmem : ∀ a ∈ U W n, (fun (p : ℕ) (_ : p ∈ W.primeFactors) => a % p) ∈ Finset.pi W.primeFactors allowed := by
    intro a ha
    simp only [U, Finset.mem_filter, Finset.mem_range] at ha
    simp only [Finset.mem_pi]
    intro p hp
    simp only [allowed, Finset.mem_filter, Finset.mem_range]
    have hpW : p ∣ W := Nat.dvd_of_mem_primeFactors hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hcopa : Nat.Coprime a W := ha.2.1
    have hcopb : Nat.Coprime (n + W - a) W := ha.2.2
    have hlt : a % p < p := Nat.mod_lt a (Nat.Prime.pos (Nat.prime_of_mem_primeFactors hp))
    have hne0 : a % p ≠ 0 := by
      intro h
      have hpa : p ∣ a := Nat.dvd_of_mod_eq_zero h
      have hg : p ∣ Nat.gcd a W := Nat.dvd_gcd hpa hpW
      have hg1 : Nat.gcd a W = 1 := Nat.coprime_iff_gcd_eq_one.mp hcopa
      rw [hg1] at hg
      exact hprime.not_dvd_one hg
    have hnen : a % p ≠ n % p := by
      intro hres
      have hpd : p ∣ n + W - a := by
        have hz : (p : ℤ) ∣ (n : ℤ) + (W : ℤ) - (a : ℤ) := by
          have hpWz : (p : ℤ) ∣ (W : ℤ) := by exact_mod_cast hpW
          have hmod : ((n : ℤ) + (W : ℤ) - (a : ℤ)) % (p : ℤ) = 0 := by
            have ha' : (a : ℤ) % (p : ℤ) = (n : ℤ) % (p : ℤ) := by
              rw [← Int.natCast_emod, ← Int.natCast_emod, hres]
            have hw : (W : ℤ) % (p : ℤ) = 0 := Int.emod_eq_zero_of_dvd hpWz
            rw [Int.sub_emod, Int.add_emod, hw, ha']
            simp [Int.emod_emod]
          exact Int.dvd_of_emod_eq_zero hmod
        have heq : (n : ℤ) + (W : ℤ) - (a : ℤ) = ((n + W - a : ℕ) : ℤ) := by
          have : a ≤ n + W := by omega
          push_cast
          omega
        rw [heq] at hz
        exact_mod_cast hz
      have hg : p ∣ Nat.gcd (n + W - a) W := Nat.dvd_gcd hpd hpW
      have hg1 : Nat.gcd (n + W - a) W = 1 := Nat.coprime_iff_gcd_eq_one.mp hcopb
      rw [hg1] at hg
      exact hprime.not_dvd_one hg
    exact ⟨hlt, hne0, hnen⟩
  have hinj : Set.InjOn (fun a : ℕ => fun (p : ℕ) (_ : p ∈ W.primeFactors) => a % p) (U W n : Set ℕ) := by
    intro a ha b hb h
    simp only [Finset.mem_coe, U, Finset.mem_filter, Finset.mem_range] at ha hb
    have haW : a < W := ha.1
    have hbW : b < W := hb.1
    have hmod : ∀ p ∈ W.primeFactors, a ≡ b [MOD p] := by
      intro p hp
      rw [Nat.ModEq]
      exact congrFun (congrFun h p) hp
    have hcomb : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ W.primeFactors) →
        a ≡ b [MOD ∏ p ∈ s, p] := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, Nat.ModEq, Nat.mod_one]
      | insert p s hp ih =>
        have hps : ∀ q ∈ s, q ∈ W.primeFactors := by
          intro q hq; exact hs q (Finset.mem_insert_of_mem hq)
        have hmodp : a ≡ b [MOD p] := hmod p (hs p (Finset.mem_insert_self p s))
        have hmods : a ≡ b [MOD ∏ q ∈ s, q] := ih hps
        have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
          rw [Nat.coprime_prod_right_iff]
          intro q hq
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hs p (Finset.mem_insert_self p s))
          have hpq : q.Prime := Nat.prime_of_mem_primeFactors (hs q (Finset.mem_insert_of_mem hq))
          rw [Nat.coprime_primes hpp hpq]
          intro heq
          subst heq
          exact hp hq
        rw [Finset.prod_insert hp, ← Nat.Coprime.lcm_eq_mul hcop]
        exact Nat.mod_lcm hmodp hmods
    have hmodW : a ≡ b [MOD W] := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact hcomb W.primeFactors (by intro p hp; exact hp)
    exact Nat.ModEq.eq_of_lt_of_lt hmodW haW hbW
  have hcard : (U W n).card ≤ (Finset.pi W.primeFactors allowed).card := by
    have hsub : (U W n).image (fun a : ℕ => fun (p : ℕ) (_ : p ∈ W.primeFactors) => a % p) ⊆
        Finset.pi W.primeFactors allowed := by
      intro f hf
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
      exact hmem a ha
    calc (U W n).card
      _ = ((U W n).image (fun a : ℕ => fun (p : ℕ) (_ : p ∈ W.primeFactors) => a % p)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  rw [Finset.card_pi] at hcard
  calc ((U W n).card : ℝ)
    _ ≤ (∏ p ∈ W.primeFactors, (allowed p).card : ℝ) := by exact_mod_cast hcard
    _ = ∏ p ∈ W.primeFactors, ((allowed p).card : ℝ) := by push_cast; rfl
    _ = ∏ p ∈ W.primeFactors, (p - 1 - if p ∣ n then 0 else 1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp2 : 2 ≤ p := Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp)
      rw [hallowed p hp]
      have h1p : 1 ≤ p := by omega
      have h1p1 : 1 ≤ p - 1 := by omega
      split_ifs <;> simp [Nat.cast_sub, h1p, h1p1] <;> ring

theorem wheel_product_bound (W n : ℕ) (hW : 2 ≤ W) (hsq : Squarefree W) :
    (W : ℝ) * (U W n).card ≤ (W.totient : ℝ) ^ 2 * gcdFactor (W.gcd n) := by
  have h1 := card_U_le_prod W n hW hsq
  have hWprod : (W : ℝ) = ∏ p ∈ W.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    norm_cast
    exact (Nat.prod_primeFactors_of_squarefree hsq).symm
  have hφQ : (W.totient : ℚ) = ∏ p ∈ W.primeFactors, ((p : ℚ) - 1) := by
    rw [Nat.totient_eq_mul_prod_factors]
    have hWQ : (W : ℚ) = ∏ p ∈ W.primeFactors, (p : ℚ) := by
      rw [← Nat.cast_prod]
      norm_cast
      exact (Nat.prod_primeFactors_of_squarefree hsq).symm
    rw [hWQ, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : 2 ≤ p := Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp)
    field_simp
  have hφ : (W.totient : ℝ) = ∏ p ∈ W.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hφQ
    push_cast at this
    exact this
  have hpf : (W.gcd n).primeFactors = W.primeFactors.filter (· ∣ n) := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hpd, _⟩
      exact ⟨⟨hp, Nat.dvd_trans hpd (Nat.gcd_dvd_left W n),
        by have := Nat.gcd_pos_of_pos_left n (show 0 < W by omega); omega⟩,
        Nat.dvd_trans hpd (Nat.gcd_dvd_right W n)⟩
    · rintro ⟨⟨hp, hpW, _⟩, hpn⟩
      exact ⟨hp, Nat.dvd_gcd hpW hpn,
        by have := Nat.gcd_pos_of_pos_left n (show 0 < W by omega); omega⟩
  have hgf : gcdFactor (W.gcd n) =
      ∏ p ∈ W.primeFactors, (if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1) := by
    simp only [gcdFactor]
    rw [hpf, Finset.prod_filter]
  calc (W : ℝ) * (U W n).card
    _ ≤ (∏ p ∈ W.primeFactors, (p : ℝ)) *
        (∏ p ∈ W.primeFactors, (p - 1 - if p ∣ n then 0 else 1 : ℝ)) :=
      mul_le_mul hWprod.le h1 (by positivity) (by positivity)
    _ = ∏ p ∈ W.primeFactors,
        ((p : ℝ) * (p - 1 - if p ∣ n then 0 else 1)) := by rw [Finset.prod_mul_distrib]
    _ ≤ ∏ p ∈ W.primeFactors,
        (((p : ℝ) - 1) ^ 2 * (if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1)) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hp1R : (2 : ℝ) ≤ p := by
          exact_mod_cast (Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp))
        have hsub : (0 : ℝ) ≤ (p : ℝ) - 1 - if p ∣ n then 0 else 1 := by
          split_ifs <;> linarith
        exact mul_nonneg (by positivity) hsub
      · intro p hp
        have hp1R : (2 : ℝ) ≤ p := by
          exact_mod_cast (Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp))
        by_cases hpn : p ∣ n
        · simp [hpn]
          have hne : (p : ℝ) - 1 ≠ 0 := by linarith
          have hdiv : ((p : ℝ) - 1) ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) =
              ((p : ℝ) - 1) * p := by
            field_simp [hne]
          rw [hdiv]
          exact le_of_eq (by ring)
        · simp [hpn]
          nlinarith
    _ = (∏ p ∈ W.primeFactors, ((p : ℝ) - 1)) ^ 2 *
        ∏ p ∈ W.primeFactors, (if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1) := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_pow]
    _ = (W.totient : ℝ) ^ 2 * gcdFactor (W.gcd n) := by rw [hφ, hgf]

/-! ### Core A: minor-arc one-sided floor at fixed scale -/

theorem minor_floor :
    ∃ N₁ : ℕ, ∀ N W : ℕ, N₁ ≤ N → Even N → 2 ≤ W → Even W → Squarefree W → W ^ 12 ≤ N →
      -δ * (N : ℝ) ≤ (∫ t in (0 : ℝ)..1, (major N)ᶜ.indicator (integrand N W) t).re := by
  sorry

/-! ### Assembly -/

theorem major_minor_sum (N W : ℕ) :
    (∫ t in (0 : ℝ)..1, (major N).indicator (integrand N W) t) +
      (∫ t in (0 : ℝ)..1, (major N)ᶜ.indicator (integrand N W) t) =
    ∫ t in (0 : ℝ)..1, integrand N W t := by
  have hcont : Continuous (integrand N W) := by
    have heq : integrand N W =
        fun t => actualOnArc (N + W) N t + actualOnArc (N + W) (N + W) t := by
      funext t
      simp only [integrand, actualOnArc]
      ring
    rw [heq]
    exact (actualOnArc_continuous _ _).add (actualOnArc_continuous _ _)
  have hs : MeasurableSet (major N) := majorRegion_measurable _ _
  have hI1 : IntervalIntegrable ((major N).indicator (integrand N W)) volume 0 1 :=
    ⟨(hcont.intervalIntegrable 0 1).1.indicator hs, (hcont.intervalIntegrable 0 1).2.indicator hs⟩
  have hI2 : IntervalIntegrable ((major N)ᶜ.indicator (integrand N W)) volume 0 1 :=
    ⟨(hcont.intervalIntegrable 0 1).1.indicator hs.compl,
      (hcont.intervalIntegrable 0 1).2.indicator hs.compl⟩
  rw [← intervalIntegral.integral_add hI1 hI2]
  congr 1
  funext t
  by_cases ht : t ∈ major N
  · rw [Set.indicator_of_mem ht, Set.indicator_of_notMem (by simpa using ht)]
    simp
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_mem (by simpa using ht)]
    simp

theorem main_theorem :
    ∃ N₀ : ℕ, ∀ N W : ℕ, N₀ ≤ N → Even N → 2 ≤ W → Even W → Squarefree W →
      W ^ 12 ≤ N → (N : ℝ) ^ (1 / 24 : ℝ) ≤ (W : ℝ) →
      (1 / 1000 : ℝ) * (N : ℝ) * (W : ℝ) * ((U W N).card : ℝ) ≤
        (W.totient : ℝ) ^ 2 * (R N + R (N + W)) := by
  have hGRH : DirichletGRH := LFunction_eq_zero_re
  obtain ⟨N₀, hmaj⟩ := major_floor_144 hGRH
  obtain ⟨N₁, hminor⟩ := minor_floor
  obtain ⟨N₂, hcorr⟩ := correction_budget
  refine ⟨max N₀ (max N₁ N₂), ?_⟩
  intro N W hN hn hW hw hsq hWN _hlarge
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hfull := full_circle_identity N W
  have hsplit := major_minor_sum N W
  have hmaj' := hmaj N W hN0 hn hW hw hsq hWN
  have hmin := hminor N W hN1 hn hW hw hsq hWN
  have hcorr' := hcorr N W hN2 hW hWN
  have hprod := wheel_product_bound W N hW hsq
  have hg1 : 1 ≤ gcdFactor (W.gcd N) := gcdFactor_one_le _
  have hφ2 : 0 < (W.totient : ℝ) ^ 2 := by
    apply pow_pos; exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hNpos : 0 ≤ (N : ℝ) := by positivity
  -- real parts
  have hre : (∫ t in (0 : ℝ)..1, integrand N W t).re =
      r2 (N + W) N + r2 (N + W) (N + W) := by
    rw [hfull]
    simp
  have hsplitre : (∫ t in (0 : ℝ)..1, integrand N W t).re =
      (∫ t in (0 : ℝ)..1, (major N).indicator (integrand N W) t).re +
      (∫ t in (0 : ℝ)..1, (major N)ᶜ.indicator (integrand N W) t).re := by
    rw [← hsplit, Complex.add_re]
  have hRsum : R N + R (N + W) ≥
      (1 / 144 : ℝ) * (N : ℝ) * gcdFactor (W.gcd N) - 2 * δ * (N : ℝ) := by
    linarith [hmaj', hmin]
  have hgoal : (1 / 1000 : ℝ) * (N : ℝ) * (W : ℝ) * ((U W N).card : ℝ) ≤
      (1 / 1000 : ℝ) * (N : ℝ) * ((W.totient : ℝ) ^ 2 * gcdFactor (W.gcd N)) := by
    have hNW : 0 ≤ (N : ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (1 / 1000 : ℝ) * (N : ℝ) by positivity)
    linarith
  have hkey : (1 / 1000 : ℝ) * (N : ℝ) * ((W.totient : ℝ) ^ 2 * gcdFactor (W.gcd N)) ≤
      (W.totient : ℝ) ^ 2 *
        ((1 / 144 : ℝ) * (N : ℝ) * gcdFactor (W.gcd N) - 2 * δ * (N : ℝ)) := by
    have hδ : (1 / 144 - 1 / 1000 : ℝ) = 2 * δ := by norm_num [δ]
    have hgap : 0 ≤ (W.totient : ℝ) ^ 2 * (2 * δ * (N : ℝ)) * (gcdFactor (W.gcd N) - 1) := by
      apply mul_nonneg
      · positivity
      · exact sub_nonneg.mpr hg1
    have hid : (W.totient : ℝ) ^ 2 *
        ((1 / 144 : ℝ) * (N : ℝ) * gcdFactor (W.gcd N) - 2 * δ * (N : ℝ)) -
        (1 / 1000 : ℝ) * (N : ℝ) * ((W.totient : ℝ) ^ 2 * gcdFactor (W.gcd N)) =
        (W.totient : ℝ) ^ 2 * (2 * δ * (N : ℝ)) * (gcdFactor (W.gcd N) - 1) := by
      rw [show (1 / 144 : ℝ) = 1 / 1000 + 2 * δ by norm_num [δ]]
      ring
    linarith
  have hφmul : (W.totient : ℝ) ^ 2 *
      ((1 / 144 : ℝ) * (N : ℝ) * gcdFactor (W.gcd N) - 2 * δ * (N : ℝ)) ≤
      (W.totient : ℝ) ^ 2 * (R N + R (N + W)) :=
    mul_le_mul_of_nonneg_left hRsum (by positivity)
  linarith

end

end WheelFloor

/-- The frozen task statement. -/
theorem wheel_large_floor :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
      (0 : ℝ) < x4.re → x4.re < (1 : ℝ) →
      DirichletCharacter.LFunction x3 x4 = (0 : ℂ) → x4.re = (1 / 2 : ℝ)) →
    have x2 : ℕ → ℝ := fun (x2 : ℕ) => if Nat.Prime x2 then Real.log (↑x2) else (0 : ℝ);
    have x3 : ℕ → ℝ := fun (x3 : ℕ) =>
      ∑ x4 ∈ Finset.range (x3 + (1 : ℕ)), x2 x4 * x2 (x3 - x4);
    have x4 : ℕ → ℕ → Finset ℕ := fun (x4 x5 : ℕ) =>
      {x6 ∈ Finset.range x4 | x6.Coprime x4 ∧ (x5 + x4 - x6).Coprime x4};
    ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → Even x6 → (2 : ℕ) ≤ x7 → Even x7 → Squarefree x7 →
      x7 ^ (12 : ℕ) ≤ x6 → (↑x6 : ℝ) ^ (1 / 24 : ℝ) ≤ (↑x7 : ℝ) →
      (1 / 1000 : ℝ) * (↑x6 : ℝ) * (↑x7 : ℝ) * (↑(x4 x7 x6).card : ℝ) ≤
        (↑x7.totient : ℝ) ^ (2 : ℕ) * (x3 x6 + x3 (x6 + x7)) := by
  intro _
  exact WheelFloor.main_theorem
