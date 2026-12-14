import Conjectures.Tfc.Tf010.NearNewtonUniformRegularity
import Conjectures.Tfc.Tf010.Pgt2NearNewtonSharpMoments
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Pgt2NearNewtonUniformDensityCap

open TfcTf000.NearNewtonParameters TfcTf000.SolutionRegularity TfcTf000.NearNewtonUniformRegularity

/-!
The source Section 6 cap is obtained from the paid quantitative equation-test
estimate by a finite iteration of powers of the same original ground state.
The parameter window and every bound precede the choice of alpha and ground.
No radial witness, support bound, origin representative or new moment premise
is used. The literal source V-level Young recurrence is not asserted here.
-/

private theorem working_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ a b tau M : ℝ, 0 < a ∧ a < 2 ∧ 2 < b ∧ b < (N : ℝ) ∧
      b < ((N : ℝ) + 2) / 2 ∧ 0 < tau ∧ tau < a / (N : ℝ) ∧
      0 < M ∧ p < q ∧ 0 < (1 + tau) * q - 2 * p ∧
      ∀ alpha ∈ Icc a b,
        (nearParameters N p q alpha).IsAdmissible ∧
        ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
          massL2 u ≤ M ∧ localLq q u ≤ M := by
  obtain ⟨epsilon, lower, M, hEpsilon, hLower, hM, hBounds⟩ :=
    TfcTf000.Pgt2NearNewtonSharpMoments.ground_moment_bounds_window hN hp hq
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  let width : ℝ := min (epsilon / 2) (min (1 / 2) (((N : ℝ) - 2) / 4))
  have hWidth : 0 < width := by
    exact lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  have hWidthE : width ≤ epsilon / 2 := min_le_left _ _
  have hWidthOne : width ≤ 1 / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hWidthN : width ≤ ((N : ℝ) - 2) / 4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hWidthELt : width < epsilon := by linarith
  let a : ℝ := 2 - width
  let b : ℝ := 2 + width
  have ha : 0 < a := by dsimp [a]; linarith
  have ha2 : a < 2 := by dsimp [a]; linarith
  have hb2 : 2 < b := by dsimp [b]; linarith
  have hbN : b < (N : ℝ) := by dsimp [b]; linarith
  have hbFar : b < ((N : ℝ) + 2) / 2 := by dsimp [b]; linarith
  have hab : a ≤ b := by linarith
  have hFamily : ∀ alpha ∈ Icc a b,
      (nearParameters N p q alpha).IsAdmissible ∧
      ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
        massL2 u ≤ M ∧ localLq q u ≤ M := by
    intro alpha hAlpha
    have hAbs : |alpha - 2| ≤ width := by
      apply abs_le.mpr
      constructor <;> dsimp [a, b] at hAlpha <;> linarith [hAlpha.1, hAlpha.2]
    obtain ⟨hAdmissible, hGround⟩ := hBounds alpha (hAbs.trans_lt hWidthELt)
    refine ⟨hAdmissible, ?_⟩
    intro u hu
    have hMoments := hGround u hu
    exact ⟨hMoments.2.1, hMoments.2.2.2.1⟩
  have hpq : p < q := (hFamily 2 ⟨ha2.le, hb2.le⟩).1.q_gt_p
  have hq0 : 0 < q := by linarith
  have hAdmissibleA := (hFamily a ⟨le_rfl, hab⟩).1
  have hqa : 2 * (N : ℝ) * p / ((N : ℝ) + a) < q :=
    hAdmissibleA.2.2.2.2
  have hqMul : 2 * (N : ℝ) * p < q * ((N : ℝ) + a) :=
    (div_lt_iff₀ (by linarith : 0 < (N : ℝ) + a)).1 hqa
  have hqDiv : 2 * (N : ℝ) * p / q < (N : ℝ) + a :=
    (div_lt_iff₀ hq0).2 (by nlinarith)
  have hProduct : (2 * p / q) * (N : ℝ) = 2 * (N : ℝ) * p / q := by ring
  have hLoss : 2 * p / q - 1 < a / (N : ℝ) :=
    (lt_div_iff₀ hN0).2 (by nlinarith [hProduct, hqDiv])
  let L : ℝ := max 0 (2 * p / q - 1)
  have hL : L < a / (N : ℝ) :=
    max_lt_iff.mpr ⟨div_pos ha hN0, hLoss⟩
  have hL0 : 0 ≤ L := le_max_left _ _
  let tau : ℝ := (L + a / (N : ℝ)) / 2
  have hLTau : L < tau := by change L < (L + a / (N : ℝ)) / 2; linarith
  have hTauN : tau < a / (N : ℝ) := by
    change (L + a / (N : ℝ)) / 2 < a / (N : ℝ)
    linarith
  have hTau : 0 < tau := hL0.trans_lt hLTau
  have hLossTau : 2 * p / q - 1 < tau :=
    (le_max_right (0 : ℝ) (2 * p / q - 1)).trans_lt hLTau
  have hGain : 0 < (1 + tau) * q - 2 * p := by
    have hDiv : 2 * p / q < 1 + tau := by linarith
    have hMul : 2 * p < (1 + tau) * q := (div_lt_iff₀ hq0).1 hDiv
    linarith
  exact ⟨a, b, tau, M, ha, ha2, hb2, hbN, hbFar,
    hTau, hTauN, hM, hpq, hGain, hFamily⟩

private theorem density_local_eq {N : ℕ} (p r : ℝ) (u : Profile N) :
    localLq r (absPow p u) = localLq (p * r) u := by
  unfold localLq
  apply integral_congr_ae
  filter_upwards [] with x
  unfold absPow
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) p)]
  exact (Real.rpow_mul (abs_nonneg (u x)) p r).symm

private theorem local_moment_nonneg {N : ℕ} (r : ℝ) (u : Profile N) :
    0 ≤ localLq r u := by
  unfold localLq absPow
  exact integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (u x)) r

private theorem uniform_far_rows {N : ℕ} {p q a b M : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    (ha : 0 < a) (hab : a ≤ b) (hbN : b < (N : ℝ))
    (hbFar : b < ((N : ℝ) + 2) / 2) (hM : 0 ≤ M)
    (hFamily : ∀ alpha ∈ Icc a b,
      (nearParameters N p q alpha).IsAdmissible ∧
      ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
        massL2 u ≤ M ∧ localLq q u ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ alpha ∈ Icc a b,
      ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
        ∀ x : Space N,
          Integrable (fun y => rieszFarKernel N alpha (x - y) * absPow p u y)
            (lebesgue N) ∧
          |kernelPotential (rieszFarKernel N alpha) (absPow p u) x| ≤ C := by
  have hN1 : 1 ≤ N := by omega
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hMinus : 0 < (N : ℝ) - 2 := by linarith
  have hPlus : 0 < (N : ℝ) + 2 := by linarith
  have hp0 : 0 < p := by linarith
  let r0 : ℝ := 2 * (N : ℝ) / ((N : ℝ) + 2)
  let tFar : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)
  have hr0 : 1 < r0 := (lt_div_iff₀ hPlus).2 (by nlinarith)
  have htFar : 1 < tFar := (lt_div_iff₀ hMinus).2 (by nlinarith)
  have hr00 : 0 < r0 := by linarith
  have htFar0 : 0 < tFar := by linarith
  have hTwoN : 2 * (N : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hN0.ne'
  have hBalance : 1 / tFar + 1 / r0 = 1 := by
    dsimp [tFar, r0]
    field_simp [hN0.ne', hMinus.ne', hPlus.ne', hTwoN]
    <;> ring
  have hFarMargin : (N : ℝ) < ((N : ℝ) - b) * tFar := by
    have hPositive : 0 < (N : ℝ) + 2 - 2 * b := by linarith
    have hMul := mul_pos hN0 hPositive
    have hFraction : (N : ℝ) <
        (((N : ℝ) - b) * (2 * (N : ℝ))) / ((N : ℝ) - 2) :=
      (lt_div_iff₀ hMinus).2 (by nlinarith)
    calc
      (N : ℝ) < (((N : ℝ) - b) * (2 * (N : ℝ))) / ((N : ℝ) - 2) := hFraction
      _ = ((N : ℝ) - b) * tFar := by dsimp [tFar]; ring
  obtain ⟨MFar, hMFar, hKernel⟩ :=
    exists_far_kernel_power_bound hN1 ha hab hbN htFar0 hFarMargin
  let C : ℝ := MFar / tFar + (2 * M) / r0
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLower : 2 ≤ p * r0 := by
    have hMul := mul_pos hp0 (by linarith : 0 < r0 - 1)
    nlinarith
  have hUpper : p * r0 ≤ q := by
    have hEq : p * r0 = 2 * (N : ℝ) * p / ((N : ℝ) + 2) := by
      dsimp [r0]
      ring
    rw [hEq]
    exact hq.le
  refine ⟨C, hC, ?_⟩
  intro alpha hAlpha u hu x
  have hAdmissible := (hFamily alpha hAlpha).1
  have huA := hu.isSolution.1
  have hRho : MemLp (absPow p u) (ENNReal.ofReal r0) (lebesgue N) :=
    huA.density_memLp hAdmissible hr00 hLower hUpper
  have hRhoMoment : localLq r0 (absPow p u) ≤ 2 * M := by
    rw [density_local_eq]
    have hBetween := intermediate_power_le huA.1 huA.2 hLower hUpper
    change localLq (p * r0) u ≤ massL2 u + localLq q u at hBetween
    have hMoments := (hFamily alpha hAlpha).2 u hu
    linarith [hBetween, hMoments.1, hMoments.2]
  obtain ⟨hK, hKMoment⟩ := hKernel alpha hAlpha
  have hRow := convolution_row_power_bound htFar hr0 hBalance hK hRho x
  refine ⟨hRow.1, hRow.2.trans ?_⟩
  change localLq tFar (rieszFarKernel N alpha) / tFar +
      localLq r0 (absPow p u) / r0 ≤ MFar / tFar + (2 * M) / r0
  exact add_le_add (div_le_div_of_nonneg_right hKMoment htFar0.le)
    (div_le_div_of_nonneg_right hRhoMoment hr00.le)

private def powerExponent (p q tau : ℝ) : ℕ → ℝ
  | 0 => q
  | j + 1 => q - 2 * p + (1 + tau) * powerExponent p q tau j

private theorem powerExponent_lower {p q tau : ℝ}
    (hTau : 0 ≤ tau) (hGain : 0 < (1 + tau) * q - 2 * p) :
    ∀ j : ℕ, q + (j : ℝ) * ((1 + tau) * q - 2 * p) ≤ powerExponent p q tau j := by
  intro j
  induction j with
  | zero => simp [powerExponent]
  | succ j ih =>
    have hNonneg : 0 ≤ (j : ℝ) * ((1 + tau) * q - 2 * p) :=
      mul_nonneg (Nat.cast_nonneg _) hGain.le
    have hBase : q ≤ powerExponent p q tau j := by linarith
    have hMul := mul_nonneg hTau (sub_nonneg.mpr hBase)
    simp only [powerExponent, Nat.cast_succ]
    nlinarith [ih, hMul]

private theorem powerExponent_first_crossing {p q tau : ℝ}
    (hTau : 0 < tau) (hGain : 0 < (1 + tau) * q - 2 * p) :
    ∃ k : ℕ, p / tau ≤ powerExponent p q tau k ∧
      (∀ j : ℕ, j < k → powerExponent p q tau j < p / tau) ∧
      (∀ j : ℕ, q ≤ powerExponent p q tau j) := by
  classical
  have hLower := powerExponent_lower hTau.le hGain
  have hBase : ∀ j : ℕ, q ≤ powerExponent p q tau j := by
    intro j
    have hNonneg : 0 ≤ (j : ℝ) * ((1 + tau) * q - 2 * p) :=
      mul_nonneg (Nat.cast_nonneg _) hGain.le
    linarith [hLower j]
  obtain ⟨K, hK⟩ := exists_nat_gt
    ((p / tau - q) / ((1 + tau) * q - 2 * p))
  have hKMul : p / tau - q < (K : ℝ) * ((1 + tau) * q - 2 * p) :=
    (div_lt_iff₀ hGain).1 hK
  have hExists : ∃ k : ℕ, p / tau ≤ powerExponent p q tau k :=
    ⟨K, by linarith [hLower K]⟩
  refine ⟨Nat.find hExists, Nat.find_spec hExists, ?_, hBase⟩
  intro j hj
  exact lt_of_not_ge (Nat.find_min hExists hj)

private def momentMajorant (M Mt C : ℝ) : ℕ → ℝ
  | 0 => M
  | j + 1 => momentMajorant M Mt C j * momentMajorant M Mt C j +
      2 * Mt * momentMajorant M Mt C j + C * momentMajorant M Mt C j + M

private theorem momentMajorant_nonneg {M Mt C : ℝ}
    (hM : 0 ≤ M) (hMt : 0 ≤ Mt) (hC : 0 ≤ C) :
    ∀ j : ℕ, 0 ≤ momentMajorant M Mt C j := by
  intro j
  induction j with
  | zero => exact hM
  | succ j ih =>
    simp only [momentMajorant]
    positivity

private theorem uniform_finite_power {N : ℕ} {p q a b tau M C : ℝ}
    (hN : 3 ≤ N) (hp : 0 < p) (hpq : p < q) (hq2 : 2 < q)
    (ha : 0 < a) (hab : a ≤ b) (hbN : b < (N : ℝ))
    (hTau : 0 < tau) (hTauOne : tau < 1) (hTauN : tau < a / (N : ℝ))
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hGain : 0 < (1 + tau) * q - 2 * p)
    (hFamily : ∀ alpha ∈ Icc a b,
      (nearParameters N p q alpha).IsAdmissible ∧
      ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
        massL2 u ≤ M ∧ localLq q u ≤ M)
    (hFar : ∀ alpha ∈ Icc a b,
      ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
        ∀ x : Space N,
          Integrable (fun y => rieszFarKernel N alpha (x - y) * absPow p u y)
            (lebesgue N) ∧
          |kernelPotential (rieszFarKernel N alpha) (absPow p u) x| ≤ C) :
    ∃ sf Mf : ℝ, p / tau ≤ sf ∧ (N : ℝ) / a < sf / p ∧ 0 ≤ Mf ∧
      ∀ alpha ∈ Icc a b,
        ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
          Integrable (absPow sf u) (lebesgue N) ∧ localLq sf u ≤ Mf := by
  have hN1 : 1 ≤ N := by omega
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hOneTau : 0 < 1 - tau := by linarith
  let t : ℝ := 1 / (1 - tau)
  have ht : 1 < t := (lt_div_iff₀ hOneTau).2 (by linarith)
  have ht0 : 0 < t := by linarith
  have hTauMul : tau * (N : ℝ) < a := (lt_div_iff₀ hN0).1 hTauN
  have hNearA : ((N : ℝ) - a) * t < (N : ℝ) := by
    have hFraction : ((N : ℝ) - a) / (1 - tau) < (N : ℝ) :=
      (div_lt_iff₀ hOneTau).2 (by nlinarith)
    simpa only [t, div_eq_mul_inv, one_mul] using hFraction
  obtain ⟨Mt, hMt, hKernel⟩ :=
    exists_near_kernel_power_bound hN1 ha hab hbN ht0 hNearA
  obtain ⟨k, hCrossing, hBefore, hBase⟩ := powerExponent_first_crossing hTau hGain
  have hMajorant := momentMajorant_nonneg hM hMt hC
  have hInduction : ∀ j : ℕ, j ≤ k → ∀ alpha ∈ Icc a b,
      ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
        Integrable (absPow (powerExponent p q tau j) u) (lebesgue N) ∧
        localLq (powerExponent p q tau j) u ≤ momentMajorant M Mt C j := by
    intro j
    induction j with
    | zero =>
      intro hj alpha hAlpha u hu
      have huA := hu.isSolution.1
      constructor
      · change Integrable (absPow q u) (lebesgue N)
        exact huA.localLq_integrable (by change 0 < q; linarith)
      · change localLq q u ≤ M
        exact ((hFamily alpha hAlpha).2 u hu).2
    | succ j ih =>
      intro hj alpha hAlpha u hu
      have hjBefore : j < k := Nat.lt_of_succ_le hj
      obtain ⟨hi, hMoment⟩ := ih (Nat.le_of_lt hjBefore) alpha hAlpha u hu
      let s : ℝ := powerExponent p q tau j
      let aTest : ℝ := (1 + tau) * s - p
      have hsBase : q ≤ s := hBase j
      have hsPos : 0 < s := by linarith
      have hps : p < s := by linarith
      have hSmall : tau * s < p := by
        have hSmallDiv : s < p / tau := hBefore j hjBefore
        have hMul : s * tau < p := (lt_div_iff₀ hTau).1 hSmallDiv
        nlinarith
      have hTest : 0 < aTest := by
        have hMul := mul_pos hTau hsPos
        dsimp [aTest]
        nlinarith
      have hTestSmall : aTest < s := by dsimp [aTest]; nlinarith
      have hNext : q - p + aTest = powerExponent p q tau (j + 1) := by
        dsimp [aTest, s, powerExponent]
        ring
      have hd : 2 ≤ q - p + aTest := by
        rw [hNext]
        exact hq2.le.trans (hBase (j + 1))
      have hBalance : 1 / (s / aTest) + 1 / (s / p) + 1 / t = 2 := by
        dsimp only [t]
        field_simp [hsPos.ne', hTest.ne', hp.ne', hOneTau.ne']
        dsimp [aTest]
        ring
      have hNearAlpha : ((N : ℝ) - alpha) * t < (N : ℝ) :=
        lt_of_le_of_lt
          (mul_le_mul_of_nonneg_right (by linarith [hAlpha.1]) ht0.le) hNearA
      have hAdmissible := (hFamily alpha hAlpha).1
      have hPower := high_power_moment_bound
        (params := nearParameters N p q alpha) hAdmissible hu.isSolution
        hTest hTestSmall hps hd ht hBalance hNearAlpha hi hC (hFar alpha hAlpha u hu)
      have hPowerIntegral : Integrable
          (absPow (powerExponent p q tau (j + 1)) u) (lebesgue N) := by
        rw [← hNext]
        exact hPower.1
      have hPowerBound : localLq (powerExponent p q tau (j + 1)) u ≤
          localLq s u * localLq s u +
            2 * localLq t (rieszNearKernel N alpha) * localLq s u +
            C * localLq s u + massL2 u := by
        rw [← hNext]
        exact hPower.2
      have hMoment0 : 0 ≤ localLq s u := local_moment_nonneg s u
      have hOld : localLq s u ≤ momentMajorant M Mt C j := hMoment
      have hSquare : localLq s u * localLq s u ≤
          momentMajorant M Mt C j * momentMajorant M Mt C j :=
        mul_le_mul hOld hOld hMoment0 (hMajorant j)
      have hKBound : localLq t (rieszNearKernel N alpha) ≤ Mt :=
        (hKernel alpha hAlpha).2
      have hNearTerm : 2 * localLq t (rieszNearKernel N alpha) * localLq s u ≤
          2 * Mt * momentMajorant M Mt C j :=
        mul_le_mul (mul_le_mul_of_nonneg_left hKBound (by norm_num))
          hOld hMoment0 (by positivity)
      have hFarTerm : C * localLq s u ≤ C * momentMajorant M Mt C j :=
        mul_le_mul_of_nonneg_left hOld hC
      have hMass : massL2 u ≤ M := ((hFamily alpha hAlpha).2 u hu).1
      refine ⟨hPowerIntegral, hPowerBound.trans ?_⟩
      change localLq s u * localLq s u +
          2 * localLq t (rieszNearKernel N alpha) * localLq s u +
          C * localLq s u + massL2 u ≤
        momentMajorant M Mt C j * momentMajorant M Mt C j +
          2 * Mt * momentMajorant M Mt C j + C * momentMajorant M Mt C j + M
      exact add_le_add (add_le_add (add_le_add hSquare hNearTerm) hFarTerm) hMass
  have hRatio : (N : ℝ) / a < 1 / tau := by
    have hProduct : (N : ℝ) * tau < a := by nlinarith [hTauMul]
    apply (div_lt_iff₀ ha).2
    have hDiv : (N : ℝ) < a / tau := (lt_div_iff₀ hTau).2 hProduct
    simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hDiv
  have hCrossDiv : 1 / tau ≤ powerExponent p q tau k / p := by
    apply (le_div_iff₀ hp).2
    have hEq : (1 / tau) * p = p / tau := by ring
    rw [hEq]
    exact hCrossing
  exact ⟨powerExponent p q tau k, momentMajorant M Mt C k,
    hCrossing, hRatio.trans_le hCrossDiv, hMajorant k, hInduction k le_rfl⟩

private theorem uniform_potential_bound {N : ℕ} {p q a b sf Mf C : ℝ}
    (hN : 3 ≤ N) (hp : 0 < p) (ha : 0 < a) (haN : a < (N : ℝ))
    (hab : a ≤ b) (hbN : b < (N : ℝ))
    (hSupercritical : (N : ℝ) / a < sf / p) (hMf : 0 ≤ Mf) (hC : 0 ≤ C)
    (hPower : ∀ alpha ∈ Icc a b,
      ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
        Integrable (absPow sf u) (lebesgue N) ∧ localLq sf u ≤ Mf)
    (hFar : ∀ alpha ∈ Icc a b,
      ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
        ∀ x : Space N,
          Integrable (fun y => rieszFarKernel N alpha (x - y) * absPow p u y)
            (lebesgue N) ∧
          |kernelPotential (rieszFarKernel N alpha) (absPow p u) x| ≤ C) :
    ∃ CV : ℝ, 0 ≤ CV ∧ ∀ alpha ∈ Icc a b,
      ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
        ∀ x : Space N, |potential (nearParameters N p q alpha) u x| ≤ CV := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let rf : ℝ := sf / p
  have hRatio : 1 < (N : ℝ) / a := (lt_div_iff₀ ha).2 (by linarith)
  have hrf : 1 < rf := hRatio.trans hSupercritical
  have hrf0 : 0 < rf := by linarith
  have hrfMinus : 0 < rf - 1 := by linarith
  let t : ℝ := rf / (rf - 1)
  have ht : 1 < t := (lt_div_iff₀ hrfMinus).2 (by linarith)
  have ht0 : 0 < t := by linarith
  have hBalance : 1 / t + 1 / rf = 1 := by
    dsimp [t]
    field_simp [hrf0.ne', hrfMinus.ne']
    <;> ring
  have hNear : ((N : ℝ) - a) * t < (N : ℝ) := by
    have hMul : (N : ℝ) < rf * a := (div_lt_iff₀ ha).1 hSupercritical
    have hFraction : (((N : ℝ) - a) * rf) / (rf - 1) < (N : ℝ) :=
      (div_lt_iff₀ hrfMinus).2 (by nlinarith)
    calc
      ((N : ℝ) - a) * t = (((N : ℝ) - a) * rf) / (rf - 1) := by
        dsimp [t]
        ring
      _ < (N : ℝ) := hFraction
  obtain ⟨MNear, hMNear, hKernel⟩ :=
    exists_near_kernel_power_bound hN1 ha hab hbN ht0 hNear
  let CV : ℝ := C + MNear / t + Mf / rf
  have hCV : 0 ≤ CV := by dsimp [CV]; positivity
  have hExponent : p * rf = sf := by
    dsimp [rf]
    field_simp [hp.ne']
    <;> ring
  refine ⟨CV, hCV, ?_⟩
  intro alpha hAlpha u hu x
  obtain ⟨hIntegral, hMoment⟩ := hPower alpha hAlpha u hu
  have hRhoIntegral : Integrable (absPow (p * rf) u) (lebesgue N) := by
    rw [hExponent]
    exact hIntegral
  have hRho : MemLp (absPow p u) (ENNReal.ofReal rf) (lebesgue N) :=
    absPow_memLp hu.isSolution.1.1.aestronglyMeasurable hrf0 hRhoIntegral
  have hRhoMoment : localLq rf (absPow p u) ≤ Mf := by
    rw [density_local_eq, hExponent]
    exact hMoment
  obtain ⟨hK, hKMoment⟩ := hKernel alpha hAlpha
  have hNearRow := convolution_row_power_bound ht hrf hBalance hK hRho x
  have hFarRow := hFar alpha hAlpha u hu x
  have hSplit : potential (nearParameters N p q alpha) u x =
      kernelPotential (rieszNearKernel N alpha) (absPow p u) x +
      kernelPotential (rieszFarKernel N alpha) (absPow p u) x :=
    potential_eq_split (params := nearParameters N p q alpha) hNearRow.1 hFarRow.1
  have hNearBound : |kernelPotential (rieszNearKernel N alpha) (absPow p u) x| ≤
      MNear / t + Mf / rf :=
    hNearRow.2.trans (add_le_add
      (div_le_div_of_nonneg_right hKMoment ht0.le)
      (div_le_div_of_nonneg_right hRhoMoment hrf0.le))
  calc
    |potential (nearParameters N p q alpha) u x| =
        |kernelPotential (rieszNearKernel N alpha) (absPow p u) x +
          kernelPotential (rieszFarKernel N alpha) (absPow p u) x| := congrArg abs hSplit
    _ ≤ |kernelPotential (rieszNearKernel N alpha) (absPow p u) x| +
        |kernelPotential (rieszFarKernel N alpha) (absPow p u) x| := abs_add_le _ _
    _ ≤ (MNear / t + Mf / rf) + C := add_le_add hNearBound hFarRow.2
    _ = CV := by dsimp [CV]; ring

private theorem solution_density_cap {N : ℕ} {p q alpha CV : ℝ} {u : Profile N}
    (hp : 0 < p) (hpq : p < q) (hCV : 0 ≤ CV)
    (hu : IsSolution (nearParameters N p q alpha) u)
    (hPotential : ∀ x : Space N, |potential (nearParameters N p q alpha) u x| ≤ CV) :
    ∀ᵐ x ∂lebesgue N, ‖absPow p u x‖ ≤ CV ^ (p / (q - p)) := by
  have hDifference : 0 < q - p := sub_pos.mpr hpq
  have hTheta : 0 < p / (q - p) := div_pos hp hDifference
  have hExponent : (q - p) * (p / (q - p)) = p := by
    field_simp [hDifference.ne']
  filter_upwards [hu.2.1, hu.2.2.2] with x hNonnegative hEquation
  change u x + u x ^ (q - 1) =
    potential (nearParameters N p q alpha) u x * u x ^ (p - 1) at hEquation
  by_cases hx : u x = 0
  · have hZero : absPow p u x = 0 := by
      simp only [absPow, hx, abs_zero, Real.zero_rpow hp.ne']
    rw [hZero, norm_zero]
    exact Real.rpow_nonneg hCV _
  · have hxPositive : 0 < u x := lt_of_le_of_ne hNonnegative (Ne.symm hx)
    have hRelation := TfcTf000.RadialBoundary.boundaryNonlinearity_of_equation
      hxPositive hEquation
    have hPowerPotential : u x ^ (q - p) ≤ potential (nearParameters N p q alpha) u x := by
      rw [hRelation]
      unfold TfcTf000.BoundaryScalar.boundaryNonlinearity
      exact le_add_of_nonneg_left (Real.rpow_nonneg hxPositive.le (2 - p))
    have hPowerCV : u x ^ (q - p) ≤ CV :=
      hPowerPotential.trans ((le_abs_self _).trans (hPotential x))
    have hCap := Real.rpow_le_rpow
      (Real.rpow_nonneg hxPositive.le (q - p)) hPowerCV hTheta.le
    have hPowerIdentity : u x ^ p = (u x ^ (q - p)) ^ (p / (q - p)) := by
      rw [← Real.rpow_mul hxPositive.le, hExponent]
    calc
      ‖absPow p u x‖ = u x ^ p := by
        change ‖|u x| ^ p‖ = u x ^ p
        rw [Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) p),
          abs_of_nonneg hNonnegative]
      _ = (u x ^ (q - p)) ^ (p / (q - p)) := hPowerIdentity
      _ ≤ CV ^ (p / (q - p)) := hCap

theorem original_ground_uniform_density_cap_window
    {N : ℕ} {p q : ℝ} (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon CV Crho : ℝ, 0 < epsilon ∧ 0 ≤ CV ∧ 0 ≤ Crho ∧
      ∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible ∧
        ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
          (∀ x : Space N, |potential (nearParameters N p q alpha) u x| ≤ CV) ∧
          (∀ᵐ x ∂lebesgue N, ‖absPow p u x‖ ≤ Crho) := by
  obtain ⟨a, b, tau, M, ha, ha2, hb2, hbN, hbFar,
      hTau, hTauN, hM, hpq, hGain, hFamily⟩ := working_window hN hp hq
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hp0 : 0 < p := by linarith
  have hq2 : 2 < q := hp.trans hpq
  have haN : a < (N : ℝ) := by linarith
  have hab : a ≤ b := by linarith
  have hTauOne : tau < 1 :=
    hTauN.trans ((div_lt_iff₀ hN0).2 (by linarith))
  obtain ⟨Cfar, hCfar, hFar⟩ :=
    uniform_far_rows hN hp hq ha hab hbN hbFar hM.le hFamily
  obtain ⟨sf, Mf, hCrossing, hSupercritical, hMf, hPower⟩ :=
    uniform_finite_power hN hp0 hpq hq2 ha hab hbN hTau hTauOne hTauN
      hM.le hCfar hGain hFamily hFar
  obtain ⟨CV, hCV, hPotential⟩ :=
    uniform_potential_bound hN hp0 ha haN hab hbN hSupercritical hMf hCfar hPower hFar
  let epsilon : ℝ := min (2 - a) (b - 2)
  let Crho : ℝ := CV ^ (p / (q - p))
  have hEpsilon : 0 < epsilon := lt_min (by linarith) (by linarith)
  have hCrho : 0 ≤ Crho := Real.rpow_nonneg hCV _
  refine ⟨epsilon, CV, Crho, hEpsilon, hCV, hCrho, ?_⟩
  intro alpha hAlpha
  have hAbs := abs_lt.mp hAlpha
  have hLeft : epsilon ≤ 2 - a := min_le_left _ _
  have hRight : epsilon ≤ b - 2 := min_le_right _ _
  have hIn : alpha ∈ Icc a b := ⟨by linarith [hAbs.1], by linarith [hAbs.2]⟩
  refine ⟨(hFamily alpha hIn).1, ?_⟩
  intro u hu
  refine ⟨hPotential alpha hIn u hu, ?_⟩
  change ∀ᵐ x ∂lebesgue N, ‖absPow p u x‖ ≤ CV ^ (p / (q - p))
  exact solution_density_cap hp0 hpq hCV hu.isSolution (hPotential alpha hIn u hu)

end TfcTf000.Pgt2NearNewtonUniformDensityCap
