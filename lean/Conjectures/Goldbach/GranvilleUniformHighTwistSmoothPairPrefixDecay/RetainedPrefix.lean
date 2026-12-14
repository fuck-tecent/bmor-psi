import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.RetainedRows

/-!
Adapted from OpenAI math Family 007, commit 231fff3d, Apache License 2.0,
via DyadicChowlaOai007H1BaseBridge.  Two bounded weights replace Liouville.
-/

namespace DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
open Finset Filter
open scoped Classical

theorem eventually_real_retained_prefix_uniform
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h : ℕ) (_hh : 0 < h) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply E L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let data := canonicalTraceFamily h E W L eligible hL hW hE
      let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) z
      let M := ⌈Real.exp (103 * L)⌉₊
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      let D := K / L * (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ J
      ∀ (w : ℕ → ℝ), (∀ n, |w n| ≤ 1) → ∀ N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      ‖retainedPrimePrefix (complexTest w) (complexTest w) P Q Qp actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => actualPaddingDegreeCut Qp L)
        h keep N‖ ≤
        (1 : ℝ) * ((3 * R) * ((1 : ℝ) * (2 * M * paddingTiltNormalizer Qp)) +
          ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
            Real.exp (-(2 * ⌊L⌋₊ : ℕ))) / (2 * L * M) +
        ((h * ⌊Real.exp (100 * L + 1)⌋₊ : ℕ) : ℝ) / M * D +
        2 * (M : ℝ) / N * D := by
  obtain ⟨A, hA, hb⟩ := hprime.eventually_actual_affine_testing_uniform hBr
  refine ⟨A, hA, ?_⟩
  intro h hh E hE W hW
  have hb := hb h 1 hh (by decide) E hE
    (fun p hp hd => (hp.ne_one (Nat.dvd_one.mp hd)).elim) W hW
  filter_upwards [hb, hprime.eventually_actual_pool_masses E W hW] with L hb hmass
  intro hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply E L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := canonicalTraceFamily h E W L eligible hL hW hE
  let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ data.pairs) z
  let M := ⌈Real.exp (103 * L)⌉₊
  let K := Real.exp (4 * J)
  let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  let D := K / L * (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ J
  let active := fun d q => (d, q) ∈ data.pairs
  intro w hw N hN
  let F := ambientRealBlockForm w P M Q Qp actualPaddingCoefficient active
    L K W (fun _ => actualPaddingDegreeCut Qp L) h keep
  let B := (3 * R) * ((1 : ℝ) * (2 * M * paddingTiltNormalizer Qp)) +
    ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
      Real.exp (-(2 * ⌊L⌋₊ : ℕ))
  have hNp : 0 < N := by exact_mod_cast (Real.exp_pos _).trans_le hN
  have hMp : 0 < M := Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
  have havg : uniformAverage (fun t : Fin N => ‖F t.val‖) ≤ (1 : ℝ) * B := by
    have hw' (n : ℤ) : ‖realTest w n‖ ≤ 1 := by
      simpa only [realTest, complexTest, Complex.norm_real, Real.norm_eq_abs] using hw n.toNat
    have ht := hb hL η hη hηone eligible he (fun _ _ _ => True) (fun _ _ _ => Iff.rfl)
      (realTest w) hw' 2 N hN
    simpa only [ambientRealBlockForm, F, B, one_mul, Nat.cast_one, add_comm (2 : ℕ)] using ht
  have hp := centeredPrimeBands_prime E (L ^ (199 / 200 : ℝ)) W J
  have hd := centeredPrimeBands_disjoint E (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W := fun j => (hmass.2.1 j).2.1
  have hrow (n : ℕ) (_hn : 0 < n) :
      (∑ e : ((j : Fin J) → P j) × Q,
        ‖retainedPrimeEdge (complexTest w) (complexTest w) P Q Qp actualPaddingCoefficient active L K W
          (fun _ => actualPaddingDegreeCut Qp L) h keep e n
          ((n : ℤ) + retainedPrimeStep active h e)‖) ≤ D := by
    simp only [retainedPrimeEdge_active_step_eq]
    have hw' : ∀ n, ‖complexTest w n‖ ≤ 1 := by
      simpa only [complexTest, Complex.norm_real, Real.norm_eq_abs] using hw
    exact retainedPrimeEdge_row_bound (complexTest w) (complexTest w) hw' hw' P hp hd Q Qp actualPaddingCoefficient active L K W
      (fun _ => actualPaddingDegreeCut Qp L) h keep
      (by linarith) (Real.exp_pos _).le (by linarith)
      (fun q _ => actualPaddingCoefficient_nonneg q) hV n
  have hstep (e : ((j : Fin J) → P j) × Q) :
      retainedPrimeStep active h e ≤ h * ⌊Real.exp (100 * L + 1)⌋₊ := by
    apply retainedPrimeStep_le h hη hηone
    intro d q hmem
    exact he d q (canonicalTraceFamily_pair_eligible h E W L eligible hL hW hE d q hmem)
  have ht := block_form_prefix_bound (retainedPrimeStep active h)
    (fun e n => retainedPrimeEdge (complexTest w) (complexTest w) P Q Qp actualPaddingCoefficient active L K W
      (fun _ => actualPaddingDegreeCut Qp L) h keep e n
      ((n : ℤ) + retainedPrimeStep active h e)) F M
    (h * ⌊Real.exp (100 * L + 1)⌋₊) N hMp hNp L ((1 : ℝ) * B) D
    (by linarith) (by dsimp [D, K]; positivity) hstep hrow
    (fun t => ambientRealBlockForm_active w P hp hd M Q Qp actualPaddingCoefficient active
      L K W (fun _ => actualPaddingDegreeCut Qp L) h
      keep t) havg
  simpa only [retainedPrimeEdge_active_step_eq, retainedPrimePrefix] using ht

theorem eventually_real_retained_bin_uniform
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h : ℕ) (_hh : 0 < h) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply E L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let data := canonicalTraceFamily h E W L eligible hL hW hE
      let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) z
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      ∀ (w : ℕ → ℝ), (∀ n, |w n| ≤ 1) → ∀ N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      ‖retainedPrimePrefix (complexTest w) (complexTest w) P Q Qp actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => actualPaddingDegreeCut Qp L)
        h keep N‖ ≤
      3 * paddingTiltNormalizer Qp * R / L + 3 * Real.exp (-L) := by
  obtain ⟨A, hA, hb⟩ := eventually_real_retained_prefix_uniform hprime hBr
  refine ⟨A, hA, ?_⟩
  intro h hh E hE W hW
  have hb := hb h hh E hE W hW
  filter_upwards [hb, eventually_retained_row_scale W hW,
    eventually_const_le_exp_quarter h, eventually_const_le_exp_quarter 1,
    eventually_ge_atTop (212 : ℝ)] with L hb hrow hhsize hlsize hlarge
  intro hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply E L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := canonicalTraceFamily h E W L eligible hL hW hE
  let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ data.pairs) z
  let K := Real.exp (4 * J)
  let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  let M := ⌈Real.exp (103 * L)⌉₊
  let D := K / L * (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ J
  intro w hw N hN
  have hLp : 0 < L := by linarith
  have hMp : (0 : ℝ) < M := lt_of_lt_of_le (Real.exp_pos _) (Nat.le_ceil _)
  have hMlo : Real.exp (103 * L) ≤ (M : ℝ) := Nat.le_ceil _
  have hMhi : (M : ℝ) ≤ 2 * Real.exp (103 * L) := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ Real.exp (103 * L) from (Real.exp_pos _).le)
    have he : 1 ≤ Real.exp (103 * L) := Real.one_le_exp (by linarith)
    dsimp only [M]
    linarith
  have hNlarge : Real.exp (106 * L) ≤ (N : ℝ) := by
    apply le_trans (Real.exp_le_exp.mpr ?_) hN
    have hp : L ^ 2 ≤ L ^ A := pow_le_pow_right₀ hL (by omega)
    nlinarith
  have herr := retained_boundary_error_bound L D h 1 M N (by linarith)
    (by dsimp [D, K]; positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hrow hhsize hlsize hMlo hMhi hNlarge
  have hf : ((h * ⌊Real.exp (100 * L + 1)⌋₊ : ℕ) : ℝ) ≤
      (h : ℝ) * Real.exp (100 * L + 1) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_pos _).le) (Nat.cast_nonneg _)
  have hboundary : ((h * ⌊Real.exp (100 * L + 1)⌋₊ : ℕ) : ℝ) / M * D ≤
      ((h : ℝ) * Real.exp (100 * L + 1)) / M * D := by
    gcongr
  have ht := hb hL η hη hηone eligible he w hw N hN
  have hnorm := block_test_normalization L K ((8 * W) ^ J)
    ((5 : ℝ) ^ (400 * Real.log L)) R (paddingTiltNormalizer Qp) M 1
    (Real.exp (-(2 * ⌊L⌋₊ : ℕ))) hLp.ne' hMp.ne'
  change ‖retainedPrimePrefix (complexTest w) (complexTest w) P Q Qp actualPaddingCoefficient
    (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => actualPaddingDegreeCut Qp L)
    h keep N‖ ≤ _
  change ‖retainedPrimePrefix (complexTest w) (complexTest w) P Q Qp actualPaddingCoefficient
    (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => actualPaddingDegreeCut Qp L)
    h keep N‖ ≤ _ at ht
  rw [hnorm] at ht
  change _ + _ + _ ≤ 3 * Real.exp (-L) at herr
  dsimp only [D] at herr hboundary
  linarith

end DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
