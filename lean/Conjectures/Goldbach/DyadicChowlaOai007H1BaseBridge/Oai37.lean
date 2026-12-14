import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai04
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai08
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai10
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai11
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai17
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai20
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai25
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai30
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai34
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai35
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai36
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai37: 18 source units.
-/

namespace DyadicChowlaOai007

section MBoundsActualRetainedPrefix
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def retainedPrimePrefix {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (N : ℕ) : ℂ :=
  positivePrefix (fun n => ∑ e : ((j : Fin J) → P j) × Q,
    retainedPrimeEdge P Q Qp u eligible L K W extra h gate keep e n
      ((n : ℤ) + (h * e.2.val * ∏ j, (e.1 j).val : ℕ))) N / (N : ℂ)

theorem ModFiveThetaInput.eventually_actual_retained_prefix_uniform
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (_hh : 0 < h) (_hl : 0 < l) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W),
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
      ∀ b N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      ‖retainedPrimePrefix P Q Qp actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => actualPaddingDegreeCut Qp L)
        h (progressionEdgeGate h l b) keep N‖ ≤
        (l : ℝ) * ((3 * R) * ((l : ℝ) * (2 * M * paddingTiltNormalizer Qp)) +
          ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
            Real.exp (-(2 * ⌊L⌋₊ : ℕ))) / (2 * L * M) +
        ((h * ⌊Real.exp (100 * L + 1)⌋₊ : ℕ) : ℝ) / M * D +
        2 * (M : ℝ) / N * D := by
  obtain ⟨A, hA, hb⟩ := hprime.eventually_progression_block_testing_uniform hBr
  refine ⟨A, hA, ?_⟩
  intro h l hh hl E hE hEl W hW
  have hb := hb h l hh hl E hE hEl W hW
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
  intro b N hN
  let F := ambientLiouvilleBlockForm P M Q Qp actualPaddingCoefficient active
    L K W (fun _ => actualPaddingDegreeCut Qp L) h (progressionEdgeGate h l b) keep
  let B := (3 * R) * ((l : ℝ) * (2 * M * paddingTiltNormalizer Qp)) +
    ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
      Real.exp (-(2 * ⌊L⌋₊ : ℕ))
  have hNp : 0 < N := by exact_mod_cast (Real.exp_pos _).trans_le hN
  have hMp : 0 < M := Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
  have havg : uniformAverage (fun t : Fin N => ‖F t.val‖) ≤ (l : ℝ) * B := by
    have ht := hb hL η hη hηone eligible he b N hN
    exact (uniformAverage_initial_le (fun t => ‖F t‖) (fun _ => norm_nonneg _) l N hl hNp).trans
      (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  have hp := centeredPrimeBands_prime E (L ^ (199 / 200 : ℝ)) W J
  have hd := centeredPrimeBands_disjoint E (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W := fun j => (hmass.2.1 j).2.1
  have hrow (n : ℕ) (_hn : 0 < n) :
      (∑ e : ((j : Fin J) → P j) × Q,
        ‖retainedPrimeEdge P Q Qp actualPaddingCoefficient active L K W
          (fun _ => actualPaddingDegreeCut Qp L) h (progressionEdgeGate h l b) keep e n
          ((n : ℤ) + retainedPrimeStep active h e)‖) ≤ D := by
    simp only [retainedPrimeEdge_active_step_eq]
    exact retainedPrimeEdge_row_bound P hp hd Q Qp actualPaddingCoefficient active L K W
      (fun _ => actualPaddingDegreeCut Qp L) h (progressionEdgeGate h l b) keep
      (by linarith) (Real.exp_pos _).le (by linarith)
      (fun q _ => actualPaddingCoefficient_nonneg q) hV n
  have hstep (e : ((j : Fin J) → P j) × Q) :
      retainedPrimeStep active h e ≤ h * ⌊Real.exp (100 * L + 1)⌋₊ := by
    apply retainedPrimeStep_le h hη hηone
    intro d q hmem
    exact he d q (canonicalTraceFamily_pair_eligible h E W L eligible hL hW hE d q hmem)
  have ht := block_form_prefix_bound (retainedPrimeStep active h)
    (fun e n => retainedPrimeEdge P Q Qp actualPaddingCoefficient active L K W
      (fun _ => actualPaddingDegreeCut Qp L) h (progressionEdgeGate h l b) keep e n
      ((n : ℤ) + retainedPrimeStep active h e)) F M
    (h * ⌊Real.exp (100 * L + 1)⌋₊) N hMp hNp L ((l : ℝ) * B) D
    (by linarith) (by dsimp [D, K]; positivity) hstep hrow
    (fun t => ambientLiouvilleBlockForm_active P hp hd M Q Qp actualPaddingCoefficient active
      L K W (fun _ => actualPaddingDegreeCut Qp L) h (progressionEdgeGate h l b)
      (progressionEdgeGate_symmetric h l b) keep t) havg
  simpa only [retainedPrimeEdge_active_step_eq, retainedPrimePrefix] using ht

theorem ModFiveThetaInput.eventually_actual_retained_prefix
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input)
    (h l : ℕ) (hh : 0 < h) (hl : 0 < l) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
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
      ∀ b N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      ‖retainedPrimePrefix P Q Qp actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => actualPaddingDegreeCut Qp L)
        h (progressionEdgeGate h l b) keep N‖ ≤
        (l : ℝ) * ((3 * R) * ((l : ℝ) * (2 * M * paddingTiltNormalizer Qp)) +
          ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
            Real.exp (-(2 * ⌊L⌋₊ : ℕ))) / (2 * L * M) +
        ((h * ⌊Real.exp (100 * L + 1)⌋₊ : ℕ) : ℝ) / M * D +
        2 * (M : ℝ) / N * D := by
  obtain ⟨A, hA, hbound⟩ := hprime.eventually_actual_retained_prefix_uniform hBr
  exact ⟨A, hA, hbound h l hh hl E hE hEl W hW⟩

end TwoPointCorrelations
end MBoundsActualRetainedPrefix

section MBoundsActualRetainedBin
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem ModFiveThetaInput.eventually_actual_retained_bin_uniform
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (_hh : 0 < h) (_hl : 0 < l) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W),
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
      ∀ b N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      ‖retainedPrimePrefix P Q Qp actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => actualPaddingDegreeCut Qp L)
        h (progressionEdgeGate h l b) keep N‖ ≤
      3 * (l : ℝ) ^ 2 * paddingTiltNormalizer Qp * R / L + 3 * Real.exp (-L) := by
  obtain ⟨A, hA, hb⟩ := hprime.eventually_actual_retained_prefix_uniform hBr
  refine ⟨A, hA, ?_⟩
  intro h l hh hl E hE hEl W hW
  have hb := hb h l hh hl E hE hEl W hW
  filter_upwards [hb, eventually_retained_row_scale W hW,
    eventually_const_le_exp_quarter h, eventually_const_le_exp_quarter l,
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
  intro b N hN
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
  have herr := retained_boundary_error_bound L D h l M N (by linarith)
    (by dsimp [D, K]; positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hrow hhsize hlsize hMlo hMhi hNlarge
  have hf : ((h * ⌊Real.exp (100 * L + 1)⌋₊ : ℕ) : ℝ) ≤
      (h : ℝ) * Real.exp (100 * L + 1) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_pos _).le) (Nat.cast_nonneg _)
  have hboundary : ((h * ⌊Real.exp (100 * L + 1)⌋₊ : ℕ) : ℝ) / M * D ≤
      ((h : ℝ) * Real.exp (100 * L + 1)) / M * D := by
    gcongr
  have ht := hb hL η hη hηone eligible he b N hN
  have hnorm := block_test_normalization L K ((8 * W) ^ J)
    ((5 : ℝ) ^ (400 * Real.log L)) R (paddingTiltNormalizer Qp) M l
    (Real.exp (-(2 * ⌊L⌋₊ : ℕ))) hLp.ne' hMp.ne'
  change ‖retainedPrimePrefix P Q Qp actualPaddingCoefficient
    (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => actualPaddingDegreeCut Qp L)
    h (progressionEdgeGate h l b) keep N‖ ≤ _
  change ‖retainedPrimePrefix P Q Qp actualPaddingCoefficient
    (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => actualPaddingDegreeCut Qp L)
    h (progressionEdgeGate h l b) keep N‖ ≤ _ at ht
  rw [hnorm] at ht
  change _ + _ + _ ≤ 3 * Real.exp (-L) at herr
  dsimp only [D] at herr hboundary
  linarith

theorem ModFiveThetaInput.eventually_actual_retained_bin
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input)
    (h l : ℕ) (hh : 0 < h) (hl : 0 < l) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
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
      ∀ b N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      ‖retainedPrimePrefix P Q Qp actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => actualPaddingDegreeCut Qp L)
        h (progressionEdgeGate h l b) keep N‖ ≤
      3 * (l : ℝ) ^ 2 * paddingTiltNormalizer Qp * R / L + 3 * Real.exp (-L) := by
  obtain ⟨A, hA, hbound⟩ := hprime.eventually_actual_retained_bin_uniform hBr
  exact ⟨A, hA, hbound h l hh hl E hE hEl W hW⟩

end TwoPointCorrelations
end MBoundsActualRetainedBin

section MWalksRetainedBinSummation
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma retained_bin_sum_normalize (bins : Finset ℤ) (C : ℤ → ℂ)
    (S V S₀ L l R ε : ℝ) (hS : 0 < S) (hV : 0 < V) (hL : 0 < L)
    (hS₀ : S * V / 2 ≤ S₀)
    (hC : ∀ j ∈ bins, ‖C j‖ ≤ 3 * l ^ 2 * S * R / L + 3 * ε) :
    ‖∑ j ∈ bins, C j‖ / S₀ ≤
      (6 * bins.card * l ^ 2 * R) / (L * V) + (6 * bins.card * ε) / (S * V) := by
  have hp : 0 < S * V / 2 := by positivity
  have hs : ‖∑ j ∈ bins, C j‖ ≤ bins.card * (3 * l ^ 2 * S * R / L + 3 * ε) := by
    calc
      _ ≤ ∑ j ∈ bins, ‖C j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ bins, (3 * l ^ 2 * S * R / L + 3 * ε) := sum_le_sum hC
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  calc
    _ ≤ ‖∑ j ∈ bins, C j‖ / (S * V / 2) :=
      div_le_div_of_nonneg_left (norm_nonneg _) hp hS₀
    _ ≤ (bins.card * (3 * l ^ 2 * S * R / L + 3 * ε)) / (S * V / 2) :=
      div_le_div_of_nonneg_right hs hp.le
    _ = _ := by field_simp; ring

lemma retained_bin_sum_mass_lower (bins : Finset ℤ) (C : ℤ → ℂ)
    (S V S₀ L l R ε W : ℝ) (J : ℕ)
    (hS : 1 ≤ S) (hW : 1 ≤ W) (hV : W ^ J ≤ V) (hL : 0 < L)
    (hS₀ : S * V / 2 ≤ S₀) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hC : ∀ j ∈ bins, ‖C j‖ ≤ 3 * l ^ 2 * S * R / L + 3 * ε) :
    ‖∑ j ∈ bins, C j‖ / S₀ ≤
      (6 * bins.card * l ^ 2 / L) * (R / W ^ J) + 6 * bins.card * ε := by
  have hWp : 0 < W := by linarith
  have hVone : 1 ≤ V := (one_le_pow₀ hW).trans hV
  have hSV : 1 ≤ S * V := by nlinarith
  have hb := retained_bin_sum_normalize bins C S V S₀ L l R ε
    (by linarith) (by linarith) hL hS₀ hC
  apply hb.trans
  have hfirst : (6 * bins.card * l ^ 2 * R) / (L * V) ≤
      (6 * bins.card * l ^ 2 / L) * (R / W ^ J) := by
    calc
      _ ≤ (6 * bins.card * l ^ 2 * R) / (L * W ^ J) := by
        gcongr
      _ = _ := by ring
  have hsecond : (6 * bins.card * ε) / (S * V) ≤ 6 * bins.card * ε :=
    div_le_self (by positivity) hSV
  exact add_le_add hfirst hsecond

end TwoPointCorrelations
end MWalksRetainedBinSummation

section MWalksCanonicalBinSummation
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def canonicalRetainedPrefix (h l b : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (N : ℕ) : ℂ :=
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply E L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := canonicalTraceFamily h E W L eligible hL hW hE
  let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ data.pairs) z
  retainedPrimePrefix P Q Qp actualPaddingCoefficient (fun d q => (d, q) ∈ data.pairs)
    L (Real.exp (4 * J)) W (fun _ => actualPaddingDegreeCut Qp L)
    h (progressionEdgeGate h l b) keep N

theorem ModFiveThetaInput.eventually_canonical_bin_sum_uniform
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (_hh : 0 < h) (_hl : 0 < l) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (bins : Finset ℤ) (eligible : ℤ → ℕ → ℕ → Prop),
      (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
      ∀ (b : ℕ) (N : ℤ → ℕ), (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let R := Real.exp 1 * (2 * (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      ‖∑ j ∈ bins, canonicalRetainedPrefix h l b E W L (eligible j) hL hW hE (N j)‖ /
        totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η ≤
      (6 * bins.card * (l : ℝ) ^ 2 / L) * (R / W ^ J) +
        6 * bins.card * Real.exp (-L) := by
  obtain ⟨A, hA, hb⟩ := hprime.eventually_actual_retained_bin_uniform hBr
  refine ⟨A, hA, ?_⟩
  intro h l hh hl E hE hEl W hW
  have hb := hb h l hh hl E hE hEl W hW
  filter_upwards [hb, hprime.eventually_canonical_retained_mass E W hW] with L hb hm
  intro hL η hη hηone bins eligible he b N hN
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let S := paddingTiltNormalizer (paddingPrimeSupply E L)
  let V := ∏ j, primeHarmonicMass (P j)
  let R := Real.exp 1 * (2 * (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  have hmass := hm hL η hη
  have hbound (j : ℤ) (hj : j ∈ bins) :
      ‖canonicalRetainedPrefix h l b E W L (eligible j) hL hW hE (N j)‖ ≤
        3 * (l : ℝ) ^ 2 * S * R / L + 3 * Real.exp (-L) := by
    exact hb hL η hη hηone (eligible j) (he j hj) b (N j) (hN j hj)
  exact retained_bin_sum_mass_lower bins
    (fun j => canonicalRetainedPrefix h l b E W L (eligible j) hL hW hE (N j))
    S V (totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η)
    L l R (Real.exp (-L)) W J (paddingTiltNormalizer_one_le _) hW hmass.1
    (by linarith) hmass.2 (by positivity) (Real.exp_pos _).le hbound

theorem ModFiveThetaInput.eventually_canonical_bin_sum
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input)
    (h l : ℕ) (hh : 0 < h) (hl : 0 < l) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (bins : Finset ℤ) (eligible : ℤ → ℕ → ℕ → Prop),
      (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
      ∀ (b : ℕ) (N : ℤ → ℕ), (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let R := Real.exp 1 * (2 * (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      ‖∑ j ∈ bins, canonicalRetainedPrefix h l b E W L (eligible j) hL hW hE (N j)‖ /
        totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η ≤
      (6 * bins.card * (l : ℝ) ^ 2 / L) * (R / W ^ J) +
        6 * bins.card * Real.exp (-L) := by
  obtain ⟨A, hA, hbound⟩ := hprime.eventually_canonical_bin_sum_uniform hBr
  exact ⟨A, hA, hbound h l hh hl E hE hEl W hW⟩

end TwoPointCorrelations
end MWalksCanonicalBinSummation

section MWalksRetainedNumericalPrefix
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def retainedNumericalEdge {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (d q : ℕ) (n m : ℤ) : ℂ :=
  if gate d n m ∧ keep n ∧ keep m then
    retainedLiouvilleEdge Q u (eligible d) (actualPaddingVertex Qp)
      (centeredTuple d.primeFactors) L K (extra d)
      (fun z => (actualPaddingDegree (univ.biUnion P) z : ℝ) ≤ 6 * W * J ∧
        actualPaddingDegreeCut Qp L z) h d q n m
  else 0

lemma retainedPrimeEdge_eq_numerical {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (e : ((j : Fin J) → P j) × Q) (n m : ℤ) :
    retainedPrimeEdge P Q Qp u eligible L K W extra h gate keep e n m =
      retainedNumericalEdge P Q Qp u eligible L K W extra h gate keep
        (∏ j, (e.1 j).val) e.2.val n m := rfl

lemma retained_tuple_sum_eq_numerical {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (n : ℤ) :
    (∑ e : ((j : Fin J) → P j) × Q,
      retainedPrimeEdge P Q Qp u eligible L K W extra h gate keep e n
        (n + (h * e.2.val * ∏ j, (e.1 j).val : ℕ))) =
      ∑ d ∈ primeTupleDivisors P, ∑ q ∈ Q,
        retainedNumericalEdge P Q Qp u eligible L K W extra h gate keep d q n
          (n + (h * q * d : ℕ)) := by
  rw [Fintype.sum_prod_type, primeTupleDivisors, sum_image]
  · apply sum_congr rfl
    intro d _
    simp only [retainedPrimeEdge_eq_numerical]
    exact sum_coe_sort Q (fun q => retainedNumericalEdge P Q Qp u eligible
      L K W extra h gate keep (∏ j, (d j).val) q n
      (n + (h * q * ∏ j, (d j).val : ℕ)))
  · intro d _ e _ hde
    exact primeTuple_injective hprime hdisjoint hde

theorem retainedPrimePrefix_eq_numerical {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (N : ℕ) :
    retainedPrimePrefix P Q Qp u eligible L K W extra h gate keep N =
      positivePrefix (fun n => ∑ d ∈ primeTupleDivisors P, ∑ q ∈ Q,
        retainedNumericalEdge P Q Qp u eligible L K W extra h gate keep d q n
          ((n : ℤ) + (h * q * d : ℕ))) N / (N : ℂ) := by
  unfold retainedPrimePrefix
  simp_rw [retained_tuple_sum_eq_numerical P hprime hdisjoint]

lemma positivePrefix_real_denominator_le (F : ℕ → ℂ) (T : ℝ) (hT : 1 ≤ T) :
    ‖positivePrefix F ⌊T⌋₊ / (T : ℂ)‖ ≤
      ‖positivePrefix F ⌊T⌋₊ / (⌊T⌋₊ : ℂ)‖ := by
  have hN : 0 < ⌊T⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ T)).mpr (by simpa using hT)
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ T),
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (Nat.floor_le (by linarith))

end TwoPointCorrelations
end MWalksRetainedNumericalPrefix

section MWalksRetainedDeletionBridge
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma integerEdgeKeep_of_larger_eligibility (R : Finset ℕ) (u : ℕ → ℝ)
    (small large : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop)
    (hu : ∀ q ∈ R, 0 ≤ u q) (hsub : ∀ q ∈ R, small q → large q) (n : ℤ)
    (hk : integerEdgeKeep R u large g L K extra n) :
    integerEdgeKeep R u small g L K extra n := by
  refine ⟨?_, hk.2⟩
  apply le_trans _ hk.1
  unfold paddingDensity
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum
  intro q hq
  by_cases hs : small q ∧ (q : ℤ) ∣ n
  · have hl : large q ∧ (q : ℤ) ∣ n := ⟨hsub q hq hs.1, hs.2⟩
    rw [ite_eq_left hs, ite_eq_left hl]
  · simp only [hs, ite_false]
    split_ifs <;> first | exact hu q hq | exact le_rfl

lemma liouville_edge_norm_le_positive (d q : ℕ) (n m : ℤ) :
    ‖(actualPaddingCoefficient q * centeredTuple d.primeFactors n : ℝ) *
      integerLiouville n * integerLiouville m‖ ≤
      actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n := by
  calc
    _ = |actualPaddingCoefficient q * centeredTuple d.primeFactors n| *
        ‖integerLiouville n‖ * ‖integerLiouville m‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |actualPaddingCoefficient q * centeredTuple d.primeFactors n| * 1 * 1 := by
      gcongr <;> exact integerLiouville_norm_le_one _
    _ ≤ _ := by
      rw [mul_one, mul_one, abs_mul, abs_of_nonneg (actualPaddingCoefficient_nonneg q)]
      exact mul_le_mul_of_nonneg_left (abs_centeredTuple_le_positivePrimeWeight _ _)
        (actualPaddingCoefficient_nonneg q)

noncomputable def uncutNumericalEdge (R : Finset ℕ) (eligible : ℕ → ℕ → Prop)
    (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop) (d q : ℕ) (n m : ℤ) : ℂ :=
  if gate d n m ∧ q ∈ R ∧ eligible d q ∧ (q : ℤ) ∣ n ∧
      m = n + (h * q * d : ℕ) then
    (actualPaddingCoefficient q * centeredTuple d.primeFactors n : ℝ) *
      integerLiouville n * integerLiouville m
  else 0

lemma norm_sub_optional_le_two_costs (z retained : ℂ) (B : ℝ) (gn gm : Prop)
    (hB : ‖z‖ ≤ B) (hret : retained = z ∨ retained = 0)
    (hgood : gn → gm → retained = z) :
    ‖z - retained‖ ≤ (if gn then 0 else B) + (if gm then 0 else B) := by
  have hB0 := (norm_nonneg z).trans hB
  by_cases hn : gn <;> by_cases hm : gm
  · simp only [hn, hm, ite_true, hgood hn hm, sub_self, norm_zero, add_zero, le_refl]
  all_goals
    rcases hret with rfl | rfl <;> simp only [hn, hm, ite_true, ite_false,
      sub_self, sub_zero, norm_zero, zero_add, add_zero] <;> linarith

lemma retainedNumericalEdge_optional {J : ℕ} (P : Fin J → Finset ℕ)
    (R Q : Finset ℕ) (eligible : ℕ → ℕ → Prop) (L K W : ℝ) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (bad : ℤ → Prop) (d q : ℕ) (n m : ℤ) :
    retainedNumericalEdge P R Q actualPaddingCoefficient eligible L K W
      (fun _ => actualPaddingDegreeCut Q L) h gate (fun z => ¬bad z) d q n m =
        uncutNumericalEdge R eligible h gate d q n m ∨
    retainedNumericalEdge P R Q actualPaddingCoefficient eligible L K W
      (fun _ => actualPaddingDegreeCut Q L) h gate (fun z => ¬bad z) d q n m = 0 := by
  unfold retainedNumericalEdge retainedLiouvilleEdge uncutNumericalEdge
  split_ifs <;> simp_all

lemma retainedNumericalEdge_eq_uncut_of_good {J : ℕ} (P : Fin J → Finset ℕ)
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (bad : ℤ → Prop) (j : ℤ) (d q : ℕ) (n m : ℤ)
    (hsub : ∀ r ∈ R, eligible d r → actualPaddingBin η (c d) j r)
    (hn : integerEdgeKeep R actualPaddingCoefficient (actualPaddingBin η (c d) j)
        (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) n ∧
      (actualPaddingDegree (primeTuplePool P) n : ℝ) ≤ 6 * W * J ∧ ¬bad n)
    (hm : integerEdgeKeep R actualPaddingCoefficient (actualPaddingBin η (c d) j)
        (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) m ∧
      (actualPaddingDegree (primeTuplePool P) m : ℝ) ≤ 6 * W * J ∧ ¬bad m) :
    retainedNumericalEdge P R Q actualPaddingCoefficient eligible L K W
      (fun _ => actualPaddingDegreeCut Q L) h gate (fun z => ¬bad z) d q n m =
        uncutNumericalEdge R eligible h gate d q n m := by
  have hkn := integerEdgeKeep_of_larger_eligibility R actualPaddingCoefficient
    (eligible d) (actualPaddingBin η (c d) j) (actualPaddingVertex Q) L K
    (actualPaddingDegreeCut Q L) (fun r _ => actualPaddingCoefficient_nonneg r) hsub n hn.1
  have hkm := integerEdgeKeep_of_larger_eligibility R actualPaddingCoefficient
    (eligible d) (actualPaddingBin η (c d) j) (actualPaddingVertex Q) L K
    (actualPaddingDegreeCut Q L) (fun r _ => actualPaddingCoefficient_nonneg r) hsub m hm.1
  have hdn : (actualPaddingDegree (univ.biUnion P) n : ℝ) ≤ 6 * W * J := hn.2.1
  have hdm : (actualPaddingDegree (univ.biUnion P) m : ℝ) ≤ 6 * W * J := hm.2.1
  by_cases hg : gate d n m
  · simp only [retainedNumericalEdge, retainedLiouvilleEdge, uncutNumericalEdge,
      hn.2.2, hm.2.2, hkn, hkm, hdn, hdm, hn.1.2, hm.1.2, hg,
      and_true, true_and, not_false_eq_true, ite_true]
    congr 1
    apply propext
    tauto
  · simp only [retainedNumericalEdge, uncutNumericalEdge, hg, false_and, ite_false]

lemma positiveDeletionAtom_eq_good_cost {J : ℕ} (P : Fin J → Finset ℕ)
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (bad : ℤ → ℤ → Prop)
    (j : ℤ) (d q : ℕ) (n : ℤ) (he : eligible j d q) (hq : (q : ℤ) ∣ n)
    (hd : d.primeFactors.card = J) :
    positiveDeletionAtom (primeTuplePool P) Q R η c L K W eligible bad j d q n =
      if integerEdgeKeep R actualPaddingCoefficient (actualPaddingBin η (c d) j)
          (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) n ∧
        (actualPaddingDegree (primeTuplePool P) n : ℝ) ≤ 6 * W * J ∧ ¬bad j n
      then 0 else actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n := by
  have hf : (¬integerEdgeKeep R actualPaddingCoefficient (actualPaddingBin η (c d) j)
      (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) n ∨
      6 * W * J < (actualPaddingDegree (primeTuplePool P) n : ℝ) ∨ bad j n) ↔
      ¬(integerEdgeKeep R actualPaddingCoefficient (actualPaddingBin η (c d) j)
        (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) n ∧
        (actualPaddingDegree (primeTuplePool P) n : ℝ) ≤ 6 * W * J ∧ ¬bad j n) := by
    simp only [not_and_or, not_le, not_not]
  simp only [positiveDeletionAtom, he, hq, hd, ite_true, true_and, hf]
  split_ifs <;> simp_all

lemma positiveDeletionAtom_nonneg (P Q R : Finset ℕ) (η : ℝ) (c : ℕ → ℝ)
    (L K W : ℝ) (eligible : ℤ → ℕ → ℕ → Prop) (bad : ℤ → ℤ → Prop)
    (j : ℤ) (d q : ℕ) (n : ℤ) :
    0 ≤ positiveDeletionAtom P Q R η c L K W eligible bad j d q n := by
  unfold positiveDeletionAtom
  split_ifs <;> first
    | exact le_rfl
    | exact mul_nonneg (mul_nonneg (actualPaddingCoefficient_nonneg q)
        (positivePrimeWeight_nonneg _ _)) (by norm_num)

theorem uncut_sub_retained_edge_le {J : ℕ} (P : Fin J → Finset ℕ)
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (bad : ℤ → ℤ → Prop) (j : ℤ) (d q : ℕ) (n : ℤ)
    (hsub : ∀ r ∈ R, eligible j d r → actualPaddingBin η (c d) j r)
    (hd : d.primeFactors.card = J) :
    ‖uncutNumericalEdge R (eligible j) h gate d q n (n + (h * q * d : ℕ)) -
      retainedNumericalEdge P R Q actualPaddingCoefficient (eligible j) L K W
        (fun _ => actualPaddingDegreeCut Q L) h gate (fun z => ¬bad j z)
        d q n (n + (h * q * d : ℕ))‖ ≤
      positiveDeletionAtom (primeTuplePool P) Q R η c L K W eligible bad j d q n +
      positiveDeletionAtom (primeTuplePool P) Q R η c L K W eligible bad j d q
        (n + (h * q * d : ℕ)) := by
  let m := n + (h * q * d : ℕ)
  let z := uncutNumericalEdge R (eligible j) h gate d q n m
  let r := retainedNumericalEdge P R Q actualPaddingCoefficient (eligible j) L K W
    (fun _ => actualPaddingDegreeCut Q L) h gate (fun z => ¬bad j z) d q n m
  have hop : r = z ∨ r = 0 := retainedNumericalEdge_optional P R Q (eligible j)
    L K W h gate (bad j) d q n m
  by_cases ha : gate d n m ∧ q ∈ R ∧ eligible j d q ∧ (q : ℤ) ∣ n
  · have hmdiv : (q : ℤ) ∣ m := by
      dsimp [m]
      apply dvd_add ha.2.2.2
      exact_mod_cast (show q ∣ h * q * d from dvd_mul_of_dvd_left (dvd_mul_left q h) d)
    have hw : positivePrimeWeight d.primeFactors m = positivePrimeWeight d.primeFactors n := by
      have he : (h * q * d : ℕ) = (d : ℤ) * ((h * q : ℕ) : ℤ) := by push_cast; ring
      change positivePrimeWeight d.primeFactors (n + (h * q * d : ℕ)) = _
      rw [he, positivePrimeWeight_add_multiple]
    let good := fun t : ℤ =>
      integerEdgeKeep R actualPaddingCoefficient (actualPaddingBin η (c d) j)
        (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) t ∧
      (actualPaddingDegree (primeTuplePool P) t : ℝ) ≤ 6 * W * J ∧ ¬bad j t
    have hz : ‖z‖ ≤ actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n := by
      dsimp [z, uncutNumericalEdge]
      rw [ite_eq_left ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, rfl⟩]
      exact liouville_edge_norm_le_positive d q n m
    have hg : good n → good m → r = z :=
      fun hn hm => retainedNumericalEdge_eq_uncut_of_good P R Q η c L K W
        (eligible j) h gate (bad j) j d q n m hsub hn hm
    have hb := norm_sub_optional_le_two_costs z r
      (actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n)
      (good n) (good m) hz hop hg
    have hcn := positiveDeletionAtom_eq_good_cost P R Q η c L K W eligible bad j d q n
      ha.2.2.1 ha.2.2.2 hd
    have hcm := positiveDeletionAtom_eq_good_cost P R Q η c L K W eligible bad j d q m
      ha.2.2.1 hmdiv hd
    change ‖z - r‖ ≤ _
    rw [hcn, hcm, hw]
    by_cases hn : good n <;> by_cases hm : good m
    all_goals
      dsimp only [good] at hn hm hb
      simpa only [hn, hm, ite_true, ite_false] using hb
  · have hz : z = 0 := by
      dsimp [z, uncutNumericalEdge]
      exact ite_eq_right (fun hcond => ha ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1⟩)
    have hr : r = 0 := hop.elim (fun he => he.trans hz) id
    change ‖z - r‖ ≤ _
    rw [hz, hr, sub_self, norm_zero]
    exact add_nonneg
      (positiveDeletionAtom_nonneg (primeTuplePool P) Q R η c L K W eligible bad j d q n)
      (positiveDeletionAtom_nonneg (primeTuplePool P) Q R η c L K W eligible bad j d q m)

end TwoPointCorrelations
end MWalksRetainedDeletionBridge

section MBoundsPrefixDeletionBridge
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma normalized_prefix_difference_le (F G : ℕ → ℂ) (cost : ℕ → ℝ) (N : ℕ)
    (hb : ∀ n, ‖F n - G n‖ ≤ cost n) :
    ‖positivePrefix F N / (N : ℂ) - positivePrefix G N / (N : ℂ)‖ ≤
      uniformAverage (fun x : Fin N => cost (x.val + 1)) := by
  rw [← sub_div]
  have he : positivePrefix F N - positivePrefix G N = positivePrefix (fun n => F n - G n) N := by
    simp only [positivePrefix, sum_sub_distrib]
  rw [he, norm_div, Complex.norm_natCast]
  unfold positivePrefix uniformAverage
  rw [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun x => cost (x + 1)) N]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (norm_sum_le _ _).trans (sum_le_sum (fun n _ => hb (n + 1)))

noncomputable def uncutPrimePrefix {J : ℕ} (P : Fin J → Finset ℕ)
    (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (N : ℕ) : ℂ :=
  positivePrefix (fun n => ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
    uncutNumericalEdge R eligible h gate d q n ((n : ℤ) + (h * q * d : ℕ))) N / (N : ℂ)

theorem uncut_sub_retained_prefix_le {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i k, k ≠ i → Disjoint (P i) (P k))
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (bad : ℤ → ℤ → Prop) (j : ℤ) (N : ℕ)
    (hsub : ∀ d ∈ primeTupleDivisors P, ∀ q ∈ R,
      eligible j d q → actualPaddingBin η (c d) j q) :
    ‖uncutPrimePrefix P R (eligible j) h gate N -
      retainedPrimePrefix P R Q actualPaddingCoefficient (eligible j) L K W
        (fun _ => actualPaddingDegreeCut Q L) h gate (fun z => ¬bad j z) N‖ ≤
      (∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        uniformAverage (fun x : Fin N => positiveDeletionAtom (primeTuplePool P) Q R
          η c L K W eligible bad j d q ((x.val + 1 : ℕ) : ℤ))) +
      (∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        uniformAverage (fun x : Fin N => positiveDeletionAtom (primeTuplePool P) Q R
          η c L K W eligible bad j d q (((x.val + 1 : ℕ) : ℤ) + (h * q * d : ℕ)))) := by
  rw [retainedPrimePrefix_eq_numerical P hprime hdisjoint]
  unfold uncutPrimePrefix
  have hb (n : ℕ) :
      ‖(∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        uncutNumericalEdge R (eligible j) h gate d q n ((n : ℤ) + (h * q * d : ℕ))) -
        (∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        retainedNumericalEdge P R Q actualPaddingCoefficient (eligible j) L K W
          (fun _ => actualPaddingDegreeCut Q L) h gate (fun z => ¬bad j z)
          d q n ((n : ℤ) + (h * q * d : ℕ)))‖ ≤
      ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        (positiveDeletionAtom (primeTuplePool P) Q R η c L K W eligible bad j d q n +
        positiveDeletionAtom (primeTuplePool P) Q R η c L K W eligible bad j d q
          ((n : ℤ) + (h * q * d : ℕ))) := by
    simp only [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro d hd
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro q _
    exact uncut_sub_retained_edge_le P R Q η c L K W eligible h gate bad j d q n
      (hsub d hd) (primeTupleDivisors_arithmetic P hprime hdisjoint hd).2.1
  have hp := normalized_prefix_difference_le _ _ _ N hb
  apply hp.trans_eq
  have hadd (f g : Fin N → ℝ) : uniformAverage (fun x => f x + g x) =
      uniformAverage f + uniformAverage g := by
    simp only [uniformAverage, sum_add_distrib, add_div]
  simp only [uniformAverage_finset_sum, hadd, sum_add_distrib]

end TwoPointCorrelations
end MBoundsPrefixDeletionBridge

section MWalksRetainedEligibility
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma canonicalTraceFamily_pair_on_pool (h : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (d q : ℕ)
    (hd : d ∈ primeTupleDivisors
      (centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)))
    (hq : q ∈ boundedPaddingDivisors (paddingPrimeSupply E L) ⌊100 * Real.log L⌋₊) :
    (d, q) ∈ (canonicalTraceFamily h E W L eligible hL hW hE).pairs ↔ eligible d q := by
  rw [canonicalTraceFamily, actualProhibitedPrimeFamily_pairs]
  simp only [hd, (mem_filter.mp hq).1, (mem_filter.mp hq).2, true_and]

lemma integerEdgeKeep_congr_eligible (R : Finset ℕ) (u : ℕ → ℝ)
    (e f : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop)
    (hef : ∀ q ∈ R, e q ↔ f q) (n : ℤ) :
    integerEdgeKeep R u e g L K extra n ↔ integerEdgeKeep R u f g L K extra n := by
  have he : paddingDensity R u e g n = paddingDensity R u f g n := by
    unfold paddingDensity
    congr 1
    apply sum_congr rfl
    intro q hq
    simp only [hef q hq]
  simp only [integerEdgeKeep, he]

lemma retainedNumericalEdge_congr_eligible {J : ℕ} (P : Fin J → Finset ℕ)
    (R Q : Finset ℕ) (u : ℕ → ℝ) (e f : ℕ → ℕ → Prop) (L K W : ℝ)
    (extra : ℕ → ℤ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (keep : ℤ → Prop) (d q : ℕ) (n m : ℤ) (hq : q ∈ R)
    (hef : ∀ r ∈ R, e d r ↔ f d r) :
    retainedNumericalEdge P R Q u e L K W extra h gate keep d q n m =
      retainedNumericalEdge P R Q u f L K W extra h gate keep d q n m := by
  have hk := integerEdgeKeep_congr_eligible R u (e d) (f d)
    (actualPaddingVertex Q) L K (extra d) hef
  simp only [retainedNumericalEdge, retainedLiouvilleEdge, hef q hq, hk]
  split_ifs <;> rfl

lemma retainedPrimePrefix_congr_eligible {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i k, k ≠ i → Disjoint (P i) (P k))
    (R Q : Finset ℕ) (u : ℕ → ℝ) (e f : ℕ → ℕ → Prop) (L K W : ℝ)
    (extra : ℕ → ℤ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (keep : ℤ → Prop) (N : ℕ)
    (hef : ∀ d ∈ primeTupleDivisors P, ∀ q ∈ R, e d q ↔ f d q) :
    retainedPrimePrefix P R Q u e L K W extra h gate keep N =
      retainedPrimePrefix P R Q u f L K W extra h gate keep N := by
  rw [retainedPrimePrefix_eq_numerical P hprime hdisjoint,
    retainedPrimePrefix_eq_numerical P hprime hdisjoint]
  congr 2
  funext n
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro q hq
  exact retainedNumericalEdge_congr_eligible P R Q u e f L K W extra h gate keep
    d q n ((n : ℤ) + (h * q * d : ℕ)) hq (hef d hd)

end TwoPointCorrelations
end MWalksRetainedEligibility

section MWalksCanonicalCorrelationDeletion
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def canonicalUncutPrefix (h l b : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (N : ℕ) : ℂ :=
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let R := boundedPaddingDivisors (paddingPrimeSupply E L) ⌊100 * Real.log L⌋₊
  uncutPrimePrefix P R eligible h (progressionEdgeGate h l b) N

lemma canonical_uncut_sub_retained_prefix (h l b : ℕ) (E : Finset ℕ)
    (W L η : ℝ) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (c : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop) (j : ℤ) (N : ℕ)
    (hbin : ∀ d q, eligible j d q → actualPaddingBin η (c d) j q) :
    let J := primeSupplyCount W L
    let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
    let Q := paddingPrimeSupply E L
    let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
    let bad := fun k n => ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
      (fun d q => (d, q) ∈ (canonicalTraceFamily h E W L (eligible k) hL hW hE).pairs) n
    ‖canonicalUncutPrefix h l b E W L (eligible j) N -
      canonicalRetainedPrefix h l b E W L (eligible j) hL hW hE N‖ ≤
      (∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        uniformAverage (fun x : Fin N => positiveDeletionAtom (primeTuplePool P) Q R
          η c L (Real.exp (4 * J)) W eligible bad j d q ((x.val + 1 : ℕ) : ℤ))) +
      (∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        uniformAverage (fun x : Fin N => positiveDeletionAtom (primeTuplePool P) Q R
          η c L (Real.exp (4 * J)) W eligible bad j d q
            (((x.val + 1 : ℕ) : ℤ) + (h * q * d : ℕ)))) := by
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  let bad := fun k n => ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ (canonicalTraceFamily h E W L (eligible k) hL hW hE).pairs) n
  let active := fun d q => (d, q) ∈ (canonicalTraceFamily h E W L (eligible j) hL hW hE).pairs
  have hp : ∀ i, ∀ p ∈ P i, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hd : ∀ i k, k ≠ i → Disjoint (P i) (P k) := centeredPrimeBands_disjoint _ _ _ _
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW)
  have hcongr := retainedPrimePrefix_congr_eligible P hp hd R Q actualPaddingCoefficient
    active (eligible j) L (Real.exp (4 * J)) W (fun _ => actualPaddingDegreeCut Q L)
    h (progressionEdgeGate h l b) (fun z => ¬bad j z) N
    (fun d hd q hq => canonicalTraceFamily_pair_on_pool h E W L (eligible j) hL hW hE d q hd hq)
  change ‖uncutPrimePrefix P R (eligible j) h (progressionEdgeGate h l b) N -
    retainedPrimePrefix P R Q actualPaddingCoefficient active L (Real.exp (4 * J)) W
      (fun _ => actualPaddingDegreeCut Q L) h (progressionEdgeGate h l b)
      (fun z => ¬bad j z) N‖ ≤ _
  rw [hcongr]
  exact uncut_sub_retained_prefix_le P hp hd R Q η c L (Real.exp (4 * J)) W
    eligible h (progressionEdgeGate h l b) bad j N (fun d _ q _ => hbin d q)

lemma prefix_start_one_add (n : ℕ) : (1 : ℤ) + n = ((n + 1 : ℕ) : ℤ) := by
  push_cast
  ring

lemma canonical_weighted_correlation_deletion (h l b : ℕ) (E : Finset ℕ)
    (W L η : ℝ) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (bins : Finset ℤ)
    (c : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop) (N : ℤ → ℕ) (v : ℤ → ℂ)
    (hbin : ∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (c d) j q)
    (hv : ∀ j ∈ bins, ‖v j‖ ≤ 1) :
    ‖(∑ j ∈ bins, v j * canonicalUncutPrefix h l b E W L (eligible j) (N j)) -
      (∑ j ∈ bins, v j * canonicalRetainedPrefix h l b E W L (eligible j) hL hW hE (N j))‖ ≤
      canonicalShiftedSourceDeletion h E W L η (Real.exp (4 * primeSupplyCount W L))
        hL hW hE bins c eligible (fun _ _ _ => 0) (fun _ => 1) N +
      canonicalShiftedSourceDeletion h E W L η (Real.exp (4 * primeSupplyCount W L))
        hL hW hE bins c eligible (fun _ d q => (h * q * d : ℕ)) (fun _ => 1) N := by
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ bins, ‖canonicalUncutPrefix h l b E W L (eligible j) (N j) -
        canonicalRetainedPrefix h l b E W L (eligible j) hL hW hE (N j)‖ := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hv j hj) (norm_nonneg _)
    _ ≤ ∑ j ∈ bins, _ := sum_le_sum (fun j hj =>
      canonical_uncut_sub_retained_prefix h l b E W L η hL hW hE c eligible j (N j) (hbin j hj))
    _ = _ := by
      simp only [canonicalShiftedSourceDeletion, Nat.cast_one, prefix_start_one_add,
        sum_add_distrib, add_zero]

end TwoPointCorrelations
end MWalksCanonicalCorrelationDeletion

section MShortIntervalsMRTScale
namespace TwoPointCorrelations

open Filter

lemma eventually_four_log_le_small_power :
    ∀ᶠ L : ℝ in atTop, 4 * Real.log L ≤ L ^ (39 / 200 : ℝ) := by
  have hh := (isLittleO_log_rpow_atTop
    (show 0 < (39 / 200 : ℝ) by norm_num)).bound (show 0 < (1 / 4 : ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop 1, hh] with L hL h
  have hLp : 0 < L := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLp _)] at h
  linarith

theorem eventually_mrtShortError_scale :
    ∀ᶠ L : ℝ in atTop, ∀ X D : ℕ,
      (1 / 2 : ℝ) * L ^ (199 / 200 : ℝ) ≤ Real.log D →
      Real.log D ≤ 2 * L → L ^ (560 : ℝ) ≤ Real.log X →
      mrtShortError X D ≤ 2 * L ^ (-4 / 5 : ℝ) := by
  filter_upwards [eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_four_log_le_small_power] with L hL hlog hsmall
  intro X D hDlower hDupper hXlower
  have hLp : 0 < L := by linarith
  have hDlog : 0 < Real.log (D : ℝ) :=
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos hLp _)).trans_le hDlower
  have hloglog : Real.log (Real.log (D : ℝ)) ≤ 2 * Real.log L := by
    have hh := Real.log_le_log hDlog hDupper
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hLp.ne'] at hh
    have htwo : Real.log 2 ≤ 1 := by
      have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hfirst : Real.log (Real.log (D : ℝ)) / Real.log D ≤ L ^ (-4 / 5 : ℝ) := by
    calc
      _ ≤ (2 * Real.log L) / Real.log D := div_le_div_of_nonneg_right hloglog hDlog.le
      _ ≤ (2 * Real.log L) / ((1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hDlower
      _ = (4 * Real.log L) / L ^ (199 / 200 : ℝ) := by ring
      _ ≤ L ^ (39 / 200 : ℝ) / L ^ (199 / 200 : ℝ) :=
        div_le_div_of_nonneg_right hsmall (by positivity)
      _ = L ^ (-4 / 5 : ℝ) := by rw [← Real.rpow_sub hLp]; norm_num
  have hsecond : (Real.log (X : ℝ)) ^ (-1 / 700 : ℝ) ≤ L ^ (-4 / 5 : ℝ) := by
    calc
      _ ≤ (L ^ (560 : ℝ)) ^ (-1 / 700 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLp _) hXlower (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hLp.le]; norm_num
  exact add_le_add hfirst hsecond |>.trans_eq (by ring)

theorem eventually_mrtShortError_cutoffs :
    ∀ᶠ L : ℝ in atTop, ∀ X D : ℕ,
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ D →
      (D : ℝ) ≤ Real.exp (2 * L) →
      Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ X →
      mrtShortError X D ≤ 2 * L ^ (-4 / 5 : ℝ) := by
  have hsmall := (tendsto_rpow_atTop
    (show 0 < (199 / 200 : ℝ) by norm_num)).eventually
      (eventually_ge_atTop (2 * Real.log 2))
  have hlarge := (tendsto_rpow_atTop
    (show 0 < (440 : ℝ) by norm_num)).eventually (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop 1, eventually_mrtShortError_scale, hsmall, hlarge]
    with L hL hscale hs hl
  intro X D hDlower hDupper hXlower
  have hLp : 0 < L := by linarith
  have hDp : (0 : ℝ) < D :=
    (mul_pos (by norm_num) (Real.exp_pos _)).trans_le hDlower
  apply hscale X D
  · have hh := Real.log_le_log (show (0 : ℝ) < (1 / 2 : ℝ) *
        Real.exp (L ^ (199 / 200 : ℝ)) by positivity) hDlower
    rw [Real.log_mul (by norm_num : (1 / 2 : ℝ) ≠ 0) (Real.exp_ne_zero _),
      Real.log_exp] at hh
    have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [hhalf] at hh
    linarith
  · have hh := Real.log_le_log hDp hDupper
    simpa only [Real.log_exp] using hh
  · have hh := Real.log_le_log (Real.exp_pos _) hXlower
    rw [Real.log_exp] at hh
    have hp : (1 / 2 : ℝ) * L ^ (1000 : ℝ) ≥ L ^ (560 : ℝ) := by
      have he : L ^ (1000 : ℝ) = L ^ (560 : ℝ) * L ^ (440 : ℝ) := by
        rw [← Real.rpow_add hLp]
        norm_num
      rw [he]
      nlinarith [Real.rpow_pos_of_pos hLp (560 : ℝ)]
    exact hp.trans hh

theorem MRTLiouvilleShortInput.progression_window_scale (hMRT : MRTLiouvilleShortInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ (Y D l : ℕ),
      1 ≤ Y → 10 ≤ D → D ≤ Y + 1 →
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ D →
      (D : ℝ) ≤ Real.exp (2 * L) →
      Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ (Y + 1 : ℕ) →
      ∀ [NeZero l] (a : ZMod l) (θ : AddCircle (1 : ℝ)),
        (∑ v ∈ Finset.range Y,
          ‖forwardWindowPolynomial (progressionSequence liouville l a) D (v + 1) θ‖) ≤
            C * Y * D * L ^ (-4 / 5 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := hMRT.progression_window_polynomials
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [eventually_mrtShortError_cutoffs, eventually_ge_atTop 1]
    with L hscale hL
  intro Y D l hY hD hDY hDlower hDupper hYlower _ a θ
  have he := hscale (Y + 1) D hDlower hDupper hYlower
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hLp : 0 < L := by linarith
  calc
    _ ≤ C * (D : ℝ) * (Y + 1 : ℕ) * mrtShortError (Y + 1) D :=
      hbound Y D l hD hDY a θ
    _ ≤ C * (D : ℝ) * (Y + 1 : ℕ) * (2 * L ^ (-4 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ C * (D : ℝ) * (2 * Y) * (2 * L ^ (-4 / 5 : ℝ)) := by
      have hy : ((Y + 1 : ℕ) : ℝ) ≤ 2 * Y := by push_cast; linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hy (by positivity)) (by positivity)
    _ = _ := by ring

end TwoPointCorrelations
end MShortIntervalsMRTScale

section MBoundsRoughShiftScale
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma rough_reciprocal_mass_le_sup (Z : Finset ℕ) (h : ℕ) (U : ℝ)
    (hU : ‖roughFourierPolynomial Z h 0‖ ≤ U) :
    (∑ z ∈ Z, (z : ℝ)⁻¹) ≤ U := by
  have he : roughFourierPolynomial Z h 0 = ((∑ z ∈ Z, (z : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp only [roughFourierPolynomial, fourierPolynomial, fourier_eval_zero, mul_one,
      Complex.ofReal_sum, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [he, Complex.norm_real, Real.norm_of_nonneg
    (sum_nonneg (fun z _ => by positivity))] at hU
  exact hU

lemma rough_window_sqrt_bound (D h : ℕ) :
    Real.sqrt (D : ℝ) * Real.sqrt ((2 * (h : ℝ) + 1) * D) ≤
      (2 * (h : ℝ) + 1) * D := by
  have ht : (D : ℝ) ≤ (2 * (h : ℝ) + 1) * D := by
    nlinarith [show (0 : ℝ) ≤ (h : ℝ) * D by positivity]
  calc
    _ ≤ Real.sqrt ((2 * (h : ℝ) + 1) * D) *
        Real.sqrt ((2 * (h : ℝ) + 1) * D) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht) (Real.sqrt_nonneg _)
    _ = _ := by rw [← pow_two, Real.sq_sqrt (by positivity)]

lemma rough_fourier_exponent_identity (L : ℝ) (hL : 0 < L) :
    L ^ (-99 / 100 : ℝ) * L ^ (-4 / 5 : ℝ) * L ^ (-99 / 25 : ℝ) /
        (L ^ (-21 / 20 : ℝ)) ^ (4 : ℕ) = L ^ (-31 / 20 : ℝ) := by
  have hp : (L ^ (-21 / 20 : ℝ)) ^ (4 : ℕ) = L ^ ((-21 / 20 : ℝ) * 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num
  rw [hp, ← Real.rpow_add hL, ← Real.rpow_add hL, ← Real.rpow_sub hL]
  norm_num

lemma rough_low_term_bound (D h Y : ℕ) (hD : 0 < D) (hY : 0 < Y)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (ε * ((Y : ℝ) * (Real.sqrt D * Real.sqrt ((2 * (h : ℝ) + 1) * D)))) /
      ((Y : ℝ) * D) ≤ (2 * (h : ℝ) + 1) * ε := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  calc
    _ ≤ (ε * ((Y : ℝ) * ((2 * (h : ℝ) + 1) * D))) / ((Y : ℝ) * D) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (rough_window_sqrt_bound D h) hYr.le) hε)
        (mul_pos hYr hDr).le
    _ = _ := by field_simp

lemma rough_high_term_identity (D h Y : ℕ) (hD : 0 < D) (hY : 0 < Y)
    (L U V K : ℝ) (hL : 0 < L) :
    (((U * L ^ (-99 / 100 : ℝ)) * ((2 * (h : ℝ) + 1) * D) *
        (K * Y * D * L ^ (-4 / 5 : ℝ)) / (L ^ (-21 / 20 : ℝ)) ^ (4 : ℕ)) *
        (V / D * L ^ (-99 / 25 : ℝ))) / ((Y : ℝ) * D) =
      (2 * (h : ℝ) + 1) * U * V * K * L ^ (-31 / 20 : ℝ) := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hYr : (Y : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  have hpow : L ^ (-21 / 20 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  calc
    _ = ((2 * (h : ℝ) + 1) * U * V * K) *
        (L ^ (-99 / 100 : ℝ) * L ^ (-4 / 5 : ℝ) * L ^ (-99 / 25 : ℝ) /
          (L ^ (-21 / 20 : ℝ)) ^ (4 : ℕ)) := by
      field_simp
    _ = _ := by rw [rough_fourier_exponent_identity L hL]

theorem rough_shift_power_bound (f g : ℕ → ℂ) (hf : OneBounded f)
    (hg : OneBounded g) (Z : Finset ℕ) (D h Y : ℕ) (hD : 0 < D) (hY : 0 < Y)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) (L U V K : ℝ)
    (hL : 1 ≤ L) (hU : 0 ≤ U) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hendpoint : (D : ℝ) / Y ≤ L ^ (-21 / 20 : ℝ))
    (hB : ∀ θ, ‖roughFourierPolynomial Z h θ‖ ≤ U * L ^ (-99 / 100 : ℝ))
    (hfourth : (∫ θ, ‖roughFourierPolynomial Z h θ‖ ^ 4
      ∂AddCircle.haarAddCircle) ≤ V / D * L ^ (-99 / 25 : ℝ))
    (hF : ∀ θ, (∑ v ∈ range Y, ‖forwardWindowPolynomial f D (v + 1) θ‖) ≤
      K * Y * D * L ^ (-4 / 5 : ℝ)) :
    ‖roughShiftAverage f g Z h Y‖ ≤
      (2 * U + (2 * (h : ℝ) + 1) + (2 * (h : ℝ) + 1) * U * V * K) *
        L ^ (-21 / 20 : ℝ) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hmass : (∑ z ∈ Z, (z : ℝ)⁻¹) ≤ U := by
    apply (rough_reciprocal_mass_le_sup Z h _ (hB 0)).trans
    have hp : L ^ (-99 / 100 : ℝ) ≤ 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hL (show (-99 / 100 : ℝ) ≤ 0 by norm_num)
    exact (mul_le_mul_of_nonneg_left hp hU).trans_eq (mul_one U)
  have he : 2 * (D : ℝ) / Y * (∑ z ∈ Z, (z : ℝ)⁻¹) ≤
      2 * U * L ^ (-21 / 20 : ℝ) := by
    calc
      _ = 2 * ((D : ℝ) / Y) * (∑ z ∈ Z, (z : ℝ)⁻¹) := by ring
      _ ≤ 2 * L ^ (-21 / 20 : ℝ) * U :=
        mul_le_mul (mul_le_mul_of_nonneg_left hendpoint (by norm_num)) hmass
          (sum_nonneg (fun z _ => by positivity)) (by positivity)
      _ = _ := by ring
  have hraw := rough_shift_average_bound f g hf hg Z D h Y hD hY hZ
    (L ^ (-21 / 20 : ℝ)) (U * L ^ (-99 / 100 : ℝ))
    (V / D * L ^ (-99 / 25 : ℝ)) (K * Y * D * L ^ (-4 / 5 : ℝ))
    (Real.rpow_pos_of_pos hLp _) (by positivity) (by positivity) hB hfourth hF
  have hlow := rough_low_term_bound D h Y hD hY
    (L ^ (-21 / 20 : ℝ)) (Real.rpow_nonneg hLp.le _)
  have hhigh := rough_high_term_identity D h Y hD hY L U V K hLp
  have hgap : L ^ (-31 / 20 : ℝ) ≤ L ^ (-21 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  apply hraw.trans
  rw [add_div, hhigh]
  have ht := mul_le_mul_of_nonneg_left hgap
    (show 0 ≤ (2 * (h : ℝ) + 1) * U * V * K by positivity)
  nlinarith

end TwoPointCorrelations
end MBoundsRoughShiftScale

section MBoundsRoughShiftEndpoints
namespace TwoPointCorrelations

open Filter

theorem rough_shift_ratio (L : ℝ) (hL : 10 ≤ L) (D Y : ℕ)
    (hD : (D : ℝ) ≤ Real.exp (2 * L))
    (hY : Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ Y) :
    (D : ℝ) / Y ≤ L ^ (-21 / 20 : ℝ) := by
  have hL₁ : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hYp : (0 : ℝ) < Y := (Real.exp_pos _).trans_le hY
  have hp : L ^ (2 : ℝ) ≤ L ^ (1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have hsq : (10 : ℝ) * L ≤ L ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hL hLp.le
    nlinarith only [hh]
  have hlog : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hLp).trans (by linarith)
  have hgap : 2 * L - (1 / 2 : ℝ) * L ^ (1000 : ℝ) ≤
      Real.log L * (-21 / 20 : ℝ) := by
    norm_num only [Real.rpow_two] at hp
    nlinarith only [hp, hsq, hlog, hL]
  calc
    _ ≤ Real.exp (2 * L) / Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) :=
      div_le_div₀ (Real.exp_pos _).le hD (Real.exp_pos _) hY
    _ = Real.exp (2 * L - (1 / 2 : ℝ) * L ^ (1000 : ℝ)) := (Real.exp_sub _ _).symm
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos hLp (-21 / 20 : ℝ)]
      exact Real.exp_le_exp.mpr hgap

theorem eventually_rough_interval_lower :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℕ,
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ D → 10 ≤ D := by
  have hg := ((Real.tendsto_exp_atTop.comp
    (tendsto_rpow_atTop (show 0 < (199 / 200 : ℝ) by norm_num))).const_mul_atTop
      (show (0 : ℝ) < 1 / 2 by norm_num)).eventually (eventually_ge_atTop 10)
  filter_upwards [hg] with L hL
  intro D hD
  exact_mod_cast hL.trans hD

end TwoPointCorrelations
end MBoundsRoughShiftEndpoints

section MBoundsExtractedWindowScale
namespace TwoPointCorrelations

lemma extracted_window_lower (L T : ℝ) (u : ℕ) (hL : 1000 ≤ L)
    (hu : 0 < u) (hT : Real.exp (L ^ (1000 : ℝ)) ≤ T)
    (hupper : (u : ℝ) ≤ Real.exp (100 * L ^ 2 + 2 * L)) :
    Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ ((⌊T⌋₊ / u : ℕ) : ℝ) := by
  have hLp : 0 < L := by linarith
  have hLone : 1 ≤ L := by linarith
  have hp : L ^ (4 : ℕ) ≤ L ^ (1000 : ℝ) := by
    simpa only [Real.rpow_ofNat] using
      Real.rpow_le_rpow_of_exponent_le hLone (show (4 : ℝ) ≤ 1000 by norm_num)
  have hsq : (1000 : ℝ) ≤ L ^ 2 := by nlinarith
  have hfour : 1000 * L ^ 2 ≤ L ^ (4 : ℕ) := by
    calc
      _ ≤ (L ^ 2) * (L ^ 2) := mul_le_mul_of_nonneg_right hsq (sq_nonneg L)
      _ = _ := by ring
  have hgap : 3 ≤ (1 / 2 : ℝ) * L ^ (1000 : ℝ) - (100 * L ^ 2 + 2 * L) := by
    nlinarith
  have he : 4 ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ) - (100 * L ^ 2 + 2 * L)) := by
    linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ) - (100 * L ^ 2 + 2 * L))]
  let E := Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ))
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hup : (0 : ℝ) < u := by exact_mod_cast hu
  have huone : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hEu : 1 ≤ E * u := one_le_mul_of_one_le_of_one_le hE huone
  have hsmall : 4 * (E * u) ≤ T := by
    apply le_trans _ hT
    calc
      _ ≤ 4 * (E * Real.exp (100 * L ^ 2 + 2 * L)) := by gcongr
      _ = 4 * Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ) + (100 * L ^ 2 + 2 * L)) := by
        congr 1
        exact (Real.exp_add _ _).symm
      _ ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ) - (100 * L ^ 2 + 2 * L)) *
          Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ) + (100 * L ^ 2 + 2 * L)) := by
        exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hfloor : 2 * (E * u) ≤ (⌊T⌋₊ : ℝ) := by
    have ht := Nat.lt_floor_add_one T
    nlinarith
  have hdiv : (⌊T⌋₊ : ℝ) < (u : ℝ) * (((⌊T⌋₊ / u : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ ⌊T⌋₊ hu
  have hratio : 2 * E < ((⌊T⌋₊ / u : ℕ) : ℝ) + 1 := by
    apply (mul_lt_mul_iff_right₀ hup).mp
    nlinarith
  change E ≤ _
  linarith

end TwoPointCorrelations
end MBoundsExtractedWindowScale

section MBoundsRoughLiouvilleShifts
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem rough_liouville_shifts (hM : PrimeReciprocalInput)
    (hMRT : MRTLiouvilleShortInput) (h : ℕ) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ Y D l : ℕ,
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ D →
      (D : ℝ) ≤ Real.exp (2 * L) →
      Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ Y →
      ∀ [NeZero l] (a : ZMod l) (Z : Finset ℕ),
      (∀ z ∈ Z, D ≤ z ∧ z < D + D ∧
        avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) →
      ‖roughShiftAverage (progressionSequence liouville l a) liouville Z h Y‖ ≤
        C * L ^ (-21 / 20 : ℝ) := by
  obtain ⟨U, V, hU, hV, hFourier⟩ := hM.rough_fourier
  obtain ⟨K, hK, hWindow⟩ := hMRT.progression_window_scale
  let C := 2 * U + (2 * (h : ℝ) + 1) + (2 * (h : ℝ) + 1) * U * V * K
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hFourier, hWindow, eventually_rough_interval_lower,
    eventually_ge_atTop 10] with L hFourierL hWindowL hLowerL hL
  intro Y D l hDlower hDupper hYlower _ a Z hZ
  have hL₁ : 1 ≤ L := by linarith
  have hD₁₀ : 10 ≤ D := hLowerL D hDlower
  have hYp : (0 : ℝ) < Y := (Real.exp_pos _).trans_le hYlower
  have hYN : 0 < Y := by exact_mod_cast hYp
  have hratio := rough_shift_ratio L hL D Y hDupper hYlower
  have hrat₁ : (D : ℝ) / Y ≤ 1 := hratio.trans (by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hL₁ (show (-21 / 20 : ℝ) ≤ 0 by norm_num))
  have hDY : D ≤ Y := by exact_mod_cast (div_le_one hYp).mp hrat₁
  have hYplus : Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ (Y + 1 : ℕ) :=
    hYlower.trans (by exact_mod_cast Nat.le_succ Y)
  obtain ⟨hB, hFourth⟩ := hFourierL D h hDlower hh Z hZ
  exact rough_shift_power_bound (progressionSequence liouville l a) liouville
    (liouville_oneBounded.progressionSequence l a) liouville_oneBounded Z D h Y
    (by omega) hYN (fun z hz => by have := (hZ z hz).2.1; omega)
    L U V K hL₁ hU.le hV.le hK.le hratio hB hFourth
    (fun θ => hWindowL Y D l (by omega) hD₁₀ (by omega)
      hDlower hDupper hYplus a θ)

end TwoPointCorrelations
end MBoundsRoughLiouvilleShifts

section MBoundsWeightedShiftParameters
namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma rough_coefficient_mass_le_one (Z : Finset ℕ) (c : ℕ → ℂ) (D : ℕ)
    (hD : 0 < D) (hZ : ∀ z ∈ Z, D ≤ z ∧ z < D + D)
    (hc : ∀ z ∈ Z, ‖c z‖ ≤ 1) :
    (∑ z ∈ Z, ‖c z / (z : ℂ)‖) ≤ 1 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hcard : Z.card ≤ D := by
    have ht := card_le_card (show Z ⊆ Ico D (D + D) from
      fun z hz => mem_Ico.mpr (hZ z hz))
    simpa using ht
  calc
    _ ≤ ∑ _z ∈ Z, (D : ℝ)⁻¹ := sum_le_sum
      (rough_coefficient_norm_le Z c D hDr
        (fun z hz => by exact_mod_cast (hZ z hz).1) hc)
    _ = Z.card / (D : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hDr).mpr (by exact_mod_cast hcard)

lemma weighted_shift_high_identity (D h Y : ℕ) (hD : 0 < D) (hY : 0 < Y)
    (q η U V K : ℝ) (hη : 0 < η) :
    (((U * q) * ((2 * (h : ℝ) + 1) * D) *
        (K * Y * D * q) / η ^ 4) * (V / D * q ^ 4)) / ((Y : ℝ) * D) =
      ((2 * (h : ℝ) + 1) * U * V * K) * (q ^ 6 / η ^ 4) := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hYr : (Y : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  field_simp

theorem weighted_rough_shift_parameter_bound (f g : ℕ → ℂ) (hf : OneBounded f)
    (hg : OneBounded g) (Z : Finset ℕ) (c : ℕ → ℂ) (D h Y : ℕ)
    (hD : 0 < D) (hY : 0 < Y) (hZ : ∀ z ∈ Z, z ≤ 2 * D)
    (q η U V K : ℝ) (hq : 0 ≤ q) (hη : 0 < η)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hmass : (∑ z ∈ Z, ‖c z / (z : ℂ)‖) ≤ 1)
    (hendpoint : (D : ℝ) / Y ≤ η) (hgap : q ^ 6 ≤ η ^ 5)
    (hB : ∀ θ, ‖weightedRoughFourier Z c h θ‖ ≤ U * q)
    (hfourth : (∫ θ, ‖weightedRoughFourier Z c h θ‖ ^ 4
      ∂AddCircle.haarAddCircle) ≤ V / D * q ^ 4)
    (hF : ∀ θ, (∑ v ∈ range Y, ‖forwardWindowPolynomial f D (v + 1) θ‖) ≤
      K * Y * D * q) :
    ‖weightedRoughShiftAverage f g Z c h Y‖ ≤
      (2 + (2 * (h : ℝ) + 1) + (2 * (h : ℝ) + 1) * U * V * K) * η := by
  have he : 2 * (D : ℝ) / Y * (∑ z ∈ Z, ‖c z / (z : ℂ)‖) ≤ 2 * η := by
    calc
      _ = 2 * ((D : ℝ) / Y) * (∑ z ∈ Z, ‖c z / (z : ℂ)‖) := by ring
      _ ≤ 2 * η * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left hendpoint (by norm_num)) hmass
        (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      _ = _ := mul_one _
  have hraw := weighted_rough_shift_average_bound f g hf hg Z c D h Y hD hY hZ
    η (U * q) (V / D * q ^ 4) (K * Y * D * q) hη (by positivity) (by positivity)
    hB hfourth hF
  have hlow := rough_low_term_bound D h Y hD hY η hη.le
  have hhigh := weighted_shift_high_identity D h Y hD hY q η U V K hη
  have hfrac : q ^ 6 / η ^ 4 ≤ η := by
    apply (div_le_iff₀ (pow_pos hη 4)).mpr
    convert hgap using 1
    ring
  have ht := mul_le_mul_of_nonneg_left hfrac
    (show 0 ≤ (2 * (h : ℝ) + 1) * U * V * K by positivity)
  apply hraw.trans
  rw [add_div, hhigh]
  nlinarith only [he, hlow, ht]

end TwoPointCorrelations
end MBoundsWeightedShiftParameters

section MBoundsQualitativeRoughShifts
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem qualitative_rough_shifts (hM : PrimeReciprocalInput)
    (hMRT : MRTShortExponentialInput) {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f)
    (h : ℕ) (hh : 0 < h) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop,
      ∀ (P : Finset ℕ) (D : ℕ),
      (1 / 2 : ℝ) * Real.exp (B ^ (9999 / 10000 : ℝ)) ≤ D →
      (D : ℝ) ≤ Real.exp (C₀ * B) →
      ∀ᶠ Y : ℕ in atTop, ∀ b g : ℕ → ℂ,
      Multiplicative b → OneBounded b → OneBounded g →
      (∀ p, Nat.Prime p → p ∉ P → b p = f p) →
      ∀ (l : ℕ) [NeZero l] (a : ZMod l) (Z : Finset ℕ) (c : ℕ → ℂ),
      (∀ z ∈ Z, D ≤ z ∧ z < D + D ∧
        HasNoPrimeFactorBelow (Real.exp (B ^ (9999 / 10000 : ℝ))) z) →
      (∀ z ∈ Z, ‖c z‖ ≤ 1) →
      ‖weightedRoughShiftAverage (progressionSequence b l a) g Z c h Y‖ ≤
        C * B ^ (-10001 / 10000 : ℝ) := by
  obtain ⟨U, V, hU, hV, hfourier⟩ := hM.qualitative_rough_fourier
  obtain ⟨K, hK, hwindows⟩ := hMRT.qualitative_window_scale hfnp hf C₀ hC₀
  let C := 2 + (2 * (h : ℝ) + 1) + (2 * (h : ℝ) + 1) * U * V * K
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hfourier, hwindows, eventually_qualitative_frequency_gap,
    eventually_qualitative_interval_lower, eventually_ge_atTop (Real.exp 1)] with
    B hfour hwin hgap hlower hB
  intro P D hDlower hDupper
  have hDten : 10 ≤ D := hlower D hDlower
  have hDpos : 0 < D := by omega
  have hBpos : 0 < B := (Real.exp_pos 1).trans_le hB
  have hlog : 0 ≤ Real.log B := Real.log_nonneg
    ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hB)
  have hη : 0 < B ^ (-10001 / 10000 : ℝ) := Real.rpow_pos_of_pos hBpos _
  filter_upwards [hwin P D hDten hDlower hDupper,
    eventually_fixed_interval_endpoint D _ hη] with Y hy hend
  intro b g hb hbounded hg heq l _ a Z c hZ hc
  have hF := hy b hb hbounded heq l a
  have hfourZ := hfour D h hDlower hh Z c hZ hc
  have hZinterval : ∀ z ∈ Z, D ≤ z ∧ z < D + D :=
    fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.1⟩
  have hZend : ∀ z ∈ Z, z ≤ 2 * D := by
    intro z hz
    have ht := (hZ z hz).2.1
    omega
  apply weighted_rough_shift_parameter_bound (progressionSequence b l a) g
    (hbounded.progressionSequence l a) hg Z c D h Y hDpos hend.1 hZend
    (Real.log B / B ^ (9999 / 10000 : ℝ)) (B ^ (-10001 / 10000 : ℝ)) U V K
    (by positivity) hη hU.le hV.le hK.le
    (rough_coefficient_mass_le_one Z c D hDpos hZinterval hc)
    hend.2 hgap hfourZ.1 hfourZ.2
  intro θ
  convert hF θ using 1
  ring

end TwoPointCorrelations
end MBoundsQualitativeRoughShifts

section MBoundsQualitativeRoughBins
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma rough_bin_ceil_window (M τ : ℝ) (hM : 0 < M) (hτ : τ < 2)
    (z : ℕ) (hz : M < (z : ℝ) ∧ (z : ℝ) ≤ τ * M) :
    Nat.ceil M ≤ z ∧ z < Nat.ceil M + Nat.ceil M := by
  have hc : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
  constructor
  · exact Nat.ceil_le.mpr hz.1.le
  · have ht : (z : ℝ) < (Nat.ceil M : ℝ) + Nat.ceil M := by
      nlinarith only [hz.2, hτ, hM, hc]
    exact_mod_cast ht

lemma ceil_exp_scale_bound (B C₀ M : ℝ) (hB : 1 ≤ B) (hC₀ : 1 ≤ C₀)
    (hM : 0 ≤ M) (hupper : M ≤ Real.exp (C₀ * B)) :
    (Nat.ceil M : ℝ) ≤ Real.exp ((C₀ + 1) * B) := by
  have hc : (Nat.ceil M : ℝ) ≤ M + 1 := (Nat.ceil_lt_add_one hM).le
  have he : 1 ≤ Real.exp (C₀ * B) := Real.one_le_exp (by nlinarith)
  have heB : 2 ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
  calc
    _ ≤ M + 1 := hc
    _ ≤ Real.exp (C₀ * B) + 1 := by linarith only [hupper]
    _ ≤ Real.exp (C₀ * B) * Real.exp B := by nlinarith only [he, heB]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem qualitative_rough_shifts_real_bins (hM : PrimeReciprocalInput)
    (hMRT : MRTShortExponentialInput) {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f)
    (h : ℕ) (hh : 0 < h) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop,
      ∀ (P : Finset ℕ) (M τ : ℝ), 1 < τ → τ < 2 →
      Real.exp (B ^ (9999 / 10000 : ℝ)) / τ ≤ M →
      M ≤ Real.exp (C₀ * B) →
      ∀ᶠ Y : ℕ in atTop, ∀ b g : ℕ → ℂ,
      Multiplicative b → OneBounded b → OneBounded g →
      (∀ p, Nat.Prime p → p ∉ P → b p = f p) →
      ∀ (l : ℕ) [NeZero l] (a : ZMod l) (Z : Finset ℕ) (c : ℕ → ℂ),
      (∀ z ∈ Z, M < (z : ℝ) ∧ (z : ℝ) ≤ τ * M ∧
        HasNoPrimeFactorBelow (Real.exp (B ^ (9999 / 10000 : ℝ))) z) →
      (∀ z ∈ Z, ‖c z‖ ≤ 1) →
      ‖weightedRoughShiftAverage (progressionSequence b l a) g Z c h Y‖ ≤
        C * B ^ (-10001 / 10000 : ℝ) := by
  obtain ⟨C, hC, hrough⟩ := qualitative_rough_shifts hM hMRT hfnp hf h hh
    (C₀ + 1) (by linarith)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hrough, eventually_ge_atTop 1] with B hb hB
  intro P M τ hτ₁ hτ₂ hMlower hMupper
  have hτpos : 0 < τ := zero_lt_one.trans hτ₁
  have hMpos : 0 < M := (div_pos (Real.exp_pos _) hτpos).trans_le hMlower
  have hMc : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
  have hDlower : (1 / 2 : ℝ) * Real.exp (B ^ (9999 / 10000 : ℝ)) ≤ Nat.ceil M := by
    have ht := (div_le_iff₀ hτpos).mp hMlower
    nlinarith only [ht, hτ₂, hMpos, hMc]
  have hDupper := ceil_exp_scale_bound B C₀ M hB hC₀ hMpos.le hMupper
  filter_upwards [hb P (Nat.ceil M) hDlower hDupper] with Y hy
  intro b g hmult hbounded hg heq l _ a Z c hZ hc
  apply hy b g hmult hbounded hg heq l a Z c _ hc
  intro z hz
  have hzw := rough_bin_ceil_window M τ hMpos hτ₂ z ⟨(hZ z hz).1, (hZ z hz).2.1⟩
  exact ⟨hzw.1, hzw.2, (hZ z hz).2.2⟩

end TwoPointCorrelations
end MBoundsQualitativeRoughBins

section MBoundsQualitativeDivisorTransfer
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

structure RoughBinData where
  left : ℕ → ℂ
  right : ℕ → ℂ
  support : Finset ℕ
  coefficient : ℕ → ℂ

def RoughBinData.Admissible (d : RoughBinData) (f : ℕ → ℂ) (P : Finset ℕ)
    (M τ P₀ : ℝ) : Prop :=
  Multiplicative d.left ∧ OneBounded d.left ∧ OneBounded d.right ∧
  (∀ p, Nat.Prime p → p ∉ P → d.left p = f p) ∧
  (∀ z ∈ d.support, M < (z : ℝ) ∧ (z : ℝ) ≤ τ * M ∧ HasNoPrimeFactorBelow P₀ z) ∧
  (∀ z ∈ d.support, ‖d.coefficient z‖ ≤ 1)

theorem qualitative_divisor_transfer (hM : PrimeReciprocalInput)
    (hMRT : MRTShortExponentialInput) {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f)
    (h : ℕ) (hh : 0 < h) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop,
      ∀ (U : Finset ℕ) (a : ℕ → ℂ) (H τ : ℝ) (P : ℕ → Finset ℕ)
        (l : ℕ) [NeZero l] (residue : ℕ → ZMod l),
      1 < τ → τ < 2 → (∀ u ∈ U, 0 < u) →
      (∀ u ∈ U, Real.exp (B ^ (9999 / 10000 : ℝ)) / τ ≤ H / (u : ℝ)) →
      (∀ u ∈ U, H / (u : ℝ) ≤ Real.exp (C₀ * B)) →
      ∀ᶠ X : ℕ in atTop, ∀ d : ℕ → RoughBinData,
      (∀ u ∈ U, (d u).Admissible f (P u) (H / (u : ℝ)) τ
        (Real.exp (B ^ (9999 / 10000 : ℝ)))) →
      ‖(∑ u ∈ U, a u * positivePrefix
        (weightedRoughShiftProfile (progressionSequence (d u).left l (residue u))
          (d u).right (d u).support (d u).coefficient h) (X / u)) / (X : ℂ)‖ ≤
        C * B ^ (-10001 / 10000 : ℝ) * (∑ u ∈ U, ‖a u‖ / (u : ℝ)) := by
  obtain ⟨C, hC, hrough⟩ := qualitative_rough_shifts_real_bins hM hMRT hfnp hf h hh C₀ hC₀
  refine ⟨C, hC, ?_⟩
  filter_upwards [hrough, eventually_ge_atTop 1] with B hb hB
  intro U a H τ P l _ residue hτ₁ hτ₂ hU hMlower hMupper
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  let F : ℕ → RoughBinData → ℕ → ℂ := fun u d =>
    weightedRoughShiftProfile (progressionSequence d.left l (residue u))
      d.right d.support d.coefficient h
  let Valid : ℕ → RoughBinData → Prop := fun u d =>
    d.Admissible f (P u) (H / (u : ℝ)) τ (Real.exp (B ^ (9999 / 10000 : ℝ)))
  have hF : ∀ u ∈ U, ∀ᶠ Y : ℕ in atTop,
      ∀ d : RoughBinData, Valid u d → ‖positivePrefix (F u d) Y / (Y : ℂ)‖ ≤
        C * B ^ (-10001 / 10000 : ℝ) := by
    intro u hu
    filter_upwards [hb (P u) (H / (u : ℝ)) τ hτ₁ hτ₂ (hMlower u hu) (hMupper u hu)]
      with Y hy
    intro d hd
    exact hy d.left d.right hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
      l (residue u) d.support d.coefficient hd.2.2.2.2.1 hd.2.2.2.2.2
  exact finite_rescaled_prefix_bound U a F Valid
    (C * B ^ (-10001 / 10000 : ℝ)) (by positivity) hU hF

end TwoPointCorrelations
end MBoundsQualitativeDivisorTransfer

end DyadicChowlaOai007
