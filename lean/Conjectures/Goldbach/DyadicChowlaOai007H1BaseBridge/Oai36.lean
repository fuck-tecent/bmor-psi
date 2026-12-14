import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai04
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai10
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai11
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai15
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai17
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai25
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai31
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai32
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai33
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai35

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai36: 12 source units.
-/

namespace DyadicChowlaOai007

section MBoundsActualPrimeWordComparison
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem ModFiveThetaInput.eventually_actual_prime_word_comparison
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input)
    (h : ℕ) (E : Finset ℕ) (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (W : ℝ) (hW : 1 ≤ W) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply E L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let data := canonicalTraceFamily h E W L eligible hL hW hE
      let B := ⌊Real.exp L⌋₊
      let hB := canonicalTraceFamily_residue_bound h E W L eligible hL hW hE
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => actualPaddingDegreeCut Qp L) h
        (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ (w : ColumnPrimeAssignment J (2 * ⌊L⌋₊) P) (forward : Fin (2 * ⌊L⌋₊) → Bool)
        (padding : Fin (2 * ⌊L⌋₊) → Q),
      wordDisplacement h (columnTupleWord w forward (fun i => (padding i).val)) = 0 →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |uniformAverage (fun x : Fin N => scalarWalkProduct h weight (a + x.val)
          (columnTupleWord w forward (fun i => (padding i).val))) -
        (data.residueLaw B hB).average (fun r => scalarWalkProduct h weight (data.residueOrigin r)
          (columnTupleWord w forward (fun i => (padding i).val)))| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hcompare⟩ := hBr.eventually_actual_word_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hcompare, hprime.eventually_actual_pool_masses E W hW,
    eventually_ge_atTop (4800 : ℝ)] with L hcompare hmasses hlarge
  intro hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply E L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := canonicalTraceFamily h E W L eligible hL hW hE
  let hB := canonicalTraceFamily_residue_bound h E W L eligible hL hW hE
  have hpool : (data.P ∪ data.Q).Nonempty := by
    by_contra hn
    have hempty : data.P = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hp => hn (hp.mono subset_union_left))
    have hp := hmasses.2.2.1
    change 1 ≤ primeHarmonicMass data.P at hp
    rw [hempty] at hp
    norm_num [primeHarmonicMass] at hp
  have hdegree := prime_trace_degree_budget W L hW hL
  have hlog : Real.log L ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hJM : ((J + ⌊100 * Real.log L⌋₊ : ℕ) : ℝ) ≤ L ^ 2 :=
    hdegree.1.trans (by nlinarith)
  have hs : (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ L := by
    apply (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 / 10 : ℝ) ≤ 1 by norm_num)
  have hk : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hkpos : 0 < ⌊L⌋₊ := by
    apply (Nat.le_floor_iff (by linarith : 0 ≤ L)).mpr
    simpa using hL
  have hRL : ((2 * ⌊L⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * L := by push_cast; linarith
  have hJ : (J : ℝ) ≤ L / 2 := by
    have hc := primeSupplyCount_mul_bound W L (by linarith) hL
    change (J : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L at hc
    have hj : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hRJ : ((2 * ⌊L⌋₊ * J : ℕ) : ℝ) ≤ L ^ 2 := by
    push_cast
    nlinarith [mul_le_mul hk hJ (Nat.cast_nonneg J) (by linarith : 0 ≤ L)]
  have hpair : (data.pairs.card : ℝ) ≤ Real.exp (101 * L) :=
    actualProhibitedPrimeFamily_pairs_card h J ⌊100 * Real.log L⌋₊ E
      (L ^ (199 / 200 : ℝ)) W L η eligible (Real.rpow_nonneg (by linarith) _)
      (by linarith) hE hL hη hηone he
  intro w forward padding hclosed a N hN
  have hq : Q ⊆ retainedPrimeDivisors data.Q := fun q hq => (mem_filter.mp hq).1
  exact hcompare h J ⌊100 * Real.log L⌋₊ (2 * ⌊L⌋₊) ⌊L ^ (1 / 10 : ℝ)⌋₊
    ⌊Real.exp L⌋₊ data hB hpool (Nat.floor_le (Real.exp_pos _).le) hs hJM hpair
    (by omega) hRL hRJ Q hq P w forward (fun i => (padding i).val)
    (centeredPrimeBands_prime E _ W J)
    (centeredPrimeBands_disjoint E _ W J (Real.rpow_nonneg (by linarith) _) (by linarith))
    (fun i => (show (((padding i).val.primeFactors.card : ℕ) : ℝ) ≤
      (⌊100 * Real.log L⌋₊ : ℝ) by exact_mod_cast (mem_filter.mp (padding i).property).2).trans hdegree.2)
    (actualColumnLabel data (fun j => centeredPrimeBand_subset_pool E _ W J j) w)
    (fun _ _ => rfl) hclosed (fun d q => (d, q) ∈ data.pairs) (Real.exp (4 * J)) a N hN

end TwoPointCorrelations
end MBoundsActualPrimeWordComparison

section MBoundsActualIntervalMatrix
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem ModFiveThetaInput.eventually_actual_interval_matrix
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input)
    (h : ℕ) (hh : 0 < h) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (W : ℝ) (hW : 1 ≤ W) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply E L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let data := canonicalTraceFamily h E W L eligible hL hW hE
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => actualPaddingDegreeCut Qp L) h
        (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => matrixFrobeniusSq
        (shiftMatrix (primeBlockEmbedding (P := P) ⌈Real.exp (103 * L)⌉₊)
          (integerShiftNext Q (fun d => ∏ j, (d j).val) h)
          (physicalShiftWeight Q (fun d => ∏ j, (d j).val) h gate
            (fun t n => weight t (n + (a + x.val : ℕ)))) ^ ⌊L⌋₊)) ≤
        (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) + 1 := by
  obtain ⟨A, hA, hword⟩ := hprime.eventually_actual_prime_word_comparison hBr h E hE W hW
  refine ⟨A, hA, ?_⟩
  filter_upwards [hword, hprime.eventually_actual_block_trace h hh E hE W hW,
    eventually_ge_atTop (4800 : ℝ)] with L hword htrace hlarge
  intro hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply E L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := canonicalTraceFamily h E W L eligible hL hW hE
  let hB := canonicalTraceFamily_residue_bound h E W L eligible hL hW hE
  let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
    (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
    (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
    (fun _ => actualPaddingDegreeCut Qp L) h
    (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
  let D := (j : Fin J) → P j
  let M := ⌈Real.exp (103 * L)⌉₊
  let V := D × Fin M
  let embed : V → D × ℤ := primeBlockEmbedding M
  let tuple : D → ℕ := fun d => ∏ j, (d j).val
  have hprimeP := centeredPrimeBands_prime E (L ^ (199 / 200 : ℝ)) W J
  have hdisjoint := centeredPrimeBands_disjoint E (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hP (j : Fin J) : P j ⊆ data.P := centeredPrimeBand_subset_pool E _ W J j
  have hsq (q : ℕ) (hq : q ∈ Q) : Squarefree q :=
    retainedPrimeDivisor_squarefree Qp (fun _ hp => paddingPrimeSupply_prime hp) (mem_filter.mp hq).1
  have hpool (q : ℕ) (hq : q ∈ Q) : q.primeFactors ⊆ data.Q :=
    retainedPrimeDivisor_factors Qp (fun _ hp => paddingPrimeSupply_prime hp) (mem_filter.mp hq).1
  intro gate a N hN
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
    exact_mod_cast this
  let : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have hcompare := physicalMatrix_moment_comparison embed
    (primeBlockEmbedding_injective M) Q tuple h gate weight
    (maskedSignedIntegerWeight_flip Q actualPaddingCoefficient _ _ _ _ _ _ h _)
    (FiniteLaw.uniform (Fin N)) (data.residueLaw ⌊Real.exp L⌋₊ hB)
    (fun x => (a + x.val : ℕ)) data.residueOrigin ⌊L⌋₊ (Real.exp (-(L ^ 9)))
    (Real.exp_pos _).le ?_
  · rw [FiniteLaw.uniform_average] at hcompare
    have herr := trace_interval_error_le_one L ⌊L⌋₊ (Fintype.card V)
      (Fintype.card (D × (Q × Bool))) hlarge (Nat.floor_le (by linarith))
      (Nat.cast_nonneg _) (actual_prime_block_dimension E W L hW hL)
      (actual_prime_alphabet_size E W L hW hlarge)
    have hupper := htrace hL η hη hηone eligible he gate
    have hdiff := (le_abs_self _).trans (hcompare.trans herr)
    dsimp only [embed, V, D, tuple, M, weight, data, Q, Qp, P, J] at hdiff
    linarith
  · intro i b c hend
    let enc := closedTraceEncoding Q (b, c)
    have hclosed : wordDisplacement h (columnTupleWord enc.2.1 enc.1 (fun j => (enc.2.2 j).val)) = 0 := by
      rw [closedTraceEncoding_word]
      exact integer_closed_word_displacement Q tuple h (embed i) b c hend
    have hw := hword hL η hη hηone eligible he enc.2.1 enc.1 enc.2.2 hclosed
      (a + i.2.val) N hN
    rw [closedTraceEncoding_word] at hw
    have ht := data.residue_average_translate hB
      (fun n => scalarWalkProduct h weight n (integerClosedWordCode Q tuple (b, c)))
      (fun n m hnm => scalarWalkProduct_residue_congr (data.P ∪ data.Q) h weight _
        (fun t ht z z' hz => primeClosedPair_residue_congr data hB hP hprimeP hdisjoint
          ⌊L ^ (1 / 10 : ℝ)⌋₊ Q actualPaddingCoefficient (fun d q => (d, q) ∈ data.pairs)
          (actualPaddingVertex Qp) L (Real.exp (4 * J)) (fun _ => actualPaddingDegreeCut Qp L)
          hsq hpool (actualPaddingVertex_residue_congr Qp)
          (fun _ n m hnm => actualPaddingDegreeCut_residue_congr Qp L n m hnm)
          b c t ht z z' (fun p => hz p.val p.property)) n m (fun p hp => hnm ⟨p, hp⟩))
      (embed i).2
    have havg : (data.residueLaw ⌊Real.exp L⌋₊ hB).average (fun r =>
        scalarWalkProduct h weight ((embed i).2 + data.residueOrigin r)
          (integerClosedWordCode Q tuple (b, c))) =
        (data.residueLaw ⌊Real.exp L⌋₊ hB).average (fun r =>
          scalarWalkProduct h weight (data.residueOrigin r)
            (integerClosedWordCode Q tuple (b, c))) := by
      simpa only [add_comm (embed i).2] using ht
    rw [FiniteLaw.uniform_average]
    rw [havg]
    simpa only [embed, primeBlockEmbedding, Nat.cast_add, add_assoc, add_left_comm (a : ℤ)] using hw

end TwoPointCorrelations
end MBoundsActualIntervalMatrix

section MBoundsActualPrimeAffineWordComparison
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma canonicalTraceFamily_coprime (h l : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) :
    ∀ p ∈ (canonicalTraceFamily h E W L eligible hL hW hE).P ∪
      (canonicalTraceFamily h E W L eligible hL hW hE).Q, l.Coprime p := by
  intro p hp
  have hprime := (canonicalTraceFamily h E W L eligible hL hW hE).prime ⟨p, hp⟩
  have hnot : p ∉ E := by
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨j, hj⟩ := mem_primeTuplePool.mp hp
      exact (centeredPrimeSupply_mem hj).2.2.1
    · exact (mem_sdiff.mp hp).2
  exact (hprime.coprime_iff_not_dvd.mpr (fun hd => hnot (hEl p hprime hd))).symm

theorem ModFiveThetaInput.eventually_actual_prime_affine_word_comparison_uniform
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (E : Finset ℕ) (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E)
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
      let B := ⌊Real.exp L⌋₊
      let hB := canonicalTraceFamily_residue_bound h E W L eligible hL hW hE
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => actualPaddingDegreeCut Qp L) h
        (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ (w : ColumnPrimeAssignment J (2 * ⌊L⌋₊) P) (forward : Fin (2 * ⌊L⌋₊) → Bool)
        (padding : Fin (2 * ⌊L⌋₊) → Q),
      wordDisplacement h (columnTupleWord w forward (fun i => (padding i).val)) = 0 →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |uniformAverage (fun x : Fin N => scalarWalkProduct h weight (a + l * x.val)
          (columnTupleWord w forward (fun i => (padding i).val))) -
        (data.residueLaw B hB).average (fun r => scalarWalkProduct h weight (data.residueOrigin r)
          (columnTupleWord w forward (fun i => (padding i).val)))| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hcompare⟩ := hBr.eventually_actual_affine_word_comparison
  refine ⟨A, hA, ?_⟩
  intro h l E hE hEl W hW
  filter_upwards [hcompare, hprime.eventually_actual_pool_masses E W hW,
    eventually_ge_atTop (4800 : ℝ)] with L hcompare hmasses hlarge
  intro hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply E L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := canonicalTraceFamily h E W L eligible hL hW hE
  let hB := canonicalTraceFamily_residue_bound h E W L eligible hL hW hE
  have hpool : (data.P ∪ data.Q).Nonempty := by
    by_contra hn
    have hempty : data.P = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hp => hn (hp.mono subset_union_left))
    have hp := hmasses.2.2.1
    change 1 ≤ primeHarmonicMass data.P at hp
    rw [hempty] at hp
    norm_num [primeHarmonicMass] at hp
  have hdegree := prime_trace_degree_budget W L hW hL
  have hlog : Real.log L ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hJM : ((J + ⌊100 * Real.log L⌋₊ : ℕ) : ℝ) ≤ L ^ 2 :=
    hdegree.1.trans (by nlinarith)
  have hs : (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ L := by
    apply (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 / 10 : ℝ) ≤ 1 by norm_num)
  have hk : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hkpos : 0 < ⌊L⌋₊ := by
    apply (Nat.le_floor_iff (by linarith : 0 ≤ L)).mpr
    simpa using hL
  have hRL : ((2 * ⌊L⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * L := by push_cast; linarith
  have hJ : (J : ℝ) ≤ L / 2 := by
    have hc := primeSupplyCount_mul_bound W L (by linarith) hL
    change (J : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L at hc
    have hj : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hRJ : ((2 * ⌊L⌋₊ * J : ℕ) : ℝ) ≤ L ^ 2 := by
    push_cast
    nlinarith [mul_le_mul hk hJ (Nat.cast_nonneg J) (by linarith : 0 ≤ L)]
  have hpair : (data.pairs.card : ℝ) ≤ Real.exp (101 * L) :=
    actualProhibitedPrimeFamily_pairs_card h J ⌊100 * Real.log L⌋₊ E
      (L ^ (199 / 200 : ℝ)) W L η eligible (Real.rpow_nonneg (by linarith) _)
      (by linarith) hE hL hη hηone he
  intro w forward padding hclosed a N hN
  have hq : Q ⊆ retainedPrimeDivisors data.Q := fun q hq => (mem_filter.mp hq).1
  exact hcompare h J ⌊100 * Real.log L⌋₊ (2 * ⌊L⌋₊) ⌊L ^ (1 / 10 : ℝ)⌋₊
    ⌊Real.exp L⌋₊ data hB hpool (Nat.floor_le (Real.exp_pos _).le) hs hJM hpair
    (by omega) hRL hRJ Q hq P w forward (fun i => (padding i).val)
    (centeredPrimeBands_prime E _ W J)
    (centeredPrimeBands_disjoint E _ W J (Real.rpow_nonneg (by linarith) _) (by linarith))
    (fun i => (show (((padding i).val.primeFactors.card : ℕ) : ℝ) ≤
      (⌊100 * Real.log L⌋₊ : ℝ) by exact_mod_cast (mem_filter.mp (padding i).property).2).trans hdegree.2)
    (actualColumnLabel data (fun j => centeredPrimeBand_subset_pool E _ W J j) w)
    (fun _ _ => rfl) hclosed (fun d q => (d, q) ∈ data.pairs) (Real.exp (4 * J)) a l N
    (canonicalTraceFamily_coprime h l E W L eligible hL hW hE hEl) hN

theorem ModFiveThetaInput.eventually_actual_prime_affine_word_comparison
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input)
    (h l : ℕ) (E : Finset ℕ) (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (hEl : ∀ p, p.Prime → p ∣ l → p ∈ E)
    (W : ℝ) (hW : 1 ≤ W) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply E L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let data := canonicalTraceFamily h E W L eligible hL hW hE
      let B := ⌊Real.exp L⌋₊
      let hB := canonicalTraceFamily_residue_bound h E W L eligible hL hW hE
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => actualPaddingDegreeCut Qp L) h
        (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ (w : ColumnPrimeAssignment J (2 * ⌊L⌋₊) P) (forward : Fin (2 * ⌊L⌋₊) → Bool)
        (padding : Fin (2 * ⌊L⌋₊) → Q),
      wordDisplacement h (columnTupleWord w forward (fun i => (padding i).val)) = 0 →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |uniformAverage (fun x : Fin N => scalarWalkProduct h weight (a + l * x.val)
          (columnTupleWord w forward (fun i => (padding i).val))) -
        (data.residueLaw B hB).average (fun r => scalarWalkProduct h weight (data.residueOrigin r)
          (columnTupleWord w forward (fun i => (padding i).val)))| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hbound⟩ := hprime.eventually_actual_prime_affine_word_comparison_uniform hBr
  exact ⟨A, hA, hbound h l E hE hEl W hW⟩

end TwoPointCorrelations
end MBoundsActualPrimeAffineWordComparison

section MBoundsActualAffineIntervalMatrix
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem ModFiveThetaInput.eventually_actual_affine_interval_matrix_uniform
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (_hh : 0 < h) (E : Finset ℕ)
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
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => actualPaddingDegreeCut Qp L) h
        (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => matrixFrobeniusSq
        (shiftMatrix (primeBlockEmbedding (P := P) ⌈Real.exp (103 * L)⌉₊)
          (integerShiftNext Q (fun d => ∏ j, (d j).val) h)
          (physicalShiftWeight Q (fun d => ∏ j, (d j).val) h gate
            (fun t n => weight t (n + (a + l * x.val : ℕ)))) ^ ⌊L⌋₊)) ≤
        (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) + 1 := by
  obtain ⟨A, hA, hword⟩ := hprime.eventually_actual_prime_affine_word_comparison_uniform hBr
  refine ⟨A, hA, ?_⟩
  intro h l hh E hE hEl W hW
  have hword := hword h l E hE hEl W hW
  filter_upwards [hword, hprime.eventually_actual_block_trace h hh E hE W hW,
    eventually_ge_atTop (4800 : ℝ)] with L hword htrace hlarge
  intro hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply E L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := canonicalTraceFamily h E W L eligible hL hW hE
  let hB := canonicalTraceFamily_residue_bound h E W L eligible hL hW hE
  let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
    (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
    (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
    (fun _ => actualPaddingDegreeCut Qp L) h
    (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
  let D := (j : Fin J) → P j
  let M := ⌈Real.exp (103 * L)⌉₊
  let V := D × Fin M
  let embed : V → D × ℤ := primeBlockEmbedding M
  let tuple : D → ℕ := fun d => ∏ j, (d j).val
  have hprimeP := centeredPrimeBands_prime E (L ^ (199 / 200 : ℝ)) W J
  have hdisjoint := centeredPrimeBands_disjoint E (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hP (j : Fin J) : P j ⊆ data.P := centeredPrimeBand_subset_pool E _ W J j
  have hsq (q : ℕ) (hq : q ∈ Q) : Squarefree q :=
    retainedPrimeDivisor_squarefree Qp (fun _ hp => paddingPrimeSupply_prime hp) (mem_filter.mp hq).1
  have hpool (q : ℕ) (hq : q ∈ Q) : q.primeFactors ⊆ data.Q :=
    retainedPrimeDivisor_factors Qp (fun _ hp => paddingPrimeSupply_prime hp) (mem_filter.mp hq).1
  intro gate a N hN
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
    exact_mod_cast this
  let : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have hcompare := physicalMatrix_moment_comparison embed
    (primeBlockEmbedding_injective M) Q tuple h gate weight
    (maskedSignedIntegerWeight_flip Q actualPaddingCoefficient _ _ _ _ _ _ h _)
    (FiniteLaw.uniform (Fin N)) (data.residueLaw ⌊Real.exp L⌋₊ hB)
    (fun x => (a + l * x.val : ℕ)) data.residueOrigin ⌊L⌋₊ (Real.exp (-(L ^ 9)))
    (Real.exp_pos _).le ?_
  · rw [FiniteLaw.uniform_average] at hcompare
    have herr := trace_interval_error_le_one L ⌊L⌋₊ (Fintype.card V)
      (Fintype.card (D × (Q × Bool))) hlarge (Nat.floor_le (by linarith))
      (Nat.cast_nonneg _) (actual_prime_block_dimension E W L hW hL)
      (actual_prime_alphabet_size E W L hW hlarge)
    have hupper := htrace hL η hη hηone eligible he gate
    have hdiff := (le_abs_self _).trans (hcompare.trans herr)
    dsimp only [embed, V, D, tuple, M, weight, data, Q, Qp, P, J] at hdiff
    linarith
  · intro i b c hend
    let enc := closedTraceEncoding Q (b, c)
    have hclosed : wordDisplacement h (columnTupleWord enc.2.1 enc.1 (fun j => (enc.2.2 j).val)) = 0 := by
      rw [closedTraceEncoding_word]
      exact integer_closed_word_displacement Q tuple h (embed i) b c hend
    have hw := hword hL η hη hηone eligible he enc.2.1 enc.1 enc.2.2 hclosed
      (a + i.2.val) N hN
    rw [closedTraceEncoding_word] at hw
    have ht := data.residue_average_translate hB
      (fun n => scalarWalkProduct h weight n (integerClosedWordCode Q tuple (b, c)))
      (fun n m hnm => scalarWalkProduct_residue_congr (data.P ∪ data.Q) h weight _
        (fun t ht z z' hz => primeClosedPair_residue_congr data hB hP hprimeP hdisjoint
          ⌊L ^ (1 / 10 : ℝ)⌋₊ Q actualPaddingCoefficient (fun d q => (d, q) ∈ data.pairs)
          (actualPaddingVertex Qp) L (Real.exp (4 * J)) (fun _ => actualPaddingDegreeCut Qp L)
          hsq hpool (actualPaddingVertex_residue_congr Qp)
          (fun _ n m hnm => actualPaddingDegreeCut_residue_congr Qp L n m hnm)
          b c t ht z z' (fun p => hz p.val p.property)) n m (fun p hp => hnm ⟨p, hp⟩))
      (embed i).2
    have havg : (data.residueLaw ⌊Real.exp L⌋₊ hB).average (fun r =>
        scalarWalkProduct h weight ((embed i).2 + data.residueOrigin r)
          (integerClosedWordCode Q tuple (b, c))) =
        (data.residueLaw ⌊Real.exp L⌋₊ hB).average (fun r =>
          scalarWalkProduct h weight (data.residueOrigin r)
            (integerClosedWordCode Q tuple (b, c))) := by
      simpa only [add_comm (embed i).2] using ht
    rw [FiniteLaw.uniform_average]
    rw [havg]
    simpa only [embed, primeBlockEmbedding, Nat.cast_add, Nat.cast_mul, add_assoc, add_left_comm (a : ℤ)] using hw

theorem ModFiveThetaInput.eventually_actual_affine_interval_matrix
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input)
    (h l : ℕ) (hh : 0 < h) (E : Finset ℕ)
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
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => actualPaddingDegreeCut Qp L) h
        (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => matrixFrobeniusSq
        (shiftMatrix (primeBlockEmbedding (P := P) ⌈Real.exp (103 * L)⌉₊)
          (integerShiftNext Q (fun d => ∏ j, (d j).val) h)
          (physicalShiftWeight Q (fun d => ∏ j, (d j).val) h gate
            (fun t n => weight t (n + (a + l * x.val : ℕ)))) ^ ⌊L⌋₊)) ≤
        (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) + 1 := by
  obtain ⟨A, hA, hbound⟩ := hprime.eventually_actual_affine_interval_matrix_uniform hBr
  exact ⟨A, hA, hbound h l hh E hE hEl W hW⟩

end TwoPointCorrelations
end MBoundsActualAffineIntervalMatrix

section MBoundsActualAffineSpectralTail
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem ModFiveThetaInput.eventually_actual_affine_spectral_tail_uniform
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (_hh : 0 < h) (E : Finset ℕ)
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
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => actualPaddingDegreeCut Qp L) h
        (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      let matrix := fun c : ℤ => shiftMatrix
        (primeBlockEmbedding (P := P) ⌈Real.exp (103 * L)⌉₊)
        (integerShiftNext Q (fun d => ∏ j, (d j).val) h)
        (physicalShiftWeight Q (fun d => ∏ j, (d j).val) h gate
          (fun t n => weight t (n + c)))
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => if
        Real.exp 1 * (2 * (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J)) <
          realMatrixSpectralRadius (matrix (a + l * x.val : ℕ)) then (1 : ℝ) else 0) ≤
        Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨A, hA, htrace⟩ := hprime.eventually_actual_affine_interval_matrix_uniform hBr
  refine ⟨A, hA, ?_⟩
  intro h l hh E hE hEl W hW
  have htrace := htrace h l hh E hE hEl W hW
  filter_upwards [htrace] with L htrace
  intro hL η hη hηone eligible he
  dsimp only
  intro gate a N hN
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
    exact_mod_cast this
  let : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have hk : 0 < ⌊L⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ L)).mpr (by simpa using hL)
  have hsqrt : 1 ≤ Real.sqrt W := by simpa using Real.sqrt_le_sqrt hW
  have hbase : 1 ≤ Real.exp (4 * (primeSupplyCount W L : ℝ)) *
      (2 * Real.exp 150 * Real.sqrt W) ^ primeSupplyCount W L := by
    have hinner : 1 ≤ 2 * Real.exp 150 * Real.sqrt W := by
      have hx : 1 ≤ 2 * Real.exp 150 := by linarith [Real.one_le_exp (show (0 : ℝ) ≤ 150 by norm_num)]
      simpa only [one_mul] using mul_le_mul hx hsqrt zero_le_one (by positivity)
    simpa only [one_mul] using mul_le_mul
      (Real.one_le_exp (show 0 ≤ 4 * (primeSupplyCount W L : ℝ) by positivity))
      (one_le_pow₀ hinner) zero_le_one (Real.exp_pos _).le
  have hm := htrace hL η hη hηone eligible he gate a N hN
  rw [← FiniteLaw.uniform_average] at hm
  have ht := (FiniteLaw.uniform (Fin N)).matrix_spectral_tail_add_one _ ⌊L⌋₊ hk _ hbase hm
  simpa only [FiniteLaw.probability, FiniteLaw.uniform_average] using ht

theorem ModFiveThetaInput.eventually_actual_affine_spectral_tail
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input)
    (h l : ℕ) (hh : 0 < h) (E : Finset ℕ)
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
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => actualPaddingDegreeCut Qp L) h
        (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      let matrix := fun c : ℤ => shiftMatrix
        (primeBlockEmbedding (P := P) ⌈Real.exp (103 * L)⌉₊)
        (integerShiftNext Q (fun d => ∏ j, (d j).val) h)
        (physicalShiftWeight Q (fun d => ∏ j, (d j).val) h gate
          (fun t n => weight t (n + c)))
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => if
        Real.exp 1 * (2 * (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J)) <
          realMatrixSpectralRadius (matrix (a + l * x.val : ℕ)) then (1 : ℝ) else 0) ≤
        Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨A, hA, hbound⟩ := hprime.eventually_actual_affine_spectral_tail_uniform hBr
  exact ⟨A, hA, hbound h l hh E hE hEl W hW⟩

end TwoPointCorrelations
end MBoundsActualAffineSpectralTail

section MBoundsActualAffineCompression
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def primeBlockCompression {J : ℕ} (P : Fin J → Finset ℕ)
    (M : ℕ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (c : ℤ) :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
  let B := primeFamilyGraphOperator (fun j (p : P j) => p.val) (fun _ _ => 0)
    (fun i : Fin M => (i.val : ℤ) + c) Q u eligible g L K extra h
    (fun d i j => gate d i.val j.val ∧ keep ((i.val : ℤ) + c) ∧ keep ((j.val : ℤ) + c))
  let proj := coordinateProjection (fun i : Fin M =>
    (actualPaddingDegree (univ.biUnion P) ((i.val : ℤ) + c) : ℝ) ≤ 6 * W * J)
  proj * (∑ d, B d) * proj

theorem ModFiveThetaInput.eventually_actual_affine_compression_uniform
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (_hh : 0 < h) (E : Finset ℕ)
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
      ∀ gate : ℕ → ℤ → ℤ → Prop, (∀ d n m, gate d n m ↔ gate d m n) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => if
        3 * (Real.exp 1 * (2 * (Real.exp (4 * J) *
          (2 * Real.exp 150 * Real.sqrt W) ^ J))) <
        ‖primeBlockCompression P ⌈Real.exp (103 * L)⌉₊ Q actualPaddingCoefficient
          (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
          L (Real.exp (4 * J)) W (fun _ => actualPaddingDegreeCut Qp L) h gate keep
          (a + l * x.val : ℕ)‖ then (1 : ℝ) else 0) ≤
        Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨A, hA, htail⟩ := hprime.eventually_actual_affine_spectral_tail_uniform hBr
  refine ⟨A, hA, ?_⟩
  intro h l hh E hE hEl W hW
  have htail := htail h l hh E hE hEl W hW
  filter_upwards [htail, hprime.eventually_actual_pool_masses E W hW] with L htail hmass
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
  have hbounds := actual_spectral_scale_bounds J K W (Real.exp_pos _).le hW
  have hprimeP := centeredPrimeBands_prime E (L ^ (199 / 200 : ℝ)) W J
  have hdisjoint := centeredPrimeBands_disjoint E (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W := fun j => (hmass.2.1 j).2.1
  intro gate hgate a N hN
  have ht := htail hL η hη hηone eligible he (fun d n m => gate (∏ j, (d j).val) n m) a N hN
  apply le_trans _ ht
  unfold uniformAverage
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  by_cases hr : R < realMatrixSpectralRadius
      (shiftMatrix (primeBlockEmbedding (P := P) M)
        (integerShiftNext Q (fun d => ∏ j, (d j).val) h)
        (physicalShiftWeight Q (fun d => ∏ j, (d j).val) h
          (fun d n m => gate (∏ j, (d j).val) n m)
          (fun t n => maskedSignedIntegerWeight Q actualPaddingCoefficient
            (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
            (fun d => centeredTuple d.primeFactors) L K
            (fun _ => actualPaddingDegreeCut Qp L) h keep t
            (n + (a + l * x.val : ℕ)))))
  · change (if _ then (1 : ℝ) else 0) ≤ if R < _ then 1 else 0
    rw [ite_eq_left hr]
    split_ifs <;> norm_num
  · have hc := prime_physical_compression P hprimeP hdisjoint
      (fun i : Fin M => (i.val : ℤ))
      (fun i j hij => Fin.ext (Int.ofNat_inj.mp hij)) Q actualPaddingCoefficient
      (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp) L K W
      (fun _ => actualPaddingDegreeCut Qp L) h gate hgate keep (a + l * x.val : ℕ)
      (by linarith) (Real.exp_pos _).le (fun q _ => actualPaddingCoefficient_nonneg q)
      (actualPaddingVertex_pos Qp) hV R hbounds.1 hbounds.2.1 hbounds.2.2
      (le_of_not_gt hr)
    change ‖primeBlockCompression P M Q actualPaddingCoefficient
      (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp) L K W
      (fun _ => actualPaddingDegreeCut Qp L) h gate keep (a + l * x.val : ℕ)‖ ≤ 3 * R at hc
    change (if 3 * R < _ then (1 : ℝ) else 0) ≤ if R < _ then 1 else 0
    rw [ite_eq_right (not_lt.mpr hc), ite_eq_right hr]

theorem ModFiveThetaInput.eventually_actual_affine_compression
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input)
    (h l : ℕ) (hh : 0 < h) (E : Finset ℕ)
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
      ∀ gate : ℕ → ℤ → ℤ → Prop, (∀ d n m, gate d n m ↔ gate d m n) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => if
        3 * (Real.exp 1 * (2 * (Real.exp (4 * J) *
          (2 * Real.exp 150 * Real.sqrt W) ^ J))) <
        ‖primeBlockCompression P ⌈Real.exp (103 * L)⌉₊ Q actualPaddingCoefficient
          (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
          L (Real.exp (4 * J)) W (fun _ => actualPaddingDegreeCut Qp L) h gate keep
          (a + l * x.val : ℕ)‖ then (1 : ℝ) else 0) ≤
        Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨A, hA, hbound⟩ := hprime.eventually_actual_affine_compression_uniform hBr
  exact ⟨A, hA, hbound h l hh E hE hEl W hW⟩

end TwoPointCorrelations
end MBoundsActualAffineCompression

section MBoundsActualAffineTesting
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem ModFiveThetaInput.eventually_actual_affine_testing_uniform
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
      ∀ gate : ℕ → ℤ → ℤ → Prop, (∀ d n m, gate d n m ↔ gate d m n) →
      ∀ f : ℤ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let M := ⌈Real.exp (103 * L)⌉₊
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      uniformAverage (fun x : Fin N =>
        let v := paddingTestVector Qp L (fun i : Fin M => (i.val : ℤ) + (a + l * x.val : ℕ)) f
        ‖inner ℂ v (primeBlockCompression P M Q actualPaddingCoefficient
          (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
          L K W (fun _ => actualPaddingDegreeCut Qp L) h gate keep
          (a + l * x.val : ℕ) v)‖) ≤
        (3 * R) * ((l : ℝ) * (2 * M * paddingTiltNormalizer Qp)) +
          ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
            Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨Ac, hAc, hcomp⟩ := hprime.eventually_actual_affine_compression_uniform hBr
  obtain ⟨Av, hAv, hnorm⟩ := hBr.eventually_padding_test_progression_norm
  refine ⟨Ac + Av, by omega, ?_⟩
  intro h l hh hl E hE hEl W hW
  have hcomp := hcomp h l hh E hE hEl W hW
  filter_upwards [hcomp, hnorm, hprime.eventually_actual_pool_masses E W hW]
    with L hcomp hnorm hmass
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
  have hprimeP := centeredPrimeBands_prime E (L ^ (199 / 200 : ℝ)) W J
  have hdisjoint := centeredPrimeBands_disjoint E (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W := fun j => (hmass.2.1 j).2.1
  intro gate hgate f hf a N hN
  have hNc : Real.exp (L ^ Ac / 2) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL (Nat.le_add_right Ac Av)) (by norm_num))).trans hN
  have hNv : Real.exp (L ^ Av / 2) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL (Nat.le_add_left Av Ac)) (by norm_num))).trans hN
  have hNpos : 0 < N := by exact_mod_cast (Real.exp_pos _).trans_le hN
  let : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  let T (x : Fin N) := primeBlockCompression P M Q actualPaddingCoefficient
    (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
    L K W (fun _ => actualPaddingDegreeCut Qp L) h gate keep (a + l * x.val : ℕ)
  let v (x : Fin N) := paddingTestVector Qp L
    (fun i : Fin M => (i.val : ℤ) + (a + l * x.val : ℕ)) f
  have hb := hcomp hL η hη hηone eligible he gate hgate a N hNc
  have hv := hnorm Qp (fun p hp => paddingPrimeSupply_prime hp)
    (fun p hp => paddingPrimeSupply_bounds E L hp) (fun i : Fin M => (i.val : ℤ)) f hf a l N hl hNv
  have hv' : uniformAverage (fun x : Fin N => ‖v x‖ ^ 2) ≤
      (l : ℝ) * (2 * M * paddingTiltNormalizer Qp) := by
    simpa only [v, add_comm ((a + l * _ : ℕ) : ℤ), Fintype.card_fin] using hv
  have htest := (FiniteLaw.uniform (Fin N)).average_operator_test T v
    (3 * R) ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L))
    ((l : ℝ) * (2 * M * paddingTiltNormalizer Qp)) (Real.exp (-(2 * ⌊L⌋₊ : ℕ)))
    (by positivity) (by positivity) ?_ ?_ ?_
  · simpa only [FiniteLaw.uniform_average, T, v, R, K, M, keep, data, Q, Qp, P, J] using htest
  · simpa only [FiniteLaw.uniform_average] using hv'
  · simpa only [FiniteLaw.probability, FiniteLaw.uniform_average, T, R, K, M, keep, data, Q, Qp, P, J] using hb
  · intro x _
    have ht := projected_padding_graph_test P hprimeP hdisjoint
      (fun i : Fin M => (i.val : ℤ) + (a + l * x.val : ℕ))
      (fun i j hij => Fin.ext (Int.ofNat_inj.mp (add_right_cancel hij)))
      Q Qp actualPaddingCoefficient (fun d q => (d, q) ∈ data.pairs) L K W
      (fun _ => actualPaddingDegreeCut Qp L) h
      (fun d i j => gate d i.val j.val ∧ keep ((i.val : ℤ) + (a + l * x.val : ℕ)) ∧
        keep ((j.val : ℤ) + (a + l * x.val : ℕ)))
      (by linarith) (Real.exp_pos _).le (by linarith)
      (fun q _ => actualPaddingCoefficient_nonneg q) hV f hf
    simpa only [primeBlockCompression, T, v, Fintype.card_fin] using ht

theorem ModFiveThetaInput.eventually_actual_affine_testing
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
      ∀ gate : ℕ → ℤ → ℤ → Prop, (∀ d n m, gate d n m ↔ gate d m n) →
      ∀ f : ℤ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let M := ⌈Real.exp (103 * L)⌉₊
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      uniformAverage (fun x : Fin N =>
        let v := paddingTestVector Qp L (fun i : Fin M => (i.val : ℤ) + (a + l * x.val : ℕ)) f
        ‖inner ℂ v (primeBlockCompression P M Q actualPaddingCoefficient
          (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
          L K W (fun _ => actualPaddingDegreeCut Qp L) h gate keep
          (a + l * x.val : ℕ) v)‖) ≤
        (3 * R) * ((l : ℝ) * (2 * M * paddingTiltNormalizer Qp)) +
          ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
            Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨A, hA, hbound⟩ := hprime.eventually_actual_affine_testing_uniform hBr
  exact ⟨A, hA, hbound h l hh hl E hE hEl W hW⟩

end TwoPointCorrelations
end MBoundsActualAffineTesting

section MBoundsProgressionCompressionGate
namespace TwoPointCorrelations

open scoped Classical

lemma progressionEdgeGate_function (h l b : ℕ) (a : ℤ) (k : ℕ) :
    (fun d n m => progressionEdgeGate h l b d (n + (a + l * k)) (m + (a + l * k))) =
      (fun d n m => progressionEdgeGate h l b d (n + a) (m + a)) := by
  funext d n m
  exact propext (progressionEdgeGate_freeze h l b d n m a k)

lemma primeBlockCompression_progression_freeze {J : ℕ} (P : Fin J → Finset ℕ)
    (M : ℕ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h l b : ℕ)
    (keep : ℤ → Prop) (a : ℤ) (k : ℕ) :
    primeBlockCompression P M Q u eligible g L K W extra h
      (fun d n m => progressionEdgeGate h l b d (n + (a + l * k)) (m + (a + l * k)))
      keep (a + l * k) =
    primeBlockCompression P M Q u eligible g L K W extra h
      (fun d n m => progressionEdgeGate h l b d (n + a) (m + a)) keep (a + l * k) := by
  rw [progressionEdgeGate_function]

end TwoPointCorrelations
end MBoundsProgressionCompressionGate

section MWalksRetainedBlockIdentity
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma sum_gated_edges {D V : Type*} [Fintype D] [Fintype V]
    (Q : Finset ℕ) (gate : D → V → V → Prop) (F : D → ℕ → V → V → ℂ) :
    (∑ d : D, ∑ i : V, ∑ j : V, if gate d i j then ∑ q ∈ Q, F d q i j else 0) =
      ∑ e : D × Q, ∑ i : V, ∑ j : V, if gate e.1 i j then F e.1 e.2.val i j else 0 := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro d _
  calc
    _ = ∑ i : V, ∑ j : V, ∑ q : Q, if gate d i j then F d q.val i j else 0 := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases hg : gate d i j
      · simp only [hg, ite_true]
        exact (sum_coe_sort Q (fun q => F d q i j)).symm
      · simp only [hg, ite_false, sum_const_zero]
    _ = ∑ i : V, ∑ q : Q, ∑ j : V, if gate d i j then F d q.val i j else 0 := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := sum_comm

noncomputable def retainedPrimeEdge {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (e : ((j : Fin J) → P j) × Q) (n m : ℤ) : ℂ :=
  if gate (∏ j, (e.1 j).val) n m ∧ keep n ∧ keep m then
    retainedLiouvilleEdge Q u (eligible (∏ j, (e.1 j).val)) (actualPaddingVertex Qp)
      (centeredTuple (∏ j, (e.1 j).val).primeFactors) L K (extra (∏ j, (e.1 j).val))
      (fun z => (actualPaddingDegree (univ.biUnion P) z : ℝ) ≤ 6 * W * J ∧
        actualPaddingDegreeCut Qp L z) h (∏ j, (e.1 j).val) e.2.val n m
  else 0

lemma retainedPrimeEdge_support {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (e : ((j : Fin J) → P j) × Q) (n m : ℤ)
    (hm : m ≠ n + (h * e.2.val * ∏ j, (e.1 j).val : ℕ)) :
    retainedPrimeEdge P Q Qp u eligible L K W extra h gate keep e n m = 0 := by
  unfold retainedPrimeEdge
  split_ifs
  · exact retainedLiouvilleEdge_support _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm
  · rfl

theorem primeBlockCompression_retained_identity {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (M : ℕ) (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (hgate : ∀ d n m, gate d n m ↔ gate d m n)
    (keep : ℤ → Prop) (c : ℤ) :
    let v := paddingTestVector Qp L (fun i : Fin M => (i.val : ℤ) + c) integerLiouville
    inner ℂ v (primeBlockCompression P M Q u eligible (actualPaddingVertex Qp)
      L K W extra h (fun d n m => gate d (n + c) (m + c)) keep c v) =
      (2 * (L : ℂ)) * ∑ e : ((j : Fin J) → P j) × Q, ∑ i : Fin M, ∑ j : Fin M,
        retainedPrimeEdge P Q Qp u eligible L K W extra h gate keep e
          ((i.val : ℤ) + c) ((j.val : ℤ) + c) := by
  dsimp only
  have hg : ∀ d (i j : Fin M),
      (gate d ((i.val : ℤ) + c) ((j.val : ℤ) + c) ∧
        keep ((i.val : ℤ) + c) ∧ keep ((j.val : ℤ) + c)) ↔
      (gate d ((j.val : ℤ) + c) ((i.val : ℤ) + c) ∧
        keep ((j.val : ℤ) + c) ∧ keep ((i.val : ℤ) + c)) := by
    intro d i j
    rw [hgate]
    tauto
  have hi := projected_prime_liouville_quadratic P hprime hdisjoint
    (fun i : Fin M => (i.val : ℤ) + c) Q Qp u eligible L K W extra h
    (fun d i j => gate d ((i.val : ℤ) + c) ((j.val : ℤ) + c) ∧
      keep ((i.val : ℤ) + c) ∧ keep ((j.val : ℤ) + c)) hg
  dsimp only at hi
  rw [primeBlockCompression]
  rw [hi]
  congr 1
  have hs := sum_gated_edges (D := (j : Fin J) → P j) (V := Fin M) Q
    (fun d i j => gate (∏ k, (d k).val) ((i.val : ℤ) + c) ((j.val : ℤ) + c) ∧
      keep ((i.val : ℤ) + c) ∧ keep ((j.val : ℤ) + c))
    (fun d q i j => retainedLiouvilleEdge Q u (eligible (∏ k, (d k).val))
      (actualPaddingVertex Qp) (centeredTuple (∏ k, (d k).val).primeFactors) L K
      (extra (∏ k, (d k).val))
      (fun n => (actualPaddingDegree (univ.biUnion P) n : ℝ) ≤ 6 * W * J ∧
        actualPaddingDegreeCut Qp L n) h (∏ k, (d k).val) q
      ((i.val : ℤ) + c) ((j.val : ℤ) + c))
  refine hs.trans ?_
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold retainedPrimeEdge
  split_ifs <;> rfl

theorem primeBlockCompression_retained_blocks {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (M t : ℕ) (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (hgate : ∀ d n m, gate d n m ↔ gate d m n)
    (keep : ℤ → Prop) :
    let c : ℤ := (t + 2 : ℕ)
    let v := paddingTestVector Qp L (fun i : Fin M => (i.val : ℤ) + c) integerLiouville
    inner ℂ v (primeBlockCompression P M Q u eligible (actualPaddingVertex Qp)
      L K W extra h (fun d n m => gate d (n + c) (m + c)) keep c v) =
      (2 * (L : ℂ)) * edgeBlockSum univ
        (fun e : ((j : Fin J) → P j) × Q => h * e.2.val * ∏ j, (e.1 j).val)
        (fun e n => retainedPrimeEdge P Q Qp u eligible L K W extra h gate keep e n
          ((n : ℤ) + (h * e.2.val * ∏ j, (e.1 j).val : ℕ))) M t := by
  dsimp only
  rw [primeBlockCompression_retained_identity P hprime hdisjoint M Q Qp u eligible
    L K W extra h gate hgate keep]
  rw [directed_block_form_eq _ _ (retainedPrimeEdge_support P Q Qp u eligible
    L K W extra h gate keep)]

end TwoPointCorrelations
end MWalksRetainedBlockIdentity

section MBoundsProgressionBlockTesting
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def ambientLiouvilleBlockForm {J : ℕ} (P : Fin J → Finset ℕ)
    (M : ℕ) (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (t : ℕ) : ℂ :=
  let c : ℤ := (t + 2 : ℕ)
  let v := paddingTestVector Qp L (fun i : Fin M => (i.val : ℤ) + c) integerLiouville
  inner ℂ v (primeBlockCompression P M Q u eligible (actualPaddingVertex Qp)
    L K W extra h (fun d n m => gate d (n + c) (m + c)) keep c v)

lemma ambientLiouvilleBlockForm_eq {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (M : ℕ) (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (hgate : ∀ d n m, gate d n m ↔ gate d m n)
    (keep : ℤ → Prop) (t : ℕ) :
    ambientLiouvilleBlockForm P M Q Qp u eligible L K W extra h gate keep t =
      (2 * (L : ℂ)) * edgeBlockSum univ
        (fun e : ((j : Fin J) → P j) × Q => h * e.2.val * ∏ j, (e.1 j).val)
        (fun e n => retainedPrimeEdge P Q Qp u eligible L K W extra h gate keep e n
          ((n : ℤ) + (h * e.2.val * ∏ j, (e.1 j).val : ℕ))) M t :=
  primeBlockCompression_retained_blocks P hprime hdisjoint M t Q Qp u eligible
    L K W extra h gate hgate keep

lemma ambientLiouvilleBlockForm_progression {J : ℕ} (P : Fin J → Finset ℕ)
    (M : ℕ) (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h l b a k : ℕ) (keep : ℤ → Prop) :
    ambientLiouvilleBlockForm P M Q Qp u eligible L K W extra h
      (progressionEdgeGate h l b) keep (a + l * k) =
      let v := paddingTestVector Qp L
        (fun i : Fin M => (i.val : ℤ) + (a + 2 + l * k : ℕ)) integerLiouville
      inner ℂ v (primeBlockCompression P M Q u eligible (actualPaddingVertex Qp) L K W
        extra h (fun d n m => progressionEdgeGate h l b d
          (n + (a + 2 : ℕ)) (m + (a + 2 : ℕ))) keep (a + 2 + l * k : ℕ) v) := by
  unfold ambientLiouvilleBlockForm
  dsimp only
  rw [show a + l * k + 2 = a + 2 + l * k by omega]
  have hc : ((a + 2 + l * k : ℕ) : ℤ) = (a + 2 : ℕ) + l * k := by
    push_cast
    ring
  rw [hc, primeBlockCompression_progression_freeze]

theorem ModFiveThetaInput.eventually_progression_block_testing_uniform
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
      ∀ b N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let M := ⌈Real.exp (103 * L)⌉₊
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      uniformAverage (fun t : Fin (l * N) =>
        ‖ambientLiouvilleBlockForm P M Q Qp actualPaddingCoefficient
          (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => actualPaddingDegreeCut Qp L)
          h (progressionEdgeGate h l b) keep t.val‖) ≤
        (3 * R) * ((l : ℝ) * (2 * M * paddingTiltNormalizer Qp)) +
          ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
            Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨A, hA, hb⟩ := hprime.eventually_actual_affine_testing_uniform hBr
  refine ⟨A, hA, ?_⟩
  intro h l hh hl E hE hEl W hW
  have hb := hb h l hh hl E hE hEl W hW
  filter_upwards [hb] with L hb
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
  intro b N hN
  apply uniformAverage_le_of_progressions
    (fun t => ‖ambientLiouvilleBlockForm P M Q Qp actualPaddingCoefficient
      (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => actualPaddingDegreeCut Qp L)
      h (progressionEdgeGate h l b) keep t‖) l N hl _
  intro a
  have ht := hb hL η hη hηone eligible he
    (fun d n m => progressionEdgeGate h l b d (n + (a.val + 2 : ℕ)) (m + (a.val + 2 : ℕ)))
    (fun d n m => progressionEdgeGate_symmetric h l b d _ _)
    integerLiouville integerLiouville_norm_le_one (a.val + 2) N hN
  simpa only [ambientLiouvilleBlockForm_progression] using ht

theorem ModFiveThetaInput.eventually_progression_block_testing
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
      ∀ b N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let M := ⌈Real.exp (103 * L)⌉₊
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      uniformAverage (fun t : Fin (l * N) =>
        ‖ambientLiouvilleBlockForm P M Q Qp actualPaddingCoefficient
          (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => actualPaddingDegreeCut Qp L)
          h (progressionEdgeGate h l b) keep t.val‖) ≤
        (3 * R) * ((l : ℝ) * (2 * M * paddingTiltNormalizer Qp)) +
          ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
            Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨A, hA, hbound⟩ := hprime.eventually_progression_block_testing_uniform hBr
  exact ⟨A, hA, hbound h l hh hl E hE hEl W hW⟩

end TwoPointCorrelations
end MBoundsProgressionBlockTesting

section MWalksRetainedEdgeRows
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma retainedLiouvilleEdge_norm_le (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ) (extra keep : ℤ → Prop)
    (h d q : ℕ) (n m : ℤ) (hL : 0 < L) (hu : 0 ≤ u q) (hg : g n ≠ 0) :
    ‖retainedLiouvilleEdge Q u eligible g center L K extra keep h d q n m‖ ≤
      |center n| * retainedPaddingAtom Q u eligible g L K extra n q * ((g n) ^ 2 / L) := by
  unfold retainedLiouvilleEdge
  split_ifs with he
  · have hk : eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n :=
      ⟨he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2.1⟩
    rw [retainedPaddingAtom, ite_eq_left hk]
    calc
      _ = |u q * center n| * ‖integerLiouville n‖ * ‖integerLiouville m‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |u q * center n| * 1 * 1 := by
        gcongr <;> exact integerLiouville_norm_le_one _
      _ = _ := by
        rw [abs_mul, abs_of_nonneg hu]
        field_simp
  · simpa only [norm_zero] using mul_nonneg
      (mul_nonneg (abs_nonneg _) (retainedPaddingAtom_nonneg Q u eligible g L K extra n q hL.le hu))
      (div_nonneg (sq_nonneg _) hL.le)

theorem retainedPrimeEdge_row_bound {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (hL : 0 < L) (hK : 0 ≤ K) (hW : 0 ≤ W) (hu : ∀ q ∈ Q, 0 ≤ u q)
    (hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W) (n : ℤ) :
    (∑ e : ((j : Fin J) → P j) × Q,
      ‖retainedPrimeEdge P Q Qp u eligible L K W extra h gate keep e n
        (n + (h * e.2.val * ∏ j, (e.1 j).val : ℕ))‖) ≤
      K / L * (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ J := by
  let good := (actualPaddingDegree (univ.biUnion P) n : ℝ) ≤ 6 * W * J ∧
    actualPaddingDegreeCut Qp L n
  by_cases hn : good
  · have hq (d : (j : Fin J) → P j) (q : Q) :
        ‖retainedPrimeEdge P Q Qp u eligible L K W extra h gate keep (d, q) n
          (n + (h * q.val * ∏ j, (d j).val : ℕ))‖ ≤
        |centeredTuple (∏ j, (d j).val).primeFactors n| *
          retainedPaddingAtom Q u (eligible (∏ j, (d j).val)) (actualPaddingVertex Qp)
            L K (extra (∏ j, (d j).val)) n q.val *
          ((actualPaddingVertex Qp n) ^ 2 / L) := by
      unfold retainedPrimeEdge
      split_ifs
      · exact retainedLiouvilleEdge_norm_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL
          (hu q.val q.property) (actualPaddingVertex_ne_zero Qp n)
      · simpa only [norm_zero] using mul_nonneg
          (mul_nonneg (abs_nonneg _) (retainedPaddingAtom_nonneg _ _ _ _ _ _ _ _ _ hL.le
            (hu q.val q.property))) (div_nonneg (sq_nonneg _) hL.le)
    have hc : (∑ d : (j : Fin J) → P j,
        |centeredTuple (∏ j, (d j).val).primeFactors n|) ≤ (8 * W) ^ J := by
      have hc := sum_familyCenter_abs_le P hprime hdisjoint n W hV hn.1
      simpa only [familyCenter_zero_eq_centeredTuple _ (fun j p => hprime j _ p.property)
        _ (selectedPrimeValues_injective _ hdisjoint), familyTuple] using hc
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ d : (j : Fin J) → P j,
          |centeredTuple (∏ j, (d j).val).primeFactors n| * K *
            ((actualPaddingVertex Qp n) ^ 2 / L) := by
        apply sum_le_sum
        intro d _
        calc
          _ ≤ ∑ q : Q, |centeredTuple (∏ j, (d j).val).primeFactors n| *
              retainedPaddingAtom Q u (eligible (∏ j, (d j).val)) (actualPaddingVertex Qp)
                L K (extra (∏ j, (d j).val)) n q.val *
              ((actualPaddingVertex Qp n) ^ 2 / L) := sum_le_sum (fun q _ => hq d q)
          _ = |centeredTuple (∏ j, (d j).val).primeFactors n| *
              (∑ q ∈ Q, retainedPaddingAtom Q u (eligible (∏ j, (d j).val)) (actualPaddingVertex Qp)
                L K (extra (∏ j, (d j).val)) n q) * ((actualPaddingVertex Qp n) ^ 2 / L) := by
            rw [← sum_mul, ← mul_sum, sum_coe_sort]
          _ ≤ _ := by
            gcongr
            exact retainedPaddingAtom_sum_le _ _ _ _ _ _ _ _ hL hK
      _ = K / L * (actualPaddingVertex Qp n) ^ 2 *
          (∑ d : (j : Fin J) → P j, |centeredTuple (∏ j, (d j).val).primeFactors n|) := by
        simp only [← sum_mul]
        ring
      _ ≤ _ := by
        gcongr
        · exact paddingVertex_cut_bound Qp L n hn.2
  · have hz (e : ((j : Fin J) → P j) × Q) :
        retainedPrimeEdge P Q Qp u eligible L K W extra h gate keep e n
          (n + (h * e.2.val * ∏ j, (e.1 j).val : ℕ)) = 0 := by
      unfold retainedPrimeEdge retainedLiouvilleEdge
      split_ifs with he he'
      · exact (hn he'.1).elim
      · rfl
      · rfl
    simp only [hz, norm_zero, sum_const_zero]
    positivity

end TwoPointCorrelations
end MWalksRetainedEdgeRows

section MWalksRetainedActiveEdges
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def retainedPrimeStep {J : ℕ} {P : Fin J → Finset ℕ}
    {Q : Finset ℕ} (eligible : ℕ → ℕ → Prop) (h : ℕ)
    (e : ((j : Fin J) → P j) × Q) : ℕ :=
  if eligible (∏ j, (e.1 j).val) e.2.val then h * e.2.val * ∏ j, (e.1 j).val else 0

lemma retainedPrimeEdge_inactive {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (e : ((j : Fin J) → P j) × Q) (n m : ℤ)
    (he : ¬eligible (∏ j, (e.1 j).val) e.2.val) :
    retainedPrimeEdge P Q Qp u eligible L K W extra h gate keep e n m = 0 := by
  simp [retainedPrimeEdge, retainedLiouvilleEdge, he]

lemma retainedPrimeEdge_support_active {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (e : ((j : Fin J) → P j) × Q) (n m : ℤ)
    (hm : m ≠ n + retainedPrimeStep eligible h e) :
    retainedPrimeEdge P Q Qp u eligible L K W extra h gate keep e n m = 0 := by
  by_cases he : eligible (∏ j, (e.1 j).val) e.2.val
  · rw [retainedPrimeStep, ite_eq_left he] at hm
    exact retainedPrimeEdge_support P Q Qp u eligible L K W extra h gate keep e n m hm
  · exact retainedPrimeEdge_inactive P Q Qp u eligible L K W extra h gate keep e n m he

lemma retainedPrimeStep_le {J : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    {L η : ℝ} {eligible : ℕ → ℕ → Prop} (h : ℕ)
    (hη : 0 < η) (hηone : η ≤ 1)
    (heligible : ∀ d q, eligible d q → PaddingPairEligible L η d q)
    (e : ((j : Fin J) → P j) × Q) :
    retainedPrimeStep eligible h e ≤ h * ⌊Real.exp (100 * L + 1)⌋₊ := by
  unfold retainedPrimeStep
  split_ifs with he
  · calc
      _ = h * ((∏ j, (e.1 j).val) * e.2.val) := by ring
      _ ≤ _ := Nat.mul_le_mul_left h (paddingPairEligible_product_upper hη hηone (heligible _ _ he))
  · exact Nat.zero_le _

lemma retainedPrimeEdge_active_step_eq {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (e : ((j : Fin J) → P j) × Q) (n : ℤ) :
    retainedPrimeEdge P Q Qp u eligible L K W extra h gate keep e n
      (n + retainedPrimeStep eligible h e) =
    retainedPrimeEdge P Q Qp u eligible L K W extra h gate keep e n
      (n + (h * e.2.val * ∏ j, (e.1 j).val : ℕ)) := by
  by_cases he : eligible (∏ j, (e.1 j).val) e.2.val
  · rw [retainedPrimeStep, ite_eq_left he]
  · rw [retainedPrimeEdge_inactive P Q Qp u eligible L K W extra h gate keep e n _ he,
      retainedPrimeEdge_inactive P Q Qp u eligible L K W extra h gate keep e n _ he]

lemma ambientLiouvilleBlockForm_active {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (M : ℕ) (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (hgate : ∀ d n m, gate d n m ↔ gate d m n)
    (keep : ℤ → Prop) (t : ℕ) :
    ambientLiouvilleBlockForm P M Q Qp u eligible L K W extra h gate keep t =
      (2 * (L : ℂ)) * edgeBlockSum univ (retainedPrimeStep eligible h)
        (fun e n => retainedPrimeEdge P Q Qp u eligible L K W extra h gate keep e n
          ((n : ℤ) + retainedPrimeStep eligible h e)) M t := by
  unfold ambientLiouvilleBlockForm
  dsimp only
  rw [primeBlockCompression_retained_identity P hprime hdisjoint M Q Qp u eligible
    L K W extra h gate hgate keep]
  rw [directed_block_form_eq _ _ (retainedPrimeEdge_support_active P Q Qp u eligible
    L K W extra h gate keep)]

lemma canonicalTraceFamily_pair_eligible (h : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (d q : ℕ)
    (he : (d, q) ∈ (canonicalTraceFamily h E W L eligible hL hW hE).pairs) : eligible d q := by
  exact ((actualProhibitedPrimeFamily_pairs h _ _ E _ W L eligible _ _ hE d q).mp he).2.2.2

end TwoPointCorrelations
end MWalksRetainedActiveEdges

end DyadicChowlaOai007
