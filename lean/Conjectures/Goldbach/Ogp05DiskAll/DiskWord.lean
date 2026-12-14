import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Bits
import Conjectures.Goldbach.Ogp05DiskAll.Spread
import Conjectures.Goldbach.Ogp00ElliottAll.Trace28

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

section MBoundsActualAffineWordComparison

open Finset Filter
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem CircuitBound.eventually_actual_disk_word_comparison (hBr : CircuitBound) :
    ∃ A : ℕ, 1000 ≤ A ∧ A ≤ 160000 ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h : G) (J M R s B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, gnorm p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ((data.P ∪ data.Q).card : ℝ) ≤ Real.exp L →
      (s : ℝ) ≤ L → ((J + M : ℕ) : ℝ) ≤ L ^ 2 →
      (data.pairs.card : ℝ) ≤ Real.exp (101 * L) →
      0 < R → ((R + 1 : ℕ) : ℝ) ≤ 4 * L → ((R * J : ℕ) : ℝ) ≤ L ^ 2 →
      ∀ (Q : Finset G), Q ⊆ retainedPrimeDivisors data.Q →
      ∀ (P : Fin J → Finset G)
        (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → G),
      (∀ j, ∀ p ∈ P j, IsPrimaryPrime p) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ i, ((padding i).primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (label : Fin R × Fin J → ↥(data.P ∪ data.Q)),
      (∀ i j, (label (i, j)).val = (w j i).val) →
      wordDisplacement h (columnTupleWord w forward padding) = 0 →
      ∀ (eligible : G → G → Prop) (K : ℝ) (b : G) (N : ℕ) (X : ℝ),
      0 ≤ X → 100 * (N : ℝ) ≤ Real.sqrt X → Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient eligible
        (actualPaddingVertex data.Q) (fun d => centeredTuple d.primeFactors) L K
        (fun _ => actualPaddingDegreeCut data.Q L) h
        (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z)
      |uniformAverage (fun x : GaussDisk.disk X => scalarWalkProduct h weight (x.val + b)
          (columnTupleWord w forward padding)) -
        (data.residueLaw B hB).average (fun r => scalarWalkProduct h weight (data.residueOrigin r)
          (columnTupleWord w forward padding))| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hAmax, hcomp⟩ := hBr.eventually_weighted_word_comparison
  refine ⟨A, hA, hAmax, ?_⟩
  filter_upwards [hcomp, eventually_ge_atTop (4800 : ℝ)] with L hcomp hL
  intro h J M R s B data hB hpool hBL hcount hs hJM hpairs hR hRL hRJ Q hQ P w forward padding
    hprime hdisjoint hdeg label hlabel hclosed eligible K b N X hX hnX hN
  let m := Fintype.card ↥data.Q
  let e : Fin m ≃ data.Q := (Fintype.equivFin ↥data.Q).symm
  let primes := data.P ∪ data.Q
  let modulus := primeResidueModuli primes
  let (i : Fin (Fintype.card primes)) : NeZero (modulus i) :=
    ⟨Nat.ne_of_gt (primeAt_prime primes (fun p hp => data.prime ⟨p, hp⟩) i).pos⟩
  let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
  let literal := actualWordLiterals data s e step label
  let F := fun z : ∀ i, ZMod (modulus i) => actualWordBoolean data s Q e step
    (fun i j => (w j i).val) eligible L K
    (residueCircuitInputs modulus (primeLiteralCoordinate primes literal) (primeLiteralTest primes literal) z)
  have hp : ∀ p ∈ primes, IsPrimaryPrime p := fun p hp => data.prime ⟨p, hp⟩
  have hcard : (Fintype.card primes : ℝ) ≤ Real.exp L := by
    simpa only [Fintype.card_coe] using hcount
  have hm : (m : ℝ) ≤ Real.exp L := by
    have he : m = data.Q.card := by simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e
    rw [he]
    have hq : (data.Q.card : ℝ) ≤ primes.card := by
      exact_mod_cast card_le_card (subset_union_right : data.Q ⊆ primes)
    exact hq.trans (by simpa only [Fintype.card_coe] using hcard)
  have hpzero : 0 < Fintype.card primes := by
    simpa only [Fintype.card_coe] using card_pos.mpr hpool
  have hmod : ∀ i, (modulus i : ℝ) ≤ Real.exp L := by
    intro i
    exact (show (modulus i : ℝ) ≤ B by
      exact_mod_cast hB _ ((Fintype.equivFin primes).symm i).property).trans hBL
  have : Nonempty ↥(GaussDisk.disk X) :=
    ⟨⟨0, GaussDisk.mem_disk.mpr (by simpa [GaussDisk.N] using hX)⟩⟩
  have hN0 : 0 < N := by exact_mod_cast (Real.exp_pos _).trans_le hN
  have hspread := disk_spread hN0 hnX hX primes hp b
  have hR' : (R : ℝ) ≤ 4 * L := by push_cast at hRL; linarith
  have hsize := prohibitedWordKeepCircuit_size_budget data.pairs h s (J + M)
    (actualWordBadIndex data s R m) L (by linarith) hRL hs hJM hpairs
    (data.pair_primeFactors_card)
  have hc := hcomp (Fintype.card primes) modulus hpzero (by linarith)
    hmod (R + 1) m (R * J) _ ⌊400 * Real.log L⌋₊
    hm (Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))) hRL hRJ
    (primeLiteralCoordinate primes literal) (primeLiteralTest primes literal)
    (actualWordQIndex data s R m) (actualWordPIndex data s R m)
    (actualWordCoefficient data.Q Q e (fun t => eligible t.tuple) L K step (fun i j => (w j i).val))
    (prohibitedWordKeepCircuit data.pairs h s (actualWordBadIndex data s R m))
    (fun b => actualWordCoefficient_budget data.Q Q e (fun t => eligible t.tuple) L K step _
      (fun i j => hprime j _ (w j i).property) hL hR' hdeg _ _)
    ((prohibitedWordKeepCircuit_depth data.pairs h s _).trans (by norm_num)) hsize (fun x : GaussDisk.disk X => primeCode primes (x.val + b)) N hspread hN
  change |uniformAverage (fun x : GaussDisk.disk X => F (primeCode primes (x.val + b))) -
    uniformAverage F| ≤ Real.exp (-(L ^ 9)) at hc
  let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient eligible
    (actualPaddingVertex data.Q) (fun d => centeredTuple d.primeFactors) L K
    (fun _ => actualPaddingDegreeCut data.Q L) h
    (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z)
  have hF (n : G) : F (primeCode primes n) =
      scalarWalkProduct h weight n (columnTupleWord w forward padding) := by
    have he : residueCircuitInputs modulus (primeLiteralCoordinate primes literal)
        (primeLiteralTest primes literal) (primeCode primes n) =
        actualWordIntegerBits data s e step label n :=
      funext (primeLiteral_integer_input primes hp literal n)
    unfold F
    rw [he]
    exact actualWordBoolean_integer data s Q hQ e w forward padding hprime hdisjoint label hlabel
      eligible L K (by linarith) n hR hclosed
  have hmodel : (data.residueLaw B hB).average (fun r =>
      scalarWalkProduct h weight (data.residueOrigin r) (columnTupleWord w forward padding)) =
      uniformAverage F := by
    rw [← data.residue_average_canonical hB F]
    apply congrArg (data.residueLaw B hB).average
    funext r
    rw [← hF, data.canonical_origin]
  dsimp only
  rw [hmodel]
  have hsample : (fun x : GaussDisk.disk X => scalarWalkProduct h weight (x.val + b)
      (columnTupleWord w forward padding)) =
      (fun x : GaussDisk.disk X => F (primeCode primes (x.val + b))) := by
    funext x
    exact (hF (x.val + b)).symm
  rw [hsample]
  exact hc

end MBoundsActualAffineWordComparison
