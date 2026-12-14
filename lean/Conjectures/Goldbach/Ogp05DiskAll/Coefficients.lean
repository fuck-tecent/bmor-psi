import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Actual
import Conjectures.Goldbach.Ogp00ElliottAll.Trace27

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

section MWalksWeightedWordCoefficient

open Finset
open scoped Classical

noncomputable def centeredWordBits {R J : ℕ} (p : Fin R → Fin J → G)
    (bits : BooleanCube (R * J)) : ℝ :=
  ∏ i : Fin R, ∏ j : Fin J,
    ((if bits (finProdFinEquiv (i, j)) then 1 else 0) - (gnorm (p i j) : ℝ)⁻¹)

lemma centeredWordBits_abs_le {R J : ℕ} (p : Fin R → Fin J → G)
    (hp : ∀ i j, IsPrimaryPrime (p i j)) (bits : BooleanCube (R * J)) :
    |centeredWordBits p bits| ≤ 1 := by
  unfold centeredWordBits
  simp only [abs_prod]
  apply prod_le_one₀
  · intro i _
    positivity
  · intro i _
    apply prod_le_one₀
    · intro j _
      exact abs_nonneg _
    · intro j _
      have hpos : (0 : ℝ) < gnorm (p i j) := by exact_mod_cast (hp i j).pos
      have hone : (1 : ℝ) ≤ gnorm (p i j) := by exact_mod_cast (hp i j).one_lt.le
      have hinv : (gnorm (p i j) : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr hone
      cases bits (finProdFinEquiv (i, j)) <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · simpa only [zero_sub, abs_neg, abs_of_nonneg (inv_nonneg.mpr hpos.le)] using hinv
      · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - (gnorm (p i j) : ℝ)⁻¹)]
        linarith [inv_nonneg.mpr hpos.le]

noncomputable def actualWordCoefficient {R J m : ℕ}
    (Qp Q : Finset G) (e : Fin m ≃ Qp) (eligible : SignedStep → G → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → G)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J)) : ℝ :=
  (∏ i : Fin R, paddingStateDeparture Qp Q e eligible L K (step i)
    (S i.castSucc) (S i.succ)) * centeredWordBits p bits

lemma actualWordCoefficient_abs_le {R J m : ℕ}
    (Qp Q : Finset G) (e : Fin m ≃ Qp) (eligible : SignedStep → G → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → G)
    (hp : ∀ i j, IsPrimaryPrime (p i j)) (hL : 0 ≤ L)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J)) :
    |actualWordCoefficient Qp Q e eligible L K step p S bits| ≤
      ∏ i : Fin R, L * actualPaddingCoefficient (step i).padding := by
  rw [actualWordCoefficient, abs_mul, abs_prod]
  calc
    _ ≤ (∏ i : Fin R, L * actualPaddingCoefficient (step i).padding) * 1 := by
      apply mul_le_mul _ (centeredWordBits_abs_le p hp bits) (abs_nonneg _)
        (prod_nonneg (fun i _ => mul_nonneg hL (actualPaddingCoefficient_nonneg _)))
      apply prod_le_prod₀
      · intro i _
        exact abs_nonneg _
      · intro i _
        rw [abs_of_nonneg (paddingStateDeparture_nonneg Qp Q e eligible L K _ _ _ hL)]
        exact paddingStateDeparture_le Qp Q e eligible L K _ _ _ hL
    _ = _ := mul_one _

lemma actualWordCoefficient_budget {R J m : ℕ}
    (Qp Q : Finset G) (e : Fin m ≃ Qp) (eligible : SignedStep → G → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → G)
    (hp : ∀ i j, IsPrimaryPrime (p i j)) (hL : 4800 ≤ L) (hR : (R : ℝ) ≤ 4 * L)
    (hdeg : ∀ i, ((step i).padding.primeFactors.card : ℝ) ≤ 100 * Real.log L)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J)) :
    |actualWordCoefficient Qp Q e eligible L K step p S bits| ≤ Real.exp (L ^ 4) := by
  have hLp : 0 ≤ L := by linarith
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLexp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hu (i : Fin R) : L * actualPaddingCoefficient (step i).padding ≤ Real.exp (401 * L) := by
    have hd : actualPaddingCoefficient (step i).padding ≤ Real.exp (400 * L) := by
      unfold actualPaddingCoefficient
      calc
        _ ≤ (Real.exp 4) ^ (step i).padding.primeFactors.card :=
          pow_le_pow_left₀ (by norm_num) hfour _
        _ = Real.exp ((step i).padding.primeFactors.card * 4) := by rw [Real.exp_nat_mul]
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [hdeg i])
    calc
      _ ≤ Real.exp L * Real.exp (400 * L) :=
        mul_le_mul hLexp hd (actualPaddingCoefficient_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply (actualWordCoefficient_abs_le Qp Q e eligible L K step p hp hLp S bits).trans
  calc
    _ ≤ ∏ _i : Fin R, Real.exp (401 * L) :=
      prod_le_prod₀ (fun i _ => mul_nonneg hLp (actualPaddingCoefficient_nonneg _)) (fun i _ => hu i)
    _ = Real.exp ((R : ℝ) * (401 * L)) := by simp only [prod_const, card_univ,
      Fintype.card_fin, Real.exp_nat_mul]
    _ ≤ Real.exp (1604 * L ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hR (show 0 ≤ 401 * L by positivity)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hh : 1604 ≤ L ^ 2 := by nlinarith
      nlinarith [mul_nonneg (show 0 ≤ L ^ 2 - 1604 by linarith) (sq_nonneg L)]

end MWalksWeightedWordCoefficient

section MBoundsActualWordStateIdentity

open Finset
open scoped Classical

def wordVertexSite {R : ℕ} (h : G) (step : Fin R → SignedStep) (n : G)
    (i : Fin (R + 1)) : G :=
  n + wordDisplacement h ((List.ofFn step).take i.val)

lemma wordVertexSite_step {R : ℕ} (h : G) (step : Fin R → SignedStep) (n : G)
    (i : Fin R) :
    wordVertexSite h step n i.succ =
      wordVertexSite h step n i.castSucc + (step i).displacement h := by
  unfold wordVertexSite
  rw [wordDisplacement_take, wordDisplacement_take]
  simp only [Fin.val_succ, Fin.val_castSucc, sum_range_succ]
  have he : wordStepDisplacement h (List.ofFn step) i.val = (step i).displacement h := by
    simp [wordStepDisplacement]
  rw [he]
  ring

lemma retainedWord_eq_state_product {R m : ℕ} (Qp Q : Finset G)
    (hQp : ∀ p ∈ Qp, IsPrimaryPrime p) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : SignedStep → G → Prop) (L K : ℝ)
    (h : G) (step : Fin R → SignedStep) (n : G) :
    scalarWalkProduct h
      (retainedEdgeDeparture Q actualPaddingCoefficient eligible (actualPaddingVertex Qp) L K
        (fun _ => actualPaddingDegreeCut Qp L) h) n (List.ofFn step) =
      ∏ i : Fin R, paddingStateDeparture Qp Q e eligible L K (step i)
        (paddingActiveState Qp e (wordVertexSite h step n i.castSucc))
        (paddingActiveState Qp e (wordVertexSite h step n i.succ)) := by
  rw [scalarWalkProduct_ofFn]
  apply prod_congr rfl
  intro i _
  rw [retainedEdgeDeparture_eq_state Qp Q hQp hQ e]
  change paddingStateDeparture Qp Q e eligible L K (step i)
      (paddingActiveState Qp e (wordVertexSite h step n i.castSucc))
      (paddingActiveState Qp e (wordVertexSite h step n i.castSucc + (step i).displacement h)) = _
  rw [← wordVertexSite_step]

noncomputable def wordCenteredBits {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (h : G) (step : Fin R → SignedStep) (n : G) :
    BooleanCube (R * J) := fun k =>
  let ij := finProdFinEquiv.symm k
  decide (((w ij.2 ij.1).val : G) ∣ wordVertexSite h step n ij.1.castSucc)

lemma wordCenteredBits_apply {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (h : G) (step : Fin R → SignedStep) (n : G)
    (i : Fin R) (j : Fin J) :
    wordCenteredBits w h step n (finProdFinEquiv (i, j)) =
      decide (((w j i).val : G) ∣ wordVertexSite h step n i.castSucc) :=
  congrArg (fun ij : Fin R × Fin J =>
    decide (((w ij.2 ij.1).val : G) ∣ wordVertexSite h step n ij.1.castSucc))
    ((finProdFinEquiv : Fin R × Fin J ≃ Fin (R * J)).symm_apply_apply (i, j))

lemma centeredWord_eq_state_bits {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → G)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (h : G) (n : G) :
    let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
    scalarWalkProduct h (fun t n => centeredTuple t.tuple.primeFactors n) n (List.ofFn step) =
      centeredWordBits (fun i j => (w j i).val) (wordCenteredBits w h step n) := by
  dsimp only
  rw [scalarWalkProduct_ofFn]
  unfold centeredWordBits
  apply prod_congr rfl
  intro i _
  rw [centeredTuple_column w i hprime hdisjoint]
  apply prod_congr rfl
  intro j _
  simp only [wordCenteredBits_apply, decide_eq_true_eq]
  rfl

lemma actualWordCoefficient_integer_identity {J R m : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → G)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Qp Q : Finset G) (hQp : ∀ p ∈ Qp, IsPrimaryPrime p) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : SignedStep → G → Prop) (L K : ℝ) (h : G) (n : G) :
    let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
    actualWordCoefficient Qp Q e eligible L K step (fun i j => (w j i).val)
      (fun i => paddingActiveState Qp e (wordVertexSite h step n i))
      (wordCenteredBits w h step n) =
    scalarWalkProduct h
      (retainedEdgeDeparture Q actualPaddingCoefficient eligible (actualPaddingVertex Qp) L K
        (fun _ => actualPaddingDegreeCut Qp L) h) n (List.ofFn step) *
      scalarWalkProduct h (fun t n => centeredTuple t.tuple.primeFactors n) n (List.ofFn step) := by
  dsimp only
  rw [actualWordCoefficient, retainedWord_eq_state_product Qp Q hQp hQ e,
    centeredWord_eq_state_bits w forward padding hprime hdisjoint]

end MBoundsActualWordStateIdentity
