import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Paths
import Conjectures.Goldbach.Ogp05DiskAll.PrimeFamily
import Conjectures.Goldbach.Ogp00ElliottAll.Trace23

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

section MWalksTupleColumnWords

open Finset
open scoped Classical

private def cyclicIndex (R : ℕ) (hR : 0 < R) (t : ℕ) : Fin R :=
  ⟨t % R, Nat.mod_lt _ hR⟩

private lemma cyclicIndex_val {R : ℕ} (hR : 0 < R) (t : Fin R) :
    cyclicIndex R hR t.val = t := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt t.isLt

def columnTuple {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (i : Fin R) : G := ∏ j, (w j i).val

def columnTupleWord {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → G) :
    List SignedStep := List.ofFn (fun i => ⟨forward i, columnTuple w i, padding i⟩)

noncomputable def tupleColumnPattern {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → G) (j : Fin J) : ColumnWordPattern (P j) where
  length := R
  label t := w j (cyclicIndex R hR t)
  forward t := forward (cyclicIndex R hR t)
  padding t := padding (cyclicIndex R hR t)
  otherColumns t := ∏ l ∈ univ.erase j, (w l (cyclicIndex R hR t)).val

lemma tupleColumnPattern_label {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → G) (j : Fin J) (i : Fin R) :
    (tupleColumnPattern w hR forward padding j).label i.val = w j i := by
  simp only [tupleColumnPattern, cyclicIndex_val]

lemma columnTuple_split {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (i : Fin R) (j : Fin J) :
    (w j i).val * (∏ l ∈ univ.erase j, (w l i).val) = columnTuple w i := by
  exact mul_prod_erase univ (fun l => (w l i).val) (mem_univ j)

lemma tupleColumnPattern_step {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → G) (j : Fin J) (i : Fin R) :
    (tupleColumnPattern w hR forward padding j).step Subtype.val i.val =
      ⟨forward i, columnTuple w i, padding i⟩ := by
  simp only [ColumnWordPattern.step, tupleColumnPattern, cyclicIndex_val, columnTuple_split]

lemma tupleColumnPattern_word {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → G) (j : Fin J) :
    (tupleColumnPattern w hR forward padding j).word Subtype.val =
      columnTupleWord w forward padding := by
  unfold ColumnWordPattern.word columnTupleWord
  congr 1
  funext i
  exact tupleColumnPattern_step w hR forward padding j i

lemma tupleColumnPattern_not_dvd_other {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → G) (j : Fin J)
    (hprime : ∀ l, ∀ p ∈ P l, IsPrimaryPrime p) (hdisjoint : ∀ l, l ≠ j → Disjoint (P j) (P l)) :
    ∀ p : P j, ∀ t < R,
      ¬p.val ∣ (tupleColumnPattern w hR forward padding j).otherColumns t := by
  intro p t _ hdiv
  have hp := hprime j p.val p.property
  change p.val ∣ ∏ l ∈ univ.erase j, (w l (cyclicIndex R hR t)).val at hdiv
  have hex := (hp.2.dvd_finsetProd_iff (S := univ.erase j) (fun l => (w l (cyclicIndex R hR t)).val)).mp hdiv
  obtain ⟨l, hl, hpl⟩ := hex
  have hlne := (mem_erase.mp hl).1
  have hq : (w l (cyclicIndex R hR t)).val = p.val :=
    ((prime_dvd_prime_iff_eq hp (hprime l _ (w l _).property)).mp hpl).symm
  exact (disjoint_left.mp (hdisjoint l hlne)) p.property (hq ▸ (w l _).property)

end MWalksTupleColumnWords

section MBoundsActualPaddingProduct

open Finset

theorem paddingWordWeight_eq_prod_sites (Q : Finset G)
    (weight : ℕ → G → G → ℝ) (next : ℕ → G → G → G)
    {m : ℕ} (i : ℕ) (n : G) (q : Fin m → Q) (site : Fin (m + 1) → G)
    (hzero : site 0 = n)
    (hstep : ∀ t : Fin m, site t.succ = next (i + t.val) (site t.castSucc) (q t).val) :
    paddingWordWeight Q weight next i n q =
      ∏ t : Fin m, weight (i + t.val) (site t.castSucc) (q t).val := by
  induction m generalizing i n with
  | zero => simp [paddingWordWeight]
  | succ m ih =>
      rw [paddingWordWeight, Fin.prod_univ_succ]
      have hz : site (Fin.succ 0) = next i n (q 0).val := by
        simpa only [Fin.val_zero, Nat.add_zero, Fin.castSucc_zero, hzero] using hstep 0
      have hs : ∀ t : Fin m, (fun u : Fin (m + 1) => site u.succ) t.succ =
          next (i + 1 + t.val) ((fun u : Fin (m + 1) => site u.succ) t.castSucc)
            ((Fin.tail q) t).val := by
        intro t
        simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 t.val,
          Fin.succ_castSucc, Fin.tail] using hstep t.succ
      rw [ih (i + 1) _ (Fin.tail q) (fun u => site u.succ) hz hs]
      simp only [Fin.val_zero, Nat.add_zero, Fin.castSucc_zero, hzero]
      congr 1
      apply prod_congr rfl
      intro t _
      simp only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 t.val,
        Fin.succ_castSucc, Fin.tail]

lemma wordDisplacement_take_succ (h : G) (word : List SignedStep) (t : ℕ) :
    wordDisplacement h (word.take (t + 1)) =
      wordDisplacement h (word.take t) + wordStepDisplacement h word t := by
  simp only [wordDisplacement_take, sum_range_succ]

theorem paddingWordWeight_eq_departure_product {Q : Finset G} {m : ℕ}
    (h : G) (step : Fin m → SignedStep) (q : Fin m → Q)
    (weight : ℕ → G → G → ℝ) (next : ℕ → G → G → G) (n : G)
    (hnext : ∀ t : Fin m, ∀ z, next t.val z (q t).val = z + (step t).displacement h) :
    paddingWordWeight Q weight next 0 n q =
      ∏ t : Fin m, weight t.val
        (n + wordDisplacement h ((List.ofFn step).take t.val)) (q t).val := by
  let site (t : Fin (m + 1)) := n + wordDisplacement h ((List.ofFn step).take t.val)
  have hz : site 0 = n := by simp [site]
  have hs (t : Fin m) : site t.succ = next (0 + t.val) (site t.castSucc) (q t).val := by
    rw [Nat.zero_add, hnext]
    simp only [site, Fin.val_succ, Fin.val_castSucc, wordDisplacement_take_succ]
    have ht : wordStepDisplacement h (List.ofFn step) t.val = (step t).displacement h := by
      simp only [wordStepDisplacement, List.getElem?_ofFn, t.isLt, dite_true, Fin.eta,
        Option.map_some, Option.getD_some]
    rw [ht, add_assoc]
  simpa only [Nat.zero_add, site, Fin.val_castSucc] using
    paddingWordWeight_eq_prod_sites Q weight next 0 n q site hz hs

theorem retainedColumnPaddingWeight_eq_departure_product {J k : ℕ}
    {P : Fin J → Finset G} (Q : Finset G) (u : G → ℝ)
    (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → G → Prop)
    (g : G → ℝ) (L K : ℝ)
    (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → G → Prop)
    (next : ColumnPrimeAssignment J (2 * k) P → ℕ → G → G → G)
    (h : G) (n : G) (w : ColumnPrimeAssignment J (2 * k) P)
    (forward : Fin (2 * k) → Bool) (q : Fin (2 * k) → Q)
    (hnext : ∀ i : Fin (2 * k), ∀ z, next w i.val z (q i).val =
      z + (SignedStep.mk (forward i) (columnTuple w i) (q i).val).displacement h) :
    retainedColumnPaddingWeight Q u eligible g L K extra next n w q =
      ∏ i : Fin (2 * k), retainedPaddingAtom Q u (eligible w i.val) g L K (extra w i.val)
        (n + wordDisplacement h ((columnTupleWord w forward (fun i => (q i).val)).take i.val))
        (q i).val := by
  exact paddingWordWeight_eq_departure_product h
    (fun i => SignedStep.mk (forward i) (columnTuple w i) (q i).val) q
    (fun i z r => retainedPaddingAtom Q u (eligible w i) g L K (extra w i) z r)
    (next w) n hnext

end MBoundsActualPaddingProduct

section MWalksClosedWordPadding

open Finset
open scoped Classical

noncomputable def retainedEdgeDeparture (Q : Finset G) (u : G → ℝ)
    (eligible : SignedStep → G → Prop) (g : G → ℝ) (L K : ℝ)
    (extra : SignedStep → G → Prop) (h : G) (t : SignedStep) (n : G) : ℝ :=
  if t.padding ∈ Q ∧ eligible t t.padding ∧ (t.padding : G) ∣ n ∧
      integerEdgeKeep Q u (eligible t) g L K (extra t) n ∧
      integerEdgeKeep Q u (eligible t) g L K (extra t) (n + t.displacement h)
  then L * u t.padding / (g n) ^ 2 else 0

lemma retainedEdgeDeparture_nonneg (Q : Finset G) (u : G → ℝ)
    (eligible : SignedStep → G → Prop) (g : G → ℝ) (L K : ℝ)
    (extra : SignedStep → G → Prop) (h : G) (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (t : SignedStep) (n : G) :
    0 ≤ retainedEdgeDeparture Q u eligible g L K extra h t n := by
  unfold retainedEdgeDeparture
  split_ifs
  · exact div_nonneg (mul_nonneg hL (hu _)) (sq_nonneg _)
  · exact le_rfl

lemma retainedEdgeDeparture_le_atom (Q : Finset G) (u : G → ℝ)
    (eligible : SignedStep → G → Prop) (g : G → ℝ) (L K : ℝ)
    (extra : SignedStep → G → Prop) (h : G) (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (t : SignedStep) (n : G) :
    retainedEdgeDeparture Q u eligible g L K extra h t n ≤
      retainedPaddingAtom Q u (eligible t) g L K (extra t) n t.padding := by
  unfold retainedEdgeDeparture
  split_ifs with ht
  · have hs : eligible t t.padding ∧ (t.padding : G) ∣ n ∧
        integerEdgeKeep Q u (eligible t) g L K (extra t) n :=
      ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
    simp only [retainedPaddingAtom, ite_eq_left hs, le_refl]
  · exact retainedPaddingAtom_nonneg Q u (eligible t) g L K (extra t) n t.padding hL (hu _)

theorem closed_signed_word_factorization (Q : Finset G) (u : G → ℝ)
    (eligible : SignedStep → G → Prop) (g : G → ℝ) (center : SignedStep → G → ℝ)
    (L K : ℝ) (extra : SignedStep → G → Prop) (h : G) (n : G) (word : List SignedStep)
    (hg : ∀ n, g n ≠ 0)
    (hperiod : ∀ t, ∀ q ∈ Q, ∀ z, center t (z + (h * q * t.tuple : G)) = center t z)
    (hclosed : wordDisplacement h word = 0) :
    scalarWalkProduct h (fun t x =>
      signedIntegerWeight Q u (eligible t) g (center t) L K (extra t) h t x) n word =
      scalarWalkProduct h (retainedEdgeDeparture Q u eligible g L K extra h) n word *
        scalarWalkProduct h center n word := by
  rw [signedIntegerWeight_closed_normalize Q u eligible g center L K extra h n word
    hg hperiod hclosed]
  rw [← scalarWalkProduct_mul]
  apply scalarWalkProduct_congr
  intro t x
  unfold retainedEdgeDeparture
  split_ifs <;> ring

lemma scalarWalkProduct_nonneg (h : G) (weight : SignedStep → G → ℝ)
    (hw : ∀ t n, 0 ≤ weight t n) (n : G) (word : List SignedStep) :
    0 ≤ scalarWalkProduct h weight n word := by
  induction word generalizing n with
  | nil => exact zero_le_one
  | cons t word ih => exact mul_nonneg (hw t n) (ih _)

theorem scalarWalkProduct_ofFn {m : ℕ} (h : G) (weight : SignedStep → G → ℝ)
    (step : Fin m → SignedStep) (n : G) :
    scalarWalkProduct h weight n (List.ofFn step) =
      ∏ i : Fin m, weight (step i) (n + wordDisplacement h ((List.ofFn step).take i.val)) := by
  induction m generalizing n with
  | zero => simp [scalarWalkProduct]
  | succ m ih =>
      rw [List.ofFn_succ, scalarWalkProduct, ih, Fin.prod_univ_succ]
      simp only [Fin.val_zero, List.take_zero, wordDisplacement_nil, add_zero]
      congr 1
      apply prod_congr rfl
      intro i _
      simp only [Fin.val_succ, List.take_succ_cons, wordDisplacement_cons, add_assoc]

end MWalksClosedWordPadding

section MWalksTupleColumnCover

open Finset
open scoped Classical

noncomputable def ColumnLowRank {α : Type*} [Fintype α] [DecidableEq α]
    (w : ColumnWordPattern α) (hn : 0 < w.length) (h : G)
    (perfect : Finset (Fin w.length)) (cut : Fin w.length) (r : ℕ) : Prop :=
  ∀ S : Finset (EqualLabelPairs (fun i : perfect.erase cut => w.label i.val.val)), S.card = r →
    ¬LinearIndependent ℂ (pairFamily (labelPairVectors
      (fun i : perfect.erase cut => w.label i.val.val)
      (fun i => formalDeparture (columnNatLabel (fun i : Fin w.length => w.label i.val) hn)
        (fun t => (w.coefficient h t : ℂ)) i.val.val)) S)

theorem tuple_column_array_cover {J R : ℕ} (P : Fin J → Finset G)
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → G)
    (hprime : ∀ j, ∀ p ∈ P j, IsPrimaryPrime p)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    {h : G} {s r : ℕ} {supply : G → G → Prop} {x : G} (hh : h ≠ 0) (hs : 0 < s)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hlit : ∀ i ∈ perfect, ((padding i : G) * columnTuple w i) ∣
      x + wordDisplacement h ((columnTupleWord w forward padding).take i.val))
    (heligible : ∀ a ∈ columnTupleWord w forward padding, supply a.tuple a.padding)
    (hq : ∀ a ∈ columnTupleWord w forward padding, a.padding ≠ 0)
    (hsq : ∀ a ∈ columnTupleWord w forward padding, Canonical a.tuple)
    (hcard : ∀ a ∈ columnTupleWord w forward padding, a.tuple.primeFactors.card = J)
    (hleft : ((columnTupleWord w forward padding).take cut.val).IsChain
      (fun a b => a.tuple ≠ b.tuple))
    (hright : ((columnTupleWord w forward padding).drop cut.val).IsChain
      (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt (columnTupleWord w forward padding) p j →
      ¬p ∣ h ∧ ∀ a ∈ columnTupleWord w forward padding, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x (columnTupleWord w forward padding) y →
      ¬ProhibitedSite h s supply y)
    (L : ℝ) (hL : 1 ≤ L) (hRL : (R : ℝ) ≤ 2 * L)
    (hsL : L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ))
    (hrL : (r : ℝ) ≤ L ^ (1 / 50 : ℝ))
    (hI : (imperfectColumnCount (perfect.erase cut) : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ))
    (hno : ∀ j, ColumnLowRank (tupleColumnPattern w hR forward padding j) hR h perfect cut r) :
    ∃ code : BudgetColumnArrayCode J (2 * R) L,
      ∀ j i l, decodeBudgetColumnArray (show R ≤ 2 * R by omega) code j i l =
        decide (w j i = w j l) := by
  have hcol : ∀ j, ∃ code : BudgetColumnCode (2 * R) L,
      decodeBudgetColumnPattern (show R ≤ 2 * R by omega) code =
        fun i l => decide (w j i = w j l) := by
    intro j
    let c := tupleColumnPattern w hR forward padding j
    have he : c.word Subtype.val = columnTupleWord w forward padding :=
      tupleColumnPattern_word w hR forward padding j
    have hv : Function.Injective (Subtype.val : P j → G) := Subtype.val_injective
    have hp : ∀ p : P j, IsPrimaryPrime p.val := fun p => hprime j _ p.property
    have ho := tupleColumnPattern_not_dvd_other w hR forward padding j hprime (hdisjoint j)
    have ht : ∀ i ∈ perfect, (c.step Subtype.val i.val).divisor ∣
        x + wordDisplacement h ((c.word Subtype.val).take i.val) := by
      intro i hi
      rw [he, tupleColumnPattern_step]
      exact hlit i hi
    obtain ⟨code, hc⟩ := c.numerical_column_in_universe hR Subtype.val hv hp ho hh hs
      perfect cut ht (by simpa only [he] using heligible)
      (by simpa only [he] using hq) (by simpa only [he] using hsq)
      (by simpa only [he] using hcard) (by simpa only [he] using hleft)
      (by simpa only [he] using hright) (by simpa only [he] using hsupport)
      (by simpa only [he] using hsurvive) L hL hRL hsL hrL hI (hno j)
    refine ⟨code, hc.trans ?_⟩
    funext i l
    exact congrArg₂ (fun a b : P j => decide (a = b))
      (tupleColumnPattern_label w hR forward padding j i)
      (tupleColumnPattern_label w hR forward padding j l)
  obtain ⟨code, hc⟩ := budget_column_array_cover (show R ≤ 2 * R by omega)
    (fun j i l => decide (w j i = w j l)) hcol
  exact ⟨code, fun j i l => congrFun (congrFun (congrFun hc j) i) l⟩

end MWalksTupleColumnCover

section MWalksTupleColumnResampling

open Finset
open scoped Classical

private def wordPosition (R : ℕ) (hR : 0 < R) (t : ℕ) : Fin R :=
  ⟨t % R, Nat.mod_lt _ hR⟩

private lemma wordPosition_val {R : ℕ} (hR : 0 < R) (i : Fin R) :
    wordPosition R hR i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

noncomputable def resampledTupleColumnPattern {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → G) (j : Fin J) :
    ColumnWordPattern (patternClasses (w j)) where
  length := R
  label t := patternCoordinate (w j) (wordPosition R hR t)
  forward t := forward (wordPosition R hR t)
  padding t := padding (wordPosition R hR t)
  otherColumns t := ∏ l ∈ univ.erase j, (w l (wordPosition R hR t)).val

lemma resampledTupleColumnPattern_word {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → G) (j : Fin J)
    (x : patternClasses (w j) → P j) :
    (resampledTupleColumnPattern w hR forward padding j).word (fun c => (x c).val) =
      columnTupleWord (Function.update w j (patternResample (w j) x)) forward padding := by
  change List.ofFn (fun i : Fin R =>
    (resampledTupleColumnPattern w hR forward padding j).step (fun c => (x c).val) i.val) =
      List.ofFn (fun i : Fin R =>
        (⟨forward i, columnTuple (Function.update w j (patternResample (w j) x)) i, padding i⟩ : SignedStep))
  congr 1
  funext i
  simp only [ColumnWordPattern.step, resampledTupleColumnPattern, wordPosition_val]
  congr 1
  rw [← columnTuple_split _ i j]
  congr 1
  · simp [patternResample]
  · apply prod_congr rfl
    intro l hl
    simp only [Function.update_of_ne (mem_erase.mp hl).1]

theorem tuple_column_high_rank_sum {J R : ℕ} {P : Fin J → Finset G}
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → G) (j : Fin J)
    (F : Finset (Fin R → P j))
    (hpattern : ∀ v ∈ F, ∀ a b, v a = v b ↔ w j a = w j b)
    (h : G) (Q D B H : ℕ) (hP : ∀ p ∈ P j, IsPrimaryPrime p)
    (hV : 0 < primeHarmonicMass (P j)) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ gnorm p) (hbound : ∀ p ∈ P j, gnorm p ≤ B)
    (hq : ∀ i, gnorm (padding i) ≤ Q)
    (hd : ∀ i, gnorm (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (left right : ρ → ℕ) (control : ρ → patternClasses (w j))
    (hl : ∀ i, left i ≤ R) (hr : ∀ i, right i ≤ R)
    (hind : LinearIndependent ℂ (Sum.elim
      (fun i => formalDeparture (resampledTupleColumnPattern w hR forward padding j).label
          (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℂ))
          (left i) -
        formalDeparture (resampledTupleColumnPattern w hR forward padding j).label
          (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℂ))
          (right i))
      (fun i => Pi.basisFun ℂ (patternClasses (w j)) (control i))))
    (base : (patternClasses (w j) → P j) → G)
    (hlit : ∀ x, patternResample (w j) x ∈ F → ∀ i,
      ((x (control i)).val : G) ∣ base x + wordDisplacement h
        ((columnTupleWord (Function.update w j (patternResample (w j) x)) forward padding).take (left i)))
    (hrit : ∀ x, patternResample (w j) x ∈ F → ∀ i,
      ((x (control i)).val : G) ∣ base x + wordDisplacement h
        ((columnTupleWord (Function.update w j (patternResample (w j) x)) forward padding).take (right i))) :
    (∑ v ∈ F, ∏ p ∈ univ.image v, (gnorm p.val : ℝ)⁻¹) ≤
      primeHarmonicMass (P j) ^ (univ.image (w j)).card *
        Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (rankProduct (2 * R * (gnorm h * Q * D) * B)) : ℝ))) ^ Fintype.card ρ) := by
  classical
  have hresample := same_pattern_resampled_sum (w j) F
    (fun p : P j => (gnorm p.val : ℝ)⁻¹) (fun p => by positivity)
    (fun v => if v ∈ F then 1 else 0) (fun v => by split_ifs <;> positivity) hpattern
  have hrank := (resampledTupleColumnPattern w hR forward padding j).reciprocal_high_rank_bound
    h Q D B H (P j) hP hV hH hlo hbound
    (fun t _ => hq (wordPosition R hR t))
    (fun t _ => hd (wordPosition R hR t)) left right control hl hr hind base
    (fun x => patternResample (w j) x ∈ F)
    (by intro x hx i; rw [resampledTupleColumnPattern_word]; exact hlit x hx i)
    (by intro x hx i; rw [resampledTupleColumnPattern_word]; exact hrit x hx i)
  have hcard : Fintype.card (patternClasses (w j)) = (univ.image (w j)).card :=
    Fintype.card_coe _
  rw [hcard] at hrank
  calc
    _ ≤ ∑ x : patternClasses (w j) → P j,
        if patternResample (w j) x ∈ F then ∏ c, (gnorm (x c).val : ℝ)⁻¹ else 0 := by
      simpa [mul_ite] using hresample
    _ ≤ _ := by
      convert hrank using 1
      · apply sum_congr rfl
        intro x _
        split_ifs <;> rfl
      · rfl

end MWalksTupleColumnResampling

section MWalksSelectedPairRank

open Finset

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem selected_label_pairs_independent (label : ι → α) (offset : ι → α → ℂ)
    (S : Finset (EqualLabelPairs label))
    (hind : LinearIndependent ℂ (pairFamily (labelPairVectors label offset) S)) :
    LinearIndependent ℂ (Sum.elim
      (fun p : S => offset p.val.val.2.1 - offset p.val.val.2.2)
      (fun p : S => Pi.basisFun ℂ α p.val.val.1)) := by
  apply pairFamily_sum_independent
  convert hind using 1
  funext z
  rcases z with ⟨p, j⟩
  fin_cases j <;> simp [pairFamily, labelPairVectors]

end MWalksSelectedPairRank

section MBoundsCoordinateEmbedding

open Finset
open scoped Classical

variable {α β ρ : Type*} [Fintype α] [Fintype β]

lemma extendByZero_basis (e : α → β) (he : Function.Injective e) (a : α) :
    Function.ExtendByZero.linearMap ℂ ℂ e (Pi.basisFun ℂ α a) = Pi.basisFun ℂ β (e a) := by
  classical
  ext b
  by_cases hb : ∃ c, e c = b
  · obtain ⟨c, rfl⟩ := hb
    change Function.extend e (Pi.basisFun ℂ α a) 0 (e c) = _
    rw [he.extend_apply]
    simp [Pi.basisFun_apply, Pi.single_apply, he.eq_iff]
  · change Function.extend e (Pi.basisFun ℂ α a) 0 b = _
    rw [Function.extend_apply' _ _ _ hb]
    have hne : b ≠ e a := fun h => hb ⟨a, h.symm⟩
    simp [Pi.basisFun_apply, hne]

omit [Fintype α] [Fintype β] in
lemma extendByZero_injective (e : α → β) (he : Function.Injective e) :
    Function.Injective (Function.ExtendByZero.linearMap ℂ ℂ e) := by
  intro x y hxy
  funext a
  have h := congrFun hxy (e a)
  simpa only [Function.ExtendByZero.linearMap_apply, he.extend_apply] using h

lemma formalDeparture_extend (e : α → β) (he : Function.Injective e)
    (label : ℕ → α) (coefficient : ℕ → ℂ) (n : ℕ) :
    Function.ExtendByZero.linearMap ℂ ℂ e (formalDeparture label coefficient n) =
      formalDeparture (e ∘ label) coefficient n := by
  unfold formalDeparture
  simp only [map_sum, map_smul, extendByZero_basis e he, Function.comp_apply]

theorem selected_rank_rename_iff (e : α → β) (he : Function.Injective e)
    (label : ℕ → α) (coefficient : ℕ → ℂ) (left right : ρ → ℕ) (control : ρ → α) :
    LinearIndependent ℂ (Sum.elim
      (fun i => formalDeparture label coefficient (left i) - formalDeparture label coefficient (right i))
      (fun i => Pi.basisFun ℂ α (control i))) ↔
    LinearIndependent ℂ (Sum.elim
      (fun i => formalDeparture (e ∘ label) coefficient (left i) -
        formalDeparture (e ∘ label) coefficient (right i))
      (fun i => Pi.basisFun ℂ β (e (control i)))) := by
  let E := Function.ExtendByZero.linearMap ℂ ℂ e
  have hfamily : (E ∘ Sum.elim
      (fun i => formalDeparture label coefficient (left i) - formalDeparture label coefficient (right i))
      (fun i => Pi.basisFun ℂ α (control i))) = Sum.elim
      (fun i => formalDeparture (e ∘ label) coefficient (left i) -
        formalDeparture (e ∘ label) coefficient (right i))
      (fun i => Pi.basisFun ℂ β (e (control i))) := by
    funext i
    rcases i with i | i
    · exact (map_sub E _ _).trans (congrArg₂ (· - ·)
        (formalDeparture_extend e he label coefficient (left i))
        (formalDeparture_extend e he label coefficient (right i)))
    · exact extendByZero_basis e he (control i)
  constructor
  · intro h
    rw [← hfamily]
    exact h.map' E (LinearMap.ker_eq_bot.mpr (extendByZero_injective e he))
  · intro h
    rw [← hfamily] at h
    exact LinearIndependent.of_comp E h

end MBoundsCoordinateEmbedding

section MBoundsObservedColumnRank

open scoped Classical

lemma resampledTupleColumnPattern_label_map {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → G) (j : Fin J) :
    Subtype.val ∘ (resampledTupleColumnPattern w hR forward padding j).label =
      (tupleColumnPattern w hR forward padding j).label := rfl

lemma resampledTupleColumnPattern_coefficient {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → G) (j : Fin J) (h : G) :
    (resampledTupleColumnPattern w hR forward padding j).coefficient h =
      (tupleColumnPattern w hR forward padding j).coefficient h := rfl

theorem tuple_column_observed_rank_iff {J R : ℕ} {P : Fin J → Finset G}
    {ρ : Type*} (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → G) (j : Fin J) (h : G)
    (left right : ρ → ℕ) (control : ρ → patternClasses (w j)) :
    LinearIndependent ℂ (Sum.elim
      (fun i => formalDeparture (resampledTupleColumnPattern w hR forward padding j).label
          (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℂ)) (left i) -
        formalDeparture (resampledTupleColumnPattern w hR forward padding j).label
          (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℂ)) (right i))
      (fun i => Pi.basisFun ℂ (patternClasses (w j)) (control i))) ↔
    LinearIndependent ℂ (Sum.elim
      (fun i => formalDeparture (tupleColumnPattern w hR forward padding j).label
          (fun t => ((tupleColumnPattern w hR forward padding j).coefficient h t : ℂ)) (left i) -
        formalDeparture (tupleColumnPattern w hR forward padding j).label
          (fun t => ((tupleColumnPattern w hR forward padding j).coefficient h t : ℂ)) (right i))
      (fun i => Pi.basisFun ℂ (P j) (control i).val)) := by
  have he := selected_rank_rename_iff
    (Subtype.val : patternClasses (w j) → P j) Subtype.val_injective
    (resampledTupleColumnPattern w hR forward padding j).label
    (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℂ))
    left right control
  simpa only [resampledTupleColumnPattern_label_map,
    resampledTupleColumnPattern_coefficient] using he

end MBoundsObservedColumnRank
