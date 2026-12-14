import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Edges
import Conjectures.Goldbach.Ogp05DiskAll.Step
import Conjectures.Goldbach.Ogp00ElliottAll.Trace16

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

section MBoundsIntegerShiftWords

open Finset
open scoped Classical

noncomputable def signedIntegerWeight (Q : Finset G) (u : G → ℝ)
    (eligible : G → Prop) (g center : G → ℝ) (L K : ℝ)
    (extra : G → Prop) (h : G) (a : SignedStep) (n : G) : ℝ :=
  if a.forward then
    directedIntegerEdge Q u eligible g center L K extra h a.tuple a.padding n
      (n + a.displacement h)
  else
    directedIntegerEdge Q u eligible g center L K extra h a.tuple a.padding
      (n + a.displacement h) n

lemma forward_edge_as_shift (Q : Finset G) (u : G → ℝ)
    (eligible : G → Prop) (g center : G → ℝ) (L K : ℝ)
    (extra : G → Prop) (h d q : G) (n m : G) :
    directedIntegerEdge Q u eligible g center L K extra h d q n m =
      if m = n + (SignedStep.mk true d q).displacement h then
        signedIntegerWeight Q u eligible g center L K extra h ⟨true, d, q⟩ n else 0 := by
  classical
  have hd : (SignedStep.mk true d q).displacement h = (h * q * d : G) := by
    simp [SignedStep.displacement]
  rw [hd]
  by_cases he : m = n + (h * q * d : G)
  · subst m
    simp only [signedIntegerWeight, ↓reduceIte, hd]
  · have hf : ¬(q ∈ Q ∧ m = n + (h * q * d : G) ∧ eligible q ∧ (q : G) ∣ n ∧
        integerEdgeKeep Q u eligible g L K extra n ∧
        integerEdgeKeep Q u eligible g L K extra m) := fun hh => he hh.2.1
    rw [directedIntegerEdge, ite_eq_right hf, ite_eq_right he]

lemma backward_edge_as_shift (Q : Finset G) (u : G → ℝ)
    (eligible : G → Prop) (g center : G → ℝ) (L K : ℝ)
    (extra : G → Prop) (h d q : G) (n m : G) :
    directedIntegerEdge Q u eligible g center L K extra h d q m n =
      if m = n + (SignedStep.mk false d q).displacement h then
        signedIntegerWeight Q u eligible g center L K extra h ⟨false, d, q⟩ n else 0 := by
  classical
  have hd : (SignedStep.mk false d q).displacement h = -(h * q * d : G) := by
    simp [SignedStep.displacement]
  rw [hd]
  by_cases he : m = n + -(h * q * d : G)
  · subst m
    simp only [signedIntegerWeight, Bool.false_eq_true, ↓reduceIte, hd]
  · have hn : n ≠ m + (h * q * d : G) := by
      intro ht
      apply he
      rw [ht]
      abel
    have hf : ¬(q ∈ Q ∧ n = m + (h * q * d : G) ∧ eligible q ∧ (q : G) ∣ m ∧
        integerEdgeKeep Q u eligible g L K extra m ∧
        integerEdgeKeep Q u eligible g L K extra n) := fun hh => hn hh.2.1
    rw [directedIntegerEdge, ite_eq_right hf, ite_eq_right he]

lemma signedIntegerWeight_nonzero (Q : Finset G) (u : G → ℝ)
    (eligible : G → Prop) (g center : G → ℝ) (L K : ℝ)
    (extra : G → Prop) (h : G) (a : SignedStep) (n : G)
    (ha : signedIntegerWeight Q u eligible g center L K extra h a n ≠ 0) :
    a.padding ∈ Q ∧ eligible a.padding ∧ (a.padding : G) ∣ n ∧
      integerEdgeKeep Q u eligible g L K extra n ∧
      integerEdgeKeep Q u eligible g L K extra (n + a.displacement h) := by
  classical
  rcases a with ⟨b, d, q⟩
  cases b
  · simp only [signedIntegerWeight, Bool.false_eq_true, ↓reduceIte] at ha
    unfold directedIntegerEdge at ha
    split_ifs at ha with he
    · refine ⟨he.1, he.2.2.1, ?_, he.2.2.2.2.2, he.2.2.2.2.1⟩
      exact (padding_dvd_along_edge h q d _ _ he.2.1).mpr he.2.2.2.1
    · contradiction
  · simp only [signedIntegerWeight, ↓reduceIte] at ha
    unfold directedIntegerEdge at ha
    split_ifs at ha with he
    · exact ⟨he.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2⟩
    · contradiction

lemma integerEdgeMatrix_signed_shifts {V : Type*} [Fintype V]
    (site : V → G) (Q : Finset G) (u : G → ℝ)
    (eligible : G → Prop) (g center : G → ℝ) (L K : ℝ)
    (extra : G → Prop) (h d : G) (i j : V) :
    integerEdgeMatrix site Q u eligible g center L K extra h d i j =
      ∑ q : Q, ∑ b : Bool,
        if site j = site i + (SignedStep.mk b d q).displacement h then
          signedIntegerWeight Q u eligible g center L K extra h ⟨b, d, q⟩ (site i)
        else 0 := by
  classical
  rw [integerEdgeMatrix, ← sum_coe_sort Q]
  apply sum_congr rfl
  intro q _
  rw [Fintype.sum_bool, forward_edge_as_shift, backward_edge_as_shift]

variable {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]

def integerShiftNext (Q : Finset G) (tuple : D → G) (h : G)
    (e : D × (Q × Bool)) (x : D × G) : D × G :=
  (e.1, x.2 + (SignedStep.mk e.2.2 (tuple e.1) e.2.1).displacement h)

noncomputable def integerShiftWeight (Q : Finset G) (tuple : D → G)
    (u : G → ℝ) (eligible : D → G → Prop) (g : G → ℝ) (center : D → G → ℝ)
    (L K : ℝ) (extra : D → G → Prop) (h : G) (gate : D → G → G → Prop)
    (e : D × (Q × Bool)) (x : D × G) : ℝ := by
  classical
  exact if x.1 ≠ e.1 ∧ gate e.1 x.2 (integerShiftNext Q tuple h e x).2 then
    signedIntegerWeight Q u (eligible e.1) g (center e.1) L K (extra e.1) h
      ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 else 0

omit [DecidableEq V] in

theorem block_integer_matrix_eq_shift
    (site : V → G) (Q : Finset G) (tuple : D → G)
    (u : G → ℝ) (eligible : D → G → Prop) (g : G → ℝ) (center : D → G → ℝ)
    (L K : ℝ) (extra : D → G → Prop) (h : G) (gate : D → G → G → Prop) :
    blockNonbacktrackingMatrix (fun d i j =>
      if gate d (site i) (site j) then
        integerEdgeMatrix site Q u (eligible d) g (center d) L K (extra d) h (tuple d) i j
      else 0) =
    shiftMatrix (fun x : D × V => (x.1, site x.2)) (integerShiftNext Q tuple h)
      (integerShiftWeight Q tuple u eligible g center L K extra h gate) := by
  classical
  ext x y
  change (if x.1 ≠ y.1 then
    (if gate y.1 (site x.2) (site y.2) then
      integerEdgeMatrix site Q u (eligible y.1) g (center y.1) L K (extra y.1) h
        (tuple y.1) x.2 y.2 else 0) else 0) =
    shiftMatrix (fun x : D × V => (x.1, site x.2)) (integerShiftNext Q tuple h)
      (integerShiftWeight Q tuple u eligible g center L K extra h gate) x y
  rw [shiftMatrix, Fintype.sum_prod_type]
  rw [sum_eq_single y.1]
  · rw [Fintype.sum_prod_type]
    have ht (q : Q) (b : Bool) :
        (if integerShiftNext Q tuple h (y.1, q, b) (x.1, site x.2) = (y.1, site y.2)
          then integerShiftWeight Q tuple u eligible g center L K extra h gate
            (y.1, q, b) (x.1, site x.2) else 0) =
        if x.1 ≠ y.1 ∧ gate y.1 (site x.2) (site y.2) then
          if site y.2 = site x.2 + (SignedStep.mk b (tuple y.1) q).displacement h then
            signedIntegerWeight Q u (eligible y.1) g (center y.1) L K (extra y.1) h
              ⟨b, tuple y.1, q⟩ (site x.2) else 0
        else 0 := by
      by_cases he : site y.2 = site x.2 + (SignedStep.mk b (tuple y.1) q).displacement h
      · simp only [integerShiftNext, ← he, ↓reduceIte]
        simp [integerShiftWeight, integerShiftNext, ← he]
      · simp [integerShiftNext, Ne.symm he, he]
    trans ∑ q : Q, ∑ b : Bool,
      if x.1 ≠ y.1 ∧ gate y.1 (site x.2) (site y.2) then
        if site y.2 = site x.2 + (SignedStep.mk b (tuple y.1) q).displacement h then
          signedIntegerWeight Q u (eligible y.1) g (center y.1) L K (extra y.1) h
            ⟨b, tuple y.1, q⟩ (site x.2) else 0
      else 0
    · by_cases hc : x.1 ≠ y.1 ∧ gate y.1 (site x.2) (site y.2)
      · rw [ite_eq_left hc.1, ite_eq_left hc.2]
        simp only [ite_eq_left hc]
        exact integerEdgeMatrix_signed_shifts site Q u (eligible y.1) g (center y.1)
          L K (extra y.1) h (tuple y.1) x.2 y.2
      · simp only [hc, ↓reduceIte, sum_const_zero]
        by_cases hd : x.1 ≠ y.1
        · have hg : ¬gate y.1 (site x.2) (site y.2) := fun hg => hc ⟨hd, hg⟩
          simp [hd, hg]
        · simp [hd]
    · apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro b _
      convert (ht q b).symm using 1
      split_ifs <;> rfl
  · intro d _ hd
    apply sum_eq_zero
    intro e _
    have hn : integerShiftNext Q tuple h (d, e) (x.1, site x.2) ≠ (y.1, site y.2) := by
      intro he
      exact hd (congrArg Prod.fst he)
    simp only [hn, ↓reduceIte]
  · simp

end MBoundsIntegerShiftWords

section MBoundsIntegerShiftGeometry

open scoped Classical

variable {D V : Type*}

def integerStepWord (Q : Finset G) (tuple : D → G) {k : ℕ}
    (w : Fin k → D × (Q × Bool)) : List SignedStep :=
  (List.ofFn w).map (fun e => ⟨e.2.2, tuple e.1, e.2.1⟩)

lemma integerShiftEnd_site (Q : Finset G) (tuple : D → G) (h : G) {k : ℕ}
    (x : D × G) (w : Fin k → D × (Q × Bool)) :
    (shiftWordEnd (integerShiftNext Q tuple h) x w).2 =
      x.2 + wordDisplacement h (integerStepWord Q tuple w) := by
  induction k generalizing x with
  | zero => simp [shiftWordEnd, integerStepWord]
  | succ k ih =>
      rw [shiftWordEnd, ih]
      simp only [integerStepWord, List.ofFn_succ, List.map_cons, wordDisplacement_cons,
        integerShiftNext, Fin.tail_def]
      ring

lemma integer_closed_word_displacement (Q : Finset G) (tuple : D → G) (h : G) {k : ℕ}
    (x : D × G) (u v : Fin k → D × (Q × Bool))
    (he : shiftWordEnd (integerShiftNext Q tuple h) x u =
      shiftWordEnd (integerShiftNext Q tuple h) x v) :
    wordDisplacement h (integerStepWord Q tuple u ++ reverseWord (integerStepWord Q tuple v)) = 0 := by
  have hs := congrArg Prod.snd he
  rw [integerShiftEnd_site, integerShiftEnd_site] at hs
  rw [wordDisplacement_append, wordDisplacement_reverseWord]
  linear_combination hs

lemma signedIntegerWeight_flip (Q : Finset G) (u : G → ℝ)
    (eligible : G → Prop) (g center : G → ℝ) (L K : ℝ)
    (extra : G → Prop) (h : G) (a : SignedStep) (n : G) :
    signedIntegerWeight Q u eligible g center L K extra h a.flip (n + a.displacement h) =
      signedIntegerWeight Q u eligible g center L K extra h a n := by
  rcases a with ⟨b, d, q⟩
  cases b <;> simp [signedIntegerWeight, SignedStep.flip, SignedStep.displacement]

lemma signedIntegerWeight_departure (Q : Finset G) (u : G → ℝ)
    (eligible : G → Prop) (g center : G → ℝ) (L K : ℝ)
    (extra : G → Prop) (h : G) (a : SignedStep) (n : G)
    (hperiod : ∀ q ∈ Q, ∀ z, center (z + (h * q * a.tuple : G)) = center z) :
    signedIntegerWeight Q u eligible g center L K extra h a n =
      if a.padding ∈ Q ∧ eligible a.padding ∧ (a.padding : G) ∣ n ∧
        integerEdgeKeep Q u eligible g L K extra n ∧
        integerEdgeKeep Q u eligible g L K extra (n + a.displacement h) then
        L * u a.padding * center n / (g n * g (n + a.displacement h)) else 0 := by
  classical
  rcases a with ⟨b, d, q⟩
  by_cases hq : q ∈ Q
  · cases b
    · have hd : (SignedStep.mk false d q).displacement h = -(h * q * d : G) := by
        simp [SignedStep.displacement]
      have hn : n + -(h * q * d : G) + (h * q * d : G) = n := by ring
      have hc : center (n + -(h * q * d : G)) = center n := by
        have hh := hperiod q hq (n + -(h * q * d : G))
        rw [hn] at hh
        exact hh.symm
      have hqd : (q : G) ∣ n + -(h * q * d : G) ↔ (q : G) ∣ n := by
        apply dvd_add_left
        apply dvd_neg.mpr
        exact_mod_cast dvd_mul_of_dvd_left (dvd_mul_left q h) d
      simp only [signedIntegerWeight, Bool.false_eq_true, ↓reduceIte, hd, directedIntegerEdge,
        hq, hn, true_and, hqd, hc]
      rw [mul_comm (g (n + -(h * q * d : G))) (g n)]
      congr 1
      apply propext
      tauto
    · have hd : (SignedStep.mk true d q).displacement h = (h * q * d : G) := by
        simp [SignedStep.displacement]
      simp [signedIntegerWeight, directedIntegerEdge, hd]
  · cases b <;> simp [signedIntegerWeight, directedIntegerEdge, hq]

variable [DecidableEq D]

lemma integerShiftWeight_nonzero (Q : Finset G) (tuple : D → G)
    (u : G → ℝ) (eligible : D → G → Prop) (g : G → ℝ) (center : D → G → ℝ)
    (L K : ℝ) (extra : D → G → Prop) (h : G) (gate : D → G → G → Prop)
    (e : D × (Q × Bool)) (x : D × G)
    (he : integerShiftWeight Q tuple u eligible g center L K extra h gate e x ≠ 0) :
    x.1 ≠ e.1 ∧ signedIntegerWeight Q u (eligible e.1) g (center e.1) L K (extra e.1) h
      ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 ≠ 0 := by
  unfold integerShiftWeight at he
  split_ifs at he with hc
  · exact ⟨hc.1, he⟩
  · contradiction

variable [Fintype V]

theorem integerShiftWord_chain (embed : V → D × G) (Q : Finset G) (tuple : D → G)
    (u : G → ℝ) (eligible : D → G → Prop) (g : G → ℝ) (center : D → G → ℝ)
    (L K : ℝ) (extra : D → G → Prop) (h : G) (gate : D → G → G → Prop)
    {k : ℕ} (x : D × G) (w : Fin k → D × (Q × Bool))
    (hw : shiftWordWeight embed (integerShiftNext Q tuple h)
      (integerShiftWeight Q tuple u eligible g center L K extra h gate) x w ≠ 0) :
    (x.1 :: (List.ofFn w).map Prod.fst).IsChain (fun a b => a ≠ b) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      have hp := mul_ne_zero_iff.mp hw
      have he := (retainedShiftWeight_nonzero _ _ _ _ _ hp.1).2
      have hc := (integerShiftWeight_nonzero Q tuple u eligible g center L K extra h gate
        (w 0) x he).1
      have ht := ih (integerShiftNext Q tuple h (w 0) x) (Fin.tail w) hp.2
      simp only [List.ofFn_succ, List.map_cons]
      exact ht.cons_cons hc

variable [Fintype D] [DecidableEq V]

omit [DecidableEq D] [Fintype V] [Fintype D] [DecidableEq V] in
lemma integerStateEmbedding_injective (site : V → G) (hinj : Function.Injective site) :
    Function.Injective (fun x : D × V => (x.1, site x.2)) := by
  intro x y he
  exact Prod.ext (congrArg (fun z : D × G => z.1) he)
    (hinj (congrArg (fun z : D × G => z.2) he))

theorem integer_matrix_moment_forced_words
    (site : V → G) (hinj : Function.Injective site) (Q : Finset G) (tuple : D → G)
    (u : G → ℝ) (eligible : D → G → Prop) (g : G → ℝ) (center : D → G → ℝ)
    (L K : ℝ) (extra : D → G → Prop) (h : G) (gate : D → G → G → Prop) (k : ℕ) :
    matrixFrobeniusSq (blockNonbacktrackingMatrix (fun d i j =>
      if gate d (site i) (site j) then
        integerEdgeMatrix site Q u (eligible d) g (center d) L K (extra d) h (tuple d) i j
      else 0) ^ k) =
      ∑ x : D × V, ∑ a : Fin k → D × (Q × Bool), ∑ b : Fin k → D × (Q × Bool),
        if shiftWordEnd (integerShiftNext Q tuple h) (x.1, site x.2) a =
          shiftWordEnd (integerShiftNext Q tuple h) (x.1, site x.2) b then
          shiftWordWeight (fun x : D × V => (x.1, site x.2)) (integerShiftNext Q tuple h)
            (integerShiftWeight Q tuple u eligible g center L K extra h gate) (x.1, site x.2) a *
          shiftWordWeight (fun x : D × V => (x.1, site x.2)) (integerShiftNext Q tuple h)
            (integerShiftWeight Q tuple u eligible g center L K extra h gate) (x.1, site x.2) b
        else 0 := by
  classical
  rw [block_integer_matrix_eq_shift]
  refine (shiftMatrix_moment_forced_words (fun x : D × V => (x.1, site x.2))
    (integerStateEmbedding_injective (D := D) site hinj) (integerShiftNext Q tuple h)
    (integerShiftWeight Q tuple u eligible g center L K extra h gate) k).trans ?_
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> rfl

end MBoundsIntegerShiftGeometry

section MBoundsIntegerClosedCatalog

variable {D : Type*}

theorem integerStepWord_injective (Q : Finset G) (tuple : D → G)
    (hinj : Function.Injective tuple) (k : ℕ) :
    Function.Injective (integerStepWord (D := D) Q tuple (k := k)) := by
  intro a b hab
  have hs : (fun i => SignedStep.mk (a i).2.2 (tuple (a i).1) (a i).2.1.val) =
      (fun i => SignedStep.mk (b i).2.2 (tuple (b i).1) (b i).2.1.val) := by
    apply List.ofFn_injective
    simpa only [integerStepWord, List.map_ofFn, Function.comp_def] using hab
  funext i
  apply Prod.ext
  · exact hinj (congrArg SignedStep.tuple (congrFun hs i))
  · apply Prod.ext
    · exact Subtype.ext (congrArg SignedStep.padding (congrFun hs i))
    · exact congrArg SignedStep.forward (congrFun hs i)

def integerClosedWordCode (Q : Finset G) (tuple : D → G) {k : ℕ}
    (a : (Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool))) : List SignedStep :=
  integerStepWord Q tuple a.1 ++ reverseWord (integerStepWord Q tuple a.2)

theorem integerClosedWordCode_injective (Q : Finset G) (tuple : D → G)
    (hinj : Function.Injective tuple) (k : ℕ) :
    Function.Injective (integerClosedWordCode (D := D) Q tuple (k := k)) := by
  intro a b hab
  have hlen (w : Fin k → D × (Q × Bool)) : (integerStepWord Q tuple w).length = k := by
    simp only [integerStepWord, List.length_map, List.length_ofFn]
  have htake (w : Fin k → D × (Q × Bool)) : (integerStepWord Q tuple w).take k =
      integerStepWord Q tuple w := by
    simpa only [hlen] using (List.take_length (l := integerStepWord Q tuple w))
  have hdrop (w : Fin k → D × (Q × Bool)) : (integerStepWord Q tuple w).drop k = [] := by
    simpa only [hlen] using (List.drop_length (l := integerStepWord Q tuple w))
  apply Prod.ext
  · apply integerStepWord_injective Q tuple hinj k
    have he := congrArg (List.take k) hab
    simpa only [integerClosedWordCode, List.take_append, hlen, Nat.sub_self,
      List.take_zero, List.append_nil, htake] using he
  · apply integerStepWord_injective Q tuple hinj k
    have he := congrArg (List.drop k) hab
    have hr : reverseWord (integerStepWord Q tuple a.2) =
        reverseWord (integerStepWord Q tuple b.2) := by
      simpa only [integerClosedWordCode, List.drop_append, hlen, Nat.sub_self,
        List.drop_zero, hdrop, List.nil_append] using he
    simpa only [reverseWord_reverseWord] using congrArg reverseWord hr

end MBoundsIntegerClosedCatalog
