import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.RetainedDefs

/-!
Adapted from OpenAI math Family 007, commit 231fff3d, Apache License 2.0,
via DyadicChowlaOai007H1BaseBridge.  Two bounded weights replace Liouville.
-/

namespace DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
open Finset Filter
open scoped Classical


noncomputable def complexTest (F : ℕ → ℝ) (n : ℕ) : ℂ := F n
noncomputable def realTest (F : ℕ → ℝ) (n : ℤ) : ℂ := complexTest F n.toNat

lemma star_realTest (F : ℕ → ℝ) (n : ℤ) : star (realTest F n) = realTest F n := by
  simp [realTest, complexTest]

lemma directedEdge_real_test (F : ℕ → ℝ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d q : ℕ) (n m : ℤ)
    (hg : ∀ z, g z ≠ 0) :
    star ((g n : ℂ) * (realTest F) n) *
        (directedIntegerEdge Q u eligible g center L K extra h d q n m : ℂ) *
        ((g m : ℂ) * (realTest F) m) =
      if q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧ eligible q ∧ (q : ℤ) ∣ n ∧
        integerEdgeKeep Q u eligible g L K extra n ∧
        integerEdgeKeep Q u eligible g L K extra m then
          (L * u q * center n : ℝ) * (realTest F) n * (realTest F) m else 0 := by
  unfold directedIntegerEdge
  split_ifs with he
  · simp only [star_mul, Complex.star_def, Complex.conj_ofReal, star_realTest,
      Complex.ofReal_div, Complex.ofReal_mul]
    have hn : (g n : ℂ) ≠ 0 := by exact_mod_cast hg n
    have hm : (g m : ℂ) ≠ 0 := by exact_mod_cast hg m
    field_simp
  · simp

noncomputable def retainedRealScalar (F : ℕ → ℝ) (g : ℤ → ℝ) (keep : ℤ → Prop) (n : ℤ) : ℂ :=
  if keep n then (g n : ℂ) * (realTest F) n else 0

lemma retainedRealScalar_star (F : ℕ → ℝ) (g : ℤ → ℝ) (keep : ℤ → Prop) (n : ℤ) :
    star (retainedRealScalar F g keep n) = retainedRealScalar F g keep n := by
  unfold retainedRealScalar
  split_ifs <;> simp [star_mul, star_realTest, mul_comm]

theorem retainedPairEdge_test (F : ℕ → ℝ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra keep : ℤ → Prop)
    (h d q : ℕ) (n m : ℤ) (hg : ∀ z, g z ≠ 0) :
    star (retainedRealScalar F g keep n) *
        (directedIntegerEdge Q u eligible g center L K extra h d q n m : ℂ) *
        retainedRealScalar F g keep m =
      (L : ℂ) * retainedPairEdge (complexTest F) (complexTest F) Q u eligible g center L K extra keep h d q n m := by
  by_cases hn : keep n
  · by_cases hm : keep m
    · simp only [retainedRealScalar, ite_eq_left hn, ite_eq_left hm]
      rw [directedEdge_real_test F Q u eligible g center L K extra h d q n m hg]
      simp only [retainedPairEdge, hn, hm, true_and, realTest]
      split_ifs <;> simp only [Complex.ofReal_mul, mul_zero]
      ring
    · simp [retainedRealScalar, retainedPairEdge, hm]
  · simp [retainedRealScalar, retainedPairEdge, hn]

theorem maskedReal_quadratic (F : ℕ → ℝ) {V : Type*} [Fintype V] [DecidableEq V]
    (site : V → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra keep : ℤ → Prop) (h d : ℕ)
    (gate : V → V → Prop) (hgate : ∀ i j, gate i j ↔ gate j i)
    (hg : ∀ z, g z ≠ 0) :
    let v := WithLp.toLp 2 (fun i => retainedRealScalar F g keep (site i))
    inner ℂ v (matrixOperator
      (maskedIntegerEdgeMatrix site Q u eligible g center L K extra h d gate) v) =
      (2 * (L : ℂ)) * ∑ i, ∑ j, if gate i j then
        ∑ q ∈ Q, retainedPairEdge (complexTest F) (complexTest F) Q u eligible g center L K extra keep h d q (site i) (site j)
      else 0 := by
  dsimp only
  let v : EuclideanSpace ℂ V := WithLp.toLp 2 (fun i => retainedRealScalar F g keep (site i))
  have hv (i : V) : star (v i) = v i := retainedRealScalar_star F g keep (site i)
  have hterm (i j : V) :
      ((if gate i j then ∑ q ∈ Q,
        directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j)
        else 0) : ℝ) * v i * v j =
        (L : ℂ) * (if gate i j then ∑ q ∈ Q,
          retainedPairEdge (complexTest F) (complexTest F) Q u eligible g center L K extra keep h d q (site i) (site j)
          else 0) := by
    by_cases hij : gate i j
    · simp only [ite_eq_left hij, Complex.ofReal_sum, sum_mul, mul_sum]
      apply sum_congr rfl
      intro q _
      have ht := retainedPairEdge_test F Q u eligible g center L K extra keep h d q
        (site i) (site j) hg
      rw [retainedRealScalar_star] at ht
      calc
        _ = retainedRealScalar F g keep (site i) *
            (directedIntegerEdge Q u eligible g center L K extra h d q (site i) (site j) : ℂ) *
            retainedRealScalar F g keep (site j) := by dsimp [v]; ring
        _ = _ := ht
    · simp [hij]
  rw [maskedIntegerEdgeMatrix_quadratic site Q u eligible g center L K extra h d gate hgate v hv]
  simp_rw [hterm]
  simp only [← mul_sum, mul_assoc]

theorem prime_graph_real_quadratic (F : ℕ → ℝ) {J : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (keep : ℤ → Prop) (h : ℕ)
    (gate : ℕ → V → V → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i)
    (hg : ∀ z, g z ≠ 0) :
    let v := WithLp.toLp 2 (fun i => retainedRealScalar F g keep (site i))
    inner ℂ v ((∑ d, primeFamilyGraphOperator (fun j (p : P j) => p.val)
      (fun _ _ => 0) site Q u eligible g L K extra h gate d) v) =
      (2 * (L : ℂ)) * ∑ d : (j : Fin J) → P j, ∑ i, ∑ j,
        if gate (∏ k, (d k).val) i j then ∑ q ∈ Q,
          retainedPairEdge (complexTest F) (complexTest F) Q u (eligible (∏ k, (d k).val)) g
            (centeredTuple (∏ k, (d k).val).primeFactors) L K
            (extra (∏ k, (d k).val)) keep h (∏ k, (d k).val) q (site i) (site j)
        else 0 := by
  dsimp only
  let v : EuclideanSpace ℂ V := WithLp.toLp 2 (fun i => retainedRealScalar F g keep (site i))
  have hd (d : (j : Fin J) → P j) :
      inner ℂ v (primeFamilyGraphOperator (fun j (p : P j) => p.val)
        (fun _ _ => 0) site Q u eligible g L K extra h gate d v) =
        (2 * (L : ℂ)) * ∑ i, ∑ j,
          if gate (∏ k, (d k).val) i j then ∑ q ∈ Q,
            retainedPairEdge (complexTest F) (complexTest F) Q u (eligible (∏ k, (d k).val)) g
              (centeredTuple (∏ k, (d k).val).primeFactors) L K
              (extra (∏ k, (d k).val)) keep h (∏ k, (d k).val) q (site i) (site j)
          else 0 := by
    have hc : familyCenter (fun j (p : P j) => p.val) (fun _ _ => 0) d =
        centeredTuple (∏ j, (d j).val).primeFactors := by
      funext n
      exact familyCenter_zero_eq_centeredTuple _ (fun j p => hprime j _ p.property)
        d (selectedPrimeValues_injective d hdisjoint) n
    unfold primeFamilyGraphOperator
    rw [hc]
    exact maskedReal_quadratic F site Q u _ g _ L K _ keep h _ _ (hgate _) hg
  change inner ℂ v ((∑ d, primeFamilyGraphOperator (fun j (p : P j) => p.val)
    (fun _ _ => 0) site Q u eligible g L K extra h gate d) v) = _
  have hsum : ∀ s : Finset ((j : Fin J) → P j),
      (∑ d ∈ s, primeFamilyGraphOperator (fun j (p : P j) => p.val)
        (fun _ _ => 0) site Q u eligible g L K extra h gate d) v =
      ∑ d ∈ s, primeFamilyGraphOperator (fun j (p : P j) => p.val)
        (fun _ _ => 0) site Q u eligible g L K extra h gate d v := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih => simp
  rw [hsum univ, inner_sum]
  simp_rw [hd]
  rw [mul_sum]

lemma projectedRealVector_eq (F : ℕ → ℝ) {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finset ℕ) (L : ℝ) (site : V → ℤ) (keep : ℤ → Prop) :
    coordinateProjection (fun i => keep (site i))
        (paddingTestVector Q L site (realTest F)) =
      WithLp.toLp 2 (fun i => retainedRealScalar F (actualPaddingVertex Q)
        (fun n => keep n ∧ actualPaddingDegreeCut Q L n) (site i)) := by
  ext i
  by_cases hp : keep (site i) <;> by_cases hq : actualPaddingDegreeCut Q L (site i) <;>
    simp [coordinateProjection_apply, paddingTestVector, retainedRealScalar, hp, hq]

theorem projected_prime_real_quadratic (F : ℕ → ℝ) {J : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → V → V → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i) :
    let B := primeFamilyGraphOperator (fun j (p : P j) => p.val) (fun _ _ => 0)
      site Q u eligible (actualPaddingVertex Qp) L K extra h gate
    let keep := fun n => (actualPaddingDegree (univ.biUnion P) n : ℝ) ≤ 6 * W * J
    let proj := coordinateProjection (fun i => keep (site i))
    let v := paddingTestVector Qp L site (realTest F)
    inner ℂ v ((proj * (∑ d, B d) * proj) v) =
      (2 * (L : ℂ)) * ∑ d : (j : Fin J) → P j, ∑ i, ∑ j,
        if gate (∏ k, (d k).val) i j then ∑ q ∈ Q,
          retainedPairEdge (complexTest F) (complexTest F) Q u (eligible (∏ k, (d k).val)) (actualPaddingVertex Qp)
            (centeredTuple (∏ k, (d k).val).primeFactors) L K (extra (∏ k, (d k).val))
            (fun n => keep n ∧ actualPaddingDegreeCut Qp L n)
            h (∏ k, (d k).val) q (site i) (site j)
        else 0 := by
  dsimp only
  let keep := fun n => (actualPaddingDegree (univ.biUnion P) n : ℝ) ≤ 6 * W * J
  let proj := coordinateProjection (fun i => keep (site i))
  let v := paddingTestVector Qp L site (realTest F)
  let B := primeFamilyGraphOperator (fun j (p : P j) => p.val) (fun _ _ => 0)
    site Q u eligible (actualPaddingVertex Qp) L K extra h gate
  have hq := prime_graph_real_quadratic F P hprime hdisjoint site Q u eligible
    (actualPaddingVertex Qp) L K extra (fun n => keep n ∧ actualPaddingDegreeCut Qp L n)
    h gate hgate (actualPaddingVertex_ne_zero Qp)
  dsimp only at hq
  rw [← projectedRealVector_eq F Qp L site keep] at hq
  have he := (coordinateProjection_selfAdjoint (fun i => keep (site i))).isSymmetric
    v ((∑ d, B d) (proj v))
  exact he.symm.trans hq

theorem realBlock_identity (F : ℕ → ℝ) {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (M : ℕ) (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (keep : ℤ → Prop) (c : ℤ) :
    let v := paddingTestVector Qp L (fun i : Fin M => (i.val : ℤ) + c) (realTest F)
    inner ℂ v (primeBlockCompression P M Q u eligible (actualPaddingVertex Qp)
      L K W extra h (fun _ _ _ => True) keep c v) =
      (2 * (L : ℂ)) * ∑ e : ((j : Fin J) → P j) × Q, ∑ i : Fin M, ∑ j : Fin M,
        retainedPrimeEdge (complexTest F) (complexTest F) P Q Qp u eligible L K W extra h keep e
          ((i.val : ℤ) + c) ((j.val : ℤ) + c) := by
  dsimp only
  have hg : ∀ _d : ℕ, ∀ i j : Fin M,
      (True ∧
        keep ((i.val : ℤ) + c) ∧ keep ((j.val : ℤ) + c)) ↔
      (True ∧
        keep ((j.val : ℤ) + c) ∧ keep ((i.val : ℤ) + c)) := by
    intro d i j
    tauto
  have hi := projected_prime_real_quadratic F P hprime hdisjoint
    (fun i : Fin M => (i.val : ℤ) + c) Q Qp u eligible L K W extra h
    (fun _ i j => True ∧
      keep ((i.val : ℤ) + c) ∧ keep ((j.val : ℤ) + c)) hg
  dsimp only at hi
  rw [primeBlockCompression]
  rw [hi]
  congr 1
  have hs := sum_gated_edges (D := (j : Fin J) → P j) (V := Fin M) Q
    (fun _ i j => True ∧
      keep ((i.val : ℤ) + c) ∧ keep ((j.val : ℤ) + c))
    (fun d q i j => retainedPairEdge (complexTest F) (complexTest F) Q u (eligible (∏ k, (d k).val))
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
  simp only [true_and]

noncomputable def ambientRealBlockForm (F : ℕ → ℝ) {J : ℕ} (P : Fin J → Finset ℕ)
    (M : ℕ) (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (keep : ℤ → Prop) (t : ℕ) : ℂ :=
  let c : ℤ := (t + 2 : ℕ)
  let v := paddingTestVector Qp L (fun i : Fin M => (i.val : ℤ) + c) (realTest F)
  inner ℂ v (primeBlockCompression P M Q u eligible (actualPaddingVertex Qp)
    L K W extra h (fun _ _ _ => True) keep c v)

end DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
