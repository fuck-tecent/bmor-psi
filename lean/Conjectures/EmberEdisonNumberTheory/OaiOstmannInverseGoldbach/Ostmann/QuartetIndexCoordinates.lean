import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetTreeData
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SamePairFiber

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetProductFibers.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

abbrev quartetBlockTupleEquiv (A : Type*) : (n : ℕ) →
    TreeLeafTuple A (n + 2) ≃ TreeLeafTuple (TreeLeafTuple A 2) n
  | 0 => Equiv.refl _
  | n + 1 => Equiv.prodCongr (quartetBlockTupleEquiv A n) (quartetBlockTupleEquiv A n)

theorem quartetBlockTupleEquiv_succ (A : Type*) (n : ℕ)
    (m : TreeLeafTuple A (n + 1 + 2)) :
    quartetBlockTupleEquiv A (n + 1) m =
      (quartetBlockTupleEquiv A n m.1, quartetBlockTupleEquiv A n m.2) := rfl

def quartetBlockEquiv (A : Type*) (n : ℕ) :
    TreeLeafTuple A (n + 2) ≃ (TreeLeafIndex n → TreeLeafTuple A 2) :=
  (quartetBlockTupleEquiv A n).trans (treeLeafTupleEquiv (TreeLeafTuple A 2) n)

def quartetProducts {U : Type*} [CommGroup U] (n : ℕ)
    (m : TreeLeafTuple U (n + 2)) : TreeLeafIndex n → U :=
  fun i => treeLeafProduct 2 (quartetBlockEquiv U n m i)

abbrev QuartetProductFiber (U : Type*) [CommGroup U] (n : ℕ) (P : TreeLeafIndex n → U) :=
  {m : TreeLeafTuple U (n + 2) // quartetProducts n m = P}

noncomputable instance quartetProductFiberFintype (U : Type*) [CommGroup U] [Fintype U]
    (n : ℕ) (P : TreeLeafIndex n → U) : Fintype (QuartetProductFiber U n P) := by
  classical
  unfold QuartetProductFiber
  infer_instance


def quartetProductFiberEquiv {U : Type*} [CommGroup U] (n : ℕ) (P : TreeLeafIndex n → U) :
    QuartetProductFiber U n P ≃ ((i : TreeLeafIndex n) → TreeLeafFiber U 2 (P i)) where
  toFun m i := ⟨quartetBlockEquiv U n m.1 i, congrFun m.property i⟩
  invFun m := ⟨(quartetBlockEquiv U n).symm (fun i => (m i).1), by
    funext i
    change treeLeafProduct 2 (quartetBlockEquiv U n
      ((quartetBlockEquiv U n).symm (fun i => (m i).1)) i) = P i
    rw [Equiv.apply_symm_apply]
    exact (m i).property⟩
  left_inv m := by
    apply Subtype.ext
    exact (quartetBlockEquiv U n).symm_apply_apply m.1
  right_inv m := by
    funext i
    apply Subtype.ext
    exact congrFun ((quartetBlockEquiv U n).apply_symm_apply (fun i => (m i).1)) i

theorem quartetProductFiberEquiv_symm {U : Type*} [CommGroup U] (n : ℕ)
    (P : TreeLeafIndex n → U) (m : (i : TreeLeafIndex n) → TreeLeafFiber U 2 (P i))
    (i : TreeLeafIndex n) :
    quartetBlockEquiv U n ((quartetProductFiberEquiv n P).symm m).1 i = (m i).1 := by
  exact congrFun ((quartetBlockEquiv U n).apply_symm_apply (fun i => (m i).1)) i

theorem card_quartetProductFiber {U : Type*} [CommGroup U] [Fintype U]
    (n : ℕ) (P : TreeLeafIndex n → U) :
    Fintype.card (QuartetProductFiber U n P) = (Fintype.card U ^ 3) ^ (2 ^ n) := by
  rw [Fintype.card_congr (quartetProductFiberEquiv n P), Fintype.card_pi]
  simp only [card_treeLeafFiber, Nat.reducePow, Nat.reduceSub, Finset.prod_const,
    Finset.card_univ, card_treeLeafIndex]

theorem sum_quartetProductFiber_product {U : Type*} [CommGroup U] [Fintype U]
    (n : ℕ) (P : TreeLeafIndex n → U)
    (f : TreeLeafIndex n → TreeLeafTuple U 2 → ℝ) :
    (∑ m : QuartetProductFiber U n P,
      ∏ i : TreeLeafIndex n, f i (quartetBlockEquiv U n m.1 i)) =
      ∏ i : TreeLeafIndex n, ∑ m : TreeLeafFiber U 2 (P i), f i m.1 := by
  let weight : QuartetProductFiber U n P → ℝ := fun m =>
    ∏ i : TreeLeafIndex n, f i (quartetBlockEquiv U n m.1 i)
  change (∑ m : QuartetProductFiber U n P, weight m) = _
  calc
    _ = ∑ m : (i : TreeLeafIndex n) → TreeLeafFiber U 2 (P i),
        weight ((quartetProductFiberEquiv n P).symm m) :=
      ((quartetProductFiberEquiv n P).symm.bijective.sum_comp weight).symm
    _ = ∑ m : (i : TreeLeafIndex n) → TreeLeafFiber U 2 (P i),
        ∏ i : TreeLeafIndex n, f i (m i).1 := by
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.prod_congr rfl
      intro i _
      exact congrArg (f i) (quartetProductFiberEquiv_symm n P m i)
    _ = _ := (Fintype.prod_sum (fun i (m : TreeLeafFiber U 2 (P i)) => f i m.1)).symm

theorem average_quartetProductFiber_product {U : Type*} [CommGroup U] [Fintype U]
    (n : ℕ) (P : TreeLeafIndex n → U)
    (f : TreeLeafIndex n → TreeLeafTuple U 2 → ℝ) :
    (Fintype.card (QuartetProductFiber U n P) : ℝ)⁻¹ *
      (∑ m : QuartetProductFiber U n P,
        ∏ i : TreeLeafIndex n, f i (quartetBlockEquiv U n m.1 i)) =
      ∏ i : TreeLeafIndex n, (Fintype.card (TreeLeafFiber U 2 (P i)) : ℝ)⁻¹ *
        ∑ m : TreeLeafFiber U 2 (P i), f i m.1 := by
  rw [sum_quartetProductFiber_product, card_quartetProductFiber]
  simp only [card_treeLeafFiber, Nat.reducePow, Nat.reduceSub, Nat.cast_pow,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_treeLeafIndex,
    inv_pow]

theorem sum_treeLeafTuple_by_quartetProducts {U R : Type*} [CommGroup U] [Fintype U]
    [AddCommMonoid R] (n : ℕ) (f : TreeLeafTuple U (n + 2) → R) :
    (∑ m : TreeLeafTuple U (n + 2), f m) =
      ∑ P : TreeLeafIndex n → U, ∑ m : QuartetProductFiber U n P, f m.1 := by
  classical
  have h := (Equiv.sigmaFiberEquiv (quartetProducts (U := U) n)).sum_comp f
  change (∑ m : (Σ P : TreeLeafIndex n → U, QuartetProductFiber U n P), f m.2.1) = _ at h
  simpa only [Fintype.sum_sigma] using h.symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetIndexCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

def quartetLeafIndex : (n : ℕ) → TreeLeafIndex n → TreeLeafIndex 2 → TreeLeafIndex (n + 2)
  | 0, _, j => j
  | n + 1, .inl q, j => .inl (quartetLeafIndex n q j)
  | n + 1, .inr q, j => .inr (quartetLeafIndex n q j)

def quartetLeafCoordinates : (n : ℕ) → TreeLeafIndex (n + 2) → TreeLeafIndex n × TreeLeafIndex 2
  | 0, j => ((), j)
  | n + 1, .inl j => let q := quartetLeafCoordinates n j; (.inl q.1, q.2)
  | n + 1, .inr j => let q := quartetLeafCoordinates n j; (.inr q.1, q.2)

theorem quartetLeafCoordinates_index (n : ℕ) (q : TreeLeafIndex n) (j : TreeLeafIndex 2) :
    quartetLeafCoordinates n (quartetLeafIndex n q j) = (q, j) := by
  induction n with
  | zero => cases q; rfl
  | succ n ih => cases q <;> simp only [quartetLeafIndex, quartetLeafCoordinates, ih]

theorem quartetLeafIndex_coordinates (n : ℕ) (j : TreeLeafIndex (n + 2)) :
    quartetLeafIndex n (quartetLeafCoordinates n j).1 (quartetLeafCoordinates n j).2 = j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases j with
    | inl j => exact congrArg Sum.inl (ih j)
    | inr j => exact congrArg Sum.inr (ih j)

theorem quartetLeafCoordinates_fst (n : ℕ) (j : TreeLeafIndex (n + 2)) :
    (quartetLeafCoordinates n j).1 = bottomQuartet n j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases j with
    | inl j => exact congrArg Sum.inl (ih j)
    | inr j => exact congrArg Sum.inr (ih j)

theorem bottomQuartet_leafIndex (n : ℕ) (q : TreeLeafIndex n) (j : TreeLeafIndex 2) :
    bottomQuartet n (quartetLeafIndex n q j) = q := by
  rw [← quartetLeafCoordinates_fst, quartetLeafCoordinates_index]

def quartetLeafIndexEquiv (n : ℕ) : TreeLeafIndex (n + 2) ≃ TreeLeafIndex n × TreeLeafIndex 2 where
  toFun := quartetLeafCoordinates n
  invFun q := quartetLeafIndex n q.1 q.2
  left_inv := quartetLeafIndex_coordinates n
  right_inv q := quartetLeafCoordinates_index n q.1 q.2

def quartetIndexFiberEquiv (n : ℕ) (q : TreeLeafIndex n) :
    {j : TreeLeafIndex (n + 2) // bottomQuartet n j = q} ≃ TreeLeafIndex 2 where
  toFun j := (quartetLeafCoordinates n j.1).2
  invFun j := ⟨quartetLeafIndex n q j, bottomQuartet_leafIndex n q j⟩
  left_inv j := by
    apply Subtype.ext
    have h := quartetLeafIndex_coordinates n j.1
    rw [quartetLeafCoordinates_fst, j.property] at h
    exact h
  right_inv j := congrArg Prod.snd (quartetLeafCoordinates_index n q j)

theorem quartetBlockEquiv_read (A : Type*) (n : ℕ) (m : TreeLeafTuple A (n + 2))
    (q : TreeLeafIndex n) (j : TreeLeafIndex 2) :
    treeLeafTupleEquiv A 2 (quartetBlockEquiv A n m q) j =
      treeLeafTupleEquiv A (n + 2) m (quartetLeafIndex n q j) := by
  induction n with
  | zero => cases q; rfl
  | succ n ih =>
    cases q with
    | inl q => exact ih m.1 q
    | inr q => exact ih m.2 q

theorem sum_bottomQuartet_fiber {R : Type*} [AddCommMonoid R] (n : ℕ)
    (q : TreeLeafIndex n) (f : TreeLeafIndex (n + 2) → R) :
    (∑ j ∈ Finset.univ.filter (fun j => bottomQuartet n j = q), f j) =
      ∑ j : TreeLeafIndex 2, f (quartetLeafIndex n q j) := by
  classical
  have h := (quartetIndexFiberEquiv n q).symm.sum_comp
    (fun j : {j : TreeLeafIndex (n + 2) // bottomQuartet n j = q} => f j.1)
  change (∑ j : TreeLeafIndex 2, f (quartetLeafIndex n q j)) =
    ∑ j : {j : TreeLeafIndex (n + 2) // bottomQuartet n j = q}, f j.1 at h
  rw [h]
  exact Finset.sum_subtype _ (by simp) f

theorem sum_four_treeLeaves {R : Type*} [AddCommMonoid R] (f : TreeLeafIndex 2 → R) :
    (∑ i : TreeLeafIndex 2, f i) =
      (f (.inl (.inl ())) + f (.inl (.inr ()))) +
        (f (.inr (.inl ())) + f (.inr (.inr ()))) := by
  calc
    _ = (∑ i : Unit ⊕ Unit, f (.inl i)) + ∑ i : Unit ⊕ Unit, f (.inr i) :=
      Fintype.sum_sum_type f
    _ = _ := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Fintype.sum_unique]
      congr 5

end Ostmann

end OAI

end
