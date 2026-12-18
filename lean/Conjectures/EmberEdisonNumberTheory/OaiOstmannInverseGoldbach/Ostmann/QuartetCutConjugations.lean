import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.UntouchedQuartetBound
import Mathlib.Data.List.GetD
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkIntegrands
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedQuartetCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PairedFrequencyProjection

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TreeTupleProfiles.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem treeLeafTupleEquiv_map {A B : Type*} (f : A → B) (n : ℕ)
    (a : TreeLeafTuple A n) (i : TreeLeafIndex n) :
    treeLeafTupleEquiv B n (treeLeafMap f n a) i = f (treeLeafTupleEquiv A n a i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases i with
    | inl i => exact ih a.1 i
    | inr i => exact ih a.2 i

theorem treeLeafZipProduct_eq_prod {A B R : Type*} [CommMonoid R]
    (f : A → B → R) (n : ℕ) (a : TreeLeafTuple A n) (b : TreeLeafTuple B n) :
    treeLeafZipProduct f n a b =
      ∏ i : TreeLeafIndex n, f (treeLeafTupleEquiv A n a i) (treeLeafTupleEquiv B n b i) := by
  induction n with
  | zero =>
    change f a b = ∏ _ : Unit, f a b
    simp
  | succ n ih =>
    change treeLeafZipProduct f n a.1 b.1 * treeLeafZipProduct f n a.2 b.2 =
      ∏ i : TreeLeafIndex n ⊕ TreeLeafIndex n,
        f (treeLeafTupleEquiv A (n + 1) a i) (treeLeafTupleEquiv B (n + 1) b i)
    rw [Fintype.prod_sum_type, ih, ih]
    rfl

theorem treeWeightsNonneg_iff {p : ℕ} (n : ℕ)
    (w : TreeLeafTuple (ZMod p → ℝ) n) :
    treeWeightsNonneg n w ↔ ∀ i : TreeLeafIndex n, ∀ x, 0 ≤ (treeLeafTupleEquiv (ZMod p → ℝ) n).toFun w i x := by
  induction n with
  | zero =>
    constructor
    · intro h _ x; exact h x
    · intro h x; exact h () x
  | succ n ih =>
    constructor
    · intro h i x
      cases i with
      | inl i => exact (ih w.1).mp h.1 i x
      | inr i => exact (ih w.2).mp h.2 i x
    · intro h
      exact ⟨(ih w.1).mpr (fun i x => h (.inl i) x),
        (ih w.2).mpr (fun i x => h (.inr i) x)⟩

theorem treeProfileMean_eq_prod {p : ℕ} [Fact p.Prime] (n : ℕ)
    (w : TreeLeafTuple (ZMod p → ℝ) n) :
    treeProfileMean n w = ∏ i : TreeLeafIndex n,
      (∑ x : (ZMod p)ˣ, (treeLeafTupleEquiv (ZMod p → ℝ) n).toFun w i x) / (Fintype.card (ZMod p)ˣ : ℝ) := by
  induction n with
  | zero =>
    change (∑ x : (ZMod p)ˣ, w x) / (Fintype.card (ZMod p)ˣ : ℝ) =
      ∏ _ : Unit, (∑ x : (ZMod p)ˣ, w x) / (Fintype.card (ZMod p)ˣ : ℝ)
    simp
  | succ n ih =>
    change treeProfileMean n w.1 * treeProfileMean n w.2 =
      ∏ i : TreeLeafIndex n ⊕ TreeLeafIndex n,
        (∑ x : (ZMod p)ˣ, treeLeafTupleEquiv _ (n + 1) w i x) /
          (Fintype.card (ZMod p)ˣ : ℝ)
    rw [Fintype.prod_sum_type, ih, ih]
    rfl

theorem quartetProducts_eq_map {U : Type*} [CommGroup U] (n : ℕ)
    (m : TreeLeafTuple U (n + 2)) :
    quartetProducts n m = treeLeafTupleEquiv U n
      (treeLeafMap (treeLeafProduct 2) n (quartetBlockTupleEquiv U n m)) := by
  funext i
  exact (treeLeafTupleEquiv_map (treeLeafProduct 2) n (quartetBlockTupleEquiv U n m) i).symm

theorem rationalTreeAmplitude_product_of_cut {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (n : ℕ) {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ (n + 2) C) (XL XR : (ZMod p)ˣ)
    (c : TreeLeafTuple Bool (n + 2)) (P : TreeLeafIndex n → (ZMod p)ˣ)
    (S : TreeLeafTuple (RationalQuartetState p) n)
    (hS : rationalQuartetStates n T XL XR c ((treeLeafTupleEquiv (ZMod p)ˣ n).symm.toFun P) = some S)
    (m : QuartetProductFiber (ZMod p)ˣ n P) :
    rationalTreeAmplitude g D T XL XR c m.1 = ∏ i : TreeLeafIndex n,
      rationalQuartetStateAmplitude g D ((treeLeafTupleEquiv (RationalQuartetState p) n).toFun S i)
        (quartetBlockEquiv (ZMod p)ˣ n m.1 i) := by
  have hP : treeLeafMap (treeLeafProduct 2) n (quartetBlockTupleEquiv (ZMod p)ˣ n m.1) =
      (treeLeafTupleEquiv (ZMod p)ˣ n).symm.toFun P := by
    apply (treeLeafTupleEquiv (ZMod p)ˣ n).injective
    exact (quartetProducts_eq_map n m.1).symm.trans
      (m.property.trans ((treeLeafTupleEquiv (ZMod p)ˣ n).apply_symm_apply P).symm)
  rw [rationalTreeAmplitude_cut, hP, hS]
  exact treeLeafZipProduct_eq_prod _ n S _


theorem rationalTreeAmplitude_cut_secondMoment {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (n : ℕ) {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ (n + 2) C) (XL XR : (ZMod p)ˣ)
    (c : TreeLeafTuple Bool (n + 2)) (P : TreeLeafIndex n → (ZMod p)ˣ)
    (S : TreeLeafTuple (RationalQuartetState p) n)
    (hS : rationalQuartetStates n T XL XR c ((treeLeafTupleEquiv (ZMod p)ˣ n).symm.toFun P) = some S) :
    (Fintype.card (QuartetProductFiber (ZMod p)ˣ n P) : ℝ)⁻¹ *
      (∑ m : QuartetProductFiber (ZMod p)ˣ n P,
        ‖rationalTreeAmplitude g D T XL XR c m.1‖ ^ 2) =
      ∏ i : TreeLeafIndex n, (Fintype.card (TreeLeafFiber (ZMod p)ˣ 2 (P i)) : ℝ)⁻¹ *
        ∑ m : TreeLeafFiber (ZMod p)ˣ 2 (P i),
          ‖rationalQuartetStateAmplitude g D ((treeLeafTupleEquiv (RationalQuartetState p) n).toFun S i) m.1‖ ^ 2 := by
  simp only [rationalTreeAmplitude_product_of_cut g D n T XL XR c P S hS,
    norm_prod, ← Finset.prod_pow]
  exact average_quartetProductFiber_product n P
    (fun i m => ‖rationalQuartetStateAmplitude g D ((treeLeafTupleEquiv (RationalQuartetState p) n).toFun S i) m‖ ^ 2)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TreeSplitResidues.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def actualChildProducts {G : Type*} [CommMonoid G] : (n : ℕ) → TreeLeafTuple G n → List (G × G)
  | 0, _ => []
  | n + 1, x => (treeLeafProduct n x.1, treeLeafProduct n x.2) ::
      (actualChildProducts n x.1 ++ actualChildProducts n x.2)

theorem actualChildProducts_length {G : Type*} [CommMonoid G]
    (n : ℕ) (x : TreeLeafTuple G n) : (actualChildProducts n x).length = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [actualChildProducts, List.length_cons, List.length_append, ih]
    have := Nat.one_le_two_pow (n := n)
    rw [pow_succ]
    omega

theorem actualParentSplits_childProducts {G : Type*} [CommMonoid G]
    (n : ℕ) (x : TreeLeafTuple G n) :
    actualParentSplits n x = (actualChildProducts n x).map (fun a => (a.1 * a.2, a.1)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [actualParentSplits, actualChildProducts, List.map_cons,
      List.map_append, ih, treeLeafProduct]

theorem actualChildProducts_from_prefix {G : Type} [CommGroup G]
    (n : ℕ) (x : TreeLeafTuple G n) (j : ℕ) (hj : j < 2 ^ n - 1) :
    (actualChildProducts n x).getD j (1, 1) =
      ((actualSplitValues n x).getD j 1,
        splitPrefixParent n (treeLeafProduct n x) ((actualSplitValues n x).take j).reverse /
          (actualSplitValues n x).getD j 1) := by
  have h := actualParentSplits_from_prefix n x j hj
  rw [actualParentSplits_childProducts] at h
  have hm := List.getD_map (actualChildProducts n x) (1, 1)
    (n := j) (fun a => (a.1 * a.2, a.1))
  simp only [one_mul] at hm
  rw [hm] at h
  change (((actualChildProducts n x).getD j (1, 1)).1 *
    ((actualChildProducts n x).getD j (1, 1)).2,
    ((actualChildProducts n x).getD j (1, 1)).1) = _ at h
  have hL := congrArg Prod.snd h
  have hP := congrArg Prod.fst h
  dsimp only at hL hP
  apply Prod.ext hL
  change ((actualChildProducts n x).getD j (1, 1)).2 =
    splitPrefixParent n (treeLeafProduct n x) ((actualSplitValues n x).take j).reverse /
      (actualSplitValues n x).getD j 1
  rw [← hL, ← hP, mul_div_cancel_left]

def treeIntegerResidues (Q : ℕ) : (n : ℕ) → TreeLeafTuple ℤ n →
    TreeLeafTuple (ZMod Q)ˣ n → Prop
  | 0, a, u => Units.val (show (ZMod Q)ˣ from u) = ((show ℤ from a) : ZMod Q)
  | n + 1, a, u => treeIntegerResidues Q n a.1 u.1 ∧ treeIntegerResidues Q n a.2 u.2

theorem treeIntegerResidues_product (Q n : ℕ) (a : TreeLeafTuple ℤ n)
    (u : TreeLeafTuple (ZMod Q)ˣ n) (h : treeIntegerResidues Q n a u) :
    ((treeLeafProduct n u : (ZMod Q)ˣ) : ZMod Q) = treeLeafProduct n a := by
  induction n with
  | zero => exact h
  | succ n ih =>
    change ((treeLeafProduct n u.1 * treeLeafProduct n u.2 : (ZMod Q)ˣ) : ZMod Q) = _
    rw [Units.val_mul, ih _ _ h.1, ih _ _ h.2]
    exact (Int.cast_mul _ _).symm

theorem treeIntegerResidues_children (Q n : ℕ) (a : TreeLeafTuple ℤ n)
    (u : TreeLeafTuple (ZMod Q)ˣ n) (h : treeIntegerResidues Q n a u) :
    (actualChildProducts n u).map (fun b => ((b.1 : ZMod Q), (b.2 : ZMod Q))) =
      (actualChildProducts n a).map (fun b => ((b.1 : ZMod Q), (b.2 : ZMod Q))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [actualChildProducts, List.map_cons, List.map_append,
      treeIntegerResidues_product Q n _ _ h.1, treeIntegerResidues_product Q n _ _ h.2,
      ih _ _ h.1, ih _ _ h.2]

theorem treeIntegerResidues_child (Q n : ℕ) (a : TreeLeafTuple ℤ n)
    (u : TreeLeafTuple (ZMod Q)ˣ n) (h : treeIntegerResidues Q n a u) (j : ℕ) :
    (((actualChildProducts n u).getD j (1, 1)).1 : ZMod Q) =
        ((actualChildProducts n a).getD j (1, 1)).1 ∧
    (((actualChildProducts n u).getD j (1, 1)).2 : ZMod Q) =
        ((actualChildProducts n a).getD j (1, 1)).2 := by
  have he := congrArg (fun l => l.getD j ((1 : ZMod Q), 1))
    (treeIntegerResidues_children Q n a u h)
  have hu := List.getD_map (actualChildProducts n u) (1, 1) (n := j)
    (fun b => ((b.1 : ZMod Q), (b.2 : ZMod Q)))
  have ha := List.getD_map (actualChildProducts n a) (1, 1) (n := j)
    (fun b => ((b.1 : ZMod Q), (b.2 : ZMod Q)))
  simp only [Units.val_one] at hu
  simp only [Int.cast_one] at ha
  rw [hu, ha] at he
  exact Prod.mk.inj he


theorem exposed_prefix_children_eq {G : Type} [CommGroup G]
    (n : ℕ) (u v : TreeLeafTuple G n) (j : ℕ)
    (htotal : treeLeafProduct n u = treeLeafProduct n v)
    (hpast : (actualSplitValues n u).take j = (actualSplitValues n v).take j)
    (i : ℕ) (hi : i < j) (hj : j ≤ 2 ^ n - 1) :
    (actualChildProducts n u).getD i (1, 1) = (actualChildProducts n v).getD i (1, 1) := by
  have htake : (actualSplitValues n u).take i = (actualSplitValues n v).take i := by
    have ht := congrArg (List.take i) hpast
    simpa only [List.take_take, min_eq_left (Nat.le_of_lt hi)] using ht
  have hget : (actualSplitValues n u).getD i 1 = (actualSplitValues n v).getD i 1 := by
    have he := congrArg (fun l => l.getD i 1) hpast
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi] using he
  rw [actualChildProducts_from_prefix n u i (by omega),
    actualChildProducts_from_prefix n v i (by omega), htotal, htake, hget]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/MixedQuartetBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem crossQuartetLeaves_amplitude_conjugation {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR P a b r : (ZMod p)ˣ) (cL cR left right : Bool) :
    rationalTreeAmplitude g D Q.tree XL XR ((cL, !cL), (cR, !cR))
      (crossQuartetLeaves left right P a b r) =
    quartetRatioValue (orientedPairBase (pairConjugate g cL) left)
      (orientedPairBase (pairConjugate g cR) right) left right
      (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P)
      ((if left then quartetLeftHeld D Q XL else quartetLeftBadHeld D Q XL XR P) * a ^ 2)
      ((if right then quartetRightHeld D Q XR else quartetRightBadHeld D Q XL XR P) * b ^ 2)
      (quartetMovingMultiplier Q XL XR P a * r ^ 2) := by
  change rationalTreeAmplitude g D Q.tree XL XR ((cL, !cL), (cR, !cR))
    (((crossLeftLeaves left a r).1, (crossLeftLeaves left a r).2),
      ((crossRightLeaves right P a b r).1, (crossRightLeaves right P a b r).2)) = _
  rw [rationalTreeAmplitude_quartet_conjugation, rationalQuartetPairsValue_oriented]
  rw [crossLeftLeaves_product, crossRightLeaves_product, quartet_friendly_product]
  rw [crossLeftLeaves_parameter, crossRightLeaves_parameter, quartet_friendly_ratio]

theorem rationalQuartet_cross_held_bound_conjugation {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR P : (ZMod p)ˣ) (cL cR left right : Bool) (ρ : MulChar (ZMod p) ℂ) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ a : (ZMod p)ˣ,
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ b : (ZMod p)ˣ,
        ‖mellinCoefficient (fun r : (ZMod p)ˣ =>
          rationalTreeAmplitude g D Q.tree XL XR ((cL, !cL), (cR, !cR))
            (crossQuartetLeaves left right P a b r)) ρ‖ ^ 2) ≤
    8 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2 *
      crossPairMajorant (orientedPairBase (pairConjugate g cL) left)
        (orientedPairBase (pairConjugate g cR) right) left right ρ⁻¹
        (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P) := by
  have heq (a b : (ZMod p)ˣ) :
      mellinCoefficient (fun r : (ZMod p)ˣ =>
        rationalTreeAmplitude g D Q.tree XL XR ((cL, !cL), (cR, !cR))
          (crossQuartetLeaves left right P a b r)) ρ =
      mellinCoefficient (fun r : (ZMod p)ˣ =>
          quartetRatioValue (orientedPairBase (pairConjugate g cL) left)
            (orientedPairBase (pairConjugate g cR) right) left right
            (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P)
            ((if left then quartetLeftHeld D Q XL else quartetLeftBadHeld D Q XL XR P) * a ^ 2)
            ((if right then quartetRightHeld D Q XR else quartetRightBadHeld D Q XL XR P) * b ^ 2)
            (quartetMovingMultiplier Q XL XR P a * r ^ 2)) ρ := by
    apply congrArg (fun f : (ZMod p)ˣ → ℂ => mellinCoefficient f ρ)
    funext r
    exact crossQuartetLeaves_amplitude_conjugation g D Q XL XR P a b r cL cR left right
  simp_rw [heq]
  exact crossPair_held_coefficient_le _ _ left right _ _ _
    (fun a _b => quartetMovingMultiplier Q XL XR P a) ρ

theorem samePairLeftLeaves_amplitude_conjugation {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR P a b r : (ZMod p)ˣ) (cL cR : Bool) :
    rationalTreeAmplitude g D Q.tree XL XR ((cL, !cL), (cR, !cR))
      (samePairLeftLeaves P a b r) =
    quartetRatioValue (pairConjugate g cL) (pairConjugate g cR) true true
      (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P)
      (quartetLeftHeld D Q XL * r ^ 2) (quartetRightHeld D Q XR * b ^ 2)
      (samePairParentMultiplier Q XL XR P * a ^ 2) := by
  change rationalTreeAmplitude g D Q.tree XL XR ((cL, !cL), (cR, !cR))
    ((P / (a * r), r), (a / b, b)) = _
  rw [rationalTreeAmplitude_quartet_conjugation,
    rationalQuartetPairsValue_oriented _ _ D Q _ _ _ _ _ _ true true]
  rw [samePair_total_product, samePair_left_product, div_mul_cancel, samePair_parent_ratio]
  rfl

theorem rationalQuartet_samePair_left_held_bound_conjugation {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR P : (ZMod p)ˣ) (cL cR : Bool) (ρ : MulChar (ZMod p) ℂ) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ a : (ZMod p)ˣ,
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ b : (ZMod p)ˣ,
        ‖mellinCoefficient (fun r : (ZMod p)ˣ =>
          rationalTreeAmplitude g D Q.tree XL XR ((cL, !cL), (cR, !cR))
            (samePairLeftLeaves P a b r)) ρ‖ ^ 2) ≤
      8 * samePairMajorant (fieldPairCoefficientMoment (pairConjugate g cL))
        (fieldPairMoment (pairConjugate g cR)) ρ
        (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P) := by
  have heq (a b : (ZMod p)ˣ) :
      mellinCoefficient (fun r : (ZMod p)ˣ =>
        rationalTreeAmplitude g D Q.tree XL XR ((cL, !cL), (cR, !cR))
          (samePairLeftLeaves P a b r)) ρ =
      mellinCoefficient (fun r : (ZMod p)ˣ =>
          quartetRatioValue (pairConjugate g cL) (pairConjugate g cR) true true
            (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P)
            (quartetLeftHeld D Q XL * r ^ 2) (quartetRightHeld D Q XR * b ^ 2)
            (samePairParentMultiplier Q XL XR P * a ^ 2)) ρ := by
    apply congrArg (fun f : (ZMod p)ˣ → ℂ => mellinCoefficient f ρ)
    funext r
    exact samePairLeftLeaves_amplitude_conjugation g D Q XL XR P a b r cL cR
  simp_rw [heq]
  exact samePair_held_coefficient_le _ _ _ _ _ _ ρ

theorem samePairRightLeaves_amplitude_conjugation {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR P a b r : (ZMod p)ˣ) (cL cR : Bool) :
    rationalTreeAmplitude g D Q.tree XL XR ((cL, !cL), (cR, !cR))
      (samePairRightLeaves P a b r) =
    quartetRatioValue (pairConjugate g cL) (pairConjugate g cR) true true
      (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P)
      (quartetLeftHeld D Q XL * b ^ 2) (quartetRightHeld D Q XR * r ^ 2)
      (samePairRightParentMultiplier Q XL XR P * a ^ 2) := by
  change rationalTreeAmplitude g D Q.tree XL XR ((cL, !cL), (cR, !cR))
    ((a⁻¹ / b, b), (P * a / r, r)) = _
  rw [rationalTreeAmplitude_quartet_conjugation,
    rationalQuartetPairsValue_oriented _ _ D Q _ _ _ _ _ _ true true]
  rw [samePair_right_total_product, div_mul_cancel, div_mul_cancel, samePair_right_parent_ratio]
  rfl

theorem rationalQuartet_samePair_right_held_bound_conjugation {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR P : (ZMod p)ˣ) (cL cR : Bool) (ρ : MulChar (ZMod p) ℂ) :
    (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * (∑ a : (ZMod p)ˣ,
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ b : (ZMod p)ˣ,
        ‖mellinCoefficient (fun r : (ZMod p)ˣ =>
          rationalTreeAmplitude g D Q.tree XL XR ((cL, !cL), (cR, !cR))
            (samePairRightLeaves P a b r)) ρ‖ ^ 2) ≤
      8 * samePairMajorant (fieldPairCoefficientMoment (pairConjugate g cR))
        (fieldPairMoment (pairConjugate g cL)) ρ
        (-rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P) := by
  have heq (a b : (ZMod p)ˣ) :
      mellinCoefficient (fun r : (ZMod p)ˣ =>
        rationalTreeAmplitude g D Q.tree XL XR ((cL, !cL), (cR, !cR))
          (samePairRightLeaves P a b r)) ρ =
      mellinCoefficient (fun r : (ZMod p)ˣ =>
          quartetRatioValue (pairConjugate g cL) (pairConjugate g cR) true true
            (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P)
            (quartetLeftHeld D Q XL * b ^ 2) (quartetRightHeld D Q XR * r ^ 2)
            (samePairRightParentMultiplier Q XL XR P * a ^ 2)) ρ := by
    apply congrArg (fun f : (ZMod p)ˣ → ℂ => mellinCoefficient f ρ)
    funext r
    exact samePairRightLeaves_amplitude_conjugation g D Q XL XR P a b r cL cR
  simp_rw [heq]
  exact samePair_right_held_coefficient_le _ _ _ _ _ _ ρ

theorem rationalQuartet_fiber_secondMoment_le_any_conjugation {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (Q : RationalQuartetData (ZMod p)ˣ)
    (XL XR P : (ZMod p)ˣ) (c : TreeLeafTuple Bool 2) :
    (Fintype.card (TreeLeafFiber (ZMod p)ˣ 2 P) : ℝ)⁻¹ *
      (∑ m : TreeLeafFiber (ZMod p)ˣ 2 P,
        ‖rationalTreeAmplitude g D Q.tree XL XR c m.1‖ ^ 2) ≤
      8 * differenceMajorant (fieldPairMoment g) (fieldPairMoment g)
        (rationalTreeArgument Q.s (Q.CL * Q.CR) D XL XR P) := by
  have h := rationalQuartet_fiber_secondMoment_le g D Q XL XR P
  simpa only [norm_rationalTreeAmplitude_sq] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/ConjugatedPairMeans.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

open scoped OAI.Ostmann.CharacterInstances

theorem norm_pairConjugate {p : ℕ} (g : ZMod p → ℂ) (c : Bool) (x : ZMod p) :
    ‖pairConjugate g c x‖ = ‖g x‖ := by cases c <;> simp [pairConjugate]

theorem pairConjugate_zero {p : ℕ} (g : ZMod p → ℂ) (hg : g 0 = 0) (c : Bool) :
    pairConjugate g c 0 = 0 := by cases c <;> simp [pairConjugate, hg]

theorem MixedFourierBound.pairConjugate {p : ℕ} [Fact p.Prime]
    {g : ZMod p → ℂ} {ε : ℝ} (hg : MixedFourierBound g ε) (c : Bool) :
    MixedFourierBound (pairConjugate g c) ε := by
  cases c
  · exact hg
  · exact hg.conj

theorem MixedFourierBound.characterTwist {p : ℕ} [Fact p.Prime]
    {g : ZMod p → ℂ} {ε : ℝ} (hg : MixedFourierBound g ε)
    (χ : MulChar (ZMod p) ℂ) (a : ZMod p) :
    ‖additiveFourier (characterTwist g χ) a‖ ≤ ε := by
  have he : Ostmann.characterTwist g χ = fun x => g x * χ⁻¹ x := by
    funext x
    exact congrArg (fun z => g x * z) (MulChar.star_apply' χ x)
  rw [he]
  exact hg χ⁻¹ a

theorem conjugated_samePairMajorant_mean_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0) (ε : ℝ) (hε : 0 ≤ ε)
    (hflat : MixedFourierBound g ε)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (cL cR : Bool) (ρ : MulChar (ZMod p) ℂ) :
    (∑ y : (ZMod p)ˣ, samePairMajorant
      (fieldPairCoefficientMoment (pairConjugate g cL))
      (fieldPairMoment (pairConjugate g cR)) ρ y) / (Fintype.card (ZMod p)ˣ : ℝ) ≤
      2 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 5 * ε ^ 2 := by
  have he (c : Bool) : (∑ x : ZMod p, ‖pairConjugate g c x‖ ^ 2) ≤ (p : ℝ) := by
    simpa only [norm_pairConjugate] using henergy
  have h := samePairMajorant_mean_le
    (fieldPairCoefficientMoment (pairConjugate g cL))
    (fieldPairMoment (pairConjugate g cR)) (fun _ _ => sq_nonneg _)
    (fieldPairMoment_nonneg _) (((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 3 * ε ^ 2)
    (((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2) (by positivity)
    (fun χ => fieldPairCoefficientMoment_mean_le _ (pairConjugate_zero g hg cL) χ ε hε
      ((hflat.pairConjugate cL).characterTwist χ) (he cL))
    (fieldPairMoment_mean_le _ (pairConjugate_zero g hg cR) (he cR)) ρ
  convert h using 1
  ring

theorem conjugated_samePairMajorant_total_mean_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ)) (cL cR : Bool) :
    (∑ ρ : MulChar (ZMod p) ℂ, (∑ y : (ZMod p)ˣ, samePairMajorant
      (fieldPairCoefficientMoment (pairConjugate g cL))
      (fieldPairMoment (pairConjugate g cR)) ρ y) / (Fintype.card (ZMod p)ˣ : ℝ)) ≤
      ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 4 := by
  have he (c : Bool) : (∑ x : ZMod p, ‖pairConjugate g c x‖ ^ 2) ≤ (p : ℝ) := by
    simpa only [norm_pairConjugate] using henergy
  have h := samePairMajorant_total_mean_le
    (fieldPairCoefficientMoment (pairConjugate g cL))
    (fieldPairMoment (pairConjugate g cR)) (fun _ _ => sq_nonneg _)
    (fieldPairMoment_nonneg _) (((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2)
    (((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 2) (sq_nonneg _)
    (fieldPairCoefficientMoment_total_mean_le _ (pairConjugate_zero g hg cL) (he cL))
    (fieldPairMoment_mean_le _ (pairConjugate_zero g hg cR) (he cR))
  convert h using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetCutConjugations.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem rationalQuartetStates_conjugations {p : ℕ} [Fact p.Prime]
    (n : ℕ) {C : (ZMod p)ˣ} (T : RationalTreeData (ZMod p)ˣ (n + 2) C)
    (XL XR : (ZMod p)ˣ) (c : TreeLeafTuple Bool (n + 2)) (P : TreeLeafTuple (ZMod p)ˣ n)
    (S : TreeLeafTuple (RationalQuartetState p) n)
    (hS : rationalQuartetStates n T XL XR c P = some S) :
    treeLeafMap RationalQuartetState.conjugations n S = quartetBlockTupleEquiv Bool n c := by
  induction n generalizing C XL XR with
  | zero =>
    have h := Option.some.inj hS
    cases h
    rfl
  | succ n ih =>
    cases T with
    | node s CL CR u left right =>
      simp only [rationalQuartetStates] at hS
      split_ifs at hS with hv
      let V : (ZMod p)ˣ := Units.mk0
          (reconstructedEntry (s : ZMod p) left.frequency right.frequency u
            (XL * CL * treeLeafProduct n P.1) (XR * CR * treeLeafProduct n P.2)) hv
      change (do
        let L ← rationalQuartetStates n left V XL c.1 P.1
        let R ← rationalQuartetStates n right V XR c.2 P.2
        pure (L, R)) = some S at hS
      cases hL : rationalQuartetStates n left V XL c.1 P.1 with
      | none => simp [hL] at hS
      | some L =>
        cases hR : rationalQuartetStates n right V XR c.2 P.2 with
        | none => simp [hL, hR] at hS
        | some R =>
          have he : (L, R) = S := by simpa [hL, hR] using hS
          subst S
          exact Prod.ext (ih left V XL c.1 P.1 L hL) (ih right V XR c.2 P.2 R hR)

theorem rationalQuartetStates_conjugations_at {p : ℕ} [Fact p.Prime]
    (n : ℕ) {C : (ZMod p)ˣ} (T : RationalTreeData (ZMod p)ˣ (n + 2) C)
    (XL XR : (ZMod p)ˣ) (c : TreeLeafTuple Bool (n + 2)) (P : TreeLeafTuple (ZMod p)ˣ n)
    (S : TreeLeafTuple (RationalQuartetState p) n)
    (hS : rationalQuartetStates n T XL XR c P = some S) (i : TreeLeafIndex n) :
    ((treeLeafTupleEquiv (RationalQuartetState p) n).toFun S i).conjugations = quartetBlockEquiv Bool n c i := by
  have h := congrArg (fun s : TreeLeafTuple (TreeLeafTuple Bool 2) n =>
    treeLeafTupleEquiv (TreeLeafTuple Bool 2) n s i)
    (rationalQuartetStates_conjugations n T XL XR c P S hS)
  exact (treeLeafTupleEquiv_map (fun s : RationalQuartetState p => s.conjugations) n S i).symm.trans h

end Ostmann

end OAI

end
