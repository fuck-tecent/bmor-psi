import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai03
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai05
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai09
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai10
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai17
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai19
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai20
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai23

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai24: 20 source units.
-/

namespace DyadicChowlaOai007

section MBoundsResidueRestriction
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace FiniteLaw

lemma independent_average_reindex {ι κ A : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Fintype A]
    (e : ι ≃ κ) (μ : κ → FiniteLaw A) (f : (κ → A) → ℝ) :
    (independent μ).average f =
      (independent (fun i => μ (e i))).average (fun x => f (fun k => x (e.symm k))) := by
  let E : (ι → A) ≃ (κ → A) := Equiv.arrowCongr e (Equiv.refl A)
  calc
    _ = ∑ x : ι → A, (independent μ).weight (E x) * f (E x) :=
      (E.sum_comp (fun x => (independent μ).weight x * f x)).symm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      change (∏ k, (μ k).weight (x (e.symm k))) * f (fun k => x (e.symm k)) =
        (∏ i, (μ (e i)).weight (x i)) * f (fun k => x (e.symm k))
      congr 1
      simpa only [e.apply_symm_apply] using
        e.symm.prod_comp (fun i => (μ (e i)).weight (x i))

lemma independent_average_restrict {ι A : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype A]
    (μ : ι → FiniteLaw A) (S : Finset ι) (f : (S → A) → ℝ) :
    (independent μ).average (fun x => f (fun i : S => x i)) =
      (independent (fun i : S => μ i)).average f := by
  rw [independent_average_split μ S]
  simp only [joinCoordinates_mem, average_const]

lemma independent_average_embedding {ι κ A : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Fintype A]
    (e : κ → ι) (he : Function.Injective e) (μ : ι → FiniteLaw A)
    (f : (κ → A) → ℝ) :
    (independent μ).average (fun x => f (fun k => x (e k))) =
      (independent (fun k => μ (e k))).average f := by
  let S : Finset ι := univ.image e
  let E : κ ≃ S := Equiv.ofBijective
    (fun k => ⟨e k, mem_image.mpr ⟨k, mem_univ _, rfl⟩⟩) (by
      constructor
      · intro x y hxy
        exact he (congrArg Subtype.val hxy)
      · intro y
        obtain ⟨k, _, hk⟩ := mem_image.mp y.property
        exact ⟨k, Subtype.ext hk⟩)
  calc
    _ = (independent (fun i : S => μ i)).average
        (fun x => f (fun k => x (E k))) :=
      independent_average_restrict μ S (fun x => f (fun k => x (E k)))
    _ = _ := by
      rw [independent_average_reindex E]
      simp only [E.symm_apply_apply]
      rfl

end FiniteLaw

namespace ProhibitedPrimeFamily

variable {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)

def paddingCoordinate (p : data.Q) : ↥(data.P ∪ data.Q) :=
  ⟨p.val, mem_union_right _ p.property⟩

def paddingRestriction (x : ↥(data.P ∪ data.Q) → Fin B) : data.Q → Fin B :=
  fun p => x (data.paddingCoordinate p)

noncomputable def paddingResidueLaw (B : ℕ)
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) : FiniteLaw (data.Q → Fin B) :=
  FiniteLaw.independent (fun p : data.Q =>
    uniformResidueLaw B p.val (data.primeQ _ p.property).pos
      (hB _ (mem_union_right _ p.property)))

lemma residue_average_padding (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (f : (data.Q → Fin B) → ℝ) :
    (data.residueLaw B hB).average (fun x => f (data.paddingRestriction x)) =
      (data.paddingResidueLaw B hB).average f := by
  have hi : Function.Injective data.paddingCoordinate := by
    intro p q hpq
    apply Subtype.ext
    exact congrArg (fun z : ↥(data.P ∪ data.Q) => z.val) hpq
  exact FiniteLaw.independent_average_embedding data.paddingCoordinate hi
    (fun p => uniformResidueLaw B p.val (data.prime p).pos (hB _ p.property)) f

lemma exists_padding_residue_origin (x : data.Q → Fin B) :
    ∃ n : ℤ, ∀ p : data.Q, (n : ZMod p.val) = ((x p).val : ZMod p.val) := by
  let (p : data.Q) : NeZero p.val := ⟨(data.primeQ _ p.property).ne_zero⟩
  apply exists_common_integer_residue (fun p : data.Q => p.val)
  intro p q hpq
  exact (Nat.coprime_primes (data.primeQ _ p.property) (data.primeQ _ q.property)).mpr
    (fun he => hpq (Subtype.ext he))

noncomputable def paddingResidueOrigin (x : data.Q → Fin B) : ℤ :=
  (data.exists_padding_residue_origin x).choose

lemma paddingResidueOrigin_spec (x : data.Q → Fin B) (p : data.Q) :
    (data.paddingResidueOrigin x : ZMod p.val) = ((x p).val : ZMod p.val) :=
  (data.exists_padding_residue_origin x).choose_spec p

lemma residue_average_padding_shift (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (site : ℤ) (f : ℤ → ℝ)
    (hf : ∀ n m : ℤ, (∀ q ∈ data.Q, (n : ZMod q) = (m : ZMod q)) → f n = f m) :
    (data.residueLaw B hB).average (fun x => f (data.residueOrigin x + site)) =
      (data.paddingResidueLaw B hB).average (fun x =>
        f (data.paddingResidueOrigin x + site)) := by
  calc
    _ = (data.residueLaw B hB).average (fun x =>
        f (data.paddingResidueOrigin (data.paddingRestriction x) + site)) := by
      apply congrArg (data.residueLaw B hB).average
      funext x
      apply hf
      intro q hq
      let p : data.Q := ⟨q, hq⟩
      rw [Int.cast_add, Int.cast_add]
      exact congrArg (fun z : ZMod q => z + (site : ZMod q))
        ((data.residueOrigin_spec x (data.paddingCoordinate p)).trans
          (data.paddingResidueOrigin_spec (data.paddingRestriction x) p).symm)
    _ = _ := data.residue_average_padding hB
      (fun x => f (data.paddingResidueOrigin x + site))

end ProhibitedPrimeFamily

end TwoPointCorrelations
end MBoundsResidueRestriction

section MBoundsPrimeCoordinates
namespace TwoPointCorrelations

open Finset
open scoped Classical

local instance canonicalPrime_neZero {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (i : Fin (Fintype.card ↥(data.P ∪ data.Q))) :
    NeZero (primeResidueModuli (data.P ∪ data.Q) i) :=
  ⟨(primeResidueModuli_prime _ (fun p hp => data.prime ⟨p, hp⟩) i).ne_zero⟩

lemma ProhibitedPrimeFamily.residue_average_canonical {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (F : (∀ i, ZMod (primeResidueModuli (data.P ∪ data.Q) i)) → ℝ) :
    (data.residueLaw B hB).average
      (fun x => F (fun i => (x ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)).val)) =
      uniformAverage F := by
  unfold ProhibitedPrimeFamily.residueLaw
  rw [FiniteLaw.independent_average_reindex (Fintype.equivFin ↥(data.P ∪ data.Q)).symm]
  simp only [Equiv.symm_symm, Equiv.apply_symm_apply]
  exact uniformResidue_product_average B (primeResidueModuli (data.P ∪ data.Q))
    (fun i => (data.prime _).pos) (fun i => hB _ ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i).property) F

lemma ProhibitedPrimeFamily.canonical_origin {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (x : ↥(data.P ∪ data.Q) → Fin B) :
    (fun i => (data.residueOrigin x : ZMod (primeResidueModuli (data.P ∪ data.Q) i))) =
      (fun i => ((x ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)).val :
        ZMod (primeResidueModuli (data.P ∪ data.Q) i))) := by
  funext i
  exact data.residueOrigin_spec x ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)

end TwoPointCorrelations
end MBoundsPrimeCoordinates

section MBoundsUniformResidueTranslation
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def translateResidue (B p : ℕ) [NeZero p] (hpB : p ≤ B)
    (c : ℤ) (x : Fin B) : Fin B :=
  ⟨((x.val : ZMod p) + (c : ZMod p)).val, (ZMod.val_lt _).trans_le hpB⟩

lemma translateResidue_cast (B p : ℕ) [NeZero p] (hpB : p ≤ B)
    (c : ℤ) (x : Fin B) :
    ((translateResidue B p hpB c x).val : ZMod p) = (x.val : ZMod p) + (c : ZMod p) := by
  exact ZMod.natCast_zmod_val _

theorem uniformResidueLaw_translate (B p : ℕ) [NeZero p] (hp : 0 < p) (hpB : p ≤ B)
    (c : ℤ) (y : Fin B) :
    (uniformResidueLaw B p hp hpB).probability
      (fun x => translateResidue B p hpB c x = y) =
      (uniformResidueLaw B p hp hpB).weight y := by
  by_cases hy : y.val < p
  · have he (x : Fin B) : translateResidue B p hpB c x = y ↔
        (x.val : ZMod p) = (y.val : ZMod p) - (c : ZMod p) := by
      rw [eq_sub_iff_add_eq]
      constructor
      · intro hxy
        rw [← translateResidue_cast B p hpB c x, hxy]
      · intro hxy
        apply Fin.ext
        have hv := congrArg ZMod.val hxy
        simpa only [translateResidue, ZMod.val_natCast_of_lt hy] using hv
    have heq : (fun x => translateResidue B p hpB c x = y) =
        (fun x : Fin B => (x.val : ZMod p) = (y.val : ZMod p) - (c : ZMod p)) :=
      funext (fun x => propext (he x))
    rw [heq, uniformResidueLaw_mod_eq, uniformResidueLaw_weight B p hp hpB y hy]
  · have hn (x : Fin B) : translateResidue B p hpB c x ≠ y := by
      intro hxy
      have hx : (translateResidue B p hpB c x).val < p := ZMod.val_lt _
      exact hy (hxy ▸ hx)
    simp [FiniteLaw.probability, FiniteLaw.average, hn, uniformResidueLaw, hy]

theorem independent_residue_translate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) [∀ i, NeZero (p i)]
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B) (c : ℤ)
    (f : (ι → Fin B) → ℝ) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun x => f (fun i => translateResidue B (p i) (hpB i) c (x i))) =
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average f := by
  exact FiniteLaw.independent_average_map _ _ _
    (fun i y => uniformResidueLaw_translate B (p i) (hp i) (hpB i) c y) f

theorem ProhibitedPrimeFamily.residue_average_translate {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (f : ℤ → ℝ)
    (hf : ∀ n m, (∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) →
      f n = f m) (c : ℤ) :
    (data.residueLaw B hB).average (fun x => f (data.residueOrigin x + c)) =
      (data.residueLaw B hB).average (fun x => f (data.residueOrigin x)) := by
  let (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩
  let translate (x : ↥(data.P ∪ data.Q) → Fin B) (p : ↥(data.P ∪ data.Q)) :=
    translateResidue B p.val (hB _ p.property) c (x p)
  calc
    _ = (data.residueLaw B hB).average (fun x => f (data.residueOrigin (translate x))) := by
      apply congrArg (data.residueLaw B hB).average
      funext x
      apply hf
      intro p
      rw [Int.cast_add, data.residueOrigin_spec, data.residueOrigin_spec]
      exact (translateResidue_cast B p.val (hB _ p.property) c (x p)).symm
    _ = _ := independent_residue_translate B (fun p : ↥(data.P ∪ data.Q) => p.val)
      (fun p => (data.prime p).pos) (fun p => hB _ p.property) c
      (fun x => f (data.residueOrigin x))

end TwoPointCorrelations
end MBoundsUniformResidueTranslation

section MWalksProhibitedWordCircuit
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def prohibitedWordKeepCircuit (pairs : Finset (ℕ × ℕ)) (h s : ℕ)
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (ProhibitedInputs pairs h s)) → Fin n) :
    AC0Circuit n :=
  AC0Circuit.conjunction (fun r => ((prohibitedCircuit pairs h s).negate).relabel (index r))

lemma prohibitedWordKeepCircuit_eval (pairs : Finset (ℕ × ℕ)) (h s : ℕ)
    (hsq : ∀ dq ∈ pairs, Squarefree (dq.2 * dq.1))
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (ProhibitedInputs pairs h s)) → Fin n)
    (site : Fin R → ℤ) (x : BooleanCube n)
    (hx : ∀ r i, x (index r i) = prohibitedInputAt pairs h s (site r) i) :
    (prohibitedWordKeepCircuit pairs h s index).eval x = true ↔
      ∀ r, ¬ProhibitedSite h s (fun d q => (d, q) ∈ pairs) (site r) := by
  rw [prohibitedWordKeepCircuit, AC0Circuit.conjunction_eval]
  apply forall_congr'
  intro r
  rw [AC0Circuit.relabel_eval, AC0Circuit.negate_eval]
  have hb : (fun i => x (index r i)) = prohibitedInputAt pairs h s (site r) := funext (hx r)
  rw [hb, ne_eq, prohibitedCircuit_correct pairs h s (site r) hsq]

lemma prohibitedWordKeepCircuit_depth (pairs : Finset (ℕ × ℕ)) (h s : ℕ)
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (ProhibitedInputs pairs h s)) → Fin n) :
    (prohibitedWordKeepCircuit pairs h s index).depth ≤ 3 := by
  apply AC0Circuit.conjunction_depth (d := 2)
  intro r
  exact (AC0Circuit.relabel_depth _ _).trans
    ((AC0Circuit.negate_depth _).le.trans (prohibitedCircuit_depth pairs h s))

lemma prohibitedWordKeepCircuit_size (pairs : Finset (ℕ × ℕ)) (h s : ℕ)
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (ProhibitedInputs pairs h s)) → Fin n) :
    (prohibitedWordKeepCircuit pairs h s index).size ≤
      1 + R * (prohibitedCircuit pairs h s).size := by
  rw [prohibitedWordKeepCircuit, AC0Circuit.conjunction_size]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _r : Fin R, (prohibitedCircuit pairs h s).size := by
      apply sum_le_sum
      intro r _
      exact (AC0Circuit.relabel_size _ _).trans (AC0Circuit.negate_size _).le
    _ = _ := by simp

lemma prohibitedWordKeepCircuit_size_budget (pairs : Finset (ℕ × ℕ)) (h s M : ℕ)
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (ProhibitedInputs pairs h s)) → Fin n)
    (L : ℝ) (hL : 110 ≤ L) (hR : (R : ℝ) ≤ 4 * L) (hs : (s : ℝ) ≤ L)
    (hM : (M : ℝ) ≤ L ^ 2) (hpairs : (pairs.card : ℝ) ≤ Real.exp (101 * L))
    (hcap : ∀ dq ∈ pairs, (dq.2 * dq.1).primeFactors.card ≤ M) :
    ((prohibitedWordKeepCircuit pairs h s index).size : ℝ) ≤ Real.exp (L ^ 3) := by
  have hb := prohibitedCircuit_size_quadratic pairs h s M L hL hs hM hpairs hcap
  have hn : (0 : ℝ) ≤ (prohibitedCircuit pairs h s).size := Nat.cast_nonneg _
  have hraw : ((prohibitedWordKeepCircuit pairs h s index).size : ℝ) ≤
      1 + R * (prohibitedCircuit pairs h s).size := by
    exact_mod_cast prohibitedWordKeepCircuit_size pairs h s index
  have hE : (1 : ℝ) ≤ Real.exp (104 * L ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
  have hLexp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have h5 : (5 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hLp : 0 ≤ L := by linarith
  calc
    _ ≤ 1 + 4 * L * Real.exp (104 * L ^ 2) := by
      apply hraw.trans
      gcongr
    _ ≤ 5 * Real.exp L * Real.exp (104 * L ^ 2) := by nlinarith [Real.exp_pos L]
    _ ≤ Real.exp L * Real.exp L * Real.exp (104 * L ^ 2) := by gcongr
    _ = Real.exp (104 * L ^ 2 + 2 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (105 * L ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (show 0 ≤ L - 105 by linarith) (sq_nonneg L)]

lemma ProhibitedPrimeFamily.prohibited_input_mem {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ)
    (i : ProhibitedInputs data.pairs h s) : i.2.2.val ∈ data.P ∪ data.Q := by
  apply data.support_subset s i.1
  apply mem_biUnion.mpr
  refine ⟨(decodeStepWord i.1.val).get i.2.1, ?_, i.2.2.property⟩
  exact List.mem_toFinset.mpr (List.get_mem _ _)

noncomputable def ProhibitedPrimeFamily.prohibitedLiteral {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ)
    (i : Fin (Fintype.card (ProhibitedInputs data.pairs h s))) :
    ↥(data.P ∪ data.Q) × ℤ :=
  let v := (prohibitedInputIndex data.pairs h s).symm i
  (⟨v.2.2.val, data.prohibited_input_mem s v⟩,
    wordDisplacement h ((decodeStepWord v.1.val).take v.2.1.val))

lemma ProhibitedPrimeFamily.prohibitedLiteral_integer_input {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ) (a : ℤ)
    (i : Fin (Fintype.card (ProhibitedInputs data.pairs h s))) :
    residueCircuitInputs (primeResidueModuli (data.P ∪ data.Q))
      (primeLiteralCoordinate (data.P ∪ data.Q) (data.prohibitedLiteral s))
      (primeLiteralTest (data.P ∪ data.Q) (data.prohibitedLiteral s))
      (fun j => (a : ZMod (primeResidueModuli (data.P ∪ data.Q) j))) i =
      prohibitedInputAt data.pairs h s a i := by
  rw [primeLiteral_integer_input]
  rfl

end TwoPointCorrelations
end MWalksProhibitedWordCircuit

section MWalksTupleColumnWords
namespace TwoPointCorrelations

open Finset
open scoped Classical

private def cyclicIndex (R : ℕ) (hR : 0 < R) (t : ℕ) : Fin R :=
  ⟨t % R, Nat.mod_lt _ hR⟩

private lemma cyclicIndex_val {R : ℕ} (hR : 0 < R) (t : Fin R) :
    cyclicIndex R hR t.val = t := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt t.isLt

def columnTuple {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (i : Fin R) : ℕ := ∏ j, (w j i).val

def columnTupleWord {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ) :
    List SignedStep := List.ofFn (fun i => ⟨forward i, columnTuple w i, padding i⟩)

noncomputable def tupleColumnPattern {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) : ColumnWordPattern (P j) where
  length := R
  label t := w j (cyclicIndex R hR t)
  forward t := forward (cyclicIndex R hR t)
  padding t := padding (cyclicIndex R hR t)
  otherColumns t := ∏ l ∈ univ.erase j, (w l (cyclicIndex R hR t)).val

lemma tupleColumnPattern_label {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) (i : Fin R) :
    (tupleColumnPattern w hR forward padding j).label i.val = w j i := by
  simp only [tupleColumnPattern, cyclicIndex_val]

lemma columnTuple_split {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (i : Fin R) (j : Fin J) :
    (w j i).val * (∏ l ∈ univ.erase j, (w l i).val) = columnTuple w i := by
  exact mul_prod_erase univ (fun l => (w l i).val) (mem_univ j)

lemma tupleColumnPattern_step {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) (i : Fin R) :
    (tupleColumnPattern w hR forward padding j).step Subtype.val i.val =
      ⟨forward i, columnTuple w i, padding i⟩ := by
  simp only [ColumnWordPattern.step, tupleColumnPattern, cyclicIndex_val, columnTuple_split]

lemma tupleColumnPattern_word {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) :
    (tupleColumnPattern w hR forward padding j).word Subtype.val =
      columnTupleWord w forward padding := by
  unfold ColumnWordPattern.word columnTupleWord
  congr 1
  funext i
  exact tupleColumnPattern_step w hR forward padding j i

lemma tupleColumnPattern_not_dvd_other {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (hprime : ∀ l, ∀ p ∈ P l, p.Prime) (hdisjoint : ∀ l, l ≠ j → Disjoint (P j) (P l)) :
    ∀ p : P j, ∀ t < R,
      ¬p.val ∣ (tupleColumnPattern w hR forward padding j).otherColumns t := by
  intro p t _ hdiv
  have hp := hprime j p.val p.property
  change p.val ∣ ∏ l ∈ univ.erase j, (w l (cyclicIndex R hR t)).val at hdiv
  have hex := (hp.prime.dvd_finsetProd_iff (S := univ.erase j) (fun l => (w l (cyclicIndex R hR t)).val)).mp hdiv
  obtain ⟨l, hl, hpl⟩ := hex
  have hlne := (mem_erase.mp hl).1
  have hq : (w l (cyclicIndex R hR t)).val = p.val :=
    ((Nat.prime_dvd_prime_iff_eq hp (hprime l _ (w l _).property)).mp hpl).symm
  exact (disjoint_left.mp (hdisjoint l hlne)) p.property (hq ▸ (w l _).property)

end TwoPointCorrelations
end MWalksTupleColumnWords

section MBoundsActualPaddingProduct
namespace TwoPointCorrelations

open Finset

theorem paddingWordWeight_eq_prod_sites (Q : Finset ℕ)
    (weight : ℕ → ℤ → ℕ → ℝ) (next : ℕ → ℤ → ℕ → ℤ)
    {m : ℕ} (i : ℕ) (n : ℤ) (q : Fin m → Q) (site : Fin (m + 1) → ℤ)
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

lemma wordDisplacement_take_succ (h : ℕ) (word : List SignedStep) (t : ℕ) :
    wordDisplacement h (word.take (t + 1)) =
      wordDisplacement h (word.take t) + wordStepDisplacement h word t := by
  simp only [wordDisplacement_take, sum_range_succ]

theorem paddingWordWeight_eq_departure_product {Q : Finset ℕ} {m : ℕ}
    (h : ℕ) (step : Fin m → SignedStep) (q : Fin m → Q)
    (weight : ℕ → ℤ → ℕ → ℝ) (next : ℕ → ℤ → ℕ → ℤ) (n : ℤ)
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
    {P : Fin J → Finset ℕ} (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ)
    (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
    (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
    (h : ℕ) (n : ℤ) (w : ColumnPrimeAssignment J (2 * k) P)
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

end TwoPointCorrelations
end MBoundsActualPaddingProduct

section MWalksClosedWordPadding
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def retainedEdgeDeparture (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (h : ℕ) (t : SignedStep) (n : ℤ) : ℝ :=
  if t.padding ∈ Q ∧ eligible t t.padding ∧ (t.padding : ℤ) ∣ n ∧
      integerEdgeKeep Q u (eligible t) g L K (extra t) n ∧
      integerEdgeKeep Q u (eligible t) g L K (extra t) (n + t.displacement h)
  then L * u t.padding / (g n) ^ 2 else 0

lemma retainedEdgeDeparture_nonneg (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (h : ℕ) (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (t : SignedStep) (n : ℤ) :
    0 ≤ retainedEdgeDeparture Q u eligible g L K extra h t n := by
  unfold retainedEdgeDeparture
  split_ifs
  · exact div_nonneg (mul_nonneg hL (hu _)) (sq_nonneg _)
  · exact le_rfl

lemma retainedEdgeDeparture_le_atom (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (h : ℕ) (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (t : SignedStep) (n : ℤ) :
    retainedEdgeDeparture Q u eligible g L K extra h t n ≤
      retainedPaddingAtom Q u (eligible t) g L K (extra t) n t.padding := by
  unfold retainedEdgeDeparture
  split_ifs with ht
  · have hs : eligible t t.padding ∧ (t.padding : ℤ) ∣ n ∧
        integerEdgeKeep Q u (eligible t) g L K (extra t) n :=
      ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
    simp only [retainedPaddingAtom, ite_eq_left hs, le_refl]
  · exact retainedPaddingAtom_nonneg Q u (eligible t) g L K (extra t) n t.padding hL (hu _)

theorem closed_signed_word_factorization (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (center : SignedStep → ℤ → ℝ)
    (L K : ℝ) (extra : SignedStep → ℤ → Prop) (h : ℕ) (n : ℤ) (word : List SignedStep)
    (hg : ∀ n, g n ≠ 0)
    (hperiod : ∀ t, ∀ q ∈ Q, ∀ z, center t (z + (h * q * t.tuple : ℕ)) = center t z)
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

lemma scalarWalkProduct_nonneg (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (hw : ∀ t n, 0 ≤ weight t n) (n : ℤ) (word : List SignedStep) :
    0 ≤ scalarWalkProduct h weight n word := by
  induction word generalizing n with
  | nil => exact zero_le_one
  | cons t word ih => exact mul_nonneg (hw t n) (ih _)

lemma scalarWalkProduct_mono (h : ℕ) (a b : SignedStep → ℤ → ℝ)
    (ha : ∀ t n, 0 ≤ a t n) (hab : ∀ t n, a t n ≤ b t n)
    (n : ℤ) (word : List SignedStep) :
    scalarWalkProduct h a n word ≤ scalarWalkProduct h b n word := by
  induction word generalizing n with
  | nil => exact le_rfl
  | cons t word ih =>
      exact mul_le_mul (hab t n) (ih _) (scalarWalkProduct_nonneg h a ha _ _)
        ((ha t n).trans (hab t n))

theorem closed_word_padding_majorant (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (h : ℕ) (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (n : ℤ) (word : List SignedStep) :
    scalarWalkProduct h (retainedEdgeDeparture Q u eligible g L K extra h) n word ≤
      scalarWalkProduct h
        (fun t x => retainedPaddingAtom Q u (eligible t) g L K (extra t) x t.padding) n word :=
  scalarWalkProduct_mono h _ _ (retainedEdgeDeparture_nonneg Q u eligible g L K extra h hL hu)
    (retainedEdgeDeparture_le_atom Q u eligible g L K extra h hL hu) n word

theorem scalarWalkProduct_ofFn {m : ℕ} (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (step : Fin m → SignedStep) (n : ℤ) :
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

end TwoPointCorrelations
end MWalksClosedWordPadding

section MWalksTupleColumnCover
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def ColumnLowRank {α : Type*} [Fintype α] [DecidableEq α]
    (w : ColumnWordPattern α) (hn : 0 < w.length) (h : ℕ)
    (perfect : Finset (Fin w.length)) (cut : Fin w.length) (r : ℕ) : Prop :=
  ∀ S : Finset (EqualLabelPairs (fun i : perfect.erase cut => w.label i.val.val)), S.card = r →
    ¬LinearIndependent ℝ (pairFamily (labelPairVectors
      (fun i : perfect.erase cut => w.label i.val.val)
      (fun i => formalDeparture (columnNatLabel (fun i : Fin w.length => w.label i.val) hn)
        (fun t => (w.coefficient h t : ℝ)) i.val.val)) S)

theorem tuple_column_array_cover {J R : ℕ} (P : Fin J → Finset ℕ)
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    {h s r : ℕ} {supply : ℕ → ℕ → Prop} {x : ℤ} (hh : 0 < h) (hs : 0 < s)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hlit : ∀ i ∈ perfect, ((padding i : ℤ) * columnTuple w i) ∣
      x + wordDisplacement h ((columnTupleWord w forward padding).take i.val))
    (heligible : ∀ a ∈ columnTupleWord w forward padding, supply a.tuple a.padding)
    (hq : ∀ a ∈ columnTupleWord w forward padding, 0 < a.padding)
    (hsq : ∀ a ∈ columnTupleWord w forward padding, Squarefree a.tuple)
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
    have hv : Function.Injective (Subtype.val : P j → ℕ) := Subtype.val_injective
    have hp : ∀ p : P j, p.val.Prime := fun p => hprime j _ p.property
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

end TwoPointCorrelations
end MWalksTupleColumnCover

section MWalksTupleColumnResampling
namespace TwoPointCorrelations

open Finset
open scoped Classical

private def wordPosition (R : ℕ) (hR : 0 < R) (t : ℕ) : Fin R :=
  ⟨t % R, Nat.mod_lt _ hR⟩

private lemma wordPosition_val {R : ℕ} (hR : 0 < R) (i : Fin R) :
    wordPosition R hR i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

noncomputable def resampledTupleColumnPattern {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) :
    ColumnWordPattern (patternClasses (w j)) where
  length := R
  label t := patternCoordinate (w j) (wordPosition R hR t)
  forward t := forward (wordPosition R hR t)
  padding t := padding (wordPosition R hR t)
  otherColumns t := ∏ l ∈ univ.erase j, (w l (wordPosition R hR t)).val

lemma resampledTupleColumnPattern_word {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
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

theorem tuple_column_high_rank_sum {J R : ℕ} {P : Fin J → Finset ℕ}
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (F : Finset (Fin R → P j))
    (hpattern : ∀ v ∈ F, ∀ a b, v a = v b ↔ w j a = w j b)
    (h Q D B H : ℕ) (hP : ∀ p ∈ P j, p.Prime)
    (hV : 0 < primeHarmonicMass (P j)) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (left right : ρ → ℕ) (control : ρ → patternClasses (w j))
    (hl : ∀ i, left i ≤ R) (hr : ∀ i, right i ≤ R)
    (hind : LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture (resampledTupleColumnPattern w hR forward padding j).label
          (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℝ))
          (left i) -
        formalDeparture (resampledTupleColumnPattern w hR forward padding j).label
          (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℝ))
          (right i))
      (fun i => Pi.basisFun ℝ (patternClasses (w j)) (control i))))
    (base : (patternClasses (w j) → P j) → ℤ)
    (hlit : ∀ x, patternResample (w j) x ∈ F → ∀ i,
      ((x (control i)).val : ℤ) ∣ base x + wordDisplacement h
        ((columnTupleWord (Function.update w j (patternResample (w j) x)) forward padding).take (left i)))
    (hrit : ∀ x, patternResample (w j) x ∈ F → ∀ i,
      ((x (control i)).val : ℤ) ∣ base x + wordDisplacement h
        ((columnTupleWord (Function.update w j (patternResample (w j) x)) forward padding).take (right i))) :
    (∑ v ∈ F, ∏ p ∈ univ.image v, (p.val : ℝ)⁻¹) ≤
      primeHarmonicMass (P j) ^ (univ.image (w j)).card *
        Real.sqrt (((primeHarmonicMass (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ Fintype.card ρ) := by
  classical
  have hresample := same_pattern_resampled_sum (w j) F
    (fun p : P j => (p.val : ℝ)⁻¹) (fun p => by positivity)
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
        if patternResample (w j) x ∈ F then ∏ c, ((x c).val : ℝ)⁻¹ else 0 := by
      simpa [mul_ite] using hresample
    _ ≤ _ := by
      convert hrank using 1
      · apply sum_congr rfl
        intro x _
        split_ifs <;> rfl
      · rfl

end TwoPointCorrelations
end MWalksTupleColumnResampling

section MBoundsObservedColumnRank
namespace TwoPointCorrelations

open scoped Classical

lemma resampledTupleColumnPattern_label_map {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) :
    Subtype.val ∘ (resampledTupleColumnPattern w hR forward padding j).label =
      (tupleColumnPattern w hR forward padding j).label := rfl

lemma resampledTupleColumnPattern_coefficient {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) (h : ℕ) :
    (resampledTupleColumnPattern w hR forward padding j).coefficient h =
      (tupleColumnPattern w hR forward padding j).coefficient h := rfl

theorem tuple_column_observed_rank_iff {J R : ℕ} {P : Fin J → Finset ℕ}
    {ρ : Type*} (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) (h : ℕ)
    (left right : ρ → ℕ) (control : ρ → patternClasses (w j)) :
    LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture (resampledTupleColumnPattern w hR forward padding j).label
          (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℝ)) (left i) -
        formalDeparture (resampledTupleColumnPattern w hR forward padding j).label
          (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℝ)) (right i))
      (fun i => Pi.basisFun ℝ (patternClasses (w j)) (control i))) ↔
    LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture (tupleColumnPattern w hR forward padding j).label
          (fun t => ((tupleColumnPattern w hR forward padding j).coefficient h t : ℝ)) (left i) -
        formalDeparture (tupleColumnPattern w hR forward padding j).label
          (fun t => ((tupleColumnPattern w hR forward padding j).coefficient h t : ℝ)) (right i))
      (fun i => Pi.basisFun ℝ (P j) (control i).val)) := by
  have he := selected_rank_rename_iff
    (Subtype.val : patternClasses (w j) → P j) Subtype.val_injective
    (resampledTupleColumnPattern w hR forward padding j).label
    (fun t => ((resampledTupleColumnPattern w hR forward padding j).coefficient h t : ℝ))
    left right control
  simpa only [resampledTupleColumnPattern_label_map,
    resampledTupleColumnPattern_coefficient] using he

end TwoPointCorrelations
end MBoundsObservedColumnRank

section MWalksTupleOccurrences
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma tupleSlotLabel_occurrences {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (j : Fin J) (p : P j) :
    (labelOccurrences (tupleSlotLabel w) ⟨j, p⟩).card = (labelOccurrences (w j) p).card := by
  have he : labelOccurrences (tupleSlotLabel w) ⟨j, p⟩ =
      (labelOccurrences (w j) p).image (fun i => (i, j)) := by
    ext t
    rcases t with ⟨i, l⟩
    by_cases hl : l = j
    · subst l
      simp [labelOccurrences, tupleSlotLabel]
    · have hn : tupleSlotLabel w (i, l) ≠ ⟨j, p⟩ := by
        intro h
        exact hl (congrArg Sigma.fst h)
      simp [labelOccurrences, hn, Ne.symm hl]
  rw [he, card_image_of_injective]
  exact fun a b h => congrArg Prod.fst h

lemma tupleSlotLabel_singletons {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) :
    (singletonLabels (tupleSlotLabel w)).card = columnSingletonCount w := by
  simp only [singletonLabels, card_filter, Fintype.sum_sigma,
    tupleSlotLabel_occurrences, columnSingletonCount]

lemma tupleSlotLabel_image {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) :
    univ.image (tupleSlotLabel w) = univ.sigma (fun j => univ.image (w j)) := by
  ext z
  rcases z with ⟨j, p⟩
  simp only [mem_image, mem_univ, true_and, mem_sigma]
  constructor
  · rintro ⟨⟨i, l⟩, he⟩
    have hl : l = j := congrArg Sigma.fst he
    subst l
    exact ⟨i, by simpa only [tupleSlotLabel, Sigma.mk.inj_iff, heq_eq_eq, true_and] using he⟩
  · rintro ⟨i, hi⟩
    exact ⟨(i, j), by simp only [tupleSlotLabel, hi]⟩

lemma tupleSlotLabel_reciprocal {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) :
    (∏ c ∈ univ.image (tupleSlotLabel w), (c.2.val : ℝ)⁻¹) = columnReciprocalWeight w := by
  rw [tupleSlotLabel_image, prod_sigma]
  rfl

end TwoPointCorrelations
end MWalksTupleOccurrences

section MWalksTuplePerfectRows
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def perfectRows {ι : Type*} [Fintype ι] [DecidableEq ι] {R J : ℕ}
    (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J)) : Finset (Fin R) :=
  ((singletonSlots label ∪ U).image Prod.fst)ᶜ

theorem perfectRows_lit {ι : Type*} [Fintype ι] [DecidableEq ι] {R J : ℕ}
    (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J))
    (i : Fin R) (hi : i ∈ perfectRows label U) (j : Fin J) :
    (i, j) ∈ nonsingletonSlots label \ U := by
  have hnot : (i, j) ∉ singletonSlots label ∪ U := by
    intro h
    exact (mem_compl.mp hi) (mem_image.mpr ⟨(i, j), h, rfl⟩)
  have hs : label (i, j) ∉ singletonLabels label := by
    intro h
    exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hp : 0 < (labelOccurrences label (label (i, j))).card :=
    card_pos.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · simp only [singletonLabels, nonsingletonLabels, mem_filter, mem_univ, true_and] at hs ⊢
    omega
  · exact fun hu => hnot (mem_union_right _ hu)

theorem perfectRows_imperfect_le {ι : Type*} [Fintype ι] [DecidableEq ι] {R J : ℕ}
    (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J)) (cut : Fin R) :
    imperfectColumnCount ((perfectRows label U).erase cut) ≤
      (singletonLabels label).card + U.card + 1 := by
  apply (imperfectColumnCount_erase_le _ _).trans
  apply Nat.add_le_add_right
  rw [imperfectColumnCount_eq_card_compl, perfectRows, compl_compl]
  exact (card_image_le.trans (card_union_le _ _)).trans_eq
    (congrArg (· + U.card) (singleton_slot_count label))

theorem tuple_perfectRows_imperfect_le {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (U : Finset (Fin R × Fin J)) (cut : Fin R) :
    imperfectColumnCount ((perfectRows (tupleSlotLabel w) U).erase cut) ≤
      columnSingletonCount w + U.card + 1 := by
  simpa only [tupleSlotLabel_singletons] using
    perfectRows_imperfect_le (tupleSlotLabel w) U cut

theorem eventually_tuple_perfectRows_budget :
    ∀ᶠ L : ℝ in Filter.atTop, ∀ (J R : ℕ) (P : Fin J → Finset ℕ)
      (w : ColumnPrimeAssignment J R P) (U : Finset (Fin R × Fin J)) (cut : Fin R),
      (columnSingletonCount w : ℝ) ≤ L ^ (1 / 4 : ℝ) →
      (U.card : ℝ) ≤ L ^ (1 / 50 : ℝ) →
      (imperfectColumnCount ((perfectRows (tupleSlotLabel w) U).erase cut) : ℝ) ≤
        2 * L ^ (1 / 4 : ℝ) := by
  filter_upwards [eventually_imperfect_with_cut_bound] with L hL
  intro J R P w U cut hS hU
  exact hL _ _ _ (tuple_perfectRows_imperfect_le w U cut) hS hU

end TwoPointCorrelations
end MWalksTuplePerfectRows

section MBoundsAmbientLitOrigin
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem ambient_lit_common_origin {ι : Type*} [Fintype ι] [DecidableEq ι] {R J : ℕ}
    (B : ℕ) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hpB : ∀ i, p i ≤ B) (label : Fin R × Fin J → ι)
    (U : Finset (Fin R × Fin J)) (offset : Fin R → ℤ) (base : ι → Fin B)
    (hL : LitConsistent (nonsingletonSlots label \ U) label
      (fun t => forcedResidue B (p (label t)) (hprime _).pos (hpB _) (offset t.1))) :
    ∃ n : ℤ, ∀ i ∈ perfectRows label U, ∀ j, (p (label (i, j)) : ℤ) ∣ n + offset i := by
  obtain ⟨n, hn⟩ := lit_consistency_common_origin B p hprime hinj hpB
    (nonsingletonSlots label \ U) label (fun t => offset t.1) base hL
  exact ⟨n, fun i hi j => hn (i, j) (perfectRows_lit label U i hi j)⟩

theorem ambient_tuple_lit_origin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R J : ℕ} {P : Fin J → Finset ℕ} (w : ColumnPrimeAssignment J R P)
    (B : ℕ) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hpB : ∀ i, p i ≤ B) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val)
    (U : Finset (Fin R × Fin J)) (offset : Fin R → ℤ) (base : ι → Fin B)
    (perfect : Finset (Fin R)) (hperfect : perfect ⊆ perfectRows label U)
    (hL : LitConsistent (nonsingletonSlots label \ U) label
      (fun t => forcedResidue B (p (label t)) (hprime _).pos (hpB _) (offset t.1))) :
    ∃ n : ℤ, ∀ i ∈ perfect, ∀ j, ((w j i).val : ℤ) ∣ n + offset i := by
  obtain ⟨n, hn⟩ := ambient_lit_common_origin B p hprime hinj hpB label U offset base hL
  refine ⟨n, ?_⟩
  intro i hi j
  simpa only [hlabel] using hn i (hperfect hi) j

end TwoPointCorrelations
end MBoundsAmbientLitOrigin

section MWalksTupleLitOrigins
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem ambient_tuple_lit_origins {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {R J : ℕ} {P : Fin J → Finset ℕ} (F : Finset α)
    (w : α → ColumnPrimeAssignment J R P)
    (B : ℕ) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hpB : ∀ i, p i ≤ B) (label : α → Fin R × Fin J → ι)
    (hlabel : ∀ a ∈ F, ∀ i j, p (label a (i, j)) = (w a j i).val)
    (U : Finset (Fin R × Fin J)) (offset : α → Fin R → ℤ) (base : ι → Fin B)
    (perfect : Finset (Fin R)) (hperfect : ∀ a ∈ F, perfect ⊆ perfectRows (label a) U)
    (hL : ∀ a ∈ F, LitConsistent (nonsingletonSlots (label a) \ U) (label a)
      (fun t => forcedResidue B (p (label a t)) (hprime _).pos (hpB _) (offset a t.1))) :
    ∃ origin : α → ℤ, ∀ a ∈ F, ∀ i ∈ perfect, ∀ j,
      ((w a j i).val : ℤ) ∣ origin a + offset a i := by
  have he (a : α) : ∃ n : ℤ, a ∈ F → ∀ i ∈ perfect, ∀ j,
      ((w a j i).val : ℤ) ∣ n + offset a i := by
    by_cases ha : a ∈ F
    · obtain ⟨n, hn⟩ := ambient_tuple_lit_origin (w a) B p hprime hinj hpB (label a)
        (hlabel a ha) U (offset a) base perfect (hperfect a ha) (hL a ha)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose origin horigin using he
  exact ⟨origin, horigin⟩

end TwoPointCorrelations
end MWalksTupleLitOrigins

section MWalksTuplePrimeArithmetic
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma selectedPrimeValues_injective {J : ℕ} {P : Fin J → Finset ℕ}
    (x : (j : Fin J) → P j)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun j => (x j).val) := by
  intro j l he
  change (x j).val = (x l).val at he
  by_contra hne
  have hj : (x j).val ∈ P l := by rw [he]; exact (x l).property
  exact (disjoint_left.mp (hdisjoint j l (Ne.symm hne))) (x j).property hj

lemma columnTuple_primeFactors {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (columnTuple w i).primeFactors = univ.image (fun j => (w j i).val) := by
  exact familyTuple_primeFactors (fun _ p => p.val)
    (fun j p => hprime j _ p.property) (fun j => w j i)
    (selectedPrimeValues_injective (fun j => w j i) hdisjoint)

lemma columnTuple_primeFactors_card {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (columnTuple w i).primeFactors.card = J := by
  rw [columnTuple_primeFactors w i hprime hdisjoint,
    card_image_of_injective _ (selectedPrimeValues_injective (fun j => w j i) hdisjoint),
    card_univ, Fintype.card_fin]

lemma columnTuple_squarefree {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Squarefree (columnTuple w i) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro j _ l _ hne
    change IsRelPrime (w j i).val (w l i).val
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hprime j _ (w j i).property)
      (hprime l _ (w l i).property)).mpr
      (fun he => hne (selectedPrimeValues_injective (fun j => w j i) hdisjoint he))
  · intro j _
    exact (hprime j _ (w j i).property).squarefree

theorem primeTuple_injective {J : ℕ} {P : Fin J → Finset ℕ}
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun x : (j : Fin J) → P j => ∏ j, (x j).val) := by
  intro x y he
  change (∏ j, (x j).val) = (∏ j, (y j).val) at he
  funext j
  apply Subtype.ext
  have hp := hprime j _ (x j).property
  have hd : (x j).val ∣ ∏ l, (y l).val := by
    rw [← he]
    exact dvd_prod_of_mem (fun l => (x l).val) (mem_univ j)
  obtain ⟨l, _, hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun l => (y l).val)).mp hd
  have hv : (x j).val = (y l).val :=
    (Nat.prime_dvd_prime_iff_eq hp (hprime l _ (y l).property)).mp hdiv
  have hjl : j = l := by
    by_contra hne
    exact (disjoint_left.mp (hdisjoint j l (Ne.symm hne)))
      (x j).property (hv.symm ▸ (y l).property)
  subst l
  exact hv

end TwoPointCorrelations
end MWalksTuplePrimeArithmetic

section MBoundsPrimeTupleMass
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def primeTupleDivisors {J : ℕ} (P : Fin J → Finset ℕ) : Finset ℕ :=
  univ.image (fun x : (j : Fin J) → P j => ∏ j, (x j).val)

lemma primeTupleDivisors_mass {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (∑ d ∈ primeTupleDivisors P, 1 / (d : ℝ)) =
      ∏ j, ∑ p ∈ P j, 1 / (p : ℝ) := by
  rw [primeTupleDivisors, sum_image]
  · calc
      _ = ∑ x : (j : Fin J) → P j, ∏ j, 1 / ((x j).val : ℝ) := by
        apply sum_congr rfl
        intro x _
        simp only [Nat.cast_prod, one_div, prod_inv_distrib]
      _ = ∏ j, ∑ p : P j, 1 / (p.val : ℝ) :=
        (Fintype.prod_sum (fun j (p : P j) => 1 / (p.val : ℝ))).symm
      _ = _ := by
        apply prod_congr rfl
        intro j _
        exact sum_coe_sort (P j) (fun p : ℕ => 1 / (p : ℝ))
  · intro x _ y _ hxy
    exact primeTuple_injective hprime hdisjoint hxy

lemma centeredPrimeTuple_log_bound {E : Finset ℕ} {A W L : ℝ}
    (hA : 0 < A) (hW : 1 ≤ W) {J : ℕ} (hL : primeSupplyEndpoint A W J ≤ L)
    {d : ℕ} (hd : d ∈ primeTupleDivisors (fun j : Fin J => centeredPrimeSupply E A W j)) :
    0 < d ∧ Real.log d ≤ 2 * L := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hd
  constructor
  · exact prod_pos fun j _ => (centeredPrimeSupply_mem (x j).property).1.pos
  · exact (centeredPrimeSupply_tuple_log_bound hA hW hL
      (fun j => (x j).val) (fun j => (x j).property)).le

lemma centeredPrimeTuple_mass (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) :
    (∑ d ∈ primeTupleDivisors (fun j : Fin J => centeredPrimeSupply E A W j),
      1 / (d : ℝ)) =
      ∏ j : Fin J, ∑ p ∈ centeredPrimeSupply E A W j, 1 / (p : ℝ) := by
  apply primeTupleDivisors_mass
  · intro j p hp
    exact (centeredPrimeSupply_mem hp).1
  · intro j l hne
    exact centeredPrimeSupply_pairwise_disjoint E A W hA hW
      (fun he => hne (Fin.ext he.symm))

lemma primeTupleDivisors_mass_bounds {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (W : ℝ) (hW : 0 ≤ W)
    (hmass : ∀ j, W ≤ (∑ p ∈ P j, 1 / (p : ℝ)) ∧
      (∑ p ∈ P j, 1 / (p : ℝ)) ≤ 2 * W) :
    W ^ J ≤ (∑ d ∈ primeTupleDivisors P, 1 / (d : ℝ)) ∧
      (∑ d ∈ primeTupleDivisors P, 1 / (d : ℝ)) ≤ (2 * W) ^ J := by
  rw [primeTupleDivisors_mass P hprime hdisjoint]
  constructor
  · calc
      _ = ∏ _j : Fin J, W := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => hW) (fun j _ => (hmass j).1)
  · calc
      _ ≤ ∏ _j : Fin J, 2 * W := prod_le_prod₀
        (fun j _ => sum_nonneg (fun p _ => by positivity)) (fun j _ => (hmass j).2)
      _ = _ := by simp

theorem ModFiveThetaInput.eventually_primeTuple_bin_mass (hP : ModFiveThetaInput)
    (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ η : ℝ, 0 < η →
      let J := primeSupplyCount W L
      let P := fun j : Fin J => centeredPrimeSupply E (L ^ (199 / 200 : ℝ)) W j
      let V := ∏ j : Fin J, ∑ p ∈ P j, 1 / (p : ℝ)
      (1 / 2 : ℝ) * paddingTiltNormalizer (paddingPrimeSupply E L) * V ≤
          totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η ∧
        totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η ≤
          paddingTiltNormalizer (paddingPrimeSupply E L) * V := by
  filter_upwards [hP.eventually_totalPaddingBinMass E, eventually_ge_atTop (1 : ℝ)]
    with L hmass hL
  intro η hη
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hA : 0 < L ^ (199 / 200 : ℝ) := Real.rpow_pos_of_pos hLp _
  have hWp : 0 < W := zero_lt_one.trans_le hW
  have he := primeSupplyScale_endpoint W L hWp hL
  have hd := hmass (primeTupleDivisors
    (fun j : Fin (primeSupplyCount W L) => centeredPrimeSupply E (L ^ (199 / 200 : ℝ)) W j))
    η hη (fun d hd => centeredPrimeTuple_log_bound hA hW he hd)
  dsimp only
  rw [centeredPrimeTuple_mass E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)
    hA.le hWp.le] at hd
  exact hd

end TwoPointCorrelations
end MBoundsPrimeTupleMass

section MBoundsPrimeTuplePool
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def primeTuplePool {J : ℕ} (P : Fin J → Finset ℕ) : Finset ℕ :=
  univ.biUnion P

lemma mem_primeTuplePool {J : ℕ} {P : Fin J → Finset ℕ} {p : ℕ} :
    p ∈ primeTuplePool P ↔ ∃ j, p ∈ P j := by
  simp only [primeTuplePool, mem_biUnion, mem_univ, true_and]

lemma primeTuplePool_prime {J : ℕ} {P : Fin J → Finset ℕ}
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime) {p : ℕ} (hp : p ∈ primeTuplePool P) :
    p.Prime := by
  obtain ⟨j, hj⟩ := mem_primeTuplePool.mp hp
  exact hprime j p hj

lemma primeHarmonicMass_eq_sum (S : Finset ℕ) :
    primeHarmonicMass S = ∑ p ∈ S, 1 / (p : ℝ) := by
  unfold primeHarmonicMass
  simpa only [one_div] using sum_coe_sort S (fun p : ℕ => 1 / (p : ℝ))

lemma primeHarmonicMass_mono {S T : Finset ℕ} (hST : S ⊆ T) :
    primeHarmonicMass S ≤ primeHarmonicMass T := by
  rw [primeHarmonicMass_eq_sum, primeHarmonicMass_eq_sum]
  exact sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => by positivity)

lemma primeTuplePool_mass {J : ℕ} (P : Fin J → Finset ℕ)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    primeHarmonicMass (primeTuplePool P) = ∑ j, primeHarmonicMass (P j) := by
  simp only [primeHarmonicMass_eq_sum, primeTuplePool]
  apply sum_biUnion
  intro j _ l _ hne
  exact hdisjoint j l (Ne.symm hne)

lemma primeTupleDivisors_arithmetic {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    {d : ℕ} (hd : d ∈ primeTupleDivisors P) :
    Squarefree d ∧ d.primeFactors.card = J ∧ d.primeFactors ⊆ primeTuplePool P := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hd
  have hf : (∏ j, (x j).val).primeFactors = univ.image (fun j => (x j).val) :=
    familyTuple_primeFactors (fun j (p : P j) => p.val)
      (fun j p => hprime j _ p.property) x (selectedPrimeValues_injective x hdisjoint)
  refine ⟨?_, ?_, ?_⟩
  · exact columnTuple_squarefree (fun j (_ : Fin 1) => x j) 0 hprime hdisjoint
  · rw [hf, card_image_of_injective _ (selectedPrimeValues_injective x hdisjoint),
      card_univ, Fintype.card_fin]
  · rw [hf]
    intro p hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    exact mem_primeTuplePool.mpr ⟨j, (x j).property⟩

lemma retainedPrimeDivisor_squarefree (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    {q : ℕ} (hq : q ∈ retainedPrimeDivisors Q) : Squarefree q := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hq
  have hprime (p : ℕ) (hp : p ∈ U) := hQ p ((mem_powerset.mp hU) hp)
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp r hr hne
    change IsRelPrime p r
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hprime p hp) (hprime r hr)).mpr hne
  · intro p hp
    exact (hprime p hp).squarefree

noncomputable def boundedPaddingDivisors (Q : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (retainedPrimeDivisors Q).filter (fun q => q.primeFactors.card ≤ M)

noncomputable def primeFamilyPairs {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (M : ℕ) (eligible : ℕ → ℕ → Prop) : Finset (ℕ × ℕ) :=
  ((primeTupleDivisors P).product (boundedPaddingDivisors Q M)).filter
    (fun dq => eligible dq.1 dq.2)

lemma mem_primeFamilyPairs {J : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    {M : ℕ} {eligible : ℕ → ℕ → Prop} {dq : ℕ × ℕ} :
    dq ∈ primeFamilyPairs P Q M eligible ↔
      dq.1 ∈ primeTupleDivisors P ∧ dq.2 ∈ retainedPrimeDivisors Q ∧
        dq.2.primeFactors.card ≤ M ∧ eligible dq.1 dq.2 := by
  rcases dq with ⟨d, q⟩
  simp only [primeFamilyPairs, boundedPaddingDivisors, Finset.product_eq_sprod,
    mem_filter, Finset.mem_product]
  tauto

end TwoPointCorrelations
end MBoundsPrimeTuplePool

section MBoundsActualPrimeFamily
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def centeredPrimeBands (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (j : Fin J) : Finset ℕ := centeredPrimeSupply E A W j.val

noncomputable def centeredPrimePool (E : Finset ℕ) (A W : ℝ) (J : ℕ) : Finset ℕ :=
  primeTuplePool (centeredPrimeBands E A W J)

lemma centeredPrimeBands_prime (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (j : Fin J) (p : ℕ) (hp : p ∈ centeredPrimeBands E A W J j) : p.Prime :=
  (centeredPrimeSupply_mem hp).1

lemma centeredPrimeBands_disjoint (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (j l : Fin J) (hne : l ≠ j) :
    Disjoint (centeredPrimeBands E A W J j) (centeredPrimeBands E A W J l) :=
  centeredPrimeSupply_pairwise_disjoint E A W hA hW
    (fun he => hne (Fin.ext he.symm))

lemma centeredPrimePool_disjoint_padding (E : Finset ℕ) (A W L : ℝ) (J : ℕ) :
    Disjoint (centeredPrimePool E A W J) (paddingPrimeSupply E L) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨j, hj⟩ := mem_primeTuplePool.mp hp
  exact (disjoint_left.mp (centered_padding_disjoint E A W L j.val)) hj hq

noncomputable def actualProhibitedPrimeFamily (h J M : ℕ) (E : Finset ℕ)
    (A W L : ℝ) (eligible : ℕ → ℕ → Prop)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) : ProhibitedPrimeFamily h J M where
  P := centeredPrimePool E A W J
  Q := paddingPrimeSupply E L
  pairs := primeFamilyPairs (centeredPrimeBands E A W J) (paddingPrimeSupply E L) M eligible
  primeP p hp := primeTuplePool_prime (centeredPrimeBands_prime E A W J) hp
  primeQ _ hp := paddingPrimeSupply_prime hp
  disjoint := centeredPrimePool_disjoint_padding E A W L J
  excluded p hp := by
    obtain ⟨j, hj⟩ := mem_primeTuplePool.mp hp
    intro hph
    have hs := centeredPrimeSupply_mem hj
    exact hs.2.2.1 (hE p hs.1 hph)
  tuple_squarefree dq hdq :=
    (primeTupleDivisors_arithmetic _ (centeredPrimeBands_prime E A W J)
      (centeredPrimeBands_disjoint E A W J hA hW) (mem_primeFamilyPairs.mp hdq).1).1
  padding_squarefree dq hdq :=
    retainedPrimeDivisor_squarefree _ (fun _ hp => paddingPrimeSupply_prime hp)
      (mem_primeFamilyPairs.mp hdq).2.1
  tuple_card dq hdq :=
    (primeTupleDivisors_arithmetic _ (centeredPrimeBands_prime E A W J)
      (centeredPrimeBands_disjoint E A W J hA hW) (mem_primeFamilyPairs.mp hdq).1).2.1
  padding_card dq hdq := (mem_primeFamilyPairs.mp hdq).2.2.1
  tuple_pool dq hdq :=
    (primeTupleDivisors_arithmetic _ (centeredPrimeBands_prime E A W J)
      (centeredPrimeBands_disjoint E A W J hA hW) (mem_primeFamilyPairs.mp hdq).1).2.2
  padding_pool dq hdq :=
    retainedPrimeDivisor_factors _ (fun _ hp => paddingPrimeSupply_prime hp)
      (mem_primeFamilyPairs.mp hdq).2.1

lemma actualProhibitedPrimeFamily_pairs (h J M : ℕ) (E : Finset ℕ)
    (A W L : ℝ) (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (d q : ℕ) :
    (d, q) ∈ (actualProhibitedPrimeFamily h J M E A W L eligible hA hW hE).pairs ↔
      d ∈ primeTupleDivisors (centeredPrimeBands E A W J) ∧
        q ∈ retainedPrimeDivisors (paddingPrimeSupply E L) ∧
          q.primeFactors.card ≤ M ∧ eligible d q := mem_primeFamilyPairs

lemma centeredPrimeBand_subset_pool (E : Finset ℕ) (A W : ℝ) (J : ℕ) (j : Fin J) :
    centeredPrimeBands E A W J j ⊆ centeredPrimePool E A W J := by
  intro p hp
  exact mem_primeTuplePool.mpr ⟨j, hp⟩

lemma centeredPrimePool_bounds (E : Finset ℕ) (A W L : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hL : primeSupplyEndpoint A W J ≤ L)
    {p : ℕ} (hp : p ∈ centeredPrimePool E A W J) :
    Real.exp A < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp L := by
  obtain ⟨j, hj⟩ := mem_primeTuplePool.mp hp
  exact centeredPrimeSupply_global_bounds hA hW j.isLt hL hj

lemma paddingPrimeSupply_bounds (E : Finset ℕ) (L : ℝ) {p : ℕ}
    (hp : p ∈ paddingPrimeSupply E L) : (p : ℝ) ≤ Real.exp L :=
  modFivePrimesUpTo_le (Real.exp_pos _).le (Finset.mem_sdiff.mp hp).1

lemma actualProhibitedPrimeFamily_residue_bound (h J M : ℕ) (E : Finset ℕ)
    (A W L : ℝ) (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (hL : primeSupplyEndpoint A W J ≤ L)
    {p : ℕ}
    (hp : p ∈ (actualProhibitedPrimeFamily h J M E A W L eligible hA hW hE).P ∪
      (actualProhibitedPrimeFamily h J M E A W L eligible hA hW hE).Q) :
    p ≤ ⌊Real.exp L⌋₊ := by
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  rcases mem_union.mp hp with hp | hp
  · exact (centeredPrimePool_bounds E A W L J hA hW hL hp).2
  · exact paddingPrimeSupply_bounds E L hp

lemma centeredPrimePool_lower_nat (E : Finset ℕ) (A W L : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hL : primeSupplyEndpoint A W J ≤ L)
    {p : ℕ} (hp : p ∈ centeredPrimePool E A W J) : ⌈Real.exp A⌉₊ ≤ p :=
  Nat.ceil_le.mpr (centeredPrimePool_bounds E A W L J hA hW hL hp).1.le

lemma shiftPrimeFactors_cover {h : ℕ} (hh : h ≠ 0) :
    ∀ p, p.Prime → p ∣ h → p ∈ h.primeFactors :=
  fun _ hp hph => hp.mem_primeFactors hph hh

end TwoPointCorrelations
end MBoundsActualPrimeFamily

section MBoundsActualPrimeScale
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma centeredPrimePool_mass (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) :
    primeHarmonicMass (centeredPrimePool E A W J) =
      ∑ j : Fin J, primeHarmonicMass (centeredPrimeBands E A W J j) :=
  primeTuplePool_mass _ (centeredPrimeBands_disjoint E A W J hA hW)

lemma centeredPrimePool_mass_bounds (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hmass : ∀ j : Fin J,
      W ≤ primeHarmonicMass (centeredPrimeBands E A W J j) ∧
        primeHarmonicMass (centeredPrimeBands E A W J j) ≤ 2 * W) :
    (J : ℝ) * W ≤ primeHarmonicMass (centeredPrimePool E A W J) ∧
      primeHarmonicMass (centeredPrimePool E A W J) ≤ J * (2 * W) := by
  rw [centeredPrimePool_mass E A W J hA hW]
  constructor
  · calc
      _ = ∑ _j : Fin J, W := by simp
      _ ≤ _ := sum_le_sum (fun j _ => (hmass j).1)
  · calc
      _ ≤ ∑ _j : Fin J, 2 * W := sum_le_sum (fun j _ => (hmass j).2)
      _ = _ := by simp

lemma primeSupplyCount_mul_bound (W L : ℝ) (hW : 0 < W) (hL : 1 ≤ L) :
    (primeSupplyCount W L : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hj : (primeSupplyCount W L : ℝ) ≤
      ((1 / 200 : ℝ) * Real.log L) / (6 * W) := Nat.floor_le (by positivity)
  exact (le_div_iff₀ (by positivity : 0 < 6 * W)).mp hj

theorem ModFiveThetaInput.eventually_padding_pool_mass (hP : ModFiveThetaInput)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      primeHarmonicMass (paddingPrimeSupply E L) ≤ Real.log L := by
  obtain ⟨C, hC, hm⟩ := hP.padding_reciprocal_mass E
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.exp (4 * C))]
      with L hL hLC
  have hlog : 4 * C ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLC
  rw [primeHarmonicMass_eq_sum]
  linarith [hm L hL]

theorem ModFiveThetaInput.eventually_actual_pool_masses (hP : ModFiveThetaInput)
    (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      let A := L ^ (199 / 200 : ℝ)
      1 ≤ J ∧
      (∀ j : Fin J, 1 ≤ primeHarmonicMass (centeredPrimeBands E A W J j) ∧
        primeHarmonicMass (centeredPrimeBands E A W J j) ≤ 2 * W ∧
        primeHarmonicMass (centeredPrimeBands E A W J j) ≤ L ^ (2 : ℕ)) ∧
      1 ≤ primeHarmonicMass (centeredPrimePool E A W J) ∧
      primeHarmonicMass (centeredPrimePool E A W J) ≤ Real.log L / 600 ∧
      primeHarmonicMass (centeredPrimePool E A W J) ≤ L ^ (2 : ℕ) ∧
      primeHarmonicMass (paddingPrimeSupply E L) ≤ L ^ (2 : ℕ) := by
  filter_upwards [hP.eventually_actual_prime_supplies E W hW,
    hP.eventually_padding_pool_mass E, eventually_ge_atTop (1 : ℝ)] with L hs hq hL
  let J := primeSupplyCount W L
  let A := L ^ (199 / 200 : ℝ)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hA : 0 ≤ A := Real.rpow_nonneg hLp.le _
  have hWp : 0 < W := zero_lt_one.trans_le hW
  have hmass (j : Fin J) :
      W ≤ primeHarmonicMass (centeredPrimeBands E A W J j) ∧
        primeHarmonicMass (centeredPrimeBands E A W J j) ≤ 2 * W := by
    simpa only [primeHarmonicMass_eq_sum, centeredPrimeBands, A] using (hs.2.2 j.val).2
  have hp := centeredPrimePool_mass_bounds E A W J hA hWp.le hmass
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hs.1
  have hpoolone : 1 ≤ primeHarmonicMass (centeredPrimePool E A W J) := by
    have hprod : 1 ≤ (J : ℝ) * W := hW.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hj hWp.le)
    exact hprod.trans hp.1
  have hpoollog : primeHarmonicMass (centeredPrimePool E A W J) ≤ Real.log L / 600 := by
    have hb := primeSupplyCount_mul_bound W L hWp hL
    change (J : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L at hb
    nlinarith [hp.2]
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos hLp).trans (by linarith)
  have hLsq : L ≤ L ^ (2 : ℕ) := by nlinarith
  have hpoolpoly : primeHarmonicMass (centeredPrimePool E A W J) ≤ L ^ (2 : ℕ) := by
    have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL
    exact hpoollog.trans ((by linarith : Real.log L / 600 ≤ Real.log L).trans
      (hlog.trans hLsq))
  refine ⟨hs.1, ?_, hpoolone, hpoollog, hpoolpoly, hq.trans (hlog.trans hLsq)⟩
  intro j
  refine ⟨hW.trans (hmass j).1, (hmass j).2, ?_⟩
  exact (primeHarmonicMass_mono (centeredPrimeBand_subset_pool E A W J j)).trans hpoolpoly

lemma centeredPrimeTuple_upper (E : Finset ℕ) (A W L : ℝ) (J : ℕ)
    (hA : 0 < A) (hW : 1 ≤ W) (hL : primeSupplyEndpoint A W J ≤ L)
    {d : ℕ} (hd : d ∈ primeTupleDivisors (centeredPrimeBands E A W J)) :
    d ≤ ⌊Real.exp (2 * L)⌋₊ := by
  have hb := centeredPrimeTuple_log_bound hA hW hL hd
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hb.1
  simpa only [Real.exp_log hdpos] using Real.exp_le_exp.mpr hb.2

lemma centeredPrimeTuple_complement_upper (E : Finset ℕ) (A W L : ℝ) (J : ℕ)
    (hA : 0 < A) (hW : 1 ≤ W) (hL : primeSupplyEndpoint A W J ≤ L)
    (x : (j : Fin J) → centeredPrimeBands E A W J j) (j : Fin J) :
    (∏ i ∈ univ.erase j, (x i).val) ≤ ⌊Real.exp (2 * L)⌋₊ := by
  apply le_trans _ (centeredPrimeTuple_upper E A W L J hA hW hL
    (mem_image.mpr ⟨x, mem_univ _, rfl⟩))
  exact Nat.le_of_dvd (prod_pos (fun i _ => (centeredPrimeSupply_mem (x i).property).1.pos))
    (prod_dvd_prod_of_subset (univ.erase j) univ (fun i => (x i).val) (erase_subset _ _))

lemma paddingPairEligible_padding_upper {L η : ℝ} {d q : ℕ}
    (hη : 0 < η) (hηone : η ≤ 1) (hd : 0 < d)
    (he : PaddingPairEligible L η d q) : q ≤ ⌊Real.exp (100 * L + 1)⌋₊ := by
  by_cases hq : q = 0
  · simp [hq]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  let j := paddingBin η 0 (Real.log (d * q : ℕ))
  have hj := (mem_paddingBinIndices_iff L η j hη).mp he.2
  have hx := (paddingBin_eq_iff η 0 (Real.log (d * q : ℕ)) j hη).mp rfl
  simp only [add_zero] at hx
  have hxupper : Real.log (d * q : ℕ) ≤ 100 * L + 1 := by
    nlinarith [hj.2, hx.2]
  have hqlog : Real.log q ≤ Real.log (d * q : ℕ) := by
    rw [Nat.cast_mul, Real.log_mul hd0 hq0]
    linarith [log_nat_nonneg d]
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  have hqp : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  simpa only [Real.exp_log hqp] using Real.exp_le_exp.mpr (hqlog.trans hxupper)

lemma actualProhibitedPrimeFamily_padding_upper (h J M : ℕ) (E : Finset ℕ)
    (A W L η : ℝ) (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (hη : 0 < η) (hηone : η ≤ 1)
    (he : ∀ d q, eligible d q → PaddingPairEligible L η d q)
    {dq : ℕ × ℕ}
    (hdq : dq ∈ (actualProhibitedPrimeFamily h J M E A W L eligible hA hW hE).pairs) :
    dq.2 ≤ ⌊Real.exp (100 * L + 1)⌋₊ := by
  have hm := (actualProhibitedPrimeFamily_pairs h J M E A W L eligible hA hW hE
    dq.1 dq.2).mp hdq
  have hs := (actualProhibitedPrimeFamily h J M E A W L eligible hA hW hE).tuple_squarefree dq hdq
  exact paddingPairEligible_padding_upper hη hηone (Nat.pos_of_ne_zero hs.ne_zero)
    (he dq.1 dq.2 hm.2.2.2)

end TwoPointCorrelations
end MBoundsActualPrimeScale

section MBoundsPrimeBlockDimension
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma primeTuple_card_le {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (Dmax : ℕ)
    (hmax : ∀ d : (j : Fin J) → P j, (∏ j, (d j).val) ≤ Dmax) :
    Fintype.card ((j : Fin J) → P j) ≤ Dmax := by
  have hp (d : (j : Fin J) → P j) : 0 < ∏ j, (d j).val :=
    prod_pos (fun j _ => (hprime j _ (d j).property).pos)
  let f : ((j : Fin J) → P j) → Fin Dmax := fun d =>
    ⟨(∏ j, (d j).val) - 1, by have := hmax d; have := hp d; omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply primeTuple_injective hprime hdisjoint
    have he := congrArg Fin.val hab
    have ha := hp a
    have hb := hp b
    change (∏ j, (a j).val) - 1 = (∏ j, (b j).val) - 1 at he
    change (∏ j, (a j).val) = (∏ j, (b j).val)
    omega
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

theorem actual_prime_block_dimension (E : Finset ℕ) (W L : ℝ)
    (hW : 1 ≤ W) (hL : 1 ≤ L) :
    let J := primeSupplyCount W L
    let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
    (Fintype.card (((j : Fin J) → P j) × Fin ⌈Real.exp (103 * L)⌉₊) : ℝ) ≤
      Real.exp (106 * L) := by
  dsimp only
  let J := primeSupplyCount W L
  let A := L ^ (199 / 200 : ℝ)
  let P := centeredPrimeBands E A W J
  have hA : 0 < A := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hend : primeSupplyEndpoint A W J ≤ L :=
    primeSupplyScale_endpoint W L (zero_lt_one.trans_le hW) hL
  have hd : Fintype.card ((j : Fin J) → P j) ≤ ⌊Real.exp (2 * L)⌋₊ := by
    apply primeTuple_card_le P (centeredPrimeBands_prime E A W J)
      (centeredPrimeBands_disjoint E A W J hA.le (zero_le_one.trans hW))
    intro d
    exact centeredPrimeTuple_upper E A W L J hA hW hend (mem_image.mpr ⟨d, mem_univ _, rfl⟩)
  have hdc : (Fintype.card ((j : Fin J) → P j) : ℝ) ≤ (⌊Real.exp (2 * L)⌋₊ : ℝ) := by
    exact_mod_cast hd
  have hd' : (Fintype.card ((j : Fin J) → P j) : ℝ) ≤ Real.exp (2 * L) :=
    hdc.trans (Nat.floor_le (Real.exp_pos _).le)
  have hm : (⌈Real.exp (103 * L)⌉₊ : ℝ) ≤ 2 * Real.exp (103 * L) := by
    have he := Real.one_le_exp (show 0 ≤ 103 * L by linarith)
    have hc : (⌈Real.exp (103 * L)⌉₊ : ℝ) ≤ Real.exp (103 * L) + 1 :=
      (Nat.ceil_lt_add_one (show 0 ≤ Real.exp (103 * L) from (Real.exp_pos _).le)).le
    linarith
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  calc
    _ ≤ Real.exp (2 * L) * (2 * Real.exp (103 * L)) :=
      mul_le_mul hd' hm (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = 2 * (Real.exp (2 * L) * Real.exp (103 * L)) := by ring
    _ = 2 * Real.exp (105 * L) := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp L * Real.exp (105 * L) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp L]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end TwoPointCorrelations
end MBoundsPrimeBlockDimension

end DyadicChowlaOai007
