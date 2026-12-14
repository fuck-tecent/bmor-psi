import Conjectures.Erdos.P943.Part036

-- Arithmetic work from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Adapted to 4.36.0, using parts of the port at goldbach-proofs 4c30c74f242f249bc362662202547678ec81e5d3.
-- Short intervals application by Peilin Liu with OpenAI Codex.
-- Apache License, Version 2.0. Full sources and credits appear in P943.

-- From the 4.36.0 mathematical port, Part012Fermion.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.Transcendence.Shared.Compound
section

noncomputable section

/- Begin excerpt. -/

namespace OAI.NumberTheory.Transcendence.CauchyBinet

open Matrix Polynomial

variable {R m n : Type*} [CommRing R]
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem coeff_det_one_add_X_smul_card (M : Matrix n n R) :
    (Matrix.det (1 + (X : R[X]) • M.map C)).coeff (Fintype.card n) = M.det := by
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  have hsets : (Finset.univ : Finset n).powersetCard (Fintype.card n) =
      {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_singleton]
    exact Finset.card_eq_iff_eq_univ s
  rw [hsets, Finset.sum_singleton]
  let e : (Finset.univ : Finset n) ≃ n :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Matrix.det_submatrix_equiv_self e M

theorem det_one_add_X_mul_comm (A : Matrix n m R) (B : Matrix m n R) :
    Matrix.det (1 + (X : R[X]) • (A * B).map C) =
      Matrix.det (1 + (X : R[X]) • (B * A).map C) := by
  simpa only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul] using
    Matrix.det_one_add_mul_comm ((X : R[X]) • A.map C) (B.map C)

theorem det_mul_eq_sum_principal_minors (A : Matrix n m R) (B : Matrix m n R) :
    Matrix.det (A * B) =
      ∑ s ∈ (Finset.univ : Finset m).powersetCard (Fintype.card n),
        Matrix.det ((B * A).submatrix (Subtype.val : s → m) (Subtype.val : s → m)) := by
  rw [← coeff_det_one_add_X_smul_card (A * B), det_one_add_X_mul_comm A B,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors]

end OAI.NumberTheory.Transcendence.CauchyBinet

/- End excerpt. -/

section

open Set (powersetCard)

variable {m n p R S : Type*} {k l : ℕ}

namespace OAI.NumberTheory.Transcendence

/-  Fixed enumeration, as an equivalence with the subtype. -/
def enumSubEquiv (I : powersetCard m k) : Fin k ≃ (I.val : Finset m) :=
  Fintype.equivOfCardEq (by simp)

/-  Fixed enumeration. -/
def enumSub (I : powersetCard m k) : Fin k ↪ m :=
  (enumSubEquiv I).toEmbedding.trans (Function.Embedding.subtype _)

@[simp]
theorem coe_enumSubEquiv (I : powersetCard m k) (i : Fin k) :
    (enumSubEquiv I i : m) = enumSub I i :=
  rfl

theorem enumSub_mem (I : powersetCard m k) (i : Fin k) :
    enumSub I i ∈ I :=
  (enumSubEquiv I i).property

@[simp]
theorem range_enumSub (I : powersetCard m k) : Set.range (enumSub I) = I := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact enumSub_mem I i
  · intro hx
    refine ⟨(enumSubEquiv I).symm ⟨x, hx⟩, ?_⟩
    rw [← coe_enumSubEquiv, Equiv.apply_symm_apply]

theorem prod_enumSub {M : Type*} [CommMonoid M] (I : powersetCard m k) (f : m → M) :
    ∏ i, f (enumSub I i) = ∏ x ∈ I.val, f x := by
  exact ((enumSubEquiv I).prod_comp (fun x => f x.val)).trans (Finset.prod_coe_sort _ _)

theorem sum_enumSub {M : Type*} [AddCommMonoid M] (I : powersetCard m k) (f : m → M) :
    ∑ i, f (enumSub I i) = ∑ x ∈ I.val, f x := by
  exact ((enumSubEquiv I).sum_comp (fun x => f x.val)).trans (Finset.sum_coe_sort _ _)

end OAI.NumberTheory.Transcendence

namespace Matrix

open OAI.NumberTheory.Transcendence

variable [CommRing R]

theorem cauchyBinet [Fintype m] (A : Matrix (Fin k) m R) (B : Matrix m (Fin k) R) :
    (A * B).det = ∑ I : powersetCard m k,
      (A.submatrix id (enumSub I)).det * (B.submatrix (enumSub I) id).det := by
  classical
  rw [CauchyBinet.det_mul_eq_sum_principal_minors, Fintype.card_fin]
  symm
  refine Finset.sum_bij (fun I _ => I.val) (by simp)
    (fun _ _ _ _ => Subtype.ext) ?_ ?_
  · intro s hs
    exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩
  · intro I _
    rw [mul_comm, ← det_mul,
      ← det_submatrix_equiv_self (enumSubEquiv I) ((B * A).submatrix _ _)]
    rfl

/-  Matrix of minors, indexed by `k`-element subsets with fixed enumerations `enumSub`. -/
def compound (k : ℕ) (A : Matrix m n R) :
    Matrix (powersetCard m k) (powersetCard n k) R :=
  .of fun I J => (A.submatrix (enumSub I) (enumSub J)).det

theorem compound_apply (A : Matrix m n R)
    (I : powersetCard m k) (J : powersetCard n k) :
    A.compound k I J = (A.submatrix (enumSub I) (enumSub J)).det :=
  rfl

theorem compound_mul [Fintype n] (k : ℕ) (A : Matrix m n R) (B : Matrix n p R) :
    (A * B).compound k = A.compound k * B.compound k := by
  ext I J
  exact cauchyBinet (A.submatrix (enumSub I) id) (B.submatrix id (enumSub J))

theorem compound_transpose (k : ℕ) (A : Matrix m n R) :
    A.transpose.compound k = (A.compound k).transpose := by
  ext I J
  exact det_transpose _

theorem compound_map [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (k : ℕ) (A : Matrix m n R) (f : F) :
    (A.map f).compound k = (A.compound k).map f := by
  ext I J
  exact ((f : R →+* S).map_det (A.submatrix _ _)).symm

theorem compound_diagonal [DecidableEq m] (k : ℕ) (d : m → R) :
    (diagonal d).compound k =
      diagonal (fun I => ∏ x ∈ I.val, d x) := by
  ext I J
  rw [compound_apply]
  by_cases h : I = J
  · subst J
    rw [diagonal_apply_eq, submatrix_diagonal d _ (enumSub I).injective, det_diagonal]
    exact prod_enumSub I d
  · rw [diagonal_apply_ne _ h]
    obtain ⟨x, hx, hx'⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne I J).mp h
    obtain ⟨i, rfl⟩ : x ∈ Set.range (enumSub I) := range_enumSub I ▸ hx
    apply det_eq_zero_of_row_eq_zero i
    intro j
    exact diagonal_apply_ne _ (fun he => hx' (he.symm ▸ enumSub_mem J j))

@[simp]
theorem compound_one [DecidableEq m] (k : ℕ) :
    (1 : Matrix m m R).compound k = 1 := by
  simpa using compound_diagonal k (1 : m → R)

section square

variable [DecidableEq m] [Fintype m] {A : Matrix m m R}

theorem compound_isUnit (k : ℕ) (hA : IsUnit A) : IsUnit (A.compound k) := by
  apply IsUnit.of_mul_eq_one (A⁻¹.compound k)
  rw [← compound_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA), compound_one]

theorem compound_isUnit_det (k : ℕ) (hA : IsUnit A.det) : IsUnit (A.compound k).det :=
  (isUnit_iff_isUnit_det _).mp (compound_isUnit k ((isUnit_iff_isUnit_det _).mpr hA))

theorem compound_inv (k : ℕ) (hA : IsUnit A.det) :
    (A⁻¹).compound k = (A.compound k)⁻¹ := by
  symm
  apply inv_eq_right_inv
  rw [← compound_mul, mul_nonsing_inv _ hA, compound_one]

end square

/-! ## Jacobi -/

theorem jacobi_blocks [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]
    (A B : Matrix (m ⊕ n) (m ⊕ n) R) (h : A * B = 1) :
    A.det * B.toBlocks₁₁.det = A.toBlocks₂₂.det := by
  rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B,
    fromBlocks_multiply, ← fromBlocks_one] at h
  have eq :
      A * fromBlocks B.toBlocks₁₁ 0 B.toBlocks₂₁ (1 : Matrix n n R) =
        fromBlocks (1 : Matrix m m R) A.toBlocks₁₂ 0 A.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks A, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, zero_add]
    congr 1
    · exact congrArg toBlocks₁₁ h
    · exact congrArg toBlocks₂₁ h
  apply_fun det at eq
  simpa only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, mul_one, one_mul]
    using eq

section Jacobi

variable [DecidableEq m] [Fintype m] (h : l + k = Fintype.card m)

def enumSubCompl (h : l + k = Fintype.card m)
    (I : powersetCard m k) : (Fin k ⊕ Fin l) ≃ m :=
  (Equiv.sumCongr (enumSubEquiv I)
      ((enumSubEquiv (Set.powersetCard.compl h I)).trans
        (Equiv.subtypeEquivRight fun _ => Set.powersetCard.mem_compl))).trans
    (Equiv.sumCompl (fun x => x ∈ I.val))

theorem det_submatrix_equivs [DecidableEq n] [Fintype n] (r c : n ≃ m)
    (A : Matrix m m R) :
    (A.submatrix r c).det = (Equiv.Perm.sign (c.symm.trans r) : ℤ) * A.det := by
  rw [← det_permute, ← det_submatrix_equiv_self c (A.submatrix _ id)]
  congr 1
  ext
  simp

/-  Jacobi's complementary minor identity. -/
theorem compound_inv_apply {A : Matrix m m R} (hA : IsUnit A.det)
    (I J : powersetCard m k) :
    (Equiv.Perm.sign ((enumSubCompl h I).symm.trans (enumSubCompl h J)) : ℤ) * A.det *
        (A⁻¹).compound k I J =
      A.compound l (Set.powersetCard.compl h J) (Set.powersetCard.compl h I) := by
  rw [← det_submatrix_equivs]
  exact jacobi_blocks _ ((A⁻¹).submatrix (enumSubCompl h I) (enumSubCompl h J)) (by
    rw [submatrix_mul_equiv, mul_nonsing_inv A hA, submatrix_one _ (enumSubCompl h J).injective])

end Jacobi

/-! ## Compound matrix action as quotient of tensor power -/

theorem det_mul_expand_cols [Fintype n] [DecidableEq m] [Fintype m]
    (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ x : m → n, (A.submatrix id x).det * ∏ i, B (x i) i := by
  simp only [det_apply', Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum,
    Finset.sum_mul, submatrix_apply, id_eq, mul_assoc]
  rw [Finset.sum_comm]

section exteriorQuot

/-  Quotient matrix from tensor power: project a tensor of basis vectors to
the wedge (whose coordinates are signed minors of the identity). -/
def exteriorQuot (m : Type*) (k : ℕ) (R : Type*) [DecidableEq m] [CommRing R] :
    Matrix (powersetCard m k) (Fin k → m) R :=
  .of fun I x => ((1 : Matrix m m R).submatrix (enumSub I) x).det

variable [DecidableEq m]

theorem exteriorQuot_map [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) :
    (exteriorQuot m k R).map f = exteriorQuot m k S := by
  ext I x
  have e : (1 : Matrix m m R).map f = 1 :=
    Matrix.map_one _ (map_zero f) (map_one f)
  simp only [exteriorQuot, map_apply, of_apply]
  rw [← e]
  exact (f : R →+* S).map_det _

variable [Fintype m]

theorem exteriorQuot_right_inv :
    ∃ Q : Matrix (Fin k → m) (powersetCard m k) R, exteriorQuot m k R * Q = 1 := by
  refine ⟨(1 : Matrix (Fin k → m) (Fin k → m) R).submatrix (Equiv.refl _) (fun I => enumSub I), ?_⟩
  rw [Matrix.mul_submatrix_one]
  exact compound_one k

theorem exteriorQuot_surjective : Function.Surjective (exteriorQuot m k R).mulVec := by
  obtain ⟨Q, h⟩ := exteriorQuot_right_inv (m := m) (k := k) (R := R)
  exact fun x => ⟨Q.mulVec x, by rw [mulVec_mulVec, h, one_mulVec]⟩

theorem compound_times_exteriorQuot [Fintype n] [DecidableEq n] (k : ℕ) (A : Matrix m n R) :
    A.compound k * exteriorQuot n k R =
      exteriorQuot m k R * of (fun x y => ∏ i, A (x i) (y i)) := by
  ext I y
  calc
    _ = ((A * (1 : Matrix n n R)).submatrix (enumSub I) y).det :=
      (cauchyBinet (A.submatrix (enumSub I) id) ((1 : Matrix n n R).submatrix id y)).symm
    _ = (((1 : Matrix m m R) * A).submatrix (enumSub I) y).det := by rw [Matrix.mul_one, Matrix.one_mul]
    _ = _ := det_mul_expand_cols ((1 : Matrix m m R).submatrix (enumSub I) id) (A.submatrix id y)

end exteriorQuot

/-! ## Graded matrices -/

/-  If nonzero entries of `A` respect weights, then so do nonzero
entries of `A.compound k` (with induced weights). -/
theorem compound_weight_eq {W : Type*} [AddCommMonoid W]
    {w : m → W} {v : n → W} {A : Matrix m n R}
    (h : ∀ i j, A i j ≠ 0 → w i = v j)
    (I : powersetCard m k) (J : powersetCard n k) (hne : A.compound k I J ≠ 0) :
    ∑ x ∈ I.val, w x = ∑ y ∈ J.val, v y := by
  rw [compound_apply, det_apply'] at hne
  obtain ⟨σ, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [← sum_enumSub I, ← sum_enumSub J, ← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro i hi
  apply h
  intro he
  apply hs
  rw [Finset.prod_eq_zero hi he, mul_zero]

end Matrix

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
section

/-! # State labels, fields, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Fermion/Fermion

/-! # The energy grading of integral fermionic states -/

namespace Fermion

open Finset

abbrev State := Finset ℕ

/-  Twice the fermionic energy; each occupied mode `i` costs `2*i+1`. -/
def weight (S : State) : ℕ := ∑ i ∈ S, (2*i + 1)

theorem mode_lt_weight {S : State} {i : ℕ} (hi : i ∈ S) : i < weight S := by
  have h := Finset.single_le_sum (f := fun j : ℕ ↦ 2*j+1) (fun _ _ ↦ Nat.zero_le _) hi
  unfold weight
  omega

theorem card_le_weight (S : State) : S.card ≤ weight S := by
  simpa only [weight, sum_const, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := S) (f := fun _ : ℕ ↦ 1) (g := fun j ↦ 2*j+1)
      (fun i _ ↦ by omega)

/-  The finite list of all states below an integer bound on doubled energy.
A negative bound gives the empty list. -/
def states (B : ℤ) : Finset State := ((range B.toNat).powerset).filter (fun S ↦ (weight S : ℤ) ≤ B)

@[simp] theorem mem_states {S : State} {B : ℤ} : S ∈ states B ↔ (weight S : ℤ) ≤ B := by
  simp only [states, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h i hi
  apply mem_range.mpr
  exact (mode_lt_weight hi).trans_le (by omega)

abbrev Label (H : ℕ) := ↥((states H).erase ∅)

@[simp] theorem empty_mem_states_nat (H : ℕ) : ∅ ∈ states (H : ℤ) := by
  simp [weight]

theorem label_nonempty {H : ℕ} (i : Label H) : i.val.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase i.property)

theorem label_weight_le {H : ℕ} (i : Label H) : weight i.val ≤ H := by
  have h := mem_states.mp (Finset.mem_of_mem_erase i.property)
  exact_mod_cast h

theorem card_label (H : ℕ) : Fintype.card (Label H) = (states H).card - 1 := by
  simp [Label, Finset.card_erase_of_mem (empty_mem_states_nat H)]

end Fermion

end

section -- Fermion/FermionFactor

/-!
# Factoring the coefficients of the integral crossing identity

The two orders of the field product factor through different energy cutoffs.
A shared index records the cardinality and doubled energy of the second block,
the multiplier monomial, and the intermediate state. This gives an explicit
cubic polynomial overhead.
-/

noncomputable section
namespace Fermion

open Finset
open scoped BigOperators Classical

abbrev ModeMatrix := State → ℤ → State → State → ℤ

def order (w v : ℕ) := (w+v)/2 - 1

def multiplier (L a : ℕ) : ℤ := (-1)^a * (L.choose a : ℤ)

abbrev PlusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H+2*s))
abbrev MinusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H-2*s))

/-  The integral coefficient of the field supercommutator, with both sums
over their allowed intermediate energies. The multiplier vanishes for `a>L`. -/
def CoefficientIdentity (C : State → State → ℤ) (Y : ModeMatrix) : Prop :=
  ∀ (H E : ℕ) (s : ℤ) (i j : Label H) (_ : i.val.card = j.val.card)
    (α β : ↥(states (E : ℤ))),
    let L := order (weight i.val) (weight j.val)
    C i.val j.val * (if α = β then 1 else 0) =
      ∑ a : Fin (H+1), multiplier L a *
        ((∑ k : PlusStates H E s,
            Y i.val (-s-1-L+a) α.val k.val * Y j.val (s-a) k.val β.val) -
          (-1)^(i.val.card*j.val.card) * ∑ k : MinusStates H E s,
            Y j.val (s-a) α.val k.val * Y i.val (-s-1-L+a) k.val β.val)

/-  A pair of integral factorizations on the two transverse flattenings. -/
structure Factors (I A P M : Type*) where
  plusLeft : I → A → P → ℤ
  plusRight : I → A → P → ℤ
  minusLeft : I → A → M → ℤ
  minusRight : I → A → M → ℤ

def Factors.entry {I A P M : Type*} [Fintype P] [Fintype M] (F : Factors I A P M)
    (i j : I) (α β : A) : ℤ :=
  (∑ k, F.plusLeft i α k * F.plusRight j β k) +
    ∑ k, F.minusLeft i β k * F.minusRight j α k

abbrev BlockTag (H : ℕ) := Fin (H+1) × Fin (H+1)

private def tag {H : ℕ} (j : Label H) : BlockTag H :=
  (⟨j.val.card, Nat.lt_succ_of_le ((card_le_weight j.val).trans (label_weight_le j))⟩,
   ⟨weight j.val, Nat.lt_succ_of_le (label_weight_le j)⟩)

abbrev Channel (H : ℕ) (K : Type*) := BlockTag H × (Fin (H+1) × K)

theorem card_channel (H : ℕ) (K : Type*) [Fintype K] :
    Fintype.card (Channel H K) = (H+1)^3 * Fintype.card K := by
  simp only [Channel, BlockTag, Fintype.card_prod, Fintype.card_fin]
  ring

private def split (Y : ModeMatrix) (H E : ℕ) (s : ℤ) :
    Factors (Label H) ↥(states (E : ℤ))
      (Channel H (PlusStates H E s)) (Channel H (MinusStates H E s)) where
  plusLeft i α k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      multiplier L k.2.1 * Y i.val (-s-1-L+k.2.1) α.val k.2.2.val else 0
  plusRight j β k :=
    if k.1 = tag j then Y j.val (s-k.2.1) k.2.2.val β.val else 0
  minusLeft i β k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      -multiplier L k.2.1 * (-1)^(i.val.card*k.1.1.val) *
        Y i.val (-s-1-L+k.2.1) k.2.2.val β.val else 0
  minusRight j α k :=
    if k.1 = tag j then Y j.val (s-k.2.1) α.val k.2.2.val else 0

private theorem split_entry {C : State → State → ℤ} {Y : ModeMatrix}
    (h : CoefficientIdentity C Y)
    (hzero : ∀ i j : State, i.card ≠ j.card → C i j = 0)
    {H E : ℕ} {s : ℤ} (i j : Label H) (α β : ↥(states (E : ℤ))) :
    (split Y H E s).entry i j α β = C i.val j.val * (if α = β then 1 else 0) := by
  unfold Factors.entry split
  dsimp only
  conv_lhs => simp only [Channel, mul_ite, mul_zero, Fintype.sum_prod_type, Prod.ext_iff, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, tag]
  by_cases he : i.val.card = j.val.card
  · simp only [ite_eq_left he]
    rw [h H E s i j he α β, ← sum_add_distrib]
    refine sum_congr rfl (fun a _ ↦ ?_)
    simp only [mul_sub, mul_sum]
    congr 1
    · exact sum_congr rfl (fun _ _ ↦ by ring)
    · rw [← Finset.sum_neg_distrib]
      exact sum_congr rfl (fun _ _ ↦ by ring)
  · simp [he, hzero i.val j.val he]

/-  Multiplying in the first label removes the unimodular pairing without
altering the size of either channel. -/
def Factors.rowMap {I A P M : Type*} [Fintype I] (F : Factors I A P M) (B : Matrix I I ℤ) :
    Factors I A P M where
  plusLeft i α k := ∑ l, B i l * F.plusLeft l α k
  plusRight := F.plusRight
  minusLeft i β k := ∑ l, B i l * F.minusLeft l β k
  minusRight := F.minusRight

theorem Factors.rowMap_entry {I A P M : Type*} [Fintype I] [Fintype P] [Fintype M]
    (F : Factors I A P M) (B : Matrix I I ℤ) (i j : I) (α β : A) :
    (F.rowMap B).entry i j α β = ∑ l, B i l * F.entry l j α β := by
  simp only [Factors.rowMap, Factors.entry, sum_mul, mul_add, mul_sum, mul_assoc, sum_add_distrib]
  congr 1 <;> rw [sum_comm]

/-  Inverting the state pairing on the first leg produces the desired tensor
of two independent identities. Both shift signs use the same integer matrices. -/
theorem exists_integral_factors {C : State → State → ℤ} {Y : ModeMatrix}
    (h : CoefficientIdentity C Y)
    (hzero : ∀ i j : State, i.card ≠ j.card → C i j = 0)
    (H E : ℕ) (s : ℤ) (B : Matrix (Label H) (Label H) ℤ)
    (hB : B * (Matrix.of fun i j : Label H ↦ C i.val j.val) = 1) :
    ∃ F : Factors (Label H) ↥(states (E : ℤ)) (Channel H (PlusStates H E s))
      (Channel H (MinusStates H E s)),
      ∀ i j α β, F.entry i j α β = if i=j ∧ α=β then 1 else 0 := by
  refine ⟨(split Y H E s).rowMap B, fun i j α β ↦ ?_⟩
  rw [Factors.rowMap_entry]
  simp_rw [split_entry h hzero, ← mul_assoc]
  rw [← sum_mul]
  change ((B * (Matrix.of fun i j : Label H ↦ C i.val j.val)) i j) * _ = _
  rw [hB, Matrix.one_apply]
  split_ifs <;> simp_all

end Fermion

end

end

section -- Fermion/Pascal

/-! # Pascal minors in the integral fermion pairing -/

namespace Fermion

open Matrix Finset

/-  Minor on increasing lists of occupied modes, extended by zero when the
lists have different cardinalities. -/
noncomputable def stateMinor (f : ℕ → ℕ → ℤ) (I J : Finset ℕ) : ℤ :=
  if h : J.card = I.card then
    (Matrix.of fun i j : Fin I.card ↦ f (I.orderEmbOfFin rfl i) (J.orderEmbOfFin h j)).det
  else 0

/-  Exterior minor of the lower-triangular Pascal matrix. -/
noncomputable def pascalMinor := stateMinor (fun i j ↦ (i.choose j : ℤ))

/-  Sign contributed by interleaving the fermions and differentiating the
first field of each contracted pair. -/
def pairingSign (I : Finset ℕ) : ℤ := (-1) ^ (I.card.choose 2 + ∑ i ∈ I, i)

/-  Integral coefficient of the fully contracted fermion fields. -/
noncomputable def pairing (I J : Finset ℕ) : ℤ :=
  pairingSign I * stateMinor (fun i j ↦ ((i+j).choose i : ℤ)) I J

/-  The scalar product of two truncated Pascal rows is the symmetric
binomial coefficient of their indices. -/
theorem pascal_gram_entry {N i j : ℕ} (hi : i < N) :
    (∑ k ∈ range N, (i.choose k : ℤ) * (j.choose k : ℤ)) = ((i + j).choose i : ℤ) := by
  have hN : (∑ k ∈ range N, i.choose k * j.choose k) =
      ∑ k ∈ range (i+1), i.choose k * j.choose k := by
    symm
    apply sum_subset_zero_on_sdiff (range_mono hi) <;> simp_all [Nat.choose_eq_zero_of_lt]
  exact_mod_cast hN.trans (by
    rw [Nat.add_comm i j, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro k hk
    rw [Nat.choose_symm (mem_range_succ_iff.mp hk), mul_comm])

end Fermion

end

section -- Fermion/PascalBinet

/-! # Cauchy–Binet factorization of the fermion Gram minors -/

namespace Fermion

open Finset Matrix

-- Reconstitute the principal-minor form of Cauchy–Binet.
private theorem principal {k : ℕ} {m : Type} [Fintype m] [DecidableEq m]
    (A : Matrix (Fin k) m ℤ) (B : Matrix m (Fin k) ℤ) :
    Matrix.det (A * B) =
      ∑ s ∈ (Finset.univ : Finset m).powersetCard k,
        Matrix.det ((B * A).submatrix (Subtype.val : s → m) (Subtype.val : s → m)) := by
  rw [Matrix.cauchyBinet]
  refine Finset.sum_bij (fun I _ => I.val) (by simp)
    (fun _ _ _ _ => Subtype.ext) ?_ ?_
  · intro s hs
    exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩
  · intro I _
    rw [mul_comm, ← det_mul,
      ← det_submatrix_equiv_self (enumSubEquiv I) ((B * A).submatrix _ _)]
    rfl

private theorem stateMinor_of_card (f : ℕ → ℕ → ℤ) {I J : Finset ℕ} {k : ℕ}
    (hI : I.card = k) (hJ : J.card = k) :
    stateMinor f I J =
      (Matrix.of fun i j : Fin k ↦ f (I.orderEmbOfFin hI i) (J.orderEmbOfFin hJ j)).det := by
  subst k
  rw [stateMinor, dite_eq_left hJ]

private theorem sum_powersetCard_fin_val {M : Type*} [AddCommMonoid M] (N k : ℕ)
    (F : Finset ℕ → M) :
    ∑ S ∈ (univ : Finset (Fin N)).powersetCard k, F (S.map Fin.valEmbedding) =
      ∑ S ∈ (range N).powersetCard k, F S := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, powersetCard_map, sum_map]
  rfl

/-  Sorted column indices of a subset of `Fin N` agree with the sorted natural indices. -/
private theorem orderEmb_map_val {N k : ℕ} (S : Finset (Fin N)) (hS : S.card = k)
    (i : Fin k) :
    (S.orderEmbOfFin hS i : ℕ) =
      (S.map Fin.valEmbedding).orderEmbOfFin ((card_map _).trans hS) i := by
  apply congrFun (orderEmbOfFin_unique _ _ (Fin.val_strictMono.comp (S.orderEmbOfFin hS).strictMono))
  intro j
  exact mem_map.mpr ⟨_, S.orderEmbOfFin_mem hS j, rfl⟩

/-  The fully contracted binomial minor factors through the exterior Pascal matrix.
The cutoff can be chosen using the largest occupied mode of the left state alone. -/
theorem pascal_gram_minor {N : ℕ} {I J : Finset ℕ} (hI : I ⊆ range N) :
    stateMinor (fun i j ↦ ((i + j).choose i : ℤ)) I J =
      ∑ S ∈ (range N).powerset, pascalMinor I S * pascalMinor J S := by
  classical
  by_cases hJ : J.card = I.card
  · let A : Matrix (Fin I.card) (Fin N) ℤ :=
      Matrix.of fun i k ↦ ((I.orderEmbOfFin rfl i).choose k : ℤ)
    let B : Matrix (Fin I.card) (Fin N) ℤ :=
      Matrix.of fun j k ↦ ((J.orderEmbOfFin hJ j).choose k : ℤ)
    have hgram : stateMinor (fun i j ↦ ((i + j).choose i : ℤ)) I J = (A * B.transpose).det := by
      rw [stateMinor_of_card _ rfl hJ]
      congr 1
      ext i j
      change _ = ∑ k : Fin N, _
      exact ((Fin.sum_univ_eq_sum_range _ _).trans <|
        pascal_gram_entry (j := J.orderEmbOfFin hJ j) (mem_range.mp (hI (I.orderEmbOfFin_mem rfl i)))).symm
    rw [hgram, principal]
    let F := fun S ↦ pascalMinor I S * pascalMinor J S
    calc
      _ = ∑ S ∈ (univ : Finset (Fin N)).powersetCard I.card, F (S.map Fin.valEmbedding) := by
        apply sum_congr rfl
        intro S hS
        have hc := (mem_powersetCard.mp hS).2
        let e := (S.orderIsoOfFin hc).toEquiv
        let col := fun i : Fin I.card ↦ S.orderEmbOfFin hc i
        have hA : (A.submatrix id col).det = pascalMinor I (S.map Fin.valEmbedding) := by
          rw [pascalMinor, stateMinor_of_card _ rfl ((card_map _).trans hc)]
          congr 1
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, A, col, orderEmb_map_val]
        have hB : (B.submatrix id col).det = pascalMinor J (S.map Fin.valEmbedding) := by
          rw [pascalMinor, stateMinor_of_card _ hJ ((card_map _).trans hc)]
          congr 1
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, B, col, orderEmb_map_val]
        rw [← Matrix.det_submatrix_equiv_self e]
        change ((B.transpose * A).submatrix col col).det = _
        rw [← Matrix.submatrix_mul_equiv B.transpose A col (Equiv.refl _) col, Matrix.det_mul]
        change ((B.submatrix id col).transpose).det * (A.submatrix id col).det = _
        rw [Matrix.det_transpose, hA, hB, mul_comm]
      _ = ∑ S ∈ (range N).powersetCard I.card, F S := sum_powersetCard_fin_val ..
      _ = _ := by
        apply sum_subset (by simp [powersetCard_eq_filter])
        intro S hS hout
        have hc : S.card ≠ I.card := fun h ↦ hout (mem_powersetCard.mpr ⟨mem_powerset.mp hS, h⟩)
        simp [F, pascalMinor, stateMinor, hc]
  · rw [stateMinor, dite_eq_right hJ]
    symm
    apply sum_eq_zero
    intro S _
    by_cases hS : S.card = I.card
    · have hSJ : S.card ≠ J.card := fun h ↦ hJ (h.symm.trans hS)
      simp [pascalMinor, stateMinor, hSJ]
    · simp [pascalMinor, stateMinor, hS]

end Fermion

end

section -- Fermion/PascalTriangular

/-! # The energy filtration of the exterior Pascal matrix -/

namespace Fermion

open Finset Matrix

/-  A principal minor is lower triangular with every diagonal entry equal to one. -/
@[simp] theorem pascalMinor_self (I : Finset ℕ) : pascalMinor I I = 1 := by
  classical
  unfold pascalMinor stateMinor
  rw [dite_eq_left rfl]
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    change i < j at hij
    simp [Nat.choose_eq_zero_of_lt ((I.orderEmbOfFin rfl).strictMono hij)]

private theorem weight_enumeration (S : Finset ℕ) {k : ℕ} (h : S.card = k) :
    weight S = ∑ i : Fin k, (2 * S.orderEmbOfFin h i + 1) := by
  calc
    weight S = ∑ j ∈ univ.map (S.orderEmbOfFin h).toEmbedding, (2*j + 1) := by
      rw [S.map_orderEmbOfFin_univ]
      rfl
    _ = _ := sum_map _ _ _

/-  In any nonzero Pascal minor, either the occupation sets coincide or the
column occupation has strictly smaller energy than the row occupation. -/
theorem eq_or_weight_lt_of_pascalMinor_ne_zero {I J : Finset ℕ} (h : pascalMinor I J ≠ 0) :
    I = J ∨ weight J < weight I := by
  classical
  by_cases hc : J.card = I.card
  · simp only [pascalMinor, stateMinor, dite_eq_left hc, Matrix.det_apply', Matrix.of_apply] at h
    obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
    have hle (i : Fin I.card) : J.orderEmbOfFin hc i ≤ I.orderEmbOfFin rfl (σ i) := by
      by_contra! hn
      have hz := prod_eq_zero (s := univ) (mem_univ i)
        (f := fun j : Fin I.card ↦ (((I.orderEmbOfFin rfl (σ j)).choose (J.orderEmbOfFin hc j)) : ℤ))
        (by simp [Nat.choose_eq_zero_of_lt hn])
      exact hσ (by simp [hz])
    by_cases heq : ∀ i, J.orderEmbOfFin hc i = I.orderEmbOfFin rfl (σ i)
    · left
      symm
      apply eq_of_subset_of_card_le _ hc.ge
      intro n hn
      obtain ⟨i, hi⟩ := (J.orderIsoOfFin hc).surjective ⟨n, hn⟩
      have hi' : J.orderEmbOfFin hc i = n := congrArg Subtype.val hi
      rw [← hi', heq]
      exact I.orderEmbOfFin_mem rfl _
    · right
      push Not at heq
      obtain ⟨i, hi⟩ := heq
      rw [weight_enumeration J hc, weight_enumeration I rfl,
        ← Equiv.sum_comp σ (fun j ↦ 2 * I.orderEmbOfFin rfl j + 1)]
      apply sum_lt_sum (fun j _ ↦ by have := hle j; omega)
      exact ⟨i, mem_univ i, by have := hle i; omega⟩
  · simp [pascalMinor, stateMinor, hc] at h

end Fermion

end

section -- Fermion/PascalInverse

/-! # Integral unimodularity of the fermion pairing

Vandermonde and Cauchy--Binet identify the unsigned pairing with the Gram
matrix of Pascal minors. Energy truncation removes only zero columns from
each row. Equal-energy blocks of the Pascal matrix are identity matrices.
-/

namespace Fermion

open Matrix Finset

private noncomputable def pascalMatrix (H : ℕ) : Matrix (Label H) (Label H) ℤ :=
  Matrix.of fun i j ↦ pascalMinor i.val j.val

private theorem det_pascalMatrix (H : ℕ) : (pascalMatrix H).det = 1 := by
  classical
  let w (i : Label H) := weight i.val
  have ht : (pascalMatrix H).transpose.BlockTriangular w := by
    intro i j hj
    change pascalMinor j.val i.val = 0
    by_contra hn
    rcases eq_or_weight_lt_of_pascalMinor_ne_zero hn with he | he
    · simp only [w, he, lt_self_iff_false] at hj
    · exact he.not_gt hj
  have hblock (a : ℕ) : ((pascalMatrix H).transpose.toSquareBlock w a) = 1 := by
    ext i j
    by_cases he : i = j
    · subst j
      rw [Matrix.one_apply_eq]
      exact pascalMinor_self i.val.val
    · rw [Matrix.one_apply_ne he]
      change pascalMinor j.val.val i.val.val = 0
      by_contra hn
      rcases eq_or_weight_lt_of_pascalMinor_ne_zero hn with hval | hlt
      · exact he (Subtype.ext (Subtype.ext hval.symm))
      · exact hlt.ne (i.property.trans j.property.symm)
  rw [← Matrix.det_transpose, ht.det]
  simp [hblock]

private theorem gram_pairing (H : ℕ) :
    (Matrix.of (fun i j : Label H ↦ pairing i.val j.val)) =
      (Matrix.diagonal (fun i : Label H ↦ pairingSign i.val)) *
        (pascalMatrix H * (pascalMatrix H).transpose) := by
  classical
  ext i j
  rw [Matrix.diagonal_mul]
  simp only [Matrix.of_apply, pairing, Matrix.mul_apply,
    Matrix.transpose_apply, pascalMatrix]
  congr 1
  have hset {S : Finset ℕ} (hS : S ∈ (states (H : ℤ)).erase ∅) : S ⊆ range H := by
    intro k hk
    exact mem_range.mpr ((mode_lt_weight hk).trans_le (label_weight_le ⟨S,hS⟩))
  rw [pascal_gram_minor (hset i.property)]
  change _ = ∑ a : Label H, pascalMinor i.val a.val * pascalMinor j.val a.val
  rw [Finset.sum_coe_sort ((states (H : ℤ)).erase ∅) (fun S ↦ pascalMinor i.val S * pascalMinor j.val S)]
  symm
  apply sum_subset (fun S hS ↦ mem_powerset.mpr (hset hS))
  intro S _ hS
  by_cases hn : pascalMinor i.val S = 0
  · simp [hn]
  · apply False.elim (hS _)
    apply mem_erase.mpr
    constructor
    · intro h0
      subst S
      have hc : (∅ : Finset ℕ).card ≠ i.val.card := by
        simpa using (label_nonempty i).card_pos.ne
      exact hn (by rw [pascalMinor, stateMinor, dite_eq_right hc])
    · rw [mem_states, Int.ofNat_le]
      rcases eq_or_weight_lt_of_pascalMinor_ne_zero hn with he | he
      · exact he ▸ label_weight_le i
      · exact he.le.trans (label_weight_le i)

/-  The finite truncated coefficient pairing allows an integral left inverse
for all energy cutoffs, including an empty label set. -/
theorem pairing_left_inverse (H : ℕ) :
    ∃ A : Matrix (Label H) (Label H) ℤ,
      A * (Matrix.of (fun i j : Label H ↦ pairing i.val j.val)) = 1 := by
  classical
  apply IsUnit.exists_left_inv
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [gram_pairing, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_pascalMatrix, mul_one, mul_one, Matrix.det_diagonal]
  apply IsUnit.prod_univ_iff.mpr
  exact fun i ↦ IsUnit.pow _ (isUnit_one.neg)

end Fermion

end

section -- Fermion/WickModes

/-! # Integer matrix elements of the normal-ordered fermion fields

In a normal product the first differentiated field can create on the output
state, or pass through the remaining fields and delete on the input state.
This recurrence computes every coefficient using only finite sums of integers.
-/

namespace Fermion

open Finset
open scoped BigOperators

/-  Sign for creation or deletion in the ordered basis of finite mode sets. -/
def wedgeSign (r : ℕ) (S : State) : ℤ := (-1) ^ (S.filter (· < r)).card

/-  Hasse coefficient of the negative Laurent monomial with exponent `-r-1`. -/
def negativeChoose (r j : ℕ) : ℤ := (-1) ^ j * ((r+j).choose j : ℤ)

/-  Coefficients of the normal product for an ordered list of Hasse derivatives.
The row is the output state and the column is the input state. -/
def listMode : List ℕ → ℤ → State → State → ℤ
  | [], b, α, β => if b = 0 ∧ α = β then 1 else 0
  | j :: l, b, α, β =>
      (∑ r ∈ α, (r.choose j : ℤ) * wedgeSign r α *
        listMode l (b-r+j) (α.erase r) β) +
      (-1) ^ l.length * ∑ r ∈ β, negativeChoose r j * wedgeSign r β *
        listMode l (b+r+1+j) α (β.erase r)

/-  The coefficient of `z^b` in the field indexed by the increasing mode list `I`. -/
def blockMode (I : State) := listMode (I.sort (· ≤ ·))

private theorem weight_erase_add {s : State} {r : ℕ} (hr : r ∈ s) :
    weight (s.erase r) + (2*r+1) = weight s := by
  exact Finset.sum_erase_add _ _ hr

def listWeight (l : List ℕ) := (l.map (fun r ↦ 2*r+1)).sum

/-  Every nonzero term of a normal field coefficient shifts doubled energy
by twice its Laurent exponent plus the doubled energy of its derivative list. -/
theorem weight_eq_of_listMode_ne_zero {l : List ℕ} {b : ℤ} {α β : State}
    (h : listMode l b α β ≠ 0) : (weight α : ℤ) = weight β + 2*b + listWeight l := by
  induction l generalizing b α β with
  | nil =>
    have he : b = 0 ∧ α = β := by simpa [listMode] using h
    simp [he.1, he.2, listWeight]
  | cons j l ih =>
    rw [listMode] at h
    have step {x y : ℤ} (hne : x + y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by omega
    rw [show listWeight (j :: l) = 2*j+1 + listWeight l from rfl]
    rcases step h with hc | ha
    · obtain ⟨r, hr, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      have htail := ih ((mul_ne_zero_iff.mp hterm).2)
      have hw := weight_erase_add hr
      omega
    · obtain ⟨r, hr, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((mul_ne_zero_iff.mp ha).2)
      have htail := ih ((mul_ne_zero_iff.mp hterm).2)
      have hw := weight_erase_add hr
      omega

private theorem listWeight_sort (I : State) : listWeight (I.sort (· ≤ ·)) = weight I := by
  change (Multiset.map (fun r : ℕ ↦ 2*r+1) (I.sort (· ≤ ·) : Multiset ℕ)).sum = _
  rw [Finset.sort_eq]
  rfl

theorem weight_eq_of_blockMode_ne_zero {I α β : State} {b : ℤ}
    (h : blockMode I b α β ≠ 0) : (weight α : ℤ) = weight β + 2*b + weight I := by
  simpa only [listWeight_sort] using weight_eq_of_listMode_ne_zero h

end Fermion

end

section -- Fermion/FermionCutoff

/-!
# Finite truncations of the fermionic coefficient identity

For each multiplier monomial the matrix product in one order uses an
intermediate state of doubled energy at most `E+H+2s`. The reversed order
uses at most `E+H-2s`. These estimates apply directly to the integral field
coefficients, including cutoffs below zero.
-/

namespace Fermion

open Finset Filter
open scoped BigOperators

/-  The entrywise field identity after a sufficiently large finite cutoff
on occupied modes. The threshold may depend on the specific coefficients. -/
def TruncatedIdentity : Prop :=
  ∀ (i j α β : State) (_ : i.Nonempty) (_ : i.card = j.card) (s : ℤ),
    let L := order (weight i) (weight j)
    ∀ᶠ N : ℕ in atTop,
      pairing i j * (if α = β then 1 else 0) =
        ∑ a ∈ range (L+1), multiplier L a *
          ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
            (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
              blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)

private theorem states_subset {B : ℤ} {N : ℕ} (hN : B ≤ N) :
    states B ⊆ (range N).powerset := by
  intro S hS
  apply mem_powerset.mpr
  intro i hi
  have hw := mem_states.mp hS
  exact mem_range.mpr ((mode_lt_weight hi).trans_le (by omega))

/-  Mode cutoff and intermediate-energy cutoff give the same weighted matrix
entry. Only modes occupied by the field inputs and outputs can contribute. -/
theorem coefficientIdentity_of_truncated (h : TruncatedIdentity) :
    CoefficientIdentity pairing blockMode := by
  intro H E s i j hij α β
  have hi := label_weight_le i
  have hj := label_weight_le j
  have hβ := mem_states.mp β.property
  let L := order (weight i.val) (weight j.val)
  have hL : L ≤ H := by dsimp [L, order]; omega
  obtain ⟨N, hN, hN'⟩ := ((h i.val j.val α.val β.val (label_nonempty i) hij s).and
    (eventually_ge_atTop (max (E+H+2*s).toNat (E+H-2*s).toNat))).exists
  let term (U V : Finset State) (a : ℕ) : ℤ := multiplier L a *
    ((∑ k ∈ U, blockMode i.val (-s-1-L+a) α.val k * blockMode j.val (s-a) k β.val) -
      (-1)^(i.val.card*j.val.card) * ∑ k ∈ V,
        blockMode j.val (s-a) α.val k * blockMode i.val (-s-1-L+a) k β.val)
  have hc : α = β ↔ α.val = β.val := Subtype.ext_iff
  rw [if_congr hc rfl rfl, hN]
  dsimp only
  trans ∑ a : Fin (H+1), term (states (E+H+2*s)) (states (E+H-2*s)) a.val
  swap
  · apply sum_congr rfl
    intro a _
    dsimp only [term]
    rw [sum_coe_sort (states (E+H+2*s)) (fun k ↦ blockMode i.val (-s-1-L+a) α.val k *
      blockMode j.val (s-a) k β.val),
      sum_coe_sort (states (E+H-2*s)) (fun k ↦ blockMode j.val (s-a) α.val k *
        blockMode i.val (-s-1-L+a) k β.val)]
  rw [Fin.sum_univ_eq_sum_range]
  apply Finset.sum_subset_zero_on_sdiff (range_mono (Nat.succ_le_succ hL))
  · intro a ha
    have hla : L < a := by
      have hn := (mem_sdiff.mp ha).2
      simpa only [mem_range, not_lt, Nat.succ_le_iff] using hn
    simp [term, multiplier, Nat.choose_eq_zero_of_lt hla]
  · intro a ha
    have haL := mem_range_succ_iff.mp ha
    dsimp only [term]
    congr 1
    congr 1
    · apply (sum_subset (states_subset (B := E+H+2*s) (by omega)) ?_).symm
      intro k _ hk
      rw [mem_states] at hk
      by_cases hmk : blockMode j.val (s-a) k β.val = 0
      · simp [hmk]
      · have hw := weight_eq_of_blockMode_ne_zero hmk
        omega
    · congr 1
      apply (sum_subset (states_subset (B := E+H-2*s) (by omega)) ?_).symm
      intro k _ hk
      rw [mem_states] at hk
      by_cases hmk : blockMode i.val (-s-1-L+a) k β.val = 0
      · exact mul_eq_zero_of_right _ hmk
      · have hw := weight_eq_of_blockMode_ne_zero hmk
        omega

end Fermion

end

section -- Fermion/WickPolynomial

/-! # Laurent polynomial entries of mixed normal products

Evaluate the first formal variable at one and the second at the Laurent indeterminate.
For fixed input and output states, a creation at the left can use only an output mode,
and a deletion at the right can use only an input mode. The resulting Laurent polynomial
does not depend on the truncation once these two states fit inside the cutoff.
-/

noncomputable section
namespace Fermion

open LaurentPolynomial

/-  A field is labeled by the choice of variable and its divided derivative order. -/
abbrev FieldLabel := Bool × ℕ

/-  The first variable is set to one, and the second is the Laurent indeterminate. -/
def fieldExponent (side : Bool) (d : ℤ) : ℤ := if side then d else 0

def creationCoeff (f : FieldLabel) (r : ℕ) : LaurentPolynomial ℤ :=
  C (r.choose f.2 : ℤ) * T (fieldExponent f.1 ((r : ℤ) - f.2))

def annihilationCoeff (f : FieldLabel) (r : ℕ) : LaurentPolynomial ℤ :=
  C (negativeChoose r f.2) * T (fieldExponent f.1 (-(r : ℤ) - 1 - f.2))

/-  The mixed two-block normal product between basis states, as a finite polynomial. -/
def mixedNormal : List FieldLabel → State → State → LaurentPolynomial ℤ
  | [], α, β => if α = β then 1 else 0
  | f :: l, α, β =>
    (∑ r ∈ α, creationCoeff f r * C (wedgeSign r α) * mixedNormal l (α.erase r) β) +
    (-1) ^ l.length * ∑ r ∈ β,
      annihilationCoeff f r * C (wedgeSign r β) * mixedNormal l α (β.erase r)

/-  The only possible Laurent exponent of a monochromatic normal product. -/
def modeDegree (l : List ℕ) (α β : State) : ℤ :=
  ((weight α : ℤ) - weight β - listWeight l) / 2

theorem modeDegree_of_listMode_ne_zero {l : List ℕ} {α β : State} {b : ℤ}
    (h : listMode l b α β ≠ 0) : modeDegree l α β = b := by
  unfold modeDegree
  have hw := weight_eq_of_listMode_ne_zero h
  omega

end Fermion

end

end

section -- Fermion/WickHomogeneous

/-! # The degree of a monochromatic normal product -/

noncomputable section
namespace Fermion

open LaurentPolynomial

private theorem weight_erase_cast {α : State} {r : ℕ} (hr : r ∈ α) :
    (weight (α.erase r) : ℤ) + (2 * r + 1) = weight α := by
  exact_mod_cast (Finset.sum_erase_add α (fun i : ℕ ↦ 2*i+1) hr)

private theorem modeDegree_create (l : List ℕ) (j : ℕ) (α β : State) {r : ℕ} (hr : r ∈ α) :
    modeDegree l (α.erase r) β = modeDegree (j :: l) α β - r + j := by
  unfold modeDegree
  rw [show listWeight (j :: l) = 2*j+1 + listWeight l from rfl]
  push_cast
  have hw := weight_erase_cast hr
  omega

private theorem modeDegree_annihilate (l : List ℕ) (j : ℕ) (α β : State) {r : ℕ} (hr : r ∈ β) :
    modeDegree l α (β.erase r) = modeDegree (j :: l) α β + r + 1 + j := by
  unfold modeDegree
  rw [show listWeight (j :: l) = 2*j+1 + listWeight l from rfl]
  push_cast
  have hw := weight_erase_cast hr
  omega

private theorem combine_modes (x s y d e : ℤ) :
    (C x * T d : LaurentPolynomial ℤ) * C s * (C y * T e) = C (x*s*y) * T (d+e) := by
  rw [T_add, map_mul, map_mul]
  ring

/-  A word evaluated in one variable has a single possible monomial. Its coefficient is
the integral field mode, even when the degree parity forces that coefficient to vanish. -/
theorem mixedNormal_one_variable (side : Bool) (l : List ℕ) (α β : State) :
    mixedNormal (l.map (Prod.mk side)) α β =
      C (listMode l (modeDegree l α β) α β) * T (fieldExponent side (modeDegree l α β)) := by
  induction l generalizing α β with
  | nil =>
    by_cases he : α = β
    · subst β
      simp [modeDegree, listWeight, fieldExponent, mixedNormal, listMode]
    · simp [mixedNormal, listMode, he]
  | cons j l ih =>
    rw [List.map_cons, mixedNormal, listMode, map_add, add_mul]
    simp only [List.length_map, map_mul, map_pow, map_neg, map_one, map_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ih, creationCoeff, combine_modes, modeDegree_create l j α β hr]
      rw [← map_mul, ← map_mul]
      congr 2
      cases side <;> simp [fieldExponent]
    · rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ih, annihilationCoeff, combine_modes, modeDegree_annihilate l j α β hr]
      rw [← map_mul, ← map_mul]
      congr 2
      cases side <;> simp [fieldExponent]

end Fermion

end

end

section -- Fermion/FermionBalanced

/-! # Energy conservation in the truncated crossing identity -/

namespace Fermion

open Finset
open scoped BigOperators

/-  The finite supercommutator entry, including its binomial multiplier. -/
noncomputable def truncatedRhs (i j α β : State) (s : ℤ) (N : ℕ) : ℤ :=
  let L := order (weight i) (weight j)
  ∑ a ∈ range (L+1), multiplier L a *
    ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
      (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
        blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)

/-  The two field weights determine the multiplier degree exactly. -/
theorem two_mul_order_add {i j : State} (hi : i.Nonempty) (hij : i.card = j.card) :
    2 * (order (weight i) (weight j) : ℤ) + 2 = (weight i : ℤ) + weight j := by
  have hw (S : State) : weight S = 2 * ∑ k ∈ S, k + S.card := by
    simp [weight, sum_add_distrib, mul_sum]
  have hp := card_pos.mpr hi
  simp only [order, hw]
  omega

/-  Each product order preserves total energy after extracting the two modes. -/
theorem truncatedRhs_eq_zero_of_weight_ne {i j α β : State}
    (hi : i.Nonempty) (hij : i.card = j.card) (hαβ : weight α ≠ weight β)
    (s : ℤ) (N : ℕ) : truncatedRhs i j α β s N = 0 := by
  let L := order (weight i) (weight j)
  have hL : 2 * (L : ℤ) + 2 = (weight i : ℤ) + weight j := two_mul_order_add hi hij
  have hz {I J : State} {b c : ℤ} (h : (weight I : ℤ) + weight J + 2*(b+c) = 0) :
      ∑ k ∈ (range N).powerset, blockMode I b α k * blockMode J c k β = 0 := by
    apply sum_eq_zero
    intro k _
    by_contra hne
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hne
    have hα := weight_eq_of_blockMode_ne_zero h₁
    have hβ := weight_eq_of_blockMode_ne_zero h₂
    omega
  unfold truncatedRhs
  dsimp only
  apply sum_eq_zero
  intro a _
  change multiplier L a * _ = 0
  rw [hz (I := i) (J := j) (b := -s-1-L+a) (c := s-a) (by omega),
      hz (I := j) (J := i) (b := s-a) (c := -s-1-L+a) (by omega)]
  simp

end Fermion

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks

end
end
end

-- From the 4.36.0 mathematical port, Part026Energy.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Energy
section

/-! # Asymptotic state counts and dimensions

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- EnergyStates

/-! # Finite fermionic energy states and their partition function

Modes have energies `i + 1/2` and may each be occupied at most once. Expanding the
product over modes gives the sum of Boltzmann weights over finite states.
-/

open Finset Real

noncomputable section

/-  Energy of a state with occupied modes `s`. -/
def fermionEnergy (s : Finset ℕ) : ℝ := ∑ i ∈ s, ((i : ℝ) + 1 / 2)

theorem fermionEnergy_nonneg (s : Finset ℕ) : 0 ≤ fermionEnergy s :=
  Finset.sum_nonneg (fun i _ ↦ by positivity)

theorem Fermion.weight_eq_twice_energy (s : State) : (weight s : ℝ) = 2 * fermionEnergy s := by
  simp only [weight, fermionEnergy, Nat.cast_sum, Finset.mul_sum, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-  All the states of energy at most the real threshold `H`. -/
def fermionStates (H : ℝ) : Finset (Finset ℕ) := Fermion.states ⌊2 * H⌋

@[simp] theorem mem_fermionStates {s : Finset ℕ} {H : ℝ} :
    s ∈ fermionStates H ↔ fermionEnergy s ≤ H := by
  rw [fermionStates, Fermion.mem_states, Int.le_floor, Int.cast_natCast,
    Fermion.weight_eq_twice_energy]
  constructor <;> intro h <;> linarith

theorem Fermion.states_eq_fermionStates (B : ℤ) : states B = fermionStates ((B : ℝ) / 2) := by
  rw [fermionStates, show 2 * ((B : ℝ) / 2) = B by ring, Int.floor_intCast]

/-  The cumulative state count `D(H)` of the crossing construction. -/
def fermionCount (H : ℝ) : ℕ := (fermionStates H).card

theorem fermionCount_pos {H : ℝ} (hH : 0 ≤ H) : 0 < fermionCount H :=
  Finset.card_pos.mpr ⟨∅, mem_fermionStates.mpr (by simpa [fermionEnergy] using hH)⟩

/-  Logarithm of the partition function written as a sum over modes. -/
def fermionLogPartition (a : ℝ) : ℝ :=
  ∑' i : ℕ, Real.log (1 + Real.exp (-a * ((i : ℝ) + 1 / 2)))

private theorem summable_modeWeight {a : ℝ} (ha : 0 < a) :
    Summable (fun i : ℕ ↦ Real.exp (-a * ((i : ℝ) + 1 / 2))) :=
  Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ha) (fun _ ↦ by linarith)

/-  The Boltzmann weights of the states are summable at positive inverse temperature. -/
theorem summable_fermionWeight {a : ℝ} (ha : 0 < a) :
    Summable (fun s : Finset ℕ ↦ Real.exp (-a * fermionEnergy s)) := by
  simpa only [fermionEnergy, Finset.mul_sum, Real.exp_sum] using
    summable_finsetProd_of_summable_nonneg (fun i ↦ Real.exp_nonneg _) (summable_modeWeight ha)

/-  The sum over all states is the exponential of the sum of the mode logarithms. -/
theorem tsum_fermionWeight {a : ℝ} (ha : 0 < a) :
    ∑' s : Finset ℕ, Real.exp (-a * fermionEnergy s) = Real.exp (fermionLogPartition a) := by
  rw [fermionLogPartition, Real.rexp_tsum_eq_tprod (fun _ ↦ by positivity)
    (Real.summable_log_one_add_of_summable (summable_modeWeight ha)),
    tprod_one_add (summable_finsetProd_of_summable_nonneg (fun _ ↦ Real.exp_nonneg _)
      (summable_modeWeight ha))]
  simp only [fermionEnergy, Finset.mul_sum, Real.exp_sum]

/-  Exponential partition bound for the cumulative count, valid also for negative thresholds. -/
theorem fermionCount_le_exp {a : ℝ} (ha : 0 < a) (H : ℝ) :
    (fermionCount H : ℝ) ≤ Real.exp (a * H + fermionLogPartition a) := by
  have hsum := (summable_fermionWeight ha).sum_le_tsum (fermionStates H)
    (fun s _ ↦ (Real.exp_pos _).le)
  rw [tsum_fermionWeight ha] at hsum
  have hmin : ∑ s ∈ fermionStates H, Real.exp (-a * H) ≤
      ∑ s ∈ fermionStates H, Real.exp (-a * fermionEnergy s) :=
    Finset.sum_le_sum fun s hs ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (mem_fermionStates.mp hs) (by linarith))
  have h := hmin.trans hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  rw [Real.exp_add]
  simpa [fermionCount, ← Real.exp_add, mul_assoc, mul_comm (Real.exp (a * H))] using
    mul_le_mul_of_nonneg_right h (Real.exp_pos (a * H)).le

end

end

section -- EnergyAsymptotic

/-! # Passing from tilted state counts to the energy asymptotic

At energy `X²` the optimal upper bound uses inverse temperature `√A/X`.
The lower bounds at temperatures `√A/(qX)` approach that upper bound as
`q` increases to one.
-/

open Filter Real
open scoped Topology

private theorem exists_tilt_near_one {s c : ℝ} (hc : c < 2 * s) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ c < s * q + s * q ^ 3 := by
  have ht : Tendsto (fun q : ℝ ↦ s * q + s * q ^ 3) (𝓝[<] 1) (𝓝 (2 * s)) := by
    have h : Continuous (fun q : ℝ ↦ s * q + s * q ^ 3) := by fun_prop
    simpa [two_mul] using h.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Set.Iio 1))
  have hp : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q := nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one)
  have hlt : ∀ᶠ q : ℝ in 𝓝[<] 1, q < 1 := self_mem_nhdsWithin
  exact (hp.and (hlt.and (ht.eventually (eventually_gt_nhds hc)))).exists

/-  A log partition function with `F(k/X)/X → A/k` and the tilted lower bound
determines the growth of the cumulative number of fermionic states. -/
theorem tendsto_log_fermionCount_div_sqrt_of_partition {A : ℝ} (hA : 0 < A)
    (hF : ∀ k : ℝ, 0 < k → Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X)
      atTop (𝓝 (A / k)))
    (hlower : ∀ q : ℝ, 0 < q → q < 1 → ∀ᶠ X : ℝ in atTop,
      fermionLogPartition ((√A / q) / X) + (√A * q ^ 3) * X - log 2 ≤
        log (fermionCount (X ^ 2))) :
    Tendsto (fun H : ℝ ↦ log (fermionCount H) / √H) atTop (𝓝 (2 * √A)) := by
  have hs : 0 < √A := sqrt_pos.mpr hA
  have hsq := sq_sqrt hA.le
  have hX : ∀ᶠ X : ℝ in atTop, 0 < X := eventually_gt_atTop 0
  have hscaled : Tendsto (fun X : ℝ ↦ log (fermionCount (X ^ 2)) / X) atTop (𝓝 (2 * √A)) := by
    apply tendsto_order.mpr
    constructor
    · intro c hc
      obtain ⟨q, hq, hq1, hqc⟩ := exists_tilt_near_one hc
      have hquot : A / (√A / q) = √A * q := by field_simp; nlinarith
      have hzero : Tendsto (fun X : ℝ ↦ log 2 / X) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have ht := ((hF (√A / q) (div_pos hs hq)).add_const (√A * q ^ 3)).sub hzero
      rw [hquot, sub_zero] at ht
      filter_upwards [ht.eventually (eventually_gt_nhds hqc), hlower q hq hq1, hX] with X h₁ h₂ hpos
      apply lt_of_lt_of_le h₁
      calc
        fermionLogPartition ((√A / q) / X) / X + √A * q ^ 3 - log 2 / X =
            (fermionLogPartition ((√A / q) / X) + (√A * q ^ 3) * X - log 2) / X := by
              field_simp
        _ ≤ _ := div_le_div_of_nonneg_right h₂ hpos.le
    · intro c hc
      have ht := (hF (√A) hs).const_add (√A)
      have heq : √A + A / √A = 2 * √A := by field_simp; nlinarith
      rw [heq] at ht
      filter_upwards [ht.eventually (eventually_lt_nhds hc), hX] with X hbound hpos
      apply lt_of_le_of_lt _ hbound
      have hcount : 0 < (fermionCount (X ^ 2) : ℝ) := by
        exact_mod_cast fermionCount_pos (sq_nonneg X)
      have hlog := (log_le_log hcount (fermionCount_le_exp (div_pos hs hpos) (X ^ 2)))
      rw [log_exp] at hlog
      calc
        log (fermionCount (X ^ 2)) / X ≤
            ((√A / X) * X ^ 2 + fermionLogPartition (√A / X)) / X :=
              div_le_div_of_nonneg_right hlog hpos.le
        _ = √A + fermionLogPartition (√A / X) / X := by field_simp
  apply (hscaled.comp Real.tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
  simp [Function.comp_apply, sq_sqrt hH]

/-  Base-two logarithm form of the cumulative count asymptotic. -/
theorem tendsto_logb_fermionCount_div_sqrt_of_log {L : ℝ}
    (h : Tendsto (fun H : ℝ ↦ log (fermionCount H) / √H) atTop (𝓝 L)) :
    Tendsto (fun H : ℝ ↦ logb 2 (fermionCount H) / √H) atTop (𝓝 (L / log 2)) := by
  simpa only [logb, div_right_comm (log _) (log 2)] using h.div_const (log 2)

end

section -- EnergyPartition

/-! # The free-energy limit of the fermionic partition function

The midpoint sum on modes of energy `i + 1/2` lies between the left and right sums
for a decreasing integrable profile. Their difference is its first summand.
-/

noncomputable section

section

open MeasureTheory Real Set Filter Topology

/-  Free energy contributed by a single mode at scaled energy `x`. -/
def fermionProfile (x : ℝ) : ℝ := log (1 + exp (-x))

/-  The coefficient of the reciprocal inverse temperature in the log partition function. -/
def fermionFreeEnergy : ℝ := ∫ x in Ioi (0 : ℝ), fermionProfile x

theorem fermionProfile_pos (x : ℝ) : 0 < fermionProfile x :=
  log_pos (by simpa using exp_pos (-x))

private theorem antitone_fermionProfile : Antitone fermionProfile := by
  intro x y hxy
  exact log_le_log (by positivity) (add_le_add_right (exp_le_exp.mpr (neg_le_neg hxy)) 1)

private theorem summable_profile_nat {a : ℝ} (ha : 0 < a) :
    Summable (fun i : ℕ ↦ fermionProfile (a * i)) := by
  simpa only [fermionProfile, neg_mul] using Real.summable_log_one_add_of_summable
    (Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ha) (fun i : ℕ ↦ le_refl (i : ℝ)))

private theorem integrable_profile_scaled {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ fermionProfile (a * x)) (Ioi 0) :=
  (antitone_fermionProfile.comp_monotone (fun _ _ h ↦ mul_le_mul_of_nonneg_left h ha.le)).antitoneOn (Ici 0)
    |>.integrableOn_Ioi_zero_of_summable (summable_profile_nat ha) (fun x _ ↦ (fermionProfile_pos (a * x)).le)

theorem fermionFreeEnergy_pos : 0 < fermionFreeEnergy := by
  have hi : IntegrableOn fermionProfile (Ioi 0) := by
    simpa using integrable_profile_scaled zero_lt_one
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x ↦ (fermionProfile_pos x).le) hi).mpr
  have hs : Function.support fermionProfile = univ :=
    Set.eq_univ_of_forall fun x ↦ (fermionProfile_pos x).ne'
  rw [hs, univ_inter]
  exact isOpen_Ioi.measure_pos volume nonempty_Ioi

/-  Upper and lower integral-test errors for the scaled midpoint sum. -/
theorem fermionLogPartition_integral_bounds {a : ℝ} (ha : 0 < a) :
    fermionFreeEnergy - a * fermionProfile 0 ≤ a * fermionLogPartition a ∧
    a * fermionLogPartition a ≤ fermionFreeEnergy + a * fermionProfile 0 := by
  let F (x : ℝ) := fermionProfile (a * x)
  have anti : Antitone F := antitone_fermionProfile.comp_monotone
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h ha.le)
  have nonneg (x : ℝ) : 0 ≤ F x := (fermionProfile_pos _).le
  have hs : Summable (fun i : ℕ ↦ F i) := summable_profile_nat ha
  have hm : Summable (fun i : ℕ ↦ F (i + 1 / 2)) :=
    hs.of_nonneg_of_le (fun i ↦ nonneg _) (fun i ↦ anti (by linarith))
  have hl : ∑' i : ℕ, F (i + 1 / 2) ≤ ∑' i : ℕ, F i :=
    hm.tsum_le_tsum (fun i ↦ anti (by linarith)) hs
  have hr : ∑' i : ℕ, F (i + 1 : ℕ) ≤ ∑' i : ℕ, F (i + 1 / 2) :=
    (summable_nat_add_iff 1 |>.mpr hs).tsum_le_tsum (fun i ↦ anti (by push_cast; linarith)) hm
  have h₁ := (anti.antitoneOn (Ici 0)).tsum_le_integral (integrable_profile_scaled ha) (fun x _ ↦ nonneg x)
  have h₂ := (anti.antitoneOn (Ici 0)).integral_le_tsum hs (fun x _ ↦ nonneg x)
  have heq := hs.tsum_eq_zero_add
  have hi : a * (∫ x in Ioi 0, F x) = fermionFreeEnergy := by
    unfold F
    rw [integral_comp_mul_left_Ioi fermionProfile _ ha, smul_eq_mul, mul_inv_cancel_left₀ ha.ne', mul_zero]
    rfl
  have hmEq : (∑' i : ℕ, F (i + 1 / 2)) = fermionLogPartition a := by
    simp only [F, fermionProfile, fermionLogPartition, neg_mul]
  have hF : F 0 = fermionProfile 0 := by simp [F]
  rw [← hmEq, ← hi, ← hF]
  constructor
  · rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ ha.le
    change (∑' i : ℕ, F (i : ℝ)) = F (0 : ℕ) + ∑' i : ℕ, F (i + 1 : ℕ) at heq
    simp only [Nat.cast_zero] at heq
    linarith only [h₂, hr, heq]
  · rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ ha.le
    linarith only [h₁, hl, heq]

/-  The half-integer mode sum has limiting integral as the inverse temperature tends to zero. -/
theorem tendsto_fermionFreeEnergy :
    Tendsto (fun a : ℝ ↦ a * fermionLogPartition a) (𝓝[>] 0) (𝓝 fermionFreeEnergy) := by
  have h0 : Tendsto (fun a : ℝ ↦ a * fermionProfile 0) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const
      (fermionProfile 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h0.const_sub fermionFreeEnergy) (by simpa using h0.const_add fermionFreeEnergy)
  · filter_upwards [self_mem_nhdsWithin] with a ha using (fermionLogPartition_integral_bounds ha).1
  · filter_upwards [self_mem_nhdsWithin] with a ha using (fermionLogPartition_integral_bounds ha).2

end

end

end

section -- EnergyTails

/-! # Exponential control of the two energy tails

Tilting the inverse temperature on either side of its central value bounds the
Boltzmann mass outside the energy interval from `q⁴ X²` to `X²`. Each tilted
bound has a smaller exponential growth rate than the central partition sum.
-/

open Filter Real
open scoped Topology

/-  An exponential with a strictly smaller linear growth rate is eventually
bounded by any fixed positive fraction of the larger exponential. -/
theorem eventually_exp_le_exp_div_of_rate {F G : ℝ → ℝ} {c : ℝ} (hc : c < 0)
    (h : Tendsto (fun X ↦ (F X - G X) / X) atTop (𝓝 c)) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ X in atTop, exp (F X) ≤ exp (G X) / d := by
  have hz : Tendsto (fun X : ℝ ↦ -log d / X) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-log d)
  filter_upwards [h.eventually_lt hz hc, eventually_gt_atTop (0 : ℝ)] with X hX hpos
  have hsub := (div_lt_div_iff_of_pos_right hpos).mp hX
  rw [← exp_log hd, ← exp_sub]
  exact exp_le_exp.mpr (by linarith)

/-  An eventual tail estimate for Boltzmann weights tilted from `k / X` to `t / X`. -/
private theorem eventually_fermion_tilt {A k t w : ℝ} (hk : 0 < k) (ht : 0 < t)
    (hF : ∀ k : ℝ, 0 < k →
      Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X) atTop (𝓝 (A / k)))
    (hgap : (t - k) * w + A / t - A / k < 0) :
    ∀ᶠ X : ℝ in atTop, exp ((t / X - k / X) * (w * X ^ 2) + fermionLogPartition (t / X)) ≤
      exp (fermionLogPartition (k / X)) / 4 := by
  apply eventually_exp_le_exp_div_of_rate hgap _ (by norm_num)
  refine (((hF t ht).const_add ((t - k) * w)).sub (hF k hk)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  field_simp

/-  Exponentially tilting the two tails leaves at least half of the central
partition sum in the interval from `q⁴ X²` to `X²`, for all sufficiently large `X`. -/
theorem eventually_fermion_tilt_tails {A q : ℝ} (hA : 0 < A)
    (hF : ∀ k : ℝ, 0 < k →
      Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X) atTop (𝓝 (A / k)))
    (hq : 0 < q) (hq1 : q < 1) :
    let k := sqrt A / q
    let a := q * k
    let b := k / q
    ∀ᶠ X : ℝ in atTop, 0 < X ∧
      exp ((b / X - k / X) * (q ^ 4 * X ^ 2) + fermionLogPartition (b / X)) ≤
        exp (fermionLogPartition (k / X)) / 4 ∧
      exp ((a / X - k / X) * X ^ 2 + fermionLogPartition (a / X)) ≤
        exp (fermionLogPartition (k / X)) / 4 := by
  dsimp only
  let k := sqrt A / q
  have hk : 0 < k := div_pos (sqrt_pos.mpr hA) hq
  have hAk : A = (q * k) ^ 2 := by
    rw [show q * k = sqrt A by dsimp [k]; field_simp, sq_sqrt hA.le]
  have gap₁ : (k / q - k) * q ^ 4 + A / (k / q) - A / k < 0 := by
    rw [show (k / q - k) * q ^ 4 + A / (k / q) - A / k = -(1 - q) ^ 2 * k * q ^ 2 by
      rw [hAk]; field_simp; ring]
    have hp : 0 < (1 - q) ^ 2 * k * q ^ 2 := by positivity
    linarith
  have gap₂ : (q * k - k) * 1 + A / (q * k) - A / k < 0 := by
    rw [show (q * k - k) * 1 + A / (q * k) - A / k = -(1 - q) ^ 2 * k by
      rw [hAk]; field_simp; ring]
    have hp : 0 < (1 - q) ^ 2 * k := by positivity
    linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_fermion_tilt hk (div_pos hk hq) hF gap₁,
    eventually_fermion_tilt hk (mul_pos hq hk) hF gap₂] with X hX h₁ h₂
  exact ⟨hX, h₁, by simpa only [one_mul] using h₂⟩

end

section -- EnergyWindow

/-! # The fermionic partition function in an energy interval

Tilting the temperature in each direction bounds the two tails. Inside the
interval every state has weight at most the exponential of its lower energy
cutoff, and the number of states is bounded by the upper cumulative count.
-/

open Real

theorem fermionPartition_le_window {a w b : ℝ} (ha : 0 < a) (haw : a < w) (hwb : w < b)
    (L H : ℝ) : exp (fermionLogPartition w) ≤
    exp ((b - w) * L + fermionLogPartition b) + fermionCount H * exp (-w * L) +
      exp ((a - w) * H + fermionLogPartition a) := by
  classical
  let mid (s : Finset ℕ) := if s ∈ fermionStates H then exp (-w * L) else 0
  have hm : HasSum mid ((fermionCount H : ℝ) * exp (-w * L)) := by
    have h := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := fermionStates H) (f := mid)
      (fun s hs ↦ by simp only [mid, hs, ↓reduceIte])
    have hh : ∑ s ∈ fermionStates H, mid s = (fermionCount H : ℝ) * exp (-w * L) := calc
      _ = ∑ _s ∈ fermionStates H, exp (-w * L) :=
        Finset.sum_congr rfl (fun s hs ↦ by simp only [mid, hs, ↓reduceIte])
      _ = _ := by simp [fermionCount]
    exact hh ▸ h
  have hw (c : ℝ) (hc : 0 < c) : HasSum (fun s : Finset ℕ ↦ exp (-c * fermionEnergy s))
      (exp (fermionLogPartition c)) := tsum_fermionWeight hc ▸ (summable_fermionWeight hc).hasSum
  have hb := ((hw b (ha.trans (haw.trans hwb))).mul_left (exp ((b - w) * L)))
  have hr := ((hw a ha).mul_left (exp ((a - w) * H)))
  rw [exp_add, exp_add]
  apply hasSum_le _ (hw w (ha.trans haw)) ((hb.add hm).add hr)
  intro s
  have hmid : 0 ≤ mid s := by simp only [mid]; split <;> positivity
  have hlow : 0 ≤ exp ((b - w) * L) * exp (-b * fermionEnergy s) := by positivity
  have hhigh : 0 ≤ exp ((a - w) * H) * exp (-a * fermionEnergy s) := by positivity
  rcases le_total (fermionEnergy s) L with h | h
  · have he : -w * fermionEnergy s ≤ (b - w) * L + -b * fermionEnergy s := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hwb.le) (sub_nonneg.mpr h)]
    have hh := Real.exp_le_exp.mpr he
    rw [exp_add] at hh
    linarith
  by_cases hs : fermionEnergy s ≤ H
  · have hle : exp (-w * fermionEnergy s) ≤ mid s := by
      simp only [mid, mem_fermionStates.mpr hs, ↓reduceIte]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by linarith))
    linarith
  · have he : -w * fermionEnergy s ≤ (a - w) * H + -a * fermionEnergy s := by
      nlinarith [mul_nonneg (sub_nonneg.mpr haw.le) (sub_nonneg.mpr (le_of_not_ge hs))]
    have hh := Real.exp_le_exp.mpr he
    rw [exp_add] at hh
    linarith

end

section -- Energy

/-! # Asymptotic count of fermionic states

The free energy controls the upper bound on the count directly. Two nearby
inverse temperatures bound the Boltzmann weight in both tails, giving the
matching lower exponential rate.
-/

open Filter Real
open scoped Topology

private theorem tendsto_fermionLogPartition_scaled (k : ℝ) (hk : 0 < k) :
    Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X) atTop (𝓝 (fermionFreeEnergy / k)) := by
  have ht : Tendsto (fun X : ℝ ↦ k / X) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.const_div_atTop k, (eventually_gt_atTop (0 : ℝ)).mono
      (fun _ hx ↦ div_pos hk hx)⟩
  refine ((tendsto_fermionFreeEnergy.comp ht).div_const k).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx
  dsimp only [Function.comp_apply]
  field_simp

private theorem eventually_fermionCount_sqrt_lower (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ∀ᶠ X : ℝ in atTop, fermionLogPartition ((√fermionFreeEnergy / q) / X) +
      (√fermionFreeEnergy * q ^ 3) * X - log 2 ≤ log (fermionCount (X ^ 2)) := by
  let k := √fermionFreeEnergy / q
  let a := q * k
  let b := k / q
  have hk : 0 < k := div_pos (sqrt_pos.mpr fermionFreeEnergy_pos) hq
  have ha : 0 < a := mul_pos hq hk
  have haw : a < k := by dsimp [a]; nlinarith [mul_pos (sub_pos.mpr hq1) hk]
  have hwb : k < b := (lt_div_iff₀ hq).mpr (by simpa [mul_comm] using haw)
  filter_upwards [eventually_fermion_tilt_tails fermionFreeEnergy_pos
    tendsto_fermionLogPartition_scaled hq hq1] with X ⟨hX, hlow, hhigh⟩
  have hwindow := fermionPartition_le_window (div_pos ha hX)
    ((div_lt_div_iff_of_pos_right hX).mpr haw) ((div_lt_div_iff_of_pos_right hX).mpr hwb)
    (q ^ 4 * X ^ 2) (X ^ 2)
  have half : exp (fermionLogPartition (k / X)) / 2 ≤
      (fermionCount (X ^ 2) : ℝ) * exp (-(k / X) * (q ^ 4 * X ^ 2)) := by
    linarith only [hwindow, hlow, hhigh]
  have key : -(k / X) * (q ^ 4 * X ^ 2) = -((√fermionFreeEnergy * q ^ 3) * X) := by
    dsimp [k]
    field_simp
  rw [key, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at half
  rw [le_log_iff_exp_le (by exact_mod_cast fermionCount_pos (sq_nonneg X)), exp_sub, exp_add,
    exp_log (by norm_num : (0 : ℝ) < 2)]
  linarith only [half]

/-  The natural logarithm of the state count divided by the square root of the energy. -/
theorem tendsto_log_fermionCount_div_sqrt :
    Tendsto (fun H : ℝ ↦ log (fermionCount H) / √H) atTop (𝓝 (2 * √fermionFreeEnergy)) :=
  tendsto_log_fermionCount_div_sqrt_of_partition fermionFreeEnergy_pos
    tendsto_fermionLogPartition_scaled eventually_fermionCount_sqrt_lower

/-  The manuscript's constant in `log₂ D(H) ∼ c √H`. -/
theorem tendsto_logb_fermionCount_div_sqrt :
    Tendsto (fun H : ℝ ↦ logb 2 (fermionCount H) / √H) atTop
      (𝓝 (2 * √fermionFreeEnergy / log 2)) :=
  tendsto_logb_fermionCount_div_sqrt_of_log tendsto_log_fermionCount_div_sqrt

end

section -- Fermion/FermionOverhead

/-! # Subexponential corrections to the fermionic state count

Removing the empty state changes the logarithm of a count of at least two by
at most one bit. The logarithm of the cubic overhead in a quadratic energy
cutoff is sublinear in the scaling parameter.
-/

namespace Fermion

open Filter Real
open scoped Topology

/-  Removing the empty state preserves the positive exponential growth rate. -/
theorem tendsto_label_log_of_states {H : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (h : Tendsto (fun n : ℕ ↦ logb 2 ((states (H n)).card) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ logb 2 (Fintype.card (Label (H n))) / n) atTop (𝓝 t) := by
  have hcount : ∀ᶠ n : ℕ in atTop, 2 ≤ (states (H n)).card := by
    filter_upwards [h.eventually (eventually_gt_nhds ht)] with n hn
    by_contra! hsmall
    interval_cases (states (H n)).card <;> simp at hn
  have hbounds : ∀ᶠ n : ℕ in atTop,
      logb 2 (states (H n)).card - 1 ≤ logb 2 (Fintype.card (Label (H n))) ∧
      logb 2 (Fintype.card (Label (H n))) ≤ logb 2 (states (H n)).card := by
    filter_upwards [hcount] with n hn
    rw [card_label]
    have hc : (2 : ℝ) ≤ (states (H n)).card := by exact_mod_cast hn
    have hp : (0 : ℝ) < (states (H n)).card - 1 := by linarith
    rw [Nat.cast_sub (by omega : 1 ≤ (states (H n)).card), Nat.cast_one]
    constructor
    · have hhalf := logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
          (show 0 < ((states (H n)).card : ℝ) / 2 by positivity)
          (show ((states (H n)).card : ℝ) / 2 ≤ (states (H n)).card - 1 by linarith)
      simpa [logb_div (show ((states (H n)).card : ℝ) ≠ 0 by positivity) (by norm_num : (2 : ℝ) ≠ 0),
        logb_self_eq_one] using hhalf
    · exact logb_le_logb_of_le (by norm_num) hp (by linarith)
  have hlow := h.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow h
  · filter_upwards [hbounds] with n hn
    simpa only [sub_div] using div_le_div_of_nonneg_right hn.1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  · filter_upwards [hbounds] with n hn
    exact div_le_div_of_nonneg_right hn.2 (Nat.cast_nonneg n)

/-  A cubic factor in a quadratically growing cutoff has zero log growth rate. -/
theorem tendsto_logb_cube_overhead {H : ℕ → ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hH : ∀ n : ℕ, (H n : ℝ) ≤ q * (n : ℝ) ^ 2) :
    Tendsto (fun n : ℕ ↦ logb 2 ((H n + 1 : ℕ) ^ 3) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ logb 2 (n : ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hup := (tendsto_const_div_atTop_nhds_zero_nat (logb 2 (q + 1))).add (hlog.const_mul 2)
  have hupper := hup.const_mul 3
  simp only [mul_zero, add_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Filter.Eventually.of_forall fun n ↦ div_nonneg
      (logb_nonneg (by norm_num) (by exact_mod_cast (Nat.one_le_pow 3 _ (by omega) : 1 ≤ (H n + 1) ^ 3)))
      (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hq' : 0 < q + 1 := by linarith
    have hm := logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
      (show 0 < (H n : ℝ) + 1 by positivity)
      (show (H n : ℝ) + 1 ≤ (q + 1) * (n : ℝ) ^ 2 by nlinarith [hH n])
    rw [logb_mul hq'.ne' (by positivity), logb_pow] at hm
    push_cast
    rw [logb_pow]
    push_cast at hm ⊢
    have hh := div_le_div_of_nonneg_right hm (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    simpa only [add_div, mul_div_assoc] using
      mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 3)

end Fermion

end

section -- Fermion/FermionScales

/-! # Logarithmic dimensions of the shifted fermionic crossing

At quadratic cutoffs the state-count asymptotic gives linear logarithmic
dimensions. Rounding the cutoffs and shifting the two intermediate energies
gives the two different square-root rates.
-/

noncomputable section

namespace Fermion

open Filter Real
open scoped Topology

private abbrev countCoefficient : ℝ := 2 * √fermionFreeEnergy / log 2

private theorem countCoefficient_pos : 0 < countCoefficient :=
  div_pos (mul_pos (by norm_num) (sqrt_pos.mpr fermionFreeEnergy_pos)) (log_pos (by norm_num))

private theorem tendsto_natCast_sq :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
  (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop

private theorem tendsto_floor_scaled (a : ℝ) :
    Tendsto (fun n : ℕ ↦ (⌊a * (n : ℝ) ^ 2⌋ : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) := by
  have he : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_sq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub he)
    (tendsto_const_nhds (x := a))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hn', sub_mul, inv_mul_cancel₀ hn'.ne']
    linarith [Int.lt_floor_add_one (a * (n : ℝ)^2)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)

/-  A positive quadratic energy rate determines the normalized logarithmic
state count, including for signed integer cutoffs which are eventually positive. -/
private theorem tendsto_states_log {B : ℕ → ℤ} {w : ℝ} (hw : 0 < w)
    (hB : Tendsto (fun n : ℕ ↦ (B n : ℝ) / 2 / (n : ℝ)^2) atTop
      (𝓝 (w / countCoefficient ^ 2))) :
    Tendsto (fun n : ℕ ↦ logb 2 ((states (B n)).card) / n) atTop (𝓝 (√w)) := by
  have hc := countCoefficient_pos
  let X (n : ℕ) : ℝ := (B n : ℝ) / 2
  have hp : 0 < w / countCoefficient ^ 2 := by positivity
  have hX : Tendsto X atTop atTop := by
    refine (hB.pos_mul_atTop hp tendsto_natCast_sq).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by positivity)
  have hs : Tendsto (fun n : ℕ ↦ √(X n) / n) atTop (𝓝 (√w / countCoefficient)) := by
    simpa only [Real.sqrt_div (show 0 ≤ w from hw.le), Real.sqrt_sq hc.le,
      Real.sqrt_div' _ (sq_nonneg (_ : ℝ)), Real.sqrt_sq (Nat.cast_nonneg _)] using hB.sqrt
  have ha := (tendsto_logb_fermionCount_div_sqrt.comp hX).mul hs
  change Tendsto _ _ (𝓝 (countCoefficient * (√w / countCoefficient))) at ha
  rw [show countCoefficient * (√w / countCoefficient) = √w by rw [mul_comm, div_mul_cancel₀ _ hc.ne']] at ha
  refine ha.congr' ?_
  filter_upwards [hX.eventually_gt_atTop 0] with n hn
  change logb 2 (fermionCount (X n)) / √(X n) * (√(X n) / n) = _
  rw [states_eq_fermionStates]
  unfold fermionCount
  field_simp [ne_of_gt (sqrt_pos.mpr hn)]
  rfl

private def scaledCutoff (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(2 * x ^ 2 / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋₊

private def scaledShift (δ : ℝ) (n : ℕ) : ℤ :=
  ⌊(δ / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋

private theorem scaledCutoff_le (x : ℝ) (n : ℕ) :
    (scaledCutoff x n : ℝ) ≤ (2 * x ^ 2 / countCoefficient ^ 2) * (n : ℝ)^2 :=
  Nat.floor_le (by positivity)

private theorem tendsto_scaledCutoff (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (scaledCutoff x n : ℝ) / 2 / (n : ℝ)^2) atTop
      (𝓝 (x ^ 2 / countCoefficient ^ 2)) := by
  have h := ((tendsto_nat_floor_mul_div_atTop
    (show 0 ≤ 2 * x ^ 2 / countCoefficient ^ 2 by positivity)).comp tendsto_natCast_sq).div_const 2
  convert h using 1
  · funext n
    dsimp [scaledCutoff]
    ring
  · congr 1
    ring

private theorem tendsto_scaledShift (δ : ℝ) :
    Tendsto (fun n : ℕ ↦ (scaledShift δ n : ℝ) / (n : ℝ)^2) atTop
      (𝓝 (δ / countCoefficient ^ 2)) :=
  tendsto_floor_scaled _

private theorem tendsto_shifted_cutoffs (t u δ : ℝ) :
    Tendsto (fun n : ℕ ↦ (((scaledCutoff u n : ℤ) + scaledCutoff t n +
      2 * scaledShift δ n : ℤ) : ℝ) / 2 / (n : ℝ)^2) atTop
        (𝓝 ((t^2 + u^2 + δ) / countCoefficient ^ 2)) ∧
    Tendsto (fun n : ℕ ↦ (((scaledCutoff u n : ℤ) + scaledCutoff t n -
      2 * scaledShift δ n : ℤ) : ℝ) / 2 / (n : ℝ)^2) atTop
        (𝓝 ((t^2 + u^2 - δ) / countCoefficient ^ 2)) := by
  have h := (tendsto_scaledCutoff t).add (tendsto_scaledCutoff u)
  constructor
  · convert h.add (tendsto_scaledShift δ) using 1
    · funext n
      push_cast
      ring
    · congr 1
      ring
  · convert h.sub (tendsto_scaledShift δ) using 1
    · funext n
      push_cast
      ring
    · congr 1
      ring

private theorem eventually_dim_pos {D : ℕ → ℕ} {l : ℝ} (hl : 0 < l)
    (h : Tendsto (fun n : ℕ ↦ logb 2 (D n) / n) atTop (𝓝 l)) :
    ∀ᶠ n in atTop, 0 < D n := by
  filter_upwards [h.eventually_const_lt hl] with n hn
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at hn

private theorem tendsto_logb_product {D Q : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (hD : Tendsto (fun n : ℕ ↦ logb 2 (D n) / n) atTop (𝓝 w))
    (hQ : Tendsto (fun n : ℕ ↦ logb 2 (Q n) / n) atTop (𝓝 0)) (hq : ∀ n, 0 < Q n) :
    Tendsto (fun n : ℕ ↦ logb 2 (Q n * D n : ℕ) / n) atTop (𝓝 w) := by
  refine (by simpa using hQ.add hD : Tendsto _ _ (𝓝 w)).congr' ?_
  filter_upwards [eventually_dim_pos hw hD] with n hn
  simp only [Nat.cast_mul, logb_mul (b := 2) (x := (Q n : ℝ)) (y := (D n : ℝ))
    (by exact_mod_cast (hq n).ne') (by exact_mod_cast hn.ne'), add_div]

/-  The label and state dimensions have the prescribed rates, and the two
tagged intermediate state spaces have the shifted square-root rates. -/
theorem exists_scaled_dimensions (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hlo : -(t^2 + u^2) < δ) (hhi : δ < t^2 + u^2) :
    ∃ (H E : ℕ → ℕ) (s : ℕ → ℤ),
      (∀ᶠ n in atTop, 0 < Fintype.card (Label (H n)) ∧ 0 < (states (E n)).card) ∧
      Tendsto (fun n : ℕ ↦ logb 2 (Fintype.card (Label (H n))) / n) atTop (𝓝 t) ∧
      Tendsto (fun n : ℕ ↦ logb 2 ((states (E n)).card) / n) atTop (𝓝 u) ∧
      Tendsto (fun n : ℕ ↦ logb 2 (((H n+1)^3 * (states ((E n : ℤ) + H n + 2*s n)).card : ℕ)) / n)
        atTop (𝓝 (√(t^2 + u^2 + δ))) ∧
      Tendsto (fun n : ℕ ↦ logb 2 (((H n+1)^3 * (states ((E n : ℤ) + H n - 2*s n)).card : ℕ)) / n)
        atTop (𝓝 (√(t^2 + u^2 - δ))) := by
  let H := scaledCutoff t
  let E := scaledCutoff u
  let s := scaledShift δ
  have hstate (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n : ℕ ↦ logb 2 ((states (scaledCutoff x n)).card) / n) atTop (𝓝 x) := by
    have hx' := @tendsto_states_log (fun n ↦ (scaledCutoff x n : ℤ)) (x^2) (by positivity)
      (by simpa only [Int.cast_natCast] using tendsto_scaledCutoff x)
    simpa only [sqrt_sq hx.le] using hx'
  have hlabel := tendsto_label_log_of_states ht (hstate t ht)
  have htag := tendsto_logb_cube_overhead (by positivity : 0 ≤ 2 * t^2 / countCoefficient^2)
    (scaledCutoff_le t)
  obtain ⟨hp, hm⟩ := tendsto_shifted_cutoffs t u δ
  refine ⟨H, E, s, (eventually_dim_pos ht hlabel).and (eventually_dim_pos hu (hstate u hu)),
    hlabel, hstate u hu, ?_, ?_⟩
  · exact tendsto_logb_product (sqrt_pos.mpr (by linarith)) (tendsto_states_log (by linarith) hp)
      (by simpa only [H, Nat.cast_pow] using htag) (fun _ ↦ by positivity)
  · exact tendsto_logb_product (sqrt_pos.mpr (by linarith)) (tendsto_states_log (by linarith) hm)
      (by simpa only [H, Nat.cast_pow] using htag) (fun _ ↦ by positivity)

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks

end
end
end

-- From the 4.36.0 mathematical port, Part025Wick.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick
section

/-! # Abstract Wick expansion, reversal and CAR

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Fermion/WickFields

/-! # Normal-ordered fields and single contractions

The creator and annihilator parts of each field take values in an associative
algebra. Commuting an annihilator through a normal product produces one term
for each removed field, with a sign determined by its position.
-/

namespace Fermion

open scoped BigOperators

variable {α k E : Type*} [CommRing k] [Ring E] [Algebra k E]

/-  Normal ordering puts the creator part of the first field on the left and
its annihilator part on the right, crossing every remaining field. -/
def normal (k : Type*) [CommRing k] [Algebra k E] (C A : α → E) : List α → E
  | [] => 1
  | f :: r => C f * normal k C A r + (-1 : k) ^ r.length • (normal k C A r * A f)

private def contractions (C A : α → E) (κ : α → α → k) (x : α) (r : List α) : E :=
  ∑ j : Fin r.length, ((-1 : k) ^ j.val * κ x r[j.val]) • normal k C A (r.eraseIdx j.val)

private theorem contractions_cons (C A : α → E) (κ : α → α → k) (x f : α) (r : List α) :
    contractions C A κ x (f :: r) = κ x f • normal k C A r -
      C f * contractions C A κ x r +
      (-1 : k) ^ r.length • (contractions C A κ x r * A f) := by
  classical
  unfold contractions
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero, List.eraseIdx_zero,
    Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ, normal, Finset.mul_sum,
    Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib, sub_eq_add_neg, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hlen : (r.eraseIdx j.val).length + 1 = r.length := by
    have hj := j.isLt
    rw [List.length_eraseIdx_of_lt j.isLt]
    omega
  have hsign : (-1 : k) ^ r.length = -((-1 : k) ^ (r.eraseIdx j.val).length) := by
    conv_lhs => rw [← hlen, pow_succ]
    simp
  simp [hsign, pow_succ, smul_add, smul_smul, mul_comm,
    mul_left_comm]

/-  The one-annihilator Wick identity. The summand with index `j` contracts
the annihilator against the field at position `j`. -/
theorem ann_mul_normal (C A : α → E) (κ : α → α → k)
    (hac : ∀ x y, A x * C y + C y * A x = algebraMap k E (κ x y))
    (haa : ∀ x y, A x * A y + A y * A x = 0) (x : α) (r : List α) :
    A x * normal k C A r = (-1 : k) ^ r.length • (normal k C A r * A x) +
      ∑ j : Fin r.length, ((-1 : k) ^ j.val * κ x r[j.val]) • normal k C A (r.eraseIdx j.val) := by
  change _ = _ + contractions C A κ x r
  induction r with
  | nil => simp [normal, contractions]
  | cons f r ih =>
    have hc := eq_sub_of_add_eq (hac x f)
    have ha := eq_neg_of_add_eq_zero_left (haa x f)
    rw [contractions_cons, normal, List.length_cons, pow_succ]
    simp only [mul_neg, mul_one, neg_smul, mul_add, mul_smul_comm, ← mul_assoc (A x), hc,
      sub_mul, mul_assoc (C f), ih, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, add_mul, smul_add, mul_assoc, ha, mul_neg, smul_neg]
    abel

end Fermion

end

section -- Fermion/WickOrder

/-! # Partial matchings in the product of two normal-ordered fermion words

A matching either retains the first field of the left word, or pairs it with
one remaining field of the right word and erases that field. The matched
scalar is central, and its sign counts the intervening fields.
-/

namespace Fermion

open scoped BigOperators

variable {α : Type*}

/-  Partial bipartite matchings of the positions of two words. -/
def Matching : List α → List α → Type
  | [], _ => Unit
  | _ :: l, r => Matching l r ⊕ Σ j : Fin r.length, Matching l (r.eraseIdx j.val)

instance matchingFintype : (l r : List α) → Fintype (Matching l r)
  | [], _ => inferInstanceAs (Fintype Unit)
  | _ :: l, r => by
    letI := matchingFintype l r
    letI (j : Fin r.length) := matchingFintype l (r.eraseIdx j.val)
    exact inferInstanceAs (Fintype (_ ⊕ Σ _ : Fin r.length, _))

namespace Matching

/-  All unmatched fields, in their original order across both blocks. -/
def residual : {l r : List α} → Matching l r → List α
  | [], r, _ => r
  | x :: _, _, .inl m => x :: residual m
  | _ :: _, _, .inr ⟨_, m⟩ => residual m

/-  The product of all scalar kernels, with the sign from bringing each matched
pair together in the order first-field then second-field. -/
def weight {k : Type*} [CommRing k] (κ : α → α → k) :
    {l r : List α} → Matching l r → k
  | [], _, _ => 1
  | _ :: _, _, .inl m => weight κ m
  | x :: l, r, .inr ⟨j, m⟩ =>
    ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) * weight κ m

/-  Erasing the two fields of a pair preserves the parity of the total length. -/
theorem residual_sign {k : Type*} [CommRing k] (l r : List α) (p : Matching l r) :
    (-1 : k) ^ (residual p).length = (-1 : k) ^ l.length * (-1 : k) ^ r.length := by
  induction l generalizing r with
  | nil => simp [residual]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · simpa [residual, pow_succ, mul_assoc, mul_comm, mul_left_comm] using
        congrArg (fun v : k ↦ v * (-1)) (ih r p)
    · rw [residual, ih]
      have h := j.isLt
      have hlen : (r.eraseIdx j.val).length + 1 = r.length := by
        rw [List.length_eraseIdx_of_lt h]
        omega
      rw [List.length_cons, ← congrArg (fun n : ℕ ↦ (-1 : k) ^ n) hlen, pow_succ, pow_succ]
      ring

end Matching

variable {k E : Type*} [CommRing k] [Ring E] [Algebra k E]

/-  Evaluate each signed matching on an arbitrary function of its residual word. -/
def wickSum (κ : α → α → k) (H : List α → E) (l r : List α) : E :=
  ∑ p : Matching l r, p.weight κ • H p.residual

private theorem wickSum_cons (κ : α → α → k) (H : List α → E) (x : α) (l r : List α) :
    wickSum κ H (x :: l) r = wickSum κ (fun w ↦ H (x :: w)) l r +
      ∑ j : Fin r.length, ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) •
        wickSum κ H l (r.eraseIdx j.val) := by
  unfold wickSum
  change (∑ p : Matching l r ⊕ (Σ j : Fin r.length, Matching l (r.eraseIdx j.val)), _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Matching.residual, Matching.weight, Finset.smul_sum, smul_smul]

variable (C A : α → E) (κ : α → α → k)

private theorem wickSum_normal_cons (x : α) (l r : List α) :
    wickSum κ (fun w ↦ normal k C A (x :: w)) l r =
      C x * wickSum κ (normal k C A) l r + ((-1 : k)^l.length * (-1 : k)^r.length) •
        (wickSum κ (normal k C A) l r * A x) := by
  simp only [wickSum, normal, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [Matching.residual_sign, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul,
    mul_comm (m.weight κ) _]

/-  The finite Wick expansion for two normal products. Each incomplete matching
contracts only pairs between the two blocks, and the remaining fields stay
inside a single normal product in their original order. -/
theorem normal_mul_normal
    (hac : ∀ x y, A x * C y + C y * A x = algebraMap k E (κ x y))
    (haa : ∀ x y, A x * A y + A y * A x = 0) (l r : List α) :
    normal k C A l * normal k C A r =
      ∑ p : Matching l r, p.weight κ • normal k C A p.residual := by
  change _ = wickSum κ (normal k C A) l r
  induction l generalizing r with
  | nil =>
    change (1 : E) * normal k C A r = ∑ _ : Unit, (1 : k) • normal k C A r
    simp
  | cons x l ih =>
    rw [normal, wickSum_cons, wickSum_normal_cons, ← ih]
    simp_rw [← ih]
    rw [add_mul, smul_mul_assoc, mul_assoc, mul_assoc, ann_mul_normal C A κ hac haa, mul_add,
      smul_add, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul, mul_assoc, add_assoc]
    simp only [mul_smul_comm, smul_smul]

end Fermion

end

section -- Fermion/WickSkew

/-! # Exchange of blocks in a normal-ordered fermion word

Exchanging adjacent fields inside a normal product negates it. Consequently,
two consecutive blocks may be exchanged with sign `(-1)^(length₁*length₂)`.
-/

namespace Fermion

variable (k : Type*) {α E : Type*} [CommRing k] [Ring E] [Algebra k E]
variable (C A : α → E)
variable (hcc : ∀ x y, C x * C y + C y * C x = 0)
variable (haa : ∀ x y, A x * A y + A y * A x = 0)

private theorem normal_prefix_smul (p l r : List α) (a : k) (hlen : l.length = r.length)
    (h : normal k C A l = a • normal k C A r) :
    normal k C A (p ++ l) = a • normal k C A (p ++ r) := by
  induction p with
  | nil => exact h
  | cons x p ih =>
    simp only [List.cons_append, normal, ih, List.length_append, hlen,
      mul_smul_comm, smul_mul_assoc, smul_add]
    rw [smul_comm]

include hcc haa in
/-  Adjacent exchange in any context of the word. -/
theorem normal_swap_adjacent (p : List α) (x y : α) (s : List α) :
    normal k C A (p ++ x :: y :: s) = -normal k C A (p ++ y :: x :: s) := by
  have hc := eq_neg_of_add_eq_zero_left (hcc x y)
  have ha := eq_neg_of_add_eq_zero_left (haa y x)
  rw [← neg_one_smul k]
  apply normal_prefix_smul <;> try rfl
  simp only [normal, one_smul, List.length_cons, pow_succ, mul_neg, mul_one, neg_smul,
    mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc, ← mul_assoc (C x) (C y), hc,
    neg_mul, mul_assoc, ha, smul_neg]
  abel

include hcc haa in
private theorem normal_move_one (p : List α) (x : α) (r s : List α) :
    normal k C A (p ++ x :: (r ++ s)) =
      (-1 : k) ^ r.length • normal k C A (p ++ r ++ x :: s) := by
  induction r generalizing p with
  | nil => simp
  | cons y r ih =>
    simp only [List.cons_append, List.length_cons, pow_succ, mul_neg, mul_one, neg_smul]
    rw [normal_swap_adjacent k C A hcc haa]
    simpa [List.append_assoc] using congrArg Neg.neg (ih (p ++ [y]))

include hcc haa in
/-  Exchange of consecutive subwords with an arbitrary initial segment and suffix. -/
theorem normal_swap_blocks (p l r s : List α) :
    normal k C A (p ++ l ++ r ++ s) =
      (-1 : k) ^ (l.length * r.length) • normal k C A (p ++ r ++ l ++ s) := by
  induction l generalizing p with
  | nil => simp
  | cons x l ih =>
    have step₁ := ih (p ++ [x])
    have step₂ := normal_move_one k C A hcc haa p x r (l ++ s)
    simp only [List.append_assoc, List.nil_append, List.cons_append] at step₁
    simp only [List.append_assoc, List.length_cons, Nat.succ_mul, pow_add, List.cons_append] at step₂ ⊢
    rw [step₁, step₂, smul_smul]

include hcc haa in
/-  Exchange the two blocks of a normal-ordered word. -/
theorem normal_append_swap (l r : List α) :
    normal k C A (l ++ r) = (-1 : k) ^ (l.length * r.length) • normal k C A (r ++ l) := by
  simpa using normal_swap_blocks k C A hcc haa [] l r []

end Fermion

end

section -- Fermion/WickReversal

/-! # Interchanging the two blocks of a Wick matching -/

namespace Fermion.Matching

variable {α : Type*}

/-  Keep a new first field of the right block unpaired. -/
def skipCol (x : α) : {l r : List α} → Matching l r → Matching l (x :: r)
  | [], _, _ => ()
  | _ :: _, _, .inl p => .inl (skipCol x p)
  | _ :: _, _, .inr ⟨j, p⟩ => .inr ⟨j.succ, skipCol x p⟩

/-  Insert a pair joining the row at position `j` to a new right-hand field `x`. -/
def pairAt (x : α) : {l r : List α} → (j : Fin l.length) →
    Matching (l.eraseIdx j.val) r → Matching l (x :: r)
  | [], _, j, _ => Fin.elim0 j
  | _ :: _, _, ⟨0, _⟩, p => .inr ⟨0, p⟩
  | _ :: l, r, ⟨j+1, h⟩, p =>
    match (p : Matching (_ :: l.eraseIdx j) r) with
    | .inl q => .inl (pairAt x ⟨j, Nat.lt_of_succ_lt_succ h⟩ q)
    | .inr ⟨k,q⟩ => .inr ⟨k.succ, pairAt x ⟨j, Nat.lt_of_succ_lt_succ h⟩ q⟩

/-  The empty matching against a block of length zero. -/
def noCols : (l : List α) → Matching l []
  | [] => ()
  | _ :: l => .inl (noCols l)

/-  The same edges, with the left and right blocks exchanged. -/
def reverse : {l r : List α} → Matching l r → Matching r l
  | [], r, _ => noCols r
  | x :: _, _, .inl p => skipCol x (reverse p)
  | x :: _, _, .inr ⟨j,p⟩ => pairAt x j (reverse p)

end Fermion.Matching

end

section -- Fermion/WickResidual

/-! # Ordered unmatched fields under exchange of the two Wick blocks -/

namespace Fermion.Matching

variable {α : Type*}

/-  The fields of the left word that survive the contractions, in their original order. -/
def leftRest : {l r : List α} → Matching l r → List α
  | [], _, _ => []
  | x :: _, _, .inl p => x :: leftRest p
  | _ :: _, _, .inr ⟨_,p⟩ => leftRest p

/-  The fields of the right word that survive the contractions, in their original order. -/
def rightRest : {l r : List α} → Matching l r → List α
  | [], r, _ => r
  | _ :: _, _, .inl p => rightRest p
  | _ :: _, _, .inr ⟨_,p⟩ => rightRest p

theorem residual_eq_append {l r : List α} (p : Matching l r) :
    p.residual = p.leftRest ++ p.rightRest := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [residual, leftRest, rightRest, ih]

private theorem rest_skipCol (x : α) {l r : List α} (p : Matching l r) :
    (skipCol x p).leftRest = p.leftRest ∧ (skipCol x p).rightRest = x :: p.rightRest := by
  induction l generalizing r with
  | nil => exact ⟨rfl,rfl⟩
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [skipCol, leftRest, rightRest, (ih p).1, (ih p).2]

private theorem rest_pairAt (x : α) {l r : List α} (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) :
    (pairAt x j p).leftRest = p.leftRest ∧ (pairAt x j p).rightRest = p.rightRest := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨_|j,hj⟩ := j
    · exact ⟨rfl,rfl⟩
    · change Matching (y :: l.eraseIdx j) r at p
      rcases p with p | ⟨k,p⟩ <;>
        simpa [pairAt, leftRest, rightRest] using ih ⟨j, Nat.lt_of_succ_lt_succ hj⟩ p

private theorem rest_noCols (l : List α) :
    (noCols l).leftRest = l ∧ (noCols l).rightRest = [] := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons x l ih => simp [noCols, leftRest, rightRest, ih]

private theorem rest_reverse {l r : List α} (p : Matching l r) :
    p.reverse.leftRest = p.rightRest ∧ p.reverse.rightRest = p.leftRest := by
  induction l generalizing r with
  | nil => exact rest_noCols r
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [reverse, leftRest, rightRest, (rest_skipCol x p.reverse).1,
        (rest_skipCol x p.reverse).2, (ih p).1, (ih p).2, and_self]
    · simpa only [reverse, leftRest, rightRest, (rest_pairAt x j p.reverse).1,
        (rest_pairAt x j p.reverse).2] using ih p

/-  Exchanging the two blocks preserves the unmatched right fields as the new left word. -/
@[simp] theorem leftRest_reverse {l r : List α} (p : Matching l r) :
    p.reverse.leftRest = p.rightRest := (rest_reverse p).1

/-  Exchanging the two blocks preserves the unmatched left fields as the new right word. -/
@[simp] theorem rightRest_reverse {l r : List α} (p : Matching l r) :
    p.reverse.rightRest = p.leftRest := (rest_reverse p).2

end Fermion.Matching

end

section -- Fermion/WickReversalSign

/-! # Signs of Wick contractions under exchange of the blocks -/

namespace Fermion.Matching

variable {α k : Type*} [CommRing k]

/-  The number of contracted pairs. -/
def edges : {l r : List α} → Matching l r → ℕ
  | [], _, _ => 0
  | _ :: _, _, .inl p => edges p
  | _ :: _, _, .inr ⟨_,p⟩ => edges p + 1

theorem edges_le {l r : List α} (p : Matching l r) : edges p ≤ l.length ∧ edges p ≤ r.length := by
  induction l generalizing r with
  | nil => simp [edges]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · have := ih p
      simp only [edges, List.length_cons]
      omega
    · have h := ih p
      rw [List.length_eraseIdx_of_lt j.isLt] at h
      have := j.isLt
      simp only [edges, List.length_cons]
      omega

@[simp] theorem edges_skipCol (x : α) {l r : List α} (p : Matching l r) :
    edges (skipCol x p) = edges p := by
  induction l generalizing r with
  | nil => rfl
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [skipCol, edges, ih]

@[simp] theorem edges_pairAt (x : α) {l r : List α} (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) : edges (pairAt x j p) = edges p + 1 := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨_|j,hj⟩ := j
    · rfl
    · change Matching (y :: l.eraseIdx j) r at p
      rcases p with p | ⟨k,p⟩ <;> simp [pairAt, edges, ih]

@[simp] theorem edges_noCols (l : List α) : edges (noCols l) = 0 := by
  induction l <;> simp [noCols, edges, *]

@[simp] theorem edges_reverse {l r : List α} (p : Matching l r) : edges (reverse p) = edges p := by
  induction l generalizing r with
  | nil => simp [reverse, edges]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [reverse, edges, ih]

theorem weight_skipCol (κ : α → α → k) (x : α) {l r : List α} (p : Matching l r) :
    weight κ (skipCol x p) = (-1 : k) ^ edges p * weight κ p := by
  induction l generalizing r with
  | nil => simp [weight, edges]
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩
    · simp [skipCol, weight, edges, ih]
    · simp only [skipCol, weight, edges, Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ, ih, pow_succ]
      ring

theorem weight_pairAt (κ : α → α → k) (x : α) {l r : List α} (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) :
    weight κ (pairAt x j p) = (-1 : k) ^ (l.length - (j.val + 1)) * κ l[j.val] x * weight κ p := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨_|j,hj⟩ := j
    · simp [pairAt, weight]
    · change Matching (y :: l.eraseIdx j) r at p
      have hlt : j < l.length := Nat.lt_of_succ_lt_succ hj
      have hlen : l.length = (l.eraseIdx j).length + 1 := by rw [List.length_eraseIdx_of_lt hlt]; omega
      rcases p with p | ⟨t,p⟩
      · simp [pairAt, weight, ih]
      · simp only [pairAt, weight, Fin.val_succ, List.getElem_cons_succ, List.length_cons,
          Nat.add_sub_add_right, List.eraseIdx_cons_succ, ih, pow_succ]
        rw [show (-1 : k)^l.length = (-1)^(l.eraseIdx j).length * (-1) by rw [hlen, pow_succ]]
        ring

@[simp] theorem weight_noCols (κ : α → α → k) (l : List α) : weight κ (noCols l) = 1 := by
  induction l <;> simp [noCols, weight, *]

private theorem sign_skip {l r q : ℕ} (hl : q ≤ l) (hr : q ≤ r) :
    (-1 : k)^q * (-1)^(l*r + (l-q)*(r-q)) =
      (-1)^((l+1)*r + (l+1-q)*(r-q)) := by
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (R := k) ((l+1)*r + _)]
  congr 1
  rw [show l+1-q = (l-q)+1 by omega, Nat.add_mul, Nat.add_mul]
  simp only [one_mul]
  omega

private theorem sign_pair {l r q j : ℕ} (hj : j ≤ r) :
    ((-1 : k)^(r-j) * (-1)) * (-1)^(l*r + (l-q)*(r-q)) =
      (-1)^((l+1)*(r+1) + (l-q)*(r-q)) * ((-1)^l * (-1)^j) := by
  rw [← pow_succ, ← pow_add, ← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two (R := k) ((l+1)*(r+1) + (l-q)*(r-q) + _)]
  congr 1
  simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one]
  omega

/-  In the reversed term each edge has been reoriented. With a minus sign
on that reversed kernel, the remaining sign is the product of the original
block-exchange sign and the sign exchanging the two blocks of unpaired fields. -/
theorem weight_reverse (κ : α → α → k) {l r : List α} (p : Matching l r) :
    weight (fun x y ↦ -κ y x) (reverse p) =
      (-1 : k)^(l.length*r.length + (l.length-edges p)*(r.length-edges p)) * weight κ p := by
  induction l generalizing r with
  | nil => simp [reverse, weight, edges]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [reverse, weight_skipCol, edges_reverse, ih, edges, weight, List.length_cons,
        ← mul_assoc, sign_skip (edges_le p).1 (edges_le p).2]
    · simp only [reverse, weight_pairAt, ih, edges, weight, List.length_cons]
      let t := (r.eraseIdx j.val).length
      have ht : r.length = t + 1 := by
        dsimp [t]
        rw [List.length_eraseIdx_of_lt j.isLt]
        have := j.isLt
        omega
      have hj : j.val ≤ t := by have := j.isLt; omega
      have he := sign_pair (k := k) (l := l.length) (q := edges p) hj
      have hr : r.length - (j.val+1) = t-j.val := by omega
      have hb : r.length - (edges p+1) = t-edges p := by omega
      rw [hr, hb, Nat.add_sub_add_right]
      rw [show (l.length+1)*r.length = (l.length+1)*(t+1) by rw [ht]]
      change (-1 : k) ^ (t-↑j) * -κ x r[↑j] *
          ((-1) ^ (l.length*t + (l.length-edges p)*(t-edges p)) * weight κ p) = _
      linear_combination he * κ x r[↑j] * weight κ p

end Fermion.Matching

end

section -- Fermion/WickResidualLength

/-! # Lengths of the unmatched Wick blocks -/

namespace Fermion.Matching

variable {α : Type*}

private theorem length_rest_add_edges {l r : List α} (p : Matching l r) :
    p.leftRest.length + p.edges = l.length ∧ p.rightRest.length + p.edges = r.length := by
  induction l generalizing r with
  | nil => simp [leftRest, rightRest, edges]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · obtain ⟨hl, hr⟩ := ih p
      simp only [leftRest, rightRest, edges, List.length_cons]
      omega
    · obtain ⟨hl, hr⟩ := ih p
      rw [List.length_eraseIdx_of_lt j.isLt] at hr
      have := j.isLt
      simp only [leftRest, rightRest, edges, List.length_cons]
      omega

theorem leftRest_length {l r : List α} (p : Matching l r) :
    p.leftRest.length = l.length - p.edges := by
  have := (length_rest_add_edges p).1
  omega

theorem rightRest_length {l r : List α} (p : Matching l r) :
    p.rightRest.length = r.length - p.edges := by
  have := (length_rest_add_edges p).2
  omega

end Fermion.Matching

end

section -- Fermion/WickReversalEquiv

/-! # Reversing a incomplete Wick matching twice -/

namespace Fermion.Matching

variable {α : Type*}

@[simp] theorem reverse_skipCol (x : α) (l r : List α) (p : Matching l r) :
    reverse (skipCol x p) = (.inl (reverse p) : Matching (x :: r) l) := by
  induction l generalizing r with
  | nil => rfl
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [skipCol, reverse, ih]; rfl
    · exact (congrArg (pairAt (l := x :: r) (r := l) y j.succ) (ih _ p)).trans rfl

@[simp] theorem reverse_pairAt (x : α) (l r : List α) (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) :
    reverse (pairAt x j p) = (.inr ⟨j, reverse p⟩ : Matching (x :: r) l) := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨j, hj⟩ := j
    cases j with
    | zero => rfl
    | succ j =>
      change Matching (y :: l.eraseIdx j) r at p
      rcases p with p | ⟨k,p⟩
      · simp only [pairAt, reverse, skipCol, ih]
        rfl
      · exact (congrArg (pairAt (l := x :: r) (r := l) y k.succ)
          (ih _ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ p)).trans rfl

@[simp] theorem reverse_reverse (l r : List α) (p : Matching l r) : reverse (reverse p) = p := by
  induction l generalizing r with
  | nil => exact Subsingleton.elim (α := Unit) _ _
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [reverse, reverse_skipCol, ih]; rfl
    · simp only [reverse, reverse_pairAt, ih]; rfl

/-  Interchanging blocks induces a bijection on all incomplete Wick matchings. -/
def reverseEquiv (l r : List α) : Matching l r ≃ Matching r l where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse l r
  right_inv := reverse_reverse r l

end Fermion.Matching

end

section -- Fermion/WickReversalTerms

/-! # Block exchange in the Wick expansion -/

namespace Fermion

variable {α k E : Type*} [CommRing k] [Ring E] [Algebra k E]
variable (C A : α → E)
variable (hcc : ∀ x y, C x * C y + C y * C x = 0)
variable (haa : ∀ x y, A x * A y + A y * A x = 0)

include hcc haa in
/-  With the kernel reoriented, each reversed term equals its forward term
times the sign of the block interchange. -/
theorem wickTerm_reverse (κ : α → α → k) {l r : List α} (p : Matching l r) :
    p.reverse.weight (fun x y ↦ -κ y x) • normal k C A p.reverse.residual =
      (-1 : k)^(l.length*r.length) • (p.weight κ • normal k C A p.residual) := by
  rw [Matching.weight_reverse, p.reverse.residual_eq_append, p.residual_eq_append,
    Matching.leftRest_reverse, Matching.rightRest_reverse,
    normal_append_swap k C A hcc haa p.leftRest p.rightRest, p.leftRest_length, p.rightRest_length,
    pow_add, smul_smul, smul_smul]
  congr 1
  ring

include hcc haa in
/-  Reindexing by the reversed matching exchanges the Wick sums with the
single sign for swapping the original blocks. -/
theorem wickSum_reverse (κ : α → α → k) (l r : List α) :
    wickSum (fun x y ↦ -κ y x) (normal k C A) r l =
      (-1 : k)^(l.length*r.length) • wickSum κ (normal k C A) l r := by
  unfold wickSum
  rw [Finset.smul_sum, ← (Matching.reverseEquiv l r).sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  exact wickTerm_reverse C A hcc haa κ p

end Fermion

end

section -- Fermion/CARWeighted

/-! # Fermionic anticommutation for finite superpositions of modes

A finite linear combination of creation or deletion modes preserves the
anticommutation rules by bilinearity. The mixed contraction is the scalar
dot product of the two coefficient families.
-/

namespace Fermion

open Finset

variable {k E ι : Type*} [CommRing k] [Ring E] [Algebra k E] [Fintype ι]

/-  Bilinearity of the anticommutator over a finite set of modes. -/
private theorem weighted_anticommutator (a c : ι → E) (v w : ι → k) :
    (∑ i, v i • a i) * (∑ j, w j • c j) + (∑ j, w j • c j) * (∑ i, v i • a i) =
      ∑ i, ∑ j, (v i * w j) • (a i * c j + c j * a i) := by
  simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, smul_add]
  rw [Finset.sum_comm (f := fun j i ↦ (w j * v i) • (a i * c j)),
    ← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by simp [Finset.sum_add_distrib, mul_comm]

/-  Two linear combinations of mutually anticommuting modes anticommute. -/
theorem weighted_same_modes (a : ι → E) (h : ∀ i j, a i * a j + a j * a i = 0)
    (v w : ι → k) :
    (∑ i, v i • a i) * (∑ j, w j • a j) + (∑ j, w j • a j) * (∑ i, v i • a i) = 0 := by
  rw [weighted_anticommutator]
  simp [h]

/-  The mixed creation–deletion contraction is the scalar pairing of the coefficients. -/
theorem weighted_mixed_modes [DecidableEq ι] (a c : ι → E)
    (h : ∀ i j, a i * c j + c j * a i = if i = j then 1 else 0) (v w : ι → k) :
    (∑ i, v i • a i) * (∑ j, w j • c j) + (∑ j, w j • c j) * (∑ i, v i • a i) =
      algebraMap k E (∑ i, v i * w i) := by
  rw [weighted_anticommutator]
  simp [h, smul_ite, Algebra.algebraMap_eq_smul_one]

end Fermion

end

section -- Fermion/CARSign

/-! # Signs of the ordered fermion basis

Changing the occupation of mode `j` reverses the wedge sign at `i` exactly
when `j < i`.
-/

namespace Fermion

open Finset

theorem wedgeSign_insert (i : ℕ) {s : State} {j : ℕ} (hj : j ∉ s) :
    wedgeSign i (insert j s) = (if j < i then -1 else 1) * wedgeSign i s := by
  by_cases hji : j < i
  · simp [wedgeSign, filter_insert, hji, Finset.notMem_mono (filter_subset _ _) hj, pow_succ]
  · simp [wedgeSign, filter_insert, hji]

theorem wedgeSign_erase (i : ℕ) {s : State} {j : ℕ} (hj : j ∈ s) :
    wedgeSign i (s.erase j) = (if j < i then -1 else 1) * wedgeSign i s := by
  have h := wedgeSign_insert i (s := s.erase j) (j := j) (notMem_erase _ _)
  rw [insert_erase hj] at h
  rw [h]
  split <;> simp

theorem wedgeSign_mul_self (i : ℕ) (s : State) : wedgeSign i s * wedgeSign i s = 1 := by
  simp [wedgeSign, ← mul_pow]

end Fermion

end

section -- Fermion/Fock

/-! # Finite fermion creation and annihilation matrices

The basis vectors are ordered subsets of the modes below a finite cutoff.
Inserting or erasing a mode has the sign of sorting it past the smaller occupied modes.
-/

namespace Fermion

open Finset
open scoped BigOperators

abbrev FockState (N : ℕ) := ↥((range N).powerset)

def FockState.erase {N : ℕ} (S : FockState N) (r : ℕ) : FockState N :=
  ⟨S.val.erase r, mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp S.property))⟩

def FockState.insert {N : ℕ} (S : FockState N) (r : Fin N) : FockState N :=
  ⟨Insert.insert r.val S.val, mem_powerset.mpr <|
    insert_subset (mem_range.mpr r.isLt) (mem_powerset.mp S.property)⟩

variable (K : Type*) [CommRing K] {N : ℕ}

/-  Exterior multiplication by the basis vector at mode `r`. -/
def creation (r : Fin N) : Matrix (FockState N) (FockState N) K := Matrix.of fun α β ↦
  if r.val ∈ α.val then if α.erase r = β then (wedgeSign r α.val : K) else 0 else 0

/-  Contraction against the basis vector at mode `r`. -/
def annihilation (r : Fin N) : Matrix (FockState N) (FockState N) K := (creation K r).transpose

theorem creation_apply (r : Fin N) (α β : FockState N) :
    creation K r α β =
      if r.val ∈ α.val then if α.erase r = β then (wedgeSign r α.val : K) else 0 else 0 := rfl

theorem annihilation_apply (r : Fin N) (α β : FockState N) :
    annihilation K r α β =
      if r.val ∈ α.val then 0 else if α.insert r = β then (wedgeSign r α.val : K) else 0 := by
  change creation K r β α = _
  rw [creation_apply]
  by_cases hβ : r.val ∈ β.val
  · by_cases h : β.erase r = α
    · subst α
      have he : (β.erase r).insert r = β := Subtype.ext (insert_erase hβ)
      simp [hβ, he, show (β.erase r).val = β.val.erase r.val from rfl, wedgeSign_erase _ hβ]
    · by_cases ha : r.val ∈ α.val
      · simp [hβ, h, ha]
      · have hi : α.insert r ≠ β := by
          intro he
          apply h
          apply Subtype.ext
          have he' := congrArg Subtype.val he
          change insert r.val α.val = β.val at he'
          change β.val.erase r.val = α.val
          rw [← he', erase_insert ha]
        simp [hβ, h, ha, hi]
  · have hi : α.insert r ≠ β := by
      intro he
      apply hβ
      rw [← he]
      exact mem_insert_self _ _
    simp [hβ, hi]

theorem creation_mul_apply (r : Fin N) (B : Matrix (FockState N) (FockState N) K)
    (α β : FockState N) :
    (creation K r * B) α β =
      if r.val ∈ α.val then (wedgeSign r α.val : K) * B (α.erase r) β else 0 := by
  classical
  by_cases h : r.val ∈ α.val <;> simp [Matrix.mul_apply, creation_apply, h, ite_mul]

theorem mul_annihilation_apply (r : Fin N) (B : Matrix (FockState N) (FockState N) K)
    (α β : FockState N) :
    (B * annihilation K r) α β =
      if r.val ∈ β.val then B α (β.erase r) * (wedgeSign r β.val : K) else 0 := by
  classical
  by_cases h : r.val ∈ β.val <;>
    simp [Matrix.mul_apply, annihilation, creation_apply, h, mul_ite]

theorem annihilation_mul_apply (r : Fin N) (B : Matrix (FockState N) (FockState N) K)
    (α β : FockState N) :
    (annihilation K r * B) α β =
      if r.val ∈ α.val then 0 else (wedgeSign r α.val : K) * B (α.insert r) β := by
  classical
  by_cases h : r.val ∈ α.val <;> simp [Matrix.mul_apply, annihilation_apply, h, ite_mul]

/-  Two creations anticommute, including the repeated-mode case. -/
theorem creation_mul_creation (i j : Fin N) :
    creation K i * creation K j + creation K j * creation K i = 0 := by
  ext α β
  change (creation K i * creation K j) α β + (creation K j * creation K i) α β = 0
  simp only [creation_mul_apply, creation_apply]
  have herase (r s : ℕ) : (α.erase r).erase s = (α.erase s).erase r :=
    Subtype.ext erase_right_comm
  have hval (r : ℕ) : (α.erase r).val = α.val.erase r := rfl
  by_cases hij : i.val = j.val
  · have h : i = j := Fin.ext hij
    subst j
    simp [hval]
  · have hji := Ne.symm hij
    by_cases hi : i.val ∈ α.val <;> by_cases hj : j.val ∈ α.val <;>
      simp [hi, hj, hval, hij, hji, herase i j]
    split
    · rw [wedgeSign_erase _ hi, wedgeSign_erase _ hj]
      rcases lt_or_gt_of_ne hij with h | h <;> simp [h, not_lt.mpr h.le] <;> ring
    · simp

/-  Two annihilations anticommute. -/
theorem annihilation_mul_annihilation (i j : Fin N) :
    annihilation K i * annihilation K j + annihilation K j * annihilation K i = 0 := by
  simpa only [annihilation, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_zero]
    using congrArg Matrix.transpose (creation_mul_creation K j i)

/-  Creating a mode and contracting a mode have anticommutator equal to the
identity for coincident modes and zero for distinct modes. -/
theorem annihilation_mul_creation (r s : Fin N) :
    annihilation K r * creation K s + creation K s * annihilation K r =
      if r = s then 1 else 0 := by
  classical
  ext α β
  rw [Matrix.add_apply, annihilation_mul_apply, creation_mul_apply]
  by_cases hrs : r = s
  · subst s
    rw [ite_eq_left (rfl : r = r), Matrix.one_apply]
    have hsq : (wedgeSign r α.val : K) * (wedgeSign r α.val : K) = 1 := by
      rw [← Int.cast_mul, wedgeSign_mul_self, Int.cast_one]
    by_cases h : r.val ∈ α.val
    · have he : (α.erase r).insert r = α := Subtype.ext (insert_erase h)
      simp [h, annihilation_apply, show (α.erase r).val = α.val.erase r.val from rfl,
        he, wedgeSign_erase _ h, mul_ite, hsq]
    · have he : (α.insert r).erase r = α := Subtype.ext (erase_insert h)
      simp [h, creation_apply, show (α.insert r).val = insert r.val α.val from rfl,
        he, wedgeSign_insert _ h, mul_ite, hsq]
  · have hn : r.val ≠ s.val := fun h ↦ hrs (Fin.ext h)
    have hins : (α.insert r).val = insert r.val α.val := rfl
    have hera : (α.erase s).val = α.val.erase s.val := rfl
    have hcomm : (α.insert r).erase s = (α.erase s).insert r := Subtype.ext (erase_insert_of_ne hn)
    rw [ite_eq_right hrs, Matrix.zero_apply]
    by_cases hr : r.val ∈ α.val <;> by_cases hs : s.val ∈ α.val <;>
      simp [hr, hs, creation_apply, annihilation_apply, hins, hera, hn, hn.symm, hcomm]
    by_cases hb : (α.erase s).insert r = β
    · rw [ite_eq_left hb, ite_eq_left hb, wedgeSign_insert _ hr, wedgeSign_erase _ hs]
      rcases lt_or_gt_of_ne hn with h | h
      · simp [h, not_lt_of_gt h, mul_comm]
      · simp [h, not_lt_of_gt h, mul_comm]
    · simp [hb]

end Fermion

end

section -- Fermion/WickContraction

/-! # Scalar contractions between finite fermionic fields -/

namespace Fermion

/-  The scalar obtained when the annihilation part of one field crosses the
creation part of the other, with the modes truncated at `N`. -/
noncomputable def contractionPolynomial (N : ℕ) (f g : FieldLabel) : LaurentPolynomial ℤ :=
  ∑ r : Fin N, annihilationCoeff f r.val * creationCoeff g r.val

end Fermion

end

section -- Fermion/WickFinite

/-! # Finite exterior-algebra matrices for the Laurent fields -/

noncomputable section
namespace Fermion

/-  Creation part of a differentiated field with modes below `N`. -/
def creationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, creationCoeff f r.val • creation (LaurentPolynomial ℤ) r

/-  Annihilation part of a differentiated field with modes below `N`. -/
def annihilationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, annihilationCoeff f r.val • annihilation (LaurentPolynomial ℤ) r

end Fermion

end

end

section -- Fermion/WickFiniteExpansion

/-! # Wick expansion of the truncated differentiated fields -/

noncomputable section
namespace Fermion

open scoped BigOperators

theorem creationField_anticommute (N : ℕ) (f g : FieldLabel) :
    creationField N f * creationField N g + creationField N g * creationField N f = 0 :=
  weighted_same_modes _ (creation_mul_creation (LaurentPolynomial ℤ)) _ _

theorem annihilationField_anticommute (N : ℕ) (f g : FieldLabel) :
    annihilationField N f * annihilationField N g + annihilationField N g * annihilationField N f = 0 :=
  weighted_same_modes _ (annihilation_mul_annihilation (LaurentPolynomial ℤ)) _ _

theorem annihilationField_creationField (N : ℕ) (f g : FieldLabel) :
    annihilationField N f * creationField N g + creationField N g * annihilationField N f =
      algebraMap (LaurentPolynomial ℤ) _ (contractionPolynomial N f g) :=
  weighted_mixed_modes _ _ (annihilation_mul_creation (LaurentPolynomial ℤ)) _ _

/-  Wick expansion for the actual exterior-algebra operators at finite cutoff. -/
theorem finite_normal_mul_normal (N : ℕ) (l r : List FieldLabel) :
    normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) l *
      normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) r =
      ∑ p : Matching l r, p.weight (contractionPolynomial N) •
        normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) p.residual :=
  normal_mul_normal _ _ _ (annihilationField_creationField N) (annihilationField_anticommute N) l r

/-  Exchanging two consecutive normal subwords gives the parity of the block exchange. -/
theorem finite_normal_append_swap (N : ℕ) (l r : List FieldLabel) :
    normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (l ++ r) =
      (-1 : LaurentPolynomial ℤ) ^ (l.length * r.length) •
        normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (r ++ l) :=
  normal_append_swap _ _ _ (creationField_anticommute N) (annihilationField_anticommute N) l r

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks

end
end
end

