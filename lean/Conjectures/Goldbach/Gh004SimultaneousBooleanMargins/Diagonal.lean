import Conjectures.Goldbach.Gh004SimultaneousBooleanMargins.Basis
import Conjectures.Goldbach.Gh004SimultaneousBooleanMargins.Scalar

open Finset
namespace Margins

def coeff (k : ℕ) (A : S) (i : ℕ) :=
  if A.card ≤ i then Nat.choose (k-A.card) (i-A.card) else 0

def dataSum (n : ℕ) (b : S → ℕ) (A : S) (i : ℕ) :=
  ∑ T ∈ (L n i).filter (fun T => A ⊆ T), b T

variable {n k m i : ℕ} {A U : S}

lemma between (hu : U ∈ L n k) (ha : A ⊆ U) :
    ((L n i).filter (fun T => A ⊆ T ∧ T ⊆ U)).card = coeff k A i := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  unfold coeff
  split
  next h =>
    have he : ((U \ A).powersetCard (i-A.card)).card = Nat.choose (k-A.card) (i-A.card) := by
      rw [card_powersetCard, card_sdiff_of_subset ha, hc]
    rw [← he]
    refine card_bij' (fun T _ => T \ A) (fun V _ => A ∪ V) ?_ ?_ ?_ ?_
    · intro T ht
      obtain ⟨ht,hat,htu⟩ := mem_filter.mp ht
      refine mem_powersetCard.mpr ⟨?_,by rw [card_sdiff_of_subset hat, (mem_powersetCard.mp ht).2]⟩
      intro x hx
      exact mem_sdiff.mpr ⟨htu (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    · intro V hv
      obtain ⟨hv,cv⟩ := mem_powersetCard.mp hv
      obtain ⟨hv,hd⟩ := subset_sdiff.mp hv
      have hvu := union_subset ha hv
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hvu.trans hs,?_⟩,subset_union_left,hvu⟩
      rw [card_union_of_disjoint hd.symm,cv]
      omega
    · intro T ht
      exact Finset.union_sdiff_of_subset (mem_filter.mp ht).2.1
    · intro V hv
      rw [Finset.union_sdiff_left]
      exact Finset.sdiff_eq_self_of_disjoint (subset_sdiff.mp (mem_powersetCard.mp hv).1).2
  next h =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨ht,hat,_⟩ := mem_filter.mp ht
    exact h ((card_le_card hat).trans (mem_powersetCard.mp ht).2.le)

lemma diagonal (f : S → ZMod m) (A : S) :
    agg n i (agg n k f) A = (coeff k A i : ZMod m) * agg n k f A := by
  unfold agg
  have he (T : S) :
      (if A ⊆ T then ∑ U ∈ L n k, if T ⊆ U then f U else 0 else 0) =
        ∑ U ∈ L n k, if A ⊆ T ∧ T ⊆ U then f U else 0 := by
    by_cases h : A ⊆ T <;> simp [h]
  simp_rw [he]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro U hu
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases ha : A ⊆ U
  · rw [between hu ha, ite_eq_left_iff.mpr (by simp [ha])]
  · have hem : (L n i).filter (fun T => A ⊆ T ∧ T ⊆ U) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro T ht
      obtain ⟨_,h1,h2⟩ := mem_filter.mp ht
      exact ha (h1.trans h2)
    simp [ha,hem]

lemma castData (b : S → ℕ) (A : S) :
    (dataSum n b A i : ZMod m) = agg n i (fun T => (b T : ZMod m)) A := by
  rw [dataSum, Nat.cast_sum, sum_filter, agg]

def extend (f : ↥(L n k) → Fin m) (U : S) : ZMod m :=
  if h : U ∈ L n k then ((f ⟨U,h⟩).val : ZMod m) else 0

def coord (f : ↥(L n k) → Fin m) (A : ↥(B n k)) : ZMod m :=
  agg n k (extend f) A.val

lemma coordBij [NeZero m] (hk : k ≤ n) :
    Function.Bijective (coord (n := n) (k := k) (m := m)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro f g he
    have hh := determine hk (extend f) (extend g) (fun A ha => congrFun he ⟨A,ha⟩)
    funext U
    have ht := hh U U.property
    simp only [extend, dite_eq_left U.property, Subtype.coe_eta, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (f U).isLt, Nat.mod_eq_of_lt (g U).isLt] at ht
    exact Fin.ext ht
  · rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Fintype.card_coe, Fintype.card_coe, cardB hk, L, card_powersetCard, xcard]

lemma inputCast (f : ↥(L n k) → Fin m) (T : S) :
    ((∑ U : ↥(L n k), if T ⊆ U.val then (f U).val else 0 : ℕ) : ZMod m) =
      agg n k (extend f) T := by
  rw [Nat.cast_sum, agg, sum_subtype (L n k) (p := fun U => U ∈ L n k) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro U _
  simp [extend, U.property, apply_ite Nat.cast]

def valid (I : Finset ℕ) (b : S → ℕ) (f : ↥(L n k) → Fin m) :=
  ∀ i ∈ I, ∀ T ∈ L n i,
    (∑ U : ↥(L n k), if T ⊆ U.val then (f U).val else 0) % m = b T % m

lemma transform (hk : k ≤ n) {I : Finset ℕ} (hi : ∀ i ∈ I, i ≤ min k (n-k))
    (b : S → ℕ) (f : ↥(L n k) → Fin m) :
    valid I b f ↔ ∀ A : ↥(B n k), sat m I (coeff k A.val) (dataSum n b A.val) (coord f A) := by
  constructor
  · intro h A i hI
    rw [coord, ← diagonal, castData]
    unfold agg
    apply sum_congr rfl
    intro T ht
    have hh := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (h i hI T ht)
    rw [inputCast] at hh
    simp only [agg] at hh
    rw [hh]
  · intro h i hI T ht
    rw [← ZMod.natCast_eq_natCast_iff', inputCast]
    have hi' := hi i hI
    apply determine (show i ≤ n by omega) (agg n k (extend f)) (fun V => (b V : ZMod m)) _ T ht
    intro A ha
    obtain ⟨hs,hc,hp⟩ := memB.mp ha
    have ha' : A ∈ B n k := memB.mpr ⟨hs, by omega,hp⟩
    rw [diagonal, ← castData]
    exact h ⟨A,ha'⟩ i hI

end Margins
