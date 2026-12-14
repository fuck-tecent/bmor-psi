import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.LinearAlgebra.Dual.Lemmas
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior027
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith02
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith04
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior003
import Mathlib.Algebra.CharP.Algebra

-- Section Jac30
section
-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Transcendence.Fields.Disjoint
section
section
noncomputable section

universe u

namespace IntermediateField

open OAI.NumberTheory.Transcendence.Fields Set Module Cardinal

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
    {K L A B C : IntermediateField F E} {ι : Type*} {a : ι → E}

def AlgebraicDisjoint (A B : IntermediateField F E) : Prop :=
  ∀ ⦃I : Type u⦄ ⦃x : I → E⦄, AlgebraicIndependent F x → (∀ i, x i ∈ A) →
    AlgebraicIndependent B x

theorem AlgebraicDisjoint.ai (h : A.AlgebraicDisjoint B) (ha : AlgebraicIndependent F a)
    (hm : ∀ i, a i ∈ A) : AlgebraicIndependent B a :=
  (h ha.coe_range (by rintro ⟨_, i, rfl⟩; exact hm i)).comp (Set.rangeFactorization a)
    (fun _ _ e => ha.injective (congrArg Subtype.val e))

theorem AlgebraicDisjoint.mono (h : A.AlgebraicDisjoint B) (hK : K ≤ A) (hL : L ≤ B) :
    K.AlgebraicDisjoint L :=
  fun _ _ ha hm => (h ha (fun i => hK (hm i))).mono_base hL

theorem LinearDisjoint.li (h : A.LinearDisjoint B) (ha : LinearIndependent F a)
    (hm : ∀ i, a i ∈ A) : LinearIndependent B a :=
  h.linearIndependent_left (a := fun i => ⟨_, hm i⟩)
    (LinearIndependent.of_comp A.val.toLinearMap ha)

open MvPolynomial in
theorem ai_iff_li_monomials :
    AlgebraicIndependent F a ↔
      LinearIndependent F (fun m : ι →₀ ℕ => m.prod fun i n => a i ^ n) := by
  let f := (aeval a).toLinearMap (R := F)
  let b := basisMonomials ι F
  have he : f ∘ b = (fun m => m.prod fun i n => a i ^ n) := by
    ext m
    simp [b, f, coe_basisMonomials, aeval_monomial]
  rw [← he]
  refine ⟨fun h => b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr h), fun h => ?_⟩
  have := Submodule.range_ker_disjoint h
  rw [b.span_eq, disjoint_iff, top_inf_eq] at this
  exact (LinearMap.ker_eq_bot.mp this)

theorem LinearDisjoint.algebraicDisjoint (h : A.LinearDisjoint B) : A.AlgebraicDisjoint B := by
  intro I x hx hm
  rw [ai_iff_li_monomials] at hx ⊢
  refine h.li hx fun m => ?_
  exact prod_mem fun i _ => pow_mem (hm i) _

section

variable [CharZero E]

theorem algebraicDisjoint_iff :
    A.AlgebraicDisjoint B ↔ Disjoint (dSpan F (A : Set E)) (dSpan F (B : Set E)) := by
  constructor
  · intro h
    obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset F (A : Set E)
    have := (ai_field_iff.mp (h hi (fun x => ht x.2))).2
    rw [Subtype.range_coe] at this
    exact this.mono_left (dSpan_le_iff.mpr hs)
  intro h I x hx hm
  exact ai_field_iff.mpr ⟨hx, h.mono_left (dSpan_mono (range_subset_iff.mpr hm))⟩

namespace AlgebraicDisjoint

theorem symm (h : A.AlgebraicDisjoint B) : B.AlgebraicDisjoint A :=
  algebraicDisjoint_iff.mpr (algebraicDisjoint_iff.mp h).symm

theorem acl (h : A.AlgebraicDisjoint B) : A.acl.AlgebraicDisjoint B.acl := by
  simpa only [algebraicDisjoint_iff, dSpan_acl] using h

theorem of_ai (ha : AlgebraicIndependent B a) (hs : A ≤ (adjoin F (range a)).acl) :
    A.AlgebraicDisjoint B :=
  algebraicDisjoint_iff.mpr ((ai_field_iff.mp ha).2.mono_left (dSpan_le_iff.mpr hs))

theorem of_ai_adjoin (ha : AlgebraicIndependent B a) :
    (IntermediateField.adjoin F (range a)).AlgebraicDisjoint B :=
  of_ai ha (le_acl _)

theorem liftDeriv (h : A.AlgebraicDisjoint B) (d : Derivation F B B) :
    ∃ d' : Derivation F E E, (∀ x : B, d' x = d x) ∧ ∀ x ∈ A, d' x = 0 := by
  obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset F (A : Set E)
  obtain ⟨d', hd, hv⟩ := OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation
    (h hi (fun x => ht x.2)) d (fun _ => 0)
  exact ⟨d', hd, fun x hx => OAI.NumberTheory.Transcendence.FieldDerivation.deriv_zero_of_isAlgebraic_adjoin
    (mem_acl.mp (hs hx)) (fun y hy => hv ⟨y, hy⟩)⟩

theorem coeff_alg (h : A.AlgebraicDisjoint B) (ha : LinearIndependent B a)
    (hm : ∀ i, a i ∈ A) (s : Finset ι) (c : ι → B)
    (hc : ∑ i ∈ s, c i • a i ∈ A) :
    ∀ i ∈ s, IsAlgebraic F (c i) := by
  intro i hi
  refine OAI.NumberTheory.Transcendence.FieldDerivation.isAlgebraic_iff_deriv_zero.mpr fun d => ?_
  obtain ⟨d', hB, hA⟩ := h.liftDeriv d
  apply linearIndependent_iff'.mp ha s (fun j => d (c j)) _ i hi
  rw [← hA _ hc, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (d (c j) : E) * a j = d' ((c j : E) * a j)
  rw [d'.leibniz, hB, hA _ (hm j)]
  simp [mul_comm]

theorem span_alg (h : A.AlgebraicDisjoint B) {s : Set E} (hs : s ⊆ A)
    {x : E} (hx : x ∈ A) (hxs : x ∈ Submodule.span B s) :
    x ∈ Submodule.span ↥(B ⊓ algebraicClosure F E) s := by
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent B s
  rw [← he, ← Subtype.range_coe (s := t)] at hxs
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxs
  refine Submodule.sum_mem _ fun i hi' => ?_
  have hc := (h.coeff_alg hi (fun j => hs (ht j.2)) _ _ hx i hi').isIntegral
  have hm : (c i : E) ∈ B ⊓ algebraicClosure F E :=
    ⟨(c i).2, mem_algebraicClosure_iff.mpr (hc.map B.val).isAlgebraic⟩
  exact (Submodule.span ↥(B ⊓ algebraicClosure F E) s).smul_mem ⟨_, hm⟩ (Submodule.subset_span (ht i.2))

theorem li_of_li_alg (h : A.AlgebraicDisjoint B)
    (ha : LinearIndependent ↥(B ⊓ algebraicClosure F E) a) (hm : ∀ i, a i ∈ A) :
    LinearIndependent B a := by
  rw [linearIndependent_iff_notMem_span] at ha ⊢
  refine fun i hx => ha i (h.span_alg ?_ (hm i) hx)
  rintro _ ⟨j, -, rfl⟩
  exact hm j

theorem ld_of_ld_alg (h : A.AlgebraicDisjoint B)
    (halg : A.LinearDisjoint ↥(B ⊓ algebraicClosure F E)) : A.LinearDisjoint B := by
  let b := Module.Free.chooseBasis F A
  apply LinearDisjoint.of_basis_left b
  exact h.li_of_li_alg (halg.linearIndependent_left b.linearIndependent) fun i => (b i).2

theorem linearDisjoint [IsAlgClosed F] (h : A.AlgebraicDisjoint B) : A.LinearDisjoint B := by
  apply h.ld_of_ld_alg
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F E), inf_bot_eq]
  exact LinearDisjoint.bot_right _

end AlgebraicDisjoint

theorem linearDisjoint_iff_algPart :
    A.LinearDisjoint B ↔ A.AlgebraicDisjoint B ∧
      (A ⊓ algebraicClosure F E).LinearDisjoint ↥(B ⊓ algebraicClosure F E) :=
  ⟨fun h => ⟨h.algebraicDisjoint, h.of_le inf_le_left inf_le_left⟩, fun ⟨h, h'⟩ =>
    h.ld_of_ld_alg ((h.symm.mono inf_le_left le_rfl).ld_of_ld_alg h'.symm).symm⟩

theorem ad_iff_ld [IsAlgClosed F] : A.AlgebraicDisjoint B ↔ A.LinearDisjoint B :=
  ⟨AlgebraicDisjoint.linearDisjoint, LinearDisjoint.algebraicDisjoint⟩

theorem LinearDisjoint.acl [IsAlgClosed F] (h : A.LinearDisjoint B) :
    A.acl.LinearDisjoint B.acl :=
  h.algebraicDisjoint.acl.linearDisjoint

end

def supOver (K A : IntermediateField F E) : IntermediateField K E :=
  extendScalars (show K ≤ K ⊔ A from le_sup_left)

theorem supOver_eq (K A : IntermediateField F E) :
    supOver K A = adjoin K (A : Set E) := by
  ext x
  change x ∈ K ⊔ A ↔ x ∈ K.adjoinSet _
  rw [adjoinSet_coe]

theorem supOver_of_le (h : K ≤ A) : supOver K A = extendScalars h := by
  ext x
  change x ∈ K ⊔ A ↔ x ∈ A
  rw [sup_of_le_right h]

def RelAD (K A B : IntermediateField F E) : Prop :=
  (supOver K A).AlgebraicDisjoint (supOver K B)

def RelLD (K A B : IntermediateField F E) : Prop :=
  (supOver K A).LinearDisjoint (supOver K B)

theorem RelLD.symm (h : RelLD K A B) : RelLD K B A :=
  LinearDisjoint.symm h

theorem RelLD.li (h : RelLD K A B) (ha : LinearIndependent K a)
    (hm : ∀ i, a i ∈ K ⊔ A) : LinearIndependent ↥(K ⊔ B) a :=
  LinearDisjoint.li (B := supOver K B) h ha hm

theorem RelLD.ad (h : RelLD K A B) : RelAD K A B :=
  LinearDisjoint.algebraicDisjoint h

variable [CharZero E]

theorem RelAD.ld [IsAlgClosed K] (h : RelAD K A B) : RelLD K A B :=
  AlgebraicDisjoint.linearDisjoint h

theorem relAD_iff_dSpan :
    RelAD K A B ↔ Disjoint (dSpan K (A : Set E)) (dSpan K (B : Set E)) := by
  rw [RelAD, algebraicDisjoint_iff, supOver_eq, supOver_eq, dSpan_adjoin, dSpan_adjoin]

namespace RelAD

theorem symm (h : RelAD K A B) : RelAD K B A :=
  AlgebraicDisjoint.symm h

theorem ai' (h : RelAD K A B) (ha : AlgebraicIndependent K a)
    (hm : ∀ i, a i ∈ (K ⊔ A).acl) : AlgebraicIndependent ↥(K ⊔ B) a := by
  change AlgebraicIndependent (supOver K B) _
  have h' := AlgebraicDisjoint.acl h
  apply ai_acl_iff.mp
  exact h'.ai ha hm

theorem ai (h : RelAD K A B) (ha : AlgebraicIndependent K a)
    (hm : ∀ i, a i ∈ A) : AlgebraicIndependent ↥(K ⊔ B) a :=
  h.ai' ha fun i => (le_sup_right.trans (le_acl _)) (hm i)

theorem of_ai (ha : AlgebraicIndependent ↥(K ⊔ B) a)
    (hm : A ≤ (K.adjoinSet (range a)).acl) : RelAD K A B := by
  change AlgebraicIndependent (supOver K B) _ at ha
  apply AlgebraicDisjoint.of_ai ha
  rw [supOver_eq]
  exact adjoin_le_iff.mpr hm

theorem mk (h : ∀ {I : Type u} {x : I → E}, AlgebraicIndependent K x →
    (∀ i, x i ∈ A) → AlgebraicIndependent ↥(K ⊔ B) x) : RelAD K A B := by
  obtain ⟨_, _, hi, hm, hs, _⟩ := exists_rel_basis K A
  exact of_ai (h hi hm) hs

theorem contract (h : RelAD K A B) (hK : K ≤ L.acl)
    (hB : L ⊔ C ≤ (K ⊔ B).acl) : RelAD L A C :=
  mk fun ha hm => (ai_acl_iff.mpr (h.ai ((ai_acl_iff.mpr ha).mono_base hK) hm)).mono_base hB

theorem mono_right (h : RelAD K A B) (hC : C ≤ (K ⊔ B).acl) : RelAD K A C :=
  h.contract K.le_acl (sup_le (le_sup_left.trans (le_acl _)) hC)

theorem mono' (h : RelAD K A B) {A' B' : IntermediateField F E}
    (hA : A' ≤ (K ⊔ A).acl) (hB : B' ≤ (K ⊔ B).acl) : RelAD K A' B' :=
  ((h.mono_right hB).symm.mono_right hA).symm

theorem mono (h : RelAD K A B) {A' B' : IntermediateField F E}
    (hA : A' ≤ A) (hB : B' ≤ B) : RelAD K A' B' :=
  h.mono' (hA.trans (le_sup_right.trans (le_acl _)))
    (hB.trans (le_sup_right.trans (le_acl _)))

theorem sup_iff : RelAD K A (B ⊔ C) ↔ RelAD K A B ∧ RelAD (K ⊔ B) A C := by
  refine ⟨fun h => ⟨h.mono le_rfl le_sup_left, h.contract ?_ ?_⟩, fun ⟨h, h'⟩ => ?_⟩
  · exact le_sup_left.trans (le_acl _)
  · rw [sup_assoc]; exact le_acl _
  · refine mk fun ha hm => ?_
    rw [← sup_assoc]
    exact h'.ai (h.ai ha hm) hm

theorem of_le (h : B ≤ K.acl) : RelAD K A B :=
  mk fun ha _ => (ai_acl_iff.mpr ha).mono_base (sup_le K.le_acl h)

theorem inf_le (h : RelAD K A B) : (K ⊔ A).acl ⊓ (K ⊔ B).acl ≤ K.acl := by
  rintro x ⟨hx, hx'⟩
  rw [mem_acl]
  by_contra hn
  have hx0 : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hn
  exact algebraicIndependent_unique_type_iff.mp (h.ai' hx0 (fun _ => hx)) (mem_acl.mp hx')

theorem degree (h : RelAD K A B) : (K ⊔ B).relDegree A = K.relDegree A := by
  obtain ⟨I, x, hi, hm, hs, he⟩ := exists_rel_basis K A
  rw [he]
  exact relDegree_of_basis (h.ai hi hm)
    (fun i => (le_sup_right.trans (le_acl _)) (hm i))
    (hs.trans (acl_mono (adjoinSet_mono le_sup_left subset_rfl)))

theorem of_degree (h : K.relDegree A ≤ (K ⊔ B).relDegree A) (fin : K.relDegree A < ℵ₀) :
    RelAD K A B := by
  obtain ⟨I, x, hi, hm, hs, he⟩ := exists_rel_basis K A
  rw [he] at fin h
  have := mk_lt_aleph0_iff.mp fin
  exact of_ai (ai_of_le_relDegree (h.trans (relDegree_le
    (hs.trans (acl_mono ((adjoinSet_mono le_sup_left subset_rfl).trans le_sup_right)))))) hs

end RelAD

theorem relAD_bot : RelAD ⊥ A B ↔ A.AlgebraicDisjoint B := by
  constructor
  · intro h I a ha hm
    rw [← bot_sup_eq B]
    exact h.ai (ai_bot.mpr ha) hm
  · intro h
    refine RelAD.mk fun ha hm => ?_
    rw [bot_sup_eq]
    exact h (ai_bot.mp ha) hm

theorem relAD_iSup {I : Type*} [Nonempty I] {B : I → IntermediateField F E}
    (hB : Directed (· ≤ ·) B) :
    RelAD K A (iSup B) ↔ ∀ i, RelAD K A (B i) := by
  refine ⟨fun h i => h.mono le_rfl (le_iSup ..), fun h => RelAD.mk fun ha hm => ?_⟩
  rw [sup_iSup, ai_iSup]
  · exact fun i => (h i).ai ha hm
  intro i j
  obtain ⟨k, hi, hj⟩ := hB i j
  exact ⟨k, sup_le_sup le_rfl hi, sup_le_sup le_rfl hj⟩

theorem relAD_map {E' : Type*} [Field E'] [Algebra F E'] (f : E →ₐ[F] E') :
    RelAD (K.map f) (A.map f) (B.map f) ↔ RelAD K A B := by
  have : CharZero E' := ⟨fun _ _ h =>
    (Nat.cast_injective (R := E)) (f.injective (by rw [map_natCast, map_natCast]; exact h))⟩
  constructor
  · intro h
    refine RelAD.mk fun ha hm => (ai_map_iff f).mp ?_
    rw [map_sup]
    exact h.ai ((ai_map_iff f).mpr ha) fun i => ⟨_, hm i, rfl⟩
  · intro h
    apply RelAD.mk
    intro I a ha hm
    choose x hx he using hm
    have he' : f ∘ x = a := funext he
    subst a
    rw [← map_sup]
    exact (ai_map_iff f).mpr (h.ai ((ai_map_iff f).mp ha) hx)

end IntermediateField

namespace MvPolynomial

theorem exists_basisExpansion {R S ι J : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (b : Module.Basis J R S) (p : MvPolynomial ι S) :
    ∃ (t : Finset J) (q : J → MvPolynomial ι R),
      p = ∑ j ∈ t, map (algebraMap R S) (q j) * C (b j) := by
  let : Algebra (MvPolynomial ι R) (MvPolynomial ι S) :=
    (map (algebraMap R S)).toAlgebra
  let U := Submodule.span (MvPolynomial ι R)
    (Set.range (fun j => C (b j) : J → MvPolynomial ι S))
  have hp : p ∈ U := by
    induction p using induction_on with
    | C x =>
      have hx : x ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; trivial
      induction hx using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨j, rfl⟩ := hx
        exact Submodule.subset_span ⟨j, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul r x _ hx =>
        rw [Algebra.smul_def, map_mul, ← map_C]
        exact U.smul_mem (C r) hx
    | add _ _ hp hq => exact add_mem hp hq
    | mul_X p i hp =>
      rw [mul_comm, ← map_X (algebraMap R S)]
      exact U.smul_mem (X i) hp
  obtain ⟨q, h⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  exact ⟨q.support, q, h.symm⟩

end MvPolynomial

namespace IntermediateField

open MvPolynomial

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
    {A : IntermediateField F E} {ι : Type*} {a : ι → E}

theorem LinearDisjoint.ker_aeval {L : Type*} [Field L] [Algebra F L] [Algebra L E]
    [IsScalarTower F L E] (h : A.LinearDisjoint L) (hm : ∀ i, a i ∈ A) :
    RingHom.ker (aeval (R := L) a) =
      (RingHom.ker (aeval a)).map (MvPolynomial.map (algebraMap F L)) := by
  let b := Module.Free.chooseBasis F L
  have he (p : MvPolynomial ι F) : aeval a p ∈ A := by
    let x : ι → A := fun i => ⟨_, hm i⟩
    change aeval (algebraMap A E ∘ x) p ∈ A
    rw [aeval_algebraMap_apply]
    exact (aeval x p).2
  apply le_antisymm
  · intro p hp
    obtain ⟨t, q, rfl⟩ := exists_basisExpansion b p
    simp only [RingHom.mem_ker, map_sum, map_mul, aeval_map_algebraMap, aeval_C] at hp
    have hq := linearIndependent_iff'.mp (h.linearIndependent_right' b.linearIndependent) t
      (fun j => ⟨_, he (q j)⟩) hp
    refine sum_mem fun j hj => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    exact congrArg Subtype.val (hq j hj)
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, RingHom.mem_ker, aeval_map_algebraMap]
    exact RingHom.mem_ker.mp hp

theorem RelLD.ld {K B : IntermediateField F E} (h : RelLD K A B)
    {A' B' : IntermediateField K E} (hA : A' ≤ supOver K A) (hB : B' ≤ supOver K B) :
    A'.LinearDisjoint B' :=
  LinearDisjoint.of_le h hA hB

theorem RelLD.ker_aeval {K B : IntermediateField F E}
    (h : RelLD K A B) (hK : K ≤ B) (hm : ∀ i, a i ∈ A) :
    RingHom.ker (aeval (R := B) a) =
      (RingHom.ker (aeval a)).map (MvPolynomial.map (inclusion hK).toRingHom) := by
  have hp := h.ld le_rfl (supOver_of_le hK).ge
  exact hp.ker_aeval (a := a) (fun i => (show A ≤ K ⊔ A from le_sup_right) (hm i))

end IntermediateField
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Foliation.AlgebraicityCriterion
section
open Module Function MeasureTheory
open OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Vojta.Geometry.Foliation

variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable (P : Submodule K (Derivation k K K))

def HasFirst : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x : I → K), AlgebraicIndependent k x ∧
    ∀ D : Derivation k K K, D ∈ P ↔ ∀ i, D (x i) = 0

private lemma select {E : Type} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {X : Type} (l : X → Dual K E) :
    ∃ (I : Type) (_ : Fintype I) (x : I → X),
      (∀ u : I → K, ∃ e, ∀ i, l (x i) e = u i) ∧
      (∀ e : E, (∀ i, l (x i) e = 0) → ∀ z, l z e = 0) := by
  obtain ⟨s, hsub, hspan, hind⟩ := exists_linearIndependent K (Set.range l)
  let := hind.finite
  choose x hx using fun i : s ↦ hsub i.2
  refine ⟨s, Fintype.ofFinite _, x, ?_, ?_⟩
  · intro u
    obtain ⟨f, hf⟩ := Fields.exists_linearMap hind u
    obtain ⟨e, rfl⟩ := (evalEquiv K E).surjective f
    exact ⟨e, fun i ↦ by rw [hx]; exact hf i⟩
  · intro e he z
    have le : Submodule.span K (Set.range l) ≤ LinearMap.ker (evalEquiv K E e) := by
      rw [← hspan, Submodule.span_le]
      intro f hf
      change f e = 0
      simpa only [hx] using he ⟨f, hf⟩
    exact le (Submodule.subset_span ⟨z, rfl⟩)

private lemma of_not_first [CharZero K] [FiniteDimensional K (Derivation k K K)]
    (h : ¬ HasFirst P) :
    ∃ (I : Type) (_ : Fintype I) (x : I → K),
      AlgebraicIndependent (constants P) x ∧ finrank K P < Fintype.card I := by
  let l (z : K) : Dual K (Derivation k K K) :=
    { toFun := fun D ↦ D z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨J, _, y, hy, hy'⟩ := select fun z : constants P ↦ l z
  let Q := LinearMap.ker (LinearMap.pi fun j ↦ l (y j))
  have mem (D : Derivation k K K) : D ∈ Q ↔ ∀ j, D (y j) = 0 :=
    LinearMap.mem_ker.trans funext_iff
  have hp : P < Q := by
    refine lt_of_le_of_ne (fun D hD ↦ (mem D).mpr fun j ↦ (y j).2 ⟨D, hD⟩) (fun eq ↦ h ?_)
    refine ⟨J, inferInstance, fun j ↦ y j, ?_, ?_⟩
    · exact FieldDerivation.algebraicIndependent_iff_deriv.mpr hy
    · exact fun D ↦ (iff_of_eq (congrArg (D ∈ ·) eq)).trans (mem D)
  obtain ⟨I, _, x, hx, hx'⟩ := select fun z ↦ (l z).comp Q.subtype
  refine ⟨I, inferInstance, x, FieldDerivation.algebraicIndependent_iff_deriv.mpr ?_,
    lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hp) ?_⟩

  · intro u
    obtain ⟨⟨D, hD⟩, he⟩ := hx u
    have halt (z : constants P) : D z = 0 := hy' D ((mem D).mp hD) z
    exact ⟨{
      toFun := D
      map_add' := map_add D
      map_smul' := by
        intro z a
        change D (z * a) = z * D a
        rw [D.leibniz, halt z, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz
    }, he⟩
  · rw [← finrank_pi K]
    apply LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.pi fun i ↦ (l (x i)).comp Q.subtype)
    rw [injective_iff_map_eq_zero]
    exact fun D he ↦ Subtype.ext (Derivation.ext (hx' D (congrFun he)))

private lemma independent_pow {I : Type} [Fintype I] {x : I → K}
    (hx : AlgebraicIndependent k x) (d : ℕ) :
    LinearIndependent k (fun e : I → Fin d ↦ ∏ i, x i ^ (e i).val) := by
  let f (e : I → Fin d) := Finsupp.equivFunOnFinite.symm (fun i ↦ (e i).val)
  have hf : Injective f :=
    fun _ _ h ↦ funext fun i ↦ Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
  have := (IntermediateField.ai_iff_li_monomials.mp hx).comp f hf
  convert! this using 1
  ext e
  simp [f, Finsupp.prod_fintype]

private lemma det_le {ι : Type} [Fintype ι] [DecidableEq ι] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (A : Matrix ι ι K) (hA : ∀ i j, v (A i j) ≤ 1) :
    v A.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ ?_)
  intro σ _
  rw [map_mul, map_prod]
  exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ v.nonneg _)
    (hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v))).trans
    (Finset.prod_le_one₀ (fun _ _ ↦ v.nonneg _) (fun _ _ ↦ hA _ _))

private lemma wr_le {ι : Type} [Fintype ι] [DecidableEq ι] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (f : ι → K) (hf : ∀ i, v (f i) ≤ 1)
    (w : ι → List P)
    (hw : ∀ i, ∀ d ∈ w i, ∀ z, v z ≤ 1 → v (d.val z) ≤ 1) :
    v (wr P f w) ≤ 1 := by
  refine det_le hv _ (fun i j ↦ ?_)
  change v (row P f (w i) j) ≤ 1
  specialize hw i
  generalize w i = l at *
  induction l with
  | nil => exact hf j
  | cons d l ih =>
    exact hw d (List.mem_cons_self ..) _ (ih (fun d hd ↦ hw d (List.mem_cons_of_mem _ hd)))

private lemma clear {I : Type} [Fintype I] (x : I → K) (d : ℕ) (v : AbsoluteValue K ℝ) :
    ∃ b : K, 0 < v b ∧ v b ≤ Real.exp (d * ∑ i, |Real.log (v (x i))|) ∧
      ∀ e : I → Fin d, v (∏ i, x i ^ (e i).val) ≤ v b := by
  let y (i) := if 1 ≤ v (x i) then x i else 1
  have hy (i) : v (y i) = max (v (x i)) 1 := by
    by_cases h : 1 ≤ v (x i)
    · simp [y, h]
    · simp [y, h, le_of_not_ge h]
  refine ⟨∏ i, y i ^ d, ?_, ?_, ?_⟩
  · simp only [map_prod, map_pow, hy]
    exact Finset.prod_pos fun _ _ ↦ pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
  · simp only [map_prod, map_pow, hy, Finset.mul_sum, Real.exp_sum, Real.exp_nat_mul]
    apply Finset.prod_le_prod₀
    · exact fun _ _ ↦ pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
    intro i _
    apply pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _))
    refine max_le ?_ (Real.one_le_exp (abs_nonneg _))
    rcases (v.nonneg (x i)).eq_or_lt with h|h
    · exact h ▸ Real.exp_nonneg _
    exact (Real.exp_log h).symm.trans_le (Real.exp_le_exp.mpr (le_abs_self _))

  · intro e
    simp only [map_prod, map_pow, hy]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (v.nonneg _) _)
      fun i _ ↦ (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ 1) _).trans
        (pow_le_pow_right₀ (le_max_right _ _) (e i).isLt.le)

variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
  [CharZero K] [FiniteDimensional K (Derivation k K K)]

lemma first (hP : Involutive P) (p : AdelicMetric G P)
    (hp : ∀ᵐ v ∂G.μ, ∀ d : P, p v d ≤ 1 → ∀ z, G.abs v z ≤ 1 → G.abs v (d.val z) ≤ 1)
    (r : ℝ) (hr : 0 < r)
    (hs : ∀ (I : Type) [Fintype I] (t : MultilinearMap (RingHom.id K) (fun _ : I ↦ ↥P) K), (∃ a, t a ≠ 0) →
      ∀ c : V → ℝ, Integrable c G.μ →
      (∀ᵐ v ∂G.μ, ∀ a, (∀ i, p v (a i) ≤ 1) → G.abs v (t a) ≤ Real.exp (c v)) →
        (Fintype.card I : ℝ) * r ≤ ∫ v, c v ∂G.μ) :
    HasFirst P := by
  classical
  by_contra bad
  obtain ⟨I, _, x, hx, hnum⟩ := of_not_first P bad
  let c v := ∑ i, |Real.log (G.abs v (x i))|
  have hc : Integrable c G.μ := integrable_finsetSum _ fun i _ ↦ (G.integrable (x i)).abs
  let C := ∫ v, c v ∂G.μ

  obtain ⟨b, hb⟩ := exists_nat_gt (2 * C / r)
  obtain ⟨d, hd⟩ := exists_gt (2 * b ^ finrank K P)
  have hd0 : 0 < d := Nat.zero_le _ |>.trans_lt hd
  let N := Fintype.card (I → Fin d)
  have lo : 2 * (b*d) ^ finrank K P < N := by
    simp only [N, Fintype.card_fun, Fintype.card_fin, mul_pow, ← mul_assoc]
    refine (Nat.mul_lt_mul_of_pos_right hd (pow_pos hd0 _)).trans_le ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hd0 hnum
  let f (e : I → Fin d) := ∏ i, x i ^ (e i).val
  obtain ⟨n, t, hn, hcount, he⟩ := exists_tensor P f hP (independent_pow hx d)
  let L := Fintype.card (Σ i, Fin (n i))
  have count : N * (b*d) ≤ 2 * L := by
    have h1 : N * (b*d) ≤ L + (b*d) ^ finrank K P * (b*d) := hcount _
    have h2 := Nat.mul_le_mul_right (b*d) lo.le
    rw [Nat.mul_assoc 2] at h2
    omega
  have cost : L * r ≤ ∫ v, (N : ℝ)*(d*c v) ∂G.μ := by
    apply hs _ t hn _ ((hc.const_mul _).const_mul _)
    filter_upwards [hp] with v hv a ha
    let w := G.abs v
    obtain ⟨q, hq, hqexp, hqf⟩ := clear x d w

    rw [Real.exp_nat_mul]
    suffices w (q⁻¹ ^ N * t a) ≤ 1 by
      rw [map_mul, map_pow, map_inv₀, inv_pow, inv_mul_le_iff₀ (pow_pos hq _), mul_one] at this
      exact this.trans (pow_le_pow_left₀ hq.le hqexp _)
    rw [he]
    refine wr_le P (G.nonarch v) _ ?_ _ ?_
    · intro e
      change w (q⁻¹ * f e) ≤ 1
      rw [map_mul, map_inv₀, inv_mul_le_iff₀ hq, mul_one]
      exact hqf e
    · intro i d hd
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
      exact hv _ (ha _)
  rw [integral_const_mul, integral_const_mul] at cost
  rw [div_lt_iff₀ hr] at hb
  have : (2 : ℝ) * (N * (d * C)) < 2 * (N * (d * C)) := calc
    _ = (N * d : ℝ) * (2 * C) := by ring
    _ < (N * d : ℝ) * (b * r) := by
      have hN : 0 < N := Nat.zero_le _ |>.trans_lt lo
      exact mul_lt_mul_of_pos_left hb (by positivity)
    _ = (N * (b*d) : ℝ) * r := by ring
    _ ≤ (2 * L : ℝ) * r := mul_le_mul_of_nonneg_right (by exact_mod_cast count) hr.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cost (by norm_num)
  exact lt_irrefl _ this

end OAI.NumberTheory.Vojta.Geometry.Foliation
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Slope.Determinant
section
section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

namespace UltrametricSeminorm

lemma nonarch (p : UltrametricSeminorm v E) : IsNonarchimedean p := p.add_le

lemma neg (p : UltrametricSeminorm v E) (x : E) : p (-x) = p x := by
  rw [← neg_one_smul K x, p.smul, AbsoluteValue.map_neg, map_one, one_mul]

lemma sub_le (p : UltrametricSeminorm v E) (x y : E) : p (x - y) ≤ max (p x) (p y) := by
  simpa only [sub_eq_add_neg, p.neg] using p.add_le x (-y)

lemma sum_le (p : UltrametricSeminorm v E) {s : Finset ι} {x : ι → E} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, p (x i) ≤ r) : p (∑ i ∈ s, x i) ≤ r := by
  rcases s.eq_empty_or_nonempty with hs|hs
  · simpa [hs] using hr
  · exact (p.nonarch.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

lemma comp_apply (p : UltrametricSeminorm v E) (f : F →ₗ[K] E) (y) : p.comp f y = p (f y) := rfl

variable [Fintype ι]

lemma det_def [d : DecidableEq ι] (p : UltrametricSeminorm v E) (x : ι → E) :
    p.det x = ⨅ b : Basis ι K E, v (b.det x) * ∏ i, p (b i) := by
  have h : d = Classical.typeDecidableEq ι := Subsingleton.elim ..
  subst_vars
  rfl

lemma det_nonneg (p : UltrametricSeminorm v E) (x : ι → E) : 0 ≤ p.det x := by
  classical
  exact Real.iInf_nonneg fun _ => mul_nonneg (v.nonneg _) (Finset.prod_nonneg fun _ _ => p.nonneg _)

lemma det_le [DecidableEq ι] (p : UltrametricSeminorm v E) (x : ι → E) (b : Basis ι K E) :
    p.det x ≤ v (b.det x) * ∏ i, p (b i) := by
  rw [det_def]
  refine ciInf_le ?_ b
  refine ⟨0, ?_⟩
  rintro r ⟨b, rfl⟩
  exact mul_nonneg (v.nonneg _) (Finset.prod_nonneg fun _ _ => p.nonneg _)

lemma det_basis_le (p : UltrametricSeminorm v E) (b : Basis ι K E) :
    p.det b ≤ ∏ i, p (b i) := by
  classical
  simpa only [Basis.det_self, map_one, one_mul] using p.det_le b b

lemma det_eq [DecidableEq ι] (p : UltrametricSeminorm v E) (x : ι → E) (b : Basis ι K E) :
    p.det x = v (b.det x) * p.det b := by
  rw [det_def, det_def, Real.mul_iInf_of_nonneg (v.nonneg _)]
  refine iInf_congr fun c => ?_
  have h : c.det x = c.det b * b.det x :=
    DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b c.det) x
  rw [h, map_mul, mul_comm (v (c.det b)), mul_assoc]

lemma det_le_prod (p : UltrametricSeminorm v E) (x : ι → E) :
    p.det x ≤ ∏ i, p (x i) := by
  classical
  have h : 0 ≤ ∏ i, p (x i) := Finset.prod_nonneg fun _ _ => p.nonneg _
  cases isEmpty_or_nonempty (Basis ι K E)
  · simpa [det_def] using h
  let b : Basis ι K E := Classical.ofNonempty
  by_cases hx : b.det x = 0
  · rw [p.det_eq x b, hx, map_zero, zero_mul]; exact h
  obtain ⟨li, sp⟩ := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hx)
  simpa using p.det_basis_le (Basis.mk li sp.ge)

lemma det_reindex [Fintype κ] (p : UltrametricSeminorm v E) (x : κ → E) (e : ι ≃ κ) :
    p.det (x ∘ e) = p.det x := by
  classical
  let r : Basis ι K E ≃ Basis κ K E := {
    toFun := (·.reindex e)
    invFun := (·.reindex e.symm)
    left_inv b := by ext; simp
    right_inv b := by ext; simp }
  rw [det_def, det_def, ← r.iInf_comp]
  refine iInf_congr fun b => ?_
  simp only [r, Equiv.coe_fn_mk, Basis.det_reindex, Basis.reindex_apply]
  rw [e.symm.prod_comp (fun i => p (b i))]

lemma det_comp_equiv (p : UltrametricSeminorm v F) (e : E ≃ₗ[K] F) (x : ι → E) :
    (p.comp e.toLinearMap).det x = p.det (e ∘ x) := by
  classical
  let r : Basis ι K E ≃ Basis ι K F := {
    toFun := (·.map e)
    invFun := (·.map e.symm)
    left_inv b := by ext; simp
    right_inv b := by ext; simp }
  rw [det_def, det_def, ← r.iInf_comp]
  refine iInf_congr fun b => ?_
  simp [r, Basis.det_map, Function.comp_def, comp_apply]

lemma det_mono {p q : UltrametricSeminorm v E} (h : ∀ x, p x ≤ q x) (x : ι → E) :
    p.det x ≤ q.det x := by
  classical
  cases isEmpty_or_nonempty (Basis ι K E)
  · simp [det_def]
  conv_rhs => rw [det_def]
  exact le_ciInf fun b => (p.det_le x b).trans
    (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => p.nonneg _) (fun _ _ => h _)) (v.nonneg _))

lemma det_bound_matrix [DecidableEq ι] (hv : IsNonarchimedean v)
    (a : Matrix ι ι K) (r c : ι → ℝ) (h : ∀ i j, v (a i j) ≤ r i * c j) :
    v a.det ≤ (∏ i, r i) * ∏ j, c j := by
  rw [Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans ?_
  refine Finset.sup'_le _ _ fun σ _ => ?_
  have h1 : v (↑(↑(Equiv.Perm.sign σ) : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  rw [map_mul, h1, one_mul, map_prod, ← Equiv.prod_comp σ r, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) (fun _ _ => h ..)

lemma det_bound [DecidableEq ι] (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v)
    (f : ι → Module.Dual K E) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i x, v (f i x) ≤ r i * p x)
    (b : Basis ι K E) :
    v (Matrix.det (.of fun i j => f i (b j))) ≤ (∏ i, r i) * p.det b := by
  let : Nonempty (Basis ι K E) := ⟨b⟩
  rw [det_def, Real.mul_iInf_of_nonneg (Finset.prod_nonneg fun i _ => hr i)]
  refine le_ciInf fun c => ?_
  let A := Matrix.of (fun i j => f i (c j))
  have he : Matrix.of (fun i j => f i (b j)) = A * c.toMatrix b := by
    ext i j
    simp only [Matrix.mul_apply, A, Matrix.of_apply, Basis.toMatrix_apply]
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using
      congrArg (f i) (c.sum_repr (b j)).symm
  rw [he, Matrix.det_mul, map_mul, ← Basis.det_apply, mul_comm (v A.det), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (det_bound_matrix hv A r _ (fun i j => h i (c j))) (v.nonneg _)

lemma det_lower (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v)
    (b : Basis ι K E) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i x, v (b.repr x i) ≤ r i * p x) :
    1 ≤ (∏ i, r i) * p.det b := by
  classical
  have hm : Matrix.of (fun i j => b.coord i (b j)) = (1 : Matrix ι ι K) := by
    ext i j
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  simpa only [hm, Matrix.det_one, map_one] using p.det_bound hv b.coord r hr h b

lemma Nondegenerate.exists_pos {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (f : Module.Dual K E) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, v (f x) ≤ C * p x := by
  obtain ⟨C, h⟩ := hp f
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..),
    fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (p.nonneg x))⟩

lemma Nondegenerate.det_pos {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (hv : IsNonarchimedean v)
    (b : Basis ι K E) : 0 < p.det b := by
  choose r hr h using fun i => hp.exists_pos (b.coord i)
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one
    (p.det_lower hv b r (fun i => (hr i).le) h)) (Finset.prod_nonneg fun _ _ => (hr _).le)

lemma Nondegenerate.pos {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) {x : E} (hx : x ≠ 0) : 0 < p x := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hx
  obtain ⟨C, hC, hf'⟩ := hp.exists_pos f
  exact pos_of_mul_pos_right ((v.pos hf).trans_le (hf' x)) hC.le

lemma Nondegenerate.comp {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (f : F →ₗ[K] E) (hf : Function.Injective f) :
    (p.comp f).Nondegenerate := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro l
  obtain ⟨C, h⟩ := hp (l.comp g)
  refine ⟨C, fun x => ?_⟩
  have hl : g (f x) = x := DFunLike.congr_fun hg x
  simpa [hl, comp_apply] using h (f x)

lemma nd_of_lower (p : UltrametricSeminorm v E) (b : Basis ι K E)
    (h : ∀ i, ∃ C : ℝ, ∀ x, v (b.repr x i) ≤ C * p x) : p.Nondegenerate := by
  choose C hC using h
  intro f
  refine ⟨∑ i, v (f (b i)) * C i, fun x => ?_⟩
  conv_lhs => rw [← b.sum_repr x, map_sum]
  rw [Finset.sum_mul]
  apply (v.sum_le ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul, mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC i x) (v.nonneg _)

lemma coord_det_le [DecidableEq ι] (p : UltrametricSeminorm v E) (b : Basis ι K E) (x : E) (i : ι) :
    v (b.repr x i) * p.det b ≤ p x * ∏ j ∈ Finset.univ \ {i}, p (b j) := by
  rw [← OAI.NumberTheory.Transcendence.Arith.Gauge.det_update, ← p.det_eq]
  refine (p.det_le_prod _).trans_eq ?_
  rw [← Finset.prod_update_of_mem (Finset.mem_univ i) (fun j => p (b j)) (p x)]
  exact Finset.prod_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]

lemma nd_of_det_pos (p : UltrametricSeminorm v E) (b : Basis ι K E) (h : 0 < p.det b) : p.Nondegenerate := by
  classical
  refine p.nd_of_lower b fun i => ⟨(∏ j ∈ Finset.univ \ {i}, p (b j)) / p.det b,
    fun x => ?_⟩
  rw [mul_comm, ← mul_div_assoc]
  exact (le_div_iff₀ h).mpr (p.coord_det_le b x i)

lemma det_eq_prod (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v)
    (b : Basis ι K E) (h : ∀ x i, v (b.repr x i) * p (b i) ≤ p x) :
    p.det b = ∏ i, p (b i) := by
  refine le_antisymm (p.det_basis_le b) ?_
  rcases (Finset.prod_nonneg (s := Finset.univ) (fun i _ => p.nonneg (b i))).eq_or_lt with he|he
  · rw [← he]; exact p.det_nonneg _
  have hp i : 0 < p (b i) := lt_of_le_of_ne (p.nonneg _) (Ne.symm
    (Finset.prod_ne_zero_iff.mp he.ne' i (Finset.mem_univ _)))
  have h' := p.det_lower hv b (fun i => (p (b i))⁻¹)
    (fun i => inv_nonneg.mpr (hp i).le) (fun i x =>
    (le_inv_mul_iff₀' (hp i)).mpr (h x i))
  rw [Finset.prod_inv_distrib] at h'
  simpa using (le_inv_mul_iff₀ he).mp h'

end UltrametricSeminorm
end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Slope.QuotientSeminorm
section
section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

open OAI.NumberTheory.Transcendence.Arith

namespace UltrametricSeminorm

structure Spot (K : Type) [Field K] where
  v : AbsoluteValue K ℝ
  hv : IsNonarchimedean v

instance : Gauge.GaugeCollection (Spot K) K where
  abv := Spot.v
  IsArch _ := False
  nonarch s _ := s.hv
  mean _ := 0
  light _ := True

lemma isSeminorm (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) :
    Gauge.IsSeminorm (Spot.mk v hv) p where
  nonneg := p.nonneg
  smul := p.smul
  subadditive _ _ := p.nonarch.add_le p.nonneg
  nonarch _ := p.nonarch

lemma Nondegenerate.isGauge {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (hv : IsNonarchimedean v) :
    Gauge.IsGauge (Spot.mk v hv) p :=
  ⟨p.isSeminorm hv, hp⟩

def quotient (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) (f : E →ₗ[K] F)
    (hf : Function.Surjective f) : UltrametricSeminorm v F where
  toFun := Gauge.quotient p f
  nonneg' := ((p.isSeminorm hv).quotient hf).nonneg
  smul' := ((p.isSeminorm hv).quotient hf).smul
  weakTriangle := ((p.isSeminorm hv).quotient hf).nonarch id

section
variable (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) (f : E →ₗ[K] F)
variable (hf : Function.Surjective f)

lemma quotient_le (x : E) : p.quotient hv f hf (f x) ≤ p x :=
  (p.isSeminorm hv).quotient_le f x

lemma le_quotient {y : F} {r : ℝ} (h : ∀ x, f x = y → r ≤ p x) :
    r ≤ p.quotient hv f hf y := Gauge.le_quotient hf h

lemma le_mul_quotient {y : F} {r c : ℝ} (hc : 0 ≤ c) (h : ∀ x, f x = y → r ≤ c * p x) :
    r ≤ c * p.quotient hv f hf y := Gauge.le_mul_quotient hf hc h

lemma quotient_eq_iInf (y : F) :
    p.quotient hv f hf y = ⨅ x : {x // f x = y}, p x := by
  have : Nonempty {x // f x = y} := by
    obtain ⟨x, hx⟩ := hf y
    exact ⟨⟨x, hx⟩⟩
  apply le_antisymm
  · exact le_ciInf fun x => by simpa only [x.property] using p.quotient_le hv f hf x
  · refine p.le_quotient _ _ _ fun x hx => ?_
    apply ciInf_le _ (⟨x, hx⟩ : {x // f x = y})
    exact ⟨0, Set.forall_mem_range.mpr fun _ => p.nonneg _⟩

end

namespace Nondegenerate

variable {p : UltrametricSeminorm v E} (hp : p.Nondegenerate)
include hp

lemma quotient (hv : IsNonarchimedean v) (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    (p.quotient hv f hf).Nondegenerate := ((hp.isGauge hv).quotient hf).bound

lemma exists_lift (hv : IsNonarchimedean v) (f : E →ₗ[K] F) (hf : Function.Surjective f)
    (y : F) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, f x = y ∧ p x ≤ Real.exp ε * p.quotient hv f hf y :=
  (hp.isGauge hv).exists_lift hf y hε

variable [Fintype ι] [DecidableEq ι]

lemma logDet_eq (hv : IsNonarchimedean v) (b : Basis ι K E) :
    Gauge.logDet (Spot.mk v hv) p b = Real.log (p.det b) := by
  let : Nonempty (Basis ι K E) := ⟨b⟩
  apply Real.exp_injective
  rw [Real.exp_log (hp.det_pos hv b), det_def]
  rw [Gauge.logDet, Real.exp_monotone.map_ciInf_of_continuousAt
    Real.continuous_exp.continuousAt ((hp.isGauge hv).bddBelow b)]
  refine iInf_congr fun c => ?_
  have hmul : v (c.det b) * v (b.det c) = 1 := by
    rw [← map_mul, Basis.det_mul_det, Basis.det_self, map_one]
  unfold Gauge.frameCost
  rw [Real.exp_sub, Real.exp_sum, Finset.prod_congr rfl
    (fun i _ => Real.exp_log (hp.pos (c.ne_zero i)))]
  change _ / Real.exp (Real.log (v (b.det c))) = _
  have hpos := v.pos (b.isUnit_det c).ne_zero
  rw [Real.exp_log hpos, div_eq_iff hpos.ne', mul_right_comm, hmul, one_mul]

variable {A : Type} [AddCommGroup A] [Module K A] [Fintype κ] [DecidableEq κ]

lemma log_det_exact (hv : IsNonarchimedean v)
    {i : A →ₗ[K] E} {f : E →ₗ[K] F} (hi : Function.Injective i) (hf : Function.Surjective f)
    {a : Basis ι K A} {b : Basis κ K F} {d : Basis (ι ⊕ κ) K E}
    (hd : Gauge.CompatibleDet i f a b d) :
    Real.log (p.det d) =
      Real.log ((p.comp i).det a) + Real.log ((p.quotient hv f hf).det b) := by
  rw [← hp.logDet_eq hv, ← (hp.comp i hi).logDet_eq hv,
    ← (hp.quotient hv f hf).logDet_eq hv]
  refine le_antisymm ((hp.isGauge hv).logDet_exact_le hd hf) ?_
  have h := (hp.isGauge hv).le_logDet_exact hd hi hf
  rw [Gauge.arch_eq_zero (show ¬ Gauge.IsArch (Spot.mk v hv) from id), mul_zero, add_zero] at h
  exact h

end Nondegenerate
end UltrametricSeminorm

def AdelicMetric.quotient {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V} (m : AdelicMetric G E)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) : AdelicMetric G F :=
  fun v => (m v).quotient (G.nonarch v) f hf

end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Slope.Admissibility
section
section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}

namespace GloballyValuedField

lemma aemeasurable (G : GloballyValuedField K V) (x : K) : AEMeasurable (fun v => G.abs v x) G.μ := by
  by_cases hx : x = 0
  · simp [hx]
  · simpa only [Real.exp_log (AbsoluteValue.pos _ hx)] using (G.integrable x).aemeasurable.exp

lemma ae_int (G : GloballyValuedField K V) :
    ∀ᵐ v ∂G.μ, ∀ n : ℤ, (n : K) ≠ 0 → G.abs v n = 1 := by
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun hn => ?_
  have h : 0 ≤ -(fun v => Real.log (G.abs v n)) := fun v =>
    neg_nonneg.mpr <| Real.log_nonpos ((G.abs v).nonneg _)
      ((G.nonarch v).apply_intCast_le_one (map_zero_le _ 1) (map_one _) (map_neg_eq_map _))
  have h0 := (integral_eq_zero_iff_of_nonneg h (G.integrable n).neg).mp
    (by simp [integral_neg, G.prod_eq])
  filter_upwards [h0] with v hv
  apply Real.log_injOn_pos ((G.abs v).pos hn) (by simp)
  simpa using hv

lemma ae_rat [CharZero K] (G : GloballyValuedField K V) :
    ∀ᵐ v ∂G.μ, ∀ r : ℚ, r ≠ 0 → G.abs v (r : K) = 1 := by
  filter_upwards [G.ae_int] with v hv r hr
  rw [Rat.cast_def, map_div₀]
  rw [hv _ (by exact_mod_cast Rat.num_ne_zero.mpr hr)]
  simpa using hv r.den (by exact_mod_cast Rat.den_ne_zero r)

lemma aemeasurable_of_countable (G : GloballyValuedField K V) {f : V → ℝ}
    (h : Countable K → AEMeasurable f G.μ) : AEMeasurable f G.μ := by
  rcases G.small with h'|h'
  · exact h h'
  · exact Measurable.aemeasurable (fun _ _ => h' _)

end GloballyValuedField

namespace AdelicMetric.Good

variable {m : AdelicMetric G E}

lemma comp (hm : m.Good) (f : F →ₗ[K] E) (hf : Function.Injective f) :
    (m.comp f).Good where
  measurable x := hm.measurable (f x)
  bounded x := hm.bounded (f x)
  lower l := by
    obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    obtain ⟨r, hr, h⟩ := hm.lower (l.comp g)
    refine ⟨r, hr, ?_⟩
    filter_upwards [h] with v hv x
    have hl : g (f x) = x := DFunLike.congr_fun hg x
    simpa only [AdelicMetric.comp, UltrametricSeminorm.comp_apply, LinearMap.comp_apply, hl] using hv (f x)

lemma sub (hm : m.Good) (S : Submodule K E) : (m.sub S).Good :=
  hm.comp _ S.injective_subtype

lemma ae_nd [FiniteDimensional K E] (hm : m.Good) :
    ∀ᵐ v ∂G.μ, (m v).Nondegenerate := by
  let b := Module.finBasis K E
  choose r _ h using fun i => hm.lower (b.coord i)
  filter_upwards [ae_all_iff.mpr h] with v hv
  exact (m v).nd_of_lower b fun i => ⟨_, hv i⟩

lemma quotient [FiniteDimensional K E] (hm : m.Good)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    (m.quotient f hf).Good where
  measurable y := by
    apply G.aemeasurable_of_countable
    intro h
    have : Countable E := (finBasis K E).equivFun.injective.countable
    simp only [AdelicMetric.quotient, UltrametricSeminorm.quotient_eq_iInf]
    exact AEMeasurable.iInf fun x => hm.measurable x
  bounded y := by
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨r, hr, h⟩ := hm.bounded x
    refine ⟨r, hr, ?_⟩
    filter_upwards [h] with v hv
    exact ((m v).quotient_le _ _ _ x).trans hv
  lower l := by
    obtain ⟨r, hr, h⟩ := hm.lower (l.comp f)
    refine ⟨r, hr, ?_⟩
    filter_upwards [h] with v hv y
    apply (m v).le_mul_quotient _ _ _ (Real.exp_pos _).le
    rintro x rfl
    exact hv x

lemma integrable [FiniteDimensional K E] (hm : m.Good) (x : E) :
    Integrable (fun v => Real.log (m v x)) G.μ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨r, hr, h⟩ := hm.bounded x
  obtain ⟨s, hs, h'⟩ := hm.lower l
  refine integrable_of_le_of_le (hm.measurable x).log.aestronglyMeasurable ?_ ?_ hs.neg hr
  · filter_upwards [h', hm.ae_nd] with v hv hd
    apply (Real.le_log_iff_exp_le (hd.pos hx)).mpr
    simpa [hl, mul_comm, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)] using hv x
  · filter_upwards [h, hm.ae_nd] with v hv hd
    exact (Real.log_le_iff_le_exp (hd.pos hx)).mpr hv

lemma aemeasurable_det [FiniteDimensional K E] [Fintype ι] (hm : m.Good)
    (x : ι → E) : AEMeasurable (fun v => (m v).det x) G.μ := by
  classical
  apply G.aemeasurable_of_countable
  intro h
  have : Countable E := (finBasis K E).equivFun.injective.countable
  have : Countable (Basis ι K E) :=
    Function.Injective.countable (f := fun b : Basis ι K E => (⇑b)) DFunLike.coe_injective
  simp only [UltrametricSeminorm.det_def]
  exact AEMeasurable.iInf fun b => (G.aemeasurable _).mul
    (Finset.aemeasurable_fun_prod _ fun i _ => hm.measurable _)

variable [FiniteDimensional K E] [Fintype ι]

lemma ae_det_pos (hm : m.Good) (b : Basis ι K E) :
    ∀ᵐ v ∂G.μ, 0 < (m v).det b := by
  filter_upwards [hm.ae_nd] with v hv
  exact hv.det_pos (G.nonarch v) b

lemma integrable_det (hm : m.Good) (b : Basis ι K E) :
    Integrable (fun v => Real.log ((m v).det b)) G.μ := by
  choose r hr h using fun i => hm.lower (b.coord i)
  have hi : Integrable (fun v => ∑ i, r i v) G.μ := integrable_finsetSum _ fun i _ => hr i
  have hj : Integrable (fun v => ∑ i, Real.log (m v (b i))) G.μ :=
    integrable_finsetSum _ fun _ _ => hm.integrable _
  refine integrable_of_le_of_le (hm.aemeasurable_det b).log.aestronglyMeasurable ?_ ?_ hi.neg hj
  · filter_upwards [ae_all_iff.mpr h, hm.ae_det_pos b] with v hv hd
    apply (Real.le_log_iff_exp_le hd).mpr
    rw [Pi.neg_apply, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), mul_comm,
      Real.exp_sum]
    exact (m v).det_lower (G.nonarch v) b _ (fun _ => (Real.exp_pos _).le) hv
  · filter_upwards [hm.ae_nd, hm.ae_det_pos b] with v hv hd
    apply (Real.log_le_iff_le_exp hd).mpr
    exact ((m v).det_basis_le b).trans_eq (by simp [Real.exp_sum,
      Real.exp_log (hv.pos (b.ne_zero _))])

lemma deg_eq (hm : m.Good) (b : Basis ι K E) :
    m.deg = - ∫ v, Real.log ((m v).det b) ∂G.μ := by
  classical
  let c := finBasis K E
  let e := c.indexEquiv b
  let a := c.reindex e
  have hc (v) : (m v).det c = (m v).det a :=
    by simpa [a] using ((m v).det_reindex c e.symm).symm
  have h : (fun v => Real.log ((m v).det c)) =ᵐ[G.μ]
      fun v => Real.log (G.abs v (b.det a)) + Real.log ((m v).det b) := by
    filter_upwards [hm.ae_det_pos b] with v hv
    rw [hc, (m v).det_eq a b, Real.log_mul
      ((G.abs v).pos (b.isUnit_det a).ne_zero).ne' hv.ne']
  change - (∫ v, Real.log ((m v).det c) ∂G.μ) = _
  rw [integral_congr_ae h, integral_add (G.integrable _) (hm.integrable_det b), G.prod_eq,
    zero_add]

lemma deg_comp [FiniteDimensional K F] (hm : m.Good) (e : F ≃ₗ[K] E) :
    (m.comp e.toLinearMap).deg = m.deg := by
  let b := finBasis K F
  rw [hm.deg_eq (b.map e), AdelicMetric.deg]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun v => congrArg Real.log
    ((m v).det_comp_equiv e b))

lemma deg_le {n : AdelicMetric G E} (hm : m.Good) (hn : n.Good)
    (h : ∀ᵐ v ∂G.μ, ∀ x, m v x ≤ n v x) : n.deg ≤ m.deg := by
  unfold AdelicMetric.deg
  apply neg_le_neg
  apply integral_mono_ae (hm.integrable_det _) (hn.integrable_det _)
  filter_upwards [h, hm.ae_det_pos (finBasis K E)] with v hv hd
  exact Real.log_le_log hd (UltrametricSeminorm.det_mono hv _)

lemma deg_eq_of_equiv [FiniteDimensional K F] {n : AdelicMetric G F}
    (hm : m.Good) (hn : n.Good) (e : E ≃ₗ[K] F)
    (h : ∀ᵐ v ∂G.μ, ∀ x, n v (e x) = m v x) :
    m.deg = n.deg := by
  rw [← hn.deg_comp e]
  refine le_antisymm ((hn.comp e.toLinearMap e.injective).deg_le hm ?_)
    (hm.deg_le (hn.comp e.toLinearMap e.injective) ?_)
  · filter_upwards [h] with v hv x
    exact (hv x).le
  · filter_upwards [h] with v hv x
    exact (hv x).ge

lemma deg_sub_top (hm : m.Good) : (m.sub ⊤).deg = m.deg :=
  hm.deg_comp (Submodule.topEquiv ..)

lemma deg_zero [Subsingleton E] (hm : m.Good) : m.deg = 0 := by
  have : IsEmpty (Fin (finrank K E)) := by
    rw [finrank_zero_of_subsingleton]
    infer_instance
  let b := finBasis K E
  rw [hm.deg_eq b]
  have h (v) : (m v).det b = 1 := by
    rw [(m v).det_eq_prod (G.nonarch v) b (fun _ i => isEmptyElim i)]
    simp
  simp [h]

omit [FiniteDimensional K E] in
lemma deg_sub_bot (hm : m.Good) : (m.sub ⊥).deg = 0 := (hm.sub _).deg_zero

open OAI.NumberTheory.Transcendence.Arith

lemma deg_exact {A : Type} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [FiniteDimensional K F] (hm : m.Good)
    (i : A →ₗ[K] E) (f : E →ₗ[K] F)
    (hi : Function.Injective i) (hf : Function.Surjective f) (h : Function.Exact i f) :
    m.deg = (m.comp i).deg + (m.quotient f hf).deg := by
  obtain ⟨b, hb⟩ := Gauge.exists_compatibleDet hi hf h (finBasis K A) (finBasis K F)
  rw [hm.deg_eq b, AdelicMetric.deg, AdelicMetric.deg, ← neg_add, ← integral_add
    ((hm.comp i hi).integrable_det _) ((hm.quotient f hf).integrable_det _)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hm.ae_nd] with v hv
  exact hv.log_det_exact (G.nonarch v) hi hf hb

lemma deg_ker_quotient [FiniteDimensional K F] (hm : m.Good)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    m.deg = (m.sub (LinearMap.ker f)).deg + (m.quotient f hf).deg :=
  hm.deg_exact _ _ (LinearMap.ker f).injective_subtype hf (fun x => by simp)

lemma deg_sub_quotient (hm : m.Good) (S : Submodule K E) :
    m.deg = (m.sub S).deg + (m.quotient S.mkQ S.mkQ_surjective).deg := by
  exact hm.deg_exact _ _ S.injective_subtype _ (fun x => by simp)

end AdelicMetric.Good
end OAI.NumberTheory.Vojta.Geometry
end
end
end
end

-- Section Jac35
section
-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Foliation.MultilinearTarget
section
namespace OAI.NumberTheory.Vojta.Geometry
open MeasureTheory Module

variable {K : Type} [Field K] [CharZero K] {V : Type} [MeasurableSpace V]
  {G : GloballyValuedField K V} {ι : Type} [Fintype ι]
  {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
  [∀ i, FiniteDimensional K (E i)]
  {F : Type} [AddCommGroup F] [Module K F] [FiniteDimensional K F]

lemma SlopeInequality.spanning
    (hs : SlopeInequality)
    {m : ∀ i, AdelicMetric G (E i)} (hm : ∀ i, (m i).Good)
    {r : ι → ℝ} (hr : ∀ i, (m i).MinGE (r i))
    {n : AdelicMetric G F} (hn : n.Good)
    (t : MultilinearMap (RingHom.id K) E F) (ht : Submodule.span K (Set.range t) = ⊤)
    (c : V → ℝ) (hc : Integrable c G.μ)
    (hc' : ∀ᵐ v ∂G.μ, ∀ x, n v (t x) ≤ Real.exp (c v) * ∏ i, m i v (x i)) :
    finrank K F * ((∑ i, r i) - ∫ v, c v ∂G.μ) ≤ n.deg := by
  let b := finBasis K F
  let d := finrank K F
  let t' := b.det.toMultilinearMap.compMultilinearMap (β := fun _ => ι) (M₁' := fun _ ↦ E) (σ₁₃ := RingHom.id K) (fun _ ↦ t)
  have t'ne : t' ≠ 0 := by
    obtain ⟨y, hy, hy'⟩ := Foliation.exists_on_generators b.det.toMultilinearMap
      (fun _ ↦ Set.range t) b (by simp [ht])
      (by change b.det b ≠ 0; rw [b.det_self]; exact one_ne_zero)
    choose x hx using hy
    rw [← funext hx] at hy'
    intro e
    exact hy' (show t' (fun i ↦ x i.1 i.2) = 0 from by rw [e]; rfl)

  have bound : ∀ᵐ v ∂G.μ, ∀ x, G.abs v (t' x) ≤
      Real.exp (d * c v - Real.log ((n v).det b)) * ∏ i, m i.2 v (x i) := by
    filter_upwards [hc', hn.ae_det_pos b] with v hv pos
    intro x
    rw [Real.exp_sub, Real.exp_log pos, div_mul_eq_mul_div, le_div_iff₀ pos]
    let y j i := x ⟨j, i⟩
    change G.abs v (b.det (t ∘ y)) * _ ≤ _
    rw [← UltrametricSeminorm.det_eq]
    calc
      _ ≤ ∏ j, n v (t (y j)) := UltrametricSeminorm.det_le_prod _ _
      _ ≤ ∏ j, Real.exp (c v) * ∏ i, m i v (y j i) :=
        Finset.prod_le_prod₀ (fun j _ ↦ (n v).nonneg _) (fun j _ ↦ hv _)
      _ = _ := by
        rw [Finset.prod_mul_distrib, Fintype.prod_sigma]
        simp [d, y, Real.exp_nat_mul]
  have h := hs (E := fun i : (Σ _ : Fin d, ι) ↦ E i.2)
    (fun i ↦ m i.2) (fun i ↦ hm _) _ (fun i ↦ hr _) t' t'ne _
    ((hc.const_mul _).sub (hn.integrable_det b)) bound
  simp only [Pi.sub_apply] at h
  rw [Fintype.sum_sigma, integral_sub (hc.const_mul _) (hn.integrable_det b), integral_const_mul]
    at h
  simp [d] at h
  rw [hn.deg_eq b]
  linarith

lemma SlopeInequality.target
    (hs : SlopeInequality)
    {m : ∀ i, AdelicMetric G (E i)} (hm : ∀ i, (m i).Good)
    {r : ι → ℝ} (hr : ∀ i, (m i).MinGE (r i))
    {n : AdelicMetric G F} (hn : n.Good)
    {s : ℝ} (hs' : n.MaxLE s)
    (t : MultilinearMap (RingHom.id K) E F) (ht : t ≠ 0)
    (c : V → ℝ) (hc : Integrable c G.μ)
    (hc' : ∀ᵐ v ∂G.μ, ∀ x, n v (t x) ≤ Real.exp (c v) * ∏ i, m i v (x i)) :
    (∑ i, r i) - (∫ v, c v ∂G.μ) ≤ s := by
  let S := Submodule.span K (Set.range t)
  let t' := t.codRestrict S (fun x ↦ Submodule.subset_span ⟨x, rfl⟩)
  have span : Submodule.span K (Set.range t') = ⊤ := by
    apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  have h := hs.spanning hm hr (hn.sub S) t' span c hc hc'
  have hS : 0 < finrank K S := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro bad
    apply ht
    ext x
    exact Submodule.mem_bot K |>.mp (bad ▸ (t' x).property)
  exact le_of_mul_le_mul_left (a := (finrank K S : ℝ)) (h.trans ((hs' S).trans_eq (mul_comm ..)))
    (by exact_mod_cast hS)

end OAI.NumberTheory.Vojta.Geometry
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Slope.PositivePart
section
section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}

namespace AdelicMetric.Good

variable {m : AdelicMetric G E} [FiniteDimensional K E]

lemma deg_sub_sub (hm : m.Good) (S : Submodule K E) (T : Submodule K S) :
    ((m.sub S).sub T).deg = (m.sub (T.map S.subtype)).deg :=
  ((hm.sub S).sub T).deg_eq_of_equiv (hm.sub _)
    (T.equivMapOfInjective S.subtype S.injective_subtype)
    (Filter.Eventually.of_forall fun _ _ => rfl)

lemma deg_quotient_sub [FiniteDimensional K F] (hm : m.Good)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) (T : Submodule K F) :
    (m.sub (T.comap f)).deg =
      (m.sub (LinearMap.ker f)).deg + ((m.quotient f hf).sub T).deg := by
  let S := T.comap f
  have hi : LinearMap.ker f ≤ S := fun x hx => show f x ∈ T by simp [LinearMap.mem_ker.mp hx]
  let g : S →ₗ[K] T := f.restrict (fun _ hx => hx)
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hex : Function.Exact (Submodule.inclusion hi) g := by
    intro x
    constructor
    · intro h
      exact ⟨⟨x.1, show f x.1 = 0 from congrArg Subtype.val h⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext y.2
  have hq : (m.sub S).quotient g hg = (m.quotient f hf).sub T := by
    funext v
    apply UltrametricSeminorm.ext
    intro y
    apply le_antisymm
    · rcases y with ⟨y, hy⟩
      apply (m v).le_quotient (G.nonarch v) f hf (y := y)
      rintro x rfl
      exact (m.sub S v).quotient_le (G.nonarch v) g hg ⟨x, hy⟩
    · apply (m.sub S v).le_quotient
      rintro x rfl
      exact (m v).quotient_le (G.nonarch v) f hf x
  change (m.sub S).deg = _
  rw [(hm.sub S).deg_exact (Submodule.inclusion hi) g (Submodule.inclusion_injective _) hg hex,
    hq]
  rfl

lemma supermodular (hm : m.Good) (S T : Submodule K E) :
    (m.sub S).deg + (m.sub T).deg ≤ (m.sub (S ⊔ T)).deg + (m.sub (S ⊓ T)).deg := by
  let U := S.map T.mkQ
  let g : S →ₗ[K] U := T.mkQ.restrict (fun x hx => ⟨x, hx, rfl⟩)
  have hg : Function.Surjective g := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let i : ↥(S ⊓ T) →ₗ[K] S := Submodule.inclusion inf_le_left
  have hex : Function.Exact i g := by
    intro x
    constructor
    · intro h
      have hx : T.mkQ x.1 = 0 := congrArg Subtype.val h
      have hT : x.1 ∈ T := by simpa using hx
      exact ⟨⟨x.1, x.2, hT⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (show T.mkQ y.1 = 0 by simpa using y.2.2)
  have hd := hm.deg_quotient_sub T.mkQ T.mkQ_surjective U
  have hU : U.comap T.mkQ = S ⊔ T := by
    rw [show U = S.map T.mkQ from rfl, Submodule.comap_map_eq, T.ker_mkQ]

  let d (V : Submodule K E) := (m.sub V).deg
  change d _ = d _ + _ at hd
  rw [hU, T.ker_mkQ] at hd
  have hi := (hm.sub S).deg_exact i g (Submodule.inclusion_injective _) hg hex
  change d S = d (S ⊓ T) + _ at hi
  have hle := ((hm.quotient T.mkQ T.mkQ_surjective).sub U).deg_le
    ((hm.sub S).quotient g hg) (Filter.Eventually.of_forall fun v y => by
      apply (m.sub S v).le_quotient
      rintro x rfl
      exact (m v).quotient_le (G.nonarch v) T.mkQ T.mkQ_surjective x)
  change d S + d T ≤ d (S ⊔ T) + d (S ⊓ T)
  linarith

private lemma lattice {L : Type} [Lattice L] [OrderBot L]
    (hw : WellFounded (fun a b : L => a < b)) (hw' : WellFounded (fun a b : L => b < a))
    (d : L → ℝ) (h : ∀ a b, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) :
    ∃ a, (∀ b, d b ≤ d a) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ b < a, d b + δ ≤ d a := by
  obtain ⟨a, ha, hmax⟩ := hw'.has_min
    {x | ∃ δ : ℝ, 0 < δ ∧ ∀ y < x, d y + δ ≤ d x}
    ⟨⊥, 1, zero_lt_one, fun _ hy => False.elim (not_lt_of_ge bot_le hy)⟩
  refine ⟨a, fun b => ?_, ha⟩
  obtain ⟨δ, hδ, ha⟩ := ha
  have ha' (y) (hy : y ≤ a) : d y ≤ d a := by
    rcases hy.eq_or_lt with rfl|hy
    · exact le_rfl
    · linarith [ha y hy]
  by_contra! hb
  have hne : d a < d (a ⊔ b) := by
    linarith [ha' (a ⊓ b) inf_le_left, h a b]
  obtain ⟨c, hc, hmin⟩ := hw.has_min
    {x | a ≤ x ∧ d a < d x} ⟨a ⊔ b, le_sup_left, hne⟩
  obtain ⟨hac, hdc⟩ := hc
  have hac' : a < c := hac.lt_of_ne (fun he => hdc.ne (congrArg d he))
  apply hmax c _ hac'
  refine ⟨min δ (d c - d a), lt_min hδ (sub_pos.mpr hdc), fun y hy => ?_⟩
  rcases (show a ⊔ y ≤ c from sup_le hac hy.le).eq_or_lt with he|he
  · have hm : a ⊓ y < a := inf_le_left.lt_of_ne fun hm => by
      rw [← he, sup_eq_right.mpr (hm ▸ inf_le_right)] at hy
      exact (lt_irrefl y) hy
    have hs := h a y
    rw [he] at hs
    linarith [min_le_left δ (d c - d a), ha _ hm]
  · have : d (a ⊔ y) ≤ d a := le_of_not_gt fun h' => hmin _ ⟨le_sup_left, h'⟩ he
    linarith [min_le_right δ (d c - d a), ha' (a ⊓ y) inf_le_left, h a y]

lemma posPart_exists (hm : m.Good) :
    ∃ S : Submodule K E, (∀ U : Submodule K E, (m.sub U).deg ≤ (m.sub S).deg) ∧
      (∃ r : ℝ, 0 < r ∧ (m.sub S).MinGE r) ∧
      (m.quotient S.mkQ S.mkQ_surjective).MaxLE 0 := by
  have hw : WellFounded (fun a b : Submodule K E => a < b) :=
    Subrelation.wf (r := fun a b : Submodule K E => finrank K a < finrank K b)
      (fun {_ _} => Submodule.finrank_lt_finrank_of_lt)
      (measure (fun a : Submodule K E => finrank K a)).wf
  obtain ⟨S, hmax, δ, hδ, hlt⟩ :=
    lattice hw wellFounded_gt (fun S => (m.sub S).deg) hm.supermodular
  refine ⟨S, hmax, ⟨δ / ((finrank K S : ℝ) + 1), by positivity, fun T => ?_⟩, fun U => ?_⟩
  · rw [hm.deg_sub_sub S T]
    rcases (S.map_subtype_le T).eq_or_lt with he|he
    · have hn := LinearEquiv.finrank_eq (T.equivMapOfInjective S.subtype S.injective_subtype)
      rw [he] at hn
      have hd : (m.sub (T.map S.subtype)).deg = (m.sub S).deg :=
        congrArg (fun z => (m.sub z).deg) he
      rw [hd, hn, sub_self, mul_zero, sub_self]
    · refine le_trans ?_ (show δ ≤ _ by linarith [hlt _ he])
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      apply mul_le_mul_of_nonneg_left _ hδ.le
      linarith [show (0 : ℝ) ≤ finrank K T by positivity]
  · have h := hm.deg_quotient_sub S.mkQ S.mkQ_surjective U
    have hd : (m.sub (LinearMap.ker S.mkQ)).deg = (m.sub S).deg :=
      congrArg (fun z => (m.sub z).deg) S.ker_mkQ
    rw [hd] at h
    rw [zero_mul]
    linarith [hmax (U.comap S.mkQ)]

end AdelicMetric.Good
end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Foliation.SlopeTransfer
section
noncomputable section
open MeasureTheory Module Function

namespace OAI.NumberTheory.Vojta.Geometry

section

variable {K : Type} [Field K] [CharZero K] {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
    {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

lemma SlopeInequality.unit (h : SlopeInequality) (m : AdelicMetric G E)
    (hm : m.Good) (hst : ∀ᵐ v ∂G.μ, (m v).Strict) (r : ℝ) (hr : m.MinGE r)
    (ι : Type) [Fintype ι] (t : MultilinearMap (RingHom.id K) (fun _ : ι ↦ E) K) (hne : ∃ x, t x ≠ 0)
    (c : V → ℝ) (hc : Integrable c G.μ)
    (hb : ∀ᵐ v ∂G.μ, ∀ x, (∀ i, m v (x i) ≤ 1) →
      G.abs v (t x) ≤ Real.exp (c v)) :
    (Fintype.card ι : ℝ)*r ≤ ∫ v, c v ∂G.μ := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply h (fun _ ↦ m) (fun _ ↦ hm) _ (fun _ ↦ hr) t (by rintro rfl; simp at hne) c hc
  filter_upwards [hst, hb] with v hv hb
  exact UltrametricSeminorm.multilinear_bound_scalar (fun _ ↦ hv) t _ (Real.exp_nonneg _) hb

end

namespace Foliation

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    (P : Submodule K (Derivation k K K))

private lemma br_right (d e : P) (a : K) :
    P.mkQ ⁅d.val, (a • e).val⁆ = a • P.mkQ ⁅d.val, e.val⁆ := by
  have h : ⁅d.val, (a • e).val⁆ = a • ⁅d.val, e.val⁆ + d.val a • e.val := by
    ext
    simp [Derivation.commutator_apply, Derivation.leibniz]
    ring
  have he : P.mkQ e.val = 0 := by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact e.2
  rw [h, map_add, map_smul, map_smul, he, smul_zero, add_zero]

private def br : MultilinearMap (RingHom.id K) (fun _ : Bool ↦ ↥P) (Derivation k K K ⧸ P) := .mk'
  (fun d ↦ P.mkQ ⁅(d false).val, (d true).val⁆)
  (by
    intro d i x y
    cases i <;> simp [add_lie, lie_add])
  (by
    intro d i a x
    cases i <;> simp only [update_self, update_of_ne Bool.false_ne_true,
      update_of_ne Bool.false_ne_true.symm, RingHom.id_apply]
    · rw [← lie_skew (a • x).val, map_neg, br_right, ← lie_skew x.val, map_neg,
        smul_neg]
    · rw [br_right])

variable [CharZero K] [FiniteDimensional K (Derivation k K K)] {V : Type}
  [MeasurableSpace V] {G : GloballyValuedField K V} (h : SlopeInequality)
  (m : AdelicMetric G (Derivation k K K)) (hm : m.Good)
  (hv : ∀ᵐ v ∂G.μ, (m v).Strict ∧
    (∀ D, m v D ≤ 1 → ∀ x, G.abs v x ≤ 1 → G.abs v (D x) ≤ 1) ∧
    (∀ D E, m v D ≤ 1 → m v E ≤ 1 → m v ⁅D, E⁆ ≤ 1))

include h hm hv in
lemma algebraic_of_gap (r : ℝ) (hr : 0 < r) (hp : (m.sub P).MinGE r)
    (hn : (m.quotient P.mkQ P.mkQ_surjective).MaxLE 0) :
    Involutive P ∧ HasFirst P := by
  have hst : ∀ᵐ v ∂G.μ, (m.sub P v).Strict := by
    filter_upwards [hv] with v hv x hx
    exact hv.1 x.val (fun e ↦ hx (Subtype.ext e))
  have hb : br P = 0 := by
    by_contra hne
    suffices (∑ _i : Bool, r) - (∫ _v, (0 : ℝ) ∂G.μ) ≤ 0 by
      simp at this
      linarith
    apply h.target (fun _ ↦ hm.sub P) (fun _ ↦ hp) (hm.quotient _ _) hn
      (br P) hne (fun _ ↦ 0) (integrable_zero _ _ _)
    filter_upwards [hv, hst] with v hv hst

    apply UltrametricSeminorm.multilinear_bound (fun _ ↦ hst) _ (UltrametricSeminorm.zero _) (UltrametricSeminorm.smul _) (br P)
      _ (Real.exp_nonneg _)
    rw [Real.exp_zero]
    intro x hx
    exact ((m v).quotient_le (G.nonarch v) P.mkQ P.mkQ_surjective
      ⁅(x false).val, (x true).val⁆).trans (hv.2.2 _ _ (hx false) (hx true))
  have hi : Involutive P := by
    intro d e
    apply (P.ker_mkQ.le)
    rw [LinearMap.mem_ker]
    let x (b : Bool) := if b then e else d
    exact show br P x = 0 by rw [hb]; rfl
  refine ⟨hi, first P hi (m.sub P) ?_ r hr (h.unit _ (hm.sub P) hst r hp)⟩
  filter_upwards [hv] with v hv d
  exact hv.2.1 d.val

end Foliation

open Foliation

theorem foliationTransfer (h : SlopeInequality) : Transfer := by
  intro k K V _ _ _ _ _ _ G m hm hv hi
  obtain ⟨P, hp, ⟨r, hr, hr'⟩, hn⟩ := hm.posPart_exists
  obtain ⟨I, _, x, hx, hPx⟩ := (algebraic_of_gap P h m hm hv r hr hr' hn).2
  intro S
  rw [zero_mul, sub_nonneg]
  exact (hp S).trans (hi I x hx P hPx)

end OAI.NumberTheory.Vojta.Geometry
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Slope.TensorReduction
section
namespace OAI.NumberTheory.Vojta.Geometry

theorem tensorReduction (h : SlopeInequality) (hf : Foliation.Transfer → TangentBound) :
    TensorBound := by
  intro K V k _ _ _ _ _ _ _ G τ hk hτ hj ι _ t ht g hg hunit
  let : CharZero K := charZero_of_injective_ringHom (algebraMap k K).injective
  obtain ⟨m, hm, hmin, hv⟩ := hf (foliationTransfer h) K V k G τ hk hτ hj
  have hu := h.unit m hm (hv.mono fun _ hx ↦ hx.1) 0 hmin ι t (by
    contrapose! ht
    ext d
    exact ht _) g hg
  rw [mul_zero] at hu
  apply hu
  filter_upwards [hv, hunit] with v hv hunit d hd
  exact hunit d (fun i ↦ (hv.2 _ _).mp (hd i))

end OAI.NumberTheory.Vojta.Geometry
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Slope.TensorSlopeBound
section
noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry
namespace Flag

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}

lemma deg_scalar (m : AdelicMetric G K) (hm : m.Good) :
    m.deg = - ∫ v, Real.log (m v 1) ∂G.μ := by
  let b := Basis.singleton Unit K
  have h (v) : (m v).det b = m v 1 := by
    rw [(m v).det_eq_prod (G.nonarch v) b]
    · simp [b]
    · intro x i
      exact le_of_eq (by simpa [b] using ((m v).smul x 1).symm)
  simp only [hm.deg_eq b, h]

variable {n : ℕ} (b : Basis (Fin n) K E)

def cut (j : ℕ) : Submodule K E :=
  { add_mem' hx hy i hi := by rw [map_add, hx i hi, hy i hi, add_zero]
    carrier := {x | ∀ i : Fin n, j ≤ i.val → b.coord i x = 0}
    zero_mem' _ _ := map_zero _
    smul_mem' _ _ hx i hi := by rw [map_smul, hx i hi, smul_zero] }

lemma cut_n : cut b n = ⊤ :=
  top_unique (fun _ _ i hi => False.elim (not_le_of_gt i.isLt hi))

lemma cut_step (j : ℕ) : cut b j ≤ cut b (j + 1) :=
  fun _ hx i hi => hx i (le_of_lt hi)

def proj (i : Fin n) : cut b (i.val + 1) →ₗ[K] K :=
  (b.coord i).comp (cut b (i.val + 1)).subtype

lemma proj_surj (i : Fin n) : Function.Surjective (proj b i) := by
  have hb : b i ∈ cut b (i.val + 1) := by
    intro j hj
    simp [(show i < j from hj).ne]
  intro a
  exact ⟨a • ⟨b i, hb⟩, by simp [proj]⟩

lemma proj_exact (i : Fin n) :
    Function.Exact (Submodule.inclusion (cut_step b i.val)) (proj b i) := by
  intro x
  constructor
  · intro h
    have hx : x.1 ∈ cut b i.val := by
      intro j hj
      rcases (show i ≤ j from hj).eq_or_lt with rfl|hj
      · exact h
      · exact x.2 j hj
    exact ⟨⟨x.1, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.2 i le_rfl

lemma rank_step [FiniteDimensional K E] (i : Fin n) :
    finrank K (cut b (i.val + 1)) = 1 + finrank K (cut b i.val) := by
  rw [← (proj b i).finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr (proj_surj b i),
    (proj_exact b i).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)]
  simp

variable (m : AdelicMetric G E)

def line (i : Fin n) : AdelicMetric G K :=
  (m.sub (cut b (i.val + 1))).quotient (proj b i) (proj_surj b i)

def cost (i : Fin n) (v : V) : ℝ := Real.log (line b m i v 1)

lemma adapted {v : V} (hm : (m v).Nondegenerate) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis (Fin n) K E,
      InvariantTheory.Upper b a ∧ (∀ i, b.repr (a i) i = 1) ∧
      ∀ i, m v (a i) ≤ Real.exp (ε + cost b m i v) := by
  have step (i : Fin n) :
      ∃ x : E, (∀ j, i < j → b.repr x j = 0) ∧ b.repr x i = 1 ∧
        m v x ≤ Real.exp (ε + cost b m i v) := by
    have h : (m.sub (cut b (i.val + 1)) v).Nondegenerate :=
      hm.comp _ (Submodule.injective_subtype _)
    have hpos : 0 < line b m i v 1 :=
      (h.quotient (G.nonarch v) _ (proj_surj b i)).pos one_ne_zero
    obtain ⟨x, hx, hle⟩ := h.exists_lift (G.nonarch v) _ (proj_surj b i) 1 hε
    refine ⟨x, x.2, hx, ?_⟩
    rw [Real.exp_add, cost, Real.exp_log hpos]
    exact hle
  choose x hx diag hle using step
  have hd : b.det x = 1 := by
    have ht : (b.toMatrix x).BlockTriangular id := fun _ _ h => hx _ _ h
    rw [Basis.det_apply, Matrix.det_of_isUpperTriangular ht]
    simp [Basis.toMatrix_apply, diag]
  obtain ⟨li, sp⟩ := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (by rw [hd]; exact one_ne_zero))
  refine ⟨Basis.mk li sp.ge, ?_⟩
  rw [Basis.coe_mk]
  exact ⟨hx, diag, hle⟩

lemma weight_bound (d : ℕ → ℝ) (hd : ∀ j, d j ≤ d n)
    (w : Fin n → ℝ) (hw : Monotone w) (a : ℝ) (ha : ∀ i, a ≤ w i) :
    ∑ i, w i * (d i.val - d (i.val + 1)) ≤ a * (d 0 - d n) := by
  induction n generalizing d a with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    calc
      _ ≤ w 0 * (d 0 - d 1) + w 0 * (d 1 - d (n + 1)) := add_le_add le_rfl <| ih (fun j => d (j + 1)) (fun _ => hd _) (fun i => w i.succ)
          (fun _ _ h => hw (Fin.succ_le_succ_iff.mpr h)) _ (fun _ => hw (Fin.zero_le _))
      _ = w 0 * (d 0 - d (n + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_right (ha 0) (sub_nonpos.mpr (hd 0))

variable [FiniteDimensional K E]

lemma good_line (hm : m.Good) (i : Fin n) : (line b m i).Good :=
  (hm.sub _).quotient _ _

lemma integrable (hm : m.Good) (i : Fin n) :
    Integrable (cost b m i) G.μ :=
  (good_line b m hm i).integrable _

lemma degree_step (hm : m.Good) (i : Fin n) :
    (m.sub (cut b (i.val + 1))).deg =
      (m.sub (cut b i.val)).deg - ∫ v, cost b m i v ∂G.μ := by
  change _ = _ - ∫ v, Real.log (line b m i v 1) ∂G.μ
  rw [sub_eq_add_neg, ← deg_scalar _ (good_line b m hm i)]
  exact (hm.sub _).deg_exact _ _ (Submodule.inclusion_injective _) _ (proj_exact b i)

lemma weight_le (hm : m.Good) {r : ℝ} (hr : m.MinGE r)
    (w : Fin n → ℕ) (hw : Monotone w) :
    ∑ i, (w i : ℝ) * (∫ v, cost b m i v ∂G.μ) ≤ - ↑(∑ i, w i) * r := by
  let D (S : Submodule K E) := (m.sub S).deg - finrank K S * r
  let d j := D (cut b j)
  have hd j : d j ≤ d n := by
    unfold d
    rw [cut_n]
    unfold D
    rw [hm.deg_sub_top, finrank_top]
    linarith only [hr (cut b j)]
  rw [Nat.cast_sum, neg_mul, ← zero_sub, le_sub_iff_add_le, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  have we := weight_bound d hd (fun i => (w i : ℝ)) (fun _ _ h => Nat.cast_le.mpr (hw h))
    0 (fun _ => Nat.cast_nonneg _)
  rw [zero_mul] at we
  refine le_trans (le_of_eq ?_) we
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold d D
  rw [rank_step, degree_step b m hm, Nat.cast_add, Nat.cast_one]
  ring

end Flag

open Filter Topology

lemma local_estimate
    {K : Type} [Field K] {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
    {ι : Type} [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {n : ι → ℕ} {t : MultilinearMap (RingHom.id K) E K}
    (c : InvariantTheory.Certificate n t) (m : ∀ i, AdelicMetric G (E i))
    (v : V) (g : ℝ)
    (hm : ∀ i, (m i v).Nondegenerate)
    (hg : ∀ x, G.abs v (t x) ≤ Real.exp g * ∏ i, m i v (x i)) :
    Real.log (G.abs v c.q) ≤
      c.m * g + ∑ i, ∑ j, c.w i j * Flag.cost (c.basis i) (m i) j v := by
  let f i j := Flag.cost (c.basis i) (m i) j v
  let R (ε : ℝ) := c.m * g + ∑ i, ∑ j, c.w i j * (ε + f i j)
  have hR : Continuous R := by unfold R; fun_prop
  suffices Real.log (G.abs v c.q) ≤ R 0 by simpa [R, f]
  apply ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((hR.tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  choose a upper diag hle using fun i =>
    Flag.adapted (c.basis i) (m i) (hm i) (show 0 < ε from hε)
  apply (Real.log_le_iff_le_exp ((G.abs v).pos c.q_ne)).mpr
  have h := c.le (G.abs v) (G.nonarch v) a upper
    (fun i j => Real.exp (ε + f i j)) (Real.exp g)
    (fun j => (hg _).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => (m _ v).nonneg _) (fun _ _ => hle _ _))
      (Real.exp_pos _).le))
  unfold R
  rw [Real.exp_add]
  simpa [diag, Real.exp_sum, Real.exp_nat_mul] using h

theorem slopeInequality (git : InvariantTheory.TensorPrinciple) : SlopeInequality := by
  intro K _ _ V _ G ι _ E _ _ _ m hm r hr t ht g hg h
  obtain ⟨c⟩ := git.exists_cert (fun i => finrank K (E i)) (fun _ => rfl) ht
  let f i j v := c.w i j * Flag.cost (c.basis i) (m i) j v
  have hf i j : Integrable (f i j) G.μ := (Flag.integrable _ _ (hm i) j).const_mul _
  let F i v := ∑ j, f i j v
  have hF i : Integrable (F i) G.μ := integrable_finsetSum _ (fun j _ => hf i j)
  have hle i : (∫ v, F i v ∂G.μ) ≤ -(c.m : ℝ) * r i := by
    unfold F
    rw [integral_finsetSum _ (fun j _ => hf i j)]
    simpa only [f, integral_const_mul, c.w_sum] using
      Flag.weight_le (c.basis i) _ (hm i) (hr i) _ (c.w_mono i)
  have hs : Integrable (fun v => ∑ i, F i v) G.μ := integrable_finsetSum _ (fun i _ => hF i)
  have key : 0 ≤ c.m * (∫ v, g v ∂G.μ) + ∑ i, ∫ v, F i v ∂G.μ := by
    rw [← G.prod_eq c.q, ← integral_const_mul, ← integral_finsetSum _ (fun i _ => hF i),
      ← integral_add (hg.const_mul _) hs]
    refine integral_mono_ae (G.integrable _) ((hg.const_mul _).add hs) ?_
    filter_upwards [ae_all_iff.mpr (fun i => (hm i).ae_nd), h] with v hm hg
    exact local_estimate c m v (g v) hm hg
  apply le_of_mul_le_mul_left _ (show 0 < (c.m : ℝ) by exact_mod_cast c.m_pos)
  rw [← sub_nonneg, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
  exact key.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => hle i)))

end OAI.NumberTheory.Vojta.Geometry
end
end
end
