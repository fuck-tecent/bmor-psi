import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Geometry_Ultrafield_Basic
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Transcendence_Arith_AlgHeight_Roots
import Mathlib.FieldTheory.Normal.Closure
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_ArithmeticJacobian_GaloisUltraproduct

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Transfer

open Filter Module OAI.NumberTheory.Vojta.Geometry

section Closure

open IntermediateField

variable (B F : Type) [Field B] [NumberField B] [Field F] [NumberField F] [Algebra B F]

private lemma bound_closure :
    finrank B (normalClosure B F (AlgebraicClosure B)) ≤ finrank B F ^ finrank B F := by
  have hr (σ : F →ₐ[B] (AlgebraicClosure B)) : finrank B σ.fieldRange = finrank B F :=
    (AlgEquiv.ofInjectiveField σ).toLinearEquiv.finrank_eq.symm
  have hi : normalClosure B F (AlgebraicClosure B) =
      ⨆ σ ∈ Finset.univ, (σ : F →ₐ[B] (AlgebraicClosure B)).fieldRange := by
    simp [normalClosure]
  rw [hi]
  simpa only [hr, Finset.prod_const, Finset.card_univ, AlgHom.card] using
    OAI.NumberTheory.Transcendence.Arith.finrank_iSup_le Finset.univ (fun σ : F →ₐ[B] (AlgebraicClosure B) => σ.fieldRange)

structure Closure where
  N : Type
  [field : Field N]
  [nf : NumberField N]
  [alg : Algebra B N]
  [galois : IsGalois B N]
  emb : F →ₐ[B] N
  bound : finrank B N ≤ finrank B F ^ finrank B F

instance closureField (C : Closure B F) : Field C.N := C.field
instance closureNf (C : Closure B F) : NumberField C.N := C.nf
instance closureAlg (C : Closure B F) : Algebra B C.N := C.alg
instance closureGalois (C : Closure B F) : IsGalois B C.N := C.galois

lemma exists_closure : Nonempty (Closure B F) := by
  let N := normalClosure B F (AlgebraicClosure B)
  let σ : F →ₐ[B] (AlgebraicClosure B) := IsAlgClosed.lift
  have : IsNormalClosure B F N :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have hn : Normal B N := IsNormalClosure.normal (K := F)
  have := NumberField.of_module_finite B (↥N)
  exact ⟨{
    N := N
    galois := { to_normal := hn }
    emb :=
      (σ.codRestrict N.toSubalgebra (fun x => σ.fieldRange_le_normalClosure ⟨x, rfl⟩))
    bound := bound_closure B F
  }⟩

end Closure

variable {ι : Type} (u : Ultrafilter ι) (B N : ι → Type)
  [∀ i, Field (B i)] [∀ i, NumberField (B i)]
  [∀ i, Field (N i)] [∀ i, NumberField (N i)] [∀ i, Algebra (B i) (N i)]

structure Symmetry where
  G : Type
  [group : Group G]
  [fin : Fintype G]
  [act : MulSemiringAction G (Ultrafield u N)]
  rep : G → ∀ i, N i →ₐ[B i] N i
  smul_mk (g : G) (x) : g • (Ultrafield.mk x : (Ultrafield u N)) = Ultrafield.mk (fun i => rep g i (x i))
  inv {F : ι → Type} [∀ i, Field (F i)] [∀ i, Algebra (B i) (F i)]
    (e : ∀ i, F i →ₐ[B i] N i)
    (x : (Ultrafield u N)) :
    (∀ g : G, (∀ a : Ultrafield u F, g • Ultrafield.map (fun i => (e i).toRingHom) a =
        Ultrafield.map (fun i => (e i).toRingHom) a) → g • x = x) →
    x ∈ Set.range (Ultrafield.map (fun i => (e i).toRingHom))

instance symmetryGroup (S : Symmetry u B N) : Group S.G := S.group
instance symmetryFintype (S : Symmetry u B N) : Fintype S.G := S.fin
instance symmetryAction (S : Symmetry u B N) : MulSemiringAction S.G (Ultrafield u N) := S.act

noncomputable section

private abbrev galPi := ∀ i, N i ≃ₐ[B i] N i

private def restrict : (galPi B N) →* ArithmeticJacobian.galPi N where
  toFun f i := (f i).restrictScalars ℚ
  map_one' := rfl
  map_mul' _ _ := rfl

private def hom : (galPi B N) →* ((Ultrafield u N) ≃+* (Ultrafield u N)) :=
  (ArithmeticJacobian.hom u N).comp (restrict B N)

private lemma hom_apply (f : (galPi B N)) (x) :
    hom u B N f (Ultrafield.mk x) = Ultrafield.mk (fun i => f i (x i)) :=
  ArithmeticJacobian.hom_apply u N (restrict B N f) x


private lemma hom_congr {f g : (galPi B N)} (h : ∀ᶠ i in u, f i = g i) :
    hom u B N f = hom u B N g :=
  ArithmeticJacobian.hom_congr u N (h.mono fun _ => congrArg (AlgEquiv.restrictScalars ℚ))

variable [∀ i, IsGalois (B i) (N i)]

private lemma finite_range {r : ℕ} (hr : ∀ i, finrank (B i) (N i) ≤ r) : Finite (MonoidHom.range (hom u B N)) := by
  
  
  by_contra! h
  let a (k : Fin (r + 1)) : (MonoidHom.range (hom u B N)) := Infinite.natEmbedding _ k
  choose f hf using fun k => (a k).property
  have : ∀ᶠ i in u, Function.Injective (fun k => f k i) := by
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro l
    by_cases he : k = l
    · exact .of_forall fun _ _ => he
    have hn : ¬ ∀ᶠ i in u, f k i = f l i := by
      intro h
      have hm := hom_congr u B N h
      rw [hf, hf] at hm
      exact he (Fin.ext ((Infinite.natEmbedding _).injective (Subtype.ext hm)))
    rw [not_eventually, Ultrafilter.frequently_iff_eventually] at hn
    exact hn.mono fun _ h e => False.elim (h e)
  obtain ⟨i, hi⟩ := this.exists
  have h := Nat.card_le_card_of_injective _ hi
  rw [IsGalois.card_aut_eq_finrank, Nat.card_fin] at h
  exact (Nat.not_succ_le_self _ (h.trans (hr i)))

private lemma test_fixing {b K F : Type} [Field b] [NumberField b] [Field K] [NumberField K]
    [Algebra b K] [IsGalois b K] [Field F] [Algebra b F] (e : F →ₐ[b] K) (x : K) :
    ∃ σ : K ≃ₐ[b] K, ∃ y, (∀ z, σ (e z) = e z) ∧ (σ x = x → e y = x) := by
  let T := e.fieldRange
  by_cases hx : x ∈ T
  · obtain ⟨y, hy⟩ := hx
    exact ⟨1, y, fun _ => rfl, fun _ => hy⟩
  rw [← IsGalois.fixedField_fixingSubgroup T] at hx
  change ¬ ∀ σ : T.fixingSubgroup, σ.val x = x at hx
  obtain ⟨σ, hσ⟩ := not_forall.mp hx
  exact ⟨σ, 0, fun z => (T.mem_fixingSubgroup_iff _).mp σ.property _ ⟨z, rfl⟩,
    fun h => False.elim (hσ h)⟩

lemma exists_symmetry {r : ℕ} (hr : ∀ i, finrank (B i) (N i) ≤ r) :
    Nonempty (Symmetry u B N) := by
  have := finite_range u B N hr
  choose f hf using fun g : (MonoidHom.range (hom u B N)) => g.property
  refine ⟨{
    G := (MonoidHom.range (hom u B N))
    fin := Fintype.ofFinite _
    rep := fun g i => (f g i).toAlgHom
    smul_mk := ?_
    inv := ?_
  }⟩
  · intro g x
    change g.val _ = _
    rw [← hf, hom_apply]
    rfl
  · intro F _ _ e x h
    obtain ⟨x, rfl⟩ := Ultrafield.mk_surjective x
    choose σ y hσ hy using fun i => test_fixing (e i) (x i)
    have hx : hom u B N σ (Ultrafield.mk x) = Ultrafield.mk x := by
      refine h ⟨hom u B N σ, σ, rfl⟩ (fun a => ?_)
      change hom u B N σ _ = _
      obtain ⟨a, rfl⟩ := Ultrafield.mk_surjective a
      rw [Ultrafield.map_mk, hom_apply]
      exact congrArg _ (funext fun i => hσ i (a i))
    rw [hom_apply, Ultrafield.mk_eq_mk] at hx
    refine ⟨Ultrafield.mk y, ?_⟩
    rw [Ultrafield.map_mk, Ultrafield.mk_eq_mk]
    exact hx.mono hy

end

end OAI.NumberTheory.Vojta.Unbounded.Transfer
