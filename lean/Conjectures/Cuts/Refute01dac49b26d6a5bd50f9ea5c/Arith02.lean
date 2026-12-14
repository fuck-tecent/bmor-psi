import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Smooth.Field
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior040

-- Section Jac04
section
-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Transcendence.Fields.Core
section
section
noncomputable section

universe u v w

open Set Function Cardinal

section
open IntermediateField

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
  {K L M N : IntermediateField F E} {x : E} {s t : Set E}
  {E' : Type*} [Field E'] [Algebra F E']

def IntermediateField.adjoinSet (K : IntermediateField F E) (s : Set E) : IntermediateField F E :=
  (adjoin K s).restrictScalars F

section

variable (K s)

theorem IntermediateField.adjoinSet_eq : K.adjoinSet s = K ⊔ adjoin F s := by
  rw [adjoinSet, restrictScalars_adjoin, adjoin_union, adjoin_self]

theorem IntermediateField.le_adjoinSet : K ≤ K.adjoinSet s := by rw [adjoinSet_eq]; exact le_sup_left

theorem IntermediateField.subset_adjoinSet : s ⊆ K.adjoinSet s := subset_adjoin K s

@[simp] theorem IntermediateField.adjoinSet_empty : K.adjoinSet ∅ = K := by simp [adjoinSet_eq]

@[simp] theorem IntermediateField.adjoinSet_bot : (⊥ : IntermediateField F E).adjoinSet s = adjoin F s := by
  simp [adjoinSet_eq]

@[simp] theorem IntermediateField.adjoinSet_coe (L : IntermediateField F E) :
    K.adjoinSet (L : Set E) = K ⊔ L := by simp [adjoinSet_eq]

theorem IntermediateField.map_adjoinSet (f : E →ₐ[F] E') :
    (K.adjoinSet s).map f = (K.map f).adjoinSet (f '' s) := by
  rw [adjoinSet_eq, adjoinSet_eq, map_sup, adjoin_map]

end

theorem IntermediateField.adjoinSet_le_iff : K.adjoinSet s ≤ L ↔ K ≤ L ∧ s ⊆ L := by
  rw [adjoinSet_eq, sup_le_iff, adjoin_le_iff]

theorem IntermediateField.adjoinSet_mono (h : K ≤ L) (hst : s ⊆ t) : K.adjoinSet s ≤ L.adjoinSet t :=
  adjoinSet_le_iff.mpr ⟨h.trans (le_adjoinSet ..), hst.trans (subset_adjoinSet ..)⟩

theorem IntermediateField.adjoinSet_union (K : IntermediateField F E) (s t : Set E) :
    K.adjoinSet (s ∪ t) = (K.adjoinSet s).adjoinSet t := by
  simp only [adjoinSet_eq, adjoin_union, sup_assoc]

section

variable {I J : Type*} {a : I → E} {b : J → E}

variable {F' B : Type*} [Field F'] [Field B] [Algebra F' B] (g : E →+* B) (e : F ≃+* F')

theorem IntermediateField.ai_of_ringHom (f : F →+* F')
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (f x))
    (h : AlgebraicIndependent F' (g ∘ a)) : AlgebraicIndependent F a := by
  let := f.toAlgebra
  let := ((algebraMap F' B).comp f).toAlgebra
  have : IsScalarTower F F' B := .of_algebraMap_eq fun _ => rfl
  let j : E →ₐ[F] B := { g with commutes' := he }
  exact (h.restrictScalars (algebraMap F F').injective).of_comp j

theorem IntermediateField.ai_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    AlgebraicIndependent F' (g ∘ a) ↔ AlgebraicIndependent F a := by
  refine ⟨ai_of_ringHom g e.toRingHom he, fun h => ?_⟩
  let := (g.comp (algebraMap F E)).toAlgebra
  let j : E →ₐ[F] B := { g with commutes' := fun _ => rfl }
  apply ai_of_ringHom (RingHom.id B) e.symm.toRingHom _ (h.map' j.injective)
  intro x
  change algebraMap F' B x = g (algebraMap F E (e.symm x))
  rw [he, RingEquiv.apply_symm_apply]

theorem IntermediateField.isAlgebraic_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    IsAlgebraic F' (g x) ↔ IsAlgebraic F x := by
  have h := ai_ringHom_iff (a := fun _ : Unit => x) g e he
  rw [algebraicIndependent_singleton_iff (), algebraicIndependent_singleton_iff ()] at h
  exact not_iff_not.mp h

theorem IntermediateField.ai_bot : AlgebraicIndependent (⊥ : IntermediateField F E) a ↔
    AlgebraicIndependent F a :=
  ai_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)

theorem IntermediateField.ai_map_iff (f : E →ₐ[F] E') :
    AlgebraicIndependent (K.map f) (f ∘ a) ↔ AlgebraicIndependent K a :=
  ai_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv (fun _ => rfl)

theorem AlgebraicIndependent.mono_base (h : AlgebraicIndependent L a) (hKL : K ≤ L) :
    AlgebraicIndependent K a :=
  ai_of_ringHom (RingHom.id E) (IntermediateField.inclusion hKL).toRingHom (fun _ => rfl) h

theorem IntermediateField.ai_sum_comm : AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F (Sum.elim b a) :=
  algebraicIndependent_equiv' (Equiv.sumComm ..) (by ext (_ | _) <;> rfl)

theorem IntermediateField.ai_sum_iff : AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F a ∧ AlgebraicIndependent (adjoin F (range a)) b := by
  rw [ai_sum_comm, AlgebraicIndependent.sumElim_iff, algebraicIndependent_adjoin_iff]

theorem IntermediateField.ai_sum_iff' : AlgebraicIndependent K (Sum.elim a b) ↔
    AlgebraicIndependent K a ∧ AlgebraicIndependent (K.adjoinSet (range a)) b :=
  ai_sum_iff

end

def IntermediateField.acl (K : IntermediateField F E) : IntermediateField F E :=
  (algebraicClosure K E).restrictScalars F

theorem IntermediateField.mem_acl : x ∈ K.acl ↔ IsAlgebraic K x :=
  mem_algebraicClosure_iff

theorem IntermediateField.le_acl (K : IntermediateField F E) : K ≤ K.acl :=
  fun x hx => (algebraicClosure K E).algebraMap_mem ⟨x, hx⟩

theorem IntermediateField.acl_mono (h : K ≤ L) : K.acl ≤ L.acl :=
  algebraicClosure.le_restrictScalars K (extendScalars h) E

theorem IsAlgebraic.mono_base (hx : IsAlgebraic K x) (h : K ≤ L) : IsAlgebraic L x :=
  mem_acl.mp (acl_mono h (mem_acl.mpr hx))

theorem IntermediateField.ai_acl_iff {ι : Type*} {a : ι → E} :
    AlgebraicIndependent K.acl a ↔ AlgebraicIndependent K a :=
  ⟨fun h => h.mono_base K.le_acl, fun h => h.algebraicClosure⟩

@[simp] theorem IntermediateField.acl_acl (K : IntermediateField F E) : K.acl.acl = K.acl := by
  ext x
  rw [mem_acl, mem_acl]
  exact not_iff_not.mp (algebraicIndependent_iff_transcendental.symm.trans <|
    ai_acl_iff.trans algebraicIndependent_iff_transcendental)

theorem IntermediateField.acl_le_acl : K.acl ≤ L.acl ↔ K ≤ L.acl :=
  ⟨le_trans K.le_acl, fun h => L.acl_acl ▸ acl_mono h⟩

theorem IntermediateField.map_mem_acl (f : E →ₐ[F] E') :
    f x ∈ (K.map f).acl ↔ x ∈ K.acl :=
  mem_acl.trans ((isAlgebraic_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv
    (fun _ => rfl)).trans mem_acl.symm)

theorem IntermediateField.map_acl_le (f : E →ₐ[F] E') (K : IntermediateField F E) :
    K.acl.map f ≤ (K.map f).acl :=
  map_le_iff_le_comap.mpr fun _ h => (map_mem_acl f).mpr h

theorem IntermediateField.acl_eq_self (K : IntermediateField F E) [IsAlgClosed K] : K.acl = K := by
  refine le_antisymm ?_ K.le_acl
  rw [acl, eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E)]
  rintro _ ⟨x, rfl⟩
  exact x.2

theorem IntermediateField.isAlgebraic_iff_mem [IsAlgClosed K] : IsAlgebraic K x ↔ x ∈ K := by
  rw [← mem_acl, acl_eq_self]

instance (K : IntermediateField F E) [IsAlgClosed E] : IsAlgClosed K.acl :=
  show IsAlgClosed (algebraicClosure K E) from IsAlgClosure.isAlgClosed K

theorem IntermediateField.isAlgClosed_transfer {A B : Type*} [Field A] [Field B] [IsAlgClosed A] (e : A ≃+* B) :
    IsAlgClosed B := by
  constructor
  intro p
  have := (IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom
  simpa [Polynomial.map_map] using this

theorem IntermediateField.isAlgClosed_map (f : E →ₐ[F] E') (K : IntermediateField F E) [IsAlgClosed K] :
    IsAlgClosed (K.map f) :=
  isAlgClosed_transfer (K.equivMap f).toRingEquiv

theorem IntermediateField.map_acl (f : E →ₐ[F] E') (K : IntermediateField F E) [IsAlgClosed E] :
    K.acl.map f = (K.map f).acl := by
  have := isAlgClosed_map f K.acl
  exact le_antisymm (map_acl_le f K)
    ((acl_mono (map_mono f K.le_acl)).trans_eq (acl_eq_self _))

theorem IntermediateField.acl_bot : (⊥ : IntermediateField F E).acl = algebraicClosure F E := by
  ext x
  rw [mem_acl, mem_algebraicClosure_iff]
  exact isAlgebraic_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)

section
variable {ι : Type*} [Nonempty ι] {A : ι → IntermediateField F E} (hA : Directed (· ≤ ·) A)
include hA

theorem IntermediateField.mem_directed_iSup : x ∈ iSup A ↔ ∃ i, x ∈ A i := by
  rw [← SetLike.mem_coe, coe_iSup_of_directed hA, mem_iUnion]
  rfl

theorem IntermediateField.exists_of_finite_mem {J : Type*} [Finite J] (a : J → E) (h : ∀ j, a j ∈ iSup A) :
    ∃ i, ∀ j, a j ∈ A i := by
  choose f hf using fun j => (mem_directed_iSup hA).mp (h j)
  obtain ⟨i, hi⟩ := hA.finite_le f
  exact ⟨i, fun j => hi j (hf j)⟩

theorem IntermediateField.ai_iSup {J : Type*} {a : J → E} :
    AlgebraicIndependent ↥(iSup A) a ↔ ∀ i, AlgebraicIndependent (A i) a := by
  refine ⟨fun h i => h.mono_base (le_iSup ..), fun h => algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := exists_of_finite_mem hA (fun x : p.coeffs => x.1.1) (fun x => x.1.2)
  let f := (inclusion (le_iSup A i)).toRingHom
  have hm : p ∈ range (MvPolynomial.map f) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun x hx => ⟨⟨x, hi ⟨x, hx⟩⟩, rfl⟩
  obtain ⟨q, rfl⟩ := hm
  rw [(h i).eq_zero_of_aeval_eq_zero q
    ((MvPolynomial.eval₂_map f a (algebraMap _ E) q).symm.trans hp), map_zero]

theorem IntermediateField.mem_acl_iSup : x ∈ (iSup A).acl ↔ ∃ i, x ∈ (A i).acl := by
  rw [← not_iff_not, not_exists]
  simp only [mem_acl, ← Transcendental.eq_def, ← algebraicIndependent_iff_transcendental,
    ai_iSup hA]

end

section

variable {ι : Type*} {a : ι → E}

theorem IntermediateField.adjoinSet_finite (K : IntermediateField F E) (a : ι → E) :
    K.adjoinSet (range a) = ⨆ t : Finset ι, K.adjoinSet (a '' t) := by
  let f := fun t : Finset ι => K.adjoinSet (a '' t)
  refine le_antisymm (adjoinSet_le_iff.mpr
    ⟨(le_adjoinSet ..).trans (le_iSup f ∅), ?_⟩)
    (iSup_le fun t => adjoinSet_mono le_rfl (image_subset_range ..))
  rintro _ ⟨i, rfl⟩
  exact le_iSup f {i} (subset_adjoinSet _ _ ⟨i, Finset.mem_singleton_self _, rfl⟩)

theorem IntermediateField.mem_acl_adjoinSet_range : x ∈ (K.adjoinSet (range a)).acl ↔
    ∃ t : Finset ι, x ∈ (K.adjoinSet (a '' t)).acl := by
  rw [adjoinSet_finite]
  exact mem_acl_iSup (Monotone.directed_le fun _ _ h =>
    adjoinSet_mono le_rfl (image_mono h))

end

open AlgebraicIndependent

def IntermediateField.relDegree (K L : IntermediateField F E) : Cardinal.{u} :=
  Algebra.trdeg K (adjoin K (L : Set E))

variable {I : Type u} {a : I → E}

theorem IntermediateField.matroid_indep : (matroid F E).Indep s ↔ AlgebraicIndependent F ((↑) : s → E) :=
  matroid_indep_iff

theorem IntermediateField.matroid_closure : (matroid F E).closure s = ((adjoin F s).acl : Set E) := by
  ext
  rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
    SetLike.mem_coe, mem_acl, isAlgebraic_adjoin_iff]

theorem IntermediateField.matroid_closure' :
    (matroid K E).closure s = ((K.adjoinSet s).acl : Set E) :=
  matroid_closure

theorem IntermediateField.mk_le_cRk (h : AlgebraicIndependent F a) (hs : ∀ i, a i ∈ s) :
    Cardinal.mk I ≤ (matroid F E).cRk s := by
  rw [mk_congr (Equiv.ofInjective a h.injective)]
  exact (matroid_indep.mpr h.coe_range).cardinalMk_le_cRk_of_subset
    (range_subset_iff.mpr hs)

theorem IntermediateField.trdeg_eq_cRk (K : IntermediateField F E) :
    Algebra.trdeg F K = (matroid F E).cRk K := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
    rw [← hs.cardinalMk_eq_trdeg]
    exact mk_le_cRk (hs.1.map' K.val.injective) fun i => i.1.2
  · apply Matroid.cRk_le_iff.mpr
    intro s hs
    let a : s → K := fun x => ⟨x, hs.subset x.2⟩
    exact (of_comp (x := a) K.val (matroid_indep.mp hs.indep)).cardinalMk_le_trdeg

theorem IntermediateField.trdeg_adjoin_eq_cRk (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    Algebra.trdeg F (adjoin F s) = (matroid F E).cRk s := by
  rw [trdeg_eq_cRk]
  refine le_antisymm ?_ ((matroid F E).cRk_mono (subset_adjoin F s))
  rw [← Matroid.cRk_closure _ s, matroid_closure]
  exact (matroid F E).cRk_mono (le_acl _)

theorem IntermediateField.relDegree_eq_cRk (K L : IntermediateField F E) :
    K.relDegree L = (matroid K E).cRk L := by
  rw [relDegree, trdeg_adjoin_eq_cRk]

theorem IntermediateField.relDegree_le (h : L ≤ (K ⊔ M).acl) : K.relDegree L ≤ K.relDegree M := by
  rw [relDegree_eq_cRk, relDegree_eq_cRk, ← Matroid.cRk_closure _ (M : Set E),
    matroid_closure', adjoinSet_coe]
  exact (matroid K E).cRk_mono h

theorem IntermediateField.relDegree_mono (h : L ≤ M) : K.relDegree L ≤ K.relDegree M :=
  relDegree_le (h.trans (le_sup_right.trans (le_acl _)))

@[simp] theorem IntermediateField.relDegree_sup (K L : IntermediateField F E) :
    K.relDegree (K ⊔ L) = K.relDegree L :=
  le_antisymm (relDegree_le (le_acl _)) (relDegree_mono le_sup_right)

@[simp] theorem IntermediateField.relDegree_acl (K L : IntermediateField F E) :
    K.relDegree L.acl = K.relDegree L :=
  le_antisymm (relDegree_le (acl_mono le_sup_right)) (relDegree_mono L.le_acl)

theorem IntermediateField.relDegree_adjoinSet (K : IntermediateField F E) (s : Set E) :
    K.relDegree (K.adjoinSet s) = Algebra.trdeg K (adjoin K s) := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk]; rfl

theorem IntermediateField.relDegree_top (K : IntermediateField F E) :
    K.relDegree ⊤ = Algebra.trdeg K E := by
  rw [relDegree_eq_cRk, ← matroid_cRank_eq, ← Matroid.cRk_ground,
    matroid_e, coe_top]

theorem IntermediateField.relDegree_anti (h : K ≤ L.acl) : L.relDegree M ≤ K.relDegree M := by
  rw [relDegree_eq_cRk, relDegree_eq_cRk]
  exact Matroid.cRk_le_iff.mpr fun _ hs =>
    mk_le_cRk ((ai_acl_iff.mpr (matroid_indep.mp hs.indep)).mono_base h)
      (fun i => hs.subset i.2)

@[simp] theorem IntermediateField.acl_relDegree (K L : IntermediateField F E) :
    K.acl.relDegree L = K.relDegree L :=
  le_antisymm (relDegree_anti (K.le_acl.trans (le_acl _))) (relDegree_anti le_rfl)

theorem IntermediateField.relDegree_eq_zero : K.relDegree L = 0 ↔ L ≤ K.acl := by
  rw [relDegree, trdeg_eq_zero_iff, isAlgebraic_adjoin_iff_isAlgebraic]
  simp only [← mem_acl]
  exact forall₂_congr fun _ _ => .rfl

@[simp] theorem IntermediateField.relDegree_self (K : IntermediateField F E) : K.relDegree K = 0 :=
  relDegree_eq_zero.mpr K.le_acl

theorem IntermediateField.bot_relDegree (L : IntermediateField F E) :
    relDegree ⊥ L = Algebra.trdeg F L := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk]
  exact le_antisymm
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mp (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mpr (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))

theorem IntermediateField.relDegree_of_le (h : K ≤ L) :
    K.relDegree L = Algebra.trdeg K (extendScalars h) := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk, coe_extendScalars]

private theorem IntermediateField.tower_aux (h : K ≤ L) :
    Algebra.trdeg F K + K.relDegree L = Algebra.trdeg F L := by
  haveI : FaithfulSMul K (extendScalars h) := by
    constructor
    intro a b hab
    apply (algebraMap K (extendScalars h)).injective
    simpa only [Algebra.smul_def, mul_one] using hab (1 : extendScalars h)
  rw [relDegree_of_le h, trdeg_add_eq]
  rfl

theorem IntermediateField.relDegree_tower (h : K ≤ L) (h' : L ≤ M) :
    K.relDegree L + L.relDegree M = K.relDegree M := by
  rw [relDegree_of_le h, relDegree_of_le (h.trans h')]
  have hr : (extendScalars h).relDegree (extendScalars (h.trans h')) = L.relDegree M := by
    rw [relDegree_eq_cRk, relDegree_eq_cRk, coe_extendScalars]
    rfl
  rw [← hr]
  exact tower_aux (show extendScalars h ≤ extendScalars (h.trans h') from h')

theorem IntermediateField.relDegree_add (K L M : IntermediateField F E) :
    K.relDegree L + (K ⊔ L).relDegree M = K.relDegree (L ⊔ M) := by
  have := relDegree_tower (show K ≤ K ⊔ L from le_sup_left)
    (show K ⊔ L ≤ K ⊔ L ⊔ M from le_sup_left)
  rwa [relDegree_sup, relDegree_sup, sup_assoc, relDegree_sup] at this

theorem IntermediateField.relDegree_triangle (K L M : IntermediateField F E) :
    K.relDegree (L ⊔ M) ≤ K.relDegree L + L.relDegree M := by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_right.trans (le_acl _)))

theorem IntermediateField.relDegree_sup_le (K L M : IntermediateField F E) :
    K.relDegree (L ⊔ M) ≤ K.relDegree L + K.relDegree M := by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_left.trans (le_acl _)))

theorem IntermediateField.le_acl_of_relDegree_le (h : K.relDegree (L ⊔ M) ≤ K.relDegree L)
    (fin : K.relDegree L < ℵ₀) : M ≤ (K ⊔ L).acl := by
  rw [← relDegree_add] at h
  rw [← relDegree_eq_zero]
  refine nonpos_iff_eq_zero.mp ((add_le_add_iff_of_lt_aleph0 fin).mp ?_)
  rwa [zero_add, add_comm]

theorem IntermediateField.exists_ai_of_le_cRk (h : Cardinal.mk I ≤ (matroid F E).cRk s) :
    ∃ a : I → E, AlgebraicIndependent F a ∧ ∀ i, a i ∈ s := by
  obtain ⟨t, ht⟩ := (matroid F E).exists_isBasis s
  rw [← ht.cardinalMk_eq_cRk] at h
  obtain ⟨f⟩ := h
  exact ⟨_, (matroid_indep.mp ht.indep).comp f f.injective, fun i => ht.subset (f i).2⟩

theorem IntermediateField.trdeg_adjoin_le (F : Type*) [Field F] [Algebra F E] (a : I → E) :
    Algebra.trdeg F (adjoin F (range a)) ≤ Cardinal.mk I := by
  rw [trdeg_adjoin_eq_cRk]
  exact ((matroid F E).cRk_le_cardinalMk _).trans mk_range_le

theorem IntermediateField.trdeg_adjoin_of_ai (h : AlgebraicIndependent F a) :
    Algebra.trdeg F (adjoin F (range a)) = Cardinal.mk I :=
  le_antisymm (trdeg_adjoin_le ..) (by
    rw [trdeg_adjoin_eq_cRk]; exact mk_le_cRk h (mem_range_self))

theorem IntermediateField.ai_of_le_trdeg [Finite I] (h : Cardinal.mk I ≤ Algebra.trdeg F (adjoin F (range a))) :
    AlgebraicIndependent F a := by
  rw [trdeg_adjoin_eq_cRk] at h
  obtain ⟨b, hb, hb'⟩ := exists_ai_of_le_cRk h
  choose f hf using hb'
  have he : a ∘ f = b := funext hf
  subst b
  have hi := hb.injective.of_comp
  exact (algebraicIndependent_equiv
    (Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩)).mp hb

theorem IntermediateField.le_relDegree_iff :
    Cardinal.mk I ≤ K.relDegree L ↔ ∃ a : I → E, AlgebraicIndependent K a ∧ ∀ i, a i ∈ L := by
  rw [relDegree_eq_cRk]
  exact ⟨exists_ai_of_le_cRk, fun ⟨_, h, hm⟩ => mk_le_cRk h hm⟩

theorem IntermediateField.relDegree_adjoinSet_le (K : IntermediateField F E) (a : I → E) :
    K.relDegree (K.adjoinSet (range a)) ≤ Cardinal.mk I := by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_le ..

theorem IntermediateField.relDegree_adjoinSet_of_ai (h : AlgebraicIndependent K a) :
    K.relDegree (K.adjoinSet (range a)) = Cardinal.mk I := by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_of_ai h

theorem IntermediateField.ai_of_le_relDegree [Finite I] (h : Cardinal.mk I ≤ K.relDegree (K.adjoinSet (range a))) :
    AlgebraicIndependent K a := by
  rw [relDegree_adjoinSet] at h
  exact ai_of_le_trdeg h

theorem IntermediateField.mk_le_relDegree (ha : AlgebraicIndependent K a)
    (hr : ∀ i, a i ∈ (K ⊔ L).acl) : Cardinal.mk I ≤ K.relDegree L := by
  rw [← relDegree_sup, ← relDegree_acl]
  exact le_relDegree_iff.mpr ⟨a, ha, hr⟩

theorem IntermediateField.relDegree_le_mk (h : L ≤ (K.adjoinSet (range a)).acl) : K.relDegree L ≤ Cardinal.mk I :=
  (relDegree_mono h).trans (by rw [relDegree_acl]; exact relDegree_adjoinSet_le ..)

theorem IntermediateField.relDegree_of_basis (ha : AlgebraicIndependent K a)
    (hr : ∀ i, a i ∈ (K ⊔ L).acl)
    (hs : L ≤ (K.adjoinSet (range a)).acl) : K.relDegree L = Cardinal.mk I :=
  le_antisymm (relDegree_le_mk hs) (mk_le_relDegree ha hr)

theorem IntermediateField.exists_basis_subset (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent F ((↑) : t → E) ∧ s ⊆ (adjoin F t).acl := by
  obtain ⟨t, h⟩ := (matroid F E).exists_isBasis s
  refine ⟨t, h.subset, matroid_indep.mp h.indep, ?_⟩
  rw [← matroid_closure]
  exact h.subset_closure

theorem IntermediateField.exists_basis_subset' (K : IntermediateField F E) (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent K ((↑) : t → E) ∧ s ⊆ (K.adjoinSet t).acl :=
  exists_basis_subset K s

theorem IntermediateField.exists_rel_basis (K L : IntermediateField F E) :
    ∃ (I : Type u) (a : I → E), AlgebraicIndependent K a ∧ (∀ i, a i ∈ L) ∧
      L ≤ (K.adjoinSet (range a)).acl ∧ K.relDegree L = Cardinal.mk I := by
  obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset' K L
  have he : L ≤ (K.adjoinSet (range ((↑) : t → E))).acl := by rw [Subtype.range_coe]; exact hs
  exact ⟨t, _, hi, fun x => ht x.2, he, relDegree_of_basis hi
    (fun x => (show L ≤ (K ⊔ L).acl from le_sup_right.trans (le_acl _)) (ht x.2)) he⟩

theorem IntermediateField.tb_iff {J : Type*} {b : J → E} :
    IsTranscendenceBasis F b ↔ AlgebraicIndependent F b ∧ (adjoin F (range b)).acl = ⊤ := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    ← isAlgebraic_adjoin_iff_top]
  refine and_congr_right fun _ => ?_
  rw [eq_top_iff]
  exact ⟨fun h x _ => mem_acl.mpr (h.1 x), fun h => ⟨fun _ => mem_acl.mp (h trivial)⟩⟩

theorem IntermediateField.exists_tb_sum {J : Type*} {b : J → E} (h : AlgebraicIndependent F b) :
    ∃ s : Set E, IsTranscendenceBasis F (Sum.elim b ((↑) : s → E)) := by
  obtain ⟨s, _, hi, hs⟩ := exists_basis_subset' (adjoin F (range b)) univ
  refine ⟨s, tb_iff.mpr ⟨ai_sum_iff.mpr ⟨h, hi⟩, ?_⟩⟩
  rw [Set.Sum.elim_range, Subtype.range_coe, adjoin_union, ← adjoinSet_eq]
  exact top_unique hs

theorem IntermediateField.relDegree_map {B : Type u} [Field B] [Algebra F B]
    (f : E →ₐ[F] B) (K L : IntermediateField F E) :
    (K.map f).relDegree (L.map f) = K.relDegree L := by
  obtain ⟨I, a, ha,hm,hs,hr⟩ := exists_rel_basis K L
  rw [hr]
  apply relDegree_of_basis ((ai_map_iff f).mpr ha)
  · intro i
    apply le_acl
    exact (show L.map f ≤ _ from le_sup_right) ⟨a i, hm i, rfl⟩
  rw [range_comp, ← map_adjoinSet]
  exact (map_mono f hs).trans (map_acl_le ..)

theorem AlgebraicIndependent.replace_finite [Finite I] {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic (adjoin F (range b)) (a i)) :
    AlgebraicIndependent F b := by
  apply ai_of_le_trdeg
  rw [← bot_relDegree]
  apply mk_le_relDegree (ai_bot.mpr ha)
  rw [bot_sup_eq]
  exact fun i => mem_acl.mpr (h i)

theorem AlgebraicIndependent.replace_blocks {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ s : Set I, s.Finite → ∃ t, s ⊆ t ∧ t.Finite ∧
      ∀ i ∈ t, IsAlgebraic (adjoin F (b '' t)) (a i)) :
    AlgebraicIndependent F b := by
  refine algebraicIndependent_of_finite_type fun s hs => ?_
  obtain ⟨t, ht, hf, hm⟩ := h s hs
  have := hf.to_subtype
  have hb : AlgebraicIndependent F (fun i : t => b i) :=
    (ha.comp ((↑) : t → I) Subtype.val_injective).replace_finite (by
      rw [← image_eq_range]; exact fun i => hm i i.2)
  exact hb.comp (Set.inclusion ht) (Set.inclusion_injective ht)

theorem AlgebraicIndependent.replace_singletons {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic F⟮b i⟯ (a i)) :
    AlgebraicIndependent F b :=
  ha.replace_blocks fun s hs => ⟨s, subset_rfl, hs, fun i hi =>
    (h i).mono_base (adjoin.mono _ _ _ (singleton_subset_iff.mpr (mem_image_of_mem _ hi)))⟩

end
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Shared.FieldDerivation
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.FieldDerivation

section

variable {F K E : Type*} [Field F] [Field K] [Field E]

def prolong [Algebra F K] [Algebra K E] (D : Derivation F K K) :
    K →+* TrivSqZeroExt E E where
  toFun x := (algebraMap K E x, algebraMap K E (D x))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by
    simp only [map_add]
    rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap K E) x y
    · change algebraMap K E (D (x * y)) =
        algebraMap K E x * algebraMap K E (D y) + algebraMap K E (D x) * algebraMap K E y
      simp [Derivation.leibniz, smul_eq_mul, mul_comm]

def extract [Algebra F E] (f : E →+* TrivSqZeroExt E E) (fst : ∀ x, (f x).fst = x)
    (zero : ∀ a : F, (f (algebraMap F E a)).snd = 0) : Derivation F E E where
  toFun x := (f x).snd
  map_add' x y := by simp
  map_smul' c x := by simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, fst, zero]
  map_one_eq_zero' := by change (f 1).snd = 0; simp
  leibniz' x y := by
    change (f (x * y)).snd = x • (f y).snd + y • (f x).snd
    simp [TrivSqZeroExt.snd_mul, fst, smul_eq_mul, mul_comm]

end

private theorem smooth (K E : Type*) [Field K] [Field E] [Algebra K E] [CharZero E] :
    Algebra.FormallySmooth K E := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K E
  have := hx.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1

private theorem section_of_smooth {A E : Type*} [CommRing A] [Field E] [Algebra A E]
    [Algebra.FormallySmooth A E] (q : A →+* TrivSqZeroExt E E)
    (hq : ∀ a, (q a).fst = algebraMap A E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      ∀ a : A, f (algebraMap A E a) = q a := by
  let : Algebra A (TrivSqZeroExt E E) := q.toAlgebra
  let π : TrivSqZeroExt E E →ₐ[A] E :=
    { (TrivSqZeroExt.fstHom E E E).toRingHom with commutes' := hq }
  have ep : Function.Surjective π := fun x => ⟨(x, 0), rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, TrivSqZeroExt.kerIdeal_sq E E⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A E) π ep hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ π ep hn, f.commutes⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem lift_independent {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero E]
    {ι : Type*} {x : ι → E} (hx : AlgebraicIndependent K x) (v : ι → E)
    (d : K →+* TrivSqZeroExt E E) (hd : ∀ a, (d a).fst = algebraMap K E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      (∀ a : K, f (algebraMap K E a) = d a) ∧ ∀ i, (f (x i)).snd = v i := by
  let A := Algebra.adjoin K (Set.range x)
  let L := IntermediateField.adjoin K (Set.range x)
  have : Algebra.FormallySmooth A L := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallySmooth L E := smooth L E
  have : Algebra.FormallySmooth A E := .comp A L E
  let y : ι → TrivSqZeroExt E E := fun i => (x i, v i)
  let φ := MvPolynomial.eval₂Hom d y
  have hC (r : K) : φ (MvPolynomial.C r) = d r := MvPolynomial.eval₂Hom_C d y r
  have hX (i : ι) : φ (MvPolynomial.X i) = y i := MvPolynomial.eval₂Hom_X' d y i
  let π := (TrivSqZeroExt.fstHom E E E).toRingHom
  have hh : π.comp φ = (MvPolynomial.aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [hC, π] using hd a
    · intro i
      simp [hX, π, y]
      rfl
  let q : A →+* TrivSqZeroExt E E := φ.comp hx.aevalEquiv.symm.toRingHom
  have eval (p : MvPolynomial ι K) : q (hx.aevalEquiv p) = φ p := by
    change φ (hx.aevalEquiv.symm (hx.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hq (a : A) : (q a).fst = algebraMap A E a := by
    obtain ⟨p, rfl⟩ := hx.aevalEquiv.surjective a
    rw [eval, hx.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun hh p
  obtain ⟨f, hf, hf'⟩ := section_of_smooth q hq
  have hp (p : MvPolynomial ι K) : f (MvPolynomial.aeval x p) = φ p := by
    rw [← hx.algebraMap_aevalEquiv, hf', eval]
  refine ⟨f, hf, ?_, ?_⟩
  · intro a
    simpa [hC] using hp (MvPolynomial.C a)
  · intro i
    simpa [hX, y] using congrArg TrivSqZeroExt.snd (hp (MvPolynomial.X i))

section

variable {F K E : Type*} [Field F] [Field K] [Field E] [Algebra K E] [CharZero E]

theorem extend_derivation [Algebra F K] [Algebra F E] [IsScalarTower F K E]
    {ι : Type*} {x : ι → E} (h : AlgebraicIndependent K x) (D : Derivation F K K) (v : ι → E) :
    ∃ D' : Derivation F E E, (∀ a, D' (algebraMap K E a) = algebraMap K E (D a)) ∧
      ∀ i, D' (x i) = v i := by
  obtain ⟨f, hf, hc, hi⟩ := lift_independent h v (prolong D) (fun _ => rfl)
  have extend (x : K) : (f (algebraMap K E x)).snd = algebraMap K E (D x) := by rw [hc]; rfl
  have hz (a : F) : (f (algebraMap F E a)).snd = 0 := by
    rw [IsScalarTower.algebraMap_apply F K E, extend, D.map_algebraMap, map_zero]
  exact ⟨extract f hf hz, extend, hi⟩

theorem derivation_of_independent {ι : Type*} {x : ι → E}
    (hx : AlgebraicIndependent K x) (v : ι → E) :
    ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  obtain ⟨D, _, h⟩ := extend_derivation hx (0 : Derivation K K K) v
  exact ⟨D, h⟩

variable {y : E}

theorem deriv_zero_of_isAlgebraic (D : Derivation K E E) (h : IsAlgebraic K y) :
    D y = 0 := by
  have : CharZero K := CharZero.of_module E
  have hsep := (minpoly.irreducible h.isIntegral).separable
  have hp := D.map_aeval (minpoly K y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ..))

theorem isAlgebraic_iff_deriv_zero : IsAlgebraic K y ↔ ∀ D : Derivation K E E, D y = 0 := by
  refine ⟨fun h D => deriv_zero_of_isAlgebraic D h, fun h => ?_⟩
  by_contra hy
  have hyt : AlgebraicIndependent K (fun _ : Unit => y) :=
    algebraicIndependent_unique_type_iff.mpr hy
  obtain ⟨D, hD⟩ := derivation_of_independent hyt (fun _ => 1)
  exact zero_ne_one ((h D).symm.trans (hD ()))

open IntermediateField

variable {s : Set E} {D D' : Derivation K E E}

omit [CharZero E] in
private theorem deriv_zero_adjoin (h : ∀ x ∈ s, D x = 0) (hy : y ∈ adjoin K s) :
    D y = 0 := by
  induction hy using adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact D.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  | inv x _ hx => rw [D.leibniz_inv, hx, smul_zero]

theorem deriv_zero_of_isAlgebraic_adjoin
    (hy : IsAlgebraic (adjoin K s) y) (h : ∀ x ∈ s, D x = 0) : D y = 0 := by
  let d : Derivation (adjoin K s) E E := {
    toFun := D
    map_add' := map_add D
    map_smul' := by
      intro a x
      change D (a.val * x) = a.val * D x
      rw [D.leibniz, deriv_zero_adjoin h a.property, smul_zero, add_zero, smul_eq_mul]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  exact deriv_zero_of_isAlgebraic d hy

theorem deriv_eq_of_isAlgebraic_adjoin
    (hy : IsAlgebraic (adjoin K s) y) (h : ∀ x ∈ s, D x = D' x) : D y = D' y := by
  rw [← sub_eq_zero, ← Derivation.sub_apply]
  exact deriv_zero_of_isAlgebraic_adjoin hy fun x hx =>
    by rw [Derivation.sub_apply, sub_eq_zero, h x hx]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem algebraicIndependent_iff_deriv {ι : Type*} {x : ι → E} :
    AlgebraicIndependent K x ↔
      ∀ v : ι → E, ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  refine ⟨derivation_of_independent, fun h => ?_⟩
  classical
  apply algebraicIndependent_of_finite_type' (algebraMap K E).injective
  intro t _ _ i hi halg
  obtain ⟨D, hD⟩ := h fun j => if j ∈ t then 0 else 1
  have hne : D (x i) ≠ 0 := by rw [hD, ite_eq_right hi]; exact one_ne_zero
  let s := x '' t
  have his : IsAlgebraic (adjoin K s) (x i) :=
    halg.extendScalars (IsFractionRing.injective (Algebra.adjoin K s) (adjoin K s))
  apply hne
  apply deriv_zero_of_isAlgebraic_adjoin his
  rintro _ ⟨j, hj, rfl⟩
  rw [hD, ite_eq_left hj]

theorem deriv_intertwine_of_isAlgebraic_adjoin
    {L : Type*} [Field L] [Algebra K L] {D₂ : Derivation K L L}
    (e : E ≃ₐ[K] L)
    (hy : IsAlgebraic (adjoin K s) y)
    (h : ∀ x ∈ s, e (D x) = D₂ (e x)) : e (D y) = D₂ (e y) := by
  let d : Derivation K E E := {
    toFun x := e.symm (D₂ (e x))
    map_add' := by intros; simp
    map_smul' := by intros; simp
    map_one_eq_zero' := by change e.symm (D₂ (e 1)) = 0; simp
    leibniz' := by
      intro a b
      change e.symm (D₂ (e _)) = a * e.symm (D₂ (e b)) + b * e.symm (D₂ (e a))
      simp [D₂.leibniz, smul_eq_mul] }
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact deriv_eq_of_isAlgebraic_adjoin (D' := d) hy fun x hx =>
    show D x = e.symm (D₂ (e x)) by rw [← h x hx, e.symm_apply_apply]

end

end OAI.NumberTheory.Transcendence.FieldDerivation
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Fields.Kaehler
section
section
noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence.Fields

open IntermediateField Set KaehlerDifferential Module

variable {F : Type*} {E : Type u} [Field F] [Field E] {ι : Type*}

section Dual

variable {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {x : ι → V}

theorem exists_linearMap (h : LinearIndependent F x) (y : ι → W) :
    ∃ f : V →ₗ[F] W, ∀ i, f (x i) = y i := by
  obtain ⟨f, hf⟩ := ((Basis.span h).constr F y).exists_extend
  refine ⟨f, fun i => ?_⟩
  have e := (DFunLike.congr_fun hf (Basis.span h i)).trans ((Basis.span h).constr_basis F y i)
  rw [Basis.span_apply] at e
  exact e

theorem li_iff_dual :
    LinearIndependent F x ↔ ∀ y : ι → F, ∃ f : V →ₗ[F] F, ∀ i, f (x i) = y i := by
  classical
  refine ⟨exists_linearMap, fun h => ?_⟩
  choose f hf using fun i => h (fun j => if i = j then 1 else 0)
  exact .of_pairwise_dual_eq_zero_one x f (fun i j hij => (hf i j).trans (ite_eq_right hij))
    (fun i => (hf i i).trans (ite_eq_left rfl))

end Dual

variable [Algebra F E]
  {s t : Set E} {x : E} {a : ι → E} {K L M : IntermediateField F E}

def dSpan (F : Type*) [Field F] [Algebra F E] (s : Set E) : Submodule E Ω[E⁄F] :=
  Submodule.span E (D F E '' s)

theorem dSpan_mono (h : s ⊆ t) : dSpan F s ≤ dSpan F t :=
  Submodule.span_mono (image_mono h)

theorem dSpan_le {S : Submodule E Ω[E⁄F]} : dSpan F s ≤ S ↔ ∀ x ∈ s, D F E x ∈ S := by
  rw [dSpan, Submodule.span_le, image_subset_iff]; rfl

theorem D_mem_dSpan (hx : x ∈ s) : D F E x ∈ dSpan F s :=
  dSpan_le.mp le_rfl x hx

section

variable (F s t a)

@[simp] theorem dSpan_empty : dSpan F (∅ : Set E) = ⊥ := by simp [dSpan]
@[simp] theorem dSpan_univ : dSpan F (univ : Set E) = ⊤ := by
  simp [dSpan, span_range_derivation]

theorem dSpan_range : dSpan F (range a) = Submodule.span E (range (D F E ∘ a)) := by
  rw [dSpan, range_comp]

theorem dSpan_union : dSpan F (s ∪ t) = dSpan F s ⊔ dSpan F t := by
  simp [dSpan, image_union, Submodule.span_union]

end

theorem le_ker_lift {V : Type*} [AddCommGroup V] [Module F V] [Module E V]
    [IsScalarTower F E V] {d : Derivation F E V} :
    dSpan F s ≤ LinearMap.ker d.liftKaehlerDifferential ↔ ∀ x ∈ s, d x = 0 := by
  simp only [dSpan_le, LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D]

variable [CharZero E]

open FieldDerivation in
theorem ai_iff_li_differential :
    AlgebraicIndependent F a ↔ LinearIndependent E (D F E ∘ a) := by
  rw [algebraicIndependent_iff_deriv, li_iff_dual]
  refine forall_congr' fun y => ⟨fun ⟨d, h⟩ => ?_, fun ⟨f, h⟩ => ?_⟩
  · exact ⟨d.liftKaehlerDifferential,
      fun i => (d.liftKaehlerDifferential_comp_D (a i)).trans (h i)⟩
  exact ⟨f.compDer (D F E), h⟩

open FieldDerivation in
theorem mem_dSpan : D F E x ∈ dSpan F s ↔ x ∈ (adjoin F s).acl := by
  rw [mem_acl]
  constructor
  · intro hx
    refine isAlgebraic_iff_deriv_zero.mpr fun d => ?_
    have h : ∀ y ∈ s, (d.restrictScalars F) y = 0 := fun y hy =>
      d.map_algebraMap ⟨y, subset_adjoin F s hy⟩
    have := le_ker_lift.mpr h hx
    rw [LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D] at this
    exact this
  · intro hx
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun f hf => ?_
    exact deriv_zero_of_isAlgebraic_adjoin (D := f.compDer (D F E)) hx
      (fun _ hy => (Submodule.mem_dualAnnihilator _).mp hf _ (D_mem_dSpan hy))

theorem D_eq_zero : D F E x = 0 ↔ IsAlgebraic F x := by
  rw [← Submodule.mem_bot E, ← dSpan_empty, mem_dSpan, adjoin_empty, acl_bot,
    mem_algebraicClosure_iff]

theorem mem_dSpan_field : D F E x ∈ dSpan F (K : Set E) ↔ x ∈ K.acl := by
  rw [mem_dSpan, adjoin_self]

theorem dSpan_le_iff : dSpan F s ≤ dSpan F t ↔ s ⊆ (adjoin F t).acl := by
  rw [dSpan_le]
  simp only [mem_dSpan]
  rfl

theorem dSpan_field_le : dSpan F (K : Set E) ≤ dSpan F (L : Set E) ↔ K ≤ L.acl := by
  rw [dSpan_le_iff, adjoin_self]; rfl

section

variable (F s K L)

@[simp] theorem dSpan_adjoin : dSpan F (adjoin F s : Set E) = dSpan F s :=
  le_antisymm (dSpan_le_iff.mpr (le_acl _)) (dSpan_mono (subset_adjoin ..))

theorem dSpan_sup :
    dSpan F (↑(K ⊔ L)) = dSpan F (K : Set E) ⊔ dSpan F (L : Set E) := by
  rw [← dSpan_union, ← dSpan_adjoin F (_ ∪ _), adjoin_union, adjoin_self, adjoin_self]

theorem dSpan_adjoinSet :
    dSpan F (K.adjoinSet s : Set E) = dSpan F (K : Set E) ⊔ dSpan F s := by
  rw [adjoinSet_eq, dSpan_sup, dSpan_adjoin]

@[simp] theorem dSpan_acl : dSpan F (K.acl : Set E) = dSpan F (K : Set E) :=
  le_antisymm (dSpan_field_le.mpr le_rfl) (dSpan_mono K.le_acl)

end

theorem dSpan_eq_top : dSpan F s = ⊤ ↔ (adjoin F s).acl = ⊤ := by
  rw [eq_top_iff, eq_top_iff, ← dSpan_univ, dSpan_le_iff]
  rfl

theorem tb_iff_li_span :
    IsTranscendenceBasis F a ↔ LinearIndependent E (D F E ∘ a) ∧
      Submodule.span E (range (D F E ∘ a)) = ⊤ := by
  rw [tb_iff, ai_iff_li_differential, ← dSpan_range, dSpan_eq_top]

def kaehlerBasis (ha : IsTranscendenceBasis F a) : Basis ι E Ω[E⁄F] :=
  Basis.mk (tb_iff_li_span.mp ha).1 (tb_iff_li_span.mp ha).2.ge

@[simp] theorem kaehlerBasis_apply (ha : IsTranscendenceBasis F a) (i : ι) :
    kaehlerBasis ha i = D F E (a i) :=
  Basis.mk_apply ..

variable (F E) in
theorem rank_kaehler : Module.rank E Ω[E⁄F] = Algebra.trdeg F E := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F E
  rw [← ht.cardinalMk_eq_trdeg]
  exact Cardinal.lift_injective (kaehlerBasis ht).mk_eq_rank.symm

variable (F s) in
theorem rank_dSpan : Module.rank E (dSpan F s) = Algebra.trdeg F (adjoin F s) := by
  rw [trdeg_adjoin_eq_cRk]
  obtain ⟨t, ht⟩ := (AlgebraicIndependent.matroid F E).exists_isBasis s
  have he : dSpan F s = dSpan F (range ((↑) : t → E)) := by
    rw [Subtype.range_coe]
    refine le_antisymm ?_ (dSpan_mono ht.subset)
    rw [dSpan_le_iff, ← matroid_closure]
    exact ht.subset_closure
  rw [he, dSpan_range, ← ht.cardinalMk_eq_cRk]
  exact Cardinal.lift_injective (Basis.span (ai_iff_li_differential.mp
    (matroid_indep.mp ht.indep))).mk_eq_rank.symm

theorem relDegree_eq_rank (K L : IntermediateField F E) :
    K.relDegree L = Module.rank E (dSpan K (L : Set E)) :=
  (rank_dSpan ..).symm

section
omit [CharZero E]

variable (K)

abbrev dProj : Ω[E⁄F] →ₗ[E] Ω[E⁄K] := KaehlerDifferential.map F K E E

theorem dProj_D (x : E) : dProj K (D F E x) = D K E x :=
  map_D F K E E x

theorem dProj_surjective : Function.Surjective (dProj K) :=
  KaehlerDifferential.map_surjective F K E

theorem ker_dProj : LinearMap.ker (dProj K) = dSpan F (K : Set E) := by
  refine le_antisymm ?_ (dSpan_le.mpr fun x hx => ?_)
  · have h : (⊤ : Submodule K Ω[K⁄F]) ≤
        ((dSpan F (K : Set E)).restrictScalars K).comap (KaehlerDifferential.map F F K E) := by
      rw [← span_range_derivation, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      erw [SetLike.mem_coe, Submodule.mem_comap, KaehlerDifferential.map_D]
      exact D_mem_dSpan (x := (x : E)) (s := (K : Set E)) x.2
    rw [dProj, ← range_mapBaseChange]
    rintro _ ⟨x, rfl⟩
    induction x with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul x y => rw [mapBaseChange_tmul]; exact Submodule.smul_mem _ _ (@h y trivial)
  rw [LinearMap.mem_ker, dProj_D]
  exact (D K E).map_algebraMap ⟨x, hx⟩

theorem map_dSpan (s : Set E) : (dSpan F s).map (dProj K) = dSpan K s := by
  rw [dSpan, dSpan, Submodule.map_span, image_image]
  simp only [dProj_D]

theorem comap_dSpan (s : Set E) :
    (dSpan K s).comap (dProj K) = dSpan F s ⊔ dSpan F (K : Set E) := by
  rw [← map_dSpan, Submodule.comap_map_eq, ker_dProj]

theorem li_dProj_iff {v : ι → Ω[E⁄F]} :
    LinearIndependent E (dProj K ∘ v) ↔ LinearIndependent E v ∧
      Disjoint (Submodule.span E (range v)) (dSpan F (K : Set E)) := by
  rw [← ker_dProj]
  exact ⟨fun h => ⟨h.of_comp _, Submodule.range_ker_disjoint h⟩,
    fun ⟨hi, hd⟩ => hi.map hd⟩

end

theorem ai_field_iff :
    AlgebraicIndependent K a ↔ AlgebraicIndependent F a ∧
      Disjoint (dSpan F (range a)) (dSpan F (K : Set E)) := by
  have he : D K E ∘ a = dProj K ∘ (D F E ∘ a) :=
    funext fun i => (dProj_D K (a i)).symm
  rw [ai_iff_li_differential, ai_iff_li_differential, he, li_dProj_iff, dSpan_range]

variable {V : Type*} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

theorem deriv_ext (ha : IsTranscendenceBasis F a)
    {d d' : Derivation F E V} (h : ∀ i, d (a i) = d' (a i)) : d = d' := by
  have he : d.liftKaehlerDifferential = d'.liftKaehlerDifferential := by
    apply (kaehlerBasis ha).ext
    simpa only [kaehlerBasis_apply, Derivation.liftKaehlerDifferential_comp_D]
  exact Derivation.ext fun x => by
    rw [← d.liftKaehlerDifferential_comp_D x, he, Derivation.liftKaehlerDifferential_comp_D]

theorem exists_derivation (ha : AlgebraicIndependent F a) (y : ι → V) :
    ∃ d : Derivation F E V, ∀ i, d (a i) = y i := by
  obtain ⟨g, hg⟩ := exists_linearMap (ai_iff_li_differential.mp ha) y
  exact ⟨g.compDer (D F E), hg⟩

theorem extend_derivation {A : Type*} [Field A] [Algebra F A] [Algebra A E] [Module A V]
    [IsScalarTower F A E] [IsScalarTower F A V] [IsScalarTower A E V]
    (d : Derivation F A V) :
    ∃ d' : Derivation F E V, d'.compAlgebraMap A = d := by
  have : CharZero A := CharZero.of_module E
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F A
  obtain ⟨d', h⟩ := exists_derivation (hs.1.map' (IsScalarTower.toAlgHom F A E).injective)
    (fun i => d i)
  exact ⟨d', deriv_ext hs h⟩

end OAI.NumberTheory.Transcendence.Fields
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Displacement

open Matrix MvPolynomial

abbrev Coord (ι ν : Type*) := (ι × ι) ⊕ ν

variable {ι ν : Type*}

section Coordinates

variable {R : Type*}

def block (x : Coord ι ν → R) : Matrix ι ι R :=
  .of fun i j => x (.inl (i, j))

def glueCoords (m : Matrix ι ι R) (z : ν → R) : Coord ι ν → R :=
  Sum.elim (fun ij => m ij.1 ij.2) z

@[simp] theorem block_glueCoords (m : Matrix ι ι R) (z : ν → R) :
    block (glueCoords m z) = m := rfl

@[simp] theorem glueCoords_inl (m : Matrix ι ι R) (z : ν → R) (ij : ι × ι) :
    glueCoords m z (.inl ij) = m ij.1 ij.2 := rfl

@[simp] theorem glueCoords_inr (m : Matrix ι ι R) (z : ν → R) (j : ν) :
    glueCoords m z (.inr j) = z j := rfl

theorem coord_ext {x y : Coord ι ν → R}
    (h : block x = block y) (h' : ∀ j, x (.inr j) = y (.inr j)) : x = y := by
  funext c
  rcases c with (⟨i,j⟩ | j)
  · exact congrArg (fun m => m i j) h
  · exact h' j

variable [CommRing R] [Fintype ι]

def translate (x : Coord ι ν → R) (g : Matrix ι ι R) : Coord ι ν → R :=
  glueCoords (block x * g) (x ∘ Sum.inr)

variable (x : Coord ι ν → R) (g : Matrix ι ι R)

@[simp] theorem block_translate : block (translate x g) = block x * g := rfl

@[simp] theorem translate_inr (j : ν) : translate x g (.inr j) = x (.inr j) := rfl

theorem translate_inl (i j : ι) :
    translate x g (.inl (i,j)) = ∑ k, x (.inl (i,k)) * g k j := rfl

theorem translate_mul (g' : Matrix ι ι R) :
    translate x (g * g') = translate (translate x g) g' := by
  apply coord_ext
  · rw [block_translate, block_translate, block_translate, Matrix.mul_assoc]
  · exact fun _ => rfl

@[simp] theorem translate_one [DecidableEq ι] : translate x 1 = x := by
  apply coord_ext
  · rw [block_translate, mul_one]
  · exact fun _ => rfl

theorem map_translate {R' F : Type*} [CommRing R'] [FunLike F R R'] [RingHomClass F R R']
    (f : F) :
    f ∘ translate x g = translate (f ∘ x) (g.map f) := by
  funext c
  rcases c with (⟨i,j⟩ | j)
  · simp only [Function.comp_apply, translate_inl, map_sum, map_mul, Matrix.map_apply]
  · rfl

end Coordinates

section Frame

variable {R : Type*} [CommRing R] {e : ℕ}

def bFrame (i₀ : Fin e) (c : Matrix (Fin e) (Fin e) R) :
    Matrix (Fin e ⊕ Fin e) (Fin (2 * e)) R :=
  Matrix.of fun i a =>
    Sum.elim (fun j => (c ^ a.val) j i₀)
      (fun j => -(a.val : R) * (c ^ a.val) j i₀) i

theorem bFrame_map {R' : Type*} [CommRing R'] (i₀ : Fin e)
    (c : Matrix (Fin e) (Fin e) R) (f : R →+* R') :
    bFrame i₀ (c.map f) = (bFrame i₀ c).map f := by
  ext (i|i) a <;> simp [bFrame, ← Matrix.map_pow]

end Frame

abbrev argField (x : Coord ι ν → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range x)

structure Witness {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
    (G : Subgroup (GL ι ℂ)) (x : Coord ι ν → ℂ) (y : ℂ) where
  D : Derivation ℚ ℂ ℂ
  L : Matrix (Coord ι ν) (Coord ι ν) ℤ
  w : ℂ
  e : ℕ
  d : MvPolynomial (Coord ι ν) ℤ
  u : Fin e → MvPolynomial (Coord ι ν) ℤ
  c : Matrix (Fin e) (Fin e) (MvPolynomial (Coord ι ν) ℤ)
  indep : AlgebraicIndependent ℚ x
  y_ne : y ≠ 0
  D_x : D ∘ x = (L.map (Int.castRingHom ℂ)).mulVec x
  equivariance {R : Type} [CommRing R] (x' : Coord ι ν → R) (g : Matrix ι ι R) :
    (L.map (Int.castRingHom R)).mulVec (translate x' g) =
    translate ((L.map (Int.castRingHom R)).mulVec x') g
  w_eq : w = D y / y
  e_pos : 0 < e
  d_ne : aeval x d ≠ 0
  linearIndependent : LinearIndependent (argField x) (fun i : Fin e => w ^ i.val)
  w_pow : aeval x d * w ^ e = ∑ i, aeval x (u i) * w ^ i.val
  y_mul (j : Fin e) :
    aeval x d * y * w ^ j.val = ∑ i, aeval x (c i j) * w ^ i.val
  moves : ∃ i, ∃ g ∈ G,
    aeval x (u i) * aeval (translate x g.val) d ≠
    aeval (translate x g.val) (u i) * aeval x d
  det_ne : c.det ≠ 0
  frame : Function.Bijective (bFrame ⟨0, e_pos⟩ (c.map (aeval x))).mulVec

end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Exponential.Displacement.EquivariantDerivation
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Displacement

open Matrix

variable {ι ν : Type} [Fintype ι]

def act {R : Type} [CommRing R] (a x : Coord ι ν → R) : Coord ι ν → R :=
  glueCoords (block a * block x)
    (fun j => a (.inr j) * x (.inr j))

theorem act_inl {R : Type} [CommRing R] (a x : Coord ι ν → R) (i j : ι) :
    act a x (.inl (i,j)) = ∑ k, a (.inl (i,k)) * x (.inl (k,j)) := rfl

theorem act_inr {R : Type} [CommRing R] (a x : Coord ι ν → R) (j : ν) :
    act a x (.inr j) = a (.inr j) * x (.inr j) := rfl

theorem act_equivariance {R : Type} [CommRing R] (a x : Coord ι ν → R) (g : Matrix ι ι R) :
    act a (translate x g) = translate (act a x) g := by
  apply coord_ext
  · exact (Matrix.mul_assoc _ _ _).symm
  · exact fun _ => rfl

theorem act_add {R : Type} [CommRing R] (a b x : Coord ι ν → R) :
    act (a+b) x = act a x + act b x := by
  apply coord_ext
  · exact Matrix.add_mul (block a) (block b) (block x)
  · intro j
    exact add_mul _ _ _

theorem act_smul {R : Type} [CommRing R] (t : R) (a x : Coord ι ν → R) :
    act (t • a) x = t • act a x := by
  apply coord_ext
  · exact Matrix.smul_mul t (block a) (block x)
  · intro j
    exact mul_assoc _ _ _

def actMatrix [DecidableEq ι] [DecidableEq ν] (a : Coord ι ν → ℤ) :
    Matrix (Coord ι ν) (Coord ι ν) ℤ :=
  .of fun
    | .inl (i,j), .inl (k,l) => if j = l then a (.inl (i,k)) else 0
    | .inr j, .inr l => if j = l then a (.inr j) else 0
    | _, _ => 0

theorem actMatrix_mul [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    {R : Type} [CommRing R] (a : Coord ι ν → ℤ) (x : Coord ι ν → R) :
    ((actMatrix a).map (Int.castRingHom R)).mulVec x = act (fun i => ↑(a i)) x := by
  funext i
  rcases i with (⟨i,j⟩ | i)
  · simp [act_inl, actMatrix, mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, apply_ite, ite_mul]
  · simp [act_inr, actMatrix, mulVec, dotProduct, Fintype.sum_sum_type,
      apply_ite, ite_mul]

variable (x : Coord ι ν → ℂ)

def good : AddSubmonoid (Derivation ℚ ℂ ℂ) :=
  { add_mem' := by
      rintro D E ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨a+b, fun i => ?_⟩
      rw [Derivation.add_apply, ha, hb, ← Pi.add_apply, ← act_add]
      simp only [Pi.add_apply, Int.cast_add, Pi.add_def]
    carrier := {D | ∃ a : Coord ι ν → ℤ, ∀ i, D (x i) = act (fun k => ↑(a k)) x i}
    zero_mem' := by
      refine ⟨0, ?_⟩
      rintro (⟨i,j⟩ | i) <;> simp [act_inl, act_inr] }

theorem act_zero {R : Type} [CommRing R] (x : Coord ι ν → R) : act 0 x = 0 := by
  funext i
  rcases i with (⟨i,j⟩ | i) <;> simp [act_inl, act_inr]

variable {x}
variable [DecidableEq ι]

theorem act_surj (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (z : Coord ι ν → ℂ) :
    ∃ a, act a x = z := by
  refine ⟨glueCoords (block z * (hx'.unit⁻¹).val)
    (fun j => z (.inr j) / x (.inr j)), ?_⟩
  apply coord_ext
  · change block z * (hx'.unit⁻¹).val * hx'.unit.val = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  · intro j
    exact div_mul_cancel₀ _ (hx.ne_zero _)

variable [Fintype ν]

open FieldDerivation in
theorem exists_good (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {t : ℂ} (ht : t ∉ qbar) :
    ∃ D ∈ good x, D t ≠ 0 := by
  classical
  by_contra! h
  have span (a : Coord ι ν → ℂ) :
      ∃ D : Derivation ℚ ℂ ℂ, (∀ i, D (x i) = act a x i) ∧ D t = 0 := by
    induction a using Pi.single_induction with
    | zero => exact ⟨0, by simp [act_zero], rfl⟩
    | add a b ha hb =>
      obtain ⟨D, hD, hDt⟩ := ha
      obtain ⟨E, hE, hEt⟩ := hb
      exact ⟨D + E, by simp [hD, hE, act_add], by simp [hDt, hEt]⟩
    | single i m =>
      let b : Coord ι ν → ℤ := Pi.single i 1
      let c : Coord ι ν → ℂ := fun k => ↑(b k)
      obtain ⟨D, hD⟩ := derivation_of_independent hx (act c x)
      have hz := h D ⟨b, hD⟩
      rw [show Pi.single i m = m • c by
        funext j
        by_cases i = j
        · subst j; simp [c, b]
        · simp [c, b, Ne.symm ‹i ≠ j›]]
      rw [act_smul]
      exact ⟨m • D, by simp [hD], by simp [hz]⟩
  apply ht
  rw [mem_algebraicClosure_iff]
  apply isAlgebraic_iff_deriv_zero.mpr
  intro D
  obtain ⟨a, ha⟩ := act_surj hx hx' (D ∘ x)
  obtain ⟨E, hE, hEt⟩ := span a
  have hgood : D - E ∈ good x := by
    refine ⟨0, fun i => ?_⟩
    rw [Derivation.sub_apply, hE, ha]
    simp
    exact congrFun (act_zero x).symm i
  simpa [hEt] using h _ hgood

theorem exists_good_fin (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ t ∈ s, t ∉ qbar) :
    ∃ D ∈ good x, ∀ t ∈ s, D t ≠ 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | @insert t s _ hs ih =>
    obtain ⟨D, hD, hDs⟩ := ih fun z hz => hs' z (.inr hz)
    by_cases h : D t = 0
    · obtain ⟨E, hE, hEt⟩ := exists_good hx hx' (hs' t (.inl rfl))
      obtain ⟨n, hn⟩ :=
        ((hs.image (fun z => -E z / D z)).preimage Nat.cast_injective.injOn).exists_notMem
      refine ⟨n • D + E, add_mem ((good x).nsmul_mem hD n) hE, ?_⟩
      rintro z (rfl | hz)
      · simpa [h] using hEt
      · rw [Derivation.add_apply, Derivation.smul_apply, nsmul_eq_mul]
        intro he
        apply hn
        exact ⟨z, hz, (div_eq_iff (hDs z hz)).mpr (eq_neg_of_add_eq_zero_left he).symm⟩
    · exact ⟨D, hD, Set.forall_mem_insert.mpr ⟨h, hDs⟩⟩

omit [Fintype ν] [DecidableEq ι] in
theorem algEquiv_act (a : Coord ι ν → ℤ) (τ : ℂ ≃ₐ[ℚ] ℂ) :
    τ ∘ act (fun k => ↑(a k)) x = act (fun k => ↑(a k)) (τ ∘ x) := by
  funext k
  rcases k with (⟨i,j⟩ | j) <;> simp [act_inl, act_inr]

omit [Fintype ν] [DecidableEq ι] in
open FieldDerivation in
theorem good_intertwine {D : Derivation ℚ ℂ ℂ} (hD : D ∈ good x)
    {τ : ℂ ≃ₐ[ℚ] ℂ} {g : Matrix ι ι ℂ}
    (hg : ∀ i j, g i j ∈ qbar) (hτ : τ ∘ x = translate x g)
    {t : ℂ} (ht : IsAlgebraic (argField x) t) :
    τ (D t) = D (τ t) := by
  obtain ⟨a, ha⟩ := hD
  apply deriv_intertwine_of_isAlgebraic_adjoin τ ht
  rintro _ ⟨k, rfl⟩
  rw [ha, ← Function.comp_apply (f := τ), ← Function.comp_apply (f := τ),
    algEquiv_act, hτ, act_equivariance]
  have hgd (i j) := deriv_zero_of_isAlgebraic D (mem_algebraicClosure_iff.mp (hg i j))
  rcases k with (⟨i,j⟩ | j)
  · simp only [translate_inl, map_sum, D.leibniz, hgd, mul_zero, zero_add, smul_eq_mul, ha]
    simp [mul_comm]
  · rw [translate_inr, translate_inr, ha]

section

def SameLine (a b : ℂ) : Prop :=
  ∃ c ∈ qbar, c ≠ 0 ∧ a = c * b

namespace SameLine

theorem refl (a : ℂ) : SameLine a a :=
  ⟨1, one_mem _, one_ne_zero, (one_mul _).symm⟩

variable {a b d : ℂ}

theorem symm (h : SameLine a b) : SameLine b a := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  exact ⟨c⁻¹, inv_mem hc, inv_ne_zero hc', (inv_mul_cancel_left₀ hc' _).symm⟩

theorem trans (h : SameLine a b) (h' : SameLine b d) : SameLine a d := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  obtain ⟨e, he, he', rfl⟩ := h'
  exact ⟨c * e, mul_mem hc he, mul_ne_zero hc' he', (mul_assoc ..).symm⟩

theorem ne (h : SameLine a b) (hb : b ≠ 0) : a ≠ 0 := by
  obtain ⟨c, _, hc, rfl⟩ := h
  exact mul_ne_zero hc hb

theorem div_mem (h : SameLine a b) : a / b ∈ qbar := by
  obtain ⟨c, hc, _, rfl⟩ := h
  by_cases hb : b = 0
  · simp [hb]
  rwa [mul_div_cancel_right₀ _ hb]

theorem of_div_mem (ha : a ≠ 0) (hb : b ≠ 0) (h : a / b ∈ qbar) : SameLine a b :=
  ⟨_, h, div_ne_zero ha hb, (div_mul_cancel₀ _ hb).symm⟩

theorem map (h : SameLine a b)
    {K : Type*} [Field K] [Algebra K ℂ] (τ : ℂ ≃ₐ[K] ℂ) :
    SameLine (τ a) (τ b) := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  refine ⟨τ c, ?_, (map_ne_zero τ).mpr hc', map_mul τ c b⟩
  rw [mem_algebraicClosure_iff] at hc ⊢
  exact hc.algHom (⟨τ.toRingEquiv.toRingHom, RingHom.map_rat_algebraMap _⟩ : ℂ →ₐ[ℚ] ℂ)

theorem of_pow {n : ℕ} (hn : 0 < n) (h : SameLine (a ^ n) (b ^ n)) :
    SameLine a b := by
  by_cases hb : b = 0
  · have ha : a = 0 := by
      by_contra hne
      exact h.symm.ne (pow_ne_zero _ hne) (by rw [hb, zero_pow hn.ne'])
    rw [ha, hb]
    exact refl _
  have ha : a ≠ 0 := fun e => h.ne (pow_ne_zero _ hb) (by rw [e, zero_pow hn.ne'])
  apply of_div_mem ha hb
  rw [mem_algebraicClosure_iff]
  apply IsAlgebraic.of_pow hn
  rw [div_pow]
  exact mem_algebraicClosure_iff.mp h.div_mem

theorem mul {a' b' : ℂ} (h : SameLine a b) (h' : SameLine a' b') :
    SameLine (a * a') (b * b') := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  obtain ⟨e, he, he', rfl⟩ := h'
  exact ⟨c * e, mul_mem hc he, mul_ne_zero hc' he', mul_mul_mul_comm ..⟩

theorem prod {ι : Type*} {s : Finset ι} {f g : ι → ℂ} (h : ∀ i ∈ s, SameLine (f i) (g i)) :
    SameLine (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem eq_of_add_one (τ : ℂ ≃ₐ[qbar] ℂ) (h : SameLine (τ a) a)
    (h' : SameLine (τ (a+1)) (a+1)) : τ a = a := by
  obtain ⟨c, hc, _, hc'⟩ := h
  obtain ⟨e, he, _, he'⟩ := h'
  rw [map_add, map_one, hc', mul_add, mul_one] at he'
  by_cases hce : c = e
  · subst e
    rw [hc', ← add_left_cancel he', one_mul]
  have ha : a = (e-1) / (c-e) := by
    apply (eq_div_iff (sub_ne_zero.mpr hce)).mpr
    linear_combination he'
  have hqa : a ∈ qbar := ha.symm ▸ qbar.div_mem (sub_mem he (one_mem _)) (sub_mem hc he)
  exact τ.commutes ⟨a, hqa⟩

theorem pow_apply {K : Type*} [Field K] [Algebra K ℂ] {τ : ℂ ≃ₐ[K] ℂ}
    (h : SameLine (τ a) a) (n : ℕ) :
    SameLine ((τ ^ n) a) a := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact refl _
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply]
    exact (ih.map τ).trans h

theorem pow_apply_of_dvd {K : Type*} [Field K] [Algebra K ℂ] {τ : ℂ ≃ₐ[K] ℂ}
    {n m : ℕ} (h : SameLine ((τ ^ n) a) a) (hn : n ∣ m) :
    SameLine ((τ ^ m) a) a := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_mul]
  exact h.pow_apply _

theorem pow_apply_of_representatives {K : Type*} [Field K] [Algebra K ℂ]
    (τ : ℂ ≃ₐ[K] ℂ) {e : ℕ} (z : Fin e → ℂ)
    (h : ∀ i : ℕ, ∃ j, SameLine ((τ ^ i) a) (z j)) :
    SameLine ((τ ^ e.factorial) a) a := by
  have h' : ∀ i : Fin (e+1), ∃ j, SameLine ((τ ^ i.val) a) (z j) := fun i => h _
  choose f hf using h'
  obtain ⟨i, j, hij, he⟩ : ∃ i j : Fin (e+1), i.val < j.val ∧ f i = f j := by
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨i, j, hlt, he⟩
    · exact ⟨j, i, hlt, he.symm⟩
  have hi := hf i
  rw [he] at hi
  have hji := (hf j).trans hi.symm
  have hpow : τ ^ j.val = τ ^ i.val * τ ^ (j.val - i.val) := by
    rw [← pow_add, Nat.add_sub_of_le hij.le]
  rw [hpow, AlgEquiv.mul_apply] at hji
  have hd := hji.map (τ ^ i.val).symm
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hd
  exact hd.pow_apply_of_dvd (Nat.dvd_factorial (by omega) (by omega))

end SameLine

variable {K : Type*} [Field K] [Algebra K ℂ] {y : ℂ}

theorem finite_orbit (hy : IsAlgebraic K y) :
    (Set.range fun τ : ℂ ≃ₐ[K] ℂ => τ y).Finite := by
  obtain ⟨p, hp, hp'⟩ := hy
  apply (p.rootSet_finite ℂ).subset
  rintro _ ⟨τ, rfl⟩
  rw [Polynomial.mem_rootSet, Polynomial.aeval_algHom_apply, hp', map_zero]
  exact ⟨hp, rfl⟩

theorem enum_orbit (hy : IsAlgebraic K y) :
    ∃ (e : ℕ), 0 < e ∧ ∃ z : Fin e → ℂ, Function.Injective z ∧
        Set.range z = Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y) := by
  let s := Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y)
  let : Fintype s := (finite_orbit hy).fintype
  have : Nonempty s := ⟨⟨y, 1, rfl⟩⟩
  let r := (Fintype.equivFin s).symm
  exact ⟨_, Fintype.card_pos, Subtype.val ∘ r, Subtype.val_injective.comp r.injective,
    show Set.range (Subtype.val ∘ r) = s by
      rw [Set.range_comp, r.surjective.range_eq, Set.image_univ, Subtype.range_val]⟩

theorem SameLine.transfer {a : ℂ} {n : ℕ} (h : SameLine a (y ^ n)) (hn : 0 < n)
    (τ : ℂ ≃ₐ[K] ℂ) (hτ : SameLine (τ a) a) : SameLine (τ y) y := by
  apply of_pow hn
  rw [← map_pow]
  exact (h.symm.map τ).trans (hτ.trans h)

theorem exists_normalized (hy : IsAlgebraic K y) :
    ∃ a : ℂ, IsAlgebraic K a ∧ (∃ n : ℕ, 0 < n ∧ SameLine a (y ^ n)) ∧
      ∀ τ σ : ℂ ≃ₐ[K] ℂ, SameLine (τ a) (σ a) → τ a = σ a := by
  let r := Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y)
  let H : {t ∈ r | SameLine t y}.Finite :=
    (finite_orbit hy).subset (fun _ ht => ht.1)
  let s := H.toFinset
  let a := ∏ t ∈ s, t
  have mem (t : ℂ) : t ∈ s ↔ t ∈ r ∧ SameLine t y := H.mem_toFinset
  have pos : 0 < s.card := Finset.card_pos.mpr
    ⟨y, (mem y).mpr ⟨⟨1, rfl⟩, .refl _⟩⟩
  have line : SameLine a (y ^ s.card) := by
    rw [← Finset.prod_const]
    exact .prod fun t ht => ((mem t).mp ht).2
  refine ⟨a, ?_, ⟨_, pos, line⟩, ?_⟩
  · rw [← mem_algebraicClosure_iff]
    apply prod_mem
    intro t ht
    obtain ⟨τ, rfl⟩ := ((mem t).mp ht).1
    exact mem_algebraicClosure_iff.mpr (hy.algHom τ.toAlgHom)
  · have perm (ρ : ℂ ≃ₐ[K] ℂ) (h : SameLine (ρ y) y) (t : ℂ) (ht : t ∈ s) :
        ρ t ∈ s := by
      obtain ⟨⟨σ, rfl⟩, ht'⟩ := (mem t).mp ht
      exact (mem _).mpr ⟨⟨ρ * σ, rfl⟩, (ht'.map ρ).trans h⟩
    intro τ σ h

    let ρ := σ.symm * τ
    have hρ : SameLine (ρ y) y := line.transfer pos ρ <| by
      have h' := h.map σ.symm
      rw [AlgEquiv.symm_apply_apply] at h'
      exact h'
    have hρ' := hρ.symm.map ρ.symm
    rw [AlgEquiv.symm_apply_apply] at hρ'
    apply σ.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    change ρ a = a
    unfold a
    rw [map_prod]
    exact Finset.prod_bij' (fun t _ => ρ t) (fun t _ => ρ.symm t)
      (perm ρ hρ) (perm ρ.symm hρ')
      (fun _ _ => ρ.symm_apply_apply _) (fun _ _ => ρ.apply_symm_apply _) (fun _ _ => rfl)

structure Seed (G : Subgroup (GL ι ℂ)) (x : Coord ι ν → ℂ) (y : ℂ) where
  D : Derivation ℚ ℂ ℂ
  L : Matrix (Coord ι ν) (Coord ι ν) ℤ
  D_x : D ∘ x = (L.map (Int.castRingHom ℂ)).mulVec x
  equivariance {R : Type} [CommRing R] (x' : Coord ι ν → R) (g : Matrix ι ι R) :
    (L.map (Int.castRingHom R)).mulVec (translate x' g) =
    translate ((L.map (Int.castRingHom R)).mulVec x') g
  w : ℂ
  w_eq : w = D y / y
  e : ℕ
  pos : 0 < e
  Y : Fin e → ℂ
  W : Fin e → ℂ
  injY : Function.Injective Y
  injW : Function.Injective W
  orbit : Set.range (fun i => (Y i, W i)) =
    Set.range (fun τ : ℂ ≃ₐ[argField x] ℂ => (τ y, τ w))
  moving : ∃ g ∈ G, ∃ σ : ℂ ≃ₐ[qbar] ℂ,
    σ ∘ x = translate x g.val ∧ σ w ∉ Set.range W

end

variable {G : Subgroup (GL ι ℂ)} {y : ℂ}

private theorem exists_good_log (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ a ∈ s, a ≠ 0) :
    ∃ D ∈ good x, ∀ a ∈ s, ∀ b ∈ s, D a / a = D b / b → SameLine a b := by
  let rs := Set.image2 (· / ·) s s \ (qbar : Set ℂ)
  have hrs : rs.Finite := (hs.image2 _ hs).sdiff
  obtain ⟨D, hD, hd⟩ := exists_good_fin hx hx' hrs fun _ ht => ht.2
  refine ⟨D, hD, fun a ha b hb h => ?_⟩
  have hz : D (a / b) = 0 := by
    have hcross := (div_eq_div_iff (hs' a ha) (hs' b hb)).mp h
    rw [D.leibniz_div, smul_eq_mul b, mul_comm b, hcross,
      smul_eq_mul a, mul_comm a, sub_self, smul_zero]
  apply SameLine.of_div_mem (hs' a ha) (hs' b hb)
  exact not_not.mp fun hno => hd _ ⟨⟨a, ha, b, hb, rfl⟩, hno⟩ hz

omit [Fintype ν] in
private theorem good_intertwine_orbit {D : Derivation ℚ ℂ ℂ} (hD : D ∈ good x)
    (hy : IsAlgebraic (argField x) y) (τ : ℂ ≃ₐ[argField x] ℂ) :
    τ (D y / y) = D (τ y) / τ y := by
  rw [map_div₀]
  congr 1
  refine good_intertwine hD (τ := τ.restrictScalars ℚ) (g := 1) ?_ ?_ hy
  · intro i j; rw [Matrix.one_apply]; split <;> simp
  · rw [translate_one]
    funext k
    exact τ.commutes ⟨x k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩

private theorem seed_of_line_motion (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (hy : IsAlgebraic (argField x) y) (hy0 : y ≠ 0)
    (hsep : ∀ τ σ : ℂ ≃ₐ[argField x] ℂ, SameLine (τ y) (σ y) → τ y = σ y)
    (g : GL ι ℂ) (hg : g ∈ G) (hg' : ∀ i j, g i j ∈ qbar)
    (σ : ℂ ≃ₐ[qbar] ℂ) (hσ : σ ∘ x = translate x g.val)
    (hmove : ∀ τ : ℂ ≃ₐ[argField x] ℂ, ¬ SameLine (σ y) (τ y)) :
    Nonempty (Seed G x y) := by
  classical
  let s := insert (σ y) (Set.range fun τ : ℂ ≃ₐ[argField x] ℂ => τ y)
  have hs0 : ∀ a ∈ s, a ≠ 0 := by
    rintro _ (rfl | ⟨τ, rfl⟩) <;> exact (map_ne_zero _).mpr hy0
  obtain ⟨D, hD, hd⟩ := exists_good_log hx hx' ((finite_orbit hy).insert _) hs0
  obtain ⟨e, he, Y, hY, horbit⟩ := enum_orbit hy
  have witness (i) : ∃ τ : ℂ ≃ₐ[argField x] ℂ, τ y = Y i :=
    horbit.subset (Set.mem_range_self i)
  obtain ⟨a, ha⟩ := hD
  have hD : D ∈ good x := ⟨a, ha⟩
  refine ⟨{
    D := D, L := actMatrix a,
    D_x := by rw [actMatrix_mul]; exact funext ha,
    equivariance := by
      intro R _ x' g'
      rw [actMatrix_mul, actMatrix_mul, act_equivariance],
    w := D y / y, w_eq := rfl, e := e, pos := he, Y := Y, W := fun i => D (Y i) / Y i,
    injY := hY, injW := ?_, orbit := ?_, moving := ⟨g, hg, σ, hσ, ?_⟩ }⟩
  · intro i j h
    apply hY
    obtain ⟨τ, ht⟩ := witness i
    obtain ⟨ρ, hr⟩ := witness j
    change D (Y i) / Y i = D (Y j) / Y j at h
    rw [← ht, ← hr] at h ⊢
    exact hsep τ ρ <| hd _ (.inr ⟨τ, rfl⟩) _ (.inr ⟨ρ, rfl⟩) h
  · apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      obtain ⟨τ, ht⟩ := witness i
      exact ⟨τ, by dsimp only; rw [good_intertwine_orbit hD hy, ht]⟩
    · rintro _ ⟨τ, rfl⟩
      obtain ⟨i, hi⟩ := show τ y ∈ Set.range Y from horbit.symm ▸ Set.mem_range_self τ
      exact ⟨i, by dsimp only; rw [good_intertwine_orbit hD hy, hi]⟩
  · rintro ⟨i, hi⟩
    obtain ⟨τ, ht⟩ := witness i
    apply hmove τ
    apply hd _ (.inl rfl) _ (.inr ⟨τ, rfl⟩)
    have hint : σ (D y) = D (σ y) :=
      good_intertwine hD (τ := σ.restrictScalars ℚ) hg' hσ hy
    dsimp only at hi ⊢
    rw [ht, hi, map_div₀, hint]

omit [Fintype ν] in
theorem pow_translate
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ qbar)
    {σ : ℂ ≃ₐ[qbar] ℂ} (hσ : σ ∘ x = translate x g.val)
    (k : ℕ) :
    (σ ^ k) ∘ x = translate x (g ^ k).val ∧ ∀ i j, (g ^ k) i j ∈ qbar := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Units.val_one, translate_one]
    refine ⟨rfl, fun i j => ?_⟩
    change (1 : Matrix ι ι ℂ) i j ∈ qbar
    rw [Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Units.val_mul, translate_mul]
    constructor
    · change (σ ^ k) ∘ σ ∘ x = _
      have hm : g.val.map (σ ^ k) = g.val :=
        Matrix.ext fun i j => (σ ^ k).commutes ⟨_, hg i j⟩
      rw [hσ, map_translate, ih.1, hm]
    · intro i j
      exact sum_mem fun a _ => mul_mem (ih.2 i a) (hg a j)

section

theorem period_of_no_seed (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (hy : IsAlgebraic (argField x) y)
    (h : ∀ (m : ℕ), 0 < m → ∀ a : ℂ, a ≠ 0 → SameLine a (y ^ m) → Seed G x a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∀ σ : ℂ ≃ₐ[qbar] ℂ, σ ∘ x = translate x g.val → SameLine ((σ ^ n) y) y := by
  by_cases hy0 : y = 0
  · subst y
    refine ⟨1, by decide, fun _ _ _ _ _ => ?_⟩
    rw [map_zero]
    exact .refl _
  obtain ⟨a, ha, ⟨m, hm, hm'⟩, hsep⟩ := exists_normalized hy
  have ha0 := hm'.ne (pow_ne_zero _ hy0)
  obtain ⟨e, _, Y, _, hY⟩ := enum_orbit ha
  refine ⟨e.factorial, Nat.factorial_pos _, fun g hg hg' σ hσ => ?_⟩
  apply hm'.transfer hm
  apply SameLine.pow_apply_of_representatives σ Y
  intro k
  obtain ⟨hσk, hgk⟩ := pow_translate hg' hσ k
  by_contra! hk
  have hs : Nonempty (Seed G x a) := by
    apply seed_of_line_motion hx hx' ha ha0 hsep (g ^ k) (G.pow_mem hg k) hgk (σ ^ k) hσk
    intro τ
    obtain ⟨i, hi⟩ := show τ a ∈ Set.range Y from hY.symm ▸ Set.mem_range_self τ
    rw [← hi]
    exact hk i
  exact h m hm a ha0 hm' hs.some

end

end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Fields.Automorphism
section
section
noncomputable section

open Function Set IntermediateField Cardinal

universe u v

namespace OAI.NumberTheory.Transcendence.Fields

variable {F : Type*} {E : Type u} {D : Type v} [Field F] [Field E] [Field D]
  [Algebra F E] [Algebra F D]
  {I : Type*} {a : I → E} {b : I → D}
  {K : IntermediateField F E}

theorem exists_adjoin_equiv (ha : AlgebraicIndependent F a)
    (hb : AlgebraicIndependent F b) :
    ∃ e : adjoin F (range a) ≃ₐ[F] adjoin F (range b),
      ∀ i, (e ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ : D) = b i := by
  refine ⟨ha.aevalEquivField.symm.trans hb.aevalEquivField, fun i => ?_⟩
  let p : MvPolynomial I F := MvPolynomial.X i
  have h : ha.aevalEquivField (algebraMap _ _ p) =
      ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ :=
    Subtype.ext (by rw [ha.aevalEquivField_algebraMap_apply_coe]; exact MvPolynomial.aeval_X ..)
  rw [← h, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    hb.aevalEquivField_algebraMap_apply_coe]
  exact MvPolynomial.aeval_X ..

theorem exists_algHom_tb [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : AlgebraicIndependent F b) :
    ∃ f : E →ₐ[F] D, ∀ i, f (a i) = b i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha.1 hb
  have := ha.isAlgebraic_field
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E)
    ((adjoin F (range b)).val.comp e.toAlgHom)
  refine ⟨f, fun i => ?_⟩
  have h := DFunLike.congr_fun hf ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩
  exact h.trans (he i)

theorem exists_equiv_tb [IsAlgClosed E] [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : IsTranscendenceBasis F b) :
    ∃ e : E ≃ₐ[F] D, ∀ i, e (a i) = b i := by
  obtain ⟨f, hf⟩ := exists_algHom_tb ha hb.1
  have : IsAlgClosed f.fieldRange := isAlgClosed_transfer f.equivFieldRange.toRingEquiv
  have hr : adjoin F (range b) ≤ f.fieldRange :=
    adjoin_le_iff.mpr (range_subset_iff.mpr fun i => ⟨_, hf i⟩)
  replace hr := acl_mono hr
  rw [(tb_iff.mp hb).2, acl_eq_self] at hr
  have hs : Surjective f := fun y => hr (show y ∈ (⊤ : IntermediateField F D) from trivial)
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective, hs⟩, hf⟩

theorem equiv_trdeg [IsAlgClosed E] [IsAlgClosed D]
    (h : Cardinal.lift.{v} (Algebra.trdeg F E) = Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E ≃ₐ[F] D) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp h
  obtain ⟨f, _⟩ := exists_equiv_tb hs ((isTranscendenceBasis_equiv e).mpr ht)
  exact ⟨f⟩

theorem algHom_trdeg [IsAlgClosed D]
    (h : Cardinal.lift.{v} (Algebra.trdeg F E) ≤ Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E →ₐ[F] D) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp h
  obtain ⟨f, _⟩ := exists_algHom_tb hs (ht.1.comp e e.injective)
  exact ⟨f⟩

private theorem cancel_small {x y z t : Cardinal.{u}} (h₁ : x + y = t) (h₂ : x + z = t)
    (h : x < ℵ₀ ∨ x < t) : y = z := by
  rcases lt_or_ge x ℵ₀ with hf | hi
  · rw [add_comm] at h₁ h₂
    exact (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₁.trans h₂.symm).le).antisymm
      (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₂.trans h₁.symm).le)
  have hx := h.resolve_left hi.not_gt
  have hi' := hi.trans hx.le
  have eq {w : Cardinal} (hw : x + w = t) : w = t :=
    (le_add_self.trans_eq hw).antisymm (not_lt.mp fun hw' =>
      (add_lt_of_lt hi' hx hw').ne hw)
  exact (eq h₁).trans (eq h₂).symm

variable [IsAlgClosed E]

theorem exists_extend_equiv {B : Type u} [Field B] [Algebra F B] [IsAlgClosed B]
    (f : K →ₐ[F] B)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E)
    (he : Algebra.trdeg F E = Algebra.trdeg F B) :
    ∃ σ : E ≃ₐ[F] B, ∀ x : K, σ x = f x := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower F K B := .of_algebraMap_eq (fun x => (f.commutes x).symm)
  have hd : Algebra.trdeg K E = Algebra.trdeg K B :=
    cancel_small (trdeg_add_eq F K) ((trdeg_add_eq F K).trans he.symm) h
  obtain ⟨e⟩ : Nonempty (E ≃ₐ[K] B) := equiv_trdeg (by simpa)
  exact ⟨e.restrictScalars F, fun x => e.commutes x⟩

theorem exists_extend (f : K →ₐ[F] E)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : K, σ x = f x :=
  exists_extend_equiv f h rfl

theorem exists_extend_adjoin {s : Set E} (h : s.Finite) (f : adjoin F s →ₐ[F] E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : adjoin F s, σ x = f x := by
  apply exists_extend f
  left
  rw [trdeg_adjoin_eq_cRk]
  exact (Matroid.cRk_le_cardinalMk _ _).trans_lt (mk_lt_aleph0_iff.mpr h.to_subtype)

theorem exists_auto_ai [Finite I] {a' : I → E}
    (ha : AlgebraicIndependent F a) (ha' : AlgebraicIndependent F a') :
    ∃ σ : E ≃ₐ[F] E, ∀ i, σ (a i) = a' i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha ha'
  obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_range a)
    ((adjoin F (range a')).val.comp e.toAlgHom)
  exact ⟨σ, fun i => (hσ ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩).trans (he i)⟩

theorem exists_auto_transcendental {x y : E} (hx : Transcendental F x)
    (hy : Transcendental F y) :
    ∃ σ : E ≃ₐ[F] E, σ x = y := by
  obtain ⟨σ, hσ⟩ := exists_auto_ai (algebraicIndependent_iff_transcendental.mpr hx)
    (algebraicIndependent_iff_transcendental.mpr hy)
  exact ⟨σ, hσ 0⟩

variable (F)

theorem fixed_iff [CharZero F] (x : E) :
    (∀ σ : E ≃ₐ[F] E, σ x = x) ↔ x ∈ (⊥ : IntermediateField F E) := by
  refine ⟨fun h => ?_, ?_⟩
  · have ha : IsAlgebraic F x := by
      by_contra hx
      have hy : Transcendental F (x + 1) :=
        fun h' => hx (by simpa using h'.sub isAlgebraic_one)
      obtain ⟨σ, hσ⟩ := exists_auto_transcendental hx hy
      have := hσ.symm.trans (h σ)
      simp at this
    have huniq (f : F⟮x⟯ →ₐ[F] E) : f = F⟮x⟯.val := by
      obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_singleton x) f
      apply adjoin_algHom_ext
      intro y hy
      obtain rfl : y = x := hy
      exact (hσ ⟨y, mem_adjoin_simple_self _ _⟩).symm.trans (h σ)
    have : Unique (F⟮x⟯ →ₐ[F] E) := ⟨⟨_⟩, huniq⟩
    have he : F⟮x⟯ = ⊥ := by
      rw [← IntermediateField.finrank_eq_one_iff, adjoin.finrank ha.isIntegral,
        ← card_algHom_adjoin_integral (K := E) F ha.isIntegral
          (minpoly.irreducible ha.isIntegral).separable (IsAlgClosed.splits _)]
      exact Nat.card_unique
    exact he ▸ mem_adjoin_simple_self F x
  · rintro ⟨y, rfl⟩ σ
    exact σ.commutes y

variable {F}

theorem fixed_iff_mem [CharZero E] (K : IntermediateField F E) (x : E) :
    (∀ σ : E ≃ₐ[K] E, σ x = x) ↔ x ∈ K := by
  rw [fixed_iff]
  exact ⟨fun ⟨y,hy⟩ => hy ▸ y.2, fun h => ⟨⟨x,h⟩,rfl⟩⟩

theorem exists_auto_eqOn (f : E →ₐ[F] E) {s : Set E} (h : s.Finite) :
    ∃ σ : E ≃ₐ[F] E, EqOn σ f s := by
  obtain ⟨σ, hσ⟩ := exists_extend_adjoin h (f.comp (adjoin F s).val)
  exact ⟨σ, fun _ hx => hσ ⟨_, subset_adjoin _ _ hx⟩⟩

theorem isAlgebraic_of_countable_orbit [Uncountable E] (x : E)
    (h : (range fun σ : E ≃ₐ[F] E => σ x).Countable) :
    IsAlgebraic F x := by
  by_contra hx
  let s := range fun σ : E ≃ₐ[F] E => σ x
  have hcover : Set.univ ⊆ s ∪ ((· - x) '' s) := by
    intro y _
    by_cases hy : IsAlgebraic F y
    · right
      exact ⟨y + x, exists_auto_transcendental hx
        (fun ha => hx (by simpa using ha.sub hy)), add_sub_cancel_right ..⟩
    · left
      exact exists_auto_transcendental hx hy
  exact not_countable_univ ((h.union (h.image _)).mono hcover)

end OAI.NumberTheory.Transcendence.Fields
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Groups.MatrixField
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable (K : Type*) [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
variable {n : Type*} [Fintype n] [DecidableEq n]

def matrixField (p : GL n Ω) : IntermediateField K Ω :=
  IntermediateField.adjoin K (Set.range (fun ij : n × n => p ij.1 ij.2))

variable {K} {p q : GL n Ω} {F : IntermediateField K Ω}

theorem matrixField_le_iff : matrixField K p ≤ F ↔ ∀ i j, p i j ∈ F := by
  simp [matrixField, IntermediateField.adjoin_le_iff, Set.range_subset_iff]

theorem matrixField_mem (K : Type*) [Field K] [Algebra K Ω] (p : GL n Ω) (i j : n) :
    p i j ∈ matrixField K p :=
  matrixField_le_iff.mp le_rfl i j

theorem matrixField_le_iff_mem_range : matrixField K p ≤ F ↔
    p ∈ (GeneralLinearGroup.map F.val.toRingHom).range := by
  rw [matrixField_le_iff]
  constructor
  · intro hp
    let u : Matrix n n F := of (fun i j => ⟨p i j, hp i j⟩)
    have iu : IsUnit u := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      suffices F.val.toRingHom u.det ≠ 0 from ne_zero_of_map this
      rw [RingHom.map_det]
      exact ((Matrix.isUnit_iff_isUnit_det p.val).mp p.isUnit).ne_zero
    exact ⟨iu.unit, Units.ext rfl⟩
  · rintro ⟨u, rfl⟩ i j
    exact (u i j).prop

theorem matrixField_mul_le (hp : matrixField K p ≤ F) (hq : matrixField K q ≤ F) :
    matrixField K (p*q) ≤ F := by
  rw [matrixField_le_iff_mem_range] at hp hq ⊢
  exact mul_mem hp hq

@[simp] theorem matrixField_inv :
    matrixField K p⁻¹ = matrixField K p := by
  apply eq_of_forall_ge_iff
  intro F
  rw [matrixField_le_iff_mem_range, matrixField_le_iff_mem_range]
  exact Subgroup.inv_mem_iff _

theorem matrixField_map {Ω' : Type*} [Field Ω'] [Algebra K Ω']
    (f : Ω →ₐ[K] Ω') (p : GL n Ω) :
    matrixField K (GeneralLinearGroup.map f.toRingHom p) = (matrixField K p).map f := by
  unfold matrixField
  rw [IntermediateField.adjoin_map, ← Set.range_comp]
  rfl

end OAI.NumberTheory.Transcendence.Groups
end
end
end
