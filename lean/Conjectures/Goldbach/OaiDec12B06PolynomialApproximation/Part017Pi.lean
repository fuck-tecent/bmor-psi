import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part011Finite
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part039TopPath
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part001Map

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.ModSh.Fallback
section

/-!
# Low-priority fallback instances for sheaf constructors

Typeclass synthesis may (for instance) fail to find the instance for
`CommRing (RingSh.stalk ?R p)` on `ModSh.stalk (RingSh.self R) p`, even
though the latter reduces to the former with the evident `?R = R`. This
can arise when `R` is an `implicit_reducible` definition and reduces to
a constructor during unification at instance transparency. The low-priority
fallbacks here re-register instances with syntactic variants of the
projection paths, so that unification gets a chance to learn the structure
parameters before reducing projections.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {S : Site}

namespace RingSh.ProjectionFallback

variable (R : RingSh S)

instance (priority := 10) (p : S.pt) : CommRing (R.self.stalk p) := R.instCommRing p
instance (priority := 10) : R.self.sheets.Additive := inferInstance
instance (priority := 10) : R.self.sheets.HasMul := inferInstance

instance (priority := 10) (p : S.pt) : CommRing (R.toAbSh.stalk p) := R.instCommRing p
instance (priority := 10) : R.toAbSh.sheets.Additive := inferInstance
instance (priority := 10) : R.toAbSh.sheets.HasMul := inferInstance

end RingSh.ProjectionFallback

namespace ModSh.ProjectionFallback

variable {R : RingSh S} (M : ModSh R)

instance (priority := 10) (p : S.pt) : AddCommGroup (M.toAbSh.stalk p) := M.instAddCommGroup p

instance (priority := 10) (p : S.pt) : Module (R p) (M.toAbSh.stalk p) := M.instModule p
instance (priority := 10) : M.toAbSh.sheets.Additive := inferInstance
instance (priority := 10) : R.sheets.HasSMul M.toAbSh.sheets := inferInstance

end ModSh.ProjectionFallback

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Geo.ModSh.Sub
section

/-!
# Subsheaves of modules

`M.Sub` is the type of subsheaves of a sheaf of modules. An element
is specified by submodules of the stalks with a proof that they are
open, i.e., membership of a section at a point implies membership
locally. This is the same as stability under the Godement comonad.

* `P.mod` subtype module
* Complete lattice of subsheaves, `core` right adjoint to taking stalks
* `map`, `comap`, `ker`, `range`
* `P.quotient`, `P.mkQ`, `P.liftQ`, `P.mapQ`
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site (G)

variable {S : Site} {R : RingSh S}
variable {M : ModSh R} {N : ModSh R}

namespace ModSh

theorem coact_smul (M : ModSh R) (p : S.pt) (a : R p) (x : M p) :
    M.sheets.coact p (a • x) = R.sheets.coact p a • M.sheets.coact p x :=
  (inferInstance : R.sheets.HasSMul M.sheets).smul.coact p a x

/-- A subsheaf of modules. -/

structure Sub (M : ModSh R) where
  stalk (p : S.pt) : Submodule (R p) (M p)
  isOpen : M.sheets.Open (fun p x => x ∈ stalk p)

namespace Sub

lemma ext {x y : M.Sub} (h : x.stalk = y.stalk) : x = y := by
  cases x; cases y; congr

lemma ext_iff {x y : M.Sub} : x = y ↔ x.stalk = y.stalk :=
  ⟨congrArg stalk, ext⟩

instance : CoeFun M.Sub (fun _ => ∀ p, Submodule (R p) (M p)) := ⟨stalk⟩

abbrev modAux (P : M.Sub) : ModSh R where
  stalk p := P p
  sheets := P.isOpen.sub
  good_zero := M.good_zero
  good_add := M.good_add
  good_neg := M.good_neg
  good_smul := M.good_smul

abbrev mod (P : M.Sub) : ModSh R :=
  { P.modAux with
    stalk := fun p => P p
    instAddCommGroup := fun _ => inferInstance
    instModule := fun _ => inferInstance }

theorem good_mod_iff (P : M.Sub) {U : S.Obj} (s : P.mod.Fam U) :
    P.mod.Good s ↔ M.Good (fun p x => s p x) := Iff.rfl

def subtype (P : M.Sub) : P.mod.Hom M where
  stalk p := (P p).subtype
  good := P.isOpen.map_val

@[simp] theorem subtype_stalk (P : M.Sub) (p : S.pt) :
    P.subtype p = (P p).subtype := rfl

instance : PartialOrder M.Sub := PartialOrder.lift stalk (fun _ _ => Sub.ext)

theorem le_def {P Q : M.Sub} : P ≤ Q ↔ ∀ p, P p ≤ Q p := Iff.rfl

/-- The maximal subsheaf with stalks contained in the given submodules. -/
def core (A : ∀ p, Submodule (R p) (M p)) : M.Sub where
  stalk p := {
    carrier := {x | G.Pred (fun q y => y ∈ A q) (M.sheets.coact p x)}
    zero_mem' := by
      simp only [Set.mem_ofPred_eq, Sheets.coact_zero]
      exact G.pred_global p (fun q => (A q).zero_mem)
    , add_mem' := by
      simp only [Set.mem_ofPred_eq, Sheets.coact_add]
      intro x y hx hy
      exact hx.map₂ hy (fun q _ _ => (A q).add_mem)
    smul_mem' := by
      simp only [Set.mem_ofPred_eq, coact_smul]
      intro a x hx
      exact (G.pred_true _).map₂ hx (fun q b _ _ => (A q).smul_mem b)
  }
  isOpen := by
    rw [Sheets.open_iff_coact]
    intro p x hx
    have h := G.Pred.dup hx
    rw [Sheets.dup_coact, G.pred_map_iff] at h
    exact h

theorem mem_core (A : ∀ p, Submodule (R p) (M p)) (p : S.pt) (x : M p) :
    x ∈ core A p ↔ G.Pred (fun q y => y ∈ A q) (M.sheets.coact p x) := Iff.rfl

theorem core_le (A : ∀ p, Submodule (R p) (M p)) : (core A).stalk ≤ A :=
  fun p x hx => by simpa using ((mem_core A p x).mp hx).extract

theorem gc_stalk_core : GaloisConnection (stalk (M := M)) core := fun P A =>
  ⟨fun h _ _ hx => (P.isOpen.coact hx).mono (fun q _ g => h q g),
    fun h => le_trans (show P.stalk ≤ _ from h) (core_le A)⟩

theorem open_of_le_core (A : ∀ p, Submodule (R p) (M p)) (h : A ≤ (core A).stalk) :
    M.sheets.Open (fun p x => x ∈ A p) :=
  (M.sheets.open_iff_coact _).mpr (fun p _ g => h p g)

def gciStalkCore : GaloisCoinsertion (stalk (M := M)) core where
  choice A h := ⟨A, open_of_le_core A h⟩
  gc := gc_stalk_core
  u_l_le _ := core_le _
  choice_eq A h := Sub.ext (le_antisymm h (core_le A))

instance : CompleteLattice M.Sub :=
  { gciStalkCore.liftCompleteLattice with
    top := ⟨⊤, M.sheets.open_true⟩
    le_top _ _ := le_top
    inf := fun P Q => ⟨P.stalk ⊓ Q.stalk, P.isOpen.and Q.isOpen⟩
    inf_le_left _ _ _ := inf_le_left
    inf_le_right _ _ _ := inf_le_right
    le_inf _ _ _ h g p := le_inf (h p) (g p) }

@[simp] theorem core_stalk (P : M.Sub) : core P.stalk = P := gciStalkCore.u_l_eq P

@[simp] theorem le_core_iff (P : M.Sub) (A : ∀ p, Submodule (R p) (M p)) :
    P ≤ core A ↔ P.stalk ≤ A := (gc_stalk_core P A).symm

@[simp] theorem top_stalk (p : S.pt) : (⊤ : M.Sub) p = ⊤ := rfl
@[simp] theorem bot_stalk (p : S.pt) : (⊥ : M.Sub) p = ⊥ := rfl

@[simp] theorem inf_stalk (P Q : M.Sub) (p : S.pt) : (P ⊓ Q) p = P p ⊓ Q p := rfl

@[simp] theorem sup_stalk (P Q : M.Sub) (p : S.pt) : (P ⊔ Q) p = P p ⊔ Q p := rfl

@[simp] theorem iSup_stalk {ι : Sort*} (F : ι → M.Sub) (p : S.pt) :
    (⨆ i, F i) p = ⨆ i, F i p := by
  rw [gc_stalk_core.l_iSup, iSup_apply]

@[simp] theorem iInf_stalk {ι : Type*} [Finite ι] (F : ι → M.Sub) (p : S.pt) :
    (⨅ i, F i) p = ⨅ i, F i p := by
  let Q : M.Sub := ⟨fun q => ⨅ i, F i q,
    (Sheets.open_forall (fun i => (F i).isOpen)).congr (by simp)⟩
  exact le_antisymm (le_iInf fun i => le_def.mp (iInf_le F i) p)
    (le_def.mp (show Q ≤ _ from le_iInf fun _ _ => iInf_le _ _) p)

/-- Span of an open set of generators. -/
def span (s : ∀ p, Set (M p)) (hs : M.sheets.Open (fun p x => x ∈ s p)) : M.Sub where
  stalk p := Submodule.span _ (s p)
  isOpen := by
    refine open_of_le_core _ (fun p => Submodule.span_le.mpr fun x hx => ?_)
    exact (hs.coact hx).mono (fun _ _ h => Submodule.subset_span h)

@[simp] theorem span_stalk (s : ∀ p, Set (M p)) (hs) (p : S.pt) :
    span s hs p = Submodule.span _ (s p) := rfl

theorem span_le (s : ∀ p, Set (M p)) (hs) (P : M.Sub) :
    span s hs ≤ P ↔ ∀ p, s p ⊆ P p := forall_congr' fun _ => Submodule.span_le

def map (f : M.Hom N) (P : M.Sub) : N.Sub where
  stalk p := (P p).map (f p)
  isOpen := P.isOpen.image f.good

def comap (f : M.Hom N) (Q : N.Sub) : M.Sub where
  stalk p := (Q p).comap (f p)
  isOpen := Q.isOpen.preimage f.good

@[simp] theorem map_stalk (f : M.Hom N) (P : M.Sub) (p : S.pt) :
    P.map f p = (P p).map (f p) := rfl

@[simp] theorem comap_stalk (f : M.Hom N) (Q : N.Sub) (p : S.pt) :
    Q.comap f p = (Q p).comap (f p) := rfl

theorem gc_map_comap (f : M.Hom N) : GaloisConnection (map f) (comap f) :=
  fun _ _ => forall_congr' fun _ => Submodule.map_le_iff_le_comap

def inclusion {P Q : M.Sub} (h : P ≤ Q) : P.mod.Hom Q.mod where
  stalk p := Submodule.inclusion (h p)
  good _ _ hs := hs

@[simp] theorem inclusion_stalk {P Q : M.Sub} (h : P ≤ Q) (p : S.pt) :
    inclusion h p = Submodule.inclusion (h p) := rfl

end Sub

namespace Hom

def ker (f : M.Hom N) : M.Sub := Sub.comap f ⊥

@[simp] theorem ker_stalk (f : M.Hom N) (p : S.pt) :
    f.ker p = LinearMap.ker (f p) := rfl

def range (f : M.Hom N) : N.Sub where
  stalk p := LinearMap.range (f p)
  isOpen := f.good.open_range

@[simp] theorem range_stalk (f : M.Hom N) (p : S.pt) :
    f.range p = LinearMap.range (f p) := rfl

theorem range_le_iff (f : M.Hom N) (Q : N.Sub) :
    f.range ≤ Q ↔ ∀ p x, f p x ∈ Q p :=
  ⟨fun h p x => h p ⟨x,rfl⟩, by rintro h p _ ⟨x,rfl⟩; exact h p x⟩

theorem ker_eq_bot (f : M.Hom N) : f.ker = ⊥ ↔ ∀ p, Function.Injective (f p) := by
  simp [Sub.ext_iff, funext_iff, LinearMap.ker_eq_bot]

theorem range_eq_top (f : M.Hom N) : f.range = ⊤ ↔ ∀ p, Function.Surjective (f p) := by
  simp [Sub.ext_iff, funext_iff, LinearMap.range_eq_top]

theorem range_le_ker_iff {L : ModSh R} (f : M.Hom N) (g : N.Hom L) :
    f.range ≤ g.ker ↔ g.comp f = 0 := by
  have ext_iff {a b : M.Hom L} : a = b ↔ a.stalk = b.stalk := ⟨fun h => congrArg _ h, Hom.ext⟩
  rw [Sub.le_def, ext_iff, funext_iff]
  exact forall_congr' fun _ => LinearMap.range_le_ker_iff

def codRestrict (f : M.Hom N) (Q : N.Sub) (h : ∀ p x, f p x ∈ Q p) :
    M.Hom Q.mod where
  stalk p := (f p).codRestrict _ (h p)
  good _ _ hs := f.good hs

@[simp] theorem codRestrict_stalk (f : M.Hom N) (Q : N.Sub) (h) (p : S.pt) :
    f.codRestrict Q h p = (f p).codRestrict _ (h p) := rfl

def restrict (f : M.Hom N) {P : M.Sub} {Q : N.Sub} (h : P ≤ Q.comap f) :
    P.mod.Hom Q.mod where
  stalk p := (f p).restrict (fun _ hx => h p hx)
  good _ _ hs := f.good hs

@[simp] theorem restrict_stalk (f : M.Hom N) {P : M.Sub} {Q : N.Sub}
    (h : P ≤ Q.comap f) (p : S.pt) :
    f.restrict h p = (f p).restrict (fun _ hx => h p hx) := rfl

end Hom

namespace Sub

@[simp] theorem range_subtype (P : M.Sub) : P.subtype.range = P := by apply Sub.ext; ext; simp

@[simp] theorem ker_subtype (P : M.Sub) : P.subtype.ker = ⊥ := by apply Sub.ext; ext; simp

theorem subtype_injective (P : M.Sub) (p : S.pt) : Function.Injective (P.subtype p) :=
  Subtype.val_injective

end Sub

end ModSh

/-! ## Quotients -/

namespace Sheets

theorem kernelPairOpen_of_open_ker
    {A : S.pt → Type*} {B : S.pt → Type*}
    [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)]
    {a : Sheets A} [a.Additive] (f : ∀ p, A p →+ B p)
    (hk : a.Open (fun p x => f p x = 0)) :
    a.KernelPairOpen (fun p => f p) := by
  intro U s t hs ht p x e
  obtain ⟨V, y, i, h, g⟩ := hk (hs.sub ht) x (by simp [e])
  exact ⟨V, y, i, h, fun q z => by simpa [sub_eq_zero] using g q z⟩

end Sheets

namespace ModSh.Sub

variable (P : M.Sub)

theorem kernelPairOpen_mkQ : M.sheets.KernelPairOpen (fun p => (P p).mkQ) :=
  Sheets.kernelPairOpen_of_open_ker (fun p => (P p).mkQ.toAddMonoidHom)
    (P.isOpen.congr fun _ _ => (Submodule.Quotient.mk_eq_zero _).symm)

def quotientSheets : Sheets (fun p => M p ⧸ P p) :=
  M.sheets.quotient _ P.kernelPairOpen_mkQ (fun p => (P p).mkQ_surjective)

theorem map_mkQ : M.sheets.Map P.quotientSheets (fun p => (P p).mkQ) :=
  Sheets.map_quotient _ _

theorem additive_quotientSheets : P.quotientSheets.Additive :=
  Sheets.Map.additive_of_surjective (fun p => (P p).mkQ.toAddMonoidHom) P.map_mkQ
    (fun p => (P p).mkQ_surjective)

theorem smul_quotientSheets :
    R.sheets.Map₂ P.quotientSheets P.quotientSheets (fun _ => (· • ·)) :=
  Sheets.Map₂.of_surjective (RingSh.Hom.id R).good (fun _ => Function.surjective_id)
    P.map_mkQ (fun p => (P p).mkQ_surjective)
    (fun _ _ _ ha hs => P.map_mkQ (M.good_smul ha hs))

abbrev quotientAux : ModSh R where
  stalk p := M p ⧸ P p
  sheets := P.quotientSheets
  good_zero := P.additive_quotientSheets.zero _
  good_add h g := P.additive_quotientSheets.add h g
  good_neg h := P.additive_quotientSheets.neg h
  good_smul h g := P.smul_quotientSheets h g

abbrev quotient : ModSh R :=
  { P.quotientAux with
    stalk := fun p => M p ⧸ P p
    instAddCommGroup := fun _ => inferInstance
    instModule := fun _ => inferInstance }

def mkQ : M.Hom P.quotient where
  stalk p := (P p).mkQ
  good := P.map_mkQ

@[simp] theorem mkQ_stalk (p : S.pt) : P.mkQ p = (P p).mkQ := rfl

theorem mkQ_surjective (p : S.pt) : Function.Surjective (P.mkQ p) :=
  (P p).mkQ_surjective

@[simp] theorem ker_mkQ : P.mkQ.ker = P := by apply Sub.ext; ext; simp

@[simp] theorem range_mkQ : P.mkQ.range = ⊤ := P.mkQ.range_eq_top.mpr P.mkQ_surjective

@[simp] theorem mkQ_comp_subtype : P.mkQ.comp P.subtype = 0 := by
  rw [← Hom.range_le_ker_iff, ker_mkQ, range_subtype]

def liftQ (f : M.Hom N) (h : P ≤ f.ker) : P.quotient.Hom N where
  stalk p := (P p).liftQ (f p) (h p)
  good := P.mkQ.good.of_surjective P.mkQ_surjective f.good

@[simp] theorem liftQ_stalk (f : M.Hom N) (h) (p : S.pt) :
    P.liftQ f h p = (P p).liftQ (f p) (h p) := rfl

@[simp] theorem liftQ_comp_mkQ (f : M.Hom N) (h) :
    (P.liftQ f h).comp P.mkQ = f := by apply ModSh.Hom.ext; funext p; apply LinearMap.ext; intro x; rfl

def mapQ (Q : N.Sub) (f : M.Hom N) (h : P ≤ Q.comap f) :
    P.quotient.Hom Q.quotient where
  stalk p := (P p).mapQ (Q p) (f p) (h p)
  good := P.mkQ.good.of_surjective P.mkQ_surjective (Q.mkQ.comp f).good

@[simp] theorem mapQ_stalk (Q : N.Sub) (f : M.Hom N) (h) (p : S.pt) :
    P.mapQ Q f h p = (P p).mapQ (Q p) (f p) (h p) := rfl

@[simp] theorem mapQ_comp_mkQ (Q : N.Sub) (f : M.Hom N) (h) :
    (P.mapQ Q f h).comp P.mkQ = Q.mkQ.comp f := by apply ModSh.Hom.ext; funext p; apply LinearMap.ext; intro x; rfl

end ModSh.Sub

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.ModSh.Pi
section

/-!
# Finite products of sheaf modules

We give `ModSh.pi` and `ModSh.prod` with stalks the pointwise products,
and associated linear maps, universal properties and extensionality.
Implementation: we make the constructors reducible for the stalks,
but `implicit_reducible` for the sheets, to ease typeclass inference.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Site} {R : RingSh X}
variable {ι : Type*} [Finite ι]

section Pi

abbrev piImpl (M : ι → ModSh R) : ModSh R where
  stalk p := ∀ i, M i p
  sheets := Sheets.pi fun i ↦ (M i).sheets
  good_zero i := (M i).good_zero
  good_neg hx i := (M i).good_neg (hx i)
  good_add hx hy i := (M i).good_add (hx i) (hy i)
  good_smul ha hx i := (M i).good_smul ha (hx i)

def pi (M : ι → ModSh R) : ModSh R :=
  { piImpl M with
    stalk := fun p ↦ ∀ i, M i p
    instAddCommGroup := fun p ↦ inferInstanceAs (AddCommGroup (∀ i, M i p))
    instModule := fun p ↦ inferInstanceAs (Module (R p) (∀ i, M i p)) }

variable (M : ι → ModSh R)
lemma sheets_pi : (pi M).sheets = Sheets.pi fun i ↦ (M i).sheets := rfl

lemma good_pi_iff {U : X.Obj} (s : (pi M).Fam U) :
    (pi M).Good s ↔ ∀ i, (M i).Good (fun p x ↦ s p x i) := Iff.rfl

def proj (i : ι) : (pi M).Hom (M i) where
  stalk _ := LinearMap.proj i
  good _ _ h := h i

@[simp] lemma proj_stalk (i : ι) (p : X.pt) :
    proj M i p = LinearMap.proj i := rfl

def single [DecidableEq ι] (i : ι) : (M i).Hom (pi M) where
  stalk p := LinearMap.single (R p) (fun j ↦ M j p) i
  good _ s h j := by
    change (M j).sheets.Good (fun p x => Pi.single (M := fun k => M k p) i (s p x) j)
    by_cases e : j = i
    · subst j; simpa using h
    · simp [e]; exact (M j).good_zero

@[simp] lemma single_stalk [DecidableEq ι] (i : ι) (p : X.pt) :
    single M i p = LinearMap.single (R p) (fun j ↦ M j p) i := rfl

variable {M} {N : ModSh R} {M' : ι → ModSh R}

def Hom.pi (f : ∀ i, N.Hom (M i)) : N.Hom (ModSh.pi M) where
  stalk p := LinearMap.pi (fun i ↦ f i p)
  good _ _ h i := (f i).good h

@[simp] lemma Hom.pi_stalk (f : ∀ i, N.Hom (M i)) (p : X.pt) :
    Hom.pi f p = LinearMap.pi (fun i ↦ f i p) := rfl

@[simp] lemma proj_pi (f : ∀ i, N.Hom (M i)) (i : ι) :
    (proj M i).comp (Hom.pi f) = f i := by apply ModSh.Hom.ext; funext p; apply LinearMap.ext; intro x; rfl

@[simp] lemma Hom.sum_stalk {P : ModSh R} {α : Type*} (s : Finset α) (f : α → N.Hom P) (p : X.pt) :
    (∑ a ∈ s, f a) p = ∑ a ∈ s, f a p :=
  map_sum (stalkAddHom p) f s

def Hom.lsum (f : ∀ i, (M i).Hom N) : (ModSh.pi M).Hom N :=
  letI := Fintype.ofFinite ι
  ∑ i, (f i).comp (proj M i)

lemma Hom.lsum_stalk [Fintype ι] (f : ∀ i, (M i).Hom N) (p : X.pt) :
    Hom.lsum f p = ∑ i, (f i p).comp (LinearMap.proj i) := by
  unfold Hom.lsum
  rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]
  simp; rfl

lemma Hom.lsum_apply [Fintype ι] (f : ∀ i, (M i).Hom N) (p : X.pt) (x : ModSh.pi M p) :
    Hom.lsum f p x = ∑ i, f i p (x i) := by
  rw [Hom.lsum_stalk]
  change (∑ i, (f i p).comp (LinearMap.proj i) : (∀ i, M i p) →ₗ[R p] N p) x = _
  exact LinearMap.sum_apply Finset.univ (fun i => (f i p).comp (LinearMap.proj (φ := fun i => M i p) i)) (show (∀ i, M i p) from x)

@[simp] lemma Hom.lsum_single [DecidableEq ι] (f : ∀ i, (M i).Hom N) (i : ι) :
    (Hom.lsum f).comp (single M i) = f i := by
  let := Fintype.ofFinite ι
  apply ModSh.Hom.ext; funext p; apply LinearMap.ext; intro x
  rw [comp_stalk, LinearMap.comp_apply, Hom.lsum_apply, Finset.sum_eq_single i]
  · change f i p (Pi.single (M := fun j => M j p) i x i) = _
    simp
  · intro b _ h
    change f b p (Pi.single (M := fun j => M j p) i x b) = _
    simp [h]
  · simp

lemma Hom.pi_ext [DecidableEq ι] {f g : (ModSh.pi M).Hom N}
    (h : ∀ i, f.comp (single M i) = g.comp (single M i)) :
    f = g := by
  refine Hom.ext (funext fun p ↦ LinearMap.pi_ext ?_)
  intro i x
  exact congrArg (fun u ↦ u.stalk p x) (h i)

lemma Hom.ext_pi {f g : N.Hom (ModSh.pi M)}
    (h : ∀ i, (proj M i).comp f = (proj M i).comp g) :
    f = g := by
  apply ModSh.Hom.ext; funext p; apply LinearMap.ext; intro x; funext i
  exact congrArg (fun u ↦ u.stalk p x) (h i)

def Hom.piMap (f : ∀ i, (M i).Hom (M' i)) : (ModSh.pi M).Hom (ModSh.pi M') where
  stalk p := LinearMap.piMap (fun i ↦ f i p)
  good _ _ h i := (f i).good (h i)

@[simp] lemma Hom.piMap_stalk (f : ∀ i, (M i).Hom (M' i)) (p : X.pt) :
    Hom.piMap f p = LinearMap.piMap (fun i ↦ f i p) := rfl

def Equiv.piCongrRight (f : ∀ i, (M i).Equiv (M' i)) : (pi M).Equiv (pi M') where
  stalk p := LinearEquiv.piCongrRight (fun i ↦ f i p)
  good _ _ h i := (f i).good (h i)

@[simp] lemma Equiv.piCongrRight_stalk (f : ∀ i, (M i).Equiv (M' i)) (p : X.pt) :
    Equiv.piCongrRight f p = LinearEquiv.piCongrRight (fun i ↦ f i p) := rfl

section

variable (M) {D : X.pt → Type*} (d : Sheets D)

def piOver : (pi M).Over d ≃ₗ[R.Over d] (∀ i, (M i).Over d) where
  __ := LinearMap.pi (fun i ↦ (proj M i).over d)
  invFun s := ⟨fun p x i ↦ s i p x, fun _ _ h i ↦ (s i).map h⟩
  left_inv _ := rfl
  right_inv _ := rfl

def piSections : (pi M).Sections ≃ₗ[R.Sections] (∀ i, (M i).Sections) :=
  piOver M _

def piSec (U : X.Obj) : (pi M).Sec U ≃ₗ[R.Sec U] (∀ i, (M i).Sec U) :=
  piOver M _

@[simp] lemma piOver_apply (s : (pi M).Over d) (i p x) : piOver M d s i p x = s p x i := rfl
@[simp] lemma piOver_symm_apply (s : ∀ i, (M i).Over d) (p x i) :
    (piOver M d).symm s p x i = s i p x := rfl

@[simp] lemma piSections_apply (s : (pi M).Sections) (i p x) :
    piSections M s i p x = s p x i := rfl
@[simp] lemma piSections_symm_apply (s : ∀ i, (M i).Sections) (p x i) :
    (piSections M).symm s p x i = s i p x := rfl

@[simp] lemma piSec_apply (U) (s : (pi M).Sec U) (i p x) :
    piSec M U s i p x = s p x i := rfl
@[simp] lemma piSec_symm_apply (U) (s : ∀ i, (M i).Sec U) (p x i) :
    (piSec M U).symm s p x i = s i p x := rfl

end

variable {Y : Site} {S : RingSh Y} {f : Geom X Y} {φ : RingSh.Map f S R}
  {B : ModSh S} {A : ι → ModSh S}

def Map.pi (g : ∀ i, Map φ B (M i)) : Map φ B (ModSh.pi M) where
  stalk p := {
    toFun x i := g i p x
    map_add' _ _ := funext fun i ↦ map_add (g i p) _ _
    map_smul' _ _ := funext fun i ↦ (g i p).map_smulₛₗ _ _ }
  good _ _ h i := (g i).good h

def Map.piMap (g : ∀ i, Map φ (A i) (M i)) : Map φ (ModSh.pi A) (ModSh.pi M) :=
  Map.pi fun i ↦ (g i).precomp (proj A i)

@[simp] lemma Map.pi_apply (g : ∀ i, Map φ B (M i)) (p : X.pt) (x : B (f p)) (i : ι) :
    Map.pi g p x i = g i p x := rfl

@[simp] lemma Map.piMap_apply (g : ∀ i, Map φ (A i) (M i)) (p : X.pt)
    (x : ModSh.pi A (f p)) (i : ι) :
    Map.piMap g p x i = g i p (x i) := rfl

end Pi

section Prod

variable (M : ModSh R) (N : ModSh R)

abbrev prodImpl : ModSh R where
  stalk p := M p × N p
  sheets := M.sheets.prod N.sheets
  good_zero := ⟨M.good_zero, N.good_zero⟩
  good_add hx hy := ⟨M.good_add hx.1 hy.1, N.good_add hx.2 hy.2⟩
  good_neg hx := ⟨M.good_neg hx.1, N.good_neg hx.2⟩
  good_smul ha hx := ⟨M.good_smul ha hx.1, N.good_smul ha hx.2⟩

def prod : ModSh R :=
  { prodImpl M N with
    stalk := fun p ↦ M p × N p
    instAddCommGroup := fun p ↦ inferInstanceAs (AddCommGroup (M p × N p))
    instModule := fun p ↦ inferInstanceAs (Module (R p) (M p × N p)) }

lemma sheets_prod : (M.prod N).sheets = M.sheets.prod N.sheets := rfl

lemma good_prod_iff {U : X.Obj} (s : (M.prod N).Fam U) :
    (M.prod N).Good s ↔ M.Good (fun p x ↦ (s p x).1) ∧ N.Good (fun p x ↦ (s p x).2) := Iff.rfl

def fst : (M.prod N).Hom M where
  stalk _ := LinearMap.fst _ _ _
  good := M.sheets.map_fst _

def snd : (M.prod N).Hom N where
  stalk _ := LinearMap.snd _ _ _
  good := M.sheets.map_snd _

@[simp] lemma fst_stalk (p : X.pt) : M.fst N p = LinearMap.fst _ _ _ := rfl
@[simp] lemma snd_stalk (p : X.pt) : M.snd N p = LinearMap.snd _ _ _ := rfl

def inl : M.Hom (M.prod N) where
  stalk _ := LinearMap.inl _ _ _
  good _ _ h := ⟨h, N.good_zero⟩

def inr : N.Hom (M.prod N) where
  stalk _ := LinearMap.inr _ _ _
  good _ _ h := ⟨M.good_zero, h⟩

@[simp] lemma inl_stalk (p : X.pt) : M.inl N p = LinearMap.inl _ _ _ := rfl
@[simp] lemma inr_stalk (p : X.pt) : M.inr N p = LinearMap.inr _ _ _ := rfl

variable {M N} {P : ModSh R} {Q : ModSh R}

def Hom.prod (f : P.Hom M) (g : P.Hom N) : P.Hom (M.prod N) where
  stalk p := (f p).prod (g p)
  good _ _ h := ⟨f.good h, g.good h⟩

def Hom.coprod (f : M.Hom P) (g : N.Hom P) : (M.prod N).Hom P where
  stalk p := (f p).coprod (g p)
  good _ _ h := P.good_add (f.good h.1) (g.good h.2)

def Hom.prodMap (f : M.Hom P) (g : N.Hom Q) : (M.prod N).Hom (P.prod Q) where
  stalk p := (f p).prodMap (g p)
  good _ _ h := ⟨f.good h.1, g.good h.2⟩

def Equiv.prodCongr (f : M.Equiv P) (g : N.Equiv Q) : (M.prod N).Equiv (P.prod Q) where
  stalk p := (f p).prodCongr (g p)
  good _ _ h := ⟨f.good h.1, g.good h.2⟩

@[simp] lemma Hom.prod_stalk (f : P.Hom M) (g : P.Hom N) (p : X.pt) :
    f.prod g p = (f p).prod (g p) := rfl

@[simp] lemma Hom.coprod_stalk (f : M.Hom P) (g : N.Hom P) (p : X.pt) :
    f.coprod g p = (f p).coprod (g p) := rfl

@[simp] lemma Hom.prodMap_stalk (f : M.Hom P) (g : N.Hom Q) (p : X.pt) :
    f.prodMap g p = (f p).prodMap (g p) := rfl

@[simp] lemma Equiv.prodCongr_stalk (f : M.Equiv P) (g : N.Equiv Q) (p : X.pt) :
    f.prodCongr g p = (f p).prodCongr (g p) := rfl

@[simp] lemma fst_prod (f : P.Hom M) (g : P.Hom N) : (M.fst N).comp (f.prod g) = f := by
  apply ModSh.Hom.ext; funext p; apply LinearMap.ext; intro x; rfl
@[simp] lemma snd_prod (f : P.Hom M) (g : P.Hom N) : (M.snd N).comp (f.prod g) = g := by
  apply ModSh.Hom.ext; funext p; apply LinearMap.ext; intro x; rfl
@[simp] lemma Hom.coprod_inl (f : M.Hom P) (g : N.Hom P) :
    (f.coprod g).comp (M.inl N) = f := by apply ModSh.Hom.ext; funext p; apply LinearMap.ext; intro x; exact DFunLike.congr_fun (LinearMap.coprod_inl (f p) (g p)) x
@[simp] lemma Hom.coprod_inr (f : M.Hom P) (g : N.Hom P) :
    (f.coprod g).comp (M.inr N) = g := by apply ModSh.Hom.ext; funext p; apply LinearMap.ext; intro x; exact DFunLike.congr_fun (LinearMap.coprod_inr (f p) (g p)) x

lemma Hom.prod_ext {f g : (M.prod N).Hom P}
    (h₁ : f.comp (M.inl N) = g.comp (M.inl N))
    (h₂ : f.comp (M.inr N) = g.comp (M.inr N)) :
    f = g :=
  Hom.ext (funext fun p ↦ LinearMap.prod_ext
    (congrArg (fun u ↦ u.stalk p) h₁)
    (congrArg (fun u ↦ u.stalk p) h₂))

lemma Hom.ext_prod {f g : P.Hom (M.prod N)}
    (h₁ : (M.fst N).comp f = (M.fst N).comp g)
    (h₂ : (M.snd N).comp f = (M.snd N).comp g) :
    f = g := by
  apply ModSh.Hom.ext; funext p; apply LinearMap.ext; intro x; apply Prod.ext
  · exact congrArg (fun u ↦ u.stalk p x) h₁
  · exact congrArg (fun u ↦ u.stalk p x) h₂

section

variable (M N) {D : X.pt → Type*} (d : Sheets D)

def prodOver : (M.prod N).Over d ≃ₗ[R.Over d] M.Over d × N.Over d where
  __ := ((M.fst N).over d).prod ((M.snd N).over d)
  invFun s := ⟨fun p x ↦ (s.1 p x, s.2 p x), fun _ _ h ↦ ⟨s.1.map h, s.2.map h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def prodSections : (M.prod N).Sections ≃ₗ[R.Sections] M.Sections × N.Sections :=
  prodOver M N _

def prodSec (U : X.Obj) : (M.prod N).Sec U ≃ₗ[R.Sec U] M.Sec U × N.Sec U :=
  prodOver M N _

@[simp] lemma prodOver_fst (s : (M.prod N).Over d) (p x) :
    (M.prodOver N d s).1 p x = (s p x).1 := rfl
@[simp] lemma prodOver_snd (s : (M.prod N).Over d) (p x) :
    (M.prodOver N d s).2 p x = (s p x).2 := rfl
@[simp] lemma prodOver_symm_apply (s : M.Over d × N.Over d) (p x) :
    (M.prodOver N d).symm s p x = (s.1 p x, s.2 p x) := rfl

@[simp] lemma prodSections_fst (s : (M.prod N).Sections) (p x) :
    (M.prodSections N s).1 p x = (s p x).1 := rfl
@[simp] lemma prodSections_snd (s : (M.prod N).Sections) (p x) :
    (M.prodSections N s).2 p x = (s p x).2 := rfl
@[simp] lemma prodSections_symm_apply (s : M.Sections × N.Sections) (p x) :
    (M.prodSections N).symm s p x = (s.1 p x, s.2 p x) := rfl

@[simp] lemma prodSec_fst (U) (s : (M.prod N).Sec U) (p x) :
    (M.prodSec N U s).1 p x = (s p x).1 := rfl
@[simp] lemma prodSec_snd (U) (s : (M.prod N).Sec U) (p x) :
    (M.prodSec N U s).2 p x = (s p x).2 := rfl
@[simp] lemma prodSec_symm_apply (U) (s : M.Sec U × N.Sec U) (p x) :
    (M.prodSec N U).symm s p x = (s.1 p x, s.2 p x) := rfl

end

variable {Y : Site} {S : RingSh Y} {f : Geom X Y} {φ : RingSh.Map f S R}
  {A : ModSh S} {B : ModSh S}

def Map.prod (g : Map φ A M) (h : Map φ A N) : Map φ A (M.prod N) where
  stalk p := {
    toFun x := (g p x, h p x)
    map_add' _ _ := Prod.ext (map_add (g p) _ _) (map_add (h p) _ _)
    map_smul' _ _ := Prod.ext ((g p).map_smulₛₗ _ _) ((h p).map_smulₛₗ _ _) }
  good _ _ hx := ⟨g.good hx, h.good hx⟩

def Map.prodMap (g : Map φ A M) (h : Map φ B N) : Map φ (A.prod B) (M.prod N) :=
  (g.precomp (A.fst B)).prod (h.precomp (A.snd B))

@[simp] lemma Map.prod_apply (g : Map φ A M) (h : Map φ A N) (p : X.pt) (x : A (f p)) :
    g.prod h p x = (g p x, h p x) := rfl

@[simp] lemma Map.prodMap_apply (g : Map φ A M) (h : Map φ B N) (p : X.pt)
    (x : A.prod B (f p)) :
    g.prodMap h p x = (g p x.1, h p x.2) := rfl

end Prod

end OAI.NumberTheory.Transcendence.ModSh

end
end
end
