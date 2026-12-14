import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Module.Rat
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part008Pairing
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part020Fiber
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part044SpanMap

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Cx.Sum
section

/-!
# Direct sum of complexes

Use `sum.ι X a`, `sum.π X a` for both chains and cohomology.
`sum.ext` detects equality via all projections, and `sum.induction`
reduces a computation to inclusions from summands. Likewise `sum.H_ext`,
`sum.H_induction`. `sum.HEquiv` identifies the cohomology with
the direct sum (DFinsupp) of cohomologies.

`sum.desc`, `sum.map` for cochain maps. `sum.homotopy` for homotopies.
`sumF` is the pointwise construction.
-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {I : Type*} {X : I → Cx} {Y : I → Cx} {Z : I → Cx} {T : Cx} {a b : I} {i j : ℤ}
  {R : Type*} [Ring R]

def sum (X : I → Cx) : Cx where
  E i := .of (Π₀ a, (X a).E i)
  d h := DFinsupp.mapRange.addMonoidHom (fun a => (X a).d h)
  d_d _ _ _ := DFinsupp.ext fun _ => d_d ..

namespace sum

open scoped Classical

def π (X : I → Cx) (a : I) : (OAI.NumberTheory.Transcendence.Cx.Hom (sum X) (X a)) where
  f _ := DFinsupp.evalAddMonoidHom a
  comm _ _ := rfl

lemma ext {x y : (sum X).E i}
    (h : ∀ a, (π X a).f i x = (π X a).f i y) : x = y :=
  DFinsupp.ext h

-- Prefer `π` after operations when needed. For d this is the reverse of
-- the default simp direction.
lemma π_d (h : i+1=j) (x : (sum X).E i) :
    (π X a).f j ((sum X).d h x) = (X a).d h ((π X a).f i x) := rfl

def ι (X : I → Cx) (a : I) : (OAI.NumberTheory.Transcendence.Cx.Hom (X a) (sum X)) where
  f i := DFinsupp.singleAddHom (fun b => (X b).E i) a
  comm {i j} h x := by
    change (DFinsupp.mapRange.addMonoidHom (fun b => (X b).d h) (DFinsupp.single a x)) =
      DFinsupp.single a ((X a).d h x)
    simp

@[simp] lemma π_ι_f (x : (X a).E i) : (π X a).f i ((ι X a).f i x) = x :=
  DFinsupp.single_eq_same (β := fun a => (X a).E i) (i := a) (b := x)

@[simp] lemma π_ι_f_ne (h : a ≠ b) (x : (X b).E i) : (π X a).f i ((ι X b).f i x) = 0 :=
  DFinsupp.single_eq_of_ne (β := fun a => (X a).E i) (b := x) h

@[simp] lemma π_ι : (π X a).comp (ι X a) = Hom.id _ := by apply Cx.Hom.ext; intro i x; simp
@[simp] lemma π_ι_ne (h : a ≠ b) : (π X a).comp (ι X b) = 0 := by apply Cx.Hom.ext; intro i x; simp [h]

@[simp] lemma π_ι_H (x : (X a).H i) : (π X a).H i ((ι X a).H i x) = x := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, π_ι, Hom.id_H]; rfl

@[simp] lemma π_ι_H_ne (h : a ≠ b) (x : (X b).H i) : (π X a).H i ((ι X b).H i x) = 0 := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, π_ι_ne h, Hom.zero_H]; rfl

lemma induction {p : (sum X).E i → Prop} (x : (sum X).E i)
    (zero : p 0) (incl : ∀ a y, p ((ι X a).f i y))
    (add : ∀ x y, p x → p y → p (x + y)) : p x :=
  DFinsupp.induction (p := p) x zero (fun a y _ _ _ => add _ _ (incl a y))

instance [∀ a, Subsingleton ((X a).E i)] : Subsingleton ((sum X).E i) :=
  ⟨fun _ _ => ext fun _ => Subsingleton.elim ..⟩

lemma finite (x : (sum X).E i) : ∃ s : Finset I, ∀ a, a ∉ s → (π X a).f i x = 0 :=
  ⟨DFinsupp.support x, fun _ h => DFinsupp.notMem_support_iff.mp h⟩

lemma sum_ι_π (s : Finset I) (x : (sum X).E i) (hx : ∀ a, a ∉ s → (π X a).f i x = 0) :
    ∑ a ∈ s, (ι X a).f i ((π X a).f i x) = x := by
  apply ext; intro a
  rw [map_sum, Finset.sum_eq_single a]
  · simp
  · exact fun _ _ h => π_ι_f_ne h.symm _
  · intro h; simp [hx _ h]

lemma isGE {m : ℤ} (h : ∀ a, (X a).IsGE m) : (sum X).IsGE m := by
  intro i hi
  have := fun a => h a i hi
  infer_instance

lemma isLE {m : ℤ} (h : ∀ a, (X a).IsLE m) : (sum X).IsLE m := by
  intro i hi
  have := fun a => h a i hi
  infer_instance

section
variable [∀ a, (X a).Scalar R]

instance : (sum X).Scalar R where
  inst i := inferInstanceAs (Module R (Π₀ a, (X a).E i))
  d_smul _ _ _ := ext fun _ => d_smul ..

@[simp] lemma linear_π : (π X a).Linear R := fun _ _ _ => rfl

@[simp] lemma π_smul (r : R) (x : (sum X).E i) :
    (π X a).f i (r • x) = r • (π X a).f i x := rfl

@[simp] lemma linear_ι : (ι X a).Linear R := by
  intro i r x
  apply ext; intro b
  obtain rfl | h := eq_or_ne b a
  · simp
  · simp [h]

end

/-! ## Cohomology -/

lemma cycle_iff (x : (sum X).E i) :
    (sum X).Cycle x ↔ ∀ a, (X a).Cycle ((π X a).f i x) := by
  refine ⟨fun h _ => h.map _, fun h => ext fun a => ?_⟩
  rw [π_d, (h a).d_zero, map_zero]

lemma bdry_iff (x : (sum X).E i) :
    (sum X).Bdry x ↔ ∀ a, (X a).Bdry ((π X a).f i x) := by
  refine ⟨fun h _ => h.map _, fun h => ?_⟩
  obtain ⟨s,hs⟩ := finite x
  rw [← sum_ι_π s x hs, ← mem_boundaries]
  exact AddSubgroup.sum_mem _ fun a _ => (h a).map _

lemma H_ext {x y : (sum X).H i} (h : ∀ a, (π X a).H i x = (π X a).H i y) : x = y := by
  obtain ⟨z, hz, he⟩ := cl_surj (x-y)
  rw [← sub_eq_zero, ← he, cl_eq_zero hz, bdry_iff]
  intro a
  rw [← cl_eq_zero (hz.map _), ← Hom.H_cl _ hz, he, map_sub, h, sub_self]

lemma H_finite (x : (sum X).H i) : ∃ s : Finset I, ∀ a, a ∉ s → (π X a).H i x = 0 := by
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  obtain ⟨s,hs⟩ := finite x
  exact ⟨s, by simp +contextual [hx,hs]⟩

lemma H_sum_ι_π (s : Finset I) (x : (sum X).H i) (hx : ∀ a, a ∉ s → (π X a).H i x = 0) :
    ∑ a ∈ s, (ι X a).H i ((π X a).H i x) = x := by
  apply H_ext; intro a
  rw [map_sum, Finset.sum_eq_single a]
  · simp
  · exact fun _ _ h => π_ι_H_ne h.symm _
  · intro h; simp [hx _ h]

lemma H_induction {p : (sum X).H i → Prop} (x : (sum X).H i)
    (zero : p 0) (incl : ∀ a y, p ((ι X a).H i y))
    (add : ∀ x y, p x → p y → p (x + y)) : p x := by
  obtain ⟨s,hs⟩ := H_finite x
  rw [← H_sum_ι_π s x hs]
  exact Finset.sum_induction _ _ add zero (fun _ _ => incl ..)

instance [∀ a, Subsingleton ((X a).H i)] : Subsingleton ((sum X).H i) :=
  ⟨fun _ _ => H_ext fun _ => Subsingleton.elim ..⟩

lemma acyclic (h : ∀ a, (X a).Acyclic) : (sum X).Acyclic := by
  intro i
  have := fun a => h a i
  infer_instance

def HForward (X : I → Cx) (i : ℤ) : (sum X).H i →+ Π₀ a, (X a).H i where
  toFun x := {
    toFun a := (π X a).H i x
    support' := Trunc.mk ⟨(H_finite x).choose.val, fun a =>
      (em (a ∈ (H_finite x).choose)).imp id ((H_finite x).choose_spec a)⟩ }
  map_zero' := DFinsupp.ext fun a => map_zero ((π X a).H i)
  map_add' x y := DFinsupp.ext fun a => map_add ((π X a).H i) x y

/-- Cohomology commutes with direct sums. -/
def HEquiv (X : I → Cx) (i : ℤ) : (sum X).H i ≃+ Π₀ a, (X a).H i :=
  AddEquiv.ofBijective (HForward X i) (by
    refine ⟨fun _ _ h => H_ext (DFunLike.congr_fun h), ?_⟩
    intro y
    refine ⟨∑ a ∈ y.support, (ι X a).H i (y a), DFinsupp.ext fun a => ?_⟩
    change (π X a).H i _ = _
    rw [map_sum, Finset.sum_eq_single a]
    · simp
    · exact fun _ _ h => π_ι_H_ne h.symm _
    · intro h; simp [DFinsupp.notMem_support_iff.mp h])

@[simp] lemma HEquiv_apply (x : (sum X).H i) (a) : HEquiv X i x a = (π X a).H i x := rfl

@[simp] lemma π_HEquiv_symm (y : Π₀ a, (X a).H i) :
    (π X a).H i ((HEquiv X i).symm y) = y a :=
  DFunLike.congr_fun ((HEquiv X i).apply_symm_apply y) a

lemma HEquiv_ι [DecidableEq I] (x : (X a).H i) :
    HEquiv X i ((ι X a).H i x) = DFinsupp.single a x := by
  apply DFinsupp.ext
  intro b
  obtain rfl | h := eq_or_ne b a
  · simp
  · simp [h, h.symm]

@[simp] lemma HEquiv_smul [∀ a, (X a).Scalar R] (r : R) (x : (sum X).H i) :
    HEquiv X i (r • x) = r • HEquiv X i x :=
  DFinsupp.ext fun _ => linear_π.H_smul r x

section
variable {A : Type*} [AddCommGroup A]

def HDesc (f : ∀ a, (X a).H i →+ A) : (sum X).H i →+ A :=
  (DFinsupp.sumAddHom f).comp (HEquiv X i).toAddMonoidHom

@[simp] lemma HDesc_ι (f : ∀ a, (X a).H i →+ A) (x : (X a).H i) :
    HDesc f ((ι X a).H i x) = f a x := by
  simp [HDesc, HEquiv_ι]

/-- Extend additively on terms. -/
def extend (f : ∀ a, (X a).E i →+ A) : (sum X).E i →+ A :=
  DFinsupp.sumAddHom f

@[simp] lemma extend_ι (f : ∀ a, (X a).E i →+ A) (x : (X a).E i) :
    extend f ((ι X a).f i x) = f a x :=
  DFinsupp.sumAddHom_single f a x

end

/-! ## Maps -/

lemma hom_ext {f g : (OAI.NumberTheory.Transcendence.Cx.Hom (sum X) (T))} (h : ∀ a, f.comp (ι X a) = g.comp (ι X a)) :
    f = g := by
  apply Hom.ext
  intro i x
  induction x using induction with
  | zero => simp
  | incl a y => exact congrArg (fun p => p.f i y) (h a)
  | add _ _ h₁ h₂ => simp [h₁,h₂]

def desc (f : ∀ a, (OAI.NumberTheory.Transcendence.Cx.Hom (X a) (T))) : (OAI.NumberTheory.Transcendence.Cx.Hom (sum X) (T)) where
  f i := extend fun a => (f a).f i
  comm h x := by
    induction x using induction with
    | zero => simp
    | incl => simp
    | add _ _ h₁ h₂ => simp [h₁,h₂]

@[simp] lemma desc_ι_f (f : ∀ a, (OAI.NumberTheory.Transcendence.Cx.Hom (X a) (T))) (x : (X a).E i) :
    (desc f).f i ((ι X a).f i x) = (f a).f i x := extend_ι (fun b => (f b).f i) _

@[simp] lemma desc_ι (f : ∀ a, (OAI.NumberTheory.Transcendence.Cx.Hom (X a) (T))) (a : I) :
    (desc f).comp (ι X a) = f a := by apply Cx.Hom.ext; intro i x; simp

@[simp] lemma desc_ι_H (f : ∀ a, (OAI.NumberTheory.Transcendence.Cx.Hom (X a) (T))) (x : (X a).H i) :
    (desc f).H i ((ι X a).H i x) = (f a).H i x := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, desc_ι]

lemma semilinear_iff {S : Type*} [Ring S] [∀ a, (X a).Scalar R] [T.Scalar S]
    {σ : R →+* S} {f : (OAI.NumberTheory.Transcendence.Cx.Hom (sum X) (T))} :
    f.Semilinear σ ↔ ∀ a, (f.comp (ι X a)).Semilinear σ := by
  refine ⟨fun h _ => h.comp linear_ι.semi, ?_⟩
  intro h i r x
  induction x using induction with
  | zero => simp
  | incl a y =>
      rw [← linear_ι.map_smul]
      exact h a i r y
  | add _ _ h₁ h₂ => simp [smul_add,h₁,h₂]

lemma linear_iff [∀ a, (X a).Scalar R] [T.Scalar R] {f : (OAI.NumberTheory.Transcendence.Cx.Hom (sum X) (T))} :
    f.Linear R ↔ ∀ a, (f.comp (ι X a)).Linear R := semilinear_iff (σ := RingHom.id R)

def map (f : ∀ a, (OAI.NumberTheory.Transcendence.Cx.Hom (X a) (Y a))) : (OAI.NumberTheory.Transcendence.Cx.Hom (sum X) (sum Y)) where
  f i := DFinsupp.mapRange.addMonoidHom fun a => (f a).f i
  comm h x := ext fun a => (f a).comm h ((π X a).f _ x)

section
variable (f : ∀ a, (OAI.NumberTheory.Transcendence.Cx.Hom (X a) (Y a)))

@[simp] lemma π_map_f (x : (sum X).E i) :
    (π Y a).f i ((map f).f i x) = (f a).f i ((π X a).f i x) := rfl

@[simp] lemma π_map : (π Y a).comp (map f) = (f a).comp (π X a) := rfl

@[simp] lemma map_ι_f (x : (X a).E i) :
    (map f).f i ((ι X a).f i x) = (ι Y a).f i ((f a).f i x) := by
  apply ext; intro b
  obtain rfl | h := eq_or_ne b a
  · simp
  · simp [h]

@[simp] lemma map_ι : (map f).comp (ι X a) = (ι Y a).comp (f a) := by apply Cx.Hom.ext; intro i x; simp

@[simp] lemma π_map_H (x : (sum X).H i) :
    (π Y a).H i ((map f).H i x) = (f a).H i ((π X a).H i x) := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, π_map, Hom.comp_H]
  rfl

@[simp] lemma map_ι_H (x : (X a).H i) :
    (map f).H i ((ι X a).H i x) = (ι Y a).H i ((f a).H i x) := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, map_ι, Hom.comp_H]
  rfl

lemma map_linear [∀ a, (X a).Scalar R] [∀ a, (Y a).Scalar R]
    (h : ∀ a, (f a).Linear R) : (map f).Linear R :=
  fun _ r _ => ext fun a => (h a).map_smul r _

lemma qiso_map (h : ∀ a, (f a).Qiso) : (map f).Qiso := by
  intro i
  constructor
  · intro x y e
    apply H_ext; intro a
    apply (h a i).1
    simp only [← π_map_H, e]
  · intro y
    induction y using H_induction with
    | zero => exact ⟨0, map_zero _⟩
    | incl a y =>
        obtain ⟨x,rfl⟩ := (h a i).2 y
        exact ⟨_, map_ι_H f x⟩
    | add _ _ h₁ h₂ =>
        obtain ⟨x,rfl⟩ := h₁; obtain ⟨y,rfl⟩ := h₂
        exact ⟨_, map_add _ x y⟩

end

@[simp] lemma map_id : map (fun a => Hom.id (X a)) = Hom.id _ := by apply Cx.Hom.ext; intro i x; apply ext; intro a; simp

lemma map_comp (g : ∀ a, (OAI.NumberTheory.Transcendence.Cx.Hom (Y a) (Z a))) (f : ∀ a, (OAI.NumberTheory.Transcendence.Cx.Hom (X a) (Y a))) :
    map (fun a => (g a).comp (f a)) = (map g).comp (map f) := by apply Cx.Hom.ext; intro i x; apply ext; intro a; simp

/-- To give a homotopy it suffices to give one on each summand. -/
def homotopy {f g : (OAI.NumberTheory.Transcendence.Cx.Hom (sum X) (T))}
    (H : ∀ a, Homotopy (f.comp (ι X a)) (g.comp (ι X a))) :
    Homotopy f g where
  s i := extend fun a => (H a).s i
  s_d h x := by
    induction x using induction with
    | zero => simp
    | incl => simp [Homotopy.s_d]
    | add _ _ h₁ h₂ =>
        simp only [map_add, h₁,h₂, map_sub]
        rw [sub_add_sub_comm, sub_add_sub_comm]

@[simp] lemma homotopy_s_ι {f g : (OAI.NumberTheory.Transcendence.Cx.Hom (sum X) (T))}
    (H : ∀ a, Homotopy (f.comp (ι X a)) (g.comp (ι X a))) (x : (X a).E i) :
    (homotopy H).s i ((ι X a).f i x) = (H a).s i x :=
  extend_ι (fun a => (H a).s i) _

end sum

/-! ## Diagrams -/

variable {C : Type*} [Category* C] {c d : C}

abbrev sumF (P : I → C ⥤ Cx) : C ⥤ Cx where
  obj c := sum fun a => (P a).obj c
  map u := sum.map fun a => (P a).map u
  map_id _ := by apply Cx.Hom.ext; intro i x; apply sum.ext; intro a; simp
  map_comp _ _ := by apply Cx.Hom.ext; intro i x; apply sum.ext; intro a; simp

@[simp] lemma sumF_obj (P : I → C ⥤ Cx) :
    (sumF P).obj c = sum fun a => (P a).obj c := rfl

@[simp] lemma sumF_map (P : I → C ⥤ Cx) (u : c ⟶ d) :
    (sumF P).map u = sum.map fun a => (P a).map u := rfl

instance (P : I → C ⥤ Cx) [∀ a, ScalarF R (P a)] : ScalarF R (sumF P) where
  scalar c := inferInstanceAs ((sum fun a => (P a).obj c).Scalar R)
  linear u := sum.map_linear _ (fun _ => linear_map _ u)

namespace sumF

variable {J : Type u} {P Q : J → C ⥤ Cx.{max u v}} {A : C ⥤ Cx.{max u v}}

def ι (P : J → C ⥤ Cx.{max u v}) (j : J) : P j ⟶ sumF P where
  app c := sum.ι (fun a => (P a).obj c) j
  naturality _ _ u := (sum.map_ι (fun a => (P a).map u)).symm

def π (P : J → C ⥤ Cx.{max u v}) (j : J) : sumF P ⟶ P j where
  app _ := sum.π _ j
  naturality _ _ _ := rfl

@[simp] lemma ι_app (j : J) : (ι P j).app c = sum.ι (fun a => (P a).obj c) j := rfl

@[simp] lemma π_app (j : J) : (π P j).app c = sum.π _ j := rfl

lemma hom_ext {f g : sumF P ⟶ A} (h : ∀ j, ι P j ≫ f = ι P j ≫ g) : f = g :=
  NatTrans.ext (funext fun c => sum.hom_ext fun j => congrArg (·.app c) (h j))

def desc (f : ∀ j, P j ⟶ A) : sumF P ⟶ A where
  app c := sum.desc fun j => (f j).app c
  naturality _ _ u := by
    apply sum.hom_ext
    intro j
    simp only [comp_eq, sumF_map, Hom.comp_assoc, sum.map_ι, sum.desc_ι]
    rw [← Hom.comp_assoc, sum.desc_ι]
    exact (f j).naturality u

@[simp] lemma desc_app (f : ∀ j, P j ⟶ A) :
    (desc f).app c = sum.desc fun j => (f j).app c := rfl

lemma ι_desc (f : ∀ j, P j ⟶ A) (j : J) :
    ι P j ≫ desc f = f j :=
  NatTrans.ext (funext fun _ => sum.desc_ι _ _)

def map (f : ∀ j, P j ⟶ Q j) : sumF P ⟶ sumF Q where
  app c := sum.map fun j => (f j).app c
  naturality _ _ u := by
    simp only [comp_eq, sumF_map, ← sum.map_comp]
    congr 1
    funext j
    exact (f j).naturality u

@[simp] lemma map_app (f : ∀ j, P j ⟶ Q j) :
    (map f).app c = sum.map fun j => (f j).app c := rfl

lemma ι_map (f : ∀ j, P j ⟶ Q j) (j : J) :
    ι P j ≫ map f = f j ≫ ι Q j :=
  NatTrans.ext (funext fun _ => sum.map_ι _)

end sumF

open CategoryTheory.Limits

/-- Direct sum as a categorical coproduct. -/
def sum.isColimit {J : Type u} (X : J → Cx.{max u v}) :
    IsColimit (Cofan.mk (f := X) (sum X) (ι X)) :=
  Cofan.IsColimit.mk _ (fun t => desc t.inj)
    (fun t j => desc_ι t.inj j)
    (fun t _ h => hom_ext fun j => (h j).trans (desc_ι t.inj j).symm)

/-- Direct sum as a categorical coproduct. -/
def sumF.isColimit {J : Type u} (P : J → C ⥤ Cx.{max u v}) : IsColimit (Cofan.mk _ (ι P)) :=
  Cofan.IsColimit.mk _ (fun t => desc t.inj)
    (fun t j => ι_desc t.inj j)
    (fun t _ h => hom_ext fun j => (h j).trans (ι_desc t.inj j).symm)

end OAI.NumberTheory.Transcendence.Cx

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Cx.HomScalar
section

/-!
# Scalar actions and sums on cochain maps

Scalars on the target complex (or diagram of complexes) act on Homs.
Compatible with canonical scalars for ℤ; as in `Geo.Cx.Actions` avoid
*assuming* an abstract ℤ-action. Other nonstandard scalars may also
overlap; e.g. if activating `scalarEnd`, the `Preadditive` action of
endomorphisms agrees definitionally but one may need
`tag [local implicit_reducible] Hom.comp`.

We provide formulas both for `Cx.Hom X Y` and `X ⟶ Y`; likewise module
instances on both `NatX P Q` and `P ⟶ Q` from scalars on `Q`.
-/

section
noncomputable section

open CategoryTheory
universe u v w
namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {R : Type*} [Ring R] {ι : Type*}

namespace Hom

lemma linear_rat [X.Scalar ℚ] [Y.Scalar ℚ] (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) : f.Linear ℚ :=
  fun i => map_rat_smul (f.f i)

section

variable [Y.Scalar R]

instance (priority := low) module : Module R ((OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) := {
  smul r f := ⟨fun i => r • f.f i, by simp⟩
  smul_add _ _ _ := ext fun _ _ => smul_add ..
  smul_zero _ := ext fun _ _ => smul_zero _
  one_smul _ := ext fun _ _ => one_smul R _
  mul_smul _ _ _ := ext fun _ _ => mul_smul ..
  , add_smul _ _ _ := ext fun _ _ => add_smul ..
  zero_smul _ := ext fun _ _ => zero_smul R _ }

@[simp] lemma smul_f (r : R) (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (i) :
    (r • f).f i = r • f.f i := rfl

lemma smul_eq (r : R) (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) : r • f = (Y.smulMap r).comp f := rfl

@[simp] lemma smul_H (r : R) (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (i) :
    (r • f).H i = r • f.H i :=
  comp_H (Y.smulMap r) f i

lemma smul_comp (r : R) (g : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (f : (OAI.NumberTheory.Transcendence.Cx.Hom (Z) (X))) :
    (r • g).comp f = r • g.comp f := rfl

lemma Linear.comp_smul [X.Scalar R] {g : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))} (hg : g.Linear R) (r : R) (f : (OAI.NumberTheory.Transcendence.Cx.Hom (Z) (X))) :
    g.comp (r • f) = r • g.comp f :=
  ext fun _ _ => hg.map_smul _ _

end

lemma comp_rat_smul [Y.Scalar ℚ] [Z.Scalar ℚ] (g : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z))) (r : ℚ) (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) :
    g.comp (r • f) = r • g.comp f :=
  g.linear_rat.comp_smul r f

@[simp] lemma sum_f (s : Finset ι) (f : ι → ((OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)))) (i) :
    (∑ a ∈ s, f a).f i = ∑ a ∈ s, (f a).f i :=
  map_sum (⟨⟨fun g => g.f i, rfl⟩, fun _ _ => rfl⟩ :
    ((OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) →+ (X.E i →+ Y.E i)) f s

@[simp] lemma sum_H (s : Finset ι) (f : ι → ((OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)))) (i) :
    (∑ a ∈ s, f a).H i = ∑ a ∈ s, (f a).H i :=
  by simpa only [HAdd_apply] using map_sum (HAdd X Y i) f s

lemma comp_sum (g : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z))) (s : Finset ι) (f : ι → ((OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)))) :
    g.comp (∑ a ∈ s, f a) = ∑ a ∈ s, g.comp (f a) := by
  apply Cx.Hom.ext; intro i x
  simp [AddMonoidHom.finsetSum_apply]

lemma sum_comp (s : Finset ι) (g : ι → ((OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)))) (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) :
    (∑ a ∈ s, g a).comp f = ∑ a ∈ s, (g a).comp f := by
  apply Cx.Hom.ext; intro i x
  simp [AddMonoidHom.finsetSum_apply]

end Hom

section
variable {Y Z : Cx.{u}}

instance (priority := low) moduleHom [Y.Scalar R] : Module R (X ⟶ Y) := Hom.module

@[simp] lemma sum_f (s : Finset ι) (f : ι → (X ⟶ Y)) (i) :
    (∑ a ∈ s, f a).f i = ∑ a ∈ s, (f a).f i := Hom.sum_f s f i

@[simp] lemma sum_H (s : Finset ι) (f : ι → (X ⟶ Y)) (i) :
    (∑ a ∈ s, f a).H i = ∑ a ∈ s, (f a).H i := Hom.sum_H s f i

@[simp] lemma smul_f [Y.Scalar R] (r : R) (f : X ⟶ Y) (i) :
    (r • f).f i = r • f.f i := rfl

@[simp] lemma smul_H [Y.Scalar R] (r : R) (f : X ⟶ Y) (i) :
    (r • f).H i = r • f.H i := Hom.smul_H r f i

lemma comp_smul [Z.Scalar R] (f : X ⟶ Y) (r : R) (g : Y ⟶ Z) :
    f ≫ (r • g) = r • (f ≫ g) := rfl

lemma smul_comp [Y.Scalar R] [Z.Scalar R] (r : R) (f : X ⟶ Y) (g : Y ⟶ Z) (hg : g.Linear R) :
    (r • f) ≫ g = r • (f ≫ g) :=
  hg.comp_smul r f

lemma rat_smul_comp [Y.Scalar ℚ] [Z.Scalar ℚ] (r : ℚ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (r • f) ≫ g = r • (f ≫ g) :=
  smul_comp r f g g.linear_rat

end

/-! ### Natural transformations -/

variable {C : Type*} [Category* C] {P : C ⥤ Cx.{u}} {Q : C ⥤ Cx.{v}}

namespace NatX

lemma linear_rat [ScalarF ℚ P] [ScalarF ℚ Q] (α : NatX P Q) : α.Linear ℚ :=
  fun _ => Hom.linear_rat _

variable [ScalarF R Q]

instance (priority := low) module : Module R (NatX P Q) := {
  smul r α := {
    app i := r • α.app i
    naturality f := by rw [(linear_map Q f).comp_smul, α.naturality, Hom.smul_comp] }
  smul_add _ _ _ := ext fun _ => smul_add ..
  smul_zero _ := ext fun _ => smul_zero _
  one_smul _ := ext fun _ => one_smul R _
  mul_smul _ _ _ := ext fun _ => mul_smul ..
  , add_smul _ _ _ := ext fun _ => add_smul ..
  zero_smul _ := ext fun _ => zero_smul R _ }

@[simp] lemma smul_app (r : R) (α : NatX P Q) (i : C) :
    (r • α).app i = r • α.app i := rfl

end NatX

variable {Q T : C ⥤ Cx.{u}}

instance (priority := low) moduleNat [ScalarF R Q] : Module R (P ⟶ Q) := {
  smul r α := {
    app i := r • α.app i
    naturality _ _ f := by rw [comp_smul, α.naturality, smul_comp _ _ _ (linear_map Q f)] }
  smul_add _ _ _ := NatTrans.ext (funext fun _ => smul_add ..)
  smul_zero _ := NatTrans.ext (funext fun _ => smul_zero _)
  one_smul _ := NatTrans.ext (funext fun _ => one_smul R _)
  mul_smul _ _ _ := NatTrans.ext (funext fun _ => mul_smul ..)
  , add_smul _ _ _ := NatTrans.ext (funext fun _ => add_smul ..)
  zero_smul _ := NatTrans.ext (funext fun _ => zero_smul R _) }

@[simp] lemma smul_app [ScalarF R Q] (r : R) (α : P ⟶ Q) (i : C) :
    (r • α).app i = r • α.app i := rfl

lemma comp_smul_nat [ScalarF R T] (α : P ⟶ Q) (r : R) (β : Q ⟶ T) :
    α ≫ (r • β) = r • (α ≫ β) := rfl

lemma smul_comp_nat [ScalarF R Q] [ScalarF R T] (r : R) (α : P ⟶ Q) (β : Q ⟶ T)
    (hβ : ∀ i, (β.app i).Linear R) :
    (r • α) ≫ β = r • (α ≫ β) :=
  NatTrans.ext (funext fun i => smul_comp r (α.app i) (β.app i) (hβ i))

lemma rat_smul_comp_nat [ScalarF ℚ Q] [ScalarF ℚ T] (r : ℚ) (α : P ⟶ Q) (β : Q ⟶ T) :
    (r • α) ≫ β = r • (α ≫ β) :=
  smul_comp_nat r α β (fun _ => Hom.linear_rat _)

end OAI.NumberTheory.Transcendence.Cx

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Cx.BCSum
section

/-!
# Cohomological base change

`f.HBC σ` means a semilinear map inducing an isomorphism on cohomology
after (underived) base change. When extending along a free algebra we have
a criterion via direct sums.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  {σ : R →+* S} {τ : S →+* T}
  {X : Cx} {Y : Cx} {Z : Cx}

namespace Hom

structure HBC (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (σ : R →+* S) [X.Scalar R] [Y.Scalar S] : Prop where
  semi : f.Semilinear σ
  isBC (n : ℤ) : IsBC σ (f.H n)

variable [X.Scalar R] [Y.Scalar S] [Z.Scalar T]
    {f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))} {g : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z))}

lemma HBC.comp (hg : g.HBC τ) (hf : f.HBC σ) :
    (g.comp f).HBC (τ.comp σ) where
  semi := by
    have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
    exact hg.semi.comp hf.semi
  isBC n := by
    rw [comp_H]
    exact (hg.isBC n).comp (hf.isBC n)

lemma HBC.of_comp (hf : f.HBC σ) (hg : g.Semilinear τ)
    (h : (g.comp f).HBC (τ.comp σ)) : g.HBC τ where
  semi := hg
  isBC n := by
    have k := h.isBC n
    rw [comp_H] at k
    exact (hf.isBC n).of_comp (g.HSemilinear hg n) k

lemma HBC.qiso (h : f.HBC σ) (hσ : Function.Bijective σ) : f.Qiso :=
  fun n => (h.isBC n).bijective hσ

lemma Qiso.hbc (h : f.Qiso) (hf : f.Semilinear σ) (hσ : Function.Surjective σ) :
    f.HBC σ :=
  ⟨hf,fun n => IsBC.of_bijective (f.HSemilinear hf n) hσ (h n)⟩

omit [Y.Scalar S] in
lemma Qiso.hbc_id [Y.Scalar R] (h : f.Qiso) (hf : f.Linear R) :
    f.HBC (RingHom.id R) :=
  h.hbc hf Function.surjective_id

variable {I : Type*}

/-- Additive comparison on a family of scalars. -/
def expand (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (b : I → S) : (OAI.NumberTheory.Transcendence.Cx.Hom ((sum fun _ : I => X)) (Y)) :=
  sum.desc fun i => b i • f

lemma expand_ι (b : I → S) (i) :
    (f.expand b).comp (sum.ι _ i) = b i • f :=
  sum.desc_ι _ _

lemma expand_ι_H (b : I → S) (i n x) :
    (f.expand b).H n ((sum.ι _ i).H n x) = b i • f.H n x := by
  rw [← AddMonoidHom.comp_apply, ← comp_H, expand_ι, smul_H]
  rfl

lemma expand_square {X' : Cx} {Y' : Cx} [Y'.Scalar S]
    {f' : (OAI.NumberTheory.Transcendence.Cx.Hom (X') (Y'))} {g : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (X'))} {k : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Y'))}
    (sq : k.comp f = f'.comp g) (hk : k.Linear S) (b : I → S) :
    k.comp (f.expand b) = (f'.expand b).comp (sum.map fun _ => g) := by
  apply sum.hom_ext
  intro i
  rw [comp_assoc, expand_ι, hk.comp_smul, sq]
  conv_rhs => rw [comp_assoc,sum.map_ι, ← comp_assoc,expand_ι]
  rfl

open scoped TensorProduct Classical

variable [Algebra R S] (b : Module.Basis I R S)

def expandEquiv (X : Cx) [X.Scalar R] (n : ℤ) :
    (sum fun _ : I => X).H n ≃+ S ⊗[R] X.H n :=
  (sum.HEquiv _ n).trans
    (((TensorProduct.equivFinsuppOfBasisLeft b).trans
      (finsuppLequivDFinsupp R)).symm.toAddEquiv)

lemma expandEquiv_ι (i : I) (n) (x : X.H n) :
    expandEquiv b X n ((sum.ι _ i).H n x) = b i ⊗ₜ[R] x := by
  simp [expandEquiv, sum.HEquiv_ι]

lemma isBC_iff_expand (hf : f.Semilinear (algebraMap R S)) (n) :
    IsBC (algebraMap R S) (f.H n) ↔ Function.Bijective ((f.expand b).H n) := by
  let F := f.HSemilinear hf n
  let L := (IsBC.tensor R S (X.H n)).lift F
  refine ((IsBC.tensor R S (X.H n)).iff_lift_bijective F).trans ?_
  have h : (fun y => L (expandEquiv b X n y)) = ⇑((f.expand b).H n) := by
    funext y
    induction y using sum.H_induction with
    | zero => simp
    | add _ _ h h' => rw [map_add,map_add,map_add,h,h']
    | incl i x =>
      have e : L (1 ⊗ₜ[R] x) = f.H n x := (IsBC.tensor ..).lift_apply F x
      rw [expandEquiv_ι, expand_ι_H, ← e, ← map_smul,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [← h]
  exact ((expandEquiv b X n).bijective.of_comp_iff L).symm

lemma hbc_iff_expand (hf : f.Semilinear (algebraMap R S)) :
    f.HBC (algebraMap R S) ↔ (f.expand b).Qiso :=
  ⟨fun h n => (isBC_iff_expand b hf n).mp (h.isBC n),
   fun h => ⟨hf,fun n => (isBC_iff_expand b hf n).mpr (h n)⟩⟩

end Hom

open CategoryTheory

variable {C : Type*} [Category* C] {P : C ⥤ Cx} {Q : C ⥤ Cx} {U : C ⥤ Cx}

namespace NatX

def HBC (a : NatX P Q) (σ : R →+* S) [ScalarF R P] [ScalarF S Q] : Prop :=
  ∀ i, (a.app i).HBC σ

variable [ScalarF R P] [ScalarF S Q] [ScalarF T U] {a : NatX P Q} {b : NatX Q U}

lemma HBC.semi (h : a.HBC σ) : a.Semilinear σ := fun i => (h i).semi

lemma HBC.comp (hb : b.HBC τ) (ha : a.HBC σ) :
    (b.comp a).HBC (τ.comp σ) :=
  fun i => (hb i).comp (ha i)

def expand {I : Type*} (a : NatX P Q) (b : I → S) :
    NatX (sumF fun _ : I => P) Q where
  app i := (a.app i).expand b
  naturality f := Hom.expand_square (a.naturality f) (linear_map Q f) b

lemma expand_app {I : Type*} (a : NatX P Q) (b : I → S) (i) :
    (a.expand b).app i = (a.app i).expand b := rfl

lemma hbc_iff_expand [Algebra R S] {I : Type*} (b : Module.Basis I R S)
    (ha : a.Semilinear (algebraMap R S)) :
    a.HBC (algebraMap R S) ↔ (a.expand b).Qiso :=
  forall_congr' fun i => Hom.hbc_iff_expand b (ha i)

end NatX
end OAI.NumberTheory.Transcendence.Cx

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Cx.TermBC
section

/-!
# Termwise base change

Cycles as submodules; `TermBC` and flat compatibility of cycles and
cohomology.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

open Function

variable {i j : ℤ}

section Cycles

variable (X : Cx) (R : Type*) [Ring R] [X.Scalar R]

/-- Cycles as a submodule. -/
def cycleSub (i : ℤ) : Submodule R (X.E i) :=
  LinearMap.ker (X.dLinear R rfl)

@[simp] lemma mem_cycleSub (x : X.E i) : x ∈ X.cycleSub R i ↔ X.Cycle x := Iff.rfl

lemma exact_cycle_d (h : i + 1 = j) :
    Exact (X.cycleSub R i).subtype (X.dLinear R h) := by
  subst j
  exact LinearMap.exact_subtype_ker_map _

def dCycle (h : i + 1 = j) : X.E i →ₗ[R] X.cycleSub R j :=
  (X.dLinear R h).codRestrict _ (cycle_d h)

@[simp] lemma coe_dCycle (h : i + 1 = j) (x) :
    (X.dCycle R h x : X.E j) = X.d h x := rfl

def clLinear (i : ℤ) : X.cycleSub R i →ₗ[R] X.H i where
  toFun x := X.cl x.val
  map_add' x y := cl_add x.property y.property
  map_smul' r x := cl_smul r x.property

@[simp] lemma clLinear_apply (x : X.cycleSub R i) : X.clLinear R i x = X.cl x.val := rfl

lemma clLinear_surjective (i : ℤ) : Surjective (X.clLinear R i) := by
  intro a
  obtain ⟨x, hx, rfl⟩ := cl_surj a
  exact ⟨⟨x, hx⟩, rfl⟩

lemma exact_dCycle_cl (h : i + 1 = j) : Exact (X.dCycle R h) (X.clLinear R j) := by
  intro x
  rw [clLinear_apply, cl_eq_zero x.property, bdry_iff h]
  exact exists_congr fun _ => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

namespace Hom

variable {X R} {Y : Cx} {S : Type*} [Ring S] [Y.Scalar S]
variable {σ : R →+* S} (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (h : f.Semilinear σ)

/-- Semilinear map on cycles. -/
def cycleMap (h : f.Semilinear σ) (i : ℤ) : X.cycleSub R i →ₛₗ[σ] Y.cycleSub S i where
  toFun x := ⟨f.f i x.val, Cycle.map x.property f⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (h.map_smul _ _)

@[simp] lemma coe_cycleMap (x : X.cycleSub R i) :
    (f.cycleMap h i x : Y.E i) = f.f i x.val := rfl

lemma cycleMap_d (e : i + 1 = j) (x) :
    f.cycleMap h j (X.dCycle R e x) = Y.dCycle S e (f.f i x) :=
  Subtype.ext (f.comm e x).symm

lemma H_clLinear (x : X.cycleSub R i) :
    f.H i (X.clLinear R i x) = Y.clLinear S i (f.cycleMap h i x) :=
  f.H_cl x.property

end Hom
end Cycles

namespace Hom

variable {X : Cx} {Y : Cx} {R S : Type*} [CommRing R] [CommRing S]

def TermBC (f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))) (σ : R →+* S) [X.Scalar R] [Y.Scalar S] : Prop :=
  ∀ i, IsBC σ (f.f i)

variable [X.Scalar R] [Y.Scalar S] {σ : R →+* S} {f : (OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y))}

lemma TermBC.semi (hf : f.TermBC σ) : f.Semilinear σ :=
  fun i => (hf i).linearMap.map_smulₛₗ

lemma TermBC.comp {Z : Cx} {T : Type*} [CommRing T] [Z.Scalar T]
    {τ : S →+* T} {g : (OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z))} (hg : g.TermBC τ) (hf : f.TermBC σ) :
    (g.comp f).TermBC (τ.comp σ) :=
  fun i => (hg i).comp (hf i)

lemma Semilinear.isBC_cycle (h : f.Semilinear σ) (hσ : σ.Flat) (e : i + 1 = j)
    (hi : IsBC σ (f.f i)) (hj : IsBC σ (f.f j)) :
    IsBC σ (f.cycleMap h i) :=
  IsBC.of_left_exact _ _ _ _ (f.cycleMap h i) (f.fSemilinear h i) (f.fSemilinear h j)
    hσ (fun _ => rfl) (f.comm e)
    (X.exact_cycle_d R e) Subtype.val_injective
    (Y.exact_cycle_d S e) Subtype.val_injective hi hj

lemma Semilinear.isBC_h (h : f.Semilinear σ) (e : i + 1 = j)
    (hi : IsBC σ (f.f i)) (hc : IsBC σ (f.cycleMap h j)) :
    IsBC σ (f.H j) :=
  IsBC.of_right_exact _ _ _ _ (f.fSemilinear h i) (f.cycleMap h j) (f.HSemilinear h j)
    (fun x => (f.cycleMap_d h e x).symm) (fun x => (f.H_clLinear h x).symm)
    (X.exact_dCycle_cl R e) (X.clLinear_surjective R j)
    (Y.exact_dCycle_cl S e) (Y.clLinear_surjective S j)
    hi hc

lemma TermBC.cycle (hf : f.TermBC σ) (hσ : σ.Flat) (i : ℤ) :
    IsBC σ (f.cycleMap hf.semi i) :=
  hf.semi.isBC_cycle hσ rfl (hf _) (hf _)

lemma TermBC.hbc (hf : f.TermBC σ) (hσ : σ.Flat) : f.HBC σ :=
  ⟨hf.semi, fun i => hf.semi.isBC_h (sub_add_cancel i 1) (hf _) (hf.cycle hσ i)⟩

end Hom
end OAI.NumberTheory.Transcendence.Cx

end
end
end
