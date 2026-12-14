import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part071GodExact
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part103AbExactOn

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Topos.AbShift
section

/-!
# Translating single coefficients

If the coefficient complex presents an abelian sheaf A in degree m,
its cohomology in degree j=i+m identifies naturally with `A.H i`.
The convention is **column-wise translation with no sign**, as
appropriate for our horizontal-first cochain towers. (The vertical
differentials are zero; we change internal degree without altering
the horizontal indices or cochain entries.)

API for `A.single m`:

* `A.shiftEquivOn U (h : i + m = j)`, codomain `A.HOn U i`
* `A.shiftEquiv (h : i + m = j)`, codomain `A.H i`
* `A.acyclicOn_iff_qiso U m` and `A.acyclic_iff_qiso m` for
  the augmentation from sections.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function

variable {S : Site} {T : Site}
variable {U : Sh S} {V : Sh T} {U' : Sh S}
variable {A : AbSh S} {B : AbSh T} {A' : AbSh S}
variable {X : CxSh S} {Y : CxSh T} {X' : CxSh S}
variable {i j i' j' m : ℤ} {K : Type*} [Ring K]

namespace CxSh.AsSingle
variable (a : X.AsSingle m A)

def shiftEntry (U : Sh S) (h : i + m = j) :
    (X.cochains U).E j ≃+ ((A.single 0).cochains U).E i :=
  if e : i < 0 then
    letI := (A.asSingle 0).subsingleton U e
    letI := a.subsingleton U (i := j) (by omega)
    AddEquiv.ofBijective (0 : _ →+ _) ⟨fun _ _ _ => Subsingleton.elim ..,
      fun _ => ⟨0,Subsingleton.elim ..⟩⟩
  else
    (a.col U i.toNat (by omega)).trans
      ((A.asSingle 0).col U i.toNat (by omega)).symm

lemma col_shiftEntry (n : ℕ) (e : n + (0 : ℤ) = i) (h : i + m = j)
    (x : (X.cochains U).E j) :
    (A.asSingle 0).col U n e (a.shiftEntry U h x) = a.col U n (by omega) x := by
  obtain rfl : n = i.toNat := by omega
  rw [shiftEntry, dite_eq_right (by omega), AddEquiv.trans_apply, AddEquiv.apply_symm_apply]

lemma shiftEntry_d (h : i + m = j) (e : i + 1 = i') (g : j + 1 = j')
    (x : (X.cochains U).E j) :
    a.shiftEntry U (by omega) ((X.cochains U).d g x) =
      ((A.single 0).cochains U).d e (a.shiftEntry U h x) := by
  by_cases hi : i < 0
  · have := a.subsingleton U (i := j) (by omega)
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, map_zero]
  · apply ((A.asSingle 0).col U (i.toNat+1) (by omega)).injective
    rw [col_shiftEntry, a.col_d _ (by omega),
      (A.asSingle 0).col_d _ (by omega), col_shiftEntry]

lemma cycle_shiftEntry (h : i + m = j) (x : (X.cochains U).E j) :
    ((A.single 0).cochains U).Cycle (a.shiftEntry U h x) ↔
      (X.cochains U).Cycle x := by
  rw [Cx.cycle_iff rfl, ← a.shiftEntry_d h rfl rfl, map_eq_zero_iff _ (AddEquiv.injective _)]
  rfl

lemma bdry_shiftEntry (h : i + m = j) (x : (X.cochains U).E j) :
    ((A.single 0).cochains U).Bdry (a.shiftEntry U h x) ↔
      (X.cochains U).Bdry x := by
  have e : (i - 1) + m = (j - 1) := by omega
  rw [Cx.bdry_iff (sub_add_cancel i 1), Cx.bdry_iff (sub_add_cancel j 1)]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (a.shiftEntry U e).surjective y
    exact ⟨z,(a.shiftEntry U h).injective (by rw [← hy, shiftEntry_d])⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,(a.shiftEntry_d e (sub_add_cancel i 1) _ z).symm⟩

def shiftHom (U : Sh S) (h : i + m = j) : (X.cochains U).H j →+ A.HOn U i :=
  (X.cochains U).desc
    (fun x => ((A.single 0).cochains U).cl (a.shiftEntry U h x))
    (fun _ _ hx hy => by
      rw [map_add, Cx.cl_add ((a.cycle_shiftEntry h _).2 hx) ((a.cycle_shiftEntry h _).2 hy)])
    (fun _ hx => by
      have e := (a.bdry_shiftEntry h _).2 hx
      exact (Cx.cl_eq_zero e.cycle).2 e)

lemma shiftHom_cl (h : i + m = j) {x : (X.cochains U).E j} (hx : (X.cochains U).Cycle x) :
    a.shiftHom U h ((X.cochains U).cl x) =
      ((A.single 0).cochains U).cl (a.shiftEntry U h x) :=
  Cx.desc_cl _ _ _ hx

def shiftEquivOn (U : Sh S) (h : i + m = j) :
    (X.cochains U).H j ≃+ A.HOn U i :=
  AddEquiv.ofBijective (a.shiftHom U h) (by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun x => ?_
      obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
      rw [shiftHom_cl _ _ hx, Cx.cl_eq_zero ((a.cycle_shiftEntry h x).2 hx),
        bdry_shiftEntry, Cx.cl_eq_zero hx]
      exact id
    · intro y
      obtain ⟨y,hy,rfl⟩ := Cx.cl_surj y
      obtain ⟨x,rfl⟩ := (a.shiftEntry U h).surjective y
      exact ⟨_,a.shiftHom_cl h ((a.cycle_shiftEntry h _).1 hy)⟩)

lemma shiftEquivOn_cl (h : i + m = j) {x : (X.cochains U).E j} (hx : (X.cochains U).Cycle x) :
    a.shiftEquivOn U h ((X.cochains U).cl x) =
      ((A.single 0).cochains U).cl (a.shiftEntry U h x) :=
  a.shiftHom_cl h hx

lemma shiftEntry_smul [X.Scalar K] [A.Scalar K] (hlin : a.val.Linear K)
    (h : i + m = j) (r : K) (x : (X.cochains U).E j) :
    a.shiftEntry U h (r • x) = r • a.shiftEntry U h x := by
  by_cases hi : i < 0
  · exact ((A.asSingle 0).subsingleton U hi).allEq ..
  · apply ((A.asSingle 0).col U i.toNat (by omega)).injective
    rw [col_shiftEntry, (A.asSingle 0).col_smul AbSh.asSingle_val_linear, col_shiftEntry,
      a.col_smul hlin]

lemma shiftEquivOn_smul [X.Scalar K] [A.Scalar K] (hlin : a.val.Linear K)
    (h : i + m = j) (r : K) (x : (X.cochains U).H j) :
    a.shiftEquivOn U h (r • x) = r • a.shiftEquivOn U h x := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  rw [← Cx.cl_smul _ hx, shiftEquivOn_cl _ _ (hx.smul r), shiftEquivOn_cl _ _ hx,
    shiftEntry_smul _ hlin, Cx.cl_smul _ ((a.cycle_shiftEntry h x).2 hx)]

section
variable (b : Y.AsSingle m B) (f : X.Arrow Y) (u : A.Arrow B)
variable (hu : b.val.arrow.comp (f.term m) = u.comp a.val.arrow)
variable (k : Sh.Piece f.base U V) (l : Sh.Piece u.base U V)
variable (hk : ∀ p (e : f.base p = u.base p) x, e ▸ k.app p x = l.app p x)
include hu hk

lemma shiftEntry_arrow (h : i + m = j) (x) :
    b.shiftEntry V h ((f.onCochains k).f j x) =
      ((u.single 0).onCochains l).f i (a.shiftEntry U h x) := by
  by_cases hi : i < 0
  · exact ((B.asSingle 0).subsingleton V hi).allEq ..
  · apply ((B.asSingle 0).col V i.toNat (by omega)).injective
    rw [col_shiftEntry, AbSh.asSingle_col_arrow, col_shiftEntry,
      a.col_arrow b f u hu k l hk]

lemma shiftEquivOn_arrow (h : i + m = j) (x) :
    b.shiftEquivOn V h ((f.onCochains k).H j x) =
      u.HOn l i (a.shiftEquivOn U h x) := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  rw [Cx.Hom.H_cl _ hx, shiftEquivOn_cl _ _ (hx.map _), shiftEquivOn_cl _ _ hx,
    a.shiftEntry_arrow b f u hu k l hk, AbSh.Arrow.HOn,
    Cx.Hom.H_cl _ ((a.cycle_shiftEntry h x).2 hx)]

end

section
variable (b : X'.AsSingle m A') (f : X.Hom X') (u : A.Hom A')
variable (hu : b.val.comp (f.term m) = u.comp a.val)
include hu

lemma shiftEntry_hom (h : i + m = j) (x : (X.cochains U).E j) :
    b.shiftEntry U h ((f.onCochains U).f j x) =
      ((u.single 0).onCochains U).f i (a.shiftEntry U h x) := by
  by_cases hi : i < 0
  · exact ((A'.asSingle 0).subsingleton U hi).allEq ..
  · apply ((A'.asSingle 0).col U i.toNat (by omega)).injective
    rw [col_shiftEntry, AbSh.asSingle_col_hom, col_shiftEntry, a.col_hom b f u hu]

lemma shiftEquivOn_hom (h : i + m = j) (x : (X.cochains U).H j) :
    b.shiftEquivOn U h ((f.onCochains U).H j x) =
      u.HOn U i (a.shiftEquivOn U h x) := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  rw [Cx.Hom.H_cl _ hx, shiftEquivOn_cl _ _ (hx.map _), shiftEquivOn_cl _ _ hx,
    a.shiftEntry_hom b f u hu, AbSh.Hom.HOn,
    Cx.Hom.H_cl _ ((a.cycle_shiftEntry h x).2 hx)]

end

lemma shiftEquivOn_res (k : U'.Hom U) (h : i + m = j) (x) :
    a.shiftEquivOn U' h ((X.god.res k).H j x) =
      A.resH k i (a.shiftEquivOn U h x) := by
  have e : a.val.arrow.comp ((Arrow.id X).term m) = (AbSh.Arrow.id A).comp a.val.arrow :=
    (AbSh.Arrow.comp_id _).trans (AbSh.Arrow.id_comp _).symm
  rw [← Arrow.id_onCochains_ofHom, ← AbSh.Arrow.id_HOn_ofHom]
  exact a.shiftEquivOn_arrow a _ _ e _ _ (fun _ _ _ => rfl) h x

lemma shiftEntry_into (s : (X.sectionCx U).E m) :
    a.shiftEntry U (zero_add m) ((X.intoCochains U).f m s) =
      ((A.single 0).intoCochains U).f 0
        ((AbSh.single.mk 0 A).onSection U (a.val.onSection U s)) := by
  apply ((A.asSingle 0).col U 0 (by simp)).injective
  rw [col_shiftEntry, col_into, col_into]
  rfl

lemma cycle_section (a : X.AsSingle m A) (s : (X.sectionCx U).E m) :
    (X.sectionCx U).Cycle s :=
  section_ext fun p _ => (a.off p _ (by omega)).allEq ..

lemma shiftEquivOn_into (s : (X.sectionCx U).E m) :
    a.shiftEquivOn U (zero_add m)
        ((X.cochains U).cl ((X.intoCochains U).f m s)) =
      A.hZeroOn U (a.val.onSection U s) := by
  rw [shiftEquivOn_cl _ _ ((a.cycle_section s).map _), shiftEntry_into]
  exact (A.sectionEquivOn_apply U 0 _).symm

lemma section_H_subsingleton (a : X.AsSingle m A) (U : Sh S) (h : j ≠ m) :
    Subsingleton ((X.sectionCx U).H j) := by
  have : Subsingleton ((X.sectionCx U).E j) :=
    ⟨fun _ _ => section_ext fun p _ => (a.off p j h).allEq ..⟩
  infer_instance

lemma acyclicOn_iff_qiso (a : X.AsSingle m A) (U : Sh S) :
    A.AcyclicOn U ↔ (X.intoCochains U).Qiso := by
  constructor
  · intro h j
    by_cases e : j = m
    · subst j
      exact intoCochains_bijective_H a.isGE U
    · have := a.section_H_subsingleton U e
      have := h.subsingleton (show j - m ≠ 0 by omega)
      have := (a.shiftEquivOn U (sub_add_cancel j m)).injective.subsingleton
      exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0,Subsingleton.elim ..⟩⟩
  · intro h i hi
    have := a.section_H_subsingleton U (show i + m ≠ m by omega)
    exact ((a.shiftEquivOn U (i := i) rfl).surjective.comp (h (i + m)).2).subsingleton

end CxSh.AsSingle

namespace AbSh

def shiftEquivOn (A : AbSh S) (U : Sh S) (h : i + m = j) :
    ((A.single m).cochains U).H j ≃+ A.HOn U i :=
  (A.asSingle m).shiftEquivOn U h

def shiftEquiv (A : AbSh S) (h : i + m = j) :
    (A.single m).Rsections.H j ≃+ A.H i :=
  A.shiftEquivOn _ h

lemma shiftEquivOn_cl (h : i + m = j) {x : ((A.single m).cochains U).E j}
    (hx : ((A.single m).cochains U).Cycle x) :
    A.shiftEquivOn U h (((A.single m).cochains U).cl x) =
      ((A.single 0).cochains U).cl ((A.asSingle m).shiftEntry U h x) :=
  (A.asSingle m).shiftEquivOn_cl h hx

@[simp] lemma shiftEquivOn_smul [A.Scalar K] (U : Sh S) (h : i + m = j) (r : K) (x) :
    A.shiftEquivOn U h (r • x) = r • A.shiftEquivOn U h x :=
  (A.asSingle m).shiftEquivOn_smul asSingle_val_linear h r x

@[simp] lemma shiftEquiv_smul [A.Scalar K] (h : i + m = j) (r : K) (x) :
    A.shiftEquiv h (r • x) = r • A.shiftEquiv h x :=
  shiftEquivOn_smul _ h r x

lemma shiftEquivOn_res (A : AbSh S) (k : U'.Hom U) (h : i + m = j) (x) :
    A.shiftEquivOn U' h (((A.single m).god.res k).H j x) =
      A.resH k i (A.shiftEquivOn U h x) :=
  (A.asSingle m).shiftEquivOn_res k h x

lemma Arrow.shiftEquivOn (f : A.Arrow B) (k : Sh.Piece f.base U V)
    (h : i + m = j) (x) :
    B.shiftEquivOn V h (((f.single m).onCochains k).H j x) =
      f.HOn k i (A.shiftEquivOn U h x) :=
  (A.asSingle m).shiftEquivOn_arrow _ _ _ (asSingle_arrow f m) k k
    (fun _ _ _ => rfl) h x

lemma Arrow.shiftEquiv (f : A.Arrow B) (h : i + m = j) (x) :
    B.shiftEquiv h ((f.single m).rg.H j x) = f.H i (A.shiftEquiv h x) :=
  f.shiftEquivOn _ h x

lemma Hom.shiftEquivOn (f : A.Hom A') (U : Sh S) (h : i + m = j) (x) :
    A'.shiftEquivOn U h (((f.single m).onCochains U).H j x) =
      f.HOn U i (A.shiftEquivOn U h x) :=
  (A.asSingle m).shiftEquivOn_hom _ _ _ (asSingle_hom f m) h x

lemma Hom.shiftEquiv (f : A.Hom A') (h : i + m = j) (x) :
    A'.shiftEquiv h ((f.single m).rg.H j x) = f.H i (A.shiftEquiv h x) :=
  f.shiftEquivOn _ h x

@[simp] lemma shiftEquivOn_sectionEquivOn (A : AbSh S) (U : Sh S) (m : ℤ) (s) :
    A.shiftEquivOn U (zero_add m) (A.sectionEquivOn U m s) = A.hZeroOn U s := by
  rw [sectionEquivOn_apply]
  exact (A.asSingle m).shiftEquivOn_into _

@[simp] lemma shiftEquiv_sectionEquiv (A : AbSh S) (m : ℤ) (s) :
    A.shiftEquiv (zero_add m) (A.sectionEquiv m s) = A.hZero s :=
  A.shiftEquivOn_sectionEquivOn (Sh.const S Unit) m s

lemma acyclicOn_iff_qiso (A : AbSh S) (U : Sh S) (m : ℤ) :
    A.AcyclicOn U ↔ ((A.single m).intoCochains U).Qiso :=
  (A.asSingle m).acyclicOn_iff_qiso U

lemma acyclic_iff_qiso (A : AbSh S) (m : ℤ) :
    A.Acyclic ↔ (A.single m).intoRsections.Qiso :=
  A.acyclicOn_iff_qiso _ m

end AbSh
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.AbLES
section

/-!
# Cohomology long exact sequence for abelian sheaves

`AbSh.ShortExact.connOn`, `conn`, `lesOn`, `les`.
Boundary takes the differential of a lift, with positive sign.
It is unchanged under the `AbShift` identification for other
single-degree placements.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.AbSh
open Function

variable {S : Site} {T : Site}
variable {K : Type*} [Ring K] {i j : ℤ}
variable {U : Sh S} {V : Sh T} {U' : Sh S}
variable {A : AbSh S} {B : AbSh S} {C : AbSh S}
variable {f : A.Hom B} {g : B.Hom C}

namespace ShortExact

variable (s : ShortExact f g)

def connOn (U : Sh S) ⦃i j : ℤ⦄ (h : i + 1 = j) : C.HOn U i →+ A.HOn U j :=
  ((s.single 0).onCochains U).δ h

def conn ⦃i j : ℤ⦄ (h : i + 1 = j) : C.H i →+ A.H j :=
  s.connOn _ h

lemma lesOn (U : Sh S) : Cx.LES (f.HOn U) (g.HOn U) (s.connOn U) :=
  ((s.single 0).onCochains U).les

lemma les : Cx.LES f.H g.H s.conn := s.lesOn _

section
variable [A.Scalar K] [B.Scalar K] [C.Scalar K]
variable (hf : f.Linear K) (hg : g.Linear K)
include hf hg

lemma connOn_smul (U : Sh S) (h : i + 1 = j) (r : K) (x) :
    s.connOn U h (r • x) = r • s.connOn U h x :=
  ((s.single 0).onCochains U).δ_smul
    ((hf.single 0).onCochains U) ((hg.single 0).onCochains U) h r x

lemma conn_smul (h : i + 1 = j) (r : K) (x) :
    s.conn h (r • x) = r • s.conn h x :=
  s.connOn_smul hf hg _ h r x

def connOnLinear (U : Sh S) (h : i + 1 = j) : C.HOn U i →ₗ[K] A.HOn U j :=
  ⟨s.connOn U h, s.connOn_smul hf hg U h⟩

def connLinear (h : i + 1 = j) : C.H i →ₗ[K] A.H j :=
  ⟨s.conn h, s.conn_smul hf hg h⟩

@[simp] lemma connOnLinear_apply (U : Sh S) (h : i + 1 = j) (x) :
    s.connOnLinear hf hg U h x = s.connOn U h x := rfl

@[simp] lemma connLinear_apply (h : i + 1 = j) (x) :
    s.connLinear hf hg h x = s.conn h x := rfl

end

/-! ## Naturality -/

lemma mapsRes (l : U'.Hom U) :
    (s.lesOn U).Maps (s.lesOn U') (A.resH l) (B.resH l) (C.resH l) :=
  ((s.single 0).onCochains U).maps ((s.single 0).onCochains U')
    _ _ _ ((f.single 0).onCochains_res l) ((g.single 0).onCochains_res l)

lemma connOn_res (l : U'.Hom U) (h : i + 1 = j) (x) :
    s.connOn U' h (C.resH l i x) = A.resH l j (s.connOn U h x) :=
  DFunLike.congr_fun ((s.mapsRes l).comm_δ h) x

section
variable {A' : AbSh S} {B' : AbSh S} {C' : AbSh S}
variable {f' : A'.Hom B'} {g' : B'.Hom C'} (s' : ShortExact f' g')
variable (a : A.Hom A') (b : B.Hom B') (c : C.Hom C')
variable (hf : f'.comp a = b.comp f) (hg : g'.comp b = c.comp g)

private lemma hom_sq (hf : f'.comp a = b.comp f) (U : Sh S) :
    ((f'.single 0).onCochains U).comp ((a.single 0).onCochains U) =
      ((b.single 0).onCochains U).comp ((f.single 0).onCochains U) := by
  rw [← CxSh.Hom.onCochains_comp, ← CxSh.Hom.onCochains_comp,
    ← Hom.single_comp, ← Hom.single_comp, hf]

include hf hg

lemma mapsOn (U : Sh S) :
    (s.lesOn U).Maps (s'.lesOn U) (a.HOn U) (b.HOn U) (c.HOn U) :=
  ((s.single 0).onCochains U).maps ((s'.single 0).onCochains U)
    _ _ _ (hom_sq _ _ hf U) (hom_sq _ _ hg U)

lemma maps : s.les.Maps s'.les a.H b.H c.H :=
  s.mapsOn s' a b c hf hg _

lemma connOn_natural (U : Sh S) (h : i + 1 = j) (x) :
    s'.connOn U h (c.HOn U i x) = a.HOn U j (s.connOn U h x) :=
  DFunLike.congr_fun ((s.mapsOn s' a b c hf hg U).comm_δ h) x

lemma conn_natural (h : i + 1 = j) (x) :
    s'.conn h (c.H i x) = a.H j (s.conn h x) :=
  s.connOn_natural s' a b c hf hg _ h x

end

section
variable {A' : AbSh T} {B' : AbSh T} {C' : AbSh T}
variable {f' : A'.Hom B'} {g' : B'.Hom C'} (s' : ShortExact f' g')
variable (a : A.Arrow A') (b : B.Arrow B') (c : C.Arrow C')
variable (hf : f'.arrow.comp a = b.comp f.arrow)
variable (hg : g'.arrow.comp b = c.comp g.arrow)
variable (k : Sh.Piece a.base U V) (l : Sh.Piece b.base U V) (m : Sh.Piece c.base U V)
variable (hkl : ∀ p (e : a.base p = b.base p) x, e ▸ k.app p x = l.app p x)
variable (hlm : ∀ p (e : b.base p = c.base p) x, e ▸ l.app p x = m.app p x)

include hf hkl

private lemma arrow_sq :
    ((f'.single 0).onCochains V).comp ((a.single 0).onCochains k) =
      ((b.single 0).onCochains l).comp ((f.single 0).onCochains U) := by
  erw [← CxSh.Hom.onCochains_arrow, ← CxSh.Hom.onCochains_arrow,
    ← CxSh.Arrow.onCochains_comp, ← CxSh.Arrow.onCochains_comp]
  exact CxSh.Arrow.onCochains_congr (congrArg (Arrow.single 0) hf) hkl

include hg hlm

lemma mapsArrowOn :
    (s.lesOn U).Maps (s'.lesOn V) (a.HOn k) (b.HOn l) (c.HOn m) :=
  ((s.single 0).onCochains U).maps ((s'.single 0).onCochains V)
    _ _ _ (arrow_sq _ _ hf k l hkl) (arrow_sq _ _ hg l m hlm)

lemma connOn_arrow (h : i + 1 = j) (x) :
    s'.connOn V h (c.HOn m i x) = a.HOn k j (s.connOn U h x) :=
  DFunLike.congr_fun ((s.mapsArrowOn s' a b c hf hg k l m hkl hlm).comm_δ h) x

omit hkl hlm

lemma mapsArrow : s.les.Maps s'.les a.H b.H c.H :=
  s.mapsArrowOn s' a b c hf hg (.unit _ _) (.unit _ _) (.unit _ _)
    (fun _ _ _ => Unit.ext _ _) (fun _ _ _ => Unit.ext _ _)

lemma conn_arrow (h : i + 1 = j) (x) :
    s'.conn h (c.H i x) = a.H j (s.conn h x) :=
  DFunLike.congr_fun ((s.mapsArrow s' a b c hf hg).comm_δ h) x

end

/-! ## Single shifts -/

lemma shiftEquivOn_δ (U : Sh S) {i' j' m : ℤ} (h : i + 1 = j) (h' : i' + 1 = j')
    (e : i + m = i') (e' : j + m = j') (x) :
    A.shiftEquivOn U e' (((s.single m).onCochains U).δ h' x) =
      s.connOn U h (C.shiftEquivOn U e x) := by
  obtain ⟨y,t,hyt,rfl⟩ := ((s.single m).onCochains U).lift_class h' x
  have h0 :
      ((f.single 0).onCochains U).f j ((A.asSingle m).shiftEntry U e' t) =
        ((B.single 0).cochains U).d h ((B.asSingle m).shiftEntry U e y) := by
    rw [← (A.asSingle m).shiftEntry_hom _ _ _ (asSingle_hom f m), hyt,
      (B.asSingle m).shiftEntry_d e h]
  rw [((s.single m).onCochains U).δ_cl h' hyt,
    shiftEquivOn_cl _ (((s.single m).onCochains U).cycle_of_lift h' hyt),
    shiftEquivOn_cl _ (((s.single m).onCochains U).cycle_g_of_lift h' hyt),
    (B.asSingle m).shiftEntry_hom _ _ _ (asSingle_hom g m),
    connOn, ((s.single 0).onCochains U).δ_cl h h0]

lemma shiftEquiv_δ {i' j' m : ℤ} (h : i + 1 = j) (h' : i' + 1 = j')
    (e : i + m = i') (e' : j + m = j') (x) :
    A.shiftEquiv e' ((s.single m).rg.δ h' x) =
      s.conn h (C.shiftEquiv e x) :=
  s.shiftEquivOn_δ _ h h' e e' x

/-! ## Acyclicity -/

include s

lemma acyclicOn_mid (hA : A.AcyclicOn U) (hC : C.AcyclicOn U) : B.AcyclicOn U :=
  fun i hi => Cx.zero_of_exact_zero ((s.lesOn U).mid i) (hA i hi) (hC i hi)

lemma acyclicOn_right (hA : A.AcyclicOn U) (hB : B.AcyclicOn U) : C.AcyclicOn U :=
  fun i hi => Cx.zero_of_exact_zero ((s.lesOn U).right rfl) (hB i hi) (hA (i+1) (by omega))

lemma acyclic_mid (hA : A.Acyclic) (hC : C.Acyclic) : B.Acyclic :=
  s.acyclicOn_mid hA hC

lemma acyclic_right (hA : A.Acyclic) (hB : B.Acyclic) : C.Acyclic :=
  s.acyclicOn_right hA hB

lemma surjective_HOn_of_acyclicOn (hA : A.AcyclicOn U) (i : ℤ) :
    Surjective (g.HOn U i) := by
  by_cases hi : i < 0
  · exact fun _ => ⟨0,(C.HOn_neg U hi).allEq ..⟩
  · exact Cx.surj_of_exact_zero ((s.lesOn U).right rfl) (hA _ (by omega))

lemma surjective_onSection_of_acyclicOn (hA : A.AcyclicOn U) :
    Surjective (g.onSection U) := by
  intro t
  obtain ⟨y,e⟩ := s.surjective_HOn_of_acyclicOn hA 0 (C.hZeroOn U t)
  obtain ⟨u,rfl⟩ := (B.hZeroOn U).surjective y
  exact ⟨u,(C.hZeroOn U).injective (by rwa [← g.HOn_hZeroOn])⟩

lemma acyclicOn_left (hB : B.AcyclicOn U) (hC : C.AcyclicOn U)
    (hs : Surjective (g.onSection U)) :
    A.AcyclicOn U := by
  intro i hi
  suffices hf : Injective (f.HOn U i) from
    letI := hB i hi
    hf.subsingleton
  by_cases h : i = 1
  · subst i
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e : (0 : ℤ) + 1 = 1 := rfl
    obtain ⟨y,rfl⟩ := ((s.lesOn U).left e x).mp hx
    obtain ⟨t,rfl⟩ := (C.hZeroOn U).surjective y
    obtain ⟨u,rfl⟩ := hs t
    exact ((s.lesOn U).right e _).mpr ⟨_,g.HOn_hZeroOn U u⟩
  · exact Cx.inj_of_exact_zero ((s.lesOn U).left (sub_add_cancel i 1)) (hC _ (by omega))

end ShortExact

/-! ## Isomorphisms -/

lemma Hom.bijective_HOn (f : A.Hom B) (U : Sh S)
    (h : ∀ p, U p → Bijective (f.app p)) (i : ℤ) :
    Bijective (f.HOn U i) :=
  (f.single 0).qiso_onCochains U (fun p x => Cx.Hom.qiso_of_bijective _ fun j =>
    ⟨Cx.single.map_f_injective 0 j _ (h p x).1, Cx.single.map_f_surjective 0 j _ (h p x).2⟩) i

lemma Hom.bijective_H (f : A.Hom B) (h : ∀ p, Bijective (f.app p)) (i : ℤ) :
    Bijective (f.H i) :=
  f.bijective_HOn _ (fun p _ => h p) i

lemma acyclicOn_iff_of_bijective (f : A.Hom B)
    (h : ∀ p, U p → Bijective (f.app p)) :
    A.AcyclicOn U ↔ B.AcyclicOn U := by
  constructor
  · intro ha i hi; have := ha i hi
    exact (f.bijective_HOn U h i).2.subsingleton
  · intro hb i hi; have := hb i hi
    exact (f.bijective_HOn U h i).1.subsingleton

lemma acyclic_iff_of_bijective (f : A.Hom B)
    (h : ∀ p, Bijective (f.app p)) :
    A.Acyclic ↔ B.Acyclic :=
  acyclicOn_iff_of_bijective f (fun p _ => h p)

/-! ## Low connecting homomorphism -/

/-- Class in degree one (used when `δ1 z = 0`). -/
def clLow (A : AbSh S) (z : A.D1) : A.H 1 :=
  (A.single 0).Rsections.cl (((A.asSingle 0).low1 (i := 1) rfl).symm z)

private lemma cycle_low1_symm {z : A.D1} (hz : A.δ1 z = 0) :
    (A.single 0).Rsections.Cycle (((A.asSingle 0).low1 (i := 1) rfl).symm z) := by
  rw [(A.asSingle 0).cycle_iff_low1 (i := 1) rfl, AddEquiv.apply_symm_apply]
  exact hz

lemma clLow_surj (x : A.H 1) :
    ∃ z : A.D1, A.δ1 z = 0 ∧ A.clLow z = x := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  exact ⟨_,((A.asSingle 0).cycle_iff_low1 (i := 1) rfl _).mp hx,
    by rw [clLow, AddEquiv.symm_apply_apply]⟩

lemma clLow_add {z z' : A.D1} (hz : A.δ1 z = 0) (hz' : A.δ1 z' = 0) :
    A.clLow (z + z') = A.clLow z + A.clLow z' := by
  rw [clLow, map_add]
  exact Cx.cl_add (cycle_low1_symm hz) (cycle_low1_symm hz')

lemma clLow_eq_zero {z : A.D1} (hz : A.δ1 z = 0) :
    A.clLow z = 0 ↔ ∃ t, A.δ0 t = z := by
  let e : (0 : ℤ) + 1 = 1 := rfl
  rw [clLow, Cx.cl_eq_zero (cycle_low1_symm hz), Cx.bdry_iff e]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨(A.asSingle 0).low0 t,by
      rw [← (A.asSingle 0).low1_d e, h, AddEquiv.apply_symm_apply]⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨t,rfl⟩ := (A.asSingle 0).low0.surjective t
    exact ⟨t,by rw [← (A.asSingle 0).low1_d e, AddEquiv.symm_apply_apply]⟩

lemma Arrow.H_clLow {D : AbSh T} (u : A.Arrow D) {z : A.D1} (hz : A.δ1 z = 0) :
    u.H 1 (A.clLow z) = D.clLow (u.d1 z) := by
  change (u.single 0).rg.H 1 _ = _
  rw [clLow, Cx.Hom.H_cl _ (cycle_low1_symm hz), clLow]
  refine congrArg _ (((D.asSingle 0).low1 (i := 1) rfl).injective ?_)
  rw [(A.asSingle 0).low1_arrow _ _ _ (asSingle_arrow u 0),
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

lemma Hom.H_clLow (f : A.Hom B) {z : A.D1} (hz : A.δ1 z = 0) :
    f.H 1 (A.clLow z) = B.clLow (f.d1 z) := by
  rw [← arrow_H, Arrow.H_clLow _ hz, arrow_d1]

lemma hZero_eq_cl_low0 (A : AbSh S) (t : A.Sections) :
    A.hZero t =
      (A.single 0).Rsections.cl ((A.asSingle 0).low0.symm (fun p => t p ())) := by
  erw [hZero, hZeroOn, sectionEquivOn_apply]
  refine congrArg _ ((A.asSingle 0).low0.injective ?_)
  rw [AddEquiv.apply_symm_apply, CxSh.AsSingle.low0_apply, CxSh.AsSingle.col_into, read0_aug]
  rfl

lemma ShortExact.conn_connecting (s : ShortExact f g)
    (t : C.Sections) (z : A.D1) (h : f.Connecting g (fun p => t p ()) z) :
    s.conn (j := 1) rfl (C.hZero t) = A.clLow z := by
  let e : (0 : ℤ) + 1 = 1 := rfl
  obtain ⟨y,hy,hz⟩ := h
  obtain ⟨y,rfl⟩ := (B.asSingle 0).low0.surjective y
  obtain ⟨x,rfl⟩ := ((A.asSingle 0).low1 e).surjective z
  have hx : (f.single 0).rg.f 1 x = (B.single 0).Rsections.d e y := by
    apply ((B.asSingle 0).low1 e).injective
    rw [(A.asSingle 0).low1_hom _ _ _ (asSingle_hom f 0), CxSh.AsSingle.low1_d, hz]
  rw [clLow, AddEquiv.symm_apply_apply, hZero_eq_cl_low0, ← hy,
    ← (B.asSingle 0).low0_hom _ _ _ (asSingle_hom g 0), AddEquiv.symm_apply_apply]
  exact (s.single 0).rg.δ_cl e hx

end OAI.NumberTheory.Transcendence.AbSh

end
end
end
