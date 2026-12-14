import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part082SingleColumns
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part083GodExcision
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part096Slice

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom
section

/-!
# Cohomology of abelian sheaves

`A.HOn U i`, `A.H i`: Godement cohomology (single at 0) on U or
globally, for an abelian sheaf A. Maps of coefficients and domains,
action by scalars. Degree zero as sections.

The cohomology in this file is indexed by ℤ (and vanishes for negative
indices). For shifted and exact-sequence APIs see `AbShift` and `AbLES`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.AbSh
open Function

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L] {σ : K →+* L}
variable {U : Sh S} {V : Sh T} {W : Sh R} {U' : Sh S} {U'' : Sh S}
variable {A : AbSh S} {B : AbSh T} {C : AbSh R} {A' : AbSh S} {A'' : AbSh S}
variable {m i j : ℤ}

abbrev HOn (A : AbSh S) (U : Sh S) (i : ℤ) : AddCommGrpCat :=
  ((A.single 0).cochains U).H i

abbrev H (A : AbSh S) (i : ℤ) : AddCommGrpCat :=
  A.HOn (Sh.const S Unit) i

example [A.Scalar K] : Module K (A.HOn U i) := inferInstance

def resH (A : AbSh S) (k : U'.Hom U) (i : ℤ) : A.HOn U i →+ A.HOn U' i :=
  ((A.single 0).god.res k).H i

@[simp] lemma resH_id (i : ℤ) : A.resH U.sheets.id i = .id _ :=
  Cx.Hom.id_H i

lemma resH_comp (A : AbSh S) (l : U'.Hom U) (k : U''.Hom U') (i : ℤ) :
    A.resH (l.comp k) i = (A.resH k i).comp (A.resH l i) :=
  Cx.Hom.comp_H ((A.single 0).god.res k) ((A.single 0).god.res l) i

@[simp] lemma resH_smul [A.Scalar K] (k : U'.Hom U) (i : ℤ) (r : K) (x) :
    A.resH k i (r • x) = r • A.resH k i x :=
  ((A.single 0).god.res_linear k).H_smul r x

namespace Arrow

def HOn (f : A.Arrow B) (k : Sh.Piece f.base U V) (i : ℤ) :
    A.HOn U i →+ B.HOn V i :=
  ((f.single 0).onCochains k).H i

def H (f : A.Arrow B) (i : ℤ) : A.H i →+ B.H i :=
  f.HOn (.unit _ _) i

@[simp] lemma id_HOn (i : ℤ) : (id A).HOn (.id U) i = .id _ := by
  change ((CxSh.Arrow.id (A.single 0)).onCochains (.id U)).H i = _
  rw [CxSh.Arrow.onCochains_id, Cx.Hom.id_H]

@[simp] lemma id_H (i : ℤ) : (id A).H i = .id _ := id_HOn i

lemma comp_HOn (g : B.Arrow C) (f : A.Arrow B)
    (k : Sh.Piece f.base U V) (l : Sh.Piece g.base V W) (i : ℤ) :
    (g.comp f).HOn (k.trans l) i = (g.HOn l i).comp (f.HOn k i) :=
  (congrArg (fun u => u.H i)
    ((g.single 0).onCochains_comp (f.single 0) k l)).trans (Cx.Hom.comp_H ..)

lemma comp_H (g : B.Arrow C) (f : A.Arrow B) (i : ℤ) :
    (g.comp f).H i = (g.H i).comp (f.H i) :=
  g.comp_HOn f (.unit _ _) (.unit _ _) i

lemma HOn_congr {f f' : A.Arrow B} {k : Sh.Piece f.base U V}
    {k' : Sh.Piece f'.base U V} (h : f = f')
    (hk : ∀ p (e : f.base p = f'.base p) x, e ▸ k.app p x = k'.app p x) (i : ℤ) :
    f.HOn k i = f'.HOn k' i :=
  congrArg (fun u => u.H i)
    (CxSh.Arrow.onCochains_congr (congrArg (single 0) h) hk)

lemma id_HOn_ofHom (l : U'.Hom U) (i : ℤ) :
    (id A).HOn (.ofHom l) i = A.resH l i :=
  congrArg (fun u => u.H i) (CxSh.Arrow.id_onCochains_ofHom (A := A.single 0) l)

lemma HOn_pre {V' : Sh T} (f : A.Arrow B) (k : Sh.Piece f.base U V)
    (l : V'.Hom V) (i : ℤ) :
    f.HOn (k.pre l) i = (B.resH l i).comp (f.HOn k i) :=
  Cx.Hom.comp_H ((B.single 0).god.res l) ((f.single 0).onCochains k) i

lemma HOn_post (f : A.Arrow B) (k : Sh.Piece f.base U V)
    (l : U.Hom U') (i : ℤ) :
    f.HOn (k.post l) i = (f.HOn k i).comp (A.resH l i) :=
  Cx.Hom.comp_H ((f.single 0).onCochains k) ((A.single 0).god.res l) i

section
variable [A.Scalar K] [B.Scalar L] {f : A.Arrow B}
variable (h : f.Semilinear σ)
include h

lemma Semilinear.HOn_smul (k : Sh.Piece f.base U V) (i : ℤ) (r : K) (x) :
    f.HOn k i (r • x) = σ r • f.HOn k i x :=
  ((h.single 0).onCochains _).H_smul r x

def Semilinear.HOnLinear (k : Sh.Piece f.base U V) (i : ℤ) :
    A.HOn U i →ₛₗ[σ] B.HOn V i :=
  ⟨f.HOn k i, h.HOn_smul k i⟩

@[simp] lemma Semilinear.HOnLinear_apply (k : Sh.Piece f.base U V) (i : ℤ) (x) :
    h.HOnLinear k i x = f.HOn k i x := rfl

lemma Semilinear.H_smul (i : ℤ) (r : K) (x) :
    f.H i (r • x) = σ r • f.H i x :=
  ((h.single 0).onCochains _).H_smul r x

def Semilinear.HLinear (i : ℤ) :
    A.H i →ₛₗ[σ] B.H i :=
  ⟨f.H i, h.H_smul i⟩

@[simp] lemma Semilinear.HLinear_apply (i : ℤ) (x) :
    h.HLinear i x = f.H i x := rfl

end

section
variable [A.Scalar K] [B.Scalar K] {f : A.Arrow B}
variable (h : f.Linear K)
include h

lemma Linear.HOn_smul (k : Sh.Piece f.base U V) (i : ℤ) (r : K) (x) :
    f.HOn k i (r • x) = r • f.HOn k i x :=
  ((h.single 0).onCochains _).H_smul r x

def Linear.HOnLinear (k : Sh.Piece f.base U V) (i : ℤ) :
    A.HOn U i →ₗ[K] B.HOn V i :=
  ⟨f.HOn k i, h.HOn_smul k i⟩

@[simp] lemma Linear.HOnLinear_apply (k : Sh.Piece f.base U V) (i : ℤ) (x) :
    h.HOnLinear k i x = f.HOn k i x := rfl

lemma Linear.H_smul (i : ℤ) (r : K) (x) :
    f.H i (r • x) = r • f.H i x :=
  ((h.single 0).onCochains _).H_smul r x

def Linear.HLinear (i : ℤ) :
    A.H i →ₗ[K] B.H i :=
  ⟨f.H i, h.H_smul i⟩

@[simp] lemma Linear.HLinear_apply (i : ℤ) (x) :
    h.HLinear i x = f.H i x := rfl

end

end Arrow

namespace Hom

def HOn (f : A.Hom A') (U : Sh S) (i : ℤ) : A.HOn U i →+ A'.HOn U i :=
  ((f.single 0).onCochains U).H i

def H (f : A.Hom A') (i : ℤ) : A.H i →+ A'.H i :=
  f.HOn (Sh.const S Unit) i

lemma arrow_HOn (f : A.Hom A') (U : Sh S) (i : ℤ) :
    f.arrow.HOn (.id U) i = f.HOn U i :=
  congrArg (fun u => u.H i) ((f.single 0).onCochains_arrow U)

lemma arrow_H (f : A.Hom A') (i : ℤ) : f.arrow.H i = f.H i :=
  f.arrow_HOn _ i

@[simp] lemma id_HOn (U : Sh S) (i : ℤ) : (id A).HOn U i = .id _ := by
  rw [HOn, single_id, CxSh.Hom.onCochains_id, Cx.Hom.id_H]

@[simp] lemma id_H (i : ℤ) : (id A).H i = .id _ := id_HOn _ i

lemma comp_HOn (g : A'.Hom A'') (f : A.Hom A') (U : Sh S) (i : ℤ) :
    (g.comp f).HOn U i = (g.HOn U i).comp (f.HOn U i) := by
  rw [HOn, single_comp, CxSh.Hom.onCochains_comp, Cx.Hom.comp_H]; rfl

lemma comp_H (g : A'.Hom A'') (f : A.Hom A') (i : ℤ) :
    (g.comp f).H i = (g.H i).comp (f.H i) :=
  comp_HOn g f _ i

lemma HOn_res (f : A.Hom A') (l : U'.Hom U) (i : ℤ) :
    (f.HOn U' i).comp (A.resH l i) = (A'.resH l i).comp (f.HOn U i) := by
  unfold HOn resH
  rw [← Cx.Hom.comp_H, ← Cx.Hom.comp_H, CxSh.Hom.onCochains_res]

@[simp] lemma zero_HOn (U : Sh S) (i : ℤ) : (0 : A.Hom A').HOn U i = 0 := by
  rw [HOn, single_zero, CxSh.Hom.onCochains_zero, Cx.Hom.zero_H]

@[simp] lemma zero_H (i : ℤ) : (0 : A.Hom A').H i = 0 := zero_HOn _ i

lemma add_HOn (f g : A.Hom A') (U : Sh S) (i : ℤ) :
    (f+g).HOn U i = f.HOn U i + g.HOn U i := by
  rw [HOn, single_add, CxSh.Hom.onCochains_add, Cx.Hom.add_H]; rfl

lemma add_H (f g : A.Hom A') (i : ℤ) : (f+g).H i = f.H i + g.H i := add_HOn f g _ i

def HOnAdd (U : Sh S) (i : ℤ) : A.Hom A' →+ (A.HOn U i →+ A'.HOn U i) :=
  ⟨⟨fun f => f.HOn U i, zero_HOn U i⟩, fun f g => add_HOn f g U i⟩

def HAdd (i : ℤ) : A.Hom A' →+ (A.H i →+ A'.H i) :=
  HOnAdd _ i

section
variable [A.Scalar K] [A'.Scalar L] {f : A.Hom A'}
variable (h : f.Semilinear σ)
include h

lemma Semilinear.HOn_smul (U : Sh S) (i : ℤ) (r : K) (x) :
    f.HOn U i (r • x) = σ r • f.HOn U i x :=
  ((h.single 0).onCochains _).H_smul r x

def Semilinear.HOnLinear (U : Sh S) (i : ℤ) :
    A.HOn U i →ₛₗ[σ] A'.HOn U i :=
  ⟨f.HOn U i, h.HOn_smul U i⟩

@[simp] lemma Semilinear.HOnLinear_apply (U : Sh S) (i : ℤ) (x) :
    h.HOnLinear U i x = f.HOn U i x := rfl

lemma Semilinear.H_smul (i : ℤ) (r : K) (x) :
    f.H i (r • x) = σ r • f.H i x :=
  ((h.single 0).onCochains _).H_smul r x

def Semilinear.HLinear (i : ℤ) :
    A.H i →ₛₗ[σ] A'.H i :=
  ⟨f.H i, h.H_smul i⟩

@[simp] lemma Semilinear.HLinear_apply (i : ℤ) (x) :
    h.HLinear i x = f.H i x := rfl

end

section
variable [A.Scalar K] [A'.Scalar K] {f : A.Hom A'}
variable (h : f.Linear K)
include h

lemma Linear.HOn_smul (U : Sh S) (i : ℤ) (r : K) (x) :
    f.HOn U i (r • x) = r • f.HOn U i x :=
  ((h.single 0).onCochains _).H_smul r x

def Linear.HOnLinear (U : Sh S) (i : ℤ) :
    A.HOn U i →ₗ[K] A'.HOn U i :=
  ⟨f.HOn U i, h.HOn_smul U i⟩

@[simp] lemma Linear.HOnLinear_apply (U : Sh S) (i : ℤ) (x) :
    h.HOnLinear U i x = f.HOn U i x := rfl

lemma Linear.H_smul (i : ℤ) (r : K) (x) :
    f.H i (r • x) = r • f.H i x :=
  ((h.single 0).onCochains _).H_smul r x

def Linear.HLinear (i : ℤ) :
    A.H i →ₗ[K] A'.H i :=
  ⟨f.H i, h.H_smul i⟩

@[simp] lemma Linear.HLinear_apply (i : ℤ) (x) :
    h.HLinear i x = f.H i x := rfl

end

end Hom

/-! ## Scalars -/

variable (A)

def smulMap [A.Scalar K] (r : K) : A.Hom A where
  app _ := {
    toFun := (r • ·)
    map_zero' := smul_zero _
    map_add' := smul_add r
  }
  map := A.sheets.map_scalar r

@[simp] lemma smulMap_app [A.Scalar K] (r : K) (p x) :
    (A.smulMap r).app p x = r • x := rfl

lemma single_smulMap [A.Scalar K] (r : K) (m : ℤ) :
    (A.smulMap r).single m = (A.single m).smulMap r := rfl

@[simp] lemma smulMap_HOn [A.Scalar K] (r : K) (U : Sh S) (i : ℤ) (x) :
    (A.smulMap r).HOn U i x = r • x := by
  rw [Hom.HOn, single_smulMap, CxSh.onCochains_smulMap, Cx.smulMap_H_apply]

@[simp] lemma smulMap_H [A.Scalar K] (r : K) (i : ℤ) (x) :
    (A.smulMap r).H i x = r • x :=
  A.smulMap_HOn r _ i x

lemma isScalarTower_HOn [A.Scalar K] [A.Scalar L] [SMul K L]
    [∀ p, IsScalarTower K L (A.stalk p)] (U : Sh S) (i : ℤ) :
    IsScalarTower K L (A.HOn U i) where
  smul_assoc r s x := by
    have h : A.smulMap (r • s) = (A.smulMap r).comp (A.smulMap s) := by
      apply AbSh.Hom.ext; funext p; apply AddMonoidHom.ext; intro y
      exact smul_assoc ..
    rw [← smulMap_HOn, h, Hom.comp_HOn, AddMonoidHom.comp_apply, smulMap_HOn, smulMap_HOn]

lemma smulComm_HOn [A.Scalar K] [A.Scalar L]
    [∀ p, SMulCommClass K L (A.stalk p)] (U : Sh S) (i : ℤ) :
    SMulCommClass K L (A.HOn U i) where
  smul_comm r s x := by
    have h : (A.smulMap r).comp (A.smulMap s) = (A.smulMap s).comp (A.smulMap r) := by
      apply AbSh.Hom.ext; funext p; apply AddMonoidHom.ext; intro y
      exact smul_comm ..
    have e := congrArg (fun f => f.HOn U i x) h
    simpa only [Hom.comp_HOn, AddMonoidHom.comp_apply, smulMap_HOn] using e

/-! ## Negative degrees; acyclicity -/

lemma single_H_subsingleton (U : Sh S) (h : i < m) :
    Subsingleton (((A.single m).cochains U).H i) := by
  have := (A.asSingle m).subsingleton U h
  infer_instance

lemma HOn_neg (U : Sh S) (h : i < 0) : Subsingleton (A.HOn U i) :=
  A.single_H_subsingleton U h

lemma H_neg (h : i < 0) : Subsingleton (A.H i) := A.HOn_neg _ h

/-- Positive cohomology vanishes. -/
def AcyclicOn (U : Sh S) : Prop := ∀ i > 0, Subsingleton (A.HOn U i)

abbrev Acyclic := A.AcyclicOn (Sh.const S Unit)

lemma AcyclicOn.subsingleton {A : AbSh S} (ha : A.AcyclicOn U) (h : i ≠ 0) :
    Subsingleton (A.HOn U i) :=
  (lt_or_gt_of_ne h).elim (A.HOn_neg _) (ha _)

/-! ## Sections in a single degree -/

lemma cycle_single_section (U : Sh S) (m : ℤ) (s : ((A.single m).sectionCx U).E m) :
    ((A.single m).sectionCx U).Cycle s := rfl

def singleSections (U : Sh S) (m : ℤ) :
    (OAI.NumberTheory.Transcendence.Cx.Hom (Cx.single m (A.SectionsOn U)) ((A.single m).sectionCx U)) :=
  Cx.single.desc ((single.mk m A).onSection U) (fun _ => A.cycle_single_section U m _)

lemma singleSections_f (U : Sh S) (m : ℤ) :
    (A.singleSections U m).f m = ((single.mk m A).onSection U).comp Cx.single.val :=
  Cx.single.desc_f ..

lemma singleSections_bijective (U : Sh S) (m i : ℤ) :
    Bijective ((A.singleSections U m).f i) := by
  by_cases h : i = m
  · subst i
    rw [singleSections_f]
    exact bijective_iff_has_inverse.mpr
      ⟨(Cx.single.mk m).comp ((single.val m A m).onSection U), fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun _ _ _ => (Cx.single.subsingleton h).allEq ..,
      fun _ => ⟨0,CxSh.section_ext fun _ _ => (Cx.single.subsingleton h).allEq ..⟩⟩

lemma singleSections_linear [A.Scalar K] (U : Sh S) (m : ℤ) :
    (A.singleSections U m).Linear K :=
  single.semilinear_desc (σ := RingHom.id K) _ (fun _ _ => rfl)

variable {A}

lemma Arrow.singleSections (f : A.Arrow B) (k : Sh.Piece f.base U V) (m : ℤ) :
    ((f.single m).onSection k).comp (A.singleSections U m) =
      (B.singleSections V m).comp (Cx.single.map m (f.onSection k)) := by
  refine Cx.single.desc_ext fun s => ?_
  rw [Cx.Hom.comp_f, Cx.Hom.comp_f, singleSections_f, singleSections_f]
  rfl

lemma Hom.singleSections (f : A.Hom A') (U : Sh S) (m : ℤ) :
    ((f.single m).onSection U).comp (A.singleSections U m) =
      (A'.singleSections U m).comp (Cx.single.map m (f.onSection U)) :=
  f.arrow.singleSections (.id U) m

variable (A)

lemma singleSections_res (l : U'.Hom U) (m : ℤ) :
    ((A.single m).res l).comp (A.singleSections U m) =
      (A.singleSections U' m).comp (Cx.single.map m (A.res l)) :=
  (Arrow.id A).singleSections (.ofHom l) m

def sectionClassOn (U : Sh S) (m : ℤ) :
    A.SectionsOn U →+ ((A.single m).cochains U).H m :=
  (((A.single m).intoCochains U).H m).comp
    (((A.singleSections U m).H m).comp
      (Cx.single.HEquiv m _).symm.toAddMonoidHom)

def sectionEquivOn (U : Sh S) (m : ℤ) :
    A.SectionsOn U ≃+ ((A.single m).cochains U).H m :=
  AddEquiv.ofBijective (A.sectionClassOn U m)
    ((CxSh.intoCochains_bijective_H (single.isGE A m) U).comp
      (((A.singleSections U m).qiso_of_bijective (A.singleSections_bijective U m) m).comp
        (Cx.single.HEquiv m _).symm.bijective))

-- `Sh.const` is semireducible.

def sectionEquiv (m : ℤ) :
    A.Sections ≃+ (A.single m).Rsections.H m :=
  A.sectionEquivOn (Sh.const S Unit) m

def hZeroOn (U : Sh S) : A.SectionsOn U ≃+ A.HOn U 0 :=
  A.sectionEquivOn U 0

def hZero : A.Sections ≃+ A.H 0 :=
  A.hZeroOn (Sh.const S Unit)

lemma sectionEquivOn_apply (U : Sh S) (m : ℤ) (s) :
    A.sectionEquivOn U m s =
      ((A.single m).cochains U).cl
        (((A.single m).intoCochains U).f m ((single.mk m A).onSection U s)) := by
  change ((A.single m).intoCochains U).H m (((A.singleSections U m).H m)
    ((Cx.single.HEquiv m _).symm s)) = _
  rw [Cx.single.HEquiv_symm_apply, Cx.Hom.H_cl _ (by exact rfl),
    singleSections_f, Cx.Hom.H_cl _ (A.cycle_single_section ..)]
  rfl

lemma sectionEquivOn_res (l : U'.Hom U) (m : ℤ) (s) :
    ((A.single m).god.res l).H m (A.sectionEquivOn U m s) =
      A.sectionEquivOn U' m (A.res l s) := by
  rw [sectionEquivOn_apply, sectionEquivOn_apply,
    Cx.Hom.H_cl _ ((A.cycle_single_section ..).map _)]
  rfl

variable {A}

lemma Arrow.sectionEquivOn (f : A.Arrow B) (k : Sh.Piece f.base U V) (m : ℤ) (s) :
    ((f.single m).onCochains k).H m (A.sectionEquivOn U m s) =
      B.sectionEquivOn V m (f.onSection k s) := by
  rw [sectionEquivOn_apply, sectionEquivOn_apply,
    Cx.Hom.H_cl _ ((A.cycle_single_section ..).map _)]
  exact congrArg _ (Cx.Hom.congr_f ((f.single m).intoCochains k).symm _)

lemma Arrow.sectionEquiv (f : A.Arrow B) (m : ℤ) (s) :
    (f.single m).rg.H m (A.sectionEquiv m s) =
      B.sectionEquiv m (f.onSection (.unit _ (Sh.const T Unit)) s) :=
  f.sectionEquivOn (.unit _ (Sh.const T Unit)) m s

lemma Hom.sectionEquivOn (f : A.Hom A') (U : Sh S) (m : ℤ) (s) :
    ((f.single m).onCochains U).H m (A.sectionEquivOn U m s) =
      A'.sectionEquivOn U m (f.onSection U s) := by
  rw [← CxSh.Hom.onCochains_arrow]
  exact f.arrow.sectionEquivOn (.id U) m s

lemma Hom.sectionEquiv (f : A.Hom A') (m : ℤ) (s) :
    (f.single m).rg.H m (A.sectionEquiv m s) =
      A'.sectionEquiv m (f.onSection (Sh.const S Unit) s) :=
  f.sectionEquivOn (Sh.const S Unit) m s

lemma Arrow.HOn_hZeroOn (f : A.Arrow B) (k : Sh.Piece f.base U V) (s) :
    f.HOn k 0 (A.hZeroOn U s) = B.hZeroOn V (f.onSection k s) :=
  f.sectionEquivOn k 0 s

lemma Arrow.H_hZero (f : A.Arrow B) (s) :
    f.H 0 (A.hZero s) = B.hZero (f.onSection (.unit _ (Sh.const T Unit)) s) :=
  f.sectionEquiv 0 s

lemma Hom.HOn_hZeroOn (f : A.Hom A') (U : Sh S) (s) :
    f.HOn U 0 (A.hZeroOn U s) = A'.hZeroOn U (f.onSection U s) :=
  f.sectionEquivOn U 0 s

lemma Hom.H_hZero (f : A.Hom A') (s) :
    f.H 0 (A.hZero s) = A'.hZero (f.onSection (Sh.const S Unit) s) :=
  f.sectionEquiv 0 s

variable (A)

lemma resH_hZeroOn (l : U'.Hom U) (s) :
    A.resH l 0 (A.hZeroOn U s) = A.hZeroOn U' (A.res l s) :=
  A.sectionEquivOn_res l 0 s

section
variable [A.Scalar K]

@[simp] lemma sectionEquivOn_smul (U : Sh S) (m : ℤ) (r : K) (s) :
    A.sectionEquivOn U m (r • s) = r • A.sectionEquivOn U m s := by
  have h := (A.smulMap r).sectionEquivOn U m s
  rw [single_smulMap, CxSh.onCochains_smulMap, Cx.smulMap_H_apply] at h
  exact h.symm

@[simp] lemma sectionEquiv_smul (m : ℤ) (r : K) (s) :
    A.sectionEquiv m (r • s) = r • A.sectionEquiv m s :=
  A.sectionEquivOn_smul (Sh.const S Unit) m r s

@[simp] lemma hZeroOn_smul (U : Sh S) (r : K) (s) :
    A.hZeroOn U (r • s) = r • A.hZeroOn U s :=
  A.sectionEquivOn_smul U 0 r s

@[simp] lemma hZero_smul (r : K) (s) : A.hZero (r • s) = r • A.hZero s :=
  A.sectionEquiv_smul 0 r s

variable (K)

def hZeroOnLinear (U : Sh S) : A.SectionsOn U ≃ₗ[K] A.HOn U 0 :=
  { A.hZeroOn U with map_smul' := A.hZeroOn_smul U }

def hZeroLinear : A.Sections ≃ₗ[K] A.H 0 :=
  { A.hZero with map_smul' := A.hZero_smul }

end
end OAI.NumberTheory.Transcendence.AbSh

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit
section

/-!
# Godement-acyclic sheaves

Sky-split = admits a splitting of the coaction, i.e. a retract of
a product of skyscrapers. These are acyclic on every object.
Also Leray quasi-isomorphism, idempotence on cohomology,
compatibility with composition and adjunction.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site}

namespace AbSh

/-- Acyclic for sections over U, tested on the explicit
Godement resolution. -/
def ExactOn (A : AbSh S) (U : Sh S) : Prop :=
  ∀ n, Function.Exact (A.δ U n) (A.δ U (n+1))

def SkySplit (A : AbSh S) : Prop :=
  ∃ r : A.sky.Hom A, r.comp A.coact = .id _

namespace SkySplit

variable {A : AbSh S}

section

variable (r : A.sky.Hom A) (h : r.comp A.coact = .id _)

/-- Extra degeneracy (at the right). -/
def degen (n : ℕ) : (A.step (n+1)).Hom (A.step n) :=
  Nat.rec (motive := fun n => (A.step (n+1)).Hom (A.step n))
    r.sky (fun _ s => s.sky) n

include h in
lemma degen_last (n : ℕ) :
    (degen r n).comp (A.coface (Fin.last _)) = .id _ := by
  induction n with
  | zero =>
    change r.sky.comp A.coact.sky = _
    rw [← Hom.sky_comp, h, Hom.sky_id]
    rfl
  | succ n ih =>
    change (degen r n).sky.comp (A.coface (Fin.last _)).sky = _
    rw [← Hom.sky_comp, ih, Hom.sky_id]
    rfl

lemma degen_castSucc {n : ℕ} (i : Fin (n+2)) :
    (degen r (n+1)).comp (A.coface i.castSucc) = (A.coface i).comp (degen r n) := by
  have h0 (m : ℕ) : (degen r (m+1)).comp (A.coface 0) = (A.coface 0).comp (degen r m) := by
    rw [coface_zero, coface_zero]
    exact (degen r m).coact.symm
  induction n with
  | zero =>
    cases i using Fin.cases
    · exact h0 _
    rename_i i
    obtain rfl : i = 0 := Subsingleton.elim ..
    change r.sky.sky.comp A.sky.coact.sky = A.coact.sky.comp r.sky
    rw [← Hom.sky_comp, ← Hom.sky_comp, r.coact]
  | succ n ih =>
    cases i using Fin.cases
    · exact h0 _
    rename_i i
    change (degen r (n+1)).sky.comp (A.coface i.castSucc).sky =
      (A.coface i).sky.comp (degen r n).sky
    rw [← Hom.sky_comp, ← Hom.sky_comp, ih]

include h

lemma degen_δ (U : Sh S) (n : ℕ) (x : A.Cell U (n+1)) :
    (degen r (n+1)).onSection U (A.δ U (n+1) x) =
      A.δ U n ((degen r n).onSection U x) + Cx.sign ((n+2 : ℕ) : ℤ) • x := by
  have w (i : Fin (n+2)) :
      (degen r (n+1)).onSection U ((A.coface i.castSucc).onSection U x) =
        (A.coface i).onSection U ((degen r n).onSection U x) :=
    congrArg (fun f => f.onSection U x) (degen_castSucc r i)
  have e :
      (degen r (n+1)).onSection U ((A.coface (Fin.last _)).onSection U x) = x :=
    congrArg (fun f => f.onSection U x) (degen_last r h (n+1))
  rw [δ_apply, Cx.Semi.map_alt, Cx.Semi.alt_last, e, δ_apply]
  simp only [w]

end

lemma exactOn (ha : A.SkySplit) (U : Sh S) : A.ExactOn U := by
  obtain ⟨r,h⟩ := ha
  intro n x
  constructor
  · intro hx
    have e := degen_δ r h U n x
    rw [hx, map_zero, eq_comm, ← eq_neg_iff_add_eq_zero] at e
    exact ⟨-(Cx.sign ((n+2 : ℕ) : ℤ) • (degen r n).onSection U x),
      by rw [map_neg, map_zsmul, e]; simp⟩
  · rintro ⟨y,rfl⟩
    exact δ_δ ..

end SkySplit
end AbSh

namespace Geom

variable {A : AbSh S} {B : AbSh T}
variable (f : Geom S T)

lemma pushAb_ext {u v : B.Hom (f.pushAb A)}
    (h : ∀ p x, (f.counitAb A).app p (u.app (f p) x) = (f.counitAb A).app p (v.app (f p) x)) :
    u = v := by
  let g (m : B.Hom (f.pushAb A)) : B.sheets.Hom (f.pushSheets A.sheets) := ⟨_,m.map⟩
  have e : g u = g v := f.push_ext h
  exact AbSh.Hom.ext (funext fun q => AddMonoidHom.ext fun x => congrArg (fun w => w q x) e)

def transposeAb (u : (f.pullAb B).Hom A) : B.Hom (f.pushAb A) :=
  (f.adjoint (AbSh.Arrow.ofHom f u).flatCx rfl).term 0

lemma counit_transposeAb (u : (f.pullAb B).Hom A) (p x) :
    (f.counitAb A).app p ((f.transposeAb u).app (f p) x) = u.app p x :=
  congrArg (fun w => w.f 0 x)
    (eq_of_heq (CxSh.Arrow.congr_heq_app
      (f.counit_adjoint (AbSh.Arrow.ofHom f u).flatCx rfl) p))

end Geom

namespace AbSh

variable {A : AbSh S}

lemma SkySplit.push (ha : A.SkySplit) (f : Geom S T) : (f.pushAb A).SkySplit := by
  obtain ⟨r,h⟩ := ha
  let v := Arrow.ofHom f (f.counitAb A)
  let u := r.comp v.sky.hom
  refine ⟨f.transposeAb u, f.pushAb_ext fun p x => ?_⟩
  change (f.counitAb A).app p
    ((f.transposeAb u).app (f p) ((f.pushAb A).coact.app (f p) x)) = _
  erw [f.counit_transposeAb]
  exact (congrArg (r.app p) (v.coact_app p x).symm).trans
    (congrArg (fun w => w.app p (v.app p x)) h)

lemma SkySplit.of_retract {B : AbSh S} (hb : B.SkySplit) (i : A.Hom B) (p : B.Hom A)
    (w : p.comp i = .id _) : A.SkySplit := by
  obtain ⟨r,h⟩ := hb
  refine ⟨(p.comp r).comp i.sky, ?_⟩
  change (p.comp r).comp (i.sky.comp A.coact) = _
  rw [← i.coact]
  change p.comp ((r.comp B.coact).comp i) = _
  rw [h]
  exact w

open Site (G) in
lemma skySplit_sky (A : AbSh S) : A.sky.SkySplit := by
  let X := fun p => (A.stalk p : Type _)
  refine ⟨⟨fun _ => G.mapAddHom (fun _ => G.extractAddHom), G.sheets_map _⟩, ?_⟩
  refine Hom.ext (funext fun p => AddMonoidHom.ext fun x => ?_)
  change G.map (fun _ => G.extract) ((G.sheets X).coact p x) = x
  rw [G.coact_sheets]
  exact G.map_extract_dup x

lemma skySplit_step (A : AbSh S) (n : ℕ) : (A.step n).SkySplit := by
  cases n with
  | zero => exact A.skySplit_sky
  | succ n => exact (A.step n).skySplit_sky

end AbSh

namespace CxSh

namespace Tower

open Cx.Tower (vdeg)

variable {X : ℕ → CxSh S} (T : Tower X) {B : AbSh S}

lemma term_ext (i) {f g : B.Hom (T.tot.term i)}
    (h : ∀ n, (T.component i n).comp f = (T.component i n).comp g) : f = g := by
  have e : (⟨_,f.map⟩ : B.sheets.Hom (T.tot.sheets i)) = ⟨_,g.map⟩ :=
    T.sheets_ext_proj fun p x =>
      Cx.Tower.tot_ext fun n => congrArg (fun w => w.app p x) (h n)
  exact AbSh.Hom.ext (funext fun p => AddMonoidHom.ext fun x =>
    congrArg (fun w => w p x) e)

lemma exists_lift_term (i)
    (f : ∀ n, B.Hom ((X n).term (vdeg i n))) :
    ∃ g : B.Hom (T.tot.term i), ∀ n, (T.component i n).comp g = f n := by
  let z : ∀ p, B.stalk p →+ (T.stalk p).tot.E i :=
    fun p => (T.stalk p).packAdd (fun n => (f n).app p)
  let r := T.liftSheets B.sheets (fun p => z p) (fun n => (f n).map)
  have e (p x) : (T.proj p).f i (r p x) = z p x := T.proj_liftSheets ..
  have rz (p) : r p 0 = 0 := by
    obtain ⟨U,⟨x⟩⟩ := S.inhabited p
    refine T.good_ext_proj (r.map (B.sheets.good_zero U)) (Sheets.good_zero _ U) ?_ p x
    intro q y
    change (T.proj q).f i (r q 0) = (T.proj q).f i 0
    rw [e, map_zero, map_zero]
  have ra (p) (x y) : r p (x+y) = r p x + r p y := by
    obtain ⟨W,w,s,t,rfl,rfl⟩ := B.flatCx.chartEval_surj₂ B.flatCx 0 0 x y
    have gs := (B.flatCx.map_sectionEval s).good
    have gt := (B.flatCx.map_sectionEval t).good
    refine T.good_ext_proj (r.map (gs.add gt))
      ((r.map gs).add (r.map gt)) ?_ p w
    intro q v
    have ez (a b : B.stalk q) :
        (T.proj q).f i (r q (a+b)) = (T.proj q).f i (r q a + r q b) := by
      rw [e, map_add, map_add, e, e]
    exact ez ((B.flatCx.sectionEval (S.yon W) q v).f 0 s)
      ((B.flatCx.sectionEval (S.yon W) q v).f 0 t)

  exact ⟨⟨fun p => ⟨⟨r p,rz p⟩,ra p⟩, r.map⟩, fun n =>
    AbSh.Hom.ext (funext fun p => AddMonoidHom.ext fun x =>
      congrArg (Cx.Tower.eval n) (e p x))⟩

lemma skySplit_term (i)
    (h : ∀ n, ((X n).term (vdeg i n)).SkySplit) :
    (T.tot.term i).SkySplit := by
  choose r hr using h
  obtain ⟨g,w⟩ := T.exists_lift_term i (fun n => (r n).comp (T.component i n).sky)
  refine ⟨g,T.term_ext i (fun n => ?_)⟩
  rw [← AbSh.Hom.comp_assoc, w, AbSh.Hom.comp_assoc, ← AbSh.Hom.coact,
    ← AbSh.Hom.comp_assoc, hr]
  rfl

end Tower

lemma skySplit_god (A : CxSh S) (i) : (A.god.term i).SkySplit :=
  A.cosimp.tower.skySplit_term i fun n => (A.term _).skySplit_step n

lemma skySplit_Rpush (A : CxSh S) (f : Geom S T) (i) :
    ((f.Rpush A).term i).SkySplit :=
  (A.skySplit_god i).push f

lemma intoCochains_qiso_local (A : CxSh S) (U : Sh S)
    {b} (hb : ∀ p, U p → (A.stalk p).IsGE b)
    (h : ∀ i, (A.term i).ExactOn U) :
    (A.intoCochains U).Qiso := by
  apply (A.cochainUnpack_qiso U).cancel_left
  rw [cochainUnpack_into]
  refine Cx.Tower.qiso_aug _ _ (b := b) ?_ (fun i => (A.term i).aug_injective U) ?_ ?_
  · exact fun n i hi => (Hom.id A).test_step_onSection (.id _) U .trivial i
      (fun p x => hb p x i hi) n
  · intro i
    rw [tower_d_f]
    exact (A.term i).exact_aug U
  · intro n i
    rw [tower_d_f, tower_d_f]
    exact h i n

lemma intoCochains_qiso (A : CxSh S) (hb : A.BoundedBelow) (U : Sh S)
    (h : ∀ i, (A.term i).ExactOn U) :
    (A.intoCochains U).Qiso := by
  obtain ⟨_,hb⟩ := hb
  exact A.intoCochains_qiso_local U (fun p _ => hb p) h

lemma intoRsections_qiso (A : CxSh S) (hb : A.BoundedBelow)
    (h : ∀ i, (A.term i).ExactOn (Sh.const S Unit)) :
    A.intoRsections.Qiso :=
  A.intoCochains_qiso hb _ h

lemma god_intoCochains_qiso (A : CxSh S) (h : A.BoundedBelow) (U : Sh S) :
    (A.god.intoCochains U).Qiso :=
  A.god.intoCochains_qiso h.god U fun i => (A.skySplit_god i).exactOn U

lemma god_intoRsections_qiso (A : CxSh S) (h : A.BoundedBelow) :
    A.god.intoRsections.Qiso :=
  A.god_intoCochains_qiso h _

end CxSh

namespace Geom

variable (f : Geom S T) {A : CxSh S}

lemma pushToR_qiso_of_often
    (h : ∀ q, Site.OftenChart q fun U => (A.intoCochains (f.overSh U)).Qiso) :
    (f.pushToR A).Qiso :=
  fun q i => A.augment.test_H_push_of_often (.id _) f .bij q i ((h q).mono fun _ d => d i)

lemma pushToR_qiso (h : ∀ U, (A.intoCochains (f.overSh U)).Qiso) :
    (f.pushToR A).Qiso :=
  A.augment.qiso_push f h

lemma pushToR_qiso_of_exactOn (hb : A.BoundedBelow)
    (h : ∀ U i, (A.term i).ExactOn (f.overSh U)) :
    (f.pushToR A).Qiso :=
  f.pushToR_qiso fun U => A.intoCochains_qiso hb _ (h U)

lemma Rpush_intoCochains_qiso (h : A.BoundedBelow) (U : Sh T) :
    ((f.Rpush A).intoCochains U).Qiso :=
  (f.Rpush A).intoCochains_qiso (h.Rpush f) U fun i => (A.skySplit_Rpush f i).exactOn U

lemma lerayOn_qiso (h : A.BoundedBelow) (U : Sh T) :
    (f.lerayOn A U).Qiso :=
  (f.Rpush_intoCochains_qiso h U).comp (f.sectionsPush_qiso A.god U)

lemma leray_qiso (h : A.BoundedBelow) : (f.leray A).Qiso :=
  (f.Rpush_intoCochains_qiso h _).comp (f.globalToPush_qiso A.god)

lemma Rcounit_rg_qiso (h : A.BoundedBelow) : (f.Rcounit A).rg.Qiso :=
  (f.leray_qiso h).cancel_right (by rw [rg_Rcounit_leray]; exact A.god_intoRsections_qiso h)

variable {R : Site} (g : Geom T R)

lemma composePush_bijective (A : CxSh S) (p i) :
    Function.Bijective (((f.composePush g A).app p).f i) :=
  Function.bijective_iff_has_inverse.mpr ⟨((f.composePushInv g A).app p).f i,
    fun x => congrArg (fun u => (u.app p).f i x) (f.composePushInv_comp g A),
    fun x => congrArg (fun u => (u.app p).f i x) (f.composePush_comp_inv g A)⟩

lemma composePush_qiso (A : CxSh S) : (f.composePush g A).Qiso :=
  fun p => Cx.Hom.qiso_of_bijective _ (f.composePush_bijective g A p)

lemma composeR_qiso (h : A.BoundedBelow) : (f.composeR g A).Qiso :=
  (g.pushToR_qiso (fun _ => f.Rpush_intoCochains_qiso h _)).comp (f.composePush_qiso g A.god)

end Geom

namespace CxSh

lemma augment_onCochains_H (A : CxSh S) (h : A.BoundedBelow) (U : Sh S) (i) :
    (A.augment.onCochains U).H i = (A.god.intoCochains U).H i := by
  have w (x : (A.god.cochains U).H i) :
      (A.augment.god.onCochains U).H i x = (A.god.augment.onCochains U).H i x := by
    obtain ⟨x,rfl⟩ := ((A.augment_qiso h).onCochains U i).2 x
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply (g := _) (f := (A.augment.onCochains U).H i),
        ← Cx.Hom.comp_H, ← Cx.Hom.comp_H, ← Hom.onCochains_comp, ← Hom.onCochains_comp,
        ← A.augment.augment]
  ext x
  apply (A.god.god_intoCochains_qiso h.god U i).1

  have nat (u : A.god.Hom A.god.god) :
      (A.god.god.intoCochains U).H i ((u.onSection U).H i x) =
        (u.onCochains U).H i ((A.god.intoCochains U).H i x) := by
    simpa using Cx.Hom.congr_H (u.intoCochains U) x
  exact (nat A.augment.god).trans ((w _).trans (nat A.god.augment).symm)

lemma augment_rg_H (A : CxSh S) (h : A.BoundedBelow) (i) :
    A.augment.rg.H i = A.god.intoRsections.H i :=
  A.augment_onCochains_H h _ _

end CxSh

namespace Geom

variable (f : Geom S T) {A : CxSh S}

lemma leray_Radjoint_H (h : A.BoundedBelow) {B : CxSh T}
    (u : B.Arrow A) (hu : u.base = f) (i x) :
    (f.leray A).H i (u.rg.H i x) =
      (f.Radjoint u hu).rg.H i x := by
  apply (f.Rcounit_rg_qiso h i).1
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, rg_Rcounit_leray, ← A.augment_rg_H h,
      ← AddMonoidHom.comp_apply ((f.Rcounit A).rg.H i), ← Cx.Hom.comp_H,
      ← CxSh.Hom.rg_arrow (f.Radjoint u hu), ← CxSh.Arrow.rg_comp, Rcounit_Radjoint,
      CxSh.Arrow.rg_comp, CxSh.Hom.rg_arrow, Cx.Hom.comp_H, AddMonoidHom.comp_apply]

end Geom
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.AbExactOn
section

/-!
# Acyclicity and column exactness

Bridge between `AbSh.AcyclicOn` and `ExactOn`, and immediate consequences.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function

variable {S : Site} {T : Site}

namespace CxSh.AsSingle
variable {X : CxSh S} {m i : ℤ} {A : AbSh S}
variable (a : X.AsSingle m A)

lemma bdry_iff (U : Sh S) (n : ℕ) (h : ((n+1 : ℕ) : ℤ) + m = i)
    (x : (X.cochains U).E i) :
    (X.cochains U).Bdry x ↔ ∃ y, A.δ U n y = a.col U (n+1) h x := by
  have g : (n : ℤ) + m + 1 = i := by omega
  rw [Cx.bdry_iff g]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_, (a.col_d n rfl g y).symm⟩
  · rintro ⟨y,e⟩
    obtain ⟨y,rfl⟩ := (a.col U n rfl).surjective y
    exact ⟨y,(a.col U (n+1) h).injective ((a.col_d n rfl g y).trans e)⟩

include a in
lemma vanishes_iff (U : Sh S) (n : ℕ) (h : ((n+1 : ℕ) : ℤ) + m = i) :
    Subsingleton ((X.cochains U).H i) ↔ Exact (A.δ U n) (A.δ U (n+1)) := by
  rw [Cx.exact_iff]
  constructor
  · intro hvan y
    constructor
    · obtain ⟨x,rfl⟩ := (a.col U (n+1) h).surjective y
      exact fun hx => (a.bdry_iff U n h x).mp (hvan x ((a.cycle_iff _ h x).mpr hx))
    · rintro ⟨z,rfl⟩
      exact A.δ_δ ..
  · exact fun he x hx => (a.bdry_iff U n h x).mpr ((he _).mp ((a.cycle_iff _ h x).mp hx))

end CxSh.AsSingle
namespace AbSh

lemma acyclicOn_iff_exactOn (A : AbSh S) (U : Sh S) :
    A.AcyclicOn U ↔ A.ExactOn U := by
  constructor
  · intro ha n
    exact ((A.asSingle 0).vanishes_iff U n (add_zero _)).mp (ha _ (by omega))
  · intro he i hi
    exact ((A.asSingle 0).vanishes_iff U (i.toNat-1) (i := i) (by omega)).mpr (he _)

variable {A : AbSh S} {U : Sh S}

lemma AcyclicOn.exactOn (h : A.AcyclicOn U) : A.ExactOn U :=
  (acyclicOn_iff_exactOn A U).mp h

lemma ExactOn.acyclicOn (h : A.ExactOn U) : A.AcyclicOn U :=
  (acyclicOn_iff_exactOn A U).mpr h

lemma SkySplit.acyclicOn (h : A.SkySplit) (U : Sh S) : A.AcyclicOn U :=
  (h.exactOn U).acyclicOn

lemma SkySplit.acyclic (h : A.SkySplit) : A.Acyclic :=
  h.acyclicOn _

end AbSh

lemma CxSh.intoCochains_qiso_of_acyclicOn (A : CxSh S) (hb : A.BoundedBelow)
    (U : Sh S) (h : ∀ i, (A.term i).AcyclicOn U) :
    (A.intoCochains U).Qiso :=
  A.intoCochains_qiso hb U (fun i => (h i).exactOn)

lemma CxSh.intoRsections_qiso_of_acyclic (A : CxSh S) (hb : A.BoundedBelow)
    (h : ∀ i, (A.term i).Acyclic) :
    A.intoRsections.Qiso :=
  A.intoCochains_qiso_of_acyclicOn hb _ h

lemma Geom.pushToR_qiso_of_acyclicOn (f : Geom S T) {A : CxSh S} (hb : A.BoundedBelow)
    (h : ∀ U i, (A.term i).AcyclicOn (f.overSh U)) :
    (f.pushToR A).Qiso :=
  f.pushToR_qiso_of_exactOn hb (fun U i => (h U i).exactOn)

end OAI.NumberTheory.Transcendence

end
end
end
