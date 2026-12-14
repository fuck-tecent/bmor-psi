import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part070AbSingle

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Topos.AbStep
section

/-!
# Abelian columns

`A.SectionsOn U` for `U : Sh S`; `A.step n` iterated sky; `A.Cell U n`
sections of step n; coboundary `A.δ`. We inherit step constructions
from complexes using the everywhere-`A`, d=0 complex `A.flatCx`.

Low discontinuous readout: `read0`, `read1`, `read2`, natural
isomorphisms under which the coboundaries become `δ0`, `δ1`.
(Deeper definitional equalities on iterated skies may be
extremely expensive; we derive the index-2 formula from
a recursive evaluation one outer sky layer at a time.)
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L] {σ : K →+* L}
variable {U : Sh S} {V : Sh T} {W : Sh R} {U' : Sh S} {U'' : Sh S}
variable {A : AbSh S} {B : AbSh T} {C : AbSh R} {A' : AbSh S} {A'' : AbSh S}

namespace AbSh

abbrev SectionsOn (A : AbSh S) (U : Sh S) := U.sheets.Hom A.sheets

lemma sectionsOn_ext {s t : A.SectionsOn U} (h : ∀ p x, s p x = t p x) : s = t :=
  Sheets.Hom.ext (funext fun p => funext (h p))

namespace Arrow

def onSection (f : A.Arrow B) (k : Sh.Piece f.base U V) :
    A.SectionsOn U →+ B.SectionsOn V where
  toFun s := ⟨fun p x => f.app p (s _ (k.app p x)),
    f.map.comp ((f.base.pull_map s.map).comp k.map)⟩
  map_zero' := sectionsOn_ext fun _ _ => map_zero _
  map_add' _ _ := sectionsOn_ext fun _ _ => map_add ..

lemma onSection_apply (f : A.Arrow B) (k : Sh.Piece f.base U V) (s p x) :
    f.onSection k s p x = f.app p (s _ (k.app p x)) := rfl

@[simp] lemma id_onSection :
    (id A).onSection (.id U) = .id _ := rfl

lemma comp_onSection (g : B.Arrow C) (f : A.Arrow B)
    (k : Sh.Piece f.base U V) (l : Sh.Piece g.base V W) :
    (g.comp f).onSection (k.trans l) = (g.onSection l).comp (f.onSection k) := rfl

lemma onSection_congr {f f' : A.Arrow B} {k : Sh.Piece f.base U V}
    {k' : Sh.Piece f'.base U V} (h : f = f')
    (hk : ∀ p (e : f.base p = f'.base p) x, e ▸ k.app p x = k'.app p x) :
    f.onSection k = f'.onSection k' := by
  cases h
  refine AddMonoidHom.ext fun s => sectionsOn_ext fun p x => ?_
  rw [onSection_apply, onSection_apply, ← hk p rfl]

lemma Semilinear.onSection [A.Scalar K] [B.Scalar L] {f : A.Arrow B}
    (h : f.Semilinear σ) (k : Sh.Piece f.base U V) (r : K) (s) :
    f.onSection k (r • s) = σ r • f.onSection k s :=
  sectionsOn_ext fun p _ => h p r _

lemma Linear.onSection [A.Scalar K] [B.Scalar K] {f : A.Arrow B}
    (h : f.Linear K) (k : Sh.Piece f.base U V) (r : K) (s) :
    f.onSection k (r • s) = r • f.onSection k s :=
  h.semi.onSection k r s

end Arrow

def res (A : AbSh S) (k : U'.Hom U) : A.SectionsOn U →+ A.SectionsOn U' :=
  (Arrow.id A).onSection (.ofHom k)

lemma res_apply (A : AbSh S) (k : U'.Hom U) (s p x) : A.res k s p x = s p (k p x) := rfl

@[simp] lemma res_id : A.res (U.sheets.id) = .id _ := rfl

lemma res_comp (A : AbSh S) (l : U'.Hom U) (k : U''.Hom U') :
    A.res (l.comp k) = (A.res k).comp (A.res l) := rfl

@[simp] lemma res_smul [A.Scalar K] (k : U'.Hom U) (r : K) (s) :
    A.res k (r • s) = r • A.res k s := rfl

namespace Hom

def onSection (f : A.Hom A') (U : Sh S) :
    A.SectionsOn U →+ A'.SectionsOn U :=
  f.arrow.onSection (.id U)

lemma onSection_apply (f : A.Hom A') (U : Sh S) (s p x) :
    f.onSection U s p x = f.app p (s p x) := rfl

@[simp] lemma id_onSection (U : Sh S) :
    (id A).onSection U = .id _ := rfl

lemma comp_onSection (g : A'.Hom A'') (f : A.Hom A') (U : Sh S) :
    (g.comp f).onSection U = (g.onSection U).comp (f.onSection U) := rfl

lemma res_onSection (f : A.Hom A') (k : U'.Hom U) :
    (A'.res k).comp (f.onSection U) = (f.onSection U').comp (A.res k) := rfl

lemma Semilinear.onSection [A.Scalar K] [A'.Scalar L] {f : A.Hom A'}
    (h : f.Semilinear σ) (U : Sh S) (r : K) (s) :
    f.onSection U (r • s) = σ r • f.onSection U s :=
  h.arrow.onSection _ _ _

lemma Linear.onSection [A.Scalar K] [A'.Scalar K] {f : A.Hom A'}
    (h : f.Linear K) (U : Sh S) (r : K) (s) :
    f.onSection U (r • s) = r • f.onSection U s :=
  h.arrow.onSection _ _ _

@[simp] lemma zero_onSection (U : Sh S) : (0 : A.Hom A').onSection U = 0 := rfl

lemma add_onSection (f g : A.Hom A') (U : Sh S) :
    (f + g).onSection U = f.onSection U + g.onSection U := rfl

end Hom
end AbSh

/-! ## Term lemmas -/

variable (i : ℤ)

namespace CxSh.Hom

variable {X : CxSh S} {Y : CxSh S} {Z : CxSh S}

lemma term_id : (id X).term i = .id _ := rfl
lemma term_comp (g : Y.Hom Z) (f : X.Hom Y) :
    (g.comp f).term i = (g.term i).comp (f.term i) := rfl
lemma term_arrow (f : X.Hom Y) : f.arrow.term i = (f.term i).arrow := rfl

lemma term_zero : (0 : X.Hom Y).term i = 0 := rfl
lemma term_add (f g : X.Hom Y) : (f+g).term i = f.term i + g.term i := rfl

lemma Semilinear.term [X.Scalar K] [Y.Scalar L] {f : X.Hom Y}
    (h : f.Semilinear σ) : (f.term i).Semilinear σ := fun p => h p i

lemma Linear.term [X.Scalar K] [Y.Scalar K] {f : X.Hom Y}
    (h : f.Linear K) : (f.term i).Linear K := fun p => h p i

lemma onSection_f (f : X.Hom Y) (U : Sh S) :
    (f.onSection U).f i = (f.term i).onSection U := rfl

end CxSh.Hom
namespace CxSh.Arrow

variable {X : CxSh S} {Y : CxSh T} {Z : CxSh R}

lemma term_id : (id X).term i = .id _ := rfl
lemma term_comp (g : Y.Arrow Z) (f : X.Arrow Y) :
    (g.comp f).term i = (g.term i).comp (f.term i) := rfl

lemma Semilinear.term [X.Scalar K] [Y.Scalar L] {f : X.Arrow Y}
    (h : f.Semilinear σ) : (f.term i).Semilinear σ := fun p => h p i

lemma Linear.term [X.Scalar K] [Y.Scalar K] {f : X.Arrow Y}
    (h : f.Linear K) : (f.term i).Linear K := fun p => h p i

lemma onSection_f (f : X.Arrow Y) (k : Sh.Piece f.base U V) :
    (f.onSection k).f i = (f.term i).onSection k := rfl

end CxSh.Arrow

namespace AbSh

/-! ## Iterated skies and cofaces -/

def flatCx (A : AbSh S) : CxSh S where
  stalk p := {
    E _ := A.stalk p
    d _ := 0
    d_d _ _ _ := rfl
  }
  sheets _ := A.sheets
  additive _ := A.additive
  d_map _ _ _ _ := A.sheets.good_zero _

instance [A.Scalar K] : A.flatCx.Scalar K where
  scalar p := {
    inst _ := inferInstanceAs (Module K (A.stalk p))
    d_smul _ r _ := (show r • (0 : A.stalk p) = 0 from smul_zero _).symm
  }
  map _ _ := A.sheets.map_scalar _

def Hom.flatCx (f : A.Hom A') : A.flatCx.Hom A'.flatCx where
  app p := {
    f _ := f.app p
    comm _ _ := (map_zero _).symm
  }
  map _ := f.map

def Arrow.flatCx (f : A.Arrow B) : A.flatCx.Arrow B.flatCx where
  base := f.base
  app p := {
    f _ := f.app p
    comm _ _ := (map_zero _).symm
  }
  map _ := f.map

def step (A : AbSh S) (n : ℕ) : AbSh S := (A.flatCx.step n).term 0

instance [A.Scalar K] (n : ℕ) : (A.step n).Scalar K :=
  inferInstanceAs (((A.flatCx.step n).term 0).Scalar K)

instance [A.Scalar K] : A.sky.Scalar K :=
  inferInstanceAs ((A.step 0).Scalar K)

lemma step_zero (A : AbSh S) : A.step 0 = A.sky := rfl

lemma step_succ (A : AbSh S) (n : ℕ) : A.step (n+1) = (A.step n).sky := rfl

def coface (A : AbSh S) {n : ℕ} (a : Fin (n+2)) :
    (A.step n).Hom (A.step (n+1)) := (A.flatCx.coface a).term 0

lemma coface_zero (A : AbSh S) {n : ℕ} :
    A.coface (0 : Fin (n+2)) = (A.step n).coact := by
  cases n <;> rfl

lemma coface_one (A : AbSh S) : A.coface (1 : Fin 2) = A.coact.sky := rfl

lemma coface_succ (A : AbSh S) {n : ℕ} (a : Fin (n+2)) :
    A.coface a.succ = (A.coface a).sky := rfl

lemma coface_linear [A.Scalar K] {n : ℕ} (a : Fin (n+2)) : (A.coface a).Linear K :=
  (A.flatCx.coface_linear a).term 0

lemma coact_linear [A.Scalar K] : A.coact.Linear K :=
  A.flatCx.coact_linear.term 0

namespace Arrow

def step (f : A.Arrow B) (n : ℕ) : (A.step n).Arrow (B.step n) :=
  (f.flatCx.step n).term 0

lemma step_zero_col (f : A.Arrow B) : f.step 0 = f.sky := rfl

lemma step_succ (f : A.Arrow B) (n : ℕ) :
    f.step (n+1) = (f.step n).sky := rfl

lemma step_id (n : ℕ) : (id A).step n = .id _ :=
  congrArg (fun f => f.term 0) (CxSh.Arrow.step_id (A := A.flatCx) n)

lemma step_comp (g : B.Arrow C) (f : A.Arrow B) (n : ℕ) :
    (g.comp f).step n = (g.step n).comp (f.step n) :=
  congrArg (fun f => f.term 0) (g.flatCx.step_comp f.flatCx n)

lemma coface (f : A.Arrow B) {n : ℕ} (a : Fin (n+2)) :
    (B.coface a).arrow.comp (f.step n) =
      (f.step (n+1)).comp (A.coface a).arrow :=
  congrArg (fun f => f.term 0) (f.flatCx.coface a)

lemma Semilinear.step [A.Scalar K] [B.Scalar L] {f : A.Arrow B}
    (h : f.Semilinear σ) (n : ℕ) : (f.step n).Semilinear σ :=
  ((show f.flatCx.Semilinear σ from fun p _ => h p).step n).term 0

lemma Linear.step [A.Scalar K] [B.Scalar K] {f : A.Arrow B}
    (h : f.Linear K) (n : ℕ) : (f.step n).Linear K :=
  h.semi.step n

end Arrow

namespace Hom

def step (f : A.Hom A') (n : ℕ) : (A.step n).Hom (A'.step n) :=
  (f.flatCx.step n).term 0

lemma step_zero_col (f : A.Hom A') : f.step 0 = f.sky := rfl

lemma step_succ (f : A.Hom A') (n : ℕ) :
    f.step (n+1) = (f.step n).sky := rfl

lemma step_id (n : ℕ) : (id A).step n = .id _ :=
  congrArg (fun f => f.term 0) (CxSh.Hom.step_id (A := A.flatCx) n)

lemma step_comp (g : A'.Hom A'') (f : A.Hom A') (n : ℕ) :
    (g.comp f).step n = (g.step n).comp (f.step n) :=
  congrArg (fun f => f.term 0) (g.flatCx.step_comp f.flatCx n)

lemma coface (f : A.Hom A') {n : ℕ} (a : Fin (n+2)) :
    (A'.coface a).comp (f.step n) =
      (f.step (n+1)).comp (A.coface a) :=
  congrArg (fun f => f.term 0) (f.flatCx.coface a)

lemma Semilinear.step [A.Scalar K] [A'.Scalar L] {f : A.Hom A'}
    (h : f.Semilinear σ) (n : ℕ) : (f.step n).Semilinear σ :=
  ((show f.flatCx.Semilinear σ from fun p _ => h p).step n).term 0

lemma Linear.step [A.Scalar K] [A'.Scalar K] {f : A.Hom A'}
    (h : f.Linear K) (n : ℕ) : (f.step n).Linear K :=
  h.semi.step n

end Hom

lemma Hom.arrow_step (f : A.Hom A') (n : ℕ) :
    (f.step n).arrow = f.arrow.step n :=
  congrArg (fun f => f.term 0) (f.flatCx.arrow_step n)

lemma Hom.step_zero (n : ℕ) : (0 : A.Hom A').step n = 0 :=
  congrArg (fun f => f.term 0) (CxSh.Hom.step_zero (A := A.flatCx) (B := A'.flatCx) n)

lemma Hom.step_add (f g : A.Hom A') (n : ℕ) :
    (f+g).step n = f.step n + g.step n :=
  congrArg (fun f => f.term 0) (f.flatCx.step_add g.flatCx n)

end AbSh
namespace CxSh

variable {X : CxSh S}

lemma term_step (X : CxSh S) (n : ℕ) : (X.step n).term i = (X.term i).step n := rfl
lemma term_coact (X : CxSh S) : X.coact.term i = (X.term i).coact := rfl

lemma Hom.term_step {Y : CxSh S} (f : X.Hom Y) (n : ℕ) :
    (f.step n).term i = (f.term i).step n := rfl

lemma Arrow.term_step {Y : CxSh T} (f : X.Arrow Y) (n : ℕ) :
    (f.step n).term i = (f.term i).step n := rfl

lemma term_coface (X : CxSh S) {n : ℕ} (a : Fin (n+2)) :
    (X.coface a).term i = (X.term i).coface a := by
  induction n with
  | zero =>
    cases a using Fin.cases with
    | zero => rfl
    | succ a => rfl
  | succ n ih =>
    cases a using Fin.cases with
    | zero => rfl
    | succ a => exact congrArg AbSh.Hom.sky (ih a)

end CxSh

/-! ## The abelian cochain terms and differentials -/

namespace AbSh
open Cx.Semi

abbrev Cell (A : AbSh S) (U : Sh S) (n : ℕ) := (A.step n).SectionsOn U

def δ (A : AbSh S) (U : Sh S) (n : ℕ) : A.Cell U n →+ A.Cell U (n+1) :=
  alt (fun a => (A.coface a).onSection U)

lemma δ_apply (A : AbSh S) (U : Sh S) (n : ℕ) (s) :
    A.δ U n s = alt (fun a => (A.coface a).onSection U s) :=
  alt_apply _ s

end AbSh

lemma CxSh.tower_d_f (X : CxSh S) (U : Sh S) (n : ℕ) :
    ((X.cosimp.sec U).tower.d n).f i = (X.term i).δ U n := by
  rw [Cx.Semi.tower_d, Cx.Semi.alt_f]
  exact Cx.Semi.alt_congr fun a =>
    congrArg (fun f => f.onSection U) (X.term_coface i a)

namespace AbSh
open Cx.Semi

lemma δ_flatCx (A : AbSh S) (U : Sh S) (n : ℕ) :
    A.δ U n = ((A.flatCx.cosimp.sec U).tower.d n).f 0 :=
  (A.flatCx.tower_d_f 0 U n).symm

@[simp] lemma δ_δ (A : AbSh S) (U : Sh S) (n : ℕ) (s) :
    A.δ U (n+1) (A.δ U n s) = 0 := by
  rw [δ_flatCx, δ_flatCx]
  exact Cx.Tower.d_d_f _ _ _

@[simp] lemma δ_smul [A.Scalar K] (U : Sh S) (n : ℕ) (r : K) (s) :
    A.δ U n (r • s) = r • A.δ U n s := by
  rw [δ_flatCx]
  exact Cx.Tower.d_f_smul _ _ _

namespace Arrow

def cell (f : A.Arrow B) (k : Sh.Piece f.base U V) (n : ℕ) :
    A.Cell U n →+ B.Cell V n :=
  (f.step n).onSection k

lemma δ_cell (f : A.Arrow B) (k : Sh.Piece f.base U V) (n : ℕ) (s) :
    B.δ V n (f.cell k n s) = f.cell k (n+1) (A.δ U n s) := by
  rw [δ_flatCx, δ_flatCx]
  exact (f.flatCx.cosimp.sec k).tower.comm_f n s

lemma cell_congr {f f' : A.Arrow B} {k : Sh.Piece f.base U V}
    {k' : Sh.Piece f'.base U V} (h : f = f')
    (hk : ∀ p (e : f.base p = f'.base p) x, e ▸ k.app p x = k'.app p x) (n : ℕ) :
    f.cell k n = f'.cell k' n :=
  onSection_congr (congrArg (fun f => f.step n) h) hk

@[simp] lemma id_cell (n : ℕ) : (id A).cell (.id U) n = .id _ :=
  onSection_congr (f := (id A).step n) (f' := id _) (k := .id U) (k' := .id U)
    (step_id n) fun _ _ _ => rfl

lemma comp_cell (g : B.Arrow C) (f : A.Arrow B)
    (k : Sh.Piece f.base U V) (l : Sh.Piece g.base V W) (n : ℕ) :
    (g.comp f).cell (k.trans l) n = (g.cell l n).comp (f.cell k n) :=
  onSection_congr (f := (g.comp f).step n) (f' := (g.step n).comp (f.step n))
    (k := k.trans l) (k' := k.trans l) (step_comp _ _ _) fun _ _ _ => rfl

lemma Semilinear.cell [A.Scalar K] [B.Scalar L] {f : A.Arrow B}
    (h : f.Semilinear σ) (k : Sh.Piece f.base U V) (n : ℕ) (r : K) (s) :
    f.cell k n (r • s) = σ r • f.cell k n s :=
  (h.step n).onSection k r s

lemma Linear.cell [A.Scalar K] [B.Scalar K] {f : A.Arrow B}
    (h : f.Linear K) (k : Sh.Piece f.base U V) (n : ℕ) (r : K) (s) :
    f.cell k n (r • s) = r • f.cell k n s :=
  h.semi.cell k n r s

lemma id_cell_ofHom (k : U'.Hom U) (n : ℕ) :
    (id A).cell (.ofHom k) n = (A.step n).res k :=
  onSection_congr (f := (id A).step n) (f' := id _) (k := .ofHom k) (k' := .ofHom k)
    (step_id n) fun _ _ _ => rfl

end Arrow

lemma δ_res (A : AbSh S) (k : U'.Hom U) (n : ℕ) (s) :
    A.δ U' n ((A.step n).res k s) = (A.step (n+1)).res k (A.δ U n s) := by
  erw [← Arrow.id_cell_ofHom, ← Arrow.id_cell_ofHom, Arrow.δ_cell]

namespace Hom

def cell (f : A.Hom A') (U : Sh S) (n : ℕ) : A.Cell U n →+ A'.Cell U n :=
  (f.step n).onSection U

lemma arrow_cell (f : A.Hom A') (U : Sh S) (n : ℕ) :
    f.arrow.cell (.id U) n = f.cell U n :=
  Arrow.onSection_congr (f := f.arrow.step n) (f' := (f.step n).arrow)
    (k := .id U) (k' := .id U) (f.arrow_step n).symm fun _ _ _ => rfl

lemma δ_cell (f : A.Hom A') (U : Sh S) (n : ℕ) (s) :
    A'.δ U n (f.cell U n s) = f.cell U (n+1) (A.δ U n s) := by
  erw [← arrow_cell, ← arrow_cell, Arrow.δ_cell]

@[simp] lemma id_cell (U : Sh S) (n : ℕ) : (id A).cell U n = .id _ := by
  rw [cell, step_id, id_onSection]

lemma comp_cell (g : A'.Hom A'') (f : A.Hom A') (U : Sh S) (n : ℕ) :
    (g.comp f).cell U n = (g.cell U n).comp (f.cell U n) := by
  rw [cell, cell, cell, step_comp, comp_onSection]

@[simp] lemma zero_cell (U : Sh S) (n : ℕ) : (0 : A.Hom A').cell U n = 0 := by
  rw [cell, step_zero, zero_onSection]

lemma add_cell (f g : A.Hom A') (U : Sh S) (n : ℕ) :
    (f+g).cell U n = f.cell U n + g.cell U n := by
  rw [cell, cell, cell, step_add, add_onSection]

lemma Semilinear.cell [A.Scalar K] [A'.Scalar L] {f : A.Hom A'}
    (h : f.Semilinear σ) (U : Sh S) (n : ℕ) (r : K) (s) :
    f.cell U n (r • s) = σ r • f.cell U n s :=
  (h.step n).onSection U r s

lemma Linear.cell [A.Scalar K] [A'.Scalar K] {f : A.Hom A'}
    (h : f.Linear K) (U : Sh S) (n : ℕ) (r : K) (s) :
    f.cell U n (r • s) = r • f.cell U n s :=
  h.semi.cell U n r s

lemma res_cell (f : A.Hom A') (k : U'.Hom U) (n : ℕ) (s) :
    (A'.step n).res k (f.cell U n s) = f.cell U' n ((A.step n).res k s) := rfl

end Hom

lemma Arrow.square_cell {B' : AbSh T} {f : A.Arrow B} {g : A'.Arrow B'}
    {a : A.Hom A'} {b : B.Hom B'} (h : b.arrow.comp f = g.comp a.arrow)
    {k : Sh.Piece f.base U V} {l : Sh.Piece g.base U V}
    (hk : ∀ p (e : f.base p = g.base p) x, e ▸ k.app p x = l.app p x) (n : ℕ) (s) :
    b.cell V n (f.cell k n s) = g.cell l n (a.cell U n s) := by
  have e := cell_congr (f := b.arrow.comp f) (f' := g.comp a.arrow)
    (k := k.trans (.id _)) (k' := (Sh.Piece.id _).trans l) h hk n
  erw [comp_cell, comp_cell, Hom.arrow_cell, Hom.arrow_cell] at e
  exact DFunLike.congr_fun e s

lemma cell_subsingleton (A : AbSh S) (h : ∀ p, Subsingleton (A.stalk p))
    (U : Sh S) (n : ℕ) : Subsingleton (A.Cell U n) := by
  have hz : Hom.id A = 0 := by
    apply AbSh.Hom.ext; funext p; apply AddMonoidHom.ext; intro x
    exact (h p).allEq ..
  have H (x : A.Cell U n) : x = 0 := by
    change AddMonoidHom.id _ x = 0
    rw [← Hom.id_cell, hz, Hom.zero_cell]
    rfl
  exact ⟨fun x y => (H x).trans (H y).symm⟩

/-! ### Extract and augmentation -/

def extractSky (A : AbSh S) (U : Sh S) :
    A.sky.SectionsOn U →+ (∀ p, U p → A.stalk p) where
  toFun s p x := Site.G.extractAddHom (s p x)
  map_zero' := funext fun _ => funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => funext fun _ => map_add ..

lemma extractSky_bijective (A : AbSh S) (U : Sh S) : Bijective (A.extractSky U) :=
  (Site.G.skyEquiv U.sheets _).bijective

lemma extractSky_coact (A : AbSh S) (U : Sh S) (s) :
    A.extractSky U (A.coact.onSection U s) = s.app :=
  funext fun p => funext fun _ => A.sheets.extract_coact p _

lemma Hom.extractSky (f : A.Hom A') (U : Sh S) (s) :
    A'.extractSky U (f.sky.onSection U s) =
      fun p x => f.app p (A.extractSky U s p x) :=
  funext fun p => funext fun x => Site.G.extract_map (fun _ => f.app _) (s p x)

lemma Arrow.extractSky (f : A.Arrow B) (k : Sh.Piece f.base U V) (s) :
    B.extractSky V (f.sky.onSection k s) =
      fun p x => f.app p (A.extractSky U s _ (k.app p x)) :=
  funext fun p => funext fun x =>
    f.base.extract_gOver (A := fun p => A.stalk p) (fun q => f.app q) (s _ (k.app p x))

def aug (A : AbSh S) (U : Sh S) : A.SectionsOn U →+ A.Cell U 0 :=
  A.coact.onSection U

lemma aug_injective (A : AbSh S) (U : Sh S) : Injective (A.aug U) :=
  fun _ _ e => Sheets.Hom.ext <| by
    rw [← extractSky_coact, ← extractSky_coact]
    exact congrArg _ e

@[simp] lemma aug_smul [A.Scalar K] (U : Sh S) (r : K) (s) :
    A.aug U (r • s) = r • A.aug U s :=
  A.coact_linear.onSection U r s

lemma Arrow.cell_aug (f : A.Arrow B) (k : Sh.Piece f.base U V) (s) :
    f.cell k 0 (A.aug U s) = B.aug V (f.onSection k s) :=
  sectionsOn_ext fun p _ => (f.coact_app p _).symm

lemma Hom.cell_aug (f : A.Hom A') (U : Sh S) (s) :
    f.cell U 0 (A.aug U s) = A'.aug U (f.onSection U s) :=
  sectionsOn_ext fun p _ => (f.map.coact p _).symm

lemma res_aug (A : AbSh S) (k : U'.Hom U) (s) :
    (A.step 0).res k (A.aug U s) = A.aug U' (A.res k s) := rfl

lemma δ_col_zero (A : AbSh S) (U : Sh S) (s) :
    A.δ U 0 s = A.sky.coact.onSection U s - A.coact.sky.onSection U s := by
  rw [δ_apply, alt_succ, alt_succ, alt_nil, sub_zero]
  rfl

@[simp] lemma δ_aug (A : AbSh S) (U : Sh S) (s) : A.δ U 0 (A.aug U s) = 0 := by
  erw [δ_col_zero, sub_eq_zero]
  exact (A.coact.cell_aug U s).symm

lemma exact_aug (A : AbSh S) (U : Sh S) : Exact (A.aug U) (A.δ U 0) := by
  intro s
  constructor
  · intro h
    erw [δ_col_zero, sub_eq_zero] at h
    replace h := congrArg (A.sky.extractSky U) h
    erw [extractSky_coact, Hom.extractSky] at h
    refine ⟨⟨A.extractSky U s, ?_⟩, Sheets.Hom.ext h.symm⟩
    intro _ _ ht
    refine A.coact.map.reflect
      (fun p => LeftInverse.injective (A.sheets.extract_coact p)) ?_
    exact (s.map ht).congr fun p _ => congrFun (congrFun h p) _
  · rintro ⟨t,rfl⟩
    exact δ_aug ..

/-! ### Global extraction to discontinuous cochains -/

def extract (A : AbSh S) : A.sky.SectionsOn (Sh.const S Unit) →+ A.D0 where
  toFun s p := A.extractSky (Sh.const S Unit) s p ()
  map_zero' := by simp; rfl
  map_add' _ _ := by simp; rfl

lemma extract_bijective (A : AbSh S) : Bijective A.extract := by
  constructor
  · intro s t e
    exact (A.extractSky_bijective (Sh.const S Unit)).1 <| funext fun p => funext fun _ => congrFun e p
  · intro x
    obtain ⟨s,e⟩ := (A.extractSky_bijective (Sh.const S Unit)).2 (fun p _ => x p)
    exact ⟨s,funext fun p => congrFun (congrFun e p) ()⟩

lemma extract_aug (A : AbSh S) (s : A.SectionsOn (Sh.const S Unit)) :
    A.extract (A.aug (Sh.const S Unit) s) = fun p => s p () :=
  funext fun p => congrFun (congrFun (A.extractSky_coact (Sh.const S Unit) s) p) ()

lemma global_extract (A : AbSh S) (s : A.sky.SectionsOn (Sh.const S Unit)) :
    Site.G.global (A.extract s) = fun p => s p () := by
  let t : A.sky.SectionsOn (Sh.const S Unit) := A.sky.sheets.mkGlobal _
    (Site.G.sheets_global (A.extract s))
  have e : t = s := A.extract_bijective.1 <| funext <| Site.G.extract_global _
  exact congrArg (fun x : A.sky.SectionsOn (Sh.const S Unit) => fun p => x p ()) e

lemma Arrow.extract (f : A.Arrow B) (s) :
    B.extract (f.sky.onSection (.unit _ _) s) = f.d0 (A.extract s) :=
  funext fun p => congrFun (congrFun (f.extractSky (.unit _ (Sh.const T Unit)) s) p) ()

lemma Hom.extract (f : A.Hom A') (s) :
    A'.extract (f.sky.onSection (Sh.const S Unit) s) = f.d0 (A.extract s) :=
  funext fun p => congrFun (congrFun (f.extractSky (Sh.const S Unit) s) p) ()

def read0 (A : AbSh S) : A.Cell (Sh.const S Unit) 0 →+ A.D0 := A.extract

def readNext (A : AbSh S) (n : ℕ) : A.Cell (Sh.const S Unit) (n+1) →+ (A.step n).D0 :=
  (A.step n).extract

lemma readNext_bijective (A : AbSh S) (n : ℕ) : Bijective (A.readNext n) :=
  (A.step n).extract_bijective

def read1 (A : AbSh S) : A.Cell (Sh.const S Unit) 1 →+ A.D1 := A.readNext 0
def read2 (A : AbSh S) : A.Cell (Sh.const S Unit) 2 →+ A.D2 := A.readNext 1

lemma read0_bijective (A : AbSh S) : Bijective A.read0 := A.extract_bijective
lemma read1_bijective (A : AbSh S) : Bijective A.read1 := A.readNext_bijective 0
lemma read2_bijective (A : AbSh S) : Bijective A.read2 := A.readNext_bijective 1

lemma read0_aug (A : AbSh S) (s : A.SectionsOn (Sh.const S Unit)) :
    A.read0 (A.aug _ s) = fun p => s p () :=
  A.extract_aug s

lemma read1_δ (A : AbSh S) (s) :
    A.read1 (A.δ _ 0 s) = A.δ0 (A.read0 s) := by
  rw [δ_col_zero]
  change A.sky.extract
     (@Sub.sub (A.sky.sky.SectionsOn (Sh.const S Unit)) inferInstance
       (A.sky.aug _ s) (A.coact.sky.onSection _ s)) =
    @Sub.sub A.sky.D0 inferInstance (Site.G.global (A.extract s)) (A.coact.d0 (A.extract s))
  erw [map_sub, extract_aug, Hom.extract, global_extract]
  rfl

lemma readNext_δ (A : AbSh S) (n : ℕ) (s) :
    A.readNext (n+1) (A.δ _ (n+1) s) =
      @Sub.sub (A.step (n + 1)).D0 inferInstance (Site.G.global (A.readNext n s))
        (alt (fun a => (A.coface a).d0 (A.readNext n s))) := by
  rw [δ_apply, alt_succ, coface_zero, map_sub, map_alt]
  refine congrArg₂ (· - ·) ?_ (alt_congr fun a => ?_)
  · exact ((A.step (n+1)).extract_aug s).trans ((A.step n).global_extract s).symm
  · rw [coface_succ]
    exact (A.coface a).extract s

lemma read2_δ (A : AbSh S) (s) :
    A.read2 (A.δ _ 1 s) = A.δ1 (A.read1 s) := by
  erw [read2, readNext_δ, alt_succ, alt_succ, alt_nil, sub_zero, coface_zero,
    show (0 : Fin 1).succ = 1 from rfl, coface_one]
  let u := A.read1 s
  let x : A.D2 := Site.G.global u
  let y : A.D2 := A.sky.coact.d0 u
  let z : A.D2 := A.coact.sky.d0 u
  change x - (y - z) = A.δ1 u
  exact (sub_sub_eq_add_sub x y z).trans ((add_sub_right_comm x z y).trans rfl)

namespace Arrow

lemma readNext_cell (f : A.Arrow B) (n : ℕ) (s) :
    B.readNext n (f.cell (.unit _ _) (n+1) s) = (f.step n).d0 (A.readNext n s) :=
  (f.step n).extract s

lemma read0_cell (f : A.Arrow B) (s) :
    B.read0 (f.cell (.unit _ _) 0 s) = f.d0 (A.read0 s) :=
  f.extract s

lemma read1_cell (f : A.Arrow B) (s) :
    B.read1 (f.cell (.unit _ _) 1 s) = f.d1 (A.read1 s) :=
  f.readNext_cell 0 s

lemma read2_cell (f : A.Arrow B) (s) :
    B.read2 (f.cell (.unit _ _) 2 s) = f.d2 (A.read2 s) :=
  f.readNext_cell 1 s

end Arrow

namespace Hom

lemma readNext_cell (f : A.Hom A') (n : ℕ) (s) :
    A'.readNext n (f.cell (Sh.const S Unit) (n+1) s) = (f.step n).d0 (A.readNext n s) :=
  (f.step n).extract s

lemma read0_cell (f : A.Hom A') (s) :
    A'.read0 (f.cell (Sh.const S Unit) 0 s) = f.d0 (A.read0 s) :=
  f.extract s

lemma read1_cell (f : A.Hom A') (s) :
    A'.read1 (f.cell (Sh.const S Unit) 1 s) = f.d1 (A.read1 s) :=
  f.readNext_cell 0 s

lemma read2_cell (f : A.Hom A') (s) :
    A'.read2 (f.cell (Sh.const S Unit) 2 s) = f.d2 (A.read2 s) :=
  f.readNext_cell 1 s

end Hom

end AbSh
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.GodColumns
section

/-!
# Projections of Godement hypercochains

A total cochain of degree i is specified independently in each column
n, by an abelian Cell of the n-th step applied to the (i−n)-th term.
This file gives the API (including reindexed differential with signs)
and draws consequences at the left edge for bounded-below input.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh
open Function (Injective Surjective Bijective)
open Cx.Tower (eval vdeg)

variable {S : Site} {T : Site} {K : Type*} [Ring K]
variable (A : CxSh S) (U : Sh S) {U' : Sh S}
variable {i j k : ℤ}

def projCol (n : ℕ) (h : n + j = i) :
    (A.cochains U).E i →+ (A.term j).Cell U n :=
  ((((A.step n).sectionCx U).reindex (i := vdeg i n) (by unfold vdeg; omega : vdeg i n = j)).comp
    (eval n)).comp ((A.cochainUnpack U).f i)

lemma projCol_apply (n : ℕ) (h : n + j = i) (x) :
    A.projCol U n h x = ((A.step n).sectionCx U).reindex
      (by unfold vdeg; omega : vdeg i n = j) (eval n ((A.cochainUnpack U).f i x)) := rfl

lemma projCol_ext {x y : (A.cochains U).E i}
    (h : ∀ (n : ℕ) (j : ℤ) (e : n + j = i),
      A.projCol U n e x = A.projCol U n e y) : x = y :=
  (A.cochainUnpack_bijective U i).1 (Cx.Tower.tot_ext fun n =>
    h n (vdeg i n) (by unfold vdeg; omega))

lemma exists_projCol (f : ∀ (n : ℕ) (j : ℤ), n + j = i → (A.term j).Cell U n) :
    ∃ x : (A.cochains U).E i, ∀ (n : ℕ) (j : ℤ) (e : n + j = i),
      A.projCol U n e x = f n j e := by
  obtain ⟨x,hx⟩ := (A.cochainUnpack_bijective U i).2 (Cx.Tower.pack _
    (fun n => f n (vdeg i n) (by unfold vdeg; omega)))
  refine ⟨x,fun n j e => ?_⟩
  obtain rfl : j = vdeg i n := by unfold vdeg; omega
  erw [projCol_apply, hx, Cx.Tower.eval_pack, Cx.reindex_refl]

def inclCol (n : ℕ) (h : n + j = i) :
    (A.term j).Cell U n →+ (A.cochains U).E i :=
  ((A.cochainPack U).f i).comp ((A.cosimp.sec U).tower.entry n (by unfold vdeg; omega : j = vdeg i n))

@[simp] lemma projCol_inclCol (n : ℕ) (h : n + j = i) (y) :
    A.projCol U n h (A.inclCol U n h y) = y := by
  erw [projCol_apply, inclCol, AddMonoidHom.comp_apply, cochainUnpack_pack,
    Cx.Tower.eval_entry, Cx.reindex_reindex, Cx.reindex_refl]

lemma projCol_inclCol_ne {m n : ℕ} (hne : m ≠ n) (g : m + k = i) (h : n + j = i) (y) :
    A.projCol U m g (A.inclCol U n h y) = 0 := by
  erw [projCol_apply, inclCol, AddMonoidHom.comp_apply, cochainUnpack_pack,
    Cx.Tower.eval_entry_ne hne, map_zero]
  rfl
lemma projCol_surjective (n : ℕ) (h : n + j = i) : Surjective (A.projCol U n h) :=
  fun y => ⟨_,A.projCol_inclCol U n h y⟩

@[simp] lemma projCol_smul [A.Scalar K] (n : ℕ) (h : n + j = i) (r : K) (x) :
    A.projCol U n h (r • x) = r • A.projCol U n h x := by
  rw [projCol_apply, cochainUnpack_linear, Cx.Tower.eval_smul, Cx.reindex_smul]
  rfl

@[simp] lemma projCol_reindex (n : ℕ) (g : n + j = i) (h : k = i) (x) :
    A.projCol U n g ((A.cochains U).reindex h x) = A.projCol U n (g.trans h.symm) x := by
  cases h; rfl

/-! ## Differential -/

lemma step_section_d (n : ℕ) (h : i + 1 = j) :
    ((A.step n).sectionCx U).d h = (A.d h).cell U n := rfl

lemma projCol_zero_d (h : i + 1 = j) (x) :
    A.projCol U 0 (by simp : ((0 : ℕ) : ℤ) + j = j) ((A.cochains U).d h x) =
      (A.d h).cell U 0 (A.projCol U 0 (by simp) x) := by
  erw [projCol_apply, ← Cx.Hom.comm, Cx.Tower.eval_zero_d, Cx.reindex_d,
    projCol_apply, ← step_section_d, Cx.d_reindex]

lemma projCol_succ_d {q : ℤ} (n : ℕ) (e : n + k = i) (g : q + 1 = k)
    (h : i + 1 = j) (x) :
    A.projCol U (n+1) (by omega : _ + k = j) ((A.cochains U).d h x) =
      (A.term k).δ U n (A.projCol U n e x) -
        Cx.sign n • (A.d g).cell U (n+1) (A.projCol U (n+1) (by omega) x) := by
  rw [projCol_apply, ← Cx.Hom.comm, Cx.Tower.eval_succ_d, map_sub, map_zsmul,
    Cx.reindex_reindex, Cx.reindex_d]
  erw [← tower_d_f, projCol_apply, Cx.Hom.f_reindex,
    projCol_apply, ← step_section_d, Cx.d_reindex]
  rfl

/-! ## Naturality -/

variable {A U}

lemma Arrow.projCol_onCochains {B : CxSh T} {V : Sh T} (u : A.Arrow B)
    (l : Sh.Piece u.base U V) (n : ℕ) (h : n + j = i) (x) :
    B.projCol V n h ((u.onCochains l).f i x) =
      (u.term j).cell l n (A.projCol U n h x) := by
  have e := Cx.Hom.congr_f (u.unpack_onCochains l) x
  simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply] at e
  obtain rfl : j = vdeg i n := by unfold vdeg; omega
  rw [projCol_apply, e, Cx.Semi.Hom.eval_tot]
  rfl

lemma Hom.projCol_onCochains {B : CxSh S} (u : A.Hom B) (U : Sh S)
    (n : ℕ) (h : n + j = i) (x) :
    B.projCol U n h ((u.onCochains U).f i x) =
      (u.term j).cell U n (A.projCol U n h x) := by
  rw [← Hom.onCochains_arrow, Arrow.projCol_onCochains, ← AbSh.Hom.arrow_cell]
  rfl

variable (A)

lemma projCol_res (l : U'.Hom U) (n : ℕ) (h : n + j = i) (x) :
    A.projCol U' n h ((A.god.res l).f i x) =
      ((A.term j).step n).res l (A.projCol U n h x) := by
  rw [← Arrow.id_onCochains_ofHom, Arrow.projCol_onCochains, ← AbSh.Arrow.id_cell_ofHom]
  rfl

variable (U)

/-- Leftmost column. -/
def projZero (i : ℤ) : (A.cochains U).E i →+ (A.term i).Cell U 0 :=
  A.projCol U 0 (by simp)

lemma projZero_d (h : i + 1 = j) (x) :
    A.projZero U j ((A.cochains U).d h x) =
      (A.d h).cell U 0 (A.projZero U i x) :=
  A.projCol_zero_d U h x

lemma intoCochains_f_apply (s : (A.sectionCx U).E i) :
    (A.intoCochains U).f i s =
      A.inclCol U 0 (by simp) ((A.term i).aug U s) := by
  apply (A.cochainUnpack_bijective U i).1
  erw [inclCol, AddMonoidHom.comp_apply, cochainUnpack_pack]
  exact Cx.Hom.congr_f (A.cochainUnpack_into U) s

lemma projZero_into (i : ℤ) (s) :
    A.projZero U i ((A.intoCochains U).f i s) = (A.term i).aug U s := by
  rw [projZero, intoCochains_f_apply, projCol_inclCol]

lemma projCol_succ_into (n : ℕ) (h : ((n+1 : ℕ) : ℤ) + j = i) (s) :
    A.projCol U (n+1) h ((A.intoCochains U).f i s) = 0 := by
  rw [intoCochains_f_apply, A.projCol_inclCol_ne U (Nat.succ_ne_zero n)]

lemma intoCochains_f_injective (i : ℤ) : Injective ((A.intoCochains U).f i) :=
  fun _ _ e => (A.term i).aug_injective U (by rw [← projZero_into, ← projZero_into, e])

/-! ## Low columns -/

variable {A} {b : ℤ}

lemma IsGE.cell_subsingleton (ha : A.IsGE b) (U : Sh S) (h : i < b) (n : ℕ) :
    Subsingleton ((A.term i).Cell U n) :=
  (A.term i).cell_subsingleton (fun p => ha p i h) U n

lemma IsGE.projZero_bijective (ha : A.IsGE b) (U : Sh S) :
    Bijective (A.projZero U b) := by
  refine ⟨fun x y e => A.projCol_ext U fun n j h => ?_, A.projCol_surjective U 0 _⟩
  cases n with
  | zero =>
    obtain rfl : j = b := by omega
    exact e
  | succ n => exact (ha.cell_subsingleton U (by omega) _).allEq ..

lemma IsGE.projCol_succ_d_base (ha : A.IsGE b) (U : Sh S) (n : ℕ)
    (e : n + b = i) (h : i + 1 = j) (x) :
    A.projCol U (n+1) (by omega : _ + b = j) ((A.cochains U).d h x) =
      (A.term b).δ U n (A.projCol U n e x) := by
  have hz : A.projCol U (n+1) (by omega : _ + (b-1) = i) x = 0 :=
    (ha.cell_subsingleton U (by omega) _).allEq ..
  rw [A.projCol_succ_d U n e (sub_add_cancel b 1), hz, map_zero, smul_zero, sub_zero]

lemma exists_intoCochains (ha : A.IsGE b) (h : b + 1 = i)
    (y : (A.cochains U).E b) {s}
    (hy : (A.cochains U).d h y = (A.intoCochains U).f i s) :
    ∃ x, (A.intoCochains U).f b x = y ∧ (A.sectionCx U).d h x = s := by
  obtain ⟨x,hx⟩ := ((A.term b).exact_aug U (A.projZero U b y)).mp (by
    rw [projZero, ← ha.projCol_succ_d_base U 0 _ h, hy, projCol_succ_into])
  have e : (A.intoCochains U).f b x = y :=
    (ha.projZero_bijective U).1 ((A.projZero_into U b x).trans hx)
  exact ⟨x,e,A.intoCochains_f_injective U i (by rw [← Cx.Hom.comm, e, hy])⟩

lemma intoCochains_injective_H (ha : A.IsGE b) (U : Sh S) (e : b + 1 = i) :
    Injective ((A.intoCochains U).H i) := by
  refine (Cx.Hom.H_inj_iff ..).mpr fun s _ hs => ?_
  obtain ⟨y,hy⟩ := (Cx.bdry_iff e _).mp hs
  obtain ⟨x,_,hx⟩ := exists_intoCochains U ha e y hy
  exact (Cx.bdry_iff e _).mpr ⟨x,hx⟩

lemma intoCochains_bijective_H (ha : A.IsGE b) (U : Sh S) :
    Bijective ((A.intoCochains U).H b) := by
  refine ⟨intoCochains_injective_H (fun p i h => ha p i (by omega)) U (sub_add_cancel b 1),
    (Cx.Hom.H_surj_iff ..).mpr fun y hy => ?_⟩
  obtain ⟨x,e,hx⟩ := exists_intoCochains U ha rfl y (hy.trans (map_zero _).symm)
  exact ⟨x,hx,by rw [e,sub_self]; exact Cx.bdry_zero⟩

lemma intoRsections_injective_H (ha : A.IsGE b) (e : b + 1 = i) :
    Injective (A.intoRsections.H i) :=
  intoCochains_injective_H ha _ e

lemma intoRsections_bijective_H (ha : A.IsGE b) :
    Bijective (A.intoRsections.H b) :=
  intoCochains_bijective_H ha _

/-! ## Global low cochains -/

variable (A)

def front (i : ℤ) : A.Rsections.E i →+ (A.term i).D0 :=
  (A.term i).read0.comp (A.projZero _ i)

def side (h : i + 1 = j) : A.Rsections.E j →+ (A.term i).D1 :=
  (A.term i).read1.comp (A.projCol _ 1 (by omega))

lemma front_into (i : ℤ) (s) :
    A.front i (A.intoRsections.f i s) = fun p =>
      (A.sectionEval (Sh.const S Unit) p ()).f i s := by
  rw [front, intoRsections, AddMonoidHom.comp_apply, projZero_into, AbSh.read0_aug]
  rfl

lemma side_into (h : i + 1 = j) (s) :
    A.side h (A.intoRsections.f j s) = 0 := by
  rw [side, intoRsections, AddMonoidHom.comp_apply, A.projCol_succ_into _ 0, map_zero]

lemma front_d (h : i + 1 = j) (x) :
    A.front j (A.Rsections.d h x) = (A.d h).d0 (A.front i x) := by
  simp only [front, AddMonoidHom.comp_apply]
  rw [projZero_d, AbSh.Hom.read0_cell]

lemma side_d (g : k + 1 = i) (h : i + 1 = j) (x) :
    A.side h (A.Rsections.d h x) =
      (A.term i).δ0 (A.front i x) - (A.d g).d1 (A.side g x) := by
  simp only [front, projZero, side, AddMonoidHom.comp_apply]
  rw [A.projCol_succ_d _ 0 (by omega) g]
  simp only [Nat.cast_zero, Cx.sign_zero, one_smul, map_sub, AbSh.read1_δ]
  rw [AbSh.Hom.read1_cell]

lemma exists_front_side (h : i + 1 = j) (a : (A.term j).D0) (z : (A.term i).D1) :
    ∃ x, A.front j x = a ∧ A.side h x = z := by
  obtain ⟨s,rfl⟩ := (A.term j).read0_bijective.2 a
  obtain ⟨t,rfl⟩ := (A.term i).read1_bijective.2 z
  refine ⟨A.inclCol _ 0 (by omega) s + A.inclCol _ 1 (by omega) t, ?_, ?_⟩
  · rw [front, projZero, AddMonoidHom.comp_apply, map_add, projCol_inclCol,
      A.projCol_inclCol_ne _ (by decide), add_zero]
  · rw [side, AddMonoidHom.comp_apply, map_add, projCol_inclCol,
      A.projCol_inclCol_ne _ (by decide), zero_add]

variable {A}

private lemma front_side_ext (h : i + 1 = j) {x y : A.Rsections.E j}
    (he : A.front j x = A.front j y) (hs : A.side h x = A.side h y)
    (ht : ∀ (n : ℕ) (k : ℤ) (g : ((n+2 : ℕ) : ℤ) + k = j),
      A.projCol _ (n+2) g x = A.projCol _ (n+2) g y) :
    x = y := by
  refine A.projCol_ext _ fun n k e => ?_
  match n with
  | 0 =>
    obtain rfl : k = j := by omega
    exact (A.term k).read0_bijective.1 he
  | 1 =>
    obtain rfl : k = i := by omega
    exact (A.term k).read1_bijective.1 hs
  | n+2 => exact ht n k e

namespace IsGE

lemma front_bijective (ha : A.IsGE b) : Bijective (A.front b) :=
  (A.term b).read0_bijective.comp (ha.projZero_bijective _)

lemma side_d_base (ha : A.IsGE b) (h : b + 1 = j) (x) :
    A.side h (A.Rsections.d h x) = (A.term b).δ0 (A.front b x) := by
  rw [side, AddMonoidHom.comp_apply, ha.projCol_succ_d_base _ 0 (by omega), AbSh.read1_δ]
  rfl

lemma low_ext (ha : A.IsGE b) (h : b + 1 = i) {x y : A.Rsections.E i}
    (he : A.front i x = A.front i y) (hs : A.side h x = A.side h y) :
    x = y :=
  front_side_ext h he hs fun _ _ _ => (ha.cell_subsingleton _ (by omega) _).allEq ..

lemma cycle_iff_low (ha : A.IsGE b) (g : b + 1 = i) (h : i + 1 = j)
    (x : A.Rsections.E i) :
    A.Rsections.Cycle x ↔
      (A.d h).d0 (A.front i x) = 0 ∧
      (A.term i).δ0 (A.front i x) = (A.d g).d1 (A.side g x) ∧
      (A.term b).δ1 (A.side g x) = 0 := by
  have hz : (A.term b).read2 (A.projCol _ 2 (by omega) (A.Rsections.d h x)) =
      (A.term b).δ1 (A.side g x) := by
    rw [ha.projCol_succ_d_base _ 1 (by omega), AbSh.read2_δ]
    rfl
  rw [Cx.cycle_iff h, ← front_d,
    ← sub_eq_zero (a := (A.term i).δ0 _), ← A.side_d g h, ← hz]
  constructor
  · intro e; rw [e]; simp
  · rintro ⟨e,f,hz⟩
    refine front_side_ext h (e.trans (map_zero _).symm) (f.trans (map_zero _).symm)
      (fun n k hk => ?_)
    cases n with
    | zero =>
      obtain rfl : k = b := by omega
      rw [map_zero]
      exact (A.term k).read2_bijective.1 (hz.trans (map_zero _).symm)
    | succ n => exact (ha.cell_subsingleton _ (by omega) _).allEq ..

lemma bdry_iff_low (ha : A.IsGE b) (g : b + 1 = i) (x : A.Rsections.E i) :
    A.Rsections.Bdry x ↔
      ∃ t, (A.d g).d0 t = A.front i x ∧ (A.term b).δ0 t = A.side g x := by
  rw [Cx.bdry_iff g]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨A.front b y,(A.front_d g y).symm,(ha.side_d_base g y).symm⟩
  · rintro ⟨t,e,h⟩
    obtain ⟨y,rfl⟩ := ha.front_bijective.2 t
    exact ⟨y,ha.low_ext g ((A.front_d g y).trans e) ((ha.side_d_base g y).trans h)⟩

def packLow (ha : A.IsGE b) (g : b + 1 = i) :
    (A.term i).D0 × (A.term b).D1 ≃+ A.Rsections.E i :=
  (AddEquiv.ofBijective ((A.front i).prod (A.side g)) (by
    constructor
    · intro x y h
      exact ha.low_ext g (congrArg Prod.fst h) (congrArg Prod.snd h)
    · rintro ⟨a,z⟩
      obtain ⟨x,h,k⟩ := A.exists_front_side g a z
      exact ⟨x,Prod.ext h k⟩)).symm

@[simp] lemma front_packLow (ha : A.IsGE b) (g : b + 1 = i) (p) :
    A.front i (ha.packLow g p) = p.1 :=
  congrArg Prod.fst ((ha.packLow g).symm_apply_apply p)

@[simp] lemma side_packLow (ha : A.IsGE b) (g : b + 1 = i) (p) :
    A.side g (ha.packLow g p) = p.2 :=
  congrArg Prod.snd ((ha.packLow g).symm_apply_apply p)

end IsGE

lemma Arrow.front_rg {B : CxSh T} (u : A.Arrow B) (i : ℤ) (x) :
    B.front i (u.rg.f i x) = (u.term i).d0 (A.front i x) := by
  change (B.term i).read0 (B.projCol _ 0 _ ((u.onCochains (.unit _ _)).f i x)) = _
  rw [Arrow.projCol_onCochains]
  exact (u.term i).read0_cell _

lemma Arrow.side_rg {B : CxSh T} (u : A.Arrow B) (g : b + 1 = i) (x) :
    B.side g (u.rg.f i x) = (u.term b).d1 (A.side g x) := by
  change (B.term b).read1 (B.projCol _ 1 _ ((u.onCochains (.unit _ _)).f i x)) = _
  rw [Arrow.projCol_onCochains]
  exact (u.term b).read1_cell _

lemma Hom.front_rg {B : CxSh S} (u : A.Hom B) (i : ℤ) (x) :
    B.front i (u.rg.f i x) = (u.term i).d0 (A.front i x) := by
  change (B.term i).read0 (B.projCol _ 0 _ ((u.onCochains (Sh.const S Unit)).f i x)) = _
  rw [Hom.projCol_onCochains, AbSh.Hom.read0_cell]
  rfl

lemma Hom.side_rg {B : CxSh S} (u : A.Hom B) (g : b + 1 = i) (x) :
    B.side g (u.rg.f i x) = (u.term b).d1 (A.side g x) := by
  change (B.term b).read1 (B.projCol _ 1 _ ((u.onCochains (Sh.const S Unit)).f i x)) = _
  rw [Hom.projCol_onCochains, AbSh.Hom.read1_cell]
  rfl

end OAI.NumberTheory.Transcendence.CxSh

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.SingleColumns
section

/-!
# Single coefficients in Godement cochains

If the coefficient complex presents an abelian sheaf in one degree
(`CxSh.AsSingle`), the cochains are exactly the abelian cells of that
sheaf, translated **without sign**. In particular:

* `AbSh.asSingle` for `A.single m`, `constantAsSingle` for constant
  complexes with stalk `Cx.single m P`.
* `low0`, `low1`: explicit discontinuous cochains over the whole site.
* `AbSh.constantE1`, `constantE0`, and `cycle_iff_constantE1` etc.:
  shortcuts for constant coefficients.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function

variable {S : Site} {T : Site} {K : Type*} [Ring K]
variable {m i j : ℤ} {n : ℕ}
variable {X : CxSh S} {Y : CxSh T} {A : AbSh S} {B : AbSh T}
variable {X' : CxSh S} {A' : AbSh S}
variable {U : Sh S} {V : Sh T} {U' : Sh S}

namespace CxSh

structure AsSingle (X : CxSh S) (m : ℤ) (A : AbSh S) where
  off (p : S.pt) (j : ℤ) (h : j ≠ m) : Subsingleton ((X.stalk p).E j)
  val : (X.term m).Hom A
  lift : A.Hom (X.term m)
  val_lift : val.comp lift = .id _
  lift_val : lift.comp val = .id _

namespace AsSingle

variable (a : X.AsSingle m A)

lemma isGE (a : X.AsSingle m A) : X.IsGE m := fun p j h => a.off p j h.ne

-- Below the edge
lemma subsingleton (a : X.AsSingle m A) (U : Sh S) (h : i < m) :
    Subsingleton ((X.cochains U).E i) :=
  ⟨fun _ _ => X.projCol_ext _ fun _ _ _ => (a.isGE.cell_subsingleton _ (by omega) _).allEq ..⟩

lemma projCol_bijective (a : X.AsSingle m A) (U : Sh S) (h : n + m = i) :
    Bijective (X.projCol U n h) := by
  refine ⟨fun _ _ e => X.projCol_ext U fun k j hj => ?_, X.projCol_surjective U n h⟩
  by_cases g : j = m
  · obtain rfl : k = n := by omega
    subst j
    exact e
  · exact ((X.term j).cell_subsingleton (fun p => a.off p j g) _ _).allEq ..

lemma val_cell_bijective (U : Sh S) (n : ℕ) : Bijective (a.val.cell U n) := by
  apply bijective_iff_has_inverse.mpr
  refine ⟨a.lift.cell U n, ?_, ?_⟩
  · exact fun _ => DFunLike.congr_fun (show (a.lift.cell U n).comp _ = _ from by
      rw [← AbSh.Hom.comp_cell, lift_val, AbSh.Hom.id_cell]) _
  · exact fun _ => DFunLike.congr_fun (show (a.val.cell U n).comp _ = _ from by
      rw [← AbSh.Hom.comp_cell, val_lift, AbSh.Hom.id_cell]) _

def col (U : Sh S) (n : ℕ) (h : n + m = i) :
    (X.cochains U).E i ≃+ A.Cell U n :=
  AddEquiv.ofBijective ((a.val.cell U n).comp (X.projCol U n h))
    ((a.val_cell_bijective U n).comp (a.projCol_bijective U h))

lemma col_apply (n : ℕ) (h : n + m = i) (x : (X.cochains U).E i) :
    a.col U n h x = a.val.cell U n (X.projCol U n h x) := rfl

lemma col_smul [X.Scalar K] [A.Scalar K] (hlin : a.val.Linear K)
    (n : ℕ) (h : n + m = i) (r : K) (x : (X.cochains U).E i) :
    a.col U n h (r • x) = r • a.col U n h x := by
  rw [col_apply, projCol_smul, hlin.cell, col_apply]

lemma col_d (n : ℕ) (h : n + m = i) (e : i + 1 = j) (x : (X.cochains U).E i) :
    a.col U (n+1) (by omega) ((X.cochains U).d e x) = A.δ U n (a.col U n h x) := by
  rw [col_apply, a.isGE.projCol_succ_d_base U n h, col_apply, AbSh.Hom.δ_cell]

lemma cycle_iff (n : ℕ) (h : n + m = i) (x : (X.cochains U).E i) :
    (X.cochains U).Cycle x ↔ A.δ U n (a.col U n h x) = 0 := by
  rw [← a.col_d n h rfl, map_eq_zero_iff _ (a.col _ _ _).injective]; rfl

lemma col_res (k : U'.Hom U) (n : ℕ) (h : n + m = i) (x) :
    a.col U' n h ((X.god.res k).f i x) = (A.step n).res k (a.col U n h x) := by
  rw [col_apply, projCol_res]
  rfl

lemma col_into (s : (X.sectionCx U).E m) :
    a.col U 0 (by simp) ((X.intoCochains U).f m s) =
      A.aug U (a.val.onSection U s) := by
  rw [col_apply, ← projZero, projZero_into, AbSh.Hom.cell_aug]

lemma col_arrow (b : Y.AsSingle m B) (f : X.Arrow Y) (u : A.Arrow B)
    (hu : b.val.arrow.comp (f.term m) = u.comp a.val.arrow)
    (k : Sh.Piece f.base U V) (l : Sh.Piece u.base U V)
    (hk : ∀ p (e : f.base p = u.base p) x, e ▸ k.app p x = l.app p x)
    (n : ℕ) (h : n + m = i) (x) :
    b.col V n h ((f.onCochains k).f i x) = u.cell l n (a.col U n h x) := by
  rw [col_apply, Arrow.projCol_onCochains]
  exact AbSh.Arrow.square_cell hu hk _ _

lemma col_hom (b : X'.AsSingle m A') (f : X.Hom X') (u : A.Hom A')
    (hu : b.val.comp (f.term m) = u.comp a.val)
    (U : Sh S) (n : ℕ) (h : n + m = i) (x) :
    b.col U n h ((f.onCochains U).f i x) = u.cell U n (a.col U n h x) := by
  rw [col_apply, Hom.projCol_onCochains, ← AddMonoidHom.comp_apply, ← AbSh.Hom.comp_cell,
    hu, AbSh.Hom.comp_cell, AddMonoidHom.comp_apply, col_apply]

/-! ## Low columns -/

def low0 : X.Rsections.E m ≃+ A.D0 :=
  (a.col _ 0 (by simp)).trans (AddEquiv.ofBijective _ A.read0_bijective)

def low1 (e : m + 1 = i) : X.Rsections.E i ≃+ A.D1 :=
  (a.col _ 1 (by omega)).trans (AddEquiv.ofBijective _ A.read1_bijective)

lemma low0_apply (x) :
    a.low0 x = A.read0 (a.col _ 0 (by simp) x) := rfl

lemma low1_apply (e : m + 1 = i) (x) :
    a.low1 e x = A.read1 (a.col _ 1 (by omega) x) := rfl

lemma low1_d (e : m + 1 = i) (x) :
    a.low1 e (X.Rsections.d e x) = A.δ0 (a.low0 x) := by
  rw [low1_apply, a.col_d 0 (by simp), AbSh.read1_δ, low0_apply]

lemma cycle_iff_low1 (e : m + 1 = i) (x : X.Rsections.E i) :
    X.Rsections.Cycle x ↔ A.δ1 (a.low1 e x) = 0 := by
  rw [a.cycle_iff 1 (by omega), low1_apply, ← AbSh.read2_δ,
    map_eq_zero_iff _ A.read2_bijective.1]

lemma low0_front (x) : a.low0 x = a.val.d0 (X.front m x) := by
  rw [low0_apply, col_apply, AbSh.Hom.read0_cell]; rfl

lemma low1_side (e : m + 1 = i) (x) :
    a.low1 e x = a.val.d1 (X.side e x) := by
  rw [low1_apply, col_apply, AbSh.Hom.read1_cell]; rfl

lemma front_low0 (x) : X.front m x = a.lift.d0 (a.low0 x) := by
  rw [low0_front, ← AbSh.Hom.comp_d0, lift_val, AbSh.Hom.id_d0]

lemma side_low1 (e : m + 1 = i) (x) :
    X.side e x = a.lift.d1 (a.low1 e x) := by
  rw [low1_side, ← AbSh.Hom.comp_d1, lift_val, AbSh.Hom.id_d1]

lemma front_off (a : X.AsSingle m A) (h : i ≠ m) (x) : X.front i x = 0 :=
  funext fun p => (a.off p i h).allEq ..

lemma low0_arrow (b : Y.AsSingle m B) (f : X.Arrow Y) (u : A.Arrow B)
    (hu : b.val.arrow.comp (f.term m) = u.comp a.val.arrow) (x) :
    b.low0 (f.rg.f m x) = u.d0 (a.low0 x) := by
  rw [low0_front, Arrow.front_rg, ← AbSh.Hom.arrow_d0, ← AbSh.Arrow.comp_d0, hu,
    AbSh.Arrow.comp_d0, AbSh.Hom.arrow_d0, low0_front]

lemma low1_arrow (b : Y.AsSingle m B) (f : X.Arrow Y) (u : A.Arrow B)
    (hu : b.val.arrow.comp (f.term m) = u.comp a.val.arrow) (e : m + 1 = i) (x) :
    b.low1 e (f.rg.f i x) = u.d1 (a.low1 e x) := by
  rw [low1_side, Arrow.side_rg, ← AbSh.Hom.arrow_d1, ← AbSh.Arrow.comp_d1, hu,
    AbSh.Arrow.comp_d1, AbSh.Hom.arrow_d1, low1_side]

lemma low0_hom (b : X'.AsSingle m A') (f : X.Hom X') (u : A.Hom A')
    (hu : b.val.comp (f.term m) = u.comp a.val) (x) :
    b.low0 (f.rg.f m x) = u.d0 (a.low0 x) := by
  rw [low0_front, Hom.front_rg, ← AbSh.Hom.comp_d0, hu, AbSh.Hom.comp_d0, low0_front]

lemma low1_hom (b : X'.AsSingle m A') (f : X.Hom X') (u : A.Hom A')
    (hu : b.val.comp (f.term m) = u.comp a.val) (e : m + 1 = i) (x) :
    b.low1 e (f.rg.f i x) = u.d1 (a.low1 e x) := by
  rw [low1_side, Hom.side_rg, ← AbSh.Hom.comp_d1, hu, AbSh.Hom.comp_d1, low1_side]

end AsSingle
end CxSh

namespace AbSh

/-- `single` presents the abelian sheaf. -/
def asSingle (A : AbSh S) (m : ℤ) : (A.single m).AsSingle m A where
  off _ _ h := Cx.single.subsingleton h
  val := single.val m A m
  lift := single.mk m A
  val_lift := single.val_mk A
  lift_val := single.mk_val A

lemma asSingle_val : (A.asSingle m).val = single.val m A m := rfl

lemma asSingle_val_linear [A.Scalar K] : (A.asSingle m).val.Linear K :=
  single.linear_val (n := m) A m

lemma asSingle_arrow (u : A.Arrow B) (m : ℤ) :
    (B.asSingle m).val.arrow.comp ((u.single m).term m) = u.comp (A.asSingle m).val.arrow :=
  Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) fun _ => .refl _

lemma asSingle_hom (u : A.Hom A') (m : ℤ) :
    (A'.asSingle m).val.comp ((u.single m).term m) = u.comp (A.asSingle m).val := rfl

lemma asSingle_col_arrow (u : A.Arrow B) (k : Sh.Piece u.base U V)
    (n : ℕ) (h : n + m = i) (x) :
    (B.asSingle m).col V n h (((u.single m).onCochains k).f i x) =
      u.cell k n ((A.asSingle m).col U n h x) :=
  (A.asSingle m).col_arrow _ _ u (asSingle_arrow u m) k k (fun _ _ _ => rfl) n h x

lemma asSingle_col_hom (u : A.Hom A') (U : Sh S) (n : ℕ) (h : n + m = i) (x) :
    (A'.asSingle m).col U n h (((u.single m).onCochains U).f i x) =
      u.cell U n ((A.asSingle m).col U n h x) :=
  (A.asSingle m).col_hom _ _ u (asSingle_hom u m) U n h x

/-! ## Constant coefficients -/

def constantAsSingle (S : Site) (P : Type*) [AddCommGroup P] (m : ℤ) :
    (CxSh.const S (Cx.single m P)).AsSingle m (const S P) where
  off _ _ h := Cx.single.subsingleton h
  val := Hom.const S Cx.single.val
  lift := Hom.const S (Cx.single.mk m)
  val_lift := rfl
  lift_val := rfl

variable {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]

lemma constantAsSingle_arrow (g : Geom T S) (u : P →+ Q) (m : ℤ) :
    (constantAsSingle T Q m).val.arrow.comp
      ((CxSh.Arrow.const g (Cx.single.map m u)).term m) =
      (Arrow.const g u).comp (constantAsSingle S P m).val.arrow :=
  Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) fun _ => .refl _

def constantE0 (S : Site) (P : Type*) [AddCommGroup P] :
    (CxSh.const S (Cx.single 0 P)).Rsections.E 0 ≃+ (const S P).D0 :=
  (constantAsSingle S P 0).low0

def constantE1 (S : Site) (P : Type*) [AddCommGroup P] :
    (CxSh.const S (Cx.single 0 P)).Rsections.E 1 ≃+ (const S P).D1 :=
  (constantAsSingle S P 0).low1 rfl

lemma constantE1_d (x : (CxSh.const S (Cx.single 0 P)).Rsections.E 0) :
    constantE1 S P ((CxSh.const S (Cx.single 0 P)).Rsections.d (rfl : (0 : ℤ)+1 = 1) x) =
      (const S P).δ0 (constantE0 S P x) :=
  (constantAsSingle S P 0).low1_d (i := 1) rfl x

lemma cycle_iff_constantE1 (x : (CxSh.const S (Cx.single 0 P)).Rsections.E 1) :
    (CxSh.const S (Cx.single 0 P)).Rsections.Cycle x ↔
      (const S P).δ1 (constantE1 S P x) = 0 :=
  (constantAsSingle S P 0).cycle_iff_low1 rfl x

lemma bdry_iff_constantE1 (x : (CxSh.const S (Cx.single 0 P)).Rsections.E 1) :
    (CxSh.const S (Cx.single 0 P)).Rsections.Bdry x ↔
      ∃ t, (const S P).δ0 t = constantE1 S P x := by
  rw [Cx.bdry_iff (i := 0) (j := 1) rfl]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,(constantE1_d y).symm⟩
  · rintro ⟨t,e⟩
    obtain ⟨y,rfl⟩ := (constantE0 S P).surjective t
    exact ⟨y,(constantE1 S P).injective ((constantE1_d y).trans e)⟩

lemma constantE0_rg (g : Geom T S) (u : P →+ Q) (x) :
    constantE0 T Q ((CxSh.Arrow.const g (Cx.single.map 0 u)).rg.f 0 x) =
      (Arrow.const g u).d0 (constantE0 S P x) :=
  (constantAsSingle S P 0).low0_arrow _ _ _ (constantAsSingle_arrow g u 0) x

lemma constantE1_rg (g : Geom T S) (u : P →+ Q) (x) :
    constantE1 T Q ((CxSh.Arrow.const g (Cx.single.map 0 u)).rg.f 1 x) =
      (Arrow.const g u).d1 (constantE1 S P x) :=
  (constantAsSingle S P 0).low1_arrow _ _ _ (constantAsSingle_arrow g u 0) (i := 1) rfl x

lemma side_rg_constant (f : (CxSh.const S (Cx.single 0 P)).Arrow Y) (x) :
    Y.side (i := 0) (j := 1) rfl (f.rg.f 1 x) =
      ((f.term 0).comp (constantAsSingle S P 0).lift.arrow).d1 (constantE1 S P x) := by
  rw [f.side_rg, Arrow.comp_d1, Hom.arrow_d1, (constantAsSingle S P 0).side_low1]; rfl

lemma front_rg_constant (f : (CxSh.const S (Cx.single 0 P)).Arrow Y) (x) :
    Y.front 1 (f.rg.f 1 x) = 0 := by
  rw [f.front_rg, (constantAsSingle S P 0).front_off (by decide), map_zero]

lemma side_rg_constant_hom (f : (CxSh.const S (Cx.single 0 P)).Hom X) (x) :
    X.side (i := 0) (j := 1) rfl (f.rg.f 1 x) =
      ((f.term 0).comp (constantAsSingle S P 0).lift).d1 (constantE1 S P x) := by
  rw [f.side_rg, Hom.comp_d1, (constantAsSingle S P 0).side_low1]; rfl

lemma front_rg_constant_hom (f : (CxSh.const S (Cx.single 0 P)).Hom X) (x) :
    X.front 1 (f.rg.f 1 x) = 0 := by
  rw [f.front_rg, (constantAsSingle S P 0).front_off (by decide), map_zero]

end AbSh
end OAI.NumberTheory.Transcendence

end
end
end
