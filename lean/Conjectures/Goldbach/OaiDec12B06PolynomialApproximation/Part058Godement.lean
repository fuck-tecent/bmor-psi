import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part011Finite
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part020Fiber
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part037PushCx
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part049Semi
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Topos.GIter
section

/-!
# Iterating the Godement comonad

Here and in Godement resolutions we index **starting at zero**:
`GIter A 0` is `G A`.

We expose basic operations on `GIter` for extending structures
(definitionally landing in the corresponding ones on `G` at zero
or successor). Moreover operations like (-), (+), (•) are implemented
via these primitives, for good defeq even with the iteration count
a variable.

As `G` preserves finite products, to check laws one can represent any
finite number of inputs as projections from a *single* element
(`inductionOn₂` etc.) and then combine using `map₂_map`. Or induct
on the iteration count, reducing to facts already known about `G`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Site
open CategoryTheory Opposite

universe u v
variable {S : Site.{u}}

/-- Iterated G. -/
def GIter (A : S.pt → Type v) : ℕ → S.pt → Type (max u v) :=
  Nat.rec (motive := fun _ => S.pt → Type (max u v)) (G A) (fun _ X => G X)

namespace GIter

variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {X : S.pt → Type*} {p : S.pt}

def map (n : ℕ) (f : ∀ p, A p → B p) : GIter A n p → GIter B n p :=
  Nat.rec (motive := fun k => ∀ p, GIter A k p → GIter B k p)
    (fun _ => G.map f) (fun _ m _ => G.map m) n p

def map₂ (n : ℕ) (h : ∀ p, A p → B p → C p) :
    GIter A n p → GIter B n p → GIter C n p :=
  Nat.rec (motive := fun k => ∀ p, GIter A k p → GIter B k p → GIter C k p)
    (fun _ => G.map₂ h) (fun _ m _ => G.map₂ m) n p

def global (n : ℕ) (x : ∀ p, A p) : ∀ p, GIter A n p :=
  Nat.rec (motive := fun k => ∀ p, GIter A k p)
    (G.global x) (fun _ m => G.global m) n

lemma map_zero_iter (f : ∀ p, A p → B p) :
    map (p := p) 0 f = G.map f := rfl

lemma map_succ (n : ℕ) (f : ∀ p, A p → B p) :
    map (p := p) (n+1) f = G.map (fun _ => map n f) := rfl

lemma map₂_zero_iter (h : ∀ p, A p → B p → C p) :
    map₂ (p := p) 0 h = G.map₂ h := rfl

lemma map₂_succ (n : ℕ) (h : ∀ p, A p → B p → C p) :
    map₂ (p := p) (n+1) h = G.map₂ (fun _ => map₂ n h) := rfl

lemma global_zero_iter (x : ∀ p, A p) : global 0 x = G.global x := rfl

lemma global_succ (n : ℕ) (x : ∀ p, A p) :
    global (n+1) x = G.global (global n x) := rfl

variable {n : ℕ}

lemma map_id (y : GIter A n p) : map n (fun _ x => x) y = y := by
  induction n generalizing p with
  | zero => exact G.map_id y
  | succ n ih =>
    rw [map_succ]
    simp_rw [show (fun _ => map n (fun _ x => x)) = fun (q : S.pt) (x : GIter A n q) => x from
      funext fun _ => funext ih]
    exact G.map_id _

lemma map_map (g : ∀ p, B p → C p) (f : ∀ p, A p → B p) (y : GIter A n p) :
    map n g (map n f y) = map n (fun q x => g q (f q x)) y := by
  induction n generalizing p with
  | zero => exact G.map_map g f y
  | succ n ih => erw [map_succ, map_succ, map_succ, G.map_map]; simp only [ih] <;> rfl

lemma map_const (b : ∀ q, B q) (y : GIter A n p) :
    map n (fun q _ => b q) y = global n b p := by
  induction n generalizing p with
  | zero =>
    change G A p at y
    induction y using G.inductionOn
    rw [map_zero_iter, G.map_germ, global_zero_iter]
    exact (G.global_eq_germ b _).symm
  | succ n ih =>
    change G (GIter A n) p at y
    induction y using G.inductionOn
    simp only [map_succ, G.map_germ, ih, global_succ]
    exact (G.global_eq_germ _ _).symm

lemma map₂_map (h : ∀ p, A p → B p → C p)
    (f : ∀ p, X p → A p) (g : ∀ p, X p → B p) (z : GIter X n p) :
    map₂ n h (map n f z) (map n g z) =
    map n (fun q x => h q (f q x) (g q x)) z := by
  induction n generalizing p with
  | zero =>
    change G X p at z
    induction z using G.inductionOn
    simp only [map_zero_iter, map₂_zero_iter, G.map_germ, G.map₂_germ] <;> rfl
  | succ n ih =>
    change G (GIter X n) p at z
    induction z using G.inductionOn
    simp only [map_succ, map₂_succ, G.map_germ, G.map₂_germ, ih] <;> rfl

lemma pair_proj (a : GIter A n p) (b : GIter B n p) :
    map n (fun _ => Prod.fst) (map₂ n (fun _ => Prod.mk) a b) = a ∧
    map n (fun _ => Prod.snd) (map₂ n (fun _ => Prod.mk) a b) = b := by
  induction n generalizing p with
  | zero =>
    change G A p at a
    change G B p at b
    induction a,b using G.inductionOn₂
    simp [map_zero_iter, map₂_zero_iter] <;> exact ⟨rfl,rfl⟩
  | succ n ih =>
    change G (GIter A n) p at a
    change G (GIter B n) p at b
    induction a,b using G.inductionOn₂
    simp [map_succ, map₂_succ, ih] <;> exact ⟨rfl,rfl⟩

lemma inductionOn {P : GIter A n p → Prop}
    (a : GIter A n p) (h : ∀ f (z : GIter A n p), P (map n f z)) : P a := by
  rw [← map_id a]; apply h

lemma inductionOn₂ {P : GIter A n p → GIter B n p → Prop}
    (a : GIter A n p) (b : GIter B n p)
    (h : ∀ f g (z : GIter (fun p => A p × B p) n p), P (map n f z) (map n g z)) :
    P a b := by
  nth_rw 1 [← (pair_proj a b).1]
  nth_rw 2 [← (pair_proj a b).2]
  apply h

lemma inductionOn₃ {P : GIter A n p → GIter B n p → GIter C n p → Prop}
    (a : GIter A n p) (b : GIter B n p) (c : GIter C n p)
    (h : ∀ f g k (z : GIter (fun p => A p × B p × C p) n p),
      P (map n f z) (map n g z) (map n k z)) :
    P a b c := by
  induction b,c using inductionOn₂ with | _ f g z =>
  induction a,z using inductionOn₂
  rw [map_map, map_map]
  apply h

/-! ## Groups and scalars -/

section

variable [∀ q, AddCommGroup (A q)]

instance : Zero (GIter A n p) := ⟨global n (fun _ => 0) p⟩
instance : Add (GIter A n p) := ⟨map₂ n (fun _ => (· + ·))⟩
instance : Neg (GIter A n p) := ⟨map n (fun _ => (- ·))⟩
instance : Sub (GIter A n p) := ⟨map₂ n (fun _ => (· - ·))⟩
instance : NSMul (GIter A n p) := ⟨fun r => map n (fun _ => (r • ·))⟩
instance : ZSMul (GIter A n p) := ⟨fun r => map n (fun _ => (r • ·))⟩

section
variable (f g : ∀ p, X p → A p) (z : GIter X n p)

lemma zero_map : map n (fun _ _ => 0) z = (0 : GIter A n p) := map_const _ _

lemma add_map : map n f z + map n g z = map n (fun q x => f q x + g q x) z :=
  map₂_map (fun _ => (· + ·)) f g z

lemma sub_map : map n f z - map n g z = map n (fun q x => f q x - g q x) z :=
  map₂_map (fun _ => (· - ·)) f g z

lemma neg_map : -map n f z = map n (fun q x => -f q x) z :=
  map_map (fun _ => (- ·)) f z

lemma nsmul_map (r : ℕ) : r • map n f z = map n (fun q x => r • f q x) z :=
  map_map (fun _ => (r • ·)) f z

lemma zsmul_map (r : ℤ) : r • map n f z = map n (fun q x => r • f q x) z :=
  map_map (fun _ => (r • ·)) f z

end

instance : AddCommGroup (GIter A n p) :=
  { add_assoc a b c := by induction a,b,c using inductionOn₃; simp [add_map, add_assoc]
    zero_add a := by
      induction a using inductionOn with | _ f z =>
      rw [← zero_map z, add_map]; simp
    , add_zero a := by
      induction a using inductionOn with | _ f z =>
      rw [← zero_map z, add_map]; simp
    , add_comm a b := by
      induction a,b using inductionOn₂
      simp only [add_map]; congr 1; funext; apply add_comm
    neg_add_cancel a := by induction a using inductionOn; simp [neg_map, add_map, zero_map]
    sub_eq_add_neg a b := by
      induction a,b using inductionOn₂
      rw [sub_map, neg_map, add_map]; simp [sub_eq_add_neg]
    nsmul_zero a := by induction a using inductionOn; simp [nsmul_map, zero_map]
    nsmul_succ r a := by induction a using inductionOn; simp [nsmul_map, add_map, succ_nsmul]
    zsmul_zero' a := by induction a using inductionOn; simp [zsmul_map, zero_map]
    zsmul_succ' r a := by
      induction a using inductionOn; simp only [zsmul_map, add_map]
      congr 1; funext; apply SubNegMonoid.zsmul_succ'
    zsmul_neg' r a := by
      induction a using inductionOn; simp only [zsmul_map, neg_map]
      congr 1; funext; apply SubNegMonoid.zsmul_neg' }

end

section

variable (K : Type*) [Ring K] [∀ q, AddCommGroup (A q)] [∀ q, Module K (A q)]

def constSMul : SMul K (GIter A n p) :=
  ⟨fun r => map n (fun _ => (r • ·))⟩

local instance fieldbpi196p0 : OAI.piProjectionType (@constSMul) := @constSMul

lemma scalar_map (r : K) (f : ∀ p, X p → A p) (z : GIter X n p) :
    r • map n f z = map n (fun q x => r • f q x) z :=
  map_map (fun _ => (r • ·)) f z

def constModule : Module K (GIter A n p) := {
  one_smul a := by induction a using inductionOn; simp [scalar_map]
  mul_smul r s a := by induction a using inductionOn; simp [scalar_map, mul_smul]
  smul_zero r := by
    let z : GIter A n p := 0
    rw [← zero_map z, scalar_map]; simp
  smul_add r a b := by induction a,b using inductionOn₂; simp [add_map, scalar_map, smul_add]
  , add_smul r s a := by induction a using inductionOn; simp [add_map, scalar_map, add_smul]
  zero_smul a := by induction a using inductionOn; simp [scalar_map, zero_map] }

end

def mapAddHom [∀ q, AddCommGroup (A q)] [∀ q, AddCommGroup (B q)]
    (n : ℕ) (f : ∀ q, A q →+ B q) : GIter A n p →+ GIter B n p where
  toFun := map n (fun q => f q)
  map_zero' := by
    rw [← zero_map (0 : GIter A n p), map_map]
    simp [zero_map]
  map_add' a b := by induction a,b using inductionOn₂; simp [add_map, map_map]

/-! ## Associated sheaf -/

def sheets (A : S.pt → Type*) (n : ℕ) : Sheets (GIter A n) :=
  Nat.casesOn n (motive := fun n => Sheets (GIter A n))
    (G.sheets A) (fun n => G.sheets (GIter A n))

lemma sheets_map (n : ℕ) (f : ∀ p, A p → B p) :
    (sheets A n).Map (sheets B n) (fun _ => map n f) := by
  cases n with
  | zero => exact G.sheets_map f
  | succ n => exact G.sheets_map (fun _ => map n f)

lemma sheets_map₂ (n : ℕ) (h : ∀ p, A p → B p → C p) :
    (sheets A n).Map₂ (sheets B n) (sheets C n) (fun _ => map₂ n h) := by
  cases n with
  | zero => exact G.sheets_map₂ h
  | succ n => exact G.sheets_map₂ (fun _ => map₂ n h)

lemma sheets_global (n : ℕ) (x : ∀ p, A p) :
    (sheets A n).Global (global n x) := by
  cases n with
  | zero => exact G.sheets_global x
  | succ n => exact G.sheets_global (global n x)

instance [∀ q, AddCommGroup (A q)] : (sheets A n).Additive where
  zero := sheets_global n _
  add := sheets_map₂ n (fun _ => (· + ·))
  neg := sheets_map n (fun _ => (- ·))

end GIter
end OAI.NumberTheory.Transcendence.Site

namespace OAI.NumberTheory.Transcendence.Geom

open Site
variable {R : Site} {S : Site} {T : Site}
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable {X : S.pt → Type*} {Y : S.pt → Type*} {Z : S.pt → Type*}
variable {p : S.pt}

variable (f : Geom S T)

def it (n : ℕ) (m : ∀ p, A (f p) → X p) : GIter A n (f p) → GIter X n p :=
  Nat.rec (motive := fun k => ∀ p, GIter A k (f p) → GIter X k p)
    (fun _ => f.gOver m) (fun _ h _ => f.gOver h) n p

lemma sheets_it (n : ℕ) (m : ∀ p, A (f p) → X p) :
    (f.pullSheets (GIter.sheets A n)).Map (GIter.sheets X n) (fun _ => f.it n m) := by
  cases n with
  | zero => exact f.sheets_gOver m
  | succ n => exact f.sheets_gOver (fun _ => f.it n m)

variable {n : ℕ}

lemma it_succ (m : ∀ p, A (f p) → X p) :
    f.it (p := p) (n+1) m = f.gOver (fun _ => f.it n m) := rfl

lemma it_it (g : Geom R S) {Z : R.pt → Type*}
    (m : ∀ p, A (f p) → X p) (k : ∀ p, X (g p) → Z p)
    (p : R.pt) (x : GIter A n (f (g p))) :
    g.it n k (f.it n m x) = (f.comp g).it n (fun q a => k q (m (g q) a)) (p := p) x := by
  induction n generalizing p with
  | zero => exact f.gOver_gOver m g k p x
  | succ n ih =>
    erw [it_succ, it_succ, it_succ, f.gOver_gOver _ g _ p]
    congr 1
    funext q a
    exact ih q a

lemma id_it (k : ∀ q, A q → B q) (q : T.pt) :
    (id T).it (A := A) n k (p := q) = GIter.map n k := by
  induction n generalizing q with
  | zero => exact funext (id_gOver k q)
  | succ n ih =>
    erw [it_succ, GIter.map_succ]
    rw [show (fun q => (id T).it n k (p := q)) = fun q => GIter.map n k from funext ih]
    exact funext (id_gOver _ _)

lemma it_map (m : ∀ p, B (f p) → X p) (k : ∀ q, A q → B q)
    (a : GIter A n (f p)) :
    f.it n m (GIter.map n k a) = f.it n (fun q x => m q (k (f q) x)) a := by
  induction n generalizing p with
  | zero => exact f.gOver_map m k a
  | succ n ih =>
    erw [it_succ, GIter.map_succ, it_succ, gOver_map]
    simp only [ih]; rfl

lemma map_it (m : ∀ p, A (f p) → X p) (k : ∀ p, X p → Y p) (a : GIter A n (f p)) :
    GIter.map n k (f.it n m a) = f.it n (fun q x => k q (m q x)) a := by
  induction n generalizing p with
  | zero => exact f.map_gOver m k a
  | succ n ih =>
    erw [GIter.map_succ, it_succ, it_succ, map_gOver]
    simp only [ih]; rfl

lemma it_map₂ (m : ∀ p, A (f p) → X p) (u : ∀ p, B (f p) → Y p) (v : ∀ p, C (f p) → Z p)
    (h : ∀ q, A q → B q → C q) (k : ∀ p, X p → Y p → Z p)
    (e : ∀ p x y, v p (h (f p) x y) = k p (m p x) (u p y))
    (a : GIter A n (f p)) (b : GIter B n (f p)) :
    f.it n v (GIter.map₂ n h a b) =
      GIter.map₂ n k (f.it n m a) (f.it n u b) := by
  induction n generalizing p with
  | zero => exact f.gOver_map₂ m u v h k e a b
  | succ n ih =>
    exact f.gOver_map₂ (fun _ => f.it n m) (fun _ => f.it n u) (fun _ => f.it n v)
      (fun _ => GIter.map₂ n h) (fun _ => GIter.map₂ n k) (fun _ => ih) a b

lemma it_global (m : ∀ p, A (f p) → X p) (x : ∀ q, A q) :
    f.it n m (GIter.global n x (f p)) =
      GIter.global n (fun p => m p (x (f p))) p := by
  induction n generalizing p with
  | zero => exact f.gOver_global m x
  | succ n ih => simp [it_succ, GIter.global_succ, ih] <;> rfl

def itAddHom [∀ q, AddCommGroup (A q)] [∀ p, AddCommGroup (X p)]
    (n : ℕ) (m : ∀ p, A (f p) →+ X p) :
    GIter A n (f p) →+ GIter X n p where
  toFun := f.it n (fun p => m p)
  map_zero' := by
    change f.it n _ (GIter.global n (fun _ => 0) _) = _
    rw [it_global]
    simp only [map_zero]
    rfl
  map_add' := f.it_map₂ _ _ _ (fun _ => (· + ·)) (fun _ => (· + ·)) (fun _ => map_add _)

end OAI.NumberTheory.Transcendence.Geom

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.Step
section

/-!
# Iterated skies

For `A : CxSh S`, write `A.step n` for the (n+1)-fold iterate of the
skyscraper monad (`A.sky` at n=0).

More generally applied to a family `X` of stalk complexes it's called
`CxSh.stage X n`. The first one is `coind X` (coinduction). This file
also gives cofaces.

Note: as elsewhere constant-ring scalar instances (`Scalar`) are
intended for ordinary rings like the base field. If using types of germs,
sections etc. as scalars, be careful not to confuse with the pointwise
action.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

open Site (G GIter)

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace CxSh

variable {A : CxSh S}
variable {X : S.pt → Cx} {Y : S.pt → Cx} {Z : S.pt → Cx}

def stage (X : S.pt → Cx) (n : ℕ) : CxSh S where
  stalk p := {
    E i := AddCommGrpCat.of (GIter (fun q => (X q).E i) n p)
    d h := GIter.mapAddHom n (fun q => (X q).d h)
    d_d h h' z := by
      change GIter.map n _ (GIter.map n _ z) = _
      rw [GIter.map_map]
      simp only [Cx.d_d]
      exact GIter.zero_map _ }
  sheets i := GIter.sheets _ n
  additive _ := by change (GIter.sheets _ n).Additive; infer_instance
  d_map h := GIter.sheets_map n (fun q => (X q).d h)

instance (n : ℕ) [∀ p, (X p).Scalar K] : (stage X n).Scalar K where
  scalar p := {
    inst i := GIter.constModule (A := fun q => (X q).E i) K
    d_smul h r z := by
      change GIter.map n _ (GIter.map n (fun _ => (r • ·)) z) =
        GIter.map n (fun _ => (r • ·)) (GIter.map n (fun q => (X q).d h) z)
      erw [GIter.map_map, GIter.map_map]
      simp }
  map i r := GIter.sheets_map n (fun _ x => r • x)

/-- Coinduction (product of skyscrapers). -/
abbrev coind (X : S.pt → Cx) := stage X 0

/-- Iterating the stalk-skyscraper monad n+1 times. -/
abbrev step (A : CxSh S) := stage A.stalk

/-- Once. -/
abbrev sky (A : CxSh S) := step A 0

lemma stage_succ (X : S.pt → Cx) (n : ℕ) :
    stage X (n+1) = (stage X n).sky := rfl

lemma step_succ (A : CxSh S) (n : ℕ) : A.step (n+1) = (A.step n).sky := rfl

example [A.Scalar K] (n : ℕ) : (A.step n).Scalar K := inferInstance

def stageMap (n : ℕ) (m : ∀ p, (OAI.NumberTheory.Transcendence.Cx.Hom (X p) (Y p))) : (stage X n).Hom (stage Y n) where
  app _ := {
    f i := GIter.mapAddHom n (fun p => (m p).f i)
    comm {i j} h x := by
      change GIter.map n (fun p => (Y p).d h) (GIter.map n (fun p => (m p).f i) x) =
        GIter.map n (fun p => (m p).f j) (GIter.map n (fun p => (X p).d h) x)
      erw [GIter.map_map, GIter.map_map]
      simp only [Cx.Hom.comm] }
  map i := GIter.sheets_map n (fun p => (m p).f i)

lemma stageMap_id (X : S.pt → Cx) (n : ℕ) :
    stageMap n (fun p => .id (X p)) = .id _ :=
  Hom.ext fun _ => Cx.Hom.ext fun _ x => GIter.map_id x

lemma stageMap_comp (n : ℕ) (k : ∀ p, (OAI.NumberTheory.Transcendence.Cx.Hom (Y p) (Z p))) (m : ∀ p, (OAI.NumberTheory.Transcendence.Cx.Hom (X p) (Y p))) :
    stageMap n (fun p => (k p).comp (m p)) = (stageMap n k).comp (stageMap n m) :=
  Hom.ext fun _ => Cx.Hom.ext fun i x =>
    (GIter.map_map (fun p => (k p).f i) (fun p => (m p).f i) x).symm

namespace Hom

variable {B : CxSh S} {C : CxSh S}

def step (u : A.Hom B) (n : ℕ) : (A.step n).Hom (B.step n) := stageMap n u.app

@[simp] lemma step_id (n : ℕ) : (id A).step n = id _ := stageMap_id ..

lemma step_comp (v : B.Hom C) (u : A.Hom B) (n : ℕ) :
    (v.comp u).step n = (v.step n).comp (u.step n) :=
  stageMap_comp n v.app u.app

@[simp] lemma step_zero (n : ℕ) : (0 : A.Hom B).step n = 0 :=
  ext fun _ => Cx.Hom.ext fun _ x => GIter.zero_map x

@[simp] lemma step_add (u v : A.Hom B) (n : ℕ) :
    (u+v).step n = u.step n + v.step n :=
  ext fun _ => Cx.Hom.ext fun i x =>
    (GIter.add_map (fun p => (u.app p).f i) (fun p => (v.app p).f i) x).symm

abbrev sky (u : A.Hom B) : A.sky.Hom B.sky := u.step 0

lemma step_succ (u : A.Hom B) (n : ℕ) : u.step (n+1) = (u.step n).sky := rfl

end Hom

def stageArrow {Y : T.pt → Cx} (n : ℕ) (f : Geom T S)
    (m : ∀ p, (OAI.NumberTheory.Transcendence.Cx.Hom (X (f p)) (Y p))) : (stage X n).Arrow (stage Y n) where
  base := f
  app _ := {
    f i := f.itAddHom n (fun p => (m p).f i)
    comm {i j} h x := by
      change GIter.map n (fun p => (Y p).d h) (f.it n (fun p => (m p).f i) x) =
        f.it n (fun p => (m p).f j) (GIter.map n (fun p => (X p).d h) x)
      erw [f.map_it, f.it_map]
      simp only [Cx.Hom.comm] }
  map i := f.sheets_it (A := fun q => (X q).E i) n (fun p => (m p).f i)

def Arrow.step {B : CxSh T} (u : A.Arrow B) (n : ℕ) : (A.step n).Arrow (B.step n) :=
  stageArrow n u.base u.app

lemma Hom.arrow_step {B : CxSh S} (u : A.Hom B) (n : ℕ) :
    (u.step n).arrow = u.arrow.step n :=
  Arrow.ext rfl fun p => heq_of_eq (Cx.Hom.ext fun i x =>
    (congrFun (Geom.id_it (fun p => (u.app p).f i) p) x).symm)

namespace Arrow
variable {B : CxSh T} {C : CxSh R}

lemma step_base (u : A.Arrow B) (n : ℕ) : (u.step n).base = u.base := rfl

@[simp] lemma step_id (n : ℕ) : (id A).step n = id _ := by
  rw [id, ← Hom.arrow_step, Hom.step_id]

lemma step_comp (v : B.Arrow C) (u : A.Arrow B) (n : ℕ) :
    (v.comp u).step n = (v.step n).comp (u.step n) := by
  refine ext_apply rfl (fun p _ i x => ?_)
  exact (u.base.it_it (A := fun q => (A.stalk q).E i)
    (X := fun q => (B.stalk q).E i) (Z := fun q => (C.stalk q).E i)
    v.base (fun q => (u.app q).f i) (fun q => (v.app q).f i) p x).symm

abbrev sky (u : A.Arrow B) : A.sky.Arrow B.sky := u.step 0

lemma step_succ (u : A.Arrow B) (n : ℕ) : u.step (n+1) = (u.step n).sky := rfl

lemma Semilinear.step [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    {u : A.Arrow B} (h : u.Semilinear σ) (n : ℕ) :
    (u.step n).Semilinear σ := by
  intro p i r x
  change u.base.it n (fun p => (u.app p).f i) (GIter.map n (fun _ => (r • ·)) x) =
    GIter.map n (fun _ => (σ r • ·)) (u.base.it n (fun p => (u.app p).f i) x)
  erw [u.base.it_map, u.base.map_it]
  simp only [fun p => h p i r]

lemma Linear.step [A.Scalar K] [B.Scalar K] {u : A.Arrow B}
    (h : u.Linear K) (n : ℕ) : (u.step n).Linear K :=
  h.semi.step n

end Arrow

lemma Hom.Semilinear.step {B : CxSh S} [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    {u : A.Hom B} (h : u.Semilinear σ) (n : ℕ) :
    (u.step n).Semilinear σ := by
  change (u.step n).arrow.Semilinear σ
  rw [Hom.arrow_step]; exact h.arrow.step n

lemma Hom.Linear.step {B : CxSh S} [A.Scalar K] [B.Scalar K]
    {u : A.Hom B} (h : u.Linear K) (n : ℕ) : (u.step n).Linear K :=
  h.semi.step n

def coact (A : CxSh S) : A.Hom A.sky where
  app p := {
    f i := (A.sheets i).coactAddHom p
    comm h x := ((A.d_map h).coact p x).symm }
  map i := G.sheets_coact (A.sheets i)

lemma coact_linear [A.Scalar K] : A.coact.Linear K :=
  fun p i r => ((A.sheets i).map_scalar r).coact p

lemma coact_naturality {B : CxSh S} (u : A.Hom B) :
    B.coact.comp u = u.sky.comp A.coact :=
  Hom.ext fun p => Cx.Hom.ext fun i x => (u.map i).coact p x

lemma coact_naturalityArrow {B : CxSh T} (u : A.Arrow B) :
    B.coact.arrow.comp u = u.sky.comp A.coact.arrow :=
  Arrow.ext ((Geom.comp_id u.base).trans (Geom.id_comp u.base).symm)
    fun p => heq_of_eq <| Cx.Hom.ext fun i x =>
      (u.base.map_pull_iff_coact _ _ _).mp (u.map i) p x

section
variable (X)

/-- Counit at individual points. -/
def extract (p : S.pt) : (OAI.NumberTheory.Transcendence.Cx.Hom ((coind X).stalk p) (X p)) where
  f i := G.extractAddHom (A := fun q => (X q).E i)
  comm h x := (G.extract_map (fun q => (X q).d h) x).symm

lemma extract_linear [∀ p, (X p).Scalar K] (p : S.pt) :
    (extract X p).Linear K :=
  fun _ _ x => G.extract_map _ x

/-- Evaluation of a coinduced section. -/
def extractEval (U : Sh S) (p : S.pt) (x : U p) :
    (OAI.NumberTheory.Transcendence.Cx.Hom ((coind X).sectionCx U) (X p)) :=
  (extract X p).comp ((coind X).sectionEval U p x)

lemma extractEval_linear [∀ p, (X p).Scalar K] (U : Sh S) (p x) :
    (extractEval X U p x).Linear K :=
  (extract_linear X p).comp (sectionEval_linear (coind X) U p x)

lemma extractEval_bijective (U : Sh S) (i) :
    Function.Bijective (fun s p x => (extractEval X U p x).f i s) :=
  (G.skyEquiv U.sheets (fun p => (X p).E i)).bijective

lemma extractEval_ext {U : Sh S} {i} {s t : ((coind X).sectionCx U).E i}
    (h : ∀ p x, (extractEval X U p x).f i s = (extractEval X U p x).f i t) : s = t :=
  (extractEval_bijective X U i).1 (funext fun p => funext (h p))

end

@[simp] lemma extract_coact (p : S.pt) :
    (extract _ p).comp (A.coact.app p) = .id _ :=
  Cx.Hom.ext fun i x => (A.sheets i).extract_coact p x

lemma extract_stageMap (m : ∀ p, (OAI.NumberTheory.Transcendence.Cx.Hom (X p) (Y p))) (p : S.pt) :
    (extract Y p).comp ((stageMap 0 m).app p) = (m p).comp (extract X p) :=
  Cx.Hom.ext fun i x => G.extract_map (fun q => (m q).f i) x

lemma extract_stageArrow {Y : T.pt → Cx} (f : Geom T S)
    (m : ∀ p, (OAI.NumberTheory.Transcendence.Cx.Hom (X (f p)) (Y p))) (p : T.pt) :
    (extract Y p).comp ((stageArrow 0 f m).app p) = (m p).comp (extract X (f p)) :=
  Cx.Hom.ext fun i x => f.extract_gOver (A := fun q => (X q).E i) (fun q => (m q).f i) x

lemma Hom.extract_sky {B : CxSh S} (u : A.Hom B) (p : S.pt) :
    (extract B.stalk p).comp (u.sky.app p) = (u.app p).comp (extract A.stalk p) :=
  extract_stageMap u.app p

lemma Arrow.extract_sky {B : CxSh T} (u : A.Arrow B) (p : T.pt) :
    (extract B.stalk p).comp (u.sky.app p) = (u.app p).comp (extract A.stalk (u.base p)) :=
  extract_stageArrow u.base u.app p

lemma Hom.sky_square {B : CxSh S} {C : CxSh S} {D : CxSh S}
    {u : A.Hom B} {v : C.Hom D} {i : A.Hom C} {j : B.Hom D}
    (h : j.comp u = v.comp i) : j.sky.comp u.sky = v.sky.comp i.sky :=
  (step_comp j u 0).symm.trans ((congrArg sky h).trans (step_comp v i 0))

lemma Arrow.sky_naturality {B : CxSh T} {C : CxSh S} {D : CxSh T}
    {u : A.Arrow B} {v : C.Arrow D} {i : A.Hom C} {j : B.Hom D}
    (h : j.arrow.comp u = v.comp i.arrow) :
    j.sky.arrow.comp u.sky = v.sky.comp i.sky.arrow := by
  rw [Hom.arrow_step, Hom.arrow_step, ← step_comp, ← step_comp, h]

variable (A)

/-- Coface. -/
def coface {n : ℕ} : Fin (n+2) → (A.step n).Hom (A.step (n+1)) :=
  Nat.rec (motive := fun n => Fin (n+2) → (A.step n).Hom (A.step (n+1)))
    (Fin.cases (A.step 0).coact (fun _ => A.coact.sky))
    (fun n m => Fin.cases (A.step (n+1)).coact (fun i => (m i).sky)) n

lemma coface_zero {n : ℕ} : A.coface (0 : Fin (n+2)) = (A.step n).coact := by
  cases n <;> rfl

lemma coface_one : A.coface (1 : Fin 2) = A.coact.sky := rfl

lemma coface_succ {n : ℕ} (i : Fin (n+2)) :
    A.coface i.succ = (A.coface i).sky := rfl

lemma coface_coact :
    (A.coface 0).comp A.coact = (A.coface 1).comp A.coact :=
  coact_naturality A.coact

lemma coface_coface {n : ℕ} {i j : Fin (n+2)} (h : i ≤ j) :
    (A.coface j.succ).comp (A.coface i) = (A.coface i.castSucc).comp (A.coface j) := by
  have h0 (n : ℕ) (j : Fin (n+2)) :
      (A.coface j.succ).comp (A.coface 0) = (A.coface 0).comp (A.coface j) := by
    rw [coface_zero, coface_zero, coface_succ]
    exact (coact_naturality (A.coface j)).symm
  induction n with
  | zero =>
    cases i using Fin.cases
    · exact h0 0 j
    rename_i i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 1 := le_antisymm (Fin.le_last _) h
    exact Hom.sky_square A.coface_coact.symm
  | succ n ih =>
    cases i using Fin.cases
    · exact h0 _ j
    cases j using Fin.cases
    · simp at h
    rename_i i j
    exact Hom.sky_square (ih (Fin.succ_le_succ_iff.mp h))

lemma coface_linear [A.Scalar K] {n : ℕ} (i : Fin (n+2)) :
    (A.coface i).Linear K := by
  induction n with
  | zero =>
    cases i using Fin.cases
    · exact (A.step 0).coact_linear
    rename_i i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (A.coact_linear (K := K)).step 0
  | succ n ih =>
    cases i using Fin.cases
    · exact (A.step _).coact_linear
    rename_i i
    exact (ih i).step 0

variable {A}

lemma Arrow.coface {B : CxSh T} (u : A.Arrow B) {n : ℕ} (i : Fin (n+2)) :
    (B.coface i).arrow.comp (u.step n) =
      (u.step (n+1)).comp (A.coface i).arrow := by
  induction n with
  | zero =>
    cases i using Fin.cases
    · exact coact_naturalityArrow (u.step 0)
    rename_i i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact sky_naturality (coact_naturalityArrow u)
  | succ n ih =>
    cases i using Fin.cases
    · exact coact_naturalityArrow (u.step (n+1))
    rename_i i
    exact sky_naturality (ih i)

lemma Hom.coface {B : CxSh S} (u : A.Hom B) {n : ℕ} (i : Fin (n+2)) :
    (B.coface i).comp (u.step n) = (u.step (n+1)).comp (A.coface i) := by
  apply arrow_injective
  rw [comp_arrow, comp_arrow, arrow_step, arrow_step]
  exact u.arrow.coface i

end CxSh
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.Godement
section

/-!
# Godement hypercohomology

* `A.cosimp`: Godement semicosimplicial resolution.
* `A.god`: product total as sheaf.
* `A.cochains U`: sections over an object U; `A.Rsections`: global.
* `A.cochainUnpack U`: identifies with total of sections;
  differential alternating sum of cofaces plus sign times vertical differential
  (i.e. horizontal-first totalization).
* `A.augment`: augmentation from A.

No boundedness convention on the input. For comparison to derived
sections see separate files (usually bounded below).

Maps:
* `u.god` for arrows (coefficients + geometry) or ordinary chain maps.
* `u.onCochains k` for arrow with map of domains `k : Sh.Piece u.base U V`;
  `u.onCochains U` for chain map.
* `u.rg` global.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]
variable (A : CxSh S)

def cosimp : Semi A.step where
  face := A.coface
  face_face := @coface_coface S A

instance [A.Scalar K] : A.cosimp.IsLinear K where
  linear i := A.coface_linear i

def god : CxSh S := A.cosimp.tot

instance scalarGod [A.Scalar K] : A.god.Scalar K :=
  (inferInstance : A.cosimp.tot.Scalar K)

lemma isAug_coact : A.cosimp.IsAug A.coact := A.coface_coact

def augment : A.Hom A.god := A.cosimp.aug A.coact A.isAug_coact

lemma augment_linear [A.Scalar K] : A.augment.Linear K :=
  Semi.linear_aug A.isAug_coact A.coact_linear

abbrev cochains (U : Sh S) : Cx := A.god.sectionCx U

abbrev Rsections : Cx := A.cochains (Sh.const S Unit)

def cochainUnpack (U : Sh S) : (OAI.NumberTheory.Transcendence.Cx.Hom (A.cochains U) ((A.cosimp.sec U).tot)) :=
  A.cosimp.unpack U

def cochainPack (U : Sh S) : (OAI.NumberTheory.Transcendence.Cx.Hom ((A.cosimp.sec U).tot) (A.cochains U)) :=
  A.cosimp.pack U

lemma cochainUnpack_bijective (U : Sh S) (i : ℤ) :
    Function.Bijective ((A.cochainUnpack U).f i) :=
  A.cosimp.unpack_bijective U i

@[simp] lemma cochainUnpack_pack {U : Sh S} (i x) :
    (A.cochainUnpack U).f i ((A.cochainPack U).f i x) = x :=
  A.cosimp.unpack_pack x

@[simp] lemma cochainPack_unpack {U : Sh S} (i x) :
    (A.cochainPack U).f i ((A.cochainUnpack U).f i x) = x :=
  A.cosimp.pack_unpack x

lemma cochainUnpack_linear [A.Scalar K] (U : Sh S) :
    (A.cochainUnpack U).Linear K :=
  A.cosimp.linear_unpack U

lemma cochainPack_linear [A.Scalar K] (U : Sh S) :
    (A.cochainPack U).Linear K :=
  A.cosimp.linear_pack U

lemma cochainUnpack_res {U : Sh S} {V : Sh S} (k : V.Hom U) :
    (A.cochainUnpack V).comp (A.god.res k) =
      (A.cosimp.res k).tot.comp (A.cochainUnpack U) :=
  A.cosimp.unpack_res k

/-- From sections into cochains. -/
def intoCochains (U : Sh S) : (OAI.NumberTheory.Transcendence.Cx.Hom (A.sectionCx U) (A.cochains U)) :=
  A.augment.onSection U

def intoRsections : (OAI.NumberTheory.Transcendence.Cx.Hom (A.globalCx) (A.Rsections)) :=
  A.intoCochains (Sh.const S Unit)

lemma cochainUnpack_into (U : Sh S) :
    (A.cochainUnpack U).comp (A.intoCochains U) =
      (A.cosimp.sec U).aug (A.coact.onSection U) (A.isAug_coact.sec U) :=
  Semi.unpack_aug A.isAug_coact _

lemma intoCochains_linear [A.Scalar K] (U : Sh S) :
    (A.intoCochains U).Linear K :=
  A.augment_linear.onSection U

lemma intoRsections_linear [A.Scalar K] :
    A.intoRsections.Linear K :=
  A.intoCochains_linear _

lemma intoCochains_res {U : Sh S} {V : Sh S} (k : V.Hom U) :
    (A.god.res k).comp (A.intoCochains U) =
      (A.intoCochains V).comp (A.res k) := rfl

def godProj (p : S.pt) : (OAI.NumberTheory.Transcendence.Cx.Hom (A.god.stalk p) ((A.cosimp.stalk p).tot)) :=
  A.cosimp.proj p

lemma godProj_linear [A.Scalar K] (p : S.pt) : (A.godProj p).Linear K :=
  A.cosimp.tower.linear_proj p

lemma eval_cochainUnpack (U : Sh S) (p : S.pt) (x : U p) :
    (A.cosimp.eval U p x).tot.comp (A.cochainUnpack U) =
      (A.godProj p).comp (A.god.sectionEval U p x) :=
  A.cosimp.eval_unpack U p x

lemma godProj_augment (p : S.pt) :
    (A.godProj p).comp (A.augment.app p) =
      (A.cosimp.stalk p).aug (A.coact.app p) (A.isAug_coact.stalk p) :=
  Semi.proj_aug A.isAug_coact p

variable {A}

namespace Arrow
variable {B : CxSh T} {C : CxSh R}
variable {U : Sh S} {V : Sh T} {W : Sh R}

def cosimp (u : A.Arrow B) : A.cosimp.Arrow B.cosimp where
  base := u.base
  stalk p := {
    app n := (u.step n).app p
    comm i := eq_of_heq (congr_heq_app (u.coface i) p) }
  map n := (u.step n).map

lemma cosimp_app (u : A.Arrow B) (n : ℕ) :
    u.cosimp.app n = u.step n := rfl

lemma cosimp_id : (id A).cosimp = .id _ :=
  Semi.Arrow.ext step_id

lemma cosimp_comp (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).cosimp = v.cosimp.comp u.cosimp :=
  Semi.Arrow.ext (step_comp v u)

def god (u : A.Arrow B) : A.god.Arrow B.god := u.cosimp.tot

lemma god_base (u : A.Arrow B) : u.god.base = u.base := rfl

@[simp] lemma god_id : (id A).god = .id _ :=
  (congrArg Semi.Arrow.tot cosimp_id).trans Semi.Arrow.tot_id

lemma god_comp (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).god = v.god.comp u.god :=
  (congrArg Semi.Arrow.tot (cosimp_comp v u)).trans (Semi.Arrow.tot_comp _ _)

lemma godProj_god (u : A.Arrow B) (p : T.pt) :
    (B.godProj p).comp (u.god.app p) =
      (u.cosimp.stalk p).tot.comp (A.godProj (u.base p)) :=
  u.cosimp.proj_tot p

lemma augment (u : A.Arrow B) :
    B.augment.arrow.comp u = u.god.comp A.augment.arrow :=
  u.cosimp.map_aug A.isAug_coact B.isAug_coact u (coact_naturalityArrow u)

def onCochains (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    (OAI.NumberTheory.Transcendence.Cx.Hom (A.cochains U) (B.cochains V)) :=
  u.god.onSection k

def rg (u : A.Arrow B) : (OAI.NumberTheory.Transcendence.Cx.Hom (A.Rsections) (B.Rsections)) :=
  u.god.global

lemma unpack_onCochains (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    (B.cochainUnpack V).comp (u.onCochains k) =
      (u.cosimp.sec k).tot.comp (A.cochainUnpack U) :=
  u.cosimp.unpack_tot k

lemma onCochains_id :
    (id A).onCochains (.id U) = .id _ :=
  (onSection_congr (u := (id A).god) (u' := id A.god)
    (k := .id U) (k' := .id U) god_id (fun _ _ _ => rfl)).trans id_onSection

lemma onCochains_comp (v : B.Arrow C) (u : A.Arrow B)
    (k : Sh.Piece u.base U V) (l : Sh.Piece v.base V W) :
    (v.comp u).onCochains (k.trans l) = (v.onCochains l).comp (u.onCochains k) :=
  (onSection_congr (u := (v.comp u).god) (u' := v.god.comp u.god)
    (k := k.trans l) (k' := k.trans l) (god_comp v u)
    (fun _ _ _ => rfl)).trans (comp_onSection v.god u.god k l)

lemma onCochains_congr {u u' : A.Arrow B} {k : Sh.Piece u.base U V}
    {k' : Sh.Piece u'.base U V} (h : u = u')
    (h' : ∀ p (e : u.base p = u'.base p) x, (e ▸ k.app p x) = k'.app p x) :
    u.onCochains k = u'.onCochains k' :=
  onSection_congr (congrArg god h) h'

lemma onCochains_pre (u : A.Arrow B) (k : Sh.Piece u.base U V)
    {V' : Sh T} (i : V'.Hom V) :
    u.onCochains (k.pre i) = (B.god.res i).comp (u.onCochains k) := rfl

lemma onCochains_post (u : A.Arrow B) (k : Sh.Piece u.base U V)
    {U' : Sh S} (i : U.Hom U') :
    u.onCochains (k.post i) = (u.onCochains k).comp (A.god.res i) := rfl

lemma id_onCochains_ofHom {V : Sh S} (k : V.Hom U) :
    (id A).onCochains (.ofHom k) = A.god.res k :=
  onSection_congr god_id (fun _ _ _ => rfl)

lemma intoCochains (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    (B.intoCochains V).comp (u.onSection k) =
      (u.onCochains k).comp (A.intoCochains U) :=
  (comp_onSection B.augment.arrow u k (.id V)).symm.trans
    ((onSection_congr (u' := u.god.comp A.augment.arrow)
        (k' := (Sh.Piece.id U).trans k) u.augment (fun _ _ _ => rfl)).trans
      (comp_onSection u.god A.augment.arrow (.id U) k))

@[simp] lemma rg_id : (id A).rg = .id _ := onCochains_id

lemma rg_comp (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).rg = v.rg.comp u.rg :=
  (congrArg global (god_comp v u)).trans (global_comp ..)

lemma intoRsections (u : A.Arrow B) :
    B.intoRsections.comp u.global = u.rg.comp A.intoRsections :=
  u.intoCochains (.unit _ _)

section
variable [A.Scalar K] [B.Scalar L] {u : A.Arrow B} {σ : K →+* L}

lemma Semilinear.god (h : u.Semilinear σ) : u.god.Semilinear σ :=
  u.cosimp.semilinear_tot h.step

lemma Semilinear.onCochains (h : u.Semilinear σ) (k : Sh.Piece u.base U V) :
    (u.onCochains k).Semilinear σ :=
  h.god.onSection k

lemma Semilinear.rg (h : u.Semilinear σ) : u.rg.Semilinear σ :=
  h.onCochains _

end

variable [A.Scalar K] [B.Scalar K] {u : A.Arrow B}

lemma Linear.god (h : u.Linear K) : u.god.Linear K := h.semi.god

lemma Linear.onCochains (h : u.Linear K) (k : Sh.Piece u.base U V) :
    (u.onCochains k).Linear K := h.semi.onCochains k

lemma Linear.rg (h : u.Linear K) : u.rg.Linear K := h.semi.rg

end Arrow

namespace Hom

variable {B : CxSh S} {C : CxSh S}

def cosimp (u : A.Hom B) : A.cosimp.Hom B.cosimp where
  app := u.step
  comm := u.coface

lemma cosimp_app (u : A.Hom B) (n : ℕ) : u.cosimp.app n = u.step n := rfl

lemma cosimp_id : (id A).cosimp = .id _ :=
  Semi.Hom.ext step_id

lemma cosimp_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).cosimp = v.cosimp.comp u.cosimp :=
  Semi.Hom.ext (step_comp v u)

lemma cosimp_zero : (0 : A.Hom B).cosimp = 0 :=
  Semi.Hom.ext step_zero

lemma cosimp_add (u v : A.Hom B) :
    (u + v).cosimp = u.cosimp + v.cosimp :=
  Semi.Hom.ext (step_add u v)

lemma arrow_cosimp (u : A.Hom B) : u.cosimp.arrow = u.arrow.cosimp :=
  Semi.Arrow.ext u.arrow_step

def god (u : A.Hom B) : A.god.Hom B.god := u.cosimp.tot

@[simp] lemma god_id : (id A).god = .id _ :=
  (congrArg Semi.Hom.tot cosimp_id).trans Semi.Hom.tot_id

lemma god_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).god = v.god.comp u.god :=
  (congrArg Semi.Hom.tot (cosimp_comp v u)).trans (Semi.Hom.tot_comp _ _)

@[simp] lemma god_zero : (0 : A.Hom B).god = 0 :=
  (congrArg Semi.Hom.tot cosimp_zero).trans Semi.Hom.tot_zero

lemma god_add (u v : A.Hom B) : (u + v).god = u.god + v.god :=
  (congrArg Semi.Hom.tot (cosimp_add u v)).trans (Semi.Hom.tot_add _ _)

def godAdd : A.Hom B →+ A.god.Hom B.god :=
  ⟨⟨god, god_zero⟩, god_add⟩

lemma arrow_god (u : A.Hom B) : u.god.arrow = u.arrow.god :=
  u.cosimp.arrow_tot.trans (congrArg Semi.Arrow.tot u.arrow_cosimp)

lemma godProj_god (u : A.Hom B) (p : S.pt) :
    (B.godProj p).comp (u.god.app p) =
      (u.cosimp.stalk p).tot.comp (A.godProj p) :=
  u.cosimp.proj_tot p

lemma augment (u : A.Hom B) :
    B.augment.comp u = u.god.comp A.augment :=
  u.cosimp.map_aug A.isAug_coact B.isAug_coact u (coact_naturality u)

def onCochains (u : A.Hom B) (U : Sh S) : (OAI.NumberTheory.Transcendence.Cx.Hom (A.cochains U) (B.cochains U)) :=
  u.god.onSection U

def rg (u : A.Hom B) : (OAI.NumberTheory.Transcendence.Cx.Hom (A.Rsections) (B.Rsections)) :=
  u.onCochains (Sh.const S Unit)

lemma unpack_onCochains (u : A.Hom B) (U : Sh S) :
    (B.cochainUnpack U).comp (u.onCochains U) =
      (u.cosimp.sec U).tot.comp (A.cochainUnpack U) :=
  u.cosimp.unpack_tot U

@[simp] lemma onCochains_id (U : Sh S) :
    (id A).onCochains U = .id _ := by
  rw [onCochains, god_id]
  rfl

lemma onCochains_comp (v : B.Hom C) (u : A.Hom B) (U : Sh S) :
    (v.comp u).onCochains U = (v.onCochains U).comp (u.onCochains U) := by
  rw [onCochains, god_comp]
  rfl

@[simp] lemma onCochains_zero (U : Sh S) :
    (0 : A.Hom B).onCochains U = 0 := by
  rw [onCochains, god_zero]
  rfl

lemma onCochains_add (u v : A.Hom B) (U : Sh S) :
    (u+v).onCochains U = u.onCochains U + v.onCochains U := by
  rw [onCochains, god_add]
  rfl

def onCochainsAdd (U : Sh S) : A.Hom B →+ ((OAI.NumberTheory.Transcendence.Cx.Hom (A.cochains U) (B.cochains U))) :=
  ⟨⟨fun u => u.onCochains U, onCochains_zero U⟩, fun u v => onCochains_add u v U⟩

lemma onCochains_res (u : A.Hom B) {U : Sh S} {V : Sh S} (k : V.Hom U) :
    (u.onCochains V).comp (A.god.res k) =
      (B.god.res k).comp (u.onCochains U) := rfl

lemma onCochains_arrow (u : A.Hom B) (U : Sh S) :
    u.arrow.onCochains (.id U) = u.onCochains U :=
  Arrow.onSection_congr (u := u.arrow.god) (u' := u.god.arrow) (k := .id U) (k' := .id U)
    u.arrow_god.symm (fun _ _ _ => rfl)

lemma intoCochains (u : A.Hom B) (U : Sh S) :
    (B.intoCochains U).comp (u.onSection U) =
      (u.onCochains U).comp (A.intoCochains U) :=
  congrArg (fun f => f.onSection U) u.augment

@[simp] lemma rg_id : (id A).rg = .id _ := onCochains_id _

lemma rg_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).rg = v.rg.comp u.rg :=
  onCochains_comp v u _

@[simp] lemma rg_zero : (0 : A.Hom B).rg = 0 := onCochains_zero _

lemma rg_add (u v : A.Hom B) : (u+v).rg = u.rg + v.rg :=
  onCochains_add u v _

def rgAdd : A.Hom B →+ ((OAI.NumberTheory.Transcendence.Cx.Hom (A.Rsections) (B.Rsections))) :=
  onCochainsAdd _

lemma rg_arrow (u : A.Hom B) : u.arrow.rg = u.rg :=
  u.onCochains_arrow _

lemma intoRsections (u : A.Hom B) :
    B.intoRsections.comp (u.onSection (Sh.const S Unit)) =
      u.rg.comp A.intoRsections :=
  u.intoCochains _

section
variable [A.Scalar K] [B.Scalar L] {u : A.Hom B} {σ : K →+* L}

lemma Semilinear.god (h : u.Semilinear σ) : u.god.Semilinear σ :=
  u.cosimp.semilinear_tot h.step

lemma Semilinear.onCochains (h : u.Semilinear σ) (U : Sh S) :
    (u.onCochains U).Semilinear σ :=
  h.god.onSection U

lemma Semilinear.rg (h : u.Semilinear σ) : u.rg.Semilinear σ :=
  h.onCochains _

end

variable [A.Scalar K] [B.Scalar K] {u : A.Hom B}

lemma Linear.god (h : u.Linear K) : u.god.Linear K := h.semi.god

lemma Linear.onCochains (h : u.Linear K) (U : Sh S) :
    (u.onCochains U).Linear K := h.semi.onCochains U

lemma Linear.rg (h : u.Linear K) : u.rg.Linear K := h.semi.rg

end Hom

section
variable (A) [A.Scalar K]

lemma step_smulMap (r : K) (n : ℕ) : (A.smulMap r).step n = (A.step n).smulMap r := rfl

lemma god_smulMap (r : K) : (A.smulMap r).god = A.god.smulMap r := by
  refine A.cosimp.tower.hom_ext fun p => ?_
  change (A.godProj p).comp _ = _
  rw [Hom.godProj_god]
  exact Cx.Hom.ext fun i x => (A.godProj_linear p i r x).symm

lemma onCochains_smulMap (r : K) (U : Sh S) :
    (A.smulMap r).onCochains U = (A.cochains U).smulMap r := by
  rw [Hom.onCochains, A.god_smulMap]
  rfl

lemma rg_smulMap (r : K) :
    (A.smulMap r).rg = A.Rsections.smulMap r :=
  A.onCochains_smulMap _ _

end

/-! ### Some predicates for cohomology -/

/-- Termwise boundedness condition. -/
def IsGE (A : CxSh S) (b : ℤ) : Prop :=
  ∀ p, (A.stalk p).IsGE b

def BoundedBelow (A : CxSh S) : Prop :=
  ∃ b, A.IsGE b

lemma IsGE.boundedBelow {b : ℤ} (h : A.IsGE b) : A.BoundedBelow := ⟨b,h⟩

lemma IsGE.sectionCx {b : ℤ} (h : A.IsGE b) (U : Sh S) :
    (A.sectionCx U).IsGE b :=
  fun i hi => ⟨fun _ _ => section_ext fun p _ => (h p i hi).elim _ _⟩

/-- Short exact sequence of complexes. -/
def ShortExact {B : CxSh S} {C : CxSh S} (f : A.Hom B) (g : B.Hom C) : Prop :=
  ∀ p, Cx.ShortExact (f.app p) (g.app p)

end OAI.NumberTheory.Transcendence.CxSh

end
end
end
