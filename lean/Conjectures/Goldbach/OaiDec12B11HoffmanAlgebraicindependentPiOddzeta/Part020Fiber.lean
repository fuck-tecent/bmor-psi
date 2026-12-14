import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Abel
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part008Pairing

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Cx.Ops
section

/-!
# Basic constructions: products, single

* `X.prod Y`: use `prod.fst`, `prod.snd`, `prod.mk`, not `.1` or raw
  pairs. Thus `ext` + `simp` works on the projections.
  `prod.π₁` and `prod.π₂` are the corresponding cochain maps.
* `pi X`: likewise `pi.eval`, `pi.mk`.
* `single n A`: `A` concentrated in degree `n`. Use `single.val`
  (coordinate, defined any degree), `single.mk n` (in degree n).
  `single.lift` for mapping into, `single.desc` for mapping out.

Cohomology computed by `HEquiv` in each namespace (`prod`, `pi`,
`single`).
-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {R S : Type*} [Ring R] [Ring S] {i j k : ℤ}

/-! ## Binary product -/

def prod (X : Cx) (Y : Cx) : Cx where
  E i := .of (X.E i × Y.E i)
  d h := (X.d h).prodMap (Y.d h)
  d_d _ _ x := Prod.ext (X.d_d _ _ x.1) (Y.d_d _ _ x.2)

instance [X.Scalar R] [Y.Scalar R] : (X.prod Y).Scalar R where
  inst i := inferInstanceAs (Module R (X.E i × Y.E i))
  d_smul _ _ _ := Prod.ext (d_smul ..) (d_smul ..)

namespace prod

def mk (x : X.E i) (y : Y.E i) : (X.prod Y).E i := (x,y)

def fst : (X.prod Y).E i →+ X.E i := AddMonoidHom.fst _ _
def snd : (X.prod Y).E i →+ Y.E i := AddMonoidHom.snd _ _

lemma ext {x y : (X.prod Y).E i} (h₁ : fst x = fst y) (h₂ : snd x = snd y) : x = y :=
  Prod.ext h₁ h₂

@[simp] lemma fst_mk (x : X.E i) (y : Y.E i) : fst (mk x y) = x := rfl
@[simp] lemma snd_mk (x : X.E i) (y : Y.E i) : snd (mk x y) = y := rfl
@[simp] lemma mk_eta (x : (X.prod Y).E i) : mk (fst x) (snd x) = x := rfl

@[simp] lemma fst_d (h : i+1=j) (x : (X.prod Y).E i) :
    fst ((X.prod Y).d h x) = X.d h (fst x) := rfl
@[simp] lemma snd_d (h : i+1=j) (x : (X.prod Y).E i) :
    snd ((X.prod Y).d h x) = Y.d h (snd x) := rfl

@[simp] lemma fst_smul [X.Scalar R] [Y.Scalar R] (r : R) (x : (X.prod Y).E i) :
    fst (r • x) = r • fst x := rfl
@[simp] lemma snd_smul [X.Scalar R] [Y.Scalar R] (r : R) (x : (X.prod Y).E i) :
    snd (r • x) = r • snd x := rfl

def π₁ (X : Cx) (Y : Cx) : (Cx.Hom (X.prod Y) (X)) where
  f _ := fst
  comm _ _ := rfl
def π₂ (X : Cx) (Y : Cx) : (Cx.Hom (X.prod Y) (Y)) where
  f _ := snd
  comm _ _ := rfl

@[simp] lemma π₁_f : (π₁ X Y).f i = fst := rfl
@[simp] lemma π₂_f : (π₂ X Y).f i = snd := rfl

@[simp] lemma cycle_fst {x : (X.prod Y).E i} (hx : (X.prod Y).Cycle x) : X.Cycle (fst x) :=
  hx.map (π₁ X Y)
@[simp] lemma cycle_snd {x : (X.prod Y).E i} (hx : (X.prod Y).Cycle x) : Y.Cycle (snd x) :=
  hx.map (π₂ X Y)

lemma cycle_iff (x : (X.prod Y).E i) :
    (X.prod Y).Cycle x ↔ X.Cycle (fst x) ∧ Y.Cycle (snd x) :=
  ⟨fun h => ⟨cycle_fst h, cycle_snd h⟩, fun h => ext h.1 h.2⟩

@[simp] lemma cycle_mk (x : X.E i) (y : Y.E i) :
    (X.prod Y).Cycle (mk x y) ↔ X.Cycle x ∧ Y.Cycle y :=
  cycle_iff _

def lift (f : (Cx.Hom (Z) (X))) (g : (Cx.Hom (Z) (Y))) : (Cx.Hom (Z) (X.prod Y)) where
  f i := (f.f i).prod (g.f i)
  comm h x := ext (f.comm h x) (g.comm h x)

@[simp] lemma lift_f_apply (f : (Cx.Hom (Z) (X))) (g : (Cx.Hom (Z) (Y))) (z : Z.E i) :
    (lift f g).f i z = mk (f.f i z) (g.f i z) := rfl
@[simp] lemma π₁_lift (f : (Cx.Hom (Z) (X))) (g : (Cx.Hom (Z) (Y))) : (π₁ _ _).comp (lift f g) = f := rfl
@[simp] lemma π₂_lift (f : (Cx.Hom (Z) (X))) (g : (Cx.Hom (Z) (Y))) : (π₂ _ _).comp (lift f g) = g := rfl

def inl (X : Cx) (Y : Cx) : (Cx.Hom (X) (X.prod Y)) := lift (Hom.id X) 0
def inr (X : Cx) (Y : Cx) : (Cx.Hom (Y) (X.prod Y)) := lift 0 (Hom.id Y)

@[simp] lemma inl_f_apply (x : X.E i) : (inl X Y).f i x = mk x 0 := rfl
@[simp] lemma inr_f_apply (y : Y.E i) : (inr X Y).f i y = mk 0 y := rfl

def map {X' : Cx} {Y' : Cx} (f : (Cx.Hom (X) (X'))) (g : (Cx.Hom (Y) (Y'))) :
    (Cx.Hom (X.prod Y) (X'.prod Y')) :=
  lift (f.comp (π₁ _ _)) (g.comp (π₂ _ _))

@[simp] lemma fst_map {X' : Cx} {Y' : Cx} (f : (Cx.Hom (X) (X'))) (g : (Cx.Hom (Y) (Y'))) (z : (X.prod Y).E i) :
    fst ((map f g).f i z) = f.f i (fst z) := rfl
@[simp] lemma snd_map {X' : Cx} {Y' : Cx} (f : (Cx.Hom (X) (X'))) (g : (Cx.Hom (Y) (Y'))) (z : (X.prod Y).E i) :
    snd ((map f g).f i z) = g.f i (snd z) := rfl

section
variable [X.Scalar R] [Y.Scalar R]

@[simp] lemma linear_π₁ : (π₁ X Y).Linear R := fun _ _ _ => rfl
@[simp] lemma linear_π₂ : (π₂ X Y).Linear R := fun _ _ _ => rfl

lemma semilinear_lift [Z.Scalar S] {f : (Cx.Hom (Z) (X))} {g : (Cx.Hom (Z) (Y))} {σ : S →+* R}
    (hf : f.Semilinear σ) (hg : g.Semilinear σ) : (lift f g).Semilinear σ :=
  fun i r x => ext (hf i r x) (hg i r x)

lemma linear_lift [Z.Scalar R] {f : (Cx.Hom (Z) (X))} {g : (Cx.Hom (Z) (Y))}
    (hf : f.Linear R) (hg : g.Linear R) : (lift f g).Linear R :=
  semilinear_lift hf.semi hg.semi

@[simp] lemma linear_inl : (inl X Y).Linear R := linear_lift Hom.linear_id Hom.linear_zero
@[simp] lemma linear_inr : (inr X Y).Linear R := linear_lift Hom.linear_zero Hom.linear_id

end

lemma bdry_iff (x : (X.prod Y).E i) :
    (X.prod Y).Bdry x ↔ X.Bdry (fst x) ∧ Y.Bdry (snd x) :=
  ⟨fun h => ⟨h.map (π₁ X Y), h.map (π₂ X Y)⟩, by
    rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    exact ⟨mk y z, ext hy hz⟩⟩

def HEquiv (X : Cx) (Y : Cx) (i : ℤ) : (X.prod Y).H i ≃+ (X.H i × Y.H i) :=
  AddEquiv.ofBijective (((π₁ X Y).H i).prod ((π₂ X Y).H i)) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a
      obtain ⟨x, hx, rfl⟩ := cl_surj a
      simp [hx, Prod.ext_iff, cl_eq_zero hx, bdry_iff,
        cl_eq_zero (cycle_fst hx), cl_eq_zero (cycle_snd hx)]
    · rintro ⟨a,b⟩
      obtain ⟨x, hx, rfl⟩ := cl_surj a
      obtain ⟨y, hy, rfl⟩ := cl_surj b
      exact ⟨(X.prod Y).cl (mk x y), by simp [hx,hy]⟩)

lemma HEquiv_apply (a : (X.prod Y).H i) :
    HEquiv X Y i a = ((π₁ _ _).H i a, (π₂ _ _).H i a) := rfl

lemma H_ext {a b : (X.prod Y).H i}
    (h₁ : (π₁ _ _).H i a = (π₁ _ _).H i b)
    (h₂ : (π₂ _ _).H i a = (π₂ _ _).H i b) : a = b :=
  (HEquiv X Y i).injective (Prod.ext h₁ h₂)

instance [Subsingleton (X.E i)] [Subsingleton (Y.E i)] :
    Subsingleton ((X.prod Y).E i) :=
  ⟨fun _ _ => ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

end prod

/-! ## Products -/

variable {ι : Type*}

def pi (X : ι → Cx) : Cx where
  E i := .of (∀ a, (X a).E i)
  d h := AddMonoidHom.pi (fun a => ((X a).d h).comp (Pi.evalAddMonoidHom _ a))
  d_d _ _ _ := funext (fun _ => d_d ..)

namespace pi

variable {X : ι → Cx.{u}}

instance [∀ a, (X a).Scalar R] : (pi X).Scalar R where
  inst i := inferInstanceAs (Module R (∀ a, (X a).E i))
  d_smul _ _ _ := funext (fun _ => d_smul ..)

def mk (x : ∀ a, (X a).E i) : (pi X).E i := x

def eval (a : ι) : (pi X).E i →+ (X a).E i := Pi.evalAddMonoidHom _ a

lemma ext {x y : (pi X).E i} (h : ∀ a, eval a x = eval a y) : x = y := funext h

@[simp] lemma eval_mk (x : ∀ a, (X a).E i) (a : ι) : eval a (mk x) = x a := rfl
@[simp] lemma mk_eta (x : (pi X).E i) : mk (fun a => eval a x) = x := rfl

@[simp] lemma eval_d (h : i+1=j) (x : (pi X).E i) (a : ι) :
    eval a ((pi X).d h x) = (X a).d h (eval a x) := rfl
@[simp] lemma eval_smul [∀ a, (X a).Scalar R] (r : R) (x : (pi X).E i) (a : ι) :
    eval a (r • x) = r • eval a x := rfl

def π (X : ι → Cx) (a : ι) : (Cx.Hom (pi X) (X a)) where
  f _ := eval a
  comm _ _ := rfl
@[simp] lemma π_f (a : ι) : (π X a).f i = eval a := rfl

def lift (f : ∀ a, (Cx.Hom (Y) (X a))) : (Cx.Hom (Y) (pi X)) where
  f i := AddMonoidHom.pi (fun a => (f a).f i)
  comm h x := ext fun a => (f a).comm h x

@[simp] lemma eval_lift (f : ∀ a, (Cx.Hom (Y) (X a))) (x : Y.E i) (a : ι) :
    eval a ((lift f).f i x) = (f a).f i x := rfl
@[simp] lemma π_lift (f : ∀ a, (Cx.Hom (Y) (X a))) (a : ι) : (π X a).comp (lift f) = f a := rfl

def map {X' : ι → Cx} (f : ∀ a, (Cx.Hom (X a) (X' a))) : (Cx.Hom (pi X) (pi X')) :=
  lift fun a => (f a).comp (π X a)

@[simp] lemma eval_map {X' : ι → Cx} (f : ∀ a, (Cx.Hom (X a) (X' a))) (x : (pi X).E i) (a : ι) :
    eval a ((map f).f i x) = (f a).f i (eval a x) := rfl

section
variable [∀ a, (X a).Scalar R]

@[simp] lemma linear_π (a : ι) : (π X a).Linear R := fun _ _ _ => rfl
lemma semilinear_lift [Y.Scalar S] {σ : S →+* R} {f : ∀ a, (Cx.Hom (Y) (X a))}
    (hf : ∀ a, (f a).Semilinear σ) : (lift f).Semilinear σ :=
  fun i r x => ext fun a => hf a i r x

lemma linear_lift [Y.Scalar R] {f : ∀ a, (Cx.Hom (Y) (X a))}
    (hf : ∀ a, (f a).Linear R) : (lift f).Linear R :=
  semilinear_lift fun a => (hf a).semi

end

@[simp] lemma cycle_eval {x : (pi X).E i} (hx : (pi X).Cycle x) (a : ι) :
    (X a).Cycle (eval a x) :=
  hx.map (π X a)

lemma cycle_iff (x : (pi X).E i) :
    (pi X).Cycle x ↔ ∀ a, (X a).Cycle (eval a x) :=
  ⟨cycle_eval, fun h => ext h⟩

lemma bdry_iff (x : (pi X).E i) :
    (pi X).Bdry x ↔ ∀ a, (X a).Bdry (eval a x) := by
  refine ⟨fun h a => h.map (π X a), fun h => ?_⟩
  choose y hy using h
  exact ⟨mk y, ext hy⟩

def HEquiv (X : ι → Cx) (i : ℤ) : (pi X).H i ≃+ (∀ a, (X a).H i) :=
  AddEquiv.ofBijective (AddMonoidHom.pi fun a => (π X a).H i) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro m
      obtain ⟨x, hx, rfl⟩ := cl_surj m
      intro h
      rw [cl_eq_zero hx, bdry_iff]
      intro a
      rw [← cl_eq_zero (cycle_eval hx a)]
      exact ((π X a).H_cl hx).symm.trans (congrFun h a)
    · intro m
      choose x hx hx' using fun a => cl_surj (m a)
      have hc : (pi X).Cycle (mk x) := (cycle_iff _).mpr hx
      exact ⟨(pi X).cl (mk x), funext fun a => ((π X a).H_cl hc).trans (hx' a)⟩)

@[simp] lemma HEquiv_apply (m : (pi X).H i) (a : ι) :
    HEquiv X i m a = (π X a).H i m := rfl

lemma H_ext {m n : (pi X).H i} (h : ∀ a, (π X a).H i m = (π X a).H i n) : m = n :=
  (HEquiv X i).injective (funext h)

@[simp] lemma π_lift_H (f : ∀ a, (Cx.Hom (Y) (X a))) (m : Y.H i) (a : ι) :
    (π X a).H i ((lift f).H i m) = (f a).H i m := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, π_lift]

@[simp] lemma π_map_H {X' : ι → Cx} (f : ∀ a, (Cx.Hom (X a) (X' a))) (m : (pi X).H i) (a : ι) :
    (π X' a).H i ((map f).H i m) = (f a).H i ((π X a).H i m) := by simp [map]

lemma qiso_map {X' : ι → Cx} {f : ∀ a, (Cx.Hom (X a) (X' a))}
    (hf : ∀ a, (f a).Qiso) : (map f).Qiso := by
  intro i
  constructor
  · intro x y h
    apply H_ext
    intro a
    apply (hf a i).1
    rw [← π_map_H, ← π_map_H, h]
  · intro y
    choose x hx using fun a => (hf a i).2 ((π X' a).H i y)
    obtain ⟨m, rfl⟩ := (HEquiv X i).surjective x
    exact ⟨m, H_ext fun a => (π_map_H ..).trans (hx a)⟩

instance [∀ a, Subsingleton ((X a).E i)] : Subsingleton ((pi X).E i) :=
  ⟨fun _ _ => ext (fun _ => Subsingleton.elim _ _)⟩

end pi

/-! ## Single -/

/-- Support subgroup (all if p, zero otherwise). -/
def supported (p : Prop) (A : Type*) [AddCommGroup A] : AddSubgroup A := {
  carrier := {x | ¬p → x = 0}
  zero_mem' := fun _ => rfl
  , add_mem' hx hy hn := by rw [hx hn, hy hn, add_zero]
  neg_mem' hx hn := by rw [hx hn, neg_zero] }

def supportedSubmodule (R : Type*) [Ring R]
    (p : Prop) (A : Type*) [AddCommGroup A] [Module R A] : Submodule R A where
  __ := supported p A
  smul_mem' _ _ hx hn := by rw [hx hn, smul_zero]

/-- A group in degree n. -/
def single (n : ℤ) (A : Type*) [AddCommGroup A] : Cx where
  E i := .of (supported (i = n) A)
  d _ := 0
  d_d _ _ _ := rfl

namespace single

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {n : ℤ}

instance [Module R A] : (single n A).Scalar R where
  inst i := inferInstanceAs (Module R (supportedSubmodule R (i=n) A))
  d_smul _ r _ := Subtype.ext (smul_zero (A := A) r).symm

/-- Coordinate, valid any degree. -/
def val : (single n A).E i →+ A := (supported (i = n) A).subtype

lemma val_zero_of_ne (x : (single n A).E i) (h : i ≠ n) : val x = 0 := x.2 h

lemma ext {x y : (single n A).E i} (h : val x = val y) : x = y := Subtype.ext h

@[simp] lemma val_smul [Module R A] (r : R) (x : (single n A).E i) :
    val (r • x) = r • val x := rfl

lemma subsingleton (h : i ≠ n) : Subsingleton ((single n A).E i) :=
  ⟨fun x y => ext ((val_zero_of_ne x h).trans (val_zero_of_ne y h).symm)⟩

lemma isGE : (single n A).IsGE n := fun _ h => subsingleton h.ne
lemma isLE : (single n A).IsLE n := fun _ h => subsingleton h.ne'

def mk' (x : A) (h : i ≠ n → x = 0) : (single n A).E i := ⟨x, h⟩
@[simp] lemma val_mk' (x : A) (h : i ≠ n → x = 0) : val (mk' x h) = x := rfl

def mk (n : ℤ) : A →+ (single n A).E n where
  toFun x := mk' x fun hn => (hn rfl).elim
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma val_mk (n : ℤ) (x : A) : val (mk n x) = x := rfl
@[simp] lemma mk_val (x : (single n A).E n) : mk n (val x) = x := rfl

@[simp] lemma d (h : i+1=j) : (single n A).d h = 0 := rfl
@[simp] lemma cycle (x : (single n A).E i) : (single n A).Cycle x := rfl
@[simp] lemma bdry (x : (single n A).E i) : (single n A).Bdry x ↔ x = 0 := by
  simp [Bdry, eq_comm]

def map (n : ℤ) (f : A →+ B) : (Cx.Hom (single n A) (single n B)) where
  f _ := {
    toFun := fun x => mk' (f (val x)) (fun h => by rw [val_zero_of_ne x h, map_zero])
    map_zero' := ext (map_zero f)
    map_add' _ _ := ext (map_add f _ _) }
  comm _ _ := by apply single.ext; simp

@[simp] lemma val_map (f : A →+ B) (x : (single n A).E i) :
    val ((map n f).f i x) = f (val x) := rfl
@[simp] lemma map_mk (f : A →+ B) (x : A) :
    (map n f).f n (mk n x) = mk n (f x) := rfl
@[simp] lemma map_id : map n (AddMonoidHom.id A) = Hom.id _ := rfl
@[simp] lemma map_comp (f : A →+ B) (g : B →+ C) :
    map n (g.comp f) = (map n g).comp (map n f) := rfl

lemma semilinear_map [Module R A] [Module S B] {σ : R →+* S} {f : A →+ B}
    (h : ∀ (r : R) x, f (r • x) = σ r • f x) : (map n f).Semilinear σ :=
  fun _ r x => ext (h r (val x))

lemma linear_map [Module R A] [Module R B] {f : A →+ B}
    (h : ∀ (r : R) x, f (r • x) = r • f x) : (map n f).Linear R :=
  semilinear_map (σ := RingHom.id R) h

def desc (f : A →+ X.E n) (hf : ∀ a, X.Cycle (f a)) : (Cx.Hom (single n A) (X)) where
  f i := if h : i = n then h.symm ▸ f.comp (val (i := n) (n := n)) else 0
  comm {i j} h x := by
    rw [d, AddMonoidHom.zero_apply, map_zero]
    by_cases hi : i = n
    · subst i
      rw [dite_eq_left rfl]
      exact (hf _).d_zero h
    · simp [hi]

@[simp] lemma desc_f (f : A →+ X.E n) (hf : ∀ a, X.Cycle (f a)) :
    (desc f hf).f n = f.comp val := by
  unfold desc; simp

lemma desc_ext {f g : (Cx.Hom (single n A) (X))} (h : ∀ x, f.f n (mk n x) = g.f n (mk n x)) : f = g := by
  apply Cx.Hom.ext; intro i x
  by_cases hi : i = n
  · subst i; exact h (val x)
  · have := subsingleton (A := A) hi
    rw [Subsingleton.elim x 0, map_zero, map_zero]

def lift (f : X.E n →+ A) (hf : ∀ x, X.Bdry x → f x = 0) : (Cx.Hom (X) (single n A)) where
  f i := if h : i = n then h.symm ▸ (mk n).comp f else 0
  comm {i j} h x := by
    rw [d, AddMonoidHom.zero_apply]
    by_cases hj : j = n
    · subst hj; simp [hf]
    · simp [hj]

@[simp] lemma lift_f (f : X.E n →+ A) (hf : ∀ x, X.Bdry x → f x = 0) :
    (lift f hf).f n = (mk n).comp f := by
  unfold lift; simp

lemma lift_ext {f g : (Cx.Hom (X) (single n A))} (h : ∀ x, val (f.f n x) = val (g.f n x)) : f = g := by
  apply Hom.ext
  intro i x
  by_cases hi : i = n
  · subst i; exact ext (h x)
  · have := subsingleton (A := A) hi
    exact Subsingleton.elim _ _

def HEquiv (n : ℤ) (A : Type*) [AddCommGroup A] : (single n A).H n ≃+ A := by
  let f := (single n A).desc (fun x : (single n A).E n => val x)
    (by simp) (by simp)
  exact {
    f with
    invFun := fun a => (single n A).cl (mk n a)
    left_inv := by
      intro a
      obtain ⟨x, hx, rfl⟩ := cl_surj a
      simp [f]
    right_inv := by intro a; simp [f] }

@[simp] lemma HEquiv_cl (x : (single n A).E n) :
    HEquiv n A ((single n A).cl x) = val x := by
  simp [HEquiv]

lemma HEquiv_symm_apply (a : A) :
    (HEquiv n A).symm a = (single n A).cl (mk n a) := rfl

@[simp] lemma HEquiv_smul [Module R A] (r : R) (x : (single n A).H n) :
    HEquiv n A (r • x) = r • HEquiv n A x := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  rw [← cl_smul _ hx, HEquiv_cl, HEquiv_cl, val_smul]

def pairing {m l : ℤ} (h : m+n=l) (f : A →+ B →+ C) :
    Pairing (single m A) (single n B) (single l C) where
  f {i j k} g := biAdd
    (fun x y => mk' (f (val x) (val y)) (by
      intro hk
      by_cases hi : i = m
      · rw [val_zero_of_ne y (by omega), map_zero]
      · simp [val_zero_of_ne x hi]))
    (by intros; apply single.ext; simp) (by intros; apply single.ext; simp)
  leibniz _ _ _ _ _ _ := by apply single.ext; simp

@[simp] lemma val_pairing {m l : ℤ} (h : m+n=l) (f : A →+ B →+ C) (g : i+j=k)
    (x : (single m A).E i) (y : (single n B).E j) :
    val ((pairing h f).f g x y) = f (val x) (val y) := rfl

/-- Multiplication pairing. -/
def mul (R : Type*) [Ring R] : Pairing (single 0 R) (single 0 R) (single 0 R) :=
  pairing rfl (biAdd (· * ·) add_mul mul_add)

@[simp] lemma val_mul (g : i+j=k) (x : (single 0 R).E i) (y : (single 0 R).E j) :
    val ((mul R).f g x y) = val x * val y := rfl

lemma mul_dga : (mul R).DGA (mk 0 1) where
  assoc := by unfold Pairing.Assoc; intros; apply single.ext; simp [mul_assoc]
  cycle_one := cycle _
  one_mul _ := by apply single.ext; simp
  mul_one _ := by apply single.ext; simp

lemma flip_mul {R : Type*} [CommRing R] : (mul R).flip = mul R := by
  apply Cx.Pairing.ext; intro i j k h x y
  apply single.ext
  by_cases hi : i = 0
  · subst i; simp [mul_comm]
  · simp [val_zero_of_ne x hi]

lemma bilinear_mul {R : Type*} [CommRing R] : (mul R).Bilinear R := by
  constructor
  · intro i j k h r x y; apply single.ext; simp [mul_assoc]
  · intro i j k h r x y; apply single.ext; simp [mul_left_comm]

end single

end OAI.NumberTheory.Transcendence.Cx

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Cx.Shift
section

/-!
# Degree change and shift

`(X.shift n).E i` is definitionally `X.E (i+n)`. However, use `shift.val`,
`shift.mk` rather than quietly exploiting the definitional equality:
that way rewriting and the simplifier know which complex each term belongs to.
-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {i j k l : ℤ}
  {R S : Type*} [Ring R] [Ring S]

/-! ## Degree transports -/

def reindex (X : Cx) (h : i = j) : X.E i →+ X.E j := by
  subst j; exact AddMonoidHom.id _

@[simp] lemma reindex_refl (x : X.E i) : X.reindex rfl x = x := rfl
@[simp] lemma reindex_reindex (g : j = k) (h : i = j) (x : X.E i) :
    X.reindex g (X.reindex h x) = X.reindex (h.trans g) x := by subst j k; rfl
lemma bijective_reindex (h : i = j) : Function.Bijective (X.reindex h) := by
  subst j; exact Function.bijective_id
@[simp] lemma reindex_eq_zero (h : i = j) (x : X.E i) :
    X.reindex h x = 0 ↔ x = 0 := by subst j; rfl
@[simp] lemma reindex_smul [X.Scalar R] (h : i = j) (r : R) (x : X.E i) :
    X.reindex h (r • x) = r • X.reindex h x := by subst j; rfl

@[simp] lemma d_reindex (g : j+1=k) (h : i=j) (x : X.E i) :
    X.d g (X.reindex h x) = X.d (by omega) x := by subst i; rfl
@[simp] lemma reindex_d (g : j=k) (h : i+1=j) (x : X.E i) :
    X.reindex g (X.d h x) = X.d (by omega) x := by subst k; rfl
@[simp] lemma cycle_reindex (h : i=j) (x : X.E i) :
    X.Cycle (X.reindex h x) ↔ X.Cycle x := by subst i; rfl
@[simp] lemma bdry_reindex (h : i=j) (x : X.E i) :
    X.Bdry (X.reindex h x) ↔ X.Bdry x := by subst i; rfl

@[simp] lemma Hom.f_reindex (f : (Cx.Hom (X) (Y))) (h : i=j) (x : X.E i) :
    f.f j (X.reindex h x) = Y.reindex h (f.f i x) := by subst j; rfl

namespace Pairing
variable (p : Pairing X Y Z)

@[simp] lemma reindex_f (h : k=l) (g : i+j=k) (x : X.E i) (y : Y.E j) :
    Z.reindex h (p.f g x y) = p.f (by omega) x y := by subst l; rfl
@[simp] lemma f_reindex_left (h : l+j=k) (g : i=l) (x : X.E i) (y : Y.E j) :
    p.f h (X.reindex g x) y = p.f (by omega) x y := by subst i; rfl
@[simp] lemma f_reindex_right (h : i+l=k) (g : j=l) (x : X.E i) (y : Y.E j) :
    p.f h x (Y.reindex g y) = p.f (by omega) x y := by subst j; rfl
end Pairing

def reindexH (X : Cx) (h : i = j) : X.H i →+ X.H j := by
  subst j; exact AddMonoidHom.id _

@[simp] lemma reindexH_refl (x : X.H i) : X.reindexH rfl x = x := rfl
@[simp] lemma reindexH_reindexH (g : j = k) (h : i = j) (x : X.H i) :
    X.reindexH g (X.reindexH h x) = X.reindexH (h.trans g) x := by subst j k; rfl
lemma bijective_reindexH (h : i = j) : Function.Bijective (X.reindexH h) := by
  subst j; exact Function.bijective_id
@[simp] lemma reindexH_eq_zero (h : i = j) (x : X.H i) :
    X.reindexH h x = 0 ↔ x = 0 := by subst j; rfl
@[simp] lemma reindexH_smul [X.Scalar R] (h : i = j) (r : R) (x : X.H i) :
    X.reindexH h (r • x) = r • X.reindexH h x := by subst j; rfl

@[simp] lemma Hom.H_reindexH (f : (Cx.Hom (X) (Y))) (h : i=j) (x : X.H i) :
    f.H j (X.reindexH h x) = Y.reindexH h (f.H i x) := by subst j; rfl

namespace Pairing
variable (p : Pairing X Y Z)

@[simp] lemma reindexH_H (h : k=l) (g : i+j=k) (x : X.H i) (y : Y.H j) :
    Z.reindexH h (p.H g x y) = p.H (by omega) x y := by subst l; rfl
@[simp] lemma H_reindexH_left (h : l+j=k) (g : i=l) (x : X.H i) (y : Y.H j) :
    p.H h (X.reindexH g x) y = p.H (by omega) x y := by subst i; rfl
@[simp] lemma H_reindexH_right (h : i+l=k) (g : j=l) (x : X.H i) (y : Y.H j) :
    p.H h x (Y.reindexH g y) = p.H (by omega) x y := by subst j; rfl
end Pairing

lemma cl_reindex (h : i=j) (x : X.E i) :
    X.cl (X.reindex h x) = X.reindexH h (X.cl x) := by subst j; rfl

@[simp] lemma reindexH_cl (h : i=j) (x : X.E i) :
    X.reindexH h (X.cl x) = X.cl (X.reindex h x) := (cl_reindex h x).symm

/-! ## Shift -/

def shift (X : Cx) (n : ℤ) : Cx where
  E i := X.E (i+n)
  d h := sign n • X.d (by omega)
  d_d _ _ _ := by simp

variable {n : ℤ}

instance [X.Scalar R] : (X.shift n).Scalar R where
  inst i := inferInstanceAs (Module R (X.E (i+n)))
  d_smul {i j} h r x := by
    change X.E (i+n) at x
    change sign n • X.d (by omega : (i+n)+1=j+n) (r • x) = _
    rw [d_smul, smul_comm]
    rfl

namespace shift

def val : (X.shift n).E i →+ X.E (i+n) := AddMonoidHom.id _

def mk (h : i+n=j) : X.E j →+ (X.shift n).E i := X.reindex h.symm

lemma bijective_val :
    Function.Bijective (val (X := X) (n := n) (i := i)) := Function.bijective_id

@[simp] lemma val_mk (h : i+n=j) (x : X.E j) : val (mk h x) = X.reindex h.symm x := rfl
@[simp] lemma mk_val (x : (X.shift n).E i) : mk rfl (val x) = x := rfl

lemma ext {x y : (X.shift n).E i} (h : val x = val y) : x = y := h

@[simp] lemma val_smul [X.Scalar R] (r : R) (x : (X.shift n).E i) :
    val (r • x) = r • val x := rfl
@[simp] lemma mk_smul [X.Scalar R] (h : i+n=j) (r : R) (x : X.E j) :
    mk h (r • x) = r • mk h x := by subst j; rfl

@[simp] lemma val_reindex (h : i=j) (x : (X.shift n).E i) :
    val ((X.shift n).reindex h x) = X.reindex (by omega) (val x) := by subst i; rfl

@[simp] lemma val_d (h : i+1=j) (x : (X.shift n).E i) :
    val ((X.shift n).d h x) = sign n • X.d (by omega) (val x) := rfl

@[simp] lemma cycle_val (x : (X.shift n).E i) :
    X.Cycle (val x) ↔ (X.shift n).Cycle x := by
  rw [cycle_iff (by omega : i+n+1=(i+1)+n)]
  apply Iff.symm
  unfold Cycle
  rw [← bijective_val.1.eq_iff, val_d, map_zero, sign_smul_eq_zero]

@[simp] lemma cycle_mk (h : i+n=j) (x : X.E j) :
    (X.shift n).Cycle (mk h x) ↔ X.Cycle x := by rw [← cycle_val]; simp

@[simp] lemma bdry_val (x : (X.shift n).E i) :
    X.Bdry (val x) ↔ (X.shift n).Bdry x := by
  have g : (i-1)+n=i+n-1 := by omega
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨sign n • mk g y, bijective_val.1 ?_⟩
    rw [map_zsmul, map_zsmul, val_d]
    simpa
  · rintro ⟨y,rfl⟩
    rw [val_d]
    exact (bdry_d ..).zsmul _

def forward (h : i+n=j) : (X.shift n).H i →+ X.H j :=
  (X.shift n).desc (fun x => X.reindexH h (X.cl (val x)))
    (by intro x y hx hy; simp [hx,hy])
    (fun x hx => by
      have b := (bdry_val x).mpr hx
      rw [(cl_eq_zero b.cycle).mpr b, map_zero])

lemma forward_cl (h : i+n=j) {x : (X.shift n).E i} (hx : (X.shift n).Cycle x) :
    forward h ((X.shift n).cl x) = X.reindexH h (X.cl (val x)) := desc_cl _ _ _ hx

def HEquiv (X : Cx) (h : i+n=j) : (X.shift n).H i ≃+ X.H j :=
  AddEquiv.ofBijective (forward h) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a
      obtain ⟨x,hx,rfl⟩ := cl_surj a
      rw [forward_cl _ hx, reindexH_eq_zero, cl_eq_zero ((cycle_val x).mpr hx), bdry_val, cl_eq_zero hx]
      exact id
    · intro a
      obtain ⟨x,hx,rfl⟩ := cl_surj a
      exact ⟨(X.shift n).cl (mk h x), by rw [forward_cl _ (by simp [hx])]; simp⟩)

@[simp] lemma HEquiv_cl (h : i+n=j) {x : (X.shift n).E i} (hx : (X.shift n).Cycle x) :
    HEquiv X h ((X.shift n).cl x) = X.reindexH h (X.cl (val x)) := forward_cl _ hx

@[simp] lemma HEquiv_symm_cl (h : i+n=j) {x : X.E j} (hx : X.Cycle x) :
    (HEquiv X h).symm (X.cl x) = (X.shift n).cl (mk h x) :=
  (HEquiv X h).injective (by simp [hx])

@[simp] lemma HEquiv_smul [X.Scalar R] (h : i+n=j) (r : R) (a : (X.shift n).H i) :
    HEquiv X h (r • a) = r • HEquiv X h a := by
  obtain ⟨x,hx,rfl⟩ := cl_surj a
  rw [← cl_smul _ hx, HEquiv_cl _ (hx.smul r), HEquiv_cl _ hx, val_smul,
    cl_smul _ ((cycle_val _).mpr hx), reindexH_smul]

@[simp] lemma reindexH_HEquiv (g : j=k) (h : i+n=j) (a : (X.shift n).H i) :
    X.reindexH g (HEquiv X h a) = HEquiv X (by omega) a := by subst k; rfl

instance [Subsingleton (X.E (i+n))] : Subsingleton ((X.shift n).E i) :=
  inferInstanceAs (Subsingleton (X.E (i+n)))

end shift

lemma IsGE.shift {b : ℤ} (h : X.IsGE b) (n : ℤ) : (X.shift n).IsGE (b-n) :=
  fun i _ => h (i+n) (by omega)

lemma IsLE.shift {b : ℤ} (h : X.IsLE b) (n : ℤ) : (X.shift n).IsLE (b-n) :=
  fun i _ => h (i+n) (by omega)

namespace Hom
open Cx.shift

def shift (f : (Cx.Hom (X) (Y))) (n : ℤ) : (Cx.Hom (X.shift n) (Y.shift n)) where
  f i := f.f (i+n)
  comm {i j} h x := by
    change sign n • Y.d (by omega : (i+n)+1=j+n) (f.f _ x) =
      f.f _ (sign n • X.d _ x)
    erw [f.comm, map_zsmul]

@[simp] lemma val_shift (f : (Cx.Hom (X) (Y))) (x : (X.shift n).E i) :
    val ((f.shift n).f i x) = f.f _ (val x) := rfl

@[simp] lemma HEquiv_shift (f : (Cx.Hom (X) (Y))) (h : i+n=j) (a : (X.shift n).H i) :
    HEquiv Y h ((f.shift n).H i a) = f.H j (HEquiv X h a) := by
  obtain ⟨x,hx,rfl⟩ := cl_surj a
  simp [hx]

@[simp] lemma shift_id : (id X).shift n = id _ := rfl
@[simp] lemma shift_comp (g : (Cx.Hom (Y) (Z))) (f : (Cx.Hom (X) (Y))) :
    (g.comp f).shift n = (g.shift n).comp (f.shift n) := rfl
@[simp] lemma shift_zero : (0 : (Cx.Hom (X) (Y))).shift n = 0 := rfl
@[simp] lemma shift_add (f g : (Cx.Hom (X) (Y))) : (f + g).shift n = f.shift n + g.shift n := rfl

lemma Semilinear.shift [X.Scalar R] [Y.Scalar S] {σ : R →+* S}
    {f : (Cx.Hom (X) (Y))} (hf : f.Semilinear σ) (n : ℤ) : (f.shift n).Semilinear σ :=
  fun i => hf (i+n)

lemma Linear.shift [X.Scalar R] [Y.Scalar R]
    {f : (Cx.Hom (X) (Y))} (hf : f.Linear R) (n : ℤ) : (f.shift n).Linear R :=
  fun i => hf (i+n)

lemma bijective_shift_H_iff (f : (Cx.Hom (X) (Y))) (h : i+n=j) :
    Function.Bijective ((f.shift n).H i) ↔ Function.Bijective (f.H j) := by
  rw [← Function.Bijective.of_comp_iff' (HEquiv Y h).bijective,
    ← Function.Bijective.of_comp_iff _ (HEquiv X h).bijective]
  simp only [Function.comp_def, HEquiv_shift]

@[simp] lemma qiso_shift (f : (Cx.Hom (X) (Y))) : (f.shift n).Qiso ↔ f.Qiso :=
  ⟨fun h i => (f.bijective_shift_H_iff (sub_add_cancel i n)).mp (h _),
   fun h _ => (f.bijective_shift_H_iff rfl).mpr (h _)⟩

end Hom

/-! ## Shift of pairings -/

namespace Pairing
open Cx.shift

def shiftLeft (p : Pairing X Y Z) (n : ℤ) : Pairing (X.shift n) Y (Z.shift n) where
  f h := biAdd (fun x y => shift.mk rfl (p.f (by omega) (val x) y)) (by simp) (by simp)
  leibniz {i j k i' j' k'} h hi hj hk x y := by
    apply shift.ext
    simp only [biAdd_apply, map_add, map_zsmul, val_d, val_mk, reindex_refl]
    rw [p.leibniz _ (by omega : (i+n)+1 = i'+n) hj, sign_add]
    simp only [smul_add, AddMonoidHom.smul_apply]
    rw [mul_comm (sign i), mul_smul, sign_smul_sign_smul]

@[simp] lemma val_shiftLeft (p : Pairing X Y Z) (h : i+j=k)
    (x : (X.shift n).E i) (y : Y.E j) :
    val ((p.shiftLeft n).f h x y) = p.f (by omega) (val x) y :=
  rfl

def shiftRight (p : Pairing X Y Z) (n : ℤ) : Pairing X (Y.shift n) (Z.shift n) :=
  (p.flip.shiftLeft n).flip

@[simp] lemma val_shiftRight (p : Pairing X Y Z) (h : i+j=k)
    (x : X.E i) (y : (Y.shift n).E j) :
    val ((p.shiftRight n).f h x y) =
      sign (n*i) • p.f (by omega) x (val y) := by
  rw [shiftRight, flip_f_apply, map_zsmul, val_shiftLeft, flip_f_apply, add_mul, sign_add, mul_comm j i, mul_smul, sign_smul_sign_smul]

lemma Bilinear.shiftLeft [X.Scalar R] [Y.Scalar R] [Z.Scalar R]
    {p : Pairing X Y Z} (hp : p.Bilinear R) (n : ℤ) : (p.shiftLeft n).Bilinear R := by
  constructor
  · intro i j k h r x y; apply shift.ext; simp; rw [hp.left]
  · intro i j k h r x y; apply shift.ext; simp; rw [hp.right]

lemma Bilinear.shiftRight [X.Scalar R] [Y.Scalar R] [Z.Scalar R]
    {p : Pairing X Y Z} (hp : p.Bilinear R) (n : ℤ) : (p.shiftRight n).Bilinear R :=
  (hp.flip.shiftLeft n).flip

lemma HEquiv_shiftLeft (p : Pairing X Y Z) {a b : ℤ} (w : k+n=b) (h : i+j=k) (g : i+n=a)
    (x : (X.shift n).H i) (y : Y.H j) :
    HEquiv Z w ((p.shiftLeft n).H h x y) = p.H (by omega) (HEquiv X g x) y := by
  subst a b
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  obtain ⟨y,hy,rfl⟩ := cl_surj y
  simp [hx,hy]

lemma HEquiv_shiftRight (p : Pairing X Y Z) {a b : ℤ} (w : k+n=b) (h : i+j=k) (g : j+n=a)
    (x : X.H i) (y : (Y.shift n).H j) :
    HEquiv Z w ((p.shiftRight n).H h x y) =
      sign (n*i) • p.H (by omega) x (HEquiv Y g y) := by
  subst a b
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  obtain ⟨y,hy,rfl⟩ := cl_surj y
  simp [hx,hy]

end Pairing

/-! ## Isomorphisms -/

namespace Hom

def inverse (f : (Cx.Hom (X) (Y))) (h : ∀ i, Function.Bijective (f.f i)) : (Cx.Hom (Y) (X)) where
  f i := (AddEquiv.ofBijective (f.f i) (h i)).symm.toAddMonoidHom
  comm {i j} g x := by
    have hh i (x : Y.E i) :
        f.f i ((AddEquiv.ofBijective (f.f i) (h i)).symm.toAddMonoidHom x) = x :=
      (AddEquiv.ofBijective (f.f i) (h i)).apply_symm_apply _
    apply (h j).1
    rw [← f.comm, hh, hh]

@[simp] lemma f_inverse_apply (f : (Cx.Hom (X) (Y))) (h : ∀ i, Function.Bijective (f.f i)) (x : Y.E i) :
    f.f i ((f.inverse h).f i x) = x :=
  (AddEquiv.ofBijective (f.f i) (h i)).apply_symm_apply _
@[simp] lemma inverse_f_apply (f : (Cx.Hom (X) (Y))) (h : ∀ i, Function.Bijective (f.f i)) (x : X.E i) :
    (f.inverse h).f i (f.f i x) = x :=
  (AddEquiv.ofBijective (f.f i) (h i)).symm_apply_apply _

lemma Linear.inverse [X.Scalar R] [Y.Scalar R] {f : (Cx.Hom (X) (Y))} (hf : f.Linear R)
    (h : ∀ i, Function.Bijective (f.f i)) : (f.inverse h).Linear R := by
  intro i r x
  apply (h i).1
  simp [hf.map_smul]

def toIso {Y : Cx.{u}} (f : (Cx.Hom (X) (Y))) (h : ∀ i, Function.Bijective (f.f i)) : X ≅ Y where
  hom := f
  inv := f.inverse h
  hom_inv_id := ext fun _ => inverse_f_apply f h
  inv_hom_id := ext fun _ => f_inverse_apply f h

end Hom

section
variable {Y : Cx.{u}}

@[simp] lemma iso_hom_inv_apply (e : X ≅ Y) (x : X.E i) :
    e.inv.f i (e.hom.f i x) = x :=
  congrArg (fun f => f.f i x) e.hom_inv_id

@[simp] lemma iso_inv_hom_apply (e : X ≅ Y) (y : Y.E i) :
    e.hom.f i (e.inv.f i y) = y :=
  iso_hom_inv_apply e.symm y

lemma iso_bijective (e : X ≅ Y) (i : ℤ) : Function.Bijective (e.hom.f i) :=
  Function.bijective_iff_has_inverse.mpr ⟨_, iso_hom_inv_apply e, iso_inv_hom_apply e⟩

lemma iso_qiso (e : X ≅ Y) : e.hom.Qiso := Hom.qiso_of_bijective _ (iso_bijective e)

lemma linear_iso_inv [X.Scalar R] [Y.Scalar R] (e : X ≅ Y) (h : e.hom.Linear R) :
    e.inv.Linear R := by
  intro i r y
  apply (iso_bijective e i).1
  simp [h.map_smul]

end

/-! ## Canonical isos of shifts -/

open shift

def shiftZero (X : Cx) : X.shift 0 ≅ X where
  hom := {
    f i := (X.reindex (add_zero i)).comp val
    comm _ _ := by simp }
  inv := {
    f i := shift.mk (add_zero i)
    comm _ _ := by apply shift.ext; simp }
  hom_inv_id := by apply Cx.Hom.ext; intro i x; apply shift.ext; simp
  inv_hom_id := by apply Cx.Hom.ext; intro i x; simp

@[simp] lemma shiftZero_hom_f : X.shiftZero.hom.f i = (X.reindex (add_zero i)).comp val := rfl
@[simp] lemma shiftZero_inv_f : X.shiftZero.inv.f i = shift.mk (add_zero i) := rfl

def shiftAdd (X : Cx) {m n k : ℤ} (h : m+n=k) :
    (X.shift m).shift n ≅ X.shift k where
  hom := {
    f i := (shift.mk (by omega)).comp (val.comp val)
    comm _ _ := by apply shift.ext; simp [← h, sign_add, mul_smul, smul_comm (sign m) (sign n)] }
  inv := {
    f i := (shift.mk rfl).comp ((shift.mk rfl).comp ((X.reindex (by omega)).comp val))
    comm _ _ := by apply shift.ext; apply shift.ext; simp [← h, sign_add, mul_smul, smul_comm (sign m) (sign n)] }
  hom_inv_id := by apply Cx.Hom.ext; intro i x; apply shift.ext; apply shift.ext; simp
  inv_hom_id := by apply Cx.Hom.ext; intro i x; apply shift.ext; simp

variable {m : ℤ}

@[simp] lemma shiftAdd_hom_f (h : m+n=k) :
    (X.shiftAdd h).hom.f i = (shift.mk (by omega)).comp (val.comp val) := rfl
@[simp] lemma shiftAdd_inv_f (h : m+n=k) :
    (X.shiftAdd h).inv.f i =
      (shift.mk rfl).comp ((shift.mk rfl).comp ((X.reindex (by omega)).comp val)) := rfl

@[simp] lemma linear_shiftAdd_hom [X.Scalar R] (h : m+n=k) :
    (X.shiftAdd h).hom.Linear R := by intro i r x; simp
@[simp] lemma linear_shiftAdd_inv [X.Scalar R] (h : m+n=k) :
    (X.shiftAdd h).inv.Linear R := by intro i r x; simp
@[simp] lemma linear_shiftZero_hom [X.Scalar R] :
    X.shiftZero.hom.Linear R := by intro i r x; simp
@[simp] lemma linear_shiftZero_inv [X.Scalar R] :
    X.shiftZero.inv.Linear R := by intro i r x; simp

end OAI.NumberTheory.Transcendence.Cx

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Cx.Exact
section

/-!
# Cohomology LES for short exact sequences

`s : ShortExact f g`, fields inj, exact, surj. Use `s.δ` (computation via
`s.δ_cl` and `s.lift_class`), `s.naturality`, `s.les`. Also compatibility
with pairings, shifts and scalars.

`LES f g δ` in general consists of three `Function.Exact` facts.
`LES.Maps` expresses commutative squares of such sequences; `.left`,
`.mid`, `.right` transfer bijectivity via the five lemma. For example
if `s` and `s'` are short exact sequences with vertical comparison
maps `a b c` commuting with both arrows via `u v`, a quasi-isomorphism
proof for `b` follows from the analogous proofs for `a c` via
`(s.maps s' a b c u v).mid ha hc`.
-/

section
noncomputable section

universe u v w u' v' w' t
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

section
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

lemma surj_of_exact_zero {f : A →+ B} {g : B →+ C}
    (e : Function.Exact f g) (h : Subsingleton C) :
    Function.Surjective f :=
  fun b => (e b).mp (h.elim ..)

lemma inj_of_exact_zero {f : A →+ B} {g : B →+ C}
    (e : Function.Exact f g) (h : Subsingleton A) :
    Function.Injective g := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨a, rfl⟩ := (e b).mp hb
  rw [h.elim a 0, map_zero]

lemma zero_of_exact_zero {f : A →+ B} {g : B →+ C}
    (e : Function.Exact f g) (h : Subsingleton A) (k : Subsingleton C) :
    Subsingleton B :=
  ⟨fun _ _ => inj_of_exact_zero e h (k.elim ..)⟩

lemma zero_of_exact_surj_inj {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    {u : U →+ A} {f : A →+ B} {g : B →+ C} {v : C →+ V}
    (l : Function.Exact u f) (m : Function.Exact f g) (r : Function.Exact g v)
    (hu : Function.Surjective u) (hv : Function.Injective v) : Subsingleton B := by
  suffices h : ∀ b : B, b = 0 from ⟨fun b c => (h b).trans (h c).symm⟩
  intro b
  obtain ⟨a, rfl⟩ := (m b).mp (hv (by rw [r.apply_apply_eq_zero, map_zero]))
  exact (l a).mpr (hu a)

end

section
variable {A : ℤ → Type u} {B : ℤ → Type v} {C : ℤ → Type w}
  [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]

/-- Exactness of a long exact sequence. -/
structure LES (f : ∀ i, A i →+ B i) (g : ∀ i, B i →+ C i)
    (δ : ∀ ⦃i j⦄, i+1=j → C i →+ A j) : Prop where
  left ⦃i j⦄ (h : i+1=j) : Function.Exact (δ h) (f j)
  mid (i : ℤ) : Function.Exact (f i) (g i)
  right ⦃i j⦄ (h : i+1=j) : Function.Exact (g i) (δ h)

namespace LES
variable {f : ∀ i, A i →+ B i} {g : ∀ i, B i →+ C i}
    {δ : ∀ ⦃i j⦄, i+1=j → C i →+ A j}

lemma bijective_f_iff (e : LES f g δ) :
    (∀ i, Function.Bijective (f i)) ↔ ∀ i, Subsingleton (C i) :=
  ⟨fun h i => zero_of_exact_surj_inj (e.mid i) (e.right rfl) (e.left rfl) (h _).2 (h _).1,
   fun h i => ⟨inj_of_exact_zero (e.left (sub_add_cancel i 1)) (h _),
     surj_of_exact_zero (e.mid i) (h _)⟩⟩

lemma bijective_g_iff (e : LES f g δ) :
    (∀ i, Function.Bijective (g i)) ↔ ∀ i, Subsingleton (A i) :=
  ⟨fun h i => zero_of_exact_surj_inj (e.right (sub_add_cancel i 1))
    (e.left (sub_add_cancel i 1)) (e.mid i) (h _).2 (h _).1,
   fun h i => ⟨inj_of_exact_zero (e.mid i) (h _), surj_of_exact_zero (e.right rfl) (h _)⟩⟩

lemma bijective_δ_iff (e : LES f g δ) :
    (∀ ⦃i j⦄ (h : i+1=j), Function.Bijective (δ h)) ↔ ∀ i, Subsingleton (B i) :=
  ⟨fun h i => zero_of_exact_surj_inj (e.left (sub_add_cancel i 1))
    (e.mid i) (e.right rfl) (h _).2 (h _).1,
   fun h _ _ t => ⟨inj_of_exact_zero (e.right t) (h _), surj_of_exact_zero (e.left t) (h _)⟩⟩

variable {A' : ℤ → Type u'} {B' : ℤ → Type v'} {C' : ℤ → Type w'}
  [∀ i, AddCommGroup (A' i)] [∀ i, AddCommGroup (B' i)] [∀ i, AddCommGroup (C' i)]
  {f' : ∀ i, A' i →+ B' i} {g' : ∀ i, B' i →+ C' i}
  {δ' : ∀ ⦃i j⦄, i+1=j → C' i →+ A' j}

structure Maps (_e : LES f g δ) (_e' : LES f' g' δ')
    (a : ∀ i, A i →+ A' i) (b : ∀ i, B i →+ B' i) (c : ∀ i, C i →+ C' i) : Prop where
  comm_f (i : ℤ) : (f' i).comp (a i) = (b i).comp (f i)
  comm_g (i : ℤ) : (g' i).comp (b i) = (c i).comp (g i)
  comm_δ ⦃i j⦄ (h : i+1=j) : (δ' h).comp (c i) = (a j).comp (δ h)

namespace Maps
variable {e : LES f g δ} {e' : LES f' g' δ'}
  {a : ∀ i, A i →+ A' i} {b : ∀ i, B i →+ B' i} {c : ∀ i, C i →+ C' i}

lemma left (m : e.Maps e' a b c)
    (hb : ∀ i, Function.Bijective (b i)) (hc : ∀ i, Function.Bijective (c i))
    (i : ℤ) : Function.Bijective (a i) :=
  let h := sub_add_cancel i 1
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (m.comm_g _) (m.comm_δ h) (m.comm_f i) (m.comm_g i)
    (e.right h) (e.left h) (e.mid i) (e'.right h) (e'.left h) (e'.mid i)
    (hb _).2 (hc _) (hb _) (hc _).1

lemma mid (m : e.Maps e' a b c)
    (ha : ∀ i, Function.Bijective (a i)) (hc : ∀ i, Function.Bijective (c i))
    (i : ℤ) : Function.Bijective (b i) :=
  let h := sub_add_cancel i 1
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (m.comm_δ h) (m.comm_f i) (m.comm_g i) (m.comm_δ rfl)
    (e.left h) (e.mid i) (e.right rfl) (e'.left h) (e'.mid i) (e'.right rfl)
    (hc _).2 (ha _) (hc _) (ha _).1

lemma right (m : e.Maps e' a b c)
    (ha : ∀ i, Function.Bijective (a i)) (hb : ∀ i, Function.Bijective (b i))
    (i : ℤ) : Function.Bijective (c i) :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (m.comm_f i) (m.comm_g i) (m.comm_δ rfl) (m.comm_f _)
    (e.mid i) (e.right rfl) (e.left rfl) (e'.mid i) (e'.right rfl) (e'.left rfl)
    (ha _).2 (hb _) (ha _) (hb _).1

end Maps
end LES
end

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {X' : Cx.{u'}} {Y' : Cx.{v'}} {Z' : Cx.{w'}}
  {i j k : ℤ}

/-- A short exact sequence of complexes. -/
structure ShortExact (f : (Cx.Hom (X) (Y))) (g : (Cx.Hom (Y) (Z))) : Prop where
  inj (i : ℤ) : Function.Injective (f.f i)
  exact (i : ℤ) : Function.Exact (f.f i) (g.f i)
  surj (i : ℤ) : Function.Surjective (g.f i)

variable {f : (Cx.Hom (X) (Y))} {g : (Cx.Hom (Y) (Z))}

namespace ShortExact

variable (s : ShortExact f g)
include s

lemma zero (x : X.E i) : g.f i (f.f i x) = 0 :=
  (s.exact i).apply_apply_eq_zero _

lemma comp_eq_zero : g.comp f = 0 := Hom.ext fun _ => s.zero

lemma shift (n : ℤ) : ShortExact (f.shift n) (g.shift n) where
  inj i := s.inj (i+n)
  exact i := s.exact (i+n)
  surj i := s.surj (i+n)

lemma cycle_left {x : X.E i} (hx : Y.Cycle (f.f i x)) : X.Cycle x :=
  s.inj _ (by rw [← f.comm, hx.d_zero, map_zero])

lemma lift_cycle (h : i+1=j) {z : Z.E i} (hz : Z.Cycle z) :
    ∃ y x, g.f i y = z ∧ f.f j x = Y.d h y := by
  obtain ⟨y, rfl⟩ := s.surj i z
  obtain ⟨x, hx⟩ := (s.exact j (Y.d h y)).mp (by rw [← g.comm, hz.d_zero])
  exact ⟨y,x,rfl,hx⟩

lemma cycle_of_lift (h : i+1=j) {x : X.E j} {y : Y.E i} (e : f.f j x = Y.d h y) :
    X.Cycle x := s.cycle_left (by rw [e]; exact cycle_d ..)

lemma cycle_g_of_lift (h : i+1=j) {x : X.E j} {y : Y.E i} (e : f.f j x = Y.d h y) :
    Z.Cycle (g.f i y) := by
  rw [cycle_iff h, g.comm, ← e, s.zero]

lemma lift_class (h : i+1=j) (a : Z.H i) :
    ∃ y x, f.f j x = Y.d h y ∧ Z.cl (g.f i y) = a := by
  obtain ⟨z,hz,rfl⟩ := cl_surj a
  obtain ⟨y,x,rfl,e⟩ := s.lift_cycle h hz
  exact ⟨y,x,e,rfl⟩

lemma bdry_of_lift (h : i+1=j) {x : X.E j} {y : Y.E i}
    (e : f.f j x = Y.d h y) (b : Z.Bdry (g.f i y)) : X.Bdry x := by
  obtain ⟨z, hz⟩ := b
  obtain ⟨v, rfl⟩ := s.surj _ z
  obtain ⟨u, hu⟩ := (s.exact i (y - Y.d (sub_add_cancel _ _) v)).mp
    (by rw [map_sub, ← g.comm, hz, sub_self])
  exact (bdry_iff h _).mpr ⟨u, s.inj _ (by rw [← f.comm, hu, map_sub, d_d, sub_zero, e])⟩

lemma cl_eq_of_lift (h : i+1=j) {x x' : X.E j} {y y' : Y.E i}
    (e : f.f j x = Y.d h y) (e' : f.f j x' = Y.d h y')
    (b : Z.cl (g.f i y) = Z.cl (g.f i y')) : X.cl x = X.cl x' := by
  rw [cl_eq_cl (s.cycle_of_lift h e) (s.cycle_of_lift h e')]
  apply s.bdry_of_lift h (y := y-y')
  · rw [map_sub, map_sub, e, e']
  · rw [map_sub, ← cl_eq_cl (s.cycle_g_of_lift h e) (s.cycle_g_of_lift h e')]
    exact b

lemma exists_δ (h : i+1=j) : ∃ d : Z.H i →+ X.H j,
    ∀ y x, f.f j x = Y.d h y → d (Z.cl (g.f i y)) = X.cl x := by
  choose y x e b using s.lift_class h
  refine ⟨⟨⟨fun a => X.cl (x a), ?_⟩, ?_⟩, ?_⟩
  · rw [← show X.cl (0 : X.E j) = 0 from cl_zero]
    exact s.cl_eq_of_lift h (y' := 0) (e _) (by simp) (by simp [b])
  · intro a a'
    change X.cl _ = X.cl (x a) + X.cl (x a')
    rw [← cl_add (s.cycle_of_lift h (e a)) (s.cycle_of_lift h (e a'))]
    exact s.cl_eq_of_lift h (y' := y a + y a') (e _) (by simp [e])
      (by simp [cl_add (s.cycle_g_of_lift h (e a)) (s.cycle_g_of_lift h (e a')), b])
  · exact fun _ _ h' => s.cl_eq_of_lift h (e _) h' (b _)

/-- Connecting map: lift z to y, then x is the lift of dy. -/
def δ ⦃i j : ℤ⦄ (h : i+1=j) : Z.H i →+ X.H j := (s.exists_δ h).choose

lemma δ_cl (h : i+1=j) {x : X.E j} {y : Y.E i}
    (e : f.f j x = Y.d h y) :
    s.δ h (Z.cl (g.f i y)) = X.cl x :=
  (s.exists_δ h).choose_spec y x e

lemma reindexH_δ (w : j=k) (h : i+1=j) (a : Z.H i) :
    X.reindexH w (s.δ h a) = s.δ (by omega) a := by subst k; rfl
lemma δ_reindexH (h : j+1=k) (w : i=j) (a : Z.H i) :
    s.δ h (Z.reindexH w a) = s.δ (by omega) a := by subst i; rfl

lemma exact_left (h : i+1=j) : Function.Exact (s.δ h) (f.H j) := by
  intro a
  constructor
  · obtain ⟨x,hx,rfl⟩ := cl_surj a
    rw [f.H_cl hx, cl_eq_zero (hx.map f), bdry_iff h]
    rintro ⟨y,e⟩
    exact ⟨_, s.δ_cl h e.symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨y,x,e,rfl⟩ := s.lift_class h c
    rw [s.δ_cl h e, f.H_cl (s.cycle_of_lift h e), e, cl_d]

lemma exact_mid (i : ℤ) : Function.Exact (f.H i) (g.H i) := by
  intro a
  constructor
  · obtain ⟨y,hy,rfl⟩ := cl_surj a
    rw [g.H_cl hy, cl_eq_zero (hy.map g)]
    rintro ⟨z,hz⟩
    obtain ⟨v,rfl⟩ := s.surj _ z
    obtain ⟨x,hx⟩ := (s.exact i (y - Y.d (sub_add_cancel _ _) v)).mp
      (by rw [map_sub, ← g.comm, hz, sub_self])
    exact ⟨X.cl x, by
      rw [f.H_cl (s.cycle_left (by rw [hx]; simp [hy])), hx]; simp [hy]⟩
  · rintro ⟨c,rfl⟩
    rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, s.comp_eq_zero]
    simp

lemma exact_right (h : i+1=j) : Function.Exact (g.H i) (s.δ h) := by
  intro a
  constructor
  · obtain ⟨y,x,e,rfl⟩ := s.lift_class h a
    rw [s.δ_cl h e, cl_eq_zero (s.cycle_of_lift h e), bdry_iff h]
    rintro ⟨u,rfl⟩
    have hv : Y.Cycle (y - f.f i u) := by
      rw [cycle_iff h, map_sub, f.comm, e, sub_self]
    exact ⟨_, (g.H_cl hv).trans (by rw [map_sub, s.zero, sub_zero])⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨y,hy,rfl⟩ := cl_surj c
    rw [g.H_cl hy, s.δ_cl h (x := 0) (by rw [hy.d_zero, map_zero]), cl_zero]

lemma les : LES f.H g.H s.δ :=
  ⟨fun _ _ => s.exact_left, s.exact_mid, fun _ _ => s.exact_right⟩

lemma qiso_f_iff : f.Qiso ↔ Z.Acyclic := s.les.bijective_f_iff
lemma qiso_g_iff : g.Qiso ↔ X.Acyclic := s.les.bijective_g_iff

section
variable {f' : (Cx.Hom (X') (Y'))} {g' : (Cx.Hom (Y') (Z'))}

lemma naturality (s' : ShortExact f' g')
    (a : (Cx.Hom (X) (X'))) (b : (Cx.Hom (Y) (Y'))) (c : (Cx.Hom (Z) (Z')))
    (u : f'.comp a = b.comp f) (v : g'.comp b = c.comp g)
    (h : i+1=j) (x : Z.H i) :
    s'.δ h (c.H i x) = a.H j (s.δ h x) := by
  obtain ⟨y,t,e,rfl⟩ := s.lift_class h x
  have e' : f'.f j (a.f j t) = Y'.d h (b.f i y) := by
    rw [b.comm, ← e]
    exact congrArg (fun w => w.f j t) u
  have r : g'.f i (b.f i y) = c.f i (g.f i y) :=
    congrArg (fun w => w.f i y) v
  rw [s.δ_cl h e, a.H_cl (s.cycle_of_lift h e), c.H_cl (s.cycle_g_of_lift h e),
    ← r, s'.δ_cl h e']

lemma maps (s' : ShortExact f' g')
    (a : (Cx.Hom (X) (X'))) (b : (Cx.Hom (Y) (Y'))) (c : (Cx.Hom (Z) (Z')))
    (u : f'.comp a = b.comp f) (v : g'.comp b = c.comp g) :
    s.les.Maps s'.les a.H b.H c.H where
  comm_f _ := by rw [← Hom.comp_H, ← Hom.comp_H, u]
  comm_g _ := by rw [← Hom.comp_H, ← Hom.comp_H, v]
  comm_δ _ _ h := AddMonoidHom.ext (s.naturality s' a b c u v h)

/- For quasi-isomorphisms use
`(s.maps s' a b c u v).mid ha hc` and similarly `.left`, `.right`. -/

end

section
variable {R : Type*} [Ring R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R]

lemma δ_smul (hf : f.Linear R) (hg : g.Linear R) (h : i+1=j) (r : R) (a : Z.H i) :
    s.δ h (r • a) = r • s.δ h a :=
  s.naturality s (X.smulMap r) (Y.smulMap r) (Z.smulMap r)
    (Hom.ext fun i => hf i r) (Hom.ext fun i => hg i r) h a

def δLinear (hf : f.Linear R) (hg : g.Linear R) (h : i+1=j) :
    Z.H i →ₗ[R] X.H j where
  __ := s.δ h
  map_smul' := s.δ_smul hf hg h

@[simp] lemma δLinear_apply (hf : f.Linear R) (hg : g.Linear R) (h : i+1=j) (x : Z.H i) :
    s.δLinear hf hg h x = s.δ h x := rfl

end

section
variable {f' : (Cx.Hom (X') (Y'))} {g' : (Cx.Hom (Y') (Z'))} {W : Cx.{t}}
  {i' j' k' : ℤ}

/-- Leibniz formula when the left input is in a short exact sequence. -/
lemma δ_pair_left (s' : ShortExact f' g')
    (p : Pairing X W X') (q : Pairing Y W Y') (r : Pairing Z W Z')
    (u : p.Maps q f (Hom.id W) f') (v : q.Maps r g (Hom.id W) g')
    (h : i+j=k) (hi : i+1=i') (hk : k+1=k')
    (a : Z.H i) (b : W.H j) :
    s'.δ hk (r.H h a b) = p.H (by omega) (s.δ hi a) b := by
  obtain ⟨y,x,e,rfl⟩ := s.lift_class hi a
  obtain ⟨w,hw,rfl⟩ := cl_surj b
  have h' : i'+j=k' := by omega
  have e' : f'.f k' (p.f h' x w) = Y'.d hk (q.f h y w) := by
    rw [u, e, q.leibniz h hi rfl, hw.d_zero]; simp
  have t : g'.f k (q.f h y w) = r.f h (g.f i y) w := v h y w
  rw [s.δ_cl hi e, p.H_cl _ (s.cycle_of_lift hi e) hw, r.H_cl _ (s.cycle_g_of_lift hi e) hw,
    ← t, s'.δ_cl hk e']

/-- Leibniz formula when the right input is in a short exact sequence. -/
lemma δ_pair_right (s' : ShortExact f' g')
    (p : Pairing W X X') (q : Pairing W Y Y') (r : Pairing W Z Z')
    (u : p.Maps q (Hom.id W) f f') (v : q.Maps r (Hom.id W) g g')
    (h : i+j=k) (hj : j+1=j') (hk : k+1=k')
    (a : W.H i) (b : Z.H j) :
    s'.δ hk (r.H h a b) = sign i • p.H (by omega) a (s.δ hj b) := by
  subst j'
  have e := s.δ_pair_left s' p.flip q.flip r.flip u.flip v.flip
    ((add_comm j i).trans h) rfl hk b a
  rw [Pairing.flip_H_apply, Pairing.flip_H_apply, map_zsmul, add_mul, one_mul, sign_add,
    mul_smul] at e
  rw [← sign_smul_sign_smul (j*i) (s'.δ hk _), e, sign_smul_sign_smul]
end

open Cx.shift in
lemma HEquiv_δ {n i' j' : ℤ} (h : i+1=j) (u : i+n=i') (v : j+n=j')
    (a : (Z.shift n).H i) :
    HEquiv X v ((s.shift n).δ h a) = sign n • s.δ (by omega) (HEquiv Z u a) := by
  subst i' j'
  obtain ⟨y,x,e,rfl⟩ := (s.shift n).lift_class h a
  have t : (i+n)+1=j+n := by omega
  have e' : f.f _ (sign n • val x) = Y.d t (val y) := by
    rw [map_zsmul, ← Hom.val_shift, e, val_d, sign_smul_sign_smul]
  have hx := (s.shift n).cycle_of_lift h e
  rw [(s.shift n).δ_cl h e, HEquiv_cl _ hx,
    HEquiv_cl _ ((s.shift n).cycle_g_of_lift h e), Hom.val_shift,
    reindexH_refl, reindexH_refl, s.δ_cl t e',
    cl_zsmul _ ((cycle_val _).mpr hx), sign_smul_sign_smul]

end ShortExact

end OAI.NumberTheory.Transcendence.Cx

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
section

/-!
# Homotopy and fiber

* `Homotopy f g`: sd + ds = f - g.
* `fiber f`: degree i is X^i × Y^(i-1), d(x,y)=(dx,fx-dy).
* `fiber.π`, `fiber.ι`: maps in
  0 → Y[-1] → fiber → X → 0.
* `fiber.δ` has sign minus: y ↦ (0,-y). The LES
  `fiber.les`: ... H fiber → H X → H Y → H fiber ...
  is therefore compatible with the short exact sequence LES for
  an exact sequence 0 → W → X → Y → 0 via the natural quasi-iso
  `ShortExact.toFiber` from W to fiber.
* For a scalar `R`, the fiber has a scalar structure when f is linear.
  Use `letI : Fact (f.Linear R) := ⟨...⟩` to activate.
* `fiber.lift` maps to a fiber given a nullhomotopy.
  `fiber.map` between fibers from a commutative square.
  `fiber.pairingLeft`, `fiber.pairingRight` take compatible pairings
  to pairings on fibers in the target and in one slot.

Use `fiber.fst`, `fiber.snd`, `fiber.mk`. Often `ext <;> simp` works.
For some goals involving reindex try `simp [← projb136p1]` to normalize
d after maps (thus absorbing reindex).
-/

section
noncomputable section

universe u v w u' v'
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {X' : Cx.{u'}} {Y' : Cx.{v'}}
  {i j k : ℤ} {R S : Type*} [Ring R] [Ring S]

-- Further reindexing normalization.

@[simp] lemma prod.fst_reindex (h : i=j) (x : (X.prod Y).E i) :
    fst ((X.prod Y).reindex h x) = X.reindex h (fst x) := by subst j; rfl
@[simp] lemma prod.snd_reindex (h : i=j) (x : (X.prod Y).E i) :
    snd ((X.prod Y).reindex h x) = Y.reindex h (snd x) := by subst j; rfl
@[simp] lemma pi.eval_reindex {ι : Type*} {X : ι → Cx} (h : i=j) (x : (pi X).E i) (a : ι) :
    eval a ((pi X).reindex h x) = (X a).reindex h (eval a x) := by subst j; rfl
@[simp] lemma single.val_reindex {A : Type*} [AddCommGroup A]
    (h : i=j) (x : (single k A).E i) : val ((single k A).reindex h x) = val x := by
  subst j; rfl

/-! ## Homotopy -/

/-- A cochain homotopy: sd + ds = f - g. -/
structure Homotopy (f g : (Cx.Hom (X) (Y))) where
  s (i : ℤ) : X.E i →+ Y.E (i-1)
  s_d {i j : ℤ} (h : i+1=j) (x : X.E i) :
    s j (X.d h x) = Y.reindex (by omega) (f.f i x - g.f i x) - Y.d (by omega) (s i x)

namespace Homotopy
variable {f g t : (Cx.Hom (X) (Y))}

lemma ext {H K : Homotopy f g} (h : ∀ i x, H.s i x = K.s i x) : H = K := by
  cases H; cases K; congr
  exact funext fun i => AddMonoidHom.ext (h i)

@[simp] lemma s_reindex (H : Homotopy f g) (h : i=j) (x : X.E i) :
    H.s j (X.reindex h x) = Y.reindex (by omega) (H.s i x) := by subst j; rfl

lemma equation (H : Homotopy f g) (h : i+1=j) (x : X.E i) :
    Y.d (sub_add_cancel i 1) (H.s i x) + Y.reindex (by omega) (H.s j (X.d h x))
      = f.f i x - g.f i x := by
  rw [H.s_d, map_sub, reindex_reindex, reindex_refl, reindex_d, add_sub_cancel]

lemma H_eq (H : Homotopy f g) (i : ℤ) : f.H i = g.H i := by
  apply H_ext
  intro x hx
  rw [f.H_cl hx, g.H_cl hx, cl_eq_cl (hx.map f) (hx.map g), ← H.equation rfl, hx.d_zero]
  simp

def ofEq (h : f = g) : Homotopy f g where
  s _ := 0
  s_d _ _ := by simp [h]

@[simp] lemma ofEq_s (h : f = g) : (ofEq h).s i = 0 := rfl

def symm (H : Homotopy f g) : Homotopy g f where
  s i := -H.s i
  s_d _ _ := by simp [H.s_d]; abel

@[simp] lemma symm_s (H : Homotopy f g) : H.symm.s i = -H.s i := rfl

def trans (H : Homotopy f g) (K : Homotopy g t) : Homotopy f t where
  s i := H.s i + K.s i
  s_d _ _ := by simp [H.s_d, K.s_d]; abel

@[simp] lemma trans_s (H : Homotopy f g) (K : Homotopy g t) :
    (H.trans K).s i = H.s i + K.s i := rfl

def pre (H : Homotopy f g) (a : (Cx.Hom (Z) (X))) : Homotopy (f.comp a) (g.comp a) where
  s i := (H.s i).comp (a.f i)
  s_d _ _ := by
    simp only [AddMonoidHom.comp_apply, Hom.comp_f]
    rw [← a.comm, H.s_d]

def post (H : Homotopy f g) (b : (Cx.Hom (Y) (Z))) : Homotopy (b.comp f) (b.comp g) where
  s i := (b.f _).comp (H.s i)
  s_d _ _ := by simp [H.s_d]

@[simp] lemma pre_s (H : Homotopy f g) (a : (Cx.Hom (Z) (X))) :
    (H.pre a).s i = (H.s i).comp (a.f i) := rfl
@[simp] lemma post_s (H : Homotopy f g) (b : (Cx.Hom (Y) (Z))) :
    (H.post b).s i = (b.f _).comp (H.s i) := rfl

def Linear (H : Homotopy f g) (R : Type*) [Ring R] [X.Scalar R] [Y.Scalar R] : Prop :=
  ∀ i (r : R) x, H.s i (r • x) = r • H.s i x

end Homotopy

lemma acyclic_of_homotopy (H : Homotopy (Hom.id X) 0) : X.Acyclic := by
  intro i
  have e := H.H_eq i
  rw [Hom.id_H, Hom.zero_H] at e
  have h (a : X.H i) : a = 0 := DFunLike.congr_fun e a
  exact ⟨fun a b => (h a).trans (h b).symm⟩

/-! ## Fiber of a map -/

set_option maxRecDepth 4000 in
/-- Cochain fiber. Differential: (dx, fx - dy). -/
def fiber (f : (Cx.Hom (X) (Y))) : Cx where
  E i := .of (X.E i × Y.E (i-1))
  d {i j} h := {
    toFun := fun z => (X.d h z.1, Y.reindex (by omega) (f.f i z.1) - Y.d (by omega) z.2)
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp; abel }
  d_d _ _ _ := by ext <;> simp [← projb136p1]

namespace fiber

variable {f : (Cx.Hom (X) (Y))}

def fst : (fiber f).E i →+ X.E i := AddMonoidHom.fst _ _
def snd : (fiber f).E i →+ Y.E (i-1) := AddMonoidHom.snd _ _

def mk (x : X.E i) (y : Y.E (i-1)) : (fiber f).E i := (x,y)
@[simp] lemma fst_mk (x : X.E i) (y : Y.E (i-1)) : fst (mk (f := f) x y) = x := rfl
@[simp] lemma snd_mk (x : X.E i) (y : Y.E (i-1)) : snd (mk (f := f) x y) = y := rfl
@[simp] lemma mk_eta (x : (fiber f).E i) : mk (fst x) (snd x) = x := rfl

lemma ext {x y : (fiber f).E i} (h : fst x = fst y) (k : snd x = snd y) : x = y :=
  Prod.ext h k

lemma ext_iff {x y : (fiber f).E i} : x = y ↔ fst x = fst y ∧ snd x = snd y :=
  ⟨fun h => by subst y; simp, fun h => ext h.1 h.2⟩

@[simp] lemma fst_d (h : i+1=j) (x : (fiber f).E i) :
    fst ((fiber f).d h x) = X.d h (fst x) := rfl
@[simp] lemma snd_d (h : i+1=j) (x : (fiber f).E i) :
    snd ((fiber f).d h x) = Y.reindex (by omega) (f.f i (fst x)) - Y.d (by omega) (snd x) := rfl

@[simp] lemma fst_reindex (h : i=j) (x : (fiber f).E i) :
    fst ((fiber f).reindex h x) = X.reindex h (fst x) := by subst j; rfl
@[simp] lemma snd_reindex (h : i=j) (x : (fiber f).E i) :
    snd ((fiber f).reindex h x) = Y.reindex (by omega) (snd x) := by subst j; rfl

section
variable [X.Scalar R] [Y.Scalar R] [hf : Fact (f.Linear R)]

instance : (fiber f).Scalar R where
  inst i := inferInstanceAs (Module R (X.E i × Y.E (i-1)))
  d_smul {i j} h r x := by
    apply Prod.ext
    · exact d_smul ..
    · change Y.reindex _ (f.f i (r • fst x)) - Y.d _ (r • snd x) = r • snd ((fiber f).d h x)
      rw [hf.out, d_smul, reindex_smul, ← smul_sub]
      rfl

@[simp] lemma fst_smul (r : R) (x : (fiber f).E i) : fst (r • x) = r • fst x := rfl
@[simp] lemma snd_smul (r : R) (x : (fiber f).E i) : snd (r • x) = r • snd x := rfl

end

instance [Subsingleton (X.E i)] [Subsingleton (Y.E (i-1))] :
    Subsingleton ((fiber f).E i) :=
  ⟨fun _ _ => ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

lemma isGE {b c : ℤ} (hx : X.IsGE b) (hy : Y.IsGE c) : (fiber f).IsGE (min b (c+1)) := by
  intro i hi
  have := hx i (by omega)
  have := hy (i-1) (by omega)
  infer_instance

lemma boundedBelow (hx : X.BoundedBelow) (hy : Y.BoundedBelow) : (fiber f).BoundedBelow := by
  obtain ⟨_,h⟩ := hx
  obtain ⟨_,k⟩ := hy
  exact ⟨_, isGE h k⟩

lemma cycle_iff (x : (fiber f).E i) :
    (fiber f).Cycle x ↔ X.Cycle (fst x) ∧ f.f i (fst x) = Y.d (sub_add_cancel i 1) (snd x) := by
  rw [Cycle, OAI.NumberTheory.Transcendence.Cx.fiber.ext_iff, fst_d, snd_d, map_zero, map_zero, sub_eq_zero,
    ← (bijective_reindex (X := Y) (add_sub_cancel_right i 1)).1.eq_iff, reindex_d,
    reindex_reindex, reindex_refl]
  rfl

@[simp] lemma cycle_mk (x : X.E i) (y : Y.E (i-1)) :
    (fiber f).Cycle (mk x y) ↔ X.Cycle x ∧ f.f i x = Y.d (sub_add_cancel i 1) y :=
  cycle_iff _

def π (f : (Cx.Hom (X) (Y))) : (Cx.Hom (fiber f) (X)) where
  f _ := fst
  comm _ _ := rfl

@[simp] lemma π_f : (π f).f i = fst := rfl

@[simp] lemma cycle_fst {x : (fiber f).E i} (hx : (fiber f).Cycle x) : X.Cycle (fst x) :=
  hx.map (π f)

def homotopy (f : (Cx.Hom (X) (Y))) : Homotopy (f.comp (π f)) 0 where
  s _ := snd
  s_d _ _ := by simp

@[simp] lemma homotopy_s : (homotopy f).s i = snd := rfl

/-- Universal map from a map and a nullhomotopy. -/
def lift (a : (Cx.Hom (Z) (X))) (H : Homotopy (f.comp a) 0) : (Cx.Hom (Z) (fiber f)) where
  f i := (a.f i).prod (H.s i)
  comm h x := by
    change (fiber f).d h (mk (a.f _ x) (H.s _ x)) = mk _ _
    apply fiber.ext <;> simp [H.s_d]

@[simp] lemma fst_lift (a : (Cx.Hom (Z) (X))) (H : Homotopy (f.comp a) 0) (z : Z.E i) :
    fst ((lift a H).f i z) = a.f i z := rfl
@[simp] lemma snd_lift (a : (Cx.Hom (Z) (X))) (H : Homotopy (f.comp a) 0) (z : Z.E i) :
    snd ((lift a H).f i z) = H.s i z := rfl
@[simp] lemma π_lift (a : (Cx.Hom (Z) (X))) (H : Homotopy (f.comp a) 0) :
    (π f).comp (lift a H) = a := rfl

def ι (f : (Cx.Hom (X) (Y))) : (Cx.Hom (Y.shift (-1)) (fiber f)) where
  f _ := (0 : _ →+ _).prod ((Y.reindex (by omega)).comp shift.val)
  comm h x := by
    change (fiber f).d h (mk 0 (Y.reindex (by omega) (shift.val x))) =
      mk 0 (Y.reindex (by omega) (shift.val ((Y.shift (-1)).d h x)))
    apply fiber.ext <;> simp

@[simp] lemma ι_f_apply (y : (Y.shift (-1)).E i) :
    (ι f).f i y = mk 0 (Y.reindex (by omega) (shift.val y)) := rfl
@[simp] lemma π_ι : (π f).comp (ι f) = 0 := rfl

lemma shortExact (f : (Cx.Hom (X) (Y))) : ShortExact (ι f) (π f) where
  inj i := by
    intro x y h
    rw [ι_f_apply, ι_f_apply] at h
    exact shift.ext ((bijective_reindex (by omega : i + -1 = i - 1)).1 (congrArg snd h))
  exact i z := by
    constructor
    · intro hz
      exact ⟨shift.mk (by omega) (snd z), ext hz.symm (by simp)⟩
    · rintro ⟨_,rfl⟩; rfl
  surj _ x := ⟨mk x 0,rfl⟩

section
variable [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)]

@[simp] lemma linear_π : (π f).Linear R := fun _ _ _ => rfl
@[simp] lemma linear_ι : (ι f).Linear R := by intro i r x; apply fiber.ext <;> simp

lemma linear_lift [Z.Scalar R] {a : (Cx.Hom (Z) (X))} {H : Homotopy (f.comp a) 0}
    (ha : a.Linear R) (hH : H.Linear R) : (lift a H).Linear R :=
  fun i r x => ext (ha i r x) (hH i r x)

end

/-! ## Fiber maps -/

variable {g : (Cx.Hom (X') (Y'))}

/-- Map induced by a commutative square. -/
def map (a : (Cx.Hom (X) (X'))) (b : (Cx.Hom (Y) (Y'))) (w : g.comp a = b.comp f) :
    (Cx.Hom (fiber f) (fiber g)) where
  f i := (a.f i).prodMap (b.f (i-1))
  comm h x := by
    change (fiber g).d h (mk (a.f _ (fst x)) (b.f _ (snd x))) =
      mk (a.f _ (fst _)) (b.f _ (snd _))
    apply fiber.ext
    · simp
    · have e := congrArg (fun t => t.f _ (fst x)) w
      simp at e
      simp [e]

section
variable (a : (Cx.Hom (X) (X'))) (b : (Cx.Hom (Y) (Y'))) (w : g.comp a = b.comp f)

@[simp] lemma fst_map (x : (fiber f).E i) :
    fst ((map a b w).f i x) = a.f i (fst x) := rfl
@[simp] lemma snd_map (x : (fiber f).E i) :
    snd ((map a b w).f i x) = b.f _ (snd x) := rfl

@[simp] lemma π_map : (π g).comp (map a b w) = a.comp (π f) := rfl
@[simp] lemma map_ι : (map a b w).comp (ι f) = (ι g).comp (b.shift _) := by
  apply Cx.Hom.ext; intro i x; apply fiber.ext <;> first | rfl | simp

variable [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)]

lemma semilinear_map [X'.Scalar S] [Y'.Scalar S] [Fact (g.Linear S)]
    {σ : R →+* S} (ha : a.Semilinear σ) (hb : b.Semilinear σ) :
    (map a b w).Semilinear σ :=
  fun _ _ _ => ext (ha ..) (hb ..)

lemma linear_map [X'.Scalar R] [Y'.Scalar R] [Fact (g.Linear R)]
    (ha : a.Linear R) (hb : b.Linear R) :
    (map a b w).Linear R := semilinear_map a b w ha.semi hb.semi

end

@[simp] lemma map_id : map (f := f) (g := f) (Hom.id _) (Hom.id _) rfl = Hom.id _ := rfl

lemma map_comp {X'' : Cx} {Y'' : Cx} {k : (Cx.Hom (X'') (Y''))}
    (a : (Cx.Hom (X) (X'))) (b : (Cx.Hom (Y) (Y'))) (w : g.comp a = b.comp f)
    (a' : (Cx.Hom (X') (X''))) (b' : (Cx.Hom (Y') (Y''))) (w' : k.comp a' = b'.comp g) :
    (map a' b' w').comp (map a b w) =
      map (a'.comp a) (b'.comp b) (by
        rw [← Hom.comp_assoc, w', Hom.comp_assoc, w, ← Hom.comp_assoc]) := rfl

/-! ## Fiber sequence -/

/-- The connecting map from the shifted short exact sequence is f. -/
lemma shortExact_δ (f : (Cx.Hom (X) (Y))) (h : i+1=j) (x : X.H i) :
    shift.HEquiv Y (by omega) ((shortExact f).δ h x) = f.H i x := by
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  let y : (Y.shift (-1)).E j := shift.mk (by omega) (f.f i x)
  have e : (ι f).f j y = (fiber f).d h (mk x 0) := by
    apply fiber.ext
    · simp [hx.d_zero]
    · simp [y]
  have d : (shortExact f).δ h (X.cl x) = (Y.shift (-1)).cl y :=
    (shortExact f).δ_cl h e
  rw [d, shift.HEquiv_cl _ ((shortExact f).cycle_of_lift h e)]
  simp [y,hx]

/-- Boundary: y ↦ (0,-y). -/
def δ (f : (Cx.Hom (X) (Y))) ⦃i j : ℤ⦄ (h : i+1=j) : Y.H i →+ (fiber f).H j :=
  ((ι f).H j).comp (-(shift.HEquiv Y (by omega)).symm.toAddMonoidHom)

lemma δ_HEquiv (h : i+1=j) (y : (Y.shift (-1)).H j) :
    δ f h (shift.HEquiv Y (by omega) y) = -((ι f).H j y) := by
  simp [δ]

lemma δ_cl (h : i+1=j) {y : Y.E i} (hy : Y.Cycle y) :
    δ f h (Y.cl y) = (fiber f).cl (mk 0 (-Y.reindex (by omega) y)) := by
  rw [δ, AddMonoidHom.comp_apply, AddMonoidHom.neg_apply, AddEquiv.coe_toAddMonoidHom,
    shift.HEquiv_symm_cl _ hy, ← cl_neg (by simp [hy])]
  rw [Hom.H_cl _ (by simp [hy])]
  simp

lemma cycle_δ_mk (h : i+1=j) {y : Y.E i} (hy : Y.Cycle y) :
    (fiber f).Cycle (i := j) (mk 0 (-Y.reindex (by omega) y)) := by
  simp [hy.d_zero]

lemma les (f : (Cx.Hom (X) (Y))) : LES (π f).H f.H (δ f) where
  left i j h x := by
    rw [(shortExact f).exact_mid j]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨shift.HEquiv Y (by omega) (-y), by rw [δ_HEquiv, map_neg, neg_neg]⟩
    · rintro ⟨y,rfl⟩; exact ⟨_, rfl⟩
  mid i x := by
    rw [← shortExact_δ f rfl, AddEquiv.map_eq_zero_iff, (shortExact f).exact_right]
  right i j h y := by
    obtain ⟨y,rfl⟩ := (shift.HEquiv Y (by omega : j + -1 = i)).surjective y
    rw [δ_HEquiv, neg_eq_zero, (shortExact f).exact_left h]
    simp_rw [Set.mem_range, ← shortExact_δ f h, EmbeddingLike.apply_eq_iff_eq]

lemma acyclic_iff : (fiber f).Acyclic ↔ f.Qiso := (les f).bijective_g_iff.symm

lemma naturality (a : (Cx.Hom (X) (X'))) (b : (Cx.Hom (Y) (Y'))) (w : g.comp a = b.comp f)
    (h : i+1=j) (y : Y.H i) :
    δ g h (b.H i y) = (map a b w).H j (δ f h y) := by
  obtain ⟨y,hy,rfl⟩ := cl_surj y
  rw [b.H_cl hy, δ_cl h (hy.map b), δ_cl h hy, Hom.H_cl _ (cycle_δ_mk h hy)]
  congr 1
  apply fiber.ext <;> simp

lemma maps (a : (Cx.Hom (X) (X'))) (b : (Cx.Hom (Y) (Y'))) (w : g.comp a = b.comp f) :
    (les f).Maps (les g) (map a b w).H a.H b.H where
  comm_f _ := by rw [← Hom.comp_H, ← Hom.comp_H, π_map]
  comm_g _ := by rw [← Hom.comp_H, ← Hom.comp_H, w]
  comm_δ _ _ h := AddMonoidHom.ext (naturality a b w h)

lemma qiso_map {a : (Cx.Hom (X) (X'))} {b : (Cx.Hom (Y) (Y'))} (w : g.comp a = b.comp f)
    (ha : a.Qiso) (hb : b.Qiso) : (map a b w).Qiso :=
  (maps a b w).left ha hb

lemma δ_smul [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)] (h : i+1=j) (r : R) (y : Y.H i) :
    δ f h (r • y) = r • δ f h y := by
  obtain ⟨y,rfl⟩ := (shift.HEquiv Y (by omega : j + -1 = i)).surjective y
  rw [← shift.HEquiv_smul, δ_HEquiv, δ_HEquiv, linear_ι.H_smul, smul_neg]

end fiber

namespace ShortExact
open fiber
variable {f : (Cx.Hom (X) (Y))} {g : (Cx.Hom (Y) (Z))}

/-- Comparison to the fiber. -/
def toFiber (s : ShortExact f g) : (Cx.Hom (X) (fiber g)) :=
  lift f (Homotopy.ofEq s.comp_eq_zero)

@[simp] lemma toFiber_f_apply (s : ShortExact f g) (x : X.E i) :
    s.toFiber.f i x = fiber.mk (f.f i x) 0 := rfl

@[simp] lemma π_toFiber (s : ShortExact f g) : (π g).comp s.toFiber = f := rfl

lemma linear_toFiber [X.Scalar R] [Y.Scalar R] [Z.Scalar R] [Fact (g.Linear R)]
    (s : ShortExact f g) (hf : f.Linear R) : s.toFiber.Linear R := by
  intro i r x; apply fiber.ext <;> simp [hf.map_smul]

lemma toFiber_δ (s : ShortExact f g) (h : i+1=j) (z : Z.H i) :
    s.toFiber.H j (s.δ h z) = fiber.δ g h z := by
  obtain ⟨y,x,e,rfl⟩ := s.lift_class h z
  have hx := s.cycle_of_lift h e
  have hz := s.cycle_g_of_lift h e
  rw [fiber.δ_cl h hz, s.δ_cl h e, Hom.H_cl _ hx,
    cl_eq_cl (hx.map _) (cycle_δ_mk h hz), bdry_iff h]
  exact ⟨fiber.mk y 0, by apply fiber.ext <;> simp [e]⟩

lemma qiso_toFiber (s : ShortExact f g) : s.toFiber.Qiso := by
  have m : s.les.Maps (fiber.les g) s.toFiber.H (Hom.id Y).H (Hom.id Z).H :=
    { comm_f := by intro; rw [← Hom.comp_H, ← Hom.comp_H, π_toFiber, Hom.id_comp]
      comm_g := by simp
      comm_δ := by intro i j h; ext; simp [s.toFiber_δ] }
  exact m.left Hom.qiso_id Hom.qiso_id

end ShortExact

/-! ## One-sided pairings -/

namespace fiber

variable {f : (Cx.Hom (X) (Y))} {g : (Cx.Hom (X') (Y'))}

/-- Given pairings compatible with arrows on the first input and output,
pair on fibers in those slots. -/
def pairingLeft (p : Pairing X Z X') (q : Pairing Y Z Y')
    (m : p.Maps q f (Hom.id Z) g) : Pairing (fiber f) Z (fiber g) where
  f h := biAdd
    (fun x z => mk (p.f h (fst x) z) (q.f (by omega) (snd x) z))
    (by intros; apply fiber.ext <;> simp) (by intros; apply fiber.ext <;> simp)
  leibniz {i j k i' j' k'} h hi hj hk x z := by
    apply fiber.ext
    · simp; rw [p.leibniz h hi hj]
    · simp
      rw [q.leibniz _ (by omega : i-1+1=i'-1) hj, m, sign_sub_one]
      simp
      abel

section
variable (p : Pairing X Z X') (q : Pairing Y Z Y') (m : p.Maps q f (Hom.id Z) g)

@[simp] lemma fst_pairingLeft (h : i+j=k) (x : (fiber f).E i) (z : Z.E j) :
    fst ((pairingLeft p q m).f h x z) = p.f h (fst x) z := rfl

@[simp] lemma snd_pairingLeft (h : i+j=k) (x : (fiber f).E i) (z : Z.E j) :
    snd ((pairingLeft p q m).f h x z) = q.f (by omega) (snd x) z := rfl

lemma pairingLeft_δ {i' k' : ℤ} (hi : i+1=i') (hk : k+1=k') (h : i+j=k)
    (y : Y.H i) (z : Z.H j) :
    (pairingLeft p q m).H (by omega) (δ f hi y) z = δ g hk (q.H h y z) := by
  obtain ⟨y,hy,rfl⟩ := cl_surj y
  obtain ⟨z,hz,rfl⟩ := cl_surj z
  rw [δ_cl hi hy, Pairing.H_cl _ _ (cycle_δ_mk hi hy) hz,
    q.H_cl h hy hz, δ_cl hk (q.cycle h hy hz)]
  congr 1
  apply fiber.ext <;> simp

lemma bilinear_pairingLeft [X.Scalar R] [Y.Scalar R] [Z.Scalar R] [X'.Scalar R] [Y'.Scalar R]
    [Fact (f.Linear R)] [Fact (g.Linear R)] (hp : p.Bilinear R) (hq : q.Bilinear R) :
    (pairingLeft p q m).Bilinear R := by
  constructor <;> intro i j k h r x z <;> apply fiber.ext <;> simp
  · rw [hp.left]
  · rw [hq.left]
  · rw [hp.right]
  · rw [hq.right]

end

/-- Right fiber analogue. -/
def pairingRight (p : Pairing Z X X') (q : Pairing Z Y Y')
    (m : p.Maps q (Hom.id Z) f g) : Pairing Z (fiber f) (fiber g) :=
  (pairingLeft p.flip q.flip m.flip).flip

section
variable (p : Pairing Z X X') (q : Pairing Z Y Y') (m : p.Maps q (Hom.id Z) f g)

@[simp] lemma fst_pairingRight (h : i+j=k) (z : Z.E i) (x : (fiber f).E j) :
    fst ((pairingRight p q m).f h z x) = p.f h z (fst x) := by
  simp [pairingRight, mul_comm i j]

@[simp] lemma snd_pairingRight (h : i+j=k) (z : Z.E i) (x : (fiber f).E j) :
    snd ((pairingRight p q m).f h z x) = sign i • q.f (by omega) z (snd x) := by
  simp [pairingRight, sub_mul, mul_comm i j, sign_sub, mul_smul]

lemma pairingRight_δ {j' k' : ℤ} (hj : j+1=j') (hk : k+1=k') (h : i+j=k)
    (z : Z.H i) (y : Y.H j) :
    (pairingRight p q m).H (by omega) z (δ f hj y) = sign i • δ g hk (q.H h z y) := by
  subst j'
  rw [pairingRight, Pairing.flip_H_apply,
    pairingLeft_δ _ _ _ _ hk ((add_comm j i).trans h), Pairing.flip_H_apply,
    mul_add, mul_one, sign_add, mul_comm i j, mul_comm (sign (j*i)),
    mul_smul, map_zsmul, sign_smul_sign_smul]

lemma bilinear_pairingRight [X.Scalar R] [Y.Scalar R] [Z.Scalar R] [X'.Scalar R] [Y'.Scalar R]
    [Fact (f.Linear R)] [Fact (g.Linear R)] (hp : p.Bilinear R) (hq : q.Bilinear R) :
    (pairingRight p q m).Bilinear R :=
  (bilinear_pairingLeft p.flip q.flip m.flip hp.flip hq.flip).flip

end
end fiber
end OAI.NumberTheory.Transcendence.Cx

end
end
end
