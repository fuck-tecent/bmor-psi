import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part031Covering
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part039TopPath
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part040Analytic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part044SpanMap
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part045Exact
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part068ProBetti
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part069Connectivity
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part070UltraLift
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part091Perfect
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Curves.Paths.GalRel
section

/-!
# Galois action on paths

We work with complex automorphisms and allow the embedding to move;
this avoids choices of paths for comparisons across embeddings.
The relation `ProPath.GalRel σ p p'` tests, for all finite étale
covers over the source ring, that the profinite paths match by conjugation
on their fibers. We develop its naturality and basic properties.

`ProGalois` is our (to-be-proved) main existence and uniqueness
interface for smooth affine curves.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Set Function Filter Topology

namespace Sol

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' ι'' : R →+* ℂ} {x : Sol ι A} {x' : Sol ι' A} {x'' : Sol ι'' A}
  {σ τ : Gal(ℂ/ℚ)}

/-- Points match by conjugation. -/
def Conj (σ : Gal(ℂ/ℚ)) (x : Sol ι A) (x' : Sol ι' A) : Prop :=
  ∀ a, σ (x a) = x' a

theorem Conj.base (h : Conj σ x x') (r : R) : σ (ι r) = ι' r := by
  simpa using h (algebraMap R A r)

theorem Conj.one (x : Sol ι A) : Conj 1 x x := fun _ => rfl

theorem Conj.inv (h : Conj σ x x') : Conj (σ⁻¹) x' x := by
  intro a; rw [← h]; exact σ.symm_apply_apply _

theorem Conj.trans (h : Conj σ x x') (h' : Conj τ x' x'') :
    Conj (τ * σ) x x'' :=
  fun a => (congrArg τ (h a)).trans (h' a)

def conj (σ : Gal(ℂ/ℚ)) (h : ∀ r, σ (ι r) = ι' r) : Sol ι A ≃ Sol ι' A where
  toFun x := (x.map σ).ofEq (RingHom.ext h)
  invFun x' := (x'.map σ.symm).ofEq (RingHom.ext (fun r => by
    change σ.symm (ι' r) = _
    rw [← h, σ.symm_apply_apply]))
  left_inv _ := ext fun _ => σ.symm_apply_apply _
  right_inv _ := ext fun _ => σ.apply_symm_apply _

@[simp] theorem conj_apply (h) (x : Sol ι A) (a) :
    conj (ι' := ι') σ h x a = σ (x a) := rfl

@[simp] theorem Conj.conj (σ : Gal(ℂ/ℚ)) (h) (x : Sol ι A) :
    Conj σ x (Sol.conj (ι' := ι') σ h x) := fun _ => rfl

theorem Conj.conj_eq (h : Conj σ x x') :
    Sol.conj σ h.base x = x' := ext h

end Sol
namespace Curves

/-! ## Finite étale algebras -/

/-- A finite étale algebra over an affine algebra A,
as a k-algebra itself. -/
structure FinEt (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra k carrier]
  [alg₀ : Algebra A carrier]
  [tower : IsScalarTower k A carrier]
  [etale : Algebra.Etale A carrier]
  [finite : Module.Finite A carrier]

instance fieldb181p0 : OAI.projectionType (@FinEt.ring) := @FinEt.ring
instance fieldb181p1 : OAI.projectionType (@FinEt.alg) := @FinEt.alg
instance fieldb181p2 : OAI.projectionType (@FinEt.alg₀) := @FinEt.alg₀
instance fieldb181p3 : OAI.projectionType (@FinEt.tower) := @FinEt.tower
instance fieldb181p4 : OAI.projectionType (@FinEt.etale) := @FinEt.etale
instance fieldb181p5 : OAI.projectionType (@FinEt.finite) := @FinEt.finite

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y z : Sol ι A} {x' y' z' : Sol ι' A}

namespace FinEt

instance : CoeSort (FinEt k A) Type := ⟨carrier⟩

def of (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (B : Type) [CommRing B] [Algebra A B] [Algebra.Etale A B] [Module.Finite A B] :
    FinEt k A :=
  letI := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  { carrier := B
    tower := IsScalarTower.of_algebraMap_eq (fun _ => rfl) }

variable (B : FinEt k A)

abbrev proj (ι : k →+* ℂ) : C(Sol ι B, Sol ι A) := Sol.restrictC A

theorem proj_finCovering (ι : k →+* ℂ) : FinCovering (B.proj ι) :=
  ⟨Sol.isCoveringMap_restrict _, Sol.finite_restrictFiber B⟩

abbrev Fiber (x : Sol ι A) := Sol x.toRingHom B

def fiberEquiv (x : Sol ι A) : Pfiber (B.proj ι) x ≃ B.Fiber x :=
  Sol.restrictFiberEquiv _ _

instance (x : Sol ι A) : Finite (B.Fiber x) :=
  have := (B.proj_finCovering ι).finite x
  Finite.of_equiv _ (B.fiberEquiv x)

def action (ι : k →+* ℂ) : PathAction (B.Fiber (ι := ι)) :=
  (Covering.action (B.proj_finCovering ι).covering).rename B.fiberEquiv

def fiberIso (ι : k →+* ℂ) :
    (Covering.action (B.proj_finCovering ι).covering).Iso (B.action ι) :=
  (Covering.action (B.proj_finCovering ι).covering).renameIso B.fiberEquiv

/-- Profinite-path transport. -/
def tr (p : ProPath x y) : B.Fiber x ≃ B.Fiber y :=
  (B.action ι).proAct p

@[simp] theorem tr_refl (x : Sol ι A) : B.tr (.refl x) = .refl _ :=
  (B.action ι).proAct_refl

@[simp] theorem tr_symm (p : ProPath x y) : B.tr p.symm = (B.tr p).symm :=
  (B.action ι).proAct_symm p

@[simp] theorem tr_trans (p : ProPath x y) (q : ProPath y z) (u : B.Fiber x) :
    B.tr (p.trans q) u = B.tr q (B.tr p u) :=
  (B.action ι).proAct_trans p q u

theorem lc (x y : Sol ι A) (u : B.Fiber x) :
    IsLocallyConstant (fun p : ProPath x y => B.tr p u) :=
  (B.action ι).lc u

def point (u : B.Fiber x) : Sol ι B :=
  ((B.fiberEquiv x).symm u).val

@[simp] theorem point_apply (u : B.Fiber x) (a) : B.point u a = u a := rfl

theorem proj_point (u : B.Fiber x) : B.proj ι (B.point u) = x :=
  ((B.fiberEquiv x).symm u).property

theorem tr_eq_iff (p : ProPath x y) (u : B.Fiber x) (v : B.Fiber y) :
    B.tr p u = v ↔ ∃ q : ProPath (B.point u) (B.point v),
      q.map (B.proj ι) = p.cast (B.proj_point u) (B.proj_point v) := by
  have := (B.proj_finCovering ι).finite x
  rw [← ((B.fiberIso ι).symm.e y).injective.eq_iff, tr, ← (B.fiberIso ι).symm.proAct,
    Covering.proAct_eq_iff]
  rfl

theorem tr_natural {k₂ A₂ : Type} [Field k₂] [CommRing A₂] [Algebra k₂ A₂] (D : FinEt k₂ A₂)
    {ι₂ : k₂ →+* ℂ} (f : C(Sol ι A, Sol ι₂ A₂))
    (φ : A₂ →+* A) (hf : ∀ x a, f x a = x (φ a))
    (ψ : D →+* B) (hψ : ∀ a, ψ (algebraMap A₂ D a) = algebraMap A B (φ a))
    (p : ProPath x y) (u : B.Fiber x) (v : D.Fiber (f x)) (h : ∀ b, v b = u (ψ b)) (b : D) :
    D.tr (p.map f) v b = B.tr p u (ψ b) := by
  let r x (u : B.Fiber x) : D.Fiber (f x) :=
    ⟨u.toRingHom.comp ψ, fun a => by simp [hψ, hf]⟩
  let g : C(Sol ι B, Sol ι₂ D) :=
    ⟨fun a => D.point (r (B.proj ι a) (B.fiberEquiv _ ⟨a,rfl⟩)),
      (Sol.continuous_iff _).mpr fun d => Sol.continuous_apply (ψ d)⟩
  have hg a : D.proj ι₂ (g a) = f (B.proj ι a) := D.proj_point _
  obtain ⟨q,hq⟩ := (B.tr_eq_iff p u _).mp rfl
  rw [show v = r x u from Sol.ext h]
  have e : D.tr (p.map f) (r x u) = r y (B.tr p u) := by
    refine (D.tr_eq_iff ..).mpr ⟨q.map g, ?_⟩
    erw [← ProPath.map_comp, ProPath.map_congr q
      (f := (D.proj ι₂).comp g) (g := f.comp (B.proj ι)) hg, ProPath.map_comp,
      hq, ProPath.map_cast, ProPath.cast_cast]
    rfl
  exact DFunLike.congr_fun e b

theorem tr_comp {B D : FinEt k A} (f : D →ₐ[A] B) (p : ProPath x y) (u : B.Fiber x) :
    D.tr p (u.comp f) = (B.tr p u).comp f := by
  have h := B.tr_natural D (.id _) (.id _) (fun _ _ => rfl) _ (f.commutes) p u
    (u.comp f) (fun _ => rfl)
  rw [ProPath.map_id] at h
  exact Sol.ext h

open TensorProduct in
theorem baseChange (k₂ : Type) {A₂ : Type} [Field k₂] [CommRing A₂] [Algebra k₂ A₂]
    (φ : A →+* A₂) :
    ∃ (D : FinEt k₂ A₂) (ψ : B →+* D), IsChange φ ψ := by
  let := φ.toAlgebra
  exact ⟨of k₂ A₂ (A₂ ⊗[A] B), _, IsChange.tensor A A₂ B⟩

end FinEt

/-! ## Conjugate profinite paths -/

namespace ProPath

/-- A pair of profinite paths whose transports are matched by conjugation.
All fibers here are simply solution sets of finite étale algebras, with
topological monodromy extended continuously. -/
structure GalRel (σ : Gal(ℂ/ℚ)) (p : ProPath x y) (p' : ProPath x' y') : Prop where
  source : Sol.Conj σ x x'
  target : Sol.Conj σ y y'
  tr (B : FinEt k A) {u : B.Fiber x} {u' : B.Fiber x'} :
    Sol.Conj σ u u' → Sol.Conj σ (B.tr p u) (B.tr p' u')

namespace GalRel

variable {p : ProPath x y} {p' : ProPath x' y'}

theorem tr_conj (h : GalRel σ p p') (B : FinEt k A) (u : B.Fiber x) :
    B.tr p' (Sol.conj σ h.source u) = Sol.conj σ h.target (B.tr p u) :=
  Sol.ext fun b => (h.tr B (Sol.Conj.conj σ h.source u) b).symm

theorem one (p : ProPath x y) : GalRel 1 p p := by
  refine ⟨.one x, .one y, fun B u u' e => ?_⟩
  rw [show u = u' from Sol.ext e]
  exact .one _

theorem inv (h : GalRel σ p p') : GalRel (σ⁻¹) p' p := by
  refine ⟨h.source.inv, h.target.inv, fun B u u' e => ?_⟩
  exact (h.tr B (inv_inv σ ▸ e.inv)).inv

theorem mul {ι'' : k →+* ℂ} {x'' y'' : Sol ι'' A} {p'' : ProPath x'' y''}
    {τ : Gal(ℂ/ℚ)} (h : GalRel σ p p') (h' : GalRel τ p' p'') :
    GalRel (τ * σ) p p'' :=
  ⟨h.source.trans h'.source, h.target.trans h'.target,
    fun B u _ e => (h.tr B (Sol.Conj.conj σ h.source u)).trans (h'.tr B (fun b => e b))⟩

theorem refl (hx : Sol.Conj σ x x') : GalRel σ (.refl x) (.refl x') :=
  ⟨hx,hx,by simp⟩

theorem trans {q : ProPath y z} {q' : ProPath y' z'}
    (h : GalRel σ p p') (h' : GalRel σ q q') :
    GalRel σ (p.trans q) (p'.trans q') := by
  refine ⟨h.source,h'.target,fun B u u' e => ?_⟩
  rw [FinEt.tr_trans, FinEt.tr_trans]
  exact h'.tr B (h.tr B e)

theorem symm (h : GalRel σ p p') : GalRel σ p.symm p'.symm := by
  refine ⟨h.target,h.source,fun B u u' e => ?_⟩
  rw [FinEt.tr_symm, FinEt.tr_symm]
  have : Sol.conj σ h.source ((B.tr p).symm u) = (B.tr p').symm u' := by
    apply (B.tr p').injective
    rw [h.tr_conj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Sol.ext e
  exact DFunLike.congr_fun this

theorem cast (h : GalRel σ p p') {a b : Sol ι A} {a' b' : Sol ι' A}
    (ha : a = x) (hb : b = y) (ha' : a' = x') (hb' : b' = y') :
    GalRel σ (p.cast ha hb) (p'.cast ha' hb') := by subst_vars; exact h

theorem map (h : GalRel σ p p')
    {l R : Type} [Field l] [CommRing R] [Algebra l R] {j j' : l →+* ℂ}
    (φ : R →+* A)
    {f : C(Sol ι A, Sol j R)} {f' : C(Sol ι' A, Sol j' R)}
    (hf : ∀ x a, f x a = x (φ a)) (hf' : ∀ x a, f' x a = x (φ a)) :
    GalRel σ (p.map f) (p'.map f') := by
  refine ⟨fun a => by rw [hf,hf']; exact h.source _,
    fun a => by rw [hf,hf']; exact h.target _, fun D u u' e d => ?_⟩
  obtain ⟨B,ψ,hψ⟩ := D.baseChange k φ
  let v : B.Fiber x :=
    (hψ.sol x.toRingHom).symm (u.ofEq (RingHom.ext (hf x)))
  have hv (b) : u b = v (ψ b) :=
    (hψ.sol_symm_apply x.toRingHom (u.ofEq (RingHom.ext (hf x))) b).symm
  have hv' (b) : u' b = Sol.conj σ h.source v (ψ b) := by rw [← e b, hv]; rfl
  rw [B.tr_natural D f φ hf ψ hψ.commutes p v u hv d,
    B.tr_natural D f' φ hf' ψ hψ.commutes p' _ u' hv' d, h.tr_conj]
  rfl

end GalRel

end ProPath

class ProGalois : Prop where
  /-- Galois transformation of any profinite path on an affine curve
  exists uniquely. -/
  exists_unique {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι ι' : k →+* ℂ} {x y : Sol ι A} {x' y' : Sol ι' A}
    {σ : Gal(ℂ/ℚ)} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (p : ProPath x y) : ∃! p' : ProPath x' y', ProPath.GalRel σ p p'

namespace ProPath
variable [ProGalois] [SmoothCurve k A]

theorem GalRel.unique {p : ProPath x y} {p' p'' : ProPath x' y'}
    (h : GalRel σ p p') (h' : GalRel σ p p'') : p' = p'' :=
  (ProGalois.exists_unique h.source h.target p).unique h h'

theorem finite_ext {p q : ProPath x y}
    (h : ∀ (B : FinEt k A) (u : B.Fiber x), B.tr p u = B.tr q u) :
    p = q := by
  refine (GalRel.one p).unique ⟨.one x,.one y,fun B u u' e => ?_⟩
  rw [h, show u = u' from Sol.ext e]
  exact .one _

theorem continuous_of_tr {X : Type*} [TopologicalSpace X] {g : X → ProPath x y}
    (h : ∀ (B : FinEt k A) (u : B.Fiber x), Continuous fun t => B.tr (g t) u) :
    Continuous g := by
  let r (p : ProPath x y) (B : FinEt k A) (u : B.Fiber x) := B.tr p u
  have hr : Continuous r :=
    continuous_pi (fun B => continuous_pi fun u => (B.lc _ _ u).continuous)
  have he : Injective r :=
    fun _ _ e => finite_ext (fun B u => congrFun (congrFun e B) u)
  exact (hr.isClosedEmbedding he).isEmbedding.continuous_iff.mpr
    (continuous_pi fun B => continuous_pi fun u => h B u)

theorem GalRel.continuous {X : Type*} [TopologicalSpace X]
    {g : X → Gal(ℂ/ℚ)} {p : X → ProPath x y} {p' : X → ProPath x' y'}
    (h : ∀ t, GalRel (g t) (p t) (p' t)) (hc : Continuous p)
    (hx : ∀ (B : FinEt k A) (u : B.Fiber x),
      Continuous fun t => Sol.conj (g t) (h t).source u)
    (hy : ∀ (B : FinEt k A) (u : B.Fiber y),
      Continuous fun t => Sol.conj (g t) (h t).target u) :
    Continuous p' := by
  refine continuous_of_tr fun B u' => continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨u,rfl⟩ := (Sol.conj (g t) (h t).source).surjective u'
  apply (hy B (B.tr (p t) u)).continuousAt.congr_of_eventuallyEq
  have : ∀ᶠ s in 𝓝 t, Sol.conj (g s) (h s).source u = Sol.conj (g t) (h t).source u :=
    by simpa [nhds_discrete, tendsto_pure] using (hx B u).tendsto t
  filter_upwards [this, (hc.tendsto t).eventually ((B.lc _ _ u).eventually_eq _)] with s e e'
  rw [← e, (h s).tr_conj, e']

variable (σ)

theorem GalRel.continuous_right {X : Type*} [TopologicalSpace X]
    {p : X → ProPath x y} {p' : X → ProPath x' y'}
    (h : ∀ t, GalRel σ (p t) (p' t)) (hc : Continuous p) :
    Continuous p' := by
  rcases isEmpty_or_nonempty X with _|⟨⟨t⟩⟩
  · exact continuous_of_discreteTopology
  exact GalRel.continuous h hc
    (fun _ u => continuous_const (y := Sol.conj σ (h t).source u))
    (fun _ u => continuous_const (y := Sol.conj σ (h t).target u))

/-- Conjugation action, matching the specified endpoints. -/
def gal (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') : ProPath x y ≃ₜ ProPath x' y' where
  toFun p := (ProGalois.exists_unique hx hy p).exists.choose
  invFun q := (ProGalois.exists_unique hx.inv hy.inv q).exists.choose
  left_inv p := (ProGalois.exists_unique hx.inv hy.inv _).exists.choose_spec.unique
    ((ProGalois.exists_unique hx hy p).exists.choose_spec.inv)
  right_inv q := (ProGalois.exists_unique hx hy _).exists.choose_spec.unique
    (by simpa only [inv_inv] using (ProGalois.exists_unique hx.inv hy.inv q).exists.choose_spec.inv)
  continuous_toFun := GalRel.continuous_right _
    (fun p => (ProGalois.exists_unique hx hy p).exists.choose_spec) continuous_id
  continuous_invFun := GalRel.continuous_right _
    (fun q => (ProGalois.exists_unique hx.inv hy.inv q).exists.choose_spec) continuous_id

theorem galRel (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') (p : ProPath x y) :
    GalRel σ p (gal σ hx hy p) :=
  (ProGalois.exists_unique hx hy p).exists.choose_spec

variable {σ} in
theorem GalRel.gal_eq {p : ProPath x y} {q : ProPath x' y'}
    (h : GalRel σ p q) : gal σ h.source h.target p = q :=
  (galRel ..).unique h

theorem gal_eq_iff (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (p : ProPath x y) (q : ProPath x' y') : gal σ hx hy p = q ↔ GalRel σ p q :=
  ⟨fun e => e ▸ galRel .., GalRel.gal_eq⟩

theorem gal_trans (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hz : Sol.Conj σ z z') (p : ProPath x y) (q : ProPath y z) :
    gal σ hx hz (p.trans q) = (gal σ hx hy p).trans (gal σ hy hz q) :=
  (galRel ..).unique ((galRel ..).trans (galRel ..))

theorem gal_one (p : ProPath x y) :
    gal 1 (.one x) (.one y) p = p :=
  (galRel ..).unique (.one _)

theorem symm_gal (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    (gal σ hx hy).symm = gal (σ⁻¹) hx.inv hy.inv := by
  ext
  rfl

theorem gal_mul {ι'' : k →+* ℂ} {x'' y'' : Sol ι'' A}
    {τ : Gal(ℂ/ℚ)} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hx' : Sol.Conj τ x' x'') (hy' : Sol.Conj τ y' y'') (p : ProPath x y) :
    gal (τ * σ) (hx.trans hx') (hy.trans hy') p =
      gal τ hx' hy' (gal σ hx hy p) :=
  ((galRel ..).mul (galRel ..)).gal_eq

end ProPath

end Curves

/-! ## Algebraic endpoints -/

namespace Sol

section

variable {R A T : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing T]

def extend (x : Sol (RingHom.id R) A) (ι : R →+* T) : Sol ι A := x.map ι

@[simp] theorem extend_apply (x : Sol (RingHom.id R) A) (ι : R →+* T) (a) :
    x.extend ι a = ι (x a) := rfl

theorem conj_extend (x : Sol (RingHom.id R) A) {σ : Gal(ℂ/ℚ)} {ι ι' : R →+* ℂ}
    (e : ∀ r, σ (ι r) = ι' r) : Conj σ (x.extend ι) (x.extend ι') :=
  fun a => e (x a)

end

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' : R →+* ℂ} {x : Sol ι A} {σ : Gal(ℂ/ℚ)}

def Algebraic (x : Sol ι A) : Prop :=
  ∀ a, x a ∈ qbar

theorem algebraic_integral [Algebra.IsIntegral R A]
    (h : ∀ r, ι r ∈ qbar) (x : Sol ι A) : x.Algebraic := by
  let := ι.toAlgebra
  let := (ι.codRestrict qbar h).toAlgebra
  have : IsScalarTower R qbar ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro a
  have : IsIntegral R (x a) :=
    (Algebra.IsIntegral.isIntegral a).map (equivAlgHom x)
  exact mem_algebraicClosure_iff.mpr ((this.tower_top (A := qbar)).isAlgebraic.restrictScalars ℚ)

theorem Algebraic.continuous_conj {X : Type*} [TopologicalSpace X] (hx : x.Algebraic)
    (g : X → Gal(ℂ/ℚ)) (hc : Continuous (galRes ∘ g))
    (h : ∀ t r, g t (ι r) = ι' r) :
    Continuous (fun t => Sol.conj (g t) (h t) x) := by
  refine (continuous_iff _).mpr (fun a => continuous_iff_continuousAt.mpr fun t => ?_)
  refine tendsto_nhds_of_eventually_eq ?_
  let u : qbar := ⟨x a,hx a⟩
  exact ((hc.tendsto t).eventually (eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic u) _)).mono (fun s e => by
      simpa only [Function.comp_apply, coe_galRes, conj_apply] using congrArg Subtype.val e)

theorem Algebraic.conj (hx : x.Algebraic) {x' : Sol ι' A} (h : Conj σ x x') :
    x'.Algebraic :=
  fun a => (h a) ▸ mem_algebraicClosure_iff.mpr
    ((mem_algebraicClosure_iff.mp (hx a)).algHom σ.toAlgHom)

theorem Conj.of_galRes_eq (hx : x.Algebraic)
    {x' : Sol ι' A} (h : Conj σ x x') {τ : Gal(ℂ/ℚ)} (e : galRes τ = galRes σ) :
    Conj τ x x' :=
  fun a => (coe_galRes τ ⟨x a,hx a⟩).symm.trans (by rw [e, coe_galRes]; exact h a)

theorem algebraic_extend {k : Type*} [Field k] [NumberField k] [Algebra k A]
    (x : Sol (RingHom.id k) A) (ι : k →+* ℂ) : (x.extend ι).Algebraic :=
  fun a => mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic (x a)).algHom ⟨ι, fun r => by simp⟩)

theorem conj_extend_fixed
    {K : IntermediateField ℚ ℂ} [NumberField K] [Algebra K A]
    (x : Sol (RingHom.id K) A)
    (h : galRes σ ∈ GK K) :
    Conj σ (x.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) :=
  conj_extend x (fun a => (galRes_mem_GK K).mp h _ a.property)

end Sol
namespace Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}

theorem FinEt.algebraic (B : FinEt k A) (hx : x.Algebraic) (u : B.Fiber x) :
    Sol.Algebraic u :=
  Sol.algebraic_integral hx u

namespace ProPath

theorem GalRel.of_galRes_eq {p : ProPath x y} {p' : ProPath x' y'}
    (h : GalRel σ p p') (hx : x.Algebraic) (hy : y.Algebraic)
    (e : galRes τ = galRes σ) : GalRel τ p p' :=
  ⟨h.source.of_galRes_eq hx e, h.target.of_galRes_eq hy e,
    fun B _ _ g => (h.tr B (g.of_galRes_eq (B.algebraic hx _) e.symm)).of_galRes_eq
      (B.algebraic hy _) e⟩

variable [ProGalois] [SmoothCurve k A]

theorem continuous_gal {X : Type*} [TopologicalSpace X]
    {g : X → Gal(ℂ/ℚ)} {p : X → ProPath x y}
    (hx : x.Algebraic) (hy : y.Algebraic)
    (hx' : ∀ t, Sol.Conj (g t) x x') (hy' : ∀ t, Sol.Conj (g t) y y')
    (hc : Continuous (galRes ∘ g)) (hp : Continuous p) :
    Continuous (fun t => gal (g t) (hx' t) (hy' t) (p t)) :=
  GalRel.continuous (fun _ => galRel ..) hp
    (fun B u => (B.algebraic hx u).continuous_conj g hc hx')
    (fun B u => (B.algebraic hy u).continuous_conj g hc hy')

end ProPath

/-- Arbitrary extension; formulas do not depend on this choice. -/
def liftGQ (g : GQ) : Gal(ℂ/ℚ) := (galRes_surjective g).choose

@[simp] theorem galRes_liftGQ (g : GQ) : galRes (liftGQ g) = g :=
  (galRes_surjective g).choose_spec

theorem liftGQ_apply (g : GQ) (x : qbar) : liftGQ g (x : ℂ) = (g x : ℂ) := by
  rw [← coe_galRes, galRes_liftGQ]
namespace ProPath

section
variable {K : IntermediateField ℚ ℂ} [NumberField K]
    {R : Type} [CommRing R] [Algebra K R]
    [ProGalois] [SmoothCurve K R]

/-- Action for rational endpoints. -/
def galK (x y : Sol (RingHom.id K) R) (g : GK K) :
    ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) ≃ₜ ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) :=
  gal (liftGQ g)
    (x.conj_extend_fixed (by rw [galRes_liftGQ]; exact g.property))
    (y.conj_extend_fixed (by rw [galRes_liftGQ]; exact g.property))

variable (x y z : Sol (RingHom.id K) R)

theorem galK_rel (g : GK K) (p : ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)))
    (h : galRes σ = g) :
    GalRel σ p (galK x y g p) := by
  unfold galK
  exact (galRel ..).of_galRes_eq (x.algebraic_extend _) (y.algebraic_extend _)
    (by rw [galRes_liftGQ,h])

theorem galK_mul (g h : GK K) (p) :
    galK x y (h*g) p = galK x y h (galK x y g p) :=
  (galK_rel x y _ p (σ := liftGQ h * liftGQ g) (by simp)).unique
    ((galK_rel _ _ g p (galRes_liftGQ _)).mul (galK_rel _ _ h _ (galRes_liftGQ _)))

@[simp] theorem galK_one (p) : galK x y 1 p = p :=
  (galK_rel x y 1 p (σ := 1) (by simp)).unique (.one p)

theorem galK_trans (g : GK K) (p q) :
    galK x z g (p.trans q) = (galK x y g p).trans (galK y z g q) :=
  gal_trans _ _ _ _ _ _

theorem continuous_galK {X : Type*} [TopologicalSpace X] {g : X → GK K}
    {p : X → ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))}
    (hc : Continuous g) (hp : Continuous p) :
    Continuous (fun t => galK x y (g t) (p t)) := by
  exact continuous_gal (x.algebraic_extend _) (y.algebraic_extend _)
    (g := fun t => liftGQ (g t))
    (fun t => x.conj_extend_fixed (by rw [galRes_liftGQ]; exact (g t).property))
    (fun t => y.conj_extend_fixed (by rw [galRes_liftGQ]; exact (g t).property))
    (by simpa [Function.comp_def] using continuous_subtype_val.comp hc)
    hp

end

end ProPath

end Curves
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Paths.GalMatrix
section

/-!
# Galois matrices in path bases

Betti coordinates send conjugate paths into one another via matrices over
the profinite integers. We define them by this characterization, using
dummy values in the bad case so the definitions have no dependency on proofs.
All the results are genuine under `ProGalois` (an assembly node).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Set Function Filter Topology
open Series Matrix

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' ι'' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {α β : Type} [Finite α] [DecidableEq α]

def ProPathMap.gal [ProGalois] [SmoothCurve k A]
    (σ : Gal(ℂ/ℚ)) (e : ∀ a, σ (ι a) = ι' a) :
    ProPathMap (Sol.conj (A := A) σ e) where
  map {_ _} := ProPath.gal σ (.conj σ e _) (.conj σ e _)
  map_trans _ _ := ProPath.gal_trans ..
  continuous_map := (ProPath.gal ..).continuous

namespace PathBasis

variable (b : PathBasis (Sol ι A) α) (n : ℕ) (b' : PathBasis (Sol ι' A) α)
  (x y : Sol ι A) (x' y' : Sol ι' A)

def IsGalMatrix (σ : Gal(ℂ/ℚ)) (M : GL (Word α n) ZHat) : Prop :=
  Sol.Conj σ x x' ∧ Sol.Conj σ y y' ∧
  ∀ (p : ProPath x y) (p' : ProPath x' y'), ProPath.GalRel σ p p' →
    M.val *ᵥ (b.proBetti ZHat n p).coeff = (b'.proBetti ZHat n p').coeff

/-- Galois matrix sending paths from `x` to `y` to their
conjugates from `x'` to `y'`. -/
def galMatrix (σ : Gal(ℂ/ℚ)) : GL (Word α n) ZHat := by
  classical
  exact if h : ∃! M, b.IsGalMatrix n b' x y x' y' σ M then h.exists.choose else 1

variable {x y x' y'} [ProGalois] [SmoothCurve k A]

variable {b b' n} in
theorem IsGalMatrix.unique {M N}
    (h : b.IsGalMatrix n b' x y x' y' σ M)
    (k : b.IsGalMatrix n b' x y x' y' σ N) : M = N :=
  b.gl_ext_pro x y fun p =>
    let r := ProPath.galRel σ h.1 h.2.1 p
    (h.2.2 _ _ r).trans (k.2.2 _ _ r).symm

variable {b b' n} in
theorem IsGalMatrix.eq {M}
    (h : b.IsGalMatrix n b' x y x' y' σ M) :
    b.galMatrix n b' x y x' y' σ = M := by
  have e : ∃! N, b.IsGalMatrix n b' x y x' y' σ N := ⟨_,h,fun _ k => k.unique h⟩
  rw [galMatrix,dite_eq_left e]
  exact e.exists.choose_spec.unique h

theorem gal_map_surjective (σ : Gal(ℂ/ℚ)) (e : ∀ a, σ (ι a) = ι' a) (x y : Sol ι A) :
    Surjective ((ProPathMap.gal σ e).map (x := x) (y := y)) :=
  (ProPath.gal ..).surjective

theorem isGalMatrix_proPush (σ : Gal(ℂ/ℚ)) (hx : Sol.Conj σ x x')
    (hy : Sol.Conj σ y y') :
    b.IsGalMatrix n b' x y x' y' σ
      (b.proPushGL ZHat n b' (ProPathMap.gal σ hx.base)
        (gal_map_surjective σ hx.base x y)) := by
  have e := hx.base
  have ex : x' = Sol.conj σ e x := hx.conj_eq.symm
  have ey : y' = Sol.conj σ e y := hy.conj_eq.symm
  subst x' y'
  refine ⟨hx,hy,fun p p' h => ?_⟩
  rw [proPushGL_proBetti, ← h.gal_eq]
  rfl

theorem isGalMatrix (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    b.IsGalMatrix n b' x y x' y' σ (b.galMatrix n b' x y x' y' σ) := by
  rw [(b.isGalMatrix_proPush n b' σ hx hy).eq]
  exact b.isGalMatrix_proPush n b' σ hx hy

theorem galMatrix_proBetti {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (b.galMatrix n b' x y x' y' σ).val *ᵥ (b.proBetti ZHat n p).coeff =
      (b'.proBetti ZHat n p').coeff :=
  (b.isGalMatrix n b' h.source h.target).2.2 p p' h

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]

theorem map_galMatrix_proBetti {φ : ZHat →+* R} (hc : Continuous φ)
    {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (GeneralLinearGroup.map φ (b.galMatrix n b' x y x' y' σ)).val *ᵥ
        (b.proBetti R n p).coeff =
      (b'.proBetti R n p').coeff := by
  rw [← b.map_proBetti hc, ← b'.map_proBetti hc]
  have e (u : TWords ZHat α n) : (Series.map φ u).coeff = φ ∘ u.coeff := by
    funext i; simp
  rw [e,e]
  funext i
  exact (φ.map_mulVec _ (b.proBetti ZHat n p).coeff i).symm.trans
    (congrArg φ (congrFun (b.galMatrix_proBetti n b' h) i))

theorem mod_galMatrix_proBetti (m : ℕ) [NeZero m]
    {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (GeneralLinearGroup.map (ZHat.mod m) (b.galMatrix n b' x y x' y' σ)).val *ᵥ
        (b.proBetti (ZMod m) n p).coeff =
      (b'.proBetti (ZMod m) n p').coeff :=
  b.map_galMatrix_proBetti n b' (ZHat.continuous_mod m) h

@[simp] theorem galMatrix_one (x y : Sol ι A) :
    b.galMatrix n b x y x y 1 = 1 :=
  b.gl_ext_pro x y (fun p => (b.galMatrix_proBetti n b (.one p)).trans (by simp))

theorem galMatrix_mul (b'' : PathBasis (Sol ι'' A) α)
    {x'' y'' : Sol ι'' A} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hx' : Sol.Conj τ x' x'') (hy' : Sol.Conj τ y' y'') :
    b.galMatrix n b'' x y x'' y'' (τ * σ) =
      b'.galMatrix n b'' x' y' x'' y'' τ * b.galMatrix n b' x y x' y' σ := by
  apply b.gl_ext_pro x y
  intro p
  have h := ProPath.galRel σ hx hy p
  rw [Units.val_mul, ← mulVec_mulVec, b.galMatrix_proBetti n b' h,
    b'.galMatrix_proBetti n b'' (ProPath.galRel τ hx' hy' _)]
  exact b.galMatrix_proBetti n b'' (h.mul (ProPath.galRel ..))

theorem galMatrix_inv (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    b'.galMatrix n b x' y' x y (σ⁻¹) = (b.galMatrix n b' x y x' y' σ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← b.galMatrix_mul n b' b hx hy hx.inv hy.inv]
  simp

theorem galMatrix_ext (hx : x.Algebraic) (hy : y.Algebraic)
    (hx' : Sol.Conj σ x x') (hy' : Sol.Conj σ y y')
    (e : galRes σ = galRes τ) :
    b.galMatrix n b' x y x' y' σ = b.galMatrix n b' x y x' y' τ := by
  apply b.gl_ext_pro x y
  intro p
  have h := ProPath.galRel σ hx' hy' p
  rw [b.galMatrix_proBetti n b' h, b.galMatrix_proBetti n b' (h.of_galRes_eq hx hy e.symm)]

theorem continuous_galMatrix {D : Type*} [TopologicalSpace D] {g : D → Gal(ℂ/ℚ)}
    (hx : x.Algebraic) (hy : y.Algebraic)
    (hx' : ∀ t, Sol.Conj (g t) x x') (hy' : ∀ t, Sol.Conj (g t) y y')
    (hc : Continuous (galRes ∘ g)) :
    Continuous (fun t => b.galMatrix n b' x y x' y' (g t)) := by
  rw [b.continuous_gl_iff x y]
  intro p
  have h t := b.galMatrix_proBetti n b' (ProPath.galRel (g t) (hx' t) (hy' t) p)
  simp_rw [h]
  have hp := ProPath.continuous_gal hx hy hx' hy' hc (continuous_const (y := p))
  exact Series.continuous_coeff.comp (b'.continuous_proBetti.comp hp)

theorem map_galMatrix_eq {φ : ZHat →+* R} (hc : Continuous φ)
    (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    GeneralLinearGroup.map φ (b.galMatrix n b' x y x' y' σ) =
      b.proPushGL R n b' (ProPathMap.gal σ hx.base)
        (gal_map_surjective σ hx.base x y) := by
  rw [(b.isGalMatrix_proPush n b' σ hx hy).eq, map_proPushGL _ _ _ _ hc]

theorem galMatrix_natural {l D : Type} [Field l] [CommRing D] [Algebra l D]
    [SmoothCurve l D] {j j' : l →+* ℂ} [Finite β] [DecidableEq β]
    (d : PathBasis (Sol j D) β) (d' : PathBasis (Sol j' D) β)
    (φ : D →+* A)
    {f : C(Sol ι A, Sol j D)} {f' : C(Sol ι' A, Sol j' D)}
    (hf : ∀ x a, f x a = x (φ a)) (hf' : ∀ x a, f' x a = x (φ a))
    (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    (d.galMatrix n d' (f x) (f y) (f' x') (f' y') σ).val * toMatrix (b.push ZHat n d f x y)
      = toMatrix (b'.push ZHat n d' f' x' y') * (b.galMatrix n b' x y x' y' σ).val := by
  apply b.matrix_ext_pro x y
  intro p
  have h := ProPath.galRel σ hx hy p
  simp only [← mulVec_mulVec, toMatrix_mulVec, push_proBetti,
    d.galMatrix_proBetti n d' (h.map φ hf hf'), b.galMatrix_proBetti n b' h]

theorem galMatrix_transport {z : Sol ι A} {z' : Sol ι' A}
    (hz : Sol.Conj σ z z') {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (b.galMatrix n b' z y z' y' σ).val * leftMatrix (b.proBetti ZHat n p) =
      leftMatrix (b'.proBetti ZHat n p') * (b.galMatrix n b' z x z' x' σ).val := by
  apply b.matrix_ext_pro z x
  intro q
  have g := ProPath.galRel σ hz h.source q
  rw [← mulVec_mulVec, leftMatrix_mulVec, ← proBetti_trans, ← mulVec_mulVec,
    b.galMatrix_proBetti n b' g, leftMatrix_mulVec,
    b.galMatrix_proBetti n b' (g.trans h), proBetti_trans]

theorem mod_galMatrix_transport (m : ℕ) [NeZero m]
    {z : Sol ι A} {z' : Sol ι' A}
    (hz : Sol.Conj σ z z') {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    GeneralLinearGroup.map (ZHat.mod m) (b.galMatrix n b' z y z' y' σ)
      * labelGL (b.proLabel (ZMod m) n p) =
      labelGL (b'.proLabel (ZMod m) n p')
      * GeneralLinearGroup.map (ZHat.mod m) (b.galMatrix n b' z x z' x' σ) := by
  have e := congrArg (fun P : Matrix _ _ ZHat => P.map (ZHat.mod m))
    (b.galMatrix_transport n b' hz h)
  simp only [Matrix.map_mul, map_leftMatrix,
    map_proBetti _ (ZHat.continuous_mod m)] at e
  exact Units.ext e

theorem galMatrix_change (c : PathBasis (Sol ι A) α) (x y : Sol ι A) :
    b.galMatrix n c x y x y 1 = b.transportGL ZHat n c x (.refl y) := by
  apply b.gl_ext_pro x y
  intro p
  rw [b.galMatrix_proBetti n c (.one p), transportGL_mulVec_proBetti]
  simp

theorem galMatrix_val (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    (b.galMatrix n b' x y x' y' σ).val =
      toMatrix (b.proPush ZHat n b' (ProPathMap.gal σ hx.base) x y) := by
  rw [(b.isGalMatrix_proPush n b' σ hx hy).eq]; rfl

theorem galMatrix_triangular (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (v w : Word α n) (h : v.val.length < w.val.length) :
    (b.galMatrix n b' x y x' y' σ).val v w = 0 := by
  rw [b.galMatrix_val n b' hx hy, proPush, toMatrix_lift_triangular _ _ _ _ _ _ h]

end PathBasis
end

/-! ## Absolute Galois action for rational endpoints -/

namespace PathBasis

variable {K : IntermediateField ℚ ℂ}
    {A : Type} [CommRing A] [Algebra K A]
    {α : Type} [Finite α] [DecidableEq α]

variable (b : PathBasis (Sol (algebraMap K ℂ) A) α) (n : ℕ) (x y : Sol (RingHom.id K) A)

/-- Galois representation in path coordinates at rational endpoints.
For smooth affine curves over number fields, the guard succeeds and the
representation acts on actual paths as expected (`gal_proBetti`). -/
def gal (b : PathBasis (Sol (algebraMap K ℂ) A) α) (n : ℕ) (x y : Sol (RingHom.id K) A) :
    GK K →* GL (Word α n) ZHat := by
  classical
  exact if h : ∃ g : GK K →* GL (Word α n) ZHat,
    ∀ (τ : GK K) (σ : Gal(ℂ/ℚ)), galRes σ = τ →
      g τ = b.galMatrix n b (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) σ then
    h.choose else 1

variable [ProGalois] [NumberField K] [SmoothCurve K A]

theorem gal_apply (τ : GK K) {σ : Gal(ℂ/ℚ)} (h : galRes σ = τ) :
    b.gal n x y τ =
      b.galMatrix n b (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) σ := by
  unfold gal
  split
  · rename_i hh; exact hh.choose_spec τ σ h
  · rename_i hh; exfalso; apply hh
    let M := b.galMatrix n b (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))
    have hr (g : GK K) : galRes (liftGQ g) ∈ GK K := by rw [galRes_liftGQ]; exact g.property
    have e (g : GK K) (σ : Gal(ℂ/ℚ)) (h : galRes σ = g) : M (liftGQ g) = M σ :=
      b.galMatrix_ext n b (x.algebraic_extend _) (y.algebraic_extend _)
        (x.conj_extend_fixed (hr g)) (y.conj_extend_fixed (hr g))
        (by rw [galRes_liftGQ,h])
    refine ⟨MonoidHom.mk' (fun g => M (liftGQ g)) (fun g f => ?_), e⟩
    exact (e (g*f) (liftGQ g * liftGQ f) (by simp)).trans
      (b.galMatrix_mul n b b
        (x.conj_extend_fixed (hr f)) (y.conj_extend_fixed (hr f))
        (x.conj_extend_fixed (hr g)) (y.conj_extend_fixed (hr g)))

theorem gal_proBetti (τ : GK K) (p : ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) :
    (b.gal n x y τ).val *ᵥ (b.proBetti ZHat n p).coeff =
      (b.proBetti ZHat n (ProPath.galK x y τ p)).coeff := by
  rw [b.gal_apply n x y τ (galRes_liftGQ _)]
  exact b.galMatrix_proBetti n b (ProPath.galK_rel x y τ p (galRes_liftGQ _))

theorem map_gal_proBetti {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] {φ : ZHat →+* R} (hc : Continuous φ)
    (τ : GK K) (p : ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) :
    (GeneralLinearGroup.map φ (b.gal n x y τ)).val *ᵥ (b.proBetti R n p).coeff =
      (b.proBetti R n (ProPath.galK x y τ p)).coeff := by
  rw [b.gal_apply n x y τ (galRes_liftGQ _)]
  exact b.map_galMatrix_proBetti n b hc (ProPath.galK_rel x y τ p (galRes_liftGQ _))

theorem continuous_gal : Continuous (b.gal n x y) := by
  rw [b.continuous_gl_iff (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))]
  intro p
  simp_rw [gal_proBetti]
  exact Series.continuous_coeff.comp (b.continuous_proBetti.comp
    (ProPath.continuous_galK x y continuous_id' continuous_const))

theorem gal_triangular (τ : GK K) (v w : Word α n) (h : v.val.length < w.val.length) :
    (b.gal n x y τ).val v w = 0 := by
  have e : galRes (liftGQ τ) ∈ GK K := by rw [galRes_liftGQ]; exact τ.property
  rw [b.gal_apply n x y τ (galRes_liftGQ _)]
  exact b.galMatrix_triangular n b (x.conj_extend_fixed e) (y.conj_extend_fixed e) v w h

/-- Naturality, including field extension. -/
theorem gal_natural {L : IntermediateField ℚ ℂ} [NumberField L]
    {D : Type} [CommRing D] [Algebra L D] [SmoothCurve L D]
    {β : Type} [Finite β] [DecidableEq β]
    (d : PathBasis (Sol (algebraMap L ℂ) D) β) (u v : Sol (RingHom.id L) D)
    (φ : D →+* A)
    {f : C(Sol (algebraMap K ℂ) A, Sol (algebraMap L ℂ) D)}
    (hf : ∀ x a, f x a = x (φ a))
    (hx : f (x.extend (algebraMap K ℂ)) = u.extend (algebraMap L ℂ))
    (hy : f (y.extend (algebraMap K ℂ)) = v.extend (algebraMap L ℂ))
    (τ : GK K) (τ' : GK L) (hτ : (τ : GQ) = τ') :
    (d.gal n u v τ').val * toMatrix (b.push ZHat n d f (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) =
      toMatrix (b.push ZHat n d f (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) * (b.gal n x y τ).val := by
  rw [b.gal_apply n x y τ (galRes_liftGQ _),
    d.gal_apply n u v τ' ((galRes_liftGQ τ).trans hτ), ← hx, ← hy]
  have e : galRes (liftGQ τ) ∈ GK K := by rw [galRes_liftGQ]; exact τ.property
  exact b.galMatrix_natural n b d d φ hf hf (x.conj_extend_fixed e) (y.conj_extend_fixed e)

end PathBasis

end OAI.NumberTheory.Transcendence.Curves

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Paths.Monodromy
section

/-!
# Monodromy on finite covers of a punctured line

We specialize covering path actions and lifting to `Cover`s, using
`Cover.Fiber` systematically. For algebraically closed base
the full faithfulness of covering monodromy extends, via
Riemann existence, to algebraic covers.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Set Function Filter Topology

variable {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ)

abbrev projC : C(A.Pt ι, U (L.poles ι)) := ⟨_, A.continuous_proj ι⟩

def pathAction : PathAction (fun x : U (L.poles ι) => A.Fiber ι x) :=
  (Covering.action (A.isCoveringMap ι)).rename (A.projFiber ι)

def pathActionIso :
    (Covering.action (A.isCoveringMap ι)).Iso (A.pathAction ι) :=
  (Covering.action (A.isCoveringMap ι)).renameIso (A.projFiber ι)

variable {ι} {x y w : U (L.poles ι)}

/-- Monodromy. -/
def monodromy (γ : πpath x y) : A.Fiber ι x ≃ A.Fiber ι y :=
  (A.pathAction ι).act γ

@[simp] theorem monodromy_trans (γ : πpath x y) (δ : πpath y w) (a : A.Fiber ι x) :
    A.monodromy (γ.trans δ) a = A.monodromy δ (A.monodromy γ a) :=
  (A.pathAction ι).act_trans γ δ a

@[simp] theorem monodromy_refl (x : U (L.poles ι)) :
    A.monodromy (.refl x) = .refl _ :=
  (A.pathAction ι).act_refl x

@[simp] theorem monodromy_symm (γ : πpath x y) :
    A.monodromy γ.symm = (A.monodromy γ).symm :=
  (A.pathAction ι).act_symm γ

theorem proj_eq (a : A.Fiber ι x) : A.proj ι a.val = x :=
  Subtype.ext a.property

theorem monodromy_eq_iff (γ : πpath x y) (a : A.Fiber ι x) (b : A.Fiber ι y) :
    A.monodromy γ a = b ↔ ∃ Γ : πpath a.val b.val,
      Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b) := by
  rw [← (A.projFiber ι y).symm.injective.eq_iff]
  exact Covering.monodromy_eq_iff (A.isCoveringMap ι) _
    ((A.projFiber ι x).symm a) ((A.projFiber ι y).symm b)

def lift (γ : πpath x y) (a : A.Fiber ι x) :
    πpath a.val (A.monodromy γ a).val :=
  (A.isCoveringMap ι).liftPathQuotient γ ((A.projFiber ι x).symm a)

theorem proj_map_injective {a b : A.Pt ι} :
    Injective ((·.map (A.projC ι)) : πpath a b → _) :=
  (A.isCoveringMap ι).injective_path_homotopic_map _ _

theorem proj_lift (γ : πpath x y) (a : A.Fiber ι x) :
    (A.lift γ a).map (A.projC ι) =
      γ.cast (A.proj_eq a) (A.proj_eq (A.monodromy γ a)) :=
  (A.isCoveringMap ι).map_liftPathQuotient γ ((A.projFiber ι x).symm a)

theorem monodromy_eq (γ : πpath x y) (a : A.Fiber ι x) (b : A.Fiber ι y)
    (Γ : πpath a.val b.val)
    (h : Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.monodromy γ a = b :=
  (A.monodromy_eq_iff γ a b).mpr ⟨Γ,h⟩

theorem lift_unique (γ : πpath x y) (a : A.Fiber ι x) (b : A.Fiber ι y)
    (Γ : πpath a.val b.val)
    (h : Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.lift γ a = Γ.cast rfl (congrArg _ (A.monodromy_eq γ a b Γ h)) := by
  apply A.proj_map_injective
  beta_reduce
  rw [proj_lift, Path.Homotopic.Quotient.map_cast, h, Path.Homotopic.Quotient.cast_cast]

theorem lift_trans (γ : πpath x y) (δ : πpath y w) (a : A.Fiber ι x) :
    A.lift (γ.trans δ) a =
      ((A.lift γ a).trans (A.lift δ (A.monodromy γ a))).cast rfl
        (congrArg _ (A.monodromy_trans γ δ a)) := by
  refine A.lift_unique _ a _ _ ?_
  rw [πpath.map_trans, proj_lift, proj_lift, ← πpath.cast_trans]

theorem lift_refl (x : U (L.poles ι)) (a : A.Fiber ι x) :
    A.lift (.refl x) a = (Path.Homotopic.Quotient.refl a.val).cast rfl (by simp) := by
  refine A.lift_unique _ a a _ ?_
  have e {x y : U (L.poles ι)} (h : y = x) :
      (Path.Homotopic.Quotient.refl x).cast h h = .refl y := by subst x; simp
  rw [e]; simp

theorem lift_symm (γ : πpath x y) (a : A.Fiber ι x) :
    A.lift γ.symm (A.monodromy γ a) = (A.lift γ a).symm.cast rfl (by simp) := by
  refine A.lift_unique _ _ a _ ?_
  rw [πpath.map_symm, proj_lift, πpath.cast_symm]

def liftPath (γ : Path x y) (a : A.Fiber ι x) :
    Path a.val (A.monodromy (.mk γ) a).val where
  toContinuousMap := (A.isCoveringMap ι).liftPath γ.toContinuousMap a.val
    (γ.source.trans (A.proj_eq a).symm)
  source' := (A.isCoveringMap ι).liftPath_zero ..
  target' := rfl

@[simp] theorem proj_liftPath (γ : Path x y) (a : A.Fiber ι x) (t) :
    A.proj ι (A.liftPath γ a t) = γ t :=
  congrFun ((A.isCoveringMap ι).liftPath_lifts γ.toContinuousMap a.val
    (γ.source.trans (A.proj_eq a).symm)) t

theorem monodromy_lift (γ : Path x y) (a : A.Fiber ι x) :
    ∃ q : Path a.val (A.monodromy (.mk γ) a).val, ∀ t, A.proj ι (q t) = γ t :=
  ⟨_,A.proj_liftPath γ a⟩

theorem lift_mk (γ : Path x y) (a : A.Fiber ι x) :
    A.lift (.mk γ) a = .mk (A.liftPath γ a) := by
  apply A.proj_map_injective
  beta_reduce
  rw [proj_lift]
  apply congrArg Path.Homotopic.Quotient.mk
  ext t : 2
  exact (A.proj_liftPath γ a t).symm

/-! ## Profinite version -/

def proMonodromy (γ : ProPath x y) : A.Fiber ι x ≃ A.Fiber ι y :=
  (A.pathAction ι).proAct γ

@[simp] theorem proMonodromy_trans (γ : ProPath x y) (δ : ProPath y w) (a : A.Fiber ι x) :
    A.proMonodromy (γ.trans δ) a = A.proMonodromy δ (A.proMonodromy γ a) :=
  (A.pathAction ι).proAct_trans γ δ a

@[simp] theorem proMonodromy_refl (x : U (L.poles ι)) :
    A.proMonodromy (.refl x) = .refl _ :=
  (A.pathAction ι).proAct_refl

@[simp] theorem proMonodromy_symm (γ : ProPath x y) :
    A.proMonodromy γ.symm = (A.proMonodromy γ).symm :=
  (A.pathAction ι).proAct_symm γ

theorem proMonodromy_eq_iff (γ : ProPath x y) (a : A.Fiber ι x) (b : A.Fiber ι y) :
    A.proMonodromy γ a = b ↔ ∃ Γ : ProPath a.val b.val,
      Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b) := by
  rw [← (A.projFiber ι y).symm.injective.eq_iff]
  have : Finite (Pfiber (A.proj ι) x) := (A.proj_finCovering ι).finite x
  change ((A.pathActionIso ι).symm.e y) ((A.pathAction ι).proAct _ _) = _ ↔ _
  rw [← (A.pathActionIso ι).symm.proAct]
  exact Covering.proAct_eq_iff (A.isCoveringMap ι) _
    ((A.projFiber ι x).symm a) ((A.projFiber ι y).symm b)

def proLift (γ : ProPath x y) (a : A.Fiber ι x) :
    ProPath a.val (A.proMonodromy γ a).val :=
  ((A.proMonodromy_eq_iff γ a _).mp rfl).choose

theorem proj_proMap_injective {a b : A.Pt ι} :
    Injective ((·.map (A.projC ι)) : ProPath a b → _) :=
  have : Finite (Pfiber (A.proj ι) (A.proj ι a)) := (A.proj_finCovering ι).finite _
  Covering.proMap_injective (A.isCoveringMap ι) _ _

theorem proj_proLift (γ : ProPath x y) (a : A.Fiber ι x) :
    (A.proLift γ a).map (A.projC ι) =
      γ.cast (A.proj_eq a) (A.proj_eq (A.proMonodromy γ a)) :=
  ((A.proMonodromy_eq_iff γ a _).mp rfl).choose_spec

theorem proMonodromy_eq (γ : ProPath x y) (a : A.Fiber ι x) (b : A.Fiber ι y)
    (Γ : ProPath a.val b.val)
    (h : Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.proMonodromy γ a = b :=
  (A.proMonodromy_eq_iff γ a b).mpr ⟨Γ,h⟩

theorem proLift_unique (γ : ProPath x y) (a : A.Fiber ι x) (b : A.Fiber ι y)
    (Γ : ProPath a.val b.val)
    (h : Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.proLift γ a = Γ.cast rfl (congrArg _ (A.proMonodromy_eq γ a b Γ h)) := by
  apply A.proj_proMap_injective
  beta_reduce
  rw [proj_proLift, ProPath.map_cast, h, ProPath.cast_cast]

theorem proLift_trans (γ : ProPath x y) (δ : ProPath y w) (a : A.Fiber ι x) :
    A.proLift (γ.trans δ) a =
      ((A.proLift γ a).trans (A.proLift δ (A.proMonodromy γ a))).cast rfl
        (congrArg _ (A.proMonodromy_trans γ δ a)) := by
  refine A.proLift_unique _ a _ _ ?_
  rw [ProPath.map_trans, proj_proLift, proj_proLift, ← ProPath.cast_trans]

theorem proLift_refl (x : U (L.poles ι)) (a : A.Fiber ι x) :
    A.proLift (.refl x) a = (ProPath.refl a.val).cast rfl (by simp) := by
  refine A.proLift_unique _ a a _ ?_
  simp

theorem proLift_symm (γ : ProPath x y) (a : A.Fiber ι x) :
    A.proLift γ.symm (A.proMonodromy γ a) = (A.proLift γ a).symm.cast rfl (by simp) := by
  refine A.proLift_unique _ _ a _ ?_
  rw [ProPath.map_symm, proj_proLift, ProPath.symm_cast]

@[simp] theorem proMonodromy_of (γ : πpath x y) :
    A.proMonodromy (.of γ) = A.monodromy γ :=
  (A.pathAction ι).proAct_of γ

theorem proLift_of (γ : πpath x y) (a : A.Fiber ι x) :
    A.proLift (.of γ) a = (ProPath.of (A.lift γ a)).cast rfl (by simp) := by
  refine A.proLift_unique _ a _ _ ?_
  rw [ProPath.map_of, proj_lift, ProPath.of_cast]

theorem lc_proMonodromy (x y : U (L.poles ι)) (a : A.Fiber ι x) :
    IsLocallyConstant (fun γ : ProPath x y => A.proMonodromy γ a) :=
  (A.pathAction ι).lc a

theorem proLift_continuous {X : Type*} [TopologicalSpace X]
    {γ : X → ProPath x y} (hc : Continuous γ) (a : A.Fiber ι x)
    (b : A.Fiber ι y) (hb : ∀ t, b = A.proMonodromy (γ t) a) :
    Continuous (fun t => (A.proLift (γ t) a).cast rfl (congrArg _ (hb t))) := by
  refine ((ProPath.continuous_map _).isClosedEmbedding
    A.proj_proMap_injective).isEmbedding.continuous_iff.mpr ?_
  simp only [Function.comp_def, ProPath.map_cast, proj_proLift, ProPath.cast_cast]
  exact (ProPath.continuous_cast (A.proj_eq a) (A.proj_eq b)).comp hc

/-! ## Naturality -/

variable {A} {B : Cover L}

abbrev pullC (f : A →ₐ[L.R] B) (ι : k →+* ℂ) :
    C(B.Pt ι, A.Pt ι) := ⟨_,continuous_pull f ι⟩

theorem monodromy_pull (f : A →ₐ[L.R] B) (γ : πpath x y) (a : B.Fiber ι x) :
    A.monodromy γ (pullFiber f a) = pullFiber f (B.monodromy γ a) := by
  apply A.monodromy_eq γ _ _ ((B.lift γ a).map (pullC f ι))
  erw [← Path.Homotopic.Quotient.map_comp,
    πpath.map_congr _ (f := (A.projC ι).comp (pullC f ι)) (g := B.projC ι) (proj_pull f), proj_lift,
    Path.Homotopic.Quotient.cast_cast]
  rfl

theorem lift_pull (f : A →ₐ[L.R] B) (γ : πpath x y) (a : B.Fiber ι x) :
    A.lift γ (pullFiber f a) =
      ((B.lift γ a).map (pullC f ι)).cast rfl
        (congrArg Subtype.val (monodromy_pull f γ a)) := by
  refine A.lift_unique γ (pullFiber f a) (pullFiber f _) _ ?_
  erw [← Path.Homotopic.Quotient.map_comp,
    πpath.map_congr _ (f := (A.projC ι).comp (pullC f ι)) (g := B.projC ι) (proj_pull f), proj_lift,
    Path.Homotopic.Quotient.cast_cast]
  rfl

theorem proMonodromy_pull (f : A →ₐ[L.R] B) (γ : ProPath x y) (a : B.Fiber ι x) :
    A.proMonodromy γ (pullFiber f a) = pullFiber f (B.proMonodromy γ a) := by
  apply A.proMonodromy_eq γ _ _ ((B.proLift γ a).map (pullC f ι))
  erw [← ProPath.map_comp,
    ProPath.map_congr _ (f := (A.projC ι).comp (pullC f ι)) (g := B.projC ι) (proj_pull f),
    proj_proLift, ProPath.cast_cast]
  rfl

theorem proLift_pull (f : A →ₐ[L.R] B) (γ : ProPath x y) (a : B.Fiber ι x) :
    A.proLift γ (pullFiber f a) =
      ((B.proLift γ a).map (pullC f ι)).cast rfl
        (congrArg Subtype.val (proMonodromy_pull f γ a)) := by
  refine A.proLift_unique γ (pullFiber f a) (pullFiber f _) _ ?_
  erw [← ProPath.map_comp,
    ProPath.map_congr _ (f := (A.projC ι).comp (pullC f ι)) (g := B.projC ι) (proj_pull f),
    proj_proLift, ProPath.cast_cast]
  rfl

/-! ## Full faithfulness -/

variable (x)

/-- Determination by one fiber. -/
theorem faithfulFiber :
    Injective (fun f : A →ₐ[L.R] B =>
      (pullFiber f : B.Fiber ι x → A.Fiber ι x)) := by
  intro f g h
  apply pull_injective ι
  funext b
  exact congrArg Subtype.val
    ((A.monodromy (direct (B.proj ι b) x)).injective
      ((monodromy_pull f _ ⟨b,rfl⟩).trans ((congrFun h _).trans (monodromy_pull g _ _).symm)))

theorem RET.fullFiber [RET] [IsAlgClosed k] (g : B.Fiber ι x → A.Fiber ι x)
    (h : ∀ (γ : πpath x x) b, A.monodromy γ (g b) = g (B.monodromy γ b)) :
    ∃! f : A →ₐ[L.R] B, pullFiber f = g := by
  obtain ⟨t,ct,ht,et⟩ := Covering.exists_continuous_loops (B.isCoveringMap ι) (A.isCoveringMap ι)
    ((A.projFiber ι x).symm ∘ g ∘ B.projFiber ι x)
    (fun γ b => congrArg (A.projFiber ι x).symm (h γ _))
  obtain ⟨f,rfl,_⟩ := RET.full t ct (fun b => congrArg Subtype.val (ht b))
  have e : pullFiber f = g :=
    funext fun b => Subtype.ext (et ((B.projFiber ι x).symm b))
  exact ⟨f,e,fun _ he => faithfulFiber x (he.trans e.symm)⟩

theorem RET.equivFiber [RET] [IsAlgClosed k] (g : B.Fiber ι x ≃ A.Fiber ι x)
    (h : ∀ (γ : πpath x x) b, A.monodromy γ (g b) = g (B.monodromy γ b)) :
    ∃ f : A ≃ₐ[L.R] B, pullFiber f.toAlgHom = g := by
  obtain ⟨t,ht,et⟩ := Covering.exists_homeo_loops (B.isCoveringMap ι) (A.isCoveringMap ι)
    ((B.projFiber ι x).trans (g.trans (A.projFiber ι x).symm))
    (fun γ b => congrArg (A.projFiber ι x).symm (h γ _))
  obtain ⟨f,hf⟩ := RET.exists_equiv t (fun b => congrArg Subtype.val (ht b))
  exact ⟨f, funext fun b => Subtype.ext ((congrFun hf b.val).trans
    (et ((B.projFiber ι x).symm b)))⟩

variable {x} (A)

theorem exists_monodromy_eq (a : A.Fiber ι x) (b : A.Fiber ι y) :
    (∃ γ : πpath x y, A.monodromy γ a = b) ↔ Joined a.val b.val := by
  simp_rw [← (A.projFiber ι y).symm.injective.eq_iff]
  exact Covering.exists_monodromy_eq (A.isCoveringMap ι)
    ((A.projFiber ι x).symm a) ((A.projFiber ι y).symm b)

theorem locallyPath (ι : k →+* ℂ) :
    LocallyPathConnectedSpace (A.Pt ι) :=
  Covering.locallyPath (A.isCoveringMap ι)

theorem connected_iff_monodromy (x : U (L.poles ι)) :
    ConnectedSpace (A.Pt ι) ↔ Nonempty (A.Fiber ι x) ∧
      ∀ a b : A.Fiber ι x, ∃ γ : πpath x x, A.monodromy γ a = b := by
  let m (a : A.Pt ι) := A.monodromy (direct (A.proj ι a) x) ⟨a,rfl⟩
  simp only [exists_monodromy_eq]
  constructor
  · intro h
    have := A.locallyPath ι
    have : PathConnectedSpace (A.Pt ι) := .of_locallyPathConnectedSpace
    exact ⟨h.toNonempty.map m, fun _ _ => PathConnectedSpace.joined _ _⟩
  · rintro ⟨ne,h⟩
    have j a : Joined a (m a).val :=
      (A.exists_monodromy_eq (x := A.proj ι a) ⟨a,rfl⟩ _).mp ⟨direct _ _,rfl⟩
    have : PathConnectedSpace (A.Pt ι) :=
      ⟨ne.map Subtype.val, fun a b => (j a).trans ((h _ _).trans (j b).symm)⟩
    infer_instance

/-! ## Local sections -/

def directSection (x : U (L.poles ι)) (a : A.Fiber ι x) (t : ℂ) : A.Pt ι :=
  (A.monodromy (direct x (toU _ t)) a).val

theorem tendsto_monodromy (a : A.Fiber ι x) :
    Tendsto (fun y => (A.monodromy (direct x y) a).val) (𝓝 x) (𝓝 a.val) :=
  (A.isCoveringMap ι).tendsto_monodromy_direct ((A.projFiber ι x).symm a)

theorem continuousAt_monodromy (a : A.Fiber ι x)
    (h : segment ℝ (x : ℂ) y ⊆ U (L.poles ι)) :
    ContinuousAt (fun y => (A.monodromy (direct x y) a).val) y := by
  apply (A.tendsto_monodromy (A.monodromy (direct x y) a)).congr'
  filter_upwards [eventually_direct_trans h] with _ he
  rw [← he, monodromy_trans]

@[simp] theorem directSection_coe (a : A.Fiber ι x) (y : U (L.poles ι)) :
    A.directSection x a y = (A.monodromy (direct x y) a).val := by
  rw [directSection, toU_coe]

theorem z_directSection (a : A.Fiber ι x) {t : ℂ} (ht : t ∈ U (L.poles ι)) :
    A.z (A.directSection x a t) = t :=
  (A.monodromy _ a).prop.trans (coe_toU ht)

theorem continuousAt_directSection (a : A.Fiber ι x) {t : ℂ}
    (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) :
    ContinuousAt (A.directSection x a) t := by
  let y : U (L.poles ι) := ⟨t,h (right_mem_segment ..)⟩
  change Tendsto _ (𝓝 t) (𝓝 (A.directSection x a y))
  rw [directSection_coe]
  exact (A.continuousAt_monodromy (y := y) a h).tendsto.comp (tendsto_toU y)

open Analytic

theorem holAt_directSection (a : A.Fiber ι x) {t : ℂ}
    (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) :
    HolAt (A.directSection x a) t :=
  (A.regAt_z_iff (A.continuousAt_directSection a h)).mp <|
    holAt_iff.mpr (analyticAt_id.congr
      (((isOpen_U _).eventually_mem (h (right_mem_segment ..))).mono
        (fun _ hw => (A.z_directSection a hw).symm)))

theorem analytic_directSection (a : A.Fiber ι x) {t : ℂ}
    (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) (s : A) :
    AnalyticAt ℂ (fun w => A.directSection x a w s) t :=
  ((Sol.regAt_apply _ s).comp (A.holAt_directSection a h)).analyticAt

theorem monodromy_analytic (a : A.Fiber ι x) (s : A) :
    AnalyticAt ℂ (fun w => (A.monodromy (direct x (toU _ w)) a).val s) (x : ℂ) :=
  A.analytic_directSection a
    (by rw [segment_same]; exact singleton_subset_iff.mpr x.prop) s

theorem proj_lift_direct (a : A.Fiber ι x) (y : U (L.poles ι)) :
    (A.lift (direct x y) a).map (A.projC ι) = direct _ _ := by
  rw [proj_lift, direct_cast]
  rfl

theorem extend_lift_direct {s : Set ℂ} (cs : Convex ℝ s) (hs : s ⊆ U (L.poles ι))
    (hx : (x : ℂ) ∈ s) (a : A.Fiber ι x)
    (r : Path (A.monodromy (direct x y) a).val (A.monodromy (direct x w) a).val)
    (hr : ∀ u, A.z (r u) ∈ s) :
    A.lift (direct x w) a = (A.lift (direct x y) a).trans (.mk r) := by
  apply A.proj_map_injective
  beta_reduce
  have e : (Path.Homotopic.Quotient.mk r).map (A.projC ι) = direct _ _ :=
    eq_direct (p := r.map (A.projC ι).continuous) cs hs hr
  rw [πpath.map_trans, e, proj_lift_direct, proj_lift_direct]
  apply (direct_trans cs hs _ _ _).symm
  · change A.z a.val ∈ s; rw [a.property]; exact hx
  · simpa using hr 0
  · simpa using hr 1

/-- In the format of `BranchAt` from `Curves.Integrals.PathDeriv`. -/
theorem branch_directSection (a : A.Fiber ι x) {t : ℂ}
    (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) :
    ∀ V ∈ 𝓝 (A.directSection x a t), ∀ᶠ w in 𝓝 t,
      ∃ r : Path (A.directSection x a t) (A.directSection x a w),
        (∀ u, r u ∈ V) ∧
          A.lift (direct x (toU _ w)) a =
            (A.lift (direct x (toU _ t)) a).trans (.mk r) := by
  intro V hV
  have := A.locallyPath ι
  obtain ⟨s,hs,os,cs,hx,ht⟩ :=
    exists_open_convex_of_segment_subset (isOpen_U _) h
  have hn : A.z ⁻¹' s ∈ 𝓝 (A.directSection x a t) := by
    apply (os.preimage (A.continuous_z ι)).mem_nhds
    show A.z _ ∈ s
    rw [z_directSection A a (hs ht)]
    exact ht
  filter_upwards [(A.continuousAt_directSection a h).tendsto.eventually
    (pathComponentIn_mem_nhds (inter_mem hV hn))] with _ hj
  obtain ⟨r,hr⟩ := hj
  exact ⟨r, fun u => (hr u).1, A.extend_lift_direct cs hs hx a r (fun u => (hr u).2)⟩

/-! ## The unit cover -/

namespace UnitCover

/-- The unique sheet of the unit cover. -/
def sheet (x : U (L.poles ι)) : (unit L).Fiber ι x :=
  ⟨(L.solEquiv ι).symm x, congrArg Subtype.val ((L.solEquiv ι).apply_symm_apply x)⟩

theorem eq_sheet (a : (unit L).Fiber ι x) : a = sheet x :=
  Subtype.ext ((L.solEquiv ι).injective
    (Subtype.ext (a.property.trans (sheet x).property.symm)))

theorem monodromy_unit (γ : πpath x y) (a : (unit L).Fiber ι x) :
    (unit L).monodromy γ a = sheet y :=
  eq_sheet _

theorem lift_unit (γ : πpath x y) :
    (unit L).lift γ (sheet x) =
      (γ.map ((L.solEquiv ι).symm : C(U (L.poles ι), Sol ι L.R))).cast rfl
        (congrArg Subtype.val (monodromy_unit γ _)) := by
  refine (unit L).lift_unique γ _ (sheet y) _ ?_
  erw [← Path.Homotopic.Quotient.map_comp, πpath.map_congr _
    (f := ((unit L).projC ι).comp ((L.solEquiv ι).symm : C(U (L.poles ι), Sol ι L.R))) (g := .id _)
    ((L.solEquiv ι).apply_symm_apply), πpath.map_id]
  rfl

theorem proMonodromy_unit (γ : ProPath x y) (a : (unit L).Fiber ι x) :
    (unit L).proMonodromy γ a = sheet y :=
  eq_sheet _

theorem proLift_unit (γ : ProPath x y) :
    (unit L).proLift γ (sheet x) =
      (γ.map ((L.solEquiv ι).symm : C(U (L.poles ι), Sol ι L.R))).cast rfl
        (congrArg Subtype.val (proMonodromy_unit γ _)) := by
  refine (unit L).proLift_unique γ _ (sheet y) _ ?_
  erw [← ProPath.map_comp, ProPath.map_congr _
    (f := ((unit L).projC ι).comp ((L.solEquiv ι).symm : C(U (L.poles ι), Sol ι L.R))) (g := .id _)
    ((L.solEquiv ι).apply_symm_apply), ProPath.map_id]
  rfl

end UnitCover

end OAI.NumberTheory.Transcendence.Curves.Cover

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Paths.Sheets
section

/-! # Finite path sheets

Interfaces for arithmetic covers carrying concrete monodromy labels.

* `Cover.FrameSheets`: fibers labeled by full frames of truncated path
  modules (modulo any positive integer).
* `Line.PathSheets`: the characteristic path cover itself, with fibers
  identified with the actual images.

These are schemes over the original number field, with markings at all
complex points compatible with arbitrary Galois conjugation. Also includes
arithmetic splitting covers of polynomially bounded degree.

Both interfaces are assembly nodes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Series Matrix Function

variable {k : Type} [Field k] {L : Line k}

namespace Cover

/-- A finite étale cover over A, presented as a cover of the line and
a map. The tags label fibers over A as full sets of linear frames on
the truncated path module from a fixed basepoint. -/
structure FrameSheet (A : Cover L) (a : Sol (RingHom.id k) A) (α : Type)
    [Finite α] [DecidableEq α] (n m : ℕ) [NeZero m] where
  E : Cover L
  proj : A →ₐ[L.R] E
  tag {ι : k →+* ℂ} (b : PathBasis (A.Pt ι) α) (u : E.Pt ι) : GL (Word α n) (ZMod m)
  bijective {ι : k →+* ℂ} (b : PathBasis (A.Pt ι) α) :
    Bijective fun u => (pull proj u, tag b u)
  tag_tr {ι : k →+* ℂ} (b : PathBasis (A.Pt ι) α) {u v : E.Pt ι} (p : ProPath u v) :
    tag b v = labelGL (b.proLabel (ZMod m) n (p.map (pullC proj ι))) * tag b u
  tag_conj {ι ι' : k →+* ℂ} (b : PathBasis (A.Pt ι) α) (b' : PathBasis (A.Pt ι') α)
      {σ : Gal(ℂ/ℚ)} {u : E.Pt ι} {u' : E.Pt ι'} (h : Sol.Conj σ u u') :
    tag b' u' = GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) (pull proj u) (a.extend ι') (pull proj u') σ) * tag b u
  split : ∃ T : Cover L, T.Regular ∧ E.SplitBy T ∧
    T.deg ≤ A.deg.factorial * m ^ (Nat.card (Word α n) ^ 2 * A.deg)

class FrameSheets : Prop where
  nonempty {k : Type} [Field k] [NumberField k] {L : Line k} {A : Cover L} {α : Type}
    [Finite α] [DecidableEq α] {ι : k →+* ℂ} (b : PathBasis (A.Pt ι) α)
    (a : Sol (RingHom.id k) A) (n m : ℕ) [NeZero m] :
    Nonempty (A.FrameSheet a α n m)

namespace FrameSheet

variable {A : Cover L} {a : Sol (RingHom.id k) A} {α : Type}
  [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]

variable (s : A.FrameSheet a α n m)
  {ι : k →+* ℂ} (b b' : PathBasis (A.Pt ι) α)

def label (z : ℂ) :
    s.E.Fiber ι z ≃ A.Fiber ι z × GL (Word α n) (ZMod m) :=
  Equiv.ofBijective (fun u => (pullFiber s.proj u, s.tag b u.val)) (by
    constructor
    · intro u v h
      exact Subtype.ext ((s.bijective b).1 (congrArg (fun t => (t.1.val, t.2)) h))
    · rintro ⟨x, g⟩
      obtain ⟨u, h⟩ := (s.bijective b).2 (x.val, g)
      have hx : pull s.proj u = x.val := congrArg Prod.fst h
      have hz : s.E.z u = z := by rw [← z_pull s.proj, hx, x.property]
      have hg : s.tag b u = g := congrArg Prod.snd h
      exact ⟨⟨u, hz⟩, Prod.ext (Subtype.ext hx) hg⟩)

@[simp] theorem label_apply (z) (u : s.E.Fiber ι z) :
    s.label b z u = (pullFiber s.proj u, s.tag b u.val) := rfl

@[simp] theorem pullFiber_label_symm (z) (xg) :
    pullFiber s.proj ((s.label b z).symm xg) = xg.1 :=
  congrArg Prod.fst ((s.label b z).apply_symm_apply xg)

@[simp] theorem tag_label_symm (z) (xg) :
    s.tag b ((s.label b z).symm xg).val = xg.2 :=
  congrArg Prod.snd ((s.label b z).apply_symm_apply xg)

include b in
theorem deg_eq :
    s.E.deg = A.deg * Nat.card (GL (Word α n) (ZMod m)) := by
  have hz := (A.eval_isUnit (a.extend ι)).ne_zero
  have h := Nat.card_congr (s.label b (A.z (a.extend ι)))
  rw [Nat.card_prod, Nat.card_eq_fintype_card, s.E.card_fiber hz,
    Nat.card_eq_fintype_card, A.card_fiber hz] at h
  exact h

theorem tag_proMonodromy {x y : U (L.poles ι)} (p : ProPath x y) (u : s.E.Fiber ι x) :
    s.tag b (s.E.proMonodromy p u).val =
      labelGL (b.proLabel (ZMod m) n (A.proLift p (pullFiber s.proj u))) * s.tag b u.val := by
  rw [s.tag_tr b (s.E.proLift p u), proLift_pull]
  congr 2
  exact Subtype.ext (b.proBetti_cast ..).symm

theorem tag_change [ProGalois] (u : s.E.Pt ι) :
    s.tag b' u =
      b.transportGL (ZMod m) n b' (a.extend ι) (.refl (pull s.proj u)) * s.tag b u := by
  have h := s.tag_conj b b' (.one u)
  rwa [PathBasis.galMatrix_change, PathBasis.map_transportGL] at h

theorem tag_monodromy_same {x y : U (L.poles ι)} (p : πpath x y) (u : s.E.Fiber ι x) :
    s.tag b (s.E.monodromy p u).val =
      b.transportGL (ZMod m) n b (a.extend ι) (A.lift p (pullFiber s.proj u)) * s.tag b u.val := by
  rw [← proMonodromy_of, tag_proMonodromy, proLift_of, PathBasis.transportGL_same_eq]
  congr 2
  apply Subtype.ext
  simp

theorem tag_monodromy [ProGalois]
    {x y : U (L.poles ι)} (p : πpath x y) (u : s.E.Fiber ι x) :
    s.tag b' (s.E.monodromy p u).val =
      b.transportGL (ZMod m) n b' (a.extend ι) (A.lift p (pullFiber s.proj u)) * s.tag b u.val := by
  rw [tag_monodromy_same, s.tag_change b b', ← mul_assoc]
  erw [PathBasis.transportGL_mul, Path.Homotopic.Quotient.refl_trans]
  rfl

end FrameSheet
end Cover

abbrev Cover.asFinEt (E : Cover L) : FinEt k L.R where
  carrier := E

namespace Cover

variable (E : Cover L)

section
variable {M : Type} [CommRing M] {ι : k →+* M}

def fiberOfSolEq (x : Sol ι L.R) (z : M) (e : x L.t = z) :
    Sol x.toRingHom E ≃ E.Fiber ι z :=
  (Sol.restrictFiberEquiv E x).symm.trans <| Equiv.subtypeEquiv (.refl _) <|
    fun _ => ⟨fun h => (congrArg (fun v : Sol ι L.R => v L.t) h).trans e,
      fun h => L.sol_ext (h.trans e.symm)⟩

def fiberOfSol (x : Sol ι L.R) :
    Sol x.toRingHom E ≃ E.Fiber ι (x L.t) :=
  E.fiberOfSolEq x (x L.t) rfl

@[simp] theorem fiberOfSolEq_apply (x : Sol ι L.R) (z e u a) :
    (E.fiberOfSolEq x z e u).val a = u a := rfl

@[simp] theorem fiberOfSolEq_symm_apply (x : Sol ι L.R) (z e u a) :
    (E.fiberOfSolEq x z e).symm u a = u.val a := rfl

@[simp] theorem fiberOfSol_apply (x : Sol ι L.R) (u a) :
    (E.fiberOfSol x u).val a = u a := rfl

@[simp] theorem fiberOfSol_symm_apply (x : Sol ι L.R) (u a) :
    (E.fiberOfSol x).symm u a = u.val a := rfl

end

variable {ι : k →+* ℂ} {x y : Sol ι L.R} {z w : U (L.poles ι)}

theorem fiberOfSolEq_tr (hx : x L.t = z) (hy : y L.t = w)
    (p : ProPath x y) (q : ProPath z w)
    (h : q = (p.map (L.solEquiv ι : C(Sol ι L.R, U (L.poles ι)))).cast
      (Subtype.ext hx.symm) (Subtype.ext hy.symm))
    (u : E.asFinEt.Fiber x) :
    E.fiberOfSolEq y w hy (E.asFinEt.tr p u) =
      E.proMonodromy q (E.fiberOfSolEq x z hx u) := by
  obtain ⟨r, hr⟩ := (E.asFinEt.tr_eq_iff p u _).mp rfl
  refine (E.proMonodromy_eq q _ _ r ?_).symm
  erw [ProPath.map_comp r (E.asFinEt.proj ι) (L.solEquiv ι : C(Sol ι L.R, U (L.poles ι))),
    hr, ProPath.map_cast, h, ProPath.cast_cast]
  rfl

theorem fiberOfSol_tr (p : ProPath x y) (u : E.asFinEt.Fiber x) :
    E.fiberOfSol y (E.asFinEt.tr p u) =
      E.proMonodromy (p.map (L.solEquiv ι : C(Sol ι L.R, U (L.poles ι)))) (E.fiberOfSol x u) :=
  E.fiberOfSolEq_tr (z := L.solEquiv ι x) (w := L.solEquiv ι y) rfl rfl p _ rfl u

theorem card_asFinEt_fiber (x : Sol ι L.R) :
    Nat.card (E.asFinEt.Fiber x) = E.deg := by
  exact (Nat.card_congr (E.fiberOfSol x)).trans (by
    rw [Nat.card_eq_fintype_card, E.card_fiber (L.eval_isUnit x).ne_zero])

end Cover

namespace Line

/-- Path sheet. Connected geometric monodromy is precisely the
truncated path image in the specified coefficients. -/
structure PathSheet (L : Line k) (a : Sol (RingHom.id k) L.R) (α : Type)
    [Finite α] [DecidableEq α] (n m : ℕ) [NeZero m] where
  E : Cover L
  label {ι : k →+* ℂ} (b : PathBasis (Sol ι L.R) α) (x : Sol ι L.R) :
    E.asFinEt.Fiber x ≃ magnusImage (ZMod m) α n
  label_tr {ι : k →+* ℂ} (b : PathBasis (Sol ι L.R) α) {x y : Sol ι L.R}
      (p : ProPath x y) (u : E.asFinEt.Fiber x) :
    label b y (E.asFinEt.tr p u) = b.proLabel (ZMod m) n p * label b x u
  label_conj {ι ι' : k →+* ℂ} (b : PathBasis (Sol ι L.R) α)
      (b' : PathBasis (Sol ι' L.R) α)
      {x : Sol ι L.R} {x' : Sol ι' L.R} {σ : Gal(ℂ/ℚ)}
      {u : E.asFinEt.Fiber x} {u' : E.asFinEt.Fiber x'} (h : Sol.Conj σ u u') :
    (label b' x' u').val.coeff =
      (GeneralLinearGroup.map (ZHat.mod m)
        (b.galMatrix n b' (a.extend ι) x (a.extend ι') x' σ)).val *ᵥ (label b x u).val.coeff
  regular {K : Type} [Field K] [IsAlgClosed K] (ι : k →+* K) : (E.map ι).Regular
  split : ∃ T : Cover L, T.Regular ∧ E.SplitBy T ∧
    T.deg ≤ m ^ (Nat.card (Word α n) ^ 2)

class PathSheets : Prop where
  nonempty {k : Type} [Field k] [NumberField k] {L : Line k} {α : Type}
    [Finite α] [DecidableEq α] {ι : k →+* ℂ} (b : PathBasis (Sol ι L.R) α)
    (a : Sol (RingHom.id k) L.R) (n m : ℕ) [NeZero m] :
    Nonempty (L.PathSheet a α n m)

namespace PathSheet

variable {a : Sol (RingHom.id k) L.R} {α : Type} [Finite α] [DecidableEq α]
  {n m : ℕ} [NeZero m] (s : L.PathSheet a α n m)
  {ι : k →+* ℂ} (b : PathBasis (Sol ι L.R) α) {x y : Sol ι L.R}

include b

theorem deg_eq :
    s.E.deg = Nat.card (magnusImage (ZMod m) α n) :=
  (s.E.card_asFinEt_fiber (a.extend ι)).symm.trans (Nat.card_congr (s.label b _))

theorem deg_dvd : s.E.deg ∣ m ^ Nat.card (Word α n) := by
  rw [s.deg_eq b]
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using
    card_magnusImage_dvd (R := ZMod m) (α := α) (n := n)

theorem exists_tr (u : s.E.asFinEt.Fiber x) (v : s.E.asFinEt.Fiber y) :
    ∃ p, s.E.asFinEt.tr p u = v := by
  obtain ⟨p, hp⟩ := b.proLabel_surjective (x := x) (y := y)
    (s.label b y v * (s.label b x u)⁻¹)
  exact ⟨p, (s.label b y).injective (by rw [s.label_tr, hp]; simp)⟩

theorem tr_eq_tr_iff (p q : ProPath x y) (u : s.E.asFinEt.Fiber x) :
    s.E.asFinEt.tr p u = s.E.asFinEt.tr q u ↔
      b.proBetti (ZMod m) n p = b.proBetti (ZMod m) n q := by
  rw [← (s.label b y).injective.eq_iff, s.label_tr, s.label_tr, mul_left_inj]
  exact Subtype.val_injective.eq_iff.symm

theorem tr_eq_self_iff (p : ProPath x x) (u : s.E.asFinEt.Fiber x) :
    s.E.asFinEt.tr p u = u ↔ b.proBetti (ZMod m) n p = 1 := by
  simpa using s.tr_eq_tr_iff b p (.refl _) u

end PathSheet
end Line

end OAI.NumberTheory.Transcendence.Curves

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Paths.GalExists
section

/-! # Existence of matched paths

Profinite path transport constraints into finite fibers are clopen.
By compactness, to find a profinite path satisfying a tensor-stable
family of constraints, it suffices to check that each pair of points
to match is joined. For curves (`CurveComponents`) this in turn can
be tested on geometric idempotents.

In particular we prove existence of Galois conjugate profinite paths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TensorProduct Set Filter Topology

/-! ## Points on tensor products -/

namespace Sol

variable {R A B K K' : Type*}
  [CommRing R] [CommRing A] [CommRing B] [CommRing K] [CommRing K']
  [Algebra R A] [Algebra R B] {ι : R →+* K}

def tensorLift (a : Sol ι A) (b : Sol ι B) : Sol ι (A ⊗[R] B) :=
  letI := ι.toAlgebra
  equivAlgHom.symm (Algebra.TensorProduct.lift
    (equivAlgHom a) (equivAlgHom b) (fun _ _ => .all _ _))

@[simp] theorem tensorLift_tmul (a : Sol ι A) (b : Sol ι B) (x : A) (y : B) :
    tensorLift a b (x ⊗ₜ[R] y) = a x * b y := by
  let := ι.toAlgebra
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => .all _ _) _ _

@[simp] theorem tensorLift_comp_left (a : Sol ι A) (b : Sol ι B) :
    (a.tensorLift b).comp Algebra.TensorProduct.includeLeft = a := by
  apply Sol.ext; intro x; simp

@[simp] theorem tensorLift_comp_right (a : Sol ι A) (b : Sol ι B) :
    (a.tensorLift b).comp Algebra.TensorProduct.includeRight = b := by
  apply Sol.ext; intro x; simp

theorem tensor_ext {a b : Sol ι (A ⊗[R] B)}
    (hl : a.comp Algebra.TensorProduct.includeLeft = b.comp Algebra.TensorProduct.includeLeft)
    (hr : a.comp Algebra.TensorProduct.includeRight = b.comp Algebra.TensorProduct.includeRight) :
    a = b :=
  letI := ι.toAlgebra
  equivAlgHom.injective <| Algebra.TensorProduct.ext
    (congrArg equivAlgHom hl) (congrArg equivAlgHom hr)

theorem tensorLift_map_apply (σ : K →+* K') {ι' : R →+* K'}
    {a : Sol ι A} {b : Sol ι B}
    {a' : Sol ι' A} {b' : Sol ι' B}
    (ha : ∀ z, σ (a z) = a' z) (hb : ∀ z, σ (b z) = b' z)
    (z : A ⊗[R] B) : σ (a.tensorLift b z) = a'.tensorLift b' z := by
  induction z with
  | tmul x y => simp [ha, hb]
  | add u v hu hv => simp only [map_add, hu, hv]

end Sol

namespace Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}

namespace FinEt

instance [SmoothCurve k A] (B : FinEt k A) : SmoothCurve k B :=
  SmoothCurve.of_etale k A B

abbrev tensor (B D : FinEt k A) : FinEt k A where
  carrier := B ⊗[A] D
  etale := Algebra.Etale.comp A B _

theorem tr_tensorLift (B D : FinEt k A) (p : ProPath x y) (u : B.Fiber x) (v : D.Fiber x) :
    (B.tensor D).tr p (u.tensorLift v) = (B.tr p u).tensorLift (D.tr p v) := by
  apply Sol.tensor_ext
  · rw [← tr_comp, Sol.tensorLift_comp_left, Sol.tensorLift_comp_left]
  · rw [← tr_comp, Sol.tensorLift_comp_right, Sol.tensorLift_comp_right]

theorem tr_tensorLift_eq_iff (B D : FinEt k A) (p : ProPath x y)
    (u : B.Fiber x) (v : D.Fiber x) (u' : B.Fiber y) (v' : D.Fiber y) :
    (B.tensor D).tr p (u.tensorLift v) = u'.tensorLift v' ↔
      B.tr p u = u' ∧ D.tr p v = v' := by
  rw [tr_tensorLift]
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun z => z.comp Algebra.TensorProduct.includeLeft) h,
      by simpa using congrArg (fun z => z.comp Algebra.TensorProduct.includeRight) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem exists_tr_iff (B : FinEt k A) (u : B.Fiber x) (v : B.Fiber y) :
    (∃ p, B.tr p u = v) ↔ Joined (B.point u) (B.point v) := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨q, _⟩ := (B.tr_eq_iff ..).mp h
    exact q.joined
  · intro h
    let q : ProPath (B.point u) (B.point v) := ⟨h, 1⟩
    exact ⟨(q.map (B.proj ι)).cast (B.proj_point u).symm (B.proj_point v).symm,
      (B.tr_eq_iff ..).mpr ⟨q, by
        erw [ProPath.cast_cast]
        rfl⟩⟩

end FinEt

/-- Existence of a profinite path satisfying any tensor-stable family of
constraints, once they are individually feasible. -/
theorem ProPath.exists_for_rel (hxy : Joined x y)
    (r : (B : FinEt k A) → B.Fiber x → B.Fiber y → Prop)
    (hj : ∀ B u v, r B u v → Joined (B.point u) (B.point v))
    (ht : ∀ B D u v w z, r B u v → r D w z → r (B.tensor D) (u.tensorLift w) (v.tensorLift z)) :
    ∃ p, ∀ B u v, r B u v → B.tr p u = v := by
  let I := (B : FinEt k A) × (u : B.Fiber x) × {v : B.Fiber y // r B u v}
  rcases isEmpty_or_nonempty I with h|h
  · exact ⟨⟨hxy, 1⟩, fun B u v h' => (h.false ⟨B, u, v, h'⟩).elim⟩
  let t (i : I) := {p | i.1.tr p i.2.1 = i.2.2.val}
  have hc i : IsClosed (t i) := ((i.1.lc _ _ _).isClopen_fiber _).isClosed
  have hn i : (t i).Nonempty := (i.1.exists_tr_iff ..).mpr (hj _ _ _ i.2.2.property)
  have hd : Directed (· ⊇ ·) t := by
    rintro ⟨B, u, v, hr⟩ ⟨D, w, z, hr'⟩
    refine ⟨⟨_, _, _, ht B D u v w z hr hr'⟩, fun p hp => ?_, fun p hp => ?_⟩
    · exact ((B.tr_tensorLift_eq_iff D p u w v z).mp hp).1
    · exact ((B.tr_tensorLift_eq_iff D p u w v z).mp hp).2
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t hd hn (fun i => (hc i).isCompact) hc
  exact ⟨p, fun B u v h => mem_iInter.mp hp ⟨B, u, v, h⟩⟩

/-! ## Testing components -/

theorem idempotent_eq_of_joined (h : Joined x y) (a : A) (ha : IsIdempotentElem a) :
    x a = y a := by
  let f (x : Sol ι A) : ({0, 1} : Set ℂ) :=
    ⟨x a, IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map x)⟩
  let p := h.somePath.map (f := f) ((Sol.continuous_apply _).subtype_mk _)
  exact congrArg Subtype.val ((isPreconnected_range p.continuous).subsingleton
    ⟨0, p.source⟩ ⟨1, p.target⟩)

variable [CurveComponents]

theorem joined_iff_idempotent [IsAlgClosed k] [SmoothCurve k A] :
    Joined x y ↔ ∀ a, IsIdempotentElem a → x a = y a := by
  have : CharZero k := ι.charZero
  refine ⟨fun h => idempotent_eq_of_joined h, fun h => ?_⟩
  obtain ⟨a, ha, h'⟩ := CurveComponents.cut x
  exact (h' y).mp ((h a ha) ▸ ((h' x).mpr (.refl x)))

theorem joined_iff_tensor_idempotent [SmoothCurve k A]
    {L : Type} [Field L] [IsAlgClosed L] [Algebra k L] (j : L →+* ℂ)
    {x y : Sol (j.comp (algebraMap k L)) A} :
    Joined x y ↔ ∀ a : L ⊗[k] A, IsIdempotentElem a → x.extendTensor a = y.extendTensor a := by
  let e : Sol j (L ⊗[k] A) ≃ₜ _ := Sol.tensorHomeomorph
  rw [← joined_iff_idempotent]
  change Joined x y ↔ Joined (e.symm x) (e.symm y)
  exact ⟨fun h => ⟨h.somePath.map e.symm.continuous⟩,
    fun h => by simpa using (show Joined _ _ from ⟨h.somePath.map e.continuous⟩)⟩

theorem joined_conj [SmoothCurve k A]
    (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (h : Joined x y) : Joined x' y' := by
  let := ι.toAlgebra
  have he : ι' = (σ : ℂ →+* ℂ).comp (algebraMap k ℂ) :=
    RingHom.ext (fun a => (hx.base a).symm)
  subst ι'
  have key (x : Sol ι A) (x' : Sol ((σ : ℂ →+* ℂ).comp (algebraMap k ℂ)) A)
      (hx : Sol.Conj σ x x') (a : ℂ ⊗[k] A) :
      σ (x.extendTensor (σ := RingHom.id ℂ) a) = x'.extendTensor a := by
    induction a with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b => simp [hx b]
  refine (joined_iff_tensor_idempotent _).mpr (fun a ha => ?_)
  rw [← key x x' hx, ← key y y' hy]
  exact congrArg σ ((joined_iff_tensor_idempotent (RingHom.id ℂ)).mp h a ha)

theorem ProPath.exists_galRel [SmoothCurve k A]
    (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (p : ProPath x y) : ∃ p' : ProPath x' y', GalRel σ p p' := by
  let r (B : FinEt k A) (u' : B.Fiber x') (v' : B.Fiber y') :=
    ∃ u : B.Fiber x, Sol.Conj σ u u' ∧ Sol.Conj σ (B.tr p u) v'
  obtain ⟨p', hp'⟩ := ProPath.exists_for_rel (joined_conj hx hy p.joined) r (by
      rintro B u' v' ⟨u, hu, hv⟩
      exact joined_conj (σ := σ) hu hv ((B.exists_tr_iff ..).mp ⟨p, rfl⟩))
    (by
      rintro B D u' v' w' z' ⟨u, hu, hv⟩ ⟨w, hw, hz⟩
      refine ⟨u.tensorLift w, Sol.tensorLift_map_apply (σ : ℂ →+* ℂ) hu hw, ?_⟩
      rw [FinEt.tr_tensorLift]
      exact Sol.tensorLift_map_apply (σ : ℂ →+* ℂ) hv hz)
  refine ⟨p', hx, hy, fun B u u' hu => ?_⟩
  rw [hp' B u' _ ⟨u, hu, Sol.Conj.conj σ hy _⟩]
  exact .conj σ hy _

omit [CurveComponents] in
abbrev FinEt.trivial (k A : Type) [Field k] [CommRing A] [Algebra k A] : FinEt k A where
  carrier := A

set_option maxHeartbeats 1600000 in
/-- Over algebraically closed ground field, every natural transport
on finite étale algebras comes from a profinite path.
(In particular, it's automatically invertible.) -/
theorem ProPath.exists_tr_of_natural [IsAlgClosed k] [SmoothCurve k A]
    (f : (B : FinEt k A) → B.Fiber x → B.Fiber y)
    (hn : ∀ (B D : FinEt k A) (g : D.carrier →ₐ[A] B.carrier) (u : B.Fiber x),
      f D (u.comp g) = (f B u).comp g) :
    ∃ p : ProPath x y, ∀ (B : FinEt k A) u, B.tr p u = f B u := by
  have : CharZero k := ι.charZero
  have hj (B : FinEt k A) (u : B.Fiber x) : Joined (B.point u) (B.point (f B u)) := by
    obtain ⟨r, hr, h⟩ := CurveComponents.cut (B.point u)
    have hu : IsUnit (u.toRingHom r) := isUnit_iff_ne_zero.mpr ((h _).mpr (.refl _))
    let D : FinEt k A :=
      { carrier := Localization.Away r
        etale := Algebra.Etale.comp A B _
        finite := .of_surjective (IsScalarTower.toAlgHom A B _).toLinearMap
          (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem r hr) }
    let i : B →ₐ[A] D := IsScalarTower.toAlgHom ..
    let v : D.Fiber x := ⟨IsLocalization.Away.lift r hu,
      fun a => by rw [← i.commutes]; exact (IsLocalization.Away.lift_eq ..).trans (u.commutes a)⟩
    apply (h _).mp
    rw [show u = v.comp i from by
      apply Sol.ext; intro a
      rw [Sol.comp_apply]
      exact (IsLocalization.Away.lift_eq (S := Localization.Away r) r hu a).symm, hn]
    exact ((IsLocalization.Away.algebraMap_isUnit r).map (f D v)).ne_zero
  have hxy : Joined x y := by
    let B := FinEt.trivial k A
    let u : B.Fiber x := ⟨x.toRingHom, fun _ => rfl⟩
    exact ⟨((hj B u).somePath.map (B.proj ι).continuous).cast
      (B.proj_point u).symm (B.proj_point _).symm⟩
  obtain ⟨p, hp⟩ := exists_for_rel hxy (fun B u v => f B u = v)
    (by rintro B u _ rfl; exact hj B u)
    (by
      rintro B D u _ v _ rfl rfl
      apply Sol.tensor_ext
      · rw [← hn _ B, Sol.tensorLift_comp_left, Sol.tensorLift_comp_left]
      · rw [← hn _ D, Sol.tensorLift_comp_right, Sol.tensorLift_comp_right])
  exact ⟨p, fun B u => hp B u _ rfl⟩

section
variable {L M D : Type} [Field L] [CommRing M] [Nontrivial M] [CommRing D]

theorem joined_of_specialization [SmoothCurve k A] [IsAlgClosed L]
    (j : k →+* L) (d : L →+* D)
    (l : L →+* ℂ) (ρ : L →+* M) (s t : D →+* M)
    (hs : ∀ z, s (d z) = ρ z) (ht : ∀ z, t (d z) = ρ z)
    (hι : ∀ z, l (j z) = ι z)
    (hid : ∀ a, IsIdempotentElem a → s a = t a)
    (φ : A →+* D) (hφ : ∀ z, φ (algebraMap k A z) = d (j z))
    (hx : ∀ a, ∃ z, x a = l z ∧ s (φ a) = ρ z)
    (hy : ∀ a, ∃ z, y a = l z ∧ t (φ a) = ρ z) :
    Joined x y := by
  let := j.toAlgebra
  obtain rfl : ι = l.comp (algebraMap k L) := RingHom.ext fun z => (hι z).symm
  let ψ : Sol (d.comp (algebraMap k L)) A := ⟨φ, hφ⟩
  have key (x : Sol (l.comp (algebraMap k L)) A) (s : D →+* M)
      (hs : ∀ z, s (d z) = ρ z)
      (hx : ∀ a, ∃ z, x a = l z ∧ s (ψ a) = ρ z)
      (b : L ⊗[k] A) :
      ∃ z, x.extendTensor b = l z ∧ s (ψ.extendTensor b) = ρ z := by
    induction b with
    | add a b ha hb =>
      obtain ⟨u, hu, hu'⟩ := ha
      obtain ⟨v, hv, hv'⟩ := hb
      exact ⟨u+v, by simp [hu, hv, hu', hv']⟩
    | tmul z a =>
      obtain ⟨u, hu, hu'⟩ := hx a
      exact ⟨z*u, by simp [hu, hu', hs]⟩
  refine (joined_iff_tensor_idempotent l).mpr fun b hb => ?_
  obtain ⟨u, hu, hu'⟩ := key x s hs hx b
  obtain ⟨v, hv, hv'⟩ := key y t ht hy b
  rw [hu, hv, ρ.injective (hu'.symm.trans ((hid _ (hb.map _)).trans hv'))]

omit [CurveComponents] [Nontrivial M] in
private theorem tensor_match {B E : FinEt k A} {φ : A →+* D}
    {l : L →+* ℂ} {ρ : L →+* M} {s : D →+* M}
    (u : B.Fiber x) (v : E.Fiber x) (f : Sol φ B) (g : Sol φ E)
    (hf : ∀ b, ∃ z, u b = l z ∧ s (f b) = ρ z)
    (hg : ∀ b, ∃ z, v b = l z ∧ s (g b) = ρ z)
    (a : B ⊗[A] E) :
    ∃ z, u.tensorLift v a = l z ∧ s (f.tensorLift g a) = ρ z := by
  induction a with
  | add _ _ h₁ h₂ =>
    obtain ⟨z, h, h'⟩ := h₁
    obtain ⟨w, e, e'⟩ := h₂
    exact ⟨z+w, by simp [h, e, h', e']⟩
  | tmul b c =>
    obtain ⟨z, h, h'⟩ := hf b
    obtain ⟨w, e, e'⟩ := hg c
    exact ⟨z*w, by simp [h, e, h', e']⟩

/-- Two specializations of one family of points can be joined by a
profinite path, compatible with all finite étale lifts of the family.
Here the family lives over a ring D and the specializations to M are
required to agree on idempotents. They are compared to complex points
through a common algebraically closed subfield. -/
theorem ProPath.exists_of_specialization [SmoothCurve k A] [IsAlgClosed L]
    (j : k →+* L) (d : L →+* D)
    (l : L →+* ℂ) (ρ : L →+* M) (s t : D →+* M)
    (hs : ∀ z, s (d z) = ρ z) (ht : ∀ z, t (d z) = ρ z)
    (hι : ∀ z, l (j z) = ι z)
    (hid : ∀ a, IsIdempotentElem a → s a = t a)
    (φ : A →+* D) (hφ : ∀ z, φ (algebraMap k A z) = d (j z))
    (hx : ∀ a, ∃ z, x a = l z ∧ s (φ a) = ρ z)
    (hy : ∀ a, ∃ z, y a = l z ∧ t (φ a) = ρ z) :
    ∃ p : ProPath x y, ∀ (B : FinEt k A) (w : Sol φ B) (u : B.Fiber x) (v : B.Fiber y),
      (∀ b, ∃ z, u b = l z ∧ s (w b) = ρ z) →
      (∀ b, ∃ z, v b = l z ∧ t (w b) = ρ z) →
      B.tr p u = v := by
  have hxy := joined_of_specialization j d l ρ s t hs ht hι hid φ hφ hx hy
  obtain ⟨p, hp⟩ := exists_for_rel hxy
    (fun B u v => ∃ w : Sol φ B, (∀ b, ∃ z, u b = l z ∧ s (w b) = ρ z) ∧
      (∀ b, ∃ z, v b = l z ∧ t (w b) = ρ z))
    (by
      rintro B u v ⟨w, hu, hv⟩
      exact joined_of_specialization j d l ρ s t hs ht hι hid w.toRingHom
        (fun z => by rw [IsScalarTower.algebraMap_apply k A B]; exact (w.commutes _).trans (hφ _))
        hu hv)
    (by
      rintro B E u v u' v' ⟨f, hu, hv⟩ ⟨g, hu', hv'⟩
      exact ⟨f.tensorLift g, tensor_match u u' f g hu hu', tensor_match v v' f g hv hv'⟩)
  exact ⟨p, fun B w u v hu hv => hp B u v ⟨w, hu, hv⟩⟩

end

end Curves
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Paths.ArithmeticBridge
section

/-!
# Arithmetic monodromy via idempotents

A pair, consisting of a geometric profinite loop and a Galois element, acts on
the fibers at a rational point of all finite étale covers. We compare these pairs
to étale paths in the site's Galois formalism. The two actions have the same orbits
on single fibers, detected by idempotents. Thus by tensor and compactness they
realize exactly the same families of permutations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge

open Set Function Topology
open scoped TensorProduct

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

section Descent

variable [Algebra k ℂ]

private def twist (σ : Gal(ℂ/k)) : ℂ ⊗[k] A →ₐ[k] ℂ ⊗[k] A :=
  Algebra.TensorProduct.map σ.toAlgHom (.id k A)

private lemma twist_mul (σ τ : Gal(ℂ/k)) (z : ℂ ⊗[k] A) :
    twist σ (twist τ z) = twist (σ*τ) z := by
  induction z with
  | add x y h g => rw [map_add, map_add, map_add, h, g]
  | tmul => simp [twist]

private lemma twist_one (z : ℂ ⊗[k] A) : twist 1 z = z := by
  induction z with
  | add x y h g => rw [map_add, h, g]
  | tmul => simp [twist]

private lemma descend (z : ℂ ⊗[k] A) (h : ∀ σ, twist σ z = z) :
    ∃ a : A, (1:ℂ) ⊗ₜ[k] a = z := by
  have := (algebraMap k ℂ).charZero
  let b := Module.Free.chooseBasis k A
  let d := b.baseChange ℂ
  have hb (i) (σ : Gal(ℂ/k)) (w : ℂ ⊗[k] A) :
      σ (d.repr w i) = d.repr (twist σ w) i := by
    induction w with
    | add _ _ e g => simp only [map_add, Finsupp.add_apply, e, g]
    | tmul => simp [d, twist]; rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, Algebra.smul_def]
  change z ∈ (Algebra.TensorProduct.includeRight : A →ₐ[k] ℂ ⊗[k] A).range
  rw [← d.linearCombination_repr z]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply sum_mem
  intro i _
  obtain ⟨r, e⟩ := IntermediateField.mem_bot.mp ((Fields.fixed_iff k (d.repr z i)).mp
    (fun σ => by rw [hb, h]))
  rw [← e, algebraMap_smul]
  rw [show d i = (1:ℂ) ⊗ₜ[k] b i by simp [d]]
  refine ⟨r • b i, ?_⟩
  simp

private def satIdeal (e : ℂ ⊗[k] A) : Ideal (ℂ ⊗[k] A) :=
  Ideal.span (range fun σ => twist σ e)

private lemma saturated [Algebra.FiniteType k A] (e : ℂ ⊗[k] A) (he : IsIdempotentElem e) :
    ∃ a : A, IsIdempotentElem a ∧ 1 ⊗ₜ a ∈ satIdeal e ∧ (1 ⊗ₜ a) * e = e := by
  have mem (σ) : twist σ e ∈ satIdeal e := Ideal.subset_span ⟨_, rfl⟩
  have h : satIdeal e ≤ satIdeal e * satIdeal e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨σ, rfl⟩
    change twist σ e ∈ satIdeal e * satIdeal e
    exact (he.map (twist σ)).eq ▸ Ideal.mul_mem_mul (mem σ) (mem σ)
  have := Algebra.FiniteType.isNoetherianRing ℂ (ℂ ⊗[k] A)
  obtain ⟨r, hr, g⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul _ _
    (IsNoetherian.noetherian _) h
  simp only [smul_eq_mul] at g
  have t (σ) : twist σ r ∈ satIdeal e := by
    have : satIdeal e ≤ Ideal.comap (twist σ) (satIdeal e) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨τ, rfl⟩
      change twist σ (twist τ e) ∈ satIdeal e
      rw [twist_mul]
      exact mem _
    exact this hr
  obtain ⟨a, rfl⟩ := descend r (fun σ => by
    have := congrArg (twist σ) (g _ (t σ⁻¹))
    rwa [map_mul, twist_mul, mul_inv_cancel, twist_one, mul_comm, g _ (t σ)] at this)
  refine ⟨a, ?_, hr, g _ (by simpa only [twist_one] using mem 1)⟩
  apply Algebra.TensorProduct.includeRight_injective (algebraMap k ℂ).injective
  rw [map_mul]
  exact g _ hr

end Descent

variable {ι : k →+* ℂ}

/-- A component comparison including arithmetic conjugation. -/
lemma conjugate_joined [SmoothCurve k A] [CurveComponents]
    (x y : Sol ι A)
    (h : ∀ a, IsIdempotentElem a → x a = y a) :
    ∃ (σ : Gal(ℂ/ℚ)) (z : Sol ι A), Sol.Conj σ x z ∧ Joined z y := by
  let := ι.toAlgebra
  let f : Sol (RingHom.id ℂ) (ℂ ⊗[k] A) ≃ₜ Sol ι A := Sol.tensorHomeomorph
  have tm (w) (c : ℂ) (a : A) : f.symm w (c ⊗ₜ a) = c * w a :=
    w.extendTensor_tmul (σ:=RingHom.id ℂ) c a
  obtain ⟨e, he, cut⟩ := CurveComponents.cut (f.symm y)
  obtain ⟨a, ha, ma, g⟩ := saturated e he
  have h₁ : f.symm y e ≠ 0 := (cut _).mpr (.refl _)
  have h₂ : f.symm x (1 ⊗ₜ a) ≠ 0 := by
    rw [tm, h a ha, ← tm]
    exact left_ne_zero_of_mul (by rw [← map_mul, g]; exact h₁)
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(ℂ/k), f.symm x (twist τ e) ≠ 0 := by
    by_contra! k
    have : satIdeal e ≤ RingHom.ker (f.symm x).toRingHom :=
      Ideal.span_le.mpr (by rintro _ ⟨τ, rfl⟩; exact k τ)
    exact h₂ (this ma)
  have := ι.charZero
  let σ : Gal(ℂ/ℚ) := τ.symm.restrictScalars ℚ
  let z := Sol.conj σ (fun a => τ.symm.commutes a : ∀ a, σ (ι a) = ι a) x
  have tw (b) : f.symm x (twist τ b) = τ (f.symm z b) := by
    induction b with
    | add _ _ h g => simp only [map_add, h, g]
    | tmul c d =>
      have : τ (z d) = x d := τ.apply_symm_apply _
      simp [twist, tm, this]
  rw [tw, map_ne_zero_iff _ τ.injective] at hτ
  refine ⟨σ, z, fun _ => rfl, ?_⟩
  have j : Joined (f (f.symm z)) (f (f.symm y)) :=
    ⟨((cut _).mp hτ).symm.somePath.map f.continuous⟩
  simpa using j

variable (x : Sol ι A)

/-- Natural families of permutations on all finite étale fibers parametrized
by a space `G`. -/
structure Actions (G : Type*) [TopologicalSpace G] where
  act (B : FinEt k A) : G → Equiv.Perm (B.Fiber x)
  lc (B) (u) : IsLocallyConstant (fun g => act B g u)
  natural {B D} (f : D.carrier →ₐ[A] B.carrier) (g : G) (u : B.Fiber x) :
    act D g (u.comp f) = (act B g u).comp f

namespace Actions

variable {x} {G H : Type*} [TopologicalSpace G] [TopologicalSpace H]
    (r : Actions x G)

set_option maxHeartbeats 1600000 in
lemma preserves_idempotent (B : FinEt k A) (g : G) (u : B.Fiber x)
    (a : B) (ha : IsIdempotentElem a) :
    u a = r.act B g u a := by
  have nz (a : B) (ha : IsIdempotentElem a) (h : u a ≠ 0) :
      r.act B g u a ≠ 0 := by
    have hu : IsUnit (u.toRingHom a) := isUnit_iff_ne_zero.mpr h
    let D : FinEt k A :=
      { carrier := Localization.Away a
        etale := Algebra.Etale.comp A B _
        finite := .of_surjective (IsScalarTower.toAlgHom A B _).toLinearMap
          (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem a ha) }
    let i : B →ₐ[A] D := IsScalarTower.toAlgHom ..
    let v : D.Fiber x := ⟨IsLocalization.Away.lift a hu,
      fun b => by rw [← i.commutes]; exact (IsLocalization.Away.lift_eq ..).trans (u.commutes b)⟩
    rw [show u = v.comp i from by
      apply Sol.ext; intro b
      rw [Sol.comp_apply]
      exact (IsLocalization.Away.lift_eq (S := Localization.Away a) a hu b).symm,
      r.natural]
    exact ((IsLocalization.Away.algebraMap_isUnit a).map (r.act D g v)).ne_zero
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map u) with h|h
  · have n := nz _ ha.one_sub (by simp [h])
    rw [map_sub, map_one, sub_ne_zero] at n
    exact h.trans ((IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map _)).resolve_right (Ne.symm n)).symm
  · exact h.trans ((IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map _)).resolve_left
      (nz a ha (by simp [h]))).symm

def Complete : Prop :=
  ∀ (B : FinEt k A) (u v : B.Fiber x),
    (∀ a, IsIdempotentElem a → u a = v a) → ∃ g : G, r.act B g u = v

lemma exists_match [CompactSpace G] (c : r.Complete)
    (s : Actions x H) (h : H) : ∃ g : G, ∀ B, r.act B g = s.act B h := by
  let I := (B : FinEt k A) × B.Fiber x
  have : Nonempty I := ⟨FinEt.trivial k A, x.toRingHom, fun _ => rfl⟩
  let t (i : I) := {g | r.act i.1 g i.2 = s.act i.1 h i.2}
  have cn i : (t i).Nonempty := c _ _ _ (s.preserves_idempotent _ h _)
  have cl i : IsClosed (t i) := ((r.lc _ _).isClopen_fiber _).isClosed
  have d : Directed (· ⊇ ·) t := by
    have sub {B D : FinEt k A} (f : D →ₐ[A] B) (u : B.Fiber x) (v : D.Fiber x)
        (e : u.comp f = v) : t ⟨B, u⟩ ⊆ t ⟨D, v⟩ := by
      intro g (m : r.act B g u = s.act B h u)
      change r.act D g v = s.act D h v
      rw [← e, r.natural, s.natural, m]
    rintro ⟨B, u⟩ ⟨D, v⟩
    exact ⟨⟨B.tensor D, u.tensorLift v⟩,
      sub _ _ _ (Sol.tensorLift_comp_left u v),
      sub _ _ _ (Sol.tensorLift_comp_right u v)⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t d cn (fun i => (cl i).isCompact) cl
  exact ⟨g, fun B => Equiv.ext fun u => mem_iInter.mp hg ⟨B, u⟩⟩

end Actions

section Et

abbrev point := OverPoint.ofRing x.toRingHom
abbrev Γ := EtPath (point x) (point x)
def cmp (B : FinEt k A) : Sol (point x).rv B ≃ B.Fiber x :=
  EtSite.solCast (OverPoint.rv_ofRing _)

variable [ConnectedSpace (PrimeSpectrum A)]

open Site.FPath

def perm (B : FinEt k A) : Γ x →* Equiv.Perm (B.Fiber x) :=
  MonoidHom.mk' (fun g => (cmp x B).symm.trans (g.trSol.trans (cmp x B))) (by
    intro g h
    change (cmp x B).symm.trans ((h.trans g).trSol.trans _) = _
    rw [trSol_trans]
    ext; rfl)

lemma lc_perm (B : FinEt k A) : IsLocallyConstant (perm x B) :=
  locallyConstant_trSol.comp
    (fun e => (cmp x B).symm.trans (e.trans (cmp x B)))

def et : Actions x (Γ x) where
  act B := perm x B
  lc B u := (lc_perm x B).comp (fun e => e u)
  natural {B D} f g u := congrArg (cmp x D) (trSol_comp g ((cmp x B).symm u) f)

lemma et_complete : (et x).Complete := by
  intro B u v h
  let P w := ∃ g, perm x B g u = w
  have inv (g) (w) : P w → P (perm x B g w) := by
    rintro ⟨k, rfl⟩
    exact ⟨g*k, by rw [map_mul]; rfl⟩
  have iff (g) (w) : P (perm x B g w) ↔ P w :=
    ⟨fun a => by simpa using inv g⁻¹ _ a, inv g w⟩
  obtain ⟨a, ha, d⟩ := EtSite.invariant_idem (x:=point x) (fun s => P (cmp x B s))
    (fun g s => iff g (cmp x B s))
  have k (w) : P w ↔ w a = 1 := by
    have e := d _ (.refl _) ((cmp x B).symm w)
    rw [trSol_refl, Equiv.refl_apply, Equiv.apply_symm_apply] at e
    change w a = _ at e
    rw [e]
    simp
  change P v
  rw [k, ← h a ha, ← k]
  exact ⟨1, by simp⟩

lemma full (B D : FinEt k A) (f : B.Fiber x → D.Fiber x)
    (hf : ∀ g u, perm x D g (f u) = f (perm x B g u)) :
    ∃ φ : D →ₐ[A] B, ∀ u : B.Fiber x, u.comp φ = f u := by
  obtain ⟨φ, h⟩ := EtSite.full (x:=point x)
    (fun s => (cmp x D).symm (f (cmp x B s)))
    (fun g s => congrArg (cmp x D).symm (hf g (cmp x B s)))
  exact ⟨φ, fun u => congrArg (cmp x D) (h ((cmp x B).symm u))⟩

lemma realize {I : Type} [Finite I] (r : Γ x →* Equiv.Perm I) (hc : IsLocallyConstant r) :
    ∃ (B : FinEt k A) (e : B.Fiber x ≃ I), ∀ g u, e (perm x B g u) = r g (e u) := by
  obtain ⟨E, _, _, _, _, e, h⟩ := EtSite.realize (x:=point x) r hc
  let : Algebra k E := Algebra.compHom E (algebraMap k A)
  let : IsScalarTower k A E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := FinEt.of k A E
  refine ⟨B, (e.trans (cmp x B)).symm, fun g u => ?_⟩
  change e.symm (g.trSol _) = r g (e.symm ((cmp x B).symm u))
  erw [Equiv.symm_apply_eq, ← h, Equiv.apply_symm_apply]

end Et

section Pairs

/-- Arithmetic/Betti pair, acting via σ first then p. -/
structure Pair where
  σ : Gal(ℂ/ℚ)
  fix : Sol.Conj σ x x
  p : ProPath x x

namespace Pair

variable {x}

def key (g : Pair x) : GQ × ProPath x x := (galRes g.σ, g.p)

instance : TopologicalSpace (Pair x) := .induced key inferInstance

lemma inducing : IsInducing (key (x:=x)) := ⟨rfl⟩

lemma continuous_p : Continuous (p (x:=x)) := inducing.continuous.snd
lemma continuous_σ : Continuous (galRes ∘ σ (x:=x)) := inducing.continuous.fst

lemma compact (hx : x.Algebraic) : CompactSpace (Pair x) := by
  let q (a : A) : qbar := ⟨x a, hx a⟩
  have e : range (key (x:=x)) = ⋂ a, {z | z.1 (q a) = q a} := by
    ext ⟨s, p⟩
    obtain ⟨σ, rfl⟩ := galRes_surjective s
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨g, m⟩ a
      rw [← show galRes g.σ = galRes σ from congrArg Prod.fst m]
      exact Subtype.ext ((coe_galRes ..).trans (g.fix a))
    · intro h
      exact ⟨⟨σ, fun a => (coe_galRes σ (q a)).symm.trans (congrArg Subtype.val (h a)), p⟩, rfl⟩
  constructor
  rw [inducing.isCompact_iff, image_univ, e]
  refine (isClosed_iInter fun a => ?_).isCompact
  have lc : IsLocallyConstant (fun s : GQ => s (q a)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr
      (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic _))
  exact ((lc.isClopen_fiber _).isClosed.preimage continuous_fst)

def move (g : Pair x) (B : FinEt k A) : Equiv.Perm (B.Fiber x) :=
  (Sol.conj g.σ g.fix).trans (B.tr g.p)

def family (hx : x.Algebraic) : Actions x (Pair x) where
  act B g := g.move B
  lc B u := by
    have c := (B.algebraic hx u).continuous_conj σ continuous_σ (fun g => g.fix)
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have j : ∀ᶠ g' in 𝓝 g, Sol.conj g'.σ g'.fix u = Sol.conj g.σ g.fix u :=
      c.tendsto g ((isOpen_discrete {Sol.conj g.σ g.fix u}).mem_nhds rfl)
    filter_upwards [j,
      (continuous_p.tendsto g).eventually ((IsLocallyConstant.iff_eventually_eq _).mp
        (B.lc _ _ (Sol.conj g.σ g.fix u)) g.p)]
      with g' h h'
    change B.tr g'.p (Sol.conj g'.σ g'.fix u) = _
    rw [h]
    exact h'
  natural f g u := FinEt.tr_comp f g.p (Sol.conj g.σ g.fix u)

lemma complete [SmoothCurve k A] [CurveComponents]
    (a : Sol (RingHom.id k) A) (hx : (a.extend ι).Algebraic) : (family hx).Complete := by
  intro B u v h
  obtain ⟨σ, z, c, j⟩ := conjugate_joined (B.point u) (B.point v) h
  have ha := a.conj_extend c.base
  rw [show z = B.point (Sol.conj σ ha u) from Sol.ext (fun b => (c b).symm)] at j
  obtain ⟨p, hp⟩ := (B.exists_tr_iff _ _).mpr j
  exact ⟨⟨σ, ha, p⟩, hp⟩

/-- Two pairs inducing the same family have the same Galois restriction:
we can test on constant covers. -/
lemma sigma_eq (g h : Pair x) (e : ∀ B, g.move B = h.move B) : galRes g.σ = galRes h.σ := by
  have := ι.charZero
  let := ι.toAlgebra
  refine AlgEquiv.ext (fun z => Subtype.ext ?_)
  rw [coe_galRes, coe_galRes]
  have hz : IsIntegral k (z:ℂ) :=
    ((mem_algebraicClosure_iff.mp z.property).isIntegral.tower_top)
  let L := IntermediateField.adjoin k ({(z:ℂ)} : Set ℂ)
  have : Module.Finite k L := IntermediateField.adjoin.finiteDimensional hz
  have : Algebra.Etale k L :=
    .mk ((Algebra.FormallyEtale.iff_isSeparable ..).mpr inferInstance)
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  let B : FinEt k A := { carrier := A ⊗[k] L }
  let w : Sol ι (A ⊗[k] L) := x.tensorLift (Sol.equivAlgHom.symm L.val)
  let u : B.Fiber x := ⟨w.toRingHom, fun b => by
    change w (b ⊗ₜ 1) = x b
    simp [w]⟩
  let z' : L := ⟨_, IntermediateField.subset_adjoin k _ rfl⟩
  let r : L →ₐ[k] B := Algebra.TensorProduct.includeRight
  let f : Sol ι B → Sol ι L := fun s => s.comp r
  have fc : Continuous f := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
  have : Finite (Sol ι L) := Finite.of_equiv (L →ₐ[k] ℂ) Sol.equivAlgHom.symm
  have mv (d : Pair x) : d.move B u (r z') = d.σ z := by
    have j : Joined (B.point (Sol.conj d.σ d.fix u)) (B.point (d.move B u)) :=
      (B.exists_tr_iff ..).mp ⟨d.p, rfl⟩
    have eq := (isPreconnected_range (j.somePath.map fc).continuous).subsingleton
      ⟨0, (j.somePath.map fc).source⟩ ⟨1, (j.somePath.map fc).target⟩
    have : w (r z') = z := by
      change w (1 ⊗ₜ z') = _
      rw [show w = _ from rfl, Sol.tensorLift_tmul, map_one, one_mul]
      rfl
    exact (DFunLike.congr_fun eq.symm z').trans (congrArg d.σ this)
  rw [← mv, ← mv, e]

variable [ProGalois] [SmoothCurve k A]

lemma p_eq (hx : x.Algebraic) (g h : Pair x) (e : ∀ B, g.move B = h.move B) : g.p = h.p := by
  apply ProPath.finite_ext
  intro B v
  obtain ⟨u, rfl⟩ := (Sol.conj g.σ g.fix).surjective v
  change g.move B u = _
  rw [e, (show Sol.conj g.σ g.fix u = Sol.conj h.σ h.fix u from
    (Sol.Conj.of_galRes_eq (B.algebraic hx _) (.conj h.σ h.fix u) (sigma_eq g h e)).conj_eq)]
  rfl

def mul (g h : Pair x) : Pair x :=
  ⟨g.σ*h.σ, h.fix.trans g.fix, (ProPath.gal g.σ g.fix g.fix h.p).trans g.p⟩

lemma move_mul (g h : Pair x) (B) : (g.mul h).move B = g.move B * h.move B := by
  ext1 u
  change B.tr ((ProPath.gal g.σ g.fix g.fix h.p).trans g.p)
      (Sol.conj g.σ g.fix (Sol.conj h.σ h.fix u)) =
    B.tr g.p (Sol.conj g.σ g.fix (B.tr h.p _))
  rw [B.tr_trans, (ProPath.galRel ..).tr_conj]

end Pair

variable [ConnectedSpace (PrimeSpectrum A)] {x}

def Match (g : Pair x) (γ : Γ x) : Prop := ∀ B, g.move B = perm x B γ

lemma Pair.exists_match (hx : x.Algebraic) (g : Pair x) : ∃ γ, Match g γ := by
  obtain ⟨γ, e⟩ := (et x).exists_match (et_complete x) (Pair.family hx) g
  exact ⟨γ, fun B => (e B).symm⟩

variable [SmoothCurve k A] [CurveComponents] [NumberField k]
  (a : Sol (RingHom.id k) A)

lemma exists_match (γ : Γ (a.extend ι)) : ∃ g, Match g γ := by
  have hx := a.algebraic_extend ι
  have := Pair.compact hx
  exact (Pair.family hx).exists_match (Pair.complete a hx) (et _) γ

variable [ProGalois]

/-- Descend a pair representation to an étale representation. -/
lemma descend_pair {H : Type} [Group H]
    (f : Pair (a.extend ι) → H) (c : IsLocallyConstant f)
    (mul : ∀ g h, f (g.mul h) = f g * f h)
    (ext : ∀ g h, galRes g.σ = galRes h.σ → g.p = h.p → f g = f h) :
    ∃ r : Γ (a.extend ι) →* H, IsLocallyConstant r ∧ ∀ g γ, Match g γ → f g = r γ := by
  have hx := a.algebraic_extend ι
  have := Pair.compact hx
  choose p hp using exists_match (ι:=ι) a
  have eq g γ (m : Match g γ) : f g = f (p γ) :=
    have e B := (m B).trans (hp γ B).symm
    ext _ _ (Pair.sigma_eq _ _ e) (Pair.p_eq hx _ _ e)
  refine ⟨MonoidHom.mk' (f ∘ p) ?_, ?_, eq⟩
  · intro γ δ
    simp only [comp_apply]
    rw [← mul, eq ((p γ).mul (p δ)) (γ*δ) (by intro B; rw [Pair.move_mul, hp γ B, hp δ B, map_mul])]
  · change IsLocallyConstant (f ∘ p)
    have cl : IsClosed {z : Pair (a.extend ι) × Γ (a.extend ι) | Match z.1 z.2} := by
      simp only [Match, Equiv.ext_iff, ofPred_forall]
      refine isClosed_iInter fun B => isClosed_iInter fun u => isClosed_eq ?_ ?_
      · exact ((Pair.family hx).lc B u).continuous.comp continuous_fst
      · exact ((lc_perm _ B).comp (fun e => e u)).continuous.comp continuous_snd
    intro s
    rw [← isClosed_compl_iff, ← preimage_compl]
    have e : (f ∘ p) ⁻¹' sᶜ = Prod.snd '' ({z | Match z.1 z.2} ∩ Prod.fst ⁻¹' (f ⁻¹' sᶜ)) :=
      Subset.antisymm (fun γ h => ⟨(p γ, γ), ⟨hp γ, h⟩, rfl⟩) (by
        rintro _ ⟨⟨g, γ⟩, ⟨m, n⟩, rfl⟩
        change f (p γ) ∈ sᶜ
        rw [← eq g γ m]
        exact n)
    rw [e]
    have k : IsClosed (f ⁻¹' sᶜ) := (c s).isClosed_compl
    exact ((cl.inter (k.preimage continuous_fst)).isCompact.image continuous_snd).isClosed

end Pairs

/-- The geometric version only requires component comparison. -/
lemma perm_as_tr [CurveComponents] [IsAlgClosed k] [SmoothCurve k A]
    [ConnectedSpace (PrimeSpectrum A)] (γ : Γ x) :
    ∃ p : ProPath x x, ∀ B, perm x B γ = B.tr p := by
  obtain ⟨p, h⟩ := ProPath.exists_tr_of_natural (x:=x) (y:=x)
    (fun B => perm x B γ) (fun _ _ f u => (et x).natural f γ u)
  exact ⟨p, fun B => Equiv.ext (fun u => (h B u).symm)⟩

end OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge

end
end
end
