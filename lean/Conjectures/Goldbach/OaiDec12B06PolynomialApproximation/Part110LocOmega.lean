import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part002SFT
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part044SpanMap
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part036Graded
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part047FormsSh
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part055StrictBasis
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part094LogSch
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part107StrictSmooth

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Log.OmegaBC
section

/-!
# Base change of Ω

We formulate base change for theories of differentials via `IsBC`, and
give a general comparison with ordinary differentials:
if ordinary differentials base-change, the prelog map is strict, and no
new constraints of vanishing-on-log-constants arise, then log differentials
base-change. The last condition is empty in most cases; for differentials
relative to some base, it follows from strictness of the map on bases.

This yields in particular invariance under logification.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

open Prelog Function

universe u v w z

variable {A : Type u} {B : Type w} {C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable {P : Prelog.{u, v} A} {Q : Prelog.{w, z} B} {R : Prelog C} {f : A →+* B} {g : B →+* C}

structure OmegaBC (D : Diff P) (E : Diff Q) (φ : P.Hom Q f) : Prop where
  allows : D.Allows E φ
  bc : IsBC f allows.omegaMap

variable {D : Diff P} {E : Diff Q} {F : Diff R} {φ : P.Hom Q f} {ψ : Q.Hom R g}

namespace OmegaBC

lemma id (D : Diff P) : D.OmegaBC D (.id _) :=
  ⟨.id D, by rw [Allows.omegaMap_id]; exact .id⟩

lemma comp (k : E.OmegaBC F ψ) (h : D.OmegaBC E φ) :
    D.OmegaBC F (ψ.comp φ) where
  allows := k.allows.comp h.allows
  bc := (k.bc.comp h.bc).congr rfl (fun x => (k.allows.omegaMap_comp h.allows x).symm)

lemma of_comp (k : D.OmegaBC F (ψ.comp φ)) (h : D.OmegaBC E φ) (a : E.Allows F ψ) :
    E.OmegaBC F ψ where
  allows := a
  bc := h.bc.of_comp a.omegaMap (k.bc.congr rfl (a.omegaMap_comp h.allows))

lemma ofEq (h : D.OmegaBC E φ) {f' : A →+* B} {φ' : P.Hom Q f'}
    (e : f = f') (e' : φ.map = φ'.map) : D.OmegaBC E φ' := by
  cases e; cases Prelog.Hom.ext e'; exact h

lemma of_id {D' : Diff P} (h : D.Allows D' (.id _)) (k : D'.Allows D (.id _)) :
    D.OmegaBC D' (.id _) := by
  refine ⟨h, (IsBC.iff_bijective_id _).mpr ?_⟩
  have a : LeftInverse k.omegaMap h.omegaMap := by
    intro x
    rw [← k.omegaMap_comp h]
    change (Allows.id D).omegaMap x = x
    rw [Allows.omegaMap_id]; rfl
  have b : LeftInverse h.omegaMap k.omegaMap := by
    intro x
    rw [← h.omegaMap_comp k]
    change (Allows.id D').omegaMap x = x
    rw [Allows.omegaMap_id]; rfl
  exact ⟨a.injective, b.surjective⟩

lemma ext (h : D.OmegaBC E φ) {N : Type*} [AddCommGroup N] [Module C N]
    {u v : E.Omega →ₛₗ[g] N}
    (dx : ∀ x, u (E.dx (f x)) = v (E.dx (f x)))
    (dlog : ∀ x, u (E.dlog (φ.map x)) = v (E.dlog (φ.map x))) : u = v := by
  let : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  have e : u.comp h.allows.omegaMap = v.comp h.allows.omegaMap :=
    omega_ext (by simp only [LinearMap.comp_apply, Allows.omegaMap_dx]; exact dx)
      (by simp only [LinearMap.comp_apply, Allows.omegaMap_dlog]; exact dlog)
  exact h.bc.ext (DFunLike.congr_fun e)

lemma extend (h : D.OmegaBC E φ) {N : Type*} [AddCommGroup N] [Module B N]
    {δ : A → N} {τ : P.M → N} (d : D.IsDeriv f δ τ) :
    ∃ δ' τ', E.IsDeriv (RingHom.id B) δ' τ' ∧ (∀ x, δ' (f x) = δ x) ∧
      (∀ x, τ' (φ.map x) = τ x) := by
  obtain ⟨l, hl⟩ := h.bc.exists_lift d.lift
  refine ⟨_, _, E.isDeriv.map l, fun x => ?_, fun x => ?_⟩
  · rw [← h.allows.omegaMap_dx, hl, d.lift_dx]
  · rw [← h.allows.omegaMap_dlog, hl, d.lift_dlog]

lemma criterion (a : D.Allows E φ)
    (extend : ∀ (N : Type (max u v w z)) [AddCommGroup N] [Module B N]
      (δ : A → N) (τ : P.M → N), D.IsDeriv f δ τ →
      ∃ δ' τ', E.IsDeriv (RingHom.id B) δ' τ' ∧ (∀ x, δ' (f x) = δ x) ∧
        (∀ x, τ' (φ.map x) = τ x))
    (ext : ∀ (N : Type (max u v w z)) [AddCommGroup N] [Module B N]
      (u v : E.Omega →ₗ[B] N),
      (∀ x, u (E.dx (f x)) = v (E.dx (f x))) →
      (∀ x, u (E.dlog (φ.map x)) = v (E.dlog (φ.map x))) → u = v) :
    D.OmegaBC E φ := by
  refine ⟨a, IsBC.of_lift_unique _ ?_⟩
  intro N _ _ u
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup B
  obtain ⟨δ, τ, d, e, t⟩ := extend N _ _ (D.isDeriv.map u)
  have he : d.lift.comp a.omegaMap = u :=
    omega_ext (by simp [e]) (by simp [t])
  have he' : ∀ x, d.lift (a.omegaMap x) = u x := DFunLike.congr_fun he
  refine ⟨_, he', fun v hv => ext N _ _ ?_ ?_⟩
  · intro x
    rw [← a.omegaMap_dx, hv, he']
  · intro x
    rw [← a.omegaMap_dlog, hv, he']

/-- If base change for ordinary differentials, strictness, and
no new log constants constraint, then base change. -/
lemma of_strict
    (b : D.ordinary.OmegaBC E.ordinary (trivHom _ f))
    (s : φ.IsStrict)
    (a : D.Allows E φ)
    (log : ∀ (N : Type (max u v w z)) [AddCommGroup N] [Module B N]
      (δ : B → N) (τ : Q.M → N),
      E.IsOrd (RingHom.id B) δ → LogPart Q (RingHom.id B) δ τ →
      (∀ x, D.logConst x → τ (φ.map x) = 0) → ∀ y, E.logConst y → τ y = 0) :
    D.OmegaBC E φ := by
  apply criterion a
  · intro N _ _ δ τ d
    obtain ⟨δ', _, d', e, _⟩ := b.extend d.isOrd.ordinary
    have h := ordinary_isOrd.mp d'.isOrd
    have l : LogPart P f (fun x => δ' (f x)) τ := by rw [funext e]; exact d.logPart
    obtain ⟨τ', l', e'⟩ := h.exists_logPart s l
    refine ⟨_, _, h.combine l' (log _ _ _ h l' ?_), e, e'⟩
    exact fun x hx => (e' x).trans (d.logConst hx)
  · intro N _ _ u v dx dl
    refine omega_ext_strict s ?_ dl
    have e : u.comp E.ordinary_allows.omegaMap = v.comp E.ordinary_allows.omegaMap :=
      b.ext (by simp [dx]) (by simp)
    intro x
    simpa using DFunLike.congr_fun e (E.ordinary.dx x)

lemma of_strict_image
    (b : D.ordinary.OmegaBC E.ordinary (trivHom _ f))
    (s : φ.IsStrict)
    (a : D.Allows E φ)
    (image : ∀ y, E.logConst y → ∃ x, D.logConst x ∧ φ.map x = y) :
    D.OmegaBC E φ := by
  refine of_strict b s a ?_
  intro _ _ _ _ _ _ _ h y hy
  obtain ⟨x, hx, rfl⟩ := image y hy
  exact h x hx

/-- In particular, changing the log structure by a strict map
over the identity and keeping the presentation gives the same forms. -/
lemma of_strict_id {Q : Prelog A} {E : Diff Q} {φ : P.Hom Q (RingHom.id A)}
    (s : φ.IsStrict) (a : D.Allows E φ) (ord : D.ordinary = E.ordinary)
    (image : ∀ y, E.logConst y → ∃ x, D.logConst x ∧ φ.map x = y) :
    D.OmegaBC E φ := by
  refine of_strict_image ?_ s a image
  rw [ord, show trivHom _ (RingHom.id A) = Prelog.Hom.id (triv A) from Subsingleton.elim ..]
  exact .id _

end OmegaBC

section Relative

variable {A₀ B₀ : Type*} [CommRing A₀] [CommRing B₀]
variable {i : A₀ →+* A} {j : B₀ →+* B} {g₀ : A₀ →+* B₀}
variable {P₀ : Prelog A₀} {Q₀ : Prelog B₀}

lemma allows_rel_square {a : P₀.Hom P i} {b : Q₀.Hom Q j}
    (φ₀ : P₀.Hom Q₀ g₀) (e : ∀ x, f (i x) = j (g₀ x))
    (h : ∀ x, φ.map (a.map x) = b.map (φ₀.map x)) :
    (rel a).Allows (rel b) φ :=
  allows_rel (by simp [e]) (by simp [h])

lemma OmegaBC.rel
    (hb : (Diff.over (triv A) i).OmegaBC (Diff.over (triv B) j) (trivHom _ f))
    {a : P₀.Hom P i} {b : Q₀.Hom Q j}
    (φ₀ : P₀.Hom Q₀ g₀) (e : ∀ x, f (i x) = j (g₀ x))
    (h : ∀ x, φ.map (a.map x) = b.map (φ₀.map x))
    (s : φ.IsStrict) (s₀ : φ₀.IsStrict) :
    (rel a).OmegaBC (rel b) φ := by
  refine of_strict hb s (allows_rel_square φ₀ e h) ?_
  intro N _ _ δ τ d l hs
  rintro _ ⟨y, rfl⟩
  have k (x) : τ (b.map (φ₀.map x)) = 0 := by
    rw [← h]; exact hs _ ⟨_, rfl⟩
  exact (l.comp b).zero_of_strict s₀ (fun x => d.const ⟨_, rfl⟩) k y

/-- Trivial logs both sides recover ordinary differentials. -/
lemma OmegaBC.of_trivial_rel (a : P₀.Hom P i)
    (hp : ∀ x, IsUnit (P.α x)) (hp₀ : ∀ x, IsUnit (P₀.α x)) :
    (Diff.over (triv A) i).OmegaBC (Diff.rel a) (trivHom P (RingHom.id A)) := by
  refine of_strict ?_ (.of_trivial _ (by intro; exact isUnit_one) hp) ?_ ?_
  · change (Diff.over (triv A) i).OmegaBC (Diff.over (triv A) i) _
    exact (id _).ofEq rfl rfl
  · exact allows_over (fun x => rel_dx a x)
  · intro N _ _ δ τ d l _
    rintro _ ⟨y, rfl⟩
    have s : (trivHom P₀ (RingHom.id A₀)).IsStrict :=
      .of_trivial _ (by intro; exact isUnit_one) hp₀
    refine (l.comp a).zero_of_strict s (fun x => d.const ⟨_, rfl⟩) ?_ y
    intro x; exact (l.comp a).one

end Relative

/-- Retarget a presentation to another log structure. -/
def relog (D : Diff P) {Q : Prelog A} (φ : P.Hom Q (RingHom.id A)) : Diff Q where
  const := D.const
  logConst y := ∃ x, D.logConst x ∧ φ.map x = y
  chain := D.chain
  dd := D.dd

lemma allows_relog (D : Diff P) {Q : Prelog A} (φ : P.Hom Q (RingHom.id A)) :
    D.Allows (D.relog φ) φ :=
  .of_raw (fun _ h => h) (fun x h => ⟨x, h, rfl⟩) (fun _ _ _ _ h => h)

lemma bijective_relog (D : Diff P) {Q : Prelog A} {φ : P.Hom Q (RingHom.id A)} (s : φ.IsStrict) :
    Bijective (D.allows_relog φ).omegaMap :=
  (OmegaBC.of_strict_id s (D.allows_relog _) rfl (fun _ h => h)).bc.bijective bijective_id

lemma bijective_assoc (D : Diff P) : Bijective (D.allows_relog P.toAssoc).omegaMap :=
  D.bijective_relog P.toAssoc_strict

end OAI.NumberTheory.Transcendence.Diff

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Log.FormsBC
section

/-! # Base change for the exterior algebra of forms

The hypothesis `OmegaBC` (base change of one-forms) implies base change
for all forms and for their individual pieces, over arbitrary rings.
This follows from the general case of the exterior algebra, for which we
construct an inverse to the base change map by a generator assignment.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace IsBC

variable {R S M M' N N' : Type*}
  [CommSemiring R] [CommSemiring S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
  [AddCommMonoid N] [Module S N] [AddCommMonoid N'] [Module S N']

lemma retract {σ : R →+* S} {f : M → N} (hf : IsBC σ f) (g : M' →ₛₗ[σ] N')
    (i : M' →ₗ[R] M) (p : M →ₗ[R] M') (j : N' →ₗ[S] N) (q : N →ₗ[S] N')
    (l : Function.LeftInverse p i) (r : Function.LeftInverse q j)
    (up : ∀ x, f (i x) = j (g x)) (dn : ∀ x, q (f x) = g (p x)) :
    IsBC σ g := by
  apply of_lift_unique
  intro P _ _ v
  obtain ⟨w, hw⟩ := hf.exists_lift (v.comp p)
  refine ⟨w.comp j, fun x => ?_, fun k hk => ?_⟩
  · rw [LinearMap.comp_apply, ← up, hw, LinearMap.comp_apply, l]
  · have : k.comp q = w := hf.ext (fun x => by
      rw [LinearMap.comp_apply, dn, hk (p x), hw, LinearMap.comp_apply])
    refine LinearMap.ext fun x => ?_
    rw [← this, LinearMap.comp_apply, LinearMap.comp_apply, r]

lemma also_of_span {σ : R →+* S} {f : M → N} (hf : IsBC σ f)
    (g : M →ₛₗ[σ] N') (k : N' →ₗ[S] N) (e : ∀ x, k (g x) = f x)
    (spanning : Submodule.span S (Set.range g) = ⊤) :
    IsBC σ g := by
  apply of_lift_unique
  intro P _ _ v
  obtain ⟨w,hw⟩ := hf.exists_lift v
  refine ⟨w.comp k, fun x => by rw [LinearMap.comp_apply, e, hw], fun z hz => ?_⟩
  refine LinearMap.ext fun x => ?_
  have h : x ∈ Submodule.span S (Set.range g) := spanning.symm ▸ Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨y,rfl⟩ := hx; rw [hz y, LinearMap.comp_apply, e, hw]
  | zero => simp
  | add _ _ _ _ h k => rw [map_add, map_add, h, k]
  | smul _ _ _ h => rw [map_smul, map_smul, h]

end IsBC

namespace GA.Exterior

variable {R S M N : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {σ : R →+* S}

lemma map_spans (f : M →ₛₗ[σ] N)
    (h : Submodule.span S (Set.range f) = ⊤) :
    Submodule.span S (Set.range (map f).f) = ⊤ := by
  let L := Submodule.span S (Set.range (map f).f)
  have mul : L * L ≤ L := by
    unfold L
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨x,rfl⟩, _, ⟨y,rfl⟩, rfl⟩
    exact ⟨x*y, map_mul ..⟩
  refine top_unique fun x hx => ?_
  clear hx
  induction x using induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact L.smul_mem _ (Submodule.subset_span ⟨1,map_one _⟩)
  | ι n =>
    have hn : n ∈ Submodule.span S (Set.range f) := h.symm ▸ Submodule.mem_top
    induction hn using Submodule.span_induction with
    | mem _ hn =>
      obtain ⟨m,rfl⟩ := hn
      exact Submodule.subset_span ⟨_, map_ι ..⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
    | smul _ _ _ h => rw [map_smul]; exact L.smul_mem _ h
  | add _ _ h k => exact add_mem h k
  | mul _ _ h k => exact mul (Submodule.mul_mem_mul h k)

lemma extend (f : M →ₛₗ[σ] N) (hf : IsBC σ f)
    {A : Type*} [Ring A] [Algebra S A] (g : Exterior R M →+* A)
    (hg : ∀ r, g (algebraMap R _ r) = algebraMap S _ (σ r)) :
    ∃ e : Exterior S N →ₐ[S] A, ∀ x, e ((map f).f x) = g x := by
  let j : M →ₛₗ[σ] A :=
    { toFun m := g (ι R m)
      map_add' := by simp
      map_smul' r m := by rw [ι_smul, map_mul, hg, Algebra.smul_def] }
  obtain ⟨k,hk'⟩ := hf.exists_lift j
  have hk (m) : k (f m) = g (ι R m) := hk' m
  have anti (m n : N) : k m * k n = -(k n * k m) := by
    induction m using hf.induction with
    | add _ _ h l => rw [map_add, add_mul, h, l, mul_add]; simp [add_comm]
    | smul s m =>
      rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_neg]
      congr 1
      induction n using hf.induction with
      | add _ _ h l => rw [map_add, mul_add, h, l, add_mul]; simp [add_comm]
      | smul t n =>
        rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_neg, hk, hk, ← map_mul,
          ← map_mul g]
        have eq : ι R m * ι R n = -(ι R n * ι R m) :=
          eq_neg_iff_add_eq_zero.mpr (ExteriorAlgebra.ι_add_mul_swap _ _)
        rw [eq,map_neg]
  have sq (n : N) : k n * k n = 0 := by
    induction n using hf.induction with
    | add m n hm hn =>
      rw [map_add, add_mul, mul_add, hm, mul_add, hn, anti m]; simp
    | smul s m =>
      have e : ι R m * ι R m = 0 := ExteriorAlgebra.ι_sq_zero _
      rw [map_smul, smul_mul_assoc, mul_smul_comm, hk, ← map_mul, e]
      simp
  let e : Exterior S N →ₐ[S] A := ExteriorAlgebra.lift S ⟨k,sq⟩
  refine ⟨e, fun x => ?_⟩
  induction x using induction with
  | algebraMap => rw [map_algebraMap, e.commutes, hg]
  | ι m => rw [map_ι]; exact (ExteriorAlgebra.lift_ι_apply S k sq _).trans (hk m)
  | add _ _ h l => rw [map_add, map_add, h, l, map_add]
  | mul _ _ h l => rw [map_mul, map_mul, h, l, map_mul]

private def mapLinear (f : M →ₛₗ[σ] N) : Exterior R M →ₛₗ[σ] Exterior S N where
  __ := (map f).f.toAddMonoidHom
  map_smul' := map_f_smul f

lemma map_isBC (f : M →ₛₗ[σ] N) (hf : IsBC σ f) :
    IsBC σ (map f).f := by
  let := σ.toAlgebra
  let g := Algebra.TensorProduct.includeRight (R := R) (A := S) (B := (Exterior R M).carrier)
  obtain ⟨e,he⟩ := extend f hf g.toRingHom (fun r => (g.commutes r).trans
    (IsScalarTower.algebraMap_apply R S _ r))
  exact (IsBC.tensor R S (Exterior R M)).also_of_span (mapLinear f) e.toLinearMap he
    (map_spans f hf.span_range)

private lemma graded_aux : (Exterior R M).Graded := isInternal

private def inclAux (i : ℤ) : (Exterior R M).Piece i →ₗ[R] Exterior R M where
  __ := (Exterior R M).incl i
  map_smul' _ _ := rfl

private def projAux (i : ℤ) : Exterior R M →ₗ[R] (Exterior R M).Piece i where
  toFun x := ⟨_, graded_aux.proj_mem i x⟩
  map_add' _ _ := Piece.ext (map_add (graded_aux.proj i) ..)
  map_smul' r x := Piece.ext (by
    simpa only [base_smul, coe_smul, RingHom.id_apply] using graded_aux.proj_smul (base R M r) i x)

lemma component_isBC (f : M →ₛₗ[σ] N) (hf : IsBC σ f) (i : ℤ) :
    IsBC σ (component f i) := by
  refine (map_isBC f hf).retract _ (inclAux i) (projAux i) (inclAux i) (projAux i)
    (fun x => Piece.ext (graded_aux.proj_coe x)) (fun x => Piece.ext (graded_aux.proj_coe x))
    (fun _ => rfl) (fun x => ?_)
  exact Piece.ext ((map f).map_proj graded_aux graded_aux i x).symm

end GA.Exterior

namespace Diff

variable {A B : Type*} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}
  {f : A →+* B} {D : Diff P} {E : Diff Q} {φ : P.Hom Q f}

lemma OmegaBC.forms (h : D.OmegaBC E φ) : IsBC f h.allows.map.f :=
  GA.Exterior.map_isBC h.allows.omegaMap h.bc

lemma OmegaBC.piece (h : D.OmegaBC E φ) (i : ℤ) : IsBC f (h.allows.pieceMap i) :=
  GA.Exterior.component_isBC h.allows.omegaMap h.bc i

end Diff

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Frob.Localized
section

/-!
# Squares that are pushouts up to localization

The localized pushout criterion says one can detect a square of this form
by a simple lifting property against local ring maps. Conversely one has
unique lifting for any such test.
-/

section
noncomputable section

namespace RingHom

open Algebra.TensorProduct
open scoped TensorProduct

universe u v

variable {R : Type*} {A : Type u} {B : Type v} {C : Type*}
variable [CommRing R] [CommRing A] [CommRing B] [CommRing C]

section Alg

variable [Algebra R A] [Algebra R B]

/-- The ring map out of the tensor product. -/
def tensorDesc (i : A →+* C) (j : B →+* C)
    (h : i.comp (algebraMap R A) = j.comp (algebraMap R B)) :
    A ⊗[R] B →+* C :=
  letI := (i.comp (algebraMap R A)).toAlgebra
  let a : A →ₐ[R] C := ⟨i, fun _ => rfl⟩
  let b : B →ₐ[R] C := ⟨j, DFunLike.congr_fun h.symm⟩
  (lift a b (fun _ _ => mul_comm ..)).toRingHom
variable {i : A →+* C} {j : B →+* C}
variable (h : i.comp (algebraMap R A) = j.comp (algebraMap R B))

@[simp]
lemma tensorDesc_tmul (x : A) (y : B) :
    tensorDesc i j h (x ⊗ₜ y) = i x * j y := rfl

lemma tensorDesc_inl :
    (tensorDesc i j h).comp includeLeftRingHom = i :=
  RingHom.ext fun x => by change tensorDesc i j h (x ⊗ₜ 1) = _; simp

lemma tensorDesc_inr :
    (tensorDesc i j h).comp includeRight.toRingHom = j :=
  RingHom.ext fun x => by change tensorDesc i j h (1 ⊗ₜ x) = _; simp

end Alg

/-- A square in which the map from the tensor product is a localization. -/
structure LocalizedPushout (f : R →+* A) (g : R →+* B) (i : A →+* C) (j : B →+* C) : Prop where
  comm : i.comp f = j.comp g
  localization :
    letI := f.toAlgebra
    letI := g.toAlgebra
    letI := (tensorDesc (R := R) i j comm).toAlgebra
    ∃ M : Submonoid (A ⊗[R] B), IsLocalization M C

namespace LocalizedPushout

variable {f : R →+* A} {g : R →+* B} {i : A →+* C} {j : B →+* C}
variable {S T : Type*} [CommRing S] [CommRing T]
lemma hom_ext (h : LocalizedPushout f g i j)
    {a b : C →+* T} (ha : a.comp i = b.comp i) (hb : a.comp j = b.comp j) :
    a = b := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (tensorDesc (R := R) i j h.comm).toAlgebra
  obtain ⟨M, _⟩ := h.localization
  apply IsLocalization.ringHom_ext M
  change a.comp (tensorDesc _ _ _) = b.comp (tensorDesc _ _ _)
  exact ringHom_ext (by rw [comp_assoc, comp_assoc, tensorDesc_inl, ha])
    (by rw [comp_assoc, comp_assoc, tensorDesc_inr, hb])

lemma lift (h : LocalizedPushout f g i j)
    (q : T →+* S) [IsLocalHom q]
    (a : A →+* T) (b : B →+* T) (hab : a.comp f = b.comp g)
    (c : C →+* S)
    (ha : q.comp a = c.comp i) (hb : q.comp b = c.comp j) :
    ∃ d : C →+* T, q.comp d = c ∧ d.comp i = a ∧ d.comp j = b := by
  let := f.toAlgebra
  let := g.toAlgebra
  let k := tensorDesc (R := R) i j h.comm
  let := k.toAlgebra
  obtain ⟨M, _⟩ := h.localization
  let l := tensorDesc (R := R) a b hab
  have e : q.comp l = c.comp k := by
    dsimp only [l, k]
    exact ringHom_ext
      (by rw [comp_assoc, comp_assoc, tensorDesc_inl, tensorDesc_inl, ha])
      (by rw [comp_assoc, comp_assoc, tensorDesc_inr, tensorDesc_inr, hb])
  have u (m : M) : IsUnit (l m) := by
    apply isUnit_of_map_unit q
    rw [← comp_apply, e]
    exact (IsLocalization.map_units C m).map c
  let d : C →+* T := IsLocalization.lift u
  have hd : d.comp (tensorDesc _ _ h.comm) = tensorDesc (R := R) _ _ hab :=
    IsLocalization.lift_comp u
  have h₁ : d.comp i = a := by
    rw [← tensorDesc_inl (R := R) h.comm, ← comp_assoc, hd, tensorDesc_inl]
  have h₂ : d.comp j = b := by
    rw [← tensorDesc_inr (R := R) h.comm, ← comp_assoc, hd, tensorDesc_inr]
  exact ⟨d, h.hom_ext (by rw [comp_assoc, h₁, ha]) (by rw [comp_assoc, h₂, hb]), h₁, h₂⟩

end LocalizedPushout

lemma localization_of_liftLocal [Algebra A C]
    (h : ∀ (T : Type u) [CommRing T] (i : A →+* T)
      (q : T →+* C) [IsLocalHom q], q.comp i = algebraMap A C →
      ∃ d : C →+* T, q.comp d = RingHom.id _ ∧ d.comp (algebraMap A C) = i) :
    ∃ M : Submonoid A, IsLocalization M C := by
  let M := (IsUnit.submonoid C).comap (algebraMap A C)
  have hu (m : M) : IsUnit (algebraMap A C m) := m.2
  let q : Localization M →+* C := IsLocalization.lift hu
  have hq : q.comp (algebraMap A _) = algebraMap A C := IsLocalization.lift_comp hu
  have : IsLocalHom q := by
    constructor
    intro z hz
    obtain ⟨⟨a, m⟩, e⟩ := IsLocalization.surj M z
    have ha : IsUnit (algebraMap A C a) := by
      rw [← hq, comp_apply, ← e, map_mul]
      exact hz.mul ((IsLocalization.map_units _ m).map q)
    have hu' := IsLocalization.map_units (Localization M) (⟨a, ha⟩ : M)
    exact isUnit_of_mul_isUnit_left (e.symm ▸ hu')
  obtain ⟨d, hd, hk⟩ := h _ _ q hq
  have hom : d.comp q = RingHom.id _ :=
    IsLocalization.ringHom_ext M (by rw [comp_assoc, hq, hk, id_comp])
  let e : Localization M ≃ₐ[A] C := {
    q with
    invFun := d
    left_inv := DFunLike.congr_fun hom
    right_inv := DFunLike.congr_fun hd
    commutes' := DFunLike.congr_fun hq }
  exact ⟨M, IsLocalization.isLocalization_of_algEquiv M e⟩

namespace LocalizedPushout

variable {f : R →+* A} {g : R →+* B} {i : A →+* C} {j : B →+* C}

lemma of_liftLocal (comm : i.comp f = j.comp g)
    (h : ∀ (T : Type (max u v)) [CommRing T]
      (q : T →+* C) [IsLocalHom q]
      (a : A →+* T) (b : B →+* T),
      a.comp f = b.comp g → q.comp a = i → q.comp b = j →
      ∃ d : C →+* T, q.comp d = RingHom.id _ ∧ d.comp i = a ∧ d.comp j = b) :
    LocalizedPushout f g i j := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (tensorDesc (R := R) i j comm).toAlgebra
  refine ⟨comm, localization_of_liftLocal ?_⟩
  intro T _ t q _ hq
  change q.comp t = tensorDesc _ _ comm at hq
  obtain ⟨d, hd, ha, hb⟩ := h T q (t.comp includeLeftRingHom)
    (t.comp includeRight.toRingHom)
    (by rw [comp_assoc, comp_assoc]; exact congrArg _ includeLeftRingHom_comp_algebraMap)
    (by rw [← comp_assoc, hq, tensorDesc_inl])
    (by rw [← comp_assoc, hq, tensorDesc_inr])
  refine ⟨d, hd, ?_⟩
  change d.comp (tensorDesc _ _ comm) = _
  exact ringHom_ext (by rw [comp_assoc, tensorDesc_inl, ha])
    (by rw [comp_assoc, tensorDesc_inr, hb])

lemma flip (h : LocalizedPushout f g i j) : LocalizedPushout g f j i := by
  refine of_liftLocal h.comm.symm ?_
  intro T _ q _ b a hab hb ha
  obtain ⟨d, hd, ha', hb'⟩ := h.lift q a b hab.symm (RingHom.id C) ha hb
  exact ⟨d, hd, hb', ha'⟩

end LocalizedPushout
end RingHom

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Frob.LocalizedStalk
section

/-! # Local rings on scheme fiber products -/

section
noncomputable section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace CategoryTheory.IsPullback

variable {X Y S P : Scheme.{u}}
variable {i : P ⟶ X} {j : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}

private lemma pt' (f : X ⟶ S) (x : X) (s : S) (h : f x = s) :
    f.pt (X.ptOs x) = (S.ptOs s).map (f.mapOs' x s h) := by
  subst s
  exact pt_ptOs f x

/-- Local rings on a pullback are localizations of tensor products. -/
lemma localizedPushout_mapOs' (h : IsPullback i j f g)
    (p : P) (x : X) (y : Y) (s : S)
    (hx : i p = x) (hy : j p = y) (hf : f x = s) (hg : g y = s) :
    RingHom.LocalizedPushout (f.mapOs' x s hf) (g.mapOs' y s hg)
      (i.mapOs' p x hx) (j.mapOs' p y hy) := by
  apply RingHom.LocalizedPushout.of_liftLocal
  · rw [← Hom.comp_mapOs', ← Hom.comp_mapOs']
    congr 1
    exact h.w
  · intro T _ q _ a b e ha hb
    have := q.domain_nontrivial
    have : IsLocalRing T := IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add (by
      intro r s hrs
      rw [← isUnit_map_iff q, ← isUnit_map_iff q s]
      apply IsLocalRing.isUnit_or_isUnit_of_isUnit_add
      rw [← map_add]
      exact hrs.map q)
    have e' : f.pt ((X.ptOs x).map a) = g.pt ((Y.ptOs y).map b) := by
      rw [pt.pt_map, pt.pt_map, pt' _ _ _ hf, pt' _ _ _ hg, pt.map_map, pt.map_map, e]
    obtain ⟨l₀, hi₀, hj₀⟩ := h.exists_lift _ _ (congrArg pt.hom e')
    let l : P.pt T := ⟨l₀⟩
    have hi : i.pt l = (X.ptOs x).map a := pt.ext hi₀
    have hj : j.pt l = (Y.ptOs y).map b := pt.ext hj₀
    have el : l.map q = P.ptOs p := by
      have H₁ : i.pt (l.map q) = i.pt (P.ptOs p) := by
        rw [pt.pt_map, hi, pt.map_map, ha, pt' _ _ _ hx]
      have H₂ : j.pt (l.map q) = j.pt (P.ptOs p) := by
        rw [pt.pt_map, hj, pt.map_map, hb, pt' _ _ _ hy]
      exact pt.ext (h.hom_ext (congrArg pt.hom H₁) (congrArg pt.hom H₂))
    have hs : l.support = p := by rw [← pt.support_map l q, el, pt.support_ptOs]
    refine ⟨l.evalOs' p hs, ptOs_map_injective p ?_, ptOs_map_injective x ?_,
      ptOs_map_injective y ?_⟩
    · rw [← pt.map_map, pt.ptOs_map_evalOs', el, pt.map_id]
    · rw [← pt.map_map, ← pt', ← pt.pt_map, pt.ptOs_map_evalOs', hi]
    · rw [← pt.map_map, ← pt', ← pt.pt_map, pt.ptOs_map_evalOs', hj]

lemma localizedPushout_mapOs (h : IsPullback i j f g) (p : P) :
    RingHom.LocalizedPushout (f.mapOs (i p))
      (g.mapOs' (j p) (f (i p)) (congrArg (fun k : P ⟶ S => k p) h.w.symm))
      (i.mapOs p) (j.mapOs p) :=
  h.localizedPushout_mapOs' p _ _ _ rfl rfl rfl _

end CategoryTheory.IsPullback

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Frob.LogStalk
section

/-! # Stalks on log schemes -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

namespace LogSch

variable {S T U : LogSch}

/-- Stalk with pre-log ring API. Definitionally `S.PL.stalk x`.
The unfolded type name here can help synthesis of the `CommRing` instance. -/
abbrev stalk (S : LogSch) (x : S.X) : PLRing :=
  { A := S.X.Os x
    log := S.log.stalk x }

namespace Hom

abbrev stalkMap (f : S ⟶ T) (x : S.X) : (T.stalk (f.hom x)).Hom (S.stalk x) :=
  f.pl.stalk x

/-- Variant with specified target point. -/
def stalkMap' (f : S ⟶ T) (x : S.X) (y : T.X) (h : f.hom x = y) :
    (T.stalk y).Hom (S.stalk x) where
  ring := f.hom.mapOs' x y h
  log := (f.log.stalk' x y h).ofEq (by subst y; rfl)

lemma stalkMap'_rfl (f : S ⟶ T) (x : S.X) :
    f.stalkMap' x _ rfl = f.stalkMap x := rfl

lemma rawMap_apply' (f : S ⟶ T) (m : T.log.Raw) (x : S.X) (y : T.X) (h : f.hom x = y) :
    f.rawMap m x = (f.stalkMap' x y h).map (m y) :=
  f.log.rawMap_apply' m x y h

lemma id_stalkMap (x : S.X) : (𝟙 S : S ⟶ S).stalkMap x = PLRing.Hom.id _ :=
  PLRing.Hom.ext (Scheme.Hom.id_mapOs x) rfl

lemma comp_stalkMap (f : S ⟶ T) (g : T ⟶ U) (x : S.X) :
    (f ≫ g).stalkMap x = (f.stalkMap x).comp (g.stalkMap (f.hom x)) :=
  PLRing.Hom.ext (f.hom.comp_mapOs g.hom x) rfl

lemma comp_stalkMap' (f : S ⟶ T) (g : T ⟶ U)
    (x : S.X) (y : T.X) (z : U.X) (h : f.hom x = y) (k : g.hom y = z) :
    (f ≫ g).stalkMap' x z ((congrArg g.hom h).trans k) =
      (f.stalkMap' x y h).comp (g.stalkMap' y z k) := by
  subst y z
  exact comp_stalkMap f g x

lemma IsStrict.stalkMap' {f : S ⟶ T} (hf : f.IsStrict)
    (x : S.X) (y : T.X) (h : f.hom x = y) :
    (f.stalkMap' x y h).log.IsStrict := by
  subst y
  exact hf x

end Hom
end LogSch

namespace LogFam.Map

variable {S T : LogSch} {u : S ⟶ T} {A : LogFam S} {B : LogFam T} (f : A.Map B u)

lemma w_apply (x : A.X) :
    B.π.hom (f.hom.hom x) = u.hom (A.π.hom x) :=
  congrArg (fun k : A.X ⟶ T.X => k x) f.w_hom

lemma w_stalk (x : A.X) :
    (f.hom.stalkMap x).comp (B.π.stalkMap (f.hom.hom x)) =
      (A.π.stalkMap x).comp (u.stalkMap' _ _ (f.w_apply x).symm) := by
  rw [← LogSch.Hom.stalkMap'_rfl, ← LogSch.Hom.stalkMap'_rfl B.π,
    ← LogSch.Hom.stalkMap'_rfl A.π, ← LogSch.Hom.comp_stalkMap',
    ← LogSch.Hom.comp_stalkMap']
  congr 1
  exact f.w

end LogFam.Map
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Frob.LocOmega
section

/-!
# Base change of differentials in localized pushouts
-/

noncomputable section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Diff OAI.NumberTheory.Transcendence.Prelog

namespace RingHom

variable {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  {i : R →+* A} {j : S →+* B} {f : R →+* S} {g : A →+* B}

section

open TrivSqZeroExt

variable {M : Type*} [AddCommGroup M] [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M]

private def perturb {δ : A → M} {τ : (triv A).M → M}
    (h : (Diff.over (triv A) i).IsDeriv g δ τ) : A →+* TrivSqZeroExt B M where
  toFun x := ⟨g x, δ x⟩
  map_zero' := TrivSqZeroExt.ext (map_zero g) h.zero
  map_one' := TrivSqZeroExt.ext (map_one g) h.one
  map_add' x y := TrivSqZeroExt.ext (map_add g ..) (h.add x y)
  map_mul' x y := TrivSqZeroExt.ext (map_mul g ..)
    ((h.mul x y).trans (by erw [snd_mul, op_smul_eq_smul]; rfl))

private lemma perturb_snd {δ : A → M} {τ : (triv A).M → M}
    (h : (Diff.over (triv A) i).IsDeriv g δ τ) (x) :
    (perturb h x).snd = δ x := rfl

private lemma perturb_comp {δ : A → M} {τ : (triv A).M → M}
    (h : (Diff.over (triv A) i).IsDeriv g δ τ) :
    (perturb h).comp i = (inlHom B M).comp (g.comp i) :=
  RingHom.ext fun x => TrivSqZeroExt.ext rfl (h.const ⟨x, rfl⟩)

private lemma extend (square : LocalizedPushout i f g j)
    (δ : A → M) (τ : (triv A).M → M)
    (h : (Diff.over (triv A) i).IsDeriv g δ τ) :
    ∃ ε ν, (Diff.over (triv B) j).IsDeriv (RingHom.id B) ε ν ∧
      (∀ x, ε (g x) = δ x) ∧ (∀ x, ν ((trivHom (triv B) g).map x) = τ x) := by
  let q := (fstHom B B M).toRingHom
  have : IsLocalHom q := ⟨fun _ => isUnit_iff_isUnit_fst.mpr⟩
  obtain ⟨d, hd, hdg, hdj⟩ := square.lift q (perturb h) ((inlHom B M).comp j)
    (by rw [perturb_comp, square.comm, comp_assoc]) (RingHom.id B) rfl rfl
  have fst (x) : (d x).fst = x := DFunLike.congr_fun hd x
  have k : (Diff.over (triv B) j).IsOrd (RingHom.id B) (fun x => (d x).snd) :=
    { add x y := by rw [map_add, snd_add]
      mul x y := by rw [map_mul, snd_mul, op_smul_eq_smul, fst, fst, id_apply, id_apply]
      const := by
        rintro _ ⟨x, rfl⟩
        rw [← comp_apply, hdj]
        rfl
      chain := fun w => w.elim }
  refine ⟨_, _, k.triv, fun x => ?_, fun _ => h.log_one.symm⟩
  rw [← comp_apply, hdg, perturb_snd]

private lemma uniq (square : LocalizedPushout i f g j)
    (u v : (Diff.over (triv B) j).Omega →ₗ[B] M)
    (e : ∀ x, u ((Diff.over (triv B) j).dx (g x)) = v ((Diff.over (triv B) j).dx (g x))) :
    u = v := by
  have t : perturb ((Diff.over (triv B) j).isDeriv.map u) =
      perturb ((Diff.over (triv B) j).isDeriv.map v) := by
    apply square.hom_ext
    · exact RingHom.ext fun x => TrivSqZeroExt.ext rfl (e x)
    · rw [perturb_comp, perturb_comp]
  exact Diff.triv_ext (fun x => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun t x))

end

lemma LocalizedPushout.omegaBC (h : LocalizedPushout i f g j) :
    (Diff.over (triv A) i).OmegaBC (Diff.over (triv B) j) (trivHom _ g) := by
  refine Diff.OmegaBC.criterion (Diff.allows_over (fun x => ?_)) ?_ ?_
  · rw [← comp_apply, h.comm, comp_apply]
    exact Diff.dx_const _ ⟨_, rfl⟩
  · intro M _ _
    let := Module.compHom M ((RingHom.id B).fromOpposite (fun _ _ => mul_comm ..))
    have : IsCentralScalar B M := ⟨fun _ _ => rfl⟩
    exact extend h
  · intro M _ _ u v e _
    let := Module.compHom M ((RingHom.id B).fromOpposite (fun _ _ => mul_comm ..))
    have : IsCentralScalar B M := ⟨fun _ _ => rfl⟩
    exact uniq h u v e

lemma LocalizedPushout.of_localization
    (comm : g.comp i = j.comp f) (M : Submonoid R) (N : Submonoid A)
    (hf : letI := f.toAlgebra; IsLocalization M S)
    (hg : letI := g.toAlgebra; IsLocalization N B) :
    LocalizedPushout i f g j := by
  let := f.toAlgebra
  let := g.toAlgebra
  refine .of_liftLocal comm ?_
  intro T _ q _ a b e h _
  have u (y : N) : IsUnit (a y) := by
    apply IsUnit.of_map q
    rw [← comp_apply, h]
    exact IsLocalization.map_units B y
  have l : (IsLocalization.lift u : B →+* T).comp g = a :=
    IsLocalization.lift_comp u
  refine ⟨_, IsLocalization.ringHom_ext N ?_, l, IsLocalization.ringHom_ext M ?_⟩
  · rw [show algebraMap A B = g from rfl, comp_assoc, l, h, id_comp]
  · rw [show algebraMap R S = f from rfl, comp_assoc, ← comm, ← comp_assoc, l, e]

lemma LocalizedPushout.of_localization_id (N : Submonoid A)
    (hg : letI := g.toAlgebra; IsLocalization N B) :
    LocalizedPushout i (RingHom.id R) g (g.comp i) :=
  .of_localization rfl ⊥ N (IsLocalization.self bot_le) hg

end RingHom

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

lemma Diff.OmegaBC.of_pl
    {A : PLRing} {B : PLRing} {C : PLRing} {D : PLRing}
    {i : A.Hom C} {f : A.Hom B} {j : B.Hom D} {g : C.Hom D}
    (e : g.comp i = j.comp f)
    (h : RingHom.LocalizedPushout i.ring f.ring g.ring j.ring)
    (sf : f.log.IsStrict) (sg : g.log.IsStrict) :
    (Diff.rel i.log).OmegaBC (Diff.rel j.log) g.log :=
  .rel h.omegaBC f.log (fun x => congrArg (fun k => k.ring x) e)
    (fun x => congrArg (fun k => k.map x) e) sg sf

namespace LogFam.Map

lemma IsBC.omegaBC {S T : LogSch} {u : S ⟶ T}
    {X : LogFam S} {Y : LogFam T} {f : X.Map Y u}
    (h : f.IsBC) (x : X.X) :
    (Y.diff.stalk (f.hom.hom x)).OmegaBC (X.diff.stalk x)
      (f.hom.stalkMap x).log :=
  .of_pl (f.w_stalk x) (h.sq.localizedPushout_mapOs x)
    (h.base.stalkMap' ..) (h.strict x)

end LogFam.Map
end OAI.NumberTheory.Transcendence

end
end
