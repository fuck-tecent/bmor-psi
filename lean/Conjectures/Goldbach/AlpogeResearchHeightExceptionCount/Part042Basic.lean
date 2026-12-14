import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.WittVector.Compare
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part024PadicSpread
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part041Primes

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.ABC.Witt.Specialization
section

namespace OAI.NumberTheory.ABC.Witt

open Filter

/-- Arbitrarily large primes where a given number field embeds in ℚₚ. -/
lemma frequently_embeds (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ᶠ p : Nat.Primes in cofinite, Nonempty (K →+* ℚ_[p]) := by
  have hw := OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assemblyStep K 0
  -- Demand log p beyond those in any fixed finite set.
  apply frequently_cofinite_iff_infinite.mpr
  intro hfin
  obtain ⟨b, hb⟩ := (hfin.image fun p : Nat.Primes ↦ Real.log p.val).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt b
  obtain ⟨s, ⟨S, hS, good⟩, hs⟩ := (hw.and_eventually (eventually_ge_atTop n)).exists
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by simpa using hS)
  exact hn.not_ge ((Nat.cast_le.mpr hs).trans
    ((good p hp).1.1.trans (hb ⟨p, (good p hp).2, rfl⟩)))

/-- A ring finitely generated over ℤ and of characteristic zero admits
maps to the truncated Witt ring of 𝔽ₚ for arbitrarily large primes. -/
lemma frequently_witt (R : Type*) [CommRing R] [Algebra ℤ R]
    [Algebra.FiniteType ℤ R] [CharZero R] (s : ℕ) :
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, Nonempty (R →+* W p s (ZMod p)) := by
  obtain ⟨K, _, h⟩ := OAI.NumberTheory.Transcendence.exists_padic_specialization R
  apply OAI.NumberTheory.Transcendence.primes_tendsto.frequently
  refine ((frequently_embeds K).and_eventually h).mono ?_
  rintro p ⟨⟨ψ⟩, hp⟩
  obtain ⟨φ⟩ := hp ψ
  exact ⟨inferInstance, ⟨W.ofFull.comp ((WittVector.fromPadicInt _).comp φ)⟩⟩

end OAI.NumberTheory.ABC.Witt

end

-- OAI.NumberTheory.Vojta.Geometry.Ultrafield.Basic
section

/-! # Ultraproduct of varying fields

The arithmetic stages use limits of sequences of points. This file only packages
their fields (and the fields of models/conjugates) into ultraproducts. Equality
is literal eventual equality; this is not a metric ultraproduct.
The ultraproduct machinery is available more generally for commutative rings.

For a constant field one could equally use mathlib's `Filter.Germ`; the explicit
bridge is `Ultrafield.germEquiv` below.
-/

noncomputable section
open Filter
namespace OAI.NumberTheory.Vojta.Geometry
variable {ι : Type*} (u : Ultrafilter ι) (F : ι → Type*) [∀ i, CommRing (F i)]

private def ultraCon : RingCon (∀ i, F i) where
  r x y := ∀ᶠ i in u, x i = y i
  iseqv := {
    refl := fun _ => .of_forall fun _ => rfl
    symm := fun h => h.mono fun _ => Eq.symm
    trans := fun h k => (h.and k).mono fun _ e => e.1.trans e.2
  }
  mul' h k := (h.and k).mono fun _ e => congrArg₂ (· * ·) e.1 e.2
  add' h k := (h.and k).mono fun _ e => congrArg₂ (· + ·) e.1 e.2

private lemma ultraCon_isField (F : ι → Type*) [∀ i, Field (F i)] :
    IsField (ultraCon u F).Quotient := by
  refine ⟨⟨0, 1, fun h => ?_⟩, mul_comm, ?_⟩
  · have h : ∀ᶠ i in u, (0 : F i) = 1 :=
      ((ultraCon u F).eq (a := 0) (b := 1)).mp h
    obtain ⟨_, hi⟩ := h.exists
    exact zero_ne_one hi
  · intro a
    obtain ⟨x, rfl⟩ := (ultraCon u F).mk'_surjective a
    intro h
    have hx : ∀ᶠ i in u, x i ≠ 0 :=
      Ultrafilter.frequently_iff_eventually.mp <| not_eventually.mp
        (fun e => h (((ultraCon u F).eq (a := x) (b := 0)).mpr e))
    refine ⟨(ultraCon u F).mk' x⁻¹, ?_⟩
    rw [← map_mul]
    exact ((ultraCon u F).eq (a := _) (b := 1)).mpr
      (hx.mono fun _ e => mul_inv_cancel₀ e)

section

/-- Ultraproduct ring (field if the factors are fields); interface in the namespace below. -/
def Ultrafield : Type _ := (ultraCon u F).Quotient

namespace Ultrafield

instance instCommRing : CommRing (Ultrafield u F) :=
  inferInstanceAs (CommRing (ultraCon u F).Quotient)

variable {u F}

/-- Canonical quotient map. -/
def mk : (∀ i, F i) →+* Ultrafield u F := (ultraCon u F).mk'

lemma mk_surjective : Function.Surjective (mk (u := u) (F := F)) :=
  (ultraCon u F).mk'_surjective

lemma mk_eq_mk {x y : ∀ i, F i} :
    mk (u := u) x = mk y ↔ ∀ᶠ i in u, x i = y i := (ultraCon u F).eq

/-- A choice of representative. -/
def rep (x : Ultrafield u F) : ∀ i, F i :=
  (mk_surjective x).choose

@[simp] lemma mk_rep (x : Ultrafield u F) : mk (rep x) = x :=
  (mk_surjective x).choose_spec

lemma mk_ne_mk {x y : ∀ i, F i} :
    mk (u := u) x ≠ mk y ↔ ∀ᶠ i in u, x i ≠ y i := by
  rw [Ne, mk_eq_mk, not_eventually, Ultrafilter.frequently_iff_eventually]

lemma mk_eq_zero {x : ∀ i, F i} :
    mk (u := u) x = 0 ↔ ∀ᶠ i in u, x i = 0 := by
  rw [← map_zero mk, mk_eq_mk]
  rfl

lemma mk_ne_zero {x : ∀ i, F i} :
    mk (u := u) x ≠ 0 ↔ ∀ᶠ i in u, x i ≠ 0 := by
  rw [← map_zero mk, mk_ne_mk]
  rfl

lemma mk_eq_iff {x : ∀ i, F i} {y : Ultrafield u F} :
    mk x = y ↔ ∀ᶠ i in u, x i = rep y i := by
  rw [← mk_eq_mk, mk_rep]

lemma eventually_rep_mk (u : Ultrafilter ι) (x : ∀ i, F i) :
    ∀ᶠ i in u, rep (mk (u := u) x) i = x i :=
  mk_eq_mk.mp (mk_rep _)

instance [∀ i, CharZero (F i)] : CharZero (Ultrafield u F) where
  cast_injective m n h := by
    have H : mk (u := u) (m : ∀ i, F i) = mk n := by rw [map_natCast, map_natCast, h]
    simp only [mk_eq_mk, Pi.natCast_apply, Nat.cast_inj] at H
    exact H.exists.choose_spec

/-- Descend an invariant homomorphism from the product. -/
def lift {R : Type*} [NonAssocSemiring R] (f : (∀ i, F i) →+* R)
    (h : ∀ x y, (∀ᶠ i in u, x i = y i) → f x = f y) :
    Ultrafield u F →+* R :=
  (ultraCon u F).lift f (fun _ _ => h _ _)

@[simp] lemma lift_mk {R : Type*} [NonAssocSemiring R] (f : (∀ i, F i) →+* R)
    (h : ∀ x y, (∀ᶠ i in u, x i = y i) → f x = f y)
    (x : ∀ i, F i) :
    lift f h (mk x) = f x := by rfl

variable {G : ι → Type*} [∀ i, CommRing (G i)]

/-- Apply ring homomorphisms pointwise. -/
def map (f : ∀ i, F i →+* G i) : Ultrafield u F →+* Ultrafield u G :=
  lift (mk.comp (RingHom.pi fun i => (f i).comp (Pi.evalRingHom F i)))
    (fun _ _ h => mk_eq_mk.mpr (h.mono fun i e => congrArg (f i) e))

@[simp] lemma map_mk (f : ∀ i, F i →+* G i) (x : ∀ i, F i) :
    map f (mk (u := u) x) = mk (fun i => f i (x i)) := by rfl

variable {κ : Type*} {v : Ultrafilter κ}

/-- Map to an ultraproduct on a refined index. -/
def reindex (σ : κ → ι) (h : Tendsto σ v u) :
    Ultrafield u F →+* Ultrafield v (fun j => F (σ j)) :=
  lift (mk.comp (RingHom.pi fun j => Pi.evalRingHom F (σ j)))
    (fun _ _ e => mk_eq_mk.mpr (h.eventually e))

@[simp] lemma reindex_mk (σ : κ → ι) (h : Tendsto σ v u) (x : ∀ i, F i) :
    reindex σ h (mk x) = mk (fun j => x (σ j)) := by rfl

section Germ

variable (u) (K : Type*) [CommRing K]

/-- Identify with the mathlib ultrapower when the ring does not vary. -/
def germEquiv : Ultrafield u (fun _ => K) ≃+* Germ (u : Filter ι) K := by
  refine RingEquiv.ofBijective
    (lift (Germ.coeRingHom _) (fun _ _ h => Germ.coe_eq.mpr h)) ⟨?_, ?_⟩
  · intro x y e
    obtain ⟨_, rfl⟩ := mk_surjective x
    obtain ⟨_, rfl⟩ := mk_surjective y
    exact mk_eq_mk.mpr (Germ.coe_eq.mp e)
  · intro x
    refine Germ.inductionOn x fun f => ⟨mk f, ?_⟩
    rfl

@[simp] lemma germEquiv_mk (x : ι → K) :
    germEquiv u K (mk x) = (x : Germ (u : Filter ι) K) := by rfl

@[simp] lemma germEquiv_symm_coe (x : ι → K) :
    (germEquiv u K).symm x = mk x :=
  (germEquiv u K).symm_apply_eq.mpr (germEquiv_mk u K x).symm

end Germ

section Field
variable {F : ι → Type*} [∀ i, Field (F i)]

lemma isField (u : Ultrafilter ι) (F : ι → Type*) [∀ i, Field (F i)] :
    IsField (Ultrafield u F) := ultraCon_isField u F

instance instField : Field (Ultrafield u F) := (isField u F).toField

@[simp] lemma mk_inv (x : ∀ i, F i) :
    mk (u := u) x⁻¹ = (mk x)⁻¹ := by
  by_cases h : mk (u := u) x = 0
  · rw [h, inv_zero]
    simpa only [mk_eq_zero, Pi.inv_apply, inv_eq_zero] using h
  · apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← map_one mk]
    exact mk_eq_mk.mpr ((mk_ne_zero.mp h).mono fun _ => inv_mul_cancel₀)

@[simp] lemma mk_div (x y : ∀ i, F i) :
    mk (u := u) (x / y) = mk x / mk y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, mk_inv]

end Field

end Ultrafield

end

end OAI.NumberTheory.Vojta.Geometry

end
end
