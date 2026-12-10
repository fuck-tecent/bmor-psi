import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Tactic

namespace ParshinNodeObstruction

open TrivSqZeroExt

/-- Retain the two independent linear coefficients. -/
abbrev FirstJet (k : Type*) := TrivSqZeroExt k (k × k)

/-- Retain also the product of the two independent infinitesimals. -/
abbrev MixedJet (k : Type*) := DualNumber (DualNumber k)

variable {k : Type*} [Field k]

def epsX : FirstJet k := (0, (1, 0))
def epsY : FirstJet k := (0, (0, 1))

def truncate : MixedJet k →ₐ[k] FirstJet k where
  toFun a := (a.fst.fst, (a.fst.snd, a.snd.fst))
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · rfl
    · apply Prod.ext <;> rfl
  commutes' _ := rfl

theorem truncate_surjective : Function.Surjective (truncate (k := k)) := by
  rintro ⟨a, b, c⟩
  exact ⟨((a, b), (c, 0)), rfl⟩

theorem truncate_nilpotent : IsNilpotent (RingHom.ker (truncate (k := k)).toRingHom) := by
  refine ⟨2, ?_⟩
  let I : Ideal (MixedJet k) := RingHom.ker (truncate (k := k)).toRingHom
  change I ^ 2 = ⊥
  have hi : I ≤ TrivSqZeroExt.kerIdeal (DualNumber k) (DualNumber k) := by
    intro a ha
    change truncate a = 0 at ha
    change a.fst = 0
    have h₀ : a.fst.fst = 0 := congrArg (fun z : FirstJet k => z.fst) ha
    have h₁ : a.fst.snd = 0 := congrArg (fun z : FirstJet k => z.snd.1) ha
    exact TrivSqZeroExt.ext h₀ h₁
  exact eq_bot_iff.mpr ((Ideal.pow_right_mono hi 2).trans_eq (TrivSqZeroExt.kerIdeal_sq _ _))

def residue : FirstJet k →ₐ[k] k := TrivSqZeroExt.fstHom k k (k × k)

theorem residue_surjective : Function.Surjective (residue (k := k)) :=
  fun x => ⟨(x, 0), rfl⟩

theorem residue_nilpotent : IsNilpotent (RingHom.ker (residue (k := k)).toRingHom) :=
  ⟨2, TrivSqZeroExt.kerIdeal_sq k (k × k)⟩

theorem eps_mul : (epsX : FirstJet k) * epsY = 0 := by
  exact TrivSqZeroExt.inr_mul_inr (R := k) ((1, 0) : k × k) (0, 1)

theorem product_of_lifts_ne_zero {a b : MixedJet k}
    (ha : truncate a = epsX) (hb : truncate b = epsY) : a * b ≠ 0 := by
  have ha₀ : a.fst.fst = 0 := congrArg TrivSqZeroExt.fst ha
  have ha₁ : a.fst.snd = 1 := congrArg (fun z : FirstJet k => z.snd.1) ha
  have ha₂ : a.snd.fst = 0 := congrArg (fun z : FirstJet k => z.snd.2) ha
  have hb₀ : b.fst.fst = 0 := congrArg TrivSqZeroExt.fst hb
  have hb₁ : b.fst.snd = 0 := congrArg (fun z : FirstJet k => z.snd.1) hb
  have hb₂ : b.snd.fst = 1 := congrArg (fun z : FirstJet k => z.snd.2) hb
  intro he
  have hz := congrArg (fun z : MixedJet k => z.snd.snd) he
  change a.fst.fst * b.snd.snd + a.fst.snd * b.snd.fst +
    (a.snd.fst * b.fst.snd + a.snd.snd * b.fst.fst) = 0 at hz
  simp [ha₀, ha₁, ha₂, hb₀, hb₁, hb₂] at hz

end ParshinNodeObstruction
