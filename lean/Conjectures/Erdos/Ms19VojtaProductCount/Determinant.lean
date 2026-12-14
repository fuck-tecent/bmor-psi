import Conjectures.Erdos.Ms19VojtaProductCount.IntegerJetBound
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_Operations
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_Formulas
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_TheoryExtension

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Determinant

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u}

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
abbrev vec : Fam C := (Fam.arr .nat .rat)
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
abbrev mat : Fam C := (Fam.arr .nat vec)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
abbrev Vec (M : ManySortedModel C) := M.ty vec
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
abbrev Mat (M : ManySortedModel C) := M.ty mat

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def det {M : ManySortedModel C} (d : M.N) (A : Mat M) : M.Q :=
  M.fn (Fam.arr .nat (Fam.arr mat .rat)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 370129009567864742959073394)) (fun _ => World.det) d A

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
class DetLaws (M : ManySortedModel C) : Prop where
  unit (d : M.N) (A : Mat M) :
    (∀ i < d, A i i = 1) →
    (∀ i < d, ∀ j < d, i ≠ j → A i j = 0) →
    det d A = 1
  alt (d : M.N) (A : Mat M) (i k : M.N) :
    i < d → k < d → i ≠ k →
    (∀ j < d, A i j = A k j) →
    det d A = 0
  lin (d : M.N) (X Y Z : Mat M) (i : M.N) (r s : M.Q) :
    i < d →
    (∀ k < d, k ≠ i → ∀ j < d, X k j = Z k j ∧ Y k j = Z k j) →
    (∀ j < d, Z i j = r * X i j + s * Y i j) →
    det d Z = r * det d X + s * det d Y

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def detLaws : Event (fun M : ManySortedModel C => DetLaws M) := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := mat) (Shallow.F.imp (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.F.eq (A := Fam.rat) (Shallow.T.app (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.rat (Tag.atom 1000120000803001457) (fun c => 1))))) (Shallow.F.imp (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ.succ))) (Shallow.F.imp (Shallow.F.imp (Shallow.F.eq (A := Fam.nat) (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero)) Shallow.F.false) (Shallow.F.eq (A := Fam.rat) (Shallow.T.app (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.rat (Tag.atom 1000134001253004122004737) (fun c => 0)))))))) (Shallow.F.eq (A := Fam.rat) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr mat Fam.rat)) (Tag.atom 370129009567864742959073394) (fun x => World.det)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.rat (Tag.atom 1000120000803001457) (fun c => 1)))))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := mat) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ))) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ.succ))) (Shallow.F.imp (Shallow.F.imp (Shallow.F.eq (A := Fam.nat) (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero)) Shallow.F.false) (Shallow.F.imp (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ))) (Shallow.F.eq (A := Fam.rat) (Shallow.T.app (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ.succ) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ.succ) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))))) (Shallow.F.eq (A := Fam.rat) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr mat Fam.rat)) (Tag.atom 370129009567864742959073394) (fun x => World.det)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.fn Fam.rat (Tag.atom 1000134001253004122004737) (fun c => 0)))))))))))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := mat) (Shallow.F.all (A := mat) (Shallow.F.all (A := mat) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.rat) (Shallow.F.all (A := Fam.rat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ.succ))) (Shallow.F.imp (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ.succ.succ))) (Shallow.F.imp (Shallow.F.imp (Shallow.F.eq (A := Fam.nat) (Shallow.T.var Shallow.V.zero) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) Shallow.F.false) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ.succ.succ.succ))) (Shallow.F.and (Shallow.F.eq (A := Fam.rat) (Shallow.T.app (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ.succ.succ) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.eq (A := Fam.rat) (Shallow.T.app (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ.succ) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))))))))) (Shallow.F.imp (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ.succ.succ))) (Shallow.F.eq (A := Fam.rat) (Shallow.T.app (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat (Fam.arr Fam.rat Fam.rat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat (Fam.arr Fam.rat Fam.rat)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ.succ) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero)))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat (Fam.arr Fam.rat Fam.rat)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero))))))) (Shallow.F.eq (A := Fam.rat) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr mat Fam.rat)) (Tag.atom 370129009567864742959073394) (fun x => World.det)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat (Fam.arr Fam.rat Fam.rat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat (Fam.arr Fam.rat Fam.rat)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr mat Fam.rat)) (Tag.atom 370129009567864742959073394) (fun x => World.det)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ)))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat (Fam.arr Fam.rat Fam.rat)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr mat Fam.rat)) (Tag.atom 370129009567864742959073394) (fun x => World.det)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ)))))))))))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?unit)
      (Event.and (Shallow.transfer code1 ?alt)
      (Shallow.transfer code2 ?lin))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2⟩ := allEvents
    constructor
    · exact @ht0
    · exact @ht1
    · exact @ht2
  all_goals dsimp only [code0, code1, code2, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  all_goals intro c
  · change ∀ (d : ℕ) (A : ℕ → ℕ → ℚ), (∀ i < d, A i i = 1) → (∀ i < d, ∀ j < d, i ≠ j → A i j = 0) → World.det d A = 1
    intro d A h₁ h₀
    have e : World.block d A = 1 := by
      ext i j
      rw [Matrix.one_apply]
      split
      · subst j; exact h₁ i i.isLt
      · exact h₀ i i.isLt j j.isLt (fun h => ‹i ≠ j› (Fin.ext h))
    rw [World.det, e, Matrix.det_one]
  · change ∀ (d : ℕ) (A : ℕ → ℕ → ℚ) (i k : ℕ), i < d → k < d → i ≠ k → (∀ j < d, A i j = A k j) → World.det d A = 0
    intro d A i k hi hk h e
    exact Matrix.det_zero_of_row_eq
      (show (⟨i, hi⟩ : Fin d) ≠ ⟨k, hk⟩ from fun he => h (congrArg Fin.val he))
      (funext (fun j => e j j.isLt))
  · change ∀ (d : ℕ) (X Y Z : ℕ → ℕ → ℚ) (i : ℕ) (r s : ℚ), i < d → (∀ k < d, k ≠ i → ∀ j < d, X k j = Z k j ∧ Y k j = Z k j) → (∀ j < d, Z i j = r * X i j + s * Y i j) → World.det d Z = r * World.det d X + s * World.det d Y
    intro d X Y Z i r s hi hsame hlin
    let a : Fin d := ⟨i, hi⟩
    let B := World.block d Z
    have update (A) (h : ∀ k < d, k ≠ i → ∀ j < d, A k j = Z k j) :
        B.updateRow a (World.block d A a) = World.block d A := by
      ext k j
      by_cases he : k = a
      · rw [he, Matrix.updateRow_self]
      · rw [Matrix.updateRow_ne he]
        exact (h k k.isLt (fun g => he (Fin.ext g)) j j.isLt).symm
    have e : World.block d Z a = r • World.block d X a + s • World.block d Y a :=
      funext (fun j => hlin j j.isLt)
    unfold World.det
    rw [← update Z (by intros; rfl), e, Matrix.det_updateRow_add,
      Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
      update X (fun k h h' j h'' => (hsame k h h' j h'').1),
      update Y (fun k h h' j h'' => (hsame k h h' j h'').2)]

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
