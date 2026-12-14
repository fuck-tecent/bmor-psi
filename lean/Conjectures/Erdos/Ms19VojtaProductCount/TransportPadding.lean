import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldSmallMasks.Fold.IdentityTransport
import Conjectures.Erdos.Ms19VojtaProductCount.TransportParameters
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldSmallMasks.Fold.Padding

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Identity Congruences

section

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport

variable {P : ProbeParameters} {ι κ : Type} [Fintype ι] [Fintype κ]

def IdentityTransport (C : Setup P) (a : Label P) (x y : ι → Mask P) (e : ℝ) : Prop :=
  ABC.Effective.Fold.IdTrip C.W (C.modulus a) x y (e * C.rate a) e

namespace IdentityTransport

variable {C : Setup P} {a : Label P} {x y z : ι → Mask P} {e e' : ℝ}

theorem mk [d : DecidableEq ι] {R : Matrix ι ι ℤ}
    (good : BoundedTransport C a x y R e) (red_eq : red (C.modulus a) R = 1) : IdentityTransport C a x y e :=
  ABC.Effective.Fold.IdTrip.mk good red_eq

theorem mono (t : IdentityTransport C a x y e) (he : e ≤ e') :
    IdentityTransport C a x y e' :=
  ABC.Effective.Fold.IdTrip.mono t (mul_le_mul_of_nonneg_right he (C.rate_pos a).le) he

theorem trans (t : IdentityTransport C a x y e) (u : IdentityTransport C a y z e') :
    IdentityTransport C a x z (e + e') := by
  unfold IdentityTransport
  rw [add_mul]
  exact ABC.Effective.Fold.IdTrip.trans t u

theorem reindex (t : IdentityTransport C a x y e) (f : κ ≃ ι) :
    IdentityTransport C a (x ∘ f) (y ∘ f) e :=
  ABC.Effective.Fold.IdTrip.reindex t f

theorem batch {x y : ι × κ → Mask P}
    (t : ∀ i, IdentityTransport C a (fun k => x (i, k)) (fun k => y (i, k)) e) :
    IdentityTransport C a x y e :=
  ABC.Effective.Fold.IdTrip.batch t

theorem of_close (C : Setup P) (a : Label P)
    (close : (Nat.card {i // x i ≠ y i} : ℝ) ≤ e * Fintype.card ι) :
    IdentityTransport C a x y e := by
  classical
  exact mk (transport_one close) (red_one _)

theorem refl (C : Setup P) (a : Label P) (x : ι → Mask P) :
    IdentityTransport C a x x 0 :=
  of_close C a (by simp)

theorem rematch (f : Mask P → Mask P) (m : Match x y e')
    (t : IdentityTransport C a y (f ∘ y) e) :
    IdentityTransport C a x (f ∘ x) (e + 2 * e') := by
  obtain ⟨π, hπ⟩ := m
  have back : IdentityTransport C a ((f ∘ y) ∘ π) (f ∘ x) e' := by
    apply of_close
    refine le_trans (Nat.cast_le.mpr ?_) hπ
    exact Nat.card_le_card_of_injective _
      (Subtype.impEmbedding _ _ (fun _ he he' => he (congrArg f he'.symm))).injective
  have there : IdentityTransport C a x (y ∘ π) e' := of_close C a hπ
  rw [two_mul, ← add_assoc, add_comm e e']
  exact (there.trans (t.reindex π)).trans back

end IdentityTransport
end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

end
end

-- Transport Padding

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom)
open OAI.NumberTheory.ABC Decoder Transport
open Real (exp log)

def delta (P : ProbeParameters) := exp (-P.X / 2)

variable {P : ProbeParameters}

structure Pad (C : Setup P) (L : ℝ) where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  box : I → Box P.s L
  even : EvenFibers box
  card : Fintype.card I ≤ C.q ^ 3
  match_small {x : Mask P} : Tiny (span P 380) x →
    Match (fun i => (box i).val) (fun i => (box i).val * x) (delta P)
  repair (i : Label P) (hi : i ≠ P.star) {x y : Mask P} :
    Tiny (span P 380) x → Tiny (span P 380) y →
    reduceHom P.s (P.prime i) x = reduceHom P.s (P.prime i) y →
    IdentityTransport C i (fun j => (box j).val * x) (fun j => (box j).val * y) (delta P)

instance projectTransportPaddingPad_finite : (fun {α : Sort _} (_ : α) => α) @Pad.finite := @Pad.finite
instance projectTransportPaddingPad_nonempty : (fun {α : Sort _} (_ : α) => α) @Pad.nonempty := @Pad.nonempty

abbrev Pad.mask {C : Setup P} {L : ℝ} (b : Pad C L)
    (i : b.I) : Mask P :=
  (b.box i).val

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

end
end
end
