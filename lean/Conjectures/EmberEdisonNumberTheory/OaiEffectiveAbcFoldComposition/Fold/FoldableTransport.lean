import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldComposition.Fold.CongruentTransport
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/FoldableTransport.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder

variable {G I B ι κ : Type} [Fintype ι] [Fintype κ] [Fintype B]
  {P : PacketSys G} {m : I → ℕ} {f : Option I → G → B → G}
  {x y z : ι → G} {h k : Option I → ℝ} {l l' : ℝ}

 
def encode [Mul G] (f : Option I → G → B → G) (u : G) (x : ι → G) :
    Option I → ι × B → G :=
  fun i jb => f i (u * x jb.1) jb.2

 
structure FoldRide [Mul G] (P : PacketSys G) (m : I → ℕ)
    (f : Option I → G → B → G) (x y : ι → G) (h : Option I → ℝ) (l : ℝ) : Prop where
  plain : Ride P x y (h none) l
  forward (u : G) : FamilyTrip P m (encode f u x) (encode f u y) h l
  backward (u : G) : FamilyTrip P m (encode f u y) (encode f u x) h l

namespace FoldRide

section

variable [Mul G]

theorem mono (t : FoldRide P m f x y h l) (hh : h ≤ k) (hl : l ≤ l') :
    FoldRide P m f x y k l' :=
  ⟨t.plain.mono (hh none) hl,
   fun u => (t.forward u).mono hh hl, fun u => (t.backward u).mono hh hl⟩

theorem symm (t : FoldRide P m f x y h l) : FoldRide P m f y x h l :=
  ⟨t.plain.symm, t.backward, t.forward⟩

theorem trans (s : FoldRide P m f x y h l) (t : FoldRide P m f y z k l') :
    FoldRide P m f x z (h + k) (l + l') := by
  refine ⟨s.plain.trans t.plain, fun u => (s.forward u).trans (t.forward u), fun u => ?_⟩
  rw [add_comm h, add_comm l]
  exact (t.backward u).trans (s.backward u)

theorem reindex (t : FoldRide P m f x y h l) (e d : κ ≃ ι) :
    FoldRide P m f (x ∘ e) (y ∘ d) h l :=
  ⟨t.plain.reindex₂ e d,
    fun u => (t.forward u).reindex (e.prodCongr (.refl B)) (d.prodCongr (.refl B)),
    fun u => (t.backward u).reindex (d.prodCongr (.refl B)) (e.prodCongr (.refl B))⟩

private lemma batch_encoded {x y : ι × κ → G} {u : G}
    (t : ∀ j : ι, FamilyTrip P m
      (encode f u fun k => x (j, k)) (encode f u fun k => y (j, k)) h l) :
    FamilyTrip P m (encode f u x) (encode f u y) h l := by
  let e := Equiv.prodAssoc ι κ B
  have v : FamilyTrip P m
      (fun i => encode f u x i ∘ e.symm) (fun i => encode f u y i ∘ e.symm) h l :=
    FamilyTrip.batch t
  exact v.reindex e e

theorem batch {x y : ι × κ → G}
    (t : ∀ j : ι, FoldRide P m f (fun k => x (j, k)) (fun k => y (j, k)) h l) :
    FoldRide P m f x y h l :=
  ⟨Ride.batch fun j => (t j).plain,
   fun u => batch_encoded fun j => (t j).forward u,
   fun u => batch_encoded fun j => (t j).backward u⟩

 
theorem of_match (hm : Match x y l) : FoldRide P m f x y 0 l :=
  ⟨Ride.of_match P hm,
   fun u => FamilyTrip.batch_right fun b => FamilyTrip.of_match P hm
     (fun i g => f i (u * g) b),
   fun u => FamilyTrip.batch_right fun b => FamilyTrip.of_match P hm.symm
     (fun i g => f i (u * g) b)⟩

end

theorem leftTranslate [Semigroup G] (t : FoldRide P m f x y h l) (a : G) :
    FoldRide P m f (fun j => a * x j) (fun j => a * y j) h l := by
  refine ⟨t.plain.leftTranslate a, fun u => ?_, fun u => ?_⟩
  · unfold encode
    simp only [← mul_assoc]
    exact t.forward (u * a)
  · unfold encode
    simp only [← mul_assoc]
    exact t.backward (u * a)

end FoldRide
end OAI.NumberTheory.ABC.Effective.Fold
