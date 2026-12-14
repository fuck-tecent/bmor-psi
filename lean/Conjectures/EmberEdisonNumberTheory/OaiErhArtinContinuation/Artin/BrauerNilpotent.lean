import Conjectures.EmberEdisonNumberTheory.OaiErhArtinContinuation.Artin.BrauerInterpolate
import Conjectures.EmberEdisonNumberTheory.OaiErhArtinContinuation.Artin.BrauerRelation
import Conjectures.EmberEdisonNumberTheory.OaiErhArtinContinuation.Artin.Span

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Artin/BrauerNilpotent.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer

variable {k : Type} [Field k]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  [CharZero k]

abbrev nilSpan (k : Type) [Field k]
    (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] :
    AddSubgroup (G → k) :=
  charSpan FromNil

lemma FromNil.tensor {A : Artin k G} (h : FromNil A) (B : Artin k G) :
    FromNil (A.tensor B) := by
  obtain ⟨H,hH,W,e⟩ := h
  refine ⟨H,hH,W.tensor (B.restrict H),?_⟩
  rw [character_tensor, e, ← character_tensor]
  have hOpen : IsOpen (H : Set G) := isOpen_discrete _
  exact (W.character_tensor_coind B H.subtype hOpen.isOpenMap_subtype_val
    continuous_subtype_val).symm

lemma nil_mul_char {x} (hx : x ∈ nilSpan k G) (A : Artin k G) :
    x * A.character ∈ nilSpan k G := by
  let S := (nilSpan k G).comap (AddMonoidHom.mulRight A.character)
  refine (charSpan_le (S := S)).mpr ?_ hx
  intro B h
  change B.character * A.character ∈ nilSpan k G
  rw [← character_tensor]
  exact mem_charSpan (h.tensor A)

lemma nil_mul {x y} (hx : x ∈ nilSpan k G) (hy : y ∈ nilSpan k G) :
    x * y ∈ nilSpan k G :=
  (charSpan_le (S := (nilSpan k G).comap (AddMonoidHom.mulLeft x))).mpr
    (fun _ _ => nil_mul_char hx _) hy

variable [IsAlgClosed k]

variable (k G) in
lemma one_mem_nilSpan : 1 ∈ nilSpan k G := by
  refine one_mem_of_eval _ (fun _ hx _ hy => nil_mul hx hy) fun g =>
    one_mem_of_relations _ ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x*y,nil_mul hx hy,rfl⟩
  · intro p hp
    obtain ⟨c,ι,_,r,A,hc,hr,hA,e⟩ := relation k g p hp
    exact ⟨c,ι,inferInstance,r,fun i => (A i).character g,hc,hr,
      fun i => ⟨_,mem_charSpan (hA i),rfl⟩,e⟩

theorem mem_nilSpan (A : Artin k G) : A.character ∈ nilSpan k G := by
  simpa only [one_mul] using nil_mul_char (one_mem_nilSpan k G) A

theorem vanishes_of_nilpotent {M : Type*} [AddCommMonoid M] {f : Artin k G → M}
    (hf : IsAdditive f)
    (h : ∀ (H : Subgroup G) [Group.IsNilpotent H] (W : Artin k H), f W.pushSub = 0)
    (A : Artin k G) : f A = 0 := by
  apply hf.of_span (mem_nilSpan A)
  rintro B ⟨H,hH,W,e⟩
  rw [hf.congr e]
  exact h H W

end Artin.Brauer

end OAI.NumberTheory.Transcendence
