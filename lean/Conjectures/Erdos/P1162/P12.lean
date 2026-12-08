import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P10
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.Antichain
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M47
namespace Erdos1162

variable {R : ℕ} {ε : Bool}

noncomputable def profilePositionsLabel (p : ↥(profileFiber R ε)) :
    OrbitPositions (profileMultiplicity ε p.val) profileOrbitDegree ≃ Fin (2 * R + ε.toNat) := by
  apply Finite.equivFinOfCardEq
  rw [Nat.card_sigma]
  simp only [Nat.card_prod, Nat.card_fin]
  obtain ⟨⟨⟨⟨⟨b, v⟩, a⟩, e⟩, s⟩, hp⟩ := p
  obtain ⟨hs, hR⟩ := mem_profileFiber.mp hp
  cases ε <;> cases s <;>
    simp_all [Fin.sum_univ_succ, profileMultiplicity, profileOrbitDegree, profileRank, lightDegree] <;>
    omega

noncomputable def profilePointLabel (p : ↥(profileFiber R ε)) (l : ProfileLayout ε p.val) :
    (Σ j : (Σ i : Fin 6, Fin (profileMultiplicity ε p.val i)), Fin (profileOrbitDegree j.1)) ≃
      Fin (2 * R + ε.toNat) :=
  let flatten :
      (Σ j : (Σ i : Fin 6, Fin (profileMultiplicity ε p.val i)), Fin (profileOrbitDegree j.1)) ≃
        OrbitPositions (profileMultiplicity ε p.val) profileOrbitDegree :=
    ⟨fun ⟨⟨i, j⟩, x⟩ => ⟨i, j, x⟩, fun ⟨i, j, x⟩ => ⟨⟨i, j⟩, x⟩,
      fun _ => rfl, fun _ => rfl⟩
  (flatten.trans l.out).trans (profilePositionsLabel p)

theorem profilePointLabel_apply (p : ↥(profileFiber R ε)) (l : ProfileLayout ε p.val)
    (i : Fin 6) (j : Fin (profileMultiplicity ε p.val i)) (x : Fin (profileOrbitDegree i)) :
    profilePointLabel p l ⟨⟨i, j⟩, x⟩ = profilePositionsLabel p (l.out ⟨i, j, x⟩) := rfl

end Erdos1162
end M47

section M60
namespace Erdos1162.ExtraspecialBlock

private theorem affine_of_sum_zero :
    ∀ f : Plane → Bit, (∑ x, f x) = 0 →
      ∃ v : Plane, ∃ w : Bit, ∀ x, f x = dot v x + w := by
  decide

private theorem sum_dot_zero : ∀ v : Plane, ∑ x, dot v x = 0 := by
  decide

private theorem two_bit_zero : ∀ b : Bit, b + b = 0 := by decide

private theorem sum_constant_zero : ∀ b : Bit, (∑ _ : Plane, b) = 0 := by decide

private theorem map_translation (π : Equiv.Perm Plane) (u : Plane) :
    ∃ u' : Plane, ∀ x : Plane, π (x + u) = π x + u' := by
  have hx : (∑ x : Plane, (π x).1) = 0 := (Equiv.sum_comp π Prod.fst).trans (by decide)
  have hy : (∑ x : Plane, (π x).2) = 0 := (Equiv.sum_comp π Prod.snd).trans (by decide)
  obtain ⟨a, w, ha⟩ := affine_of_sum_zero _ hx
  obtain ⟨b, z, hb⟩ := affine_of_sum_zero _ hy
  refine ⟨(dot a u, dot b u), fun x => Prod.ext ?_ ?_⟩
  · change (π (x + u)).1 = (π x).1 + dot a u
    rw [ha, ha]
    simp [dot]
    ring
  · change (π (x + u)).2 = (π x).2 + dot b u
    rw [hb, hb]
    simp [dot]
    ring

theorem mem_normalizer_of_fiber_form (π : Equiv.Perm Plane) (t : Plane → Bit)
    (σ : Equiv.Perm Point) (hσ : ∀ p, σ p = (π p.1, p.2 + t p.1)) :
    σ ∈ Subgroup.normalizer block := by
  apply Subgroup.mem_normalizer_fintype
  intro g hg
  obtain ⟨q, w, rfl⟩ := mem_block_iff.mp hg
  obtain ⟨u', hu'⟩ := map_translation π q.1
  let F (x : Plane) := t (x + q.1) + t x + dot q.2 x + w
  have hsum : (∑ x, F x) = 0 := by
    simp only [F, Finset.sum_add_distrib, sum_dot_zero, sum_constant_zero, add_zero]
    change (∑ x, t (Equiv.addRight q.1 x)) + (∑ x, t x) = 0
    rw [Equiv.sum_comp (Equiv.addRight q.1) t, two_bit_zero]
  obtain ⟨v', w', hF⟩ := affine_of_sum_zero (fun y => F (π.symm y))
    ((π.symm.sum_comp F).trans hsum)
  apply mem_block_iff.mpr
  refine ⟨(u', v'), w', ?_⟩
  apply Equiv.ext
  intro p
  obtain ⟨⟨x, z⟩, rfl⟩ := σ.surjective p
  rw [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, σ.symm_apply_apply, Equiv.Perm.mul_apply,
    hσ, hσ]
  simp only [perm_apply, Prod.mk.injEq]
  refine ⟨(hu' x).symm, ?_⟩
  have hx : t (x + q.1) + t x + dot q.2 x + w = dot v' (π x) + w' := by
    simpa only [π.symm_apply_apply, F] using hF (π x)
  change z + t x + dot v' (π x) + w' = z + dot q.2 x + w + t (x + q.1)
  calc
    _ = z + t x + (dot v' (π x) + w') := by abel
    _ = _ := by
      rw [← hx]
      linear_combination two_bit_zero (t x)

end Erdos1162.ExtraspecialBlock
end M60

section M71
open Equiv

namespace Erdos1162

universe u

theorem orbit_quotient_maps_congr {G : Type*} {U L : Type u} [Group G] [Group U] [Group L]
    (J : Subgroup G) (e : U ≃* L) :
    Nat.card (OrbitQuotientMap J U) = Nat.card (OrbitQuotientMap J L) := by
  rw [card_orbitQuotientMap_eq_fibre, card_orbitQuotientMap_eq_fibre]
  let change {A B : Type u} [Group A] [Group B] (f : A ≃* B) (X : OrbitFibre J A) : OrbitFibre J B := by
    let g := (MulEquiv.refl G).prodCongr f
    refine ⟨X.val.map g.toMonoidHom, ?_, ?_⟩
    · rw [Subgroup.map_map]
      exact X.property.1
    · rw [Subgroup.map_map]
      change X.val.map (f.toMonoidHom.comp (MonoidHom.snd G A)) = ⊤
      rw [← Subgroup.map_map, X.property.2, Subgroup.map_top_of_surjective _ f.surjective]
  apply Nat.card_congr
  have undo {A B : Type u} [Group A] [Group B] (f : A ≃* B) (X : OrbitFibre J A) :
      change f.symm (change f X) = X := by
    apply Subtype.ext
    let a := (MulEquiv.refl G).prodCongr f
    change (X.val.map a.toMonoidHom).map a.symm.toMonoidHom = X.val
    have ha : a.symm.toMonoidHom.comp a.toMonoidHom = MonoidHom.id _ :=
      MonoidHom.ext fun x => a.symm_apply_apply x
    rw [Subgroup.map_map, ha, Subgroup.map_id]
  exact ⟨change e, change e.symm, undo e, undo e.symm⟩

def HasLocalActionIn {n w : ℕ} (A : Finset (Subgroup (Perm (Fin w)))) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U ∈ A, ∃ u, InducesLocalAction H u U

theorem card_compared_local_actions_le {b w v D : ℕ} (A : Finset (Subgroup (Perm (Fin w))))
    (h : ∀ U ∈ A, ∃ L : Subgroup (Perm (Fin v)), ∀ J : Subgroup (Perm (Fin b)),
      Nat.card (OrbitQuotientMap J U) ≤ D * Nat.card (OrbitQuotientMap J L)) :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) // HasLocalActionIn A H} ≤
      (b+w).descFactorial w * (A.card*D) * Nat.card (Subgroup (Perm (Fin (b+v)))) := by
  classical
  let Rows (U : A) := {H : Subgroup (Perm (Fin (b+w))) // ∃ u, InducesLocalAction H u U.val}
  let mark (H : {H : Subgroup (Perm (Fin (b+w))) // HasLocalActionIn A H}) : Σ U : A, Rows U :=
    ⟨⟨H.property.choose,H.property.choose_spec.1⟩, H.val,H.property.choose_spec.2⟩
  have hi : Function.Injective mark := fun _ _ he => Subtype.ext (congrArg (fun s : Σ U : A, Rows U => s.2.val) he)
  apply (Nat.card_le_card_of_injective mark hi).trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : A, (b+w).descFactorial w * (D * Nat.card (Subgroup (Perm (Fin (b+v))))) := by
      apply Finset.sum_le_sum
      intro U _
      obtain ⟨L,hL⟩ := h U.val U.property
      apply (card_subgroups_with_local_action_le_sum b w U.val).trans
      apply Nat.mul_le_mul_left
      apply (Finset.sum_le_sum (fun J _ => hL J)).trans
      rw [← Finset.mul_sum]
      apply Nat.mul_le_mul_left
      have ht := orbitQuotientMap_tail_le b v 0 0 L
      rw [show b+(0+1)*v = b+v by omega] at ht
      simpa using ht
    _ = _ := by simp; ring

end Erdos1162
end M71

section M79
open MulAction
open scoped Pointwise

namespace Erdos1162

structure IsMinimalBlock (A : Type*) {Ω : Type*} [Group A] [MulAction A Ω] (ω₀ : Ω) (B : Set Ω) :
    Prop where

  isBlock : IsBlock A B

  not_isTrivialBlock : ¬IsTrivialBlock B

  mem : ω₀ ∈ B

  eq_of_subset : ∀ ⦃C : Set Ω⦄, IsBlock A C → ¬IsTrivialBlock C → ω₀ ∈ C → C ⊆ B → C = B

variable {A Ω : Type*} [Group A] [MulAction A Ω]

section Stabilizer

variable [IsPretransitive A Ω] {ω₀ : Ω} {B : Set Ω}

theorem subsingleton_iff_stabilizer_eq (hB : IsBlock A B) (hω₀ : ω₀ ∈ B) :
    B.Subsingleton ↔ stabilizer A B = stabilizer A ω₀ := by
  constructor
  · intro h
    rw [h.eq_singleton_of_mem hω₀, stabilizer_singleton]
  · intro h
    rw [← hB.orbit_stabilizer_eq hω₀, h]
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    exact a.2.trans a'.2.symm

theorem eq_univ_iff_stabilizer_eq_top (hB : IsBlock A B) (hω₀ : ω₀ ∈ B) :
    B = Set.univ ↔ stabilizer A B = ⊤ := by
  constructor
  · rintro rfl
    exact stabilizer_univ_eq_top A Ω
  · intro h
    rw [← hB.orbit_stabilizer_eq hω₀, h]
    refine Set.eq_univ_of_forall fun ω => ?_
    obtain ⟨a, rfl⟩ := exists_smul_eq A ω₀ ω
    exact ⟨⟨a, Subgroup.mem_top a⟩, rfl⟩

theorem stabilizer_le_stabilizer_iff {C : Set Ω} (hB : IsBlock A B) (hωB : ω₀ ∈ B)
    (hC : IsBlock A C) (hωC : ω₀ ∈ C) : stabilizer A C ≤ stabilizer A B ↔ C ⊆ B :=
  (block_stabilizerOrderIso A ω₀).le_iff_le (x := ⟨C, hωC, hC⟩) (y := ⟨B, hωB, hB⟩)

theorem isMinimalBlock_iff (hB : IsBlock A B) (hω₀ : ω₀ ∈ B) :
    IsMinimalBlock A ω₀ B ↔ stabilizer A ω₀ ⋖ stabilizer A B ∧ stabilizer A B ≠ ⊤ := by
  have hle : stabilizer A ω₀ ≤ stabilizer A B := hB.stabilizer_le hω₀
  constructor
  · intro hmin
    have hnt := hmin.not_isTrivialBlock
    rw [IsTrivialBlock, not_or, subsingleton_iff_stabilizer_eq hB hω₀,
      eq_univ_iff_stabilizer_eq_top hB hω₀] at hnt
    refine ⟨⟨lt_of_le_of_ne hle (Ne.symm hnt.1), fun H h₁ h₂ => ?_⟩, hnt.2⟩
    have hC := IsBlock.of_orbit h₁.le
    have hωC : ω₀ ∈ orbit H ω₀ := mem_orbit_self ω₀
    have hstab : stabilizer A (orbit H ω₀) = H := stabilizer_orbit_eq h₁.le
    have hCB : orbit H ω₀ ⊆ B := by
      rw [← stabilizer_le_stabilizer_iff hB hω₀ hC hωC, hstab]
      exact h₂.le
    have hCnt : ¬IsTrivialBlock (orbit H ω₀) := by
      rw [IsTrivialBlock, not_or, subsingleton_iff_stabilizer_eq hC hωC,
        eq_univ_iff_stabilizer_eq_top hC hωC, hstab]
      exact ⟨h₁.ne', (h₂.trans_le le_top).ne⟩
    have hCeq := hmin.eq_of_subset hC hCnt hωC hCB
    rw [hCeq] at hstab
    exact h₂.ne hstab.symm
  · rintro ⟨hcov, htop⟩
    refine ⟨hB, ?_, hω₀, fun C hC hCnt hωC hCB => ?_⟩
    · rw [IsTrivialBlock, not_or, subsingleton_iff_stabilizer_eq hB hω₀,
        eq_univ_iff_stabilizer_eq_top hB hω₀]
      exact ⟨hcov.lt.ne', htop⟩
    · rw [IsTrivialBlock, not_or, subsingleton_iff_stabilizer_eq hC hωC] at hCnt
      have hCle : stabilizer A C ≤ stabilizer A B :=
        (stabilizer_le_stabilizer_iff hB hω₀ hC hωC).mpr hCB
      have hlt : stabilizer A ω₀ < stabilizer A C :=
        lt_of_le_of_ne (hC.stabilizer_le hωC) (Ne.symm hCnt.1)
      have hCB' : stabilizer A C = stabilizer A B :=
        by_contra fun hne => hcov.2 hlt (lt_of_le_of_ne hCle hne)
      rw [← hC.orbit_stabilizer_eq hωC, ← hB.orbit_stabilizer_eq hω₀, hCB']

theorem isMinimalBlock_orbit {H : Subgroup A} (hH : stabilizer A ω₀ ⋖ H) (hH' : H ≠ ⊤) :
    IsMinimalBlock A ω₀ (orbit H ω₀) := by
  rw [isMinimalBlock_iff (IsBlock.of_orbit hH.le) (mem_orbit_self ω₀), stabilizer_orbit_eq hH.le]
  exact ⟨hH, hH'⟩

end Stabilizer

theorem card_blockSystem_orbit {ω₀ : Ω} {H : Subgroup A} (hH : stabilizer A ω₀ ≤ H) :
    Nat.card (blockSystem A (orbit H ω₀)) = H.index := by
  rw [card_blockSystem, stabilizer_orbit_eq hH]

theorem exists_isMinimalBlock [Finite Ω] [IsPretransitive A Ω] (hA : ¬IsPreprimitive A Ω)
    (ω₀ : Ω) : ∃ B, IsMinimalBlock A ω₀ B := by
  have h : {B : Set Ω | IsBlock A B ∧ ¬IsTrivialBlock B ∧ ω₀ ∈ B}.Nonempty := by
    by_contra! h
    refine hA (IsPreprimitive.of_isTrivialBlock_base ω₀ fun {B} hω hB => ?_)
    by_contra ht
    exact h.subset ⟨hB, ht, hω⟩
  obtain ⟨B, ⟨hB, ht, hω⟩, hmin⟩ := wellFounded_lt.has_min _ h
  exact ⟨B, hB, ht, hω, fun C hC hCt hCω hCB =>
    by_contra fun hne => hmin C ⟨hC, hCt, hCω⟩ (lt_of_le_of_ne hCB hne)⟩

theorem exists_covBy_stabilizer [Finite Ω] [IsPretransitive A Ω] (hA : ¬IsPreprimitive A Ω)
    (ω₀ : Ω) : ∃ H : Subgroup A, stabilizer A ω₀ ⋖ H ∧ H ≠ ⊤ := by
  obtain ⟨B, hB⟩ := exists_isMinimalBlock hA ω₀
  exact ⟨stabilizer A B, (isMinimalBlock_iff hB.isBlock hB.mem).mp hB⟩

namespace IsMinimalBlock

variable {ω₀ : Ω} {B : Set Ω} (hB : IsMinimalBlock A ω₀ B)
include hB

theorem nonempty : B.Nonempty :=
  ⟨ω₀, hB.mem⟩

theorem nontrivial : B.Nontrivial :=
  Set.not_subsingleton_iff.mp fun h => hB.not_isTrivialBlock (Or.inl h)

theorem ne_univ : B ≠ Set.univ :=
  fun h => hB.not_isTrivialBlock (Or.inr h)

noncomputable abbrev canonicalLabelling [IsPretransitive A Ω] :
    LabelledBlockSystem A Ω (blockSystem A B) :=
  Erdos1162.canonicalLabelling hB.isBlock hB.nonempty

theorem isPreprimitive_stabilizer [IsPretransitive A Ω] : IsPreprimitive (stabilizer A B) B := by
  have := isPretransitive_stabilizer_of_isBlock hB.isBlock
  refine IsPreprimitive.of_isTrivialBlock_base ⟨ω₀, hB.mem⟩ fun {C'} hω hC' => ?_
  have hC : IsBlock A (Subtype.val '' C') := by
    rw [isBlock_iff_smul_eq_of_mem]
    rintro a _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have ha : a ∈ stabilizer A B := hB.isBlock.smul_eq_of_mem x.2 (hxy ▸ y.2)
    have hy' : y = (⟨a, ha⟩ : stabilizer A B) • x := Subtype.ext hxy
    have hC'a : (⟨a, ha⟩ : stabilizer A B) • C' = C' := hC'.smul_eq_of_mem hx (hy' ▸ hy)
    calc a • Subtype.val '' C' = Subtype.val '' ((⟨a, ha⟩ : stabilizer A B) • C') := by
          rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
          rfl
      _ = Subtype.val '' C' := by rw [hC'a]
  have hCB : Subtype.val '' C' ⊆ B := Subtype.coe_image_subset B C'
  by_cases hCt : IsTrivialBlock (Subtype.val '' C')
  · rcases hCt with hCt | hCt
    · exact Or.inl (Subtype.val_injective.subsingleton_image_iff.mp hCt)
    · exact absurd (Set.eq_univ_of_univ_subset (hCt ▸ hCB)) hB.ne_univ
  · have hCeq := hB.eq_of_subset hC hCt ⟨_, hω, rfl⟩ hCB
    right
    apply Set.image_injective.mpr Subtype.val_injective
    rw [hCeq, Set.image_univ, Subtype.range_coe]

theorem isPreprimitive_inducedGroup [IsPretransitive A Ω] :
    IsPreprimitive (inducedGroup (stabilizer A B) B) B :=
  isPreprimitive_inducedGroup_iff.mpr hB.isPreprimitive_stabilizer

theorem isPreprimitive_inducedGroup_canonicalLabelling [IsPretransitive A Ω] :
    IsPreprimitive (inducedGroup (stabilizer A hB.canonicalLabelling.baseBlock)
      hB.canonicalLabelling.baseBlock) hB.canonicalLabelling.baseBlock :=
  hB.isPreprimitive_inducedGroup

theorem card_mul_card_blockSystem [IsPretransitive A Ω] :
    Nat.card B * Nat.card (blockSystem A B) = Nat.card Ω :=
  Erdos1162.card_mul_card_blockSystem hB.isBlock hB.nonempty

variable [Finite Ω]

theorem two_le_card : 2 ≤ Nat.card B := by
  rw [Nat.card_coe_set_eq]
  exact Set.one_lt_ncard_iff_nontrivial.mpr hB.nontrivial

theorem card_lt_card : Nat.card B < Nat.card Ω := by
  rw [Nat.card_coe_set_eq]
  exact Set.ncard_lt_card hB.ne_univ

theorem two_le_card_blockSystem [IsPretransitive A Ω] : 2 ≤ Nat.card (blockSystem A B) := by
  by_contra! h
  have h₁ := hB.card_lt_card
  rw [← hB.card_mul_card_blockSystem] at h₁
  have h₂ : Nat.card B * Nat.card (blockSystem A B) ≤ Nat.card B * 1 :=
    Nat.mul_le_mul_left _ (Nat.le_of_lt_succ h)
  omega

theorem card_blockSystem_lt_card [IsPretransitive A Ω] :
    Nat.card (blockSystem A B) < Nat.card Ω := by
  rw [← hB.card_mul_card_blockSystem]
  have h₁ := hB.two_le_card
  have h₂ := hB.two_le_card_blockSystem
  calc Nat.card (blockSystem A B) < 2 * Nat.card (blockSystem A B) := by omega
    _ ≤ Nat.card B * Nat.card (blockSystem A B) := Nat.mul_le_mul_right _ h₁

end IsMinimalBlock

end Erdos1162
end M79

section M90
namespace Erdos1162

open Equiv MulAction

universe v w

section InducedGroup

variable {G Y : Type*} [Group G] [MulAction G Y]

theorem toInducedGroup_injective [FaithfulSMul G Y] : Function.Injective (toInducedGroup G Y) :=
  fun _ _ h => FaithfulSMul.eq_of_smul_eq_smul fun y =>
    congrArg (fun σ : inducedGroup G Y => (σ : Perm Y) y) h

end InducedGroup

namespace CyclicBlockCoordinates

variable {X I : Type*} {U : Subgroup (Perm X)} {p : ℕ} [Fact p.Prime] [Finite I]
  (C : CyclicBlockCoordinates U p I)

theorem card_map_blockKernel_le (hI : 1 < Nat.card I) (hπ : IsPretransitive C.blockPerm.range I)
    (hπp : IsPGroup p C.blockPerm.range) {A : Type*} [Group A] [IsMulCommutative A]
    (φ : U →* A) : Nat.card (C.blockKernel.map φ) ≤ p ^ (Nat.card I / p) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite C.blockKernel := Finite.of_injective _ C.displacementVector_injective

  obtain ⟨z, hz, hzp⟩ := exists_central_orderOf_eq_of_isPGroup hI hπ hπp
  obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp z.2

  let τ : C.blockKernel →* C.blockKernel :=
    { toFun := fun k => MulAut.conjNormal g k * k⁻¹
      map_one' := by simp
      map_mul' := fun k l => by
        simp only [map_mul, mul_inv_rev, mul_assoc]
        congr 1
        exact (mul_assoc _ _ _).symm.trans (mul_comm' _ _) }

  have hτφ : τ.range ≤ (φ.comp C.blockKernel.subtype).ker := by
    rintro _ ⟨k, rfl⟩
    rw [MonoidHom.mem_ker]
    show φ ((MulAut.conjNormal g k * k⁻¹ : C.blockKernel) : U) = 1
    rw [Subgroup.coe_mul, MulAut.conjNormal_apply, Subgroup.coe_inv, map_mul, map_mul, map_mul,
      map_inv, map_inv, mul_comm' (φ g)]
    group
  have hτ := Subgroup.card_ker_mul_card_range τ
  have hφK := Subgroup.card_ker_mul_card_range (φ.comp C.blockKernel.subtype)
  rw [MonoidHom.range_comp, Subgroup.range_subtype] at hφK
  have hmap : Nat.card (C.blockKernel.map φ) ≤ Nat.card τ.ker := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := (φ.comp C.blockKernel.subtype).ker))
    calc _ = Nat.card τ.ker * Nat.card τ.range := by rw [hφK, hτ]
      _ ≤ Nat.card τ.ker * Nat.card (φ.comp C.blockKernel.subtype).ker :=
        Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hτφ)
      _ = _ := mul_comm _ _

  have hfix (k : C.blockKernel) (hk : k ∈ τ.ker) (n : ℤ) (i : I) :
      C.displacement k (((z : Perm I) ^ n) i) = C.displacement k i := by
    have hconj : g * (k : U) * g⁻¹ = k := by
      have h := congrArg Subtype.val (mul_inv_eq_one.mp (MonoidHom.mem_ker.mp hk))
      rwa [MulAut.conjNormal_apply] at h
    have h₁ (i : I) : C.displacement k ((z : Perm I)⁻¹ i) = C.displacement k i := by
      rw [← hg, ← C.displacement_conj g k.2 i, hconj]
    have h₂ (i : I) : C.displacement k ((z : Perm I) i) = C.displacement k i := by
      simpa using (h₁ ((z : Perm I) i)).symm
    induction n using Int.induction_on generalizing i with
    | zero => rw [zpow_zero, Perm.one_apply]
    | succ n ih => rw [zpow_add_one, Perm.mul_apply, ih, h₂]
    | pred n ih => rw [zpow_sub_one, Perm.mul_apply, ih, h₁]

  let Q := orbitRel.Quotient (Subgroup.zpowers (z : Perm I)) I
  have hQ : Nat.card I = p * Nat.card Q :=
    (ofCenter (U := C.blockPerm.range) hπ hz hzp Quotient.out Quotient.out_eq').card_eq
  have hinj : Function.Injective fun k : τ.ker =>
      fun q : Q => C.displacement (k : C.blockKernel) q.out := by
    intro k l hkl
    have hδ : C.displacement (k : C.blockKernel) = C.displacement (l : C.blockKernel) := by
      funext i
      obtain ⟨n, hn⟩ := mem_orbit_zpowers_iff.mp
        (Quotient.eq''.mp (Quotient.out_eq' (Quotient.mk'' i : Q)))
      have h := congrFun hkl (Quotient.mk'' i)
      dsimp only at h
      rwa [← hn, hfix _ k.2, hfix _ l.2] at h
    apply Subtype.ext
    apply C.displacementVector_injective
    rw [displacementVector_apply, displacementVector_apply, hδ]
  calc Nat.card (C.blockKernel.map φ) ≤ Nat.card τ.ker := hmap
    _ ≤ Nat.card (Q → ZMod p) := Nat.card_le_card_of_injective _ hinj
    _ = p ^ (Nat.card I / p) := by
      rw [Nat.card_fun, Nat.card_zmod, hQ, Nat.mul_div_cancel_left _ hp.pos]

end CyclicBlockCoordinates

private theorem card_le_pow_aux {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ∀ (Y G : Type v) [Finite Y] [Group G] [MulAction G Y] [FaithfulSMul G Y], Nat.card Y = n →
      IsPGroup p G → ∀ (A : Type w) [Group A] [IsMulCommutative A] (φ : G →* A),
        Function.Surjective φ → Nat.card A ≤ p ^ (n / p) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Y G _ _ _ _ hn hG A _ _ φ hφ
  subst hn
  by_cases htr : IsPretransitive G Y
  swap
  · 
    obtain ⟨Y₁, hY₁, hY₂⟩ := exists_subMulAction_of_not_isPretransitive htr
    obtain ⟨χ, hχ, -⟩ :=
      exists_surjective_comp_eq_mk'_comp (toInducedGroup G Y₁) toInducedGroup_surjective φ hφ
    have hK : Nat.card ((restrictionKernel G Y₁).map φ) ≤ p ^ (Nat.card ↥Y₁ᶜ / p) :=
      ih _ (card_compl_lt_card_of_nonempty Y₁) ↥Y₁ᶜ (restrictionKernel G Y₁) rfl
        (hG.to_subgroup _) _ (φ.subgroupMap _) (φ.subgroupMap_surjective _)
    have hQ : Nat.card (A ⧸ (restrictionKernel G Y₁).map φ) ≤ p ^ (Nat.card Y₁ / p) :=
      ih _ (card_lt_card_of_nonempty_compl Y₁) Y₁ (inducedGroup G Y₁) rfl
        (hG.of_surjective _ toInducedGroup_surjective) _ χ hχ
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ((restrictionKernel G Y₁).map φ)]
    calc _ ≤ p ^ (Nat.card Y₁ / p) * p ^ (Nat.card ↥Y₁ᶜ / p) := Nat.mul_le_mul hQ hK
      _ = p ^ (Nat.card Y₁ / p + Nat.card ↥Y₁ᶜ / p) := (pow_add _ _ _).symm
      _ ≤ p ^ (Nat.card Y / p) := Nat.pow_le_pow_right hp.pos (by
        rw [← card_add_card_compl Y₁]
        exact Nat.div_add_div_le_add_div)
  by_cases hY : Nat.card Y ≤ 1
  · 
    have : Subsingleton Y := Finite.card_le_one_iff_subsingleton.mp hY
    have : Subsingleton G :=
      ⟨fun g g' => FaithfulSMul.eq_of_smul_eq_smul (α := Y) fun y => Subsingleton.elim _ _⟩
    have : Subsingleton A := hφ.subsingleton
    rw [Nat.card_of_subsingleton (1 : A)]
    exact Nat.one_le_pow _ _ hp.pos

  rw [not_le] at hY
  let e : G ≃* inducedGroup G Y :=
    MulEquiv.ofBijective _ ⟨toInducedGroup_injective, toInducedGroup_surjective⟩
  let φU : inducedGroup G Y →* A := φ.comp e.symm.toMonoidHom
  have hφU : Function.Surjective φU := hφ.comp e.symm.surjective
  have hU : IsPGroup p (inducedGroup G Y) := hG.of_surjective _ toInducedGroup_surjective

  obtain ⟨J, _, hJ⟩ : ∃ J : Type v, Finite J ∧ Nat.card J = Nat.card Y / p :=
    ⟨ULift (Fin (Nat.card Y / p)), inferInstance, by rw [Nat.card_ulift, Nat.card_fin]⟩
  obtain ⟨C, hCt, hCp⟩ := exists_cyclicBlockCoordinates_of_isPGroup hY inferInstance hU J hJ
  have hYJ : Nat.card Y = p * Nat.card J := C.card_eq
  have hJ0 : 0 < Nat.card J := Nat.pos_of_ne_zero fun h => by
    rw [hYJ, h, mul_zero] at hY
    omega
  have hJY : Nat.card J < Nat.card Y := by
    rw [hYJ]
    exact lt_mul_of_one_lt_left hJ0 hp.one_lt

  obtain ⟨χ, hχ, -⟩ := exists_surjective_comp_eq_mk'_comp C.blockPerm.rangeRestrict
    C.blockPerm.rangeRestrict_surjective φU hφU
  have hQ : Nat.card (A ⧸ C.blockPerm.rangeRestrict.ker.map φU) ≤ p ^ (Nat.card J / p) :=
    ih _ hJY J C.blockPerm.range rfl hCp _ χ hχ
  have hK : Nat.card (C.blockPerm.rangeRestrict.ker.map φU) ≤
      p ^ (Nat.card J - Nat.card J / p) := by
    rw [MonoidHom.ker_rangeRestrict]
    rcases (show Nat.card J = 1 ∨ 1 < Nat.card J by omega) with hJ | hJ
    · 
      calc Nat.card (C.blockKernel.map φU) ≤ Nat.card C.blockKernel :=
            Nat.card_le_card_of_surjective _ (φU.subgroupMap_surjective _)
        _ ≤ p ^ Nat.card J := C.card_blockKernel_le
        _ = p ^ (Nat.card J - Nat.card J / p) := by rw [hJ, Nat.div_eq_of_lt hp.one_lt]
    · calc Nat.card (C.blockKernel.map φU) ≤ p ^ (Nat.card J / p) :=
            C.card_map_blockKernel_le hJ hCt hCp φU
        _ ≤ p ^ (Nat.card J - Nat.card J / p) := Nat.pow_le_pow_right hp.pos (by
          have h₁ := Nat.div_mul_le_self (Nat.card J) p
          have h₂ := Nat.mul_le_mul_left (Nat.card J / p) hp.two_le
          omega)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (C.blockPerm.rangeRestrict.ker.map φU),
    hYJ, Nat.mul_div_cancel_left _ hp.pos]
  calc _ ≤ p ^ (Nat.card J / p) * p ^ (Nat.card J - Nat.card J / p) := Nat.mul_le_mul hQ hK
    _ = p ^ Nat.card J := by rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self _ _)]

theorem card_le_pow_of_isPGroup_of_surjective {p : ℕ} [Fact p.Prime] {G Y A : Type*} [Group G]
    [MulAction G Y] [Finite Y] [FaithfulSMul G Y] (hG : IsPGroup p G) [Group A]
    [IsMulCommutative A] (φ : G →* A) (hφ : Function.Surjective φ) :
    Nat.card A ≤ p ^ (Nat.card Y / p) :=
  let e : G ≃* inducedGroup G Y :=
    MulEquiv.ofBijective _ ⟨toInducedGroup_injective, toInducedGroup_surjective⟩
  card_le_pow_aux _ Y (inducedGroup G Y) rfl (hG.of_surjective _ toInducedGroup_surjective) A
    (φ.comp e.symm.toMonoidHom) (hφ.comp e.symm.surjective)

theorem card_abelianization_le_pow_of_isPGroup {p : ℕ} [Fact p.Prime] {G Y : Type*} [Group G]
    [MulAction G Y] [Finite Y] [FaithfulSMul G Y] (hG : IsPGroup p G) :
    Nat.card (Group.Abelianization G) ≤ p ^ (Nat.card Y / p) :=
  card_le_pow_of_isPGroup_of_surjective hG Group.Abelianization.of QuotientGroup.mk_surjective

theorem card_le_pow_of_surjective_of_isPGroup {p : ℕ} [Fact p.Prime] {G Y A : Type*} [Group G]
    [MulAction G Y] [Finite Y] [FaithfulSMul G Y] [Group A] [IsMulCommutative A] (φ : G →* A)
    (hφ : Function.Surjective φ) (hA : IsPGroup p A) : Nat.card A ≤ p ^ (Nat.card Y / p) := by
  have : Finite G := Finite.of_injective _ (toInducedGroup_injective (G := G) (Y := Y))
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  exact card_le_pow_of_isPGroup_of_surjective P.isPGroup' (φ.comp (P : Subgroup G).subtype)
    (surjective_comp_subtype_sylow hA P hφ)

end Erdos1162
end M90

section M95
namespace Erdos1162

open MulAction Subgroup

variable {G Y : Type*} [Group G] [MulAction G Y]

theorem faithfulSMul_quotient_stabilizer [FaithfulSMul G Y] [IsPretransitive G Y] (y : Y) :
    FaithfulSMul G (G ⧸ stabilizer G y) := by
  refine ⟨fun {g₁ g₂} h => eq_of_smul_eq_smul (α := Y) fun z => ?_⟩
  obtain ⟨x, rfl⟩ := exists_smul_eq G y z
  have hx := congrArg (ofQuotientStabilizer G y) (h (QuotientGroup.mk x))
  rwa [ofQuotientStabilizer_smul, ofQuotientStabilizer_smul, ofQuotientStabilizer_mk] at hx

theorem exists_faithfulSMul_quotient_card_eq [FaithfulSMul G Y] [IsPretransitive G Y]
    [Nonempty Y] : ∃ H : Subgroup G, FaithfulSMul G (G ⧸ H) ∧ Nat.card (G ⧸ H) = Nat.card Y := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact ⟨stabilizer G y, faithfulSMul_quotient_stabilizer y,
    by rw [← index_eq_card, index_stabilizer_of_transitive]⟩

theorem exists_faithfulSMul_quotient_of_mulEquiv_prod {A B : Type*} [Group A] [Group B]
    [FaithfulSMul G Y] [IsPretransitive G Y] [Nonempty Y] (e : G ≃* A × B)
    (hAB : (Nat.card A).Coprime (Nat.card B)) :
    ∃ (HA : Subgroup A) (HB : Subgroup B), FaithfulSMul A (A ⧸ HA) ∧
      FaithfulSMul B (B ⧸ HB) ∧ Nat.card (A ⧸ HA) * Nat.card (B ⧸ HB) = Nat.card Y := by

  let : MulAction (A × B) Y := MulAction.compHom Y e.symm.toMonoidHom
  have : FaithfulSMul (A × B) Y :=
    ⟨fun {x₁ x₂} h => e.symm.injective (eq_of_smul_eq_smul (M := G) (α := Y) h)⟩
  have : IsPretransitive (A × B) Y :=
    isPretransitive_compHom (f := e.symm.toMonoidHom) e.symm.surjective
  obtain ⟨y⟩ := ‹Nonempty Y›
  refine ⟨(stabilizer (A × B) y).map (MonoidHom.fst A B),
    (stabilizer (A × B) y).map (MonoidHom.snd A B),
    faithfulSMul_quotient_map_fst_of_coprime hAB y,
    faithfulSMul_quotient_map_snd_of_coprime hAB y, ?_⟩
  rw [← index_eq_card, ← index_eq_card]
  exact index_mul_index_eq_card_of_coprime hAB y

variable (G) in

theorem isPGroup_or_exists_mulEquiv_prod [Finite G] [Group.IsNilpotent G] [Nontrivial G] :
    (∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ IsPGroup p G) ∨
      ∃ P O : Subgroup G, Nontrivial P ∧ Nontrivial O ∧ (Nat.card P).Coprime (Nat.card O) ∧
        Nonempty (G ≃* P × O) := by
  obtain ⟨p, hp, hpG⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := G)).ne'
  have : Fact p.Prime := ⟨hp⟩

  obtain ⟨P, O, hP, hOp, hPO, ⟨e⟩⟩ : ∃ P O : Subgroup G, IsPGroup p P ∧
      (Nat.card O).Coprime p ∧ (Nat.card P).Coprime (Nat.card O) ∧ Nonempty (G ≃* P × O) :=
    ⟨primePart G p, primeComplPart G p, isPGroup_primePart G p, coprime_card_primeComplPart G p,
      coprime_card_primePart_card_primeComplPart G p, ⟨(primePartProdEquiv G p).symm⟩⟩
  have hcard : Nat.card G = Nat.card P * Nat.card O := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod]
  have hO0 : 0 < Nat.card O := Nat.card_pos
  by_cases hO : Nat.card O = 1
  · 
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
    exact Or.inl ⟨p, hp, hpG, IsPGroup.of_card (n := k) (by rw [hcard, hO, mul_one, hk])⟩
  · 
    rw [hcard] at hpG
    have hpP : p ∣ Nat.card P := hOp.symm.dvd_of_dvd_mul_right hpG
    refine Or.inr ⟨P, O, ?_, ?_, hPO, ⟨e⟩⟩
    · exact Finite.one_lt_card_iff_nontrivial.mp
        (hp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hpP))
    · exact Finite.one_lt_card_iff_nontrivial.mp (by omega)

end Erdos1162
end M95

noncomputable section M99
open scoped Classical
namespace Erdos1162
universe u
local instance normalOfCoordinateLabel {G : Type*} [Group G] (N : {K : Subgroup G // K.Normal}) : N.val.Normal := N.property

theorem subdirect_simple_power {F S I : Type u} [Group F] [Finite F]
    [Group S] [IsSimpleGroup S] [Finite I]
    (hcenter : ∀ x : S, (∀ y : S, x*y = y*x) → x = 1)
    (p : I → F →* S) (hinj : Function.Injective (fun x i => p i x))
    (hfull : ∀ i, Function.Surjective (p i) ∨ ∀ x, p i x = 1) :
    ∃ n : ℕ, Nonempty (F ≃* (Fin n → S)) := by
  classical
  let : Fintype {K : Subgroup F // K.Normal} := Fintype.ofFinite _
  let s : Finset {K : Subgroup F // K.Normal} := Finset.univ.filter
    fun K => ∃ i, Function.Surjective (p i) ∧ (p i).ker = K.val
  have hs (K : {K : Subgroup F // K.Normal}) (hK : K ∈ s) :
      Nonempty ((F ⧸ K.val) ≃* S) := by
    obtain ⟨i,hi,he⟩ := (Finset.mem_filter.mp hK).2
    rcases K with ⟨K,hK⟩
    change (p i).ker = K at he
    subst K
    exact ⟨QuotientGroup.quotientKerEquivOfSurjective (p i) hi⟩
  have hsimple : ∀ K ∈ s, IsSimpleGroup (F ⧸ K.val) :=
    fun K hK => (hs K hK).some.isSimpleGroup
  have hZ : ∀ K ∈ s, IsCenterless (F ⧸ K.val) := by
    intro K hK
    refine isCenterless_iff.mpr fun x hx => ?_
    let f := (hs K hK).some
    apply f.injective
    rw [map_one]
    apply hcenter
    intro y
    obtain ⟨z,rfl⟩ := f.surjective y
    rw [← map_mul,← map_mul,(hx z).eq]
  let ρ : F →* ((K : s) → F ⧸ K.val.val) :=
    MonoidHom.pi fun K : s => QuotientGroup.mk' K.val.val
  have : ∀ K : s, IsSimpleGroup (F ⧸ K.val.val) := fun K => hsimple K.val K.property
  have : ∀ K : s, IsCenterless (F ⧸ K.val.val) := fun K => hZ K.val K.property
  have hρsurj : Function.Surjective ρ :=
    pi_mk'_surjective (K := fun K : s => K.val.val) fun _ _ h => Subtype.ext (Subtype.ext h)
  have hρinj : Function.Injective ρ := by
    apply ρ.ker_eq_bot_iff.mp
    apply le_antisymm _ bot_le
    intro x hx
    apply hinj
    funext i
    change p i x = p i 1
    rw [map_one]
    rcases hfull i with hi | htriv
    · let K : {N : Subgroup F // N.Normal} := ⟨(p i).ker,inferInstance⟩
      have hK : K ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,rfl⟩
      have h := congrFun (show ρ x = 1 from hx) ⟨K,hK⟩
      exact (QuotientGroup.eq_one_iff x).mp (show (x : F ⧸ (p i).ker) = 1 from h)
    · exact htriv x
  exact ⟨Fintype.card s,⟨((MulEquiv.ofBijective ρ ⟨hρinj,hρsurj⟩).trans
    (MulEquiv.piCongrRight fun K => (hs K.val K.property).some)).trans
    (MulEquiv.arrowCongr (Fintype.equivFin s) (MulEquiv.refl S))⟩⟩

end Erdos1162

namespace Erdos1162
open WreathProduct
theorem compression_kernel_simple_power {A P T Q I : Type} [Group A] [Finite A]
    [Group P] [Group T] [Group Q] [MulAction Q I] [Finite I]
    (ρ : A →* WreathProduct P Q I) (hρ : Function.Injective ρ)
    (hf : WreathProduct.SurjectiveOnBlockStabilizers ρ) (φ : P →* T)
    (D : DirectPowerDecomposition φ.ker) :
    ∃ n : ℕ, Nonempty (((WreathProduct.map φ).comp ρ).ker ≃* (Fin n → D.T)) := by
  classical
  let f := WreathProduct.kernelCoordinate ρ φ
  let e (j : Fin D.n) : φ.ker →* D.T :=
    (Pi.evalMonoidHom _ j).comp D.equiv.toMonoidHom
  have he (j) : Function.Surjective (e j) := fun s =>
    ⟨D.equiv.symm (fun _ => s),by simp [e]⟩
  let p (ij : I × Fin D.n) := (e ij.2).comp (f ij.1)
  apply subdirect_simple_power (isCenterless_iff.mp D.isCenterless) p
  · intro x y h
    apply WreathProduct.pi_kernelCoordinate_injective hρ φ
    funext i
    apply D.equiv.injective
    funext j
    exact congrFun h (i,j)
  · intro ⟨i,j⟩
    have hnormal : (p (i,j)).range.Normal := by
      change ((e j).comp (f i)).range.Normal
      rw [MonoidHom.range_comp]
      exact Subgroup.Normal.map (hf.normal_range_kernelCoordinate φ i) _ (he j)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (p (i,j)).range with h | h
    · right
      intro x
      exact Subgroup.mem_bot.mp (h ▸ (show p (i,j) x ∈ (p (i,j)).range from ⟨x,rfl⟩))
    · exact Or.inl (MonoidHom.range_eq_top.mp h)
end Erdos1162

namespace Erdos1162
open Equiv MulAction WreathProduct LabelledBlockSystem
open scoped Pointwise
theorem stabilizer_quotient_cover {P X : Type} [Group P] [Finite X]
    [MulAction P X] [FaithfulSMul P X] (M : Subgroup P) [M.Normal]
    [IsPretransitive M X] (x : X) :
    ∃ C : Subgroup (Perm (Fin (Nat.card X - 1))),
      ∃ f : C →* P ⧸ M, Function.Surjective f := by
  classical
  let H := stabilizer P x
  let Y := SubMulAction.ofStabilizer P x
  let : FaithfulSMul H Y := by
    constructor
    intro a b h
    apply Subtype.ext
    apply eq_of_smul_eq_smul (α := X)
    intro z
    by_cases hz : z=x
    · subst z
      exact a.property.trans b.property.symm
    · exact congrArg Subtype.val (h ⟨z,hz⟩)
  let e := Finite.equivFinOfCardEq (SubMulAction.nat_card_ofStabilizer_eq P x)
  let j := e.permCongrHom.toMonoidHom.comp (toPermHom H Y)
  have hj : Function.Injective j := e.permCongrHom.injective.comp toPerm_injective
  let q := (QuotientGroup.mk' M).comp H.subtype
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective M y
    obtain ⟨m,hm⟩ := exists_smul_eq M (g • x) x
    have ht : (m : P) * g ∈ H := by
      change ((m : P) * g) • x = x
      rw [mul_smul]
      exact hm
    refine ⟨⟨_,ht⟩,?_⟩
    change QuotientGroup.mk' M ((m : P)*g) = _
    have hm1 : QuotientGroup.mk' M (m : P) = 1 := (QuotientGroup.eq_one_iff _).mpr m.property
    rw [map_mul,hm1,one_mul]
  exact ⟨j.range,q.comp (MonoidHom.ofInjective hj).symm.toMonoidHom,
    hq.comp (MonoidHom.ofInjective hj).symm.surjective⟩

private theorem cover_pullback {W Z T V : Type} [Group W] [Group Z] [Group T] [Group V]
    (p : W →* Z) (hp : Function.Surjective p) (i : T →* Z) (hi : Function.Injective i)
    (e : W →* V) (he : Function.Injective e) :
    ∃ C : Subgroup V, ∃ f : C →* T, Function.Surjective f := by
  let A := i.range.comap p
  let q := (p.comp A.subtype).codRestrict i.range (fun a => a.property)
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨w,hw⟩ := hp z.val
    exact ⟨⟨w,show p w ∈ i.range from hw ▸ z.property⟩,Subtype.ext hw⟩
  let j := e.comp A.subtype
  have hj : Function.Injective j := he.comp Subtype.val_injective
  let t := (MonoidHom.ofInjective hi).symm
  let s := (MonoidHom.ofInjective hj).symm
  exact ⟨j.range,t.toMonoidHom.comp (q.comp s.toMonoidHom),
    t.surjective.comp (hq.comp s.surjective)⟩

theorem original_block_quotient_cover {v : ℕ} {X : Type} [Finite X]
    (U : Subgroup (Perm (Fin (v+2)))) [MulAction U X] [IsPretransitive U X]
    (b : Fin (v+2) → X) (hb : ∀ (a : U) y, b (a • y) = a • b y) (x₀ : X)
    (hr : 2 ≤ Nat.card (b ⁻¹' {x₀})) (hs : 2 ≤ Nat.card X)
    (S : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))) [S.Normal]
    [IsPretransitive S (b ⁻¹' {x₀})]
    (D : DirectPowerDecomposition S) :
    ∃ (E : Subgroup U) (_ : E.Normal), (∃ n, Nonempty (E ≃* (Fin n → D.T))) ∧
      ∃ C : Subgroup (Perm (Fin v)), ∃ f : C →* U ⧸ E, Function.Surjective f := by
  classical
  let d := Nat.card (b ⁻¹' {x₀}) - 1
  obtain ⟨P,p,hp⟩ := stabilizer_quotient_cover S (Classical.choice (Nat.card_pos_iff.mp (zero_lt_two.trans_le hr)).1)
  have hu : 0 < d := Nat.sub_pos_of_lt hr
  let : Fintype X := Fintype.ofFinite _
  let : Nonempty X := ⟨x₀⟩
  let φ := QuotientGroup.mk' S
  let L := ofBlockMap ⟨b, hb⟩ x₀
  obtain ⟨g⟩ : Nonempty (Transversal U L.baseLabel) := inferInstance
  let ρ := L.imprimitiveEmbedding g
  have hρ := L.imprimitiveEmbedding_injective g
  have hfull := L.surjectiveOnBlockStabilizers_imprimitiveEmbedding g
  let E := ((WreathProduct.map φ).comp ρ).ker
  have heq : φ.ker = S := QuotientGroup.ker_mk' S
  let K : DirectPowerDecomposition φ.ker :=
    { T := D.T, n := D.n, n_pos := D.n_pos, equiv := (MulEquiv.subgroupCongr heq).trans D.equiv }
  refine ⟨E,inferInstance,compression_kernel_simple_power ρ hρ hfull φ K,?_⟩
  let π := WreathProduct.map (Q := inducedGroup U X) (I := X) p
  have hπ : Function.Surjective π := by
    intro z
    choose t ht using fun i => hp (z.left i)
    refine ⟨⟨t,z.right⟩,?_⟩
    ext i <;> first | exact ht i | rfl
  have hprod : Nat.card (b ⁻¹' {x₀}) * Nat.card X = v+2 := by
    have h := Nat.card_congr (L.pointEquiv g)
    rw [Nat.card_prod,Nat.card_fin] at h
    exact h
  have hdeg : d*Fintype.card X ≤ v := by
    rw [← Nat.card_eq_fintype_card]
    have h : d+1 = Nat.card (b ⁻¹' {x₀}) := Nat.sub_add_cancel (one_le_two.trans hr)
    rw [← h,Nat.add_mul,one_mul] at hprod
    omega
  let a := toPermOfNumbering P (inducedGroup U X) d (Fintype.equivFin X)
  let e := Perm.viaEmbeddingHom (Fin.castLEEmb hdeg)
  exact cover_pullback π hπ (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ))
    (QuotientGroup.kerLift_injective ((WreathProduct.map φ).comp ρ)) (e.comp a)
    ((Perm.viaEmbeddingHom_injective _).comp
      (toPermOfNumbering_injective hu (Fintype.equivFin X)))

end Erdos1162
end M99

section M100
open Equiv MulAction

namespace Erdos1162

def HasOrbitCutoff {n : ℕ} (T : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ x : Fin n, Nat.card (orbit H x) < T

def HasTransitiveOrbit {n : ℕ} (w : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin w)), IsPretransitive U (Fin w) ∧ ∃ u, InducesLocalAction H u U

theorem hasTransitiveOrbit_of_actual_orbit {n : ℕ} (H : Subgroup (Perm (Fin n))) (x : Fin n) :
    HasTransitiveOrbit (Nat.card (orbit H x)) H := by
  let e := Finite.equivFin (orbit H x)
  let ρ : H →* Perm (Fin (Nat.card (orbit H x))) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom H (orbit H x))
  let u := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ orbit H x))
  have h (g : H) (i : Fin (Nat.card (orbit H x))) : g.val (u i) = u (ρ g i) := by
    change g.val (e.symm i).val = (e.symm (e (g • e.symm i))).val
    rw [e.symm_apply_apply]
    rfl
  have ht : IsPretransitive ρ.range (Fin (Nat.card (orbit H x))) := by
    constructor
    intro i j
    obtain ⟨g,hg⟩ := exists_smul_eq H (e.symm i) (e.symm j)
    refine ⟨ρ.rangeRestrict g,?_⟩
    change e (g • e.symm i) = j
    rw [hg,e.apply_symm_apply]
  refine ⟨ρ.range,ht,u,?_,?_⟩
  · intro g hg
    let k : H := ⟨g,hg⟩
    exact ⟨ρ.rangeRestrict k,h k⟩
  · intro p
    obtain ⟨g,rfl⟩ := ρ.rangeRestrict_surjective p
    exact ⟨g.val,g.property,h g⟩

theorem orbitCutoff_of_no_large_transitiveOrbit {n T : ℕ} (H : Subgroup (Perm (Fin n)))
    (h : ¬ ∃ w ∈ Finset.Icc T n, HasTransitiveOrbit w H) : HasOrbitCutoff T H := by
  intro x
  by_contra! hx
  have hw : Nat.card (orbit H x) ≤ n := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective
      (Subtype.val : orbit H x → Fin n) Subtype.val_injective
  exact h ⟨Nat.card (orbit H x),Finset.mem_Icc.mpr ⟨hx,hw⟩,
    hasTransitiveOrbit_of_actual_orbit H x⟩

theorem induced_transitive_width_lt_cutoff {C n w : ℕ} {H : Subgroup (Perm (Fin n))}
    {U : Subgroup (Perm (Fin w))} (u : Fin w ↪ Fin n) (i : Fin w)
    (hu : InducesLocalAction H u U) (ht : IsPretransitive U (Fin w))
    (hC : HasOrbitCutoff C H) : w < C := by
  let := ht
  let f (j : Fin w) : orbit H (u i) := ⟨u j,by
    obtain ⟨l,hl⟩ := exists_smul_eq U i j
    obtain ⟨g,hg,he⟩ := hu.2 l
    exact ⟨⟨g,hg⟩,(he i).trans (congrArg u hl)⟩⟩
  have hf : Function.Injective f := fun _ _ h => u.injective (congrArg Subtype.val h)
  have hle : w ≤ Nat.card (orbit H (u i)) := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hf
  exact hle.trans_lt (hC (u i))

end Erdos1162
end M100

section M116
open MulAction
open scoped IsMulCommutative

namespace Erdos1162

theorem exists_nontrivial_minimal_normal_subgroup (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
      ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N := by
  classical
  let S : Set (Subgroup G) := {N | N.Normal ∧ N ≠ ⊥}
  obtain ⟨N,hN,hmin⟩ := S.toFinite.exists_minimal (show S.Nonempty from ⟨⊤,inferInstance,top_ne_bot⟩)
  refine ⟨N,hN.1,hN.2,fun M hM hMN => ?_⟩
  by_cases h : M = ⊥
  · exact Or.inl h
  · exact Or.inr (le_antisymm hMN (hmin ⟨hM,h⟩ hMN))

noncomputable def primitive_commutative_normal_eval_equiv {G X : Type*}
    [Group G] [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X)
    (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥) : N ≃ X := by
  let := hP
  have hfixed : fixedPoints N X ≠ Set.univ := by
    intro h
    apply hN
    apply bot_unique
    intro n hn
    let a : N := ⟨n,hn⟩
    have ha : a = 1 := by
      apply eq_of_smul_eq_smul (α := X)
      intro y
      have hy : y ∈ fixedPoints N X := by rw [h]; exact Set.mem_univ _
      rw [one_smul]
      exact (mem_fixedPoints.mp hy) a
    exact congrArg Subtype.val ha
  let : IsPretransitive N X := IsQuasiPreprimitive.isPretransitive_of_normal hfixed
  let f (a : N) : X := a • x
  have hf : Function.Injective f := by
    intro a b h
    apply eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨g,rfl⟩ := exists_smul_eq N x y
    change a • x = b • x at h
    rw [← mul_smul,← mul_smul,mul_comm' a g,mul_comm' b g,mul_smul,mul_smul,h]
  exact Equiv.ofBijective f ⟨hf,fun y => exists_smul_eq N x y⟩

@[simp] theorem primitive_commutative_normal_eval_equiv_apply {G X : Type*}
    [Group G] [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X)
    (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥) (n : N) :
    primitive_commutative_normal_eval_equiv hP x N hN n = n • x := rfl

theorem primitive_commutative_minimal_normal_degree_prime_power {G X : Type*}
    [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X)
    (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) :
    ∃ p d : ℕ, p.Prime ∧ Nat.card X = p^d := by
  obtain ⟨p,hp,_,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hN hmin
  let : Fact p.Prime := ⟨hp⟩
  have hpG : IsPGroup p N := fun a => ⟨1,Subtype.ext (by simpa using hpow a a.2)⟩
  obtain ⟨d,hd⟩ := IsPGroup.iff_card.mp hpG
  exact ⟨p,d,hp,(Nat.card_congr (primitive_commutative_normal_eval_equiv hP x N hN)).symm.trans hd⟩

end Erdos1162
end M116

section M117
open scoped IsMulCommutative

namespace Erdos1162

open WreathProduct

section

variable {A D D' Q I : Type} [Group A] [Group D] [Group D'] [Group Q] [MulAction Q I]
  (ρ : A →* WreathProduct D Q I) (φ : D →* D')

theorem elementary_compression_kernel_properties (hρ : Function.Injective ρ)
    [IsMulCommutative φ.ker] {p : ℕ} (hpow : ∀ x : φ.ker, x^p = 1) :
    IsMulCommutative ((WreathProduct.map φ).comp ρ).ker ∧
      ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1 := by
  constructor
  · refine ⟨⟨fun a b => ?_⟩⟩
    apply WreathProduct.pi_kernelCoordinate_injective hρ φ
    funext i
    change WreathProduct.kernelCoordinate ρ φ i (a*b) = WreathProduct.kernelCoordinate ρ φ i (b*a)
    rw [map_mul,map_mul]
    exact IsMulCommutative.is_comm.comm _ _
  · intro a
    apply WreathProduct.pi_kernelCoordinate_injective hρ φ
    funext i
    change WreathProduct.kernelCoordinate ρ φ i (a^p) = WreathProduct.kernelCoordinate ρ φ i 1
    rw [map_pow,map_one,hpow]

def elementaryCompressionCoordinate [IsMulCommutative φ.ker]
    [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker] {p : ℕ}
    (hLocal : ∀ x : φ.ker, x^p = 1)
    (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1)
    (i : I) :
    letI := zmodModule hLocal
    letI := zmodModule hKernel
    Additive ((WreathProduct.map φ).comp ρ).ker →ₗ[ZMod p] Additive φ.ker := by
  letI := zmodModule hLocal
  letI := zmodModule hKernel
  exact (WreathProduct.kernelCoordinate ρ φ i).toAdditive.toZModLinearMap p

@[simp] theorem elementaryCompressionCoordinate_apply [IsMulCommutative φ.ker]
    [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker] {p : ℕ}
    (hLocal : ∀ x : φ.ker, x^p = 1)
    (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1)
    (i : I) (x : Additive ((WreathProduct.map φ).comp ρ).ker) :
    elementaryCompressionCoordinate ρ φ hLocal hKernel i x =
      Additive.ofMul (WreathProduct.kernelCoordinate ρ φ i x.toMul) := rfl

end

theorem commutative_minimal_local_compression_prime_exponent
    {A D Q I : Type} [Group A] [Group D] [Finite D] [Group Q] [MulAction Q I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (N : Subgroup D) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hmin : ∀ M : Subgroup D, M.Normal → M ≤ N → M = ⊥ ∨ M = N) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card N ∧ (∀ x : N, x^p = 1) ∧
      IsMulCommutative ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).ker ∧
        ∀ x : ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).ker, x^p = 1 := by
  obtain ⟨p,hp,hpdvd,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hN hmin
  have hpow : ∀ x : N, x^p = 1 := fun a => Subtype.ext (by simpa using hpow a a.2)
  let φ := QuotientGroup.mk' N
  have hker : φ.ker = N := QuotientGroup.ker_mk' N
  let : IsMulCommutative φ.ker := by rw [hker]; infer_instance
  have hp' : ∀ x : φ.ker, x^p = 1 := by rw [hker]; exact hpow
  exact ⟨p,hp,hpdvd,hpow,elementary_compression_kernel_properties ρ φ hρ hp'⟩

end Erdos1162
end M117

noncomputable section M125
namespace Erdos1162

variable {k G I : Type*} [Field k] [Group G]

private theorem apply_single_of_monomial (ρ : Representation k G (I → k)) (g : G)
    {σ : Equiv.Perm I} {a : I → k} (hρ : ∀ v i, ρ g v i = a i * v (σ⁻¹ i)) [DecidableEq I]
    (i : I) : ρ g (Pi.single i 1) = a (σ i) • Pi.single (σ i) 1 := by
  funext j
  rw [hρ, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = σ i
  · subst hj
    simp
  · have hj' : σ⁻¹ j ≠ i := fun h => hj (by rw [← h]; simp)
    rw [Pi.single_eq_of_ne hj', Pi.single_eq_of_ne hj, mul_zero, mul_zero]

private theorem dual_apply_proj_of_monomial (ρ : Representation k G (I → k)) (g : G)
    {σ : Equiv.Perm I} {a : I → k} (ha : ∀ i, a i ≠ 0) (hρ : ∀ v i, ρ g v i = a i * v (σ⁻¹ i))
    (i : I) :
    ρ.dual g (LinearMap.proj i) = (a (σ i))⁻¹ • (LinearMap.proj (σ i) : (I → k) →ₗ[k] k) := by
  refine LinearMap.ext fun v => ?_

  have hv : v (σ i) = a (σ i) * ρ g⁻¹ v i := by
    have hw : ρ g (ρ g⁻¹ v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one ρ, Module.End.one_apply]
    have h := hρ (ρ g⁻¹ v) (σ i)
    rwa [hw, show σ⁻¹ (σ i) = i by simp] at h
  simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul, hv, ← mul_assoc,
    inv_mul_cancel₀ (ha (σ i)), one_mul]

theorem SubrepresentationsGeneratedByAtMost.of_monomial [Finite I]
    (ρ : Representation k G (I → k)) (g : G) {σ : Equiv.Perm I} {a : I → k} (ha : ∀ i, a i ≠ 0)
    (hρ : ∀ v i, ρ g v i = a i * v (σ⁻¹ i)) {r : ℕ} {s : Fin r → I} (hs : IsSeeds σ s) :
    SubrepresentationsGeneratedByAtMost ρ r := by
  classical
  refine SubrepresentationsGeneratedByAtMost.of_isSeeds ρ g (b := fun i => Pi.single i 1) ?_
    (fun i => ha (σ i)) (apply_single_of_monomial ρ g hρ) hs
  have h := (Pi.basisFun k I).span_eq
  rwa [show ⇑(Pi.basisFun k I) = fun i => Pi.single i 1 from funext fun i => by simp] at h

theorem SubrepresentationsGeneratedByAtMost.dual_of_monomial [Finite I]
    (ρ : Representation k G (I → k)) (g : G) {σ : Equiv.Perm I} {a : I → k} (ha : ∀ i, a i ≠ 0)
    (hρ : ∀ v i, ρ g v i = a i * v (σ⁻¹ i)) {r : ℕ} {s : Fin r → I} (hs : IsSeeds σ s) :
    SubrepresentationsGeneratedByAtMost ρ.dual r := by
  classical
  refine SubrepresentationsGeneratedByAtMost.of_isSeeds ρ.dual g
    (b := fun i => (LinearMap.proj i : (I → k) →ₗ[k] k)) ?_ (fun i => inv_ne_zero (ha (σ i)))
    (dual_apply_proj_of_monomial ρ g ha hρ) hs

  have hproj : (fun i => (LinearMap.proj i : (I → k) →ₗ[k] k)) = (Pi.basisFun k I).dualBasis :=
    funext fun i => LinearMap.ext fun v => by simp
  rw [hproj]
  exact (Pi.basisFun k I).dualBasis.span_eq

variable {D Q : Type*} [Group D] [Group Q] [MulAction Q I]

private theorem wreathCoordinateRepresentation_apply_eq_mul (φ : G →* WreathProduct D Q I)
    (ℓ : Representation k D k) (a : G) (v : I → k) (i : I) :
    wreathCoordinateRepresentation φ ℓ a v i =
      ℓ ((φ a).left i) 1 * v ((MulAction.toPerm (φ a).right)⁻¹ i) := by
  rw [wreathCoordinateRepresentation_apply, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul,
    mul_one]
  rfl

private theorem representation_apply_one_ne_zero (ℓ : Representation k D k) (d : D) :
    ℓ d 1 ≠ 0 := by
  intro h
  have h1 : ℓ d⁻¹ (ℓ d 1) = 1 := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one ℓ, Module.End.one_apply]
  rw [h, map_zero] at h1
  exact zero_ne_one h1

theorem SubrepresentationsGeneratedByAtMost.wreathCoordinateRepresentation
    [Finite I] (φ : G →* WreathProduct D Q I) (ℓ : Representation k D k) (g : G) {r : ℕ}
    {s : Fin r → I} (hs : IsSeeds (MulAction.toPerm (φ g).right) s) :
    SubrepresentationsGeneratedByAtMost (Erdos1162.wreathCoordinateRepresentation φ ℓ) r :=
  SubrepresentationsGeneratedByAtMost.of_monomial _ g
    (fun _ => representation_apply_one_ne_zero ℓ _)
    (wreathCoordinateRepresentation_apply_eq_mul φ ℓ g) hs

theorem SubrepresentationsGeneratedByAtMost.dual_wreathCoordinateRepresentation
    [Finite I] (φ : G →* WreathProduct D Q I) (ℓ : Representation k D k) (g : G) {r : ℕ}
    {s : Fin r → I} (hs : IsSeeds (MulAction.toPerm (φ g).right) s) :
    SubrepresentationsGeneratedByAtMost (Erdos1162.wreathCoordinateRepresentation φ ℓ).dual r :=
  SubrepresentationsGeneratedByAtMost.dual_of_monomial _ g
    (fun _ => representation_apply_one_ne_zero ℓ _)
    (wreathCoordinateRepresentation_apply_eq_mul φ ℓ g) hs

end Erdos1162
end M125

section M141
namespace Erdos1162.ExtraspecialBlock

def blockWordMask : ℕ := 0xC30000C300C3C30000C3C300C30000C3

private def shearWord (q : Q) (c : Bit) : Fin 128 :=
  TreeSylowEight.decode (label.permCongrHom (perm q c))

private def wordShear (w : Fin 128) : Q × Bit :=
  let image := fun p : Point => label.symm (TreeSylowEight.bitAction w (label p))
  let base := image 0
  ((base.1, ((image ((1, 0), 0)).2 - base.2, (image ((0, 1), 0)).2 - base.2)), base.2)

private theorem shearWord_spec : ∀ (q : Q) (c : Bit),
    blockWordMask.testBit (shearWord q c).val = true ∧
      ∀ i : Fin 8, label.permCongrHom (perm q c) i =
        TreeSylowEight.bitAction (shearWord q c) i := by
  decide +kernel

private theorem wordShear_spec : ∀ w : Fin 128, blockWordMask.testBit w.val = true →
    ∀ i : Fin 8, label.permCongrHom (perm (wordShear w).1 (wordShear w).2) i =
      TreeSylowEight.bitAction w i := by
  decide +kernel

theorem mem_finBlock_iff_exists_masked_word {g : Equiv.Perm (Fin 8)} :
    g ∈ finBlock ↔ ∃ w : Fin 128, blockWordMask.testBit w.val = true ∧
      g = TreeSylowEight.action (TreeSylowEight.word w) := by
  constructor
  · rintro ⟨s, ⟨q, c, rfl⟩, rfl⟩
    refine ⟨shearWord q c, (shearWord_spec q c).1, Equiv.ext fun i => ?_⟩
    rw [TreeSylowEight.action_word_eq_bitAction]
    exact (shearWord_spec q c).2 i
  · rintro ⟨w, hw, rfl⟩
    refine ⟨perm (wordShear w).1 (wordShear w).2, ⟨_, _, rfl⟩, Equiv.ext fun i => ?_⟩
    rw [TreeSylowEight.action_word_eq_bitAction]
    exact wordShear_spec w hw i

end Erdos1162.ExtraspecialBlock
end M141

noncomputable section M152
open scoped Classical

namespace Erdos1162.CyclicBlockCoordinates

variable {p : ℕ} [Fact p.Prime] {X I : Type} {U : Subgroup (Equiv.Perm X)}
  (F : CyclicBlockCoordinates U p I)

def normalSpace (N : Subgroup U) (hN : N ≤ F.blockKernel) : Submodule (ZMod p) (I → ZMod p) :=
  (AddMonoidHom.toMultiplicativeRight.symm (F.displacementVector.comp (Subgroup.inclusion hN))).range.toZModSubmodule p

private theorem mem_normalSpace (N : Subgroup U) (hN : N ≤ F.blockKernel) (v : I → ZMod p) :
    v ∈ F.normalSpace N hN ↔
      ∃ n : N, F.displacement (⟨n.val,hN n.property⟩ : F.blockKernel) = v := by
  rfl

private def p152_shift (g : U) : Module.End (ZMod p) (I → ZMod p) where
  toFun v i := v ((F.blockPerm g)⁻¹ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shift_mem (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel)
    (g : U) {v : I → ZMod p} (hv : v ∈ F.normalSpace N hN) :
    F.p152_shift g v ∈ F.normalSpace N hN := by
  obtain ⟨n,rfl⟩ := (F.mem_normalSpace N hN v).mp hv
  apply (F.mem_normalSpace N hN _).mpr
  let k : F.blockKernel := ⟨n.val,hN n.property⟩
  let gn : N := ⟨g*n.val*g⁻¹, (inferInstance : N.Normal).conj_mem _ n.property g⟩
  refine ⟨gn,?_⟩
  funext i
  change F.displacement (MulAut.conjNormal g k) i = F.displacement k ((F.blockPerm g)⁻¹ i)
  rw [MulAut.conjNormal_apply]
  exact F.displacement_conj g k.2 i

def shiftOn (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel) (g : U) :
    Module.End (ZMod p) (F.normalSpace N hN) :=
  (F.p152_shift g).restrict (fun _ hv => F.shift_mem N hN g hv)

theorem shiftOn_pow_apply (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel)
    (g : U) (n : ℕ) (v : F.normalSpace N hN) (i : I) :
    (((F.shiftOn N hN g)^n) v).val i = v.val (((F.blockPerm g)^n)⁻¹ i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (((F.shiftOn N hN g)^n) v).val ((F.blockPerm g)⁻¹ i) = _
    rw [ih, pow_succ', mul_inv_rev, Equiv.Perm.mul_apply]

private theorem sub_one_isNilpotent {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (T : Module.End (ZMod p) V) (hT : T^p = 1) : IsNilpotent (T-1) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · let : Subsingleton V := hV
    exact ⟨1,Subsingleton.elim _ _⟩
  · let : Nontrivial V := hV
    let : CharP (Module.End (ZMod p) V) p :=
      charP_of_injective_ringHom (FaithfulSMul.algebraMap_injective (ZMod p) (Module.End (ZMod p) V)) p
    refine ⟨p,?_⟩
    rw [sub_pow_char_of_commute p (Commute.one_right T),hT,one_pow,sub_self]

theorem normalGen_le_of_shift_generators (N : Subgroup U) [N.Normal]
    (hN : N ≤ F.blockKernel) (g : U) {t : ℕ} (a : Fin t → F.normalSpace N hN)
    (ha : Submodule.span (ZMod p) (Set.range fun j : ℕ × Fin t =>
      ((F.shiftOn N hN g-1)^j.1) (a j.2)) = ⊤) : normalGenerationNumber N ≤ t := by
  choose x hx using fun i => (F.mem_normalSpace N hN (a i).val).mp (a i).property
  let z : Fin t → U := fun i => (x i).val
  let H := Subgroup.normalClosure (Set.range z)
  have hHN : H ≤ N := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    exact (x i).property
  have hHK : H ≤ F.blockKernel := hHN.trans hN
  let W := (F.normalSpace H hHK).comap (F.normalSpace N hN).subtype
  have hseed (i : Fin t) : a i ∈ W := by
    change (a i).val ∈ F.normalSpace H hHK
    exact (F.mem_normalSpace H hHK _).mpr
      ⟨⟨z i,Subgroup.subset_normalClosure (Set.mem_range_self i)⟩,hx i⟩
  let D : Module.End (ZMod p) (F.normalSpace N hN) := F.shiftOn N hN g-1
  have hstable (v : F.normalSpace N hN) (hv : v ∈ W) : D v ∈ W := by
    change v.val ∈ F.normalSpace H hHK at hv
    change F.p152_shift g v.val - v.val ∈ F.normalSpace H hHK
    exact (F.normalSpace H hHK).sub_mem (F.shift_mem H hHK g hv) hv
  have hspan : (⊤ : Submodule (ZMod p) (F.normalSpace N hN)) ≤ W := by
    rw [← ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n,i⟩,rfl⟩
    change (D^n) (a i) ∈ W
    induction n with
    | zero => simpa only [pow_zero,Module.End.one_apply] using hseed i
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply]
      exact hstable _ ih
  apply normalGenerationNumber_le (f := z)
  apply le_antisymm hHN
  intro n hn
  let k : F.blockKernel := ⟨n,hN hn⟩
  let v : F.normalSpace N hN := ⟨F.displacement k,(F.mem_normalSpace N hN _).mpr ⟨⟨n,hn⟩,rfl⟩⟩
  have hvW : v ∈ W := hspan (show v ∈ (⊤ : Submodule (ZMod p) (F.normalSpace N hN)) from trivial)
  have hv : v.val ∈ F.normalSpace H hHK := hvW
  obtain ⟨y,hy⟩ := (F.mem_normalSpace H hHK _).mp hv
  have he : (⟨y.val,hHK y.property⟩ : F.blockKernel) = k :=
    F.displacementVector_injective (congrArg Multiplicative.ofAdd hy)
  have hey : y.val = n := congrArg Subtype.val he
  exact hey ▸ y.property

private theorem normalGen_le_finrank_ker (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel)
    [Finite I] (g : U) (hg : (F.blockPerm g)^p = 1) :
    normalGenerationNumber N ≤ Module.finrank (ZMod p) (F.shiftOn N hN g-1).ker := by
  let : Fintype I := Fintype.ofFinite _
  let T := F.shiftOn N hN g
  have hT : T^p = 1 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext i
    rw [show ((T^p) v).val i = v.val (((F.blockPerm g)^p)⁻¹ i) from F.shiftOn_pow_apply N hN g p v i, hg]
    rfl
  obtain ⟨a,ha⟩ := exists_span_nilpotent_iterates (T-1) (sub_one_isNilpotent T hT)
  exact F.normalGen_le_of_shift_generators N hN g a ha

theorem normalGen_le_card (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel)
    [Finite I] : normalGenerationNumber N ≤ Nat.card I := by
  let : Fintype I := Fintype.ofFinite _
  have h₁ := F.normalGen_le_finrank_ker N hN 1 (by simp)
  have h₂ := Submodule.finrank_le (F.shiftOn N hN 1-1).ker
  have h₃ := Submodule.finrank_le (F.normalSpace N hN)
  simpa only [Module.finrank_pi,Nat.card_eq_fintype_card] using h₁.trans (h₂.trans h₃)

theorem normalGen_le_div_of_free_top (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel)
    [Finite I] (g : U) (hg : orderOf (F.blockPerm g) = p) (hfree : ∀ i : I, F.blockPerm g i ≠ i) :
    normalGenerationNumber N ≤ Nat.card I/p := by
  let : Fintype I := Fintype.ofFinite _
  let D := F.shiftOn N hN g-1
  let f : D.ker →ₗ[ZMod p] I → ZMod p := (F.normalSpace N hN).subtype.comp D.ker.subtype
  have hf : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
  have hf' : Function.Injective f.rangeRestrict := fun a b h =>
    hf (show f a = f b from congrArg (fun v : f.range => v.val) h)
  have hdim := LinearMap.finrank_le_finrank_of_injective hf'
  have hfix (v : I → ZMod p) (hv : v ∈ f.range) (i : I) : v (F.blockPerm g i) = v i := by
    obtain ⟨a,rfl⟩ := hv
    have ha := a.property
    change (F.shiftOn N hN g-1) a.val = 0 at ha
    have ht : F.shiftOn N hN g a.val = a.val := sub_eq_zero.mp ha
    have h := congrArg (fun v : F.normalSpace N hN => v.val (F.blockPerm g i)) ht
    change a.val.val ((F.blockPerm g)⁻¹ (F.blockPerm g i)) = a.val.val (F.blockPerm g i) at h
    change a.val.val (F.blockPerm g i) = a.val.val i
    simpa only [Equiv.Perm.inv_def,Equiv.symm_apply_apply] using h.symm
  have hgpow : (F.blockPerm g)^p = 1 := by simpa only [hg] using pow_orderOf_eq_one (F.blockPerm g)
  apply (F.normalGen_le_finrank_ker N hN g hgpow).trans (hdim.trans ?_)
  exact finrank_le_div_of_prime_cycle_fixed (Fact.out : p.Prime) (F.blockPerm g) hg hfree f.range hfix

end Erdos1162.CyclicBlockCoordinates
end M152

section M157
open MulAction

namespace Erdos1162.BinaryPermutationGeneration

open BinaryTwoOrbitGeneration

universe u v

private theorem exists_mem_index_eq_two {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {g : G} (hg : Subgroup.zpowers g ≠ ⊤) :
    ∃ K : Subgroup G, g ∈ K ∧ K.index = 2 := by
  obtain ⟨N,hN⟩ := IsPGroup.iff_card.mp hG
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp (hG.to_subgroup (Subgroup.zpowers g))
  have hnN : n < N := by
    have hdvd := Subgroup.card_subgroup_dvd_card (Subgroup.zpowers g)
    rw [hn,hN] at hdvd
    have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
    refine lt_of_le_of_ne hle fun h => hg (Subgroup.eq_top_of_card_eq _ ?_)
    rw [hn,hN,h]
  obtain ⟨m,rfl⟩ : ∃ m, N = m+1 := ⟨N-1,by omega⟩
  obtain ⟨K,hK,hle⟩ := Sylow.exists_subgroup_card_pow_prime_ge 2
    (hN ▸ pow_dvd_pow 2 (Nat.le_succ m)) (Subgroup.zpowers g) hn (Nat.le_of_lt_succ hnN)
  refine ⟨K,hle (Subgroup.mem_zpowers g),?_⟩
  have hmul := K.card_mul_index
  rw [hK,hN,pow_succ] at hmul
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

private theorem generated_le_quarter_of_zpowers_eq_top {G I : Type*} [Group G] [Finite I]
    [MulAction G I] [IsPretransitive G I] (hG : IsPGroup 2 G) {g : G}
    (htop : Subgroup.zpowers g = ⊤) {i : I} (hi : g ^ 2 • i ≠ i)
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) :
    Generated G M (Nat.card I / 4) := by
  obtain ⟨k,hk⟩ := IsPGroup.iff_orderOf.mp hG g
  obtain ⟨a,-,hda⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hk ▸ period_dvd_orderOf g i)
  have ha : 2 ≤ a := by
    by_contra h
    apply hi
    apply pow_smul_eq_iff_period_dvd.mpr
    rw [hda]
    interval_cases a <;> decide
  obtain ⟨q,hq⟩ : 4 ∣ period g i := hda ▸ (pow_dvd_pow 2 ha : 2 ^ 2 ∣ 2 ^ a)
  have hq0 : 0 < q := by
    have : 0 < period g i := hda ▸ by positivity
    omega
  have hfix (n : ℕ) (j : I) : g ^ n • j = j ↔ period g i ∣ n := by
    obtain ⟨x,rfl⟩ := exists_smul_eq G i j
    obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top x)
    rw [smul_smul,(((Commute.refl g).zpow_right m).pow_left n).eq,mul_smul,
      smul_left_cancel_iff]
    exact pow_smul_eq_iff_period_dvd
  refine generated_le_quarter_of_semiregular_four (g ^ q) (fun j => ?_) (fun j => ?_) M hM
  · rw [← pow_mul,hfix,hq,mul_comm]
  · rw [← pow_mul,Ne,hfix,hq]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega

private theorem generated_le_quarter_of_card_le (n : ℕ) :
    ∀ (G : Type u) (I : Type v) [Group G] [Finite G] [Finite I] [MulAction G I]
      [IsPretransitive G I], Nat.card G ≤ n → IsPGroup 2 G → ∀ (g : G) (i : I),
      g ^ 2 • i ≠ i → ∀ M : Submodule (ZMod 2) (I → ZMod 2), Stable G M →
      Generated G M (Nat.card I / 4) := by
  induction n with
  | zero =>
    intro G I _ _ _ _ _ hcard
    have := Nat.card_pos (α := G)
    omega
  | succ n ih =>
    intro G I _ _ _ _ _ hcard hG g i hi M hM
    by_cases htop : Subgroup.zpowers g = ⊤
    · exact generated_le_quarter_of_zpowers_eq_top hG htop hi M hM
    obtain ⟨K,hgK,hK⟩ := exists_mem_index_eq_two hG htop
    have hKcard : Nat.card K ≤ n := by
      have hmul := K.card_mul_index
      have := Nat.card_pos (α := K)
      rw [hK] at hmul
      omega
    have hKG : IsPGroup 2 K := hG.to_subgroup K
    have hMK : Stable K M := fun k v hv => hM k v hv
    obtain ⟨p,hp⟩ : ∃ p : G, p ∉ K := by
      by_contra! h
      have hKtop : K = ⊤ := eq_top_iff.mpr fun x _ => h x
      rw [hKtop,Subgroup.index_top] at hK
      exact absurd hK (by decide)
    have hcover (j : I) : j ∈ orbit K i ∨ j ∈ orbit K (p • i) := by
      obtain ⟨x,rfl⟩ := exists_smul_eq G i j
      by_cases hx : x ∈ K
      · exact Or.inl ⟨⟨x,hx⟩,rfl⟩
      · have hxp : x * p⁻¹ ∈ K :=
          (Subgroup.mul_mem_iff_of_index_two hK).mpr
            (iff_of_false hx fun h => hp (by simpa using K.inv_mem h))
        refine Or.inr ⟨⟨x * p⁻¹,hxp⟩,?_⟩
        change (x * p⁻¹) • p • i = x • i
        rw [smul_smul,inv_mul_cancel_right]
    by_cases hpi : p • i ∈ orbit K i
    · have : IsPretransitive K I := by
        refine (isPretransitive_iff_orbit_eq_univ i).mpr (Set.eq_univ_of_forall fun j => ?_)
        rcases hcover j with hj | hj
        · exact hj
        · rwa [← orbit_eq_iff.mpr hpi]
      exact Generated.of_subgroup K hM (ih K I hKcard hKG ⟨g,hgK⟩ i hi M hMK)
    have hdisj : Disjoint (orbit K i) (orbit K (p • i)) := by
      refine Set.disjoint_left.mpr fun j hjA hjB => hpi ?_
      exact orbit_eq_iff.mp ((orbit_eq_iff.mpr hjB).symm.trans (orbit_eq_iff.mpr hjA))
    let eA : orbit K i ↪ I := Function.Embedding.subtype _
    let eB : orbit K (p • i) ↪ I := Function.Embedding.subtype _
    have hA : ∀ (k : K) a, eA (k • a) = k • eA a := fun _ _ => rfl
    have hB : ∀ (k : K) b, eB (k • b) = k • eB b := fun _ _ => rfl
    have hgenA := ih K (orbit K i) hKcard hKG ⟨g,hgK⟩ ⟨i,mem_orbit_self i⟩
      (fun h => hi (congrArg Subtype.val h)) (M.map (restrict eA)) (stable_map eA hA M hMK)
    have hpgp : p * g * p⁻¹ ∈ K := (Subgroup.normal_of_index_eq_two hK).conj_mem g hgK p
    have hiB : (⟨p * g * p⁻¹,hpgp⟩ : K) ^ 2 • (⟨p • i,mem_orbit_self _⟩ : orbit K (p • i)) ≠
        ⟨p • i,mem_orbit_self _⟩ := by
      intro h
      apply hi
      have hv := congrArg Subtype.val h
      change (p * g * p⁻¹) ^ 2 • p • i = p • i at hv
      rwa [conj_pow,mul_smul,mul_smul,inv_smul_smul,smul_left_cancel_iff] at hv
    have hgenB := ih K (orbit K (p • i)) hKcard hKG ⟨p * g * p⁻¹,hpgp⟩
      ⟨p • i,mem_orbit_self _⟩ hiB ((M ⊓ LinearMap.ker (restrict eA)).map (restrict eB))
      (stable_map eB hB _ (stable_inf_ker eA hA M hMK))
    have hglue := glue eA eB hA hB
      (fun j => (hcover j).imp (fun h => ⟨⟨j,h⟩,rfl⟩) (fun h => ⟨⟨j,h⟩,rfl⟩)) M hMK hgenA hgenB
    have hunion : orbit K i ∪ orbit K (p • i) = Set.univ := Set.eq_univ_of_forall hcover
    have hcard : Nat.card (orbit K i) + Nat.card (orbit K (p • i)) = Nat.card I := by
      rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,← Set.ncard_union_eq hdisj,hunion,
        Set.ncard_univ]
    refine Generated.of_subgroup K hM (Generated.mono hMK ?_ hglue)
    rw [← hcard]
    exact Nat.div_add_div_le_add_div

theorem generated_le_quarter_of_isPGroup {G : Type u} {I : Type v} [Group G] [Finite G]
    [Finite I] [MulAction G I] [IsPretransitive G I] (hG : IsPGroup 2 G) {g : G} {i : I}
    (hi : g ^ 2 • i ≠ i) (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) :
    Generated G M (Nat.card I / 4) :=
  generated_le_quarter_of_card_le (Nat.card G) G I le_rfl hG g i hi M hM

end Erdos1162.BinaryPermutationGeneration
end M157

section M164
open scoped commutatorElement

namespace Erdos1162.TreeSylowEight

inductive Defect where
  | square (n : Element)
  | comm (g n : Element)

def Defect.eval : Defect → Element
  | .square n => n*n
  | .comm g n => ⁅g,n⁆

def Defect.valid (gm nm : Mask) : Defect → Prop
  | .square n => maskHas nm n
  | .comm g n => maskHas gm g ∧ maskHas nm n

instance (gm nm : Mask) (d : Defect) : Decidable (d.valid gm nm) := by
  cases d <;> unfold Defect.valid <;> infer_instance

private theorem p164_card_members {G : Type*} [Group G] [DecidableEq G] [Fintype G] (H : Subgroup G) :
    (IndexTwoCensus.members H).card = Nat.card H := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (IndexTwoCensus.members H)
    (fun _ => IndexTwoCensus.mem_members)).symm

theorem rank_certificate {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    {gm nm : Mask} (hgm : maskRow gm = IndexTwoCensus.members G)
    (hnm : maskRow nm = IndexTwoCensus.members (N.map G.subtype))
    {k : ℕ} (words : Fin k → List Defect)
    (hvalid : ∀ i, ∀ d ∈ words i, d.valid gm nm)
    (hdistinct : Function.Injective (fun i => ((words i).map Defect.eval).prod))
    (hsize : (maskRow nm).card ≤ 8*k) :
    (Subgroup.normalClosure (relativeBurnsideDefects N)).relIndex N ≤ 8 := by
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  have hDN : D ≤ N := Subgroup.normalClosure_le_normal (relativeBurnsideDefects_subset N)
  rw [← Subgroup.relIndex_map_map_of_injective D N G.subtype_injective]
  have hcard : Nat.card (N.map G.subtype) ≤ 8*k := by
    simpa only [hnm,p164_card_members] using hsize
  refine IndexTwoCensus.relIndex_le_of_distinct_words _ _ (Subgroup.map_mono hDN)
    (fun i => (words i).map Defect.eval) ?_ hdistinct hcard
  · intro i d hd
    obtain ⟨letter,hm,rfl⟩ := List.mem_map.mp hd
    have hw := hvalid i letter hm
    have hg (x : Element) (hx : maskHas gm x) : x ∈ G :=
      IndexTwoCensus.mem_members.mp (hgm ▸ mem_maskRow.mpr hx)
    have hn (x : Element) (hx : maskHas nm x) : x ∈ N.map G.subtype :=
      IndexTwoCensus.mem_members.mp (hnm ▸ mem_maskRow.mpr hx)
    cases letter with
    | square x =>
      obtain ⟨y,hy,rfl⟩ := hn x hw
      refine ⟨y ^ 2,Subgroup.subset_normalClosure (Or.inr ⟨⟨y,hy⟩,rfl⟩),?_⟩
      simp [Defect.eval,pow_two]
    | comm g n =>
      obtain ⟨y,hy,rfl⟩ := hn n hw.2
      let x : G := ⟨g,hg g hw.1⟩
      refine ⟨⁅x,y⁆,Subgroup.subset_normalClosure (Or.inl ⟨⟨x,⟨y,hy⟩⟩,rfl⟩),?_⟩
      simp [Defect.eval,commutatorElement_def,x]

structure RankRow where
  ambient : Mask
  normal : Mask
  words : List (List Defect)

def RankRow.word (r : RankRow) (i : Fin r.words.length) : List Defect := r.words[i]

def RankRow.checked (r : RankRow) : Prop :=
  (∀ i, ∀ d ∈ r.word i, d.valid r.ambient r.normal) ∧
  Function.Injective (fun i => ((r.word i).map Defect.eval).prod) ∧
  (maskRow r.normal).card ≤ 8*r.words.length

instance instDecidableRankRowChecked (r : RankRow) : Decidable r.checked := by
  unfold RankRow.checked Function.Injective
  infer_instance

theorem RankRow.normalGen_le (r : RankRow) (h : r.checked)
    {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    (hgm : maskRow r.ambient = IndexTwoCensus.members G)
    (hnm : maskRow r.normal = IndexTwoCensus.members (N.map G.subtype)) : normalGenerationNumber N ≤ 3 := by
  apply normalGen_le_of_relativeBurnside_relIndex (element_isPGroup.to_subgroup G)
  exact rank_certificate N hgm hnm r.word h.1 h.2.1 h.2.2

end Erdos1162.TreeSylowEight
end M164

section M168
namespace Erdos1162.TreeSylowEight

structure FastRow where
  mask : Mask
  members : List Element
  extensions : List (Element × Mask)

def FastRow.covered (r : FastRow) : Mask :=
  r.extensions.foldr (fun entry mask => entry.2 ||| mask) 0

def FastRow.blocked (r : FastRow) (g : Element) : Prop :=
  ∃ x ∈ r.members, maskHas r.mask (g*x*g) = false

instance (r : FastRow) (g : Element) : Decidable (r.blocked g) := by
  unfold FastRow.blocked
  infer_instance

def FastRow.checked (r : FastRow) : Prop :=
  (∀ x : Element, maskHas r.mask x ↔ x ∈ r.members) ∧
    (∀ entry ∈ r.extensions, entry.2 = r.mask ||| translatedList entry.1 r.mask r.members) ∧
    ∀ g : Element, maskHas r.mask g = true ∨ maskHas r.covered g = true ∨
      maskHas r.mask (g*g) = false ∨ r.blocked g

instance (r : FastRow) : Decidable r.checked := by
  unfold FastRow.checked
  infer_instance

private theorem maskHas_covered (extensions : List (Element × Mask)) (g : Element) :
    maskHas (extensions.foldr (fun entry mask => entry.2 ||| mask) 0) g ↔
      ∃ entry ∈ extensions, maskHas entry.2 g := by
  induction extensions with
  | nil => simp [maskHas]
  | cons e es ih =>
    change maskHas (e.2 ||| es.foldr (fun entry mask => entry.2 ||| mask) 0) g ↔ _
    have hb : maskHas (e.2 ||| es.foldr (fun entry mask => entry.2 ||| mask) 0) g ↔
        maskHas e.2 g ∨ maskHas (es.foldr (fun entry mask => entry.2 ||| mask) 0) g := by
      simp [maskHas,Bool.or_eq_true]
    simp only [hb,ih,List.mem_cons,exists_eq_or_imp]

private theorem p168_maskHas_or (u v : Mask) (x : Element) :
    maskHas (u ||| v) x ↔ maskHas u x ∨ maskHas v x := by
  simp [maskHas,Bool.or_eq_true]

theorem FastRow.closesAt (r : FastRow) (h : r.checked)
    {N : Subgroup Element} (hm : maskRow r.mask = IndexTwoCensus.members N)
    (rows : List Mask) (hchildren : ∀ entry ∈ r.extensions, entry.2 ∈ rows) :
    closesAt rows r.mask := by
  intro g hg0 hg2 hnormal
  have hmem (x : Element) : maskHas r.mask x ↔ x ∈ N := by
    rw [← mem_maskRow,hm,IndexTwoCensus.mem_members]
  have hcovered : maskHas r.covered g := by
    rcases h.2.2 g with he | he | he | he
    · simp [hg0] at he
    · exact he
    · simp [hg2] at he
    · obtain ⟨x,hx,hx0⟩ := he
      have hc := (hmem _).mp (hnormal x ((h.1 x).mpr hx))
      have hp := N.mul_mem hc ((hmem _).mp hg2)
      rw [mul_assoc (g*x),← mul_assoc g⁻¹,inv_mul_cancel,one_mul] at hp
      have hf := (hmem _).mpr hp
      simp [hf] at hx0
  obtain ⟨⟨rep,child⟩,hentry,hgchild⟩ := (maskHas_covered r.extensions g).mp hcovered
  have htranslated (x : Element) :
      maskHas (translatedList rep r.mask r.members) x ↔ maskHas (translated rep r.mask) x := by
    rw [maskHas_translatedList,translated,maskHas_translatedList]
    simp only [← h.1,List.mem_map]
    exact ⟨fun ⟨y,_,hy,he⟩ => ⟨y,⟨y.val,List.mem_finRange _,rfl⟩,hy,he⟩,
      fun ⟨y,_,hy,he⟩ => ⟨y,hy,hy,he⟩⟩
  have hext : child = r.mask ||| translated rep r.mask := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let x : Element := ⟨⟨i,hi⟩⟩
    change maskHas child x = maskHas (r.mask ||| translated rep r.mask) x
    apply Bool.eq_iff_iff.mpr
    have he : child = r.mask ||| translatedList rep r.mask r.members := h.2.1 (rep,child) hentry
    rw [he,p168_maskHas_or,p168_maskHas_or,htranslated]
  have hrep : rep⁻¹*g ∈ N := by
    rw [← hmem]
    rw [hext,p168_maskHas_or,maskHas_translated] at hgchild
    exact hgchild.resolve_left (by simp [hg0])
  have heq : r.mask ||| translated g r.mask = child := by
    rw [hext]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let x : Element := ⟨⟨i,hi⟩⟩
    change maskHas (r.mask ||| translated g r.mask) x = maskHas (r.mask ||| translated rep r.mask) x
    apply Bool.eq_iff_iff.mpr
    simp only [p168_maskHas_or,maskHas_translated,hmem]
    apply or_congr_right
    have hf : g = rep*(rep⁻¹*g) := (mul_inv_cancel_left rep g).symm
    conv_lhs => rw [hf,mul_inv_rev,mul_assoc]
    exact N.mul_mem_cancel_left (N.inv_mem hrep)
  rw [heq]
  exact hchildren (rep,child) hentry

def allNatLt (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => p k && allNatLt p k

private theorem allNatLt_eq_true {p : ℕ → Bool} {n : ℕ} :
    allNatLt p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [allNatLt]
  | succ k ih =>
    simp only [allNatLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hlt⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact hlt i h
      · exact hk
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

def translatedListNat (g : ℕ) (m : ℕ) : List Element → ℕ
  | [] => 0
  | x :: xs => (if m.testBit x.val.val then 1 <<< productFastNat g x.val.val else 0) ||| translatedListNat g m xs

private theorem translatedListNat_eq (g : Element) (m : Mask) (xs : List Element) :
    (translatedList g m xs).toNat = translatedListNat g.val.val m.toNat xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [translatedList, translatedListNat, BitVec.toNat_or, ih]
    congr 1
    change (if m.toNat.testBit x.val.val then singletonMask (g * x) else 0).toNat = _
    split_ifs
    · simp only [singletonMask, BitVec.toNat_twoPow]
      have hlt : productFastNat g.val.val x.val.val < 128 := (g * x).val.isLt
      have hshift : (1 <<< productFastNat g.val.val x.val.val) = 2 ^ productFastNat g.val.val x.val.val := by
        rw [Nat.shiftLeft_eq, one_mul]
      rw [hshift]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlt)
    · rfl

def FastRow.checkBool (r : FastRow) : Bool :=
  let m := r.mask.toNat
  let cov := r.covered.toNat
  allNatLt (fun i => m.testBit i == r.members.any (fun x => x.val.val == i)) 128 &&
  r.extensions.all (fun e => e.2.toNat == (m ||| translatedListNat e.1.val.val m r.members)) &&
  allNatLt (fun g =>
    m.testBit g || cov.testBit g || !m.testBit (productFastNat g g) ||
    r.members.any (fun x => !m.testBit (productFastNat (productFastNat g x.val.val) g))) 128

theorem FastRow.checked_of_checkBool (r : FastRow) (h : r.checkBool = true) : r.checked := by
  unfold FastRow.checkBool at h
  dsimp only at h
  simp only [Bool.and_eq_true, allNatLt_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hx := beq_iff_eq.mp (h1 x.val.val x.val.isLt)
    change r.mask.toNat.testBit x.val.val = true ↔ x ∈ r.members
    rw [hx, List.any_eq_true]
    constructor
    · rintro ⟨y, hy, he⟩
      have hval : y.val.val = x.val.val := beq_iff_eq.mp he
      have : y = x := by cases y; cases x; congr; exact Fin.ext hval
      exact this ▸ hy
    · intro hx'
      exact ⟨x, hx', beq_iff_eq.mpr rfl⟩
  · intro e he
    have h' := beq_iff_eq.mp (h2 e he)
    apply BitVec.eq_of_toNat_eq
    rw [h', BitVec.toNat_or, translatedListNat_eq]
  · intro g
    have hg := h3 g.val.val g.val.isLt
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true] at hg
    rcases hg with ((h | h) | h) | ⟨x, hx, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨x, hx, h⟩))

end Erdos1162.TreeSylowEight
end M168

section M184
open scoped commutatorElement

namespace Erdos1162.ExtraspecialBlock

private theorem commutator_element_flip :
    ⁅element (0, (1, 0)) 0, element ((1, 0), 0) 0⁆ = element 0 1 := by
  apply Subtype.ext
  apply Equiv.ext
  change ∀ x : Point, ⁅perm (0, (1, 0)) 0, perm ((1, 0), 0) 0⁆ x = flip x
  decide +kernel

theorem commutator_block_eq_center : commutator block = Subgroup.center block := by
  apply le_antisymm
  · rw [← quotient_ker_eq_center]
    exact Group.Abelianization.commutator_le_ker quotient
  · intro g hg
    have hcentral : ∀ h ∈ block, Commute g.val h := by
      intro h hh
      exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hg ⟨h, hh⟩)).symm
    rcases central_eq_one_or_flip g.property hcentral with h | h
    · rw [show g = 1 from Subtype.ext h]
      exact (commutator block).one_mem
    · rw [show g = element 0 1 from Subtype.ext h, ← commutator_element_flip]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem commutator_finBlock_eq_center : commutator finBlock = Subgroup.center finBlock := by
  rw [← map_commutator_of_surjective (f := relabel.toMonoidHom) relabel.surjective,
    commutator_block_eq_center]
  exact Subgroup.map_center_eq relabel

theorem finQuotient_ker_eq_center : finQuotient.ker = Subgroup.center finBlock := by
  change quotient.ker.comap relabel.symm.toMonoidHom = Subgroup.center finBlock
  rw [quotient_ker_eq_center, ← Subgroup.map_center_eq relabel.symm]
  exact Subgroup.comap_map_eq_self_of_injective (f := relabel.symm.toMonoidHom)
    relabel.symm.injective (Subgroup.center finBlock)

theorem card_center_finBlock : Nat.card (Subgroup.center finBlock) = 2 := by
  rw [← finQuotient_ker_eq_center, card_finQuotient_ker]

end Erdos1162.ExtraspecialBlock
end M184

section M191
open scoped commutatorElement

namespace Erdos1162

variable {G : Type*} [Group G] [Finite G]

theorem four_le_index_center_of_not_isMulCommutative (hnoncomm : ¬ IsMulCommutative G) :
    4 ≤ (Subgroup.center G).index := by
  obtain ⟨a,b,hab⟩ : ∃ a b : G, a * b ≠ b * a := by
    by_contra! h
    exact hnoncomm ⟨⟨h⟩⟩
  let C := Subgroup.centralizer ({a} : Set G)
  have hmul : (Subgroup.center G).relIndex C * C.index = (Subgroup.center G).index :=
    Subgroup.relIndex_mul_index (Subgroup.center_le_centralizer _)
  have hne : (Subgroup.center G).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hrel : (Subgroup.center G).relIndex C ≠ 1 := fun h =>
    hab (Subgroup.mem_center_iff.mp
      (Subgroup.relIndex_eq_one.mp h (Subgroup.mem_centralizer_singleton_iff.mpr rfl)) b).symm
  have hidx : C.index ≠ 1 := fun h => by
    have hb : b ∈ C := by
      rw [Subgroup.index_eq_one.mp h]
      exact Subgroup.mem_top b
    exact hab (Subgroup.mem_centralizer_singleton_iff.mp hb).symm
  have h₁ : 2 ≤ (Subgroup.center G).relIndex C := by
    have := left_ne_zero_of_mul (hmul.symm ▸ hne)
    omega
  have h₂ : 2 ≤ C.index := by
    have := right_ne_zero_of_mul (hmul.symm ▸ hne)
    omega
  rw [← hmul]
  exact Nat.mul_le_mul h₁ h₂

theorem commutator_eq_center_card_two_of_binary_card_le_eight (hG : IsPGroup 2 G)
    (hcard : Nat.card G ≤ 8) (hnoncomm : ¬ IsMulCommutative G) :
    commutator G = Subgroup.center G ∧ Nat.card (Subgroup.center G) = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Nontrivial G := by
    by_contra! h
    exact hnoncomm (IsMulCommutative.of_comm fun _ _ => Subsingleton.elim _ _)
  let : Nontrivial (Subgroup.center G) := hG.center_nontrivial
  have hz : 2 ≤ Nat.card (Subgroup.center G) := Finite.one_lt_card
  have hidx := four_le_index_center_of_not_isMulCommutative hnoncomm
  have hmul := (Subgroup.center G).card_mul_index
  have hlow := Nat.mul_le_mul_right (Subgroup.center G).index hz
  rw [hmul] at hlow
  have heq : (Subgroup.center G).index = 4 := by omega
  rw [heq] at hmul
  have hzcard : Nat.card (Subgroup.center G) = 2 := by omega
  have hQ : IsMulCommutative (G ⧸ Subgroup.center G) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) heq
  have hc : commutator G ≤ Subgroup.center G :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQ
  have hne : commutator G ≠ ⊥ := fun he => hnoncomm ((commutator_eq_bot_iff G).mp he)
  have htwo : 2 ≤ Nat.card (commutator G) := (Subgroup.one_lt_card_iff_ne_bot _).mpr hne
  exact ⟨Subgroup.eq_of_le_of_card_ge hc (hzcard ▸ htwo),hzcard⟩

theorem normalGen_le_of_card_le_relativeBurnside_card {K : Type} [Group K] [Finite K]
    (hG : IsPGroup 2 K) (N : Subgroup K) [N.Normal] {k : ℕ}
    (hcard : Nat.card N ≤ 2^k * Nat.card (Subgroup.normalClosure (relativeBurnsideDefects N))) :
    normalGenerationNumber N ≤ k := by
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  have hDN : D ≤ N := Subgroup.normalClosure_le_normal (relativeBurnsideDefects_subset N)
  have hidx := D.relIndex_mul_card (K := N)
  rw [inf_eq_left.mpr hDN] at hidx
  apply normalGen_le_of_relativeBurnside_relIndex hG N
  exact Nat.le_of_mul_le_mul_right (hidx.trans_le hcard) Nat.card_pos

theorem two_le_relativeBurnside_card_of_not_le_center
    (N : Subgroup G) (hN : ¬ N ≤ Subgroup.center G) :
    2 ≤ Nat.card (Subgroup.normalClosure (relativeBurnsideDefects N)) := by
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  have hcomm : ⁅(⊤ : Subgroup G),N⁆ ≤ D := by
    apply Subgroup.commutator_le.mpr
    intro g _ n hn
    exact Subgroup.subset_normalClosure (Or.inl ⟨⟨g,⟨n,hn⟩⟩,rfl⟩)
  apply (Subgroup.one_lt_card_iff_ne_bot D).mpr
  intro hD
  exact hN (Subgroup.commutator_top_left_eq_bot_iff_le_center.mp (le_bot_iff.mp (hD ▸ hcomm)))

end Erdos1162
end M191

section M195
open scoped commutatorElement Classical

namespace Erdos1162

def relativeBurnsideDenominator {G : Type*} [Group G] (N : Subgroup G) : Subgroup G :=
  Subgroup.normalClosure (relativeBurnsideDefects N)

theorem relativeBurnsideDenominator_le {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    relativeBurnsideDenominator N ≤ N :=
  Subgroup.normalClosure_le_normal (relativeBurnsideDefects_subset N)

theorem relativeBurnsideDenominator_mono {G : Type*} [Group G] {M N : Subgroup G} (h : M ≤ N) :
    relativeBurnsideDenominator M ≤ relativeBurnsideDenominator N := by
  apply Subgroup.normalClosure_mono
  rintro _ (⟨⟨g,m⟩,rfl⟩ | ⟨m,rfl⟩)
  · exact Or.inl ⟨⟨g,⟨m.val,h m.property⟩⟩,rfl⟩
  · exact Or.inr ⟨⟨m.val,h m.property⟩,rfl⟩

theorem commutator_le_relativeBurnsideDenominator {G : Type*} [Group G] (K N : Subgroup G) :
    ⁅K,N⁆ ≤ relativeBurnsideDenominator N := by
  apply Subgroup.commutator_le.mpr
  intro k _ n hn
  exact Subgroup.subset_normalClosure (Or.inl ⟨⟨k,⟨n,hn⟩⟩,rfl⟩)

theorem map_relativeBurnsideDefects {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (N : Subgroup G) :
    f '' relativeBurnsideDefects N = relativeBurnsideDefects (N.map f) := by
  ext y
  constructor
  · rintro ⟨_,(⟨⟨g,n⟩,rfl⟩ | ⟨n,rfl⟩),rfl⟩
    · rw [map_commutatorElement]
      exact Or.inl ⟨⟨f g,⟨f n,N.mem_map_of_mem f n.property⟩⟩,rfl⟩
    · rw [map_pow]
      exact Or.inr ⟨⟨f n,N.mem_map_of_mem f n.property⟩,rfl⟩
  · rintro (⟨⟨g,⟨n,hn⟩⟩,rfl⟩ | ⟨⟨n,hn⟩,rfl⟩)
    · obtain ⟨g',rfl⟩ := hf g
      obtain ⟨n',hn',rfl⟩ := hn
      exact ⟨⁅g',n'⁆,Or.inl ⟨⟨g',⟨n',hn'⟩⟩,rfl⟩,map_commutatorElement f g' n'⟩
    · obtain ⟨n',hn',rfl⟩ := hn
      exact ⟨n'^2,Or.inr ⟨⟨n',hn'⟩,rfl⟩,map_pow f n' 2⟩

theorem map_relativeBurnsideDenominator_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (N : Subgroup G) :
    (relativeBurnsideDenominator N).map f = relativeBurnsideDenominator (N.map f) := by
  unfold relativeBurnsideDenominator
  rw [Subgroup.map_normalClosure _ f hf,map_relativeBurnsideDefects f hf N]

theorem relativeBurnside_relIndex_le_pow_normalGen {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] : (relativeBurnsideDenominator N).relIndex N ≤ 2 ^ normalGenerationNumber N := by
  let D := relativeBurnsideDenominator N
  let : D.Normal := inferInstanceAs (Subgroup.normalClosure (relativeBurnsideDefects N)).Normal
  let Q := N ⧸ D.subgroupOf N
  let q : N →* Q := QuotientGroup.mk' (D.subgroupOf N)
  have hq := QuotientGroup.mk'_surjective (D.subgroupOf N)
  have hconj (n : N) (g : G) :
      q ⟨g*n.val*g⁻¹,(inferInstance : N.Normal).conj_mem n.val n.property g⟩ = q n := by
    change ((⟨g*n.val*g⁻¹,(inferInstance : N.Normal).conj_mem n.val n.property g⟩ : N) : Q) = (n : Q)
    rw [QuotientGroup.eq_iff_div_mem]
    change (g*n.val*g⁻¹)/n.val ∈ D
    rw [div_eq_mul_inv]
    exact Subgroup.subset_normalClosure (Or.inl ⟨⟨g,n⟩,rfl⟩)
  have hcomm (a b : Q) : a*b = b*a := by
    obtain ⟨x,rfl⟩ := hq a
    obtain ⟨y,rfl⟩ := hq b
    apply (commutatorElement_eq_one_iff_commute.mp ?_).eq
    rw [← map_commutatorElement]
    change ((⁅x,y⁆ : N) : Q) = 1
    rw [QuotientGroup.eq_one_iff]
    change ⁅x.val,y.val⁆ ∈ D
    exact Subgroup.subset_normalClosure (Or.inl ⟨⟨x.val,y⟩,rfl⟩)
  have hsq (a : Q) : a^2 = 1 := by
    obtain ⟨x,rfl⟩ := hq a
    rw [← map_pow]
    change ((x^2 : N) : Q) = 1
    rw [QuotientGroup.eq_one_iff]
    change x.val^2 ∈ D
    exact Subgroup.subset_normalClosure (Or.inr ⟨x,rfl⟩)
  let qGroup : Group Q := inferInstance
  let : CommGroup Q := { qGroup with mul_comm := hcomm }
  obtain ⟨s,sN,hspan,hs⟩ := exists_finset_card_eq_normalGenerationNumber N
  let T : Finset Q := s.attach.image (fun x => q ⟨x.val,sN x.property⟩)
  let H := Subgroup.closure (T : Set Q)
  let C := (H.comap q).map N.subtype
  have : C.Normal := by
    refine ⟨?_⟩
    intro x hx g
    obtain ⟨u,hu,rfl⟩ := hx
    refine ⟨⟨g*u.val*g⁻¹,(inferInstance : N.Normal).conj_mem u.val u.property g⟩,?_,rfl⟩
    change q _ ∈ H
    rw [hconj]
    exact hu
  have hNC : N ≤ C := by
    rw [← hspan]
    apply Subgroup.normalClosure_le_normal
    intro x hx
    refine ⟨⟨x,sN hx⟩,?_,rfl⟩
    apply Subgroup.subset_closure
    exact Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩
  have htop : H = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨n,rfl⟩ := hq z
    obtain ⟨n',hn',he⟩ := hNC n.property
    have he' : n' = n := Subtype.ext he
    change q n' ∈ H at hn'
    exact he' ▸ hn'
  have hr : Group.rank Q ≤ normalGenerationNumber N := by
    have hc := (Group.rank_le htop).trans (Finset.card_image_le (s := s.attach))
    simpa only [Finset.card_attach,hs] using hc
  change Nat.card Q ≤ 2 ^ normalGenerationNumber N
  exact (Nat.le_of_dvd (by positivity) (card_dvd_exponent_pow_rank' Q hsq)).trans
    (Nat.pow_le_pow_right (by decide) hr)

theorem relativeBurnside_relIndex_eq_pow_normalGen {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (N : Subgroup G) [N.Normal] :
    (relativeBurnsideDenominator N).relIndex N = 2 ^ normalGenerationNumber N := by
  obtain ⟨k,hk⟩ := (hG.to_subgroup N).index ((relativeBurnsideDenominator N).subgroupOf N)
  change (relativeBurnsideDenominator N).relIndex N = 2^k at hk
  have h₁ : normalGenerationNumber N ≤ k := normalGen_le_of_relativeBurnside_relIndex hG N hk.le
  have h₂ := relativeBurnside_relIndex_le_pow_normalGen N
  rw [hk] at h₂
  rw [hk,show k = normalGenerationNumber N from le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₂) h₁]

end Erdos1162
end M195

section M213
open Equiv MulAction

namespace Erdos1162

def CyclicBlockCoordinates.relabelBlocks {p : ℕ} {X I J : Type*} {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U p I) (e : I ≃ J) : CyclicBlockCoordinates U p J :=
  F.reindex e

theorem exists_transitive_binary_frame_fin {X : Type} [Finite X]
    (U : Subgroup (Perm X)) [IsPretransitive U X] (hU : IsPGroup 2 U)
    (b : ℕ) (hbpos : 0 < b) (hXcard : Nat.card X = 2 * b) :
    ∃ F : CyclicBlockCoordinates U 2 (Fin b), IsPretransitive F.blockPerm.range (Fin b) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hX : 1 < Nat.card X := by omega
  obtain ⟨F, hF, -⟩ := exists_cyclicBlockCoordinates_of_isPGroup hX inferInstance hU (Fin b)
    (by rw [Nat.card_fin]; omega)
  exact ⟨F, hF⟩

end Erdos1162
end M213

section M225
namespace Erdos1162.ElementaryEightModule

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularMoves : Fin 47 → List (Move 47) := ![
  regularMoves0,
  regularMoves1,
  regularMoves2,
  regularMoves3,
  regularMoves4,
  regularMoves5,
  regularMoves6,
  regularMoves7,
  regularMoves8,
  regularMoves9,
  regularMoves10,
  regularMoves11,
  regularMoves12,
  regularMoves13,
  regularMoves14,
  regularMoves15,
  regularMoves16,
  regularMoves17,
  regularMoves18,
  regularMoves19,
  regularMoves20,
  regularMoves21,
  regularMoves22,
  regularMoves23,
  regularMoves24,
  regularMoves25,
  regularMoves26,
  regularMoves27,
  regularMoves28,
  regularMoves29,
  regularMoves30,
  regularMoves31,
  regularMoves32,
  regularMoves33,
  regularMoves34,
  regularMoves35,
  regularMoves36,
  regularMoves37,
  regularMoves38,
  regularMoves39,
  regularMoves40,
  regularMoves41,
  regularMoves42,
  regularMoves43,
  regularMoves44,
  regularMoves45,
  regularMoves46]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem regularZeroMask : (regularRows 0).mask = singletonMask 0 := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem regularZeroSeeds : ∀ i, (regularRows 0).seeds i = 0 := by decide +kernel

set_option maxRecDepth 20000 in
theorem regularMoves_checked : ∀ i, checkMoves regularRows i (regularMoves i) = true := by
  intro i
  fin_cases i
  · exact regularMoves0_checked
  · exact regularMoves1_checked
  · exact regularMoves2_checked
  · exact regularMoves3_checked
  · exact regularMoves4_checked
  · exact regularMoves5_checked
  · exact regularMoves6_checked
  · exact regularMoves7_checked
  · exact regularMoves8_checked
  · exact regularMoves9_checked
  · exact regularMoves10_checked
  · exact regularMoves11_checked
  · exact regularMoves12_checked
  · exact regularMoves13_checked
  · exact regularMoves14_checked
  · exact regularMoves15_checked
  · exact regularMoves16_checked
  · exact regularMoves17_checked
  · exact regularMoves18_checked
  · exact regularMoves19_checked
  · exact regularMoves20_checked
  · exact regularMoves21_checked
  · exact regularMoves22_checked
  · exact regularMoves23_checked
  · exact regularMoves24_checked
  · exact regularMoves25_checked
  · exact regularMoves26_checked
  · exact regularMoves27_checked
  · exact regularMoves28_checked
  · exact regularMoves29_checked
  · exact regularMoves30_checked
  · exact regularMoves31_checked
  · exact regularMoves32_checked
  · exact regularMoves33_checked
  · exact regularMoves34_checked
  · exact regularMoves35_checked
  · exact regularMoves36_checked
  · exact regularMoves37_checked
  · exact regularMoves38_checked
  · exact regularMoves39_checked
  · exact regularMoves40_checked
  · exact regularMoves41_checked
  · exact regularMoves42_checked
  · exact regularMoves43_checked
  · exact regularMoves44_checked
  · exact regularMoves45_checked
  · exact regularMoves46_checked

end Erdos1162.ElementaryEightModule
end M225

section M252
open scoped commutatorElement

namespace Erdos1162

theorem commutator_le_relativeBurnside_of_index_two {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (hidx : N.index = 2) :
    commutator G ≤ Subgroup.normalClosure (relativeBurnsideDefects N) := by
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  have hDN : D ≤ N := Subgroup.normalClosure_le_normal (relativeBurnsideDefects_subset N)
  let q := QuotientGroup.mk' D
  let f := QuotientGroup.map D N (MonoidHom.id G) (by simpa only [Subgroup.comap_id] using hDN)
  have hfker : f.ker ≤ Subgroup.center (G ⧸ D) := by
    rw [show f.ker = N.map q by simp only [f,q,QuotientGroup.ker_map,Subgroup.comap_id]]
    rintro _ ⟨n,hn,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective D x
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.subset_normalClosure (Or.inl ⟨⟨g,⟨n,hn⟩⟩,rfl⟩)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic (G ⧸ N) := isCyclic_of_prime_card hidx
  let : IsMulCommutative (G ⧸ D) := f.isMulCommutative_of_isCyclic_of_ker_le_center hfker
  simpa only [q,QuotientGroup.ker_mk'] using Group.Abelianization.commutator_le_ker q

theorem two_pow_normalGen_succ_le_card_abelianization_of_index_two {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (N : Subgroup G) [N.Normal] (hidx : N.index = 2) :
    2^(normalGenerationNumber N + 1) ≤ Nat.card (Group.Abelianization G) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  have hDN : D ≤ N := Subgroup.normalClosure_le_normal (relativeBurnsideDefects_subset N)
  obtain ⟨k,hk⟩ := ((hG.to_subgroup N).to_quotient (D.subgroupOf N)).exists_card_eq
  change D.relIndex N = 2^k at hk
  have hr := normalGen_le_of_relativeBurnside_relIndex hG N (k := k)
    (by change D.relIndex N ≤ 2^k; exact hk.le)
  have hc : commutator G ≤ D := commutator_le_relativeBurnside_of_index_two N hidx
  rw [pow_succ]
  calc
    2^normalGenerationNumber N * 2 ≤ D.relIndex N * N.index := by
      rw [hk,hidx]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
    _ = D.index := D.relIndex_mul_index hDN
    _ ≤ Nat.card (Group.Abelianization G) :=
      Nat.le_of_dvd (Nat.card_pos (α := G ⧸ commutator G)) (Subgroup.index_dvd_of_le hc)

end Erdos1162
end M252

section M269
namespace Erdos1162

open Finset

variable {P ι : Type*}

namespace IsSymmetricChainDecomposition

variable [PartialOrder P] [Fintype P] [Fintype ι] {rk : P → ℕ} {N : ℕ} {chain : P → ι}
  {start : ι → ℕ}

theorem card_le_card_filter_rank_half (h : IsSymmetricChainDecomposition rk N chain start)
    {s : Finset P} (hs : IsAntichain (· ≤ ·) (s : Set P)) : #s ≤ #{x | rk x = N / 2} := by
  classical
  rw [h.card_filter_rank_half]
  calc
    #s = #(s.image chain) := by
      refine (card_image_of_injOn fun x hx y hy hxy => ?_).symm
      rcases le_total (rk x) (rk y) with hr | hr
      · exact hs.eq hx hy (h.le_of_rank_le hxy hr)
      · exact (hs.eq hy hx (h.le_of_rank_le hxy.symm hr)).symm
    _ ≤ Fintype.card ι := card_le_univ _

end IsSymmetricChainDecomposition

namespace HasSymmetricChainDecomposition

variable [PartialOrder P] [Fintype P] {rk : P → ℕ} {N : ℕ}

theorem card_le_card_filter_rank_half (h : HasSymmetricChainDecomposition rk N) {s : Finset P}
    (hs : IsAntichain (· ≤ ·) (s : Set P)) : #s ≤ #{x | rk x = N / 2} := by
  obtain ⟨k, chain, start, h⟩ := h
  exact h.card_le_card_filter_rank_half hs

theorem card_filter_rank_half_pos [Nonempty P] (h : HasSymmetricChainDecomposition rk N) :
    0 < #{x | rk x = N / 2} := by
  obtain ⟨k, chain, start, h⟩ := h
  obtain ⟨y, -, hy⟩ := (h.existsUnique_rank_half (chain (Classical.arbitrary P))).exists
  exact card_pos.mpr ⟨y, (mem_filter_univ y).mpr hy⟩

end HasSymmetricChainDecomposition

theorem isAntichain_level_pi_fin {r : ℕ} (ℓ : Fin r → ℕ) (t : ℕ) :
    IsAntichain (· ≤ ·) {x : (i : Fin r) → Fin (ℓ i) | ∑ i, (x i : ℕ) = t} := by
  intro x hx y hy hne
  change ¬x ≤ y
  intro hxy
  rw [Set.mem_ofPred_eq] at hx hy
  have hle : ∀ i ∈ (univ : Finset (Fin r)), (x i : ℕ) ≤ y i := fun i _ =>
    Fin.le_iff_val_le_val.mp (hxy i)
  have heq := (sum_eq_sum_iff_of_le hle).mp (hx.trans hy.symm)
  exact hne (funext fun i => Fin.ext (heq i (mem_univ i)))

theorem isGreatest_card_antichain_pi_fin {r : ℕ} (ℓ : Fin r → ℕ) (hℓ : ∀ i, 1 ≤ ℓ i) :
    IsGreatest
      {k | ∃ s : Finset ((i : Fin r) → Fin (ℓ i)),
        IsAntichain (· ≤ ·) (s : Set ((i : Fin r) → Fin (ℓ i))) ∧ #s = k}
      #{x : (i : Fin r) → Fin (ℓ i) | ∑ i, (x i : ℕ) = (∑ i, (ℓ i - 1)) / 2} := by
  refine ⟨⟨_, ?_, rfl⟩, ?_⟩
  · rw [coe_filter_univ]
    exact isAntichain_level_pi_fin ℓ _
  · rintro _ ⟨s, hs, rfl⟩
    exact (hasSymmetricChainDecomposition_pi_fin ℓ hℓ).card_le_card_filter_rank_half hs

namespace Grid

variable {p n : ℕ}

def middleLevelNumber (p n : ℕ) : ℕ :=
  #{w : Grid p n | digitSum w = n * (p - 1) / 2}

theorem middleLevelNumber_def (p n : ℕ) :
    middleLevelNumber p n = #{w : Grid p n | digitSum w = n * (p - 1) / 2} :=
  rfl

@[simp]
theorem middleLevelNumber_zero_right (p : ℕ) : middleLevelNumber p 0 = 1 := by
  rw [middleLevelNumber_def, filter_true_of_mem fun w _ => by simp, card_univ, card, pow_zero]

@[simp]
theorem middleLevelNumber_zero_succ (n : ℕ) : middleLevelNumber 0 (n + 1) = 0 := by
  rw [middleLevelNumber_def, card_eq_zero, filter_eq_empty_iff]
  exact fun w => (w 0).elim0

theorem card_le_middleLevelNumber (hp : 1 ≤ p) {s : Finset (Grid p n)}
    (hs : IsAntichain (· ≤ ·) (s : Set (Grid p n))) : #s ≤ middleLevelNumber p n :=
  (hasSymmetricChainDecomposition hp n).card_le_card_filter_rank_half hs

theorem isGreatest_card_antichain (hp : 1 ≤ p) (n : ℕ) :
    IsGreatest {k | ∃ s : Finset (Grid p n), IsAntichain (· ≤ ·) (s : Set (Grid p n)) ∧ #s = k}
      (middleLevelNumber p n) := by
  refine ⟨⟨_, ?_, rfl⟩, ?_⟩
  · rw [coe_filter_univ]
    exact isAntichain_level_pi_fin (fun _ => p) _
  · rintro _ ⟨s, hs, rfl⟩
    exact card_le_middleLevelNumber hp hs

theorem middleLevelNumber_pos (hp : 1 ≤ p) (n : ℕ) : 0 < middleLevelNumber p n := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  exact (hasSymmetricChainDecomposition hp n).card_filter_rank_half_pos

end Grid

end Erdos1162
end M269

section M273
namespace Erdos1162

variable {G : Type*} [Group G] {p : ℕ}

def orderedTransversal {t : ℕ} (x : Fin t → G) (b : Grid p t) : G :=
  (List.ofFn fun i => x i ^ (b i : ℕ)).prod

@[simp]
theorem orderedTransversal_zero (x : Fin 0 → G) (b : Grid p 0) : orderedTransversal x b = 1 := by
  simp [orderedTransversal]

theorem orderedTransversal_succ {t : ℕ} (x : Fin (t + 1) → G) (b : Grid p (t + 1)) :
    orderedTransversal x b =
      orderedTransversal (Fin.init x) (Fin.init b) * x (Fin.last t) ^ (b (Fin.last t) : ℕ) := by
  simp only [orderedTransversal, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, Fin.init]

@[simp]
theorem orderedTransversal_snoc {t : ℕ} (x : Fin (t + 1) → G) (u : Grid p t) (a : Fin p) :
    orderedTransversal x (Fin.snoc u a : Grid p (t + 1)) =
      orderedTransversal (Fin.init x) u * x (Fin.last t) ^ (a : ℕ) := by
  rw [orderedTransversal_succ, Fin.init_snoc, Fin.snoc_last]

namespace Grid

theorem toColex_lt_toColex_iff {t : ℕ} {b c : Grid p t} :
    toColex b < toColex c ↔ ∃ i, (∀ j, i < j → b j = c j) ∧ b i < c i :=
  Iff.rfl

theorem toColex_snoc_lt_toColex_snoc {t : ℕ} {u v : Grid p t} {a b : Fin p} :
    toColex (Fin.snoc u a : Grid p (t + 1)) < toColex (Fin.snoc v b : Grid p (t + 1)) ↔
      a < b ∨ a = b ∧ toColex u < toColex v := by
  rw [toColex_lt_toColex_iff, toColex_lt_toColex_iff]
  constructor
  · rintro ⟨i, hij, hi⟩
    induction i using Fin.lastCases with
    | last =>
      left
      simpa using hi
    | cast i =>
      right
      refine ⟨by simpa using hij (Fin.last t) (Fin.castSucc_lt_last i), i, fun j hj => ?_,
        by simpa using hi⟩
      simpa using hij j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
  · rintro (h | ⟨rfl, i, hij, hi⟩)
    · exact ⟨Fin.last t, fun j hj => absurd hj (Fin.le_last j).not_gt, by simpa using h⟩
    · refine ⟨i.castSucc, fun j hj => ?_, by simpa using hi⟩
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simpa using hij j (Fin.castSucc_lt_castSucc_iff.mp hj)

private theorem sum_mul_pow_lt {t : ℕ} (b : Grid p t) : ∑ i, (b i : ℕ) * p ^ (i : ℕ) < p ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hb : ∑ i : Fin t, (b i.castSucc : ℕ) * p ^ (i : ℕ) < p ^ t := ih (Fin.init b)
    have hp : (b (Fin.last t) : ℕ) + 1 ≤ p := (b (Fin.last t)).2
    have hmul := Nat.mul_le_mul_right (p ^ t) hp
    rw [add_one_mul] at hmul
    rw [Fin.sum_univ_castSucc, pow_succ, mul_comm (p ^ t) p]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

theorem toColex_lt_toColex_iff_sum_lt {t : ℕ} {b c : Grid p t} :
    toColex b < toColex c ↔ ∑ i, (b i : ℕ) * p ^ (i : ℕ) < ∑ i, (c i : ℕ) * p ^ (i : ℕ) := by
  induction t with
  | zero =>
    rw [Subsingleton.elim b c]
    exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  | succ t ih =>
    obtain ⟨u, a, rfl⟩ : ∃ (u : Grid p t) (a : Fin p), b = Fin.snoc u a :=
      ⟨Fin.init b, b (Fin.last t), (Fin.snoc_init_self b).symm⟩
    obtain ⟨v, a', rfl⟩ : ∃ (v : Grid p t) (a' : Fin p), c = Fin.snoc v a' :=
      ⟨Fin.init c, c (Fin.last t), (Fin.snoc_init_self c).symm⟩
    have hu := sum_mul_pow_lt u
    have hv := sum_mul_pow_lt v
    rw [toColex_snoc_lt_toColex_snoc, ih, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · have hmul := Nat.mul_le_mul_right (p ^ t) (show (a : ℕ) + 1 ≤ a' from h)
        rw [add_one_mul] at hmul
        omega
      · omega
    · intro h
      rcases lt_trichotomy a a' with h' | rfl | h'
      · exact Or.inl h'
      · exact Or.inr ⟨rfl, by omega⟩
      · have hmul := Nat.mul_le_mul_right (p ^ t) (show (a' : ℕ) + 1 ≤ a from h')
        rw [add_one_mul] at hmul
        omega

end Grid

namespace IsIndexStep

variable {N M : Subgroup G} {x : G}

private theorem mul_mul_inv_mem (hNM : IsIndexStep p N M) {g n : G} (hg : g ∈ M) (hn : n ∈ N) :
    g * n * g⁻¹ ∈ N := by
  have := hNM.normal
  exact Subgroup.mem_subgroupOf.mp
    (this.conj_mem ⟨n, hNM.le hn⟩ (Subgroup.mem_subgroupOf.mpr hn) ⟨g, hg⟩)

variable [hp : Fact p.Prime]

private theorem orderOf_mk_eq (hNM : IsIndexStep p N M) (hxM : x ∈ M) (hxN : x ∉ N) :
    haveI := hNM.normal
    Nat.card (M ⧸ N.subgroupOf M) = p ∧ ((⟨x, hxM⟩ : M) : M ⧸ N.subgroupOf M) ≠ 1 ∧
      orderOf ((⟨x, hxM⟩ : M) : M ⧸ N.subgroupOf M) = p := by
  have := hNM.normal
  have hQ : Nat.card (M ⧸ N.subgroupOf M) = p := by
    rw [← Subgroup.index_eq_card]
    exact hNM.relIndex_eq
  have hx1 : ((⟨x, hxM⟩ : M) : M ⧸ N.subgroupOf M) ≠ 1 := by
    rwa [Ne, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact ⟨hQ, hx1, orderOf_eq_prime (hQ ▸ pow_card_eq_one') hx1⟩

private theorem exists_mul_inv_pow_mem (hNM : IsIndexStep p N M) (hxM : x ∈ M) (hxN : x ∉ N)
    {y : G} (hy : y ∈ M) : ∃ j : Fin p, y * (x ^ (j : ℕ))⁻¹ ∈ N := by
  classical
  have := hNM.normal
  obtain ⟨hQ, hx1, hord⟩ := hNM.orderOf_mk_eq hxM hxN
  have : Finite (M ⧸ N.subgroupOf M) := Nat.finite_of_card_ne_zero (hQ ▸ hp.out.ne_zero)
  obtain ⟨j, hj, hjy⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
    (mem_zpowers_of_prime_card hQ hx1 (g' := ((⟨y, hy⟩ : M) : M ⧸ N.subgroupOf M))))
  rw [Finset.mem_range, hord] at hj
  refine ⟨⟨j, hj⟩, ?_⟩
  rw [← QuotientGroup.mk_pow, eq_comm, QuotientGroup.eq_iff_div_mem,
    Subgroup.mem_subgroupOf] at hjy
  simpa [div_eq_mul_inv] using hjy

private theorem eq_of_pow_mul_inv_pow_mem (hNM : IsIndexStep p N M) (hxM : x ∈ M) (hxN : x ∉ N)
    {i j : Fin p} (h : x ^ (i : ℕ) * (x ^ (j : ℕ))⁻¹ ∈ N) : i = j := by
  have := hNM.normal
  obtain ⟨-, -, hord⟩ := hNM.orderOf_mk_eq hxM hxN
  refine Fin.ext (pow_injOn_Iio_orderOf (x := ((⟨x, hxM⟩ : M) : M ⧸ N.subgroupOf M))
    (by rw [Set.mem_Iio, hord]; exact i.2) (by rw [Set.mem_Iio, hord]; exact j.2) ?_)
  change ((⟨x, hxM⟩ : M) : M ⧸ N.subgroupOf M) ^ (i : ℕ) = _ ^ (j : ℕ)
  rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow, QuotientGroup.eq_iff_div_mem,
    Subgroup.mem_subgroupOf]
  simpa [div_eq_mul_inv] using h

end IsIndexStep

variable {H L : Subgroup G} {t : ℕ}

private theorem init_mem_init_succ {K : Fin (t + 2) → Subgroup G} {x : Fin (t + 1) → G}
    (hxK : ∀ i, x i ∈ K i.succ) (i : Fin t) : Fin.init x i ∈ Fin.init K i.succ := by
  change x i.castSucc ∈ K i.succ.castSucc
  rw [← Fin.succ_castSucc]
  exact hxK i.castSucc

theorem orderedTransversal_mem {K : Fin (t + 1) → Subgroup G} {x : Fin t → G}
    (hK : IsIndexChain p H L K) (hxK : ∀ i, x i ∈ K i.succ) (b : Grid p t) :
    orderedTransversal x b ∈ L :=
  L.list_prod_mem fun y hy => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hy
    exact pow_mem (hK.apply_le i.succ (hxK i)) _

variable [Fact p.Prime]

theorem exists_mul_orderedTransversal_eq {K : Fin (t + 1) → Subgroup G} {x : Fin t → G}
    (hK : IsIndexChain p H L K) (hxK : ∀ i, x i ∈ K i.succ) (hxK' : ∀ i, x i ∉ K i.castSucc)
    {y : G} (hy : y ∈ L) : ∃ h ∈ H, ∃ b : Grid p t, h * orderedTransversal x b = y := by
  induction t generalizing L y with
  | zero =>
    have hHL : H = L := hK.apply_zero.symm.trans hK.apply_last
    exact ⟨y, hHL ▸ hy, Fin.elim0, by rw [orderedTransversal_zero, mul_one]⟩
  | succ t ih =>
    obtain ⟨j, hj⟩ := hK.isIndexStep_last.exists_mul_inv_pow_mem
      (hK.apply_le _ (hxK (Fin.last t))) (hxK' (Fin.last t)) hy
    obtain ⟨h, hh, b, hb⟩ :=
      ih hK.init (init_mem_init_succ hxK) (fun i => hxK' i.castSucc) hj
    refine ⟨h, hh, Fin.snoc b j, ?_⟩
    rw [orderedTransversal_snoc, ← mul_assoc, hb, inv_mul_cancel_right]

theorem eq_of_orderedTransversal_mul_inv_mem {K : Fin (t + 1) → Subgroup G} {x : Fin t → G}
    (hK : IsIndexChain p H L K) (hxK : ∀ i, x i ∈ K i.succ) (hxK' : ∀ i, x i ∉ K i.castSucc)
    {b c : Grid p t} (h : orderedTransversal x b * (orderedTransversal x c)⁻¹ ∈ H) : b = c := by
  induction t generalizing L with
  | zero => exact Subsingleton.elim b c
  | succ t ih =>
    rw [orderedTransversal_succ x b, orderedTransversal_succ x c] at h
    have hu := orderedTransversal_mem hK.init (init_mem_init_succ hxK) (Fin.init b)
    have hv := orderedTransversal_mem hK.init (init_mem_init_succ hxK) (Fin.init c)
    have hpow : x (Fin.last t) ^ (b (Fin.last t) : ℕ) * (x (Fin.last t) ^ (c (Fin.last t) : ℕ))⁻¹ ∈
        K (Fin.last t).castSucc := by
      have hmem := mul_mem (mul_mem (inv_mem hu) (hK.init.le h)) hv
      have heq : x (Fin.last t) ^ (b (Fin.last t) : ℕ) *
          (x (Fin.last t) ^ (c (Fin.last t) : ℕ))⁻¹ =
          (orderedTransversal (Fin.init x) (Fin.init b))⁻¹ *
            (orderedTransversal (Fin.init x) (Fin.init b) *
              x (Fin.last t) ^ (b (Fin.last t) : ℕ) *
              (orderedTransversal (Fin.init x) (Fin.init c) *
                x (Fin.last t) ^ (c (Fin.last t) : ℕ))⁻¹) *
            orderedTransversal (Fin.init x) (Fin.init c) := by
        group
      rw [heq]
      exact hmem
    have hlast := hK.isIndexStep_last.eq_of_pow_mul_inv_pow_mem
      (hK.apply_le _ (hxK (Fin.last t))) (hxK' (Fin.last t)) hpow
    have hinit : Fin.init b = Fin.init c := by
      refine ih hK.init (init_mem_init_succ hxK) (fun i => hxK' i.castSucc) ?_
      rw [hlast] at h
      have heq : orderedTransversal (Fin.init x) (Fin.init b) *
          (orderedTransversal (Fin.init x) (Fin.init c))⁻¹ =
          orderedTransversal (Fin.init x) (Fin.init b) * x (Fin.last t) ^ (c (Fin.last t) : ℕ) *
            (orderedTransversal (Fin.init x) (Fin.init c) *
              x (Fin.last t) ^ (c (Fin.last t) : ℕ))⁻¹ := by
        group
      rw [heq]
      exact h
    rw [← Fin.snoc_init_self b, ← Fin.snoc_init_self c, hinit, hlast]

theorem bijective_rightCoset_orderedTransversal {K : Fin (t + 1) → Subgroup G} {x : Fin t → G}
    (hK : IsIndexChain p H L K) (hxK : ∀ i, x i ∈ K i.succ) (hxK' : ∀ i, x i ∉ K i.castSucc) :
    Function.Bijective fun b : Grid p t =>
      Quotient.mk (QuotientGroup.rightRel (H.subgroupOf L))
        ⟨orderedTransversal x b, orderedTransversal_mem hK hxK b⟩ := by
  refine ⟨fun b c hbc => ?_, fun q => ?_⟩
  · have hrel := QuotientGroup.rightRel_apply.mp (Quotient.exact hbc)
    exact (eq_of_orderedTransversal_mul_inv_mem hK hxK hxK'
      (Subgroup.mem_subgroupOf.mp hrel)).symm
  · induction q using Quotient.inductionOn with
    | h y =>
      obtain ⟨h, hh, b, hb⟩ := exists_mul_orderedTransversal_eq hK hxK hxK' y.2
      refine ⟨b, Quotient.sound (QuotientGroup.rightRel_apply.mpr
        (Subgroup.mem_subgroupOf.mpr ?_))⟩
      change (y : G) * (orderedTransversal x b)⁻¹ ∈ H
      rwa [← hb, mul_inv_cancel_right]

theorem exists_orderedTransversal_mul_inv_mul_eq {K : Fin (t + 1) → Subgroup G} {x : Fin t → G}
    (hK : IsIndexChain p H L K) (hxK : ∀ i, x i ∈ K i.succ) (hxK' : ∀ i, x i ∉ K i.castSucc)
    {b c d : Grid p t} (hdb : toColex d < toColex b) (hbc : b ≤ c) :
    ∃ h ∈ H, ∃ e : Grid p t, toColex e < toColex c ∧
      orderedTransversal x d * (orderedTransversal x b)⁻¹ * orderedTransversal x c =
        h * orderedTransversal x e := by
  induction t generalizing L with
  | zero => exact absurd hdb (Subsingleton.elim d b ▸ lt_irrefl _)
  | succ t ih =>
    obtain ⟨d, δ, rfl⟩ : ∃ (d' : Grid p t) (δ : Fin p), d = Fin.snoc d' δ :=
      ⟨Fin.init d, d (Fin.last t), (Fin.snoc_init_self d).symm⟩
    obtain ⟨b, β, rfl⟩ : ∃ (b' : Grid p t) (β : Fin p), b = Fin.snoc b' β :=
      ⟨Fin.init b, b (Fin.last t), (Fin.snoc_init_self b).symm⟩
    obtain ⟨c, γ, rfl⟩ : ∃ (c' : Grid p t) (γ : Fin p), c = Fin.snoc c' γ :=
      ⟨Fin.init c, c (Fin.last t), (Fin.snoc_init_self c).symm⟩
    have hbc' : b ≤ c := fun i => by simpa using hbc i.castSucc
    have hβγ : (β : ℕ) ≤ γ := by simpa using hbc (Fin.last t)
    have hK' := hK.init
    have hxK₀ := init_mem_init_succ hxK
    have hxK₀' : ∀ i : Fin t, Fin.init x i ∉ Fin.init K i.castSucc := fun i => hxK' i.castSucc
    rw [Grid.toColex_snoc_lt_toColex_snoc] at hdb
    simp only [orderedTransversal_snoc]
    rcases hdb with hδβ | ⟨rfl, hdb⟩
    · 

      have hδβ : (δ : ℕ) < β := hδβ
      obtain ⟨m, hm⟩ : ∃ m, (γ : ℕ) = β + m := ⟨γ - β, by omega⟩
      have hε : (δ : ℕ) + m < p := by have := γ.2; omega
      have hyL : x (Fin.last t) ∈ L := hK.apply_le _ (hxK (Fin.last t))
      have hgL : x (Fin.last t) ^ (δ : ℕ) * (x (Fin.last t) ^ (β : ℕ))⁻¹ ∈ L :=
        mul_mem (pow_mem hyL _) (inv_mem (pow_mem hyL _))
      have hE : (orderedTransversal (Fin.init x) b)⁻¹ * orderedTransversal (Fin.init x) c ∈
          K (Fin.last t).castSucc :=
        mul_mem (inv_mem (orderedTransversal_mem hK' hxK₀ b)) (orderedTransversal_mem hK' hxK₀ c)
      obtain ⟨h, hh, e, he⟩ := exists_mul_orderedTransversal_eq hK' hxK₀ hxK₀'
        (mul_mem (orderedTransversal_mem hK' hxK₀ d) (hK.isIndexStep_last.mul_mul_inv_mem hgL hE))
      refine ⟨h, hh, Fin.snoc e ⟨δ + m, hε⟩, ?_, ?_⟩
      · rw [Grid.toColex_snoc_lt_toColex_snoc]
        left
        change (δ : ℕ) + m < γ
        omega
      · rw [orderedTransversal_snoc, ← mul_assoc h, he, hm, pow_add, pow_add]
        group
    · 
      obtain ⟨h, hh, e, hec, he⟩ := ih hK' hxK₀ hxK₀' hdb hbc'
      refine ⟨h, hh, Fin.snoc e γ, ?_, ?_⟩
      · rw [Grid.toColex_snoc_lt_toColex_snoc]
        exact Or.inr ⟨rfl, hec⟩
      · rw [orderedTransversal_snoc, ← mul_assoc h, ← he]
        group

end Erdos1162
end M273
