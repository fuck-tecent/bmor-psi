import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P22
import Conjectures.Erdos.P1162.P28
import Conjectures.Erdos.P1162.P29
import Conjectures.Erdos.P1162.P32
import Conjectures.Erdos.P1162.P35
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M194
open Equiv MulAction

namespace Erdos1162

open BinaryPermutationGeneration

def RegularEightSeedBound : Prop :=
  ∀ M : Submodule (ZMod 2) (BitVec 3 → ZMod 2),
    (∀ b (v : BitVec 3 → ZMod 2), v ∈ M → (fun i => v (b ^^^ i)) ∈ M) →
    ∃ a : Fin 3 → M, Submodule.span (ZMod 2)
      (Set.range fun p : BitVec 3 × Fin 3 => fun i => (a p.2).val (p.1 ^^^ i)) = M

variable {X I : Type} {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I)

private theorem normalSpace_stable_under_top (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel) :
    Stable F.blockPerm.range (F.normalSpace N hN) := by
  intro t v hv
  obtain ⟨g,rfl⟩ := F.blockPerm.rangeRestrict_surjective t
  change ∃ k : N, F.displacement (⟨k.val,hN k.property⟩ : F.blockKernel) = v at hv
  obtain ⟨k,rfl⟩ := hv
  let a : F.blockKernel := ⟨k.val,hN k.property⟩
  let b : N := ⟨g*k.val*g⁻¹,(inferInstance : N.Normal).conj_mem _ k.property g⟩
  refine ⟨b,?_⟩
  funext i
  change F.displacement (MulAut.conjNormal g a) i = F.displacement a (((F.blockPerm g)⁻¹) i)
  rw [MulAut.conjNormal_apply]
  exact F.displacement_conj g a.2 i

theorem CyclicBlockCoordinates.normalGen_le_of_top_module_seeds (N : Subgroup U) [N.Normal]
    (hN : N ≤ F.blockKernel) {d : ℕ} (h : Generated F.blockPerm.range (F.normalSpace N hN) d) : normalGenerationNumber N ≤ d := by
  obtain ⟨a,ha⟩ := h
  have hmem (L : Subgroup U) (hL : L ≤ F.blockKernel) (v : I → ZMod 2) :
      v ∈ F.normalSpace L hL ↔ ∃ k : L, F.displacement (⟨k.val,hL k.property⟩ : F.blockKernel) = v :=
    Iff.rfl
  choose x hx using fun i => (hmem N hN (a i).val).mp (a i).property
  let z : Fin d → U := fun i => (x i).val
  let H := Subgroup.normalClosure (Set.range z)
  have hHN : H ≤ N := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    exact (x i).property
  have hHK : H ≤ F.blockKernel := hHN.trans hN
  have hspan : F.normalSpace N hN ≤ F.normalSpace H hHK := by
    apply ha.ge.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,i⟩,rfl⟩
    apply normalSpace_stable_under_top F H hHK g (a i).val
    exact (hmem H hHK _).mpr
      ⟨⟨z i,Subgroup.subset_normalClosure (Set.mem_range_self i)⟩,hx i⟩
  apply Erdos1162.normalGenerationNumber_le (f := z)
  apply le_antisymm hHN
  intro n hn
  let kn : F.blockKernel := ⟨n,hN hn⟩
  have hv : F.displacement kn ∈ F.normalSpace H hHK :=
    hspan ((hmem N hN _).mpr ⟨⟨n,hn⟩,rfl⟩)
  obtain ⟨y,hy⟩ := (hmem H hHK _).mp hv
  have hy' : (⟨y.val,hHK y.property⟩ : F.blockKernel) = kn :=
    F.displacementVector_injective (congrArg Multiplicative.ofAdd hy)
  have he : y.val = n := congrArg Subtype.val hy'
  exact he ▸ y.property

theorem generated_of_xor_chart {K : Type*} [Group K] [MulAction K I]
    (e : I ≃ BitVec 3) (c : K → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable K M)
    (hRegular : RegularEightSeedBound) : Generated K M 3 := by
  let L : (I → ZMod 2) ≃ₗ[ZMod 2] (BitVec 3 → ZMod 2) :=
    { toFun := fun v i => v (e.symm i)
      invFun := fun w i => w (e i)
      left_inv := fun v => funext fun i => congrArg v (e.symm_apply_apply i)
      right_inv := fun v => funext fun i => congrArg v (e.apply_symm_apply i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let W := M.map L.toLinearMap
  have hcompat (g : K) (v : I → ZMod 2) :
      L (shift g v) = fun i => L v (c g⁻¹ ^^^ i) := by
    funext i
    change v (g⁻¹ • e.symm i) = v (e.symm (c g⁻¹ ^^^ i))
    apply congrArg v
    apply e.injective
    rw [he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have hW (b : BitVec 3) (v : BitVec 3 → ZMod 2) (hv : v ∈ W) :
      (fun i => v (b ^^^ i)) ∈ W := by
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hv
    obtain ⟨g,hg⟩ := hc b
    refine Submodule.mem_map.mpr ⟨shift g⁻¹ u,hM _ _ hu,?_⟩
    change L (shift g⁻¹ u) = fun i => L u (b ^^^ i)
    rw [hcompat,inv_inv,hg]
  obtain ⟨b,hb⟩ := hRegular W hW
  have hseed (i : Fin 3) : ∃ a : M, L a.val = (b i).val := by
    obtain ⟨v,hv,heq⟩ := Submodule.mem_map.mp (b i).property
    exact ⟨⟨v,hv⟩,heq⟩
  choose a ha using hseed
  refine ⟨a,?_⟩
  apply Submodule.map_injective_of_injective (f := L.toLinearMap) L.injective
  change Submodule.map L.toLinearMap
    (Submodule.span (ZMod 2) (Set.range fun p : K × Fin 3 => shift p.1 (a p.2).val)) = W
  rw [Submodule.map_span,← hb]
  congr 1
  ext v
  constructor
  · rintro ⟨_,⟨⟨g,i⟩,rfl⟩,rfl⟩
    refine ⟨⟨c g⁻¹,i⟩,?_⟩
    change (fun j => (b i).val (c g⁻¹ ^^^ j)) = L (shift g (a i).val)
    rw [hcompat,ha]
  · rintro ⟨⟨w,i⟩,rfl⟩
    obtain ⟨g,hg⟩ := hc w
    refine ⟨shift g⁻¹ (a i).val,⟨⟨g⁻¹,i⟩,rfl⟩,?_⟩
    change L (shift g⁻¹ (a i).val) = fun j => (b i).val (w ^^^ j)
    rw [hcompat,inv_inv,hg,ha]

theorem CyclicBlockCoordinates.normalGen_le_three_of_elementary_eight_top
    (hRegular : RegularEightSeedBound) (F : CyclicBlockCoordinates U 2 (Fin 8))
    [IsPretransitive F.blockPerm.range (Fin 8)] (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel) : normalGenerationNumber N ≤ 3 := by
  have ht (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨g,rfl⟩ := F.blockPerm.rangeRestrict_surjective t
    exact Subtype.ext (hsq g)
  obtain ⟨e,c,hc,he⟩ := elementaryEight_xor_chart (0 : Fin 8) (by simp) ht
  apply F.normalGen_le_of_top_module_seeds N hN
  exact generated_of_xor_chart e c hc he _ (normalSpace_stable_under_top F N hN) hRegular

end Erdos1162
end M194

section M211
namespace Erdos1162

open Equiv Subgroup ExtraspecialBlock

private theorem eight_div_four_add (i : ℕ) : ((8 : ℕ) : ℝ) / 4 + (i : ℝ) = ((2 + i : ℕ) : ℝ) := by
  push_cast
  ring

private theorem isPretransitive_of_forall {G : Subgroup (Perm (Fin 8))}
    (hGt : ∀ x y : Fin 8, ∃ g ∈ G, g x = y) : MulAction.IsPretransitive G (Fin 8) :=
  ⟨fun x y => by
    obtain ⟨g, hg, h⟩ := hGt x y
    exact ⟨⟨g, hg⟩, h⟩⟩

private theorem four_le_normalGenerationNumber_top_multiplicative :
    4 ≤ normalGenerationNumber (⊤ : Subgroup (Multiplicative (Fin 4 → ZMod 2))) := by
  obtain ⟨f, hf⟩ := exists_normalClosure_range_eq_of_normalGenerationNumber_le
    (N := (⊤ : Subgroup (Multiplicative (Fin 4 → ZMod 2)))) le_rfl
  have hcl : Subgroup.closure (Set.range f) = ⊤ :=
    eq_top_iff.mpr (hf.symm.le.trans (normalClosure_le_normal subset_closure))

  have hmem : ∀ x ∈ Subgroup.closure (Set.range f), Multiplicative.toAdd x ∈
      Submodule.span (ZMod 2) (Set.range (Multiplicative.toAdd ∘ f)) := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | one => exact Submodule.zero_mem _
    | mul x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | inv x _ hx => exact Submodule.neg_mem _ hx
  have hspan : Submodule.span (ZMod 2) (Set.range (Multiplicative.toAdd ∘ f)) = ⊤ :=
    eq_top_iff.mpr fun v _ => hmem (Multiplicative.ofAdd v) (by rw [hcl]; exact mem_top _)
  have h4 := finrank_range_le_card (R := ZMod 2) (Multiplicative.toAdd ∘ f)
  rwa [Set.finrank, hspan, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h4

private theorem four_le_normalGenerationNumber_top_of_map_conj_eq_finBlock
    {G : Subgroup (Perm (Fin 8))} {p : Perm (Fin 8)}
    (hp : G.map (MulAut.conj p).toMonoidHom = finBlock) :
    4 ≤ normalGenerationNumber (⊤ : Subgroup G) := by
  let e : G ≃* finBlock := (G.equivMapOfInjective _ (MulAut.conj p).injective).trans
    (MulEquiv.subgroupCongr hp)
  have hE : 4 ≤ normalGenerationNumber (⊤ : Subgroup finBlock) := by
    refine four_le_normalGenerationNumber_top_multiplicative.trans ?_
    have h := normalGenerationNumber_map_le finQuotient finQuotient_surjective
      (⊤ : Subgroup finBlock)
    rwa [← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr finQuotient_surjective] at h
  rwa [← normalGenerationNumber_map_equiv e, map_top_of_surjective _ e.surjective]

private theorem map_conj_eq_finBlock_or_normalGenerationNumber_le_two
    {G : Subgroup (Perm (Fin 8))} (hG : IsPGroup 2 G) (hGt : ∀ x y : Fin 8, ∃ g ∈ G, g x = y) :
    (∃ p : Perm (Fin 8), G.map (MulAut.conj p).toMonoidHom = finBlock) ∨
      ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → normalGenerationNumber N ≤ 2 := by
  have := isPretransitive_of_forall hGt
  obtain ⟨p, H, e, he, hH⟩ := TreeSylowEight.transport_ambient G hG
  obtain ⟨gm, hgm, hmH⟩ := TreeSylowEight.fast_census_complete H
  by_cases hexc : gm = TreeSylowEight.exceptionalSectionMask
  · subst hexc
    exact Or.inl ⟨p, (TreeSylowEight.map_eq_conj_of_transport e he).symm.trans
      (TreeSylowEight.finBlock_of_exceptional_mask hmH.symm)⟩
  · refine Or.inr fun N hN hNG => ?_
    let P := N.map (e : G →* H)
    have hP : P.Normal := hN.map _ e.surjective
    obtain ⟨nm, hnm, hmP⟩ := TreeSylowEight.fast_census_complete (P.map H.subtype)
    have hne : nm ≠ gm := by
      rintro rfl
      apply hNG
      apply map_injective (f := (e : G →* H)) e.injective
      exact (TreeSylowEight.normal_eq_top_of_same_mask P hmH.symm hmP.symm).trans
        (map_top_of_surjective _ e.surjective).symm
    rw [← normalGenerationNumber_map_equiv e N]
    exact TreeSylowEight.normalGen_le_two_of_proper_nonexceptional_members P hH hmH.symm
      hmP.symm hgm hnm hne hexc

theorem normalGenerationNumber_le_four_of_degree_eight {G : Subgroup (Perm (Fin 8))}
    (hG : IsPGroup 2 G) (hGt : ∀ x y : Fin 8, ∃ g ∈ G, g x = y) (N : Subgroup G)
    [hN : N.Normal] : normalGenerationNumber N ≤ 4 := by
  have := isPretransitive_of_forall hGt
  have : Group.IsNilpotent G := hG.isNilpotent
  rcases degreeEight_normalGen_le_three_or_conj_finBlock G hG N with h | ⟨rfl, -⟩
  · omega
  · rw [normalGenerationNumber_top_eq_rank]
    exact degreeEight_rank_le_four G hG

theorem normalGenerationNumber_le_two_or_map_conj_eq_finBlock {G : Subgroup (Perm (Fin 8))}
    (hG : IsPGroup 2 G) (hGt : ∀ x y : Fin 8, ∃ g ∈ G, g x = y) (N : Subgroup G)
    [hN : N.Normal] (hNG : N ≠ ⊤) :
    normalGenerationNumber N ≤ 2 ∨
      ∃ p : Perm (Fin 8), G.map (MulAut.conj p).toMonoidHom = finBlock := by
  rcases map_conj_eq_finBlock_or_normalGenerationNumber_le_two hG hGt with h | h
  · exact Or.inr h
  · exact Or.inl (h N hN hNG)

theorem eq_top_of_hasExcess_one_of_degree_eight {G : Subgroup (Perm (Fin 8))}
    (hG : IsPGroup 2 G) (hGt : ∀ x y : Fin 8, ∃ g ∈ G, g x = y) (hex : HasExcess G 8 1)
    (N : Subgroup G) [N.Normal] (hN : 2 < normalGenerationNumber N) : N = ⊤ := by
  rcases map_conj_eq_finBlock_or_normalGenerationNumber_le_two hG hGt with ⟨p, hp⟩ | hbound
  · 
    have h4 := four_le_normalGenerationNumber_top_of_map_conj_eq_finBlock hp
    have hex2 : HasExcess G 8 2 := by
      refine ⟨⟨⊤, inferInstance, ?_⟩, fun W hW => ?_⟩
      · rw [eight_div_four_add, Nat.cast_inj]
        have := normalGenerationNumber_le_four_of_degree_eight hG hGt (⊤ : Subgroup G)
        omega
      · rw [eight_div_four_add, Nat.cast_le]
        exact normalGenerationNumber_le_four_of_degree_eight hG hGt W
    exact absurd (hex.unique hex2) (by decide)
  · 
    by_contra hNt
    have := hbound N inferInstance hNt
    omega

theorem hasExcess_one_or_hasExcess_two_of_degree_eight {G : Subgroup (Perm (Fin 8))}
    (hG : IsPGroup 2 G) (hGt : ∀ x y : Fin 8, ∃ g ∈ G, g x = y) (N : Subgroup G)
    [hN : N.Normal] (hN2 : 2 < normalGenerationNumber N) :
    HasExcess G 8 1 ∨ HasExcess G 8 2 := by
  have h4 (W : Subgroup G) (hW : W.Normal) : normalGenerationNumber W ≤ 4 :=
    normalGenerationNumber_le_four_of_degree_eight hG hGt W
  by_cases hV : ∃ V : Subgroup G, V.Normal ∧ normalGenerationNumber V = 4
  · 
    obtain ⟨V, hVn, hV4⟩ := hV
    refine Or.inr ⟨⟨V, hVn, ?_⟩, fun W hW => ?_⟩
    · rw [eight_div_four_add, hV4]
    · rw [eight_div_four_add, Nat.cast_le]
      exact h4 W hW
  · 
    push Not at hV
    have hle3 (W : Subgroup G) (hW : W.Normal) : normalGenerationNumber W ≤ 3 := by
      have := h4 W hW
      have := hV W hW
      omega
    have hN3 : normalGenerationNumber N = 3 := by
      have := hle3 N hN
      omega
    refine Or.inl ⟨⟨N, hN, ?_⟩, fun W hW => ?_⟩
    · rw [eight_div_four_add, hN3]
    · rw [eight_div_four_add, Nat.cast_le]
      exact hle3 W hW

theorem eq_bot_and_card_center_eq_two_of_hasExcess_two {G : Subgroup (Perm (Fin 8))}
    (hG : IsPGroup 2 G) (hGt : ∀ x y : Fin 8, ∃ g ∈ G, g x = y) (hex : HasExcess G 8 2)
    (N : Subgroup G) [N.Normal] (hQ : ¬IsMulCommutative (G ⧸ N)) :
    N = ⊥ ∧ Nat.card (center (G ⧸ N)) = 2 ∧ Nat.card (commutator (G ⧸ N)) = 2 := by
  have := isPretransitive_of_forall hGt
  obtain ⟨⟨V, hVn, hV⟩, -⟩ := hex
  rw [eight_div_four_add, Nat.cast_inj] at hV
  exact degreeEight_quotient_center_commutator_card_two G hG V N hV.ge hQ

theorem commutatorLog_add_three_mul_centralizerLog_of_hasExcess_two
    {G : Subgroup (Perm (Fin 8))} (hG : IsPGroup 2 G) (hGt : ∀ x y : Fin 8, ∃ g ∈ G, g x = y)
    (hex : HasExcess G 8 2) (N : Subgroup G) [N.Normal] (hQ : ¬IsMulCommutative (G ⧸ N)) :
    commutatorLog (⊤ : Subgroup (G ⧸ N)) + 3 * centralizerLog (⊤ : Subgroup (G ⧸ N)) = 8 / 2 ∧
      centralizerLog (⊤ : Subgroup (G ⧸ N)) ≤ 8 / 4 := by
  obtain ⟨-, hZ, hC⟩ := eq_bot_and_card_center_eq_two_of_hasExcess_two hG hGt hex N hQ
  rw [commutatorLog_top, centralizerLog_top, hZ, hC, Nat.cast_ofNat,
    Real.logb_self_eq_one one_lt_two]
  norm_num

end Erdos1162
end M211

section M237
open scoped commutatorElement

namespace Erdos1162.BinaryNormalF

local instance {G : Type} [Group G] [Finite G] : Finite (Group.Abelianization G) :=
  inferInstanceAs (Finite (G ⧸ commutator G))

private theorem denominator_top_eq_squares (A : Type*) [CommGroup A] :
    relativeBurnsideDenominator (⊤ : Subgroup A) = (powMonoidHom (α := A) 2).range := by
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_
  · rintro _ (⟨⟨a, b⟩, rfl⟩ | ⟨b, rfl⟩)
    · refine ⟨1, ?_⟩
      rw [map_one, eq_comm, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _
    · exact ⟨(b : A), rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact Subgroup.subset_normalClosure (Or.inr ⟨⟨a, Subgroup.mem_top a⟩, rfl⟩)

theorem card_abelianization_sq_ker {G : Type} [Group G] [Finite G] (hG : IsPGroup 2 G) :
    Nat.card (powMonoidHom (α := Group.Abelianization G) 2).ker = 2 ^ Group.rank G := by
  have : Group.IsNilpotent G := hG.isNilpotent
  have hof : Function.Surjective (Group.Abelianization.of (G := G)) := QuotientGroup.mk_surjective
  have hcomm : (Group.Abelianization.of (G := G)).ker ≤ relativeBurnsideDenominator ⊤ := by
    rw [Group.Abelianization.ker_of, commutator_def]
    exact commutator_le_relativeBurnsideDenominator ⊤ ⊤
  have himage : (relativeBurnsideDenominator (⊤ : Subgroup G)).map Group.Abelianization.of =
      (powMonoidHom (α := Group.Abelianization G) 2).range := by
    rw [map_relativeBurnsideDenominator_of_surjective _ hof ⊤, Subgroup.map_top_of_surjective _ hof]
    exact denominator_top_eq_squares _
  have hidx : (powMonoidHom (α := Group.Abelianization G) 2).range.index = 2 ^ Group.rank G := by
    rw [← himage, ← Subgroup.index_comap_of_surjective _ hof, Subgroup.comap_map_eq_self hcomm,
      ← Subgroup.relIndex_top_right, relativeBurnside_relIndex_eq_pow_normalGen hG,
      normalGenerationNumber_top_eq_rank]
  have hker := Subgroup.card_ker_mul_card_range (powMonoidHom (α := Group.Abelianization G) 2)
  have hrange := (powMonoidHom (α := Group.Abelianization G) 2).range.card_mul_index
  rw [← hidx]
  refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (powMonoidHom (α := Group.Abelianization G)
    2).range)) ?_
  rw [hker, mul_comm, hrange]

private theorem normalGen_abelianization_sq_ker {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) :
    normalGenerationNumber (powMonoidHom (α := Group.Abelianization G) 2).ker = Group.rank G := by
  have hof : Function.Surjective (Group.Abelianization.of (G := G)) := QuotientGroup.mk_surjective
  have hA : IsPGroup 2 (Group.Abelianization G) := hG.of_surjective _ hof
  have hbot : relativeBurnsideDenominator (powMonoidHom (α := Group.Abelianization G) 2).ker = ⊥ := by
    refine le_bot_iff.mp (Subgroup.normalClosure_le_normal ?_)
    rintro _ (⟨⟨a, b⟩, rfl⟩ | ⟨b, rfl⟩)
    · rw [SetLike.mem_coe, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _
    · exact Subgroup.mem_bot.mpr (MonoidHom.mem_ker.mp b.property)
  have h := relativeBurnside_relIndex_eq_pow_normalGen hA
    (powMonoidHom (α := Group.Abelianization G) 2).ker
  rw [hbot, Subgroup.relIndex_bot_left, card_abelianization_sq_ker hG] at h
  exact (Nat.pow_right_injective le_rfl h).symm

theorem abelianization_sq_eq_one_of_normalGenerationGap {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G)
    (hgap : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → normalGenerationNumber N < Group.rank G) :
    ∀ a : Group.Abelianization G, a ^ 2 = 1 := by
  classical
  intro a
  by_contra ha
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite (Group.Abelianization G)
  obtain ⟨i, hi⟩ : ∃ i, (e a i) ^ 2 ≠ 1 := by
    by_contra! h
    apply ha
    apply e.injective
    rw [map_pow, map_one]
    exact funext h
  let C := Multiplicative (ZMod (n i))
  let B := (j : {j // j ≠ i}) → Multiplicative (ZMod (n j))
  let split : ((j : ι) → Multiplicative (ZMod (n j))) ≃* C × B :=
    { Equiv.piSplitAt i _ with map_mul' := fun _ _ => rfl }
  let f := Group.Abelianization.of (G := G)
  have hf : Function.Surjective f := QuotientGroup.mk_surjective
  let q := (e.trans split).toMonoidHom.comp f
  have hq : Function.Surjective q := (e.trans split).surjective.comp hf
  have hP := hG.of_surjective q hq
  have : Finite (C × B) := Finite.of_surjective q hq
  have hfst : Function.Surjective (MonoidHom.fst C B) := fun c => ⟨(c, 1), rfl⟩
  have : Finite C := Finite.of_surjective _ hfst
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hC := hP.of_surjective _ hfst
  obtain ⟨k, hk⟩ := hC.exists_orderOf_eq_pow (Multiplicative.ofAdd (1 : ZMod (n i)))
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at hk
  have hk₁ : k ≠ 0 := by
    intro h
    rw [h, pow_zero] at hk
    exact (lt_irrefl 1) (hk ▸ hn i)
  have hk₂ : k ≠ 1 := by
    intro h
    rw [h, pow_one] at hk
    apply hi
    apply orderOf_dvd_iff_pow_eq_one.mp
    have hc : Nat.card C = 2 := (Nat.card_zmod (n i)).trans hk
    calc
      orderOf (e a i) ∣ Nat.card C := orderOf_dvd_natCard _
      _ ∣ 2 := by rw [hc]
  have hcard : 4 ∣ Nat.card C := by
    change 4 ∣ Nat.card (ZMod (n i))
    rw [Nat.card_zmod, hk]
    exact pow_dvd_pow 2 (show 2 ≤ k by omega)
  let s := powMonoidHom (α := C) 2
  let t := powMonoidHom (α := B) 2
  let u := powMonoidHom (α := C) 4
  let M := s.range.prod (⊤ : Subgroup B)
  have hprod (R : Subgroup C) :
      relativeBurnsideDenominator (R.prod (⊤ : Subgroup B)) =
        (R.map s).prod t.range := by
    refine le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_
    · rintro x (⟨⟨a, b⟩, rfl⟩ | ⟨b, rfl⟩)
      · change ⁅a, (b : C × B)⁆ ∈ (R.map s).prod t.range
        rw [commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm a (b : C × B))]
        exact Subgroup.one_mem _
      · exact ⟨⟨b.val.1, b.property.1, rfl⟩, ⟨b.val.2, rfl⟩⟩
    · rintro x ⟨⟨c, hc, hcx⟩, ⟨b, hbx⟩⟩
      have hx : (c, b) ^ 2 = x := Prod.ext hcx hbx
      rw [← hx]
      exact Subgroup.subset_normalClosure (Or.inr ⟨⟨(c, b), ⟨hc, Subgroup.mem_top _⟩⟩, rfl⟩)
  have hdenTop : relativeBurnsideDenominator (⊤ : Subgroup (C × B)) =
      s.range.prod t.range := by
    simpa only [Subgroup.top_prod_top, ← s.range_eq_map] using hprod (⊤ : Subgroup C)
  have hcomp : s.comp s = u := by
    apply MonoidHom.ext
    intro c
    exact (pow_mul c 2 2).symm
  have hdenM : relativeBurnsideDenominator M = u.range.prod t.range := by
    simpa only [← MonoidHom.range_comp, hcomp] using hprod s.range
  have htwo : s.range.index = 2 := by
    exact (IsCyclic.index_powMonoidHom_range C 2).trans
      (Nat.gcd_eq_right (dvd_trans (by decide : 2 ∣ 4) hcard))
  have hfour : u.range.index = 4 :=
    (IsCyclic.index_powMonoidHom_range C 4).trans (Nat.gcd_eq_right hcard)
  have hMidx : M.index = 2 := by
    change (s.range.prod (⊤ : Subgroup B)).index = 2
    rw [Subgroup.index_prod, Subgroup.index_top, mul_one, htwo]

  have hrel : (relativeBurnsideDenominator M).relIndex M =
      (relativeBurnsideDenominator (⊤ : Subgroup (C × B))).relIndex ⊤ := by
    have h := Subgroup.relIndex_mul_index (relativeBurnsideDenominator_le M)
    rw [hMidx, hdenM, Subgroup.index_prod, hfour] at h
    rw [hdenM, Subgroup.relIndex_top_right, hdenTop, Subgroup.index_prod, htwo]
    omega
  have hker : q.ker ≤ relativeBurnsideDenominator ⊤ := by
    have hcomm : commutator G ≤ relativeBurnsideDenominator ⊤ := by
      rw [commutator_def]
      exact commutator_le_relativeBurnsideDenominator ⊤ ⊤
    intro g hg
    apply hcomm
    rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker]
    apply (e.trans split).injective
    rw [map_one]
    exact MonoidHom.mem_ker.mp hg
  have : Group.IsNilpotent G := hG.isNilpotent
  have htop : (relativeBurnsideDenominator (⊤ : Subgroup (C × B))).relIndex ⊤ =
      2 ^ Group.rank G := by
    rw [← Subgroup.map_top_of_surjective q hq,
      ← map_relativeBurnsideDenominator_of_surjective q hq, Subgroup.relIndex_map_map,
      sup_of_le_left hker, top_sup_eq, relativeBurnside_relIndex_eq_pow_normalGen hG,
      normalGenerationNumber_top_eq_rank]
  have hMrank : normalGenerationNumber M = Group.rank G := by
    exact Nat.pow_right_injective le_rfl
      ((relativeBurnside_relIndex_eq_pow_normalGen hP M).symm.trans (hrel.trans htop))
  let N := M.comap q
  let : N.Normal := (inferInstance : M.Normal).comap q
  have hN : N ≠ ⊤ := by
    intro h
    have hidx : N.index = 2 := (Subgroup.index_comap_of_surjective _ hq).trans hMidx
    rw [h, Subgroup.index_top] at hidx
    contradiction
  have hgen := normalGenerationNumber_map_le q hq N
  rw [show N.map q = M from Subgroup.map_comap_eq_self_of_surjective hq M, hMrank] at hgen
  exact (not_lt_of_ge hgen) (hgap N inferInstance hN)

theorem card_abelianization_of_sq_eq_one {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (hexp : ∀ a : Group.Abelianization G, a ^ 2 = 1) :
    Nat.card (Group.Abelianization G) = 2 ^ Group.rank G := by
  have hall : (powMonoidHom (α := Group.Abelianization G) 2).ker = ⊤ :=
    eq_top_iff.mpr fun a _ => MonoidHom.mem_ker.mpr (hexp a)
  rw [← card_abelianization_sq_ker hG, hall, Subgroup.card_top]

theorem ker_le_commutator_of_rank_eq {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q]
    (hG : IsPGroup 2 G) (q : G →* Q) (hq : Function.Surjective q)
    (hexp : ∀ a : Group.Abelianization G, a ^ 2 = 1) (hrank : Group.rank Q = Group.rank G) :
    q.ker ≤ commutator G := by
  have hmap : Function.Surjective (Group.Abelianization.map q) := by
    intro b
    obtain ⟨y, rfl⟩ : ∃ y, Group.Abelianization.of y = b := QuotientGroup.mk_surjective b
    obtain ⟨x, rfl⟩ := hq y
    exact ⟨Group.Abelianization.of x, Group.Abelianization.map_of q x⟩
  have hexpQ : ∀ b : Group.Abelianization Q, b ^ 2 = 1 := by
    intro b
    obtain ⟨a, rfl⟩ := hmap b
    rw [← map_pow, hexp a, map_one]
  have hsize : Nat.card (Group.Abelianization G) ≤ Nat.card (Group.Abelianization Q) := by
    rw [card_abelianization_of_sq_eq_one (hG.of_surjective q hq) hexpQ,
      card_abelianization_of_sq_eq_one hG hexp, hrank]
  have hbij := hmap.bijective_of_nat_card_le hsize
  intro k hk
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker]
  apply hbij.1
  rw [Group.Abelianization.map_of, MonoidHom.mem_ker.mp hk, map_one, map_one]

theorem abelianization_sq_eq_one_of_excess_one {G : Type} [Group G] [Finite G] {n : ℕ}
    (hG : IsPGroup 2 G) (hexcess : HasExcess G n 1)
    (honly : ∀ N : Subgroup G, N.Normal → (n : ℝ) / 4 < normalGenerationNumber N → N = ⊤) :
    ∀ a : Group.Abelianization G, a ^ 2 = 1 := by
  have : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨V, hV, hVgen⟩ := hexcess.1
  rw [Nat.cast_one] at hVgen
  have hVtop : V = ⊤ := honly V hV (by rw [hVgen]; linarith)
  have hrank : (Group.rank G : ℝ) = (n : ℝ) / 4 + 1 := by
    rw [← normalGenerationNumber_top_eq_rank, ← hVtop, hVgen]
  refine abelianization_sq_eq_one_of_normalGenerationGap hG fun N hN hne => ?_
  have hsmall : (normalGenerationNumber N : ℝ) ≤ (n : ℝ) / 4 := by
    by_contra h
    exact hne (honly N hN (lt_of_not_ge h))
  have h : (normalGenerationNumber N : ℝ) < Group.rank G := by linarith
  exact_mod_cast h

theorem le_commutator_of_excess_one_rank_eq {G : Type} [Group G] [Finite G] {n : ℕ}
    (hG : IsPGroup 2 G) (hexcess : HasExcess G n 1)
    (honly : ∀ N : Subgroup G, N.Normal → (n : ℝ) / 4 < normalGenerationNumber N → N = ⊤)
    (N : Subgroup G) [N.Normal] (hrank : Group.rank (G ⧸ N) = Group.rank G) :
    N ≤ commutator G := by
  have h := ker_le_commutator_of_rank_eq hG (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) (abelianization_sq_eq_one_of_excess_one hG hexcess honly)
    hrank
  rwa [QuotientGroup.ker_mk'] at h

end Erdos1162.BinaryNormalF
end M237

section M251
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162

namespace ExtraspecialBlock

theorem card_finBlock : Nat.card finBlock = 32 :=
  (Nat.card_congr relabel.toEquiv).symm.trans card_block

theorem isPGroup_finBlock : IsPGroup 2 finBlock :=
  IsPGroup.of_card (n := 5) card_finBlock

theorem not_isMulCommutative_finBlock : ¬ IsMulCommutative finBlock := by
  intro h
  have hz := commutator_finBlock_eq_center.symm.trans ((commutator_eq_bot_iff _).mpr h)
  have hc := congrArg (fun H : Subgroup finBlock => Nat.card H) hz
  rw [card_center_finBlock,Subgroup.card_bot] at hc
  omega

theorem proper_normalGen_finBlock_profile (N : Subgroup finBlock) [N.Normal] (hN : N ≠ ⊤) :
    normalGenerationNumber N ≤ 3 ∧ (3 ≤ normalGenerationNumber N → N.index = 2) := by
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  have hDN : D ≤ N := Subgroup.normalClosure_le_normal (relativeBurnsideDefects_subset N)
  by_cases hc : N ≤ Subgroup.center finBlock
  · have hNcard := (Subgroup.card_le_of_le hc).trans_eq card_center_finBlock
    have hrel : D.relIndex N ≤ 2 :=
      (Nat.le_of_dvd (Nat.card_pos (α := N)) (D.relIndex_dvd_card N)).trans hNcard
    have hd := normalGen_le_of_relativeBurnside_relIndex isPGroup_finBlock N (k := 1) hrel
    exact ⟨by omega,by omega⟩
  have hDZ : D ≤ Subgroup.center finBlock := by
    rw [← defectClosure_top_eq_center]
    apply Subgroup.normalClosure_mono
    rintro _ (⟨⟨g,n⟩,rfl⟩ | ⟨n,rfl⟩)
    · exact Or.inl ⟨⟨g,⟨n.val,Subgroup.mem_top _⟩⟩,rfl⟩
    · exact Or.inr ⟨⟨n.val,Subgroup.mem_top _⟩,rfl⟩
  have hC : ⁅(⊤ : Subgroup finBlock), N⁆ ≤ D := by
    apply Subgroup.commutator_le.mpr
    intro g _ n hn
    exact Subgroup.subset_normalClosure (Or.inl ⟨⟨g,⟨n,hn⟩⟩,rfl⟩)
  have hDne : D ≠ ⊥ := by
    intro he
    rw [he] at hC
    exact hc (Subgroup.commutator_top_left_eq_bot_iff_le_center.mp (bot_unique hC))
  have hDcard : Nat.card D = 2 := by
    have hlo := D.one_lt_card_iff_ne_bot.mpr hDne
    have hhi := (Subgroup.card_le_of_le hDZ).trans_eq card_center_finBlock
    omega
  have hrel := D.relIndex_mul_card (K := N)
  rw [inf_eq_left.mpr hDN,hDcard] at hrel
  have htotal := N.index_mul_card
  rw [card_finBlock] at htotal
  have hlo : 2 ≤ N.index := N.one_lt_index_of_ne_top hN
  have hNcard : Nat.card N ≤ 16 := by
    have h := Nat.mul_le_mul_right (Nat.card N) hlo
    rw [htotal] at h
    omega
  have hr : normalGenerationNumber N ≤ 3 := normalGen_le_of_relativeBurnside_relIndex isPGroup_finBlock N
    (k := 3) (by change D.relIndex N ≤ 8; omega)
  refine ⟨hr,?_⟩
  intro hrank
  by_contra hindex
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k,hk⟩ := (isPGroup_finBlock.to_quotient N).exists_card_eq
  change N.index = 2^k at hk
  have hk2 : 2 ≤ k := by
    by_contra! hn
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with h | h
    · have he : N.index = 1 := by simpa only [h,pow_zero] using hk
      omega
    · exact hindex (by simpa only [h,pow_one] using hk)
  have hidx4 : 4 ≤ N.index := by
    rw [hk]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  have hNcard8 : Nat.card N ≤ 8 := by
    have h := Nat.mul_le_mul_right (Nat.card N) hidx4
    rw [htotal] at h
    omega
  have hr2 := normalGen_le_of_relativeBurnside_relIndex isPGroup_finBlock N (k := 2)
    (by change D.relIndex N ≤ 4; omega)
  omega

end ExtraspecialBlock

namespace CyclicBlockCoordinates

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

theorem exists_nontrivial_square_of_extraspecial_top (e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock) :
    ¬ ∀ g : U, (F.blockPerm g)^2 = 1 := by
  intro hsq
  let f := F.blockPerm.rangeRestrict
  have htwo (x : ExtraspecialBlock.finBlock) : x^2 = 1 := by
    obtain ⟨u,hu⟩ := (e.surjective.comp F.blockPerm.rangeRestrict_surjective) x
    change e (f u) = x at hu
    have h : (f u)^2 = 1 := Subtype.ext (hsq u)
    rw [← hu,← map_pow,h,map_one]
  exact ExtraspecialBlock.not_isMulCommutative_finBlock (IsMulCommutative.of_comm fun a b =>
    (Commute.of_orderOf_dvd_two (fun x => orderOf_dvd_iff_pow_eq_one.mpr (htwo x)) a b).eq)

variable [Finite X] [IsPretransitive F.blockPerm.range (Fin 8)]

theorem proper_rank_five_extraspecial_top_profile
    (hU : IsPGroup 2 U) (e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock)
    (hrank : Group.rank U ≤ 5) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) :
    normalGenerationNumber N = 5 ∧ normalGenerationNumber (N ⊓ F.blockKernel) = 2 ∧
      normalGenerationNumber (N.map F.blockPerm.rangeRestrict) = 3 ∧ (N.map F.blockPerm.rangeRestrict).index = 2 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : (N.map f).Normal := Subgroup.Normal.map inferInstance f hf
  have hproper : N.map f ≠ ⊤ := by
    intro hfull
    let : Group.IsNilpotent U := hU.isNilpotent
    have h := F.normalGenerationNumber_add_one_le_top_of_map_eq_top hU N hfull hN
    rw [normalGenerationNumber_top_eq_rank] at h
    omega
  let Y := (N.map f).map e.toMonoidHom
  let : Y.Normal := Subgroup.Normal.map inferInstance _ e.surjective
  have hY : Y ≠ ⊤ := by
    intro ht
    exact hproper (Subgroup.map_injective e.injective
      (ht.trans (Subgroup.map_top_of_surjective _ e.surjective).symm))
  have hy := ExtraspecialBlock.proper_normalGen_finBlock_profile Y hY
  change normalGenerationNumber ((N.map f).map e.toMonoidHom) ≤ 3 ∧
    (3 ≤ normalGenerationNumber ((N.map f).map e.toMonoidHom) →
      ((N.map f).map e.toMonoidHom).index = 2) at hy
  have hi : ((N.map f).map e.toMonoidHom).index = (N.map f).index :=
    Subgroup.index_map_equiv (N.map f) e
  have hn : normalGenerationNumber ((N.map f).map e.toMonoidHom) = normalGenerationNumber (N.map f) :=
    normalGenerationNumber_map_equiv e (N.map f)
  rw [hn,hi] at hy
  have hker : normalGenerationNumber (N ⊓ F.blockKernel) ≤ 2 := by
    have h := F.normalGenerationNumber_le_card_div_four (N := N ⊓ F.blockKernel) hU inferInstance
      (F.exists_nontrivial_square_of_extraspecial_top e) inf_le_right
    simpa only [Nat.card_fin] using h
  have h := normalGenerationNumber_le_add_of_le f hf N le_rfl le_rfl
  rw [show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict _] at h
  change normalGenerationNumber N = 5 ∧ normalGenerationNumber (N ⊓ F.blockKernel) = 2 ∧
    normalGenerationNumber (N.map f) = 3 ∧ (N.map f).index = 2
  exact ⟨by omega,by omega,by omega,hy.2 (by omega)⟩

theorem proper_rank_five_index_two_of_extraspecial_top_of_kernel_le
    (hU : IsPGroup 2 U) (e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock)
    (hrank : Group.rank U ≤ 5) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) (hker : F.blockKernel ≤ N) : N.index = 2 := by
  have h := (F.proper_rank_five_extraspecial_top_profile hU e hrank N hN hfive).2.2.2
  rw [N.index_map_eq F.blockPerm.rangeRestrict_surjective
    (by simpa only [MonoidHom.ker_rangeRestrict] using hker)] at h
  exact h

end CyclicBlockCoordinates

end Erdos1162
end M251

noncomputable section M489
open scoped Classical BigOperators

namespace Erdos1162.BinaryPositiveEpimorphism

private theorem transitive_binary_normalGen_le_half {n : ℕ}
    (U : Subgroup (Equiv.Perm (Fin n))) [MulAction.IsPretransitive U (Fin n)]
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal] :
    (normalGenerationNumber N : ℝ) ≤ (n : ℝ)/2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [Nat.cast_ofNat] using normalGenerationNumber_le_div_of_isPGroup hU N

private theorem normalGen_le_comap_of_surjective {G Q : Type} [Group G] [Group Q] [Finite G]
    (q : G →* Q) (hq : Function.Surjective q) (M : Subgroup Q) [M.Normal] :
    normalGenerationNumber M ≤ normalGenerationNumber (M.comap q) := by
  let : (M.comap q).Normal := (inferInstance : M.Normal).comap q
  have h := normalGenerationNumber_map_le q hq (M.comap q)
  rwa [Subgroup.map_comap_eq_self_of_surjective hq] at h

private theorem proper_comap_of_surjective {G Q : Type} [Group G] [Group Q]
    (q : G →* Q) (hq : Function.Surjective q) (M : Subgroup Q) (hM : M ≠ ⊤) :
    M.comap q ≠ ⊤ := by
  intro h
  have he := Subgroup.map_comap_eq_self_of_surjective hq M
  rw [h,Subgroup.map_top_of_surjective q hq] at he
  exact hM he.symm

private theorem abelian_quotient_normalGen_le_half {n : ℕ}
    (U : Subgroup (Equiv.Perm (Fin n))) (hU : IsPGroup 2 U)
    {Q : Type} [Group Q] [Finite Q] (q : U →* Q) (hq : Function.Surjective q)
    (hcomm : ∀ x y : Q, x*y = y*x) (M : Subgroup Q) [M.Normal] :
    (normalGenerationNumber M : ℝ) ≤ (n : ℝ)/2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsMulCommutative Q := ⟨⟨hcomm⟩⟩
  have hc : Nat.card Q ≤ 2^(n/2) := by
    simpa only [Nat.card_fin] using card_le_pow_of_isPGroup_of_surjective (Y := Fin n) hU q hq
  have hm := M.card_le_card_group.trans hc
  have hlog : Real.logb 2 (Nat.card M) ≤ ((n/2 : ℕ) : ℝ) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) ?_).mpr
    · rw [Real.rpow_natCast]
      exact_mod_cast hm
    · exact_mod_cast (Nat.card_pos (α := M))
  have hf : ((n/2 : ℕ) : ℝ) ≤ (n : ℝ)/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    exact_mod_cast Nat.div_mul_le_self n 2
  exact (normalGenerationNumber_le_logb_card M).trans (hlog.trans hf)

private theorem product_rank_le_half_sum {I : Type} [Fintype I]
    (W : I → Type) [∀ i, Group (W i)] [∀ i, Finite (W i)]
    [∀ i, Group.IsNilpotent (W i)] (n : I → ℕ)
    (hhalf : ∀ i (M : Subgroup (W i)), M.Normal → (normalGenerationNumber M : ℝ) ≤ (n i : ℝ)/2) :
    (Group.rank (∀ i, W i) : ℝ) ≤ (∑ i, (n i : ℝ))/2 := by
  classical
  let Q := ∀ i, W i
  let H : SubdirectFamily W := ⟨⊤,by
    intro i y
    exact ⟨⟨Pi.mulSingle i y,Subgroup.mem_top _⟩,Pi.mulSingle_eq_same _ _⟩⟩
  have h := SubdirectNormalGenQuarter.normalGen_top_le_quarter W H (fun i => 2*n i)
    (fun i M hM => by have hh := hhalf i M hM; push_cast; linarith only [hh])
  have he : normalGenerationNumber (⊤ : Subgroup H.val) = Group.rank Q := by
    rw [normalGenerationNumber_top_eq_rank]
    exact Group.rank_congr Subgroup.topEquiv
  rw [he] at h
  push_cast at h
  rw [← Finset.mul_sum] at h
  linarith only [h]

variable {t : ℕ} (V : Fin t → Type) [∀ i, Group (V i)] [∀ i, Finite (V i)]

def DependentProperPrice (n : Fin t → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (e : ℝ) : Prop :=
  ∀ i, ¬ AbelianQuotientWord.IsAbelian V i → ∀ M : Subgroup (U i), M.Normal → M ≠ ⊤ →
    (normalGenerationNumber M : ℝ) ≤ e*(n i : ℝ)/4

theorem exists_tail_rank_budget (n : Fin t → ℕ) (hpos : ∀ i, 0 < n i)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (htrans : ∀ i, MulAction.IsPretransitive (U i) (Fin (n i)))
    (q : ∀ i, U i →* V i) (hq : ∀ i, Function.Surjective (q i))
    (A : Subgroup (∀ i, V i)) (hA : ∀ i, Function.Surjective (fun a : A => a.val i))
    (e : ℝ) (hprice : DependentProperPrice V n U e) :
    ∃ T : Finset (Fin t), Function.Surjective (finsetRestrictHom V A T) ∧
      (Group.rank A : ℝ) ≤ e*(dependentWidth V n T : ℝ)/4+
        (((∑ i, n i) - dependentWidth V n T : ℕ) : ℝ)/2 := by
  classical
  obtain ⟨T,hT⟩ := exists_isMaximalIndependentNonabelian A
  refine ⟨T,hT.1.2,?_⟩
  let f := finsetRestrictHom V A T
  let K := f.ker
  let d := dependentWidth V n T
  let a := ∑ i : Fin t, if AbelianQuotientWord.IsAbelian V i then n i else 0
  let s := ∑ i : Fin t, if i ∈ T then n i else 0
  have hwidth : d + a + s = ∑ i, n i := by
    dsimp only [d,a,s,dependentWidth]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ T
    · have hna := hT.1.1 i hi
      simp [dependentWeight,hi,hna]
    · by_cases ha : AbelianQuotientWord.IsAbelian V i <;> simp [dependentWeight,hi,ha]
  have hwidthR : (((∑ i, n i) - d : ℕ) : ℝ) = (a : ℝ)+s := by
    exact_mod_cast (show (∑ i, n i) - d = a+s by omega)
  let (i : Fin t) : Group.IsNilpotent (V i) := ((hU i).of_surjective (q i) (hq i)).isNilpotent
  let (i : Fin t) : MulAction.IsPretransitive (U i) (Fin (n i)) := htrans i
  have hhalf (i : Fin t) (M : Subgroup (V i)) (hM : M.Normal) :
      (normalGenerationNumber M : ℝ) ≤ (n i : ℝ)/2 := by
    let : M.Normal := hM
    let : (M.comap (q i)).Normal := hM.comap (q i)
    exact (show (normalGenerationNumber M : ℝ) ≤ normalGenerationNumber (M.comap (q i)) by
      exact_mod_cast normalGen_le_comap_of_surjective (q i) (hq i) M).trans
      (transitive_binary_normalGen_le_half (U i) (hU i) _)
  have htail0 := product_rank_le_half_sum (fun i : T => V i.val) (fun i => n i.val)
    (fun i => hhalf i.val)
  have htailSum : (∑ i : T, (n i.val : ℝ)) = s := by
    have h : (∑ i : T, n i.val) = s := by
      dsimp only [s]
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter (fun i => i ∈ T)) (by simp) n).symm
    exact_mod_cast h
  have htail : (normalGenerationNumber ((⊤ : Subgroup A).map f) : ℝ) ≤ (s : ℝ)/2 := by
    rw [Subgroup.map_top_of_surjective f hT.1.2, normalGenerationNumber_top_eq_rank]
    rw [htailSum] at htail0
    exact htail0
  let M (i : Fin t) := (K ⊓ supportFiltration A (i.val+1)).map (coordinateProjection A i)
  let cost (i : Fin t) : ℝ :=
    (e/4)*(dependentWeight V n T i : ℝ) +
      ((if AbelianQuotientWord.IsAbelian V i then n i else 0 : ℕ) : ℝ)/2
  have hcost (i : Fin t) : (normalGenerationNumber (M i) : ℝ) ≤ cost i := by
    let : (M i).Normal := Subgroup.Normal.map inferInstance (coordinateProjection A i) (hA i)
    by_cases hi : i ∈ T
    · have ht : M i = ⊥ := by
        apply le_antisymm _ bot_le
        rintro _ ⟨x,hx,rfl⟩
        exact Subgroup.mem_bot.mpr (congrFun (MonoidHom.mem_ker.mp hx.1) (⟨i,hi⟩ : T))
      rw [ht,normalGenerationNumber_bot]
      simp [cost,dependentWeight,hi,hT.1.1 i hi]
    · by_cases ha : AbelianQuotientWord.IsAbelian V i
      · simpa [cost,dependentWeight,hi,ha] using
          abelian_quotient_normalGen_le_half (U i) (hU i) (q i) (hq i) ha (M i)
      · have hp : M i ≠ ⊤ := map_coordinateProjection_ne_top_of_isMaximalIndependentNonabelian A hT hi ha
          (K ⊓ supportFiltration A (i.val+1)) inf_le_left
        let : ((M i).comap (q i)).Normal := (inferInstance : (M i).Normal).comap (q i)
        have hb := hprice i ha _ inferInstance (proper_comap_of_surjective (q i) (hq i) (M i) hp)
        have hnM : (normalGenerationNumber (M i) : ℝ) ≤ normalGenerationNumber ((M i).comap (q i)) := by
          exact_mod_cast normalGen_le_comap_of_surjective (q i) (hq i) (M i)
        have he : cost i = e*(n i : ℝ)/4 := by
          simp [cost,dependentWeight,hi,ha]
          ring
        exact (hnM.trans hb).trans_eq he.symm
  have hkernel : (normalGenerationNumber K : ℝ) ≤ e*(d:ℝ)/4+(a:ℝ)/2 := by
    calc
      _ ≤ ∑ i, (normalGenerationNumber (M i) : ℝ) := by
        exact_mod_cast normalGen_le_sum_prefix_images V A hA K
      _ ≤ ∑ i, cost i := Finset.sum_le_sum fun i _ => hcost i
      _ = _ := by
        dsimp only [cost,d,a,dependentWidth]
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div]
        push_cast
        ring
  have hgen := normalGenerationNumber_le_inf_ker_add_map f hT.1.2 (⊤ : Subgroup A)
  rw [normalGenerationNumber_top_eq_rank, top_inf_eq] at hgen
  have hr : (Group.rank A : ℝ) ≤ (normalGenerationNumber K : ℝ)+normalGenerationNumber ((⊤ : Subgroup A).map f) :=
    by exact_mod_cast hgen
  change (Group.rank A : ℝ) ≤ e*(d:ℝ)/4+(((∑ i,n i)-d : ℕ):ℝ)/2
  rw [hwidthR]
  linarith only [hr,hkernel,htail]

omit [∀ i, Finite (V i)] in

theorem dependentProperPrice_three (n : Fin t → ℕ) (hpos : ∀ i, 0 < n i)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (htrans : ∀ i, MulAction.IsPretransitive (U i) (Fin (n i))) :
    DependentProperPrice V n U 3 := by
  intro i _ M hM _
  let : MulAction.IsPretransitive (U i) (Fin (n i)) := htrans i
  let : M.Normal := hM
  have hh := transitive_binary_normalGen_le_half (U i) (hU i) M
  have hn : (0 : ℝ) < n i := Nat.cast_pos.mpr (hpos i)
  linarith only [hh,hn]

def ProperNormalExcessProfile (n : Fin t → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) : Prop :=
  ∀ i (M : Subgroup (U i)), M.Normal → M ≠ ⊤ → (n i : ℝ)/4 < normalGenerationNumber M →
    HasExcess (U i) (n i) 2 ∧ (n i = 8 ∨ 16 ≤ n i) ∧
      (normalGenerationNumber M : ℝ) ≤ (n i : ℝ)/4+1

def SourceRankBranch (n : Fin t → ℕ) (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i))))
    (e : ℝ) : Prop :=
  e = 3 ∨
    (e = 5/4 ∧ ∀ i, ¬ AbelianQuotientWord.IsAbelian V i →
      ¬ (HasExcess (U i) (n i) 2 ∧ n i = 8)) ∨
    (e = 1 ∧ ∀ i, ¬ AbelianQuotientWord.IsAbelian V i →
      ¬ HasExcess (U i) (n i) 2)

omit [∀ i, Finite (V i)] in

theorem dependentProperPrice_of_excess_profile (n : Fin t → ℕ) (hpos : ∀ i, 0 < n i)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (htrans : ∀ i, MulAction.IsPretransitive (U i) (Fin (n i)))
    (hprofile : ProperNormalExcessProfile n U) {e : ℝ} (hbranch : SourceRankBranch V n U e) :
    DependentProperPrice V n U e := by
  rcases hbranch with he | ⟨he,hno⟩ | ⟨he,hno⟩
  · subst e
    exact dependentProperPrice_three V n hpos U hU htrans
  · subst e
    intro i hna M hM hproper
    by_cases hhigh : (n i : ℝ)/4 < normalGenerationNumber M
    · obtain ⟨hexcess,hdegree,hbound⟩ := hprofile i M hM hproper hhigh
      have hlarge : 16 ≤ n i := hdegree.resolve_left (fun h8 => hno i hna ⟨hexcess,h8⟩)
      have hlargeR : (16:ℝ) ≤ n i := by exact_mod_cast hlarge
      linarith only [hbound,hlargeR]
    · linarith only [le_of_not_gt hhigh,Nat.cast_nonneg (α := ℝ) (n i)]
  · subst e
    intro i hna M hM hproper
    by_contra! hhigh
    have hh : (n i : ℝ)/4 < normalGenerationNumber M := by simpa only [one_mul] using hhigh
    exact hno i hna (hprofile i M hM hproper hh).1

end Erdos1162.BinaryPositiveEpimorphism
end M489

section M496
namespace Erdos1162.TreeSylowEight

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock0 : DegreeEightQuotientBlock :=
  ⟨⟨1329228154319216616833724994933489665, 1329228154319216616833724994933489665, 1, [⟨25⟩, ⟨79⟩, ⟨55⟩], [⟨25⟩, ⟨79⟩, ⟨55⟩]⟩, [
    ]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock0_checked : degreeEightPacketBlock0.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock1 : DegreeEightQuotientBlock :=
  ⟨⟨1329228154396285637816213575055704065, 1329228154396285637816213575055704065, 1329227995784915872903807060280344577, [⟨47⟩, ⟨25⟩, ⟨120⟩], [⟨47⟩, ⟨25⟩, ⟨120⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock1_checked : degreeEightPacketBlock1.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock2 : DegreeEightQuotientBlock :=
  ⟨⟨1329233066390339100406480617145892865, 1329233066390339100406480617145892865, 1, [⟨55⟩, ⟨41⟩, ⟨30⟩], [⟨55⟩, ⟨41⟩, ⟨30⟩]⟩, [
    ]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock2_checked : degreeEightPacketBlock2.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock3 : DegreeEightQuotientBlock :=
  ⟨⟨1329233066397139308114797905559158785, 1329233066397139308114797905559158785, 1, [⟨53⟩, ⟨43⟩, ⟨30⟩], [⟨53⟩, ⟨43⟩, ⟨30⟩]⟩, [
    ]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock3_checked : degreeEightPacketBlock3.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock4 : DegreeEightQuotientBlock :=
  ⟨⟨1329233066426040190983231123104989185, 1329233066426040190983231123104989185, 1, [⟨45⟩, ⟨102⟩, ⟨30⟩], [⟨45⟩, ⟨102⟩, ⟨30⟩]⟩, [
    ]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock4_checked : degreeEightPacketBlock4.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock5 : DegreeEightQuotientBlock :=
  ⟨⟨1329233066542068735465755009261502465, 1329233066542068735465755009261502465, 1, [⟨47⟩, ⟨102⟩, ⟨30⟩], [⟨47⟩, ⟨102⟩, ⟨30⟩]⟩, [
    ]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock5_checked : degreeEightPacketBlock5.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock6 : DegreeEightQuotientBlock :=
  ⟨⟨1329238136992437781851168549229297665, 1329238136992437781851168549229297665, 1, [⟨31⟩, ⟨81⟩, ⟨41⟩], [⟨31⟩, ⟨81⟩, ⟨41⟩]⟩, [
    ]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock6_checked : degreeEightPacketBlock6.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock7 : DegreeEightQuotientBlock :=
  ⟨⟨1329238137067098395927954361222692865, 1329238137067098395927954361222692865, 1329227995784915872903807060280344577, [⟨46⟩, ⟨31⟩, ⟨120⟩], [⟨46⟩, ⟨31⟩, ⟨120⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock7_checked : degreeEightPacketBlock7.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock8 : DegreeEightQuotientBlock :=
  ⟨⟨1329390265042636653005647610848477185, 1329390265042636653005647610848477185, 1, [⟨19⟩, ⟨46⟩, ⟨120⟩], [⟨19⟩, ⟨46⟩, ⟨120⟩]⟩, [
    ]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock8_checked : degreeEightPacketBlock8.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock9 : DegreeEightQuotientBlock :=
  ⟨⟨1329877032892535105980704770106589185, 1329877032892535105980704770106589185, 1, [⟨21⟩, ⟨54⟩, ⟨120⟩], [⟨21⟩, ⟨54⟩, ⟨120⟩]⟩, [
    ]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock9_checked : degreeEightPacketBlock9.check sylowProperPacket = true := by
  decide +kernel

end Erdos1162.TreeSylowEight
end M496

section M497
namespace Erdos1162.TreeSylowEight

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock10 : DegreeEightQuotientBlock :=
  ⟨⟨1370766370730566338989111034758825985, 1370766370730566338989111034758825985, 1, [⟨11⟩, ⟨46⟩, ⟨120⟩], [⟨11⟩, ⟨46⟩, ⟨120⟩]⟩, [
    ]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock10_checked : degreeEightPacketBlock10.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock11 : DegreeEightQuotientBlock :=
  ⟨⟨1370928719139380612372800598765471745, 1370928719139380612372800598765471745, 1329227995784915872903807060280344577, [⟨11⟩, ⟨46⟩, ⟨96⟩, ⟨24⟩], [⟨11⟩, ⟨46⟩, ⟨96⟩, ⟨24⟩]⟩, [
    (1, .top 1329227995862287125359213696205717505),
    (16777217, .nonnormal ⟨11⟩ ⟨24⟩),
    (79228162514264337593543950337, .nonnormal ⟨11⟩ ⟨96⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock11_checked : degreeEightPacketBlock11.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock12 : DegreeEightQuotientBlock :=
  ⟨⟨1371101031726976075570015147876419585, 1371101031726976075570015147876419585, 1329227995862287125359213696205717505, [⟨11⟩, ⟨34⟩, ⟨108⟩, ⟨20⟩], [⟨11⟩, ⟨34⟩, ⟨108⟩, ⟨20⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (1048577, .nonnormal ⟨34⟩ ⟨20⟩),
    (17179869185, .nonnormal ⟨20⟩ ⟨34⟩),
    (1237940039285380274899124225, .nonnormal ⟨20⟩ ⟨90⟩),
    (324518553658426726783156020576257, .nonnormal ⟨34⟩ ⟨108⟩),
    (1329227995784915872903807060280344577, .top 1329227995862287125359213696205717505),
    (1329227995784925317637335749524193281, .nonnormal ⟨20⟩ ⟨49⟩),
    (1329227997022855912189187352359337985, .nonnormal ⟨11⟩ ⟨34⟩),
    (1329238136989717698739019036053471233, .nonnormal ⟨20⟩ ⟨31⟩),
    (1329552514338574299630590216301969409, .nonnormal ⟨11⟩ ⟨20⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock12_checked : degreeEightPacketBlock12.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock13 : DegreeEightQuotientBlock :=
  ⟨⟨1412477155984005239706082888122896385, 1412477155984005239706082888122896385, 1329227995862287125359213696205717505, [⟨19⟩, ⟨46⟩, ⟨116⟩, ⟨12⟩], [⟨19⟩, ⟨46⟩, ⟨116⟩, ⟨12⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (4097, .nonnormal ⟨46⟩ ⟨12⟩),
    (288230376151711745, .nonnormal ⟨12⟩ ⟨58⟩),
    (73786976294838206465, .nonnormal ⟨12⟩ ⟨66⟩),
    (83076749736557242056487941267521537, .nonnormal ⟨46⟩ ⟨116⟩),
    (1329227995784915872903807060280344577, .top 1329227995862287125359213696205717505),
    (1329227995784915946979013731270262785, .nonnormal ⟨19⟩ ⟨58⟩),
    (1329227995784925317637335749524193281, .nonnormal ⟨12⟩ ⟨49⟩),
    (1329238136989717698739019036053471233, .nonnormal ⟨12⟩ ⟨31⟩),
    (1412304745521473114960295001547870209, .nonnormal ⟨19⟩ ⟨12⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock13_checked : degreeEightPacketBlock13.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock14 : DegreeEightQuotientBlock :=
  ⟨⟨1412953942478099920762061462425309185, 1412953942478099920762061462425309185, 1329227995785218104376725116083503105, [⟨21⟩, ⟨34⟩, ⟨116⟩, ⟨12⟩], [⟨21⟩, ⟨34⟩, ⟨116⟩, ⟨12⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (4097, .nonnormal ⟨34⟩ ⟨12⟩),
    (17179869185, .nonnormal ⟨12⟩ ⟨34⟩),
    (1237940039285380274899124225, .nonnormal ⟨12⟩ ⟨90⟩),
    (83076749736557242056487941267521537, .nonnormal ⟨34⟩ ⟨116⟩),
    (1329227995784915872903807060280344577, .top 1329227995785218104376725116083503105),
    (1329227995939658377814620332131090433, .nonnormal ⟨12⟩ ⟨47⟩),
    (1329227997022855912189187352359337985, .nonnormal ⟨21⟩ ⟨34⟩),
    (1329228154241240901432482247401799681, .nonnormal ⟨12⟩ ⟨25⟩),
    (1412304745521473114960295001547870209, .nonnormal ⟨21⟩ ⟨12⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock14_checked : degreeEightPacketBlock14.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock15 : DegreeEightQuotientBlock :=
  ⟨⟨1495381497734212667060461582776541185, 1495381497734212667060461582776541185, 1, [⟨13⟩, ⟨54⟩, ⟨120⟩], [⟨13⟩, ⟨54⟩, ⟨120⟩]⟩, [
    ]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock15_checked : degreeEightPacketBlock15.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock16 : DegreeEightQuotientBlock :=
  ⟨⟨1495706174898938701301939868760285185, 1495706174898938701301939868760285185, 1329227995785218104376725116083503105, [⟨13⟩, ⟨54⟩, ⟨108⟩, ⟨20⟩], [⟨13⟩, ⟨54⟩, ⟨108⟩, ⟨20⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (1048577, .nonnormal ⟨54⟩ ⟨20⟩),
    (288230376151711745, .nonnormal ⟨20⟩ ⟨58⟩),
    (73786976294838206465, .nonnormal ⟨20⟩ ⟨66⟩),
    (324518553658426726783156020576257, .nonnormal ⟨54⟩ ⟨108⟩),
    (1329227995784915872903807060280344577, .top 1329227995785218104376725116083503105),
    (1329227995784915946979013731270262785, .nonnormal ⟨13⟩ ⟨58⟩),
    (1329227995939658377814620332131090433, .nonnormal ⟨20⟩ ⟨47⟩),
    (1329228154241240901432482247401799681, .nonnormal ⟨20⟩ ⟨25⟩),
    (1329552514338574299630590216301969409, .nonnormal ⟨13⟩ ⟨20⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock16_checked : degreeEightPacketBlock16.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock17 : DegreeEightQuotientBlock :=
  ⟨⟨1496030614147063435384185466285727745, 1496030614147063435384185466285727745, 1329227995784915872903807060280344577, [⟨13⟩, ⟨46⟩, ⟨96⟩, ⟨24⟩], [⟨13⟩, ⟨46⟩, ⟨96⟩, ⟨24⟩]⟩, [
    (1, .top 1329227995785218104376725116083503105),
    (16777217, .nonnormal ⟨13⟩ ⟨24⟩),
    (79228162514264337593543950337, .nonnormal ⟨13⟩ ⟨96⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock17_checked : degreeEightPacketBlock17.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock18 : DegreeEightQuotientBlock :=
  ⟨⟨3987683987355654313130175348250509315, 3987683987355654313130175348250509315, 1329227995784915872903807060280344577, [⟨54⟩, ⟨120⟩, ⟨1⟩], [⟨54⟩, ⟨120⟩, ⟨1⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (3, .nonnormal ⟨54⟩ ⟨1⟩),
    (36028797018963969, .nonnormal ⟨1⟩ ⟨55⟩),
    (604462909807314587353089, .nonnormal ⟨1⟩ ⟨79⟩),
    (2658455991569831745807614120560689153, .nonnormal ⟨54⟩ ⟨121⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock18_checked : degreeEightPacketBlock18.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock19 : DegreeEightQuotientBlock :=
  ⟨⟨3987683987586861376077641088617152515, 3987683987586861376077641088617152515, 1, [⟨46⟩, ⟨120⟩, ⟨1⟩], [⟨46⟩, ⟨120⟩, ⟨1⟩]⟩, [
    ]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock19_checked : degreeEightPacketBlock19.check sylowProperPacket = true := by
  decide +kernel

end Erdos1162.TreeSylowEight
end M497

section M498
namespace Erdos1162.TreeSylowEight

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock20 : DegreeEightQuotientBlock :=
  ⟨⟨3987684225272255613289408036708810755, 3987684225272255613289408036708810755, 1329227995784915872903807060280344577, [⟨46⟩, ⟨24⟩, ⟨120⟩, ⟨1⟩], [⟨46⟩, ⟨24⟩, ⟨120⟩, ⟨1⟩]⟩, [
    (1, .top 1329227995862287125359213696205717505),
    (3, .nonnormal ⟨24⟩ ⟨1⟩),
    (16777217, .nonnormal ⟨1⟩ ⟨24⟩),
    (36028797018963969, .nonnormal ⟨1⟩ ⟨55⟩),
    (604462909807314587353089, .nonnormal ⟨1⟩ ⟨79⟩),
    (79228162514264337593543950337, .nonnormal ⟨1⟩ ⟨96⟩),
    (2658455991569831745807614120560689153, .nonnormal ⟨24⟩ ⟨121⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock20_checked : degreeEightPacketBlock20.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock21 : DegreeEightQuotientBlock :=
  ⟨⟨3987699199161950357464239144500723715, 3987699199161950357464239144500723715, 1329227995784915872903807060280344577, [⟨30⟩, ⟨120⟩, ⟨1⟩], [⟨30⟩, ⟨120⟩, ⟨1⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (3, .nonnormal ⟨30⟩ ⟨1⟩),
    (1073741825, .nonnormal ⟨1⟩ ⟨30⟩),
    (5070602400912917605986812821505, .nonnormal ⟨1⟩ ⟨102⟩),
    (2658455991569831745807614120560689153, .nonnormal ⟨30⟩ ⟨121⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock21_checked : degreeEightPacketBlock21.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock22 : DegreeEightQuotientBlock :=
  ⟨⟨3987699199166483829341840497969201155, 3987699199166483829341840497969201155, 1329227995784915872903807060280344577, [⟨30⟩, ⟨80⟩, ⟨40⟩, ⟨1⟩], [⟨30⟩, ⟨80⟩, ⟨40⟩, ⟨1⟩]⟩, [
    (1, .top 1329227995787333724543038517653012481),
    (3, .nonnormal ⟨30⟩ ⟨1⟩),
    (1073741825, .nonnormal ⟨1⟩ ⟨30⟩),
    (1099511627777, .nonnormal ⟨30⟩ ⟨40⟩),
    (2199023255553, .top 1329227995787333724543038517653012481),
    (3298534883331, .nonnormal ⟨30⟩ ⟨1⟩),
    (36028797018963969, .nonnormal ⟨1⟩ ⟨55⟩),
    (604462909807314587353089, .nonnormal ⟨1⟩ ⟨79⟩),
    (604462909809514684350465, .nonnormal ⟨1⟩ ⟨30⟩),
    (1208925819614629174706177, .nonnormal ⟨30⟩ ⟨80⟩),
    (2417851639229258349412353, .top 1329227995787333724543038517653012481),
    (2417851675258056442118145, .nonnormal ⟨1⟩ ⟨30⟩),
    (3626777458843887524118531, .nonnormal ⟨30⟩ ⟨1⟩),
    (5070602400912917605986812821505, .nonnormal ⟨1⟩ ⟨102⟩),
    (5070602400912953636982855041025, .nonnormal ⟨1⟩ ⟨55⟩),
    (5070605423227466642559749586945, .nonnormal ⟨1⟩ ⟨79⟩),
    (2658455991569831745807614120560689153, .nonnormal ⟨30⟩ ⟨121⟩),
    (2658455991571040671627230948758650881, .nonnormal ⟨30⟩ ⟨80⟩),
    (2658455991572249597446844478421729281, .nonnormal ⟨30⟩ ⟨40⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock22_checked : degreeEightPacketBlock22.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock23 : DegreeEightQuotientBlock :=
  ⟨⟨3987699199394078281930752086142615555, 3987699199394078281930752086142615555, 1329227995784915872903807060280344577, [⟨46⟩, ⟨30⟩, ⟨120⟩, ⟨1⟩], [⟨46⟩, ⟨30⟩, ⟨120⟩, ⟨1⟩]⟩, [
    (1, .top 1329227995939658377814620332131090433),
    (3, .nonnormal ⟨30⟩ ⟨1⟩),
    (1073741825, .nonnormal ⟨1⟩ ⟨30⟩),
    (281474976710657, .nonnormal ⟨1⟩ ⟨48⟩),
    (4722366482869645213697, .nonnormal ⟨1⟩ ⟨72⟩),
    (5070602400912917605986812821505, .nonnormal ⟨1⟩ ⟨102⟩),
    (2658455991569831745807614120560689153, .nonnormal ⟨30⟩ ⟨121⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock23_checked : degreeEightPacketBlock23.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock24 : DegreeEightQuotientBlock :=
  ⟨⟨3988657543016629815536144829285138435, 3988657543016629815536144829285138435, 1329227995785218104376725116083503105, [⟨20⟩, ⟨54⟩, ⟨120⟩, ⟨1⟩], [⟨20⟩, ⟨54⟩, ⟨120⟩, ⟨1⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (3, .nonnormal ⟨54⟩ ⟨1⟩),
    (1048577, .nonnormal ⟨1⟩ ⟨20⟩),
    (36028797018963969, .nonnormal ⟨1⟩ ⟨55⟩),
    (288230376151711745, .nonnormal ⟨1⟩ ⟨58⟩),
    (73786976294838206465, .nonnormal ⟨1⟩ ⟨66⟩),
    (604462909807314587353089, .nonnormal ⟨1⟩ ⟨79⟩),
    (324518553658426726783156020576257, .nonnormal ⟨1⟩ ⟨108⟩),
    (1329227995784915872903807060280344577, .top 1329227995785218104376725116083503105),
    (1329227995784915946979013731270262785, .nonnormal ⟨1⟩ ⟨58⟩),
    (1329227995785520335849643171886661633, .nonnormal ⟨20⟩ ⟨55⟩),
    (1329552514338574299630590216301969409, .nonnormal ⟨1⟩ ⟨20⟩),
    (2658455991569831745807614120560689153, .nonnormal ⟨54⟩ ⟨121⟩),
    (3987683987354747618711421180841033731, .nonnormal ⟨20⟩ ⟨1⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock24_checked : degreeEightPacketBlock24.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock25 : DegreeEightQuotientBlock :=
  ⟨⟨4050235191345198725203904916502612995, 4050235191345198725203904916502612995, 1329227995785218104376725116083503105, [⟨10⟩, ⟨46⟩, ⟨24⟩, ⟨120⟩, ⟨1⟩], [⟨10⟩, ⟨46⟩, ⟨24⟩, ⟨120⟩, ⟨1⟩]⟩, [
    (1, .top 1329227995862287125359213696205717505),
    (3, .nonnormal ⟨24⟩ ⟨1⟩),
    (16777217, .nonnormal ⟨1⟩ ⟨24⟩),
    (17040385, .nonnormal ⟨1⟩ ⟨10⟩),
    (36028797018963969, .nonnormal ⟨1⟩ ⟨55⟩),
    (604462909807314587353089, .nonnormal ⟨1⟩ ⟨79⟩),
    (79228162514264337593543950337, .nonnormal ⟨1⟩ ⟨96⟩),
    (79228162809412242841616252929, .nonnormal ⟨1⟩ ⟨36⟩),
    (84179922672558780197747294209, .nonnormal ⟨1⟩ ⟨60⟩),
    (20850317072553917195817774338801665, .nonnormal ⟨1⟩ ⟨24⟩),
    (1329227995784915872903807060280344577, .top 1329228075090751871096469345569603585),
    (1329227995785520335849643171886661633, .nonnormal ⟨10⟩ ⟨55⟩),
    (1329227995862287125359213696205717505, .top 1329228075090751871096469345569603585),
    (1329227995939658377814620332131090433, .nonnormal ⟨10⟩ ⟨47⟩),
    (1329228075013078387168144653841072129, .top 1329228075090751871096469345569603585),
    (1329228075168425355024794037298135041, .nonnormal ⟨10⟩ ⟨47⟩),
    (1329228079964838840610492506116718593, .nonnormal ⟨1⟩ ⟨36⟩),
    (1329228154241240901432482247401799681, .nonnormal ⟨10⟩ ⟨25⟩),
    (1329228154319216616833724994933489665, .nonnormal ⟨10⟩ ⟨25⟩),
    (1329390265042636653005647610848477185, .nonnormal ⟨1⟩ ⟨19⟩),
    (1350078392085632304363962428163359745, .nonnormal ⟨1⟩ ⟨10⟩),
    (1370766370730566338989111034758825985, .nonnormal ⟨1⟩ ⟨11⟩),
    (2658455991569831745807614120560689153, .nonnormal ⟨24⟩ ⟨121⟩),
    (3987683987354747618711421180841033731, .nonnormal ⟨10⟩ ⟨1⟩),
    (3987683987586861376077641088617152515, .nonnormal ⟨10⟩ ⟨1⟩),
    (3987684225039235161504433961523216387, .nonnormal ⟨10⟩ ⟨1⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock25_checked : degreeEightPacketBlock25.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock26 : DegreeEightQuotientBlock :=
  ⟨⟨4236914240279146157155780048290066435, 4236914240279146157155780048290066435, 1329227995785218104376725116083503105, [⟨12⟩, ⟨54⟩, ⟨120⟩, ⟨1⟩], [⟨12⟩, ⟨54⟩, ⟨120⟩, ⟨1⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (3, .nonnormal ⟨54⟩ ⟨1⟩),
    (4097, .nonnormal ⟨1⟩ ⟨12⟩),
    (17179869185, .nonnormal ⟨1⟩ ⟨34⟩),
    (36028797018963969, .nonnormal ⟨1⟩ ⟨55⟩),
    (604462909807314587353089, .nonnormal ⟨1⟩ ⟨79⟩),
    (1237940039285380274899124225, .nonnormal ⟨1⟩ ⟨90⟩),
    (83076749736557242056487941267521537, .nonnormal ⟨1⟩ ⟨116⟩),
    (1329227995784915872903807060280344577, .top 1329227995785218104376725116083503105),
    (1329227995785520335849643171886661633, .nonnormal ⟨12⟩ ⟨55⟩),
    (1329227997022855912189187352359337985, .nonnormal ⟨1⟩ ⟨34⟩),
    (1412304745521473114960295001547870209, .nonnormal ⟨1⟩ ⟨12⟩),
    (2658455991569831745807614120560689153, .nonnormal ⟨54⟩ ⟨121⟩),
    (3987683987354747618711421180841033731, .nonnormal ⟨12⟩ ⟨1⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock26_checked : degreeEightPacketBlock26.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock27 : DegreeEightQuotientBlock :=
  ⟨⟨4237888033856722959720982217782996995, 4237888033856722959720982217782996995, 1329227995785218104376725116083503105, [⟨12⟩, ⟨46⟩, ⟨24⟩, ⟨120⟩, ⟨1⟩], [⟨12⟩, ⟨46⟩, ⟨24⟩, ⟨120⟩, ⟨1⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (3, .nonnormal ⟨24⟩ ⟨1⟩),
    (4097, .nonnormal ⟨1⟩ ⟨12⟩),
    (1048577, .nonnormal ⟨1⟩ ⟨20⟩),
    (16777217, .nonnormal ⟨1⟩ ⟨24⟩),
    (17829889, .nonnormal ⟨1⟩ ⟨12⟩),
    (17179869185, .nonnormal ⟨1⟩ ⟨34⟩),
    (36028797018963969, .nonnormal ⟨1⟩ ⟨55⟩),
    (288230376151711745, .nonnormal ⟨1⟩ ⟨58⟩),
    (288230393348358145, .nonnormal ⟨1⟩ ⟨24⟩),
    (73786976294838206465, .nonnormal ⟨1⟩ ⟨66⟩),
    (604462909807314587353089, .nonnormal ⟨1⟩ ⟨79⟩),
    (1237940039285380274899124225, .nonnormal ⟨1⟩ ⟨90⟩),
    (1237940113072356569754107905, .nonnormal ⟨1⟩ ⟨24⟩),
    (79228162514264337593543950337, .nonnormal ⟨1⟩ ⟨96⟩),
    (79228162588051313905562025985, .nonnormal ⟨1⟩ ⟨34⟩),
    (80466102553837948244594786305, .nonnormal ⟨1⟩ ⟨58⟩),
    (324518553658426726783156020576257, .nonnormal ⟨1⟩ ⟨108⟩),
    (324597781820940991120749564530689, .nonnormal ⟨1⟩ ⟨12⟩),
    (83076749736557242056487941267521537, .nonnormal ⟨1⟩ ⟨116⟩),
    (83076828964719756320825534812520449, .nonnormal ⟨1⟩ ⟨20⟩),
    (83401268290215668783271097304875009, .nonnormal ⟨1⟩ ⟨24⟩),
    (1329227995784915872903807060280344577, .top 1329228075090751871096469345569603585),
    (1329227995784915946979013731270262785, .nonnormal ⟨1⟩ ⟨58⟩),
    (1329227995785520335849643171886661633, .nonnormal ⟨12⟩ ⟨55⟩),
    (1329227995862287125359213696205717505, .top 1329228075090751871096469345569603585),
    (1329227995939658377814620332131090433, .nonnormal ⟨12⟩ ⟨47⟩),
    (1329227997022855912189187352359337985, .nonnormal ⟨1⟩ ⟨34⟩),
    (1329228075013078387168144653841072129, .top 1329228075090751871096469345569603585),
    (1329228075168425355024794037298135041, .nonnormal ⟨12⟩ ⟨47⟩),
    (1329228076251018500528731616909983745, .nonnormal ⟨1⟩ ⟨34⟩),
    (1329228154241240901432482247401799681, .nonnormal ⟨12⟩ ⟨25⟩),
    (1329228154319216616833724994933489665, .nonnormal ⟨12⟩ ⟨25⟩),
    (1329552514338574299630590216301969409, .nonnormal ⟨1⟩ ⟨20⟩),
    (1329552515653885591371377144306335745, .nonnormal ⟨1⟩ ⟨20⟩),
    (1412304745521473114960295001547870209, .nonnormal ⟨1⟩ ⟨12⟩),
    (1412304745598844441490908308463161345, .nonnormal ⟨1⟩ ⟨12⟩),
    (1412629343303294055951415751130222593, .nonnormal ⟨1⟩ ⟨12⟩),
    (2658455991569831745807614120560689153, .nonnormal ⟨24⟩ ⟨121⟩),
    (3987683987354747618711421180841033731, .nonnormal ⟨12⟩ ⟨1⟩),
    (3987683987586861376077641088617152515, .nonnormal ⟨12⟩ ⟨1⟩),
    (3987684225039235161504433961523216387, .nonnormal ⟨12⟩ ⟨1⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock27_checked : degreeEightPacketBlock27.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock28 : DegreeEightQuotientBlock :=
  ⟨⟨4988499503946589572771001576225554435, 4988499503946589572771001576225554435, 1329227995786124798723422788966678529, [⟨14⟩, ⟨24⟩, ⟨80⟩, ⟨40⟩, ⟨1⟩], [⟨14⟩, ⟨24⟩, ⟨80⟩, ⟨40⟩, ⟨1⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (3, .nonnormal ⟨24⟩ ⟨1⟩),
    (16777217, .nonnormal ⟨1⟩ ⟨24⟩),
    (20987905, .nonnormal ⟨1⟩ ⟨14⟩),
    (1099511627777, .nonnormal ⟨14⟩ ⟨40⟩),
    (2199023255553, .nonnormal ⟨24⟩ ⟨41⟩),
    (3298534883331, .nonnormal ⟨24⟩ ⟨1⟩),
    (281474976710657, .nonnormal ⟨1⟩ ⟨48⟩),
    (282024740913153, .nonnormal ⟨1⟩ ⟨23⟩),
    (282574505115649, .nonnormal ⟨1⟩ ⟨24⟩),
    (4722366482869645213697, .nonnormal ⟨1⟩ ⟨72⟩),
    (7083549724304467853313, .nonnormal ⟨1⟩ ⟨15⟩),
    (1208925819614629174706177, .nonnormal ⟨14⟩ ⟨80⟩),
    (1213648186097498836697089, .nonnormal ⟨1⟩ ⟨24⟩),
    (2417851639229258349412353, .nonnormal ⟨24⟩ ⟨81⟩),
    (3626777458843887524118531, .nonnormal ⟨24⟩ ⟨1⟩),
    (79228162514264337593543950337, .nonnormal ⟨1⟩ ⟨96⟩),
    (79228163694855958585833160705, .nonnormal ⟨1⟩ ⟨38⟩),
    (79228167236630821562700791809, .nonnormal ⟨1⟩ ⟨72⟩),
    (79229371440084233697695367169, .nonnormal ⟨1⟩ ⟨48⟩),
    (99035203147442108010357325825, .nonnormal ⟨1⟩ ⟨62⟩),
    (2596188043348670946715519913295873, .nonnormal ⟨1⟩ ⟨48⟩),
    (333605073160862675133084389169168385, .nonnormal ⟨1⟩ ⟨24⟩),
    (664613997892462668041758436640161793, .nonnormal ⟨1⟩ ⟨63⟩),
    (1329227995784915872903807060280344577, .top 1329228075014292035354524727149330433),
    (1329227995784920595270571404902268929, .top 1329228075014292035354524727149330433),
    (1329227995784925317637335749524193281, .nonnormal ⟨14⟩ ⟨49⟩),
    (1329227995787333724543038517653012481, .nonnormal ⟨14⟩ ⟨41⟩),
    (1329228075013078387168144653841072129, .top 1329228075014292035354524727149330433),
    (1329228075015505683540904800457588737, .nonnormal ⟨14⟩ ⟨41⟩),
    (1329228094820120200937536062943657985, .nonnormal ⟨1⟩ ⟨38⟩),
    (1329228154241240901432482247401799681, .nonnormal ⟨14⟩ ⟨25⟩),
    (1329228154243663475438478049396391937, .nonnormal ⟨14⟩ ⟨25⟩),
    (1331824183828269266217005999603056641, .nonnormal ⟨1⟩ ⟨23⟩),
    (1662833148173941062301229042997673985, .nonnormal ⟨1⟩ ⟨14⟩),
    (1993841993677380902129088406719856641, .nonnormal ⟨1⟩ ⟨15⟩),
    (2658455991569831745807614120560689153, .nonnormal ⟨24⟩ ⟨121⟩),
    (2658455991571040671627230948758650881, .nonnormal ⟨24⟩ ⟨41⟩),
    (2658455991572249597446844478421729281, .nonnormal ⟨24⟩ ⟨81⟩),
    (3987683987354747618711421180841033731, .nonnormal ⟨14⟩ ⟨1⟩),
    (3987683987354761785811714214706806787, .nonnormal ⟨14⟩ ⟨1⟩),
    (3987684225039235161504433961523216387, .nonnormal ⟨14⟩ ⟨1⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock28_checked : degreeEightPacketBlock28.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock29 : DegreeEightQuotientBlock :=
  ⟨⟨5316917053745086719084157785325174785, 5316917053745086719084157785325174785, 5070602400912917605986812821505, [⟨45⟩, ⟨102⟩, ⟨28⟩], [⟨45⟩, ⟨102⟩, ⟨28⟩]⟩, [
    (1, .top 5070602400912917605986812821505),
    (268435457, .nonnormal ⟨45⟩ ⟨28⟩),
    (604462909807314587353089, .nonnormal ⟨28⟩ ⟨79⟩),
    (2417851639229258349412353, .nonnormal ⟨28⟩ ⟨81⟩),
    (5316911983139663491615228241121378305, .nonnormal ⟨45⟩ ⟨122⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock29_checked : degreeEightPacketBlock29.check sylowProperPacket = true := by
  decide +kernel

end Erdos1162.TreeSylowEight
end M498

section M499
namespace Erdos1162.TreeSylowEight

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock30 : DegreeEightQuotientBlock :=
  ⟨⟨5316917053780787809728396314997161985, 5316917053780787809728396314997161985, 5070602400912917605986812821505, [⟨41⟩, ⟨102⟩, ⟨28⟩], [⟨41⟩, ⟨102⟩, ⟨28⟩]⟩, [
    (1, .top 5070602400912917605986812821505),
    (268435457, .nonnormal ⟨41⟩ ⟨28⟩),
    (2199023255553, .nonnormal ⟨28⟩ ⟨41⟩),
    (36028797018963969, .nonnormal ⟨28⟩ ⟨55⟩),
    (5316911983139663491615228241121378305, .nonnormal ⟨41⟩ ⟨122⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock30_checked : degreeEightPacketBlock30.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock31 : DegreeEightQuotientBlock :=
  ⟨⟨6646146317219326225412928430176993285, 6646146317219326225412928430176993285, 5070602400912917605986812821505, [⟨41⟩, ⟨100⟩, ⟨28⟩, ⟨2⟩], [⟨41⟩, ⟨100⟩, ⟨28⟩, ⟨2⟩]⟩, [
    (1, .top 1329233066387316785821413048166907905),
    (5, .nonnormal ⟨41⟩ ⟨2⟩),
    (268435457, .nonnormal ⟨41⟩ ⟨28⟩),
    (1073741825, .top 1329233066387316785821413048166907905),
    (1342177285, .nonnormal ⟨41⟩ ⟨2⟩),
    (2199023255553, .nonnormal ⟨2⟩ ⟨41⟩),
    (36028797018963969, .nonnormal ⟨2⟩ ⟨55⟩),
    (604462909807314587353089, .nonnormal ⟨2⟩ ⟨79⟩),
    (604462909809514684350465, .nonnormal ⟨2⟩ ⟨41⟩),
    (2417851639229258349412353, .nonnormal ⟨2⟩ ⟨81⟩),
    (2417851675258056442118145, .nonnormal ⟨2⟩ ⟨55⟩),
    (1267650600228229401496703205377, .nonnormal ⟨41⟩ ⟨100⟩),
    (1329227995784915872903807060280344577, .top 1329233066387316785821413048166907905),
    (1329227995785520335849643171886661633, .nonnormal ⟨2⟩ ⟨55⟩),
    (1329227995787333724543038517653012481, .nonnormal ⟨2⟩ ⟨41⟩),
    (1329229263435516101133208557251985409, .nonnormal ⟨41⟩ ⟨28⟩),
    (5316911983139663491615228241121378305, .nonnormal ⟨41⟩ ⟨122⟩),
    (5316913250790263719844629738898325505, .nonnormal ⟨41⟩ ⟨100⟩),
    (6646139978924579364519035301401722885, .nonnormal ⟨41⟩ ⟨2⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock31_checked : degreeEightPacketBlock31.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock32 : DegreeEightQuotientBlock :=
  ⟨⟨6646146317342154977603769604746772485, 6646146317342154977603769604746772485, 5070602400912917605986812821505, [⟨43⟩, ⟨100⟩, ⟨28⟩, ⟨2⟩], [⟨43⟩, ⟨100⟩, ⟨28⟩, ⟨2⟩]⟩, [
    (1, .top 1329233066387316785821413048166907905),
    (5, .nonnormal ⟨43⟩ ⟨2⟩),
    (268435457, .nonnormal ⟨43⟩ ⟨28⟩),
    (1073741825, .top 1329233066387316785821413048166907905),
    (1342177285, .nonnormal ⟨43⟩ ⟨2⟩),
    (151115727460625813602305, .nonnormal ⟨2⟩ ⟨43⟩),
    (9671406565924233726132225, .nonnormal ⟨2⟩ ⟨53⟩),
    (1267650600228229401496703205377, .nonnormal ⟨43⟩ ⟨100⟩),
    (1329227995784915872903807060280344577, .top 1329233066387316785821413048166907905),
    (1329227995784925317637335749524193281, .nonnormal ⟨2⟩ ⟨49⟩),
    (1329227995939658377814620332131090433, .nonnormal ⟨2⟩ ⟨47⟩),
    (1329229263435516101133208557251985409, .nonnormal ⟨43⟩ ⟨28⟩),
    (5316911983139663491615228241121378305, .nonnormal ⟨43⟩ ⟨122⟩),
    (5316913250790263719844629738898325505, .nonnormal ⟨43⟩ ⟨100⟩),
    (6646139978924579364519035301401722885, .nonnormal ⟨43⟩ ⟨2⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock32_checked : degreeEightPacketBlock32.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock33 : DegreeEightQuotientBlock :=
  ⟨⟨21267648249473872990920982019843293185, 21267648249473872990920982019843293185, 1073741825, [⟨55⟩, ⟨43⟩, ⟨30⟩], [⟨55⟩, ⟨43⟩, ⟨30⟩]⟩, [
    (1, .top 1073741825),
    (36028797018963969, .nonnormal ⟨43⟩ ⟨55⟩),
    (2417851639229258349412353, .nonnormal ⟨43⟩ ⟨81⟩),
    (316912650057057350374175801345, .nonnormal ⟨43⟩ ⟨98⟩),
    (21267647932558653966460912964485513217, .nonnormal ⟨43⟩ ⟨124⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock33_checked : degreeEightPacketBlock33.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock34 : DegreeEightQuotientBlock :=
  ⟨⟨21267648249481579892993997085998055425, 21267648249481579892993997085998055425, 1073741825, [⟨53⟩, ⟨41⟩, ⟨30⟩], [⟨53⟩, ⟨41⟩, ⟨30⟩]⟩, [
    (1, .top 1073741825),
    (2199023255553, .nonnormal ⟨53⟩ ⟨41⟩),
    (604462909807314587353089, .nonnormal ⟨53⟩ ⟨79⟩),
    (316912650057057350374175801345, .nonnormal ⟨41⟩ ⟨98⟩),
    (21267647932558653966460912964485513217, .nonnormal ⟨41⟩ ⟨124⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock34_checked : degreeEightPacketBlock34.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock35 : DegreeEightQuotientBlock :=
  ⟨⟨22596881315871465646218128813266567185, 22596881315871465646218128813266567185, 1073741825, [⟨53⟩, ⟨41⟩, ⟨26⟩, ⟨4⟩], [⟨53⟩, ⟨41⟩, ⟨26⟩, ⟨4⟩]⟩, [
    (1, .top 1329233066387316785821413048166907905),
    (17, .nonnormal ⟨41⟩ ⟨4⟩),
    (67108865, .nonnormal ⟨41⟩ ⟨26⟩),
    (2199023255553, .nonnormal ⟨4⟩ ⟨41⟩),
    (36028797018963969, .nonnormal ⟨4⟩ ⟨55⟩),
    (604462909807314587353089, .nonnormal ⟨4⟩ ⟨79⟩),
    (2417851639229258349412353, .nonnormal ⟨4⟩ ⟨81⟩),
    (316912650057057350374175801345, .nonnormal ⟨41⟩ ⟨98⟩),
    (5070602400912917605986812821505, .top 1329233066387316785821413048166907905),
    (5070602400912953636982855041025, .nonnormal ⟨4⟩ ⟨41⟩),
    (5070605423227466642559749586945, .nonnormal ⟨4⟩ ⟨79⟩),
    (5387515050969974956360988622865, .nonnormal ⟨41⟩ ⟨4⟩),
    (1329227995784915872903807060280344577, .top 1329233066387316785821413048166907905),
    (1329227995785520335849643171886661633, .nonnormal ⟨4⟩ ⟨55⟩),
    (1329227995787333724543038517653012481, .nonnormal ⟨4⟩ ⟨41⟩),
    (1329228312697565929961157434523254785, .nonnormal ⟨41⟩ ⟨26⟩),
    (21267647932558653966460912964485513217, .nonnormal ⟨41⟩ ⟨124⟩),
    (21267653003161054879378518951365443585, .nonnormal ⟨41⟩ ⟨26⟩),
    (22596875928343569839364720024765857809, .nonnormal ⟨41⟩ ⟨4⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock35_checked : degreeEightPacketBlock35.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock36 : DegreeEightQuotientBlock :=
  ⟨⟨22596881316052096164145836422928007185, 22596881316052096164145836422928007185, 1073741825, [⟨45⟩, ⟨98⟩, ⟨26⟩, ⟨4⟩], [⟨45⟩, ⟨98⟩, ⟨26⟩, ⟨4⟩]⟩, [
    (1, .top 1329233066387316785821413048166907905),
    (17, .nonnormal ⟨45⟩ ⟨4⟩),
    (67108865, .nonnormal ⟨45⟩ ⟨26⟩),
    (316912650057057350374175801345, .nonnormal ⟨45⟩ ⟨98⟩),
    (5070602400912917605986812821505, .top 1329233066387316785821413048166907905),
    (5070602400912919892970998595585, .nonnormal ⟨4⟩ ⟨45⟩),
    (5070641124318077137077565128705, .nonnormal ⟨4⟩ ⟨75⟩),
    (5387515050969974956360988622865, .nonnormal ⟨45⟩ ⟨4⟩),
    (1329227995784915872903807060280344577, .top 1329233066387316785821413048166907905),
    (1329227995784925317637335749524193281, .nonnormal ⟨4⟩ ⟨49⟩),
    (1329227995939658377814620332131090433, .nonnormal ⟨4⟩ ⟨47⟩),
    (1329228312697565929961157434523254785, .nonnormal ⟨45⟩ ⟨26⟩),
    (21267647932558653966460912964485513217, .nonnormal ⟨45⟩ ⟨124⟩),
    (21267653003161054879378518951365443585, .nonnormal ⟨45⟩ ⟨26⟩),
    (22596875928343569839364720024765857809, .nonnormal ⟨45⟩ ⟨4⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock36_checked : degreeEightPacketBlock36.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock37 : DegreeEightQuotientBlock :=
  ⟨⟨79753679747094952374228423616820674755, 79753679747094952374228423616820674755, 65, [⟨122⟩, ⟨6⟩, ⟨1⟩], [⟨122⟩, ⟨6⟩, ⟨1⟩]⟩, [
    (1, .top 65),
    (3, .nonnormal ⟨122⟩ ⟨1⟩),
    (129, .nonnormal ⟨122⟩ ⟨7⟩),
    (5316911983139663491615228241121378305, .nonnormal ⟨1⟩ ⟨122⟩),
    (21267647932558653966460912964485513217, .nonnormal ⟨1⟩ ⟨124⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock37_checked : degreeEightPacketBlock37.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock38 : DegreeEightQuotientBlock :=
  ⟨⟨86399819726020145646426823719072563265, 86399819726020145646426823719072563265, 1329227995784915872903807060280344577, [⟨49⟩, ⟨120⟩, ⟨6⟩], [⟨49⟩, ⟨120⟩, ⟨6⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (65, .nonnormal ⟨49⟩ ⟨6⟩),
    (36028797018963969, .nonnormal ⟨6⟩ ⟨55⟩),
    (604462909807314587353089, .nonnormal ⟨6⟩ ⟨79⟩),
    (85070591730234615865843651857942052865, .nonnormal ⟨49⟩ ⟨126⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock38_checked : degreeEightPacketBlock38.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock39 : DegreeEightQuotientBlock :=
  ⟨⟨86399819726176692095297503647445811265, 86399819726176692095297503647445811265, 1329227995784915872903807060280344577, [⟨41⟩, ⟨120⟩, ⟨6⟩], [⟨41⟩, ⟨120⟩, ⟨6⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (65, .nonnormal ⟨41⟩ ⟨6⟩),
    (2199023255553, .nonnormal ⟨6⟩ ⟨41⟩),
    (2417851639229258349412353, .nonnormal ⟨6⟩ ⟨81⟩),
    (85070591730234615865843651857942052865, .nonnormal ⟨41⟩ ⟨126⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock39_checked : degreeEightPacketBlock39.check sylowProperPacket = true := by
  decide +kernel

end Erdos1162.TreeSylowEight
end M499

section M500
namespace Erdos1162.TreeSylowEight

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock40 : DegreeEightQuotientBlock :=
  ⟨⟨86399822895146032309320962660651499585, 86399822895146032309320962660651499585, 1, [⟨27⟩, ⟨120⟩, ⟨6⟩], [⟨27⟩, ⟨120⟩, ⟨6⟩]⟩, [
    ]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock40_checked : degreeEightPacketBlock40.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock41 : DegreeEightQuotientBlock :=
  ⟨⟨86399824875898641093384605432000020545, 86399824875898641093384605432000020545, 1329227995784915872903807060280344577, [⟨43⟩, ⟨96⟩, ⟨24⟩, ⟨6⟩], [⟨43⟩, ⟨96⟩, ⟨24⟩, ⟨6⟩]⟩, [
    (1, .top 1329233066387316785821413048166907905),
    (65, .nonnormal ⟨43⟩ ⟨6⟩),
    (16777217, .nonnormal ⟨43⟩ ⟨24⟩),
    (1073741825, .top 1329233066387316785821413048166907905),
    (1090519105, .nonnormal ⟨43⟩ ⟨6⟩),
    (151115727460625813602305, .nonnormal ⟨6⟩ ⟨43⟩),
    (9671406565924233726132225, .nonnormal ⟨6⟩ ⟨53⟩),
    (79228162514264337593543950337, .nonnormal ⟨43⟩ ⟨96⟩),
    (5070602400912917605986812821505, .top 1329233066387316785821413048166907905),
    (5070602400912919892970998595585, .nonnormal ⟨6⟩ ⟨45⟩),
    (5070641124318077137077565128705, .nonnormal ⟨6⟩ ⟨75⟩),
    (5149830563427181943580356771905, .nonnormal ⟨43⟩ ⟨6⟩),
    (85070591730234615865843651857942052865, .nonnormal ⟨43⟩ ⟨126⟩),
    (85070591809462778380107989452559745025, .nonnormal ⟨43⟩ ⟨96⟩),
    (85070596800837016778761257844771651585, .nonnormal ⟨43⟩ ⟨24⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock41_checked : degreeEightPacketBlock41.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock42 : DegreeEightQuotientBlock :=
  ⟨⟨86399824876007869430158812029743267905, 86399824876007869430158812029743267905, 1329227995784915872903807060280344577, [⟨41⟩, ⟨96⟩, ⟨24⟩, ⟨6⟩], [⟨41⟩, ⟨96⟩, ⟨24⟩, ⟨6⟩]⟩, [
    (1, .top 1329233066387316785821413048166907905),
    (65, .nonnormal ⟨41⟩ ⟨6⟩),
    (16777217, .nonnormal ⟨41⟩ ⟨24⟩),
    (1073741825, .top 1329233066387316785821413048166907905),
    (1090519105, .nonnormal ⟨41⟩ ⟨6⟩),
    (2199023255553, .nonnormal ⟨6⟩ ⟨41⟩),
    (36028797018963969, .nonnormal ⟨6⟩ ⟨55⟩),
    (604462909807314587353089, .nonnormal ⟨6⟩ ⟨79⟩),
    (604462909809514684350465, .nonnormal ⟨6⟩ ⟨41⟩),
    (2417851639229258349412353, .nonnormal ⟨6⟩ ⟨81⟩),
    (2417851675258056442118145, .nonnormal ⟨6⟩ ⟨55⟩),
    (79228162514264337593543950337, .nonnormal ⟨41⟩ ⟨96⟩),
    (5070602400912917605986812821505, .top 1329233066387316785821413048166907905),
    (5070602400912953636982855041025, .nonnormal ⟨6⟩ ⟨41⟩),
    (5070605423227466642559749586945, .nonnormal ⟨6⟩ ⟨79⟩),
    (5149830563427181943580356771905, .nonnormal ⟨41⟩ ⟨6⟩),
    (85070591730234615865843651857942052865, .nonnormal ⟨41⟩ ⟨126⟩),
    (85070591809462778380107989452559745025, .nonnormal ⟨41⟩ ⟨96⟩),
    (85070596800837016778761257844771651585, .nonnormal ⟨41⟩ ⟨24⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock42_checked : degreeEightPacketBlock42.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock43 : DegreeEightQuotientBlock :=
  ⟨⟨86399830025680658593111346081116979265, 86399830025680658593111346081116979265, 1, [⟨25⟩, ⟨120⟩, ⟨6⟩], [⟨25⟩, ⟨120⟩, ⟨6⟩]⟩, [
    ]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock43_checked : degreeEightPacketBlock43.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock44 : DegreeEightQuotientBlock :=
  ⟨⟨86399830025759852679065733246578851905, 86399830025759852679065733246578851905, 1329227995784915872903807060280344577, [⟨40⟩, ⟨25⟩, ⟨120⟩, ⟨6⟩], [⟨40⟩, ⟨25⟩, ⟨120⟩, ⟨6⟩]⟩, [
    (1, .top 1329228154241240901432482247401799681),
    (65, .nonnormal ⟨40⟩ ⟨6⟩),
    (1099511627777, .nonnormal ⟨6⟩ ⟨40⟩),
    (36028797018963969, .nonnormal ⟨6⟩ ⟨55⟩),
    (604462909807314587353089, .nonnormal ⟨6⟩ ⟨79⟩),
    (1208925819614629174706177, .nonnormal ⟨6⟩ ⟨80⟩),
    (85070591730234615865843651857942052865, .nonnormal ⟨40⟩ ⟨126⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock44_checked : degreeEightPacketBlock44.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock45 : DegreeEightQuotientBlock :=
  ⟨⟨86399830025838125903501073210765475905, 86399830025838125903501073210765475905, 1329227995784915872903807060280344577, [⟨41⟩, ⟨25⟩, ⟨120⟩, ⟨6⟩], [⟨41⟩, ⟨25⟩, ⟨120⟩, ⟨6⟩]⟩, [
    (1, .top 1329238136989717698739019036053471233),
    (65, .nonnormal ⟨41⟩ ⟨6⟩),
    (2199023255553, .nonnormal ⟨6⟩ ⟨41⟩),
    (281474976710657, .nonnormal ⟨6⟩ ⟨48⟩),
    (4722366482869645213697, .nonnormal ⟨6⟩ ⟨72⟩),
    (2417851639229258349412353, .nonnormal ⟨6⟩ ⟨81⟩),
    (85070591730234615865843651857942052865, .nonnormal ⟨41⟩ ⟨126⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock45_checked : degreeEightPacketBlock45.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock46 : DegreeEightQuotientBlock :=
  ⟨⟨86608328059033922603608154638618470465, 86608328059033922603608154638618470465, 1329228075013078387168144653841072129, [⟨11⟩, ⟨40⟩, ⟨96⟩, ⟨24⟩, ⟨6⟩], [⟨11⟩, ⟨40⟩, ⟨96⟩, ⟨24⟩, ⟨6⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (65, .nonnormal ⟨40⟩ ⟨6⟩),
    (16777217, .nonnormal ⟨11⟩ ⟨24⟩),
    (1073741825, .nonnormal ⟨40⟩ ⟨30⟩),
    (1090519105, .nonnormal ⟨40⟩ ⟨6⟩),
    (1099511627777, .nonnormal ⟨6⟩ ⟨40⟩),
    (281474976710657, .nonnormal ⟨6⟩ ⟨48⟩),
    (282574505115649, .nonnormal ⟨6⟩ ⟨40⟩),
    (4722366482869645213697, .nonnormal ⟨6⟩ ⟨72⟩),
    (1208925819614629174706177, .nonnormal ⟨6⟩ ⟨80⟩),
    (1213648186097498836697089, .nonnormal ⟨6⟩ ⟨72⟩),
    (79228162514264337593543950337, .nonnormal ⟨11⟩ ⟨96⟩),
    (79228167236630821562700791809, .nonnormal ⟨6⟩ ⟨40⟩),
    (79229371440084233697695367169, .nonnormal ⟨6⟩ ⟨48⟩),
    (5070602400912917605986812821505, .nonnormal ⟨40⟩ ⟨102⟩),
    (5149830563427181943580356771905, .nonnormal ⟨40⟩ ⟨6⟩),
    (1329227995784915872903807060280344577, .top 1329228075090751871096469345569603585),
    (1329227995784920595270571404902268929, .nonnormal ⟨11⟩ ⟨48⟩),
    (1329227995785218104376725116083503105, .top 1329228075090751871096469345569603585),
    (1329227995786124798723422788966678529, .nonnormal ⟨11⟩ ⟨40⟩),
    (1329227995862287125359213696205717505, .top 1329228075090751871096469345569603585),
    (1329233066387316785821413048166907905, .nonnormal ⟨11⟩ ⟨30⟩),
    (1329233066388827943113946832656400385, .nonnormal ⟨11⟩ ⟨30⟩),
    (1329233066464692760643584028714205185, .nonnormal ⟨11⟩ ⟨30⟩),
    (1329390265042636653005647610848477185, .nonnormal ⟨6⟩ ⟨19⟩),
    (1329877032892535105980704770106589185, .nonnormal ⟨6⟩ ⟨21⟩),
    (1370766370730566338989111034758825985, .nonnormal ⟨6⟩ ⟨11⟩),
    (1495381497734212667060461582776541185, .nonnormal ⟨6⟩ ⟨13⟩),
    (85070591730234615865843651857942052865, .nonnormal ⟨40⟩ ⟨126⟩),
    (85070591809462778380107989452559745025, .nonnormal ⟨40⟩ ⟨30⟩),
    (85070596800837016778761257844771651585, .nonnormal ⟨40⟩ ⟨102⟩),
    (86399819726019531738747458918222397505, .nonnormal ⟨11⟩ ⟨6⟩),
    (86399819726019838692587141318647480385, .nonnormal ⟨11⟩ ⟨6⟩),
    (86399819726098111917022481282834104385, .nonnormal ⟨11⟩ ⟨6⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock46_checked : degreeEightPacketBlock46.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock47 : DegreeEightQuotientBlock :=
  ⟨⟨87077460221020038291127261229920453185, 87077460221020038291127261229920453185, 1329228075013078387168144653841072129, [⟨9⟩, ⟨40⟩, ⟨96⟩, ⟨24⟩, ⟨6⟩], [⟨9⟩, ⟨40⟩, ⟨96⟩, ⟨24⟩, ⟨6⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (65, .nonnormal ⟨40⟩ ⟨6⟩),
    (16777217, .nonnormal ⟨9⟩ ⟨24⟩),
    (1073741825, .nonnormal ⟨40⟩ ⟨30⟩),
    (1090519105, .nonnormal ⟨40⟩ ⟨6⟩),
    (1099511627777, .nonnormal ⟨6⟩ ⟨40⟩),
    (1108101562881, .nonnormal ⟨6⟩ ⟨9⟩),
    (281474976710657, .nonnormal ⟨6⟩ ⟨48⟩),
    (282024740913153, .nonnormal ⟨6⟩ ⟨23⟩),
    (282574505115649, .nonnormal ⟨6⟩ ⟨40⟩),
    (4722366482869645213697, .nonnormal ⟨6⟩ ⟨72⟩),
    (7083549724304467853313, .nonnormal ⟨6⟩ ⟨15⟩),
    (1208925819614629174706177, .nonnormal ⟨6⟩ ⟨80⟩),
    (1208962713102776593940481, .nonnormal ⟨6⟩ ⟨17⟩),
    (1213648186097498836697089, .nonnormal ⟨6⟩ ⟨72⟩),
    (79228162514264337593543950337, .nonnormal ⟨9⟩ ⟨96⟩),
    (79228167236630821562700791809, .nonnormal ⟨6⟩ ⟨40⟩),
    (79229371440084233697695367169, .nonnormal ⟨6⟩ ⟨48⟩),
    (5070602400912917605986812821505, .nonnormal ⟨40⟩ ⟨102⟩),
    (5149830563427181943580356771905, .nonnormal ⟨40⟩ ⟨6⟩),
    (40564820416229304577711753134081, .nonnormal ⟨6⟩ ⟨57⟩),
    (2596188043348670946715519913295873, .nonnormal ⟨6⟩ ⟨48⟩),
    (10384594336039674899752229619630081, .nonnormal ⟨6⟩ ⟨40⟩),
    (664613997892462668041758436640161793, .nonnormal ⟨6⟩ ⟨63⟩),
    (1329227995784915872903807060280344577, .top 1329228075014292035354524727149330433),
    (1329227995784920595270571404902268929, .top 1329228075014292035354524727149330433),
    (1329227995785218104376725116083503105, .nonnormal ⟨9⟩ ⟨54⟩),
    (1329227995786124798723422788966678529, .top 1329228075014292035354524727149330433),
    (1329227995862287125359213696205717505, .nonnormal ⟨9⟩ ⟨46⟩),
    (1329233066387316785821413048166907905, .nonnormal ⟨9⟩ ⟨30⟩),
    (1329233066388827943113946832656400385, .nonnormal ⟨9⟩ ⟨30⟩),
    (1329233066464692760643584028714205185, .nonnormal ⟨9⟩ ⟨30⟩),
    (1329268560605332139101874018964340737, .nonnormal ⟨6⟩ ⟨17⟩),
    (1331824183828269266217005999603056641, .nonnormal ⟨6⟩ ⟨23⟩),
    (1339612590122164473623173927664615937, .nonnormal ⟨6⟩ ⟨9⟩),
    (1993841993677380902129088406719856641, .nonnormal ⟨6⟩ ⟨15⟩),
    (85070591730234615865843651857942052865, .nonnormal ⟨40⟩ ⟨126⟩),
    (85070591809462778380107989452559745025, .nonnormal ⟨40⟩ ⟨30⟩),
    (85070596800837016778761257844771651585, .nonnormal ⟨40⟩ ⟨102⟩),
    (86399819726019531738747458918222397505, .nonnormal ⟨9⟩ ⟨6⟩),
    (86399819726019838692587141318647480385, .nonnormal ⟨9⟩ ⟨6⟩),
    (86399819726098111917022481282834104385, .nonnormal ⟨9⟩ ⟨6⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock47_checked : degreeEightPacketBlock47.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock48 : DegreeEightQuotientBlock :=
  ⟨⟨87729050574018298125167419346487607425, 87729050574018298125167419346487607425, 85070591730234615865843651857942052865, [⟨27⟩, ⟨121⟩, ⟨7⟩], [⟨27⟩, ⟨121⟩, ⟨7⟩]⟩, [
    (1, .top 85070591730234615865843651857942052865),
    (129, .nonnormal ⟨27⟩ ⟨7⟩),
    (268435457, .nonnormal ⟨7⟩ ⟨28⟩),
    (316912650057057350374175801345, .nonnormal ⟨7⟩ ⟨98⟩),
    (2658455991569831745807614120560689153, .nonnormal ⟨27⟩ ⟨121⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock48_checked : degreeEightPacketBlock48.check sylowProperPacket = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def degreeEightPacketBlock49 : DegreeEightQuotientBlock :=
  ⟨⟨112984386376317983100976908038895042645, 112984386376317983100976908038895042645, 1329233066387316785821413048166907905, [⟨41⟩, ⟨96⟩, ⟨24⟩, ⟨4⟩, ⟨2⟩], [⟨41⟩, ⟨96⟩, ⟨24⟩, ⟨4⟩, ⟨2⟩]⟩, [
    (1, .top 1329233066387316785821413048166907905),
    (5, .nonnormal ⟨41⟩ ⟨2⟩),
    (17, .nonnormal ⟨41⟩ ⟨4⟩),
    (65, .nonnormal ⟨41⟩ ⟨6⟩),
    (85, .nonnormal ⟨41⟩ ⟨2⟩),
    (16777217, .nonnormal ⟨41⟩ ⟨24⟩),
    (67108865, .nonnormal ⟨41⟩ ⟨26⟩),
    (83886085, .nonnormal ⟨41⟩ ⟨2⟩),
    (268435457, .nonnormal ⟨41⟩ ⟨28⟩),
    (285212689, .nonnormal ⟨41⟩ ⟨4⟩),
    (335544385, .nonnormal ⟨41⟩ ⟨6⟩),
    (1073741825, .top 22596881315858620809339676386895331345),
    (1090519105, .nonnormal ⟨41⟩ ⟨6⟩),
    (1140850705, .top 22596881315858620809339676386895331345),
    (1342177285, .nonnormal ⟨41⟩ ⟨2⟩),
    (1426063445, .nonnormal ⟨41⟩ ⟨2⟩),
    (2199023255553, .nonnormal ⟨2⟩ ⟨41⟩),
    (36028797018963969, .nonnormal ⟨2⟩ ⟨55⟩),
    (151115727460625813602305, .nonnormal ⟨2⟩ ⟨43⟩),
    (604462909807314587353089, .nonnormal ⟨2⟩ ⟨79⟩),
    (604462909809514684350465, .nonnormal ⟨2⟩ ⟨41⟩),
    (755578637270139491319825, .nonnormal ⟨2⟩ ⟨41⟩),
    (2417851639229258349412353, .nonnormal ⟨2⟩ ⟨81⟩),
    (2417851675258056442118145, .nonnormal ⟨2⟩ ⟨55⟩),
    (9671406565924233726132225, .nonnormal ⟨2⟩ ⟨53⟩),
    (12089258241182289161617425, .nonnormal ⟨2⟩ ⟨53⟩),
    (79228162514264337593543950337, .nonnormal ⟨41⟩ ⟨96⟩),
    (316912650057057350374175801345, .nonnormal ⟨41⟩ ⟨98⟩),
    (396140812571321687967719751685, .nonnormal ⟨41⟩ ⟨2⟩),
    (1267650600228229401496703205377, .nonnormal ⟨41⟩ ⟨100⟩),
    (1346878762742493739090247155729, .nonnormal ⟨41⟩ ⟨4⟩),
    (1584563250285286751870879006785, .nonnormal ⟨41⟩ ⟨6⟩),
    (5070602400912917605986812821505, .top 6646146317177580505666042786259927045),
    (5070602400912919892970998595585, .nonnormal ⟨4⟩ ⟨45⟩),
    (5070602400912953636982855041025, .nonnormal ⟨4⟩ ⟨41⟩),
    (5070605423227466642559749586945, .nonnormal ⟨4⟩ ⟨79⟩),
    (5070641124318077137077565128705, .nonnormal ⟨4⟩ ⟨75⟩),
    (5149830563427181943580356771905, .nonnormal ⟨41⟩ ⟨6⟩),
    (5387515050969974956360988622865, .nonnormal ⟨41⟩ ⟨4⟩),
    (6338253001141147007483516026885, .top 6646146317177580505666042786259927045),
    (6338253001141185325463744020485, .nonnormal ⟨4⟩ ⟨41⟩),
    (6338294746860855575147205099525, .nonnormal ⟨4⟩ ⟨75⟩),
    (6734393813712468695451235778645, .nonnormal ⟨41⟩ ⟨4⟩),
    (1329227995784915872903807060280344577, .top 86399824875850095165929402499669688385),
    (1329227995784925317637335749524193281, .nonnormal ⟨2⟩ ⟨49⟩),
    (1329227995785520335849643171886661633, .nonnormal ⟨2⟩ ⟨55⟩),
    (1329227995787333724543038517653012481, .nonnormal ⟨2⟩ ⟨41⟩),
    (1329227995939658377814620332131090433, .nonnormal ⟨2⟩ ⟨47⟩),
    (1329228075013078387168144653841072129, .top 86399824875850095165929402499669688385),
    (1329228075015505683540904800457588737, .nonnormal ⟨2⟩ ⟨41⟩),
    (1329228075168425355024794037298135041, .nonnormal ⟨2⟩ ⟨47⟩),
    (1329228312697565929961157434523254785, .nonnormal ⟨41⟩ ⟨26⟩),
    (1329229263435516101133208557251985409, .nonnormal ⟨41⟩ ⟨28⟩),
    (5316911983139663491615228241121378305, .nonnormal ⟨41⟩ ⟨122⟩),
    (5316912062367826005879565834732437505, .nonnormal ⟨41⟩ ⟨26⟩),
    (5316912300052313548672578615313956865, .nonnormal ⟨41⟩ ⟨24⟩),
    (5316913250790263719844629738898325505, .nonnormal ⟨41⟩ ⟨100⟩),
    (5316917053742064404532834228202635265, .top 6646146317177580505666042786259927045),
    (5316917053745086719084157785325174785, .nonnormal ⟨4⟩ ⟨45⟩),
    (5316917053780787809728396314997161985, .nonnormal ⟨4⟩ ⟨41⟩),
    (6646139978924579364519035301401722885, .nonnormal ⟨41⟩ ⟨2⟩),
    (6646140375065391935840723269205360645, .nonnormal ⟨41⟩ ⟨2⟩),
    (21267647932558653966460912964485513217, .nonnormal ⟨41⟩ ⟨124⟩),
    (21267648011786816480725250558297899009, .nonnormal ⟨41⟩ ⟨28⟩),
    (21267648249471304023518263339735056385, .top 22596881315858620809339676386895331345),
    (21267648249473872990920982019843293185, .nonnormal ⟨2⟩ ⟨43⟩),
    (21267648249481579892993997085998055425, .nonnormal ⟨2⟩ ⟨41⟩),
    (21267649200209254194690314461205495809, .nonnormal ⟨41⟩ ⟨24⟩),
    (21267653003161054879378518951365443585, .nonnormal ⟨41⟩ ⟨26⟩),
    (22596875928343569839364720024765857809, .nonnormal ⟨41⟩ ⟨4⟩),
    (22596877275222332581858459115298226193, .nonnormal ⟨41⟩ ⟨4⟩),
    (26584559915698317458076141205606891585, .nonnormal ⟨41⟩ ⟨6⟩),
    (26584561500261567743362893077576417345, .nonnormal ⟨41⟩ ⟨6⟩),
    (26584565065528880885258084786299207745, .nonnormal ⟨41⟩ ⟨6⟩),
    (85070591730234615865843651857942052865, .nonnormal ⟨41⟩ ⟨126⟩),
    (85070591809462778380107989452559745025, .nonnormal ⟨41⟩ ⟨96⟩),
    (85070592047147265922901002232386289665, .nonnormal ⟨41⟩ ⟨28⟩),
    (85070592997885216094073053354712367105, .nonnormal ⟨41⟩ ⟨26⟩),
    (85070596800837016778761257844771651585, .nonnormal ⟨41⟩ ⟨24⟩),
    (86399819726019531738747458918222397505, .top 86399824875850095165929402499669688385),
    (86399819726020145646426823719072563265, .nonnormal ⟨2⟩ ⟨49⟩),
    (86399819726176692095297503647445811265, .nonnormal ⟨2⟩ ⟨41⟩),
    (86399821310582782024034210789436948545, .nonnormal ⟨41⟩ ⟨26⟩),
    (90387503713374279357458880099063431185, .nonnormal ⟨41⟩ ⟨4⟩),
    (90387505060253042099952619190451437585, .nonnormal ⟨41⟩ ⟨96⟩),
    (90387509100889330327433836460337266705, .nonnormal ⟨41⟩ ⟨4⟩),
    (106338239662793269832304564822427566085, .nonnormal ⟨41⟩ ⟨2⟩),
    (106338240058934082403626252791489495045, .nonnormal ⟨41⟩ ⟨2⟩),
    (106338246001046270973451572306027479045, .nonnormal ⟨41⟩ ⟨24⟩),
    (112984379641717849196823600123829289045, .nonnormal ⟨41⟩ ⟨2⟩)]⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem degreeEightPacketBlock49_checked : degreeEightPacketBlock49.check sylowProperPacket = true := by
  decide +kernel

end Erdos1162.TreeSylowEight
end M500
