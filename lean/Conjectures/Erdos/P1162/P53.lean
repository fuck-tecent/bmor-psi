import Conjectures.Erdos.P1162.P03
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P27
import Conjectures.Erdos.P1162.P29
import Conjectures.Erdos.P1162.P32
import Conjectures.Erdos.P1162.P33
import Conjectures.Erdos.P1162.P35
import Conjectures.Erdos.P1162.P37
import Conjectures.Erdos.P1162.P40
import Conjectures.Erdos.P1162.P42
import Conjectures.Erdos.P1162.P44
import Conjectures.Erdos.P1162.P45
import Conjectures.Erdos.P1162.P46
import Conjectures.Erdos.P1162.P47
import Conjectures.Erdos.P1162.P49
import Conjectures.Erdos.P1162.P50
import Conjectures.Erdos.P1162.P51
import Conjectures.Erdos.P1162.P52
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M962
open Equiv
open scoped commutatorElement

namespace Erdos1162

theorem two_triple_intersection_ne_bot {G : Type} [Group G] (A N : Subgroup G)
    [A.Normal] [N.Normal] (hA : Subgroup.centralizer (A : Set G) ≤ A) (hN : N ≠ ⊥) :
    A ⊓ N ≠ ⊥ := by
  intro e
  have hc : ⁅N,A⁆ = ⊥ := by
    apply bot_unique
    exact (Subgroup.commutator_le_inf N A).trans (by rw [inf_comm,e])
  have hNA := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hc).trans hA
  exact hN ((inf_eq_right.mpr hNA).symm.trans e)

theorem card_ternary_image_mul_intersection {G : Type} [Group G]
    [Finite G] (A N : Subgroup G) [N.Normal] :
    Nat.card (A.map (QuotientGroup.mk' N)) * Nat.card (A ⊓ N : Subgroup G) = Nat.card A := by
  let f := (QuotientGroup.mk' N).comp A.subtype
  have hr : f.range = A.map (QuotientGroup.mk' N) := by
    rw [MonoidHom.range_comp,Subgroup.range_subtype]
  have hk : f.ker = (A ⊓ N).subgroupOf A := by
    ext x
    change (x.val : G ⧸ N) = 1 ↔ x.val ∈ A ∧ x.val ∈ N
    rw [QuotientGroup.eq_one_iff]
    exact ⟨fun h => ⟨x.property,h⟩,And.right⟩
  have hc := Subgroup.card_ker_mul_card_of_surjective f.rangeRestrict_surjective
  rw [MonoidHom.ker_rangeRestrict,hr,hk,
    Nat.card_congr ((A ⊓ N).subgroupOfEquivOfLe inf_le_left).toEquiv,mul_comm] at hc
  exact hc

theorem exists_axis_lift {G Q R : Type} [Group G] [Group Q] [Group R]
    (β : G →* Q) (hβ : Function.Surjective β)
    (π : G →* R) (hπ : Function.Surjective π) (hle : β.ker ≤ π.ker) :
    ∃ f : Q →* R, Function.Surjective f ∧ f.comp β = π := by
  choose s hs using hβ
  have hsame (x y : G) (h : β x = β y) : π x = π y := by
    have hk : x*y⁻¹ ∈ β.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel]
    have hp := MonoidHom.mem_ker.mp (hle hk)
    rwa [map_mul,map_inv,mul_inv_eq_one] at hp
  let f : Q →* R :=
    { toFun := fun q => π (s q)
      map_one' := by
        calc
          π (s 1) = π 1 := hsame _ _ ((hs 1).trans β.map_one.symm)
          _ = 1 := π.map_one
      map_mul' := by
        intro a b
        calc
          π (s (a*b)) = π (s a*s b) := hsame _ _ (by simp only [hs,map_mul])
          _ = π (s a) * π (s b) := π.map_mul _ _ }
  have hfactor (x : G) : f (β x) = π x := hsame _ _ (hs (β x))
  refine ⟨f,?_,MonoidHom.ext hfactor⟩
  intro y
  obtain ⟨x,rfl⟩ := hπ y
  exact ⟨β x,hfactor x⟩

theorem ternary_inverting_element_moves_image {G Q : Type}
    [Group G] [Group Q] [Finite Q] (A : Subgroup G) [A.Normal]
    (hA : ∀ a : A, a ^ 3 = 1) (f : G →* Q) (hC : Nat.card (A.map f) = 3)
    (u : G) (hu : ∀ a : A, MulAut.conjNormal u a = a⁻¹) :
    ∃ (g : Q) (c : A.map f), g*c.val ≠ c.val*g := by
  let : Nontrivial (A.map f) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c,hc⟩ := exists_ne (1 : A.map f)
  obtain ⟨a,ha,he⟩ := Subgroup.mem_map.mp c.property
  refine ⟨f u,c,?_⟩
  intro hcomm
  have hinv : f a = (f a)⁻¹ := by
    have hc' : f u * f a = f a * f u := he.symm ▸ hcomm
    have hx := congrArg (fun x : A => f x.val) (hu ⟨a,ha⟩)
    change f (u*a*u⁻¹) = f a⁻¹ at hx
    rw [map_mul,map_mul,map_inv,map_inv,hc',mul_assoc,mul_inv_cancel,mul_one] at hx
    exact hx
  have hpow : f a ^ 3 = 1 := by
    rw [← map_pow,show a^3=1 from congrArg Subtype.val (hA ⟨a,ha⟩),map_one]
  have htwo : f a ^ 2 = 1 := by
    calc
      f a ^ 2 = f a * (f a)⁻¹ := (pow_two _).trans (congrArg (fun x => f a*x) hinv)
      _ = 1 := mul_inv_cancel _
  have hfa : f a = 1 := by rwa [show 3 = 2+1 by decide,pow_succ,htwo,one_mul] at hpow
  exact hc (Subtype.ext (he.symm.trans hfa))

theorem six_even_polynomial_of_signed_ternary_chart
    (U : Subgroup (Perm (Fin 6))) {Q : Type} [Group Q] [Finite Q]
    (β : U →* Q) (hβ : Function.Surjective β)
    (ρ : Q →* Perm (Fin 4)) (hρ : Function.Injective ρ) (hQ : Nat.card Q ≤ 8)
    (hQpow : ∀ q : Q, q^4 = 1) (A : Subgroup U) [A.Normal] (hker : β.ker = A)
    (hK : Nat.card A = 3 ∨ Nat.card A = 9)
    (hKpow : ∀ k : A, k^3 = 1)
    (hfull : Nat.card A = 9 →
      Subgroup.centralizer (A : Set U) ≤ A ∧
        ∃ χ : A →* Multiplicative (ZMod 3),
          ∀ a : A, (∀ u : U, χ (MulAut.conjNormal u a) = 1) → a = 1)
    (hline : ∀ L : Subgroup U, L.Normal → L ≤ A → Nat.card L = 3 →
      Nat.card Q ≤ 4 ∧ (∀ q : Q, q^2 = 1) ∧
        (Nat.card Q = 4 → ∃ u : U, ∀ a : A, MulAut.conjNormal u a = a⁻¹)) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  subst A
  let A := β.ker
  let e := QuotientGroup.quotientKerEquivOfSurjective β hβ
  have hcardQ : Nat.card (U ⧸ A) = Nat.card Q := Nat.card_congr e.toEquiv
  rcases hK with hK3 | hK9
  · obtain ⟨hc,hs,hi⟩ := hline A inferInstance le_rfl hK3
    obtain ⟨f,hf⟩ := ternary_extension_embeds_five A hK3 (hcardQ.symm ▸ hc) (by
      intro q
      apply e.injective
      rw [map_pow,map_one,hs]) (fun h => by
      obtain ⟨u,hu⟩ := hi (hcardQ.symm.trans h)
      have hh := ternary_inverting_element_moves_image A hKpow (MonoidHom.id U)
        (by simpa only [Subgroup.map_id] using hK3) u hu
      obtain ⟨g,c,hc⟩ := hh
      exact ⟨g,⟨c.val,by simpa only [Subgroup.map_id] using c.property⟩,hc⟩)
    exact even_local_action_polynomial_of_faithful_predecessor (by decide : 0 < 6) U f hf
  obtain ⟨hcentral,χ,hχ⟩ := hfull hK9
  apply six_ternary_quotient_even_polynomial U A hKpow (fun u => by
    change β (u^4)=1
    rw [map_pow,hQpow]) hcentral χ hχ
  intro N hNormal hN
  let : N.Normal := hNormal
  let π := QuotientGroup.mk' N
  let C := A.map π
  let : C.Normal := (inferInstance : A.Normal).map π (QuotientGroup.mk'_surjective N)
  have hInt := two_triple_intersection_ne_bot A N hcentral hN
  have hcard := card_ternary_image_mul_intersection A N
  have hdvd : Nat.card (A ⊓ N : Subgroup U) ∣ 9 :=
    ⟨Nat.card C,by rw [mul_comm, hcard]; exact hK9.symm⟩
  have hInt3 : 3 ≤ Nat.card (A ⊓ N : Subgroup U) := by
    have hInt1 : Nat.card (A ⊓ N : Subgroup U) ≠ 1 := fun h =>
      hInt (Subgroup.card_eq_one.mp h)
    have hb := Nat.le_of_dvd (by decide : 0 < 9) hdvd
    have small : ∀ k : Fin 10, (k : ℕ) ∣ 9 → (k : ℕ) ≠ 1 → 3 ≤ (k : ℕ) := by decide
    exact small ⟨Nat.card (A ⊓ N : Subgroup U),Nat.lt_succ_of_le hb⟩ hdvd hInt1
  have hs : Nat.card C = 1 ∨ Nat.card C = 3 := by
    have hd : Nat.card C ∣ 9 := ⟨_,hK9.symm.trans hcard.symm⟩
    have hl : 0 < Nat.card C := Nat.card_pos
    have hc : Nat.card C ≤ 3 := by nlinarith [hcard.trans hK9]
    have small : ∀ k : Fin 4, (k : ℕ) ∣ 9 → 0 < (k : ℕ) →
        (k : ℕ) = 1 ∨ (k : ℕ) = 3 := by decide
    exact small ⟨Nat.card C,Nat.lt_succ_of_le hc⟩ hd hl
  rcases hs with hC | hC
  · have hc' : C = ⊥ := Subgroup.card_eq_one.mp hC
    have hk : β.ker ≤ π.ker := by
      intro a ha
      have hp : π a ∈ C := Subgroup.mem_map_of_mem π ha
      rw [hc',Subgroup.mem_bot] at hp
      exact hp
    obtain ⟨f,hf,_⟩ := exists_axis_lift β hβ π (QuotientGroup.mk'_surjective N) hk
    obtain ⟨g,hg⟩ := exists_perm_embedding_of_small_epimorphic_image hQ ρ hρ f hf
    let i : Fin 4 ↪ Fin 5 := Fin.castLEEmb (by decide)
    exact ⟨(Perm.viaEmbeddingHom i).comp g,(Perm.viaEmbeddingHom_injective i).comp hg⟩
  have hL : Nat.card (A ⊓ N : Subgroup U) = 3 := by
    rw [hC,hK9] at hcard
    omega
  obtain ⟨hc,hs,hi⟩ := hline (A ⊓ N) inferInstance inf_le_left hL
  let q := (QuotientGroup.mk' C).comp π
  have hq : Function.Surjective q :=
    (QuotientGroup.mk'_surjective C).comp (QuotientGroup.mk'_surjective N)
  have hk : β.ker ≤ q.ker := by
    intro a ha
    exact (QuotientGroup.eq_one_iff (π a)).mpr (Subgroup.mem_map_of_mem π ha)
  obtain ⟨f,hf,_⟩ := exists_axis_lift β hβ q hq hk
  have hcardSm : Nat.card ((U ⧸ N) ⧸ C) ≤ Nat.card Q := Nat.card_le_card_of_surjective f hf
  apply ternary_extension_embeds_five C hC (hcardSm.trans hc)
  · intro c
    obtain ⟨y,rfl⟩ := hf c
    rw [← map_pow,hs,map_one]
  · intro he
    obtain ⟨u,hu⟩ := hi (le_antisymm hc (he ▸ hcardSm))
    exact ternary_inverting_element_moves_image A hKpow π hC u hu

end Erdos1162
end M962

section M1029
open Equiv MulAction

namespace Erdos1162

abbrev HasNineImprimitiveOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  HasTransitiveOrbitWith 9 (fun U => ¬ IsPreprimitive U (Fin 9)) H

theorem nine_imprimitive_orbit_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasNineImprimitiveOrbit H) := by
  have h := (nine_signless_orbit_even_polynomial.union nine_mixed_orbit_even_polynomial).union
    nine_diagonal_orbit_even_polynomial
  apply h.mono
  intro n hn H hH
  obtain ⟨U,⟨htrans,hU⟩,u,hu⟩ := hH
  let := htrans
  rcases nine_imprimitive_sign_cases U hU with hS | hM | hD
  · exact Or.inl (Or.inl ⟨U,hS,u,hu⟩)
  · exact Or.inl (Or.inr ⟨U,hM,u,hu⟩)
  · exact Or.inr ⟨U,hD,u,hu⟩

end Erdos1162
end M1029

section M286
namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction TreeSylowEight BinaryPermutationGeneration ExtraspecialBinaryModule BinaryHighTop

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
  [IsPretransitive F.blockPerm.range (Fin 8)]

omit [Finite X] [IsPretransitive F.blockPerm.range (Fin 8)] in

theorem top_abelianization_pow_two_of_pow_two
    (hexp : ∀ a : Group.Abelianization U, a^2 = 1) :
    ∀ a : Group.Abelianization F.blockPerm.range, a^2 = 1 := by
  intro a
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (commutator F.blockPerm.range) a
  obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
  change Group.Abelianization.of (F.blockPerm.rangeRestrict u)^2 = 1
  rw [← Group.Abelianization.map_of,← map_pow,hexp,map_one]

theorem large_top_rank_five_model_dispatch
    (hU : IsPGroup 2 U) (hrank : 5 ≤ Group.rank U)
    (hexp : ∀ a : Group.Abelianization U, a^2 = 1) (hlarge : 32 < Nat.card F.blockPerm.range) :
    ∃ (p : Perm (Fin 8)) (H : Subgroup Element) (m : Mask) (k : Fin 15),
      let D := F.relabelBlocks p
      let K := D.normalSpace D.blockKernel le_rfl
      let R := binaryAugmentation D.blockPerm.range K
      D.blockPerm.range = H.map elementPermutation ∧ IndexTwoCensus.members H = maskRow m ∧
      ExtraspecialBlock.finBlock ≤ D.blockPerm.range ∧ 32 < Nat.card D.blockPerm.range ∧
      RankFivePair m k ∧ Nat.card K = 4 * Nat.card R ∧
      (∀ v : BitVec 8, vector v ∈ K ↔ inMask (moduleMask k) v = true) ∧
      (∀ v : BitVec 8, vector v ∈ R ↔ inMask (augmentationMask k) v = true) := by
  have hTop := hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  obtain ⟨p,H,m,hHp,hm,hrow,hE⟩ := large_top_mask_dispatch F.blockPerm.range hTop hlarge
    (F.top_abelianization_pow_two_of_pow_two hexp)
  let D := F.relabelBlocks p
  let : IsPretransitive D.blockPerm.range (Fin 8) := (F.isPretransitive_reindex_iff p).mpr inferInstance
  have hconj : p.permCongrHom.toMonoidHom = (MulAut.conj p).toMonoidHom := by
    ext q i
    rfl
  have hreindex : D.blockPerm.range = F.blockPerm.range.map (MulAut.conj p).toMonoidHom := by
    change (F.reindex p).blockPerm.range = _
    rw [F.reindex_range_blockPerm p,hconj]
  have hH : D.blockPerm.range = H.map elementPermutation := hreindex.trans hHp
  have hlargeD : 32 < Nat.card D.blockPerm.range := by
    have he : Nat.card F.blockPerm.range = Nat.card (F.blockPerm.range.map (MulAut.conj p).toMonoidHom) :=
      Nat.card_congr ((MulAut.conj p).subgroupMap F.blockPerm.range).toEquiv
    rw [hreindex,← he]
    exact hlarge
  obtain ⟨k,hpair,hcard,hK,hR⟩ := D.large_top_rank_five_kernel_profile
    hU hrank hlargeD H m hH hm (by simpa [largeTopMasks] using hrow) (hH.symm ▸ hE)
  exact ⟨p,H,m,k,hH,hm,hH.symm ▸ hE,hlargeD,hpair,hcard,hK,hR⟩

end Erdos1162.CyclicBlockCoordinates
end M286

section M356
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

private theorem normalGeneration_saturation_of_rank_le_nine_fin
    {n : ℕ} {U : Subgroup (Perm (Fin n))} (C : CyclicBlockCoordinates U 2 (Fin 16))
    (hU : IsPGroup 2 U) (htrans : IsPretransitive C.blockPerm.range (Fin 16))
    (hsq : ¬ ∀ u : U, C.blockPerm u ^ 2 = 1)
    (hrank : Group.rank U ≤ 9) (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤)
    (hnine : 9 ≤ normalGenerationNumber N) :
    N.map C.blockPerm.rangeRestrict ≠ ⊤ ∧
      normalGenerationNumber (N.map C.blockPerm.rangeRestrict) = 5 ∧
      (N.map C.blockPerm.rangeRestrict).index = 2 ∧
      6 ≤ Group.rank C.blockPerm.range ∧
      normalGenerationNumber (N ⊓ C.blockKernel) = 4 ∧
      relativeBurnsideDenominator (N ⊓ C.blockKernel) =
        relativeBurnsideDenominator N ⊓ (N ⊓ C.blockKernel) ∧
      ⁅C.blockKernel, N⁆ ≤ relativeBurnsideDenominator (N ⊓ C.blockKernel) := by
  let f := C.blockPerm.rangeRestrict
  let P := N.map f
  have hf : Function.Surjective f := C.blockPerm.rangeRestrict_surjective
  have hK : f.ker = C.blockKernel := MonoidHom.ker_rangeRestrict _
  have hI := Nat.card_fin 16
  let : P.Normal := Subgroup.Normal.map inferInstance _ hf
  have hB := hU.of_surjective f hf
  have hP : P ≠ ⊤ := by
    intro hfull
    let : Group.IsNilpotent U := hU.isNilpotent
    have h := C.normalGenerationNumber_add_one_le_top_of_map_eq_top hU N hfull hproper
    rw [normalGenerationNumber_top_eq_rank] at h
    omega
  have himage := normalGenerationNumber_le_five_of_card_eq_sixteen hB htrans hI P hP
  have hker : normalGenerationNumber (N ⊓ f.ker) ≤ 4 := by
    have h := C.normalGenerationNumber_le_card_div_four (N := N ⊓ C.blockKernel) hU htrans hsq
      inf_le_right
    rw [hK]
    simpa only [hI] using h
  obtain ⟨hfour, hfive, hDen, hComm⟩ :=
    relativeBurnside_saturation_of_intersection_image f hf hU N 4 5 hnine hker himage
  have hindex :=
    index_eq_two_of_five_le_normalGenerationNumber_of_card_eq_sixteen hB htrans hI P hP hfive.ge
  have hsix :=
    six_le_rank_of_five_le_normalGenerationNumber_of_card_eq_sixteen hB htrans hI P hP hfive.ge
  rw [hK] at hfour hDen hComm
  exact ⟨hP, hfive, hindex, hsix, hfour, hDen, hComm⟩

private noncomputable def numberPoints {X I : Type*} {U : Subgroup (Perm X)}
    (C : CyclicBlockCoordinates U 2 I) {n : ℕ} (e : X ≃ Fin n) :
    CyclicBlockCoordinates (numberedGroup U e) 2 I where
  coordinateEquiv := C.coordinateEquiv.trans e
  exists_apply_coordinateEquiv g hg := by
    obtain ⟨u, hu⟩ := (numberedGroupEquiv U e).surjective ⟨g, hg⟩
    refine ⟨C.blockPerm u, C.displacement u, fun i a => ?_⟩
    change g (e (C.coordinateEquiv (i, a))) =
      e (C.coordinateEquiv (C.blockPerm u i, a + C.displacement u i))
    have hgu : (numberedGroupEquiv U e u : Perm (Fin n)) = g := congrArg Subtype.val hu
    rw [← hgu, coe_numberedGroupEquiv_apply, numberedPermHom_apply]
    exact congrArg e (C.apply_coordinateEquiv u i a)

private theorem numberPoints_blockPerm {X I : Type*} {U : Subgroup (Perm X)}
    (C : CyclicBlockCoordinates U 2 I) {n : ℕ} (e : X ≃ Fin n) (u : U) :
    (C.numberPoints e).blockPerm (numberedGroupEquiv U e u) = C.blockPerm u := by
  apply Equiv.ext
  intro i
  exact (((C.numberPoints e).apply_coordinateEquiv_eq_iff
    (u := numberedGroupEquiv U e u) (i := i) (j := C.blockPerm u i) (a := 0)
    (b := C.displacement u i)).mp (by
      change (numberedGroupEquiv U e u : Perm (Fin n)) (e (C.coordinateEquiv (i, 0))) =
        e (C.coordinateEquiv (C.blockPerm u i, C.displacement u i))
      rw [coe_numberedGroupEquiv_apply, numberedPermHom_apply]
      change e ((u : Perm X) (C.coordinateEquiv (i, 0))) = _
      rw [C.apply_coordinateEquiv, zero_add])).1

theorem normalGeneration_saturation_of_rank_le_nine
    {X I : Type*} [Finite X] [Finite I] {U : Subgroup (Perm X)} (C : CyclicBlockCoordinates U 2 I)
    (hU : IsPGroup 2 U) (htrans : IsPretransitive C.blockPerm.range I)
    (hsq : ¬ ∀ u : U, C.blockPerm u ^ 2 = 1) (hI : Nat.card I = 16)
    (hrank : Group.rank U ≤ 9) (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤)
    (hnine : 9 ≤ normalGenerationNumber N) :
    N.map C.blockPerm.rangeRestrict ≠ ⊤ ∧
      normalGenerationNumber (N.map C.blockPerm.rangeRestrict) = 5 ∧
      (N.map C.blockPerm.rangeRestrict).index = 2 ∧
      6 ≤ Group.rank C.blockPerm.range ∧
      normalGenerationNumber (N ⊓ C.blockKernel) = 4 ∧
      relativeBurnsideDenominator (N ⊓ C.blockKernel) =
        relativeBurnsideDenominator N ⊓ (N ⊓ C.blockKernel) ∧
      ⁅C.blockKernel, N⁆ ≤ relativeBurnsideDenominator (N ⊓ C.blockKernel) := by
  let e := Finite.equivFin X
  let b := Finite.equivFinOfCardEq hI
  let φ := numberedGroupEquiv U e
  let D := (C.reindex b).numberPoints e
  let M := N.map φ.toMonoidHom
  let : M.Normal := Subgroup.Normal.map inferInstance _ φ.surjective
  have hM : M ≠ ⊤ := by
    intro h
    exact hproper (φ.mapSubgroup.injective (h.trans (Subgroup.map_equiv_top φ).symm))
  have hπ (u : U) : D.blockPerm (φ u) = b.permCongr (C.blockPerm u) :=
    ((C.reindex b).numberPoints_blockPerm e u).trans (C.reindex_blockPerm b u)
  have hD : IsPretransitive D.blockPerm.range (Fin 16) := by
    apply D.isPretransitive_range_blockPerm_iff.mpr
    intro i j
    obtain ⟨u, hu⟩ := C.isPretransitive_range_blockPerm_iff.mp htrans (b.symm i) (b.symm j)
    exact ⟨φ u, by rw [hπ, Equiv.permCongr_apply, hu, b.apply_symm_apply]⟩
  have hsq' : ¬ ∀ v : numberedGroup U e, D.blockPerm v ^ 2 = 1 := by
    intro h
    apply hsq
    intro u
    have hu := h (φ u)
    rw [hπ] at hu
    exact b.permCongrHom.injective (by rw [map_pow, map_one]; exact hu)
  have hrank' : Group.rank (numberedGroup U e) ≤ 9 := (Group.rank_congr φ) ▸ hrank
  have hnine' : 9 ≤ normalGenerationNumber M := (normalGenerationNumber_map_equiv φ N).symm ▸ hnine
  obtain ⟨hproper', hfive, hindex, hsix, hfour, hDen, hComm⟩ :=
    D.normalGeneration_saturation_of_rank_le_nine_fin (hU.of_equiv φ) hD hsq' hrank' M hM hnine'

  have hRange : D.blockPerm.range = C.blockPerm.range.map b.permCongrHom.toMonoidHom := by
    ext p
    change (∃ v, D.blockPerm v = p) ↔
      ∃ q, (∃ u, C.blockPerm u = q) ∧ b.permCongr q = p
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨u, rfl⟩ := φ.surjective v
      exact ⟨_, ⟨u, rfl⟩, (hπ u).symm⟩
    · rintro ⟨q, ⟨u, rfl⟩, rfl⟩
      exact ⟨φ u, hπ u⟩
  let ψ : C.blockPerm.range ≃* D.blockPerm.range :=
    (b.permCongrHom.subgroupMap _).trans (MulEquiv.subgroupCongr hRange.symm)
  have hcomp : D.blockPerm.rangeRestrict.comp φ.toMonoidHom =
      ψ.toMonoidHom.comp C.blockPerm.rangeRestrict := by
    ext u : 1
    exact Subtype.ext (hπ u)
  have hP : (N.map C.blockPerm.rangeRestrict).map ψ.toMonoidHom = M.map D.blockPerm.rangeRestrict := by
    rw [Subgroup.map_map, show M = N.map φ.toMonoidHom from rfl, Subgroup.map_map, hcomp]

  have hK : C.blockKernel.map φ.toMonoidHom = D.blockKernel := by
    ext v
    obtain ⟨u, rfl⟩ := φ.surjective v
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
    change C.blockPerm u = 1 ↔ D.blockPerm (φ u) = 1
    rw [hπ]
    exact (map_eq_one_iff b.permCongrHom b.permCongrHom.injective).symm
  have hB : (N ⊓ C.blockKernel).map φ.toMonoidHom = M ⊓ D.blockKernel := by
    rw [Subgroup.map_inf _ _ φ.toMonoidHom φ.injective, hK]
  refine ⟨?_, ?_, ?_, (Group.rank_congr ψ).symm ▸ hsix, ?_, ?_, ?_⟩
  · intro h
    apply hproper'
    rw [← hP, h]
    exact Subgroup.map_top_of_surjective ψ.toMonoidHom ψ.surjective
  · exact (normalGenerationNumber_map_equiv ψ _).symm.trans (hP.symm ▸ hfive)
  · exact (Subgroup.index_map_equiv _ ψ).symm.trans (hP.symm ▸ hindex)
  · exact (normalGenerationNumber_map_equiv φ _).symm.trans (hB.symm ▸ hfour)
  · apply Subgroup.map_injective (f := φ.toMonoidHom) φ.injective
    rw [map_relativeBurnsideDenominator_of_surjective φ.toMonoidHom φ.surjective,
      Subgroup.map_inf (relativeBurnsideDenominator N) (N ⊓ C.blockKernel)
        φ.toMonoidHom φ.injective,
      map_relativeBurnsideDenominator_of_surjective φ.toMonoidHom φ.surjective, hB]
    exact hDen
  · apply (Subgroup.map_le_map_iff_of_injective (f := φ.toMonoidHom) φ.injective).mp
    rw [Subgroup.map_commutator, hK,
      map_relativeBurnsideDenominator_of_surjective φ.toMonoidHom φ.surjective, hB]
    exact hComm

end Erdos1162.CyclicBlockCoordinates
end M356

section M408
namespace Erdos1162

open Equiv MulAction BinaryPermutationGeneration AlgebraicNormalForm
open AlgebraicNormalForm

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace CyclicBlockCoordinates

private theorem pairRowCoordinates_commonInnerMonomial {I : Type} {T : Subgroup (Perm I)}
    (E : CyclicBlockCoordinates T 2 (Fin 8)) (b : Fin 16) :
    E.pairCoordinates (commonInnerMonomial E b) = BinaryParityGraphCommonShears.commonShearRow b := by
  funext j
  refine Fin.addCases (m := 8) (n := 8) (fun k => ?_) (fun k => ?_) j
  · rw [E.pairCoordinates_left, BinaryParityGraphCommonShears.commonShearRow, Fin.append_left]
    change monomialFunction (digitSet b) (binaryCommonCoordinate (E.coordinateEquiv.symm (E.coordinateEquiv (k,0)))) = _
    rw [Equiv.symm_apply_apply]
  · rw [E.pairCoordinates_right, BinaryParityGraphCommonShears.commonShearRow, Fin.append_right]
    change monomialFunction (digitSet b) (binaryCommonCoordinate (E.coordinateEquiv.symm (E.coordinateEquiv (k,0)))) +
      monomialFunction (digitSet b) (binaryCommonCoordinate (E.coordinateEquiv.symm (E.coordinateEquiv (k,1)))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem generated_six_of_common_row_mem
    {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) (hrows : E.HasCommonInnerRows)
    (hc : ∀ b : Fin 16, digitSet b ∈ commonShearFamily →
      BinaryParityGraphCommonShears.commonShearRow b ∈ (F.normalSpace F.blockKernel le_rfl).map E.pairCoordinates)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  apply F.generated_six_of_common_inner_rows E hrows _ M hM
  intro b hb
  obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp (hc b hb)
  have he' : v = commonInnerMonomial E b := E.pairCoordinates_injective
    (he.trans (E.pairRowCoordinates_commonInnerMonomial b).symm)
  exact he' ▸ hv

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

theorem regular_inner_parity_graph_zero (hU : IsPGroup 2 U)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) (hrank : 4 ≤ normalGenerationNumber B)
    (hS : E.pairSumLayer (F.normalSpace B hB) =
      (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Regular.sumBasis).range)
    (hL : E.pairConstantLayer (F.normalSpace B hB) = BinaryParityGraph.parity.ker)
    (hActors : ∀ k : Fin 7, ∃ t : F.blockPerm.range,
      E.blockPerm t = RegularPairConfiguration.generatorPerm k ∧ E.displacement t = RegularPairConfiguration.generatorDisplacement k) :
    (F.normalSpace B hB).map E.pairCoordinates = (RegularPairConfiguration.columnInclusion 0).range := by
  obtain ⟨phi,hc⟩ := E.exists_pairCoordinates_eq_parityGraph _ BinaryParityGraphCommonShears.Regular.sumBasis hS hL
  obtain ⟨p,hp⟩ := BinaryParityGraphCommonShears.Regular.exists_form_mask phi
  rw [← hp, BinaryParityGraphCommonShears.Regular.matrix_eq] at hc
  have he := F.regular_outer_parity_form_eq_zero E hU B hB hrank p hc hActors
  simpa only [he] using hc

theorem extraspecial_inner_parity_graph_zero (hU : IsPGroup 2 U)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) (hrank : 4 ≤ normalGenerationNumber B)
    (hS : E.pairSumLayer (F.normalSpace B hB) =
      (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Extraspecial.sumBasis).range)
    (hL : E.pairConstantLayer (F.normalSpace B hB) = BinaryParityGraph.parity.ker)
    (hActors : ∀ k : Fin 7, ∃ t : F.blockPerm.range,
      E.blockPerm t = ExtraspecialPairConfiguration.generatorPerm k ∧ E.displacement t = ExtraspecialPairConfiguration.generatorDisplacement k) :
    (F.normalSpace B hB).map E.pairCoordinates = (ExtraspecialPairConfiguration.columnInclusion 0).range := by
  obtain ⟨phi,hc⟩ := E.exists_pairCoordinates_eq_parityGraph _ BinaryParityGraphCommonShears.Extraspecial.sumBasis hS hL
  obtain ⟨p,hp⟩ := BinaryParityGraphCommonShears.Extraspecial.exists_form_mask phi
  rw [← hp, BinaryParityGraphCommonShears.Extraspecial.matrix_eq] at hc
  have he := F.extraspecial_outer_parity_form_eq_zero E hU B hB hrank p hc hActors
  simpa only [he] using hc

theorem generated_six_of_regular_inner_parity
    (hU : IsPGroup 2 U) (hrank : 4 ≤ normalGenerationNumber F.blockKernel) (hrows : E.HasCommonInnerRows)
    (hS : E.pairSumLayer (F.normalSpace F.blockKernel le_rfl) =
      (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Regular.sumBasis).range)
    (hL : E.pairConstantLayer (F.normalSpace F.blockKernel le_rfl) = BinaryParityGraph.parity.ker)
    (hActors : ∀ k : Fin 7, ∃ t : F.blockPerm.range,
      E.blockPerm t = RegularPairConfiguration.generatorPerm k ∧ E.displacement t = RegularPairConfiguration.generatorDisplacement k)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  have hc := F.regular_inner_parity_graph_zero E hU F.blockKernel le_rfl hrank hS hL hActors
  apply F.generated_six_of_common_row_mem E hrows _ M hM
  intro b hb
  rw [hc]
  exact BinaryParityGraphCommonShears.Regular.zero_shear_mem b hb

theorem generated_six_of_extraspecial_inner_parity
    (hU : IsPGroup 2 U) (hrank : 4 ≤ normalGenerationNumber F.blockKernel) (hrows : E.HasCommonInnerRows)
    (hS : E.pairSumLayer (F.normalSpace F.blockKernel le_rfl) =
      (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Extraspecial.sumBasis).range)
    (hL : E.pairConstantLayer (F.normalSpace F.blockKernel le_rfl) = BinaryParityGraph.parity.ker)
    (hActors : ∀ k : Fin 7, ∃ t : F.blockPerm.range,
      E.blockPerm t = ExtraspecialPairConfiguration.generatorPerm k ∧ E.displacement t = ExtraspecialPairConfiguration.generatorDisplacement k)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  have hc := F.extraspecial_inner_parity_graph_zero E hU F.blockKernel le_rfl hrank hS hL hActors
  apply F.generated_six_of_common_row_mem E hrows _ M hM
  intro b hb
  rw [hc]
  exact BinaryParityGraphCommonShears.Extraspecial.zero_shear_mem b hb

end CyclicBlockCoordinates

def RankTenInnerPairModels : Prop :=
  ∀ {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    [IsPretransitive U X] (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I],
    IsPGroup 2 U → Nat.card X = 32 → Nat.card I = 16 →
    (¬ ∀ u : U, (F.blockPerm u)^2 = 1) → normalGenerationNumber F.blockKernel = 4 → Group.rank F.blockPerm.range = 6 →
    ∃ E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8), E.HasCommonInnerRows ∧
      let W := F.normalSpace F.blockKernel le_rfl
      (E.pairConstantLayer W = ⊤ ∧ (1 : BinaryEightRows) ∈ E.pairSumLayer W) ∨
      (E.pairConstantLayer W = BinaryParityGraph.parity.ker ∧
        E.pairSumLayer W = (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Regular.sumBasis).range ∧
        ∀ k : Fin 7, ∃ t : F.blockPerm.range,
          E.blockPerm t = RegularPairConfiguration.generatorPerm k ∧ E.displacement t = RegularPairConfiguration.generatorDisplacement k) ∨
      (E.pairConstantLayer W = BinaryParityGraph.parity.ker ∧
        E.pairSumLayer W = (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Extraspecial.sumBasis).range ∧
        ∀ k : Fin 7, ∃ t : F.blockPerm.range,
          E.blockPerm t = ExtraspecialPairConfiguration.generatorPerm k ∧ E.displacement t = ExtraspecialPairConfiguration.generatorDisplacement k)

theorem binary_degree_thirty_two_width_six_of_inner_models
    (hmodels : RankTenInnerPairModels) : BinaryDegreeThirtyTwoNormalWidth 10 6 := by
  refine @binary_degree_thirty_two_width_six_of_nonelementary_frames ?_
  intro X I _ _ U _ F _ hU h32 h16 hnonel hK hR M hM
  obtain ⟨E,hrows,hcases⟩ := hmodels F hU h32 h16 hnonel hK hR
  rcases hcases with ⟨hL,hS⟩ | ⟨hL,hS,hA⟩ | ⟨hL,hS,hA⟩
  · exact F.generated_six_of_common_inner_full_constant E hrows hL hS M hM
  · exact F.generated_six_of_regular_inner_parity E hU hK.ge hrows hS hL hA M hM
  · exact F.generated_six_of_extraspecial_inner_parity E hU hK.ge hrows hS hL hA M hM

end Erdos1162
end M408

section M412
open Equiv MulAction

namespace Erdos1162

open ExtraspecialBinaryModule BinaryPermutationGeneration

private def headTwoBasis : Fin 3 → List (BitVec 8) :=
  ![[15,51,195],[3,12,48,85,149],[3,5,9,17,33,65,129]]

private theorem headTwoBasis_matches : ∀ j : Fin 3,
    (codedSpan (headTwoBasis j)).Nodup ∧
      ∀ w : BitVec 8, inMask (headTwoMasks[j.val]'(by simpa only [headTwoMasks,List.length_cons,List.length_nil] using j.isLt)).1 w = true ↔
        w ∈ codedSpan (headTwoBasis j) := by
  decide +kernel

private theorem headTwoBasis_small (j : Fin 3) (h : (codedSpan (headTwoBasis j)).length ≤ 8) : j = 0 := by
  revert j
  decide +kernel

private theorem get_headTwoMask_eq_k14_of_card_le {M : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hm : Nat.card M ≤ 8) (row : BitVec 256 × BitVec 256) (hr : row ∈ headTwoMasks)
    (hrow : ∀ w : BitVec 8, vector w ∈ M ↔ inMask row.1 w = true) : row = k14Masks := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
  change Fin 3 at j
  have hb := headTwoBasis_matches j
  have hc := card_of_codedSpan M (headTwoBasis j) hb.1 (fun w => (hrow w).trans (hb.2 w))
  have hj := headTwoBasis_small j (hc ▸ hm)
  subst j
  exact k14Masks_eq_headTwoMasks_zero.symm

namespace CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
  [IsPretransitive F.blockPerm.range (Fin 8)]

theorem extraspecial_k14_zero_frame_of_width_four
    (hU : IsPGroup 2 U) (hrank : 6 ≤ Group.rank U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) (hwide : ¬ Generated U M 3) :
    ∃ a : Fin 8 → ZMod 2, (F.reorient a).zeroLiftTop = ⊤ ∧
      ∀ w : BitVec 8, vector w ∈ (F.reorient a).normalSpace (F.reorient a).blockKernel le_rfl ↔
        inMask k14Masks.1 w = true := by
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let hDK : D ≤ K := relativeBurnsideDenominator_le K
  let W := F.normalSpace K le_rfl
  have hKrank : normalGenerationNumber K = 2 := (F.nonelementary_top_rank_six_profile hU hrank
    (F.exists_nontrivial_square_of_extraspecial_top (MulEquiv.subgroupCongr htop))).1
  have hKcard : Nat.card K ≤ 8 := by
    by_contra! hlarge
    exact hwide (F.generated_three_of_large_extraspecial_top_kernel hU htop hKrank hlarge M hM)
  have hWcard : Nat.card W ≤ 8 := (F.card_normalSpace_eq K le_rfl).trans_le hKcard
  have hStable : Stable ExtraspecialBlock.finBlock W := by
    rw [← htop]
    exact F.normalSpace_stable K le_rfl
  have hAug : F.normalSpace D hDK = binaryAugmentation ExtraspecialBlock.finBlock W := by
    rw [← htop]
    exact F.normalSpace_relativeDenominator_eq_augmentation K le_rfl
  have hHead : Nat.card W = 4 * Nat.card (binaryAugmentation ExtraspecialBlock.finBlock W) := by
    rw [← hAug,F.card_normalSpace_eq,F.card_normalSpace_eq]
    have h := D.relIndex_mul_card K
    rw [inf_of_le_left hDK,relativeBurnside_relIndex_eq_pow_normalGen hU K,hKrank] at h
    exact h.symm
  obtain ⟨row,hr,hw,ha⟩ := exists_headTwoMasks W hStable hHead
  have her := get_headTwoMask_eq_k14_of_card_le hWcard row hr hw
  subst row
  obtain ⟨a,hz⟩ := F.exists_zeroLiftTop_reorient_of_extraspecial_k14 hU hrank htop hw ha
  have hker : (F.reorient a).blockKernel = F.blockKernel := F.moveBasePoints_blockKernel a
  have hspace : (F.reorient a).normalSpace (F.reorient a).blockKernel le_rfl =
      F.normalSpace F.blockKernel le_rfl := by
    simpa only [hker] using F.normalSpace_reorient a F.blockKernel le_rfl
  refine ⟨a,hz,fun w => ?_⟩
  rw [hspace]
  exact hw w

end CyclicBlockCoordinates

end Erdos1162
end M412

section M416
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open ElementaryEightModule

theorem exists_source_orientation_of_regular_rank_six_order128
    {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)]
    (hU : IsPGroup 2 U) (hrank : 6 ≤ Group.rank U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (horder : Nat.card U = 128) :
    ∃ (e : Fin 8 ≃ BitVec 3) (c : F.blockPerm.range → BitVec 3) (u : Fin 3 → U) (a : Fin 8 → ZMod 2),
      Function.Surjective c ∧ (∀ g x, e (g • x) = c g ^^^ e x) ∧
      (∀ w, maskHas (regularRows 27).mask w ↔
        decode w ∈ (F.normalSpace F.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap) ∧
      (∀ i, c (F.blockPerm.rangeRestrict (u i)) = regularEightDirection i) ∧
      Subgroup.closure (Set.range fun i => F.blockPerm (u i)) = F.blockPerm.range ∧
      ∀ i, F.displacement (u i) + (fun x => a (F.blockPerm (u i) x)) + a ∈ F.normalSpace F.blockKernel le_rfl := by
  have ht (g : F.blockPerm.range) : g^2 = 1 := by
    obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
    exact Subtype.ext (hsq u)
  obtain ⟨e,c,hc,he⟩ := elementaryEight_xor_chart (0 : Fin 8) (by simp) ht
  obtain ⟨hKrank,_,_⟩ := F.regular_top_rank_six_profile hU hrank hsq
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let L := elementaryEightLabelMap e
  let B := (F.normalSpace K le_rfl).map L.toLinearMap
  have hDK : D ≤ K := relativeBurnsideDenominator_le K
  have hAug : (F.normalSpace D hDK).map L.toLinearMap = augmentation B := by
    rw [F.normalSpace_relativeDenominator_eq_augmentation K le_rfl]
    exact elementaryEightLabelMap_augmentation e c hc he _
  have hcard (M : Subgroup U) (hM : M ≤ K) : Nat.card ((F.normalSpace M hM).map L.toLinearMap) = Nat.card M :=
    (Nat.card_congr (L.submoduleMap (F.normalSpace M hM)).toEquiv).symm.trans (F.card_normalSpace_eq M hM)
  have hDindex : D.relIndex K = 8 := by
    rw [relativeBurnside_relIndex_eq_pow_normalGen hU K,hKrank]
    decide
  have hhead : Nat.card B = 8 * Nat.card (augmentation B) := by
    rw [hcard K le_rfl,← hAug,hcard D hDK]
    have h := D.relIndex_mul_card (K := K)
    rw [hDindex,inf_eq_left.mpr hDK] at h
    exact h.symm
  have hStable : Stable B := elementaryEightLabelMap_stable e c hc he
    (F.normalSpace_stable K le_rfl)
  obtain ⟨j,hj,hrow⟩ := head_three_rows B hStable hhead
  have hcardB : Nat.card B = 16 := by
    have h := Subgroup.card_ker_mul_card_range F.blockPerm
    rw [F.card_top_eq_eight_of_elementary hsq,horder] at h
    change Nat.card K * 8 = 128 at h
    rw [hcard K le_rfl]
    omega
  have h27 : ∀ w, maskHas (regularRows 27).mask w ↔ decode w ∈ B := by
    rcases hj with rfl | rfl
    · exact hrow
    · have h := card_mask_matches hrow
      rw [regular_row45_mask_card,hcardB] at h
      omega
  obtain ⟨u,a,hu,hgen,ha⟩ := F.exists_source_orientation_of_regular_rank_six_row27
    hU hrank hsq e c hc he h27
  exact ⟨e,c,u,a,hc,he,h27,hu,hgen,ha⟩

end Erdos1162.CyclicBlockCoordinates
end M416

section M438
open Equiv MulAction

namespace Erdos1162.BinaryNormalF

theorem degreeSixteen_rank_six_abelianization_card (H : Subgroup (Perm (Fin 16)))
    [IsPretransitive H (Fin 16)] (hH : IsPGroup 2 H) (hrank : Group.rank H = 6) :
    Nat.card (Group.Abelianization H) = 64 := by
  have hexp := abelianization_sq_eq_one_of_normalGenerationGap hH (by
    intro N hN hproper
    let : N.Normal := hN
    rw [hrank]
    exact (normalGenerationNumber_le_five_of_card_eq_sixteen hH inferInstance (by simp) N hproper).trans_lt
      (by decide))
  rw [card_abelianization_of_sq_eq_one hH hexp,hrank]
  decide

theorem degreeSixteen_rank_six_quotient_center_card_le_sixteen (H : Subgroup (Perm (Fin 16)))
    [IsPretransitive H (Fin 16)] (hH : IsPGroup 2 H) (hrank : Group.rank H = 6)
    (N : Subgroup H) [N.Normal] (hnonab : ¬ IsMulCommutative (H ⧸ N)) :
    Nat.card (Subgroup.center (H ⧸ N)) ≤ 16 := by
  let : Group.IsNilpotent H := hH.isNilpotent
  have htop : normalGenerationNumber (⊤ : Subgroup H) = 6 :=
    normalGenerationNumber_top_eq_rank.trans hrank
  have hexcess : HasExcess H 16 2 := by
    refine ⟨⟨⊤, inferInstance, by norm_num [htop]⟩, ?_⟩
    intro M hM
    let : M.Normal := hM
    by_cases hproper : M = ⊤
    · norm_num [hproper, htop]
    · have hgen := normalGenerationNumber_le_five_of_card_eq_sixteen
        hH inferInstance (Nat.card_fin 16) M hproper
      norm_num
      exact_mod_cast hgen.trans (by decide : 5 ≤ 6)
  obtain ⟨W, _, _, hW⟩ :=
    quotientLogBound_of_hasExcess_two_of_degree_sixteen hH inferInstance hexcess N hnonab
  exact (Subgroup.card_le_of_le (Subgroup.center_le_centralizer (W : Set (H ⧸ N)))).trans
    ((centralizerLog_le_iff W 4).mp hW)

theorem binary_quotient_center_le_256_of_rank_six_top {G : Type} [Group G] [Finite G]
    (H : Subgroup (Perm (Fin 16))) [IsPretransitive H (Fin 16)]
    (hG : IsPGroup 2 G) (beta : G →* H) (hbeta : Function.Surjective beta)
    [IsMulCommutative beta.ker] (hpow : ∀ k : beta.ker, (k : G)^2 = 1)
    (hAb : Nat.card (Group.Abelianization G) = 512) (hrank : Group.rank H = 6)
    (hbound : ∀ (A : Subgroup G) [A.Normal], A ≤ beta.ker → normalGenerationNumber A ≤ 4)
    (N : Subgroup G) [N.Normal] (hN : N ≤ commutator G)
    (hnonab : ¬ ∀ x y : G ⧸ N, x*y=y*x) : Nat.card (Subgroup.center (G ⧸ N)) ≤ 256 := by
  let M := N.map beta
  let : M.Normal := Subgroup.Normal.map inferInstance beta hbeta
  let Q := G ⧸ N
  let B := H ⧸ M
  let f : Q →* B := binaryRetainedTopMap beta N
  let Z := Subgroup.center Q
  let I := Z.map f
  have hf := binaryRetainedTopMap_surjective beta hbeta N
  have hker := binaryRetainedTopMap_ker beta N
  have hCenter := binary_quotient_center_card_le_map_mul_pow hG beta hpow N f hker 4 hbound
  have hH := hG.of_surjective beta hbeta
  by_cases hB : IsMulCommutative B
  · have hM : M ≤ commutator H := by
      rw [←map_commutator_of_surjective hbeta]
      exact Subgroup.map_mono hN
    have hbCard : Nat.card (Group.Abelianization B) = 64 :=
      (abelianization_card_eq_of_quotient_le_commutator M hM).trans
        (degreeSixteen_rank_six_abelianization_card H hH hrank)
    have hQCard : Nat.card (Group.Abelianization Q) = 512 :=
      (abelianization_card_eq_of_quotient_le_commutator N hN).trans hAb
    have hDb := (commutator_eq_bot_iff B).mpr hB
    have hDerB : Nat.card (commutator B) = 1 := by rw [hDb,Subgroup.card_bot]
    have hBCard : Nat.card B = 64 := by
      have h := (commutator B).card_mul_index
      change Nat.card (commutator B) * Nat.card (Group.Abelianization B) = Nat.card B at h
      rwa [hDerB,hbCard,one_mul,eq_comm] at h
    have hJ : ((Z.comap (QuotientGroup.mk' N)).map beta) ≠ ⊤ := fun h =>
      hnonab (quotient_commutes_of_center_preimage_maps_top beta N h)
    have hI : I ≠ ⊤ := by
      intro h
      change (Subgroup.center (G ⧸ N)).map (binaryRetainedTopMap beta N) = ⊤ at h
      rw [binaryRetainedTopMap_center_image] at h
      apply hJ
      have hNpre : N ≤ Z.comap (QuotientGroup.mk' N) := by
        intro g hg
        change QuotientGroup.mk' N g ∈ Z
        have he : QuotientGroup.mk' N g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
        rw [he]
        exact Z.one_mem
      have he := congrArg (Subgroup.comap (QuotientGroup.mk' M)) h
      rw [Subgroup.comap_map_eq,Subgroup.comap_top,QuotientGroup.ker_mk'] at he
      exact (sup_eq_left.mpr (Subgroup.map_mono hNpre)).symm.trans he
    have hindex := I.one_lt_index_of_ne_top hI
    have hIcard : I.index * Nat.card I = Nat.card B := I.index_mul_card
    rw [hBCard] at hIcard
    by_cases hTwo : I.index = 2
    · let : IsMulCommutative f.ker := hker.symm ▸ (inferInstance : IsMulCommutative (beta.ker.map (QuotientGroup.mk' N)))
      have hZ := center_inf_ker_card_mul_commutator_eq_of_center_map_index_two f hf hTwo
      have hR := binary_derived_card_mul_pow_of_abelianization f hf 3 6 hQCard hbCard
      rw [hDerB,mul_one] at hR
      have h8 := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := commutator Q)) (hZ.trans hR.symm)
      have hSize := f.ker.relIndex_mul_card (K := Z)
      rw [Subgroup.relIndex_ker,inf_comm,h8] at hSize
      change Nat.card I * 8 = Nat.card Z at hSize
      rw [hTwo] at hIcard
      have hI32 : Nat.card I = 32 := by omega
      rw [hI32] at hSize
      change Nat.card Z ≤ 256
      exact hSize.symm.le
    · have hiDvd : I.index ∣ 2^6 := ⟨Nat.card I,hIcard.symm⟩
      obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hiDvd
      have hk2 : 2 ≤ k := by
        by_contra! h
        interval_cases k <;> simp_all
      have hIFour : 4 ≤ I.index := hk ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk2
      have hi16 : Nat.card I ≤ 16 := by
        have h := Nat.mul_le_mul_right (Nat.card I) hIFour
        omega
      exact hCenter.trans (Nat.mul_le_mul_right _ hi16)
  · have hZ := degreeSixteen_rank_six_quotient_center_card_le_sixteen H hH hrank M hB
    have hI : Nat.card I ≤ 16 := (Subgroup.card_le_of_le (Subgroup.map_center_le_center hf)).trans hZ
    exact hCenter.trans (Nat.mul_le_mul_right _ hI)

end Erdos1162.BinaryNormalF
end M438

section M668
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

theorem all_transitive_sublinear_rank_of_mixed_increment {q : ℕ → ℕ}
    (hq : BlockOrderLogSublinear q) (hu : UniformPrimitiveOrderBudget q)
    (hlocal : MixedBlockRankIncrement q) :
    TransitiveFamilySublinearRank (fun _ _ => True) := by
  intro ε hε
  filter_upwards [deep_mixed_block_sublinear_rank hlocal
    (primitive_budget_terminal_sublinear_rank hq) ε hε] with w hw
  intro U ht _
  exact hw U ht (deep_mixed_block_of_uniform_primitive hu w U ht)

theorem sparse_transitive_census_step_of_sublinear_rank {q : ℕ → ℕ}
    (hq : BlockOrderLogSublinear q) (hr : TransitiveFamilySublinearRank (fun _ _ => True)) :
    SparseTransitiveCensusStep q := by
  intro ε hε
  let F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop := fun _ _ => True
  have hSource : TransitiveFamilySublinearRank (SparseBlockBudgetTop q F) := by
    intro a ha
    filter_upwards [hr a ha] with w hw
    exact fun U hU _ => hw U hU trivial
  filter_upwards [sparse_block_budget_top_count_step hq hSource hr (2*ε) (by positivity)] with w hw
  intro T hT ht
  have htop (s : ℕ) (hs : s ≤ w/2) :
      (Nat.card {U : Subgroup (Perm (Fin s)) // IsPretransitive U (Fin s) ∧ F s U}:ℝ) ≤ T := by
    let e : {U : Subgroup (Perm (Fin s)) // IsPretransitive U (Fin s) ∧ F s U} ≃
        transitiveSubgroups s :=
      Equiv.subtypeEquivRight fun _ => (and_iff_left trivial).trans mem_transitiveSubgroups.symm
    rw [Nat.card_congr e]
    exact ht s hs
  let e : {U : Subgroup (Perm (Fin w)) // IsPretransitive U (Fin w) ∧ SparseBlockBudgetTop q F w U} ≃
      {U : transitiveSubgroups w // HasSparseOrderBlock q w U.val} :=
    { toFun := fun U => ⟨⟨U.val,U.property.1⟩,by
        obtain ⟨ht,x,B,hB,hOrder,_⟩ := U.property.2
        exact ⟨ht,x,B,hB,hOrder⟩⟩
      invFun := fun U => ⟨U.val.val,U.val.property,by
        obtain ⟨ht,x,B,hB,hOrder⟩ := U.property
        exact ⟨ht,x,B,hB,hOrder,trivial⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e]
  have h := hw T hT htop
  rw [show 2*ε*(w:ℝ)^2/2 = ε*(w:ℝ)^2 by ring] at h
  exact h

theorem large_transitive_recurrence_of_mixed_rank_and_comparison
    (hlocal : ∀ q : ℕ → ℕ, BlockOrderLogSublinear q → MixedBlockRankIncrement q)
    (hcomparison : ∀ q : ℕ → ℕ, BlockOrderLogSublinear q →
      ∀ P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop,
        TransitiveFamilySublinearRank P → LargeTransitiveComparisonFor (MixedBlockTop q P)) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) ≤
        3*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  obtain ⟨q,hq,hu⟩ := uniform_primitive_order_budget
  have hr := all_transitive_sublinear_rank_of_mixed_increment hq hu (hlocal q hq)
  exact large_transitive_recurrence_of_combined_census
    (fun _ h => sparse_transitive_census_step_of_sublinear_rank h hr) hlocal hcomparison

end Erdos1162
end M668

section M744
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local instance finiteExactAxisHom {A B : Type*} [Monoid A] [Monoid B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

theorem card_inducesLocalAction_exact_axis_le {b w : ℕ}
    (u : Fin w ↪ Fin (b+w)) (U : Subgroup (Perm (Fin w)))
    (N : Subgroup U) [N.Normal] :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      InducesLocalAction H u U ∧ localKernel H u U = N} ≤
        ∑ J : Subgroup (Perm (Fin b)),
          Nat.card {f : J →* U ⧸ N // Function.Surjective f} := by
  classical
  let E := (Equiv.sigmaCongrRight (fun J : Subgroup (Perm (Fin b)) =>
    orbitQuotientMapEquivFibre (L := U) J)).trans (inducedLocalActionEquiv u U)
  let Src := {H : Subgroup (Perm (Fin (b+w))) //
    InducesLocalAction H u U ∧ localKernel H u U = N}
  let Dst := Σ J : Subgroup (Perm (Fin b)), {f : J →* U ⧸ N // Function.Surjective f}
  let code (x : Dst) := E ⟨x.1,⟨N,inferInstance⟩,x.2⟩
  have haxis (y : Σ J : Subgroup (Perm (Fin b)), OrbitQuotientMap J U) :
      localKernel (E y).val u U = y.2.1.val :=
    (inducedLocalActionEquiv_localKernel u U _).trans (orbitQuotientMapEquivFibre_goursatSnd y.2)
  have hsurv (x : Src) : ∃ y : Dst, code y = ⟨x.val,x.property.1⟩ := by
    let h : {H // InducesLocalAction H u U} := ⟨x.val,x.property.1⟩
    rcases hdec : E.symm h with ⟨J,⟨M,hM⟩,f⟩
    have he : E ⟨J,⟨M,hM⟩,f⟩ = h := by
      rw [← hdec]
      exact E.apply_symm_apply _
    have hn : localKernel h.val u U = N := x.property.2
    rw [← he,haxis] at hn
    change M = N at hn
    subst M
    exact ⟨⟨J,f⟩,he⟩
  let enc (x : Src) : Dst := (hsurv x).choose
  have hi : Function.Injective enc := by
    intro x y h
    exact Subtype.ext (congrArg (fun H : {H // InducesLocalAction H u U} => H.val)
      ((hsurv x).choose_spec.symm.trans ((congrArg code h).trans (hsurv y).choose_spec)))
  simpa only [Dst,Nat.card_sigma] using Nat.card_le_card_of_injective enc hi

theorem card_exact_axis_le_comparator {b w v D : ℕ}
    (U : Subgroup (Perm (Fin w))) (N : Subgroup U) [N.Normal]
    (L : Subgroup (Perm (Fin v)))
    (hcomp : ∀ J : Subgroup (Perm (Fin b)),
      Nat.card {f : J →* U ⧸ N // Function.Surjective f} ≤ D * Nat.card (OrbitQuotientMap J L)) :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N} ≤
        (b+w).descFactorial w * (D * Nat.card (Subgroup (Perm (Fin (b+v))))) := by
  classical
  let Src := {H : Subgroup (Perm (Fin (b+w))) //
    ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N}
  let Rows (u : Fin w ↪ Fin (b+w)) := {H : Subgroup (Perm (Fin (b+w))) //
    InducesLocalAction H u U ∧ localKernel H u U = N}
  let mark (x : Src) : Σ u : Fin w ↪ Fin (b+w), Rows u :=
    ⟨x.property.choose,x.val,x.property.choose_spec⟩
  apply (Nat.card_le_card_of_injective mark (fun _ _ h => Subtype.ext
    (congrArg (fun y : Σ u : Fin w ↪ Fin (b+w), Rows u => y.2.val) h))).trans
  rw [Nat.card_sigma]
  have htotal : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J L)) ≤
      Nat.card (Subgroup (Perm (Fin (b+v)))) := by
    let u : Fin v ↪ Fin (b+v) := Fin.castLEEmb (Nat.le_add_left _ _)
    rw [← card_inducesLocalAction u L]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  calc
    _ ≤ ∑ _ : Fin w ↪ Fin (b+w), D * Nat.card (Subgroup (Perm (Fin (b+v)))) := by
      apply Finset.sum_le_sum
      intro u _
      apply (card_inducesLocalAction_exact_axis_le u U N).trans
      apply (Finset.sum_le_sum (fun J _ => hcomp J)).trans
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left D htotal
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
        Fintype.card_fin, Fintype.card_fin]
      rfl

theorem even_family_polynomial_of_pointed_predecessor {w D : ℕ} (hw : 0 < w)
    (P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop)
    (hcount : ∀ b : ℕ, Nat.card {H : Subgroup (Perm (Fin (b+w))) // P (b+w) H} ≤
      (b+w).descFactorial w * (D * Nat.card (Subgroup (Perm (Fin (b+(w-1))))))) :
    EvenFamilyPolynomialForwardBound P := by
  have hrow : ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (P n) ≤
      (64*(D:ℝ)) * ((n+1:ℕ):ℝ)^(w+3) *
        (2:ℝ)^(-(((n-1)%2:ℕ):ℝ)/4*((n-1:ℕ):ℝ)) *
          subgroupFamilyRatio (n-1) (fun _ => True) := by
    filter_upwards [eventually_ge_atTop w] with n hn
    let b := n-w
    let m := n-1
    have hbn : b+w = n := by dsimp [b]; omega
    have hbm : b+(w-1) = m := by dsimp [b,m]; omega
    have hmn : m+1 = n := by dsimp [m]; omega
    have he : (m:ℝ)+2 = ((n+1:ℕ):ℝ) := by
      exact_mod_cast (show m+2 = n+1 by omega)
    have hbench := benchmark_predecessor_div_le_parity m
    rw [hmn,he] at hbench
    have hncount := hcount b
    rw [hbn,hbm] at hncount
    have hc : (Nat.card {H : Subgroup (Perm (Fin n)) // P n H}:ℝ) ≤
        ((n+1:ℕ):ℝ)^w * ((D:ℝ) * Nat.card (Subgroup (Perm (Fin m)))) := by
      exact_mod_cast hncount.trans (Nat.mul_le_mul_right _ ((Nat.descFactorial_le_pow n w).trans
        (Nat.pow_le_pow_left (by omega : n ≤ n+1) w)))
    calc
      _ ≤ (((n+1:ℕ):ℝ)^w * ((D:ℝ) * Nat.card (Subgroup (Perm (Fin m))))) /
          subgroupCountBenchmark n := div_le_div_of_nonneg_right hc (subgroupCountBenchmark_pos _).le
      _ = ((D:ℝ) * ((n+1:ℕ):ℝ)^w) * (subgroupCountBenchmark m / subgroupCountBenchmark n) *
          subgroupFamilyRatio m (fun _ => True) := by
        rw [subgroupFamilyRatio,Nat.card_subtype_true]
        field_simp [(subgroupCountBenchmark_pos m).ne',(subgroupCountBenchmark_pos n).ne']
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbench (by positivity :
          0 ≤ (D:ℝ) * ((n+1:ℕ):ℝ)^w)) (familyRatio_nonneg m (fun _ => True))
        simpa only [m,pow_add,mul_assoc,mul_left_comm,mul_comm] using h
  obtain ⟨K,hK,hpoly⟩ := even_ambient_row_of_predecessor
    (fun n => subgroupFamilyRatio n (fun _ => True)) (fun n => subgroupFamilyRatio n (P n))
    (fun n => familyRatio_nonneg n _) (w+3) (64*(D:ℝ)) (by positivity) hrow
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hK
    (c := 1/16) (by norm_num) hpoly

def HasFourLabelCentralQuotient (Q : Type) [Group Q] : Prop :=
  ∃ (A : Subgroup (Perm (Fin 4))) (p : Q →* A), Function.Surjective p ∧ Nat.card p.ker ≤ 2

theorem central_binary_exact_axis_even_polynomial
    (U : Subgroup (Perm (Fin 8))) (N : Subgroup U) [N.Normal]
    (h : HasFourLabelCentralQuotient (U ⧸ N)) :
    EvenFamilyPolynomialForwardBound (fun _ H =>
      ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N) := by
  obtain ⟨A,p,hp,hK⟩ := h
  let C := Multiplicative (ZMod 2)
  let j : Fin 6 ↪ Fin 7 := Fin.castLEEmb (by decide)
  let f : A × C →* Perm (Fin 7) := (Perm.viaEmbeddingHom j).comp (productTopAction A)
  have hf : Function.Injective f := (Perm.viaEmbeddingHom_injective j).comp
    (productTopAction_injective A)
  let L := f.range
  let e : L ≃* A × C := (MonoidHom.ofInjective hf).symm
  let D := Nat.card {M : Subgroup (U ⧸ N) // M.Normal} * (1+2^Nat.card A)
  apply even_family_polynomial_of_pointed_predecessor (D := D) (by decide : 0 < 8)
  intro b
  apply card_exact_axis_le_comparator (b := b) U N L
  intro J
  have hq := card_surjective_le_card_orbitQuotientMap
    (π := MonoidHom.id (U ⧸ N)) Function.surjective_id J
  have hcentral : p.ker ≤ Subgroup.center (U ⧸ N) := fun z hz =>
    Subgroup.mem_center_iff.mpr fun x => (small_normal_subgroup_central p.ker hK z hz x).symm
  have hc := card_orbitQuotientMap_le_of_ker_le_center hp hcentral hK J
  exact hq.trans (hc.trans (Nat.mul_le_mul_left D
    (orbitQuotientMap_card_le_of_surjective J e.toMonoidHom e.surjective)))

def HasCentralBinaryAxisEight {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n), InducesLocalAction H u U ∧
    ∃ N : {N : Subgroup U // N.Normal}, localKernel H u U = N.val ∧
      (letI := N.property; HasFourLabelCentralQuotient (U ⧸ N.val))

theorem central_binary_axis_eight_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasCentralBinaryAxisEight H) := by
  let T := Σ U : Subgroup (Perm (Fin 8)),
    {N : {N : Subgroup U // N.Normal} // letI := N.property; HasFourLabelCentralQuotient (U ⧸ N.val)}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
    ∃ u, InducesLocalAction H u t.1 ∧ localKernel H u t.1 = t.2.val.val
  have hrow (t : T) : EvenFamilyPolynomialForwardBound (P t) := by
    let := t.2.val.property
    exact central_binary_exact_axis_even_polynomial t.1 t.2.val.val t.2.property
  apply (even_family_polynomial_exists_finite P hrow).mono
  rintro n _ H ⟨U,u,hu,N,hN,hc⟩
  exact ⟨⟨U,⟨N,hc⟩⟩,u,hu,hN⟩

end Erdos1162
end M744

section M787
open Equiv

namespace Erdos1162.TreeSylowEight

def fullShortCosetRows : List (Mask × Mask × Mask) :=
  [(1329228154319216616833724994933489665, 36028797018963969, 1329227995862287125359213696205717505),
   (1329233066390339100406480617145892865, 1073741825, 5070602400912953636982855041025),
   (1329233066397139308114797905559158785, 5070602400912917605986812821505, 151115727460625813602305),
   (1329233066426040190983231123104989185, 1073741825, 5070602400912919892970998595585),
   (1329233066542068735465755009261502465, 1073741825, 1329227995784925317637335749524193281),
   (1329238136992437781851168549229297665, 2199023255553, 1329227995785218104376725116083503105),
   (3987683987355654313130175348250509315, 3, 3987683987355654313130175348250509315),
   (3987683987586861376077641088617152515, 3, 1329227995862287125359213696205717505),
   (3987699199161950357464239144500723715, 3, 3987699199161950357464239144500723715),
   (3987699199166483829341840497969201155, 3298534883331, 1329233066388827943113946832656400385),
   (5316917053745086719084157785325174785, 268435457, 5316917053745086719084157785325174785),
   (5316917053780787809728396314997161985, 268435457, 5316917053780787809728396314997161985),
   (6646146317219326225412928430176993285, 1342177285, 6338253001141185325463744020485),
   (21267648249473872990920982019843293185, 36028797018963969, 21267648249473872990920982019843293185),
   (21267648249481579892993997085998055425, 2199023255553, 21267648249481579892993997085998055425),
   (22596881315871465646218128813266567185, 5070602400912953636982855041025, 755578637270139491319825),
   (79753679747094952374228423616820674755, 3, 79753679747094952374228423616820674755),
   (86399819726020145646426823719072563265, 65, 86399819726020145646426823719072563265),
   (86399819726176692095297503647445811265, 65, 86399819726176692095297503647445811265),
   (86399822895146032309320962660651499585, 65, 85070592364059915979958352606830526465),
   (86399824876007869430158812029743267905, 1090519105, 1329228075015505683540904800457588737),
   (86399830025680658593111346081116979265, 65, 1329228154241240901432482247401799681),
   (87729050574018298125167419346487607425, 129, 87729050574018298125167419346487607425),
   (139568939557416166654899741329436180585, 1329227995784915872903807060280344577, 105),
   (171470411456254459280797557521211457665, 129, 1329227995784925317637335749524193281),
   (171470411456333936708685748869462491265, 129, 171470411456333936708685748869462491265),
   (171470416685312873546037391951172468865, 129, 171470416685312873546037391951172468865),
   (171470416685393271835444630500698751105, 36310271995674753, 1329228154243663475438478049396391937),
   (199384199367737380935571059042051686505, 2658455991569831745807614120560689153, 199384199367737380935571059042051686505),
   (255211776141441797768703006697158868995, 3, 255211776141441797768703006697158868995),
   (259199459178058595216242376754667192515, 3, 86399819726019531738747458918222397505),
   (259199459178059516077761423955942441155, 195, 3987683987354761785811714214706806787),
   (259199459178294335751067443848502313155, 195, 86399819726098111917022481282834104385),
   (259199463931748346072102632368310845635, 195, 87729049623280347953995368224161529985),
   (259199474627550285497788207499009065155, 195, 3987684225039235161504433961523216387),
   (338953138925153547590470800371487867135, 3987683987354747618711421180841033731, 255)]

theorem fullShortCosetRows_card : fullShortCosetRows.length = 36 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem fullShortCosetRows_checked :
    fullShortCosetRows.all (fun row => shortCosetPairCheck row.1 1 row.2.1 row.2.2) = true := by
  decide +kernel

theorem fullShortCosetRows_sound {G : Subgroup Element} {row : Mask × Mask × Mask}
    (hr : row ∈ fullShortCosetRows) (hg : Matches row.1 G) :
    ∃ p : G →* Perm (Fin 7), Function.Injective p := by
  have hb : Matches 1 ((⊥ : Subgroup G).map G.subtype) := by
    rw [Subgroup.map_bot]
    have hm : maskRow 1 = {(1 : Element)} := by decide +kernel
    intro x
    rw [← mem_maskRow, hm, Finset.mem_singleton, Subgroup.mem_bot]
  have h := List.all_eq_true.mp fullShortCosetRows_checked row hr
  obtain ⟨p, hp⟩ := shortCosetPairCheck_sound (⊥ : Subgroup G) hg hb h
  exact ⟨p, p.ker_eq_bot_iff.mp (le_antisymm hp bot_le)⟩

theorem hasShortAxisEight_of_full_short_coset_row {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (G : Subgroup Element) (e : U ≃* G)
    {row : Mask × Mask × Mask} (hr : row ∈ fullShortCosetRows) (hg : Matches row.1 G) :
    HasShortAxisEight H := by
  obtain ⟨p, hp⟩ := fullShortCosetRows_sound hr hg
  refine ⟨U,u,hu,p.comp e.toMonoidHom,?_⟩
  intro x hx
  have hx' : p (e x) = 1 := hx
  have hone : p (e (1 : U)) = 1 := by simp
  have he : e x = e 1 := hp (hx'.trans hone.symm)
  rw [e.injective he]
  exact Subgroup.one_mem _

end Erdos1162.TreeSylowEight
end M787

section M878
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

theorem OddFamilyPolynomialForwardBound.mono
    {P Q : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop}
    (hQ : OddFamilyPolynomialForwardBound Q)
    (h : ∀ n, Odd n → ∀ H, P n H → Q n H) : OddFamilyPolynomialForwardBound P := by
  intro k
  obtain ⟨C,hC,hQ⟩ := hQ k
  refine ⟨C,hC,?_⟩
  filter_upwards [hQ] with n hQ
  intro hn
  exact (familyRatio_mono n (h n hn)).trans (hQ hn)

theorem OddFamilyPolynomialForwardBound.union
    {P Q : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop}
    (hP : OddFamilyPolynomialForwardBound P) (hQ : OddFamilyPolynomialForwardBound Q) :
    OddFamilyPolynomialForwardBound (fun n H => P n H ∨ Q n H) := by
  intro k
  obtain ⟨A,hA,ha⟩ := hP k
  obtain ⟨B,hB,hb⟩ := hQ k
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with n ha hb
  intro hn
  rw [← familyRatio_split n (fun H => P n H ∨ Q n H) (P n)]
  let d : ℝ := ((n+1:ℕ):ℝ)^k
  let S : ℝ := 1 + ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)
  calc
    _ ≤ subgroupFamilyRatio n (P n) + subgroupFamilyRatio n (Q n) := add_le_add (familyRatio_mono n (fun _ h => h.2))
        (familyRatio_mono n (fun _ h => h.1.resolve_left h.2))
    _ ≤ A/d*S+B/d*S := add_le_add (ha hn) (hb hn)
    _ = (A+B)/d*S := by rw [add_div,add_mul]

private theorem singletonOrbitCount_le_one_of_no_two_fixedPoints {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (h : ¬ HasTwoCommonFixedPoints H) :
    actualOrbitCount H 1 ≤ 1 := by
  classical
  let A := {o : orbitRel.Quotient H (Fin n) // Nat.card o.orbit = 1}
  have hpoint (o : A) : ∀ g : H, g.val o.val.out = o.val.out := by
    have hcard : Nat.card (orbit H o.val.out) = 1 := by
      rw [← orbitRel.Quotient.orbit_eq_orbit_out o.val Quotient.out_eq']
      exact o.property
    let : Fintype (orbit H o.val.out) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hcard
    exact mem_fixedPoints.mp (mem_fixedPoints_iff_card_orbit_eq_one.mpr hcard)
  change Nat.card A ≤ 1
  apply Finite.card_le_one_iff_subsingleton.mpr
  refine ⟨fun a b => ?_⟩
  by_contra! hab
  have hne : a.val.out ≠ b.val.out := by
    intro he
    apply hab
    apply Subtype.ext
    exact (Quotient.out_eq' a.val).symm.trans
      ((congrArg (fun x : Fin n => (Quotient.mk'' x : orbitRel.Quotient H (Fin n))) he).trans
        (Quotient.out_eq' b.val))
  exact h ⟨a.val.out,b.val.out,hne,hpoint a,hpoint b⟩

private theorem not_binary_of_actualOrbitCount_three_pos {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (h : 0 < actualOrbitCount H 3) : ¬ IsPGroup 2 H := by
  intro h2
  let A := {o : orbitRel.Quotient H (Fin n) // Nat.card o.orbit = 3}
  have hA : Nonempty A := (Nat.card_pos_iff.mp (show 0 < Nat.card A from h)).1
  obtain ⟨o⟩ := hA
  let x := o.val.out
  obtain ⟨e,he⟩ := h2.card_orbit x
  have hx : Nat.card (orbit H x) = 3 := by
    rw [← orbitRel.Quotient.orbit_eq_orbit_out o.val Quotient.out_eq']
    exact o.property
  rw [hx] at he
  cases e with
  | zero => simp at he
  | succ e => rw [pow_succ] at he; omega

theorem odd_positive_marker_defect_polynomial (hEven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasDirectPositiveMarkerDefect H) := by
  apply (odd_positive_marker_without_fixed_points_polynomial.union
    (odd_two_fixed_points_polynomial.union (odd_nonbinary_fixed_point_polynomial hEven))).mono
  intro n hn H hH
  by_cases hf : HasCommonFixedPoint H
  · apply Or.inr
    by_cases h2 : HasTwoCommonFixedPoints H
    · exact Or.inl h2
    · apply Or.inr
      refine ⟨hf,not_binary_of_actualOrbitCount_three_pos H ?_⟩
      have h1 := singletonOrbitCount_le_one_of_no_two_fixedPoints H h2
      have hn' : n %2 = 1 := by obtain ⟨_,h⟩ := hn; omega
      have hnum := hH.2
      rw [hn'] at hnum
      omega
  · exact Or.inl ⟨hH,hf⟩

end Erdos1162
end M878

section M904
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

theorem natural_symmetric_four_odd_polynomial (hEven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasNaturalSymmetricFourAction H) := by
  classical
  let U : Subgroup (Perm (Fin 4)) := ⊤
  let L : Subgroup (Perm (Fin 3)) := ⊤
  let D : ℝ := Nat.card (Perm (Fin 4) ≃* Perm (Fin 4))
  apply odd_polynomial_of_additive_marked_predecessor (w := 4) (by decide) (by decide)
    U 0 (by decide) (A := 1) (D := D) (a := 1/4)
    (by norm_num) (Nat.cast_nonneg _) (by norm_num) (by norm_num) _ hEven
  filter_upwards [] with b
  intro _
  have hcomp (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        Nat.card (OrbitQuotientMap J L) + D*(2:ℝ)^((1/4:ℝ)*b) := by
    rw [orbit_quotient_maps_congr J (Subgroup.topEquiv (G := Perm (Fin 4))),
      orbit_quotient_maps_congr J (Subgroup.topEquiv (G := Perm (Fin 3)))]
    exact natural_four_quotient_maps_real_le J
  have hmarked : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J L):ℝ)) ≤
      Nat.card {H : Subgroup (Perm (Fin (b+3))) // SafeOddSupportPredecessor H} := by
    rw [← Nat.cast_sum]
    exact_mod_cast card_odd_local_quotient_maps_sum_le_safe_predecessors (b := b) (by decide : Odd 3) L
  apply (Finset.sum_le_sum (fun J _ => hcomp J)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,one_mul,Nat.add_zero,mul_comm ((Nat.card (Subgroup (Perm (Fin b))):ℕ):ℝ)]
  exact add_le_add hmarked le_rfl

end Erdos1162
end M904

section M965
open Equiv MulAction

namespace Erdos1162

def HasOriginalTwoTripleSixAction {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 6)), ∃ hU : IsPretransitive U (Fin 6),
    letI := hU
    (∃ (x : Fin 6) (B : Set (Fin 6)),
      IsMinimalBlock U x B ∧ Nat.card B = 3 ∧ Nat.card (blockSystem U B) = 2) ∧
      ∃ u, InducesLocalAction H u U

theorem fixed_two_triple_six_even_polynomial
    (U : Subgroup (Perm (Fin 6))) [IsPretransitive U (Fin 6)]
    {x : Fin 6} {D : Set (Fin 6)} (hD : IsMinimalBlock U x D)
    (hf : Nat.card D = 3) (ht : Nat.card (blockSystem U D) = 2) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let B := hD.twoTripleWreathChart hf ht
  apply six_even_polynomial_of_signed_ternary_chart U
    B.signed.rangeRestrict B.signed.rangeRestrict_surjective
    B.signedRangePermutation B.signedRangePermutation_injective B.signed_range_card_le_eight
    B.signed_range_pow_four B.rotations (MonoidHom.ker_rangeRestrict B.signed)
    B.rotations_card B.rotations_exp_three
  · intro h9
    exact ⟨B.centralizer_rotations_le h9,B.exists_separating_rotation_character⟩
  · intro L hNormal hL h3
    let : L.Normal := hNormal
    exact ⟨B.card_signed_range_le_four_of_invariant_line L hL h3,
      B.signed_range_square_eq_one_of_invariant_line L hL h3,
      B.exists_inverting_element_of_invariant_line L hL h3⟩

theorem two_triple_six_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasOriginalTwoTripleSixAction H) := by
  let P (U : Subgroup (Perm (Fin 6))) : Prop :=
    ∃ hU : IsPretransitive U (Fin 6),
      letI := hU
      ∃ (x : Fin 6) (B : Set (Fin 6)),
        IsMinimalBlock U x B ∧ Nat.card B = 3 ∧ Nat.card (blockSystem U B) = 2
  let T := {U : Subgroup (Perm (Fin 6)) // P U}
  have hrows := even_family_polynomial_exists_finite
    (fun t : T => fun _ H => ∃ u, InducesLocalAction H u t.val)
    (fun t => by
      obtain ⟨hU,x,D,hD,hf,ht⟩ := t.property
      let : IsPretransitive t.val (Fin 6) := hU
      exact fixed_two_triple_six_even_polynomial t.val hD hf ht)
  apply hrows.mono
  intro n _ H h
  obtain ⟨U,hU,⟨x,D,hD,hf,ht⟩,u,hu⟩ := h
  exact ⟨⟨U,hU,x,D,hD,hf,ht⟩,u,hu⟩

end Erdos1162
end M965

section M969
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

private local instance finiteOddMarkedMonoidHom {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] :
    Finite (G →* Q) := Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

private theorem epimorphism_count_sum_le_safe_predecessors {b v : ℕ} {Q : Type}
    [Group Q] [Finite Q] (hv : Odd v) (f : Q →* Perm (Fin v)) (hf : Function.Injective f) :
    (∑ J : Subgroup (Perm (Fin b)), Nat.card (Onto J Q)) ≤
      Nat.card {H : Subgroup (Perm (Fin (b+v))) // SafeOddSupportPredecessor H} := by
  classical
  let V := f.range
  let e : Q ≃* V := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h),f.rangeRestrict_surjective⟩
  apply (show (∑ J : Subgroup (Perm (Fin b)), Nat.card (Onto J Q)) ≤
      ∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V) by
    apply Finset.sum_le_sum
    intro J _
    rw [Nat.card_congr (epimorphismsEquiv (G := J) e)]
    exact Nat.card_le_card_of_injective epimorphismsEmbedding
      (epimorphismsEmbedding (G := J) (Q := V)).injective).trans
  exact card_odd_local_quotient_maps_sum_le_safe_predecessors hv V

theorem odd_local_action_polynomial_of_marked_comparator
    {w D d : ℕ} (hw : 2 ≤ w) (hew : Even w) (U : Subgroup (Perm (Fin w)))
    (L : Subgroup (Perm (Fin (w-1))))
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*(b+1)^d*Nat.card (OrbitQuotientMap J L))
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  have hv : Odd (w-1) := by
    obtain ⟨x,hx⟩ := hew
    exact ⟨x-1,by omega⟩
  have hpre := subgroupFamilyRatio_le_marked_predecessor (show 0 < w by omega) U L
    (fun _ H => SafeOddSupportPredecessor H)
    (fun _ _ ⟨_,h⟩ => safeOddSupportPredecessor_of_induced_odd_support hv h) hcomp
  exact odd_forward_row_of_even_predecessor _ _ _ (fun n => familyRatio_nonneg n _)
    (w+d+3) (64*(D:ℝ)) (by positivity) (hpre.mono fun _ h _ => h)
    (even_safe_odd_support_predecessor_polynomial heven)

theorem odd_local_action_polynomial_of_faithful_predecessor
    {w : ℕ} (hw : 2 ≤ w) (hew : Even w) (U : Subgroup (Perm (Fin w)))
    (f : U →* Perm (Fin (w-1))) (hf : Function.Injective f)
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let L := f.range
  let e : U ≃* L := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h),f.rangeRestrict_surjective⟩
  apply odd_local_action_polynomial_of_marked_comparator (D := 1) (d := 0) hw hew U L _ heven
  intro b J
  simpa only [pow_zero,mul_one,one_mul] using (orbit_quotient_maps_congr J e).le

theorem odd_local_action_polynomial_of_proper_quotients_and_full_moment
    {w : ℕ} (hw : 2 ≤ w) (hew : Even w) (U : Subgroup (Perm (Fin w))) (v : ℕ) (hv : v ≤ w)
    {D a : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hmargin : 1/8 ≤ (((w-v)/2:ℕ):ℝ)/4-a)
    (haxes : ∀ (N : Subgroup U) [N.Normal], N ≠ ⊥ →
      ∃ f : (U ⧸ N) →* Perm (Fin (w-1)), Function.Injective f)
    (hfull : ∀ᶠ b : ℕ in atTop,
      (∑ J : Subgroup (Perm (Fin b)), (Nat.card {f : J →* U // Function.Surjective f} : ℝ)) ≤
        D*(2:ℝ)^(a*b)*Nat.card (Subgroup (Perm (Fin (b+v)))))
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  classical
  let Ax := {N : Subgroup U // N.Normal}
  let : Fintype Ax := Fintype.ofFinite _
  let z : Ax := ⟨⊥,Subgroup.normal_bot⟩
  let A : ℝ := (Finset.univ.erase z : Finset Ax).card
  have hOdd : Odd (w-1) := by
    obtain ⟨x,hx⟩ := hew
    exact ⟨x-1,by omega⟩
  apply odd_polynomial_of_additive_marked_predecessor hw hew U v hv
    (A := A) (by positivity) hD ha hmargin _ heven
  filter_upwards [hfull] with b hb
  intro _
  let count (N : Ax) (J : Subgroup (Perm (Fin b))) : ℝ :=
    letI := N.property
    Nat.card (Onto J (U ⧸ N.val))
  have haxis (N : Ax) (hN : N ∈ Finset.univ.erase z) :
      (∑ J : Subgroup (Perm (Fin b)), count N J) ≤
        Nat.card {H : Subgroup (Perm (Fin (b+(w-1)))) // SafeOddSupportPredecessor H} := by
    let : N.val.Normal := N.property
    obtain ⟨f,hf⟩ := haxes N.val (fun he => (Finset.mem_erase.mp hN).1 (Subtype.ext he))
    unfold count
    rw [← Nat.cast_sum]
    exact_mod_cast epimorphism_count_sum_le_safe_predecessors (b := b) hOdd f hf
  have hz (J : Subgroup (Perm (Fin b))) :
      count z J = (Nat.card {f : J →* U // Function.Surjective f} : ℝ) := by
    change (Nat.card (Onto J (U ⧸ (⊥ : Subgroup U))) : ℝ) = _
    rw [Nat.card_congr (epimorphismsEquiv (QuotientGroup.quotientBot (G := U)))]
  calc
    _ = ∑ J : Subgroup (Perm (Fin b)), ∑ N : Ax, count N J := by
      apply Finset.sum_congr rfl
      intro J _
      change (Nat.card (Σ N : Ax, letI := N.property; Onto J (U ⧸ N.val)) : ℝ) = _
      rw [Nat.card_sigma,Nat.cast_sum]
    _ = (∑ N : Ax, ∑ J : Subgroup (Perm (Fin b)), count N J) := Finset.sum_comm
    _ = (∑ N ∈ Finset.univ.erase z, ∑ J : Subgroup (Perm (Fin b)), count N J) +
        ∑ J : Subgroup (Perm (Fin b)), count z J := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ z)]
    _ ≤ _ := by
      apply add_le_add
      · apply (Finset.sum_le_sum haxis).trans_eq
        rw [Finset.sum_const,nsmul_eq_mul]
      · simpa only [hz] using hb

theorem odd_local_action_polynomial_of_proper_quotients
    {w : ℕ} (hw : 2 ≤ w) (hew : Even w) (U : Subgroup (Perm (Fin w)))
    {D a : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hmargin : 1/8 ≤ ((w/2:ℕ):ℝ)/4-a)
    (haxes : ∀ (N : Subgroup U) [N.Normal], N ≠ ⊥ →
      ∃ f : (U ⧸ N) →* Perm (Fin (w-1)), Function.Injective f)
    (hfull : ∀ᶠ b : ℕ in atTop, ∀ J : Subgroup (Perm (Fin b)),
      (Nat.card {f : J →* U // Function.Surjective f} : ℝ) ≤ D*(2:ℝ)^(a*b))
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  apply odd_local_action_polynomial_of_proper_quotients_and_full_moment hw hew U 0 (Nat.zero_le _)
    hD ha (by simpa only [Nat.sub_zero] using hmargin) haxes _ heven
  filter_upwards [hfull] with b hb
  apply (Finset.sum_le_sum (fun J _ => hb J)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,mul_comm,Nat.add_zero]

end Erdos1162
end M969

section M1038
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

private theorem exists_injective_perm_seven_of_card_dvd_twelve (Q : Type) [Group Q] [Finite Q]
    (hQ : Nat.card Q ∣ 12) : ∃ φ : Q →* Perm (Fin 7), Function.Injective φ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let S₂ : Sylow 2 Q := default
  let S₃ : Sylow 3 Q := default
  let A := Q ⧸ (S₂ : Subgroup Q)
  let B := Q ⧸ (S₃ : Subgroup Q)

  let act : Q →* Perm A × Perm B := (MulAction.toPermHom Q A).prod (MulAction.toPermHom Q B)
  have hact : Function.Injective act := by
    refine (injective_iff_map_eq_one act).mpr fun q hq => ?_
    have hA : q ∈ (S₂ : Subgroup Q) := (S₂ : Subgroup Q).normalCore_le
      ((S₂ : Subgroup Q).normalCore_eq_ker ▸ (MonoidHom.mem_ker.mpr (congrArg Prod.fst hq)))
    have hB : q ∈ (S₃ : Subgroup Q) := (S₃ : Subgroup Q).normalCore_le
      ((S₃ : Subgroup Q).normalCore_eq_ker ▸ (MonoidHom.mem_ker.mpr (congrArg Prod.snd hq)))
    obtain ⟨a, ha⟩ := S₂.isPGroup'.exists_card_eq
    obtain ⟨b, hb⟩ := S₃.isPGroup'.exists_card_eq
    have hcop : Nat.Coprime (Nat.card (S₂ : Subgroup Q)) (Nat.card (S₃ : Subgroup Q)) := by
      rw [ha, hb]
      exact Nat.Coprime.pow a b (by norm_num)
    exact Subgroup.disjoint_def.mp (Subgroup.disjoint_of_coprime_natCard hcop) hA hB

  have hA3 : Nat.card A ≤ 3 := by
    have hdvd : (S₂ : Subgroup Q).index ∣ 12 := (Subgroup.index_dvd_card _).trans hQ
    have hodd := S₂.not_dvd_index
    change (S₂ : Subgroup Q).index ≤ 3
    generalize (S₂ : Subgroup Q).index = d at hdvd hodd ⊢
    have hd : d ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases d <;> omega
  have hB4 : Nat.card B ≤ 4 := by
    have hdvd : (S₃ : Subgroup Q).index ∣ 12 := (Subgroup.index_dvd_card _).trans hQ
    have hcop := S₃.not_dvd_index
    change (S₃ : Subgroup Q).index ≤ 4
    generalize (S₃ : Subgroup Q).index = d at hdvd hcop ⊢
    have hd : d ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases d <;> omega
  have hsum : Nat.card (A ⊕ B) ≤ 7 := by
    rw [Nat.card_sum]
    omega
  let ι : A ⊕ B ↪ Fin 7 := (Finite.equivFin (A ⊕ B)).toEmbedding.trans (Fin.castLEEmb hsum)
  refine ⟨((Perm.viaEmbeddingHom ι).comp (Perm.sumCongrHom A B)).comp act, ?_⟩
  exact ((Perm.viaEmbeddingHom_injective ι).comp Perm.sumCongrHom_injective).comp hact

private theorem smul_eq_of_orbit_ncard_le_three {K β : Type*} [Group K] [MulAction K β]
    [Finite β] (hK : IsPGroup 5 K) (y : β) (hy : (orbit K y).ncard ≤ 3) (k : K) :
    k • y = y := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨e, he⟩ := hK.card_orbit y
  rw [← Nat.card_coe_set_eq, he] at hy
  have he0 : e = 0 := by
    by_contra hne
    have h5 : 5 ≤ 5 ^ e := Nat.le_self_pow hne 5
    omega
  rw [he0, pow_zero] at he
  have hsub : Subsingleton (orbit K y) := (Nat.card_eq_one_iff_unique.mp he).1
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨k • y, mem_orbit y k⟩ : orbit K y) ⟨y, mem_orbit_self y⟩)

private theorem isPreprimitive_nine_of_five_dvd_card (G : Subgroup (Perm (Fin 9)))
    [IsPretransitive G (Fin 9)] (h5 : 5 ∣ Nat.card G) : IsPreprimitive G (Fin 9) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 h5
  have hK : IsPGroup 5 (Subgroup.zpowers g) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
  let γ : Subgroup.zpowers g := ⟨g, Subgroup.mem_zpowers g⟩
  refine { isTrivialBlock_of_isBlock := fun {T} hT => ?_ }
  rcases T.eq_empty_or_nonempty with hempty | hne
  · left
    rw [hempty]
    exact Set.subsingleton_empty
  have hprod := hT.ncard_block_mul_ncard_orbit_eq hne
  rw [Nat.card_fin] at hprod
  obtain ⟨s, hs⟩ : ∃ s, T.ncard = s := ⟨_, rfl⟩
  rw [hs] at hprod
  have hs9 : s ∣ 9 := Dvd.intro _ hprod
  have hsle : s ≤ 9 := Nat.le_of_dvd (by norm_num) hs9
  have hspos : 0 < s := hs ▸ (Set.ncard_pos (Set.toFinite T)).mpr hne
  interval_cases s
  · left
    obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp hs
    exact Set.subsingleton_singleton
  · omega
  · exfalso
    have horbit : (orbit G T).ncard = 3 := by omega

    have hblock : ∀ C ∈ orbit G T, g • C = C := by
      intro C hC
      have hsub : orbit (Subgroup.zpowers g) C ⊆ orbit G T := by
        rintro _ ⟨k, rfl⟩
        obtain ⟨h, rfl⟩ := hC
        exact ⟨(k : G) * h, mul_smul (k : G) h T⟩
      exact smul_eq_of_orbit_ncard_le_three hK C
        ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans horbit.le) γ

    have hpoint : ∀ x : Fin 9, g • x = x := by
      intro x
      obtain ⟨b, hb⟩ := hne
      obtain ⟨h, rfl⟩ := exists_smul_eq G b x
      have hfixC := hblock (h • T) (mem_orbit T h)
      have hle : Subgroup.zpowers g ≤ stabilizer G (h • T) :=
        Subgroup.zpowers_le.mpr (mem_stabilizer_iff.mpr hfixC)
      have hsub : orbit (Subgroup.zpowers g) (h • b) ⊆ h • T := by
        rintro _ ⟨k, rfl⟩
        have hk : (k : G) • (h • T) = h • T := mem_stabilizer_iff.mp (hle k.property)
        change (k : G) • (h • b) ∈ h • T
        rw [← hk]
        exact Set.smul_mem_smul_set (Set.smul_mem_smul_set hb)
      have hcard : (h • T).ncard = 3 := by
        rw [← Set.image_smul, Set.ncard_image_of_injective _ (MulAction.injective h), hs]
      exact smul_eq_of_orbit_ncard_le_three hK (h • b)
        ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans hcard.le) γ
    have hone : g = 1 := Subtype.ext (Equiv.ext hpoint)
    rw [hone, orderOf_one] at hg
    omega
  all_goals first
    | omega
    | right
      exact (Set.eq_univ_iff_ncard T).mpr (by rw [hs, Nat.card_fin])

private theorem seven_dvd_card_of_five_dvd_card (G : Subgroup (Perm (Fin 9)))
    [IsPretransitive G (Fin 9)] (h5 : 5 ∣ Nat.card G) : 7 ∣ Nat.card G := by
  have hprim := isPreprimitive_nine_of_five_dvd_card G h5
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 h5
  have hσ : orderOf (g : Perm (Fin 9)) = 5 := (Subgroup.orderOf_coe g).trans hg
  obtain ⟨r, hr⟩ := Perm.cycleType_prime_order (hσ.symm ▸ Nat.prime_five)
  have hle := Perm.sum_cycleType_le (g : Perm (Fin 9))
  rw [hr, hσ, Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin] at hle
  obtain rfl : r = 0 := by omega
  rw [hσ] at hr
  have hcycle : (g : Perm (Fin 9)).IsCycle := Perm.card_cycleType_eq_one.mp (by rw [hr]; rfl)
  have hsupp : (g : Perm (Fin 9)).support.card = 5 := by
    rw [← Perm.sum_cycleType, hr]
    rfl
  have hsuppSet : ((g : Perm (Fin 9)).support : Set (Fin 9)).ncard = 5 := by
    rw [Set.ncard_coe_finset, hsupp]
  have hcompl : (((g : Perm (Fin 9)).support : Set (Fin 9))ᶜ).ncard = 3 + 1 := by
    rw [Set.ncard_compl, hsuppSet, Nat.card_fin]
  have : IsPretransitive (fixingSubgroup G ((g : Perm (Fin 9)).support : Set (Fin 9))ᶜ)
      (SubMulAction.ofFixingSubgroup G ((g : Perm (Fin 9)).support : Set (Fin 9))ᶜ) :=
    Perm.isPretransitive_of_isCycle_mem hcycle g.property
  have hlocal : IsPreprimitive (fixingSubgroup G ((g : Perm (Fin 9)).support : Set (Fin 9))ᶜ)
      (SubMulAction.ofFixingSubgroup G ((g : Perm (Fin 9)).support : Set (Fin 9))ᶜ) := by
    apply IsPreprimitive.of_prime_card
    have hcard : Nat.card (SubMulAction.ofFixingSubgroup G
        ((g : Perm (Fin 9)).support : Set (Fin 9))ᶜ) = 5 := by
      rw [← hsuppSet, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
        simp [SubMulAction.mem_ofFixingSubgroup_iff])
    rw [hcard]
    exact Nat.prime_five
  have hmulti := hprim.isMultiplyPreprimitive hcompl (by rw [Nat.card_fin]; norm_num) hlocal
  have htrans : IsMultiplyPretransitive G (Fin 9) 5 :=
    IsMultiplyPreprimitive.isMultiplyPretransitive G (Fin 9) (3 + 2)
  have hidx := IsMultiplyPretransitive.index_of_fixingSubgroup_eq (G := G)
    ((g : Perm (Fin 9)).support : Set (Fin 9)) (by rw [hsuppSet]; exact htrans)
  rw [hsuppSet, Nat.card_fin] at hidx
  have h7 : 7 ∣ (fixingSubgroup G ((g : Perm (Fin 9)).support : Set (Fin 9))).index := by
    rw [hidx]
    decide
  exact h7.trans (Subgroup.index_dvd_card _)

private theorem card_normalizer_dvd_eightyFour {G : Type} [Group G] [Finite G]
    [MulAction G (Fin 9)] [FaithfulSMul G (Fin 9)] (P : Subgroup G) (hP : Nat.card P = 7) :
    Nat.card (Subgroup.normalizer (P : Set G)) ∣ 84 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have : IsCyclic P := isCyclic_of_prime_card hP
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hP])
  have hρ : Function.Injective (MulAction.toPermHom G (Fin 9)) :=
    fun a b hab => MulAction.toPerm_injective hab
  have hσ : orderOf (MulAction.toPermHom G (Fin 9) (x : G)) = 7 := by
    rw [orderOf_injective _ hρ, Subgroup.orderOf_coe, hx]
  obtain ⟨r, hr⟩ := Perm.cycleType_prime_order (hσ.symm ▸ Nat.prime_seven)
  have hle := Perm.sum_cycleType_le (MulAction.toPermHom G (Fin 9) (x : G))
  rw [hr, hσ, Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin] at hle
  obtain rfl : r = 0 := by omega
  rw [hσ] at hr
  have hcent : Nat.card (Subgroup.centralizer {MulAction.toPermHom G (Fin 9) (x : G)}) = 14 := by
    rw [Perm.nat_card_centralizer, hr]
    rfl

  have hsplit := Subgroup.card_ker_mul_card_range (Subgroup.normalizerMonoidHom P)
  have hrange : Nat.card (Subgroup.normalizerMonoidHom P).range ∣ 6 := by
    have h := Subgroup.card_subgroup_dvd_card (Subgroup.normalizerMonoidHom P).range
    rwa [IsCyclic.card_mulAut, hP, Nat.totient_prime Nat.prime_seven] at h
  have hker : Nat.card (Subgroup.normalizerMonoidHom P).ker ∣ 14 := by
    rw [← hcent]
    let into : (Subgroup.normalizerMonoidHom P).ker →*
        Subgroup.centralizer {MulAction.toPermHom G (Fin 9) (x : G)} :=
      ((MulAction.toPermHom G (Fin 9)).comp ((Subgroup.normalizer (P : Set G)).subtype.comp
        (Subgroup.normalizerMonoidHom P).ker.subtype)).codRestrict _ fun k => by
          refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
          have hk := congrArg (fun f : MulAut P => ((f x : P) : G)) (MonoidHom.mem_ker.mp k.property)
          change ((k : Subgroup.normalizer (P : Set G)) : G) * (x : G) *
            ((k : Subgroup.normalizer (P : Set G)) : G)⁻¹ = (x : G) at hk
          have hcomm : ((k : Subgroup.normalizer (P : Set G)) : G) * (x : G) =
              (x : G) * ((k : Subgroup.normalizer (P : Set G)) : G) := by
            calc ((k : Subgroup.normalizer (P : Set G)) : G) * (x : G)
                = ((k : Subgroup.normalizer (P : Set G)) : G) * (x : G) *
                    ((k : Subgroup.normalizer (P : Set G)) : G)⁻¹ *
                      ((k : Subgroup.normalizer (P : Set G)) : G) :=
                  (inv_mul_cancel_right _ _).symm
              _ = (x : G) * ((k : Subgroup.normalizer (P : Set G)) : G) := by rw [hk]
          simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, Commute, SemiconjBy]
          rw [← map_mul, hcomm, map_mul]
    refine Subgroup.card_dvd_of_injective into fun k l hkl => ?_
    have h := congrArg Subtype.val hkl
    exact Subtype.ext (Subtype.ext (hρ h))
  rw [← hsplit, show (84 : ℕ) = 14 * 6 from rfl]
  exact mul_dvd_mul hker hrange

theorem card_quotient_dvd_twelve_of_seven_dvd {G : Type} [Group G] [Finite G]
    [MulAction G (Fin 9)] [FaithfulSMul G (Fin 9)] (S : Subgroup G) [S.Normal]
    (hseven : 7 ∣ Nat.card S) : Nat.card (G ⧸ S) ∣ 12 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hG : Nat.card G ∣ 362880 := by
    have hperm : Nat.card G ∣ Nat.card (Perm (Fin 9)) :=
      Subgroup.card_dvd_of_injective (MulAction.toPermHom G (Fin 9))
        (fun a b hab => MulAction.toPerm_injective hab)
    rwa [Nat.card_eq_fintype_card (α := Perm (Fin 9)), Fintype.card_perm,
      Fintype.card_fin] at hperm
  let P : Sylow 7 S := default
  let P' : Subgroup G := (P : Subgroup S).map S.subtype
  have hP'card : Nat.card P' = 7 := by
    rw [Subgroup.card_map_of_injective S.subtype_injective, P.card_eq_multiplicity]
    have hpos : 0 < (Nat.card S).factorization 7 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_seven Nat.card_pos.ne' hseven
    have hsmall : (Nat.card S).factorization 7 ≤ 1 := by
      by_contra hbig
      have h49 : 7 ^ 2 ∣ 362880 :=
        ((pow_dvd_pow 7 (by omega)).trans (Nat.ordProj_dvd _ 7)).trans
          ((Subgroup.card_subgroup_dvd_card S).trans hG)
      norm_num at h49
    rw [show (Nat.card S).factorization 7 = 1 by omega, pow_one]
  have hfrattini := Sylow.normalizer_sup_eq_top P
  have hN := card_normalizer_dvd_eightyFour P' hP'card
  have hindex : Nat.card (G ⧸ S) = S.relIndex (Subgroup.normalizer (P' : Set G)) := by
    change S.index = _
    rw [← Subgroup.relIndex_top_right, ← hfrattini, Subgroup.relIndex_sup_right]
  have hmul := (S.subgroupOf (Subgroup.normalizer (P' : Set G))).card_mul_index
  have hseven' : 7 ∣ Nat.card (S.subgroupOf (Subgroup.normalizer (P' : Set G))) := by
    have hinner : P'.subgroupOf (Subgroup.normalizer (P' : Set G)) ≤
        S.subgroupOf (Subgroup.normalizer (P' : Set G)) :=
      fun y hy => Subgroup.map_subtype_le (P : Subgroup S) hy
    have hcardP : Nat.card (P'.subgroupOf (Subgroup.normalizer (P' : Set G))) = 7 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv, hP'card]
    exact hcardP ▸ Subgroup.card_dvd_of_le hinner
  obtain ⟨c, hc⟩ := hseven'
  rw [hindex]
  rw [← hmul, hc] at hN
  have hcancel : c * S.relIndex (Subgroup.normalizer (P' : Set G)) ∣ 12 := by
    refine Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 7) ?_
    rw [← mul_assoc]
    exact hN
  exact (dvd_mul_left _ c).trans hcancel

theorem hasStrictSemisimpleCover_nine_of_seven_dvd
    (U : Subgroup (Perm (Fin 9))) (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) (hseven : 7 ∣ Nat.card M) : HasStrictSemisimpleCover U := by
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
  obtain ⟨φ, hφ⟩ := exists_injective_perm_seven_of_card_dvd_twelve (U ⧸ M)
    (card_quotient_dvd_twelve_of_seven_dvd M hseven)
  let back : φ.range ≃* U ⧸ M := (MonoidHom.ofInjective hφ).symm
  exact HasStrictSemisimpleCover.of_quotient_cover U M D (by norm_num) φ.range back.toMonoidHom
    back.surjective

theorem hasTwoLabelComparator_nine_of_seven_dvd
    (U : Subgroup (Perm (Fin 9))) (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) (hseven : 7 ∣ Nat.card M) : HasTwoLabelComparator U :=
  hasTwoLabelComparator_of_odd_strict_cover ⟨4, rfl⟩ U
    (hasStrictSemisimpleCover_nine_of_seven_dvd U M hmin hnc hseven)

theorem hasStrictSemisimpleCover_nine_of_five_dvd
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9)) (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) (hfive : 5 ∣ Nat.card M) : HasStrictSemisimpleCover U := by
  refine hasStrictSemisimpleCover_nine_of_seven_dvd U M hmin hnc ?_
  have hM : IsPretransitive M (Fin 9) := primitive_nonabelian_normal_isPretransitive U hU M hnc
  have hcard : Nat.card (M.map U.subtype) = Nat.card M :=
    Subgroup.card_map_of_injective U.subtype_injective
  have : IsPretransitive (M.map U.subtype) (Fin 9) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨m, hm⟩ := hM.exists_smul_eq x y
    exact ⟨⟨(m : U), Subgroup.mem_map_of_mem _ m.property⟩, hm⟩
  rw [← hcard] at hfive ⊢
  exact seven_dvd_card_of_five_dvd_card _ hfive

private theorem exists_two_three_pow_of_dvd_factorial_nine (n : ℕ) (hn : n ∣ 362880)
    (h5 : ¬5 ∣ n) (h7 : ¬7 ∣ n) : ∃ a b : ℕ, n = 2 ^ a * 3 ^ b := by
  have hcop : Nat.Coprime n 35 := by
    have c5 : Nat.Coprime n 5 :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5)
    have c7 : Nat.Coprime n 7 :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr h7)
    exact Nat.Coprime.mul_right c5 c7
  have hsmooth : n ∣ 2 ^ 7 * 3 ^ 4 :=
    hcop.dvd_of_dvd_mul_right (by norm_num at hn ⊢; exact hn)
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp hsmooth
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hy
  obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hz
  exact ⟨a, b, rfl⟩

theorem hasStrictSemisimpleCover_or_card_two_three_of_primitive_nine
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9))
    (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) :
    HasStrictSemisimpleCover U ∨ ∃ a b : ℕ, Nat.card M = 2 ^ a * 3 ^ b := by
  by_cases h5 : 5 ∣ Nat.card M
  · exact Or.inl (hasStrictSemisimpleCover_nine_of_five_dvd U hU M hmin hnc h5)
  by_cases h7 : 7 ∣ Nat.card M
  · exact Or.inl (hasStrictSemisimpleCover_nine_of_seven_dvd U M hmin hnc h7)
  refine Or.inr (exists_two_three_pow_of_dvd_factorial_nine _ ?_ h5 h7)
  have hU9 : Nat.card U ∣ 362880 := by
    have hUperm : Nat.card U ∣ Nat.card (Perm (Fin 9)) := U.card_subgroup_dvd_card
    rwa [Nat.card_eq_fintype_card (α := Perm (Fin 9)), Fintype.card_perm,
      Fintype.card_fin] at hUperm
  exact (Subgroup.card_subgroup_dvd_card M).trans hU9

end Erdos1162
end M1038

section M292
namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction TreeSylowEight BinaryPermutationGeneration ExtraspecialBinaryModule
open BinaryHighTop BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
  [IsPretransitive F.blockPerm.range (Fin 8)]

theorem large_top_rank_five_normalF_packet
    (hU : IsPGroup 2 U) (hrank : Group.rank U = 5)
    (hexp : ∀ a : Group.Abelianization U, a^2 = 1) (hlarge : 32 < Nat.card F.blockPerm.range)
    (N : Subgroup U) [N.Normal] (hND : N ≤ commutator U)
    (hnonab : ¬ ∀ a b : U ⧸ N, a*b = b*a) :
    ∃ W : Subgroup (U ⧸ N), W.Normal ∧ commutatorLog W + centralizerLog W ≤ 8 ∧ centralizerLog W ≤ 4 := by
  obtain ⟨p,G,m,k,ht,hG,hE,hlarge',hpair,_,hK,hR⟩ :=
    F.large_top_rank_five_model_dispatch hU hrank.ge hexp hlarge
  let P := F.relabelBlocks p
  let : IsPretransitive P.blockPerm.range (Fin 8) := (F.isPretransitive_reindex_iff p).mpr inferInstance
  let K := P.normalSpace P.blockKernel le_rfl
  let R := binaryAugmentation P.blockPerm.range K
  let B := N ⊓ P.blockKernel
  let A := P.normalSpace B inf_le_right
  let J := N.map P.blockPerm
  let CJ := J.comap elementPermutation
  have hKg := P.high_top_normalGen_kernel hU hrank.ge hlarge'
  obtain ⟨_,_,hderived,hDK,hdmask⟩ :=
    P.high_top_derived_profile hU ht hG hpair hrank hexp hKg
  have hAker : A ≤ R := by
    rw [show R = binaryAugmentation P.blockPerm.range K from rfl,
      ← P.normalSpace_relativeDenominator_eq_augmentation P.blockKernel le_rfl]
    apply P.normalSpace_mono _ _
    rw [hDK]
    exact le_inf inf_le_right (inf_le_left.trans hND)
  have hstabA : Stable ExtraspecialBlock.finBlock A := by
    intro g v hv
    exact P.normalSpace_stable B inf_le_right ⟨g.val,hE g.property⟩ v hv
  obtain ⟨a,ha⟩ := exists_moduleMask A hstabA
  obtain ⟨j,hjlist,hj⟩ := fast_census_complete CJ
  have hJderived : J ≤ (commutator P.blockPerm.range).map P.blockPerm.range.subtype := by
    change N.map (P.blockPerm.range.subtype.comp P.blockPerm.rangeRestrict) ≤ _
    rw [← Subgroup.map_map]
    apply Subgroup.map_mono
    rw [← map_commutator_of_surjective P.blockPerm.rangeRestrict_surjective]
    exact Subgroup.map_mono hND
  have hJmask := subgroup_mask_join hj hdmask (Subgroup.comap_mono hJderived)
  have hJtop : J ≤ P.blockPerm.range := Subgroup.map_le_range P.blockPerm N
  have hJrange : J ≤ elementPermutation.range := by
    rw [ht] at hJtop
    exact hJtop.trans (Subgroup.map_le_range elementPermutation G)
  have hJcard : Nat.card J = (maskRow j).card :=
    (card_comap_elementPermutation J hJrange).symm.trans (subgroup_card_eq_row hj)
  have hAcard : Nat.card A = axisCodeCount a := card_of_codedSpan A (moduleBasis a)
    (axis_codedSpan_nodup a).1 (fun v => (ha v).trans (inMask_span _ _))
  have hKcard' : Nat.card K = axisCodeCount k := card_of_codedSpan K (moduleBasis k)
    (axis_codedSpan_nodup k).1 (fun v => (hK v).trans (inMask_span _ _))
  have hKcard : Nat.card P.blockKernel = axisCodeCount k :=
    (P.card_normalSpace_eq _ _).symm.trans hKcard'
  have hNcard : Nat.card N = denominatorSize a j := by
    have hc := P.blockKernel.relIndex_mul_card (K := N)
    rw [Subgroup.relIndex_ker,inf_comm] at hc
    change Nat.card J * Nat.card B = Nat.card N at hc
    rw [← P.card_normalSpace_eq B inf_le_right,hAcard,hJcard,Nat.mul_comm] at hc
    exact hc.symm
  have hprod : Nat.card (commutator (U ⧸ N)) * Nat.card N = 2 * axisCodeCount k := by
    have hc := N.relIndex_mul_card (K := commutator U)
    have hidx : N.relIndex (commutator U) = Nat.card (commutator (U ⧸ N)) := by
      rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N),← Subgroup.relIndex_ker]
      exact congrArg (fun H : Subgroup U => H.relIndex (commutator U))
        (QuotientGroup.ker_mk' N).symm
    rwa [hidx,inf_eq_left.mpr hND,hderived,hKcard] at hc
  have hnoncomm : ¬ IsMulCommutative (U ⧸ N) := fun h => hnonab h.is_comm.comm
  have hnonbot : commutator (U ⧸ N) ≠ ⊥ := fun h => hnoncomm ((commutator_eq_bot_iff _).mp h)
  have hlt : denominatorSize a j < 2 * axisCodeCount k := by
    rw [← hNcard,← hprod]
    have hc := (commutator (U ⧸ N)).one_lt_card_iff_ne_bot.mpr hnonbot
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hc (Nat.card_pos (α := N))
  have htriv := denominator_top_test P N hj hK ha
  rcases quotientEnvelopeCheck m k a j hjlist hpair (mask_join_of_subspace_le ha hR hAker)
      hJmask hlt htriv with ⟨he,rfl,hsmall⟩ | ⟨hd,hz,hcost,hz4⟩
  · rw [he] at hG
    exact P.high_top_properF_packet G ht hG hK N a hsmall ha
  · have hD : Nat.card (commutator (U ⧸ N)) ≤ 2 ^ highDerivedBits k a j := by
      rw [← hNcard,Nat.mul_comm (Nat.card N)] at hd
      exact Nat.le_of_mul_le_mul_right (hprod.trans_le hd) Nat.card_pos
    have hZ : Nat.card (Subgroup.center (U ⧸ N)) ≤ 2 ^ highCenterBits (highDerivedBits k a j) := by
      have hc := P.center_card_le_top_axes rfl N
      have hfixed := fixedAxis_card_le_codes hE hK ha
      have hactors := topAxis_card_le_codes ht hG hj hpair hK ha
      have hm := hc.trans ((Nat.mul_le_mul hfixed hactors).trans hz)
      rw [← hNcard,Nat.mul_comm (Nat.card N)] at hm
      exact Nat.le_of_mul_le_mul_right hm Nat.card_pos
    exact exists_normal_subgroup_log_bound_of_card_bounds hD hZ hcost hz4

theorem large_top_rank_five_normalF_packet_of_abelianization_card
    (hU : IsPGroup 2 U) (hlarge : 32 < Nat.card F.blockPerm.range) (hrank : Group.rank U = 5)
    (hAb : Nat.card (Group.Abelianization U) = 32) (N : Subgroup U) [N.Normal]
    (hND : N ≤ commutator U) (hnonab : ¬ ∀ a b : U ⧸ N, a*b = b*a) :
    ∃ W : Subgroup (U ⧸ N), W.Normal ∧ commutatorLog W + centralizerLog W ≤ 8 ∧ centralizerLog W ≤ 4 := by
  let : Finite (Group.Abelianization U) := Finite.of_surjective Group.Abelianization.of
    (QuotientGroup.mk'_surjective (commutator U))
  let s := powMonoidHom (α := Group.Abelianization U) 2
  have hs : Nat.card s.ker = 2^Group.rank U := card_abelianization_sq_ker hU
  have ht : s.ker = ⊤ := Subgroup.eq_of_le_of_card_ge le_top (by
    rw [Subgroup.card_top,hAb,hs,hrank]
    decide)
  have hexp (a : Group.Abelianization U) : a^2 = 1 := by
    have ha : a ∈ s.ker := by rw [ht]; exact Subgroup.mem_top _
    exact MonoidHom.mem_ker.mp ha
  exact F.large_top_rank_five_normalF_packet hU hrank hexp hlarge N hND hnonab

end Erdos1162.CyclicBlockCoordinates
end M292

section M357
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration ExtraspecialBinaryModule

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]

theorem ten_le_rank_of_extraspecial_phi_zero
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hsq : ¬ ∀ u : U, (F.blockPerm u)^2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hnine : 9 ≤ normalGenerationNumber N)
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (htop : E.blockPerm.range = ExtraspecialBlock.finBlock)
    (hK : ∀ w : BitVec 8, vector w ∈ E.normalSpace E.blockKernel le_rfl ↔ inMask k14Masks.1 w = true)
    (hPhi : (F.normalSpace (N ⊓ F.blockKernel) inf_le_right).map (ExtraspecialK14.physicalLayers E) =
      ExtraspecialK14.state) : 10 ≤ Group.rank U := by
  by_contra! hlow
  obtain ⟨_,_,hIndex,_,hHead,hDen,hComm⟩ := F.normalGeneration_saturation_of_rank_le_nine
    hU inferInstance hsq hcard (by omega) N hproper hnine
  let K := F.blockKernel
  let B := N ⊓ K
  let hBK : B ≤ K := inf_le_right
  let M := F.normalSpace B hBK
  let L := ExtraspecialK14.physicalLayers E
  let A := binaryAugmentation F.blockPerm.range M
  have hLi : Function.Injective L := ExtraspecialK14.physicalLayers_injective E
  have hMcard : Nat.card M = 1024 := by
    rw [Nat.card_congr (Submodule.equivMapOfInjective _ hLi M).toEquiv,hPhi,ExtraspecialK14.card_state]
  have hAcard : Nat.card A ≤ 64 := by
    have h := F.card_normalSpace_eq_pow_normalGen_mul_augmentation hU B hBK
    change Nat.card M = 2^normalGenerationNumber B * Nat.card A at h
    rw [hMcard,show normalGenerationNumber B = 4 from hHead] at h
    omega
  have hWitness := ExtraspecialK14.three_orbit_witnesses_of_state E hzero htop hK M hPhi hAcard
  obtain ⟨hKN,hTwo⟩ := F.kernel_le_and_index_two_of_three_orbit_witnesses N hIndex hComm hWitness
  have hBK' : B = K := inf_of_le_right hKN
  have hRadical : A.map L = ExtraspecialK14.radical :=
    ExtraspecialK14.map_augmentation_eq_radical_of_card_le E hzero htop hK M hPhi.ge hAcard
  let D := relativeBurnsideDenominator K
  let hDK : D ≤ K := relativeBurnsideDenominator_le K
  have hStateK : (F.normalSpace K le_rfl).map L = ExtraspecialK14.state := by
    change (F.normalSpace B hBK).map L = ExtraspecialK14.state at hPhi
    simpa only [hBK'] using hPhi
  have hRadicalK : (F.normalSpace D hDK).map L = ExtraspecialK14.radical := by
    change (binaryAugmentation F.blockPerm.range (F.normalSpace B hBK)).map L = _ at hRadical
    have hSpace : F.normalSpace B hBK = F.normalSpace K le_rfl := by simp only [hBK']
    rw [hSpace] at hRadical
    rw [F.normalSpace_relativeDenominator_eq_augmentation]
    exact hRadical
  let e := E.octetPointLabels
  let F' := F.relabelBlocks e
  have hKer : F'.blockKernel = K := F.top_ker_reindexBlocks e
  have hD' : relativeBurnsideDenominator F'.blockKernel = relativeBurnsideDenominator N ⊓ F'.blockKernel := by
    rw [hKer]
    change relativeBurnsideDenominator B = relativeBurnsideDenominator N ⊓ B at hDen
    simpa only [hBK'] using hDen
  have hproper' : N.map F'.blockPerm.rangeRestrict ≠ ⊤ := by
    intro hfull
    have hk : F'.blockPerm.rangeRestrict.ker ≤ N := by
      rw [MonoidHom.ker_rangeRestrict]
      change F'.blockKernel ≤ N
      exact hKer.symm ▸ hKN
    have h := N.index_map_eq F'.blockPerm.rangeRestrict_surjective hk
    rw [hfull,Subgroup.index_top,hTwo] at h
    omega
  have hgen := ExtraspecialOuterCarry.reindex_top_range_eq_closure_generators F E hzero htop hK
  have hState (k' : F'.blockKernel) : ExtraspecialOuterCarry.pointState (F'.displacement k') := by
    let k : K := ⟨k'.val,hKer ▸ k'.property⟩
    change ExtraspecialOuterCarry.pointState (E.octetPointCoordinates (F.displacement k))
    apply (ExtraspecialOuterCarry.pointState_iff_physicalLayers E _).mpr
    rw [← hStateK]
    exact Submodule.mem_map.mpr ⟨F.displacement k,⟨k,rfl⟩,rfl⟩
  have hRad (k' : F'.blockKernel) : ExtraspecialOuterCarry.pointRadical (F'.displacement k') ↔
      k'.val ∈ relativeBurnsideDenominator F'.blockKernel := by
    let k : K := ⟨k'.val,hKer ▸ k'.property⟩
    change ExtraspecialOuterCarry.pointRadical (E.octetPointCoordinates (F.displacement k)) ↔ _
    have hDK' : relativeBurnsideDenominator F'.blockKernel = D := congrArg relativeBurnsideDenominator hKer
    rw [ExtraspecialOuterCarry.pointRadical_iff_physicalLayers E,← hRadicalK,hDK']
    constructor
    · intro h
      obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp h
      change L v = L (F.displacement k) at he
      rw [hLi he] at hv
      obtain ⟨d,hd⟩ := hv
      have hdk : (⟨d.val,hDK d.property⟩ : K) = k := F.displacementVector_injective (congrArg Multiplicative.ofAdd hd)
      have he' : d.val = k'.val := congrArg (fun v : K => v.val) hdk
      exact he' ▸ d.property
    · intro h
      exact Submodule.mem_map.mpr ⟨F.displacement k,⟨⟨k'.val,h⟩,rfl⟩,rfl⟩
  obtain ⟨u,hu,hs⟩ := F'.exists_outside_square_mem_relativeDenominator_of_extraspecial_outer_carry
    N hTwo hproper' hD' hgen.symm hState hRad
  have h := normalGen_succ_le_rank_of_index_two hU N hTwo hu hs
  omega

end Erdos1162.CyclicBlockCoordinates
end M357

section M363
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration RegularOuterCarry

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]

theorem ten_le_rank_of_regular_outer_shape
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hsq : ¬ ∀ u : U, (F.blockPerm u)^2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hnine : 9 ≤ normalGenerationNumber N)
    (e : I ≃ Fin 16) (g : Fin 6 → Perm (Fin 16)) (hg : ∀ j q, g j q = affineFlipGenerator j q)
    (hGen : Subgroup.closure (Set.range g) = (F.relabelBlocks e).blockPerm.range)
    (hWitness : ∀ v : I → ZMod 2, v ∉ F.normalSpace (N ⊓ F.blockKernel) inf_le_right →
      ∃ t : Fin 3 → F.blockPerm.range, ∀ i j, i ≠ j →
        shift (t i) v + shift (t j) v ∉ binaryAugmentation F.blockPerm.range
          (F.normalSpace (N ⊓ F.blockKernel) inf_le_right))
    (hModel : let L := (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap
      let M := F.normalSpace (N ⊓ F.blockKernel) inf_le_right
      let R := binaryAugmentation F.blockPerm.range M
      ((M.map L = constantPairSumPointSpace ∧ R.map L = parityZeroPointRadical) ∨
      (M.map L = affinePairSumPointSpace ∧ R.map L = constantPairSumPointSpace))) : 10 ≤ Group.rank U := by
  by_contra! hlow
  obtain ⟨_,_,hIndex,_,_,hDen,hComm⟩ := F.normalGeneration_saturation_of_rank_le_nine
    hU inferInstance hsq hcard (by omega) N hproper hnine
  obtain ⟨hContains,hTwo⟩ := F.kernel_le_and_index_two_of_three_orbit_witnesses N hIndex hComm hWitness
  let F' := F.relabelBlocks e
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let hDK : D ≤ K := relativeBurnsideDenominator_le K
  let L := (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap
  have hK : F'.blockKernel = K := F.top_ker_reindexBlocks e
  have hK' : F'.blockKernel ≤ N := hK.symm ▸ hContains
  have hDenK : D = relativeBurnsideDenominator N ⊓ K := by
    rw [inf_of_le_right hContains] at hDen
    exact hDen
  have hDen' : relativeBurnsideDenominator F'.blockKernel = relativeBurnsideDenominator N ⊓ F'.blockKernel := by
    rw [hK]
    exact hDenK
  have hState' : F'.normalSpace F'.blockKernel le_rfl = (F.normalSpace K le_rfl).map L := by
    simpa only [hK] using F.normalSpace_reindexBlocks e K (show K ≤ F.blockKernel from le_rfl)
  have hRadical' : F'.normalSpace (relativeBurnsideDenominator F'.blockKernel) (relativeBurnsideDenominator_le _) =
      (binaryAugmentation F.blockPerm.range (F.normalSpace K le_rfl)).map L := by
    have h := F.normalSpace_reindexBlocks e D hDK
    rw [F.normalSpace_relativeDenominator_eq_augmentation K le_rfl] at h
    simpa only [hK] using h
  have hGenLifts (j : Fin 6) : ∃ u : U, F'.blockPerm u = g j := by
    have h : g j ∈ F'.blockPerm.range := hGen ▸ Subgroup.subset_closure (Set.mem_range_self j)
    exact h
  choose u hu using hGenLifts
  have hTopGen : Subgroup.closure (Set.range fun j => F'.blockPerm.rangeRestrict (u j)) = ⊤ := by
    apply Subgroup.map_injective F'.blockPerm.range.subtype_injective
    rw [MonoidHom.map_closure,Subgroup.map_top,← Set.range_comp,Subgroup.range_subtype]
    change Subgroup.closure (Set.range fun j => F'.blockPerm (u j)) = F'.blockPerm.range
    rw [funext hu,hGen]
  rcases hModel with ⟨hM,hR⟩ | ⟨hM,hR⟩
  · have hS : F'.normalSpace F'.blockKernel le_rfl = constantPairSumPointSpace :=
      hState'.trans (by simpa only [inf_of_le_right hContains] using hM)
    have hD : F'.normalSpace (relativeBurnsideDenominator F'.blockKernel) (relativeBurnsideDenominator_le _) =
        parityZeroPointRadical := hRadical'.trans (by simpa only [inf_of_le_right hContains] using hR)
    have h := F'.normalGen_succ_le_rank_of_regular_outer_carry hU N hK' hTwo hDen' u
      (fun j q => by rw [hu,hg]) hTopGen (Or.inl ⟨hS,hD⟩)
    omega
  · have hS : F'.normalSpace F'.blockKernel le_rfl = affinePairSumPointSpace :=
      hState'.trans (by simpa only [inf_of_le_right hContains] using hM)
    have hD : F'.normalSpace (relativeBurnsideDenominator F'.blockKernel) (relativeBurnsideDenominator_le _) =
        constantPairSumPointSpace := hRadical'.trans (by simpa only [inf_of_le_right hContains] using hR)
    have h := F'.normalGen_succ_le_rank_of_regular_outer_carry hU N hK' hTwo hDen' u
      (fun j q => by rw [hu,hg]) hTopGen (Or.inr ⟨hS,hD⟩)
    omega

end Erdos1162.CyclicBlockCoordinates
end M363
