import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P04
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P13
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P21
import Conjectures.Erdos.P1162.P23
import Conjectures.Erdos.P1162.P25
import Conjectures.Erdos.P1162.P26
import Conjectures.Erdos.P1162.P27
import Conjectures.Erdos.P1162.P32
import Conjectures.Erdos.P1162.P35
import Conjectures.Erdos.P1162.P36
import Conjectures.Erdos.P1162.P40
import Conjectures.Erdos.P1162.P41
import Conjectures.Erdos.P1162.P42
import Conjectures.Erdos.P1162.P43
import Conjectures.Erdos.P1162.P44
import Conjectures.Erdos.P1162.P46
import Conjectures.Erdos.P1162.P47
import Conjectures.Erdos.P1162.P48
import Conjectures.Erdos.P1162.P49
import Conjectures.Erdos.P1162.P50
import Conjectures.Erdos.P1162.P51
import Conjectures.Erdos.P1162.P52
import Conjectures.Erdos.P1162.P53
import Conjectures.Erdos.P1162.P54
import Conjectures.Erdos.P1162.P55
import Conjectures.Erdos.P1162.P56
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M883
open Equiv Filter

namespace Erdos1162

def HasBoundedTwoLabelComparator (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : Fin W, ∃ U : Subgroup (Perm (Fin w.val)), HasTwoLabelComparator U ∧
    ∃ u, InducesLocalAction H u U

theorem odd_bounded_two_label_comparator_polynomial (W : ℕ) :
    OddFamilyPolynomialForwardBound (fun _ => HasBoundedTwoLabelComparator W) := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // HasTwoLabelComparator U}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have hrow (t : T) : OddFamilyPolynomialForwardBound (P t) := by
    obtain ⟨v,hv,C,D,d,h⟩ := t.2.property
    exact odd_short_comparator_polynomial hv _ C h
  have hmenu (s : Finset T) : OddFamilyPolynomialForwardBound
      (fun n H => ∃ t ∈ s, P t n H) := by
    induction s using Finset.induction_on with
    | empty => exact odd_two_fixed_points_polynomial.mono (by simp)
    | @insert t s ht ih =>
      apply ((hrow t).union ih).mono
      rintro n _ H ⟨a,ha,h⟩
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Or.inl h
      · exact Or.inr ⟨a,ha,h⟩
  let : Fintype T := Fintype.ofFinite _
  apply (hmenu Finset.univ).mono
  rintro n _ H ⟨w,U,hU,u,hu⟩
  exact ⟨⟨w,U,hU⟩,Finset.mem_univ _,u,hu⟩

theorem odd_outside_marker_of_comparator_residue (W : ℕ)
    (hEven : EvenRemainderHasPolynomialForwardBounds)
    (hrest : OddFamilyPolynomialForwardBound (fun n H => OutsideDirectOddMarkerFrontier W n H ∧
      ¬ HasBoundedNonabelianPrimitiveAction W H ∧ ¬ HasBoundedTwoLabelComparator W H)) :
    OddFamilyPolynomialForwardBound (OutsideDirectOddMarkerFrontier W) := by
  have hprim : OddFamilyPolynomialForwardBound (fun _ => HasBoundedNonabelianPrimitiveAction W) := by
    intro k
    obtain ⟨C,hC,h⟩ := bounded_nonabelian_primitive_forward_row W k hEven
    exact ⟨C,hC,h.mono fun _ hn _ => hn⟩
  apply (hprim.union ((odd_bounded_two_label_comparator_polynomial W).union hrest)).mono
  intro n _ H h
  by_cases hp : HasBoundedNonabelianPrimitiveAction W H
  · exact Or.inl hp
  by_cases hc : HasBoundedTwoLabelComparator W H
  · exact Or.inr (Or.inl hc)
  exact Or.inr (Or.inr ⟨h,hp,hc⟩)

end Erdos1162
end M883

section M970
open Equiv Filter MulAction
open scoped BigOperators commutatorElement

namespace Erdos1162

local instance finiteThreePairOddMonoidHom {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] :
    Finite (G →* Q) := Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

private theorem symmetric_four_binary_odd_quotient_sum_le :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ b : ℕ,
      (∑ J : Subgroup (Perm (Fin b)),
        (Nat.card (OrbitQuotientMap J ((Perm (Fin 4)) × Multiplicative (ZMod 2))):ℝ)) ≤
        A*Nat.card {H : Subgroup (Perm (Fin (b+5))) // SafeOddSupportPredecessor H} +
          D*(2:ℝ)^((1/4:ℝ)*b)*Nat.card (Subgroup (Perm (Fin (b+2)))) := by
  classical
  let axes : ℝ := Nat.card {N : Subgroup ((Perm (Fin 4)) × Multiplicative (ZMod 2)) // N.Normal}
  let aut : ℝ := Nat.card ((Perm (Fin 4)) ≃* (Perm (Fin 4)))
  refine ⟨axes,axes*aut,by positivity,by positivity,?_⟩
  intro b
  obtain ⟨f,hf⟩ := symmetricThree_binary_faithful_five
  have h₅ : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J ((Perm (Fin 3)) × Multiplicative (ZMod 2))):ℝ)) ≤
      Nat.card {H : Subgroup (Perm (Fin (b+5))) // SafeOddSupportPredecessor H} := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J ((Perm (Fin 3)) × Multiplicative (ZMod 2)))) ≤
        Nat.card {H : Subgroup (Perm (Fin (b+5))) // SafeOddSupportPredecessor H} by
      simp_rw [orbit_quotient_maps_congr _ (MonoidHom.ofInjective hf)]
      exact card_odd_local_quotient_maps_sum_le_safe_predecessors (by decide : Odd 5) f.range)
  have h₂ : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (J →* Multiplicative (ZMod 2)):ℝ)) ≤
      Nat.card (Subgroup (Perm (Fin (b+2)))) := by
    have h := orbitQuotientMap_tail_le b 2 0 0 (⊤ : Subgroup (Perm (Fin 2)))
    simp only [pow_zero,one_mul,zero_le,ite_true] at h
    have hh := Finset.sum_le_sum fun (J : Subgroup (Perm (Fin b))) (_ : J ∈ Finset.univ) =>
      binary_character_card_le_quotient_maps J
    exact_mod_cast hh.trans h
  have haxis (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J ((Perm (Fin 4)) × Multiplicative (ZMod 2))):ℝ) ≤ axes*
        (Nat.card (OrbitQuotientMap J ((Perm (Fin 3)) × Multiplicative (ZMod 2))) +
          aut*(2:ℝ)^((1/4:ℝ)*b)*Nat.card (J →* Multiplicative (ZMod 2))) := by
    let : Fintype {N : Subgroup ((Perm (Fin 4)) × Multiplicative (ZMod 2)) // N.Normal} := Fintype.ofFinite _
    rw [OrbitQuotientMap,Nat.card_sigma,Nat.cast_sum]
    apply (Finset.sum_le_sum fun N _ => by
      let := N.property
      exact symmetric_four_binary_axis_weight J N.val).trans_eq
    simp only [axes,aut,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  apply (Finset.sum_le_sum fun J _ => haxis J).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₅ (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity))
      (by positivity))).trans_eq (by ring)

private theorem symmetric_four_binary_odd_polynomial (U : Subgroup (Perm (Fin 6)))
    (e : U ≃* (Perm (Fin 4)) × Multiplicative (ZMod 2)) (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨A,D,hA,hD,hcount⟩ := symmetric_four_binary_odd_quotient_sum_le
  apply odd_polynomial_of_additive_marked_predecessor
    (by decide : 2 ≤ 6) (by decide : Even 6) U 2 (by decide)
    hA hD (a := 1/4) (by norm_num) (by norm_num) _ heven
  filter_upwards [] with b
  intro _
  simpa only [orbit_quotient_maps_congr _ e,show (6:ℕ)-1=5 by decide] using hcount b

private theorem alternating_four_binary_odd_polynomial {C : Type} [Group C] [Finite C]
    (π : alternatingGroup (Fin 4) →* C) (hπ : Function.Surjective π) (hC : Nat.card C = 3)
    (hminimal : ∀ M : Subgroup (alternatingGroup (Fin 4)), M.Normal → M ≠ ⊥ → π.ker ≤ M)
    (habsorb : π.ker ≤ ⁅(⊤ : Subgroup (alternatingGroup (Fin 4))),π.ker⁆)
    (U : Subgroup (Perm (Fin 6))) (e : U ≃* ThreePairAlternatingProduct)
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let D : ℝ := Nat.card (ThreePairAlternatingProduct ≃* ThreePairAlternatingProduct)
  apply odd_local_action_polynomial_of_proper_quotients (by decide : 2 ≤ 6) (by decide : Even 6) U
    (D := D) (a := 8/15) (Nat.cast_nonneg _) (by norm_num) (by norm_num) _ _ heven
  · intro N hnormal hN
    let M := N.map e.toMonoidHom
    let : M.Normal := hnormal.map e.toMonoidHom e.surjective
    have hM : M ≠ ⊥ := by
      intro h
      apply hN
      apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
      exact h.trans (Subgroup.map_bot e.toMonoidHom).symm
    obtain ⟨f,hf⟩ := alternating_product_proper_quotient_five π hπ hC hminimal habsorb M hM
    let e₀ := QuotientGroup.congr N M e rfl
    exact ⟨f.comp e₀.toMonoidHom,hf.comp e₀.injective⟩
  · filter_upwards [] with b
    intro J
    let : IsCyclic (Multiplicative (ZMod 2)) := inferInstance
    rw [epi_card_congr_target (J := J) e]
    exact epimorphism_card_le_of_power_character 2 threePairAlternatingCore
      threePairAlternatingCore_square threePairAlternatingCore_contains_cube
      threePairAlternatingCore_centralizer_le threePairAlternatingCharacter
      threePairAlternatingCharacter_separates J

theorem three_pair_six_odd_polynomial (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasOriginalThreePairSixAction H) := by
  let T := {U : Subgroup (Perm (Fin 6)) // HasOriginalThreePairSixModel U}
  have hrows := odd_family_polynomial_exists_finite
    (fun (U : T) _ H => ∃ u, InducesLocalAction H u U.val) (fun U => by
      obtain ⟨ht,x,B,hB,hsize⟩ := U.property
      let := ht
      rcases threePairSixClassification_of_card_fibre_eq_two hB hsize with hc | ⟨f,hf⟩ | ⟨e⟩ | ⟨e⟩ | ⟨e⟩
      · let := hc
        obtain ⟨K,hK,hrow⟩ := cyclic_local_action_recurrence (by decide : 6 ≤ 6) U.val
        have h := forward_row_of_strict_quotient_recurrence (by decide : 0 < 6) U.val hK hrow
        exact exponential_average_odd_polynomial hK (by norm_num : 0 < (1/256:ℝ))
          (h.mono fun _ hn _ => hn)
      · let i := Fin.castLEEmb (by decide : 4 ≤ 5)
        exact odd_local_action_polynomial_of_faithful_predecessor
          (by decide : 2 ≤ 6) (by decide : Even 6) U.val ((Perm.viaEmbeddingHom i).comp f)
          ((Perm.viaEmbeddingHom_injective i).comp hf) heven
      · obtain ⟨f,hf⟩ := symmetricThree_binary_faithful_five
        exact odd_local_action_polynomial_of_faithful_predecessor
          (by decide : 2 ≤ 6) (by decide : Even 6) U.val (f.comp e.some.toMonoidHom)
          (hf.comp e.some.injective) heven
      · obtain ⟨π,hπ,hmin,habsorb⟩ := alternating_four_ternary_quotient
        have hc : Nat.card (Multiplicative (ZMod 3)) = 3 :=
          (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 3)
        exact alternating_four_binary_odd_polynomial π hπ hc hmin habsorb U.val e.some heven
      · exact symmetric_four_binary_odd_polynomial U.val e.some heven)
  apply hrows.mono
  rintro n _ H ⟨U,hU,u,hu⟩
  exact ⟨⟨U,hU⟩,u,hu⟩

end Erdos1162
end M970

section M972
open Equiv Filter MulAction
open scoped Pointwise

namespace Erdos1162

private theorem six_odd_polynomial_of_signed_ternary_chart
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
        (Nat.card Q = 4 → ∃ u : U, ∀ a : A, MulAut.conjNormal u a = a⁻¹))
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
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
    exact odd_local_action_polynomial_of_faithful_predecessor
      (by decide : 2 ≤ 6) (by decide : Even 6) U f hf heven
  obtain ⟨hcentral,χ,hχ⟩ := hfull hK9
  have hpower (u : U) : u ^ 4 ∈ A := by
    change β (u^4) = 1
    rw [map_pow,hQpow]
  have hfullEpi : ∀ᶠ b : ℕ in atTop, ∀ J : Subgroup (Perm (Fin b)),
      (Nat.card {f : J →* U // Function.Surjective f} : ℝ) ≤
        Nat.card (U ≃* U)*(2:ℝ)^((8/15:ℝ)*b) := by
    filter_upwards [] with b
    exact fun J => epimorphism_card_le_of_power_character 3 A hKpow hpower hcentral χ hχ J
  refine odd_local_action_polynomial_of_proper_quotients
    (by decide : 2 ≤ 6) (by decide : Even 6) U
    (D := Nat.card (U ≃* U)) (a := 8/15)
    (Nat.cast_nonneg _) (by norm_num) (by norm_num) ?_ hfullEpi heven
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

theorem fixed_two_triple_six_odd_polynomial
    (U : Subgroup (Perm (Fin 6))) [IsPretransitive U (Fin 6)]
    {x : Fin 6} {D : Set (Fin 6)} (hD : IsMinimalBlock U x D)
    (hf : Nat.card D = 3) (ht : Nat.card (blockSystem U D) = 2)
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let B := hD.twoTripleWreathChart hf ht
  refine six_odd_polynomial_of_signed_ternary_chart U
    B.signed.rangeRestrict B.signed.rangeRestrict_surjective
    B.signedRangePermutation B.signedRangePermutation_injective B.signed_range_card_le_eight
    B.signed_range_pow_four B.rotations (MonoidHom.ker_rangeRestrict B.signed)
    B.rotations_card B.rotations_exp_three ?_ ?_ heven
  · intro h9
    exact ⟨B.centralizer_rotations_le h9,B.exists_separating_rotation_character⟩
  · intro L hNormal hL h3
    let : L.Normal := hNormal
    exact ⟨B.card_signed_range_le_four_of_invariant_line L hL h3,
      B.signed_range_square_eq_one_of_invariant_line L hL h3,
      B.exists_inverting_element_of_invariant_line L hL h3⟩

theorem two_triple_six_odd_polynomial
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasOriginalTwoTripleSixAction H) := by
  let P (U : Subgroup (Perm (Fin 6))) : Prop :=
    ∃ hU : IsPretransitive U (Fin 6),
      letI := hU
      ∃ (x : Fin 6) (D : Set (Fin 6)), IsMinimalBlock U x D ∧
        Nat.card D = 3 ∧ Nat.card (blockSystem U D) = 2
  let T := {U : Subgroup (Perm (Fin 6)) // P U}
  have hrows := odd_family_polynomial_exists_finite
    (fun t : T => fun _ H => ∃ u, InducesLocalAction H u t.val)
    (fun t => by
      obtain ⟨hU,x,D,hD,hf,ht⟩ := t.property
      let : IsPretransitive t.val (Fin 6) := hU
      exact fixed_two_triple_six_odd_polynomial t.val hD hf ht heven)
  apply hrows.mono
  intro n _ H h
  obtain ⟨U,hU,⟨x,D,hD,hf,ht⟩,u,hu⟩ := h
  exact ⟨⟨U,hU,x,D,hD,hf,ht⟩,u,hu⟩

end Erdos1162
end M972

section M1000
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

open WreathProduct

private theorem uniform_bound_of_le {A V : Type} [Group A] [AddCommGroup V] {p : ℕ}
    [Fact p.Prime] [Module (ZMod p) V] {ρ : Representation (ZMod p) A V} {a b : ℕ}
    (h : SubrepresentationsGeneratedByAtMost ρ a) (hab : a ≤ b) :
    SubrepresentationsGeneratedByAtMost ρ b := by
  intro M
  obtain ⟨v,hv⟩ := h M
  exact GeneratedByAtMost.of_card_le v (by simpa using hab) hv

private theorem coprime_sylow_uniform_of_index_divisor {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {A V : Type} [Group A] [Finite A] [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (hqp : q ≠ p) (H : Subgroup A)
    (τ : Representation (ZMod p) H V) {e : ℕ} (hd : q^e ∣ H.index) :
    SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype τ)
      (Module.finrank (ZMod p) V * H.index / q^e) :=
  SubrepresentationsGeneratedByAtMost.ind_finrank_mul_index_div_pow hqp.symm H τ hd

private theorem quartet_joint_character_maps_le {w v s : ℕ}
    (U : Subgroup (Perm (Fin w))) (V : Subgroup (Perm (Fin v))) (D r₂ r₃ : ℕ)
    (h₂ : (r₂:ℝ) ≤ (2/5:ℝ)*s) (h₃ : (r₃:ℝ) ≤ (2/5:ℝ)*s)
    (hcomp : ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧
          Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^r₂*M₃^r₃*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        K*(2:ℝ)^((16/75:ℝ)*s*b)*Nat.card (OrbitQuotientMap J V) := by
  let d := Nat.card U
  let C : ℕ := (2^d)^r₂*(3^d)^r₃
  let m := max r₂ r₃
  refine ⟨((D*C:ℕ):ℝ),by positivity,fun b J => ?_⟩
  obtain ⟨M₂,M₃,A₂,A₃,hchar,hM₂,hM₃,hA₂,hA₃,hjoint⟩ :=
    exists_bounded_index_joint_character_budget J d Nat.card_pos
  have hweight : M₂^r₂*M₃^r₃ ≤ C*(A₂*A₃)^m := by
    calc
      _ ≤ (2^d*A₂)^r₂*(3^d*A₃)^r₃ :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hM₂ _) (Nat.pow_le_pow_left hM₃ _)
      _ = C*(A₂^r₂*A₃^r₃) := by simp only [C,mul_pow]; ac_rfl
      _ ≤ _ := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
          (Nat.pow_le_pow_right hA₂ (le_max_left _ _)) (Nat.pow_le_pow_right hA₃ (le_max_right _ _)))
  have hraw : Nat.card (OrbitQuotientMap J U) ≤
      (D*C)*(A₂*A₃)^m*Nat.card (OrbitQuotientMap J V) := by
    apply (hcomp b M₂ M₃ J hchar).trans
    simpa only [mul_assoc] using (Nat.mul_le_mul_right (Nat.card (OrbitQuotientMap J V))
      (Nat.mul_le_mul_left D hweight))
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      ((D*C:ℕ):ℝ)*((A₂*A₃:ℕ):ℝ)^m*Nat.card (OrbitQuotientMap J V) := by exact_mod_cast hraw
  have hm : (m:ℝ) ≤ (2/5:ℝ)*s := by
    simpa only [m,Nat.cast_max,max_le_iff] using And.intro h₂ h₃
  have hpower : ((A₂*A₃:ℕ):ℝ)^m ≤ (2:ℝ)^((16/75:ℝ)*s*b) := by
    calc
      _ ≤ ((2:ℝ)^((8/15:ℝ)*b))^m := by
        exact pow_le_pow_left₀ (by positivity) (natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le hjoint) m
      _ = (2:ℝ)^((8/15:ℝ)*b*m) := by rw [← Real.rpow_mul_natCast (by norm_num)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        nlinarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) b)])
  exact hreal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower (by positivity)) (by positivity))

set_option maxHeartbeats 850000 in

theorem quartet_large_odd_power_local_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)
    (q e : ℕ) (hq : q.Prime) (hq₂ : q ≠ 2) (hq5 : 5 ≤ q^e) (hd : q^e ∣ Nat.card (blockSystem U B)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let s := Nat.card (blockSystem U B)
  let τ := quartetPairingWreath U hB hsize
  let σ := Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  let π := QuotientGroup.mk' ((WreathProduct.map σ).comp τ).ker
  let r₂ := 2*s/q^e
  have hs : 5 ≤ s := hq5.trans (Nat.le_of_dvd Nat.card_pos hd)
  have hprice₂ : (r₂:ℝ) ≤ (2/5:ℝ)*s := by
    have h : r₂*5 ≤ 2*s := (Nat.mul_le_mul_left r₂ hq5).trans (Nat.div_mul_le_self _ _)
    have hc : (r₂:ℝ)*5 ≤ 2*(s:ℝ) := by exact_mod_cast h
    linarith
  have hbinary := quartet_translation_separates_of_induced_bound U hB hsize (n := r₂) (by
    intro V _ _ _ H ρ hindex hdim
    have h := coprime_sylow_uniform_of_index_divisor hq₂ H ρ (hindex.symm ▸ hd)
    simpa only [r₂,hdim,hindex] using h)
  have hternary : ∃ r₃ : ℕ, (r₃:ℝ) ≤ (2/5:ℝ)*s ∧
      OrbitFibre.SeparatesKernelQuotients π (Multiplicative (ZMod 3)) r₃ := by
    by_cases hq₃ : q = 3
    · have he : 2 ≤ e := by
        by_contra! h
        interval_cases e <;> norm_num [hq₃] at hq5
      have h9 : 3^2 ∣ s := (pow_dvd_pow 3 he).trans (by simpa only [hq₃] using hd)
      let r₃ := 3*s/8
      have hcap : (r₃:ℝ) ≤ (2/5:ℝ)*s := by
        have h : r₃*8 ≤ 3*s := Nat.div_mul_le_self _ _
        have hR : (r₃:ℝ)*8 ≤ 3*(s:ℝ) := by exact_mod_cast h
        linarith [Nat.cast_nonneg (α := ℝ) s]
      refine ⟨r₃,hcap,quartet_ternary_separates_of_induced_bound U hB hsize ?_⟩
      intro V _ _ _ H ρ hindex hdim
      have hval : 2 ≤ H.index.factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization H.index_ne_zero_of_finite).mp (hindex.symm ▸ h9)
      obtain ⟨j,hj,hcapj⟩ := induced_primary_sylow_uniform_with_width H ρ hval
        (numerator := 3) (denominator := 8) (fun k hk => by
          exact_mod_cast (show (8:ℝ)*Grid.middleLevelNumber 3 k ≤ 3*(3:ℝ)^k by
            linarith only [Grid.middleLevelNumber_three_le hk]))
      rw [hindex,hdim,one_mul,mul_comm 8] at hcapj
      exact uniform_bound_of_le hj ((Nat.le_div_iff_mul_le (by norm_num)).mpr hcapj)
    · let r₃ := s/q^e
      have hcap : (r₃:ℝ) ≤ (2/5:ℝ)*s := by
        have h : r₃*5 ≤ s := (Nat.mul_le_mul_left r₃ hq5).trans (Nat.div_mul_le_self _ _)
        have hR : (r₃:ℝ)*5 ≤ (s:ℝ) := by exact_mod_cast h
        linarith [Nat.cast_nonneg (α := ℝ) s]
      refine ⟨r₃,hcap,quartet_ternary_separates_of_induced_bound U hB hsize ?_⟩
      intro V _ _ _ H ρ hindex hdim
      have h := coprime_sylow_uniform_of_index_divisor hq₃ H ρ (hindex.symm ▸ hd)
      simpa only [r₃,hdim,hindex,one_mul] using h
  obtain ⟨r₃,hprice₃,hternary⟩ := hternary
  obtain ⟨V,D,hc⟩ := quartet_character_count_of_two_separates U hB hsize
    (quartetSignPermutation U hB hsize (v := 2*s) rfl)
    (quartetSignPermutation_injective U hB hsize rfl) hbinary hternary
  obtain ⟨K,hK,hcmp⟩ := quartet_joint_character_maps_le U V D r₂ r₃ hprice₂ hprice₃ hc
  have hw : 4*s = w := by simpa only [hsize,Nat.card_fin,s] using hB.card_mul_card_blockSystem
  have hg : (w-2*s)/2 = s := by omega
  apply multiplicative_short_orbit_comparison_forward_row (show 2*s < w by omega) U V K
    ((16/75:ℝ)*s) hK (by positivity) _ hcmp
  rw [hg]
  have hsr : (5:ℝ) ≤ s := by exact_mod_cast hs
  linarith

def QuartetLargeOddPowerAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    letI := h
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ Nat.card B = 4 ∧
      ∃ q e : ℕ, q.Prime ∧ q ≠ 2 ∧ 5 ≤ q^e ∧ q^e ∣ Nat.card (blockSystem U B)

def HasQuartetLargeOddPowerOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ) (U : Subgroup (Perm (Fin w))) (u : Fin w ↪ Fin n),
    QuartetLargeOddPowerAction U ∧ InducesLocalAction H u U

theorem bounded_quartet_large_odd_power_forward_bounds (W : ℕ) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasOrbitCutoff W H ∧ HasQuartetLargeOddPowerOrbit H) ∧
      OddFamilyPolynomialForwardBound (fun _ H => HasOrbitCutoff W H ∧ HasQuartetLargeOddPowerOrbit H) := by
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // QuartetLargeOddPowerAction U}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have hrow (t : T) : EvenFamilyPolynomialForwardBound (P t) ∧ OddFamilyPolynomialForwardBound (P t) := by
    obtain ⟨ht,x,B,hB,hsize,q,e,hq,hq₂,hq5,hd⟩ := t.2.property
    let := ht
    obtain ⟨K,hK,h⟩ := quartet_large_odd_power_local_forward_row t.2.val hB hsize q e hq hq₂ hq5 hd
    exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average hK
      (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h),
      exponential_average_odd_polynomial hK (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h)⟩
  have hmark (n : ℕ) (H : Subgroup (Perm (Fin n)))
      (h : HasOrbitCutoff W H ∧ HasQuartetLargeOddPowerOrbit H) : ∃ t, P t n H := by
    obtain ⟨hC,w,U,u,hU,hu⟩ := h
    have hw : w < W := by
      obtain ⟨ht,x,_⟩ := hU
      exact induced_transitive_width_lt_cutoff u x hu ht hC
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  exact ⟨(even_family_polynomial_exists_finite P (fun t => (hrow t).1)).mono (fun n _ => hmark n),
    (odd_family_polynomial_exists_finite P (fun t => (hrow t).2)).mono (fun n _ => hmark n)⟩

end Erdos1162
end M1000

section M1030
namespace Erdos1162

theorem nine_imprimitive_orbit_odd_polynomial :
    OddFamilyPolynomialForwardBound (fun _ H => HasNineImprimitiveOrbit H) := by
  obtain ⟨_,hS,hSrow⟩ := nine_signless_orbit_forward_row
  obtain ⟨_,hM,hMrow⟩ := nine_mixed_orbit_forward_row
  obtain ⟨_,hD,hDrow⟩ := nine_diagonal_orbit_forward_row
  have hc : 0 < (1/256:ℝ) := by norm_num
  have h := ((exponential_average_odd_polynomial hS hc (hSrow.mono fun _ h _ => h)).union
    (exponential_average_odd_polynomial hM hc (hMrow.mono fun _ h _ => h))).union
      (exponential_average_odd_polynomial hD hc (hDrow.mono fun _ h _ => h))
  apply h.mono
  intro n hn H hH
  obtain ⟨U,⟨htrans,hU⟩,u,hu⟩ := hH
  let := htrans
  rcases nine_imprimitive_sign_cases U hU with hS | hM | hD
  · exact Or.inl (Or.inl ⟨U,hS,u,hu⟩)
  · exact Or.inl (Or.inr ⟨U,hM,u,hu⟩)
  · exact Or.inr ⟨U,hD,u,hu⟩

end Erdos1162
end M1030

section M1041
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

theorem primitive_nine_nonabelian_minimal_normal_not_two_prime
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9))
    (M : Subgroup U) [M.Normal]
    (hmin : ∀ N : Subgroup U, N.Normal → N ≤ M → N = ⊥ ∨ N = M)
    (hnc : ¬ IsMulCommutative M) (a b : ℕ) :
    Nat.card M ≠ 2^a*3^b := by
  intro horder
  let : IsPretransitive M (Fin 9) := primitive_nonabelian_normal_isPretransitive U hU M hnc
  let : Group.IsPerfect M := isPerfect_of_minimal M hnc hmin
  let f := toPermHom M (Fin 9)
  have hf : Function.Injective f := toPerm_injective
  let e := MonoidHom.ofInjective hf
  let G := f.range
  let : Group.IsPerfect G := Group.IsPerfect.ofSurjective e.surjective
  let : IsPretransitive G (Fin 9) := by
    constructor
    intro x y
    obtain ⟨g,hg⟩ := exists_smul_eq M x y
    exact ⟨e g,hg⟩
  have he : Nat.card M = Nat.card G := Nat.card_congr e.toEquiv
  have hG : Nat.card G = 2^a*3^b := he.symm.trans horder
  have hfive : ¬ 5 ∣ Nat.card G := by
    rw [hG]
    intro h
    have h5 : Nat.Prime 5 := by decide
    rcases h5.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 5 ∣ 2) (h5.dvd_of_dvd_pow h)
    · exact (by decide : ¬ 5 ∣ 3) (h5.dvd_of_dvd_pow h)
  obtain ⟨h3,h5⟩ := perfect_transitive_nine_cycle_exclusions G hfive
  have hfour := no_support_four_involution_of_transitive_nine G h3 h5
  have hD : Nat.card G ∣ 8*3^b :=
    nine_group_card_dvd_eight_mul_three_pow_of_no_support_four G
      (perfect_nine_le_alternating G) hfour hG
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
  have hc : ¬ IsMulCommutative D.T := isCenterless_iff_not_isMulCommutative.mp inferInstance
  let i : Fin D.n := ⟨0,D.n_pos⟩
  let p := (Pi.evalMonoidHom (fun _ : Fin D.n => D.T) i).comp D.equiv.toMonoidHom
  have hp : Function.Surjective p := by
    intro s
    exact ⟨D.equiv.symm (fun _ => s),by simp [p]⟩
  exact nonabelianSimple_not_card_dvd_eight_mul_three_pow hc b
    ((Subgroup.card_dvd_of_surjective hp).trans (he.symm ▸ hD))

theorem primitive_nine_affine_or_strict_cover
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9)) :
    IsPrimitiveAffineNineAction U ∨ HasStrictSemisimpleCover U := by
  rcases primitive_nine_affine_or_strict_cover_or_two_prime U hU with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨M,hM,hnc,hmin,a,b,horder⟩ := h
    let := hM
    exact (primitive_nine_nonabelian_minimal_normal_not_two_prime U hU M hmin hnc a b horder).elim

def HasPrimitiveNineOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 9)), IsPreprimitive U (Fin 9) ∧ ∃ u, InducesLocalAction H u U

theorem primitive_nine_forward_row
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasPrimitiveNineOrbit ≤
        C*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨A,hA,ha⟩ := primitive_nine_affine_forward_row hcoarse
  obtain ⟨B,hB,hb⟩ := bounded_semisimple_cover_forward_row 10 hcoarse
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with n ha hb
  let P := HasPrimitiveAffineNineOrbit (n := n)
  let Q := HasBoundedSemisimpleCoverAction 10 (n := n)
  have hmark (H : Subgroup (Perm (Fin n))) (h : HasPrimitiveNineOrbit H) : P H ∨ Q H := by
    obtain ⟨U,hU,u,hu⟩ := h
    rcases primitive_nine_affine_or_strict_cover U hU with h | h
    · exact Or.inl ⟨U,h,u,hu⟩
    · exact Or.inr ⟨9,by decide,U,h,u,hu⟩
  have hsplit : subgroupFamilyRatio n (fun H => P H ∨ Q H) ≤
      subgroupFamilyRatio n P + subgroupFamilyRatio n Q := by
    rw [← familyRatio_split n (fun H => P H ∨ Q H) P]
    exact add_le_add (familyRatio_mono n (fun _ h => h.2))
      (familyRatio_mono n (fun _ h => h.1.resolve_left h.2))
  exact ((familyRatio_mono n hmark).trans hsplit).trans ((add_le_add ha hb).trans_eq (by ring))

end Erdos1162
end M1041

section M1045
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

def HasOriginalFivePairTenModel (U : Subgroup (Perm (Fin 10))) : Prop :=
  ∃ h : IsPretransitive U (Fin 10), letI := h
    ∃ (x : Fin 10) (B : Set (Fin 10)), IsMinimalBlock U x B ∧ Nat.card B = 2

def HasOriginalFivePairTenAction {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 10)), HasOriginalFivePairTenModel U ∧ ∃ u, InducesLocalAction H u U

private theorem five_pair_ten_local_row
    (U : Subgroup (Perm (Fin 10))) (T : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hD : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*2^(b/2)*Nat.card (OrbitQuotientMap J T))
    (b k : ℕ) (hk : (b+5)/2+k ≤ (b+10)/2)
    (P : Subgroup (Perm (Fin (b+5))) → Prop)
    (hP : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J T)) ≤
      Nat.card {H : Subgroup (Perm (Fin (b+5))) // P H}) :
    subgroupFamilyRatio (b+10) (fun H => ∃ u, InducesLocalAction H u U) ≤
      (4*(2:ℝ)^(((k:ℝ)+1)/4)*(2:ℝ)^7*D)*((b+11:ℕ):ℝ)^12 *
        (2:ℝ)^((1/2-(k:ℝ)/4)*b)*subgroupFamilyRatio (b+5) P := by
  classical
  let n := b+10
  let m := b+5
  let p : ℝ := ((n+1:ℕ):ℝ)
  let a := (k:ℝ)/4
  let C : ℝ := 4*(2:ℝ)^(((k:ℝ)+1)/4)*(2:ℝ)^7
  let src := {H : Subgroup (Perm (Fin n)) // ∃ u, InducesLocalAction H u U}
  let tgt := {H : Subgroup (Perm (Fin m)) // P H}
  have hm : m+5=n := rfl
  have hcount : Nat.card src ≤ n.descFactorial 10 * (D*2^(b/2)*Nat.card tgt) := by
    apply (card_subgroups_with_local_action_le_sum b 10 U).trans
    apply Nat.mul_le_mul_left
    apply (Finset.sum_le_sum fun J _ => hD b J).trans
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ hP
  have hcountR : (Nat.card src:ℝ) ≤ (n.descFactorial 10:ℝ) * (D*(2:ℝ)^((1/2:ℝ)*b)*Nat.card tgt) := by
    apply (show (Nat.card src:ℝ) ≤ (n.descFactorial 10:ℝ) * (D*(2:ℝ)^(b/2:ℕ)*Nat.card tgt)
      by exact_mod_cast hcount).trans
    gcongr
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [show ((b/2:ℕ):ℝ) ≤ (b:ℝ)/2 from Nat.cast_div_le]
  have hsplit : (n.descFactorial 10:ℝ) = (m.descFactorial 5:ℝ)*(n.descFactorial 5:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := n) (k := 5) (m := 10) (by decide)).symm
    rw [show n-5=m by omega, show (10:ℕ)-5=5 by decide] at h
    exact_mod_cast h
  have hmark : (m.descFactorial 5:ℝ) ≤ p^5 := by
    dsimp only [p]
    exact_mod_cast (Nat.descFactorial_le_pow m 5).trans
      (Nat.pow_le_pow_left (show m ≤ n+1 by dsimp [m,n]; omega) 5)
  have hbgt : (n.descFactorial 5:ℝ)*subgroupCountBenchmark m/subgroupCountBenchmark n ≤
      C*p^7*(2:ℝ)^(-a*m) := by
    have h := benchmark_pointing_le_of_half_difference m 5 k (by simpa only [hm] using hk)
    rw [hm] at h
    convert h using 1
    dsimp only [C,p,a]
    push_cast
    norm_num only [show (5+2:ℕ)=7 by decide]
    rw [mul_pow]
    ring
  have hexp : (2:ℝ)^(-a*m)*(2:ℝ)^((1/2:ℝ)*b) ≤ (2:ℝ)^((1/2-a)*b) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hmb : (b:ℝ) ≤ m := by exact_mod_cast (show b ≤ m by dsimp [m]; omega)
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr hmb)]
  have hB := subgroupCountBenchmark_pos m
  have hN := subgroupCountBenchmark_pos n
  have hratio := familyRatio_nonneg m P
  change (Nat.card src:ℝ)/subgroupCountBenchmark n ≤
    (C*D)*((b+11:ℕ):ℝ)^12*(2:ℝ)^((1/2-a)*b)*subgroupFamilyRatio m P
  have hp : p = ((b+11:ℕ):ℝ) := rfl
  rw [← hp]
  apply (div_le_div_of_nonneg_right hcountR hN.le).trans
  rw [hsplit]
  calc
    _ = ((m.descFactorial 5:ℝ)*D) *
        (((n.descFactorial 5:ℝ)*subgroupCountBenchmark m/subgroupCountBenchmark n)*
          (2:ℝ)^((1/2:ℝ)*b))*subgroupFamilyRatio m P := by
        unfold subgroupFamilyRatio
        change _ = _ * _ * ((Nat.card tgt : ℝ) / subgroupCountBenchmark m)
        field_simp [hB.ne',hN.ne']
    _ ≤ (p^5*D) * ((C*p^7*(2:ℝ)^(-a*m))*(2:ℝ)^((1/2:ℝ)*b))*
        subgroupFamilyRatio m P := by
      gcongr
    _ = (C*D)*p^12*((2:ℝ)^(-a*m)*(2:ℝ)^((1/2:ℝ)*b))*subgroupFamilyRatio m P := by ring
    _ ≤ _ := by gcongr

private theorem five_pair_ten_local_even_polynomial
    (U : Subgroup (Perm (Fin 10))) (T : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hD : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*2^(b/2)*Nat.card (OrbitQuotientMap J T)) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let C : ℝ := 4*(2:ℝ)^(((3:ℝ)+1)/4)*(2:ℝ)^7*D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  intro k
  refine ⟨C*(2:ℝ)^(12+k),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 20,
    eventually_shifted_pow_le_mul_two_rpow 1 (12+k) (show (0:ℝ)<1/8 by norm_num)]
    with n hn1 hpoly
  intro hn
  let b := n-10
  let m := b+5
  let p : ℝ := ((n+1:ℕ):ℝ)
  replace hpoly : p^(12+k)*(2:ℝ)^(-(1/8:ℝ)*n) ≤ ((1+1:ℕ):ℝ)^(12+k)*(2:ℝ)^(-((1/8:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*n/2+-(1/8:ℝ)*n = -((1/8:ℝ)/2)*n by ring] at h
  have hnb : b+10=n := by dsimp [b]; omega
  have hk : (b+5)/2+3 ≤ (b+10)/2 := by
    obtain ⟨j,hj⟩ := hn
    omega
  have hs : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J T)) ≤
      Nat.card {H : Subgroup (Perm (Fin (b+5))) // True} := by
    have h := orbitQuotientMap_tail_le b 5 0 0 T
    change _ ≤ Nat.card (Set.univ : Set (Subgroup (Perm (Fin (b+5)))))
    rw [Nat.card_congr (Equiv.Set.univ _)]
    simpa using h
  have hrow := five_pair_ten_local_row U T D hD b 3 hk (fun _ => True) hs
  simp only [Nat.cast_ofNat,show (1/2:ℝ)-3/4=-(1/4) by norm_num] at hrow
  rw [show b+11=n+1 by omega,hnb] at hrow
  change subgroupFamilyRatio n _ ≤ C*p^12*(2:ℝ)^(-(1/4:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m at hrow
  have hm : m < n := by dsimp [m]; omega
  have hsum : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m ≤ evenForwardSum n := by
    apply (Finset.single_le_sum (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True))) (fun j _ => familyRatio_nonneg j _)
      (Finset.mem_range.mpr (show m < n+1 by omega))).trans
    exact le_add_of_nonneg_left zero_le_one
  have hdec : (2:ℝ)^(-(1/4:ℝ)*b) ≤ (2:ℝ)^(-(1/8:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast (show n ≤ 2*b by omega)]
  have hp : p^12*(2:ℝ)^(-(1/4:ℝ)*b) ≤ (2:ℝ)^(12+k)/p^k := by
    apply (le_div_iff₀ (show 0 < p^k by dsimp [p]; positivity)).mpr
    rw [show p^12*(2:ℝ)^(-(1/4:ℝ)*b)*p^k = p^(12+k)*(2:ℝ)^(-(1/4:ℝ)*b) by rw [pow_add]; ring]
    apply (mul_le_mul_of_nonneg_left hdec (by dsimp [p]; positivity)).trans
    have h₁ : (2:ℝ)^(-((1/8:ℝ)/2)*n) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
    exact hpoly.trans (by
      simpa only [Nat.reduceAdd,Nat.cast_ofNat] using
        mul_le_of_le_one_right (show 0 ≤ ((1+1:ℕ):ℝ)^(12+k) by positivity) h₁)
  refine hrow.trans ?_
  rw [mul_assoc C]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hp hC) hsum
    (familyRatio_nonneg m _) (by positivity)).trans_eq (by ring)

private theorem five_pair_ten_local_odd_polynomial
    (heven : EvenRemainderHasPolynomialForwardBounds)
    (U : Subgroup (Perm (Fin 10))) (T : Subgroup (Perm (Fin 5))) (D : ℕ)
    (hD : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*2^(b/2)*Nat.card (OrbitQuotientMap J T)) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let C : ℝ := 4*(2:ℝ)^(((2:ℝ)+1)/4)*(2:ℝ)^7*D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  intro k
  obtain ⟨K,hK,hrow⟩ := even_safe_odd_support_predecessor_polynomial heven (12+k)
  refine ⟨C*K*(2:ℝ)^(12+k),by positivity,?_⟩
  let m (n : ℕ) := n-10+5
  have hmLim : Tendsto m atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro a
    refine ⟨a+10,fun n hn => ?_⟩
    dsimp [m]
    omega
  filter_upwards [hmLim.eventually hrow,eventually_ge_atTop 20] with n hn hsize
  intro ho
  let b := n-10
  let p : ℝ := ((n+1:ℕ):ℝ)
  let q : ℝ := ((m n+1:ℕ):ℝ)
  have hnb : b+10=n := by dsimp [b]; omega
  have hk : (b+5)/2+2 ≤ (b+10)/2 := by omega
  have hme : Even (m n) := by
    obtain ⟨a,ha⟩ := ho
    refine ⟨a-2,?_⟩
    dsimp [m]
    omega
  have hs := card_odd_local_quotient_maps_sum_le_safe_predecessors (b := b)
    (by decide : Odd 5) T
  have hh := five_pair_ten_local_row U T D hD b 2 hk SafeOddSupportPredecessor hs
  simp only [Nat.cast_ofNat,show (1/2:ℝ)-2/4=0 by norm_num,zero_mul,Real.rpow_zero,mul_one] at hh
  rw [show b+11=n+1 by omega,hnb] at hh
  change subgroupFamilyRatio n _ ≤ C*p^12*subgroupFamilyRatio (m n) SafeOddSupportPredecessor at hh
  have hm : m n+1 ≤ n := by dsimp [m]; omega
  have hsum : evenForwardSum (m n) ≤ 1+∑ j ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) j := by
    unfold evenForwardSum
    apply add_le_add_right
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      (fun j _ _ => familyRatio_nonneg j _)
  have hpq : p ≤ 2*q := by
    dsimp only [p,q]
    exact_mod_cast (show n+1 ≤ 2*(m n+1) by dsimp [m]; omega)
  have hq : 0 < q := by dsimp [q]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hpow : p^12*(K/q^(12+k)) ≤ K*(2:ℝ)^(12+k)/p^k := by
    have ht := pow_le_pow_left₀ hp.le hpq (12+k)
    rw [mul_pow] at ht
    apply (le_div_iff₀ (pow_pos hp _)).mpr
    calc
      _ = K*(p^(12+k)/q^(12+k)) := by rw [pow_add]; ring
      _ ≤ K*(2:ℝ)^(12+k) := by
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos hq _)).mpr ht) hK
  refine hh.trans ?_
  have hz := hn hme
  change subgroupFamilyRatio (m n) SafeOddSupportPredecessor ≤ K/q^(12+k)*evenForwardSum (m n) at hz
  calc
    _ ≤ C*p^12*(K/q^(12+k)*evenForwardSum (m n)) := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = C*(p^12*(K/q^(12+k)))*evenForwardSum (m n) := by ring
    _ ≤ C*(K*(2:ℝ)^(12+k)/p^k)*(1+∑ j ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) j) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hC) hsum
        (zero_le_one.trans (one_le_evenForwardSum _)) (by positivity)
    _ = _ := by ring

theorem five_pair_ten_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasOriginalFivePairTenAction H) := by
  let T := {U : Subgroup (Perm (Fin 10)) // HasOriginalFivePairTenModel U}
  have h := even_family_polynomial_exists_finite
    (fun (U : T) _ H => ∃ u, InducesLocalAction H u U.val) (fun U => by
      obtain ⟨ht,x,B,hB,hsize⟩ := U.property
      let := ht
      obtain ⟨V,D,hD⟩ := five_pair_ten_quotient_maps_le U.val hB hsize
      exact five_pair_ten_local_even_polynomial U.val V D hD)
  apply h.mono
  rintro _ _ H ⟨U,hU,u,hu⟩
  exact ⟨⟨U,hU⟩,u,hu⟩

theorem five_pair_ten_odd_polynomial (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasOriginalFivePairTenAction H) := by
  let T := {U : Subgroup (Perm (Fin 10)) // HasOriginalFivePairTenModel U}
  have h := odd_family_polynomial_exists_finite
    (fun (U : T) _ H => ∃ u, InducesLocalAction H u U.val) (fun U => by
      obtain ⟨ht,x,B,hB,hsize⟩ := U.property
      let := ht
      obtain ⟨V,D,hD⟩ := five_pair_ten_quotient_maps_le U.val hB hsize
      exact five_pair_ten_local_odd_polynomial heven U.val V D hD)
  apply h.mono
  rintro _ _ H ⟨U,hU,u,hu⟩
  exact ⟨⟨U,hU⟩,u,hu⟩

end Erdos1162
end M1045

section M1050
open Equiv MulAction

namespace Erdos1162

def HasPrimitiveTenAction {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 10)), IsPreprimitive U (Fin 10) ∧
    ∃ u, InducesLocalAction H u U

private theorem ten_ne_prime_power (p d : ℕ) (hp : p.Prime) : 10 ≠ p^d := by
  intro h
  have h₂ : 2 ∣ p^d := h ▸ (by decide : 2 ∣ (10:ℕ))
  have h₅ : 5 ∣ p^d := h ▸ (by decide : 5 ∣ (10:ℕ))
  have htwo := (Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h₂)
  have hfive := (Nat.dvd_prime hp).mp (Nat.prime_five.dvd_of_dvd_pow h₅)
  omega

private theorem primitive_ten_exists_nonabelian_minimal_normal
    (U : Subgroup (Perm (Fin 10))) (hU : IsPreprimitive U (Fin 10)) :
    ∃ (M : Subgroup U), M.Normal ∧
      (∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M) ∧ ¬ IsMulCommutative M := by
  let := hU
  let : Nontrivial U := by
    obtain ⟨g,hg⟩ := exists_smul_eq U (0 : Fin 10) 1
    exact ⟨⟨g,1,fun h => (by decide : (0 : Fin 10) ≠ 1)
      (by simpa only [h,one_smul] using hg)⟩⟩
  obtain ⟨M,hM,hne,hmin⟩ := exists_nontrivial_minimal_normal_subgroup U
  let := hM
  refine ⟨M,hM,hmin,fun hnc => ?_⟩
  let := hnc
  obtain ⟨p,d,hp,hd⟩ := primitive_commutative_minimal_normal_degree_prime_power hU
    (0 : Fin 10) M hne hmin
  exact ten_ne_prime_power p d hp ((Nat.card_fin 10).symm.trans hd)

theorem primitive_ten_hasStrictSemisimpleCover
    (U : Subgroup (Perm (Fin 10))) (hU : IsPreprimitive U (Fin 10)) :
    HasStrictSemisimpleCover U :=
  primitive_even_hasStrictSemisimpleCover_of_not_prime_power
    (by decide) (by decide) ten_ne_prime_power U hU

theorem fixed_primitive_ten_even_polynomial
    (U : Subgroup (Perm (Fin 10))) (hU : IsPreprimitive U (Fin 10)) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨M,hM,hmin,hnc⟩ := primitive_ten_exists_nonabelian_minimal_normal U hU
  let := hM
  obtain ⟨K,hK,hrow⟩ :=
    primitive_nonabelian_minimal_normal_even_ambient_row U hU 0 M hmin hnc
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hK
    (by norm_num : (0:ℝ) < 1/16) hrow

theorem fixed_primitive_ten_odd_polynomial
    (heven : EvenRemainderHasPolynomialForwardBounds)
    (U : Subgroup (Perm (Fin 10))) (hU : IsPreprimitive U (Fin 10)) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨M,hM,hmin,hnc⟩ := primitive_ten_exists_nonabelian_minimal_normal U hU
  let := hM
  obtain ⟨D,C,_,_,hcomp⟩ := primitive_nonabelian_minimal_normal_cover
    (by decide : 0 < 10) U hU M hmin hnc
  apply odd_local_action_polynomial_of_marked_comparator
    (D := semisimpleCoverWeight (U ⧸ M) D 0) (d := 2*D.n)
    (by decide : 2 ≤ 10) (by decide : Even 10) U C _ heven
  intro b J
  simpa only [semisimpleCoverWeight,Nat.zero_add,one_pow,mul_one,mul_assoc] using hcomp b J

theorem primitive_ten_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasPrimitiveTenAction H) := by
  let T := {U : Subgroup (Perm (Fin 10)) // IsPreprimitive U (Fin 10)}
  apply (even_family_polynomial_exists_finite
    (fun (U : T) _ H => ∃ u, InducesLocalAction H u U.val)
    (fun U => fixed_primitive_ten_even_polynomial U.val U.property)).mono
  rintro n _ H ⟨U,hU,u,hu⟩
  exact ⟨⟨U,hU⟩,u,hu⟩

theorem primitive_ten_odd_polynomial (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasPrimitiveTenAction H) := by
  let T := {U : Subgroup (Perm (Fin 10)) // IsPreprimitive U (Fin 10)}
  apply (odd_family_polynomial_exists_finite
    (fun (U : T) _ H => ∃ u, InducesLocalAction H u U.val)
    (fun U => fixed_primitive_ten_odd_polynomial heven U.val U.property)).mono
  rintro n _ H ⟨U,hU,u,hu⟩
  exact ⟨⟨U,hU⟩,u,hu⟩

end Erdos1162
end M1050

section M1082
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

theorem wide_triple_block_local_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B)
    (hsize : Nat.card B = 3) (hv : 4 ≤ Nat.card (blockSystem U B))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  let v := Nat.card (blockSystem U B)
  have hw : w = 3*v := by
    symm
    simpa only [hsize,Nat.card_fin,v] using hB.card_mul_card_blockSystem
  have hg : (w-v)/2=v := by omega
  have hlt : v < w := by omega
  by_cases hv₄ : v = 4
  · obtain ⟨V,D,hV⟩ := triple_block_quotient_maps_le_of_line_capacity U hB hsize hv₄
      triple_block_line_capacities_of_four.1 triple_block_line_capacities_of_four.2
    obtain ⟨K,hK,hrow⟩ := triple_block_joint_character_weight U V (by decide : 1 ≤ 2) (51/200) hV
    let Hot (b : ℕ) (J : Subgroup (Perm (Fin b))) := BinaryCharacterHotExterior (Nat.card U) J
    have h₄ : 4 < w := by omega
    apply local_action_forward_row_of_cold_hot h₄ U Hot
      (binary_character_hot_exterior_card_eventually (Nat.card U) hcoarse)
    apply local_action_cold_ratio_eventually h₄.le U V (fun b J => ¬ Hot b J) K
      ((51/200:ℝ)+(8/15:ℝ)) hK (by norm_num)
    · rw [show (w-4)/2=4 by omega]
      norm_num
    · intro b J hCold
      have hc (F : Subgroup (Perm (Fin b))) (hle : F ≤ J) (hi : F.relIndex J ≤ Nat.card U) :
          (Nat.card (F →* Multiplicative (ZMod 2)):ℝ) ≤ (2:ℝ)^((51/200:ℝ)*b) :=
        not_lt.mp fun h => hCold ⟨F,hle,hi,h⟩
      simpa only [Nat.reduceSub,Nat.cast_one,mul_one] using hrow b J hc
  · obtain ⟨t₂,t₃,ht,h₂,h₃,hprice⟩ := triple_block_line_capacities_of_five_le v (by omega)
    obtain ⟨V,D,hV⟩ := triple_block_quotient_maps_le_of_line_capacity U hB hsize rfl h₂ h₃
    obtain ⟨K,hK,hrow⟩ := triple_block_joint_character_weight U V ht (1/2) hV
    apply multiplicative_short_orbit_comparison_forward_row hlt U V K
      ((1/2:ℝ)*((t₂-t₃:ℕ):ℝ)+(8/15:ℝ)*t₃) hK (by positivity)
    · rw [hg]
      linarith only [hprice]
    · intro b J
      exact hrow b J (fun F _ _ => permutation_binary_character_slope F)

def WideTripleBlockLocalAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    letI := h
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ Nat.card B = 3 ∧ 4 ≤ Nat.card (blockSystem U B)

def HasBoundedWideTripleBlockAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : Fin W, ∃ U : Subgroup (Perm (Fin w.val)), WideTripleBlockLocalAction U ∧
    ∃ u, InducesLocalAction H u U

theorem hasBoundedWideTripleBlockAction_of_minimal_block {W n w : ℕ}
    {H : Subgroup (Perm (Fin n))} {U : Subgroup (Perm (Fin w))} [ht : IsPretransitive U (Fin w)]
    {u : Fin w ↪ Fin n} (hu : InducesLocalAction H u U) (hcut : HasOrbitCutoff W H) (hw : 12 ≤ w)
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3) :
    HasBoundedWideTripleBlockAction W H := by
  have hprod := hB.card_mul_card_blockSystem
  rw [hsize,Nat.card_fin] at hprod
  have hblocks : 4 ≤ Nat.card (blockSystem U B) := by omega
  exact ⟨⟨w,induced_transitive_width_lt_cutoff u x hu ht hcut⟩,U,
    ⟨ht,x,B,hB,hsize,hblocks⟩,u,hu⟩

theorem bounded_wide_triple_block_polynomial (W : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    EvenFamilyPolynomialForwardBound (fun _ => HasBoundedWideTripleBlockAction W) ∧
      OddFamilyPolynomialForwardBound (fun _ => HasBoundedWideTripleBlockAction W) := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // WideTripleBlockLocalAction U}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have h (t : T) : EvenFamilyPolynomialForwardBound (P t) ∧ OddFamilyPolynomialForwardBound (P t) := by
    obtain ⟨ht,x,B,hB,hsize,hv⟩ := t.2.property
    let := ht
    obtain ⟨K,hK,hrow⟩ := wide_triple_block_local_forward_row t.2.val hB hsize hv hcoarse
    exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average hK (by norm_num : 0 < (1/256:ℝ))
        (hrow.mono fun _ hr _ => hr),
      exponential_average_odd_polynomial hK (by norm_num : 0 < (1/256:ℝ)) (hrow.mono fun _ hr _ => hr)⟩
  have cover (n : ℕ) (H : Subgroup (Perm (Fin n))) (hH : HasBoundedWideTripleBlockAction W H) :
      ∃ t : T, P t n H := by
    obtain ⟨w,U,hU,u,hu⟩ := hH
    exact ⟨⟨w,U,hU⟩,u,hu⟩
  exact ⟨(even_family_polynomial_exists_finite P fun t => (h t).1).mono (fun n _ => cover n),
    (odd_family_polynomial_exists_finite P fun t => (h t).2).mono (fun n _ => cover n)⟩

end Erdos1162
end M1082

section M314
namespace Erdos1162.BinaryNormalF

open Equiv MulAction

variable (H : Subgroup (Perm (Fin 16))) [IsPretransitive H (Fin 16)]

private theorem hasExcess_one_of_rank_five (hH : IsPGroup 2 H)
    (hrank : Group.rank H = 5) : HasExcess H 16 1 := by
  let : Group.IsNilpotent H := hH.isNilpotent
  have htop : normalGenerationNumber (⊤ : Subgroup H) = 5 := normalGenerationNumber_top_eq_rank.trans hrank
  refine ⟨⟨⊤,inferInstance,by rw [htop]; norm_num⟩,?_⟩
  intro M hM
  let : M.Normal := hM
  by_cases hproper : M = ⊤
  · rw [hproper,htop]
    norm_num
  have hle : normalGenerationNumber M ≤ 4 := by
    by_contra! hhi
    have hs := six_le_rank_of_five_le_normalGenerationNumber_of_card_eq_sixteen
      hH inferInstance (Nat.card_fin 16) M hproper hhi
    omega
  norm_num
  exact_mod_cast hle.trans (by decide : 4 ≤ 5)

theorem degreeSixteen_rank_five_abelianization_and_center (hH : IsPGroup 2 H)
    (hrank : Group.rank H = 5) :
    Nat.card (Group.Abelianization H) = 32 ∧ ∀ (J : Subgroup H) [J.Normal],
      J ≤ commutator H → (¬ ∀ x y : H ⧸ J, x*y=y*x) →
      Nat.card (Subgroup.center (H ⧸ J)) ≤ 16 := by
  have hexcess := hasExcess_one_of_rank_five H hH hrank
  have hOnly := (degreeSixteen_excess_one_rank_and_only_whole H hH hexcess).2
  have hexp := abelianization_sq_eq_one_of_excess_one hH hexcess hOnly
  have hA : Nat.card (Group.Abelianization H) = 32 := by
    rw [card_abelianization_of_sq_eq_one hH hexp,hrank]
    decide
  refine ⟨hA,?_⟩
  intro J hJn hJ hnonab
  let : J.Normal := hJn
  let q := QuotientGroup.mk' J
  have hq := QuotientGroup.mk'_surjective J
  have hc := map_commutator_of_surjective hq
  let e : Group.Abelianization (H ⧸ J) ≃* Group.Abelianization H :=
    (QuotientGroup.quotientMulEquivOfEq hc.symm).trans
      (QuotientGroup.quotientQuotientEquivQuotient J (commutator H) hJ)
  have hExpQ (a : Group.Abelianization (H ⧸ J)) : a^2 = 1 :=
    e.injective (by rw [map_pow,hexp,map_one])
  have heq := Nat.card_congr e.toEquiv
  rw [card_abelianization_of_sq_eq_one (hH.to_quotient J) hExpQ,
    card_abelianization_of_sq_eq_one hH hexp] at heq
  have hRankQ := (Nat.pow_right_injective (by decide : 1 < 2)) heq
  obtain ⟨V,_,_,_,_,hZ⟩ := normalFTarget_degree_sixteen H hH
    (fun x y => MulAction.exists_smul_eq H x y) 1 (Or.inl rfl) hexcess J hnonab (fun _ => hRankQ)
  have hLog : Real.logb 2 (Nat.card (Subgroup.centralizer (V : Set (H ⧸ J))) : ℝ) ≤ 4 := by
    simpa only [centralizerLog, Nat.cast_ofNat, show (16 : ℝ)/4 = 4 by norm_num] using hZ
  have hpos : (0 : ℝ) < Nat.card (Subgroup.centralizer (V : Set (H ⧸ J))) := by
    exact_mod_cast (Nat.card_pos (α := Subgroup.centralizer (V : Set (H ⧸ J))))
  have hb := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpos).mp hLog
  norm_num at hb
  exact (Subgroup.card_le_of_le (Subgroup.center_le_centralizer _)).trans (by exact_mod_cast hb)

theorem faithful_transitive_center_eval_injective {G X : Type*} [Group G] [MulAction G X]
    [FaithfulSMul G X] [IsPretransitive G X] (x : X) :
    Function.Injective (fun z : Subgroup.center G => (z : G) • x) := by
  intro z w h
  change (z : G) • x = (w : G) • x at h
  let c : Subgroup.center G := w⁻¹ * z
  have hx : (c : G) • x = x := by
    change ((w : G)⁻¹ * (z : G)) • x = x
    rw [mul_smul,h,inv_smul_smul]
  have hone : (c : G) = 1 := by
    apply eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨g,rfl⟩ := exists_smul_eq G x y
    rw [← mul_smul,← Subgroup.mem_center_iff.mp c.property g,mul_smul,hx,one_smul]
  exact Subtype.ext (inv_mul_eq_one.mp hone).symm

theorem degreeSixteen_rank_five_center_le_eight (hH : IsPGroup 2 H)
    (hrank : Group.rank H = 5) : Nat.card (Subgroup.center H) ≤ 8 := by
  let ev (z : Subgroup.center H) := (z : H) • (0 : Fin 16)
  have hev : Function.Injective ev := faithful_transitive_center_eval_injective (0 : Fin 16)
  have hcard := Nat.card_le_card_of_injective ev hev
  rw [Nat.card_fin] at hcard
  have hne : Nat.card (Subgroup.center H) ≠ 16 := by
    intro he
    have hs := ((Nat.bijective_iff_injective_and_card ev).mpr
      ⟨hev,he.trans (Nat.card_fin 16).symm⟩).surjective
    have hi : Function.Injective (fun g : H => g • (0 : Fin 16)) := by
      intro g k h
      change g • (0 : Fin 16) = k • (0 : Fin 16) at h
      apply eq_of_smul_eq_smul (α := Fin 16)
      intro y
      obtain ⟨z,rfl⟩ := hs y
      change g • ((z : H) • (0 : Fin 16)) = k • ((z : H) • (0 : Fin 16))
      rw [← mul_smul,Subgroup.mem_center_iff.mp z.property g,mul_smul,h,
        ← mul_smul,← Subgroup.mem_center_iff.mp z.property k,mul_smul]
    have hH16 := Nat.card_le_card_of_injective _ hi
    rw [Nat.card_fin] at hH16
    have hA := (degreeSixteen_rank_five_abelianization_and_center H hH hrank).1
    have hle := Nat.card_le_card_of_surjective (Group.Abelianization.of : H →* Group.Abelianization H)
      (QuotientGroup.mk'_surjective (commutator H))
    omega
  obtain ⟨k,hk⟩ := (hH.to_subgroup (Subgroup.center H)).exists_card_eq
  have hk4 : k < 4 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hge
    have hl : 16 ≤ Nat.card (Subgroup.center H) := by simpa only [← hk] using h
    exact hne (le_antisymm hcard hl)
  rw [hk]
  exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show k ≤ 3 by omega)

end Erdos1162.BinaryNormalF
end M314

section M436
open Equiv MulAction

namespace Erdos1162

open BinaryPermutationGeneration

namespace CyclicBlockCoordinates

theorem ten_le_rank_of_nonelementary_top_of_proper_rank_nine
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hsq : ¬ ∀ u : U, (F.blockPerm u)^2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hnine : 9 ≤ normalGenerationNumber N) : 10 ≤ Group.rank U := by
  by_contra! hlow
  obtain ⟨_,_,_,hTopRank,hHead,_,_⟩ := F.normalGeneration_saturation_of_rank_le_nine
    hU inferInstance hsq hcard (by omega) N hproper hnine
  let B := N ⊓ F.blockKernel
  let hB : B ≤ F.blockKernel := inf_le_right
  let W := F.normalSpace B hB
  have hFour : 4 ≤ normalGenerationNumber B := hHead.ge
  have hM : Stable F.blockPerm.range W := F.normalSpace_stable B hB
  have hWide : ¬ Generated F.blockPerm.range W 3 := by
    intro h
    have hBsmall := F.normalGen_le_of_top_module_seeds B hB h
    omega
  have hT := hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  obtain ⟨E,hzero,hshape⟩ := exists_inner_width_four_zero_frame F.blockPerm.range hT hcard hTopRank W hM hWide
  rcases hshape with ⟨e,c,hc,he,hrow⟩ | ⟨hTop,hK⟩
  · let P := E.relabelBlocks (regularCommonRelabel e)
    have hLabel : regularCommonRelabel e = e.trans RegularOuterCarry.physicalBlockLabels := by
      have h : regularCommonXorLabel.symm = RegularOuterCarry.physicalBlockLabels := by
        apply Equiv.ext
        decide +kernel
      unfold regularCommonRelabel
      rw [h]
    have hPzero : P.zeroLiftTop = ⊤ :=
      RegularOuterCarry.reindex_zeroLiftTop_eq_top E (regularCommonRelabel e) hzero
    have hPtop : P.blockPerm.range = Subgroup.closure (Set.range binaryCommonRegularTranslation) := by
      change (E.relabelBlocks (regularCommonRelabel e)).blockPerm.range = _
      rw [hLabel]
      exact RegularOuterCarry.reindex_top_eq_of_xor_chart E e c hc he
    have hPK : P.normalSpace P.blockKernel le_rfl = BinaryRankTenSplitRows.Regular.innerKernel := by
      change (E.relabelBlocks (regularCommonRelabel e)).normalSpace _ le_rfl = _
      simp only [hLabel]
      exact RegularOuterCarry.reindex_normalSpace_eq_of_row27 E e hrow
    obtain ⟨_,hLayers⟩ := F.regular_inner_layers_at_pinned_frame E hzero e c hc he hrow hU B hB hFour
    rcases hLayers with ⟨hL,hS⟩ | ⟨hL,hS,hActors⟩
    · exact (not_le_of_gt hlow) (F.ten_le_rank_of_regular_full_constant_of_layers
        hcard hU hsq N hproper hnine P hPzero hPtop hPK hL (hS.trans hPK))
    · have hGraph := F.regular_inner_parity_graph_zero P hU B hB hFour hS hL hActors
      rw [BinaryRegularParityZeroGraphBridge.Regular.columnInclusion_zero_range_eq_state] at hGraph
      exact (not_le_of_gt hlow) (F.ten_le_rank_of_regular_parity_zero
        hcard hU hsq N hproper hnine P hPzero hPtop hPK hGraph)
  · obtain ⟨hS,hL,hGraph⟩ := F.extraspecial_k14_pinned_graph_eq E hU B hB hFour hzero hTop hK
    have hState := ExtraspecialK14.map_physicalLayers_eq_state_of_pinned_zero_graph E W hS hL hGraph
    exact (not_le_of_gt hlow) (F.ten_le_rank_of_extraspecial_phi_zero
      hcard hU hsq N hproper hnine E hzero hTop hK hState)

end CyclicBlockCoordinates

theorem ten_le_rank_of_nine_le_normalGenerationNumber_of_card_eq_thirtyTwo
    {X : Type*} [Finite X] (U : Subgroup (Perm X)) [IsPretransitive U X]
    (hU : IsPGroup 2 U) (hX : Nat.card X = 32)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hnine : 9 ≤ normalGenerationNumber N) :
    10 ≤ Group.rank U := by
  let e := Finite.equivFinOfCardEq hX
  let φ := numberedGroupEquiv U e
  let V := numberedGroup U e
  let M := N.map φ.toMonoidHom
  let : M.Normal := Subgroup.Normal.map inferInstance _ φ.surjective
  have hM : M ≠ ⊤ := fun h =>
    hproper (φ.mapSubgroup.injective (h.trans (Subgroup.map_equiv_top φ).symm))
  have hgen : 9 ≤ normalGenerationNumber M := (normalGenerationNumber_map_equiv φ N).symm ▸ hnine
  let : IsPretransitive V (Fin 32) := isPretransitive_numberedGroup_iff.mpr inferInstance
  have hV := hU.of_equiv φ
  obtain ⟨F,hF⟩ := exists_transitive_binary_frame_fin V hV 16 (by decide) (by simp)
  let : IsPretransitive F.blockPerm.range (Fin 16) := hF
  rw [Group.rank_congr φ]
  by_cases hsq : ∀ v : V, (F.blockPerm v)^2 = 1
  · exact F.ten_le_rank_of_nine_le_normalGenerationNumber_of_elementary_sixteen
      hV (Nat.card_fin 16) hsq M hM hgen
  · exact F.ten_le_rank_of_nonelementary_top_of_proper_rank_nine
      (Nat.card_fin 16) hV hsq M hM hgen

theorem BinaryNormalF.excessClassificationAtDegree_thirtyTwo : BinaryNormalF.ExcessClassificationAtDegree 32 := by
  intro G hG htrans hhigh
  let : IsPretransitive G (Fin 32) := ⟨htrans⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  have hquarter : ((32 : ℕ) : ℝ) / 4 = 8 := by norm_num
  have htop := normalGenerationNumber_top_eq_rank (G := G)
  have hceiling (V : Subgroup G) [V.Normal] : normalGenerationNumber V ≤ 10 := by
    simpa only [Nat.card_fin] using normalGenerationNumber_le_card_div_four_add_two hG inferInstance V
  have hsave (V : Subgroup G) [V.Normal] (hproper : V ≠ ⊤)
      (hgen : 8 < normalGenerationNumber V) : 10 ≤ Group.rank G :=
    ten_le_rank_of_nine_le_normalGenerationNumber_of_card_eq_thirtyTwo
      G hG (Nat.card_fin 32) V hproper hgen
  have hlarge (V : Subgroup G) [V.Normal] (hgen : 8 < normalGenerationNumber V) :
      normalGenerationNumber V ≤ Group.rank G := by
    by_cases hV : V = ⊤
    · rw [hV,htop]
    · exact (hceiling V).trans (hsave V hV hgen)
  have hrankLower : 9 ≤ Group.rank G := by
    obtain ⟨V,hV,hgen⟩ := hhigh
    let : V.Normal := hV
    rw [hquarter] at hgen
    have hgen' : 8 < normalGenerationNumber V := by exact_mod_cast hgen
    exact hgen'.trans_le (hlarge V hgen')
  have hrankUpper : Group.rank G ≤ 10 := htop ▸ hceiling ⊤
  let i := Group.rank G - 8
  have hi : i = 1 ∨ i = 2 := by dsimp [i]; omega
  have hrank : Group.rank G = 8 + i := by dsimp [i]; omega
  have hreal : (Group.rank G : ℝ) = ((32 : ℕ) : ℝ) / 4 + (i : ℝ) := by
    rw [hquarter]
    exact_mod_cast hrank
  refine ⟨i,hi,⟨⟨⊤,inferInstance,htop ▸ hreal⟩,?_⟩,by decide +kernel,?_,
    fun _ => Or.inr (Or.inr rfl)⟩
  · intro V hV
    let : V.Normal := hV
    rw [← hreal]
    have hle : normalGenerationNumber V ≤ Group.rank G := by
      by_cases hgen : 8 < normalGenerationNumber V
      · exact hlarge V hgen
      · omega
    exact_mod_cast hle
  · intro hone V hV hgen
    let : V.Normal := hV
    by_contra hproper
    rw [hquarter] at hgen
    have hgen' : 8 < normalGenerationNumber V := by exact_mod_cast hgen
    have hten := hsave V hproper hgen'
    omega

end Erdos1162
end M436

section M461
namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction BinaryPermutationGeneration
open scoped commutatorElement

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]

theorem three_orbit_witnesses_of_rank_six_axis_four
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hTopRank : 6 ≤ Group.rank F.blockPerm.range)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) (hFour : normalGenerationNumber B = 4) :
    ∀ v : I → ZMod 2, v ∉ F.normalSpace B hB →
      ∃ t : Fin 3 → F.blockPerm.range, ∀ i j, i ≠ j →
        shift (t i) v + shift (t j) v ∉ binaryAugmentation F.blockPerm.range (F.normalSpace B hB) := by
  let W := F.normalSpace B hB
  have hM : Stable F.blockPerm.range W := F.normalSpace_stable B hB
  have hWide : ¬ Generated F.blockPerm.range W 3 := by
    intro h
    have hSmall := F.normalGenerationNumber_le_of_generated hB h
    omega
  have hT := hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  obtain ⟨E,hzero,hshape⟩ := exists_inner_width_four_zero_frame F.blockPerm.range hT hcard hTopRank W hM hWide
  rcases hshape with ⟨e,c,hc,he,hrow⟩ | ⟨hTop,hK⟩
  · let P := E.relabelBlocks (regularCommonRelabel e)
    have hLabel : regularCommonRelabel e = e.trans RegularOuterCarry.physicalBlockLabels := by
      have h : regularCommonXorLabel.symm = RegularOuterCarry.physicalBlockLabels := by
        apply Equiv.ext
        decide +kernel
      unfold regularCommonRelabel
      rw [h]
    have hPzero : P.zeroLiftTop = ⊤ :=
      RegularOuterCarry.reindex_zeroLiftTop_eq_top E (regularCommonRelabel e) hzero
    have hPtop : P.blockPerm.range = Subgroup.closure (Set.range binaryCommonRegularTranslation) := by
      change (E.relabelBlocks (regularCommonRelabel e)).blockPerm.range = _
      rw [hLabel]
      exact RegularOuterCarry.reindex_top_eq_of_xor_chart E e c hc he
    have hPK : P.normalSpace P.blockKernel le_rfl = BinaryRankTenSplitRows.Regular.innerKernel := by
      change (E.relabelBlocks (regularCommonRelabel e)).normalSpace _ le_rfl = _
      simp only [hLabel]
      exact RegularOuterCarry.reindex_normalSpace_eq_of_row27 E e hrow
    obtain ⟨_,hLayers⟩ := F.regular_inner_layers_at_pinned_frame E hzero e c hc he hrow hU B hB hFour.ge
    rcases hLayers with ⟨hL,hS⟩ | ⟨hL,hS,hActors⟩
    · obtain ⟨e',c',hc',he',hrow'⟩ :=
        RegularOuterCarry.exists_regular_xor_chart_with_row27_of_canonical_top_kernel P hPtop hPK
      exact P.regular_full_constant_three_orbit_witnesses_of_row27 e' c' hc' he' W hL
        (by rw [hS]; exact hrow')
    · have hGraph := F.regular_inner_parity_graph_zero P hU B hB hFour.ge hS hL hActors
      rw [BinaryRegularParityZeroGraphBridge.Regular.columnInclusion_zero_range_eq_state] at hGraph
      exact F.regular_parity_zero_witness_provider P B hB hPzero hPtop hPK hGraph
  · obtain ⟨hS,hL,hGraph⟩ := F.extraspecial_k14_pinned_graph_eq E hU B hB hFour.ge hzero hTop hK
    have hState := ExtraspecialK14.map_physicalLayers_eq_state_of_pinned_zero_graph E W hS hL hGraph
    exact F.extraspecial_phi_zero_witness_provider E hU B hB hFour hzero hTop hK hState

theorem kernel_le_and_index_two_of_rank_six_axis_four
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hTopRank : 6 ≤ Group.rank F.blockPerm.range)
    (C : Subgroup U) [C.Normal] (hFour : normalGenerationNumber (C ⊓ F.blockKernel) = 4)
    (hIndex : (C.map F.blockPerm.rangeRestrict).index = 2)
    (hMixed : ⁅F.blockKernel,C⁆ ≤ relativeBurnsideDenominator (C ⊓ F.blockKernel)) :
    F.blockKernel ≤ C ∧ C.index = 2 :=
  F.kernel_le_and_index_two_of_three_orbit_witnesses C hIndex hMixed
    (F.three_orbit_witnesses_of_rank_six_axis_four hcard hU hTopRank
      (C ⊓ F.blockKernel) inf_le_right hFour)

end Erdos1162.CyclicBlockCoordinates
end M461

noncomputable section M534
namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction
open AlgebraicNormalForm (translate)
open ElementaryEightModule (decode maskHas regularRows)
open ExtraspecialBinaryModule (inMask k14Masks pinnedToDirect pinnedTop
  common_regularTranslation_mem_pinnedTop vector)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem common_coordinate_flip : ∀ (i : Fin 4) (j : Fin 8) (b : ZMod 2),
    binaryCommonCoordinate (binaryCommonTranslationTop i j,b + binaryCommonTranslationOffset i j) =
      translate (binaryCommonCoordinate (j,b)) i := by decide +kernel

private theorem common_coordinate_extra : ∀ (j : Fin 8) (b : ZMod 2),
    binaryCommonCoordinate (j,b + digitVector 8 120 j) =
      (if (binaryCommonCoordinate (j,b)).val.testBit 3 then
        translate (binaryCommonCoordinate (j,b)) 0 else binaryCommonCoordinate (j,b)) := by
  decide +kernel

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)
  (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

private def commonLabels (r : Perm (Fin 8)) : I ≃ Fin 16 :=
  (E.coordinateEquiv.symm.trans (r.prodCongr (Equiv.refl (ZMod 2)))).trans binaryCommonCoordinate

private theorem lift_common_row (r : Perm (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (p : Perm (Fin 8)) (hp : r.symm.permCongr p ∈ E.blockPerm.range)
    (a : Fin 8 → ZMod 2)
    (ha : (fun j => a (r j)) ∈ E.normalSpace E.blockKernel le_rfl)
    (q : Fin 16 → Fin 16)
    (hpoint : ∀ j b,binaryCommonCoordinate (p j,b+a j) = q (binaryCommonCoordinate (j,b))) :
    ∃ u : U,∀ j : Fin 16,
      F.blockPerm u⁻¹ ((commonLabels F E r).symm j) = (commonLabels F E r).symm (q j) := by
  obtain ⟨t,ht,ha'⟩ := E.exists_with_top_offset_of_zeroLiftTop hzero _ hp _ ha
  obtain ⟨u,hu⟩ := F.blockPerm.rangeRestrict_surjective t
  have huv : F.blockPerm u = t.val := congrArg Subtype.val hu
  let e := commonLabels F E r
  have h (x : I) : e (F.blockPerm u x) = q (e x) := by
    obtain ⟨⟨j,b⟩,rfl⟩ := E.coordinateEquiv.surjective x
    rw [huv,E.apply_coordinateEquiv t j b,ht,ha']
    change binaryCommonCoordinate
      (r (E.coordinateEquiv.symm (E.coordinateEquiv (r.symm (p (r j)),b+a (r j)))).1,
        (E.coordinateEquiv.symm (E.coordinateEquiv (r.symm (p (r j)),b+a (r j)))).2) =
      q (binaryCommonCoordinate
        (r (E.coordinateEquiv.symm (E.coordinateEquiv (j,b))).1,(E.coordinateEquiv.symm (E.coordinateEquiv (j,b))).2))
    rw [E.coordinateEquiv.symm_apply_apply,E.coordinateEquiv.symm_apply_apply,r.apply_symm_apply]
    exact hpoint (r j) b
  refine ⟨u⁻¹,?_⟩
  intro j
  change F.blockPerm (u⁻¹)⁻¹ (e.symm j) = e.symm (q j)
  rw [inv_inv]
  apply e.injective
  rw [e.apply_symm_apply,h,e.apply_symm_apply]

private theorem common_flips_and_extra_of_rows (r : Perm (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (hreg : ∀ i : Fin 3,r.symm.permCongr (binaryCommonRegularTranslation i) ∈ E.blockPerm.range)
    (hOne : (1 : Fin 8 → ZMod 2) ∈ E.normalSpace E.blockKernel le_rfl)
    (hExtra : (fun j => digitVector 8 120 (r j)) ∈ E.normalSpace E.blockKernel le_rfl) :
    ∃ e : I ≃ Fin 16,
      (∀ i : Fin 4,∃ u : U,∀ j : Fin 16,F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i)) ∧
      (∃ u : U,∀ j : Fin 16,F.blockPerm u⁻¹ (e.symm j) =
        e.symm (if j.val.testBit 3 then translate j 0 else j)) := by
  have htop (i : Fin 4) : r.symm.permCongr (binaryCommonTranslationTop i) ∈ E.blockPerm.range := by
    refine Fin.cases ?_ (fun j => hreg j) i
    change r.symm.permCongrHom (1 : Perm (Fin 8)) ∈ E.blockPerm.range
    rw [map_one]
    exact E.blockPerm.range.one_mem
  have hoff (i : Fin 4) :
      (fun j => binaryCommonTranslationOffset i (r j)) ∈ E.normalSpace E.blockKernel le_rfl := by
    exact Fin.cases hOne (fun _ => (E.normalSpace E.blockKernel le_rfl).zero_mem) i
  refine ⟨commonLabels F E r,fun i => F.lift_common_row E r hzero _ (htop i) _ (hoff i) _
    (common_coordinate_flip i),?_⟩
  have htopOne : r.symm.permCongr (1 : Perm (Fin 8)) ∈ E.blockPerm.range := htop 0
  exact F.lift_common_row E r hzero 1 htopOne _ hExtra
    (fun j => if j.val.testBit 3 then translate j 0 else j)
    (fun j b => by simpa only [Equiv.Perm.one_apply] using common_coordinate_extra j b)

private def commonRegularXorLabels : Fin 8 ≃ BitVec 3 where
  toFun := ![(0 : BitVec 3),3,2,5,4,7,6,1]
  invFun w := ![(0 : Fin 8),7,2,1,4,3,6,5] w.toFin
  left_inv := by decide +kernel
  right_inv w := by
    have h : ∀ i : Fin 8,
        ![(0 : BitVec 3),3,2,5,4,7,6,1] (![(0 : Fin 8),7,2,1,4,3,6,5] i) =
          BitVec.ofFin i := by decide +kernel
    exact (h w.toFin).trans (BitVec.ofFin_toFin w)

private theorem regular_xor_step : ∀ (i : Fin 3) (j : Fin 8),
    commonRegularXorLabels (binaryCommonRegularTranslation i j) =
      BitVec.ofNat 3 (2^i.val) ^^^ commonRegularXorLabels j := by decide +kernel

private theorem regular_extra_decode : ∀ j : Fin 8,
    decode 240 (commonRegularXorLabels j) = digitVector 8 120 j := by decide +kernel

private theorem common_flips_and_extra_of_regular (hzero : E.zeroLiftTop = ⊤)
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)
    (hc : Function.Surjective c) (he : ∀ g j,e (g • j) = c g ^^^ e j)
    (hmask : ∀ w,maskHas (regularRows 27).mask w ↔
      decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap) :
    ∃ d : I ≃ Fin 16,
      (∀ i : Fin 4,∃ u : U,∀ j : Fin 16,F.blockPerm u⁻¹ (d.symm j) = d.symm (translate j i)) ∧
      (∃ u : U,∀ j : Fin 16,F.blockPerm u⁻¹ (d.symm j) =
        d.symm (if j.val.testBit 3 then translate j 0 else j)) := by
  let r := e.trans commonRegularXorLabels.symm
  have hr (j : Fin 8) : commonRegularXorLabels (r j) = e j := commonRegularXorLabels.apply_symm_apply _
  have hr' (j : Fin 8) : e (r.symm j) = commonRegularXorLabels j := e.apply_symm_apply _
  have hreg (i : Fin 3) : r.symm.permCongr (binaryCommonRegularTranslation i) ∈ E.blockPerm.range := by
    obtain ⟨g,hg⟩ := hc (BitVec.ofNat 3 (2^i.val))
    obtain ⟨t,ht⟩ := E.blockPerm.rangeRestrict_surjective g
    refine ⟨t,?_⟩
    have htg : E.blockPerm t = g.val := congrArg Subtype.val ht
    rw [htg]
    apply Equiv.ext
    intro j
    apply e.injective
    change e (g • j) = e (r.symm (binaryCommonRegularTranslation i (r j)))
    rw [he,hg,hr',regular_xor_step,hr]
  have hword {w : ElementaryEightModule.Word} (hw : maskHas (regularRows 27).mask w) :
      (fun j => decode w (e j)) ∈ E.normalSpace E.blockKernel le_rfl := by
    obtain ⟨a,ha,hEq⟩ := Submodule.mem_map.mp ((hmask w).mp hw)
    have hf : a = fun j => decode w (e j) := by
      funext j
      have h := congrFun hEq (e j)
      change a (e.symm (e j)) = decode w (e j) at h
      rwa [e.symm_apply_apply] at h
    exact hf ▸ ha
  have hOne : (1 : Fin 8 → ZMod 2) ∈ E.normalSpace E.blockKernel le_rfl := by
    have h := hword (w := 255) (by decide +kernel)
    have hf : (fun j => decode 255 (e j)) = (1 : Fin 8 → ZMod 2) := by
      funext j
      exact (show ∀ b : BitVec 3,decode 255 b = 1 by decide +kernel) (e j)
    rwa [hf] at h
  have hExtra : (fun j => digitVector 8 120 (r j)) ∈ E.normalSpace E.blockKernel le_rfl := by
    have h := hword (w := 240) (by decide +kernel)
    have hf : (fun j => decode 240 (e j)) = fun j => digitVector 8 120 (r j) := by
      funext j
      rw [← hr j]
      exact regular_extra_decode (r j)
    rwa [hf] at h
  exact F.common_flips_and_extra_of_rows E r hzero hreg hOne hExtra

private theorem common_flips_and_extra_of_extraspecial (hzero : E.zeroLiftTop = ⊤)
    (htop : E.blockPerm.range = ExtraspecialBlock.finBlock)
    (hmask : ∀ w,vector w ∈ E.normalSpace E.blockKernel le_rfl ↔ inMask k14Masks.1 w = true) :
    ∃ e : I ≃ Fin 16,
      (∀ i : Fin 4,∃ u : U,∀ j : Fin 16,F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i)) ∧
      (∃ u : U,∀ j : Fin 16,F.blockPerm u⁻¹ (e.symm j) =
        e.symm (if j.val.testBit 3 then translate j 0 else j)) := by
  let r := pinnedToDirect.symm
  have hreg (i : Fin 3) : r.symm.permCongr (binaryCommonRegularTranslation i) ∈ E.blockPerm.range := by
    have h := common_regularTranslation_mem_pinnedTop i
    unfold pinnedTop at h
    obtain ⟨g,hg,hEq⟩ := Subgroup.mem_map.mp h
    have he : pinnedToDirect.permCongr (binaryCommonRegularTranslation i) = g := by
      rw [← hEq]
      apply Equiv.ext
      intro j
      change pinnedToDirect (pinnedToDirect.symm (g (pinnedToDirect (pinnedToDirect.symm j)))) = g j
      rw [pinnedToDirect.apply_symm_apply,pinnedToDirect.apply_symm_apply]
    change pinnedToDirect.permCongr (binaryCommonRegularTranslation i) ∈ E.blockPerm.range
    rw [he,htop]
    exact hg
  have hOne : (1 : Fin 8 → ZMod 2) ∈ E.normalSpace E.blockKernel le_rfl := by
    rw [show (1 : Fin 8 → ZMod 2) = vector 255 by decide +kernel]
    exact (hmask 255).mpr (by decide +kernel)
  have hExtra : (fun j => digitVector 8 120 (r j)) ∈ E.normalSpace E.blockKernel le_rfl := by
    change (fun j => digitVector 8 120 (pinnedToDirect.symm j)) ∈ E.normalSpace E.blockKernel le_rfl
    rw [show (fun j => digitVector 8 120 (pinnedToDirect.symm j)) = vector 240 by decide +kernel]
    exact (hmask 240).mpr (by decide +kernel)
  exact F.common_flips_and_extra_of_rows E r hzero hreg hOne hExtra

theorem exists_common_flip_and_extra_of_inner_width_four (hzero : E.zeroLiftTop = ⊤)
    (hcases : (∃ (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3),
      Function.Surjective c ∧ (∀ g i,e (g • i) = c g ^^^ e i) ∧
      ∀ w,maskHas (regularRows 27).mask w ↔
        decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap) ∨
      (E.blockPerm.range = ExtraspecialBlock.finBlock ∧ ∀ w,
        vector w ∈ E.normalSpace E.blockKernel le_rfl ↔ inMask k14Masks.1 w = true)) :
    ∃ e : I ≃ Fin 16,
      (∀ i : Fin 4,∃ u : U,∀ j : Fin 16,F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i)) ∧
      (∃ u : U,∀ j : Fin 16,F.blockPerm u⁻¹ (e.symm j) =
        e.symm (if j.val.testBit 3 then translate j 0 else j)) := by
  rcases hcases with ⟨e,c,hc,he,hmask⟩ | ⟨htop,hmask⟩
  · exact F.common_flips_and_extra_of_regular E hzero e c hc he hmask
  · exact F.common_flips_and_extra_of_extraspecial E hzero htop hmask

end Erdos1162.CyclicBlockCoordinates
end M534

section M779
namespace Erdos1162

theorem binary_permutation_class_square_bound : BinaryPermutationClassSquareBound := by
  apply binaryPermutationClassSquareBound
  · intro G _ _ N _
    exact card_conjClasses_le_mul_card_conjClasses_quotient N
  · intro I _ T hT
    exact BinaryColouringWeight.mass_le_three_pow_of_finite T hT

theorem binary_character_axis_eight_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasBinaryCharacterAxisEight H) :=
  binary_character_axis_eight_even_polynomial_of_class_bound binary_permutation_class_square_bound

end Erdos1162
end M779

section M790
open Equiv MulAction

namespace Erdos1162

theorem InducesLocalAction.localKernel_normal {n v : ℕ} {H : Subgroup (Perm (Fin n))}
    {u : Fin v ↪ Fin n} {U : Subgroup (Perm (Fin v))} (hu : InducesLocalAction H u U) :
    (localKernel H u U).Normal := by
  have hv : v ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective u u.injective
  obtain ⟨b,hb⟩ : ∃ b, n = b+v := ⟨n-v,by omega⟩
  subst n
  obtain ⟨x,hx⟩ := (inducedLocalActionEquiv u U).surjective ⟨H,hu⟩
  have he : (inducedLocalActionEquiv u U x).val = H := congrArg Subtype.val hx
  rw [← he, inducedLocalActionEquiv_localKernel]
  apply Subgroup.normal_goursatSnd
  intro l
  have hl : l ∈ x.2.val.map (MonoidHom.snd (Perm (Fin b)) U) := by
    rw [x.2.property.2]
    exact Subgroup.mem_top l
  obtain ⟨g,hg,h⟩ := hl
  exact ⟨⟨g,hg⟩,h⟩

namespace TreeSylowEight

def checkedShortAxisBlocks : List {b : ShortAxisBlock // b.check = true} :=
  shortAxisBlocks0 ++ shortAxisBlocks1 ++ shortAxisBlocks2 ++ shortAxisBlocks3 ++
    shortAxisBlocks4 ++ shortAxisBlocks5 ++ shortAxisBlocks6

def shortAxisResidualMasks : List (Mask × Mask) :=
  checkedShortAxisBlocks.flatMap (fun b => b.val.remaining.map (Prod.mk b.val.ambient))

theorem shortAxisResidualMasks_length : shortAxisResidualMasks.length = 70 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checkedShortAxisBlocks_cover :
    transitiveSectionMasks.all (fun gm =>
      fullShortCosetRows.any (fun r => r.1 == gm) ||
      checkedShortAxisBlocks.any (fun b => b.val.ambient == gm)) = true := by
  decide +kernel

theorem degree_eight_short_axis_or_residual {G : Subgroup Element} (hG : ReachesAllLeaves G)
    (N : Subgroup G) [N.Normal] :
    (∃ p : G →* Perm (Fin 7), p.ker ≤ N) ∨
      ∃ gm nm, (gm,nm) ∈ shortAxisResidualMasks ∧
        Matches gm G ∧ Matches nm (N.map G.subtype) := by
  obtain ⟨gm,hgm,hGmask⟩ := fast_census_complete G
  obtain ⟨nm,hnm,hNmask⟩ := fast_census_complete (N.map G.subtype)
  have hTrans := fastMasks_transitive_covered gm hgm (transitiveMask_of_reachesAllLeaves hGmask.symm hG)
  have hG' := matches_members hGmask
  have hN := matches_members hNmask
  have hsub : maskLe nm gm = true := by
    apply beq_iff_eq.mpr
    apply and_eq_of_maskRow_subset
    intro x hx
    obtain ⟨g,_,rfl⟩ := (hN x).mp (mem_maskRow.mp hx)
    exact mem_maskRow.mpr ((hG' _).mpr g.property)
  have hCov := List.all_eq_true.mp checkedShortAxisBlocks_cover gm hTrans
  rcases Bool.or_eq_true_iff.mp hCov with hFull | hBlock
  · obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hFull
    have hEq' := beq_iff_eq.mp hEq
    obtain ⟨f,hf⟩ := fullShortCosetRows_sound hr (hEq'.symm ▸ hG')
    exact Or.inl ⟨f,(f.ker_eq_bot_iff.mpr hf).symm ▸ bot_le⟩
  · obtain ⟨b,hb,hEq⟩ := List.any_eq_true.mp hBlock
    have hEq' := beq_iff_eq.mp hEq
    rcases b.val.sound b.property N (hEq'.symm ▸ hG') hN hnm (hEq'.symm ▸ hsub) with h | h
    · exact Or.inl h
    · right
      refine ⟨gm,nm,?_,hG',hN⟩
      apply List.mem_flatMap.mpr
      exact ⟨b,hb,List.mem_map.mpr ⟨nm,h,by rw [hEq']⟩⟩

theorem marked_eight_short_axis_or_residual {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    [IsPretransitive U (Fin 8)] (hU : IsPGroup 2 U) (hu : InducesLocalAction H u U) :
    HasShortAxisEight H ∨
      ∃ (p : Perm (Fin 8)) (G : Subgroup Element) (e : U ≃* G) (gm nm : Mask),
        (∀ k : U, elementPermutation (e k).val = MulAut.conj p k.val) ∧
        (gm,nm) ∈ shortAxisResidualMasks ∧ Matches gm G ∧
        Matches nm (((localKernel H u U).map e.toMonoidHom).map G.subtype) := by
  obtain ⟨p,G,e,he,hG⟩ := transport_ambient U hU
  let N := localKernel H u U
  let M := N.map e.toMonoidHom
  let : M.Normal := hu.localKernel_normal.map _ e.surjective
  rcases degree_eight_short_axis_or_residual hG M with ⟨f,hf⟩ | ⟨gm,nm,hmasks,hgm,hnm⟩
  · left
    refine ⟨U,u,hu,f.comp e.toMonoidHom,?_⟩
    intro x hx
    have hm : e x ∈ M := hf hx
    exact (Subgroup.mem_map_iff_mem e.injective).mp hm
  · exact Or.inr ⟨p,G,e,gm,nm,he,hmasks,hgm,hnm⟩

end TreeSylowEight
end Erdos1162
end M790

section M837
open Equiv Filter

namespace Erdos1162

theorem even_family_polynomial_of_orbitCutoff
    (W : ℕ) {P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop}
    (hlarge : EvenFamilyPolynomialForwardBound
      (fun n H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H))
    (hbounded : EvenFamilyPolynomialForwardBound (fun n H => HasOrbitCutoff W H ∧ P n H)) :
    EvenFamilyPolynomialForwardBound P := by
  apply (hbounded.union hlarge).mono
  intro n _ H hH
  by_cases h : ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H
  · exact Or.inr h
  · exact Or.inl ⟨orbitCutoff_of_no_large_transitiveOrbit H h,hH⟩

theorem exists_even_noncanonical_orbitCutoff :
    ∃ W : ℕ,
      (EvenFamilyPolynomialForwardBound
        (fun _ H => HasOrbitCutoff W H ∧ IsDirectNoncriticalBinary H) →
       EvenFamilyPolynomialForwardBound
        (fun n H => HasOrbitCutoff W H ∧ OutsideDirectEvenFrontier 5 n H) →
       EvenRemainderHasPolynomialForwardBounds) := by
  obtain ⟨W,hW⟩ := large_transitive_orbit_recurrence
  have hlarge : EvenFamilyPolynomialForwardBound
      (fun n H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) := by
    apply EvenFamilyPolynomialForwardBound.of_exponential_average (C := 3) (c := 1/256)
      (by norm_num) (by norm_num)
    filter_upwards [hW] with n hn
    intro _
    simpa only [show -(1/256:ℝ)*n = -(n:ℝ)/256 by ring] using hn
  refine ⟨W,fun hbinary houtside => ?_⟩
  exact even_noncanonical_polynomial_of_binary_and_outside_frontier
    (even_family_polynomial_of_orbitCutoff W hlarge hbinary)
    (even_family_polynomial_of_orbitCutoff W hlarge houtside)

end Erdos1162
end M837

section M884
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

theorem even_short_comparator_polynomial {v w D d : ℕ} (hv : v < w)
    (U : Subgroup (Perm (Fin w))) (C : Subgroup (Perm (Fin v)))
    (hcomp : ∀ b (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D * (b+1)^d * Nat.card (OrbitQuotientMap J C)) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  classical
  let i := Fin.castLEEmb (show v ≤ w-1 by omega)
  let f := (Perm.viaEmbeddingHom i).comp C.subtype
  have hf : Function.Injective f := (Perm.viaEmbeddingHom_injective i).comp C.subtype_injective
  have hpre := subgroupFamilyRatio_le_marked_predecessor_parity (D := D) (d := d)
    (show 0 < w by omega) U f.range (fun _ _ => True) (fun _ _ _ => trivial) (by
      intro b J
      exact (hcomp b J).trans (Nat.mul_le_mul_left _
        (orbitQuotientMap_card_le_of_surjective J (MonoidHom.ofInjective hf).symm.toMonoidHom
          (MonoidHom.ofInjective hf).symm.surjective)))
  let a (m : ℕ) := subgroupFamilyRatio m (fun _ => True)
  have ha (m : ℕ) : 0 ≤ a m := familyRatio_nonneg m _
  obtain ⟨K,hK,hrow⟩ := even_ambient_row_of_predecessor a _ ha (w+d+3) (64*(D:ℝ)) (by positivity) hpre
  intro k
  refine ⟨K*(2:ℝ)^k,by positivity,?_⟩
  filter_upwards [even_primitive_row_polynomial a _ ha k K hK hrow] with n hn he
  apply (hn he).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change 1+∑ m ∈ Finset.range n, a m ≤ 1+∑ m ∈ Finset.range (n+1), a m
  rw [Finset.sum_range_succ]
  linarith only [ha n]

theorem even_bounded_two_label_comparator_polynomial (W : ℕ) :
    EvenFamilyPolynomialForwardBound (fun _ => HasBoundedTwoLabelComparator W) := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // HasTwoLabelComparator U}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have hrow (t : T) : EvenFamilyPolynomialForwardBound (P t) := by
    obtain ⟨v,hv,C,D,d,h⟩ := t.2.property
    exact even_short_comparator_polynomial (by omega) _ C h
  have hmenu (s : Finset T) : EvenFamilyPolynomialForwardBound
      (fun n H => ∃ t ∈ s, P t n H) := by
    induction s using Finset.induction_on with
    | empty => exact (show EvenFamilyPolynomialForwardBound (fun _ => HasCommonFixedPoint) from even_common_fixed_point_polynomial).mono (by simp)
    | @insert t s ht ih =>
      apply ((hrow t).union ih).mono
      rintro n _ H ⟨a,ha,h⟩
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Or.inl h
      · exact Or.inr ⟨a,ha,h⟩
  let : Fintype T := Fintype.ofFinite _
  apply (hmenu Finset.univ).mono
  rintro n _ H ⟨w,U,hU,u,hu⟩
  exact ⟨⟨w,U,hU⟩,Finset.mem_univ _,u,hu⟩

end Erdos1162
end M884

section M968
open Equiv MulAction

namespace Erdos1162

private theorem part_odd_le_three {m : ℕ} (hm : m ∣ 720)
    (h₂ : ¬ 2 ∣ m) (h₅ : ¬ 5 ∣ m) (h₉ : ¬ 9 ∣ m) : m ≤ 3 := by
  have hsmall : ((720 : ℕ).divisors.filter (fun k => ¬ 2 ∣ k ∧ ¬ 5 ∣ k ∧ ¬ 9 ∣ k)) ⊆
      Finset.range 4 := by decide
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (hsmall (Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hm,by decide⟩,h₂,h₅,h₉⟩)))

private theorem solvable_of_card_dvd_720 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G ∣ 720) (h₅ : ¬ 5 ∣ Nat.card G) (h₉ : ¬ 9 ∣ Nat.card G) :
    Group.IsSolvable G := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := Classical.choice inferInstance
  let K : Subgroup G := P
  let : Group.IsNilpotent K := P.isPGroup'.isNilpotent
  have hi : K.index ≤ 3 := part_odd_le_three (K.index_dvd_card.trans hG)
    P.not_dvd_index (fun h => h₅ (h.trans K.index_dvd_card))
    (fun h => h₉ (h.trans K.index_dvd_card))
  let f := MulAction.toPermHom G (G ⧸ K)
  let : Group.IsSolvable (Perm (G ⧸ K)) := Perm.isSolvable (by
    rw [← K.index_eq_card]
    omega)
  apply Group.isSolvable_of_ker_le_range K.subtype f
  change (MulAction.toPermHom G (G ⧸ K)).ker ≤ K.subtype.range
  rw [Subgroup.range_subtype, ← K.normalCore_eq_ker]
  exact K.normalCore_le

private theorem quotient_has_four_label_comparator_of_five_dvd
    (U : Subgroup (Perm (Fin 6))) (M : Subgroup U) [M.Normal]
    [IsPretransitive M (Fin 6)] (h₅ : 5 ∣ Nat.card M) :
    ∃ (C : Subgroup (Perm (Fin 4))) (p : C →* U ⧸ M), Function.Surjective p := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := M) 5 h₅
  let i := U.subtype.comp M.subtype
  let f := i a
  have hf : orderOf f = 5 :=
    (orderOf_injective i (U.subtype_injective.comp M.subtype_injective) a).trans ha
  have hc : f.IsCycle := Perm.isCycle_of_prime_order' (by rw [hf]; decide)
    (by rw [hf,Fintype.card_fin]; decide)
  have hs : f.support.card = 5 := hc.orderOf.symm.trans hf
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := f.support)
    (t := (Finset.univ : Finset (Fin 6))) (by rw [hs,Finset.card_univ,Fintype.card_fin]; decide)
  have hfix : f x = x := Perm.notMem_support.mp hx
  have hsupport : f.support = Finset.univ.erase x := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      exact Finset.mem_erase.mpr ⟨fun h => hx (h ▸ hz),Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ x),Finset.card_univ,Fintype.card_fin,hs]
  have hmov (z : Fin 6) (hz : z ≠ x) : f z ≠ z := by
    apply Perm.mem_support.mp
    rw [hsupport]
    exact Finset.mem_erase.mpr ⟨hz,Finset.mem_univ z⟩
  obtain ⟨y,hy⟩ := exists_ne x
  apply quotient_has_pair_fixing_comparator U M hy.symm
  intro g
  obtain ⟨m,hm⟩ := exists_smul_eq M x (g • x)
  let z := m⁻¹ • (g • y)
  have hz : z ≠ x := by
    intro h
    apply hy
    apply g.val.injective
    change g • y = g • x
    rw [← hm, ← h]
    exact (smul_inv_smul m (g • y)).symm
  obtain ⟨k,hk⟩ := hc.exists_pow_eq (hmov y hy) (hmov z hz)
  have hka (v : Fin 6) : (a^k) • v = (f^k) v := by
    change i (a^k) v = _
    rw [map_pow]
  refine ⟨m*a^k,?_,?_⟩
  · rw [mul_smul,hka,Perm.pow_apply_eq_self_of_apply_eq_self hfix,hm]
  · rw [mul_smul,hka,hk]
    exact smul_inv_smul m (g • y)

private theorem alternating_le_of_nine_dvd
    (U : Subgroup (Perm (Fin 6))) (hU : IsPreprimitive U (Fin 6))
    (M : Subgroup U) [IsPretransitive M (Fin 6)] (h₉ : 9 ∣ Nat.card M) :
    alternatingGroup (Fin 6) ≤ U := by
  classical
  let x : Fin 6 := 0
  let K := stabilizer M x
  have hk : K.index * Nat.card K = Nat.card M := K.index_mul_card
  change (stabilizer M x).index * Nat.card K = Nat.card M at hk
  rw [index_stabilizer_of_transitive M x,Nat.card_fin] at hk
  have h₃ : 3 ∣ Nat.card K := by rw [← hk] at h₉; omega
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 h₃
  let i := U.subtype.comp (M.subtype.comp K.subtype)
  let f := i a
  have hf : orderOf f = 3 := (orderOf_injective i
    (U.subtype_injective.comp (M.subtype_injective.comp K.subtype_injective)) a).trans ha
  have hfix : f x = x := a.property
  have hlt : f.support.card < 6 := by
    have hsub : f.support ⊂ (Finset.univ : Finset (Fin 6)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,fun he => by
        apply Perm.notMem_support.mpr hfix
        rw [he]
        exact Finset.mem_univ x⟩
    simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_lt_card hsub
  have hc : f.IsCycle := Perm.isCycle_of_prime_order (by rw [hf]; decide)
    (by rwa [hf])
  have hthree : f.IsThreeCycle := card_support_eq_three_iff.mp (hc.orderOf.symm.trans hf)
  exact Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hU hthree a.val.val.property

theorem hasTwoLabelComparator_of_primitive_six (U : Subgroup (Perm (Fin 6)))
    (hU : IsPreprimitive U (Fin 6)) : HasTwoLabelComparator U := by
  classical
  let : IsPreprimitive U (Fin 6) := hU
  let : Nontrivial U := by
    obtain ⟨g,hg⟩ := exists_smul_eq U (0 : Fin 6) 1
    exact ⟨⟨g,1,fun h => (by decide : (0 : Fin 6) ≠ 1) (by simpa only [h,one_smul] using hg)⟩⟩
  let S : Set (Subgroup U) := {N | N.Normal ∧ N ≠ ⊥}
  obtain ⟨M,hM,hminimal⟩ := S.toFinite.exists_minimal
    (show S.Nonempty from ⟨⊤,inferInstance,top_ne_bot⟩)
  let : M.Normal := hM.1
  have hmin (K : Subgroup U) (hK : K.Normal) (hKM : K ≤ M) : K = ⊥ ∨ K = M := by
    by_cases h : K = ⊥
    · exact Or.inl h
    · exact Or.inr (le_antisymm hKM (hminimal ⟨hK,h⟩ hKM))
  have hnc := primitive_six_minimal_normal_not_commutative U hU M hM.2 hmin
  let : IsPretransitive M (Fin 6) := primitive_nonabelian_normal_isPretransitive U hU M hnc
  by_cases h₅ : 5 ∣ Nat.card M
  · obtain ⟨C,p,hp⟩ := quotient_has_four_label_comparator_of_five_dvd U M h₅
    obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
    exact hasTwoLabelComparator_of_semisimple (by decide) U M D C p hp
  by_cases h₉ : 9 ∣ Nat.card M
  · exact hasTwoLabelComparator_of_alternating (by decide) U (alternating_le_of_nine_dvd U hU M h₉)
  have hcard : Nat.card M ∣ 720 := by
    have hc : Nat.card M ∣ Nat.card (Perm (Fin 6)) :=
      Nat.dvd_trans M.card_subgroup_dvd_card U.card_subgroup_dvd_card
    rwa [Nat.card_perm,Nat.card_fin,show (6 : ℕ).factorial = 720 by decide] at hc
  let : Nontrivial M := not_subsingleton_iff_nontrivial.mp fun h => by
    let : Subsingleton M := h
    exact hnc ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  let : Group.IsPerfect M := isPerfect_of_minimal M hnc hmin
  exact (Group.IsPerfect.not_isSolvable M (solvable_of_card_dvd_720 hcard h₅ h₉)).elim

theorem fixed_primitive_six_odd_polynomial (U : Subgroup (Perm (Fin 6)))
    (hU : IsPreprimitive U (Fin 6)) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨v,hv,C,D,d,h⟩ := hasTwoLabelComparator_of_primitive_six U hU
  exact odd_short_comparator_polynomial hv U C h

theorem primitive_six_odd_polynomial :
    OddFamilyPolynomialForwardBound (fun _ H => HasPrimitiveSixAction H) := by
  apply (odd_bounded_two_label_comparator_polynomial 7).mono
  rintro n _ H ⟨U,hU,u,hu⟩
  unfold HasBoundedTwoLabelComparator
  exact ⟨⟨6,by decide⟩,U,hasTwoLabelComparator_of_primitive_six U hU,u,hu⟩

end Erdos1162
end M968

section M316
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))
  [IsPretransitive F.blockPerm.range (Fin 16)]

theorem rank_five_top_quotient_center_bounds (hU : IsPGroup 2 U)
    (hrank : Group.rank F.blockPerm.range = 5) (N : Subgroup U) [N.Normal]
    (hN : N ≤ commutator U) (hnonab : ¬ ∀ x y : U ⧸ N, x*y=y*x) :
    Nat.card (Subgroup.center (U ⧸ N)) ≤ 256 ∧
      (Nat.card N = 2 → Nat.card (Subgroup.center (U ⧸ N)) ≤ 128) := by
  let beta := F.blockPerm.rangeRestrict
  let H := F.blockPerm.range
  let J := N.map beta
  let Z := Subgroup.center (U ⧸ N)
  let q := QuotientGroup.mk' N
  let P := Z.comap q
  let M := P.map beta
  let A := P ⊓ beta.ker
  let B := N ⊓ beta.ker
  have hb := F.blockPerm.rangeRestrict_surjective
  have hBetaK : beta.ker = F.blockKernel := MonoidHom.ker_rangeRestrict F.blockPerm
  have hH := hU.of_surjective beta hb
  let : J.Normal := Subgroup.Normal.map inferInstance beta hb
  let qH := QuotientGroup.mk' J
  let f := binaryRetainedTopMap beta N
  let I := Z.map f
  have hf := binaryRetainedTopMap_surjective beta hb N
  have hfker := binaryRetainedTopMap_ker beta N
  have hi : I ≤ Subgroup.center (H ⧸ J) := by
    rintro _ ⟨z,hz,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro x
    obtain ⟨y,rfl⟩ := hf x
    simpa only [map_mul] using congrArg f (Subgroup.mem_center_iff.mp hz y)
  obtain ⟨hAb,hQZ⟩ := degreeSixteen_rank_five_abelianization_and_center H hH hrank
  have hJ : J ≤ commutator H := (Subgroup.map_mono hN).trans_eq (map_commutator_of_surjective hb)
  have hNleP : N ≤ P := by
    intro x hx
    change q x ∈ Z
    rw [show q x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact Z.one_mem
  have hnonfull : M ≠ ⊤ := by
    intro hM
    have hComm : IsMulCommutative F.blockKernel := IsMulCommutative.of_comm (fun a b => by
      apply F.displacementVector_injective
      rw [map_mul,map_mul,mul_comm])
    let : IsMulCommutative beta.ker := hBetaK.symm ▸ hComm
    exact hnonab (quotient_commutes_of_center_preimage_maps_top beta N hM)
  have hI : Nat.card I ≤ 16 := by
    by_cases hcomm : IsMulCommutative (H ⧸ J)
    · have hJeq : J = commutator H := le_antisymm hJ
        (Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcomm)
      have hQ : Nat.card (H ⧸ J) = 32 :=
        (Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hJeq).toEquiv).trans hAb
      have hIeq : I = M.map qH := binaryRetainedTopMap_center_image beta N
      have hIproper : I ≠ ⊤ := by
        intro hh
        apply hnonfull
        have hjM := Subgroup.map_mono (f := beta) hNleP
        have hm : qH.ker ≤ M := (QuotientGroup.ker_mk' J).trans_le hjM
        rw [hIeq] at hh
        rw [← Subgroup.comap_map_eq_self hm,hh,Subgroup.comap_top]
      have hc := I.index_mul_card
      have htwo : 2 ≤ I.index := I.one_lt_index_of_ne_top hIproper
      have h := Nat.mul_le_mul_right (Nat.card I) htwo
      rw [hc,hQ] at h
      omega
    · exact (Subgroup.card_le_of_le hi).trans (hQZ J hJ (fun hh => hcomm (IsMulCommutative.of_comm hh)))
  have hsq : ¬ ∀ g : U, (F.blockPerm g)^2 = 1 := by
    intro hs
    have hpow (t : H) : t^2 = 1 := by
      obtain ⟨g,rfl⟩ := hb t
      exact Subtype.ext (hs g)
    obtain ⟨_,c,_⟩ := elementaryBinary_action_chart (0 : Fin 16) 4 (by simp) hpow
    have hc : Nat.card H = 16 := by
      rw [Nat.card_congr c.toEquiv]
      change Nat.card (Fin 4 → ZMod 2) = 16
      rw [Nat.card_fun,Nat.card_zmod,Nat.card_fin]
      decide
    have h := Nat.card_le_card_of_surjective (Group.Abelianization.of : H →* Group.Abelianization H)
      (QuotientGroup.mk'_surjective (commutator H))
    omega
  have hbnd : Nat.card Z ≤ Nat.card I * 16 := by
    apply binary_quotient_center_card_le_map_mul_pow hU beta
      (fun k => congrArg Subtype.val (F.bits_square_eq_one ⟨k.val,hBetaK ▸ k.property⟩)) N f hfker 4
    intro C hC hCK
    let : C.Normal := hC
    have h := F.normalGenerationNumber_le_card_div_four hU inferInstance hsq (hBetaK ▸ hCK)
    simpa only [Nat.card_fin] using h
  refine ⟨hbnd.trans ((Nat.mul_le_mul_right 16 hI).trans (by decide)),?_⟩
  intro hN2
  by_cases hNK : N ≤ beta.ker
  · have hjbot : J = ⊥ := (Subgroup.map_eq_bot_iff N).mpr hNK
    let e : H ⧸ J ≃* H := (QuotientGroup.quotientMulEquivOfEq hjbot).trans QuotientGroup.quotientBot
    have hZ : Nat.card (Subgroup.center (H ⧸ J)) ≤ 8 := by
      rw [Nat.card_congr (Subgroup.centerCongr e).toEquiv]
      exact degreeSixteen_rank_five_center_le_eight H hH hrank
    exact hbnd.trans ((Nat.mul_le_mul_right 16 ((Subgroup.card_le_of_le hi).trans hZ)).trans (by decide))
  have hjne : J ≠ ⊥ := fun hh => hNK ((Subgroup.map_eq_bot_iff N).mp hh)
  have hjtwo : 2 ≤ Nat.card J := J.one_lt_card_iff_ne_bot.mpr hjne
  have hcard := beta.ker.relIndex_mul_card (K := N)
  rw [Subgroup.relIndex_ker,inf_comm,hN2] at hcard
  have hbcard : Nat.card B = 1 := by
    have hm := Nat.mul_le_mul_right (Nat.card B) hjtwo
    change Nat.card J * Nat.card B = 2 at hcard
    rw [hcard] at hm
    have hp : 0 < Nat.card B := Nat.card_pos
    omega
  have hB : B = ⊥ := by
    by_contra hn
    have h := B.one_lt_card_iff_ne_bot.mpr hn
    omega
  have hAC : A ≤ Subgroup.center U ⊓ F.blockKernel := by
    intro a ha
    refine ⟨Subgroup.mem_center_iff.mpr ?_,hBetaK ▸ ha.2⟩
    intro g
    apply commutatorElement_eq_one_iff_mul_comm.mp
    have hNmem : ⁅g,a⁆ ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q ⁅g,a⁆ = 1
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp ha.1 (q g))
    have hKmem : ⁅g,a⁆ ∈ beta.ker :=
      Subgroup.commutator_le_right ⊤ beta.ker
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) ha.2)
    exact Subgroup.mem_bot.mp (hB ▸ (⟨hNmem,hKmem⟩ : ⁅g,a⁆ ∈ B))
  have hA2 := (Subgroup.card_le_of_le hAC).trans F.center_inter_pair_kernel_card_le_two
  have hZeq := binary_quotient_center_card_mul_card_kernel_intersection beta N f hfker
  change Nat.card Z * Nat.card B = Nat.card I * Nat.card A at hZeq
  rw [hbcard,mul_one] at hZeq
  exact hZeq.le.trans ((Nat.mul_le_mul hI hA2).trans (by decide))

end Erdos1162.CyclicBlockCoordinates

namespace Erdos1162.BinaryNormalF

theorem degreeThirtyTwo_head_four_top_five_normalF_of_derived_order
    (hD : ∀ (G : Subgroup (Perm (Fin 32))) [IsPretransitive G (Fin 32)]
      (F : CyclicBlockCoordinates G 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)],
      IsPGroup 2 G → Group.rank G = 9 → normalGenerationNumber F.blockKernel = 4 → Group.rank F.blockPerm.range = 5 →
      Nat.card (commutator G) ≤ 1024) : RankNineUnitWitness 4 5 := by
  intro G hG htrans hRank F hF hHead hTop N hNormal hN hnonab
  let : IsPretransitive G (Fin 32) := htrans
  let : IsPretransitive F.blockPerm.range (Fin 16) := hF
  have hZG : Nat.card (Subgroup.center G) ≤ 32 := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _
      (faithful_transitive_center_eval_injective (0 : Fin 32))
  obtain ⟨hZQ,hZsmall⟩ := F.rank_five_top_quotient_center_bounds hG hTop N hN hnonab
  exact degreeThirtyTwo_unit_packet_of_coarse_card_bounds hG (hD G F hG hRank hHead hTop) hZG
    N hN hZQ (fun h _ => hZsmall h)

end Erdos1162.BinaryNormalF
end M316

section M439
open Equiv MulAction

namespace Erdos1162.BinaryNormalF

theorem card_abelianization_of_rank_eq_nine_of_card_eq_thirtyTwo
    {X : Type*} [Finite X] (U : Subgroup (Perm X)) [IsPretransitive U X]
    (hU : IsPGroup 2 U) (hX : Nat.card X = 32) (hrank : Group.rank U = 9) :
    Nat.card (Group.Abelianization U) = 512 := by
  let e := Finite.equivFinOfCardEq hX
  let φ := numberedGroupEquiv U e
  let V := numberedGroup U e
  let : IsPretransitive V (Fin 32) := isPretransitive_numberedGroup_iff.mpr inferInstance
  have hV := hU.of_equiv φ
  have hVrank : Group.rank V = 9 := (Group.rank_congr φ).symm.trans hrank
  have hexp := abelianization_sq_eq_one_of_normalGenerationGap (G := V) hV (fun N hN hproper => by
    let : N.Normal := hN
    by_contra! hnine
    have hten := ten_le_rank_of_nine_le_normalGenerationNumber_of_card_eq_thirtyTwo
      V hV (Nat.card_fin 32) N hproper (hVrank ▸ hnine)
    omega)
  rw [Nat.card_congr φ.abelianizationCongr.toEquiv,card_abelianization_of_sq_eq_one hV hexp,hVrank]
  decide

end Erdos1162.BinaryNormalF

namespace Erdos1162.CyclicBlockCoordinates

open BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} [IsPretransitive U X]
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]

theorem rank_nine_rank_six_top_normalF_of_actual_card_budgets
    (hU : IsPGroup 2 U) (hCard : Nat.card X = 32)
    (hrank : Group.rank U = 9) (hTop : Group.rank F.blockPerm.range = 6)
    (d w t : ℕ) (hd : d ≤ 4)
    (hbound : ∀ (A : Subgroup U) [A.Normal], A ≤ F.blockKernel → normalGenerationNumber A ≤ d)
    (N : Subgroup U) [N.Normal] (hN : N ≤ commutator U)
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y=y*x)
    (hW : Nat.card (F.blockKernel.map (QuotientGroup.mk' N)) ≤ 2^w)
    (hjoint : ∀ (M : Subgroup F.blockPerm.range) [M.Normal], M = N.map F.blockPerm.rangeRestrict →
      Nat.card (commutator (F.blockPerm.range ⧸ M))*Nat.card (Subgroup.center (F.blockPerm.range ⧸ M)) ≤ 2^t)
    (hcost : d+w+t ≤ 3+16) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8 := by
  let beta := F.blockPerm.rangeRestrict
  have hbeta := F.blockPerm.rangeRestrict_surjective
  have hbker : beta.ker = F.blockKernel := F.blockPerm.ker_rangeRestrict
  let : IsMulCommutative beta.ker := by
    rw [hbker]
    exact ⟨⟨fun a b => F.displacementVector_injective (by rw [map_mul,map_mul,mul_comm])⟩⟩
  let M := N.map beta
  let : M.Normal := Subgroup.Normal.map inferInstance beta hbeta
  let f := binaryRetainedTopMap beta N
  have hf := binaryRetainedTopMap_surjective beta hbeta N
  have hker := binaryRetainedTopMap_ker beta N
  have hM : M ≤ commutator F.blockPerm.range := by
    rw [←map_commutator_of_surjective hbeta]
    exact Subgroup.map_mono hN
  have hUab := card_abelianization_of_rank_eq_nine_of_card_eq_thirtyTwo U hU hCard hrank
  have hQab := (abelianization_card_eq_of_quotient_le_commutator N hN).trans hUab
  have hTab := degreeSixteen_rank_six_abelianization_card F.blockPerm.range
    (hU.of_surjective beta hbeta) hTop
  have hBab := (abelianization_card_eq_of_quotient_le_commutator M hM).trans hTab
  have hpow (k : beta.ker) : (k : U)^2 = 1 :=
    congrArg Subtype.val (F.bits_square_eq_one ⟨k.val,hbker ▸ k.property⟩)
  have hbound' (A : Subgroup U) [A.Normal] (hA : A ≤ beta.ker) : normalGenerationNumber A ≤ d :=
    hbound A (hbker ▸ hA)
  have hCenter := binary_quotient_center_le_256_of_rank_six_top F.blockPerm.range hU beta hbeta
    hpow hUab hTop (fun A _ hA => (hbound' A hA).trans hd) N hN hnonab
  have hCardW : Nat.card f.ker ≤ 2^w := by
    change Nat.card (binaryRetainedTopMap beta N).ker ≤ 2^w
    rw [hker,hbker]
    exact hW
  obtain ⟨V,hV,hC,hZ⟩ := quotientLogBound_of_abelianization_card beta
    (fun g hg => hpow ⟨g,hg⟩) N f hf hker (k := 3) (r := 6) hQab hBab
    (fun A hA hK => @hbound' A hA hK) hCardW (hjoint M rfl) hcost hCenter
  exact ⟨V,hV,by simpa only [one_mul] using hC,hZ⟩

end Erdos1162.CyclicBlockCoordinates
end M439

section M463
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

theorem quotient_center_card_le_256_of_rank_six_top
    {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (hU : IsPGroup 2 U) (hrank : Group.rank F.blockPerm.range = 6) (N : Subgroup U) [N.Normal]
    (hnonab : ¬ IsMulCommutative (U ⧸ N)) : Nat.card (Subgroup.center (U ⧸ N)) ≤ 256 := by
  let beta := F.blockPerm.rangeRestrict
  have hker : beta.ker = F.blockKernel := MonoidHom.ker_rangeRestrict _
  have hsq : ¬ ∀ g : U, (F.blockPerm g)^2 = 1 := by
    intro hall
    have hTopSq (g : F.blockPerm.range) : g^2 = 1 := by
      obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
      exact Subtype.ext (hall u)
    obtain ⟨_,e,_⟩ := elementaryBinary_action_chart (0 : Fin 16) 4 (by simp) hTopSq
    have hCard : Nat.card F.blockPerm.range = 16 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
        Nat.card_fin, Nat.card_zmod]
      rfl
    have hAb := BinaryNormalF.degreeSixteen_rank_six_abelianization_card F.blockPerm.range
      (hU.of_surjective beta F.blockPerm.rangeRestrict_surjective) hrank
    have hDvd := (commutator F.blockPerm.range).index_dvd_card
    change Nat.card (Group.Abelianization F.blockPerm.range) ∣ Nat.card F.blockPerm.range at hDvd
    rw [hAb,hCard] at hDvd
    exact (by decide : ¬ 64 ∣ 16) hDvd
  have hComm : IsMulCommutative F.blockKernel := IsMulCommutative.of_comm fun a b =>
    F.displacementVector_injective (by rw [map_mul,map_mul,mul_comm])
  let : IsMulCommutative beta.ker := hker.symm ▸ hComm
  refine BinaryNormalF.binary_quotient_center_le_256_of_rank_six_top_containment
    F.blockPerm.range hU beta F.blockPerm.rangeRestrict_surjective ?_ hrank ?_ ?_ N hnonab
  · intro b
    exact congrArg Subtype.val (F.bits_square_eq_one ⟨b.val,hker ▸ b.property⟩)
  · intro A _ hA
    rw [hker] at hA
    simpa only [Nat.card_fin] using F.normalGenerationNumber_le_card_div_four hU inferInstance hsq hA
  · intro C _ hIndex hFour hMixed
    rw [hker] at hFour hMixed ⊢
    exact (F.kernel_le_and_index_two_of_rank_six_axis_four (by simp) hU hrank.ge C hFour hIndex hMixed).1

end Erdos1162.CyclicBlockCoordinates
end M463

section M561
namespace Erdos1162

open Equiv MulAction BinaryPermutationGeneration
open AlgebraicNormalForm (shear_apply mem_digitSet)

local instance : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩

theorem CyclicBlockCoordinates.generated_le_seven_of_rank_six_sixteen_top
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]
    (hU : IsPGroup 2 U) (h16 : Nat.card I = 16) (hTopRank : 6 ≤ Group.rank F.blockPerm.range)
    (K : Subgroup U) [K.Normal] (hK : K ≤ F.blockKernel) (hRank : 3 ≤ normalGenerationNumber K)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 7 := by
  classical
  by_cases hsmall : ∀ W : Submodule (ZMod 2) (I → ZMod 2),
      Stable F.blockPerm.range W → Generated F.blockPerm.range W 3
  · exact Generated.mono hM (by decide +kernel : 2 * 3 ≤ 7) (F.generated_of_top_width M hM 3 hsmall)
  · push Not at hsmall
    obtain ⟨W, hW, hwide⟩ := hsmall
    have hTop := hU.of_surjective _ F.blockPerm.rangeRestrict_surjective
    obtain ⟨E, hzero, hcases⟩ := exists_inner_width_four_zero_frame F.blockPerm.range hTop h16 hTopRank W hW hwide
    obtain ⟨e, htranslations, hextra⟩ := F.exists_common_flip_and_extra_of_inner_width_four E hzero hcases
    exact F.generated_seven_of_kernel_normalGen_ge_three e htranslations
      (by simpa only [shear_apply, mem_digitSet, show (3 : Fin 4).val = 3 by decide +kernel]
        using hextra) K hK hRank M hM

theorem binary_degreeThirtyTwo_normalWidth_nine : BinaryDegreeThirtyTwoNormalWidth 9 7 := by
  apply binary_degreeThirtyTwo_normalWidth_nine_of_rank_six_top_width
  intro X I _ _ U F _ hU h16 hTopRank K _ hK hRank M hM
  exact F.generated_le_seven_of_rank_six_sixteen_top hU h16 hTopRank.ge K hK hRank.ge M hM

end Erdos1162
end M561

section M564
namespace Erdos1162

open Equiv MulAction BinaryPermutationGeneration
open AlgebraicNormalForm (shear_apply mem_digitSet)

local instance : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩

theorem CyclicBlockCoordinates.generated_le_six_of_rank_six_sixteen_top
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]
    (hU : IsPGroup 2 U) (h16 : Nat.card I = 16) (hTopRank : 6 ≤ Group.rank F.blockPerm.range)
    (K : Subgroup U) [K.Normal] (hK : K ≤ F.blockKernel) (hRank : 4 ≤ normalGenerationNumber K)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  classical
  by_cases hsmall : ∀ W : Submodule (ZMod 2) (I → ZMod 2),
      Stable F.blockPerm.range W → Generated F.blockPerm.range W 3
  · exact F.generated_of_top_width M hM 3 hsmall
  · push Not at hsmall
    obtain ⟨W, hW, hwide⟩ := hsmall
    have hTop := hU.of_surjective _ F.blockPerm.rangeRestrict_surjective
    obtain ⟨E, hzero, hcases⟩ := exists_inner_width_four_zero_frame F.blockPerm.range hTop h16 hTopRank W hW hwide
    obtain ⟨e, htranslations, hextra⟩ := F.exists_common_flip_and_extra_of_inner_width_four E hzero hcases
    exact F.generated_le_six_of_rank_four_common_top e htranslations
      (by simpa only [shear_apply, mem_digitSet, show (3 : Fin 4).val = 3 by decide +kernel]
        using hextra) K hK hRank M hM

theorem binary_degreeThirtyTwo_normalWidth_ten : BinaryDegreeThirtyTwoNormalWidth 10 6 := by
  apply binary_degreeThirtyTwo_normalWidth_ten_of_rank_six_top_width
  intro X I _ _ U F _ hU h16 hTopRank K _ hK hRank M hM
  exact F.generated_le_six_of_rank_six_sixteen_top hU h16 hTopRank.ge K hK hRank.ge M hM

end Erdos1162
end M564

section M864
open Equiv Filter
open scoped BigOperators Topology

namespace Erdos1162

theorem subgroupCountingAsymptotic_of_parity_forward_bounds
    (heven : EvenRemainderHasPolynomialForwardBounds)
    (hodd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Odd n →
      subgroupFamilyRatio n (fun H =>
        H ∉ Set.range (configurationRealization n) ∧ ¬negligibleSubgroupCases n H) ≤
        C/((n+1:ℕ):ℝ)^2 * (1+∑ m ∈ Finset.range (n+1), subgroupFamilyRatio m (fun _ => True))) :
    SubgroupCountingAsymptotic := by
  obtain ⟨A,hA,he⟩ := heven 2
  obtain ⟨B,hB,ho⟩ := hodd
  let c (n : ℕ) := (A+B)/((n+1:ℕ):ℝ)^2
  have hc (n : ℕ) : 0 ≤ c n := div_nonneg (add_nonneg hA hB) (by positivity)
  have hdeg : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  apply subgroupCountingAsymptotic_iff_remaining.mpr
  refine remainingSubgroupsNegligible_of_weighted_recurrence (scalar := c) (kernel := fun n _ => c n)
    (Eventually.of_forall fun n _ _ => hc n) ?_ ?_ ?_
  · filter_upwards [he,ho] with n he ho
    let a (m : ℕ) := subgroupFamilyRatio m (fun _ => True)
    have hsum : 0 ≤ 1+∑ m ∈ Finset.range (n+1), a m := add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => familyRatio_nonneg m _)
    rw [← Finset.mul_sum, ← mul_one_add]
    rcases Nat.even_or_odd n with hn | hn
    · have hm := familyRatio_mono n
        (P := fun H => H ∉ Set.range (configurationRealization n) ∧ ¬negligibleSubgroupCases n H)
        (Q := fun H => H ∉ Set.range (configurationEmbedding n)) (fun H h hH => by
          obtain ⟨x,rfl⟩ := hH
          exact h.1 ⟨x.val,(configurationEmbedding_eq_realization n x).symm⟩)
      exact (hm.trans (he hn)).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity)) hsum)
    · exact (ho hn).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity)) hsum)
  · exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hdeg)
  · have hs (n : ℕ) : (∑ _ ∈ Finset.range (n+1), c n) = (A+B)/((n+1:ℕ):ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp [c]
      field_simp
    have hlim : Tendsto (fun n : ℕ => (A+B)/((n+1:ℕ):ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hdeg
    simpa only [hs] using hlim

theorem exists_bounded_even_inputs_for_subgroupCountingAsymptotic
    (hodd : EvenRemainderHasPolynomialForwardBounds →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Odd n →
        subgroupFamilyRatio n (fun H =>
          H ∉ Set.range (configurationRealization n) ∧ ¬negligibleSubgroupCases n H) ≤
          C/((n+1:ℕ):ℝ)^2 * (1+∑ m ∈ Finset.range (n+1), subgroupFamilyRatio m (fun _ => True))) :
    ∃ W : ℕ,
      (EvenFamilyPolynomialForwardBound (fun _ H => HasOrbitCutoff W H ∧ IsDirectNoncriticalBinary H ∧
        ¬ ∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicTransitiveOrbit w H) →
       EvenFamilyPolynomialForwardBound (fun n H => HasOrbitCutoff W H ∧ OutsideDirectEvenFrontier 5 n H ∧
        ¬ ∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicTransitiveOrbit w H) →
       SubgroupCountingAsymptotic) := by
  obtain ⟨W,hW⟩ := exists_even_noncanonical_orbitCutoff
  let P (n : ℕ) (H : Subgroup (Perm (Fin n))) :=
    ∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicTransitiveOrbit w H
  have hcyclic : EvenFamilyPolynomialForwardBound P := bounded_cyclic_transitive_orbit_even_polynomial W
  refine ⟨W,fun hbinary houtside => ?_⟩
  have heven : EvenRemainderHasPolynomialForwardBounds := by
    apply hW
    · apply (hbinary.union hcyclic).mono
      intro n _ H hH
      by_cases h : P n H
      · exact Or.inr h
      · exact Or.inl ⟨hH.1,hH.2,h⟩
    · apply (houtside.union hcyclic).mono
      intro n _ H hH
      by_cases h : P n H
      · exact Or.inr h
      · exact Or.inl ⟨hH.1,hH.2,h⟩
  exact subgroupCountingAsymptotic_of_parity_forward_bounds heven (hodd heven)

end Erdos1162
end M864

section M967
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

def HasNonbinaryNonalternatingOrbit {n : ℕ} (w : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (U : Subgroup (Perm (Fin w))) (u : Fin w ↪ Fin n),
    IsPretransitive U (Fin w) ∧ InducesLocalAction H u U ∧
      ¬ IsPGroup 2 U ∧ ¬ alternatingGroup (Fin w) ≤ U

private theorem label_nonbinary_orbit {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (x : Fin n) (hn : ¬ IsPGroup 2 (MulAction.toPermHom H (orbit H x)).range) :
    ∃ (U : Subgroup (Perm (Fin (Nat.card (orbit H x)))))
      (u : Fin (Nat.card (orbit H x)) ↪ Fin n),
      IsPretransitive U (Fin (Nat.card (orbit H x))) ∧ InducesLocalAction H u U ∧ ¬ IsPGroup 2 U := by
  let e := Finite.equivFin (orbit H x)
  let ρ := MulAction.toPermHom H (orbit H x)
  let V := numberedGroup H e
  let f : ρ.range →* V := (e.permCongrHom.toMonoidHom.comp ρ.range.subtype).codRestrict _ (fun z => by
    obtain ⟨g,hg⟩ := z.property
    exact ⟨g,congrArg e.permCongrHom hg⟩)
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (e.permCongrHom.injective (congrArg Subtype.val h))
  exact ⟨V,_,inferInstance,
    induced_labelled_actual_orbit H x e,fun h => hn (h.of_injective f hf)⟩

private theorem marked_nonbinary_orbit_of_factor {n W : ℕ} (H : Subgroup (Perm (Fin n)))
    (hW : HasOrbitCutoff W H) (halt : ¬ HasDirectNaturalAlternatingOrbit 5 n H)
    (o : orbitRel.Quotient H (Fin n)) (h5 : 5 ≤ Nat.card o.orbit)
    (hn : ¬ IsPGroup 2 (transitiveConstituent H o)) :
    ∃ w : ℕ, 5 ≤ w ∧ w < W ∧ HasNonbinaryNonalternatingOrbit w H := by
  revert o
  refine Quotient.ind fun x => ?_
  intro h5 hn
  obtain ⟨U,u,ht,hu,hU⟩ := label_nonbinary_orbit H x hn
  let w := Nat.card (orbit H x)
  have hwn : w ≤ n := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective
      (Subtype.val : orbit H x → Fin n) Subtype.val_injective
  refine ⟨w,h5,hW x,U,u,ht,hu,hU,?_⟩
  intro hAlt
  exact halt ⟨w,Finset.mem_Icc.mpr ⟨h5,hwn⟩,U,hAlt,u,hu⟩

theorem direct_outside_profile_has_marked_orbit {n W : ℕ} {H : Subgroup (Perm (Fin n))}
    (hW : HasOrbitCutoff W H) (hmarker : ¬ FitsDirectMarkerProfile H)
    (hpacket : ¬ HasDirectMixedPacketOrbits H) (halt : ¬ HasDirectNaturalAlternatingOrbit 5 n H) :
    HasNaturalSymmetricFourAction H ∨
      ∃ w : ℕ, 5 ≤ w ∧ w < W ∧ HasNonbinaryNonalternatingOrbit w H := by
  classical
  have hcover : ¬ DirectPacketRecognition.Covered H := fun h =>
    (DirectPacketRecognition.fits_or_hasMixedPacketOrbits H h).elim hmarker hpacket
  obtain ⟨o,ho⟩ := not_forall.mp hcover
  by_cases hs : Nat.card o.orbit ≤ 4
  · left
    rcases small_orbit_factor_classification H o hs with hb | hm | hc | ha | hS
    · exact (ho (Or.inl hb)).elim
    · exact (ho (Or.inr (Or.inl hm))).elim
    · exact (ho (Or.inr (Or.inr (Or.inl hc)))).elim
    · exact (ho (Or.inr (Or.inr (Or.inr ha)))).elim
    · obtain ⟨u,_,hu⟩ := hS
      exact ⟨u,hu⟩
  · exact Or.inr (marked_nonbinary_orbit_of_factor H hW halt o (by omega) (fun h => ho (Or.inl h)))

theorem outside_direct_even_frontier_has_marked_orbit {n W : ℕ} {H : Subgroup (Perm (Fin n))}
    (hW : HasOrbitCutoff W H) (houtside : OutsideDirectEvenFrontier 5 n H) :
    HasNaturalSymmetricFourAction H ∨
      ∃ w : ℕ, 5 ≤ w ∧ w < W ∧ HasNonbinaryNonalternatingOrbit w H := by
  obtain ⟨_,_,hmarker,_,hpacket,halt⟩ := houtside
  exact direct_outside_profile_has_marked_orbit hW hmarker hpacket halt

theorem outside_direct_even_frontier_bounded_partition {n W : ℕ} {H : Subgroup (Perm (Fin n))}
    (hW : HasOrbitCutoff W H) (houtside : OutsideDirectEvenFrontier 5 n H)
    (hstrict : ¬ HasBoundedSemisimpleCoverAction W H)
    (hprim : ¬ HasBoundedNonabelianPrimitiveAction W H)
    (hblock : ¬ HasBoundedNonabelianMinimalBlockAction W H)
    (hex : ∀ {w : ℕ} (U : Subgroup (Perm (Fin w))) (u : Fin w ↪ Fin n)
      (ht : IsPretransitive U (Fin w)),
      letI := ht
      12 ≤ w → w < W → InducesLocalAction H u U → ¬ IsPGroup 2 U →
        ¬ alternatingGroup (Fin w) ≤ U → QuartetResidualLocalExclusions U) :
    HasNaturalSymmetricFourAction H ∨
      (∃ w ∈ Finset.Icc 5 11, HasNonbinaryNonalternatingOrbit w H) ∨
        HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H := by
  rcases outside_direct_even_frontier_has_marked_orbit hW houtside with hS | ⟨w,h5,hw,hU⟩
  · exact Or.inl hS
  · apply Or.inr
    by_cases hsmall : w ≤ 11
    · exact Or.inl ⟨w,Finset.mem_Icc.mpr ⟨h5,hsmall⟩,hU⟩
    · apply Or.inr
      obtain ⟨U,u,ht,hu,hn,ha⟩ := hU
      let := ht
      have h12 : 12 ≤ w := by omega
      exact has_residual_quartet_orbit_of_marked_action u hu hW h12 hstrict hprim hblock
        (hex U u ht h12 hw hu hn ha)

private theorem even_bound_of_all_parities
    {P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop}
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P n) ≤ K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
        ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) :
    EvenFamilyPolynomialForwardBound P := by
  obtain ⟨K,hK,hrow⟩ := h
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hK (by norm_num)
    (hrow.mono fun _ h _ => h)

theorem bounded_outside_even_frontier_of_small_rows_and_quartet_exclusions (W : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2))
    (hsmall : EvenFamilyPolynomialForwardBound (fun _ H => HasOrbitCutoff W H ∧
      (∃ w ∈ Finset.Icc 8 10, HasNonbinaryNonalternatingOrbit w H) ∧
      ¬ HasShortAxisEight H ∧ ¬ HasBoundedTwoLabelComparator W H))
    (hex : ∀ (n : ℕ) (H : Subgroup (Perm (Fin n))), HasOrbitCutoff W H → OutsideDirectEvenFrontier 5 n H →
      ¬ HasBoundedSemisimpleCoverAction W H → ¬ HasBoundedNonabelianPrimitiveAction W H →
      ¬ HasBoundedNonabelianMinimalBlockAction W H → ¬ HasNaturalSymmetricFourAction H →
      ¬ (∃ w ∈ Finset.Icc 5 11, HasNonbinaryNonalternatingOrbit w H) →
      ∀ {w : ℕ} (U : Subgroup (Perm (Fin w))) (u : Fin w ↪ Fin n) (ht : IsPretransitive U (Fin w)),
        letI := ht
        12 ≤ w → w < W → InducesLocalAction H u U → ¬ IsPGroup 2 U →
          ¬ alternatingGroup (Fin w) ≤ U → QuartetResidualLocalExclusions U) :
    EvenFamilyPolynomialForwardBound (fun n H => HasOrbitCutoff W H ∧ OutsideDirectEvenFrontier 5 n H) := by
  have hstrict := even_bound_of_all_parities (bounded_semisimple_cover_forward_row W hcoarse)
  have hblock := even_bound_of_all_parities (bounded_nonabelian_minimal_block_forward_row W hcoarse)
  have hquartet := even_bound_of_all_parities (residual_quartet_recurrence hcoarse)
  have hS4 := evenPolynomialBound_orbitCutoff_naturalSymmetricFour W
  let T := ↥({5,6,7,11} : Finset ℕ)
  let P (w : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := HasTransitiveOrbit w.val H
  have hknown (w : T) : EvenFamilyPolynomialForwardBound (P w) := by
    have hm := w.property
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · simpa only [P,h] using transitive_five_even_polynomial hcoarse
    · simpa only [P,h] using transitive_six_even_polynomial
    · simpa only [P,h] using even_bound_of_all_parities (transitive_seven_forward_row hcoarse)
    · simpa only [P,h] using even_bound_of_all_parities (transitive_eleven_forward_row hcoarse)
  have hsmallCount : EvenFamilyPolynomialForwardBound (fun _ H => HasOrbitCutoff W H ∧
      ∃ w ∈ Finset.Icc 8 10, HasNonbinaryNonalternatingOrbit w H) := by
    apply ((degree_eight_short_axis_even_polynomial.union
      (even_bounded_two_label_comparator_polynomial W)).union hsmall).mono
    intro n _ H hH
    by_cases hs : HasShortAxisEight H
    · exact Or.inl (Or.inl hs)
    by_cases hc : HasBoundedTwoLabelComparator W H
    · exact Or.inl (Or.inr hc)
    · exact Or.inr ⟨hH.1,hH.2,hs,hc⟩
  have hsmallAll : EvenFamilyPolynomialForwardBound (fun _ H => HasOrbitCutoff W H ∧
      ∃ w ∈ Finset.Icc 5 11, HasNonbinaryNonalternatingOrbit w H) := by
    apply ((even_family_polynomial_exists_finite P hknown).union hsmallCount).mono
    rintro n _ H ⟨hW,w,hw,hU⟩
    by_cases hs : w ∈ Finset.Icc 8 10
    · exact Or.inr ⟨hW,w,hs,hU⟩
    · have hmenu : w ∈ ({5,6,7,11} : Finset ℕ) := by
        simp only [Finset.mem_Icc] at hw hs
        simp only [Finset.mem_insert,Finset.mem_singleton]
        omega
      obtain ⟨U,u,ht,hu,_,_⟩ := hU
      exact Or.inl ⟨⟨w,hmenu⟩,U,ht,u,hu⟩
  have hprim : EvenFamilyPolynomialForwardBound (fun _ H => HasBoundedNonabelianPrimitiveAction W H) := by
    intro k
    obtain ⟨K,hK,hrow⟩ := bounded_nonabelian_primitive_even_forward_row W k
    refine ⟨K,hK,hrow.mono fun n hn he => (hn he).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold evenForwardSum
    rw [Finset.sum_range_succ]
    linarith [familyRatio_nonneg n (fun _ => True)]
  apply (hstrict.union (hprim.union (hblock.union (hS4.union (hsmallAll.union hquartet))))).mono
  intro n _ H hH
  obtain ⟨hW,houtside⟩ := hH
  by_cases hstrict' : HasBoundedSemisimpleCoverAction W H
  · exact Or.inl hstrict'
  apply Or.inr
  by_cases hprim' : HasBoundedNonabelianPrimitiveAction W H
  · exact Or.inl hprim'
  apply Or.inr
  by_cases hblock' : HasBoundedNonabelianMinimalBlockAction W H
  · exact Or.inl hblock'
  apply Or.inr
  by_cases hS : HasNaturalSymmetricFourAction H
  · exact Or.inl ⟨hW,hS⟩
  apply Or.inr
  by_cases hsm : ∃ w ∈ Finset.Icc 5 11, HasNonbinaryNonalternatingOrbit w H
  · exact Or.inl ⟨hW,hsm⟩
  apply Or.inr
  exact ((outside_direct_even_frontier_bounded_partition hW houtside hstrict' hprim' hblock'
    (hex n H hW houtside hstrict' hprim' hblock' hS hsm)).resolve_left hS).resolve_left hsm

end Erdos1162
end M967

section M1043
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

private theorem prime_transitive_polynomial_of_normal_cycle {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hcycle : ∀ (U : Subgroup (Perm (Fin p))) (P : Subgroup U) [P.Normal], Nat.card P = p →
      EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
        (EvenRemainderHasPolynomialForwardBounds →
          OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U))) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit p H) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit p H)) := by
  let T := {U : Subgroup (Perm (Fin p)) // IsPretransitive U (Fin p)}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hrow (t : T) : EvenFamilyPolynomialForwardBound (P t) ∧
      (EvenRemainderHasPolynomialForwardBounds → OddFamilyPolynomialForwardBound (P t)) := by
    let := t.property
    rcases prime_degree_normal_cycle_or_strict_cover hp h5 t.val with hN | hC
    · obtain ⟨N,hN,hcard⟩ := hN
      let := hN
      exact hcycle t.val N hcard
    · obtain ⟨v,hv,C,D,d,h⟩ := hasTwoLabelComparator_of_odd_strict_cover hpOdd t.val hC
      exact ⟨even_short_comparator_polynomial (by omega) _ C h,
        fun _ => odd_short_comparator_polynomial hv _ C h⟩
  have hmark (n : ℕ) (H : Subgroup (Perm (Fin n))) (h : HasTransitiveOrbit p H) : ∃ t : T, P t n H := by
    obtain ⟨U,hU,u,hu⟩ := h
    exact ⟨⟨U,hU⟩,u,hu⟩
  exact ⟨(even_family_polynomial_exists_finite P (fun t => (hrow t).1)).mono (fun n _ => hmark n),
    fun heven => (odd_family_polynomial_exists_finite P (fun t => (hrow t).2 heven)).mono
      (fun n _ => hmark n)⟩

theorem transitive_five_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 5 H) ∧
      (EvenRemainderHasPolynomialForwardBounds → OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 5 H)) :=
  prime_transitive_polynomial_of_normal_cycle (by decide) (by decide) normal_five_cycle_local_action_polynomial

theorem transitive_seven_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 7 H) ∧
      (EvenRemainderHasPolynomialForwardBounds → OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 7 H)) := by
  apply prime_transitive_polynomial_of_normal_cycle (by decide) (by decide)
  intro U P _ hcard
  obtain ⟨V,D,hV⟩ := normal_cycle_seven_quotient_comparison U P hcard
  obtain ⟨K,hK,h⟩ := seven_additive_quotient_comparison_forward_row U V D hV
  exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average hK
    (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h),
    fun _ => exponential_average_odd_polynomial hK
      (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h)⟩

private theorem normal_prime_cycle_short_polynomial {p v : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpow : p ≤ 2^(p/2)) (hv : v+2 ≤ p)
    (f : (ZMod p)ˣ →* Perm (Fin v)) (hf : Function.Injective f)
    (U : Subgroup (Perm (Fin p))) (P : Subgroup U) [P.Normal] (hP : Nat.card P = p) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨j,hj⟩ := normal_prime_cycle_quotient_units_embedding hp U P hP
  let g := f.comp j
  let V := g.range
  have hg : Function.Injective g := hf.comp hj
  let D := Nat.card (U ≃* U)+1
  have hweight (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (D:ℝ)*(2:ℝ)^((1/2:ℝ)*b) + Nat.card (OrbitQuotientMap J V) := by
    let π := QuotientGroup.mk' P
    have hπ : Function.Surjective π := QuotientGroup.mk'_surjective P
    have hker (N : Subgroup U) (hN : N.Normal) (hne : N ≠ ⊥) : π.ker ≤ N := by
      rw [QuotientGroup.ker_mk' P]
      exact normal_prime_cycle_le_nontrivial_normal hp U P hP N hN hne
    have hsplit := card_orbitQuotientMap_le_of_ker_le J π hπ hker
    rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hg)] at hsplit
    have hcount := hsplit.trans
      (Nat.add_le_add_left (normal_prime_cycle_epimorphisms_le hp U P hP J)
        (Nat.card (OrbitQuotientMap J V)))
    rw [add_comm]
    refine (show _ ≤ (Nat.card (OrbitQuotientMap J V):ℝ)+(D:ℝ)*(p^(b/p):ℝ) by
      exact_mod_cast hcount).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (prime_power_floor_le_half hpow) (Nat.cast_nonneg D))
  have hp' : (3:ℝ) ≤ ((p/2:ℕ):ℝ) := by exact_mod_cast (show 3 ≤ p/2 by omega)
  obtain ⟨K,hK,h⟩ := additive_short_orbit_comparison_forward_row hv U V (D:ℝ) (1/2)
    (by positivity) (by norm_num) (by linarith) hweight
  exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average hK
    (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h),
    exponential_average_odd_polynomial hK (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h)⟩

theorem transitive_eleven_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 11 H) ∧
      (EvenRemainderHasPolynomialForwardBounds → OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 11 H)) := by
  have hp : Nat.Prime 11 := by decide
  obtain ⟨f,hf⟩ := prime_unit_action_of_coprime_factors (a := 2) (b := 5) hp (by decide) (by decide)
  apply prime_transitive_polynomial_of_normal_cycle hp (by decide)
  intro U P _ hP
  obtain ⟨heven,hodd⟩ := normal_prime_cycle_short_polynomial hp (by decide) (by decide) (by decide) f hf U P hP
  exact ⟨heven,fun _ => hodd⟩

end Erdos1162
end M1043

section M1051
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

def HasOriginalTenPairBlock (U : Subgroup (Perm (Fin 10))) : Prop :=
  ∃ (_ht : IsPretransitive U (Fin 10)) (x : Fin 10) (B : Set (Fin 10)),
    IsMinimalBlock U x B ∧ Nat.card B = 2

def HasOriginalTenFiveBlock (U : Subgroup (Perm (Fin 10))) : Prop :=
  ∃ (_ht : IsPretransitive U (Fin 10)) (x : Fin 10) (B : Set (Fin 10)),
    IsMinimalBlock U x B ∧ Nat.card B = 5 ∧ Nat.card (blockSystem U B) = 2

theorem transitive_ten_actual_block_partition (U : Subgroup (Perm (Fin 10)))
    [IsPretransitive U (Fin 10)] :
    IsPreprimitive U (Fin 10) ∨ HasOriginalTenPairBlock U ∨ HasOriginalTenFiveBlock U := by
  by_cases hU : IsPreprimitive U (Fin 10)
  · exact Or.inl hU
  let x : Fin 10 := 0
  obtain ⟨B,hB⟩ := exists_isMinimalBlock hU x
  have hf := hB.two_le_card
  have ht := hB.two_le_card_blockSystem
  have hprod : Nat.card B * Nat.card (blockSystem U B) = 10 := by
    simpa only [Nat.card_fin] using hB.card_mul_card_blockSystem
  have hd : Nat.card B ∣ 10 := ⟨Nat.card (blockSystem U B),hprod.symm⟩
  have hm := Nat.le_of_dvd (by decide : 0 < 10) hd
  have hcases : Nat.card B = 2 ∨
      (Nat.card B = 5 ∧ Nat.card (blockSystem U B) = 2) := by
    interval_cases Nat.card B <;> omega
  exact Or.inr (hcases.imp (fun h => ⟨inferInstance,x,B,hB,h⟩)
    (fun h => ⟨inferInstance,x,B,hB,h⟩))

theorem original_ten_five_block_comparator_or_normal_cycle (U : Subgroup (Perm (Fin 10)))
    [IsPretransitive U (Fin 10)] {x : Fin 10} {B : Set (Fin 10)} (hB : IsMinimalBlock U x B)
    (hF : Nat.card B = 5) :
    HasTwoLabelComparator U ∨
      ∃ P : Subgroup (inducedGroup (stabilizer U B) B), P.Normal ∧ Nat.card P = 5 := by
  let D := inducedGroup (stabilizer U B) B
  let hP := hB.isPreprimitive_inducedGroup
  let : IsPreprimitive D B := hP
  let y : B := ⟨x,hB.mem⟩
  have hdiv : 5 ∣ Nat.card D := by
    have h := (stabilizer D y).index_dvd_card
    rwa [index_stabilizer_of_transitive,hF] at h
  let : Nontrivial D := Finite.one_lt_card_iff_nontrivial.mp
    ((by decide : 1 < 5).trans_le (Nat.le_of_dvd Nat.card_pos hdiv))
  obtain ⟨S,hSn,hS,hmin⟩ := exists_nontrivial_minimal_normal_subgroup D
  let := hSn
  by_cases hcomm : IsMulCommutative S
  · let := hcomm
    exact Or.inr ⟨S,hSn,(Nat.card_congr (primitive_commutative_normal_eval_equiv hP y S hS)).trans hF⟩
  · let T := hB.canonicalLabelling
    have he : T.blockMap ⁻¹' {T.baseLabel} = B := T.baseBlock_eq_preimage.symm
    have hcomp := hasTwoLabelComparator_of_nonaffine_original_block (v := 8)
      U T.blockMap T.blockMap.map_smul T.baseLabel (he.symm ▸ hB.two_le_card)
      hB.two_le_card_blockSystem
    rw [he] at hcomp
    exact Or.inl (hcomp S hP hmin hcomm)

theorem ten_two_label_comparator_polynomial (U : Subgroup (Perm (Fin 10)))
    (h : HasTwoLabelComparator U) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨v,hv,C,D,d,hcomp⟩ := h
  exact ⟨even_short_comparator_polynomial (by omega) U C hcomp,
    odd_short_comparator_polynomial hv U C hcomp⟩

end Erdos1162
end M1051

section M1064
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

private local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

section FourPointAction

variable {K : Type*} [Group K] [Finite K] [MulAction K (Fin 4)] [FaithfulSMul K (Fin 4)]

private theorem four_point_sylow_three_card_le : Nat.card (Sylow 3 K) ≤ 4 := by
  let f := MulAction.toPermHom K (Fin 4)
  have hf : Function.Injective f := MulAction.toPerm_injective
  have hd₀ : Nat.card K ∣ 24 := by
    rw [Nat.card_congr (MonoidHom.ofInjective hf).toEquiv]
    have hd := f.range.card_subgroup_dvd_card
    rw [Nat.card_perm, Nat.card_fin] at hd
    exact hd
  let P : Sylow 3 K := Classical.choice inferInstance
  have hd : Nat.card (Sylow 3 K) ∣ 24 := P.card_dvd_index.trans (P.toSubgroup.index_dvd_card.trans hd₀)
  have hn := Nat.le_of_dvd (by decide : 0 < 24) hd
  have hm := card_sylow_modEq_one 3 K
  interval_cases h : Nat.card (Sylow 3 K) <;> norm_num [h, Nat.ModEq] at *

private theorem four_point_sylow_three_fixed_card (h₃ : 3 ∣ Nat.card K) (P : Sylow 3 K) :
    Nat.card (MulAction.fixedPoints P (Fin 4)) = 1 := by
  have hd := P.dvd_card_of_dvd_card h₃
  obtain ⟨t, ht⟩ : ∃ t : P, t ≠ 1 := by
    by_contra! hall
    let : Unique P := ⟨⟨1⟩, hall⟩
    simp at hd
  obtain ⟨x, hx⟩ : ∃ x : Fin 4, x ∉ MulAction.fixedPoints P (Fin 4) := by
    by_contra! h
    apply ht
    apply Subtype.ext
    apply eq_of_smul_eq_smul (α := Fin 4)
    intro x
    have hfix : ∀ g : P, g • x = x := h x
    change t.val • x = (1 : K) • x
    rw [one_smul]
    exact hfix t
  have hlt : Nat.card (MulAction.fixedPoints P (Fin 4)) < 4 := by
    simpa only [Nat.card_fin] using Finite.card_subtype_lt hx
  have hm := P.isPGroup'.card_modEq_card_fixedPoints (Fin 4)
  simp only [Nat.card_fin, Nat.ModEq] at hm
  omega

omit [Finite K] [FaithfulSMul K (Fin 4)] in
private theorem smul_fixed_point_sylow_three (g : K) (P : Sylow 3 K) {x : Fin 4}
    (hx : x ∈ MulAction.fixedPoints P (Fin 4)) :
    g • x ∈ MulAction.fixedPoints (g • P : Sylow 3 K) (Fin 4) := by
  intro h
  let t : K := h.val
  have hm : t ∈ (g • P : Sylow 3 K).toSubgroup := h.property
  rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hm
  obtain ⟨a, ha, he⟩ := hm
  change g * a * g⁻¹ = t at he
  have hax : a • x = x := (show ∀ p : P, p • x = x from hx) ⟨a, ha⟩
  change t • (g • x) = g • x
  rw [← he, mul_smul, mul_smul, inv_smul_smul, hax]

theorem faithful_four_point_sylow_three_action [IsPretransitive K (Fin 4)]
    (h₃ : 3 ∣ Nat.card K) : Nat.card (Sylow 3 K) = 4 ∧ FaithfulSMul K (Sylow 3 K) := by
  classical
  choose p hp using fun P : Sylow 3 K =>
    Nat.card_eq_one_iff_exists.mp (four_point_sylow_three_fixed_card h₃ P)
  have he (g : K) (P : Sylow 3 K) : (p (g • P)).val = g • (p P).val := by
    have h := hp (g • P) ⟨g • (p P).val, smul_fixed_point_sylow_three g P (p P).property⟩
    exact (congrArg Subtype.val h).symm
  let P₀ : Sylow 3 K := Classical.choice inferInstance
  have hs : Function.Surjective (fun P : Sylow 3 K => (p P).val) := by
    intro x
    obtain ⟨g, hg⟩ := exists_smul_eq K (p P₀).val x
    exact ⟨g • P₀, (he g P₀).trans hg⟩
  have h₄ : 4 ≤ Nat.card (Sylow 3 K) := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective _ hs
  refine ⟨le_antisymm four_point_sylow_three_card_le h₄, ⟨?_⟩⟩
  intro a b hab
  apply eq_of_smul_eq_smul (α := Fin 4)
  intro x
  obtain ⟨P, rfl⟩ := hs x
  rw [← he a P, ← he b P, hab P]

end FourPointAction

theorem graph_kernel_product_embedding {U : Type*} [Group U] [Finite U]
    (χ : U →* Perm (Fin 2)) [MulAction χ.ker (Fin 4)] [FaithfulSMul χ.ker (Fin 4)]
    [IsPretransitive χ.ker (Fin 4)] (h₃ : 3 ∣ Nat.card χ.ker) :
    ∃ f : U →* Perm (Fin 4) × Perm (Fin 2), Function.Injective f := by
  obtain ⟨hc, hf⟩ := faithful_four_point_sylow_three_action h₃
  let : FaithfulSMul χ.ker (Sylow 3 χ.ker) := hf
  let e : Sylow 3 χ.ker ≃ Fin 4 := Finite.equivFinOfCardEq hc
  let ρ : U →* Perm (Sylow 3 χ.ker) :=
    (MulAction.toPermHom (MulAut χ.ker) (Sylow 3 χ.ker)).comp MulAut.conjNormal
  let p : U →* Perm (Fin 4) := e.permCongrHom.toMonoidHom.comp ρ
  let f := p.prod χ
  refine ⟨f, f.ker_eq_bot_iff.mp ?_⟩
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  have he : (p g, χ g) = (1, 1) := hg
  have hker : g ∈ χ.ker := congrArg (fun z : Perm (Fin 4) × Perm (Fin 2) => z.2) he
  let k : χ.ker := ⟨g, hker⟩
  have hρ : ρ g = 1 := by
    have h := congrArg (fun z : Perm (Fin 4) × Perm (Fin 2) => z.1) he
    change e.permCongrHom (ρ g) = 1 at h
    exact e.permCongrHom.injective (h.trans (map_one e.permCongrHom).symm)
  have hk : k = 1 := by
    apply eq_of_smul_eq_smul (α := Sylow 3 χ.ker)
    intro P
    rw [one_smul, Sylow.smul_def, ← MulAut.conjNormal_val (h := k)]
    exact Equiv.congr_fun hρ P
  exact congrArg Subtype.val hk

def fourTwoProductAction : Perm (Fin 4) × Perm (Fin 2) →* Perm (Fin 6) :=
  (finSumFinEquiv (m := 4) (n := 2)).permCongrHom.toMonoidHom.comp
    (Perm.sumCongrHom (Fin 4) (Fin 2))

theorem fourTwoProductAction_injective : Function.Injective fourTwoProductAction :=
  (finSumFinEquiv (m := 4) (n := 2)).permCongrHom.injective.comp Perm.sumCongrHom_injective

section LiteralChart

variable (U : Subgroup (Perm (Fin 8))) (B : Set (Fin 8))

noncomputable def twoQuartetBlockExchange (hblocks : Nat.card (blockSystem U B) = 2) :
    U →* Perm (Fin 2) :=
  (Finite.equivFinOfCardEq hblocks).permCongrHom.toMonoidHom.comp (toPermHom U (blockSystem U B))

theorem twoQuartetBlockExchange_ker_eq_stabilizer (hblocks : Nat.card (blockSystem U B) = 2) :
    (twoQuartetBlockExchange U B hblocks).ker = stabilizer U B := by
  let e := Finite.equivFinOfCardEq hblocks
  have hfix : ∀ (p : Perm (Fin 2)) (i : Fin 2), p i = i → p = 1 := by decide +kernel
  ext g
  constructor
  · intro hg
    have h := congrArg (fun p : Perm (Fin 2) => p (e (blockSystem.baseBlock U B)))
      (MonoidHom.mem_ker.mp hg)
    apply mem_stabilizer_iff.mpr
    have hbase : g • blockSystem.baseBlock U B = blockSystem.baseBlock U B := by
      apply e.injective
      simpa [twoQuartetBlockExchange,e] using h
    exact congrArg Subtype.val hbase
  · intro hg
    apply MonoidHom.mem_ker.mpr
    apply hfix _ (e (blockSystem.baseBlock U B))
    have h : g • blockSystem.baseBlock U B = blockSystem.baseBlock U B :=
      Subtype.ext (mem_stabilizer_iff.mp hg)
    simpa [twoQuartetBlockExchange,e] using congrArg e h

noncomputable def twoQuartetGraphCoordinate
    (hsize : Nat.card B = 4) (hblocks : Nat.card (blockSystem U B) = 2) :
    (twoQuartetBlockExchange U B hblocks).ker →* Perm (Fin 4) :=
  (Finite.equivFinOfCardEq hsize).permCongrHom.toMonoidHom.comp
    ((MulAction.toPermHom (stabilizer U B) B).comp
      (Subgroup.inclusion (twoQuartetBlockExchange_ker_eq_stabilizer U B hblocks).le))

variable [IsPretransitive U (Fin 8)] {B} {x : Fin 8} (hB : IsMinimalBlock U x B)
include hB

theorem two_quartet_graph_has_faithful_six_label_action
    (hsize : Nat.card B = 4) (hblocks : Nat.card (blockSystem U B) = 2)
    (hfaith : Function.Injective (MulAction.toPermHom (stabilizer U B) B))
    (hthree : 3 ∣ Nat.card (inducedGroup (stabilizer U B) B)) :
    ∃ f : U →* Perm (Fin 6), Function.Injective f := by
  let χ := twoQuartetBlockExchange U B hblocks
  let p := twoQuartetGraphCoordinate U B hsize hblocks
  let e := Finite.equivFinOfCardEq hsize
  have hk : χ.ker = stabilizer U B :=
    twoQuartetBlockExchange_ker_eq_stabilizer U B hblocks
  have hp : Function.Injective p := e.permCongrHom.injective.comp
    (hfaith.comp (Subgroup.inclusion_injective hk.le))
  let : MulAction χ.ker (Fin 4) := MulAction.compHom (Fin 4) p
  let : FaithfulSMul χ.ker (Fin 4) := ⟨fun {a b} h => hp (Equiv.ext h)⟩
  let : IsPretransitive (stabilizer U B) B := isPretransitive_stabilizer_of_isBlock hB.isBlock
  let : IsPretransitive χ.ker (Fin 4) := by
    constructor
    intro i j
    obtain ⟨g,hg⟩ := exists_smul_eq (stabilizer U B) (e.symm i) (e.symm j)
    refine ⟨⟨g.val,hk.symm ▸ g.property⟩,?_⟩
    change e (g • e.symm i) = j
    rw [hg,e.apply_symm_apply]
  have h3 : 3 ∣ Nat.card χ.ker := by
    rw [hk]
    exact hthree.trans (Subgroup.card_dvd_of_surjective
      (f := toInducedGroup (stabilizer U B) B) toInducedGroup_surjective)
  obtain ⟨f,hf⟩ := graph_kernel_product_embedding χ h3
  exact ⟨fourTwoProductAction.comp f,fourTwoProductAction_injective.comp hf⟩

theorem two_quartet_graph_hasTwoLabelComparator
    (hsize : Nat.card B = 4) (hblocks : Nat.card (blockSystem U B) = 2)
    (hfaith : Function.Injective (MulAction.toPermHom (stabilizer U B) B))
    (hthree : 3 ∣ Nat.card (inducedGroup (stabilizer U B) B)) : HasTwoLabelComparator U := by
  obtain ⟨f,hf⟩ := two_quartet_graph_has_faithful_six_label_action U hB hsize hblocks hfaith hthree
  refine ⟨6,by decide,f.range,1,0,fun b J => ?_⟩
  simpa only [pow_zero,mul_one,one_mul] using
    (orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)).le

end LiteralChart

def HasGraphTwoQuartetLocalAction (U : Subgroup (Perm (Fin 8))) : Prop :=
  ∃ ht : IsPretransitive U (Fin 8), letI := ht
    ∃ (x : Fin 8) (B : Set (Fin 8)), IsMinimalBlock U x B ∧
      Nat.card B = 4 ∧ Nat.card (blockSystem U B) = 2 ∧ 3 ∣ Nat.card (inducedGroup (stabilizer U B) B) ∧
        Function.Injective (MulAction.toPermHom (stabilizer U B) B)

def HasGraphTwoQuartetOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, HasGraphTwoQuartetLocalAction U ∧ ∃ u, InducesLocalAction H u U

private theorem hasBoundedTwoLabelComparator_of_hasGraphTwoQuartetOrbit {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (h : HasGraphTwoQuartetOrbit H) :
    HasBoundedTwoLabelComparator 9 H := by
  obtain ⟨U,⟨ht,x,B,hB,hsize,hblocks,hthree,hfaith⟩,u,hu⟩ := h
  let := ht
  exact ⟨8,U,two_quartet_graph_hasTwoLabelComparator U hB hsize hblocks hfaith hthree,u,hu⟩

theorem graph_two_quartet_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasGraphTwoQuartetOrbit H) :=
  (even_bounded_two_label_comparator_polynomial 9).mono
    (fun _ _ => hasBoundedTwoLabelComparator_of_hasGraphTwoQuartetOrbit)

theorem graph_two_quartet_odd_polynomial :
    OddFamilyPolynomialForwardBound (fun _ H => HasGraphTwoQuartetOrbit H) :=
  (odd_bounded_two_label_comparator_polynomial 9).mono
    (fun _ _ => hasBoundedTwoLabelComparator_of_hasGraphTwoQuartetOrbit)

end Erdos1162
end M1064

section M325
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))
  [IsPretransitive F.blockPerm.range (Fin 16)]

theorem rank_nine_derived_order_of_large_inner_pair_top
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) [IsPretransitive E.blockPerm.range (Fin 8)]
    (hU : IsPGroup 2 U) (hrank : Group.rank U = 9) (hwide : 4 ≤ normalGenerationNumber F.blockKernel)
    (hTop : Group.rank F.blockPerm.range = 5) (hLarge : 32 < Nat.card E.blockPerm.range) :
    Nat.card (commutator U) ≤ 1024 := by
  let H := F.blockPerm.range
  let : Finite (Group.Abelianization H) := inferInstanceAs (Finite (H ⧸ commutator H))
  let : Finite (Group.Abelianization U) := inferInstanceAs (Finite (U ⧸ commutator U))
  have hH := hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  have hAbH := (degreeSixteen_rank_five_abelianization_and_center H hH hTop).1
  have hhexp : ∀ a : Group.Abelianization H, a^2 = 1 := by
    let K := (powMonoidHom (α := Group.Abelianization H) 2).ker
    have hK : Nat.card K = Nat.card (Group.Abelianization H) := by
      rw [card_abelianization_sq_ker hH,hTop,hAbH]
      decide
    have hfull := K.eq_top_of_card_eq hK
    intro a
    exact (hfull.symm ▸ Subgroup.mem_top a : a ∈ K)
  obtain ⟨p,L,m,k,hModel,hMem,hSub,hD,hPair,_⟩ :=
    E.large_top_rank_five_model_dispatch hH hTop.ge hhexp hLarge
  let D := E.relabelBlocks p
  let : IsPretransitive D.blockPerm.range (Fin 8) := (E.isPretransitive_reindex_iff p).mpr inferInstance
  have hK := D.high_top_normalGen_kernel hH hTop.ge hD
  have h64 := (D.high_top_derived_profile hH hModel hMem hPair hTop hhexp hK).1
  have hAb : 512 ≤ Nat.card (Group.Abelianization U) := by
    have hc := card_abelianization_sq_ker hU
    rw [hrank] at hc
    exact hc.symm.le.trans (Subgroup.card_le_card_group _)
  exact F.derived_order_of_extraspecial_inner_subgroup D hU hSub hwide
    (Or.inr ⟨h64.le,hK.ge⟩) hAb

end Erdos1162.CyclicBlockCoordinates

namespace Erdos1162.BinaryNormalF

theorem degreeThirtyTwo_head_four_top_five_normalF_of_inner_order_caps
    (h16 : ∀ (G : Subgroup (Perm (Fin 32))) [IsPretransitive G (Fin 32)]
      (F : CyclicBlockCoordinates G 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
      (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) [IsPretransitive E.blockPerm.range (Fin 8)],
      IsPGroup 2 G → Group.rank G = 9 → 4 ≤ normalGenerationNumber F.blockKernel → Group.rank F.blockPerm.range = 5 →
      Nat.card E.blockPerm.range ≤ 16 → Nat.card (commutator G) ≤ 1024)
    (h32 : ∀ (G : Subgroup (Perm (Fin 32))) [IsPretransitive G (Fin 32)]
      (F : CyclicBlockCoordinates G 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
      (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) [IsPretransitive E.blockPerm.range (Fin 8)],
      IsPGroup 2 G → Group.rank G = 9 → 4 ≤ normalGenerationNumber F.blockKernel → Group.rank F.blockPerm.range = 5 →
      Nat.card E.blockPerm.range = 32 → Nat.card (commutator G) ≤ 1024) :
    RankNineUnitWitness 4 5 := by
  apply degreeThirtyTwo_head_four_top_five_normalF_of_derived_order
  intro G _ F _ hG hRank hHead hTop
  have hH := hG.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  obtain ⟨E,hE⟩ := exists_transitive_binary_frame_fin F.blockPerm.range hH 8 (by decide) (by simp)
  let : IsPretransitive E.blockPerm.range (Fin 8) := hE
  by_cases hlarge : 32 < Nat.card E.blockPerm.range
  · exact F.rank_nine_derived_order_of_large_inner_pair_top E hG hRank hHead.ge hTop hlarge
  by_cases hsmall : Nat.card E.blockPerm.range ≤ 16
  · exact h16 G F E hG hRank hHead.ge hTop hsmall
  have hP := hH.of_surjective E.blockPerm.rangeRestrict E.blockPerm.rangeRestrict_surjective
  obtain ⟨k,hk⟩ := hP.exists_card_eq
  have hk5 : k ≤ 5 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (by
    rw [← hk]
    omega)
  have hk4 : ¬ k ≤ 4 := by
    intro hh
    apply hsmall
    rw [hk]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hh
  have hcard : Nat.card E.blockPerm.range = 32 := by
    rw [hk,show k = 5 by omega]
    decide
  exact h32 G F E hG hRank hHead.ge hTop hcard

end Erdos1162.BinaryNormalF
end M325

section M440
open Equiv MulAction

namespace Erdos1162.BinaryNormalF

theorem degreeSixteen_rank_six_quotient_joint_card_bound (H : Subgroup (Perm (Fin 16)))
    [IsPretransitive H (Fin 16)] (hH : IsPGroup 2 H) (hrank : Group.rank H = 6)
    (d : ℕ) (hd : 2 ≤ d) (hD : Nat.card (commutator H) ≤ 2^d)
    (M : Subgroup H) [M.Normal] (hM : M ≤ commutator H) :
    Nat.card (commutator (H ⧸ M))*Nat.card (Subgroup.center (H ⧸ M)) ≤ 2^(d+4) := by
  let Q := H ⧸ M
  by_cases hAb : IsMulCommutative Q
  · have hbot := (commutator_eq_bot_iff Q).mpr hAb
    have hD1 : Nat.card (commutator Q) = 1 := by rw [hbot,Subgroup.card_bot]
    have hcard := (commutator Q).card_mul_index
    change Nat.card (commutator Q)*Nat.card (Group.Abelianization Q) = Nat.card Q at hcard
    rw [hD1,one_mul,abelianization_card_eq_of_quotient_le_commutator M hM,
      degreeSixteen_rank_six_abelianization_card H hH hrank] at hcard
    rw [hD1,one_mul]
    calc
      _ ≤ Nat.card Q := (Subgroup.card_le_of_le (show Subgroup.center Q ≤ ⊤ from le_top)).trans_eq Subgroup.card_top
      _ = 2^6 := hcard.symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  · have hZ := degreeSixteen_rank_six_quotient_center_card_le_sixteen H hH hrank M hAb
    have hD' : Nat.card (commutator Q) ≤ 2^d := by
      rw [←map_commutator_of_surjective (QuotientGroup.mk'_surjective M)]
      exact (Nat.le_of_dvd Nat.card_pos ((commutator H).card_map_dvd (QuotientGroup.mk' M))).trans hD
    rw [pow_add]
    exact Nat.mul_le_mul hD' hZ

end Erdos1162.BinaryNormalF

namespace Erdos1162.CyclicBlockCoordinates

open BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} [IsPretransitive U X]
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

theorem rank_nine_extraspecial_k13_normalF
    (hU : IsPGroup 2 U) (hCard : Nat.card X = 32) (hrank : Group.rank U = 9)
    (hTop : Group.rank F.blockPerm.range = 6) (hThree : 3 ≤ normalGenerationNumber F.blockKernel)
    (hE : E.blockPerm.range = ExtraspecialBlock.finBlock) (hK : Nat.card E.blockKernel = 32)
    (N : Subgroup U) [N.Normal] (hN : N ≤ commutator U)
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y=y*x) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8 := by
  let beta := F.blockPerm.rangeRestrict
  have hbeta := F.blockPerm.rangeRestrict_surjective
  have hP := hU.of_surjective beta hbeta
  obtain ⟨hD,hZ⟩ := E.extraspecial_k13_derived_center hP hE hTop.ge hK
  have hbound (A : Subgroup U) [A.Normal] (hA : A ≤ F.blockKernel) : normalGenerationNumber A ≤ 3 :=
    F.normalGen_le_three_of_inner_extraspecial_k13 E hU hTop.ge hE hK A hA
  by_cases hk : N ≤ F.blockKernel
  · have hDim := F.kernel_finrank_le_eleven_of_inner_extraspecial_k13 E hE hK hThree
    have hSize : Nat.card F.blockKernel ≤ 2^11 := by
      rw [←F.card_normalSpace_eq F.blockKernel le_rfl,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hDim
    have hW : Nat.card (F.blockKernel.map (QuotientGroup.mk' N)) ≤ 2^11 :=
      (Nat.le_of_dvd Nat.card_pos (F.blockKernel.card_map_dvd (QuotientGroup.mk' N))).trans hSize
    apply F.rank_nine_rank_six_top_normalF_of_actual_card_budgets hU hCard hrank hTop 3 11 5
      (by decide) hbound N hN hnonab hW ?_ (by decide)
    intro M _ he
    have hMbot : M = ⊥ := by
      rw [he,Subgroup.map_eq_bot_iff,F.blockPerm.ker_rangeRestrict]
      exact hk
    let e : (F.blockPerm.range ⧸ M) ≃* F.blockPerm.range :=
      (QuotientGroup.quotientMulEquivOfEq hMbot).trans QuotientGroup.quotientBot
    rw [Nat.card_congr (Subgroup.centerCongr e).toEquiv,
      Nat.card_congr (e.subgroupMap (commutator (F.blockPerm.range ⧸ M))).toEquiv,
      map_commutator_of_surjective e.surjective,hD]
    exact Nat.mul_le_mul_left 16 hZ
  · apply F.rank_nine_rank_six_top_normalF_of_actual_card_budgets hU hCard hrank hTop 3 8 8
      (by decide) hbound N hN hnonab (F.moving_normal_kernel_image_card_le_256 hU N hk) ?_ (by decide)
    intro M _ he
    have hM' : M ≤ commutator F.blockPerm.range := by
      rw [he,←map_commutator_of_surjective hbeta]
      exact Subgroup.map_mono hN
    exact degreeSixteen_rank_six_quotient_joint_card_bound F.blockPerm.range hP hTop 4 (by decide) hD.le M hM'

end Erdos1162.CyclicBlockCoordinates
end M440

section M444
namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction BinaryNormalF

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem rank_nine_extraspecial_k14_normalF {X : Type} [Finite X]
    {U : Subgroup (Perm X)} [IsPretransitive U X]
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (hU : IsPGroup 2 U) (hCard : Nat.card X = 32) (hrank : Group.rank U = 9)
    (hTop : Group.rank F.blockPerm.range = 6) (hThree : 3 ≤ normalGenerationNumber F.blockKernel)
    (hE : E.blockPerm.range = ExtraspecialBlock.finBlock) (hK : Nat.card E.blockKernel = 8)
    (N : Subgroup U) [N.Normal] (hND : N ≤ commutator U)
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y = y*x) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8 := by
  let K := F.blockKernel
  let β := F.blockPerm.rangeRestrict
  let q := QuotientGroup.mk' N
  let M := N.map β
  let Q := U ⧸ N
  let Z := Subgroup.center Q
  let P := Z.comap q
  let : M.Normal := Subgroup.Normal.map inferInstance β F.blockPerm.rangeRestrict_surjective
  let f := binaryRetainedTopMap β N
  have hf := binaryRetainedTopMap_surjective β F.blockPerm.rangeRestrict_surjective N
  have hβker : β.ker = K := MonoidHom.ker_rangeRestrict F.blockPerm
  have hker := binaryRetainedTopMap_ker β N
  have hfK : f.ker = K.map q := by
    change (binaryRetainedTopMap β N).ker = _
    rw [hker,hβker]
  let : IsMulCommutative β.ker := by
    rw [hβker]
    exact ⟨⟨fun a b => F.displacementVector_injective (by rw [map_mul,map_mul,mul_comm])⟩⟩
  have hb (A : Subgroup U) [A.Normal] (hA : A ≤ β.ker) : normalGenerationNumber A ≤ 4 :=
    F.normalGen_le_four_of_inner_extraspecial E hU hE A (show A ≤ K from hβker ▸ hA)
  have hpow (k : β.ker) : (k : U)^2 = 1 := by
    have hk : k.val ∈ K := hβker ▸ k.property
    exact congrArg Subtype.val (F.bits_square_eq_one ⟨k.val,hk⟩)
  have hH : Nat.card F.blockPerm.range = 256 := by
    have h := Subgroup.card_ker_mul_card_of_surjective E.blockPerm.rangeRestrict_surjective
    rw [MonoidHom.ker_rangeRestrict,hK,hE,ExtraspecialBlock.card_finBlock] at h
    exact h.symm
  have hAb := card_abelianization_of_rank_eq_nine_of_card_eq_thirtyTwo U hU hCard hrank
  have hQAb : Nat.card (Group.Abelianization Q) = 512 :=
    (abelianization_card_eq_of_quotient_le_commutator N hND).trans hAb
  by_cases hNK : N ≤ K
  · have hMbot : M = ⊥ := by
      apply bot_unique
      rintro _ ⟨u,hu,rfl⟩
      exact Subgroup.mem_bot.mpr (MonoidHom.mem_ker.mp (hβker.symm ▸ hNK hu))
    have hCenter := binary_quotient_center_card_le_map_mul_pow hU β hpow N f hker 4 hb
    by_cases hsmall : Nat.card f.ker ≤ 256
    · have hSZ : Nat.card (Subgroup.center (F.blockPerm.range ⧸ M)) ≤ 4 := by
        let relabel : (F.blockPerm.range ⧸ M) ≃* F.blockPerm.range :=
          (QuotientGroup.quotientMulEquivOfEq hMbot).trans QuotientGroup.quotientBot
        rw [Nat.card_congr (Subgroup.centerCongr relabel).toEquiv]
        exact (E.extraspecial_k14_derived_center
          (hU.of_surjective β F.blockPerm.rangeRestrict_surjective) hE hTop.ge hK).2
      have hZmap : Nat.card (Z.map f) ≤ 4 :=
        (Subgroup.card_le_of_le (Subgroup.map_center_le_center hf)).trans hSZ
      have hZ : Nat.card Z ≤ 64 := hCenter.trans (Nat.mul_le_mul_right _ hZmap)
      have hRetained : Nat.card (F.blockPerm.range ⧸ M) ≤ 256 :=
        (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective M)).trans_eq hH
      have hQ : Nat.card Q ≤ 65536 :=
        (Subgroup.card_ker_mul_card_of_surjective hf).symm.le.trans (Nat.mul_le_mul hsmall hRetained)
      have hD := commutator_card_le_of_card_and_abelianization_lower 512 128 hQAb.ge hQ (by decide)
      refine ⟨⊤,inferInstance,?_⟩
      simpa only [Nat.cast_ofNat] using
        commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le (b := 16) (c := 8)
          ((Nat.mul_le_mul hD hZ).trans (by decide)) (hZ.trans (by decide))
    · have hSurvives : 256 < Nat.card (K.map q) := hfK ▸ (Nat.lt_of_not_ge hsmall)
      have hP : P ≤ K := F.center_preimage_le_kernel_of_surviving_kernel_gt_256 hU N hSurvives
      have hZmap : Z.map f = ⊥ := by
        rw [show f = binaryRetainedTopMap β N from rfl,binaryRetainedTopMap_center_image]
        apply bot_unique
        rintro _ ⟨t,ht,rfl⟩
        obtain ⟨u,hu,rfl⟩ := ht
        have he : u ∈ β.ker := hβker.symm ▸ hP hu
        rw [MonoidHom.mem_ker.mp he,map_one]
        exact Subgroup.one_mem _
      rw [hZmap,Subgroup.card_bot] at hCenter
      have hZ : Nat.card Z ≤ 16 := by omega
      have hdim : Module.finrank (ZMod 2) (F.normalSpace F.blockKernel le_rfl) ≤ 13 := by
        rcases F.inner_extraspecial_k14_head_three_layers E hU hE hK F.blockKernel le_rfl hThree
          with h | ⟨_,_,h⟩ <;> omega
      have hKsize : Nat.card F.blockKernel ≤ 8192 := by
        rw [← F.card_normalSpace_eq F.blockKernel le_rfl,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) hdim
      have hUsize : Nat.card U ≤ 2097152 := by
        have hc := Subgroup.card_ker_mul_card_of_surjective F.blockPerm.rangeRestrict_surjective
        rw [hβker,hH] at hc
        exact hc.symm.le.trans (Nat.mul_le_mul_right 256 hKsize)
      have hQ : Nat.card Q ≤ 2097152 :=
        (Nat.card_le_card_of_surjective q (QuotientGroup.mk'_surjective N)).trans hUsize
      have hD := commutator_card_le_of_card_and_abelianization_lower 512 4096 hQAb.ge hQ (by decide)
      refine ⟨⊤,inferInstance,?_⟩
      simpa only [Nat.cast_ofNat] using
        commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le (b := 16) (c := 8)
          ((Nat.mul_le_mul hD hZ).trans (by decide)) (hZ.trans (by decide))
  · have hM : M ≠ ⊥ := by
      intro h
      apply hNK
      intro u hu
      have he : β u ∈ M := ⟨u,hu,rfl⟩
      rw [h] at he
      exact hβker ▸ MonoidHom.mem_ker.mpr (Subgroup.mem_bot.mp he)
    have hM2 : 2 ≤ Nat.card M := M.one_lt_card_iff_ne_bot.mpr hM
    have hMprod := M.card_eq_card_quotient_mul_card_subgroup
    rw [hH] at hMprod
    have hRetained : Nat.card (F.blockPerm.range ⧸ M) ≤ 128 := by
      have h := Nat.mul_le_mul_left (Nat.card (F.blockPerm.range ⧸ M)) hM2
      omega
    have hW : Nat.card f.ker ≤ 256 :=
      hfK.symm ▸ F.moving_normal_kernel_image_card_le_256 hU N hNK
    have hQ : Nat.card Q ≤ 32768 :=
      (Subgroup.card_ker_mul_card_of_surjective hf).symm.le.trans (Nat.mul_le_mul hW hRetained)
    have hD := commutator_card_le_of_card_and_abelianization_lower 512 64 hQAb.ge hQ (by decide)
    have hZ := binary_quotient_center_le_256_of_rank_six_top F.blockPerm.range hU β
      F.blockPerm.rangeRestrict_surjective hpow hAb hTop hb N hND hnonab
    refine ⟨⊤,inferInstance,?_⟩
    simpa only [Nat.cast_ofNat] using
      commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le (b := 16) (c := 8)
        ((Nat.mul_le_mul hD hZ).trans (by decide)) hZ

end Erdos1162.CyclicBlockCoordinates
end M444

section M452
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]

theorem quotient_center_card_le_pow_of_large_surviving_kernel
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal]
    (hK : 256 < Nat.card (F.blockKernel.map (QuotientGroup.mk' N))) (d : ℕ)
    (hbound : ∀ (A : Subgroup U) [A.Normal], A ≤ F.blockKernel → normalGenerationNumber A ≤ d) :
    Nat.card (Subgroup.center (U ⧸ N)) ≤ 2^d := by
  let beta := F.blockPerm.rangeRestrict
  let q := QuotientGroup.mk' N
  let Z := Subgroup.center (U ⧸ N)
  let : (N.map beta).Normal := Subgroup.Normal.map inferInstance beta F.blockPerm.rangeRestrict_surjective
  let f := binaryRetainedTopMap beta N
  have hker := binaryRetainedTopMap_ker beta N
  have hbker : beta.ker = F.blockKernel := F.blockPerm.ker_rangeRestrict
  have hPre := F.center_preimage_le_kernel_of_surviving_kernel_gt_256 hU N hK
  have hmap : Z.map f = ⊥ := by
    change (Subgroup.center (U ⧸ N)).map (binaryRetainedTopMap beta N) = ⊥
    rw [binaryRetainedTopMap_center_image,(Subgroup.map_eq_bot_iff (Z.comap q)).mpr (hbker.symm ▸ hPre),Subgroup.map_bot]
  have hpow (k : beta.ker) : (k : U)^2 = 1 :=
    congrArg Subtype.val (F.bits_square_eq_one ⟨k.val,hbker ▸ k.property⟩)
  have hZ := binary_quotient_center_card_le_map_mul_pow hU beta hpow N f hker d
    (fun A _ hA => hbound A (hbker ▸ hA))
  rwa [hmap,Subgroup.card_bot,one_mul] at hZ

theorem rank_nine_small_rank_six_top_normalF [IsPretransitive U X]
    (hU : IsPGroup 2 U) (hCard : Nat.card X = 32) (hrank : Group.rank U = 9)
    (hrankTop : Group.rank F.blockPerm.range = 6) (hTop : Nat.card F.blockPerm.range ≤ 128)
    (hTwo : 2 ≤ normalGenerationNumber F.blockKernel)
    (hbound : ∀ (A : Subgroup U) [A.Normal], A ≤ F.blockKernel → normalGenerationNumber A ≤ 4)
    (N : Subgroup U) [N.Normal] (hN : N ≤ commutator U)
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y=y*x) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8 := by
  let beta := F.blockPerm.rangeRestrict
  let q := QuotientGroup.mk' N
  let Z := Subgroup.center (U ⧸ N)
  let : (N.map beta).Normal := Subgroup.Normal.map inferInstance beta F.blockPerm.rangeRestrict_surjective
  let f := binaryRetainedTopMap beta N
  have hf := binaryRetainedTopMap_surjective beta F.blockPerm.rangeRestrict_surjective N
  have hbker : beta.ker = F.blockKernel := F.blockPerm.ker_rangeRestrict
  have hker : f.ker = F.blockKernel.map q := (binaryRetainedTopMap_ker beta N).trans (by rw [hbker])
  have hQuotTop := (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (N.map beta))).trans hTop
  have hSize := Subgroup.card_ker_mul_card_range F.blockPerm
  have hK := F.pair_kernel_card_le_32768_of_normal_rank_two hTwo
  have hTotal : Nat.card U ≤ 4194304 := hSize.symm.le.trans (Nat.mul_le_mul hK hTop)
  have hAb := card_abelianization_of_rank_eq_nine_of_card_eq_thirtyTwo U hU hCard hrank
  have hQab := (abelianization_card_eq_of_quotient_le_commutator N hN).trans hAb
  let : IsMulCommutative beta.ker := by
    rw [hbker]
    exact IsMulCommutative.of_comm (fun a b => F.displacementVector_injective (by rw [map_mul,map_mul,mul_comm]))
  have hpow (k : beta.ker) : (k : U)^2 = 1 :=
    congrArg Subtype.val (F.bits_square_eq_one ⟨k.val,hbker ▸ k.property⟩)
  have hZ := binary_quotient_center_le_256_of_rank_six_top F.blockPerm.range hU beta
    F.blockPerm.rangeRestrict_surjective hpow hAb hrankTop (fun A _ hA => hbound A (hbker ▸ hA)) N hN hnonab
  have hTrivial (hNbot : N = ⊥) (hLarge : 256 < Nat.card f.ker) : Nat.card Z ≤ 2 := by
    have hSurv : 256 < Nat.card (F.blockKernel.map q) := hker ▸ hLarge
    have hPre := F.center_preimage_le_kernel_of_surviving_kernel_gt_256 hU N hSurv
    have hZK : Subgroup.center U ≤ F.blockKernel := by
      intro g hg
      apply hPre
      exact Subgroup.map_center_le_center (QuotientGroup.mk'_surjective N) ⟨g,hg,rfl⟩
    have hZZ := F.center_inter_pair_kernel_card_le_two
    rw [inf_eq_left.mpr hZK] at hZZ
    let e : (U ⧸ N) ≃* U := (QuotientGroup.quotientMulEquivOfEq hNbot).trans QuotientGroup.quotientBot
    change Nat.card (Subgroup.center (U ⧸ N)) ≤ 2
    rw [Nat.card_congr (Subgroup.centerCongr e).toEquiv]
    exact hZZ
  obtain ⟨V,hV,hCost,hZV⟩ := degreeThirtyTwo_small_retained_top_packet N f hf hQuotTop hTotal hQab.ge hZ
    (fun h => F.quotient_center_card_le_pow_of_large_surviving_kernel hU N (hker ▸ h) 4 hbound)
    hTrivial (e := 1) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨V,hV,by simpa only [one_mul] using hCost,hZV⟩

end Erdos1162.CyclicBlockCoordinates
end M452
