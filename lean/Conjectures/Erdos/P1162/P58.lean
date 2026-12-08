import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P21
import Conjectures.Erdos.P1162.P23
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P27
import Conjectures.Erdos.P1162.P30
import Conjectures.Erdos.P1162.P31
import Conjectures.Erdos.P1162.P32
import Conjectures.Erdos.P1162.P34
import Conjectures.Erdos.P1162.P35
import Conjectures.Erdos.P1162.P36
import Conjectures.Erdos.P1162.P40
import Conjectures.Erdos.P1162.P41
import Conjectures.Erdos.P1162.P42
import Conjectures.Erdos.P1162.P43
import Conjectures.Erdos.P1162.P44
import Conjectures.Erdos.P1162.P45
import Conjectures.Erdos.P1162.P46
import Conjectures.Erdos.P1162.P47
import Conjectures.Erdos.P1162.P48
import Conjectures.Erdos.P1162.P49
import Conjectures.Erdos.P1162.P50
import Conjectures.Erdos.P1162.P51
import Conjectures.Erdos.P1162.P52
import Conjectures.Erdos.P1162.P53
import Conjectures.Erdos.P1162.P55
import Conjectures.Erdos.P1162.P57
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M971
open Equiv

namespace Erdos1162

theorem nonbinary_six_even_polynomial_of_three_pairs
    (hpair : EvenFamilyPolynomialForwardBound (fun _ H => HasOriginalThreePairSixAction H))
    (W : ℕ) :
    EvenFamilyPolynomialForwardBound
      (fun _ H => HasOrbitCutoff W H ∧ HasNonbinaryNonalternatingOrbit 6 H) := by
  apply (transitive_six_even_polynomial_of_three_pairs hpair).mono
  rintro n _ H ⟨_,U,u,hU,hu,_,_⟩
  exact ⟨U,hU,u,hu⟩

theorem nonbinary_six_even_polynomial (W : ℕ) :
    EvenFamilyPolynomialForwardBound
      (fun _ H => HasOrbitCutoff W H ∧ HasNonbinaryNonalternatingOrbit 6 H) :=
  nonbinary_six_even_polynomial_of_three_pairs evenFamilyPolynomialForwardBound_hasOriginalThreePairSixAction W

end Erdos1162
end M971

section M985
open Equiv Filter MulAction
open scoped IsMulCommutative BigOperators Pointwise

namespace Erdos1162

private theorem binary_of_two_labels {X : Type} [Finite X] (h : Nat.card X = 2)
    (G : Subgroup (Perm X)) : IsPGroup 2 G := by
  apply IsPGroup.of_card_dvd_pow (n := 1)
  simpa only [Nat.card_perm,h,Nat.factorial_two,pow_one] using G.card_subgroup_dvd_card

private theorem binary_of_block_factors {U : Subgroup (Perm (Fin 8))}
    [IsPretransitive U (Fin 8)] {B : Set (Fin 8)} (hB : IsMinimalBlock U (0 : Fin 8) B)
    (hC : IsPGroup 2 (inducedGroup (stabilizer U B) B))
    (hT : IsPGroup 2 (inducedGroup U (blockSystem U B))) :
    IsPGroup 2 U := by
  let C := inducedGroup (stabilizer U B) B
  let T := inducedGroup U (blockSystem U B)
  let G := WreathProduct C T (blockSystem U B)
  obtain ⟨a,ha⟩ := hC.exists_card_eq
  obtain ⟨b,hb⟩ := hT.exists_card_eq
  have hG : IsPGroup 2 G := IsPGroup.of_card (n := a*Nat.card (blockSystem U B)+b) (by
    change Nat.card (WreathProduct C T (blockSystem U B)) = _
    rw [WreathProduct.card,show Nat.card C = 2^a from ha,show Nat.card T = 2^b from hb,pow_add,pow_mul])
  obtain ⟨t⟩ : Nonempty (Transversal U hB.canonicalLabelling.baseLabel) := inferInstance
  exact hG.of_injective (hB.canonicalLabelling.imprimitiveEmbedding t)
    (hB.canonicalLabelling.imprimitiveEmbedding_injective t)

theorem nonbinary_eight_imprimitive_axes (U : Subgroup (Perm (Fin 8)))
    [IsPretransitive U (Fin 8)] (hn : ¬ IsPGroup 2 U) (hp : ¬ IsPreprimitive U (Fin 8)) :
    ∃ B : Set (Fin 8), IsMinimalBlock U (0 : Fin 8) B ∧
      ((Nat.card B = 2 ∧ Nat.card (blockSystem U B) = 4 ∧
        ¬ IsPGroup 2 (inducedGroup U (blockSystem U B))) ∨
      (Nat.card B = 4 ∧ Nat.card (blockSystem U B) = 2 ∧ ¬ IsPGroup 2 (inducedGroup (stabilizer U B) B))) := by
  obtain ⟨B,hB⟩ := exists_isMinimalBlock hp (0 : Fin 8)
  have hF := hB.two_le_card
  have hP := hB.two_le_card_blockSystem
  have h := hB.card_mul_card_blockSystem
  rw [Nat.card_fin] at h
  have hd : Nat.card B ∣ 8 := ⟨_,h.symm⟩
  have hb := Nat.le_of_dvd (by decide : 0 < 8) hd
  have hcases : Nat.card B = 2 ∧ Nat.card (blockSystem U B) = 4 ∨
      Nat.card B = 4 ∧ Nat.card (blockSystem U B) = 2 := by
    interval_cases Nat.card B <;> omega
  refine ⟨B,hB,?_⟩
  rcases hcases with ⟨hf,hp⟩ | ⟨hf,hp⟩
  · exact Or.inl ⟨hf,hp,fun hT => hn (binary_of_block_factors hB (binary_of_two_labels hf _) hT)⟩
  · exact Or.inr ⟨hf,hp,fun hC => hn (binary_of_block_factors hB hC (binary_of_two_labels hp _))⟩

theorem primitive_eight_strict_or_affine (U : Subgroup (Perm (Fin 8)))
    (hp : IsPreprimitive U (Fin 8)) :
    HasStrictSemisimpleCover U ∨ ∃ M : Subgroup U, M.Normal ∧ M ≠ ⊥ ∧ IsMulCommutative M ∧
      Nat.card M = 8 ∧ (∀ m : M, m^2 = 1) ∧ (∀ x : Fin 8, Function.Bijective (fun m : M => m • x)) ∧
      ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M := by
  let := hp
  obtain ⟨g,hg⟩ := exists_smul_eq U (0 : Fin 8) 1
  let : Nontrivial U := ⟨⟨g,1,fun h => by rw [h,one_smul] at hg; contradiction⟩⟩
  obtain ⟨M,hMn,hM,hmin⟩ := exists_nontrivial_minimal_normal_subgroup U
  let := hMn
  by_cases hc : IsMulCommutative M
  · let := hc
    let e (x : Fin 8) := primitive_commutative_normal_eval_equiv hp x M hM
    have hcard := (Nat.card_congr (e 0)).trans (Nat.card_fin 8)
    obtain ⟨p,hp',hd,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal M hM hmin
    rw [hcard] at hd
    have hp2 := hp'.dvd_of_dvd_pow (show p ∣ 2^3 from hd)
    have hpEq := (Nat.dvd_prime Nat.prime_two).mp hp2
    have htwo : p = 2 := hpEq.resolve_left hp'.ne_one
    subst p
    exact Or.inr ⟨M,hMn,hM,hc,hcard,fun m => Subtype.ext (by simpa using hpow m m.property),
      fun x => (e x).bijective,hmin⟩
  obtain ⟨D,C,p,hp',_⟩ := primitive_nonabelian_minimal_normal_cover (by decide) U hp M hmin hc
  exact Or.inl (HasStrictSemisimpleCover.of_quotient_cover U M D (by decide) C p hp')

theorem nonabelian_primitive_eight_forward_row
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ (U : Subgroup (Perm (Fin 8))),
        IsPreprimitive U (Fin 8) ∧ (∃ M : Subgroup U, M.Normal ∧
          (∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M) ∧ ¬ IsMulCommutative M) ∧
        ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  obtain ⟨K,hK,hrow⟩ := bounded_semisimple_cover_forward_row 9 hcoarse
  refine ⟨K,hK,hrow.mono fun n hn => (familyRatio_mono n ?_).trans hn⟩
  rintro H ⟨U,hp,⟨M,hMn,hmin,hnc⟩,u,hu⟩
  let := hMn
  obtain ⟨D,C,p,hp',_⟩ := primitive_nonabelian_minimal_normal_cover (by decide) U hp M hmin hnc
  exact ⟨8,by decide,U,HasStrictSemisimpleCover.of_quotient_cover U M D (by decide) C p hp',u,hu⟩

end Erdos1162
end M985

section M1053
open Equiv Filter MulAction
open scoped commutatorElement

namespace Erdos1162

open WreathProduct

private theorem two_block_power_floor_le (b : ℕ) : 2^(b/2)*5^(b/5) ≤ 2^b := by
  have hsq : (2^(b/2)*5^(b/5))^2 ≤ (2^b)^2 := by
    calc
      _ = 2^(2*(b/2))*(5^2)^(b/5) := by
        simp only [mul_pow,← pow_mul]
        rw [mul_comm (b/2) 2,mul_comm (b/5) 2]
      _ ≤ 2^b*(2^5)^(b/5) := by
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.pow_le_pow_left (by decide) _)
      _ ≤ 2^b*2^b := by
        rw [← pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = _ := (pow_two _).symm
  exact le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) hsq

private theorem p1053_minimal_self_centralizing_le_nontrivial_normal {G : Type} [Group G]
    (K N : Subgroup G) [K.Normal] [N.Normal]
    (hmin : ∀ A : Subgroup G, A.Normal → A ≤ K → A = ⊥ ∨ A = K)
    (hcent : Subgroup.centralizer (K : Set G) ≤ K) (hN : N ≠ ⊥) : K ≤ N := by
  rcases hmin (K ⊓ N) inferInstance inf_le_left with h | h
  · have hc : ⁅N,K⁆ = ⊥ := bot_unique ((Subgroup.commutator_le_inf N K).trans (by rw [inf_comm,h]))
    have hNK := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hc).trans hcent
    exact False.elim (hN ((inf_eq_right.mpr hNK).symm.trans h))
  · exact h ▸ inf_le_right

theorem card_five_units : Nat.card (ZMod 5)ˣ = 4 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Nat.card_eq_fintype_card,ZMod.card_units]

private noncomputable def twoBlockScalarPermutation : TwoBlockWreath (ZMod 5)ˣ →* Perm (Fin 8) :=
  let e := Finite.equivFinOfCardEq card_five_units
  ((Equiv.prodCongr e (Equiv.refl (Fin 2))).trans finProdFinEquiv).permCongrHom.toMonoidHom.comp
    (WreathProduct.toPerm (ZMod 5)ˣ TwoBlockTop (Fin 2) (ZMod 5)ˣ)

private theorem twoBlockScalarPermutation_injective : Function.Injective twoBlockScalarPermutation := by
  let e := Finite.equivFinOfCardEq card_five_units
  exact ((Equiv.prodCongr e (Equiv.refl (Fin 2))).trans finProdFinEquiv).permCongrHom.injective.comp
    WreathProduct.toPerm_injective

theorem ten_odd_polynomial_of_exponential_average
    {P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P n) ≤
        C*(2:ℝ)^(-c*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) :
    OddFamilyPolynomialForwardBound P := by
  intro k
  refine ⟨C * (2 : ℝ)^k,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,h,eventually_shifted_pow_le_mul_two_rpow 1 k hc]
    with n hn hrow hpoly
  intro _
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : (2:ℝ)^(-(c/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hc.le (by norm_num))) (Nat.cast_nonneg _))
  have hp : (2:ℝ)^(-c*n) ≤ (2:ℝ)^k/((n+1:ℕ):ℝ)^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    have hmul := mul_le_mul_of_nonneg_right hpoly
      (show 0 ≤ (2:ℝ)^(-c*n) by positivity)
    rw [mul_assoc,← Real.rpow_add (by norm_num),
      show c*n/2+(-c*n) = -(c/2)*n by ring] at hmul
    rw [show ((1+1:ℕ):ℝ) = 2 by norm_num] at hmul
    exact hmul.trans (mul_le_of_le_one_right (by positivity) hhalf)
  let S : ℝ := ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun m _ => familyRatio_nonneg m _)
  calc
    _ ≤ C * (2:ℝ)^(-c*n) / n * S := hrow
    _ ≤ C * ((2:ℝ)^k / ((n+1:ℕ):ℝ)^k) * (1+S) :=
      mul_le_mul ((div_le_self (by positivity) hnR).trans
        (mul_le_mul_of_nonneg_left hp hC)) (le_add_of_nonneg_left zero_le_one) hS (by positivity)
    _ = _ := by ring

theorem ten_two_five_affine_minimal_polynomial
    (U : Subgroup (Perm (Fin 10))) (R : Subgroup (Perm (Fin 5)))
    (B : ActualTwoBlockWreathChart U R) (P : Subgroup R) [P.Normal] (hP : Nat.card P = 5)
    (hmin : ∀ N : Subgroup U, N.Normal →
      N ≤ ((WreathProduct.map (QuotientGroup.mk' P)).comp B.hom).ker →
      N = ⊥ ∨ N = ((WreathProduct.map (QuotientGroup.mk' P)).comp B.hom).ker)
    (hcent : Subgroup.centralizer
      (((WreathProduct.map (QuotientGroup.mk' P)).comp B.hom).ker : Set U) ≤
      ((WreathProduct.map (QuotientGroup.mk' P)).comp B.hom).ker) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let φ := QuotientGroup.mk' P
  let ψ := (WreathProduct.map φ).comp B.hom
  let K := ψ.ker
  obtain ⟨j,hj⟩ := normal_prime_cycle_quotient_units_embedding (by decide : Nat.Prime 5) R P hP
  let transport := (WreathProduct.map j).comp (QuotientGroup.kerLift ψ)
  have htransport : Function.Injective transport :=
    (WreathProduct.map_injective hj).comp (QuotientGroup.kerLift_injective ψ)
  let f := twoBlockScalarPermutation.comp transport
  have hf : Function.Injective f := twoBlockScalarPermutation_injective.comp htransport
  let C := f.range
  let D := Nat.card U^Nat.card TwoBlockTop*(Nat.card (R ≃* R)+1)
  have hcomp (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      Nat.card (OrbitQuotientMap J U) ≤ D*2^b+Nat.card (OrbitQuotientMap J C) := by
    have hc := card_orbitQuotientMap_le_of_ker_le J (QuotientGroup.mk' K)
      (QuotientGroup.mk'_surjective K) (fun N hN hbot => by
        let := hN
        rw [QuotientGroup.ker_mk']
        exact p1053_minimal_self_centralizing_le_nontrivial_normal K N hmin hcent hbot)
    rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hc
    have hfull := B.epimorphisms_le (r := 5) (M := Nat.card (R ≃* R)+1)
      (fun _ F => normal_prime_cycle_epimorphisms_le (by decide : Nat.Prime 5) R P hP F) b J
    rw [add_comm]
    exact hc.trans (Nat.add_le_add_left (hfull.trans
      (Nat.mul_le_mul_left D (two_block_power_floor_le b))) _)
  obtain ⟨A,hA,hrow⟩ := ten_additive_quotient_comparison_forward_row U C D hcomp
  exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average (c := 1/256) hA (by norm_num)
      (hrow.mono fun _ h _ => h),
    ten_odd_polynomial_of_exponential_average (c := 1/256) hA (by norm_num) hrow⟩

end Erdos1162
end M1053

section M1065
open Equiv Filter

namespace Erdos1162

theorem graph_two_quartet_forward_row :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasGraphTwoQuartetOrbit ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  apply eight_point_additive_recurrence HasGraphTwoQuartetLocalAction
  intro U hU
  obtain ⟨ht,x,B,hB,hsize,hblocks,hthree,hfaith⟩ := hU
  let := ht
  obtain ⟨f,hf⟩ := two_quartet_graph_has_faithful_six_label_action U hB hsize hblocks hfaith hthree
  refine ⟨f.range,0,1,le_rfl,zero_le_one,fun b J => ?_⟩
  rw [zero_mul,zero_add,one_mul]
  exact_mod_cast (orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)).le

end Erdos1162
end M1065

section M333
open Equiv MulAction

namespace Erdos1162.BinaryNormalF

theorem degreeThirtyTwo_head_four_top_five_normalF : RankNineUnitWitness 4 5 := by
  apply degreeThirtyTwo_head_four_top_five_normalF_of_inner_order_caps
  · intro G _ F _ E _ hG hRank hHead _ hSmall
    exact (F.rank_nine_small_inner_order_budget E hG hRank hHead hSmall).2
  · intro G _ F _ E _ hG hRank hHead hTop hCard
    have hH := hG.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
    rcases E.rank_five_order_thirty_two_models hH hTop.ge hCard with ⟨p,hp⟩ | ⟨p,B,hp,hm,hTwo⟩
    · let D := E.relabelBlocks p
      have hD : D.blockPerm.range = ExtraspecialBlock.finBlock := hp
      have hSize : Nat.card D.blockPerm.range ≤ 32 := by rw [hD,ExtraspecialBlock.card_finBlock]
      let : Finite (Group.Abelianization G) := inferInstanceAs (Finite (G ⧸ commutator G))
      have hAb : 512 ≤ Nat.card (Group.Abelianization G) := by
        have hc := card_abelianization_sq_ker hG
        rw [hRank] at hc
        exact hc.symm.le.trans (Subgroup.card_le_card_group _)
      exact F.derived_order_of_extraspecial_inner_subgroup D hG hD.ge hHead (Or.inl hSize) hAb
    · exact (F.no_four_head_of_canonical_order_thirty_two (E.relabelBlocks p) hG hp hm hTwo hHead).elim

end Erdos1162.BinaryNormalF
end M333

section M455
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open ElementaryEightModule BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} [IsPretransitive U X]
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) [IsPretransitive E.blockPerm.range (Fin 8)]

theorem rank_nine_regular45_normalF
    (hU : IsPGroup 2 U) (hCard : Nat.card X = 32) (hrank : Group.rank U = 9)
    (hRankTop : Group.rank F.blockPerm.range = 6) (hThree : normalGenerationNumber F.blockKernel = 3)
    (hSq : ∀ t : F.blockPerm.range, (E.blockPerm t)^2 = 1)
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ t i,e (t • i) = c t ^^^ e i)
    (hRow : RegularLayerRow e (E.normalSpace E.blockKernel le_rfl) 45)
    (N : Subgroup U) [N.Normal] (hN : N ≤ commutator U)
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y=y*x) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8 := by
  let beta := F.blockPerm.rangeRestrict
  let H := F.blockPerm.range
  let q := QuotientGroup.mk' N
  let M := N.map beta
  have hbeta := F.blockPerm.rangeRestrict_surjective
  have hP := hU.of_surjective beta hbeta
  let : M.Normal := Subgroup.Normal.map inferInstance beta hbeta
  let Q := U ⧸ N
  let f := binaryRetainedTopMap beta N
  have hf := binaryRetainedTopMap_surjective beta hbeta N
  have hbker : beta.ker = F.blockKernel := F.blockPerm.ker_rangeRestrict
  have hfker : f.ker = F.blockKernel.map q := (binaryRetainedTopMap_ker beta N).trans (by rw [hbker])
  have hIcard : Nat.card E.blockKernel = 128 := by
    rw [←E.card_normalSpace_eq E.blockKernel le_rfl,
      Nat.card_congr ((elementaryEightLabelMap e).submoduleMap (E.normalSpace E.blockKernel le_rfl)).toEquiv]
    exact (card_mask_matches hRow).symm.trans regular_row45_mask_card
  have hHCard : Nat.card H = 1024 := by
    have h := Subgroup.card_ker_mul_card_range E.blockPerm
    rw [hIcard,E.card_top_eq_eight_of_elementary hSq] at h
    exact h.symm
  have hHCenter : Nat.card (Subgroup.center H) ≤ 2 := by
    have hlarge : 16 * Nat.card ((⊥ : Subgroup H) ⊓ E.blockKernel : Subgroup H) < Nat.card E.blockKernel := by
      rw [bot_inf_eq,Subgroup.card_bot,hIcard]
      decide
    apply E.card_center_le_two_of_le_blockKernel
    intro g hg
    exact E.center_preimage_le_kernel_of_large_section hP ⊥ hlarge
      (Subgroup.map_center_le_center (QuotientGroup.mk'_surjective (⊥ : Subgroup H)) ⟨g,hg,rfl⟩)
  have hBound (A : Subgroup U) [A.Normal] (hA : A ≤ F.blockKernel) : normalGenerationNumber A ≤ 3 := by
    apply F.normalGen_le_of_top_module_seeds A hA
    exact E.generated_le_three_of_elementary_eight_top_with_pairs hSq
      (fun i j _ => E.regular_top_pairs_of_head_row45 e hRow i j) _ (F.normalSpace_stable A hA)
  have hBound' (A : Subgroup U) [A.Normal] (hA : A ≤ beta.ker) : normalGenerationNumber A ≤ 3 := hBound A (hbker ▸ hA)
  have hUab := card_abelianization_of_rank_eq_nine_of_card_eq_thirtyTwo U hU hCard hrank
  have hQab := (abelianization_card_eq_of_quotient_le_commutator N hN).trans hUab
  have hPow (k : beta.ker) : (k : U)^2 = 1 :=
    congrArg Subtype.val (F.bits_square_eq_one ⟨k.val,hbker ▸ k.property⟩)
  by_cases hNK : N ≤ F.blockKernel
  · have hMbot : M = ⊥ := (Subgroup.map_eq_bot_iff N).mpr (hbker.symm ▸ hNK)
    let eM : H ⧸ M ≃* H := (QuotientGroup.quotientMulEquivOfEq hMbot).trans QuotientGroup.quotientBot
    have hBCard : Nat.card (H ⧸ M) = 1024 := (Nat.card_congr eM.toEquiv).trans hHCard
    have hFinish (hW : Nat.card f.ker ≤ 4096) :
        ∃ V : Subgroup Q, V.Normal ∧ commutatorLog V + centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8 := by
      have hTotal := Subgroup.card_ker_mul_card_of_surjective hf
      rw [hBCard] at hTotal
      by_cases hsmall : Nat.card f.ker ≤ 256
      · have hZTop : Nat.card (Subgroup.center (H ⧸ M)) ≤ 2 :=
          (Nat.card_congr (Subgroup.centerCongr eM).toEquiv).le.trans hHCenter
        have hZMap := (Subgroup.card_le_of_le (Subgroup.map_center_le_center hf)).trans hZTop
        have hZ := (binary_quotient_center_card_le_map_mul_pow hU beta hPow N f
          (binaryRetainedTopMap_ker beta N) 3 hBound').trans (Nat.mul_le_mul_right _ hZMap)
        have hQ : Nat.card Q ≤ 512*512 := calc
          _ = Nat.card f.ker*1024 := hTotal.symm
          _ ≤ 256*1024 := Nat.mul_le_mul_right 1024 hsmall
          _ = _ := by norm_num
        have hD := commutator_card_le_of_card_and_abelianization_lower 512 512 hQab.ge hQ (by norm_num)
        refine ⟨⊤,inferInstance,?_⟩
        simpa only [Nat.cast_ofNat] using
          commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le (b := 16) (c := 8)
            ((Nat.mul_le_mul hD hZ).trans (by norm_num)) (hZ.trans (by norm_num))
      · have hLarge : 256 < Nat.card (F.blockKernel.map q) := hfker ▸ lt_of_not_ge hsmall
        have hZ := F.quotient_center_card_le_pow_of_large_surviving_kernel hU N hLarge 3 hBound
        have hQ : Nat.card Q ≤ 512*8192 := calc
          _ = Nat.card f.ker*1024 := hTotal.symm
          _ ≤ 4096*1024 := Nat.mul_le_mul_right 1024 hW
          _ = _ := by norm_num
        have hD := commutator_card_le_of_card_and_abelianization_lower 512 8192 hQab.ge hQ (by norm_num)
        refine ⟨⊤,inferInstance,?_⟩
        simpa only [Nat.cast_ofNat] using
          commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le (b := 16) (c := 8)
            ((Nat.mul_le_mul hD hZ).trans (by norm_num)) (hZ.trans (by norm_num))
    by_cases hDim : Module.finrank (ZMod 2) (F.normalSpace F.blockKernel le_rfl) ≤ 12
    · apply hFinish
      have hSize : Nat.card F.blockKernel ≤ 4096 := by
        rw [←F.card_normalSpace_eq F.blockKernel le_rfl,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) hDim
      rw [hfker]
      exact (Nat.le_of_dvd Nat.card_pos (F.blockKernel.card_map_dvd q)).trans hSize
    · have hLargeDim : 11 < Module.finrank (ZMod 2) (F.normalSpace F.blockKernel le_rfl) := by omega
      obtain ⟨hL,hS | hS⟩ := F.regular45_large_head_three_layers E e c hc he hRow hU hThree hLargeDim
      · by_cases hSmall : Nat.card N ≤ 8
        · have hEvenI := regularRow45_eq_evenSpace _ e hRow
          have hEvenO := E.eq_evenSpace_of_full_pair_layers _ hL (regularRow45_eq_evenSpace _ e hS.1)
          exact F.regular45_augmentation_tiny_normalF_packet E hU e c hc he hEvenI hEvenO N hNK hSmall
        · apply hFinish
          have hWCard : Nat.card F.blockKernel ≤ 32768 := F.pair_kernel_card_le_32768_of_normal_rank_two (by omega)
          have hEq := q.ker.relIndex_mul_card (K := F.blockKernel)
          rw [Subgroup.relIndex_ker,QuotientGroup.ker_mk',inf_eq_left.mpr hNK,←hfker] at hEq
          have h := Nat.mul_le_mul_left (Nat.card f.ker) (show 8 ≤ Nat.card N from by omega)
          omega
      · exact False.elim (hDim hS.2.le)
  · have hMne : M ≠ ⊥ := fun hm => hNK (hbker ▸ (Subgroup.map_eq_bot_iff N).mp hm)
    have hMtwo : 2 ≤ Nat.card M := M.one_lt_card_iff_ne_bot.mpr hMne
    have hMcard := M.card_mul_index
    change Nat.card M * Nat.card (H ⧸ M) = Nat.card H at hMcard
    rw [hHCard] at hMcard
    have hBCard : Nat.card (H ⧸ M) ≤ 512 := by
      have h := Nat.mul_le_mul_right (Nat.card (H ⧸ M)) hMtwo
      omega
    have hW : Nat.card f.ker ≤ 256 := hfker.symm ▸ F.moving_normal_kernel_image_card_le_256 hU N hNK
    have hTotal : Nat.card Q ≤ 131072 :=
      (Subgroup.card_ker_mul_card_of_surjective hf).symm.le.trans (Nat.mul_le_mul hW hBCard)
    have hD := commutator_card_le_of_card_and_abelianization_lower 512 256 hQab.ge hTotal (by decide)
    let : IsMulCommutative beta.ker := by
      rw [hbker]
      exact IsMulCommutative.of_comm (fun a b => F.displacementVector_injective (by rw [map_mul,map_mul,mul_comm]))
    have hZ := binary_quotient_center_le_256_of_rank_six_top H hU beta hbeta hPow hUab hRankTop
      (fun A _ hA => (hBound' A hA).trans (by decide)) N hN hnonab
    refine ⟨⊤,inferInstance,?_⟩
    simpa only [Nat.cast_ofNat] using
      commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le (b := 16) (c := 8)
        ((Nat.mul_le_mul hD hZ).trans (by norm_num)) hZ

end Erdos1162.CyclicBlockCoordinates
end M455

section M464
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryNormalF BinaryPermutationGeneration ElementaryEightModule ExtraspecialBinaryModule

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]

theorem rank_ten_nonelementary_pair_ranks (hU : IsPGroup 2 U) (hrank : Group.rank U = 10)
    (hNon : ¬ ∀ u : U, (F.blockPerm u)^2 = 1) :
    normalGenerationNumber F.blockKernel = 4 ∧ Group.rank F.blockPerm.range = 6 := by
  let beta := F.blockPerm.rangeRestrict
  have hbeta := F.blockPerm.rangeRestrict_surjective
  have hH := hU.of_surjective beta hbeta
  let : Group.IsNilpotent U := hU.isNilpotent
  let : Group.IsNilpotent F.blockPerm.range := hH.isNilpotent
  have hK : normalGenerationNumber F.blockKernel ≤ 4 := by
    simpa only [Nat.card_fin] using
      F.normalGenerationNumber_le_card_div_four hU inferInstance hNon (N := F.blockKernel) le_rfl
  have hTop : Group.rank F.blockPerm.range ≤ 6 := by
    rw [←normalGenerationNumber_top_eq_rank]
    simpa only [Nat.card_fin] using
      normalGenerationNumber_le_card_div_four_add_two hH inferInstance (⊤ : Subgroup F.blockPerm.range)
  have hsum : Group.rank U ≤ normalGenerationNumber F.blockKernel + Group.rank F.blockPerm.range := by
    have h := normalGenerationNumber_le_inf_ker_add_map beta hbeta (⊤ : Subgroup U)
    rw [top_inf_eq,show beta.ker = F.blockKernel from F.blockPerm.ker_rangeRestrict,
      Subgroup.map_top_of_surjective beta hbeta,normalGenerationNumber_top_eq_rank,
      normalGenerationNumber_top_eq_rank] at h
    exact h
  omega

theorem rank_ten_nonelementary_source_abelianization_card (hU : IsPGroup 2 U)
    (hrank : Group.rank U = 10) (hK : normalGenerationNumber F.blockKernel = 4)
    (hTop : Group.rank F.blockPerm.range = 6) : Nat.card (Group.Abelianization U) = 1024 := by
  let beta := F.blockPerm.rangeRestrict
  have hbeta := F.blockPerm.rangeRestrict_surjective
  have hker : beta.ker = F.blockKernel := F.blockPerm.ker_rangeRestrict
  have hpow (k : beta.ker) : k^2 = 1 := by
    have h : k.val^2 = 1 := congrArg Subtype.val (F.bits_square_eq_one ⟨k.val,hker ▸ k.property⟩)
    exact Subtype.ext h
  have hUpper := card_abelianization_le_of_binary_elementary_kernel beta hbeta hpow
  have hH := degreeSixteen_rank_six_abelianization_card F.blockPerm.range (hU.of_surjective beta hbeta) hTop
  rw [hker,hK,hH] at hUpper
  have hLower := binary_pow_rank_le_card_abelianization hU
  rw [hrank] at hLower
  omega

private theorem k14Basis_matches : (codedSpan [15,51,195]).Nodup ∧
    ∀ w : BitVec 8, inMask k14Masks.1 w = true ↔ w ∈ codedSpan [15,51,195] := by
  decide +kernel

theorem rank_ten_nonelementary_source_card_bounds (hU : IsPGroup 2 U)
    (hK : normalGenerationNumber F.blockKernel = 4) (hTop : Group.rank F.blockPerm.range = 6) :
    Nat.card U ≤ 4194304 ∧ 64 < Nat.card F.blockPerm.range ∧ Nat.card F.blockPerm.range ≤ 256 := by
  let H := F.blockPerm.range
  let W := F.normalSpace F.blockKernel le_rfl
  have hH := hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  have hWide : ¬ Generated H W 3 := by
    intro h
    have h' := F.normalGenerationNumber_le_of_generated (N := F.blockKernel) le_rfl h
    omega
  obtain ⟨E,_,hShapes⟩ := exists_inner_width_four_zero_frame H hH (by simp) hTop.ge W
    (F.normalSpace_stable F.blockKernel le_rfl) hWide
  have hSize := Subgroup.card_ker_mul_card_range F.blockPerm
  change Nat.card F.blockKernel * Nat.card H = Nat.card U at hSize
  have hSizeTop := Subgroup.card_ker_mul_card_range E.blockPerm
  rcases hShapes with ⟨e,c,hc,he,hMask⟩ | ⟨hE,hMask⟩
  · have hi : Function.Injective c := by
      intro g t hgt
      apply Subtype.ext
      apply Equiv.ext
      intro j
      apply e.injective
      change e (g • j) = e (t • j)
      rw [he,he,hgt]
    have hTop8 : Nat.card E.blockPerm.range = 8 := (Nat.card_congr (Equiv.ofBijective c ⟨hi,hc⟩)).trans
      ((Nat.card_congr e).symm.trans (Nat.card_fin 8))
    have hK16 : Nat.card E.blockKernel = 16 := by
      rw [←E.card_normalSpace_eq E.blockKernel le_rfl,
        Nat.card_congr ((elementaryEightLabelMap e).submoduleMap (E.normalSpace E.blockKernel le_rfl)).toEquiv]
      exact (card_mask_matches hMask).symm.trans regular_row27_mask_card
    have hH128 : Nat.card H = 128 := by rw [hTop8,hK16] at hSizeTop; exact hSizeTop.symm
    have hKcap := F.pair_kernel_card_le_32768_of_normal_rank_two (by omega)
    rw [hH128] at hSize
    refine ⟨hSize.symm.le.trans (Nat.mul_le_mul_right 128 hKcap),?_⟩
    change 64 < Nat.card H ∧ Nat.card H ≤ 256
    rw [hH128]
    decide +kernel
  · have hTop32 : Nat.card E.blockPerm.range = 32 := hE.symm ▸ ExtraspecialBlock.card_finBlock
    have hK8 : Nat.card E.blockKernel = 8 := by
      rw [←E.card_normalSpace_eq E.blockKernel le_rfl]
      exact (card_of_codedSpan _ _ k14Basis_matches.1 (fun w => (hMask w).trans (k14Basis_matches.2 w))).trans rfl
    have hH256 : Nat.card H = 256 := by rw [hTop32,hK8] at hSizeTop; exact hSizeTop.symm
    have hDim := F.inner_extraspecial_k14_head_three_layers E hU hE hK8
      F.blockKernel le_rfl (show 3 ≤ normalGenerationNumber F.blockKernel by omega)
    have h13 : Module.finrank (ZMod 2) W ≤ 13 := by
      rcases hDim with hSmall | ⟨_,_,hBig⟩
      · exact hSmall.trans (by decide +kernel)
      · exact hBig.le
    have hKcap : Nat.card F.blockKernel ≤ 8192 := by
      rw [←F.card_normalSpace_eq F.blockKernel le_rfl,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
      exact Nat.pow_le_pow_right (by decide +kernel : 0 < 2) h13
    rw [hH256] at hSize
    refine ⟨hSize.symm.le.trans ((Nat.mul_le_mul_right 256 hKcap).trans (by norm_num)),?_⟩
    change 64 < Nat.card H ∧ Nat.card H ≤ 256
    rw [hH256]
    decide +kernel

end Erdos1162.CyclicBlockCoordinates
end M464

section M973
open Equiv

namespace Erdos1162

theorem transitive_six_odd_polynomial
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 6 H) :=
  (primitive_six_odd_polynomial.union
    ((three_pair_six_odd_polynomial heven).union (two_triple_six_odd_polynomial heven))).mono
      (fun _ _ _ h => transitive_six_actual_orbit_partition h)

theorem nonbinary_six_odd_polynomial
    (heven : EvenRemainderHasPolynomialForwardBounds) (W : ℕ) :
    OddFamilyPolynomialForwardBound
      (fun _ H => HasOrbitCutoff W H ∧ HasNonbinaryNonalternatingOrbit 6 H) := by
  apply (transitive_six_odd_polynomial heven).mono
  rintro n _ H ⟨_,U,u,hU,hu,_,_⟩
  exact ⟨U,hU,u,hu⟩

end Erdos1162
end M973

section M986
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

private theorem four_label_image_cases {X : Type} [Finite X] (G : Subgroup (Perm X))
    [IsPretransitive G X] (hn : ¬ IsPGroup 2 G) (e : X ≃ Fin 4) :
    numberedGroup G e = alternatingGroup (Fin 4) ∨ numberedGroup G e = ⊤ := by
  apply eq_alternatingGroup_or_top_of_not_isPGroup_two (numberedGroup G e)
  exact fun h => hn (h.of_equiv (numberedGroupEquiv G e).symm)

theorem nonbinary_eight_imprimitive_block_images (U : Subgroup (Perm (Fin 8)))
    [IsPretransitive U (Fin 8)] (hn : ¬ IsPGroup 2 U) (hp : ¬ IsPreprimitive U (Fin 8)) :
    ∃ B : Set (Fin 8), IsMinimalBlock U (0 : Fin 8) B ∧
      ((Nat.card B = 2 ∧ ∃ e : blockSystem U B ≃ Fin 4,
        numberedGroup (inducedGroup U (blockSystem U B)) e = alternatingGroup (Fin 4) ∨
        numberedGroup (inducedGroup U (blockSystem U B)) e = ⊤) ∨
      (Nat.card (blockSystem U B) = 2 ∧ ∃ e : B ≃ Fin 4,
        numberedGroup (inducedGroup (stabilizer U B) B) e = alternatingGroup (Fin 4) ∨
        numberedGroup (inducedGroup (stabilizer U B) B) e = ⊤)) := by
  obtain ⟨B,hB,h | h⟩ := nonbinary_eight_imprimitive_axes U hn hp
  · obtain ⟨hf,hs,hn⟩ := h
    let e := Finite.equivFinOfCardEq hs
    exact ⟨B,hB,Or.inl ⟨hf,e,four_label_image_cases (inducedGroup U (blockSystem U B)) hn e⟩⟩
  · obtain ⟨hf,hs,hn⟩ := h
    let := hB.isPreprimitive_inducedGroup
    let e := Finite.equivFinOfCardEq hf
    exact ⟨B,hB,Or.inr ⟨hs,e,four_label_image_cases (inducedGroup (stabilizer U B) B) hn e⟩⟩

end Erdos1162
end M986

section M1054
open Equiv MulAction

namespace Erdos1162

open WreathProduct

private theorem exists_pair_block_over_index_ten {G : Type} [Group G] [Finite G]
    (S : Subgroup G) (hS : S.index = 10) {d : ℕ} (hG : Nat.card G = 5*2^d) :
    ∃ B : Subgroup G, S ⋖ B ∧ B < ⊤ ∧ S.relIndex B = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsize := S.card_mul_index
  rw [hS,hG] at hsize
  have hsP : IsPGroup 2 S := IsPGroup.of_card_dvd_pow (n := d)
    ⟨2,by omega⟩
  obtain ⟨B,hSB⟩ := hsP.exists_le_sylow
  have hd : 2^d ∣ Nat.card B := B.pow_dvd_card_of_pow_dvd_card
    (hG.symm ▸ dvd_mul_left _ _)
  obtain ⟨j,hj⟩ := hd
  have hBsize := B.1.card_mul_index
  rw [hj,hG] at hBsize
  have hmul' : 2^d*(j*B.1.index) = 2^d*5 := by
    rw [← Nat.mul_assoc,mul_comm (2^d) 5]
    exact hBsize
  have hmul : j*B.1.index = 5 :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hmul'
  have hi : B.1.index ∣ 5 := ⟨j,by rw [mul_comm,hmul]⟩
  have hi5 : B.1.index = 5 := by
    rcases (Nat.dvd_prime Nat.prime_five).mp hi with h | h
    · have e := B.1.card_mul_index
      rw [h,mul_one,hG] at e
      have hfives : 5 ∣ Nat.card B := ⟨2^d,e⟩
      obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp B.isPGroup'
      rw [hk] at hfives
      exact False.elim ((by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow hfives))
    · exact h
  have hrel := Subgroup.relIndex_mul_index hSB
  rw [hi5,hS] at hrel
  have hrel2 : S.relIndex B.1 = 2 := by omega
  have hcov : S ⋖ B.1 := by
    refine ⟨lt_of_le_of_ne hSB (?_ : S ≠ B.1),?_⟩
    · intro h
      rw [h,Subgroup.relIndex_self] at hrel2
      omega
    · intro C hSC hCB
      have hc := Subgroup.relIndex_mul_relIndex S C B.1 hSC.le hCB.le
      rw [hrel2] at hc
      have hds : S.relIndex C ∣ 2 := ⟨C.relIndex B.1,hc.symm⟩
      rcases (Nat.dvd_prime Nat.prime_two).mp hds with h | h
      · exact hSC.not_ge (Subgroup.relIndex_eq_one.mp h)
      · rw [h] at hc
        exact hCB.not_ge (Subgroup.relIndex_eq_one.mp (by omega))
  have hb : B.1 < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro hh
    rw [hh,Subgroup.index_top] at hi5
    omega
  exact ⟨B,hcov,hb,hrel2⟩

theorem ten_pair_block_of_five_times_binary_order (U : Subgroup (Perm (Fin 10)))
    [IsPretransitive U (Fin 10)] {d : ℕ} (hU : Nat.card U = 5*2^d) :
    HasOriginalTenPairBlock U := by
  let x : Fin 10 := 0
  let S := stabilizer U x
  have hS : S.index = 10 := (index_stabilizer_of_transitive U x).trans (Nat.card_fin 10)
  obtain ⟨B,hcov,hB,hrel⟩ := exists_pair_block_over_index_ten S hS hU
  exact ⟨inferInstance,x,orbit B x,isMinimalBlock_orbit hcov hB.ne,
    (card_orbit_eq_relIndex B x).trans hrel⟩

private theorem card_two_block_scalar_wreath : Nat.card (TwoBlockWreath (ZMod 5)ˣ) = 32 := by
  let e : TwoBlockWreath (ZMod 5)ˣ ≃ (Fin 2 → (ZMod 5)ˣ) × TwoBlockTop :=
    ⟨fun w => (w.left,w.right),fun w => ⟨w.1,w.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_fun,card_five_units,Nat.card_fin,
    Nat.card_perm,Nat.card_fin]
  decide

theorem ten_affine_translation_kernel_card_or_pair
    (U : Subgroup (Perm (Fin 10))) [IsPretransitive U (Fin 10)] (R : Subgroup (Perm (Fin 5)))
    (B : ActualTwoBlockWreathChart U R) (P : Subgroup R) [P.Normal] (hP : Nat.card P = 5) :
    HasOriginalTenPairBlock U ∨
      Nat.card (((WreathProduct.map (QuotientGroup.mk' P)).comp B.hom).ker) = 25 := by
  let φ := QuotientGroup.mk' P
  let ψ := (WreathProduct.map φ).comp B.hom
  let K := ψ.ker
  let g := MonoidHom.pi (WreathProduct.kernelCoordinate B.hom φ)
  have hd := Subgroup.card_dvd_of_injective g
    (WreathProduct.pi_kernelCoordinate_injective B.injective φ)
  have hk : Nat.card K ∣ 25 := by
    have h : Nat.card (Fin 2 → φ.ker) = 25 := by
      rw [Nat.card_fun,Nat.card_fin,QuotientGroup.ker_mk',hP]
      decide
    rwa [h] at hd
  obtain ⟨j,hj⟩ := normal_prime_cycle_quotient_units_embedding (by decide : Nat.Prime 5) R P hP
  let f := (WreathProduct.map j).comp (QuotientGroup.kerLift ψ)
  have hf : Function.Injective f :=
    (WreathProduct.map_injective hj).comp (QuotientGroup.kerLift_injective ψ)
  have hq : Nat.card (U ⧸ K) ∣ 32 := by
    simpa only [card_two_block_scalar_wreath] using Subgroup.card_dvd_of_injective f hf
  obtain ⟨d,_,hq⟩ := (Nat.dvd_prime_pow (p := 2) (m := 5) Nat.prime_two).mp hq
  have hm := K.card_eq_card_quotient_mul_card_subgroup
  rw [hq] at hm
  have hfive : 5 ∣ Nat.card U := by
    have h := (stabilizer U (0 : Fin 10)).index_dvd_card
    rw [index_stabilizer_of_transitive,Nat.card_fin] at h
    exact (by decide : 5 ∣ 10).trans h
  have hpos : 0 < Nat.card K := Nat.card_pos
  have hle := Nat.le_of_dvd (by decide : 0 < 25) hk
  have hc : ∀ q : Fin 26, q.val ∣ 25 → q.val = 1 ∨ q.val = 5 ∨ q.val = 25 := by decide +kernel
  rcases hc ⟨Nat.card K,by omega⟩ hk with h | h | h
  · change Nat.card K = 1 at h
    rw [h,mul_one] at hm
    rw [hm] at hfive
    exact False.elim ((by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow hfive))
  · change Nat.card K = 5 at h
    rw [h,mul_comm] at hm
    exact Or.inl (ten_pair_block_of_five_times_binary_order U hm)
  · exact Or.inr h

namespace ActualTwoBlockWreathChart

variable {U D : Type} [Group U] [Group D] (B : ActualTwoBlockWreathChart U D)
  (P : Subgroup D) [P.Normal]

abbrev translationKernel := ((WreathProduct.map (QuotientGroup.mk' P)).comp B.hom).ker

def translationCoordinates : B.translationKernel P →* (Fin 2 → (QuotientGroup.mk' P).ker) :=
  MonoidHom.pi (WreathProduct.kernelCoordinate B.hom (QuotientGroup.mk' P))

theorem translationCoordinates_injective : Function.Injective (B.translationCoordinates P) :=
  WreathProduct.pi_kernelCoordinate_injective B.injective _

theorem translationCoordinates_surjective [Finite U] [Finite D] (hP : Nat.card P = 5)
    (h25 : Nat.card (B.translationKernel P) = 25) :
    Function.Surjective (B.translationCoordinates P) := by
  classical
  let : Fintype (B.translationKernel P) := Fintype.ofFinite _
  let : Fintype (QuotientGroup.mk' P).ker := Fintype.ofFinite _
  exact ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨B.translationCoordinates_injective P,by
      rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_fun,Nat.card_fin,
        QuotientGroup.ker_mk',hP,h25]; decide⟩).2

theorem translationCoordinates_conj (g : U) (a : B.translationKernel P) (i : Fin 2) :
    (B.translationCoordinates P (MulAut.conjNormal g a) i).val =
      (B.hom g).left i * (B.translationCoordinates P a ((B.hom g).right⁻¹ • i)).val *
        ((B.hom g).left i)⁻¹ := by
  exact congrArg (fun w : TwoBlockWreath D => w.left i)
    (WreathProduct.conj_eq_inl_of_mem_ker a.property g)

end ActualTwoBlockWreathChart

theorem ten_affine_full_translation_self_centralizing
    {U : Type} [Group U] [Finite U] (R : Subgroup (Perm (Fin 5)))
    (B : ActualTwoBlockWreathChart U R) (P : Subgroup R) [P.Normal] (hP : Nat.card P = 5)
    (h25 : Nat.card (B.translationKernel P) = 25) :
    Subgroup.centralizer (B.translationKernel P : Set U) ≤ B.translationKernel P := by
  classical
  let φ := QuotientGroup.mk' P
  have hsize : Nat.card φ.ker = 5 := (congrArg (fun S : Subgroup R => Nat.card S)
    (QuotientGroup.ker_mk' P)).trans hP
  let : Nontrivial φ.ker := Finite.one_lt_card_iff_nontrivial.mp (by rw [hsize]; decide)
  intro g hg
  have hconj (a : B.translationKernel P) : MulAut.conjNormal g a = a := by
    apply Subtype.ext
    change g*a.val*g⁻¹ = a.val
    rw [← Subgroup.mem_centralizer_iff.mp hg a.val a.property,mul_assoc,mul_inv_cancel,mul_one]
  have hright : (B.hom g).right = 1 := by
    rcases two_block_perm_eq_one_or_swap (B.hom g).right with h | hs
    · exact h
    · obtain ⟨z,hz⟩ := exists_ne (1 : φ.ker)
      let v : Fin 2 → φ.ker := fun i => if i = 0 then 1 else z
      obtain ⟨a,ha⟩ := B.translationCoordinates_surjective P hP h25 v
      have h := B.translationCoordinates_conj P g a 0
      rw [hconj a,ha,hs] at h
      have hswap : (Equiv.swap (0 : Fin 2) 1)⁻¹ • (0 : Fin 2) = 1 := by decide
      rw [hswap] at h
      have hzero : v 0 = 1 := by simp [v]
      have hone : v 1 = z := by simp [v]
      rw [hzero,hone] at h
      have hz1 : z.val = 1 := by
        have he := congrArg (fun x => ((B.hom g).left 0)⁻¹*x*(B.hom g).left 0) h.symm
        simpa only [Subgroup.coe_one,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one,one_mul] using he
      exact (hz (Subtype.ext hz1)).elim
  apply WreathProduct.mem_ker_map_comp.mpr
  refine ⟨hright,fun i => ?_⟩
  rw [QuotientGroup.ker_mk']
  rw [← centralizer_eq_self_of_card_eq_prime (by decide : Nat.Prime 5) P hP]
  apply Subgroup.mem_centralizer_iff.mpr
  intro z hz
  have hz' : z ∈ φ.ker := (QuotientGroup.ker_mk' P).symm ▸ hz
  obtain ⟨a,ha⟩ := B.translationCoordinates_surjective P hP h25 (fun _ => ⟨z,hz'⟩)
  have h := B.translationCoordinates_conj P g a i
  rw [hconj a,ha] at h
  change z = (B.hom g).left i*z*((B.hom g).left i)⁻¹ at h
  have he := congrArg (fun x => x*(B.hom g).left i) h
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using he

theorem ten_affine_full_irreducible_polynomial
    (U : Subgroup (Perm (Fin 10))) (R : Subgroup (Perm (Fin 5)))
    (B : ActualTwoBlockWreathChart U R) (P : Subgroup R) [P.Normal] (hP : Nat.card P = 5)
    (h25 : Nat.card (B.translationKernel P) = 25)
    (hmin : ∀ N : Subgroup U, N.Normal → N ≤ B.translationKernel P →
      N = ⊥ ∨ N = B.translationKernel P) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) :=
  ten_two_five_affine_minimal_polynomial U R B P hP hmin
    (ten_affine_full_translation_self_centralizing R B P hP h25)

end Erdos1162
end M1054

section M1072
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

def HasCommonCubicTwoQuartetLocalAction (U : Subgroup (Perm (Fin 8))) : Prop :=
  ∃ ht : IsPretransitive U (Fin 8), letI := ht
    ∃ (x : Fin 8) (B : Set (Fin 8)) (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4),
      Nat.card (blockSystem U B) = 2 ∧ 3 ∣ Nat.card (inducedGroup (stabilizer U B) B) ∧
        Function.Surjective (quartetTranslationCoordinates U hB hsize) ∧
        let ρ := quartetPairingWreath U hB hsize
        let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
        Nat.card (quartetCubicCore ρ f) = 3 ∧
          ∀ i j : blockSystem U B,
            (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f j).ker

def HasCommonCubicTwoQuartetOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, HasCommonCubicTwoQuartetLocalAction U ∧ ∃ u, InducesLocalAction H u U

theorem two_quartet_local_action_split (U : Subgroup (Perm (Fin 8)))
    (hU : HasTwoQuartetLocalAction U) :
    HasGraphTwoQuartetLocalAction U ∨ HasMinimalKleinTwoQuartetLocalAction U ∨
      HasCommonCubicTwoQuartetLocalAction U := by
  obtain ⟨ht,x,B,hB,hsize,hblocks,hthree⟩ := hU
  let := ht
  by_cases hf : Function.Injective (MulAction.toPermHom (stabilizer U B) B)
  · exact Or.inl ⟨ht,x,B,hB,hsize,hblocks,hthree,hf⟩
  apply Or.inr
  have hfull := twoQuartetTranslationCoordinates_surjective_of_noninjective U hB hsize hblocks hf
  let ρ := quartetPairingWreath U hB hsize
  let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  by_cases hind : ∃ i j : blockSystem U B,
      (quartetCubicCoordinate ρ f i).ker ≠ (quartetCubicCoordinate ρ f j).ker
  · obtain ⟨hmin,hcent⟩ := two_quartet_independent_klein_kernel_structure U hB hsize hblocks hfull hind
    have hself : Subgroup.centralizer (quartetTranslationKernel U hB hsize : Set U) ≤
        quartetTranslationKernel U hB hsize := by
      intro a ha
      exact hcent a (fun v hv => (Subgroup.mem_centralizer_iff.mp ha v hv).symm)
    exact Or.inl ⟨ht,x,B,hB,hsize,hblocks,hfull,hmin,hself⟩
  · have hsame (i j : blockSystem U B) :
        (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f j).ker :=
      not_ne_iff.mp fun h => hind ⟨i,j,h⟩
    exact Or.inr ⟨ht,x,B,hB,hsize,hblocks,hthree,hfull,
      two_quartet_common_cubic_core_card_three U hB hsize hblocks hthree hsame,hsame⟩

theorem two_quartet_forward_row_of_common_cubic
    (hcommon : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasCommonCubicTwoQuartetOrbit ≤
        C*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasTwoQuartetOrbit ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨A,hA,ha⟩ := graph_two_quartet_forward_row
  obtain ⟨B,hB,hb⟩ := minimal_klein_two_quartet_forward_row
  obtain ⟨C,hC,hc⟩ := hcommon
  refine ⟨A+B+C,add_nonneg (add_nonneg hA hB) hC,?_⟩
  filter_upwards [ha,hb,hc] with n ha hb hc
  let P := HasGraphTwoQuartetOrbit (n := n)
  let Q := HasMinimalKleinTwoQuartetOrbit (n := n)
  let R := HasCommonCubicTwoQuartetOrbit (n := n)
  have hmark (H : Subgroup (Perm (Fin n))) (h : HasTwoQuartetOrbit H) : (P H ∨ Q H) ∨ R H := by
    obtain ⟨U,hU,u,hu⟩ := h
    rcases two_quartet_local_action_split U hU with h | h | h
    · exact Or.inl (Or.inl ⟨U,h,u,hu⟩)
    · exact Or.inl (Or.inr ⟨U,h,u,hu⟩)
    · exact Or.inr ⟨U,h,u,hu⟩
  have hsplit (S T : Subgroup (Perm (Fin n)) → Prop) :
      subgroupFamilyRatio n (fun H => S H ∨ T H) ≤ subgroupFamilyRatio n S + subgroupFamilyRatio n T := by
    rw [← familyRatio_split n (fun H => S H ∨ T H) S]
    exact add_le_add (familyRatio_mono n (fun _ h => h.2))
      (familyRatio_mono n (fun _ h => h.1.resolve_left h.2))
  apply ((familyRatio_mono n hmark).trans (hsplit (fun H => P H ∨ Q H) R)).trans
  apply (add_le_add (hsplit P Q) (le_refl (subgroupFamilyRatio n R))).trans
  exact (add_le_add (add_le_add ha hb) hc).trans_eq (by ring)

end Erdos1162
end M1072

section M456
open Equiv MulAction

namespace Erdos1162.BinaryNormalF

open ElementaryEightModule ExtraspecialBinaryModule

private def rankSixInnerExtraspecialBases : Fin 3 → List (BitVec 8) :=
  ![[15,51,195],[3,12,48,85,149],[3,5,9,17,33,65,129]]

private theorem rankSixInnerExtraspecialBases_matches : ∀ j : Fin 3,
    (codedSpan (rankSixInnerExtraspecialBases j)).Nodup ∧
      ∀ w : BitVec 8, inMask (headTwoMasks[j.val]'(by simpa only [headTwoMasks,List.length_cons,List.length_nil] using j.isLt)).1 w = true ↔
        w ∈ codedSpan (rankSixInnerExtraspecialBases j) := by
  decide +kernel

private theorem codedSpan_card (L : List (BitVec 8)) : (codedSpan L).length = 2^L.length := by
  induction L with
  | nil => decide
  | cons a L ih => simp [codedSpan,ih,pow_succ,Nat.mul_two]

private theorem rankSixInnerExtraspecialBases_card (j : Fin 3) :
    (codedSpan (rankSixInnerExtraspecialBases j)).length = 8 ∨
      (codedSpan (rankSixInnerExtraspecialBases j)).length = 32 ∨
      (codedSpan (rankSixInnerExtraspecialBases j)).length = 128 := by
  rw [codedSpan_card]
  fin_cases j <;> norm_num [rankSixInnerExtraspecialBases]

private theorem extraspecial_head_two_card_cases (W : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hW : BinaryPermutationGeneration.Stable ExtraspecialBlock.finBlock W)
    (hHead : Nat.card W = 4 * Nat.card (binaryAugmentation ExtraspecialBlock.finBlock W)) :
    Nat.card W = 8 ∨ Nat.card W = 32 ∨ Nat.card W = 128 := by
  obtain ⟨row,hr,hrow,_⟩ := exists_headTwoMasks W hW hHead
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
  change Fin 3 at j
  have hb := rankSixInnerExtraspecialBases_matches j
  have hcard := card_of_codedSpan W (rankSixInnerExtraspecialBases j) hb.1 (fun w => (hrow w).trans (hb.2 w))
  exact hcard.symm ▸ rankSixInnerExtraspecialBases_card j

theorem degreeThirtyTwo_head_at_least_three_top_six_normalF
    (G : Subgroup (Perm (Fin 32))) [IsPretransitive G (Fin 32)]
    (F : CyclicBlockCoordinates G 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (hG : IsPGroup 2 G) (hrank : Group.rank G = 9)
    (hThree : 3 ≤ normalGenerationNumber F.blockKernel) (hRankTop : Group.rank F.blockPerm.range = 6)
    (N : Subgroup G) [N.Normal] (hN : N ≤ commutator G)
    (hnonab : ¬ ∀ x y : G ⧸ N, x*y=y*x) : HasUnitWitness N := by
  let H := F.blockPerm.range
  have hH := hG.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  obtain ⟨E,hE⟩ := exists_transitive_binary_frame_fin H hH 8 (by decide) (by simp)
  let : IsPretransitive E.blockPerm.range (Fin 8) := hE
  rw [HasUnitWitness]
  by_cases hSq : ∀ g : H, (E.blockPerm g)^2 = 1
  · have hpow (t : E.blockPerm.range) : t^2 = 1 := by
      obtain ⟨g,rfl⟩ := E.blockPerm.rangeRestrict_surjective t
      exact Subtype.ext (hSq g)
    obtain ⟨e,c,hc,he⟩ := elementaryEight_xor_chart (0 : Fin 8) (by simp) hpow
    let K := E.blockKernel
    let D := relativeBurnsideDenominator K
    let hDK : D ≤ K := relativeBurnsideDenominator_le K
    let W := E.normalSpace K le_rfl
    let A := elementaryEightLabelMap e
    let U := W.map A.toLinearMap
    have hK := (E.regular_top_rank_six_profile hH hRankTop.ge hSq).1
    have hU := elementaryEightLabelMap_stable e c hc he (E.normalSpace_stable K le_rfl)
    have hAug : (E.normalSpace D hDK).map A.toLinearMap = augmentation U := by
      rw [E.normalSpace_relativeDenominator_eq_augmentation K le_rfl]
      exact elementaryEightLabelMap_augmentation e c hc he W
    have hSize := D.relIndex_mul_card K
    rw [inf_eq_left.mpr hDK,relativeBurnside_relIndex_eq_pow_normalGen hH,hK] at hSize
    have hHead : Nat.card U = 8 * Nat.card (augmentation U) := by
      rw [←hAug,←Nat.card_congr (A.submoduleMap W).toEquiv,
        ←Nat.card_congr (A.submoduleMap (E.normalSpace D hDK)).toEquiv,
        E.card_normalSpace_eq K le_rfl,E.card_normalSpace_eq D hDK]
      exact hSize.symm
    obtain ⟨i,hi,hRow⟩ := head_three_rows U hU hHead
    rcases hi with rfl | rfl
    · have hSmall := E.regular_top_card_eq_128_of_head_row27 hSq e hRow
      have hNon : ¬ ∀ g : G, (F.blockPerm g)^2 = 1 := by
        intro hsq
        have hC := F.card_top_range_of_elementary (0 : Fin 16) hsq
        rw [Nat.card_fin] at hC
        exact (by decide : (128 : ℕ) ≠ 16) (hSmall.symm.trans hC)
      exact F.rank_nine_small_rank_six_top_normalF hG (by simp) hrank hRankTop hSmall.le
        (by omega) (fun B _ hB => by
          simpa only [Nat.card_fin] using F.normalGenerationNumber_le_card_div_four hG inferInstance hNon hB)
        N hN hnonab
    · have hUp := F.normalGen_le_of_top_module_seeds F.blockKernel le_rfl
        (E.generated_le_three_of_elementary_eight_top_with_pairs hSq
          (fun i j _ => E.regular_top_pairs_of_head_row45 e hRow i j) _
          (F.normalSpace_stable F.blockKernel le_rfl))
      exact F.rank_nine_regular45_normalF E hG (by simp) hrank hRankTop
        (le_antisymm hUp hThree) hSq e c hc he hRow N hN hnonab
  · obtain ⟨_,_,_,r,hr⟩ := E.nonelementary_top_rank_six_profile hH hRankTop.ge hSq
    let E' := E.reindex r
    have hTop : E'.blockPerm.range = ExtraspecialBlock.finBlock := by
      change (E.reindex r).blockPerm.range = _
      rw [E.reindex_range_blockPerm]
      exact hr
    have hK := (E'.extraspecial_rank_six_card_profile hH hTop hRankTop.ge).1
    let K := E'.blockKernel
    let D := relativeBurnsideDenominator K
    let hDK : D ≤ K := relativeBurnsideDenominator_le K
    let W := E'.normalSpace K le_rfl
    have hW : BinaryPermutationGeneration.Stable ExtraspecialBlock.finBlock W := by
      rw [←hTop]
      exact E'.normalSpace_stable K le_rfl
    have hAug : E'.normalSpace D hDK = binaryAugmentation ExtraspecialBlock.finBlock W := by
      rw [←hTop]
      exact E'.normalSpace_relativeDenominator_eq_augmentation K le_rfl
    have hSize := D.relIndex_mul_card K
    rw [inf_eq_left.mpr hDK,relativeBurnside_relIndex_eq_pow_normalGen hH,hK] at hSize
    have hHead : Nat.card W = 4 * Nat.card (binaryAugmentation ExtraspecialBlock.finBlock W) := by
      rw [←hAug,E'.card_normalSpace_eq K le_rfl,E'.card_normalSpace_eq D hDK]
      exact hSize.symm
    have hCases := extraspecial_head_two_card_cases W hW hHead
    rw [E'.card_normalSpace_eq K le_rfl] at hCases
    rcases hCases with hK14 | hK13 | hK12
    · exact F.rank_nine_extraspecial_k14_normalF E' hG (by simp) hrank hRankTop hThree hTop hK14 N hN hnonab
    · exact F.rank_nine_extraspecial_k13_normalF E' hG (by simp) hrank hRankTop hThree hTop hK13 N hN hnonab
    · have hLow := F.normalGen_le_two_of_inner_extraspecial_parity E' hG hTop hK12 F.blockKernel le_rfl
      omega

theorem degreeThirtyTwo_head_three_top_six_normalF : RankNineUnitWitness 3 6 := by
  intro G hG htrans hrank F hF hhead htop N _ hN hnonab
  let : IsPretransitive G (Fin 32) := htrans
  let : IsPretransitive F.blockPerm.range (Fin 16) := hF
  exact degreeThirtyTwo_head_at_least_three_top_six_normalF G F hG hrank hhead.ge htop N hN hnonab

theorem degreeThirtyTwo_head_four_top_six_normalF : RankNineUnitWitness 4 6 := by
  intro G hG htrans hrank F hF hhead htop N _ hN hnonab
  let : IsPretransitive G (Fin 32) := htrans
  let : IsPretransitive F.blockPerm.range (Fin 16) := hF
  exact degreeThirtyTwo_head_at_least_three_top_six_normalF G F hG hrank (by omega) htop N hN hnonab

end Erdos1162.BinaryNormalF
end M456

section M974
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

theorem OddFamilyPolynomialForwardBound.of_exponential_average
    {P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P n) ≤
        C*(2:ℝ)^(-c*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) :
    OddFamilyPolynomialForwardBound P := by
  intro k
  refine ⟨C * (2 : ℝ)^k,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,h,eventually_shifted_pow_le_mul_two_rpow 1 k hc]
    with n hn hrow hpoly
  intro _
  replace hpoly : ((n+1:ℕ):ℝ)^k*(2:ℝ)^(-c*n) ≤ ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-(c/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-c*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),show c*n/2+-c*n = -(c/2)*n by ring] at h
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : (2:ℝ)^(-(c/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hc.le (by norm_num))) (Nat.cast_nonneg _))
  have hp : (2:ℝ)^(-c*n) ≤ (2:ℝ)^k/((n+1:ℕ):ℝ)^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    apply hpoly.trans
    simpa using mul_le_mul_of_nonneg_left hhalf (show 0 ≤ (2:ℝ)^k by positivity)
  let S : ℝ := ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun m _ => familyRatio_nonneg m _)
  calc
    _ ≤ C * (2:ℝ)^(-c*n) / n * S := hrow
    _ ≤ C * ((2:ℝ)^k / ((n+1:ℕ):ℝ)^k) * (1+S) :=
      mul_le_mul ((div_le_self (by positivity) hnR).trans
        (mul_le_mul_of_nonneg_left hp hC)) (le_add_of_nonneg_left zero_le_one) hS (by positivity)
    _ = _ := by ring

theorem outside_direct_odd_frontier_has_marked_orbit {n W : ℕ} {H : Subgroup (Perm (Fin n))}
    (hH : OutsideDirectOddMarkerFrontier W n H) (hpacket : ¬ HasDirectMixedPacketOrbits H)
    (hcomp : ¬ HasBoundedTwoLabelComparator W H) :
    HasNaturalSymmetricFourAction H ∨
      ∃ w : ℕ, 5 ≤ w ∧ w < W ∧ HasNonbinaryNonalternatingOrbit w H := by
  apply direct_outside_profile_has_marked_orbit hH.1 hH.2.2.2 hpacket
  rintro ⟨w,hw,U,hU,u,hu⟩
  have h5 := (Finset.mem_Icc.mp hw).1
  let := natural_alternating_supergroup_isPreprimitive (by omega : 3 ≤ w) U hU
  let x : Fin w := ⟨0,by omega⟩
  have hlt := induced_transitive_width_lt_cutoff u x hu inferInstance hH.1
  exact hcomp ⟨⟨w,hlt⟩,U,hasTwoLabelComparator_of_alternating h5 U hU,u,hu⟩

theorem exists_bounded_direct_frontiers_for_subgroupCountingAsymptotic :
    ∃ W : ℕ,
      (EvenFamilyPolynomialForwardBound (fun _ H => DirectBoundedBinaryError W H ∧
        ¬ HasLargeCyclicFourPacket H ∧ ¬ HasCyclicFourProperAxis H ∧
        ¬ (∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicAxisTransitiveOrbit w H) ∧ ¬ HasShortAxisEight H) →
       EvenFamilyPolynomialForwardBound (fun n H => HasOrbitCutoff W H ∧ OutsideDirectEvenFrontier 5 n H ∧
        ¬ (∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicAxisTransitiveOrbit w H) ∧ ¬ HasShortAxisEight H ∧
        ¬ HasBoundedTwoLabelComparator W H) →
       (EvenRemainderHasPolynomialForwardBounds → OddFamilyPolynomialForwardBound
         (fun n H => OutsideDirectOddMarkerFrontier W n H ∧ ¬ HasDirectMixedPacketOrbits H ∧
           ¬ HasBoundedNonabelianPrimitiveAction W H ∧ ¬ HasBoundedTwoLabelComparator W H ∧
           ¬ HasNaturalSymmetricFourAction H ∧ ¬ HasTransitiveOrbit 6 H)) →
       SubgroupCountingAsymptotic) := by
  obtain ⟨W,hW⟩ := large_transitive_orbit_recurrence
  have hlargeEven : EvenFamilyPolynomialForwardBound
      (fun n H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) := by
    apply EvenFamilyPolynomialForwardBound.of_exponential_average (C := 3) (c := 1/256)
      (by norm_num) (by norm_num)
    filter_upwards [hW] with n hrow
    intro _
    simpa only [show -(1/256:ℝ)*n = -(n:ℝ)/256 by ring] using hrow
  let P (n : ℕ) (H : Subgroup (Perm (Fin n))) :=
    ∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicAxisTransitiveOrbit w H
  have hcyclic : EvenFamilyPolynomialForwardBound P :=
    bounded_cyclic_axis_transitive_orbit_even_polynomial W
  have hcommon := hcyclic.union degree_eight_short_axis_even_polynomial
  refine ⟨W,fun hbinary houtsideEven houtsideOdd => ?_⟩
  have hbin : EvenFamilyPolynomialForwardBound (fun _ H => DirectBoundedBinaryError W H) := by
    apply ((hcommon.union (large_cyclic_four_packet_even_polynomial.union
      cyclic_four_proper_axis_even_polynomial)).union hbinary).mono
    intro n _ H hH
    by_cases h : P n H ∨ HasShortAxisEight H
    · exact Or.inl (Or.inl h)
    by_cases hlarge : HasLargeCyclicFourPacket H
    · exact Or.inl (Or.inr (Or.inl hlarge))
    by_cases hproper : HasCyclicFourProperAxis H
    · exact Or.inl (Or.inr (Or.inr hproper))
    · exact Or.inr ⟨hH,hlarge,hproper,(not_or.mp h).1,(not_or.mp h).2⟩
  have hout : EvenFamilyPolynomialForwardBound (fun n H => HasOrbitCutoff W H ∧ OutsideDirectEvenFrontier 5 n H) := by
    apply ((hcommon.union (even_bounded_two_label_comparator_polynomial W)).union houtsideEven).mono
    intro n _ H hH
    by_cases h : P n H ∨ HasShortAxisEight H
    · exact Or.inl (Or.inl h)
    by_cases hcomp : HasBoundedTwoLabelComparator W H
    · exact Or.inl (Or.inr hcomp)
    · exact Or.inr ⟨hH.1,hH.2,(not_or.mp h).1,(not_or.mp h).2,hcomp⟩
  have heven : EvenRemainderHasPolynomialForwardBounds :=
    even_noncanonical_polynomial_of_binary_and_outside_frontier
      (even_family_polynomial_of_orbitCutoff W hlargeEven hbin)
      (even_family_polynomial_of_orbitCutoff W hlargeEven hout)
  have hmixed : OddFamilyPolynomialForwardBound (fun _ H => HasDirectMixedPacketOrbits H) := by
    apply OddFamilyPolynomialForwardBound.of_exponential_average (C := 4) (c := 1/320)
      (by norm_num) (by norm_num)
    simpa only [show ∀ n : ℕ, -(1/320:ℝ)*n = -(n:ℝ)/320 by intro n; ring] using mixed_packet_recurrence
  have houtOdd : OddFamilyPolynomialForwardBound (OutsideDirectOddMarkerFrontier W) := by
    apply odd_outside_marker_of_comparator_residue W heven
    apply ((hmixed.union (natural_symmetric_four_odd_polynomial heven)).union
      ((transitive_six_odd_polynomial heven).union (houtsideOdd heven))).mono
    rintro n _ H ⟨hH,hprim,hcomp⟩
    by_cases hm : HasDirectMixedPacketOrbits H
    · exact Or.inl (Or.inl hm)
    by_cases hS4 : HasNaturalSymmetricFourAction H
    · exact Or.inl (Or.inr hS4)
    by_cases hSix : HasTransitiveOrbit 6 H
    · exact Or.inr (Or.inl hSix)
    · exact Or.inr (Or.inr ⟨hH,hm,hprim,hcomp,hS4,hSix⟩)
  have hlargeOdd : OddFamilyPolynomialForwardBound (fun n H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) := by
    apply OddFamilyPolynomialForwardBound.of_exponential_average (C := 3) (c := 1/256)
      (by norm_num) (by norm_num)
    simpa only [show ∀ n : ℕ, -(1/256:ℝ)*n = -(n:ℝ)/256 by intro n; ring] using hW
  have hoddBounded := odd_noncanonical_bounded_polynomial_of_outside_marker W heven hbin houtOdd
  have hodd : OddFamilyPolynomialForwardBound (fun n H => H ∉ Set.range (configurationEmbedding n)) := by
    apply (hoddBounded.union hlargeOdd).mono
    intro n _ H hH
    by_cases h : ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H
    · exact Or.inr h
    · exact Or.inl ⟨orbitCutoff_of_no_large_transitiveOrbit H h,hH⟩
  apply subgroupCountingAsymptotic_of_parity_forward_bounds heven
  obtain ⟨C,hC,hrow⟩ := hodd 2
  refine ⟨C,hC,hrow.mono fun n hrow hn => ?_⟩
  have hm := familyRatio_mono n
    (P := fun H => H ∉ Set.range (configurationRealization n) ∧ ¬negligibleSubgroupCases n H)
    (Q := fun H => H ∉ Set.range (configurationEmbedding n)) (fun H h hH => by
      obtain ⟨x,rfl⟩ := hH
      exact h.1 ⟨x.val,(configurationEmbedding_eq_realization n x).symm⟩)
  apply (hm.trans (hrow hn)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_range_succ]
  linarith [familyRatio_nonneg n (fun _ => True)]

end Erdos1162
end M974

section M988
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

theorem nonbinary_eight_orbit_cases {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : HasNonbinaryNonalternatingOrbit 8 H) :
    (∃ U : Subgroup (Perm (Fin 8)), IsPreprimitive U (Fin 8) ∧ ∃ u, InducesLocalAction H u U) ∨
      HasAlternatingFourPairOrbit H ∨ HasTwoQuartetOrbit H := by
  obtain ⟨U,u,ht,hu,hn,_⟩ := h
  let := ht
  by_cases hp : IsPreprimitive U (Fin 8)
  · exact Or.inl ⟨U,hp,u,hu⟩
  obtain ⟨B,hB,h | h⟩ := nonbinary_eight_imprimitive_block_images U hn hp
  · obtain ⟨hf,e,he⟩ := h
    exact Or.inr (Or.inl ⟨U,⟨ht,B,hB,hf,e,he.elim (fun h => h.ge) (fun h => h ▸ le_top)⟩,u,hu⟩)
  · obtain ⟨hs,e,he⟩ := h
    refine Or.inr (Or.inr ⟨U,⟨ht,0,B,hB,(Nat.card_congr e).trans (Nat.card_fin 4),hs,?_⟩,u,hu⟩)
    rw [← card_numberedGroup (G := inducedGroup (stabilizer U B) B) (e := e)]
    rcases he with he | he
    · rw [he,nat_card_alternatingGroup,Nat.card_fin]
      decide
    · rw [he,Subgroup.card_top,Nat.card_perm,Nat.card_fin]
      decide

theorem nonbinary_eight_forward_row_of_two_quartets
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2))
    (hTwo : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasTwoQuartetOrbit ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasNonbinaryNonalternatingOrbit 8) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨A,hA,ha⟩ := primitive_eight_forward_row hcoarse
  obtain ⟨B,hB,hb⟩ := alternating_four_pair_forward_row hcoarse
  obtain ⟨C,hC,hc⟩ := hTwo
  refine ⟨A+(B+C),add_nonneg hA (add_nonneg hB hC),?_⟩
  filter_upwards [ha,hb,hc] with n ha hb hc
  let P (H : Subgroup (Perm (Fin n))) := ∃ U : Subgroup (Perm (Fin 8)),
    IsPreprimitive U (Fin 8) ∧ ∃ u, InducesLocalAction H u U
  let Q (H : Subgroup (Perm (Fin n))) := HasAlternatingFourPairOrbit H
  let R (H : Subgroup (Perm (Fin n))) := HasTwoQuartetOrbit H
  have hQR : subgroupFamilyRatio n (fun H => Q H ∨ R H) ≤
      subgroupFamilyRatio n Q + subgroupFamilyRatio n R := by
    rw [← familyRatio_split n (fun H => Q H ∨ R H) Q]
    exact add_le_add (familyRatio_mono n (fun _ h => h.2))
      (familyRatio_mono n (fun _ h => h.1.resolve_left h.2))
  apply (familyRatio_mono n fun _ h => nonbinary_eight_orbit_cases h).trans
  rw [← familyRatio_split n (fun H => P H ∨ Q H ∨ R H) P]
  apply (add_le_add ((familyRatio_mono n (fun _ h => h.2)).trans ha)
    (((familyRatio_mono n (fun _ h => h.1.resolve_left h.2)).trans hQR).trans
      (add_le_add hb hc))).trans_eq
  ring

end Erdos1162
end M988

section M1056
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

def ActualTwoBlockWreathChart.mapComponent {U D R : Type}
    [Group U] [Group D] [Group R] (B : ActualTwoBlockWreathChart U D) (e : D ≃* R) :
    ActualTwoBlockWreathChart U R where
  hom := (WreathProduct.map e.toMonoidHom).comp B.hom
  injective := (WreathProduct.map_injective e.injective).comp B.injective
  top_surjective := B.top_surjective
  full_component i r := by
    obtain ⟨a,ha⟩ := B.full_component i (e.symm r)
    exact ⟨⟨a.val,a.property⟩,(congrArg e ha).trans (e.apply_symm_apply r)⟩

private theorem fixed_five_pair_ten_polynomials (U : Subgroup (Perm (Fin 10)))
    (h : HasOriginalTenPairBlock U) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U)) := by
  have h' : HasOriginalFivePairTenModel U := h
  exact ⟨five_pair_ten_even_polynomial.mono (fun _ _ _ h => ⟨U,h',h⟩),
    fun heven => (five_pair_ten_odd_polynomial heven).mono (fun _ _ _ h => ⟨U,h',h⟩)⟩

private theorem fixed_two_five_affine_ten_polynomials (U : Subgroup (Perm (Fin 10)))
    [IsPretransitive U (Fin 10)] (R : Subgroup (Perm (Fin 5)))
    (B : ActualTwoBlockWreathChart U R) (P : Subgroup R) [P.Normal] (hP : Nat.card P = 5) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U)) := by
  classical
  rcases ten_affine_translation_kernel_card_or_pair U R B P hP with hpair | h25
  · exact fixed_five_pair_ten_polynomials U hpair
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨e,ψ,hψ,hconj⟩ := five_cycle_scalar_chart R P hP
  let j : ψ.ker ≃* P := MulEquiv.subgroupCongr hψ
  let e' := j.trans e
  have hτ (r : R) (k : ψ.ker) : (e' (MulAut.conjNormal r k)).toAdd =
      affineFiveScalarRepresentation (ψ r) (e' k).toAdd := by
    have hc : j (MulAut.conjNormal r k) = MulAut.conjNormal r (j k) := Subtype.ext rfl
    change (e (j (MulAut.conjNormal r k))).toAdd = _
    rw [hc]
    exact hconj r (j k)
  let K := ((WreathProduct.map ψ).comp B.hom).ker
  have hK : K = B.translationKernel P := by
    ext u
    change u ∈ ((WreathProduct.map ψ).comp B.hom).ker ↔
      u ∈ ((WreathProduct.map (QuotientGroup.mk' P)).comp B.hom).ker
    rw [mem_ker_map_comp,mem_ker_map_comp,hψ,QuotientGroup.ker_mk']
  let φ := QuotientGroup.kerLift ((WreathProduct.map ψ).comp B.hom)
  let ρ := wreathCoordinateRepresentation φ affineFiveScalarRepresentation
  by_cases hirr : ∀ M : Subrepresentation ρ, M.toSubmodule = ⊥ ∨ M.toSubmodule = ⊤
  · have hmin (L : Subgroup U) (hLn : L.Normal) (hL : L ≤ B.translationKernel P) :
        L = ⊥ ∨ L = B.translationKernel P := by
      let := hLn
      rw [← hK] at hL ⊢
      exact two_block_translation_minimal_of_scalar_irreducible R B ψ e' hτ hirr L hL
    obtain ⟨hev,hod⟩ := ten_affine_full_irreducible_polynomial U R B P hP h25 hmin
    exact ⟨hev,fun _ => hod⟩
  · push Not at hirr
    obtain ⟨M,hm,hM⟩ := hirr
    have hTop (i j : Fin 2) : ∃ q : U ⧸ K, (φ q).right • i = j := by
      obtain ⟨u,hu⟩ := B.top_surjective (Equiv.swap i j)
      refine ⟨QuotientGroup.mk' K u,?_⟩
      change (B.hom u).right i = j
      change (B.hom u).right = Equiv.swap i j at hu
      rw [hu,Equiv.swap_apply_left]
    obtain ⟨f,hf⟩ := two_five_affine_scalar_comparator_of_reducible φ
      (QuotientGroup.kerLift_injective _) hTop (Nat.card_fin 2) M hm hM
    obtain ⟨D,hD⟩ := two_block_affine_character_comparison R B ψ e' hτ
    obtain ⟨C,hC,hrow⟩ := ten_six_weighted_comparison_forward_row U f.range D (fun b J => by
      have h := hD b J
      rwa [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at h)
    exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average (c := 1/256) hC (by norm_num)
      (hrow.mono fun _ h _ => h),
      fun _ => ten_odd_polynomial_of_exponential_average (c := 1/256) hC (by norm_num) hrow⟩

private theorem fixed_two_five_ten_polynomials (U : Subgroup (Perm (Fin 10)))
    (h : HasOriginalTenFiveBlock U) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U)) := by
  obtain ⟨hU,x,D,hD,hF,hT⟩ := h
  let := hU
  rcases original_ten_five_block_comparator_or_normal_cycle U hD hF with hc | ⟨P,hPn,hP⟩
  · obtain ⟨he,ho⟩ := ten_two_label_comparator_polynomial U hc
    exact ⟨he,fun _ => ho⟩
  · let := hPn
    let eF := Finite.equivFinOfCardEq hF
    let L := inducedGroup (stabilizer U D) D
    let R := numberedGroup L eF
    let e : L ≃* R := numberedGroupEquiv L eF
    let B := (hD.actualTwoBlockWreathChart hT).mapComponent e
    let P' := P.map e.toMonoidHom
    let : P'.Normal := hPn.map e.toMonoidHom e.surjective
    have hP' : Nat.card P' = 5 := (Subgroup.card_map_of_injective e.injective).trans hP
    exact fixed_two_five_affine_ten_polynomials U R B P' hP'

private theorem fixed_transitive_ten_polynomials (U : Subgroup (Perm (Fin 10)))
    [IsPretransitive U (Fin 10)] :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U)) := by
  rcases transitive_ten_actual_block_partition U with hp | hpair | hfive
  · exact ⟨fixed_primitive_ten_even_polynomial U hp, fun heven => fixed_primitive_ten_odd_polynomial heven U hp⟩
  · exact fixed_five_pair_ten_polynomials U hpair
  · exact fixed_two_five_ten_polynomials U hfive

theorem transitive_ten_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 10 H) := by
  let T := {U : Subgroup (Perm (Fin 10)) // IsPretransitive U (Fin 10)}
  apply (even_family_polynomial_exists_finite
    (fun t : T => fun _ H => ∃ u, InducesLocalAction H u t.val)
    (fun t => by
      let := t.property
      exact (fixed_transitive_ten_polynomials t.val).1)).mono
  rintro _ _ H ⟨U,hU,u,hu⟩
  exact ⟨⟨U,hU⟩,u,hu⟩

theorem transitive_ten_odd_polynomial (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 10 H) := by
  let T := {U : Subgroup (Perm (Fin 10)) // IsPretransitive U (Fin 10)}
  apply (odd_family_polynomial_exists_finite
    (fun t : T => fun _ H => ∃ u, InducesLocalAction H u t.val)
    (fun t => by
      let := t.property
      exact (fixed_transitive_ten_polynomials t.val).2 heven)).mono
  rintro _ _ H ⟨U,hU,u,hu⟩
  exact ⟨⟨U,hU⟩,u,hu⟩

end Erdos1162
end M1056

section M1073
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

private theorem common_cubic_two_quartet_local_action_forward_row (U : Subgroup (Perm (Fin 8)))
    (hU : HasCommonCubicTwoQuartetLocalAction U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨ht,x,B,hB,hsize,hblocks,hthree,_,hN,hsame⟩ := hU
  let := ht
  obtain ⟨f,hf⟩ := two_quartet_common_cubic_quotient_has_faithful_five_label_action
    U hB hsize hblocks hthree hsame
  obtain ⟨V,D,hcount⟩ := two_quartet_common_type_cold_quotient_maps_le U hB hsize hblocks hN f hf
  exact eight_weighted_binary_cold_forward_row U V D (Nat.cast_nonneg _) hcount hcoarse

theorem common_cubic_two_quartet_forward_row
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasCommonCubicTwoQuartetOrbit ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := {U : Subgroup (Perm (Fin 8)) // HasCommonCubicTwoQuartetLocalAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  choose K hK hrow using fun t : T => common_cubic_two_quartet_local_action_forward_row t.val t.property hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasCommonCubicTwoQuartetOrbit H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨U,hU,u,hu⟩ := H.property
    exact ⟨⟨U,hU⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos _).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

theorem two_quartet_forward_row
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasTwoQuartetOrbit ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m :=
  two_quartet_forward_row_of_common_cubic (common_cubic_two_quartet_forward_row hcoarse)

end Erdos1162
end M1073

section M458
open Equiv MulAction

namespace Erdos1162.BinaryNormalF

theorem degreeThirtyTwo_excess_one_normalF
    (G : Subgroup (Perm (Fin 32))) (hG : IsPGroup 2 G)
    (htrans : ∀ x y : Fin 32, ∃ g : G, g.val x = y) (hexcess : HasExcess G 32 1)
    (N : Subgroup G) [N.Normal] (hquot : Group.rank (G ⧸ N) = Group.rank G)
    (hnonab : ¬ ∀ a b : G ⧸ N, a*b=b*a) : HasUnitWitness N :=
  hasUnitWitness_of_excess_one degreeThirtyTwo_elementary_rank_nine_normalF
    degreeThirtyTwo_head_four_top_six_normalF degreeThirtyTwo_head_three_top_six_normalF
    degreeThirtyTwo_head_four_top_five_normalF excessClassificationAtDegree_thirtyTwo
    G hG ⟨htrans⟩ hexcess N hquot hnonab

def ExcessTwoQuotientLogBoundAtDegreeThirtyTwo : Prop :=
  ∀ (G : Subgroup (Perm (Fin 32))), IsPGroup 2 G →
    (∀ x y : Fin 32, ∃ g : G, g.val x = y) → HasExcess G 32 2 →
    ∀ (N : Subgroup G) [N.Normal], (¬ ∀ a b : G ⧸ N, a*b=b*a) →
      HasQuotientLogBound (G ⧸ N) (5/4) 16 8

theorem normalFTarget_degree_thirty_two_of_excess_two
    (hTwo : ExcessTwoQuotientLogBoundAtDegreeThirtyTwo) : QuotientLogBoundAtDegree 32 := by
  intro G hG htrans i hi hexcess N hN hnonab hquot
  let : N.Normal := hN
  have hHalf : ((32 : ℕ) : ℝ)/2 = 16 := by norm_num
  have hQuarter : ((32 : ℕ) : ℝ)/4 = 8 := by norm_num
  rcases hi with rfl | rfl
  · have h := degreeThirtyTwo_excess_one_normalF G hG htrans hexcess N (hquot rfl) hnonab
    rw [HasUnitWitness] at h
    obtain ⟨V,hV,hC,hZ⟩ := h
    exact ⟨V,1,hV,Or.inr (Or.inl ⟨rfl,rfl⟩),by rw [hHalf,one_mul]; exact hC,by rw [hQuarter]; exact hZ⟩
  · obtain ⟨V,hV,hC,hZ⟩ := hTwo G hG htrans hexcess N hnonab
    exact ⟨V,5/4,hV,Or.inr (Or.inr ⟨rfl,rfl⟩),by rw [hHalf]; exact hC,by rw [hQuarter]; exact hZ⟩

end Erdos1162.BinaryNormalF
end M458

section M465
open Equiv MulAction

namespace Erdos1162.BinaryNormalF

private theorem logb_card_le {A B : Type} [Finite A] [Finite B] [Nonempty A]
    (h : Nat.card A ≤ Nat.card B) : Real.logb 2 (Nat.card A : ℝ) ≤ Real.logb 2 (Nat.card B : ℝ) :=
  Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (Nat.card_pos (α := A)))
    (by exact_mod_cast h)

theorem degreeThirtyTwo_full_top_logs_descend_derived_intersection {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] {e : ℝ} (he : 0 ≤ e)
    (h : let L := N ⊓ commutator G
      commutatorLog (⊤ : Subgroup (G ⧸ L)) + e*centralizerLog (⊤ : Subgroup (G ⧸ L)) ≤ 16 ∧
        centralizerLog (⊤ : Subgroup (G ⧸ L)) ≤ 8) :
    commutatorLog (⊤ : Subgroup (G ⧸ N)) + e*centralizerLog (⊤ : Subgroup (G ⧸ N)) ≤ 16 ∧
      centralizerLog (⊤ : Subgroup (G ⧸ N)) ≤ 8 := by
  let L := N ⊓ commutator G
  let q : G ⧸ L →* G ⧸ N := QuotientGroup.lift L (QuotientGroup.mk' N) (by
    rw [QuotientGroup.ker_mk']
    exact inf_le_left)
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N x
    exact ⟨QuotientGroup.mk' L g,rfl⟩
  have hD : Nat.card (commutator (G ⧸ N)) ≤ Nat.card (commutator (G ⧸ L)) := by
    rw [←map_commutator_of_surjective hq]
    exact Nat.le_of_dvd Nat.card_pos ((commutator (G ⧸ L)).card_map_dvd q)
  have hComm : commutatorLog (⊤ : Subgroup (G ⧸ N)) ≤ commutatorLog (⊤ : Subgroup (G ⧸ L)) := by
    simp only [commutatorLog_top]
    exact logb_card_le hD
  have hCent : centralizerLog (⊤ : Subgroup (G ⧸ N)) ≤ centralizerLog (⊤ : Subgroup (G ⧸ L)) := by
    simp only [centralizerLog_top]
    exact logb_card_le (card_center_quotient_le_card_center_quotient_inf_commutator N)
  exact ⟨(add_le_add hComm (mul_le_mul_of_nonneg_left hCent he)).trans h.1,hCent.trans h.2⟩

private theorem rank_ten_full_top_logs_of_card_caps {Q : Type} [Group Q] [Finite Q] (d z : ℕ)
    (hD : Nat.card (commutator Q) ≤ 2^d) (hZ : Nat.card (Subgroup.center Q) ≤ 2^z)
    (hBudget : (d : ℝ) + (5/4 : ℝ)*z ≤ 16) (hz8 : z ≤ 8) :
    commutatorLog (⊤ : Subgroup Q) + (5/4 : ℝ)*centralizerLog (⊤ : Subgroup Q) ≤ 16 ∧
      centralizerLog (⊤ : Subgroup Q) ≤ 8 := by
  obtain ⟨hd,hz⟩ := top_logs_le_of_card_bounds hD hZ
  exact ⟨(add_le_add hd (mul_le_mul_of_nonneg_left hz (by norm_num))).trans hBudget,
    hz.trans (by exact_mod_cast hz8)⟩

private theorem rank_ten_nonelementary_derived_top_logs
    (G : Subgroup (Perm (Fin 32))) [IsPretransitive G (Fin 32)]
    (F : CyclicBlockCoordinates G 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (hG : IsPGroup 2 G) (hrank : Group.rank G = 10)
    (hNon : ¬ ∀ g : G, (F.blockPerm g)^2 = 1)
    (N : Subgroup G) [N.Normal] (hN : N ≤ commutator G)
    (hnonab : ¬ ∀ x y : G ⧸ N, x*y=y*x) :
    commutatorLog (⊤ : Subgroup (G ⧸ N)) + (5/4 : ℝ)*centralizerLog (⊤ : Subgroup (G ⧸ N)) ≤ 16 ∧
      centralizerLog (⊤ : Subgroup (G ⧸ N)) ≤ 8 := by
  let H := F.blockPerm.range
  let beta := F.blockPerm.rangeRestrict
  have hbeta := F.blockPerm.rangeRestrict_surjective
  let M := N.map beta
  let : M.Normal := Subgroup.Normal.map inferInstance beta hbeta
  let Q := G ⧸ N
  let Z := Subgroup.center Q
  let q := QuotientGroup.mk' N
  let f := binaryRetainedTopMap beta N
  have hf := binaryRetainedTopMap_surjective beta hbeta N
  have hbker : beta.ker = F.blockKernel := F.blockPerm.ker_rangeRestrict
  have hker : f.ker = F.blockKernel.map q := (binaryRetainedTopMap_ker beta N).trans (by rw [hbker])
  have hBound (A : Subgroup G) [A.Normal] (hA : A ≤ F.blockKernel) : normalGenerationNumber A ≤ 4 := by
    simpa only [Nat.card_fin] using F.normalGenerationNumber_le_card_div_four hG inferInstance hNon hA
  obtain ⟨hKrank,hTopRank⟩ := F.rank_ten_nonelementary_pair_ranks hG hrank hNon
  have hAb := F.rank_ten_nonelementary_source_abelianization_card hG hrank hKrank hTopRank
  have hQAb := (abelianization_card_eq_of_quotient_le_commutator N hN).trans hAb
  obtain ⟨hTotal,_,hTopSmall⟩ := F.rank_ten_nonelementary_source_card_bounds hG hKrank hTopRank
  have hTopQuot : Nat.card (H ⧸ M) ≤ 256 :=
    (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective M)).trans hTopSmall
  by_cases hKsmall : Nat.card f.ker ≤ 256
  · have hQ : Nat.card Q ≤ 1024*64 := calc
      _ = Nat.card f.ker * Nat.card (H ⧸ M) := (Subgroup.card_ker_mul_card_of_surjective hf).symm
      _ ≤ 256*256 := Nat.mul_le_mul hKsmall hTopQuot
      _ = _ := by norm_num
    have hD := commutator_card_le_of_card_and_abelianization_lower 1024 64 hQAb.ge hQ (by norm_num)
    have hZ := F.quotient_center_card_le_256_of_rank_six_top hG hTopRank N
      (fun h => hnonab h.is_comm.comm)
    exact rank_ten_full_top_logs_of_card_caps 6 8 hD hZ (by norm_num) (by decide)
  have hKLarge : 256 < Nat.card (F.blockKernel.map q) := hker ▸ lt_of_not_ge hKsmall
  have hZlarge := F.quotient_center_card_le_pow_of_large_surviving_kernel hG N hKLarge 4 hBound
  have hOrder := N.card_mul_index
  change Nat.card N * Nat.card Q = Nat.card G at hOrder
  by_cases hBot : N = ⊥
  · have hQ : Nat.card Q ≤ 1024*4096 := by
      rw [hBot,Subgroup.card_bot,one_mul] at hOrder
      exact hOrder.le.trans hTotal
    have hD := commutator_card_le_of_card_and_abelianization_lower 1024 4096 hQAb.ge hQ (by norm_num)
    have hPre := F.center_preimage_le_kernel_of_surviving_kernel_gt_256 hG N hKLarge
    have hZK : Subgroup.center G ≤ F.blockKernel := by
      intro g hg
      apply hPre
      exact Subgroup.map_center_le_center (QuotientGroup.mk'_surjective N) ⟨g,hg,rfl⟩
    have hZZ := F.center_inter_pair_kernel_card_le_two
    rw [inf_eq_left.mpr hZK] at hZZ
    let e : (G ⧸ N) ≃* G := (QuotientGroup.quotientMulEquivOfEq hBot).trans QuotientGroup.quotientBot
    have hZ : Nat.card Z ≤ 2 := (Nat.card_congr (Subgroup.centerCongr e).toEquiv).le.trans hZZ
    exact rank_ten_full_top_logs_of_card_caps 12 1 hD hZ (by norm_num) (by decide)
  · have hQ : Nat.card Q ≤ 1024*2048 := by
      have hN2 : 2 ≤ Nat.card N := N.one_lt_card_iff_ne_bot.mpr hBot
      have h := Nat.mul_le_mul_right (Nat.card Q) hN2
      omega
    have hD := commutator_card_le_of_card_and_abelianization_lower 1024 2048 hQAb.ge hQ (by norm_num)
    exact rank_ten_full_top_logs_of_card_caps 11 4 hD hZlarge (by norm_num) (by decide)

theorem degreeThirtyTwo_excess_two_normalF : ExcessTwoQuotientLogBoundAtDegreeThirtyTwo := by
  intro G hG htrans hExcess N hNormal hnonab
  let : IsPretransitive G (Fin 32) := ⟨htrans⟩
  let : N.Normal := hNormal
  let : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨A,hA,hArank⟩ := hExcess.1
  let : A.Normal := hA
  have hA10 : 10 ≤ normalGenerationNumber A := by
    norm_num at hArank
    exact_mod_cast hArank.ge
  have hG10 : 10 ≤ Group.rank G := by
    by_cases hFull : A = ⊤
    · rwa [hFull,normalGenerationNumber_top_eq_rank] at hA10
    · exact ten_le_rank_of_nine_le_normalGenerationNumber_of_card_eq_thirtyTwo G hG (by simp) A hFull (by omega)
  have hRank : Group.rank G = 10 := by
    have hUpper := hExcess.2 ⊤ inferInstance
    rw [normalGenerationNumber_top_eq_rank] at hUpper
    norm_num at hUpper
    exact le_antisymm (by exact_mod_cast hUpper) hG10
  obtain ⟨F,hF⟩ := exists_transitive_binary_frame_fin G hG 16 (by decide) (by simp)
  let : IsPretransitive F.blockPerm.range (Fin 16) := hF
  by_cases hSq : ∀ g : G, (F.blockPerm g)^2 = 1
  · have hpow (t : F.blockPerm.range) : t^2 = 1 := by
      obtain ⟨g,rfl⟩ := F.blockPerm.rangeRestrict_surjective t
      exact Subtype.ext (hSq g)
    exact F.elementary_top_normalF32 hG (show 9 ≤ Group.rank G by omega) hpow N hnonab
      (e := 5/4) (by norm_num) le_rfl
  · let L := N ⊓ commutator G
    have hLnonab : ¬ ∀ x y : G ⧸ L, x*y=y*x := by
      intro hc
      apply hnonab
      have hC : commutator G ≤ L := Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
        (IsMulCommutative.of_comm hc)
      exact (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr (hC.trans inf_le_left)).is_comm.comm
    have hL := rank_ten_nonelementary_derived_top_logs G F hG hRank hSq L inf_le_right hLnonab
    obtain ⟨hC,hZ⟩ := degreeThirtyTwo_full_top_logs_descend_derived_intersection N
      (e := 5/4) (by norm_num) hL
    exact ⟨⊤,inferInstance,hC,hZ⟩

theorem normalFTarget_degree_thirty_two : QuotientLogBoundAtDegree 32 :=
  normalFTarget_degree_thirty_two_of_excess_two degreeThirtyTwo_excess_two_normalF

end Erdos1162.BinaryNormalF
end M465

section M673
open Equiv Filter MulAction

namespace Erdos1162

open BinaryNormalF BinaryPositiveEpimorphism

theorem canonical_binary_fixed_word_of_normalF32 (C : ℕ)
    (hF32 : QuotientLogBoundAtDegree 32) :
    CanonicalBinaryFixedWordBound C
      ((surjCountExponent C : ℝ) + (3+2^(2^C)+C^2 : ℕ) + ((2^C.factorial : ℕ)+1)) :=
  canonical_binary_fixed_word_of_remaining_degree_bounds C excessClassificationAtDegree_thirtyTwo
    normalFTarget_degree_sixteen hF32 binary_degreeThirtyTwo_normalWidth_nine binary_degreeThirtyTwo_normalWidth_ten

theorem ordinary_coarse_count_of_normalF32 (hF32 : QuotientLogBoundAtDegree 32)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤
      (2:ℝ)^((1/16+δ)*(n:ℝ)^2) := by
  apply ordinary_coarse_count_of_canonical_binary_words _ δ hδ
  intro C
  exact ⟨_,by positivity,canonical_binary_fixed_word_of_normalF32 C hF32⟩

theorem ordinary_coarse_count (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤
      (2:ℝ)^((1/16+δ)*(n:ℝ)^2) :=
  ordinary_coarse_count_of_normalF32 normalFTarget_degree_thirty_two δ hδ

end Erdos1162
end M673

section M676
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

theorem bounded_sixteen_affine_block_forward_row (W : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedSixteenAffineBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) :=
  bounded_sixteen_affine_block_forward_row_of_eight_action W
    ⟨generalLinearGroupToPerm,generalLinearGroupToPerm_injective⟩ ordinary_coarse_count

end Erdos1162
end M676

section M677
open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

def HasSixtyFourAffineBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w), letI := ht
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ Nat.card B = 64 ∧
      ∃ N : Subgroup (inducedGroup (stabilizer U B) B), N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N ∧
        ∀ M : Subgroup (inducedGroup (stabilizer U B) B), M.Normal → M ≤ N → M = ⊥ ∨ M = N

def HasBoundedSixtyFourAffineBlockAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : ℕ, w < W ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasSixtyFourAffineBlockAction U ∧ ∃ u, InducesLocalAction H u U

private theorem affineSixtyFour_factor_budget :
    affineWreathOrderBudget (2^21 * 3^4 * 5 * 7^2 * 31) ≤ 15 := by
  repeat rw [affineWreathOrderBudget_mul (by norm_num) (by norm_num)]
  have h5 := affineWreathOrderBudget_prime_pow (by decide : Nat.Prime 5) 1
  have h31 := affineWreathOrderBudget_prime_pow (by decide : Nat.Prime 31) 1
  simp only [pow_one,Nat.cast_one,mul_one] at h5 h31
  rw [affineWreathOrderBudget_prime_pow Nat.prime_two,
    affineWreathOrderBudget_prime_pow Nat.prime_three,h5,
    affineWreathOrderBudget_prime_pow (by decide : Nat.Prime 7),h31]
  norm_num [affinePrimeFactorWeight]

theorem sixty_four_affine_block_local_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : HasSixtyFourAffineBlockAction U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  obtain ⟨ht,x,B,hB,hsize,N,hN,hne,hcomm,hmin⟩ := hU
  let := ht
  let := hN
  let := hcomm
  let s := Nat.card (blockSystem U B)
  have hs : 2 ≤ s := hB.two_le_card_blockSystem
  have hw : 64*s = w := by simpa only [hsize,Nat.card_fin,s] using hB.card_mul_card_blockSystem
  have hw₂ : w/2 = 32*s := by omega
  have hw₂' : ((w/2:ℕ):ℝ) = 32*(s:ℝ) := by exact_mod_cast hw₂
  let x₀ : B := ⟨x,hB.mem⟩
  have hcard := primitive_affine_sixty_four_card_dvd hB.isPreprimitive_inducedGroup x₀ N hne hmin hsize
  have hbudget : affineWreathOrderBudget (Nat.card (inducedGroup (stabilizer U B) B)) ≤ 15 :=
    (affineWreathOrderBudget_mono_of_dvd (by norm_num) hcard).trans affineSixtyFour_factor_budget
  obtain ⟨L,C,k,hC,hcount⟩ := original_block_weighted_top_comparison U hB
  let η : ℝ := ((s:ℝ)/2)*15
  have hη : (((s:ℝ)/2)*affineWreathOrderBudget (Nat.card (inducedGroup (stabilizer U B) B))) ≤ η :=
    mul_le_mul_of_nonneg_left hbudget (by positivity)
  have hgap : (1/8:ℝ) ≤ ((w/2:ℕ):ℝ)/4-η-(s:ℝ)/8 := by
    rw [hw₂']
    dsimp only [η]
    linarith only [show (2:ℝ) ≤ s by exact_mod_cast hs]
  have hcount' (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        C*((b+1:ℕ):ℝ)^k*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J L) := by
    apply (hcount b J).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _))
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence w s k U L C η hC
    (by linarith only [hgap]) (Filter.Eventually.of_forall hcount') ordinary_coarse_count
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence (by omega) U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos b).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by linarith only [hgap]) (Nat.cast_nonneg _)

theorem bounded_sixty_four_affine_block_forward_row (W : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedSixtyFourAffineBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // HasSixtyFourAffineBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T => sixty_four_affine_block_local_forward_row t.2.val t.2.property
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedSixtyFourAffineBlockAction W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun H J he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162
end M677

section M794
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local instance exactAxisColdHot_finiteExactAxisHom {A B : Type*} [Monoid A] [Monoid B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

private def ExactAxisOver {b w : ℕ} (U : Subgroup (Perm (Fin w))) (N : Subgroup U)
    (P : Subgroup (Perm (Fin b)) → Prop) (H : Subgroup (Perm (Fin (b+w)))) : Prop :=
  ∃ u, ∃ hu : InducesLocalAction H u U,
    localKernel H u U = N ∧ P (inducedExterior u U ⟨H,hu⟩)

private theorem card_inducesLocalAction_exact_axis_over_le {b w : ℕ}
    (u : Fin w ↪ Fin (b+w)) (U : Subgroup (Perm (Fin w))) (N : Subgroup U) [N.Normal]
    (P : Subgroup (Perm (Fin b)) → Prop) :
    Nat.card {H : {H // InducesLocalAction H u U} //
      localKernel H.val u U = N ∧ P (inducedExterior u U H)} ≤
        ∑ J ∈ @Finset.univ {J : Subgroup (Perm (Fin b)) // P J} (Fintype.ofFinite _),
          Nat.card {f : J.val →* U ⧸ N // Function.Surjective f} := by
  classical
  let E := (Equiv.sigmaCongrRight (fun J : Subgroup (Perm (Fin b)) =>
    orbitQuotientMapEquivFibre (L := U) J)).trans (inducedLocalActionEquiv u U)
  let Src := {H : {H // InducesLocalAction H u U} //
    localKernel H.val u U = N ∧ P (inducedExterior u U H)}
  let Dst := Σ J : {J : Subgroup (Perm (Fin b)) // P J},
    {f : J.val →* U ⧸ N // Function.Surjective f}
  let code (x : Dst) := E ⟨x.1.val,⟨N,inferInstance⟩,x.2⟩
  have haxis (y : Σ J : Subgroup (Perm (Fin b)), OrbitQuotientMap J U) :
      localKernel (E y).val u U = y.2.1.val :=
    (inducedLocalActionEquiv_localKernel u U _).trans (orbitQuotientMapEquivFibre_goursatSnd y.2)
  have hext (y : Σ J : Subgroup (Perm (Fin b)), OrbitQuotientMap J U) :
      inducedExterior u U (E y) = y.1 := by
    simp only [inducedExterior,E,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  have hsurv (x : Src) : ∃ y : Dst, code y = x.val := by
    rcases hdec : E.symm x.val with ⟨J,⟨M,hM⟩,f⟩
    have he : E ⟨J,⟨M,hM⟩,f⟩ = x.val := by
      rw [← hdec]
      exact E.apply_symm_apply _
    have hn := x.property.1
    have hp := x.property.2
    rw [← he,haxis] at hn
    rw [← he,hext] at hp
    change M = N at hn
    subst M
    exact ⟨⟨⟨J,hp⟩,f⟩,he⟩
  let enc (x : Src) : Dst := (hsurv x).choose
  have hi : Function.Injective enc := by
    intro x y h
    exact Subtype.ext ((hsurv x).choose_spec.symm.trans ((congrArg code h).trans (hsurv y).choose_spec))
  let : Fintype {J : Subgroup (Perm (Fin b)) // P J} := Fintype.ofFinite _
  simpa only [Dst,Nat.card_sigma] using Nat.card_le_card_of_injective enc hi

private theorem card_exact_axis_over_le {b w : ℕ} (U : Subgroup (Perm (Fin w)))
    (N : Subgroup U) [N.Normal] (P : Subgroup (Perm (Fin b)) → Prop) {C : ℝ} (hC : 0 ≤ C)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)), P J →
      (Nat.card {f : J →* U ⧸ N // Function.Surjective f}:ℝ) ≤ C) :
    (Nat.card {H // ExactAxisOver U N P H}:ℝ) ≤
      ((b+w).descFactorial w:ℝ) * (C * Nat.card (Subgroup (Perm (Fin b)))) := by
  classical
  let Exteriors := {J : Subgroup (Perm (Fin b)) // P J}
  let : Fintype Exteriors := Fintype.ofFinite _
  let Src := {H // ExactAxisOver U N P H}
  let Rows (u : Fin w ↪ Fin (b+w)) := {H : {H // InducesLocalAction H u U} //
    localKernel H.val u U = N ∧ P (inducedExterior u U H)}
  let mark (x : Src) : Σ u : Fin w ↪ Fin (b+w), Rows u :=
    ⟨x.property.choose,⟨x.val,x.property.choose_spec.choose⟩,x.property.choose_spec.choose_spec⟩
  have hc := Nat.card_le_card_of_injective mark (fun _ _ h => Subtype.ext
    (congrArg (fun y : Σ u : Fin w ↪ Fin (b+w), Rows u => y.2.val.val) h))
  rw [Nat.card_sigma] at hc
  have hreal : (Nat.card Src:ℝ) ≤ ∑ u, (Nat.card (Rows u):ℝ) := by exact_mod_cast hc
  have hexteriors : (Nat.card Exteriors:ℝ) ≤ Nat.card (Subgroup (Perm (Fin b))) := by
    exact_mod_cast Nat.card_le_card_of_injective (fun J : Exteriors => J.val) Subtype.val_injective
  apply hreal.trans
  calc
    _ ≤ ∑ _ : Fin w ↪ Fin (b+w), C * Nat.card (Subgroup (Perm (Fin b))) := by
      apply Finset.sum_le_sum
      intro u _
      have hf : (Nat.card (Rows u):ℝ) ≤ ∑ J : Exteriors,
          (Nat.card {f : J.val →* U ⧸ N // Function.Surjective f}:ℝ) := by
        exact_mod_cast card_inducesLocalAction_exact_axis_over_le u U N P
      apply hf.trans
      calc
        _ ≤ ∑ _ : Exteriors, C := Finset.sum_le_sum (fun J _ => hcomp J.val J.property)
        _ = C * Nat.card Exteriors := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hexteriors hC
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_embedding_eq,
        Fintype.card_fin,Fintype.card_fin]

theorem exact_axis_even_polynomial_of_cold_epimorphisms (U : Subgroup (Perm (Fin 8)))
    (N : Subgroup U) [N.Normal] (D : ℝ) (hD : 0 ≤ D)
    (hcold : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), ¬ BinaryCharacterHotExterior 2 J →
      (Nat.card {f : J →* U ⧸ N // Function.Surjective f}:ℝ) ≤ D*(2:ℝ)^((153/200:ℝ)*b)) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N) := by
  let Hot (b : ℕ) (J : Subgroup (Perm (Fin b))) := BinaryCharacterHotExterior 2 J
  let Cold (b : ℕ) := ExactAxisOver U N (fun J => ¬ Hot b J)
  let P (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N
  have hhot := marked_hot_ratio_eventually U Hot (binary_character_hot_exterior_card_eventually 2 ordinary_coarse_count)
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 8 D (153/200) hD (by norm_num)
  have hrow : ∀ᶠ b : ℕ in atTop, subgroupFamilyRatio (b+8) (P (b+8)) ≤
      (K+2)*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) b := by
    filter_upwards [hbudget,hhot] with b hbudget hhot
    have hcount := card_exact_axis_over_le U N (fun J => ¬ Hot b J)
      (C := D*(2:ℝ)^((153/200:ℝ)*b)) (by positivity) (hcold b)
    have hmargin : -((((8/2:ℕ):ℝ)/4-153/200)/2) = -(47/400:ℝ) := by norm_num
    have hc : subgroupFamilyRatio (b+8) (Cold b) ≤ K*(2:ℝ)^(-(47/400:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) b :=
      (div_le_div_of_nonneg_right hcount (subgroupCountBenchmark_pos _).le).trans
        (by simpa only [hmargin,mul_assoc] using hbudget)
    have hdecay : (2:ℝ)^(-(47/400:ℝ)*b) ≤ (2:ℝ)^(-(1/64:ℝ)*b) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith only [Nat.cast_nonneg (α := ℝ) b]
    have hcold' := hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecay hK)
      (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le))
    have hcover (H : Subgroup (Perm (Fin (b+8)))) : P (b+8) H ∧ ¬ Cold b H → MarkedLocalActionOver U (Hot b) H := by
      rintro ⟨⟨u,hu,hn⟩,hnot⟩
      refine ⟨u,hu,?_⟩
      by_contra hh
      exact hnot ⟨u,hu,hn,hh⟩
    rw [← familyRatio_split (b+8) (P (b+8)) (Cold b)]
    calc
      _ ≤ K*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) b+2*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) b := by
        exact add_le_add ((familyRatio_mono _ (fun _ h => h.2)).trans hcold')
          ((familyRatio_mono _ hcover).trans hhot)
      _ = _ := by ring
  intro k
  refine ⟨(K+2)*(2:ℝ)^k,by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 8).eventually hrow,eventually_ge_atTop 16,
    eventually_shifted_pow_le_mul_two_rpow 1 k (by norm_num : 0 < (1/128:ℝ))]
    with n hn hsize hpoly
  intro _
  replace hpoly : ((n+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-8
  have hnb : b+8 = n := by dsimp [b]; omega
  have hb : n ≤ 2*b := by dsimp [b]; omega
  have hsum : (fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) b ≤ evenForwardSum n := by
    rw [← show subgroupFamilyRatio b (fun _ => True) = (fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) b by simp [subgroupFamilyRatio]]
    exact (Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
      (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr (by dsimp [b]; omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  have hhalf : (2:ℝ)^(-((1/128:ℝ)/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^k/((n+1:ℕ):ℝ)^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact hpoly.trans (by simpa using mul_le_of_le_one_right (show 0 ≤ (2:ℝ)^k by positivity) hhalf)
  change subgroupFamilyRatio (b+8) (P (b+8)) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) (by positivity)) hsum
    (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le) (by positivity)

end Erdos1162
end M794

section M807
open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

theorem eight_simple_affine_block_forward_row_of_dual_capacity {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 8)
    {D : Type} [Group D] [Finite D] [IsSimpleGroup D] (hnc : ¬ IsMulCommutative D)
    (φ : inducedGroup (stabilizer U B) B →* D) (hφ : Function.Surjective φ) (t : ℕ)
    (ht : 2*t ≤ 3*Nat.card (blockSystem U B))
    (hcapacity :
      let g := Classical.arbitrary (Transversal U hB.canonicalLabelling.baseLabel)
      let ρ := hB.canonicalLabelling.imprimitiveEmbedding g
      let K := ((WreathProduct.map φ).comp ρ).ker
      ∃ hc : IsMulCommutative K, ∃ hp : ∀ g : K, g^2 = 1,
        letI := hc
        letI := zmodModule hp
        SubrepresentationsGeneratedByAtMost (conjRepresentation K 2).dual t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let s := Nat.card (blockSystem U B)
  have hs : 2 ≤ s := hB.two_le_card_blockSystem
  have hw : 8*s=w := by simpa only [hsize,Nat.card_fin,s] using hB.card_mul_card_blockSystem
  let Q := inducedGroup U (blockSystem U B)
  let g := Classical.arbitrary (Transversal U hB.canonicalLabelling.baseLabel)
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) Q (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding g
  let F := (WreathProduct.map φ).comp ρ
  let K := F.ker
  let eK : (U ⧸ K) ≃* F.range := QuotientGroup.quotientKerEquivRange F
  obtain ⟨hc,hpow,hgen⟩ := hcapacity
  let : IsMulCommutative K := hc
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨A,hfirst⟩ := elementary_prime_quotient_maps_le_of_normal_dual_capacity K 2 hpow t hgen
  have hfull : WreathProduct.SurjectiveOnBlockStabilizers F.range.subtype :=
    ((hB.canonicalLabelling.surjectiveOnBlockStabilizers_imprimitiveEmbedding g).map_comp hφ).range_subtype
  have htop : Function.Surjective (rightHom.comp F.range.subtype) := by
    intro q
    obtain ⟨a,ha⟩ := (show Function.Surjective (rightHom.comp ρ) from toInducedGroup_surjective) q
    exact ⟨F.rangeRestrict a,ha⟩
  obtain ⟨C,k,hsecond⟩ := simple_wreath_top_quotient_maps_le F.range.subtype
    Subtype.val_injective hfull htop hnc
  let e : (blockSystem U B) ≃ Fin s := Finite.equivFin (blockSystem U B)
  let f : Q →* Perm (Fin s) := e.permCongrHom.toMonoidHom.comp Q.subtype
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  let L := f.range
  let eQ : Q ≃* L := MonoidHom.ofInjective hf
  let D₀ : ℝ := (A:ℝ)*C
  have hsR : (2:ℝ) ≤ s := by exact_mod_cast hs
  have htR : (2:ℝ)*t ≤ (3:ℝ)*s := by exact_mod_cast ht
  have hw2 : w/2=4*s := by omega
  have hgap : (1/8:ℝ) ≤ ((w/2:ℕ):ℝ)/4 - (3/4:ℝ)*s - (s:ℝ)/8 := by
    rw [hw2]
    push_cast
    linarith
  have hweight : ∀ᶠ b : ℕ in atTop, ∀ J : Subgroup (Perm (Fin b)),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D₀*((b+1:ℕ):ℝ)^k*(2:ℝ)^(((3/4:ℝ)*s)*b)*Nat.card (OrbitQuotientMap J L) := by
    apply Filter.Eventually.of_forall
    intro b J
    have h₁ := hfirst b J
    rw [orbit_quotient_maps_congr J eK] at h₁
    have h₂ := hsecond b J
    change Nat.card (OrbitQuotientMap J F.range) ≤ C*(b+1)^k*Nat.card (OrbitQuotientMap J Q) at h₂
    rw [orbit_quotient_maps_congr J eQ] at h₂
    have h₁' : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (A:ℝ)*(2:ℝ)^((b/2:ℕ)*t)*Nat.card (OrbitQuotientMap J F.range) := by exact_mod_cast h₁
    have h₂' : (Nat.card (OrbitQuotientMap J F.range):ℝ) ≤
        (C:ℝ)*((b+1:ℕ):ℝ)^k*Nat.card (OrbitQuotientMap J L) := by exact_mod_cast h₂
    have hbin : (2:ℝ)^((b/2:ℕ)*t) ≤ (2:ℝ)^((3/4:ℝ)*s*b) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hb2 : ((b/2:ℕ):ℝ)*2 ≤ b := by exact_mod_cast Nat.div_mul_le_self b 2
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right hb2 (Nat.cast_nonneg (α := ℝ) t),
        mul_le_mul_of_nonneg_right htR (Nat.cast_nonneg (α := ℝ) b)]
    calc
      _ ≤ (A:ℝ)*(2:ℝ)^((3/4:ℝ)*s*b)*Nat.card (OrbitQuotientMap J F.range) :=
        h₁'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbin (by positivity)) (by positivity))
      _ ≤ (A:ℝ)*(2:ℝ)^((3/4:ℝ)*s*b)*((C:ℝ)*((b+1:ℕ):ℝ)^k*Nat.card (OrbitQuotientMap J L)) :=
        mul_le_mul_of_nonneg_left h₂' (by positivity)
      _ = _ := by dsimp [D₀]; ring
  obtain ⟨C₀,hC₀,hrow⟩ := strict_width_quotient_comparison_recurrence w s k U L D₀ ((3/4:ℝ)*s)
    (by positivity) (by linarith) hweight ordinary_coarse_count
  refine ⟨C₀,hC₀,forward_row_of_strict_quotient_recurrence (by omega) U hC₀ ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hC₀
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hrate : (1/64:ℝ) ≤ (((w/2:ℕ):ℝ)/4-(3/4:ℝ)*s-(s:ℝ)/8)/6 := by linarith
  linarith only [mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) b)]

end Erdos1162
end M807

section M1057
open Equiv MulAction

namespace Erdos1162

theorem transitive_nine_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 9 H) ∧
      OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 9 H) := by
  obtain ⟨C,hC,hrow⟩ := primitive_nine_forward_row ordinary_coarse_count
  have hrate : (0:ℝ) < 1/256 := by norm_num
  have heven := EvenFamilyPolynomialForwardBound.of_exponential_average hC hrate
    (hrow.mono fun _ h _ => h)
  have hodd := exponential_average_odd_polynomial hC hrate (hrow.mono fun _ h _ => h)
  have hmark (n : ℕ) (H : Subgroup (Perm (Fin n))) (h : HasTransitiveOrbit 9 H) :
      HasPrimitiveNineOrbit H ∨ HasNineImprimitiveOrbit H := by
    obtain ⟨U,ht,u,hu⟩ := h
    by_cases hp : IsPreprimitive U (Fin 9)
    · exact Or.inl ⟨U,hp,u,hu⟩
    · exact Or.inr ⟨U,⟨ht,hp⟩,u,hu⟩
  exact ⟨(heven.union nine_imprimitive_orbit_even_polynomial).mono (fun n _ => hmark n),
    (hodd.union nine_imprimitive_orbit_odd_polynomial).mono (fun n _ => hmark n)⟩

def smallTransitiveOrbitWidths : Finset ℕ := {5,6,7,9,10,11}

private theorem transitive_polynomial_at_small_width {w : ℕ} (hw : w ∈ smallTransitiveOrbitWidths) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit w H) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit w H)) := by
  simp only [smallTransitiveOrbitWidths,Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact transitive_five_polynomial
  · exact ⟨transitive_six_even_polynomial,transitive_six_odd_polynomial⟩
  · exact transitive_seven_polynomial
  · exact ⟨transitive_nine_polynomial.1,fun _ => transitive_nine_polynomial.2⟩
  · exact ⟨transitive_ten_even_polynomial,transitive_ten_odd_polynomial⟩
  · exact transitive_eleven_polynomial

theorem small_transitive_orbit_polynomial :
    EvenFamilyPolynomialForwardBound
      (fun _ H => ∃ w ∈ smallTransitiveOrbitWidths, HasTransitiveOrbit w H) ∧
      (EvenRemainderHasPolynomialForwardBounds → OddFamilyPolynomialForwardBound
        (fun _ H => ∃ w ∈ smallTransitiveOrbitWidths, HasTransitiveOrbit w H)) := by
  let T := ↥smallTransitiveOrbitWidths
  let P (w : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := HasTransitiveOrbit w.val H
  have hmark (n : ℕ) (H : Subgroup (Perm (Fin n)))
      (h : ∃ w ∈ smallTransitiveOrbitWidths, HasTransitiveOrbit w H) : ∃ w : T, P w n H := by
    obtain ⟨w,hw,h⟩ := h
    exact ⟨⟨w,hw⟩,h⟩
  exact ⟨(even_family_polynomial_exists_finite P
    (fun w => (transitive_polynomial_at_small_width w.property).1)).mono (fun n _ => hmark n),
    fun heven => (odd_family_polynomial_exists_finite P
      (fun w => (transitive_polynomial_at_small_width w.property).2 heven)).mono (fun n _ => hmark n)⟩

end Erdos1162
end M1057

section M1076
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

theorem odd_primitive_affine_local_forward_row {w : ℕ} (hOdd : Odd w) (hWidth : 13 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hPrim : IsPreprimitive U (Fin w))
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hMin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  let x : Fin w := ⟨0,by omega⟩
  let q := QuotientGroup.mk' N
  let v := (w-1)/2+2
  obtain ⟨P,π,hπ,hπK⟩ := primitive_odd_affine_inverse_pair_cover hOdd U hPrim x N hN
  obtain ⟨L,D,hComp⟩ := exists_binary_kernel_orbit_quotient_comparator P π hπ hπK
  have hProper (M : Subgroup U) (hM : M.Normal) (hne : M ≠ ⊥) : q.ker ≤ M := by
    let : M.Normal := hM
    rw [QuotientGroup.ker_mk']
    exact primitive_commutative_minimal_normal_le_nontrivial_normal hPrim x N hN hMin M hne
  let A := Nat.card (U ≃* U)
  have hWeight (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (D:ℝ)*Nat.card (OrbitQuotientMap J L)+(A:ℝ)*(2:ℝ)^b := by
    have h := (card_orbitQuotientMap_le_of_ker_le J q
      (QuotientGroup.mk'_surjective N) hProper).trans
      (Nat.add_le_add (hComp b J) (primitive_affine_epimorphisms_le_two_pow U hPrim x N hN hMin J))
    exact_mod_cast h
  have hHalf : (w-1)/2 = w/2 := by obtain ⟨k,hk⟩ := hOdd; omega
  have hV : (v:ℝ) = ((w/2:ℕ):ℝ)+2 := by dsimp only [v]; rw [Nat.cast_add,hHalf]; norm_num
  have hW : (6:ℝ) ≤ ((w/2:ℕ):ℝ) := by exact_mod_cast (show 6 ≤ w/2 by omega)
  have hGap : (0:ℝ)+(v:ℝ)/8 < ((w/2:ℕ):ℝ)/4 := by linarith
  have hGamma : (1:ℝ) < ((w/2:ℕ):ℝ)/4 := by linarith
  obtain ⟨K,hK,hRow⟩ := strict_width_quotient_comparison_recurrence_additive w v 0 U L
    D 0 A 1 (Nat.cast_nonneg D) (Nat.cast_nonneg A) hGamma hGap
    (.of_forall fun b J => by
      simpa only [zero_mul,Real.rpow_zero,pow_zero,one_mul,mul_one,Real.rpow_natCast] using hWeight b J)
    ordinary_coarse_count
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence (by omega) U hK ?_⟩
  filter_upwards [hRow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [neg_le_neg_iff,le_min_iff]
  exact ⟨by linarith,by linarith⟩

def HasBoundedOddPrimitiveAffineAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : ℕ, w < W ∧ 13 ≤ w ∧ Odd w ∧ ∃ U : Subgroup (Perm (Fin w)),
    IsPreprimitive U (Fin w) ∧ (∃ N : Subgroup U,
      IsMinimalNormal N ∧ IsMulCommutative N) ∧ ∃ u, InducesLocalAction H u U

theorem bounded_odd_primitive_affine_forward_row (W : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedOddPrimitiveAffineAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) //
      13 ≤ w.val ∧ Odd w.val ∧ IsPreprimitive U (Fin w.val) ∧
      ∃ N : Subgroup U, IsMinimalNormal N ∧ IsMulCommutative N}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have hRow (t : T) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P t n) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
    obtain ⟨hWidth,hOdd,hPrim,N,hN,hComm⟩ := t.2.property
    let : N.Normal := hN.normal
    let : IsMulCommutative N := hComm
    apply odd_primitive_affine_local_forward_row hOdd hWidth t.2.val hPrim N hN.ne_bot
    intro K hK hKN
    by_cases hbot : K = ⊥
    · exact Or.inl hbot
    · exact Or.inr (hN.eq_of_le hK hbot hKN)
  choose K hK hRow using hRow
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hRow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedOddPrimitiveAffineAction W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t n H}
  have hm (H : Src) : ∃ t : T, P t n H.val := by
    obtain ⟨w,hw,hWidth,hOdd,U,hPrim,hN,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,U,hWidth,hOdd,hPrim,hN⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hm H).choose,H.val,(hm H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src : ℝ) ≤ ∑ t, (Nat.card (Rows t) : ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  simp only [mul_div_assoc,←Finset.sum_mul]
  rfl

end Erdos1162
end M1076

section M796
open Equiv

namespace Erdos1162

def HasMatchedDihedralAxisEight {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n), InducesLocalAction H u U ∧
    ∃ N : {N : Subgroup U // N.Normal}, localKernel H u U = N.val ∧
      (letI := N.property; Nonempty ((U ⧸ N.val) ≃* matchedDihedral))

theorem matched_dihedral_exact_axis_even_polynomial
    (U : Subgroup (Perm (Fin 8))) (N : Subgroup U) [N.Normal]
    (e : (U ⧸ N) ≃* matchedDihedral) :
    EvenFamilyPolynomialForwardBound (fun _ H =>
      ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N) := by
  apply exact_axis_even_polynomial_of_cold_epimorphisms U N
    (Nat.card matchedDihedral : ℝ) (by positivity)
  intro b J hJ
  let : Finite {f : J →* matchedDihedral // Function.Surjective f} :=
    Finite.of_injective (fun f : {f : J →* matchedDihedral // Function.Surjective f} =>
      (f.val : ↥J → matchedDihedral)) (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))
  let transport (f : {f : J →* U ⧸ N // Function.Surjective f}) :
      {f : J →* matchedDihedral // Function.Surjective f} :=
    ⟨e.toMonoidHom.comp f.val,e.surjective.comp f.property⟩
  have hi : Function.Injective transport := by
    intro f g he
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    exact e.injective (DFunLike.congr_fun (congrArg Subtype.val he) x)
  have hc := Nat.card_le_card_of_injective transport hi
  exact (by exact_mod_cast hc : (Nat.card {f : J →* U ⧸ N // Function.Surjective f} : ℝ) ≤
    Nat.card {f : J →* matchedDihedral // Function.Surjective f}).trans
      (card_matched_dihedral_epi_le_of_cold J hJ)

theorem matched_dihedral_axis_eight_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasMatchedDihedralAxisEight H) := by
  let T := Σ U : Subgroup (Perm (Fin 8)),
    {N : {N : Subgroup U // N.Normal} // letI := N.property; Nonempty ((U ⧸ N.val) ≃* matchedDihedral)}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
    ∃ u, InducesLocalAction H u t.1 ∧ localKernel H u t.1 = t.2.val.val
  have hrow (t : T) : EvenFamilyPolynomialForwardBound (P t) := by
    let := t.2.val.property
    exact matched_dihedral_exact_axis_even_polynomial t.1 t.2.val.val (Classical.choice t.2.property)
  apply (even_family_polynomial_exists_finite P hrow).mono
  rintro n _ H ⟨U,u,hu,N,hN,hc⟩
  exact ⟨⟨U,⟨N,hc⟩⟩,u,hu,hN⟩

end Erdos1162
end M796

section M808
open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

def HasEightSimpleAffineBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w), letI := ht
    ∃ (B : Set (Fin w)) (hB : IsMinimalBlock U x B) (N : Subgroup (inducedGroup (stabilizer U B) B)),
      Nat.card B = 8 ∧ N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N ∧
      (∀ M : Subgroup (inducedGroup (stabilizer U B) B), M.Normal → M ≤ N → M = ⊥ ∨ M = N) ∧
      IsSimpleGroup (stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B)) ∧
      ¬ IsMulCommutative (stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B))

def HasBoundedEightSimpleAffineBlockAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : ℕ, w < W ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasEightSimpleAffineBlockAction U ∧ ∃ u, InducesLocalAction H u U

theorem eight_simple_affine_block_local_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : HasEightSimpleAffineBlockAction U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  obtain ⟨ht,x,B,hB,N,hsize,hN,hne,hcomm,hmin,hsimple,hnc⟩ := hU
  let := ht
  let := hN
  let := hcomm
  let := hsimple
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let Q := inducedGroup U (blockSystem U B)
  let t := Classical.arbitrary (Transversal U hB.canonicalLabelling.baseLabel)
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) Q (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding t
  have hρ : Function.Injective ρ := hB.canonicalLabelling.imprimitiveEmbedding_injective t
  have htop : Function.Surjective (rightHom.comp ρ) := toInducedGroup_surjective
  let : IsPretransitive Q (blockSystem U B) := inferInstance
  obtain ⟨q,r,hr,seeds,hseed⟩ := exists_cycle_cover_of_pretransitive (Q := Q) hB.two_le_card_blockSystem
  obtain ⟨g,hg⟩ := htop q
  change (ρ g).right = q at hg
  have hcover (i : (blockSystem U B)) : ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i := by
    rw [hg]
    exact hseed i
  let z : B := ⟨x,hB.mem⟩
  have hP := hB.isPreprimitive_inducedGroup
  have hcardN : Nat.card N = 8 := (Nat.card_congr
    (primitive_commutative_normal_eval_equiv hP z N hne)).trans hsize
  obtain ⟨p,hp,hdvd,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hne hmin
  replace hpow : ∀ a : N, a^p = 1 := fun a => Subtype.ext (by simpa using hpow a a.2)
  rw [hcardN,show (8:ℕ) = 2^3 by decide] at hdvd
  have h2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one
  subst p
  let φ := primitive_affine_complement_projection hP z N hne
  have hφ : φ.ker = N := primitive_affine_complement_projection_ker hP z N hne
  let : IsMulCommutative φ.ker := by rw [hφ]; infer_instance
  have hLocal : ∀ x : φ.ker, x^2 = 1 := by rw [hφ]; exact hpow
  let K := ((WreathProduct.map φ).comp ρ).ker
  obtain ⟨hKcomm,hKpow⟩ := elementary_compression_kernel_properties ρ φ hρ hLocal
  let : IsMulCommutative K := hKcomm
  let := zmodModule hLocal
  let : Finite (Additive φ.ker) := inferInstanceAs (Finite φ.ker)
  let : Module.Finite (ZMod 2) (Additive φ.ker) := Module.Finite.of_finite
  have hcard : Nat.card (Additive φ.ker) = 8 := by
    rw [Nat.card_congr Additive.toMul,hφ,hcardN]
  have hdim : Module.finrank (ZMod 2) (Additive φ.ker) = 3 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,show (8:ℕ) = 2^3 by decide] at hcard
    exact le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard.le)
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard.ge)
  have hgen := elementary_compression_dual_uniform_of_cycle_cover ρ hρ φ hLocal hKpow g seeds hcover
  rw [hdim] at hgen
  have ht' : 2*(r*3) ≤ 3*Nat.card (blockSystem U B) := by omega
  exact eight_simple_affine_block_forward_row_of_dual_capacity U hB hsize hnc φ
    (primitive_affine_complement_projection_surjective hP z N hne) (r*3) ht' ⟨hKcomm,hKpow,hgen⟩

theorem bounded_eight_simple_affine_block_forward_row (W : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedEightSimpleAffineBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // HasEightSimpleAffineBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T => eight_simple_affine_block_local_forward_row t.2.val t.2.property
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedEightSimpleAffineBlockAction W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun H J he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162
end M808

section M1078
open Equiv MulAction

namespace Erdos1162

theorem wide_nonbinary_mark_after_counted_rows {n w c : ℕ} {H : Subgroup (Perm (Fin n))}
    (hw : 12 ≤ w) (hcut : HasOrbitCutoff c H) (hmark : HasNonbinaryNonalternatingOrbit w H)
    (hstrict : ¬ HasBoundedSemisimpleCoverAction c H)
    (heven : ¬ HasBoundedEvenPrimitiveAction c H) (hodd : ¬ HasBoundedOddPrimitiveAffineAction c H)
    (hprim : ¬ HasBoundedNonabelianPrimitiveAction c H) (hb : ¬ HasBoundedNonabelianMinimalBlockAction c H)
    (hq : ¬ (HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H)) :
    ∃ (U : Subgroup (Perm (Fin w))) (u : Fin w ↪ Fin n) (ht : IsPretransitive U (Fin w)),
      letI := ht
      w < c ∧ InducesLocalAction H u U ∧ ¬ HasStrictSemisimpleCover U ∧ ¬ IsPGroup 2 U ∧ ¬ alternatingGroup (Fin w) ≤ U ∧
      ¬ IsPreprimitive U (Fin w) ∧
      ∃ (B : Set (Fin w)) (hB : IsMinimalBlock U (⟨0,by omega⟩ : Fin w) B),
        WideOriginalBlockCases hB := by
  classical
  obtain ⟨U,u,ht,hu,hn,ha⟩ := hmark
  let := ht
  let x : Fin w := ⟨0,by omega⟩
  have hwc := induced_transitive_width_lt_cutoff u x hu ht hcut
  let : Nontrivial (Fin w) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  have hp : ¬ IsPreprimitive U (Fin w) := by
    intro hp
    rcases Nat.even_or_odd w with he | ho
    · exact heven ⟨w,hwc,by omega,he,U,hp,u,hu⟩
    have h13 : 13 ≤ w := by obtain ⟨k,hk⟩ := ho; omega
    let : Nontrivial U := by
      obtain ⟨a,b,hab⟩ := exists_pair_ne (Fin w)
      obtain ⟨g,hg⟩ := exists_smul_eq U a b
      exact ⟨⟨g,1,fun he => hab (by simpa only [he,one_smul] using hg)⟩⟩
    obtain ⟨M,hM,hm,hmin⟩ := exists_nontrivial_minimal_normal_subgroup U
    by_cases hc : IsMulCommutative M
    · exact hodd ⟨w,hwc,h13,ho,U,hp,⟨M,⟨hM,hm,fun {K} hk hne hle => (hmin K hk hle).resolve_left hne⟩,hc⟩,u,hu⟩
    · exact hprim ⟨w,h13,hwc,U,⟨hp,M,hM,hmin,hc⟩,u,hu⟩
  refine ⟨U,u,ht,hwc,hu,fun h => hstrict ⟨w,hwc,U,h,u,hu⟩,hn,ha,hp,?_⟩
  obtain ⟨B,hB⟩ := exists_isMinimalBlock hp x
  exact ⟨B,hB,(wide_original_block_cases_of_mark u hu hw hcut hb hB).resolve_right hq⟩

end Erdos1162
end M1078

section M797
open Equiv

namespace Erdos1162.TreeSylowEight

theorem hasMatchedDihedralAxisEight_of_carrier_axis {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : localKernel H u U = N) {G : Subgroup Element} (e : U ≃* G)
    {gm nm : Mask} (hrow : (gm,nm) ∈ matchedDihedralCarrierAxes)
    (hg : Matches gm G) (hn : Matches nm ((N.map e.toMonoidHom).map G.subtype)) :
    HasMatchedDihedralAxisEight H := by
  let M := N.map e.toMonoidHom
  let : M.Normal := Subgroup.Normal.map (inferInstance : N.Normal) e.toMonoidHom e.surjective
  obtain ⟨a⟩ := nonempty_matchedDihedral_quotient_of_carrier_axis M hrow hg hn
  let transport := QuotientGroup.congr N M e rfl
  exact ⟨U,u,hu,⟨N,inferInstance⟩,hN,⟨transport.trans a⟩⟩

end Erdos1162.TreeSylowEight
end M797

section M811
open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

def HasEightAffineBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w), letI := ht
    ∃ (B : Set (Fin w)) (_ : IsMinimalBlock U x B), Nat.card B = 8 ∧
      ∃ N : Subgroup (inducedGroup (stabilizer U B) B), N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N ∧
        ∀ M : Subgroup (inducedGroup (stabilizer U B) B), M.Normal → M ≤ N → M = ⊥ ∨ M = N

def HasBoundedEightAffineBlockAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : ℕ, w < W ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasEightAffineBlockAction U ∧ ∃ u, InducesLocalAction H u U

private theorem bounded_eight_affine_block_forward_row_of_dichotomy (W : ℕ)
    (classify : ∀ {w : ℕ} (U : Subgroup (Perm (Fin w))), HasEightAffineBlockAction U →
      HasEightSimpleAffineBlockAction U ∨ HasSolubleEightAffineBlockAction U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedEightAffineBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨A,hA,hfirst⟩ := bounded_eight_simple_affine_block_forward_row W
  obtain ⟨B,hB,hsecond⟩ := bounded_soluble_eight_affine_block_forward_row W ordinary_coarse_count
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hfirst,hsecond] with n hfirst hsecond
  let P : Subgroup (Perm (Fin n)) → Prop := HasBoundedEightAffineBlockAction W
  let S : Subgroup (Perm (Fin n)) → Prop := HasBoundedEightSimpleAffineBlockAction W
  let T : Subgroup (Perm (Fin n)) → Prop := HasBoundedSolubleEightAffineBlockAction W
  have hcover (H : Subgroup (Perm (Fin n))) (h : P H) : S H ∨ T H := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := h
    rcases classify U hU with hs | ht
    · exact Or.inl ⟨w,hw,U,hs,u,hu⟩
    · exact Or.inr ⟨w,hw,U,ht,u,hu⟩
  change subgroupFamilyRatio n P ≤ _
  rw [← familyRatio_split n P S]
  calc
    _ ≤ subgroupFamilyRatio n S + subgroupFamilyRatio n T := add_le_add (familyRatio_mono n (fun _ h => h.2))
        (familyRatio_mono n (fun H h => (hcover H h.1).resolve_left h.2))
    _ ≤ _ := (add_le_add hfirst hsecond).trans_eq (by ring)

theorem bounded_eight_affine_block_forward_row (W : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedEightAffineBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  apply bounded_eight_affine_block_forward_row_of_dichotomy W
  intro w U hU
  obtain ⟨ht,x,B,hB,hsize,N,hN,hne,hcomm,hmin⟩ := hU
  let := ht
  let := hN
  let := hcomm
  let z : B := ⟨x,hB.mem⟩
  have hP := hB.isPreprimitive_inducedGroup
  obtain ⟨hpow,hdim⟩ := affine_eight_translation_dimension hP z N hne hmin hsize
  have htrans := affine_eight_complement_transitive_nonidentity hP z N hne hmin hsize
  rcases affine_eight_complement_dichotomy_of_transitivity hP z N hne hpow hdim htrans with
    ⟨hsimple,hnc⟩ | ⟨P,hPN,hcard,hquot⟩
  · exact Or.inl ⟨ht,x,B,hB,N,hsize,hN,hne,hcomm,hmin,hsimple,hnc⟩
  · exact Or.inr ⟨ht,x,B,hB,N,hsize,hN,hne,hcomm,hmin,P,hPN,hcard,hquot⟩

end Erdos1162
end M811

section M798
open Equiv MulAction

namespace Erdos1162.TreeSylowEight

def isCyclicEightSourceMask (m : Mask) : Bool :=
  cyclicEightSourceRows.any (fun r => r.1 == m)

def isCentralEightAxisMask (gm nm : Mask) : Bool :=
  centralCosetRows.any (fun r => (r.1 == gm) && (r.2.1 == nm))

def noncriticalEightAxisResidualMasks : List (Mask × Mask) :=
  shortAxisResidualMasks.filter fun r =>
    !(r.1 == exceptionalSectionMask) &&
      !(isCyclicEightSourceMask r.1) && !(isCentralEightAxisMask r.1 r.2)

theorem noncriticalEightAxisResidualMasks_length :
    noncriticalEightAxisResidualMasks.length = 36 := by decide +kernel

theorem marked_noncritical_eight_axis_reduction {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    [hTrans : IsPretransitive U (Fin 8)] (hU : IsPGroup 2 U) (hu : InducesLocalAction H u U)
    {x : Fin n} (hx : x ∈ Set.range u) (hnCrit : ¬ HasEvenCriticalOrbitAt H x) :
    HasShortAxisEight H ∨ HasCyclicAxisTransitiveOrbit 8 H ∨ HasCentralBinaryAxisEight H ∨
      ∃ (p : Perm (Fin 8)) (G : Subgroup Element) (e : U ≃* G) (gm nm : Mask),
        (∀ k : U, elementPermutation (e k).val = MulAut.conj p k.val) ∧
        (gm,nm) ∈ noncriticalEightAxisResidualMasks ∧ Matches gm G ∧
        Matches nm (((localKernel H u U).map e.toMonoidHom).map G.subtype) := by
  rcases marked_eight_short_axis_or_residual H U u hU hu with h | ⟨p,G,e,gm,nm,he,hmasks,hgm,hnm⟩
  · exact Or.inl h
  right
  have hCrit : gm ≠ exceptionalSectionMask := by
    intro h
    exact hnCrit (critical_chart_of_exceptional_mask H U u hu e he (h ▸ hgm) hx)
  let : (localKernel H u U).Normal := hu.localKernel_normal
  by_cases hCyc : isCyclicEightSourceMask gm = true
  · obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hCyc
    have hEq' := beq_iff_eq.mp hEq
    exact Or.inl ⟨U,hTrans,u,hu,cyclicEightSourceRows_hasCyclicLocalAxis
      hu.localKernel_normal e hr (hEq'.symm ▸ hgm)⟩
  right
  by_cases hCentral : isCentralEightAxisMask gm nm = true
  · obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hCentral
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hEq
    exact Or.inl (centralCosetRows_hasCentralAxisEight H U u hu
      (localKernel H u U) rfl e hr ((beq_iff_eq.mp h₁).symm ▸ hgm) ((beq_iff_eq.mp h₂).symm ▸ hnm))
  right
  refine ⟨p,G,e,gm,nm,he,?_,hgm,hnm⟩
  apply List.mem_filter.mpr
  refine ⟨hmasks,?_⟩
  change (!(gm == exceptionalSectionMask) && !isCyclicEightSourceMask gm &&
    !isCentralEightAxisMask gm nm) = true
  have hCrit' : (gm == exceptionalSectionMask) = false :=
    Bool.eq_false_iff.mpr (fun h => hCrit (beq_iff_eq.mp h))
  rw [hCrit',Bool.eq_false_iff.mpr hCyc,Bool.eq_false_iff.mpr hCentral]
  rfl

end Erdos1162.TreeSylowEight

namespace Erdos1162.TreeSylowEight

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem noncriticalEightAxisResidualMasks_covered :
    noncriticalEightAxisResidualMasks.all (fun p =>
      characterCosetRows.any (fun row => (row.1,row.2.1) == p) ||
      matchedDihedralCarrierAxes.contains p) = true := by
  decide +kernel

theorem noncritical_binary_eight_axis_cases {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : HasNoncriticalBinaryEightOrbit H) :
    HasShortAxisEight H ∨ HasCyclicAxisTransitiveOrbit 8 H ∨ HasCentralBinaryAxisEight H ∨
      HasBinaryCharacterAxisEight H ∨ HasMatchedDihedralAxisEight H := by
  obtain ⟨U,u,hTrans,hU,hu,x,hx,hCrit⟩ := h
  let := hTrans
  rcases marked_noncritical_eight_axis_reduction H U u hU hu hx hCrit with
    h | h | h | ⟨_,G,e,gm,nm,_,hMasks,hgm,hnm⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  right
  right
  right
  let N := localKernel H u U
  let : N.Normal := hu.localKernel_normal
  have hCover := List.all_eq_true.mp noncriticalEightAxisResidualMasks_covered (gm,nm) hMasks
  rcases Bool.or_eq_true_iff.mp hCover with hChar | hCarrier
  · obtain ⟨r,hr,hEq⟩ := List.any_eq_true.mp hChar
    have hp := beq_iff_eq.mp hEq
    have h1 : r.1 = gm := congrArg Prod.fst hp
    have h2 : r.2.1 = nm := congrArg Prod.snd hp
    exact Or.inl (characterCosetRows_hasBinaryCharacterAxisEight H U u hu N rfl hU e hr
      (h1.symm ▸ hgm) (h2.symm ▸ hnm))
  · exact Or.inr (hasMatchedDihedralAxisEight_of_carrier_axis H U u hu N rfl e
      (List.contains_iff_mem.mp hCarrier) hgm hnm)

end Erdos1162.TreeSylowEight

namespace Erdos1162

theorem noncritical_binary_eight_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasNoncriticalBinaryEightOrbit H) := by
  have hCyc : EvenFamilyPolynomialForwardBound (fun _ H => HasCyclicAxisTransitiveOrbit 8 H) :=
    (bounded_cyclic_axis_transitive_orbit_even_polynomial 9).mono
      (fun _ _ _ h => ⟨8,by decide,by decide,h⟩)
  exact (degree_eight_short_axis_even_polynomial.union
    (hCyc.union (central_binary_axis_eight_even_polynomial.union
      (binary_character_axis_eight_even_polynomial.union
        matched_dihedral_axis_eight_even_polynomial)))).mono
          (fun _ _ _ h => TreeSylowEight.noncritical_binary_eight_axis_cases h)

theorem direct_binary_eight_remainder_even_polynomial (W : ℕ) :
    EvenFamilyPolynomialForwardBound (fun _ H => DirectBoundedBinaryError W H ∧
      HasNoncriticalBinaryEightOrbit H ∧ ¬ HasShortAxisEight H ∧ ¬ HasCentralBinaryAxisEight H ∧
      ¬ HasBinaryCharacterAxisEight H ∧
      ¬ (∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicAxisTransitiveOrbit w H)) :=
  noncritical_binary_eight_even_polynomial.mono (fun _ _ _ h => h.2.1)

end Erdos1162
end M798

section M1083
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

def HasComparedAffineBlockOrbit (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  HasBoundedOddAffineBlockAction W H ∨ HasBoundedEightAffineBlockAction W H ∨
    HasBoundedSixteenAffineBlockAction W H ∨ HasBoundedAffineThirtyTwoOriginalBlockAction W H ∨
    HasBoundedSixtyFourAffineBlockAction W H ∨ HasBoundedLargeEvenAffineMinimalBlockAction W H

def HasComparedWideBlockOrbit (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  HasBoundedWidePairOrbit W H ∨ HasBoundedWideTripleBlockAction W H ∨
    HasBoundedTwelveDivisorQuartetOrbit W H ∨ (HasOrbitCutoff W H ∧ HasQuartetLargeOddPowerOrbit H) ∨
    (HasOrbitCutoff W H ∧ HasQuartetBinaryPowerOrbit H) ∨ HasComparedAffineBlockOrbit W H

private def HasCountedNonbinaryOrbit (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  (∃ w ∈ smallTransitiveOrbitWidths, HasTransitiveOrbit w H) ∨ HasAlternatingFourPairOrbit H ∨
    HasBoundedEvenPrimitiveAction W H ∨ HasBoundedOddPrimitiveAffineAction W H ∨
    HasBoundedNonabelianPrimitiveAction W H ∨ HasBoundedNonabelianMinimalBlockAction W H ∨
    HasBoundedSemisimpleCoverAction W H ∨ HasComparedWideBlockOrbit W H ∨
    HasTwoQuartetOrbit H ∨ HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H

private theorem nonbinary_orbit_cases {n W : ℕ} {H : Subgroup (Perm (Fin n))}
    (hcut : HasOrbitCutoff W H) (hmark : ∃ w : ℕ, 5 ≤ w ∧ w < W ∧ HasNonbinaryNonalternatingOrbit w H) :
    HasCountedNonbinaryOrbit W H := by
  obtain ⟨w,h5,hW,hmark⟩ := hmark
  by_contra hknown
  simp only [HasCountedNonbinaryOrbit,not_or] at hknown
  obtain ⟨hsmall,hpair,heven,hodd,hprim,hblock,hstrict,hcompared,hq2,hq3,hq4,hq6⟩ := hknown
  by_cases h8 : w = 8
  · subst w
    rcases nonbinary_eight_orbit_cases hmark with ⟨U,hp,u,hu⟩ | hp | ht
    · exact heven ⟨8,hW,by decide +kernel,by decide +kernel,U,hp,u,hu⟩
    · exact hpair hp
    · exact hq2 ht
  by_cases hw : 12 ≤ w
  · obtain ⟨U,u,ht,hwW,hu,_,_,_,_,B,hB,hcases⟩ := wide_nonbinary_mark_after_counted_rows hw hcut hmark
      hstrict heven hodd hprim hblock (fun h => h.elim hq3 (fun h => h.elim hq4 hq6))
    let := ht
    simp only [HasComparedWideBlockOrbit,not_or] at hcompared
    obtain ⟨hwidePair,htriple,htwelve,hoddPower,hbinaryPower,hAffine⟩ := hcompared
    simp only [HasComparedAffineBlockOrbit,not_or] at hAffine
    obtain ⟨hOddAffine,hEight,hSixteen,hThirtyTwo,hSixtyFour,hLargeEven⟩ := hAffine
    rcases hcases with h | h | ⟨M,p,d,hM,hm,hmin,hc,hp,hpd,hf⟩ | ⟨hf,h | h | h⟩
    · exact hwidePair (has_bounded_wide_pair_orbit_of_induced _ hB h (by omega) hwW u hu)
    · exact htriple (hasBoundedWideTripleBlockAction_of_minimal_block hu hcut hw hB h)
    · rcases Nat.even_or_odd (Nat.card B) with hEven | hOdd
      · by_cases hsize : 128 ≤ Nat.card B
        · exact hLargeEven ⟨w,hwW,U,⟨ht,_,B,hB,M,hsize,hEven,hM,hm,hc,hmin⟩,u,hu⟩
        · rcases small_even_affine_original_fibre_cases hp hpd hf hEven (by omega) with h | h | h | h
          · exact hEight ⟨w,hwW,U,⟨ht,_,B,hB,h,M,hM,hm,hc,hmin⟩,u,hu⟩
          · exact hSixteen ⟨w,hwW,U,⟨ht,_,B,hB,h,M,hM,hm,hc,hmin⟩,u,hu⟩
          · exact hThirtyTwo ⟨w,hwW,U,⟨ht,_,B,hB,h,M,hM,hc,hm,hmin⟩,u,hu⟩
          · exact hSixtyFour ⟨w,hwW,U,⟨ht,_,B,hB,h,M,hM,hm,hc,hmin⟩,u,hu⟩
      · exact hOddAffine ⟨w,hwW,U,⟨ht,_,B,hB,hOdd,hf,M,hM,hc,hm⟩,u,hu⟩
    · exact hoddPower ⟨hcut,w,U,u,⟨ht,_,B,hB,hf,h⟩,hu⟩
    · exact hbinaryPower ⟨hcut,w,U,⟨ht,_,B,hB,hf,h⟩,u,hu⟩
    · exact htwelve ⟨w,hwW,U,⟨ht,_,B,hB,hf,h⟩,u,hu⟩
  have hm : w ∈ smallTransitiveOrbitWidths := by
    simp only [smallTransitiveOrbitWidths,Finset.mem_insert,Finset.mem_singleton]
    omega
  obtain ⟨U,u,ht,hu,_,_⟩ := hmark
  exact hsmall ⟨w,hm,U,ht,u,hu⟩

private theorem both_parities_of_forward_row {P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop}
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (P n) ≤
      C*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) :
    EvenFamilyPolynomialForwardBound P ∧ OddFamilyPolynomialForwardBound P := by
  obtain ⟨C,hC,hrow⟩ := h
  exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average hC (by norm_num)
    (hrow.mono fun _ h _ => h),OddFamilyPolynomialForwardBound.of_exponential_average hC (by norm_num) hrow⟩

private theorem counted_nonbinary_orbit_polynomials (W : ℕ) :
    EvenFamilyPolynomialForwardBound (fun _ => HasCountedNonbinaryOrbit W) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ => HasCountedNonbinaryOrbit W)) := by
  have hpair := both_parities_of_forward_row (alternating_four_pair_forward_row ordinary_coarse_count)
  have hpe := both_parities_of_forward_row (bounded_even_primitive_forward_row W ordinary_coarse_count)
  have hpa := both_parities_of_forward_row (bounded_odd_primitive_affine_forward_row W)
  have hblock := both_parities_of_forward_row (bounded_nonabelian_minimal_block_forward_row W ordinary_coarse_count)
  have hstrict := both_parities_of_forward_row (bounded_semisimple_cover_forward_row W ordinary_coarse_count)
  have hwidePair := both_parities_of_forward_row (bounded_wide_pair_orbit_forward_row W ordinary_coarse_count)
  have htriple := bounded_wide_triple_block_polynomial W ordinary_coarse_count
  have htwelve := both_parities_of_forward_row (bounded_twelve_divisor_quartet_forward_row W)
  have hoddPower := bounded_quartet_large_odd_power_forward_bounds W
  have hbinaryPower := both_parities_of_forward_row
    (bounded_quartet_binary_power_forward_row W ordinary_coarse_count)
  have hOddAffine := both_parities_of_forward_row (bounded_odd_affine_block_forward_row W ordinary_coarse_count)
  have hEight := both_parities_of_forward_row (bounded_eight_affine_block_forward_row W)
  have hSixteen := both_parities_of_forward_row (bounded_sixteen_affine_block_forward_row W)
  have hThirtyTwo := both_parities_of_forward_row
    (bounded_affine_thirty_two_original_block_forward_row W ordinary_coarse_count)
  have hSixtyFour := both_parities_of_forward_row (bounded_sixty_four_affine_block_forward_row W)
  have hlargeEven := both_parities_of_forward_row
    (bounded_large_even_affine_minimal_block_forward_row W ordinary_coarse_count)
  have hAffine : EvenFamilyPolynomialForwardBound (fun _ => HasComparedAffineBlockOrbit W) ∧
      OddFamilyPolynomialForwardBound (fun _ => HasComparedAffineBlockOrbit W) :=
    ⟨hOddAffine.1.union (hEight.1.union (hSixteen.1.union (hThirtyTwo.1.union
      (hSixtyFour.1.union hlargeEven.1)))),
      hOddAffine.2.union (hEight.2.union (hSixteen.2.union (hThirtyTwo.2.union
        (hSixtyFour.2.union hlargeEven.2))))⟩
  have hcompared : EvenFamilyPolynomialForwardBound (fun _ => HasComparedWideBlockOrbit W) ∧
      OddFamilyPolynomialForwardBound (fun _ => HasComparedWideBlockOrbit W) :=
    ⟨hwidePair.1.union (htriple.1.union (htwelve.1.union (hoddPower.1.union
      (hbinaryPower.1.union hAffine.1)))),
      hwidePair.2.union (htriple.2.union (htwelve.2.union (hoddPower.2.union
        (hbinaryPower.2.union hAffine.2))))⟩
  have hTwoQuartet := both_parities_of_forward_row (two_quartet_forward_row ordinary_coarse_count)
  have hquartet := both_parities_of_forward_row (residual_quartet_recurrence ordinary_coarse_count)
  have hpEven : EvenFamilyPolynomialForwardBound (fun _ => HasBoundedNonabelianPrimitiveAction W) := by
    intro k
    obtain ⟨C,hC,hrow⟩ := bounded_nonabelian_primitive_even_forward_row W k
    refine ⟨C,hC,hrow.mono fun n hn he => (hn he).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold evenForwardSum
    rw [Finset.sum_range_succ]
    linarith [familyRatio_nonneg n (fun _ => True)]
  constructor
  · exact small_transitive_orbit_polynomial.1.union (hpair.1.union (hpe.1.union
      (hpa.1.union (hpEven.union (hblock.1.union
        (hstrict.1.union (hcompared.1.union (hTwoQuartet.1.union hquartet.1))))))))
  · intro heven
    have hpOdd : OddFamilyPolynomialForwardBound (fun _ => HasBoundedNonabelianPrimitiveAction W) := by
      intro k
      obtain ⟨C,hC,hrow⟩ := bounded_nonabelian_primitive_forward_row W k heven
      exact ⟨C,hC,hrow.mono fun _ hn _ => hn⟩
    exact (small_transitive_orbit_polynomial.2 heven).union (hpair.2.union (hpe.2.union
      (hpa.2.union (hpOdd.union (hblock.2.union
        (hstrict.2.union (hcompared.2.union (hTwoQuartet.2.union hquartet.2))))))))

theorem direct_subgroup_count_asymptotic : SubgroupCountingAsymptotic := by
  obtain ⟨W,hcount⟩ := exists_bounded_direct_frontiers_for_subgroupCountingAsymptotic
  have hbin := direct_bounded_binary_polynomial_of_eight_residue W
    (noncritical_binary_eight_even_polynomial.mono (fun _ _ _ h => h.2.1)) ordinary_coarse_count
  refine hcount (hbin.mono (fun _ _ _ h => h.1)) ?_ ?_
  · apply (evenPolynomialBound_naturalSymmetricFour.union (counted_nonbinary_orbit_polynomials W).1).mono
    intro n _ H h
    rcases outside_direct_even_frontier_has_marked_orbit h.1 h.2.1 with h4 | hm
    · exact Or.inl h4
    · exact Or.inr (nonbinary_orbit_cases h.1 hm)
  · intro hEven
    apply ((natural_symmetric_four_odd_polynomial hEven).union
      ((counted_nonbinary_orbit_polynomials W).2 hEven)).mono
    intro n _ H h
    rcases outside_direct_odd_frontier_has_marked_orbit h.1 h.2.1 h.2.2.2.1 with h4 | hm
    · exact Or.inl h4
    · exact Or.inr (nonbinary_orbit_cases h.1.1 hm)

end Erdos1162
end M1083
