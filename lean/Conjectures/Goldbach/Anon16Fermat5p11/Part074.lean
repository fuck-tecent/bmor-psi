import Conjectures.Goldbach.Anon16Fermat5p11.Part065
import Mathlib.NumberTheory.NumberField.ClassNumber

noncomputable section
namespace F511Quintic
open F511Field F511Half Polynomial NumberField Module
open scoped NumberField
local instance hirFieldFacts : Fact (Irreducible F511Half.f) := F511Quintic.hir

theorem B_poly : B = -55*(T^4+3*T^3+2*T^2+T+5) := by
  have hne : T-2 ≠ 0 := by
    intro e
    have h := Btheta
    rw [e] at h
    norm_num at h
  apply mul_right_cancel₀ hne
  have h := T_eq
  unfold g at h
  linear_combination Btheta + 55*h

theorem adjoin_T : Algebra.adjoin ℚ ({algebraMap O K theta} : Set K) = ⊤ := by
  change Algebra.adjoin ℚ ({T}:Set K) = ⊤
  let S := Algebra.adjoin ℚ ({T} : Set K)
  have hT : T ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have hb : B ∈ S := by
    rw [B_poly]
    exact S.mul_mem (S.neg_mem (S.natCast_mem 55))
      (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.pow_mem hT 4)
        (S.mul_mem (S.natCast_mem 3) (S.pow_mem hT 3)))
        (S.mul_mem (S.natCast_mem 2) (S.pow_mem hT 2))) hT) (S.natCast_mem 5))
  refine top_unique ?_
  apply le_trans (show (⊤ : Subalgebra ℚ K) ≤ Algebra.adjoin ℚ ({B} : Set K) from (AdjoinRoot.adjoinRoot_eq_top (f := f)).ge)
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hb)

theorem theta_aeval : aeval theta gZ = 0 := by
  simp only [gZ,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,aeval_X]
  exact theta_eq

theorem ramified_five : (2-theta)^5 ∣ (11:O) := by
  refine ⟨188*theta^4+505*theta^3+99*theta^2-399*theta-111,?_⟩
  have h := theta_eq
  unfold g at h
  linear_combination (188*theta^4-1563*theta^3+4884*theta^2-6801*theta+3563)*h

theorem norm_theta : (Algebra.norm ℤ (2-theta)).natAbs ≤ 11 := by
  have h11 : Algebra.norm ℤ (11:O) = 11^5 := by
    simpa only [Nat.cast_ofNat, RingOfIntegers.rank,degree] using
      Algebra.norm_natCast (R:=ℤ) (S:=O) 11
  have h := map_dvd (Algebra.norm ℤ (S:=O)) ramified_five
  rw [map_pow,h11] at h
  have hd := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow,Int.natAbs_pow] at hd
  change _ ∣ 11^5 at hd
  by_contra! hc
  have hl := Nat.pow_le_pow_left (show 12 ≤ (Algebra.norm ℤ (2-theta)).natAbs by omega) 5
  have hu := Nat.le_of_dvd (show 0 < 11^5 by decide) hd
  omega

theorem totally_real : InfinitePlace.nrComplexPlaces K = 0 := by
  obtain ⟨P,_,hp⟩ := places_exist
  let rep : Bits → U K := fun i => (product_unit theta_eq i).unit
  have hrep (i : Bits) : algebraMap O K (rep i : O) = product T i :=
    product_map (algebraMap O K) theta i
  have hi : Function.Injective (fun i => color (rep i)) := by
    intro i j e
    obtain ⟨z,hz⟩ := same_color degree (x := rep i) (y := rep j) e
    have hz' := congrArg (fun v : U K => algebraMap O K (v:O)) hz
    have hpow : ((z^2:U K):O) = (z:O)^2 := by simp [sq]
    have hne := (z.isUnit.map (algebraMap O K)).ne_zero
    simp only [Units.val_mul,hpow,map_mul,map_pow,hrep] at hz'
    apply signBits_inj
    rw [← hp,← hp,hz',signs_square P hne]
  have hc := Fintype.card_le_of_injective _ hi
  simp only [Bits,Ex,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hc
  have hr : 4 ≤ NumberField.Units.rank K := by
    by_contra! he
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show NumberField.Units.rank K ≤ 3 by omega)
    omega
  have hd := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [degree] at hd
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces] at hr
  omega

end F511Quintic
