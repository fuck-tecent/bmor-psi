import Conjectures.Goldbach.FctCube9.C9CubicNorm
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral

open Polynomial Algebra NumberField Module
namespace FctCube9.PureCubic

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1500000 in
theorem norm_mod8 : ∀ u v w : ZMod 8, N u v w = 0 → N (u+2) v w = 0 →
    u.val % 2 = 0 ∧ v.val % 2 = 0 ∧ w.val % 2 = 0 := by decide

theorem norm_even {u v w : ℤ} (h : 8 ∣ N u v w) (h' : 8 ∣ N (u+2) v w) :
    2 ∣ u ∧ 2 ∣ v ∧ 2 ∣ w := by
  have hu : (↑(N u v w) : ZMod 8) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by norm_num; exact h)
  have hv : (↑(N (u+2) v w) : ZMod 8) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by norm_num; exact h')
  simp only [N] at hu hv
  push_cast at hu hv
  obtain ⟨h1,h2,h3⟩ := norm_mod8 u v w hu hv
  have aux (x : ℤ) (hx : (x : ZMod 8).val % 2 = 0) : 2 ∣ x := by
    have hh : ((x : ZMod 8).val : ℤ) = x % 8 := by rw [ZMod.val_intCast]; omega
    omega
  exact ⟨aux u h1,aux v h2,aux w h3⟩

theorem norm_dvd8 {u v w : ℤ} {x : K} (hx : IsIntegral ℤ x)
    (he : 2*x = (u:K)+v*a+w*a^2) : 8 ∣ N u v w := by
  let y : 𝓞 K := ⟨x,hx⟩
  have hi : 2*y=(u:𝓞 K)+v*A+w*A^2 := by
    apply RingOfIntegers.coe_injective
    simp only [map_add,map_mul,map_pow,map_intCast,map_ofNat]
    exact he
  rw [← norm_z,← hi,map_mul]
  have hn : Algebra.norm ℤ (2:𝓞 K) = 8 := by
    simpa [RingOfIntegers.rank,degree] using (Algebra.norm_natCast (S:=𝓞 K) ℤ 2)
  rw [hn]; exact dvd_mul_right _ _

theorem halve {x : K} (hx : IsIntegral ℤ x) (hd : (2:ℤ) • x ∈ adjoin ℤ ({a}:Set K)) :
    x ∈ adjoin ℤ ({a}:Set K) := by
  obtain ⟨u,v,w,he⟩ := adjoinCoordinates a_relation hd
  rw [zsmul_eq_mul,Int.cast_ofNat] at he
  have he' : 2*(x+1)=((u+2:ℤ):K)+v*a+w*a^2 := by
    push_cast
    linear_combination he
  obtain ⟨⟨u',rfl⟩,⟨v',rfl⟩,⟨w',rfl⟩⟩ :=
    norm_even (norm_dvd8 hx he) (norm_dvd8 (hx.add isIntegral_one) he')
  have ex : x = (u':K)+v'*a+w'*a^2 := by
    apply mul_left_cancel₀ (by norm_num : (2:K)≠0)
    rw [he]; push_cast; ring
  rw [ex]
  have hA : a ∈ adjoin ℤ ({a}:Set K) := subset_adjoin (Set.mem_singleton _)
  exact add_mem (add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) hA))
    (mul_mem (intCast_mem _ _) (pow_mem hA 2))

theorem in_adjoin {x : K} (hx : IsIntegral ℤ x) : x ∈ adjoin ℤ ({a}:Set K) := by
  have h1 := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=pb) (integral_b
    (show pb.gen^3+3*pb.gen^2-6=0 from a_relation)) hx
  rw [discr_power,pb_gen] at h1
  have h2 : (2:ℤ) • ((2:ℤ) • ((3:ℤ)^4 • x)) ∈ adjoin ℤ ({a}:Set K) := by
    rw [show (2:ℤ) • ((2:ℤ) • ((3:ℤ)^4 • x)) = -((-324:ℚ) • x) by
      rw [← mul_smul, ← mul_smul, zsmul_eq_mul,Algebra.smul_def]
      norm_num]
    exact neg_mem h1
  have h3 := halve (hx.smul ((3:ℤ)^4)) (halve ((hx.smul ((3:ℤ)^4)).smul (2:ℤ)) h2)
  refine mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B:=pb)
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (3:ℤ).natAbs))
    (integral_b a_relation) hx h3 ?_
  rw [pb_gen,minpoly_b a_relation]
  exact eisenstein_F

theorem maximal_order : IsIntegralClosure (adjoin ℤ ({a}:Set K)) ℤ K := by
  refine ⟨Subtype.val_injective,fun {x} => ⟨fun h => ⟨⟨x,in_adjoin h⟩,rfl⟩,?_⟩⟩
  rintro ⟨y,rfl⟩
  exact (adjoin_le_integralClosure (integral_b a_relation)) y.property

theorem integralCoordinates (x : 𝓞 K) :
    ∃ p q r : ℤ, x=(p:𝓞 K)+q*A+r*A^2 := by
  obtain ⟨p,q,r,he⟩ := adjoinCoordinates a_relation (in_adjoin x.isIntegral_coe)
  refine ⟨p,q,r,RingOfIntegers.coe_injective ?_⟩
  simp only [map_add,map_pow,map_mul,map_intCast]
  exact he

theorem discr_K : NumberField.discr K = -324 := by
  have hi : IsIntegral ℤ pb.gen := integral_b a_relation
  have hmin := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  apply Int.cast_injective (α:=ℚ)
  rw [NumberField.coe_discr]
  convert (Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral K
    (b:=integralBasis K) (b':=pb.basis) ?_ ?_).trans discr_power using 1
  · norm_num
  · intro i j
    rw [Basis.toMatrix_apply,pb.basis_eq_pow]
    let y : 𝓞 K := ⟨pb.gen^j.val,hi.pow j.val⟩
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K y) i)
    rw [NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  · intro i j
    rw [Basis.toMatrix_apply,NumberField.integralBasis_apply]
    have had := in_adjoin (RingOfIntegers.basis K j).isIntegral_coe
    rw [Algebra.adjoin_singleton_eq_range_aeval] at had
    obtain ⟨P,hP⟩ := had
    change aeval pb.gen P = _ at hP
    rw [← hP,aeval_eq_sum_range,map_sum,Finset.sum_apply']
    refine IsIntegral.sum _ fun n _ => ?_
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply ℤ ℚ K,← Algebra.smul_def,
      map_smul,algebraMap_smul]
    exact (PowerBasis.repr_gen_pow_isIntegral hi hmin _ _).smul _




end FctCube9.PureCubic
