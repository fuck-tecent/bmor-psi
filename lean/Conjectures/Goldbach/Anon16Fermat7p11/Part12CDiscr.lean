import Conjectures.Goldbach.Anon16Fermat7p11.Part5Valuation
import Conjectures.Goldbach.Anon16Fermat7p11.Part7QBase

/- The derivative estimate uses the different as in bangbangcow's
Anon16Fermat5p11.Part086. Here the extension is relative of degree eleven.
Replacing the reciprocal root by an integral generator with valuation
one over two saves a factor of 2^30 in the discriminant estimate. -/
noncomputable section
namespace F711.Descent
open Polynomial NumberField

theorem unit_ne : uC ≠ 0 :=
  left_ne_zero_of_mul (invC ▸ one_ne_zero : uC * (-2*t^2+t+2) ≠ 0)

def η : 𝓞 K := ⟨uC, ((t_int.pow 2).add
    ((isIntegral_natCast 3).mul t_int)).add (isIntegral_natCast 2)⟩

theorem η_unit : IsUnit η := by
  let z : 𝓞 K := ⟨-2*t^2+t+2, (((isIntegral_natCast 2).neg.mul
    (t_int.pow 2)).add t_int).add (isIntegral_natCast 2)⟩
  apply IsUnit.of_mul_eq_one z
  apply RingOfIntegers.ext
  exact invC

def α : L := 2 * algebraMap K L uC * AdjoinRoot.root c3 ^ 5

theorem α_sq : α^2 * AdjoinRoot.root c3 = -(algebraMap K L uC) := by
  have h := c3_root
  rw [map_mul,map_ofNat] at h
  unfold α
  linear_combination algebraMap K L uC * h

theorem α_pow : α^11 = algebraMap (𝓞 K) L (2*(-η^6)) := by
  let u := algebraMap K L uC
  let r := AdjoinRoot.root c3
  have hu : algebraMap (𝓞 K) L η = u := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K L]
    rfl
  rw [map_mul,map_neg,map_pow,map_ofNat,hu]
  calc
    α^11 = (α^2*r)^5 * (2*u) := by unfold α r u; ring
    _ = 2*(-u^6) := by rw [show α^2*r = -u from α_sq]; ring

def β : O := ⟨α, IsIntegral.of_pow (by decide : 0 < 11) (by
  rw [α_pow,IsScalarTower.algebraMap_apply (𝓞 K) O L]
  exact RingOfIntegers.isIntegral_coe _)⟩

theorem β_pow : β^11 = algebraMap (𝓞 K) O (2*(-η^6)) := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap,map_pow,
    RingOfIntegers.coe_eq_algebraMap,← IsScalarTower.algebraMap_apply]
  exact α_pow

theorem primitive_generator : Algebra.adjoin K {algebraMap O L β} = ⊤ := by
  let S := Algebra.adjoin K {α}
  have hα : α ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have hu : algebraMap K L uC ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr unit_ne
  have hr : AdjoinRoot.root c3 = algebraMap K L ((2*uC^5)⁻¹) * α^9 := by
    rw [map_inv₀,map_mul,map_ofNat,map_pow]
    have h0 : 2*(algebraMap K L uC)^5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hu)
    have ha : α ≠ 0 := by
      intro e
      apply neg_ne_zero.mpr hu
      rw [← α_sq,e]
      simp
    apply mul_left_cancel₀ h0
    rw [mul_inv_cancel_left₀ h0]
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    rw [← mul_assoc, mul_comm (α^2), mul_assoc, α_sq]
    have h := α_pow
    rw [map_mul,map_ofNat,map_neg,map_pow,IsScalarTower.algebraMap_apply (𝓞 K) K L η] at h
    change α^11 = 2*(-(algebraMap K L uC)^6) at h
    linear_combination -h
  apply top_unique
  apply le_trans (AdjoinRoot.adjoinRoot_eq_top (f := c3)).ge
  apply Algebra.adjoin_le
  intro x hx
  rw [Set.mem_singleton_iff.mp hx,hr]
  exact S.mul_mem (S.algebraMap_mem _) (S.pow_mem hα 9)

theorem different_mem : 11*β^10 ∈ differentIdeal (𝓞 K) O := by
  let g : (𝓞 K)[X] := X^11-C (2*(-η^6))
  have hg : aeval β g = 0 := by
    unfold g
    rw [map_sub,map_pow,aeval_X,aeval_C,β_pow,sub_self]
  have hd : aeval β (derivative g) ∈ differentIdeal (𝓞 K) O := by
    have h := aeval_derivative_mem_differentIdeal (𝓞 K) K L β primitive_generator
    obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral β) hg
    rw [hq,derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,zero_mul,add_zero]
    exact Ideal.mul_mem_right _ _ h
  unfold g at hd
  rw [map_sub,derivative_X_pow,derivative_C,map_sub,map_zero,sub_zero,map_mul,aeval_C,
    map_natCast,map_pow,aeval_X] at hd
  exact hd

theorem norm_generator : (Algebra.norm ℤ β).natAbs = 2^3 := by
  have hu := (η_unit.pow 6).neg.map (algebraMap (𝓞 K) O)
  have he : Ideal.absNorm (Ideal.span {β}^11) = 2^33 := by
    rw [Ideal.span_singleton_pow,β_pow,map_mul,map_ofNat,
      ← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr hu,Ideal.mul_top]
    simpa [RingOfIntegers.rank,absolute_degree] using (Ideal.absNorm_span_natCast (S := O) 2)
  rw [map_pow,Ideal.absNorm_span_singleton] at he
  exact Nat.pow_left_injective (by decide : 11 ≠ 0) (he.trans (by decide))

theorem discriminant_bound : (NumberField.discr L).natAbs ≤ 11^33*2^30*7^22 := by
  have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr different_mem)
  rw [Ideal.absNorm_span_singleton,map_mul,map_pow,Int.natAbs_mul,Int.natAbs_pow,
    norm_generator, show (11:O) = ((11:ℕ):O) by norm_num,Algebra.norm_natCast,
    RingOfIntegers.rank,absolute_degree,Int.natAbs_pow,Int.natAbs_natCast] at h
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L O,relative_degree]
  exact (Nat.mul_le_mul (Nat.le_of_dvd (by decide) h)
    (Nat.pow_le_pow_left D0.discr_base_le 11)).trans (by decide)

end F711.Descent
end
