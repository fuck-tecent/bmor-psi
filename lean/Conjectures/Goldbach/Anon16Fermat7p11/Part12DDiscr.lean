import Conjectures.Goldbach.Anon16Fermat7p11.Part7Prime
import Conjectures.Goldbach.Anon16Fermat7p11.Part7QBase

/- The two integral generators below minimize the derivative estimate
at different primes. Taking their gcd gives a small bound on the
different without a choice of uniformizer in the base field. -/
noncomputable section
namespace F711.D0
open Polynomial NumberField

local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField L := NumberField.of_module_finite K L

private def w : K := 784*t^2-784*t-196
private def u : 𝓞 K :=
  ⟨244*t^2-196*t-135, (((isIntegral_natCast 244).mul (t_int.pow 2)).sub
    ((isIntegral_natCast 196).mul t_int)).sub (isIntegral_natCast 135)⟩

private theorem unit_u : IsUnit u := by
  let y : 𝓞 K := ⟨108*t^2+244*t+89, (((isIntegral_natCast 108).mul (t_int.pow 2)).add
      ((isIntegral_natCast 244).mul t_int)).add (isIntegral_natCast 89)⟩
  apply IsUnit.of_mul_eq_one y
  apply RingOfIntegers.ext
  change (244*t^2-196*t-135)*(108*t^2+244*t+89) = (1:K)
  linear_combination (26352*t+12016)*cubic

private theorem w_cube : w^3 = 2^6*7^7*(u:K) := by
  change (784*t^2-784*t-196)^3 = 2^6*7^7*(244*t^2-196*t-135)
  linear_combination (481890304*t^3-1927561216*t^2+3975595008*t-7107881984)*cubic

private theorem root_times_w : AdjoinRoot.root d0 ^ 11 * algebraMap K L w = 1 := by
  apply mul_left_cancel₀ (by norm_num : (196:L) ≠ 0)
  rw [← mul_assoc,root_ident,← map_mul,mul_one]
  have hx : (2*t+3)^2/7*w = 196 := by
    unfold w
    linear_combination (448*t+448)*cubic
  rw [hx,map_ofNat]

private def r := (AdjoinRoot.root d0)⁻¹

private theorem r_pow : r^11 = algebraMap K L w := by
  rw [r,inv_pow]
  exact inv_eq_of_mul_eq_one_right root_times_w

private theorem primitive (a : K) (e m k : ℕ) (hm : e*m + 1 = 11*k) (ha : a ≠ 0) :
    Algebra.adjoin K {r^e / algebraMap K L a} = ⊤ := by
  let S := Algebra.adjoin K {r^e / algebraMap K L a}
  have hr : r^e ∈ S := by
    have h := S.mul_mem (Algebra.subset_adjoin
      (Set.mem_singleton (r^e / algebraMap K L a))) (S.algebraMap_mem a)
    rwa [div_mul_cancel₀ _ ((map_ne_zero_iff _ (algebraMap K L).injective).mpr ha)] at h
  have hn : AdjoinRoot.root d0 ≠ 0 := by
    intro h
    have h' := root_times_w
    simp [h] at h'
  have he : AdjoinRoot.root d0 = (r^e)^m * algebraMap K L ((w^k)⁻¹) := by
    rw [map_inv₀,map_pow,← r_pow,← pow_mul,← pow_mul,← hm,pow_succ,mul_inv_rev]
    have hr0 : r ≠ 0 := inv_ne_zero hn
    rw [mul_comm (r⁻¹),← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr0),one_mul,r,inv_inv]
  apply top_unique
  apply le_trans (AdjoinRoot.adjoinRoot_eq_top (f := d0)).ge
  apply Algebra.adjoin_le
  intro x hx
  rw [Set.mem_singleton_iff.mp hx,he]
  exact S.mul_mem (S.pow_mem hr m) (S.algebraMap_mem _)

private theorem deriv_mem (β : O) (x : 𝓞 K) (he : β^11 = algebraMap (𝓞 K) O x)
    (hp : Algebra.adjoin K {algebraMap O L β} = ⊤) :
    11*β^10 ∈ differentIdeal (𝓞 K) O := by
  let g : (𝓞 K)[X] := X^11-C x
  have hg : aeval β g = 0 := by
    unfold g
    rw [map_sub,map_pow,aeval_X,aeval_C,he,sub_self]
  have hd : aeval β (derivative g) ∈ differentIdeal (𝓞 K) O := by
    have h := aeval_derivative_mem_differentIdeal (𝓞 K) K L β hp
    obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral β) hg
    rw [hq,derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,zero_mul,add_zero]
    exact Ideal.mul_mem_right _ _ h
  unfold g at hd
  rw [map_sub,derivative_X_pow,derivative_C,map_sub,map_zero,sub_zero,map_mul,aeval_C,
    map_natCast,map_pow,aeval_X] at hd
  exact hd

private theorem generator (a : K) (e m k i j : ℕ) (hm : e*m + 1 = 11*k) (ha : a ≠ 0)
    (h : (w^e/a^11)^3 = (2^i*7^j:K) * (u:K)^e) :
    Ideal.absNorm (differentIdeal (𝓞 K) O) ∣ 11^33*(2^i*7^j)^10 := by
  let x : 𝓞 K := ⟨w^e/a^11, IsIntegral.of_pow (by decide : 0 < 3) (by
    rw [h]
    exact (((isIntegral_natCast 2).pow i).mul ((isIntegral_natCast 7).pow j)).mul
      (u.prop.pow e))⟩
  have hx : x^3 = (2^i*7^j : 𝓞 K) * u^e := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,map_pow,RingOfIntegers.coe_eq_algebraMap,
      map_mul,map_mul,map_pow,map_pow,map_pow,map_ofNat,map_ofNat]
    exact h
  have hβ : (r^e / algebraMap K L a)^11 = algebraMap (𝓞 K) L x := by
    rw [div_pow,pow_right_comm,r_pow,IsScalarTower.algebraMap_apply (𝓞 K) K L]
    change _ = algebraMap K L (w^e/a^11)
    rw [map_div₀,map_pow,map_pow]
  let β : O := ⟨r^e / algebraMap K L a, IsIntegral.of_pow (by decide : 0 < 11) (by
    rw [hβ,IsScalarTower.algebraMap_apply (𝓞 K) O L]
    exact RingOfIntegers.isIntegral_coe _)⟩
  have hb : β^11 = algebraMap (𝓞 K) O x := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,map_pow,
      RingOfIntegers.coe_eq_algebraMap,← IsScalarTower.algebraMap_apply]
    exact hβ
  have hn : (Algebra.norm ℤ β).natAbs = 2^i*7^j := by
    have hu := (unit_u.pow e).map (algebraMap (𝓞 K) O)
    have he : Ideal.absNorm (Ideal.span {β}^33) = (2^i*7^j)^33 := by
      rw [Ideal.span_singleton_pow,show 33 = 11*3 by decide,pow_mul β,hb,
        ← map_pow,hx,map_mul,← Ideal.span_singleton_mul_span_singleton,
        Ideal.span_singleton_eq_top.mpr hu,Ideal.mul_top]
      have hc : algebraMap (𝓞 K) O (2^i*7^j) = ((2^i*7^j:ℕ):O) := by simp only [map_mul,map_pow,map_ofNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [hc,Ideal.absNorm_span_natCast,RingOfIntegers.rank,absolute_degree]
    rw [map_pow,Ideal.absNorm_span_singleton] at he
    exact Nat.pow_left_injective (by decide : 33 ≠ 0) he
  have hd := deriv_mem β x hb (primitive a e m k hm ha)
  have hdv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hd)
  rw [Ideal.absNorm_span_singleton,map_mul,map_pow,Int.natAbs_mul,Int.natAbs_pow,
    hn, show (11:O) = ((11:ℕ):O) by norm_num,Algebra.norm_natCast,
    RingOfIntegers.rank,absolute_degree,Int.natAbs_pow,Int.natAbs_natCast] at hdv
  exact hdv

theorem discriminant_bound : (NumberField.discr L).natAbs ≤ 11^33*2^30*7^32 := by
  have ha := generator (2*7) 6 9 5 3 9 (by decide) (by norm_num) (by
    rw [div_pow,pow_right_comm w,w_cube]
    field_simp)
  have hb := generator (2^3*7^4) 19 4 7 15 1 (by decide) (by norm_num) (by
    rw [div_pow,pow_right_comm w,w_cube]
    field_simp)
  have hd : Ideal.absNorm (differentIdeal (𝓞 K) O) ∣ 11^33*2^30*7^10 := by
    exact (Nat.dvd_gcd ha hb).trans (by decide)
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L O,relative_degree]
  exact (Nat.mul_le_mul (Nat.le_of_dvd (by decide) hd)
    (Nat.pow_le_pow_left discr_base_le 11)).trans (by decide)

end F711.D0
end
