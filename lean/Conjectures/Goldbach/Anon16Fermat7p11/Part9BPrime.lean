import Conjectures.Goldbach.Anon16Fermat7p11.Part9AField

noncomputable section
namespace F711.D4
open NumberField IsDedekindDomain
open Descent (uD)

/- The prime computations follow Part5Valuation and Part7Prime, with the
reciprocal root of D4 and the shift giving its Eisenstein equation at 11. -/

abbrev O := 𝓞 L

def T : O := ⟨algebraMap K L t,t_int.map (IsScalarTower.toAlgHom ℤ K L)⟩

theorem cubic_T : T^3 + T^2 - 2*T - 1 = 0 := by
  apply NumberField.RingOfIntegers.ext
  have h := congrArg (algebraMap K L) cubic
  simp only [map_sub,map_mul,map_add,map_pow,map_zero,map_one,map_ofNat] at h
  simp only [map_sub,map_mul,map_add,map_pow,
    map_zero,map_one,map_ofNat]
  exact h

def W (x : O) := 4*(20*x^2+11*x-45)

/-- The reciprocal of the branch coordinate is integral. -/
theorem integral_root : ∃ s : O, s^11 = W T := by
  let i := algebraMap K L
  let r := AdjoinRoot.root d4
  have hw : (W T : L) = i (4*uD) := by
    simp only [W,uD,map_sub,map_add,map_mul,map_pow,map_ofNat]
    rfl
  have he : r^11 * (W T : L) = 1 := by
    rw [hw,mul_comm]
    exact root_ident
  have h : (r⁻¹)^11 = (W T : L) := by rw [inv_pow]; exact inv_eq_of_mul_eq_one_right he
  have hi : IsIntegral ℤ r⁻¹ := IsIntegral.of_pow (by decide : 0 < 11) (by
    rw [h]
    exact (W T).prop)
  let z : O := ⟨r⁻¹,hi⟩
  refine ⟨z,RingOfIntegers.ext ?_⟩
  rw [RingOfIntegers.coe_eq_algebraMap,map_pow]
  exact h

theorem ramified_two (v : HeightOneSpectrum O) (h : (2:O) ∈ v.asIdeal) :
    v.asIdeal^11 ∣ Ideal.span {(2:O)} := by
  obtain ⟨s,hs⟩ := integral_root
  let u := 20*T^2+11*T-45
  have hu : u ∉ v.asIdeal := by
    intro hm
    have he : u*(T^2-4*T-2) = 1 := by
      unfold u
      linear_combination (20*T-89)*cubic_T
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (he ▸ v.asIdeal.mul_mem_right (T^2-4*T-2) hm))
  have he : s^11 = 2^2*u := by rw [hs]; unfold W u; ring
  have hs0 : s ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 11 ≠ 0)] at he
    exact mul_ne_zero (by norm_num) (fun (h0 : u = 0) => hu (h0 ▸ v.asIdeal.zero_mem)) he.symm
  have he' := congrArg v.intValuation he
  have h2 : (2:O) ≠ 0 := by norm_num
  rw [map_pow,map_mul,map_pow,(v.intValuation_eq_one_iff_mem_primeCompl u).mpr hu,
    mul_one,v.intValuation_eq_exp_neg_multiplicity hs0,v.intValuation_eq_exp_neg_multiplicity h2,
    ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_inj,nsmul_eq_mul,nsmul_eq_mul] at he'
  have hl := (v.intValuation_lt_one_iff_mem _).mpr h
  rw [v.intValuation_eq_exp_neg_multiplicity h2,← WithZero.exp_zero,WithZero.exp_lt_exp] at hl
  rw [← v.intValuation_le_pow_iff_dvd,v.intValuation_eq_exp_neg_multiplicity h2,
    WithZero.exp_le_exp]
  norm_num at he' ⊢
  omega

set_option maxHeartbeats 1200000 in
theorem ramified_eleven (v : HeightOneSpectrum O) (h : (11:O) ∈ v.asIdeal) :
    v.asIdeal^11 ∣ Ideal.span {(11:O)} := by
  obtain ⟨s,hs⟩ := integral_root
  let x := T
  have hx : x^3+x^2-2*x-1=0 := cubic_T
  let b := -3*x^2-3*x+5
  let c := 8852911*x^2+4934320*x-19853884
  have he : W x - b^11 = 11*c := by
    unfold W b c
    linear_combination (177147*x^19 + 1771470*x^18 + 5078214*x^17 - 4605822*x^16 -
      44089920*x^15 - 24347871*x^14 + 170376048*x^13 + 167699160*x^12 - 431910630*x^11 -
      452689317*x^10 + 833262309*x^9 + 665945874*x^8 - 1246602393*x^7 - 450394425*x^6 +
      1311171138*x^5 - 134018631*x^4 - 765199143*x^3 + 430067394*x^2 + 71140689*x -
      169564419)*hx
  have hc : c ∉ v.asIdeal := by
    intro hm
    let d := -2873581*x^2-1599044*x+6449081
    have h1 : c*(-4*x^2+4*x-1) - 11*d = 1 := by
      unfold c d
      linear_combination (51086008 - 35411644*x)*hx
    have h2 := v.asIdeal.sub_mem (v.asIdeal.mul_mem_right (-4*x^2+4*x-1) hm)
      (v.asIdeal.mul_mem_right d h)
    rw [h1] at h2
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h2)
  let y := s-b
  let q := b^10 + 5*b^9*y + 15*b^8*y^2 + 30*b^7*y^3 + 42*b^6*y^4 + 42*b^5*y^5 +
    30*b^4*y^6 + 15*b^3*y^7 + 5*b^2*y^8 + b*y^9
  have hy : y^11 = 11*(c-y*q) := by
    have hy' : (y+b)^11 - b^11 = 11*c := by
      rw [show y+b=s from sub_add_cancel _ _,hs]
      exact he
    unfold q
    linear_combination hy'
  have hym : y ∈ v.asIdeal :=
    v.isPrime.mem_of_pow_mem 11 (by rw [hy]; exact v.asIdeal.mul_mem_right _ h)
  have hn : c-y*q ∉ v.asIdeal := by
    intro hm
    exact hc (by simpa using v.asIdeal.add_mem hm (v.asIdeal.mul_mem_right q hym))
  have hv := congrArg v.intValuation hy
  rw [map_mul,(v.intValuation_eq_one_iff_mem_primeCompl (c-y*q)).mpr hn,mul_one] at hv
  rw [← v.intValuation_le_pow_iff_dvd,← hv,v.intValuation_le_pow_iff_mem]
  exact Ideal.pow_mem_pow hym _

end F711.D4
end
