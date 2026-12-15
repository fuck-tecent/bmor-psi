import Conjectures.Goldbach.Anon16Fermat7p11.Part5Upper

noncomputable section
namespace F711.Descent
open NumberField IsDedekindDomain

abbrev O := 𝓞 L

def T : O := ⟨algebraMap K L t,t_int.map (IsScalarTower.toAlgHom ℤ K L)⟩

theorem cubic_T : T^3 + T^2 - 2*T - 1 = 0 := by
  apply NumberField.RingOfIntegers.ext
  have h := congrArg (algebraMap K L) cubic
  simp only [map_sub,map_mul,map_add,map_pow,map_zero,map_one,map_ofNat] at h
  simp only [map_sub,map_mul,map_add,map_pow,
    map_zero,map_one,map_ofNat]
  exact h

def W (x : O) := -4*(x^2+3*x+2)

/-- The reciprocal of the branch coordinate is integral. -/
theorem integral_root : ∃ s : O, s^11 = W T := by
  let i := algebraMap K L
  let r := AdjoinRoot.root c3
  have hw : (W T : L) = -(i (4*uC)) := by
    simp only [W,uC,map_neg,map_add,map_mul,map_pow,
      map_ofNat,neg_mul]
    rfl
  have he : r^11 * (W T : L) = 1 := by
    rw [hw,mul_neg,mul_comm,show i (4*uC) * r^11 = -1 from c3_root,neg_neg]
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
  let u := -(T^2 + 3*T + 2)
  have hu : u ∉ v.asIdeal := by
    intro hm
    have he : u*(2*T^2-T-2) = 1 := by
      unfold u
      linear_combination (-2*T-3)*cubic_T
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (he ▸ v.asIdeal.mul_mem_right (2*T^2-T-2) hm))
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

/- Same binomial shift argument as the D0 builder's Part7Prime.
The residue of the shift and the inverse of the quotient are specific to C. -/
set_option maxHeartbeats 1200000 in
theorem ramified_eleven (v : HeightOneSpectrum O) (h : (11:O) ∈ v.asIdeal) :
    v.asIdeal^11 ∣ Ideal.span {(11:O)} := by
  obtain ⟨s,hs⟩ := integral_root
  let x := T
  have hx : x^3+x^2-2*x-1=0 := cubic_T
  let b := 3*x^2+4*x+4
  let c := -54157097512*x^2-121627892849*x-43403035234
  have he : W x - b^11 = 11*c := by
    unfold W b c
    linear_combination (-177147*x^19 - 2421009*x^18 - 17852481*x^17 - 91092924*x^16 -
      356964327*x^15 - 1134838674*x^14 - 3032260920*x^13 - 6979216851*x^12 -
      14108909103*x^11 - 25465317039*x^10 - 41679688578*x^9 - 62818506763*x^8 -
      88603481512*x^7 - 118861721072*x^6 - 154085266795*x^5 - 195581385757*x^4 -
      245618637993*x^3 - 306887381244*x^2 - 383002297459*x - 477429193262)*hx
  have hc : c ∉ v.asIdeal := by
    intro hm
    let d := 6133708667*x^2 + 13792475478*x + 4923372501
    have h1 : c*(-x) - 11*d = 1 := by
      unfold c d
      linear_combination 54157097512*hx
    have h2 := v.asIdeal.sub_mem (v.asIdeal.mul_mem_right (-x) hm) (v.asIdeal.mul_mem_right d h)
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

end F711.Descent
end
