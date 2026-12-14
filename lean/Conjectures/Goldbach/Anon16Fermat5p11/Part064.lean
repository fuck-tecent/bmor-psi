import Conjectures.Goldbach.Anon16Fermat5p11.Part058

namespace F511Half
open Polynomial
open scoped nonZeroDivisors

abbrev rat := Int.castRingHom ℚ

theorem odd_of_nonzero {z : ℤ} (h : (z : ZMod 2) ≠ 0) : Odd z := by
  rw [← Int.not_even_iff_odd, even_iff_two_dvd]
  intro hd
  exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mpr hd)

theorem primitive_mod_two {p : ℤ[X]} (hp : p.IsPrimitive) : p.map two ≠ 0 := by
  intro h
  have hd : C (2:ℤ) ∣ p := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have hi := congrArg (fun q : (ZMod 2)[X] => q.coeff i) h
    simp only [coeff_map, coeff_zero] at hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hi
  have hc := dvd_content_iff_C_dvd.mpr hd
  rw [hp.content_eq_one] at hc
  exact (by decide : ¬(2:ℤ) ∣ 1) hc

theorem clear {p : ℚ[X]} (hp : p ≠ 0) :
    ∃ (t : ℚ) (P : ℤ[X]), t ≠ 0 ∧ P.map two ≠ 0 ∧
    P.map rat = C t * p ∧ P.natDegree = p.natDegree := by
  let g := IsLocalization.integerNormalization ℤ⁰ p
  obtain ⟨b,hb,h⟩ := IsLocalization.integerNormalization_spec ℤ⁰ p
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hg : g ≠ 0 := mt IsFractionRing.integerNormalization_eq_zero_iff.mp hp
  have hc : (g.content : ℚ) ≠ 0 := by exact_mod_cast mt content_eq_zero_iff.mp hg
  have hbq : (b:ℚ) ≠ 0 := by exact_mod_cast hb'
  let t := (b:ℚ) / g.content
  have ht : t ≠ 0 := div_ne_zero hbq hc
  have he : g.primPart.map rat = C t * p := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hc)
    have hh : g.map rat = C (b:ℚ) * p := by simpa [C_mul',rat,g] using h
    conv_lhs => arg 1; rw [← show rat g.content = (g.content:ℚ) from rfl, ←map_C]
    rw [← Polynomial.map_mul,←g.eq_C_content_mul_primPart,hh,←mul_assoc,←C_mul,
      show (g.content:ℚ)*t = (b:ℚ) by unfold t; field_simp]
  refine ⟨t,g.primPart,ht,primitive_mod_two g.isPrimitive_primPart,he,?_⟩
  have hr : Function.Injective rat := Int.cast_injective
  rw [← natDegree_map_eq_of_injective hr,he,natDegree_C_mul ht]

theorem f_ne_one : f ≠ 1 := by
  intro h
  have ht := f_deg
  rw [h,natDegree_one] at ht
  contradiction

theorem reduce_clear {A S : ℚ[X]} (hA : A ≠ 0) (hd : A.natDegree ≤ 2)
    (hs : f ∣ A-S^2) :
    ∃ (t : ℚ) (U : ℤ[X]), t ≠ 0 ∧ U.map two ≠ 0 ∧ U.natDegree < 5 ∧
    f ∣ U.map rat - C t*S ∧ ((U^2)%ₘfZ).map rat = C (t^2)*A := by
  let T := S %ₘ f
  have hT : f ∣ T-S := dvd_modByMonic_sub _ _
  have hT2 := hT.trans (sub_dvd_pow_sub_pow T S 2)
  have hA' : f ∣ T^2-A := by
    convert dvd_sub hT2 hs using 1
    ring
  have ht : T ≠ 0 := by
    intro e
    simp only [e,zero_pow (by decide:2≠0),zero_sub,dvd_neg] at hA'
    exact hA (eq_zero_of_dvd_of_natDegree_lt hA' (by rw [f_deg];omega))
  obtain ⟨t,U,ht,hU,he,hdu⟩ := clear ht
  refine ⟨t,U,ht,hU,?_,?_,?_⟩
  · rw [hdu,←f_deg]
    exact natDegree_modByMonic_lt _ f_monic f_ne_one
  · rw [he,←mul_sub]
    exact dvd_mul_of_dvd_right hT _
  · have hz : f ∣ (C t*T)^2-C (t^2)*A := by
      rw [map_pow,mul_pow,←mul_sub]
      exact dvd_mul_of_dvd_right hA' _
    rw [map_modByMonic rat fZ_monic,show fZ.map rat = f from fZ_rat, Polynomial.map_pow, he,
      modByMonic_eq_of_dvd_sub f_monic hz]
    apply (modByMonic_eq_self_iff f_monic).mpr
    apply degree_lt_degree
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [f_deg];omega)
end F511Half
