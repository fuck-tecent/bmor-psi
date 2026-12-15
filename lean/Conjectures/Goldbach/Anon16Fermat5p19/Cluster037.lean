import Conjectures.Goldbach.Anon16Fermat5p19.Cluster033
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster028
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster036

section
namespace Fermat519

variable {u b v w : ℤ}

theorem DWitness.bodd (hd : DWitness u b v w) : Odd b := by
  by_contra hn
  have hb : (2:ℤ) ∣ b := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hn)
  have hu : Odd u := by
    apply Int.not_even_iff_odd.mp
    intro hu
    exact (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 2)).not_isUnit
      (hd.coprime.isUnit_of_dvd' (even_iff_two_dvd.mp hu) hb)
  have hf : ∀ i j k : ZMod 8, i^2 ≠ 4*(2*j)^19 + 5^71*(2*k+1)^76 := by decide +kernel
  obtain ⟨k,hk⟩ := hu
  obtain ⟨j,hj⟩ := hb
  have he := hd.curve
  rw [hk,hj] at he
  apply hf v j k
  simpa only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using
    congrArg (fun x : ℤ => (x : ZMod 8)) he

end Fermat519
end

section
namespace F519Half
open Polynomial Fermat519
abbrev rat := Int.castRingHom ℚ

def Shape (m:ℕ) (A:ℚ[X]) : Prop :=
  ∃ (a:ℚ) (U:ℤ[X]), a ≠ 0 ∧ Odd (U.coeff 0) ∧ Odd (U.coeff 1) ∧
    C a*A = (U.map rat).comp (C (2^(2*m))*X)

theorem Shape.scale {m:ℕ} {A:ℚ[X]} (h:Shape m A) {c:ℚ} (hc:c≠0) :
    Shape m (C c*A) := by
  obtain ⟨a,U,ha,h0,h1,h⟩ := h
  refine ⟨a/c,U,div_ne_zero ha hc,h0,h1,?_⟩
  rw [←mul_assoc,←map_mul,div_mul_cancel₀ _ hc,h]

theorem Shape.positive {m:ℕ} {A:ℚ[X]} (h:Shape m A) : 1 ≤ A.natDegree := by
  obtain ⟨a,U,ha,h0,h1,h⟩ := h
  have he := congrArg (fun p:ℚ[X] => p.coeff 1) h
  simp only [coeff_C_mul,comp_C_mul_X_coeff,coeff_map,rat,Int.coe_castRingHom,pow_one] at he
  have hu : U.coeff 1 ≠ 0 := by intro e; simp [e] at h1
  apply le_natDegree_of_ne_zero
  intro e
  rw [e,mul_zero] at he
  exact (by positivity : (U.coeff 1:ℚ)*2^(2*m) ≠ 0) he.symm

theorem scaled (x:ℚ) : f.eval (19^2*x) = 19^18*F519Lucas.F x := by
  simp [f,F519Lucas.F]
  ring

theorem even_q {b q r:ℤ} (hb:Odd b) (he:F519Lucas.U b q = 19*r^38) :
    Even q := by
  by_contra hq
  obtain ⟨i,rfl⟩ := hb
  obtain ⟨j,rfl⟩ := Int.not_even_iff_odd.mp hq
  have hd : ∀ a c d:ZMod 4, F519Lucas.U (2*a+1) (2*c+1) ≠ 19*d^38 := by decide +kernel
  apply hd i j r
  simpa only [F519Lucas.U,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_one]
    using congrArg (fun z:ℤ => (z:ZMod 4)) he

theorem shape_linear {b q:ℤ} (hb:Odd b) (hq:0<q) (he:Even q) :
    ∃ m:ℕ, 1≤m ∧ Shape m (X-C (19^2*((b:ℚ)/q^2))) := by
  obtain ⟨m,c,hc,hmc⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hq.ne')
  have hq' : q = 2^m*(c:ℤ) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.natAbs_of_nonneg hq.le]
      using congrArg (fun n:ℕ => (n:ℤ)) hmc
  have hc' : Odd (c:ℤ) := by exact_mod_cast hc
  have hm : 1 ≤ m := by
    by_contra! h
    rw [show m=0 by omega,pow_zero,one_mul] at hq'
    exact (Int.not_even_iff_odd.mpr hc') (hq' ▸ he)
  let U : ℤ[X] := C (-(19^2*b))+C ((c:ℤ)^2)*X
  have hu0 : Odd (U.coeff 0) := by
    simpa [U] using (((by decide : Odd (19:ℤ)).pow (n:=2)).mul hb).neg
  have hu1 : Odd (U.coeff 1) := by
    simp only [U,coeff_add,coeff_C_mul,coeff_C,coeff_X]
    simpa using (hc'.pow (n:=2))
  refine ⟨m,hm,(q:ℚ)^2,U,by positivity,hu0,hu1,?_⟩
  have hq2 : (q:ℚ)^2 = (c:ℚ)^2*2^(2*m) := by
    rw [hq'];push_cast;rw [mul_pow,←pow_mul,Nat.mul_comm m 2,mul_comm]
  rw [mul_sub,←map_mul, mul_left_comm, mul_div_cancel₀ _ (by positivity : (q:ℚ)^2≠0)]
  simp only [U,Polynomial.map_add,Polynomial.map_mul,map_C,map_X,rat,Int.coe_castRingHom,
    Polynomial.add_comp,mul_comp,C_comp,X_comp]
  push_cast
  rw [hq2]
  simp only [map_mul,map_neg,map_pow,map_ofNat]
  ring

theorem start {u b v w:ℤ} (hd:DWitness u b v w) :
    ∃ (m:ℕ) (A V:ℚ[X]), 1≤m ∧ A.Monic ∧ A.natDegree≤4 ∧ A ∣ f-V^2 ∧ Shape m A := by
  obtain ⟨hu,q,he⟩ := F519Twist.to_lucas hd
  obtain ⟨hq,r,hr⟩ := F519Lucas.extract_int hd.bpos hd.b5 hd.coprime hd.nz hu he
  obtain ⟨m,hm,hsh⟩ := shape_linear hd.bodd hq (even_q hd.bodd hr)
  have hcur : ((r:ℚ)^19/q^9)^2 = F519Lucas.F ((b:ℚ)/q^2) := by
    apply F519Lucas.curve (by positivity)
    simpa only [F519Lucas.U,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]
      using congrArg (fun a : ℤ => (a:ℚ)) hr
  refine ⟨m,_,C (19^9*((r:ℚ)^19/q^9)),hm,monic_X_sub_C _,
    by rw [natDegree_X_sub_C]; decide,?_,hsh⟩
  rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_pow,eval_C,scaled,mul_pow,hcur]
  ring

end F519Half
end

section
namespace F519Half
open Polynomial
open scoped nonZeroDivisors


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

theorem reduce_clear {A S : ℚ[X]} (hA : A ≠ 0) (hd : A.natDegree ≤ 4)
    (hs : f ∣ A-S^2) :
    ∃ (t : ℚ) (U : ℤ[X]), t ≠ 0 ∧ U.map two ≠ 0 ∧ U.natDegree < 9 ∧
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
end F519Half
end
