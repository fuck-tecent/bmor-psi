import Conjectures.Goldbach.Anon16Fermat5p11.Part072
import Conjectures.Goldbach.Anon16Fermat5p11.Part057
import Conjectures.Goldbach.Anon16Fermat5p11.Part045
import Conjectures.Goldbach.Anon16Fermat5p11.Part049

namespace F511Half
open Polynomial F511Coeffs

theorem quad_repr {R : ℤ[X]} (hd : R.natDegree ≤ 2) (hR : R.map two ≠ 0) :
    ∃ x y z : ℤ, ¬ (Even x ∧ Even y ∧ Even z) ∧ R = quad x y z := by
  have he : R = quad (R.coeff 0) (R.coeff 1) (R.coeff 2) := by
    ext i
    simp only [quad,coeff_add,coeff_C_mul,coeff_X,coeff_X_pow,coeff_C]
    by_cases h : i ≤ 2
    · interval_cases i <;> simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < i)]
      simp [show i≠0 by omega,show 1≠i by omega,show i≠2 by omega]
  refine ⟨_,_,_,?_,he⟩
  rintro ⟨h0,h1,h2⟩
  apply hR
  conv_lhs => rw [he]
  simp only [quad,two,Polynomial.map_add,Polynomial.map_mul,map_C,Int.coe_castRingHom,
    ZMod.intCast_eq_zero_iff_even.mpr h0,ZMod.intCast_eq_zero_iff_even.mpr h1,
    ZMod.intCast_eq_zero_iff_even.mpr h2,map_zero,zero_mul,add_zero]

theorem high_map {U R : ℤ[X]} {P S Q : ℚ[X]} {t k : ℚ}
    (hp : P.natDegree ≤ 3) (hU : f ∣ U.map rat - C t*S) (hQ : R.map rat = C k*Q)
    (hP : f ∣ P-S*Q) : ((U*R)%ₘfZ).map rat = C (t*k) * P := by
  have hd : f ∣ U.map rat*R.map rat - C (t*k)*P := by
    rw [hQ,map_mul]
    convert dvd_sub (dvd_mul_of_dvd_left hU (C k*Q))
      (dvd_mul_of_dvd_right hP (C t*C k)) using 1
    ring
  rw [map_modByMonic rat fZ_monic,show fZ.map rat = f from fZ_rat,Polynomial.map_mul,
    modByMonic_eq_of_dvd_sub f_monic hd]
  apply (modByMonic_eq_self_iff f_monic).mpr
  exact degree_lt_degree ((natDegree_C_mul_le _ _).trans_lt (by rw [f_deg];omega))

theorem low_rows {U : ℤ[X]} {m : ℕ} {A : ℚ[X]} {t : ℚ}
    (hm : 1 ≤ m) (ha : Shape m A) (hd : A.natDegree ≤ 2)
    (ht : t ≠ 0) (hU : U.map two ≠ 0) (hdU : U.natDegree < 5)
    (hmap : (U^2 %ₘ fZ).map rat = C (t^2)*A) :
    ∃ s a b c d u v : ℤ, Odd s ∧ Odd u ∧ U = rootPoly s a b c d ∧
    (U^2 %ₘ fZ).coeff 1 = 4*2^(2*m-2)*u ∧
    (U^2 %ₘ fZ).coeff 2 = 16*(2^(2*m-2))^2*v ∧
    (U^2 %ₘ fZ).coeff 3 = 0 ∧ (U^2 %ₘ fZ).coeff 4 = 0 := by
  let W := U^2 %ₘ fZ
  have hW : W.natDegree ≤ 2 := by
    rw [← natDegree_map_eq_of_injective (show Function.Injective rat from Int.cast_injective)]
    change (Polynomial.map rat (U^2 %ₘ fZ)).natDegree ≤ 2
    rw [hmap]
    exact (natDegree_C_mul_le _ _).trans hd
  have hw : Shape m (W.map rat) := by
    unfold W
    rw [hmap]
    exact ha.scale (pow_ne_zero _ ht)
  obtain ⟨u,v,hu,h1,h2⟩ := split_nat hw
  obtain ⟨hu1,ho⟩ := root_unity hdU hU (show W=U^2 %ₘ fZ from rfl) hW
    (by rw [h1]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    (by rw [h2]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  obtain ⟨s,a,b,c,d,hs,hr⟩ := root_repr hdU hu1
  refine ⟨s,a,b,c,d,u,v,hs,hu ho,hr,?_,?_,coeff_eq_zero_of_natDegree_lt
    (show W.natDegree < 3 by omega),coeff_eq_zero_of_natDegree_lt (show W.natDegree < 4 by omega)⟩
  · rw [h1,←show (2:ℤ)^2=4 by decide,←pow_add,show 2+(2*m-2)=2*m by omega]
  · rw [h2,←show (2:ℤ)^4=16 by decide,←pow_mul,←pow_add,show 4+(2*m-2)*2=4*m by omega]

def EndShape (Q : ℚ[X]) : Prop :=
  Q.natDegree=2 ∧ ∃ a b c : ℤ, Odd a ∧
  (a:ℚ)*Q.coeff 1=((a+4*b:ℤ):ℚ)*Q.coeff 2 ∧
  (a:ℚ)*Q.coeff 0=((2*a+4*c:ℤ):ℚ)*Q.coeff 2

theorem bridge {m : ℕ} {w P Q S : ℚ[X]} (hm : 1 ≤ m) (h : Shape m w)
    (hd : w.natDegree ≤ 2) (hq : Q ≠ 0) (hp : P.natDegree ≤ 3)
    (hdq : Q.natDegree ≤ 2) (he : P^2-w*Q^2=f) (hdv : Q∣f-P^2)
    (hs : f ∣ w-S^2) (hps : f ∣ P-S*Q) :
    (1<m → Shape (m-1) Q) ∧ (m=1 → EndShape Q) := by
  have hw : w ≠ 0 := by intro e; exact h.1 (by rw [e,coeff_zero])
  obtain ⟨t,U,ht,hU,hdu,hmod,hW⟩ := reduce_clear hw hd hs
  obtain ⟨k,R,hk,hR,hmap,hdr⟩ := clear hq
  obtain ⟨x,y,z,hxyz,rfl⟩ := quad_repr (hdr.trans_le hdq) hR
  obtain ⟨s,a,b,c,d,u,v,hs',hu,rfl,h1,h2,h3,h4⟩ := low_rows hm h hd ht hU hdu hW
  have hH := high_map hp hmod hmap hps
  obtain ⟨j,l,hj,h5⟩ := highest hp hd hdq he hH hW hmap h2
  rw [show (quad x y z).coeff 2 = z by simp only [quad,coeff_add,coeff_C_mul,coeff_X,coeff_X_pow,coeff_C];simp] at h5
  have h6 : ((rootPoly s a b c d * quad x y z)%ₘfZ).coeff 4=0 := by
    apply coeff_eq_zero_of_natDegree_lt
    rw [←natDegree_map_eq_of_injective (show Function.Injective rat from Int.cast_injective),hH]
    exact (natDegree_C_mul_le _ _).trans_lt (by omega)
  have hstep := F511Coeffs.step hs_fZ hs' hu hj hxyz h1 h2 h3 h4 h5 h6
  apply after_step hm rfl hdq hdv hk _ hstep
  simpa [quad,rat] using hmap.symm

end F511Half
