import Conjectures.Goldbach.Anon16Fermat5p11.Part013

namespace F511Coeffs
open Polynomial F511Weighted

structure Model (f : ℤ[X]) : Prop where
  monic : f.Monic
  deg : f.natDegree = 5
  modtwo : f.map (Int.castRingHom K) = X^5+X^4+X^3+X+1

noncomputable def rootPoly (s a b c d : ℤ) : ℤ[X] :=
  C s + 2*(C a*X+C b*X^2+C c*X^3+C d*X^4)

noncomputable def quad (x y z : ℤ) : ℤ[X] := C x+C y*X+C z*X^2

noncomputable def r (f : ℤ[X]) (k i : ℕ) : ℤ := ((X^k)%ₘf).coeff i

variable {f : ℤ[X]}

private theorem coeffMono (w : ℤ) (k i : ℕ) :
    ((C w*X^k)%ₘf).coeff i = w*r f k i := by
  rw [C_mul', smul_modByMonic, ←C_mul', coeff_C_mul]
  rfl

private theorem basis (h : Model f) (k : ℕ) (hk : k < 5) (i : ℕ) :
    r f k i = if i=k then 1 else 0 := by
  unfold r
  rw [(modByMonic_eq_self_iff h.monic).mpr
    (degree_lt_degree (by rw [natDegree_X_pow,h.deg];exact hk)), coeff_X_pow]

private theorem rootExpansion (s a b c d : ℤ) :
    rootPoly s a b c d ^2 =
      C (s*s)*X^0 + C (4*(s*a))*X^1 +
      C (4*(s*b+a*a))*X^2 + C (4*(s*c+2*(a*b)))*X^3 +
      C (4*(s*d+2*(a*c)+b*b))*X^4 + C (4*(2*(a*d+b*c)))*X^5 +
      C (4*(2*(b*d)+c*c))*X^6 + C (4*(2*(c*d)))*X^7 + C (4*(d*d))*X^8 := by
  unfold rootPoly
  simp only [map_mul, map_add, map_ofNat]
  ring

private theorem productExpansion (s a b c d x y z : ℤ) :
    rootPoly s a b c d * quad x y z =
      C (s*x)*X^0 + C (s*y+2*(a*x))*X^1 +
      C (s*z+2*(b*x+a*y))*X^2 + C (2*(c*x+b*y+a*z))*X^3 +
      C (2*(d*x+c*y+b*z))*X^4 + C (2*(d*y+c*z))*X^5 + C (2*(d*z))*X^6 := by
  unfold rootPoly quad
  simp only [map_mul, map_add, map_ofNat]
  ring

noncomputable def tail (f : ℤ[X]) (a b c d : ℤ) (i : ℕ) : ℤ :=
  2*(a*d+b*c)*r f 5 i+(2*(b*d)+c*c)*r f 6 i+2*(c*d)*r f 7 i+(d*d)*r f 8 i

def SquareRows (f : ℤ[X]) (s a b c d u v : ℤ) : Prop :=
  s*a + tail f a b c d 1 = u ∧ s*b+a*a + tail f a b c d 2 = v ∧
  s*c+2*(a*b) + tail f a b c d 3 = 0 ∧ s*d+2*(a*c)+b*b + tail f a b c d 4 = 0

def ProductRows (f : ℤ[X]) (a b c d x y z L j w : ℤ) : Prop :=
  j*(c*x+b*y+a*z + (d*y+c*z)*r f 5 3 + d*z*r f 6 3) = 2*L*w*z ∧
  d*x+c*y+b*z + (d*y+c*z)*r f 5 4 + d*z*r f 6 4 = 0

set_option maxHeartbeats 1000000 in
theorem square_rows (h : Model f) {s a b c d u v : ℤ}
    (h1 : ((rootPoly s a b c d ^2)%ₘf).coeff 1 = 4*u)
    (h2 : ((rootPoly s a b c d ^2)%ₘf).coeff 2 = 4*v)
    (h3 : ((rootPoly s a b c d ^2)%ₘf).coeff 3 = 0)
    (h4 : ((rootPoly s a b c d ^2)%ₘf).coeff 4 = 0) :
    SquareRows f s a b c d u v := by
  simp only [rootExpansion,add_modByMonic,coeff_add,coeffMono,basis h 0 (by decide),
    basis h 1 (by decide),basis h 2 (by decide),basis h 3 (by decide),
    basis h 4 (by decide)] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  unfold SquareRows tail
  exact ⟨by linarith only [h1],by linarith only [h2],by linarith only [h3],
    by linarith only [h4]⟩

set_option maxHeartbeats 1000000 in
theorem product_rows (h : Model f) {s a b c d x y z L j w : ℤ}
    (h3 : j*((rootPoly s a b c d * quad x y z)%ₘf).coeff 3 = 4*L*w*z)
    (h4 : ((rootPoly s a b c d * quad x y z)%ₘf).coeff 4 = 0) :
    ProductRows f a b c d x y z L j w := by
  simp only [productExpansion,add_modByMonic,coeff_add,coeffMono,basis h 0 (by decide),
    basis h 1 (by decide),basis h 2 (by decide),basis h 3 (by decide),
    basis h 4 (by decide)] at h3 h4
  norm_num at h3 h4
  unfold ProductRows
  exact ⟨by linarith only [h3],by linarith only [h4]⟩

private theorem residual (h : Model f) (n i : ℕ) :
    ((r f n i : ℤ) : K) = ((X^n)%ₘ(X^5+X^4+X^3+X+1 : K[X])).coeff i := by
  change Int.castRingHom K (((X^n)%ₘf).coeff i) = _
  rw [← coeff_map,map_modByMonic _ h.monic,h.modtwo,Polynomial.map_pow,map_X]

theorem residue_basis (h : Model f) :
    (r f 5 3:K)=1 ∧ (r f 5 4:K)=1 ∧
    (r f 6 1:K)=0 ∧ (r f 6 2:K)=1 ∧ (r f 6 3:K)=1 ∧ (r f 6 4:K)=0 ∧
    (r f 8 1:K)=1 ∧ (r f 8 2:K)=1 ∧ (r f 8 3:K)=1 ∧ (r f 8 4:K)=0 := by
  let g : K[X] := X^5+X^4+X^3+X+1
  have hm : g.Monic := by rw [show g = _ from h.modtwo.symm]; exact h.monic.map _
  have hd : g.natDegree = 5 := by
    rw [show g = _ from h.modtwo.symm, h.monic.natDegree_map, h.deg]
  have hc : (2:K[X]) = 0 := by rw [←map_ofNat (C:K →+* K[X]) 2,show (2:K)=0 by decide,map_zero]
  have e5 : (X^5)%ₘg = X^4+X^3+X+1 := by
    have h0 : g ∣ X^5-(X^4+X^3+X+1) := by
      refine ⟨1,?_⟩
      unfold g
      linear_combination -(X^4+X^3+X+1)*hc
    rw [modByMonic_eq_of_dvd_sub hm h0]
    exact (modByMonic_eq_self_iff hm).mpr (degree_lt_degree (by rw [hd]; compute_degree!))
  have e6 : (X^6)%ₘg = X^3+X^2+1 := by
    have h0 : g ∣ X^6-(X^3+X^2+1) := by
      refine ⟨X+1,?_⟩
      unfold g
      linear_combination -(X^5+X^4+X^3+X^2+X+1)*hc
    rw [modByMonic_eq_of_dvd_sub hm h0]
    exact (modByMonic_eq_self_iff hm).mpr (degree_lt_degree (by rw [hd]; compute_degree!))
  have e8 : (X^8)%ₘg = X^3+X^2+X+1 := by
    have h0 : g ∣ X^8-(X^3+X^2+X+1) := by
      refine ⟨X^3+X^2+1,?_⟩
      unfold g
      linear_combination -(X^7+X^6+X^5+X^4+2*X^3+X^2+X+1)*hc
    rw [modByMonic_eq_of_dvd_sub hm h0]
    exact (modByMonic_eq_self_iff hm).mpr (degree_lt_degree (by rw [hd]; compute_degree!))
  unfold g at e5 e6 e8
  simp only [residual h,e5,e6,e8,coeff_add,coeff_X_pow,coeff_X,coeff_one]
  norm_num

end F511Coeffs
