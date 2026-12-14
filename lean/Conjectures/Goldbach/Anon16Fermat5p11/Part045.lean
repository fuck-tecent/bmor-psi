import Conjectures.Goldbach.Anon16Fermat5p11.Part034

namespace F511Coeffs
open Polynomial F511Weighted

variable {f : ℤ[X]}

private theorem classify (h : Model f) {s a b c d u v : ℤ} (hs : Odd s)
    (hv : Even v) (hr : SquareRows f s a b c d u v) :
    (a:K) = (u:K) ∧ (b:K) = 0 ∧ (c:K) = (u:K) ∧ (d:K) = 0 := by
  obtain ⟨i1,i2,i3,i4⟩ := hr
  obtain ⟨_,_,h61,h62,h63,h64,h81,h82,h83,h84⟩ := residue_basis h
  have t1 := congrArg (fun i : ℤ => (i:K)) i1
  have t2 := congrArg (fun i : ℤ => (i:K)) i2
  have t3 := congrArg (fun i : ℤ => (i:K)) i3
  have t4 := congrArg (fun i : ℤ => (i:K)) i4
  simp only [tail,Int.cast_add,Int.cast_mul,Int.cast_zero,Int.cast_ofNat,show (2:K)=0 by decide,
    ZMod.intCast_eq_one_iff_odd.mpr hs,ZMod.intCast_eq_zero_iff_even.mpr hv,
    h61,h62,h63,h64,h81,h82,h83,h84,zero_mul,mul_zero,one_mul,mul_one,
    zero_add,add_zero,←sq,Int.cast_pow] at t1 t2 t3 t4
  apply low_one
  · exact t1
  · simpa only [add_assoc] using t2
  · simpa only [add_assoc] using t3
  · exact t4

private theorem terminal (h : Model f) {s a b c d x y z u v j w : ℤ}
    (hs : Odd s) (hu : Odd u) (hj : Odd j)
    (hxyz : ¬ (Even x ∧ Even y ∧ Even z))
    (hr : SquareRows f s a b c d u (4*v))
    (hQ : ProductRows f a b c d x y z 1 j w) :
    Even x ∧ Odd y ∧ Odd z := by
  have hv : Even (4*v) := ⟨2*v, by ring⟩
  obtain ⟨ha,hb,hc,hd⟩ := classify h hs hv hr
  obtain ⟨h53,h54,h61,h62,h63,h64,_⟩ := residue_basis h
  have t1 := congrArg (fun i : ℤ => (i:K)) hQ.1
  have t2 := congrArg (fun i : ℤ => (i:K)) hQ.2
  simp only [Int.cast_add,Int.cast_mul,Int.cast_zero,Int.cast_ofNat,show (2:K)=0 by decide,
    ZMod.intCast_eq_one_iff_odd.mpr hj,ha,hb,hc,hd,ZMod.intCast_eq_one_iff_odd.mpr hu,
    h53,h54,h63,h64,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero] at t1 t2
  have hn : ¬ ((x:K)=0 ∧ (y:K)=0 ∧ (z:K)=0) := by
    simpa only [ZMod.intCast_eq_zero_iff_even] using hxyz
  simpa only [ZMod.intCast_eq_zero_iff_even,ZMod.intCast_eq_one_iff_odd]
    using high_one _ _ _ hn t1 t2

private theorem tail_dvd {a b c d k : ℤ} (hh : High a b c d k) (i : ℕ) :
    k ∣ tail f a b c d i := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hh
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_add h1 h2) _) _) (dvd_mul_of_dvd_left
    (dvd_add (dvd_mul_of_dvd_right h3 _) h4) _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5 _) _)) (dvd_mul_of_dvd_left h6 _)

private theorem tail_low {s a b c d u v : ℤ} (hr : SquareRows f s a b c d u v)
    (k : ℤ) (hh : High a b c d k) : Low s a b c d u v k := by
  obtain ⟨e1,e2,e3,e4⟩ := hr
  have sub {x y z : ℤ} (he : x+y=z) (hy : k ∣ y) : k ∣ x-z := by
    rw [←he, show x-(x+y) = -y by ring]
    exact dvd_neg.mpr hy
  exact ⟨sub e1 (tail_dvd hh _),sub e2 (tail_dvd hh _),
    by simpa only [sub_zero] using sub e3 (tail_dvd (f:=f) hh 3),
    by simpa only [sub_zero] using sub e4 (tail_dvd (f:=f) hh 4)⟩

private theorem scaled_odd {s A B C D u v L : ℤ}
    (hs : Odd s) (hu : Odd u) (hL : L ≠ 0) (hl : Even L)
    (hr : SquareRows f s (L*A) (L^2*B) (L^3*C) (L^4*D) (L*u) (4*L^2*v)) :
    Odd A ∧ Odd B ∧ Even C ∧ Odd D := by
  have hh : High (L*A) (L^2*B) (L^3*C) (L^4*D) (2*L^4) := by
    obtain ⟨e,he⟩ := hl
    have he' : L=2*e := by omega
    rw [he']
    exact ⟨⟨e*A*D,by ring⟩,⟨e*B*C,by ring⟩,⟨2*e^2*B*D,by ring⟩,
      ⟨2*e^2*C*C,by ring⟩,⟨4*e^3*C*D,by ring⟩,⟨8*e^4*D*D,by ring⟩⟩
  obtain ⟨⟨k,hk⟩,⟨l,hl⟩,⟨p,hp⟩,⟨q,hq⟩⟩ := tail_low hr _ hh
  have e1 : s*A = u + 2*L^3*k := by
    apply mul_left_cancel₀ hL; linear_combination hk
  have e2 : s*B+A*A = 4*v+2*L^2*l := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hL); linear_combination hl
  have e3 : s*C+2*(A*B) = 2*L*p := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hL); linear_combination hp
  have e4 : s*D+2*(A*C)+B*B = 2*q := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hL); linear_combination hq
  have t1 := congrArg (fun i : ℤ => (i:K)) e1
  have t2 := congrArg (fun i : ℤ => (i:K)) e2
  have t3 := congrArg (fun i : ℤ => (i:K)) e3
  have t4 := congrArg (fun i : ℤ => (i:K)) e4
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,show (2:K)=0 by decide,
    show (4:K)=0 by decide,ZMod.intCast_eq_one_iff_odd.mpr hs,
    ZMod.intCast_eq_one_iff_odd.mpr hu,zero_mul,one_mul,add_zero,←sq,Int.cast_pow] at t1 t2 t3 t4
  simpa only [ZMod.intCast_eq_zero_iff_even,ZMod.intCast_eq_one_iff_odd]
    using low_even _ _ _ _ t1 t2 t3 t4

private theorem growth (h : Model f) {s a b c d u v : ℤ} {n : ℕ}
    (hs : Odd s) (hu : Odd u) (hn : 0<n)
    (hr : SquareRows f s a b c d (2^n*u) (4*(2^n)^2*v)) :
    ∃ A B C D : ℤ, a=2^n*A ∧ b=(2^n)^2*B ∧ c=(2^n)^3*C ∧ d=(2^n)^4*D ∧
      Odd A ∧ Odd B ∧ Even C ∧ Odd D := by
  have hl : Even ((2:ℤ)^n) := even_iff_two_dvd.mpr (dvd_pow_self _ hn.ne')
  have hv : Even (4*((2:ℤ)^n)^2*v) := ⟨2*(2^n)^2*v, by ring⟩
  have hb := classify h hs hv hr
  rw [ZMod.intCast_eq_zero_iff_even.mpr (hl.mul_right u)] at hb
  simp only [ZMod.intCast_eq_zero_iff_even,even_iff_two_dvd] at hb
  have hv' : (2:ℤ)^(2*n) ∣ 4*(2^n)^2*v := ⟨4*v,by ring⟩
  have g := weighted hn hs hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 (dvd_mul_right _ u) hv' (tail_low hr)
  rw [mul_comm 2 n,pow_mul,mul_comm 3 n,pow_mul,mul_comm 4 n,pow_mul] at g
  obtain ⟨⟨A,rfl⟩,⟨B,rfl⟩,⟨C,rfl⟩,⟨D,rfl⟩⟩ := g
  exact ⟨A,B,C,D,rfl,rfl,rfl,rfl,scaled_odd hs hu (by positivity) hl hr⟩

private theorem minors {p q r s t u x y z L : ℤ}
    (hL : L ≠ 0) (hxyz : ¬ (Even x ∧ Even y ∧ Even z))
    (hp : Even p) (hq : Odd q) (hr : Odd r) (hs : Odd s) (ht : Even t) (hu : Odd u)
    (eq1 : p*(L^2*x) + q*(L*y) + r*z = 0)
    (eq2 : s*(L^2*x) + t*(L*y) + u*z = 0) :
    x ≠ 0 ∧ ∃ i j k : ℤ, Odd i ∧ Odd j ∧ i*y = L*j*x ∧ i*z = L^2*k*x := by
  have hi : Odd (q*u-r*t) := by
    apply ZMod.intCast_eq_one_iff_odd.mp
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,ZMod.intCast_eq_one_iff_odd.mpr hq,
      ZMod.intCast_eq_one_iff_odd.mpr hu,ZMod.intCast_eq_zero_iff_even.mpr ht,mul_zero,
      mul_one,sub_zero]
  have hj : Odd (r*s-p*u) := by
    apply ZMod.intCast_eq_one_iff_odd.mp
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,ZMod.intCast_eq_one_iff_odd.mpr hr,
      ZMod.intCast_eq_one_iff_odd.mpr hs,ZMod.intCast_eq_zero_iff_even.mpr hp,zero_mul,
      mul_one,sub_zero]
  have h1 : (q*u-r*t)*y = L*(r*s-p*u)*x := by
    apply mul_left_cancel₀ hL
    linear_combination u*eq1 - r*eq2
  have h2 : (q*u-r*t)*z = L^2*(p*t-q*s)*x := by
    linear_combination q*eq2 - t*eq1
  refine ⟨?_,_,_,_,hi,hj,h1,h2⟩
  intro hx
  have hn : q*u-r*t ≠ 0 := by rw [Int.odd_iff] at hi; omega
  rw [hx,mul_zero] at h1 h2
  rw [(mul_eq_zero.mp h1).resolve_left hn,(mul_eq_zero.mp h2).resolve_left hn,hx] at hxyz
  exact hxyz ⟨Even.zero,Even.zero,Even.zero⟩

set_option maxHeartbeats 1000000 in
private theorem next {L A B C D x y z j w : ℤ} (hL : L ≠ 0) (hl : Even L)
    (ha : Odd A) (hb : Odd B) (hc : Even C) (hd : Odd D)
    (hj : Odd j) (hxyz : ¬ (Even x ∧ Even y ∧ Even z))
    (hQ : ProductRows f (L*A) (L^2*B) (L^3*C) (L^4*D) x y z L j w) :
    x ≠ 0 ∧ ∃ i j k : ℤ, Odd i ∧ Odd j ∧ i*y = L*j*x ∧ i*z = L^2*k*x := by
  apply minors (p:=j*C) (q:=j*(B+L^2*D*r f 5 3))
      (r:=j*(A+L^2*C*r f 5 3+L^3*D*r f 6 3)-2*w)
      (s:=D) (t:=C+L*D*r f 5 4) (u:=B+L*C*r f 5 4+L^2*D*r f 6 4)
      hL hxyz (hc.mul_left j) _ _ hd
  all_goals
    first
    | apply ZMod.intCast_eq_one_iff_odd.mp
      simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
        ZMod.intCast_eq_zero_iff_even.mpr hl,ZMod.intCast_eq_one_iff_odd.mpr hj,
        ZMod.intCast_eq_one_iff_odd.mpr ha,ZMod.intCast_eq_one_iff_odd.mpr hb,
        show (2:K)=0 by decide,zero_pow (by decide : (2:ℕ) ≠ 0),
        zero_pow (by decide : (3:ℕ) ≠ 0),zero_mul,add_zero,sub_zero,mul_one]
    | exact hc.add ((hl.mul_right D).mul_right _)
    | apply mul_left_cancel₀ hL; linear_combination hQ.1
    | apply mul_left_cancel₀ (pow_ne_zero 2 hL); linear_combination hQ.2

theorem step (h : Model f) {s a b c d x y z u v j w : ℤ} {n : ℕ}
    (hs : Odd s) (hu : Odd u) (hj : Odd j) (hxyz : ¬ (Even x ∧ Even y ∧ Even z))
    (h1 : ((rootPoly s a b c d ^2)%ₘf).coeff 1 = 4*2^n*u)
    (h2 : ((rootPoly s a b c d ^2)%ₘf).coeff 2 = 16*(2^n)^2*v)
    (h3 : ((rootPoly s a b c d ^2)%ₘf).coeff 3 = 0)
    (h4 : ((rootPoly s a b c d ^2)%ₘf).coeff 4 = 0)
    (h5 : j*((rootPoly s a b c d * quad x y z)%ₘf).coeff 3 = 4*2^n*w*z)
    (h6 : ((rootPoly s a b c d * quad x y z)%ₘf).coeff 4 = 0) :
    (0<n → x ≠ 0 ∧ ∃ i j k : ℤ, Odd i ∧ Odd j ∧ i*y = 2^n*j*x ∧ i*z = (2^n)^2*k*x) ∧
    (n=0 → Even x ∧ Odd y ∧ Odd z) := by
  rw [mul_assoc 4] at h1
  rw [show 16*(2^n)^2*v = 4*(4*(2^n)^2*v) by ring] at h2
  have hr := square_rows h h1 h2 h3 h4
  have hQ := product_rows h h5 h6
  constructor
  · intro hn
    obtain ⟨A,B,C,D,rfl,rfl,rfl,rfl,ha,hb,hc,hd⟩ := growth h hs hu hn hr
    have hl : Even ((2:ℤ)^n) := even_iff_two_dvd.mpr (dvd_pow_self _ hn.ne')
    exact next (by positivity) hl ha hb hc hd hj hxyz hQ
  · intro hn
    subst n
    simp only [pow_zero,one_mul,one_pow,mul_one] at hr hQ
    exact terminal h hs hu hj hxyz hr hQ

end F511Coeffs
