import Conjectures.Goldbach.FctQuartic.Part5Base
namespace FctQuarticProof
private theorem smaller {h w : ℤ} (hw : w ≠ 0) (hd : 3*h ∣ w) :
    h.natAbs < w.natAbs := by
  have := Int.natAbs_le_of_dvd_ne_zero hd hw
  rw [Int.natAbs_mul,show (3:ℤ).natAbs = 3 by decide] at this
  have := Int.natAbs_pos.mpr hw
  omega

private theorem cube_pair {w A B : ℤ} (hc : IsCoprime A B)
    (he : A*B = w^3) : ∃ c d : ℤ, A=c^3 ∧ B=d^3 ∧ w=c*d ∧ IsCoprime c d := by
  obtain ⟨c,hc'⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hc (by decide : Odd 3) he
  obtain ⟨d,hd'⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hc (by decide : Odd 3) he
  refine ⟨c,d,hc',hd',?_,?_⟩
  · apply (by decide : Odd 3).pow_injective
    dsimp only
    rw [mul_pow, ← hc', ← hd',he]
  · rw [hc',hd'] at hc
    exact (hc.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self _ (by decide : 3 ≠ 0))

private theorem cube_coprime {U w A B : ℤ} (hc : IsCoprime U w)
    (he : A*B = w^3) (hd : ∀ p : ℤ, Prime p → p ∣ A → p ∣ B → p ∣ w → p ∣ U) :
    IsCoprime A B := by
  by_contra h
  have hg : (Int.gcd A B : ℤ).natAbs ≠ 1 := by
    simpa [Int.isCoprime_iff_gcd_eq_one] using h
  obtain ⟨p,hp,hpg⟩ := Int.exists_prime_and_dvd hg
  have ha := hpg.trans (Int.gcd_dvd_left _ _)
  have hb := hpg.trans (Int.gcd_dvd_right _ _)
  have hw := hp.dvd_of_dvd_pow (n:=3) (he ▸ dvd_mul_of_dvd_left ha B)
  exact hp.not_isUnit (hc.isUnit_of_dvd' (hd p hp ha hb hw) hw)

private theorem cp12 {u : ℤ} (h2 : ¬ 2 ∣ u) (h3 : ¬ 3 ∣ u) : IsCoprime u 12 := by
  have h := (Int.prime_two.coprime_iff_not_dvd.mpr h2).symm
  exact (h.mul_right h).mul_right (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm

private theorem norm_cp {U Y B k : ℤ} (h : IsCoprime U B)
    (he : Y^2+k*B^2=U^3) : IsCoprime Y B := by
  have h' : IsCoprime (Y^2+B*(k*B)) B := by
    rw [show Y^2+B*(k*B)=U^3 by linear_combination he]
    exact h.pow_left
  have h'' := IsCoprime.of_add_mul_left_left h'
  rw [sq] at h''
  exact h''.of_mul_left_left

private theorem norm_gauss {U B Y : ℤ} (hc : IsCoprime U B)
    (ho : ¬ 2 ∣ U) (he : Y^2+B^2=U^3) :
    ∃ r s : ℤ, U=r^2+s^2 ∧ B=s*(3*r^2-s^2) := by
  let A : GaussianInt := ⟨Y,B⟩
  have hn : Zsqrtd.norm A = U^3 := by simp only [A,Zsqrtd.norm_def]; linear_combination he
  have hp : A*star A=(U:GaussianInt)^3 := by rw [← Zsqrtd.norm_eq_mul_conj,hn,Int.cast_pow]
  have hc' : IsCoprime U Y := by
    have h' := hc.pow_right (n:=2)
    have h'' : IsCoprime U (-(B^2)+U*U^2) := h'.neg_right.add_mul_left_right _
    rw [show -(B^2)+U*U^2=Y^2 by linear_combination -he, sq] at h''
    exact h''.of_mul_right_left
  have hsum : A+star A=((2*Y:ℤ):GaussianInt) := by ext <;> simp [A,two_mul]
  have hco : IsCoprime A (star A) := by
    have h : IsCoprime (A+star A) (A*star A) := by
      rw [hsum,hp,← Int.cast_pow]
      exact (((Int.prime_two.coprime_iff_not_dvd.mpr ho).mul_left hc'.symm).pow_right
        (n:=3)).map (Int.castRingHom GaussianInt)
    exact IsCoprime.of_add_mul_left_left (z:=1) (by simpa using h.of_mul_right_right)
  obtain ⟨z,e,hz⟩ := exists_associated_pow_of_mul_eq_pow' hco hp
  let v := z*(e:GaussianInt)^3
  have hv : v^3=A := by
    unfold v
    rw [mul_pow, ← pow_mul,show (3:ℕ)*3=4*2+1 by decide,pow_succ (e:GaussianInt),pow_mul,
      FctCube8.Bruin.unit_four,one_pow,one_mul,hz]
  refine ⟨v.re,v.im,?_,?_⟩
  · apply (by decide : Odd 3).pow_injective
    dsimp only
    rw [← hn,← hv,show v.re^2+v.im^2=Zsqrtd.norm v by rw [Zsqrtd.norm_def]; ring]
    exact map_pow Zsqrtd.normMonoidHom v 3
  · rw [← im3,hv]

private theorem no_two {U w Y k B : ℤ} (hc : IsCoprime U w) (hk : k=1 ∨ k=3)
    (hb : B=w*(3*U-k^2*w^2)) (he : Y^2+k*B^2=U^3) : ¬ 2 ∣ U := by
  intro h
  have hw := Int.odd_iff.mp (Int.isCoprime_two_left.mp (hc.of_isCoprime_of_dvd_left h))
  have hb' : B % 2 = 1 := by
    have hw' := odd_sq8 hw
    rw [hb,Int.mul_emod,hw]
    have : (3*U-k^2*w^2) % 2 = 1 := by rcases hk with rfl|rfl <;> omega
    rw [this]; decide
  have h8 : 8 ∣ U^3 := pow_dvd_pow_of_dvd h 3
  have := odd_sq8 hb'
  have := sq8 Y
  rcases hk with rfl|rfl <;> omega

private theorem dual_odd {U w r s c d k : ℤ}
    (hu : U=r^2+k*s^2) (ho : ¬ 2 ∣ U) (hw : w=c*d)
    (hs : s-w=c^3) (hd : r^2 - (c^3+3*w)^2 = d^3 ∨
      3*r^2 - (c^3+3*w)^2 = 3*d^3) (hk : k=1 ∨ k=3) : ¬ 2 ∣ d := by
  intro h
  have h2 : 2 ∣ w := hw ▸ dvd_mul_of_dvd_right h _
  have h3 : 2 ∣ d^3 := dvd_pow h (by decide)
  have := FctCube9.Quad.sq_mod2 s
  have := FctCube9.Quad.sq_mod2 (c^3+3*w)
  rcases hk with rfl|rfl <;> omega

-- Write Y + i*w*(3*U-w^2) as a cube. The imaginary part gives
-- (s-w)*(r^2-3*(j+w)^2) = w^3 with s-w = 3*j.
private theorem p9_first {U w Y : ℤ} (hc : IsCoprime U w)
    (he : Y^2+(w*(3*U-w^2))^2=U^3) :
    ∃ e d r : ℤ, w=3*e*d ∧ IsCoprime (3*e) d ∧ ¬ 2 ∣ d ∧
      r^2-3*(3*e*(3*e^2+d))^2=d^3 := by
  have ho := no_two (Y:=Y) (k:=1) (B:=w*(3*U-w^2)) hc (Or.inl rfl) (by ring) (by simpa using he)
  have hB : IsCoprime U (w*(3*U-w^2)) := by
    apply hc.mul_right
    convert (hc.pow_right (n:=2)).neg_right.add_mul_left_right 3 using 1; ring
  obtain ⟨r,s,hu,hs⟩ := norm_gauss hB ho he
  have h : 3*(s-w)*r^2=(s-w)*(s-w+3*w)^2+3*w^3 := by
    linear_combination -hs+3*w*hu
  have h3 : 3 ∣ (s-w)^3 := by
    exact ⟨(s-w)*r^2-2*w*(s-w)^2-3*w^2*(s-w)-w^3,by linear_combination -h⟩
  obtain ⟨j,hj⟩ := Int.prime_three.dvd_of_dvd_pow h3
  have he' : 3*j*(r^2-3*(j+w)^2)=w^3 := by
    rw [hj] at h
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    linear_combination h
  have hcp : IsCoprime (3*j) (r^2-3*(j+w)^2) := by
    apply cube_coprime hc he'
    intro p _ hp hq hw
    have ps : p ∣ s := by rw [show s = 3*j+w by omega]; exact dvd_add hp hw
    have pj : p ∣ 3*(j+w)^2 := by
      rw [sq,← mul_assoc,mul_add 3 j w]
      exact dvd_mul_of_dvd_left (dvd_add hp (dvd_mul_of_dvd_right hw _)) _
    have pr := dvd_add hq pj
    rw [sub_add_cancel] at pr
    rw [hu]
    exact dvd_add pr (dvd_pow ps (by decide))
  obtain ⟨c,d,hc',hd,hw,hcd⟩ := cube_pair hcp he'
  obtain ⟨e,rfl⟩ := Int.prime_three.dvd_of_dvd_pow (n:=3) (a:=c) (by omega)
  have hj' : j=9*e^3 := by ring_nf at hc' ⊢; omega
  refine ⟨e,d,r,hw,hcd,?_,?_⟩
  · apply dual_odd (k:=1) (r:=r) (s:=s) (by simpa using hu) ho hw (hj.trans hc')
      (Or.inr ?_) (Or.inl rfl)
    rw [← hc']
    linear_combination 3*hd
  · rw [hj',hw] at hd
    linear_combination hd

open FctCube9.Quad in
private theorem p9_real {d r B : ℤ} (hd : IsCoprime d B) (h2 : ¬ 2 ∣ d)
    (h3 : ¬ 3 ∣ d) (hb : 3 ∣ B) (he : r^2-3*B^2=d^3) :
    ∃ p q : ℤ, d=p^2-3*q^2 ∧ B=3*q*(p^2+q^2) := by
  let x : R := ⟨r,B⟩
  have hn : x.norm=d^3 := by simp only [x,Zsqrtd.norm_def]; linear_combination he
  have hco : IsCoprime x.re x.im :=
    norm_cp (Y:=r) (k:=-3) hd (by linear_combination he)
  have hcop : IsCoprime x.norm 12 := hn ▸ (cp12 h2 h3).pow_left
  obtain ⟨z,hz⟩ := cube_split_of_norm hn (coprime_conj hco hcop)
  have hx : x=z^3 := by
    have hm : 3 ∣ x.im := hb
    have hr : ¬ 3 ∣ x.re := by
      intro h
      exact Int.prime_three.not_isUnit (hco.isUnit_of_dvd' h hm)
    have hi : 3 ∣ (z^3).im := by rw [(coordinates_cube _).2]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rcases hz with h|h|h
    · exact h
    · rw [h,Zsqrtd.im_mul] at hm
      rw [h,Zsqrtd.re_mul] at hr
      dsimp [e] at hm hr
      omega
    · rw [h,Zsqrtd.im_mul] at hm
      rw [h,Zsqrtd.re_mul] at hr
      dsimp [f] at hm hr
      omega
  refine ⟨z.re,z.im,?_,?_⟩
  · apply (by decide : Odd 3).pow_injective
    dsimp only
    rw [← hn,hx,show z.re^2-3*z.im^2=z.norm by rw [Zsqrtd.norm_def]; ring]
    exact map_pow Zsqrtd.normMonoidHom z 3
  · exact (congrArg Zsqrtd.im hx).trans (coordinates_cube z).2

private theorem next_cp {d h u m : ℤ} (hc : IsCoprime h d)
    (he : u^3=d+h*m) : IsCoprime u h := by
  have h' := hc.symm.add_mul_left_left m
  rw [← he] at h'
  exact h'.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0))

-- The Gaussian branch and its descent through the real quadratic ring.
private theorem p9_curve_one (U w Y : ℤ) (hw : w ≠ 0) (hc : IsCoprime U w)
    (he : Y^2+(w*(3*U-w^2))^2=U^3) : False := by
  obtain ⟨e,d,r,hw',hcd,h2,hr⟩ := p9_first hc he
  have h3 := Int.prime_three.coprime_iff_not_dvd.mp hcd.of_mul_left_left
  have hB : IsCoprime d (3*e*(3*e^2+d)) := by
    apply hcd.symm.mul_right
    simpa using ((hcd.of_mul_left_left.symm.mul_right
      (hcd.of_mul_left_right.symm.pow_right (n:=2))).add_mul_left_right 1)
  obtain ⟨p,q,hd,hq⟩ := p9_real hB h2 h3 (by rw [mul_assoc]; exact dvd_mul_right _ _) hr
  let l := e-q
  let D := d+12*e^2-12*e*l+4*l^2
  have hl : l*D=e^3 := by
    unfold D l
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination hq-3*q*hd
  have hlc : IsCoprime l D := by
    apply cube_coprime hcd.of_mul_left_right.symm hl
    intro a _ ha hb he'
    have h1 : a ∣ 12*e^2-12*e*l+4*l^2 :=
      dvd_add (dvd_sub (dvd_mul_of_dvd_right (dvd_pow he' (by decide)) _)
        (dvd_mul_of_dvd_right ha _)) (dvd_mul_of_dvd_right (dvd_pow ha (by decide)) _)
    convert dvd_sub hb h1 using 1
    unfold D; ring
  obtain ⟨h,u,hh,hu,he',_⟩ := cube_pair hlc hl
  have hdw : 3*h ∣ w := ⟨u*d,by rw [hw',he']; ring⟩
  have hh0 : h ≠ 0 := by rintro rfl; simp [he'] at hw'; contradiction
  have hlw := smaller hw hdw
  have hc' : IsCoprime h d := hcd.of_mul_left_right.of_isCoprime_of_dvd_left ⟨u,he'⟩
  have heq : u^3 = d+12*(h*u)^2-12*(h*u)*h^3+4*(h^3)^2 := by
    rw [← hu]; unfold D; rw [hh,he']
  have hcu := next_cp (u:=u) (m:=12*h*u^2-12*u*h^3+4*h^5) hc'
    (by linear_combination heq)
  have hq' : q=h*u-h^3 := by unfold l at hh; omega
  have he'' : p^2+(h*(3*u-h^2))^2=u^3 := by
    rw [hq'] at hd
    linear_combination -heq-hd
  exact p9_curve_one u h p hh0 hcu he''
termination_by w.natAbs

private theorem p9_three {U w Y : ℤ} (hc : IsCoprime U w)
    (he : Y^2+3*(w*(3*U-9*w^2))^2=U^3) : ¬ 3 ∣ U := by
  rintro ⟨m,rfl⟩
  have hw := Int.prime_three.coprime_iff_not_dvd.mp hc.of_mul_left_left
  have h : Y^2+243*(w*(m-w^2))^2=27*m^3 := by linear_combination he
  obtain ⟨j,rfl⟩ := Int.prime_three.dvd_of_dvd_pow (n:=2) (a:=Y) (by omega)
  rw [mul_pow] at h
  obtain ⟨i,rfl⟩ := Int.prime_three.dvd_of_dvd_pow (n:=2) (a:=j) (by omega)
  rw [mul_pow 3 i] at h
  obtain ⟨n,hn⟩ := Int.prime_three.dvd_of_dvd_pow (n:=3) (a:=m) (by omega)
  rw [hn,mul_pow 3 n] at h
  obtain ⟨k,rfl⟩ := Int.prime_three.dvd_of_dvd_pow (n:=2) (a:=i) (by omega)
  rw [mul_pow 3 k] at h
  have hw' := Int.prime_three.dvd_of_dvd_pow (n:=2) (a:=w*(3*n-w^2)) (by omega)
  have hm := (Int.prime_three.dvd_or_dvd hw').resolve_left hw
  exact hw (Int.prime_three.dvd_of_dvd_pow (n:=2) (by omega))

-- Here the imaginary part of the Eisenstein cube gives
-- (s-w)*(r^2-(s+2*w)^2) = w^3.
private theorem p9_second {U w Y : ℤ} (hc : IsCoprime U w)
    (he : Y^2+3*(w*(3*U-9*w^2))^2=U^3) :
    ∃ c d r : ℤ, w=c*d ∧ IsCoprime c d ∧ ¬ 2 ∣ d ∧ r^2-(c^3+3*w)^2=d^3 := by
  let B := w*(3*U-9*w^2)
  have ho := no_two (Y:=Y) (k:=3) (B:=B) hc (Or.inr rfl) (by unfold B; ring) he
  have h3 := p9_three hc he
  have hB : IsCoprime U B := by
    apply hc.mul_right
    have h9 : IsCoprime U 9 := (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right (n:=2)
    convert (h9.mul_right (hc.pow_right (n:=2))).neg_right.add_mul_left_right 3 using 1; ring
  have hodd : (Y+B) % 2 = 1 := by
    have := FctCube9.Quad.sq_mod2 Y
    have := FctCube9.Quad.sq_mod2 B
    have : ¬ 2 ∣ U^3 := fun h => ho (Int.prime_two.dvd_of_dvd_pow h)
    change Y^2+3*B^2=U^3 at he
    omega
  obtain ⟨r,s,_,hs,hu⟩ := FctCube9.norm_cube_param Y B U hodd
    (norm_cp hB he) (cp12 ho h3) he
  have h : (s-w)*(r^2-(s-w+3*w)^2)=w^3 := by
    unfold B at hs
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination -hs+3*w*hu
  have hcp : IsCoprime (s-w) (r^2-(s-w+3*w)^2) := by
    apply cube_coprime hc h
    intro p _ hp hq hw
    have ps : p ∣ s := by simpa using dvd_add hp hw
    have pr := dvd_add hq (dvd_pow (dvd_add hp (dvd_mul_of_dvd_right hw 3)) (by decide : 2 ≠ 0))
    rw [sub_add_cancel] at pr
    rw [hu]
    exact dvd_add pr (dvd_mul_of_dvd_right (dvd_pow ps (by decide)) _)
  obtain ⟨c,d,hc',hd,hw,hcd⟩ := cube_pair hcp h
  rw [hc'] at hd
  exact ⟨c,d,r,hw,hcd,dual_odd hu ho hw hc' (Or.inl hd) (Or.inr rfl),hd⟩

private theorem p9_dual_split {c d r w : ℤ} (hw : w=c*d) (hc : IsCoprime c d)
    (ho : ¬ 2 ∣ d) (he : r^2-(c^3+3*w)^2=d^3) :
    ∃ p q : ℤ, d=p^2-q^2 ∧ 4*q^3+3*q*d=c^3+3*c*d := by
  let B := c^3+3*w
  have hB : IsCoprime B d := by
    unfold B
    rw [hw,← mul_assoc 3 c d]
    exact (hc.pow_left (m:=3)).add_mul_right_left _
  have hp : (r+B)*(r-B)=d^3 := by unfold B; linear_combination he
  have hcp : IsCoprime (r+B) (r-B) := by
    apply cube_coprime hB hp
    intro a _ ha hb hd
    have ha2 := (Int.prime_two.coprime_iff_not_dvd.mpr ho).of_isCoprime_of_dvd_right hd
    exact ha2.symm.dvd_of_dvd_mul_left (show a ∣ 2*B by
      convert dvd_sub ha hb using 1; ring)
  obtain ⟨m,n,hm,hn,hd,_⟩ := cube_pair hcp hp
  have hm' : m % 2 = 1 := by
    by_contra h
    exact ho (hd ▸ dvd_mul_of_dvd_left (show 2 ∣ m by omega) _)
  have hn' : n % 2 = 1 := by
    by_contra h
    exact ho (hd ▸ dvd_mul_of_dvd_right (show 2 ∣ n by omega) _)
  obtain ⟨q,hq⟩ := (show 2 ∣ m-n by omega)
  obtain ⟨p,hp'⟩ := (show 2 ∣ m+n by omega)
  have hm0 : m=p+q := by omega
  have hn0 : n=p-q := by omega
  simp only [hm0,hn0] at hd hm hn
  refine ⟨p,q,by linear_combination hd,?_⟩
  unfold B at hm hn
  rw [hw] at hm hn
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination hn-hm+6*q*hd

-- In the Eisenstein branch the second norm splits over the integers.
private theorem p9_curve_three (U w Y : ℤ) (hw : w ≠ 0) (hc : IsCoprime U w)
    (he : Y^2+3*(w*(3*U-9*w^2))^2=U^3) : False := by
  obtain ⟨c,d,r,hw',hcd,h2,hr⟩ := p9_second hc he
  obtain ⟨p,q,hd,hq⟩ := p9_dual_split hw' hcd h2 hr
  have h3 : 3 ∣ (c-q)^3 := by
    refine ⟨q*d-c*d+q^3-c^2*q+c*q^2,?_⟩
    linear_combination -hq
  obtain ⟨j,hj⟩ := Int.prime_three.dvd_of_dvd_pow h3
  have hq' : q=c-3*j := by omega
  let D := d+4*c^2-12*c*j+12*j^2
  have hl : (3*j)*D=c^3 := by
    unfold D
    rw [hq'] at hq
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination -hq
  have hlc : IsCoprime (3*j) D := by
    apply cube_coprime hcd.symm hl
    intro a _ ha hb he'
    have h1 : a ∣ 4*c^2-12*c*j+(3*j)*(4*j) :=
      dvd_add (dvd_sub (dvd_mul_of_dvd_right (dvd_pow he' (by decide)) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right he' _) _)) (dvd_mul_of_dvd_left ha _)
    convert dvd_sub hb h1 using 1
    unfold D; ring
  obtain ⟨h,u,hh,hu,hc',_⟩ := cube_pair hlc hl
  obtain ⟨v,rfl⟩ := Int.prime_three.dvd_of_dvd_pow (n:=3) (a:=h) (by omega)
  have hj' : j=9*v^3 := by ring_nf at hh ⊢; omega
  have hdw : 3*v ∣ w := ⟨u*d,by rw [hw',hc']; ring⟩
  have hv : v ≠ 0 := by rintro rfl; simp [hc'] at hw'; contradiction
  have hlw := smaller hw hdw
  have hc'' : IsCoprime v d := hcd.of_isCoprime_of_dvd_left ⟨3*u,by rw [hc']; ring⟩
  have heq : u^3 = d+4*(3*v*u)^2-12*(3*v*u)*(9*v^3)+12*(9*v^3)^2 := by
    rw [← hu]; unfold D; rw [hj',hc']
  have hcu := next_cp (u:=u) (m:=36*v*u^2-324*u*v^3+972*v^5) hc''
    (by linear_combination heq)
  have he'' : p^2+3*(v*(3*u-9*v^2))^2=u^3 := by
    rw [hq',hj',hc'] at hd
    linear_combination -heq-hd
  exact p9_curve_three u v p hv hcu he''
termination_by w.natAbs

-- The sextic quotient in Bennett, Ellenberg and Ng, Section 8.
-- In our coordinates use (U,w) = (a^2+b^2,2*a) or, for b=3*c,
-- (U,w) = (a^2+b^2,2*c). Both equations were descended above.
private theorem p9_sign {a b : ℤ} (ho : Odd (a^2+b^2)) :
    (3*a^2*(a^2-3*b^2)^2 - b^2*(3*a^2-b^2)^2) % 4 = 3 := by
  have hv : (a^2-3*b^2) % 2 = 1 := by rw [Int.odd_iff] at ho; omega
  have hu : (3*a^2-b^2) % 2 = 1 := by rw [Int.odd_iff] at ho; omega
  have hv' := FctCube9.Quad.odd_sq_mod4 _ hv
  have hu' := FctCube9.Quad.odd_sq_mod4 _ hu
  rw [Int.sub_emod,Int.mul_emod (3*a^2),Int.mul_emod (b^2),hv',hu',mul_one,mul_one]
  rcases parity_pair ho with ⟨ha,hb⟩|⟨ha,hb⟩
  · have := even_sq4 ha
    have := odd_sq8 hb
    omega
  · have := odd_sq8 ha
    have := even_sq4 hb
    omega

private theorem ninth_form {a b t : ℤ} (hc : IsCoprime a b) (ho : Odd (a^2+b^2))
    (hz : 1 < a^2+b^2) (ht : 1 < t)
    (hg : ∀ d : ℤ, d ∣ b → d ∣ 3*a^2-b^2 → d ∣ 3)
    (hg' : ∀ d : ℤ, d ∣ b*(3*a^2-b^2) →
      d ∣ 3*a^2*(a^2-3*b^2)^2 - b^2*(3*a^2-b^2)^2 → d ∣ 3)
    (he : b * (3*a^2-b^2) * (3*a^2*(a^2-3*b^2)^2 - b^2*(3*a^2-b^2)^2) = t^2) :
    False := by
  have ha := coord_nonzero hc hz
  have hb : b ≠ 0 := by
    intro h
    apply pow_ne_zero 2 (show t ≠ 0 by omega)
    rw [← he,h]
    ring
  -- The outer square class already suffices. Its two signs are
  -- distinguished modulo four before descending either curve.
  have _inner_gcd_bound := hg
  have hd : 3 ∣ b*(3*a^2-b^2) → 3 ∣ b := by
    intro h
    rcases Int.prime_three.dvd_or_dvd h with h|h
    · exact h
    · exact Int.prime_three.dvd_of_dvd_pow (n:=2) (by omega)
  have hm : 3 ∣ b*(3*a^2-b^2) →
      3 ∣ 3*a^2*(a^2-3*b^2)^2 - b^2*(3*a^2-b^2)^2 := by
    intro h
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_left (dvd_pow (hd h) (by decide)) _)
  have hsign := p9_sign ho
  have h2 := Int.isCoprime_two_left.mpr ho
  rcases signed_split Int.prime_three hg' hm he with ⟨_,z,he'⟩|⟨h,z,he'⟩
  · have := sq8 z
    have hf := he'.resolve_left (by omega)
    have hca : IsCoprime (a^2+b^2) a := by
      convert (hc.symm.pow_left (m:=2)).add_mul_left_left a using 1; ring
    apply p9_curve_one (a^2+b^2) (2*a) z (by positivity) (h2.symm.mul_right hca)
    linear_combination hf
  · have := sq8 z
    have hf := he'.resolve_right (by omega)
    obtain ⟨c,rfl⟩ := hd h
    have hc' := hc.of_mul_right_right
    have hcb : IsCoprime (a^2+(3*c)^2) c := by
      convert (hc'.pow_left (m:=2)).add_mul_left_left (9*c) using 1; ring
    have hcn := right_ne_zero_of_mul hb
    apply p9_curve_three (a^2+(3*c)^2) (2*c) z (by positivity) (h2.symm.mul_right hcb)
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination -hf

theorem small_sum {x y z n : ℕ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hn : n = 5 ∨ n = 9) (hc : Nat.Coprime x y) (he : x^2+y^4=z^n) : False := by
  have hn' : 2 ≤ n := by omega
  have ho : Odd n := by rcases hn with rfl|rfl <;> decide
  obtain ⟨w, hr, hi, hw⟩ := gaussian_power hx hy hz hn' ho hc he
  have hpow : IsCoprime (w^n).re (w^n).im := by
    rw [hr, hi]
    exact (hc.cast (R := ℤ)).pow_right
  have hco := gaussian_coprime w n (by omega) hpow
  have hz' : w.re^2+w.im^2 = (z : ℤ) := by
    rw [← hw, Zsqrtd.norm_def]
    ring
  have hod : Odd (w.re^2+w.im^2) := by
    rw [hz']
    exact_mod_cast sum_odd hn' hc he
  have hlt : 1 < w.re^2+w.im^2 := by omega
  rcases hn with rfl|rfl
  · refine fifth_form hco hod hlt (show 1 < (y:ℤ) by omega) ?_ ((fifth_im w).symm.trans hi)
    intro d hd hf
    have hp : IsCoprime d (w.re^4) := (hco.symm.of_isCoprime_of_dvd_left hd).pow_right
    apply hp.dvd_of_dvd_mul_right
    convert dvd_add hf (dvd_mul_of_dvd_left hd (10*w.re^2*w.im-w.im^3)) using 1
    ring
  · refine ninth_form hco hod hlt (show 1 < (y:ℤ) by omega) (cubic_gcd hco) ?_
      ((ninth_im w).symm.trans hi)
    rw [show (9:ℕ) = 3*3 by decide, pow_mul] at hpow
    have hc3 := gaussian_coprime (w^3) 3 (by decide) hpow
    rw [im3, re3] at hc3
    intro d hd hf
    apply cubic_gcd hc3 d hd
    rw [mul_pow, mul_pow]
    convert hf using 1
    ring

end FctQuarticProof
