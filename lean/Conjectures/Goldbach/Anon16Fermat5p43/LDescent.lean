import Conjectures.Goldbach.Anon16Fermat5p43.LJet
/- Adapted from Anon16Fermat5p17.BTwist and BConclusion. -/

section
noncomputable section
namespace F543Real

structure Inputs : Prop where
  pid : IsPrincipalIdealRing R
  primary : ∀ {x : R}, IsUnit x → (∃ n : ℤ, (43:R) ∣ x - n) → ∃ y : R, x = y^43
  rational_pow : ∀ x : R, ∃ n : ℤ, lam^21 ∣ x^43-n

theorem Q_extract (inp : Inputs) {b d z : R} (hb : IsCoprime b d) (hz : Associated (z^43) (Q b d))
    {c : R} (hc : Q (-c) 1=0 ∧ IsUnit (D c)) : ∃ x : R, Associated (x^43) (b+c*d) := by
  let _ := inp.pid
  obtain ⟨k,hk,hcp⟩ := Q_factor hc hb
  rw [hk] at hz
  exact exists_associated_pow_of_associated_pow_mul hcp hz

end F543Real
end
end

section
noncomputable section
namespace F543Real

theorem ratio_power (inp : Inputs) {x y u : R} (hu : IsUnit u) (hx : ¬lam ∣ x^43)
    (he : (43:R) ∣ x^43*u-y^43) : ∃ v : R, u=v^43 := by
  obtain ⟨m,hm⟩ := inp.rational_pow x
  obtain ⟨n,hn⟩ := inp.rational_pow y
  have hcm : IsCoprime (43:ℤ) m := by
    apply p43.coprime_iff_not_dvd.mpr
    intro h
    exact hx ((dvd_sub_left ((lam_dvd_iff m).mpr h)).mp
      ((dvd_pow_self lam (by decide : 21 ≠ 0)).trans hm))
  obtain ⟨a,b,hb⟩ := hcm
  have hbi : (a:R)*43+(b:R)*m=1 := by exact_mod_cast hb
  obtain ⟨r,hr⟩ := lam_ramified.symm.dvd.trans hm
  obtain ⟨s,hs⟩ := lam_ramified.symm.dvd.trans hn
  obtain ⟨t,ht⟩ := he
  apply inp.primary hu
  refine ⟨b*n, a*u+b*(t-r*u+s), ?_⟩
  rw [Int.cast_mul]
  linear_combination -u*hbi + b*(ht-u*hr+hs)

theorem split_pair (inp : Inputs) {b d z : R} (hb : IsCoprime b d) (hd : (43:R) ∣ d)
    (hz : Associated (z^43) (Q b d)) :
    ∃ A B : R, IsCoprime A B ∧ Associated d (A^43-B^43) := by
  obtain ⟨x,ε,hx⟩ := Q_extract inp hb hz Q_root1
  obtain ⟨y,η,hy⟩ := Q_extract inp hb hz Q_root2
  rw [one_mul] at hx
  have hbd : IsCoprime (b+d) d := by simpa using hb.add_mul_right_left 1
  have hld : lam ∣ d :=
    (dvd_pow_self lam (by decide : 21 ≠ 0)).trans (lam_ramified.dvd.trans hd)
  have hnx : ¬ lam ∣ x^43 := by
    intro hh
    apply lam_prime.not_isUnit
    exact hbd.isUnit_of_dvd' (by rw [←hx]; exact dvd_mul_of_dvd_left hh _) hld
  let u := (ε:R)*(↑η⁻¹:R)
  have hu : IsUnit u := ε.isUnit.mul (η⁻¹).isUnit
  have hxx : x^43*u=(b+d)*(↑η⁻¹:R) := by rw [←hx,mul_assoc]
  have hyy : y^43=(b+c2*d)*(↑η⁻¹:R) := by rw [←hy,mul_assoc,η.mul_inv,mul_one]
  have he : x^43*u-y^43=d*((1-c2)*(↑η⁻¹:R)) := by rw [hxx,hyy]; ring
  obtain ⟨v,hv⟩ := ratio_power inp (y:=y) hu hnx (by rw [he];exact dvd_mul_of_dvd_left hd _)
  refine ⟨x*v,y,?_,?_⟩
  · have hcp : IsCoprime (b+d) ((1-c2)*d) :=
      (isCoprime_mul_unit_left_right c2diff _ _).mpr hbd
    have hc : IsCoprime (b+d) (b+c2*d) := by
      rw [show b+c2*d=(b+d)-(1-c2)*d by ring]
      simpa [sub_eq_add_neg] using hcp.neg_right.mul_add_left_right 1
    have h' := (isCoprime_mul_unit_right (η⁻¹).isUnit _ _).mpr hc
    rw [←hxx,←hyy,hv,←mul_pow] at h'
    exact (h'.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide : 43 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self _ (by decide : 43 ≠ 0))
  · rw [mul_pow,←hv,he]
    exact ⟨(c2diff.mul (η⁻¹).isUnit).unit,rfl⟩

end F543Real
end
end

section
noncomputable section
namespace F543Real

/-- The unresolved prime factors can lie above 5 or 43. -/
def Supported (m : R) : Prop := ∃ n : ℕ, m ∣ (5*lam)^n

theorem Supported.mul {m t : R} (hm : Supported m) (ht : Supported t) :
    Supported (m*t) := by
  obtain ⟨i,hi⟩ := hm
  obtain ⟨j,hj⟩ := ht
  exact ⟨i+j,by rw [pow_add];exact mul_dvd_mul hi hj⟩

theorem Supported.pow {m : R} (hm : Supported m) (n : ℕ) : Supported (m^n) := by
  obtain ⟨i,hi⟩ := hm
  exact ⟨i*n,by rw [pow_mul]; exact pow_dvd_pow_of_dvd hi _⟩

theorem support_lam : Supported lam := ⟨1,by rw [pow_one]; exact dvd_mul_left _ _⟩
theorem support43 : Supported 43 :=
  ⟨21,lam_ramified.symm.dvd.trans (pow_dvd_pow_of_dvd (dvd_mul_left lam 5) _)⟩

theorem Supported.coprime {m z : R} (hm : Supported m)
    (h5 : IsCoprime 5 z) (hl : IsCoprime lam z) : IsCoprime m z := by
  obtain ⟨n,hn⟩ := hm
  exact (h5.mul_left hl).pow_left.of_isCoprime_of_dvd_left hn

def Almost (x : R) : Prop := ∃ m z : R, Supported m ∧ Associated (z^43) (x*m)

theorem almost_split (inp : Inputs) {q a b d : R} (h5 : (5:R) ∣ q) (hl : lam ∣ q)
    (hb : IsCoprime q b) (hd : q ∣ d) (he : lam*d=a*q^2)
    (h : Almost (q*H b (a*q^2))) :
    Almost q ∧ ∃ z : R, Associated (z^43) (Q b d) := by
  let _ := inp.pid
  obtain ⟨m,z,hm,hz⟩ := h
  have hs := support43.mul hm
  have hq := Q_coprime hb hd
  have hc : IsCoprime (q*(43*m)) (Q b d) :=
    hq.mul_left (hs.coprime (hq.of_isCoprime_of_dvd_left h5)
      (hq.of_isCoprime_of_dvd_left hl))
  rw [←he,Q_id,show q*(43*Q b d)*m=q*(43*m)*Q b d by ring] at hz
  obtain ⟨w,hw⟩ := exists_associated_pow_of_associated_pow_mul hc hz
  rw [mul_comm (q*(43*m))] at hz
  exact ⟨⟨43*m,w,hs,hw⟩,exists_associated_pow_of_associated_pow_mul hc.symm hz⟩

theorem almost_next {q a d z : R} (ha : a=1 ∨ a=5)
    (he : lam*d=a*q^2) (hq : Almost q) (hz : Associated d z) : Almost z := by
  obtain ⟨m,w,hm,hw⟩ := hq
  have hs : Supported a := by
    rcases ha with rfl|rfl
    · exact ⟨0,one_dvd _⟩
    · exact ⟨1,by rw [pow_one]; exact dvd_mul_right _ _⟩
  refine ⟨lam*(a^42*m^2),a*w^2,support_lam.mul ((hs.pow _).mul (hm.pow _)),?_⟩
  apply Associated.trans _ (hz.mul_right _)
  rw [show d*(lam*(a^42*m^2))=a^43*(q*m)^2 by
    linear_combination (a^42*m^2)*he]
  rw [mul_pow,←pow_mul w,mul_comm (2:ℕ) 43,pow_mul]
  exact hw.pow_pow.mul_left _

theorem diff_coprime {x y : R} (hc : IsCoprime x y) : IsCoprime (x-y) (x*y) := by
  have h1 : IsCoprime (x-y) x := by simpa [sub_eq_add_neg] using hc.symm.neg_left.mul_add_right_left 1
  have h2 : IsCoprime (x-y) y := by simpa [sub_eq_add_neg] using hc.add_mul_right_left (-1)
  exact h1.mul_right h2

set_option maxHeartbeats 2000000 in
theorem diff_lam {x y : R} (hc : IsCoprime x y) (hl : lam^43 ∣ x^43-y^43) :
    lam^22 ∣ x-y := by
  rw [←H_diff] at hl
  have h1 : lam ∣ x-y := by
    rcases lam_prime.dvd_or_dvd ((dvd_pow_self lam (by decide : 43 ≠ 0)).trans hl) with h|h
    · exact h
    have h43 : lam ∣ (43:R) := (dvd_pow_self lam (by decide : 21 ≠ 0)).trans lam_ramified.dvd
    let b := x*y
    let t := (x-y)^2
    let c := b^21+77*b^20*t+1771*b^19*t^2+19228*b^18*t^3+120175*b^17*t^4+482885*b^16*t^5+1337220*b^15*t^6+2674440*b^14*t^7+3991995*b^13*t^8+4552275*b^12*t^9+4032015*b^11*t^10+2804880*b^10*t^11+1542684*b^9*t^12+672452*b^8*t^13+231880*b^7*t^14+62832*b^6*t^15+13209*b^5*t^16+2109*b^4*t^17+247*b^3*t^18+20*b^2*t^19+b*t^20
    have he : H b t = t^21+43*c := by unfold H c; ring
    change lam ∣ H b t at h
    rw [he] at h
    have h2 : lam ∣ t^21 := (dvd_add_left (dvd_mul_of_dvd_left h43 c)).mp h
    exact lam_prime.dvd_of_dvd_pow (lam_prime.dvd_of_dvd_pow h2)
  obtain ⟨e,he⟩ := h1
  have ht : lam*(lam*e^2)=(x-y)^2 := by rw [he];ring
  have hp := Q_coprime ((diff_coprime hc).of_isCoprime_of_dvd_left ⟨e,he⟩)
    (dvd_mul_right lam (e^2))
  rw [←ht,Q_id] at hl
  have h2 : (43:R)*lam^22 ∣ 43*((x-y)*Q (x*y) (lam*e^2)) := by
    rw [show 43*((x-y)*Q (x*y) (lam*e^2))=(x-y)*(43*Q (x*y) (lam*e^2)) by ring]
    exact (mul_dvd_mul lam_ramified.symm.dvd (dvd_refl (lam^22))).trans
      (by rw [← pow_add]; exact hl)
  exact hp.pow_left.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left (by norm_num : (43:R) ≠ 0)).mp h2)

structure Datum (q b a : R) : Prop where
  nz : q ≠ 0
  c : a=1 ∨ a=5
  cp : IsCoprime q b
  five : (5:R) ∣ q
  ram : lam^22 ∣ q
  prod : Almost (q*H b (a*q^2))

theorem Datum.step (inp : Inputs) {q b a : R} (h : Datum q b a) :
    ∃ d x y : R, lam*d=a*q^2 ∧ Associated d (x^43-y^43) ∧ Datum (x-y) (x*y) 1 := by
  obtain ⟨t,ht⟩ := h.ram
  let d := a*lam^43*t^2
  have he : lam*d=a*q^2 := by unfold d; rw [ht];ring
  have hd : q ∣ d := ⟨a*lam^21*t,by unfold d; rw [ht];ring⟩
  have hd43 : lam^43 ∣ d := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd' : (43:R) ∣ d := lam_ramified.symm.dvd.trans ((pow_dvd_pow _ (by decide : 21 ≤ 43)).trans hd43)
  have hld : lam ∣ q := (dvd_pow_self lam (by decide : 22 ≠ 0)).trans h.ram
  obtain ⟨hq,z,hz⟩ := almost_split inp h.five hld h.cp hd he h.prod
  have ha : a ∣ q := h.c.elim (fun e => e.symm ▸ one_dvd q) (fun e => e.symm ▸ h.five)
  have htb : IsCoprime b t := h.cp.symm.of_isCoprime_of_dvd_right
    (show t ∣ q by rw [ht]; exact dvd_mul_left _ _)
  have hdb : IsCoprime b d :=
    ((h.cp.symm.of_isCoprime_of_dvd_right ha).mul_right
      (h.cp.symm.of_isCoprime_of_dvd_right hld).pow_right).mul_right htb.pow_right
  obtain ⟨x,y,hc,hxy⟩ := split_pair inp hdb hd' hz
  have hd0 : d ≠ 0 := by
    intro h0
    have han := ne_zero_of_dvd_ne_zero h.nz ha
    exact (mul_ne_zero han (pow_ne_zero 2 h.nz)) (he.symm.trans (by rw [h0,mul_zero]))
  have hn : x-y ≠ 0 := by
    intro h1
    rw [sub_eq_zero.mp h1,sub_self] at hxy
    exact hd0 ((associated_zero_iff_eq_zero d).mp hxy)
  have h5 : (5:R) ∣ x-y := by
    apply (five_coprime hc).dvd_of_dvd_mul_right
    rw [H_diff]
    exact (h.five.trans hd).trans hxy.dvd
  refine ⟨d,x,y,he,hxy,hn,Or.inl rfl,diff_coprime hc,h5,diff_lam hc (hd43.trans hxy.dvd),?_⟩
  rw [one_mul,H_diff]
  exact almost_next h.c he hq hxy

end F543Real
end
end

