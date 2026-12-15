import Conjectures.Goldbach.Anon16Fermat5p53.Lucas

/- Adapted from quietsmile, Anon16Fermat5p43 (77218fb19). -/
noncomputable section
namespace F553Real

def Kap : R := lam^25-25*lam^24+392*lam^23-4324*lam^22+35673*lam^21-228459*lam^20+1163580*lam^19-4790071*lam^18+16112057*lam^17-44589181*lam^16+101918128*lam^15-192650120*lam^14+300830572*lam^13-386782164*lam^12+407139120*lam^11-347993910*lam^10+238819350*lam^9-129644790*lam^8+54587280*lam^7-17368680*lam^6+4032015*lam^5-650325*lam^4+67860*lam^3-4095*lam^2+117*lam-1

def Q (b d : R) : R := b^26+117*lam*b^25*d+4095*lam^2*b^24*d^2+67860*lam^3*b^23*d^3+650325*lam^4*b^22*d^4+4032015*lam^5*b^21*d^5+17368680*lam^6*b^20*d^6+54587280*lam^7*b^19*d^7+129644790*lam^8*b^18*d^8+238819350*lam^9*b^17*d^9+347993910*lam^10*b^16*d^10+407139120*lam^11*b^15*d^11+386782164*lam^12*b^14*d^12+300830572*lam^13*b^13*d^13+192650120*lam^14*b^12*d^14+101918128*lam^15*b^11*d^15+44589181*lam^16*b^10*d^16+16112057*lam^17*b^9*d^17+4790071*lam^18*b^8*d^18+1163580*lam^19*b^7*d^19+228459*lam^20*b^6*d^20+35673*lam^21*b^5*d^21+4324*lam^22*b^4*d^22+392*lam^23*b^3*d^23+25*lam^24*b^2*d^24+lam^25*b*d^25+Kap*d^26

def D (c : R) : R := 26*(-c)^25+2925*lam*(-c)^24+98280*lam^2*(-c)^23+1560780*lam^3*(-c)^22+14307150*lam^4*(-c)^21+84672315*lam^5*(-c)^20+347373600*lam^6*(-c)^19+1037158320*lam^7*(-c)^18+2333606220*lam^8*(-c)^17+4059928950*lam^9*(-c)^16+5567902560*lam^10*(-c)^15+6107086800*lam^11*(-c)^14+5414950296*lam^12*(-c)^13+3910797436*lam^13*(-c)^12+2311801440*lam^14*(-c)^11+1121099408*lam^15*(-c)^10+445891810*lam^16*(-c)^9+145008513*lam^17*(-c)^8+38320568*lam^18*(-c)^7+8145060*lam^19*(-c)^6+1370754*lam^20*(-c)^5+178365*lam^21*(-c)^4+17296*lam^22*(-c)^3+1176*lam^23*(-c)^2+50*lam^24*(-c)+lam^25

set_option maxHeartbeats 4000000 in
theorem Q_id (b d : R) : H b (lam*d)=53*Q b d := by
  unfold H Q Kap
  linear_combination d^26*lam_eq

set_option maxHeartbeats 4000000 in
theorem Q_coprime {b d z : R} (hc : IsCoprime z b) (hd : z ∣ d) :
    IsCoprime z (Q b d) := by
  obtain ⟨e,rfl⟩ := hd
  rw [show Q b (z*e)=b^26+z*(e*(117*lam*b^25+4095*lam^2*b^24*(z*e)+67860*lam^3*b^23*(z*e)^2+650325*lam^4*b^22*(z*e)^3+4032015*lam^5*b^21*(z*e)^4+17368680*lam^6*b^20*(z*e)^5+54587280*lam^7*b^19*(z*e)^6+129644790*lam^8*b^18*(z*e)^7+238819350*lam^9*b^17*(z*e)^8+347993910*lam^10*b^16*(z*e)^9+407139120*lam^11*b^15*(z*e)^10+386782164*lam^12*b^14*(z*e)^11+300830572*lam^13*b^13*(z*e)^12+192650120*lam^14*b^12*(z*e)^13+101918128*lam^15*b^11*(z*e)^14+44589181*lam^16*b^10*(z*e)^15+16112057*lam^17*b^9*(z*e)^16+4790071*lam^18*b^8*(z*e)^17+1163580*lam^19*b^7*(z*e)^18+228459*lam^20*b^6*(z*e)^19+35673*lam^21*b^5*(z*e)^20+4324*lam^22*b^4*(z*e)^21+392*lam^23*b^3*(z*e)^22+25*lam^24*b^2*(z*e)^23+lam^25*b*(z*e)^24+Kap*(z*e)^25)) by unfold Q; ring]
  exact hc.pow_right.add_mul_left_right _

def c2 : R := lam^25-49*lam^24+1129*lam^23-16260*lam^22+164132*lam^21-1234141*lam^20+7171763*lam^19-32982688*lam^18+121943011*lam^17-366166977*lam^16+898558685*lam^15-1807426044*lam^14+2980752184*lam^13-4021011580*lam^12+4415408372*lam^11-3916739872*lam^10+2776717742*lam^9-1550554582*lam^8+668955542*lam^7-217303672*lam^6+51325352*lam^5-8395387*lam^4+885677*lam^3-53872*lam^2+1547*lam-13

set_option maxHeartbeats 2000000 in
theorem c2inv : c2*(4-lam)=1 := by unfold c2; linear_combination (-1)*lam_eq

set_option maxHeartbeats 6000000 in
theorem c2diff : IsUnit (1-c2) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨-lam^25+50*lam^24-1175*lam^23+17251*lam^22-177419*lam^21+1358412*lam^20-8033091*lam^19+37570467*lam^18-141162362*lam^17+430451935*lam^16-1071870788*lam^15+2186048420*lam^14-3652311100*lam^13+4987087016*lam^12-5538193644*lam^11+4963792428*lam^10-3552299946*lam^9+2000525712*lam^8-869596734*lam^7+284335638*lam^6-67533126*lam^5+11097417*lam^4-1174974*lam^3+71658*lam^2-2061*lam+19,?_⟩
  unfold c2
  linear_combination (lam^24-46*lam^23+991*lam^22-13287*lam^21+124271*lam^20-861328*lam^19+4587779*lam^18-19219351*lam^17+64284958*lam^16-173312103*lam^15+378622376*lam^14-671558916*lam^13+966075436*lam^12-1122785272*lam^11+1047052556*lam^10-775582204*lam^9+449971130*lam^8-200641192*lam^7+67031966*lam^6-16207774*lam^5+2702030*lam^4-289297*lam^3+17786*lam^2-514*lam+5)*lam_eq

set_option maxHeartbeats 6000000 in
theorem Q_root1 : Q (-1) 1=0 ∧ IsUnit (D 1) := by
  constructor
  · unfold Q Kap; ring
  · apply isUnit_iff_exists_inv.mpr
    refine ⟨lam^25-51*lam^24+1224*lam^23-18377*lam^22+193545*lam^21-1519749*lam^20+9231068*lam^19-44417022*lam^18+171986841*lam^17-541440055*lam^16+1394538288*lam^15-2947546836*lam^14+5114119724*lam^13-7267433292*lam^12+8417876400*lam^11-7887861960*lam^10+5915896470*lam^9-3500409330*lam^8+1602881040*lam^7-553626675*lam^6+139299615*lam^5-24322155*lam^4+2744820*lam^3-179010*lam^2+5525*lam-51,?_⟩
    unfold D
    linear_combination (lam^24-48*lam^23+1081*lam^22-15180*lam^21+148995*lam^20-1086008*lam^19+6096454*lam^18-26978328*lam^17+95548245*lam^16-273438880*lam^15+635745396*lam^14-1203322288*lam^13+1852482996*lam^12-2310789600*lam^11+2319959400*lam^10-1855967520*lam^9+1166803110*lam^8-565722720*lam^7+206253075*lam^6-54627300*lam^5+10015005*lam^4-1184040*lam^3+80730*lam^2-2600*lam+25)*lam_eq

private theorem c2prod (i j : ℕ) :
    c2^i*(4-lam)^(i+j)=(4-lam)^j := by
  rw [pow_add,←mul_assoc,←mul_pow,c2inv,one_pow,one_mul]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
theorem Q_root2 : Q (-c2) 1=0 ∧ IsUnit (D c2) := by
  have h : 4-lam ≠ 0 := fun hh => one_ne_zero (by rw [← c2inv,hh,mul_zero])
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero 26 h)
    have hs : Q (-c2) 1*(4-lam)^26 = 1-117*lam*(4-lam)+4095*lam^2*(4-lam)^2-67860*lam^3*(4-lam)^3+650325*lam^4*(4-lam)^4-4032015*lam^5*(4-lam)^5+17368680*lam^6*(4-lam)^6-54587280*lam^7*(4-lam)^7+129644790*lam^8*(4-lam)^8-238819350*lam^9*(4-lam)^9+347993910*lam^10*(4-lam)^10-407139120*lam^11*(4-lam)^11+386782164*lam^12*(4-lam)^12-300830572*lam^13*(4-lam)^13+192650120*lam^14*(4-lam)^14-101918128*lam^15*(4-lam)^15+44589181*lam^16*(4-lam)^16-16112057*lam^17*(4-lam)^17+4790071*lam^18*(4-lam)^18-1163580*lam^19*(4-lam)^19+228459*lam^20*(4-lam)^20-35673*lam^21*(4-lam)^21+4324*lam^22*(4-lam)^22-392*lam^23*(4-lam)^23+25*lam^24*(4-lam)^24-lam^25*(4-lam)^25+Kap*(4-lam)^26 := by
      unfold Q
      linear_combination (c2prod 26 0)-117*lam*(c2prod 25 1)+4095*lam^2*(c2prod 24 2)-67860*lam^3*(c2prod 23 3)+650325*lam^4*(c2prod 22 4)-4032015*lam^5*(c2prod 21 5)+17368680*lam^6*(c2prod 20 6)-54587280*lam^7*(c2prod 19 7)+129644790*lam^8*(c2prod 18 8)-238819350*lam^9*(c2prod 17 9)+347993910*lam^10*(c2prod 16 10)-407139120*lam^11*(c2prod 15 11)+386782164*lam^12*(c2prod 14 12)-300830572*lam^13*(c2prod 13 13)+192650120*lam^14*(c2prod 12 14)-101918128*lam^15*(c2prod 11 15)+44589181*lam^16*(c2prod 10 16)-16112057*lam^17*(c2prod 9 17)+4790071*lam^18*(c2prod 8 18)-1163580*lam^19*(c2prod 7 19)+228459*lam^20*(c2prod 6 20)-35673*lam^21*(c2prod 5 21)+4324*lam^22*(c2prod 4 22)-392*lam^23*(c2prod 3 23)+25*lam^24*(c2prod 2 24)-lam^25*(c2prod 1 25)
    rw [hs,zero_mul]
    unfold Kap
    linear_combination (lam^25-75*lam^24+2792*lam^23-68540*lam^22+1241977*lam^21-17616137*lam^20+202490860*lam^19-1928453241*lam^18+15443737985*lam^17-105062007479*lam^16+611371779824*lam^15-3057051549240*lam^14+13169138273452*lam^13-48914328940700*lam^12+156526259749360*lam^11-430447562304650*lam^10+1012818032477350*lam^9-2025636194599490*lam^8+3411597856018000*lam^7-4776237015793880*lam^6+5458556593510735*lam^5-4962324176569175*lam^4+3452051601159460*lam^3-1726025800583825*lam^2+552328256186941*lam-84973577874915)*lam_eq
  · apply isUnit_iff_exists_inv.mpr
    refine ⟨(4-lam)^25*(-lam+2),?_⟩
    have hs : D c2*(4-lam)^25 = -26+2925*lam*(4-lam)-98280*lam^2*(4-lam)^2+1560780*lam^3*(4-lam)^3-14307150*lam^4*(4-lam)^4+84672315*lam^5*(4-lam)^5-347373600*lam^6*(4-lam)^6+1037158320*lam^7*(4-lam)^7-2333606220*lam^8*(4-lam)^8+4059928950*lam^9*(4-lam)^9-5567902560*lam^10*(4-lam)^10+6107086800*lam^11*(4-lam)^11-5414950296*lam^12*(4-lam)^12+3910797436*lam^13*(4-lam)^13-2311801440*lam^14*(4-lam)^14+1121099408*lam^15*(4-lam)^15-445891810*lam^16*(4-lam)^16+145008513*lam^17*(4-lam)^17-38320568*lam^18*(4-lam)^18+8145060*lam^19*(4-lam)^19-1370754*lam^20*(4-lam)^20+178365*lam^21*(4-lam)^21-17296*lam^22*(4-lam)^22+1176*lam^23*(4-lam)^23-50*lam^24*(4-lam)^24+lam^25*(4-lam)^25 := by
      unfold D
      linear_combination -26*(c2prod 25 0)+2925*lam*(c2prod 24 1)-98280*lam^2*(c2prod 23 2)+1560780*lam^3*(c2prod 22 3)-14307150*lam^4*(c2prod 21 4)+84672315*lam^5*(c2prod 20 5)-347373600*lam^6*(c2prod 19 6)+1037158320*lam^7*(c2prod 18 7)-2333606220*lam^8*(c2prod 17 8)+4059928950*lam^9*(c2prod 16 9)-5567902560*lam^10*(c2prod 15 10)+6107086800*lam^11*(c2prod 14 11)-5414950296*lam^12*(c2prod 13 12)+3910797436*lam^13*(c2prod 12 13)-2311801440*lam^14*(c2prod 11 14)+1121099408*lam^15*(c2prod 10 15)-445891810*lam^16*(c2prod 9 16)+145008513*lam^17*(c2prod 8 17)-38320568*lam^18*(c2prod 7 18)+8145060*lam^19*(c2prod 6 19)-1370754*lam^20*(c2prod 5 20)+178365*lam^21*(c2prod 4 21)-17296*lam^22*(c2prod 3 22)+1176*lam^23*(c2prod 2 23)-50*lam^24*(c2prod 1 24)
    rw [←mul_assoc,hs]
    linear_combination (lam^25-49*lam^24+1128*lam^23-16215*lam^22+163185*lam^21-1221759*lam^20+7059052*lam^19-32224114*lam^18+118030185*lam^17-350343565*lam^16+847660528*lam^15-1676056044*lam^14+2707475148*lam^13-3562467300*lam^12+3796297200*lam^11-3247943160*lam^10+2203961430*lam^9-1166803110*lam^8+471435600*lam^7-141120525*lam^6+30045015*lam^5-4292145*lam^4+376740*lam^3-17550*lam^2+325*lam-1)*lam_eq

end F553Real
end
/- Adapted from Anon16Fermat5p17.BTwist and BConclusion. -/

noncomputable section
namespace F553Real
private def Jet (t a b c : R) : Prop := ∃ z, a = b + t*(c+t*z)

private theorem Jet.add {t a b c d e f : R} (h : Jet t a b c) (k : Jet t d e f) :
    Jet t (a+d) (b+e) (c+f) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u+v,by ring⟩

private theorem Jet.mono (t x a : R) (n : ℕ) :
    Jet t ((t+x)^(n+1)*a) (x^(n+1)*a) ((n+1:R)*x^n*a) := by
  induction n with
  | zero => exact ⟨0,by ring⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨(t+x)*u+(n+1:R)*x^n*a,?_⟩
    rw [pow_succ (t+x),mul_comm _ (t+x),mul_assoc,hu,Nat.cast_succ]
    ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3000 in
theorem expansion (c t d : R) :
    ∃ z, Q (t-c*d) d = d^26 * Q (-c) 1 + t*(D c*d^25+t*z) := by
  have h0 : Jet t (Kap*d^26) (Kap*d^26) 0 := ⟨0,by ring⟩
  have h1 := (Jet.mono t (-c*d) (lam^25*d^25) 0).add h0
  have h2 := (Jet.mono t (-c*d) (25*lam^24*d^24) 1).add h1
  have h3 := (Jet.mono t (-c*d) (392*lam^23*d^23) 2).add h2
  have h4 := (Jet.mono t (-c*d) (4324*lam^22*d^22) 3).add h3
  have h5 := (Jet.mono t (-c*d) (35673*lam^21*d^21) 4).add h4
  have h6 := (Jet.mono t (-c*d) (228459*lam^20*d^20) 5).add h5
  have h7 := (Jet.mono t (-c*d) (1163580*lam^19*d^19) 6).add h6
  have h8 := (Jet.mono t (-c*d) (4790071*lam^18*d^18) 7).add h7
  have h9 := (Jet.mono t (-c*d) (16112057*lam^17*d^17) 8).add h8
  have h10 := (Jet.mono t (-c*d) (44589181*lam^16*d^16) 9).add h9
  have h11 := (Jet.mono t (-c*d) (101918128*lam^15*d^15) 10).add h10
  have h12 := (Jet.mono t (-c*d) (192650120*lam^14*d^14) 11).add h11
  have h13 := (Jet.mono t (-c*d) (300830572*lam^13*d^13) 12).add h12
  have h14 := (Jet.mono t (-c*d) (386782164*lam^12*d^12) 13).add h13
  have h15 := (Jet.mono t (-c*d) (407139120*lam^11*d^11) 14).add h14
  have h16 := (Jet.mono t (-c*d) (347993910*lam^10*d^10) 15).add h15
  have h17 := (Jet.mono t (-c*d) (238819350*lam^9*d^9) 16).add h16
  have h18 := (Jet.mono t (-c*d) (129644790*lam^8*d^8) 17).add h17
  have h19 := (Jet.mono t (-c*d) (54587280*lam^7*d^7) 18).add h18
  have h20 := (Jet.mono t (-c*d) (17368680*lam^6*d^6) 19).add h19
  have h21 := (Jet.mono t (-c*d) (4032015*lam^5*d^5) 20).add h20
  have h22 := (Jet.mono t (-c*d) (650325*lam^4*d^4) 21).add h21
  have h23 := (Jet.mono t (-c*d) (67860*lam^3*d^3) 22).add h22
  have h24 := (Jet.mono t (-c*d) (4095*lam^2*d^2) 23).add h23
  have h25 := (Jet.mono t (-c*d) (117*lam*d) 24).add h24
  have h26 := (Jet.mono t (-c*d) (1) 25).add h25
  obtain ⟨z,hz⟩ := h26
  refine ⟨z,?_⟩
  unfold Q D
  rw [sub_eq_add_neg,← neg_mul]
  generalize t + (-c*d) = u at hz ⊢
  linear_combination hz

theorem Q_factor {b d c : R} (hc : Q (-c) 1=0 ∧ IsUnit (D c)) (hb : IsCoprime b d) :
    ∃ z : R, Q b d = (b+c*d)*z ∧ IsCoprime (b+c*d) z := by
  let t := b+c*d
  obtain ⟨w,hw⟩ := expansion c t d
  refine ⟨D c*d^25+t*w,?_,?_⟩
  · simpa only [t,add_sub_cancel_right,hc.1,mul_zero,zero_add] using hw
  · have h1 : IsCoprime t d := hb.add_mul_right_left _
    have h2 : IsCoprime t (D c) := by
      obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hc.2
      exact ⟨0,v,by rw [zero_mul,zero_add,mul_comm,hv]⟩
    exact (h2.mul_right h1.pow_right).add_mul_left_right _

end F553Real
end
/- Adapted from Anon16Fermat5p17.BTwist and BConclusion. -/

section
noncomputable section
namespace F553Real

structure Inputs : Prop where
  pid : IsPrincipalIdealRing R
  primary : ∀ {x : R}, IsUnit x → (∃ n : ℤ, (53:R) ∣ x - n) → ∃ y : R, x = y^53
  rational_pow : ∀ x : R, ∃ n : ℤ, lam^26 ∣ x^53-n

theorem Q_extract (inp : Inputs) {b d z : R} (hb : IsCoprime b d) (hz : Associated (z^53) (Q b d))
    {c : R} (hc : Q (-c) 1=0 ∧ IsUnit (D c)) : ∃ x : R, Associated (x^53) (b+c*d) := by
  let _ := inp.pid
  obtain ⟨k,hk,hcp⟩ := Q_factor hc hb
  rw [hk] at hz
  exact exists_associated_pow_of_associated_pow_mul hcp hz

end F553Real
end
end

section
noncomputable section
namespace F553Real

theorem ratio_power (inp : Inputs) {x y u : R} (hu : IsUnit u) (hx : ¬lam ∣ x^53)
    (he : (53:R) ∣ x^53*u-y^53) : ∃ v : R, u=v^53 := by
  obtain ⟨m,hm⟩ := inp.rational_pow x
  obtain ⟨n,hn⟩ := inp.rational_pow y
  have hcm : IsCoprime (53:ℤ) m := by
    apply p53.coprime_iff_not_dvd.mpr
    intro h
    exact hx ((dvd_sub_left ((lam_dvd_iff m).mpr h)).mp
      ((dvd_pow_self lam (by decide : 26 ≠ 0)).trans hm))
  obtain ⟨a,b,hb⟩ := hcm
  have hbi : (a:R)*53+(b:R)*m=1 := by exact_mod_cast hb
  obtain ⟨r,hr⟩ := lam_ramified.symm.dvd.trans hm
  obtain ⟨s,hs⟩ := lam_ramified.symm.dvd.trans hn
  obtain ⟨t,ht⟩ := he
  apply inp.primary hu
  refine ⟨b*n, a*u+b*(t-r*u+s), ?_⟩
  rw [Int.cast_mul]
  linear_combination -u*hbi + b*(ht-u*hr+hs)

theorem split_pair (inp : Inputs) {b d z : R} (hb : IsCoprime b d) (hd : (53:R) ∣ d)
    (hz : Associated (z^53) (Q b d)) :
    ∃ A B : R, IsCoprime A B ∧ Associated d (A^53-B^53) := by
  obtain ⟨x,ε,hx⟩ := Q_extract inp hb hz Q_root1
  obtain ⟨y,η,hy⟩ := Q_extract inp hb hz Q_root2
  rw [one_mul] at hx
  have hbd : IsCoprime (b+d) d := by simpa using hb.add_mul_right_left 1
  have hld : lam ∣ d :=
    (dvd_pow_self lam (by decide : 26 ≠ 0)).trans (lam_ramified.dvd.trans hd)
  have hnx : ¬ lam ∣ x^53 := by
    intro hh
    apply lam_prime.not_isUnit
    exact hbd.isUnit_of_dvd' (by rw [←hx]; exact dvd_mul_of_dvd_left hh _) hld
  let u := (ε:R)*(↑η⁻¹:R)
  have hu : IsUnit u := ε.isUnit.mul (η⁻¹).isUnit
  have hxx : x^53*u=(b+d)*(↑η⁻¹:R) := by rw [←hx,mul_assoc]
  have hyy : y^53=(b+c2*d)*(↑η⁻¹:R) := by rw [←hy,mul_assoc,η.mul_inv,mul_one]
  have he : x^53*u-y^53=d*((1-c2)*(↑η⁻¹:R)) := by rw [hxx,hyy]; ring
  obtain ⟨v,hv⟩ := ratio_power inp (y:=y) hu hnx (by rw [he];exact dvd_mul_of_dvd_left hd _)
  refine ⟨x*v,y,?_,?_⟩
  · have hcp : IsCoprime (b+d) ((1-c2)*d) :=
      (isCoprime_mul_unit_left_right c2diff _ _).mpr hbd
    have hc : IsCoprime (b+d) (b+c2*d) := by
      rw [show b+c2*d=(b+d)-(1-c2)*d by ring]
      simpa [sub_eq_add_neg] using hcp.neg_right.mul_add_left_right 1
    have h' := (isCoprime_mul_unit_right (η⁻¹).isUnit _ _).mpr hc
    rw [←hxx,←hyy,hv,←mul_pow] at h'
    exact (h'.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide : 53 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self _ (by decide : 53 ≠ 0))
  · rw [mul_pow,←hv,he]
    exact ⟨(c2diff.mul (η⁻¹).isUnit).unit,rfl⟩

end F553Real
end
end

section
noncomputable section
namespace F553Real

/-- The unresolved prime factors can lie above 5 or 53. -/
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
theorem support53 : Supported 53 :=
  ⟨26,lam_ramified.symm.dvd.trans (pow_dvd_pow_of_dvd (dvd_mul_left lam 5) _)⟩

theorem Supported.coprime {m z : R} (hm : Supported m)
    (h5 : IsCoprime 5 z) (hl : IsCoprime lam z) : IsCoprime m z := by
  obtain ⟨n,hn⟩ := hm
  exact (h5.mul_left hl).pow_left.of_isCoprime_of_dvd_left hn

def Almost (x : R) : Prop := ∃ m z : R, Supported m ∧ Associated (z^53) (x*m)

theorem almost_split (inp : Inputs) {q a b d : R} (h5 : (5:R) ∣ q) (hl : lam ∣ q)
    (hb : IsCoprime q b) (hd : q ∣ d) (he : lam*d=a*q^2)
    (h : Almost (q*H b (a*q^2))) :
    Almost q ∧ ∃ z : R, Associated (z^53) (Q b d) := by
  let _ := inp.pid
  obtain ⟨m,z,hm,hz⟩ := h
  have hs := support53.mul hm
  have hq := Q_coprime hb hd
  have hc : IsCoprime (q*(53*m)) (Q b d) :=
    hq.mul_left (hs.coprime (hq.of_isCoprime_of_dvd_left h5)
      (hq.of_isCoprime_of_dvd_left hl))
  rw [←he,Q_id,show q*(53*Q b d)*m=q*(53*m)*Q b d by ring] at hz
  obtain ⟨w,hw⟩ := exists_associated_pow_of_associated_pow_mul hc hz
  rw [mul_comm (q*(53*m))] at hz
  exact ⟨⟨53*m,w,hs,hw⟩,exists_associated_pow_of_associated_pow_mul hc.symm hz⟩

theorem almost_next {q a d z : R} (ha : a=1 ∨ a=5)
    (he : lam*d=a*q^2) (hq : Almost q) (hz : Associated d z) : Almost z := by
  obtain ⟨m,w,hm,hw⟩ := hq
  have hs : Supported a := by
    rcases ha with rfl|rfl
    · exact ⟨0,one_dvd _⟩
    · exact ⟨1,by rw [pow_one]; exact dvd_mul_right _ _⟩
  refine ⟨lam*(a^52*m^2),a*w^2,support_lam.mul ((hs.pow _).mul (hm.pow _)),?_⟩
  apply Associated.trans _ (hz.mul_right _)
  rw [show d*(lam*(a^52*m^2))=a^53*(q*m)^2 by
    linear_combination (a^52*m^2)*he]
  rw [mul_pow,←pow_mul w,mul_comm (2:ℕ) 53,pow_mul]
  exact hw.pow_pow.mul_left _

theorem diff_coprime {x y : R} (hc : IsCoprime x y) : IsCoprime (x-y) (x*y) := by
  have h1 : IsCoprime (x-y) x := by simpa [sub_eq_add_neg] using hc.symm.neg_left.mul_add_right_left 1
  have h2 : IsCoprime (x-y) y := by simpa [sub_eq_add_neg] using hc.add_mul_right_left (-1)
  exact h1.mul_right h2

set_option maxHeartbeats 2000000 in
theorem diff_lam {x y : R} (hc : IsCoprime x y) (hl : lam^53 ∣ x^53-y^53) :
    lam^27 ∣ x-y := by
  rw [←H_diff] at hl
  have h1 : lam ∣ x-y := by
    rcases lam_prime.dvd_or_dvd ((dvd_pow_self lam (by decide : 53 ≠ 0)).trans hl) with h|h
    · exact h
    have h53 : lam ∣ (53:R) := (dvd_pow_self lam (by decide : 26 ≠ 0)).trans lam_ramified.dvd
    let b := x*y
    let t := (x-y)^2
    let c := b^26+117*b^25*t+4095*b^24*t^2+67860*b^23*t^3+650325*b^22*t^4+4032015*b^21*t^5+17368680*b^20*t^6+54587280*b^19*t^7+129644790*b^18*t^8+238819350*b^17*t^9+347993910*b^16*t^10+407139120*b^15*t^11+386782164*b^14*t^12+300830572*b^13*t^13+192650120*b^12*t^14+101918128*b^11*t^15+44589181*b^10*t^16+16112057*b^9*t^17+4790071*b^8*t^18+1163580*b^7*t^19+228459*b^6*t^20+35673*b^5*t^21+4324*b^4*t^22+392*b^3*t^23+25*b^2*t^24+b*t^25
    have he : H b t = t^26+53*c := by unfold H c; ring
    change lam ∣ H b t at h
    rw [he] at h
    have h2 : lam ∣ t^26 := (dvd_add_left (dvd_mul_of_dvd_left h53 c)).mp h
    exact lam_prime.dvd_of_dvd_pow (lam_prime.dvd_of_dvd_pow h2)
  obtain ⟨e,he⟩ := h1
  have ht : lam*(lam*e^2)=(x-y)^2 := by rw [he];ring
  have hp := Q_coprime ((diff_coprime hc).of_isCoprime_of_dvd_left ⟨e,he⟩)
    (dvd_mul_right lam (e^2))
  rw [←ht,Q_id] at hl
  have h2 : (53:R)*lam^27 ∣ 53*((x-y)*Q (x*y) (lam*e^2)) := by
    rw [show 53*((x-y)*Q (x*y) (lam*e^2))=(x-y)*(53*Q (x*y) (lam*e^2)) by ring]
    exact (mul_dvd_mul lam_ramified.symm.dvd (dvd_refl (lam^27))).trans
      (by rw [← pow_add]; exact hl)
  exact hp.pow_left.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left (by norm_num : (53:R) ≠ 0)).mp h2)

structure Datum (q b a : R) : Prop where
  nz : q ≠ 0
  c : a=1 ∨ a=5
  cp : IsCoprime q b
  five : (5:R) ∣ q
  ram : lam^27 ∣ q
  prod : Almost (q*H b (a*q^2))

theorem Datum.step (inp : Inputs) {q b a : R} (h : Datum q b a) :
    ∃ d x y : R, lam*d=a*q^2 ∧ Associated d (x^53-y^53) ∧ Datum (x-y) (x*y) 1 := by
  obtain ⟨t,ht⟩ := h.ram
  let d := a*lam^53*t^2
  have he : lam*d=a*q^2 := by unfold d; rw [ht];ring
  have hd : q ∣ d := ⟨a*lam^26*t,by unfold d; rw [ht];ring⟩
  have hd53 : lam^53 ∣ d := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd' : (53:R) ∣ d := lam_ramified.symm.dvd.trans ((pow_dvd_pow _ (by decide : 26 ≤ 53)).trans hd53)
  have hld : lam ∣ q := (dvd_pow_self lam (by decide : 27 ≠ 0)).trans h.ram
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
  refine ⟨d,x,y,he,hxy,hn,Or.inl rfl,diff_coprime hc,h5,diff_lam hc (hd53.trans hxy.dvd),?_⟩
  rw [one_mul,H_diff]
  exact almost_next h.c he hq hxy

end F553Real
end
end

/- Adapted from Anon16Fermat5p17.BTwist and BConclusion. -/

section
noncomputable section

namespace F553Real

theorem descent (inp : Inputs) {q b a : R} (h : Datum q b a) : False := by
  classical
  induction q using WellFounded.induction (measure ht).wf generalizing b a with
  | h q ih =>
    obtain ⟨d,x,y,hd,he,h'⟩ := h.step inp
    exact ih _ (ht_descend h.nz h.ram h.c hd he) h'

open Fermat553 F553Twist

theorem noRamified (inp : Inputs) : NoRamified := by
  apply from_D_integral
  intro u b v w hd
  obtain ⟨q,hq⟩ := to_lucas hd
  obtain ⟨hc,h5,h53⟩ := q53 hd hq
  have hqn : q ≠ 0 := by
    intro e
    have hu := hd.nz
    rw [e,zero_mul] at hq
    exact (by positivity : (5:ℤ)^103*u^106 ≠ 0) hq.symm
  have he : (q:R)*H (b:R) (5*(q:R)^2) = (5:R)^103*(u:R)^106 := by
    simpa only [H,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using
      congrArg (fun z : ℤ => (z:R)) hq
  have hc' : IsCoprime (q:R) (b:R) := hc.map (Int.castRingHom R)
  have h5' : (5:R) ∣ (q:R) := by simpa only [map_ofNat, Int.coe_castRingHom] using map_dvd (Int.castRingHom R) h5
  have h53' : (53:R)^2 ∣ (q:R) := by
    simpa only [map_pow,map_ofNat, Int.coe_castRingHom] using map_dvd (Int.castRingHom R) h53
  have hl : lam^27 ∣ (q:R) := by
    apply dvd_trans _ h53'
    apply dvd_trans _ (pow_dvd_pow_of_dvd lam_ramified.dvd 2)
    rw [←pow_mul]
    exact pow_dvd_pow _ (by decide)
  apply descent inp (q:=q) (b:=b) (a:=5)
  refine ⟨by exact_mod_cast hqn,Or.inr rfl,hc',h5',hl,?_⟩
  have hs : Supported 5 := ⟨1,by rw [pow_one];exact dvd_mul_right _ _⟩
  refine ⟨5^3,(5*u:R)^2,hs.pow _,?_⟩
  rw [he]
  apply Associated.of_eq
  ring

end F553Real

end
end
