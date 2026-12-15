import Conjectures.Goldbach.Anon16Fermat5p43.LLucas
/- Adapted from Anon16Fermat5p17.BTwist and BConclusion. -/

noncomputable section
namespace F543Real

def Kap : R := lam^20-20*lam^19+247*lam^18-2109*lam^17+13209*lam^16-62832*lam^15+231880*lam^14-672452*lam^13+1542684*lam^12-2804880*lam^11+4032015*lam^10-4552275*lam^9+3991995*lam^8-2674440*lam^7+1337220*lam^6-482885*lam^5+120175*lam^4-19228*lam^3+1771*lam^2-77*lam+1

def Q (b d : R) : R := b^21+77*lam*b^20*d+1771*lam^2*b^19*d^2+19228*lam^3*b^18*d^3+120175*lam^4*b^17*d^4+482885*lam^5*b^16*d^5+1337220*lam^6*b^15*d^6+2674440*lam^7*b^14*d^7+3991995*lam^8*b^13*d^8+4552275*lam^9*b^12*d^9+4032015*lam^10*b^11*d^10+2804880*lam^11*b^10*d^11+1542684*lam^12*b^9*d^12+672452*lam^13*b^8*d^13+231880*lam^14*b^7*d^14+62832*lam^15*b^6*d^15+13209*lam^16*b^5*d^16+2109*lam^17*b^4*d^17+247*lam^18*b^3*d^18+20*lam^19*b^2*d^19+lam^20*b*d^20+Kap*d^21

def D (c : R) : R := 21*c^20-1540*lam*c^19+33649*lam^2*c^18-346104*lam^3*c^17+2042975*lam^4*c^16-7726160*lam^5*c^15+20058300*lam^6*c^14-37442160*lam^7*c^13+51895935*lam^8*c^12-54627300*lam^9*c^11+44352165*lam^10*c^10-28048800*lam^11*c^9+13884156*lam^12*c^8-5379616*lam^13*c^7+1623160*lam^14*c^6-376992*lam^15*c^5+66045*lam^16*c^4-8436*lam^17*c^3+741*lam^18*c^2-40*lam^19*c+lam^20

set_option maxHeartbeats 2000000 in
theorem Q_id (b d : R) : H b (lam*d)=43*Q b d := by
  unfold H Q Kap
  linear_combination d^21*lam_eq

set_option maxHeartbeats 2000000 in
theorem Q_coprime {b d z : R} (hc : IsCoprime z b) (hd : z ∣ d) :
    IsCoprime z (Q b d) := by
  obtain ⟨e,rfl⟩ := hd
  rw [show Q b (z*e)=b^21+z*(e*(77*lam*b^20+1771*lam^2*b^19*(z*e)+19228*lam^3*b^18*(z*e)^2+120175*lam^4*b^17*(z*e)^3+482885*lam^5*b^16*(z*e)^4+1337220*lam^6*b^15*(z*e)^5+2674440*lam^7*b^14*(z*e)^6+3991995*lam^8*b^13*(z*e)^7+4552275*lam^9*b^12*(z*e)^8+4032015*lam^10*b^11*(z*e)^9+2804880*lam^11*b^10*(z*e)^10+1542684*lam^12*b^9*(z*e)^11+672452*lam^13*b^8*(z*e)^12+231880*lam^14*b^7*(z*e)^13+62832*lam^15*b^6*(z*e)^14+13209*lam^16*b^5*(z*e)^15+2109*lam^17*b^4*(z*e)^16+247*lam^18*b^3*(z*e)^17+20*lam^19*b^2*(z*e)^18+lam^20*b*(z*e)^19+Kap*(z*e)^20)) by unfold Q; ring]
  exact hc.pow_right.add_mul_left_right _

def c2 : R := lam^20-39*lam^19+704*lam^18-7805*lam^17+59467*lam^16-330119*lam^15+1381300*lam^14-4445640*lam^13+11132876*lam^12-21803908*lam^11+33394208*lam^10-39799813*lam^9+36548573*lam^8-25461493*lam^7+13154948*lam^6-4880668*lam^5+1241383*lam^4-201993*lam^3+18832*lam^2-825*lam+11

set_option maxHeartbeats 2000000 in
theorem c2inv : c2*(4-lam)=1 := by unfold c2; linear_combination (-1)*lam_eq

set_option maxHeartbeats 4000000 in
theorem c2diff : IsUnit (1-c2) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨-lam^20+40*lam^19-740*lam^18+8401*lam^17-65484*lam^16+371535*lam^15-1587171*lam^14+5209327*lam^13-13287455*lam^12+26473047*lam^11-41190699*lam^10+49804548*lam^9-46334181*lam^8+32653242*lam^7-17041194*lam^6+6376878*lam^5-1633421*lam^4+267262*lam^3-25018*lam^2+1099*lam-13,?_⟩
  unfold c2
  linear_combination (lam^19-36*lam^18+596*lam^17-6017*lam^16+41416*lam^15-205871*lam^14+763687*lam^13-2154579*lam^12+4669139*lam^11-7796491*lam^10+10004735*lam^9-9785608*lam^8+7191749*lam^7-3886246*lam^6+1496210*lam^5-392038*lam^4+65269*lam^3-6186*lam^2+274*lam-3)*lam_eq

set_option maxHeartbeats 4000000 in
theorem Q_root1 : Q (-1) 1=0 ∧ IsUnit (D 1) := by
  constructor
  · unfold Q Kap; ring
  · apply isUnit_iff_exists_inv.mpr
    refine ⟨lam^20-41*lam^19+779*lam^18-9102*lam^17+73185*lam^16-429352*lam^15+1901416*lam^14-6487184*lam^13+17250012*lam^12-35937525*lam^11+58659315*lam^10-74657310*lam^9+73370115*lam^8-54826020*lam^7+30458900*lam^6-12183560*lam^5+3350479*lam^4-591261*lam^3+59983*lam^2-2870*lam+41,?_⟩
    unfold D
    linear_combination (lam^19-38*lam^18+666*lam^17-7140*lam^16+52360*lam^15-278256*lam^14+1107568*lam^13-3365856*lam^12+7888725*lam^11-14307150*lam^10+20030010*lam^9-21474180*lam^8+17383860*lam^7-10400600*lam^6+4457400*lam^5-1307504*lam^4+245157*lam^3-26334*lam^2+1330*lam-20)*lam_eq

private theorem c2prod (i j : ℕ) :
    c2^i*(4-lam)^(i+j)=(4-lam)^j := by
  rw [pow_add,←mul_assoc,←mul_pow,c2inv,one_pow,one_mul]

set_option maxHeartbeats 10000000 in
theorem Q_root2 : Q (-c2) 1=0 ∧ IsUnit (D c2) := by
  have h : 4-lam ≠ 0 := fun hh => one_ne_zero (by rw [← c2inv,hh,mul_zero])
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero 21 h)
    have hs : Q (-c2) 1*(4-lam)^21 = -1+77*lam*(4-lam)-1771*lam^2*(4-lam)^2+19228*lam^3*(4-lam)^3-120175*lam^4*(4-lam)^4+482885*lam^5*(4-lam)^5-1337220*lam^6*(4-lam)^6+2674440*lam^7*(4-lam)^7-3991995*lam^8*(4-lam)^8+4552275*lam^9*(4-lam)^9-4032015*lam^10*(4-lam)^10+2804880*lam^11*(4-lam)^11-1542684*lam^12*(4-lam)^12+672452*lam^13*(4-lam)^13-231880*lam^14*(4-lam)^14+62832*lam^15*(4-lam)^15-13209*lam^16*(4-lam)^16+2109*lam^17*(4-lam)^17-247*lam^18*(4-lam)^18+20*lam^19*(4-lam)^19-lam^20*(4-lam)^20+Kap*(4-lam)^21 := by
      unfold Q
      linear_combination -(c2prod 21 0)+77*lam*(c2prod 20 1)-1771*lam^2*(c2prod 19 2)+19228*lam^3*(c2prod 18 3)-120175*lam^4*(c2prod 17 4)+482885*lam^5*(c2prod 16 5)-1337220*lam^6*(c2prod 15 6)+2674440*lam^7*(c2prod 14 7)-3991995*lam^8*(c2prod 13 8)+4552275*lam^9*(c2prod 12 9)-4032015*lam^10*(c2prod 11 10)+2804880*lam^11*(c2prod 10 11)-1542684*lam^12*(c2prod 9 12)+672452*lam^13*(c2prod 8 13)-231880*lam^14*(c2prod 7 14)+62832*lam^15*(c2prod 6 15)-13209*lam^16*(c2prod 5 16)+2109*lam^17*(c2prod 4 17)-247*lam^18*(c2prod 3 18)+20*lam^19*(c2prod 2 19)-lam^20*(c2prod 1 20)
    rw [hs,zero_mul]
    unfold Kap
    linear_combination (-lam^20+60*lam^19-1767*lam^18+33915*lam^17-474453*lam^16+5123664*lam^15-44149000*lam^14+309715452*lam^13-1791009740*lam^12+8599651632*lam^11-34402638543*lam^10+114680014085*lam^9-317579415615*lam^8+725898481560*lam^7-1355011836132*lam^6+2032518237083*lam^5-2391198046155*lam^4+2125509393588*lam^3-1342426987195*lam^2+536970794955*lam-102280151421)*lam_eq
  · apply isUnit_iff_exists_inv.mpr
    refine ⟨(4-lam)^20*(lam-2),?_⟩
    have hs : D c2*(4-lam)^20 = 21-1540*lam*(4-lam)+33649*lam^2*(4-lam)^2-346104*lam^3*(4-lam)^3+2042975*lam^4*(4-lam)^4-7726160*lam^5*(4-lam)^5+20058300*lam^6*(4-lam)^6-37442160*lam^7*(4-lam)^7+51895935*lam^8*(4-lam)^8-54627300*lam^9*(4-lam)^9+44352165*lam^10*(4-lam)^10-28048800*lam^11*(4-lam)^11+13884156*lam^12*(4-lam)^12-5379616*lam^13*(4-lam)^13+1623160*lam^14*(4-lam)^14-376992*lam^15*(4-lam)^15+66045*lam^16*(4-lam)^16-8436*lam^17*(4-lam)^17+741*lam^18*(4-lam)^18-40*lam^19*(4-lam)^19+lam^20*(4-lam)^20 := by
      unfold D
      linear_combination 21*(c2prod 20 0)-1540*lam*(c2prod 19 1)+33649*lam^2*(c2prod 18 2)-346104*lam^3*(c2prod 17 3)+2042975*lam^4*(c2prod 16 4)-7726160*lam^5*(c2prod 15 5)+20058300*lam^6*(c2prod 14 6)-37442160*lam^7*(c2prod 13 7)+51895935*lam^8*(c2prod 12 8)-54627300*lam^9*(c2prod 11 9)+44352165*lam^10*(c2prod 10 10)-28048800*lam^11*(c2prod 9 11)+13884156*lam^12*(c2prod 8 12)-5379616*lam^13*(c2prod 7 13)+1623160*lam^14*(c2prod 6 14)-376992*lam^15*(c2prod 5 15)+66045*lam^16*(c2prod 4 16)-8436*lam^17*(c2prod 3 17)+741*lam^18*(c2prod 2 18)-40*lam^19*(c2prod 1 19)+lam^20*(c2prod 0 20)
    rw [←mul_assoc,hs]
    linear_combination (lam^20-39*lam^19+703*lam^18-7770*lam^17+58905*lam^16-324632*lam^15+1344904*lam^14-4272048*lam^13+10518300*lam^12-20160075*lam^11+30045015*lam^10-34597290*lam^9+30421755*lam^8-20058300*lam^7+9657700*lam^6-3268760*lam^5+735471*lam^4-100947*lam^3+7315*lam^2-210*lam+1)*lam_eq

end F543Real
end
