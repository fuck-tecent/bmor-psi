import Conjectures.Goldbach.Anon16Fermat5p43.BRam

/- Cyclotomic coordinates for the real subfield, following Anon16Fermat5p17.BClass. -/
noncomputable section
namespace F543Real.Cert
open NumberField Polynomial

private def Orbit {F : Type*} [Field F] (u : F) (n : ℕ) (a : F) : Prop :=
  u^(2*n+1)-1 = (u-1)*u^n*a

private theorem orbit_next {F : Type*} [Field F] {u t a b c : F} {n : ℕ}
    (hu : u^2+(t-2)*u+1=0) (ha : Orbit u n a) (hb : Orbit u (n+1) b)
    (hc : (2-t)*b-a=c) : Orbit u (n+2) c := by
  unfold Orbit at *
  rw [←hc]
  linear_combination (u^2+1) * hb - u^2 * ha + (u-1)*u^(n+1)*b*hu

def rel {F : Type*} [CommRing F] (t : F) : F := t^21-43*t^20+860*t^19-10621*t^18+90687*t^17-567987*t^16+2701776*t^15-9970840*t^14+28915436*t^13-66335412*t^12+120609840*t^11-173376645*t^10+195747825*t^9-171655785*t^8+115000920*t^7-57500460*t^6+20764055*t^5-5167525*t^4+826804*t^3-76153*t^2+3311*t-43
set_option maxHeartbeats 12000000 in
theorem liftRoot {F : Type*} [Field F] [IsAlgClosed F] (t : F) (ht : rel t = 0)
    (hn : t ≠ 0) : ∃ u : F, u ≠ 0 ∧ t = 2-u-u⁻¹ ∧ orderOf u = 43 := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root (X^2+C (t-2)*X+1)
    (ne_of_gt (lt_of_lt_of_eq (by decide : (0:WithBot ℕ) < 2) (by symm; compute_degree!)))
  simp only [IsRoot.def,eval_add,eval_pow,eval_X,eval_mul,eval_C,eval_one] at hu
  unfold rel at ht
  have h0 : u ≠ 0 := by intro he; rw [he] at hu; norm_num at hu
  have htu : t=2-u-u⁻¹ := by
    field_simp
    linear_combination hu
  have hpow : u^43=1 := by
    have e0 : Orbit u 0 1 := by unfold Orbit; ring
    have e1 : Orbit u 1 (3-t) := by unfold Orbit; linear_combination (u-1)*hu
    have e2 := orbit_next (c := t^2-5*t+5) hu e0 e1 (by ring)
    have e3 := orbit_next (c := -t^3+7*t^2-14*t+7) hu e1 e2 (by ring)
    have e4 := orbit_next (c := t^4-9*t^3+27*t^2-30*t+9) hu e2 e3 (by ring)
    have e5 := orbit_next (c := -t^5+11*t^4-44*t^3+77*t^2-55*t+11) hu e3 e4 (by ring)
    have e6 := orbit_next (c := t^6-13*t^5+65*t^4-156*t^3+182*t^2-91*t+13) hu e4 e5 (by ring)
    have e7 := orbit_next (c := -t^7+15*t^6-90*t^5+275*t^4-450*t^3+378*t^2-140*t+15) hu e5 e6 (by ring)
    have e8 := orbit_next (c := t^8-17*t^7+119*t^6-442*t^5+935*t^4-1122*t^3+714*t^2-204*t+17) hu e6 e7 (by ring)
    have e9 := orbit_next (c := -t^9+19*t^8-152*t^7+665*t^6-1729*t^5+2717*t^4-2508*t^3+1254*t^2-285*t+19) hu e7 e8 (by ring)
    have e10 := orbit_next (c := t^10-21*t^9+189*t^8-952*t^7+2940*t^6-5733*t^5+7007*t^4-5148*t^3+2079*t^2-385*t+21) hu e8 e9 (by ring)
    have e11 := orbit_next (c := -t^11+23*t^10-230*t^9+1311*t^8-4692*t^7+10948*t^6-16744*t^5+16445*t^4-9867*t^3+3289*t^2-506*t+23) hu e9 e10 (by ring)
    have e12 := orbit_next (c := t^12-25*t^11+275*t^10-1750*t^9+7125*t^8-19380*t^7+35700*t^6-44200*t^5+35750*t^4-17875*t^3+5005*t^2-650*t+25) hu e10 e11 (by ring)
    have e13 := orbit_next (c := -t^13+27*t^12-324*t^11+2277*t^10-10395*t^9+32319*t^8-69768*t^7+104652*t^6-107406*t^5+72930*t^4-30888*t^3+7371*t^2-819*t+27) hu e11 e12 (by ring)
    have e14 := orbit_next (c := t^14-29*t^13+377*t^12-2900*t^11+14674*t^10-51359*t^9+127281*t^8-224808*t^7+281010*t^6-243542*t^5+140998*t^4-51272*t^3+10556*t^2-1015*t+29) hu e12 e13 (by ring)
    have e15 := orbit_next (c := -t^15+31*t^14-434*t^13+3627*t^12-20150*t^11+78430*t^10-219604*t^9+447051*t^8-660858*t^7+700910*t^6-520676*t^5+260338*t^4-82212*t^3+14756*t^2-1240*t+31) hu e13 e14 (by ring)
    have e16 := orbit_next (c := t^16-33*t^15+495*t^14-4466*t^13+27027*t^12-115830*t^11+361790*t^10-834900*t^9+1427679*t^8-1797818*t^7+1641486*t^6-1058148*t^5+461890*t^4-127908*t^3+20196*t^2-1496*t+33) hu e14 e15 (by ring)
    have e17 := orbit_next (c := -t^17+35*t^16-560*t^15+5425*t^14-35525*t^13+166257*t^12-573300*t^11+1480050*t^10-2877875*t^9+4206125*t^8-4576264*t^7+3640210*t^6-2057510*t^5+791350*t^4-193800*t^3+27132*t^2-1785*t+35) hu e15 e16 (by ring)
    have e18 := orbit_next (c := t^18-37*t^17+629*t^16-6512*t^15+45880*t^14-232841*t^13+878787*t^12-2510820*t^11+5476185*t^10-9126975*t^9+11560835*t^8-10994920*t^7+7696444*t^6-3848222*t^5+1314610*t^4-286824*t^3+35853*t^2-2109*t+37) hu e16 e17 (by ring)
    have e19 := orbit_next (c := -t^19+39*t^18-702*t^17+7735*t^16-58344*t^15+319176*t^14-1308944*t^13+4102137*t^12-9924525*t^11+18599295*t^10-26936910*t^9+29910465*t^8-25110020*t^7+15600900*t^6-6953544*t^5+2124694*t^4-415701*t^3+46683*t^2-2470*t+39) hu e17 e18 (by ring)
    have e20 := orbit_next (c := t^20-41*t^19+779*t^18-9102*t^17+73185*t^16-429352*t^15+1901416*t^14-6487184*t^13+17250012*t^12-35937525*t^11+58659315*t^10-74657310*t^9+73370115*t^8-54826020*t^7+30458900*t^6-12183560*t^5+3350479*t^4-591261*t^3+59983*t^2-2870*t+41) hu e18 e19 (by ring)
    have e21 := orbit_next (c := -t^21+43*t^20-860*t^19+10621*t^18-90687*t^17+567987*t^16-2701776*t^15+9970840*t^14-28915436*t^13+66335412*t^12-120609840*t^11+173376645*t^10-195747825*t^9+171655785*t^8-115000920*t^7+57500460*t^6-20764055*t^5+5167525*t^4-826804*t^3+76153*t^2-3311*t+43) hu e19 e20 (by ring)
    unfold Orbit at e21
    have ht' : -t^21+43*t^20-860*t^19+10621*t^18-90687*t^17+567987*t^16-2701776*t^15+9970840*t^14-28915436*t^13+66335412*t^12-120609840*t^11+173376645*t^10-195747825*t^9+171655785*t^8-115000920*t^7+57500460*t^6-20764055*t^5+5167525*t^4-826804*t^3+76153*t^2-3311*t+43 = 0 := by linear_combination -ht
    rw [ht',mul_zero] at e21
    exact sub_eq_zero.mp e21

  have hu1 : u ≠ 1 := by intro he; rw [he,inv_one] at htu; exact hn (by rw [htu];ring)
  let _ : Fact (Nat.Prime 43) := ⟨by decide⟩
  exact ⟨u,h0,htu,orderOf_eq_prime hpow hu1⟩

theorem tiny {F : Type*} [Field F] [Fintype F] (t : F)
    (ht : rel t = 0) (hn : t ≠ 0) :
    Fintype.card F % 43 = 1 ∨ Fintype.card F % 43 = 42 := by
  let E := AlgebraicClosure F
  let j := algebraMap F E
  obtain ⟨u,h0,htu,ho⟩ := liftRoot (j t)
    (by simpa only [rel,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg j ht)
    ((map_ne_zero j).mpr hn)
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  have h : σ u = u ∨ σ u * u = 1 := by
    have he := congrArg σ htu
    rw [σ.commutes,map_sub,map_sub,map_ofNat,map_inv₀,htu] at he
    have hn' := (map_ne_zero σ).mpr h0
    have hg : (σ u-u)*(σ u*u-1)=0 := by
      field_simp at he
      linear_combination he
    simpa only [sub_eq_zero,mul_eq_zero] using hg
  change u^(Fintype.card F) = u ∨ u^(Fintype.card F)*u = 1 at h
  rcases h with hh|hh
  · left
    have hd : 43 ∣ Fintype.card F-1 := by
      rw [←ho,orderOf_dvd_iff_pow_eq_one]
      rw [pow_sub₀ _ h0 (Fintype.card_pos_iff.mpr inferInstance),hh,pow_one,mul_inv_cancel₀ h0]
    have hpos : 0 < Fintype.card F := Fintype.card_pos
    omega
  · right
    rw [←pow_succ,←orderOf_dvd_iff_pow_eq_one,ho] at hh
    have hpos : 0 < Fintype.card F := Fintype.card_pos
    omega

set_option maxHeartbeats 4000000 in
theorem sigma_exists : ∃ σ : R ≃ₐ[ℤ] R, σ lam = lam^3-6*lam^2+9*lam := by
  have h : eval₂ (algebraMap ℚ K) (L^3-6*L^2+9*L) f=0 := by
    conv => lhs; arg 3; rw [f_rat]
    simp only [eval₂_pow,eval₂_sub,eval₂_add,eval₂_mul,eval₂_X,eval₂_ofNat]
    linear_combination (L^42-83*L^41+3320*L^40-85242*L^39+1578654*L^38-22467214*L^37+255636073*L^36-2388697091*L^35+18685598382*L^34-124121647904*L^33+707757406993*L^32-3493364002687*L^31+15022472466963*L^30-56566617208743*L^29+187229198490931*L^28-546300610806391*L^27+1408065734848583*L^26-3210091949350515*L^25+6477350652057027*L^24-11568486084100719*L^23+18277279489253283*L^22-25515609975478071*L^21+31420053919166742*L^20-34048308899590764*L^19+32372018344952133*L^18-26904157903816743*L^17+19457698277478078*L^16-12179907660709244*L^15+6556692333881092*L^14-3012246848887684*L^13+1170305186075880*L^12-380333548095120*L^11+102037264678855*L^10-22237842293605*L^9+3859358755760*L^8-520132698990*L^7+52696431866*L^6-3842973706*L^5+189861529*L^4-5805723*L^3+94710*L^2-616*L+1)*L_eq
  let g := (AdjoinRoot.lift _ _ h).toRatAlgHom
  let σ := AlgEquiv.ofBijective g g.bijective
  refine ⟨(RingOfIntegers.mapRingEquiv σ.toRingEquiv).toIntAlgEquiv,?_⟩
  apply Subtype.ext
  exact AdjoinRoot.lift_root h

end F543Real.Cert
end
