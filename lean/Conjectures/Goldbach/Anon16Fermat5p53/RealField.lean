import Mathlib

/- Adapted from quietsmile, Anon16Fermat5p43 (77218fb19). -/
/- Adapted from Anon16Fermat5p13.BField. -/

noncomputable section
namespace F553Real
open Polynomial NumberField Module
open scoped NumberField

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def fZ : ℤ[X] := X^26-53*X^25+1325*X^24-20776*X^23+229172*X^22-1890669*X^21+12108327*X^20-61669740*X^19+253873763*X^18-853939021*X^17+2363226593*X^16-5401660784*X^15+10210456360*X^14-15944020316*X^13+20499454692*X^12-21578373360*X^11+18443677230*X^10-12657425550*X^9+6871173870*X^8-2893125840*X^7+920540040*X^6-213696795*X^5+34467225*X^4-3596580*X^3+217035*X^2-6201*X+53
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def f : ℚ[X] := fZ.map (Int.castRingHom ℚ)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem fZ_mon : fZ.Monic := by unfold fZ; monicity!
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem fZ_deg : fZ.natDegree = 26 := by unfold fZ; compute_degree!
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem f_mon : f.Monic := fZ_mon.map _
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem f_deg : f.natDegree = 26 := (fZ_mon.natDegree_map _).trans fZ_deg
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem f_rat : f = X^26-53*X^25+1325*X^24-20776*X^23+229172*X^22-1890669*X^21+12108327*X^20-61669740*X^19+253873763*X^18-853939021*X^17+2363226593*X^16-5401660784*X^15+10210456360*X^14-15944020316*X^13+20499454692*X^12-21578373360*X^11+18443677230*X^10-12657425550*X^9+6871173870*X^8-2893125840*X^7+920540040*X^6-213696795*X^5+34467225*X^4-3596580*X^3+217035*X^2-6201*X+53 := by
  unfold f fZ
  simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem p53 : Prime (53:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 53)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem f_irred : Irreducible f := by
  unfold f
  rw [← IsPrimitive.Int.irreducible_iff_irreducible_map_cast fZ_mon.isPrimitive]
  apply irreducible_of_eisenstein_criterion (Ideal.isPrime_span_singleton_of_prime p53)
  · rw [fZ_mon.leadingCoeff,Ideal.mem_span_singleton]
    decide
  · intro n hn
    have hl := coe_lt_degree.mp hn
    rw [fZ_deg] at hl
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [fZ, coeff_add,coeff_sub,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_X]
  · rw [← natDegree_pos_iff_degree_pos,fZ_deg]
    decide
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [fZ]
  · exact fZ_mon.isPrimitive

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
instance hir : Fact (Irreducible f) := ⟨f_irred⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
abbrev K := AdjoinRoot f
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
abbrev R := 𝓞 K
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def L : K := AdjoinRoot.root f
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem degree : finrank ℚ K = 26 :=
  (AdjoinRoot.powerBasis f_mon.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim f_mon.ne_zero).trans f_deg)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem L_eq : L^26-53*L^25+1325*L^24-20776*L^23+229172*L^22-1890669*L^21+12108327*L^20-61669740*L^19+253873763*L^18-853939021*L^17+2363226593*L^16-5401660784*L^15+10210456360*L^14-15944020316*L^13+20499454692*L^12-21578373360*L^11+18443677230*L^10-12657425550*L^9+6871173870*L^8-2893125840*L^7+920540040*L^6-213696795*L^5+34467225*L^4-3596580*L^3+217035*L^2-6201*L+53=0 := by
  have h := (congrArg (AdjoinRoot.mk f) f_rat.symm).trans AdjoinRoot.mk_self
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,AdjoinRoot.mk_X] at h
  exact h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem L_int : IsIntegral ℤ L := by
  refine ⟨fZ, fZ_mon, ?_⟩
  simpa only [fZ,eval₂_add,eval₂_sub,eval₂_mul,eval₂_ofNat,eval₂_pow,eval₂_X] using L_eq

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def lam : R := ⟨L,L_int⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem lam_eq : lam^26-53*lam^25+1325*lam^24-20776*lam^23+229172*lam^22-1890669*lam^21+12108327*lam^20-61669740*lam^19+253873763*lam^18-853939021*lam^17+2363226593*lam^16-5401660784*lam^15+10210456360*lam^14-15944020316*lam^13+20499454692*lam^12-21578373360*lam^11+18443677230*lam^10-12657425550*lam^9+6871173870*lam^8-2893125840*lam^7+920540040*lam^6-213696795*lam^5+34467225*lam^4-3596580*lam^3+217035*lam^2-6201*lam+53=0 := by
  apply Subtype.ext
  exact L_eq

end F553Real

end
/- Adapted from Anon16Fermat5p13.BRam. -/

noncomputable section
namespace F553Real
open NumberField Module
open scoped NumberField

theorem lam_ramified : Associated (lam^26) (53:R) := by
  let u := lam^25-25*lam^24+392*lam^23-4324*lam^22+35673*lam^21-228459*lam^20+1163580*lam^19-4790071*lam^18+16112057*lam^17-44589181*lam^16+101918128*lam^15-192650120*lam^14+300830572*lam^13-386782164*lam^12+407139120*lam^11-347993910*lam^10+238819350*lam^9-129644790*lam^8+54587280*lam^7-17368680*lam^6+4032015*lam^5-650325*lam^4+67860*lam^3-4095*lam^2+117*lam-1
  have e : lam^26=53*u := by unfold u; linear_combination lam_eq
  have hu : IsCoprime lam u := by
    refine ⟨lam^24-25*lam^23+392*lam^22-4324*lam^21+35673*lam^20-228459*lam^19+1163580*lam^18-4790071*lam^17+16112057*lam^16-44589181*lam^15+101918128*lam^14-192650120*lam^13+300830572*lam^12-386782164*lam^11+407139120*lam^10-347993910*lam^9+238819350*lam^8-129644790*lam^7+54587280*lam^6-17368680*lam^5+4032015*lam^4-650325*lam^3+67860*lam^2-4095*lam+117,-1,?_⟩
    unfold u
    ring
  have hud : u ∣ lam^26 := ⟨53,by rw [e,mul_comm]⟩
  have h : IsUnit u := hu.pow_left.isUnit_of_dvd' hud (dvd_refl u)
  exact (show Associated (53:R) (lam^26) from ⟨h.unit,e.symm⟩).symm

theorem lam_norm : Ideal.absNorm (Ideal.span {lam}) = 53 := by
  apply Nat.pow_left_injective (by decide : (26:ℕ) ≠ 0)
  dsimp only
  rw [← map_pow, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton.mpr lam_ramified]
  simpa only [Nat.cast_ofNat,RingOfIntegers.rank,degree] using
    Ideal.absNorm_span_natCast (S:=R) 53

theorem lam_prime : Prime lam := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [lam_norm]
  exact (Nat.prime_iff.mp (by decide : Nat.Prime 53)).irreducible

theorem lam_dvd_iff (n : ℤ) : lam ∣ (n:R) ↔ (53:ℤ) ∣ n := by
  have h := lam_norm
  rw [Ideal.absNorm_span_singleton] at h
  have hp : Prime (Algebra.norm ℤ lam) := Int.prime_iff_natAbs_prime.mpr (h ▸ by decide)
  rw [← Ideal.norm_dvd_iff hp, ← Int.natAbs_dvd, h]
  norm_num

theorem lam_residue (x:R) : ∃ n:ℤ, lam ∣ x-n := by
  let I := Ideal.span {lam}
  have h : Nat.card (R ⧸ I) = 53 := (Ideal.absNorm_eq_natCard I).symm.trans lam_norm
  let : Finite (R ⧸ I) := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  let := Fintype.ofFinite (R ⧸ I)
  let e := ZMod.ringEquivOfPrime (R ⧸ I) (by decide : Nat.Prime 53)
    (by rw [← Nat.card_eq_fintype_card,h])
  obtain ⟨y,hy⟩ := e.surjective (Ideal.Quotient.mk I x)
  obtain ⟨m,rfl⟩ := ZMod.natCast_zmod_surjective y
  refine ⟨m,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  rw [map_natCast] at hy
  rw [map_sub, Int.cast_natCast, map_natCast, ←hy,sub_self]

end F553Real

end
/- Adapted from Anon16Fermat5p13.BReal. -/

noncomputable section
namespace F553Real
open NumberField
open scoped ComplexConjugate


private def Orbit (u : ℂ) (n : ℕ) (a : ℂ) : Prop :=
  u^(2*n+1)-1 = (u-1)*u^n*a

private theorem orbit_next {u t a b c : ℂ} {n : ℕ}
    (hu : u^2+(t-2)*u+1=0) (ha : Orbit u n a) (hb : Orbit u (n+1) b)
    (hc : (2-t)*b-a=c) : Orbit u (n+2) c := by
  unfold Orbit at *
  rw [←hc]
  linear_combination (u^2+1) * hb - u^2 * ha + (u-1)*u^(n+1)*b*hu

set_option maxHeartbeats 12000000 in
private theorem real_root (t : ℂ)
    (ht : t^26-53*t^25+1325*t^24-20776*t^23+229172*t^22-1890669*t^21+12108327*t^20-61669740*t^19+253873763*t^18-853939021*t^17+2363226593*t^16-5401660784*t^15+10210456360*t^14-15944020316*t^13+20499454692*t^12-21578373360*t^11+18443677230*t^10-12657425550*t^9+6871173870*t^8-2893125840*t^7+920540040*t^6-213696795*t^5+34467225*t^4-3596580*t^3+217035*t^2-6201*t+53=0) : conj t = t := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((2-t)^2-4) (by decide : 0 < 2)
  let u := (2-t+v)/2
  have hu : u^2+(t-2)*u+1=0 := by
    unfold u
    linear_combination hv/4
  have h0 : u ≠ 0 := by intro he; rw [he] at hu; norm_num at hu
  have htu : t=2-u-u⁻¹ := by
    field_simp
    linear_combination hu
  have hpow : u^53=1 := by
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
    have e22 := orbit_next (c := t^22-45*t^21+945*t^20-12300*t^19+111150*t^18-740259*t^17+3764565*t^16-14945040*t^15+46955700*t^14-117679100*t^13+236030652*t^12-378658800*t^11+483841800*t^10-488494125*t^9+384942375*t^8-232676280*t^7+105306075*t^6-34512075*t^5+7811375*t^4-1138500*t^3+95634*t^2-3795*t+45) hu e20 e21 (by ring)
    have e23 := orbit_next (c := -t^23+47*t^22-1034*t^21+14147*t^20-134890*t^19+951938*t^18-5154396*t^17+21906183*t^16-74144004*t^15+201619660*t^14-442473416*t^13+784384692*t^12-1120549560*t^11+1282801080*t^10-1166182800*t^9+830905245*t^8-455657715*t^7+187623765*t^6-56071470*t^5+11593725*t^4-1545830*t^3+118910*t^2-4324*t+47) hu e21 e22 (by ring)
    have e24 := orbit_next (c := t^24-49*t^23+1127*t^22-16170*t^21+162239*t^20-1209418*t^19+6947122*t^18-31474716*t^17+114191805*t^16-334962628*t^15+798757036*t^14-1551652424*t^13+2453288292*t^12-3145241400*t^11+3247943160*t^10-2674776720*t^9+1732525830*t^8-866262915*t^7+326012925*t^6-89224590*t^5+16921905*t^4-2072070*t^3+146510*t^2-4900*t+49) hu e22 e23 (by ring)
    have e25 := orbit_next (c := -t^25+51*t^24-1224*t^23+18377*t^22-193545*t^21+1519749*t^20-9231068*t^19+44417022*t^18-171986841*t^17+541440055*t^16-1394538288*t^15+2947546836*t^14-5114119724*t^13+7267433292*t^12-8417876400*t^11+7887861960*t^10-5915896470*t^9+3500409330*t^8-1602881040*t^7+553626675*t^6-139299615*t^5+24322155*t^4-2744820*t^3+179010*t^2-5525*t+51) hu e23 e24 (by ring)
    have e26 := orbit_next (c := t^26-53*t^25+1325*t^24-20776*t^23+229172*t^22-1890669*t^21+12108327*t^20-61669740*t^19+253873763*t^18-853939021*t^17+2363226593*t^16-5401660784*t^15+10210456360*t^14-15944020316*t^13+20499454692*t^12-21578373360*t^11+18443677230*t^10-12657425550*t^9+6871173870*t^8-2893125840*t^7+920540040*t^6-213696795*t^5+34467225*t^4-3596580*t^3+217035*t^2-6201*t+53) hu e24 e25 (by ring)
    unfold Orbit at e26
    rw [ht,mul_zero] at e26
    exact sub_eq_zero.mp e26
  have hn := Complex.norm_eq_one_of_pow_eq_one hpow (by decide)
  have hc : conj u=u⁻¹ := by
    apply mul_left_cancel₀ h0
    rw [Complex.mul_conj',hn,mul_inv_cancel₀ h0]
    norm_num
  rw [htu,map_sub,map_sub,map_ofNat,map_inv₀,hc,inv_inv]
  ring

theorem real_embed (φ : K →+* ℂ) : ComplexEmbedding.IsReal φ := by
  apply ComplexEmbedding.isReal_iff.mpr
  suffices (ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom from
    congrArg AlgHom.toRingHom this
  apply AdjoinRoot.algHom_ext
  apply real_root (φ L)
  simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg φ L_eq

instance realK : IsTotallyReal K where
  isReal _ := InfinitePlace.isReal_iff.mpr (real_embed _)

end F553Real

end
/- Adapted from Anon16Fermat5p17.BClass. -/
section
noncomputable section
namespace F553Real
open NumberField InfinitePlace
open scoped NumberField

def ht (x : R) := (Algebra.norm ℤ x).natAbs

theorem ht_mul (x y : R) : ht (x*y)=ht x*ht y := by
  unfold ht
  rw [map_mul,Int.natAbs_mul]

theorem ht_pow (x : R) (n : ℕ) : ht (x^n)=ht x^n := by
  unfold ht
  rw [map_pow,Int.natAbs_pow]

theorem ht_assoc {x y : R} (h : Associated x y) : ht x=ht y := by
  unfold ht
  rw [← Ideal.absNorm_span_singleton, ← Ideal.absNorm_span_singleton,
    Ideal.span_singleton_eq_span_singleton.mpr h]

theorem ht_dvd {x y : R} (h : x ∣ y) : ht x ∣ ht y :=
  Int.natAbs_dvd_natAbs.mpr (map_dvd (Algebra.norm ℤ (S:=R)) h)

theorem ht_lam : ht lam=53 := by
  unfold ht
  rw [← Ideal.absNorm_span_singleton]
  exact lam_norm

set_option maxHeartbeats 6000000 in
private theorem root_bound (x y : ℝ) (hxy : y ≤ x) :
    |x-y|^53 ≤ 2^52 * |x^53-y^53| := by
  have hx : 0 ≤ x-y := sub_nonneg.mpr hxy
  rw [abs_of_nonneg hx]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have main (n : ℕ) : (x-y)^(2*n+1) ≤ 2^(2*n) * (x^(2*n+1)-y^(2*n+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      let m := 2*n+1
      have hodd : Odd m := ⟨n,rfl⟩
      have hpos : 0 ≤ x^m-y^m := sub_nonneg.mpr (hodd.strictMono_pow.monotone hxy)
      have hsum : 0 ≤ (x+y)*(x^m+y^m) := by
        rcases le_total (-y) x with h | h
        · have ht := hodd.strictMono_pow.monotone h
          rw [hodd.neg_pow] at ht
          exact mul_nonneg (by linarith) (by linarith)
        · have ht := hodd.strictMono_pow.monotone h
          rw [hodd.neg_pow] at ht
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have he : (x^m-y^m)*(x-y)^2 ≤ 4*(x^(m+2)-y^(m+2)) := by
        rw [pow_add,pow_add]
        linear_combination (mul_nonneg (sq_nonneg (x+y)) hpos) + 2 * mul_nonneg hx hsum
      rw [show 2*(n+1)+1 = 2*n+1+2 by omega, show 2*(n+1) = 2*n+2 by omega,
        pow_add (x-y), pow_add (2:ℝ)]
      apply (mul_le_mul_of_nonneg_right ih (sq_nonneg _)).trans
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by norm_num;exact he) (by positivity)
  exact main 26

private theorem all_bound (x y : ℝ) :
    |x-y|^53 ≤ 2^52 * |x^53-y^53| := by
  rcases le_total y x with h|h
  · exact root_bound _ _ h
  · rw [abs_sub_comm,abs_sub_comm (x^53)]
    exact root_bound _ _ h

theorem ht_prod (x : R) : (∏ w : InfinitePlace K, w (x:K)) = (ht x:ℝ) := by
  have he := InfinitePlace.prod_eq_abs_norm (x:K)
  simp only [IsTotallyReal.mult_eq,pow_one,← Algebra.coe_norm_int] at he
  rw [he]
  unfold ht
  norm_cast
  rw [← Int.natCast_natAbs,Int.cast_natCast]

theorem ht_bound (x y : R) : ht (x-y)^53 ≤ 2^1352 * ht (x^53-y^53) := by
  have hc : Fintype.card (InfinitePlace K) = 26 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces,IsTotallyReal.nrComplexPlaces_eq_zero,add_zero,
      ← IsTotallyReal.finrank,degree]
  have hb (w : InfinitePlace K) :
      w ((↑(x-y):K)) ^ 53 ≤ (2:ℝ)^52 * w ((↑(x^53-y^53):K)) := by
    have hr := IsTotallyReal.isReal w
    rw [←norm_embedding_of_isReal hr, ←norm_embedding_of_isReal hr]
    change |embedding_of_isReal hr ((x:K)-(y:K))|^53 ≤
      2^52 * |embedding_of_isReal hr ((x:K)^53-(y:K)^53)|
    rw [map_sub,map_sub,map_pow,map_pow]
    exact all_bound _ _
  have h :
      (∏ w : InfinitePlace K, w ((↑(x-y):K)) ^ 53) ≤
      ∏ w : InfinitePlace K, ((2:ℝ)^52*w ((↑(x^53-y^53):K))) :=
    Finset.prod_le_prod₀ (fun i _ => pow_nonneg (apply_nonneg _ _) _) (fun i _ => hb i)
  rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hc,
      ← pow_mul, ht_prod, ht_prod] at h
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact h

set_option maxRecDepth 4096 in
theorem ht_descend {q d a x y : R} (hn : q ≠ 0)
    (hl : lam^27 ∣ q) (ha : a=1 ∨ a=5) (he : lam*d=a*q^2)
    (hd : Associated d (x^53-y^53)) : ht (x-y) < ht q := by
  have hp : 0 < ht q := Int.natAbs_pos.mpr (mt Algebra.norm_eq_zero_iff.mp hn)
  have hq : 53^27 ≤ ht q := by
    have htq := ht_dvd hl
    rw [ht_pow,ht_lam] at htq
    exact Nat.le_of_dvd hp htq
  have h1 : ht a ≤ 5^26 := by
    rcases ha with rfl|rfl
    · simp [ht]
    · have h5 := Ideal.absNorm_span_natCast (S:=R) 5
      rw [Ideal.absNorm_span_singleton,RingOfIntegers.rank,degree,Nat.cast_ofNat] at h5
      exact h5.le
  have h2 : ht (x^53-y^53) ≤ 5^26 * ht q^2 := by
    have h := congrArg ht he
    rw [ht_mul,ht_lam,ht_mul,ht_pow] at h
    rw [←ht_assoc hd]
    exact le_trans (show ht d ≤ ht a * ht q ^ 2 by omega) (Nat.mul_le_mul_right _ h1)
  by_contra! h
  have h3 := (Nat.pow_le_pow_left h 53).trans ((ht_bound x y).trans (Nat.mul_le_mul_left _ h2))
  have h4 : 2^1352*5^26 < ht q^51 :=
    lt_of_lt_of_le (by decide +kernel : 2^1352*5^26 < ((53:ℕ)^27)^51) (Nat.pow_le_pow_left hq _)
  rw [show ht q^53=ht q^51*ht q^2 by ring,←mul_assoc] at h3
  exact h4.not_ge (Nat.le_of_mul_le_mul_right h3 (by positivity))

end F553Real
end
end
