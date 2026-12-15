import Conjectures.Goldbach.Anon16Fermat5p17.BField

section
/- The class number argument follows the structure of Anon16Fermat5p11,
Parts 081, 086 and 091, with the octic polynomial and new Bézout certificates. -/
noncomputable section
namespace F517Real

private def poly {F : Type*} [CommRing F] (t : F) : F := t^8-17*t^7+119*t^6-442*t^5+935*t^4-1122*t^3+714*t^2-204*t+17

private theorem prime_test : ∀ q : Fin 49, q.val.Prime → q.val ≠ 17 →
    ∀ a : Fin q.val, poly (a.val : ZMod q.val) ≠ 0 := by decide +kernel

private theorem cases_test : ∀ q : Fin 49, IsPrimePow q.val → ¬q.val.Prime →
    q.val ≠ 16 → q.val=4 ∨ q.val=8 ∨ q.val=9 ∨ q.val=25 ∨ q.val=27 ∨ q.val=32 := by
  decide +kernel

set_option maxHeartbeats 3500000 in
theorem tiny {F : Type*} [Field F] [Fintype F] (t : F)
    (h : t^8-17*t^7+119*t^6-442*t^5+935*t^4-1122*t^3+714*t^2-204*t+17=0) (he : Fintype.card F < 49) :
    Fintype.card F = 16 ∨ Fintype.card F = 17 := by
  by_cases h16 : Fintype.card F = 16
  · exact Or.inl h16
  by_cases h17 : Fintype.card F = 17
  · exact Or.inr h17
  exfalso
  by_cases hpr : (Fintype.card F).Prime
  · let q := Fintype.card F
    let : NeZero q := ⟨hpr.ne_zero⟩
    let e := ZMod.ringEquivOfPrime F hpr rfl
    obtain ⟨a, rfl⟩ := e.surjective t
    have ht := prime_test ⟨q,he⟩ hpr h17 ⟨a.val,ZMod.val_lt a⟩
    change poly (a.val:ZMod q) ≠ 0 at ht
    rw [ZMod.natCast_zmod_val] at ht
    apply ht
    apply e.injective
    simpa only [poly,map_add,map_mul,map_pow,map_sub,map_ofNat,map_zero] using h
  have hc := Nat.cast_card_eq_zero F
  have hp := FiniteField.pow_card t
  have hm := cases_test ⟨_,he⟩ (FiniteField.isPrimePow_card F) hpr h16
  dsimp only at hm
  apply one_ne_zero (α:=F)
  generalize hcard : Fintype.card F = n at *
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at hc
    linear_combination (t^3+2*t^2+t+1)*h + (-t^7-t^6+2*t^5-t^4+2*t^3+t^2+1)*hp +
      (4*t^10-22*t^9+55*t^8-39*t^7-106*t^6+259*t^5-259*t^4+200*t^3-136*t^2+47*t-4)*hc
  · norm_num at hc
    linear_combination (4*t^7+t^6+4*t^5-2*t^4-t^3-t^2+3*t+1)*h + (4*t^7+3*t^6+t^5-t^4+t^3-t^2-3*t-1)*hp +
      (-t^15+8*t^14-58*t^13+215*t^12-476*t^11+693*t^10-782*t^9+774*t^8-601*t^7+406*t^6-406*t^5+372*t^4-151*t^3-11*t^2+19*t-2)*hc
  · norm_num at hc
    linear_combination (-4*t^8+4*t^7+2*t^6+t^5+t^4+4*t^3+3*t-1)*h + (4*t^7+2*t^5+3*t^4+3*t^3+2*t^2-3*t+3)*hp +
      (-8*t^15+60*t^14-246*t^13+587*t^12-828*t^11+652*t^10-267*t^9+163*t^8-374*t^7+599*t^6-657*t^5+567*t^4-370*t^3+147*t^2-28*t+2)*hc
  · norm_num at hc
    linear_combination (-10*t^24-9*t^23+12*t^22+4*t^21-8*t^20+7*t^19-11*t^18-5*t^17+2*t^16-9*t^15+12*t^14-6*t^13+5*t^12-6*t^11-3*t^10-9*t^9+7*t^8-6*t^7+12*t^6-8*t^5-t^4-6*t^3-4*t^2-12*t+3)*h + (10*t^7-11*t^6+t^4-5*t^3+5*t^2-3*t+9)*hp +
      (-6*t^31+41*t^30-126*t^29+161*t^28+75*t^27-453*t^26+382*t^25+242*t^24-800*t^23+874*t^22-488*t^21-143*t^20+719*t^19-1077*t^18+1155*t^17-972*t^16+719*t^15-554*t^14+579*t^13-801*t^12+1025*t^11-1130*t^10+1081*t^9-813*t^8+498*t^7-391*t^6+491*t^5-585*t^4+449*t^3-181*t^2+33*t-2)*hc
  · norm_num at hc
    linear_combination (6*t^26-t^25-6*t^24-6*t^22-6*t^21-2*t^20-7*t^19+8*t^18-3*t^17-10*t^16-13*t^15+5*t^14-4*t^13+2*t^12-12*t^11-13*t^10-4*t^9-8*t^8+5*t^7+5*t^6+11*t^5+11*t^4-5*t^3-11*t^2-3*t+8)*h + (-6*t^7-5*t^6+4*t^5-4*t^4-13*t^3+5*t^2+8*t-9)*hp +
      (4*t^33-27*t^32+99*t^31-197*t^30+182*t^29+30*t^28-250*t^27+261*t^26-83*t^25-169*t^24+411*t^23-570*t^22+507*t^21-279*t^20+280*t^19-558*t^18+694*t^17-601*t^16+450*t^15-162*t^14-217*t^13+429*t^12-450*t^11+353*t^10-168*t^9-49*t^8+212*t^7-122*t^6-14*t^5-156*t^4+332*t^3-227*t^2+62*t-5)*hc
  · norm_num at hc
    linear_combination (16*t^31-7*t^30+9*t^29+t^28+9*t^27+9*t^26-7*t^25-7*t^24-7*t^23+7*t^21+5*t^20+16*t^19-2*t^18+8*t^17+4*t^16+3*t^15-9*t^14-13*t^13-13*t^12-t^11+7*t^10+15*t^9-t^8-4*t^7+5*t^6+7*t^5+12*t^4-10*t^3-12*t^2+8*t-15)*h + (16*t^7-9*t^6+16*t^5-7*t^4-13*t^3-12*t^2-2*t-4)*hp +
      (-t^39+9*t^38-64*t^37+252*t^36-597*t^35+891*t^34-880*t^33+632*t^32-335*t^31+17*t^30+250*t^29-278*t^28+144*t^27-52*t^26-81*t^25+291*t^24-500*t^23+650*t^22-593*t^21+376*t^20-230*t^19+199*t^18-154*t^17+110*t^16-155*t^15+181*t^14-243*t^13+329*t^12-158*t^11-125*t^10+242*t^9-330*t^8+387*t^7-59*t^6-566*t^5+916*t^4-776*t^3+392*t^2-100*t+8)*hc

end F517Real
end
end

section
noncomputable section
namespace F517Real
open Polynomial NumberField Module
open scoped NumberField Real nonZeroDivisors

private theorem eq_of_absNorm {P J : Ideal R} (h : J ≤ P)
    (hn : Ideal.absNorm P = Ideal.absNorm J) (hp : Ideal.absNorm P ≠ 0) : P = J := by
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr h
  rw [hA,map_mul] at hn
  have he : A = ⊤ := Ideal.absNorm_eq_one_iff.mp <|
    mul_left_cancel₀ hp (hn.symm.trans (mul_one _).symm)
  rw [hA,he,Ideal.mul_top]

private theorem sigma_exists : ∃ σ : R ≃ₐ[ℤ] R, σ lam = lam^3-6*lam^2+9*lam := by
  have h : eval₂ (algebraMap ℚ K) (L^3-6*L^2+9*L) f=0 := by
    conv => lhs; arg 3; rw [f_rat]
    simp only [eval₂_pow,eval₂_sub,eval₂_add,eval₂_mul,eval₂_X,eval₂_ofNat]
    linear_combination (L^16-31*L^15+434*L^14-3628*L^13+20175*L^12-78705*L^11+221355*L^10-454195*L^9+680390*L^8-737276*L^7+566618*L^6-298870*L^5+102752*L^4-21204*L^3+2280*L^2-96*L+1)*L_eq
  let g := (AdjoinRoot.lift _ _ h).toRatAlgHom
  let σ := AlgEquiv.ofBijective g g.bijective
  refine ⟨(RingOfIntegers.mapRingEquiv σ.toRingEquiv).toIntAlgEquiv,?_⟩
  apply Subtype.ext
  exact AdjoinRoot.lift_root h


set_option maxHeartbeats 1000000 in
private theorem two_factors : ∃ a b : R, a*b = -2 ∧ Ideal.absNorm (Ideal.span {a}) = 16 ∧
    Ideal.absNorm (Ideal.span {b}) = 16 := by
  let a := lam^7-15*lam^6+90*lam^5-274*lam^4+442*lam^3-357*lam^2+119*lam-7
  let b := 3-a
  have he : a*b = -2 := by
    unfold b a
    linear_combination (-lam^6+13*lam^5-65*lam^4+154*lam^3-170*lam^2+71*lam-4)*lam_eq
  obtain ⟨σ,hs⟩ := sigma_exists
  have ha : σ a=b := by
    unfold b a
    simp only [map_pow,map_add,map_sub,map_mul,map_ofNat,hs]
    linear_combination (lam^13-25*lam^12+275*lam^11-1751*lam^10+7144*lam^9-19532*lam^8+36366*lam^7-45942*lam^6+38532*lam^5-20539*lam^4+6441*lam^3-1026*lam^2+58*lam-1)*lam_eq
  have hm (x : R) : Ideal.absNorm (Ideal.span {σ x}) = Ideal.absNorm (Ideal.span {x}) := by
    rw [Ideal.absNorm_span_singleton,Ideal.absNorm_span_singleton,Algebra.norm_eq_of_algEquiv]
  have h1 : Ideal.absNorm (Ideal.span {a}) = 16 := by
    apply Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0)
    dsimp only
    rw [sq]
    have ha' := hm a
    rw [ha] at ha'
    have h2 : Ideal.absNorm (Ideal.span {a}) * Ideal.absNorm (Ideal.span {b}) = 2^8 := by
      rw [←map_mul,Ideal.span_singleton_mul_span_singleton,he,Ideal.span_singleton_neg]
      simpa only [Nat.cast_ofNat,RingOfIntegers.rank,degree] using
        Ideal.absNorm_span_natCast (S:=R) 2
    rw [ha'] at h2
    exact h2
  exact ⟨a,b,he,h1,by rw [←ha,hm,h1]⟩

theorem small_ideal {I : (Ideal R)⁰} (h : (I:Ideal R).IsPrime)
    (hn : Ideal.absNorm (I:Ideal R) < 49) : (I:Ideal R).IsPrincipal := by
  let P : Ideal R := I
  let hM := h.isMaximal (nonZeroDivisors.coe_ne_zero I)
  let _ := Ideal.Quotient.field P
  have hcard := Ideal.absNorm_eq_natCard P
  let _ : Finite (R ⧸ P) :=
    Nat.finite_of_card_ne_zero (by rw [← hcard]; exact Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
  let _ := Fintype.ofFinite (R ⧸ P)
  rw [Nat.card_eq_fintype_card] at hcard
  have hi : Ideal.absNorm P = 16 ∨ Ideal.absNorm P = 17 := by
    rw [hcard]
    apply tiny (Ideal.Quotient.mk P lam) _ (hcard ▸ hn)
    simpa only [map_add,map_mul,map_pow,map_sub,map_ofNat,map_one,map_zero] using
       congrArg (Ideal.Quotient.mk P) lam_eq
  have hm := Ideal.absNorm_mem P
  have hp := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  change P.IsPrincipal
  rcases hi with hi|hi
  · rw [hi] at hm
    have htwo : (2:R) ∈ P := h.mem_of_pow_mem (n:=4) (by norm_num;exact hm)
    obtain ⟨a,b,he,ha,hb⟩ := two_factors
    have hd : a*b ∈ P := by rw [he];exact P.neg_mem htwo
    rcases h.mem_or_mem hd with hd|hd
    · exact ⟨a,eq_of_absNorm ((Ideal.span_singleton_le_iff_mem _).mpr hd) (hi.trans ha.symm) hp⟩
    · exact ⟨b,eq_of_absNorm ((Ideal.span_singleton_le_iff_mem _).mpr hd) (hi.trans hb.symm) hp⟩
  · rw [hi] at hm
    have hlam : lam ∈ P := h.mem_of_pow_mem (n:=8)
      (P.mem_of_dvd lam_ramified.symm.dvd (by simpa using hm))
    exact ⟨lam,eq_of_absNorm ((Ideal.span_singleton_le_iff_mem _).mpr hlam) (hi.trans lam_norm.symm) hp⟩

private theorem f_deriv :
    aeval lam (derivative fZ) = 8*lam^7-119*lam^6+714*lam^5-2210*lam^4+3740*lam^3-3366*lam^2+1428*lam-204 := by
  norm_num [fZ,derivative_pow,derivative_mul,derivative_ofNat,map_ofNat]
  ring

theorem different : lam^7 ∈ differentIdeal ℤ R := by
  have had : Algebra.adjoin ℚ ({algebraMap R K lam} : Set K) = ⊤ :=
    AdjoinRoot.adjoinRoot_eq_top (f := f)
  have h := aeval_derivative_mem_differentIdeal ℤ ℚ K lam had
  have h₁ : aeval lam (derivative fZ) ∈ differentIdeal ℤ R := by
    have he : aeval lam fZ = 0 := by
      simp only [fZ,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X]
      exact lam_eq
    obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd lam.isIntegral he
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ h
  rw [f_deriv] at h₁
  have h₂ : lam^7 = (286*lam^7-3874*lam^6+20696*lam^5-55390*lam^4+77904*lam^3-55044*lam^2+16731*lam-1430) *
      (8*lam^7-119*lam^6+714*lam^5-2210*lam^4+3740*lam^3-3366*lam^2+1428*lam-204) := by
    linear_combination (-2288*lam^6+26130*lam^5-114296*lam^4+240242*lam^3-248688*lam^2+114972*lam-17160)*lam_eq
  rw [h₂]
  exact Ideal.mul_mem_left _ _ h₁

theorem discr_bound : (NumberField.discr K).natAbs ≤ 17^7 := by
  have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr different)
  rw [← Ideal.span_singleton_pow,map_pow,lam_norm] at h
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow ℚ ℤ K R,
    NumberField.discr_rat, Int.natAbs_one, one_pow, mul_one]
  exact Nat.le_of_dvd (by decide) h

theorem pid :
    IsPrincipalIdealRing R := by
  have hd := discr_bound
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hm
  have hd' : |(NumberField.discr K:ℝ)| ≤ 17^7 := by
    have hc : |NumberField.discr K| ≤ 17^7 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hd
    exact_mod_cast hc
  have hs : √|(NumberField.discr K:ℝ)| ≤ 20300 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hd'.trans (by norm_num)⟩
  apply small_ideal hI
  suffices (Ideal.absNorm (I:Ideal R):ℝ) < 49 by exact_mod_cast this
  rw [degree,IsTotallyReal.nrComplexPlaces_eq_zero] at hm
  norm_num [Nat.factorial] at hm
  linarith

end F517Real
end
end

section
noncomputable section
namespace F517Real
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

theorem ht_lam : ht lam=17 := by
  unfold ht
  rw [← Ideal.absNorm_span_singleton]
  exact lam_norm

set_option maxHeartbeats 1500000 in
private theorem root_bound (x y : ℝ) (hxy : y ≤ x) :
    |x-y|^17 ≤ 2^16 * |x^17-y^17| := by
  have hx : 0 ≤ x-y := sub_nonneg.mpr hxy
  rw [abs_of_nonneg hx]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have he : 2^16*(x^17-y^17) - (x-y)^17 =
    136*(x-y)^15*(x+y)^2 +
    2380*(x-y)^13*(x+y)^4 +
    12376*(x-y)^11*(x+y)^6 +
    24310*(x-y)^9*(x+y)^8 +
    19448*(x-y)^7*(x+y)^10 +
    6188*(x-y)^5*(x+y)^12 +
    680*(x-y)^3*(x+y)^14 +
    17*(x-y)*(x+y)^16 := by ring
  rw [←sub_nonneg,he]
  positivity

private theorem all_bound (x y : ℝ) :
    |x-y|^17 ≤ 2^16 * |x^17-y^17| := by
  rcases le_total y x with h|h
  · exact root_bound _ _ h
  · rw [abs_sub_comm,abs_sub_comm (x^17)]
    exact root_bound _ _ h

theorem ht_prod (x : R) : (∏ w : InfinitePlace K, w (x:K)) = (ht x:ℝ) := by
  have he := InfinitePlace.prod_eq_abs_norm (x:K)
  simp only [IsTotallyReal.mult_eq,pow_one,← Algebra.coe_norm_int] at he
  rw [he]
  unfold ht
  norm_cast
  rw [← Int.natCast_natAbs,Int.cast_natCast]

theorem ht_bound (x y : R) : ht (x-y)^17 ≤ 2^128 * ht (x^17-y^17) := by
  have hc : Fintype.card (InfinitePlace K) = 8 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces,IsTotallyReal.nrComplexPlaces_eq_zero,add_zero,
      ← IsTotallyReal.finrank,degree]
  have hb (w : InfinitePlace K) :
      w ((↑(x-y):K)) ^ 17 ≤ (2:ℝ)^16 * w ((↑(x^17-y^17):K)) := by
    have hr := IsTotallyReal.isReal w
    rw [←norm_embedding_of_isReal hr, ←norm_embedding_of_isReal hr]
    change |embedding_of_isReal hr ((x:K)-(y:K))|^17 ≤
      2^16 * |embedding_of_isReal hr ((x:K)^17-(y:K)^17)|
    rw [map_sub,map_sub,map_pow,map_pow]
    exact all_bound _ _
  have h :
      (∏ w : InfinitePlace K, w ((↑(x-y):K)) ^ 17) ≤
      ∏ w : InfinitePlace K, ((2:ℝ)^16*w ((↑(x^17-y^17):K))) :=
    Finset.prod_le_prod₀ (fun i _ => pow_nonneg (apply_nonneg _ _) _) (fun i _ => hb i)
  rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hc,
      ← pow_mul, ht_prod, ht_prod] at h
  exact_mod_cast h

theorem ht_descend {q d a x y : R} (hn : q ≠ 0)
    (hl : lam^9 ∣ q) (ha : a=1 ∨ a=5) (he : lam*d=a*q^2)
    (hd : Associated d (x^17-y^17)) : ht (x-y) < ht q := by
  have hp : 0 < ht q := Int.natAbs_pos.mpr (mt Algebra.norm_eq_zero_iff.mp hn)
  have hq : 17^9 ≤ ht q := by
    have htq := ht_dvd hl
    rw [ht_pow,ht_lam] at htq
    exact Nat.le_of_dvd hp htq
  have h1 : ht a ≤ 5^8 := by
    rcases ha with rfl|rfl
    · simp [ht]
    · have h5 := Ideal.absNorm_span_natCast (S:=R) 5
      rw [Ideal.absNorm_span_singleton,RingOfIntegers.rank,degree,Nat.cast_ofNat] at h5
      exact h5.le
  have h2 : ht (x^17-y^17) ≤ 5^8 * ht q^2 := by
    have h := congrArg ht he
    rw [ht_mul,ht_lam,ht_mul,ht_pow] at h
    rw [←ht_assoc hd]
    exact le_trans (show ht d ≤ ht a * ht q ^ 2 by omega) (Nat.mul_le_mul_right _ h1)
  by_contra! h
  have h3 := (Nat.pow_le_pow_left h 17).trans ((ht_bound x y).trans (Nat.mul_le_mul_left _ h2))
  have h4 : 2^128*5^8 < ht q^15 :=
    lt_of_lt_of_le (by decide : 2^128*5^8 < ((17:ℕ)^9)^15) (Nat.pow_le_pow_left hq _)
  rw [show ht q^17=ht q^15*ht q^2 by ring,←mul_assoc] at h3
  exact h4.not_ge (Nat.le_of_mul_le_mul_right h3 (by positivity))

end F517Real
end
end
