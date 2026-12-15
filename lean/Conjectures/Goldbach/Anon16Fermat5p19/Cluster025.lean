import Conjectures.Goldbach.Anon16Fermat5p19.Cluster024
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.NumberTheory.NumberField.Units.Basic

section
namespace Fermat519.UnitCert
open NumberField Fermat519.C19

theorem not_small {F : Type*} [Field F] [Fintype F] (x : F) (hx : x^19=2)
    (hne : x ≠ 3) (hf : (5:F)=0) : 19 ∣ Fintype.card F - 1 := by
  have h3 : (3:F) ≠ 0 := by
    intro h
    have : (1:F) = 0 := by linear_combination 2*h-hf
    exact one_ne_zero this
  have ht : (3:F)^19=2 := by linear_combination 232452293*hf
  have ho : orderOf (x/3)=19 := by
    letI : Fact (Nat.Prime 19) := ⟨by decide⟩
    apply orderOf_eq_prime
    · rw [div_pow,hx,←ht]
      exact div_self (pow_ne_zero _ h3)
    · exact fun he => hne ((div_eq_one_iff_eq h3).mp he)
  have hx' : x ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 19 ≠ 0)] at hx
    exact pow_ne_zero 19 h3 (ht.trans hx.symm)
  rw [←ho,orderOf_dvd_iff_pow_eq_one]
  exact FiniteField.pow_card_sub_one_eq_one _ (div_ne_zero hx' h3)


theorem five_power_lower (d : ℕ) (hp : 0 < d) (h : 19 ∣ 5^d-1) : 9 ≤ d := by
  by_contra! hd
  have h0 : ∀ i : Fin 9, 0 < i.val → ¬ 19 ∣ 5^i.val-1 := by decide
  exact h0 ⟨d,hd⟩ hp h


def piA {R : Type*} [CommRing R] (b : R) := 1+b^2
def piFive {R : Type*} [CommRing R] (b : R) :=
  -3*b^18 + 3*b^17 - 2*b^16 - b^14 + 2*b^13 + b^12 - 2*b^11 + b^10 - 2*b^9 + 4*b^8 - 6*b^7 + 3*b^6 + 6*b^5 - 8*b^4 + 4*b^3 - 5*b^2 + 4*b + 3
def piC {R : Type*} [CommRing R] (b : R) :=
  5*b^18 + 3*b^17 + 13*b^16 + 10*b^15 + 17*b^14 + 12*b^13 + 14*b^12 + 8*b^11 + 5*b^10 - 6*b^8 - 8*b^7 - 17*b^6 - 14*b^5 - 23*b^4 - 14*b^3 - 22*b^2 - 6*b - 11
def epsilon {R : Type*} [CommRing R] (b : R) := 5*piFive b

set_option maxHeartbeats 2000000 in
theorem five_split {R : Type*} [CommRing R] {b : R} (he : b^19=2) :
    piA b * piFive b * piC b = 5 := by
  unfold piA piFive piC
  linear_combination (-15*b^19 + 6*b^18 - 55*b^17 + 9*b^16 - 92*b^15 + 5*b^14 - 94*b^13 + 5*b^12 - 46*b^11 + b^10 + 38*b^9 - 32*b^8 + 128*b^7 - 54*b^6 + 157*b^5 - 7*b^4 + 103*b^3 + 34*b^2 + 31*b + 19)*he

variable {R : Type*} [CommRing R] {b : R}

theorem gap_piA (hb : Prime b) (he : b^19=2) : Gap b 14 (piA b) := by
  unfold piA 
  refine ⟨b^10 + b + 1,1+b*(-b^18 - b^9 - 1),?_,tail_not_dvd hb _⟩
  linear_combination (b^29 + b^20 + b^11 + b^10 + b) * he

theorem gap_piFive (hb : Prime b) (he : b^19=2) : Gap b 8 (piFive b) := by
  unfold piFive 
  refine ⟨b^7 + b^6 + b^5 + b^3 + b + 1,1+b*(b^18 - b^17 - b^15 - b^13 - 2*b^12 - b^11 - 2*b^10 - 5*b^8 - b^7 + 2*b^6 - 5*b^5 + b^4 - 3*b^3 + b^2 + b - 3),?_,tail_not_dvd hb _⟩
  linear_combination (-b^17 + b^16 + b^14 + b^12 + 2*b^11 + b^10 + 2*b^9 + 5*b^7 + b^6 - 2*b^5 + 5*b^4 - b^3 + 3*b^2 - b - 1) * he

theorem bez_piFive (b : R) : ∃ u v w : R, 1=u*piFive b+v*(b-3)+w*5 := by
  refine ⟨4,12*b^17 + 24*b^16 + 80*b^15 + 240*b^14 + 724*b^13 + 2164*b^12 + 6488*b^11 + 19472*b^10 + 58412*b^9 + 175244*b^8 + 525716*b^7 + 1577172*b^6 + 4731504*b^5 + 14194488*b^4 + 42583496*b^3 + 127750472*b^2 + 383251436*b + 1149754292,689852573,?_⟩
  unfold piFive
  ring

theorem gap_piC (hb : Prime b) (he : b^19=2) : Gap b 8 (piC b) := by
  unfold piC 
  refine ⟨b^8 + b^7 + b^5 + b^3 + b^2 + 1,1+b*(b^18 + 6*b^17 + 4*b^16 + 8*b^15 + 5*b^14 + 6*b^13 + 3*b^12 - b^10 - 5*b^9 - 6*b^8 - 9*b^7 - 9*b^6 - 12*b^5 - 8*b^4 - 12*b^3 - 3*b^2 - 6*b + 5),?_,tail_not_dvd hb _⟩
  linear_combination (-b^17 - 6*b^16 - 4*b^15 - 8*b^14 - 5*b^13 - 6*b^12 - 3*b^11 + b^9 + 5*b^8 + 6*b^7 + 9*b^6 + 9*b^5 + 12*b^4 + 8*b^3 + 12*b^2 + 3*b + 6) * he

theorem bez_piC (b : R) : ∃ u v w : R, 1=u*piC b+v*(b-3)+w*5 := by
  refine ⟨1,-5*b^17 - 18*b^16 - 67*b^15 - 211*b^14 - 650*b^13 - 1962*b^12 - 5900*b^11 - 17708*b^10 - 53129*b^9 - 159387*b^8 - 478155*b^7 - 1434457*b^6 - 4303354*b^5 - 12910048*b^4 - 38730121*b^3 - 116190349*b^2 - 348571025*b - 1045713069,-627427839,?_⟩
  unfold piC
  ring

theorem gap_epsilon (hb : Prime b) (he : b^19=2) : Gap b 8 (epsilon b) := by
  unfold epsilon piFive
  refine ⟨b^7 + b^6 + b^5 + b^3 + b + 1,1+b*(7*b^18 - 5*b^17 - 3*b^15 + 4*b^14 + b^13 - 6*b^12 + b^11 - 6*b^10 + 8*b^9 - 17*b^8 + 5*b^7 + 14*b^6 - 21*b^5 + 9*b^4 - 13*b^3 + 9*b^2 + 7*b - 15),?_,tail_not_dvd hb _⟩
  linear_combination (-7*b^17 + 5*b^16 + 3*b^14 - 4*b^13 - b^12 + 6*b^11 - b^10 + 6*b^9 - 8*b^8 + 17*b^7 - 5*b^6 - 14*b^5 + 21*b^4 - 9*b^3 + 13*b^2 - 9*b - 7) * he

theorem five_nonunit {K : Type*} [Field K] [NumberField K] {b z : 𝓞 K} {r : ℕ}
    (hd : Module.finrank ℚ K = 19) (he : b^19=2)
    (hr : r = 8 ∨ r = 14) (hg : Gap b r z) : ¬ IsUnit z := by
  rintro ⟨u,rfl⟩
  have hp := prime_root hd he
  rcases unit_square_or_gap hd he u with ⟨v,hv⟩ | ⟨s,hq⟩
  · exact hg.no_square hp he (by omega) (v:𝓞 K)
     (by rw [hv,Units.val_pow_eq_pow_val])
  · have := hq.2.1
    have := hq.2.2.1
    have := hg.unique hq.1 hp he (by omega) (by omega)
    omega

end Fermat519.UnitCert
end

section
namespace Fermat519.UnitCert
open NumberField Fermat519.C19
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

private theorem lower (he : b^19=2) (z : 𝓞 K) (hn : ¬ IsUnit z) (hd : z ∣ 5)
    (hw : ∃ u v w : 𝓞 K, 1=u*z+v*(b-3)+w*5) :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ Ideal.span {z} ≤ P ∧ 5^9 ∣ P.absNorm := by
  classical
  obtain ⟨P,hP,hPi⟩ := Ideal.exists_le_maximal (Ideal.span {z})
    (mt Ideal.span_singleton_eq_top.mp hn)
  have hzP : z ∈ P := (Ideal.span_singleton_le_iff_mem P).mp hPi
  have hp5 : (5:𝓞 K) ∈ P := Ideal.mem_of_dvd P hd hzP
  have hnP : P ≠ ⊥ := fun h => (by norm_num : (5:𝓞 K) ≠ 0)
    (Ideal.mem_bot.mp (h ▸ hp5))
  letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  letI : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hnP
  letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have h5 : (5 : 𝓞 K ⧸ P)=0 := by
    rw [←map_ofNat (Ideal.Quotient.mk P) 5]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp5
  letI : CharP (𝓞 K ⧸ P) 5 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr (by simpa using h5)
  have hx : (Ideal.Quotient.mk P b)^19 = 2 := by rw [← map_pow,he,map_ofNat]
  have hne : Ideal.Quotient.mk P b ≠ 3 := by
    intro h
    have hh : b-3 ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_sub,h,map_ofNat,sub_self])
    obtain ⟨u,v,w,hw⟩ := hw
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one,hw]
    exact P.add_mem (P.add_mem (P.mul_mem_left u hzP) (P.mul_mem_left v hh)) (P.mul_mem_left w hp5)
  have h19 := not_small (Ideal.Quotient.mk P b) hx hne h5
  have hq : P.absNorm = Fintype.card (𝓞 K ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨d,_,hd⟩ := FiniteField.card (𝓞 K ⧸ P) 5
  rw [hd] at h19
  refine ⟨P,hP,hPi,?_⟩
  rw [hq,hd]
  exact pow_dvd_pow _ (five_power_lower d d.pos h19)

private theorem equal_ideal {I P : Ideal (𝓞 K)} (h : I ≤ P)
    (hl : 5^9 ∣ P.absNorm) (he : I.absNorm = 5^9) : I = P := by
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr h
  rw [hJ,map_mul] at he
  have hq : P.absNorm = 5^9 := Nat.dvd_antisymm (by rw [←he];exact dvd_mul_right _ _) hl
  rw [hq] at he
  have ht : J.absNorm = 1 := by omega
  rw [hJ,Ideal.absNorm_eq_one_iff.mp ht,Ideal.mul_top]

private theorem norm_pack {a b c : ℕ} (ha : a ≠ 1) (hb : 5^9 ∣ b) (hc : 5^9 ∣ c)
    (h : a*b*c = 5^19) : a = 5 ∧ b = 5^9 ∧ c = 5^9 := by
  obtain ⟨x,rfl⟩ := hb
  obtain ⟨y,rfl⟩ := hc
  have ha' : a * (x*y) = 5 := by
    apply Nat.mul_left_cancel (by decide : 0 < 5^18)
    rw [show (5:ℕ)^18*5 = 5^19 by decide, ← h]
    ring
  have had : a ∣ 5 := ⟨x*y,ha'.symm⟩
  have ae := ((show Nat.Prime 5 by decide).eq_one_or_self_of_dvd a had).resolve_left ha
  subst a
  have he : x*y = 1 := by omega
  have xx : x = 1 := Nat.eq_one_of_dvd_one ⟨y,he.symm⟩
  subst x
  simp at he
  subst y
  simp

theorem norm_and_prime_five (hd : Module.finrank ℚ K = 19) (he : b^19=2) :
    ((Algebra.norm ℤ (piA b)).natAbs=5 ∧
    (Algebra.norm ℤ (piFive b)).natAbs=5^9 ∧
    (Algebra.norm ℤ (piC b)).natAbs=5^9) ∧
    (Prime (piA b) ∧ Prime (piFive b) ∧ Prime (piC b)) := by
  have hp := prime_root hd he
  have ha : ¬ IsUnit (piA b) := five_nonunit hd he (Or.inr rfl) (gap_piA hp he)
  have hb : ¬ IsUnit (piFive b) := five_nonunit hd he (Or.inl rfl) (gap_piFive hp he)
  have hc : ¬ IsUnit (piC b) := five_nonunit hd he (Or.inl rfl) (gap_piC hp he)
  obtain ⟨P,hP,hBP,hPN⟩ := lower he (piFive b) hb
    (by rw [←five_split he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (bez_piFive b)
  obtain ⟨Q,hQ,hCQ,hQN⟩ := lower he (piC b) hc
    (by rw [←five_split he]; exact dvd_mul_left _ _) (bez_piC b)
  have ha' : (Ideal.span {piA b}).absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp
    (mt Ideal.span_singleton_eq_top.mp ha)
  have hb' := hPN.trans (Ideal.absNorm_dvd_absNorm_of_le hBP)
  have hc' := hQN.trans (Ideal.absNorm_dvd_absNorm_of_le hCQ)
  have htotal : (Ideal.span {piA b}).absNorm * (Ideal.span {piFive b}).absNorm *
      (Ideal.span {piC b}).absNorm = 5^19 := by
    rw [←map_mul,←map_mul,Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton,five_split he,Ideal.absNorm_span_singleton]
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd,Int.natAbs_pow, show (5:ℤ).natAbs=5 by decide] using
      congrArg Int.natAbs (Algebra.norm_natCast ℤ (S := 𝓞 K) 5)
  obtain ⟨nA,nB,nC⟩ := norm_pack ha' hb' hc' htotal
  refine ⟨by simpa only [Ideal.absNorm_span_singleton] using And.intro nA (And.intro nB nC),?_,?_,?_⟩
  · apply Ideal.prime_of_irreducible_absNorm_span
    rw [nA]; exact (by decide : Nat.Prime 5).prime.irreducible
  · have hne : piFive b ≠ 0 := by intro h; simp [h] at nB
    apply (Ideal.span_singleton_prime hne).mp
    rw [equal_ideal hBP hPN nB]
    exact hP.isPrime
  · have hne : piC b ≠ 0 := by intro h; simp [h] at nC
    apply (Ideal.span_singleton_prime hne).mp
    rw [equal_ideal hCQ hQN nC]
    exact hQ.isPrime

end Fermat519.UnitCert
end

section
/- Adapted from our verified (5,5,11) Part016, in turn based on (5,5,7) Part045. -/
namespace Fermat519.RealNine
open IsDedekindDomain FractionalIdeal NumberField
open scoped nonZeroDivisors

section
variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]



theorem principal_value (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-count K v (spanSingleton R⁰ x)) := by
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective R x
  have ha : a ≠ 0 := by
    intro h
    exact hx (by rw [← he, h, map_zero, zero_div])
  have hi : spanSingleton R⁰ x ≠ 0 := spanSingleton_ne_zero_iff.mpr hx
  have hfac : spanSingleton R⁰ x = spanSingleton R⁰ ((algebraMap R K) b)⁻¹ *
      (↑(Ideal.span {a}) : FractionalIdeal R⁰ K) := by
    rw [← he, div_eq_mul_inv, mul_comm, map_mul, coeIdeal_span_singleton]
  rw [count_well_defined K v hi hfac, ← he, Valuation.map_div, v.valuation_of_algebraMap,
    v.valuation_of_algebraMap, v.intValuation_if_neg ha, v.intValuation_if_neg
    (nonZeroDivisors.ne_zero hb), ← WithZero.exp_sub, WithZero.exp_inj]
  omega

theorem even_count (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0)
    (h : ∃ z : K, v.valuation K x = v.valuation K z ^ 2) :
    (2 : ℤ) ∣ count K v (spanSingleton R⁰ x) := by
  obtain ⟨z, hz⟩ := h
  have hz0 : z ≠ 0 := by
    intro h0
    exact ((v.valuation K).ne_zero_iff.mpr hx) (by simpa [h0] using hz)
  rw [principal_value v hx, principal_value v hz0, pow_two, ← WithZero.exp_add,
    WithZero.exp_inj] at hz
  exact ⟨count K v (spanSingleton R⁰ z), by omega⟩

theorem ideal_square {I : FractionalIdeal R⁰ K} (hi : I ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, (2 : ℤ) ∣ count K v I) :
    ∃ J : FractionalIdeal R⁰ K, J ^ 2 = I := by
  classical
  have hf := Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors I)
  refine ⟨∏ v ∈ hf.toFinset, (v.asIdeal : FractionalIdeal R⁰ K) ^ (count K v I / 2), ?_⟩
  refine Eq.trans ?_ (finprod_heightOneSpectrum_factorization' K hi)
  rw [finprod_eq_finsetProd_of_mulSupport_subset _ (s := hf.toFinset), ← Finset.prod_pow]
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [← zpow_natCast, ← zpow_mul]
    exact congrArg ((v.asIdeal : FractionalIdeal R⁰ K) ^ ·) (Int.ediv_mul_cancel (h v))
  · intro v hv
    exact hf.mem_toFinset.mpr (fun he => hv (by simp only [he, zpow_zero]))

theorem unit_square [IsPrincipalIdealRing R] {x : K} (hx : x ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, ∃ z : K, v.valuation K x = v.valuation K z ^ 2) :
    ∃ u : Rˣ, ∃ y : K, x = algebraMap R K (u : R) * y ^ 2 := by
  obtain ⟨J, hJ⟩ := ideal_square (spanSingleton_ne_zero_iff.mpr hx)
    (fun v => even_count v hx (h v))
  obtain ⟨y, hy⟩ := (FractionalIdeal.isPrincipal_iff J).mp inferInstance
  rw [hy, ← map_pow, spanSingleton_eq_spanSingleton] at hJ
  obtain ⟨u, hu⟩ := hJ
  exact ⟨u, y, by rw [← hu, Units.smul_def, Algebra.smul_def]⟩

end

end Fermat519.RealNine
end
