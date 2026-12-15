import Conjectures.Goldbach.Anon16Fermat5p13.A028
import Conjectures.Goldbach.Anon16Fermat5p13.A055

/- Adapted from Anon16Fermat5p11.Part063 by bangbangcow. -/
noncomputable section
namespace F513Good
open F513SinglePrime NumberField IsDedekindDomain
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ}

theorem norm_uniformizer (hd : Module.finrank ℚ K = 13) {t : 𝓞 K}
    (h : Associated (t^13) (p:𝓞 K)) : (Algebra.norm ℤ t).natAbs = p := by
  have hnorm := h.map (Algebra.norm ℤ)
  rw [map_pow,Algebra.norm_natCast,RingOfIntegers.rank,hd] at hnorm
  have ha := Int.associated_iff_natAbs.mp hnorm
  rw [Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast] at ha
  exact Nat.pow_left_injective (by decide : 13 ≠ 0) ha

def witness_uniformizer (hd : Module.finrank ℚ K = 13) (hp : p.Prime)
    {t : 𝓞 K} (h : Associated (t^13) (p:𝓞 K)) : Witness K p where
  prime := hp
  t := t
  norm := norm_uniformizer hd h
  support := fun P hm hP => hm.isPrime.mem_of_pow_mem 13 (P.mem_of_dvd h.symm.dvd hP)

set_option maxHeartbeats 1800000 in
theorem uniformizer_thirteen {R : Type*} [CommRing R] [IsDomain R] {b : R} (h : b^13 = 2) :
    Associated ((b^8 - b^3 - 1)^13) (13:R) := by
  let t := b^8 - b^3 - 1
  have h2 : t^2 = -2*b^11 - 2*b^8 + b^6 + 4*b^3 + 1 := by
    unfold t
    linear_combination (b^3)*h
  have h4 : t^4 = b^12 - 20*b^11 + 16*b^9 - 4*b^8 + 34*b^6 - 8*b^4 + 16*b^3 - 40*b + 1 := by
    rw [show t^4 = t^(2*2) by rfl,pow_mul,h2]
    linear_combination (4*b^9 + 8*b^6 - 4*b^4 + 4*b^3 - 20*b)*h
  have h8 : t^8 = 3334*b^12 - 166*b^11 - 1904*b^10 + 2240*b^9 + 120*b^8 - 4272*b^7 + 644*b^6 + 1288*b^5 - 4272*b^4 + 32*b^3 + 4480*b^2 - 1904*b - 671 := by
    rw [show t^8 = t^(4*2) by rfl,pow_mul,h4]
    linear_combination (b^11 - 40*b^10 + 400*b^9 + 32*b^8 - 648*b^7 + 160*b^6 + 324*b^5 - 1488*b^4 + 1440*b^2 - 912*b - 336)*h
  have h12 : t^12 = 121759*b^12 + 247522*b^11 - 492332*b^10 - 1760*b^9 + 568116*b^8 - 284720*b^7 - 181962*b^6 + 744872*b^5 - 79200*b^4 - 570448*b^3 + 568032*b^2 + 101992*b - 984671 := by
    rw [show t^12 = t^(8+4) by rfl,pow_add,h8,h4]
    linear_combination (3334*b^11 - 66846*b^10 + 1416*b^9 + 93664*b^8 - 60672*b^7 - 36472*b^6 + 242896*b^5 - 24276*b^4 - 190272*b^3 + 243696*b^2 + 38528*b - 492000)*h
  have h13 : t^13 = -199199*b^12 - 1386086*b^11 + 1345084*b^10 + 285714*b^9 - 2297659*b^8 + 607438*b^7 + 1247454*b^6 - 2297568*b^5 - 26312*b^4 + 2691351*b^3 - 1380990*b^2 - 960960*b + 3459079 := by
    rw [show t^13 = t^(12+1) by rfl,pow_succ,h12]
    unfold t
    linear_combination (121759*b^7 + 247522*b^6 - 492332*b^5 - 1760*b^4 + 568116*b^3 - 406479*b^2 - 429484*b + 1237204)*h
  change Associated (t^13) (13:R)
  rw [h13]
  apply associated_of_dvd_dvd
  · exact ⟨-799340*b^12 - 1892396*b^11 + 233056*b^10 + 2134371*b^9 + 524639*b^8 - 2589728*b^7 - 961557*b^6 + 2579832*b^5 + 1501672*b^4 - 2072949*b^3 - 2606088*b^2 + 1824342*b + 3530083, by linear_combination -(159227728660*b^11 + 1484917374044*b^10 + 1501419635352*b^9 - 3522014437669*b^8 - 1453522715047*b^7 + 6588703309110*b^6 + 2414493780309*b^5 - 7801232870197*b^4 - 1157573162031*b^3 + 7821396641721*b^2 - 1459137270669*b - 6105417986772)*h⟩
  · exact ⟨-15323*b^12 - 106622*b^11 + 103468*b^10 + 21978*b^9 - 176743*b^8 + 46726*b^7 + 95958*b^6 - 176736*b^5 - 2024*b^4 + 207027*b^3 - 106230*b^2 - 73920*b + 266083, by ring⟩
end F513Good
