import Conjectures.Goldbach.Anon16Fermat5p11.Part028
import Conjectures.Goldbach.Anon16Fermat5p11.Part055

noncomputable section
namespace F511Good
open F511SinglePrime NumberField IsDedekindDomain
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ}

theorem norm_uniformizer (hd : Module.finrank ℚ K = 11) {t : 𝓞 K}
    (h : Associated (t^11) (p:𝓞 K)) : (Algebra.norm ℤ t).natAbs = p := by
  have hnorm := h.map (Algebra.norm ℤ)
  rw [map_pow,Algebra.norm_natCast,RingOfIntegers.rank,hd] at hnorm
  have ha := Int.associated_iff_natAbs.mp hnorm
  rw [Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast] at ha
  exact Nat.pow_left_injective (by decide : 11 ≠ 0) ha

def witness_uniformizer (hd : Module.finrank ℚ K = 11) (hp : p.Prime)
    {t : 𝓞 K} (h : Associated (t^11) (p:𝓞 K)) : Witness K p where
  prime := hp
  t := t
  norm := norm_uniformizer hd h
  support := fun P hm hP => hm.isPrime.mem_of_pow_mem 11 (P.mem_of_dvd h.symm.dvd hP)

set_option maxHeartbeats 1800000 in
theorem uniformizer_eleven {R : Type*} [CommRing R] [IsDomain R] {b : R} (h : b^11 = 2) :
    Associated ((1+b+b^4+b^8)^11) (11:R) := by
  let t := 1+b+b^4+b^8
  have h2 : t^2 = 2*b^9 + 3*b^8 + 4*b^5 + 2*b^4 + b^2 + 6*b + 1 := by
    unfold t
    linear_combination (b^5 + 2*b)*h
  have h4 : t^4 = 46*b^10 + 56*b^9 + 10*b^8 + 16*b^7 + 76*b^6 + 50*b^5 + 5*b^4 + 44*b^3 + 102*b^2 + 36*b + 9 := by
    rw [show t^4 = t^(2*2) by rfl,pow_mul,h2]
    linear_combination (4*b^7 + 12*b^6 + 9*b^5 + 16*b^3 + 32*b^2 + 12*b + 4)*h
  have h8 : t^8 = 11568*b^10 + 16412*b^9 + 31565*b^8 + 24512*b^7 + 13108*b^6 + 28004*b^5 + 40526*b^4 + 23808*b^3 + 19212*b^2 + 44224*b + 46833 := by
    rw [show t^8 = t^(4*2) by rfl,pow_mul,h4]
    linear_combination (2116*b^9 + 5152*b^8 + 4056*b^7 + 2592*b^6 + 8884*b^5 + 13432*b^4 + 7836*b^3 + 8040*b^2 + 21788*b + 23376)*h
  have h10 : t^10 = 425921*b^10 + 674764*b^9 + 554800*b^8 + 390684*b^7 + 661710*b^6 + 858186*b^5 + 588300*b^4 + 551536*b^3 + 979685*b^2 + 1009102*b + 641081 := by
    rw [show t^10 = t^(8+2) by rfl,pow_add,h8,h2]
    linear_combination (23136*b^8 + 67528*b^7 + 112366*b^6 + 143719*b^5 + 146024*b^4 + 184116*b^3 + 324148*b^2 + 341940*b + 297124)*h
  have h11 : t^11 = 2742080*b^10 + 3096852*b^9 + 2174865*b^8 + 2455772*b^7 + 3849109*b^6 + 3565188*b^5 + 2562285*b^4 + 3706483*b^3 + 5054687*b^2 + 3936383*b + 3377363 := by
    rw [show t^11 = t^(10+1) by rfl,pow_succ,h10]
    unfold t
    linear_combination (425921*b^7 + 674764*b^6 + 554800*b^5 + 390684*b^4 + 1087631*b^3 + 1532950*b^2 + 1143100*b + 1368141)*h
  change Associated (t^11) (11:R)
  rw [h11]
  apply associated_of_dvd_dvd
  · exact ⟨-66578*b^10 - 36374*b^9 + 42666*b^8 + 77520*b^7 + 23010*b^6 - 69829*b^5 - 87950*b^4 + 4026*b^3 + 99726*b^2 + 85737*b - 36001, by linear_combination -(-182562202240*b^9 - 305922630376*b^8 - 140449471338*b^7 + 102087401306*b^6 + 50363788200*b^5 - 224215214278*b^4 - 353046799666*b^3 - 246165392561*b^2 - 73925623574*b + 60794222687)*h⟩
  · exact ⟨249280*b^10 + 281532*b^9 + 197715*b^8 + 223252*b^7 + 349919*b^6 + 324108*b^5 + 232935*b^4 + 336953*b^3 + 459517*b^2 + 357853*b + 307033, by ring⟩
end F511Good
