import Conjectures.Goldbach.Anon16Fermat5p31.Part7Support

namespace Fermat531.C31
open NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]
private theorem tail_not_dvd {R : Type*} [CommRing R] {b : R} (hp : Prime b) (x : R) : ¬ b ∣ 1+b*x := by
  intro h
  apply hp.not_isUnit
  exact isUnit_of_dvd_one (by simpa only [add_sub_cancel_right] using dvd_sub h (dvd_mul_right b x))

theorem unit_support {c : 𝓞 K} (hu : IsUnit c) : Supported (c:K) := by
  refine ⟨by simpa using hu.ne_zero, fun w _ => ?_,?_⟩
  · have hm : c ∉ w.asIdeal := fun h => w.isPrime.ne_top (w.asIdeal.eq_top_of_isUnit_mem h hu)
    rw [RingOfIntegers.coe_eq_algebraMap,w.valuation_eq_one_iff_notMem.mpr hm]
    exact IsSquare.one
  rw [← Algebra.coe_norm_int]
  rcases Int.isUnit_iff.mp (hu.map (Algebra.norm ℤ)) with h|h
  · rw [h, Int.cast_one]
    exact Or.inl IsSquare.one
  · rw [h,Int.cast_neg,Int.cast_one,neg_neg]
    exact Or.inr IsSquare.one

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis0 (b : 𝓞 K) (hp : Prime b) (hb : b^31=2) : BasisRow b 0 := by
  let z := (b - 1 : 𝓞 K)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^30 + b^29 + b^28 + b^27 + b^26 + b^25 + b^24 + b^23 + b^22 + b^21 + b^20 + b^19 + b^18 + b^17 + b^16 + b^15 + b^14 + b^13 + b^12 + b^11 + b^10 + b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1,?_⟩
    unfold z
    linear_combination (1) * hb
  refine ⟨z,unit_support hz,fun h => hp.not_isUnit (isUnit_of_dvd_unit h hz),
    1,1+b*(-b^29),?_,tail_not_dvd hp _⟩
  unfold z
  linear_combination (1) * hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis1 (b : 𝓞 K) (hp : Prime b) (hb : b^31=2) : BasisRow b 1 := by
  let z := (b^30 - b^29 + b^28 - b^27 - b^24 + b^23 - b^22 + b^21 + b^18 - b^17 + b^16 - b^15 + b^14 - b^12 + b^11 - 2*b^10 + b^9 - b^8 + b^6 - b^5 + 2*b^4 - b^3 + b^2 - 1 : 𝓞 K)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^30 + b^29 + b^28 + b^27 + b^26 + b^25 + b^24 + b^23 + b^22 + b^21 + b^20 + b^19 + b^18 + b^17 - b^15 - b^14 - b^13 - b^12 - b^11 - b^10 - b^9 - b^8 - b^7 - b^6 - b^5 - b^4 - b^3 - b^2 + 1,?_⟩
    unfold z
    linear_combination (b^29 + b^27 - b^23 - b^21 + b^17 - b^14 + b^10 + b^8 - b^4 - b^2 + 1) * hb
  refine ⟨z,unit_support hz,fun h => hp.not_isUnit (isUnit_of_dvd_unit h hz),
    b + 1,1+b*(-b^30 - b^28 - b^27 + b^26 - b^25 + b^24 - b^23 - b^20 + b^19 - b^18 + b^17 + b^14 - b^13 + b^12 - b^11 + b^10 - b^8 + b^7 - 2*b^6 + b^5 - b^4 + b^2 - b + 2),?_,tail_not_dvd hp _⟩
  unfold z
  linear_combination (b^3 + b + 1) * hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis2 (b : 𝓞 K) (hp : Prime b) (hb : b^31=2) : BasisRow b 2 := by
  let z := (b^28 + b^27 + b^24 + b^23 + b^20 + b^19 - b^13 - b^12 - b^9 - b^8 - b^5 - b^4 + 1 : 𝓞 K)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-b^30 + 2*b^29 - 2*b^28 + 3*b^27 - 3*b^26 + 3*b^25 - 2*b^24 + b^23 - b^21 + b^20 - 2*b^19 + 2*b^18 - 3*b^17 + 3*b^16 - 3*b^15 + 3*b^14 - 2*b^13 + 2*b^12 - b^10 + 3*b^9 - 4*b^8 + 4*b^7 - 4*b^6 + 3*b^5 - 3*b^4 + 2*b^3 - 2*b^2 + 1,?_⟩
    unfold z
    linear_combination (-b^27 + b^26 + b^24 - b^23 + b^22 + b^21 + b^17 - b^16 + b^15 - 2*b^14 + b^13 - b^12 - b^10 - b^9 + 2*b^8 - 2*b^7 + b^6 - b^5 + 2*b^4 - b^3 + b^2) * hb
  refine ⟨z,unit_support hz,fun h => hp.not_isUnit (isUnit_of_dvd_unit h hz),
    b^2 + 1,1+b*(-b^30 - b^29 - b^27 + b^22 + b^21 + b^18 + b^17 + b^14 + b^13 - b^7 - b^6 - b^3 - b^2),?_,tail_not_dvd hp _⟩
  unfold z
  linear_combination (b^5 + b^4 + b^2) * hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis3 (b : 𝓞 K) (hp : Prime b) (hb : b^31=2) : BasisRow b 3 := by
  let z := (-2*b^30 + 3*b^29 - 3*b^28 + 3*b^27 - b^26 + 2*b^24 - b^23 - b^22 + 4*b^21 - 6*b^20 + 5*b^19 - 4*b^18 + b^17 - 2*b^15 + 2*b^14 - 3*b^12 + 6*b^11 - 4*b^10 + 2*b^9 + 2*b^8 - 3*b^7 + 4*b^6 - 4*b^5 + b^4 + 2*b^3 - 6*b^2 + 4*b - 1 : 𝓞 K)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨2*b^30 + 5*b^29 + 3*b^28 + 4*b^27 + 6*b^26 + 3*b^25 + 4*b^24 + 4*b^23 + b^22 + 3*b^21 + 2*b^20 - b^19 + b^18 - b^17 - 3*b^16 - b^15 - 5*b^14 - 6*b^13 - 4*b^12 - 8*b^11 - 6*b^10 - 4*b^9 - 7*b^8 - 3*b^7 - 2*b^6 - 4*b^5 + b^4 - 2*b^2 + 4*b + 3,?_⟩
    unfold z
    linear_combination (-4*b^29 - 4*b^28 + 3*b^27 - 8*b^26 + 4*b^25 + 4*b^24 - 4*b^23 + 17*b^22 + 2*b^20 + 23*b^19 - 14*b^18 + 11*b^17 + 9*b^16 - 22*b^15 + 12*b^14 - 7*b^13 - 17*b^12 + 11*b^11 - 18*b^10 - b^9 + 7*b^8 - 18*b^7 + 13*b^6 + 2*b^5 - 11*b^4 + 13*b^3 - 4*b + 2) * hb
  refine ⟨z,unit_support hz,fun h => hp.not_isUnit (isUnit_of_dvd_unit h hz),
    b^2 + 1,1+b*(-2*b^30 + 2*b^29 - 2*b^28 + b^26 - 4*b^25 + 2*b^24 - b^23 - 2*b^22 + 3*b^21 - 3*b^20 + 3*b^19 - b^18 + 2*b^16 - b^15 - b^14 + 4*b^13 - 6*b^12 + 5*b^11 - 4*b^10 + b^9 - 2*b^7 + 2*b^6 - 3*b^4 + 6*b^3 - 4*b^2 + 2*b + 2),?_,tail_not_dvd hp _⟩
  unfold z
  linear_combination (2*b^7 - 2*b^6 + 2*b^5 - b^3 + 4*b^2 - 2*b + 1) * hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis4 (b : 𝓞 K) (hp : Prime b) (hb : b^31=2) : BasisRow b 4 := by
  let z := (-3*b^30 - b^29 - 3*b^28 - 2*b^27 - b^26 - 2*b^25 + 2*b^24 + 3*b^22 + 2*b^21 + 2*b^20 + 4*b^19 + 2*b^17 - 2*b^16 - b^15 - 2*b^14 - 5*b^13 - b^12 - 5*b^11 - b^9 + b^8 + 4*b^7 + b^6 + 6*b^5 + 2*b^4 + 4*b^3 + 2*b^2 - 2*b + 1 : 𝓞 K)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨2*b^30 + b^29 - 11*b^28 + 5*b^27 - 3*b^26 - 10*b^25 + 7*b^24 - 7*b^23 - 7*b^22 + 7*b^21 - 11*b^20 - 4*b^19 + 6*b^18 - 14*b^17 + b^16 + 3*b^15 - 16*b^14 + 5*b^13 - 2*b^12 - 15*b^11 + 8*b^10 - 7*b^9 - 13*b^8 + 10*b^7 - 13*b^6 - 8*b^5 + 10*b^4 - 18*b^3 - 2*b^2 + 6*b - 21,?_⟩
    unfold z
    linear_combination (-6*b^29 - 5*b^28 + 26*b^27 - 11*b^26 + 33*b^25 + 35*b^24 + b^23 + 69*b^22 + 4*b^21 + 26*b^20 + 41*b^19 - 8*b^18 + 23*b^17 - 3*b^16 - 3*b^15 - 5*b^14 + 16*b^13 - 12*b^12 + 17*b^11 + 54*b^10 - 16*b^9 + 89*b^8 + 33*b^7 + 19*b^6 + 93*b^5 - 12*b^4 + 43*b^3 + 28*b^2 - 24*b + 11) * hb
  refine ⟨z,unit_support hz,fun h => hp.not_isUnit (isUnit_of_dvd_unit h hz),
    b^4 + b^3 + 1,1+b*(-b^30 + b^28 + 3*b^26 + b^24 + b^23 - b^22 - 3*b^20 - b^19 - 3*b^18 - 2*b^17 - b^16 - 2*b^15 + 2*b^14 + 3*b^12 + 2*b^11 + 2*b^10 + 4*b^9 + 2*b^7 - 2*b^6 - b^5 - 2*b^4 - 5*b^3 - b^2 - 5*b),?_,tail_not_dvd hp _⟩
  unfold z
  linear_combination (b^9 - b^7 - 3*b^5 - b^3 - b^2 + b) * hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis5 (b : 𝓞 K) (hp : Prime b) (hb : b^31=2) : BasisRow b 5 := by
  let z := (-b^29 - b^28 - 2*b^27 - b^26 + b^24 + 2*b^23 + 2*b^22 + b^21 - 2*b^18 - 2*b^17 - 3*b^16 + 4*b^13 + 2*b^12 + 3*b^11 - b^10 - 3*b^8 - 2*b^7 - 4*b^6 + 4*b^3 + 2*b^2 + 4*b - 1 : 𝓞 K)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-28*b^30 - 27*b^29 - 32*b^28 - 31*b^27 - 30*b^26 - 34*b^25 - 32*b^24 - 32*b^23 - 35*b^22 - 31*b^21 - 33*b^20 - 36*b^19 - 32*b^18 - 36*b^17 - 38*b^16 - 36*b^15 - 42*b^14 - 42*b^13 - 40*b^12 - 47*b^11 - 45*b^10 - 44*b^9 - 49*b^8 - 44*b^7 - 46*b^6 - 50*b^5 - 44*b^4 - 48*b^3 - 52*b^2 - 48*b - 55,?_⟩
    unfold z
    linear_combination (28*b^28 + 55*b^27 + 115*b^26 + 145*b^25 + 152*b^24 + 130*b^23 + 74*b^22 + 20*b^21 - 12*b^20 - 21*b^19 - 22*b^18 + 31*b^17 + 81*b^16 + 178*b^15 + 184*b^14 + 199*b^13 + 100*b^12 + 51*b^11 - 39*b^10 - 8*b^9 - 25*b^8 + 57*b^7 + 107*b^6 + 215*b^5 + 222*b^4 + 238*b^3 + 125*b^2 + 86*b - 27) * hb
  refine ⟨z,unit_support hz,fun h => hp.not_isUnit (isUnit_of_dvd_unit h hz),
    b^5 + b^4 + 1,1+b*(b^30 - b^29 - b^28 - 2*b^27 - b^26 - 2*b^25 - b^24 - b^23 + 2*b^22 + b^21 + 2*b^20 - b^19 - b^17 - b^16 - 2*b^15 - b^14 + b^12 + 2*b^11 + 2*b^10 + b^9 - 2*b^6 - 2*b^5 - 3*b^4 + 4*b + 2),?_,tail_not_dvd hp _⟩
  unfold z
  linear_combination (-b^11 + b^10 + b^9 + 2*b^8 + b^7 + 2*b^6 + b^5 + b^4 - 2*b^3 - b^2 - 2*b + 1) * hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis6 (b : 𝓞 K) (hp : Prime b) (hb : b^31=2) : BasisRow b 6 := by
  let z := (-2*b^30 - 5*b^29 - 6*b^28 + 2*b^27 - 3*b^26 + 8*b^25 + b^24 + 6*b^23 + 4*b^22 - 3*b^21 + b^20 - 11*b^19 - 3*b^18 - 4*b^17 - b^16 + 8*b^15 + 11*b^13 + 4*b^11 - 3*b^10 - 10*b^9 - 2*b^8 - 12*b^7 + 6*b^6 + 6*b^4 + 10*b^3 + 10*b - 7 : 𝓞 K)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-45*b^30 + 35*b^29 + 68*b^28 - 14*b^27 - 56*b^26 + 18*b^25 + 67*b^24 + 14*b^23 - 38*b^22 - 15*b^21 + 40*b^20 + 55*b^19 - b^18 - 54*b^17 + 3*b^16 + 90*b^15 + 36*b^14 - 75*b^13 - 28*b^12 + 94*b^11 + 61*b^10 - 56*b^9 - 46*b^8 + 52*b^7 + 74*b^6 + 6*b^5 - 54*b^4 - 22*b^3 + 78*b^2 + 84*b - 51,?_⟩
    unfold z
    linear_combination (90*b^29 + 155*b^28 - 41*b^27 - 612*b^26 - 21*b^25 - b^24 + 115*b^23 - 232*b^22 - 206*b^21 + 437*b^20 + 176*b^19 + 150*b^18 - 506*b^17 - 427*b^16 + 199*b^15 - 97*b^14 - 144*b^13 - 551*b^12 + 352*b^11 + 463*b^10 + 9*b^9 - 70*b^8 - 410*b^7 + 258*b^6 - 351*b^5 - 346*b^4 - 212*b^3 - 147*b^2 + 549*b - 178) * hb
  refine ⟨z,unit_support hz,fun h => hp.not_isUnit (isUnit_of_dvd_unit h hz),
    b^5 + 1,1+b*(5*b^30 + 2*b^28 - 2*b^27 - 5*b^26 - b^25 - 6*b^24 + 3*b^23 - b^22 + 3*b^21 + 5*b^20 + 5*b^18 - 4*b^17 - 2*b^16 - 5*b^15 - 6*b^14 + 2*b^13 - 3*b^12 + 8*b^11 + b^10 + 6*b^9 + 4*b^8 - 3*b^7 + b^6 - 11*b^5 - 3*b^4 - 4*b^3 - b^2 + 8*b),?_,tail_not_dvd hp _⟩
  unfold z
  linear_combination (-5*b^13 - 2*b^11 + 2*b^10 + 5*b^9 + b^8 + 6*b^7 - 3*b^6 + b^5 - 3*b^4 - 5*b^3 - 5*b + 4) * hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis7 (b : 𝓞 K) (hp : Prime b) (hb : b^31=2) : BasisRow b 7 := by
  let z := (10*b^30 - 4*b^28 + 12*b^27 + 16*b^26 + 4*b^25 - 11*b^24 + 10*b^23 + 23*b^22 + 12*b^21 - 17*b^20 + 2*b^19 + 26*b^18 + 23*b^17 - 14*b^16 - 5*b^15 + 20*b^14 + 28*b^13 - 6*b^12 - 6*b^11 + 14*b^10 + 28*b^9 + 4*b^8 - 6*b^7 + 4*b^6 + 24*b^5 + 19*b^4 + 4*b^3 - 4*b^2 + 8*b + 27 : 𝓞 K)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-8*b^30 - 12*b^29 + 2*b^28 + 26*b^27 + 2*b^26 - 13*b^25 - 34*b^24 + 15*b^23 + 9*b^22 + 38*b^21 - 18*b^20 - 28*b^19 - 4*b^18 + 9*b^17 + 25*b^16 - 9*b^15 - 14*b^14 - 24*b^13 + 47*b^12 + 2*b^11 + 4*b^10 - 38*b^9 - 27*b^8 + 30*b^7 + 36*b^6 + 16*b^5 - 43*b^4 - 12*b^3 - 22*b^2 + 60*b - 7,?_⟩
    unfold z
    linear_combination (-80*b^29 - 120*b^28 + 52*b^27 + 212*b^26 - 260*b^25 - 434*b^24 + 36*b^23 + 702*b^22 - 120*b^21 - 926*b^20 - 356*b^19 + 753*b^18 + 1028*b^17 - 1084*b^16 - 1187*b^15 + 70*b^14 + 1731*b^13 - 119*b^12 - 1052*b^11 - 1247*b^10 + 909*b^9 + 1075*b^8 - 194*b^7 - 1109*b^6 - 510*b^5 + 531*b^4 + 384*b^3 + 43*b^2 - 782*b + 95) * hb
  refine ⟨z,unit_support hz,fun h => hp.not_isUnit (isUnit_of_dvd_unit h hz),
    b^2 + 1,1+b*(-3*b^30 + 10*b^29 + 14*b^28 - 3*b^27 - 3*b^26 + 7*b^25 + 14*b^24 + 2*b^23 - 3*b^22 + 2*b^21 + 12*b^20 + 9*b^19 + 2*b^18 - 3*b^17 + 4*b^16 + 13*b^15 + 10*b^14 - 4*b^12 + 12*b^11 + 16*b^10 + 4*b^9 - 11*b^8 + 10*b^7 + 23*b^6 + 12*b^5 - 17*b^4 + 2*b^3 + 26*b^2 + 23*b - 14),?_,tail_not_dvd hp _⟩
  unfold z
  linear_combination (3*b^15 - 10*b^14 - 14*b^13 + 3*b^12 + 3*b^11 - 7*b^10 - 14*b^9 - 2*b^8 + 3*b^7 - 2*b^6 - 12*b^5 - 9*b^4 - 2*b^3 + 3*b^2 - 4*b - 13) * hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis8 (b : 𝓞 K) (hp : Prime b) (hb : b^31=2) : BasisRow b 8 := by
  let z := (-b^30 - b^29 - b^28 - b^27 - b^26 - b^25 - b^24 - b^23 - b^22 - b^21 - b^20 - b^19 - b^18 - b^17 - b^16 - 1 : 𝓞 K)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-b^30 + b^29 + b^28 - b^27 - b^26 + b^25 + b^24 - b^23 - b^22 + b^21 + b^20 - b^19 - b^18 + b^17 + b^16 - 2*b^15 + 2*b^13 - 2*b^11 + 2*b^9 - 2*b^7 + 2*b^5 - 2*b^3 + 2*b - 1,?_⟩
    unfold z
    linear_combination (b^29 - b^27 + b^25 - b^23 + b^21 - b^19 + b^17 - b^15 + b^13 - b^11 + b^9 - b^7 + b^5 - b^3 + b) * hb
  refine ⟨z,unit_support hz,fun h => hp.not_isUnit (isUnit_of_dvd_unit h hz),
    b^8 + 1,1+b*(-b^30 - b^29 - b^21 - b^13 - b^12 - b^11 - b^10 - b^9 - b^8 - b^7 - b^6 - b^5 - b^4 - b^3 - b^2 - b - 1),?_,tail_not_dvd hp _⟩
  unfold z
  linear_combination (b^17 + b^16 + b^8 + 1) * hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis9 (b : 𝓞 K) (hp : Prime b) (hb : b^31=2) : BasisRow b 9 := by
  let z := (-b^29 - b^27 - b^25 - b^23 - b^21 - b^19 + b^14 + b^12 + b^10 + b^8 + b^6 + b^4 - 1 : 𝓞 K)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^25 + b^24 + b^23 - b^21 - b^20 - b^19 - b^12 + b^10 + 2*b^9 + 2*b^8 - b^6 - 2*b^5 - b^4 - 1,?_⟩
    unfold z
    linear_combination (-b^23 - b^22 - 2*b^21 - b^20 - b^19 + b^11 + 2*b^10 + 2*b^9 + 2*b^8 - b^5) * hb
  refine ⟨z,unit_support hz,fun h => hp.not_isUnit (isUnit_of_dvd_unit h hz),
    b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + 1,1+b*(-b^30 - b^24 - b^23 - 2*b^22 - 2*b^21 - 3*b^20 - 2*b^19 - 3*b^18 - 2*b^17 - 2*b^16 - b^15 - b^14 - b^13 - b^11 - b^9 - b^7 - b^5 - b^3 - b),?_,tail_not_dvd hp _⟩
  unfold z
  linear_combination (b^19 + b^13 + b^12 + 2*b^11 + 2*b^10 + 3*b^9 + 2*b^8 + 3*b^7 + 2*b^6 + 2*b^5 + b^4 + b^3 + b^2 + 1) * hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis10 (b : 𝓞 K) (hp : Prime b) (hb : b^31=2) : BasisRow b 10 := by
  let z := (-24*b^30 + 7*b^29 - 15*b^28 - 9*b^27 + 2*b^26 - 26*b^25 + 12*b^24 - 26*b^23 + 2*b^22 - 9*b^21 - 20*b^20 + 8*b^19 - 30*b^18 + 12*b^17 - 26*b^16 - 6*b^15 - b^14 - 32*b^13 + 15*b^12 - 36*b^11 + 7*b^10 - 16*b^9 - 21*b^8 + 6*b^7 - 39*b^6 + 18*b^5 - 38*b^4 - 2*b^3 - 8*b^2 - 36*b + 17 : 𝓞 K)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-156*b^30 - 179*b^29 - 188*b^28 - 197*b^27 - 191*b^26 - 180*b^25 - 162*b^24 - 134*b^23 - 104*b^22 - 61*b^21 - 22*b^20 + 32*b^19 + 73*b^18 + 124*b^17 + 165*b^16 + 208*b^15 + 241*b^14 + 262*b^13 + 280*b^12 + 276*b^11 + 273*b^10 + 246*b^9 + 219*b^8 + 166*b^7 + 117*b^6 + 54*b^5 - 10*b^4 - 78*b^3 - 150*b^2 - 208*b - 275,?_⟩
    unfold z
    linear_combination (3744*b^29 + 3204*b^28 + 5599*b^27 + 7501*b^26 + 7324*b^25 + 11328*b^24 + 9672*b^23 + 12903*b^22 + 12434*b^21 + 12380*b^20 + 14408*b^19 + 11309*b^18 + 13762*b^17 + 9732*b^16 + 10391*b^15 + 8760*b^14 + 4999*b^13 + 6827*b^12 + 714*b^11 + 2649*b^10 - 1707*b^9 - 3028*b^8 - 2462*b^7 - 6481*b^6 - 2578*b^5 - 7352*b^4 - 3144*b^3 - 3569*b^2 - 3182*b + 2338) * hb
  refine ⟨z,unit_support hz,fun h => hp.not_isUnit (isUnit_of_dvd_unit h hz),
    b^7 + b^6 + b^5 + b^4 + b^3 + 1,1+b*(-5*b^30 - 10*b^29 + 4*b^28 - 15*b^27 + 6*b^26 - 13*b^25 - 3*b^24 - b^23 - 17*b^22 + 6*b^21 - 20*b^20 + b^19 - 10*b^18 - 12*b^17 + b^16 - 21*b^15 + 8*b^14 - 20*b^13 - 2*b^12 - 4*b^11 - 18*b^10 + 8*b^9 - 24*b^8 + 7*b^7 - 15*b^6 - 9*b^5 + 2*b^4 - 26*b^3 + 12*b^2 - 26*b + 2),?_,tail_not_dvd hp _⟩
  unfold z
  linear_combination (5*b^21 + 10*b^20 - 4*b^19 + 15*b^18 - 6*b^17 + 13*b^16 + 3*b^15 + b^14 + 17*b^13 - 6*b^12 + 20*b^11 - b^10 + 10*b^9 + 12*b^8 - b^7 + 21*b^6 - 8*b^5 + 20*b^4 + 2*b^3 + 4*b^2 + 18*b - 8) * hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis11 (b : 𝓞 K) (hp : Prime b) (hb : b^31=2) : BasisRow b 11 := by
  let z := (-2*b^30 - b^29 - b^28 - b^27 - b^26 - 3*b^25 + b^24 - 3*b^23 + b^22 - 4*b^21 + 4*b^20 - 4*b^19 + 4*b^18 - 4*b^17 + 7*b^16 - 4*b^15 + 7*b^14 - 4*b^13 + 9*b^12 - 4*b^11 + 9*b^10 - 4*b^9 + 9*b^8 - 4*b^7 + 7*b^6 - 4*b^5 + 7*b^4 - 4*b^3 + 3*b^2 - 4*b + 3 : 𝓞 K)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨3*b^30 - 14*b^29 - 28*b^28 - 36*b^27 - 38*b^26 - 33*b^25 - 23*b^24 - 11*b^23 + 3*b^22 + 16*b^21 + 25*b^20 + 32*b^19 + 35*b^18 + 34*b^17 + 30*b^16 + 20*b^15 + 6*b^14 - 10*b^13 - 28*b^12 - 44*b^11 - 54*b^10 - 56*b^9 - 46*b^8 - 26*b^7 + 30*b^5 + 56*b^4 + 72*b^3 + 75*b^2 + 62*b + 37,?_⟩
    unfold z
    linear_combination (-6*b^29 + 25*b^28 + 67*b^27 + 111*b^26 + 151*b^25 + 173*b^24 + 226*b^23 + 213*b^22 + 224*b^21 + 168*b^20 + 174*b^19 + 61*b^18 + 25*b^17 - 108*b^16 - 132*b^15 - 280*b^14 - 290*b^13 - 396*b^12 - 331*b^11 - 386*b^10 - 269*b^9 - 280*b^8 - 139*b^7 - 148*b^6 - 34*b^5 - 58*b^4 + 23*b^3 - 44*b^2 - 19*b - 55) * hb
  refine ⟨z,unit_support hz,fun h => hp.not_isUnit (isUnit_of_dvd_unit h hz),
    b^11 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1,1+b*(-2*b^30 - 2*b^28 + 2*b^27 - 3*b^26 + b^25 - 3*b^24 + 2*b^23 - 4*b^22 + b^21 - 5*b^20 + b^19 - 6*b^18 + b^17 - 6*b^16 - 6*b^14 - 5*b^12 + b^11 - 4*b^10 - 3*b^8 + b^7 - 2*b^6 - b^5 - b^4 - b^3 - b^2 - 3*b + 1),?_,tail_not_dvd hp _⟩
  unfold z
  linear_combination (2*b^23 + 2*b^21 - 2*b^20 + 3*b^19 - b^18 + 3*b^17 - 2*b^16 + 4*b^15 - b^14 + 5*b^13 - b^12 + 6*b^11 - b^10 + 6*b^9 + 6*b^7 + 5*b^5 - b^4 + 4*b^3 + 3*b - 1) * hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis12 (b : 𝓞 K) (hp : Prime b) (hb : b^31=2) : BasisRow b 12 := by
  let z := (6*b^29 - 2*b^28 + 2*b^27 + 6*b^26 - 9*b^25 + 7*b^24 + 4*b^23 - 3*b^22 + 6*b^21 + 2*b^19 - b^18 + 6*b^17 + b^16 - 8*b^15 + 17*b^14 - 8*b^13 + 5*b^12 + 8*b^11 - 8*b^10 + 6*b^9 - b^8 + 12*b^7 - 10*b^6 + 12*b^5 + b^4 - 8*b^3 + 17*b^2 - 6*b + 3 : 𝓞 K)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨387*b^30 + 339*b^29 + 211*b^28 - 2*b^27 - 153*b^26 - 319*b^25 - 479*b^24 - 480*b^23 - 472*b^22 - 380*b^21 - 158*b^20 + 16*b^19 + 236*b^18 + 468*b^17 + 537*b^16 + 592*b^15 + 566*b^14 + 350*b^13 + 171*b^12 - 86*b^11 - 388*b^10 - 542*b^9 - 680*b^8 - 742*b^7 - 559*b^6 - 408*b^5 - 138*b^4 + 236*b^3 + 475*b^2 + 702*b + 879,?_⟩
    unfold z
    linear_combination (2322*b^28 + 1260*b^27 + 1362*b^26 + 2566*b^25 - 1941*b^24 - 688*b^23 - 532*b^22 - 1788*b^21 - 1232*b^20 - 1977*b^19 - 500*b^18 - 2751*b^17 + 204*b^16 + 1345*b^15 - 3501*b^14 + 4177*b^13 + 1178*b^12 + 1350*b^11 + 4037*b^10 - 80*b^9 - 831*b^8 - 2380*b^7 + 1677*b^6 - 5533*b^5 - 754*b^4 - 1380*b^3 - 6078*b^2 + 1584*b - 1318) * hb
  refine ⟨z,unit_support hz,fun h => hp.not_isUnit (isUnit_of_dvd_unit h hz),
    b^12 + b^11 + b^9 + b^8 + b^7 + b^6 + b^4 + b^2 + b + 1,1+b*(-5*b^30 + 3*b^29 + b^28 - 2*b^27 + 2*b^26 - 2*b^25 - b^24 - 3*b^23 + b^22 - 2*b^21 - 7*b^20 + 6*b^19 - 8*b^18 - b^17 + b^16 - 7*b^15 - 4*b^13 + 4*b^12 - 7*b^11 + 5*b^10 - b^9 - 5*b^8 + 7*b^7 - 4*b^6 + b^5 + 6*b^3 - 2*b^2 + 2*b + 6),?_,tail_not_dvd hp _⟩
  unfold z
  linear_combination (5*b^25 - 3*b^24 - b^23 + 2*b^22 - 2*b^21 + 2*b^20 + b^19 + 3*b^18 - b^17 + 2*b^16 + 7*b^15 - 6*b^14 + 8*b^13 + b^12 - b^11 + 7*b^10 + 4*b^8 - 4*b^7 + 7*b^6 - 5*b^5 + b^4 + 5*b^3 - 7*b^2 + 4*b - 1) * hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis14 (b : 𝓞 K) (hp : Prime b) (hb : b^31=2) : BasisRow b 14 := by
  let z := (4*b^30 + 13*b^29 + 16*b^28 + 34*b^27 + 33*b^26 + 50*b^25 + 55*b^24 + 56*b^23 + 65*b^22 + 52*b^21 + 54*b^20 + 38*b^19 + 32*b^18 + 20*b^17 + 5*b^16 + 8*b^15 - 18*b^14 - 18*b^13 - 33*b^12 - 50*b^11 - 58*b^10 - 78*b^9 - 74*b^8 - 92*b^7 - 79*b^6 - 74*b^5 - 71*b^4 - 42*b^3 - 44*b^2 - 16*b - 9 : 𝓞 K)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨346*b^30 + 385*b^29 + 374*b^28 + 276*b^27 + 149*b^26 - 14*b^25 - 194*b^24 - 334*b^23 - 428*b^22 - 472*b^21 - 410*b^20 - 302*b^19 - 133*b^18 + 78*b^17 + 271*b^16 + 428*b^15 + 541*b^14 + 540*b^13 + 467*b^12 + 320*b^11 + 86*b^10 - 146*b^9 - 371*b^8 - 562*b^7 - 643*b^6 - 630*b^5 - 533*b^4 - 300*b^3 - 44*b^2 + 240*b + 519,?_⟩
    unfold z
    linear_combination (1384*b^29 + 6038*b^28 + 12037*b^27 + 23890*b^26 + 34676*b^25 + 49018*b^24 + 61432*b^23 + 69343*b^22 + 73703*b^21 + 66737*b^20 + 53583*b^19 + 29536*b^18 + 591*b^17 - 31205*b^16 - 63078*b^15 - 84320*b^14 - 100941*b^13 - 102989*b^12 - 94901*b^11 - 78952*b^10 - 56331*b^9 - 35058*b^8 - 11650*b^7 + 1859*b^6 + 13100*b^5 + 17698*b^4 + 14477*b^3 + 13140*b^2 + 5232*b + 2336) * hb
  refine ⟨z,unit_support hz,fun h => hp.not_isUnit (isUnit_of_dvd_unit h hz),
    b^13 + b^12 + b^11 + b^8 + b^6 + b^3 + b^2 + 1,1+b*(6*b^30 + 8*b^29 + 17*b^28 + 16*b^27 + 24*b^26 + 26*b^25 + 27*b^24 + 32*b^23 + 25*b^22 + 26*b^21 + 17*b^20 + 15*b^19 + 9*b^18 + b^17 + 2*b^16 - 12*b^15 - 11*b^14 - 18*b^13 - 27*b^12 - 30*b^11 - 40*b^10 - 39*b^9 - 46*b^8 - 41*b^7 - 38*b^6 - 36*b^5 - 22*b^4 - 23*b^3 - 8*b^2 - 5*b + 4),?_,tail_not_dvd hp _⟩
  unfold z
  linear_combination (-6*b^29 - 8*b^28 - 17*b^27 - 16*b^26 - 24*b^25 - 26*b^24 - 27*b^23 - 32*b^22 - 25*b^21 - 26*b^20 - 17*b^19 - 15*b^18 - 9*b^17 - b^16 - 2*b^15 + 12*b^14 + 11*b^13 + 18*b^12 + 27*b^11 + 30*b^10 + 40*b^9 + 39*b^8 + 46*b^7 + 41*b^6 + 38*b^5 + 36*b^4 + 22*b^3 + 23*b^2 + 8*b + 5) * hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis15 (b : 𝓞 K) (hp : Prime b) (hb : b^31=2) : BasisRow b 15 := by
  let z := (-1 : 𝓞 K)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-1,?_⟩
    unfold z
    linear_combination (0) * hb
  refine ⟨z,unit_support hz,fun h => hp.not_isUnit (isUnit_of_dvd_unit h hz),
    1,1+b*(-b^30),?_,tail_not_dvd hp _⟩
  unfold z
  linear_combination (b^31 + 1) * hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis17 (b : 𝓞 K) (hp : Prime b) (hb : b^31=2) : BasisRow b 17 := by
  let z := (4*b^30 - 2*b^29 + 62*b^28 - 48*b^27 + 26*b^26 - 50*b^25 + 5*b^24 + 44*b^23 - 19*b^22 + 62*b^21 - 76*b^20 + 10*b^19 - 19*b^18 + 79*b^16 - 50*b^15 + 46*b^14 - 80*b^13 + 4*b^12 + 32*b^11 - 13*b^10 + 90*b^9 - 91*b^8 + 26*b^7 - 54*b^6 + 6*b^5 + 92*b^4 - 46*b^3 + 81*b^2 - 114*b + 9 : 𝓞 K)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-306*b^30 - 332*b^29 - 398*b^28 - 236*b^27 - 182*b^26 - 28*b^25 + 192*b^24 + 238*b^23 + 427*b^22 + 430*b^21 + 366*b^20 + 362*b^19 + 98*b^18 - 12*b^17 - 198*b^16 - 440*b^15 - 418*b^14 - 552*b^13 - 464*b^12 - 268*b^11 - 200*b^10 + 154*b^9 + 300*b^8 + 456*b^7 + 665*b^6 + 526*b^5 + 553*b^4 + 344*b^3 + 19*b^2 - 92*b - 503,?_⟩
    unfold z
    linear_combination (-1224*b^29 - 716*b^28 - 19900*b^27 - 6044*b^26 - 16952*b^25 + 11392*b^24 + 5590*b^23 + 6208*b^22 + 10764*b^21 - 16578*b^20 + 20986*b^19 - 2700*b^18 + 22218*b^17 + 13612*b^16 - 21969*b^15 + 6484*b^14 - 40983*b^13 + 6686*b^12 - 3242*b^11 - 11958*b^10 + 14869*b^9 - 37840*b^8 + 15443*b^7 - 1674*b^6 + 21400*b^5 + 37372*b^4 - 8308*b^3 + 15042*b^2 - 28257*b + 2264) * hb
  refine ⟨z,unit_support hz,fun h => hp.not_isUnit (isUnit_of_dvd_unit h hz),
    b^17 + b^12 + b^11 + b^9 + b^8 + b^5 + b^4 + b + 1,1+b*(22*b^30 - 12*b^29 + 20*b^28 - 29*b^27 + 2*b^26 + 2*b^25 - 2*b^24 + 30*b^23 - 24*b^22 + 12*b^21 - 26*b^20 + 2*b^19 + 21*b^18 - 11*b^17 + 29*b^16 - 40*b^15 + 4*b^14 - 11*b^13 - 3*b^12 + 37*b^11 - 26*b^10 + 22*b^9 - 43*b^8 - b^7 + 15*b^6 - 8*b^5 + 42*b^4 - 47*b^3 + 13*b^2 - 28*b + 1),?_,tail_not_dvd hp _⟩
  unfold z
  linear_combination (-22*b^35 + 12*b^34 - 20*b^33 + 29*b^32 - 2*b^31 - 2*b^30 + 2*b^29 - 30*b^28 + 24*b^27 - 12*b^26 + 26*b^25 - 2*b^24 - 21*b^23 + 11*b^22 - 29*b^21 + 40*b^20 - 4*b^19 + 11*b^18 + 3*b^17 - 37*b^16 + 26*b^15 - 22*b^14 + 43*b^13 + b^12 - 15*b^11 + 8*b^10 - 42*b^9 + 47*b^8 - 13*b^7 + 28*b^6 - b^5 - 45*b^4 + 23*b^3 - 40*b^2 + 58*b - 4) * hb

end Fermat531.C31
