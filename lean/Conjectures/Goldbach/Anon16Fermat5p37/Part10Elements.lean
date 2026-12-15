import Mathlib
noncomputable section
namespace F537Curve.Factors

set_option maxHeartbeats 6500000 in
theorem factorU {R : Type*} [CommRing R] (b : R) (hb : b^37 = 2) :
    ∃ u v s : R, (b^21 + b^5 + 1) = u*s^2 ∧ u*v = 1 := by
  refine ⟨-b^36 + 10*b^35 + 2*b^34 - 10*b^33 - 3*b^32 + 10*b^31 + 4*b^30 - 10*b^29 - 5*b^28 + 10*b^27 + 6*b^26 - 10*b^25 - 7*b^24 + 10*b^23 + 8*b^22 - 10*b^21 - 9*b^20 + 10*b^19 + 10*b^18 - 9*b^17 - 11*b^16 + 8*b^15 + 12*b^14 - 7*b^13 - 13*b^12 + 6*b^11 + 14*b^10 - 5*b^9 - 15*b^8 + 4*b^7 + 16*b^6 - 3*b^5 - 17*b^4 + 2*b^3 + 18*b^2 - 19,
    b^34 + b^31 - b^30 + b^29 - b^24 - b^21 + b^20 - b^19 - b^15 + b^14 - 2*b^13 - b^10 + b^9 + b^5 - b^4 + 2*b^3 + 1, b^2 + 1, ?_, ?_⟩
  · linear_combination (b^3 - 10*b^2 - 10)*hb
  · linear_combination (-b^33 + 10*b^32 + 2*b^31 - 11*b^30 + 8*b^29 + b^28 + 2*b^27 - b^26 - 2*b^25 + b^24 + 3*b^23 - 11*b^22 - 4*b^21 + 12*b^20 - 6*b^19 - 2*b^18 - 4*b^17 + 2*b^16 + 4*b^15 - 15*b^13 + 10*b^12 - 3*b^11 - 11*b^10 + 3*b^9 + b^8 + 7*b^7 - b^6 - 7*b^5 - b^4 + 18*b^3 - 9*b^2 + 10)*hb

set_option maxHeartbeats 6500000 in
theorem factorV {R : Type*} [CommRing R] (b : R) (hb : b^37 = 2) :
    ∃ u v s : R, (b^19 + b + 1) = u*s^2 ∧ u*v = 1 := by
  refine ⟨b^19 + b + 1,
    b^36 - b^34 + b^32 - b^30 + b^28 - b^26 + b^24 - b^22 + b^20 - b^18 - b^17 + b^16 + b^15 - b^14 - b^13 + b^12 + b^11 - b^10 - b^9 + b^8 + b^7 - b^6 - b^5 + b^4 + b^3 - b^2 - b + 1, 1, ?_, ?_⟩
  · linear_combination (0)*hb
  · linear_combination (b^18 - b^16 + b^14 - b^12 + b^10 - b^8 + b^6 - b^4 + b^2)*hb

set_option maxHeartbeats 6500000 in
theorem factorW {R : Type*} [CommRing R] (b : R) (hb : b^37 = 2) :
    ∃ u v s : R, (b^3 + 1) = u*s^2 ∧ u*v = 1 := by
  refine ⟨b^36 - b^35 + b^34 - b^33 + b^32 - b^31 + b^30 - b^29 + b^28 - b^27 + b^26 - b^25 + b^24 - b^23 + b^22 - b^21 + b^20 - b^19 + b^18 - b^17 + b^16 - b^15 + b^14 - b^13 + b^12 - b^11 + b^10 - b^9 + b^8 - b^7 + b^6 - b^5 + b^4 - b^3 + b^2 - 1,
    b^36 + b^35 - b^33 - b^32 + b^30 + b^29 - b^27 - b^26 + b^24 + b^23 - b^21 - b^20 + b^18 + b^17 - b^15 - b^14 + b^12 + b^11 - b^9 - b^8 + b^6 + b^5 - b^3 - b^2 + 1, b + 1, ?_, ?_⟩
  · linear_combination (-b - 1)*hb
  · linear_combination (b^35 - b^32 + b^29 - b^26 + b^23 - b^20 + b^17 - b^14 + b^11 - b^8 + b^5 - b^2 + 1)*hb


end F537Curve.Factors

