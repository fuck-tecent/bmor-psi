import Conjectures.Goldbach.Anon16Fermat5p13.A090
import Conjectures.Goldbach.Anon16Fermat5p13.QEta
import Conjectures.Goldbach.Anon16Fermat5p13.QWord

namespace Fermat513.C13

open Fermat513.UnitCert
variable {R : Type*} [CommRing R] {b : R}

set_option maxHeartbeats 3000000 in
private theorem gap_B (hb : Prime b) (he : b^13=2) : Gap b 7 (piB b) := by
  refine ⟨b^7 + b^6 + b^5 + b^4 + b^3 + b + 1,1+b*(-b^12 - 2*b^10 - 3*b^9 - b^7 - 5*b^6 - 3*b^5 - 3*b^3 - 4*b^2 - b - 1),?_,tail_not_dvd hb _⟩
  unfold piB
  linear_combination (b^15 + 2*b^13 + 3*b^12 + b^10 + 5*b^9 + 3*b^8 + 3*b^6 + 4*b^5 + b^4 + b^3 + b^2 - b + 2) * he

set_option maxHeartbeats 3000000 in
private theorem gap_C (hb : Prime b) (he : b^13=2) : Gap b 4 (piC b) := by
  refine ⟨b^3 + b + 1,1+b*(b^12 - b^11 - 2*b^8 - 2*b^6 - b^5 + b^4 - 2*b^3 + 2*b^2 + b - 1),?_,tail_not_dvd hb _⟩
  unfold piC
  linear_combination (-b^9 + b^8 + 2*b^5 + 2*b^3 + b^2 - b + 2) * he

set_option maxHeartbeats 3000000 in
private theorem gap_D (hb : Prime b) (he : b^13=2) : Gap b 4 (piD b) := by
  refine ⟨b + 1,1+b*(-b^12 + b^9 + b^8 + b^7 - b^5 - b^4 + 2*b^2 + b + 1),?_,tail_not_dvd hb _⟩
  unfold piD
  linear_combination (b^9 - b^6 - b^5 - b^4 + b^2 + b) * he

set_option maxHeartbeats 3000000 in
private theorem gap_BC (hb : Prime b) (he : b^13=2) : Gap b 4 (piB b*piC b) := by
  refine ⟨b^4 + b^2 + 1,1+b*(b^12 - b^9 - b^8 - b^7 + b^6 - 3*b^5 - 2*b^4 + b^3 + 2*b^2 - 2*b - 1),?_,tail_not_dvd hb _⟩
  unfold piB piC
  linear_combination (-6*b^11 + 5*b^10 + 12*b^9 - 22*b^8 + 7*b^7 + 19*b^6 - 21*b^5 + 11*b^4 + b^3 - 10*b^2 + 12*b - 4) * he

set_option maxHeartbeats 3000000 in
private theorem gap_BD (hb : Prime b) (he : b^13=2) : Gap b 4 (piB b*piD b) := by
  refine ⟨b^3 + b^2 + 1,1+b*(-b^11 - b^10 + b^8 - 2*b^7 - 2*b^6 + b^5 + b^4 - 3*b^3 - b^2 + 2*b + 1),?_,tail_not_dvd hb _⟩
  unfold piB piD
  linear_combination (-6*b^11 + 5*b^10 + 7*b^9 - b^8 - 8*b^7 + 2*b^6 + 2*b^5 + 2*b^4 + 3*b^3 - 2*b + 2) * he

set_option maxHeartbeats 3000000 in
private theorem gap_CD (hb : Prime b) (he : b^13=2) : Gap b 7 (piC b*piD b) := by
  refine ⟨b^4 + b^3 + b^2 + 1,1+b*(-b^12 + b^11 + b^10 + b^8 + b^5 - b^4 - 2*b + 1),?_,tail_not_dvd hb _⟩
  unfold piC piD
  linear_combination (b^15 - b^14 - b^13 + 3*b^11 + 4*b^10 + b^9 + 3*b^8 - 2*b^7 + 2*b^6 + b^5 + 3*b^4 + 4*b^3 - 2*b + 2) * he

set_option maxHeartbeats 3000000 in
private theorem gap_BCD (hb : Prime b) (he : b^13=2) : Gap b 10 (piB b*piC b*piD b) := by
  refine ⟨b^8 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1,1+b*(-2*b^12 - b^11 - 2*b^10 - 2*b^9 - b^8 - b^7 - b^6 - 2*b^5 - b^4 - b^3 - b^2 - 3*b - 4),?_,tail_not_dvd hb _⟩
  unfold piB piC piD
  linear_combination (-12*b^23 + 4*b^22 + 27*b^21 - 19*b^20 + 2*b^19 + 10*b^18 - 8*b^17 + 8*b^16 - b^15 + 2*b^14 + 2*b^13 - 9*b^12 + 12*b^11 + 27*b^10 - 9*b^9 - 38*b^8 + 35*b^7 + 5*b^6 - 4*b^5 + 14*b^4 - 9*b^3 - 5*b^2 + 13*b - 4) * he

set_option maxHeartbeats 4000000 in
private theorem word_B (he : b^13=2) : Word b (piB b) := by
  refine ⟨b^2+b^6,b^12 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b + 1,Or.inr (Or.inr (Or.inr rfl)),-8*b^12 - 12*b^11 - 11*b^10 - 9*b^9 - 13*b^8 - 14*b^7 - 14*b^6 - 11*b^5 - 15*b^4 - 15*b^3 - 22*b^2 - 19*b - 16,?_⟩
  unfold piB
  linear_combination (8*b^23 + 12*b^22 + 11*b^21 + 9*b^20 + 13*b^19 + 14*b^18 + 12*b^17 + 11*b^16 + 15*b^15 + 15*b^14 + 16*b^13 + 15*b^12 + 11*b^11 + 12*b^10 + 14*b^9 + 10*b^8 + 6*b^7 + 8*b^6 + 6*b^5 + 2*b^4 + 3*b^3 + 2*b^2 - b + 2) * he

set_option maxHeartbeats 4000000 in
private theorem word_CD (he : b^13=2) : Word b (piC b*piD b) := by
  refine ⟨b^2+b^6+b^8,b^10 + b^8 + b^4 + b^3 + b^2 + 1,Or.inl rfl,-5*b^12 - 6*b^11 - 5*b^10 - 10*b^9 - 6*b^8 - 11*b^7 - 4*b^6 - 9*b^5 - 7*b^4 - 10*b^3 - 12*b^2 - 12*b - 10,?_⟩
  unfold piC piD
  linear_combination (5*b^23 + 6*b^22 + 5*b^21 + 10*b^20 + 6*b^19 + 11*b^18 + 4*b^17 + 9*b^16 + 5*b^15 + 10*b^14 + 6*b^13 + 12*b^12 + 8*b^11 + 14*b^10 + 5*b^9 + 10*b^8 + 6*b^6 + 3*b^5 + 5*b^4 + 4*b^3 + b^2 - 2*b + 2) * he

set_option maxHeartbeats 4000000 in
private theorem word_EB (he : b^13=2) : Word b (eta b * (piB b)) := by
  refine ⟨b^2+b^4+b^8+b^10,b^12 + b^11 + b^9 + b^8 + b^7 + b^6 + b^3 + b^2 + b + 1,Or.inr (Or.inr (Or.inl rfl)),-24*b^12 - 27*b^11 - 33*b^10 - 30*b^9 - 29*b^8 - 41*b^7 - 41*b^6 - 32*b^5 - 45*b^4 - 48*b^3 - 36*b^2 - 49*b - 60,?_⟩
  unfold eta piB
  linear_combination (24*b^23 + 27*b^22 + 31*b^21 + 26*b^20 + 25*b^19 + 33*b^18 + 31*b^17 + 20*b^16 + 25*b^15 + 28*b^14 + 16*b^13 + 21*b^12 + 29*b^11 + 10*b^10 + 7*b^9 + 20*b^8 + 6*b^7 + 4*b^6 + 12*b^5 + 3*b^3 + 6*b^2 - b + 2) * he

set_option maxHeartbeats 4000000 in
private theorem word_ECD (he : b^13=2) : Word b (eta b * (piC b*piD b)) := by
  refine ⟨b^2+b^4+b^10,b^12 + b^11 + b^10 + b^9 + b^8 + b^7 + 1,Or.inr (Or.inl rfl),-14*b^12 - 15*b^11 - 15*b^10 - 21*b^9 - 16*b^8 - 17*b^7 - 17*b^6 - 11*b^5 - 17*b^4 - 15*b^3 - 18*b^2 - 26*b - 20,?_⟩
  unfold eta piC piD
  linear_combination (14*b^23 + 15*b^22 + 13*b^21 + 17*b^20 + 10*b^19 + b^18 - 5*b^17 - 7*b^16 - 8*b^15 + 9*b^14 + 18*b^13 + 12*b^12 + 15*b^11 - b^10 - 2*b^9 + 8*b^8 - 3*b^7 + 9*b^6 + 6*b^5 - 5*b^4 + 2*b^3 + 3*b^2 - 2*b + 2) * he


theorem support_gap (hp : Prime b) (he : b^13=2) {c : R} (hc : SupportedClass b c) :
    c=1 ∨ (¬ b ∣ c ∧ ∃ r, (r=4 ∨ r=7 ∨ r=10) ∧ Gap b r c ∧
      (r=7 → Word b c ∧ Word b (eta b*c))) := by
  have h5 : ¬ b ∣ (5:R) := by
    intro hd
    have htwo : b ∣ (2:R) := he ▸ dvd_pow_self _ (by decide : 13 ≠ 0)
    apply hp.not_isUnit
    apply isUnit_of_dvd_one
    rw [show (1:R)=5-2*2 by ring]
    exact dvd_sub hd (dvd_mul_of_dvd_left htwo _)
  rw [← five_split he] at h5
  have hB : ¬ b ∣ piB b := fun h =>
    h5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have hC : ¬ b ∣ piC b := fun h =>
    h5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hD : ¬ b ∣ piD b := fun h => h5 (dvd_mul_of_dvd_right h _)
  have mulnd {x y : R} (hx : ¬ b ∣ x) (hy : ¬ b ∣ y) : ¬ b ∣ x*y :=
    fun hd => (hp.dvd_or_dvd hd).elim hx hy
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨hB,7,by decide,gap_B hp he,fun _ => ⟨word_B he,word_EB he⟩⟩
  · exact Or.inr ⟨hC,4,by decide,gap_C hp he,by omega⟩
  · exact Or.inr ⟨hD,4,by decide,gap_D hp he,by omega⟩
  · exact Or.inr ⟨mulnd (hB) hC,4,by decide,gap_BC hp he,by omega⟩
  · exact Or.inr ⟨mulnd (hB) hD,4,by decide,gap_BD hp he,by omega⟩
  · exact Or.inr ⟨mulnd (hC) hD,7,by decide,gap_CD hp he,fun _ => ⟨word_CD he,word_ECD he⟩⟩
  · exact Or.inr ⟨mulnd (mulnd (hB) hC) hD,10,by decide,gap_BCD hp he,by omega⟩

end Fermat513.C13
