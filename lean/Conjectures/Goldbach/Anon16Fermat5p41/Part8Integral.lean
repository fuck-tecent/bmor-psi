import Conjectures.Goldbach.Anon16Fermat5p41.Part5RamifiedCharts

namespace Fermat541.D41
open F541Half.LocalTwo (B down downKer)

variable {D : Type*} [CommRing D] {ι : B →+* D} {b : D}

theorem integral_gap (h : Dyadic ι down b) (u : B) (hu : down u ≠ 0) :
    (¬ b ∣ (125 + b^2*ι u)) ∧
      ((Gap b 21 (125 + b^2*ι u) ∧ ∃ t : B, u = 3 + 4*t) ∨
       (Gap b 31 (125 + b^2*ι u) ∧ ∃ t : B, u = 1 + 4*t)) := by
  have h4 : b^82 ∣ (4:D) := by
    rw [show 82=41+41 by decide,pow_add,show (4:D) = 2*2 by ring]
    exact mul_dvd_mul h.two h.two
  have hu1 : down u = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hu
  obtain ⟨t,ht⟩ := (downKer (b:=u-1)).mp (by rw [map_sub,map_one,hu1,sub_self])
  constructor
  · intro hd
    have hb : b ∣ b^2*ι u := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
    exact h.odd (dvd_neg.mpr (by simpa only [add_sub_cancel_right] using dvd_sub hd hb))
  by_cases h0 : down t = 0
  · right
    obtain ⟨d,hd⟩ := downKer.mp h0
    have he : u = 1+4*d := by linear_combination ht+2*hd
    refine ⟨?_,d,he⟩
    have hm : ¬ b ∣ (-1:D) := by
      rw [dvd_neg]
      exact mt isUnit_of_dvd_one h.prime.not_isUnit
    apply (h.gapDisc (n:=22) (r:=31) (1+b+b^21+b^31) (-1) (by decide) hm).shift
    rw [he,map_add,map_one,map_mul,map_ofNat,show 2*31+2=64 by decide]
    have hid : 125 + b^2*(1+4*ι d) - ((1+b+b^21+b^31)^2+2*b^22*(-1)) =
        4*(31 - 5960464477539063*(b+b^21) + b^2*ι d) - 2*b^31*(1+b+b^21) := by
      linear_combination -(b+b^21)*h.eq
    rw [hid]
    apply dvd_sub
    · exact dvd_mul_of_dvd_left ((pow_dvd_pow b (by decide : 64 ≤ 82)).trans h4) _
    · apply dvd_mul_of_dvd_left
      rw [show 64=41+23 by decide,pow_add]
      exact mul_dvd_mul h.two (pow_dvd_pow b (by decide))
  · left
    have ht1 : down t = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ h0
    obtain ⟨d,hd⟩ := (downKer (b:=t-1)).mp (by rw [map_sub,map_one,ht1,sub_self])
    have he : u = 3+4*d := by linear_combination ht+2*hd
    refine ⟨?_,d,he⟩
    have hm : ¬ b ∣ (1:D) := mt isUnit_of_dvd_one h.prime.not_isUnit
    apply (h.gapDisc (n:=2) (r:=21) (1+b+b^21) 1 (by decide) hm).shift
    rw [he,map_add,map_ofNat,map_mul,map_ofNat,show 2*21+2=44 by decide]
    have hid : 125 + b^2*(3+4*ι d) - ((1+b+b^21)^2+2*b^2*1) =
        4*(31 - 5960464477539063*b + b^2*ι d) - 2*b^21*(1+b) := by
      linear_combination -b*h.eq
    rw [hid]
    apply dvd_sub
    · exact dvd_mul_of_dvd_left ((pow_dvd_pow b (by decide : 44 ≤ 82)).trans h4) _
    · apply dvd_mul_of_dvd_left
      rw [show 44=41+3 by decide,pow_add]
      exact mul_dvd_mul h.two (pow_dvd_pow b (by decide))

end Fermat541.D41

