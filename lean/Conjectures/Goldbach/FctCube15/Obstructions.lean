import Conjectures.Goldbach.FctCube15.Two
import Conjectures.Goldbach.FctCube15.Squares

namespace FctCube15

private theorem parity {v w : ℤ} (h3 : ¬ (3:ℤ) ∣ v) (hp : v % 2 ≠ w % 2) :
    (v*G v w) % 2 = v % 2 ∧ (w*H v w) % 2 = w % 2 := by
  obtain ⟨_,_,h0,h1⟩ := modGH h3 hp
  have hh : G v w % 2 = 1 ∧ H v w % 2 = 1 := by unfold G H; omega
  rw [Int.mul_emod v,Int.mul_emod w,hh.1,hh.2]
  simp

theorem odd_v_of_even_wH {v w : ℤ} (h3 : ¬(3:ℤ) ∣ v) (hp : v % 2 ≠ w % 2)
    (he : (2:ℤ) ∣ w*H v w) : v % 2 = 1 := by
  have := (parity h3 hp).2
  omega

theorem even_v_of_even_vG {v w : ℤ} (h3 : ¬(3:ℤ) ∣ v) (hp : v % 2 ≠ w % 2)
    (he : (2:ℤ) ∣ v*G v w) : v % 2 = 0 := by
  have := (parity h3 hp).1
  omega

private theorem odd_cancel {d a : ℤ} (hd : d % 8 = 5) (h : d ∣ 2*a) : d ∣ a :=
  (Int.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬(2:ℤ) ∣ d)).symm.dvd_of_dvd_mul_left h

theorem no_six {s t v w σ : ℤ} (hc : IsCoprime s t)
    (h3 : ¬ (3:ℤ) ∣ v) (hp : v % 2 ≠ w % 2) (hσ : σ=1 ∨ σ= -1)
    (he : 2*(s^2+6*σ*t^2) = v*G v w) : False := by
  have hv := even_v_of_even_vG h3 hp ⟨_,he.symm⟩
  have h8 : G v w % 8 = 5 := ((modGH h3 hp).2.2.1 hv).1
  have h3' : G v w % 3 = 1 := (modGH h3 hp).1
  have hn : 0 < G v w := by have : 0 ≤ G v w := by unfold G; positivity
                            omega
  have hd := odd_cancel h8 (show G v w ∣ 2*(s^2+6*σ*t^2) from ⟨v,he.trans (mul_comm ..)⟩)
  rcases hσ with rfl|rfl
  · exact no_plus_six hc hn h8 h3' (by simpa using hd)
  · apply no_minus_six hc hn h8 h3'
    rwa [show s^2-6*t^2=s^2+6*(-1)*t^2 by ring]

theorem no_minus_two {s t v w : ℤ} (hc : IsCoprime s t)
    (h3 : ¬ (3:ℤ) ∣ v) (hp : v % 2 ≠ w % 2)
    (hs : s^2+3*(-1)*t^2=1*(7*(v*G v w)+3*(-4)*(w*H v w)))
    (ht : 2*t^2=1*((-4)*(v*G v w)+7*(w*H v w))) : False := by
  have he : 2*(t^2+2*s^2)=w*H v w := by linear_combination 4*hs + 7*ht
  have hv := odd_v_of_even_wH h3 hp ⟨_,he.symm⟩
  have h8 : H v w % 8 = 5 := ((modGH h3 hp).2.2.2 hv).2
  have hn : 0 < H v w := by have : 0 ≤ H v w := by unfold H; positivity
                            omega
  exact no_plus_two hc.symm hn h8 (odd_cancel h8 ⟨w,he.trans (mul_comm ..)⟩)

end FctCube15
