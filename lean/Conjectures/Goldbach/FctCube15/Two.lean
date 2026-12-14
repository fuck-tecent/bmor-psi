import Conjectures.Goldbach.FctCube15.Norm
import Conjectures.Goldbach.FctCube15.Jacobi

namespace FctCube15

private theorem odd_sq8 {x : ℤ} (hx : x % 2 = 1) : ∃ m : ℤ, x^2 = 8*m+1 := by
  have h : x^2 % 8 = 1 := by
    rw [sq,Int.mul_emod]
    rcases (show x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 by omega) with e|e|e|e <;>
      rw [e] <;> decide
  exact ⟨x^2/8,by omega⟩

theorem odd_gh {x y : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 1) :
    G x y % 16 = 12 ∧ H x y % 16 = 12 := by
  obtain ⟨m,hm⟩ := odd_sq8 hx
  obtain ⟨n,hn⟩ := odd_sq8 hy
  have hg : G x y = 16*(4*m^2+120*m*n+16*m+180*n^2+60*n+4)+12 := by
    unfold G
    rw [show x^4=(x^2)^2 by ring, show y^4=(y^2)^2 by ring,hm,hn]
    ring
  have hh : H x y = 16*(20*m^2+120*m*n+20*m+36*n^2+24*n+2)+12 := by
    unfold H
    rw [show x^4=(x^2)^2 by ring, show y^4=(y^2)^2 by ring,hm,hn]
    ring
  omega

private theorem no_four_norm {s t q u : ℤ} (hc : IsCoprime s t)
    (hq : 0 ≤ q) (h16 : q % 16 = 12) (he : 4*(s^2+t^2) = u*q) : False := by
  apply no_plus_one (q := q/4) hc (by omega) (by omega)
  refine ⟨u, ?_⟩
  have eq : q = 4*(q/4) := by omega
  apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
  rw [he]
  linear_combination u*eq

theorem no_two {s t v w h b : ℤ} (hc : IsCoprime s t) (h3 : ¬ (3:ℤ) ∣ s)
    (hp : v % 2 ≠ w % 2) (hb : b=4 ∨ b= -4)
    (hs : s^2+3*1*t^2=h*(7*(v*G v w)+3*b*(w*H v w)))
    (ht : 2*t^2=h*(b*(v*G v w)+7*(w*H v w))) : False := by
  rcases hb with rfl|rfl
  · have hc' : IsCoprime s (3*t) :=
      (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm.mul_right hc
    apply no_four_norm (u:=h*(v+3*w)) hc' (by unfold G; positivity)
      (odd_gh (x:=v+3*w) (y:=v+w) (by omega) (by omega)).1
    unfold G H at *
    linear_combination 4*hs + 12*ht
  · apply no_four_norm (u:=h*(v-w)) hc (by unfold H; positivity)
      (odd_gh (x:=v-3*w) (y:=v-w) (by omega) (by omega)).2
    unfold G H at *
    linear_combination 4*hs - 4*ht

end FctCube15
