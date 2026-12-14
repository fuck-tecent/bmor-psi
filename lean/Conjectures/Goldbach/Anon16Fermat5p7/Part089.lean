import Conjectures.Goldbach.Anon16Fermat5p7.Part088
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Cast.Order

namespace F57Cubic
variable {L : Type*} [Field L] [CharZero L]

def RatMoments (x y z : L) : Prop :=
  ∀ u : ℚ, ∃ r : ℚ, (r:L) = (1+u*x)*(1+u*y)*(1+u*z)

theorem RatMoments.clear {x y z : L} (hr : RatMoments x y z) :
    ∃ l m n q : ℤ, l ≠ 0 ∧
      (m:L) = l*(x+y+z) ∧ (n:L) = l*(x*y+y*z+z*x) ∧ (q:L) = l*(x*y*z) := by
  obtain ⟨p,hp⟩ := hr 1
  obtain ⟨r,hr'⟩ := hr (-1)
  obtain ⟨t,ht⟩ := hr 2
  norm_num only [Rat.cast_one,Rat.cast_neg,Rat.cast_ofNat] at hp hr' ht
  let m := (6*p-2*r-t-3)/6
  let n := (p+r-2)/2
  let q := (t+3-3*p-r)/6
  have hm : (m:L) = x+y+z := by
    unfold m; push_cast; rw [hp,hr',ht];ring
  have hn : (n:L) = x*y+y*z+z*x := by
    unfold n; push_cast; rw [hp,hr'];ring
  have hq : (q:L) = x*y*z := by
    unfold q; push_cast; rw [hp,hr',ht];ring
  have hd (w : ℚ) : (w.den:L)*w = w.num := by
    exact_mod_cast Rat.den_mul_eq_num w
  refine ⟨m.den*(n.den:ℤ)*q.den,m.num*n.den*q.den,m.den*n.num*(q.den:ℤ),m.den*(n.den:ℤ)*q.num,?_,?_,?_,?_⟩
  · exact mul_ne_zero (mul_ne_zero (Int.ofNat_ne_zero.mpr m.den_ne_zero)
      (Int.ofNat_ne_zero.mpr n.den_ne_zero)) (Int.ofNat_ne_zero.mpr q.den_ne_zero)
  · rw [← hm];push_cast;rw [← hd m];ring
  · rw [← hn];push_cast;rw [← hd n];ring
  · rw [← hq];push_cast;rw [← hd q];ring

theorem RatMoments.square {x y z : L} {r s t u k : ℤ} (hr : RatMoments x y z)
    (h₁ : (s:L) = (k:L)*r*(x^2+y^2+z^2))
    (h₂ : (t:L) = (k:L)^2*r*(x^2*y^2+y^2*z^2+z^2*x^2))
    (h₃ : (u:L) = (k:L)^3*r*(x^2*y^2*z^2)) : SqPoly k r s t u := by
  obtain ⟨l,m,n,q,hl,hm,hn,hq⟩ := hr.clear
  refine ⟨l,m,n,q,hl,?_,?_,?_⟩
  · apply (Int.cast_injective (α:=L));push_cast;rw [h₁,hm,hn];ring
  · apply (Int.cast_injective (α:=L));push_cast;rw [h₂,hm,hn,hq];ring
  · apply (Int.cast_injective (α:=L));push_cast;rw [h₃,hq];ring


theorem capped_of_roots {x y z i j w : L} {a b c d k h : ℤ}
    (hk : Odd k) (hh : Odd h) (hprim : Primitive a b c d)
    (hb : (b : L) = -(a:L)*(x+y+z)) (hc : (c : L) = (a:L)*(x*y+y*z+z*x))
    (hd : (d : L) = -(a:L)*(x*y*z))
    (hx : K1 x = (k:L) * K0 (h:L) x * i^2) (hy : K1 y = (k:L) * K0 (h:L) y * j^2)
    (hz : K1 z = (k:L) * K0 (h:L) z * w^2) (hij : RatMoments i j w) :
    Capped a b c d := by
  obtain ⟨e₀,e₁,e₂,e₃⟩ := expansion (h:=h) hb hc hd
  apply capped hk hh hprim
  apply hij.square
  · rw [e₁,e₀,hx,hy,hz];ring
  · rw [e₂,e₀,hx,hy,hz];ring
  · rw [e₃,e₀,hx,hy,hz];ring

end F57Cubic
