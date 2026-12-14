import Conjectures.Goldbach.Anon16Fermat5p7.Part087
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Cast.Order

namespace F57Cubic
variable {L : Type*} [Field L]

abbrev K0 (h x : L) := h+4*x^7
abbrev K1 (x : L) := 4*x^6

private theorem expand0 {a b c d h : ℤ} {x y z : L}
    (hb : (b : L) = -(a:L)*(x+y+z)) (hc : (c : L) = (a:L)*(x*y+y*z+z*x))
    (hd : (d : L) = -(a:L)*(x*y*z)) :
    ((R0 a b c d h : ℤ) : L) = (a:L)^7 * (K0 (h:L) x * K0 (h:L) y * K0 (h:L) z) := by
  simp only [R0,K0,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_sub,
    Int.cast_ofNat,Int.cast_one,hb,hc,hd]
  ring

private theorem expand1 {a b c d h : ℤ} {x y z : L}
    (hb : (b : L) = -(a:L)*(x+y+z)) (hc : (c : L) = (a:L)*(x*y+y*z+z*x))
    (hd : (d : L) = -(a:L)*(x*y*z)) :
    ((R1 a b c d h : ℤ) : L) = (a:L)^7 * (K1 x * K0 (h:L) y * K0 (h:L) z +
      K0 (h:L) x * K1 y * K0 (h:L) z + K0 (h:L) x * K0 (h:L) y * K1 z) := by
  simp only [R1,K0,K1,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_sub,
    Int.cast_ofNat,hb,hc,hd]
  ring

private theorem expand2 {a b c d h : ℤ} {x y z : L}
    (hb : (b : L) = -(a:L)*(x+y+z)) (hc : (c : L) = (a:L)*(x*y+y*z+z*x))
    (hd : (d : L) = -(a:L)*(x*y*z)) :
    ((R2 a b c d h : ℤ) : L) = (a:L)^7 * (K1 x * K1 y * K0 (h:L) z +
      K0 (h:L) x * K1 y * K1 z + K1 x * K0 (h:L) y * K1 z) := by
  simp only [R2,K0,K1,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_sub,
    Int.cast_ofNat,hb,hc,hd]
  ring

private theorem expand3 {a b c d h : ℤ} {x y z : L}
    (_hb : (b : L) = -(a:L)*(x+y+z)) (_hc : (c : L) = (a:L)*(x*y+y*z+z*x))
    (hd : (d : L) = -(a:L)*(x*y*z)) :
    ((R3 a b c d h : ℤ) : L) = (a:L)^7 * (K1 x * K1 y * K1 z) := by
  simp only [R3,K1,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,hd]
  ring

theorem expansion {a b c d h : ℤ} {x y z : L}
    (hb : (b : L) = -(a:L)*(x+y+z)) (hc : (c : L) = (a:L)*(x*y+y*z+z*x))
    (hd : (d : L) = -(a:L)*(x*y*z)) :
    ((R0 a b c d h : ℤ) : L) = (a:L)^7 * (K0 (h:L) x * K0 (h:L) y * K0 (h:L) z) ∧
    ((R1 a b c d h : ℤ) : L) = (a:L)^7 * (K1 x * K0 (h:L) y * K0 (h:L) z +
      K0 (h:L) x * K1 y * K0 (h:L) z + K0 (h:L) x * K0 (h:L) y * K1 z) ∧
    ((R2 a b c d h : ℤ) : L) = (a:L)^7 * (K1 x * K1 y * K0 (h:L) z +
      K0 (h:L) x * K1 y * K1 z + K1 x * K0 (h:L) y * K1 z) ∧
    ((R3 a b c d h : ℤ) : L) = (a:L)^7 * (K1 x * K1 y * K1 z) := by
  exact ⟨expand0 (h:=h) hb hc hd, expand1 (h:=h) hb hc hd, expand2 (h:=h) hb hc hd, expand3 (h:=h) hb hc hd⟩
end F57Cubic
