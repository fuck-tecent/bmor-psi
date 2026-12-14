import Mathlib

namespace TFace

theorem lineReduce {h a b : ℕ} (hh : 0<h) (ha : 12100<h/Nat.gcd h a) :
    ∃ N g u v : ℕ, h = N*g ∧ a = u*g ∧ b = v*g ∧ 12100<N ∧
      ∃ r s t : ℤ, r*u + s*v + t*N = 1 := by
  let d := Nat.gcd h a
  let g := Nat.gcd d b
  have hd : 0<d := Nat.gcd_pos_of_pos_left _ hh
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hd
  have gd : g ∣ d := Nat.gcd_dvd_left _ _
  have eh : h = (h/g)*g := (Nat.div_mul_cancel (gd.trans (Nat.gcd_dvd_left _ _))).symm
  have ea : a = (a/g)*g := (Nat.div_mul_cancel (gd.trans (Nat.gcd_dvd_right _ _))).symm
  have eb : b = (b/g)*g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  have lb : h/d ≤ h/g := (Nat.le_div_iff_mul_le hg).mpr
    ((Nat.mul_le_mul_left _ (Nat.le_of_dvd hd gd)).trans (Nat.div_mul_le_self _ _))
  refine ⟨h/g,g,a/g,b/g,eh,ea,eb,lt_of_lt_of_le ha lb,
    Nat.gcdB h a * Nat.gcdA d b, Nat.gcdB d b, Nat.gcdA h a * Nat.gcdA d b,?_⟩
  have H : (((h/g:ℕ):ℤ)*g) = (h:ℤ) := by exact_mod_cast eh.symm
  have A : (((a/g:ℕ):ℤ)*g) = (a:ℤ) := by exact_mod_cast ea.symm
  have B : (((b/g:ℕ):ℤ)*g) = (b:ℤ) := by exact_mod_cast eb.symm
  apply mul_right_cancel₀ (show (g:ℤ) ≠ 0 by omega)
  rw [add_mul,add_mul,mul_assoc _ ((a/g:ℕ):ℤ),mul_assoc _ ((b/g:ℕ):ℤ),
    mul_assoc _ ((h/g:ℕ):ℤ),A,B,H,one_mul]
  have eg : (g:ℤ) = d*Nat.gcdA d b + b*Nat.gcdB d b := Nat.gcd_eq_gcd_ab d b
  have ed : (d:ℤ) = h*Nat.gcdA h a + a*Nat.gcdB h a := Nat.gcd_eq_gcd_ab h a
  rw [eg,ed]
  ring

end TFace
