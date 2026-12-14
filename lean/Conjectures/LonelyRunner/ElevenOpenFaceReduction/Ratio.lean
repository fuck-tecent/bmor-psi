import Mathlib

namespace EFace

theorem slope {h B a r : ℕ} {s : ℤ} (hh : 0<h)
    (hd : (h:ℤ) ∣ (B:ℤ)*a - s*r) :
    Int.fract ((B:ℚ)*a/h) = Int.fract ((s:ℚ)*r/h) := by
  obtain ⟨z,hz⟩ := hd
  have hz' : (B:ℚ)*a - (s:ℚ)*r = (h:ℚ)*z := by exact_mod_cast hz
  have hp : 0 < (h:ℚ) := by exact_mod_cast hh
  have e : (B:ℚ)*a/h = (s:ℚ)*r/h + z := by
    field_simp
    linarith
  rw [e, Int.fract_add_intCast]

theorem reduce (h a : ℕ) (hh : 0<h) :
    ∃ q u w : ℕ, (0 < q ∧ q ∣ h ∧ u < q ∧ w < q ∧ Nat.Coprime u q ∧
      u*w % q = 1 % q ∧ (a=0 → q=1)) ∧
      ∀ s : ℤ, Int.fract ((s:ℚ)*a/h) = Int.fract ((s:ℚ)*u/q) := by
  let g := Nat.gcd a h
  let q := h / g
  let b := a / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hh
  have hq : q * g = h := Nat.div_mul_cancel (Nat.gcd_dvd_right a h)
  have hb : b * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a h)
  have qp : 0 < q := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at hq; omega)
  have cp : Nat.Coprime b q := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨w,hw,hi⟩ := Nat.exists_mul_mod_eq_of_coprime 1 cp qp.ne'
  have inv : (b % q)*w % q = 1 % q := by rw [Nat.mod_mul_mod, hi]
  refine ⟨q,b % q,w,⟨qp,⟨g,hq.symm⟩,Nat.mod_lt _ qp,hw,
    Nat.coprime_of_mul_modEq_one w inv,inv,?_⟩,?_⟩
  · intro e
    simp [q,g,e, Nat.div_self hh]
  · intro s
    have he : (b : ℚ) = (b % q : ℕ) + (q:ℚ)*((b / q : ℕ):ℚ) := by
      exact_mod_cast (Nat.mod_add_div b q).symm
    have hq' : (q:ℚ)*g = h := by exact_mod_cast hq
    have hb' : (b:ℚ)*g = a := by exact_mod_cast hb
    have gp : 0 < (g:ℚ) := by exact_mod_cast hg
    have qr : 0 < (q:ℚ) := by exact_mod_cast qp
    have e : (s:ℚ)*a/h = (s:ℚ)*((b % q : ℕ):ℚ)/q + ((s * (b/q:ℕ) : ℤ):ℚ) := by
      rw [← hq', ← hb', he]
      rw [Int.cast_mul, Int.cast_natCast]
      field_simp
    rw [e, Int.fract_add_intCast]
end EFace
