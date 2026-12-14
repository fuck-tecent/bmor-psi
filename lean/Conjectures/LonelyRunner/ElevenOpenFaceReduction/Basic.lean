import Mathlib
namespace EFace

lemma cover {h B j : ℕ} (hh : 0 < h) (hj : j < h) :
    ∃ z < Nat.gcd B h, ∃ k : ℕ, (z + B*k) % h = j := by
  by_cases hl : Nat.gcd B h < h
  · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd hl
    let g := Nat.gcd B h
    refine ⟨j % g, Nat.mod_lt _ (Nat.gcd_pos_of_pos_right B hh), m*(j/g), ?_⟩
    have he : B*m ≡ g [MOD h] := by
      show B*m % h = Nat.gcd B h % h
      rw [hm, Nat.mod_eq_of_lt hl]
    rw [← mul_assoc, ((Nat.ModEq.refl (j % g)).add (he.mul_right (j/g)) :
      (j % g + B * m * (j / g)) % h = (j % g + g * (j / g)) % h),
      Nat.mod_add_div, Nat.mod_eq_of_lt hj]
  · exact ⟨j,by omega,0,by simp [Nat.mod_eq_of_lt hj]⟩

private lemma fract_mod (c : ℤ) (n m : ℕ) (hm : 0 < m) :
    Int.fract ((c:ℚ) * (n % m:ℕ)/m) = Int.fract ((c:ℚ)*n/m) := by
  refine Int.fract_eq_fract.mpr ⟨-c * (n / m:ℕ), ?_⟩
  have he : ((n % m:ℕ):ℚ) + (m:ℚ)*(n / m:ℕ) = n := by
    exact_mod_cast Nat.mod_add_div n m
  have h0 : (m:ℚ) ≠ 0 := by positivity
  rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
  rw [show ((n % m:ℕ):ℚ) = n - (m:ℚ)*(n / m:ℕ) from eq_sub_of_add_eq he]
  field_simp
  ring

lemma changePhase {h B a q u : ℕ} {s : ℤ} (φ : ℚ) (hh : 0<h) (hq : 0<q)
    (he : Int.fract ((B:ℚ)*a/h) = Int.fract ((s:ℚ)*u/q)) (z k : ℕ) :
    Int.fract (φ + (((z + B*k) % h:ℕ) : ℚ) * a / h) =
    Int.fract (Int.fract (φ + (z:ℚ)*a/h) + (s:ℚ)*(u*k % q:ℕ)/q) := by
  have hf := fract_mod (a:ℤ) (z+B*k) h hh
  rw [Int.cast_natCast, mul_comm (a:ℚ), mul_comm (a:ℚ)] at hf
  rw [Int.fract_fract_add, ← Int.fract_add_fract φ, hf, Int.fract_add_fract,
      ← Int.fract_add_fract (φ + (z:ℚ)*a/h), fract_mod s _ _ hq, Int.fract_add_fract]
  obtain ⟨t,ht⟩ := Int.fract_eq_fract.mp he
  refine Int.fract_eq_fract.mpr ⟨t*k, ?_⟩
  push_cast
  rw [← ht]
  ring
end EFace
