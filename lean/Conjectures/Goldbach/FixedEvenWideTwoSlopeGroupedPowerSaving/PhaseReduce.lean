import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.PhaseDefs

/-! Finite reduction of the shifted simultaneous congruence.
The common inverse is lifted only after pairing two of the phases. -/

noncomputable section
namespace Slope

private lemma phase_char (m : ℕ) [NeZero m] (v : ℤ) :
    ZMod.stdAddChar (v : ZMod m) = e ((v : ℝ) / m) := by
  rw [ZMod.stdAddChar_coe, e]
  push_cast
  congr 1
  ring

private lemma phase_repr (m : ℕ) [NeZero m] (c v : ℤ) (t : ℕ) (ht : t.Coprime m)
    (hv : (c : ZMod m) = (t : ZMod m) * (v : ZMod m)) :
    invPhase m c t = e ((v : ℝ) / m) := by
  have heq : (c : ZMod m) * (t : ZMod m)⁻¹ = (v : ZMod m) := by
    rw [hv, mul_comm (t : ZMod m), mul_assoc, ZMod.coe_mul_inv_eq_one _ ht, mul_one]
  rw [invPhase, heq, ← phase_char]
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, e]
  push_cast
  congr 1
  ring

private lemma phase_plus (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma phase_star (x : ℝ) : star (e x) = e (-x) := by
  rw [e, e, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

theorem inv_reduce (b y s t k r : ℕ) (d h : ℤ) (hb : 0 < b) (hy : 0 < y)
    (hs : 0 < s) (ht : 0 < t) (htc : t.Coprime (b*y*s)) (hk : Nat.ModEq s k r)
    (hd : (t:ℤ) ∣ d + (b:ℤ)*y*k) :
    e ((h:ℝ)*k/((s:ℝ)*t)) =
      e (-(h:ℝ)*d/((b:ℝ)*y*s*t)) * invPhase (b*y*s) (h*(d+(b:ℤ)*y*r)) t := by
  let : NeZero (b*y*s) := ⟨by positivity⟩
  obtain ⟨v, hv⟩ := hd
  have hm : ((h * (d + (b:ℤ)*y*r) : ℤ) : ZMod (b*y*s)) =
      (t : ZMod (b*y*s)) * ((h * v : ℤ) : ZMod (b*y*s)) := by
    rw [← Int.cast_natCast (R := ZMod (b*y*s)) t, ← Int.cast_mul,
      ZMod.intCast_eq_intCast_iff_dvd_sub]
    obtain ⟨j, hj⟩ := Nat.modEq_iff_dvd.mp hk
    refine ⟨-h*j, ?_⟩
    push_cast
    linear_combination -h * hv - h * b * y * hj
  rw [phase_repr (b*y*s) _ _ _ htc hm, ← phase_plus]
  have hv' : (d:ℝ) + b*y*k = t*(v:ℝ) := by exact_mod_cast hv
  push_cast
  congr 1
  field_simp
  linear_combination h * hv'

private lemma phase_lift (m n t : ℕ) [NeZero m] [NeZero n] (hm : m ∣ n)
    (ht : t.Coprime n) (c : ℤ) :
    invPhase m c t = e ((c:ℝ) * ((t : ZMod n)⁻¹).val / m) := by
  have hi : (t : ZMod m) * (((t : ZMod n)⁻¹).val : ZMod m) = 1 := by
    have h : (t : ZMod n) * (((t : ZMod n)⁻¹).val : ZMod n) = 1 := by
      rw [ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one _ ht]
    simpa only [map_mul, map_natCast, map_one] using
      congrArg (ZMod.castHom hm (ZMod m)) h
  have he := phase_repr m c (c * ((t : ZMod n)⁻¹).val) t (ht.coprime_dvd_right hm)
  push_cast at he
  apply he
  rw [mul_left_comm, hi, mul_one]

theorem inv_pair (b y s r t : ℕ) (C E : ℤ) [NeZero (b*y*s*r)]
    (htc : t.Coprime (b*y*s*r)) :
    invPhase (b*y*s) C t * star (invPhase (b*y*r) E t) =
      ZMod.stdAddChar (((((r:ℤ)*C - (s:ℤ)*E : ℤ) : ZMod (b*y*s*r))) *
        (t : ZMod (b*y*s*r))⁻¹) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne (b*y*s*r))
  have hbs := Nat.pos_of_mul_pos_right hn
  have hr := Nat.pos_of_mul_pos_left hn
  have hby := Nat.pos_of_mul_pos_right hbs
  have hs := Nat.pos_of_mul_pos_left hbs
  let : NeZero (b*y*s) := ⟨hbs.ne'⟩
  let : NeZero (b*y*r) := ⟨by positivity⟩
  have hdr : b*y*r ∣ b*y*s*r := ⟨s, by ring⟩
  rw [phase_lift _ _ t (dvd_mul_right _ r) htc C, phase_lift _ _ t hdr htc E,
    phase_star, ← phase_plus]
  let v := ((t : ZMod (b*y*s*r))⁻¹).val
  have he : (((r:ℤ)*C - (s:ℤ)*E : ℤ) : ZMod (b*y*s*r)) * (t : ZMod (b*y*s*r))⁻¹ =
      ((((r:ℤ)*C - (s:ℤ)*E) * v : ℤ) : ZMod (b*y*s*r)) := by
    rw [Int.cast_mul, Int.cast_natCast, show (v : ZMod (b*y*s*r)) = _ from
      ZMod.natCast_zmod_val ((t : ZMod (b*y*s*r))⁻¹)]
  rw [he, phase_char]
  have hb := Nat.pos_of_mul_pos_right hby
  have hy := Nat.pos_of_mul_pos_left hby
  dsimp only [v]
  push_cast
  congr 1
  field_simp
  ring

end Slope
end
