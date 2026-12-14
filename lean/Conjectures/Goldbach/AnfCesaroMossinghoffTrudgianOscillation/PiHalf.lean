import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PiHalfArc

/-!
Certified binary approximations to π / 2, at arbitrary precision.

John Machin's identity uses the arguments 1 / 5 and 1 / 239. The fourth
powers of their denominators are at least 2^9 and 2^31, respectively.
At scale 2^k times 64(k+2), the omitted tail costs at most k+2 units
for each arctangent. Integer rounding of the pairs costs at most another
k+2 units each. After combining the terms we can round to k bits.
-/
namespace CesOsc
namespace PiHalf

variable {r stride : ℕ}

private theorem count_le (k : ℕ) (hs : 9 ≤ stride) : count k stride ≤ k + 2 := by
  change (k + 6) / stride + 1 ≤ k + 2
  have h := (Nat.mul_le_mul_left ((k + 6) / stride) hs).trans
    (Nat.div_mul_le_self (k + 6) stride)
  omega

private theorem denom_large (k : ℕ) (hr : 1 < r) (hs : 9 ≤ stride) (hp : 2 ^ stride ≤ r ^ 4) :
    2 ^ (k + 6) ≤ denom r (2 * count k stride) := by
  let n := count k stride
  have h : k + 6 < stride * n := Nat.lt_mul_div_succ (k + 6) (by omega)
  calc
    2 ^ (k + 6) ≤ 2 ^ (stride * n) := Nat.pow_le_pow_right (by decide) h.le
    _ = (2 ^ stride) ^ n := pow_mul _ _ _
    _ ≤ (r ^ 4) ^ n := Nat.pow_le_pow_left hp n
    _ = r ^ (4 * n) := (pow_mul _ _ _).symm
    _ ≤ r ^ (2 * (2 * n) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ denom r (2 * n) := Nat.le_mul_of_pos_right _ (by omega)

private theorem scaled_arc_error (k : ℕ) (hr : 1 < r) (hs : 9 ≤ stride)
    (hp : 2 ^ stride ≤ r ^ 4) :
    |(scale k : ℝ) * Real.arctan (r : ℝ)⁻¹ - (arc r (scale k) (count k stride) : ℝ)| ≤
      2 * ((k : ℝ) + 2) := by
  apply (arc_bound hr _ _).trans
  rw [two_mul ((k : ℝ) + 2)]
  refine add_le_add ?_ (by exact_mod_cast count_le k hs)
  have hscale : scale k = (k + 2) * 2 ^ (k + 6) := by
    unfold scale guard
    rw [pow_add]
    ring
  have hden := denom_pos (by omega : 0 < r) (2 * count k stride)
  rw [div_le_iff₀ (by exact_mod_cast hden : (0 : ℝ) < denom r (2 * count k stride))]
  rw [hscale]
  exact_mod_cast Nat.mul_le_mul_left (k + 2) (denom_large k hr hs hp)

private theorem trunc_error {x : ℝ} (hx : 0 ≤ x) (m n : ℕ) :
    |x - ((m - n : ℕ) : ℝ)| ≤ |x - ((m : ℝ) - n)| := by
  rcases le_total n m with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,sub_zero,abs_of_nonneg hx]
    have h' : (m : ℝ) ≤ n := by exact_mod_cast h
    exact le_trans (by linarith : x ≤ x - ((m : ℝ) - n)) (le_abs_self _)

/-- The combined truncation and division error is at most half a unit
of the final output scale. -/
theorem raw_bound (k : ℕ) :
    |(scale k : ℝ) * (Real.pi / 2) - (raw k : ℝ)| ≤ (guard k : ℝ) := by
  have ha := scaled_arc_error k (r := 5) (stride := 9) (by decide) (by decide) (by decide)
  have hb := scaled_arc_error k (r := 239) (stride := 31) (by decide) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat] at ha hb
  have hm : (scale k : ℝ) * (Real.pi / 2) =
      8 * ((scale k : ℝ) * Real.arctan 5⁻¹) - 2 * ((scale k : ℝ) * Real.arctan 239⁻¹) := by
    rw [show Real.pi / 2 = 2 * (Real.pi / 4) by ring,
      ← Real.four_mul_arctan_inv_5_sub_arctan_inv_239]
    ring
  unfold raw
  refine (trunc_error (by positivity) _ _).trans ?_
  rw [hm,abs_le]
  unfold guard
  push_cast
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem rounding {x : ℝ} {n g : ℕ} (hg : 0 < g)
    (h : |2 * (g : ℝ) * x - (n : ℝ)| ≤ (g : ℝ)) :
    |x - (((n + g) / (2 * g) : ℕ) : ℝ)| ≤ 1 := by
  let q := (n + g) / (2 * g)
  have h₁ : (q : ℝ) * (2 * (g : ℝ)) ≤ (n : ℝ) + g := by
    exact_mod_cast Nat.div_mul_le_self (n + g) (2 * g)
  have h₂ : (n : ℝ) + g < (q : ℝ) * (2 * (g : ℝ)) + 2 * (g : ℝ) := by
    exact_mod_cast Nat.lt_div_mul_add (a := n + g) (by omega : 0 < 2 * g)
  change |x - (q : ℝ)| ≤ 1
  have hpos : 0 < 2 * (g : ℝ) := by positivity
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_right₀ hpos).mp <;> linarith

end PiHalf

theorem pihalf_bound_scaled (k : ℕ) :
    |(2 : ℝ)^k * (Real.pi / 2) - (pihalf k : ℝ)| ≤ 1 := by
  have h := PiHalf.raw_bound k
  have he : (PiHalf.scale k : ℝ) * (Real.pi / 2) =
      2 * (PiHalf.guard k : ℝ) * ((2 : ℝ)^k * (Real.pi / 2)) := by
    unfold PiHalf.scale
    push_cast
    ring
  rw [he] at h
  exact PiHalf.rounding (by unfold PiHalf.guard; positivity) h

/-- The natural approximation divided by 2^k differs from π / 2 by
at most one unit in the last place. -/
theorem pihalf_bound (k : ℕ) :
    |Real.pi / 2 - (pihalf k : ℝ) / (2 : ℝ)^k| ≤ 1 / (2 : ℝ)^k := by
  have h : 0 < (2 : ℝ)^k := by positivity
  have he := div_le_div_of_nonneg_right (pihalf_bound_scaled k) h.le
  rwa [← abs_of_pos h, ← abs_div, abs_of_pos h, sub_div, mul_div_cancel_left₀ _ h.ne'] at he

/-- The same estimate using the shared fixed-point denominator. -/
theorem pihalf_bound_fixed (k : ℕ) :
    |Real.pi / 2 - (pihalf k : ℝ) / Fixed.S k| ≤ 1 / (Fixed.S k : ℝ) := by
  simpa only [Fixed.S, Nat.cast_pow, Nat.cast_ofNat] using pihalf_bound k

theorem pihalf_bound_scaled_fixed (k : ℕ) :
    |(Fixed.S k : ℝ) * (Real.pi / 2) - (pihalf k : ℝ)| ≤ 1 := by
  simpa only [Fixed.S, Nat.cast_pow, Nat.cast_ofNat] using pihalf_bound_scaled k

/-- The weaker form required by the fixed-point complex phase routine. -/
theorem pihalf_bound_exp (k : ℕ) :
    |Real.pi / 2 - (pihalf k : ℝ) / Fixed.S k| ≤ 10000 / (Fixed.S k : ℝ) :=
  (pihalf_bound_fixed k).trans (div_le_div_of_nonneg_right (by norm_num) (Fixed.cast_S_pos k).le)

end CesOsc
