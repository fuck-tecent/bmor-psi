import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveGeom

/- BrickAuxStarFiveLinear -/
section

/-!
Adapted from the Goldbach-Proofs contributors' module
Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadLinear (Apache-2.0).
Here a fourth coordinate is present, and p ≤ 3 fixes each extremizing
endpoint according to whether its coefficient vanishes. Natural subtraction
can only increase the upper bound on the residual room.
-/
noncomputable section
namespace EXBrick.Star.Five

private theorem corner {lo : ℕ → ℕ} {i p : ℕ} {a : ℝ} (ha : mem lo i a)
    (hp : p ≤ 3) (y r : ℕ) :
    ((2400+(y:ℝ))*r - p*800) * (10^6*a) ≤
      (2400+(y:ℝ))*r*lo (i+1) - p*800*edge lo i r := by
  unfold edge
  by_cases hr : r = 0
  · rw [ite_eq_left hr, hr, Nat.cast_zero, mul_zero, zero_mul, zero_sub, zero_sub, neg_mul, neg_le_neg_iff]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [ha.1]
  · rw [ite_eq_right hr, ← sub_mul]
    have h₁ : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    have h₃ : (p:ℝ) ≤ 3 := by exact_mod_cast hp
    apply mul_le_mul_of_nonneg_left (by linarith only [ha.2])
    linarith only [h₁, h₃, mul_nonneg (Nat.cast_nonneg (α := ℝ) y) (Nat.cast_nonneg r)]

private theorem room_le (i j k l : ℕ) :
    594900-(i:ℝ)-j-k-l ≤ ((594900-i-j-k-l:ℕ):ℝ) := by
  have hn : (594900:ℕ) ≤ (594900-i-j-k-l)+i+j+k+l := by omega
  have hr := (Nat.cast_le (α := ℝ)).mpr hn
  push_cast at hr
  linarith only [hr]

theorem lin_sound {lo : ℕ → ℕ} {i j k l y r s u v p B : ℕ} {a b c d t : ℝ}
    (ha : mem lo i a) (hb : mem lo j b) (hc : mem lo k c) (hd : mem lo l d)
    (htd : t ≤ d) (ht : (y:ℝ)/800*t ≤ 0.5949-a-b-c-d-3*t) (hp : p ≤ 3)
    (h : lin lo i j k l y r s u v p B = true) :
    r*a+s*b+u*c+v*d+p*t ≤ (B:ℝ)/10^6 := by
  simp only [lin, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · have he := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at he
    have h₁ := mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg (α := ℝ) r)
    have h₂ := mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg (α := ℝ) s)
    have h₃ := mul_le_mul_of_nonneg_left hc.2 (Nat.cast_nonneg (α := ℝ) u)
    have h₄ := mul_le_mul_of_nonneg_left hd.2 (Nat.cast_nonneg (α := ℝ) v)
    have h₅ := mul_le_mul_of_nonneg_left (htd.trans hd.2) (Nat.cast_nonneg (α := ℝ) p)
    linarith only [he, h₁, h₂, h₃, h₄, h₅]
  · have he := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at he
    have hw := mul_le_mul_of_nonneg_left
      (room_le (edge lo i r) (edge lo j s) (edge lo k u) (edge lo l v))
      (show 0 ≤ (p:ℝ)*800 by positivity)
    have hT := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) p)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2400+(y:ℝ) by positivity)
    linarith only [he, hw, hT, corner ha hp y r, corner hb hp y s,
      corner hc hp y u, corner hd hp y v]

end EXBrick.Star.Five
end

end
