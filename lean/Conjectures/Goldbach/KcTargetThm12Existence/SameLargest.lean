import Conjectures.Goldbach.KcTargetThm12Existence.SameLargestSum
import Conjectures.Goldbach.KcTargetThm12Existence.SameLargestApproximation
import Conjectures.Goldbach.KcTargetThm12Existence.SameLargestFibre

namespace KcSameLargest

/-- The `(4Y)^(1/3)` envelope in (C.24) fits the rational powers in the
undivided counting estimate. -/
theorem small_scale_envelope (Y : ℝ) (hY : 1 ≤ Y) :
    (4 * Y) ^ (1 / 3 : ℝ) ≤ 2 * Y ^ (17 / 50 : ℝ) := by
  have h₄ : (4 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
    calc
      _ ≤ ((2 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
  rw [Real.mul_rpow (by norm_num) (zero_le_one.trans hY)]
  exact mul_le_mul h₄ (Real.rpow_le_rpow_of_exponent_le hY (by norm_num))
    (by positivity) (by norm_num)

/-- Appendix C.5, with the strip count and the frame identities from C.4 as inputs.
The finite fibre at each second position consists of the allowed `(e', s)` pairs. -/
theorem same_largest_count {Z : Type*} (Positions : Finset Z)
    (fibres : Z → Finset (ℕ × ℕ)) (u j : Z → ℤ) (x : Z → ℕ × ℕ → ℤ)
    (Y φ K : ℝ) (hY : 1 ≤ Y) (hK : 0 ≤ K)
    (e b b' : ℕ) (he : 0 < e) (hb' : 0 < b') (hcop : e.Coprime b')
    (heSize : (e : ℝ) ≤ (4 * Y) ^ (1 / 3 : ℝ))
    (hgSize : (b.gcd b' : ℝ) ≤ (4 * Y) ^ (1 / 3 : ℝ))
    (hstrong : StrongAt Y ((e : ℝ) * φ))
    (hu : ∀ z ∈ Positions, u z ≠ 0 ∧ |(u z : ℝ)| ≤ 144 * (e : ℝ) * Y)
    (hstrip : ∀ T : ℝ, 0 ≤ T →
      ((Positions.filter (fun z => |(u z : ℝ)| ≤ T)).card : ℝ) ≤ 2 + K * T / Y)
    (hprimitive : ∀ z ∈ Positions, Int.gcd (u z) (j z) = 1)
    (hτz : ∀ z ∈ Positions, (1 : ℝ) / 16 ≤ (j z : ℝ) + (u z : ℝ) * φ ∧
      (j z : ℝ) + (u z : ℝ) * φ ≤ 16)
    (hE : ∀ z ∈ Positions, ∀ p ∈ fibres z,
      (e : ℝ) / 2 ≤ (p.1 : ℝ) ∧ p.1 < 2 * e ∧ e.Coprime (p.1 * b') ∧ p.1.Coprime (e * b))
    (hs : ∀ z ∈ Positions, ∀ p ∈ fibres z, (p.2 : ℝ) ≤ 4 * Y / e)
    (hτv : ∀ z ∈ Positions, ∀ p ∈ fibres z,
      (1 : ℝ) / 16 ≤ (x z p : ℝ) + ((b : ℝ) - (p.1 : ℝ) * p.2) * e * φ ∧
      (x z p : ℝ) + ((b : ℝ) - (p.1 : ℝ) * p.2) * e * φ ≤ 16)
    (hEq : ∀ z ∈ Positions, ∀ p ∈ fibres z, u z * x z p =
      j z * (e : ℤ) * b - (p.1 : ℤ) * b' + (1 - j z) * e * (p.1 : ℤ) * p.2) :
    ∑ z ∈ Positions, ((fibres z).card : ℝ) ≤
      20000 * (K + 2) * (Y ^ (19 / 20 : ℝ) + Y / e) := by
  have heR : 1 ≤ (e : ℝ) := by exact_mod_cast he
  let U := fun z => |(u z : ℝ)|
  let ratio := fun z => (Int.gcd (u z) (j z - 1) : ℝ) / U z
  let τz := fun z => (j z : ℝ) + (u z : ℝ) * φ
  let τv := fun z p => (x z p : ℝ) + ((b : ℝ) - (p.1 : ℝ) * p.2) * e * φ
  refine sum_same_largest Positions U ratio (fun z => ((fibres z).card : ℝ)) Y
    (e : ℝ) (b.gcd b' : ℝ) K hY heR (Nat.cast_nonneg _) hK
    (heSize.trans (small_scale_envelope Y hY)) (hgSize.trans (small_scale_envelope Y hY))
    (fun z hz => ⟨abs_pos.mpr (Int.cast_ne_zero.mpr (hu z hz).1), (hu z hz).2⟩)
    hstrip ?_ ?_ ?_ ?_
  · intro z hz hsmall
    have hzSep : (Y ^ (-51 / 100 : ℝ)) / e ≤ |τz z - 1| :=
      (sep_from_one Y φ e he (u z) (j z) (hu z hz).1
        (hsmall.trans (Real.rpow_le_rpow_of_exponent_le hY (by norm_num))) hstrong).le
    refine card_small_fibre (fibres z) Y hY e b b' he (u z) (τz z) (τv z) hsmall hzSep
      (fun p hp => ⟨(hE z hz p hp).1, (hE z hz p hp).2.1⟩)
      (fun p hp => ⟨by linarith [(hτv z hz p hp).1], (hτv z hz p hp).2⟩) ?_
    intro p hp
    have hEqR := congrArg (fun t : ℤ => (t : ℝ)) (hEq z hz p hp)
    push_cast at hEqR
    dsimp only [τz, τv]
    linear_combination hEqR
  · intro z hz _
    exact card_large_fibre (fibres z) Y hY e b b' he hb' (u z) (j z) (hu z hz).1
      (hprimitive z hz) (x z) hcop
      (fun p hp => ⟨(hE z hz p hp).2.1.le, (hE z hz p hp).2.2⟩)
      (hs z hz) (hEq z hz)
  · intro z hz
    have huPos : 0 < U z := abs_pos.mpr (Int.cast_ne_zero.mpr (hu z hz).1)
    refine (div_le_one huPos).mpr ?_
    have hD : (Int.gcd (u z) (j z - 1) : ℤ) ∣ u z := Int.gcd_dvd_left ..
    have hm := Int.natAbs_le_of_dvd_ne_zero hD (hu z hz).1
    simp only [Int.natAbs_natCast] at hm
    have hReal : (Int.gcd (u z) (j z - 1) : ℝ) ≤ ((u z).natAbs : ℝ) := by exact_mod_cast hm
    exact hReal.trans_eq (by dsimp [U]; rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs])
  · intro z hz
    exact fun hlarge => gcd_ratio_of_large Y φ hY e he (u z) (j z) (hu z hz).1
      hlarge (hτz z hz) hstrong

end KcSameLargest
