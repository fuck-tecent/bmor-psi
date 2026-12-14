import Conjectures.Goldbach.Anon03Single.AsDefs

namespace ASingle.Atypical
open Finset

private lemma count_class {m : ℕ} (hm : 0 < m) (a T r : ℕ) :
    |(((Ico a (a+T)).filter fun n => n ≡ r [MOD m]).card:ℝ) - (T:ℝ)/m| ≤ 1 := by
  let S := (Ico a (a+T)).filter fun n => n ≡ r [MOD m]
  let x : ℚ := ((a:ℚ) - r) / m
  let y : ℚ := (((a+T:ℕ):ℚ) - r) / m
  have he : y - x = (T:ℚ) / m := by
    unfold x y
    push_cast
    ring
  have hxy : x ≤ y := sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ (T:ℚ)/m))
  have hcard : (S.card:ℤ) = ⌈y⌉ - ⌈x⌉ := by
    rw [show (S.card:ℤ) = max (⌈y⌉ - ⌈x⌉) 0 from Nat.Ico_filter_modEq_card a (a+T) hm r]
    exact max_eq_left (sub_nonneg.mpr (Int.ceil_mono hxy))
  have hc : (S.card:ℚ) = (⌈y⌉:ℚ) - ⌈x⌉ := by exact_mod_cast hcard
  have hbound : |(S.card:ℚ) - (T:ℚ)/m| ≤ 1 := by
    rw [hc, ← he, abs_le]
    constructor
    · linarith only [Int.le_ceil y, Int.ceil_lt_add_one x]
    · linarith only [Int.le_ceil x, Int.ceil_lt_add_one y]
  change |(S.card:ℝ) - (T:ℝ)/m| ≤ 1
  simpa using (Rat.cast_le (K := ℝ)).mpr hbound

theorem count_ap {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (hc : q.Coprime d) (a T b : ℕ) :
    |(((Ico a (a+T)).filter fun n => n % q = b % q ∧ d ∣ n).card:ℝ) - (T:ℝ)/q/d| ≤ 1 := by
  obtain ⟨r,hq',hd'⟩ := Nat.chineseRemainder hc b 0
  have he : ((Ico a (a+T)).filter fun n => n % q = b % q ∧ d ∣ n) =
      ((Ico a (a+T)).filter fun n => n ≡ r [MOD q*d]) := by
    ext n
    rw [mem_filter, mem_filter, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    refine and_congr_right fun _ => ?_
    change (n ≡ b [MOD q] ∧ d ∣ n) ↔ _
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₁.trans hq'.symm,h₂.trans hd'.symm⟩,
      fun ⟨h₁,h₂⟩ => ⟨h₁.trans hq',h₂.trans hd'⟩⟩
  rw [he, div_div, ← Nat.cast_mul]
  exact count_class (Nat.mul_pos hq hd) a T r

end ASingle.Atypical
