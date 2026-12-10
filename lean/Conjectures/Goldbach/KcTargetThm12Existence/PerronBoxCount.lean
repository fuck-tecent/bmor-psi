import Mathlib

-- From PerronBoxCount.
section

namespace KcSieveInterior

open Finset

/-- Count products of two given dyadic scales, including each representing pair. -/
def boxWindowCount (M R lo hi : ℕ) : ℕ :=
  ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc R (2 * R),
    if lo ≤ m * r ∧ m * r ≤ hi then 1 else 0

private theorem boxWindowCount_le_left {M R lo hi : ℕ} (hM : 0 < M) :
    boxWindowCount M R lo hi ≤ (hi - lo) + M := by
  unfold boxWindowCount
  have hFibre : ∀ m ∈ Finset.Ioc M (2 * M),
      (∑ r ∈ Finset.Ioc R (2 * R), if lo ≤ m * r ∧ m * r ≤ hi then 1 else 0) ≤ (hi - lo) / M + 1 := by
    intro m hm
    let A := (Finset.Ioc R (2 * R)).filter fun r => lo ≤ m * r ∧ m * r ≤ hi
    have hcount : (∑ r ∈ Finset.Ioc R (2 * R), if lo ≤ m * r ∧ m * r ≤ hi then 1 else 0) = A.card := by
      simp [A]
    rw [hcount]
    by_cases he : A.Nonempty
    · let r₀ := A.min' he
      have hr₀ : r₀ ∈ A := Finset.min'_mem _ _
      have hlow := (Finset.mem_filter.mp hr₀).2.1
      have hsub : A ⊆ Finset.Icc r₀ (r₀ + (hi - lo) / M) := by
        intro r hr
        have hr0 : r₀ ≤ r := A.min'_le r hr
        have hhigh := (Finset.mem_filter.mp hr).2.2
        have hmult : M * (r - r₀) ≤ hi - lo := by
          calc
            M * (r - r₀) ≤ m * (r - r₀) := Nat.mul_le_mul_right _ (Finset.mem_Ioc.mp hm).1.le
            _ = m * r - m * r₀ := Nat.mul_sub_left_distrib _ _ _
            _ ≤ hi - lo := by omega
        have hdiv : r - r₀ ≤ (hi - lo) / M :=
          (Nat.le_div_iff_mul_le hM).2 (by rwa [Nat.mul_comm])
        exact Finset.mem_Icc.mpr ⟨hr0, by omega⟩
      exact (Finset.card_le_card hsub).trans_eq (by simp [Nat.card_Icc, Nat.add_assoc])
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  calc
    _ ≤ ∑ _m ∈ Finset.Ioc M (2 * M), ((hi - lo) / M + 1) := Finset.sum_le_sum hFibre
    _ = M * ((hi - lo) / M + 1) := by
      have hcard : (Finset.Ioc M (2 * M)).card = M := by rw [Nat.card_Ioc]; omega
      simp [hcard]
    _ ≤ (hi - lo) + M := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm M ((hi - lo) / M)]
      exact Nat.add_le_add_right (Nat.div_mul_le_self (hi - lo) M) M

/-- Fixing the shorter coordinate bounds the number of product pairs by the
window length plus that coordinate's number of choices. -/
theorem boxWindowCount_le {M R lo hi : ℕ} (hM : 0 < M) (hR : 0 < R) :
    boxWindowCount M R lo hi ≤ (hi - lo) + min M R := by
  have hsymm : boxWindowCount M R lo hi = boxWindowCount R M lo hi := by
    unfold boxWindowCount
    rw [Finset.sum_comm]
    simp only [Nat.mul_comm]
  rcases le_total M R with h | h
  · simpa only [min_eq_left h] using boxWindowCount_le_left (R := R) (lo := lo) (hi := hi) hM
  · simpa only [min_eq_right h] using hsymm.trans_le (boxWindowCount_le_left hR)

theorem boxWindowCount_eq_real_sum (M R lo hi : ℕ) :
    (boxWindowCount M R lo hi : ℝ) = ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc R (2 * R),
      if lo ≤ m * r ∧ m * r ≤ hi then (1 : ℝ) else 0 := by
  simp [boxWindowCount]

end KcSieveInterior

end

-- From PerronLogDistance.
section

namespace KcSieveInterior

private theorem log_lower_of_order {y a δ X : ℝ} (ha : 0 < a) (hay : a ≤ y)
    (hX : y ≤ X) (_hδ : 0 ≤ δ) (hdist : δ ≤ y - a) :
    δ / X ≤ Real.log (y / a) := by
  have hy : 0 < y := ha.trans_le hay
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hy ha)
  rw [inv_div] at hlog
  calc
    δ / X ≤ (y - a) / X := div_le_div_of_nonneg_right hdist (hy.trans_le hX).le
    _ ≤ (y - a) / y := div_le_div_of_nonneg_left (sub_nonneg.mpr hay) hy hX
    _ = 1 - a / y := by field_simp
    _ ≤ Real.log (y / a) := hlog

/-- A multiplicative distance admits a lower bound from the additive distance
when both inputs stay in the bounded product range. -/
theorem abs_log_lower_of_distance {y a δ X : ℝ} (hy : 0 < y) (ha : 0 < a)
    (hyX : y ≤ X) (haX : a ≤ X) (hδ : 0 ≤ δ) (hdist : δ ≤ |y - a|) :
    δ / X ≤ |Real.log (y / a)| := by
  rcases le_total a y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hdist
    exact (log_lower_of_order ha h hyX hδ hdist).trans (le_abs_self _)
  · have hdist' : δ ≤ a - y := by simpa [abs_of_nonpos (sub_nonpos.mpr h)] using hdist
    have h := log_lower_of_order hy h haX hδ hdist'
    have heq : Real.log (a / y) = - Real.log (y / a) := by rw [← Real.log_inv, inv_div]
    exact h.trans (heq.le.trans (neg_le_abs _))

/-- Outside a natural width-`d` window around `w`, both half-integer shifts
are at least `d/2` away. -/
theorem dist_half_ge_of_outside {y w d : ℕ} (hd : 1 ≤ d) {e : ℝ} (he : |e| ≤ 1 / 2)
    (hout : ¬ (w - d ≤ y ∧ y ≤ w + d)) :
    (d : ℝ) / 2 ≤ |(y : ℝ) - ((w : ℝ) + e)| := by
  push Not at hout
  have hdist : (d : ℝ) ≤ |(y : ℝ) - (w : ℝ)| := by
    by_cases h : w - d ≤ y
    · specialize hout h
      have h' : (w : ℝ) + (d : ℝ) ≤ (y : ℝ) := by exact_mod_cast hout.le
      linarith [le_abs_self ((y : ℝ) - (w : ℝ))]
    · have h' : (y : ℝ) + (d : ℝ) ≤ (w : ℝ) := by exact_mod_cast show y + d ≤ w by omega
      linarith [neg_le_abs ((y : ℝ) - (w : ℝ))]
  have htri : |(y : ℝ) - (w : ℝ)| ≤ |(y : ℝ) - ((w : ℝ) + e)| + |e| := by
    calc
      |(y : ℝ) - (w : ℝ)| = |((y : ℝ) - ((w : ℝ) + e)) + e| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

end KcSieveInterior

end
