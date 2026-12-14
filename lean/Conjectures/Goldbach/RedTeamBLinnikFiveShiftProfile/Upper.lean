import Conjectures.Goldbach.RedTeamBLinnikFiveShiftProfile.PairUpper
import Conjectures.Goldbach.RedTeamBLinnikFiveShiftProfile.Multipliers

/- Adapted from wzharies, BlueLinnikFiveShortSecondMoment (56bc7cdb9),
using the order-compatible version of the multiplier estimate. -/

open Five.PairUpper Finset in
theorem ShiftProfile.upper : (by
  classical
  exact
    let w := fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0
    let R := fun m : ℕ => ∑ p ∈ Finset.range (m+1), w p*w (m-p)
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
    let L := Nat.log 2 n / 20
    let D := ((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2^j)
    ∑ d ∈ D.filter (fun d => d < n), (R (n-d))^2 ≤ K*(n:ℝ)^2*(L:ℝ)^5) := by
  classical
  intro w R
  obtain ⟨B, hB, hb⟩ := uniform
  obtain ⟨C,hC,X,hX,hD⟩ := ShiftProfile.multiplier_sq
  refine ⟨B^2*C, by positivity, X, hX, ?_⟩
  intro n hn he L D
  let A := D.filter (fun d => d < n)
  have hs : ∑ d ∈ A, (correction (n-d))^2 ≤ C*(A.card:ℝ) := hD n hn he
  have hcard : A.card ≤ L^5 := by
    calc
      _ ≤ D.card := card_filter_le _ _
      _ ≤ ((Icc 1 L).powersetCard 5).card := card_image_le
      _ = L.choose 5 := by rw [card_powersetCard]; simp
      _ ≤ _ := Nat.choose_le_pow _ _
  have hs' := hs.trans (mul_le_mul_of_nonneg_left
    (show (A.card:ℝ) ≤ (L:ℝ)^5 by exact_mod_cast hcard) hC.le)
  have pe (d) (hd : d ∈ A) : Even (n-d) := by
    obtain ⟨J, hJ, rfl⟩ := mem_image.mp (mem_filter.mp hd).1
    apply even_iff_two_dvd.mpr
    have hsum : 2 ∣ ∑ j ∈ J, (2:ℕ)^j := by
      refine Finset.dvd_sum fun j hj => dvd_pow_self 2 ?_
      have := (mem_Icc.mp ((mem_powersetCard.mp hJ).1 hj)).1
      omega
    have hn2 := even_iff_two_dvd.mp he
    omega
  calc
    _ ≤ ∑ d ∈ A, (B * (n:ℝ))^2 * (correction (n-d))^2 := by
      refine sum_le_sum fun d hd => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (conv_nn _) (hb n (n-d) (by omega) (Nat.sub_le n d) (pe d hd)) 2
    _ = (B * (n:ℝ))^2 * ∑ d ∈ A, (correction (n-d))^2 := by rw [mul_sum]
    _ ≤ (B * (n:ℝ))^2 * (C * (L:ℝ)^5) := mul_le_mul_of_nonneg_left hs' (sq_nonneg _)
    _ = _ := by ring
