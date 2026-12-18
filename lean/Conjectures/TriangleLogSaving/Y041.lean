import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Y041Aux

private lemma sum_Ico_shift (a : ℕ → ℝ) (M p q : ℕ) :
    ∑ i ∈ Finset.Ico (M + p) (M + q), a i = ∑ i ∈ Finset.Ico p q, a (M + i) := by
  have hbij : Finset.Ico (M + p) (M + q) = (Finset.Ico p q).image (fun i => M + i) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x - M, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; omega
  rw [hbij, Finset.sum_image (fun x _ y _ h => by omega)]

private lemma sum_Ico_split (a : ℕ → ℝ) {p m q : ℕ} (hpm : p ≤ m) (hmq : m ≤ q) :
    ∑ i ∈ Finset.Ico p q, a i =
      (∑ i ∈ Finset.Ico p m, a i) + (∑ i ∈ Finset.Ico m q, a i) := by
  have hunion : Finset.Ico p q = Finset.Ico p m ∪ Finset.Ico m q := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico p m) (Finset.Ico m q) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1 hx2
    omega
  rw [hunion, Finset.sum_union hdisj]

private lemma sum_Ico_block (a : ℕ → ℝ) (m len : ℕ) :
    ∑ i ∈ Finset.Ico (m * len) ((m + 1) * len), a i =
      ∑ r ∈ Finset.range len, a (m * len + r) := by
  have hbij : Finset.Ico (m * len) ((m + 1) * len) =
      (Finset.range len).image (fun r => m * len + r) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨x - m * len, ?_, by omega⟩
      have : (m + 1) * len = m * len + len := by ring
      omega
    · rintro ⟨r, hr, rfl⟩
      have : (m + 1) * len = m * len + len := by ring
      omega
  rw [hbij, Finset.sum_image (fun x _ y _ h => by omega)]

private lemma shift_hyp {L : ℕ} {a B : ℕ → ℝ}
    (hblk : ∀ j : ℕ, j ≤ L + 1 → ∀ m : ℕ, m < 2 ^ (L + 1 - j) →
      |∑ r ∈ Finset.range (2 ^ j), a (m * 2 ^ j + r)| ≤ B j) :
    ∀ j : ℕ, j ≤ L → ∀ m : ℕ, m < 2 ^ (L - j) →
      |∑ r ∈ Finset.range (2 ^ j), a (2 ^ L + (m * 2 ^ j + r))| ≤ B j := by
  intro j hj m hm
  have hpow : 2 ^ L = 2 ^ (L - j) * 2 ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have hpow2 : 2 ^ (L + 1 - j) = 2 ^ (L - j) + 2 ^ (L - j) := by
    rw [show L + 1 - j = (L - j) + 1 by omega, pow_succ]; ring
  have hidx : ∀ r, 2 ^ L + (m * 2 ^ j + r) = (2 ^ (L - j) + m) * 2 ^ j + r := by
    intro r; rw [hpow]; ring
  simp_rw [hidx]
  exact hblk j (by omega) (2 ^ (L - j) + m) (by omega)

private lemma left_hyp {L : ℕ} {a B : ℕ → ℝ}
    (hblk : ∀ j : ℕ, j ≤ L + 1 → ∀ m : ℕ, m < 2 ^ (L + 1 - j) →
      |∑ r ∈ Finset.range (2 ^ j), a (m * 2 ^ j + r)| ≤ B j) :
    ∀ j : ℕ, j ≤ L → ∀ m : ℕ, m < 2 ^ (L - j) →
      |∑ r ∈ Finset.range (2 ^ j), a (m * 2 ^ j + r)| ≤ B j := by
  intro j hj m hm
  have hpow2 : 2 ^ (L + 1 - j) = 2 ^ (L - j) + 2 ^ (L - j) := by
    rw [show L + 1 - j = (L - j) + 1 by omega, pow_succ]; ring
  exact hblk j (by omega) m (by omega)

private lemma prefix_bound :
    ∀ (L : ℕ) (a B : ℕ → ℝ),
      (∀ j : ℕ, j ≤ L → 0 ≤ B j) →
      (∀ j : ℕ, j ≤ L → ∀ m : ℕ, m < 2 ^ (L - j) →
        |∑ r ∈ Finset.range (2 ^ j), a (m * 2 ^ j + r)| ≤ B j) →
      ∀ q : ℕ, q < 2 ^ L →
        |∑ i ∈ Finset.Ico 0 q, a i| ≤ ∑ j ∈ Finset.range L, B j := by
  intro L
  induction L with
  | zero =>
    intro a B _ _ q hq
    have hq0 : q = 0 := by omega
    subst hq0; simp
  | succ L ih =>
    intro a B hB hblk q hq
    have hpow : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [pow_succ]; ring
    by_cases hqL : q < 2 ^ L
    · have h1 := ih a B (fun j hj => hB j (by omega)) (left_hyp hblk) q hqL
      rw [Finset.sum_range_succ]
      have hBL : 0 ≤ B L := hB L (by omega)
      linarith
    · push Not at hqL
      rw [sum_Ico_split a (Nat.zero_le (2 ^ L)) hqL]
      have htri := abs_add_le (∑ i ∈ Finset.Ico 0 (2 ^ L), a i) (∑ i ∈ Finset.Ico (2 ^ L) q, a i)
      have hleft : |∑ i ∈ Finset.Ico 0 (2 ^ L), a i| ≤ B L := by
        have hrew : Finset.Ico 0 (2 ^ L) = Finset.Ico (0 * 2 ^ L) ((0 + 1) * 2 ^ L) := by simp
        rw [hrew, sum_Ico_block]
        have hlt : 0 < 2 ^ (L + 1 - L) := by positivity
        exact hblk L (by omega) 0 hlt
      have hright : |∑ i ∈ Finset.Ico (2 ^ L) q, a i| ≤ ∑ j ∈ Finset.range L, B j := by
        have hrew : Finset.Ico (2 ^ L) q = Finset.Ico (2 ^ L + 0) (2 ^ L + (q - 2 ^ L)) := by
          rw [add_zero, Nat.add_sub_of_le hqL]
        rw [hrew, sum_Ico_shift]
        exact ih (fun i => a (2 ^ L + i)) B (fun j hj => hB j (by omega)) (shift_hyp hblk)
          (q - 2 ^ L) (by omega)
      rw [Finset.sum_range_succ]
      linarith

private lemma suffix_bound :
    ∀ (L : ℕ) (a B : ℕ → ℝ),
      (∀ j : ℕ, j ≤ L → 0 ≤ B j) →
      (∀ j : ℕ, j ≤ L → ∀ m : ℕ, m < 2 ^ (L - j) →
        |∑ r ∈ Finset.range (2 ^ j), a (m * 2 ^ j + r)| ≤ B j) →
      ∀ p : ℕ, 0 < p → p ≤ 2 ^ L →
        |∑ i ∈ Finset.Ico p (2 ^ L), a i| ≤ ∑ j ∈ Finset.range L, B j := by
  intro L
  induction L with
  | zero =>
    intro a B _ _ p hp1 hp2
    have hp : p = 1 := by omega
    subst hp; simp
  | succ L ih =>
    intro a B hB hblk p hp1 hp2
    have hpow : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [pow_succ]; ring
    by_cases hpL : 2 ^ L < p
    · have hrew : Finset.Ico p (2 ^ (L + 1)) =
          Finset.Ico (2 ^ L + (p - 2 ^ L)) (2 ^ L + 2 ^ L) := by
        rw [Nat.add_sub_of_le hpL.le, ← hpow]
      rw [hrew, sum_Ico_shift]
      have h1 := ih (fun i => a (2 ^ L + i)) B (fun j hj => hB j (by omega)) (shift_hyp hblk)
        (p - 2 ^ L) (by omega) (by omega)
      rw [Finset.sum_range_succ]
      have hBL : 0 ≤ B L := hB L (by omega)
      linarith
    · push Not at hpL
      have hright_blk : |∑ i ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)), a i| ≤ B L := by
        have hrew : Finset.Ico (2 ^ L) (2 ^ (L + 1)) =
            Finset.Ico (1 * 2 ^ L) ((1 + 1) * 2 ^ L) := by
          congr 1; · ring
          · rw [pow_succ]; ring
        rw [hrew, sum_Ico_block]
        have hlt : 1 < 2 ^ (L + 1 - L) := by
          rw [show L + 1 - L = 1 by omega]; norm_num
        exact hblk L (by omega) 1 hlt
      by_cases hpeq : p = 2 ^ L
      · subst hpeq
        rw [Finset.sum_range_succ]
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range L, B j :=
          Finset.sum_nonneg fun j hj => hB j (by simp only [Finset.mem_range] at hj; omega)
        linarith
      · rw [sum_Ico_split a hpL (by omega)]
        have htri := abs_add_le (∑ i ∈ Finset.Ico p (2 ^ L), a i)
          (∑ i ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)), a i)
        have hleft := ih a B (fun j hj => hB j (by omega)) (left_hyp hblk) p hp1 hpL
        rw [Finset.sum_range_succ]
        linarith

private lemma main_bound :
    ∀ (L : ℕ) (a B : ℕ → ℝ),
      (∀ j : ℕ, j ≤ L → 0 ≤ B j) →
      (∀ j : ℕ, j ≤ L → ∀ m : ℕ, m < 2 ^ (L - j) →
        |∑ r ∈ Finset.range (2 ^ j), a (m * 2 ^ j + r)| ≤ B j) →
      ∀ p q : ℕ, p ≤ q → q ≤ 2 ^ L →
        |∑ i ∈ Finset.Ico p q, a i| ≤ 2 * ∑ j ∈ Finset.range (L + 1), B j := by
  intro L
  induction L with
  | zero =>
    intro a B hB hblk p q hpq hq
    have hB0 : 0 ≤ B 0 := hB 0 le_rfl
    have hcases : p = q ∨ (p = 0 ∧ q = 1) := by omega
    rcases hcases with rfl | ⟨rfl, rfl⟩
    · simp; linarith
    · have h1 : Finset.Ico 0 1 = Finset.Ico (0 * 2 ^ 0) ((0 + 1) * 2 ^ 0) := by simp
      rw [h1, sum_Ico_block]
      have h0 := hblk 0 le_rfl 0 (by norm_num)
      have hr : ∑ j ∈ Finset.range (0 + 1), B j = B 0 := by simp
      rw [hr]
      linarith
  | succ L ih =>
    intro a B hB hblk p q hpq hq
    have hpow : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [pow_succ]; ring
    have hBL1 : 0 ≤ B (L + 1) := hB (L + 1) le_rfl
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (L + 1), B j :=
      Finset.sum_nonneg fun j hj => hB j (by simp only [Finset.mem_range] at hj; omega)
    by_cases hqL : q ≤ 2 ^ L
    · have h1 := ih a B (fun j hj => hB j (by omega)) (left_hyp hblk) p q hpq hqL
      rw [Finset.sum_range_succ]
      linarith
    · push Not at hqL
      by_cases hpL : 2 ^ L ≤ p
      · have hrew : Finset.Ico p q =
            Finset.Ico (2 ^ L + (p - 2 ^ L)) (2 ^ L + (q - 2 ^ L)) := by
          congr 1 <;> omega
        rw [hrew, sum_Ico_shift]
        have h1 := ih (fun i => a (2 ^ L + i)) B (fun j hj => hB j (by omega)) (shift_hyp hblk)
          (p - 2 ^ L) (q - 2 ^ L) (by omega) (by omega)
        rw [Finset.sum_range_succ]
        linarith
      · push Not at hpL
        rw [sum_Ico_split a hpL.le hqL.le]
        have htri := abs_add_le (∑ i ∈ Finset.Ico p (2 ^ L), a i) (∑ i ∈ Finset.Ico (2 ^ L) q, a i)
        have hleft : |∑ i ∈ Finset.Ico p (2 ^ L), a i| ≤ ∑ j ∈ Finset.range (L + 1), B j := by
          by_cases hp0 : p = 0
          · subst hp0
            have hrew : Finset.Ico 0 (2 ^ L) = Finset.Ico (0 * 2 ^ L) ((0 + 1) * 2 ^ L) := by simp
            rw [hrew, sum_Ico_block]
            have hlt : 0 < 2 ^ (L + 1 - L) := by positivity
            have h1 := hblk L (by omega) 0 hlt
            rw [Finset.sum_range_succ]
            have hnn : 0 ≤ ∑ j ∈ Finset.range L, B j :=
              Finset.sum_nonneg fun j hj => hB j (by simp only [Finset.mem_range] at hj; omega)
            linarith
          · have h1 := suffix_bound L a B (fun j hj => hB j (by omega)) (left_hyp hblk)
              p (by omega) hpL.le
            rw [Finset.sum_range_succ]
            have hBL : 0 ≤ B L := hB L (by omega)
            linarith
        have hright : |∑ i ∈ Finset.Ico (2 ^ L) q, a i| ≤ ∑ j ∈ Finset.range (L + 1), B j := by
          by_cases hqtop : q = 2 ^ (L + 1)
          · subst hqtop
            have hrew : Finset.Ico (2 ^ L) (2 ^ (L + 1)) =
                Finset.Ico (1 * 2 ^ L) ((1 + 1) * 2 ^ L) := by
              congr 1; · ring
              · rw [pow_succ]; ring
            rw [hrew, sum_Ico_block]
            have hlt : 1 < 2 ^ (L + 1 - L) := by
              rw [show L + 1 - L = 1 by omega]; norm_num
            have h1 := hblk L (by omega) 1 hlt
            rw [Finset.sum_range_succ]
            have hnn : 0 ≤ ∑ j ∈ Finset.range L, B j :=
              Finset.sum_nonneg fun j hj => hB j (by simp only [Finset.mem_range] at hj; omega)
            linarith
          · have hrew : Finset.Ico (2 ^ L) q =
                Finset.Ico (2 ^ L + 0) (2 ^ L + (q - 2 ^ L)) := by
              rw [add_zero, Nat.add_sub_of_le hqL.le]
            rw [hrew, sum_Ico_shift]
            have h1 := prefix_bound L (fun i => a (2 ^ L + i)) B
              (fun j hj => hB j (by omega)) (shift_hyp hblk) (q - 2 ^ L) (by omega)
            rw [Finset.sum_range_succ]
            have hBL : 0 ≤ B L := hB L (by omega)
            linarith
        rw [Finset.sum_range_succ]
        linarith

end Y041Aux

theorem Conjectures.TriangleLogSaving.Y041 : (∀ (L : ℕ) (a : ℕ → ℝ) (B : ℕ → ℝ),
  (∀ j : ℕ, j ≤ L → 0 ≤ B j) →
  (∀ j : ℕ, j ≤ L → ∀ m : ℕ, m < 2 ^ (L - j) →
    |∑ r ∈ Finset.range (2 ^ j), a (m * 2 ^ j + r)| ≤ B j) →
  ∀ p q : ℕ, p ≤ q → q ≤ 2 ^ L →
    |∑ i ∈ Finset.Ico p q, a i| ≤ 2 * ∑ j ∈ Finset.range (L + 1), B j) :=
  Y041Aux.main_bound
