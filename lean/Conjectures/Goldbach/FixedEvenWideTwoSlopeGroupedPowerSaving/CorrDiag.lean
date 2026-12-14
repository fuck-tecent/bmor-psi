import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.CorrDefs
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.CellCong

/-! On the diagonal all the congruences at a fixed shift test divisibility
of a single nonzero integer, so the uniform divisor bound controls the line. -/

open Finset
namespace Slope.Data

variable {p : Data}

private lemma absorb (hp : p.OK) (e : ℕ) {c : ℝ} (hc : c ≤ 20) :
    c * p.X ^ e ≤ p.X ^ (e+1) := by
  rw [pow_succ']
  have hx := hp.big
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)

private lemma val_size (hp : p.OK) {u n k : ℕ} (hu : u ∈ p.U)
    (hn : n ∈ p.ys u) (hk : k < 2 * p.D) :
    ((p.val n (p.m0 u n + p.q u * k)).natAbs : ℝ) ≤ p.X ^ 200000 := by
  have hx := hp.big
  have h0 : 0 ≤ p.X := by linarith
  have h1 : 1 ≤ p.X := by linarith
  have hm : ((p.m0 u n + p.q u * k : ℕ) : ℝ) ≤ p.X ^ 40002 := by
    have hle : p.m0 u n + p.q u * k ≤ p.q u * (2 * p.D) := by
      apply le_trans _ (Nat.mul_le_mul_left (p.q u) (show k+1 ≤ 2 * p.D from hk))
      rw [Nat.mul_succ, add_comm]
      exact Nat.add_le_add_left (m0_lt hp hu n).le _
    apply (Nat.cast_le.mpr hle).trans
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_left_comm]
    calc
      _ ≤ 2 * (10 * p.M) := mul_le_mul_of_nonneg_left (hp.q_win u hu).2 (by norm_num)
      _ = 20 * p.M := by ring
      _ ≤ 20 * p.X ^ 40001 := mul_le_mul_of_nonneg_left hp.M_hi (by norm_num)
      _ ≤ _ := absorb hp 40001 le_rfl
  have hb : (p.b : ℝ) ≤ p.X ^ 9001 := hp.b_hi.trans (absorb hp 9000 (by norm_num))
  have hy : (n : ℝ) ≤ p.X ^ 20001 :=
    (hp.y_hi _ (mem_filter.mp hn).1).trans (absorb hp 20000 (by norm_num))
  have ha : |(p.A : ℝ)| ≤ p.X ^ 69004 :=
    hp.A_hi.trans ((absorb hp 69000 (by norm_num)).trans (pow_le_pow_right₀ h1 (by decide)))
  rw [Nat.cast_natAbs, Int.cast_abs, val, Int.cast_sub, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ (p.b:ℝ) * n * ((p.m0 u n + p.q u * k : ℕ) : ℝ))]
  have hprod := mul_le_mul (mul_le_mul hb hy (Nat.cast_nonneg _) (pow_nonneg h0 _))
    hm (Nat.cast_nonneg _) (by exact mul_nonneg (pow_nonneg h0 _) (pow_nonneg h0 _))
  rw [← pow_add, ← pow_add] at hprod
  apply (add_le_add hprod ha).trans
  change p.X ^ 69004 + p.X ^ 69004 ≤ _
  rw [← two_mul]
  exact (absorb hp 69004 (by norm_num)).trans (pow_le_pow_right₀ h1 (by decide))

private lemma hit_bound (hp : p.OK) {u n k : ℕ} (hu : u ∈ p.U)
    (hn : n ∈ p.ys u) (hk : k < 2 * p.D) :
    (∑ s ∈ p.ss n, ‖hit s (p.res u n s) k‖) ≤ p.X := by
  let m := p.m0 u n + p.q u * k
  have hv : p.val n m ≠ 0 := by
    intro h
    apply hp.b_bad
    rw [← sub_eq_zero.mp (show (p.b : ℤ) * n * m - p.A = 0 from h)]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hpos := Int.natAbs_pos.mpr hv
  apply le_trans _ (hp.tau _ hpos (val_size hp hu hn hk))
  simp only [hit, apply_ite norm, norm_one, norm_zero, sum_boole]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro s hs
  obtain ⟨hs', hr⟩ := mem_filter.mp hs
  have hd := (qs_iff hp hu hn hs' k).mpr hr
  rw [Nat.cast_mul] at hd
  have hsval := Int.natAbs_dvd_natAbs.mpr ((dvd_mul_left (s:ℤ) _).trans hd)
  rw [Int.natAbs_natCast] at hsval
  exact Nat.mem_divisors.mpr ⟨hsval, hpos.ne'⟩

private lemma reciprocal_bound {e : ℕ} {w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ : ℝ}
    (hp : p.OKBase w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ (p.X ^ e)) (n : ℕ) :
    (∑ s ∈ p.ss n, (s:ℝ)⁻¹) ≤ 2 := by
  have hx := hp.big
  have hpos : 0 < p.X ^ e := pow_pos (by linarith) _
  have hcard : ((p.ss n).card:ℝ) ≤ 2 * p.X ^ e :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans hp.S_card
  calc
    _ ≤ ∑ _s ∈ p.ss n, (p.X ^ e)⁻¹ :=
      sum_le_sum fun s hs => inv_anti₀ hpos (hp.s_lo s (mem_filter.mp hs).1).le
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
      exact (div_le_iff₀ hpos).mpr hcard

private lemma line_bound (hp : p.OK) {u n k : ℕ} (hu : u ∈ p.U)
    (hn : n ∈ p.ys u) (hk : k < 2 * p.D) :
    ‖p.line u n k‖ ≤ p.X ^ 2 := by
  have hx := hp.big
  unfold line
  calc
    _ ≤ ∑ s ∈ p.ss n, (‖hit s (p.res u n s) k‖ + (s : ℝ)⁻¹) := by
      refine norm_sum_le_of_le _ fun s _ => ?_
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hp.L_le s)).trans
      unfold center
      apply (norm_sub_le _ _).trans
      rw [norm_inv, Complex.norm_natCast]
    _ ≤ p.X + 2 := by
      rw [sum_add_distrib]
      exact add_le_add (hit_bound hp hu hn hk) (reciprocal_bound (e := 10080) hp n)
    _ ≤ _ := by nlinarith only [hx]

private lemma sum_bound {S : Finset ℕ} {f : ℕ → ℂ} {c : ℝ}
    (h : ∀ a ∈ S, ‖f a‖ ≤ c) : ‖∑ a ∈ S, f a‖ ≤ S.card * c := by
  simpa only [sum_const, nsmul_eq_mul] using norm_sum_le_of_le S (n := fun _ => c) h

private lemma corr_bound (hp : p.OK) {u n : ℕ} (hu : u ∈ p.U)
    (hn : n ∈ p.ys u) : ‖p.corr u n n‖ ≤ p.X ^ 20084 := by
  have hx := hp.big
  have hD : 0 < (p.D:ℝ) := lt_of_lt_of_le (pow_pos (by linarith : 0 < p.X) _) hp.D_lo
  have hline (i : ℕ) (hi : i ∈ range p.D) (j : ℕ) (hj : j ∈ range p.D) :
      ‖p.line u n (i+j) * star (p.line u n (i+j))‖ ≤ p.X ^ 4 := by
    have h := line_bound hp hu hn (k := i+j) (by
      rw [mem_range] at hi hj
      omega)
    rw [norm_mul, norm_star, show 4 = 2 + 2 by rfl, pow_add]
    exact mul_le_mul h h (norm_nonneg _) (by positivity)
  rw [corr, norm_mul]
  have ha : ‖p.α n * star (p.α n)‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hp.α_le n)).trans (hp.α_le n)
  apply (mul_le_of_le_one_left (norm_nonneg _) ha).trans
  rw [tri, norm_mul, norm_inv, Complex.norm_natCast]
  have hh := sum_bound (fun i hi => sum_bound (hline i hi))
  rw [card_range] at hh
  apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hD.le)).trans
  rw [inv_mul_cancel_left₀ hD.ne', show 20084 = 20080 + 4 by rfl, pow_add]
  exact mul_le_mul_of_nonneg_right hp.D_hi (by positivity)

theorem diag_bound (hp : p.OK) : ‖p.diag‖ ≤ p.X ^ 51010 := by
  have hx := hp.big
  have h0 : 0 ≤ p.X := by linarith
  have hu : (p.U.card:ℝ) ≤ p.X ^ 10924 :=
    hp.U_card.trans (absorb hp 10923 (by norm_num))
  have hy (u : ℕ) : ((p.ys u).card:ℝ) ≤ p.X ^ 20001 :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans
      (hp.Y_card.trans (absorb hp 20000 (by norm_num)))
  unfold diag
  calc
    _ ≤ (p.U.card:ℝ) * p.X ^ 40085 := by
      refine sum_bound fun u hu' => ?_
      apply (sum_bound (fun n hn => corr_bound hp hu' hn)).trans
      rw [show 40085 = 20001 + 20084 by rfl, pow_add]
      exact mul_le_mul_of_nonneg_right (hy u) (pow_nonneg h0 _)
    _ ≤ p.X ^ 10924 * p.X ^ 40085 := mul_le_mul_of_nonneg_right hu (pow_nonneg h0 _)
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by decide)

end Slope.Data
