import Conjectures.Goldbach.Anon13Eventual.ApDefs
import Conjectures.Goldbach.Anon13Eventual.ApTorusMean

noncomputable section
namespace AP
open Finset Filter
open scoped Topology

private theorem decay_torus (d : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ m : ℕ, ((m : ℝ) + 1) ^ d * r ^ m < 1 := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one d hr.le hr').eventually_lt_const hr
  obtain ⟨m, hm⟩ := ((tendsto_add_atTop_nat 1).eventually h).exists
  refine ⟨m, ?_⟩
  change (((m + 1 : ℕ) : ℝ)) ^ d * r ^ (m + 1) < r at hm
  rw [Nat.cast_add, Nat.cast_one, pow_succ, ← mul_assoc] at hm
  exact lt_of_mul_lt_mul_right (by simpa only [one_mul] using hm) hr.le

/-- A normalized binomial kernel, bounded away from one off the desired arc. -/
private theorem peak_bound {s t : ℂ} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ ‖s - t‖) :
    ‖(s / t + 1) / 2‖ ≤ 1 - δ ^ 2 / 8 := by
  have ht' : t ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; norm_num)
  have heq : s / t + 1 = (s + t) / t := by rw [add_div, div_self ht']
  rw [heq, norm_div, norm_div, ht, div_one, Complex.norm_ofNat]
  have hp := parallelogram_law_with_norm ℂ s t
  rw [hs, ht] at hp
  nlinarith [sq_nonneg (‖s + t‖ - 2), pow_le_pow_left₀ hδ hd 2]

private def binomial (m k : ℕ) : ℝ := (m.choose k : ℝ) / 2 ^ m

private theorem binomial_sum (m : ℕ) :
    (∑ i : Fin (m + 1), binomial m i.val) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (binomial m)]
  unfold binomial
  rw [← Finset.sum_div, ← Nat.cast_sum, Nat.sum_range_choose]
  simp

private theorem binomial_peak (m n : ℕ) (s t : ℂ) :
    (∑ i : Fin (m + 1), (binomial m i.val : ℂ) * ((s ^ i.val) ^ n / t ^ i.val)) =
      ((s ^ n / t + 1) / 2) ^ m := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k => (binomial m k : ℂ) * ((s ^ k) ^ n / t ^ k))]
  rw [div_pow, add_pow, Finset.sum_div]
  apply sum_congr rfl
  intro k _
  rw [one_pow, mul_one, div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k n]
  unfold binomial
  push_cast
  ring

variable {ι : Type} [Fintype ι]

private theorem product_peak [DecidableEq ι] (m n : ℕ) (z w : ι → ℂ) :
    (∑ e : ι → Fin (m+1), ((∏ i, binomial m (e i).val : ℝ) : ℂ) *
      ((∏ i, z i ^ (e i).val) ^ n / ∏ i, w i ^ (e i).val)) =
    ∏ i, ((z i ^ n / w i + 1) / 2) ^ m := by
  simp_rw [← binomial_peak m n]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro e _
  rw [prod_mul_distrib, prod_div_distrib, prod_pow, Complex.ofReal_prod]

private theorem product_small (z w : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hw : ∀ i, ‖w i‖ = 1) (m n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (i : ι) (hi : δ ≤ ‖z i ^ n - w i‖) :
    ‖∏ j, ((z j ^ n / w j + 1) / 2) ^ m‖ ≤ (1 - δ ^ 2 / 8) ^ m := by
  classical
  have hn (j : ι) : ‖z j ^ n‖ = 1 := by rw [norm_pow, hz, one_pow]
  rw [norm_prod, ← mul_prod_erase _ _ (mem_univ i)]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_
  · refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
    intro j _
    have h := peak_bound (hn j) (hw j) (le_refl 0) (norm_nonneg _)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by simpa using h)
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (peak_bound (hn i) (hw i) hδ hi) _

/-- Every point respecting the coordinate power relations is approximated
by arbitrarily late positive powers, by testing with binomial kernels. -/
theorem torus
    (z w : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (hw : ∀ i, ‖w i‖ = 1)
    (h : ∀ M : ℕ, closeRel z w M) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∀ i, ‖z i ^ n - w i‖ < ε := by
  classical
  by_contra! hneg
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  have hδ' : δ ≤ 1 := min_le_right _ _
  let r := 1 - δ ^ 2 / 8
  have hr : 0 < r := by unfold r; nlinarith [pow_le_pow_left₀ hδ.le hδ' 2]
  have hr' : r < 1 := by unfold r; nlinarith
  obtain ⟨m, hsmall⟩ := decay_torus (Fintype.card ι) hr hr'
  let c : (ι → Fin (m+1)) → ℝ := fun e => ∏ i, binomial m (e i).val
  let f : (ι → ℂ) → (ι → Fin (m+1)) → ℂ := fun y e => ∏ i, y i ^ (e i).val
  have hc : ∀ e, 0 ≤ c e := by
    intro e
    exact Finset.prod_nonneg fun i _ => by unfold binomial; positivity
  have hf (y : ι → ℂ) (hy : ∀ i, ‖y i‖ = 1) (e : ι → Fin (m+1)) :
      ‖f y e‖ = 1 := by simp [f, norm_prod, norm_pow, hy]
  have hrel : ∀ e g, f z e = f z g → f w e = f w g := by
    intro e g
    exact h m (fun i => (e i).val) (fun i => (g i).val)
      (fun i => Nat.le_of_lt_succ (e i).isLt) (fun i => Nat.le_of_lt_succ (g i).isLt)
  have hle : ∀ e, c e ≤ r ^ m := by
    refine torus_mean c (f z) (f w) hc (hf z hz) (hf w hw) hrel N (r ^ m) ?_
    intro n hn
    obtain ⟨i, hi⟩ := hneg n hn
    unfold c f
    rw [product_peak m n z w]
    exact product_small z w hz hw m n hδ.le i ((min_le_left _ _).trans hi)
  have hsum : (∑ e, c e) = 1 := by
    unfold c
    rw [← Fintype.prod_sum (κ := fun _ : ι => Fin (m+1))
      (fun _ k => binomial m k.val)]
    simp only [binomial_sum, prod_const_one]
  have hbound := Finset.sum_le_sum (s := univ) (fun e _ => hle e)
  rw [hsum, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hbound
  exact hsmall.not_ge hbound

end AP
