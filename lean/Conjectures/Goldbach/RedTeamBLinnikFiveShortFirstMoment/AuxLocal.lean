import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.AuxLocalVariance

/-!
The local excess at a single auxiliary prime. The second moment and the
pointwise bound are complementary for large and small orbits.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace Five.Aux

private theorem balance {p h T : ℝ} (hp : 0 < p) (hh : 0 < h) (hhalf : 2*h ≤ p)
    (hn : 0 ≤ T) (htr : T ≤ h * (h * (h/p))) (hcs : T^2 ≤ h * (p * h)) :
    T / (h * (p-h)) / h ≤ 2 / p / p^(1/4 : ℝ) := by
  have hu : 0 < p-h := by linarith
  have hc : (p^(1/4 : ℝ))^4 = p := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have hk : T * p^(1/4 : ℝ) ≤ h^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow, hc]
    calc
      T^4 * p = T^2 * T^2 * p := by ring
      _ ≤ (h * (h * (h/p)))^2 * (h * (p * h)) * p := by gcongr
      _ = (h^2)^4 := by field_simp
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hhalf (sq_nonneg h),
    mul_le_mul_of_nonneg_right hk hp.le]

variable {p : ℕ} [Fact p.Prime]

private def bias (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℝ :=
  (orbit p).card / (p : ℝ) - if x ∈ orbit p then 1 else 0

private theorem bias_sum (hp : 0 < (p : ℝ)) :
    ∑ x : ZMod p, bias p x = 0 := by
  simp only [bias, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  field_simp
  ring

private theorem bias_sq (hp : 0 < (p : ℝ)) :
    (∑ x : ZMod p, bias p x ^ 2) ≤ ((orbit p).card : ℝ) := by
  let b : ℝ := (orbit p).card / (p : ℝ)
  have hi (x : ZMod p) : bias p x ^ 2 =
      b^2 + if x ∈ orbit p then (1-2*b) else 0 := by
    unfold bias b
    split <;> ring
  simp only [hi, sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  unfold b
  field_simp
  nlinarith [sq_nonneg ((orbit p).card : ℝ)]

private def cost (p : ℕ) [Fact p.Prime] (u : ZMod p) : ℝ :=
  max (∑ x ∈ orbit p, bias p (u-x)) 0

private theorem cost_sq (hp : p % 8 = 7) (t : ZMod p) :
    (∑ a ∈ orbit p, cost p (t-a)) ^ 2 ≤
      ((orbit p).card : ℝ) * (p * ((orbit p).card : ℝ)) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have he := orbit_variance hp (bias p) (bias_sum hp')
  refine le_trans sq_sum_le_card_mul_sum_sq (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    (∑ a ∈ orbit p, cost p (t-a) ^ 2)
        ≤ ∑ a : ZMod p, cost p (t-a) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = ∑ u : ZMod p, cost p u ^ 2 := by
      exact Fintype.sum_equiv (Equiv.subLeft t) _ _ (fun _ => rfl)
    _ ≤ ∑ u : ZMod p, (∑ x ∈ orbit p, bias p (u-x))^2 := by
      apply sum_le_sum
      intro u _
      unfold cost
      rcases le_total (∑ x ∈ orbit p, bias p (u-x)) 0 with h|h
      · rw [max_eq_right h, zero_pow (by decide : (2:ℕ) ≠ 0)]
        exact sq_nonneg _
      · rw [max_eq_left h]
    _ ≤ _ := he.trans (mul_le_mul_of_nonneg_left (bias_sq hp') hp'.le)

private theorem cost_point (t : ZMod p) :
    (∑ a ∈ orbit p, cost p (t-a)) ≤
      ((orbit p).card : ℝ) * ((orbit p).card * ((orbit p).card / (p : ℝ))) := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i _
  apply max_le _ (by positivity)
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum (fun _ _ => sub_le_self _ (by split <;> norm_num))

private theorem one_excess {d : ℕ} [NeZero d] (hp : p % 8 = 7)
    (hodd : Odd (orderOf (2 : ZMod p))) (hd : orderOf (2 : ZMod p) ∣ d) (t : ZMod p) :
    max ((𝔼 i : Fin d, s p t i) - (1 : ℝ) / p) 0 =
      cost p t / ((orbit p).card * ((p : ℝ) - (orbit p).card)) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hhalf : 2 * ((orbit p).card : ℝ) ≤ p := by
    rw [orbit_card p hp]
    exact_mod_cast ((order_half hp hodd).trans (Nat.sub_le _ _))
  have hu : 0 < (p : ℝ) - (orbit p).card := by linarith
  have point (i : Fin d) :
      s p t i - (1 : ℝ) / p = bias p (t - (2 : ZMod p)^i.val) / ((p : ℝ) - (orbit p).card) := by
    unfold s bias
    rw [← orbit_card p hp]
    split <;> field_simp <;> ring
  have he :
      (𝔼 i : Fin d, s p t i) - (1 : ℝ) / p =
      (∑ x ∈ orbit p, bias p (t-x)) / ((orbit p).card * ((p : ℝ) - (orbit p).card)) := by
    calc
      _ = 𝔼 i : Fin d, (s p t i - (1 : ℝ) / p) := by
        rw [expect_sub_distrib, Fintype.expect_const]
      _ = (𝔼 i : Fin d, bias p (t - (2 : ZMod p)^i.val)) / ((p : ℝ) - (orbit p).card) := by
        simp_rw [point, expect_div]
      _ = _ := by
        rw [orbit_expect hp hd (fun x => bias p (t-x)), expect_eq_sum_div_card, div_div]
  rw [he, cost, ← max_div_div_right (by positivity), zero_div]

theorem local_excess {d : ℕ} [NeZero d] (hp : p % 8 = 7)
    (hodd : Odd (orderOf (2 : ZMod p))) (hd : orderOf (2 : ZMod p) ∣ d) (t : ZMod p) :
    (𝔼 a : Fin d, max ((𝔼 i : Fin d, s p (t - (2 : ZMod p)^a.val) i) - (1 : ℝ)/p) 0)
      ≤ 2 / (p : ℝ) / (p : ℝ)^(1/4 : ℝ) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have ho : 0 < ((orbit p).card : ℝ) := by
    rw [orbit_card p hp]
    exact_mod_cast local_order_pos hp
  have hhalf : 2 * ((orbit p).card : ℝ) ≤ p := by
    rw [orbit_card p hp]
    exact_mod_cast ((order_half hp hodd).trans (Nat.sub_le _ _))
  simp_rw [one_excess hp hodd hd]
  rw [orbit_expect hp hd (fun x => cost p (t-x) / ((orbit p).card * ((p : ℝ) - (orbit p).card))),
    expect_eq_sum_div_card, ← sum_div]
  exact balance hp' ho hhalf (sum_nonneg (fun _ _ => le_max_right _ _))
    (cost_point t) (cost_sq hp t)

theorem triple_excess {d : ℕ} [NeZero d] (hp : p % 8 = 7)
    (hodd : Odd (orderOf (2 : ZMod p))) (hd : orderOf (2 : ZMod p) ∣ d) (t : ZMod p) :
    (𝔼 a : Fin d, 𝔼 b : Fin d, 𝔼 c : Fin d,
      max ((𝔼 i : Fin d, s p (t - (2 : ZMod p)^a.val - 2^b.val - 2^c.val) i) - (1 : ℝ)/p) 0)
      ≤ 2 / (p : ℝ) / (p : ℝ)^(1/4 : ℝ) := by
  refine le_trans (b := 𝔼 _ : Fin d, 2 / (p : ℝ) / (p : ℝ)^(1/4 : ℝ)) ?_
    (Fintype.expect_const _).le
  apply Finset.expect_le_expect
  intro a _
  refine le_trans (b := 𝔼 _ : Fin d, 2 / (p : ℝ) / (p : ℝ)^(1/4 : ℝ)) ?_
    (Fintype.expect_const _).le
  exact Finset.expect_le_expect (fun b _ => local_excess hp hodd hd
    (t - (2 : ZMod p)^a.val - 2^b.val))

end Five.Aux
