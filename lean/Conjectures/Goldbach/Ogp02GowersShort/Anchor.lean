import Conjectures.Goldbach.Ogp02GowersShort.Blocks
import Conjectures.Goldbach.Ogp02GowersShort.Ends
import Conjectures.Goldbach.Ogp02GowersShort.Interval

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

def cut (β : ℕ → ℂ) (i b : ℕ) : ℂ := if b < i + 1 then β b else 0

theorem cut_one {β : ℕ → ℂ} (h : ∀ b, ‖β b‖ ≤ 1) (i b : ℕ) : ‖cut β i b‖ ≤ 1 := by
  by_cases hb : b < i + 1
  · simpa [cut, hb] using h b
  · simp [cut, hb]

variable {N : ℕ} [NeZero N]

def sampled (s : ℕ) (g : ZMod N → ℂ) (n : ℕ) : ℂ := dual s g (n : ZMod N)

theorem inner_cut {M i : ℕ} (hi : i < M) (s p : ℕ) (g : ZMod N → ℂ) (β : ℕ → ℂ) :
    ‖innerBi M s p g (cut β i)‖ =
      ‖partialSum (fun b => β b * sampled s g (p * b)) (i + 1)‖ / M := by
  rw [innerBi, expect_eq_sum_div_card, card_range, norm_div, Complex.norm_natCast]
  congr 2
  simp only [cut, ite_mul, zero_mul, ← sum_filter, partialSum, sampled, Nat.cast_mul]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext b
  simp only [mem_filter, mem_range]
  omega

theorem single_row {M Z p : ℕ} (h : 2 * Z / p < M)
    (s : ℕ) {g : ZMod N → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    {β : ℕ → ℂ} (hb : ∀ b, ‖β b‖ ≤ 1) :
    (‖rowSum Z β (sampled s g) p‖ / (M : ℝ)) ^ 2 ≤
      8 * 𝔼 i ∈ range M, ‖innerBi M s p g (cut β i)‖ := by
  let v := fun b => β b * sampled s g (p * b)
  have hv : ∀ b, ‖v b‖ ≤ 1 := fun _ => bound_mul (hb _) (dual_one hg _ _)
  have hw := variable_ends hv (Nat.div_le_div_right (by omega : Z ≤ 2 * Z)) h
  have he : (𝔼 i ∈ range M, ‖innerBi M s p g (cut β i)‖) =
      (∑ i ∈ range M, ‖partialSum v (i + 1)‖) / (M : ℝ) ^ 2 := by
    rw [expect_eq_sum_div_card, card_range, sq, ← div_div]
    apply congrArg (· / (M : ℝ))
    rw [sum_div]
    exact sum_congr rfl (fun i hi => inner_cut (mem_range.mp hi) _ _ _ _)
  rw [he, div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hw (by positivity)

theorem rows_norm {D X : ℝ} (hd : 128 ≤ D) (hx : 0 < X)
    {A M : ℕ} (hA : 0 < A) (hM : 0 < M) (hm : (A : ℝ) * M ≤ 2 * X)
    (v : ℕ → ℝ) (hs : X / D ^ 32 ≤ ∑ p ∈ (range (2 * A)).filter (mark A), v p) :
    1 / D ^ 34 ≤ meanA A (fun p => v p / (M : ℝ)) := by
  have h0 : 0 < D := by linarith
  rw [meanA, expect_eq_sum_div_card, card_range, ← sum_filter, ← sum_div, Nat.cast_mul,
    Nat.cast_ofNat]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hs (by positivity)) (by positivity))
  have ht : 4 ≤ D ^ 2 := by nlinarith
  field_simp
  linarith [mul_le_mul_of_nonneg_left ht hx.le]

theorem choose_end {D : ℝ} (hd : 128 ≤ D) {A M Z : ℕ} (hM : 0 < M)
    (hL : ∀ p, mark A p → 2 * Z / p < M) (s : ℕ)
    {g : ZMod N → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    {β : ℕ → ℂ} (hb : ∀ b, ‖β b‖ ≤ 1)
    (hs : 1 / D ^ 34 ≤ meanA A (fun p => ‖rowSum Z β (sampled s g) p‖ / M)) :
    ∃ γ : ℕ → ℂ, (∀ b, ‖γ b‖ ≤ 1) ∧ 1 / D ^ 70 ≤ bi A M s (fun _ => g) γ := by
  have h0 : 0 < D := by linarith
  have he : (1 / D ^ 34) ^ 2 ≤ 8 * 𝔼 i ∈ range M, bi A M s (fun _ => g) (cut β i) := by
    refine (pow_le_pow_left₀ (by positivity) hs 2).trans ((meanA_sq _ _).trans ?_)
    have heq := meanA_comm A (range M) (fun p i => ‖innerBi M s p g (cut β i)‖)
    unfold bi
    rw [← heq, ← meanA_mul]
    exact meanA_mono (fun p hp => single_row (hL p hp) s hg hb)
  have hv : 8 * (1 / D ^ 70) ≤ (1 / D ^ 34) ^ 2 := by
    field_simp
    nlinarith
  obtain ⟨i, _, hi⟩ := exists_le_of_le_expect (nonempty_range_iff.mpr hM.ne')
    (le_of_mul_le_mul_left (hv.trans he) (by norm_num : (0 : ℝ) < 8))
  exact ⟨cut β i, cut_one hb i, hi⟩

theorem rectangle {A X : ℕ} (ha : 0 < A) (hX : A ≤ X) :
    X ≤ A * (X / A + 1) ∧ A * (X / A + 1) ≤ 2 * X := by
  have he := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self (X / A))
  rw [mul_comm A, add_mul, one_mul]
  rw [Nat.succ_mul] at he
  have := Nat.div_mul_le_self X A
  exact ⟨he.le, by omega⟩

theorem anchored {D : ℝ} {X : ℕ} (hd : 128 ≤ D) (hX : 1 ≤ X) (hl : D ^ 50 ≤ Real.log X)
    (he : D ^ 14 ≤ Real.exp D) (hmass : 12 * Real.log D ≤ mass D ∧ mass D ≤ D ^ 2)
    (s : ℕ) {g : ZMod N → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    {f : ℕ → ℂ} (hf : B f) (hf' : ∀ n, ‖f n‖ ≤ 1)
    (hc : (X : ℝ) / D ≤ ‖∑ n ∈ Ioc 0 X, f n * sampled s g n‖) :
    ∃ (A M : ℕ) (γ : ℕ → ℂ), 0 < M ∧ X ≤ A * M ∧ Real.exp D < 2 * (A : ℝ) ∧
      (A : ℝ) ≤ Real.exp (D ^ 24) ∧ (∀ b, ‖γ b‖ ≤ 1) ∧
      1 / D ^ 70 ≤ bi A M s (fun _ => g) γ := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hF : ∀ n, ‖sampled s g n‖ ≤ 1 := fun _ => dual_one hg _ _
  obtain ⟨Z, hz, hzX, ht⟩ := find_interval (fun n _ => bound_mul (hf' n) (hF n)) hd hl hc
  have hs := rows_large hzX hz hd hl he hmass hf hF ht
  obtain ⟨A, ha, hlow, hup, hv⟩ := block_choice hd hx _ (fun _ => norm_nonneg _) hs
  have hax : A ≤ X := by
    have hsmall := pow_le_pow_right₀ (by linarith : 1 ≤ D) (by decide : (24 : ℕ) ≤ 50)
    exact_mod_cast hup.trans ((Real.le_log_iff_exp_le hx).mp (hsmall.trans hl))
  let M := X / A + 1
  have hm : 0 < M := Nat.succ_pos _
  have hr := rectangle ha hax
  have hL : ∀ p, mark A p → 2 * Z / p < M := by
    intro p hp
    exact Nat.lt_succ_of_le ((Nat.div_le_div_right hzX).trans (Nat.div_le_div_left hp.2.1 ha))
  have hv' := rows_norm hd hx ha hm (by exact_mod_cast hr.2) _ hv
  obtain ⟨γ, hγ, hh⟩ := choose_end hd hm hL s hg (rweight_one hf' _) hv'
  exact ⟨A, M, γ, hm, hr.1, hlow, hup, hγ, hh⟩

end OGPWindow.High
