import Conjectures.Goldbach.Ogp00Piltz.Proof461Base
open AllScalesEPSElliott Finset Filter
noncomputable section
namespace CL461
open scoped Classical

theorem fiber_card {α β : Type} [DecidableEq α] [DecidableEq β] (U : Finset ℕ) (A : Finset α) (S : Finset β)
    (g : ℕ → α) (h : ℕ → β) (ha : ∀ n ∈ U, g n ∈ A) (hs : ∀ n ∈ U, h n ∈ S)
    (Q : α → β → ℝ) (D : ℝ) :
    ∑ a ∈ A, ∑ j ∈ S, Q a j * (((U.filter fun n => g n = a ∧ h n = j).card:ℝ) / D) =
      (∑ n ∈ U, Q (g n) (h n)) / D := by
  rw [← sum_fiberwise_of_maps_to ha (fun n => Q (g n) (h n)), sum_div]
  apply sum_congr rfl
  intro a _
  have hin : ∀ n ∈ U.filter (fun n => g n = a), h n ∈ S :=
    fun n hn => hs n (mem_filter.mp hn).1
  rw [← sum_fiberwise_of_maps_to hin (fun n => Q (g n) (h n)), sum_div]
  apply sum_congr rfl
  intro j _
  rw [filter_filter, mul_div_assoc']
  apply congrArg (fun x : ℝ => x / D)
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro n hn
  obtain ⟨_,hx,hy⟩ := mem_filter.mp hn
  rw [hx,hy]

theorem sumbound {α : Type} {u v : α → ℝ} (s : Finset α)
    (hu : Summable u) (hv : Summable v) (hl : ∀ a, 0 ≤ u a)
    (hh : ∀ a, u a ≤ v a) :
    0 ≤ (∑' a, u a) - (∑ a ∈ s, u a) ∧
    (∑' a, u a) - (∑ a ∈ s, u a) ≤ (∑' a, v a) - ∑ a ∈ s, v a := by
  refine ⟨sub_nonneg.mpr (hu.sum_le_tsum s fun a _ => hl a), ?_⟩
  have h := (hv.sub hu).sum_le_tsum s (fun a _ => sub_nonneg.mpr (hh a))
  simp only [sum_sub_distrib] at h
  rw [hv.tsum_sub hu] at h
  linarith

theorem cost {α β : Type} (A : Finset α) (S : Finset β) (w c : α → ℝ) (g : β → ℝ)
    (V : α → β → ℝ) (R : α → β → ℝ) (d e y u : ℝ)
    (hw : Summable w) (hc : Summable (fun a => w a * c a))
    (hw0 : ∀ a, 0 ≤ w a) (hc0 : ∀ a, 0 ≤ c a ∧ c a ≤ 1)
    (hV : ∀ a ∈ A, ∀ j ∈ S, V a j ≤ w a * g j)
    (hR : ∀ a j, R a j = 0 ∨ R a j = 1)
    (heu : 0 ≤ e) (hwu : ∑' a, w a = u) (hg : ∑ j ∈ S, g j ≤ 1)
    (hmain : ∀ a ∈ A, |(∑ j ∈ S, R a j * g j) - c a| ≤ 1 - ∑ j ∈ S, g j + e)
    (hb : u - d ≤ ∑ a ∈ A, ∑ j ∈ S, V a j)
    (hy : (∑ a ∈ A, ∑ j ∈ S, R a j * V a j) ≤ y)
    (hz : (∑ a ∈ A, ∑ j ∈ S, (1 - R a j) * V a j) ≤ u - y) :
    |y - ∑' a, w a * c a| ≤ 3 * d + u * e := by
  let W := ∑ a ∈ A, w a
  let G := ∑ j ∈ S, g j
  let C := ∑ a ∈ A, w a * c a
  let Q := ∑ a ∈ A, w a * (∑ j ∈ S, R a j * g j)
  let Z := ∑' a, w a * c a
  have hW : W ≤ u := hwu ▸ hw.sum_le_tsum A (fun a _ => hw0 a)
  have hW0 : 0 ≤ W := sum_nonneg fun a _ => hw0 a
  have hlow : u - d ≤ W * G := by
    rw [show W * G = ∑ a ∈ A, ∑ j ∈ S, w a * g j by simp only [W,G, sum_mul, mul_sum]; rw [sum_comm]]
    exact hb.trans (sum_le_sum fun a ha => sum_le_sum (hV a ha))
  have hup : W*G ≤ W := mul_le_of_le_one_right hW0 hg
  have hd : 0 ≤ d := by linarith
  have hC : 0 ≤ Z - C ∧ Z - C ≤ u - W := by
    rw [← hwu]
    exact sumbound A hc hw (fun a => mul_nonneg (hw0 a) (hc0 a).1)
      fun a => mul_le_of_le_one_right (hw0 a) (hc0 a).2
  have hQ : |Q - C| ≤ d + u * e := by
    dsimp only [Q, C]
    rw [← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    refine le_trans (b := ∑ a ∈ A, w a * (1 - G + e)) ?_ ?_
    · apply sum_le_sum
      intro a ha
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 a)]
      exact mul_le_mul_of_nonneg_left (hmain a ha) (hw0 a)
    · rw [← sum_mul]
      change W * (1 - G + e) ≤ _
      linarith [mul_le_mul_of_nonneg_right hW heu]
  have hQV : (∑ a ∈ A, ∑ j ∈ S, R a j * V a j) ≤ Q := by
    refine sum_le_sum fun a ha => ?_
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rcases hR a j with h|h <;> simp only [h, zero_mul, one_mul, mul_zero, le_refl]
    exact hV a ha j hj
  have hZV : (∑ a ∈ A, ∑ j ∈ S, (1 - R a j) * V a j) ≤ W * G - Q := by
    dsimp only [W, G, Q]
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_le_sum fun a ha => ?_
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro j hj
    rcases hR a j with h|h
    · simpa only [h, sub_zero, one_mul, zero_mul, mul_zero] using hV a ha j hj
    · simp [h]
  simp only [sub_mul,one_mul,sum_sub_distrib] at hz hZV
  change |y - Z| ≤ _
  rw [abs_le] at hQ ⊢
  constructor <;> linarith

end CL461
end
