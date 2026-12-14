import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshTriDefs

/-! Nonnegative monotone weights on the three intervals of a rectangular discrepancy. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh

private theorem layer_bound (w f : ℕ → ℝ) (l u : ℕ) {T B : ℝ}
    (hm : Monotone w) (hn : ∀ n, 0 ≤ w n) (ht : w u ≤ T)
    (hf : ∀ m : ℕ, |∑ i ∈ Ioc m u, f i| ≤ B) :
    |∑ i ∈ Ioc l u, w i * f i| ≤ T * B := by
  have hb : 0 ≤ B := le_trans (abs_nonneg _) (hf u)
  have hT := (hn u).trans ht
  by_cases hlu : l ≤ u
  · have lift : ∀ c, c ≤ w (l+1) → c ≤ T →
        |∑ i ∈ Ioc l u, (w i - c) * f i| ≤ (T - c) * B := by
      induction hlu using Nat.decreasingInduction with
      | self =>
        intro c _ hc
        simpa using mul_nonneg (sub_nonneg.mpr hc) hb
      | of_succ k hk ih =>
        intro c hc _
        have insert_eq : Ioc k u = insert (k+1) (Ioc (k+1) u) := by
          ext i
          simp only [mem_Ioc, mem_insert]
          omega
        have hdrop : (∑ i ∈ Ioc k u, (w i - w (k+1)) * f i) =
            ∑ i ∈ Ioc (k+1) u, (w i - w (k+1)) * f i := by
          rw [insert_eq, sum_insert (by simp)]
          simp
        have he : (∑ i ∈ Ioc k u, (w i - c) * f i) =
            (w (k+1) - c) * (∑ i ∈ Ioc k u, f i) +
              ∑ i ∈ Ioc (k+1) u, (w i - w (k+1)) * f i := by
          rw [← hdrop, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          ring
        rw [he]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hc)]
        have htail := ih (w (k+1)) (hm (Nat.le_succ _)) ((hm hk).trans ht)
        exact (add_le_add (mul_le_mul_of_nonneg_left (hf k) (sub_nonneg.mpr hc))
          htail).trans_eq (by ring)
    simpa using lift 0 (hn _) hT
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hlu), sum_empty, abs_zero]
    exact mul_nonneg hT hb

private theorem weight_mono (b : Bool) (t : ℕ) :
    Monotone (fun i : ℕ => wt (some b) (t * i)) := by
  intro i j hij
  cases b with
  | false => exact le_rfl
  | true =>
    simp only [wt]
    rcases Nat.eq_zero_or_pos (t*i) with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      rcases Nat.eq_zero_or_pos (t*j) with hj | hj
      · simp [hj]
      · exact Real.log_nonneg (by exact_mod_cast hj)
    exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.mul_le_mul_left t hij)

private theorem weight_rotate {x u t : ℕ} (hx : 1 ≤ x) (hl : Real.log x ≤ L x)
    (b : Bool) (htu : t*u ≤ x) (l : ℕ) (s r : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) {B : ℝ}
    (hf : ∀ m : ℕ, |∑ i ∈ Ioc m u, ∑ j ∈ s, ∑ k ∈ r, f i j k| ≤ B) :
    |∑ j ∈ s, ∑ k ∈ r, ∑ i ∈ Ioc l u, wt (some b) (t*i) * f i j k| ≤ L x * B := by
  have hn : ∀ i : ℕ, 0 ≤ wt (some b) (t*i) := by
    intro i
    exact le_trans (by cases b <;> simp [wt]) (weight_mono b t (Nat.zero_le i))
  have ht : wt (some b) (t*u) ≤ L x := by
    cases b with
    | false => exact one_le_L hx
    | true =>
      simp only [wt]
      rcases Nat.eq_zero_or_pos (t*u) with h | h
      · simpa [h] using (zero_le_one.trans (one_le_L hx))
      exact (Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast htu)).trans hl
  have he := layer_bound _ (fun i => ∑ j ∈ s, ∑ k ∈ r, f i j k) l u (weight_mono b t) hn ht hf
  simp only [mul_sum] at he
  refine le_trans (le_of_eq (congrArg abs ?_)) he
  rw [sum_comm (s := Ioc l u)]
  exact sum_congr rfl fun j _ => sum_comm

theorem tri_log (h : TriRaw) : TriLog := by
  unfold TriLog
  unfold TriRaw at h
  filter_upwards [h, log_small 1] with x hraw hlog
  intro F v a hr G l₁ u₁ l₂ u₂ l₃ u₃ hsize t₁ t₂ t₃ ht₁ ht₂ ht₃ b₁ b₂ b₃
  have hx : 1 ≤ x := le_trans (by decide) hr.hx
  rw [pow_one] at hlog
  let f := fun i j k : ℕ => err a v (G * i * j * k)
  let w₁ := fun i => wt (some b₁) (t₁*i)
  let w₂ := fun j => wt (some b₂) (t₂*j)
  let w₃ := fun k => wt (some b₃) (t₃*k)
  let V := (x:ℝ) / F / v
  have h₁ (j k : ℕ) :=
    weight_rotate hx hlog b₁ ht₁ l₁ (Ioc j u₂) (Ioc k u₃) f
      (B := V / L x ^ 20000) (fun i => hraw hr G i u₁ j u₂ k u₃ hsize)
  have h₂ (k : ℕ) :=
    weight_rotate hx hlog b₂ ht₂ l₂ (Ioc k u₃) (Ioc l₁ u₁)
      (fun j k i => w₁ i * f i j k) (fun j => h₁ j k)
  have h₃ := weight_rotate hx hlog b₃ ht₃ l₃ (Ioc l₁ u₁) (Ioc l₂ u₂)
    (fun k i j => w₂ j * (w₁ i * f i j k)) h₂
  have hL := one_le_L hx
  have hpos := lt_of_lt_of_le zero_lt_one hL
  calc
    _ = |∑ i ∈ Ioc l₁ u₁, ∑ j ∈ Ioc l₂ u₂, ∑ k ∈ Ioc l₃ u₃,
        w₃ k * (w₂ j * (w₁ i * f i j k))| := by
      refine congrArg abs (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun k _ => ?_)
      change w₁ i * w₂ j * w₃ k * f i j k = _
      ring
    _ ≤ L x * (L x * (L x * (V / L x ^ 20000))) := h₃
    _ = V / L x ^ 19997 := by
      rw [show (20000:ℕ) = 19997 + 3 by decide, pow_add, div_mul_eq_div_div,
        ← mul_assoc, ← mul_assoc, ← pow_two, ← pow_succ, mul_comm, div_mul_cancel₀]
      exact pow_ne_zero _ hpos.ne'
    _ ≤ V / L x ^ 15000 :=
      div_le_div_of_nonneg_left (by dsimp [V]; positivity) (by positivity)
        (pow_le_pow_right₀ hL (by decide))

end TDAP.Mesh
end
