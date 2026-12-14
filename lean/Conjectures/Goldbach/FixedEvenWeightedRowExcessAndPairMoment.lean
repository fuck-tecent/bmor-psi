import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset

private theorem excess_bound (F m w K t : ℝ) (hF : 0 ≤ F) (hm : 0 < m)
    (hw : 0 ≤ w) (ht : 0 ≤ t) :
    w / m * F^2 ≤ w*F + t*(w*F) + K*(w*max 0 (F-(1+t)*m)) +
      w*(F/m)*max 0 (F-K*m) := by
  let x := max 0 (F-(1+t)*m)
  let y := max 0 (F-K*m)
  have h1 : F-(1+t)*m ≤ x := le_max_right _ _
  have h2 : F-K*m ≤ y := le_max_right _ _
  have h3 : x ≤ F := max_le hF (sub_le_self _ (by positivity))
  have h4 : 0 ≤ x := le_max_left _ _
  have h5 : 0 ≤ y := le_max_left _ _
  have h : F^2 ≤ m*F + t*m*F + K*m*x + F*y := by
    linarith only [mul_le_mul_of_nonneg_left h1 hF,
      mul_le_mul_of_nonneg_right h2 h4, mul_le_mul_of_nonneg_right h3 h5]
  refine (mul_le_mul_of_nonneg_left h (div_nonneg hw hm.le)).trans (le_of_eq ?_)
  dsimp [x,y]
  field_simp

theorem Conjectures.Goldbach.FixedEvenWeightedRowExcessAndPairMoment : (by
  classical
  exact ∀ (I : Finset ℕ) (P : ℕ → Finset ℕ) (w : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (K τ : ℝ),
    1 ≤ K → 0 ≤ τ →
    (∀ r ∈ I, 0 < (P r).card ∧ 0 ≤ w r ∧ ∀ p ∈ P r, 0 ≤ a r p) →
    let m := fun r => ((P r).card : ℝ)
    let F := fun r => ∑ p ∈ P r, a r p
    let V := ∑ r ∈ I, w r * m r
    let T := ∑ r ∈ I, w r * F r
    let Q := ∑ r ∈ I, w r / m r * (∑ p ∈ P r, ∑ q ∈ (P r).erase p, a r p * a r q)
    let J := ∑ r ∈ I, w r / m r * (∑ p ∈ P r, (a r p)^2)
    let H := fun t : ℝ => ∑ r ∈ I, w r * max 0 (F r - (1+t)*m r)
    let R := ∑ r ∈ I, w r * (F r/m r) * max 0 (F r-K*m r)
    (2*H 0 - (T-V))^2 ≤ V * (Q-V-2*(T-V)+J) ∧
    Q-V ≤ T-V + τ*T + K*H τ + R-J ∧
    H 0 ≤ H τ + τ*V) := by
  classical
  intro I P w a K τ _ ht ha m F V T Q J H R
  have hm (r) (hr : r ∈ I) : 0 < m r := by unfold m; exact_mod_cast (ha r hr).1
  have hw (r) (hr : r ∈ I) := (ha r hr).2.1
  have hF (r) (hr : r ∈ I) : 0 ≤ F r := sum_nonneg (ha r hr).2.2
  have second : Q+J = ∑ r ∈ I, w r / m r * (F r)^2 := by
    unfold Q J
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    unfold F
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [mul_sum, sq]
    exact sum_erase_add _ (fun q => a r p * a r q) hp
  refine ⟨?_,?_,?_⟩
  · have vv : Q-V-2*(T-V)+J =
        ∑ r ∈ I, w r / m r * (F r - m r)^2 := by
      rw [show Q-V-2*(T-V)+J = Q+J-2*T+V by ring, second]
      unfold T V
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun r hr => ?_
      have h := hm r hr
      field_simp
      ring
    rw [vv]
    unfold H T V
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun r hr => mul_nonneg (hw r hr) (hm r hr).le
    · exact fun r hr => mul_nonneg (div_nonneg (hw r hr) (hm r hr).le) (sq_nonneg _)
    · intro r hr
      have h := hm r hr
      simp only [add_zero, one_mul]
      rcases le_total (F r - m r) 0 with hl|hl
      · rw [max_eq_left hl]
        apply le_of_eq
        field_simp
        ring
      · rw [max_eq_right hl]
        apply le_of_eq
        field_simp
        ring
  · have he : Q+J ≤ T + τ*T + K*H τ + R := by
      rw [second]
      unfold T H R
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun r hr =>
        excess_bound _ _ _ _ _ (hF r hr) (hm r hr) (hw r hr) ht
    linarith only [he]
  · unfold H V
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun r hr => ?_
    rw [mul_left_comm τ, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw r hr)
    have h := hm r hr
    refine max_le (add_nonneg (le_max_left _ _) (mul_nonneg ht h.le)) ?_
    linarith only [le_max_right (0:ℝ) (F r - (1+τ)*m r)]
