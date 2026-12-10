import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.Triples

/-!
Weighted sums over triples, organised by the smallest element `a` and the middle element `b`.
-/

namespace PliegoTriSum

open Finset Real PliegoProb PliegoTriples PliegoAnalytic

variable {c α : ℝ} {u v n : ℕ}

/-- Fibre of the parameter set over `a`. -/
def fib (u v n a : ℕ) : Finset ℕ := (Icc (n / 4) n).filter (fun b => (a, b) ∈ par u v n)

lemma mem_fib {a b : ℕ} :
    b ∈ fib u v n a ↔ (u ≤ a ∧ a ≤ v) ∧ (n / 4 ≤ b ∧ b ≤ n) ∧ b < n - a - b := by
  unfold fib
  rw [Finset.mem_filter, Finset.mem_Icc, mem_par]
  simp only
  tauto

lemma sum_par_eq (f : ℕ × ℕ → ℝ) :
    ∑ q ∈ par u v n, f q = ∑ a ∈ Icc u v, ∑ b ∈ fib u v n a, f (a, b) := by
  classical
  unfold par
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a ha
  unfold fib
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases h : b < n - a - b
  · have hm : (a, b) ∈ par u v n := mem_par.mpr ⟨Finset.mem_Icc.mp ha, Finset.mem_Icc.mp hb, h⟩
    simp only [h, hm, if_true]
  · have hm : (a, b) ∉ par u v n := fun hh => h ((mem_par.mp hh).2.2)
    simp only [h, hm, if_false]

lemma prod_tset_eq (p : ℕ → ℝ) (hv : v < n / 4) {q : ℕ × ℕ} (hq : q ∈ par u v n) :
    ∏ x ∈ tset n q, p x = p q.1 * (p q.2 * p (n - q.1 - q.2)) := by
  have h := (mem_par).mp hq
  unfold tset
  rw [Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton]
  · rw [Finset.mem_singleton]; omega
  · rw [Finset.mem_insert, Finset.mem_singleton]; omega

/-- **Triple sums**: the two large elements cost `B^2`, `B = c (n/4)^(-α)`. -/
theorem tl (hc0 : 0 ≤ c) (hα : 0 ≤ α) (hv : v < n / 4) (H : ℕ × ℕ → ℝ) (hH : ∀ q, 0 ≤ H q) :
    ∑ q ∈ par u v n, (∏ x ∈ tset n q, pw c α x) * H q ≤
      (c * ((n / 4 : ℕ) : ℝ) ^ (-α)) ^ 2 *
        ∑ a ∈ Icc u v, pw c α a * ∑ b ∈ fib u v n a, H (a, b) := by
  set B := c * ((n / 4 : ℕ) : ℝ) ^ (-α) with hB
  have hn4 : 1 ≤ n / 4 := by omega
  have hB0 : 0 ≤ B := mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)
  have hpt : ∀ q ∈ par u v n, (∏ x ∈ tset n q, pw c α x) * H q ≤ B ^ 2 * (pw c α q.1 * H q) := by
    intro q hq
    rw [prod_tset_eq _ hv hq]
    have h := (mem_par).mp hq
    have pb := pw_le hc0 hα hn4 h.2.1.1 (c := c)
    have pd := pw_le hc0 hα hn4 (show n / 4 ≤ n - q.1 - q.2 by omega) (c := c)
    have a0 : 0 ≤ pw c α q.1 := pw_nonneg' hc0 q.1
    have b0 : 0 ≤ pw c α q.2 := pw_nonneg' hc0 q.2
    have d0 : 0 ≤ pw c α (n - q.1 - q.2) := pw_nonneg' hc0 _
    have hbd : pw c α q.2 * pw c α (n - q.1 - q.2) ≤ B ^ 2 := by
      rw [sq]; exact mul_le_mul pb pd d0 hB0
    have := hH q
    calc pw c α q.1 * (pw c α q.2 * pw c α (n - q.1 - q.2)) * H q
        = (pw c α q.2 * pw c α (n - q.1 - q.2)) * (pw c α q.1 * H q) := by ring
      _ ≤ B ^ 2 * (pw c α q.1 * H q) :=
          mul_le_mul_of_nonneg_right hbd (mul_nonneg a0 (hH q))
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, sum_par_eq]
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
where
  pw_nonneg' (hc0 : 0 ≤ c) (x : ℕ) : 0 ≤ pw c α x := by
    unfold pw; split_ifs
    · exact le_refl 0
    · exact mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)

lemma pw_nonneg (hc0 : 0 ≤ c) (x : ℕ) : 0 ≤ pw c α x := by
  unfold pw; split_ifs
  · exact le_refl 0
  · exact mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)

lemma fib_card_le (a : ℕ) : ((fib u v n a).card : ℝ) ≤ n + 1 := by
  have h : (fib u v n a).card ≤ n + 1 := by
    unfold fib
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]; omega
  exact_mod_cast h

/-- Injective reindexing along a fibre (values `0` are ignored). -/
lemma fib_inj_sum (a : ℕ) (k : ℕ → ℕ) (M : ℕ)
    (hk : ∀ b1 ∈ fib u v n a, ∀ b2 ∈ fib u v n a, k b1 ≠ 0 → k b1 = k b2 → b1 = b2)
    (hM : ∀ b ∈ fib u v n a, k b ≤ M) (φ : ℕ → ℝ) (hφ0 : φ 0 = 0) (hφ : ∀ j, 0 ≤ φ j) :
    ∑ b ∈ fib u v n a, φ (k b) ≤ ∑ j ∈ range (M + 1), φ j := by
  classical
  have e1 : ∑ b ∈ fib u v n a, φ (k b) = ∑ b ∈ (fib u v n a).filter (fun b => k b ≠ 0), φ (k b) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs with h
    · rfl
    · push Not at h; rw [h, hφ0]
  rw [e1]
  have hinj : Set.InjOn k ((fib u v n a).filter (fun b => k b ≠ 0) : Set ℕ) := by
    intro b1 hb1 b2 hb2 h
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hb1 hb2
    exact hk b1 hb1.1 b2 hb2.1 hb1.2 h
  rw [← Finset.sum_image (f := φ) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨b, hb, rfl⟩ := hj
    rw [Finset.mem_range]
    have := hM b (Finset.mem_filter.mp hb).1
    omega
  · intro j _ _; exact hφ j

/-- At most one solution along a fibre. -/
lemma fib_one (a : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ b1 ∈ fib u v n a, ∀ b2 ∈ fib u v n a, P b1 → P b2 → b1 = b2) :
    ∑ b ∈ fib u v n a, (if P b then (1 : ℝ) else 0) ≤ 1 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ((fib u v n a).filter P).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro b1 h1 b2 h2
    rw [Finset.mem_filter] at h1 h2
    exact hP b1 h1.1 b2 h2.1 h1.2 h2.2
  exact_mod_cast this

/-- Sum of `pw` over `[0, M]`. -/
lemma sum_range_pw_le (hc0 : 0 ≤ c) (hα0 : 0 ≤ α) (hα1 : α < 1) (M : ℕ) :
    ∑ j ∈ range (M + 1), pw c α j ≤ c * ((M : ℝ) ^ (1 - α) / (1 - α)) := by
  have e : ∑ j ∈ range (M + 1), pw c α j = ∑ j ∈ Icc 1 M, pw c α j := by
    rw [Finset.range_eq_Ico]
    have : Ico 0 (M + 1) = insert 0 (Icc 1 M) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [this, Finset.sum_insert (by simp)]
    unfold pw; simp
  rw [e]
  calc _ = c * ∑ j ∈ Icc 1 M, ((j : ℕ) : ℝ) ^ (-α) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj; rw [Finset.mem_Icc] at hj
        unfold pw; rw [if_neg (by omega)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_rpow_neg_le α hα0 hα1 M) hc0

/-- Sum of `pw` over `[u, v]`. -/
lemma sum_Icc_pw_le (hc0 : 0 ≤ c) (hα0 : 0 ≤ α) (hα1 : α < 1) (hu : 1 ≤ u) :
    ∑ a ∈ Icc u v, pw c α a ≤ c * ((v : ℝ) ^ (1 - α) / (1 - α)) := by
  calc _ = c * ∑ a ∈ Icc u v, ((a : ℕ) : ℝ) ^ (-α) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha; rw [Finset.mem_Icc] at ha
        unfold pw; rw [if_neg (by omega)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le α hα0 hα1 u v hu) hc0

/-- Sum of `pw` over `a ∈ [u, v]` with `f a ∈ W`, `f` injective. -/
lemma sum_Icc_pw_mem_le (hc0 : 0 ≤ c) (hα0 : 0 ≤ α) (hu : 1 ≤ u) (f : ℕ → ℕ)
    (hf : ∀ a1 ∈ Icc u v, ∀ a2 ∈ Icc u v, f a1 = f a2 → a1 = a2) (W : Finset ℕ) :
    ∑ a ∈ Icc u v, pw c α a * (if f a ∈ W then (1 : ℝ) else 0) ≤ c * (u : ℝ) ^ (-α) * W.card := by
  classical
  have hpU : ∀ a ∈ Icc u v, pw c α a ≤ c * (u : ℝ) ^ (-α) := by
    intro a ha; rw [Finset.mem_Icc] at ha
    exact pw_le hc0 hα0 hu ha.1
  have hU0 : 0 ≤ c * (u : ℝ) ^ (-α) := mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)
  calc _ = ∑ a ∈ (Icc u v).filter (fun a => f a ∈ W), pw c α a := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _; split_ifs <;> simp
    _ ≤ ∑ a ∈ (Icc u v).filter (fun a => f a ∈ W), c * (u : ℝ) ^ (-α) :=
        Finset.sum_le_sum (fun a ha => hpU a (Finset.mem_filter.mp ha).1)
    _ = ((Icc u v).filter (fun a => f a ∈ W)).card * (c * (u : ℝ) ^ (-α)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ W.card * (c * (u : ℝ) ^ (-α)) := by
        apply mul_le_mul_of_nonneg_right _ hU0
        exact_mod_cast Finset.card_le_card_of_injOn f (fun a ha => (Finset.mem_filter.mp ha).2)
          (fun a1 h1 a2 h2 h => hf a1 (Finset.mem_filter.mp h1).1 a2 (Finset.mem_filter.mp h2).1 h)
    _ = _ := by ring

end PliegoTriSum
