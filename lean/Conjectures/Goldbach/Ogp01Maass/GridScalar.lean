import Conjectures.Goldbach.Ogp01Maass.GridChord

noncomputable section
namespace MaassReduction.Harcos
open Finset DeltaShift

lemma reciprocal_sum {K : ℝ} (hK : 1 ≤ K) (q : ℕ) :
    ∑ n ∈ range q, (1/(K+n))^2 ≤ 2/K := by
  have hk : 0 < K := by linarith
  let F := fun n : ℕ => 2/(K+n)
  calc
    _ ≤ ∑ n ∈ range q, (F n-F (n+1)) := by
      refine sum_le_sum fun n _ => ?_
      unfold F
      rw [Nat.cast_add,Nat.cast_one,← add_assoc]
      have h : 1 ≤ K+n := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
      generalize K+(n:ℝ) = t at h ⊢
      have : 0 < t := by linarith
      field_simp
      linarith
    _ = F 0-F q := sum_range_sub' _ _
    _ ≤ _ := by simpa [F] using (sub_le_self (F 0) (show 0 ≤ F q by unfold F; positivity))

lemma reciprocal_edges {K : ℝ} (hK : 1 ≤ K) (q : ℕ) :
    ∑ n ∈ range q, (1/(K+edgeDist q n))^2 ≤ 4/K := by
  let F := fun n : ℕ => (1/(K+n))^2
  calc
    _ ≤ ∑ n ∈ range q, (F n + F (q-1-n)) := by
      refine sum_le_sum fun n _ => ?_
      unfold edgeDist
      rcases le_total n (q-1-n) with h|h
      · rw [min_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [min_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
    _ = (∑ n ∈ range q, F n) + ∑ n ∈ range q, F n := by rw [sum_add_distrib,sum_range_reflect]
    _ ≤ _ := by
      have h : ∑ n ∈ range q, F n ≤ 2/K := reciprocal_sum hK _
      exact (add_le_add h h).trans_eq (by ring)

lemma grid_weighted_energy {q : ℕ} (hq : q.Prime) {M y K : ℝ} (hM : 0 < M)
    (hy : 0 < y) (hK : 1/y ≤ K) {c : ℕ → ℂ}
    (h0 : (∑ n ∈ range q, ‖c n‖^2) ≤ M^2)
    (h1 : (∑ n ∈ range q, ‖c n * (phase q n - 1)‖^2) ≤ (M/((q:ℝ)*y))^2) :
    (∑ n ∈ range q, ((K+edgeDist q n)*‖c n‖)^2) ≤ 4*K^2*M^2 := by
  have hk : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hq' := hq.pos
  calc
    _ ≤ ∑ n ∈ range q,
        (2*K^2*‖c n‖^2 + 2*(q:ℝ)^2*‖c n * (phase q n - 1)‖^2) := by
      refine sum_le_sum fun n hn => ?_
      have hd : 0 ≤ edgeDist q n := Nat.cast_nonneg _
      rw [norm_mul]
      refine le_trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl (edge_phase (mem_range.mp hn)))
          (norm_nonneg (c n))) 2) ?_
      nlinarith only [sq_nonneg ((K-(q:ℝ)*‖phase q n-1‖)*‖c n‖)]
    _ ≤ 2*K^2*M^2 + 2*(q:ℝ)^2*(M/((q:ℝ)*y))^2 := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
        (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ = 2*K^2*M^2 + 2*(1/y)^2*M^2 := by field_simp
    _ ≤ 2*K^2*M^2 + 2*K^2*M^2 := by gcongr
    _ = _ := by ring

theorem grid_scalar : ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, q.Prime → ∀ M y : ℝ, 0 < M → 0 < y →
    ∀ c : ℕ → ℂ, (∑ n ∈ range q, ‖c n‖^2) ≤ M^2 →
      (∑ n ∈ range q, ‖c n * (phase q n - 1)‖^2) ≤ (M/((q:ℝ)*y))^2 →
      (∑ n ∈ range q, ‖c n‖) ≤ C*M*(1+Real.sqrt (1/y)) := by
  refine ⟨4,by norm_num,?_⟩
  intro q hq M y hM hy c h0 h1
  let K := 1+1/y
  have hk : 0 < K := by unfold K; positivity
  have hrec := reciprocal_edges (show 1 ≤ K by unfold K; simp; positivity) q
  have hen := grid_weighted_energy hq hM hy (show 1/y ≤ K by unfold K; linarith) h0 h1
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    _ = (∑ n ∈ range q, 1/(K+edgeDist q n) * ((K+edgeDist q n)*‖c n‖))^2 := by
      congr 1
      refine sum_congr rfl fun n _ => ?_
      have hd : 0 ≤ edgeDist q n := Nat.cast_nonneg _
      field_simp
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ (fun n => 1/(K+edgeDist q n))
      (fun n => (K+edgeDist q n)*‖c n‖)
    _ ≤ (4/K) * (4*K^2*M^2) :=
      mul_le_mul hrec hen (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = (4*M)^2 * K := by field_simp
    _ ≤ _ := by
      rw [mul_pow (4*M)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      unfold K
      nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1/y),Real.sqrt_nonneg (1/y)]

end MaassReduction.Harcos
end
