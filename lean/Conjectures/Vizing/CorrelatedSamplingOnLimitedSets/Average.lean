import Conjectures.Vizing.CorrelatedSamplingOnLimitedSets.Sampling

open Finset
open scoped Classical

namespace LimitedRows

private theorem interchange {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
    (P : Ω → Finset V) (w : Ω → ℝ) (y : V → ℝ) :
    ∑ f, w f * (∑ i ∈ P f, y i) =
      ∑ i, (∑ f, if i ∈ P f then w f else 0) * y i := by
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  simp only [ite_mul, zero_mul, ← sum_filter, mul_sum, filter_mem_eq_inter, univ_inter]

private theorem degree_sum {V : Type} [Fintype V] [DecidableEq V]
    (N : V → Finset V) (hsym : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (S : Finset V) (y : V → ℝ) :
    (∑ i, ((S ∩ N i).card : ℝ) * y i) = ∑ g ∈ S, ∑ i ∈ N g, y i := by
  calc
    _ = ∑ i, ∑ g ∈ S, if i ∈ N g then y i else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter]
      have eq : S.filter (fun g => i ∈ N g) = S ∩ N i := by
        ext g
        simp only [mem_filter, mem_inter, hsym i g]
      rw [eq, sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_filter, filter_mem_eq_inter, univ_inter]

private theorem marginals {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
    (P : Ω → Finset V) (w : Ω → ℝ) (S : Finset V) (θ : ℝ)
    (hm : ∀ i, (∑ f, if i ∈ P f then w f else 0) = if i ∈ S then θ else 0)
    (y : V → ℝ) :
    (∑ f, w f * (∑ i ∈ P f, y i)) = θ * ∑ i ∈ S, y i := by
  rw [interchange]
  simp only [hm, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]

set_option maxHeartbeats 550000 in
theorem average {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (N : V → Finset V) (hn : ∀ x, x ∈ N x)
    (hsym : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (y : V → ℝ) (hy : ∀ i, 0 ≤ y i)
    (S : Finset V) (hK : ∀ x, (S ∩ N x).card ≤ 2)
    {θ : ℝ} (hθ : 1/2 ≤ θ) (h1 : θ ≤ 1)
    (a C : ℝ)
    (hb : ∀ P : Finset V, a * P.card + (∑ g ∈ P, y g) +
      2 * (∑ g ∈ P.biUnion N, y g) ≤ C) :
    a * θ * S.card + θ * (∑ i ∈ S, y i) +
      (θ * (2-θ) * (∑ g ∈ S, ∑ i ∈ N g, y i) +
        min (θ^2) (2*(1-θ)^2) * (∑ g ∈ S, y g)) ≤ C := by
  obtain ⟨P, w, hw0, hw, hm, hcov⟩ := sample N hn hsym S hK hθ h1
  have mc : (∑ f, w f * (P f).card) = θ * S.card := by
    simpa using marginals P w S θ hm (fun _ => 1)
  let c := min (θ^2) (2*(1-θ)^2)
  have ml : θ * (2-θ) * (∑ g ∈ S, ∑ i ∈ N g, y i) + c * (∑ g ∈ S, y g) ≤
      2 * (∑ f, w f * (∑ i ∈ (P f).biUnion N, y i)) := by
    rw [interchange (fun f => (P f).biUnion N), ← degree_sum N hsym]
    have cy : c * (∑ g ∈ S, y g) = ∑ i, (if i ∈ S then c else 0) * y i := by
      simp only [ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]
    rw [cy, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hcov i) (hy i)
  have top : (∑ f, w f * (a * (P f).card + (∑ i ∈ P f, y i) +
      2 * (∑ i ∈ (P f).biUnion N, y i))) ≤ C := by
    calc
      _ ≤ ∑ f, w f * C := sum_le_sum fun f _ =>
        mul_le_mul_of_nonneg_left (hb _) (hw0 f)
      _ = C := by rw [← sum_mul, hw, one_mul]
  simp only [mul_add, sum_add_distrib] at top
  have scale (b : ℝ) (z : (Finset V → Fin 3) → ℝ) :
      (∑ f, w f * (b * z f)) = b * ∑ f, w f * z f := by
    rw [mul_sum]
    exact sum_congr rfl fun f _ => mul_left_comm _ _ _
  rw [scale a (fun f => (P f).card), mc, marginals P w S θ hm y,
    scale 2 (fun f => ∑ i ∈ (P f).biUnion N, y i), ← mul_assoc] at top
  exact (add_le_add le_rfl ml).trans top

end LimitedRows
