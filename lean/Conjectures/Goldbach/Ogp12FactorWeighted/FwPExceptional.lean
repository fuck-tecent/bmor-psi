import Conjectures.Goldbach.Ogp12FactorWeighted.FwPPenalty
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPHarmonic

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

lemma penalty_line {I : Finset ℤ} {P H K G : ℝ} (hP : 1 ≤ P)
    (hG : 1 ≤ G) (hH : 0 ≤ H) (hK : 0 < K)
    (p : ℤ → ℂ) (hp : ∀ k ∈ I, ‖p k‖ ≤ 1/K)
    (hh : ∀ k ∈ I, |(k:ℝ)| ≤ H) {k : ℤ} (hk : k ∈ I)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hrs : Rough P s) (hrt : Rough P t) (hgs : T s ≤ G) (hgt : T t ≤ G) :
    (∑ l ∈ I, ‖p l‖ * penalty s t (l-k)) ≤
      (s.gcd t:ℝ) * (1/K + 100 * (H/K) * G / P) := by
  have hP' : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hG' : 0 < G := lt_of_lt_of_le zero_lt_one hG
  calc
    _ ≤ ∑ l ∈ I, ‖p l‖ * ((if l=k then (s.gcd t:ℝ) else 0) +
        ((s.gcd t:ℝ)/P) * (excess s k l + excess t k l)) :=
      sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        (penalty_bound hP' hs ht hrs hrt k l) (norm_nonneg _)
    _ = ‖p k‖ * s.gcd t + ((s.gcd t:ℝ)/P) *
        ((∑ l ∈ I, ‖p l‖ * excess s k l) + (∑ l ∈ I, ‖p l‖ * excess t k l)) := by
      rw [← sum_add_distrib, mul_sum]
      simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',ite_eq_left hk]
      simp_rw [mul_left_comm ((s.gcd t:ℝ) / P)]
    _ ≤ 1/K * s.gcd t + ((s.gcd t:ℝ)/P) * (4 * (H/K) * G + 4 * (H/K) * G) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (hp _ hk) (by positivity))
          (mul_le_mul_of_nonneg_left (add_le_add (excess_weight hH hK p hp hh hk hgs)
            (excess_weight hH hK p hp hh hk hgt)) (by positivity))
    _ ≤ _ := by
      apply sub_nonneg.mp
      have h₁ : 0 ≤ 92 * (s.gcd t:ℝ) * (H/K) * G / P := by positivity
      exact h₁.trans_eq (by ring)

theorem exceptional {N : ℕ} {P G K H : ℝ} (hN : 1 ≤ N) (hP : 1 ≤ P)
    (hG : 1 ≤ G) (hK : 0 < K) (hH : 0 ≤ H)
    {S : Finset ℕ} (hs : S ⊆ Icc 1 N) (hr : ∀ s ∈ S, Rough P s)
    (hg : ∀ s ∈ S, T s ≤ G)
    (p : ℤ → ℂ) {I : Finset ℤ} (hp : (∑ k ∈ I, ‖p k‖) ≤ 1)
    (hk : ∀ k ∈ I, ‖p k‖ ≤ 1/K) (hh : ∀ k ∈ I, |(k:ℝ)| ≤ H) :
    (∑ k ∈ I, ∑ l ∈ I, ‖p k‖ * ‖p l‖ *
        ∑ s ∈ S, ∑ t ∈ S, penalty s t (l-k) / ((s:ℝ)*t)) ≤
      (1 + Real.log N)^3 * (1/K + 100 * (H/K) * G / P) := by
  have hP' : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hG' : 0 < G := lt_of_lt_of_le zero_lt_one hG
  let L := 1 + Real.log N
  let E := 1/K + 100 * (H/K) * G / P
  have hE : 0 ≤ E := by unfold E; positivity
  have hL : 0 ≤ L := add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN))
  have hk' : ∀ k ∈ I,
      (∑ l ∈ I, ‖p l‖ * (∑ s ∈ S, ∑ t ∈ S, penalty s t (l-k) / ((s:ℝ)*t))) ≤
      L^3 * E := by
    intro k hki
    calc
      _ = ∑ s ∈ S, ∑ t ∈ S, (∑ l ∈ I, ‖p l‖ * penalty s t (l-k)) / ((s:ℝ)*t) := by
        simp only [mul_sum, ← mul_div_assoc,sum_div]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ s ∈ S, ∑ t ∈ S, (s.gcd t:ℝ) * E / ((s:ℝ)*t) := by
        refine sum_le_sum fun s hss => sum_le_sum fun t htt => ?_
        exact div_le_div_of_nonneg_right (penalty_line hP hG hH hK p hk hh hki
          (mem_Icc.mp (hs hss)).1 (mem_Icc.mp (hs htt)).1 (hr _ hss) (hr _ htt)
          (hg _ hss) (hg _ htt)) (by positivity)
      _ = (∑ s ∈ S, ∑ t ∈ S, (s.gcd t:ℝ)/((s:ℝ)*t)) * E := by
        simp only [sum_mul]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (gcd_sum hN hs) hE
  calc
    _ ≤ ∑ k ∈ I, ‖p k‖ * (L^3 * E) := by
      refine sum_le_sum fun k hki => ?_
      simp only [mul_assoc,← mul_sum]
      exact mul_le_mul_of_nonneg_left (hk' k hki) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg hL _) hE) hp

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
