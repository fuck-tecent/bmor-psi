import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RowCompletion
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.Difference

namespace RivatSargos2001

open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_add eK_norm)
noncomputable section

/-- The row-dependent product cutoffs in a Type I sum can be removed for a
    single common additive frequency at a logarithmic cost. -/
theorem typeI_remove_cutoff (K A B : Finset ℕ) (γ : ℝ) (e coeff : ℕ → ℂ)
    (lo hi : ℕ → ℕ) {Q : ℕ} (hQ : 1 ≤ Q) (hB : ∀ n ∈ B, n < Q) (hhi : ∀ m ∈ K, hi m < Q)
    (ha : ∀ m ∈ K, ‖coeff m‖ ≤ 1) (T : ℝ) (hT : 0 ≤ T)
    (ht : ∀ ξ : ℝ, ∑ m ∈ K, ‖∑ h ∈ A, ∑ n ∈ B,
       e h * typeIPhase ((h : ℝ)*((m : ℝ)*n)^γ + (n : ℝ)*ξ)‖ ≤ T) :
    ‖∑ h ∈ A, e h * ∑ m ∈ K, coeff m *
      ∑ n ∈ B.filter (fun n => lo m < n ∧ n ≤ hi m),
        typeIPhase ((h : ℝ)*((m : ℝ)*n)^γ)‖ ≤ (2+Real.log (Q : ℝ))*T := by
  let F (m n : ℕ) := ∑ h ∈ A, e h * typeIPhase ((h : ℝ)*((m : ℝ)*n)^γ)
  have hphase (h m n : ℕ) (ξ : ℝ) :
      eK (ξ*n) * typeIPhase ((h : ℝ)*((m : ℝ)*n)^γ) =
        typeIPhase ((h : ℝ)*((m : ℝ)*n)^γ + (n : ℝ)*ξ) := by
    change _ * eK _ = eK _
    rw [← eK_add]
    congr 1; ring
  have hcut := row_interval_completion K B hQ hB lo hi hhi F T hT (fun ξ => by
    have heq (m : ℕ) :
        (∑ n ∈ B, eK (ξ*n) * F m n) =
        ∑ h ∈ A, ∑ n ∈ B, e h * typeIPhase ((h : ℝ)*((m : ℝ)*n)^γ + (n : ℝ)*ξ) := by
      unfold F
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro h _
      apply sum_congr rfl; intro n _
      rw [← hphase, mul_left_comm]
    simpa only [heq] using ht ξ)
  have hr (m : ℕ) :
      (∑ h ∈ A, e h * (coeff m * ∑ n ∈ B.filter (fun n => lo m < n ∧ n ≤ hi m),
        typeIPhase ((h : ℝ)*((m : ℝ)*n)^γ))) =
      coeff m * ∑ n ∈ B.filter (fun n => lo m < n ∧ n ≤ hi m), F m n := by
    unfold F
    rw [sum_comm (s := B.filter _) (t := A), mul_sum]
    apply sum_congr rfl; intro h _
    rw [← mul_sum]
    ring
  calc
    _ = ‖∑ m ∈ K, coeff m * ∑ n ∈ B.filter (fun n => lo m < n ∧ n ≤ hi m), F m n‖ := by
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro m _
      simpa only [mul_sum] using hr m
    _ ≤ ∑ m ∈ K, ‖∑ n ∈ B.filter (fun n => lo m < n ∧ n ≤ hi m), F m n‖ := by
      apply (norm_sum_le _ _).trans (sum_le_sum (fun m hm => ?_))
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha m hm)
    _ ≤ _ := hcut

/-- Uniform estimates for the common twisted rectangle give all incomplete
    hyperbolic blocks x < mn ≤ y at once. The cutoff loss depends only on N. -/
theorem typeI_hyperbola_completion (K A : Finset ℕ) (N : ℕ) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hK : ∀ m ∈ K, 0 < m) (γ : ℝ) (e coeff : ℕ → ℂ)
    (ha : ∀ m ∈ K, ‖coeff m‖ ≤ 1) (T : ℝ) (hT : 0 ≤ T)
    (ht : ∀ ξ : ℝ, ∑ m ∈ K, ‖∑ h ∈ A, ∑ n ∈ Ioc N (2*N),
       e h * typeIPhase ((h : ℝ)*((m : ℝ)*n)^γ + (n : ℝ)*ξ)‖ ≤ T) :
    ‖∑ h ∈ A, e h * ∑ m ∈ K, coeff m *
      ∑ n ∈ (Ioc N (2*N)).filter (fun n : ℕ => x < (m : ℝ)*n ∧ (m : ℝ)*n ≤ y),
        typeIPhase ((h : ℝ)*((m : ℝ)*n)^γ)‖ ≤ (2+Real.log ((2*N+1 : ℕ) : ℝ))*T := by
  let lo (m : ℕ) := ⌊x/(m : ℝ)⌋₊
  let hi (m : ℕ) := min (2*N) ⌊y/(m : ℝ)⌋₊
  have cut (m : ℕ) (hm : m ∈ K) :
      (Ioc N (2*N)).filter (fun n : ℕ => x < (m : ℝ)*n ∧ (m : ℝ)*n ≤ y) =
      (Ioc N (2*N)).filter (fun n => lo m < n ∧ n ≤ hi m) := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hK m hm
    ext n
    simp only [mem_filter, mem_Ioc, lo, hi, le_min_iff,
      Nat.floor_lt (div_nonneg hx hm0.le), Nat.le_floor_iff (div_nonneg hy hm0.le),
      div_lt_iff₀ hm0, le_div_iff₀ hm0, mul_comm (n : ℝ) (m : ℝ)]
    tauto
  have eqsum (h : ℕ) :
      (∑ m ∈ K, coeff m * ∑ n ∈ (Ioc N (2*N)).filter
        (fun n : ℕ => x < (m : ℝ)*n ∧ (m : ℝ)*n ≤ y), typeIPhase ((h : ℝ)*((m : ℝ)*n)^γ)) =
      ∑ m ∈ K, coeff m * ∑ n ∈ (Ioc N (2*N)).filter (fun n => lo m < n ∧ n ≤ hi m),
        typeIPhase ((h : ℝ)*((m : ℝ)*n)^γ) := by
    apply sum_congr rfl; intro m hm
    rw [cut m hm]
  simp_rw [eqsum]
  exact typeI_remove_cutoff K A (Ioc N (2*N)) γ e coeff lo hi (Q := 2*N+1) (by omega)
    (fun n hn => Nat.lt_succ_of_le (mem_Ioc.mp hn).2)
    (fun m _ => Nat.lt_succ_of_le (min_le_left _ _)) ha T hT ht

end
end RivatSargos2001

