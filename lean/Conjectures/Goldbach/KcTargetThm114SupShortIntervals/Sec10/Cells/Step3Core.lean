import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.PerronW

/-! Proposition 10.17, Step 3 (the major arcs), the analytic core: two cells are removed by
two applications of the weighted truncated Perron formula (`KcSec10.Bil.perron_weighted`).
Block (e), owner KTe.

For a finite family of terms `G i` with two multipliers `a i`, `b i` and two products
`v i`, `v' i`, the sum of the `G i` with `v i` in the open interval of `a i` and `v' i` in the
open interval of `b i` is bounded by `P² B + P E₂ + E₁`, where `B` bounds every doubly twisted
and doubly weighted sum `∑ h'(b) h(a) G (v)^(it) (v')^(it')`, `P = 1 + log max(1, Tℓ)`, and
`E₁, E₂` are the Perron errors. -/

namespace KcSec10.Cells

open Complex Finset

/-- The Perron error of one term. -/
noncomputable def perrErr (lo hi : ℝ) (ℓ T : ℝ) (v : ℕ) : ℝ :=
  min (2 + Real.log (max 1 (T * ℓ)))
    (1 / (Real.pi * T * |Real.log (v / lo)|) + 1 / (Real.pi * T * |Real.log (v / hi)|))

theorem perron_two_cells {ι : Type*} (s : Finset ι) (a b v v' : ι → ℕ) (G : ι → ℂ)
    (lo hi : ℕ → ℝ) (hlo : ∀ x, 0 < lo x) (hlh : ∀ x, lo x ≤ hi x)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓb : ∀ x, Real.log (hi x) - Real.log (lo x) ≤ ℓ)
    (hv : ∀ i ∈ s, 0 < v i) (hv' : ∀ i ∈ s, 0 < v' i)
    (hvlo : ∀ i ∈ s, (v i : ℝ) ≠ lo (a i)) (hvhi : ∀ i ∈ s, (v i : ℝ) ≠ hi (a i))
    (hv'lo : ∀ i ∈ s, (v' i : ℝ) ≠ lo (b i)) (hv'hi : ∀ i ∈ s, (v' i : ℝ) ≠ hi (b i))
    (T Bm : ℝ) (hT : 0 < T)
    (hmaj : ∀ t t' : ℝ, |t| ≤ T → |t'| ≤ T → ∀ h h' : ℕ → ℂ, (∀ x, ‖h x‖ ≤ 1) →
      (∀ x, ‖h' x‖ ≤ 1) →
      ‖∑ i ∈ s, h' (b i) * (h (a i) * G i * (v i : ℂ) ^ (I * (t : ℂ))) *
        (v' i : ℂ) ^ (I * (t' : ℂ))‖ ≤ Bm) :
    ‖∑ i ∈ s, (if lo (a i) < v i ∧ (v i : ℝ) < hi (a i) then
        (if lo (b i) < v' i ∧ (v' i : ℝ) < hi (b i) then G i else 0) else 0)‖ ≤
      (1 + Real.log (max 1 (T * ℓ))) *
          ((1 + Real.log (max 1 (T * ℓ))) * Bm +
            ∑ i ∈ s, ‖G i‖ * perrErr (lo (b i)) (hi (b i)) ℓ T (v' i)) +
        ∑ i ∈ s, ‖G i‖ * perrErr (lo (a i)) (hi (a i)) ℓ T (v i) := by
  set P := 1 + Real.log (max 1 (T * ℓ))
  set F : ι → ℂ := fun i => if lo (b i) < v' i ∧ (v' i : ℝ) < hi (b i) then G i else 0
  have hF : ∀ i, ‖F i‖ ≤ ‖G i‖ := fun i => by simp only [F]; split_ifs <;> simp
  -- the inner bound
  have hB : ∀ t : ℝ, |t| ≤ T → ∀ h : ℕ → ℂ, (∀ x, ‖h x‖ ≤ 1) →
      ‖∑ i ∈ s, h (a i) * F i * (v i : ℂ) ^ (I * (t : ℂ))‖ ≤
        P * Bm + ∑ i ∈ s, ‖G i‖ * perrErr (lo (b i)) (hi (b i)) ℓ T (v' i) := by
    intro t ht h hh
    have hrw : ∑ i ∈ s, h (a i) * F i * (v i : ℂ) ^ (I * (t : ℂ)) =
        ∑ i ∈ s, (if lo (b i) < v' i ∧ (v' i : ℝ) < hi (b i) then
          h (a i) * G i * (v i : ℂ) ^ (I * (t : ℂ)) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [F]; split_ifs <;> ring
    rw [hrw]
    have inner := KcSec10.Bil.perron_weighted s v' b
      (fun i => h (a i) * G i * (v i : ℂ) ^ (I * (t : ℂ))) lo hi hlo hlh ℓ hℓ hℓb hv' hv'lo
      hv'hi T Bm hT (fun t' ht' h' hh' => hmaj t t' ht ht' h h' hh hh')
    refine inner.trans (add_le_add le_rfl ?_)
    refine Finset.sum_le_sum fun i hiS => ?_
    have hn : ‖h (a i) * G i * (v i : ℂ) ^ (I * (t : ℂ))‖ ≤ ‖G i‖ := by
      rw [norm_mul, norm_mul, KcSec10.Bil.norm_natCpow_It _ (hv i hiS), mul_one]
      calc ‖h (a i)‖ * ‖G i‖ ≤ 1 * ‖G i‖ := mul_le_mul_of_nonneg_right (hh _) (norm_nonneg _)
        _ = ‖G i‖ := one_mul _
    have hm : 0 ≤ perrErr (lo (b i)) (hi (b i)) ℓ T (v' i) := by
      unfold perrErr
      apply le_min
      · have := Real.log_nonneg (le_max_left 1 (T * ℓ)); linarith
      · positivity
    exact mul_le_mul_of_nonneg_right hn hm
  have outer := KcSec10.Bil.perron_weighted s v a F lo hi hlo hlh ℓ hℓ hℓb hv hvlo hvhi T
    (P * Bm + ∑ i ∈ s, ‖G i‖ * perrErr (lo (b i)) (hi (b i)) ℓ T (v' i)) hT hB
  refine le_trans (le_of_eq ?_) (outer.trans (add_le_add le_rfl ?_))
  · rfl
  · refine Finset.sum_le_sum fun i _ => ?_
    have hm : 0 ≤ perrErr (lo (a i)) (hi (a i)) ℓ T (v i) := by
      unfold perrErr
      apply le_min
      · have := Real.log_nonneg (le_max_left 1 (T * ℓ)); linarith
      · positivity
    exact mul_le_mul_of_nonneg_right (hF i) hm

end KcSec10.Cells
