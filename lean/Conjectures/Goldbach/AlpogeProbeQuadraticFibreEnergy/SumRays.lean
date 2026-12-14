import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.FibreDefs
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.WidthSum

noncomputable section
namespace ProbeSieve
open Finset Filter

private lemma union_cost (I : Finset ℕ) (F : ℕ → Finset Quad)
    {x : ℝ} (hx : 0 ≤ x) (B : ℕ → ℝ)
    (h : ∀ i ∈ I, ((F i).card : ℝ) * x ≤ B i) :
    ((I.biUnion F).card : ℝ) * x ≤ ∑ i ∈ I, B i := by
  have hc : ((I.biUnion F).card : ℝ) ≤ ∑ i ∈ I, ((F i).card : ℝ) := by
    exact_mod_cast card_biUnion_le
  refine (mul_le_mul_of_nonneg_right hc hx).trans ?_
  rw [sum_mul]
  exact sum_le_sum h

private lemma union_cost_const (I : Finset ℕ) (F : ℕ → Finset Quad)
    {x : ℝ} (hx : 0 ≤ x) {B : ℝ} (hB : 0 ≤ B) {n : ℕ} (hn : I.card ≤ n)
    (h : ∀ i ∈ I, ((F i).card : ℝ) * x ≤ B) :
    ((I.biUnion F).card : ℝ) * x ≤ n * B := by
  refine (union_cost I F hx (fun _ => B) h).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hB

theorem sum_rays (hr : RayBound) : ∀ᶠ N : ℕ in atTop,
    ((params N).card : ℝ) * Real.log (N : ℝ) ^ 6 ≤
      10 * (N : ℝ) ^ 2 * Real.log (N : ℝ) * Real.log (N : ℝ) ^ (1 / 4 : ℝ) := by
  classical
  have ht : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hr, ht.eventually (eventually_ge_atTop 1)] with N hN hl
  change 1 ≤ Real.log (N : ℝ) at hl
  have hl₀ : 0 ≤ Real.log (N : ℝ) := zero_le_one.trans hl
  have hx : 0 ≤ Real.log (N : ℝ) ^ 6 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (width_sum N hl) (by positivity))
  rw [sum_mul]
  unfold params
  refine union_cost _ _ hx _ fun u _ => ?_
  rw [sq, mul_assoc, mul_assoc]
  refine union_cost_const _ _ hx (by positivity) (by rw [Nat.card_Icc]; omega) fun v _ => ?_
  refine union_cost_const _ _ hx (by positivity) ((card_filter_le _ _).trans_eq (card_range _))
    fun h hh => ?_
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hx) (hN u v h (mem_filter.mp hh).2)
  exact_mod_cast card_image_le

end ProbeSieve
