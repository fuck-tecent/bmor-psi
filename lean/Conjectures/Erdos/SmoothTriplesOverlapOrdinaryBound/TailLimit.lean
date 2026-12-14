import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.TailBasic

namespace OrdinaryTailInput
open Filter Topology

noncomputable section

def lower (n : ℕ) (h : ℝ) (X : ℝ) : ℝ :=
  2*h^2 * (∑ i ∈ Finset.Icc 1 (n-2), ∑ j ∈ Finset.Icc 1 (n-2-i),
    hits X (i*h) (j*h))

def model (n : ℕ) (h : ℝ) : ℝ :=
  2*h^2 * (∑ i ∈ Finset.Icc 1 (n-2), ∑ j ∈ Finset.Icc 1 (n-2-i),
    Real.log (1-i*h) * Real.log (1-j*h))

private theorem bounds {n i : ℕ} {h : ℝ} (hh : 0 < h) (he : n*h = 3/28)
    (hi : 1 ≤ i) (hi' : i ≤ n) : 0 < i*h ∧ i*h ≤ 3/28 := by
  constructor
  · have : 0 < i := hi
    positivity
  · rw [← he]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hh.le

theorem lower_limit (law : pairLaw) (n : ℕ) (h : ℝ) (hh : 0 < h)
    (he : n*h = 3/28) :
    Tendsto (lower n h) atTop (𝓝 (model n h)) := by
  unfold lower model
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun i hi =>
    tendsto_finsetSum _ fun j hj => ?_)
  rw [Finset.mem_Icc] at hi hj
  obtain ⟨hu,hu'⟩ := bounds hh he hi.1 (by omega)
  obtain ⟨hv,hv'⟩ := bounds hh he hj.1 (by omega)
  exact law _ _ hu hu' hv hv'

theorem model_ge (n : ℕ) (h : ℝ) (hh : 0 < h) (he : n*h = 3/28) :
    2*h^4 * (∑ i ∈ Finset.Icc 1 (n-2), ∑ j ∈ Finset.Icc 1 (n-2-i),
      (i:ℝ)*(j:ℝ)) ≤ model n h := by
  have aux (u : ℝ) (hu : u ≤ 3/28) : u ≤ -Real.log (1-u) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1-u by linarith)]
  unfold model
  rw [show 2*h^4 = 2*h^2 * h^2 by ring, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_Icc] at hi hj
  obtain ⟨hu,hu'⟩ := bounds hh he hi.1 (by omega)
  obtain ⟨hv,hv'⟩ := bounds hh he hj.1 (by omega)
  have hm := mul_le_mul (aux _ hu') (aux _ hv') hv.le (hu.le.trans (aux _ hu'))
  rw [neg_mul_neg] at hm
  convert hm using 1
  ring

end

end OrdinaryTailInput
