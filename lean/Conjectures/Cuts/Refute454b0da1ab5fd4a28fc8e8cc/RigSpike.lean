import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigNorm

namespace TFI.Rig

open Finset
variable {q : ℕ} [Fact q.Prime] {a : ZMod q} {t r : ℝ} {g : ZMod q → ℝ}

private theorem Normal.spike_sq_le (h : Normal a t r g) (h8 : q % 8 = 3) (x : ZMod q) :
    spike a t x ^ 2 ≤ (if x = 0 then (2*t)^2 else 0) +
      (if x = a then (2*t)^2 else 0) + (if x = -a then (2*t)^2 else 0) := by
  by_cases hx : x = 0
  · simp only [spike, ite_eq_left hx, neg_mul, neg_sq]
    exact le_trans (le_add_of_nonneg_right (by split <;> positivity))
      (le_add_of_nonneg_right (by split <;> positivity))
  have hdis : x = a → x ≠ -a := by
    intro hxa hxna
    rcases h.sq with h0 | hs
    · exact hx (hxa.trans h0)
    · have hxa' : χ x = 1 := hxa ▸ hs
      rw [hxna, χ_neg h8, hs] at hxa'
      norm_num at hxa'
  by_cases hxa : x = a
  · simp only [spike, δ, ite_eq_right hx, ite_eq_left hxa, ite_eq_right (hdis hxa)]
    simp
  · simp only [spike, δ, ite_eq_right hx, ite_eq_right hxa]
    split <;> simp

theorem Normal.nrm_spike (h : Normal a t r g) (h8 : q % 8 = 3) :
    nrm (spike a t) ≤ 4 * |t| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [nrm_sq]
  refine (sum_le_sum (s := univ) fun x _ => h.spike_sq_le h8 x).trans ?_
  simp only [sum_add_distrib, Fintype.sum_ite_eq', mul_pow, sq_abs]
  nlinarith [sq_nonneg t]

theorem Normal.spike_bound (h : Normal a t r g) (h8 : q % 8 = 3) :
    7/5 * (Real.sqrt q * nrm g) ≤ 4*|t| + nrm (R a t g) := by
  have heq : nrm (L g) ^ 2 = 2 * (q : ℝ) * nrm g ^ 2 := by
    rw [nrm_sq, nrm_sq]
    simpa only [← pow_two] using L_dot h8 h.support h.support
  have hL : 7/5 * (Real.sqrt q * nrm g) ≤ nrm (L g) := by
    apply le_of_sq_le_sq _ (nrm_nonneg _)
    rw [heq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ (q : ℝ) * nrm g ^ 2 by positivity]
  have hid : L g = fun x => spike a t x + R a t g x := by
    funext x
    unfold R
    ring
  refine hL.trans ?_
  rw [hid]
  exact (nrm_add_le _ _).trans (add_le_add_left (h.nrm_spike h8) _)

end TFI.Rig
