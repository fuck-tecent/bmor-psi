import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.Scalar
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MainPrice

/-!
Positivity of the cell scale factor and asymptotic lower bound for the
two-mark totient mass `PM.Count.pairMass` on a valid cell. Adapted from
`Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MainPrice`
(our #3110 source `MainGrid` and `MainPrice`), Apache-2.0.
-/

open Finset Filter WangSieve WangS4
open scoped Classical Topology
noncomputable section

namespace PM.Cell

theorem scale_pos {c : PM.Cell} (hc : c.Valid) : 0 < c.scale := by
  have hs : 0 < c.s := by linarith [hc.slo]
  have ht : 0 < c.t := hs.trans_le hc.st
  have hSs : 0 < c.S + c.s := by linarith [hc.sS]
  have hTt : 0 < c.T + c.t := by linarith [hc.tT]
  unfold scale
  refine div_pos (mul_pos (div_pos (by linarith [hc.sS]) hSs)
    (div_pos (by linarith [hc.tT]) hTt)) ?_
  split_ifs <;> norm_num

end PM.Cell

namespace PM.Count

private lemma two_sub_div_add_lt_log_div {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    2 * (b - a) / (b + a) < Real.log (b / a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsum : 0 < b + a := by linarith
  let x : ℝ := (b - a) / (b + a)
  have hx : 0 < x := div_pos hba hsum
  have hlt : x < 1 := (div_lt_one hsum).mpr (by linarith)
  have hh := Real.sum_range_le_log_div hx.le hlt 2
  have he : (1 + x) / (1 - x) = b / a := by
    have h1 : 0 < 1 - x := sub_pos.mpr hlt
    rw [div_eq_div_iff h1.ne' ha.ne']
    unfold x
    field_simp
    ring
  rw [he] at hh
  norm_num [sum_range_succ] at hh
  have hx3 : 0 < x ^ 3 / 3 := by positivity
  have h2x : 2 * (b - a) / (b + a) = 2 * x := mul_div_assoc 2 (b - a) (b + a)
  linarith

private lemma upper_triangle_half (S : Finset ℕ) (w : ℕ → ℝ) :
    (∑ p ∈ S, ∑ q ∈ S with p < q, w p * w q) =
      ((∑ p ∈ S, w p) * (∑ q ∈ S, w q) - ∑ p ∈ S, w p ^ 2) / 2 := by
  let f (p q : ℕ) : ℝ := if p < q then w p * w q else 0
  have hsplit (p q : ℕ) :
      w p * w q = f p q + f q p + if p = q then w p ^ 2 else 0 := by
    rcases lt_trichotomy p q with h | rfl | h
    · simp [f, h, h.ne, not_lt.mpr h.le]
    · simp [f, sq]
    · simp [f, h, h.ne', not_lt.mpr h.le, mul_comm]
  have hprod : (∑ p ∈ S, w p) * (∑ q ∈ S, w q) = ∑ p ∈ S, ∑ q ∈ S, w p * w q := by
    rw [sum_mul]
    simp_rw [mul_sum]
  simp_rw [hsplit, sum_add_distrib] at hprod
  have hf1 : (∑ p ∈ S, ∑ q ∈ S, f p q) = ∑ p ∈ S, ∑ q ∈ S with p < q, w p * w q := by
    simp [f, sum_filter]
  have hf2 : (∑ p ∈ S, ∑ q ∈ S, f q p) = ∑ p ∈ S, ∑ q ∈ S with p < q, w p * w q := by
    rw [sum_comm]
    exact hf1
  have hdiag : (∑ p ∈ S, ∑ q ∈ S, if p = q then w p ^ 2 else 0) = ∑ p ∈ S, w p ^ 2 := by
    refine sum_congr rfl fun p hp => ?_
    rw [sum_ite_eq, ite_eq_left hp]
  rw [hf1, hf2, hdiag] at hprod
  linarith

private lemma separated_prod {c : PM.Cell} (hsep : c.S ≤ c.t) (N : ℕ) :
    pairMass c N = (∑ p ∈ c.left N, phiWeight p) * (∑ q ∈ c.right N, phiWeight q) := by
  unfold pairMass
  rw [sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  have hlt : ∀ q ∈ c.right N, p < q := by
    intro q hq
    obtain ⟨hpN, hpp, _, _, _, hpS⟩ := mem_marks.mp hp
    obtain ⟨_, _, _, _, hqt, _⟩ := mem_marks.mp hq
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := le_trans (by decide : 1 ≤ 2) (hpp.two_le.trans hpN)
      exact_mod_cast this
    have hpow : (N : ℝ) ^ c.S ≤ (N : ℝ) ^ c.t :=
      Real.rpow_le_rpow_of_exponent_le hN1 hsep
    have hreal : (p : ℝ) < (q : ℝ) := lt_of_lt_of_le hpS (hpow.trans hqt)
    exact_mod_cast hreal
  rw [filter_true_of_mem hlt]

theorem mass_lower {c : PM.Cell} (hc : c.Valid) :
    ∀ᶠ N : ℕ in Filter.atTop, c.scale ≤ pairMass c N := by
  have hs : 0 < c.s := by linarith [hc.slo]
  have hS1 : c.S ≤ 1 := by linarith [hc.shi]
  have ht : 0 < c.t := hs.trans_le hc.st
  have hT1 : c.T ≤ 1 := by linarith [hc.thi]
  have hleft : Tendsto (fun N : ℕ => ∑ p ∈ c.left N, phiWeight p)
      atTop (𝓝 (Real.log (c.S / c.s))) :=
    BB.Main.tendsto_marks hs hc.sS.le hS1
  have hright : Tendsto (fun N : ℕ => ∑ q ∈ c.right N, phiWeight q)
      atTop (𝓝 (Real.log (c.T / c.t))) :=
    BB.Main.tendsto_marks ht hc.tT.le hT1
  have hlogS : 2 * (c.S - c.s) / (c.S + c.s) < Real.log (c.S / c.s) :=
    two_sub_div_add_lt_log_div hs hc.sS
  have hlogT : 2 * (c.T - c.t) / (c.T + c.t) < Real.log (c.T / c.t) :=
    two_sub_div_add_lt_log_div ht hc.tT
  have hposS : 0 < 2 * (c.S - c.s) / (c.S + c.s) :=
    div_pos (by linarith [hc.sS]) (by linarith [hc.sS])
  have hposT : 0 < 2 * (c.T - c.t) / (c.T + c.t) :=
    div_pos (by linarith [hc.tT]) (by linarith [hc.tT])
  have hmul : (2 * (c.S - c.s) / (c.S + c.s)) * (2 * (c.T - c.t) / (c.T + c.t)) <
      Real.log (c.S / c.s) * Real.log (c.T / c.t) :=
    mul_lt_mul'' hlogS hlogT hposS.le hposT.le
  rcases hc.sep with ⟨hst, hST⟩ | hsep
  · have hdiag : Tendsto (fun N : ℕ => ∑ p ∈ c.left N, phiWeight p ^ 2) atTop (𝓝 0) :=
      BB.Main.tendsto_diag hs hc.sS.le hS1
    have heq : pairMass c = fun N : ℕ =>
        ((∑ p ∈ c.left N, phiWeight p) * (∑ q ∈ c.left N, phiWeight q) -
          ∑ p ∈ c.left N, phiWeight p ^ 2) / 2 := by
      ext N
      have hrl : c.right N = c.left N := by simp [Cell.left, Cell.right, hst, hST]
      unfold pairMass
      rw [hrl, upper_triangle_half]
    have htend : Tendsto (pairMass c) atTop
        (𝓝 ((Real.log (c.S / c.s) * Real.log (c.S / c.s) - 0) / 2)) := by
      rw [heq]
      exact ((hleft.mul hleft).sub hdiag).div_const 2
    have hlt : c.scale < (Real.log (c.S / c.s) * Real.log (c.S / c.s) - 0) / 2 := by
      have hmul' : (2 * (c.S - c.s) / (c.S + c.s)) * (2 * (c.S - c.s) / (c.S + c.s)) <
          Real.log (c.S / c.s) * Real.log (c.S / c.s) := by
        simpa only [← hst, ← hST] using hmul
      unfold Cell.scale
      rw [ite_eq_left hst, ← hst, ← hST]
      linarith
    exact (htend.eventually (eventually_gt_nhds hlt)).mono fun _ h => h.le
  · have hne : c.s ≠ c.t := (lt_of_lt_of_le hc.sS hsep).ne
    have heq : pairMass c = fun N : ℕ =>
        (∑ p ∈ c.left N, phiWeight p) * (∑ q ∈ c.right N, phiWeight q) :=
      funext (separated_prod hsep)
    have htend : Tendsto (pairMass c) atTop
        (𝓝 (Real.log (c.S / c.s) * Real.log (c.T / c.t))) := by
      rw [heq]
      exact hleft.mul hright
    have hlt : c.scale < Real.log (c.S / c.s) * Real.log (c.T / c.t) := by
      unfold Cell.scale
      rw [ite_eq_right hne, div_one]
      exact hmul
    exact (htend.eventually (eventually_gt_nhds hlt)).mono fun _ h => h.le

end PM.Count
end
