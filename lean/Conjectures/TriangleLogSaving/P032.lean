import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
open Filter Finset

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.P032 : ((∀ (C0 : ℝ) (Nseq : ℕ → ℕ) (diff Aseq : ℕ → ℝ),
  0 ≤ C0 →
  Filter.Tendsto Nseq Filter.atTop Filter.atTop →
  (∀ j : ℕ, 2 ≤ Nseq j ∧ 0 ≤ Aseq j ∧
    |diff j| ≤ 2 * C0 * Aseq j * Real.sqrt (Nseq j : ℝ) * (Real.log (2 * (Nseq j : ℝ))) ^ 2 + (Aseq j) ^ 2) →
  Filter.Tendsto (fun j : ℕ => |diff j| / ((Nseq j : ℝ) * (Real.log (2 * (Nseq j : ℝ))) ^ 2))
    Filter.atTop Filter.atTop →
  Filter.Tendsto (fun j : ℕ => Aseq j / Real.sqrt (Nseq j : ℝ)) Filter.atTop Filter.atTop) ∧
(∀ (U : Set ℕ) (σ B : ℝ),
  0 < σ → σ < 1 / 4 → 0 ≤ B →
  (∀ p ∈ U, Nat.Prime p ∧ 2 < p) →
  Summable (fun p : U => Real.rpow (p.1 : ℝ) (-σ)) →
  (∑' p : U, Real.rpow (p.1 : ℝ) (-σ)) ≤ B →
  ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → (∀ p ∈ S, p ∈ U ∧ p ≤ N) →
    (∑ p ∈ S, Real.log (p : ℝ)) ≤ B * Real.rpow (N : ℝ) σ * Real.log (N : ℝ))) := by
  constructor
  · intro C N D A hc _ hi hd
    apply tendsto_atTop.2
    intro b
    let M := max b 0
    have mp : 0 ≤ M := le_max_right _ _
    filter_upwards [hd.eventually (eventually_gt_atTop (2*C*M+M^2))] with j hj
    obtain ⟨hn,ha,he⟩ := hi j
    have n : (2:ℝ) ≤ N j := by exact_mod_cast hn
    have np : 0 < (N j:ℝ) := by linarith
    let L := Real.log (2*(N j:ℝ))
    have hl : 1 ≤ L := by
      unfold L
      rw [Real.le_log_iff_exp_le (by positivity)]
      linarith [Real.exp_one_lt_d9]
    have l : 1 ≤ L^2 := one_le_pow₀ hl
    have lp : 0 < L := by linarith
    have sp := Real.sqrt_pos.mpr np
    change 2*C*M+M^2 < |D j| / ((N j:ℝ)*L^2) at hj
    rw [lt_div_iff₀ (by positivity)] at hj
    by_contra! h
    have am : A j ≤ M * Real.sqrt (N j) :=
      (div_le_iff₀ sp).mp (h.le.trans (le_max_left _ _))
    have e1 := mul_le_mul_of_nonneg_right am
      (show 0 ≤ 2*C*Real.sqrt (N j)*L^2 by positivity)
    have e2 : (A j)^2 ≤ (M*Real.sqrt (N j))^2*L^2 :=
      (pow_le_pow_left₀ ha am _).trans (le_mul_of_one_le_right (sq_nonneg _) l)
    rw [mul_pow,Real.sq_sqrt np.le] at e2
    have e3 : 2*C*(A j)*Real.sqrt (N j)*L^2 ≤ 2*C*M*(N j)*L^2 := by
      calc
        _ ≤ (M * Real.sqrt (N j)) * (2*C*Real.sqrt (N j)*L^2) := by linarith only [e1]
        _ = 2*C*M*(N j)*L^2 := by
          linear_combination 2*C*M*L^2 * Real.sq_sqrt np.le
    change |D j| ≤ 2*C*A j*Real.sqrt (N j)*L^2 + (A j)^2 at he
    linarith only [e3,e2,he,hj]
  · intro U σ B hσ _ hb hu hs ht N S hn hS
    let i : ↥S ↪ U := ⟨fun p => ⟨p.val,(hS p.val p.property).1⟩,
      fun p q e => Subtype.ext (congrArg (fun x : U => x.val) e)⟩
    have e : (∑ p ∈ S, (p:ℝ)^(-σ)) ≤ B := by
      have m := (hs.sum_le_tsum (S.attach.map i) (fun p _ => Real.rpow_nonneg (by positivity) _)).trans ht
      rw [sum_map] at m
      rw [← sum_attach S]
      exact m
    have nr : (2:ℝ) ≤ N := by exact_mod_cast hn
    have nl := Real.log_nonneg (show (1:ℝ) ≤ N by linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e
      (Real.rpow_nonneg (by positivity) σ)) nl)
    rw [sum_mul,sum_mul]
    apply sum_le_sum
    intro p hp
    have pp : (0:ℝ) < p := by exact_mod_cast (hu _ (hS p hp).1).1.pos
    have pn : (p:ℝ) ≤ N := by exact_mod_cast (hS p hp).2
    apply (Real.log_le_log pp pn).trans
    apply le_mul_of_one_le_left nl
    rw [Real.rpow_neg pp.le,← div_eq_inv_mul,one_le_div (by positivity)]
    exact Real.rpow_le_rpow pp.le pn hσ.le
