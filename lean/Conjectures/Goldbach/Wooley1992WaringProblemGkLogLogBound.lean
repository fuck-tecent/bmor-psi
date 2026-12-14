import Mathlib
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.SmoothDensity
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.EfficientDifferencingIter
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcs

/-!
# Wooley (1992): `G(k) ≤ k (log k + log log k + O(1))`

Final assembly for Gap `L-goldbach-wooley-1992-waring-problem-gk-log-log-bound`,
combining:
- Smooth number positive density (`SmoothDensity.exists_smoothSet_card_ge`),
- Wooley's repeated efficient differencing permissible exponents
  (`EfficientDifferencingIter.wooley_permissible_exponent`),
- Wooley's minor-arc `L^∞` bound for smooth Weyl sums
  (`WaringCircleMinorArcs.minorArc_smoothWeylSum_bound_wooley`),
- Hardy-Littlewood circle method assembly with major-arc singular series positivity
  (`WaringCircleAssembly.wooley_waring_gk_bound_of_hyp`).
-/

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.Entry

open scoped BigOperators
open Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound
open Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly

/-- Bridge between `WaringCircleAssembly.smoothSet` and `SmoothNumbers.smoothSet`. -/
private theorem smoothSet_eq_core (P R : ℕ) :
    WaringCircleAssembly.smoothSet P R =
      Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.smoothSet P R := by
  ext n
  simp only [WaringCircleAssembly.smoothSet,
    Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.smoothSet,
    Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]

/-- Bridge between `WaringCircleAssembly.smoothMeanValue` and
`EfficientDifferencingPrep.smoothMeanValue`. -/
private theorem smoothMeanValue_eq_core (k s P R : ℕ) :
    WaringCircleAssembly.smoothMeanValue k s P R =
      Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.smoothMeanValue k s P R := by
  unfold WaringCircleAssembly.smoothMeanValue
    Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.smoothMeanValue
  apply intervalIntegral.integral_congr
  intro α _
  refine congrArg (fun z : ℂ => ‖z‖ ^ (2 * s)) ?_
  unfold WaringCircleAssembly.smoothWeylSum
    Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.smoothWeylSum
  rw [smoothSet_eq_core]
  rfl

/-- Smooth density hypothesis discharged from `SmoothDensity.exists_smoothSet_card_ge`. -/
private theorem smoothDensityHyp_proved : SmoothDensityHyp := by
  intro η hη0 hη1
  obtain ⟨c, hc_pos, P0, hP0, hbound⟩ := exists_smoothSet_card_ge hη0 hη1
  refine ⟨c, hc_pos, P0, hP0, fun P hP => ?_⟩
  rw [smoothSet_eq_core]
  exact hbound P hP

/-- Permissible exponent hypothesis for `wooleyDeltaCk` discharged from
`EfficientDifferencingIter.wooley_permissible_exponent`. -/
private theorem permissibleExponentHyp_wooley : PermissibleExponentHyp wooleyDeltaCk := by
  intro k s hk _hs ε hε
  obtain ⟨η₀, hη₀_pos, hη₀_le, hbound⟩ := wooley_permissible_exponent hk s ε hε
  refine ⟨η₀, hη₀_pos, hη₀_le, fun η hη_pos hη_le => ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := hbound η hη_pos hη_le
  refine ⟨C, hC_pos, fun P hP => ?_⟩
  rw [smoothMeanValue_eq_core]
  exact hC P hP

/-- Decay bound `wooleyDeltaCk k s ≤ 1 / log k` whenever `k ≥ 3` and
`2 * s ≥ k * (log k + log log k + 4)`. -/
private theorem delta_le_inv_log {k s : ℕ} (hk : 3 ≤ k)
    (h2s : (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) ≤ 2 * (s : ℝ)) :
    wooleyDeltaCk k s ≤ 1 / Real.log (k : ℝ) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_gt1 : (1 : ℝ) < Real.log (k : ℝ) := by
    have h1 : Real.exp 1 < (k : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    have h2 := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hc_pos : 0 < wooleyCk k := wooleyCk_pos hk
  have hc_le : wooleyCk k ≤ 1 := wooleyCk_le_one hk
  have hdelta_le :
      wooleyDeltaCk k s ≤ (k : ℝ) * Real.exp (1 - 2 * wooleyCk k * (s : ℝ) / (k : ℝ)) :=
    wooleyDelta_le_exp hk hc_pos hc_le s
  have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) - 1 := Real.log_le_sub_one_of_pos hk_pos
  have hloglog_le : Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hlog_pos
  have hsum_le : Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4 ≤ 3 * (k : ℝ) := by
    linarith
  have hdiv_le : (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) / (k : ℝ) ≤ 3 := by
    rw [div_le_iff₀ hk_pos]
    exact hsum_le
  have h2s_div :
      Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4 ≤ 2 * (s : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    linarith
  have hexp_arg :
      1 - 2 * wooleyCk k * (s : ℝ) / (k : ℝ) ≤
        -(Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))) := by
    have hmul :
        wooleyCk k * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) ≤
          2 * wooleyCk k * (s : ℝ) / (k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left h2s_div hc_pos.le
      calc wooleyCk k * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4)
          ≤ wooleyCk k * (2 * (s : ℝ) / (k : ℝ)) := h1
        _ = 2 * wooleyCk k * (s : ℝ) / (k : ℝ) := by ring
    have hexpand :
        wooleyCk k * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) =
          (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) -
            (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) / (k : ℝ) := by
      unfold wooleyCk
      field_simp [hk_pos.ne']
    linarith
  calc wooleyDeltaCk k s
      ≤ (k : ℝ) * Real.exp (1 - 2 * wooleyCk k * (s : ℝ) / (k : ℝ)) := hdelta_le
    _ ≤ (k : ℝ) * Real.exp (-(Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hk_pos.le
    _ = (k : ℝ) * (Real.exp (-Real.log (k : ℝ)) * Real.exp (-Real.log (Real.log (k : ℝ)))) := by
        rw [← Real.exp_add]; congr 2; ring
    _ = (k : ℝ) * (((k : ℝ)⁻¹) * (Real.log (k : ℝ))⁻¹) := by
        rw [Real.exp_neg, Real.exp_neg, Real.exp_log hk_pos, Real.exp_log hlog_pos]
    _ = 1 / Real.log (k : ℝ) := by
        rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul, one_div]

/-- Zero-padding a representation of `N` as a sum of `s₀` `k`-th powers to `s ≥ s₀` `k`-th powers. -/
private lemma sum_pow_pad {k s₀ s N : ℕ} (hk : 1 ≤ k) (hs : s₀ ≤ s)
    (x : Fin s₀ → ℕ) (hx : ∑ i : Fin s₀, (x i) ^ k = N) :
    ∃ y : Fin s → ℕ, Finset.sum Finset.univ (fun i : Fin s => (y i) ^ k) = N := by
  have hk0 : k ≠ 0 := by omega
  by_cases hs0 : s₀ = 0
  · subst hs0
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hx
    subst hx
    exact ⟨fun _ => 0, by simp [zero_pow hk0]⟩
  let y : Fin s → ℕ := fun i => if h : i.1 < s₀ then x ⟨i.1, h⟩ else 0
  refine ⟨y, ?_⟩
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin s)))
    (p := fun i : Fin s => i.1 < s₀) (f := fun i : Fin s => (y i) ^ k)).symm
  have hzero :
      ∑ i ∈ (Finset.univ : Finset (Fin s)).filter (fun i : Fin s => ¬ i.1 < s₀), (y i) ^ k = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hnot : ¬ i.1 < s₀ := (Finset.mem_filter.mp hi).2
    simp [y, hnot, zero_pow hk0]
  have hbij :
      ∑ i ∈ (Finset.univ : Finset (Fin s)).filter (fun i : Fin s => i.1 < s₀), (y i) ^ k =
        ∑ j : Fin s₀, (x j) ^ k := by
    refine Finset.sum_nbij'
      (fun i => ⟨min i.1 (s₀ - 1), by omega⟩)
      (fun j => Fin.castLE hs j)
      (fun i _ => Finset.mem_univ _)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun i hi => ?_)
      (fun j _ => ?_)
      (fun i hi => ?_)
    · have hi' : i.1 < s₀ := (Finset.mem_filter.mp hi).2
      ext; simp [Fin.castLE]; omega
    · ext; simp [Fin.castLE]; omega
    · have hi' : i.1 < s₀ := (Finset.mem_filter.mp hi).2
      have hmin : min i.1 (s₀ - 1) = i.1 := by omega
      simp [y, hi', hmin]
  rw [hsplit, hzero, add_zero, hbij, hx]

/-- Main assembly theorem proving Wooley's (1992) bound `G(k) ≤ k (log k + log log k + C)`. -/
theorem main_wooley_waring_gk_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ k s : ℕ, 3 ≤ k →
        (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + C) ≤ (s : ℝ) →
          ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
            ∃ x : Fin s → ℕ, Finset.sum Finset.univ (fun i : Fin s => (x i) ^ k) = N := by
  obtain ⟨C₀, hC₀⟩ := wooley_waring_gk_bound_of_hyp (C_min := (100 : ℝ)) (by norm_num)
    smoothDensityHyp_proved
    permissibleExponentHyp_wooley
    (fun _ _ hk h2s => delta_le_inv_log hk h2s)
    (fun _ hk _ hc_pos hc_le => minorArc_smoothWeylSum_bound_wooley hk hc_pos hc_le)
  refine ⟨max C₀ 1, lt_of_lt_of_le (by norm_num) (le_max_right C₀ 1), ?_⟩
  intro k s hk hs
  obtain ⟨s₀, hs₀_le_bound, N₀, hN₀⟩ := hC₀ k hk
  have hs₀_le_s : s₀ ≤ s := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hC_le : C₀ ≤ max C₀ 1 := le_max_left C₀ 1
    have h1 : (s₀ : ℝ) ≤ (s : ℝ) := by
      calc (s₀ : ℝ)
          ≤ (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + C₀) := hs₀_le_bound
        _ ≤ (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + max C₀ 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
        _ ≤ (s : ℝ) := hs
    exact_mod_cast h1
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨x, hx⟩ := hN₀ N hN
  exact sum_pow_pad (by omega) hs₀_le_s x hx

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.Entry

theorem Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound :
    letI := Classical.propDecidable;
    ∃ C : ℝ, 0 < C ∧
      ∀ k s : ℕ, 3 ≤ k →
        (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + C) ≤ (s : ℝ) →
          ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
            ∃ x : Fin s → ℕ, Finset.sum Finset.univ (fun i : Fin s => (x i) ^ k) = N :=
  Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.Entry.main_wooley_waring_gk_bound
