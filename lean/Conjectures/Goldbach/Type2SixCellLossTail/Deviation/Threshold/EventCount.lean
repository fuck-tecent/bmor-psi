import Mathlib
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Model.DeviationEvent
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Threshold.KcDeviationProgressionThreshold

/- Source: KcDeviationGlobalFormV2.Threshold.EventCount, goldbach-proofs at b186280b, under the repository license. -/

/- Exact event data and the published progression threshold, with all domains retained. -/
namespace Goldbach.GlobalDeviation

open Finset
open scoped Classical
noncomputable section

theorem primeWeight_eq_threshold (n : ℕ) : primeWeight n = KcDeviation.primeWeight n := by
  by_cases h : Nat.Prime n
  · simp [primeWeight, KcDeviation.primeWeight, h]
  · simp [primeWeight, KcDeviation.primeWeight, h]

theorem twinFactor_eq_threshold (n : ℕ) : twinFactor n = KcDeviation.twinFactor n := by
  by_cases h : Nat.Prime n ∧ 2 < n
  · simp [twinFactor, KcDeviation.twinFactor, h]
  · simp [twinFactor, KcDeviation.twinFactor, h]

theorem C2_eq_threshold : C2 = KcDeviation.twinConst := by
  unfold C2 KcDeviation.twinConst
  exact tprod_congr fun n => twinFactor_eq_threshold n

theorem Rprime_eq_threshold (n : ℕ) : Rprime n = KcDeviation.goldbachR n := by
  unfold Rprime KcDeviation.goldbachR
  exact Finset.sum_congr rfl (by intro p hp; simp only [primeWeight_eq_threshold])

theorem S_eq_threshold (n : ℕ) : S n = KcDeviation.singularSeriesS n := by
  unfold S KcDeviation.singularSeriesS
  rw [C2_eq_threshold]

theorem threshold_bound_named (hGRH : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N θ : ℝ), 3 ≤ N → 0 < θ → θ ≤ 1 →
      ∀ (a d : ℤ) (m : ℕ), d ≠ 0 →
        (((Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ);
          N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
            |Rprime n.toNat - (n : ℝ) * S n.toNat| > θ * (n : ℝ))).card : ℝ) ≤
          C * (1 / θ ^ 2) * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by
  classical
  obtain ⟨C, hC, h⟩ := KcDeviation.kc_deviation_progression_threshold_under_grh
    (fun d _ ψ _ s h0 h1 hz => hGRH d ψ s h0 h1 hz)
  refine ⟨C, hC, ?_⟩
  intro N θ hN hθ hθ1 a d m hd
  simpa only [← Rprime_eq_threshold, ← S_eq_threshold] using h N θ hN hθ hθ1 a d m hd

theorem signed_progression_bound (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hGRH : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (θ : ℝ), 3 ≤ X → 0 < θ → θ ≤ 1 →
      (∀ n : ℕ, X ≤ n → n ≤ 2 * X → θ ≤ endpoint n) →
      ∀ (start step N : ℕ), step ≠ 0 →
        (((range N).filter (fun j => start + step * j ∈ deviationSet σ X)).card : ℝ) ≤
          C * (1 / θ ^ 2) * Real.sqrt (N : ℝ) * (Real.log (3 * (X : ℝ))) ^ 3 := by
  classical
  obtain ⟨C, hC, hcount⟩ := threshold_bound_named hGRH
  refine ⟨C, hC, ?_⟩
  intro X θ hX hθ hθ1 hcut start step N hstep
  let T := (range N).filter (fun j : ℕ =>
    let n : ℤ := (start : ℤ) + (step : ℤ) * (j : ℤ)
    (X : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * (X : ℝ) ∧ Even n ∧
      |Rprime n.toNat - (n : ℝ) * S n.toNat| > θ * (n : ℝ))
  have hsub : (range N).filter (fun j => start + step * j ∈ deviationSet σ X) ⊆ T := by
    intro j hj
    obtain ⟨hjR, hjE⟩ := mem_filter.mp hj
    let n : ℕ := start + step * j
    have hn := mem_deviationSet.mp hjE
    have hsign : σ * (Rprime n - (n : ℝ) * S n) ≤
        |Rprime n - (n : ℝ) * S n| := by
      rcases hσ with rfl | rfl
      · simpa using le_abs_self (Rprime n - (n : ℝ) * S n)
      · simpa using neg_le_abs (Rprime n - (n : ℝ) * S n)
    have hsmall : θ * (n : ℝ) ≤ (n : ℝ) * endpoint n := by
      have hh := mul_le_mul_of_nonneg_left (hcut n hn.1.1 hn.1.2) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      nlinarith
    have hstrict : θ * (n : ℝ) < |Rprime n - (n : ℝ) * S n| :=
      lt_of_le_of_lt hsmall (lt_of_lt_of_le hn.2.2 hsign)
    have ht : (start : ℤ) + (step : ℤ) * (j : ℤ) = (n : ℤ) := by
      dsimp [n]
    change j ∈ (range N).filter _
    refine mem_filter.mpr ⟨hjR, ?_⟩
    dsimp only
    rw [ht]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact_mod_cast hn.1.1
    · exact_mod_cast hn.1.2
    · obtain ⟨r, hr⟩ := hn.2.1
      exact ⟨(r : ℤ), by exact_mod_cast hr⟩
    · simpa only [Int.toNat_natCast, Int.cast_natCast] using hstrict
  have hXR : 3 ≤ (X : ℝ) := by exact_mod_cast hX
  have hd : (step : ℤ) ≠ 0 := by exact_mod_cast hstep
  have hpublic : (T.card : ℝ) ≤
      C * (1 / θ ^ 2) * Real.sqrt (N : ℝ) * (Real.log (3 * (X : ℝ))) ^ 3 := by
    dsimp [T]
    exact hcount X θ hXR hθ hθ1 start step N hd
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans hpublic

theorem endpoint_cutoff_eventually (τ : ℝ) (hτ : 0 < τ) :
    ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ n : ℕ, X ≤ n → n ≤ 2 * X → (X : ℝ) ^ (-τ) ≤ endpoint n := by
  let M : ℝ := max 1 (2 / τ ^ 2)
  let X₀ : ℕ := max 3 ⌈Real.exp M⌉₊
  refine ⟨X₀, le_max_left _ _, ?_⟩
  intro X hX n hnX hn2X
  have hX3 : 3 ≤ X := (le_max_left 3 _).trans hX
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let L : ℝ := Real.log (X : ℝ)
  have hceil : Real.exp M ≤ (⌈Real.exp M⌉₊ : ℝ) := Nat.le_ceil _
  have hceilX : (⌈Real.exp M⌉₊ : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast (show ⌈Real.exp M⌉₊ ≤ X from (le_max_right 3 _).trans hX)
  have hML : M ≤ L := by
    have hh := Real.log_le_log (Real.exp_pos M) (hceil.trans hceilX)
    simpa only [Real.log_exp] using hh
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hML
  have hL0 : 0 ≤ L := le_trans (by norm_num) hL1
  have htwo : 2 / τ ^ 2 ≤ L := (le_max_right _ _).trans hML
  have hcoef : 2 ≤ L * τ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hτ)).mp htwo
  have hprod := mul_le_mul_of_nonneg_right hcoef hL0
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hnr : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn2X
  have hlogn : Real.log (n : ℝ) ≤ 2 * L := by
    have hh := Real.log_le_log hn hnr
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx)] at hh
    dsimp [L] at hL1 ⊢
    nlinarith
  have hsqrt : Real.sqrt (Real.log (n : ℝ)) ≤ τ * L := by
    calc
      _ ≤ Real.sqrt ((τ * L) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hlogn, hprod])
      _ = |τ * L| := Real.sqrt_sq_eq_abs _
      _ = τ * L := abs_of_nonneg (mul_nonneg hτ.le hL0)
  change (X : ℝ) ^ (-τ) ≤ Real.exp (-Real.sqrt (Real.log (n : ℝ)))
  rw [Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  dsimp [L] at hsqrt
  nlinarith

end
end Goldbach.GlobalDeviation
