import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverConstant
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverPaperRanges
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverSieveRatio

namespace Goldbach.IsolatedLoggap

open Finset Filter ErdosStraus.PrimeEstimates.Mertens
open scoped Topology



theorem tendsto_gabdullin_coverScaleSum {δ ξ M K : ℝ}
    (hδ : 0 < δ) (hδ₂ : δ < 1/2) (hξ : 1 < ξ) (hM : 0 < M) (hK : 0 < K)
    {i : ℕ} (hi : i=1 ∨ i=3) :
    Tendsto (fun x : ℝ => coverScaleSum δ ξ M K x i) atTop
      (𝓝 (gabdullinCoverLimit δ M K ξ)) := by
  unfold gabdullinCoverLimit
  apply tendsto_coverScaleSum hδ hδ₂ hξ hM hK i
  · intro η hη
    filter_upwards [eventually_coverPaper_crude_ranges hδ hδ₂ hM hξ,
      eventually_cover_prime_class hξ hη] with x hR hp
    intro j hj
    exact hp (coverScaleY δ x) (ξ^j) i hR.1 hR.2.1
      (hR.2.2.2.2.2 j hj).2.1 (hR.2.2.2.2.2 j hj).2.2.1 hi
  · intro η hη
    filter_upwards [eventually_coverPaper_crude_ranges hδ hδ₂ hM hξ,
      eventually_cover_sieve_ratio hM hδ hη,eventually_ge_atTop (1:ℝ)] with x hR hs hx
    intro j hj
    have h := hR.2.2.2.2.2 j hj
    have hh : (Real.log x)^δ ≤ ξ^j := by
      linarith only [h.1, Real.rpow_nonneg (Real.log_nonneg hx) δ]
    simpa only [one_div,div_eq_mul_inv,mul_assoc,one_mul] using
      hs (ξ^j) (coverScaleZ δ x) hh h.2.2.2.1.le hR.2.2.2.1 hR.2.2.2.2.1



noncomputable def coverClosedScaleSum (δ ξ M K x : ℝ) (i : ℕ) : ℝ :=
  (((K+2)*coverScaleY δ x)/((K+2)*coverScaleY δ x+1))*coverScaleSum δ ξ M K x i

theorem coverClosedScaleSum_eq (δ ξ M K x : ℝ) (i : ℕ) (hK : 0 < K) (hy : 0 < coverScaleY δ x) :
    coverClosedScaleSum δ ξ M K x i =
      (∑ j ∈ coverScaleIndices δ ξ x,
        let H := ξ^j
        (coverWindowPrimes ξ (coverScaleY δ x) H i).card * (⌊K*H⌋₊ : ℕ) /
          sieveDensity (coverSievePrimes H (coverScaleZ δ x) M)) /
        ((K+2)*coverScaleY δ x+1) := by
  have hY : 0 < (K+2)*coverScaleY δ x := by positivity
  unfold coverClosedScaleSum coverScaleSum
  field_simp

theorem tendsto_gabdullin_coverClosedScaleSum {δ ξ M K : ℝ}
    (hδ : 0 < δ) (hδ₂ : δ < 1/2) (hξ : 1 < ξ) (hM : 0 < M) (hK : 0 < K)
    {i : ℕ} (hi : i=1 ∨ i=3) :
    Tendsto (fun x : ℝ => coverClosedScaleSum δ ξ M K x i) atTop
      (𝓝 (gabdullinCoverLimit δ M K ξ)) := by
  let Y := fun x : ℝ => (K+2)*coverScaleY δ x
  have hY : Tendsto (coverScaleY δ) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_coverPaper_crude_ranges hδ hδ₂ hM hξ] with x hx using hx.1
  have hD : Tendsto Y atTop atTop := by
    simpa only [Y,mul_comm] using hY.atTop_mul_const (show 0 < K+2 by linarith)
  have hD' : Tendsto (fun x => Y x+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) hD
  have hratio : Tendsto (fun x => Y x/(Y x+1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (hD'.const_div_atTop 1)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hD.eventually_gt_atTop 0] with x hx
    field_simp; ring
  simpa only [coverClosedScaleSum,Y,one_mul] using
    hratio.mul (tendsto_gabdullin_coverScaleSum hδ hδ₂ hξ hM hK hi)



theorem eventually_gabdullin_coverConstants_at_gapExponent :
    ∀ᶠ x : ℝ in atTop, ∀ i : ℕ, i=1 ∨ i=3 →
      let δ : ℝ := 1/325565
      let ξ : ℝ := 1.000000001
      let M : ℝ := 6.000000001
      let K : ℝ := 1000000000
      ((10:ℝ)^(2*δ) ≤ coverScaleSum δ ξ M K x i ∧ coverScaleSum δ ξ M K x i ≤ 100) ∧
      ((10:ℝ)^(2*δ) ≤ coverClosedScaleSum δ ξ M K x i ∧ coverClosedScaleSum δ ξ M K x i ≤ 100) := by
  obtain ⟨hL,hU⟩ := gabdullinCoverLimit_at_gapExponent
  have h₁ := eventually_coverConstant_bounds
    (tendsto_gabdullin_coverScaleSum (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Or.inl (show (1:ℕ)=1 from rfl))) hL hU
  have h₃ := eventually_coverConstant_bounds
    (tendsto_gabdullin_coverScaleSum (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Or.inr (show (3:ℕ)=3 from rfl))) hL hU
  have hc₁ := eventually_coverConstant_bounds
    (tendsto_gabdullin_coverClosedScaleSum (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Or.inl (show (1:ℕ)=1 from rfl))) hL hU
  have hc₃ := eventually_coverConstant_bounds
    (tendsto_gabdullin_coverClosedScaleSum (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Or.inr (show (3:ℕ)=3 from rfl))) hL hU
  filter_upwards [h₁,h₃,hc₁,hc₃] with x h₁ h₃ hc₁ hc₃
  intro i hi
  rcases hi with rfl | rfl
  · exact ⟨h₁,hc₁⟩
  · exact ⟨h₃,hc₃⟩


theorem eventually_coverVertex_card_le :
    ∀ᶠ z : ℝ in atTop, ∀ (V : Finset ℤ) (y : ℝ), 0 ≤ y →
      (V.card:ℝ) ≤ 9*sieveDensity (primesUpTo ⌊z⌋₊)*y → (V.card:ℝ) ≤ y := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  filter_upwards [eventually_ge_atTop (2:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
      (Real.log 9 - mertensSecondConstant + C)] with z hz hzlog hzll
  intro V y hy hV
  let B := ⌊z⌋₊
  have hsum := (abs_le.mp (hM z hz)).1
  have hC' : C / Real.log z ≤ C := div_le_self hC.le hzlog
  have hs : Real.log 9 ≤ primeReciprocalSum B := by
    change Real.log 9 - mertensSecondConstant + C ≤ Real.log (Real.log z) at hzll
    linarith only [hsum,hC',hzll]
  have hp : primeProduct B ≤ (1:ℝ)/9 := by
    apply (Real.log_le_log_iff (primeProduct_pos B) (by norm_num)).1
    rw [log_primeProduct,Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub]
    calc
      _ ≤ ∑ p ∈ primesUpTo B, -(1/(p:ℝ)) := by
        apply sum_le_sum
        intro p hp
        linarith only [Real.log_le_sub_one_of_pos (primeFactor_pos (mem_primesUpTo.mp hp).1)]
      _ = -primeReciprocalSum B := by simp only [primeReciprocalSum,sum_neg_distrib]
      _ ≤ _ := neg_le_neg hs
  have hσ : 9*sieveDensity (primesUpTo B) ≤ (1:ℝ) := by
    change 9*primeProduct B ≤ 1
    linarith only [hp]
  exact hV.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hσ hy)



theorem coverSteps_nonempty_of_degree (Q : Finset ℕ) (degree : ℕ → ℝ) {C η : ℝ}
    (hη : η < C) (hdegree : |(∑ q ∈ Q, degree q)-C| ≤ η) : Q.Nonempty := by
  rcases Q.eq_empty_or_nonempty with rfl | h
  · simp only [sum_empty,zero_sub,abs_neg] at hdegree
    exact False.elim (not_le_of_gt hη ((le_abs_self C).trans hdegree))
  · exact h

end Goldbach.IsolatedLoggap
