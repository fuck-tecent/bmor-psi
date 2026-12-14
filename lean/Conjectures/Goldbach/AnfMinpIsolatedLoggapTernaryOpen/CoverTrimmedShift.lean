import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverExceptionBudget

namespace Goldbach.IsolatedLoggap

open Filter Finset ErdosStraus.PrimeEstimates.Mertens


noncomputable def trimmedCoverRange (A x : ℝ) : Finset ℤ :=
  let h : ℤ := ⌊A*x⌋₊
  Icc (-h) h

theorem trimmedCoverRange_card (A x : ℝ) :
    (trimmedCoverRange A x).card = 2*⌊A*x⌋₊+1 := by
  unfold trimmedCoverRange
  rw [Int.card_Icc]
  omega

theorem eventually_trimmedCoverRange_subset {δ : ℝ} (hδ : 0 < δ) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, trimmedCoverRange A x ⊆ coverRange δ x := by
  filter_upwards [((tendsto_rpow_atTop hδ).comp Real.tendsto_log_atTop).eventually_ge_atTop A,
    eventually_coverScaleY_between hδ, eventually_ge_atTop (0:ℝ)] with x hpow hy hx
  change A ≤ (Real.log x)^δ at hpow
  have hrad : (⌊A*x⌋₊:ℤ) ≤ (⌈x*(Real.log x)^δ⌉₊:ℕ) := by
    have hle : (⌊A*x⌋₊:ℝ) ≤ (⌈x*(Real.log x)^δ⌉₊:ℕ) := by
      by_cases hAx : 0 ≤ A*x
      · exact (Nat.floor_le hAx).trans
          ((by rw [mul_comm x]; exact mul_le_mul_of_nonneg_right hpow hx :
            A*x ≤ x*(Real.log x)^δ).trans hy.1)
      · simp [Nat.floor_of_nonpos (le_of_not_ge hAx)]
    exact_mod_cast hle
  exact Icc_subset_Icc (neg_le_neg hrad) hrad


theorem exists_trimmed_cover_mass_constant :
    ∃ D : ℝ, 0 < D ∧ ∀ {δ ξ A : ℝ}, 0 < δ → δ < 1/2 → 1 < ξ → 1 ≤ A →
      ∀ᶠ x : ℝ in atTop, 4*(trimmedCoverRange A x).card*sieveDensity (coverSmallPrimes δ x) ≤
        D*(A*x)/Real.log x := by
  obtain ⟨D, hD, hsmall⟩ := eventually_small_sieve_log_bound
  refine ⟨24*D, by positivity, ?_⟩
  intro δ ξ A hδ hδ₂ hξ hA
  filter_upwards [eventually_coverPaper_crude_ranges hδ hδ₂ (by norm_num : (0:ℝ) < 1) hξ,
    eventually_cover_log_ratio (by norm_num : (0:ℝ) < 1/2),
    (tendsto_paper_cover_cutoff hδ hδ₂ hξ).eventually hsmall,
    eventually_gt_atTop (1:ℝ)] with x hR hlog hσ hx
  let ζ := coverScaleZ δ x
  have hl := Real.log_pos hx
  have hlogζ : Real.log x/2 ≤ Real.log ζ := by
    have hh := (abs_le.mp (hlog ζ hR.2.2.2.1 hR.2.2.2.2.1)).1
    have hhalf : 1/2 ≤ Real.log ζ/Real.log x := by linarith only [hh]
    linarith only [(le_div_iff₀ hl).1 hhalf]
  have hcard : ((trimmedCoverRange A x).card:ℝ) ≤ 3*(A*x) := by
    have hAx : 1 ≤ A*x := one_le_mul_of_one_le_of_one_le hA hx.le
    rw [trimmedCoverRange_card]
    push_cast
    linarith only [hAx, Nat.floor_le (show 0 ≤ A*x from by linarith only [hAx])]
  have hsmall' : sieveDensity (coverSmallPrimes δ x) ≤ D/(Real.log x/2) :=
    hσ.trans (div_le_div_of_nonneg_left hD.le (half_pos hl) hlogζ)
  calc
    _ ≤ (4*(3*(A*x)))*(D/(Real.log x/2)) := by
      have hA₀ : 0 ≤ A := by linarith only [hA]
      have hx₀ : 0 ≤ x := by linarith only [hx]
      have hσ₀ := (sieveDensity_pos_le_one (coverSmallPrimes δ x)
        (fun _ hp => (mem_primesUpTo.mp hp).1)).1.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hcard (by norm_num)) hsmall' hσ₀ (by positivity)
    _ = _ := by ring



theorem exists_gabdullinCoverLimit_gt {M K ξ : ℝ} (hM : 6 < M) (hK : 0 < K)
    (hξ : 1 < ξ) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ B < gabdullinCoverLimit δ M K ξ := by
  let c := K/(K+2)*(1/ξ)/(2*M)
  have hM₀ : 0 < M := by linarith only [hM]
  have hξ₀ : 0 < ξ := by linarith only [hξ]
  have hc : 0 < c := by dsimp [c]; positivity
  let L := max (B/c+1) 1
  let δ := 1/(2*Real.exp L)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hL : 1 ≤ L := le_max_right _ _
  have hexp : 1 < Real.exp L := Real.one_lt_exp_iff.mpr (by linarith only [hL])
  have hδ₂ : δ < 1/2 := by
    change 1/(2*Real.exp L) < 1/2
    apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith only [hexp]
  refine ⟨δ, hδ, hδ₂, ?_⟩
  have hlog : Real.log (1/(2*δ)) = L := by
    rw [show 1/(2*δ) = Real.exp L by dsimp [δ]; field_simp, Real.log_exp]
  have hbound := (gabdullinCoverLimit_bounds hδ hδ₂ hM hK hξ).1
  rw [hlog, ← mul_div_assoc] at hbound
  have hBc : B/c < L := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_left _ _)
  have hBL : B < c*L := by simpa only [mul_comm] using (div_lt_iff₀ hc).1 hBc
  apply hBL.trans_le
  calc
    c*L = K/(K+2)*(1/ξ)*L/(2*M) := by dsimp [c]; ring
    _ ≤ _ := hbound

end Goldbach.IsolatedLoggap
