import Conjectures.QuantumProblems.SicAllDimensions.P024
import Conjectures.QuantumProblems.SicAllDimensions.P027
import Conjectures.QuantumProblems.SicAllDimensions.P028
import Conjectures.QuantumProblems.SicAllDimensions.P029
import Conjectures.QuantumProblems.SicAllDimensions.P032
import Conjectures.QuantumProblems.SicAllDimensions.P034
import Conjectures.QuantumProblems.SicAllDimensions.P035

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Filter Topology
open scoped MatrixGroups
namespace SIC
def faddeevWordDiagonalRatio (ε τ : ℂ) (j : ℤ) (w : ℂ) : ℂ :=
  if 0 ≤ j then
    ∏ i ∈ Finset.range j.toNat,
      (1 - Complex.exp (2 * Real.pi * I * (w / ε + i * τ))) /
        (1 - Complex.exp (2 * Real.pi * I * (w + i * τ)))
  else
    ∏ i ∈ Finset.range (-j).toNat,
      (1 - Complex.exp (2 * Real.pi * I * (w - ((i : ℂ) + 1) * τ))) /
        (1 - Complex.exp (2 * Real.pi * I * (w / ε - ((i : ℂ) + 1) * τ)))
private def wordDiagonalNumerator (ε τ : ℂ) (i : ℤ) (w : ℂ) : ℂ :=
  1 - Complex.exp (2 * Real.pi * I * (w / ε + i * τ))
private def wordDiagonalDenominator (τ : ℂ) (i : ℤ) (w : ℂ) : ℂ :=
  1 - Complex.exp (2 * Real.pi * I * (w + i * τ))
private lemma wordJacobi_ne_zero (bs : List ℤ) {τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ)
    (hfix : flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 := by
  have hslit : τ ∈ Complex.slitPlane := by
    have hnil : [] ∈ bs.tail.tails := by simp [List.mem_tails]
    simpa [letterWord_nil, flt_one] using (hτ [] hnil).2
  intro h
  have hz : τ = 0 := by
    change _ / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ at hfix
    rw [h, div_zero] at hfix
    exact hfix.symm
  exact (Complex.slitPlane_ne_zero hslit) hz
private lemma faddeevWord_diag_step_eventuallyEq (bs : List ℤ) (hne : bs ≠ [])
    (i : ℤ) {τ : ℂ} (hτ : FaddeevWordPeriodsSlitPlane bs τ)
    (hfix : flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) (z : ℂ) :
    (fun w => faddeevWord bs (i + 1) (i + 1) w τ) =ᶠ[𝓝[≠] z]
      (fun w => faddeevWord bs i i w τ *
        (wordDiagonalNumerator (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) τ i w /
          wordDiagonalDenominator τ i w)) := by
  have hleft := faddeevWord_index_add_one_left_eventuallyEq bs hne i (i + 1) hτ z
  have hright := faddeevWord_index_add_one_right_eventuallyEq bs hne i i hτ z
  have hden : ∀ᶠ w in 𝓝[≠] z, wordDiagonalDenominator τ i w ≠ 0 := by
    filter_upwards [eventually_exp_affine_ne_nhdsNE (2 * Real.pi * I)
      ((2 * Real.pi * I) * (i * τ)) 1 z Complex.two_pi_I_ne_zero] with w hw
    exact sub_ne_zero.mpr (by simpa only [wordDiagonalDenominator, mul_add] using hw.symm)
  filter_upwards [hleft, hright, hden] with w hl hr hne'
  have hl' : faddeevWord bs (i + 1) (i + 1) w τ *
      wordDiagonalDenominator τ i w = faddeevWord bs i (i + 1) w τ := hl
  have hr' : faddeevWord bs i (i + 1) w τ =
      wordDiagonalNumerator (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) τ i w *
        faddeevWord bs i i w τ := by
    simpa only [wordDiagonalNumerator, hfix] using hr
  apply mul_right_cancel₀ hne'
  calc
    _ = wordDiagonalNumerator
        (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) τ i w *
          faddeevWord bs i i w τ := hl'.trans hr'
    _ = _ := by field_simp [hne']
private lemma wordDiagonalRatio_succ_nat (ε τ : ℂ) (i : ℕ) (w : ℂ) :
    faddeevWordDiagonalRatio ε τ ((i : ℤ) + 1) w =
      faddeevWordDiagonalRatio ε τ i w *
        (wordDiagonalNumerator ε τ i w / wordDiagonalDenominator τ i w) := by
  simp only [faddeevWordDiagonalRatio, Int.toNat_natCast_add_one,
    Finset.prod_range_succ, neg_add_rev, Int.reduceNeg, Nat.cast_nonneg, ↓reduceIte,
    Int.toNat_natCast, wordDiagonalNumerator, Int.cast_natCast,
    wordDiagonalDenominator, ite_eq_left_iff, not_le]
  intro h
  omega
set_option maxHeartbeats 2000000 in
private lemma wordDiagonalRatio_pred_nat (ε τ : ℂ) (i : ℕ) (w : ℂ) :
    faddeevWordDiagonalRatio ε τ (-((i : ℤ) + 1)) w =
      faddeevWordDiagonalRatio ε τ (-(i : ℤ)) w *
        (wordDiagonalDenominator τ (-((i : ℤ) + 1)) w /
          wordDiagonalNumerator ε τ (-((i : ℤ) + 1)) w) := by
  by_cases hi : i = 0
  · subst i
    simp [faddeevWordDiagonalRatio, wordDiagonalNumerator,
      wordDiagonalDenominator, sub_eq_add_neg]
  · have hpos : 0 < i := Nat.pos_of_ne_zero hi
    simp [faddeevWordDiagonalRatio, wordDiagonalNumerator,
      wordDiagonalDenominator, Finset.prod_range_succ, hi,
      sub_eq_add_neg, -Finset.prod_div_distrib]
    split_ifs with hguard
    · omega
    · congr 2 <;> congr 2 <;> ring_nf
private lemma wordDiagonalNumerator_eventually_ne_zero (ε τ : ℂ) (hε : ε ≠ 0)
    (i : ℤ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, wordDiagonalNumerator ε τ i w ≠ 0 := by
  filter_upwards [eventually_exp_two_pi_I_affine_ne_one_nhdsNE
    ε⁻¹ (i * τ) z (inv_ne_zero hε)] with w hw
  exact sub_ne_zero.mpr (by
    simpa only [wordDiagonalNumerator, div_eq_mul_inv, mul_comm] using hw.symm)
private lemma faddeevWord_diag_step_rev_eventuallyEq (bs : List ℤ) (hne : bs ≠ [])
    (i : ℤ) {τ : ℂ} (hτ : FaddeevWordPeriodsSlitPlane bs τ)
    (hfix : flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) (z : ℂ) :
    (fun w => faddeevWord bs i i w τ) =ᶠ[𝓝[≠] z]
      (fun w => faddeevWord bs (i + 1) (i + 1) w τ *
        (wordDiagonalDenominator τ i w /
          wordDiagonalNumerator (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) τ i w)) := by
  have hden : ∀ᶠ w in 𝓝[≠] z, wordDiagonalDenominator τ i w ≠ 0 := by
    filter_upwards [eventually_exp_affine_ne_nhdsNE (2 * Real.pi * I)
      ((2 * Real.pi * I) * (i * τ)) 1 z Complex.two_pi_I_ne_zero] with w hw
    exact sub_ne_zero.mpr (by simpa only [wordDiagonalDenominator, mul_add] using hw.symm)
  filter_upwards [faddeevWord_diag_step_eventuallyEq bs hne i hτ hfix z,
    wordDiagonalNumerator_eventually_ne_zero _ _ (wordJacobi_ne_zero bs hτ hfix) i z,
    hden] with w hs hne' hd'
  rw [hs]
  field_simp [hne', hd']
theorem faddeevWord_diag_eventuallyEq (bs : List ℤ) (hne : bs ≠ []) (j : ℤ) {τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (hfix : flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ)
    (z : ℂ) :
    (fun w => faddeevWord bs j j w τ) =ᶠ[𝓝[≠] z]
      fun w => faddeevWord bs 0 0 w τ *
        faddeevWordDiagonalRatio (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) τ j w := by
  induction j using Int.induction_on with
  | zero => simp [faddeevWordDiagonalRatio]
  | succ i hi =>
    filter_upwards [faddeevWord_diag_step_eventuallyEq bs hne i hτ hfix z, hi]
      with w hs hiw
    rw [hs, hiw, wordDiagonalRatio_succ_nat]
    ring
  | pred i hi =>
    have hrev := faddeevWord_diag_step_rev_eventuallyEq bs hne
      (-((i : ℤ) + 1)) hτ hfix z
    filter_upwards [hrev, hi] with w hr hiw
    have hindex : -((i : ℤ) + 1) + 1 = -(i : ℤ) := by omega
    rw [hindex, hiw] at hr
    have hr' : faddeevWord bs (-((i : ℤ) + 1)) (-((i : ℤ) + 1)) w τ =
        faddeevWord bs 0 0 w τ *
          faddeevWordDiagonalRatio (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
            τ (-((i : ℤ) + 1)) w := by
      rw [hr, wordDiagonalRatio_pred_nat]
      ring
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hr'
private lemma wordDiagonalDenominator_zero_ne {τ : ℝ} (hτ : Irrational τ)
    (i : ℤ) (hi : i ≠ 0) :
    wordDiagonalDenominator τ i 0 ≠ 0 := by
  have hreal : ∀ n : ℤ, (i : ℝ) * τ ≠ n := by
    intro n hn
    have hrel : (((i : ℤ) : ℚ) : ℝ) * τ = (((n : ℤ) : ℚ) : ℝ) := by
      simpa using hn
    exact hi (by exact_mod_cast (ratCast_eq_zero_of_irrational_mul hτ hrel).1)
  simpa [wordDiagonalDenominator] using
    one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int ((i : ℝ) * τ) hreal
private lemma tendsto_wordDiagonalQuotient_of_ne_zero {ε τ : ℝ} (hτ : Irrational τ)
    (i : ℤ) (hi : i ≠ 0) :
    Tendsto (fun w => wordDiagonalNumerator ε τ i w / wordDiagonalDenominator τ i w)
      (𝓝[≠] 0) (𝓝 1) := by
  have hA : ContinuousAt (wordDiagonalNumerator ε τ i) 0 := by
    unfold wordDiagonalNumerator
    fun_prop
  have hB : ContinuousAt (wordDiagonalDenominator τ i) 0 := by
    unfold wordDiagonalDenominator
    fun_prop
  have heq : wordDiagonalNumerator ε τ i 0 = wordDiagonalDenominator τ i 0 := by
    simp [wordDiagonalNumerator, wordDiagonalDenominator]
  have hne := wordDiagonalDenominator_zero_ne hτ i hi
  convert (hA.tendsto.mono_left nhdsWithin_le_nhds).div
    (hB.tendsto.mono_left nhdsWithin_le_nhds) hne using 1
  simp [heq, hne]
private lemma tendsto_wordDiagonalQuotient_inv_of_ne_zero {ε τ : ℝ} (hτ : Irrational τ)
    (i : ℤ) (hi : i ≠ 0) :
    Tendsto (fun w => wordDiagonalDenominator τ i w / wordDiagonalNumerator ε τ i w)
      (𝓝[≠] 0) (𝓝 1) := by
  simpa only [inv_div, inv_one] using
    (tendsto_wordDiagonalQuotient_of_ne_zero (ε := ε) hτ i hi).inv₀ one_ne_zero
set_option maxHeartbeats 2000000 in
private lemma tendsto_wordDiagonalQuotient_zero {ε τ : ℝ} (hε : ε ≠ 0) :
    Tendsto (fun w => wordDiagonalNumerator ε τ 0 w /
      wordDiagonalDenominator τ 0 w) (𝓝[≠] 0)
      (𝓝 ((ε : ℂ)⁻¹)) := by
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  have hlim := tendsto_one_sub_exp_mul_div ((2 * Real.pi * I) / (ε : ℂ))
    (2 * Real.pi * I) Complex.two_pi_I_ne_zero
  convert hlim using 1
  · funext w
    simp only [wordDiagonalNumerator, wordDiagonalDenominator,
      Int.cast_zero, zero_mul, add_zero]
    congr 2
    field_simp
  · field_simp [Complex.two_pi_I_ne_zero, hε']
private lemma tendsto_wordDiagonalRatio_succ_nat {ε τ : ℝ} (hτ : Irrational τ)
    (hε : ε ≠ 0) (i : ℕ)
    (hi : Tendsto (faddeevWordDiagonalRatio ε τ i) (𝓝[≠] 0)
      (𝓝 (if 1 ≤ (i : ℤ) then (ε : ℂ)⁻¹ else 1))) :
    Tendsto (faddeevWordDiagonalRatio ε τ ((i : ℤ) + 1)) (𝓝[≠] 0)
      (𝓝 (if 1 ≤ (i : ℤ) + 1 then (ε : ℂ)⁻¹ else 1)) := by
  have hfun : faddeevWordDiagonalRatio ε τ ((i : ℤ) + 1) =
      fun w => faddeevWordDiagonalRatio ε τ i w *
        (wordDiagonalNumerator ε τ i w / wordDiagonalDenominator τ i w) :=
    funext (wordDiagonalRatio_succ_nat ε τ i)
  rw [hfun]
  by_cases hi0 : i = 0
  · subst i
    have h := hi.mul (tendsto_wordDiagonalQuotient_zero (τ := τ) hε)
    simpa using h
  · have hfactor := tendsto_wordDiagonalQuotient_of_ne_zero
      (ε := ε) hτ i (by exact_mod_cast hi0)
    have h := hi.mul hfactor
    have hipos : (1 : ℤ) ≤ i := by omega
    have hjpos : (1 : ℤ) ≤ (i : ℤ) + 1 := by omega
    simpa [hipos, hjpos] using h
private lemma tendsto_wordDiagonalRatio_pred_nat {ε τ : ℝ} (hτ : Irrational τ)
    (i : ℕ)
    (hi : Tendsto (faddeevWordDiagonalRatio ε τ (-(i : ℤ))) (𝓝[≠] 0)
      (𝓝 (if 1 ≤ -(i : ℤ) then (ε : ℂ)⁻¹ else 1))) :
    Tendsto (faddeevWordDiagonalRatio ε τ (-(i : ℤ) - 1)) (𝓝[≠] 0)
      (𝓝 (if 1 ≤ -(i : ℤ) - 1 then (ε : ℂ)⁻¹ else 1)) := by
  have hfun : faddeevWordDiagonalRatio ε τ (-((i : ℤ) + 1)) =
      fun w => faddeevWordDiagonalRatio ε τ (-(i : ℤ)) w *
        (wordDiagonalDenominator τ (-((i : ℤ) + 1)) w /
          wordDiagonalNumerator ε τ (-((i : ℤ) + 1)) w) :=
    funext (wordDiagonalRatio_pred_nat ε τ i)
  have hindex : -((i : ℤ) + 1) ≠ 0 := by omega
  have hfactor := tendsto_wordDiagonalQuotient_inv_of_ne_zero
    (ε := ε) hτ (-((i : ℤ) + 1)) hindex
  have h := hi.mul hfactor
  have hneg : ¬(1 : ℤ) ≤ -((i : ℤ) + 1) := by omega
  have hineg : ¬(1 : ℤ) ≤ -(i : ℤ) := by omega
  have heq : -(i : ℤ) - 1 = -((i : ℤ) + 1) := by omega
  rw [heq, hfun]
  simpa only [ite_eq_right hneg, ite_eq_right hineg, one_mul] using h
theorem tendsto_faddeevWordDiagonalRatio_zero {ε τ : ℝ} (hτ : Irrational τ) (hε : ε ≠ 0)
    (j : ℤ) :
    Tendsto (faddeevWordDiagonalRatio ε τ j) (𝓝[≠] 0)
      (𝓝 (if 1 ≤ j then (ε : ℂ)⁻¹ else 1)) := by
  induction j using Int.induction_on with
  | zero =>
    change Tendsto (fun _ : ℂ => (1 : ℂ)) (𝓝[≠] 0) (𝓝 1)
    exact tendsto_const_nhds
  | succ i hi => exact tendsto_wordDiagonalRatio_succ_nat hτ hε i hi
  | pred i hi => exact tendsto_wordDiagonalRatio_pred_nat hτ i hi
theorem faddeevWordContinued_diag_zero (bs : List ℤ) (hne : bs ≠ []) {τ : ℝ}
    (hirr : Irrational τ)
    (hpos : ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hfix : flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) (j : ℤ) :
    faddeevWordContinued bs j j 0 τ =
      (if 1 ≤ j then ((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ)⁻¹ else 1) *
        faddeevWord bs 0 0 0 τ := by
  have hτ := faddeevWordPeriodsSlitPlane_of_irrational bs hirr hpos
  have hfixC : flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) = (τ : ℂ) := by
    rw [← ofReal_flt]
    exact_mod_cast hfix
  have hε : fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 :=
    fltDenominator_ne_zero_of_irrational hirr (letterWord bs)
  have hbase : Tendsto (fun w => faddeevWord bs 0 0 w τ) (𝓝[≠] 0)
      (𝓝 (faddeevWord bs 0 0 0 τ)) := by
    simpa [nQPInt, nQP, fracSymplecticFormRat, faddeevWordContinued_zero bs hpos]
      using tendsto_faddeevWord_continued_characteristic bs hne hirr hpos
        (0 : Fin 2 → ℚ) 0
  have hraw : Tendsto (fun w => faddeevWord bs j j w τ) (𝓝[≠] 0)
      (𝓝 ((if 1 ≤ j then
        ((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ)⁻¹ else 1) *
        faddeevWord bs 0 0 0 τ)) := by
    have hdiag : (fun w => faddeevWord bs j j w τ) =ᶠ[𝓝[≠] 0]
        (fun w => faddeevWord bs 0 0 w τ *
          faddeevWordDiagonalRatio
            ((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) τ j w) := by
      simpa only [← ofReal_fltDenominator] using
        faddeevWord_diag_eventuallyEq bs hne j hτ hfixC 0
    convert (hbase.mul (tendsto_faddeevWordDiagonalRatio_zero hirr hε j)).congr'
      hdiag.symm using 1
    ring_nf
  have hcont : Tendsto (fun w => faddeevWord bs j j w τ) (𝓝[≠] 0)
      (𝓝 (faddeevWordContinued bs j j 0 τ)) := by
    simpa [nQPInt, nQP, fracSymplecticFormRat]
      using tendsto_faddeevWord_continued_characteristic bs hne hirr hpos
        (0 : Fin 2 → ℚ) j
  exact tendsto_nhds_unique hcont hraw
private lemma faddeevWord_zeroClass_shift_eventuallyEq (bs : List ℤ) (hne : bs ≠ [])
    {τ : ℝ} (hτ : FaddeevWordPeriodsSlitPlane bs τ)
    {r : Fin 2 → ℚ} (hr : IsIntegralIndex r) (j : ℤ) :
    (fun w => faddeevWord bs (-nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j) j
      (w + (fracSymplecticFormRat r τ : ℂ)) τ) =ᶠ[𝓝[≠] 0]
      (fun w => faddeevWord bs
        ((r 1).num - nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j)
        ((r 1).num - nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j) w τ) := by
  have hz := fracSymplecticFormRat_of_isIntegralIndex hr (τ : ℂ)
  have hN := nQPInt_of_isIntegralIndex hr (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ))
  let N := nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ))
  let J := (r 1).num - N + j
  have hleft : (-N + j) + (r 1).num = J := by dsimp [J]; ring
  have hright : j + (r 1).num * letterWord bs 1 1 -
      (-(r 0).num) * letterWord bs 1 0 = J := by
    dsimp [J, N]
    rw [hN]
    ring
  have hshift := faddeevWord_add_lattice_eventuallyEq
    bs hne (-N + j) j (r 1).num (-(r 0).num) hτ 0
  rw [hleft, hright] at hshift
  simpa only [hz, sub_eq_add_neg, Int.cast_neg, add_assoc, J, N] using hshift
private lemma wordContinued_eq_of_shift_eventuallyEq
    (bs : List ℤ) (m n m' n' : ℤ) {τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (z : ℂ)
    (hshift : (fun w => faddeevWord bs m n (w + z) τ) =ᶠ[𝓝[≠] 0]
      fun w => faddeevWord bs m' n' w τ)
    (ha : AnalyticAt ℂ (fun w => faddeevWordContinued bs m n w τ) z)
    (hb : AnalyticAt ℂ (fun w => faddeevWordContinued bs m' n' w τ) 0) :
    faddeevWordContinued bs m n z τ =
      faddeevWordContinued bs m' n' 0 τ := by
  have ht : Tendsto (fun w : ℂ => w + z) (𝓝[≠] 0) (𝓝 z) := by
    convert ((tendsto_id.add_const z).mono_left nhdsWithin_le_nhds) using 1 <;> simp
  have hleft : Tendsto (fun w => faddeevWord bs m n (w + z) τ)
      (𝓝[≠] 0) (𝓝 (faddeevWordContinued bs m n z τ)) := by
    have hc := ha.continuousAt.tendsto.comp ht
    have heq := eventuallyEq_comp_add_const_nhdsNE (z := 0) (c := z)
      (show (fun w => faddeevWord bs m n w τ) =ᶠ[𝓝[≠] (0 + z)]
        (fun w => faddeevWordContinued bs m n w τ) by
          simpa only [zero_add] using faddeevWord_eventuallyEq_continued bs m n hτ z)
    exact hc.congr' heq.symm
  have hright : Tendsto (fun w => faddeevWord bs m' n' w τ) (𝓝[≠] 0)
      (𝓝 (faddeevWordContinued bs m' n' 0 τ)) := by
    exact (hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (faddeevWord_eventuallyEq_continued bs m' n' hτ 0).symm
  exact tendsto_nhds_unique (hright.congr' hshift.symm) hleft |>.symm
theorem faddeevWordContinued_zeroClass (bs : List ℤ) (hne : bs ≠ []) {τ : ℝ}
    (hirr : Irrational τ)
    (hpos : ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hfix : flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ)
    {r : Fin 2 → ℚ} (hr : IsIntegralIndex r) (j : ℤ) :
    faddeevWordContinued bs (-nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j) j
        (fracSymplecticFormRat r τ : ℂ) τ =
      (if 1 ≤ (r 1).num - nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j then
          ((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ)⁻¹ else 1) *
        faddeevWord bs 0 0 0 τ := by
  have hτ := faddeevWordPeriodsSlitPlane_of_irrational bs hirr hpos
  let J : ℤ := (r 1).num - nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j
  have hshift := faddeevWord_zeroClass_shift_eventuallyEq bs hne hτ hr j
  have hanalytic : AnalyticAt ℂ
      (fun w => faddeevWordContinued bs
        (-nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j) j w τ)
      (fracSymplecticFormRat r τ : ℂ) := by
    simpa only [← ofReal_fracSymplecticFormRat] using
      analyticAt_faddeevWordContinued_characteristic bs hne hirr hpos r j
  have hdiagAnalytic : AnalyticAt ℂ
      (fun w => faddeevWordContinued bs J J w τ) 0 := by
    simpa [nQPInt, nQP, fracSymplecticFormRat] using
      analyticAt_faddeevWordContinued_characteristic bs hne hirr hpos
        (0 : Fin 2 → ℚ) J
  have hval := wordContinued_eq_of_shift_eventuallyEq bs
    (-nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j) j J J hτ
    (fracSymplecticFormRat r τ : ℂ) hshift hanalytic hdiagAnalytic
  rw [hval, faddeevWordContinued_diag_zero bs hne hirr hpos hfix J]
end SIC
end
end

section
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
variable {bs : List ℤ} {τ : ℝ}
theorem faddeevWord_fracSymplecticForm (hne : bs ≠ []) (hbs : ∀ b ∈ bs.tail, 2 ≤ b)
    (hτ : Irrational τ) (hjac : 0 < fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r) (hA : letterWord bs ∈ gammaSubgroup r) :
    faddeevWord bs 0 (nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)))
        (fracSymplecticFormRat r τ : ℂ) τ =
      (sfModularCocycleReal' r (letterWord bs) τ)⁻¹ := by
  let M := letterWord bs
  let z := fracSymplecticFormRat r τ
  let n := nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ))
  have h0 := letterWord_lowerLeft_nonneg hbs
  have hpos := flt_letterWord_pos_of_mem_tails hne hbs hτ hjac
  have hlat : ∀ w ∈ bs.tail.tails,
      SigmaSLatticeFree (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
    intro w _
    exact sigmaSLatticeFree_fracSymplecticFormRat_div hτ hr _
      (fltDenominator_ne_zero_of_irrational hτ (letterWord w))
  have hmod : sfModularCocycleReal' r M τ =
      wordSigmaS z τ M h0 /
        qPochhammerFin n ((z : ℂ) / (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ))
          (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ) := by
    rw [sfModularCocycleReal'_of_mem hA,
      sfModularCocycleRealTotal_of_nonneg hA h0,
      sfModularCocycleReal_eq_of_not_isIntegralIndex hr hA h0]
    simp only [M, z, n, ofReal_fltDenominator, ofReal_flt]
  have hprod := faddeevWord_ofReal_eq_inv_wordSigmaS bs hne hbs n hpos hlat h0
  simpa only [M, z, n, ofReal_fracSymplecticFormRat] using
    hprod.trans (congrArg Inv.inv hmod.symm)
theorem finiteDilogValue_eq_etaMultiplier_mul_nQPInt (hne : bs ≠ [])
    (hbs : ∀ b ∈ bs.tail, 2 ≤ b) (hτ : Irrational τ)
    (hjac : 0 < fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r) (hA : letterWord bs ∈ gammaSubgroup r) :
    finiteDilogValue (letterWord bs) τ r = etaMultiplier (letterWord bs) *
      faddeevWord bs 0 (nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)))
        (fracSymplecticFormRat r τ : ℂ) τ := by
  rw [finiteDilogValue_of_not_isIntegralIndex _ _ hr,
    faddeevWord_fracSymplecticForm hne hbs hτ hjac hr hA]
  ring
private lemma faddeevWord_characteristic_phase {bs : List ℤ} {τ : ℝ}
    (hfix : flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ)
    (hJ : fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    {r : Fin 2 → ℚ} (hA : letterWord bs ∈ gammaSubgroup r) :
    Complex.exp (2 * Real.pi * Complex.I * (fracSymplecticFormRat r τ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((fracSymplecticFormRat r τ : ℂ) /
          (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ) +
          nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) * (τ : ℂ))) := by
  obtain ⟨c, hc⟩ := div_fltDenominator_add_nQPInt_mul hA hfix hJ
  apply exp_two_pi_I_eq_of_sub_intCast _ _ (-c)
  have hc' : (fracSymplecticFormRat r τ : ℂ) /
        (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ) +
        nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) * (τ : ℂ) =
      (fracSymplecticFormRat r τ : ℂ) + c := by
    rw [← ofReal_fracSymplecticFormRat, ← ofReal_fltDenominator]
    exact_mod_cast hc
  simp only [Int.cast_neg]
  linear_combination -hc'
private lemma faddeevWord_characteristic_indices (hne : bs ≠ [])
    (hbs : ∀ b ∈ bs.tail, 2 ≤ b)
    (h : IsAttractiveFixedPoint (letterWord bs) τ)
    {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r)
    (hA : letterWord bs ∈ gammaSubgroup r) (j : ℤ) :
    faddeevWord bs (-nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j) j
        (fracSymplecticFormRat r τ : ℂ) τ =
      faddeevWord bs 0 (nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)))
        (fracSymplecticFormRat r τ : ℂ) τ := by
  let N := nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ))
  have hpos := flt_letterWord_pos_of_mem_tails hne hbs h.irrational
    h.fltDenominator_pos
  have hperiod := faddeevWordPeriodsSlitPlane_of_irrational bs h.irrational hpos
  have hfix : flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) = τ := by
    rw [← ofReal_flt, h.flt_eq]
  have hoff : ¬ IsPeriodLatticePoint (τ : ℂ)
      (fracSymplecticFormRat r τ : ℂ) := by
    simpa only [ofReal_fracSymplecticFormRat] using
      ((isPeriodLatticePoint_fracSymplecticFormRat_iff h.irrational r).not.mpr hr)
  have hphase := faddeevWord_characteristic_phase h.flt_eq
    h.fltDenominator_pos.ne' hA
  have hshift := faddeevWord_indices_add bs hne 0 N (-N + j) hperiod hfix hoff (by
    simpa only [Int.cast_zero, zero_mul, add_zero, ofReal_fltDenominator] using hphase)
  have hindices : N + (-N + j) = j := by omega
  rw [hindices] at hshift
  simpa only [N, zero_add] using hshift
theorem faddeevWord_zero_eq_etaMultiplier (hne : bs ≠ []) (hbs : ∀ b ∈ bs.tail, 2 ≤ b)
    (h : IsAttractiveFixedPoint (letterWord bs) τ) :
    faddeevWord bs 0 0 0 τ =
      (Real.sqrt (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ) /
        etaMultiplier (letterWord bs) := by
  have hA : letterWord bs ∈ gammaSubgroup 0 := fun _ => ⟨0, by simp⟩
  have h0 := letterWord_lowerLeft_nonneg hbs
  have hpos := flt_letterWord_pos_of_mem_tails hne hbs h.irrational
    h.fltDenominator_pos
  have hword : faddeevWord bs 0 0 0 τ =
      (sfModularCocycleReal' 0 (letterWord bs) τ)⁻¹ := by
    rw [sfModularCocycleReal'_of_mem hA,
      sfModularCocycleRealTotal_of_nonneg hA h0,
      sfModularCocycleReal_zero]
    exact faddeevWord_zero_eq_inv_wordSigmaS bs hne hbs hpos h0
  have hvalue : sfModularCocycleRealTotal 0 (letterWord bs) hA τ =
      etaMultiplier (letterWord bs) /
        (Real.sqrt (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ) := by
    simpa only [etaMultiplier] using
      (sfModularCocycleRealTotal_zero_of_flt_eq_self h.irrational hA
        h.fltDenominator_pos h.flt_eq)
  rw [hword, sfModularCocycleReal'_of_mem hA, hvalue, inv_div]
theorem etaMultiplier_mul_faddeevWordContinued (hne : bs ≠ [])
    (hbs : ∀ b ∈ bs.tail, 2 ≤ b) (h : IsAttractiveFixedPoint (letterWord bs) τ)
    {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r) (hA : letterWord bs ∈ gammaSubgroup r)
    (j : ℤ) :
    etaMultiplier (letterWord bs) *
        faddeevWordContinued bs (-nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j) j
          (fracSymplecticFormRat r τ : ℂ) τ =
      finiteDilogValue (letterWord bs) τ r := by
  have hpos := flt_letterWord_pos_of_mem_tails hne hbs h.irrational
    h.fltDenominator_pos
  have hperiod := faddeevWordPeriodsSlitPlane_of_irrational bs h.irrational hpos
  have hoff : ¬ IsPeriodLatticePoint (τ : ℂ)
      (fracSymplecticFormRat r τ : ℂ) := by
    simpa only [ofReal_fracSymplecticFormRat] using
      ((isPeriodLatticePoint_fracSymplecticFormRat_iff h.irrational r).not.mpr hr)
  rw [faddeevWordContinued_eq_of_notMem bs _ _ hperiod hoff,
    faddeevWord_characteristic_indices hne hbs h hr hA j]
  exact (finiteDilogValue_eq_etaMultiplier_mul_nQPInt hne hbs h.irrational
    h.fltDenominator_pos hr hA).symm
theorem etaMultiplier_mul_faddeevWordContinued_zeroClass (hne : bs ≠ [])
    (hbs : ∀ b ∈ bs.tail, 2 ≤ b) (h : IsAttractiveFixedPoint (letterWord bs) τ)
    {r : Fin 2 → ℚ} (hr : IsIntegralIndex r) (j : ℤ) :
    etaMultiplier (letterWord bs) *
        faddeevWordContinued bs (-nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j) j
          (fracSymplecticFormRat r τ : ℂ) τ =
      if 1 ≤ (r 1).num - nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j then
        finiteDilogValueMinus (letterWord bs) τ r
      else finiteDilogValue (letterWord bs) τ r := by
  let ε := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let μ := etaMultiplier (letterWord bs)
  let s : ℂ := Real.sqrt ε
  have hε : 0 < ε := h.fltDenominator_pos
  have hμ : μ ≠ 0 := etaMultiplier_ne_zero _
  have hs : s ≠ 0 := by
    dsimp [s]
    exact_mod_cast Real.sqrt_ne_zero'.mpr hε
  have hs_sq : s ^ 2 = (ε : ℂ) := by
    dsimp [s]
    exact_mod_cast Real.sq_sqrt hε.le
  have hkey : (ε : ℂ)⁻¹ * s = s⁻¹ := by
    rw [← hs_sq]
    field_simp
  have hpos := flt_letterWord_pos_of_mem_tails hne hbs h.irrational hε
  rw [faddeevWordContinued_zeroClass bs hne h.irrational hpos h.flt_eq hr j,
    faddeevWord_zero_eq_etaMultiplier hne hbs h]
  split_ifs with hi
  · rw [finiteDilogValueMinus_of_isIntegralIndex _ _ hr]
    rw [Complex.ofReal_inv]
    change μ * ((ε : ℂ)⁻¹ * (s / μ)) = s⁻¹
    calc
      μ * ((ε : ℂ)⁻¹ * (s / μ)) = (ε : ℂ)⁻¹ * s := by
        field_simp
      _ = s⁻¹ := hkey
  · rw [finiteDilogValue_of_isIntegralIndex _ _ hr]
    change μ * (1 * (s / μ)) = s
    field_simp
end SIC
end
end

section
noncomputable section
open ModularGroup
open scoped MatrixGroups
namespace SIC
def faddeevReflectionExponent (γ : SL(2, ℤ)) (m n : ℤ) (z τ : ℂ) : ℂ :=
  -(1 / 2 : ℂ) *
    ((γ 1 0 : ℂ) * z ^ 2 / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
      (2 * (m : ℂ) + 1 - (2 * (n : ℂ) + 1) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) * z +
      ((m : ℂ) ^ 2 + m + 1 / 6) * τ - ((n : ℂ) ^ 2 + n + 1 / 6) * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
private def reflectionQuadratic (A B C D m n z τ : ℂ) : ℂ :=
  -(C * z ^ 2 / (C * τ + D) +
      (2 * m + 1 - (2 * n + 1) / (C * τ + D)) * z +
      (m ^ 2 + m + 1 / 6) * τ -
      (n ^ 2 + n + 1 / 6) * ((A * τ + B) / (C * τ + D)))
def reflectionPairBracket (x τ : ℂ) : ℂ :=
  -(x ^ 2 / τ + (1 - τ⁻¹) * x + (τ + τ⁻¹) / 6 - 1 / 2)
private theorem reflectionSingletonAlgebra (a m n z τ : ℂ) (hτ : τ ≠ 0) :
    reflectionPairBracket (z + m * τ - n) τ + (a - 3) / 6 =
      reflectionQuadratic a (-1) 1 0 m n z τ +
        (2 * m * n + m + n - a * n * (n + 1)) := by
  unfold reflectionPairBracket reflectionQuadratic
  field_simp [hτ]
  ring_nf
private theorem reflectionConsAlgebra (a A B C D m n z τ : ℂ)
    (hdet : A * D - B * C = 1) (hj : C * τ + D ≠ 0) (hu : A * τ + B ≠ 0) :
    reflectionPairBracket (z / (C * τ + D) - n) ((A * τ + B) / (C * τ + D)) +
      reflectionQuadratic A B C D m 0 z τ + (a - 3) / 6 =
      reflectionQuadratic (a * A - C) (a * B - D) A B m n z τ +
        (n - a * n * (n + 1)) := by
  unfold reflectionPairBracket reflectionQuadratic
  have hu' : τ * A + B ≠ 0 := by simpa only [mul_comm] using hu
  field_simp [hj, hu, hu']
  linear_combination 12 * z ^ 2 * hdet
private theorem reflectionExponent_eq_quadratic (M : SL(2, ℤ)) (m n : ℤ) (z τ : ℂ) :
    2 * faddeevReflectionExponent M m n z τ =
      reflectionQuadratic (M 0 0) (M 0 1) (M 1 0) (M 1 1) m n z τ := by
  unfold faddeevReflectionExponent reflectionQuadratic fltDenominator flt
  ring_nf
private theorem reflectionQuadratic_head (a : ℤ) (w : List ℤ) (m n : ℤ) (z τ : ℂ) :
    reflectionQuadratic (letterWord (a :: w) 0 0) (letterWord (a :: w) 0 1)
      (letterWord (a :: w) 1 0) (letterWord (a :: w) 1 1) m n z τ =
    reflectionQuadratic ((a : ℂ) * letterWord w 0 0 - letterWord w 1 0)
      ((a : ℂ) * letterWord w 0 1 - letterWord w 1 1)
      (letterWord w 0 0) (letterWord w 0 1) m n z τ := by
  rw [letterWord_cons_apply_zero, letterWord_cons_apply_zero,
    letterWord_cons_apply_one, letterWord_cons_apply_one]
  push_cast
  rfl
private theorem reflectionExponent_cons (a : ℤ) (w : List ℤ) (m n : ℤ) (z τ : ℂ)
    (hj : fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hσ : flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    reflectionPairBracket
        (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
        (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) +
      2 * faddeevReflectionExponent (letterWord w) m 0 z τ + ((a : ℂ) - 3) / 6 =
      2 * faddeevReflectionExponent (letterWord (a :: w)) m n z τ +
        ((n : ℂ) - (a : ℂ) * n * (n + 1)) := by
  let W := letterWord w
  have hdetI : W 0 0 * W 1 1 - W 0 1 * W 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using Matrix.SpecialLinearGroup.det_coe W
  have hdet : (W 0 0 : ℂ) * W 1 1 - W 0 1 * W 1 0 = 1 := by
    exact_mod_cast hdetI
  have hu : (W 0 0 : ℂ) * τ + W 0 1 ≠ 0 := by
    intro h
    apply hσ
    change flt (W : (Matrix (Fin 2) (Fin 2) ℤ)) τ = 0
    simp only [flt, h, zero_div]
  have h := reflectionConsAlgebra (a : ℂ) (W 0 0 : ℂ) (W 0 1 : ℂ) (W 1 0 : ℂ)
    (W 1 1 : ℂ) m n z τ hdet hj hu
  rw [reflectionExponent_eq_quadratic, reflectionExponent_eq_quadratic,
    reflectionQuadratic_head]
  simpa only [flt, fltDenominator, Int.cast_zero] using h
private theorem reflectionExponent_singleton (a m n : ℤ) (z τ : ℂ) (hτ : τ ≠ 0) :
    reflectionPairBracket (z + m * τ - n) τ + ((a : ℂ) - 3) / 6 =
      2 * faddeevReflectionExponent (letterWord [a]) m n z τ +
        (2 * (m : ℂ) * n + m + n - (a : ℂ) * n * (n + 1)) := by
  have h := reflectionSingletonAlgebra (a : ℂ) m n z τ hτ
  rw [letterWord_singleton, reflectionExponent_eq_quadratic]
  rw [coe_T_zpow_mul_S]
  simpa using h
private theorem reflectionExp_int (k : ℤ) :
    Complex.exp ((k : ℂ) * ((Real.pi : ℂ) * Complex.I)) = (-1 : ℂ) ^ k := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
private theorem reflectionSingleton_sign (a m n : ℤ) :
    (-1 : ℂ) ^ (2 * m * n + m + n - a * n * (n + 1)) =
      (-1 : ℂ) ^ (m + n) := by
  have he : Even (2 * m * n - a * n * (n + 1)) := by
    convert (even_two_mul (m * n)).sub ((Int.even_mul_succ_self n).mul_left a) using 1;
      ring_nf
  have hk : 2 * m * n + m + n - a * n * (n + 1) =
      (m + n) + (2 * m * n - a * n * (n + 1)) := by ring_nf
  rw [hk, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), he.neg_one_zpow, mul_one]
private theorem reflectionCons_sign (a n : ℤ) :
    (-1 : ℂ) ^ (n - a * n * (n + 1)) = (-1 : ℂ) ^ n := by
  have he : Even (-(a * n * (n + 1))) := by
    convert ((Int.even_mul_succ_self n).mul_left a).neg using 1; ring_nf
  have hk : n - a * n * (n + 1) = n + -(a * n * (n + 1)) := by ring_nf
  rw [hk, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), he.neg_one_zpow, mul_one]
private theorem reflectionExp_phase (u v w c d : ℂ) (k : ℤ)
    (h : u + v + c = w + (k : ℂ)) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * u) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * v) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * d) =
      (-1 : ℂ) ^ k * Complex.exp ((Real.pi : ℂ) * Complex.I * w) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (c + d)) := by
  calc
    _ = Complex.exp ((Real.pi : ℂ) * Complex.I * (u + v - d)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring_nf
    _ = Complex.exp ((k : ℂ) * ((Real.pi : ℂ) * Complex.I)) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * w) *
          Complex.exp (-(Real.pi : ℂ) * Complex.I * (c + d)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      linear_combination ((Real.pi : ℂ) * Complex.I) * h
    _ = _ := by rw [reflectionExp_int]
theorem reflectionSingleton_phase (a m n : ℤ) (z τ : ℂ) (hτ : τ ≠ 0) :
    Complex.exp ((Real.pi : ℂ) * Complex.I *
        reflectionPairBracket (z + m * τ - n) τ) =
      (-1 : ℂ) ^ (m + n) *
        Complex.exp (2 * Real.pi * Complex.I *
          faddeevReflectionExponent (letterWord [a]) m n z τ) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * ((a : ℂ) - 3) / 6) := by
  let k : ℤ := 2 * m * n + m + n - a * n * (n + 1)
  have h : reflectionPairBracket (z + m * τ - n) τ + 0 + ((a : ℂ) - 3) / 6 =
      2 * faddeevReflectionExponent (letterWord [a]) m n z τ + (k : ℂ) := by
    convert reflectionExponent_singleton a m n z τ hτ using 1 <;>
      simp only [add_zero, k, Int.cast_add, Int.cast_sub, Int.cast_mul]
    ring_nf
  have hp := reflectionExp_phase
    (reflectionPairBracket (z + m * τ - n) τ) 0
    (2 * faddeevReflectionExponent (letterWord [a]) m n z τ)
    (((a : ℂ) - 3) / 6) 0 k h
  simp only [mul_zero, Complex.exp_zero, mul_one, add_zero] at hp
  rw [reflectionSingleton_sign a m n] at hp
  convert hp using 1; ring_nf
private theorem reflectionConstant_cons (a : ℤ) (w : List ℤ) :
    ((((a :: w).sum : ℤ) : ℂ) - 3 * (a :: w).length) / 6 =
      ((a : ℂ) - 3) / 6 + (((w.sum : ℤ) : ℂ) - 3 * w.length) / 6 := by
  simp only [List.sum_cons, List.length_cons, Int.cast_add, Nat.cast_add, Nat.cast_one]
  ring_nf
def reflectionWordKernel (w : List ℤ) (m n : ℤ) (z τ : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
      faddeevReflectionExponent (letterWord w) m n z τ) *
    Complex.exp (-(Real.pi : ℂ) * Complex.I *
      (((w.sum : ℤ) : ℂ) - 3 * w.length) / 6)
def reflectionFirstPair (w : List ℤ) (n : ℤ) (z τ : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I *
    reflectionPairBracket
      (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
      (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ))
theorem reflectionCons_phase (a : ℤ) (w : List ℤ) (m n : ℤ) (z τ : ℂ)
    (hj : fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hσ : flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    reflectionFirstPair w n z τ * reflectionWordKernel w m 0 z τ =
      (-1 : ℂ) ^ n * reflectionWordKernel (a :: w) m n z τ := by
  unfold reflectionFirstPair reflectionWordKernel
  let k : ℤ := n - a * n * (n + 1)
  have h : reflectionPairBracket
        (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
        (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) +
      2 * faddeevReflectionExponent (letterWord w) m 0 z τ +
      ((a : ℂ) - 3) / 6 =
      2 * faddeevReflectionExponent (letterWord (a :: w)) m n z τ + (k : ℂ) := by
    convert reflectionExponent_cons a w m n z τ hj hσ using 1;
      simp only [k, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_one]
  have hp := reflectionExp_phase
    (reflectionPairBracket
      (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
      (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ))
    (2 * faddeevReflectionExponent (letterWord w) m 0 z τ)
    (2 * faddeevReflectionExponent (letterWord (a :: w)) m n z τ)
    (((a : ℂ) - 3) / 6)
    ((((w.sum : ℤ) : ℂ) - 3 * w.length) / 6) k h
  simp only [k, reflectionCons_sign a n] at hp
  rw [← reflectionConstant_cons a w] at hp
  convert hp using 1 <;> ring_nf
end SIC
end
end

section
noncomputable section
open Complex Real Set Filter
open scoped MatrixGroups
namespace SIC
def FaddeevWordPeriodsPos (bs : List ℤ) (τ : ℝ) : Prop :=
  ∀ w ∈ bs.tail.tails, 0 < fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ∧
    0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ
theorem FaddeevWordPeriodsPos.slitPlane {bs : List ℤ} {τ : ℝ}
    (h : FaddeevWordPeriodsPos bs τ) : FaddeevWordPeriodsSlitPlane bs (τ : ℂ) := by
  apply (faddeevWordPeriodsSlitPlane_ofReal_iff bs τ).mpr
  intro w hw
  exact ⟨(h w hw).1.ne', (h w hw).2⟩
theorem FaddeevWordPeriodsPos.fltDenominator_pos {bs : List ℤ} {τ : ℝ}
    (h : FaddeevWordPeriodsPos bs τ) (hbs : bs ≠ []) :
    0 < fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil hbs
  have hw := h w (by simp)
  rw [fltDenominator_letterWord_cons a w hw.1.ne']
  exact mul_pos hw.2 hw.1
set_option maxHeartbeats 2000000 in
private lemma wordFactor_affine_data (w : List ℤ) {τ₀ : ℝ}
    (hj : 0 < fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀) :
    ContinuousAt (fun τ : ℂ => (1 : ℂ) /
      fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (τ₀ : ℂ) ∧
    ContinuousAt (fun τ : ℂ => flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (τ₀ : ℂ) ∧
    (1 : ℂ) / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ) =
      (((fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀)⁻¹ : ℝ) : ℂ) ∧
    flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ) =
      ((flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀ : ℝ) : ℂ) := by
  have hjC : fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ) ≠ 0 := by
    rw [← ofReal_fltDenominator]
    exact_mod_cast hj.ne'
  refine ⟨continuousAt_const.div (fltDenominator_tendsto _ tendsto_id) hjC,
    flt_tendsto _ tendsto_id hjC, ?_, ?_⟩
  · simp only [← ofReal_fltDenominator, one_div, Complex.ofReal_inv]
  · exact (ofReal_flt _ _).symm
private lemma exists_wordFactor_sub_one_le (w : List ℤ) {τ₀ : ℝ}
    (hj : 0 < fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀)
    (hσ : 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀) (n : ℤ) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ τ z : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → |z.re| ≤ K * z.im → R ≤ z.im →
        ‖faddeevS (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
          (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) - 1‖ ≤
            C * Real.exp (-κ * z.im) := by
  obtain ⟨ha, ht, ha₀, ht₀⟩ := wordFactor_affine_data w hj
  obtain ⟨ε, C, κ, R, hε, hC, hκ, hR, hbound⟩ :=
    exists_norm_faddeevS_affine_sub_one_le
      (q₀ := (τ₀ : ℂ))
      (a := fun τ => (1 : ℂ) / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (b := fun _ => -(n : ℂ))
      (t := fun τ => flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      ha continuousAt_const ht ha₀ ht₀ (inv_pos.mpr hj) hσ K
  refine ⟨ε, C, κ, R, hε, hC, hκ, hR, fun τ z hτ hz hy => ?_⟩
  have harg : ((1 : ℂ) / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) * z +
      -(n : ℂ) = z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n := by ring_nf
  simpa only [harg] using hbound τ z hτ hz hy
theorem exists_norm_faddeevWord_sub_one_le (bs : List ℤ) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (m n : ℤ) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ τ z : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → |z.re| ≤ K * z.im → R ≤ z.im →
        ‖faddeevWord bs m n z τ - 1‖ ≤ C * Real.exp (-κ * z.im) := by
  induction bs generalizing n with
  | nil =>
    refine ⟨1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro τ z _ _ _
    simp only [faddeevWord, sub_self, norm_zero, one_mul]
    positivity
  | cons a w ih =>
    cases w with
    | nil =>
      have hbase : 0 < τ₀ := by
        simpa [letterWord_nil] using (hτ₀ [] (by simp)).2
      obtain ⟨ε, C, κ, R, hε, hC, hκ, hR, hbound⟩ :=
        exists_norm_faddeevS_affine_sub_one_le
          (q₀ := (τ₀ : ℂ)) (a := fun _ => 1)
          (b := fun τ => (m : ℂ) * τ - n) (t := id)
          continuousAt_const (by fun_prop) continuousAt_id rfl rfl
          (by norm_num) hbase K
      refine ⟨ε, C, κ, R, hε, hC, hκ, hR, fun τ z hτ hz hy => ?_⟩
      simpa only [faddeevWord_singleton, id_eq, one_mul, add_sub_assoc] using
        hbound τ z hτ hz hy
    | cons b w =>
      have hhead := hτ₀ (b :: w) (by simp)
      have htail : FaddeevWordPeriodsPos (b :: w) τ₀ :=
        forall_tail_tails_of_cons a (b :: w) hτ₀
      obtain ⟨ε₁, C₁, κ₁, R₁, hε₁, hC₁, hκ₁, hR₁, h₁⟩ :=
        exists_wordFactor_sub_one_le (b :: w) hhead.1 hhead.2 n K
      obtain ⟨ε₂, C₂, κ₂, R₂, hε₂, hC₂, hκ₂, hR₂, h₂⟩ :=
        ih htail 0
      refine ⟨min ε₁ ε₂, (1 + C₁) * C₂ + C₁, min κ₁ κ₂, max R₁ R₂,
        (by positivity), (by positivity), (by positivity), (by positivity), ?_⟩
      intro τ z hτ hz hy
      have hy0 : 0 ≤ z.im := by linarith [hR₁, (le_max_left R₁ R₂).trans hy]
      have hfirst := h₁ τ z (hτ.trans (min_le_left _ _)) hz
        ((le_max_left _ _).trans hy)
      have hrest := h₂ τ z (hτ.trans (min_le_right _ _)) hz
        ((le_max_right _ _).trans hy)
      simpa only [faddeevWord_cons_cons] using
        norm_mul_sub_one_le_of_exponential_bounds _ _ hκ₁.le hy0 hfirst hrest
private def wordFactorLowerNormalizer (x t : ℂ) : ℂ :=
  Complex.exp (-Real.pi * I *
    (x ^ 2 / t - (1 - t⁻¹) * x + (t + t⁻¹) / 6 - 1 / 2))
private lemma wordFactorLowerNormalizer_eq (x t : ℂ) :
    wordFactorLowerNormalizer x t =
      Complex.exp ((Real.pi : ℂ) * I * reflectionPairBracket (-x) t) := by
  unfold wordFactorLowerNormalizer reflectionPairBracket
  congr 1
  ring_nf
private lemma exists_wordFactor_div_exp_sub_one_le (w : List ℤ) {τ₀ : ℝ}
    (hj : 0 < fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀)
    (hσ : 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀) (n : ℤ) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ τ z : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → |z.re| ≤ K * (-z.im) →
        R ≤ -z.im →
        ‖faddeevS (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
          (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) /
          wordFactorLowerNormalizer
            (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
            (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) - 1‖ ≤
              C * Real.exp (-κ * (-z.im)) := by
  obtain ⟨ha, ht, ha₀, ht₀⟩ := wordFactor_affine_data w hj
  obtain ⟨ε, C, κ, R, hε, hC, hκ, hR, hbound⟩ :=
    exists_norm_faddeevS_affine_div_exp_sub_one_le
      (q₀ := (τ₀ : ℂ))
      (a := fun τ => (1 : ℂ) / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (b := fun _ => -(n : ℂ))
      (t := fun τ => flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      ha continuousAt_const ht ha₀ ht₀ (inv_pos.mpr hj) hσ K
  refine ⟨ε, C, κ, R, hε, hC, hκ, hR, fun τ z hτ hz hy => ?_⟩
  have harg : ((1 : ℂ) / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) * z +
      -(n : ℂ) = z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n := by ring_nf
  simpa only [harg, wordFactorLowerNormalizer] using hbound τ z hτ hz hy
private def wordLowerAsymptote (bs : List ℤ) (m n : ℤ) (z τ : ℂ) : ℂ :=
  (-1 : ℂ) ^ (m + n) * reflectionWordKernel bs (-m) (-n) (-z) τ
private lemma wordLowerAsymptote_singleton (a m n : ℤ) (z τ : ℂ) (hτ : τ ≠ 0) :
    wordFactorLowerNormalizer (z + m * τ - n) τ =
      wordLowerAsymptote [a] m n z τ := by
  have hp := reflectionSingleton_phase a (-m) (-n) (-z) τ hτ
  have harg : -z + (-m : ℤ) * τ - (-n : ℤ) = -(z + m * τ - n) := by
    push_cast
    ring_nf
  rw [harg] at hp
  have hsign : (-1 : ℂ) ^ (-m + -n) = (-1 : ℂ) ^ (m + n) := by
    have hs : -m + -n = -(m + n) := by ring_nf
    rw [hs, zpow_neg]
    simp only [neg_one_zpow_eq_ite]
    split_ifs <;> norm_num
  rw [hsign] at hp
  rw [wordFactorLowerNormalizer_eq]
  simpa [wordLowerAsymptote, reflectionWordKernel, mul_assoc] using hp
private lemma wordLowerAsymptote_cons (a : ℤ) (w : List ℤ) (m n : ℤ) (z τ : ℂ)
    (hj : fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hσ : flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    wordFactorLowerNormalizer
        (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
        (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
      wordLowerAsymptote w m 0 z τ = wordLowerAsymptote (a :: w) m n z τ := by
  have hp := reflectionCons_phase a w (-m) (-n) (-z) τ hj hσ
  have harg : (-z) / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - (-n : ℤ) =
      -(z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n) := by
    push_cast
    ring_nf
  simp only [reflectionFirstPair, harg, ← wordFactorLowerNormalizer_eq] at hp
  simp only [wordLowerAsymptote, add_zero] at *
  have hsign : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
    rw [neg_one_zpow_eq_ite, neg_one_zpow_eq_ite]
    simp
  rw [hsign] at hp
  calc
    _ = (-1 : ℂ) ^ m *
        (wordFactorLowerNormalizer
          (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
          (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
            reflectionWordKernel w (-m) 0 (-z) τ) := by ring_nf
    _ = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ n *
          reflectionWordKernel (a :: w) (-m) (-n) (-z) τ) := by rw [hp]
    _ = _ := by rw [← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
private lemma wordLowerQuotient_cons (a b : ℤ) (w : List ℤ) (m n : ℤ) (z τ : ℂ)
    (hj : fltDenominator (letterWord (b :: w) : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hσ : flt (letterWord (b :: w) : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    faddeevWord (a :: b :: w) m n z τ /
        wordLowerAsymptote (a :: b :: w) m n z τ =
      (faddeevS
        (z / fltDenominator (letterWord (b :: w) : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
        (flt (letterWord (b :: w) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) /
          wordFactorLowerNormalizer
            (z / fltDenominator (letterWord (b :: w) : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
            (flt (letterWord (b :: w) : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) *
        (faddeevWord (b :: w) m 0 z τ /
          wordLowerAsymptote (b :: w) m 0 z τ) := by
  rw [faddeevWord_cons_cons, ← wordLowerAsymptote_cons a (b :: w) m n z τ hj hσ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring_nf
private lemma exists_wordPeriodsSlitPlane_radius (bs : List ℤ) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ δ →
      FaddeevWordPeriodsSlitPlane bs τ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (eventually_faddeevWordPeriodsSlitPlane bs hτ₀.slitPlane)
  refine ⟨δ / 2, half_pos hδ, fun τ hτ => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact lt_of_le_of_lt hτ (half_lt_self hδ)
private lemma exists_wordSingleton_div_asymptote_sub_one_le (a : ℤ) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos [a] τ₀) (m n : ℤ) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ τ z : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → |z.re| ≤ K * (-z.im) →
        R ≤ -z.im →
        ‖faddeevWord [a] m n z τ / wordLowerAsymptote [a] m n z τ - 1‖ ≤
          C * Real.exp (-κ * (-z.im)) := by
  have hbase : 0 < τ₀ := by
    simpa [letterWord_nil] using (hτ₀ [] (by simp)).2
  obtain ⟨ε₀, C, κ, R, hε₀, hC, hκ, hR, hbound⟩ :=
    exists_norm_faddeevS_affine_div_exp_sub_one_le
      (q₀ := (τ₀ : ℂ)) (a := fun _ => 1)
      (b := fun τ => (m : ℂ) * τ - n) (t := id)
      continuousAt_const (by fun_prop) continuousAt_id rfl rfl
      (by norm_num) hbase K
  obtain ⟨δ, hδ, hnear⟩ := exists_wordPeriodsSlitPlane_radius [a] hτ₀
  refine ⟨min ε₀ δ, C, κ, R, (by positivity), hC, hκ, hR, ?_⟩
  intro τ z hτ hz hy
  have hperiod := (faddeevWordPeriodsSlitPlane_singleton a τ).mp
    (hnear τ (hτ.trans (min_le_right _ _)))
  have hτne := Complex.slitPlane_ne_zero hperiod
  have hnorm := hbound τ z (hτ.trans (min_le_left _ _)) hz hy
  rw [faddeevWord_singleton, ← wordLowerAsymptote_singleton a m n z τ hτne]
  simpa only [wordFactorLowerNormalizer, id_eq, one_mul, add_sub_assoc] using hnorm
private lemma exists_norm_faddeevWord_div_asymptote_sub_one_le
    (bs : List ℤ) (hbs : bs ≠ []) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (m n : ℤ) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ τ z : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → |z.re| ≤ K * (-z.im) →
        R ≤ -z.im →
        ‖faddeevWord bs m n z τ / wordLowerAsymptote bs m n z τ - 1‖ ≤
          C * Real.exp (-κ * (-z.im)) := by
  induction bs generalizing n with
  | nil => exact (hbs rfl).elim
  | cons a w ih =>
    cases w with
    | nil =>
      exact exists_wordSingleton_div_asymptote_sub_one_le a hτ₀ m n K
    | cons b w =>
      have hhead := hτ₀ (b :: w) (by simp)
      have htail : FaddeevWordPeriodsPos (b :: w) τ₀ :=
        forall_tail_tails_of_cons a (b :: w) hτ₀
      obtain ⟨ε₁, C₁, κ₁, R₁, hε₁, hC₁, hκ₁, hR₁, h₁⟩ :=
        exists_wordFactor_div_exp_sub_one_le (b :: w) hhead.1 hhead.2 n K
      obtain ⟨ε₂, C₂, κ₂, R₂, hε₂, hC₂, hκ₂, hR₂, h₂⟩ :=
        ih (by simp) htail 0
      obtain ⟨δ, hδ, hnear⟩ :=
        exists_wordPeriodsSlitPlane_radius (a :: b :: w) hτ₀
      refine ⟨min δ (min ε₁ ε₂), (1 + C₁) * C₂ + C₁, min κ₁ κ₂,
        max R₁ R₂, (by positivity), (by positivity), (by positivity),
        (by positivity), ?_⟩
      intro τ z hτ hz hy
      obtain ⟨⟨hj, hσ⟩, _⟩ :=
        (faddeevWordPeriodsSlitPlane_cons_cons a b w τ).mp
          (hnear τ (hτ.trans (min_le_left _ _)))
      have hfirst := h₁ τ z (hτ.trans ((min_le_right _ _).trans (min_le_left _ _))) hz
        ((le_max_left _ _).trans hy)
      have hrest := h₂ τ z (hτ.trans ((min_le_right _ _).trans (min_le_right _ _))) hz
        ((le_max_right _ _).trans hy)
      have hy0 : 0 ≤ -z.im := by linarith [hR₁, (le_max_left R₁ R₂).trans hy]
      have hprod := norm_mul_sub_one_le_of_exponential_bounds _ _ hκ₁.le hy0
        hfirst hrest
      rw [wordLowerQuotient_cons a b w m n z τ hj (Complex.slitPlane_ne_zero hσ)]
      exact hprod
theorem exists_norm_faddeevWord_div_reflection_sub_one_le (bs : List ℤ) (hbs : bs ≠ [])
    {τ₀ : ℝ} (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (m n : ℤ) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ τ z : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → |z.re| ≤ K * (-z.im) → R ≤ -z.im →
        ‖faddeevWord bs m n z τ /
            ((-1 : ℂ) ^ (m + n) *
              Complex.exp (2 * Real.pi * I *
                faddeevReflectionExponent (letterWord bs) (-m) (-n) (-z) τ) *
              Complex.exp (-(Real.pi : ℂ) * I *
                (((bs.sum : ℤ) : ℂ) - 3 * bs.length) / 6)) - 1‖ ≤
          C * Real.exp (-κ * (-z.im)) := by
  simpa only [wordLowerAsymptote, reflectionWordKernel, ← mul_assoc] using
    exists_norm_faddeevWord_div_asymptote_sub_one_le bs hbs hτ₀ m n K
end SIC
end
end

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
def fiveTermWordKernel (bs : List ℤ) (ℓ p : ℤ) (w y τ : ℂ) (m : ℤ) (z : ℂ) : ℂ :=
  faddeevWord bs (m + 1) 0 z τ / faddeevWord bs (m + p) 0 (z + y) τ *
    Complex.exp (2 * Real.pi * I *
      ((((letterWord bs 1 0 : ℤ) : ℂ) * z + fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) *
          w / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ * (z + m * τ)))
def fiveTermWordIntegralSum (bs : List ℤ) (ℓ p : ℤ) (w y τ : ℂ)
    (x : FiveTermIndex (letterWord bs) → ℝ) : ℂ :=
  ∑ m : FiveTermIndex (letterWord bs),
    I * ∫ t : ℝ, fiveTermWordKernel bs ℓ p w y τ ((m : ℕ) : ℤ) ((x m : ℂ) + t * I)
theorem fiveTermWordIntegralSum_def (bs : List ℤ) (ℓ p : ℤ) (w y τ : ℂ)
    (x : FiveTermIndex (letterWord bs) → ℝ) :
    fiveTermWordIntegralSum bs ℓ p w y τ x =
      ∑ m : FiveTermIndex (letterWord bs),
        I * ∫ t : ℝ, fiveTermWordKernel bs ℓ p w y τ ((m : ℕ) : ℤ) ((x m : ℂ) + t * I) :=
  rfl
theorem meromorphicAt_fiveTermWordKernel (bs : List ℤ) (ℓ p m : ℤ) {w y τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (z : ℂ) :
    MeromorphicAt (fiveTermWordKernel bs ℓ p w y τ m) z := by
  unfold fiveTermWordKernel
  apply MeromorphicAt.mul
  · apply MeromorphicAt.div
    · exact meromorphicAt_faddeevWord bs (m + 1) 0 hτ z
    · have h := (meromorphicAt_faddeevWord bs (m + p) 0 hτ (z + y)).comp_analyticAt
        (g := fun ζ : ℂ => ζ + y) (by fun_prop)
      simpa only [Function.comp_def] using h
  · exact (show AnalyticAt ℂ (fun ζ : ℂ =>
      Complex.exp (2 * Real.pi * I *
        (((((letterWord bs 1 0 : ℤ) : ℂ) * ζ +
            fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) * w) /
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ * (ζ + m * τ)))) z
      by fun_prop).meromorphicAt
theorem meromorphicOrderAt_fiveTermWordKernel (bs : List ℤ) (ℓ p m : ℤ) {w y τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (z : ℂ) :
    meromorphicOrderAt (fiveTermWordKernel bs ℓ p w y τ m) z =
      meromorphicOrderAt (fun ζ : ℂ => faddeevWord bs (m + 1) 0 ζ τ) z -
        meromorphicOrderAt (fun ζ : ℂ => faddeevWord bs (m + p) 0 (ζ + y) τ) z := by
  let N : ℂ → ℂ := fun ζ => faddeevWord bs (m + 1) 0 ζ τ
  let D : ℂ → ℂ := fun ζ => faddeevWord bs (m + p) 0 (ζ + y) τ
  let E : ℂ → ℂ := fun ζ => Complex.exp (2 * Real.pi * I *
    (((((letterWord bs 1 0 : ℤ) : ℂ) * ζ +
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) * w) /
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ * (ζ + m * τ)))
  have hN : MeromorphicAt N z := meromorphicAt_faddeevWord bs (m + 1) 0 hτ z
  have hD : MeromorphicAt D z := by
    have h := (meromorphicAt_faddeevWord bs (m + p) 0 hτ (z + y)).comp_analyticAt
      (g := fun ζ : ℂ => ζ + y) (by fun_prop)
    simpa only [D, Function.comp_def] using h
  have hE : AnalyticAt ℂ E z := by dsimp [E]; fun_prop
  have hEord : meromorphicOrderAt E z = 0 := by
    simp [hE.meromorphicOrderAt_eq,
      (hE.analyticOrderAt_eq_zero).mpr (Complex.exp_ne_zero _)]
  change meromorphicOrderAt ((N / D) * E) z = _
  rw [meromorphicOrderAt_mul (hN.div hD) hE.meromorphicAt,
    meromorphicOrderAt_div hN hD, hEord]
  simp only [add_zero, N, D]
theorem continuousAt_fiveTermWordKernel (bs : List ℤ) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p m : ℤ) (w y z : ℂ)
    (hz : ¬ IsPeriodLatticePoint τ₀ z) (hzy : ¬ IsPeriodLatticePoint τ₀ (z + y)) :
    ContinuousAt (fun q : ℂ × ℂ => fiveTermWordKernel bs ℓ p w y q.2 m q.1) (z, (τ₀ : ℂ)) := by
  have hslit := hτ₀.slitPlane
  have hn := continuousAt_faddeevWord bs (m + 1) 0 hslit
    (faddeevWordGammaRegular_of_notMem bs (m + 1) 0 hslit hz)
  have harg : ContinuousAt (fun q : ℂ × ℂ => (q.1 + y, q.2))
      (z, (τ₀ : ℂ)) := by fun_prop
  have hden0 := continuousAt_faddeevWord bs (m + p) 0 hslit
    (faddeevWordGammaRegular_of_notMem bs (m + p) 0 hslit hzy)
  have hden : ContinuousAt (fun q : ℂ × ℂ =>
      faddeevWord bs (m + p) 0 (q.1 + y) q.2) (z, (τ₀ : ℂ)) := by
    simpa only [Function.comp_def] using hden0.comp_of_eq harg rfl
  have hnonzero : faddeevWord bs (m + p) 0 (z + y) τ₀ ≠ 0 :=
    faddeevWord_ne_zero_of_notMem bs (m + p) 0 hslit hzy
  have hJ : fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ) ≠ 0 := by
    cases bs with
    | nil => simp [letterWord_nil, fltDenominator_one]
    | cons b bs =>
        rw [← ofReal_fltDenominator]
        exact_mod_cast (ne_of_gt (hτ₀.fltDenominator_pos (by simp)))
  have hphase := continuousAt_fiveTermPhase (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) ℓ m w z
    (τ₀ : ℂ) hJ
  exact (hn.div hden hnonzero).mul hphase
theorem continuousAt_fiveTermWordKernel_vertical (bs : List ℤ) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p m : ℤ) (w y x t : ℝ)
    (hx : IsRegularPeriodLatticeCrossing τ₀ y x) :
    ContinuousAt (fun q : ℝ × ℂ =>
      fiveTermWordKernel bs ℓ p w y q.2 m (x + q.1 * I)) (t, (τ₀ : ℂ)) := by
  have hz := not_isPeriodLatticePoint_vertical τ₀ x t hx.base
  have hshift : ((x : ℂ) + (t : ℂ) * I) + y =
      ((x + y : ℝ) : ℂ) + t * I := by push_cast; ring
  have hzy : ¬ IsPeriodLatticePoint τ₀ (((x : ℂ) + t * I) + y) := by
    rw [hshift]
    exact not_isPeriodLatticePoint_vertical τ₀ (x + y) t
      (by simpa only [Complex.ofReal_add] using hx.shifted)
  have h := continuousAt_fiveTermWordKernel bs hτ₀ ℓ p m w y
    ((x : ℂ) + t * I) hz hzy
  have harg : ContinuousAt (fun q : ℝ × ℂ =>
      ((x : ℂ) + q.1 * I, q.2)) (t, (τ₀ : ℂ)) := by fun_prop
  simpa only [Function.comp_def] using h.comp_of_eq harg rfl
theorem ae_fiveTermKernelUHP_eq_fiveTermWordKernel (bs : List ℤ) (hbs : bs ≠ [])
    (ℓ p m : ℤ) (w y τ a b : ℂ) (hτ : 0 < τ.im) (ha : a ≠ 0) :
    ∀ᵐ t : ℝ, fiveTermKernelUHP (letterWord bs) ℓ p w y τ m (a * t + b) =
      fiveTermWordKernel bs ℓ p w y τ m (a * t + b) := by
  have hn := ae_faddeevModularUHP_eq_faddeevWord bs hbs (m + 1) 0 τ a b hτ ha
  have hden := ae_faddeevModularUHP_eq_faddeevWord bs hbs (m + p) 0 τ a (b + y) hτ ha
  filter_upwards [hn, hden] with t hnt hdt
  have harg : (a * (t : ℂ) + b) + y = a * t + (b + y) := by ring
  rw [fiveTermKernelUHP, fiveTermWordKernel, hnt, harg, hdt]
end SIC
end
end

section
noncomputable section
open Complex Filter Set
open scoped Topology MatrixGroups
namespace SIC
private theorem faddeevWordGammaRegular_zero_of_re_pos (bs : List ℤ) {τ : ℂ}
    (hpos : ∀ w ∈ bs.tail.tails,
      0 < (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re) :
    FaddeevWordGammaRegular bs 0 0 0 τ := by
  induction bs with
  | nil => trivial
  | cons a bs ih =>
      cases bs with
      | nil =>
          have hτ : 0 < τ.re := by
            simpa [letterWord_nil, flt_one] using hpos [] (by simp)
          have hslit : τ ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inl hτ)
          simpa [FaddeevWordGammaRegular] using
            barnesDoubleGammaInv_ne_zero_of_re_pos τ τ hslit hτ.le hτ
      | cons b bs =>
          have hσ : 0 < (flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re :=
            hpos (b :: bs) (by simp)
          have hslit : flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ ∈
              Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hσ)
          have hfirst : barnesDoubleGammaInv
              (flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) 1
              (flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0 :=
            barnesDoubleGammaInv_ne_zero_of_re_pos _ _ hslit hσ.le hσ
          have htail := ih (forall_tail_tails_of_cons a (b :: bs) hpos)
          simpa [FaddeevWordGammaRegular] using And.intro hfirst htail
private lemma faddeevWordGammaRegular_zero_of_periodsPos (bs : List ℤ) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) :
    FaddeevWordGammaRegular bs 0 0 0 (τ₀ : ℂ) := by
  apply faddeevWordGammaRegular_zero_of_re_pos bs
  intro w hw
  simpa only [← ofReal_flt, Complex.ofReal_re] using (hτ₀ w hw).2
private theorem eventually_faddeevModularUHPOriginValue_letterWord (bs : List ℤ) (hbs : bs ≠ [])
    {τ₀ : ℝ} (hτ₀ : FaddeevWordPeriodsPos bs τ₀) :
    ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ),
      faddeevModularUHPOriginValue (letterWord bs) τ = faddeevWord bs 0 0 0 τ := by
  have hslit := hτ₀.slitPlane
  have hreg := faddeevWordGammaRegular_zero_of_periodsPos bs hτ₀
  have hperiod : ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ),
      FaddeevWordPeriodsSlitPlane bs τ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_faddeevWordPeriodsSlitPlane bs hslit)
  have hgamma : ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ),
      FaddeevWordGammaRegular bs 0 0 0 τ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_faddeevWordGammaRegular bs 0 0 hslit hreg)
  filter_upwards [self_mem_nhdsWithin, hperiod, hgamma] with τ hτ hslitτ hregτ
  have hproduct : Tendsto (fun z : ℂ => faddeevWord bs 0 0 z τ)
      (𝓝[≠] 0) (𝓝 (faddeevWord bs 0 0 0 τ)) :=
    ((analyticAt_faddeevWord bs 0 0 hslitτ hregτ).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  exact tendsto_nhds_unique_of_eventuallyEq
    (tendsto_faddeevModularUHP_zero (letterWord bs) τ hτ) hproduct
    (faddeevModularUHP_eventuallyEq_faddeevWord bs hbs 0 0 0 τ hτ)
def fiveTermWordClosedForm (bs : List ℤ) (ℓ p : ℤ) (w y τ : ℂ) : ℂ :=
  faddeevWord bs 0 0 0 τ *
    (faddeevWord bs (p + ℓ) 0 (w + y) τ /
      (faddeevWord bs p 0 y τ * faddeevWord bs ℓ 1 w τ))
private theorem fiveTermClosedFormUHPContinued_letterWord (bs : List ℤ) (hbs : bs ≠ [])
    (ℓ p : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im)
    (hscalar : faddeevModularUHPOriginValue (letterWord bs) τ = faddeevWord bs 0 0 0 τ)
    (hyEq : faddeevModularUHP (letterWord bs) p 0 y τ = faddeevWord bs p 0 y τ)
    (hnum : AnalyticAt ℂ (fun v => faddeevWord bs (p + ℓ) 0 v τ) (w + y))
    (hyne : faddeevWord bs p 0 y τ ≠ 0) (hwne : faddeevWord bs ℓ 1 w τ ≠ 0) :
    fiveTermClosedFormUHPContinued (letterWord bs) ℓ p y τ w =
      fiveTermWordClosedForm bs ℓ p w y τ := by
  let f : ℂ → ℂ := fun v => faddeevWord bs 0 0 0 τ *
    (faddeevWord bs (p + ℓ) 0 (v + y) τ /
      (faddeevWord bs p 0 y τ * faddeevWord bs ℓ 1 v τ))
  have hden := analyticAt_faddeevWord_of_ne_zero bs ℓ 1 hτ hwne
  have hf : AnalyticAt ℂ f w := by
    change AnalyticAt ℂ
      ((fun _ : ℂ => faddeevWord bs 0 0 0 τ) *
        ((fun v : ℂ => faddeevWord bs (p + ℓ) 0 (v + y) τ) /
          ((fun _ : ℂ => faddeevWord bs p 0 y τ) *
            (fun v : ℂ => faddeevWord bs ℓ 1 v τ)))) w
    simpa only [Function.comp_def] using analyticAt_const.mul
      ((hnum.comp (f := fun v : ℂ => v + y) (by fun_prop)).div
        (analyticAt_const.mul hden) (mul_ne_zero hyne hwne))
  have hnumEq :=
    (faddeevModularUHP_eventuallyEq_faddeevWord
      bs hbs (p + ℓ) 0 (w + y) τ hτ).comp_tendsto
        (Filter.map_add_right_nhdsNE (c := y) (a := w)).le
  have hdenEq := faddeevModularUHP_eventuallyEq_faddeevWord
    bs hbs ℓ 1 w τ hτ
  have heq : fiveTermClosedFormUHP (letterWord bs) ℓ p y τ =ᶠ[𝓝[≠] w] f := by
    filter_upwards [hnumEq, hdenEq] with v hvnum hvden
    simp only [Function.comp_def] at hvnum
    simp only [fiveTermClosedFormUHP, f]
    rw [hscalar, hyEq, hvnum, hvden]
  simpa only [f, fiveTermWordClosedForm] using
    fiveTermClosedFormUHPContinued_eq_of_nhdsNE
      (letterWord bs) ℓ p y τ w hf heq
private lemma eventually_closedForm_eq_word (bs : List ℤ) (hbs : bs ≠ [])
    {τ₀ : ℝ} (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p : ℤ) (w y : ℝ)
    (hw : ¬ IsPeriodLatticePoint τ₀ (w : ℂ))
    (hy : ¬ IsPeriodLatticePoint τ₀ (y : ℂ))
    (hnum : FaddeevWordGammaRegular bs (p + ℓ) 0 ((w : ℂ) + y) τ₀) :
    ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ),
      fiveTermClosedFormUHPContinued (letterWord bs) ℓ p y τ w =
        fiveTermWordClosedForm bs ℓ p w y τ := by
  have hslit := hτ₀.slitPlane
  have hyreg := faddeevWordGammaRegular_of_notMem bs p 0 hslit hy
  have hwreg := faddeevWordGammaRegular_of_notMem bs ℓ 1 hslit hw
  have hyint : ∀ k : ℤ, y ≠ k := by
    intro k heq
    apply hy
    exact ⟨k, 0, by simp [heq]⟩
  have hyEq := eventually_faddeevModularUHP_eq_faddeevWord
    bs hbs p 0 hslit y hyint hyreg
  have hnumAnalytic : ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ),
      AnalyticAt ℂ (fun v => faddeevWord bs (p + ℓ) 0 v τ) ((w : ℂ) + y) :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_analyticAt_faddeevWord bs (p + ℓ) 0 hslit hnum)
  have hycont : ContinuousAt (fun τ : ℂ => faddeevWord bs p 0 y τ) (τ₀ : ℂ) := by
    have hpair : ContinuousAt (fun τ : ℂ => ((y : ℂ), τ)) (τ₀ : ℂ) :=
      continuousAt_const.prodMk continuousAt_id
    simpa only [Function.comp_def] using
      (continuousAt_faddeevWord bs p 0 hslit hyreg).comp hpair
  have hwcont : ContinuousAt (fun τ : ℂ => faddeevWord bs ℓ 1 w τ) (τ₀ : ℂ) := by
    have hpair : ContinuousAt (fun τ : ℂ => ((w : ℂ), τ)) (τ₀ : ℂ) :=
      continuousAt_const.prodMk continuousAt_id
    simpa only [Function.comp_def] using
      (continuousAt_faddeevWord bs ℓ 1 hslit hwreg).comp hpair
  have hyne : ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ),
      faddeevWord bs p 0 y τ ≠ 0 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hycont.eventually_ne (faddeevWord_ne_zero_of_notMem bs p 0 hslit hy))
  have hwne : ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ),
      faddeevWord bs ℓ 1 w τ ≠ 0 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hwcont.eventually_ne (faddeevWord_ne_zero_of_notMem bs ℓ 1 hslit hw))
  filter_upwards [self_mem_nhdsWithin,
    eventually_faddeevModularUHPOriginValue_letterWord bs hbs hτ₀,
    hyEq, hnumAnalytic, hyne, hwne] with τ hτ hscalar hyEqτ hnumτ hyneτ hwneτ
  exact fiveTermClosedFormUHPContinued_letterWord
    bs hbs ℓ p w y τ hτ hscalar hyEqτ hnumτ hyneτ hwneτ
private lemma continuousAt_fiveTermWordClosedForm (bs : List ℤ) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p : ℤ) (w y : ℂ)
    (hw : ¬ IsPeriodLatticePoint τ₀ w) (hy : ¬ IsPeriodLatticePoint τ₀ y)
    (hnum : FaddeevWordGammaRegular bs (p + ℓ) 0 (w + y) τ₀) :
    ContinuousAt (fun τ => fiveTermWordClosedForm bs ℓ p w y τ) (τ₀ : ℂ) := by
  have hslit := hτ₀.slitPlane
  have hwordCont (m n : ℤ) (z : ℂ)
      (hγ : FaddeevWordGammaRegular bs m n z τ₀) :
      ContinuousAt (fun τ : ℂ => faddeevWord bs m n z τ) (τ₀ : ℂ) := by
    have hpair : ContinuousAt (fun τ : ℂ => (z, τ)) (τ₀ : ℂ) :=
      continuousAt_const.prodMk continuousAt_id
    simpa only [Function.comp_def] using
      (continuousAt_faddeevWord bs m n hslit hγ).comp hpair
  have hscalar := hwordCont 0 0 0 (faddeevWordGammaRegular_zero_of_periodsPos bs hτ₀)
  have hnumCont := hwordCont (p + ℓ) 0 (w + y) hnum
  have hycont := hwordCont p 0 y (faddeevWordGammaRegular_of_notMem bs p 0 hslit hy)
  have hwcont := hwordCont ℓ 1 w (faddeevWordGammaRegular_of_notMem bs ℓ 1 hslit hw)
  have hyne := faddeevWord_ne_zero_of_notMem bs p 0 hslit hy
  have hwne := faddeevWord_ne_zero_of_notMem bs ℓ 1 hslit hw
  change ContinuousAt
    ((fun τ : ℂ => faddeevWord bs 0 0 0 τ) *
      ((fun τ : ℂ => faddeevWord bs (p + ℓ) 0 (w + y) τ) /
        ((fun τ : ℂ => faddeevWord bs p 0 y τ) *
          (fun τ : ℂ => faddeevWord bs ℓ 1 w τ)))) (τ₀ : ℂ)
  exact hscalar.mul (hnumCont.div (hycont.mul hwcont) (mul_ne_zero hyne hwne))
private theorem tendsto_closedFormUHPContinued_letterWord_of_gammaRegular (bs : List ℤ)
    (hbs : bs ≠ []) {τ₀ : ℝ} (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p : ℤ) (w y : ℝ)
    (hw : ¬ IsPeriodLatticePoint τ₀ (w : ℂ)) (hy : ¬ IsPeriodLatticePoint τ₀ (y : ℂ))
    (hnum : FaddeevWordGammaRegular bs (p + ℓ) 0 ((w : ℂ) + y) τ₀) :
    Tendsto (fun τ : ℂ => fiveTermClosedFormUHPContinued (letterWord bs) ℓ p y τ w)
      (𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ)) (𝓝 (fiveTermWordClosedForm bs ℓ p w y τ₀)) := by
  have hlimit : Tendsto (fun τ : ℂ => fiveTermWordClosedForm bs ℓ p w y τ)
      (𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ))
      (𝓝 (fiveTermWordClosedForm bs ℓ p w y τ₀)) :=
    (continuousAt_fiveTermWordClosedForm bs hτ₀ ℓ p w y hw hy hnum).tendsto.mono_left
      nhdsWithin_le_nhds
  exact hlimit.congr'
    ((eventually_closedForm_eq_word bs hbs hτ₀ ℓ p w y hw hy hnum).mono
      fun _ h => h.symm)
theorem tendsto_closedFormUHPContinued_letterWord (bs : List ℤ) (hbs : bs ≠ []) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p : ℤ) (w y : ℝ)
    (hw : ¬ IsPeriodLatticePoint τ₀ (w : ℂ)) (hy : ¬ IsPeriodLatticePoint τ₀ (y : ℂ))
    (hwy : ¬ IsPeriodLatticePoint τ₀ ((w : ℂ) + y) ∨ ((w : ℂ) + y = 0 ∧ p + ℓ = 0)) :
    Tendsto (fun τ : ℂ => fiveTermClosedFormUHPContinued (letterWord bs) ℓ p y τ w)
      (𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ)) (𝓝 (fiveTermWordClosedForm bs ℓ p w y τ₀)) := by
  apply tendsto_closedFormUHPContinued_letterWord_of_gammaRegular
    bs hbs hτ₀ ℓ p w y hw hy
  rcases hwy with hwy | ⟨hwy, hpℓ⟩
  · exact faddeevWordGammaRegular_of_notMem bs (p + ℓ) 0 hτ₀.slitPlane hwy
  · simpa only [hwy, hpℓ] using faddeevWordGammaRegular_zero_of_periodsPos bs hτ₀
theorem tendsto_closedFormUHPContinued_letterWord_zero_left (bs : List ℤ) (hbs : bs ≠ [])
    {τ₀ : ℝ} (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (p : ℤ) (y : ℝ)
    (hy : ¬ IsPeriodLatticePoint τ₀ (y : ℂ)) :
    Tendsto (fun τ : ℂ => fiveTermClosedFormUHPContinued (letterWord bs) 1 p y τ 0)
      (𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ))
      (𝓝 ((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀ : ℂ) *
        faddeevWord bs (p + 1) 0 y τ₀ / faddeevWord bs p 0 y τ₀)) := by
  have hyint : ∀ k : ℤ, y ≠ k := by
    intro k heq
    apply hy
    exact ⟨k, 0, by simp [heq]⟩
  have hslit := hτ₀.slitPlane
  have hnumReg := faddeevWordGammaRegular_of_notMem bs (p + 1) 0 hslit hy
  have hdenReg := faddeevWordGammaRegular_of_notMem bs p 0 hslit hy
  have heq : ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ),
      fiveTermClosedFormUHPContinued (letterWord bs) 1 p y τ 0 =
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
          faddeevWord bs (p + 1) 0 y τ / faddeevWord bs p 0 y τ := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_faddeevModularUHP_eq_faddeevWord bs hbs (p + 1) 0 hslit y hyint hnumReg,
      eventually_faddeevModularUHP_eq_faddeevWord bs hbs p 0 hslit y hyint hdenReg]
      with τ hτ hnum hden
    rw [fiveTermClosedFormUHPContinued_zero_left (letterWord bs) p y τ hτ
      (not_isPeriodLatticePoint_ofReal τ hτ.ne' y hyint), hnum, hden]
  have hpair : ContinuousAt (fun τ : ℂ => ((y : ℂ), τ)) (τ₀ : ℂ) :=
    continuousAt_const.prodMk continuousAt_id
  have hnum : Tendsto (fun τ : ℂ => faddeevWord bs (p + 1) 0 y τ)
      (𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ))
      (𝓝 (faddeevWord bs (p + 1) 0 y τ₀)) :=
    ((continuousAt_faddeevWord bs (p + 1) 0 hslit hnumReg).comp hpair).tendsto.mono_left
      nhdsWithin_le_nhds
  have hden : Tendsto (fun τ : ℂ => faddeevWord bs p 0 y τ)
      (𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ))
      (𝓝 (faddeevWord bs p 0 y τ₀)) :=
    ((continuousAt_faddeevWord bs p 0 hslit hdenReg).comp hpair).tendsto.mono_left
      nhdsWithin_le_nhds
  have hdenne := faddeevWord_ne_zero_of_notMem bs p 0 hslit hy
  have hscalar : Tendsto
      (fun τ : ℂ => fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ))
      (𝓝 (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ))) :=
    (fltDenominator_tendsto _ tendsto_id).mono_left nhdsWithin_le_nhds
  have hlimit := (hscalar.mul hnum).div hden hdenne
  simpa only [ofReal_fltDenominator] using
    hlimit.congr' (heq.mono fun _ h => h.symm)
end SIC
end
end
