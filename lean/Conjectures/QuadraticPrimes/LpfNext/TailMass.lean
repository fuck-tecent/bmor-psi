import Conjectures.QuadraticPrimes.LpfNext.AutomorphicRange

/-! Upper bound for the prime mass between exponents 5/4 and 1.324001.
The covering and sieve argument follows DyadicPrimeDivisor. -/

namespace Conjectures.QuadraticPrimes.LpfNext

open LpfBaselineAux LpfBaselineRootPhases LpfBaselineDensity LpfBaselineMatrices
open Filter Finset MeasureTheory Set
open scoped Classical SchwartzMap Topology ContDiff

noncomputable section

private theorem next_tail_fixed_sieve_margin {ν ε : ℝ} (hν : 0 ≤ ν) (hν' : ν ≤ 1 / 100)
    (hε : ε ≤ ν) :
    ((1 + ε) / (1 / 4 - ν / 2)) * (((1324001 / 1000000 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2) / 2) ≤
      2 * ((1324001 / 1000000 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2) + 2 * ν := by
  have hDen : 0 < (1 / 4 : ℝ) - ν / 2 := by linarith only [hν']
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hDen).mpr
  have hSq : ν ^ 2 ≤ ν / 100 := by nlinarith only [mul_nonneg hν (sub_nonneg.mpr hν')]
  nlinarith only [hSq, hν, hε]

private theorem next_tail_modulus_window_scale_bounds {x r : ℝ} (hx : 1 < x) (hr : 1 < r)
    (hMesh : Real.log r / Real.log x ≤ 1 / 8) {j : ℕ}
    (hj : j ∈ tailModulusCoverIndices (5 / 4) (1324001 / 1000000) (Real.log r / Real.log x)) :
    x ≤ r ^ j ∧ r ^ j ≤ x ^ (1324001 / 1000000 : ℝ) := by
  let δ := Real.log r / Real.log x
  have hx₀ := zero_lt_one.trans hx
  have hr₀ := zero_lt_one.trans hr
  have hLogX := Real.log_pos hx
  have hδ : 0 < δ := div_pos (Real.log_pos hr) hLogX
  have hδSmall : δ ≤ 1 / 8 := hMesh
  let m := ⌊(5 / 4 : ℝ) / δ⌋₊
  let n := ⌊(1324001 / 1000000 : ℝ) / δ⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by
    rw [Nat.cast_one, le_div_iff₀ hδ, one_mul]
    linarith only [hδSmall])
  have hJ : m - 1 ≤ j ∧ j ≤ n := Finset.mem_Icc.mp hj
  have hRight : (j : ℝ) * δ ≤ (1324001 / 1000000 : ℝ) := by
    have h := (Nat.le_floor_iff (by positivity : 0 ≤ (1324001 / 1000000 : ℝ) / δ)).mp hJ.2
    exact (le_div_iff₀ hδ).mp h
  have hFloor : (5 / 4 : ℝ) < ((j : ℝ) + 2) * δ := by
    have hCast : ((m : ℝ) + 1) ≤ (j : ℝ) + 2 := by
      have h := (show m + 1 ≤ j + 2 by omega)
      exact_mod_cast h
    exact ((div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((5 / 4 : ℝ) / δ))).trans_le
      (mul_le_mul_of_nonneg_right hCast hδ.le)
  have hLeft : (1 : ℝ) ≤ (j : ℝ) * δ := by
    rw [add_mul] at hFloor
    linarith only [hFloor, hδSmall]
  have hI : ((j : ℝ) * δ) * Real.log x = (j : ℝ) * Real.log r := by
    unfold δ
    rw [mul_assoc, div_mul_cancel₀ _ hLogX.ne']
  constructor
  · apply (Real.log_le_log_iff hx₀ (pow_pos hr₀ _)).mp
    rw [Real.log_pow]
    simpa only [one_mul, hI] using mul_le_mul_of_nonneg_right hLeft hLogX.le
  · apply (Real.log_le_log_iff (pow_pos hr₀ _) (Real.rpow_pos_of_pos hx₀ _)).mp
    rw [Real.log_pow, Real.log_rpow hx₀]
    simpa only [hI] using mul_le_mul_of_nonneg_right hRight hLogX.le

private theorem next_tail_sieve_coefficient_eventually_upper {r ν ε : ℝ} (hr : 1 < r)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (hε : 0 ≤ ε) (hεν : ε ≤ ν) :
    ∀ᶠ x : ℝ in atTop,
      let δ := Real.log r / Real.log x
      let z := ⌊x ^ ((1 / 2 - ν) / 2)⌋₊
      ((1 + ε) / (Real.log (z : ℝ) / Real.log x)) *
        (∑ j ∈ tailModulusCoverIndices (5 / 4) (1324001 / 1000000) δ,
          (∫ t in (1 : ℝ)..r ^ 2, (LpfBaselineRootPhases.smoothModulusWeight r t / t) *
            Real.log (r ^ j * t)) / Real.log x ^ 2) ≤
        2 * ((1324001 / 1000000 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2) + 3 * ν := by
  let a : ℝ := 5 / 4
  let b : ℝ := 1324001 / 1000000
  let β : ℝ := (1 / 2 - ν) / 2
  let z (x : ℝ) := ⌊x ^ β⌋₊
  let δ (x : ℝ) := Real.log r / Real.log x
  let M := (b ^ 2 - a ^ 2) / 2
  have hβ : 0 < β := by unfold β; linarith only [hν']
  have hMesh : Tendsto δ atTop (nhds 0) := by
    simpa only [δ, div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log r)
  have hMesh' : ∀ᶠ x : ℝ in atTop, δ x ≤ a :=
    (hMesh.eventually_lt_const (by norm_num [a] : (0 : ℝ) < a)).mono fun _ h => h.le
  have hFloor : Tendsto (fun x => Real.log (z x : ℝ) / Real.log x) atTop (nhds β) :=
    tendsto_log_integer_sieve_cutoff_ratio hβ
  have hFloorPos : ∀ᶠ x : ℝ in atTop, 0 < Real.log (z x : ℝ) / Real.log x :=
    hFloor.eventually_const_lt hβ
  have hMain : Tendsto (fun x => M + 6 * b * δ x + 6 * (δ x) ^ 2) atTop (nhds M) := by
    simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
      (tendsto_const_nhds.add (hMesh.const_mul (6 * b))).add ((hMesh.pow 2).const_mul 6)
  have hLim := ((tendsto_const_nhds (x := (1 + ε))).div hFloor hβ.ne').mul hMain
  have hCoef : ((1 + ε) / β) * M ≤ 2 * (b ^ 2 - a ^ 2) + 2 * ν := by
    have hEq : β = 1 / 4 - ν / 2 := by unfold β; ring
    rw [hEq]
    exact next_tail_fixed_sieve_margin hν.le hν' hεν
  have hSmall : ((1 + ε) / β) * M < 2 * (b ^ 2 - a ^ 2) + 3 * ν :=
    hCoef.trans_lt (by linarith only [hν])
  filter_upwards [eventually_gt_atTop (1 : ℝ), hMesh', hFloorPos, hLim.eventually_lt_const hSmall]
    with x hx hδa hZ he
  have hCover := tail_complete_modulus_window_mass_sum hx hr (by norm_num : 0 ≤ a)
    (by norm_num [a, b] : a ≤ b) hδa
  exact (mul_le_mul_of_nonneg_left hCover (div_nonneg (by linarith only [hε]) hZ.le)).trans he.le

private theorem next_tail_prime_mass_le_smooth_windows (w : 𝓢(ℝ, ℂ))
    (hw : ∀ t, (w t).im = 0 ∧ 0 ≤ (w t).re) {x : ℕ} (hx : 1 < x)
    (hSupport : Function.support (w : ℝ → ℂ) ⊆ Set.Ioc 1 2)
    {r : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) {z : ℕ} (hz : z ≤ x)
    (hMesh : Real.log r / Real.log (x : ℝ) ≤ 1 / 8) :
    let a : ℝ := 5 / 4
    let b : ℝ := 1324001 / 1000000
    let δ := Real.log r / Real.log (x : ℝ)
    LpfBaselineAux.primeMass x (fun n => (w ((n : ℝ) / (x : ℝ))).re)
      (fun p => (x : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ b) ≤
      ∑ j ∈ tailModulusCoverIndices a b δ,
        ∑ p ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter (fun p => p.Prime ∧ z ≤ p),
          observedTailPrimeWeight w (x : ℝ) r (r ^ j) p := by
  intro a b δ
  classical
  let keep := fun (p : ℕ) => (x : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ b
  let P := LpfBaselineRootPhases.primeModuli x keep
  let J := tailModulusCoverIndices a b δ
  let W (p : ℕ) := (LpfBaselineRootPhases.smoothedCount w (x : ℝ) p).re * Real.log (p : ℝ)
  have hP_iff (p : ℕ) : p ∈ P ↔ p ∈ Finset.Ioc x ((2 * x) ^ 2 + 1) ∧ p.Prime ∧ keep p := by
    unfold P LpfBaselineRootPhases.primeModuli
    simp only [Finset.mem_filter]
  have hx₀ : 0 < x := Nat.zero_lt_one.trans hx
  have hxR : (1 : ℝ) < x := by exact_mod_cast hx
  have hW : LpfBaselineAux.primeMass x (fun n => (w ((n : ℝ) / (x : ℝ))).re) keep = ∑ p ∈ P, W p := by
    have h := LpfBaselineRootPhases.primeMass_eq_modulus_sum w hx₀
      (fun n => (w ((n : ℝ) / (x : ℝ))).re) keep hSupport (fun n _ => by
        apply Complex.ext
        · simp
        · simp only [Complex.ofReal_im, (hw _).1])
    have hR := congrArg Complex.re h
    simpa only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, W] using hR
  have hPart (p : ℕ) (hp : p ∈ P) :
      W p = ∑ j ∈ J, observedTailPrimeWeight w (x : ℝ) r (r ^ j) p := by
    have hpA : keep p := ((hP_iff p).mp hp).2.2
    have hCover := tail_modulus_windows_cover hxR hr (by norm_num : (0 : ℝ) ≤ 5 / 4)
      (by norm_num : (5 / 4 : ℝ) ≤ 1324001 / 1000000) (by linarith only [hMesh]) hpA.1.le hpA.2
    change (∑ j ∈ J, LpfBaselineRootPhases.smoothModulusWeight r ((p : ℝ) / r ^ j)) = 1 at hCover
    calc
      _ = (∑ j ∈ J, LpfBaselineRootPhases.smoothModulusWeight r ((p : ℝ) / r ^ j)) * W p := by
        rw [hCover, one_mul]
      _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by unfold W observedTailPrimeWeight; ring
  rw [hW]
  calc
    _ = ∑ j ∈ J, ∑ p ∈ P, observedTailPrimeWeight w (x : ℝ) r (r ^ j) p := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl hPart
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      let Q := Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊
      let f := observedTailPrimeWeight w (x : ℝ) r (r ^ j)
      have hPpos : 0 < r ^ j := pow_pos (zero_lt_one.trans hr) _
      have hPnonneg (p : ℕ) : 0 ≤ f p :=
        observed_tail_prime_weight_nonneg w (fun t => (hw t).2) hx₀ hSupport hr (r ^ j) p
      have hSum : (∑ p ∈ P, f p) = ∑ p ∈ P.filter (fun p => p ∈ Q), f p := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro p hp hn
        exact observed_tail_prime_weight_zero_outside w (x : ℝ) hPpos hr hr₂
          (fun h => hn (Finset.mem_filter.mpr ⟨hp, h⟩))
      rw [hSum]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hPnonneg p)
      intro p hp
      obtain ⟨hpP, hpQ⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpI, hpPrime, _⟩ := (hP_iff p).mp hpP
      exact Finset.mem_filter.mpr ⟨hpQ, hpPrime, hz.trans ((Finset.mem_Ioc.mp hpI).1.le)⟩

theorem next_tail_prime_mass_of_uniform_typeI (w : 𝓢(ℝ, ℂ))
    (hw : ∀ t, (w t).im = 0 ∧ 0 ≤ (w t).re)
    (hSupport : Function.support (w : ℝ → ℂ) ⊆ Set.Ioc 1 2)
    (hI : 0 < ∫ t, (w t).re) {r ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (hη : 0 < η)
    (e : ℝ → ℝ) (he : Tendsto e atTop (nhds 0))
    (hType : ∀ᶠ x : ℕ in atTop, ∀ P : ℝ, (x : ℝ) ≤ P → P ≤ (x : ℝ) ^ (1324001 / 1000000 : ℝ) →
      tailWindowTypeIDiscrepancy w (x : ℝ) r P ((∫ t, (w t).re) * x)
        ⌊(x : ℝ) ^ ((1 / 2 - ν) / 2)⌋₊ ≤ (x : ℝ) * e x) :
    ∀ᶠ x : ℕ in atTop,
      LpfBaselineAux.primeMass x (fun n => (w ((n : ℝ) / (x : ℝ))).re)
        (fun p => (x : ℝ) ^ (5 / 4 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ (1324001 / 1000000 : ℝ)) ≤
      (2 * ((1324001 / 1000000 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2) + 3 * ν + η) *
        ((∫ t, (w t).re) * (x : ℝ) * Real.log (x : ℝ)) := by
  let a : ℝ := 5 / 4
  let b : ℝ := 1324001 / 1000000
  let β : ℝ := (1 / 2 - ν) / 2
  let I := ∫ t, (w t).re
  let z (x : ℝ) := ⌊x ^ β⌋₊
  let δ (x : ℝ) := Real.log r / Real.log x
  let K := (b - a + 3) / Real.log r
  have hK : 0 < K := div_pos (by norm_num [a, b]) (Real.log_pos hr)
  have ha : 0 ≤ a := by norm_num [a]
  have hab : a ≤ b := by norm_num [a, b]
  have hb : 0 ≤ b := by norm_num [b]
  have hβ : 0 < β := by unfold β; linarith only [hν']
  have hzT : Tendsto z atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hβ)
  have hδ : Tendsto δ atTop (nhds 0) := Real.tendsto_log_atTop.const_div_atTop (Real.log r)
  obtain ⟨C, hC, hWin⟩ := tail_observed_window_sieve_bound hr hr₂ hν (show (0 : ℝ) < 1 / 32 by norm_num)
  let err (x : ℝ) := |e x| + (C * I) * ((1 + b * Real.log x) * x ^ (-7 / 64 : ℝ))
  have herr : Tendsto err atTop (nhds 0) := by
    simpa only [abs_zero, mul_zero, add_zero] using
      he.abs.add ((tendsto_tail_model_error_factor b).const_mul (C * I))
  have hErrSmall : ∀ᶠ x : ℝ in atTop, err x < η * I / K := herr.eventually_lt_const
    (div_pos (mul_pos hη hI) hK)
  let hc := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop (1 : ℕ), hc.eventually (hδ.eventually_lt_const
    (show (0 : ℝ) < 1 / 8 by norm_num)), hc.eventually (hzT.eventually_ge_atTop 2),
    hc.eventually (hzT.eventually hWin), hType, hc.eventually hErrSmall,
    hc.eventually (next_tail_sieve_coefficient_eventually_upper hr hν hν' hν.le le_rfl)]
    with x hx hδSmall hz₀ hW hT hE hCoefficient
  let X : ℝ := x
  let Xb := I * X
  let Z := z X
  let J := tailModulusCoverIndices a b (δ X)
  let U (j : ℕ) := ∫ t in (1 : ℝ)..r ^ 2,
    (LpfBaselineRootPhases.smoothModulusWeight r t / t) * Real.log (r ^ j * t)
  have hxR : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hx₀ : 0 < X := zero_lt_one.trans hxR
  have hLog := Real.log_pos hxR
  have hTwoZ : 2 ≤ Z := hz₀
  have hLogZ : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hXb : 0 ≤ Xb := mul_nonneg hI.le hx₀.le
  have hZBound := tail_sieve_level_bounds hxR.le hν.le hν'
  have hzLE : Z ≤ x := by
    have hZ' : (Z : ℝ) ≤ (x : ℝ) := hZBound.1
    exact_mod_cast hZ'
  have hzSq : ((Z ^ 2 : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ) := hZBound.2
  have hδx : 0 < δ X := div_pos (Real.log_pos hr) hLog
  have hCard0 : (J.card : ℝ) * δ X ≤ b - a + 3 :=
    tail_modulus_cover_card_le ha hab hδx
      (hδSmall.le.trans (by norm_num [a])) (hδSmall.le.trans (by norm_num))
  have hCard : (J.card : ℝ) ≤ K * Real.log X := by
    rw [show K * Real.log X = (b - a + 3) / δ X by
      unfold δ K
      field_simp [hLog.ne', (Real.log_pos hr).ne']]
    exact (le_div_iff₀ hδx).mpr hCard0
  have hWindow (j : ℕ) (hj : j ∈ J) :
      (∑ p ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter (fun p => p.Prime ∧ Z ≤ p),
        observedTailPrimeWeight w X r (r ^ j) p) ≤
      Xb * U j * (1 + ν) / Real.log (Z : ℝ) + X * err X := by
    let P := r ^ j
    have hP := next_tail_modulus_window_scale_bounds hxR hr hδSmall.le hj
    have hCut : ((Z ^ 2 : ℕ) : ℝ) ≤ P := hzSq.trans ((by
      simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hxR.le (by norm_num : (1 / 2 : ℝ) ≤ 1))
      : X ^ (1 / 2 : ℝ) ≤ X).trans hP.1)
    have h₁ := hW w (fun t => (hw t).2) hSupport (Nat.zero_lt_one.trans hx) P Xb (X * e X)
      (hxR.le.trans hP.1) hCut hXb (hT P hP.1 hP.2)
    have hLogP : Real.log P ≤ b * Real.log X := by
      have h := Real.log_le_log (hx₀.trans_le hP.1) hP.2
      rwa [Real.log_rpow hx₀] at h
    have hLogP₀ : 0 ≤ 1 + Real.log P := by
      linarith only [Real.log_nonneg (hxR.le.trans hP.1)]
    have hPow := tail_model_error_power_bound hxR.le hP.1 hzSq
    have hModel : C * Xb * (1 + Real.log P) * P ^ (-1 / 4 : ℝ) *
        ((Z ^ 2 : ℕ) : ℝ) ^ (1 / 4 + 1 / 32 : ℝ) ≤
        X * ((C * I) * ((1 + b * Real.log X) * X ^ (-7 / 64 : ℝ))) := by
      have hLogMajor : 1 + Real.log P ≤ 1 + b * Real.log X := by linarith only [hLogP]
      have hQ := mul_le_mul hLogMajor hPow
        (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le (hxR.le.trans hP.1)).le _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (by linarith only [mul_nonneg hb hLog.le] : 0 ≤ 1 + b * Real.log X)
      calc
        _ = (C * Xb) * ((1 + Real.log P) * (P ^ (-1 / 4 : ℝ) *
            ((Z ^ 2 : ℕ) : ℝ) ^ (1 / 4 + 1 / 32 : ℝ))) := by ring
        _ ≤ (C * Xb) * ((1 + b * Real.log X) * X ^ (-7 / 64 : ℝ)) :=
          mul_le_mul_of_nonneg_left hQ (mul_nonneg hC.le hXb)
        _ = _ := by unfold Xb; ring
    have hE₁ : X * e X ≤ X * |e X| := mul_le_mul_of_nonneg_left (le_abs_self _) hx₀.le
    refine h₁.trans ?_
    change Xb * U j * (1 + ν) / Real.log ↑Z + X * e X + _ ≤
      Xb * U j * (1 + ν) / Real.log ↑Z + X * err X
    unfold err
    rw [mul_add]
    linarith only [hModel, hE₁]
  have hMain : (∑ j ∈ J, Xb * U j * (1 + ν) / Real.log (Z : ℝ)) ≤
      (2 * (b ^ 2 - a ^ 2) + 3 * ν) * (Xb * Real.log X) := by
    have hIdentity : (∑ j ∈ J, Xb * U j * (1 + ν) / Real.log (Z : ℝ)) =
        (((1 + ν) / (Real.log (Z : ℝ) / Real.log X)) * (∑ j ∈ J, U j / Real.log X ^ 2)) *
          (Xb * Real.log X) := by
      have hLogX : Real.log X ≠ 0 := hLog.ne'
      simp only [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
      field_simp [hLogX, hLogZ.ne']
    rw [hIdentity]
    exact mul_le_mul_of_nonneg_right hCoefficient (mul_nonneg hXb hLog.le)
  have hErr₀ : 0 ≤ err X := add_nonneg (abs_nonneg _)
    (mul_nonneg (mul_nonneg hC.le hI.le)
      (mul_nonneg (by linarith only [mul_nonneg hb hLog.le]) (Real.rpow_nonneg hx₀.le _)))
  have hErrSum : (J.card : ℝ) * (X * err X) ≤ η * (Xb * Real.log X) := by
    calc
      _ ≤ (K * Real.log X) * (X * err X) :=
        mul_le_mul_of_nonneg_right hCard (mul_nonneg hx₀.le hErr₀)
      _ ≤ (K * Real.log X) * (X * (η * I / K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE.le hx₀.le) (mul_nonneg hK.le hLog.le)
      _ = _ := by unfold Xb; field_simp [hK.ne']
  calc
    _ ≤ ∑ j ∈ J, ∑ p ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter (fun p => p.Prime ∧ Z ≤ p),
        observedTailPrimeWeight w X r (r ^ j) p := next_tail_prime_mass_le_smooth_windows w hw hx hSupport hr hr₂ hzLE hδSmall.le
    _ ≤ ∑ j ∈ J, (Xb * U j * (1 + ν) / Real.log (Z : ℝ) + X * err X) :=
      Finset.sum_le_sum hWindow
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_mul]
      exact add_le_add hMain hErrSum

theorem tail_prime_mass (w : 𝓢(ℝ, ℂ))
    (hw : ∀ t, (w t).im = 0 ∧ 0 ≤ (w t).re)
    (hSupport : Function.support (w : ℝ → ℂ) ⊆ Set.Ioc 1 2)
    (hI : 0 < ∫ t, (w t).re) {r ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop,
      primeMass x (fun n => (w ((n : ℝ) / x)).re)
        (fun p => (x : ℝ) ^ (5 / 4 : ℝ) < p ∧ (p : ℝ) ≤ (x : ℝ) ^ (1324001 / 1000000 : ℝ)) ≤
      (2 * ((1324001 / 1000000 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2) + 3 * ν + η) *
        ((∫ t, (w t).re) * (x : ℝ) * Real.log (x : ℝ)) := by
  obtain ⟨e, he, _, hType⟩ := smooth_typeI_on_range
    (show (1324001 / 1000000 : ℝ) ≤ 4 / 3 by norm_num) hr hr₂ hν hν' w
    (hSupport.trans Ioc_subset_Icc_self)
  apply next_tail_prime_mass_of_uniform_typeI w hw hSupport hI hr hr₂ hν hν' hη e he
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hType] with x hx hT
  intro P hP hUP
  exact (tail_window_typei_of_smooth_typei w (by exact_mod_cast hx)).trans (hT P hP hUP)

end

end Conjectures.QuadraticPrimes.LpfNext
