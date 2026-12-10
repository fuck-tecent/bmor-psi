import Conjectures.QuadraticPrimes.LpfBaseline.LpfSieveCore

/-! The centered Type I estimate is uniform up to any cutoff at most four thirds.
The proof follows the smoothed discrepancy estimate in LpfSieveCore, isolating
the scale comparison that permits the larger modulus window. -/

namespace Conjectures.QuadraticPrimes.LpfNext

open LpfBaselineDensity Filter MeasureTheory Set
open scoped Topology SchwartzMap Classical

noncomputable section

set_option maxHeartbeats 1700000 in

theorem typeI_of_centered_on_range (w : 𝓢(ℝ, ℂ)) {r ν C θ : ℝ} (hθ : θ ≤ 4 / 3)
    (hr : 1 < r) (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (hC : 0 ≤ C)
    (hK : ∀ᶠ x : ℝ in atTop, ∀ P : ℝ, x ≤ P → P ≤ x ^ (θ : ℝ) →
      TypeISieveCenteredInputWithEnergy w x r P ν C) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (nhds 0) ∧ (∀ᶠ x : ℝ in atTop, e x ≤ x ^ (-(ν / 4))) ∧
      ∀ᶠ x : ℝ in atTop, ∀ P : ℝ, x ≤ P → P ≤ x ^ (θ : ℝ) →
        smoothRootTypeIDiscrepancy w x r P ((∫ t, (w t).re) * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x * e x := by
  let τ := ν / 16
  have hτ : 0 < τ := div_pos hν (by norm_num)
  obtain ⟨A, hA⟩ := exists_nat_ge (8 / τ : ℝ)
  have hA' : 8 ≤ τ * ((A + 1 : ℕ) : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hτ).mp (hA.trans (by push_cast; linarith only []))
  let B := LpfBaselineRootPhases.shortPoissonConstant w A
  have hB : 0 ≤ B := LpfBaselineRootPhases.shortPoissonConstant_nonneg w A
  let M : ℝ := (3 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) * C
  have hM : 0 ≤ M := by unfold M; positivity
  let mainConst := 2 * M * (2 : ℝ) ^ (1 / 4 : ℝ)
  let e (x : ℝ) := mainConst * x ^ (-(23 * ν / 64)) + (8 * B) * x ^ (-2 : ℝ)
  have he : Tendsto e atTop (nhds 0) := by
    have h₁ := (tendsto_rpow_neg_atTop (show 0 < 23 * ν / 64 by positivity)).const_mul mainConst
    have h₂ := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)).const_mul (8 * B)
    simpa only [e, mul_zero, add_zero] using h₁.add h₂
  have hf : ∀ᶠ x : ℝ in atTop, e x ≤ x ^ (-(ν / 4)) := by
    have hRel₁ : 0 < 23 * ν / 64 - ν / 4 := by linarith only [hν]
    have hRel₂ : 0 < 2 - ν / 4 := by linarith only [hν']
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_rpow_atTop hRel₁).eventually_ge_atTop (2 * mainConst),
      (tendsto_rpow_atTop hRel₂).eventually_ge_atTop (16 * B)] with x hx h₁ h₂
    have hx₀ := zero_lt_one.trans hx
    have h₁' := mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hx₀.le (-(23 * ν / 64)))
    have h₂' := mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hx₀.le (-2))
    rw [← Real.rpow_add hx₀, show 23 * ν / 64 - ν / 4 + -(23 * ν / 64) = -(ν / 4) by ring] at h₁'
    rw [← Real.rpow_add hx₀, show 2 - ν / 4 + (-2) = -(ν / 4) by ring] at h₂'
    dsimp only [e]
    linarith only [h₁', h₂']
  refine ⟨e, he, hf, ?_⟩
  have hLarge : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (2 : ℝ), hK, hLarge] with x hx hKx hxLarge P hP hP'
  let D := ⌊x ^ (1 / 2 - ν)⌋₊
  let L := Finset.Ioc 0 D
  let Q := Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊
  let W := typeISieveModulusWeight r P
  let Y := typeISieveReferenceScale x P ν
  let Xb := (∫ t, (w t).re) * x
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hP₀ : 0 < P := hx₀.trans_le hP
  have hdExp : 0 ≤ 1 / 2 - ν := by linarith only [hν']
  have hD : 1 ≤ D := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hx₁ hdExp)
  have hdBound : (D : ℝ) ≤ x ^ (1 / 2 - ν) := Nat.floor_le (Real.rpow_nonneg hx₀.le _)
  have hdSmall : (D : ℝ) ≤ x := hdBound.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx₁ (show 1 / 2 - ν ≤ 1 by linarith only [hν]))
  have hP₂ : P ≤ x ^ (2 : ℕ) := hP'.trans (by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hθ]))
  have hDlower : x ^ (1 / 2 - ν) / 2 ≤ (D : ℝ) := by
    have hTwo := hxLarge.trans
      (Real.rpow_le_rpow_of_exponent_le hx₁ (show 1 / 8 ≤ 1 / 2 - ν by linarith only [hν']))
    have hFloor := Nat.lt_floor_add_one (x ^ (1 / 2 - ν))
    change x ^ (1 / 2 - ν) < (D : ℝ) + 1 at hFloor
    linarith only [hTwo, hFloor]
  have hDP : P ≤ x * D := by
    have hScale : (2 : ℝ) * x ^ (θ : ℝ) ≤ x ^ (1 + (1 / 2 - ν)) := by
      calc
        _ ≤ x ^ (1 / 8 : ℝ) * x ^ (θ : ℝ) :=
          mul_le_mul_of_nonneg_right hxLarge (Real.rpow_nonneg hx₀.le _)
        _ = x ^ ((1 / 8 : ℝ) + θ) := (Real.rpow_add hx₀ _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hν', hθ])
    rw [Real.rpow_add hx₀, Real.rpow_one] at hScale
    have hMul := mul_le_mul_of_nonneg_left hDlower hx₀.le
    linarith only [hScale, hMul, hP']
  have hRef : x ≤ Y := by
    change x ≤ 2 * P * x ^ τ
    exact hP.trans ((by linarith only [hP₀] : P ≤ 2 * P).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx₁ hτ.le)))
  have hY := hx₀.trans_le hRef
  have hQbound (k : ℕ) (hk : k ∈ Q) : 0 < k ∧ (k : ℝ) ≤ 2 * P := by
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ioc.mp hk
    exact ⟨(Nat.zero_le _).trans_lt hk₁, (Nat.le_floor_iff (by positivity : 0 ≤ 2 * P)).mp hk₂⟩
  have hW (k : ℕ) (hk : k ∈ Q) : ‖W k‖ ≤ 2 * x ^ 2 := by
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (hQbound k hk).1
    have hL := Real.log_nonneg hk₁
    have hψ := (LpfBaselineRootPhases.smoothModulusWeight_properties hr).2.1 ((k : ℝ) / P)
    change ‖(fsixWindowWeight r P k : ℂ)‖ ≤ _
    rw [Complex.norm_real, fsixWindowWeight, Real.norm_of_nonneg (mul_nonneg hψ.1 hL)]
    exact (mul_le_of_le_one_left hL hψ.2).trans
      ((Real.log_le_self (by positivity : 0 ≤ (k : ℝ))).trans
        ((hQbound k hk).2.trans (mul_le_mul_of_nonneg_left hP₂ (by norm_num))))
  have hTail (k : ℕ) (hk : k ∈ Q) :
      ‖LpfBaselineRootPhases.smoothedDiscrepancy w Y k‖ ≤ 2 * B * x ^ (-6 : ℝ) := by
    have hkB := hQbound k hk
    have hRatio : (k : ℝ) / Y ≤ x ^ (-τ) := by
      refine (div_le_div_of_nonneg_right hkB.2 hY.le).trans_eq ?_
      change 2 * P / (2 * P * x ^ τ) = _
      rw [div_mul_eq_div_div, div_self (mul_pos (by norm_num) hP₀).ne', one_div, Real.rpow_neg hx₀.le]
    have hPow : ((k : ℝ) / Y) ^ (A + 1) ≤ x ^ (-8 : ℝ) := by
      refine (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hY.le) hRatio _).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀.le, neg_mul]
      exact Real.rpow_le_rpow_of_exponent_le hx₁ (neg_le_neg hA')
    have hkC : ((LpfBaselineRootPhases.quadraticRoots k).card : ℝ) ≤ 2 * x ^ 2 := by
      have h := Finset.card_le_univ (LpfBaselineRootPhases.quadraticRoots k)
      simp only [Fintype.card_fin] at h
      exact (by exact_mod_cast h : ((LpfBaselineRootPhases.quadraticRoots k).card : ℝ) ≤ k).trans
        (hkB.2.trans (mul_le_mul_of_nonneg_left hP₂ (by norm_num)))
    calc
      _ ≤ B * ((LpfBaselineRootPhases.quadraticRoots k).card : ℝ) * ((k : ℝ) / Y) ^ (A + 1) :=
        LpfBaselineRootPhases.smoothedDiscrepancy_short_le w A hY hkB.1
      _ ≤ B * (2 * x ^ (2 : ℕ)) * x ^ (-8 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hkC hB) hPow (by positivity) (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast]
        norm_num only [Nat.cast_ofNat]
        rw [show B * (2 * x ^ (2 : ℝ)) * x ^ (-8 : ℝ) =
          2 * B * (x ^ (2 : ℝ) * x ^ (-8 : ℝ)) by ring, ← Real.rpow_add hx₀]
        norm_num
  obtain ⟨m, hm⟩ := hKx P hP hP'
  have hShort := hm x (Set.mem_insert _ _)
  have hLong := hm Y (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hD₀ : 0 < (D : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hD)
  have hA₀ : 0 ≤ 2 * x ^ (2 : ℕ) := by positivity
  have hE₀ : 0 ≤ 2 * B * x ^ (-6 : ℝ) := by positivity
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hPY : P ≤ Y := (by linarith only [hP₀] : P ≤ 2 * P).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx₁ hτ.le))
  have hShortE := LpfBaselineRootPhases.typeI_energy_loss_short hD₀ hx₀ hP hDP
  have hLongE := LpfBaselineRootPhases.typeI_reference_growing_energy_le hx₀ hP hPY hD₁
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  let Px := LpfBaselineRootPhases.typeISpectralScale D x (1 / 4)
  have hPx : 0 ≤ Px := by unfold Px LpfBaselineRootPhases.typeISpectralScale; positivity
  have hSbase : C * x ^ (ν / 8) * (3 : ℝ) ^ (1 / 2 : ℝ) ≤ M * x ^ (9 * ν / 64) := by
    have hEx : x ^ (ν / 8) ≤ x ^ (9 * ν / 64) :=
      Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hν])
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    calc
      _ = ((3 : ℝ) ^ (1 / 2 : ℝ) * (1 * C)) * x ^ (ν / 8) := by ring
      _ ≤ ((3 : ℝ) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) * C)) * x ^ (9 * ν / 64) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hC) (by positivity))
          hEx (by positivity) (by positivity)
      _ = _ := by unfold M; ring
  have hShort' : (∑ d ∈ L, ‖LpfBaselineRootPhases.typeIBasePointKernel Q W m w x d‖) ≤
      (M * x ^ (9 * ν / 64)) * Px := by
    refine hShort.trans ?_
    change (C * x ^ (ν / 8)) * (LpfBaselineRootPhases.typeIEnergyLoss D P x * Px) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hShortE (by positivity)).trans hSbase) hPx
  have hRatio : Y / P = 2 * x ^ τ := by
    change 2 * P * x ^ τ / P = _
    field_simp [hP₀.ne']
  have hRatioPow : (Y / P) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (ν / 64) := by
    rw [hRatio, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx₀.le _), ← Real.rpow_mul hx₀.le]
    congr 2
    unfold τ
    ring
  have hLong' : (x / Y) * (∑ d ∈ L, ‖LpfBaselineRootPhases.typeIBasePointKernel Q W m w Y d‖) ≤
      (M * x ^ (9 * ν / 64)) * Px := by
    refine (mul_le_mul_of_nonneg_left hLong (by positivity : 0 ≤ x / Y)).trans ?_
    change (x / Y) * ((C * x ^ (ν / 8)) * (LpfBaselineRootPhases.typeIEnergyLoss D P Y *
      LpfBaselineRootPhases.typeISpectralScale D Y (1 / 4))) ≤ _
    rw [mul_left_comm (x / Y)]
    refine (mul_le_mul_of_nonneg_left hLongE (by positivity : 0 ≤ C * x ^ (ν / 8))).trans_eq ?_
    rw [hRatioPow]
    have hEx : x ^ (ν / 8) * x ^ (ν / 64) = x ^ (9 * ν / 64) := by
      rw [← Real.rpow_add hx₀]
      congr 1
      ring
    unfold M Px
    rw [← hEx]
    ring
  have h := LpfBaselineRootPhases.typeI_two_scale_transfer_with_weighted_reference L Q W m w
    hx₀ hY hA₀ hE₀ hShort' hLong' hW hTail
  have hSpectral : LpfBaselineRootPhases.typeISpectralScale D x (1 / 4) ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 - ν / 2) := by
    unfold LpfBaselineRootPhases.typeISpectralScale
    rw [← Real.rpow_two, show 1 - ν / 2 = 1 - (1 - 2 * (1 / 4 : ℝ)) * ν by ring]
    exact LpfBaselineAux.typeI_spectral_profile_le hx₁ (by exact_mod_cast hD) (by norm_num)
      (by norm_num) hν.le hdBound
  have hCardL : (L.card : ℝ) ≤ x := by simpa only [L, Nat.card_Ioc, Nat.sub_zero] using hdSmall
  have hCardQ : (Q.card : ℝ) ≤ 2 * x ^ 2 := by
    unfold Q
    rw [Nat.card_Ioc]
    exact (by exact_mod_cast (Nat.sub_le ⌊2 * P⌋₊ ⌊P⌋₊) :
      ((⌊2 * P⌋₊ - ⌊P⌋₊ : ℕ) : ℝ) ≤ (⌊2 * P⌋₊ : ℕ)).trans
        ((Nat.floor_le (by positivity : 0 ≤ 2 * P)).trans (mul_le_mul_of_nonneg_left hP₂ (by norm_num)))
  have hErr : (x / Y) * (L.card * (Q.card * ((2 * x ^ (2 : ℕ)) * (2 * B * x ^ (-6 : ℝ))))) ≤
      8 * B * x ^ (-1 : ℝ) := by
    have hr₀ : 0 ≤ x / Y := div_nonneg hx₀.le hY.le
    have hr₁ : x / Y ≤ 1 := (div_le_one hY).mpr hRef
    calc
      _ ≤ 1 * (x * ((2 * x ^ (2 : ℕ)) * ((2 * x ^ (2 : ℕ)) * (2 * B * x ^ (-6 : ℝ))))) := by
        gcongr
      _ = _ := by
        rw [show 1 * (x * ((2 * x ^ (2 : ℕ)) * ((2 * x ^ (2 : ℕ)) * (2 * B * x ^ (-6 : ℝ))))) =
          8 * B * (x ^ (5 : ℕ) * x ^ (-6 : ℝ)) by ring,
          ← Real.rpow_natCast, ← Real.rpow_add hx₀]
        norm_num
  have hComplex : smoothRootTypeIDiscrepancy w x r P Xb D ≤
      LpfBaselineRootPhases.typeILevelWeightedSum L Q W (LpfBaselineRootPhases.smoothedDiscrepancy w x) := by
    unfold smoothRootTypeIDiscrepancy LpfBaselineRootPhases.typeILevelWeightedSum
    apply Finset.sum_le_sum
    intro d _
    have hRe (k : ℕ) : (W k * LpfBaselineRootPhases.smoothedDiscrepancy w x k).re =
        fsixWindowWeight r P k * ((LpfBaselineRootPhases.smoothedCount w x k).re - Xb * (rho k : ℝ) / k) := by
      unfold W typeISieveModulusWeight
      rw [Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero,
        real_smoothed_discrepancy]
    simp_rw [← hRe, ← Complex.re_sum]
    exact Complex.abs_re_le_norm _
  refine hComplex.trans (h.trans ?_)
  have hMain : (M * x ^ (9 * ν / 64)) * Px + (M * x ^ (9 * ν / 64)) * Px ≤
      mainConst * x ^ (1 - 23 * ν / 64) := by
    rw [← add_mul]
    refine (mul_le_mul_of_nonneg_left hSpectral (by positivity)).trans_eq ?_
    unfold mainConst
    rw [show (M * x ^ (9 * ν / 64) + M * x ^ (9 * ν / 64)) *
        ((2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 - ν / 2)) =
        (2 * M * (2 : ℝ) ^ (1 / 4 : ℝ)) * (x ^ (9 * ν / 64) * x ^ (1 - ν / 2)) by ring,
      ← Real.rpow_add hx₀]
    congr 2
    ring
  refine (add_le_add hMain hErr).trans_eq ?_
  have hPower (v : ℝ) : x * x ^ v = x ^ (1 + v) := by rw [Real.rpow_add hx₀, Real.rpow_one]
  have hPower₁ : x * x ^ (-(23 * ν / 64)) = x ^ (1 - 23 * ν / 64) := by
    rw [hPower, sub_eq_add_neg]
  have hPower₂ : x * x ^ (-2 : ℝ) = x ^ (-1 : ℝ) := by rw [hPower]; norm_num
  conv_rhs =>
    unfold e
    rw [show x * (mainConst * x ^ (-(23 * ν / 64)) + (8 * B) * x ^ (-2 : ℝ)) =
      mainConst * (x * x ^ (-(23 * ν / 64))) + (8 * B) * (x * x ^ (-2 : ℝ)) by ring]
    rw [hPower₁, hPower₂]

end

end Conjectures.QuadraticPrimes.LpfNext
