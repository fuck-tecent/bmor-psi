import Conjectures.QuadraticPrimes.LpfBaseline.LpfAnalyticRemainder
import Conjectures.QuadraticPrimes.LpfNext.TypeIRange

/-! The two reference scales satisfy the kernel bounds uniformly up to four thirds. -/

namespace Conjectures.QuadraticPrimes.LpfNext

open Filter MeasureTheory MeasureTheory.Measure Set
open LpfBaselineRootPhases LpfBaselineMatrices LpfBaselineDensity Matrix
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups SchwartzMap Topology ENNReal NNReal Pointwise

open private diagonalSkewFrame typeIFrameWindow realHeegnerMatrix rootLowerTranslation
  typeISieveHaarMass typeIActualLogWeight typei_actual_kernel_identification
  typei_log_loss_two_windows finite_point_reference_energy_nonnegative
  from Conjectures.QuadraticPrimes.LpfBaseline.LpfAnalyticRemainder

noncomputable section
local instance : MeasurableSpace RealSL2 := borel RealSL2
local instance : BorelSpace RealSL2 := ⟨rfl⟩

set_option maxHeartbeats 3200000 in

theorem centered_on_range_of_kernel {r ν θ : ℝ} (hθ : θ ≤ 4 / 3) (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (w : 𝓢(ℝ, ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2)
    (hKernelInput :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] {Y P Z₀ Z₁ Z₂ : ℝ},
      ∀ (hY : 1 ≤ Y) (hP : 1 ≤ P), 1 ≤ Z₀ → 1 ≤ Z₁ → 1 ≤ Z₂ → Y ≤ Z₀ * Z₁ * Z₂ →
      let D := diagonalSkewFrame (Y / P) (div_pos (zero_lt_one.trans_le hY) (zero_lt_one.trans_le hP))
      let W := typeIFrameWindow (typeIActualLogWeight r P) w Y
      let E₁ := finitePointReferenceEnergy q Z₁ ({()} : Finset Unit) (fun _ => D) (fun _ => 1)
      let E₂ := finitePointReferenceEnergy q Z₂ (quadraticRoots q)
        (fun p => realHeegnerMatrix (rootLowerTranslation p)) (fun _ => 1)
      ‖∑ p ∈ quadraticRoots q, centeredFrameTestKernel q (fun g => W (D * g))
        (D, realHeegnerMatrix (rootLowerTranslation p))‖ ≤
        (C * (1 + Real.log P) * Real.sqrt Y * (1 + Real.log Y) * Z₀ ^ (1 / 4 : ℝ) * (Z₁ * Z₂) ^ (ν / 64)) *
          (Real.sqrt E₁ * Real.sqrt E₂)):
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ P : ℝ, x ≤ P → P ≤ x ^ (θ : ℝ) →
      TypeISieveCenteredInputWithEnergy w x r P ν C := by
  let ε := ν / 64
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨A,hA,hKernel⟩ := hKernelInput
  obtain ⟨B,hB,hIdentity⟩ := typei_reference_identity_uniform_bound hε
  obtain ⟨C,hC,hRoots⟩ := typei_reference_roots_uniform_bound hε
  let L : ℝ := (1 + 3 / ε) ^ 2
  let K := A * L * Real.sqrt B * Real.sqrt C
  have hK : 0 ≤ K := by dsimp only [K,L]; positivity
  refine ⟨K,hK,?_⟩
  have hBig := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (40 : ℝ)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hIdentity, hBig] with x hx hId hxD
  intro P hxP hPx
  let D := ⌊x ^ (1 / 2 - ν)⌋₊
  let T := Finset.Ioc 0 D
  let Q := Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊
  let m := typeISieveHaarMass r P w
  refine ⟨m, ?_⟩
  intro Y hY
  let Yref := typeISieveReferenceScale x P ν
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hP := hx₁.trans hxP
  have hP₀ := zero_lt_one.trans_le hP
  have hPy : P ≤ Yref := by
    unfold Yref typeISieveReferenceScale
    have h := Real.one_le_rpow hx₁ (show 0 ≤ ν / 16 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * P by positivity), hP₀]
  have hP₂ : P ≤ x ^ (2 : ℕ) := hPx.trans (by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hθ]))
  have hYref : Yref ≤ x ^ (3 : ℕ) := by
    have h := (show (2 : ℝ) ≤ x ^ (1 / 2 : ℝ) by linarith only [hxD])
    change 2 * P * x ^ (ν / 16) ≤ _
    calc
      _ ≤ x ^ (1 / 2 : ℝ) * x ^ (θ : ℝ) * x ^ (ν / 16) := by gcongr
      _ = x ^ (1 / 2 + θ + ν / 16) := by rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
      _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num at *; linarith)
  have hY_cases : Y = x ∨ Y = Yref := by simpa only [Yref, Set.mem_insert_iff, Set.mem_singleton_iff] using hY
  have hXY : x ≤ Y := by rcases hY_cases with rfl | rfl; exacts [le_rfl, hxP.trans hPy]
  have hYx : Y ≤ x ^ (3 : ℕ) := by
    rcases hY_cases with rfl | rfl
    · rw [← Real.rpow_natCast]; simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁
        (by norm_num : (1 : ℝ) ≤ (3 : ℕ))
    · exact hYref
  have hY₁ := hx₁.trans hXY
  have hY₀ := zero_lt_one.trans_le hY₁
  have hExpD : 0 ≤ 1 / 2 - ν := by linarith only [hν']
  have hD : 1 ≤ D := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hx₁ hExpD)
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD₀ := zero_lt_one.trans_le hD₁
  have hdHalf : (D : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg hx₀.le _)).trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hν]))
  have hdSquare : (D : ℝ) * D ≤ x := by
    rw [← pow_two]
    have h := pow_le_pow_left₀ hD₀.le hdHalf 2
    rwa [← Real.rpow_mul_natCast hx₀.le, Nat.cast_ofNat, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one] at h
  have hdWide : (40 : ℝ) * D ≤ x := by
    have h := mul_le_mul hxD hdHalf hD₀.le (by positivity : 0 ≤ x ^ (1 / 2 : ℝ))
    rwa [← Real.rpow_add hx₀, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at h
  have hDx : (D : ℝ) ≤ x := (le_mul_of_one_le_left hD₀.le (by norm_num : (1 : ℝ) ≤ 40)).trans hdWide
  let R := Y / P
  have hR := div_pos hY₀ hP₀
  have hR₀ : (x ^ (2 : ℕ))⁻¹ ≤ R := by
    exact (inv_le_inv₀ (pow_pos hx₀ 2) hP₀).mpr hP₂ |>.trans
      (by simpa only [one_div] using div_le_div_of_nonneg_right hY₁ hP₀.le)
  have hR₁ : R ≤ x ^ (2 : ℕ) := by
    rcases hY_cases with he | he
    · have h := (div_le_one hP₀).mpr (he.symm ▸ hxP)
      exact h.trans (one_le_pow₀ hx₁)
    · have hEq : R = 2 * x ^ (ν / 16) := by
        rw [show R = Y / P from rfl,he]
        unfold Yref typeISieveReferenceScale
        field_simp [hP₀.ne']
      rw [hEq]
      calc
        _ ≤ x ^ (1 : ℕ) * x ^ (ν / 16) := by rw [pow_one]; gcongr
        _ = x ^ (1 + ν / 16) := by rw [pow_one, Real.rpow_add hx₀, Real.rpow_one]
        _ ≤ _ := by
          rw [← Real.rpow_two]
          exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hν'])
  let Z₀ := 1 + Y / (D : ℝ) ^ 2
  have hZ₀ : 1 ≤ Z₀ := le_add_of_nonneg_right (div_nonneg hY₀.le (sq_nonneg _))
  have hZ : Y ≤ Z₀ * (D : ℝ) * (D : ℝ) := by
    dsimp only [Z₀]
    rw [show (1 + Y / (D : ℝ) ^ 2) * D * D = Y + (D : ℝ) ^ 2 from by field_simp [hD₀.ne']; ring]
    exact le_add_of_nonneg_right (sq_nonneg _)
  let EL (q : ℕ) := finitePointReferenceEnergy q D ({()} : Finset Unit)
    (fun _ => diagonalSkewFrame R hR) (fun _ => 1)
  let ER (q : ℕ) := finitePointReferenceEnergy q D (quadraticRoots q)
    (fun p => realHeegnerMatrix (rootLowerTranslation p)) (fun _ => 1)
  have hdCard : T.card ≤ D := by simp [T, Nat.card_Ioc]
  have hL := hId D hD hdWide T hdCard R hR hR₀ hR₁
  have hRoots' : (∑ q ∈ T, ER q) ≤ (C * x ^ ε) * D := calc
    _ ≤ C * (D : ℝ) ^ (1 + ε) := hRoots D hD T Subset.rfl
    _ = (C * (D : ℝ) ^ ε) * (D : ℝ) := by rw [Real.rpow_add hD₀, Real.rpow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD₀.le hDx hε.le) hC.le) hD₀.le
  let Wq := typeISieveModulusWeight r P
  let F (q : ℕ) := typeIBasePointKernel Q Wq m w Y q
  have hFx (q : ℕ) (hq : q ∈ T) :
      ‖F q‖ ≤ (A * L * x ^ (3 * ε)) * Y ^ (1 / 2 : ℝ) * Z₀ ^ (1 / 4 : ℝ) *
        (Real.sqrt (EL q) * Real.sqrt (ER q)) := by
    let : NeZero q := ⟨(Finset.mem_Ioc.mp hq).1.ne'⟩
    have h := hKernel q hY₁ hP hZ₀ hD₁ hD₁ hZ
    have hEq := congrArg (fun z : ℂ => ‖z‖) (typei_actual_kernel_identification hr hr₂ hP₀ hY₀ w hw q)
    dsimp only at hEq h
    rw [norm_mul, Complex.norm_ofNat] at hEq
    have hPx₃ : P ≤ x ^ (3 : ℕ) := hP₂.trans (pow_le_pow_right₀ hx₁ (by norm_num))
    have hLog := typei_log_loss_two_windows hε hx₁ hP hY₁ hPx₃ hYx
    have he : (1 + Real.log P) * (1 + Real.log Y) * ((D : ℝ) * D) ^ ε ≤ L * x ^ (3 * ε) := calc
      _ ≤ L * x ^ (2 * ε) * x ^ ε :=
        mul_le_mul hLog (Real.rpow_le_rpow (by positivity) hdSquare hε.le) (by positivity) (by unfold L; positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hx₀]; congr 2; ring
    have h₀ : ‖F q‖ ≤ 4 * ‖F q‖ := by have h := norm_nonneg (F q); linarith only [h]
    apply h₀.trans
    apply hEq.trans_le
    apply h.trans
    rw [Real.sqrt_eq_rpow]
    calc
      _ = (A * (Y ^ (1 / 2 : ℝ) * Z₀ ^ (1 / 4 : ℝ)) * (Real.sqrt (EL q) * Real.sqrt (ER q))) *
          ((1 + Real.log P) * (1 + Real.log Y) * ((D : ℝ) * D) ^ ε) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)
  have hBnd := typeI_centered_sum_with_actual_reference_scales T EL ER F hD₀ hY₀ hP₀ hx₀
    (show 0 ≤ A * L * x ^ (3 * ε) by positivity) hB.le hC.le
    (fun q => finite_point_reference_energy_nonnegative q hD₁ _ _ _)
    (fun q => finite_point_reference_energy_nonnegative q hD₁ _ _ _)
    hFx hL hRoots'
  refine hBnd.trans ?_
  have hPower : x ^ (3 * ε) * x ^ ε ≤ x ^ (ν / 8) := by
    rw [← Real.rpow_add hx₀]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by change 3 * (ν / 64) + ν / 64 ≤ _; linarith only [hν])
  change (A * L * x ^ (3 * ε) * Real.sqrt B * Real.sqrt C * x ^ ε) *
    (typeIEnergyLoss D P Y * typeISpectralScale D Y (1 / 4)) ≤ _
  have hm := mul_le_mul_of_nonneg_left hPower hK
  refine mul_le_mul_of_nonneg_right ?_ (by unfold typeIEnergyLoss typeISpectralScale; positivity)
  calc
    _ = K * (x ^ (3 * ε) * x ^ ε) := by dsimp only [K]; ring
    _ ≤ _ := hm

theorem smooth_typeI_on_range {r ν θ : ℝ} (hθ : θ ≤ 4 / 3)
    (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hν : 0 < ν) (hν' : ν ≤ 1 / 100)
    (w : 𝓢(ℝ, ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (nhds 0) ∧ (∀ᶠ x : ℝ in atTop, e x ≤ x ^ (-(ν / 4))) ∧
      ∀ᶠ x : ℝ in atTop, ∀ P : ℝ, x ≤ P → P ≤ x ^ θ →
        smoothRootTypeIDiscrepancy w x r P ((∫ t, (w t).re) * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x * e x := by
  obtain ⟨C, hC, hInput⟩ := centered_on_range_of_kernel hθ hr hr₂ hν hν' w hw
    (typeI_finite_centered_kernel_from_reference hr hr₂
      (show 0 < ν / 64 by positivity) w hw)
  exact typeI_of_centered_on_range w hθ hr hν hν' hC hInput

end

end Conjectures.QuadraticPrimes.LpfNext
