import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SwitchSkewSpectral

-- Fixed-residue adaptation of SpectralLosses, SpectralInitial, SpectralInterval.
section SourceSpectralLosses

open Filter Finset Erdos287 Erdos287.ClassicalDI
open ClassicalDI.IntervalMean

namespace Pascal.Spectral

noncomputable section

theorem divisor_power {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  obtain ⟨r, hr⟩ := exists_nat_gt (2 / δ)
  have hr₀ : 0 < (r : ℝ) := (div_pos (by norm_num) hδ).trans hr
  have hrNat : 0 < r := by exact_mod_cast hr₀
  have hpow : 2 / (r : ℝ) ≤ δ := by
    apply (div_le_iff₀ hr₀).mpr
    simpa only [mul_comm] using ((div_le_iff₀ hδ).mp hr.le)
  refine ⟨(2 : ℝ) ^ ((2 : ℝ) ^ r), Real.one_le_rpow (by norm_num) (by positivity), ?_⟩
  intro n hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  exact (divisor_card_explicit r hrNat hn).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hpow) (by positivity))

theorem divisor_maximum_power {δ C : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hdiv : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ)
    {K : ℕ} (hK : 0 < K) :
    (divisorMaximum K : ℝ) ≤ C * (K : ℝ) ^ δ := by
  obtain ⟨n, hn, he⟩ := sup_mem_of_nonempty (f := fun n : ℕ => n.divisors.card)
    (show (Icc 1 K).Nonempty from ⟨1, mem_Icc.mpr ⟨le_rfl, hK⟩⟩)
  have hn' := mem_Icc.mp hn
  rw [show divisorMaximum K = n.divisors.card from he.symm]
  exact (hdiv n hn'.1).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn'.2) hδ) hC)

theorem one_add_log_le_power {δ t : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (ht : 1 ≤ t) :
    1 + Real.log t ≤ δ⁻¹ * t ^ δ := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht₀ δ)
  rw [Real.log_rpow ht₀] at h
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hδ).mpr (by nlinarith)

theorem constant_mul_rpow_eventually (C : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, C * x ^ a ≤ x ^ b := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop C] with x hx hC
  calc
    _ ≤ x ^ (b-a) * x ^ a := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = x ^ b := by rw [← Real.rpow_add (zero_lt_one.trans_le hx)]; congr 1; ring

theorem divisor_dyadic_eventually {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, 0 < n → (n : ℝ) ≤ x ^ (3 : ℕ) →
      (n.divisors.card : ℝ) ≤ x ^ δ := by
  obtain ⟨C, hC, hdiv⟩ := divisor_power (show 0 < δ/6 by positivity)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    constant_mul_rpow_eventually C (show δ/2 < δ by linarith)] with x hx hpay
  intro n hn hnX
  calc
    _ ≤ C * (n : ℝ) ^ (δ/6) := hdiv n hn
    _ ≤ C * (x ^ (3 : ℕ)) ^ (δ/6) := by gcongr
    _ = C * x ^ (δ/2) := by
      rw [← Real.rpow_natCast_mul (zero_le_one.trans hx)]
      congr 2
      push_cast
      ring
    _ ≤ _ := hpay

end

end Pascal.Spectral

end SourceSpectralLosses

section SourceSpectralInitial

/- The geometry and the interval estimate follow the corresponding
   Apache-2.0 Erdos287.ClassicalDI.IntervalMean declarations. -/

open Erdos287 Erdos287.ClassicalDI Erdos287.SpectralProbe
open ClassicalDI.IntervalMean
open Finset

namespace Pascal.Spectral

noncomputable section

set_option maxHeartbeats 1800000 in
private theorem initial_rectangle_geometry {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) (hn : ∀ n ∈ I, 0 < n) :
    ‖sourceGeometry hY L I (fun _ => 1) (fun n hnI => (hn n hnI).ne')‖ ≤
      (10 : ℝ)^15 * (4 * (divisorMaximum (initialModulus P Y) : ℝ) *
        (divisorMaximum (5 * (initialModulus P Y)^2) : ℝ) *
        ((I.card : ℝ) * I.card + initialModulus P Y) *
          (1 + Real.log (initialModulus P Y))^2) := by
  obtain ⟨a,b,rfl⟩ := hI
  let K := initialModulus P Y
  have hK : 0 < K := initialModulus_pos hP hY
  have hK₁ : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  by_cases hab : a ≤ b
  · let M := (Icc a b).card
    have hbox := Icc_rectangle_dyadic (zero_lt_one.trans_le hP) hab hIP
    have hm := complete_smooth_rectangle_mean (zero_lt_one.trans_le hY)
      hK hbox.1 hbox.1 M M hbox.2 hbox.2
    have hg := norm_sourceGeometry_le_product_divisors (zero_lt_one.trans_le hL)
      (zero_lt_one.trans_le hP) hY (Icc a b) hn hIP
    simp only [physicalRectangle_Icc_eq_smoothRectangle] at hg
    exact (hg.trans hm).trans
      (mul_le_mul_of_nonneg_left (rectangleBudget_bound hK M M) (by positivity))
  · have hz : sourceGeometry hY L (Icc a b) (fun _ => 1) (fun n hnI => (hn n hnI).ne')=0 := by
      unfold sourceGeometry physicalBilinear
      apply Finset.sum_eq_zero
      intro l hl
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro n hnI
      have hh := Finset.mem_Icc.mp n.property
      omega
    rw [hz,norm_zero]
    positivity

set_option maxHeartbeats 1800000 in
theorem interval_initial_power {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y),
      intervalSup L Y P (zero_lt_one.trans_le hY) ≤
        C * (2 * L * P * Y) ^ ε * P * (L+P+Y) := by
  let δ := ε / 5
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; linarith
  obtain ⟨D,hD,hdiv⟩ := divisor_power hδ
  let C₁ := 32 * (10 : ℝ)^15 * Real.exp 301200 * δ⁻¹
  let C₂ := (10 : ℝ)^15 * 4 * D^2 * (5 : ℝ)^δ * δ⁻¹^2 *
    (2000000 : ℝ)^ε * 2000000
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨1 + 16 * (C₁+C₂), by linarith, ?_⟩
  intro L P Y hL hP hY
  let X := 2*L*P*Y
  let K := initialModulus P Y
  let Y₀ := zero_lt_one.trans_le hY
  have hY₂ : 1 ≤ 2*Y := by linarith
  have hX₁ : 1 ≤ X := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hL) hP) hY
  have hX₀ := zero_lt_one.trans_le hX₁
  have hPX : P*Y ≤ X := by
    dsimp [X]
    nlinarith [mul_nonneg (show 0 ≤ 2*L-1 by linarith) (show 0 ≤ P*Y by positivity)]
  have hYX : 2*Y ≤ X := by
    have hLP := one_le_mul_of_one_le_of_one_le hL hP
    dsimp [X]
    nlinarith [mul_nonneg (sub_nonneg.mpr hLP) (show 0 ≤ Y by positivity)]
  have hK := initialModulus_pos hP hY
  have hK₁ : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hKX : (K : ℝ) ≤ 2000000 * X :=
    (initialModulus_bound hP hY).trans (mul_le_mul_of_nonneg_left hPX (by norm_num))
  apply intervalSup_le L Y Y₀ (zero_lt_one.trans_le hP)
  intro I hI hIP
  have hn (n : ℤ) (hnI : n ∈ I) : 0 < n := by
    exact_mod_cast (zero_lt_one.trans_le hP).trans_le (hIP n hnI).1
  have hnP (n : ℤ) (hnI : n ∈ I) : (n.natAbs : ℝ) ≤ 2 * P := by
    rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast (hn n hnI).le)]
    exact (hIP n hnI).2
  have hmean := mean_le_source_geometry (zero_lt_one.trans_le hL)
    (zero_lt_one.trans_le hP) hY I hn hnP
  have hg := initial_rectangle_geometry hL hP hY hI hIP hn
  have hA := interval_coefficientMass_le hP hI hIP
  have hM := initial_rectangle_size_bound hP hY (interval_card_le hP hI hIP)
  have hlogY : 1 + Real.log (2*Y) ≤ δ⁻¹ * X^ε := by
    apply (one_add_log_le_power hδ hδ₁ hY₂).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Real.rpow_le_rpow (by positivity) hYX hδ.le).trans
      (Real.rpow_le_rpow_of_exponent_le hX₁ (by dsimp [δ]; linarith))
  have ho : 1000000000000000 * Real.exp 301200 * (1 + Real.log (2*Y)) *
        (L+P) * ExchangeBudget.coefficientMass I (fun _ => 1) ≤
      C₁ * X^ε * P * (L+P+Y) := by
    have hlogY₀ : 0 ≤ 1 + Real.log (2*Y) := by linarith [Real.log_nonneg hY₂]
    have hA₀ := ExchangeBudget.coefficientMass_nonneg I (fun _ => 1)
    calc
      _ ≤ 1000000000000000 * Real.exp 301200 * (δ⁻¹ * X^ε) *
          (L+P+Y) * (2*P) := by
        gcongr 1000000000000000 * Real.exp 301200 * ?_ * ?_ * ?_
        linarith
      _ ≤ _ := by
        dsimp [C₁]
        nlinarith [show 0 ≤ (Real.exp 301200 * δ⁻¹ * X^ε) * P * (L+P+Y) by positivity]
  have hKlog : 1 + Real.log (K : ℝ) ≤ δ⁻¹ * (K : ℝ)^δ :=
    one_add_log_le_power hδ hδ₁ hK₁
  have hKd := divisor_maximum_power hδ.le (zero_le_one.trans hD) hdiv hK
  have hKd₂ := divisor_maximum_power hδ.le (zero_le_one.trans hD) hdiv
    (show 0 < 5*K^2 by positivity)
  have hKε : (K : ℝ)^ε ≤ (2000000 : ℝ)^ε * X^ε := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2000000) hX₀.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hKX hε.le
  have hgeo : ‖sourceGeometry hY L I (fun _ => 1) (fun n hnI => (hn n hnI).ne')‖ ≤
      C₂ * X^ε * P * (L+P+Y) := by
    have hlog₀ := Real.log_nonneg hK₁
    calc
      _ ≤ (10 : ℝ)^15 * (4 * (D * (K : ℝ)^δ) *
          (D * ((5 * K^2 : ℕ) : ℝ)^δ) * (2000000*P*(P+Y)) *
          (δ⁻¹ * (K : ℝ)^δ)^2) := by
        apply hg.trans
        change (10 : ℝ)^15 * (4 * (divisorMaximum K : ℝ) *
          (divisorMaximum (5*K^2) : ℝ) * ((I.card : ℝ)*I.card+K) *
          (1+Real.log (K : ℝ))^2) ≤ _
        gcongr
      _ = (10 : ℝ)^15 * 4 * D^2 * (5 : ℝ)^δ * δ⁻¹^2 *
          (K : ℝ)^ε * 2000000 * P * (P+Y) := by
        push_cast
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) (by positivity : 0 ≤ (K : ℝ)^2),
          ← Real.rpow_natCast_mul (Nat.cast_nonneg K)]
        norm_num
        have he : (K : ℝ)^ε = (K : ℝ)^δ * (K : ℝ)^(2*δ) * (K : ℝ)^δ * (K : ℝ)^δ := by
          have hK₀ := zero_lt_one.trans_le hK₁
          rw [← Real.rpow_add hK₀, ← Real.rpow_add hK₀, ← Real.rpow_add hK₀]
          congr 1
          dsimp [δ]
          ring
        rw [he]
        ring
      _ ≤ _ := by
        calc
          _ ≤ (10 : ℝ)^15 * 4 * D^2 * (5 : ℝ)^δ * δ⁻¹^2 *
              ((2000000 : ℝ)^ε * X^ε) * 2000000*P*(L+P+Y) := by gcongr; linarith
          _ = _ := by dsimp [C₂]; ring
  calc
    _ ≤ _ := hmean
    _ ≤ 16 * (C₁ * X^ε * P * (L+P+Y) + C₂ * X^ε * P * (L+P+Y)) :=
      mul_le_mul_of_nonneg_left (add_le_add ho hgeo) (by norm_num)
    _ = 16 * (C₁ + C₂) * X^ε * P * (L+P+Y) := by ring
    _ ≤ _ := by
      have hc : 16 * (C₁ + C₂) ≤ 1 + 16 * (C₁ + C₂) := by linarith
      dsimp [X]
      gcongr

end

end Pascal.Spectral

end SourceSpectralInitial

section SourceSpectralInterval

/- The interval exchange recursion follows the Apache-2.0 Erdos287
   interval mean argument, with the exponent and constants free. -/

open Erdos287 Erdos287.ClassicalDI
open ClassicalDI.IntervalMean
open Filter Finset
open scoped Topology

namespace Pascal.Spectral

noncomputable section

private def weight (ρ L P : ℝ) : ℝ := L ^ (2 - 2 * ρ) / P

private def lowerLevel (ρ L : ℝ) (i : Fin 18) : ℝ := (2 : ℝ) ^ i.val * L ^ (1 - 2 * ρ)

private theorem recursion_ratio_identity {ρ : ℝ} {L L' P : ℝ} (hL : 0 < L) (hLp : 0 < L') (hP : 0 < P) :
    (weight ρ L P / weight ρ L' P) ^ (1 / 2 : ℝ) * L' ^ (1 + 4 * ρ) =
      L ^ (1 + 4 * ρ) * (L' / L) ^ (5 * ρ) := by
  have hq : weight ρ L P / weight ρ L' P = (L / L') ^ (2 - 2 * ρ) := by
    unfold weight
    rw [Real.div_rpow hL.le hLp.le]
    field_simp
  rw [hq, ← Real.rpow_mul (div_nonneg hL.le hLp.le),
    show (2 - 2 * ρ) * (1 / 2) = 1 - ρ by ring,
    Real.div_rpow hL.le hLp.le, Real.div_rpow hLp.le hL.le]
  have heL : L ^ (1 + 4 * ρ) = L ^ (1 - ρ) * L ^ (5 * ρ) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have heLp : L' ^ (1 + 4 * ρ) = L' ^ (1 - ρ) * L' ^ (5 * ρ) := by
    rw [← Real.rpow_add hLp]
    congr 1
    ring
  rw [heL, heLp]
  field_simp

private theorem weight_pos {ρ : ℝ} {L P : ℝ} (hL : 0 < L) (hP : 0 < P) :
    0 < weight ρ L P :=
  div_pos (Real.rpow_pos_of_pos hL _) hP

private theorem recursion_power_decomposition {ρ : ℝ} {L : ℝ} (hL : 0 < L) :
    L ^ (2 - 2 * ρ) = L * L ^ (1 - 2 * ρ) := by
  calc
    _ = L ^ (1 + (1 - 2 * ρ)) := by congr 1; ring
    _ = L ^ (1 : ℝ) * L ^ (1 - 2 * ρ) := Real.rpow_add hL _ _
    _ = _ := by rw [Real.rpow_one]

private theorem recursion_center_identity {ρ : ℝ} {L P : ℝ} (hL : 0 < L) (hP : 0 < P) :
    P * weight ρ L P / L = L ^ (1 - 2 * ρ) := by
  unfold weight
  rw [recursion_power_decomposition hL]
  field_simp

private theorem weight_ge_one {ρ : ℝ} (hρ : ρ ≤ 1 / 2) {L P : ℝ} (hL : 1 ≤ L) (hP : 0 < P) (hPL : P ≤ L) :
    1 ≤ weight ρ L P := by
  apply (le_div_iff₀ hP).mpr
  have hpow : L ^ (1 : ℝ) ≤ L ^ (2 - 2 * ρ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  rw [Real.rpow_one] at hpow
  simpa only [one_mul] using hPL.trans hpow

private theorem weight_le_square {ρ : ℝ} (hρ : 0 < ρ) {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) :
    weight ρ L P ≤ L ^ (2 : ℕ) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hp : L ^ (2 - 2 * ρ) ≤ L ^ ((2 : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num; linarith)
  rw [Real.rpow_natCast] at hp
  exact (div_le_self (Real.rpow_nonneg hL0.le _) hP).trans hp

private theorem recursion_center_le_level {ρ : ℝ} (hρ : 0 < ρ) {L : ℝ} (hL : 1 ≤ L) : L ^ (1 - 2 * ρ) ≤ L := by
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hL (show 1 - 2 * ρ ≤ 1 by linarith)

private theorem weight_le_level_of_high {ρ : ℝ} {L P : ℝ} (hL : 0 < L) (hP : 0 < P)
    (hhigh : L ^ (1 - 2 * ρ) ≤ P) : weight ρ L P ≤ L := by
  apply (div_le_iff₀ hP).mpr
  rw [recursion_power_decomposition hL]
  exact mul_le_mul_of_nonneg_left hhigh hL.le

private theorem weight_mono {ρ : ℝ} (hρ : ρ ≤ 1 / 2) {L L' P : ℝ} (hLp : 0 < L') (hLL : L' ≤ L) (hP : 0 < P) :
    weight ρ L' P ≤ weight ρ L P := by
  unfold weight
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow hLp.le hLL (by linarith)) hP.le

private theorem recursion_logarithmic_bound {ρ : ℝ} (hρ : 0 < ρ) {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) :
    1 + Real.log (2 * weight ρ L P) ≤ 1 + 3 * Real.log (2 * L) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY0 := weight_pos (ρ := ρ) hL0 hP0
  have hy := Real.log_le_log hY0 (weight_le_square hρ hL hP)
  rw [Real.log_pow] at hy
  norm_num only [Nat.cast_ofNat] at hy
  have hlogL := Real.log_nonneg hL
  have hlog2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY0.ne',
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hL0.ne']
  linarith

private theorem lowerLevel_ge_frequency {ρ : ℝ} {L P : ℝ} (hL : 0 < L) (hP : 1 ≤ P)
    (hlow : P ≤ L ^ (1 - 2 * ρ)) (i : Fin 18) :
    1 ≤ lowerLevel ρ L i ∧ P ≤ lowerLevel ρ L i := by
  have hC0 : 0 ≤ L ^ (1 - 2 * ρ) := Real.rpow_nonneg hL.le _
  have hp : (1 : ℝ) ≤ 2 ^ i.val := one_le_pow₀ (by norm_num)
  have hc : L ^ (1 - 2 * ρ) ≤ lowerLevel ρ L i :=
    le_mul_of_one_le_left hC0 hp
  exact ⟨hP.trans (hlow.trans hc), hlow.trans hc⟩

private theorem lowerLevel_ratio_power {ρ : ℝ} (hρ : 0 < ρ) {L : ℝ} (hL : 0 < L) (i : Fin 18) :
    (lowerLevel ρ L i / L) ^ (5 * ρ) ≤
      exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ))) := by
  have hr : lowerLevel ρ L i / L = (2 : ℝ) ^ i.val * L ^ (-(2 * ρ)) := by
    have he : L ^ (1 - 2 * ρ) = L * L ^ (-(2 * ρ)) := by
      calc
        _ = L ^ (1 + (-(2 * ρ))) := by congr 1
        _ = L ^ (1 : ℝ) * L ^ (-(2 * ρ)) := Real.rpow_add hL _ _
        _ = _ := by rw [Real.rpow_one]
    unfold lowerLevel
    rw [he]
    field_simp
  have hi : (2 : ℝ) ^ i.val ≤ exchangeDyadicFactor := by
    unfold exchangeDyadicFactor
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [hr, Real.mul_rpow (by positivity) (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le]
  have he : -(2 * ρ) * (5 * ρ) = -(10 * ρ ^ (2 : ℕ)) := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hi (by positivity))
    (Real.rpow_nonneg hL.le _)

set_option maxHeartbeats 1800000 in
private theorem recursion_exchange_step {ρ L P A : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1 / 2) (hL1 : 1 ≤ L) (hA₀ : 0 ≤ A)
    (hshrink : ∀ i : Fin 18, lowerLevel ρ L i ≤ L / 2)
    (hcontract : exchangeConstant * (1 + 3 * Real.log (2 * L)) *
      exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ))) ≤ 1 / 2)
    (hadd : exchangeConstant * (1 + 3 * Real.log (2 * L)) * 3 ≤ (A / 2) * L ^ (4 * ρ))
    (hP : 1 ≤ P) (hPL : P ≤ L) (hlow : P ≤ L ^ (1 - 2 * ρ))
    (hsmaller : ∀ i : Fin 18,
      intervalSup (lowerLevel ρ L i) (weight ρ (lowerLevel ρ L i) P) P
          (weight_pos (zero_lt_one.trans_le (lowerLevel_ge_frequency
            (zero_lt_one.trans_le hL1) hP hlow i).1) (zero_lt_one.trans_le hP)) ≤
        A * (lowerLevel ρ L i) ^ (1 + 4 * ρ) * P) :
    intervalSup L (weight ρ L P) P
        (weight_pos (zero_lt_one.trans_le hL1) (zero_lt_one.trans_le hP)) ≤
      A * L ^ (1 + 4 * ρ) * P := by
  have hL0 : 0 < L := by linarith
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY1 := weight_ge_one hρ₁ hL1 hP0 hPL
  have hY0 := weight_pos (ρ := ρ) hL0 hP0
  have hC := exchangeConstant_pos
  have hDyadic : 0 ≤ exchangeDyadicFactor := by unfold exchangeDyadicFactor; positivity
  have hX : exchangeIntervalSup (L ^ (1 - 2 * ρ)) (weight ρ L P) P hY0 ≤
      (A * L ^ (1 + 4 * ρ) * P) *
        (exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ)))) := by
    apply exchangeIntervalSup_le
    intro i
    have hi := lowerLevel_ge_frequency hL0 hP hlow i
    have hi0 := zero_lt_one.trans_le hi.1
    have hiL : lowerLevel ρ L i ≤ L := by linarith [hshrink i]
    have hYi0 := weight_pos (ρ := ρ) hi0 hP0
    have hYiY := weight_mono (ρ := ρ) hρ₁ hi0 hiL hP0
    calc
      _ ≤ (weight ρ L P / weight ρ (lowerLevel ρ L i) P) ^ (1 / 2 : ℝ) *
          intervalSup (lowerLevel ρ L i) (weight ρ (lowerLevel ρ L i) P) P hYi0 :=
        intervalSup_scale_of_le _ hP0 hYi0 hYiY
      _ ≤ (weight ρ L P / weight ρ (lowerLevel ρ L i) P) ^ (1 / 2 : ℝ) *
          (A * (lowerLevel ρ L i) ^ (1 + 4 * ρ) * P) :=
        mul_le_mul_of_nonneg_left (hsmaller i) (Real.rpow_nonneg (by positivity) _)
      _ = A * ((weight ρ L P / weight ρ (lowerLevel ρ L i) P) ^
          (1 / 2 : ℝ) * (lowerLevel ρ L i) ^ (1 + 4 * ρ)) * P := by ring
      _ = A * (L ^ (1 + 4 * ρ) * (lowerLevel ρ L i / L) ^ (5 * ρ)) * P := by
        rw [recursion_ratio_identity hL0 hi0 hP0]
      _ ≤ A * (L ^ (1 + 4 * ρ) *
          (exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ))))) * P := by
        gcongr
        exact lowerLevel_ratio_power hρ hL0 i
      _ = _ := by ring
  have hF : 0 ≤ 1 + Real.log (2 * weight ρ L P) := by
    have := Real.log_nonneg (show 1 ≤ 2 * weight ρ L P by linarith)
    linarith
  have hrecursive : exchangeConstant * (1 + Real.log (2 * weight ρ L P)) *
      exchangeIntervalSup (L ^ (1 - 2 * ρ)) (weight ρ L P) P hY0 ≤
        (A / 2) * L ^ (1 + 4 * ρ) * P := by
    calc
      _ ≤ exchangeConstant * (1 + Real.log (2 * weight ρ L P)) *
          ((A * L ^ (1 + 4 * ρ) * P) *
            (exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ))))) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg hC.le hF)
      _ ≤ exchangeConstant * (1 + 3 * Real.log (2 * L)) *
          ((A * L ^ (1 + 4 * ρ) * P) *
            (exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ))))) := by
        apply mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (recursion_logarithmic_bound hρ hL1 hP) hC.le)
        positivity
      _ = (exchangeConstant * (1 + 3 * Real.log (2 * L)) *
          exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ)))) *
            (A * L ^ (1 + 4 * ρ) * P) := by ring
      _ ≤ (1 / 2 : ℝ) * (A * L ^ (1 + 4 * ρ) * P) :=
        mul_le_mul_of_nonneg_right hcontract (by positivity)
      _ = _ := by ring
  have hpayment : exchangeConstant * (1 + Real.log (2 * weight ρ L P)) *
      ((L + P + L ^ (1 - 2 * ρ)) * P) ≤ (A / 2) * L ^ (1 + 4 * ρ) * P := by
    have hcenter := recursion_center_le_level hρ hL1
    calc
      _ ≤ exchangeConstant * (1 + 3 * Real.log (2 * L)) * ((3 * L) * P) := by
        have hlog := recursion_logarithmic_bound hρ hL1 hP
        have hR : 0 ≤ exchangeConstant * (1 + 3 * Real.log (2 * L)) := by
          exact mul_nonneg hC.le (hF.trans hlog)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hlog hC.le)
          (mul_le_mul_of_nonneg_right (by linarith : L+P+L^(1-2*ρ) ≤ 3*L) (by positivity))
          (by positivity) hR
      _ = (exchangeConstant * (1 + 3 * Real.log (2 * L)) * 3) * L * P := by ring
      _ ≤ ((A/2) * L ^ (4 * ρ)) * L * P := by gcongr
      _ = _ := by
        rw [show L ^ (1+4*ρ) = L * L ^ (4*ρ) from by
          rw [Real.rpow_add hL0, Real.rpow_one]]
        ring
  have honce := interval_once_exchange hL1 hP hY1
  rw [recursion_center_identity hL0 hP0] at honce
  calc
    _ ≤ exchangeConstant * (1 + Real.log (2 * weight ρ L P)) *
        (((L + P + L ^ (1 - 2 * ρ)) * P) +
          exchangeIntervalSup (L ^ (1 - 2 * ρ)) (weight ρ L P) P hY0) := honce
    _ = exchangeConstant * (1 + Real.log (2 * weight ρ L P)) *
        ((L + P + L ^ (1 - 2 * ρ)) * P) +
        exchangeConstant * (1 + Real.log (2 * weight ρ L P)) *
          exchangeIntervalSup (L ^ (1 - 2 * ρ)) (weight ρ L P) P hY0 := by ring
    _ ≤ (A / 2) * L ^ (1 + 4 * ρ) * P +
        (A / 2) * L ^ (1 + 4 * ρ) * P := add_le_add hpayment hrecursive
    _ = _ := by ring

private theorem recursion_threshold {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1/2) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ L : ℝ, T ≤ L →
      (∀ i : Fin 18, lowerLevel ρ L i ≤ L / 2) ∧
      exchangeConstant * (1 + 3 * Real.log (2 * L)) *
        exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ))) ≤ 1/2 := by
  have he := exchangeConstant_pos
  have hDyadic : 0 ≤ exchangeDyadicFactor := by unfold exchangeDyadicFactor; positivity
  have ha : 0 < ρ ^ (2 : ℕ) := by positivity
  have ha₁ : ρ ^ (2 : ℕ) ≤ 1 := by nlinarith
  let K := exchangeConstant * (10 / ρ ^ (2 : ℕ)) * exchangeDyadicFactor ^ (5 * ρ)
  have hshrink := constant_mul_rpow_eventually (2 ^ (18 : ℕ) : ℝ)
    (show -(2 * ρ) < (0 : ℝ) by linarith)
  have hcontract := constant_mul_rpow_eventually (2*K)
    (show -(9 * ρ ^ (2 : ℕ)) < (0 : ℝ) by linarith)
  have hevt : ∀ᶠ L : ℝ in atTop, 2 ≤ L ∧
      (∀ i : Fin 18, lowerLevel ρ L i ≤ L/2) ∧
      exchangeConstant * (1 + 3 * Real.log (2 * L)) *
        exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ))) ≤ 1/2 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), hshrink, hcontract] with L hL hs hc
    have hL₁ : 1 ≤ L := by linarith
    have hL₀ : 0 < L := by linarith
    rw [Real.rpow_zero] at hs hc
    refine ⟨hL, ?_, ?_⟩
    · intro i
      have hi : (2 : ℝ) ^ i.val ≤ (2 : ℝ) ^ (17 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hh := mul_le_mul_of_nonneg_right hs hL₀.le
      rw [Real.rpow_neg hL₀.le] at hh
      have hp : L ^ (1-2*ρ) = L * (L ^ (2*ρ))⁻¹ := by
        rw [Real.rpow_sub hL₀, Real.rpow_one, div_eq_mul_inv]
      calc
        _ ≤ (2 : ℝ) ^ (17 : ℕ) * L ^ (1-2*ρ) :=
          mul_le_mul_of_nonneg_right hi (by positivity)
        _ ≤ _ := by rw [hp]; norm_num at hh ⊢; nlinarith only [hh]
    · calc
        _ ≤ exchangeConstant * ((10 / ρ ^ (2 : ℕ)) * L ^ (ρ ^ (2 : ℕ))) *
            exchangeDyadicFactor ^ (5 * ρ) * L ^ (-(10 * ρ ^ (2 : ℕ))) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (logarithmic_budget_le_power hL₁ ha ha₁) he.le)
            (Real.rpow_nonneg hDyadic _)) (Real.rpow_nonneg hL₀.le _)
        _ = K * L ^ (-(9 * ρ ^ (2 : ℕ))) := by
          have hpow : L ^ (ρ ^ (2 : ℕ)) * L ^ (-(10 * ρ ^ (2 : ℕ))) =
              L ^ (-(9 * ρ ^ (2 : ℕ))) := by
            rw [← Real.rpow_add hL₀]
            congr 1
            ring
          rw [← hpow]
          dsimp [K]
          ring
        _ ≤ _ := by linarith only [hc]
  obtain ⟨T,hT⟩ := eventually_atTop.mp hevt
  exact ⟨T,(hT T le_rfl).1, fun L hL => (hT L hL).2⟩

set_option maxHeartbeats 1800000 in
private theorem recursion_initial_payment {ρ A C T L P Y : ℝ}
    (hρ : 0 < ρ) (hA : C * (2 : ℝ)^ρ * (T+2) ≤ A) (hC : 0 ≤ C)
    (hL : 1 ≤ L) (hP : 1 ≤ P) (hPL : P ≤ L) (hY : 1 ≤ Y)
    (hY₁ : Y ≤ L ^ (2 : ℕ)) (hY₂ : Y ≤ T*L) :
    C * (2*L*P*Y)^ρ * P * (L+P+Y) ≤ A * L^(1+4*ρ) * P := by
  have hL₀ := zero_lt_one.trans_le hL
  have hpow : (2*L*P*Y)^ρ ≤ (2 : ℝ)^ρ * L^(4*ρ) := by
    calc
      _ ≤ (2 * L ^ (4 : ℕ)) ^ ρ := by
        apply Real.rpow_le_rpow (by positivity) _ hρ.le
        calc
          _ ≤ 2 * L * L * L^2 := by gcongr
          _ = _ := by ring
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),
          ← Real.rpow_natCast_mul hL₀.le]
        norm_num
  have hy : L+P+Y ≤ (T+2)*L := by nlinarith only [hPL,hY₂]
  calc
    _ ≤ C * ((2 : ℝ)^ρ * L^(4*ρ)) * P * ((T+2)*L) := by gcongr
    _ = (C * (2 : ℝ)^ρ * (T+2)) * L^(1+4*ρ) * P := by
      rw [Real.rpow_add hL₀, Real.rpow_one]
      ring
    _ ≤ _ := by gcongr
set_option maxHeartbeats 2000000 in
theorem interval_average_power {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1 / 5) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P), P ≤ L →
      intervalSup L (L ^ (2 : ℕ) / P) P
        (div_pos (pow_pos (zero_lt_one.trans_le hL) _) (zero_lt_one.trans_le hP)) ≤
        A * L ^ (1 + 5 * ρ) * P := by
  have hρhalf : ρ ≤ 1/2 := by linarith
  obtain ⟨C, hC, hinit⟩ := interval_initial_power hρ (by linarith)
  obtain ⟨T,hT,hlarge⟩ := recursion_threshold hρ hρhalf
  let A := 1 + C * (2 : ℝ)^ρ * (T+2) + 60 * exchangeConstant / ρ
  have he := exchangeConstant_pos
  have hbase : 0 ≤ C * (2 : ℝ)^ρ * (T+2) := by positivity
  have hbudget : 0 ≤ 60 * exchangeConstant / ρ := by positivity
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hAC : C * (2 : ℝ)^ρ * (T+2) ≤ A := by dsimp [A]; linarith
  have hAL : 30 * exchangeConstant / ρ ≤ A/2 := by
    dsimp [A]
    rw [show 60 * exchangeConstant / ρ = 2 * (30 * exchangeConstant / ρ) by ring]
    linarith
  have aux : ∀ k : ℕ, ∀ (L P : ℝ), ⌈L⌉₊ = k → ∀ (hL : 1 ≤ L) (hP : 1 ≤ P), P ≤ L →
      intervalSup L (weight ρ L P) P
        (weight_pos (zero_lt_one.trans_le hL) (zero_lt_one.trans_le hP)) ≤
        A * L^(1+4*ρ) * P := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro L P hk hL hP hPL
      have hL₀ := zero_lt_one.trans_le hL
      have hP₀ := zero_lt_one.trans_le hP
      have hY₁ := weight_ge_one hρhalf hL hP₀ hPL
      have hY₂ := weight_le_square hρ hL hP
      by_cases hsmall : L ≤ T
      · have hYL : weight ρ L P ≤ T * L :=
          hY₂.trans (by nlinarith [mul_le_mul_of_nonneg_right hsmall hL₀.le])
        exact (hinit hL hP hY₁).trans
          (recursion_initial_payment hρ hAC (by linarith) hL hP hPL hY₁ hY₂ hYL)
      by_cases hhigh : L ^ (1-2*ρ) ≤ P
      · have hYL : weight ρ L P ≤ T * L :=
          (weight_le_level_of_high hL₀ hP₀ hhigh).trans
          (le_mul_of_one_le_left hL₀.le (by linarith))
        exact (hinit hL hP hY₁).trans
          (recursion_initial_payment hρ hAC (by linarith) hL hP hPL hY₁ hY₂ hYL)
      have hTL := (lt_of_not_ge hsmall).le
      have hlow := (lt_of_not_ge hhigh).le
      obtain ⟨hshrink,hcontract⟩ := hlarge L hTL
      have hadd : exchangeConstant * (1 + 3 * Real.log (2 * L)) * 3 ≤
          (A/2) * L^(4*ρ) := by
        calc
          _ ≤ exchangeConstant * ((10/ρ) * L^ρ) * 3 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (logarithmic_budget_le_power hL hρ (by linarith)) he.le)
              (by norm_num)
          _ = (30 * exchangeConstant / ρ) * L^ρ := by ring
          _ ≤ _ := mul_le_mul hAL (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
            (by positivity) (by linarith)
      apply recursion_exchange_step hρ hρhalf hL (by linarith) hshrink hcontract hadd hP hPL hlow
      intro i
      have hi := lowerLevel_ge_frequency hL₀ hP hlow i
      have hdec : ⌈lowerLevel ρ L i⌉₊ < k := hk ▸
        ceil_rank_decreases (hT.trans hTL) (by linarith [hi.1]) (hshrink i)
      exact ih _ hdec _ _ rfl hi.1 hP hi.2
  refine ⟨A,hA, ?_⟩
  intro L P hL hP hPL
  have hL0 := zero_lt_one.trans_le hL
  have hP0 := zero_lt_one.trans_le hP
  have hY0 := weight_pos (ρ := ρ) hL0 hP0
  have hYle : weight ρ L P ≤ L ^ (2 : ℕ) / P := by
    apply div_le_div_of_nonneg_right _ hP0.le
    have hp := Real.rpow_le_rpow_of_exponent_le hL (show 2 - 2 * ρ ≤ (2 : ℝ) by linarith)
    simpa only [Real.rpow_two] using hp
  have hratio : (L ^ (2 : ℕ) / P) / weight ρ L P = L ^ (2 * ρ) := by
    have hpow : L ^ (2 : ℕ) = L ^ (2 - 2 * ρ) * L ^ (2 * ρ) := by
      calc
        _ = L ^ (2 : ℝ) := (Real.rpow_natCast _ _).symm
        _ = L ^ ((2 - 2 * ρ) + 2 * ρ) := by congr 1; ring
        _ = _ := Real.rpow_add hL0 _ _
    unfold weight
    rw [hpow]
    field_simp
  have hsqrt : ((L ^ (2 : ℕ) / P) / weight ρ L P) ^ (1 / 2 : ℝ) = L ^ ρ := by
    rw [hratio, ← Real.rpow_mul hL0.le, show (2 * ρ) * (1 / 2 : ℝ) = ρ by ring]
  calc
    _ ≤ ((L ^ (2 : ℕ) / P) / weight ρ L P) ^ (1 / 2 : ℝ) *
        intervalSup L (weight ρ L P) P hY0 := intervalSup_scale_of_le L hP0 hY0 hYle
    _ ≤ ((L ^ (2 : ℕ) / P) / weight ρ L P) ^ (1 / 2 : ℝ) *
        (A * L ^ (1 + 4 * ρ) * P) :=
      mul_le_mul_of_nonneg_left (aux ⌈L⌉₊ L P rfl hL hP hPL) (by positivity)
    _ = A * (L ^ ρ * L ^ (1 + 4 * ρ)) * P := by rw [hsqrt]; ring
    _ = _ := by rw [← Real.rpow_add hL0, show ρ+(1+4*ρ)=1+5*ρ by ring]

end

end Pascal.Spectral

end SourceSpectralInterval
