import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart004
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart017
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart029
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart035
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart038
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart042
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart043

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Reduction.WindowBridge -/
section HarperUnit145
open MeasureTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in

lemma lineSqOf_window_eq_mul_chaosWindowShift (F : Ω → ArithmeticFunction ℂ)
    {x : ℝ} (hx : 1 < x) (σ n : ℝ) (ω : Ω) :
    (2 * Real.pi)⁻¹ * ∫ t in Set.Ioc n (n + 1), lineSqOf (1 / 2 + σ) F (⌊x⌋₊ + 1) ω t
      = (2 * Real.pi)⁻¹ * Real.log x * chaosWindowShift F x σ n ω := by
  have hlog : (0 : ℝ) < Real.log x := Real.log_pos hx
  have hcong : ∀ t : ℝ, lineSqOf (1 / 2 + σ) F (⌊x⌋₊ + 1) ω t
      = ‖randomEulerProduct F (⌊x⌋₊ + 1) (shiftLine σ t) ω‖ ^ 2 := fun _ => rfl
  rw [chaosWindowShift, intervalIntegral.integral_of_le (by linarith)]
  simp only [hcong]
  field_simp

lemma integral_rpow_lineSqOf_window_eq (F : Ω → ArithmeticFunction ℂ) (ν : Measure Ω)
    {x : ℝ} (hx : 2 ≤ x) (σ q n : ℝ) :
    (∫ ω, ((2 * Real.pi)⁻¹ * ∫ t in Set.Ioc n (n + 1),
        lineSqOf (1 / 2 + σ) F (⌊x⌋₊ + 1) ω t) ^ q ∂ν)
      = ((2 * Real.pi)⁻¹ * Real.log x) ^ q
        * ∫ ω, chaosWindowShift F x σ n ω ^ q ∂ν := by
  have hx1 : (1 : ℝ) < x := by linarith
  have hlog : (0 : ℝ) < Real.log x := Real.log_pos hx1
  have hc0 : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ * Real.log x := by
    have := Real.pi_pos
    positivity
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [lineSqOf_window_eq_mul_chaosWindowShift F hx1 σ n ω,
    Real.mul_rpow hc0 (chaosWindowShift_nonneg hx σ n ω)]

private lemma harper_reflect_integral {f : ℝ → ℝ} (hf : ∀ u, f (-u) = f u) (n : ℝ) :
    (∫ u in -(n + 1)..(-(n + 1) + 1), f u) = ∫ u in n..(n + 1), f u := by
  rw [show -(n + 1) + 1 = -n by ring]
  calc
    (∫ u in -(n + 1)..-n, f u) = ∫ u in n..(n + 1), f (-u) :=
      (intervalIntegral.integral_comp_neg (f := f) (a := n) (b := n + 1)).symm
    _ = _ := intervalIntegral.integral_congr (fun u _ => hf u)

set_option maxHeartbeats 1400000 in

lemma chaosWindowShift_neg_rademacher {Y : ℕ → Ω → ℂ} {ν : Measure Ω}
    (hY : IsRademacherPrimeValues Y ν) (x σ n : ℝ) :
    ∀ᵐ ω ∂ν, chaosWindowShift (fun ω => squarefreeExtension fun p => Y p ω) x σ
        (-(n + 1)) ω
      = chaosWindowShift (fun ω => squarefreeExtension fun p => Y p ω) x σ n ω := by
  filter_upwards [ae_forall_conj_eq_primesIco hY conj_eq_rademacherLaw 0 (⌊x⌋₊ + 1)] with ω hω
  have hrefl : ∀ h : ℝ,
      ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) (⌊x⌋₊ + 1)
          (shiftLine σ (-h)) ω‖
        = ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) (⌊x⌋₊ + 1)
            (shiftLine σ h) ω‖ := by
    intro h
    have hkey := norm_randomEulerProductIco_sqfree_heightLine_neg (X := Y) (y₀ := 0)
      (y₁ := ⌊x⌋₊ + 1) (σ := 1 / 2 + σ) (h := h) hω
    simpa only [randomEulerProductIco_zero, shiftLine, heightLine] using hkey
  apply congrArg ((Real.log x)⁻¹ * ·)
  apply harper_reflect_integral _ n
  exact fun h => congrArg (fun u : ℝ => u ^ 2) (hrefl h)

lemma exists_nat_window_eq_rademacher {Y : ℕ → Ω → ℂ} {ν : Measure Ω}
    (hY : IsRademacherPrimeValues Y ν) (x σ q : ℝ) (n : ℤ) :
    ∃ m : ℕ, (m : ℝ) ≤ |(n : ℝ)| ∧
      (∫ ω, chaosWindowShift (fun ω => squarefreeExtension fun p => Y p ω) x σ
          ((n : ℝ)) ω ^ q ∂ν)
        = ∫ ω, chaosWindowShift (fun ω => squarefreeExtension fun p => Y p ω) x σ
            ((m : ℝ)) ω ^ q ∂ν := by
  rcases le_or_gt 0 n with hn | hn
  · have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg hn)
      push_cast at h
      linarith
    refine ⟨n.toNat, ?_, ?_⟩
    · rw [hcast]
      exact le_abs_self _
    · rw [hcast]
  · have hm0 : (0 : ℤ) ≤ -n - 1 := by omega
    have hcast : (((-n - 1).toNat : ℕ) : ℝ) = -(n : ℝ) - 1 := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg hm0)
      push_cast at h
      linarith
    refine ⟨(-n - 1).toNat, ?_, ?_⟩
    · have habs : |(n : ℝ)| = -(n : ℝ) := abs_of_neg (by exact_mod_cast hn)
      rw [hcast, habs]
      linarith
    · have hne : (n : ℝ) = -((((-n - 1).toNat : ℕ) : ℝ) + 1) := by rw [hcast]; ring
      rw [hne]
      refine integral_congr_ae ?_
      filter_upwards [chaosWindowShift_neg_rademacher hY x σ
        ((((-n - 1).toNat : ℕ) : ℝ))] with ω hω
      rw [hω]

set_option maxHeartbeats 400000 in

theorem exists_const_integral_chaosWindowShift_rpow_le_int_rademacher_of_top :
    ∃ (D₀ : ℕ) (C cr : ℝ), 0 < C ∧ 0 < cr ∧
      ∀ (E₀ : ℝ) (d : ℕ), 0 ≤ E₀ → 10 * E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω), IsRademacherPrimeValues Y ν →
        ∀ (x σ η q : ℝ) (n : ℤ), x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
          |σ| * Real.log x ≤ η → 0 ≤ q → q ≤ 1 →
          harperWindowLevel cr |(n : ℝ)| ≤ Real.log (Real.log x) / 3 →
          (∫ ω, chaosWindowShift (fun ω => squarefreeExtension fun p => Y p ω) x σ
              ((n : ℝ)) ω ^ q ∂ν)
            ≤ C * ((⌈harperWindowLevel cr |(n : ℝ)|⌉₊ : ℝ) + 1) ^ 2
              * (1 + (1 - q) * Real.sqrt ((harperBlockCount D₀ x / 4 : ℕ) : ℝ)) ^ (-q) := by
  obtain ⟨D₁, C₁, cr, hC₁, hcr, HW₀⟩ :=
    exists_const_integral_chaosWindowShift_rpow_le_rademacher_of_top (Ω' := Ω)
  obtain ⟨D₂, C₂, hC₂, HU₀⟩ :=
    exists_const_integral_chaosUnitShift_rpow_le_rademacher_of_top (Ω := Ω)
  refine ⟨max D₁ D₂, max C₁ C₂, cr,
    lt_of_lt_of_le hC₁ (le_max_left _ _), hcr, ?_⟩
  intro E₀ d hE₀ hE₁
  obtain ⟨x₁, HW⟩ := HW₀ E₀ d hE₀ hE₁
  obtain ⟨x₂, HU⟩ := HU₀ E₀ d hE₀ hE₁
  refine ⟨max x₁ x₂, ?_⟩
  intro Y ν hY x σ η q n hx hσ0 hη0 hηE hσ hq0 hq1 hcut
  have hx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx₂ : x₂ ≤ x := le_trans (le_max_right _ _) hx
  
  have hDmono : ∀ D : ℕ, D ≤ max D₁ D₂ →
      (1 + (1 - q) * Real.sqrt ((harperBlockCount D x / 4 : ℕ) : ℝ)) ^ (-q)
        ≤ (1 + (1 - q) * Real.sqrt ((harperBlockCount (max D₁ D₂) x / 4 : ℕ) : ℝ)) ^ (-q) := by
    intro D hD
    have hcount : harperBlockCount (max D₁ D₂) x ≤ harperBlockCount D x := by
      simp only [harperBlockCount]; omega
    have hcast : ((harperBlockCount (max D₁ D₂) x / 4 : ℕ) : ℝ)
        ≤ ((harperBlockCount D x / 4 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_le_div_right hcount
    have hsq : Real.sqrt ((harperBlockCount (max D₁ D₂) x / 4 : ℕ) : ℝ)
        ≤ Real.sqrt ((harperBlockCount D x / 4 : ℕ) : ℝ) := Real.sqrt_le_sqrt hcast
    have hs0 : (0 : ℝ) ≤ Real.sqrt ((harperBlockCount (max D₁ D₂) x / 4 : ℕ) : ℝ) :=
      Real.sqrt_nonneg _
    refine Real.rpow_le_rpow_of_nonpos (by nlinarith) (by nlinarith) (by linarith)
  
  obtain ⟨m, hm, heq⟩ := exists_nat_window_eq_rademacher hY x σ q n
  rw [heq]
  have hlev : harperWindowLevel cr (m : ℝ) ≤ harperWindowLevel cr |(n : ℝ)| :=
    harperWindowLevel_mono hcr (Nat.cast_nonneg m) hm
  have hceil : ((⌈harperWindowLevel cr (m : ℝ)⌉₊ : ℕ) : ℝ)
      ≤ ((⌈harperWindowLevel cr |(n : ℝ)|⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast Nat.ceil_mono hlev
  have hKn : (1 : ℝ) ≤ ((⌈harperWindowLevel cr |(n : ℝ)|⌉₊ : ℕ) : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) ⌈harperWindowLevel cr |(n : ℝ)|⌉₊]
  have htarget0 : (0 : ℝ)
      ≤ (1 + (1 - q) * Real.sqrt ((harperBlockCount (max D₁ D₂) x / 4 : ℕ) : ℝ)) ^ (-q) :=
    Real.rpow_nonneg (by
      nlinarith [Real.sqrt_nonneg ((harperBlockCount (max D₁ D₂) x / 4 : ℕ) : ℝ)]) _
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · 
    have hzero : ∀ ω : Ω, chaosWindowShift
        (fun ω => squarefreeExtension fun p => Y p ω) x σ (((0 : ℕ) : ℝ)) ω
        = chaosUnitShift (fun ω => squarefreeExtension fun p => Y p ω) x σ ω := by
      intro ω
      rw [Nat.cast_zero, chaosWindowShift_zero]
    simp only [hzero]
    refine le_trans (HU Y ν hY x σ η q hx₂ hσ0 hη0 hηE hσ hq0 hq1) ?_
    have h1 := hDmono D₂ (le_max_right _ _)
    have h2 : C₂ ≤ max C₁ C₂ := le_max_right _ _
    have h3 : (1 : ℝ) ≤ ((⌈harperWindowLevel cr |(n : ℝ)|⌉₊ : ℝ) + 1) ^ 2 := by nlinarith
    have hmaxpos : (0 : ℝ) ≤ max C₁ C₂ := le_trans hC₂.le h2
    have h4 : C₂ ≤ max C₁ C₂ * ((⌈harperWindowLevel cr |(n : ℝ)|⌉₊ : ℝ) + 1) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left h3 hmaxpos]
    calc C₂ * (1 + (1 - q) * Real.sqrt ((harperBlockCount D₂ x / 4 : ℕ) : ℝ)) ^ (-q)
        ≤ C₂ * (1 + (1 - q)
            * Real.sqrt ((harperBlockCount (max D₁ D₂) x / 4 : ℕ) : ℝ)) ^ (-q) :=
          mul_le_mul_of_nonneg_left h1 hC₂.le
      _ ≤ max C₁ C₂ * ((⌈harperWindowLevel cr |(n : ℝ)|⌉₊ : ℝ) + 1) ^ 2
            * (1 + (1 - q)
              * Real.sqrt ((harperBlockCount (max D₁ D₂) x / 4 : ℕ) : ℝ)) ^ (-q) :=
          mul_le_mul_of_nonneg_right h4 htarget0
  · 
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hcutm : harperWindowLevel cr (m : ℝ) ≤ Real.log (Real.log x) / 3 := le_trans hlev hcut
    have hsub : harperDwExp D₁ cr (m : ℝ) - D₁ = ⌈harperWindowLevel cr (m : ℝ)⌉₊ := by
      rw [harperDwExp]; omega
    have hW := HW Y ν hY x σ η q (m : ℝ) hx₁ hσ0 hη0 hηE hσ hq0 hq1 hm1R hcutm
    rw [hsub] at hW
    refine le_trans hW ?_
    have h1 := hDmono D₁ (le_max_left _ _)
    have h2 : C₁ ≤ max C₁ C₂ := le_max_left _ _
    have hKm : (0 : ℝ) ≤ ((⌈harperWindowLevel cr (m : ℝ)⌉₊ : ℝ) + 1) := by
      linarith [Nat.cast_nonneg (α := ℝ) ⌈harperWindowLevel cr (m : ℝ)⌉₊]
    have hsqle : ((⌈harperWindowLevel cr (m : ℝ)⌉₊ : ℝ) + 1) ^ 2
        ≤ ((⌈harperWindowLevel cr |(n : ℝ)|⌉₊ : ℝ) + 1) ^ 2 := by nlinarith
    have hprod : C₁ * ((⌈harperWindowLevel cr (m : ℝ)⌉₊ : ℝ) + 1) ^ 2
        ≤ max C₁ C₂ * ((⌈harperWindowLevel cr |(n : ℝ)|⌉₊ : ℝ) + 1) ^ 2 := by nlinarith
    have hleft : (0 : ℝ) ≤ C₁ * ((⌈harperWindowLevel cr (m : ℝ)⌉₊ : ℝ) + 1) ^ 2 := by positivity
    calc C₁ * ((⌈harperWindowLevel cr (m : ℝ)⌉₊ : ℝ) + 1) ^ 2
          * (1 + (1 - q) * Real.sqrt ((harperBlockCount D₁ x / 4 : ℕ) : ℝ)) ^ (-q)
        ≤ C₁ * ((⌈harperWindowLevel cr (m : ℝ)⌉₊ : ℝ) + 1) ^ 2
            * (1 + (1 - q)
              * Real.sqrt ((harperBlockCount (max D₁ D₂) x / 4 : ℕ) : ℝ)) ^ (-q) :=
          mul_le_mul_of_nonneg_left h1 hleft
      _ ≤ max C₁ C₂ * ((⌈harperWindowLevel cr |(n : ℝ)|⌉₊ : ℝ) + 1) ^ 2
            * (1 + (1 - q)
              * Real.sqrt ((harperBlockCount (max D₁ D₂) x / 4 : ℕ) : ℝ)) ^ (-q) :=
          mul_le_mul_of_nonneg_right hprod htarget0

lemma integral_rpow_lineSqOf_window_nonneg (F : Ω → ArithmeticFunction ℂ) (ν : Measure Ω)
    (x σ q n : ℝ) :
    (0 : ℝ) ≤ ∫ ω, ((2 * Real.pi)⁻¹ * ∫ t in Set.Ioc n (n + 1),
        lineSqOf (1 / 2 + σ) F (⌊x⌋₊ + 1) ω t) ^ q ∂ν :=
  integral_nonneg fun ω => Real.rpow_nonneg
    (mul_nonneg (by positivity) (integral_lineSqOf_nonneg _ _ _)) q

lemma integral_rpow_lineSqOf_window_le_rademacher {Y : ℕ → Ω → ℂ} {ν : Measure Ω}
    (hY : IsRademacherPrimeValues Y ν) {σ q : ℝ} (hσ0 : 0 < 1 / 2 + σ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (x n : ℝ) :
    (∫ ω, ((2 * Real.pi)⁻¹ * ∫ t in Set.Ioc n (n + 1),
        lineSqOf (1 / 2 + σ) (fun ω => squarefreeExtension fun p => Y p ω) (⌊x⌋₊ + 1) ω t)
          ^ q ∂ν)
      ≤ ((2 * Real.pi)⁻¹ * ∫ ω, ‖randomEulerProduct
          (fun ω => squarefreeExtension fun p => Y p ω) (⌊x⌋₊ + 1) (shiftLine σ 0) ω‖ ^ 2 ∂ν)
        ^ q := by
  have hpi : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by
    have := Real.pi_pos
    positivity
  have hcong : ∀ (ω : Ω) (t : ℝ),
      lineSqOf (1 / 2 + σ) (fun ω => squarefreeExtension fun p => Y p ω) (⌊x⌋₊ + 1) ω t
        = ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) (⌊x⌋₊ + 1)
            (shiftLine σ t) ω‖ ^ 2 := fun _ _ => rfl
  simp only [hcong]
  have hZ0 : (0 : ℝ) ≤ ∫ ω, ‖randomEulerProduct
      (fun ω => squarefreeExtension fun p => Y p ω) (⌊x⌋₊ + 1) (shiftLine σ 0) ω‖ ^ 2 ∂ν :=
    integral_nonneg fun ω => by positivity
  have hsplit : ∀ ω : Ω, ((2 * Real.pi)⁻¹ * ∫ t in Set.Ioc n (n + 1),
      ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) (⌊x⌋₊ + 1)
        (shiftLine σ t) ω‖ ^ 2) ^ q
      = ((2 * Real.pi)⁻¹) ^ q * (∫ t in Set.Ioc n (n + 1),
        ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) (⌊x⌋₊ + 1)
          (shiftLine σ t) ω‖ ^ 2) ^ q := by
    intro ω
    exact Real.mul_rpow hpi (setIntegral_nonneg measurableSet_Ioc fun t _ => by positivity)
  rw [Real.mul_rpow hpi hZ0]
  calc (∫ ω, ((2 * Real.pi)⁻¹ * ∫ t in Set.Ioc n (n + 1),
        ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) (⌊x⌋₊ + 1)
          (shiftLine σ t) ω‖ ^ 2) ^ q ∂ν)
      = ((2 * Real.pi)⁻¹) ^ q * ∫ ω, (∫ t in Set.Ioc n (n + 1),
          ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) (⌊x⌋₊ + 1)
            (shiftLine σ t) ω‖ ^ 2) ^ q ∂ν := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall hsplit)
    _ ≤ ((2 * Real.pi)⁻¹) ^ q * (∫ ω, ‖randomEulerProduct
          (fun ω => squarefreeExtension fun p => Y p ω) (⌊x⌋₊ + 1) (shiftLine σ 0) ω‖ ^ 2
            ∂ν) ^ q :=
        mul_le_mul_of_nonneg_left
          (integral_rpow_setIntegral_normSq_shiftLine_le_rademacher hY (⌊x⌋₊ + 1) hσ0 n hq0 hq1)
          (Real.rpow_nonneg hpi q)

set_option maxHeartbeats 1000000 in

theorem exists_const_windowMaxMoment_le_rademacher_of_top :
    ∃ (D₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (E₀ : ℝ) (d : ℕ), 0 ≤ E₀ → 10 * E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω), IsRademacherPrimeValues Y ν →
        ∀ x σ η q : ℝ, x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
          |σ| * Real.log x ≤ η → 0 ≤ q → q ≤ 1 →
          windowMaxMoment (fun ω => squarefreeExtension fun p => Y p ω) x σ q ν
            ≤ C * ((2 * Real.pi)⁻¹ * Real.log x) ^ q
              * (1 + (1 - q) * Real.sqrt ((harperBlockCount D₀ x / 4 : ℕ) : ℝ)) ^ (-q) := by
  obtain ⟨D₀, C₀, cr, hC₀, hcr, HS₀⟩ :=
    exists_const_integral_chaosWindowShift_rpow_le_int_rademacher_of_top (Ω := Ω)
  obtain ⟨CM, hCM, hMert⟩ := exists_const_inv_log_mul_integral_normSq_shift_le_rademacher
  obtain ⟨A, hA0, hA⟩ := exists_const_harperWindowLevel_add_two_le hcr
  obtain ⟨Λ₃, hΛ₃1, hΛ₃⟩ := exists_threshold_harperWindowLevel_le 3 hcr
  set K : ℝ := max 1 CM / (C₀ * A ^ 2) with hKdef
  have hK0 : 0 < K := by rw [hKdef]; positivity
  obtain ⟨x₂, hx₂⟩ := exists_harperThreshold_of_blockCount
    ⌈max (max Λ₃ (16 * (K + 1) ^ 4)) 1⌉₊ 0
  refine ⟨D₀, C₀ * A ^ 2, by positivity, ?_⟩
  intro E₀ d hE₀ hE₁
  obtain ⟨x₁, HS⟩ := HS₀ E₀ d hE₀ hE₁
  refine ⟨max (max x₁ x₂) 2, ?_⟩
  intro Y ν hY x σ η q hx hσ0 hη0 hηE hσ hq0 hq1
  haveI := hY.isProbabilityMeasure
  have hxa : max x₁ x₂ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hxa
  obtain ⟨hxgt1, hLΛ, -⟩ := hx₂ x (le_trans (le_max_right _ _) hxa)
  have hσre : (0 : ℝ) < 1 / 2 + σ := by linarith
  have hlog : (0 : ℝ) < Real.log x := Real.log_pos hxgt1
  have hpi : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.2 (by linarith [Real.pi_pos])
  have hMx := hMert Ω Y ν hY x σ hx2 hσ0
  set L : ℝ := Real.log (Real.log x) with hLdef
  have hLbig : max (max Λ₃ (16 * (K + 1) ^ 4)) 1 ≤ L := le_trans (Nat.le_ceil _) hLΛ
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_right _ _) hLbig
  have hLΛ₃ : Λ₃ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLbig
  have hLK : 16 * (K + 1) ^ 4 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLbig
  have hs0 : (0 : ℝ) ≤ Real.sqrt L := Real.sqrt_nonneg L
  have hs : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
  have hs1 : (1 : ℝ) ≤ Real.sqrt L := by
    have h := Real.sqrt_le_sqrt hL1
    rwa [Real.sqrt_one] at h
  have hcountL : ((harperBlockCount D₀ x / 4 : ℕ) : ℝ) ≤ L := by
    have h1 : harperBlockCount D₀ x / 4 ≤ ⌊L⌋₊ := by
      simp only [harperBlockCount, ← hLdef]; omega
    have h2 : ((harperBlockCount D₀ x / 4 : ℕ) : ℝ) ≤ ((⌊L⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
    linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ L)]
  have hcs : Real.sqrt ((harperBlockCount D₀ x / 4 : ℕ) : ℝ) ≤ Real.sqrt L :=
    Real.sqrt_le_sqrt hcountL
  have hcs0 : (0 : ℝ) ≤ Real.sqrt ((harperBlockCount D₀ x / 4 : ℕ) : ℝ) := Real.sqrt_nonneg _
  set V : ℝ := 1 + (1 - q) * Real.sqrt ((harperBlockCount D₀ x / 4 : ℕ) : ℝ) with hVdef
  have hV1 : (1 : ℝ) ≤ V := by rw [hVdef]; nlinarith
  have hVL : V ≤ 1 + Real.sqrt L := by rw [hVdef]; nlinarith
  have hVinv : V ^ (-(1 : ℝ)) ≤ V ^ (-q) :=
    Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hVeq : V ^ (-(1 : ℝ)) = V⁻¹ := by
    rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ V), Real.rpow_one]
  have hVq0 : (0 : ℝ) < V ^ (-q) := Real.rpow_pos_of_pos (by linarith) _
  set Z : ℝ := ∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
    (⌊x⌋₊ + 1) (shiftLine σ 0) ω‖ ^ 2 ∂ν with hZdef
  have hZ0 : (0 : ℝ) ≤ Z := by
    rw [hZdef]
    exact integral_nonneg fun ω => by positivity
  have hZM : Z ≤ CM * Real.log x := by
    have h2 := mul_le_mul_of_nonneg_left hMx hlog.le
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlog), one_mul] at h2
    linarith
  set Pn : ℝ := ((2 * Real.pi)⁻¹ * Real.log x) ^ q with hPdef
  have hP0 : (0 : ℝ) < Pn := by
    rw [hPdef]
    exact Real.rpow_pos_of_pos (by positivity) _
  
  have hB : ∀ n : ℤ, (∫ ω, ((2 * Real.pi)⁻¹ * ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1),
      lineSqOf (1 / 2 + σ) (fun ω => squarefreeExtension fun p => Y p ω) (⌊x⌋₊ + 1) ω t)
        ^ q ∂ν) ≤ Pn * max 1 CM := by
    intro n
    refine le_trans (integral_rpow_lineSqOf_window_le_rademacher hY hσre hq0 hq1 x (n : ℝ)) ?_
    have h1 : ((2 * Real.pi)⁻¹ * Z) ^ q ≤ ((2 * Real.pi)⁻¹ * (CM * Real.log x)) ^ q :=
      Real.rpow_le_rpow (mul_nonneg hpi.le hZ0)
        (mul_le_mul_of_nonneg_left hZM hpi.le) hq0
    have hid : ((2 * Real.pi)⁻¹ * (CM * Real.log x)) ^ q = Pn * CM ^ q := by
      rw [hPdef, ← Real.mul_rpow (mul_nonneg hpi.le hlog.le) hCM.le]
      congr 1
      ring
    have h2 : CM ^ q ≤ max 1 CM := rpow_le_max_one hCM hq0 hq1
    have h3 : Pn * CM ^ q ≤ Pn * max 1 CM := mul_le_mul_of_nonneg_left h2 hP0.le
    rw [hid] at h1
    linarith
  
  set G : ℝ := K * (1 + Real.sqrt L) with hGdef
  have hG0 : 0 < G := by rw [hGdef]; positivity
  set N₀ : ℕ := ⌈G⌉₊ ^ 4 with hN₀def
  have hN₀R : (N₀ : ℝ) = ((⌈G⌉₊ : ℕ) : ℝ) ^ 4 := by rw [hN₀def]; push_cast; ring
  have hGceil : G ≤ ((⌈G⌉₊ : ℕ) : ℝ) := Nat.le_ceil G
  have hN₀G : G ^ 4 ≤ (N₀ : ℝ) := by
    rw [hN₀R]
    exact pow_le_pow_left₀ hG0.le hGceil 4
  have hceilG : ((⌈G⌉₊ : ℕ) : ℝ) ≤ G + 1 := (Nat.ceil_lt_add_one hG0.le).le
  have hGL : G + 1 ≤ (K + 1) * (2 * Real.sqrt L) := by
    rw [hGdef]
    nlinarith [hs1, hK0]
  have hsq4 : Real.sqrt L ^ 4 = L ^ 2 := by
    calc Real.sqrt L ^ 4 = (Real.sqrt L ^ 2) ^ 2 := by ring
      _ = L ^ 2 := by rw [hs]
  have hN₀L : (N₀ : ℝ) ≤ L ^ 3 := by
    have h0 : (0 : ℝ) ≤ ((⌈G⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : ((⌈G⌉₊ : ℕ) : ℝ) ≤ (K + 1) * (2 * Real.sqrt L) := by linarith
    have h1 : (N₀ : ℝ) ≤ ((K + 1) * (2 * Real.sqrt L)) ^ 4 := by
      rw [hN₀R]
      exact pow_le_pow_left₀ h0 hle 4
    have h2 : ((K + 1) * (2 * Real.sqrt L)) ^ 4 = 16 * (K + 1) ^ 4 * L ^ 2 := by
      have hexp : ((K + 1) * (2 * Real.sqrt L)) ^ 4
          = 16 * (K + 1) ^ 4 * Real.sqrt L ^ 4 := by ring
      rw [hexp, hsq4]
    have h3 : 16 * (K + 1) ^ 4 * L ^ 2 ≤ L ^ 3 := by
      have h := mul_le_mul_of_nonneg_right hLK (sq_nonneg L)
      calc 16 * (K + 1) ^ 4 * L ^ 2 ≤ L * L ^ 2 := h
        _ = L ^ 3 := by ring
    linarith
  have hcutN₀ : harperWindowLevel cr (N₀ : ℝ) ≤ L / 3 :=
    hΛ₃ L (N₀ : ℝ) hLΛ₃ (Nat.cast_nonneg _) hN₀L
  
  have hsmall : ∀ n : ℤ, |n| ≤ (N₀ : ℤ) →
      (|(n : ℝ)| + 1) ^ (-(1 : ℝ) / 4)
        * (∫ ω, ((2 * Real.pi)⁻¹ * ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1),
          lineSqOf (1 / 2 + σ) (fun ω => squarefreeExtension fun p => Y p ω) (⌊x⌋₊ + 1) ω t)
            ^ q ∂ν) ≤ C₀ * A ^ 2 * Pn * V ^ (-q) := by
    intro n hn
    have habs0 : (0 : ℝ) ≤ |(n : ℝ)| := abs_nonneg _
    have hnN : |(n : ℝ)| ≤ (N₀ : ℝ) := by
      have h : ((|n| : ℤ) : ℝ) ≤ ((N₀ : ℤ) : ℝ) := by exact_mod_cast hn
      rw [Int.cast_abs] at h
      push_cast at h ⊢
      linarith
    have hcutn : harperWindowLevel cr |(n : ℝ)| ≤ L / 3 :=
      le_trans (harperWindowLevel_mono hcr habs0 hnN) hcutN₀
    have hsharp := HS Y ν hY x σ η q n hx₁ hσ0 hη0 hηE hσ hq0 hq1 hcutn
    have hlvl0 : (0 : ℝ) ≤ harperWindowLevel cr |(n : ℝ)| := harperWindowLevel_nonneg _ _
    have hceil : ((⌈harperWindowLevel cr |(n : ℝ)|⌉₊ : ℕ) : ℝ)
        ≤ harperWindowLevel cr |(n : ℝ)| + 1 := (Nat.ceil_lt_add_one hlvl0).le
    have hpow : ((|(n : ℝ)| + 1) ^ ((1 : ℝ) / 8)) ^ 2 = (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast ((|(n : ℝ)| + 1) ^ ((1 : ℝ) / 8)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have hA8 : harperWindowLevel cr |(n : ℝ)| + 2 ≤ A * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 8) :=
      hA _ habs0
    have hlevel : (((⌈harperWindowLevel cr |(n : ℝ)|⌉₊ : ℕ) : ℝ) + 1) ^ 2
        ≤ A ^ 2 * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4) := by
      have h1 : ((⌈harperWindowLevel cr |(n : ℝ)|⌉₊ : ℕ) : ℝ) + 1
          ≤ A * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 8) := by linarith
      have h0 : (0 : ℝ) ≤ ((⌈harperWindowLevel cr |(n : ℝ)|⌉₊ : ℕ) : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) ⌈harperWindowLevel cr |(n : ℝ)|⌉₊]
      have hsq := pow_le_pow_left₀ h0 h1 2
      have hexp : (A * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 8)) ^ 2
          = A ^ 2 * ((|(n : ℝ)| + 1) ^ ((1 : ℝ) / 8)) ^ 2 := by ring
      rw [hexp, hpow] at hsq
      exact hsq
    have hIle : (∫ ω, chaosWindowShift
        (fun ω => squarefreeExtension fun p => Y p ω) x σ ((n : ℝ)) ω ^ q ∂ν)
        ≤ C₀ * (A ^ 2 * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4)) * V ^ (-q) :=
      le_trans hsharp
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlevel hC₀.le) hVq0.le)
    have hd0 : (0 : ℝ) ≤ (|(n : ℝ)| + 1) ^ (-(1 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
    have hcancel : (|(n : ℝ)| + 1) ^ (-(1 : ℝ) / 4) * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add (by positivity)]
      norm_num
    rw [integral_rpow_lineSqOf_window_eq (fun ω => squarefreeExtension fun p => Y p ω) ν hx2
      σ q ((n : ℝ)), ← hPdef]
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIle hP0.le) hd0
    refine le_trans h3 (le_of_eq ?_)
    calc (|(n : ℝ)| + 1) ^ (-(1 : ℝ) / 4)
          * (Pn * (C₀ * (A ^ 2 * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4)) * V ^ (-q)))
        = ((|(n : ℝ)| + 1) ^ (-(1 : ℝ) / 4) * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4))
            * (C₀ * A ^ 2 * Pn * V ^ (-q)) := by ring
      _ = C₀ * A ^ 2 * Pn * V ^ (-q) := by rw [hcancel]; ring
  
  have hM1 : (1 : ℝ) ≤ max 1 CM := le_max_left _ _
  have hCA0 : (0 : ℝ) < C₀ * A ^ 2 := by positivity
  have hVinv2 : (1 : ℝ) / (1 + Real.sqrt L) ≤ V ^ (-q) := by
    have h1 : V⁻¹ ≤ V ^ (-q) := by rw [← hVeq]; exact hVinv
    have h2 : (1 : ℝ) / (1 + Real.sqrt L) ≤ 1 / V :=
      one_div_le_one_div_of_le (by linarith) hVL
    rw [one_div V] at h2
    linarith
  have hNB : ((N₀ : ℝ) + 1) ^ (-(1 : ℝ) / 4) * (Pn * max 1 CM)
      ≤ C₀ * A ^ 2 * Pn * V ^ (-q) := by
    have hG4 : G ≤ ((N₀ : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
      have h1 : G ^ (4 : ℕ) ≤ (N₀ : ℝ) + 1 := by linarith [hN₀G]
      have h2 : (G ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤ ((N₀ : ℝ) + 1) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have h3 : (G ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = G := by
        rw [← Real.rpow_natCast G 4, ← Real.rpow_mul hG0.le]
        norm_num
      rw [h3] at h2
      exact h2
    have hneg : ((N₀ : ℝ) + 1) ^ (-(1 : ℝ) / 4) = (((N₀ : ℝ) + 1) ^ ((1 : ℝ) / 4))⁻¹ := by
      rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring,
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ (N₀ : ℝ) + 1)]
    have hinv : ((N₀ : ℝ) + 1) ^ (-(1 : ℝ) / 4) ≤ G⁻¹ := by
      rw [hneg]
      simpa [one_div] using one_div_le_one_div_of_le hG0 hG4
    have hkey : G⁻¹ * max 1 CM ≤ C₀ * A ^ 2 * V ^ (-q) := by
      have heq : G⁻¹ * max 1 CM = C₀ * A ^ 2 * (1 / (1 + Real.sqrt L)) := by
        rw [hGdef, hKdef]
        have hm0 : max 1 CM ≠ 0 := by positivity
        have hca : C₀ * A ^ 2 ≠ 0 := ne_of_gt hCA0
        have hsl : 1 + Real.sqrt L ≠ 0 := by positivity
        field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_left hVinv2 hCA0.le
    have hPk := mul_le_mul_of_nonneg_left hkey hP0.le
    have hstep : G⁻¹ * (Pn * max 1 CM) ≤ C₀ * A ^ 2 * Pn * V ^ (-q) := by
      have hid : G⁻¹ * (Pn * max 1 CM) = Pn * (G⁻¹ * max 1 CM) := by ring
      rw [hid]
      exact le_trans hPk (le_of_eq (by ring))
    exact le_trans (mul_le_mul_of_nonneg_right hinv (by positivity)) hstep
  exact windowMaxMoment_le_of_split_damped
    (fun n => integral_rpow_lineSqOf_window_nonneg _ ν x σ q _) hsmall hB hNB

lemma iSup_lineSqOf_window_log_le_windowMaxMoment_rademacher {Y : ℕ → Ω → ℂ} {ν : Measure Ω}
    (hY : IsRademacherPrimeValues Y ν) {y q : ℝ} (hy : 2 ≤ y) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (⨆ n : ℤ, (|(n : ℝ)| + 1) ^ (-(1 : ℝ) / 4)
        * ∫ ω, ((Real.log y)⁻¹ * ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1),
            lineSqOf (1 / 2) (fun ω => squarefreeExtension fun p => Y p ω) (⌊y⌋₊ + 1) ω t)
          ^ q ∂ν)
      ≤ ((Real.log y)⁻¹ * (2 * Real.pi)) ^ q
        * windowMaxMoment (fun ω => squarefreeExtension fun p => Y p ω) y 0 q ν := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlog : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  have hc0 : (0 : ℝ) ≤ (Real.log y)⁻¹ * (2 * Real.pi) := by positivity
  
  obtain ⟨E, hEdef⟩ : ∃ E : ℤ → ℝ, E = fun n : ℤ =>
      ∫ ω, ((2 * Real.pi)⁻¹ * ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1),
        lineSqOf (1 / 2) (fun ω => squarefreeExtension fun p => Y p ω) (⌊y⌋₊ + 1) ω t) ^ q ∂ν :=
    ⟨_, rfl⟩
  have hE0 : ∀ n : ℤ, (0 : ℝ) ≤ E n := by
    intro n
    rw [hEdef]
    simpa only [add_zero] using integral_rpow_lineSqOf_window_nonneg
      (fun ω => squarefreeExtension fun p => Y p ω) ν y 0 q (n : ℝ)
  have hEb : ∀ n : ℤ, E n ≤ ((2 * Real.pi)⁻¹ * ∫ ω, ‖randomEulerProduct
      (fun ω => squarefreeExtension fun p => Y p ω) (⌊y⌋₊ + 1) (shiftLine 0 0) ω‖ ^ 2 ∂ν) ^ q := by
    intro n
    rw [hEdef]
    simpa only [add_zero] using
      integral_rpow_lineSqOf_window_le_rademacher hY (σ := 0) (by norm_num) hq0 hq1 y (n : ℝ)
  
  obtain ⟨g, hgdef⟩ : ∃ g : ℤ → ℝ, g = fun n : ℤ => (|(n : ℝ)| + 1) ^ (-(1 : ℝ) / 4) * E n :=
    ⟨_, rfl⟩
  have hwm : windowMaxMoment (fun ω => squarefreeExtension fun p => Y p ω) y 0 q ν
      = ⨆ n : ℤ, g n := by
    rw [hgdef, hEdef, windowMaxMoment]
    simp only [add_zero]
  have hdamp : ∀ n : ℤ, (|(n : ℝ)| + 1) ^ (-(1 : ℝ) / 4) ≤ 1 := fun n =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg ((n : ℝ))]) (by norm_num)
  have hbdd : BddAbove (Set.range g) := by
    refine ⟨((2 * Real.pi)⁻¹ * ∫ ω, ‖randomEulerProduct
      (fun ω => squarefreeExtension fun p => Y p ω) (⌊y⌋₊ + 1) (shiftLine 0 0) ω‖ ^ 2 ∂ν) ^ q, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [hgdef]
    calc (|(n : ℝ)| + 1) ^ (-(1 : ℝ) / 4) * E n ≤ 1 * E n :=
          mul_le_mul_of_nonneg_right (hdamp n) (hE0 n)
      _ = E n := one_mul _
      _ ≤ _ := hEb n
  
  have hscale : ∀ I : ℝ, (Real.log y)⁻¹ * I
      = ((Real.log y)⁻¹ * (2 * Real.pi)) * ((2 * Real.pi)⁻¹ * I) := by
    intro I
    rw [mul_assoc, ← mul_assoc (2 * Real.pi), mul_inv_cancel₀ (ne_of_gt hπ), one_mul]
  have hterm : ∀ n : ℤ, (∫ ω, ((Real.log y)⁻¹ * ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1),
        lineSqOf (1 / 2) (fun ω => squarefreeExtension fun p => Y p ω) (⌊y⌋₊ + 1) ω t) ^ q ∂ν)
      = ((Real.log y)⁻¹ * (2 * Real.pi)) ^ q * E n := by
    intro n
    rw [hEdef, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [hscale (∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1),
      lineSqOf (1 / 2) (fun ω => squarefreeExtension fun p => Y p ω) (⌊y⌋₊ + 1) ω t)]
    exact Real.mul_rpow hc0 (mul_nonneg (by positivity)
      (integral_lineSqOf_nonneg (1 / 2) ((n : ℝ)) ((n : ℝ) + 1)))
  rw [hwm]
  refine ciSup_le fun n => ?_
  calc (|(n : ℝ)| + 1) ^ (-(1 : ℝ) / 4)
        * ∫ ω, ((Real.log y)⁻¹ * ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1),
            lineSqOf (1 / 2) (fun ω => squarefreeExtension fun p => Y p ω) (⌊y⌋₊ + 1) ω t)
          ^ q ∂ν
      = ((Real.log y)⁻¹ * (2 * Real.pi)) ^ q * g n := by rw [hterm n, hgdef]; ring
    _ ≤ ((Real.log y)⁻¹ * (2 * Real.pi)) ^ q * ⨆ m : ℤ, g m :=
        mul_le_mul_of_nonneg_left (le_ciSup hbdd n) (Real.rpow_nonneg hc0 q)

theorem exists_const_harper_upper_window_rademacher :
    ∃ (D₀ : ℕ) (x₀ C K c : ℝ) (y₀ : ℕ), 0 < C ∧ 0 ≤ K ∧ 0 < c ∧ 2 ≤ y₀ ∧
      ∀ (Y : ℕ → Ω → ℂ) (μ : Measure Ω), IsRademacherPrimeValues Y μ →
        ∀ (x : ℝ) (y : ℕ) (q : ℝ), y₀ ≤ y → x₀ ≤ (y : ℝ) →
          5 * (y : ℝ) * (1 + Real.log y) ^ 3 * Real.log y ≤ Real.sqrt x / 2 →
          2 / 3 ≤ q → q ≤ 1 →
          ∫ ω, ‖normalisedSum (fun ω => squarefreeExtension fun p => Y p ω) x ω‖ ^ (2 * q) ∂μ
            ≤ C * (1 + (1 - q)
                  * Real.sqrt ((harperBlockCount D₀ (y : ℝ) / 4 : ℕ) : ℝ)) ^ (-q)
              + C * (Real.log y ^ K * Real.exp (-c * Real.log x / Real.log y)) ^ q := by
  obtain ⟨C₁, K, c, y₀, hC₁, hK, hc, hy₀, hred⟩ := reduction_upper_max_rademacher (Ω := Ω)
  obtain ⟨D₀, C₂, hC₂, hwin₀⟩ :=
    exists_const_windowMaxMoment_le_rademacher_of_top (Ω := Ω)
  obtain ⟨x₁, hwin⟩ := hwin₀ 0 0 le_rfl (by norm_num)
  refine ⟨D₀, x₁, C₁ * (C₂ + 1), K, c, y₀, by positivity, hK, hc, hy₀, ?_⟩
  intro Y μ hY x y q hy₀y hx₁y hyx hq23 hq1
  have hy0N : (2 : ℕ) ≤ y := le_trans hy₀ hy₀y
  have hy2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy0N
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlog : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  have hq0 : (0 : ℝ) ≤ q := by linarith
  
  have hT0 : (0 : ℝ) ≤ (1 + (1 - q)
      * Real.sqrt ((harperBlockCount D₀ (y : ℝ) / 4 : ℕ) : ℝ)) ^ (-q) :=
    Real.rpow_nonneg (by positivity) _
  have herr0 : (0 : ℝ) ≤ (Real.log y ^ K * Real.exp (-c * Real.log x / Real.log y)) ^ q :=
    (Real.rpow_pos_of_pos
      (mul_pos (Real.rpow_pos_of_pos hlog _) (Real.exp_pos _)) q).le
  
  have hcancel : ((Real.log y)⁻¹ * (2 * Real.pi)) ^ q * ((2 * Real.pi)⁻¹ * Real.log y) ^ q
      = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show ((Real.log y)⁻¹ * (2 * Real.pi)) * ((2 * Real.pi)⁻¹ * Real.log y) = 1 by
        field_simp,
      Real.one_rpow]
  have hbridge := iSup_lineSqOf_window_log_le_windowMaxMoment_rademacher hY hy2 hq0 hq1
  have hw := hwin Y μ hY (y : ℝ) 0 0 q hx₁y le_rfl le_rfl le_rfl
    (by simp) hq0 hq1
  have hmain : (⨆ n : ℤ, (|(n : ℝ)| + 1) ^ (-(1 : ℝ) / 4)
        * ∫ ω, ((Real.log y)⁻¹ * ∫ t in Set.Ioc ((n : ℝ)) ((n : ℝ) + 1),
            lineSqOf (1 / 2) (fun ω => squarefreeExtension fun p => Y p ω)
              (⌊(y : ℝ)⌋₊ + 1) ω t) ^ q ∂μ)
      ≤ C₂ * (1 + (1 - q)
          * Real.sqrt ((harperBlockCount D₀ (y : ℝ) / 4 : ℕ) : ℝ)) ^ (-q) := by
    refine hbridge.trans ?_
    calc ((Real.log y)⁻¹ * (2 * Real.pi)) ^ q
          * windowMaxMoment (fun ω => squarefreeExtension fun p => Y p ω) (y : ℝ) 0 q μ
        ≤ ((Real.log y)⁻¹ * (2 * Real.pi)) ^ q
            * (C₂ * ((2 * Real.pi)⁻¹ * Real.log y) ^ q
              * (1 + (1 - q)
                * Real.sqrt ((harperBlockCount D₀ (y : ℝ) / 4 : ℕ) : ℝ)) ^ (-q)) :=
          mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg (by positivity) q)
      _ = C₂ * (1 + (1 - q)
            * Real.sqrt ((harperBlockCount D₀ (y : ℝ) / 4 : ℕ) : ℝ)) ^ (-q) := by
          rw [show ((Real.log y)⁻¹ * (2 * Real.pi)) ^ q
              * (C₂ * ((2 * Real.pi)⁻¹ * Real.log y) ^ q
                * (1 + (1 - q)
                  * Real.sqrt ((harperBlockCount D₀ (y : ℝ) / 4 : ℕ) : ℝ)) ^ (-q))
              = (((Real.log y)⁻¹ * (2 * Real.pi)) ^ q
                  * ((2 * Real.pi)⁻¹ * Real.log y) ^ q)
                * (C₂ * (1 + (1 - q)
                  * Real.sqrt ((harperBlockCount D₀ (y : ℝ) / 4 : ℕ) : ℝ)) ^ (-q)) from by ring,
            hcancel, one_mul]
  have hstep := hred Y μ hY x y q hy₀y hyx hq23 hq1
  have hprod := mul_le_mul_of_nonneg_left hmain hC₁.le
  linarith [hstep, hprod, mul_nonneg hC₁.le hT0,
    mul_nonneg (mul_nonneg hC₁.le hC₂.le) herr0]

set_option maxHeartbeats 400000 in

theorem reduction_lower_chaosShift_rademacher_uniform :
    ∃ (D₀ : ℕ) (c C V₀ : ℝ), 0 < c ∧ 0 < C ∧ 0 < V₀ ∧
      ∀ (E₀ : ℝ) (d : ℕ), 0 ≤ E₀ → 10 * E₀ ≤ Real.exp d →
      ∀ V : ℝ, V₀ ≤ V → 2 * V ≤ E₀ → ∃ x₀ : ℝ,
        ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω), IsRademacherPrimeValues Y ν →
          ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q ≤ 1 →
            c * ((∫ ω, chaosShift (fun ω => squarefreeExtension fun p => Y p ω) x
                    (4 * V / Real.log x) ω ^ q ∂ν) ^ (1 / (2 * q))
                  - C / Real.exp V
                      * (1 + (1 - q) * Real.sqrt ((harperBlockCount D₀ x / 4 : ℕ) : ℝ))
                          ^ (-(1 / 2) : ℝ)
                  - C / Real.sqrt (Real.log x))
              ≤ (∫ ω, ‖normalisedSum (fun ω => squarefreeExtension fun p => Y p ω) x ω‖
                  ^ (2 * q) ∂ν) ^ (1 / (2 * q)) := by
  obtain ⟨c, C, V₀, hc, hC, hV₀, H⟩ := reduction_lower_chaosShift_rademacher (Ω := Ω)
  obtain ⟨D₀, Cw, hCw, HW₀⟩ :=
    exists_const_windowMaxMoment_le_rademacher_of_top (Ω := Ω)
  have hM1 : (1 : ℝ) ≤ max 1 Cw := le_max_left _ _
  refine ⟨D₀, c, C * max 1 Cw, V₀, hc, by positivity, hV₀, ?_⟩
  intro E₀ d hE₀ hE₁ V hV hVE
  obtain ⟨xw, HW⟩ := HW₀ E₀ d hE₀ hE₁
  obtain ⟨x₀, Hx⟩ := H V hV
  refine ⟨max (max x₀ xw) 2, fun Y ν hY x q hx hq23 hq1 => ?_⟩
  have hxa : max x₀ xw ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hxa
  have hxw : xw ≤ x := le_trans (le_max_right _ _) hxa
  have hlog : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hV0 : (0 : ℝ) < V := lt_of_lt_of_le hV₀ hV
  have hq0 : (0 : ℝ) < q := by linarith
  have hr0 : (0 : ℝ) < 1 / (2 * q) := by positivity
  have hr1 : 1 / (2 * q) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  refine le_trans ?_ (Hx Y ν hY x q hx₀ hq23 hq1)
  
  set σ : ℝ := 2 * V / Real.log x with hσdef
  have hσ0 : (0 : ℝ) ≤ σ := by rw [hσdef]; positivity
  have hσx : |σ| * Real.log x ≤ 2 * V := by
    rw [abs_of_nonneg hσ0, hσdef, div_mul_cancel₀ _ (ne_of_gt hlog)]
  have hwmm := HW Y ν hY x σ (2 * V) q hxw hσ0 (by linarith) hVE hσx hq0.le hq1
  set Vc : ℝ := 1 + (1 - q) * Real.sqrt ((harperBlockCount D₀ x / 4 : ℕ) : ℝ) with hVcdef
  have hcs0 : (0 : ℝ) ≤ Real.sqrt ((harperBlockCount D₀ x / 4 : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hVc1 : (1 : ℝ) ≤ Vc := by rw [hVcdef]; nlinarith
  have hVc0 : (0 : ℝ) < Vc := by linarith
  have hpi : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.2 (by linarith [Real.pi_pos])
  have hpile : (2 * Real.pi)⁻¹ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hmul : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 :=
      inv_mul_cancel₀ (by linarith [Real.pi_pos] : (2 : ℝ) * Real.pi ≠ 0)
    nlinarith [mul_le_mul_of_nonneg_right h1 hpi.le]
  have hpi1 : ((2 * Real.pi)⁻¹) ^ q ≤ 1 := Real.rpow_le_one hpi.le hpile hq0.le
  have hlq0 : (0 : ℝ) < Real.log x ^ q := Real.rpow_pos_of_pos hlog _
  have hVq0 : (0 : ℝ) < Vc ^ (-q) := Real.rpow_pos_of_pos hVc0 _
  
  have hdiv : windowMaxMoment (fun ω => squarefreeExtension fun p => Y p ω) x σ q ν
      / Real.log x ^ q ≤ Cw * Vc ^ (-q) := by
    rw [div_le_iff₀ hlq0]
    refine le_trans hwmm ?_
    have hsplit : ((2 * Real.pi)⁻¹ * Real.log x) ^ q
        = ((2 * Real.pi)⁻¹) ^ q * Real.log x ^ q := Real.mul_rpow hpi.le hlog.le
    have hrest : (0 : ℝ) ≤ Cw * Real.log x ^ q * Vc ^ (-q) :=
      mul_nonneg (mul_nonneg hCw.le hlq0.le) hVq0.le
    rw [hsplit]
    calc Cw * (((2 * Real.pi)⁻¹) ^ q * Real.log x ^ q) * Vc ^ (-q)
        = ((2 * Real.pi)⁻¹) ^ q * (Cw * Real.log x ^ q * Vc ^ (-q)) := by ring
      _ ≤ 1 * (Cw * Real.log x ^ q * Vc ^ (-q)) := mul_le_mul_of_nonneg_right hpi1 hrest
      _ = Cw * Vc ^ (-q) * Real.log x ^ q := by ring
  
  have hwnn : (0 : ℝ) ≤ windowMaxMoment (fun ω => squarefreeExtension fun p => Y p ω) x σ q ν
      / Real.log x ^ q :=
    div_nonneg (windowMaxMoment_nonneg _ _ _ _ _) hlq0.le
  have hroot : (windowMaxMoment (fun ω => squarefreeExtension fun p => Y p ω) x σ q ν
      / Real.log x ^ q) ^ (1 / (2 * q)) ≤ max 1 Cw * Vc ^ (-(1 / 2) : ℝ) := by
    refine le_trans (Real.rpow_le_rpow hwnn hdiv hr0.le) ?_
    have hsplit : (Cw * Vc ^ (-q)) ^ (1 / (2 * q))
        = Cw ^ (1 / (2 * q)) * (Vc ^ (-q)) ^ (1 / (2 * q)) :=
      Real.mul_rpow hCw.le hVq0.le
    have hexp : (Vc ^ (-q)) ^ (1 / (2 * q)) = Vc ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_mul hVc0.le]
      congr 1
      field_simp
    have hCle : Cw ^ (1 / (2 * q)) ≤ max 1 Cw := rpow_le_max_one hCw hr0.le hr1
    rw [hsplit, hexp]
    exact mul_le_mul_of_nonneg_right hCle (Real.rpow_nonneg hVc0.le _)
  
  have hexpV : (0 : ℝ) < Real.exp V := Real.exp_pos V
  have hstep : C / Real.exp V
      * (windowMaxMoment (fun ω => squarefreeExtension fun p => Y p ω) x σ q ν
          / Real.log x ^ q) ^ (1 / (2 * q))
      ≤ C * max 1 Cw / Real.exp V * Vc ^ (-(1 / 2) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hroot (by positivity : (0 : ℝ) ≤ C / Real.exp V)
    refine le_trans h1 (le_of_eq ?_)
    ring
  have hsq : C / Real.sqrt (Real.log x) ≤ C * max 1 Cw / Real.sqrt (Real.log x) := by
    have hCM : C ≤ C * max 1 Cw := by nlinarith
    have hinv : (0 : ℝ) ≤ (Real.sqrt (Real.log x))⁻¹ := by positivity
    calc C / Real.sqrt (Real.log x) = C * (Real.sqrt (Real.log x))⁻¹ := by ring
      _ ≤ C * max 1 Cw * (Real.sqrt (Real.log x))⁻¹ := mul_le_mul_of_nonneg_right hCM hinv
      _ = C * max 1 Cw / Real.sqrt (Real.log x) := by ring
  exact mul_le_mul_of_nonneg_left (by linarith) hc.le

set_option maxHeartbeats 400000 in

theorem reduction_lower_chaosShift_rademacher_absorbed :
    ∃ c C₀ V₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ 0 < V₀ ∧
      ∀ V : ℝ, V₀ ≤ V → ∃ x₀ : ℝ,
        ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω), IsRademacherPrimeValues Y ν →
          ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q ≤ 1 →
            c * ((∫ ω, chaosShift (fun ω => squarefreeExtension fun p => Y p ω) x
                    (4 * V / Real.log x) ω ^ q ∂ν) ^ (1 / (2 * q))
                  - C₀ / Real.exp V
                      * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ))
              ≤ (∫ ω, ‖normalisedSum (fun ω => squarefreeExtension fun p => Y p ω) x ω‖
                  ^ (2 * q) ∂ν) ^ (1 / (2 * q)) := by
  obtain ⟨D₀, c, C, V₀, hc, hC, hV₀, H⟩ :=
    reduction_lower_chaosShift_rademacher_uniform (Ω := Ω)
  refine ⟨c, 3 * C, V₀, hc, by positivity, hV₀, ?_⟩
  intro V hV
  have hV0 : (0 : ℝ) ≤ V := le_trans hV₀.le hV
  have hd : 10 * (2 * V) ≤ Real.exp ((⌈20 * V⌉₊ : ℕ) : ℝ) := by
    have h1 : (20 : ℝ) * V ≤ ((⌈20 * V⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    linarith [Real.add_one_le_exp ((⌈20 * V⌉₊ : ℕ) : ℝ)]
  obtain ⟨x₁, Hx⟩ := H (2 * V) ⌈20 * V⌉₊ (by linarith) hd V hV le_rfl
  refine ⟨max x₁ (Real.exp (Real.exp (max (4 * V + 16) (4 * (D₀ : ℝ) + 16)))), ?_⟩
  intro Y ν hY x q hx hq23 hq1
  have hx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp (Real.exp (max (4 * V + 16) (4 * (D₀ : ℝ) + 16))) ≤ x :=
    le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hlogx : Real.exp (max (4 * V + 16) (4 * (D₀ : ℝ) + 16)) ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0).2 hxe
  have hlogx0 : (0 : ℝ) < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hlogx
  have hLmax : max (4 * V + 16) (4 * (D₀ : ℝ) + 16) ≤ Real.log (Real.log x) :=
    (Real.le_log_iff_exp_le hlogx0).2 hlogx
  have hL : 4 * V + 16 ≤ Real.log (Real.log x) := le_trans (le_max_left _ _) hLmax
  have hLD : 4 * (D₀ : ℝ) + 16 ≤ Real.log (Real.log x) := le_trans (le_max_right _ _) hLmax
  have hD₀0 : (0 : ℝ) ≤ (D₀ : ℝ) := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) < q := by linarith
  
  have hs0 : (0 : ℝ) ≤ Real.sqrt (Real.log (Real.log x)) := Real.sqrt_nonneg _
  have hW1 : (1 : ℝ) ≤ 1 + (1 - q) * Real.sqrt (Real.log (Real.log x)) := by nlinarith
  have hW0 : (0 : ℝ) < 1 + (1 - q) * Real.sqrt (Real.log (Real.log x)) := by linarith
  have hWle : 1 + (1 - q) * Real.sqrt (Real.log (Real.log x))
      ≤ 1 + Real.sqrt (Real.log (Real.log x)) := by nlinarith
  have hWr0 : (0 : ℝ) ≤ (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_nonneg hW0.le _
  have hhalf : ∀ z : ℝ, 0 ≤ z → z ^ (-(1 / 2) : ℝ) = (Real.sqrt z)⁻¹ := by
    intro z hz
    rw [Real.rpow_neg hz, ← Real.sqrt_eq_rpow]
  
  have hfl : Real.log (Real.log x) - 1 < (⌊Real.log (Real.log x)⌋₊ : ℝ) :=
    Nat.sub_one_lt_floor _
  have hnN : 4 * D₀ + 15 ≤ ⌊Real.log (Real.log x)⌋₊ := by
    have h : ((4 * D₀ + 15 : ℕ) : ℝ) ≤ ((⌊Real.log (Real.log x)⌋₊ : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  have hcnt : Real.log (Real.log x) ≤ 16 * ((harperBlockCount D₀ x / 4 : ℕ) : ℝ) := by
    have hnat : 4 * ⌊Real.log (Real.log x)⌋₊
        ≤ 16 * (harperBlockCount D₀ x / 4) + 4 * D₀ + 12 := by
      simp only [harperBlockCount]
      omega
    have hcast : (4 : ℝ) * ((⌊Real.log (Real.log x)⌋₊ : ℕ) : ℝ)
        ≤ 16 * ((harperBlockCount D₀ x / 4 : ℕ) : ℝ) + 4 * (D₀ : ℝ) + 12 := by
      exact_mod_cast hnat
    linarith
  set Wc : ℝ := 1 + (1 - q) * Real.sqrt ((harperBlockCount D₀ x / 4 : ℕ) : ℝ) with hWcdef
  have hcs0 : (0 : ℝ) ≤ Real.sqrt ((harperBlockCount D₀ x / 4 : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hWc1 : (1 : ℝ) ≤ Wc := by rw [hWcdef]; nlinarith
  have hWc0 : (0 : ℝ) < Wc := by linarith
  have hsq16 : Real.sqrt (Real.log (Real.log x))
      ≤ 4 * Real.sqrt ((harperBlockCount D₀ x / 4 : ℕ) : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hcnt
    rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
      show Real.sqrt 16 = 4 from by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
  have hW4 : 1 + (1 - q) * Real.sqrt (Real.log (Real.log x)) ≤ 4 * Wc := by
    rw [hWcdef]
    nlinarith
  
  have hWconv : Wc ^ (-(1 / 2) : ℝ)
      ≤ 2 * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ) := by
    have hsc0 : (0 : ℝ) < Real.sqrt Wc := Real.sqrt_pos.2 hWc0
    have hsW0 : (0 : ℝ) < Real.sqrt (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) :=
      Real.sqrt_pos.2 hW0
    have hroot : Real.sqrt (1 + (1 - q) * Real.sqrt (Real.log (Real.log x)))
        ≤ 2 * Real.sqrt Wc := by
      have h := Real.sqrt_le_sqrt hW4
      rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 from by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    rw [hhalf _ hWc0.le, hhalf _ hW0.le]
    have hinv := one_div_le_one_div_of_le hsW0 hroot
    rw [one_div, one_div] at hinv
    have hid : (2 * Real.sqrt Wc)⁻¹ = 2⁻¹ * (Real.sqrt Wc)⁻¹ := by
      rw [mul_inv]
    rw [hid] at hinv
    linarith
  
  have hsqrtL : Real.sqrt (Real.log (Real.log x)) ≤ Real.log (Real.log x) / 4 := by
    have hle : Real.log (Real.log x) ≤ (Real.log (Real.log x) / 4) ^ 2 := by nlinarith
    have h := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (by linarith)] at h
  have hsqrtlogx : Real.sqrt (Real.log x) = Real.exp (Real.log (Real.log x) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlogx0]
    congr 1
    ring
  have hV0 : (0 : ℝ) ≤ V := le_trans hV₀.le hV
  have hev : Real.exp V * (1 + Real.sqrt (Real.log (Real.log x))) ≤ Real.sqrt (Real.log x) := by
    have hq1' : Real.exp V ≤ Real.exp (Real.log (Real.log x) / 4) :=
      Real.exp_le_exp.2 (by linarith)
    have hq2 : 1 + Real.sqrt (Real.log (Real.log x))
        ≤ Real.exp (Real.log (Real.log x) / 4) := by
      have := Real.add_one_le_exp (Real.log (Real.log x) / 4)
      linarith
    have hpos1 : (0 : ℝ) < Real.exp (Real.log (Real.log x) / 4) := Real.exp_pos _
    calc Real.exp V * (1 + Real.sqrt (Real.log (Real.log x)))
        ≤ Real.exp (Real.log (Real.log x) / 4)
            * Real.exp (Real.log (Real.log x) / 4) := by
          refine mul_le_mul hq1' hq2 (by linarith) hpos1.le
      _ = Real.exp (Real.log (Real.log x) / 2) := by
          rw [← Real.exp_add]; ring_nf
      _ = Real.sqrt (Real.log x) := hsqrtlogx.symm
  have hsq0 : (0 : ℝ) < Real.sqrt (Real.log x) := lt_of_lt_of_le (by positivity) hev
  have hcollar : C / Real.sqrt (Real.log x)
      ≤ C / Real.exp V
        * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ) := by
    have hmono : (1 + Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ)
        ≤ (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hW0 hWle (by norm_num)
    have hsr : Real.sqrt (1 + Real.sqrt (Real.log (Real.log x)))
        ≤ 1 + Real.sqrt (Real.log (Real.log x)) := by
      have h := Real.sqrt_le_sqrt (show (1 : ℝ) + Real.sqrt (Real.log (Real.log x))
        ≤ (1 + Real.sqrt (Real.log (Real.log x))) ^ 2 by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at h
    have hsrpos : (0 : ℝ) < Real.sqrt (1 + Real.sqrt (Real.log (Real.log x))) :=
      Real.sqrt_pos.2 (by linarith)
    have hgoal : Real.exp V * Real.sqrt (1 + Real.sqrt (Real.log (Real.log x)))
        ≤ Real.sqrt (Real.log x) :=
      le_trans (mul_le_mul_of_nonneg_left hsr (Real.exp_pos V).le) hev
    have hstep : C / Real.sqrt (Real.log x)
        ≤ C / Real.exp V * (1 + Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ) := by
      have hrw : C / Real.exp V * (Real.sqrt (1 + Real.sqrt (Real.log (Real.log x))))⁻¹
          = C / (Real.exp V * Real.sqrt (1 + Real.sqrt (Real.log (Real.log x)))) := by
        field_simp
      rw [hhalf _ (by linarith : (0 : ℝ) ≤ 1 + Real.sqrt (Real.log (Real.log x))), hrw,
        div_le_div_iff₀ hsq0 (by positivity)]
      exact mul_le_mul_of_nonneg_left hgoal hC.le
    exact hstep.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  
  have hkey : C / Real.exp V * Wc ^ (-(1 / 2) : ℝ) + C / Real.sqrt (Real.log x)
      ≤ 3 * C / Real.exp V
        * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hWconv (by positivity : (0 : ℝ) ≤ C / Real.exp V)
    have hid : C / Real.exp V
          * (2 * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ))
        + C / Real.exp V
          * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ)
        = 3 * C / Real.exp V
          * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-(1 / 2) : ℝ) := by ring
    linarith [hcollar]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hc.le)
    (Hx Y ν hY x q hx₁ hq23 hq1)

theorem exists_const_integral_chaosWindowShift_rpow_le_int_rademacher (E₀ : ℝ)
    (hE₀ : 0 ≤ E₀) (d : ℕ) (hE₁ : 10 * E₀ ≤ Real.exp d) :
    ∃ (D₀ : ℕ) (x₀ C cr : ℝ), 0 < C ∧ 0 < cr ∧
      ∀ (Y : ℕ → Ω → ℂ) (ν : Measure Ω), IsRademacherPrimeValues Y ν →
        ∀ (x σ η q : ℝ) (n : ℤ), x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
          |σ| * Real.log x ≤ η → 0 ≤ q → q ≤ 1 →
          harperWindowLevel cr |(n : ℝ)| ≤ Real.log (Real.log x) / 3 →
          (∫ ω, chaosWindowShift (fun ω => squarefreeExtension fun p => Y p ω) x σ
              ((n : ℝ)) ω ^ q ∂ν)
            ≤ C * ((⌈harperWindowLevel cr |(n : ℝ)|⌉₊ : ℝ) + 1) ^ 2
              * (1 + (1 - q) * Real.sqrt ((harperBlockCount D₀ x / 4 : ℕ) : ℝ)) ^ (-q) := by
  obtain ⟨D₀, C, cr, hC, hcr, H⟩ :=
    exists_const_integral_chaosWindowShift_rpow_le_int_rademacher_of_top (Ω := Ω)
  obtain ⟨x₀, H⟩ := H E₀ d hE₀ hE₁
  exact ⟨D₀, x₀, C, cr, hC, hcr, H⟩

end RMF
end HarperUnit145

/- Source: RMF.Reduction.RademacherPaleyZygmund -/
section HarperUnit146
open MeasureTheory

namespace RMF

theorem rpow_div_rpow_le_integral_rpow_of_bounds_rademacher {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsRademacherPrimeValues Y ν) (y : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) (L : ℝ → Set Ω') (hLmeas : ∀ t, MeasurableSet (L t))
    (hSmeas : MeasurableSet {q : Ω' × ℝ | q.1 ∈ L q.2}) {T : Set ℝ} (hTm : MeasurableSet T)
    (hTfin : volume T ≠ ⊤)
    {q N Dn : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hN0 : 0 < N) (hDn0 : 0 < Dn)
    (hN : N ≤ ∫ ω, (∫ t in T, Set.indicator (L t)
        (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
          (shiftLine σ t) ω‖ ^ 2) ω) ∂ν)
    (hD : (∫ ω, (∫ t in T, Set.indicator (L t)
        (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
          (shiftLine σ t) ω‖ ^ 2) ω) ^ 2 ∂ν) ≤ Dn) :
    N ^ (2 - q) / Dn ^ (1 - q)
      ≤ ∫ ω, (∫ t in T, Set.indicator (L t)
          (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
            (shiftLine σ t) ω‖ ^ 2) ω) ^ q ∂ν := by
  haveI : IsProbabilityMeasure ν := hY.isProbabilityMeasure
  exact rpow_div_rpow_le_integral_rpow_of_bounds_of_integrable y L hTm hTfin
    (integrable_uncurry_indicator_normSq_rademacher hY y (by linarith) L hLmeas hSmeas hTfin)
    (ae_forall_norm_indicator_normSq_shiftLine_sqfree_le hY y hσ L)
    hq0 hq1 hN0 hDn0 hN hD

lemma forty_mul_le_exp_floor_log_add_six {V : ℝ} (hV : 1 ≤ V) :
    40 * V ≤ Real.exp (((⌊Real.log V⌋₊ : ℕ) : ℝ) + 6) := by
  have hbase := four_mul_le_exp_floor_log_add_three hV
  have hsplit : Real.exp (((⌊Real.log V⌋₊ : ℕ) : ℝ) + 6)
      = Real.exp (((⌊Real.log V⌋₊ : ℕ) : ℝ) + 3) * Real.exp 3 := by
    rw [← Real.exp_add]
    ring_nf
  have hpos : (0 : ℝ) < Real.exp (((⌊Real.log V⌋₊ : ℕ) : ℝ) + 3) := Real.exp_pos _
  rw [hsplit]
  nlinarith [ten_le_exp_three, hbase, hpos]

theorem exists_le_integral_restricted_normSq_harper_data_rademacher :
    ∃ (B₀ : ℕ) (a₀ α Bs : ℝ), 0 < α ∧ blockSlope 125 ≤ Bs ∧
      ∀ B : ℕ, B₀ ≤ B → ∀ V : ℝ, 1 ≤ V → ∃ x₀ : ℝ,
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsRademacherPrimeValues Y ν →
        ∀ (x σ a : ℝ) (T : Set ℝ),
          x₀ ≤ x → 1 < x → (B : ℝ) + 2 ≤ Real.log (Real.log x) →
          0 ≤ σ → σ * Real.log x ≤ 4 * V → a₀ ≤ a →
          MeasurableSet T → volume T ≠ ⊤ → T ⊆ Set.Icc (1 / 3 : ℝ) (1 / 2) →
            (volume T).toReal
                * (α * min 1 (a / Real.sqrt
                    (((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ))))
                * Real.exp (((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ) - 64)
              ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                    (fun m ω => ∑ p ∈ primeBlockSub (harperTheta B x) m,
                      localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y (p : ℕ) ω))
                    (harperBarrierTop B (Real.exp 3 * V) x)
                    (fun j => -a - Bs * j) (fun j => a + j + harperHf j))
                  (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
                    (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ t) ω‖ ^ 2) ω)
                  ∂ν := by
  obtain ⟨D₀, a₀, α, Bs, Tsh, c, hD₀, hα, hBs, hTsh, hcpos, H⟩ :=
    exists_le_integral_restricted_normSq_numerator_rademacher
  refine ⟨max D₀ ⌈2 * Tsh⌉₊, a₀, α, Bs, hα, hBs, ?_⟩
  intro B hB V hV
  obtain ⟨x₀, H⟩ := H (B + 2)
    (le_trans (le_trans (le_max_left _ _) hB) (by omega)) (⌊Real.log V⌋₊ + 6)
  refine ⟨x₀, ?_⟩
  intro Ω' _ Y ν hY x σ a T hx hx1 hxΛ hσ0 hσ4 ha hT hTfin hTsub
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hΛ0 : (0 : ℝ) ≤ Real.log (Real.log x) := by linarith
  have hθeq : harperOffset (B + 2) x = harperTheta B x := harperOffset_eq_harperTheta B hΛ0
  have hθB : (B : ℝ) + 1 ≤ harperTheta B x := le_harperTheta hΛ0
  
  have hTshB : 2 * Tsh ≤ (B : ℝ) := by
    have hcl : (2 : ℝ) * Tsh ≤ ((⌈2 * Tsh⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have hcb : ((⌈2 * Tsh⌉₊ : ℕ) : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hB
    linarith
  
  have hheight : ∀ t ∈ T, 0 < 2 * t
      ∧ (2 * t) ^ 2 ≤ Real.exp (c / 2 * Real.exp (harperOffset (B + 2) x / 10))
      ∧ Tsh ≤ 2 * t * Real.exp (harperOffset (B + 2) x) := by
    intro t ht
    obtain ⟨htl, htu⟩ := Set.mem_Icc.1 (hTsub ht)
    refine ⟨by linarith, ?_, ?_⟩
    · have h1 : (2 * t) ^ 2 ≤ 1 := by nlinarith
      have h2 : (1 : ℝ) ≤ Real.exp (c / 2 * Real.exp (harperOffset (B + 2) x / 10)) :=
        Real.one_le_exp (by positivity)
      linarith
    · rw [hθeq]
      have heθ : 2 * Tsh + 2 ≤ Real.exp (harperTheta B x) := by
        have := Real.add_one_le_exp (harperTheta B x)
        linarith
      have hkey : (2 : ℝ) / 3 * (2 * Tsh + 2) ≤ 2 * t * Real.exp (harperTheta B x) :=
        mul_le_mul (by linarith) heθ (by linarith) (by linarith)
      linarith
  have hsrc := H Ω' Y ν hY x σ (4 * V) a T harperHf hx hσ0
    (by rw [abs_of_nonneg hσ0]; exact hσ4)
    (by push_cast; linarith [forty_mul_le_exp_floor_log_add_six hV])
    ha hT hTfin hheight (fun j _ _ => abs_harperHf_le j)
  rw [hθeq, harperBlockCount_sub_eq_harperBarrierTop_exp_three B hV x] at hsrc
  rwa [blockCutoff_harperN hx1 hxΛ]

theorem exists_le_integral_rpow_harper_data_rademacher :
    ∃ (a₀ α Bs : ℝ), 0 < α ∧ blockSlope 125 ≤ Bs ∧ ∀ κ : ℝ, 0 ≤ κ → ∃ B₀ : ℕ,
      ∀ B : ℕ, B₀ ≤ B →
      ∀ (Ω' : Type*) [MeasurableSpace Ω'], ∃ E : ℝ, 0 < E ∧
        ∀ V : ℝ, 1 ≤ V → ∃ Λ₀ x₀ : ℝ,
        ∀ (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'), IsRademacherPrimeValues Y ν →
        ∀ (σ a q m x : ℝ) (T : Set ℝ),
          x₀ ≤ x → 1 < x → 3 ≤ x → Λ₀ ≤ Real.log (Real.log x) →
          (B : ℝ) + 2 ≤ Real.log (Real.log x) →
          6 * (B : ℝ) + 3 * Real.log V + 49 ≤ Real.log (Real.log x) →
          4 * V * (4 * Real.exp (2 * (B : ℝ) + 6) + 7) ≤ Real.log x →
          0 < σ → σ ≤ 1 / 2 → σ * Real.log x = 4 * V →
          MeasurableSet T → T ⊆ Set.Icc (1 / 3 : ℝ) (1 / 2) → volume T ≠ ⊤ →
          0 < (volume T).toReal →
          a₀ ≤ a → 1 ≤ a → 0 ≤ m → m ≤ Real.sqrt (Real.log (Real.log x)) →
          m * (1 - q) ≤ 1 → a ≤ m + κ * Real.log 2 →
          0 < q → q < 1 → 1 ≤ q * Real.sqrt (Real.log (Real.log x)) →
            ((volume T).toReal
                  * (α * min 1 (a / Real.sqrt
                      (((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ))))
                  * Real.exp (((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ) - 64)) ^ (2 - q)
                / ((6 + 2 / Real.log 2) * (E * Real.exp (2 * a) * (1 / σ) ^ 2
                    / (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ 2)) ^ (1 - q)
              ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                    (fun m ω => ∑ p ∈ primeBlockSub (harperTheta B x) m,
                      localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y (p : ℕ) ω))
                    (harperBarrierTop B (Real.exp 3 * V) x)
                    (fun j => -a - Bs * j) (fun j => a + j + harperHf j))
                  (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
                    (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ t) ω‖ ^ 2) ω)
                  ^ q ∂ν := by
  obtain ⟨B₁, a₀, α, Bs, hα, hBs, HN⟩ :=
    exists_le_integral_restricted_normSq_harper_data_rademacher
  refine ⟨a₀, α, Bs, hα, hBs, ?_⟩
  intro κ hκ
  obtain ⟨B₂, HD⟩ :=
    integral_sq_setIntegral_indicator_normSq_harper_data_le_rademacher κ Bs hκ hBs
  refine ⟨max B₁ B₂, ?_⟩
  intro B hB Ω' _
  obtain ⟨E, hE, HD⟩ := HD B (le_trans (le_max_right _ _) hB) Ω'
  refine ⟨E, hE, ?_⟩
  intro V hV
  have hV0 : (0 : ℝ) < V := by linarith
  have he3 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
  have hVV' : V ≤ Real.exp 3 * V := by nlinarith
  have hV1' : (1 : ℝ) ≤ Real.exp 3 * V := le_trans hV hVV'
  have hlogV' : Real.log (Real.exp 3 * V) = Real.log V + 3 := by
    rw [Real.log_mul (Real.exp_ne_zero 3) hV0.ne', Real.log_exp]
    ring
  obtain ⟨x₀, HN⟩ := HN B (le_trans (le_max_left _ _) hB) V hV
  obtain ⟨Λ₀, HD⟩ := HD V (Real.exp 3 * V) hV hVV' le_rfl
  refine ⟨Λ₀, x₀, ?_⟩
  intro Y ν hY σ a q m x T hx hx1 hx3 hΛ₀ hxΛ hΛcnt hfarwin hσ0 hσhalf hσeq hTm hTsub
    hTfin hT0 ha₀ ha1 hm0 hmΛ hmq ham hq0 hq1 hqΛ
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hlogV : (0 : ℝ) ≤ Real.log V := Real.log_nonneg hV
  have hΛ0 : (0 : ℝ) ≤ Real.log (Real.log x) := by linarith
  have hσ4 : σ * Real.log x ≤ 4 * V := le_of_eq hσeq
  
  have hΛ6' : (B : ℝ) + Real.log (Real.exp 3 * V) + 6 ≤ Real.log (Real.log x) := by
    rw [hlogV']
    linarith
  have hle' := floor_log_add_three_le_harperN hV1' hxΛ hΛ6'
  have hbge := barrierTop_ge_data hV1' hxΛ hle'
  rw [hlogV'] at hbge
  have hb0R : (0 : ℝ) < ((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ) := by linarith
  have hsq0 : (0 : ℝ) < Real.sqrt (((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ)) :=
    Real.sqrt_pos.2 hb0R
  
  have hnum := HN Ω' Y ν hY x σ a T hx hx1 hxΛ hσ0.le hσ4 ha₀ hTm hTfin hTsub
  have hden := HD Y ν hY σ a q m x T hx1 hx3 hΛ₀ (by rw [hlogV']; linarith) hfarwin hσ0 hσhalf
    hσeq hTm hTsub ha1 hm0 hmΛ hmq ham (by linarith) hq1.le hqΛ
  
  have hXmeas : ∀ (t : ℝ) (m : ℕ), Measurable (fun ω => ∑ p ∈ primeBlockSub (harperTheta B x) m,
      localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y (p : ℕ) ω)) := fun t m =>
    Finset.measurable_sum _ fun p _ => (measurable_localLogAdd _).comp (hY.measurable (p : ℕ) p.2)
  
  have hminpos : (0 : ℝ)
      < min 1 (a / Real.sqrt (((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ))) :=
    lt_min one_pos (by positivity)
  have hNpos : (0 : ℝ) < (volume T).toReal
      * (α * min 1 (a / Real.sqrt (((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ))))
      * Real.exp (((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ) - 64) := by positivity
  have hWpos : (0 : ℝ) < 1 + (1 - q) * Real.sqrt (Real.log (Real.log x)) := by
    nlinarith [Real.sqrt_nonneg (Real.log (Real.log x))]
  have hDpos : (0 : ℝ) < (6 + 2 / Real.log 2) * (E * Real.exp (2 * a) * (1 / σ) ^ 2
      / (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ 2) := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact rpow_div_rpow_le_integral_rpow_of_bounds_rademacher hY
    (blockCutoff (harperTheta B x) (harperN B x)) hσ0.le _
    (fun t => measurableSet_barrierEvent (hXmeas t) _ _ _)
    (measurableSet_prod_barrierEventAdd hY (harperTheta B x) σ
      (harperBarrierTop B (Real.exp 3 * V) x) _ _)
    hTm hTfin hq0 hq1 hNpos hDpos hnum hden

lemma log_div_le_exp_barrierTop_sub_rademacher {B : ℕ} {V x : ℝ} (hV : 1 ≤ V) (hx1 : 1 < x)
    (hx : (B : ℝ) + 2 ≤ Real.log (Real.log x))
    (hle : ⌊Real.log (Real.exp 3 * V)⌋₊ + 3 ≤ harperN B x) :
    Real.log x / (V * Real.exp ((B : ℝ) + 73))
      ≤ Real.exp (((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ) - 64) := by
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hV0 : (0 : ℝ) < V := by linarith
  have he3 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
  have hV1' : (1 : ℝ) ≤ Real.exp 3 * V := by nlinarith
  have hlogV' : Real.log (Real.exp 3 * V) = Real.log V + 3 := by
    rw [Real.log_mul (Real.exp_ne_zero 3) hV0.ne', Real.log_exp]
    ring
  have hbge := barrierTop_ge_data hV1' hx hle
  rw [hlogV'] at hbge
  have hkey : Real.exp (Real.log (Real.log x) - (((B : ℝ) + 73) + Real.log V))
      = Real.log x / (V * Real.exp ((B : ℝ) + 73)) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_log hV0, Real.exp_log hlogx]
    ring
  rw [← hkey]
  exact Real.exp_le_exp.2 (by linarith)

theorem exists_le_integral_rpow_harper_shape_rademacher :
    ∃ (a₀ α Bs : ℝ), 0 < α ∧ 1 ≤ a₀ ∧ blockSlope 125 ≤ Bs ∧
      ∀ κ : ℝ, a₀ ≤ κ * Real.log 2 → ∃ B₀ : ℕ,
      ∀ B : ℕ, B₀ ≤ B →
      ∀ (Ω' : Type*) [MeasurableSpace Ω'], ∃ E : ℝ, 0 < E ∧
        ∀ V : ℝ, 1 ≤ V → ∃ Λ₀ x₀ : ℝ,
        ∀ (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'), IsRademacherPrimeValues Y ν →
        ∀ (σ q x : ℝ) (T : Set ℝ),
          x₀ ≤ x → 1 < x → 3 ≤ x → Λ₀ ≤ Real.log (Real.log x) →
          (B : ℝ) + 2 ≤ Real.log (Real.log x) →
          6 * (B : ℝ) + 3 * Real.log V + 49 ≤ Real.log (Real.log x) →
          4 * V * (4 * Real.exp (2 * (B : ℝ) + 6) + 7) ≤ Real.log x →
          0 < σ → σ ≤ 1 / 2 → σ * Real.log x = 4 * V →
          MeasurableSet T → T ⊆ Set.Icc (1 / 3 : ℝ) (1 / 2) → volume T ≠ ⊤ →
          0 < (volume T).toReal →
          0 < q → q < 1 → 1 ≤ q * Real.sqrt (Real.log (Real.log x)) →
            min ((volume T).toReal * α) (((volume T).toReal * α) ^ (2 : ℝ))
                * min 1 (1 / ((6 + 2 / Real.log 2) * E))
                * Real.exp (-(2 * (1 + κ * Real.log 2)))
                * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
                * (Real.exp ((B : ℝ) + 73) ^ (-(2 : ℝ)) * Real.log x ^ q * V ^ (-q))
              ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                    (fun mm ω => ∑ p ∈ primeBlockSub (harperTheta B x) mm,
                      localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y (p : ℕ) ω))
                    (harperBarrierTop B (Real.exp 3 * V) x)
                    (fun j => -harperLevel a₀
                        ((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ) q - Bs * j)
                    (fun j => harperLevel a₀
                        ((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ) q + j + harperHf j))
                  (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
                    (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ t) ω‖ ^ 2) ω)
                  ^ q ∂ν := by
  obtain ⟨a₀, α, Bs, hα, hBs, hcomp⟩ := exists_le_integral_rpow_harper_data_rademacher
  refine ⟨max 1 a₀, α, Bs, hα, le_max_left _ _, hBs, ?_⟩
  intro κ hκa
  have hlog2' : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hκ : 0 ≤ κ := by
    by_contra hcon
    have hneg : κ < 0 := not_le.mp hcon
    nlinarith [le_max_left (1 : ℝ) a₀, hκa]
  obtain ⟨B₀, hcomp⟩ := hcomp κ hκ
  refine ⟨B₀, ?_⟩
  intro B hB Ω' _
  obtain ⟨E, hE, hcomp⟩ := hcomp B hB Ω'
  refine ⟨E, hE, ?_⟩
  intro V hV
  obtain ⟨Λ₀, x₀, hcomp⟩ := hcomp V hV
  refine ⟨Λ₀, x₀, ?_⟩
  intro Y ν hY σ q x T hx hx1 hx3 hΛ₀ hxΛ hΛcnt hfarwin hσ0 hσhalf hσeq hTm hTsub hTfin
    hT0 hq0 hq1 hqΛ
  have hlog2 : (0 : ℝ) < Real.log 2 := hlog2'
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hlogV : (0 : ℝ) ≤ Real.log V := Real.log_nonneg hV
  have hΛ0 : (0 : ℝ) ≤ Real.log (Real.log x) := by linarith
  have hσ4 : σ * Real.log x ≤ 4 * V := le_of_eq hσeq
  have hV0 : (0 : ℝ) < V := by linarith
  have he3 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
  have hV1' : (1 : ℝ) ≤ Real.exp 3 * V := by nlinarith
  have hlogV' : Real.log (Real.exp 3 * V) = Real.log V + 3 := by
    rw [Real.log_mul (Real.exp_ne_zero 3) hV0.ne', Real.log_exp]
    ring
  have hΛ6' : (B : ℝ) + Real.log (Real.exp 3 * V) + 6 ≤ Real.log (Real.log x) := by
    rw [hlogV']
    linarith
  have hle' := floor_log_add_three_le_harperN hV1' hxΛ hΛ6'
  have hbge := barrierTop_ge_data hV1' hxΛ hle'
  rw [hlogV'] at hbge
  have hn0 : (0 : ℝ) < ((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ) := by linarith
  
  have hnΛ : ((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ) ≤ Real.log (Real.log x) := by
    have h1 : ((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ) ≤ ((harperN B x : ℕ) : ℝ) := by
      exact_mod_cast harperBarrierTop_le B (Real.exp 3 * V) x
    have h2 : ((harperN B x : ℕ) : ℝ) ≤ ((⌊Real.log (Real.log x)⌋₊ : ℕ) : ℝ) := by
      have : harperN B x ≤ ⌊Real.log (Real.log x)⌋₊ := by
        rw [harperN]; omega
      exact_mod_cast this
    linarith [Nat.floor_le hΛ0, h1, h2]
  
  set a : ℝ := harperLevel (max 1 a₀) ((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ) q
    with hadef
  set m : ℝ := min (Real.sqrt (Real.log (Real.log x))) (1 / (1 - q)) with hmdef
  have hd0 : (0 : ℝ) < 1 - q := by linarith
  have hm0 : (0 : ℝ) ≤ m := le_min (Real.sqrt_nonneg _) (by positivity)
  have hmΛ : m ≤ Real.sqrt (Real.log (Real.log x)) := min_le_left _ _
  have hmq : m * (1 - q) ≤ 1 := by
    have h1 : m ≤ 1 / (1 - q) := min_le_right _ _
    rw [le_div_iff₀ hd0] at h1
    linarith
  have ha₀ : max 1 a₀ ≤ a := le_harperLevel _ _ _
  have hκa' : max 1 a₀ ≤ κ * Real.log 2 := hκa
  have ha1 : (1 : ℝ) ≤ a := le_trans (le_max_left _ _) ha₀
  have ham : a ≤ m + κ * Real.log 2 := by
    rw [hadef, harperLevel]
    refine max_le (le_trans hκa' (by linarith)) ?_
    refine le_trans ?_ (by linarith [mul_nonneg hκ hlog2.le] : m ≤ m + κ * Real.log 2)
    exact min_le_min (Real.sqrt_le_sqrt hnΛ) le_rfl
  
  have hcomp' := hcomp Y ν hY σ a q m x T hx hx1 hx3 hΛ₀ hxΛ hΛcnt hfarwin hσ0 hσhalf hσeq
    hTm hTsub hTfin hT0 (le_trans (le_max_right 1 a₀) ha₀) ha1 hm0 hmΛ hmq ham hq0 hq1 hqΛ
  refine le_trans ?_ hcomp'
  
  have hMW : 1 / (1 + (1 - q) * Real.sqrt (Real.log (Real.log x)))
      ≤ min 1 (a / Real.sqrt (((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ))) :=
    one_div_W_le_min_one_div_sqrt hn0 hnΛ hq1
  have hE₁ge : Real.log x / (V * Real.exp ((B : ℝ) + 73))
      ≤ Real.exp (((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ) - 64) :=
    log_div_le_exp_barrierTop_sub_rademacher hV hx1 hxΛ hle'
  have hSgeq : (1 / σ) ^ 2 = (Real.log x / (4 * V)) ^ 2 := by
    have : 1 / σ = Real.log x / (4 * V) := by
      rw [eq_div_iff (by linarith), ← hσeq]
      field_simp
    rw [this]
  have hWpos : (0 : ℝ) < 1 + (1 - q) * Real.sqrt (Real.log (Real.log x)) := by
    nlinarith [Real.sqrt_nonneg (Real.log (Real.log x))]
  have hminpos : (0 : ℝ)
      < min 1 (a / Real.sqrt (((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ))) :=
    lt_min one_pos (by positivity)
  have hclog : (1 : ℝ) ≤ Real.exp ((B : ℝ) + 73) := by
    have := Real.add_one_le_exp ((B : ℝ) + 73)
    linarith
  exact pz_shape_le hT0 hα hminpos (Real.exp_pos _) (by positivity) hE (by positivity) hWpos
    hlogx hV0 hclog hq0 hq1 hκ hMW hE₁ge hSgeq hmq ham

end RMF
end HarperUnit146

/- Source: RMF.Reduction.RademacherUpper -/
section HarperUnit147
open MeasureTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma loglog_le_sq_blockCount_div_four {D : ℕ} {x : ℝ}
    (hx : 8 * ((D : ℝ) + 4) ≤ Real.log (Real.log x)) :
    Real.log (Real.log x) ≤ (4 : ℝ) ^ 2 * ((harperBlockCount D x / 4 : ℕ) : ℝ) := by
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  have hD : (D : ℝ) ≤ Real.log (Real.log x) := by linarith
  have hcast : (harperBlockCount D x : ℝ) = (⌊Real.log (Real.log x)⌋₊ : ℝ) - (D : ℝ) :=
    cast_harperBlockCount hD
  have hfl : Real.log (Real.log x) < (⌊Real.log (Real.log x)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hmdiv : harperBlockCount D x ≤ 4 * (harperBlockCount D x / 4) + 3 := by omega
  have hmdivR : (harperBlockCount D x : ℝ)
      ≤ 4 * ((harperBlockCount D x / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hmdiv
  have hm0 : (0 : ℝ) ≤ ((harperBlockCount D x / 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  norm_num
  linarith

private lemma loglog_le_sq_loglog_floor_harperCutoff {x : ℝ}
    (hx : Real.exp (Real.exp 36) ≤ x) :
    Real.log (Real.log x)
      ≤ (3 : ℝ) ^ 2 * Real.log (Real.log ((⌊harperCutoff x⌋₊ : ℕ) : ℝ)) := by
  obtain ⟨hx0, hu36, hL36⟩ := harper_regime hx
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hY36 : Real.exp 36 ≤ harperCutoff x := exp_le_harperCutoff hx
  have he36 : (37 : ℝ) ≤ Real.exp 36 := by linarith [Real.add_one_le_exp (36 : ℝ)]
  have hY2 : (2 : ℝ) ≤ harperCutoff x := by linarith
  have hfl : harperCutoff x - 1 ≤ ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (harperCutoff x)
    linarith
  have hhalf : harperCutoff x / 2 ≤ ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) := by linarith
  have hlogh : (36 : ℝ) ≤ Real.log (harperCutoff x) :=
    le_trans hL36 (log_harperCutoff_ge hx)
  
  have hlogfl : Real.log (harperCutoff x) / 2
      ≤ Real.log ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) := by
    have h1 : Real.log (harperCutoff x / 2)
        ≤ Real.log ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) hhalf
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    linarith
  
  have hll : Real.log (Real.log (harperCutoff x)) - 1
      ≤ Real.log (Real.log ((⌊harperCutoff x⌋₊ : ℕ) : ℝ)) := by
    have h1 : Real.log (Real.log (harperCutoff x) / 2)
        ≤ Real.log (Real.log ((⌊harperCutoff x⌋₊ : ℕ) : ℝ)) :=
      Real.log_le_log (by linarith) hlogfl
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    linarith
  have hLh : Real.log (Real.log x) / 4 ≤ Real.log (Real.log (harperCutoff x)) :=
    loglog_harperCutoff_ge hx
  norm_num
  linarith

theorem harper_upper_rademacher :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ,
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
        ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q ≤ 1 →
          ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ
            ≤ C * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) := by
  obtain ⟨D₀, x₁, C₁, K, c, y₀, hC₁, hK, hc, hy₀, H⟩ :=
    exists_const_harper_upper_window_rademacher (Ω := Ω)
  refine ⟨12 * C₁ + 1, by positivity,
    Real.exp (Real.exp (max 36 (max (3 * (|Real.log C₁| + K) / c)
      (max (Real.log ((y₀ : ℝ) + 1))
        (max (Real.log ((⌈x₁⌉₊ : ℝ) + 1))
        (max (72 * ((D₀ : ℝ) + 4)) (3 / c))))))), ?_⟩
  intro f μ hf x q hx hq0 hq1
  obtain ⟨Y, hY, rfl⟩ := hf.exists_primeValues
  obtain ⟨hx36, hLT⟩ := harper_regime_of (le_max_left _ _) hx
  obtain ⟨hx0, hu36, hL36⟩ := harper_regime hx36
  
  have hthr : 3 * (|Real.log C₁| + K) / c ≤ Real.log (Real.log x) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLT
  have hmy : Real.log ((y₀ : ℝ) + 1) ≤ Real.log (Real.log x) :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hLT
  have hmx : Real.log ((⌈x₁⌉₊ : ℝ) + 1) ≤ Real.log (Real.log x) :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) hLT
  have hmD : 72 * ((D₀ : ℝ) + 4) ≤ Real.log (Real.log x) :=
    le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hLT
  have hthr3 : 3 / c ≤ Real.log (Real.log x) :=
    le_trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hLT
  
  have hY36 : Real.exp 36 ≤ harperCutoff x := exp_le_harperCutoff hx36
  have he36 : (37 : ℝ) ≤ Real.exp 36 := by linarith [Real.add_one_le_exp (36 : ℝ)]
  have hY4 : (4 : ℝ) ≤ harperCutoff x := by linarith
  have hfl2 : (2 : ℝ) ≤ ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) := by
    have h : (2 : ℕ) ≤ ⌊harperCutoff x⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast h
  have hy₀y : y₀ ≤ ⌊harperCutoff x⌋₊ := le_floor_harperCutoff hx36 hmy
  have hx₁y : x₁ ≤ ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) := by
    have h := le_floor_harperCutoff hx36 hmx
    have hceil : x₁ ≤ (⌈x₁⌉₊ : ℝ) := Nat.le_ceil x₁
    have hcast : ((⌈x₁⌉₊ : ℕ) : ℝ) ≤ ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have hstep := H Y μ hY x ⌊harperCutoff x⌋₊ q hy₀y hx₁y (harperCutoff_sieve hx36) hq0 hq1
  
  have hll : Real.log (Real.log x)
      ≤ (3 : ℝ) ^ 2 * Real.log (Real.log ((⌊harperCutoff x⌋₊ : ℕ) : ℝ)) :=
    loglog_le_sq_loglog_floor_harperCutoff hx36
  have hLy8 : 8 * ((D₀ : ℝ) + 4)
      ≤ Real.log (Real.log ((⌊harperCutoff x⌋₊ : ℕ) : ℝ)) := by
    have hD0 : (0 : ℝ) ≤ (D₀ : ℝ) := Nat.cast_nonneg _
    norm_num at hll
    linarith
  have ht1 : (1 + (1 - q)
        * Real.sqrt ((harperBlockCount D₀ ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) / 4 : ℕ) : ℝ)) ^ (-q)
      ≤ 4 * (1 + (1 - q)
        * Real.sqrt (Real.log (Real.log ((⌊harperCutoff x⌋₊ : ℕ) : ℝ)))) ^ (-q) :=
    rpow_neg_target_le_of_sq_le (by norm_num) (loglog_le_sq_blockCount_div_four hLy8)
      (by linarith) hq1
  have ht2 : (1 + (1 - q)
        * Real.sqrt (Real.log (Real.log ((⌊harperCutoff x⌋₊ : ℕ) : ℝ)))) ^ (-q)
      ≤ 3 * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) :=
    rpow_neg_target_le_of_sq_le (by norm_num) hll (by linarith) hq1
  
  have herr := harper_error_bound (x := x) (C := C₁) (K := K) (c := c) (q := q)
    (ℓ := Real.log ((⌊harperCutoff x⌋₊ : ℕ) : ℝ)) hC₁ hK hc hx36 hthr hq0 hq1
    (Real.log_pos (by linarith))
    (Real.log_le_log (by linarith) (Nat.floor_le (by linarith)))
  have htar := harper_error_le_target (c := c / 3) (by linarith) hx36
    (by rw [show (1 : ℝ) / (c / 3) = 3 / c by field_simp]; exact hthr3) hq0 hq1
  have hT0 : (0 : ℝ) ≤ (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) :=
    Real.rpow_nonneg (by nlinarith [Real.sqrt_nonneg (Real.log (Real.log x))]) _
  have hmain : C₁ * (1 + (1 - q)
        * Real.sqrt ((harperBlockCount D₀ ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) / 4 : ℕ) : ℝ)) ^ (-q)
      ≤ 12 * C₁ * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) := by
    calc C₁ * (1 + (1 - q)
          * Real.sqrt ((harperBlockCount D₀ ((⌊harperCutoff x⌋₊ : ℕ) : ℝ) / 4 : ℕ) : ℝ)) ^ (-q)
        ≤ C₁ * (4 * (1 + (1 - q)
            * Real.sqrt (Real.log (Real.log ((⌊harperCutoff x⌋₊ : ℕ) : ℝ)))) ^ (-q)) :=
          mul_le_mul_of_nonneg_left ht1 hC₁.le
      _ ≤ C₁ * (4 * (3 * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ht2 (by norm_num : (0 : ℝ) ≤ 4)) hC₁.le
      _ = 12 * C₁ * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) := by ring
  linarith [hstep, hmain, herr, htar]

theorem harper_upper_full_rademacher :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ,
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
        ∀ x q : ℝ, x₀ ≤ x → 0 ≤ q → q ≤ 1 →
          ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ
            ≤ C * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) := by
  obtain ⟨C, hC0, x₀, hup⟩ := harper_upper_rademacher (Ω := Ω)
  refine ⟨3 * max 1 C, by positivity, x₀, ?_⟩
  intro f μ hf x q hx hq0 hq1
  haveI : IsProbabilityMeasure μ := by
    obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
    exact hX.isProbabilityMeasure
  have ht0 : (0 : ℝ) ≤ Real.sqrt (Real.log (Real.log x)) := Real.sqrt_nonneg _
  have hC1 : (1 : ℝ) ≤ max 1 C := le_max_left _ _
  have hC2 : C ≤ max 1 C := le_max_right _ _
  rcases le_or_gt (2 / 3 : ℝ) q with hq23 | hq23
  · have hT0 : (0 : ℝ) ≤ 1 + (1 - q) * Real.sqrt (Real.log (Real.log x)) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - q by linarith) ht0]
    refine le_trans (hup f μ hf x q hx hq23 hq1)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hT0 _))
  refine le_target_of_two_thirds hC0 ht0 hq0 hq23.le
    (integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _)
    (integral_rpow_le_rpow_integral_of_le_two_thirds hq0 hq23.le
      (hf.memLp_normalisedSum x)) ?_
  rw [show (4 / 3 : ℝ) = 2 * (2 / 3) by norm_num]
  exact hup f μ hf x (2 / 3) hx le_rfl (by norm_num)

lemma IsRademacherRMF.integral_norm_normalisedSum_rpow_le_of_le
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsRademacherRMF f μ)
    {x X q : ℝ} (hx : 3 ≤ x) (hxX : x ≤ X) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ) ≤ max 1 X := by
  haveI : IsProbabilityMeasure μ := by
    obtain ⟨Y, hY, rfl⟩ := hf.exists_primeValues
    exact hY.isProbabilityMeasure
  have hX0 : (0 : ℝ) < X := by linarith
  have hsX0 : (0 : ℝ) ≤ Real.sqrt X := Real.sqrt_nonneg _
  
  have hb : ∀ᵐ ω ∂μ, ‖normalisedSum f x ω‖ ≤ Real.sqrt X := by
    filter_upwards [hf.ae_norm_normalisedSum_le x] with ω hω
    refine le_trans hω ?_
    calc ((⌊x⌋₊ : ℕ) : ℝ) / Real.sqrt x ≤ x / Real.sqrt x :=
          div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) (Real.sqrt_nonneg x)
      _ = Real.sqrt x := Real.div_sqrt
      _ ≤ Real.sqrt X := Real.sqrt_le_sqrt hxX
  
  have hbq : ∀ᵐ ω ∂μ, ‖‖normalisedSum f x ω‖ ^ (2 * q)‖ ≤ Real.sqrt X ^ (2 * q) := by
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hω (by linarith)
  have hint : Integrable (fun ω => ‖normalisedSum f x ω‖ ^ (2 * q)) μ :=
    (memLp_top_of_bound
      (((hf.measurable_normalisedSum x).norm.pow_const (2 * q)).aestronglyMeasurable) _
      hbq).integrable le_top
  
  have hpow : Real.sqrt X ^ (2 * q) = X ^ q := by
    rw [Real.rpow_mul hsX0]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.sq_sqrt hX0.le]
  calc (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ)
      ≤ ∫ _ : Ω, Real.sqrt X ^ (2 * q) ∂μ := by
        refine integral_mono_ae hint (integrable_const _) ?_
        filter_upwards [hb] with ω hω
        exact Real.rpow_le_rpow (norm_nonneg _) hω (by linarith)
    _ = Real.sqrt X ^ (2 * q) := by simp
    _ = X ^ q := hpow
    _ ≤ max 1 X := rpow_le_max_one hX0 hq0 hq1

theorem harper_upper_ge_three_rademacher :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
        ∀ x q : ℝ, 3 ≤ x → 0 ≤ q → q ≤ 1 →
          ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ
            ≤ C * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) :=
  harper_upper_ge_three_of_full harper_upper_full_rademacher
    (fun _ _ hf _ _ _ hx hxX hq0 hq1 =>
      hf.integral_norm_normalisedSum_rpow_le_of_le hx hxX hq0 hq1)
end RMF
end HarperUnit147

/- Source: RMF.Reduction.RademacherHarperMoment -/
section HarperUnit148
open MeasureTheory

namespace RMF

lemma setIntegral_indicator_le_window_rademacher {Ω' : Type*}
    {Y : ℕ → Ω' → ℂ} {N : ℕ} {σ : ℝ} {ω : Ω'} (hσ : 0 ≤ σ)
    (hω : ∀ p ∈ Nat.primesBelow N, ‖Y p ω‖ ≤ 1) (S : ℝ → Set Ω') :
    ∫ t in Set.Ioc (1 / 3 : ℝ) (1 / 2 : ℝ), Set.indicator (S t)
        (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) N
          (shiftLine σ t) ω‖ ^ 2) ω
      ≤ ∫ t in Set.Ioc (-(1 : ℝ) / 2) (1 / 2 : ℝ),
          lineSqOf (1 / 2 + σ) (fun ω => squarefreeExtension fun p => Y p ω) N ω t := by
  have hre : (1 : ℝ) / 2 ≤ 1 / 2 + σ := by linarith
  have hbd : ∀ t : ℝ, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) N
      (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω‖ ≤ eulerBound N := fun t =>
    norm_randomEulerProduct_sqfree_le hω (by simpa using hre)
  have hwin : IntegrableOn (fun t : ℝ =>
      lineSqOf (1 / 2 + σ) (fun ω => squarefreeExtension fun p => Y p ω) N ω t)
      (Set.Ioc (-(1 : ℝ) / 2) (1 / 2 : ℝ)) :=
    integrableOn_windowOf (1 / 2 + σ)
      (measurable_randomEulerProduct_sqfree_line (1 / 2 + σ)) hbd _ _
  have hwin' : IntegrableOn (fun t : ℝ =>
      lineSqOf (1 / 2 + σ) (fun ω => squarefreeExtension fun p => Y p ω) N ω t)
      (Set.Ioc (1 / 3 : ℝ) (1 / 2 : ℝ)) :=
    integrableOn_windowOf (1 / 2 + σ)
      (measurable_randomEulerProduct_sqfree_line (1 / 2 + σ)) hbd _ _
  
  have hwide : (∫ t in Set.Ioc (1 / 3 : ℝ) (1 / 2 : ℝ),
        lineSqOf (1 / 2 + σ) (fun ω => squarefreeExtension fun p => Y p ω) N ω t)
      ≤ ∫ t in Set.Ioc (-(1 : ℝ) / 2) (1 / 2 : ℝ),
          lineSqOf (1 / 2 + σ) (fun ω => squarefreeExtension fun p => Y p ω) N ω t := by
    refine setIntegral_mono_set hwin
      (Filter.Eventually.of_forall fun t => by simp only [lineSqOf]; positivity) ?_
    refine Filter.Eventually.of_forall fun t ht => ?_
    exact ⟨by linarith [ht.1], ht.2⟩
  refine le_trans ?_ hwide
  by_cases hint : IntegrableOn (fun t : ℝ => Set.indicator (S t)
      (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) N
        (shiftLine σ t) ω‖ ^ 2) ω) (Set.Ioc (1 / 3 : ℝ) (1 / 2 : ℝ))
  · refine setIntegral_mono_on hint hwin' measurableSet_Ioc fun t _ => ?_
    exact Set.indicator_le_self' (fun _ _ => pow_nonneg (norm_nonneg _) 2) ω
  · rw [integral_undef hint]
    refine setIntegral_nonneg measurableSet_Ioc fun t _ => ?_
    simp only [lineSqOf]
    positivity

set_option maxHeartbeats 1000000 in

theorem exists_le_integral_rpow_chaosShift_rademacher :
    ∃ (a₀ α : ℝ), 0 < α ∧ 1 ≤ a₀ ∧
      ∀ κ : ℝ, a₀ ≤ κ * Real.log 2 → ∃ B₀ : ℕ,
      ∀ B : ℕ, B₀ ≤ B →
      ∀ (Ω' : Type*) [MeasurableSpace Ω'], ∃ E : ℝ, 0 < E ∧
        ∀ V : ℝ, 1 ≤ V → ∃ Λ₀ x₀ : ℝ,
        ∀ (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'), IsRademacherPrimeValues Y ν →
        ∀ (σ q x : ℝ),
          x₀ ≤ x → 1 < x → 3 ≤ x → Λ₀ ≤ Real.log (Real.log x) →
          (B : ℝ) + 2 ≤ Real.log (Real.log x) →
          6 * (B : ℝ) + 3 * Real.log V + 49 ≤ Real.log (Real.log x) →
          4 * V * (4 * Real.exp (2 * (B : ℝ) + 6) + 7) ≤ Real.log x →
          0 < σ → σ ≤ 1 / 2 → σ * Real.log x = 4 * V →
          0 < q → q < 1 → 1 ≤ q * Real.sqrt (Real.log (Real.log x)) →
            min α (α ^ (2 : ℝ)) * min 1 (1 / ((6 + 2 / Real.log 2) * E))
                * Real.exp (-(2 * (1 + κ * Real.log 2)))
                * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
                * (Real.exp ((B : ℝ) + 73) ^ (-(2 : ℝ)) * V ^ (-q))
              ≤ ∫ ω, chaosShift (fun ω => squarefreeExtension fun p => Y p ω) x σ ω ^ q
                  ∂ν := by
  obtain ⟨a₀, α, Bs, hα, ha₀, hBs, hshape⟩ :=
    exists_le_integral_rpow_harper_shape_rademacher
  refine ⟨a₀, 1 / 6 * α, by positivity, ha₀, ?_⟩
  intro κ hκa
  obtain ⟨B₀, hshape⟩ := hshape κ hκa
  refine ⟨B₀, ?_⟩
  intro B hB Ω' _
  obtain ⟨E, hE, hshape⟩ := hshape B hB Ω'
  refine ⟨E, hE, ?_⟩
  intro V hV
  obtain ⟨Λ₀, x₀, hshape⟩ := hshape V hV
  refine ⟨Λ₀, x₀, ?_⟩
  intro Y ν hY σ q x hx hx1 hx3 hΛ₀ hxΛ hΛcnt hfarwin hσ0 hσhalf hσeq hq0 hq1 hqΛ
  haveI := hY.isProbabilityMeasure
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogq : (0 : ℝ) < Real.log x ^ q := Real.rpow_pos_of_pos hlogx q
  
  have hTvol : (volume (Set.Ioc (1 / 3 : ℝ) (1 / 2 : ℝ))).toReal = 1 / 6 := by
    rw [Real.volume_Ioc]
    norm_num
  have hTsub : Set.Ioc (1 / 3 : ℝ) (1 / 2 : ℝ) ⊆ Set.Icc (1 / 3 : ℝ) (1 / 2) := fun t ht =>
    ⟨ht.1.le, ht.2⟩
  have hmain := hshape Y ν hY σ q x (Set.Ioc (1 / 3 : ℝ) (1 / 2 : ℝ)) hx hx1 hx3 hΛ₀
    hxΛ hΛcnt hfarwin hσ0 hσhalf hσeq measurableSet_Ioc hTsub
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (by rw [hTvol]; norm_num)
    hq0 hq1 hqΛ
  rw [hTvol] at hmain
  
  have hcut : blockCutoff (harperTheta B x) (harperN B x) = ⌊x⌋₊ + 1 :=
    blockCutoff_harperN hx1 hxΛ
  rw [hcut] at hmain
  
  set S : ℝ → Set Ω' := fun t => barrierEvent
      (fun mm ω => ∑ p ∈ primeBlockSub (harperTheta B x) mm,
        localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y (p : ℕ) ω))
      (harperBarrierTop B (Real.exp 3 * V) x)
      (fun j => -harperLevel a₀ ((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ) q - Bs * j)
      (fun j => harperLevel a₀ ((harperBarrierTop B (Real.exp 3 * V) x : ℕ) : ℝ) q + j
        + harperHf j) with hSdef
  set F : Ω' → ℝ := fun ω => (∫ t in Set.Ioc (1 / 3 : ℝ) (1 / 2 : ℝ),
      Set.indicator (S t)
      (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
        (⌊x⌋₊ + 1) (shiftLine σ t) ω‖ ^ 2) ω) ^ q with hFdef
  set G : Ω' → ℝ := fun ω => Real.log x ^ q
      * chaosShift (fun ω => squarefreeExtension fun p => Y p ω) x σ ω ^ q with hGdef
  have hGint : Integrable G ν := by
    rw [hGdef]
    exact (integrable_chaosShift_rpow_sqfree hY (by positivity) hσ0.le hq0.le).const_mul _
  have hae := ae_forall_norm_le_one hY norm_le_one_rademacherLaw (⌊x⌋₊ + 1)
  have hFG : F ≤ᵐ[ν] G := by
    filter_upwards [hae] with ω hω
    have hstep : (∫ t in Set.Ioc (1 / 3 : ℝ) (1 / 2 : ℝ), Set.indicator (S t)
        (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
          (⌊x⌋₊ + 1) (shiftLine σ t) ω‖ ^ 2) ω)
        ≤ Real.log x
            * chaosShift (fun ω => squarefreeExtension fun p => Y p ω) x σ ω := by
      rw [chaosShift_eqOf, ← mul_assoc, mul_inv_cancel₀ hlogx.ne', one_mul]
      exact setIntegral_indicator_le_window_rademacher hσ0.le hω _
    have hnn : (0 : ℝ) ≤ ∫ t in Set.Ioc (1 / 3 : ℝ) (1 / 2 : ℝ), Set.indicator (S t)
        (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
          (⌊x⌋₊ + 1) (shiftLine σ t) ω‖ ^ 2) ω :=
      setIntegral_nonneg measurableSet_Ioc fun t _ =>
        Set.indicator_nonneg (fun _ _ => pow_nonneg (norm_nonneg _) 2) ω
    have := Real.rpow_le_rpow hnn hstep hq0.le
    rwa [Real.mul_rpow hlogx.le (chaosShift_nonnegOf (by positivity) ω)] at this
  have hFnn : 0 ≤ᵐ[ν] F := by
    filter_upwards with ω
    simp only [hFdef]
    exact Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioc fun t _ =>
      Set.indicator_nonneg (fun _ _ => pow_nonneg (norm_nonneg _) 2) ω) q
  have hmono : ∫ ω, F ω ∂ν ≤ ∫ ω, G ω ∂ν := integral_mono_of_nonneg hFnn hGint hFG
  rw [hGdef, integral_const_mul] at hmono
  
  refine le_of_mul_le_mul_left ?_ hlogq
  calc Real.log x ^ q * (min (1 / 6 * α) ((1 / 6 * α) ^ (2 : ℝ))
          * min 1 (1 / ((6 + 2 / Real.log 2) * E))
          * Real.exp (-(2 * (1 + κ * Real.log 2)))
          * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
          * (Real.exp ((B : ℝ) + 73) ^ (-(2 : ℝ)) * V ^ (-q)))
      = min (1 / 6 * α) ((1 / 6 * α) ^ (2 : ℝ))
          * min 1 (1 / ((6 + 2 / Real.log 2) * E))
          * Real.exp (-(2 * (1 + κ * Real.log 2)))
          * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
          * (Real.exp ((B : ℝ) + 73) ^ (-(2 : ℝ)) * Real.log x ^ q * V ^ (-q)) := by ring
    _ ≤ ∫ ω, F ω ∂ν := hmain
    _ ≤ Real.log x ^ q
          * ∫ ω, chaosShift (fun ω => squarefreeExtension fun p => Y p ω) x σ ω ^ q ∂ν :=
        hmono

theorem exists_walls_le_integral_rpow_normalisedSum_rademacher (Ω : Type*)
    [MeasurableSpace Ω] :
    ∃ A₀ cr C₀ V₀ : ℝ, 0 < A₀ ∧ 0 < cr ∧ 0 ≤ C₀ ∧ ∃ x₀ : ℝ,
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
        ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q < 1 →
          harperMomentConst A₀ cr C₀ V₀
              * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
            ≤ ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ := by
  obtain ⟨cr, C₀, V₀, hcr, hC₀, hV₀, HR⟩ :=
    reduction_lower_chaosShift_rademacher_absorbed (Ω := Ω)
  obtain ⟨a₀, α, hα, ha₀, HL⟩ := exists_le_integral_rpow_chaosShift_rademacher
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  
  obtain ⟨B₀, HL⟩ := HL (a₀ / Real.log 2) (by rw [div_mul_cancel₀ _ hlog2.ne'])
  obtain ⟨E, hE, HL⟩ := HL B₀ le_rfl Ω
  set κ : ℝ := a₀ / Real.log 2 with hκdef
  
  set A₀ : ℝ := min α (α ^ (2 : ℝ)) * min 1 (1 / ((6 + 2 / Real.log 2) * E))
      * Real.exp (-(2 * (1 + κ * Real.log 2))) * Real.exp ((B₀ : ℝ) + 73) ^ (-(2 : ℝ))
    with hA₀def
  have hA₀ : (0 : ℝ) < A₀ := by
    rw [hA₀def]
    have h1 : (0 : ℝ) < min α (α ^ (2 : ℝ)) := lt_min hα (Real.rpow_pos_of_pos hα _)
    have h2 : (0 : ℝ) < min 1 (1 / ((6 + 2 / Real.log 2) * E)) := by
      refine lt_min one_pos ?_
      have : (0 : ℝ) < (6 + 2 / Real.log 2) * E := by positivity
      positivity
    positivity
  refine ⟨A₀, cr, C₀, V₀, hA₀, hcr, hC₀.le, ?_⟩
  refine le_integral_rpow_normalisedSum_of_shape (Ω := Ω) (fun f μ => IsRademacherRMF f μ)
    (A₀ := A₀) (cr := cr) (C₀ := C₀) (V₀ := V₀) (ct := 49) (B₀ := B₀) hA₀ hcr hC₀.le ?_ ?_
  · 
    intro V hV1
    obtain ⟨Λ₀, x₁, HL⟩ := HL V hV1
    refine ⟨Λ₀, x₁, ?_⟩
    intro f μ hf x q hxx₁ hx1 hx3 hΛ₀ hBΛ hΛcnt hfarwin h8V hq0 hq1 hqΛ
    replace hf : IsRademacherRMF f μ := hf
    have hlogx : (0 : ℝ) < Real.log x := Real.log_pos hx1
    have hV0 : (0 : ℝ) < V := by linarith
    obtain ⟨Y, hY, rfl⟩ := hf.exists_primeValues
    have h := HL Y μ hY (4 * V / Real.log x) q x hxx₁ hx1 hx3 hΛ₀ hBΛ hΛcnt hfarwin
      (by positivity) (by rw [div_le_iff₀ hlogx]; linarith)
      (div_mul_cancel₀ _ hlogx.ne') hq0 hq1 hqΛ
    refine le_trans (le_of_eq ?_) h
    rw [hA₀def]
    ring
  · 
    intro V hVV₀
    obtain ⟨x₂, HR⟩ := HR V hVV₀
    refine ⟨x₂, ?_⟩
    intro f μ hf x q hxx₂ hq23 hq1
    replace hf : IsRademacherRMF f μ := hf
    obtain ⟨Y, hY, rfl⟩ := hf.exists_primeValues
    exact HR Y μ hY x q hxx₂ hq23 hq1

theorem exists_le_integral_rpow_normalisedSum_rademacher (Ω : Type*)
    [MeasurableSpace Ω] :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ,
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
        ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q < 1 →
          c * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
            ≤ ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ := by
  obtain ⟨A₀, cr, C₀, V₀, hA₀, hcr, _, x₀, H⟩ :=
    exists_walls_le_integral_rpow_normalisedSum_rademacher Ω
  exact ⟨harperMomentConst A₀ cr C₀ V₀, harperMomentConst_pos hA₀ hcr, x₀, H⟩

end RMF
end HarperUnit148

/- Source: RMF.HarperRademacher -/
section HarperUnit149
open MeasureTheory

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

universe u

lemma IsRademacherRMF.integral_rpow_two_normalisedSum {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hf : IsRademacherRMF f μ) {x : ℝ} (hx : 0 < x) :
    ∫ ω, ‖normalisedSum f x ω‖ ^ (2 : ℝ) ∂μ = (squarefreeCount ⌊x⌋₊ : ℝ) / x := by
  have hsx : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.2 hx
  have hpt : ∀ ω, ‖normalisedSum f x ω‖ ^ (2 : ℝ) = ‖partialSum f ⌊x⌋₊ ω‖ ^ 2 / x := by
    intro ω
    rw [rpow_two_eq_sq, normalisedSum, randomSum_eq_partialSum, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hsx.le, div_pow, Real.sq_sqrt hx.le]
  simp_rw [hpt]
  rw [integral_div, hf.second_moment, squarefreeCount]

lemma IsRademacherRMF.integral_rpow_two_normalisedSum_ge {f : Ω → ArithmeticFunction ℂ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hf : IsRademacherRMF f μ) {x : ℝ}
    (hx : 3 ≤ x) : (1 : ℝ) / 48 ≤ ∫ ω, ‖normalisedSum f x ω‖ ^ (2 : ℝ) ∂μ := by
  have hx0 : (0 : ℝ) < x := by linarith
  rw [hf.integral_rpow_two_normalisedSum hx0, le_div_iff₀ hx0]
  have hfloor : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
  rcases le_or_gt (144 : ℝ) x with hbig | hsmall
  · have hfl : 144 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hbig)
    have h1 : ((⌊x⌋₊ : ℝ)) / 8 ≤ squarefreeCount ⌊x⌋₊ := eighth_le_squarefreeCount hfl
    linarith
  · have hfl : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have h1 : (3 : ℝ) ≤ (squarefreeCount ⌊x⌋₊ : ℝ) := by
      exact_mod_cast three_le_squarefreeCount hfl
    linarith

lemma integrable_rpow_normalisedSum_rademacher {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsRademacherRMF f μ) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ω => ‖normalisedSum f x ω‖ ^ r) μ := by
  haveI := hf.isProbabilityMeasure
  have hmeas : Measurable fun ω => normalisedSum f x ω := hf.measurable_normalisedSum x
  have hm : AEStronglyMeasurable (fun ω => ‖normalisedSum f x ω‖ ^ r) μ := by fun_prop
  refine (memLp_top_of_bound hm (((⌊x⌋₊ : ℝ) / Real.sqrt x) ^ r) ?_).integrable le_top
  filter_upwards [hf.ae_norm_normalisedSum_le x] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) hω hr

noncomputable def harperFullConstRademacher (C₁ c₁ x₀ : ℝ) : ℝ :=
  harperFullConstOf (1 / 48) C₁ c₁ x₀

lemma harperFullConstRademacher_pos {C₁ c₁ x₀ : ℝ} (hc₁ : 0 < c₁) :
    0 < harperFullConstRademacher C₁ c₁ x₀ :=
  harperFullConstOf_pos (by norm_num) hc₁

theorem le_integral_rpow_normalisedSum_full_rademacher_of_lower {C₁ c₁ x₀ : ℝ}
    (hC₁ : 0 < C₁) (hc₁ : 0 < c₁)
    (HA : ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ x q : ℝ, x₀ ≤ x → 2 / 3 ≤ q → q < 1 →
        c₁ * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
          ≤ ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ)
    (HU : ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ x q : ℝ, 3 ≤ x → 0 ≤ q → q ≤ 1 →
        (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ)
          ≤ C₁ * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)) :
    ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ x q : ℝ, 3 ≤ x → 0 ≤ q → q ≤ 1 →
        harperFullConstRademacher C₁ c₁ x₀
            * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
          ≤ ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ := by
  rw [harperFullConstRademacher]
  exact le_integral_rpow_normalisedSum_full_of_law (fun f μ => IsRademacherRMF f μ)
    (by norm_num) hC₁ hc₁
    (fun _ _ hf x => hf.ae_norm_normalisedSum_le x)
    (fun _ _ hf x hx => by
      haveI := hf.isProbabilityMeasure
      exact hf.integral_rpow_two_normalisedSum_ge hx)
    (fun _ _ hf x _ hr => integrable_rpow_normalisedSum_rademacher hf x hr) HA HU

theorem exists_le_integral_rpow_normalisedSum_full_rademacher (Ω : Type*)
    [MeasurableSpace Ω] :
    ∃ c : ℝ, 0 < c ∧
      ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
        ∀ x q : ℝ, 3 ≤ x → 0 ≤ q → q ≤ 1 →
          c * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
            ≤ ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ := by
  obtain ⟨c₁, hc₁, x₀, HA⟩ := exists_le_integral_rpow_normalisedSum_rademacher Ω
  obtain ⟨C₁, hC₁, HU⟩ := harper_upper_ge_three_rademacher (Ω := Ω)
  exact ⟨harperFullConstRademacher C₁ c₁ x₀, harperFullConstRademacher_pos hc₁,
    le_integral_rpow_normalisedSum_full_rademacher_of_lower hC₁ hc₁ HA HU⟩

theorem harper_low_moments_rademacher :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω),
        IsRademacherRMF f μ →
        ∀ x q : ℝ, 3 ≤ x → 0 ≤ q → q ≤ 1 →
          c * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
              ≤ ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ ∧
            (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ)
              ≤ C * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q) := by
  have hcoord : IsRademacherRMF (fun v : Nat.Primes → ℂ => squarefreeExtension (primeExtend v))
      (Measure.infinitePi fun _ : Nat.Primes => rademacherLaw) :=
    IsRademacherPrimeValues.isRademacherRMF (isIIDPrimeValues_primeExtend rademacherLaw)
  obtain ⟨c, hc, HL⟩ := exists_le_integral_rpow_normalisedSum_full_rademacher (Nat.Primes → ℂ)
  obtain ⟨C, hC, HU⟩ := harper_upper_ge_three_rademacher (Ω := Nat.Primes → ℂ)
  refine ⟨c, C, hc, hC, fun Ω _ f μ hf x q hx hq0 hq1 => ?_⟩
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  rw [IsIIDPrimeValues.integral_rpow_normalisedSum_squarefreeExtension_eq hX]
  exact ⟨HL _ _ hcoord x q hx hq0 hq1, HU _ _ hcoord x q hx hq0 hq1⟩

end RMF
end HarperUnit149
