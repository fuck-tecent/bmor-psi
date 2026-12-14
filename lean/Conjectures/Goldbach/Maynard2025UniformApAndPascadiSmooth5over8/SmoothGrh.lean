import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.CanfieldErdosPomerance1983SmoothNumbersUniform
import Conjectures.Goldbach.KcShiftLem142LargeSieveShortFrequency.Core
import Conjectures.Goldbach.Soundararajan2008Harper2012SmoothBombieriVinogradov.SmoothEuler
import Conjectures.Goldbach.Soundararajan2008Harper2012SmoothBombieriVinogradov.ContourHelpers
import Conjectures.Goldbach.Soundararajan2008Harper2012SmoothBombieriVinogradov.SmoothLower

namespace MaynardPascadi

open Complex Filter MeasureTheory Finset SoundararajanHarperBV
open scoped BigOperators Classical Topology

/-- The `y`-smooth integers in `[1, ⌊x⌋₊]` as defined in the target theorem. -/
noncomputable def smoothSet (x y : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y)

/-- Equivalence between `smoothSet x y` and the `Nat.primeFactors` formulation. -/
theorem smoothSet_eq_primeFactors (x y : ℝ) (hy : 0 ≤ y) :
    smoothSet x y =
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, p ≤ ⌊y⌋₊) := by
  ext n
  simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn1, hnx⟩, hs⟩
    refine ⟨⟨hn1, hnx⟩, fun p hp => ?_⟩
    have hmem := Nat.mem_primeFactors.mp hp
    exact Nat.le_floor (hs p hmem.1 hmem.2.1)
  · rintro ⟨⟨hn1, hnx⟩, hs⟩
    refine ⟨⟨hn1, hnx⟩, fun p hp hpdvd => ?_⟩
    have hn0 : n ≠ 0 := by omega
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hn0⟩
    exact (Nat.cast_le.mpr (hs p hmem)).trans (Nat.floor_le hy)

/-- `1` always belongs to `smoothSet x y` for `1 ≤ x`. -/
theorem one_mem_smoothSet {x y : ℝ} (hx : 1 ≤ x) : 1 ∈ smoothSet x y := by
  simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨le_rfl, Nat.one_le_floor_iff x |>.mpr hx⟩, fun p hp hpdvd => ?_⟩
  exact absurd (Nat.dvd_one.mp hpdvd) hp.ne_one

/-- `1 ≤ (smoothSet x y).card` whenever `1 ≤ x`. -/
theorem one_le_smoothSet_card {x y : ℝ} (hx : 1 ≤ x) : (1 : ℝ) ≤ ((smoothSet x y).card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr ⟨1, one_mem_smoothSet hx⟩

/-- Congruence `q ∣ (n - a)` in `ℤ` is equivalent to equality in `ZMod q`. -/
theorem int_dvd_sub_iff_zmod_eq (q n : ℕ) (a : ℤ) :
    ((q : ℤ) ∣ ((n : ℤ) - a)) ↔ ((n : ZMod q) = (a : ZMod q)) := by
  rw [show (n : ZMod q) = ((n : ℤ) : ZMod q) by simp]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · intro h
    simpa using h.neg_right
  · intro h
    simpa using h.neg_right

/-- Coprimality of `q` and `Int.natAbs a` makes `(a : ZMod q)` a unit. -/
theorem isUnit_intCast_zmod_of_coprime {q : ℕ} {a : ℤ} (h : Nat.Coprime q (Int.natAbs a)) :
    IsUnit (a : ZMod q) := by
  have hcop : Nat.Coprime (Int.natAbs a) q := h.symm
  have hu : IsUnit ((Int.natAbs a : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  rcases Int.natAbs_eq a with ha | ha
  · rwa [ha, Int.cast_natCast]
  · rw [ha, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

/-! ### Part A: Polylog-threshold GRH Lindelof and character sum bounds -/

private noncomputable def hpathP (t u : ℝ) : ℂ :=
  ((3 / 2 - u : ℝ) : ℂ) + (t : ℂ) * I

private lemma hpathP_re (t u : ℝ) : (hpathP t u).re = 3 / 2 - u := by
  simp [hpathP]

private lemma hpathP_im (t u : ℝ) : (hpathP t u).im = t := by
  simp [hpathP]

private lemma hpathP_hasDerivAt (t u : ℝ) :
    HasDerivAt (hpathP t) (((-1 : ℝ) : ℂ)) u := by
  have h1 : HasDerivAt (fun y : ℝ => (3 / 2 : ℝ) - y) (-1 : ℝ) u :=
    (hasDerivAt_id u).const_sub (3 / 2 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ => ((3 / 2 - y : ℝ) : ℂ)) (((-1 : ℝ) : ℂ)) u :=
    h1.ofReal_comp
  exact h2.add_const ((t : ℂ) * I)

private theorem smoothL_horizontal_gronwall_polylog {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ)
    (c K σ t : ℝ) (hσ1 : 0 < σ) (hσ2 : σ ≤ 3 / 2)
    (hc : ‖smoothL χ Y (hpathP t 0)‖ ≤ c)
    (hK : ∀ y : ℝ, 0 ≤ y → y ≤ 3 / 2 - σ →
      ‖logDeriv (smoothL χ Y) (hpathP t y)‖ ≤ K) :
    ‖smoothL χ Y (hpathP t (3 / 2 - σ))‖ ≤ c * Real.exp (K * (3 / 2 - σ)) := by
  have hder : ∀ y ∈ Set.Icc (0 : ℝ) (3 / 2 - σ),
      HasDerivAt (smoothL χ Y ∘ hpathP t)
        (((-1 : ℝ) : ℂ) • deriv (smoothL χ Y) (hpathP t y)) y := by
    intro y hy
    have hre : 0 < (hpathP t y).re := by rw [hpathP_re]; linarith [hy.2]
    have hout : HasDerivAt (smoothL χ Y) (deriv (smoothL χ Y) (hpathP t y)) (hpathP t y) :=
      (smoothL_differentiableAt χ Y hre).hasDerivAt
    exact HasDerivAt.scomp (h := hpathP t) (g₁ := smoothL χ Y) y hout (hpathP_hasDerivAt t y)
  have hcont : ContinuousOn (smoothL χ Y ∘ hpathP t) (Set.Icc 0 (3 / 2 - σ)) :=
    fun y hy => (hder y hy).continuousAt.continuousWithinAt
  have ha : ‖(smoothL χ Y ∘ hpathP t) 0‖ ≤ c := by rw [Function.comp_apply]; exact hc
  have hbd : ∀ y ∈ Set.Ico (0 : ℝ) (3 / 2 - σ),
      ‖((-1 : ℝ) : ℂ) • deriv (smoothL χ Y) (hpathP t y)‖ ≤
        K * ‖(smoothL χ Y ∘ hpathP t) y‖ + 0 := by
    intro y hy
    have hk := hK y hy.1 hy.2.le
    have hre : 0 < (hpathP t y).re := by rw [hpathP_re]; linarith [hy.2]
    have hne := smoothL_ne_zero χ Y hre
    have hd : deriv (smoothL χ Y) (hpathP t y) =
        logDeriv (smoothL χ Y) (hpathP t y) * smoothL χ Y (hpathP t y) := by
      rw [logDeriv_apply, div_mul_cancel₀ _ hne]
    rw [Function.comp_apply, norm_smul, hd, norm_mul, add_zero]
    have h1 : ‖((-1 : ℝ) : ℂ)‖ = 1 := by simp
    rw [h1, one_mul]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := smoothL χ Y ∘ hpathP t)
    (f' := fun y => ((-1 : ℝ) : ℂ) • deriv (smoothL χ Y) (hpathP t y))
    (δ := c) (K := K) (ε := 0) (a := 0) (b := 3 / 2 - σ)
    hcont (fun y hy => (hder y ⟨hy.1, hy.2.le⟩).hasDerivWithinAt) ha hbd
    (3 / 2 - σ) ⟨by linarith, le_refl _⟩
  rw [gronwallBound_ε0, sub_zero, Function.comp_apply] at hgron
  exact hgron

/-- Uniform GRH Lindelof bound for `smoothL χ Y s` down to polylogarithmic `Y ≥ (log N)^C_exp`. -/
theorem smoothL_lindelof_polylog (C_exp η η' : ℝ) (hη : 0 < η) (hη8 : η ≤ 1 / 8)
    (hCexp : 3 / η ≤ C_exp) (hη' : 0 < η') :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ (N Y q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        X₀ ≤ N → (Real.log (N : ℝ)) ^ C_exp ≤ (Y : ℝ) → Y ≤ N → q ≤ N → χ ≠ 1 →
        ∀ s : ℂ, 1 / 2 + 2 * η ≤ s.re → |s.im| ≤ (N : ℝ) ^ (4 : ℕ) →
          ‖smoothL χ Y s‖ ≤ C * ((q : ℝ) * (2 + |s.im|)) ^ η' := by
  obtain ⟨c_r, hc_r, hR⟩ := norm_smoothL_right_le
  obtain ⟨C_eu, hC_eu, hEu⟩ := neg_logDeriv_smoothL_sub_vonMangoldt_le η hη
  obtain ⟨C_co, hC_co, hCo⟩ := norm_shifted_vonMangoldt_sub_neg_logDeriv_le η hη hη8
  obtain ⟨A, hA1, hA⟩ := KcKer.ld_interp η hη (by linarith)
  obtain ⟨C₀, hC₀, habs⟩ := KcKer.absorb (A + C_eu + 1) η η' (by linarith) hη (by linarith) hη'
  let X₀ : ℕ := max 16 ⌈Real.exp (max 2 (20 * C_co))⌉₊
  have hX₀16 : 16 ≤ X₀ := le_max_left _ _
  refine ⟨c_r * Real.exp (η' + C₀), by positivity, X₀, hX₀16, ?_⟩
  intro N Y q _ χ hN hYN hYleN hqN hχ s hsre hsim
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hbase : 1 ≤ (q : ℝ) * (2 + |s.im|) := KcKer.one_le_qt _ hq1 _ (abs_nonneg _)
  have hbase0 : 0 < (q : ℝ) * (2 + |s.im|) := by linarith
  have hpow1 : 1 ≤ ((q : ℝ) * (2 + |s.im|)) ^ η' := Real.one_le_rpow hbase hη'.le
  have hexp1 : 1 ≤ Real.exp (η' + C₀) := Real.one_le_exp (by linarith)
  by_cases h32 : 3 / 2 ≤ s.re
  · have h1 := hR q χ Y s h32
    have h2 : c_r ≤ c_r * Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η' := by
      have : c_r * 1 * 1 ≤ c_r * Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η' :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (by linarith)) hpow1 (by norm_num) (by positivity)
      linarith
    linarith
  · have hlt : s.re ≤ 3 / 2 := le_of_lt (not_le.mp h32)
    have hN16 : 16 ≤ N := le_trans hX₀16 hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNexp : Real.exp (max 2 (20 * C_co)) ≤ (N : ℝ) := by
      have h1 : ⌈Real.exp (max 2 (20 * C_co))⌉₊ ≤ N := le_trans (le_max_right _ _) hN
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hlogN_ge : max 2 (20 * C_co) ≤ Real.log (N : ℝ) := by
      calc max 2 (20 * C_co) = Real.log (Real.exp (max 2 (20 * C_co))) := (Real.log_exp _).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hNexp
    have hlogN2 : 2 ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlogN_ge
    have hlogN20 : 20 * C_co ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hlogN_ge
    have hlogN1 : 1 ≤ Real.log (N : ℝ) := by linarith
    have hlogNpos : 0 < Real.log (N : ℝ) := by linarith
    have hCexp_mul : 3 ≤ C_exp * η := (div_le_iff₀ hη).mp hCexp
    have hCexp1 : 1 ≤ C_exp := by nlinarith
    have hN2 : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ C_exp := by
      calc (2 : ℝ) ≤ Real.log (N : ℝ) := hlogN2
        _ = (Real.log (N : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (Real.log (N : ℝ)) ^ C_exp := Real.rpow_le_rpow_of_exponent_le hlogN1 hCexp1
    have hY2 : 2 ≤ Y := by
      have : (2 : ℝ) ≤ (Y : ℝ) := le_trans hN2 hYN
      exact_mod_cast this
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
    have hYneg : (Y : ℝ) ^ (-η) ≤ (Real.log (N : ℝ)) ^ (-3 : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hlogNpos C_exp) hYN (by linarith : -η ≤ 0)
      rw [← Real.rpow_mul hlogNpos.le] at h1
      have h2 : (Real.log (N : ℝ)) ^ (C_exp * -η) ≤ (Real.log (N : ℝ)) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlogN1 (by linarith)
      exact le_trans h1 h2
    have hqt_le : (q : ℝ) * (2 + |s.im|) ≤ 3 * (N : ℝ) ^ (5 : ℕ) := by
      have hqR : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqN
      have h1N4 : (1 : ℝ) ≤ (N : ℝ) ^ (4 : ℕ) := one_le_pow₀ (by exact_mod_cast (show 1 ≤ N by omega))
      calc (q : ℝ) * (2 + |s.im|) ≤ (N : ℝ) * (2 + (N : ℝ) ^ (4 : ℕ)) := by gcongr
        _ ≤ (N : ℝ) * (3 * (N : ℝ) ^ (4 : ℕ)) := by nlinarith
        _ = 3 * (N : ℝ) ^ (5 : ℕ) := by ring
    have hlog_qt : Real.log ((q : ℝ) * (2 + |s.im|)) ≤ Real.log (3 * (N : ℝ) ^ (5 : ℕ)) :=
      Real.log_le_log hbase0 hqt_le
    have hlog_Y : Real.log (Y : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hYpos (by exact_mod_cast hYleN)
    have hlog_qt_nn : 0 ≤ Real.log ((q : ℝ) * (2 + |s.im|)) := Real.log_nonneg hbase
    have hlog_Y_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))
    have hlog3N5 : Real.log (3 * (N : ℝ) ^ (5 : ℕ)) ≤ 5 * Real.log (N : ℝ) + 2 := by
      have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      rw [Real.log_mul (by norm_num) (pow_ne_zero 5 hNpos.ne'), Real.log_pow]
      push_cast; linarith
    have htail_le_one :
        C_co * (Y : ℝ) ^ (-η) *
          (Real.log ((q : ℝ) * (2 + |s.im|)) + Real.log (Y : ℝ) + 1) *
          (Real.log (Y : ℝ) + 1) ≤ 1 := by
      have hfac1 : Real.log ((q : ℝ) * (2 + |s.im|)) + Real.log (Y : ℝ) + 1 ≤
          7 * Real.log (N : ℝ) + 3 := by linarith
      have hfac2 : Real.log (Y : ℝ) + 1 ≤ Real.log (N : ℝ) + 1 := by linarith
      have hprod : (7 * Real.log (N : ℝ) + 3) * (Real.log (N : ℝ) + 1) ≤
          20 * (Real.log (N : ℝ)) ^ 2 := by nlinarith
      have hneg3 : (Real.log (N : ℝ)) ^ (-3 : ℝ) = ((Real.log (N : ℝ)) ^ 3)⁻¹ := by
        rw [Real.rpow_neg hlogNpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc C_co * (Y : ℝ) ^ (-η) *
              (Real.log ((q : ℝ) * (2 + |s.im|)) + Real.log (Y : ℝ) + 1) *
              (Real.log (Y : ℝ) + 1)
          ≤ C_co * (Real.log (N : ℝ)) ^ (-3 : ℝ) *
              (7 * Real.log (N : ℝ) + 3) * (Real.log (N : ℝ) + 1) := by
            have h1 : C_co * (Y : ℝ) ^ (-η) ≤ C_co * (Real.log (N : ℝ)) ^ (-3 : ℝ) :=
              mul_le_mul_of_nonneg_left hYneg hC_co.le
            have h12 : C_co * (Y : ℝ) ^ (-η) *
                (Real.log ((q : ℝ) * (2 + |s.im|)) + Real.log (Y : ℝ) + 1) ≤
                C_co * (Real.log (N : ℝ)) ^ (-3 : ℝ) * (7 * Real.log (N : ℝ) + 3) :=
              mul_le_mul h1 hfac1 (by linarith) (by positivity)
            exact mul_le_mul h12 hfac2 (by linarith) (by positivity)
        _ = C_co * (Real.log (N : ℝ)) ^ (-3 : ℝ) *
              ((7 * Real.log (N : ℝ) + 3) * (Real.log (N : ℝ) + 1)) := by ring
        _ ≤ C_co * (Real.log (N : ℝ)) ^ (-3 : ℝ) * (20 * (Real.log (N : ℝ)) ^ 2) := by
            gcongr
        _ = (20 * C_co) / Real.log (N : ℝ) := by
            rw [hneg3]
            field_simp [hlogNpos.ne']
        _ ≤ 1 := (div_le_one hlogNpos).mpr hlogN20
    set ℓ : ℝ := Real.log ((q : ℝ) * (2 + |s.im|)) with hℓ
    set K : ℝ := (A + C_eu + 1) * (ℓ + 1) ^ (1 - η) with hK
    have hℓ0 : 0 ≤ ℓ := hlog_qt_nn
    have hpow_ge1 : 1 ≤ (ℓ + 1) ^ (1 - η) := Real.one_le_rpow (by linarith) (by linarith)
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    have hK_bd : ∀ y : ℝ, 0 ≤ y → y ≤ 3 / 2 - s.re →
        ‖logDeriv (smoothL χ Y) (hpathP s.im y)‖ ≤ K := by
      intro y hy1 hy2
      have hre1 : 1 / 2 + 2 * η ≤ (hpathP s.im y).re := by rw [hpathP_re]; linarith
      have hre2 : (hpathP s.im y).re ≤ 3 / 2 := by rw [hpathP_re]; linarith
      have him : (hpathP s.im y).im = s.im := hpathP_im s.im y
      have heu := hEu q χ Y (hpathP s.im y) hre1
      have hco := hCo q χ hχ Y hY2 (hpathP s.im y) hre1 hre2
      rw [him] at hco
      have hld := hA q χ hχ (3 / 2 - y) s.im (by linarith) (by linarith)
      have hld_eq : (((3 / 2 - y : ℝ) : ℂ) + (s.im : ℂ) * I) = hpathP s.im y := rfl
      rw [hld_eq] at hld
      have htri : ‖logDeriv (smoothL χ Y) (hpathP s.im y)‖ ≤
          ‖logDeriv χ.LFunction (hpathP s.im y)‖ + C_eu + 1 := by
        have h1 : ‖-logDeriv (smoothL χ Y) (hpathP s.im y)‖ ≤
            ‖(-logDeriv (smoothL χ Y) (hpathP s.im y)) -
              ∑ n ∈ Finset.range (Y + 1),
                GoldbachSmoothing.twistedCoefficient χ n * ((n : ℂ) ^ (-hpathP s.im y))‖ +
            ‖(∑ n ∈ Finset.range (Y + 1),
                GoldbachSmoothing.twistedCoefficient χ n * ((n : ℂ) ^ (-hpathP s.im y))) -
              (-logDeriv χ.LFunction (hpathP s.im y))‖ +
            ‖-logDeriv χ.LFunction (hpathP s.im y)‖ := by
          have := norm_add_le
            ((-logDeriv (smoothL χ Y) (hpathP s.im y)) -
              ∑ n ∈ Finset.range (Y + 1),
                GoldbachSmoothing.twistedCoefficient χ n * ((n : ℂ) ^ (-hpathP s.im y)))
            ((∑ n ∈ Finset.range (Y + 1),
                GoldbachSmoothing.twistedCoefficient χ n * ((n : ℂ) ^ (-hpathP s.im y))) -
              (-logDeriv χ.LFunction (hpathP s.im y)) + (-logDeriv χ.LFunction (hpathP s.im y)))
          have h2 := norm_add_le
            ((∑ n ∈ Finset.range (Y + 1),
                GoldbachSmoothing.twistedCoefficient χ n * ((n : ℂ) ^ (-hpathP s.im y))) -
              (-logDeriv χ.LFunction (hpathP s.im y)))
            (-logDeriv χ.LFunction (hpathP s.im y))
          have heq : ((-logDeriv (smoothL χ Y) (hpathP s.im y)) -
              ∑ n ∈ Finset.range (Y + 1),
                GoldbachSmoothing.twistedCoefficient χ n * ((n : ℂ) ^ (-hpathP s.im y))) +
            ((∑ n ∈ Finset.range (Y + 1),
                GoldbachSmoothing.twistedCoefficient χ n * ((n : ℂ) ^ (-hpathP s.im y))) -
              (-logDeriv χ.LFunction (hpathP s.im y)) + (-logDeriv χ.LFunction (hpathP s.im y))) =
            -logDeriv (smoothL χ Y) (hpathP s.im y) := by ring
          rw [heq] at this
          linarith
        rw [norm_neg, norm_neg] at h1
        linarith
      calc ‖logDeriv (smoothL χ Y) (hpathP s.im y)‖
          ≤ A * (ℓ + 1) ^ (1 - η) + C_eu + 1 := by linarith
        _ ≤ A * (ℓ + 1) ^ (1 - η) + (C_eu + 1) * (ℓ + 1) ^ (1 - η) := by
            have hle := mul_le_mul_of_nonneg_left hpow_ge1 (show (0 : ℝ) ≤ C_eu + 1 by linarith)
            linarith
        _ = K := by rw [hK]; ring
    have hs_eq : hpathP s.im (3 / 2 - s.re) = s := by
      have h0 : (3 / 2 - (3 / 2 - s.re) : ℝ) = s.re := by ring
      rw [hpathP, h0]
      exact Complex.re_add_im s
    have hgron := smoothL_horizontal_gronwall_polylog χ Y c_r K s.re s.im (by linarith) hlt
      (hR q χ Y _ (by rw [hpathP_re]; linarith)) hK_bd
    rw [hs_eq] at hgron
    have h2 : K * (3 / 2 - s.re) ≤ η' * ℓ + (η' + C₀) := by
      have h3 : K * (3 / 2 - s.re) ≤ K * 1 := mul_le_mul_of_nonneg_left (by linarith) hK0
      have h4 := habs (ℓ + 1) (by linarith)
      rw [hK] at h3 ⊢
      linarith
    have h5 : Real.exp (K * (3 / 2 - s.re)) ≤
        Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η' := by
      calc Real.exp (K * (3 / 2 - s.re)) ≤ Real.exp (η' * ℓ + (η' + C₀)) := Real.exp_le_exp.mpr h2
        _ = Real.exp (η' + C₀) * Real.exp (ℓ * η') := by rw [Real.exp_add]; ring_nf
        _ = Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η' := by
            rw [Real.rpow_def_of_pos hbase0]
    calc ‖smoothL χ Y s‖ ≤ c_r * Real.exp (K * (3 / 2 - s.re)) := hgron
      _ ≤ c_r * (Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η') :=
          mul_le_mul_of_nonneg_left h5 (by linarith)
      _ = c_r * Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η' := by ring

private lemma norm_seg_inv_sq_le_p {g : ℝ → ℂ} {T M A : ℝ}
    (hT : 0 < T) (hM : T ≤ M) (hA : 0 ≤ A)
    (hgb : ∀ t ∈ Set.Icc T M, ‖g t‖ ≤ A / t ^ 2) :
    ‖∫ t in T..M, g t‖ ≤ A / T := by
  have hcont : ContinuousOn (fun t : ℝ => A * t ^ (-2 : ℝ)) (Set.uIcc T M) := by
    rw [Set.uIcc_of_le hM]
    refine continuousOn_const.mul ?_
    intro t ht
    exact (Real.continuousAt_rpow_const t (-2 : ℝ) (Or.inl (lt_of_lt_of_le hT ht.1).ne')).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ => A * t ^ (-2 : ℝ)) volume T M :=
    hcont.intervalIntegrable
  have hle : ∀ᵐ t ∂volume, t ∈ Set.Ioc T M → ‖g t‖ ≤ A * t ^ (-2 : ℝ) := by
    filter_upwards with t ht
    have htpos : 0 < t := lt_of_lt_of_le hT ht.1.le
    have h1 := hgb t ⟨ht.1.le, ht.2⟩
    have hpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by rw [Real.rpow_neg htpos.le, Real.rpow_two]
    rw [hpow, ← div_eq_mul_inv]
    exact h1
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hM hle hint
  have hzero_not_mem : (0 : ℝ) ∉ Set.uIcc T M := by
    rw [Set.uIcc_of_le hM]; intro h0; linarith [h0.1]
  have hrpow : ∫ t in T..M, t ^ (-2 : ℝ) = (M ^ ((-2 : ℝ) + 1) - T ^ ((-2 : ℝ) + 1)) / ((-2 : ℝ) + 1) :=
    integral_rpow (Or.inr ⟨by norm_num, hzero_not_mem⟩)
  have hval : ∫ t in T..M, A * t ^ (-2 : ℝ) = A * (T⁻¹ - M⁻¹) := by
    rw [intervalIntegral.integral_const_mul, hrpow]
    have hm1 : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [hm1, Real.rpow_neg_one, Real.rpow_neg_one]; ring
  rw [hval] at hnorm
  have hMpos : 0 < M := lt_of_lt_of_le hT hM
  have hsub : T⁻¹ - M⁻¹ ≤ T⁻¹ := by have : 0 ≤ M⁻¹ := inv_nonneg.mpr hMpos.le; linarith
  calc ‖∫ t in T..M, g t‖ ≤ A * (T⁻¹ - M⁻¹) := hnorm
    _ ≤ A * T⁻¹ := mul_le_mul_of_nonneg_left hsub hA
    _ = A / T := by rw [div_eq_mul_inv]

private lemma norm_full_sub_trunc_le_p {F : ℝ → ℂ} (hF : Integrable F)
    {T A : ℝ} (hT : 0 < T) (hA : 0 ≤ A)
    (hbound : ∀ t : ℝ, T ≤ |t| → ‖F t‖ ≤ A / t ^ 2) :
    ‖(∫ t : ℝ, F t) - (∫ t in (-T)..T, F t)‖ ≤ 2 * A / T := by
  have hlim : Tendsto (fun M : ℝ => ‖(∫ t in (-M)..M, F t) - (∫ t in (-T)..T, F t)‖)
      atTop (𝓝 ‖(∫ t : ℝ, F t) - (∫ t in (-T)..T, F t)‖) :=
    ((MeasureTheory.intervalIntegral_tendsto_integral hF tendsto_neg_atTop_atBot tendsto_id).sub_const _).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop T] with M hM
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (a := -M) (b := -T)) (hF.intervalIntegrable (a := -T) (b := T))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (a := -M) (b := T)) (hF.intervalIntegrable (a := T) (b := M))
  have hdiff : (∫ t in (-M)..M, F t) - (∫ t in (-T)..T, F t) =
      (∫ t in (-M)..(-T), F t) + (∫ t in T..M, F t) := by rw [← h2, ← h1]; ring
  rw [hdiff]
  have hpos : ‖∫ t in T..M, F t‖ ≤ A / T :=
    norm_seg_inv_sq_le_p hT hM hA fun t ht =>
      hbound t (by rw [abs_of_pos (lt_of_lt_of_le hT ht.1)]; exact ht.1)
  have hneg_eq : (∫ t in (-M)..(-T), F t) = ∫ t in T..M, F (-t) :=
    (intervalIntegral.integral_comp_neg (a := T) (b := M) (f := F)).symm
  have hneg : ‖∫ t in (-M)..(-T), F t‖ ≤ A / T := by
    rw [hneg_eq]
    refine norm_seg_inv_sq_le_p hT hM hA fun t ht => ?_
    have h := hbound (-t) (by rw [abs_neg, abs_of_pos (lt_of_lt_of_le hT ht.1)]; exact ht.1)
    simpa [neg_sq] using h
  calc ‖(∫ t in (-M)..(-T), F t) + (∫ t in T..M, F t)‖
      ≤ ‖∫ t in (-M)..(-T), F t‖ + ‖∫ t in T..M, F t‖ := norm_add_le _ _
    _ ≤ A / T + A / T := add_le_add hneg hpos
    _ = 2 * A / T := by ring

private lemma norm_rpow_seg_le_p {g : ℝ → ℂ} {h T A η' : ℝ}
    (hh : 0 < h) (hT : h ≤ T) (hA : 0 ≤ A) (hη'0 : 0 < η') (hη'1 : η' ≤ 1 / 2)
    (hgb : ∀ t ∈ Set.Icc h T, ‖g t‖ ≤ A * t ^ (η' - 2)) :
    ‖∫ t in h..T, g t‖ ≤ 2 * A * h ^ (η' - 1) := by
  have hcont : ContinuousOn (fun t : ℝ => A * t ^ (η' - 2)) (Set.uIcc h T) := by
    rw [Set.uIcc_of_le hT]
    refine continuousOn_const.mul ?_
    intro t ht
    exact (Real.continuousAt_rpow_const t (η' - 2) (Or.inl (lt_of_lt_of_le hh ht.1).ne')).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ => A * t ^ (η' - 2)) volume h T :=
    hcont.intervalIntegrable
  have hle : ∀ᵐ t ∂volume, t ∈ Set.Ioc h T → ‖g t‖ ≤ A * t ^ (η' - 2) := by
    filter_upwards with t ht; exact hgb t ⟨ht.1.le, ht.2⟩
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hT hle hint
  have hzero_not_mem : (0 : ℝ) ∉ Set.uIcc h T := by
    rw [Set.uIcc_of_le hT]; intro h0; linarith [h0.1]
  have hrpow : ∫ t in h..T, t ^ (η' - 2) = (T ^ (η' - 2 + 1) - h ^ (η' - 2 + 1)) / (η' - 2 + 1) :=
    integral_rpow (Or.inr ⟨by linarith, hzero_not_mem⟩)
  have hval : ∫ t in h..T, A * t ^ (η' - 2) = A * ((h ^ (η' - 1) - T ^ (η' - 1)) / (1 - η')) := by
    rw [intervalIntegral.integral_const_mul, hrpow]
    have he1 : η' - 2 + 1 = η' - 1 := by ring
    rw [he1]
    have hne : 1 - η' ≠ 0 := by linarith
    have hne' : η' - 1 ≠ 0 := by linarith
    field_simp [hne, hne']; ring
  rw [hval] at hnorm
  have hTpow_nn : 0 ≤ T ^ (η' - 1) := Real.rpow_nonneg (le_trans hh.le hT) _
  have h1m_pos : 0 < 1 - η' := by linarith
  have hfrac : (h ^ (η' - 1) - T ^ (η' - 1)) / (1 - η') ≤ 2 * h ^ (η' - 1) := by
    rw [div_le_iff₀ h1m_pos]
    have hhpow_nn : 0 ≤ h ^ (η' - 1) := Real.rpow_nonneg hh.le _
    nlinarith
  calc ‖∫ t in h..T, g t‖ ≤ A * ((h ^ (η' - 1) - T ^ (η' - 1)) / (1 - η')) := hnorm
    _ ≤ A * (2 * h ^ (η' - 1)) := mul_le_mul_of_nonneg_left hfrac hA
    _ = 2 * A * h ^ (η' - 1) := by ring

private lemma norm_inv_seg_le_p {g : ℝ → ℂ} {h A : ℝ}
    (hh : 1 ≤ h) (_hA : 0 ≤ A)
    (hgb : ∀ t ∈ Set.Icc (1 : ℝ) h, ‖g t‖ ≤ A / t) :
    ‖∫ t in (1 : ℝ)..h, g t‖ ≤ A * Real.log h := by
  have hcont : ContinuousOn (fun t : ℝ => A * t⁻¹) (Set.uIcc 1 h) := by
    rw [Set.uIcc_of_le hh]
    refine continuousOn_const.mul ?_
    intro t ht
    exact (continuousAt_inv₀ (by linarith [ht.1] : t ≠ 0)).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ => A * t⁻¹) volume 1 h := hcont.intervalIntegrable
  have hle : ∀ᵐ t ∂volume, t ∈ Set.Ioc (1 : ℝ) h → ‖g t‖ ≤ A * t⁻¹ := by
    filter_upwards with t ht; rw [← div_eq_mul_inv]; exact hgb t ⟨ht.1.le, ht.2⟩
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hh hle hint
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) (by linarith),
    div_one] at hnorm
  exact hnorm

private lemma norm_left_vertical_le_p {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (N Y : ℕ) (σ₀ η' C_L : ℝ)
    (hN16 : 16 ≤ N) (hqN : q ≤ N)
    (hσ1 : 1 / 2 ≤ σ₀) (hσ2 : σ₀ ≤ 1)
    (hη'0 : 0 < η') (hη'1 : η' ≤ 1 / 16) (hCL : 0 < C_L)
    (hL : ∀ t : ℝ, |t| ≤ (N : ℝ) ^ (3 : ℕ) →
      ‖smoothL χ Y ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ C_L * ((q : ℝ) * (2 + |t|)) ^ η') :
    ‖∫ t in (-((N : ℝ) ^ (3 : ℕ)))..((N : ℝ) ^ (3 : ℕ)),
        smoothL χ Y ((σ₀ : ℂ) + (t : ℂ) * I) *
          GoldbachSmoothing.kernel (N : ℝ) (Real.sqrt (N : ℝ)) ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤
      132 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) := by
  set h : ℝ := Real.sqrt (N : ℝ) with hh_def
  set T : ℝ := (N : ℝ) ^ (3 : ℕ) with hT_def
  set F : ℝ → ℂ := fun t =>
    smoothL χ Y ((σ₀ : ℂ) + (t : ℂ) * I) *
      GoldbachSmoothing.kernel (N : ℝ) h ((σ₀ : ℂ) + (t : ℂ) * I) with hF_def
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hqR : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqN
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hN_pos
  have hh4 : 4 ≤ h := by
    rw [hh_def, show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hN16R
  have hh1 : 1 ≤ h := by linarith
  have hh_le_N : h ≤ (N : ℝ) := by
    rw [hh_def]
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (N : ℝ) := Real.sqrt_sq hN_pos.le
  have hNh : (N : ℝ) + h ≤ 2 * (N : ℝ) := by linarith
  have hN_le_T : (N : ℝ) ≤ T := by rw [hT_def]; nlinarith [sq_nonneg ((N : ℝ) - 1)]
  have hh_le_T : h ≤ T := le_trans hh_le_N hN_le_T
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have h3pow : (3 : ℝ) ^ η' ≤ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 3)
  have h2powσ : (2 : ℝ) ^ σ₀ ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ2).trans_eq (Real.rpow_one 2)
  have h2powσ1 : (2 : ℝ) ^ (σ₀ + 1) ≤ 4 := by
    calc (2 : ℝ) ^ (σ₀ + 1) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by norm_num
  have hF_cont : Continuous F := by
    have hline : Continuous (fun t : ℝ => (σ₀ : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    have hre : ∀ t : ℝ, 0 < ((σ₀ : ℂ) + (t : ℂ) * I).re := fun t => by simp; linarith
    exact ((smoothL_continuousOn χ Y).comp_continuous hline hre).mul
      ((GoldbachSmoothing.kernel_analytic hN_pos hh_pos).continuousOn.comp_continuous hline hre)
  have hint : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => hF_cont.intervalIntegrable a b
  have hsplit : (∫ t in (-T)..T, F t) =
      (∫ t in (-T)..(-h), F t) + (∫ t in (-h)..(-1), F t) + (∫ t in (-1 : ℝ)..1, F t) +
      (∫ t in (1 : ℝ)..h, F t) + (∫ t in h..T, F t) := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals (hint (-T) (-h)) (hint (-h) (-1))
    have s2 := intervalIntegral.integral_add_adjacent_intervals (hint (-T) (-1)) (hint (-1) 1)
    have s3 := intervalIntegral.integral_add_adjacent_intervals (hint (-T) 1) (hint 1 h)
    have s4 := intervalIntegral.integral_add_adjacent_intervals (hint (-T) h) (hint h T)
    rw [← s4, ← s3, ← s2, ← s1]
  have hmid : ‖∫ t in (-1 : ℝ)..1, F t‖ ≤
      24 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) := by
    have hb : ∀ t ∈ Set.uIoc (-1 : ℝ) 1, ‖F t‖ ≤ 12 * C_L * (N : ℝ) ^ (σ₀ + η') := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have hL1 := hL t (le_trans ht1 (by linarith))
      have hq3 : (q : ℝ) * (2 + |t|) ≤ 3 * (N : ℝ) := by nlinarith
      have hL2 : ‖smoothL χ Y ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ 3 * C_L * (N : ℝ) ^ η' := by
        calc _ ≤ C_L * ((q : ℝ) * (2 + |t|)) ^ η' := hL1
          _ ≤ C_L * (3 * (N : ℝ)) ^ η' := by gcongr
          _ = C_L * ((3 : ℝ) ^ η' * (N : ℝ) ^ η') := by rw [Real.mul_rpow (by norm_num) hN_pos.le]
          _ ≤ C_L * (3 * (N : ℝ) ^ η') := by gcongr
          _ = 3 * C_L * (N : ℝ) ^ η' := by ring
      have hK1 := GoldbachSmoothing.norm_kernel_le hN_pos hh_pos
        (s := (σ₀ : ℂ) + (t : ℂ) * I) (by simp; linarith)
      have hre_eq : ((σ₀ : ℂ) + (t : ℂ) * I).re = σ₀ := by simp
      rw [hre_eq] at hK1
      have hnorm_ge : 1 / 2 ≤ ‖(σ₀ : ℂ) + (t : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((σ₀ : ℂ) + (t : ℂ) * I)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
          neg_zero, add_zero] at this
        rw [abs_of_pos (by linarith)] at this; linarith
      have hK2 : ‖GoldbachSmoothing.kernel (N : ℝ) h ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ 4 * (N : ℝ) ^ σ₀ := by
        calc _ ≤ ((N : ℝ) + h) ^ σ₀ / ‖(σ₀ : ℂ) + (t : ℂ) * I‖ := hK1
          _ ≤ (2 * (N : ℝ)) ^ σ₀ / (1 / 2) :=
              div_le_div₀ (by positivity) (Real.rpow_le_rpow (by positivity) hNh (by linarith))
                (by norm_num) hnorm_ge
          _ = 2 * ((2 : ℝ) ^ σ₀ * (N : ℝ) ^ σ₀) := by rw [Real.mul_rpow (by norm_num) hN_pos.le]; ring
          _ ≤ 2 * (2 * (N : ℝ) ^ σ₀) := by gcongr
          _ = 4 * (N : ℝ) ^ σ₀ := by ring
      rw [hF_def, norm_mul]
      calc _ ≤ (3 * C_L * (N : ℝ) ^ η') * (4 * (N : ℝ) ^ σ₀) :=
            mul_le_mul hL2 hK2 (norm_nonneg _) (by positivity)
        _ = 12 * C_L * ((N : ℝ) ^ σ₀ * (N : ℝ) ^ η') := by ring
        _ = 12 * C_L * (N : ℝ) ^ (σ₀ + η') := by rw [← Real.rpow_add hN_pos]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hi
    have hpow : (N : ℝ) ^ (σ₀ + η') ≤ (N : ℝ) ^ (σ₀ + 3 / 2 * η') :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc _ ≤ 12 * C_L * (N : ℝ) ^ (σ₀ + η') * 2 := hi
      _ = 24 * C_L * (N : ℝ) ^ (σ₀ + η') * 1 := by ring
      _ ≤ 24 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) := by gcongr; linarith
  have hlog_piece : ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ t in (1 : ℝ)..h, F (sgn * t)‖ ≤
        6 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) := by
    intro sgn hsgn
    have hseg := norm_inv_seg_le_p (g := fun t => F (sgn * t)) (h := h)
      (A := 6 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η')) hh1 (by positivity) (fun t ht => ?_)
    · have hlogh : Real.log h ≤ Real.log (N : ℝ) + 1 := by
        have := Real.log_le_log hh_pos hh_le_N; linarith
      exact hseg.trans (by gcongr)
    · have htpos : 0 < t := by linarith [ht.1]
      have habs : |sgn * t| = t := by rw [abs_mul, hsgn, one_mul, abs_of_pos htpos]
      have hL1 := hL (sgn * t) (by rw [habs]; exact le_trans ht.2 hh_le_T)
      rw [habs] at hL1
      have hNh_eq : (N : ℝ) * h = (N : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [hh_def, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hN_pos.le (by norm_num)]; norm_num
      have hq3h : (q : ℝ) * (2 + t) ≤ 3 * ((N : ℝ) * h) := by nlinarith [ht.1, ht.2]
      have hL2 : ‖smoothL χ Y ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖ ≤
          3 * C_L * (N : ℝ) ^ (3 / 2 * η') := by
        calc _ ≤ C_L * ((q : ℝ) * (2 + t)) ^ η' := hL1
          _ ≤ C_L * (3 * (N : ℝ) ^ ((3 : ℝ) / 2)) ^ η' := by rw [hNh_eq] at hq3h; gcongr
          _ = C_L * ((3 : ℝ) ^ η' * ((N : ℝ) ^ ((3 : ℝ) / 2)) ^ η') := by
              rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN_pos.le _)]
          _ = C_L * ((3 : ℝ) ^ η' * (N : ℝ) ^ (3 / 2 * η')) := by rw [← Real.rpow_mul hN_pos.le]
          _ ≤ C_L * (3 * (N : ℝ) ^ (3 / 2 * η')) := by gcongr
          _ = 3 * C_L * (N : ℝ) ^ (3 / 2 * η') := by ring
      have hK1 := GoldbachSmoothing.norm_kernel_le hN_pos hh_pos
        (s := (σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I) (by simp; linarith)
      have hre_eq : ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I).re = σ₀ := by simp
      rw [hre_eq] at hK1
      have hnorm_ge : t ≤ ‖(σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I‖ := by
        simpa [habs] using Complex.abs_im_le_norm ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)
      have hK2 : ‖GoldbachSmoothing.kernel (N : ℝ) h ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖ ≤
          2 * (N : ℝ) ^ σ₀ / t := by
        calc _ ≤ ((N : ℝ) + h) ^ σ₀ / ‖(σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I‖ := hK1
          _ ≤ (2 * (N : ℝ)) ^ σ₀ / t :=
              div_le_div₀ (by positivity) (Real.rpow_le_rpow (by positivity) hNh (by linarith))
                htpos hnorm_ge
          _ = ((2 : ℝ) ^ σ₀ * (N : ℝ) ^ σ₀) / t := by rw [Real.mul_rpow (by norm_num) hN_pos.le]
          _ ≤ (2 * (N : ℝ) ^ σ₀) / t := by gcongr
      rw [hF_def, norm_mul]
      calc _ ≤ (3 * C_L * (N : ℝ) ^ (3 / 2 * η')) * (2 * (N : ℝ) ^ σ₀ / t) :=
            mul_le_mul hL2 hK2 (norm_nonneg _) (by positivity)
        _ = 6 * C_L * ((N : ℝ) ^ σ₀ * (N : ℝ) ^ (3 / 2 * η')) / t := by ring
        _ = 6 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') / t := by rw [← Real.rpow_add hN_pos]
  have htail_piece : ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ t in h..T, F (sgn * t)‖ ≤
        48 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) := by
    intro sgn hsgn
    have hseg := norm_rpow_seg_le_p (g := fun t => F (sgn * t)) (h := h) (T := T)
      (A := 24 * C_L * (N : ℝ) ^ (σ₀ + 1 + η') / h) (η' := η')
      hh_pos hh_le_T (by positivity) hη'0 (by linarith) (fun t ht => ?_)
    · have hexp : (N : ℝ) ^ (σ₀ + 1 + η') / h * h ^ (η' - 1) = (N : ℝ) ^ (σ₀ + 3 / 2 * η') := by
        rw [hh_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hN_pos.le, mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
        congr 1; ring
      calc _ ≤ 2 * (24 * C_L * (N : ℝ) ^ (σ₀ + 1 + η') / h) * h ^ (η' - 1) := hseg
        _ = 48 * C_L * ((N : ℝ) ^ (σ₀ + 1 + η') / h * h ^ (η' - 1)) * 1 := by ring
        _ = 48 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * 1 := by rw [hexp]
        _ ≤ 48 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) := by gcongr; linarith
    · have htpos : 0 < t := lt_of_lt_of_le hh_pos ht.1
      have ht1 : 1 ≤ t := le_trans hh1 ht.1
      have habs : |sgn * t| = t := by rw [abs_mul, hsgn, one_mul, abs_of_pos htpos]
      have hL1 := hL (sgn * t) (by rw [habs]; exact ht.2)
      rw [habs] at hL1
      have hq3t : (q : ℝ) * (2 + t) ≤ 3 * (N : ℝ) * t := by nlinarith
      have hL2 : ‖smoothL χ Y ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖ ≤
          3 * C_L * (N : ℝ) ^ η' * t ^ η' := by
        calc _ ≤ C_L * ((q : ℝ) * (2 + t)) ^ η' := hL1
          _ ≤ C_L * ((3 * (N : ℝ)) * t) ^ η' := by gcongr
          _ = C_L * (((3 : ℝ) ^ η' * (N : ℝ) ^ η') * t ^ η') := by
              rw [Real.mul_rpow (by positivity) htpos.le, Real.mul_rpow (by norm_num) hN_pos.le]
          _ ≤ C_L * ((3 * (N : ℝ) ^ η') * t ^ η') := by gcongr
          _ = 3 * C_L * (N : ℝ) ^ η' * t ^ η' := by ring
      have hK1 := GoldbachSmoothing.norm_kernel_le_tail hN_pos hh_pos
        (s := (σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)
      have hre_eq : ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I).re = σ₀ := by simp
      rw [hre_eq] at hK1
      have hn1 : t ≤ ‖(σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I‖ := by
        simpa [habs] using Complex.abs_im_le_norm ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)
      have hn2 : t ≤ ‖(σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I + 1‖ := by
        simpa [habs] using Complex.abs_im_le_norm ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I + 1)
      have hnum : ((N : ℝ) + h) ^ (σ₀ + 1) + (N : ℝ) ^ (σ₀ + 1) ≤ 8 * (N : ℝ) ^ (σ₀ + 1) := by
        have h1 : ((N : ℝ) + h) ^ (σ₀ + 1) ≤ 4 * (N : ℝ) ^ (σ₀ + 1) := by
          calc _ ≤ (2 * (N : ℝ)) ^ (σ₀ + 1) := Real.rpow_le_rpow (by positivity) hNh (by linarith)
            _ = (2 : ℝ) ^ (σ₀ + 1) * (N : ℝ) ^ (σ₀ + 1) := Real.mul_rpow (by norm_num) hN_pos.le
            _ ≤ 4 * (N : ℝ) ^ (σ₀ + 1) := by gcongr
        have : 0 ≤ (N : ℝ) ^ (σ₀ + 1) := Real.rpow_nonneg hN_pos.le _
        linarith
      have hden : h * t * t ≤
          h * ‖(σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I‖ *
            ‖(σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I + 1‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hn1 hh_pos.le) hn2 htpos.le (by positivity)
      have hK2 : ‖GoldbachSmoothing.kernel (N : ℝ) h ((σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)‖ ≤
          8 * (N : ℝ) ^ (σ₀ + 1) / h * t ^ (-2 : ℝ) := by
        have hpow : t ^ (-2 : ℝ) = (t * t)⁻¹ := by rw [Real.rpow_neg htpos.le, Real.rpow_two, sq]
        calc _ ≤ (((N : ℝ) + h) ^ (σ₀ + 1) + (N : ℝ) ^ (σ₀ + 1)) /
                (h * ‖(σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I‖ *
                  ‖(σ₀ : ℂ) + ((sgn * t : ℝ) : ℂ) * I + 1‖) := hK1
          _ ≤ (8 * (N : ℝ) ^ (σ₀ + 1)) / (h * t * t) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 8 * (N : ℝ) ^ (σ₀ + 1) / h * (t * t)⁻¹ := by ring
          _ = 8 * (N : ℝ) ^ (σ₀ + 1) / h * t ^ (-2 : ℝ) := by rw [hpow]
      rw [hF_def, norm_mul]
      calc _ ≤ (3 * C_L * (N : ℝ) ^ η' * t ^ η') * (8 * (N : ℝ) ^ (σ₀ + 1) / h * t ^ (-2 : ℝ)) :=
            mul_le_mul hL2 hK2 (norm_nonneg _) (by positivity)
        _ = 24 * C_L * ((N : ℝ) ^ (σ₀ + 1) * (N : ℝ) ^ η') / h * (t ^ η' * t ^ (-2 : ℝ)) := by ring
        _ = 24 * C_L * (N : ℝ) ^ (σ₀ + 1 + η') / h * t ^ (η' - 2) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add htpos, show η' + (-2 : ℝ) = η' - 2 by ring]
  have hnt := htail_piece (-1) (by norm_num)
  have hpt := htail_piece 1 (by norm_num)
  have hnl := hlog_piece (-1) (by norm_num)
  have hpl := hlog_piece 1 (by norm_num)
  have hneg_tail : (∫ t in (-T)..(-h), F t) = ∫ t in h..T, F ((-1 : ℝ) * t) := by simp
  have hneg_log : (∫ t in (-h)..(-1), F t) = ∫ t in (1 : ℝ)..h, F ((-1 : ℝ) * t) := by simp
  have hpos_log : (∫ t in (1 : ℝ)..h, F t) = ∫ t in (1 : ℝ)..h, F ((1 : ℝ) * t) := by simp
  have hpos_tail : (∫ t in h..T, F t) = ∫ t in h..T, F ((1 : ℝ) * t) := by simp
  rw [← hneg_tail] at hnt; rw [← hpos_tail] at hpt
  rw [← hneg_log] at hnl; rw [← hpos_log] at hpl
  rw [hsplit]
  have htri : ‖(∫ t in (-T)..(-h), F t) + (∫ t in (-h)..(-1), F t) + (∫ t in (-1 : ℝ)..1, F t) +
        (∫ t in (1 : ℝ)..h, F t) + (∫ t in h..T, F t)‖ ≤
      ‖∫ t in (-T)..(-h), F t‖ + ‖∫ t in (-h)..(-1), F t‖ + ‖∫ t in (-1 : ℝ)..1, F t‖ +
        ‖∫ t in (1 : ℝ)..h, F t‖ + ‖∫ t in h..T, F t‖ := by
    linarith [norm_add_le ((∫ t in (-T)..(-h), F t) + (∫ t in (-h)..(-1), F t) +
      (∫ t in (-1 : ℝ)..1, F t) + (∫ t in (1 : ℝ)..h, F t)) (∫ t in h..T, F t),
      norm_add_le ((∫ t in (-T)..(-h), F t) + (∫ t in (-h)..(-1), F t) +
      (∫ t in (-1 : ℝ)..1, F t)) (∫ t in (1 : ℝ)..h, F t),
      norm_add_le ((∫ t in (-T)..(-h), F t) + (∫ t in (-h)..(-1), F t))
      (∫ t in (-1 : ℝ)..1, F t),
      norm_add_le (∫ t in (-T)..(-h), F t) (∫ t in (-h)..(-1), F t)]
  linarith

private lemma norm_horiz_seg_le_p {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (N Y : ℕ) (σ₀ η' C_L t : ℝ)
    (hN16 : 16 ≤ N) (hqN : q ≤ N)
    (hσ1 : 1 / 2 ≤ σ₀) (hσ2 : σ₀ ≤ 1)
    (hη'0 : 0 < η') (hη'1 : η' ≤ 1 / 16) (hCL : 0 < C_L)
    (ht : |t| = (N : ℝ) ^ (3 : ℕ))
    (hL : ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 2 →
      ‖smoothL χ Y ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C_L * ((q : ℝ) * (2 + |t|)) ^ η') :
    ‖∫ σ in σ₀..2,
        smoothL χ Y ((σ : ℂ) + (t : ℂ) * I) *
          GoldbachSmoothing.kernel (N : ℝ) (Real.sqrt (N : ℝ)) ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      96 * C_L := by
  set h : ℝ := Real.sqrt (N : ℝ) with hh_def
  set T : ℝ := (N : ℝ) ^ (3 : ℕ) with hT_def
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hqR : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqN
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hN_pos
  have hh1 : 1 ≤ h := by
    rw [hh_def, show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt hN1
  have hh_le_N : h ≤ (N : ℝ) := by
    rw [hh_def]
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (N : ℝ) := Real.sqrt_sq hN_pos.le
  have hNh : (N : ℝ) + h ≤ 2 * (N : ℝ) := by linarith
  have hT_pos : 0 < T := pow_pos hN_pos 3
  have h1T : 1 ≤ T := one_le_pow₀ hN1
  have h3pow : (3 : ℝ) ^ η' ≤ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 3)
  have hb : ∀ σ ∈ Set.uIoc σ₀ 2,
      ‖smoothL χ Y ((σ : ℂ) + (t : ℂ) * I) *
        GoldbachSmoothing.kernel (N : ℝ) h ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 48 * C_L := by
    intro σ hσ
    rw [Set.uIoc_of_le (by linarith : σ₀ ≤ 2)] at hσ
    have hL1 := hL σ hσ.1.le hσ.2
    rw [ht] at hL1
    have hqT : (q : ℝ) * (2 + T) ≤ 3 * (N : ℝ) ^ (4 : ℕ) := by
      have : (N : ℝ) * (3 * (N : ℝ) ^ (3 : ℕ)) = 3 * (N : ℝ) ^ (4 : ℕ) := by ring
      nlinarith [hT_def]
    have hL2 : ‖smoothL χ Y ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 3 * C_L * (N : ℝ) ^ (3 : ℕ) := by
      have hN4 : ((N : ℝ) ^ (4 : ℕ)) ^ η' ≤ (N : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast (N : ℝ) 4, ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul hN_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num; linarith)
      calc _ ≤ C_L * ((q : ℝ) * (2 + T)) ^ η' := hL1
        _ ≤ C_L * (3 * (N : ℝ) ^ (4 : ℕ)) ^ η' := by gcongr
        _ = C_L * ((3 : ℝ) ^ η' * ((N : ℝ) ^ (4 : ℕ)) ^ η') := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]
        _ ≤ C_L * (3 * (N : ℝ) ^ (3 : ℕ)) := by gcongr
        _ = 3 * C_L * (N : ℝ) ^ (3 : ℕ) := by ring
    have hK1 := GoldbachSmoothing.norm_kernel_le_tail hN_pos hh_pos (s := (σ : ℂ) + (t : ℂ) * I)
    have hre_eq : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    rw [hre_eq] at hK1
    have hn1 : T ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ := by
      rw [← ht]; simpa using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I)
    have hn2 : T ≤ ‖(σ : ℂ) + (t : ℂ) * I + 1‖ := by
      rw [← ht]; simpa using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I + 1)
    have hnum : ((N : ℝ) + h) ^ (σ + 1) + (N : ℝ) ^ (σ + 1) ≤ 16 * (N : ℝ) ^ (3 : ℕ) := by
      have h3 : (2 * (N : ℝ)) ^ (3 : ℝ) = 8 * (N : ℝ) ^ (3 : ℕ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have h1 : ((N : ℝ) + h) ^ (σ + 1) ≤ 8 * (N : ℝ) ^ (3 : ℕ) := by
        rw [← h3]
        exact (Real.rpow_le_rpow (by positivity) hNh (by linarith [hσ.1])).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hσ.2]))
      have h2 : (N : ℝ) ^ (σ + 1) ≤ 8 * (N : ℝ) ^ (3 : ℕ) := by
        rw [← h3]
        exact (Real.rpow_le_rpow hN_pos.le (by linarith) (by linarith [hσ.1])).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hσ.2]))
      linarith
    have hden : 1 * T * T ≤
        h * ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖(σ : ℂ) + (t : ℂ) * I + 1‖ :=
      mul_le_mul (mul_le_mul hh1 hn1 hT_pos.le hh_pos.le) hn2 hT_pos.le (by positivity)
    have hN3ne : (N : ℝ) ^ (3 : ℕ) ≠ 0 := pow_ne_zero 3 hN_pos.ne'
    have hK2 : ‖GoldbachSmoothing.kernel (N : ℝ) h ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        16 / (N : ℝ) ^ (3 : ℕ) := by
      calc _ ≤ (((N : ℝ) + h) ^ (σ + 1) + (N : ℝ) ^ (σ + 1)) /
              (h * ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖(σ : ℂ) + (t : ℂ) * I + 1‖) := hK1
        _ ≤ (16 * (N : ℝ) ^ (3 : ℕ)) / (1 * T * T) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 16 / (N : ℝ) ^ (3 : ℕ) := by rw [hT_def]; field_simp [hN3ne]
    rw [norm_mul]
    calc _ ≤ (3 * C_L * (N : ℝ) ^ (3 : ℕ)) * (16 / (N : ℝ) ^ (3 : ℕ)) :=
          mul_le_mul hL2 hK2 (norm_nonneg _) (by positivity)
      _ = 48 * C_L := by field_simp [hN3ne]; ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hlen : |2 - σ₀| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
  calc _ ≤ 48 * C_L * |2 - σ₀| := hi
    _ ≤ 48 * C_L * 2 := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = 96 * C_L := by ring

private lemma sum_Icc_smooth_eq_range_p {q : ℕ} (χ : DirichletCharacter ℂ q) (N Y : ℕ) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ Y), χ (n : ZMod q)) =
      ∑ n ∈ Finset.range (N + 1), smoothCoeff χ Y n := by
  rw [Finset.sum_filter]
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), smoothCoeff_zero, zero_add]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  simp [smoothCoeff, hn1]

/-- Uniform GRH bound on character sums over `Y`-smooth integers down to `Y ≥ (log N)^C_exp`. -/
theorem smooth_char_sum_bound_polylog (C_exp ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hCexp : 48 / ε ≤ C_exp) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ (N Y q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        X₀ ≤ N → (Real.log (N : ℝ)) ^ C_exp ≤ (Y : ℝ) → Y ≤ N → q ≤ N → χ ≠ 1 →
          ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ Y),
              χ (n : ZMod q)‖ ≤ C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by
  set η : ℝ := ε / 16 with hη_def
  set η' : ℝ := ε / 16 with hη'_def
  have hη : 0 < η := by positivity
  have hη8 : η ≤ 1 / 8 := by rw [hη_def]; linarith
  have hη' : 0 < η' := by positivity
  have hη'16 : η' ≤ 1 / 16 := by rw [hη'_def]; linarith
  have hCexp_η : 3 / η ≤ C_exp := by
    have : 3 / η = 48 / ε := by rw [hη_def]; field_simp; ring
    linarith
  set σ₀ : ℝ := 1 / 2 + 2 * η with hσ₀_def
  have hσ1 : 1 / 2 ≤ σ₀ := by linarith
  have hσ2 : σ₀ ≤ 1 := by linarith
  set γ : ℝ := ε / 2 - (2 * η + 3 / 2 * η') with hγ_def
  have hγ : 0 < γ := by rw [hγ_def, hη_def, hη'_def]; linarith
  obtain ⟨c_r, hc_r, hR⟩ := norm_smoothL_right_le
  obtain ⟨C_L, hCL, X₁, hX₁16, hLind⟩ := smoothL_lindelof_polylog C_exp η η' hη hη8 hCexp_η hη'
  have hlog_ev : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) + 1 ≤ (N : ℝ) ^ γ := by
    have h1 := (isLittleO_log_rpow_atTop hγ).bound (show (0 : ℝ) < 1 / 2 by norm_num)
    have h2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ γ := (tendsto_rpow_atTop hγ).eventually_ge_atTop 2
    have h3 : ∀ᶠ x : ℝ in atTop, Real.log x + 1 ≤ x ^ γ := by
      filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with x hx1 hx2 hx1'
      rw [Real.norm_of_nonneg (Real.log_nonneg hx1'),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx1
      linarith
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h3
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp hlog_ev
  refine ⟨1 + 32 * c_r + 324 * C_L, by positivity, max X₁ X₂,
    le_trans hX₁16 (le_max_left _ _), ?_⟩
  intro N Y q _ χ hN hYN hYleN hqN hχ
  have hNX₁ : X₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNX₂ : X₂ ≤ N := le_trans (le_max_right _ _) hN
  have hN16 : 16 ≤ N := le_trans hX₁16 hNX₁
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  set h : ℝ := Real.sqrt (N : ℝ) with hh_def
  set T : ℝ := (N : ℝ) ^ (3 : ℕ) with hT_def
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hN_pos
  have hh1 : 1 ≤ h := by
    rw [hh_def, show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt hN1
  have hh_le_N : h ≤ (N : ℝ) := by
    rw [hh_def]
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (N : ℝ) := Real.sqrt_sq hN_pos.le
  have hT_pos : 0 < T := pow_pos hN_pos 3
  have hT_le_N4 : T ≤ (N : ℝ) ^ (4 : ℕ) := by
    rw [hT_def]
    have hpow : (N : ℝ) ^ (4 : ℕ) = (N : ℝ) ^ (3 : ℕ) * (N : ℝ) := by ring
    nlinarith [pow_nonneg hN_pos.le 3]
  rw [sum_Icc_smooth_eq_range_p]
  have hsmooth_err := GoldbachSmoothing.norm_cutoff_sub_sharp (smoothCoeff χ Y) N hh_pos
    zero_le_one (fun n _ => norm_smoothCoeff_le_one χ Y n)
  rw [mul_one] at hsmooth_err
  have hAbs : Summable (fun n => ‖LSeries.term (smoothCoeff χ Y) (2 : ℂ) n‖) :=
    summable_norm_smoothCoeff χ Y (by norm_num)
  have hvert := GoldbachSmoothing.cutoff_tsum_eq_vertical (smoothCoeff χ Y)
    (smoothCoeff_zero χ Y) hN_pos hh_pos (σ := 2) (by norm_num) hAbs
  have hEq2 : ∀ t : ℝ, LSeries (smoothCoeff χ Y) ((2 : ℂ) + (t : ℂ) * I) =
      smoothL χ Y ((2 : ℂ) + (t : ℂ) * I) :=
    fun t => LSeries_smoothCoeff_eq_smoothL χ Y (by simp)
  have hInt : Integrable (fun t : ℝ => smoothL χ Y ((2 : ℂ) + (t : ℂ) * I) *
      GoldbachSmoothing.kernel (N : ℝ) h ((2 : ℂ) + (t : ℂ) * I)) := by
    have h0 := GoldbachSmoothing.integrable_LSeries_mul_kernel (smoothCoeff χ Y)
      hN_pos hh_pos (σ := 2) (by norm_num) hAbs
    simpa only [Complex.ofReal_ofNat, hEq2] using h0
  have hvert' : (∑' n, smoothCoeff χ Y n * GoldbachSmoothing.cutoff (N : ℝ) h n) =
      (1 / (2 * Real.pi)) • ∫ t : ℝ, smoothL χ Y ((2 : ℂ) + (t : ℂ) * I) *
        GoldbachSmoothing.kernel (N : ℝ) h ((2 : ℂ) + (t : ℂ) * I) := by
    simpa only [Complex.ofReal_ofNat, hEq2] using hvert
  have htail2 : ‖(∫ t : ℝ, smoothL χ Y ((2 : ℂ) + (t : ℂ) * I) *
        GoldbachSmoothing.kernel (N : ℝ) h ((2 : ℂ) + (t : ℂ) * I)) -
      (∫ t in (-T)..T, smoothL χ Y ((2 : ℂ) + (t : ℂ) * I) *
        GoldbachSmoothing.kernel (N : ℝ) h ((2 : ℂ) + (t : ℂ) * I))‖ ≤ 32 * c_r := by
    have hbd := norm_full_sub_trunc_le_p hInt hT_pos
      (A := 16 * c_r * (N : ℝ) ^ (3 : ℕ)) (by positivity) (fun t ht => ?_)
    · calc _ ≤ 2 * (16 * c_r * (N : ℝ) ^ (3 : ℕ)) / T := hbd
        _ = 32 * c_r := by
            rw [hT_def]
            have hN3ne : (N : ℝ) ^ (3 : ℕ) ≠ 0 := pow_ne_zero 3 hN_pos.ne'
            field_simp [hN3ne]; ring
    · have hL2 : ‖smoothL χ Y ((2 : ℂ) + (t : ℂ) * I)‖ ≤ c_r := hR q χ Y _ (by simp; norm_num)
      have hK1 := GoldbachSmoothing.norm_kernel_le_tail hN_pos hh_pos (s := (2 : ℂ) + (t : ℂ) * I)
      have hre2 : ((2 : ℂ) + (t : ℂ) * I).re = 2 := by simp
      rw [hre2] at hK1
      have ht_pos : 0 < |t| := lt_of_lt_of_le hT_pos ht
      have hn1 : |t| ≤ ‖(2 : ℂ) + (t : ℂ) * I‖ := by
        simpa using Complex.abs_im_le_norm ((2 : ℂ) + (t : ℂ) * I)
      have hn2 : |t| ≤ ‖(2 : ℂ) + (t : ℂ) * I + 1‖ := by
        simpa using Complex.abs_im_le_norm ((2 : ℂ) + (t : ℂ) * I + 1)
      have hnum : ((N : ℝ) + h) ^ ((2 : ℝ) + 1) + (N : ℝ) ^ ((2 : ℝ) + 1) ≤
          16 * (N : ℝ) ^ (3 : ℕ) := by
        have h3eq : (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) := by norm_num
        rw [h3eq, Real.rpow_natCast, Real.rpow_natCast]
        have h1 : ((N : ℝ) + h) ^ (3 : ℕ) ≤ (2 * (N : ℝ)) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
        have h2 : (2 * (N : ℝ)) ^ (3 : ℕ) = 8 * (N : ℝ) ^ (3 : ℕ) := by ring
        have h3 : 0 ≤ (N : ℝ) ^ (3 : ℕ) := pow_nonneg hN_pos.le 3
        linarith
      have hden : 1 * |t| * |t| ≤
          h * ‖(2 : ℂ) + (t : ℂ) * I‖ * ‖(2 : ℂ) + (t : ℂ) * I + 1‖ :=
        mul_le_mul (mul_le_mul hh1 hn1 ht_pos.le hh_pos.le) hn2 ht_pos.le (by positivity)
      have hK2 : ‖GoldbachSmoothing.kernel (N : ℝ) h ((2 : ℂ) + (t : ℂ) * I)‖ ≤
          16 * (N : ℝ) ^ (3 : ℕ) / t ^ 2 := by
        calc _ ≤ (((N : ℝ) + h) ^ ((2 : ℝ) + 1) + (N : ℝ) ^ ((2 : ℝ) + 1)) /
                (h * ‖(2 : ℂ) + (t : ℂ) * I‖ * ‖(2 : ℂ) + (t : ℂ) * I + 1‖) := hK1
          _ ≤ (16 * (N : ℝ) ^ (3 : ℕ)) / (1 * |t| * |t|) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 16 * (N : ℝ) ^ (3 : ℕ) / t ^ 2 := by rw [one_mul, ← sq, sq_abs]
      rw [norm_mul]
      calc _ ≤ c_r * (16 * (N : ℝ) ^ (3 : ℕ) / t ^ 2) :=
            mul_le_mul hL2 hK2 (norm_nonneg _) (by positivity)
        _ = 16 * c_r * (N : ℝ) ^ (3 : ℕ) / t ^ 2 := by ring
  set g : ℂ → ℂ := fun z => smoothL χ Y z * GoldbachSmoothing.kernel (N : ℝ) h z with hg_def
  have hg_rect_zero : Goldbach.rectBoundaryIntegral g σ₀ 2 (-T) T = 0 := by
    have hrect := Goldbach.rectBoundaryIntegral_eq_sum_residues (a := σ₀) (b := 2) (c := -T) (d := T)
      (by linarith) (by linarith) g g ∅ (fun _ => 0) (by simp)
      (by
        have hsub : (Set.Icc σ₀ 2 ×ℂ Set.Icc (-T) T) ⊆ {z : ℂ | 0 < z.re} := by
          intro z hz; have := (Complex.mem_reProdIm.mp hz).1.1; change 0 < z.re; linarith
        exact ((smoothL_continuousOn χ Y).mul
          (GoldbachSmoothing.kernel_analytic hN_pos hh_pos).continuousOn).mono hsub)
      (by
        intro z hz
        have hre : 0 < z.re := by have := (Complex.mem_reProdIm.mp hz.1).1.1; linarith
        exact (smoothL_differentiableAt χ Y hre).mul
          ((GoldbachSmoothing.kernel_analytic hN_pos hh_pos z hre).differentiableAt))
      (by intro z _; simp)
    simpa using hrect
  have hshift := Goldbach.right_vertical_integral_of_rect (f := g) (a := σ₀) (b := 2)
    (c := -T) (d := T) (R := 0) (by simpa using hg_rect_zero)
  simp only [mul_zero, add_zero] at hshift
  have hleft := norm_left_vertical_le_p χ N Y σ₀ η' C_L hN16 hqN hσ1 hσ2 hη' hη'16 hCL
    (fun t ht => by
      simpa using hLind N Y q χ hNX₁ hYN hYleN hqN hχ ((σ₀ : ℂ) + (t : ℂ) * I)
        (by simp [hσ₀_def]) (by simpa using le_trans ht hT_le_N4))
  have hbot := norm_horiz_seg_le_p χ N Y σ₀ η' C_L (-T) hN16 hqN hσ1 hσ2 hη' hη'16 hCL
    (by rw [abs_neg, abs_of_pos hT_pos])
    (fun σ hσa _ => by
      simpa using hLind N Y q χ hNX₁ hYN hYleN hqN hχ ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)
        (by simp; linarith) (by simpa [abs_of_pos hT_pos] using hT_le_N4))
  have htop := norm_horiz_seg_le_p χ N Y σ₀ η' C_L T hN16 hqN hσ1 hσ2 hη' hη'16 hCL
    (by rw [abs_of_pos hT_pos])
    (fun σ hσa _ => by
      simpa using hLind N Y q χ hNX₁ hYN hYleN hqN hχ ((σ : ℂ) + (T : ℂ) * I)
        (by simp; linarith) (by simpa [abs_of_pos hT_pos] using hT_le_N4))
  have htrunc : ‖∫ y in (-T)..T, g ((2 : ℂ) + (y : ℂ) * I)‖ ≤
      132 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) + 192 * C_L := by
    have hshift' : (∫ y in (-T)..T, g ((2 : ℂ) + (y : ℂ) * I)) =
        (∫ y in (-T)..T, g ((σ₀ : ℂ) + (y : ℂ) * I)) +
          I * ((∫ x in σ₀..2, g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
            (∫ x in σ₀..2, g ((x : ℂ) + (T : ℂ) * I))) := by
      simpa only [Complex.ofReal_ofNat] using hshift
    rw [hshift']
    have hI : ‖I * ((∫ x in σ₀..2, g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x in σ₀..2, g ((x : ℂ) + (T : ℂ) * I)))‖ ≤ 192 * C_L := by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (norm_sub_le _ _).trans (by linarith)
    exact (norm_add_le _ _).trans (add_le_add hleft hI)
  have hfull : ‖∫ t : ℝ, g ((2 : ℂ) + (t : ℂ) * I)‖ ≤
      32 * c_r + 132 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) + 192 * C_L := by
    have heq : (∫ t : ℝ, g ((2 : ℂ) + (t : ℂ) * I)) =
        ((∫ t : ℝ, g ((2 : ℂ) + (t : ℂ) * I)) - (∫ t in (-T)..T, g ((2 : ℂ) + (t : ℂ) * I))) +
          (∫ t in (-T)..T, g ((2 : ℂ) + (t : ℂ) * I)) := by ring
    rw [heq]
    have hadd := (norm_add_le _ _).trans (add_le_add htail2 htrunc)
    linarith
  have hinv_pi : 1 / (2 * Real.pi) ≤ 1 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [div_le_one (by linarith)]; linarith
  have htsum_bd : ‖∑' n, smoothCoeff χ Y n * GoldbachSmoothing.cutoff (N : ℝ) h n‖ ≤
      32 * c_r + 132 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) + 192 * C_L := by
    rw [hvert', norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : (1 / (2 * Real.pi)) * ‖∫ t : ℝ, g ((2 : ℂ) + (t : ℂ) * I)‖ ≤
        1 * ‖∫ t : ℝ, g ((2 : ℂ) + (t : ℂ) * I)‖ :=
      mul_le_mul_of_nonneg_right hinv_pi (norm_nonneg _)
    linarith
  have hsharp : ‖∑ n ∈ Finset.range (N + 1), smoothCoeff χ Y n‖ ≤
      h + (32 * c_r + 132 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) +
        192 * C_L) := by
    have heq : (∑ n ∈ Finset.range (N + 1), smoothCoeff χ Y n) =
        (∑' n, smoothCoeff χ Y n * GoldbachSmoothing.cutoff (N : ℝ) h n) -
          ((∑' n, smoothCoeff χ Y n * GoldbachSmoothing.cutoff (N : ℝ) h n) -
            ∑ n ∈ Finset.range (N + 1), smoothCoeff χ Y n) := by ring
    rw [heq]
    have hsub := norm_sub_le
      (∑' n, smoothCoeff χ Y n * GoldbachSmoothing.cutoff (N : ℝ) h n)
      ((∑' n, smoothCoeff χ Y n * GoldbachSmoothing.cutoff (N : ℝ) h n) -
        ∑ n ∈ Finset.range (N + 1), smoothCoeff χ Y n)
    linarith
  have hNpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) :=
    Real.one_le_rpow hN1 (by linarith)
  have hh_le_pow : h ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by
    rw [hh_def, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hmain_le : (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) ≤
      (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by
    calc _ ≤ (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (N : ℝ) ^ γ :=
          mul_le_mul_of_nonneg_left (hX₂ N hNX₂) (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (σ₀ + 3 / 2 * η' + γ) := (Real.rpow_add hN_pos _ _).symm
      _ = (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by congr 1; rw [hσ₀_def, hγ_def]; ring
  have h1 : 32 * c_r ≤ 32 * c_r * (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) :=
    le_mul_of_one_le_right (by positivity) hNpow_ge1
  have h2 : 192 * C_L ≤ 192 * C_L * (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) :=
    le_mul_of_one_le_right (by positivity) hNpow_ge1
  have h3 : 132 * C_L * (N : ℝ) ^ (σ₀ + 3 / 2 * η') * (Real.log (N : ℝ) + 1) ≤
      132 * C_L * (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by
    rw [mul_assoc (132 * C_L)]; exact mul_le_mul_of_nonneg_left hmain_le (by positivity)
  linarith

/-! ### Part B: Character orthogonality for AP discrepancy of arbitrary sets -/

/-- Exact character-sum expansion of AP discrepancy of a finite set `S ⊆ ℕ`. -/
theorem ap_discrepancy_eq_char_sum (S : Finset ℕ) (q : ℕ) [NeZero q] (a : ℤ)
    (ha : Nat.Coprime q (Int.natAbs a)) :
    ((((S.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
      ((S.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) =
    (Nat.totient q : ℂ)⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        χ ((a : ZMod q)⁻¹) * ∑ n ∈ S, χ (n : ZMod q) := by
  have haUnit : IsUnit (a : ZMod q) := isUnit_intCast_zmod_of_coprime ha
  have haInv : IsUnit ((a : ZMod q)⁻¹) :=
    isUnit_of_dvd_one ⟨(a : ZMod q), (ZMod.inv_mul_of_unit _ haUnit).symm⟩
  have hphi_ne : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have h1 : (((S.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) : ℂ) =
      (Nat.totient q : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * ∑ n ∈ S, χ (n : ZMod q) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Complex.ofReal_natCast, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) haUnit (n : ZMod q)
    rw [← Finset.mul_sum, horth]
    simp only [int_dvd_sub_iff_zmod_eq]
    by_cases hna : (n : ZMod q) = (a : ZMod q)
    · simp [hna, inv_mul_cancel₀ hphi_ne]
    · simp [hna, Ne.symm hna]
  have h2 : (((S.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) : ℂ) =
      (1 : DirichletCharacter ℂ q) ((a : ZMod q)⁻¹) *
        ∑ n ∈ S, (1 : DirichletCharacter ℂ q) (n : ZMod q) := by
    rw [MulChar.one_apply haInv, one_mul, Complex.ofReal_natCast, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hcop : Nat.Coprime n q
    · simp [hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hcop)]
    · simp [hcop, MulChar.map_nonunit _ (fun hu => hcop ((ZMod.isUnit_iff_coprime n q).mp hu))]
  have hsplit : (∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * ∑ n ∈ S, χ (n : ZMod q)) =
      ((1 : DirichletCharacter ℂ q) ((a : ZMod q)⁻¹) *
        ∑ n ∈ S, (1 : DirichletCharacter ℂ q) (n : ZMod q)) +
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        χ ((a : ZMod q)⁻¹) * ∑ n ∈ S, χ (n : ZMod q) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q))]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext χ
    simp [Finset.mem_erase]
  rw [Complex.ofReal_sub, Complex.ofReal_div, h1, hsplit, ← h2, Complex.ofReal_natCast,
    mul_add, div_eq_inv_mul]
  simp only [Complex.ofReal_natCast]
  ring

/-- Pointwise AP discrepancy bound from a uniform non-principal character-sum bound. -/
theorem abs_ap_discrepancy_le_of_char_bound (S : Finset ℕ) (q : ℕ) [NeZero q] (a : ℤ)
    (ha : Nat.Coprime q (Int.natAbs a)) (B : ℝ) (hB : 0 ≤ B)
    (hchar : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ n ∈ S, χ (n : ZMod q)‖ ≤ B) :
    |((S.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
      ((S.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)| ≤ B := by
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = Nat.totient q := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ap_discrepancy_eq_char_sum S q a ha]
  rw [norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul, div_le_iff₀ hphi_pos]
  calc ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          χ ((a : ZMod q)⁻¹) * ∑ n ∈ S, χ (n : ZMod q)‖
      ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ‖χ ((a : ZMod q)⁻¹) * ∑ n ∈ S, χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), B := by
        refine Finset.sum_le_sum fun χ hχ => ?_
        rw [norm_mul]
        calc ‖χ ((a : ZMod q)⁻¹)‖ * ‖∑ n ∈ S, χ (n : ZMod q)‖
            ≤ 1 * B := mul_le_mul (χ.norm_le_one _) (hchar χ (Finset.mem_filter.mp hχ).2)
                (norm_nonneg _) zero_le_one
          _ = B := one_mul _
    _ = (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card : ℝ) * B := by
        simp
    _ ≤ (Nat.totient q : ℝ) * B := by
        gcongr
        have hle : ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card ≤
            Fintype.card (DirichletCharacter ℂ q) := Finset.card_filter_le _ _
        rw [hcard] at hle
        exact_mod_cast hle
    _ = B * (Nat.totient q : ℝ) := mul_comm _ _

/-! ### Part C: CEP polylog lower bound on `smoothSet` -/

set_option maxHeartbeats 800000 in
/-- Uniform CEP lower bound `x^{1 - 2/C_exp} ≤ (smoothSet x y).card` for `y ≥ (log x)^C_exp`. -/
theorem smoothSet_card_lower_polylog (C_exp : ℝ) (hC : 4 ≤ C_exp) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x y : ℝ, X₀ ≤ x → (Real.log x) ^ C_exp ≤ y →
      x ^ (1 - 2 / C_exp) ≤ ((smoothSet x y).card : ℝ) := by
  have hcep := Conjectures.Goldbach.CanfieldErdosPomerance1983SmoothNumbersUniform
  dsimp only at hcep
  obtain ⟨X_cep, _hX_cep16, U₀, hU₀3, hCEP⟩ := hcep (1 / 4) (by norm_num) (by norm_num)
  have hU₀pos : 0 < U₀ := by linarith
  obtain ⟨c_low, hc_low, X_low, hX_low16, hLow⟩ :=
    SoundararajanHarperBV.psiSmooth_lower (1 / U₀) (by positivity)
      ((div_le_one hU₀pos).mpr (by linarith))
  have hpow_ev : ∀ᶠ x : ℝ in atTop,
      (4 : ℝ) ≤ x ^ (2 / C_exp) ∧ (4 / c_low) ≤ x ^ (2 / C_exp) ∧
      (4 : ℝ) ≤ x ^ (1 / (4 * C_exp)) := by
    have h1 := (tendsto_rpow_atTop (show (0 : ℝ) < 2 / C_exp by positivity)).eventually_ge_atTop 4
    have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 2 / C_exp by positivity)).eventually_ge_atTop (4 / c_low)
    have h3 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / (4 * C_exp) by positivity)).eventually_ge_atTop 4
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    exact ⟨hx1, hx2, hx3⟩
  obtain ⟨X_pow, hX_pow⟩ := eventually_atTop.mp hpow_ev
  let X₀ : ℝ := max (max 16 (max (X_cep : ℝ) (X_low : ℝ)))
    (max (Real.exp (Real.exp 2)) (max X_pow 100))
  refine ⟨X₀, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro x y hx hy
  have hx16 : 16 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx_cep : (X_cep : ℝ) ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hx
  have hx_low : (X_low : ℝ) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hx
  have hx_ee : Real.exp (Real.exp 2) ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx_pow : X_pow ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hx100 : 100 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hxpos : 0 < x := by linarith
  have hlogx_ge : Real.exp 2 ≤ Real.log x := by
    calc Real.exp 2 = Real.log (Real.exp (Real.exp 2)) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hx_ee
  have hlogx4 : 4 ≤ Real.log x := by
    have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hy_ge4 : 4 ≤ y := by
    have : (4 : ℝ) ≤ (Real.log x) ^ C_exp := by
      calc (4 : ℝ) ≤ Real.log x := hlogx4
        _ = (Real.log x) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (Real.log x) ^ C_exp := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  have hypos : 0 < y := by linarith
  set N : ℕ := ⌊x⌋₊
  set Y : ℕ := min N ⌊y⌋₊
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hN_ge_half : x / 2 ≤ (N : ℝ) := by linarith
  have hN_cep : X_cep ≤ N := Nat.le_floor hx_cep
  have hN_low : X_low ≤ N := Nat.le_floor hx_low
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hY_le_N : Y ≤ N := min_le_left _ _
  have hY_le_fl : Y ≤ ⌊y⌋₊ := min_le_right _ _
  have hcard_eq : ((smoothSet x y).card : ℝ) = psiSmooth N ⌊y⌋₊ := by
    rw [smoothSet_eq_primeFactors x y hypos.le]
    unfold psiSmooth isSmooth
    congr 2
    ext n
    simp [N]
  have hcard_ge : psiSmooth N Y ≤ ((smoothSet x y).card : ℝ) := by
    rw [hcard_eq]; exact psiSmooth_mono hY_le_fl
  have ⟨hxpow1, hxpow2, hxpow3⟩ := hX_pow x hx_pow
  by_cases hbigY : (N : ℝ) ^ (1 / U₀) ≤ (Y : ℝ)
  · have hlow := hLow N Y hN_low hbigY hY_le_N
    have h1 : x ^ (1 - 2 / C_exp) ≤ c_low * (N : ℝ) := by
      rw [Real.rpow_sub hxpos, Real.rpow_one]
      have hdiv : x / x ^ (2 / C_exp) ≤ c_low * (x / 2) := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hxpos _)]
        have : 2 / c_low ≤ x ^ (2 / C_exp) :=
          (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) hc_low.le).trans hxpow2
        have hmul := mul_le_mul_of_nonneg_left this (show 0 ≤ c_low * (x / 2) by positivity)
        have hsimp : c_low * (x / 2) * (2 / c_low) = x := by field_simp [hc_low.ne']
        linarith
      nlinarith
    exact h1.trans (hlow.trans hcard_ge)
  · have hY_lt_N : (Y : ℝ) < (N : ℝ) ^ (1 / U₀) := not_le.mp hbigY
    have hY_eq_fl : Y = ⌊y⌋₊ := by
      apply min_eq_right
      by_contra hgt
      have hgt' : N < ⌊y⌋₊ := lt_of_not_ge hgt
      have hN_eq : Y = N := min_eq_left hgt'.le
      rw [hN_eq] at hY_lt_N
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
      have hle : (N : ℝ) ^ (1 / U₀) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ (1 / U₀) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 ((div_le_one hU₀pos).mpr (by linarith))
          _ = (N : ℝ) := Real.rpow_one _
      linarith
    have hY_ge_half : y / 2 ≤ (Y : ℝ) := by
      rw [hY_eq_fl]
      have := Nat.lt_floor_add_one y
      linarith
    have hY2 : 2 ≤ Y := by
      have : (2 : ℝ) ≤ (Y : ℝ) := by linarith
      exact_mod_cast this
    have hYpos : (0 : ℝ) < (Y : ℝ) := by linarith
    have hlogN_le_logx : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hN_pos hN_le_x
    have hlogN_ge_half : 2 ≤ Real.log (N : ℝ) := by
      have hN_ge : Real.exp 2 ≤ (N : ℝ) := by
        have : Real.exp 2 ≤ Real.exp (Real.exp 2) / 2 := by
          have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          have h2 : (4 : ℝ) ≤ Real.exp 2 := by
            have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            nlinarith
          have h3 : (2 : ℝ) + Real.log 2 ≤ Real.exp 2 := by
            have := Real.log_two_lt_d9; linarith
          calc Real.exp 2 = Real.exp (2 + Real.log 2) / 2 := by
                rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
            _ ≤ Real.exp (Real.exp 2) / 2 := by gcongr
        linarith
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 2) hN_ge
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hlogx_pow_div : (Real.log x) ^ (C_exp - 1) ≤ (Y : ℝ) := by
      calc (Real.log x) ^ (C_exp - 1) = (Real.log x) ^ C_exp / Real.log x := by
            rw [Real.rpow_sub hlogx_pos, Real.rpow_one]
        _ ≤ (Real.log x) ^ C_exp / 2 :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hlogx_pos.le _) (by norm_num) (by linarith)
        _ ≤ y / 2 := by gcongr
        _ ≤ (Y : ℝ) := hY_ge_half
    have hscale : (Real.log (N : ℝ)) ^ (1 + 1 / 4 : ℝ) ≤ (Y : ℝ) := by
      calc (Real.log (N : ℝ)) ^ (1 + 1 / 4 : ℝ)
          ≤ (Real.log x) ^ (1 + 1 / 4 : ℝ) :=
            Real.rpow_le_rpow hlogN_pos.le hlogN_le_logx (by norm_num)
        _ ≤ (Real.log x) ^ (C_exp - 1) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (Y : ℝ) := hlogx_pow_div
    have hYgt1 : (1 : ℝ) < (Y : ℝ) := by linarith
    have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos hYgt1
    set u : ℝ := Real.log (N : ℝ) / Real.log (Y : ℝ)
    have hu_ge_U₀ : U₀ ≤ u := by
      have hlogY_lt : Real.log (Y : ℝ) < (1 / U₀) * Real.log (N : ℝ) := by
        calc Real.log (Y : ℝ) < Real.log ((N : ℝ) ^ (1 / U₀)) :=
              Real.log_lt_log hYpos hY_lt_N
          _ = (1 / U₀) * Real.log (N : ℝ) := Real.log_rpow hN_pos _
      rw [le_div_iff₀ hlogY_pos]
      have hmul := mul_le_mul_of_nonneg_left hlogY_lt.le hU₀pos.le
      have hcancel : U₀ * ((1 / U₀) * Real.log (N : ℝ)) = Real.log (N : ℝ) := by field_simp
      linarith
    have hcep_low := (hCEP N Y hN_cep hY2 hscale hu_ge_U₀).1
    have hlogY_ge : (C_exp - 1) * Real.log (Real.log x) ≤ Real.log (Y : ℝ) := by
      calc (C_exp - 1) * Real.log (Real.log x)
          = Real.log ((Real.log x) ^ (C_exp - 1)) := (Real.log_rpow hlogx_pos _).symm
        _ ≤ Real.log (Y : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hlogx_pos _) hlogx_pow_div
    have hloglogx_ge2 : 2 ≤ Real.log (Real.log x) := by
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (Real.log x) := Real.log_le_log (Real.exp_pos 2) hlogx_ge
    have hloglogx_pos : 0 < Real.log (Real.log x) := by linarith
    have hlogY_ge1 : 1 ≤ Real.log (Y : ℝ) := by nlinarith
    have hu_le_logx : u ≤ Real.log x := by
      calc u = Real.log (N : ℝ) / Real.log (Y : ℝ) := rfl
        _ ≤ Real.log (N : ℝ) := div_le_self hlogN_pos.le hlogY_ge1
        _ ≤ Real.log x := hlogN_le_logx
    have hu_pos : 0 < u := div_pos hlogN_pos hlogY_pos
    have hlogu_le : Real.log u ≤ Real.log (Real.log x) := Real.log_le_log hu_pos hu_le_logx
    have hC1_pos : 0 < C_exp - 1 := by linarith
    have hu_le_ratio : u ≤ Real.log x / ((C_exp - 1) * Real.log (Real.log x)) :=
      div_le_div₀ hlogx_pos.le hlogN_le_logx (mul_pos hC1_pos hloglogx_pos) hlogY_ge
    have hexp_bd : (1 + 1 / 4 : ℝ) * u * Real.log u ≤ (7 / (4 * C_exp)) * Real.log x := by
      have h1 : (1 + 1 / 4 : ℝ) * u * Real.log u ≤
          (5 / 4) * (Real.log x / ((C_exp - 1) * Real.log (Real.log x))) * Real.log (Real.log x) := by
        have hnn : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
        have hrat_nn : 0 ≤ Real.log x / ((C_exp - 1) * Real.log (Real.log x)) := by positivity
        calc (1 + 1 / 4 : ℝ) * u * Real.log u
            = (5 / 4) * (u * Real.log u) := by ring
          _ ≤ (5 / 4) * ((Real.log x / ((C_exp - 1) * Real.log (Real.log x))) * Real.log (Real.log x)) := by
              gcongr
          _ = _ := by ring
      have h2 : (5 / 4 : ℝ) * (Real.log x / ((C_exp - 1) * Real.log (Real.log x))) *
          Real.log (Real.log x) = (5 / (4 * (C_exp - 1))) * Real.log x := by
        field_simp [hloglogx_pos.ne', hC1_pos.ne']
      have h3 : 5 / (4 * (C_exp - 1)) ≤ 7 / (4 * C_exp) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      calc _ ≤ (5 / (4 * (C_exp - 1))) * Real.log x := by linarith
        _ ≤ (7 / (4 * C_exp)) * Real.log x := mul_le_mul_of_nonneg_right h3 hlogx_pos.le
    have hu_pow_ge : x ^ (-(7 / (4 * C_exp))) ≤ u ^ (-(1 + 1 / 4 : ℝ) * u) := by
      rw [Real.rpow_def_of_pos hxpos, Real.rpow_def_of_pos hu_pos]
      apply Real.exp_le_exp.mpr
      have : Real.log u * (-(1 + 1 / 4 : ℝ) * u) = -((1 + 1 / 4 : ℝ) * u * Real.log u) := by ring
      rw [this]
      linarith
    have hmain : x ^ (1 - 2 / C_exp) ≤ (N : ℝ) * u ^ (-(1 + 1 / 4 : ℝ) * u) := by
      have hsplit_pow : x ^ (1 - 2 / C_exp) =
          x * x ^ (-(7 / (4 * C_exp))) * x ^ (-(1 / (4 * C_exp))) := by
        calc x ^ (1 - 2 / C_exp)
            = x ^ (1 + -(7 / (4 * C_exp)) + -(1 / (4 * C_exp))) := by congr 1; ring
          _ = x ^ (1 : ℝ) * x ^ (-(7 / (4 * C_exp))) * x ^ (-(1 / (4 * C_exp))) := by
              rw [Real.rpow_add hxpos, Real.rpow_add hxpos]
          _ = x * x ^ (-(7 / (4 * C_exp))) * x ^ (-(1 / (4 * C_exp))) := by rw [Real.rpow_one]
      have hinv : x ^ (-(1 / (4 * C_exp))) ≤ 1 / 4 := by
        rw [Real.rpow_neg hxpos.le, one_div (4 : ℝ)]
        exact inv_anti₀ (by norm_num) hxpow3
      have hstep1 : x * x ^ (-(7 / (4 * C_exp))) * x ^ (-(1 / (4 * C_exp))) ≤
          (x / 2) * x ^ (-(7 / (4 * C_exp))) := by
        have hpos1 : 0 ≤ x * x ^ (-(7 / (4 * C_exp))) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hinv hpos1
        linarith
      have hstep2 : (x / 2) * x ^ (-(7 / (4 * C_exp))) ≤ (N : ℝ) * u ^ (-(1 + 1 / 4 : ℝ) * u) :=
        mul_le_mul hN_ge_half hu_pow_ge (Real.rpow_nonneg hxpos.le _) hN_pos.le
      exact hsplit_pow.le.trans (hstep1.trans hstep2)
    have hpsi : (N : ℝ) * u ^ (-(1 + 1 / 4 : ℝ) * u) ≤ psiSmooth N Y := by
      refine hcep_low.trans (le_of_eq ?_)
      unfold psiSmooth; congr 2
    exact hmain.trans (hpsi.trans hcard_ge)

/-! ### Part D: Small-modulus AP discrepancy bound for Part 2 -/

/-- For any `a ≠ 0`, `A > 0`, `0 < γ < 1/4`, and `C_exp ≥ 100 / γ`, the `L¹` AP discrepancy of
    `smoothSet x y` summed over moduli `q ≤ min Q (x^{1/2 - γ})` satisfies a power-saving bound. -/
theorem smooth_small_q_ap_bound (a : ℤ) (A γ C_exp : ℝ)
    (hA : 0 < A) (hγ : 0 < γ) (hγ4 : γ < 1 / 4) (hC : 100 / γ ≤ C_exp) :
    ∃ C_sm : ℝ, 0 < C_sm ∧
      ∀ x y Q : ℝ, 3 ≤ x → (Real.log x) ^ C_exp ≤ y → y ≤ x →
        1 ≤ Q → Q ≤ x ^ ((1 : ℝ) / 2 - γ) →
        ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
          |(((smoothSet x y).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
            (((smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) /
              (Nat.totient q : ℝ)| ≤
        C_sm * ((smoothSet x y).card : ℝ) / (Real.log x) ^ A := by
  have hC4 : 4 ≤ C_exp := by
    have : 400 ≤ 100 / γ := by
      rw [le_div_iff₀ hγ]; linarith
    linarith
  have hC_char : 48 / (γ / 2) ≤ C_exp := by
    have : 48 / (γ / 2) = 96 / γ := by ring
    have : 96 / γ ≤ 100 / γ := div_le_div_of_nonneg_right (by norm_num) hγ.le
    linarith
  obtain ⟨C_cs, hC_cs, X_cs, hX_cs16, hCS⟩ :=
    smooth_char_sum_bound_polylog C_exp (γ / 2) (by linarith) (by linarith) hC_char
  obtain ⟨X_low, hX_low16, hLow⟩ := smoothSet_card_lower_polylog C_exp hC4
  have hlog_ev : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ A ≤ x ^ (γ / 4) ∧ (2 : ℝ) ≤ (Real.log x) ^ C_exp := by
    have h1 := (isLittleO_log_rpow_rpow_atTop A (show (0 : ℝ) < γ / 4 by positivity)).bound
      (show (0 : ℝ) < 1 by norm_num)
    have h2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually_ge_atTop 2
    filter_upwards [h1, h2, eventually_ge_atTop (3 : ℝ)] with x hx1 hx2 hx3
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx1
    refine ⟨hx1, ?_⟩
    calc (2 : ℝ) ≤ Real.log x := hx2
      _ = (Real.log x) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (Real.log x) ^ C_exp := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  obtain ⟨X_log, hX_log⟩ := eventually_atTop.mp hlog_ev
  have hhalf_ev : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ C_exp / 2 ≤ (Real.log x) ^ C_exp - 1 ∧
      (Real.log (x / 2)) ^ C_exp ≤ (Real.log x) ^ C_exp / 2 + (Real.log x) ^ C_exp / 2 := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_ge_atTop (4 : ℝ)] with x hx2 hx4
    have h1 : (2 : ℝ) ≤ (Real.log x) ^ C_exp := by
      calc (2 : ℝ) ≤ Real.log x := hx2
        _ = (Real.log x) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (Real.log x) ^ C_exp := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    refine ⟨by linarith, ?_⟩
    have h2 : Real.log (x / 2) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
    have h3 : (Real.log (x / 2)) ^ C_exp ≤ (Real.log x) ^ C_exp :=
      Real.rpow_le_rpow (Real.log_nonneg (by linarith)) h2 (by linarith)
    linarith
  obtain ⟨X_h, hX_h⟩ := eventually_atTop.mp hhalf_ev
  -- Slightly smaller exponent C_exp' = 96/γ ≤ C_exp - 1 when x is large, wait: better use
  -- smooth_char_sum_bound_polylog directly with C_exp' := 96 / γ, and show (log N)^C_exp' ≤ ⌊y⌋₊!
  have hC'_le : 96 / γ + 1 ≤ C_exp := by
    have : 4 / γ ≥ 16 := by rw [ge_iff_le, le_div_iff₀ hγ]; linarith
    have : 96 / γ + 4 / γ = 100 / γ := by ring
    linarith
  obtain ⟨C_cs', hC_cs', X_cs', hX_cs'16, hCS'⟩ :=
    smooth_char_sum_bound_polylog (96 / γ) (γ / 2) (by linarith) (by linarith)
      (le_of_eq (by ring : (48 : ℝ) / (γ / 2) = 96 / γ))
  let X_big : ℝ := max (max (X_cs' : ℝ) X_low) (max X_log (max (Real.exp 4) 100))
  have hX_big3 : 3 ≤ X_big := by
    have : (100 : ℝ) ≤ X_big :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith
  let C_triv : ℝ := 2 * X_big ^ 2 * (Real.log X_big) ^ A
  refine ⟨max C_cs' (max C_triv 1), by positivity, ?_⟩
  intro x y Q hx hy_low hy_high hQ1 hQ_ub
  by_cases hbig : X_big ≤ x
  · have hx_cs' : (X_cs' : ℝ) ≤ x :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hbig
    have hx_low : X_low ≤ x :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hbig
    have hx_log : X_log ≤ x :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hbig
    have hx_e4 : Real.exp 4 ≤ x :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hbig
    have hx100 : 100 ≤ x :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hbig
    have hxpos : 0 < x := by linarith
    have hlogx4 : 4 ≤ Real.log x := by
      calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 4) hx_e4
    set N : ℕ := ⌊x⌋₊
    set Y : ℕ := ⌊y⌋₊
    have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le hxpos.le
    have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hN_cs' : X_cs' ≤ N := Nat.le_floor hx_cs'
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hY_le_N : Y ≤ N := Nat.floor_mono hy_high
    have hy_ge4 : 4 ≤ y := by
      have : (4 : ℝ) ≤ (Real.log x) ^ C_exp := by
        calc (4 : ℝ) ≤ Real.log x := hlogx4
          _ = (Real.log x) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (Real.log x) ^ C_exp := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith
    have hY_ge_log : (Real.log (N : ℝ)) ^ (96 / γ) ≤ (Y : ℝ) := by
      have h1 : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hN_pos hN_le_x
      have h2 : (Real.log (N : ℝ)) ^ (96 / γ) ≤ (Real.log x) ^ (96 / γ) :=
        Real.rpow_le_rpow (Real.log_nonneg (by linarith)) h1 (by positivity)
      have h3 : (Real.log x) ^ (96 / γ) ≤ (Real.log x) ^ C_exp / 2 := by
        calc (Real.log x) ^ (96 / γ) ≤ (Real.log x) ^ (C_exp - 1) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (Real.log x) ^ C_exp / Real.log x := by
              rw [Real.rpow_sub (by linarith), Real.rpow_one]
          _ ≤ (Real.log x) ^ C_exp / 2 :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _) (by norm_num) (by linarith)
      have h4 : y / 2 ≤ (Y : ℝ) := by
        have := Nat.lt_floor_add_one y; linarith
      linarith
    have hQ_le_x : Q ≤ x := by
      calc Q ≤ x ^ ((1 : ℝ) / 2 - γ) := hQ_ub
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = x := Real.rpow_one x
    have hflQ_le_N : ⌊Q⌋₊ ≤ N := Nat.floor_mono hQ_le_x
    have hterm : ∀ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
        |(((smoothSet x y).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
          (((smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) /
            (Nat.totient q : ℝ)| ≤ C_cs' * x ^ ((1 : ℝ) / 2 + γ / 4) := by
      intro q hq
      obtain ⟨hqI, hqcop⟩ := Finset.mem_filter.mp hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
      have hqN : q ≤ N := le_trans (Finset.mem_Icc.mp hqI).2 hflQ_le_N
      have : NeZero q := ⟨by omega⟩
      refine abs_ap_discrepancy_le_of_char_bound (smoothSet x y) q a hqcop
        (C_cs' * x ^ ((1 : ℝ) / 2 + γ / 4)) (by positivity) fun χ hχ => ?_
      rw [smoothSet_eq_primeFactors x y (by linarith)]
      have hbd := hCS' N Y q χ hN_cs' hY_ge_log hY_le_N hqN hχ
      have hNpow : (N : ℝ) ^ ((1 : ℝ) / 2 + (γ / 2) / 2) ≤ x ^ ((1 : ℝ) / 2 + γ / 4) := by
        rw [show (γ / 2) / 2 = γ / 4 by ring]
        exact Real.rpow_le_rpow hN_pos.le hN_le_x (by positivity)
      exact hbd.trans (mul_le_mul_of_nonneg_left hNpow hC_cs'.le)
    have hsum_le : ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
        |(((smoothSet x y).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
          (((smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) /
            (Nat.totient q : ℝ)| ≤
        C_cs' * x ^ (1 - 3 * γ / 4) := by
      calc _ ≤ ∑ _q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
              (C_cs' * x ^ ((1 : ℝ) / 2 + γ / 4)) := Finset.sum_le_sum hterm
        _ = ((((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))).card : ℝ)) *
              (C_cs' * x ^ ((1 : ℝ) / 2 + γ / 4)) := by simp
        _ ≤ Q * (C_cs' * x ^ ((1 : ℝ) / 2 + γ / 4)) := by
            have hcard : (((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))).card : ℝ) ≤ Q := by
              have h1 : ((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))).card ≤ ⌊Q⌋₊ := by
                simpa using Finset.card_filter_le (Finset.Icc 1 ⌊Q⌋₊) _
              exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))
            gcongr
        _ ≤ x ^ ((1 : ℝ) / 2 - γ) * (C_cs' * x ^ ((1 : ℝ) / 2 + γ / 4)) := by gcongr
        _ = C_cs' * (x ^ ((1 : ℝ) / 2 - γ) * x ^ ((1 : ℝ) / 2 + γ / 4)) := by ring
        _ = C_cs' * x ^ (1 - 3 * γ / 4) := by
            rw [← Real.rpow_add hxpos]; congr 2; ring
    have hlow_card := hLow x y hx_low hy_low
    have h2C : 2 / C_exp ≤ γ / 2 := by
      have h1 : 2 / C_exp ≤ 2 / (100 / γ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hC
      have h2 : 2 / (100 / γ) = γ / 50 := by field_simp; ring
      linarith
    have hlogA : (Real.log x) ^ A ≤ x ^ (γ / 4) := (hX_log x hx_log).1
    have hlogA_pos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos (by linarith) A
    have hfinal : C_cs' * x ^ (1 - 3 * γ / 4) ≤
        max C_cs' (max C_triv 1) * ((smoothSet x y).card : ℝ) / (Real.log x) ^ A := by
      rw [le_div_iff₀ hlogA_pos]
      calc C_cs' * x ^ (1 - 3 * γ / 4) * (Real.log x) ^ A
          ≤ C_cs' * x ^ (1 - 3 * γ / 4) * x ^ (γ / 4) := by gcongr
        _ = C_cs' * (x ^ (1 - 3 * γ / 4) * x ^ (γ / 4)) := by ring
        _ = C_cs' * x ^ (1 - γ / 2) := by rw [← Real.rpow_add hxpos]; congr 2; ring
        _ ≤ C_cs' * x ^ (1 - 2 / C_exp) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hC_cs'.le
        _ ≤ C_cs' * ((smoothSet x y).card : ℝ) := by gcongr
        _ ≤ max C_cs' (max C_triv 1) * ((smoothSet x y).card : ℝ) := by
            gcongr; exact le_max_left _ _
    exact hsum_le.trans hfinal
  · have hx_lt : x < X_big := not_le.mp hbig
    have hxpos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogA_pos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlogx_pos A
    have hQ_le_x : Q ≤ x := by
      calc Q ≤ x ^ ((1 : ℝ) / 2 - γ) := hQ_ub
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = x := Real.rpow_one x
    have hterm : ∀ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
        |(((smoothSet x y).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
          (((smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) /
            (Nat.totient q : ℝ)| ≤ 2 * x := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hc1 : (((smoothSet x y).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) ≤ x := by
        have hsub : (smoothSet x y).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)) ⊆ Finset.Icc 1 ⌊x⌋₊ :=
          (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        have hle := Finset.card_le_card hsub
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
        exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hxpos.le)
      have hc2 : (((smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) /
          (Nat.totient q : ℝ) ≤ x := by
        have hsub : (smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q) ⊆ Finset.Icc 1 ⌊x⌋₊ :=
          (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        have hle := Finset.card_le_card hsub
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
        have hnum : (((smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) ≤ x :=
          (Nat.cast_le.mpr hle).trans (Nat.floor_le hxpos.le)
        exact (div_le_self (by positivity) hphi1).trans hnum
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linarith)
    have hsum_le : ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
        |(((smoothSet x y).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
          (((smoothSet x y).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) /
            (Nat.totient q : ℝ)| ≤ 2 * x ^ 2 := by
      calc _ ≤ ∑ _q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
              (2 * x) := Finset.sum_le_sum hterm
        _ = ((((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))).card : ℝ)) *
              (2 * x) := by simp
        _ ≤ x * (2 * x) := by
            have hcard : (((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))).card : ℝ) ≤ x := by
              have h1 : ((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))).card ≤ ⌊Q⌋₊ := by
                simpa using Finset.card_filter_le (Finset.Icc 1 ⌊Q⌋₊) _
              exact ((Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))).trans hQ_le_x
            gcongr
        _ = 2 * x ^ 2 := by ring
    have hcard1 : (1 : ℝ) ≤ ((smoothSet x y).card : ℝ) := one_le_smoothSet_card (by linarith)
    rw [le_div_iff₀ hlogA_pos]
    calc _ ≤ 2 * x ^ 2 * (Real.log x) ^ A := by gcongr
      _ ≤ 2 * X_big ^ 2 * (Real.log X_big) ^ A := by gcongr
      _ = C_triv * 1 := by ring
      _ ≤ max C_cs' (max C_triv 1) * ((smoothSet x y).card : ℝ) :=
          mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _)) hcard1 zero_le_one (by positivity)

end MaynardPascadi
