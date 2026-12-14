import Mathlib
import Conjectures.QuadraticPrimes.RedAForcedCompositeLargeFactor
import Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMass.Elementary

namespace Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux

open Finset Filter
open scoped BigOperators Classical

noncomputable section

/-! ### Section 3: Even-class smoothed count, short-Poisson bound, and extended Type II -/

section EvenAnalytic

open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedTypeII
open Conjectures.QuadraticPrimes.RedAForcedTypeIIWrap

def evenCount (x : ℝ) (d : ℕ) : ℝ :=
  (classSmoothedCount 1 0 fixedWindow x d).re - (classSmoothedCount 2 1 fixedWindow x d).re

def evenError (x : ℝ) (d : ℕ) : ℝ :=
  hybridClassError 1 0 fixedWindow x d - hybridClassError 2 1 fixedWindow x d

lemma odd_coprime_two {d : ℕ} (hd : Odd d) : d.Coprime 2 := by
  exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun he =>
    Nat.not_even_iff_odd.mpr hd (even_iff_two_dvd.mpr he)).symm

lemma evenCount_eq_sum_Fq {x : ℕ} (hx : 0 < x) (hxev : Even x) {d : ℕ} (hd : Odd d) :
    evenCount (x : ℝ) d =
      ∑ k ∈ Finset.Ioc (x / 2) x,
        if d ∣ Fq k then (fixedWindow (((2 * k : ℕ) : ℝ) / (x : ℝ))).re else 0 := by
  have h1 := classSmoothedCount_eq_nat_block 1 0 (by norm_num) fixedWindow hx d fixedWindow_support
  have h2 := classSmoothedCount_eq_nat_block 2 1 (by norm_num) fixedWindow hx d fixedWindow_support
  unfold evenCount
  rw [h1, h2, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
  have hpt : ∀ n ∈ Finset.Ioc x (2 * x),
      (if Nat.mod n 1 = 0 ∧ 1 * d ∣ n ^ 2 + 1 then fixedWindow ((n : ℝ) / (x : ℝ)) else 0).re -
      (if Nat.mod n 2 = 1 ∧ 2 * d ∣ n ^ 2 + 1 then fixedWindow ((n : ℝ) / (x : ℝ)) else 0).re =
      if Even n ∧ d ∣ n ^ 2 + 1 then (fixedWindow ((n : ℝ) / (x : ℝ))).re else 0 := by
    intro n _
    have hmod1 : Nat.mod n 1 = 0 := Nat.mod_one n
    rw [one_mul]
    by_cases hdn : d ∣ n ^ 2 + 1
    · rcases Nat.even_or_odd n with hev | hodd
      · have hmod2 : Nat.mod n 2 ≠ 1 := by
          have h0 := Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp hev)
          change Nat.mod n 2 = 0 at h0
          rw [h0]; decide
        rw [ite_eq_left ⟨hmod1, hdn⟩, ite_eq_right (fun h => hmod2 h.1),
          ite_eq_left ⟨hev, hdn⟩, Complex.zero_re, sub_zero]
      · have hmod2 : Nat.mod n 2 = 1 := Nat.odd_iff.mp hodd
        have h2dvd : 2 ∣ n ^ 2 + 1 := by
          obtain ⟨m, rfl⟩ := hodd
          refine ⟨2 * m ^ 2 + 2 * m + 1, ?_⟩; ring
        have h2d : 2 * d ∣ n ^ 2 + 1 := (odd_coprime_two hd).symm.mul_dvd_of_dvd_of_dvd h2dvd hdn
        have hnev : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
        rw [ite_eq_left ⟨hmod1, hdn⟩, ite_eq_left ⟨hmod2, h2d⟩,
          ite_eq_right (fun h => hnev h.1), sub_self]
    · have h2nd : ¬ (2 * d ∣ n ^ 2 + 1) := fun h => hdn ((dvd_mul_left d 2).trans h)
      rw [ite_eq_right (fun h => hdn h.2), ite_eq_right (fun h => h2nd h.2),
        ite_eq_right (fun h => hdn h.2), Complex.zero_re, sub_self]
  refine (Finset.sum_congr rfl hpt).trans ?_
  rw [← Finset.sum_filter]
  have hbij : ∑ n ∈ (Finset.Ioc x (2 * x)).filter (fun n => Even n ∧ d ∣ n ^ 2 + 1),
        (fixedWindow ((n : ℝ) / (x : ℝ))).re =
      ∑ k ∈ (Finset.Ioc (x / 2) x).filter (fun k => d ∣ Fq k),
        (fixedWindow (((2 * k : ℕ) : ℝ) / (x : ℝ))).re := by
    refine (Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_).symm
    · intro k hk
      obtain ⟨hkI, hdk⟩ := Finset.mem_filter.mp hk
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hkI
      obtain ⟨m, rfl⟩ := hxev
      have hdiv : (m + m) / 2 = m := by omega
      rw [hdiv] at hlo
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ⟨k, by ring⟩, ?_⟩
      simpa only [Fq, show (2 * k) ^ 2 + 1 = 4 * k ^ 2 + 1 by ring] using hdk
    · intro k₁ _ k₂ _ h; omega
    · intro n hn
      obtain ⟨hnI, hev, hdn⟩ := Finset.mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hnI
      obtain ⟨k, rfl⟩ := hev
      obtain ⟨m, rfl⟩ := hxev
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩, by ring⟩
      simpa only [Fq, show (k + k) ^ 2 + 1 = 4 * k ^ 2 + 1 by ring] using hdn
    · intro _ _; rfl
  rw [hbij, Finset.sum_filter]

lemma evenError_eq_sub_main {x : ℝ} {d : ℕ} (hd : Odd d) :
    evenError x d = evenCount x d - (fixedIntegral * x / 2) * (rho d : ℝ) / (d : ℝ) := by
  unfold evenError evenCount hybridClassError hybridClassCount classMainScale fixedIntegral
  rw [ite_eq_left (Nat.coprime_one_right d), ite_eq_left (odd_coprime_two hd)]
  push_cast
  ring

lemma evenError_small_sum :
    ∀ᶠ x : ℝ in atTop, ∀ c : ℕ → ℝ, (∀ d, |c d| ≤ 4) →
      ∑ d ∈ Finset.Ioc 0 ⌊x ^ (1 - 1 / 3200 : ℝ)⌋₊, |c d * evenError x d| ≤
        x ^ (1 - 1 / 3200 : ℝ) := by
  let A : ℕ := 6400
  let Cpois : ℝ := shortPoissonConstant fixedWindow A
  have hCpois : 0 ≤ Cpois := shortPoissonConstant_nonneg fixedWindow A
  obtain ⟨Kdiv, hKdiv, hDiv⟩ := divisor_count_le_rpow (show (0 : ℝ) < 1 / 6400 by norm_num)
  let K0 : ℝ := 8 * Cpois * Kdiv * (2 : ℝ) ^ (A + 1)
  have hK0 : 0 ≤ K0 := by unfold K0; positivity
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop (K0 + 1)] with x hx4 hbig
  intro c hc
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set D : ℕ := ⌊x ^ (1 - 1 / 3200 : ℝ)⌋₊
  have hD_le : (D : ℝ) ≤ x ^ (1 - 1 / 3200 : ℝ) := Nat.floor_le (by positivity)
  have hpt : ∀ d ∈ Finset.Ioc 0 D, |c d * evenError x d| ≤ K0 * x ^ (-(1 : ℝ)) := by
    intro d hd
    have hd0 : 0 < d := (Finset.mem_Ioc.mp hd).1
    have hdD : (d : ℝ) ≤ x ^ (1 - 1 / 3200 : ℝ) :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans hD_le
    have hrho_le : (rho d : ℝ) ≤ Kdiv * x ^ (1 / 6400 : ℝ) := by
      have h1 : (rho d : ℝ) ≤ (d.divisors.card : ℝ) := by exact_mod_cast rho_le_divisor_count d
      have h2 : (d.divisors.card : ℝ) ≤ Kdiv * (d : ℝ) ^ (1 / 6400 : ℝ) := hDiv d hd0
      have hd_le_x : (d : ℝ) ≤ x := hdD.trans (by
        calc x ^ (1 - 1 / 3200 : ℝ) ≤ x ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
          _ = x := Real.rpow_one x)
      have h3 : (d : ℝ) ^ (1 / 6400 : ℝ) ≤ x ^ (1 / 6400 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg d) hd_le_x (by norm_num)
      calc (rho d : ℝ) ≤ Kdiv * (d : ℝ) ^ (1 / 6400 : ℝ) := h1.trans h2
        _ ≤ Kdiv * x ^ (1 / 6400 : ℝ) := mul_le_mul_of_nonneg_left h3 hKdiv.le
    have hbd_class : ∀ (q₀ r₀ : ℕ), 0 < q₀ → q₀ ≤ 2 → r₀ < q₀ → q₀ ∣ r₀ ^ 2 + 1 →
        |hybridClassError q₀ r₀ fixedWindow x d| ≤
          Cpois * (Kdiv * x ^ (1 / 6400 : ℝ)) * (2 * x ^ (-(1 / 3200 : ℝ))) ^ (A + 1) := by
      intro q₀ r₀ hq0 hq2 hr0 hroot
      by_cases hcop : d.Coprime q₀
      · rw [hybridClassError_eq_discrepancy_re_of_coprime hq0 hd0 hr0 hroot hcop fixedWindow fixedWindow_im x]
        have h1 : |(classSmoothedDiscrepancy q₀ r₀ fixedWindow x d).re| ≤
            ‖classSmoothedDiscrepancy q₀ r₀ fixedWindow x d‖ := Complex.abs_re_le_norm _
        have h2 := classSmoothedDiscrepancy_short_le hq0 hd0 hr0 fixedWindow A hx0
        rw [branchRoots_card_eq_rho_of_coprime hq0 hd0 hr0 hroot hcop] at h2
        have hratio : (((q₀ * d : ℕ) : ℝ) / x) ≤ 2 * x ^ (-(1 / 3200 : ℝ)) := by
          have hqR : (q₀ : ℝ) ≤ 2 := by exact_mod_cast hq2
          have hmul : ((q₀ * d : ℕ) : ℝ) ≤ 2 * x ^ (1 - 1 / 3200 : ℝ) := by
            rw [Nat.cast_mul]; exact mul_le_mul hqR hdD (Nat.cast_nonneg d) (by norm_num)
          calc ((q₀ * d : ℕ) : ℝ) / x ≤ (2 * x ^ (1 - 1 / 3200 : ℝ)) / x :=
                div_le_div_of_nonneg_right hmul hx0.le
            _ = 2 * (x ^ (1 - 1 / 3200 : ℝ) / x ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = 2 * x ^ (-(1 / 3200 : ℝ)) := by rw [← Real.rpow_sub hx0]; congr 2; norm_num
        have hpow := pow_le_pow_left₀ (by positivity) hratio (A + 1)
        exact h1.trans (h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrho_le hCpois) hpow (by positivity) (by positivity)))
      · rw [hybridClassError_eq_zero_of_not_coprime fixedWindow x hcop, abs_zero]
        positivity
    have he1 := hbd_class 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have he2 := hbd_class 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have herr : |evenError x d| ≤ 2 * (Cpois * (Kdiv * x ^ (1 / 6400 : ℝ)) * (2 * x ^ (-(1 / 3200 : ℝ))) ^ (A + 1)) := by
      unfold evenError
      set E_bd : ℝ := Cpois * (Kdiv * x ^ (1 / 6400 : ℝ)) * (2 * x ^ (-(1 / 3200 : ℝ))) ^ (A + 1)
      have htri := abs_sub (hybridClassError 1 0 fixedWindow x d) (hybridClassError 2 1 fixedWindow x d)
      linarith only [htri, he1, he2]
    have hpow_sim : x ^ (1 / 6400 : ℝ) * (2 * x ^ (-(1 / 3200 : ℝ))) ^ (A + 1) ≤
        (2 : ℝ) ^ (A + 1) * x ^ (-(1 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (-(1 / 3200 : ℝ))) (A + 1),
        ← Real.rpow_mul hx0.le]
      have hcombine : x ^ (1 / 6400 : ℝ) * ((2 : ℝ) ^ (A + 1) * x ^ (-(1 / 3200 : ℝ) * ((A + 1 : ℕ) : ℝ))) =
          (2 : ℝ) ^ (A + 1) * x ^ (1 / 6400 + (-(1 / 3200 : ℝ) * ((A + 1 : ℕ) : ℝ))) := by
        rw [Real.rpow_add hx0]; ring
      rw [hcombine]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (by positivity)
      dsimp [A]; norm_num
    rw [abs_mul]
    calc |c d| * |evenError x d|
        ≤ 4 * (2 * (Cpois * (Kdiv * x ^ (1 / 6400 : ℝ)) * (2 * x ^ (-(1 / 3200 : ℝ))) ^ (A + 1))) :=
          mul_le_mul (hc d) herr (abs_nonneg _) (by norm_num)
      _ = 8 * Cpois * Kdiv * (x ^ (1 / 6400 : ℝ) * (2 * x ^ (-(1 / 3200 : ℝ))) ^ (A + 1)) := by ring
      _ ≤ 8 * Cpois * Kdiv * ((2 : ℝ) ^ (A + 1) * x ^ (-(1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_sim (by positivity)
      _ = K0 * x ^ (-(1 : ℝ)) := by unfold K0; ring
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at hsum
  have hK_le : K0 * x ^ (-(1 : ℝ)) ≤ 1 := by
    have hx_ge : K0 ≤ x ^ (1 / 2 : ℝ) := by linarith
    have hx_ge1 : K0 ≤ x := hx_ge.trans (by
      calc x ^ (1 / 2 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x)
    calc K0 * x ^ (-(1 : ℝ)) = K0 / x := by rw [Real.rpow_neg hx0.le, Real.rpow_one, div_eq_mul_inv]
      _ ≤ 1 := (div_le_one hx0).mpr hx_ge1
  calc ∑ d ∈ Finset.Ioc 0 D, |c d * evenError x d|
      ≤ (D : ℝ) * (K0 * x ^ (-(1 : ℝ))) := hsum
    _ ≤ (D : ℝ) * 1 := mul_le_mul_of_nonneg_left hK_le (Nat.cast_nonneg D)
    _ ≤ x ^ (1 - 1 / 3200 : ℝ) := by rw [mul_one]; exact hD_le

set_option maxHeartbeats 400000 in
/-- Extended class Type II bound working for both `q₀ = 1, r₀ = 0` and `q₀ = 2, r₀ = 1`
    and down to `x ^ (1 - 1 / 2000) ≤ M * N` (instead of `2 * x ≤ M * N`). -/
lemma class_typeII_extended {q₀ r₀ : ℕ} (hq₀ : 1 ≤ q₀) (hq2 : q₀ ≤ 2) (hr₀ : r₀ < q₀)
    (hroot : q₀ ∣ r₀ ^ 2 + 1) :
    ∀ᶠ x : ℝ in atTop,
      let ν : ℝ := 1 / 100
      ∀ M N : ℝ, (2 * x) ^ ν ≤ N → N ≤ M → M ≤ (2 * x) ^ (1 - ν) →
        x ^ (1 - 1 / 2000 : ℝ) ≤ M * N →
        let α := Real.log (M * N) / Real.log (2 * x)
        let β := Real.log N / Real.log (2 * x)
        β ≤ (2 - α) / 3 - 2 * ν / 3 →
        ∀ S T : Finset ℕ, (∀ m ∈ S, (m : ℝ) ∈ Set.Ioc M (2 * M)) →
          (∀ n ∈ T, Squarefree n ∧ (n : ℝ) ∈ Set.Icc N (2 * N)) →
          ∀ a b : ℕ → ℂ, (∀ m ∈ S, ‖a m‖ ≤ (m.divisors.card : ℝ) ^ 2) →
            (∀ n ∈ T, ‖b n‖ ≤ 1) →
            ‖∑ m ∈ S, ∑ n ∈ T, a m * b n * (hybridClassError q₀ r₀ fixedWindow x (m * n) : ℂ)‖ ≤
              x ^ (1 - ν / 16) := by
  let ν : ℝ := 1 / 100
  have hν : 0 < ν := by norm_num [ν]
  have hν' : ν ≤ 1 / 100 := by norm_num [ν]
  have hq0_pos : 0 < q₀ := by omega
  have hq0_Rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq0_pos
  have hq0_Rge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq0_Rle2 : (q₀ : ℝ) ≤ 2 := by exact_mod_cast hq2
  have hws : Function.support (fixedWindow : ℝ → ℂ) ⊆ Set.Icc 1 2 :=
    fixedWindow_support.trans Set.Ioc_subset_Icc_self
  let ψ := typeIICofactorBump
  have hψs : Function.support ψ ⊆ Set.Icc 1 2 :=
    typeii_cofactor_bump_properties.2.1.trans Set.Ioo_subset_Icc_self
  obtain ⟨C, hC, hLeft⟩ := typeii_actual_first_moment_power hν
  obtain ⟨D, hD, hRight⟩ := typeii_smoothed_second_moment_power fixedWindow fixedWindow_im hws ψ
    typeii_cofactor_bump_properties.1 hψs zero_le_one typeii_cofactor_bump_norm_le_one hν
    (hν'.trans (by norm_num))
  obtain ⟨A, hA, hCover⟩ := class_typeii_actual_second_moment_smoothed_cover
  let K := 8 * A * D
  let U := Real.sqrt C * (Real.sqrt K + Real.sqrt K)
  have hU : 0 ≤ U := by unfold U; positivity
  let C_main := 2 * U * (1 + (2 : ℝ) ^ (1 / 4 : ℝ))
  let τ : ℝ := ν / 16
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨A_pois, hA_pois⟩ := exists_nat_ge (12 / τ)
  have hA_pois' : 12 ≤ τ * ((A_pois + 1 : ℕ) : ℝ) := by
    have h1 := (div_le_iff₀ hτ).mp hA_pois
    push_cast; nlinarith [hτ]
  let B_pois := shortPoissonConstant fixedWindow A_pois
  have hB_pois : 0 ≤ B_pois := shortPoissonConstant_nonneg fixedWindow A_pois
  obtain ⟨Kdiv, hKdiv, hDiv⟩ := divisor_count_le_rpow (show (0 : ℝ) < 1 / 4 by norm_num)
  have hBig_x : ∀ᶠ x : ℝ in atTop,
      (5 / 4 : ℝ) * (q₀ : ℝ) * (2 * x) ^ (1 - ν) ≤ x ∧
      (8 / 3 : ℝ) * x ^ (ν / 16) ≤ (2 * x) ^ ν ∧
      2 * (q₀ : ℝ) * (2 * x) ^ (2 : ℕ) * x ^ (ν / 16) ≤ x ^ (3 : ℕ) ∧
      (C_main + 128 * Kdiv ^ 3 * B_pois * (2 : ℝ) ^ (A_pois + 1)) * x ^ (-(ν / 16)) ≤ 1 ∧
      (4 : ℝ) ≤ (2 * x) ^ ν ∧
      1 ≤ 2 * (q₀ : ℝ) * x ^ (ν / 16 - 1 / 2000 : ℝ) := by
    filter_upwards [eventually_ge_atTop (10 : ℝ),
      (tendsto_rpow_atTop (show 0 < ν / 2 by positivity)).eventually_ge_atTop (100 : ℝ),
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop (100 : ℝ),
      (tendsto_rpow_atTop (show 0 < ν / 16 by positivity)).eventually_ge_atTop
        (C_main + 128 * Kdiv ^ 3 * B_pois * (2 : ℝ) ^ (A_pois + 1) + 1),
      (tendsto_rpow_atTop (show 0 < ν / 16 - 1 / 2000 by norm_num [ν])).eventually_ge_atTop (1 : ℝ)]
      with x hx10 h100ν h100half hCbig hgap
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hx0 : (0 : ℝ) < x := by linarith
    have h2x_ge : (2 * x) ^ ν ≥ x ^ ν := Real.rpow_le_rpow hx0.le (by linarith) hν.le
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : (2 * x) ^ (1 - ν) ≤ 2 * x ^ (1 - ν) := by
        rw [Real.mul_rpow (by norm_num) hx0.le]
        have h2 : (2 : ℝ) ^ (1 - ν) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2)
        gcongr
      calc (5 / 4 : ℝ) * (q₀ : ℝ) * (2 * x) ^ (1 - ν)
          ≤ (5 / 4 : ℝ) * 2 * (2 * x ^ (1 - ν)) := by gcongr
        _ = 5 * x ^ (1 - ν) := by ring
        _ ≤ x ^ (ν / 2) * x ^ (1 - ν) := by
            have : (5 : ℝ) ≤ x ^ (ν / 2) := by linarith
            gcongr
        _ = x ^ (ν / 2 + (1 - ν)) := (Real.rpow_add hx0 _ _).symm
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one x
    · calc (8 / 3 : ℝ) * x ^ (ν / 16)
          ≤ x ^ (ν / 2) * x ^ (ν / 16) := by
            have : (8 / 3 : ℝ) ≤ x ^ (ν / 2) := by linarith
            gcongr
        _ = x ^ (ν / 2 + ν / 16) := (Real.rpow_add hx0 _ _).symm
        _ ≤ x ^ ν := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [ν])
        _ ≤ (2 * x) ^ ν := h2x_ge
    · calc 2 * (q₀ : ℝ) * (2 * x) ^ (2 : ℕ) * x ^ (ν / 16)
          ≤ 2 * 2 * (4 * x ^ (2 : ℕ)) * x ^ (ν / 16) := by
            have : (2 * x) ^ (2 : ℕ) = 4 * x ^ (2 : ℕ) := by ring
            rw [this]; gcongr
        _ = 16 * x ^ (2 : ℕ) * x ^ (ν / 16) := by ring
        _ ≤ x ^ (1 / 2 : ℝ) * x ^ ((2 : ℕ) : ℝ) * x ^ (ν / 16) := by
            rw [Real.rpow_natCast]
            have : (16 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by linarith
            gcongr
        _ = x ^ (1 / 2 + 2 + ν / 16) := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; push_cast; rfl
        _ ≤ x ^ ((3 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [ν])
        _ = x ^ (3 : ℕ) := Real.rpow_natCast x 3
    · have h1 := mul_le_mul_of_nonneg_right (show C_main + 128 * Kdiv ^ 3 * B_pois * (2 : ℝ) ^ (A_pois + 1) ≤ x ^ (ν / 16) by linarith)
        (Real.rpow_nonneg hx0.le (-(ν / 16)))
      rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero] at h1
      exact h1
    · have h1 : (4 : ℝ) ≤ x ^ (ν / 2) := by linarith
      have h2 : x ^ (ν / 2) ≤ x ^ ν := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [ν])
      linarith
    · nlinarith [hq0_Rge1, hgap]
  filter_upwards [eventually_ge_atTop (10 : ℝ), hLeft, hRight, hBig_x]
    with x hx10 hL_ev hR_ev hBig
  intro _ M N hN_ge hNM hM_le hMN_ge α β hβu S T hS hT a b ha hb
  obtain ⟨hMx_big, hN_big, hY3_big, hK_step, h4_le_N, hY_gap⟩ := hBig
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have h2x1 : 1 < 2 * x := by linarith
  have h2x0 : 0 < 2 * x := by linarith
  have hlog2x : 0 < Real.log (2 * x) := Real.log_pos h2x1
  have hN4 : (4 : ℝ) ≤ N := h4_le_N.trans hN_ge
  have hN : (1 : ℝ) ≤ N := by linarith
  have hM : (1 : ℝ) ≤ M := hN.trans hNM
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hαl : α - 1 + ν ≤ β := by
    dsimp [α, β]
    rw [Real.log_mul hM0.ne' hN0.ne', add_div]
    have hMlog : Real.log M / Real.log (2 * x) ≤ 1 - ν := by
      rw [div_le_iff₀ hlog2x]
      have h1 := Real.log_le_log hM0 hM_le
      rwa [Real.log_rpow h2x0] at h1
    linarith
  have hMN_eq : M * N = (2 * x) ^ α := by
    dsimp [α]
    rw [Real.rpow_def_of_pos h2x0, mul_div_cancel₀ _ hlog2x.ne', Real.exp_log (mul_pos hM0 hN0)]
  have hα_le2 : α ≤ 2 := by
    have hβ0 : 0 ≤ β := div_nonneg (Real.log_nonneg hN) hlog2x.le
    linarith
  have hMN_le_sq : M * N ≤ (2 * x) ^ (2 : ℕ) := by
    rw [hMN_eq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h2x1.le (by push_cast; exact hα_le2)
  have hMx : M ≤ x := by
    calc M ≤ (2 * x) ^ (1 - ν) := hM_le
      _ ≤ (5 / 4 : ℝ) * (q₀ : ℝ) * (2 * x) ^ (1 - ν) :=
          le_mul_of_one_le_left (by positivity) (by nlinarith [hq0_Rge1])
      _ ≤ x := hMx_big
  have hNx : N ≤ x := hNM.trans hMx
  let S' := S.filter (fun m => m.Coprime q₀)
  let T' := T.filter (fun n => n.Coprime q₀)
  let S'' := S'.image (fun m => q₀ * m)
  have hS'_mem (m : ℕ) (hm : m ∈ S') : (m : ℝ) ∈ Set.Ioc M (2 * M) := hS m (Finset.mem_filter.mp hm).1
  have hS'_data (m : ℕ) (hm : m ∈ S') : 0 < m ∧ m.Coprime q₀ :=
    ⟨by exact_mod_cast hM0.trans (hS'_mem m hm).1, (Finset.mem_filter.mp hm).2⟩
  have hT'_mem (n : ℕ) (hn : n ∈ T') : Squarefree n ∧ (n : ℝ) ≤ 2 * N :=
    ⟨(hT n (Finset.mem_filter.mp hn).1).1, (hT n (Finset.mem_filter.mp hn).1).2.2⟩
  have hT'_data (n : ℕ) (hn : n ∈ T') : Squarefree n ∧ n.Coprime q₀ :=
    ⟨(hT'_mem n hn).1, (Finset.mem_filter.mp hn).2⟩
  have ha' (m : ℕ) (hm : m ∈ S') : ‖a m‖ ≤ (m.divisors.card : ℝ) ^ 2 := ha m (Finset.mem_filter.mp hm).1
  have hb' (n : ℕ) (hn : n ∈ T') : ‖b n‖ ≤ 1 := hb n (Finset.mem_filter.mp hn).1
  have hDrop_sum :
      (∑ m ∈ S, ∑ n ∈ T, a m * b n * (hybridClassError q₀ r₀ fixedWindow x (m * n) : ℂ)) =
      ∑ m ∈ S', ∑ n ∈ T', a m * b n * (hybridClassError q₀ r₀ fixedWindow x (m * n) : ℂ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m.Coprime q₀
    · rw [ite_eq_left hm, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : n.Coprime q₀
      · rw [ite_eq_left hn]
      · rw [ite_eq_right hn]
        have hncop : ¬ (m * n).Coprime q₀ := fun hc => hn (hc.coprime_dvd_left (dvd_mul_left n m))
        rw [hybridClassError_eq_zero_of_not_coprime fixedWindow x hncop, Complex.ofReal_zero, mul_zero]
    · rw [ite_eq_right hm]
      apply Finset.sum_eq_zero
      intro n _
      have hncop : ¬ (m * n).Coprime q₀ := fun hc => hm (hc.coprime_dvd_left (dvd_mul_right m n))
      rw [hybridClassError_eq_zero_of_not_coprime fixedWindow x hncop, Complex.ofReal_zero, mul_zero]
  rw [hDrop_sum]
  let M' := (q₀ : ℝ) * M
  let Y := 2 * M' * N * x ^ (ν / 16)
  have hM'0 : 0 < M' := mul_pos hq0_Rpos hM0
  have hXY : x ≤ Y := by
    calc x = x ^ (1 - 1 / 2000 : ℝ) * x ^ (1 / 2000 : ℝ) := by
          rw [← Real.rpow_add hx0]; norm_num
      _ ≤ (M * N) * (2 * (q₀ : ℝ) * x ^ (ν / 16)) := by
          have h1 : x ^ (1 / 2000 : ℝ) ≤ 2 * (q₀ : ℝ) * x ^ (ν / 16) := by
            have := mul_le_mul_of_nonneg_right hY_gap (Real.rpow_nonneg hx0.le (1 / 2000 : ℝ))
            rw [one_mul] at this
            refine this.trans_eq ?_
            rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; ring
          exact mul_le_mul hMN_ge h1 (by positivity) (by positivity)
      _ = Y := by dsimp [Y, M']; ring
  have hY0 : 0 < Y := hx0.trans_le hXY
  have hYx3 : Y ≤ x ^ (3 : ℕ) := by
    calc Y = 2 * (q₀ : ℝ) * (M * N) * x ^ (ν / 16) := by dsimp [Y, M']; ring
      _ ≤ 2 * (q₀ : ℝ) * (2 * x) ^ (2 : ℕ) * x ^ (ν / 16) := by gcongr
      _ ≤ x ^ (3 : ℕ) := hY3_big
  let P₀ : Finset ℤ := Finset.Icc 0 ⌊2 * Y⌋
  let F := referencePhysicalWindow fixedWindow hx0 hY0
  let G (l : ℤ) := F (l : ℝ)
  let B := ⌊2 * N⌋₊
  have hTB (n : ℕ) (hn : n ∈ T') : n ≤ B := Nat.le_floor (hT'_mem n hn).2
  have hDiscSplit (m : ℕ) (hm : m ∈ S') (n : ℕ) (hn : n ∈ T') :
      (hybridClassError q₀ r₀ fixedWindow x (m * n) : ℂ) =
        classPhysicalRootCount q₀ r₀ P₀ G (m * n) +
          ((x / Y : ℝ) : ℂ) * classSmoothedDiscrepancy q₀ r₀ fixedWindow Y (m * n) := by
    have hmn_pos : 0 < m * n :=
      Nat.mul_pos (hS'_data m hm).1 (Nat.pos_of_ne_zero (hT'_data n hn).1.ne_zero)
    have hmn_cop : (m * n).Coprime q₀ := (hS'_data m hm).2.mul_left (hT'_data n hn).2
    have hre := hybridClassError_eq_discrepancy_re_of_coprime hq0_pos hmn_pos hr₀ hroot hmn_cop
      fixedWindow fixedWindow_im x
    have him : (classSmoothedDiscrepancy q₀ r₀ fixedWindow x (m * n)).im = 0 := by
      unfold classSmoothedDiscrepancy classSmoothedCount
      rw [Complex.sub_im, Complex.im_tsum (classSmoothedCount_summable q₀ r₀ fixedWindow hx0 (m * n))]
      have hz1 : (∑' n_1 : ℤ, (if (q₀ : ℤ) ∣ n_1 - (r₀ : ℤ) ∧ ((q₀ * (m * n) : ℕ) : ℤ) ∣ n_1 ^ 2 + 1
          then fixedWindow ((n_1 : ℝ) / x) else 0).im) = 0 := by
        have hpt (n_1 : ℤ) : (if (q₀ : ℤ) ∣ n_1 - (r₀ : ℤ) ∧ ((q₀ * (m * n) : ℕ) : ℤ) ∣ n_1 ^ 2 + 1
            then fixedWindow ((n_1 : ℝ) / x) else 0).im = 0 := by split_ifs <;> simp [fixedWindow_im]
        exact (tsum_congr hpt).trans tsum_zero
      rw [hz1, zero_sub, neg_eq_zero]
      have hEq : (∫ t : ℝ, fixedWindow t) = ((∫ t : ℝ, (fixedWindow t).re : ℝ) : ℂ) := by
        have hfun : (fun t : ℝ => fixedWindow t) = fun t => Complex.ofRealCLM (fixedWindow t).re :=
          funext fun t => Complex.ext rfl (by simp [fixedWindow_im t])
        rw [hfun]
        exact ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
          (Complex.reCLM.integrable_comp (fixedWindow.integrable))
      rw [hEq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_im]
    have hC : (hybridClassError q₀ r₀ fixedWindow x (m * n) : ℂ) = classSmoothedDiscrepancy q₀ r₀ fixedWindow x (m * n) := by
      apply Complex.ext
      · simpa using hre
      · simp [him]
    rw [hC, classDiscrepancy_eq_reference_counts q₀ r₀ fixedWindow x Y hY0 (m * n),
        class_typeii_reference_window_eq_physical fixedWindow hws hx0 hXY]
  let z_main := ∑ m ∈ S', ∑ n ∈ T', a m * b n * classPhysicalRootCount q₀ r₀ P₀ G (m * n)
  let z_tail := ∑ m ∈ S', ∑ n ∈ T', a m * b n * (((x / Y : ℝ) : ℂ) * classSmoothedDiscrepancy q₀ r₀ fixedWindow Y (m * n))
  have hSum_split :
      (∑ m ∈ S', ∑ n ∈ T', a m * b n * (hybridClassError q₀ r₀ fixedWindow x (m * n) : ℂ)) = z_main + z_tail := by
    dsimp only [z_main, z_tail]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m hm
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n hn
    rw [hDiscSplit m hm n hn, mul_add]
  have hMain_bd : ‖z_main‖ ≤ C_main * x ^ (1 - ν / 8) := by
    have hS''_mem (m' : ℕ) (hm' : m' ∈ S'') : (m' : ℝ) ∈ Set.Icc M' (2 * M') := by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
      obtain ⟨h1, h2⟩ := hS'_mem m hm
      rw [Nat.cast_mul]
      exact ⟨mul_le_mul_of_nonneg_left h1.le hq0_Rpos.le,
        (mul_le_mul_of_nonneg_left h2 hq0_Rpos.le).trans_eq (by dsimp [M']; ring)⟩
    have hMoment := hCover hM'0 hS''_mem (fun n hn => (hT'_data n hn).1) hTB b P₀ G
    have hWindow (c : ℝ) (hc : c ∈ Set.Icc (3 / 4 : ℝ) (5 / 4)) :
        (typeIISmoothPhysicalMoment T' B ψ (c * M') b P₀ G).re ≤
          4 * D * x ^ (ν / 8) * (x + typeIIOffProfile x M N) := by
      have hcM'_ge1 : 1 ≤ c * M' := by
        have hM4 : (4 : ℝ) ≤ M := hN4.trans hNM
        have h1 : (3 : ℝ) ≤ c * M := by nlinarith only [hc.1, hM4]
        have h2 : c * M' = (q₀ : ℝ) * (c * M) := by dsimp [M']; ring
        rw [h2]; nlinarith only [h1, hq0_Rge1]
      have hcM'_le_x : c * M' ≤ x := by
        calc c * M' = c * (q₀ : ℝ) * M := by dsimp [M']; ring
          _ ≤ (5 / 4 : ℝ) * (q₀ : ℝ) * (2 * x) ^ (1 - ν) := by gcongr; exact hc.2
          _ ≤ x := hMx_big
      have hVK : Y ≤ (16 * x ^ (ν / 16)) * (c * M') * N := by
        dsimp [Y]
        have h2c : 2 ≤ 16 * c := by linarith only [hc.1]
        have hnn : 0 ≤ M' * N * x ^ (ν / 16) := by positivity
        nlinarith only [h2c, hnn]
      have hVN : Y ≤ (c * M') * N ^ 2 := by
        have hN_step : (8 / 3 : ℝ) * x ^ (ν / 16) ≤ N := hN_big.trans hN_ge
        have h1 : 2 * x ^ (ν / 16) ≤ c * N := by
          have hpos := Real.rpow_pos_of_pos hx0 (ν / 16)
          nlinarith only [hc.1, hN_step, hpos]
        dsimp [Y]
        have hnn : 0 ≤ M' * N := by positivity
        calc 2 * M' * N * x ^ (ν / 16) = (M' * N) * (2 * x ^ (ν / 16)) := by ring
          _ ≤ (M' * N) * (c * N) := mul_le_mul_of_nonneg_left h1 hnn
          _ = (c * M') * N ^ 2 := by ring
      have h1 := hR_ev hcM'_ge1 hN hNx hcM'_le_x hXY hYx3 hVK hVN T' B b hT'_mem hb' hx0 hXY
      have hcq : 1 / 2 ≤ c * (q₀ : ℝ) := by nlinarith only [hc.1, hq0_Rge1]
      have h2 := typeii_off_profile_rescale hx0 hM0 hN0 hcq
      have h3 : typeIIOffProfile x (c * M') N = typeIIOffProfile x ((c * (q₀ : ℝ)) * M) N := by
        dsimp [M']; rw [mul_assoc]
      rw [h3] at h1
      refine h1.trans ?_
      have h4 : x + typeIIOffProfile x ((c * (q₀ : ℝ)) * M) N ≤ x + 4 * typeIIOffProfile x M N := by
        linarith only [h2]
      calc D * x ^ (ν / 8) * (x + typeIIOffProfile x ((c * (q₀ : ℝ)) * M) N)
          ≤ D * x ^ (ν / 8) * (x + 4 * typeIIOffProfile x M N) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ 4 * D * x ^ (ν / 8) * (x + typeIIOffProfile x M N) := by
            have hnn := mul_nonneg (mul_nonneg hD (Real.rpow_nonneg hx0.le (ν / 8))) hx0.le
            nlinarith only [hnn]
    have hR : (typeIIPhysicalSecondMoment S'' T' b P₀ G).re ≤
        K * x ^ (ν / 8) * (x + typeIIOffProfile x M N) := by
      have hw1 := hWindow (3 / 4) (by norm_num)
      have hw2 := hWindow (5 / 4) (by norm_num)
      have hsumW : (typeIISmoothPhysicalMoment T' B ψ (3 / 4 * M') b P₀ G).re +
          (typeIISmoothPhysicalMoment T' B ψ (5 / 4 * M') b P₀ G).re ≤
          8 * D * x ^ (ν / 8) * (x + typeIIOffProfile x M N) := by linarith only [hw1, hw2]
      exact hMoment.trans ((mul_le_mul_of_nonneg_left hsumW hA.le).trans_eq (by unfold K; ring))
    obtain ⟨hR₀, hCS⟩ := class_typeii_actual_root_second_moment hq0_pos hroot S' T' hS'_data hT'_data B hTB a b P₀ G
    have hL := hL_ev hN hNM hMx S' T' a hS'_mem hT'_mem ha'
    have hC₀ := typeii_power_from_positive_moments hx0 hM0 hN0 hC (by unfold K; positivity) hR₀ z_main hCS hL hR
    have hDouble := typeii_moment_profile_at_double hx0 hM0 hN0
    have hPow : x ^ (ν / 8) ≤ (2 * x) ^ (ν / 8) :=
      Real.rpow_le_rpow hx0.le (by linarith only [hx0]) (by positivity)
    have hProfile := typeII_source_profile_with_reference_loss h2x1 hM0 hN hNM hν hU hαl hβu
    have hZ : ‖z_main‖ ≤ U * (1 + (2 : ℝ) ^ (1 / 4 : ℝ)) * (2 * x) ^ (1 - ν / 8) := by
      refine hC₀.trans ?_
      refine (mul_le_mul_of_nonneg_left hDouble (mul_nonneg hU (Real.rpow_nonneg hx0.le (ν / 8)))).trans ?_
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hU) (by positivity)).trans hProfile
    have hXpow : (2 * x) ^ (1 - ν / 8) ≤ 2 * x ^ (1 - ν / 8) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0.le]
      have hTwo : (2 : ℝ) ^ (1 - ν / 8) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hν])).trans_eq (Real.rpow_one 2)
      gcongr
    exact hZ.trans ((mul_le_mul_of_nonneg_left hXpow (by positivity)).trans_eq (by unfold C_main; ring))
  have hTail_bd : ‖z_tail‖ ≤ (128 * Kdiv ^ 3 * B_pois * (2 : ℝ) ^ (A_pois + 1)) * x ^ (1 - ν / 8) := by
    have hpt : ∀ m ∈ S', ∀ n ∈ T',
        ‖a m * b n * (((x / Y : ℝ) : ℂ) * classSmoothedDiscrepancy q₀ r₀ fixedWindow Y (m * n))‖ ≤
          Kdiv ^ 3 * (4 * M * N) ^ (3 / 4 : ℝ) * (x / Y) * B_pois *
            (2 * x ^ (-(ν / 16))) ^ (A_pois + 1) := by
      intro m hm n hn
      have hm_pos : 0 < m := (hS'_data m hm).1
      have hn_pos : 0 < n := Nat.pos_of_ne_zero (hT'_data n hn).1.ne_zero
      have hmn_pos : 0 < m * n := Nat.mul_pos hm_pos hn_pos
      have hmn_cop : (m * n).Coprime q₀ := (hS'_data m hm).2.mul_left (hT'_data n hn).2
      have hm_le : (m : ℝ) ≤ 2 * M := (hS'_mem m hm).2
      have hn_le : (n : ℝ) ≤ 2 * N := (hT'_mem n hn).2
      have hmn_le : ((m * n : ℕ) : ℝ) ≤ 4 * M * N := by
        rw [Nat.cast_mul]; nlinarith only [hm_le, hn_le, hM0, hN0, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
      have ha_bd : ‖a m‖ ≤ Kdiv ^ 2 * (4 * M * N) ^ (1 / 2 : ℝ) := by
        have h1 : ‖a m‖ ≤ (Kdiv * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
          (ha' m hm).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hDiv m hm_pos) 2)
        have hm_le4 : (m : ℝ) ≤ 4 * M * N := by nlinarith only [hm_le, hN, hM0]
        calc ‖a m‖ ≤ Kdiv ^ 2 * ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by rw [mul_pow] at h1; exact h1
          _ = Kdiv ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast ((m : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg m)]; norm_num
          _ ≤ Kdiv ^ 2 * (4 * M * N) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le4 (by norm_num)) (by positivity)
      have hrho_bd : ((branchRoots q₀ r₀ (m * n)).card : ℝ) ≤ Kdiv * (4 * M * N) ^ (1 / 4 : ℝ) := by
        rw [branchRoots_card_eq_rho_of_coprime hq0_pos hmn_pos hr₀ hroot hmn_cop]
        have h1 : (rho (m * n) : ℝ) ≤ ((m * n).divisors.card : ℝ) := by exact_mod_cast rho_le_divisor_count (m * n)
        have h2 : ((m * n).divisors.card : ℝ) ≤ Kdiv * ((m * n : ℕ) : ℝ) ^ (1 / 4 : ℝ) := hDiv (m * n) hmn_pos
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hmn_le (by norm_num)) hKdiv.le)
      have hratio : ((q₀ * (m * n) : ℕ) : ℝ) / Y ≤ 2 * x ^ (-(ν / 16)) := by
        have h1 : ((q₀ * (m * n) : ℕ) : ℝ) ≤ 4 * M' * N := by
          rw [Nat.cast_mul]; dsimp [M']
          exact (mul_le_mul_of_nonneg_left hmn_le hq0_Rpos.le).trans_eq (by ring)
        calc ((q₀ * (m * n) : ℕ) : ℝ) / Y ≤ (4 * M' * N) / (2 * M' * N * x ^ (ν / 16)) :=
              div_le_div_of_nonneg_right h1 hY0.le
          _ = 2 * x ^ (-(ν / 16)) := by
              rw [Real.rpow_neg hx0.le]
              field_simp [hM'0.ne', hN0.ne', (Real.rpow_pos_of_pos hx0 (ν / 16)).ne']; ring
      have hdisc := classSmoothedDiscrepancy_short_le hq0_pos hmn_pos hr₀ fixedWindow A_pois hY0
      have hpow_r := pow_le_pow_left₀ (by positivity) hratio (A_pois + 1)
      have hdisc2 : ‖classSmoothedDiscrepancy q₀ r₀ fixedWindow Y (m * n)‖ ≤
          B_pois * (Kdiv * (4 * M * N) ^ (1 / 4 : ℝ)) * (2 * x ^ (-(ν / 16))) ^ (A_pois + 1) :=
        hdisc.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrho_bd hB_pois) hpow_r (by positivity) (by positivity))
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hx0.le hY0.le)]
      have hb1 : ‖b n‖ ≤ 1 := hb' n hn
      have hstep : ‖a m‖ * ‖b n‖ * ((x / Y) * ‖classSmoothedDiscrepancy q₀ r₀ fixedWindow Y (m * n)‖) ≤
          (Kdiv ^ 2 * (4 * M * N) ^ (1 / 2 : ℝ)) * 1 *
            ((x / Y) * (B_pois * (Kdiv * (4 * M * N) ^ (1 / 4 : ℝ)) * (2 * x ^ (-(ν / 16))) ^ (A_pois + 1))) := by
        gcongr
      refine hstep.trans_eq ?_
      have hcomb : (4 * M * N) ^ (1 / 2 : ℝ) * (4 * M * N) ^ (1 / 4 : ℝ) = (4 * M * N) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      calc (Kdiv ^ 2 * (4 * M * N) ^ (1 / 2 : ℝ)) * 1 *
            ((x / Y) * (B_pois * (Kdiv * (4 * M * N) ^ (1 / 4 : ℝ)) * (2 * x ^ (-(ν / 16))) ^ (A_pois + 1)))
          = Kdiv ^ 3 * ((4 * M * N) ^ (1 / 2 : ℝ) * (4 * M * N) ^ (1 / 4 : ℝ)) * (x / Y) * B_pois *
              (2 * x ^ (-(ν / 16))) ^ (A_pois + 1) := by ring
        _ = Kdiv ^ 3 * (4 * M * N) ^ (3 / 4 : ℝ) * (x / Y) * B_pois *
              (2 * x ^ (-(ν / 16))) ^ (A_pois + 1) := by rw [hcomb]
    have hS'_card : (S'.card : ℝ) ≤ 2 * M := by
      have hsub : S' ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm =>
        Finset.mem_Icc.mpr ⟨(hS'_data m hm).1, Nat.le_floor (hS'_mem m hm).2⟩
      have h1 : (S'.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * M⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      have h2 : ((⌊2 * M⌋₊ + 1 - 1 : ℕ) : ℝ) = (⌊2 * M⌋₊ : ℝ) := by simp
      rw [h2] at h1
      exact h1.trans (Nat.floor_le (by positivity))
    have hT'_card : (T'.card : ℝ) ≤ 2 * N := by
      have hsub : T' ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn =>
        Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hT'_data n hn).1.ne_zero, Nat.le_floor (hT'_mem n hn).2⟩
      have h1 : (T'.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * N⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      have h2 : ((⌊2 * N⌋₊ + 1 - 1 : ℕ) : ℝ) = (⌊2 * N⌋₊ : ℝ) := by simp
      rw [h2] at h1
      exact h1.trans (Nat.floor_le (by positivity))
    have hsum1 : ‖z_tail‖ ≤ (S'.card : ℝ) * (T'.card : ℝ) *
        (Kdiv ^ 3 * (4 * M * N) ^ (3 / 4 : ℝ) * (x / Y) * B_pois * (2 * x ^ (-(ν / 16))) ^ (A_pois + 1)) := by
      calc ‖z_tail‖ ≤ ∑ m ∈ S', ‖∑ n ∈ T', a m * b n * (((x / Y : ℝ) : ℂ) * classSmoothedDiscrepancy q₀ r₀ fixedWindow Y (m * n))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ m ∈ S', ∑ n ∈ T', ‖a m * b n * (((x / Y : ℝ) : ℂ) * classSmoothedDiscrepancy q₀ r₀ fixedWindow Y (m * n))‖ :=
            Finset.sum_le_sum fun m _ => norm_sum_le _ _
        _ ≤ ∑ _m ∈ S', ∑ _n ∈ T', (Kdiv ^ 3 * (4 * M * N) ^ (3 / 4 : ℝ) * (x / Y) * B_pois * (2 * x ^ (-(ν / 16))) ^ (A_pois + 1)) :=
            Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hpt m hm n hn
        _ = (S'.card : ℝ) * (T'.card : ℝ) *
            (Kdiv ^ 3 * (4 * M * N) ^ (3 / 4 : ℝ) * (x / Y) * B_pois * (2 * x ^ (-(ν / 16))) ^ (A_pois + 1)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
    have h4MN_le : 4 * M * N ≤ 16 * x ^ (2 : ℕ) := by
      have hsq : (2 * x) ^ (2 : ℕ) = 4 * x ^ (2 : ℕ) := by ring
      linarith only [hMN_le_sq, hsq]
    have hpow_tail : (4 * M * N) ^ (3 / 4 : ℝ) * (x / Y) * (2 * x ^ (-(ν / 16))) ^ (A_pois + 1) ≤
        32 * (2 : ℝ) ^ (A_pois + 1) * x ^ (1 - ν / 8) / (4 * M * N) := by
      have hxy1 : x / Y ≤ 1 := (div_le_one hY0).mpr hXY
      have h4MN_pos : 0 < 4 * M * N := by positivity
      have hpow_74 : (4 * M * N) ^ (7 / 4 : ℝ) ≤ (16 * x ^ (2 : ℕ)) ^ (7 / 4 : ℝ) :=
        Real.rpow_le_rpow h4MN_pos.le h4MN_le (by norm_num)
      have h16_74 : (16 * x ^ (2 : ℕ)) ^ (7 / 4 : ℝ) ≤ 128 * x ^ (4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]
        have h16 : (16 : ℝ) ^ (7 / 4 : ℝ) = 128 := by
          have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
          rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [h16]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num)
      have hx_neg : (2 * x ^ (-(ν / 16))) ^ (A_pois + 1) ≤ (2 : ℝ) ^ (A_pois + 1) * x ^ (-(12 : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ (-(ν / 16))) (A_pois + 1), ← Real.rpow_mul hx0.le]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (by positivity)
        dsimp [τ] at hA_pois'; linarith only [hA_pois']
      rw [le_div_iff₀ h4MN_pos]
      have hmul74 : (4 * M * N) ^ (3 / 4 : ℝ) * (x / Y) * (2 * x ^ (-(ν / 16))) ^ (A_pois + 1) * (4 * M * N) =
          (4 * M * N) ^ (7 / 4 : ℝ) * (x / Y) * (2 * x ^ (-(ν / 16))) ^ (A_pois + 1) := by
        have h34 : (4 * M * N) ^ (3 / 4 : ℝ) * (4 * M * N) = (4 * M * N) ^ (7 / 4 : ℝ) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (4 * M * N)]
          rw [← Real.rpow_add h4MN_pos]; norm_num
        rw [← h34]; ring
      rw [hmul74]
      calc (4 * M * N) ^ (7 / 4 : ℝ) * (x / Y) * (2 * x ^ (-(ν / 16))) ^ (A_pois + 1)
          ≤ (128 * x ^ (4 : ℝ)) * 1 * ((2 : ℝ) ^ (A_pois + 1) * x ^ (-(12 : ℝ))) := by
            gcongr; exact hpow_74.trans h16_74
        _ = 128 * (2 : ℝ) ^ (A_pois + 1) * (x ^ (4 : ℝ) * x ^ (-(12 : ℝ))) := by ring
        _ = 128 * (2 : ℝ) ^ (A_pois + 1) * x ^ (-(8 : ℝ)) := by rw [← Real.rpow_add hx0]; norm_num
        _ ≤ 32 * (2 : ℝ) ^ (A_pois + 1) * x ^ (1 - ν / 8) := by
            have h4le : (4 : ℝ) ≤ x ^ (9 - ν / 8 : ℝ) := by
              calc (4 : ℝ) ≤ x := by linarith only [hx10]
                _ = x ^ (1 : ℝ) := (Real.rpow_one x).symm
                _ ≤ x ^ (9 - ν / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [ν])
            have hstep2 : 4 * x ^ (-(8 : ℝ)) ≤ x ^ (1 - ν / 8) := by
              calc 4 * x ^ (-(8 : ℝ)) ≤ x ^ (9 - ν / 8 : ℝ) * x ^ (-(8 : ℝ)) :=
                    mul_le_mul_of_nonneg_right h4le (by positivity)
                _ = x ^ (1 - ν / 8) := by rw [← Real.rpow_add hx0]; congr 1; ring
            have hnn : 0 ≤ 32 * (2 : ℝ) ^ (A_pois + 1) := by positivity
            nlinarith only [hstep2, hnn]
    have hST_le : (S'.card : ℝ) * (T'.card : ℝ) ≤ 4 * M * N := by
      have hmul := mul_le_mul hS'_card hT'_card (Nat.cast_nonneg _) (by positivity)
      linarith only [hmul]
    calc ‖z_tail‖
        ≤ (4 * M * N) * (Kdiv ^ 3 * (4 * M * N) ^ (3 / 4 : ℝ) * (x / Y) * B_pois * (2 * x ^ (-(ν / 16))) ^ (A_pois + 1)) :=
          hsum1.trans (mul_le_mul_of_nonneg_right hST_le (by positivity))
      _ = (4 * M * N) * Kdiv ^ 3 * B_pois * ((4 * M * N) ^ (3 / 4 : ℝ) * (x / Y) * (2 * x ^ (-(ν / 16))) ^ (A_pois + 1)) := by ring
      _ ≤ (4 * M * N) * Kdiv ^ 3 * B_pois * (32 * (2 : ℝ) ^ (A_pois + 1) * x ^ (1 - ν / 8) / (4 * M * N)) :=
          mul_le_mul_of_nonneg_left hpow_tail (by positivity)
      _ = (32 * Kdiv ^ 3 * B_pois * (2 : ℝ) ^ (A_pois + 1)) * x ^ (1 - ν / 8) := by
          have h4pos : (4 * M * N) ≠ 0 := by positivity
          field_simp [h4pos]
      _ ≤ (128 * Kdiv ^ 3 * B_pois * (2 : ℝ) ^ (A_pois + 1)) * x ^ (1 - ν / 8) := by
          have hnn : 0 ≤ Kdiv ^ 3 * B_pois * (2 : ℝ) ^ (A_pois + 1) * x ^ (1 - ν / 8) := by positivity
          nlinarith only [hnn]
  rw [hSum_split]
  have htri : ‖z_main + z_tail‖ ≤ ‖z_main‖ + ‖z_tail‖ := norm_add_le _ _
  have hcomb : (C_main + 128 * Kdiv ^ 3 * B_pois * (2 : ℝ) ^ (A_pois + 1)) * x ^ (1 - ν / 8) ≤ x ^ (1 - ν / 16) := by
    calc (C_main + 128 * Kdiv ^ 3 * B_pois * (2 : ℝ) ^ (A_pois + 1)) * x ^ (1 - ν / 8)
        = ((C_main + 128 * Kdiv ^ 3 * B_pois * (2 : ℝ) ^ (A_pois + 1)) * x ^ (-(ν / 16))) * x ^ (1 - ν / 16) := by
          symm; rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; ring
      _ ≤ 1 * x ^ (1 - ν / 16) := mul_le_mul_of_nonneg_right hK_step (by positivity)
      _ = x ^ (1 - ν / 16) := one_mul _
  linarith only [htri, hMain_bd, hTail_bd, hcomb]

/-- Square part of a positive integer: `∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)`. -/
def sqPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)

/-- Squarefree part of a positive integer: `∏ p ∈ n.primeFactors.filter (Odd (n.factorization ·)), p`. -/
def sqfreePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)), p

lemma sqPart_pos (n : ℕ) : 0 < sqPart n :=
  Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

lemma sqfreePart_pos (n : ℕ) : 0 < sqfreePart n :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma sqfreePart_squarefree (n : ℕ) : Squarefree (sqfreePart n) :=
  (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd
    (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))

lemma sqPart_sq_mul_sqfreePart {n : ℕ} (hn : n ≠ 0) : sqPart n ^ 2 * sqfreePart n = n := by
  have hsf : sqfreePart n = ∏ p ∈ n.primeFactors, p ^ (if Odd (n.factorization p) then 1 else 0) := by
    unfold sqfreePart
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p _
    by_cases ho : Odd (n.factorization p)
    · rw [ite_eq_left ho, ite_eq_left ho, pow_one]
    · rw [ite_eq_right ho, ite_eq_right ho, pow_zero]
  rw [sqPart, hsf, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have hpt : ∀ p ∈ n.primeFactors,
      (p ^ (n.factorization p / 2)) ^ 2 * p ^ (if Odd (n.factorization p) then 1 else 0) =
        p ^ (n.factorization p) := by
    intro p _
    rw [← pow_mul, ← pow_add]
    congr 1
    rcases Nat.even_or_odd (n.factorization p) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hnot : ¬ Odd (n.factorization p) := Nat.not_odd_iff_even.mpr ⟨k, hk⟩
      rw [ite_eq_right hnot]; omega
    · rw [ite_eq_left ⟨k, hk⟩]; omega
  rw [Finset.prod_congr rfl hpt]
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

lemma sqPart_le {n : ℕ} (hn : n ≠ 0) : sqPart n ≤ n := by
  have heq := sqPart_sq_mul_sqfreePart hn
  have h1 : sqPart n ≤ sqPart n ^ 2 := Nat.le_self_pow (by decide) _
  have h2 : sqPart n ^ 2 ≤ sqPart n ^ 2 * sqfreePart n :=
    Nat.le_mul_of_pos_right _ (sqfreePart_pos n)
  omega

lemma sum_inv_sq_Ioc_le {K₀ B : ℕ} (hK : 1 ≤ K₀) :
    ∑ k ∈ Finset.Ioc K₀ B, ((k : ℝ) ^ 2)⁻¹ ≤ 1 / (K₀ : ℝ) := by
  have hmain : ∀ m : ℕ, ∑ k ∈ Finset.Ioc K₀ m, ((k : ℝ) ^ 2)⁻¹ ≤
      1 / (K₀ : ℝ) - 1 / ((max K₀ m : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero =>
      have : Finset.Ioc K₀ 0 = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [this, Finset.sum_empty, max_eq_left (Nat.zero_le K₀), sub_self]
    | succ m ih =>
      by_cases hm : K₀ ≤ m
      · have hins : Finset.Ioc K₀ (m + 1) = insert (m + 1) (Finset.Ioc K₀ m) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Ioc K₀ m := by simp
        rw [hins, Finset.sum_insert hnot]
        have hmax1 : max K₀ m = m := max_eq_right hm
        have hmax2 : max K₀ (m + 1) = m + 1 := max_eq_right (by omega)
        rw [hmax1] at ih
        rw [hmax2]
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hstep : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          have h1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
          rw [inv_eq_one_div, div_sub_div _ _ hmpos.ne' h1.ne', one_mul, mul_one, add_sub_cancel_left]
          exact div_le_div_of_nonneg_left zero_le_one (mul_pos hmpos h1) (by nlinarith)
        linarith
      · have hemp : Finset.Ioc K₀ (m + 1) = ∅ := Finset.Ioc_eq_empty (by omega)
        have hmax : max K₀ (m + 1) = K₀ := max_eq_left (by omega)
        rw [hemp, Finset.sum_empty, hmax, sub_self]
  have h1 := hmain B
  have hnn : 0 ≤ 1 / ((max K₀ B : ℕ) : ℝ) := by positivity
  linarith

lemma sum_inv_Icc_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ ≤ 1 + Real.log (max 1 (N : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hins : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [hins, Finset.sum_insert hnot]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN1' : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 1 by omega)
      rw [max_eq_right hN1] at ih
      rw [max_eq_right hN1']
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
      have hlog : (((N + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) := by
        push_cast
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hN1pos hNpos)
        rw [Real.log_div hN1pos.ne' hNpos.ne', inv_div] at h1
        have h2 : 1 - (N : ℝ) / ((N : ℝ) + 1) = ((N : ℝ) + 1)⁻¹ := by
          field_simp [hN1pos.ne']; ring
        linarith
      linarith

lemma hybridClassError_small_pt {q₀ r₀ : ℕ} (hq₀ : 1 ≤ q₀) (hq2 : q₀ ≤ 2) (hr₀ : r₀ < q₀)
    (hroot : q₀ ∣ r₀ ^ 2 + 1) :
    ∀ᶠ x : ℝ in atTop, ∀ d : ℕ, 0 < d → (d : ℝ) ≤ x ^ (1 - 1 / 3200 : ℝ) →
      |hybridClassError q₀ r₀ fixedWindow x d| ≤ x ^ (-(1 : ℝ)) := by
  have hq0_pos : 0 < q₀ := by omega
  obtain ⟨A, hA⟩ := exists_nat_ge (6400 : ℝ)
  have hA' : (6400 : ℝ) ≤ (A : ℝ) := hA
  let Cpois : ℝ := shortPoissonConstant fixedWindow A
  have hCpois : 0 ≤ Cpois := shortPoissonConstant_nonneg fixedWindow A
  obtain ⟨Kdiv, hKdiv, hDiv⟩ := divisor_count_le_rpow (show (0 : ℝ) < 1 / 6400 by norm_num)
  let K0 : ℝ := Cpois * Kdiv * (2 : ℝ) ^ (A + 1)
  have hK0 : 0 ≤ K0 := by unfold K0; positivity
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop (K0 + 1)] with x hx4 hbig
  intro d hd0 hdD
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  by_cases hcop : d.Coprime q₀
  · rw [hybridClassError_eq_discrepancy_re_of_coprime hq0_pos hd0 hr₀ hroot hcop fixedWindow fixedWindow_im x]
    have h1 : |(classSmoothedDiscrepancy q₀ r₀ fixedWindow x d).re| ≤
        ‖classSmoothedDiscrepancy q₀ r₀ fixedWindow x d‖ := Complex.abs_re_le_norm _
    have h2 := classSmoothedDiscrepancy_short_le hq0_pos hd0 hr₀ fixedWindow A hx0
    rw [branchRoots_card_eq_rho_of_coprime hq0_pos hd0 hr₀ hroot hcop] at h2
    have hrho_le : (rho d : ℝ) ≤ Kdiv * x ^ (1 / 6400 : ℝ) := by
      have ha : (rho d : ℝ) ≤ (d.divisors.card : ℝ) := by exact_mod_cast rho_le_divisor_count d
      have hb : (d.divisors.card : ℝ) ≤ Kdiv * (d : ℝ) ^ (1 / 6400 : ℝ) := hDiv d hd0
      have hd_le_x : (d : ℝ) ≤ x := hdD.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x))
      exact (ha.trans hb).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg d) hd_le_x (by norm_num)) hKdiv.le)
    have hratio : ((q₀ * d : ℕ) : ℝ) / x ≤ 2 * x ^ (-(1 / 3200 : ℝ)) := by
      have hqR : (q₀ : ℝ) ≤ 2 := by exact_mod_cast hq2
      have hmul : ((q₀ * d : ℕ) : ℝ) ≤ 2 * x ^ (1 - 1 / 3200 : ℝ) := by
        rw [Nat.cast_mul]; exact mul_le_mul hqR hdD (Nat.cast_nonneg d) (by norm_num)
      calc ((q₀ * d : ℕ) : ℝ) / x ≤ (2 * x ^ (1 - 1 / 3200 : ℝ)) / x := div_le_div_of_nonneg_right hmul hx0.le
        _ = 2 * (x ^ (1 - 1 / 3200 : ℝ) / x ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 2 * x ^ (-(1 / 3200 : ℝ)) := by rw [← Real.rpow_sub hx0]; congr 2; norm_num
    have hpow := pow_le_pow_left₀ (by positivity) hratio (A + 1)
    have hstep := h1.trans (h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrho_le hCpois) hpow (by positivity) (by positivity)))
    have hpow_sim : x ^ (1 / 6400 : ℝ) * (2 * x ^ (-(1 / 3200 : ℝ))) ^ (A + 1) ≤
        (2 : ℝ) ^ (A + 1) * x ^ (-(3 / 2 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (-(1 / 3200 : ℝ))) (A + 1), ← Real.rpow_mul hx0.le]
      have hcomb : x ^ (1 / 6400 : ℝ) * ((2 : ℝ) ^ (A + 1) * x ^ (-(1 / 3200 : ℝ) * ((A + 1 : ℕ) : ℝ))) =
          (2 : ℝ) ^ (A + 1) * x ^ (1 / 6400 + (-(1 / 3200 : ℝ) * ((A + 1 : ℕ) : ℝ))) := by
        rw [Real.rpow_add hx0]; ring
      rw [hcomb]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (by positivity)
      push_cast; linarith
    calc |((classSmoothedDiscrepancy q₀ r₀ fixedWindow x d).re)|
        ≤ Cpois * Kdiv * (x ^ (1 / 6400 : ℝ) * (2 * x ^ (-(1 / 3200 : ℝ))) ^ (A + 1)) := by
          refine hstep.trans_eq ?_; ring
      _ ≤ Cpois * Kdiv * ((2 : ℝ) ^ (A + 1) * x ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_sim (by positivity)
      _ = K0 * x ^ (-(3 / 2 : ℝ)) := by dsimp [K0]; ring
      _ ≤ x ^ (1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = x ^ (-(1 : ℝ)) := by rw [← Real.rpow_add hx0]; norm_num
  · rw [hybridClassError_eq_zero_of_not_coprime fixedWindow x hcop, abs_zero]
    positivity


end EvenAnalytic

end

end Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux
