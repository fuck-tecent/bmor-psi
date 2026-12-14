import Mathlib
import Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMass.TypeII
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.WholeRosser

namespace Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux

open Finset Filter
open scoped BigOperators Classical

noncomputable section

section EvenAnalytic

open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedTypeII
open Conjectures.QuadraticPrimes.RedAForcedTypeIIWrap

lemma class_bilinear_sqtail_bound {q₀ r₀ : ℕ} (hq₀ : 1 ≤ q₀) (hq2 : q₀ ≤ 2) (hr₀ : r₀ < q₀)
    (hroot : q₀ ∣ r₀ ^ 2 + 1) (J : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      let A := ⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊
      let B := ⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊
      let K₀ := ⌊(x : ℝ) ^ (1 / 6400 : ℝ)⌋₊
      ∀ (α β : ℕ → ℝ),
        (∀ m, |α m| ≤ (m.divisors.card : ℝ) ^ J) →
        (∀ n, |β n| ≤ (n.divisors.card : ℝ) ^ J) →
        ∑ k ∈ Finset.Ioc K₀ B,
          ∑ m ∈ Finset.Icc 1 A,
            ∑ n ∈ (Finset.Icc 1 B).filter (fun n => sqPart n = k),
              |α m * β n * hybridClassError q₀ r₀ fixedWindow (x : ℝ) (m * n)| ≤
          (x : ℝ) ^ (1 - 1 / 20000 : ℝ) / 4 := by
  have hq0_pos : 0 < q₀ := by omega
  have hq0_Rge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  let εJ : ℝ := 1 / (200000 * ((J : ℝ) + 1))
  have hεJ : 0 < εJ := by dsimp [εJ]; positivity
  obtain ⟨KdivJ, hKdivJ, hDivJ⟩ := divisor_count_le_rpow hεJ
  obtain ⟨Kdiv1, hKdiv1, hDiv1⟩ := divisor_count_le_rpow (show (0 : ℝ) < 1 / 200000 by norm_num)
  let KJ : ℝ := KdivJ ^ J * (4 : ℝ) ^ (1 / 200000 : ℝ)
  have hKJ : 0 < KJ := by unfold KJ; positivity
  let C1 : ℝ := KJ ^ 2 * Kdiv1 * 8
  let C2 : ℝ := KJ ^ 2 * (Kdiv1 * 2) ^ 2 * (Kdiv1 * 2 + 1) * 4
  have hC1 : 0 ≤ C1 := by unfold C1; positivity
  have hC2 : 0 ≤ C2 := by unfold C2; positivity
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hSmall := hcast.eventually (hybridClassError_small_pt hq₀ hq2 hr₀ hroot)
  filter_upwards [eventually_ge_atTop (100 : ℕ), hSmall,
    hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 6400 by norm_num)).eventually_ge_atTop (4 : ℝ)),
    hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 400000 by norm_num)).eventually_ge_atTop (800002 : ℝ)),
    hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20000 by norm_num)).eventually_ge_atTop (16 * (C1 + C2) + 1)),
    hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop (16 * (C2 + 1) + 1))]
    with x hx100 hSm hK0big hlog_rpow hCbig hC2big
  dsimp only
  set A := ⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊
  set B := ⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊
  set K₀ := ⌊(x : ℝ) ^ (1 / 6400 : ℝ)⌋₊
  intro α β hα hβ
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith only [hx1]
  have hxpos : 0 < x := by omega
  have hA_le : (A : ℝ) ≤ 2 * (x : ℝ) := by
    calc (A : ℝ) ≤ (2 * (x : ℝ)) ^ (97 / 100 : ℝ) := Nat.floor_le (by positivity)
      _ ≤ (2 * (x : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1]) (by norm_num)
      _ = 2 * (x : ℝ) := Real.rpow_one _
  have hB_le_half : (B : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
    calc (B : ℝ) ≤ (2 * (x : ℝ)) ^ (24 / 100 : ℝ) := Nat.floor_le (by positivity)
      _ ≤ ((x : ℝ) ^ (2 : ℝ)) ^ (24 / 100 : ℝ) := by
          apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
          rw [show (x : ℝ) ^ (2 : ℝ) = (x : ℝ) * (x : ℝ) by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]]
          have hx10 : (10 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 10 ≤ x by omega)
          nlinarith only [hx10]
      _ = (x : ℝ) ^ (48 / 100 : ℝ) := by rw [← Real.rpow_mul hx0.le]; norm_num
      _ ≤ (x : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hB_le : (B : ℝ) ≤ (x : ℝ) ^ (1 - 1 / 3200 : ℝ) :=
    hB_le_half.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hB_le_2x : (B : ℝ) ≤ 2 * (x : ℝ) := hB_le.trans (by
    calc (x : ℝ) ^ (1 - 1 / 3200 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = (x : ℝ) := Real.rpow_one _
      _ ≤ 2 * (x : ℝ) := by linarith only [hx0])
  have hK0_ge : (x : ℝ) ^ (1 / 6400 : ℝ) / 2 ≤ (K₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((x : ℝ) ^ (1 / 6400 : ℝ))
    linarith only [hlt, hK0big]
  have hK0_ge1 : 1 ≤ K₀ := by
    have : (1 : ℝ) ≤ (K₀ : ℝ) := by linarith only [hK0_ge, hK0big]
    exact_mod_cast this
  have hdiv_pow_J : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ 4 * (x : ℝ) →
      (u.divisors.card : ℝ) ^ J ≤ KJ * (x : ℝ) ^ (1 / 200000 : ℝ) := by
    intro u hu0 hu_le
    have h1 : (u.divisors.card : ℝ) ≤ KdivJ * (u : ℝ) ^ εJ := hDivJ u hu0
    have h2 : ((u.divisors.card : ℝ) ^ J) ≤ KdivJ ^ J * (u : ℝ) ^ ((J : ℝ) * εJ) := by
      calc (u.divisors.card : ℝ) ^ J ≤ (KdivJ * (u : ℝ) ^ εJ) ^ J :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h1 J
        _ = KdivJ ^ J * ((u : ℝ) ^ εJ) ^ J := mul_pow _ _ _
        _ = KdivJ ^ J * (u : ℝ) ^ ((J : ℝ) * εJ) := by
            rw [← Real.rpow_natCast ((u : ℝ) ^ εJ) J, ← Real.rpow_mul (Nat.cast_nonneg u), mul_comm εJ]
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu0
    have h3 : (u : ℝ) ^ ((J : ℝ) * εJ) ≤ (4 * (x : ℝ)) ^ (1 / 200000 : ℝ) := by
      have hexp : (J : ℝ) * εJ ≤ 1 / 200000 := by
        dsimp [εJ]
        have hpos : (0 : ℝ) < 200000 * ((J : ℝ) + 1) := by positivity
        rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 200000)]
        nlinarith only [Nat.cast_nonneg (α := ℝ) J]
      calc (u : ℝ) ^ ((J : ℝ) * εJ) ≤ (u : ℝ) ^ (1 / 200000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hu1 hexp
        _ ≤ (4 * (x : ℝ)) ^ (1 / 200000 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg u) hu_le (by norm_num)
    calc (u.divisors.card : ℝ) ^ J ≤ KdivJ ^ J * (4 * (x : ℝ)) ^ (1 / 200000 : ℝ) :=
          h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = KJ * (x : ℝ) ^ (1 / 200000 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hx0.le]; dsimp [KJ]; ring
  have hlog_le : 1 + Real.log (2 * (x : ℝ)) ≤ (x : ℝ) ^ (1 / 200000 : ℝ) := by
    have h1 : Real.log ((2 * (x : ℝ)) ^ (1 / 400000 : ℝ)) ≤ (2 * (x : ℝ)) ^ (1 / 400000 : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    rw [Real.log_rpow (by positivity)] at h1
    have h2 : (2 * (x : ℝ)) ^ (1 / 400000 : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 400000 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hx0.le]
      have : (2 : ℝ) ^ (1 / 400000 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
      gcongr
    have h3 : 1 + Real.log (2 * (x : ℝ)) ≤ 800002 * (x : ℝ) ^ (1 / 400000 : ℝ) := by
      have hge1 : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 400000 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      linarith only [h1, h2, hge1]
    calc 1 + Real.log (2 * (x : ℝ)) ≤ 800002 * (x : ℝ) ^ (1 / 400000 : ℝ) := h3
      _ ≤ (x : ℝ) ^ (1 / 400000 : ℝ) * (x : ℝ) ^ (1 / 400000 : ℝ) :=
          mul_le_mul_of_nonneg_right hlog_rpow (by positivity)
      _ = (x : ℝ) ^ (1 / 200000 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  have hcount_nonneg : ∀ d : ℕ, 0 ≤ (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) d).re := by
    intro d
    rw [classSmoothedCount_eq_nat_block q₀ r₀ hr₀ fixedWindow hxpos d fixedWindow_support, Complex.re_sum]
    apply Finset.sum_nonneg
    intro t _
    split_ifs
    · exact (fixedWindow_re_mem_unit _).1
    · simp
  have hrho_5x2 : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ 5 * (x : ℝ) ^ 2 →
      (u.divisors.card : ℝ) ≤ Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ) := by
    intro u hu0 hu_le
    have h5 : (5 : ℝ) ^ (1 / 200000 : ℝ) ≤ 2 := by
      have h1 : (5 : ℝ) ^ (1 / 200000 : ℝ) ≤ (5 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h2 : (5 : ℝ) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      have h3 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith only [h1, h2, h3]
    calc (u.divisors.card : ℝ) ≤ Kdiv1 * (u : ℝ) ^ (1 / 200000 : ℝ) := hDiv1 u hu0
      _ ≤ Kdiv1 * (5 * (x : ℝ) ^ 2) ^ (1 / 200000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg u) hu_le (by norm_num)) hKdiv1.le
      _ = Kdiv1 * ((5 : ℝ) ^ (1 / 200000 : ℝ) * (x : ℝ) ^ (1 / 100000 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_natCast (x : ℝ) 2, ← Real.rpow_mul hx0.le]; norm_num
      _ ≤ Kdiv1 * (2 * (x : ℝ) ^ (1 / 100000 : ℝ)) := by gcongr
      _ = Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ) := by ring
  have hper_k : ∀ k ∈ Finset.Ioc K₀ B,
      ∑ m ∈ Finset.Icc 1 A, ∑ n ∈ (Finset.Icc 1 B).filter (fun n => sqPart n = k),
        |α m * β n * hybridClassError q₀ r₀ fixedWindow (x : ℝ) (m * n)| ≤
        (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 *
          ((Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 *
              ((x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) / ((k : ℝ) ^ 2) + 1) +
            (x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) * ((k : ℝ) ^ 2)⁻¹ *
              (1 + Real.log (2 * (x : ℝ))) ^ 2) := by
    intro k hk
    set Fk := (Finset.Icc 1 B).filter (fun n => sqPart n = k)
    by_cases hFk : Fk.Nonempty
    · by_cases hkcop : k.Coprime q₀
      · obtain ⟨n₀, hn₀⟩ := hFk
        have hn₀I := (Finset.mem_filter.mp hn₀).1
        have hn₀sq := (Finset.mem_filter.mp hn₀).2
        have hn₀ne : n₀ ≠ 0 := by have := (Finset.mem_Icc.mp hn₀I).1; omega
        have hk2_le_B : k ^ 2 ≤ B := by
          have heq := sqPart_sq_mul_sqfreePart hn₀ne
          rw [hn₀sq] at heq
          have h1 : k ^ 2 ≤ k ^ 2 * sqfreePart n₀ := Nat.le_mul_of_pos_right _ (sqfreePart_pos n₀)
          have h2 : n₀ ≤ B := (Finset.mem_Icc.mp hn₀I).2
          omega
        have hk_pos : 0 < k := by have := (Finset.mem_Ioc.mp hk).1; omega
        have hstep_pt : ∀ m ∈ Finset.Icc 1 A, ∀ n ∈ Fk,
            |α m * β n * hybridClassError q₀ r₀ fixedWindow (x : ℝ) (m * n)| ≤
              (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 *
                ((classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) (m * n)).re +
                  (x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) * ((m : ℝ)⁻¹ * (n : ℝ)⁻¹)) := by
          intro m hm n hn
          have hm1 : 0 < m := (Finset.mem_Icc.mp hm).1
          have hn1 : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          have hm_le : (m : ℝ) ≤ 4 * (x : ℝ) :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (by linarith only [hA_le, hx0])
          have hn_le : (n : ℝ) ≤ 4 * (x : ℝ) :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).trans (by linarith only [hB_le_2x, hx0])
          have hαm : |α m| ≤ KJ * (x : ℝ) ^ (1 / 200000 : ℝ) := (hα m).trans (hdiv_pow_J m hm1 hm_le)
          have hβn : |β n| ≤ KJ * (x : ℝ) ^ (1 / 200000 : ℝ) := (hβ n).trans (hdiv_pow_J n hn1 hn_le)
          have hmn_le : ((m * n : ℕ) : ℝ) ≤ 5 * (x : ℝ) ^ 2 := by
            rw [Nat.cast_mul]
            have hm2 : (m : ℝ) ≤ 2 * (x : ℝ) := (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans hA_le
            have hn2 : (n : ℝ) ≤ 2 * (x : ℝ) :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).trans hB_le_2x
            nlinarith only [hm2, hn2, hx0, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
          have hrho_mn : (rho (m * n) : ℝ) ≤ Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ) :=
            (Nat.cast_le.mpr (rho_le_divisor_count (m * n))).trans
              (hrho_5x2 (m * n) (Nat.mul_pos hm1 hn1) hmn_le)
          have herr_le : |hybridClassError q₀ r₀ fixedWindow (x : ℝ) (m * n)| ≤
              (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) (m * n)).re +
                (x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) * ((m : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
            by_cases hcop : (m * n).Coprime q₀
            · unfold hybridClassError hybridClassCount classMainScale
              rw [ite_eq_left hcop]
              have htri := abs_sub ((classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) (m * n)).re)
                ((fixedIntegral * (x : ℝ) / (q₀ : ℝ)) * (rho (m * n) : ℝ) / ((m * n : ℕ) : ℝ))
              rw [abs_of_nonneg (hcount_nonneg (m * n))] at htri
              have hmain_nn : 0 ≤ (fixedIntegral * (x : ℝ) / (q₀ : ℝ)) * (rho (m * n) : ℝ) / ((m * n : ℕ) : ℝ) := by
                have := fixedIntegral_bounds.1; positivity
              rw [abs_of_nonneg hmain_nn] at htri
              have hmain_le : (fixedIntegral * (x : ℝ) / (q₀ : ℝ)) * (rho (m * n) : ℝ) / ((m * n : ℕ) : ℝ) ≤
                  (x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) * ((m : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
                have hfq : fixedIntegral * (x : ℝ) / (q₀ : ℝ) ≤ (x : ℝ) := by
                  have h1 : fixedIntegral * (x : ℝ) ≤ (x : ℝ) := by nlinarith only [fixedIntegral_bounds.2, hx0]
                  exact (div_le_self hx0.le hq0_Rge1).trans' (div_le_div_of_nonneg_right h1 (by positivity))
                rw [div_eq_mul_inv, Nat.cast_mul, mul_inv]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul hfq hrho_mn (Nat.cast_nonneg _) hx0.le) (by positivity)
              have hfi : (∫ t : ℝ, (fixedWindow t).re) = fixedIntegral := rfl
              rw [hfi]
              linarith only [htri, hmain_le]
            · rw [hybridClassError_eq_zero_of_not_coprime fixedWindow (x : ℝ) hcop, abs_zero]
              have h1 := hcount_nonneg (m * n)
              have h2 : 0 ≤ (x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) * ((m : ℝ)⁻¹ * (n : ℝ)⁻¹) := by positivity
              linarith only [h1, h2]
          rw [abs_mul, abs_mul, sq]
          have hprod : |α m| * |β n| ≤ (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) * (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) :=
            mul_le_mul hαm hβn (abs_nonneg _) (by positivity)
          exact mul_le_mul hprod herr_le (abs_nonneg _) (by positivity)
        have hsum_split :
            ∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Fk,
              |α m * β n * hybridClassError q₀ r₀ fixedWindow (x : ℝ) (m * n)| ≤
            (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 *
              ((∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Fk, (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) (m * n)).re) +
                (x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) *
                  (∑ m ∈ Finset.Icc 1 A, (m : ℝ)⁻¹) * (∑ n ∈ Fk, (n : ℝ)⁻¹)) := by
          calc ∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Fk,
                  |α m * β n * hybridClassError q₀ r₀ fixedWindow (x : ℝ) (m * n)|
              ≤ ∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Fk,
                  (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 *
                    ((classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) (m * n)).re +
                      (x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) * ((m : ℝ)⁻¹ * (n : ℝ)⁻¹)) :=
                Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hstep_pt m hm n hn
            _ = (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 *
                  ((∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Fk, (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) (m * n)).re) +
                    (x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) *
                      (∑ m ∈ Finset.Icc 1 A, (m : ℝ)⁻¹) * (∑ n ∈ Fk, (n : ℝ)⁻¹)) := by
                simp only [← Finset.mul_sum, Finset.sum_add_distrib]
                congr 2
                rw [← Finset.sum_mul]; ring
        -- Bound actual count double sum via `(classSmoothedCount ... (k^2)).re`
        have hcount_sum :
            ∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Fk, (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) (m * n)).re ≤
              (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 *
                (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) (k ^ 2)).re := by
          simp_rw [classSmoothedCount_eq_nat_block q₀ r₀ hr₀ fixedWindow hxpos _ fixedWindow_support, Complex.re_sum]
          rw [Finset.sum_comm]
          calc ∑ n ∈ Fk, ∑ m ∈ Finset.Icc 1 A, ∑ t ∈ Finset.Ioc x (2 * x),
                  (if Nat.mod t q₀ = r₀ ∧ q₀ * (m * n) ∣ t ^ 2 + 1 then fixedWindow ((t : ℝ) / (x : ℝ)) else 0).re
              = ∑ t ∈ Finset.Ioc x (2 * x),
                  ∑ n ∈ Fk, ∑ m ∈ Finset.Icc 1 A,
                    (if Nat.mod t q₀ = r₀ ∧ q₀ * (m * n) ∣ t ^ 2 + 1 then fixedWindow ((t : ℝ) / (x : ℝ)) else 0).re := by
                trans (∑ n ∈ Fk, ∑ t ∈ Finset.Ioc x (2 * x), ∑ m ∈ Finset.Icc 1 A,
                    (if Nat.mod t q₀ = r₀ ∧ q₀ * (m * n) ∣ t ^ 2 + 1 then fixedWindow ((t : ℝ) / (x : ℝ)) else 0).re)
                · apply Finset.sum_congr rfl; intro n _; exact Finset.sum_comm
                · exact Finset.sum_comm
            _ ≤ ∑ t ∈ Finset.Ioc x (2 * x),
                  (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 *
                    (if Nat.mod t q₀ = r₀ ∧ q₀ * k ^ 2 ∣ t ^ 2 + 1 then fixedWindow ((t : ℝ) / (x : ℝ)) else 0).re := by
                apply Finset.sum_le_sum
                intro t ht
                by_cases hcond : Nat.mod t q₀ = r₀ ∧ q₀ * k ^ 2 ∣ t ^ 2 + 1
                · rw [if_pos hcond]
                  have ht2_le : ((t ^ 2 + 1 : ℕ) : ℝ) ≤ 5 * (x : ℝ) ^ 2 := by
                    have ht_le : (t : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp ht).2
                    push_cast; nlinarith only [ht_le, hx1]
                  have hdiv_t : ((t ^ 2 + 1).divisors.card : ℝ) ≤ Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ) :=
                    hrho_5x2 (t ^ 2 + 1) (Nat.succ_pos _) ht2_le
                  have hinner : ∑ n ∈ Fk, ∑ m ∈ Finset.Icc 1 A,
                      (if Nat.mod t q₀ = r₀ ∧ q₀ * (m * n) ∣ t ^ 2 + 1 then fixedWindow ((t : ℝ) / (x : ℝ)) else 0).re ≤
                      ((t ^ 2 + 1).divisors.card : ℝ) ^ 2 * (fixedWindow ((t : ℝ) / (x : ℝ))).re := by
                    have hsub1 : ∀ n ∈ Fk, ∑ m ∈ Finset.Icc 1 A,
                        (if Nat.mod t q₀ = r₀ ∧ q₀ * (m * n) ∣ t ^ 2 + 1 then fixedWindow ((t : ℝ) / (x : ℝ)) else 0).re ≤
                        if n ∈ (t ^ 2 + 1).divisors then ((t ^ 2 + 1).divisors.card : ℝ) * (fixedWindow ((t : ℝ) / (x : ℝ))).re else 0 := by
                      intro n _
                      by_cases hnd : n ∈ (t ^ 2 + 1).divisors
                      · rw [if_pos hnd]
                        have hsub_step : ∑ m ∈ Finset.Icc 1 A,
                            (if Nat.mod t q₀ = r₀ ∧ q₀ * (m * n) ∣ t ^ 2 + 1 then fixedWindow ((t : ℝ) / (x : ℝ)) else 0).re ≤
                            ((t ^ 2 + 1).divisors.card : ℝ) * (fixedWindow ((t : ℝ) / (x : ℝ))).re :=
                          calc ∑ m ∈ Finset.Icc 1 A,
                                  (if Nat.mod t q₀ = r₀ ∧ q₀ * (m * n) ∣ t ^ 2 + 1 then fixedWindow ((t : ℝ) / (x : ℝ)) else 0).re
                              ≤ ∑ m ∈ Finset.Icc 1 A,
                                  if m ∈ (t ^ 2 + 1).divisors then (fixedWindow ((t : ℝ) / (x : ℝ))).re else 0 := by
                                apply Finset.sum_le_sum; intro m _
                                split_ifs with h1 h2
                                · exact le_rfl
                                · exfalso; apply h2
                                  exact Nat.mem_divisors.mpr ⟨((dvd_mul_right m n).trans (dvd_mul_left _ q₀)).trans h1.2, Nat.succ_ne_zero _⟩
                                · simp only [Complex.zero_re]; exact (fixedWindow_re_mem_unit _).1
                                · simp
                            _ = (((Finset.Icc 1 A).filter (· ∈ (t ^ 2 + 1).divisors)).card : ℝ) * (fixedWindow ((t : ℝ) / (x : ℝ))).re := by
                                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                            _ ≤ ((t ^ 2 + 1).divisors.card : ℝ) * (fixedWindow ((t : ℝ) / (x : ℝ))).re := by
                                apply mul_le_mul_of_nonneg_right _ (fixedWindow_re_mem_unit _).1
                                exact_mod_cast Finset.card_le_card (fun m hm => (Finset.mem_filter.mp hm).2)
                        exact hsub_step
                      · rw [if_neg hnd]
                        apply Finset.sum_nonpos; intro m _
                        have hnot : ¬ (Nat.mod t q₀ = r₀ ∧ q₀ * (m * n) ∣ t ^ 2 + 1) := fun h =>
                          hnd (Nat.mem_divisors.mpr ⟨((dvd_mul_left n m).trans (dvd_mul_left _ q₀)).trans h.2, Nat.succ_ne_zero _⟩)
                        rw [if_neg hnot, Complex.zero_re]
                    have hinner_step : ∑ n ∈ Fk, ∑ m ∈ Finset.Icc 1 A,
                        (if Nat.mod t q₀ = r₀ ∧ q₀ * (m * n) ∣ t ^ 2 + 1 then fixedWindow ((t : ℝ) / (x : ℝ)) else 0).re ≤
                        ((t ^ 2 + 1).divisors.card : ℝ) ^ 2 * (fixedWindow ((t : ℝ) / (x : ℝ))).re :=
                      calc ∑ n ∈ Fk, ∑ m ∈ Finset.Icc 1 A,
                              (if Nat.mod t q₀ = r₀ ∧ q₀ * (m * n) ∣ t ^ 2 + 1 then fixedWindow ((t : ℝ) / (x : ℝ)) else 0).re
                          ≤ ∑ n ∈ Fk, if n ∈ (t ^ 2 + 1).divisors then ((t ^ 2 + 1).divisors.card : ℝ) * (fixedWindow ((t : ℝ) / (x : ℝ))).re else 0 :=
                            Finset.sum_le_sum hsub1
                        _ = ((Fk.filter (· ∈ (t ^ 2 + 1).divisors)).card : ℝ) *
                              (((t ^ 2 + 1).divisors.card : ℝ) * (fixedWindow ((t : ℝ) / (x : ℝ))).re) := by
                            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                        _ ≤ ((t ^ 2 + 1).divisors.card : ℝ) *
                              (((t ^ 2 + 1).divisors.card : ℝ) * (fixedWindow ((t : ℝ) / (x : ℝ))).re) := by
                            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (fixedWindow_re_mem_unit _).1)
                            exact_mod_cast Finset.card_le_card (fun n hn => (Finset.mem_filter.mp hn).2)
                        _ = ((t ^ 2 + 1).divisors.card : ℝ) ^ 2 * (fixedWindow ((t : ℝ) / (x : ℝ))).re := by ring
                    exact hinner_step
                  exact hinner.trans (mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_t 2) (fixedWindow_re_mem_unit _).1)
                · rw [ite_eq_right hcond, Complex.zero_re, mul_zero]
                  apply Finset.sum_nonpos; intro n hn
                  apply Finset.sum_nonpos; intro m _
                  have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
                  have hk2_dvd_n : k ^ 2 ∣ n := by
                    have heq := sqPart_sq_mul_sqfreePart hn_ne
                    rw [(Finset.mem_filter.mp hn).2] at heq
                    exact ⟨sqfreePart n, heq.symm⟩
                  have hnot : ¬ (Nat.mod t q₀ = r₀ ∧ q₀ * (m * n) ∣ t ^ 2 + 1) := fun h =>
                    hcond ⟨h.1, (Nat.mul_dvd_mul_left q₀ (hk2_dvd_n.trans (dvd_mul_left n m))).trans h.2⟩
                  rw [ite_eq_right hnot, Complex.zero_re]
            _ = (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 *
                  ∑ t ∈ Finset.Ioc x (2 * x),
                    (if Nat.mod t q₀ = r₀ ∧ q₀ * k ^ 2 ∣ t ^ 2 + 1 then fixedWindow ((t : ℝ) / (x : ℝ)) else 0).re := by
                rw [← Finset.mul_sum]
        -- Bound `(classSmoothedCount ... (k^2)).re` using `hSm`
        have hk2_cnt : (classSmoothedCount q₀ r₀ fixedWindow (x : ℝ) (k ^ 2)).re ≤
            (x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) / ((k : ℝ) ^ 2) + 1 := by
          have hk2_pos : 0 < k ^ 2 := pow_pos hk_pos 2
          have hk2_le_sm : ((k ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) ^ (1 - 1 / 3200 : ℝ) :=
            (Nat.cast_le.mpr hk2_le_B).trans hB_le
          have hsm_k2 := hSm (k ^ 2) hk2_pos hk2_le_sm
          unfold hybridClassError hybridClassCount classMainScale at hsm_k2
          rw [ite_eq_left (hkcop.pow_left 2)] at hsm_k2
          have hrho_k2 : (rho (k ^ 2) : ℝ) ≤ Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ) := by
            have hk2_5x2 : ((k ^ 2 : ℕ) : ℝ) ≤ 5 * (x : ℝ) ^ 2 :=
              (Nat.cast_le.mpr hk2_le_B).trans (hB_le_2x.trans (by nlinarith only [hx1]))
            exact (Nat.cast_le.mpr (rho_le_divisor_count (k ^ 2))).trans (hrho_5x2 (k ^ 2) hk2_pos hk2_5x2)
          have hmain_k2 : (fixedIntegral * (x : ℝ) / (q₀ : ℝ)) * (rho (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ) ≤
              (x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) / ((k : ℝ) ^ 2) := by
            have hfq : fixedIntegral * (x : ℝ) / (q₀ : ℝ) ≤ (x : ℝ) := by
              have h1 : fixedIntegral * (x : ℝ) ≤ (x : ℝ) := by nlinarith only [fixedIntegral_bounds.2, hx0]
              exact (div_le_self hx0.le hq0_Rge1).trans' (div_le_div_of_nonneg_right h1 (by positivity))
            rw [Nat.cast_pow]
            exact div_le_div_of_nonneg_right (mul_le_mul hfq hrho_k2 (Nat.cast_nonneg _) hx0.le) (by positivity)
          have hxinv : (x : ℝ) ^ (-(1 : ℝ)) ≤ 1 :=
            (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (-(1 : ℝ)) ≤ 0)).trans_eq (Real.rpow_zero _)
          have hfi : (∫ t : ℝ, (fixedWindow t).re) = fixedIntegral := rfl
          rw [hfi] at hsm_k2
          have habs := (le_abs_self _).trans hsm_k2
          linarith only [habs, hmain_k2, hxinv]
        -- Bound `∑ m ∈ Icc 1 A, m⁻¹` and `∑ n ∈ Fk, n⁻¹`
        have hsumA : ∑ m ∈ Finset.Icc 1 A, (m : ℝ)⁻¹ ≤ 1 + Real.log (2 * (x : ℝ)) := by
          refine (sum_inv_Icc_le A).trans ?_
          have h1 : max (1 : ℝ) (A : ℝ) ≤ 2 * (x : ℝ) := max_le (by linarith only [hx1]) hA_le
          linarith only [Real.log_le_log (lt_max_of_lt_left zero_lt_one) h1]
        have hsumFk : ∑ n ∈ Fk, (n : ℝ)⁻¹ ≤ ((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (2 * (x : ℝ))) := by
          have h1 : ∑ n ∈ Fk, (n : ℝ)⁻¹ = ((k : ℝ) ^ 2)⁻¹ * ∑ n ∈ Fk, (sqfreePart n : ℝ)⁻¹ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro n hn
            have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
            have heq := sqPart_sq_mul_sqfreePart hn_ne
            rw [(Finset.mem_filter.mp hn).2] at heq
            conv_lhs => rw [← heq]
            rw [Nat.cast_mul, Nat.cast_pow, mul_inv]
          have hinj : Set.InjOn sqfreePart (Fk : Set ℕ) := by
            intro n₁ hn₁ n₂ hn₂ hEq
            have h1ne : n₁ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1; omega
            have h2ne : n₂ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1; omega
            rw [← sqPart_sq_mul_sqfreePart h1ne, ← sqPart_sq_mul_sqfreePart h2ne,
              (Finset.mem_filter.mp hn₁).2, (Finset.mem_filter.mp hn₂).2, hEq]
          have hsub : Fk.image sqfreePart ⊆ Finset.Icc 1 B := by
            intro r hr
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
            have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
            have hle : sqfreePart n ≤ n := by
              have heq := sqPart_sq_mul_sqfreePart hn_ne
              have h1 : 1 ≤ sqPart n ^ 2 := one_le_pow₀ (sqPart_pos n)
              nlinarith only [heq, h1]
            exact Finset.mem_Icc.mpr ⟨sqfreePart_pos n, hle.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2⟩
          have h2 : ∑ n ∈ Fk, (sqfreePart n : ℝ)⁻¹ ≤ ∑ r ∈ Finset.Icc 1 B, (r : ℝ)⁻¹ := by
            have himg : ∑ r ∈ Fk.image sqfreePart, (r : ℝ)⁻¹ = ∑ n ∈ Fk, (sqfreePart n : ℝ)⁻¹ :=
              Finset.sum_image hinj
            rw [← himg]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          have h3 : ∑ r ∈ Finset.Icc 1 B, (r : ℝ)⁻¹ ≤ 1 + Real.log (2 * (x : ℝ)) := by
            refine (sum_inv_Icc_le B).trans ?_
            have hmax : max (1 : ℝ) (B : ℝ) ≤ 2 * (x : ℝ) := max_le (by linarith only [hx1]) hB_le_2x
            linarith only [Real.log_le_log (lt_max_of_lt_left zero_lt_one) hmax]
          rw [h1]
          exact mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
        refine hsum_split.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hpart1 := hcount_sum.trans (mul_le_mul_of_nonneg_left hk2_cnt (by positivity))
        have hpart2 : (x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) *
            (∑ m ∈ Finset.Icc 1 A, (m : ℝ)⁻¹) * (∑ n ∈ Fk, (n : ℝ)⁻¹) ≤
            (x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) * ((k : ℝ) ^ 2)⁻¹ *
              (1 + Real.log (2 * (x : ℝ))) ^ 2 := by
          have hmul : (∑ m ∈ Finset.Icc 1 A, (m : ℝ)⁻¹) * (∑ n ∈ Fk, (n : ℝ)⁻¹) ≤
              ((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (2 * (x : ℝ))) ^ 2 := by
            calc (∑ m ∈ Finset.Icc 1 A, (m : ℝ)⁻¹) * (∑ n ∈ Fk, (n : ℝ)⁻¹)
                ≤ (1 + Real.log (2 * (x : ℝ))) * (((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (2 * (x : ℝ)))) :=
                  mul_le_mul hsumA hsumFk (Finset.sum_nonneg fun _ _ => by positivity)
                    (by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (x : ℝ) by linarith only [hx1]); linarith only [this])
              _ = ((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (2 * (x : ℝ))) ^ 2 := by ring
          calc (x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) *
                  (∑ m ∈ Finset.Icc 1 A, (m : ℝ)⁻¹) * (∑ n ∈ Fk, (n : ℝ)⁻¹)
              = (x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) *
                  ((∑ m ∈ Finset.Icc 1 A, (m : ℝ)⁻¹) * (∑ n ∈ Fk, (n : ℝ)⁻¹)) := by ring
            _ ≤ (x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) *
                  (((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (2 * (x : ℝ))) ^ 2) :=
                mul_le_mul_of_nonneg_left hmul (by positivity)
            _ = (x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) * ((k : ℝ) ^ 2)⁻¹ *
                  (1 + Real.log (2 * (x : ℝ))) ^ 2 := by ring
        linarith only [hpart1, hpart2]
      · have hzero : ∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Fk,
            |α m * β n * hybridClassError q₀ r₀ fixedWindow (x : ℝ) (m * n)| = 0 := by
          apply Finset.sum_eq_zero; intro m _
          apply Finset.sum_eq_zero; intro n hn
          have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
          have hk_dvd_n : k ∣ n := by
            have heq := sqPart_sq_mul_sqfreePart hn_ne
            rw [(Finset.mem_filter.mp hn).2] at heq
            exact (dvd_pow_self k (by decide : 2 ≠ 0)).trans ⟨sqfreePart n, heq.symm⟩
          have hncop : ¬ (m * n).Coprime q₀ := fun hc => hkcop (hc.coprime_dvd_left (hk_dvd_n.trans (dvd_mul_left n m)))
          rw [hybridClassError_eq_zero_of_not_coprime fixedWindow (x : ℝ) hncop, mul_zero, abs_zero]
        rw [hzero]; positivity
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFk]
      simp only [Finset.sum_empty, Finset.sum_const_zero]
      positivity
  -- Sum `hper_k` over `k ∈ Finset.Ioc K₀ B`
  have hsum_k : ∑ k ∈ Finset.Ioc K₀ B,
      ∑ m ∈ Finset.Icc 1 A, ∑ n ∈ (Finset.Icc 1 B).filter (fun n => sqPart n = k),
        |α m * β n * hybridClassError q₀ r₀ fixedWindow (x : ℝ) (m * n)| ≤
      C2 * (x : ℝ) ^ (1 + 4 / 100000 : ℝ) * (1 / (K₀ : ℝ)) +
      C2 * (x : ℝ) ^ (3 / 100000 : ℝ) * (B : ℝ) +
      C1 * (x : ℝ) ^ (1 + 3 / 100000 : ℝ) * (1 / (K₀ : ℝ)) := by
    have hinv_sum := sum_inv_sq_Ioc_le (B := B) hK0_ge1
    have hcard_Ioc : ((Finset.Ioc K₀ B).card : ℝ) ≤ (B : ℝ) := by
      have : (Finset.Ioc K₀ B).card = B - K₀ := Nat.card_Ioc K₀ B
      rw [this]; exact_mod_cast Nat.sub_le B K₀
    calc ∑ k ∈ Finset.Ioc K₀ B, _
        ≤ ∑ k ∈ Finset.Ioc K₀ B,
            ((KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 *
              ((Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 *
                  ((x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) / ((k : ℝ) ^ 2) + 1) +
                (x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) * ((k : ℝ) ^ 2)⁻¹ *
                  (1 + Real.log (2 * (x : ℝ))) ^ 2)) := Finset.sum_le_sum hper_k
      _ = (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 *
            ((x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ))) * (∑ k ∈ Finset.Ioc K₀ B, ((k : ℝ) ^ 2)⁻¹) +
          (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 *
            ((Finset.Ioc K₀ B).card : ℝ) +
          (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * ((x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ))) *
            (1 + Real.log (2 * (x : ℝ))) ^ 2 * (∑ k ∈ Finset.Ioc K₀ B, ((k : ℝ) ^ 2)⁻¹) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have hs1 : ∑ k ∈ Finset.Ioc K₀ B,
              (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * ((Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 *
                ((x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) / ((k : ℝ) ^ 2))) =
              (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 *
                ((x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ))) * (∑ k ∈ Finset.Ioc K₀ B, ((k : ℝ) ^ 2)⁻¹) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
            rw [div_eq_mul_inv]; ring
          have hs2 : ∑ k ∈ Finset.Ioc K₀ B,
              (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * ((x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) *
                ((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (2 * (x : ℝ))) ^ 2) =
              (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * ((x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ))) *
                (1 + Real.log (2 * (x : ℝ))) ^ 2 * (∑ k ∈ Finset.Ioc K₀ B, ((k : ℝ) ^ 2)⁻¹) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
          rw [hs1, hs2]; ring
      _ ≤ C2 * (x : ℝ) ^ (1 + 4 / 100000 : ℝ) * (1 / (K₀ : ℝ)) +
          C2 * (x : ℝ) ^ (3 / 100000 : ℝ) * (B : ℝ) +
          C1 * (x : ℝ) ^ (1 + 3 / 100000 : ℝ) * (1 / (K₀ : ℝ)) := by
          have ht1 : (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 *
              ((x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ))) * (∑ k ∈ Finset.Ioc K₀ B, ((k : ℝ) ^ 2)⁻¹) ≤
              C2 * (x : ℝ) ^ (1 + 4 / 100000 : ℝ) * (1 / (K₀ : ℝ)) := by
            have hpow : ((x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * ((x : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 *
                ((x : ℝ) * (x : ℝ) ^ (1 / 100000 : ℝ)) = (x : ℝ) ^ (1 + 4 / 100000 : ℝ) := by
              rw [sq, sq, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
              conv_lhs => arg 2; arg 1; rw [← Real.rpow_one (x : ℝ)]
              rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; norm_num
            have hcoeff : KJ ^ 2 * (Kdiv1 * 2) ^ 2 * (Kdiv1 * 2) ≤ C2 := by
              have hnn : 0 ≤ KJ ^ 2 * (Kdiv1 * 2) ^ 2 := by positivity
              dsimp [C2]; nlinarith only [hnn, hKdiv1]
            calc _ = (KJ ^ 2 * (Kdiv1 * 2) ^ 2 * (Kdiv1 * 2)) *
                    (((x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * ((x : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 *
                      ((x : ℝ) * (x : ℝ) ^ (1 / 100000 : ℝ))) * (∑ k ∈ Finset.Ioc K₀ B, ((k : ℝ) ^ 2)⁻¹) := by ring
              _ = (KJ ^ 2 * (Kdiv1 * 2) ^ 2 * (Kdiv1 * 2)) * (x : ℝ) ^ (1 + 4 / 100000 : ℝ) *
                    (∑ k ∈ Finset.Ioc K₀ B, ((k : ℝ) ^ 2)⁻¹) := by rw [hpow]
              _ ≤ C2 * (x : ℝ) ^ (1 + 4 / 100000 : ℝ) * (1 / (K₀ : ℝ)) := by gcongr
          have ht2 : (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 *
              ((Finset.Ioc K₀ B).card : ℝ) ≤ C2 * (x : ℝ) ^ (3 / 100000 : ℝ) * (B : ℝ) := by
            have hpow : ((x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * ((x : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 =
                (x : ℝ) ^ (3 / 100000 : ℝ) := by
              rw [sq, sq, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; norm_num
            have hcoeff : KJ ^ 2 * (Kdiv1 * 2) ^ 2 ≤ C2 := by
              have hnn : 0 ≤ KJ ^ 2 * (Kdiv1 * 2) ^ 2 := by positivity
              dsimp [C2]; nlinarith only [hnn, hKdiv1]
            calc _ = (KJ ^ 2 * (Kdiv1 * 2) ^ 2) *
                    (((x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * ((x : ℝ) ^ (1 / 100000 : ℝ)) ^ 2) *
                    ((Finset.Ioc K₀ B).card : ℝ) := by ring
              _ = (KJ ^ 2 * (Kdiv1 * 2) ^ 2) * (x : ℝ) ^ (3 / 100000 : ℝ) * ((Finset.Ioc K₀ B).card : ℝ) := by rw [hpow]
              _ ≤ C2 * (x : ℝ) ^ (3 / 100000 : ℝ) * (B : ℝ) := by gcongr
          have ht3 : (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * ((x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ))) *
              (1 + Real.log (2 * (x : ℝ))) ^ 2 * (∑ k ∈ Finset.Ioc K₀ B, ((k : ℝ) ^ 2)⁻¹) ≤
              C1 * (x : ℝ) ^ (1 + 3 / 100000 : ℝ) * (1 / (K₀ : ℝ)) := by
            have hlog2 : (1 + Real.log (2 * (x : ℝ))) ^ 2 ≤ ((x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (x : ℝ) by linarith only [hx1]); linarith only [this]) hlog_le 2
            have hpow : ((x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * ((x : ℝ) * (x : ℝ) ^ (1 / 100000 : ℝ)) *
                ((x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 = (x : ℝ) ^ (1 + 3 / 100000 : ℝ) := by
              rw [sq, ← Real.rpow_add hx0]
              conv_lhs => arg 1; arg 2; arg 1; rw [← Real.rpow_one (x : ℝ)]
              rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; norm_num
            have hcoeff : KJ ^ 2 * (Kdiv1 * 2) ≤ C1 := by
              dsimp [C1]; nlinarith only [sq_nonneg KJ, hKdiv1]
            calc _ ≤ (KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * ((x : ℝ) * (Kdiv1 * 2 * (x : ℝ) ^ (1 / 100000 : ℝ))) *
                    ((x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * (1 / (K₀ : ℝ)) := by gcongr
              _ = (KJ ^ 2 * (Kdiv1 * 2)) *
                    (((x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * ((x : ℝ) * (x : ℝ) ^ (1 / 100000 : ℝ)) *
                      ((x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2) * (1 / (K₀ : ℝ)) := by ring
              _ = (KJ ^ 2 * (Kdiv1 * 2)) * (x : ℝ) ^ (1 + 3 / 100000 : ℝ) * (1 / (K₀ : ℝ)) := by rw [hpow]
              _ ≤ C1 * (x : ℝ) ^ (1 + 3 / 100000 : ℝ) * (1 / (K₀ : ℝ)) := by gcongr
          linarith only [ht1, ht2, ht3]
  -- Finish by comparing each of the 3 terms with `(x : ℝ) ^ (1 - 1 / 20000) / 12`
  have h1K0 : 1 / (K₀ : ℝ) ≤ 2 * (x : ℝ) ^ (-(1 / 6400 : ℝ)) := by
    rw [Real.rpow_neg hx0.le, one_div, show 2 * ((x : ℝ) ^ (1 / 6400 : ℝ))⁻¹ = (((x : ℝ) ^ (1 / 6400 : ℝ)) / 2)⁻¹ by
      field_simp]
    exact inv_anti₀ (by positivity) hK0_ge
  have htermA : (C1 + C2) * (x : ℝ) ^ (1 + 4 / 100000 : ℝ) * (1 / (K₀ : ℝ)) ≤
      (x : ℝ) ^ (1 - 1 / 20000 : ℝ) / 8 := by
    calc (C1 + C2) * (x : ℝ) ^ (1 + 4 / 100000 : ℝ) * (1 / (K₀ : ℝ))
        ≤ (C1 + C2) * (x : ℝ) ^ (1 + 4 / 100000 : ℝ) * (2 * (x : ℝ) ^ (-(1 / 6400 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1K0 (by positivity)
      _ = (2 * (C1 + C2)) * ((x : ℝ) ^ (1 + 4 / 100000 : ℝ) * (x : ℝ) ^ (-(1 / 6400 : ℝ))) := by ring
      _ = (2 * (C1 + C2)) * (x : ℝ) ^ (1 + 4 / 100000 - 1 / 6400 : ℝ) := by
          rw [← Real.rpow_add hx0, sub_eq_add_neg]
      _ ≤ (2 * (C1 + C2)) * (x : ℝ) ^ (1 - 1 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by positivity)
      _ = (16 * (C1 + C2)) * (x : ℝ) ^ (-(1 / 20000 : ℝ)) * ((x : ℝ) ^ (1 - 1 / 20000 : ℝ) / 8) := by
          symm; rw [mul_div_assoc', mul_assoc, ← Real.rpow_add hx0]
          have : (-(1 / 20000 : ℝ)) + (1 - 1 / 20000) = 1 - 1 / 10000 := by norm_num
          rw [this]; ring
      _ ≤ 1 * ((x : ℝ) ^ (1 - 1 / 20000 : ℝ) / 8) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_one (by positivity)]
          linarith only [hCbig]
      _ = (x : ℝ) ^ (1 - 1 / 20000 : ℝ) / 8 := one_mul _
  have htermB : C2 * (x : ℝ) ^ (3 / 100000 : ℝ) * (B : ℝ) ≤ (x : ℝ) ^ (1 - 1 / 20000 : ℝ) / 8 := by
    calc C2 * (x : ℝ) ^ (3 / 100000 : ℝ) * (B : ℝ)
        ≤ C2 * (x : ℝ) ^ (3 / 100000 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hB_le_half (by positivity)
      _ = C2 * (x : ℝ) ^ (3 / 100000 + 1 / 2 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hx0]
      _ ≤ C2 * (x : ℝ) ^ (3 / 4 - 1 / 20000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) hC2
      _ = (8 * C2) * (x : ℝ) ^ (-(1 / 4 : ℝ)) * ((x : ℝ) ^ (1 - 1 / 20000 : ℝ) / 8) := by
          symm; rw [mul_div_assoc', mul_assoc, ← Real.rpow_add hx0]
          have : (-(1 / 4 : ℝ)) + (1 - 1 / 20000) = 3 / 4 - 1 / 20000 := by norm_num
          rw [this]; ring
      _ ≤ 1 * ((x : ℝ) ^ (1 - 1 / 20000 : ℝ) / 8) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_one (by positivity)]
          linarith only [hC2big, hC2]
      _ = (x : ℝ) ^ (1 - 1 / 20000 : ℝ) / 8 := one_mul _
  have hmono : C1 * (x : ℝ) ^ (1 + 3 / 100000 : ℝ) * (1 / (K₀ : ℝ)) ≤
      C1 * (x : ℝ) ^ (1 + 4 / 100000 : ℝ) * (1 / (K₀ : ℝ)) := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (show (1 + 3 / 100000 : ℝ) ≤ 1 + 4 / 100000 by norm_num)
    gcongr
  linarith only [hsum_k, htermA, htermB, hmono]

set_option maxHeartbeats 2400000 in
lemma class_bilinear_sqhead_bound {q₀ r₀ : ℕ} (hq₀ : 1 ≤ q₀) (hq2 : q₀ ≤ 2) (hr₀ : r₀ < q₀)
    (hroot : q₀ ∣ r₀ ^ 2 + 1) (J : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      let A := ⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊
      let B := ⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊
      let K₀ := ⌊(x : ℝ) ^ (1 / 6400 : ℝ)⌋₊
      ∀ (α β : ℕ → ℝ),
        (∀ m, |α m| ≤ (m.divisors.card : ℝ) ^ J) →
        (∀ n, |β n| ≤ (n.divisors.card : ℝ) ^ J) →
        |∑ k ∈ Finset.Icc 1 K₀,
          ∑ m ∈ Finset.Icc 1 A,
            ∑ n ∈ (Finset.Icc 1 B).filter (fun n => sqPart n = k),
              α m * β n * hybridClassError q₀ r₀ fixedWindow (x : ℝ) (m * n)| ≤
          (x : ℝ) ^ (1 - 1 / 20000 : ℝ) / 4 := by
  let εJ : ℝ := 1 / (200000 * ((J : ℝ) + 1))
  have hεJ : 0 < εJ := by dsimp [εJ]; positivity
  obtain ⟨KdivJ, hKdivJ, hDivJ⟩ := divisor_count_le_rpow hεJ
  let KJ : ℝ := KdivJ ^ J * (4 : ℝ) ^ (1 / 200000 : ℝ)
  have hKJ : 0 < KJ := by unfold KJ; positivity
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hSmall := hcast.eventually (hybridClassError_small_pt hq₀ hq2 hr₀ hroot)
  have hTypeII := hcast.eventually (class_typeII_extended hq₀ hq2 hr₀ hroot)
  filter_upwards [eventually_ge_atTop (1000 : ℕ), hSmall, hTypeII,
    hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2000 - 1 / 3200 by norm_num)).eventually_ge_atTop (4 : ℝ)),
    hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 100 - 1 / 3200 by norm_num)).eventually_ge_atTop (2 : ℝ)),
    hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 200 - 1 / 2000 by norm_num)).eventually_ge_atTop (10 : ℝ)),
    hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 400000 by norm_num)).eventually_ge_atTop (8000000 : ℝ)),
    hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4000 by norm_num)).eventually_ge_atTop (8 * KJ ^ 2 + 1))]
    with x hx1000 hSm hTII h4gap hK2A hNgap hlog_rpow hCbig
  dsimp only
  set A := ⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊
  set B := ⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊
  set K₀ := ⌊(x : ℝ) ^ (1 / 6400 : ℝ)⌋₊
  intro α β hα hβ
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith only [hx1]
  have h2x1 : (1 : ℝ) < 2 * (x : ℝ) := by linarith only [hx1]
  have h2x0 : (0 : ℝ) < 2 * (x : ℝ) := by linarith only [hx0]
  have hlog2x : 0 < Real.log (2 * (x : ℝ)) := Real.log_pos h2x1
  have hA_le : (A : ℝ) ≤ (2 * (x : ℝ)) ^ (97 / 100 : ℝ) := Nat.floor_le (by positivity)
  have hB_le : (B : ℝ) ≤ (2 * (x : ℝ)) ^ (24 / 100 : ℝ) := Nat.floor_le (by positivity)
  have hK0_le : (K₀ : ℝ) ≤ (x : ℝ) ^ (1 / 6400 : ℝ) := Nat.floor_le (by positivity)
  have hK2A_le : ((K₀ ^ 2 * A : ℕ) : ℝ) ≤ (2 * (x : ℝ)) ^ (98 / 100 : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    have hk2 : (K₀ : ℝ) ^ 2 ≤ (x : ℝ) ^ (1 / 3200 : ℝ) := by
      calc (K₀ : ℝ) ^ 2 ≤ ((x : ℝ) ^ (1 / 6400 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK0_le 2
        _ = (x : ℝ) ^ (1 / 3200 : ℝ) := by
            rw [← Real.rpow_natCast ((x : ℝ) ^ (1 / 6400 : ℝ)) 2, ← Real.rpow_mul hx0.le]; norm_num
    have hstep : (x : ℝ) ^ (1 / 3200 : ℝ) ≤ (2 * (x : ℝ)) ^ (1 / 100 : ℝ) := by
      calc (x : ℝ) ^ (1 / 3200 : ℝ) ≤ (x : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ ≤ (2 * (x : ℝ)) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow hx0.le (by linarith only [hx0]) (by norm_num)
    calc (K₀ : ℝ) ^ 2 * (A : ℝ) ≤ (2 * (x : ℝ)) ^ (1 / 100 : ℝ) * (2 * (x : ℝ)) ^ (97 / 100 : ℝ) :=
          mul_le_mul (hk2.trans hstep) hA_le (Nat.cast_nonneg _) (by positivity)
      _ = (2 * (x : ℝ)) ^ (98 / 100 : ℝ) := by rw [← Real.rpow_add h2x0]; norm_num
  have hB_le_sm : (B : ℝ) ≤ (x : ℝ) ^ (1 - 1 / 3200 : ℝ) := by
    calc (B : ℝ) ≤ (2 * (x : ℝ)) ^ (24 / 100 : ℝ) := hB_le
      _ ≤ ((x : ℝ) ^ (2 : ℝ)) ^ (24 / 100 : ℝ) := by
          apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
          rw [show (x : ℝ) ^ (2 : ℝ) = (x : ℝ) * (x : ℝ) by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]]
          have hx10 : (10 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 10 ≤ x by omega)
          nlinarith only [hx10]
      _ = (x : ℝ) ^ (48 / 100 : ℝ) := by rw [← Real.rpow_mul hx0.le]; norm_num
      _ ≤ (x : ℝ) ^ (1 - 1 / 3200 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hdiv_pow_J : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ 4 * (x : ℝ) →
      (u.divisors.card : ℝ) ^ J ≤ KJ * (x : ℝ) ^ (1 / 200000 : ℝ) := by
    intro u hu0 hu_le
    have h1 : (u.divisors.card : ℝ) ≤ KdivJ * (u : ℝ) ^ εJ := hDivJ u hu0
    have h2 : ((u.divisors.card : ℝ) ^ J) ≤ KdivJ ^ J * (u : ℝ) ^ ((J : ℝ) * εJ) := by
      calc (u.divisors.card : ℝ) ^ J ≤ (KdivJ * (u : ℝ) ^ εJ) ^ J :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h1 J
        _ = KdivJ ^ J * ((u : ℝ) ^ εJ) ^ J := mul_pow _ _ _
        _ = KdivJ ^ J * (u : ℝ) ^ ((J : ℝ) * εJ) := by
            rw [← Real.rpow_natCast ((u : ℝ) ^ εJ) J, ← Real.rpow_mul (Nat.cast_nonneg u), mul_comm εJ]
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu0
    have h3 : (u : ℝ) ^ ((J : ℝ) * εJ) ≤ (4 * (x : ℝ)) ^ (1 / 200000 : ℝ) := by
      have hexp : (J : ℝ) * εJ ≤ 1 / 200000 := by
        dsimp [εJ]
        have hpos : (0 : ℝ) < 200000 * ((J : ℝ) + 1) := by positivity
        rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 200000)]
        nlinarith only [Nat.cast_nonneg (α := ℝ) J]
      calc (u : ℝ) ^ ((J : ℝ) * εJ) ≤ (u : ℝ) ^ (1 / 200000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hu1 hexp
        _ ≤ (4 * (x : ℝ)) ^ (1 / 200000 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg u) hu_le (by norm_num)
    calc (u.divisors.card : ℝ) ^ J ≤ KdivJ ^ J * (4 * (x : ℝ)) ^ (1 / 200000 : ℝ) :=
          h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = KJ * (x : ℝ) ^ (1 / 200000 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hx0.le]; dsimp [KJ]; ring
  set Scale : ℝ := KJ * (x : ℝ) ^ (1 / 200000 : ℝ)
  have hScale_pos : 0 < Scale := by dsimp [Scale]; positivity
  set L1 := Nat.log 2 (K₀ ^ 2 * A) + 1
  set L2 := Nat.log 2 B + 1
  have hper_k : ∀ k ∈ Finset.Icc 1 K₀,
      |∑ m ∈ Finset.Icc 1 A, ∑ n ∈ (Finset.Icc 1 B).filter (fun n => sqPart n = k),
          α m * β n * hybridClassError q₀ r₀ fixedWindow (x : ℝ) (m * n)| ≤
        Scale ^ 2 * (1 + (L1 : ℝ) * (L2 : ℝ)) * (x : ℝ) ^ (1 - 1 / 1600 : ℝ) := by
    intro k hk
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hk_le : k ≤ K₀ := (Finset.mem_Icc.mp hk).2
    set Fk := (Finset.Icc 1 B).filter (fun n => sqPart n = k)
    set Sk := (Finset.Icc 1 A).image (fun m => k ^ 2 * m)
    set Tk := Fk.image sqfreePart
    let a_k (u : ℕ) : ℂ := ((α (u / k ^ 2) / Scale : ℝ) : ℂ)
    let b_k (r : ℕ) : ℂ := ((β (k ^ 2 * r) / Scale : ℝ) : ℂ)
    have hRewrite :
        (∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Fk,
          α m * β n * hybridClassError q₀ r₀ fixedWindow (x : ℝ) (m * n)) =
        Scale ^ 2 * (∑ u ∈ Sk, ∑ r ∈ Tk,
          a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)).re := by
      have hinj1 : Set.InjOn (fun m => k ^ 2 * m) (Finset.Icc 1 A : Set ℕ) := by
        intro m₁ _ m₂ _ hEq; exact Nat.eq_of_mul_eq_mul_left (pow_pos hk_pos 2) hEq
      have hinj2 : Set.InjOn sqfreePart (Fk : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ hEq
        have h1ne : n₁ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1; omega
        have h2ne : n₂ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1; omega
        rw [← sqPart_sq_mul_sqfreePart h1ne, ← sqPart_sq_mul_sqfreePart h2ne,
          (Finset.mem_filter.mp hn₁).2, (Finset.mem_filter.mp hn₂).2, hEq]
      rw [Complex.re_sum, Finset.mul_sum, Finset.sum_image hinj1]
      apply Finset.sum_congr rfl; intro m _
      rw [Complex.re_sum, Finset.mul_sum, Finset.sum_image hinj2]
      apply Finset.sum_congr rfl; intro n hn
      have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
      have hkn : k ^ 2 * sqfreePart n = n := by
        have := sqPart_sq_mul_sqfreePart hn_ne
        rwa [(Finset.mem_filter.mp hn).2] at this
      have hprod_eq : k ^ 2 * m * sqfreePart n = m * n := by
        calc k ^ 2 * m * sqfreePart n = m * (k ^ 2 * sqfreePart n) := by ring
          _ = m * n := by rw [hkn]
      dsimp only [a_k, b_k]
      rw [Nat.mul_div_cancel_left m (pow_pos hk_pos 2), hkn, hprod_eq,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      field_simp [hScale_pos.ne']
    have ha_norm : ∀ u ∈ Sk, ‖a_k u‖ ≤ 1 := by
      intro u hu
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
      have hm1 : 0 < m := (Finset.mem_Icc.mp hm).1
      have hm_le : (m : ℝ) ≤ 4 * (x : ℝ) := (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (hA_le.trans (by
        calc (2 * (x : ℝ)) ^ (97 / 100 : ℝ) ≤ (2 * (x : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2x1.le (by norm_num)
          _ = 2 * (x : ℝ) := Real.rpow_one _
          _ ≤ 4 * (x : ℝ) := by linarith only [hx0]))
      dsimp only [a_k]
      rw [Nat.mul_div_cancel_left m (pow_pos hk_pos 2), Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos hScale_pos, div_le_one hScale_pos]
      exact (hα m).trans (hdiv_pow_J m hm1 hm_le)
    have hb_norm : ∀ r ∈ Tk, ‖b_k r‖ ≤ 1 := by
      intro r hr
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
      have hn1 : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hn_le : (n : ℝ) ≤ 4 * (x : ℝ) := (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).trans
        (hB_le_sm.trans (by
          calc (x : ℝ) ^ (1 - 1 / 3200 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
            _ = (x : ℝ) := Real.rpow_one _
            _ ≤ 4 * (x : ℝ) := by linarith only [hx0]))
      have hkn : k ^ 2 * sqfreePart n = n := by
        have := sqPart_sq_mul_sqfreePart (by omega : n ≠ 0)
        rwa [(Finset.mem_filter.mp hn).2] at this
      dsimp only [b_k]
      rw [hkn, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hScale_pos, div_le_one hScale_pos]
      exact (hβ n).trans (hdiv_pow_J n hn1 hn_le)
    have hSk_le : ∀ u ∈ Sk, 1 ≤ u ∧ u ≤ K₀ ^ 2 * A := by
      intro u hu
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨Nat.mul_pos (pow_pos hk_pos 2) (Finset.mem_Icc.mp hm).1,
        Nat.mul_le_mul (Nat.pow_le_pow_left hk_le 2) (Finset.mem_Icc.mp hm).2⟩
    have hTk_prop : ∀ r ∈ Tk, Squarefree r ∧ 1 ≤ r ∧ r ≤ B := by
      intro r hr
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
      have hn1 : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hle : sqfreePart n ≤ n := by
        have heq := sqPart_sq_mul_sqfreePart (by omega : n ≠ 0)
        have h1 : 1 ≤ sqPart n ^ 2 := one_le_pow₀ (sqPart_pos n)
        nlinarith only [heq, h1]
      exact ⟨sqfreePart_squarefree n, sqfreePart_pos n, hle.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2⟩
    -- Split Sk into `u = 1` and `2 ≤ u`
    set Sk1 := Sk.filter (· = 1)
    set Sk2 := Sk.filter (2 ≤ ·)
    have hSk_split :
        (∑ u ∈ Sk, ∑ r ∈ Tk, a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)) =
        (∑ u ∈ Sk1, ∑ r ∈ Tk, a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)) +
        ∑ i ∈ Finset.range L1, ∑ j ∈ Finset.range L2,
          ∑ u ∈ Sk2.filter (fun u => Nat.log 2 (u - 1) = i),
            ∑ r ∈ Tk.filter (fun r => Nat.log 2 r = j),
              a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ) := by
      have hpart1 : (∑ u ∈ Sk, ∑ r ∈ Tk, a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)) =
          (∑ u ∈ Sk1, ∑ r ∈ Tk, a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)) +
          (∑ u ∈ Sk2, ∑ r ∈ Tk, a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)) := by
        have hd : Disjoint Sk1 Sk2 := Finset.disjoint_left.mpr fun u h1 h2 => by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hun : Sk1 ∪ Sk2 = Sk := by
          ext u; simp only [Finset.mem_union, Sk1, Sk2, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hu
            have := (hSk_le u hu).1
            by_cases h1 : u = 1
            · exact Or.inl ⟨hu, h1⟩
            · exact Or.inr ⟨hu, by omega⟩
        rw [← Finset.sum_union hd, hun]
      rw [hpart1]; congr 1
      have hmaps1 : ∀ u ∈ Sk2, Nat.log 2 (u - 1) ∈ Finset.range L1 := fun u hu => by
        rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Nat.log_mono_right ((Nat.sub_le u 1).trans (hSk_le u (Finset.mem_filter.mp hu).1).2))
      have hmaps2 : ∀ r ∈ Tk, Nat.log 2 r ∈ Finset.range L2 := fun r hr => by
        rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Nat.log_mono_right (hTk_prop r hr).2.2)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps1]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm, ← Finset.sum_fiberwise_of_maps_to hmaps2]
      apply Finset.sum_congr rfl; intro j _
      exact Finset.sum_comm
    have hnorm1 : ‖∑ u ∈ Sk1, ∑ r ∈ Tk, a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)‖ ≤
        (x : ℝ) ^ (1 - 1 / 1600 : ℝ) := by
      have hcard1 : (Sk1.card : ℝ) ≤ 1 := by
        have hsub : Sk1 ⊆ {1} := fun u hu => Finset.mem_singleton.mpr (Finset.mem_filter.mp hu).2
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      have hcardT : (Tk.card : ℝ) ≤ (B : ℝ) := by
        have hsub : Tk ⊆ Finset.Icc 1 B := fun r hr => Finset.mem_Icc.mpr (hTk_prop r hr).2
        have h1 := Finset.card_le_card hsub; rw [Nat.card_Icc] at h1
        exact_mod_cast h1.trans (by omega)
      have hpt : ∀ u ∈ Sk1, ∀ r ∈ Tk,
          ‖a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)‖ ≤ (x : ℝ) ^ (-(1 : ℝ)) := by
        intro u hu r hr
        have hu1 : u = 1 := (Finset.mem_filter.mp hu).2
        have hr1 : 0 < r := (hTk_prop r hr).2.1
        have hur_le : ((u * r : ℕ) : ℝ) ≤ (x : ℝ) ^ (1 - 1 / 3200 : ℝ) := by
          rw [hu1, one_mul]; exact (Nat.cast_le.mpr (hTk_prop r hr).2.2).trans hB_le_sm
        rw [norm_mul, norm_mul]
        have hne : ‖(hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)‖ =
            |hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r)| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        rw [hne]
        calc ‖a_k u‖ * ‖b_k r‖ * |hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r)|
            ≤ 1 * 1 * (x : ℝ) ^ (-(1 : ℝ)) := by
              gcongr
              · exact ha_norm u (Finset.mem_filter.mp hu).1
              · exact hb_norm r hr
              · exact hSm (u * r) (by rw [hu1, one_mul]; exact hr1) hur_le
          _ = (x : ℝ) ^ (-(1 : ℝ)) := by ring
      calc ‖∑ u ∈ Sk1, ∑ r ∈ Tk, a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)‖
          ≤ ∑ u ∈ Sk1, ∑ r ∈ Tk, ‖a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => norm_sum_le _ _)
        _ ≤ ∑ _u ∈ Sk1, ∑ _r ∈ Tk, (x : ℝ) ^ (-(1 : ℝ)) := Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun r hr => hpt u hu r hr
        _ = (Sk1.card : ℝ) * (Tk.card : ℝ) * (x : ℝ) ^ (-(1 : ℝ)) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (x : ℝ) ^ (1 - 1 / 3200 : ℝ) * (x : ℝ) ^ (-(1 : ℝ)) := by
            gcongr; exact hcardT.trans hB_le_sm
        _ = (x : ℝ) ^ (-(1 / 3200 : ℝ)) := by rw [one_mul, ← Real.rpow_add hx0]; congr 1; norm_num
        _ ≤ (x : ℝ) ^ (1 - 1 / 1600 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hbox : ∀ i ∈ Finset.range L1, ∀ j ∈ Finset.range L2,
        ‖∑ u ∈ Sk2.filter (fun u => Nat.log 2 (u - 1) = i),
          ∑ r ∈ Tk.filter (fun r => Nat.log 2 r = j),
            a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)‖ ≤
          (x : ℝ) ^ (1 - 1 / 1600 : ℝ) := by
      intro i _ j _
      set Si := Sk2.filter (fun u => Nat.log 2 (u - 1) = i)
      set Tj := Tk.filter (fun r => Nat.log 2 r = j)
      by_cases hne : Si.Nonempty ∧ Tj.Nonempty
      · obtain ⟨⟨u₀, hu₀⟩, ⟨r₀', hr₀'⟩⟩ := hne
        let M : ℝ := (2 : ℝ) ^ i
        let N : ℝ := (2 : ℝ) ^ j
        have hM0 : 0 < M := by dsimp [M]; positivity
        have hN0 : 0 < N := by dsimp [N]; positivity
        have hSi_mem : ∀ u ∈ Si, (u : ℝ) ∈ Set.Ioc M (2 * M) := by
          intro u hu
          have hu2 : 2 ≤ u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
          have hlog : Nat.log 2 (u - 1) = i := (Finset.mem_filter.mp hu).2
          have hlo : 2 ^ i ≤ u - 1 := hlog ▸ Nat.pow_log_le_self 2 (by omega)
          have hhi : u - 1 < 2 ^ (i + 1) := hlog ▸ Nat.lt_pow_succ_log_self (by decide) (u - 1)
          have hlo' : 2 ^ i < u := by omega
          have hhi' : u ≤ 2 * 2 ^ i := by rw [pow_succ'] at hhi; omega
          dsimp only [M]
          exact ⟨by exact_mod_cast hlo', by exact_mod_cast hhi'⟩
        have hTj_mem : ∀ r ∈ Tj, Squarefree r ∧ (r : ℝ) ∈ Set.Icc N (2 * N) := by
          intro r hr
          have hrf := hTk_prop r (Finset.mem_filter.mp hr).1
          have hlog : Nat.log 2 r = j := (Finset.mem_filter.mp hr).2
          have hlo : 2 ^ j ≤ r := hlog ▸ Nat.pow_log_le_self 2 (by have := hrf.2.1; omega)
          have hhi : r < 2 ^ (j + 1) := hlog ▸ Nat.lt_pow_succ_log_self (by decide) r
          have hhi' : r ≤ 2 * 2 ^ j := by rw [pow_succ'] at hhi; omega
          dsimp only [N]
          exact ⟨hrf.1, by exact_mod_cast hlo, by exact_mod_cast hhi'⟩
        have hM_le : M ≤ (2 * (x : ℝ)) ^ (98 / 100 : ℝ) := by
          have h1 : M < (u₀ : ℝ) := (hSi_mem u₀ hu₀).1
          have h2 : u₀ ≤ K₀ ^ 2 * A := (hSk_le u₀ (Finset.mem_filter.mp (Finset.mem_filter.mp hu₀).1).1).2
          exact h1.le.trans ((Nat.cast_le.mpr h2).trans hK2A_le)
        have hN_le : N ≤ (2 * (x : ℝ)) ^ (24 / 100 : ℝ) := by
          have h1 : N ≤ (r₀' : ℝ) := (hTj_mem r₀' hr₀').2.1
          have h2 : r₀' ≤ B := (hTk_prop r₀' (Finset.mem_filter.mp hr₀').1).2.2
          exact h1.trans ((Nat.cast_le.mpr h2).trans hB_le)
        by_cases hbig : (x : ℝ) ^ (1 - 1 / 2000 : ℝ) ≤ M * N
        · have hM_le_99 : M ≤ (2 * (x : ℝ)) ^ (1 - (1 / 100 : ℝ)) :=
            hM_le.trans (Real.rpow_le_rpow_of_exponent_le h2x1.le (by norm_num))
          have hN_ge : (2 * (x : ℝ)) ^ (1 / 100 : ℝ) ≤ N := by
            have h1 : (2 * (x : ℝ)) ^ (99 / 100 : ℝ) ≤ (x : ℝ) ^ (1 - 1 / 2000 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) hx0.le]
              calc (2 : ℝ) ^ (99 / 100 : ℝ) * (x : ℝ) ^ (99 / 100 : ℝ)
                  ≤ 2 * (x : ℝ) ^ (99 / 100 : ℝ) := by
                    gcongr; exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
                _ ≤ (x : ℝ) ^ (1 / 200 - 1 / 2000 : ℝ) * (x : ℝ) ^ (99 / 100 : ℝ) := by
                    gcongr; linarith only [hNgap]
                _ = (x : ℝ) ^ (99 / 100 + (1 / 200 - 1 / 2000) : ℝ) := by rw [← Real.rpow_add hx0]; congr 1; ring
                _ ≤ (x : ℝ) ^ (1 - 1 / 2000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
            have h2 : (2 * (x : ℝ)) ^ (1 / 100 : ℝ) * M ≤ M * N := by
              calc (2 * (x : ℝ)) ^ (1 / 100 : ℝ) * M
                  ≤ (2 * (x : ℝ)) ^ (1 / 100 : ℝ) * (2 * (x : ℝ)) ^ (98 / 100 : ℝ) :=
                    mul_le_mul_of_nonneg_left hM_le (by positivity)
                _ = (2 * (x : ℝ)) ^ (99 / 100 : ℝ) := by rw [← Real.rpow_add h2x0]; norm_num
                _ ≤ (x : ℝ) ^ (1 - 1 / 2000 : ℝ) := h1
                _ ≤ M * N := hbig
            exact le_of_mul_le_mul_left (by linarith only [h2] : M * (2 * (x : ℝ)) ^ (1 / 100 : ℝ) ≤ M * N) hM0
          have hNM : N ≤ M := by
            by_contra hlt
            push_neg at hlt
            have hMN_lt : M * N < (2 * (x : ℝ)) ^ (48 / 100 : ℝ) := by
              calc M * N < N * N := mul_lt_mul_of_pos_right hlt hN0
                _ ≤ (2 * (x : ℝ)) ^ (24 / 100 : ℝ) * (2 * (x : ℝ)) ^ (24 / 100 : ℝ) :=
                    mul_le_mul hN_le hN_le hN0.le (by positivity)
                _ = (2 * (x : ℝ)) ^ (48 / 100 : ℝ) := by rw [← Real.rpow_add h2x0]; norm_num
            have h48_le : (2 * (x : ℝ)) ^ (48 / 100 : ℝ) ≤ (x : ℝ) ^ (1 - 1 / 2000 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) hx0.le]
              calc (2 : ℝ) ^ (48 / 100 : ℝ) * (x : ℝ) ^ (48 / 100 : ℝ)
                  ≤ 2 * (x : ℝ) ^ (48 / 100 : ℝ) := by
                    gcongr; exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
                _ ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (48 / 100 : ℝ) := by
                    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
                    have hx4 : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 4 ≤ x by omega)
                    have h2sq : (2 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
                      have h1 : (2 : ℝ) ^ (2 : ℝ) ≤ (x : ℝ) :=
                        (show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num).le.trans hx4
                      calc (2 : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
                            rw [← Real.rpow_mul (by norm_num)]; norm_num
                        _ ≤ (x : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
                    exact h2sq
                _ = (x : ℝ) ^ (98 / 100 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
                _ ≤ (x : ℝ) ^ (1 - 1 / 2000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
            linarith only [hMN_lt, h48_le, hbig]
          have hβu : Real.log N / Real.log (2 * (x : ℝ)) ≤
              (2 - Real.log (M * N) / Real.log (2 * (x : ℝ))) / 3 - 2 * (1 / 100 : ℝ) / 3 := by
            have hβ24 : Real.log N / Real.log (2 * (x : ℝ)) ≤ 24 / 100 := by
              rw [div_le_iff₀ hlog2x]
              have h1 := Real.log_le_log hN0 hN_le
              rw [Real.log_rpow h2x0] at h1; linarith only [h1]
            have hα122 : Real.log (M * N) / Real.log (2 * (x : ℝ)) ≤ 122 / 100 := by
              rw [div_le_iff₀ hlog2x]
              have hMN122 : M * N ≤ (2 * (x : ℝ)) ^ (122 / 100 : ℝ) := by
                calc M * N ≤ (2 * (x : ℝ)) ^ (98 / 100 : ℝ) * (2 * (x : ℝ)) ^ (24 / 100 : ℝ) :=
                      mul_le_mul hM_le hN_le hN0.le (by positivity)
                  _ = (2 * (x : ℝ)) ^ (122 / 100 : ℝ) := by rw [← Real.rpow_add h2x0]; norm_num
              have h1 := Real.log_le_log (mul_pos hM0 hN0) hMN122
              rw [Real.log_rpow h2x0] at h1; linarith only [h1]
            linarith only [hβ24, hα122]
          have ha_tii : ∀ u ∈ Si, ‖a_k u‖ ≤ (u.divisors.card : ℝ) ^ 2 := fun u hu => by
            have hu1 : 1 ≤ u := (hSk_le u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
            have hd1 : (1 : ℝ) ≤ (u.divisors.card : ℝ) := by
              exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd u, by omega⟩⟩)
            exact (ha_norm u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).trans (one_le_pow₀ hd1)
          have hb_tii : ∀ r ∈ Tj, ‖b_k r‖ ≤ 1 := fun r hr => hb_norm r (Finset.mem_filter.mp hr).1
          exact (hTII M N hN_ge hNM hM_le_99 hbig hβu Si Tj hSi_mem hTj_mem a_k b_k ha_tii hb_tii).trans_eq
            (by congr 1; norm_num)
        · push_neg at hbig
          have h4MN_sm : 4 * M * N ≤ (x : ℝ) ^ (1 - 1 / 3200 : ℝ) := by
            calc 4 * M * N ≤ 4 * (x : ℝ) ^ (1 - 1 / 2000 : ℝ) := by linarith only [hbig]
              _ ≤ (x : ℝ) ^ (1 / 2000 - 1 / 3200 : ℝ) * (x : ℝ) ^ (1 - 1 / 2000 : ℝ) :=
                  mul_le_mul_of_nonneg_right h4gap (by positivity)
              _ = (x : ℝ) ^ (1 - 1 / 3200 : ℝ) := by rw [← Real.rpow_add hx0]; congr 1; ring
          have hSi_card : (Si.card : ℝ) ≤ 2 * M := by
            have hsub : Si ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun u hu =>
              Finset.mem_Icc.mpr ⟨(hSk_le u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1,
                Nat.le_floor (hSi_mem u hu).2⟩
            have h1 := Finset.card_le_card hsub; rw [Nat.card_Icc] at h1
            exact (Nat.cast_le.mpr (h1.trans (by omega))).trans (Nat.floor_le (by positivity))
          have hTj_card : (Tj.card : ℝ) ≤ 2 * N := by
            have hsub : Tj ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun r hr =>
              Finset.mem_Icc.mpr ⟨(hTk_prop r (Finset.mem_filter.mp hr).1).2.1,
                Nat.le_floor (hTj_mem r hr).2.2⟩
            have h1 := Finset.card_le_card hsub; rw [Nat.card_Icc] at h1
            exact (Nat.cast_le.mpr (h1.trans (by omega))).trans (Nat.floor_le (by positivity))
          have hpt : ∀ u ∈ Si, ∀ r ∈ Tj,
              ‖a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)‖ ≤ (x : ℝ) ^ (-(1 : ℝ)) := by
            intro u hu r hr
            have hu1 : 0 < u := (hSk_le u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
            have hr1 : 0 < r := (hTk_prop r (Finset.mem_filter.mp hr).1).2.1
            have hur_le : ((u * r : ℕ) : ℝ) ≤ (x : ℝ) ^ (1 - 1 / 3200 : ℝ) := by
              rw [Nat.cast_mul]
              exact (mul_le_mul (hSi_mem u hu).2 (hTj_mem r hr).2.2 (Nat.cast_nonneg _) (by positivity)).trans
                (by linarith only [h4MN_sm])
            calc ‖a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)‖
                = ‖a_k u‖ * ‖b_k r‖ * ‖(hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)‖ := by
                  rw [norm_mul, norm_mul]
              _ = ‖a_k u‖ * ‖b_k r‖ * |hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r)| := by
                  congr 1; rw [Complex.norm_real, Real.norm_eq_abs]
              _ ≤ 1 * 1 * (x : ℝ) ^ (-(1 : ℝ)) := by
                  gcongr
                  · exact ha_norm u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
                  · exact hb_norm r (Finset.mem_filter.mp hr).1
                  · exact hSm (u * r) (Nat.mul_pos hu1 hr1) hur_le
              _ = (x : ℝ) ^ (-(1 : ℝ)) := by ring
          calc ‖∑ u ∈ Si, ∑ r ∈ Tj, a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)‖
              ≤ ∑ u ∈ Si, ∑ r ∈ Tj, ‖a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => norm_sum_le _ _)
            _ ≤ ∑ _u ∈ Si, ∑ _r ∈ Tj, (x : ℝ) ^ (-(1 : ℝ)) := Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun r hr => hpt u hu r hr
            _ = (Si.card : ℝ) * (Tj.card : ℝ) * (x : ℝ) ^ (-(1 : ℝ)) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ (2 * M) * (2 * N) * (x : ℝ) ^ (-(1 : ℝ)) := by gcongr
            _ ≤ (x : ℝ) ^ (1 - 1 / 3200 : ℝ) * (x : ℝ) ^ (-(1 : ℝ)) := by
                apply mul_le_mul_of_nonneg_right (by linarith only [h4MN_sm]) (by positivity)
            _ = (x : ℝ) ^ (-(1 / 3200 : ℝ)) := by rw [← Real.rpow_add hx0]; congr 1; norm_num
            _ ≤ (x : ℝ) ^ (1 - 1 / 1600 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      · rw [not_and_or] at hne
        rcases hne with h1 | h2
        · rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.sum_empty, norm_zero]; positivity
        · simp only [Finset.not_nonempty_iff_eq_empty.mp h2, Finset.sum_empty, Finset.sum_const_zero, norm_zero]; positivity
    rw [hRewrite, abs_mul, abs_of_nonneg (sq_nonneg Scale)]
    have hre_le := Complex.abs_re_le_norm (∑ u ∈ Sk, ∑ r ∈ Tk, a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ))
    rw [hSk_split] at hre_le
    have htot_norm : ‖(∑ u ∈ Sk1, ∑ r ∈ Tk, a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)) +
          ∑ i ∈ Finset.range L1, ∑ j ∈ Finset.range L2,
            ∑ u ∈ Sk2.filter (fun u => Nat.log 2 (u - 1) = i),
              ∑ r ∈ Tk.filter (fun r => Nat.log 2 r = j),
                a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)‖ ≤
        (1 + (L1 : ℝ) * (L2 : ℝ)) * (x : ℝ) ^ (1 - 1 / 1600 : ℝ) := by
      have htri := norm_add_le
        (∑ u ∈ Sk1, ∑ r ∈ Tk, a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ))
        (∑ i ∈ Finset.range L1, ∑ j ∈ Finset.range L2,
          ∑ u ∈ Sk2.filter (fun u => Nat.log 2 (u - 1) = i),
            ∑ r ∈ Tk.filter (fun r => Nat.log 2 r = j),
              a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ))
      have hsum_ij : ‖∑ i ∈ Finset.range L1, ∑ j ∈ Finset.range L2,
            ∑ u ∈ Sk2.filter (fun u => Nat.log 2 (u - 1) = i),
              ∑ r ∈ Tk.filter (fun r => Nat.log 2 r = j),
                a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)‖ ≤
          (L1 : ℝ) * (L2 : ℝ) * (x : ℝ) ^ (1 - 1 / 1600 : ℝ) := by
        calc _ ≤ ∑ i ∈ Finset.range L1, ∑ j ∈ Finset.range L2,
                ‖∑ u ∈ Sk2.filter (fun u => Nat.log 2 (u - 1) = i),
                  ∑ r ∈ Tk.filter (fun r => Nat.log 2 r = j),
                    a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
          _ ≤ ∑ _i ∈ Finset.range L1, ∑ _j ∈ Finset.range L2, (x : ℝ) ^ (1 - 1 / 1600 : ℝ) :=
              Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hbox i hi j hj
          _ = (L1 : ℝ) * (L2 : ℝ) * (x : ℝ) ^ (1 - 1 / 1600 : ℝ) := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      linarith only [htri, hnorm1, hsum_ij]
    calc Scale ^ 2 * |(∑ u ∈ Sk, ∑ r ∈ Tk, a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)).re|
        = Scale ^ 2 * |((∑ u ∈ Sk1, ∑ r ∈ Tk, a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)) +
            ∑ i ∈ Finset.range L1, ∑ j ∈ Finset.range L2,
              ∑ u ∈ Sk2.filter (fun u => Nat.log 2 (u - 1) = i),
                ∑ r ∈ Tk.filter (fun r => Nat.log 2 r = j),
                  a_k u * b_k r * (hybridClassError q₀ r₀ fixedWindow (x : ℝ) (u * r) : ℂ)).re| := by
          rw [hSk_split]
      _ ≤ Scale ^ 2 * ((1 + (L1 : ℝ) * (L2 : ℝ)) * (x : ℝ) ^ (1 - 1 / 1600 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hre_le.trans htot_norm) (sq_nonneg Scale)
      _ = Scale ^ 2 * (1 + (L1 : ℝ) * (L2 : ℝ)) * (x : ℝ) ^ (1 - 1 / 1600 : ℝ) := by ring
  -- Bound `L1, L2` by `x ^ (1 / 200000)` and sum over `k ∈ Icc 1 K₀`
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); norm_num at h1; exact h1
  have hL_bound : ∀ N : ℕ, (N : ℝ) ≤ 2 * (x : ℝ) → ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ (x : ℝ) ^ (1 / 200000 : ℝ) := by
    intro N hN_le
    have hlogN : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (2 * (x : ℝ)) := by
      by_cases hN0 : N = 0
      · subst hN0; simp [hlog2x.le]
      · have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ 2 * (x : ℝ) := by
          simpa using (Nat.cast_le (α := ℝ).mpr (Nat.pow_log_le_self 2 hN0)).trans hN_le
        have h1 := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at h1
        nlinarith only [h1, hlog2_ge, Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
    have h1 : Real.log ((2 * (x : ℝ)) ^ (1 / 400000 : ℝ)) ≤ (2 * (x : ℝ)) ^ (1 / 400000 : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    rw [Real.log_rpow h2x0] at h1
    have h2 : (2 * (x : ℝ)) ^ (1 / 400000 : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 400000 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hx0.le]
      have : (2 : ℝ) ^ (1 / 400000 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
      gcongr
    have hge1 : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 400000 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have h3 : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 8000000 * (x : ℝ) ^ (1 / 400000 : ℝ) := by
      push_cast; linarith only [hlogN, h1, h2, hge1]
    calc ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 8000000 * (x : ℝ) ^ (1 / 400000 : ℝ) := h3
      _ ≤ (x : ℝ) ^ (1 / 400000 : ℝ) * (x : ℝ) ^ (1 / 400000 : ℝ) :=
          mul_le_mul_of_nonneg_right hlog_rpow (by positivity)
      _ = (x : ℝ) ^ (1 / 200000 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  have hL1_le : (L1 : ℝ) ≤ (x : ℝ) ^ (1 / 200000 : ℝ) :=
    hL_bound (K₀ ^ 2 * A) (hK2A_le.trans ((Real.rpow_le_rpow_of_exponent_le h2x1.le (by norm_num)).trans_eq (Real.rpow_one _)))
  have hL2_le : (L2 : ℝ) ≤ (x : ℝ) ^ (1 / 200000 : ℝ) :=
    hL_bound B (hB_le.trans ((Real.rpow_le_rpow_of_exponent_le h2x1.le (by norm_num)).trans_eq (Real.rpow_one _)))
  have h1L1L2 : 1 + (L1 : ℝ) * (L2 : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 100000 : ℝ) := by
    have hprod : (L1 : ℝ) * (L2 : ℝ) ≤ (x : ℝ) ^ (1 / 100000 : ℝ) := by
      calc (L1 : ℝ) * (L2 : ℝ) ≤ (x : ℝ) ^ (1 / 200000 : ℝ) * (x : ℝ) ^ (1 / 200000 : ℝ) :=
            mul_le_mul hL1_le hL2_le (Nat.cast_nonneg _) (by positivity)
        _ = (x : ℝ) ^ (1 / 100000 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    have hge1 : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 100000 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    linarith only [hprod, hge1]
  have hcardK : ((Finset.Icc 1 K₀).card : ℝ) ≤ (x : ℝ) ^ (1 / 6400 : ℝ) := by
    rw [Nat.card_Icc]; exact (Nat.cast_le.mpr (by omega : K₀ + 1 - 1 ≤ K₀)).trans hK0_le
  calc |∑ k ∈ Finset.Icc 1 K₀, ∑ m ∈ Finset.Icc 1 A,
          ∑ n ∈ (Finset.Icc 1 B).filter (fun n => sqPart n = k),
            α m * β n * hybridClassError q₀ r₀ fixedWindow (x : ℝ) (m * n)|
      ≤ ∑ k ∈ Finset.Icc 1 K₀, |∑ m ∈ Finset.Icc 1 A,
          ∑ n ∈ (Finset.Icc 1 B).filter (fun n => sqPart n = k),
            α m * β n * hybridClassError q₀ r₀ fixedWindow (x : ℝ) (m * n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 K₀, (Scale ^ 2 * (1 + (L1 : ℝ) * (L2 : ℝ)) * (x : ℝ) ^ (1 - 1 / 1600 : ℝ)) :=
        Finset.sum_le_sum hper_k
    _ = ((Finset.Icc 1 K₀).card : ℝ) * (Scale ^ 2 * (1 + (L1 : ℝ) * (L2 : ℝ)) * (x : ℝ) ^ (1 - 1 / 1600 : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (x : ℝ) ^ (1 / 6400 : ℝ) * ((KJ * (x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * (2 * (x : ℝ) ^ (1 / 100000 : ℝ)) * (x : ℝ) ^ (1 - 1 / 1600 : ℝ)) := by
        gcongr
    _ = (2 * KJ ^ 2) * ((x : ℝ) ^ (1 / 6400 : ℝ) * (((x : ℝ) ^ (1 / 200000 : ℝ)) ^ 2 * (x : ℝ) ^ (1 / 100000 : ℝ)) * (x : ℝ) ^ (1 - 1 / 1600 : ℝ)) := by
        ring
    _ = (2 * KJ ^ 2) * (x : ℝ) ^ (1 - 1 / 1600 + 1 / 6400 + 2 / 100000 : ℝ) := by
        congr 1
        rw [sq, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
        congr 1; norm_num
    _ ≤ (2 * KJ ^ 2) * (x : ℝ) ^ (1 - 1 / 20000 - 1 / 4000 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by positivity)
    _ = (8 * KJ ^ 2) * (x : ℝ) ^ (-(1 / 4000 : ℝ)) * ((x : ℝ) ^ (1 - 1 / 20000 : ℝ) / 4) := by
        have hxp : (x : ℝ) ^ (-(1 / 4000 : ℝ)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) = (x : ℝ) ^ (1 - 1 / 20000 - 1 / 4000 : ℝ) := by
          rw [← Real.rpow_add hx0]; congr 1; norm_num
        linear_combination -(2 * KJ ^ 2) * hxp
    _ ≤ 1 * ((x : ℝ) ^ (1 - 1 / 20000 : ℝ) / 4) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_one (by positivity)]
        linarith only [hCbig]
    _ = (x : ℝ) ^ (1 - 1 / 20000 : ℝ) / 4 := one_mul _

/-- Full well-factorable bilinear remainder bound for `evenError`:
    any `RealBilinearExpansion` on `(0, A * B]` with `A = ⌊(2x)^(97/100)⌋₊`, `B = ⌊(2x)^(24/100)⌋₊`
    satisfies `|∑ d ∈ Ioc 0 (A * B), c d * evenError x d| ≤ cost * x ^ (1 - 1 / 20000)`. -/
lemma even_bilinear_remainder_bound (J : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      let A := ⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊
      let B := ⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊
      ∀ (c : ℕ → ℝ) (cost : ℝ), 0 ≤ cost →
        Dyadic2k.RI.RealBilinearExpansion (Finset.Ioc 0 (A * B)) c A B J cost →
        |∑ d ∈ Finset.Ioc 0 (A * B), c d * evenError (x : ℝ) d| ≤
          cost * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by
  filter_upwards [
    class_bilinear_sqtail_bound (q₀ := 1) (r₀ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) J,
    class_bilinear_sqhead_bound (q₀ := 1) (r₀ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) J,
    class_bilinear_sqtail_bound (q₀ := 2) (r₀ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) J,
    class_bilinear_sqhead_bound (q₀ := 2) (r₀ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) J,
    eventually_ge_atTop (1000 : ℕ)]
    with x hT1 hH1 hT2 hH2 hx1000
  dsimp only at hT1 hH1 hT2 hH2 ⊢
  set A := ⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊
  set B := ⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊
  set K₀ := ⌊(x : ℝ) ^ (1 / 6400 : ℝ)⌋₊
  intro c cost hcost hexp
  obtain ⟨Nbox, w, α, β, hw, hsize, hsupp, heq⟩ := hexp
  have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hK0_le_B : K₀ ≤ B := by
    apply Nat.floor_mono
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
    calc (x : ℝ) ^ (1 / 6400 : ℝ) ≤ (x : ℝ) ^ (24 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ ≤ (2 * (x : ℝ)) ^ (24 / 100 : ℝ) := Real.rpow_le_rpow hx0.le (by linarith only [hx0]) (by norm_num)
  have hbox_swap : ∀ i : Fin Nbox,
      ∑ d ∈ Finset.Ioc 0 (A * B), (∑ m ∈ d.divisors, α i m * β i (d / m)) * evenError (x : ℝ) d =
      ∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B, α i m * β i n * evenError (x : ℝ) (m * n) := by
    intro i
    have hstep1 : ∑ d ∈ Finset.Ioc 0 (A * B), (∑ m ∈ d.divisors, α i m * β i (d / m)) * evenError (x : ℝ) d =
        ∑ d ∈ Finset.Ioc 0 (A * B), ∑ m ∈ Finset.Icc 1 A,
          if m ∣ d ∧ d / m ≤ B then α i m * β i (d / m) * evenError (x : ℝ) d else 0 := by
      apply Finset.sum_congr rfl; intro d hd
      rw [Finset.sum_mul]
      have hd0 : d ≠ 0 := by have := (Finset.mem_Ioc.mp hd).1; omega
      have h1 : ∑ m ∈ d.divisors, α i m * β i (d / m) * evenError (x : ℝ) d =
          ∑ m ∈ (Finset.Icc 1 A).filter (fun m => m ∣ d ∧ d / m ≤ B),
            α i m * β i (d / m) * evenError (x : ℝ) d := by
        have hsub : (Finset.Icc 1 A).filter (fun m => m ∣ d ∧ d / m ≤ B) ⊆ d.divisors := by
          intro m hm; exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hm).2.1, hd0⟩
        symm; apply Finset.sum_subset hsub
        intro m hm hnot
        have hmd := (Nat.mem_divisors.mp hm).1
        have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hmd (Nat.pos_of_ne_zero hd0)
        by_cases hmA : m ≤ A
        · have hgtB : B < d / m := by
            by_contra hle; push_neg at hle
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmA⟩, hmd, hle⟩)
          rw [(hsupp i (d / m)).2 hgtB, mul_zero, zero_mul]
        · push_neg at hmA
          rw [(hsupp i m).1 hmA, zero_mul, zero_mul]
      rw [h1, Finset.sum_filter]
    rw [hstep1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m hm
    have hm1 : 0 < m := (Finset.mem_Icc.mp hm).1
    have hmA : m ≤ A := (Finset.mem_Icc.mp hm).2
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij (fun n _ => m * n) ?_ ?_ ?_ ?_).symm
    · intro n hn
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hnB := (Finset.mem_Icc.mp hn).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hm1 hn1, Nat.mul_le_mul hmA hnB⟩,
        dvd_mul_right m n, by rwa [Nat.mul_div_cancel_left n hm1]⟩
    · intro n₁ _ n₂ _ hEq; exact Nat.eq_of_mul_eq_mul_left hm1 hEq
    · intro d hd
      obtain ⟨hdI, hmd, hqB⟩ := Finset.mem_filter.mp hd
      have hdpos : 0 < d := (Finset.mem_Ioc.mp hdI).1
      have hqpos : 0 < d / m := Nat.div_pos (Nat.le_of_dvd hdpos hmd) hm1
      exact ⟨d / m, Finset.mem_Icc.mpr ⟨hqpos, hqB⟩, Nat.mul_div_cancel' hmd⟩
    · intro n _; rw [Nat.mul_div_cancel_left n hm1]
  have hsingle : ∀ i : Fin Nbox,
      |∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B, α i m * β i n * evenError (x : ℝ) (m * n)| ≤
        (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by
    intro i
    have hsplit_err : ∀ (q₀ r₀ : ℕ) (f : ℕ → ℝ),
        (∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B, α i m * β i n * f (m * n)) =
        (∑ k ∈ Finset.Icc 1 K₀, ∑ m ∈ Finset.Icc 1 A,
          ∑ n ∈ (Finset.Icc 1 B).filter (fun n => sqPart n = k), α i m * β i n * f (m * n)) +
        (∑ k ∈ Finset.Ioc K₀ B, ∑ m ∈ Finset.Icc 1 A,
          ∑ n ∈ (Finset.Icc 1 B).filter (fun n => sqPart n = k), α i m * β i n * f (m * n)) := by
      intro _ _ f
      have hmaps : ∀ n ∈ Finset.Icc 1 B, sqPart n ∈ Finset.Icc 1 B := fun n hn =>
        Finset.mem_Icc.mpr ⟨sqPart_pos n, (sqPart_le (by have := (Finset.mem_Icc.mp hn).1; omega)).trans (Finset.mem_Icc.mp hn).2⟩
      have hfib : (∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B, α i m * β i n * f (m * n)) =
          ∑ k ∈ Finset.Icc 1 B, ∑ m ∈ Finset.Icc 1 A,
            ∑ n ∈ (Finset.Icc 1 B).filter (fun n => sqPart n = k), α i m * β i n * f (m * n) := by
        rw [Finset.sum_comm]
        rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun n => ∑ m ∈ Finset.Icc 1 A, α i m * β i n * f (m * n))]
        apply Finset.sum_congr rfl; intro k _; exact Finset.sum_comm
      rw [hfib]
      have hd : Disjoint (Finset.Icc 1 K₀) (Finset.Ioc K₀ B) := Finset.disjoint_left.mpr fun k h1 h2 => by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      have hun : Finset.Icc 1 K₀ ∪ Finset.Ioc K₀ B = Finset.Icc 1 B := by
        ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [← Finset.sum_union hd, hun]
    have h1_bd : |∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B,
        α i m * β i n * hybridClassError 1 0 fixedWindow (x : ℝ) (m * n)| ≤
        (x : ℝ) ^ (1 - 1 / 20000 : ℝ) / 2 := by
      rw [hsplit_err 1 0 (hybridClassError 1 0 fixedWindow (x : ℝ))]
      refine (abs_add_le _ _).trans ?_
      have ha := hH1 (α i) (β i) (fun m => (hsize i m).1) (fun n => (hsize i n).2)
      have hb : |∑ k ∈ Finset.Ioc K₀ B, ∑ m ∈ Finset.Icc 1 A,
          ∑ n ∈ (Finset.Icc 1 B).filter (fun n => sqPart n = k),
            α i m * β i n * hybridClassError 1 0 fixedWindow (x : ℝ) (m * n)| ≤
          (x : ℝ) ^ (1 - 1 / 20000 : ℝ) / 4 :=
        ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))).trans
          (hT1 (α i) (β i) (fun m => (hsize i m).1) (fun n => (hsize i n).2))
      linarith only [ha, hb]
    have h2_bd : |∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B,
        α i m * β i n * hybridClassError 2 1 fixedWindow (x : ℝ) (m * n)| ≤
        (x : ℝ) ^ (1 - 1 / 20000 : ℝ) / 2 := by
      rw [hsplit_err 2 1 (hybridClassError 2 1 fixedWindow (x : ℝ))]
      refine (abs_add_le _ _).trans ?_
      have ha := hH2 (α i) (β i) (fun m => (hsize i m).1) (fun n => (hsize i n).2)
      have hb : |∑ k ∈ Finset.Ioc K₀ B, ∑ m ∈ Finset.Icc 1 A,
          ∑ n ∈ (Finset.Icc 1 B).filter (fun n => sqPart n = k),
            α i m * β i n * hybridClassError 2 1 fixedWindow (x : ℝ) (m * n)| ≤
          (x : ℝ) ^ (1 - 1 / 20000 : ℝ) / 4 :=
        ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))).trans
          (hT2 (α i) (β i) (fun m => (hsize i m).1) (fun n => (hsize i n).2))
      linarith only [ha, hb]
    have hsub_eq :
        (∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B, α i m * β i n * evenError (x : ℝ) (m * n)) =
        (∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B, α i m * β i n * hybridClassError 1 0 fixedWindow (x : ℝ) (m * n)) -
        (∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B, α i m * β i n * hybridClassError 2 1 fixedWindow (x : ℝ) (m * n)) := by
      simp only [evenError, mul_sub, Finset.sum_sub_distrib]
    rw [hsub_eq]
    refine (abs_sub _ _).trans ?_
    linarith only [h1_bd, h2_bd]
  have hmain_eq : (∑ d ∈ Finset.Ioc 0 (A * B), c d * evenError (x : ℝ) d) =
      ∑ i : Fin Nbox, w i * (∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B, α i m * β i n * evenError (x : ℝ) (m * n)) := by
    calc ∑ d ∈ Finset.Ioc 0 (A * B), c d * evenError (x : ℝ) d
        = ∑ d ∈ Finset.Ioc 0 (A * B), (∑ i : Fin Nbox, w i * ∑ m ∈ d.divisors, α i m * β i (d / m)) * evenError (x : ℝ) d :=
          Finset.sum_congr rfl fun d hd => by rw [heq d hd]
      _ = ∑ d ∈ Finset.Ioc 0 (A * B), ∑ i : Fin Nbox, w i * ((∑ m ∈ d.divisors, α i m * β i (d / m)) * evenError (x : ℝ) d) :=
          Finset.sum_congr rfl fun d _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      _ = ∑ i : Fin Nbox, w i * (∑ d ∈ Finset.Ioc 0 (A * B), (∑ m ∈ d.divisors, α i m * β i (d / m)) * evenError (x : ℝ) d) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin Nbox, w i * (∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B, α i m * β i n * evenError (x : ℝ) (m * n)) :=
          Finset.sum_congr rfl fun i _ => by rw [hbox_swap i]
  rw [hmain_eq]
  calc |∑ i : Fin Nbox, w i * (∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B, α i m * β i n * evenError (x : ℝ) (m * n))|
      ≤ ∑ i : Fin Nbox, |w i * (∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B, α i m * β i n * evenError (x : ℝ) (m * n))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin Nbox, |w i| * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsingle i) (abs_nonneg _)
    _ = (∑ i : Fin Nbox, |w i|) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := (Finset.sum_mul _ _ _).symm
    _ ≤ cost * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := mul_le_mul_of_nonneg_right hw (by positivity)


end EvenAnalytic

end

end Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux
