import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIIPhys
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIIBox
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIISmoothMajor
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalMajorArcAP

/-!
# Uncoupled Bilinear Type II Master Engine

Assembles the Fourier discrepancy decomposition (`DecimalTypeIIBounds1`),
`u10` and fixed smooth major-arc AP bounds (`DecimalMajorArcAP`),
medium smooth major-arc tail bounds (`DecimalTypeIISmoothMajor`),
non-smooth major-arc decay (`DecimalTypeIISimulApproxCore`),
minor-arc rectangle bounds (`DecimalTypeIIBox`), and
physical-space short-interval/tail bounds (`DecimalTypeIIPhys`)
into one uniform master theorem `typeII_uncoupled_siftSet_le` handling
BOTH `[X^(36005/100000), X^(42495/100000)]` AND `[X^(57505/100000), X^(63991/100000)]`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Finset

section BilinearPieces

/-- Helper: product of two `z`-rough numbers is `z`-rough. -/
lemma isRough_mul {z a b : ℕ} (ha : isRough z a) (hb : isRough z b) : isRough z (a * b) := by
  intro p hp hdvd
  rcases hp.dvd_mul.mp hdvd with h | h
  · exact ha p hp h
  · exact hb p hp h

/-- Helper: if `10^k ≤ d * L` and `1 ≤ d`, then `(siftSet (10^k) d L).erase 1 = ∅`. -/
lemma siftSet_erase_one_eq_empty_of_ge {Y d L : ℕ} (_hd : 1 ≤ d) (hge : Y ≤ d * L) :
    (siftSet Y d L).erase 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  rcases Finset.mem_erase.mp hn with ⟨hne1, hmem⟩
  rcases mem_siftSet.mp hmem with ⟨hn1, _, hdn, hr⟩
  have hn2 : 2 ≤ n := by omega
  have hmin : L ≤ n.minFac := (isRough_iff_le_minFac hn2).mp hr
  have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
  have hLn : L ≤ n := hmin.trans hle
  have hmul : d * L ≤ d * n := Nat.mul_le_mul_left d hLn
  omega

/-- Helper: `u10` piece for the full `(siftSet (10^k) (u*v) L).erase 1` sum. -/
lemma typeII_u10_full_le {a₀ k z L : ℕ} (ha₀ : a₀ < 10)
    {ε_u C_w C_UV : ℝ} (hε : 0 < ε_u) (hCw : 1 ≤ C_w)
    (hz11 : 11 ≤ z) (hL_big : 11 * (k : ℝ) / ε_u ≤ (L : ℝ)) (hzL : z ≤ L)
    (U_set V_set : Finset ℕ) (α_u β_v : ℕ → ℝ)
    (hU : ∀ u ∈ U_set, 1 ≤ u ∧ isRough z u ∧ |α_u u| ≤ C_w)
    (hV : ∀ v ∈ V_set, 1 ≤ v ∧ isRough z v ∧ |β_v v| ≤ C_w)
    (hUV : (∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ C_UV)
    (hu10 : ∀ d : ℕ, 1 ≤ d → d < 10 ^ k → Nat.Coprime d 10 →
      |∑ n ∈ siftSet (10 ^ k) d L, u10 a₀ (d * n)| ≤
        10 + ε_u * (((10 ^ k : ℕ) : ℝ) / (d : ℝ)) / (k : ℝ)) :
    |∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
        α_u u * β_v v * u10 a₀ (u * v * n)| ≤
      2 * C_w ^ 2 * C_UV * ε_u * (((10 ^ k : ℕ) : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) ∨ k = 0 := by
    by_cases hk0 : k = 0
    · right; exact hk0
    · left; exact_mod_cast Nat.pos_of_ne_zero hk0
  have hper_uv : ∀ u ∈ U_set, ∀ v ∈ V_set,
      |∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, α_u u * β_v v * u10 a₀ (u * v * n)| ≤
        (2 * C_w ^ 2 * ε_u * (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) * ((1 : ℝ) / (u : ℝ) * ((1 : ℝ) / (v : ℝ))) := by
    intro u hu v hv
    have hu1 := (hU u hu).1; have hv1 := (hV v hv).1
    have hd1 : 1 ≤ u * v := Nat.mul_pos hu1 hv1
    by_cases hge : 10 ^ k ≤ (u * v) * L
    · rw [siftSet_erase_one_eq_empty_of_ge hd1 hge, Finset.sum_empty, abs_zero]
      positivity
    · have hlt : (u * v) * L < 10 ^ k := by omega
      have hL1 : 1 ≤ L := by omega
      have hdlt : u * v < 10 ^ k := lt_of_le_of_lt (Nat.le_mul_of_pos_right (u * v) hL1) hlt
      have hdcop : Nat.Coprime (u * v) 10 :=
        (coprime10_of_isRough hz11 (hU u hu).2.1).mul_left (coprime10_of_isRough hz11 (hV v hv).2.1)
      have hfactor : ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, α_u u * β_v v * u10 a₀ (u * v * n) =
          (α_u u * β_v v) * ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, u10 a₀ (u * v * n) := by
        rw [Finset.mul_sum]
      rw [hfactor, abs_mul]
      have h1mem : 1 ∈ siftSet (10 ^ k) (u * v) L :=
        mem_siftSet.mpr ⟨le_rfl, Nat.one_le_pow k 10 (by norm_num) |> fun h => by omega, by omega, isRough_one L⟩
      have herase : ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, u10 a₀ (u * v * n) =
          (∑ n ∈ siftSet (10 ^ k) (u * v) L, u10 a₀ (u * v * n)) - u10 a₀ (u * v * 1) := by
        have h := Finset.add_sum_erase (siftSet (10 ^ k) (u * v) L) (fun n => u10 a₀ (u * v * n)) h1mem
        linarith
      have hsum_bd : |∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, u10 a₀ (u * v * n)| ≤
          2 * ε_u * (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ) := by
        rw [herase]
        have htri : |(∑ n ∈ siftSet (10 ^ k) (u * v) L, u10 a₀ (u * v * n)) - u10 a₀ (u * v * 1)| ≤
            |∑ n ∈ siftSet (10 ^ k) (u * v) L, u10 a₀ (u * v * n)| + |u10 a₀ (u * v * 1)| := abs_sub _ _
        have h11 : (11 : ℝ) ≤ ε_u * (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ) := by
          rcases hk_pos with hkp | rfl
          · have hL_le_div : (L : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ) := by
              rw [le_div_iff₀ (by exact_mod_cast hd1)]
              have : L * (u * v) ≤ 10 ^ k := by nlinarith
              exact_mod_cast this
            have h1 : 11 * (k : ℝ) ≤ ε_u * (L : ℝ) := by
              have := (div_le_iff₀ hε).mp hL_big; linarith
            rw [le_div_iff₀ hkp]
            exact h1.trans (mul_le_mul_of_nonneg_left hL_le_div hε.le)
          · exfalso; rw [pow_zero] at hlt; nlinarith
        have hu1 := hu10 (u * v) hd1 hdlt hdcop
        have hu2 := abs_u10_le_one ha₀ (u * v * 1)
        have h2e : 2 * ε_u * (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ) =
            ε_u * (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ) +
            ε_u * (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ) := by ring
        linarith
      have habs_ab : |α_u u * β_v v| ≤ C_w ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul (hU u hu).2.2 (hV v hv).2.2 (abs_nonneg _) (by linarith)
      calc |α_u u * β_v v| * |∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, u10 a₀ (u * v * n)|
          ≤ C_w ^ 2 * (2 * ε_u * (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ)) :=
            mul_le_mul habs_ab hsum_bd (abs_nonneg _) (by positivity)
        _ = (2 * C_w ^ 2 * ε_u * (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) * ((1 : ℝ) / (u : ℝ) * ((1 : ℝ) / (v : ℝ))) := by
            rw [Nat.cast_mul]; ring
  calc |∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
          α_u u * β_v v * u10 a₀ (u * v * n)|
      ≤ ∑ u ∈ U_set, |∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
          α_u u * β_v v * u10 a₀ (u * v * n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ U_set, ∑ v ∈ V_set,
          |∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, α_u u * β_v v * u10 a₀ (u * v * n)| :=
        Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ U_set, ∑ v ∈ V_set,
          (2 * C_w ^ 2 * ε_u * (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) * ((1 : ℝ) / (u : ℝ) * ((1 : ℝ) / (v : ℝ))) :=
        Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hper_uv u hu v hv
    _ = (2 * C_w ^ 2 * ε_u * (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) *
          ((∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ))) := by
        simp_rw [← Finset.mul_sum]
        congr 1; rw [Finset.sum_mul]
    _ ≤ (2 * C_w ^ 2 * ε_u * (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) * C_UV :=
        mul_le_mul_of_nonneg_left hUV (by positivity)
    _ = 2 * C_w ^ 2 * C_UV * ε_u * (((10 ^ k : ℕ) : ℝ) / (k : ℝ)) := by ring

/-- Helper: fixed smooth major-arc piece for the full `(siftSet (10^k) (u*v) L).erase 1` sum,
splitting into bulk `u * v * L * k ≤ 10^k` (`fixed_smooth_major_siftSet_le`) and ratio-`k` strip
(`sum_inv_roughSet_strip_le`). -/
lemma typeII_major_small_full_le {k z L a : ℕ} (hk500 : 500000 ≤ k)
    {ε_m C_w C_UV : ℝ} (hε : 0 < ε_m) (hCw : 1 ≤ C_w)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ))
    (hz11 : 11 ≤ z) (hL_big : (k : ℝ) / ε_m ≤ (L : ℝ)) (hLk : k ≤ L) (hzL : z ≤ L)
    (U_set V_set : Finset ℕ) (α_u β_v : ℕ → ℝ)
    (hU : ∀ u ∈ U_set, k ≤ u ∧ isRough z u ∧ |α_u u| ≤ C_w)
    (hV : ∀ v ∈ V_set, 1 ≤ v ∧ isRough z v ∧ |β_v v| ≤ C_w)
    (hUV : (∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ C_UV)
    (hV_inv : ∑ v ∈ V_set, (1 : ℝ) / (v : ℝ) ≤ C_UV)
    (hfixed : ∀ d : ℕ, 1 ≤ d → d * L * k ≤ 10 ^ k → Nat.Coprime d 10 →
      ‖∑ n ∈ siftSet (10 ^ k) d L, e (-(((a * (d * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
        ε_m * (((10 ^ k : ℕ) : ℝ) / (d : ℝ)) / (k : ℝ)) :
    ‖∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
        ((α_u u * β_v v : ℝ) : ℂ) * e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
      (2 * C_w ^ 2 * C_UV * ε_m +
        C_w ^ 2 * C_UV * 100002 * 200003 * ((Nat.log 2 (2 * k) + 1 : ℕ) : ℝ) / (k : ℝ)) *
        (((10 ^ k : ℕ) : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h10k1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
  have htri : ‖∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
        ((α_u u * β_v v : ℝ) : ℂ) * e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
      ∑ v ∈ V_set, ∑ u ∈ U_set,
        |α_u u * β_v v| * ‖∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
          e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ := by
    rw [Finset.sum_comm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine htri.trans ?_
  have hper_v : ∀ v ∈ V_set,
      ∑ u ∈ U_set, |α_u u * β_v v| *
          ‖∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
        (2 * C_w ^ 2 * ε_m * (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) *
          ((∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * ((1 : ℝ) / (v : ℝ))) +
        (C_w ^ 2 * 100002 * 200003 * ((Nat.log 2 (2 * k) + 1 : ℕ) : ℝ) / (k : ℝ) * (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) *
          ((1 : ℝ) / (v : ℝ)) := by
    intro v hv
    have hv1 := (hV v hv).1
    set U_bulk := U_set.filter (fun u => u * v * L * k ≤ 10 ^ k)
    set U_strip := U_set.filter (fun u => ¬ u * v * L * k ≤ 10 ^ k)
    have hsplit_u : ∑ u ∈ U_set, |α_u u * β_v v| *
          ‖∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ =
        (∑ u ∈ U_bulk, |α_u u * β_v v| *
          ‖∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖) +
        (∑ u ∈ U_strip, |α_u u * β_v v| *
          ‖∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖) :=
      (Finset.sum_filter_add_sum_filter_not U_set _ _).symm
    rw [hsplit_u]
    refine add_le_add ?_ ?_
    · have hbulk_pt : ∀ u ∈ U_bulk,
          |α_u u * β_v v| *
            ‖∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
          (2 * C_w ^ 2 * ε_m * (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) * ((1 : ℝ) / (u : ℝ) * ((1 : ℝ) / (v : ℝ))) := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huU, hle⟩
        have hu1 : 1 ≤ u := by have := (hU u huU).1; omega
        have hd1 : 1 ≤ u * v := Nat.mul_pos hu1 hv1
        have hlt_d : u * v < 10 ^ k := by
          have h2 : 2 ≤ L * k := by nlinarith
          have : u * v * 2 ≤ u * v * L * k := by
            have := Nat.mul_le_mul_left (u * v) h2; linarith
          omega
        have hdcop : Nat.Coprime (u * v) 10 :=
          (coprime10_of_isRough hz11 (hU u huU).2.1).mul_left (coprime10_of_isRough hz11 (hV v hv).2.1)
        have h1mem : 1 ∈ siftSet (10 ^ k) (u * v) L :=
          mem_siftSet.mpr ⟨le_rfl, by omega, by omega, isRough_one L⟩
        have herase : ‖∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
            ‖∑ n ∈ siftSet (10 ^ k) (u * v) L, e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ + 1 := by
          have h := Finset.add_sum_erase (siftSet (10 ^ k) (u * v) L)
            (fun n => e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))) h1mem
          have heq : ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ))) =
              (∑ n ∈ siftSet (10 ^ k) (u * v) L, e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))) -
              e (-(((a * (u * v * 1) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ))) := by
            exact eq_sub_of_add_eq' h
          rw [heq]
          calc ‖_ - e _‖ ≤ ‖_‖ + ‖e _‖ := norm_sub_le _ _
            _ = ‖_‖ + 1 := by rw [norm_e]
        have h1le : (1 : ℝ) ≤ ε_m * (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ) := by
          have hL_le_div : (L : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hd1)]
            have : L * (u * v) ≤ 10 ^ k := by nlinarith
            exact_mod_cast this
          have h1 : (k : ℝ) ≤ ε_m * (L : ℝ) := by have := (div_le_iff₀ hε).mp hL_big; linarith
          rw [le_div_iff₀ hk_pos]
          exact (by linarith : 1 * (k : ℝ) ≤ ε_m * (L : ℝ)).trans (mul_le_mul_of_nonneg_left hL_le_div hε.le)
        have hnorm_bd := herase.trans (add_le_add (hfixed (u * v) hd1 hle hdcop) h1le)
        have habs_ab : |α_u u * β_v v| ≤ C_w ^ 2 := by
          rw [abs_mul, sq]
          exact mul_le_mul (hU u huU).2.2 (hV v hv).2.2 (abs_nonneg _) (by linarith)
        have h2m : 2 * ε_m * (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ) =
            ε_m * (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ) +
            ε_m * (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ) := by ring
        calc |α_u u * β_v v| * ‖_‖
            ≤ C_w ^ 2 * (2 * ε_m * (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ)) :=
              mul_le_mul habs_ab (by linarith) (norm_nonneg _) (by positivity)
          _ = (2 * C_w ^ 2 * ε_m * (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) * ((1 : ℝ) / (u : ℝ) * ((1 : ℝ) / (v : ℝ))) := by
              rw [Nat.cast_mul]; ring
      calc ∑ u ∈ U_bulk, _ ≤ ∑ u ∈ U_bulk, (2 * C_w ^ 2 * ε_m * (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) *
              ((1 : ℝ) / (u : ℝ) * ((1 : ℝ) / (v : ℝ))) := Finset.sum_le_sum hbulk_pt
        _ ≤ ∑ u ∈ U_set, (2 * C_w ^ 2 * ε_m * (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) *
              ((1 : ℝ) / (u : ℝ) * ((1 : ℝ) / (v : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = (2 * C_w ^ 2 * ε_m * (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) *
              ((∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * ((1 : ℝ) / (v : ℝ))) := by
            rw [← Finset.mul_sum, Finset.sum_mul]
    · set A_v : ℕ := max k (10 ^ k / (v * L * k))
      set B_v : ℕ := 10 ^ k / (v * L) + 1
      have hU_strip_sub : U_strip.filter (fun u => u * v * L < 10 ^ k) ⊆
          (Finset.Ico A_v B_v).filter (isRough z) := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huS, hlt⟩
        rcases Finset.mem_filter.mp huS with ⟨huU, hnot⟩
        have huk := (hU u huU).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨max_le huk ?_, ?_⟩, (hU u huU).2.1⟩
        · have h1 : 10 ^ k < u * (v * L * k) := by nlinarith
          have hpos : 0 < v * L * k := by nlinarith
          have hdiv : 10 ^ k / (v * L * k) ≤ u := by
            have := Nat.div_mul_le_self (10 ^ k) (v * L * k)
            nlinarith
          exact hdiv
        · have h1 : u * (v * L) < 10 ^ k := by nlinarith
          have hpos : 0 < v * L := by nlinarith
          have : u ≤ 10 ^ k / (v * L) := (Nat.le_div_iff_mul_le hpos).mpr h1.le
          omega
      have hBv_le : B_v ≤ A_v * (2 * k) := by
        dsimp [A_v, B_v]
        have hpos_vL : 0 < v * L := by nlinarith
        have hpos_k : 0 < k := by omega
        by_cases h0 : 10 ^ k / (v * L * k) = 0
        · have hlt_vLk : 10 ^ k < v * L * k := (Nat.div_eq_zero_iff_lt (by nlinarith)).mp h0
          have hdiv_lt : 10 ^ k / (v * L) < k := (Nat.div_lt_iff_lt_mul hpos_vL).mpr (by linarith)
          have hle_max : k ≤ max k (10 ^ k / (v * L * k)) := le_max_left _ _
          nlinarith
        · have hq1 : 1 ≤ 10 ^ k / (v * L * k) := Nat.pos_of_ne_zero h0
          have hdiv_lt : 10 ^ k < (10 ^ k / (v * L * k) + 1) * (v * L * k) := by
            have := Nat.div_add_mod (10 ^ k) (v * L * k)
            have := Nat.mod_lt (10 ^ k) (show 0 < v * L * k by nlinarith)
            nlinarith
          have hdiv2 : 10 ^ k / (v * L) < (10 ^ k / (v * L * k) + 1) * k :=
            (Nat.div_lt_iff_lt_mul hpos_vL).mpr (by nlinarith)
          have hle_max : 10 ^ k / (v * L * k) ≤ max k (10 ^ k / (v * L * k)) := le_max_right _ _
          nlinarith
      have hdrop_empty : ∑ u ∈ U_strip, |α_u u * β_v v| *
            ‖∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ =
          ∑ u ∈ U_strip.filter (fun u => u * v * L < 10 ^ k), |α_u u * β_v v| *
            ‖∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ := by
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u hu => ?_
        by_cases hlt : u * v * L < 10 ^ k
        · rw [if_pos hlt]
        · have huU := (Finset.mem_filter.mp hu).1
          have hd1 : 1 ≤ u * v := by have := (hU u huU).1; nlinarith
          rw [if_neg hlt, siftSet_erase_one_eq_empty_of_ge hd1 (by omega), Finset.sum_empty, norm_zero, mul_zero]
      rw [hdrop_empty]
      have hstrip_pt : ∀ u ∈ U_strip.filter (fun u => u * v * L < 10 ^ k),
          |α_u u * β_v v| *
            ‖∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
          (C_w ^ 2 * 100002 * (((10 ^ k : ℕ) : ℝ) / (k : ℝ)) * ((1 : ℝ) / (v : ℝ))) * ((1 : ℝ) / (u : ℝ)) := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huS, hlt⟩
        have huU := (Finset.mem_filter.mp huS).1
        have hd1 : 1 ≤ u * v := by have := (hU u huU).1; nlinarith
        have hnorm_card : ‖∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
            ((siftSet (10 ^ k) (u * v) L).card : ℝ) := by
          calc ‖_‖ ≤ ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, ‖e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ :=
                norm_sum_le _ _
            _ = (((siftSet (10 ^ k) (u * v) L).erase 1).card : ℝ) := by
                simp_rw [norm_e, Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ ((siftSet (10 ^ k) (u * v) L).card : ℝ) := by exact_mod_cast Finset.card_erase_le
        have hcard_le : ((siftSet (10 ^ k) (u * v) L).card : ℝ) ≤ 100002 * (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ) := by
          rw [siftSet_eq_roughSet h10k1 hd1]
          have h1 := card_roughSet_le hk500 (show ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (L : ℝ) from
            hz.trans (by exact_mod_cast hzL)) (N := (10 ^ k - 1) / (u * v))
          have hdiv_le : (((10 ^ k - 1) / (u * v) : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hd1)]
            exact_mod_cast (Nat.div_mul_le_self (10 ^ k - 1) (u * v)).trans (Nat.sub_le _ 1)
          have h1_le_div : (1 : ℝ) ≤ (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ) := by
            rw [le_div_iff₀ hk_pos, one_mul, le_div_iff₀ (by exact_mod_cast hd1)]
            have : k * (u * v) ≤ 10 ^ k := by nlinarith
            exact_mod_cast this
          have h2 : 100001 * (((10 ^ k - 1) / (u * v) : ℕ) : ℝ) / (k : ℝ) ≤
              100001 * (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le (by norm_num)) hk_pos.le
          have h100002 : 100002 * (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ) =
              (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ) +
              100001 * (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ) := by ring
          linarith
        have habs_ab : |α_u u * β_v v| ≤ C_w ^ 2 := by
          rw [abs_mul, sq]
          exact mul_le_mul (hU u huU).2.2 (hV v hv).2.2 (abs_nonneg _) (by linarith)
        calc |α_u u * β_v v| * ‖_‖
            ≤ C_w ^ 2 * (100002 * (((10 ^ k : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) / (k : ℝ)) :=
              mul_le_mul habs_ab (hnorm_card.trans hcard_le) (norm_nonneg _) (by positivity)
          _ = (C_w ^ 2 * 100002 * (((10 ^ k : ℕ) : ℝ) / (k : ℝ)) * ((1 : ℝ) / (v : ℝ))) * ((1 : ℝ) / (u : ℝ)) := by
              rw [Nat.cast_mul]; ring
      calc ∑ u ∈ U_strip.filter (fun u => u * v * L < 10 ^ k), _
          ≤ ∑ u ∈ U_strip.filter (fun u => u * v * L < 10 ^ k),
              (C_w ^ 2 * 100002 * (((10 ^ k : ℕ) : ℝ) / (k : ℝ)) * ((1 : ℝ) / (v : ℝ))) * ((1 : ℝ) / (u : ℝ)) :=
            Finset.sum_le_sum hstrip_pt
        _ = (C_w ^ 2 * 100002 * (((10 ^ k : ℕ) : ℝ) / (k : ℝ)) * ((1 : ℝ) / (v : ℝ))) *
              ∑ u ∈ U_strip.filter (fun u => u * v * L < 10 ^ k), (1 : ℝ) / (u : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (C_w ^ 2 * 100002 * (((10 ^ k : ℕ) : ℝ) / (k : ℝ)) * ((1 : ℝ) / (v : ℝ))) *
              ∑ u ∈ (Finset.Ico A_v B_v).filter (isRough z), (1 : ℝ) / (u : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hU_strip_sub fun _ _ _ => by positivity) (by positivity)
        _ ≤ (C_w ^ 2 * 100002 * (((10 ^ k : ℕ) : ℝ) / (k : ℝ)) * ((1 : ℝ) / (v : ℝ))) *
              (((Nat.log 2 (2 * k) + 1 : ℕ) : ℝ) * (200003 / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_inv_roughSet_strip_le hk500 hz (le_max_left _ _) hBv_le) (by positivity)
        _ = (C_w ^ 2 * 100002 * 200003 * ((Nat.log 2 (2 * k) + 1 : ℕ) : ℝ) / (k : ℝ) *
              (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) * ((1 : ℝ) / (v : ℝ)) := by ring
  refine (Finset.sum_le_sum hper_v).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : (2 * C_w ^ 2 * ε_m * (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) *
        ((∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * ∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤
      (2 * C_w ^ 2 * C_UV * ε_m) * (((10 ^ k : ℕ) : ℝ) / (k : ℝ)) := by
    calc _ ≤ (2 * C_w ^ 2 * ε_m * (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) * C_UV :=
          mul_le_mul_of_nonneg_left hUV (by positivity)
      _ = _ := by ring
  have h2 : (C_w ^ 2 * 100002 * 200003 * ((Nat.log 2 (2 * k) + 1 : ℕ) : ℝ) / (k : ℝ) *
          (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤
      (C_w ^ 2 * C_UV * 100002 * 200003 * ((Nat.log 2 (2 * k) + 1 : ℕ) : ℝ) / (k : ℝ)) *
        (((10 ^ k : ℕ) : ℝ) / (k : ℝ)) := by
    calc _ ≤ (C_w ^ 2 * 100002 * 200003 * ((Nat.log 2 (2 * k) + 1 : ℕ) : ℝ) / (k : ℝ) *
          (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) * C_UV := mul_le_mul_of_nonneg_left hV_inv (by positivity)
      _ = _ := by ring
  have htot := add_le_add h1 h2
  refine htot.trans_eq (by ring)

/-- Dyadic + subinterval box decomposition of a bilinear weight `c_main(x) = ∑_{m ∈ I_M, n ∈ I_N, m*n = x} a_M m * b_N n`
into `c_main = c_box + c_tail` with simultaneous medium smooth major-arc (`typeII_dyadic_smooth_major_tail_le`)
and minor-arc (`typeII_box_minor_arcs_le`) bounds. -/
lemma typeII_dyadic_box_decomp {a₀ k Q₀ z : ℕ} (ha₀ : a₀ < 10) (hk500 : 500000 ≤ k)
    {ε_med C_B : ℝ} (hε_med : 0 < ε_med) (hCB : 1 ≤ C_B)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ))
    (hX_35 : ((10 ^ k : ℕ) : ℝ) ^ ((35 : ℝ) / 100) ≤ (Nat.ceil (((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000)) : ℝ))
    (hX_45 : 4 * ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((45 : ℝ) / 100))
    (hX_T : 10 * ((10 ^ (5 * (Nat.log 10 k + 1)) : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000))
    (hJ_le : Nat.log 2 (⌊((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)⌋₊ /
        Nat.ceil (((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000)) + 1) + 1 ≤ k)
    (I_M I_N : Finset ℕ) (a_M b_N : ℕ → ℝ)
    (hM : ∀ m ∈ I_M, 1 ≤ m ∧ isRough z m ∧ |a_M m| ≤ C_B)
    (hN : ∀ n ∈ I_N, ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (n : ℝ) ∧
        (n : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000) ∧ isRough z n ∧ |b_N n| ≤ C_B)
    (hsmooth_med : ∀ (N₀ : ℕ) (JM JN : Finset ℕ) (U : ℕ → ℕ) (α β : ℕ → ℂ),
      ((10 ^ k : ℕ) : ℝ) ^ ((35 : ℝ) / 100) ≤ (N₀ : ℝ) →
      (N₀ : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((45 : ℝ) / 100) →
      (∀ m ∈ JM, m ∈ Finset.Icc 1 (10 ^ k / N₀) ∧ ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p) →
      (∀ n ∈ JN, n ∈ Finset.Ico N₀ (2 * N₀) ∧ ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p) →
      (∀ n ∈ JN, U n ≤ 10 ^ k / N₀) →
      (∀ m ∈ JM, ‖α m‖ ≤ 1) → (∀ n ∈ JN, ‖β n‖ ≤ 1) →
      ∑ a ∈ majorArcFreqsSmooth10 k (200 * k ^ (100 * 10 + 1000)) \ majorArcFreqsSmooth10 k Q₀,
          F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
            ‖∑ m ∈ JM, ∑ n ∈ JN, if m ≤ U n then α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ))) else 0‖ ≤
        ε_med * ((10 ^ k : ℕ) : ℝ) / (k : ℝ) ^ 2)
    (hminor_box : ∀ (M₁ M₂ N_max : ℕ) (JN : Finset ℕ) (α β : ℕ → ℂ),
      1 ≤ M₁ → M₁ ≤ M₂ →
      ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (N_max : ℝ) →
      (N_max : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000) →
      ((M₂ - M₁ + 1 : ℕ) : ℝ) * (N_max : ℝ) ≤ 4 * ((10 ^ k : ℕ) : ℝ) →
      (∀ n ∈ JN, 1 ≤ n ∧ n ≤ N_max) →
      (∀ m ∈ Finset.Icc M₁ M₂, ∀ n ∈ JN, m * n < 10 ^ k) →
      (∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ 1) → (∀ n ∈ JN, ‖β n‖ ≤ 1) →
      ∑ a ∈ nonTenFreqs k \ majorArcFreqs k (200 * k ^ (100 * 10 + 1000)),
          F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
            ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ JN, α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
        ((10 ^ k : ℕ) : ℝ) / (k : ℝ) ^ 10) :
    let t : ℕ := 5 * (Nat.log 10 k + 1)
    let c_main : ℕ → ℝ := fun x => ∑ m ∈ I_M, ∑ n ∈ I_N, if m * n = x then a_M m * b_N n else 0
    ∃ (c_box c_tail : ℕ → ℝ),
      (∀ x < 10 ^ k, c_main x = c_box x + c_tail x) ∧
      (∀ x < 10 ^ k, x < 10 ^ k - 4 * 10 ^ (k - t) → c_tail x = 0) ∧
      (∀ x < 10 ^ k, |c_tail x| ≤ C_B ^ 2 * ((2 ^ 2500 : ℕ) : ℝ)) ∧
      (∀ x < 10 ^ k, |c_box x| ≤ C_B ^ 2 * ((2 ^ 2500 : ℕ) : ℝ)) ∧
      (∑ a ∈ majorArcFreqsSmooth10 k (200 * k ^ (100 * 10 + 1000)) \ majorArcFreqsSmooth10 k Q₀,
          F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
            ‖∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
        ε_med * C_B ^ 2 * (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) ∧
      (∑ a ∈ nonTenFreqs k \ majorArcFreqs k (200 * k ^ (100 * 10 + 1000)),
          F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
            ‖∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
        ((k * 10 ^ t : ℕ) : ℝ) * C_B ^ 2 * (((10 ^ k : ℕ) : ℝ) / (k : ℝ) ^ 10)) := by
  classical
  intro t c_main
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  set T : ℕ := 10 ^ t
  set N_lo : ℕ := Nat.ceil (X ^ ((36005 : ℝ) / 100000))
  set N_hi : ℕ := ⌊X ^ ((42495 : ℝ) / 100000)⌋₊
  have hT_pos : 1 ≤ T := Nat.one_le_pow t 10 (by norm_num)
  have hN_lo_ge : X ^ ((36005 : ℝ) / 100000) ≤ (N_lo : ℝ) := Nat.le_ceil _
  have hN_hi_le : (N_hi : ℝ) ≤ X ^ ((42495 : ℝ) / 100000) := Nat.floor_le (by positivity)
  have hN_lo_10T : 10 * T ≤ N_lo := by
    have hR : ((10 * T : ℕ) : ℝ) ≤ (N_lo : ℝ) := by push_cast; exact hX_T.trans hN_lo_ge
    exact_mod_cast hR
  have hN_lo_pos : 1 ≤ N_lo := by omega
  set J : ℕ := Nat.log 2 (N_hi / N_lo + 1) + 1
  let N₀ : ℕ → ℕ := fun i => 2 ^ i * N_lo
  let W : ℕ → ℕ := fun i => N₀ i / T + 1
  let I_dyad : ℕ → Finset ℕ := fun i => I_N.filter (fun n => N₀ i ≤ n ∧ n < 2 * N₀ i)
  let I_sub : ℕ → ℕ → Finset ℕ := fun i j =>
    (I_dyad i).filter (fun n => N₀ i + j * W i ≤ n ∧ n < N₀ i + (j + 1) * W i)
  let N_max_ij : ℕ → ℕ → ℕ := fun i j => min N_hi (N₀ i + (j + 1) * W i)
  let M_max_ij : ℕ → ℕ → ℕ := fun i j => (10 ^ k - 1) / N_max_ij i j
  let U_of : ℕ → ℕ → ℕ := fun i n => M_max_ij i ((n - N₀ i) / W i)
  -- Every n ∈ I_N belongs to a unique dyadic block i ∈ range J and subinterval j ∈ range T
  have hI_N_bounds : ∀ n ∈ I_N, N_lo ≤ n ∧ n ≤ N_hi := fun n hn =>
    ⟨Nat.ceil_le.mpr (hN n hn).1, Nat.le_floor (hN n hn).2.1⟩
  have hdyad_part : ∀ n ∈ I_N, ∃! i ∈ Finset.range J, n ∈ I_dyad i := by
    intro n hn
    rcases hI_N_bounds n hn with ⟨hlo, hhi⟩
    set i₀ : ℕ := Nat.log 2 (n / N_lo)
    have hq_pos : 1 ≤ n / N_lo := Nat.div_pos hlo hN_lo_pos
    have hi_lo : 2 ^ i₀ ≤ n / N_lo := Nat.pow_log_le_self 2 (by omega)
    have hi_hi : n / N_lo < 2 ^ (i₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n / N_lo)
    have hi_ltJ : i₀ < J := by
      have hdiv_le : n / N_lo ≤ N_hi / N_lo := Nat.div_le_div_right hhi
      have : i₀ ≤ Nat.log 2 (N_hi / N_lo + 1) := Nat.log_mono_right (by omega)
      omega
    refine ⟨i₀, ⟨Finset.mem_range.mpr hi_ltJ, Finset.mem_filter.mpr ⟨hn, ?_, ?_⟩⟩, fun i ⟨_, hi_mem⟩ => ?_⟩
    · exact (Nat.le_div_iff_mul_le hN_lo_pos).mp hi_lo
    · have := (Nat.div_lt_iff_lt_mul hN_lo_pos).mp hi_hi; dsimp [N₀]; rw [pow_succ'] at this; linarith
    · rcases (Finset.mem_filter.mp hi_mem).2 with ⟨h1, h2⟩
      have h1' : 2 ^ i * N_lo ≤ n := h1
      have h2' : n < 2 ^ (i + 1) * N_lo := by dsimp [N₀] at h2; rw [pow_succ']; linarith
      have hq1 : 2 ^ i ≤ n / N_lo := (Nat.le_div_iff_mul_le hN_lo_pos).mpr h1'
      have hq2 : n / N_lo < 2 ^ (i + 1) := (Nat.div_lt_iff_lt_mul hN_lo_pos).mpr h2'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ (i + 1) ≤ 2 ^ i₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 ^ (i₀ + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
  have hsub_part : ∀ i ∈ Finset.range J, ∀ n ∈ I_dyad i,
      (n - N₀ i) / W i < T ∧ n ∈ I_sub i ((n - N₀ i) / W i) ∧
      ∀ j ∈ Finset.range T, n ∈ I_sub i j → j = (n - N₀ i) / W i := by
    intro i _ n hn
    rcases (Finset.mem_filter.mp hn).2 with ⟨hlo, hhi⟩
    have hWpos : 0 < W i := Nat.succ_pos _
    have hTW : N₀ i ≤ T * W i := by
      have hdiv := Nat.div_add_mod (N₀ i) T
      have hmod := Nat.mod_lt (N₀ i) hT_pos
      have hW_eq : T * W i = T * (N₀ i / T) + T := by dsimp [W]; ring
      omega
    have hsub_lt : n - N₀ i < T * W i := by omega
    have hj_lt : (n - N₀ i) / W i < T := (Nat.div_lt_iff_lt_mul hWpos).mpr hsub_lt
    have hdiv := Nat.div_add_mod (n - N₀ i) (W i)
    have hmod := Nat.mod_lt (n - N₀ i) hWpos
    have hcomm : W i * ((n - N₀ i) / W i) = ((n - N₀ i) / W i) * W i := mul_comm _ _
    have hsucc : (((n - N₀ i) / W i) + 1) * W i = ((n - N₀ i) / W i) * W i + W i := by ring
    refine ⟨hj_lt, Finset.mem_filter.mpr ⟨hn, by omega, by omega⟩, fun j _ hj => ?_⟩
    rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
    have h3 : j * W i ≤ n - N₀ i := by omega
    have h4 : n - N₀ i < (j + 1) * W i := by omega
    have h5 : j ≤ (n - N₀ i) / W i := (Nat.le_div_iff_mul_le hWpos).mpr h3
    have h6 : (n - N₀ i) / W i < j + 1 := (Nat.div_lt_iff_lt_mul hWpos).mpr h4
    omega
  -- Define c_box and c_tail cleanly via the unique dyadic block i(n) = Nat.log 2 (n / N_lo)
  let inBox : ℕ → ℕ → Prop := fun m n => m ≤ U_of (Nat.log 2 (n / N_lo)) n
  let c_box : ℕ → ℝ := fun x => ∑ m ∈ I_M, ∑ n ∈ I_N, if m * n = x ∧ inBox m n then a_M m * b_N n else 0
  let c_tail : ℕ → ℝ := fun x => ∑ m ∈ I_M, ∑ n ∈ I_N, if m * n = x ∧ ¬ inBox m n then a_M m * b_N n else 0
  have hsum_split : ∀ x < 10 ^ k, c_main x = c_box x + c_tail x := fun x _ => by
    dsimp [c_main, c_box, c_tail]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h1 : m * n = x <;> by_cases h2 : inBox m n <;> simp [h1, h2]
  have htail_supp : ∀ x < 10 ^ k, x < 10 ^ k - 4 * 10 ^ (k - t) → c_tail x = 0 := by
    intro x hx_lt hx_small
    dsimp [c_tail]
    refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
    split_ifs with hcond
    · exfalso
      rcases hcond with ⟨hmn, hnotbox⟩
      rcases hI_N_bounds n hn with ⟨hlo, hhi⟩
      set i : ℕ := Nat.log 2 (n / N_lo)
      set j : ℕ := (n - N₀ i) / W i
      have hi_lo : N₀ i ≤ n := by
        have hq : 1 ≤ n / N_lo := Nat.div_pos hlo hN_lo_pos
        exact (Nat.le_div_iff_mul_le hN_lo_pos).mp (Nat.pow_log_le_self 2 (by omega))
      have hWpos : 0 < W i := Nat.succ_pos _
      have hdiv_j : W i * j + (n - N₀ i) % W i = n - N₀ i := Nat.div_add_mod (n - N₀ i) (W i)
      have hmod_j : (n - N₀ i) % W i < W i := Nat.mod_lt (n - N₀ i) hWpos
      have hcomm_j : W i * j = j * W i := mul_comm _ _
      have hsucc_j : (j + 1) * W i = j * W i + W i := by ring
      have hNmax_ge : n ≤ N_max_ij i j := by
        dsimp [N_max_ij]
        exact le_min hhi (by omega)
      have hNmax_diff : N_max_ij i j - n ≤ W i := by
        have hle : N_max_ij i j ≤ N₀ i + (j + 1) * W i := min_le_right _ _
        omega
      have hm_gt : M_max_ij i j < m := by
        have hnot : ¬ m ≤ M_max_ij i j := hnotbox
        omega
      have hNmax_pos : 0 < N_max_ij i j := by omega
      have hmNmax_ge : 10 ^ k ≤ m * N_max_ij i j := by
        have h1 : 10 ^ k ≤ (M_max_ij i j + 1) * N_max_ij i j := by
          have hdm := Nat.div_add_mod (10 ^ k - 1) (N_max_ij i j)
          have hmd := Nat.mod_lt (10 ^ k - 1) hNmax_pos
          have h10k1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
          have hrew : (M_max_ij i j + 1) * N_max_ij i j = N_max_ij i j * M_max_ij i j + N_max_ij i j := by ring
          dsimp [M_max_ij] at hrew ⊢; omega
        exact h1.trans (Nat.mul_le_mul_right _ hm_gt)
      have hT_le_N0 : T ≤ N₀ i := le_trans (by omega : T ≤ N_lo) (Nat.le_mul_of_pos_left N_lo (pow_pos (by norm_num) i))
      have hW_le : W i * T ≤ 2 * N₀ i := by
        have hdm := Nat.div_mul_le_self (N₀ i) T
        have hrew : W i * T = (N₀ i / T) * T + T := by dsimp [W]; ring
        omega
      have hm_le : m * N₀ i < 10 ^ k := lt_of_le_of_lt (Nat.mul_le_mul_left m hi_lo) (hmn.symm ▸ hx_lt)
      have hT_dvd : 10 ^ k = T * 10 ^ (k - t) := by
        have ht_le_k : t ≤ k := by
          have h1 : (T : ℝ) ≤ X := by
            have : X ^ ((36005 : ℝ) / 100000) ≤ X := by
              have hX1 : (1 : ℝ) ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
              calc X ^ ((36005 : ℝ) / 100000) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
                _ = X := Real.rpow_one X
            linarith
          have hT_le_10k : 10 ^ t ≤ 10 ^ k := by dsimp [T, X] at h1; exact_mod_cast h1
          by_contra hgt
          have : 10 ^ k < 10 ^ t := Nat.pow_lt_pow_right (by norm_num) (by omega)
          omega
        dsimp [T]; rw [← pow_add, Nat.add_sub_cancel' ht_le_k]
      have hdiff_bd : m * (N_max_ij i j - n) ≤ 4 * 10 ^ (k - t) := by
        have h1 : m * (N_max_ij i j - n) * T ≤ m * (W i * T) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left m (Nat.mul_le_mul_right T hNmax_diff)
        have h2 : m * (W i * T) ≤ 2 * (m * N₀ i) := by
          have := Nat.mul_le_mul_left m hW_le
          calc m * (W i * T) ≤ m * (2 * N₀ i) := this
            _ = 2 * (m * N₀ i) := by ring
        have h3 : m * (N_max_ij i j - n) * T ≤ (4 * 10 ^ (k - t)) * T := by
          have h4 : 2 * (m * N₀ i) ≤ 2 * (10 ^ k) := by omega
          have h5 : 2 * (10 ^ k) ≤ (4 * 10 ^ (k - t)) * T := by rw [hT_dvd]; ring_nf; omega
          exact (h1.trans h2).trans (h4.trans h5)
        exact Nat.le_of_mul_le_mul_right h3 hT_pos
      have hmn_eq : m * N_max_ij i j = x + m * (N_max_ij i j - n) := by
        rw [← hmn, ← Nat.mul_add, Nat.add_sub_cancel' hNmax_ge]
      omega
    · rfl
  have habs_both : ∀ (P : ℕ → ℕ → Prop) [DecidableRel P], ∀ x < 10 ^ k,
      |∑ m ∈ I_M, ∑ n ∈ I_N, if m * n = x ∧ P m n then a_M m * b_N n else 0| ≤
        C_B ^ 2 * ((2 ^ 2500 : ℕ) : ℝ) := by
    intro P _ x hx
    by_cases hx0 : x = 0
    · subst hx0
      have hzero : ∑ m ∈ I_M, ∑ n ∈ I_N, (if m * n = 0 ∧ P m n then a_M m * b_N n else 0) = 0 :=
        Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => by
          have hm1 := (hM m hm).1
          have hn1 : 1 ≤ n := le_trans hN_lo_pos (hI_N_bounds n hn).1
          have : m * n ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
          simp [this]
      rw [hzero, abs_zero]; positivity
    · have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx0
      by_cases hxr : isRough z x
      · have hdiv_bd : x.divisors.card ≤ 2 ^ 2500 := divisors_card_le_of_isRough_pow10 hx1 hx hz hxr
        have hcollapse : ∑ m ∈ I_M, ∑ n ∈ I_N, (if m * n = x ∧ P m n then a_M m * b_N n else 0) =
            ∑ m ∈ I_M.filter (fun m => m ∣ x ∧ x / m ∈ I_N ∧ P m (x / m)), a_M m * b_N (x / m) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm1 := (hM m hm).1
          by_cases hcond : m ∣ x ∧ x / m ∈ I_N ∧ P m (x / m)
          · rw [if_pos hcond]
            rw [Finset.sum_eq_single (x / m)]
            · rw [if_pos ⟨Nat.mul_div_cancel' hcond.1, hcond.2.2⟩]
            · intro n _ hne; rw [if_neg]; rintro ⟨hmn, _⟩
              exact hne (by rw [← hmn, Nat.mul_div_cancel_left n (by omega)])
            · intro hnot; exact absurd hcond.2.1 hnot
          · rw [if_neg hcond]
            refine Finset.sum_eq_zero fun n hn => ?_
            rw [if_neg]; rintro ⟨hmn, hP⟩
            have hmd : m ∣ x := ⟨n, hmn.symm⟩
            have hne : x / m = n := by rw [← hmn, Nat.mul_div_cancel_left n (by omega)]
            exact hcond ⟨hmd, hne.symm ▸ hn, hne.symm ▸ hP⟩
        rw [hcollapse]
        calc |∑ m ∈ I_M.filter (fun m => m ∣ x ∧ x / m ∈ I_N ∧ P m (x / m)), a_M m * b_N (x / m)|
            ≤ ∑ m ∈ I_M.filter (fun m => m ∣ x ∧ x / m ∈ I_N ∧ P m (x / m)), |a_M m * b_N (x / m)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m ∈ I_M.filter (fun m => m ∣ x ∧ x / m ∈ I_N ∧ P m (x / m)), C_B ^ 2 := by
              refine Finset.sum_le_sum fun m hm => ?_
              rcases Finset.mem_filter.mp hm with ⟨hmM, _, hxmN, _⟩
              rw [abs_mul, sq]
              exact mul_le_mul (hM m hmM).2.2 (hN (x / m) hxmN).2.2.2 (abs_nonneg _) (by linarith)
          _ = ((I_M.filter (fun m => m ∣ x ∧ x / m ∈ I_N ∧ P m (x / m))).card : ℝ) * C_B ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (x.divisors.card : ℝ) * C_B ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hsub_div : I_M.filter (fun m => m ∣ x ∧ x / m ∈ I_N ∧ P m (x / m)) ⊆ x.divisors := fun m hm =>
                Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hm).2.1, hx0⟩
              exact_mod_cast Finset.card_le_card hsub_div
          _ ≤ ((2 ^ 2500 : ℕ) : ℝ) * C_B ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hdiv_bd) (by positivity)
          _ = C_B ^ 2 * ((2 ^ 2500 : ℕ) : ℝ) := by ring
      · have hzero : ∑ m ∈ I_M, ∑ n ∈ I_N, (if m * n = x ∧ P m n then a_M m * b_N n else 0) = 0 :=
          Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => by
            rw [if_neg]; rintro ⟨hmn, _⟩
            exact hxr (hmn ▸ isRough_mul (hM m hm).2.1 (hN n hn).2.2.1)
        rw [hzero, abs_zero]; positivity
  -- Express Fourier transform of c_box as sum over dyadic blocks i ∈ range J and over rectangles (i, j)
  have hFT_dyad : ∀ a : ℕ,
      ∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ))) =
      ∑ i ∈ Finset.range J, ∑ m ∈ I_M.filter (fun m => m ≤ 10 ^ k / N₀ i), ∑ n ∈ I_dyad i,
        if m ≤ U_of i n then
          ((a_M m : ℂ) * (b_N n : ℂ)) * e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))
        else 0 := by
    intro a
    -- First collapse ∑ x ∈ range (10^k), c_box x * e(...) = ∑ m ∈ I_M, ∑ n ∈ I_N, if inBox m n then ... else 0
    have hstep1 : ∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ))) =
        ∑ m ∈ I_M, ∑ n ∈ I_N, if inBox m n then
          ((a_M m : ℂ) * (b_N n : ℂ)) * e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))
        else 0 := by
      dsimp [c_box]
      simp_rw [Complex.ofReal_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hbox : inBox m n
      · have hmn_lt : m * n < 10 ^ k := by
          rcases hI_N_bounds n hn with ⟨hlo, hhi⟩
          set i : ℕ := Nat.log 2 (n / N_lo)
          set j : ℕ := (n - N₀ i) / W i
          have hWpos : 0 < W i := Nat.succ_pos _
          have hi_lo : N₀ i ≤ n := (Nat.le_div_iff_mul_le hN_lo_pos).mp
            (Nat.pow_log_le_self 2 (by have := Nat.div_pos hlo hN_lo_pos; omega))
          have hNmax_ge : n ≤ N_max_ij i j := by
            dsimp [N_max_ij]; refine le_min hhi ?_
            have hdiv_j : W i * j + (n - N₀ i) % W i = n - N₀ i := Nat.div_add_mod (n - N₀ i) (W i)
            have hmod_j : (n - N₀ i) % W i < W i := Nat.mod_lt (n - N₀ i) hWpos
            have hcomm_j : W i * j = j * W i := mul_comm _ _
            have hsucc_j : (j + 1) * W i = j * W i + W i := by ring
            omega
          have hm_le : m ≤ M_max_ij i j := hbox
          have hmul : m * n ≤ M_max_ij i j * N_max_ij i j := Nat.mul_le_mul hm_le hNmax_ge
          have hdiv : M_max_ij i j * N_max_ij i j ≤ 10 ^ k - 1 := Nat.div_mul_le_self _ _
          have h10k1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
          omega
        rw [if_pos hbox, Finset.sum_eq_single (m * n)]
        · simp [hbox]
        · intro x _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr hmn_lt) hnot
      · rw [if_neg hbox]
        exact Finset.sum_eq_zero fun x _ => by simp [hbox]
    rw [hstep1]
    -- Partition I_N by dyadic blocks I_dyad i
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ) I_dyad := fun i₁ hi₁ i₂ hi₂ hne =>
      Finset.disjoint_left.mpr fun n hn₁ hn₂ =>
        hne ((hdyad_part n (Finset.mem_filter.mp hn₁).1).unique ⟨hi₁, hn₁⟩ ⟨hi₂, hn₂⟩)
    have hEq_IN : I_N = (Finset.range J).biUnion I_dyad := by
      ext n; simp only [Finset.mem_biUnion]
      constructor
      · intro hn; rcases (hdyad_part n hn).exists with ⟨i, hi, hni⟩; exact ⟨i, hi, hni⟩
      · rintro ⟨i, _, hni⟩; exact (Finset.mem_filter.mp hni).1
    conv_lhs => rw [hEq_IN]
    simp_rw [Finset.sum_biUnion hdisj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    by_cases hm_le : m ≤ 10 ^ k / N₀ i
    · rw [if_pos hm_le]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hi_eq : Nat.log 2 (n / N_lo) = i := by
        have hnN := (Finset.mem_filter.mp hn).1
        rcases (Finset.mem_filter.mp hn).2 with ⟨h1, h2⟩
        have hq1 : 2 ^ i ≤ n / N_lo := (Nat.le_div_iff_mul_le hN_lo_pos).mpr h1
        have hq2 : n / N_lo < 2 ^ (i + 1) := (Nat.div_lt_iff_lt_mul hN_lo_pos).mpr (by dsimp [N₀] at h2; rw [pow_succ']; linarith)
        have hlog1 := Nat.le_log_of_pow_le (by norm_num) hq1
        have hlog2 : Nat.log 2 (n / N_lo) < i + 1 := by
          by_contra hge
          have hpow : 2 ^ (i + 1) ≤ 2 ^ Nat.log 2 (n / N_lo) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have := Nat.pow_log_le_self 2 (show n / N_lo ≠ 0 by
            have := Nat.div_pos (hI_N_bounds n hnN).1 hN_lo_pos; omega)
          omega
        omega
      dsimp [inBox]; rw [hi_eq]
    · rw [if_neg hm_le]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnN := (Finset.mem_filter.mp hn).1
      rcases (Finset.mem_filter.mp hn).2 with ⟨h1, h2⟩
      have hi_eq : Nat.log 2 (n / N_lo) = i := by
        have hq1 : 2 ^ i ≤ n / N_lo := (Nat.le_div_iff_mul_le hN_lo_pos).mpr h1
        have hq2 : n / N_lo < 2 ^ (i + 1) := (Nat.div_lt_iff_lt_mul hN_lo_pos).mpr (by dsimp [N₀] at h2; rw [pow_succ']; linarith)
        have hlog1 := Nat.le_log_of_pow_le (by norm_num) hq1
        have hlog2 : Nat.log 2 (n / N_lo) < i + 1 := by
          by_contra hge
          have hpow : 2 ^ (i + 1) ≤ 2 ^ Nat.log 2 (n / N_lo) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have := Nat.pow_log_le_self 2 (show n / N_lo ≠ 0 by
            have := Nat.div_pos (hI_N_bounds n hnN).1 hN_lo_pos; omega)
          omega
        omega
      rw [if_neg]; dsimp [inBox]; rw [hi_eq]
      intro hleU
      have hU_le : U_of i n ≤ 10 ^ k / N₀ i := by
        dsimp [U_of, M_max_ij]
        have hNmax_ge : N₀ i ≤ N_max_ij i ((n - N₀ i) / W i) := by
          dsimp [N_max_ij]; exact le_min (h1.trans (hI_N_bounds n hnN).2) (by omega)
        exact (Nat.div_le_div_left hNmax_ge (Nat.mul_pos (pow_pos (by norm_num) i) hN_lo_pos)).trans
          (Nat.div_le_div_right (Nat.sub_le (10 ^ k) 1))
      exact hm_le (hleU.trans hU_le)
  -- Bound medium smooth major arcs using hsmooth_med on each dyadic block i ∈ range J
  have hmed_bd : ∑ a ∈ majorArcFreqsSmooth10 k (200 * k ^ (100 * 10 + 1000)) \ majorArcFreqsSmooth10 k Q₀,
        F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
          ‖∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
      ε_med * C_B ^ 2 * (((10 ^ k : ℕ) : ℝ) / (k : ℝ)) := by
    have hstep_tri : ∑ a ∈ majorArcFreqsSmooth10 k (200 * k ^ (100 * 10 + 1000)) \ majorArcFreqsSmooth10 k Q₀,
          F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
            ‖∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
        ∑ i ∈ Finset.range J, ∑ a ∈ majorArcFreqsSmooth10 k (200 * k ^ (100 * 10 + 1000)) \ majorArcFreqsSmooth10 k Q₀,
          F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
            ‖∑ m ∈ I_M.filter (fun m => m ≤ 10 ^ k / N₀ i), ∑ n ∈ I_dyad i,
              if m ≤ U_of i n then
                ((a_M m : ℂ) * (b_N n : ℂ)) * e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))
              else 0‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.mul_sum, hFT_dyad a]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (F10_nonneg _ _ _)
    refine hstep_tri.trans ?_
    have hper_i : ∀ i ∈ Finset.range J,
        ∑ a ∈ majorArcFreqsSmooth10 k (200 * k ^ (100 * 10 + 1000)) \ majorArcFreqsSmooth10 k Q₀,
          F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
            ‖∑ m ∈ I_M.filter (fun m => m ≤ 10 ^ k / N₀ i), ∑ n ∈ I_dyad i,
              if m ≤ U_of i n then
                ((a_M m : ℂ) * (b_N n : ℂ)) * e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))
              else 0‖ ≤
          C_B ^ 2 * (ε_med * ((10 ^ k : ℕ) : ℝ) / (k : ℝ) ^ 2) := by
      intro i hi
      by_cases hne : (I_dyad i).Nonempty
      · rcases hne with ⟨n₀, hn₀⟩
        have hN₀_le_hi : N₀ i ≤ N_hi := (Finset.mem_filter.mp hn₀).2.1.trans (hI_N_bounds n₀ (Finset.mem_filter.mp hn₀).1).2
        have hN₀_ge : X ^ ((35 : ℝ) / 100) ≤ (N₀ i : ℝ) :=
          hX_35.trans (by exact_mod_cast Nat.le_mul_of_pos_left N_lo (pow_pos (by norm_num) i))
        have hN₀_le : (N₀ i : ℝ) ≤ X ^ ((45 : ℝ) / 100) := by
          have h1 : (N₀ i : ℝ) ≤ (N_hi : ℝ) := by exact_mod_cast hN₀_le_hi
          linarith [hN_hi_le, hX_45]
        have hCB_ne : (C_B : ℂ) ≠ 0 := by exact_mod_cast (show C_B ≠ 0 by linarith)
        have hscale := hsmooth_med (N₀ i) (I_M.filter (fun m => m ≤ 10 ^ k / N₀ i)) (I_dyad i) (U_of i)
          (fun m => (a_M m / C_B : ℝ)) (fun n => (b_N n / C_B : ℝ))
          hN₀_ge hN₀_le
          (fun m hm => ⟨Finset.mem_Icc.mpr ⟨(hM m (Finset.mem_filter.mp hm).1).1, (Finset.mem_filter.mp hm).2⟩,
            (hM m (Finset.mem_filter.mp hm).1).2.1⟩)
          (fun n hn => ⟨Finset.mem_Ico.mpr (Finset.mem_filter.mp hn).2,
            (hN n (Finset.mem_filter.mp hn).1).2.2.1⟩)
          (fun n hn => by
            dsimp [U_of, M_max_ij]
            have hNmax_ge : N₀ i ≤ N_max_ij i ((n - N₀ i) / W i) := by
              dsimp [N_max_ij]; exact le_min hN₀_le_hi (by omega)
            exact (Nat.div_le_div_left hNmax_ge (Nat.mul_pos (pow_pos (by norm_num) i) hN_lo_pos)).trans
              (Nat.div_le_div_right (Nat.sub_le (10 ^ k) 1)))
          (fun m hm => by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < C_B),
              div_le_one (by linarith)]
            exact (hM m (Finset.mem_filter.mp hm).1).2.2)
          (fun n hn => by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < C_B),
              div_le_one (by linarith)]
            exact (hN n (Finset.mem_filter.mp hn).1).2.2.2)
        have hmul := mul_le_mul_of_nonneg_left hscale (show (0 : ℝ) ≤ C_B ^ 2 by positivity)
        rw [Finset.mul_sum] at hmul
        refine (Finset.sum_le_sum fun a _ => ?_).trans hmul
        have hrew : (∑ m ∈ I_M.filter (fun m => m ≤ 10 ^ k / N₀ i), ∑ n ∈ I_dyad i,
              if m ≤ U_of i n then ((a_M m : ℂ) * (b_N n : ℂ)) * e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ))) else 0) =
            ((C_B ^ 2 : ℝ) : ℂ) * (∑ m ∈ I_M.filter (fun m => m ≤ 10 ^ k / N₀ i), ∑ n ∈ I_dyad i,
              if m ≤ U_of i n then (((a_M m / C_B : ℝ) : ℂ) * ((b_N n / C_B : ℝ) : ℂ)) *
                e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ))) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
          split_ifs
          · push_cast; field_simp [hCB_ne]
          · ring
        rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact le_of_eq (by ring)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp only [Finset.sum_empty, norm_zero, mul_zero, Finset.sum_const_zero]
        positivity
    calc ∑ i ∈ Finset.range J, _
        ≤ ∑ _i ∈ Finset.range J, (C_B ^ 2 * (ε_med * ((10 ^ k : ℕ) : ℝ) / (k : ℝ) ^ 2)) := Finset.sum_le_sum hper_i
      _ = (J : ℝ) * (C_B ^ 2 * (ε_med * ((10 ^ k : ℕ) : ℝ) / (k : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (C_B ^ 2 * (ε_med * ((10 ^ k : ℕ) : ℝ) / (k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hJ_le) (by positivity)
      _ = ε_med * C_B ^ 2 * (((10 ^ k : ℕ) : ℝ) / (k : ℝ)) := by
          have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
          field_simp [hk0]
  -- Bound minor arcs using hminor_box on each of the J * T ≤ k * 10^t pure rectangles
  have hminor_bd : ∑ a ∈ nonTenFreqs k \ majorArcFreqs k (200 * k ^ (100 * 10 + 1000)),
        F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
          ‖∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
      ((k * 10 ^ t : ℕ) : ℝ) * C_B ^ 2 * (((10 ^ k : ℕ) : ℝ) / (k : ℝ) ^ 10) := by
    have hFT_rect : ∀ a : ℕ,
        ∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ))) =
        ∑ i ∈ Finset.range J, ∑ j ∈ Finset.range T,
          ∑ m ∈ Finset.Icc 1 (M_max_ij i j), ∑ n ∈ I_sub i j,
            ((if m ∈ I_M then a_M m else 0 : ℝ) : ℂ) * (b_N n : ℂ) *
              e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ))) := by
      intro a
      rw [hFT_dyad a]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdisj_sub : Set.PairwiseDisjoint (↑(Finset.range T) : Set ℕ) (I_sub i) := fun j₁ hj₁ j₂ hj₂ hne =>
        Finset.disjoint_left.mpr fun n hn₁ hn₂ => by
          have hnD := (Finset.mem_filter.mp hn₁).1
          have h1 := (hsub_part i hi n hnD).2.2 j₁ hj₁ hn₁
          have h2 := (hsub_part i hi n hnD).2.2 j₂ hj₂ hn₂
          exact hne (h1.trans h2.symm)
      have hEq_sub : I_dyad i = (Finset.range T).biUnion (I_sub i) := by
        ext n; simp only [Finset.mem_biUnion]
        constructor
        · intro hn; exact ⟨(n - N₀ i) / W i, Finset.mem_range.mpr (hsub_part i hi n hn).1, (hsub_part i hi n hn).2.1⟩
        · rintro ⟨j, _, hnj⟩; exact (Finset.mem_filter.mp hnj).1
      conv_lhs => rw [hEq_sub]
      simp_rw [Finset.sum_biUnion hdisj_sub]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases hne_sub : (I_sub i j).Nonempty
      · rcases hne_sub with ⟨n₀, hn₀⟩
        have hn₀D := (Finset.mem_filter.mp hn₀).1
        have hN₀_le_hi : N₀ i ≤ N_hi := (Finset.mem_filter.mp hn₀D).2.1.trans (hI_N_bounds n₀ (Finset.mem_filter.mp hn₀D).1).2
        have hMmax_le : M_max_ij i j ≤ 10 ^ k / N₀ i := by
          dsimp [M_max_ij]
          have hNmax_ge : N₀ i ≤ N_max_ij i j := by
            dsimp [N_max_ij]; exact le_min hN₀_le_hi (by omega)
          exact (Nat.div_le_div_left hNmax_ge (Nat.mul_pos (pow_pos (by norm_num) i) hN_lo_pos)).trans
            (Nat.div_le_div_right (Nat.sub_le (10 ^ k) 1))
        have hinner : ∀ m ∈ I_M.filter (fun m => m ≤ 10 ^ k / N₀ i),
            (∑ n ∈ I_sub i j, if m ≤ U_of i n then
              ((a_M m : ℂ) * (b_N n : ℂ)) * e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ))) else 0) =
            if m ≤ M_max_ij i j then
              ∑ n ∈ I_sub i j, ((a_M m : ℂ) * (b_N n : ℂ)) * e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))
            else 0 := by
          intro m _
          by_cases hm_le : m ≤ M_max_ij i j
          · rw [if_pos hm_le]
            refine Finset.sum_congr rfl fun n hn => ?_
            have hj_eq : (n - N₀ i) / W i = j := ((hsub_part i hi n (Finset.mem_filter.mp hn).1).2.2 j hj hn).symm
            have hU_eq : U_of i n = M_max_ij i j := by dsimp [U_of]; rw [hj_eq]
            rw [hU_eq, if_pos hm_le]
          · rw [if_neg hm_le]
            refine Finset.sum_eq_zero fun n hn => ?_
            have hj_eq : (n - N₀ i) / W i = j := ((hsub_part i hi n (Finset.mem_filter.mp hn).1).2.2 j hj hn).symm
            have hU_eq : U_of i n = M_max_ij i j := by dsimp [U_of]; rw [hj_eq]
            rw [hU_eq, if_neg hm_le]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
        have hEq_M : (I_M.filter (fun m => m ≤ 10 ^ k / N₀ i)).filter (fun m => m ≤ M_max_ij i j) =
            (Finset.Icc 1 (M_max_ij i j)).filter (fun m => m ∈ I_M) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hmM, _⟩, hmle⟩; exact ⟨⟨(hM m hmM).1, hmle⟩, hmM⟩
          · rintro ⟨⟨_, hmle⟩, hmM⟩; exact ⟨⟨hmM, hmle.trans hMmax_le⟩, hmle⟩
        rw [hEq_M, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hmM : m ∈ I_M
        · simp [hmM]
        · simp [hmM]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_sub]; simp
    have hstep_tri : ∑ a ∈ nonTenFreqs k \ majorArcFreqs k (200 * k ^ (100 * 10 + 1000)),
          F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
            ‖∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
        ∑ i ∈ Finset.range J, ∑ j ∈ Finset.range T,
          ∑ a ∈ nonTenFreqs k \ majorArcFreqs k (200 * k ^ (100 * 10 + 1000)),
            F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
              ‖∑ m ∈ Finset.Icc 1 (M_max_ij i j), ∑ n ∈ I_sub i j,
                ((if m ∈ I_M then a_M m else 0 : ℝ) : ℂ) * (b_N n : ℂ) *
                  e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ := by
      have hcomm : ∑ i ∈ Finset.range J, ∑ j ∈ Finset.range T,
            ∑ a ∈ nonTenFreqs k \ majorArcFreqs k (200 * k ^ (100 * 10 + 1000)),
              F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
                ‖∑ m ∈ Finset.Icc 1 (M_max_ij i j), ∑ n ∈ I_sub i j,
                  ((if m ∈ I_M then a_M m else 0 : ℝ) : ℂ) * (b_N n : ℂ) *
                    e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ =
          ∑ a ∈ nonTenFreqs k \ majorArcFreqs k (200 * k ^ (100 * 10 + 1000)),
            F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
              ∑ i ∈ Finset.range J, ∑ j ∈ Finset.range T,
                ‖∑ m ∈ Finset.Icc 1 (M_max_ij i j), ∑ n ∈ I_sub i j,
                  ((if m ∈ I_M then a_M m else 0 : ℝ) : ℂ) * (b_N n : ℂ) *
                    e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ := by
        calc ∑ i ∈ Finset.range J, ∑ j ∈ Finset.range T,
                ∑ a ∈ nonTenFreqs k \ majorArcFreqs k (200 * k ^ (100 * 10 + 1000)),
                  F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
                    ‖∑ m ∈ Finset.Icc 1 (M_max_ij i j), ∑ n ∈ I_sub i j,
                      ((if m ∈ I_M then a_M m else 0 : ℝ) : ℂ) * (b_N n : ℂ) *
                        e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖
            = ∑ i ∈ Finset.range J, ∑ a ∈ nonTenFreqs k \ majorArcFreqs k (200 * k ^ (100 * 10 + 1000)),
                ∑ j ∈ Finset.range T,
                  F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
                    ‖∑ m ∈ Finset.Icc 1 (M_max_ij i j), ∑ n ∈ I_sub i j,
                      ((if m ∈ I_M then a_M m else 0 : ℝ) : ℂ) * (b_N n : ℂ) *
                        e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a ∈ nonTenFreqs k \ majorArcFreqs k (200 * k ^ (100 * 10 + 1000)),
                ∑ i ∈ Finset.range J, ∑ j ∈ Finset.range T,
                  F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
                    ‖∑ m ∈ Finset.Icc 1 (M_max_ij i j), ∑ n ∈ I_sub i j,
                      ((if m ∈ I_M then a_M m else 0 : ℝ) : ℂ) * (b_N n : ℂ) *
                        e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun a _ => by simp_rw [← Finset.mul_sum]
      rw [hcomm]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [hFT_rect a]
      refine mul_le_mul_of_nonneg_left ?_ (F10_nonneg _ _ _)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    refine hstep_tri.trans ?_
    have hper_ij : ∀ i ∈ Finset.range J, ∀ j ∈ Finset.range T,
        ∑ a ∈ nonTenFreqs k \ majorArcFreqs k (200 * k ^ (100 * 10 + 1000)),
          F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
            ‖∑ m ∈ Finset.Icc 1 (M_max_ij i j), ∑ n ∈ I_sub i j,
              ((if m ∈ I_M then a_M m else 0 : ℝ) : ℂ) * (b_N n : ℂ) *
                e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
          C_B ^ 2 * (((10 ^ k : ℕ) : ℝ) / (k : ℝ) ^ 10) := by
      intro i _ j _
      by_cases hne : (I_sub i j).Nonempty
      · rcases hne with ⟨n₀, hn₀⟩
        have hn₀N := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₀).1).1
        have hNmax_ge : X ^ ((36005 : ℝ) / 100000) ≤ (N_max_ij i j : ℝ) := by
          have h1 : n₀ ≤ N_max_ij i j := by
            dsimp [N_max_ij]
            exact le_min (hI_N_bounds n₀ hn₀N).2 (Finset.mem_filter.mp hn₀).2.2.le
          exact (hN n₀ hn₀N).1.trans (by exact_mod_cast h1)
        have hNmax_le : (N_max_ij i j : ℝ) ≤ X ^ ((42495 : ℝ) / 100000) :=
          (by exact_mod_cast min_le_left _ _ : (N_max_ij i j : ℝ) ≤ (N_hi : ℝ)).trans hN_hi_le
        have hNmax_pos : 1 ≤ N_max_ij i j := by
          have : 1 ≤ n₀ := le_trans hN_lo_pos (hI_N_bounds n₀ hn₀N).1
          have : n₀ ≤ N_max_ij i j := le_min (hI_N_bounds n₀ hn₀N).2 (Finset.mem_filter.mp hn₀).2.2.le
          omega
        have hMmax_ge1 : 1 ≤ M_max_ij i j := by
          dsimp [M_max_ij]
          have hltX : (N_max_ij i j : ℝ) < X / 2 := by
            have hX1 : (1 : ℝ) ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
            have h45 : X ^ ((45 : ℝ) / 100) ≤ X := by
              calc X ^ ((45 : ℝ) / 100) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
                _ = X := Real.rpow_one X
            linarith [hX_45]
          have hlt_nat : N_max_ij i j ≤ 10 ^ k - 1 := by
            have h2 : 2 * (N_max_ij i j : ℝ) < X := by linarith
            have h2n : 2 * N_max_ij i j < 10 ^ k := by dsimp [X] at h2; exact_mod_cast h2
            omega
          exact Nat.div_pos hlt_nat hNmax_pos
        have hCB_ne : (C_B : ℂ) ≠ 0 := by exact_mod_cast (show C_B ≠ 0 by linarith)
        have hbox := hminor_box 1 (M_max_ij i j) (N_max_ij i j) (I_sub i j)
          (fun m => ((if m ∈ I_M then a_M m else 0) / C_B : ℝ)) (fun n => (b_N n / C_B : ℝ))
          le_rfl hMmax_ge1 hNmax_ge hNmax_le
          (by
            have h1 : (M_max_ij i j - 1 + 1) * N_max_ij i j ≤ 10 ^ k := by
              rw [Nat.sub_add_cancel hMmax_ge1]
              exact (Nat.div_mul_le_self (10 ^ k - 1) (N_max_ij i j)).trans (Nat.sub_le _ 1)
            have h1R : ((M_max_ij i j - 1 + 1 : ℕ) : ℝ) * (N_max_ij i j : ℝ) ≤ X := by
              dsimp [X]; exact_mod_cast h1
            have hXnn : 0 ≤ X := by dsimp [X]; positivity
            linarith)
          (fun n hn => by
            have hnN := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
            exact ⟨le_trans hN_lo_pos (hI_N_bounds n hnN).1,
              le_min (hI_N_bounds n hnN).2 (Finset.mem_filter.mp hn).2.2.le⟩)
          (fun m hm n hn => by
            have hmle := (Finset.mem_Icc.mp hm).2
            have hnN := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
            have hnle : n ≤ N_max_ij i j := le_min (hI_N_bounds n hnN).2 (Finset.mem_filter.mp hn).2.2.le
            have hmul : m * n ≤ M_max_ij i j * N_max_ij i j := Nat.mul_le_mul hmle hnle
            have hdiv : M_max_ij i j * N_max_ij i j ≤ 10 ^ k - 1 := Nat.div_mul_le_self (10 ^ k - 1) (N_max_ij i j)
            have h10k1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
            omega)
          (fun m _ => by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < C_B),
              div_le_one (by linarith)]
            split_ifs with hmM
            · exact (hM m hmM).2.2
            · simp; linarith)
          (fun n hn => by
            have hnN := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
            rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < C_B),
              div_le_one (by linarith)]
            exact (hN n hnN).2.2.2)
        have hmul := mul_le_mul_of_nonneg_left hbox (show (0 : ℝ) ≤ C_B ^ 2 by positivity)
        rw [Finset.mul_sum] at hmul
        refine (Finset.sum_le_sum fun a _ => ?_).trans hmul
        have hrew : (∑ m ∈ Finset.Icc 1 (M_max_ij i j), ∑ n ∈ I_sub i j,
              ((if m ∈ I_M then a_M m else 0 : ℝ) : ℂ) * (b_N n : ℂ) *
                e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))) =
            ((C_B ^ 2 : ℝ) : ℂ) * (∑ m ∈ Finset.Icc 1 (M_max_ij i j), ∑ n ∈ I_sub i j,
              (((if m ∈ I_M then a_M m else 0) / C_B : ℝ) : ℂ) * ((b_N n / C_B : ℝ) : ℂ) *
                e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
          push_cast; field_simp [hCB_ne]
        rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact le_of_eq (by ring)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp only [Finset.sum_empty, Finset.sum_const_zero, norm_zero, mul_zero]
        positivity
    calc ∑ i ∈ Finset.range J, ∑ j ∈ Finset.range T, _
        ≤ ∑ _i ∈ Finset.range J, ∑ _j ∈ Finset.range T, (C_B ^ 2 * (((10 ^ k : ℕ) : ℝ) / (k : ℝ) ^ 10)) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hper_ij i hi j hj
      _ = ((J * T : ℕ) : ℝ) * (C_B ^ 2 * (((10 ^ k : ℕ) : ℝ) / (k : ℝ) ^ 10)) := by
          simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]; ring
      _ ≤ ((k * 10 ^ t : ℕ) : ℝ) * (C_B ^ 2 * (((10 ^ k : ℕ) : ℝ) / (k : ℝ) ^ 10)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right T hJ_le) (by positivity)
      _ = ((k * 10 ^ t : ℕ) : ℝ) * C_B ^ 2 * (((10 ^ k : ℕ) : ℝ) / (k : ℝ) ^ 10) := by ring
  exact ⟨c_box, c_tail, hsum_split, htail_supp, habs_both (fun m n => ¬ inBox m n),
    habs_both inBox, hmed_bd, hminor_bd⟩

end BilinearPieces

end Maynard2019PrimesMissingDecimalDigit
