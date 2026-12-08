import Mathlib
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Cuts.Taske724d7d203de1af512de02c5
import Conjectures.Goldbach.FixedTargetTwoSidedPrimitiveChen.SmallPrimeSieve
import Conjectures.Goldbach.FixedTargetTwoSidedPrimitiveChen.ProductBVBounds

/-!
# Two-Sided Primitive Chen: Term 2 Upper Bound

Proves `term2_upper`:
```
  ∑ q ∈ (Icc (zM N) (yM N)).filter (fun q => q.Prime ∧ ¬ q ∣ N), (sliceSet K0 N q).card
    ≤ (1 + slack) * a2 * ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) / Real.log (Mof N : ℝ)
```
by combining the Brun upper sieve `B₁` on `P₁`, the Rosser-Iwaniec upper sieve `B₂` on
`P₂(u_q)` (`A2Upper.upper_general` for `s_q ≥ 3/2` and `CtsThreeHalves.upper_at_three_halves`
for `s_q < 3/2`), the 3-way injective BV remainder bound, and `A2B.a2b`.
-/

namespace TwoSidedPrimitiveChen

open scoped BigOperators
open Finset Filter Topology
open Classical
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple
open GoldbachRoughFifth
open OAI.LargePrimeGaps

/-- Helper: `Mof N → ∞` as `N → ∞`. -/
lemma tendsto_Mof_atTop : Tendsto Mof atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨2 * b + 3, fun N hN => by unfold Mof; omega⟩

/-- Helper: `log (zM N) / log (Mof N) → 1 / 8` and `log (yM N) / log (Mof N) → 1 / 3`. -/
lemma tendsto_log_zM_yM_div_log_Mof :
    Tendsto (fun N : ℕ => Real.log (zM N : ℝ) / Real.log (Mof N : ℝ)) atTop (nhds (1 / 8 : ℝ)) ∧
    Tendsto (fun N : ℕ => Real.log (yM N : ℝ) / Real.log (Mof N : ℝ)) atTop (nhds (1 / 3 : ℝ)) := by
  have hM_real : Tendsto (fun N : ℕ => (Mof N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_Mof_atTop
  have hlogM : Tendsto (fun N : ℕ => Real.log (Mof N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hM_real
  have hinv_logM : Tendsto (fun N : ℕ => Real.log 2 / Real.log (Mof N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlogM
  have hz : Tendsto (fun N : ℕ => Real.log (zM N : ℝ) / Real.log (Mof N : ℝ)) atTop (nhds (1 / 8 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (1 / 8 : ℝ))
      (h := fun N => (1 / 8 : ℝ) + Real.log 2 / Real.log (Mof N : ℝ))
      tendsto_const_nhds (by simpa using tendsto_const_nhds.add hinv_logM) ?_ ?_
    · filter_upwards [tendsto_Mof_atTop.eventually_ge_atTop 100] with N hM
      have hM1 : (1 : ℝ) < (Mof N : ℝ) := by exact_mod_cast (by omega : 1 < Mof N)
      have hlogM_pos : 0 < Real.log (Mof N : ℝ) := Real.log_pos hM1
      have hge : (Mof N : ℝ) ^ (1 / 8 : ℝ) ≤ (zM N : ℝ) := Nat.le_ceil _
      have hlog : (1 / 8 : ℝ) * Real.log (Mof N : ℝ) ≤ Real.log (zM N : ℝ) := by
        rw [← Real.log_rpow (by positivity)]
        exact Real.log_le_log (by positivity) hge
      exact (le_div_iff₀ hlogM_pos).mpr hlog
    · filter_upwards [tendsto_Mof_atTop.eventually_ge_atTop 1000] with N hM
      have hM1 : (1 : ℝ) < (Mof N : ℝ) := by exact_mod_cast (by omega : 1 < Mof N)
      have hlogM_pos : 0 < Real.log (Mof N : ℝ) := Real.log_pos hM1
      have hM18 : (1 : ℝ) ≤ (Mof N : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hM1.le (by norm_num)
      have hle : (zM N : ℝ) ≤ 2 * (Mof N : ℝ) ^ (1 / 8 : ℝ) := by
        unfold zM Taske724d7d203de1af512de02c5_z
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (Mof N : ℝ) ^ (1 / 8 : ℝ))]
      have hlog : Real.log (zM N : ℝ) ≤ (1 / 8 : ℝ) * Real.log (Mof N : ℝ) + Real.log 2 := by
        calc Real.log (zM N : ℝ)
            ≤ Real.log (2 * (Mof N : ℝ) ^ (1 / 8 : ℝ)) :=
              Real.log_le_log (lt_of_lt_of_le (by positivity) (Nat.le_ceil _)) hle
          _ = Real.log 2 + Real.log ((Mof N : ℝ) ^ (1 / 8 : ℝ)) :=
              Real.log_mul (by norm_num) (by positivity)
          _ = (1 / 8 : ℝ) * Real.log (Mof N : ℝ) + Real.log 2 := by
              rw [Real.log_rpow (by positivity)]; ring
      rw [div_le_iff₀ hlogM_pos]
      have hmul : ((1 / 8 : ℝ) + Real.log 2 / Real.log (Mof N : ℝ)) * Real.log (Mof N : ℝ) =
          (1 / 8 : ℝ) * Real.log (Mof N : ℝ) + Real.log 2 := by
        field_simp [hlogM_pos.ne']
      linarith
  have hy : Tendsto (fun N : ℕ => Real.log (yM N : ℝ) / Real.log (Mof N : ℝ)) atTop (nhds (1 / 3 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N => (1 / 3 : ℝ) - Real.log 2 / Real.log (Mof N : ℝ))
      (h := fun _ => (1 / 3 : ℝ))
      (by simpa using tendsto_const_nhds.sub hinv_logM) tendsto_const_nhds ?_ ?_
    · filter_upwards [tendsto_Mof_atTop.eventually_ge_atTop 1000] with N hM
      have hM1 : (1 : ℝ) < (Mof N : ℝ) := by exact_mod_cast (by omega : 1 < Mof N)
      have hlogM_pos : 0 < Real.log (Mof N : ℝ) := Real.log_pos hM1
      have hM13 : (2 : ℝ) ≤ (Mof N : ℝ) ^ (1 / 3 : ℝ) := by
        have h : (2 : ℝ) ^ (3 : ℕ) ≤ (1000 : ℝ) := by norm_num
        have h1000 : (1000 : ℝ) ≤ (Mof N : ℝ) := by exact_mod_cast hM
        have h' := Real.rpow_le_rpow (by positivity) (h.trans h1000) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h'
      have hge : (1 / 2 : ℝ) * (Mof N : ℝ) ^ (1 / 3 : ℝ) ≤ (yM N : ℝ) := by
        unfold yM Taske724d7d203de1af512de02c5_root
        linarith [Nat.lt_floor_add_one ((Mof N : ℝ) ^ (1 / 3 : ℝ))]
      have hlog : (1 / 3 : ℝ) * Real.log (Mof N : ℝ) - Real.log 2 ≤ Real.log (yM N : ℝ) := by
        calc (1 / 3 : ℝ) * Real.log (Mof N : ℝ) - Real.log 2
            = Real.log ((1 / 2 : ℝ) * (Mof N : ℝ) ^ (1 / 3 : ℝ)) := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by positivity),
                Real.log_div one_ne_zero (by norm_num), Real.log_one]; ring
          _ ≤ Real.log (yM N : ℝ) := Real.log_le_log (by positivity) hge
      rw [le_div_iff₀ hlogM_pos]
      have hmul : ((1 / 3 : ℝ) - Real.log 2 / Real.log (Mof N : ℝ)) * Real.log (Mof N : ℝ) =
          (1 / 3 : ℝ) * Real.log (Mof N : ℝ) - Real.log 2 := by
        field_simp [hlogM_pos.ne']
      linarith
    · filter_upwards [tendsto_Mof_atTop.eventually_ge_atTop 1000] with N hM
      have hM1 : (1 : ℝ) < (Mof N : ℝ) := by exact_mod_cast (by omega : 1 < Mof N)
      have hlogM_pos : 0 < Real.log (Mof N : ℝ) := Real.log_pos hM1
      have hle : (yM N : ℝ) ≤ (Mof N : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      have hy_pos : (0 : ℝ) < (yM N : ℝ) := by
        unfold yM Taske724d7d203de1af512de02c5_root
        have h1 : (1 : ℝ) ≤ (Mof N : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hM1.le (by norm_num)
        have : 1 ≤ ⌊(Mof N : ℝ) ^ (1 / 3 : ℝ)⌋₊ := Nat.le_floor h1
        exact_mod_cast (show 0 < ⌊(Mof N : ℝ) ^ (1 / 3 : ℝ)⌋₊ by omega)
      have hlog : Real.log (yM N : ℝ) ≤ (1 / 3 : ℝ) * Real.log (Mof N : ℝ) := by
        rw [← Real.log_rpow (by positivity)]
        exact Real.log_le_log hy_pos hle
      exact (div_le_iff₀ hlogM_pos).mpr hlog
  exact ⟨hz, hy⟩

/-- Asymptotic convergence of the `A2B.a2b` log factor to `Taske724d7d203de1af512de02c5_a2`. -/
lemma tendsto_a2_factor :
    Tendsto (fun N : ℕ =>
      2 * Real.exp Real.eulerMascheroniConstant *
        (Real.log (zM N : ℝ) / Real.log ((Mof N : ℝ) ^ (499 / 1000 : ℝ))) *
        Real.log (Real.log (yM N : ℝ) * (Real.log ((Mof N : ℝ) ^ (499 / 1000 : ℝ)) - Real.log (zM N : ℝ)) /
          (Real.log (zM N : ℝ) * (Real.log ((Mof N : ℝ) ^ (499 / 1000 : ℝ)) - Real.log (yM N : ℝ)))))
      atTop (nhds Taske724d7d203de1af512de02c5_a2) := by
  obtain ⟨hz, hy⟩ := tendsto_log_zM_yM_div_log_Mof
  -- Rewrite in terms of `az N = log(zM N)/log(Mof N)` and `ay N = log(yM N)/log(Mof N)`
  let az : ℕ → ℝ := fun N => Real.log (zM N : ℝ) / Real.log (Mof N : ℝ)
  let ay : ℕ → ℝ := fun N => Real.log (yM N : ℝ) / Real.log (Mof N : ℝ)
  have heq : (fun N : ℕ =>
      2 * Real.exp Real.eulerMascheroniConstant *
        (Real.log (zM N : ℝ) / Real.log ((Mof N : ℝ) ^ (499 / 1000 : ℝ))) *
        Real.log (Real.log (yM N : ℝ) * (Real.log ((Mof N : ℝ) ^ (499 / 1000 : ℝ)) - Real.log (zM N : ℝ)) /
          (Real.log (zM N : ℝ) * (Real.log ((Mof N : ℝ) ^ (499 / 1000 : ℝ)) - Real.log (yM N : ℝ)))))
      =ᶠ[atTop]
      (fun N : ℕ =>
        2 * Real.exp Real.eulerMascheroniConstant *
          (az N / (499 / 1000 : ℝ)) *
          Real.log (ay N * ((499 / 1000 : ℝ) - az N) / (az N * ((499 / 1000 : ℝ) - ay N)))) := by
    filter_upwards [tendsto_Mof_atTop.eventually_ge_atTop 100] with N hM
    have hMpos : (0 : ℝ) < (Mof N : ℝ) := by exact_mod_cast (by omega : 0 < Mof N)
    have hlogM_ne : Real.log (Mof N : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < Mof N))).ne'
    rw [Real.log_rpow hMpos]
    dsimp [az, ay]
    have h1 : Real.log (zM N : ℝ) / ((499 / 1000 : ℝ) * Real.log (Mof N : ℝ)) =
        Real.log (zM N : ℝ) / Real.log (Mof N : ℝ) / (499 / 1000 : ℝ) := by ring
    have h2 : Real.log (yM N : ℝ) * ((499 / 1000 : ℝ) * Real.log (Mof N : ℝ) - Real.log (zM N : ℝ)) /
          (Real.log (zM N : ℝ) * ((499 / 1000 : ℝ) * Real.log (Mof N : ℝ) - Real.log (yM N : ℝ))) =
        Real.log (yM N : ℝ) / Real.log (Mof N : ℝ) * ((499 / 1000 : ℝ) - Real.log (zM N : ℝ) / Real.log (Mof N : ℝ)) /
          (Real.log (zM N : ℝ) / Real.log (Mof N : ℝ) * ((499 / 1000 : ℝ) - Real.log (yM N : ℝ) / Real.log (Mof N : ℝ))) := by
      field_simp [hlogM_ne]
    rw [h1, h2]
  refine Tendsto.congr' heq.symm ?_
  have harg : Tendsto (fun N : ℕ =>
      ay N * ((499 / 1000 : ℝ) - az N) / (az N * ((499 / 1000 : ℝ) - ay N)))
      atTop (nhds ((1 / 3 : ℝ) * ((499 / 1000 : ℝ) - 1 / 8) / ((1 / 8 : ℝ) * ((499 / 1000 : ℝ) - 1 / 3)))) := by
    refine Tendsto.div ?_ ?_ (by norm_num)
    · exact hy.mul (tendsto_const_nhds.sub hz)
    · exact hz.mul (tendsto_const_nhds.sub hy)
  have hlog_arg := (Real.continuousAt_log (by norm_num)).tendsto.comp harg
  have hfull := ((tendsto_const_nhds (x := 2 * Real.exp Real.eulerMascheroniConstant)).mul
    (hz.div_const (499 / 1000 : ℝ))).mul hlog_arg
  have hlim_eq : 2 * Real.exp Real.eulerMascheroniConstant * ((1 / 8 : ℝ) / (499 / 1000 : ℝ)) *
      Real.log ((1 / 3 : ℝ) * ((499 / 1000 : ℝ) - 1 / 8) / ((1 / 8 : ℝ) * ((499 / 1000 : ℝ) - 1 / 3))) =
      Taske724d7d203de1af512de02c5_a2 := by
    unfold Taske724d7d203de1af512de02c5_a2 Taske724d7d203de1af512de02c5_slack
    have harg_eq : (1 / 3 : ℝ) * ((499 / 1000 : ℝ) - 1 / 8) / ((1 / 8 : ℝ) * ((499 / 1000 : ℝ) - 1 / 3)) =
        (8 / 3 : ℝ) * (3 - 8 * (1 / 1000 : ℝ)) / (4 / 3 - 8 * (1 / 1000 : ℝ)) := by norm_num
    rw [harg_eq]
    ring
  rw [← hlim_eq]
  simpa only [Function.comp_apply, az, ay] using hfull

/-- Per-prime `V2` conversion when `zq ≤ zM N` using `exists_goldbach_inverse_interval_bound`. -/
lemma V2_ratio_le_of_le {K0 : ℝ} {N zq : ℕ} (hy2 : 2 ≤ y0 K0 N) (hyzq : y0 K0 N < zq)
    (hzq_le : zq ≤ zM N) (Kinv : ℝ)
    (hinv : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 2 < p) →
      ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ → (∀ p ∈ s, z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂) →
        (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤ Real.log z₂ / Real.log z₁ * (1 + Kinv / Real.log z₁)) :
    V2 K0 N zq ≤ V2 K0 N (zM N) * (Real.log (zM N : ℝ) / Real.log (zq : ℝ) * (1 + Kinv / Real.log (zq : ℝ))) := by
  have hsub : P2 K0 N zq ⊆ P2 K0 N (zM N) := by
    intro r hr
    obtain ⟨hI, hP, hnotN⟩ := Finset.mem_filter.mp hr
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo, lt_of_lt_of_le hhi hzq_le⟩, hP, hnotN⟩
  let Sdiff := P2 K0 N (zM N) \ P2 K0 N zq
  have hprod_split : V2 K0 N (zM N) = V2 K0 N zq * ∏ r ∈ Sdiff, (1 - 1 / ((r : ℝ) - 1)) := by
    unfold V2
    rw [← Finset.prod_sdiff hsub, mul_comm]
  have hSdiff_pos : 0 < ∏ r ∈ Sdiff, (1 - 1 / ((r : ℝ) - 1)) := by
    refine Finset.prod_pos fun r hr => ?_
    have hrP2 := (Finset.mem_sdiff.mp hr).1
    have hgt := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hrP2).1).1
    have h3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 3 ≤ r by omega)
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hV2_eq : V2 K0 N zq = V2 K0 N (zM N) * ∏ r ∈ Sdiff, (1 - 1 / ((r : ℝ) - 1))⁻¹ := by
    rw [hprod_split, Finset.prod_inv_distrib, mul_assoc, mul_inv_cancel₀ hSdiff_pos.ne', mul_one]
  rw [hV2_eq]
  refine mul_le_mul_of_nonneg_left ?_ (V2_pos K0 N (zM N) hy2).le
  refine hinv Sdiff ?_ (zq : ℝ) (zM N : ℝ) (by exact_mod_cast (by omega : 2 ≤ zq))
    (by exact_mod_cast hzq_le) ?_
  · intro r hr
    have hrP2 := (Finset.mem_sdiff.mp hr).1
    have hP := (Finset.mem_filter.mp hrP2).2.1
    have hgt := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hrP2).1).1
    exact ⟨hP, by omega⟩
  · intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hI1, hP1, hN1⟩ := Finset.mem_filter.mp hr1
    obtain ⟨hlo1, hhi1⟩ := Finset.mem_Ioo.mp hI1
    have hr_ge : zq ≤ r := by
      by_contra hlt
      exact hr2 (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo1, by omega⟩, hP1, hN1⟩)
    exact ⟨by exact_mod_cast hr_ge, by exact_mod_cast hhi1⟩

/-- Helper: eventual scale bounds for `term2_upper`. -/
private lemma term2_scales_eventually (K0 : ℝ) (hK0 : 100 ≤ K0)
    (D0_gen D0_32 : ℕ) (Kinv : ℝ) (hKinv : 1 < Kinv) :
    let sl := Taske724d7d203de1af512de02c5_slack
    ∀ᶠ N : ℕ in atTop,
      (max D0_gen D0_32 : ℝ) + 10 ≤ (Mof N : ℝ) ^ (1 / 7 : ℝ) ∧
      (y0 K0 N : ℝ) + 10 ≤ (Mof N : ℝ) ^ (2 / 21 : ℝ) ∧
      (N : ℝ) ^ (4992 / 10000 : ℝ) ≤ ((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ) ∧
      (1 + Kinv / ((2 / 21 : ℝ) * Real.log (Mof N : ℝ))) ≤ 1 + sl / 50 ∧
      (1 - sl / 100) * Real.log (Mof N : ℝ) ≤ Real.log ((N / 3 : ℕ) : ℝ) ∧
      Real.log 2 / ((1 / 7 : ℝ) * Real.log (Mof N : ℝ)) ≤ sl / 100 ∧
      Real.log (Mof N : ℝ) ≤ 10 * Real.log (zM N : ℝ) := by
  set sl := Taske724d7d203de1af512de02c5_slack
  have hsl : 0 < sl := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hM_real : Tendsto (fun N : ℕ => (Mof N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_Mof_atTop
  have hlogM : Tendsto (fun N : ℕ => Real.log (Mof N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hM_real
  have hM17 : ∀ᶠ N : ℕ in atTop, (max D0_gen D0_32 : ℝ) + 10 ≤ (Mof N : ℝ) ^ (1 / 7 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).comp hM_real).eventually_ge_atTop _
  have hy0_small : ∀ᶠ N : ℕ in atTop, (y0 K0 N : ℝ) + 10 ≤ (Mof N : ℝ) ^ (2 / 21 : ℝ) := by
    have ho := eventually_log_rpow_le_rpow (1 : ℝ) (s := (1 / 21 : ℝ)) (by norm_num)
    have hbig : ∀ᶠ N : ℕ in atTop, 4 * K0 + 20 ≤ (Mof N : ℝ) ^ (1 / 21 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 21)).comp hM_real).eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop 1000, hlog.eventually_ge_atTop 2,
      hM_real.eventually ho, hbig] with N hN hlog2 hoM hbigM
    have hMpos : (0 : ℝ) < (Mof N : ℝ) := by unfold Mof; exact_mod_cast (by omega : 0 < 2 * N / 3)
    have hlog_NM : Real.log (N : ℝ) ≤ 2 * Real.log (Mof N : ℝ) := by
      have hle : (N : ℝ) ≤ (Mof N : ℝ) ^ (2 : ℕ) := by
        unfold Mof
        have h1 : N ≤ 2 * (2 * N / 3) := by omega
        have h2 : 10 ≤ 2 * N / 3 := by omega
        have h1R : (N : ℝ) ≤ 2 * ((2 * N / 3 : ℕ) : ℝ) := by exact_mod_cast h1
        have h2R : (10 : ℝ) ≤ ((2 * N / 3 : ℕ) : ℝ) := by exact_mod_cast h2
        nlinarith
      calc Real.log (N : ℝ) ≤ Real.log ((Mof N : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by positivity) hle
        _ = 2 * Real.log (Mof N : ℝ) := by rw [Real.log_pow]; norm_num
    have hy0_le : (y0 K0 N : ℝ) + 10 ≤ (4 * K0 + 20) * Real.log (Mof N : ℝ) := by
      unfold y0
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ K0 * Real.log (N : ℝ) by positivity)
      have hlogM1 : 1 ≤ Real.log (Mof N : ℝ) := by linarith
      nlinarith
    have hM121 : Real.log (Mof N : ℝ) ≤ (Mof N : ℝ) ^ (1 / 21 : ℝ) := by
      simpa [Real.rpow_one] using hoM
    have hsp : (Mof N : ℝ) ^ (2 / 21 : ℝ) = (Mof N : ℝ) ^ (1 / 21 : ℝ) * (Mof N : ℝ) ^ (1 / 21 : ℝ) := by
      rw [← Real.rpow_add hMpos]; norm_num
    calc (y0 K0 N : ℝ) + 10 ≤ (4 * K0 + 20) * Real.log (Mof N : ℝ) := hy0_le
      _ ≤ (Mof N : ℝ) ^ (1 / 21 : ℝ) * (Mof N : ℝ) ^ (1 / 21 : ℝ) :=
          mul_le_mul hbigM hM121 (by linarith) (by positivity)
      _ = (Mof N : ℝ) ^ (2 / 21 : ℝ) := hsp.symm
  have hN0004 : ∀ᶠ N : ℕ in atTop, (10 : ℝ) ≤ (N : ℝ) ^ (4 / 10000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 10000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlogM_big : ∀ᶠ N : ℕ in atTop,
      max (50 * Kinv / ((2 / 21 : ℝ) * sl))
        (max (100 * Real.log 2 / ((1 / 7 : ℝ) * sl)) (200 * Real.log 2 / sl)) ≤
        Real.log (Mof N : ℝ) := hlogM.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 10000, hM17, hy0_small, hN0004, hlogM_big,
    tendsto_log_zM_yM_div_log_Mof.1.eventually (Ioi_mem_nhds (by norm_num : (1 / 10 : ℝ) < 1 / 8))]
    with N hN h17 hy0s h0004 hLM hlogz10
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hLM_pos : 0 < Real.log (Mof N : ℝ) :=
    Real.log_pos (by unfold Mof; exact_mod_cast (by omega : 1 < 2 * N / 3))
  have hthird : (N : ℝ) ^ (4992 / 10000 : ℝ) ≤ ((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ) := by
    have h1 : (N : ℝ) / 4 ≤ ((N / 3 : ℕ) : ℝ) := by
      have : N ≤ 4 * (N / 3) := by omega
      have hR : (N : ℝ) ≤ 4 * ((N / 3 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h2 : ((N : ℝ) / 4) ^ (4996 / 10000 : ℝ) =
        (1 / 4 : ℝ) ^ (4996 / 10000 : ℝ) * (N : ℝ) ^ (4996 / 10000 : ℝ) := by
      rw [show (N : ℝ) / 4 = (1 / 4 : ℝ) * (N : ℝ) by ring, Real.mul_rpow (by positivity) hNpos.le]
    have h4inv : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (4996 / 10000 : ℝ) := by
      have h : (1 / 4 : ℝ) ^ (1 : ℝ) ≤ (1 / 4 : ℝ) ^ (4996 / 10000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      simpa using h
    have hsplit : (N : ℝ) ^ (4996 / 10000 : ℝ) =
        (N : ℝ) ^ (4 / 10000 : ℝ) * (N : ℝ) ^ (4992 / 10000 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have h3 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 4996 / 10000)
    have h4 : (N : ℝ) ^ (4992 / 10000 : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (4996 / 10000 : ℝ) := by
      rw [hsplit]; nlinarith [Real.rpow_nonneg hNpos.le (4992 / 10000 : ℝ)]
    have h5 : (1 / 4 : ℝ) * (N : ℝ) ^ (4996 / 10000 : ℝ) ≤
        (1 / 4 : ℝ) ^ (4996 / 10000 : ℝ) * (N : ℝ) ^ (4996 / 10000 : ℝ) :=
      mul_le_mul_of_nonneg_right h4inv (by positivity)
    linarith [h4.trans (h5.trans (h2 ▸ h3))]
  have hKinv_ok : 1 + Kinv / ((2 / 21 : ℝ) * Real.log (Mof N : ℝ)) ≤ 1 + sl / 50 := by
    have h1 : 50 * Kinv / ((2 / 21 : ℝ) * sl) ≤ Real.log (Mof N : ℝ) := (le_max_left _ _).trans hLM
    have h2 : Kinv / ((2 / 21 : ℝ) * Real.log (Mof N : ℝ)) ≤ sl / 50 := by
      rw [div_le_iff₀ (by positivity)]
      have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 / 21 : ℝ) * sl)).mp h1
      linarith
    linarith
  have hlog3_ok : (1 - sl / 100) * Real.log (Mof N : ℝ) ≤ Real.log ((N / 3 : ℕ) : ℝ) := by
    have h1 : 200 * Real.log 2 / sl ≤ Real.log (Mof N : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hLM)
    have h2 : 2 * Real.log 2 ≤ (sl / 100) * Real.log (Mof N : ℝ) := by
      have h3 := (div_le_iff₀ hsl).mp h1; linarith
    have hM_le : (Mof N : ℝ) ≤ 4 * ((N / 3 : ℕ) : ℝ) := by
      unfold Mof
      have : 2 * N / 3 ≤ 4 * (N / 3) := by omega
      exact_mod_cast this
    have hN3_ne : ((N / 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N / 3 ≠ 0)
    have hlog_le : Real.log (Mof N : ℝ) ≤ 2 * Real.log 2 + Real.log ((N / 3 : ℕ) : ℝ) := by
      calc Real.log (Mof N : ℝ)
          ≤ Real.log (4 * ((N / 3 : ℕ) : ℝ)) :=
            Real.log_le_log (by unfold Mof; exact_mod_cast (by omega : 0 < 2 * N / 3)) hM_le
        _ = Real.log ((2 : ℝ) ^ (2 : ℕ)) + Real.log ((N / 3 : ℕ) : ℝ) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_mul (by norm_num) hN3_ne]
        _ = 2 * Real.log 2 + Real.log ((N / 3 : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
    linarith
  have hlog2_ok : Real.log 2 / ((1 / 7 : ℝ) * Real.log (Mof N : ℝ)) ≤ sl / 100 := by
    have h1 : 100 * Real.log 2 / ((1 / 7 : ℝ) * sl) ≤ Real.log (Mof N : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hLM)
    rw [div_le_iff₀ (by positivity)]
    have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 7 : ℝ) * sl)).mp h1
    linarith
  have hlogz_ok : Real.log (Mof N : ℝ) ≤ 10 * Real.log (zM N : ℝ) := by
    have h1 : (1 / 10 : ℝ) < Real.log (zM N : ℝ) / Real.log (Mof N : ℝ) := hlogz10
    have h2 := (lt_div_iff₀ hLM_pos).mp h1
    linarith
  exact ⟨h17, hy0s, hthird, hKinv_ok, hlog3_ok, hlog2_ok, hlogz_ok⟩

/-- Helper: eventual dominance of Brun tail and BV error for `term2_upper`. -/
private lemma term2_dom_eventually (Cbv c1 cV12 : ℝ) (hCbv : 0 < Cbv) (hc1 : 0 < c1) (hcV12 : 0 < cV12) :
    let sl := Taske724d7d203de1af512de02c5_slack
    let a2 := Taske724d7d203de1af512de02c5_a2
    ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ (-(8 : ℝ)) ≤ (sl / 50) * (c1 * c1 / (Real.log (Real.log (N : ℝ))) ^ 2) ∧
      Cbv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(10 : ℝ)) ≤
        (a2 * sl / 20) * ((Mof N : ℝ) / 2) *
          (cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
  set sl := Taske724d7d203de1af512de02c5_slack
  set a2 := Taske724d7d203de1af512de02c5_a2
  have hsl : 0 < sl := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
  have ha2 : 0 < a2 := by
    dsimp [a2, Taske724d7d203de1af512de02c5_a2]
    have h1 : 0 < Real.log ((8 / 3 : ℝ) * (3 - 8 * Taske724d7d203de1af512de02c5_slack) /
        (4 / 3 - 8 * Taske724d7d203de1af512de02c5_slack)) :=
      Real.log_pos (by unfold Taske724d7d203de1af512de02c5_slack; norm_num)
    have h2 : 0 < 4 - 8 * Taske724d7d203de1af512de02c5_slack := by
      unfold Taske724d7d203de1af512de02c5_slack; norm_num
    positivity
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hL2 : ∀ᶠ N : ℕ in atTop, Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
    filter_upwards [hlog.eventually_ge_atTop 2] with N hN
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hL6 : ∀ᶠ N : ℕ in atTop,
      max (50 / (sl * c1 * c1)) (80 * Cbv / (a2 * sl * cV12)) ≤ (Real.log (N : ℝ)) ^ (6 : ℕ) :=
    ((tendsto_pow_atTop (by norm_num : (6 : ℕ) ≠ 0)).comp hlog).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 1000, hlog.eventually_ge_atTop 2, hll.eventually_ge_atTop 1,
    hL2, hL6] with N hN hlog2 hll1 hll_le h6
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hMge : (N : ℝ) / 4 ≤ (Mof N : ℝ) / 2 := by
    unfold Mof
    have : N ≤ 2 * (2 * N / 3) := by omega
    have hR : (N : ℝ) ≤ 2 * ((2 * N / 3 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h8_le_2 : (Real.log (N : ℝ)) ^ (-(8 : ℝ)) * (Real.log (N : ℝ)) ^ (2 : ℕ) =
      ((Real.log (N : ℝ)) ^ (6 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hLpos.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hne : Real.log (N : ℝ) ≠ 0 := hLpos.ne'
    field_simp [hne]
  have h10_le_2 : (Real.log (N : ℝ)) ^ (-(10 : ℝ)) * (Real.log (N : ℝ)) ^ (2 : ℕ) ≤
      ((Real.log (N : ℝ)) ^ (6 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hLpos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hL1 : 1 ≤ (Real.log (N : ℝ)) ^ (2 : ℕ) := by nlinarith
    have hne : Real.log (N : ℝ) ≠ 0 := hLpos.ne'
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
    calc (Real.log (N : ℝ)) ^ (2 : ℕ)
        = (Real.log (N : ℝ)) ^ (2 : ℕ) * 1 := by ring
      _ ≤ (Real.log (N : ℝ)) ^ (2 : ℕ) * (Real.log (N : ℝ)) ^ (2 : ℕ) := by gcongr
      _ = ((Real.log (N : ℝ)) ^ (6 : ℕ))⁻¹ * (Real.log (N : ℝ)) ^ (10 : ℕ) := by field_simp [hne]
  constructor
  · have hb : ((Real.log (N : ℝ)) ^ (6 : ℕ))⁻¹ ≤ (sl * c1 * c1) / 50 := by
      simpa [inv_div] using inv_anti₀ (show 0 < 50 / (sl * c1 * c1) by positivity) ((le_max_left _ _).trans h6)
    have hll_sq : (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ) ≤ (Real.log (N : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hll_pos.le hll_le 2
    have h1 : (Real.log (N : ℝ)) ^ (-(8 : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ) ≤
        (sl * c1 * c1) / 50 := by
      calc (Real.log (N : ℝ)) ^ (-(8 : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ)
          ≤ (Real.log (N : ℝ)) ^ (-(8 : ℝ)) * (Real.log (N : ℝ)) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_left hll_sq (Real.rpow_nonneg hLpos.le _)
        _ = ((Real.log (N : ℝ)) ^ (6 : ℕ))⁻¹ := h8_le_2
        _ ≤ (sl * c1 * c1) / 50 := hb
    have h2 := (le_div_iff₀ (show 0 < (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ) by positivity)).mpr h1
    linarith [show sl / 50 * (c1 * c1 / (Real.log (Real.log (N : ℝ))) ^ 2) =
      (sl * c1 * c1 / 50) / (Real.log (Real.log (N : ℝ))) ^ 2 by ring]
  · have hb : ((Real.log (N : ℝ)) ^ (6 : ℕ))⁻¹ ≤ (a2 * sl * cV12) / (80 * Cbv) := by
      simpa [inv_div] using inv_anti₀ (show 0 < 80 * Cbv / (a2 * sl * cV12) by positivity)
        ((le_max_right _ _).trans h6)
    have hprod_le : Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) ≤ (Real.log (N : ℝ)) ^ (2 : ℕ) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hll_le hLpos.le
    have h1 : (Real.log (N : ℝ)) ^ (-(10 : ℝ)) * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
        a2 * sl * cV12 / (80 * Cbv) := by
      calc (Real.log (N : ℝ)) ^ (-(10 : ℝ)) * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))
          ≤ (Real.log (N : ℝ)) ^ (-(10 : ℝ)) * (Real.log (N : ℝ)) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg hLpos.le _)
        _ ≤ ((Real.log (N : ℝ)) ^ (6 : ℕ))⁻¹ := h10_le_2
        _ ≤ a2 * sl * cV12 / (80 * Cbv) := hb
    have h2 : Cbv * (Real.log (N : ℝ)) ^ (-(10 : ℝ)) ≤
        (a2 * sl / 80) * (cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
      rw [show (a2 * sl / 80) * (cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) =
        (a2 * sl * cV12 / 80) / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) by ring,
        le_div_iff₀ (by positivity)]
      have hCbv' := mul_le_mul_of_nonneg_left h1 hCbv.le
      have heq : Cbv * (a2 * sl * cV12 / (80 * Cbv)) = a2 * sl * cV12 / 80 := by
        field_simp [hCbv.ne']
      linarith
    calc Cbv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(10 : ℝ))
        = (N : ℝ) * (Cbv * (Real.log (N : ℝ)) ^ (-(10 : ℝ))) := by ring
      _ ≤ (N : ℝ) * ((a2 * sl / 80) * (cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (a2 * sl / 20) * ((N : ℝ) / 4) * (cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by ring
      _ ≤ (a2 * sl / 20) * ((Mof N : ℝ) / 2) * (cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMge (by positivity)) (by positivity)

set_option maxHeartbeats 1600000 in
/-- Term 2 Rosser-Iwaniec upper bound for `∑_{q ∈ [zM, yM], q prime, q ∤ N} (sliceSet K0 N q).card`. -/
theorem term2_upper (K0 : ℝ) (hK0 : 100 ≤ K0) :
    ∀ᶠ N : ℕ in atTop, 12 ∣ N →
      (∑ q ∈ (Finset.Icc (zM N) (yM N)).filter (fun q => q.Prime ∧ ¬ q ∣ N),
        ((sliceSet K0 N q).card : ℝ)) ≤
      (1 + Taske724d7d203de1af512de02c5_slack) * Taske724d7d203de1af512de02c5_a2 *
        ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) / Real.log (Mof N : ℝ) := by
  set sl := Taske724d7d203de1af512de02c5_slack
  set a2 := Taske724d7d203de1af512de02c5_a2
  have hsl : 0 < sl := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
  have ha2 : 0 < a2 := by
    dsimp [a2, Taske724d7d203de1af512de02c5_a2]
    have h1 : 0 < Real.log ((8 / 3 : ℝ) * (3 - 8 * Taske724d7d203de1af512de02c5_slack) /
        (4 / 3 - 8 * Taske724d7d203de1af512de02c5_slack)) :=
      Real.log_pos (by unfold Taske724d7d203de1af512de02c5_slack; norm_num)
    have h2 : 0 < 4 - 8 * Taske724d7d203de1af512de02c5_slack := by
      unfold Taske724d7d203de1af512de02c5_slack; norm_num
    positivity
  obtain ⟨Kloc, hKloc, hlocal⟩ := p2Sieve_local
  obtain ⟨Kinv, hKinv, hinv⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  let ε0 : ℝ := Real.exp Real.eulerMascheroniConstant * sl / 200
  have hε0 : 0 < ε0 := by dsimp [ε0]; positivity
  obtain ⟨D0_gen, hgen⟩ :=
    Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Upper.upper_general hKloc hε0
  obtain ⟨D0_32, h32⟩ :=
    Taske724d7d203de1af512de02c5_chen_A2_upper_aux.CtsThreeHalves.upper_at_three_halves hKloc hε0
  obtain ⟨Cbv, hCbv, hBV⟩ := bv_sum_error_bound K0 hK0
  obtain ⟨c1, hc1, hV1rel⟩ := V1_lower_relative
  obtain ⟨cV12, hcV12, hV12low⟩ := V1_mul_V2_lower K0 hK0
  have ha2b := tendsto_Mof_atTop.eventually
    (Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2B.a2b (sl / 20) (by positivity))
  have ha2_lim : ∀ᶠ N : ℕ in atTop,
      2 * Real.exp Real.eulerMascheroniConstant *
        (Real.log (zM N : ℝ) / Real.log ((Mof N : ℝ) ^ (499 / 1000 : ℝ))) *
        Real.log (Real.log (yM N : ℝ) * (Real.log ((Mof N : ℝ) ^ (499 / 1000 : ℝ)) - Real.log (zM N : ℝ)) /
          (Real.log (zM N : ℝ) * (Real.log ((Mof N : ℝ) ^ (499 / 1000 : ℝ)) - Real.log (yM N : ℝ)))) ≤
        (1 + sl / 20) * a2 := by
    have hlt : a2 < (1 + sl / 20) * a2 := by nlinarith
    exact (tendsto_a2_factor.eventually (Iio_mem_nhds hlt)).mono fun _ h => h.le
  have hscales := term2_scales_eventually K0 hK0 D0_gen D0_32 Kinv hKinv
  have hdom := term2_dom_eventually Cbv c1 cV12 hCbv hc1 hcV12
  filter_upwards [eventually_ge_atTop 10000, scale_order_eventually K0 hK0,
    brun_main_term_error K0 hK0, brun_support_and_class_bounds K0 hK0,
    hV1rel K0 hK0, hV12low, hBV, ha2b, ha2_lim, hscales, hdom]
    with N hN ⟨hy2, hyz, hz3⟩ hbrun hsupp hV1r hV12 hBVN ha2bN ha2lim
      ⟨hM17, hy0s, hthird, hKinv_ok, hlog3_ok, hlog2_ok, hlogz_ok⟩ ⟨hdom1, hdom2⟩ h12
  let Qmid := (Finset.Icc (zM N) (yM N)).filter (fun q => q.Prime ∧ ¬ q ∣ N)
  let Dtot : ℝ := (Mof N : ℝ) ^ (499 / 1000 : ℝ)
  let Dq : ℕ → ℕ := fun q => ⌊Dtot / (q : ℝ)⌋₊
  let uq : ℕ → ℕ := fun q =>
    if (3 / 2 : ℝ) ≤ Real.log (Dq q : ℝ) / Real.log (zM N : ℝ) then zM N
    else ⌈(Dq q : ℝ) ^ (2 / 3 : ℝ)⌉₊
  let wB1 := brunW K0 N (2 * truncT N)
  let wB2 : ℕ → ℕ → ℝ := fun q => upperRosserWeight (P2Prod K0 N (uq q)) (Dq q)
  have hMpos : (0 : ℝ) < (Mof N : ℝ) := by unfold Mof; exact_mod_cast (by omega : 0 < 2 * N / 3)
  have hlogM_pos : 0 < Real.log (Mof N : ℝ) :=
    Real.log_pos (by unfold Mof; exact_mod_cast (by omega : 1 < 2 * N / 3))
  have hz_ge3 : 3 ≤ zM N := by omega
  have hlogz_pos : 0 < Real.log (zM N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < zM N))
  -- Uniform per-`q` facts for `q ∈ Qmid`
  have hq_facts : ∀ q ∈ Qmid,
      (Mof N : ℝ) ^ (1 / 7 : ℝ) ≤ (Dq q : ℝ) ∧
      D0_gen ≤ Dq q ∧ D0_32 ≤ Dq q ∧
      y0 K0 N < uq q ∧ uq q ≤ zM N ∧ uq q < Dq q ∧
      (Real.log (Dtot / (q : ℝ)) * (1 - sl / 100) ≤ Real.log (Dq q : ℝ)) ∧
      ((p2Sieve K0 N (uq q) hy2).mainSum (wB2 q) ≤
        (1 + sl / 10) * (2 * Real.exp Real.eulerMascheroniConstant *
          Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ))) * V2 K0 N (zM N)) := by
    intro q hq
    obtain ⟨hqI, hqP, hqnotN⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_ge_z, hq_le_y⟩ := Finset.mem_Icc.mp hqI
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqP.pos
    have hq_le_M13 : (q : ℝ) ≤ (Mof N : ℝ) ^ (1 / 3 : ℝ) :=
      (show (q : ℝ) ≤ (yM N : ℝ) by exact_mod_cast hq_le_y).trans (Nat.floor_le (by positivity))
    have hq_ge_M18 : (Mof N : ℝ) ^ (1 / 8 : ℝ) ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hq_ge_z)
    have hDtot_div_ge : (Mof N : ℝ) ^ (499 / 1000 - 1 / 3 : ℝ) ≤ Dtot / (q : ℝ) := by
      dsimp [Dtot]
      rw [le_div_iff₀ hq_pos]
      calc (Mof N : ℝ) ^ (499 / 1000 - 1 / 3 : ℝ) * (q : ℝ)
          ≤ (Mof N : ℝ) ^ (499 / 1000 - 1 / 3 : ℝ) * (Mof N : ℝ) ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hq_le_M13 (by positivity)
        _ = (Mof N : ℝ) ^ (499 / 1000 : ℝ) := by rw [← Real.rpow_add hMpos]; ring_nf
    have hM17_le : (Mof N : ℝ) ^ (1 / 7 : ℝ) + 1 ≤ Dtot / (q : ℝ) := by
      have h1 : (Mof N : ℝ) ^ (1 / 7 : ℝ) ≤ (Mof N : ℝ) ^ (499 / 1000 - 1 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by unfold Mof; exact_mod_cast (by omega : 1 ≤ 2 * N / 3))
          (by norm_num)
      --Wait: we need `+ 1`! Notice `499/1000 - 1/3 = 497/3000 > 0.165`, while `1/7 ≈ 0.1428`, diff `> 0.02`!
      -- Even simpler: `(Mof N)^(1/7) ≥ 10`, and `M^(1/7) ≤ (1/2) * M^(499/1000 - 1/3)`?
      -- Actually `M^(499/1000 - 1/3) = M^(1/7) * M^(499/1000 - 1/3 - 1/7)`, and for `M ≥ 6000`, `M^(0.022) ≥ 1.21`,
      -- so `M^(1/7) + 1 ≤ 1.1 * M^(1/7) ≤ M^(499/1000 - 1/3)`!
      have hM6000 : (6000 : ℝ) ≤ (Mof N : ℝ) := by unfold Mof; exact_mod_cast (by omega : 6000 ≤ 2 * N / 3)
      have hM_ge2 : (11 / 10 : ℝ) ≤ (Mof N : ℝ) ^ (499 / 1000 - 1 / 3 - 1 / 7 : ℝ) := by
        have h : (11 / 10 : ℝ) ^ (50 : ℕ) ≤ (6000 : ℝ) := by norm_num
        have h1' := Real.rpow_le_rpow (by positivity) (h.trans hM6000) (by norm_num : (0 : ℝ) ≤ 1 / 50)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((50 : ℕ) : ℝ) * (1 / 50) = 1 by norm_num, Real.rpow_one] at h1'
        exact h1'.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      have hsp : (Mof N : ℝ) ^ (499 / 1000 - 1 / 3 : ℝ) =
          (Mof N : ℝ) ^ (1 / 7 : ℝ) * (Mof N : ℝ) ^ (499 / 1000 - 1 / 3 - 1 / 7 : ℝ) := by
        rw [← Real.rpow_add hMpos]; ring_nf
      have h10 : (10 : ℝ) ≤ (Mof N : ℝ) ^ (1 / 7 : ℝ) := by linarith [show (0 : ℝ) ≤ (max D0_gen D0_32 : ℝ) by positivity]
      nlinarith
    have hDq_ge : (Mof N : ℝ) ^ (1 / 7 : ℝ) ≤ (Dq q : ℝ) := by
      dsimp [Dq]; linarith [Nat.lt_floor_add_one (Dtot / (q : ℝ))]
    have hDq_le : (Dq q : ℝ) ≤ Dtot / (q : ℝ) := Nat.floor_le (by positivity)
    have hDq_ge_D0gen : D0_gen ≤ Dq q := by
      have : (D0_gen : ℝ) ≤ (Dq q : ℝ) :=
        (show (D0_gen : ℝ) ≤ (max D0_gen D0_32 : ℝ) by exact_mod_cast le_max_left _ _).trans (by linarith)
      exact_mod_cast this
    have hDq_ge_D032 : D0_32 ≤ Dq q := by
      have : (D0_32 : ℝ) ≤ (Dq q : ℝ) :=
        (show (D0_32 : ℝ) ≤ (max D0_gen D0_32 : ℝ) by exact_mod_cast le_max_right _ _).trans (by linarith)
      exact_mod_cast this
    have hDq_pos : (0 : ℝ) < (Dq q : ℝ) := lt_of_lt_of_le (by positivity) hDq_ge
    have hlogDq_ge : (1 / 7 : ℝ) * Real.log (Mof N : ℝ) ≤ Real.log (Dq q : ℝ) := by
      rw [← Real.log_rpow hMpos]; exact Real.log_le_log (by positivity) hDq_ge
    have hlogDq_pos : 0 < Real.log (Dq q : ℝ) := lt_of_lt_of_le (by positivity) hlogDq_ge
    have hlogDq_cmp : Real.log (Dtot / (q : ℝ)) * (1 - sl / 100) ≤ Real.log (Dq q : ℝ) := by
      have hDq_half : (1 / 2 : ℝ) * (Dtot / (q : ℝ)) ≤ (Dq q : ℝ) := by
        have h10 : (10 : ℝ) ≤ (Mof N : ℝ) ^ (1 / 7 : ℝ) := by
          linarith [show (0 : ℝ) ≤ (max D0_gen D0_32 : ℝ) by positivity]
        dsimp [Dq]; linarith [Nat.lt_floor_add_one (Dtot / (q : ℝ))]
      have hsub_log : Real.log (Dtot / (q : ℝ)) - Real.log 2 ≤ Real.log (Dq q : ℝ) := by
        calc Real.log (Dtot / (q : ℝ)) - Real.log 2
            = Real.log ((1 / 2 : ℝ) * (Dtot / (q : ℝ))) := by
              rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv]; ring
          _ ≤ Real.log (Dq q : ℝ) := Real.log_le_log (by positivity) hDq_half
      have hlog_le : Real.log (Dtot / (q : ℝ)) ≤ Real.log (Dq q : ℝ) + Real.log 2 := by linarith
      have hlog2_le : Real.log 2 ≤ (sl / 100) * Real.log (Dq q : ℝ) := by
        have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 7 : ℝ) * Real.log (Mof N : ℝ))).mp hlog2_ok
        nlinarith
      dsimp [sl, Taske724d7d203de1af512de02c5_slack] at hlog2_le ⊢
      nlinarith
    have hlogDtot_pos : 0 < Real.log (Dtot / (q : ℝ)) := by
      have h1 : (1 : ℝ) < Dtot / (q : ℝ) := by
        have : (10 : ℝ) ≤ (Mof N : ℝ) ^ (1 / 7 : ℝ) := by
          linarith [show (0 : ℝ) ≤ (max D0_gen D0_32 : ℝ) by positivity]
        linarith
      exact Real.log_pos h1
    -- Check `uq q` bounds and main-term upper bound in BOTH cases!
    have hDq23_ge : (Mof N : ℝ) ^ (2 / 21 : ℝ) ≤ (Dq q : ℝ) ^ (2 / 3 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hDq_ge (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rwa [← Real.rpow_mul hMpos.le, show (1 / 7 : ℝ) * (2 / 3) = 2 / 21 by norm_num] at h
    have hDq_lt_self : (Dq q : ℝ) ^ (2 / 3 : ℝ) + 1 < (Dq q : ℝ) := by
      have h10 : (10 : ℝ) ≤ (Dq q : ℝ) := by
        linarith [show (0 : ℝ) ≤ (max D0_gen D0_32 : ℝ) by positivity]
      have hcub : ((Dq q : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (Dq q : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hDq_pos.le,
          show (2 / 3 : ℝ) * (3 : ℕ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hlt3 : ((Dq q : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) < ((Dq q : ℝ) - 1) ^ (3 : ℕ) := by
        rw [hcub]; nlinarith
      by_contra hge; push Not at hge
      have : ((Dq q : ℝ) - 1) ^ (3 : ℕ) ≤ ((Dq q : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by linarith) (by linarith) 3
      linarith
    have hDtot_div_le : Dtot / (q : ℝ) ≤ (Mof N : ℝ) ^ (374 / 1000 : ℝ) := by
      dsimp [Dtot]
      rw [div_le_iff₀ hq_pos]
      calc (Mof N : ℝ) ^ (499 / 1000 : ℝ)
          = (Mof N : ℝ) ^ (374 / 1000 : ℝ) * (Mof N : ℝ) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_add hMpos]; norm_num
        _ ≤ (Mof N : ℝ) ^ (374 / 1000 : ℝ) * (q : ℝ) :=
            mul_le_mul_of_nonneg_left hq_ge_M18 (by positivity)
    have hsq_le3 : Real.log (Dq q : ℝ) / Real.log (zM N : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hlogz_pos]
      have h1 : Real.log (Dq q : ℝ) ≤ (374 / 1000 : ℝ) * Real.log (Mof N : ℝ) := by
        rw [← Real.log_rpow hMpos]
        exact Real.log_le_log hDq_pos (hDq_le.trans hDtot_div_le)
      have h2 : (1 / 8 : ℝ) * Real.log (Mof N : ℝ) ≤ Real.log (zM N : ℝ) := by
        rw [← Real.log_rpow hMpos]; exact Real.log_le_log (by positivity) (Nat.le_ceil _)
      linarith
    have hmain_and_u : y0 K0 N < uq q ∧ uq q ≤ zM N ∧ uq q < Dq q ∧
        (p2Sieve K0 N (uq q) hy2).mainSum (wB2 q) ≤
          (1 + sl / 10) * (2 * Real.exp Real.eulerMascheroniConstant *
            Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ))) * V2 K0 N (zM N) := by
      by_cases hcase : (3 / 2 : ℝ) ≤ Real.log (Dq q : ℝ) / Real.log (zM N : ℝ)
      · have hu_eq : uq q = zM N := ite_eq_left hcase
        set sq := Real.log (Dq q : ℝ) / Real.log (zM N : ℝ)
        have hsq_pos : 0 < sq := by linarith
        have hpow_z : (Dq q : ℝ) ^ (1 / sq) = (zM N : ℝ) := by
          rw [Real.rpow_def_of_pos hDq_pos]
          have h1 : Real.log (Dq q : ℝ) * (1 / sq) = Real.log (zM N : ℝ) := by
            dsimp [sq]; field_simp [hlogDq_pos.ne', hlogz_pos.ne']
          rw [h1, Real.exp_log (by exact_mod_cast (by omega : 0 < zM N))]
        have hceil_z : ⌈(Dq q : ℝ) ^ (1 / sq)⌉₊ = zM N := by rw [hpow_z, Nat.ceil_natCast]
        have hz_lt_Dq : zM N < Dq q := by
          have hlog_lt : Real.log (zM N : ℝ) < Real.log (Dq q : ℝ) := by
            have := (le_div_iff₀ hlogz_pos).mp hcase; linarith
          have hltR : (zM N : ℝ) < (Dq q : ℝ) :=
            (Real.log_lt_log_iff (by positivity) hDq_pos).mp hlog_lt
          exact_mod_cast hltR
        refine ⟨hu_eq ▸ hyz, hu_eq ▸ le_rfl, hu_eq ▸ hz_lt_Dq, ?_⟩
        have hcut : ∀ p ∈ (p2Sieve K0 N (uq q) hy2).prodPrimes.primeFactors,
            p < ⌈(Dq q : ℝ) ^ (1 / sq)⌉₊ := by
          intro p hp
          change p ∈ (P2Prod K0 N (uq q)).primeFactors at hp
          rw [P2Prod_primeFactors, hu_eq] at hp
          rw [hceil_z]
          exact (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).2
        have h1 := hgen (Dq q) hDq_ge_D0gen (p2Sieve K0 N (uq q) hy2) (hlocal K0 N (uq q) hy2)
          sq hcase hsq_le3 (by rw [hceil_z]; omega) hcut
        rw [hceil_z, hu_eq] at h1
        rw [p2Sieve_suzukiVProduct_eq le_rfl] at h1
        -- Compare `2 * exp γ / sq + ε0` with `(1 + sl / 10) * (2 * exp γ * log zM / log(Dtot / q))`
        have hinv_s : 1 / sq ≤ (Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ))) / (1 - sl / 100) := by
          dsimp [sq]
          rw [one_div_div, le_div_iff₀ (by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num),
            div_mul_eq_mul_div, div_le_div_iff₀ hlogDq_pos hlogDtot_pos]
          have hmul := mul_le_mul_of_nonneg_left hlogDq_cmp hlogz_pos.le
          linarith
        have hε_le : ε0 ≤ (sl / 30) * (2 * Real.exp Real.eulerMascheroniConstant *
            Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ))) := by
          have hDtot_le_M : Real.log (Dtot / (q : ℝ)) ≤ Real.log (Mof N : ℝ) := by
            have hle : Dtot / (q : ℝ) ≤ (Mof N : ℝ) := by
              calc Dtot / (q : ℝ) ≤ (Mof N : ℝ) ^ (374 / 1000 : ℝ) := hDtot_div_le
                _ ≤ (Mof N : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by unfold Mof; exact_mod_cast (by omega : 1 ≤ 2 * N / 3))
                      (by norm_num)
                _ = (Mof N : ℝ) := Real.rpow_one _
            exact Real.log_le_log (by positivity) hle
          have hratio : (1 / 10 : ℝ) ≤ Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ)) := by
            rw [le_div_iff₀ hlogDtot_pos]; linarith
          have hepos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
          have hmul := mul_le_mul_of_nonneg_left hratio
            (show 0 ≤ (sl / 30) * (2 * Real.exp Real.eulerMascheroniConstant) by positivity)
          dsimp [ε0]
          calc Real.exp Real.eulerMascheroniConstant * sl / 200
              ≤ (sl / 30) * (2 * Real.exp Real.eulerMascheroniConstant) * (1 / 10 : ℝ) := by
                have : 0 ≤ Real.exp Real.eulerMascheroniConstant * sl := by positivity
                linarith
            _ ≤ (sl / 30) * (2 * Real.exp Real.eulerMascheroniConstant) *
                  (Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ))) := hmul
            _ = (sl / 30) * (2 * Real.exp Real.eulerMascheroniConstant *
                  Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ))) := by ring
        have hcoef : 2 * Real.exp Real.eulerMascheroniConstant / sq + ε0 ≤
            (1 + sl / 10) * (2 * Real.exp Real.eulerMascheroniConstant *
              Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ))) := by
          have hmain1 : 2 * Real.exp Real.eulerMascheroniConstant / sq ≤
              (2 * Real.exp Real.eulerMascheroniConstant *
                Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ))) / (1 - sl / 100) := by
            rw [div_eq_mul_one_div]
            have h := mul_le_mul_of_nonneg_left hinv_s (show 0 ≤ 2 * Real.exp Real.eulerMascheroniConstant by positivity)
            linarith [show 2 * Real.exp Real.eulerMascheroniConstant *
              (Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ)) / (1 - sl / 100)) =
              (2 * Real.exp Real.eulerMascheroniConstant * Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ))) /
                (1 - sl / 100) by ring]
          have h100 : (1 : ℝ) / (1 - sl / 100) ≤ 1 + sl / 50 := by
            dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
          have hmain2 : (2 * Real.exp Real.eulerMascheroniConstant *
                Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ))) / (1 - sl / 100) ≤
              (1 + sl / 50) * (2 * Real.exp Real.eulerMascheroniConstant *
                Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ))) := by
            rw [div_eq_mul_one_div, mul_comm _ (1 / (1 - sl / 100))]
            exact mul_le_mul_of_nonneg_right h100 (by positivity)
          have hQnn : 0 ≤ 2 * Real.exp Real.eulerMascheroniConstant *
              Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ)) := by positivity
          linarith
        dsimp [wB2]; rw [hu_eq]
        exact h1.trans (mul_le_mul_of_nonneg_right hcoef (V2_pos K0 N (zM N) hy2).le)
      · -- Case 2: `log(Dq q) / log(zM N) < 3 / 2`, so `uq q = ⌈(Dq q)^(2/3)⌉₊ ≤ zM N`!
        have hu_eq : uq q = ⌈(Dq q : ℝ) ^ (2 / 3 : ℝ)⌉₊ := ite_eq_right hcase
        have hlt_32 : Real.log (Dq q : ℝ) < (3 / 2 : ℝ) * Real.log (zM N : ℝ) := by
          push Not at hcase; exact (div_lt_iff₀ hlogz_pos).mp hcase
        have hDq23_lt : (Dq q : ℝ) ^ (2 / 3 : ℝ) < (zM N : ℝ) := by
          rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_rpow hDq_pos]
          linarith
        have hu_le_z : uq q ≤ zM N := by
          rw [hu_eq]; exact Nat.ceil_le.mpr hDq23_lt.le
        have hu_gt_y0 : y0 K0 N < uq q := by
          rw [hu_eq]
          have h1 : (y0 K0 N : ℝ) < (⌈(Dq q : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℝ) := by
            linarith [hDq23_ge, Nat.le_ceil ((Dq q : ℝ) ^ (2 / 3 : ℝ))]
          exact_mod_cast h1
        have hu_lt_Dq : uq q < Dq q := by
          rw [hu_eq]
          have h1 : (⌈(Dq q : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℝ) < (Dq q : ℝ) := by
            linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (Dq q : ℝ) ^ (2 / 3 : ℝ))]
          exact_mod_cast h1
        refine ⟨hu_gt_y0, hu_le_z, hu_lt_Dq, ?_⟩
        have h132 : (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 := by norm_num
        have hcut : ∀ p ∈ (p2Sieve K0 N (uq q) hy2).prodPrimes.primeFactors,
            p < ⌈(Dq q : ℝ) ^ (1 / (3 / 2 : ℝ))⌉₊ := by
          intro p hp
          change p ∈ (P2Prod K0 N (uq q)).primeFactors at hp
          rw [P2Prod_primeFactors, hu_eq] at hp
          rw [h132]
          exact (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).2
        have h1 := h32 (Dq q) hDq_ge_D032 (p2Sieve K0 N (uq q) hy2) (hlocal K0 N (uq q) hy2)
          (by rw [h132]; omega) hcut
        rw [h132, ← hu_eq] at h1
        rw [p2Sieve_suzukiVProduct_eq le_rfl] at h1
        have hV2_rat := V2_ratio_le_of_le hy2 hu_gt_y0 hu_le_z Kinv hinv
        have hlog_u_ge : (2 / 3 : ℝ) * Real.log (Dq q : ℝ) ≤ Real.log (uq q : ℝ) := by
          rw [← Real.log_rpow hDq_pos, hu_eq]
          exact Real.log_le_log (by positivity) (Nat.le_ceil _)
        have hlog_u_geM : (2 / 21 : ℝ) * Real.log (Mof N : ℝ) ≤ Real.log (uq q : ℝ) := by linarith
        have hlog_u_pos : 0 < Real.log (uq q : ℝ) := lt_of_lt_of_le (by positivity) hlog_u_geM
        have hK_u : 1 + Kinv / Real.log (uq q : ℝ) ≤ 1 + sl / 50 := by
          have hdiv : Kinv / Real.log (uq q : ℝ) ≤ Kinv / ((2 / 21 : ℝ) * Real.log (Mof N : ℝ)) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hlog_u_geM
          linarith
        have hrat_u : Real.log (zM N : ℝ) / Real.log (uq q : ℝ) ≤
            (3 / 2 : ℝ) * (Real.log (zM N : ℝ) / Real.log (Dq q : ℝ)) := by
          rw [show (3 / 2 : ℝ) * (Real.log (zM N : ℝ) / Real.log (Dq q : ℝ)) =
            Real.log (zM N : ℝ) / ((2 / 3 : ℝ) * Real.log (Dq q : ℝ)) by ring]
          exact div_le_div_of_nonneg_left hlogz_pos.le (by positivity) hlog_u_ge
        have hV2_step : V2 K0 N (uq q) ≤
            V2 K0 N (zM N) * ((3 / 2 : ℝ) * (Real.log (zM N : ℝ) / Real.log (Dq q : ℝ)) * (1 + sl / 50)) := by
          refine hV2_rat.trans (mul_le_mul_of_nonneg_left ?_ (V2_pos K0 N (zM N) hy2).le)
          exact mul_le_mul hrat_u hK_u (by positivity) (by positivity)
        have hcoef1 := h1.trans (mul_le_mul_of_nonneg_left hV2_step (by positivity))
        -- Simplify `(4 e^γ / 3 + ε0) * (3 / 2) = 2 e^γ + 3/2 * ε0`
        have hV2z_nn : 0 ≤ V2 K0 N (zM N) := (V2_pos K0 N (zM N) hy2).le
        have hinv_D : Real.log (zM N : ℝ) / Real.log (Dq q : ℝ) ≤
            (Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ))) / (1 - sl / 100) := by
          rw [le_div_iff₀ (by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num),
            div_mul_eq_mul_div, div_le_div_iff₀ hlogDq_pos hlogDtot_pos]
          linarith [mul_le_mul_of_nonneg_left hlogDq_cmp hlogz_pos.le]
        have h100_pos : 0 ≤ (1 : ℝ) / (1 - sl / 100) := by
          dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
        have hbr : (4 * Real.exp Real.eulerMascheroniConstant / 3 + ε0) * (3 / 2 : ℝ) *
            (1 + sl / 50) * (1 / (1 - sl / 100)) ≤
            (1 + sl / 10) * (2 * Real.exp Real.eulerMascheroniConstant) := by
          have h100 : (1 : ℝ) / (1 - sl / 100) ≤ 1 + sl / 50 := by
            dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
          have hpart : (4 * Real.exp Real.eulerMascheroniConstant / 3 + ε0) * (3 / 2 : ℝ) ≤
              (1 + sl / 100) * (2 * Real.exp Real.eulerMascheroniConstant) := by
            have he_sl : 0 ≤ Real.exp Real.eulerMascheroniConstant * sl := by positivity
            dsimp [ε0]; linarith
          have hprod_sl : (1 + sl / 100) * (1 + sl / 50) * (1 + sl / 50) ≤ 1 + sl / 10 := by
            dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
          calc (4 * Real.exp Real.eulerMascheroniConstant / 3 + ε0) * (3 / 2 : ℝ) *
                (1 + sl / 50) * (1 / (1 - sl / 100))
              ≤ ((1 + sl / 100) * (2 * Real.exp Real.eulerMascheroniConstant)) *
                (1 + sl / 50) * (1 + sl / 50) := by gcongr
            _ = ((1 + sl / 100) * (1 + sl / 50) * (1 + sl / 50)) *
                (2 * Real.exp Real.eulerMascheroniConstant) := by ring
            _ ≤ (1 + sl / 10) * (2 * Real.exp Real.eulerMascheroniConstant) := by gcongr
        calc (p2Sieve K0 N (uq q) hy2).mainSum (wB2 q)
            ≤ (4 * Real.exp Real.eulerMascheroniConstant / 3 + ε0) *
                (V2 K0 N (zM N) * ((3 / 2 : ℝ) * (Real.log (zM N : ℝ) / Real.log (Dq q : ℝ)) *
                  (1 + sl / 50))) := hcoef1
          _ = ((4 * Real.exp Real.eulerMascheroniConstant / 3 + ε0) * (3 / 2 : ℝ) * (1 + sl / 50)) *
                (Real.log (zM N : ℝ) / Real.log (Dq q : ℝ)) * V2 K0 N (zM N) := by ring
          _ ≤ ((4 * Real.exp Real.eulerMascheroniConstant / 3 + ε0) * (3 / 2 : ℝ) * (1 + sl / 50)) *
                ((Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ))) / (1 - sl / 100)) * V2 K0 N (zM N) := by
                gcongr
          _ = ((4 * Real.exp Real.eulerMascheroniConstant / 3 + ε0) * (3 / 2 : ℝ) *
                (1 + sl / 50) * (1 / (1 - sl / 100))) *
                (Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ))) * V2 K0 N (zM N) := by ring
          _ ≤ ((1 + sl / 10) * (2 * Real.exp Real.eulerMascheroniConstant)) *
                (Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ))) * V2 K0 N (zM N) := by gcongr
          _ = (1 + sl / 10) * (2 * Real.exp Real.eulerMascheroniConstant *
                Real.log (zM N : ℝ) / Real.log (Dtot / (q : ℝ))) * V2 K0 N (zM N) := by ring
    exact ⟨hDq_ge, hDq_ge_D0gen, hDq_ge_D032, hmain_and_u.1, hmain_and_u.2.1, hmain_and_u.2.2.1,
      hlogDq_cmp, hmain_and_u.2.2.2⟩
  -- Pointwise upper bound for each `q ∈ Qmid`: `|sliceSet q| * log(N/3) ≤ prodWeightedSum ... q wB1 (wB2 q)`
  have hpt_q : ∀ q ∈ Qmid,
      ((sliceSet K0 N q).card : ℝ) * Real.log ((N / 3 : ℕ) : ℝ) ≤
        prodWeightedSum K0 N (uq q) q wB1 (wB2 q) := by
    intro q hq
    obtain ⟨_, _, _, hu_gt, hu_le, hu_lt_Dq, _, _⟩ := hq_facts q hq
    have hD1_gt : 1 < Dq q := by omega
    have hcert := upperRosserWeight_certificate (P2Prod_squarefree K0 N (uq q))
      (P2Prod_squarefree K0 N (uq q)).ne_zero hD1_gt
      (fun p hp => by
        rw [P2Prod_primeFactors] at hp
        have hlt := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).2
        omega)
    have hsub : sliceSet K0 N q ⊆
        (Finset.Ioc (N / 3) (2 * N / 3)).filter (fun p => q ∣ (N - p)) := by
      intro p hp
      obtain ⟨hpR, hqp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpI, hpP, _, _⟩ := Finset.mem_filter.mp hpR
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hpI
      have hne : p ≠ N / 3 := by
        intro heq
        obtain ⟨k, rfl⟩ := h12
        have h2 : 2 ∣ p := by omega
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpP).mp h2
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hhi⟩, hqp⟩
    calc ((sliceSet K0 N q).card : ℝ) * Real.log ((N / 3 : ℕ) : ℝ)
        = ∑ _p ∈ sliceSet K0 N q, Real.log ((N / 3 : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ sliceSet K0 N q, bvPrimeWeight p := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpR, _⟩ := Finset.mem_filter.mp hp
            obtain ⟨hpI, hpP, _, _⟩ := Finset.mem_filter.mp hpR
            unfold bvPrimeWeight; rw [ite_eq_left hpP]
            exact Real.log_le_log (by exact_mod_cast (by omega : 0 < N / 3))
              (by exact_mod_cast (Finset.mem_Icc.mp hpI).1)
      _ ≤ ∑ p ∈ sliceSet K0 N q,
            bvPrimeWeight p *
              (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * (if badDiv K0 N d1 p then 1 else 0)) *
              (∑ d2 ∈ (P2Prod K0 N (uq q)).divisors, wB2 q d2 * (if d2 ∣ (N - p) then 1 else 0)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpR, _⟩ := Finset.mem_filter.mp hp
            obtain ⟨_, hpP, hU1, hU2⟩ := Finset.mem_filter.mp hpR
            have hwt_nn : 0 ≤ bvPrimeWeight p := by
              unfold bvPrimeWeight; rw [ite_eq_left hpP]
              exact Real.log_natCast_nonneg _
            have hb1_ge1 : (1 : ℝ) ≤ ∑ d1 ∈ (P1Prod K0 N).divisors,
                wB1 d1 * (if badDiv K0 N d1 p then 1 else 0) := by
              have h := (brunInd_bounds K0 N (truncT N) p).2
              rwa [ite_eq_left hU1] at h
            have hU2_u : U2 K0 N (uq q) p := by
              intro r hr
              apply hU2 r
              obtain ⟨hI, hP, hN⟩ := Finset.mem_filter.mp hr
              obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hI
              exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo, lt_of_lt_of_le hhi hu_le⟩, hP, hN⟩
            have hb2_ge1 : (1 : ℝ) ≤ ∑ d2 ∈ (P2Prod K0 N (uq q)).divisors,
                wB2 q d2 * (if d2 ∣ (N - p) then 1 else 0) := by
              rw [sum_divisors_P2Prod_ite]
              have h1 := upperRosserWeight_divisor_sum hcert
                (Nat.gcd_dvd_left (P2Prod K0 N (uq q)) (N - p))
              have hgcd1 : Nat.gcd (P2Prod K0 N (uq q)) (N - p) = 1 :=
                (U2_iff_coprime_P2Prod.mp hU2_u).gcd_eq_one
              rwa [ite_eq_left hgcd1] at h1
            have hprod1 : (1 : ℝ) ≤
                (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * (if badDiv K0 N d1 p then 1 else 0)) *
                (∑ d2 ∈ (P2Prod K0 N (uq q)).divisors, wB2 q d2 * (if d2 ∣ (N - p) then 1 else 0)) := by
              nlinarith
            calc bvPrimeWeight p = bvPrimeWeight p * 1 := by ring
              _ ≤ bvPrimeWeight p *
                    ((∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * (if badDiv K0 N d1 p then 1 else 0)) *
                     (∑ d2 ∈ (P2Prod K0 N (uq q)).divisors, wB2 q d2 * (if d2 ∣ (N - p) then 1 else 0))) :=
                  mul_le_mul_of_nonneg_left hprod1 hwt_nn
              _ = _ := by ring
      _ ≤ prodWeightedSum K0 N (uq q) q wB1 (wB2 q) := by
            unfold prodWeightedSum
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => ?_
            have hwt_nn : 0 ≤ bvPrimeWeight p := by
              unfold bvPrimeWeight
              split_ifs
              · exact Real.log_natCast_nonneg _
              · exact le_rfl
            have hb1_nn : (0 : ℝ) ≤ ∑ d1 ∈ (P1Prod K0 N).divisors,
                wB1 d1 * (if badDiv K0 N d1 p then 1 else 0) := by
              have h := (brunInd_bounds K0 N (truncT N) p).2
              exact le_trans (by split_ifs <;> norm_num) h
            have hb2_nn : (0 : ℝ) ≤ ∑ d2 ∈ (P2Prod K0 N (uq q)).divisors,
                wB2 q d2 * (if d2 ∣ (N - p) then 1 else 0) := by
              rw [sum_divisors_P2Prod_ite]
              have h1 := upperRosserWeight_divisor_sum hcert
                (Nat.gcd_dvd_left (P2Prod K0 N (uq q)) (N - p))
              exact le_trans (by split_ifs <;> norm_num) h1
            exact mul_nonneg (mul_nonneg hwt_nn hb1_nn) hb2_nn
  -- Now sum `prodWeightedSum_error_le` across all `q ∈ Qmid` using 3-way injectivity!
  let errF : ℕ → ℝ := fun m =>
    (endpointError ((2 * N / 3 : ℕ) : ℝ) m : ℝ) +
    (endpointError ((N / 3 : ℕ) : ℝ) m : ℝ) +
    (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))
  have herrF_nn : ∀ m, 0 ≤ errF m := fun m => by
    exact add_nonneg (add_nonneg (endpointError _ m).coe_nonneg (endpointError _ m).coe_nonneg)
      (sub_nonneg.mpr (Chebyshev.theta_le_psi _))
  let D1f := (P1Prod K0 N).divisors.filter (fun d1 => d1.primeFactors.card ≤ 2 * truncT N + 1)
  have hper_q_split : ∀ q ∈ Qmid,
      prodWeightedSum K0 N (uq q) q wB1 (wB2 q) ≤
        ((Mof N : ℝ) / 2) / (q.totient : ℝ) *
          (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * omega1 K0 N d1) *
          ((p2Sieve K0 N (uq q) hy2).mainSum (wB2 q)) +
        ∑ d1 ∈ D1f, ∑ d2 ∈ (P2Prod K0 N (uq q)).divisors.filter (fun d2 => d2 < Dq q),
          ((resSet K0 N d1).card : ℝ) * errF (q * d1 * d2) := by
    intro q hq
    obtain ⟨hqI, hqP, hqnotN⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_ge_z, _⟩ := Finset.mem_Icc.mp hqI
    obtain ⟨_, _, _, _, hu_le, _, _, _⟩ := hq_facts q hq
    have hq_cop_N : Nat.Coprime q N := hqP.coprime_iff_not_dvd.mpr hqnotN
    have hq_cop_P1 : Nat.Coprime q (P1Prod K0 N) := by
      unfold P1Prod; rw [Nat.coprime_prod_right_iff]
      intro r hr
      have hrP := (Finset.mem_filter.mp hr).2.1
      have hrle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
      exact (Nat.coprime_primes hqP hrP).mpr (by omega)
    have hq_cop_P2 : Nat.Coprime q (P2Prod K0 N (uq q)) := by
      unfold P2Prod; rw [Nat.coprime_prod_right_iff]
      intro r hr
      have hrP := (Finset.mem_filter.mp hr).2.1
      have hrlt := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hr).1).2
      exact (Nat.coprime_primes hqP hrP).mpr (by omega)
    have herr := prodWeightedSum_error_le (K0 := K0) (N := N) (u := uq q) (q := q) (D2 := Dq q)
      (w1 := wB1) (w2 := wB2 q)
      h12 (by omega) hq_cop_N hq_cop_P1 hq_cop_P2
      (fun d1 _ hgt => by unfold wB1 brunW; exact ite_eq_right (fun hc => hgt (by omega)))
      (fun d1 => by unfold wB1 brunW; split_ifs <;> simp)
      (upperRosserWeight_hasUpperLevelSupport _ _)
      (abs_upperRosserWeight_le_one _ _)
    rw [← p2Sieve_mainSum_eq (hy2 := hy2)] at herr
    linarith [(abs_le.mp herr).2]
  -- Bound the summed BV error over all `q ∈ Qmid` by `Cbv * N * (log N)^(-10)` via 3-way injectivity
  have herr_sum : (∑ q ∈ Qmid, ∑ d1 ∈ D1f,
      ∑ d2 ∈ (P2Prod K0 N (uq q)).divisors.filter (fun d2 => d2 < Dq q),
        ((resSet K0 N d1).card : ℝ) * errF (q * d1 * d2)) ≤
      Cbv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(10 : ℝ)) := by
    have hstep1 : (∑ q ∈ Qmid, ∑ d1 ∈ D1f,
        ∑ d2 ∈ (P2Prod K0 N (uq q)).divisors.filter (fun d2 => d2 < Dq q),
          ((resSet K0 N d1).card : ℝ) * errF (q * d1 * d2)) ≤
        2 * (Real.log (N : ℝ)) ^ (14 : ℕ) *
          ∑ q ∈ Qmid, ∑ d1 ∈ D1f,
            ∑ d2 ∈ (P2Prod K0 N (uq q)).divisors.filter (fun d2 => d2 < Dq q), errF (q * d1 * d2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d1 hd1 => ?_
      rw [Finset.mul_sum]
      obtain ⟨hd1d, hd1c⟩ := Finset.mem_filter.mp hd1
      have hcard := (hsupp h12 d1 (Nat.dvd_of_mem_divisors hd1d) hd1c).2
      exact Finset.sum_le_sum fun d2 _ => mul_le_mul_of_nonneg_right hcard (herrF_nn _)
    -- Flatten triple sum as a sigma finset and map `(q, d1, d2) ↦ q * d1 * d2` injectively into `Icc 1 ...`
    let T3 := Qmid.sigma fun q => D1f.sigma fun d1 =>
      (P2Prod K0 N (uq q)).divisors.filter (fun d2 => d2 < Dq q)
    have hflat : (∑ q ∈ Qmid, ∑ d1 ∈ D1f,
        ∑ d2 ∈ (P2Prod K0 N (uq q)).divisors.filter (fun d2 => d2 < Dq q), errF (q * d1 * d2)) =
        ∑ x ∈ T3, errF (x.1 * x.2.1 * x.2.2) := by
      dsimp [T3]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_sigma]
    have hinj : Set.InjOn (fun x : Σ _ : ℕ, Σ _ : ℕ, ℕ => x.1 * x.2.1 * x.2.2) (T3 : Set _) := by
      intro ⟨q1, d1a, d2a⟩ ha ⟨q2, d1b, d2b⟩ hb heq
      dsimp only at heq
      obtain ⟨hq1m, hd12a⟩ := Finset.mem_sigma.mp ha
      obtain ⟨hd1am, hd2am⟩ := Finset.mem_sigma.mp hd12a
      obtain ⟨hq2m, hd12b⟩ := Finset.mem_sigma.mp hb
      obtain ⟨hd1bm, hd2bm⟩ := Finset.mem_sigma.mp hd12b
      have hq1P := (Finset.mem_filter.mp hq1m).2.1
      have hq1z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq1m).1).1
      have hq2P := (Finset.mem_filter.mp hq2m).2.1
      have hq2z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq2m).1).1
      have hu1 := (hq_facts q1 hq1m).2.2.2.2.1
      have hu2 := (hq_facts q2 hq2m).2.2.2.2.1
      have hd2a_z : d2a ∣ P2Prod K0 N (zM N) := by
        have hd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2am).1
        refine hd.trans (Finset.prod_dvd_prod_of_subset _ _ id fun r hr => ?_)
        obtain ⟨hI, hP, hN⟩ := Finset.mem_filter.mp hr
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hI
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo, lt_of_lt_of_le hhi hu1⟩, hP, hN⟩
      have hd2b_z : d2b ∣ P2Prod K0 N (zM N) := by
        have hd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2bm).1
        refine hd.trans (Finset.prod_dvd_prod_of_subset _ _ id fun r hr => ?_)
        obtain ⟨hI, hP, hN⟩ := Finset.mem_filter.mp hr
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hI
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo, lt_of_lt_of_le hhi hu2⟩, hP, hN⟩
      have hd1a_dvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1am).1
      have hd1b_dvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1bm).1
      obtain ⟨hqe, h1e, h2e⟩ := triple_prod_injective hyz
        (Or.inr ⟨hq1P, hq1z⟩) (Or.inr ⟨hq2P, hq2z⟩) hd1a_dvd hd1b_dvd hd2a_z hd2b_z heq
      subst hqe; subst h1e; subst h2e; rfl
    have hstep2 : (∑ x ∈ T3, errF (x.1 * x.2.1 * x.2.2)) ≤
        ∑ m ∈ Finset.Icc 1 ⌊((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ)⌋₊, errF m := by
      rw [← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => herrF_nn m)
      intro m hm
      obtain ⟨⟨q, d1, d2⟩, hmem, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hqm, hd12⟩ := Finset.mem_sigma.mp hmem
      obtain ⟨hd1m, hd2m⟩ := Finset.mem_sigma.mp hd12
      obtain ⟨hd1d, hd1c⟩ := Finset.mem_filter.mp hd1m
      obtain ⟨hd2d, hd2lt⟩ := Finset.mem_filter.mp hd2m
      have hq_pos : 0 < q := (Finset.mem_filter.mp hqm).2.1.pos
      have hd1_pos : 0 < d1 := Nat.pos_of_mem_divisors hd1d
      have hd2_pos : 0 < d2 := Nat.pos_of_mem_divisors hd2d
      have hd1_le := (hsupp h12 d1 (Nat.dvd_of_mem_divisors hd1d) hd1c).1
      have hqd2_le : ((q * d2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (499 / 1000 : ℝ) := by
        have hd2_le : (d2 : ℝ) ≤ Dtot / (q : ℝ) :=
          (show (d2 : ℝ) ≤ (Dq q : ℝ) by exact_mod_cast hd2lt.le).trans (Nat.floor_le (by positivity))
        have hMle : (Mof N : ℝ) ≤ (N : ℝ) := by unfold Mof; exact_mod_cast (by omega : 2 * N / 3 ≤ N)
        calc ((q * d2 : ℕ) : ℝ) = (q : ℝ) * (d2 : ℝ) := by push_cast; ring
          _ ≤ (q : ℝ) * (Dtot / (q : ℝ)) := mul_le_mul_of_nonneg_left hd2_le (by positivity)
          _ = Dtot := mul_div_cancel₀ Dtot (by positivity)
          _ ≤ (N : ℝ) ^ (499 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hMle (by norm_num)
      have hmul_le : ((q * d1 * d2 : ℕ) : ℝ) ≤ ((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
        calc ((q * d1 * d2 : ℕ) : ℝ) = ((q * d2 : ℕ) : ℝ) * (d1 : ℝ) := by push_cast; ring
          _ ≤ (N : ℝ) ^ (499 / 1000 : ℝ) * (N : ℝ) ^ (1 / 5000 : ℝ) :=
              mul_le_mul hqd2_le hd1_le (by positivity) (by positivity)
          _ = (N : ℝ) ^ (4992 / 10000 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
          _ ≤ ((N / 3 : ℕ) : ℝ) ^ (4996 / 10000 : ℝ) := hthird
      exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by positivity),
        (Nat.le_floor_iff (by positivity)).mpr hmul_le⟩
    rw [hflat] at hstep1
    exact hstep1.trans ((mul_le_mul_of_nonneg_left hstep2 (by positivity)).trans hBVN)
  -- Bound the main term summed over `q ∈ Qmid` via `ha2bN` and `ha2lim`!
  have hV1_low_sq : c1 * c1 / (Real.log (Real.log (N : ℝ))) ^ 2 ≤ V1 K0 N := by
    have hr := hV1r h12
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by
      have hlog1 : 1 < Real.log (N : ℝ) := by
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1)
          (by have := Real.exp_one_lt_d9; linarith [show (3 : ℝ) < (N : ℝ) by exact_mod_cast (by omega : 3 < N)])
      exact Real.log_pos hlog1
    calc c1 * c1 / (Real.log (Real.log (N : ℝ))) ^ 2
        = (c1 / Real.log (Real.log (N : ℝ))) * (c1 / Real.log (Real.log (N : ℝ))) := by ring
      _ ≤ (c1 / Real.log (Real.log (N : ℝ))) * V1Std K0 N := mul_le_mul_of_nonneg_left hr.2 (by positivity)
      _ ≤ V1 K0 N := hr.1
  have hMB1_le : ∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * omega1 K0 N d1 ≤ (1 + sl / 50) * V1 K0 N := by
    have h1 := (abs_le.mp (hbrun h12 (2 * truncT N) le_rfl)).2
    have h2 : (Real.log (N : ℝ)) ^ (-(8 : ℝ)) ≤ (sl / 50) * V1 K0 N :=
      hdom1.trans (mul_le_mul_of_nonneg_left hV1_low_sq (by positivity))
    linarith
  have hMB1_nn : 0 ≤ ∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * omega1 K0 N d1 := by
    have h1 := (abs_le.mp (hbrun h12 (2 * truncT N) le_rfl)).1
    have h2 : (Real.log (N : ℝ)) ^ (-(8 : ℝ)) ≤ (sl / 50) * V1 K0 N :=
      hdom1.trans (mul_le_mul_of_nonneg_left hV1_low_sq (by positivity))
    have hV1p := V1_pos (K0 := K0) h12 (by omega)
    dsimp [sl, Taske724d7d203de1af512de02c5_slack] at h2 ⊢
    linarith
  have hDtot_in : (Mof N : ℝ) ^ (9 / 20 : ℝ) ≤ Dtot ∧ Dtot ≤ (Mof N : ℝ) ^ (1 / 2 : ℝ) := by
    have hM1 : (1 : ℝ) ≤ (Mof N : ℝ) := by unfold Mof; exact_mod_cast (by omega : 1 ≤ 2 * N / 3)
    exact ⟨Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num),
      Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)⟩
  have hsum_q_le : (∑ q ∈ Qmid, (1 : ℝ) / ((q.totient : ℝ) * Real.log (Dtot / (q : ℝ)))) ≤
      (1 + sl / 20) * (1 / Real.log Dtot) *
        Real.log (Real.log (yM N : ℝ) * (Real.log Dtot - Real.log (zM N : ℝ)) /
          (Real.log (zM N : ℝ) * (Real.log Dtot - Real.log (yM N : ℝ)))) := by
    have hsubQ : Qmid ⊆ (Finset.Icc (zM N) (yM N)).filter Nat.Prime := fun q hq => by
      obtain ⟨hI, hP, _⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hI, hP⟩
    have h1 : (∑ q ∈ Qmid, (1 : ℝ) / ((q.totient : ℝ) * Real.log (Dtot / (q : ℝ)))) =
        ∑ q ∈ Qmid, (1 : ℝ) / (((q : ℝ) - 1) * Real.log (Dtot / (q : ℝ))) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqP := (Finset.mem_filter.mp hq).2.1
      rw [Nat.totient_prime hqP, Nat.cast_sub hqP.one_le, Nat.cast_one]
    rw [h1]
    have h2 : (∑ q ∈ Qmid, (1 : ℝ) / (((q : ℝ) - 1) * Real.log (Dtot / (q : ℝ)))) ≤
        ∑ q ∈ (Finset.Icc (zM N) (yM N)).filter Nat.Prime,
          (1 : ℝ) / (((q : ℝ) - 1) * Real.log (Dtot / (q : ℝ))) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsubQ fun q hq _ => ?_
      obtain ⟨hI, hqP⟩ := Finset.mem_filter.mp hq
      have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hqP.one_lt
      have hq_le : (q : ℝ) ≤ (Mof N : ℝ) ^ (1 / 3 : ℝ) :=
        (show (q : ℝ) ≤ (yM N : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hI).2).trans (Nat.floor_le (by positivity))
      have hD_gt1 : (1 : ℝ) < Dtot / (q : ℝ) := by
        rw [one_lt_div (by positivity)]
        have hM1 : (1 : ℝ) < (Mof N : ℝ) := by unfold Mof; exact_mod_cast (by omega : 1 < 2 * N / 3)
        exact lt_of_le_of_lt hq_le (Real.rpow_lt_rpow_of_exponent_lt hM1 (by norm_num))
      have := Real.log_pos hD_gt1
      exact div_nonneg zero_le_one (mul_nonneg (by linarith) this.le)
    exact h2.trans (ha2bN Dtot hDtot_in.1 hDtot_in.2)
  have hmain_sum : (∑ q ∈ Qmid, ((Mof N : ℝ) / 2) / (q.totient : ℝ) *
        (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * omega1 K0 N d1) *
        ((p2Sieve K0 N (uq q) hy2).mainSum (wB2 q))) ≤
      (1 + sl / 50) * (1 + sl / 10) * (1 + sl / 20) * (1 + sl / 20) * a2 *
        ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) := by
    have hstepA : (∑ q ∈ Qmid, ((Mof N : ℝ) / 2) / (q.totient : ℝ) *
          (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * omega1 K0 N d1) *
          ((p2Sieve K0 N (uq q) hy2).mainSum (wB2 q))) ≤
        ((Mof N : ℝ) / 2) * (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * omega1 K0 N d1) *
          (1 + sl / 10) * (2 * Real.exp Real.eulerMascheroniConstant * Real.log (zM N : ℝ)) *
          V2 K0 N (zM N) *
          (∑ q ∈ Qmid, (1 : ℝ) / ((q.totient : ℝ) * Real.log (Dtot / (q : ℝ)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have hq_m := (hq_facts q hq).2.2.2.2.2.2.2
      have h1 := mul_le_mul_of_nonneg_left hq_m
        (show 0 ≤ ((Mof N : ℝ) / 2) / (q.totient : ℝ) *
          (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * omega1 K0 N d1) by positivity)
      exact h1.trans_eq (by ring)
    have hV2p := V2_pos K0 N (zM N) hy2
    have hV1p := V1_pos (K0 := K0) h12 (by omega)
    have hstepB : ((Mof N : ℝ) / 2) * (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * omega1 K0 N d1) *
          (1 + sl / 10) * (2 * Real.exp Real.eulerMascheroniConstant * Real.log (zM N : ℝ)) *
          V2 K0 N (zM N) *
          (∑ q ∈ Qmid, (1 : ℝ) / ((q.totient : ℝ) * Real.log (Dtot / (q : ℝ)))) ≤
        ((Mof N : ℝ) / 2) * ((1 + sl / 50) * V1 K0 N) *
          (1 + sl / 10) * (2 * Real.exp Real.eulerMascheroniConstant * Real.log (zM N : ℝ)) *
          V2 K0 N (zM N) *
          ((1 + sl / 20) * (1 / Real.log Dtot) *
            Real.log (Real.log (yM N : ℝ) * (Real.log Dtot - Real.log (zM N : ℝ)) /
              (Real.log (zM N : ℝ) * (Real.log Dtot - Real.log (yM N : ℝ))))) := by
      have hsum_nn : 0 ≤ ∑ q ∈ Qmid, (1 : ℝ) / ((q.totient : ℝ) * Real.log (Dtot / (q : ℝ))) := by
        refine Finset.sum_nonneg fun q hq => ?_
        have hqP := (Finset.mem_filter.mp hq).2.1
        have hqle : (q : ℝ) ≤ (Mof N : ℝ) ^ (1 / 3 : ℝ) :=
          (show (q : ℝ) ≤ (yM N : ℝ) by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2).trans
            (Nat.floor_le (by positivity))
        have hD_gt1 : (1 : ℝ) < Dtot / (q : ℝ) := by
          rw [one_lt_div (by exact_mod_cast hqP.pos)]
          have hM1 : (1 : ℝ) < (Mof N : ℝ) := by unfold Mof; exact_mod_cast (by omega : 1 < 2 * N / 3)
          exact lt_of_le_of_lt hqle (Real.rpow_lt_rpow_of_exponent_lt hM1 (by norm_num))
        have := Real.log_pos hD_gt1
        positivity
      have hA : ((Mof N : ℝ) / 2) * (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * omega1 K0 N d1) *
            (1 + sl / 10) * (2 * Real.exp Real.eulerMascheroniConstant * Real.log (zM N : ℝ)) *
            V2 K0 N (zM N) ≤
          ((Mof N : ℝ) / 2) * ((1 + sl / 50) * V1 K0 N) *
            (1 + sl / 10) * (2 * Real.exp Real.eulerMascheroniConstant * Real.log (zM N : ℝ)) *
            V2 K0 N (zM N) := by gcongr
      exact mul_le_mul hA hsum_q_le hsum_nn (by positivity)
    refine (hstepA.trans hstepB).trans ?_
    have hrearr : ((Mof N : ℝ) / 2) * ((1 + sl / 50) * V1 K0 N) *
          (1 + sl / 10) * (2 * Real.exp Real.eulerMascheroniConstant * Real.log (zM N : ℝ)) *
          V2 K0 N (zM N) *
          ((1 + sl / 20) * (1 / Real.log Dtot) *
            Real.log (Real.log (yM N : ℝ) * (Real.log Dtot - Real.log (zM N : ℝ)) /
              (Real.log (zM N : ℝ) * (Real.log Dtot - Real.log (yM N : ℝ))))) =
        (1 + sl / 50) * (1 + sl / 10) * (1 + sl / 20) * ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) *
          (2 * Real.exp Real.eulerMascheroniConstant *
            (Real.log (zM N : ℝ) / Real.log Dtot) *
            Real.log (Real.log (yM N : ℝ) * (Real.log Dtot - Real.log (zM N : ℝ)) /
              (Real.log (zM N : ℝ) * (Real.log Dtot - Real.log (yM N : ℝ))))) := by ring
    rw [hrearr]
    have h1 := mul_le_mul_of_nonneg_left ha2lim
      (show 0 ≤ (1 + sl / 50) * (1 + sl / 10) * (1 + sl / 20) *
        ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) by positivity)
    exact h1.trans_eq (by ring)
  -- Final assembly: sum `hpt_q`, combine `hmain_sum` + `herr_sum`, and divide by `log(N/3)`!
  have htot_sum : (∑ q ∈ Qmid, ((sliceSet K0 N q).card : ℝ)) * Real.log ((N / 3 : ℕ) : ℝ) ≤
      ((1 + sl / 50) * (1 + sl / 10) * (1 + sl / 20) * (1 + sl / 20) + sl / 20) * a2 *
        ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) := by
    have h1 : (∑ q ∈ Qmid, ((sliceSet K0 N q).card : ℝ)) * Real.log ((N / 3 : ℕ) : ℝ) ≤
        ∑ q ∈ Qmid, prodWeightedSum K0 N (uq q) q wB1 (wB2 q) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum hpt_q
    have h2 : (∑ q ∈ Qmid, prodWeightedSum K0 N (uq q) q wB1 (wB2 q)) ≤
        (∑ q ∈ Qmid, ((Mof N : ℝ) / 2) / (q.totient : ℝ) *
          (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * omega1 K0 N d1) *
          ((p2Sieve K0 N (uq q) hy2).mainSum (wB2 q))) +
        (∑ q ∈ Qmid, ∑ d1 ∈ D1f,
          ∑ d2 ∈ (P2Prod K0 N (uq q)).divisors.filter (fun d2 => d2 < Dq q),
            ((resSet K0 N d1).card : ℝ) * errF (q * d1 * d2)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper_q_split
    have herr_dom : Cbv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(10 : ℝ)) ≤
        (a2 * sl / 20) * ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) := by
      have h1' := mul_le_mul_of_nonneg_left (hV12 h12)
        (show 0 ≤ (a2 * sl / 20) * ((Mof N : ℝ) / 2) by positivity)
      linarith
    linarith [h1.trans h2]
  have hlog3_pos : 0 < Real.log ((N / 3 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N / 3))
  have hS_nn : 0 ≤ ∑ q ∈ Qmid, ((sliceSet K0 N q).card : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hcoeff : ((1 + sl / 50) * (1 + sl / 10) * (1 + sl / 20) * (1 + sl / 20) + sl / 20) ≤
      (1 + sl) * (1 - sl / 100) := by
    dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
  have hV1p := V1_pos (K0 := K0) h12 (by omega)
  have hV2p := V2_pos K0 N (zM N) hy2
  have hscaled : (∑ q ∈ Qmid, ((sliceSet K0 N q).card : ℝ)) * ((1 - sl / 100) * Real.log (Mof N : ℝ)) ≤
      (1 + sl) * (1 - sl / 100) * a2 * ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) := by
    have hL := mul_le_mul_of_nonneg_left hlog3_ok hS_nn
    have hR := mul_le_mul_of_nonneg_right hcoeff
      (show 0 ≤ a2 * ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) by positivity)
    linarith [hL.trans htot_sum]
  have h1m : 0 < (1 - sl / 100) := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
  have hcancel : (∑ q ∈ Qmid, ((sliceSet K0 N q).card : ℝ)) * Real.log (Mof N : ℝ) ≤
      (1 + sl) * a2 * ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) := by
    have hmul : (1 - sl / 100) * ((∑ q ∈ Qmid, ((sliceSet K0 N q).card : ℝ)) * Real.log (Mof N : ℝ)) ≤
        (1 - sl / 100) * ((1 + sl) * a2 * ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N)) := by
      linarith
    exact le_of_mul_le_mul_left hmul h1m
  exact (le_div_iff₀ hlogM_pos).mpr hcancel

end TwoSidedPrimitiveChen
