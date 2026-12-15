import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtPrefix
import Conjectures.EmberEdisonNumberTheory.FrontierTypeI2Circle.PerronTools.DirichletSeries.Perron
import Conjectures.EmberEdisonNumberTheory.FrontierTypeI2Circle.PerronTools.DirichletSeries.PerronKernelUniform

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieveTwistPerron (v0.2.0).
Adapted for Goldbach Proofs.

-/

open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open FrontierPerronTools.DirichletSeries (perronKernel dirichletContourIntegral
  dirichletContourIntegral_eq_tsum norm_perronKernel_lt_one_le norm_perronKernel_gt_one_sub_one_le
  norm_perronKernel_le_two_mul_rpow)

namespace Goldbach.DSTwist

private theorem one_sub_inv_le_log {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ Real.log x := by
  have h := Real.add_one_le_exp (-Real.log x)
  rw [Real.exp_neg, Real.exp_log hx] at h
  linarith

private theorem half_le_log_of_two_le {x : ℝ} (hx : 2 ≤ x) : 1 / 2 ≤ Real.log x := by
  have h1 : 1 / 2 ≤ Real.log 2 := by
    have h := one_sub_inv_le_log (by norm_num : (0 : ℝ) < 2)
    rw [show (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at h
    exact h
  have h2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  linarith

private theorem log_le_rpow_div {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have h1 : 1 + Real.log x * ε ≤ x ^ ε := by
    rw [Real.rpow_def_of_pos hx ε]
    linarith [Real.add_one_le_exp (Real.log x * ε)]
  rw [le_div_iff₀ hε]
  linarith

private theorem inv_rpow_add_two_le_sub {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    1 / ((i + 1 + 1 : ℕ) : ℝ) ^ (1 + ε) ≤
      (1 / ε) * (1 / ((i + 1 : ℕ) : ℝ) ^ ε - 1 / ((i + 1 + 1 : ℕ) : ℝ) ^ ε) := by
  let a : ℝ := ((i + 1 : ℕ) : ℝ)
  let b : ℝ := ((i + 1 + 1 : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hb_eq : b = a + 1 := by
    dsimp [a, b]
    push_cast
    ring
  have hlog : 1 - a / b ≤ Real.log (b / a) := by
    have h := one_sub_inv_le_log (div_pos hb ha)
    have hinv : (b / a)⁻¹ = a / b := by field_simp [ha.ne', hb.ne'] <;> ring
    linarith
  have hexp : 1 + Real.log (b / a) * ε ≤ (b / a) ^ ε := by
    have h1 := Real.add_one_le_exp (Real.log (b / a) * ε)
    rw [← Real.rpow_def_of_pos (div_pos hb ha) ε] at h1
    linarith
  have hkey : ε * a ^ ε ≤ (b ^ ε - a ^ ε) * b := by
    have hmul : a ^ ε * (1 + Real.log (b / a) * ε) ≤ a ^ ε * (b / a) ^ ε :=
      mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ha.le ε)
    have hrw : a ^ ε * (b / a) ^ ε = b ^ ε := by
      rw [Real.div_rpow hb.le ha.le]
      field_simp [(Real.rpow_pos_of_pos ha ε).ne'] <;> ring
    rw [hrw] at hmul
    have hlog' : ε * a ^ ε * (1 - a / b) ≤ ε * a ^ ε * Real.log (b / a) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have hsub : a ^ ε * (1 + Real.log (b / a) * ε) = a ^ ε + ε * a ^ ε * Real.log (b / a) := by
      ring
    rw [hsub] at hmul
    have hstep : ε * a ^ ε * (1 - a / b) ≤ b ^ ε - a ^ ε := by linarith
    have hstep2 : ε * a ^ ε * (1 - a / b) * b ≤ (b ^ ε - a ^ ε) * b :=
      mul_le_mul_of_nonneg_right hstep hb.le
    have hstep3 : ε * a ^ ε * (1 - a / b) * b = ε * a ^ ε := by
      rw [hb_eq]
      field_simp [ne_of_gt (by positivity : 0 < a + 1)] <;> ring
    linarith
  have hfin : ε * a ^ ε * b ^ ε ≤ (b ^ ε - a ^ ε) * b ^ (1 + ε) := by
    calc ε * a ^ ε * b ^ ε ≤ (b ^ ε - a ^ ε) * b * b ^ ε :=
          mul_le_mul_of_nonneg_right hkey (Real.rpow_nonneg hb.le ε)
      _ = (b ^ ε - a ^ ε) * (b * b ^ ε) := by ring
      _ = (b ^ ε - a ^ ε) * b ^ (1 + ε) := by
          rw [Real.rpow_add hb 1 ε, Real.rpow_one]
  have hdiff : (1 / ε) * (1 / a ^ ε - 1 / b ^ ε) = (b ^ ε - a ^ ε) / (ε * a ^ ε * b ^ ε) := by
    field_simp [hε.ne', (Real.rpow_pos_of_pos ha ε).ne', (Real.rpow_pos_of_pos hb ε).ne'] <;> ring
  change 1 / b ^ (1 + ε) ≤ (1 / ε) * (1 / a ^ ε - 1 / b ^ ε)
  rw [hdiff, div_le_div_iff₀ (Real.rpow_pos_of_pos hb (1 + ε)) (by positivity)]
  linarith

private theorem tsum_one_div_rpow_le {ε : ℝ} (hε : 0 < ε) :
    ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + ε) ≤ 1 + 1 / ε := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (1 + ε)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  refine le_of_tendsto hs.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun K => ?_)
  rcases K with _ | _ | K
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · rw [Finset.sum_range_succ (fun n : ℕ => 1 / (n : ℝ) ^ (1 + ε)) 0,
      Finset.range_zero, Finset.sum_empty, zero_add]
    rw [Nat.cast_zero, Real.zero_rpow (ne_of_gt (by positivity : 0 < 1 + ε)), div_zero]
    positivity
  · simp only [Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ (1 + ε) = 0 := by
      rw [Nat.cast_zero, Real.zero_rpow (ne_of_gt (by positivity : 0 < 1 + ε)), div_zero]
    have h1 : (1 : ℝ) / ((0 + 1 : ℕ) : ℝ) ^ (1 + ε) = 1 := by simp
    rw [h0, h1]
    suffices hsum : ∑ i ∈ Finset.range K, 1 / ((i + 1 + 1 : ℕ) : ℝ) ^ (1 + ε) ≤ 1 / ε by linarith
    have htel : ∑ i ∈ Finset.range K,
        (1 / ((i + 1 : ℕ) : ℝ) ^ ε - 1 / ((i + 1 + 1 : ℕ) : ℝ) ^ ε) =
        1 - 1 / ((K + 1 : ℕ) : ℝ) ^ ε := by
      induction K with
      | zero =>
        rw [Finset.range_zero, Finset.sum_empty]
        change 0 = 1 - 1 / ((1 : ℕ) : ℝ) ^ ε
        rw [Nat.cast_one, Real.one_rpow]
        ring
      | succ k ih =>
        rw [Finset.sum_range_succ
          (fun i : ℕ => 1 / ((i + 1 : ℕ) : ℝ) ^ ε -
            1 / ((i + 1 + 1 : ℕ) : ℝ) ^ ε) k, ih]
        ring
    calc ∑ i ∈ Finset.range K, 1 / ((i + 1 + 1 : ℕ) : ℝ) ^ (1 + ε)
        ≤ ∑ i ∈ Finset.range K, (1 / ε) * (1 / ((i + 1 : ℕ) : ℝ) ^ ε -
            1 / ((i + 1 + 1 : ℕ) : ℝ) ^ ε) :=
          Finset.sum_le_sum fun i _ => inv_rpow_add_two_le_sub hε i
      _ = (1 / ε) * ∑ i ∈ Finset.range K,
            (1 / ((i + 1 : ℕ) : ℝ) ^ ε - 1 / ((i + 1 + 1 : ℕ) : ℝ) ^ ε) := by
          rw [← Finset.mul_sum]
      _ = (1 / ε) * (1 - 1 / ((K + 1 : ℕ) : ℝ) ^ ε) := by rw [htel]
      _ ≤ (1 / ε) * 1 := mul_le_mul_of_nonneg_left
            (by linarith [show 0 ≤ 1 / ((K + 1 : ℕ) : ℝ) ^ ε by positivity]) (by positivity)
      _ = 1 / ε := mul_one _

private theorem sum_range_one_div_succ_le (m : ℕ) :
    ∑ i ∈ Finset.range m, 1 / ((i : ℝ) + 1) ≤ 1 + Real.log m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [Finset.sum_range_succ]
      have hstep : 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤
          Real.log ((k + 1 + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
        have h := one_sub_inv_le_log hpos
        have hinv : (((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))⁻¹ =
            ((k + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ) := by
          field_simp [ne_of_gt (by positivity : 0 < ((k + 1 : ℕ) : ℝ)),
            ne_of_gt (by positivity : 0 < ((k + 1 + 1 : ℕ) : ℝ))] <;> ring
        have hlog : Real.log (((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) =
            Real.log ((k + 1 + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) :=
          Real.log_div (by positivity) (by positivity)
        have hsub : (1 : ℝ) - ((k + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ) =
            1 / (((k + 1 : ℕ) : ℝ) + 1) := by
          have hb : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hb]
          field_simp [ne_of_gt (by positivity : 0 < ((k + 1 : ℕ) : ℝ) + 1)] <;> ring
        rw [hinv, hlog] at h
        rw [← hsub]
        exact h
      linarith [ih, hstep]

private theorem sum_Icc_one_sub_add_one (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 m, 1 / ((m - n + 1 : ℕ) : ℝ) = ∑ i ∈ Finset.range m, 1 / ((i : ℝ) + 1) := by
  have hIcc : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
  have hlen : m + 1 - 1 = m := by omega
  have hsub : ∀ i ∈ Finset.range m, ((m - (1 + i) + 1 : ℕ) : ℝ) = ((m - 1 - i : ℕ) : ℝ) + 1 := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 : m - (1 + i) = m - 1 - i := by omega
    rw [h1, Nat.cast_add, Nat.cast_one]
  rw [hIcc, Finset.sum_Ico_eq_sum_range (fun n : ℕ => 1 / ((m - n + 1 : ℕ) : ℝ)) 1 (m + 1), hlen]
  calc ∑ i ∈ Finset.range m, 1 / ((m - (1 + i) + 1 : ℕ) : ℝ)
      = ∑ i ∈ Finset.range m, 1 / (((m - 1 - i : ℕ) : ℝ) + 1) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hsub i hi]
    _ = ∑ i ∈ Finset.range m, 1 / ((i : ℝ) + 1) :=
        Finset.sum_range_reflect (fun j : ℕ => 1 / ((j : ℝ) + 1)) m

private theorem sum_Icc_add_one (a d : ℕ) :
    ∑ n ∈ Finset.Icc (a + 1) (a + d), 1 / ((n - a : ℕ) : ℝ) =
      ∑ i ∈ Finset.range d, 1 / ((i : ℝ) + 1) := by
  have hIcc : Finset.Icc (a + 1) (a + d) = Finset.Ico (a + 1) (a + d + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
  have hlen : a + d + 1 - (a + 1) = d := by omega
  have hsub : ∀ i ∈ Finset.range d, (a + 1 + i - a : ℕ) = i + 1 := fun i _ => by omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range (fun n : ℕ => 1 / ((n - a : ℕ) : ℝ)) (a + 1) (a + d + 1),
    hlen]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hsub i hi]
  push_cast
  ring

private theorem harmonic_dist_le {u : ℝ} (hu0 : 0 < u) (hu2 : 2 ≤ u) (T : Finset ℕ)
    (hT : ∀ n ∈ T, 1 ≤ n ∧ n ≤ ⌊2 * u⌋₊ ∧ 1 ≤ |u - (n : ℝ)|) :
    ∑ n ∈ T, 1 / |u - (n : ℝ)| ≤ 5 + 2 * Real.log u := by
  let m : ℕ := ⌊u⌋₊
  let M : ℕ := ⌊2 * u⌋₊
  have hmu : (m : ℝ) ≤ u := Nat.floor_le hu0.le
  have hmu1 : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
  have hm2 : 2 ≤ m := (Nat.le_floor_iff hu0.le).mpr (by exact_mod_cast hu2)
  have hM : m + 2 ≤ M :=
    (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast (by linarith : (m : ℝ) + 2 ≤ 2 * u))
  have hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 2) hm2
  have hmM : m ≤ M :=
    Nat.le_trans (Nat.le_trans (Nat.le_succ m) (Nat.le_succ (m + 1))) hM
  have hm_lt_M : m < M :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_trans (Nat.le_succ (m + 1)) hM)
  have hMsub2 : 2 ≤ M - m :=
    Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hM)
  have hMsub1 : 1 ≤ M - m := Nat.le_trans (by decide : 1 ≤ 2) hMsub2
  have hsplit : ∑ n ∈ T, 1 / |u - (n : ℝ)| =
      ∑ n ∈ T.filter (fun n : ℕ => n ≤ m), 1 / |u - (n : ℝ)| +
        ∑ n ∈ T.filter (fun n : ℕ => ¬ n ≤ m), 1 / |u - (n : ℝ)| :=
    (Finset.sum_filter_add_sum_filter_not T (fun n : ℕ => n ≤ m)
      (fun n : ℕ => 1 / |u - (n : ℝ)|)).symm
  have hlow : ∑ n ∈ T.filter (fun n : ℕ => n ≤ m), 1 / |u - (n : ℝ)| ≤ 2 + Real.log u := by
    let g : ℕ → ℝ := fun n => 1 / ((m - n : ℕ) : ℝ) + (if n = m then 1 else 0)
    have hpt : ∀ n ∈ T.filter (fun n : ℕ => n ≤ m), 1 / |u - (n : ℝ)| ≤ g n := by
      intro n hn
      obtain ⟨hnT, hnm⟩ := Finset.mem_filter.mp hn
      obtain ⟨_, _, hfar⟩ := hT n hnT
      by_cases h : n = m
      · have hR : (n : ℝ) = (m : ℝ) := congrArg (fun k : ℕ => (k : ℝ)) h
        have hpos : 0 ≤ u - (n : ℝ) := by linarith [hR, hmu]
        have h1 : 1 ≤ u - (n : ℝ) := by
          rw [abs_of_nonneg hpos] at hfar
          exact hfar
        have h2 : 1 / |u - (n : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg hpos, div_le_one (by linarith [h1])]
          exact h1
        have h3 : g n = 1 := by
          dsimp [g]
          rw [h, if_pos rfl, Nat.sub_self, Nat.cast_zero, div_zero, zero_add]
        linarith [h2, h3]
      · have hlt : n < m := lt_of_le_of_ne hnm h
        have hsucc : n + 1 ≤ m := Nat.succ_le_of_lt hlt
        have hsub1 : 1 ≤ m - n := Nat.le_sub_of_add_le (by simpa only [Nat.add_comm n 1] using hsucc)
        have hposNat : 0 < m - n := Nat.lt_of_lt_of_le (by decide : 0 < 1) hsub1
        have hpos : 0 < ((m - n : ℕ) : ℝ) := Nat.cast_pos.mpr hposNat
        have hle : ((m - n : ℕ) : ℝ) ≤ u - (n : ℝ) := by
          have h2 : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) :=
            Nat.cast_sub (Nat.le_of_lt hlt)
          linarith [h2, hmu]
        have hpos2 : 0 < u - (n : ℝ) := by linarith [hle, hpos]
        have h3 : g n = 1 / ((m - n : ℕ) : ℝ) := by
          dsimp [g]
          rw [if_neg h, add_zero]
        rw [h3, abs_of_pos hpos2]
        exact one_div_le_one_div_of_le hpos hle
    have hsub : T.filter (fun n : ℕ => n ≤ m) ⊆ insert m (Finset.Icc 1 (m - 1)) := by
      intro n hn
      obtain ⟨hnT, hnm⟩ := Finset.mem_filter.mp hn
      have hn1 := (hT n hnT).1
      by_cases h : n = m
      · exact Finset.mem_insert.mpr (Or.inl h)
      · have hlt : n < m := lt_of_le_of_ne hnm h
        have hsucc : n + 1 ≤ m := Nat.succ_le_of_lt hlt
        have hupper : n ≤ m - 1 := Nat.le_sub_of_add_le hsucc
        have hmem : n ∈ Finset.Icc 1 (m - 1) :=
          Finset.mem_Icc.mpr ⟨hn1, hupper⟩
        exact Finset.mem_insert.mpr (Or.inr hmem)
    calc ∑ n ∈ T.filter (fun n : ℕ => n ≤ m), 1 / |u - (n : ℝ)|
        ≤ ∑ n ∈ T.filter (fun n : ℕ => n ≤ m), g n := Finset.sum_le_sum hpt
      _ ≤ ∑ n ∈ insert m (Finset.Icc 1 (m - 1)), g n := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => ?_)
          dsimp [g]
          have hnn : (0 : ℝ) ≤ 1 / ((m - n : ℕ) : ℝ) :=
            div_nonneg zero_le_one (Nat.cast_nonneg _)
          split_ifs <;> linarith
      _ = g m + ∑ n ∈ Finset.Icc 1 (m - 1), g n := by
          refine Finset.sum_insert ?_
          intro hmem
          obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hmem
          have hbad : (m - 1) + 1 ≤ m - 1 := by
            rw [Nat.sub_add_cancel hm1]
            exact h2
          exact Nat.not_succ_le_self (m - 1) hbad
      _ = 1 + ∑ n ∈ Finset.Icc 1 (m - 1), 1 / ((m - n : ℕ) : ℝ) := by
          have hgm : g m = 1 := by
            dsimp [g]
            rw [Nat.sub_self, Nat.cast_zero, div_zero, if_pos rfl, zero_add]
          have hrest : ∑ n ∈ Finset.Icc 1 (m - 1), g n =
              ∑ n ∈ Finset.Icc 1 (m - 1), 1 / ((m - n : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            obtain ⟨_, hn2⟩ := Finset.mem_Icc.mp hn
            dsimp [g]
            have hne : n ≠ m := by
              intro hnm
              rw [hnm] at hn2
              have hbad : (m - 1) + 1 ≤ m - 1 := by
                rw [Nat.sub_add_cancel hm1]
                exact hn2
              exact Nat.not_succ_le_self (m - 1) hbad
            rw [if_neg hne, add_zero]
          rw [hgm, hrest]
      _ = 1 + ∑ n ∈ Finset.Icc 1 (m - 1), 1 / (((m - 1) - n + 1 : ℕ) : ℝ) := by
          have hconv : ∑ n ∈ Finset.Icc 1 (m - 1), 1 / ((m - n : ℕ) : ℝ) =
              ∑ n ∈ Finset.Icc 1 (m - 1), 1 / (((m - 1) - n + 1 : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            obtain ⟨_, hn2⟩ := Finset.mem_Icc.mp hn
            have hqn : ((m - 1) - n) + n = m - 1 := Nat.sub_add_cancel hn2
            have hleft : (m - n) + n = m :=
              Nat.sub_add_cancel (Nat.le_trans hn2 (Nat.sub_le m 1))
            have hright : (((m - 1) - n) + 1) + n = m := by
              calc (((m - 1) - n) + 1) + n
                  = ((m - 1) - n) + (1 + n) := Nat.add_assoc ((m - 1) - n) 1 n
                _ = ((m - 1) - n) + (n + 1) := by rw [Nat.add_comm 1 n]
                _ = (((m - 1) - n) + n) + 1 := (Nat.add_assoc ((m - 1) - n) n 1).symm
                _ = (m - 1) + 1 := by rw [hqn]
                _ = m := Nat.sub_add_cancel hm1
            have hnat : m - n = (m - 1) - n + 1 :=
              Nat.add_right_cancel (hleft.trans hright.symm)
            exact congrArg (fun k : ℕ => (1 : ℝ) / (k : ℝ)) hnat
          rw [hconv]
      _ = 1 + ∑ i ∈ Finset.range (m - 1), 1 / ((i : ℝ) + 1) := by
          rw [sum_Icc_one_sub_add_one (m - 1)]
      _ ≤ 2 + Real.log u := by
          have h1 : ∑ i ∈ Finset.range (m - 1), 1 / ((i : ℝ) + 1) ≤
              1 + Real.log ((m - 1 : ℕ) : ℝ) :=
            sum_range_one_div_succ_le (m - 1)
          have hpos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
            have h1lt : 1 < m := Nat.lt_of_lt_of_le (by decide : 1 < 2) hm2
            have hsucc : 1 + 1 ≤ m := Nat.succ_le_of_lt h1lt
            have hsub1 : 1 ≤ m - 1 := Nat.le_sub_of_add_le hsucc
            have hposNat : 0 < m - 1 := Nat.lt_of_lt_of_le (by decide : 0 < 1) hsub1
            exact Nat.cast_pos.mpr hposNat
          have hle : ((m - 1 : ℕ) : ℝ) ≤ u := by
            have h2 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
            linarith [h2, hmu]
          have hlog : Real.log ((m - 1 : ℕ) : ℝ) ≤ Real.log u := Real.log_le_log hpos hle
          linarith [h1, hlog]
  have hhigh : ∑ n ∈ T.filter (fun n : ℕ => ¬ n ≤ m), 1 / |u - (n : ℝ)| ≤ 3 + Real.log u := by
    let g : ℕ → ℝ := fun n => 1 / ((n - (m + 1) : ℕ) : ℝ) + (if n = m + 1 then 1 else 0)
    have hpt : ∀ n ∈ T.filter (fun n : ℕ => ¬ n ≤ m), 1 / |u - (n : ℝ)| ≤ g n := by
      intro n hn
      obtain ⟨hnT, hnm⟩ := Finset.mem_filter.mp hn
      obtain ⟨_, hnM, hfar⟩ := hT n hnT
      have hmn : m < n := not_le.mp hnm
      have hmn1 : m + 1 ≤ n := Nat.succ_le_of_lt hmn
      have hnM' : n ≤ M := hnM
      have hneg : u - (n : ℝ) < 0 := by
        have h4' : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn1
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_one]
        have h4 : (m : ℝ) + 1 ≤ (n : ℝ) := by
          exact Eq.mp (congrArg (fun x : ℝ => x ≤ (n : ℝ)) hcast) h4'
        linarith [h4, hmu1]
      by_cases h : n = m + 1
      · have h1 : 1 ≤ (n : ℝ) - u := by
          rw [abs_of_neg hneg] at hfar
          linarith [hfar]
        have h2 : 1 / |u - (n : ℝ)| ≤ 1 := by
          rw [abs_of_neg hneg, div_le_one (by linarith [h1])]
          linarith [h1]
        have h3 : g n = 1 := by
          dsimp [g]
          rw [h, if_pos rfl, Nat.sub_self, Nat.cast_zero, div_zero, zero_add]
        linarith [h2, h3]
      · have hgt : m + 1 < n := lt_of_le_of_ne hmn1 (Ne.symm h)
        have hsucc : m + 1 + 1 ≤ n := Nat.succ_le_of_lt hgt
        have hsub1 : 1 ≤ n - (m + 1) := Nat.le_sub_of_add_le (by simpa only [Nat.add_comm (m + 1) 1] using hsucc)
        have hposNat : 0 < n - (m + 1) := Nat.lt_of_lt_of_le (by decide : 0 < 1) hsub1
        have hpos : 0 < ((n - (m + 1) : ℕ) : ℝ) := by
          exact Nat.cast_pos.mpr hposNat
        have hle : ((n - (m + 1) : ℕ) : ℝ) ≤ (n : ℝ) - u := by
          have h2 : ((n - (m + 1) : ℕ) : ℝ) = (n : ℝ) - ((m + 1 : ℕ) : ℝ) :=
            Nat.cast_sub hmn1
          have h3 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          linarith [h2, h3, hmu1]
        have h3' : g n = 1 / ((n - (m + 1) : ℕ) : ℝ) := by
          dsimp [g]
          rw [if_neg h, add_zero]
        rw [h3', abs_of_neg hneg, show -(u - (n : ℝ)) = (n : ℝ) - u by ring]
        exact one_div_le_one_div_of_le hpos hle
    have hsub : T.filter (fun n : ℕ => ¬ n ≤ m) ⊆
        insert (m + 1) (Finset.Icc (m + 1 + 1) (m + 1 + (M - m - 1))) := by
      intro n hn
      obtain ⟨hnT, hnm⟩ := Finset.mem_filter.mp hn
      have hnM := (hT n hnT).2.1
      have hmn : m < n := not_le.mp hnm
      have hnM' : n ≤ M := hnM
      by_cases h : n = m + 1
      · exact Finset.mem_insert.mpr (Or.inl h)
      · have hmn1 : m + 1 ≤ n := Nat.succ_le_of_lt hmn
        have hgt : m + 1 < n := lt_of_le_of_ne hmn1 (Ne.symm h)
        have hlower : m + 1 + 1 ≤ n := Nat.succ_le_of_lt hgt
        have hd_eq : 1 + (M - m - 1) = M - m := by
          exact (Nat.add_comm 1 (M - m - 1)).trans (Nat.sub_add_cancel hMsub1)
        have hupper_eq : m + 1 + (M - m - 1) = M := by
          have hstep1 : m + 1 + (M - m - 1) = m + (1 + (M - m - 1)) :=
            Nat.add_assoc m 1 (M - m - 1)
          have hstep2 : m + (1 + (M - m - 1)) = m + (M - m) :=
            congrArg (fun k : ℕ => m + k) hd_eq
          have hstep3 : m + (M - m) = (M - m) + m := Nat.add_comm m (M - m)
          have hstep4 : (M - m) + m = M := Nat.sub_add_cancel hmM
          exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))
        have hupper : n ≤ m + 1 + (M - m - 1) :=
          Eq.mpr (congrArg (fun k : ℕ => n ≤ k) hupper_eq) hnM'
        have hmem : n ∈ Finset.Icc (m + 1 + 1) (m + 1 + (M - m - 1)) :=
          Finset.mem_Icc.mpr ⟨hlower, hupper⟩
        exact Finset.mem_insert.mpr (Or.inr hmem)
    calc ∑ n ∈ T.filter (fun n : ℕ => ¬ n ≤ m), 1 / |u - (n : ℝ)|
        ≤ ∑ n ∈ T.filter (fun n : ℕ => ¬ n ≤ m), g n := Finset.sum_le_sum hpt
      _ ≤ ∑ n ∈ insert (m + 1) (Finset.Icc (m + 1 + 1) (m + 1 + (M - m - 1))), g n := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => ?_)
          dsimp [g]
          have hnn : (0 : ℝ) ≤ 1 / ((n - (m + 1) : ℕ) : ℝ) :=
            div_nonneg zero_le_one (Nat.cast_nonneg _)
          split_ifs <;> linarith
      _ = g (m + 1) + ∑ n ∈ Finset.Icc (m + 1 + 1) (m + 1 + (M - m - 1)), g n := by
          refine Finset.sum_insert ?_
          intro hmem
          obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hmem
          exact Nat.not_succ_le_self (m + 1) h1
      _ = 1 + ∑ n ∈ Finset.Icc (m + 1 + 1) (m + 1 + (M - m - 1)), 1 / ((n - (m + 1) : ℕ) : ℝ) := by
          have hg1 : g (m + 1) = 1 := by
            dsimp [g]
            rw [Nat.sub_self, Nat.cast_zero, div_zero, if_pos rfl, zero_add]
          have hrest : ∑ n ∈ Finset.Icc (m + 1 + 1) (m + 1 + (M - m - 1)), g n =
              ∑ n ∈ Finset.Icc (m + 1 + 1) (m + 1 + (M - m - 1)), 1 / ((n - (m + 1) : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn
            dsimp [g]
            have hne : n ≠ m + 1 := by
              intro hnm
              rw [hnm] at hn1
              exact Nat.not_succ_le_self (m + 1) hn1
            rw [if_neg hne, add_zero]
          rw [hg1, hrest]
      _ = 1 + ∑ i ∈ Finset.range (M - m - 1), 1 / ((i : ℝ) + 1) := by
          rw [sum_Icc_add_one (m + 1) (M - m - 1)]
      _ ≤ 3 + Real.log u := by
          have h1 : ∑ i ∈ Finset.range (M - m - 1), 1 / ((i : ℝ) + 1) ≤
              1 + Real.log ((M - m - 1 : ℕ) : ℝ) := sum_range_one_div_succ_le (M - m - 1)
          have hpos : (0 : ℝ) < ((M - m - 1 : ℕ) : ℝ) := by
            have htwo : 1 + 1 ≤ M - m := hMsub2
            have hsub1 : 1 ≤ M - m - 1 := Nat.le_sub_of_add_le htwo
            have hposNat : 0 < M - m - 1 := Nat.lt_of_lt_of_le (by decide : 0 < 1) hsub1
            exact Nat.cast_pos.mpr hposNat
          have hle : ((M - m - 1 : ℕ) : ℝ) ≤ 2 * u := by
            have h2 : ((M - m - 1 : ℕ) : ℝ) ≤ ((M - m : ℕ) : ℝ) := by
              exact_mod_cast Nat.sub_le (M - m) 1
            have h2' : ((M - m : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M m
            have h3 : (M : ℝ) ≤ 2 * u := Nat.floor_le (by positivity)
            linarith [h2, h2', h3]
          have hlog : Real.log ((M - m - 1 : ℕ) : ℝ) ≤ Real.log (2 * u) :=
            Real.log_le_log hpos hle
          have hlog2u : Real.log (2 * u) = Real.log 2 + Real.log u :=
            Real.log_mul (by norm_num) hu0.ne'
          have hlog2 : Real.log 2 ≤ 1 := by
            have h := Real.add_one_le_exp (Real.log 2)
            rw [Real.exp_log (by norm_num)] at h
            linarith
          linarith [h1, hlog, hlog2u, hlog2]
  linarith [hsplit, hlow, hhigh]

private theorem perron_far_error_bound (a : ℕ → ℂ) (u T : ℝ) (n : ℕ)
    (han : ∀ n : ℕ, ‖a n‖ ≤ Real.log n)
    (hu0 : 0 < u) (hT0 : 0 < T) (hL0 : 0 < Real.log u)
    (hσ0 : 0 < 1 + 1 / Real.log u) (hE4 : Real.exp 1 ≤ 4)
    (hn_pos : (0 : ℝ) < n) (hfar : (n : ℝ) < u / 2 ∨ 2 * u < n) :
    ‖a n‖ * ‖perronKernel (u / (n : ℝ)) (1 + 1 / Real.log u) T -
      (if 1 ≤ u / (n : ℝ) then (1 : ℂ) else 0)‖ ≤
      12 * u * Real.log u / T * (1 / (n : ℝ) ^ (1 + 1 / (2 * Real.log u))) := by
  let L : ℝ := Real.log u
  let σ : ℝ := 1 + 1 / L
  let δ : ℕ → ℂ := fun n => if 1 ≤ u / (n : ℝ) then 1 else 0
  have hy_pos : 0 < u / (n : ℝ) := div_pos hu0 hn_pos
  have hlog : 1 / 2 ≤ |Real.log (u / (n : ℝ))| := by
    rcases hfar with hlow | hhigh
    · have hlow' : 2 * (n : ℝ) < u := by
        have h := mul_lt_mul_of_pos_left hlow (by norm_num : (0 : ℝ) < 2)
        have h2' : 2 * (u / 2) = u := by ring
        rw [h2'] at h
        exact h
      have h2 : (2 : ℝ) ≤ u / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        linarith [hlow']
      have h1 : 1 / 2 ≤ Real.log (u / (n : ℝ)) := half_le_log_of_two_le h2
      rw [abs_of_pos (by linarith [h1, show (0 : ℝ) < 1 / 2 by norm_num])]
      exact h1
    · have h2 : (2 : ℝ) ≤ (n : ℝ) / u := by
        rw [le_div_iff₀ hu0]
        linarith [hhigh]
      have h1 : 1 / 2 ≤ Real.log ((n : ℝ) / u) := half_le_log_of_two_le h2
      have h3 : Real.log (u / (n : ℝ)) = -Real.log ((n : ℝ) / u) := by
        rw [Real.log_div hu0.ne' hn_pos.ne', Real.log_div hn_pos.ne' hu0.ne']
        ring
      rw [h3, abs_neg, abs_of_pos (by linarith [h1, show (0 : ℝ) < 1 / 2 by norm_num])]
      exact h1
  have hkern : ‖perronKernel (u / (n : ℝ)) σ T - δ n‖ ≤
      (u / (n : ℝ)) ^ σ / (Real.pi * T * (1 / 2)) := by
    rcases hfar with hlow | hhigh
    · have hlow' : 2 * (n : ℝ) < u := by
        have h := mul_lt_mul_of_pos_left hlow (by norm_num : (0 : ℝ) < 2)
        have h2' : 2 * (u / 2) = u := by ring
        rw [h2'] at h
        exact h
      have hy1 : 1 < u / (n : ℝ) := by
        rw [one_lt_div hn_pos]
        linarith [hlow']
      have hδ : δ n = 1 := by
        dsimp [δ]
        rw [if_pos hy1.le]
      rw [hδ]
      have hk := norm_perronKernel_gt_one_sub_one_le hy1 hσ0 hT0
      have hlog' : 1 / 2 ≤ Real.log (u / (n : ℝ)) := by
        rw [abs_of_pos (Real.log_pos hy1)] at hlog
        exact hlog
      refine hk.trans ?_
      refine div_le_div_of_nonneg_left (by positivity) ?_ ?_
      · exact mul_pos (mul_pos Real.pi_pos hT0) (by norm_num)
      · exact mul_le_mul_of_nonneg_left hlog' (mul_pos Real.pi_pos hT0).le
    · have hy1 : u / (n : ℝ) < 1 := by
        rw [div_lt_one hn_pos]
        linarith [hhigh]
      have hδ : δ n = 0 := by
        dsimp [δ]
        rw [if_neg (not_le.mpr hy1)]
      rw [hδ, sub_zero]
      have hk := norm_perronKernel_lt_one_le hy_pos hy1 hσ0 hT0
      refine hk.trans ?_
      refine div_le_div_of_nonneg_left (by positivity) ?_ ?_
      · exact mul_pos (mul_pos Real.pi_pos hT0) (by norm_num)
      · exact mul_le_mul_of_nonneg_left hlog (mul_pos Real.pi_pos hT0).le
  have hu_pow : u ^ σ ≤ 4 * u := by
    have h1 : u ^ σ = u * u ^ (1 / L) := by
      dsimp [σ]
      rw [Real.rpow_add hu0 1 (1 / L), Real.rpow_one]
    have h2 : u ^ (1 / L) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hu0 (1 / L)]
      have hLne : Real.log u ≠ 0 := hL0.ne'
      have h3 : Real.log u * (1 / L) = 1 := by
        dsimp [L]
        field_simp [hLne] <;> ring
      rw [h3]
    calc u ^ σ = u * u ^ (1 / L) := h1
      _ = u * Real.exp 1 := by rw [h2]
      _ ≤ u * 4 := mul_le_mul_of_nonneg_left hE4 hu0.le
      _ = 4 * u := by ring
  have hn_pow : (n : ℝ) ^ σ = (n : ℝ) * (n : ℝ) ^ (1 / L) := by
    dsimp [σ]
    rw [Real.rpow_add hn_pos 1 (1 / L), Real.rpow_one]
  have hpow : (u / (n : ℝ)) ^ σ ≤ 4 * u / ((n : ℝ) * (n : ℝ) ^ (1 / L)) := by
    rw [Real.div_rpow hu0.le hn_pos.le, hn_pow]
    exact div_le_div_of_nonneg_right hu_pow (by positivity)
  let e : ℝ := 1 / (2 * L)
  have he : 0 < e := by dsimp only [e]; positivity
  have hlog_n : Real.log (n : ℝ) ≤ 2 * L * (n : ℝ) ^ e := by
    have hlog := log_le_rpow_div hn_pos he
    have h2L : 2 * L ≠ 0 := ne_of_gt (by positivity)
    have hrecip : e⁻¹ = 2 * L := by
      simp only [e, one_div, inv_inv]
    simpa only [div_eq_mul_inv, hrecip, mul_comm] using hlog
  have hsplit : (n : ℝ) ^ (1 / L) = (n : ℝ) ^ e * (n : ℝ) ^ e := by
    have hexp : 1 / L = e + e := by
      dsimp only [e]
      field_simp [hL0.ne'] <;> ring
    rw [hexp, Real.rpow_add hn_pos]
  have hden : (n : ℝ) ^ (1 + e) = (n : ℝ) * (n : ℝ) ^ e := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  change ‖a n‖ * ‖perronKernel (u / (n : ℝ)) σ T - δ n‖ ≤
    12 * u * L / T * (1 / (n : ℝ) ^ (1 + e))
  calc ‖a n‖ * ‖perronKernel (u / (n : ℝ)) σ T - δ n‖
      ≤ (2 * L * (n : ℝ) ^ e) * ‖perronKernel (u / (n : ℝ)) σ T - δ n‖ :=
      mul_le_mul_of_nonneg_right ((han n).trans hlog_n) (norm_nonneg _)
    _ ≤ (2 * L * (n : ℝ) ^ e) * ((u / (n : ℝ)) ^ σ / (Real.pi * T * (1 / 2))) :=
      mul_le_mul_of_nonneg_left hkern (by positivity)
    _ ≤ (2 * L * (n : ℝ) ^ e) *
          ((4 * u / ((n : ℝ) * (n : ℝ) ^ (1 / L))) / (Real.pi * T * (1 / 2))) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hpow (by positivity)) (by positivity)
    _ = (16 / Real.pi) * (u * L / T * (1 / (n : ℝ) ^ (1 + e))) := by
      rw [hsplit, hden]
      have hnp := (Real.rpow_pos_of_pos hn_pos e).ne'
      field_simp [hnp, hn_pos.ne', Real.pi_pos.ne', hT0.ne'] <;> ring
    _ ≤ 12 * (u * L / T * (1 / (n : ℝ) ^ (1 + e))) := by
      have hpi : (16 : ℝ) / Real.pi ≤ 12 := by
        rw [div_le_iff₀ Real.pi_pos]
        linarith only [Real.pi_gt_three]
      exact mul_le_mul_of_nonneg_right hpi (by positivity)
    _ = _ := by ring

private theorem perron_near_error_bound (a : ℕ → ℂ) (u T : ℝ) (n : ℕ)
    (han : ∀ n : ℕ, ‖a n‖ ≤ Real.log n)
    (hu0 : 0 < u) (hT0 : 0 < T) (hLhalf2 : 1 ≤ 2 * Real.log u)
    (hσ0 : 0 < 1 + 1 / Real.log u) (hσ3 : 1 + 1 / Real.log u ≤ 3)
    (hlog2 : Real.log 2 ≤ 1) (hE4 : Real.exp 1 ≤ 4) (hn_pos : (0 : ℝ) < n)
    (hge_half : u / 2 ≤ (n : ℝ)) (hle_2u : (n : ℝ) ≤ 2 * u) :
    ‖a n‖ * ‖perronKernel (u / (n : ℝ)) (1 + 1 / Real.log u) T -
      (if 1 ≤ u / (n : ℝ) then (1 : ℂ) else 0)‖ ≤
      387 * Real.log u * (if |u - (n : ℝ)| < 1 then 1 else 0) +
        (if 1 ≤ |u - (n : ℝ)| then
          192 * u * Real.log u / T / |u - (n : ℝ)| else 0) := by
  let L : ℝ := Real.log u
  have hL0 : 0 ≤ L := by
    change 0 ≤ Real.log u
    linarith only [hLhalf2]
  let σ : ℝ := 1 + 1 / L
  let δ : ℕ → ℂ := fun n => if 1 ≤ u / (n : ℝ) then 1 else 0
  change ‖a n‖ * ‖perronKernel (u / (n : ℝ)) σ T - δ n‖ ≤
    387 * L * (if |u - (n : ℝ)| < 1 then 1 else 0) +
      (if 1 ≤ |u - (n : ℝ)| then 192 * u * L / T / |u - (n : ℝ)| else 0)
  have hy_pos : 0 < u / (n : ℝ) := div_pos hu0 hn_pos
  have hy_le2 : u / (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hn_pos]
    linarith
  have hpow64 : (u / (n : ℝ)) ^ σ ≤ 64 := by
    calc (u / (n : ℝ)) ^ σ ≤ (2 : ℝ) ^ σ := Real.rpow_le_rpow hy_pos.le hy_le2 hσ0.le
      _ = Real.exp (Real.log 2 * σ) := Real.rpow_def_of_pos (by norm_num) σ
      _ ≤ Real.exp 3 := by
          refine Real.exp_le_exp.mpr ?_
          have hmul : Real.log 2 * σ ≤ 1 * 3 := mul_le_mul hlog2 hσ3 hσ0.le (by norm_num)
          linarith
      _ = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
          rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      _ ≤ 4 * 4 * 4 := by
          have h1 : Real.exp 1 * Real.exp 1 ≤ 4 * 4 :=
            mul_le_mul hE4 hE4 (by positivity) (by norm_num)
          exact mul_le_mul h1 hE4 (by positivity) (by norm_num)
      _ = 64 := by norm_num
  have hlog_n : Real.log (n : ℝ) ≤ 3 * L := by
    have h1 : Real.log (n : ℝ) ≤ Real.log (2 * u) := Real.log_le_log hn_pos hle_2u
    have h2 : Real.log (2 * u) = Real.log 2 + L := by
      rw [Real.log_mul (by norm_num) hu0.ne']
    linarith [h1, h2, hlog2, hLhalf2]
  by_cases hnear : |u - (n : ℝ)| < 1
  · have hkern : ‖perronKernel (u / (n : ℝ)) σ T - δ n‖ ≤ 129 := by
      have hk := norm_perronKernel_le_two_mul_rpow hy_pos hσ0 hT0
      have hδ : ‖δ n‖ ≤ 1 := by
        dsimp [δ]
        split_ifs <;> simp
      calc ‖perronKernel (u / (n : ℝ)) σ T - δ n‖
          ≤ ‖perronKernel (u / (n : ℝ)) σ T‖ + ‖δ n‖ := norm_sub_le _ _
        _ ≤ 2 * (u / (n : ℝ)) ^ σ + 1 := by linarith
        _ ≤ 2 * 64 + 1 := by linarith
        _ = 129 := by norm_num
    have hgn' : ‖a n‖ * ‖perronKernel (u / (n : ℝ)) σ T - δ n‖ ≤ 387 * L := by
      calc ‖a n‖ * ‖perronKernel (u / (n : ℝ)) σ T - δ n‖
          ≤ (3 * L) * ‖perronKernel (u / (n : ℝ)) σ T - δ n‖ :=
            mul_le_mul_of_nonneg_right ((han n).trans hlog_n) (norm_nonneg _)
        _ ≤ (3 * L) * 129 := mul_le_mul_of_nonneg_left hkern (mul_nonneg (by norm_num) hL0)
        _ = 387 * L := by ring
    rw [if_pos hnear, if_neg (not_le.mpr hnear), mul_one, add_zero]
    exact hgn'
  · have h1le : 1 ≤ |u - (n : ℝ)| := not_lt.mp hnear
    have hne : (n : ℝ) ≠ u := by
      intro heq
      rw [heq, sub_self, abs_zero] at h1le
      norm_num at h1le
    have hdist_pos : 0 < |u - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
    have hlog : |u - (n : ℝ)| / (2 * u) ≤ |Real.log (u / (n : ℝ))| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hy1 : 1 < u / (n : ℝ) := (one_lt_div hn_pos).mpr hlt
        have h1 : 1 - (n : ℝ) / u ≤ Real.log (u / (n : ℝ)) := by
          have h := one_sub_inv_le_log (div_pos hu0 hn_pos)
          have hinv : (u / (n : ℝ))⁻¹ = (n : ℝ) / u := by
            field_simp [hu0.ne', hn_pos.ne'] <;> ring
          rw [hinv] at h
          exact h
        have hpos : 0 ≤ u - (n : ℝ) := by linarith
        have h2 : |u - (n : ℝ)| / (2 * u) ≤ 1 - (n : ℝ) / u := by
          rw [abs_of_pos (by linarith), show 1 - (n : ℝ) / u = (u - (n : ℝ)) / u by
            field_simp [hu0.ne'] <;> ring]
          exact div_le_div_of_nonneg_left hpos (by positivity) (by linarith)
        rw [abs_of_pos (Real.log_pos hy1)]
        exact h2.trans h1
      · have hy1 : u / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hgt
        have h1 : 1 - u / (n : ℝ) ≤ Real.log ((n : ℝ) / u) := by
          have h := one_sub_inv_le_log (div_pos hn_pos hu0)
          have hinv : ((n : ℝ) / u)⁻¹ = u / (n : ℝ) := by
            field_simp [hu0.ne', hn_pos.ne'] <;> ring
          rw [hinv] at h
          exact h
        have hpos : 0 ≤ (n : ℝ) - u := by linarith
        have h2 : |u - (n : ℝ)| / (2 * u) ≤ 1 - u / (n : ℝ) := by
          have habs : |u - (n : ℝ)| = (n : ℝ) - u := by
            rw [abs_of_neg (by linarith)]
            ring
          rw [habs, show 1 - u / (n : ℝ) = ((n : ℝ) - u) / (n : ℝ) by
            field_simp [hn_pos.ne'] <;> ring]
          exact div_le_div_of_nonneg_left hpos (by positivity) hle_2u
        have h3 : Real.log (u / (n : ℝ)) = -Real.log ((n : ℝ) / u) := by
          rw [Real.log_div hu0.ne' hn_pos.ne', Real.log_div hn_pos.ne' hu0.ne']
          ring
        have hratio : 1 < (n : ℝ) / u := (one_lt_div hu0).mpr hgt
        have hlog_pos : 0 < Real.log ((n : ℝ) / u) := Real.log_pos hratio
        rw [h3, abs_neg, abs_of_pos hlog_pos]
        exact h2.trans h1
    have hbase : ‖perronKernel (u / (n : ℝ)) σ T - δ n‖ ≤
        (u / (n : ℝ)) ^ σ / (Real.pi * T * |Real.log (u / (n : ℝ))|) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hy1 : 1 < u / (n : ℝ) := (one_lt_div hn_pos).mpr hlt
        have hδ : δ n = 1 := by
          dsimp [δ]
          rw [if_pos hy1.le]
        rw [hδ, abs_of_pos (Real.log_pos hy1)]
        exact norm_perronKernel_gt_one_sub_one_le hy1 hσ0 hT0
      · have hy1 : u / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hgt
        have hδ : δ n = 0 := by
          dsimp [δ]
          rw [if_neg (not_le.mpr hy1)]
        rw [hδ, sub_zero]
        exact norm_perronKernel_lt_one_le hy_pos hy1 hσ0 hT0
    have hkern : ‖perronKernel (u / (n : ℝ)) σ T - δ n‖ ≤
        64 * (u / T) / |u - (n : ℝ)| := by
      calc ‖perronKernel (u / (n : ℝ)) σ T - δ n‖
          ≤ (u / (n : ℝ)) ^ σ / (Real.pi * T * |Real.log (u / (n : ℝ))|) := hbase
        _ = (u / (n : ℝ)) ^ σ * (1 / (Real.pi * T * |Real.log (u / (n : ℝ))|)) := by ring
        _ ≤ 64 * (1 / (Real.pi * T * (|u - (n : ℝ)| / (2 * u)))) := by
            refine mul_le_mul hpow64 ?_ (div_nonneg zero_le_one (by positivity)) (by norm_num)
            exact one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_left hlog (by positivity))
        _ = 128 * u / (Real.pi * T * |u - (n : ℝ)|) := by
            have hne' : |u - (n : ℝ)| ≠ 0 := hdist_pos.ne'
            have h2u : (2 : ℝ) * u ≠ 0 := ne_of_gt (by positivity)
            field_simp [Real.pi_pos.ne', hT0.ne', hu0.ne', hne', h2u] <;> ring
        _ = (128 / Real.pi) * (u / T / |u - (n : ℝ)|) := by
            field_simp [Real.pi_pos.ne', hT0.ne', hdist_pos.ne'] <;> ring
        _ ≤ 64 * (u / T / |u - (n : ℝ)|) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ Real.pi_pos]
            linarith [Real.pi_gt_three]
        _ = 64 * (u / T) / |u - (n : ℝ)| := by ring
    have hgn' : ‖a n‖ * ‖perronKernel (u / (n : ℝ)) σ T - δ n‖ ≤ 192 * u * L / T / |u - (n : ℝ)| := by
      calc ‖a n‖ * ‖perronKernel (u / (n : ℝ)) σ T - δ n‖
          ≤ (3 * L) * ‖perronKernel (u / (n : ℝ)) σ T - δ n‖ :=
            mul_le_mul_of_nonneg_right ((han n).trans hlog_n) (norm_nonneg _)
        _ ≤ (3 * L) * (64 * (u / T) / |u - (n : ℝ)|) :=
            mul_le_mul_of_nonneg_left hkern (mul_nonneg (by norm_num) hL0)
        _ = 192 * u * L / T / |u - (n : ℝ)| := by ring
    rw [if_neg hnear, if_pos h1le, mul_zero, zero_add]
    exact hgn'

private theorem perron_near_sum_bound {u T : ℝ} (hu : 2 ≤ u) (hT0 : 0 < T)
    (hLhalf2 : 1 ≤ 2 * Real.log u) :
    (∑ n ∈ Finset.Icc 1 ⌊2 * u⌋₊,
      if n ∈ Finset.Icc 1 ⌊2 * u⌋₊ ∧ u / 2 ≤ (n : ℝ) then
        387 * Real.log u * (if |u - (n : ℝ)| < 1 then 1 else 0) +
          (if 1 ≤ |u - (n : ℝ)| then 192 * u * Real.log u / T / |u - (n : ℝ)| else 0)
      else 0) ≤ 2304 * (u * (Real.log u) ^ 2 / T) + 774 * Real.log u := by
  have hu0 : 0 < u := by linarith
  have hL0 : 0 < Real.log u := Real.log_pos (by linarith)
  let L : ℝ := Real.log u
  let m : ℕ := ⌊u⌋₊
  let S : Finset ℕ := Finset.Icc 1 ⌊2 * u⌋₊
  let F : ℕ → ℝ := fun n =>
    387 * L * (if |u - (n : ℝ)| < 1 then 1 else 0) +
      (if 1 ≤ |u - (n : ℝ)| then 192 * u * L / T / |u - (n : ℝ)| else 0)
  let bNear : ℕ → ℝ := fun n => if n ∈ S ∧ u / 2 ≤ (n : ℝ) then F n else 0
  change (∑ n ∈ S, bNear n) ≤ 2304 * (u * L ^ 2 / T) + 774 * L
  have hS : ∑ n ∈ S, bNear n = ∑ n ∈ S.filter (fun n : ℕ => u / 2 ≤ (n : ℝ)), F n := by
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    dsimp [bNear]
    by_cases h : u / 2 ≤ (n : ℝ)
    · rw [if_pos ⟨hn, h⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.2), if_neg h]
  rw [hS]
  have hF : ∀ n, F n = 387 * L * (if |u - (n : ℝ)| < 1 then 1 else 0) +
      (if 1 ≤ |u - (n : ℝ)| then 192 * u * L / T / |u - (n : ℝ)| else 0) := fun _ => rfl
  rw [Finset.sum_congr rfl (fun n _ => hF n), Finset.sum_add_distrib]
  have h1 : ∑ n ∈ S.filter (fun n : ℕ => u / 2 ≤ (n : ℝ)),
      387 * L * (if |u - (n : ℝ)| < 1 then 1 else 0) ≤ 774 * L := by
    have heq : ∑ n ∈ S.filter (fun n : ℕ => u / 2 ≤ (n : ℝ)),
        387 * L * (if |u - (n : ℝ)| < 1 then 1 else 0) =
        ∑ n ∈ (S.filter (fun n : ℕ => u / 2 ≤ (n : ℝ))).filter
          (fun n : ℕ => |u - (n : ℝ)| < 1), 387 * L := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    rw [heq]
    have hsub : (S.filter (fun n : ℕ => u / 2 ≤ (n : ℝ))).filter
        (fun n : ℕ => |u - (n : ℝ)| < 1) ⊆ ({m, m + 1} : Finset ℕ) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hn ⊢
      obtain ⟨⟨_, _⟩, hclose⟩ := hn
      have hmu' : (m : ℝ) ≤ u := Nat.floor_le hu0.le
      have hmu1' : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
      have hlow : (m : ℝ) < (n : ℝ) + 1 := by linarith [hmu', (abs_lt.mp hclose).2]
      have hhigh : (n : ℝ) < (m : ℝ) + 2 := by linarith [hmu1', (abs_lt.mp hclose).1]
      have hlow' : m < n + 1 := by exact_mod_cast hlow
      have hhigh' : n < m + 2 := by exact_mod_cast hhigh
      rcases eq_or_ne n m with hnm | hne
      · exact Or.inl hnm
      · exact Or.inr (by omega)
    calc ∑ n ∈ (S.filter (fun n : ℕ => u / 2 ≤ (n : ℝ))).filter
          (fun n : ℕ => |u - (n : ℝ)| < 1), 387 * L
        ≤ ∑ n ∈ ({m, m + 1} : Finset ℕ), 387 * L :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
      _ = 774 * L := by
          rw [Finset.sum_pair (by omega)]
          ring
  have h2 : ∑ n ∈ S.filter (fun n : ℕ => u / 2 ≤ (n : ℝ)),
      (if 1 ≤ |u - (n : ℝ)| then 192 * u * L / T / |u - (n : ℝ)| else 0) ≤
      2304 * (u * L ^ 2 / T) := by
    have heq : ∑ n ∈ S.filter (fun n : ℕ => u / 2 ≤ (n : ℝ)),
        (if 1 ≤ |u - (n : ℝ)| then 192 * u * L / T / |u - (n : ℝ)| else 0) =
        ∑ n ∈ (S.filter (fun n : ℕ => u / 2 ≤ (n : ℝ))).filter
          (fun n : ℕ => 1 ≤ |u - (n : ℝ)|), 192 * u * L / T / |u - (n : ℝ)| := by
      conv_rhs => rw [Finset.sum_filter]
    rw [heq]
    have hfac : ∑ n ∈ (S.filter (fun n : ℕ => u / 2 ≤ (n : ℝ))).filter
          (fun n : ℕ => 1 ≤ |u - (n : ℝ)|), 192 * u * L / T / |u - (n : ℝ)| =
        (192 * u * L / T) * ∑ n ∈ (S.filter (fun n : ℕ => u / 2 ≤ (n : ℝ))).filter
          (fun n : ℕ => 1 ≤ |u - (n : ℝ)|), 1 / |u - (n : ℝ)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hfac]
    have hT2 : ∀ n ∈ (S.filter (fun n : ℕ => u / 2 ≤ (n : ℝ))).filter
        (fun n : ℕ => 1 ≤ |u - (n : ℝ)|),
        1 ≤ n ∧ n ≤ ⌊2 * u⌋₊ ∧ 1 ≤ |u - (n : ℝ)| := by
      intro n hn
      simp only [Finset.mem_filter] at hn
      obtain ⟨⟨hnS, _⟩, hfar2⟩ := hn
      have hnS' : n ∈ Finset.Icc 1 ⌊2 * u⌋₊ := hnS
      rw [Finset.mem_Icc] at hnS'
      exact ⟨hnS'.1, hnS'.2, hfar2⟩
    have hharm : ∑ n ∈ (S.filter (fun n : ℕ => u / 2 ≤ (n : ℝ))).filter
        (fun n : ℕ => 1 ≤ |u - (n : ℝ)|), 1 / |u - (n : ℝ)| ≤ 12 * L := by
      have h := harmonic_dist_le hu0 hu ((S.filter (fun n : ℕ => u / 2 ≤ (n : ℝ))).filter
        (fun n : ℕ => 1 ≤ |u - (n : ℝ)|)) hT2
      have hL : Real.log u = L := rfl
      linarith [h, hL, hLhalf2]
    calc (192 * u * L / T) * ∑ n ∈ (S.filter (fun n : ℕ => u / 2 ≤ (n : ℝ))).filter
          (fun n : ℕ => 1 ≤ |u - (n : ℝ)|), 1 / |u - (n : ℝ)|
        ≤ (192 * u * L / T) * (12 * L) := mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = 2304 * (u * L ^ 2 / T) := by ring
  linarith [h1, h2]

/-- Truncated Perron formula for coefficients bounded by `log n`. -/
theorem perron_general : ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (u T : ℝ),
    (∀ n : ℕ, ‖a n‖ ≤ Real.log n) → 2 ≤ T → 2 ≤ u →
    LSeriesSummable a ((1 + 1 / Real.log u : ℝ) : ℂ) →
    ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) - (1 / (2 * Real.pi) : ℂ) *
        ∫ t in (-T)..T, LSeries a (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I) *
          (u : ℂ) ^ (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I) /
          (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I)‖
      ≤ C * (u * Real.log u ^ 2 / T + Real.log u) := by
  refine ⟨2400, by norm_num, ?_⟩
  intro a u T han hT2 hu hsum
  have hu0 : 0 < u := by linarith
  have hT0 : 0 < T := by linarith
  let L : ℝ := Real.log u
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have hLhalf : 1 / 2 ≤ L := half_le_log_of_two_le hu
  have hLhalf2 : 1 ≤ 2 * L := by
    linarith [hLhalf, show (1 : ℝ) = 2 * (1 / 2) by norm_num]
  let σ : ℝ := 1 + 1 / L
  have hσ0 : 0 < σ := by
    dsimp [σ]
    positivity
  have hσ3 : σ ≤ 3 := by
    have h1 : 1 / L ≤ 2 := by
      rw [div_le_iff₀ hL0]
      exact hLhalf2
    dsimp [σ]
    linarith [h1]
  have hsum' : LSeriesSummable a (σ : ℂ) := hsum
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.add_one_le_exp (Real.log 2)
    rw [Real.exp_log (by norm_num)] at h
    linarith
  have hE4 : Real.exp 1 ≤ 4 := by
    have hhalf : 1 / 2 ≤ Real.log 2 := half_le_log_of_two_le (by norm_num)
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have h : Real.log 4 = Real.log 2 + Real.log 2 := by
        have h4 : (4 : ℝ) = 2 * 2 := by norm_num
        rw [h4, Real.log_mul (by norm_num) (by norm_num)]
      linarith [h, hhalf, show (1 : ℝ) = 2 * (1 / 2) by norm_num]
    calc Real.exp 1 ≤ Real.exp (Real.log 4) := Real.exp_le_exp.mpr hlog4
      _ = 4 := Real.exp_log (by norm_num)
  let m : ℕ := ⌊u⌋₊
  let S : Finset ℕ := Finset.Icc 1 ⌊2 * u⌋₊
  let δ : ℕ → ℂ := fun n => if 1 ≤ u / (n : ℝ) then 1 else 0
  let k : ℕ → ℂ := fun n => if n = 0 then 0 else a n * perronKernel (u / (n : ℝ)) σ T
  let g : ℕ → ℂ := fun n => a n * δ n - k n
  let bFar : ℕ → ℝ := fun n => 12 * u * L / T * (1 / (n : ℝ) ^ (1 + 1 / (2 * L)))
  let F : ℕ → ℝ := fun n =>
    387 * L * (if |u - (n : ℝ)| < 1 then 1 else 0) +
      (if 1 ≤ |u - (n : ℝ)| then 192 * u * L / T / |u - (n : ℝ)| else 0)
  let bNear : ℕ → ℝ := fun n => if n ∈ S ∧ u / 2 ≤ (n : ℝ) then F n else 0
  let b : ℕ → ℝ := fun n => bFar n + bNear n
  have ha0 : a 0 = 0 := by
    have h := han 0
    simpa using h
  have hpt : ∀ n : ℕ, ‖g n‖ ≤ b n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · have hk0 : k 0 = 0 := by
        dsimp [k]
      have hbn0 : bNear 0 = 0 := by
        dsimp [bNear]
        rw [if_neg]
        intro h
        obtain ⟨_, h2⟩ := h
        have hpos : (0 : ℝ) < u / 2 := by linarith
        rw [Nat.cast_zero] at h2
        linarith
      have hbf0 : bFar 0 = 0 := by
        dsimp [bFar]
        rw [Nat.cast_zero, Real.zero_rpow (ne_of_gt (by positivity : 0 < 1 + 1 / (2 * L))),
          div_zero, mul_zero]
      have hb0 : b 0 = 0 := by
        dsimp [b]
        rw [hbf0, hbn0, add_zero]
      have hg0 : g 0 = 0 := by
        dsimp [g]
        rw [hk0, ha0, zero_mul, sub_zero]
      rw [hg0, hb0, norm_zero]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hgn : ‖g n‖ = ‖a n‖ * ‖perronKernel (u / (n : ℝ)) σ T - δ n‖ := by
      have h1 : g n = a n * (δ n - perronKernel (u / (n : ℝ)) σ T) := by
        dsimp [g, k]
        rw [if_neg hn0]
        ring
      rw [h1, norm_mul, norm_sub_rev]
    by_cases hfar : (n : ℝ) < u / 2 ∨ 2 * u < (n : ℝ)
    · have hbound : ‖g n‖ ≤ bFar n := by
        rw [hgn]
        exact perron_far_error_bound a u T n han hu0 hT0 hL0 hσ0 hE4 hn_pos hfar
      have hbNear : 0 ≤ bNear n := by
        dsimp only [bNear, F]
        split_ifs <;> positivity
      exact hbound.trans (le_add_of_nonneg_right hbNear)
    · have hle_2u : (n : ℝ) ≤ 2 * u := not_lt.mp fun h => hfar (Or.inr h)
      have hge_half : u / 2 ≤ (n : ℝ) := not_lt.mp fun h => hfar (Or.inl h)
      have hmem : n ∈ S := Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero hn0, (Nat.le_floor_iff (by positivity)).mpr hle_2u⟩
      have hbound : ‖g n‖ ≤ F n := by
        rw [hgn]
        exact perron_near_error_bound a u T n han hu0 hT0 hLhalf2 hσ0 hσ3 hlog2 hE4
          hn_pos hge_half hle_2u
      have hbFar : 0 ≤ bFar n := by
        dsimp only [bFar]
        positivity
      change ‖g n‖ ≤ bFar n + bNear n
      rw [show bNear n = F n from if_pos ⟨hmem, hge_half⟩]
      exact hbound.trans (le_add_of_nonneg_left hbFar)
  have hbFar_sum : Summable bFar := by
    have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (1 + 1 / (2 * L))) :=
      Real.summable_one_div_nat_rpow.mpr (by
        have : 0 < 1 / (2 * L) := by positivity
        linarith)
    exact hs.mul_left (12 * u * L / T)
  have hbNear_has : HasSum bNear (∑ n ∈ S, bNear n) := by
    refine hasSum_sum_of_ne_finset_zero ?_
    intro n hn
    dsimp [bNear]
    exact if_neg (fun h => hn h.1)
  have hbNear_sum : Summable bNear := hbNear_has.summable
  have hb_sum : Summable b := hbFar_sum.add hbNear_sum
  have hg_sum : Summable g := (hb_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hpt).of_norm
  have hfin : HasSum (fun n : ℕ => a n * δ n) (∑ n ∈ Finset.Icc 1 m, a n) := by
    have h : HasSum (fun n : ℕ => a n * δ n) (∑ n ∈ Finset.Icc 1 m, a n * δ n) := by
      refine hasSum_sum_of_ne_finset_zero ?_
      intro n hn
      rw [Finset.mem_Icc] at hn
      by_cases h0 : n = 0
      · simp [h0, ha0]
      · have hnN : m < n := by omega
        have hlt : u < (n : ℝ) := by
          have h1 : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
          have h2 : m + 1 ≤ n := by omega
          have h3 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2
          linarith
        have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h0
        have hnot : ¬ (1 ≤ u / (n : ℝ)) := by
          rw [not_le, div_lt_one hnpos]
          exact hlt
        dsimp [δ]
        rw [if_neg hnot, mul_zero]
    have hsum_eq : ∑ n ∈ Finset.Icc 1 m, a n * δ n = ∑ n ∈ Finset.Icc 1 m, a n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hle : (n : ℝ) ≤ u := (Nat.le_floor_iff hu0.le).1 hn.2
      have h1 : 1 ≤ u / (n : ℝ) := by
        rw [le_div_iff₀ hnpos]
        linarith
      dsimp [δ]
      rw [if_pos h1, mul_one]
    rwa [hsum_eq] at h
  have hk : HasSum k (dirichletContourIntegral a u σ T) := by
    have h1 : HasSum (fun n : ℕ => a n * δ n - g n)
        ((∑ n ∈ Finset.Icc 1 m, a n) - ∑' n : ℕ, g n) := hfin.sub hg_sum.hasSum
    have hfeq : (fun n : ℕ => a n * δ n - g n) = k := by
      funext n
      dsimp [g, k]
      ring
    rw [hfeq] at h1
    have hval : (∑ n ∈ Finset.Icc 1 m, a n) - ∑' n : ℕ, g n = dirichletContourIntegral a u σ T := by
      rw [dirichletContourIntegral_eq_tsum hu0 hσ0 hT0.le hsum']
      exact h1.tsum_eq.symm
    rwa [hval] at h1
  have hcomb : HasSum g ((∑ n ∈ Finset.Icc 1 m, a n) - dirichletContourIntegral a u σ T) :=
    hfin.sub hk
  have key : ‖(∑ n ∈ Finset.Icc 1 m, a n) - dirichletContourIntegral a u σ T‖ ≤ ∑' n : ℕ, b n := by
    rw [← hcomb.tsum_eq]
    calc ‖∑' n : ℕ, g n‖ ≤ ∑' n : ℕ, ‖g n‖ := norm_tsum_le_tsum_norm hg_sum.norm
      _ ≤ ∑' n : ℕ, b n := hg_sum.norm.tsum_le_tsum hpt hb_sum
  have htsum : (∑' n : ℕ, b n) = (∑' n : ℕ, bFar n) + (∑' n : ℕ, bNear n) :=
    hbFar_sum.tsum_add hbNear_sum
  have hfar : ∑' n : ℕ, bFar n ≤ 48 * (u * L ^ 2 / T) := by
    calc ∑' n : ℕ, bFar n
        = (12 * u * L / T) * ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + 1 / (2 * L)) := by
            dsimp [bFar]
            exact tsum_mul_left
      _ ≤ (12 * u * L / T) * (1 + 1 / (1 / (2 * L))) :=
            mul_le_mul_of_nonneg_left (tsum_one_div_rpow_le (by positivity)) (by positivity)
      _ = (12 * u * L / T) * (1 + 2 * L) := by
            have hinv : 1 / (1 / (2 * L)) = 2 * L := by
              have hLne : L ≠ 0 := hL0.ne'
              have h2L : (2 : ℝ) * L ≠ 0 := ne_of_gt (by positivity)
              field_simp [hLne, h2L] <;> ring
            rw [hinv]
      _ ≤ (12 * u * L / T) * (4 * L) := mul_le_mul_of_nonneg_left (by linarith [hLhalf2]) (by
            positivity)
      _ = 48 * (u * L ^ 2 / T) := by ring
  have hnear : (∑' n : ℕ, bNear n) ≤ 2304 * (u * L ^ 2 / T) + 774 * L := by
    rw [hbNear_has.tsum_eq]
    exact perron_near_sum_bound (u := u) (T := T) hu hT0 hLhalf2
  have hpre : (1 / (2 * Real.pi) : ℂ) = (1 / (2 * Real.pi : ℂ)) := by
    first
    | rfl
    | (rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat])
  have hci : (1 / (2 * Real.pi) : ℂ) *
      ∫ t in (-T)..T, LSeries a (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I) *
        (u : ℂ) ^ (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I) /
        (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I) =
      dirichletContourIntegral a u σ T := by
    unfold dirichletContourIntegral
    rw [hpre]
  rw [hci]
  calc ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) - dirichletContourIntegral a u σ T‖
      ≤ ∑' n : ℕ, b n := key
    _ = (∑' n : ℕ, bFar n) + (∑' n : ℕ, bNear n) := htsum
    _ ≤ 48 * (u * L ^ 2 / T) + (2304 * (u * L ^ 2 / T) + 774 * L) := add_le_add hfar hnear
    _ ≤ 2400 * (u * L ^ 2 / T + L) := by
        have hX : 0 ≤ u * L ^ 2 / T := by positivity
        have hrw : 2400 * (u * L ^ 2 / T + L) = 2400 * (u * L ^ 2 / T) + 2400 * L := by ring
        rw [hrw]
        linarith

end Goldbach.DSTwist
