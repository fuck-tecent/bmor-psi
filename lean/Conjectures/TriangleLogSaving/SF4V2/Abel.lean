import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.SF4V2.Kernel

namespace Conjectures.TriangleLogSaving.SF4V2

open Finset Real MeasureTheory

noncomputable section

/-- Centered trunc sum `A(b, α, t) = (∑ n ∈ Ioc 0 ⌊t⌋₊, b n) - α * t` for `t ≥ 0` (and `0` for `t < 0`). -/
def sf4CenterSum (b : ℕ → ℝ) (α t : ℝ) : ℝ :=
  if t < 0 then 0 else (∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, b n) - α * t

lemma sf4CenterSum_measurable (b : ℕ → ℝ) (α : ℝ) : Measurable (sf4CenterSum b α) := by
  unfold sf4CenterSum
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  have hfl : Measurable (fun t : ℝ => ⌊t⌋₊) := Nat.measurable_floor
  have hsum : Measurable (fun t : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, b n) :=
    (measurable_from_top : Measurable (fun m : ℕ => ∑ n ∈ Finset.Ioc 0 m, b n)).comp hfl
  exact hsum.sub (measurable_const.mul measurable_id)

lemma sf4CenterSum_zero (b : ℕ → ℝ) (α : ℝ) : sf4CenterSum b α 0 = 0 := by
  unfold sf4CenterSum; simp

lemma sf4CenterSum_abs_le {b : ℕ → ℝ} {α B : ℝ} (hB : 0 ≤ B) (hb : ∀ n, |b n| ≤ B) (hα : |α| ≤ B)
    (t : ℝ) : |sf4CenterSum b α t| ≤ 2 * B * |t| := by
  unfold sf4CenterSum
  split_ifs with ht
  · rw [abs_zero]; positivity
  · push Not at ht
    have hsum : |∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, b n| ≤ B * t := by
      calc |∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, b n|
          ≤ ∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, |b n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Ioc 0 ⌊t⌋₊, B := Finset.sum_le_sum (fun n _ => hb n)
        _ = ((Finset.Ioc 0 ⌊t⌋₊).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (⌊t⌋₊ : ℝ) * B := by rw [Nat.card_Ioc, Nat.sub_zero]
        _ ≤ t * B := mul_le_mul_of_nonneg_right (Nat.floor_le ht) hB
        _ = B * t := mul_comm _ _
    have h2 : |α * t| ≤ B * t := by
      rw [abs_mul, abs_of_nonneg ht]; exact mul_le_mul_of_nonneg_right hα ht
    rw [abs_of_nonneg ht]
    exact (abs_sub _ _).trans (by linarith)

lemma sf4CenterSum_sub_abs_le {b : ℕ → ℝ} {α B : ℝ} (hB : 0 ≤ B) (hb : ∀ n, |b n| ≤ B) (hα : |α| ≤ B)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |sf4CenterSum b α t - sf4CenterSum b α s| ≤ 2 * B * (|t - s| + 1) := by
  wlog hle : s ≤ t generalizing s t
  · rw [abs_sub_comm (sf4CenterSum b α t), abs_sub_comm t s]
    exact this ht hs (le_of_not_ge hle)
  unfold sf4CenterSum
  rw [ite_eq_right (not_lt.mpr ht), ite_eq_right (not_lt.mpr hs)]
  have hsub_sum : (∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, b n) - (∑ n ∈ Finset.Ioc 0 ⌊s⌋₊, b n) =
      ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, b n := by
    have h1 := Finset.sum_Ioc_consecutive b (Nat.zero_le ⌊s⌋₊) (Nat.floor_mono hle)
    linarith
  have heq : (∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, b n) - α * t - ((∑ n ∈ Finset.Ioc 0 ⌊s⌋₊, b n) - α * s) =
      (∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, b n) - α * (t - s) := by linarith [hsub_sum]
  rw [heq, abs_of_nonneg (by linarith : 0 ≤ t - s)]
  have hcard : ((Finset.Ioc ⌊s⌋₊ ⌊t⌋₊).card : ℝ) ≤ (t - s) + 1 := by
    rw [Nat.card_Ioc]
    have hfl : ⌊s⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hle
    rw [Nat.cast_sub hfl]
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
    have h2 : s < (⌊s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s
    linarith
  have h1 : |∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, b n| ≤ B * (t - s + 1) := by
    calc |∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, b n|
        ≤ ∑ _n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, B :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun n _ => hb n))
      _ = ((Finset.Ioc ⌊s⌋₊ ⌊t⌋₊).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (t - s + 1) * B := mul_le_mul_of_nonneg_right hcard hB
      _ = B * (t - s + 1) := mul_comm _ _
  have h2 : |α * (t - s)| ≤ B * (t - s) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact mul_le_mul_of_nonneg_right hα (sub_nonneg.mpr hle)
  exact (abs_sub _ _).trans (by nlinarith)

lemma sf4CenterSum_sub_eq_Ioc {b : ℕ → ℝ} {α x v : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) :
    sf4CenterSum b α (x + v) - sf4CenterSum b α x =
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + v⌋₊, b n) - α * v := by
  unfold sf4CenterSum
  rw [ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr hx)]
  have h1 := Finset.sum_Ioc_consecutive b (Nat.zero_le ⌊x⌋₊) (Nat.floor_mono (by linarith : x ≤ x + v))
  linarith

/-- Finite Abel summation identity on `[0, N]` for `C¹` function `g : ℝ → ℂ`. -/
private lemma sf4_abel_finite {b : ℕ → ℝ} {α : ℝ} {g g' : ℝ → ℂ}
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t) (hg'c : Continuous g') (N : ℕ) :
    (∫ t in (0 : ℝ)..(N : ℝ), (sf4CenterSum b α t : ℂ) * g' t) =
      (sf4CenterSum b α (N : ℝ) : ℂ) * g (N : ℝ) -
      (∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * g (n : ℝ)) +
      (α : ℂ) * ∫ t in (0 : ℝ)..(N : ℝ), g t := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)
  induction N with
  | zero =>
      simp [sf4CenterSum_zero]
  | succ k ih =>
      -- Split integral `[0, k+1]` into `[0, k]` + `[k, k+1]`.
      have hA_int : ∀ m : ℕ, IntervalIntegrable (fun t => (sf4CenterSum b α t : ℂ) * g' t) volume 0 (m : ℝ) := by
        intro m
        refine IntervalIntegrable.mono_fun'
          (g := fun t : ℝ => (∑ n ∈ Finset.Ioc 0 m, |b n| + |α| * (m : ℝ)) * ‖g' t‖)
          ((hg'c.norm.const_mul _).intervalIntegrable 0 (m : ℝ))
          ((Complex.continuous_ofReal.measurable.comp (sf4CenterSum_measurable b α)).mul hg'c.measurable).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        rw [Set.uIoc_of_le (Nat.cast_nonneg m)] at ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        unfold sf4CenterSum
        rw [ite_eq_right (not_lt.mpr ht.1.le)]
        have hfl : ⌊t⌋₊ ≤ m := Nat.floor_le_of_le ht.2
        have h1 : |∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, b n| ≤ ∑ n ∈ Finset.Ioc 0 m, |b n| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hfl) (fun _ _ _ => abs_nonneg _))
        have h2 : |α * t| ≤ |α| * (m : ℝ) := by
          rw [abs_mul, abs_of_nonneg ht.1.le]; exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
        exact (abs_sub _ _).trans (by linarith)
      have hA_step_int : IntervalIntegrable (fun t => (sf4CenterSum b α t : ℂ) * g' t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        (hA_int (k + 1)).mono_set (by
          rw [Set.uIcc_of_le (by push_cast; linarith), Set.uIcc_of_le (by positivity)]
          exact Set.Icc_subset_Icc_left (Nat.cast_nonneg k))
      have hsplitA : (∫ t in (0 : ℝ)..((k + 1 : ℕ) : ℝ), (sf4CenterSum b α t : ℂ) * g' t) =
          (∫ t in (0 : ℝ)..(k : ℝ), (sf4CenterSum b α t : ℂ) * g' t) +
          (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (sf4CenterSum b α t : ℂ) * g' t) :=
        (intervalIntegral.integral_add_adjacent_intervals (hA_int k) hA_step_int).symm
      have hsplitg : (∫ t in (0 : ℝ)..((k + 1 : ℕ) : ℝ), g t) =
          (∫ t in (0 : ℝ)..(k : ℝ), g t) + ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t :=
        (intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable _ _)
          (hgc.intervalIntegrable _ _)).symm
      -- On `(k, k + 1)`, `sf4CenterSum b α t = S_k - α * t`!
      let Sk : ℝ := ∑ n ∈ Finset.Ioc 0 k, b n
      have hstep_congr : (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (sf4CenterSum b α t : ℂ) * g' t) =
          ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((Sk - α * t : ℝ) : ℂ) * g' t := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by
          rw [ae_iff]; simp
        filter_upwards [hne] with t hne ht
        rw [Set.uIoc_of_le (by push_cast; linarith)] at ht
        have hlt : t < ((k + 1 : ℕ) : ℝ) := lt_of_le_of_ne ht.2 hne
        have hfl : ⌊t⌋₊ = k := Nat.floor_eq_iff (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]) |>.mpr
          ⟨ht.1.le, by push_cast at hlt ⊢; exact hlt⟩
        unfold sf4CenterSum
        rw [ite_eq_right (not_lt.mpr (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k])), hfl]
      have hstep_ibp : (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((Sk - α * t : ℝ) : ℂ) * g' t) =
          ((Sk - α * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * g ((k + 1 : ℕ) : ℝ) -
          ((Sk - α * (k : ℝ) : ℝ) : ℂ) * g (k : ℝ) +
          (α : ℂ) * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t := by
        let Hfn : ℝ → ℂ := fun t => ((Sk - α * t : ℝ) : ℂ) * g t
        have hHd : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
            HasDerivAt Hfn (((Sk - α * t : ℝ) : ℂ) * g' t - (α : ℂ) * g t) t := by
          intro t _
          have hd1 : HasDerivAt (fun s : ℝ => ((Sk - α * s : ℝ) : ℂ)) (-(α : ℂ)) t := by
            have h1 : HasDerivAt (fun s : ℝ => Sk - α * s) (-α) t := by
              have hb := (hasDerivAt_id t).const_mul α
              simpa using hb.const_sub Sk
            simpa using h1.ofReal_comp
          have hm := hd1.mul (hg t)
          convert hm using 1; ring
        have h1int : IntervalIntegrable (fun t => ((Sk - α * t : ℝ) : ℂ) * g' t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
          ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul hg'c).intervalIntegrable _ _
        have h2int : IntervalIntegrable (fun t => (α : ℂ) * g t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
          (continuous_const.mul hgc).intervalIntegrable _ _
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hHd (h1int.sub h2int)
        rw [intervalIntegral.integral_sub h1int h2int, intervalIntegral.integral_const_mul] at hftc
        dsimp only [Hfn] at hftc
        linear_combination hftc
      have hAk : sf4CenterSum b α (k : ℝ) = Sk - α * (k : ℝ) := by
        unfold sf4CenterSum Sk
        rw [ite_eq_right (not_lt.mpr (Nat.cast_nonneg k)), Nat.floor_natCast]
      have hAk1 : sf4CenterSum b α ((k + 1 : ℕ) : ℝ) = Sk + b (k + 1) - α * ((k + 1 : ℕ) : ℝ) := by
        unfold sf4CenterSum Sk
        rw [ite_eq_right (not_lt.mpr (Nat.cast_nonneg (k + 1))), Nat.floor_natCast]
        have hs : (∑ n ∈ Finset.Ioc 0 (k + 1), b n) = (∑ n ∈ Finset.Ioc 0 k, b n) + b (k + 1) := by
          have hset : Finset.Ioc 0 (k + 1) = insert (k + 1) (Finset.Ioc 0 k) := by
            ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hset, Finset.sum_insert (by simp), add_comm]
        rw [hs]
      have hsum_succ : (∑ n ∈ Finset.Icc 1 (k + 1), (b n : ℂ) * g (n : ℝ)) =
          (∑ n ∈ Finset.Icc 1 k, (b n : ℂ) * g (n : ℝ)) + (b (k + 1) : ℂ) * g ((k + 1 : ℕ) : ℝ) := by
        have hset : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hset, Finset.sum_insert (by simp), add_comm]
      rw [hsplitA, ih, hstep_congr, hstep_ibp, hsplitg, hAk, hAk1, hsum_succ]
      push_cast; ring

/-- Exact Abel summation on `(0, ∞)` for `g(t) = sf4F Φ ((x - t) / H)`. -/
lemma sf4_abel_identity {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    {b : ℕ → ℝ} {α B : ℝ} (hB : 0 ≤ B) (hb : ∀ n, |b n| ≤ B) (hα : |α| ≤ B)
    {x H : ℝ} (hx : 0 < x) (hH : 0 < H) :
    Summable (fun n : ℕ => (b (n + 1) : ℂ) * sf4F Φ ((x - ((n + 1 : ℕ) : ℝ)) / H)) ∧
    IntegrableOn (fun t : ℝ => ((sf4CenterSum b α t - sf4CenterSum b α x : ℝ) : ℂ) *
      deriv (sf4F Φ) ((x - t) / H)) (Set.Ioi (0 : ℝ)) ∧
    IntegrableOn (sf4F Φ) (Set.Ioi (x / H)) ∧
    (∑' n : ℕ, (b (n + 1) : ℂ) * sf4F Φ ((x - ((n + 1 : ℕ) : ℝ)) / H)) =
      ((1 / H : ℝ) : ℂ) * (∫ t in Set.Ioi (0 : ℝ),
        ((sf4CenterSum b α t - sf4CenterSum b α x : ℝ) : ℂ) * deriv (sf4F Φ) ((x - t) / H)) -
      ((α * H : ℝ) : ℂ) * (∫ s in Set.Ioi (x / H), sf4F Φ s) +
      (sf4CenterSum b α x : ℂ) * sf4F Φ (x / H) := by
  obtain ⟨C4, hC4, hb4⟩ := sf4F_decay hΦ hsupp 4
  obtain ⟨C4', hC4', hb4'⟩ := sf4F_deriv_decay hΦ hsupp 4
  let g : ℝ → ℂ := fun t => sf4F Φ ((x - t) / H)
  let g' : ℝ → ℂ := fun t => (-(1 / H : ℝ) : ℂ) * deriv (sf4F Φ) ((x - t) / H)
  have hg : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hF : HasDerivAt (sf4F Φ) (deriv (sf4F Φ) ((x - t) / H)) ((x - t) / H) :=
      ((sf4F_contDiff hΦ hsupp 1).differentiable (by norm_num) _).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ => (x - s) / H) (-(1 / H)) t := by
      have h1 : HasDerivAt (fun s : ℝ => x - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub x
      simpa [neg_div] using h1.div_const H
    have hc := hF.scomp t hlin
    refine hc.congr_deriv ?_
    unfold g'; simp [Complex.real_smul]
  have hg'c : Continuous g' := by
    unfold g'
    exact continuous_const.mul
      (((sf4F_contDiff hΦ hsupp 2).continuous_deriv (by norm_num)).comp (by fun_prop))
  have hgc : Continuous g := (sf4F_continuous hΦ hsupp).comp (by fun_prop)
  -- Summability of `b(n+1) * g(n+1)`
  have hsum_norm : Summable (fun n : ℕ => ‖(b (n + 1) : ℂ) * g ((n + 1 : ℕ) : ℝ)‖) := by
    have hz := sf4_summable_int_inv_pow (x := x / H) (s := 1 / H) (by positivity) (m := 4) (by norm_num)
    have hnat := ((summable_nat_add_iff 1).mpr
      (hz.comp_injective (show Function.Injective (fun n : ℕ => (n : ℤ)) from Nat.cast_injective))).mul_left (B * C4)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hnat
    simp only [Function.comp_apply, Int.cast_natCast]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have harg : (x - ((n + 1 : ℕ) : ℝ)) / H = x / H - (1 / H) * ((n + 1 : ℕ) : ℝ) := by ring
    dsimp only [g]; rw [harg]
    calc |b (n + 1)| * ‖sf4F Φ _‖ ≤ B * (C4 / (1 + |x / H - (1 / H) * ((n + 1 : ℕ) : ℝ)|) ^ 4) :=
          mul_le_mul (hb _) (hb4 _) (norm_nonneg _) hB
      _ = B * C4 * (1 / (1 + |x / H - (1 / H) * ((n + 1 : ℕ) : ℝ)|) ^ 4) := by ring
  have hsum : Summable (fun n : ℕ => (b (n + 1) : ℂ) * g ((n + 1 : ℕ) : ℝ)) := hsum_norm.of_norm
  -- Integrability of `g`, `g'`, and `sf4CenterSum b α * g'` on `Ioi 0`
  have hinv_int : ∀ m : ℕ, 2 ≤ m → Integrable (fun t : ℝ => (1 : ℝ) / (1 + |(x - t) / H|) ^ m) := by
    intro m hm
    have h1 := (sf4_integral_inv_one_add_abs_pow hm).1
    have h2 := ((h1.comp_div hH.ne').comp_sub_left x)
    refine h2.congr (Filter.Eventually.of_forall (fun t => by simp))
  have hg_int_all : Integrable g := by
    refine ((hinv_int 4 (by norm_num)).const_mul C4).mono' hgc.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t => (hb4 _).trans_eq (by ring)))
  have hg'_int_all : Integrable g' := by
    refine ((hinv_int 4 (by norm_num)).const_mul (C4' / H)).mono' hg'c.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t => ?_))
    unfold g'; rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / H)]
    exact (mul_le_mul_of_nonneg_left (hb4' _) (by positivity)).trans_eq (by ring)
  have hAg'_int : IntegrableOn (fun t : ℝ => (sf4CenterSum b α t : ℂ) * g' t) (Set.Ioi (0 : ℝ)) := by
    let M0 : ℝ := 2 * B * (x + H) * (C4' / H)
    refine (((hinv_int 2 le_rfl).const_mul M0).integrableOn).mono'
      ((Complex.continuous_ofReal.measurable.comp (sf4CenterSum_measurable b α)).mul hg'c.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ht_le : |t| ≤ (x + H) * (1 + |(x - t) / H|) := by
      have h1 : |t| ≤ |x| + |x - t| := by
        simpa [sub_sub_cancel] using abs_sub x (x - t)
      rw [abs_of_pos hx] at h1
      have h2 : |x - t| = H * |(x - t) / H| := by rw [abs_div, abs_of_pos hH]; field_simp [hH.ne']
      rw [h2] at h1
      nlinarith [abs_nonneg ((x - t) / H)]
    have hA : |sf4CenterSum b α t| ≤ 2 * B * (x + H) * (1 + |(x - t) / H|) :=
      (sf4CenterSum_abs_le hB hb hα t).trans (by nlinarith)
    have hg'b : ‖g' t‖ ≤ (C4' / H) / (1 + |(x - t) / H|) ^ 4 := by
      unfold g'; rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / H)]
      exact (mul_le_mul_of_nonneg_left (hb4' _) (by positivity)).trans_eq (by ring)
    have hden : (1 + |(x - t) / H|) ^ 2 ≤ (1 + |(x - t) / H|) ^ 3 :=
      pow_le_pow_right₀ (by linarith [abs_nonneg ((x - t) / H)]) (by norm_num)
    calc |sf4CenterSum b α t| * ‖g' t‖
        ≤ (2 * B * (x + H) * (1 + |(x - t) / H|)) * ((C4' / H) / (1 + |(x - t) / H|) ^ 4) :=
          mul_le_mul hA hg'b (norm_nonneg _) (by positivity)
      _ = M0 / (1 + |(x - t) / H|) ^ 3 := by
          unfold M0
          have hne : (1 : ℝ) + |(x - t) / H| ≠ 0 := by positivity
          field_simp [hne]
      _ ≤ M0 * (1 / (1 + |(x - t) / H|) ^ 2) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_left (by unfold M0; positivity) (by positivity) hden
  have hF_int : Integrable (sf4F Φ) := by
    refine ((sf4_integral_inv_one_add_abs_pow (m := 4) (by norm_num)).1.const_mul C4).mono'
      (sf4F_continuous hΦ hsupp).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun s => (hb4 s).trans_eq (by ring)))
  have hdiff_int : IntegrableOn (fun t : ℝ => ((sf4CenterSum b α t - sf4CenterSum b α x : ℝ) : ℂ) *
      deriv (sf4F Φ) ((x - t) / H)) (Set.Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun t : ℝ => (sf4CenterSum b α t : ℂ) * g' t - (sf4CenterSum b α x : ℂ) * g' t) (Set.Ioi (0 : ℝ)) :=
      hAg'_int.sub (hg'_int_all.integrableOn.const_mul _)
    have h2 : IntegrableOn (fun t : ℝ => (-(H : ℂ)) * ((sf4CenterSum b α t : ℂ) * g' t - (sf4CenterSum b α x : ℂ) * g' t)) (Set.Ioi (0 : ℝ)) :=
      h1.const_mul (-(H : ℂ))
    refine h2.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp only [g']
    have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
    push_cast; field_simp [hHC]; ring
  refine ⟨hsum, hdiff_int, hF_int.integrableOn, ?_⟩
  -- Take limit `N → ∞` of `sf4_abel_finite`!
  have hlim_lhs : Filter.Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..(N : ℝ), (sf4CenterSum b α t : ℂ) * g' t)
      Filter.atTop (nhds (∫ t in Set.Ioi (0 : ℝ), (sf4CenterSum b α t : ℂ) * g' t)) := by
    have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
      (f := fun t => (sf4CenterSum b α t : ℂ) * g' t) (b := fun N : ℕ => (N : ℝ))
      hAg'_int tendsto_natCast_atTop_atTop
    exact h1
  have hlim_g : Filter.Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..(N : ℝ), g t)
      Filter.atTop (nhds (∫ t in Set.Ioi (0 : ℝ), g t)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
      (f := g) (b := fun N : ℕ => (N : ℝ)) hg_int_all.integrableOn tendsto_natCast_atTop_atTop
  have hlim_sum : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * g (n : ℝ))
      Filter.atTop (nhds (∑' n : ℕ, (b (n + 1) : ℂ) * g ((n + 1 : ℕ) : ℝ))) := by
    have h1 := hsum.hasSum.tendsto_sum_nat
    refine h1.congr (fun N => ?_)
    have hset : Finset.Icc 1 N = (Finset.range N).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨n - 1, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hset, Finset.sum_map]; rfl
  have hlim_bd : Filter.Tendsto (fun N : ℕ => (sf4CenterSum b α (N : ℝ) : ℂ) * g (N : ℝ))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun N : ℕ => 2 * B * C4 * (2 * H) ^ 4 / (N : ℝ) ^ 3) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (⌈2 * x⌉₊ + 1)] with N hN
      have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have h2x : 2 * x ≤ (N : ℝ) := by
        have h1 : 2 * x ≤ (⌈2 * x⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈2 * x⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show ⌈2 * x⌉₊ ≤ N by omega)
        linarith
      have hdiff : (N : ℝ) / (2 * H) ≤ |(x - (N : ℝ)) / H| := by
        rw [abs_div, abs_of_pos hH, abs_sub_comm, abs_of_nonneg (by linarith)]
        rw [show (N : ℝ) / (2 * H) = ((N : ℝ) / 2) / H by ring]
        exact div_le_div_of_nonneg_right (by linarith) hH.le
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hA := sf4CenterSum_abs_le hB hb hα (N : ℝ)
      rw [abs_of_nonneg hN0.le] at hA
      have hgN : ‖g (N : ℝ)‖ ≤ C4 * (2 * H) ^ 4 / (N : ℝ) ^ 4 := by
        calc ‖sf4F Φ ((x - (N : ℝ)) / H)‖ ≤ C4 / (1 + |(x - (N : ℝ)) / H|) ^ 4 := hb4 _
          _ ≤ C4 / ((N : ℝ) / (2 * H)) ^ 4 :=
              div_le_div_of_nonneg_left hC4.le (by positivity)
                (pow_le_pow_left₀ (by positivity) (by linarith) 4)
          _ = C4 * (2 * H) ^ 4 / (N : ℝ) ^ 4 := by field_simp [hH.ne', hN0.ne']
      calc |sf4CenterSum b α (N : ℝ)| * ‖g (N : ℝ)‖
          ≤ (2 * B * (N : ℝ)) * (C4 * (2 * H) ^ 4 / (N : ℝ) ^ 4) :=
            mul_le_mul hA hgN (norm_nonneg _) (by positivity)
        _ = 2 * B * C4 * (2 * H) ^ 4 / (N : ℝ) ^ 3 := by field_simp [hN0.ne']
    · have h1 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) ^ 3)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using h1.const_mul (2 * B * C4 * (2 * H) ^ 4)
  have hlim_rhs : Filter.Tendsto (fun N : ℕ =>
        (sf4CenterSum b α (N : ℝ) : ℂ) * g (N : ℝ) -
        (∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * g (n : ℝ)) +
        (α : ℂ) * ∫ t in (0 : ℝ)..(N : ℝ), g t)
      Filter.atTop
      (nhds (0 - (∑' n : ℕ, (b (n + 1) : ℂ) * g ((n + 1 : ℕ) : ℝ)) + (α : ℂ) * ∫ t in Set.Ioi (0 : ℝ), g t)) :=
    (hlim_bd.sub hlim_sum).add (hlim_g.const_mul (α : ℂ))
  have hEq_lim : (∫ t in Set.Ioi (0 : ℝ), (sf4CenterSum b α t : ℂ) * g' t) =
      0 - (∑' n : ℕ, (b (n + 1) : ℂ) * g ((n + 1 : ℕ) : ℝ)) + (α : ℂ) * ∫ t in Set.Ioi (0 : ℝ), g t :=
    tendsto_nhds_unique hlim_lhs (hlim_rhs.congr (fun N => (sf4_abel_finite hg hg'c N).symm))
  -- Compute `∫ t in Ioi 0, g' t = -g 0` and `∫ t in Ioi 0, g t = -H * ∫ s in Ioi (x / H), sf4F Φ s`!
  have hint_g' : (∫ t in Set.Ioi (0 : ℝ), g' t) = -g 0 := by
    have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
      (f := g') (b := fun N : ℕ => (N : ℝ)) hg'_int_all.integrableOn tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun N : ℕ => g (N : ℝ) - g 0) Filter.atTop (nhds (0 - g 0)) := by
      refine Filter.Tendsto.sub ?_ tendsto_const_nhds
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' (a := fun N : ℕ => C4 * (2 * H) ^ 4 / (N : ℝ) ^ 4) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (⌈2 * x⌉₊ + 1)] with N hN
        have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        have h2x : 2 * x ≤ (N : ℝ) := by
          have h1 : 2 * x ≤ (⌈2 * x⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : (⌈2 * x⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show ⌈2 * x⌉₊ ≤ N by omega)
          linarith
        have hdiff : (N : ℝ) / (2 * H) ≤ |(x - (N : ℝ)) / H| := by
          rw [abs_div, abs_of_pos hH, abs_sub_comm, abs_of_nonneg (by linarith)]
          rw [show (N : ℝ) / (2 * H) = ((N : ℝ) / 2) / H by ring]
          exact div_le_div_of_nonneg_right (by linarith) hH.le
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        calc ‖sf4F Φ ((x - (N : ℝ)) / H)‖ ≤ C4 / (1 + |(x - (N : ℝ)) / H|) ^ 4 := hb4 _
          _ ≤ C4 / ((N : ℝ) / (2 * H)) ^ 4 :=
              div_le_div_of_nonneg_left hC4.le (by positivity)
                (pow_le_pow_left₀ (by positivity) (by linarith) 4)
          _ = C4 * (2 * H) ^ 4 / (N : ℝ) ^ 4 := by field_simp [hH.ne', hN0.ne']
      · have h1 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) ^ 4)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop)
        simpa [div_eq_mul_inv] using h1.const_mul (C4 * (2 * H) ^ 4)
    have hftc : ∀ N : ℕ, (∫ t in (0 : ℝ)..(N : ℝ), g' t) = g (N : ℝ) - g 0 := fun N =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t) (hg'c.intervalIntegrable _ _)
    have heq := tendsto_nhds_unique h1 (h2.congr (fun N => (hftc N).symm))
    simpa using heq
  have hint_g : (∫ t in Set.Ioi (0 : ℝ), g t) = -(H : ℂ) * ∫ s in Set.Ioi (x / H), sf4F Φ s := by
    -- Change variable `t ↦ (x - t) / H` maps `Ioi 0` to `Iio (x / H)`, then use `∫ sf4F Φ = 0`!
    have himg : (fun t : ℝ => (x - t) / H) '' Set.Ioi (0 : ℝ) = Set.Iio (x / H) := by
      ext s; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
      constructor
      · rintro ⟨t, ht, rfl⟩; rw [div_lt_div_iff_of_pos_right hH]; linarith
      · intro hs; refine ⟨x - H * s, ?_, ?_⟩
        · have := (lt_div_iff₀ hH).mp hs; nlinarith
        · field_simp [hH.ne']; ring
    have hinj : Set.InjOn (fun t : ℝ => (x - t) / H) (Set.Ioi (0 : ℝ)) := by
      intro t₁ _ t₂ _ h1
      have h2 := (div_left_inj₀ hH.ne').mp h1
      linarith
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun t : ℝ => (x - t) / H) (-(1 / H)) (Set.Ioi (0 : ℝ)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => x - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub x
      exact (by simpa [neg_div] using h1.div_const H : HasDerivAt (fun s : ℝ => (x - s) / H) (-(1 / H)) t).hasDerivWithinAt
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj (sf4F Φ)
    rw [himg] at hch
    have hch' : (∫ s in Set.Iio (x / H), sf4F Φ s) = ((1 / H : ℝ) : ℂ) * ∫ t in Set.Ioi (0 : ℝ), g t := by
      rw [hch]
      have habs : |-(1 / H)| = 1 / H := by rw [abs_neg, abs_of_pos (by positivity)]
      simp_rw [habs, Complex.real_smul]
      rw [integral_const_mul]
    have hsplit_all : (∫ s in Set.Iio (x / H), sf4F Φ s) + (∫ s in Set.Ici (x / H), sf4F Φ s) = 0 := by
      have h1 := MeasureTheory.integral_add_compl (s := Set.Iio (x / H)) measurableSet_Iio hF_int
      rw [Set.compl_Iio, sf4F_integral_zero hΦ hsupp] at h1
      exact h1
    have hIci_eq : (∫ s in Set.Ici (x / H), sf4F Φ s) = ∫ s in Set.Ioi (x / H), sf4F Φ s :=
      MeasureTheory.integral_Ici_eq_integral_Ioi
    rw [hIci_eq] at hsplit_all
    have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
    have hIio : (∫ s in Set.Iio (x / H), sf4F Φ s) = -(∫ s in Set.Ioi (x / H), sf4F Φ s) := by
      linear_combination hsplit_all
    rw [hIio] at hch'
    have hmul := congrArg (fun z : ℂ => (H : ℂ) * z) hch'.symm
    push_cast at hmul
    field_simp [hHC] at hmul
    linear_combination hmul
  -- Combine `hEq_lim`, `hint_g'`, and `hint_g`!
  have hsub_int : (∫ t in Set.Ioi (0 : ℝ), ((sf4CenterSum b α t - sf4CenterSum b α x : ℝ) : ℂ) * g' t) =
      (∫ t in Set.Ioi (0 : ℝ), (sf4CenterSum b α t : ℂ) * g' t) -
      (sf4CenterSum b α x : ℂ) * ∫ t in Set.Ioi (0 : ℝ), g' t := by
    have heq : (fun t : ℝ => ((sf4CenterSum b α t - sf4CenterSum b α x : ℝ) : ℂ) * g' t) =
        fun t => (sf4CenterSum b α t : ℂ) * g' t - (sf4CenterSum b α x : ℂ) * g' t := by
      ext t; push_cast; ring
    rw [heq, MeasureTheory.integral_sub hAg'_int (hg'_int_all.integrableOn.const_mul _), integral_const_mul]
  have hscale : (∫ t in Set.Ioi (0 : ℝ), ((sf4CenterSum b α t - sf4CenterSum b α x : ℝ) : ℂ) * g' t) =
      (-(1 / H : ℝ) : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
        ((sf4CenterSum b α t - sf4CenterSum b α x : ℝ) : ℂ) * deriv (sf4F Φ) ((x - t) / H) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    dsimp only [g']; ring
  have hg0 : g 0 = sf4F Φ (x / H) := by unfold g; simp
  rw [hscale, hint_g', hg0, hEq_lim, hint_g] at hsub_int
  dsimp only [g] at hsub_int
  push_cast at hsub_int ⊢
  rw [one_div] at hsub_int
  linear_combination hsub_int

/-- Pointwise squared-norm bound for `S(y)` via Abel summation + Cauchy-Schwarz in `w`. -/
private lemma sf4_abel_pt_sq {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    {C14 C12' : ℝ} (hC14 : 0 < C14) (hb14 : ∀ u : ℝ, ‖sf4F Φ u‖ ≤ C14 / (1 + |u|) ^ 14)
    (hC12' : 0 < C12') (hb12' : ∀ u : ℝ, ‖deriv (sf4F Φ) u‖ ≤ C12' / (1 + |u|) ^ 12)
    {b : ℕ → ℝ} {α B X₀ u₀ : ℝ}
    (hB : 1 ≤ B) (hb : ∀ n, |b n| ≤ B) (hα : |α| ≤ B) (hu₀ : 0 < u₀) (hX₀ : 4 * u₀ ≤ X₀)
    {y : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    ‖∑' n : ℕ, (b (n + 1) : ℂ) * sf4F Φ ((X₀ / y - ((n + 1 : ℕ) : ℝ)) / (u₀ / y ^ 2))‖ ^ 2 ≤
      3 * (Real.pi * (9 / 4 * C12') ^ 2 *
        ∫ w : ℝ, (1 : ℝ) / (1 + |w|) ^ 22 *
          (if X₀ / y - u₀ * w < 0 then 0 else (sf4CenterSum b α (X₀ / y - u₀ * w) - sf4CenterSum b α (X₀ / y)) ^ 2)) +
      3 * (Real.pi * B * u₀ * C14 * (3 / 2 * u₀ / X₀) ^ 12) ^ 2 +
      3 * (2 * B * X₀ * C14 * (3 / 2 * u₀ / X₀) ^ 12) ^ 2 := by
  have hX₀pos : 0 < X₀ := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hy0 : 0 < y := by linarith [hy.1]
  have hy2_ge1 : 1 ≤ y ^ 2 := by nlinarith [hy.1]
  have hy2_le : y ^ 2 ≤ 9 / 4 := by nlinarith [hy.1, hy.2]
  set x : ℝ := X₀ / y with hx_def
  set H : ℝ := u₀ / y ^ 2 with hH_def
  have hx0 : 0 < x := div_pos hX₀pos hy0
  have hH0 : 0 < H := div_pos hu₀ (sq_pos_of_pos hy0)
  have hx_ge : (2 / 3 : ℝ) * X₀ ≤ x := by rw [hx_def, le_div_iff₀ hy0]; nlinarith [hy.2]
  have hx_le : x ≤ X₀ := div_le_self hX₀pos.le hy.1
  have hH_le : H ≤ u₀ := div_le_self hu₀.le hy2_ge1
  have hHx_le : H / x ≤ (3 / 2 : ℝ) * u₀ / X₀ := by
    calc H / x ≤ u₀ / ((2 / 3 : ℝ) * X₀) :=
          div_le_div₀ hu₀.le hH_le (by positivity) hx_ge
      _ = (3 / 2 : ℝ) * u₀ / X₀ := by ring
  obtain ⟨_, hdiff_int, hF_int, hid⟩ := sf4_abel_identity hΦ hsupp hB0 hb hα hx0 hH0
  have hT2 : ‖((α * H : ℝ) : ℂ) * ∫ s in Set.Ioi (x / H), sf4F Φ s‖ ≤
      Real.pi * B * u₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12 := by
    have hint_dom : IntegrableOn (fun s : ℝ => C14 * (H / x) ^ 12 * (1 / (1 + |s|) ^ 2)) (Set.Ioi (x / H)) :=
      ((sf4_integral_inv_one_add_abs_pow (m := 2) le_rfl).1.const_mul _).integrableOn
    have hpt_F : ∀ s ∈ Set.Ioi (x / H), ‖sf4F Φ s‖ ≤ C14 * (H / x) ^ 12 * (1 / (1 + |s|) ^ 2) := by
      intro s hs
      have hs0 : 0 < s := lt_trans (div_pos hx0 hH0) hs
      have h1 : x / H ≤ 1 + |s| := by rw [abs_of_pos hs0]; linarith [Set.mem_Ioi.mp hs]
      have hp12 : (x / H) ^ 12 ≤ (1 + |s|) ^ 12 := pow_le_pow_left₀ (by positivity) h1 12
      calc ‖sf4F Φ s‖ ≤ C14 / (1 + |s|) ^ 14 := hb14 s
        _ = C14 / ((1 + |s|) ^ 12 * (1 + |s|) ^ 2) := by rw [← pow_add]
        _ ≤ C14 / ((x / H) ^ 12 * (1 + |s|) ^ 2) :=
            div_le_div_of_nonneg_left hC14.le (by positivity) (mul_le_mul_of_nonneg_right hp12 (by positivity))
        _ = C14 * (H / x) ^ 12 * (1 / (1 + |s|) ^ 2) := by field_simp [hx0.ne', hH0.ne']
    have hint_le : ‖∫ s in Set.Ioi (x / H), sf4F Φ s‖ ≤ Real.pi * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12 := by
      calc ‖∫ s in Set.Ioi (x / H), sf4F Φ s‖
          ≤ ∫ s in Set.Ioi (x / H), ‖sf4F Φ s‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioi (x / H), C14 * (H / x) ^ 12 * (1 / (1 + |s|) ^ 2) :=
            MeasureTheory.setIntegral_mono_on hF_int.norm hint_dom measurableSet_Ioi hpt_F
        _ ≤ ∫ s : ℝ, C14 * (H / x) ^ 12 * (1 / (1 + |s|) ^ 2) :=
            MeasureTheory.setIntegral_le_integral
              ((sf4_integral_inv_one_add_abs_pow (m := 2) le_rfl).1.const_mul _)
              (Filter.Eventually.of_forall (fun _ => by positivity))
        _ = C14 * (H / x) ^ 12 * ∫ s : ℝ, (1 : ℝ) / (1 + |s|) ^ 2 := integral_const_mul _ _
        _ ≤ C14 * (H / x) ^ 12 * Real.pi :=
            mul_le_mul_of_nonneg_left (sf4_integral_inv_one_add_abs_pow (m := 2) le_rfl).2 (by positivity)
        _ ≤ Real.pi * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12 := by
            have hp := pow_le_pow_left₀ (by positivity) hHx_le 12
            have h1 := mul_le_mul_of_nonneg_left hp (show 0 ≤ Real.pi * C14 by positivity)
            linarith [show C14 * (H / x) ^ 12 * Real.pi = Real.pi * C14 * (H / x) ^ 12 by ring]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hH0]
    have haH : |α| * H ≤ B * u₀ := mul_le_mul hα hH_le hH0.le hB0
    calc |α| * H * ‖∫ s in Set.Ioi (x / H), sf4F Φ s‖
        ≤ (B * u₀) * (Real.pi * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) :=
          mul_le_mul haH hint_le (norm_nonneg _) (by positivity)
      _ = Real.pi * B * u₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12 := by ring
  have hT3 : ‖(sf4CenterSum b α x : ℂ) * sf4F Φ (x / H)‖ ≤
      2 * B * X₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hAx : |sf4CenterSum b α x| ≤ 2 * B * X₀ := by
      have h1 := sf4CenterSum_abs_le hB0 hb hα x
      rw [abs_of_pos hx0] at h1
      exact h1.trans (by nlinarith)
    have hFx : ‖sf4F Φ (x / H)‖ ≤ C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12 := by
      have hge : x / H ≤ 1 + |x / H| := by rw [abs_of_pos (div_pos hx0 hH0)]; linarith
      have hpow : (x / H) ^ 12 ≤ (1 + |x / H|) ^ 14 :=
        (pow_le_pow_left₀ (by positivity) hge 12).trans
          (pow_le_pow_right₀ (by linarith [abs_nonneg (x / H)]) (by norm_num))
      calc ‖sf4F Φ (x / H)‖ ≤ C14 / (1 + |x / H|) ^ 14 := hb14 _
        _ ≤ C14 / (x / H) ^ 12 := div_le_div_of_nonneg_left hC14.le (by positivity) hpow
        _ = C14 * (H / x) ^ 12 := by field_simp [hx0.ne', hH0.ne']
        _ ≤ C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hHx_le 12) hC14.le
    calc |sf4CenterSum b α x| * ‖sf4F Φ (x / H)‖
        ≤ (2 * B * X₀) * (C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) :=
          mul_le_mul hAx hFx (norm_nonneg _) (by positivity)
      _ = 2 * B * X₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12 := by ring
  have hT1 : ‖((1 / H : ℝ) : ℂ) * (∫ t in Set.Ioi (0 : ℝ),
      ((sf4CenterSum b α t - sf4CenterSum b α x : ℝ) : ℂ) * deriv (sf4F Φ) ((x - t) / H))‖ ^ 2 ≤
      Real.pi * (9 / 4 * C12') ^ 2 *
        ∫ w : ℝ, (1 : ℝ) / (1 + |w|) ^ 22 *
          (if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2) := by
    have himg : (fun w : ℝ => x - u₀ * w) '' Set.Iio (x / u₀) = Set.Ioi (0 : ℝ) := by
      ext t; simp only [Set.mem_image, Set.mem_Iio, Set.mem_Ioi]
      constructor
      · rintro ⟨w, hw, rfl⟩; have := (lt_div_iff₀ hu₀).mp hw; nlinarith
      · intro ht; refine ⟨(x - t) / u₀, ?_, ?_⟩
        · rw [div_lt_div_iff_of_pos_right hu₀]; linarith
        · field_simp [hu₀.ne']; ring
    have hinj : Set.InjOn (fun w : ℝ => x - u₀ * w) (Set.Iio (x / u₀)) := fun w₁ _ w₂ _ h =>
      mul_left_cancel₀ hu₀.ne' (by linarith)
    have hderiv : ∀ w ∈ Set.Iio (x / u₀),
        HasDerivWithinAt (fun w : ℝ => x - u₀ * w) (-u₀) (Set.Iio (x / u₀)) w := by
      intro w _
      have h1 : HasDerivAt (fun w : ℝ => x - u₀ * w) (-u₀) w := by
        simpa using ((hasDerivAt_id w).const_mul u₀).const_sub x
      exact h1.hasDerivWithinAt
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Iio hderiv hinj
      (fun t : ℝ => ((sf4CenterSum b α t - sf4CenterSum b α x : ℝ) : ℂ) * deriv (sf4F Φ) ((x - t) / H))
    rw [himg] at hch
    have hT1_rw : ‖((1 / H : ℝ) : ℂ) * (∫ t in Set.Ioi (0 : ℝ),
        ((sf4CenterSum b α t - sf4CenterSum b α x : ℝ) : ℂ) * deriv (sf4F Φ) ((x - t) / H))‖ ≤
        ∫ w in Set.Iio (x / u₀), (9 / 4 * C12' / (1 + |w|) ^ 12) *
          |sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x| := by
      rw [hch, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / H)]
      have habs : |-u₀| = u₀ := by rw [abs_neg, abs_of_pos hu₀]
      simp_rw [habs, Complex.real_smul]
      rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu₀, ← mul_assoc]
      have huH : 1 / H * u₀ = y ^ 2 := by rw [hH_def]; field_simp [hu₀.ne', hy0.ne']
      rw [huH]
      have harg_eq : ∀ w : ℝ, (x - (x - u₀ * w)) / H = y ^ 2 * w := fun w => by
        rw [hH_def]; field_simp [hu₀.ne', hy0.ne']; ring
      have hint_w : IntegrableOn (fun w : ℝ =>
          ((sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x : ℝ) : ℂ) *
            deriv (sf4F Φ) ((x - (x - u₀ * w)) / H)) (Set.Iio (x / u₀)) := by
        have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
          (g := fun t : ℝ => ((sf4CenterSum b α t - sf4CenterSum b α x : ℝ) : ℂ) *
            deriv (sf4F Φ) ((x - t) / H)) measurableSet_Iio hderiv hinj).mp (by rwa [himg])
        have h2 : IntegrableOn (fun w : ℝ => ((1 / u₀ : ℝ) : ℂ) * (|-u₀| •
            (((sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x : ℝ) : ℂ) *
              deriv (sf4F Φ) ((x - (x - u₀ * w)) / H)))) (Set.Iio (x / u₀)) :=
          h1.const_mul ((1 / u₀ : ℝ) : ℂ)
        refine h2.congr_fun (fun w _ => ?_) measurableSet_Iio
        simp only [habs, Complex.real_smul]
        have huC : (u₀ : ℂ) ≠ 0 := by exact_mod_cast hu₀.ne'
        push_cast; field_simp [huC]
      have hdom_int : Integrable (fun w : ℝ => (9 / 4 * C12' / (1 + |w|) ^ 12) *
          (2 * B * (u₀ * |w| + 1))) := by
        have h1 := (sf4_integral_inv_one_add_abs_pow (m := 10) (by norm_num)).1.const_mul
          (9 / 4 * C12' * (2 * B * (u₀ + 1)))
        have hcont : Continuous (fun w : ℝ => (9 / 4 * C12' / (1 + |w|) ^ 12) * (2 * B * (u₀ * |w| + 1))) :=
          (continuous_const.div ((continuous_const.add continuous_abs).pow 12)
            (fun w => by change (1 + |w|) ^ 12 ≠ 0; exact pow_ne_zero 12 (ne_of_gt (by linarith [abs_nonneg w])))).mul
            (continuous_const.mul ((continuous_const.mul continuous_abs).add continuous_const))
        refine h1.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun w => ?_))
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hw1 : u₀ * |w| + 1 ≤ (u₀ + 1) * (1 + |w|) := by nlinarith [abs_nonneg w]
        have hden : (1 + |w|) ^ 10 ≤ (1 + |w|) ^ 11 :=
          pow_le_pow_right₀ (by linarith [abs_nonneg w]) (by norm_num)
        calc (9 / 4 * C12' / (1 + |w|) ^ 12) * (2 * B * (u₀ * |w| + 1))
            ≤ (9 / 4 * C12' / (1 + |w|) ^ 12) * (2 * B * ((u₀ + 1) * (1 + |w|))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw1 (by positivity)) (by positivity)
          _ = (9 / 4 * C12' * (2 * B * (u₀ + 1))) / (1 + |w|) ^ 11 := by
              have hne : (1 : ℝ) + |w| ≠ 0 := by positivity
              field_simp [hne]
          _ ≤ (9 / 4 * C12' * (2 * B * (u₀ + 1))) * (1 / (1 + |w|) ^ 10) := by
              rw [mul_one_div]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have hdom_meas : AEStronglyMeasurable (fun w : ℝ => (9 / 4 * C12' / (1 + |w|) ^ 12) *
          |sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x|) (volume.restrict (Set.Iio (x / u₀))) := by
        have habs_m : Measurable (fun w : ℝ => |w|) := continuous_abs.measurable
        refine Measurable.aestronglyMeasurable ?_
        exact (measurable_const.div ((measurable_const.add habs_m).pow_const 12)).mul
          (habs_m.comp
            (((sf4CenterSum_measurable b α).comp (measurable_const.sub (measurable_const.mul measurable_id))).sub
              measurable_const))
      have hdom_w : IntegrableOn (fun w : ℝ => (9 / 4 * C12' / (1 + |w|) ^ 12) *
          |sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x|) (Set.Iio (x / u₀)) := by
        refine hdom_int.integrableOn.mono' hdom_meas ?_
        filter_upwards [ae_restrict_mem measurableSet_Iio] with w hw
        have hltw : w < x / u₀ := hw
        have hxuw : 0 ≤ x - u₀ * w := by have := (lt_div_iff₀ hu₀).mp hltw; nlinarith
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsub := sf4CenterSum_sub_abs_le hB0 hb hα hx0.le hxuw
        have hdiff : |(x - u₀ * w) - x| = u₀ * |w| := by
          rw [show (x - u₀ * w) - x = -(u₀ * w) by ring, abs_neg, abs_mul, abs_of_pos hu₀]
        rw [hdiff] at hsub; exact hsub
      calc y ^ 2 * ‖∫ w in Set.Iio (x / u₀), _‖
          ≤ y ^ 2 * ∫ w in Set.Iio (x / u₀), ‖((sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x : ℝ) : ℂ) *
              deriv (sf4F Φ) ((x - (x - u₀ * w)) / H)‖ :=
            mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (by positivity)
        _ = ∫ w in Set.Iio (x / u₀), y ^ 2 * ‖((sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x : ℝ) : ℂ) *
              deriv (sf4F Φ) ((x - (x - u₀ * w)) / H)‖ := (integral_const_mul _ _).symm
        _ ≤ ∫ w in Set.Iio (x / u₀), (9 / 4 * C12' / (1 + |w|) ^ 12) *
              |sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x| := by
            refine MeasureTheory.setIntegral_mono_on (hint_w.norm.const_mul _) hdom_w measurableSet_Iio (fun w _ => ?_)
            rw [harg_eq w, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h1w : 1 + |w| ≤ 1 + |y ^ 2 * w| := by
              rw [abs_mul, abs_of_pos (sq_pos_of_pos hy0)]
              nlinarith [abs_nonneg w]
            have hder : ‖deriv (sf4F Φ) (y ^ 2 * w)‖ ≤ C12' / (1 + |w|) ^ 12 :=
              (hb12' _).trans (div_le_div_of_nonneg_left hC12'.le (by positivity)
                (pow_le_pow_left₀ (by positivity) h1w 12))
            calc y ^ 2 * (|sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x| * ‖deriv (sf4F Φ) (y ^ 2 * w)‖)
                ≤ (9 / 4 : ℝ) * (|sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x| * (C12' / (1 + |w|) ^ 12)) :=
                  mul_le_mul hy2_le (mul_le_mul_of_nonneg_left hder (abs_nonneg _)) (by positivity) (by norm_num)
              _ = (9 / 4 * C12' / (1 + |w|) ^ 12) * |sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x| := by ring
    let f1 : ℝ → ℝ := fun w => (1 : ℝ) / (1 + |w|) ^ 2
    let f2 : ℝ → ℝ := fun w => (9 / 4 * C12') ^ 2 / (1 + |w|) ^ 22 *
      (if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2)
    have hf1_int : Integrable f1 := (sf4_integral_inv_one_add_abs_pow (m := 2) le_rfl).1
    have hf2_int : Integrable f2 := by
      have hdom2 : Integrable (fun w : ℝ => (9 / 4 * C12') ^ 2 * (2 * B * (u₀ + 1)) ^ 2 * (1 / (1 + |w|) ^ 20)) :=
        (sf4_integral_inv_one_add_abs_pow (m := 20) (by norm_num)).1.const_mul _
      have hmeas2 : Measurable f2 := by
        have habs_m : Measurable (fun w : ℝ => |w|) := continuous_abs.measurable
        unfold f2
        refine (measurable_const.div ((measurable_const.add habs_m).pow_const 22)).mul ?_
        refine Measurable.ite (measurableSet_lt (measurable_const.sub (measurable_const.mul measurable_id)) measurable_const)
          measurable_const ?_
        exact (((sf4CenterSum_measurable b α).comp (measurable_const.sub (measurable_const.mul measurable_id))).sub
          measurable_const).pow_const 2
      refine hdom2.mono' hmeas2.aestronglyMeasurable (Filter.Eventually.of_forall (fun w => ?_))
      unfold f2
      rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
      split_ifs with hlt
      · rw [mul_zero]; positivity
      · push Not at hlt
        have hsub := sf4CenterSum_sub_abs_le hB0 hb hα hx0.le hlt
        have hdiff : |(x - u₀ * w) - x| = u₀ * |w| := by
          rw [show (x - u₀ * w) - x = -(u₀ * w) by ring, abs_neg, abs_mul, abs_of_pos hu₀]
        rw [hdiff] at hsub
        have hsq : (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2 ≤
            (2 * B * (u₀ + 1)) ^ 2 * (1 + |w|) ^ 2 := by
          have h1 : 2 * B * (u₀ * |w| + 1) ≤ (2 * B * (u₀ + 1)) * (1 + |w|) := by nlinarith [abs_nonneg w]
          have h2 := pow_le_pow_left₀ (abs_nonneg _) (hsub.trans h1) 2
          rwa [sq_abs, mul_pow] at h2
        calc (9 / 4 * C12') ^ 2 / (1 + |w|) ^ 22 * (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2
            ≤ (9 / 4 * C12') ^ 2 / (1 + |w|) ^ 22 * ((2 * B * (u₀ + 1)) ^ 2 * (1 + |w|) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (9 / 4 * C12') ^ 2 * (2 * B * (u₀ + 1)) ^ 2 * (1 / (1 + |w|) ^ 20) := by
              have hne : (1 : ℝ) + |w| ≠ 0 := by positivity
              field_simp [hne]
    let I2 : ℝ := ∫ w : ℝ, f2 w
    have hI2_nn : 0 ≤ I2 := integral_nonneg (fun w => by unfold f2; split_ifs <;> positivity)
    have hI1_le : (∫ w : ℝ, f1 w) ≤ Real.pi := (sf4_integral_inv_one_add_abs_pow (m := 2) le_rfl).2
    have hCS_int : (∫ w in Set.Iio (x / u₀), (9 / 4 * C12' / (1 + |w|) ^ 12) *
        |sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x|) ^ 2 ≤ Real.pi * I2 := by
      let J : ℝ := ∫ w in Set.Iio (x / u₀), (9 / 4 * C12' / (1 + |w|) ^ 12) *
        |sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x|
      have hJ_nn : 0 ≤ J := setIntegral_nonneg measurableSet_Iio (fun _ _ => by positivity)
      have hAMGM : ∀ t : ℝ, 0 < t → J ≤ (t / 2) * Real.pi + (1 / (2 * t)) * I2 := by
        intro t ht
        have hpt_am : ∀ w ∈ Set.Iio (x / u₀),
            (9 / 4 * C12' / (1 + |w|) ^ 12) * |sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x| ≤
              (t / 2) * f1 w + (1 / (2 * t)) * f2 w := by
          intro w hw
          have hltw : w < x / u₀ := hw
          have hxuw : ¬ (x - u₀ * w < 0) := by have := (lt_div_iff₀ hu₀).mp hltw; linarith
          unfold f1 f2
          rw [ite_eq_right hxuw]
          set u1 : ℝ := 1 + |w|
          set dA : ℝ := sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x
          let A1 : ℝ := Real.sqrt t / u1
          let A2 : ℝ := (9 / 4 * C12') * |dA| / (Real.sqrt t * u1 ^ 11)
          have hsq := sq_nonneg (A1 - A2)
          have hA1sq : A1 ^ 2 = t / u1 ^ 2 := by
            unfold A1; rw [div_pow, Real.sq_sqrt ht.le]
          have hA2sq : A2 ^ 2 = (9 / 4 * C12') ^ 2 / u1 ^ 22 * dA ^ 2 / t := by
            unfold A2
            rw [div_pow, mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt ht.le, ← pow_mul]
            ring
          have hA1A2 : A1 * A2 = (9 / 4 * C12' / u1 ^ 12) * |dA| := by
            unfold A1 A2
            have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
            rw [div_mul_div_comm, mul_comm u1 (Real.sqrt t * u1 ^ 11),
              mul_assoc (Real.sqrt t) (u1 ^ 11) u1, ← pow_succ,
              mul_div_mul_left _ _ hst, mul_div_right_comm]
          have h1 : A1 * A2 ≤ (A1 ^ 2 + A2 ^ 2) / 2 := by nlinarith only [hsq]
          rw [hA1A2, hA1sq, hA2sq] at h1
          linarith only [h1, show (t / u1 ^ 2 + (9 / 4 * C12') ^ 2 / u1 ^ 22 * dA ^ 2 / t) / 2 =
              t / 2 * (1 / u1 ^ 2) + 1 / (2 * t) * ((9 / 4 * C12') ^ 2 / u1 ^ 22 * dA ^ 2) by ring]
        have hJ_int : IntegrableOn (fun w : ℝ => (9 / 4 * C12' / (1 + |w|) ^ 12) *
            |sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x|) (Set.Iio (x / u₀)) := by
          have habs_m : Measurable (fun w : ℝ => |w|) := continuous_abs.measurable
          have hmeas : Measurable (fun w : ℝ => (9 / 4 * C12' / (1 + |w|) ^ 12) *
              |sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x|) :=
            (measurable_const.div ((measurable_const.add habs_m).pow_const 12)).mul
              (habs_m.comp
                (((sf4CenterSum_measurable b α).comp (measurable_const.sub (measurable_const.mul measurable_id))).sub
                  measurable_const))
          refine ((hf1_int.const_mul (t / 2)).add (hf2_int.const_mul (1 / (2 * t)))).integrableOn.mono'
            hmeas.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Iio] with w hw
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact hpt_am w hw
        calc J ≤ ∫ w in Set.Iio (x / u₀), ((t / 2) * f1 w + (1 / (2 * t)) * f2 w) :=
              MeasureTheory.setIntegral_mono_on hJ_int
                ((hf1_int.const_mul _).add (hf2_int.const_mul _)).integrableOn measurableSet_Iio hpt_am
          _ ≤ ∫ w : ℝ, ((t / 2) * f1 w + (1 / (2 * t)) * f2 w) :=
              MeasureTheory.setIntegral_le_integral ((hf1_int.const_mul _).add (hf2_int.const_mul _))
                (Filter.Eventually.of_forall (fun w => by dsimp only [f1, f2]; change (0 : ℝ) ≤ _; split_ifs <;> positivity))
          _ = (t / 2) * (∫ w : ℝ, f1 w) + (1 / (2 * t)) * I2 := by
              rw [MeasureTheory.integral_add (hf1_int.const_mul _) (hf2_int.const_mul _),
                integral_const_mul, integral_const_mul]
          _ ≤ (t / 2) * Real.pi + (1 / (2 * t)) * I2 :=
              by exact add_le_add (mul_le_mul_of_nonneg_left hI1_le (by positivity)) le_rfl
      by_cases hI20 : I2 = 0
      · have hJ0 : J = 0 := by
          by_contra hne
          have hJpos : 0 < J := lt_of_le_of_ne hJ_nn (Ne.symm hne)
          have h1 := hAMGM (J / Real.pi) (div_pos hJpos Real.pi_pos)
          rw [hI20, mul_zero, add_zero] at h1
          have : (J / Real.pi) / 2 * Real.pi = J / 2 := by field_simp [Real.pi_pos.ne']
          linarith only [h1, this, hJpos]
        change J ^ 2 ≤ Real.pi * I2
        rw [hJ0, hI20]; norm_num
      · have hI2pos : 0 < I2 := lt_of_le_of_ne hI2_nn (Ne.symm hI20)
        let t0 : ℝ := Real.sqrt (I2 / Real.pi)
        have ht0 : 0 < t0 := Real.sqrt_pos.mpr (div_pos hI2pos Real.pi_pos)
        have h1 := hAMGM t0 ht0
        have hval : (t0 / 2) * Real.pi + (1 / (2 * t0)) * I2 = Real.sqrt (Real.pi * I2) := by
          have hsq : t0 ^ 2 = I2 / Real.pi := Real.sq_sqrt (div_nonneg hI2_nn Real.pi_pos.le)
          have hsq2 : t0 ^ 2 * Real.pi = I2 := by rw [hsq]; field_simp [Real.pi_pos.ne']
          have hprod : Real.sqrt (Real.pi * I2) = t0 * Real.pi := by
            have hmul : (t0 * Real.pi) ^ 2 = Real.pi * I2 := by
              rw [mul_pow, hsq]; field_simp [Real.pi_pos.ne']
            rw [← hmul, Real.sqrt_sq (by positivity)]
          rw [hprod]
          field_simp [ht0.ne', Real.pi_pos.ne']
          linarith only [hsq2]
        rw [hval] at h1
        change J ^ 2 ≤ Real.pi * I2
        calc J ^ 2 ≤ (Real.sqrt (Real.pi * I2)) ^ 2 := pow_le_pow_left₀ hJ_nn h1 2
          _ = Real.pi * I2 := Real.sq_sqrt (by positivity)
    have hI2_eq : I2 = (9 / 4 * C12') ^ 2 * ∫ w : ℝ, (1 : ℝ) / (1 + |w|) ^ 22 *
        (if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2) := by
      unfold I2 f2
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun w => by dsimp only; rw [div_eq_mul_one_div, mul_assoc]))
    calc ‖((1 / H : ℝ) : ℂ) * _‖ ^ 2
        ≤ (∫ w in Set.Iio (x / u₀), (9 / 4 * C12' / (1 + |w|) ^ 12) *
            |sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hT1_rw 2
      _ ≤ Real.pi * I2 := hCS_int
      _ = Real.pi * (9 / 4 * C12') ^ 2 * ∫ w : ℝ, (1 : ℝ) / (1 + |w|) ^ 22 *
            (if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2) := by
          rw [hI2_eq, ← mul_assoc]
  have h3sq : ∀ z₁ z₂ z₃ : ℂ, ‖z₁ - z₂ + z₃‖ ^ 2 ≤ 3 * ‖z₁‖ ^ 2 + 3 * ‖z₂‖ ^ 2 + 3 * ‖z₃‖ ^ 2 := by
    intro z₁ z₂ z₃
    have h1 : ‖z₁ - z₂ + z₃‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith only [h2, sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₂‖ - ‖z₃‖), sq_nonneg (‖z₁‖ - ‖z₃‖)]
  rw [hid]
  have hcomb := h3sq
    (((1 / H : ℝ) : ℂ) * (∫ t in Set.Ioi (0 : ℝ), ((sf4CenterSum b α t - sf4CenterSum b α x : ℝ) : ℂ) * deriv (sf4F Φ) ((x - t) / H)))
    (((α * H : ℝ) : ℂ) * ∫ s in Set.Ioi (x / H), sf4F Φ s)
    ((sf4CenterSum b α x : ℂ) * sf4F Φ (x / H))
  have hT2sq : ‖((α * H : ℝ) : ℂ) * ∫ s in Set.Ioi (x / H), sf4F Φ s‖ ^ 2 ≤
      (Real.pi * B * u₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hT2 2
  have hT3sq : ‖(sf4CenterSum b α x : ℂ) * sf4F Φ (x / H)‖ ^ 2 ≤
      (2 * B * X₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hT3 2
  linarith only [hcomb, hT1, hT2sq, hT3sq]

/-- Smooth kernel-to-interval-variance L² transfer over `y ∈ [1, 3/2]`. -/
lemma sf4_abel_L2_transfer {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℕ → ℝ) (α B X₀ u₀ : ℝ),
      1 ≤ B → (∀ n, |b n| ≤ B) → |α| ≤ B → 0 < u₀ → 4 * u₀ ≤ X₀ →
      let S : ℝ → ℂ := fun y =>
        ∑' n : ℕ, (b (n + 1) : ℂ) * sf4F Φ ((X₀ / y - ((n + 1 : ℕ) : ℝ)) / (u₀ / y ^ 2))
      IntegrableOn (fun y : ℝ => ‖S y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) ∧
      IntegrableOn (fun w : ℝ => (1 : ℝ) / (1 + |w|) ^ 22 *
        ∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀,
          if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2) Set.univ ∧
      (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖S y‖ ^ 2) ≤
        C * ((1 / X₀) * (∫ w : ℝ, (1 : ℝ) / (1 + |w|) ^ 22 *
          ∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀,
            if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2) +
          B ^ 2 * (X₀ + u₀) ^ 2 * (u₀ / X₀) ^ 24) := by
  obtain ⟨C14, hC14, hb14⟩ := sf4F_decay hΦ hsupp 14
  obtain ⟨C12', hC12', hb12'⟩ := sf4F_deriv_decay hΦ hsupp 12
  refine ⟨1000000 * (C14 ^ 2 + C12' ^ 2), by positivity, ?_⟩
  intro b α B X₀ u₀ hB hb hα hu₀ hX₀ S
  have hX₀pos : 0 < X₀ := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hpt_S : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
      ‖S y‖ ^ 2 ≤ 3 * (Real.pi * (9 / 4 * C12') ^ 2 *
        ∫ w : ℝ, (1 : ℝ) / (1 + |w|) ^ 22 *
          (if X₀ / y - u₀ * w < 0 then 0 else (sf4CenterSum b α (X₀ / y - u₀ * w) - sf4CenterSum b α (X₀ / y)) ^ 2)) +
        3 * (Real.pi * B * u₀ * C14 * (3 / 2 * u₀ / X₀) ^ 12) ^ 2 +
        3 * (2 * B * X₀ * C14 * (3 / 2 * u₀ / X₀) ^ 12) ^ 2 :=
    fun _ hy => sf4_abel_pt_sq hΦ hsupp hC14 hb14 hC12' hb12' hB hb hα hu₀ hX₀ hy
  -- Product integrability of `K(y, w) := 1/(1+|w|)^22 * (if X₀/y - u₀*w < 0 then 0 else (A(X₀/y - u₀*w) - A(X₀/y))^2)` on `[1, 3/2] × ℝ`!
  let K : ℝ × ℝ → ℝ := fun p =>
    (1 : ℝ) / (1 + |p.2|) ^ 22 *
      (if X₀ / p.1 - u₀ * p.2 < 0 then 0 else
        (sf4CenterSum b α (X₀ / p.1 - u₀ * p.2) - sf4CenterSum b α (X₀ / p.1)) ^ 2)
  have hK_meas : Measurable K := by
    have habs_m : Measurable (fun w : ℝ => |w|) := continuous_abs.measurable
    unfold K
    refine (measurable_const.div ((measurable_const.add (habs_m.comp measurable_snd)).pow_const 22)).mul ?_
    refine Measurable.ite
      (measurableSet_lt ((measurable_const.div measurable_fst).sub (measurable_const.mul measurable_snd)) measurable_const)
      measurable_const ?_
    exact (((sf4CenterSum_measurable b α).comp ((measurable_const.div measurable_fst).sub (measurable_const.mul measurable_snd))).sub
      ((sf4CenterSum_measurable b α).comp (measurable_const.div measurable_fst))).pow_const 2
  have hK_dom : ∀ p ∈ Set.Icc (1 : ℝ) (3 / 2) ×ˢ (Set.univ : Set ℝ),
      ‖K p‖ ≤ (2 * B * (u₀ + 1)) ^ 2 * (1 / (1 + |p.2|) ^ 20) := by
    intro p hp
    have hy0 : 0 < p.1 := by linarith [hp.1.1]
    have hx0 : 0 ≤ X₀ / p.1 := div_nonneg hX₀pos.le hy0.le
    unfold K
    rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    split_ifs with hlt
    · rw [mul_zero]; positivity
    · push Not at hlt
      have hsub := sf4CenterSum_sub_abs_le hB0 hb hα hx0 hlt
      have hdiff : |(X₀ / p.1 - u₀ * p.2) - X₀ / p.1| = u₀ * |p.2| := by
        rw [show (X₀ / p.1 - u₀ * p.2) - X₀ / p.1 = -(u₀ * p.2) by ring, abs_neg, abs_mul, abs_of_pos hu₀]
      rw [hdiff] at hsub
      have h1 : 2 * B * (u₀ * |p.2| + 1) ≤ (2 * B * (u₀ + 1)) * (1 + |p.2|) := by nlinarith [abs_nonneg p.2]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hsub.trans h1) 2
      rw [sq_abs, mul_pow] at hsq
      calc (1 : ℝ) / (1 + |p.2|) ^ 22 * (sf4CenterSum b α (X₀ / p.1 - u₀ * p.2) - sf4CenterSum b α (X₀ / p.1)) ^ 2
          ≤ (1 : ℝ) / (1 + |p.2|) ^ 22 * ((2 * B * (u₀ + 1)) ^ 2 * (1 + |p.2|) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (2 * B * (u₀ + 1)) ^ 2 * (1 / (1 + |p.2|) ^ 20) := by
            have hne : (1 : ℝ) + |p.2| ≠ 0 := by positivity
            field_simp [hne]
  have hK_prod_int : Integrable K ((volume.restrict (Set.Icc (1 : ℝ) (3 / 2))).prod volume) := by
    have hdom_prod : Integrable (fun p : ℝ × ℝ => (2 * B * (u₀ + 1)) ^ 2 * (1 / (1 + |p.2|) ^ 20))
        ((volume.restrict (Set.Icc (1 : ℝ) (3 / 2))).prod volume) := by
      have h1 : Integrable (fun _ : ℝ => (2 * B * (u₀ + 1)) ^ 2) (volume.restrict (Set.Icc (1 : ℝ) (3 / 2))) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have h2 : Integrable (fun w : ℝ => (1 : ℝ) / (1 + |w|) ^ 20) volume :=
        (sf4_integral_inv_one_add_abs_pow (m := 20) (by norm_num)).1
      exact h1.mul_prod h2
    refine hdom_prod.mono' hK_meas.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Icc (1 : ℝ) (3 / 2))).prod volume),
        p ∈ Set.Icc (1 : ℝ) (3 / 2) ×ˢ (Set.univ : Set ℝ) := by
      have h1 : ∀ᵐ y ∂(volume.restrict (Set.Icc (1 : ℝ) (3 / 2))), y ∈ Set.Icc (1 : ℝ) (3 / 2) :=
        ae_restrict_mem measurableSet_Icc
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod MeasurableSet.univ)).mpr
        (h1.mono (fun y hy => Filter.Eventually.of_forall (fun w => ⟨hy, trivial⟩)))
    filter_upwards [hae] with p hp
    exact hK_dom p hp
  -- Integrability of `‖S y‖^2` on `[1, 3/2]`
  have hS_meas : Measurable (fun y : ℝ => ‖S y‖ ^ 2) := by
    unfold S
    refine (Measurable.norm (Measurable.tsum (fun n => ?_))).pow_const 2
    exact measurable_const.mul ((sf4F_continuous hΦ hsupp).measurable.comp
      (((measurable_const.div measurable_id).sub measurable_const).div
        (measurable_const.div (measurable_id.pow_const 2))))
  have hS_int : IntegrableOn (fun y : ℝ => ‖S y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) := by
    have hRHS_int : IntegrableOn (fun y : ℝ =>
        3 * (Real.pi * (9 / 4 * C12') ^ 2 * ∫ w : ℝ, K (y, w)) +
        3 * (Real.pi * B * u₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2 +
        3 * (2 * B * X₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) :=
      (((hK_prod_int.integral_prod_left.const_mul _).const_mul _).add
        (integrableOn_const (hs := measure_Icc_lt_top.ne))).add
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    refine hRHS_int.mono' hS_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt_S y hy
  -- Integrability of the `w`-integral on the RHS (with `x ∈ [(2/3) X₀, X₀]`)!
  let Gx : ℝ × ℝ → ℝ := fun p =>
    (1 : ℝ) / (1 + |p.2|) ^ 22 *
      (if p.1 - u₀ * p.2 < 0 then 0 else (sf4CenterSum b α (p.1 - u₀ * p.2) - sf4CenterSum b α p.1) ^ 2)
  have hGx_prod_int : Integrable Gx ((volume.restrict (Set.Icc ((2 / 3 : ℝ) * X₀) X₀)).prod volume) := by
    have hGx_meas : Measurable Gx := by
      have habs_m : Measurable (fun w : ℝ => |w|) := continuous_abs.measurable
      unfold Gx
      refine (measurable_const.div ((measurable_const.add (habs_m.comp measurable_snd)).pow_const 22)).mul ?_
      refine Measurable.ite
        (measurableSet_lt (measurable_fst.sub (measurable_const.mul measurable_snd)) measurable_const)
        measurable_const ?_
      exact (((sf4CenterSum_measurable b α).comp (measurable_fst.sub (measurable_const.mul measurable_snd))).sub
        ((sf4CenterSum_measurable b α).comp measurable_fst)).pow_const 2
    have hdom_prod : Integrable (fun p : ℝ × ℝ => (2 * B * (u₀ + 1)) ^ 2 * (1 / (1 + |p.2|) ^ 20))
        ((volume.restrict (Set.Icc ((2 / 3 : ℝ) * X₀) X₀)).prod volume) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).mul_prod
        (sf4_integral_inv_one_add_abs_pow (m := 20) (by norm_num)).1
    refine hdom_prod.mono' hGx_meas.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Icc ((2 / 3 : ℝ) * X₀) X₀)).prod volume),
        p ∈ Set.Icc ((2 / 3 : ℝ) * X₀) X₀ ×ˢ (Set.univ : Set ℝ) := by
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod MeasurableSet.univ)).mpr
        ((ae_restrict_mem measurableSet_Icc).mono (fun x hx => Filter.Eventually.of_forall (fun w => ⟨hx, trivial⟩)))
    filter_upwards [hae] with p hp
    unfold Gx
    rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    split_ifs with hlt
    · rw [mul_zero]; positivity
    · push Not at hlt
      have hp1_nn : 0 ≤ p.1 := by have := hp.1.1; linarith
      have hsub := sf4CenterSum_sub_abs_le hB0 hb hα hp1_nn hlt
      have hdiff : |(p.1 - u₀ * p.2) - p.1| = u₀ * |p.2| := by
        rw [show (p.1 - u₀ * p.2) - p.1 = -(u₀ * p.2) by ring, abs_neg, abs_mul, abs_of_pos hu₀]
      rw [hdiff] at hsub
      have h1 : 2 * B * (u₀ * |p.2| + 1) ≤ (2 * B * (u₀ + 1)) * (1 + |p.2|) := by nlinarith [abs_nonneg p.2]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hsub.trans h1) 2
      rw [sq_abs, mul_pow] at hsq
      calc (1 : ℝ) / (1 + |p.2|) ^ 22 * (sf4CenterSum b α (p.1 - u₀ * p.2) - sf4CenterSum b α p.1) ^ 2
          ≤ (1 : ℝ) / (1 + |p.2|) ^ 22 * ((2 * B * (u₀ + 1)) ^ 2 * (1 + |p.2|) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (2 * B * (u₀ + 1)) ^ 2 * (1 / (1 + |p.2|) ^ 20) := by
            have hne : (1 : ℝ) + |p.2| ≠ 0 := by positivity
            field_simp [hne]
  have hw_rhs_int : Integrable (fun w : ℝ => (1 : ℝ) / (1 + |w|) ^ 22 *
      ∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀,
        if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2) := by
    refine hGx_prod_int.integral_prod_right.congr (Filter.Eventually.of_forall (fun w => ?_))
    dsimp only [Gx]; rw [integral_const_mul]
  refine ⟨hS_int, hw_rhs_int.integrableOn, ?_⟩
  -- Pull back `y ↦ X₀ / y` for each fixed `w`!
  have hpull_w : ∀ w : ℝ,
      (∫ y in Set.Icc (1 : ℝ) (3 / 2), K (y, w)) ≤
        (9 / (4 * X₀)) * ((1 : ℝ) / (1 + |w|) ^ 22 *
          ∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀,
            if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2) := by
    intro w
    let fw : ℝ → ℝ := fun x =>
      if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2
    have hfw_meas : Measurable fw := by
      unfold fw
      refine Measurable.ite (measurableSet_lt (measurable_id.sub measurable_const) measurable_const)
        measurable_const ?_
      exact (((sf4CenterSum_measurable b α).comp (measurable_id.sub measurable_const)).sub
        (sf4CenterSum_measurable b α)).pow_const 2
    have hfw_nn : ∀ x : ℝ, 0 ≤ fw x := fun x => by unfold fw; split_ifs <;> positivity
    have hfw_bd : ∀ x : ℝ, 0 ≤ x → fw x ≤ (2 * B * (u₀ * |w| + 1)) ^ 2 := by
      intro x hx
      unfold fw; split_ifs with hlt
      · positivity
      · push Not at hlt
        have hsub := sf4CenterSum_sub_abs_le hB0 hb hα hx hlt
        have hdiff : |(x - u₀ * w) - x| = u₀ * |w| := by
          rw [show (x - u₀ * w) - x = -(u₀ * w) by ring, abs_neg, abs_mul, abs_of_pos hu₀]
        rw [hdiff] at hsub
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
        rwa [sq_abs] at hsq
    have hfw_int_x : IntegrableOn fw (Set.Icc ((2 / 3 : ℝ) * X₀) X₀) := by
      refine (integrableOn_const (C := (2 * B * (u₀ * |w| + 1)) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
        hfw_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hfw_nn x)]
      exact hfw_bd x (by linarith [hx.1])
    have himg : (fun y : ℝ => X₀ / y) '' Set.Icc (1 : ℝ) (3 / 2) = Set.Icc ((2 / 3 : ℝ) * X₀) X₀ := by
      ext x; simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨y, ⟨hy1, hy32⟩, rfl⟩
        exact ⟨by rw [le_div_iff₀ (by linarith)]; nlinarith, div_le_self hX₀pos.le hy1⟩
      · rintro ⟨hxlo, hxhi⟩
        have hx0 : 0 < x := by linarith
        refine ⟨X₀ / x, ⟨(one_le_div hx0).mpr hxhi, (div_le_iff₀ hx0).mpr (by linarith)⟩, ?_⟩
        field_simp [hx0.ne']
    have hinj : Set.InjOn (fun y : ℝ => X₀ / y) (Set.Icc (1 : ℝ) (3 / 2)) := by
      intro y₁ hy₁ y₂ hy₂ heq
      have hy₁0 : y₁ ≠ 0 := by linarith [hy₁.1]
      have hy₂0 : y₂ ≠ 0 := by linarith [hy₂.1]
      field_simp [hy₁0, hy₂0] at heq
      exact heq.symm
    have hderiv : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
        HasDerivWithinAt (fun y : ℝ => X₀ / y) (-X₀ / y ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) y := by
      intro y hy
      have hy0 : y ≠ 0 := by linarith [hy.1]
      have hd1 := ((hasDerivAt_id y).inv hy0).const_mul X₀
      have heq : (fun y : ℝ => X₀ / y) = fun y => X₀ * y⁻¹ := by ext t; rw [div_eq_mul_inv]
      rw [heq]; refine (hd1.hasDerivWithinAt).congr_deriv (by dsimp only [id]; ring)
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hderiv hinj fw
    rw [himg] at hch
    have hjac_int : IntegrableOn (fun y => |-X₀ / y ^ 2| • fw (X₀ / y)) (Set.Icc (1 : ℝ) (3 / 2)) :=
      (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul (g := fw)
        measurableSet_Icc hderiv hinj).mp (by rwa [himg])
    have hcomp_int : IntegrableOn (fun y => fw (X₀ / y)) (Set.Icc (1 : ℝ) (3 / 2)) := by
      refine (integrableOn_const (C := (2 * B * (u₀ * |w| + 1)) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
        (hfw_meas.comp (measurable_const.div measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (hfw_nn _)]
      exact hfw_bd _ (div_nonneg hX₀pos.le (by linarith [hy.1]))
    have hpt_j : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
        fw (X₀ / y) ≤ (9 / (4 * X₀)) * (|-X₀ / y ^ 2| • fw (X₀ / y)) := by
      intro y hy
      have hy0 : 0 < y := by linarith [hy.1]
      have hy2 : y ^ 2 ≤ 9 / 4 := by nlinarith [hy.1, hy.2]
      rw [smul_eq_mul, abs_div, abs_neg, abs_of_pos hX₀pos, abs_of_pos (sq_pos_of_pos hy0)]
      have h1 : (1 : ℝ) ≤ (9 / (4 * X₀)) * (X₀ / y ^ 2) := by
        have : (9 / (4 * X₀)) * (X₀ / y ^ 2) = (9 / 4) / y ^ 2 := by field_simp [hX₀pos.ne', hy0.ne']
        rw [this, one_le_div (sq_pos_of_pos hy0)]; exact hy2
      calc fw (X₀ / y) = 1 * fw (X₀ / y) := (one_mul _).symm
        _ ≤ ((9 / (4 * X₀)) * (X₀ / y ^ 2)) * fw (X₀ / y) := mul_le_mul_of_nonneg_right h1 (hfw_nn _)
        _ = (9 / (4 * X₀)) * (X₀ / y ^ 2 * fw (X₀ / y)) := by ring
    have hfy_le : (∫ y in Set.Icc (1 : ℝ) (3 / 2), fw (X₀ / y)) ≤
        (9 / (4 * X₀)) * ∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀, fw x := by
      calc (∫ y in Set.Icc (1 : ℝ) (3 / 2), fw (X₀ / y))
          ≤ ∫ y in Set.Icc (1 : ℝ) (3 / 2), (9 / (4 * X₀)) * (|-X₀ / y ^ 2| • fw (X₀ / y)) :=
            MeasureTheory.setIntegral_mono_on hcomp_int (hjac_int.const_mul _) measurableSet_Icc hpt_j
        _ = (9 / (4 * X₀)) * ∫ y in Set.Icc (1 : ℝ) (3 / 2), |-X₀ / y ^ 2| • fw (X₀ / y) := integral_const_mul _ _
        _ = (9 / (4 * X₀)) * ∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀, fw x := by rw [hch]
    have hKeq : (∫ y in Set.Icc (1 : ℝ) (3 / 2), K (y, w)) =
        (1 : ℝ) / (1 + |w|) ^ 22 * ∫ y in Set.Icc (1 : ℝ) (3 / 2), fw (X₀ / y) := by
      dsimp only [K, fw]; rw [integral_const_mul]
    rw [hKeq]
    calc (1 : ℝ) / (1 + |w|) ^ 22 * ∫ y in Set.Icc (1 : ℝ) (3 / 2), fw (X₀ / y)
        ≤ (1 : ℝ) / (1 + |w|) ^ 22 * ((9 / (4 * X₀)) * ∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀, fw x) :=
          mul_le_mul_of_nonneg_left hfy_le (by positivity)
      _ = (9 / (4 * X₀)) * ((1 : ℝ) / (1 + |w|) ^ 22 * ∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀, fw x) := by ring
  -- Swap `∫_y ∫_w K(y, w)` via `integral_integral_swap`!
  have hswap : (∫ y in Set.Icc (1 : ℝ) (3 / 2), ∫ w : ℝ, K (y, w)) ≤
      (9 / (4 * X₀)) * ∫ w : ℝ, (1 : ℝ) / (1 + |w|) ^ 22 *
        ∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀,
          if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2 := by
    rw [MeasureTheory.integral_integral_swap hK_prod_int]
    calc (∫ w : ℝ, ∫ y in Set.Icc (1 : ℝ) (3 / 2), K (y, w))
        ≤ ∫ w : ℝ, (9 / (4 * X₀)) * ((1 : ℝ) / (1 + |w|) ^ 22 *
            ∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀,
              if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2) :=
          integral_mono hK_prod_int.integral_prod_right (hw_rhs_int.const_mul _) hpull_w
      _ = (9 / (4 * X₀)) * _ := integral_const_mul _ _
  -- Finish integrating `hpt_S` over `y ∈ [1, 3/2]`!
  have hvol : (MeasureTheory.volume (Set.Icc (1 : ℝ) (3 / 2))).toReal = 1 / 2 := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
  have hpow32 : ((3 / 2 : ℝ) ^ 12) ^ 2 ≤ 20000 := by norm_num
  have hI1_int : IntegrableOn (fun y => 3 * (Real.pi * (9 / 4 * C12') ^ 2 * ∫ w : ℝ, K (y, w)))
      (Set.Icc (1 : ℝ) (3 / 2)) :=
    (hK_prod_int.integral_prod_left.const_mul _).const_mul _
  have hI2_int : IntegrableOn (fun _ : ℝ => 3 * (Real.pi * B * u₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2)
      (Set.Icc (1 : ℝ) (3 / 2)) := integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hI3_int : IntegrableOn (fun _ : ℝ => 3 * (2 * B * X₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2)
      (Set.Icc (1 : ℝ) (3 / 2)) := integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hI12_int : IntegrableOn (fun y =>
      3 * (Real.pi * (9 / 4 * C12') ^ 2 * ∫ w : ℝ, K (y, w)) +
      3 * (Real.pi * B * u₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) :=
    hI1_int.add hI2_int
  have hI123_int : IntegrableOn (fun y =>
      3 * (Real.pi * (9 / 4 * C12') ^ 2 * ∫ w : ℝ, K (y, w)) +
      3 * (Real.pi * B * u₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2 +
      3 * (2 * B * X₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) :=
    hI12_int.add hI3_int
  set IW : ℝ := ∫ w : ℝ, (1 : ℝ) / (1 + |w|) ^ 22 *
    ∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀,
      if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2
  calc (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖S y‖ ^ 2)
      ≤ ∫ y in Set.Icc (1 : ℝ) (3 / 2),
          (3 * (Real.pi * (9 / 4 * C12') ^ 2 * ∫ w : ℝ, K (y, w)) +
           3 * (Real.pi * B * u₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2 +
           3 * (2 * B * X₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2) :=
        MeasureTheory.setIntegral_mono_on hS_int hI123_int measurableSet_Icc hpt_S
    _ = 3 * (Real.pi * (9 / 4 * C12') ^ 2 * ∫ y in Set.Icc (1 : ℝ) (3 / 2), ∫ w : ℝ, K (y, w)) +
          (1 / 2 : ℝ) * (3 * (Real.pi * B * u₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2) +
          (1 / 2 : ℝ) * (3 * (2 * B * X₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2) := by
        rw [MeasureTheory.integral_add hI12_int hI3_int,
          MeasureTheory.integral_add hI1_int hI2_int,
          integral_const_mul, integral_const_mul,
          MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const,
          smul_eq_mul, smul_eq_mul, Measure.real, hvol]
    _ ≤ 1000000 * (C14 ^ 2 + C12' ^ 2) * ((1 / X₀) * IW + B ^ 2 * (X₀ + u₀) ^ 2 * (u₀ / X₀) ^ 24) := by
        have hWnn : 0 ≤ (1 / X₀) * IW :=
          mul_nonneg (by positivity) (integral_nonneg (fun w => mul_nonneg (by positivity)
            (setIntegral_nonneg measurableSet_Icc (fun _ _ => by split_ifs <;> positivity))))
        have hpart1 : 3 * (Real.pi * (9 / 4 * C12') ^ 2 * ∫ y in Set.Icc (1 : ℝ) (3 / 2), ∫ w : ℝ, K (y, w)) ≤
            1000000 * (C14 ^ 2 + C12' ^ 2) * ((1 / X₀) * IW) := by
          have hm := mul_le_mul_of_nonneg_left hswap (show 0 ≤ 3 * (Real.pi * (9 / 4 * C12') ^ 2) by positivity)
          have hcoef : 3 * (Real.pi * (9 / 4 * C12') ^ 2 * (9 / 4 : ℝ)) ≤ 1000000 * (C14 ^ 2 + C12' ^ 2) := by
            nlinarith only [sq_nonneg C14, sq_nonneg C12', hpi4, Real.pi_pos]
          calc 3 * (Real.pi * (9 / 4 * C12') ^ 2 * ∫ y in Set.Icc (1 : ℝ) (3 / 2), ∫ w : ℝ, K (y, w))
              ≤ 3 * (Real.pi * (9 / 4 * C12') ^ 2 * (9 / 4 : ℝ)) * ((1 / X₀) * IW) := by
                have h1 : 3 * (Real.pi * (9 / 4 * C12') ^ 2) * ((9 / (4 * X₀)) * IW) =
                    3 * (Real.pi * (9 / 4 * C12') ^ 2 * (9 / 4 : ℝ)) * ((1 / X₀) * IW) := by ring
                linarith only [hm, h1]
            _ ≤ 1000000 * (C14 ^ 2 + C12' ^ 2) * ((1 / X₀) * IW) := mul_le_mul_of_nonneg_right hcoef hWnn
        have hpart23 : (1 / 2 : ℝ) * (3 * (Real.pi * B * u₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2) +
            (1 / 2 : ℝ) * (3 * (2 * B * X₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2) ≤
            1000000 * (C14 ^ 2 + C12' ^ 2) * (B ^ 2 * (X₀ + u₀) ^ 2 * (u₀ / X₀) ^ 24) := by
          have h1 : (Real.pi * B * u₀ * C14) ^ 2 + (2 * B * X₀ * C14) ^ 2 ≤ 16 * C14 ^ 2 * B ^ 2 * (X₀ + u₀) ^ 2 := by
            have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith only [hpi4, Real.pi_pos]
            have hsq : u₀ ^ 2 + X₀ ^ 2 ≤ (X₀ + u₀) ^ 2 := by nlinarith only [hX₀pos, hu₀]
            have h1a : (Real.pi * B * u₀ * C14) ^ 2 ≤ 16 * C14 ^ 2 * B ^ 2 * u₀ ^ 2 := by
              have hL : (Real.pi * B * u₀ * C14) ^ 2 = Real.pi ^ 2 * (C14 ^ 2 * B ^ 2 * u₀ ^ 2) := by ring
              have hR : 16 * C14 ^ 2 * B ^ 2 * u₀ ^ 2 = 16 * (C14 ^ 2 * B ^ 2 * u₀ ^ 2) := by ring
              rw [hL, hR]; exact mul_le_mul_of_nonneg_right hpi2 (by positivity)
            have h1b : (2 * B * X₀ * C14) ^ 2 ≤ 16 * C14 ^ 2 * B ^ 2 * X₀ ^ 2 := by
              have hL : (2 * B * X₀ * C14) ^ 2 = 4 * (C14 ^ 2 * B ^ 2 * X₀ ^ 2) := by ring
              have hR : 16 * C14 ^ 2 * B ^ 2 * X₀ ^ 2 = 16 * (C14 ^ 2 * B ^ 2 * X₀ ^ 2) := by ring
              rw [hL, hR]; exact mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 16) (by positivity)
            have h1c : 16 * C14 ^ 2 * B ^ 2 * u₀ ^ 2 + 16 * C14 ^ 2 * B ^ 2 * X₀ ^ 2 ≤
                16 * C14 ^ 2 * B ^ 2 * (X₀ + u₀) ^ 2 := by
              have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 16 * C14 ^ 2 * B ^ 2 by positivity)
              linarith only [this, show 16 * C14 ^ 2 * B ^ 2 * (u₀ ^ 2 + X₀ ^ 2) =
                16 * C14 ^ 2 * B ^ 2 * u₀ ^ 2 + 16 * C14 ^ 2 * B ^ 2 * X₀ ^ 2 by ring]
            linarith only [h1a, h1b, h1c]
          have h2 : (((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2 = ((3 / 2 : ℝ) ^ 12) ^ 2 * (u₀ / X₀) ^ 24 := by
            rw [mul_div_assoc, mul_pow, mul_pow, ← pow_mul (u₀ / X₀)]
          have h3 : (1 / 2 : ℝ) * (3 * (Real.pi * B * u₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2) +
              (1 / 2 : ℝ) * (3 * (2 * B * X₀ * C14 * ((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2) =
              (3 / 2 : ℝ) * ((Real.pi * B * u₀ * C14) ^ 2 + (2 * B * X₀ * C14) ^ 2) *
                (((3 / 2 : ℝ) * u₀ / X₀) ^ 12) ^ 2 := by ring
          rw [h3, h2]
          have hnn : 0 ≤ B ^ 2 * (X₀ + u₀) ^ 2 * (u₀ / X₀) ^ 24 := by positivity
          have hc_le : 480000 * C14 ^ 2 ≤ 1000000 * (C14 ^ 2 + C12' ^ 2) := by
            nlinarith only [sq_nonneg C14, sq_nonneg C12']
          calc (3 / 2 : ℝ) * ((Real.pi * B * u₀ * C14) ^ 2 + (2 * B * X₀ * C14) ^ 2) *
                (((3 / 2 : ℝ) ^ 12) ^ 2 * (u₀ / X₀) ^ 24)
              ≤ (3 / 2 : ℝ) * (16 * C14 ^ 2 * B ^ 2 * (X₀ + u₀) ^ 2) * (20000 * (u₀ / X₀) ^ 24) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num))
                  (mul_le_mul_of_nonneg_right hpow32 (by positivity)) (by positivity) (by positivity)
            _ = (480000 * C14 ^ 2) * (B ^ 2 * (X₀ + u₀) ^ 2 * (u₀ / X₀) ^ 24) := by ring
            _ ≤ 1000000 * (C14 ^ 2 + C12' ^ 2) * (B ^ 2 * (X₀ + u₀) ^ 2 * (u₀ / X₀) ^ 24) :=
                mul_le_mul_of_nonneg_right hc_le hnn
        linarith only [hpart1, hpart23, show 1000000 * (C14 ^ 2 + C12' ^ 2) * ((1 / X₀) * IW + B ^ 2 * (X₀ + u₀) ^ 2 * (u₀ / X₀) ^ 24) =
          1000000 * (C14 ^ 2 + C12' ^ 2) * ((1 / X₀) * IW) +
          1000000 * (C14 ^ 2 + C12' ^ 2) * (B ^ 2 * (X₀ + u₀) ^ 2 * (u₀ / X₀) ^ 24) by ring]

end
end Conjectures.TriangleLogSaving.SF4V2
