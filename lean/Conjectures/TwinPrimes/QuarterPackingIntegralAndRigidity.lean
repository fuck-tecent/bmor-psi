import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace QuarterPackingProof

open MeasureTheory Set

/-! ### Part A: Kernel functions H, h, v, w, bounds, and symmetry -/

private noncomputable def geomBound (j : ℕ) : ℝ :=
  4 / (49 : ℝ) ^ (j + 1)

private noncomputable def kernelTerm (j : ℕ) (s : ℝ) : ℝ :=
  (4 * (2 * (j : ℝ) + 1)) / ((49 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 3)) * s ^ (2 * j)

private noncomputable def kernelH (s : ℝ) : ℝ :=
  ∑' j : ℕ, kernelTerm j s

private noncomputable def kernelh (x : ℝ) : ℝ :=
  kernelH (2 * x - 1)

private noncomputable def kernelv (x : ℝ) : ℝ :=
  x * kernelh x + 2 * ∫ y in (1 - x)..(1 : ℝ), kernelh y

private noncomputable def kernelg (x : ℝ) : ℝ :=
  1 / (4 - x)

private noncomputable def kernelw (x : ℝ) : ℝ :=
  kernelg x - kernelv x

private lemma hasSum_geomBound : HasSum geomBound ((1 : ℝ) / 12) := by
  have h0 : HasSum (fun j : ℕ => ((1 : ℝ) / 49) ^ j) (1 - (1 : ℝ) / 49)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h1 := h0.mul_left ((4 : ℝ) / 49)
  have hfun : (fun j : ℕ => ((4 : ℝ) / 49) * ((1 : ℝ) / 49) ^ j) = geomBound := by
    funext j
    simp only [geomBound, one_div, inv_pow, pow_succ']
    ring
  have hval : ((4 : ℝ) / 49) * (1 - (1 : ℝ) / 49)⁻¹ = (1 : ℝ) / 12 := by norm_num
  rw [hfun, hval] at h1
  exact h1

private lemma summable_geomBound : Summable geomBound :=
  hasSum_geomBound.summable

private lemma tsum_geomBound : (∑' j : ℕ, geomBound j) = (1 : ℝ) / 12 :=
  hasSum_geomBound.tsum_eq

private lemma kernelTerm_nonneg (j : ℕ) (s : ℝ) : 0 ≤ kernelTerm j s := by
  unfold kernelTerm
  have hs : 0 ≤ s ^ (2 * j) := by
    rw [pow_mul]
    positivity
  have h1 : 0 ≤ (4 * (2 * (j : ℝ) + 1)) / ((49 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 3)) := by
    positivity
  exact mul_nonneg h1 hs

private lemma sq_pow_le_one {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (j : ℕ) :
    s ^ (2 * j) ≤ 1 := by
  rw [pow_mul]
  have hs2 : s ^ 2 ≤ 1 := by
    nlinarith [hs.1, hs.2]
  exact pow_le_one₀ (sq_nonneg s) hs2

private lemma kernelTerm_le_geomBound {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (j : ℕ) :
    kernelTerm j s ≤ geomBound j := by
  unfold kernelTerm geomBound
  have hpow : s ^ (2 * j) ≤ 1 := sq_pow_le_one hs j
  have hcoef_nonneg : 0 ≤ (4 * (2 * (j : ℝ) + 1)) / ((49 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 3)) := by
    positivity
  have h1 :
      (4 * (2 * (j : ℝ) + 1)) / ((49 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 3)) * s ^ (2 * j) ≤
      (4 * (2 * (j : ℝ) + 1)) / ((49 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 3)) := by
    nlinarith
  have h2 :
      (4 * (2 * (j : ℝ) + 1)) / ((49 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 3)) ≤
      4 / (49 : ℝ) ^ (j + 1) := by
    have hden1 : (0 : ℝ) < (49 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 3) := by positivity
    have hden2 : (0 : ℝ) < (49 : ℝ) ^ (j + 1) := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith [hden2]
  exact h1.trans h2

private lemma norm_kernelTerm_le_geomBound {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (j : ℕ) :
    ‖kernelTerm j s‖ ≤ geomBound j := by
  rw [Real.norm_of_nonneg (kernelTerm_nonneg j s)]
  exact kernelTerm_le_geomBound hs j

private lemma summable_kernelTerm {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    Summable (fun j : ℕ => kernelTerm j s) :=
  Summable.of_nonneg_of_le (fun j => kernelTerm_nonneg j s)
    (fun j => kernelTerm_le_geomBound hs j) summable_geomBound

private lemma continuousOn_kernelH : ContinuousOn kernelH (Icc (-1 : ℝ) 1) := by
  refine continuousOn_tsum (u := geomBound) ?_ summable_geomBound ?_
  · intro j
    unfold kernelTerm
    fun_prop
  · intro j s hs
    exact norm_kernelTerm_le_geomBound hs j

private lemma continuousOn_kernelh : ContinuousOn kernelh (Icc (0 : ℝ) 1) := by
  refine continuousOn_kernelH.comp (by fun_prop) ?_
  intro x hx
  constructor <;> linarith [hx.1, hx.2]

private lemma intervalIntegrable_kernelh {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : IntervalIntegrable kernelh volume a b := by
  refine (continuousOn_kernelh.mono ?_).intervalIntegrable
  exact uIcc_subset_Icc ha hb

private lemma kernelH_neg (s : ℝ) : kernelH (-s) = kernelH s := by
  unfold kernelH
  congr 1
  funext j
  unfold kernelTerm
  rw [pow_mul, pow_mul, neg_sq]

private lemma kernelh_one_sub (x : ℝ) : kernelh (1 - x) = kernelh x := by
  unfold kernelh
  have h : 2 * (1 - x) - 1 = -(2 * x - 1) := by ring
  rw [h, kernelH_neg]

private lemma kernelH_ge {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    (4 : ℝ) / 147 ≤ kernelH s := by
  unfold kernelH
  have hle := (summable_kernelTerm hs).le_tsum 0 (fun j _ => kernelTerm_nonneg j s)
  have h0 : kernelTerm 0 s = (4 : ℝ) / 147 := by
    unfold kernelTerm
    norm_num
  linarith

private lemma kernelH_le {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    kernelH s ≤ (1 : ℝ) / 12 := by
  calc
    kernelH s ≤ ∑' j : ℕ, geomBound j :=
      (summable_kernelTerm hs).tsum_le_tsum (fun j => kernelTerm_le_geomBound hs j)
        summable_geomBound
    _ = (1 : ℝ) / 12 := tsum_geomBound

private lemma kernelh_ge {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (4 : ℝ) / 147 ≤ kernelh x := by
  apply kernelH_ge
  constructor <;> linarith [hx.1, hx.2]

private lemma kernelh_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kernelh x ≤ (1 : ℝ) / 12 := by
  apply kernelH_le
  constructor <;> linarith [hx.1, hx.2]

private lemma kernelv_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kernelv x ≤ x / 4 := by
  unfold kernelv
  have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 : x * kernelh x ≤ x * ((1 : ℝ) / 12) :=
    mul_le_mul_of_nonneg_left (kernelh_le hx) hx.1
  have hint :
      ∫ y in (1 - x)..(1 : ℝ), kernelh y ≤ ∫ _y in (1 - x)..(1 : ℝ), ((1 : ℝ) / 12) := by
    refine intervalIntegral.integral_mono_on (by linarith [hx.1])
      (intervalIntegrable_kernelh h1x ⟨by norm_num, by norm_num⟩)
      intervalIntegrable_const ?_
    intro y hy
    exact kernelh_le ⟨by linarith [hy.1, hx.2], hy.2⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  linarith

private lemma kernelw_ge {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (1 : ℝ) / 16 ≤ kernelw x := by
  unfold kernelw kernelg
  have hv := kernelv_le hx
  have hpos : (0 : ℝ) < 4 - x := by linarith [hx.2]
  have halg : (1 : ℝ) / 16 ≤ 1 / (4 - x) - x / 4 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hpos]
    nlinarith [hx.1, hx.2]
  linarith

private lemma continuousOn_kernelv : ContinuousOn kernelv (Icc (0 : ℝ) 1) := by
  have hintIcc : IntegrableOn kernelh (uIcc (0 : ℝ) 1) volume := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact continuousOn_kernelh.integrableOn_Icc
  have hprim : ContinuousOn (fun t : ℝ => ∫ y in (0 : ℝ)..t, kernelh y) (Icc (0 : ℝ) 1) := by
    rw [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact intervalIntegral.continuousOn_primitive_interval hintIcc
  have hcomp : ContinuousOn (fun x : ℝ => ∫ y in (0 : ℝ)..(1 - x), kernelh y) (Icc (0 : ℝ) 1) := by
    refine hprim.comp (by fun_prop) ?_
    intro x hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hrew : ContinuousOn (fun x : ℝ =>
      x * kernelh x + 2 * ((∫ y in (0 : ℝ)..(1 : ℝ), kernelh y) -
        ∫ y in (0 : ℝ)..(1 - x), kernelh y)) (Icc (0 : ℝ) 1) := by
    refine (continuousOn_id.mul continuousOn_kernelh).add ?_
    exact continuousOn_const.mul (continuousOn_const.sub hcomp)
  refine hrew.congr ?_
  intro x hx
  unfold kernelv
  have h01 : IntervalIntegrable kernelh volume (0 : ℝ) (1 - x) :=
    intervalIntegrable_kernelh ⟨by norm_num, by norm_num⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h11 : IntervalIntegrable kernelh volume (1 - x) (1 : ℝ) :=
    intervalIntegrable_kernelh ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by norm_num, by norm_num⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h01 h11
  linarith

private lemma continuousOn_kernelg : ContinuousOn kernelg (Icc (0 : ℝ) 1) := by
  have h1 : ContinuousOn (fun x : ℝ => (1 : ℝ)) (Icc (0 : ℝ) 1) := continuousOn_const
  have h2 : ContinuousOn (fun x : ℝ => (4 : ℝ) - x) (Icc (0 : ℝ) 1) :=
    continuousOn_const.sub continuousOn_id
  have hdiv : ContinuousOn (fun x : ℝ => (1 : ℝ) / ((4 : ℝ) - x)) (Icc (0 : ℝ) 1) :=
    h1.div h2 (fun x hx => by linarith [hx.2])
  exact hdiv

private lemma continuousOn_kernelw : ContinuousOn kernelw (Icc (0 : ℝ) 1) :=
  continuousOn_kernelg.sub continuousOn_kernelv

private lemma hasSum_integral_kernelH {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    HasSum
      (fun j : ℕ => (4 : ℝ) / ((49 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 3)) * s ^ (2 * j + 1))
      (∫ t in (0 : ℝ)..s, kernelH t) := by
  have hsub : uIoc (0 : ℝ) s ⊆ Icc (-1 : ℝ) 1 := by
    intro t ht
    have h1 := uIoc_subset_uIcc ht
    have h2 : uIcc (0 : ℝ) s ⊆ Icc (-1 : ℝ) 1 :=
      uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hs
    exact h2 h1
  have hdom :
      HasSum (fun j : ℕ => ∫ t in (0 : ℝ)..s, kernelTerm j t)
        (∫ t in (0 : ℝ)..s, kernelH t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun j _ => geomBound j) ?_ ?_ ?_ ?_ ?_
    · intro j
      have hc : Continuous (fun t : ℝ => kernelTerm j t) := by
        unfold kernelTerm
        fun_prop
      exact hc.aestronglyMeasurable
    · intro j
      filter_upwards with t ht
      exact norm_kernelTerm_le_geomBound (hsub ht) j
    · filter_upwards with _ _
      exact summable_geomBound
    · exact intervalIntegrable_const
    · filter_upwards with t ht
      exact (summable_kernelTerm (hsub ht)).hasSum
  have heq :
      (fun j : ℕ => ∫ t in (0 : ℝ)..s, kernelTerm j t) =
      (fun j : ℕ => (4 : ℝ) / ((49 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 3)) * s ^ (2 * j + 1)) := by
    funext j
    unfold kernelTerm
    have hpow : ∫ t in (0 : ℝ)..s, t ^ (2 * j) = s ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) s,
          HasDerivAt (fun x : ℝ => x ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) (t ^ (2 * j)) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => x ^ (2 * j + 1))
            (((2 * j + 1 : ℕ) : ℝ) * t ^ (2 * j)) t :=
          hasDerivAt_pow (2 * j + 1) t
        have h2 := h1.div_const (2 * (j : ℝ) + 1)
        have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
        convert h2 using 1
        push_cast
        field_simp
      have hint : IntervalIntegrable (fun t : ℝ => t ^ (2 * j)) volume (0 : ℝ) s :=
        (continuous_pow (2 * j)).intervalIntegrable (0 : ℝ) s
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      have h0pow : (0 : ℝ) ^ (2 * j + 1) = 0 := zero_pow (Nat.succ_ne_zero _)
      simp [h0pow]
    rw [intervalIntegral.integral_const_mul, hpow]
    have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [heq] at hdom
  exact hdom

private lemma kernelH_identity {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    s * kernelH s + 2 * ∫ t in (0 : ℝ)..s, kernelH t = 4 * s / (49 - s ^ 2) := by
  have h1 : HasSum (fun j : ℕ => s * kernelTerm j s) (s * kernelH s) :=
    (summable_kernelTerm hs).hasSum.mul_left s
  have h2 :
      HasSum
        (fun j : ℕ =>
          2 * ((4 : ℝ) / ((49 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 3)) * s ^ (2 * j + 1)))
        (2 * ∫ t in (0 : ℝ)..s, kernelH t) :=
    (hasSum_integral_kernelH hs).mul_left 2
  have hsum := h1.add h2
  have hr_nonneg : (0 : ℝ) ≤ s ^ 2 / 49 := by positivity
  have hr_lt : s ^ 2 / 49 < 1 := by
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    linarith
  have hgeom : HasSum (fun j : ℕ => (4 * s / 49) * (s ^ 2 / 49) ^ j)
      ((4 * s / 49) * (1 - s ^ 2 / 49)⁻¹) :=
    (hasSum_geometric_of_lt_one hr_nonneg hr_lt).mul_left (4 * s / 49)
  have hfun :
      (fun j : ℕ =>
        s * kernelTerm j s +
        2 * ((4 : ℝ) / ((49 : ℝ) ^ (j + 1) * (2 * (j : ℝ) + 3)) * s ^ (2 * j + 1))) =
      (fun j : ℕ => (4 * s / 49) * (s ^ 2 / 49) ^ j) := by
    funext j
    unfold kernelTerm
    have hden1 : (49 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    have hden2 : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
    rw [div_pow, pow_succ', pow_succ', pow_mul]
    field_simp
    ring
  have hval : (4 * s / 49) * (1 - s ^ 2 / 49)⁻¹ = 4 * s / (49 - s ^ 2) := by
    have hne : (49 : ℝ) - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    field_simp
  rw [hfun] at hsum
  rw [hval] at hgeom
  exact hsum.unique hgeom

private lemma kernelw_one_sub {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kernelw (1 - x) = kernelw x := by
  set s : ℝ := 2 * x - 1
  have hs : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hsub_int :
      (∫ y in (1 - x)..(1 : ℝ), kernelh y) - (∫ y in x..(1 : ℝ), kernelh y) =
      ∫ y in (1 - x)..x, kernelh y := by
    have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_kernelh h1x hx)
      (intervalIntegrable_kernelh hx h1mem)
    linarith
  have hchg :
      2 * ∫ y in (1 - x)..x, kernelh y = ∫ t in (-s)..s, kernelH t := by
    unfold kernelh
    have hmul :
        ∫ y in (1 - x)..x, kernelH (2 * y - 1) =
        ((2 : ℝ)⁻¹) * ∫ u in (2 * (1 - x))..(2 * x), kernelH (u - 1) := by
      have h := intervalIntegral.integral_comp_mul_left (fun u => kernelH (u - 1))
        (a := 1 - x) (b := x) (by norm_num : (2 : ℝ) ≠ 0)
      simp only [smul_eq_mul] at h
      exact h
    have hshift :
        ∫ u in (2 * (1 - x))..(2 * x), kernelH (u - 1) =
        ∫ t in (2 * (1 - x) - 1)..(2 * x - 1), kernelH t :=
      intervalIntegral.integral_comp_sub_right kernelH 1
    have hlow : 2 * (1 - x) - 1 = -s := by simp [s]; ring
    have hhigh : 2 * x - 1 = s := rfl
    rw [hmul, hshift, hlow, hhigh]
    ring
  have heven :
      ∫ t in (-s)..s, kernelH t = 2 * ∫ t in (0 : ℝ)..s, kernelH t := by
    have hInt1 : IntervalIntegrable kernelH volume (-s) 0 := by
      refine (continuousOn_kernelH.mono ?_).intervalIntegrable
      exact uIcc_subset_Icc ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by norm_num, by norm_num⟩
    have hInt2 : IntervalIntegrable kernelH volume 0 s := by
      refine (continuousOn_kernelH.mono ?_).intervalIntegrable
      exact uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hs
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
    have hneg : ∫ t in (-s)..(0 : ℝ), kernelH t = ∫ t in (0 : ℝ)..s, kernelH t := by
      have hc : (fun t : ℝ => kernelH t) = (fun t : ℝ => kernelH (-t)) := by
        funext t
        exact (kernelH_neg t).symm
      conv_lhs => rw [hc]
      rw [intervalIntegral.integral_comp_neg]
      simp
    linarith
  have hv_diff : kernelv x - kernelv (1 - x) = 4 * s / (49 - s ^ 2) := by
    have hterm : x * kernelh x - (1 - x) * kernelh (1 - x) = s * kernelH s := by
      rw [kernelh_one_sub]
      unfold kernelh
      simp [s]
      ring
    have hv_eq :
        kernelv x - kernelv (1 - x) =
        (x * kernelh x - (1 - x) * kernelh (1 - x)) +
        2 * ((∫ y in (1 - x)..(1 : ℝ), kernelh y) - (∫ y in x..(1 : ℝ), kernelh y)) := by
      unfold kernelv
      have h11 : 1 - (1 - x) = x := by ring
      rw [h11]
      ring
    rw [hv_eq, hterm, hsub_int, hchg, heven, kernelH_identity hs]
  have hg_diff : kernelg x - kernelg (1 - x) = 4 * s / (49 - s ^ 2) := by
    unfold kernelg
    have hne1 : (4 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have hne2 : (4 : ℝ) - (1 - x) ≠ 0 := by linarith [hx.1]
    have hne3 : (49 : ℝ) - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    rw [div_sub_div _ _ hne1 hne2, div_eq_div_iff (mul_ne_zero hne1 hne2) hne3]
    simp only [s]
    ring
  unfold kernelw
  linarith

/-! ### Part B: Baseline integral, change of variables, Fubini identity, and upper bound -/

private lemma baseline_integral :
    ∫ x in (0 : ℝ)..(1 / 4 : ℝ), x / (1 - x) = Real.log ((4 : ℝ) / 3) - 1 / 4 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) (1 / 4 : ℝ),
      HasDerivAt (fun t : ℝ => -Real.log (1 - t) - t) (x / (1 - x)) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hx
    have hne : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) x := by
      have h := (hasDerivAt_id x).const_sub (1 : ℝ)
      simpa using h
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((-1) / (1 - x)) x :=
      h1.log hne
    have h3 : HasDerivAt (fun t : ℝ => -Real.log (1 - t) - t) (-((-1) / (1 - x)) - 1) x :=
      h2.neg.sub (hasDerivAt_id x)
    convert h3 using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun x : ℝ => x / (1 - x)) volume (0 : ℝ) (1 / 4 : ℝ) := by
    have hc : ContinuousOn (fun x : ℝ => x / (1 - x)) (uIcc (0 : ℝ) (1 / 4 : ℝ)) := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have hnum : ContinuousOn (fun x : ℝ => x) (Icc (0 : ℝ) (1 / 4)) := by fun_prop
      have hden : ContinuousOn (fun x : ℝ => (1 : ℝ) - x) (Icc (0 : ℝ) (1 / 4)) := by fun_prop
      exact hnum.div hden (fun x hx => by linarith [hx.2])
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hlog : -Real.log ((1 : ℝ) - 1 / 4) = Real.log ((4 : ℝ) / 3) := by
    have hinv : ((1 : ℝ) - 1 / 4)⁻¹ = (4 : ℝ) / 3 := by norm_num
    rw [← Real.log_inv, hinv]
  have hlog0 : Real.log ((1 : ℝ) - 0) = 0 := by norm_num
  rw [hlog, hlog0]
  ring

private lemma integrableOn_of_aestronglyMeasurable_bounded
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α} {φ : α → ℝ}
    (hs : MeasurableSet s) (hμ : μ s ≠ ⊤)
    (hmeas : AEStronglyMeasurable φ (μ.restrict s))
    (hbdd : ∃ M : ℝ, ∀ z ∈ s, ‖φ z‖ ≤ M) :
    IntegrableOn φ s μ := by
  rcases hbdd with ⟨M, hM⟩
  refine (integrableOn_const (C := M) (hs := hμ)).mono' hmeas ?_
  rw [ae_restrict_iff' hs]
  exact Filter.Eventually.of_forall hM

private def triDelta : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ 1 < p.1 + p.2}

private lemma isOpen_triDelta : IsOpen triDelta := by
  have h1 : IsOpen {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | (1 : ℝ) < p.1 + p.2} :=
    isOpen_lt continuous_const (continuous_fst.add continuous_snd)
  have heq :
      triDelta = ({p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1} ∩ {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) 1}) ∩
        {p : ℝ × ℝ | (1 : ℝ) < p.1 + p.2} := by
    ext p
    simp [triDelta, and_assoc]
  rw [heq]
  exact (h1.inter h2).inter h3

private lemma measurableSet_triDelta : MeasurableSet triDelta :=
  isOpen_triDelta.measurableSet

private lemma triDelta_subset_square : triDelta ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  intro p hp
  exact ⟨hp.1, hp.2.1⟩

private lemma volume_triDelta_ne_top : (volume.prod volume) triDelta ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono triDelta_subset_square)
  rw [Measure.prod_prod, Real.volume_Ioo]
  simp

private lemma integral_triDelta_eq_iterated {F : ℝ × ℝ → ℝ}
    (hF : IntegrableOn F triDelta (volume.prod volume)) :
    ∫ p in triDelta, F p ∂(volume.prod volume) =
    ∫ x in Ioo (0 : ℝ) 1, ∫ y in (1 - x)..(1 : ℝ), F (x, y) := by
  have hInt : Integrable (triDelta.indicator F) (volume.prod volume) :=
    (integrable_indicator_iff measurableSet_triDelta).mpr hF
  rw [← integral_indicator measurableSet_triDelta, integral_prod _ hInt]
  rw [← integral_indicator measurableSet_Ioo]
  congr 1
  funext x
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hx, intervalIntegral.integral_of_le (by linarith [hx.1]),
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1
    funext y
    by_cases hy : y ∈ Ioo (1 - x) (1 : ℝ)
    · have hmem : (x, y) ∈ triDelta := ⟨hx, ⟨by linarith [hy.1, hx.2], hy.2⟩, by linarith [hy.1]⟩
      rw [indicator_of_mem hmem, indicator_of_mem hy]
    · have hnot : (x, y) ∉ triDelta := by
        intro hmem
        exact hy ⟨by linarith [hmem.2.2], hmem.2.1.2⟩
      rw [indicator_of_notMem hnot, indicator_of_notMem hy]
  · rw [indicator_of_notMem hx]
    have hzero : (fun y : ℝ => triDelta.indicator F (x, y)) = (fun _ => (0 : ℝ)) := by
      funext y
      have hnot : (x, y) ∉ triDelta := fun hmem => hx hmem.1
      simp [indicator_of_notMem hnot]
    rw [hzero, integral_zero]

private lemma integral_triDelta_eq_iterated_symm {F : ℝ × ℝ → ℝ}
    (hF : IntegrableOn F triDelta (volume.prod volume)) :
    ∫ p in triDelta, F p ∂(volume.prod volume) =
    ∫ y in Ioo (0 : ℝ) 1, ∫ x in (1 - y)..(1 : ℝ), F (x, y) := by
  have hInt : Integrable (triDelta.indicator F) (volume.prod volume) :=
    (integrable_indicator_iff measurableSet_triDelta).mpr hF
  rw [← integral_indicator measurableSet_triDelta, integral_prod_symm _ hInt]
  rw [← integral_indicator measurableSet_Ioo]
  congr 1
  funext y
  by_cases hy : y ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hy, intervalIntegral.integral_of_le (by linarith [hy.1]),
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1
    funext x
    by_cases hx : x ∈ Ioo (1 - y) (1 : ℝ)
    · have hmem : (x, y) ∈ triDelta := ⟨⟨by linarith [hx.1, hy.2], hx.2⟩, hy, by linarith [hx.1]⟩
      rw [indicator_of_mem hmem, indicator_of_mem hx]
    · have hnot : (x, y) ∉ triDelta := by
        intro hmem
        exact hx ⟨by linarith [hmem.2.2], hmem.1.2⟩
      rw [indicator_of_notMem hnot, indicator_of_notMem hx]
  · rw [indicator_of_notMem hy]
    have hzero : (fun x : ℝ => triDelta.indicator F (x, y)) = (fun _ => (0 : ℝ)) := by
      funext x
      have hnot : (x, y) ∉ triDelta := fun hmem => hy hmem.2.1
      simp [indicator_of_notMem hnot]
    rw [hzero, integral_zero]

private lemma b_pair_le {f : ℝ → ℝ}
    (hf_pack : ∀ n : ℕ, n = 6 ∨ n = 8 → ∀ t : Fin n → ℝ,
      (∀ i, t i ∈ Ioc (0 : ℝ) (1 / 4)) → (∑ i, t i) = 1 → (∑ i, f (t i)) ≤ 1)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (f (x / 4) - x / 4) + (f ((1 - x) / 4) - (1 - x) / 4) ≤ 0 := by
  let t : Fin 8 → ℝ := fun i => if i.val < 4 then x / 4 else (1 - x) / 4
  have ht_mem : ∀ i : Fin 8, t i ∈ Ioc (0 : ℝ) (1 / 4) := by
    intro i
    simp only [t]
    split_ifs <;> constructor <;> linarith [hx.1, hx.2]
  have ht_sum : (∑ i : Fin 8, t i) = 1 := by
    rw [Fin.sum_univ_eight]
    simp [t]
    ring
  have hle := hf_pack 8 (Or.inr rfl) t ht_mem ht_sum
  rw [Fin.sum_univ_eight] at hle
  simp only [t, Fin.val_zero, Fin.val_one, Fin.val_two] at hle
  norm_num at hle
  linarith

private lemma b_triple_le {f : ℝ → ℝ}
    (hf_pack : ∀ n : ℕ, n = 6 ∨ n = 8 → ∀ t : Fin n → ℝ,
      (∀ i, t i ∈ Ioc (0 : ℝ) (1 / 4)) → (∑ i, t i) = 1 → (∑ i, f (t i)) ≤ 1)
    {x y : ℝ} (hp : (x, y) ∈ triDelta) :
    (f (x / 4) - x / 4) + (f (y / 4) - y / 4) + (f ((2 - x - y) / 4) - (2 - x - y) / 4) ≤ 0 := by
  let t : Fin 6 → ℝ := fun i =>
    if i.val < 2 then x / 4 else if i.val < 4 then y / 4 else (2 - x - y) / 4
  have ht_mem : ∀ i : Fin 6, t i ∈ Ioc (0 : ℝ) (1 / 4) := by
    intro i
    simp only [t]
    split_ifs <;> constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1.1, hp.2.1.2, hp.2.2]
  have ht_sum : (∑ i : Fin 6, t i) = 1 := by
    rw [Fin.sum_univ_six]
    simp [t]
    ring
  have hle := hf_pack 6 (Or.inl rfl) t ht_mem ht_sum
  rw [Fin.sum_univ_six] at hle
  simp only [t, Fin.val_zero, Fin.val_one, Fin.val_two] at hle
  norm_num at hle
  linarith

private lemma b_bounded {f : ℝ → ℝ}
    (hf_bdd : ∃ C : ℝ, ∀ x ∈ Ioc (0 : ℝ) (1 / 4), |f x| ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ioc (0 : ℝ) 1, |f (x / 4) - x / 4| ≤ M := by
  rcases hf_bdd with ⟨C, hC⟩
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro x hx
  have hx4 : x / 4 ∈ Ioc (0 : ℝ) (1 / 4) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hfx := hC (x / 4) hx4
  have h1 : |f (x / 4) - x / 4| ≤ |f (x / 4)| + |x / 4| := abs_sub _ _
  have h2 : |x / 4| = x / 4 := abs_of_nonneg (by linarith [hx.1])
  have h3 : C ≤ |C| := le_abs_self C
  linarith [hx.2]

private lemma integrableOn_mul_continuousOn_Ioc {ψ φ : ℝ → ℝ}
    (hψ_meas : Measurable ψ)
    (hψ_bdd : ∃ M : ℝ, ∀ x ∈ Ioc (0 : ℝ) 1, |ψ x| ≤ M)
    (hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1)) :
    IntegrableOn (fun x => ψ x * φ x) (Ioc (0 : ℝ) 1) volume := by
  rcases hψ_bdd with ⟨M, hM⟩
  have hcomp : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  rcases hcomp.exists_bound_of_continuousOn hφ_cont with ⟨K, hK⟩
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (hφ_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine integrableOn_of_aestronglyMeasurable_bounded measurableSet_Ioc
    (by rw [Real.volume_Ioc]; simp)
    (hψ_meas.aestronglyMeasurable.mul hφ_meas) ⟨|M| * |K|, ?_⟩
  intro x hx
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |ψ x| ≤ |M| := (hM x hx).trans (le_abs_self M)
  have h2 : |φ x| ≤ |K| := by
    have hk := hK x (Ioc_subset_Icc_self hx)
    rw [Real.norm_eq_abs] at hk
    exact hk.trans (le_abs_self K)
  exact mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)

private lemma integral_diff_eq_b_kernelg {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x ∈ Ioc (0 : ℝ) (1 / 4), |f x| ≤ C) :
    (∫ x in (0 : ℝ)..(1 / 4 : ℝ), f x / (1 - x)) - (Real.log ((4 : ℝ) / 3) - 1 / 4) =
    ∫ u in (0 : ℝ)..(1 : ℝ), (f (u / 4) - u / 4) * kernelg u := by
  rcases hf_bdd with ⟨C, hC⟩
  have hInt_f : IntervalIntegrable (fun x : ℝ => f x / (1 - x)) volume (0 : ℝ) (1 / 4 : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine integrableOn_of_aestronglyMeasurable_bounded measurableSet_Ioc
      (by rw [Real.volume_Ioc]; simp)
      ((hf_meas.div (measurable_const.sub measurable_id)).aestronglyMeasurable)
      ⟨(|C| + 1) * 2, ?_⟩
    intro x hx
    rw [Real.norm_eq_abs, abs_div]
    have hden : (3 : ℝ) / 4 ≤ 1 - x := by linarith [hx.2]
    have hden_pos : (0 : ℝ) < 1 - x := by linarith
    rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hfx : |f x| ≤ |C| := (hC x hx).trans (le_abs_self C)
    nlinarith [abs_nonneg C]
  have hInt_x : IntervalIntegrable (fun x : ℝ => x / (1 - x)) volume (0 : ℝ) (1 / 4 : ℝ) := by
    have hc : ContinuousOn (fun x : ℝ => x / (1 - x)) (uIcc (0 : ℝ) (1 / 4 : ℝ)) := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have hnum : ContinuousOn (fun x : ℝ => x) (Icc (0 : ℝ) (1 / 4)) := by fun_prop
      have hden : ContinuousOn (fun x : ℝ => (1 : ℝ) - x) (Icc (0 : ℝ) (1 / 4)) := by fun_prop
      exact hnum.div hden (fun x hx => by linarith [hx.2])
    exact hc.intervalIntegrable
  rw [← baseline_integral, ← intervalIntegral.integral_sub hInt_f hInt_x]
  have hsub_fun :
      (fun x : ℝ => f x / (1 - x) - x / (1 - x)) = (fun x : ℝ => (f x - x) / (1 - x)) := by
    funext x
    rw [sub_div]
  rw [hsub_fun]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ => (f t - t) / (1 - t)) (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (1 / 4 : ℝ))
    (by norm_num)
  simp only [smul_eq_mul, mul_zero, mul_one] at hcomp
  have hrhs :
      (fun u : ℝ => (f (u / 4) - u / 4) * kernelg u) =
      (fun u : ℝ => (1 / 4 : ℝ) * ((f ((1 / 4 : ℝ) * u) - (1 / 4 : ℝ) * u) /
        (1 - (1 / 4 : ℝ) * u))) := by
    funext u
    unfold kernelg
    have h4 : (1 / 4 : ℝ) * u = u / 4 := by ring
    rw [h4]
    by_cases hu : 4 - u = 0
    · have h1 : 1 - u / 4 = 0 := by linarith
      simp [hu, h1]
    · have h1 : 1 - u / 4 ≠ 0 := by intro h; exact hu (by linarith)
      field_simp
  rw [hrhs, intervalIntegral.integral_const_mul, hcomp]
  ring

private lemma sym_term_eq {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x ∈ Ioc (0 : ℝ) (1 / 4), |f x| ≤ C) :
    let b : ℝ → ℝ := fun x => f (x / 4) - x / 4
    ∫ x in (0 : ℝ)..(1 : ℝ), b x * kernelw x =
    (1 / 2 : ℝ) * ∫ x in Ioo (0 : ℝ) 1, (b x + b (1 - x)) * kernelw x := by
  intro b
  rcases b_bounded hf_bdd with ⟨M, _, hM⟩
  have hb_meas : Measurable b :=
    (hf_meas.comp (measurable_id.div_const 4)).sub (measurable_id.div_const 4)
  have hInt1 : IntervalIntegrable (fun x => b x * kernelw x) volume (0 : ℝ) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact integrableOn_mul_continuousOn_Ioc hb_meas ⟨M, hM⟩ continuousOn_kernelw
  have hflip :
      ∫ x in (0 : ℝ)..(1 : ℝ), b (1 - x) * kernelw x =
      ∫ x in (0 : ℝ)..(1 : ℝ), b x * kernelw x := by
    have h1 :
        ∫ x in (0 : ℝ)..(1 : ℝ), b (1 - x) * kernelw (1 - x) =
        ∫ x in (0 : ℝ)..(1 : ℝ), b x * kernelw x := by
      simpa using intervalIntegral.integral_comp_sub_left (fun x => b x * kernelw x) (1 : ℝ)
        (a := (0 : ℝ)) (b := (1 : ℝ))
    rw [← h1]
    refine intervalIntegral.integral_congr ?_
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    dsimp only
    rw [kernelw_one_sub hx]
  have hInt2 : IntervalIntegrable (fun x => b (1 - x) * kernelw x) volume (0 : ℝ) 1 := by
    have hInt2' : IntervalIntegrable (fun x => b (1 - x) * kernelw (1 - x)) volume (0 : ℝ) 1 := by
      have h := (hInt1.comp_sub_left (1 : ℝ)).symm
      simpa using h
    refine hInt2'.congr ?_
    intro x hx
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    dsimp only
    rw [kernelw_one_sub (Ioc_subset_Icc_self hx)]
  have hadd := intervalIntegral.integral_add hInt1 hInt2
  have hsum_fun :
      (fun x : ℝ => b x * kernelw x + b (1 - x) * kernelw x) =
      (fun x : ℝ => (b x + b (1 - x)) * kernelw x) := by
    funext x
    ring
  rw [hsum_fun, hflip] at hadd
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo] at hadd
  linarith

private lemma tri_term_eq {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x ∈ Ioc (0 : ℝ) (1 / 4), |f x| ≤ C) :
    let b : ℝ → ℝ := fun x => f (x / 4) - x / 4
    ∫ x in (0 : ℝ)..(1 : ℝ), b x * kernelv x =
    ∫ p in triDelta, (b p.1 + b p.2 + b (2 - p.1 - p.2)) * kernelh p.1 ∂(volume.prod volume) := by
  intro b
  rcases b_bounded hf_bdd with ⟨M, hM0, hM⟩
  have hb_meas : Measurable b :=
    (hf_meas.comp (measurable_id.div_const 4)).sub (measurable_id.div_const 4)
  have hh_meas_delta :
      AEStronglyMeasurable (fun p : ℝ × ℝ => kernelh p.1)
        ((volume.prod volume).restrict triDelta) := by
    refine (continuousOn_kernelh.comp continuousOn_fst ?_).aestronglyMeasurable
      measurableSet_triDelta
    intro p hp
    exact Ioo_subset_Icc_self hp.1
  have hInt1 : IntegrableOn (fun p : ℝ × ℝ => b p.1 * kernelh p.1) triDelta (volume.prod volume) := by
    refine integrableOn_of_aestronglyMeasurable_bounded measurableSet_triDelta
      volume_triDelta_ne_top ((hb_meas.comp measurable_fst).aestronglyMeasurable.mul hh_meas_delta)
      ⟨M * (1 / 12 : ℝ), ?_⟩
    intro p hp
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |b p.1| ≤ M := hM p.1 (Ioo_subset_Ioc_self hp.1)
    have h2 : |kernelh p.1| ≤ 1 / 12 := by
      rw [abs_of_nonneg (by linarith [kernelh_ge (Ioo_subset_Icc_self hp.1)])]
      exact kernelh_le (Ioo_subset_Icc_self hp.1)
    exact mul_le_mul h1 h2 (abs_nonneg _) hM0
  have hInt2 : IntegrableOn (fun p : ℝ × ℝ => b p.2 * kernelh p.1) triDelta (volume.prod volume) := by
    refine integrableOn_of_aestronglyMeasurable_bounded measurableSet_triDelta
      volume_triDelta_ne_top ((hb_meas.comp measurable_snd).aestronglyMeasurable.mul hh_meas_delta)
      ⟨M * (1 / 12 : ℝ), ?_⟩
    intro p hp
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |b p.2| ≤ M := hM p.2 (Ioo_subset_Ioc_self hp.2.1)
    have h2 : |kernelh p.1| ≤ 1 / 12 := by
      rw [abs_of_nonneg (by linarith [kernelh_ge (Ioo_subset_Icc_self hp.1)])]
      exact kernelh_le (Ioo_subset_Icc_self hp.1)
    exact mul_le_mul h1 h2 (abs_nonneg _) hM0
  have hInt3 :
      IntegrableOn (fun p : ℝ × ℝ => b (2 - p.1 - p.2) * kernelh p.1)
        triDelta (volume.prod volume) := by
    have hm3 : Measurable (fun p : ℝ × ℝ => b (2 - p.1 - p.2)) :=
      hb_meas.comp ((measurable_const.sub measurable_fst).sub measurable_snd)
    refine integrableOn_of_aestronglyMeasurable_bounded measurableSet_triDelta
      volume_triDelta_ne_top (hm3.aestronglyMeasurable.mul hh_meas_delta)
      ⟨M * (1 / 12 : ℝ), ?_⟩
    intro p hp
    rw [Real.norm_eq_abs, abs_mul]
    have hmem : 2 - p.1 - p.2 ∈ Ioc (0 : ℝ) 1 :=
      ⟨by linarith [hp.1.2, hp.2.1.2], by linarith [hp.2.2]⟩
    have h1 : |b (2 - p.1 - p.2)| ≤ M := hM _ hmem
    have h2 : |kernelh p.1| ≤ 1 / 12 := by
      rw [abs_of_nonneg (by linarith [kernelh_ge (Ioo_subset_Icc_self hp.1)])]
      exact kernelh_le (Ioo_subset_Icc_self hp.1)
    exact mul_le_mul h1 h2 (abs_nonneg _) hM0
  have hterm1 :
      ∫ p in triDelta, b p.1 * kernelh p.1 ∂(volume.prod volume) =
      ∫ x in Ioo (0 : ℝ) 1, b x * (x * kernelh x) := by
    rw [integral_triDelta_eq_iterated hInt1]
    refine setIntegral_congr_fun measurableSet_Ioo ?_
    intro x _
    dsimp only
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hterm2 :
      ∫ p in triDelta, b p.2 * kernelh p.1 ∂(volume.prod volume) =
      ∫ x in Ioo (0 : ℝ) 1, b x * ∫ y in (1 - x)..(1 : ℝ), kernelh y := by
    rw [integral_triDelta_eq_iterated_symm hInt2]
    refine setIntegral_congr_fun measurableSet_Ioo ?_
    intro y _
    exact intervalIntegral.integral_const_mul (b y) kernelh
  have hterm3 :
      ∫ p in triDelta, b (2 - p.1 - p.2) * kernelh p.1 ∂(volume.prod volume) =
      ∫ p in triDelta, b p.2 * kernelh p.1 ∂(volume.prod volume) := by
    rw [integral_triDelta_eq_iterated hInt3, integral_triDelta_eq_iterated hInt2]
    refine setIntegral_congr_fun measurableSet_Ioo ?_
    intro x _
    have h := intervalIntegral.integral_comp_sub_left (fun u => b u * kernelh x) (2 - x)
      (a := 1 - x) (b := (1 : ℝ))
    have hlow : 2 - x - 1 = 1 - x := by ring
    have hhigh : 2 - x - (1 - x) = 1 := by ring
    rw [hlow, hhigh] at h
    exact h
  have hsplit :
      ∫ p in triDelta, (b p.1 + b p.2 + b (2 - p.1 - p.2)) * kernelh p.1 ∂(volume.prod volume) =
      (∫ p in triDelta, b p.1 * kernelh p.1 ∂(volume.prod volume)) +
      (∫ p in triDelta, b p.2 * kernelh p.1 ∂(volume.prod volume)) +
      (∫ p in triDelta, b (2 - p.1 - p.2) * kernelh p.1 ∂(volume.prod volume)) := by
    have hInt12 :
        IntegrableOn (fun p : ℝ × ℝ => b p.1 * kernelh p.1 + b p.2 * kernelh p.1)
          triDelta (volume.prod volume) := hInt1.add hInt2
    have hfun :
        (fun p : ℝ × ℝ => (b p.1 + b p.2 + b (2 - p.1 - p.2)) * kernelh p.1) =
        (fun p : ℝ × ℝ => (b p.1 * kernelh p.1 + b p.2 * kernelh p.1) +
          b (2 - p.1 - p.2) * kernelh p.1) := by
      funext p
      ring
    rw [hfun, integral_add hInt12 hInt3, integral_add hInt1 hInt2]
  have hIntA : IntegrableOn (fun x => b x * (x * kernelh x)) (Ioo (0 : ℝ) 1) volume := by
    have hIoc := integrableOn_mul_continuousOn_Ioc hb_meas ⟨M, hM⟩
      (continuousOn_id.mul continuousOn_kernelh)
    exact hIoc.mono_set Ioo_subset_Ioc_self
  have hIntB :
      IntegrableOn (fun x => b x * ∫ y in (1 - x)..(1 : ℝ), kernelh y) (Ioo (0 : ℝ) 1) volume := by
    have hprim : ContinuousOn (fun x : ℝ => ∫ y in (1 - x)..(1 : ℝ), kernelh y) (Icc (0 : ℝ) 1) := by
      have hrew : ContinuousOn (fun x : ℝ => (kernelv x - x * kernelh x) / 2) (Icc (0 : ℝ) 1) :=
        (continuousOn_kernelv.sub (continuousOn_id.mul continuousOn_kernelh)).div_const 2
      refine hrew.congr ?_
      intro x _
      unfold kernelv
      ring
    have hIoc := integrableOn_mul_continuousOn_Ioc hb_meas ⟨M, hM⟩ hprim
    exact hIoc.mono_set Ioo_subset_Ioc_self
  rw [hsplit, hterm1, hterm3, hterm2]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  have hv_fun :
      (fun x : ℝ => b x * kernelv x) =
      (fun x : ℝ => b x * (x * kernelh x) +
        (2 : ℝ) * (b x * ∫ y in (1 - x)..(1 : ℝ), kernelh y)) := by
    funext x
    unfold kernelv
    ring
  rw [hv_fun, integral_add hIntA (hIntB.const_mul 2), integral_const_mul]
  ring

private lemma diff_decomp {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x ∈ Ioc (0 : ℝ) (1 / 4), |f x| ≤ C) :
    let b : ℝ → ℝ := fun x => f (x / 4) - x / 4
    (∫ x in (0 : ℝ)..(1 / 4 : ℝ), f x / (1 - x)) - (Real.log ((4 : ℝ) / 3) - 1 / 4) =
    (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) 1, (b x + b (1 - x)) * kernelw x) +
    (∫ p in triDelta, (b p.1 + b p.2 + b (2 - p.1 - p.2)) * kernelh p.1
      ∂(volume.prod volume)) := by
  intro b
  rcases b_bounded hf_bdd with ⟨M, _, hM⟩
  have hb_meas : Measurable b :=
    (hf_meas.comp (measurable_id.div_const 4)).sub (measurable_id.div_const 4)
  have hIntw : IntervalIntegrable (fun x => b x * kernelw x) volume (0 : ℝ) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact integrableOn_mul_continuousOn_Ioc hb_meas ⟨M, hM⟩ continuousOn_kernelw
  have hIntv : IntervalIntegrable (fun x => b x * kernelv x) volume (0 : ℝ) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact integrableOn_mul_continuousOn_Ioc hb_meas ⟨M, hM⟩ continuousOn_kernelv
  rw [integral_diff_eq_b_kernelg hf_meas hf_bdd]
  have hfun : (fun u : ℝ => b u * kernelg u) = (fun u : ℝ => b u * kernelw u + b u * kernelv u) := by
    funext u
    unfold kernelw
    ring
  rw [hfun, intervalIntegral.integral_add hIntw hIntv,
    sym_term_eq hf_meas hf_bdd, tri_term_eq hf_meas hf_bdd]

private lemma main_inequality {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x ∈ Ioc (0 : ℝ) (1 / 4), |f x| ≤ C)
    (hf_pack : ∀ n : ℕ, n = 6 ∨ n = 8 → ∀ t : Fin n → ℝ,
      (∀ i, t i ∈ Ioc (0 : ℝ) (1 / 4)) → (∑ i, t i) = 1 → (∑ i, f (t i)) ≤ 1) :
    ∫ x in (0 : ℝ)..(1 / 4 : ℝ), f x / (1 - x) ≤ Real.log ((4 : ℝ) / 3) - 1 / 4 := by
  have hdec := diff_decomp hf_meas hf_bdd
  dsimp only at hdec
  have h1 : ∫ x in Ioo (0 : ℝ) 1,
      ((f (x / 4) - x / 4) + (f ((1 - x) / 4) - (1 - x) / 4)) * kernelw x ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioo ?_
    intro x hx
    exact mul_nonpos_of_nonpos_of_nonneg (b_pair_le hf_pack hx)
      (by linarith [kernelw_ge (Ioo_subset_Icc_self hx)])
  have h2 : ∫ p in triDelta,
      ((f (p.1 / 4) - p.1 / 4) + (f (p.2 / 4) - p.2 / 4) +
        (f ((2 - p.1 - p.2) / 4) - (2 - p.1 - p.2) / 4)) * kernelh p.1
      ∂(volume.prod volume) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_triDelta ?_
    intro p hp
    exact mul_nonpos_of_nonpos_of_nonneg (b_triple_le hf_pack hp)
      (by linarith [kernelh_ge (Ioo_subset_Icc_self hp.1)])
  linarith

/-! ### Part C: Equality rigidity and main theorem -/

private def triLower : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 + p.2 < 1}

private def triSmall : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) (3 / 4) ∧ p.2 ∈ Ioo (0 : ℝ) (3 / 4) ∧ p.1 + p.2 < 3 / 4}

private lemma isOpen_triLower : IsOpen triLower := by
  have h1 : IsOpen {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | p.1 + p.2 < (1 : ℝ)} :=
    isOpen_lt (continuous_fst.add continuous_snd) continuous_const
  have heq :
      triLower = ({p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1} ∩ {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) 1}) ∩
        {p : ℝ × ℝ | p.1 + p.2 < (1 : ℝ)} := by
    ext p
    simp [triLower, and_assoc]
  rw [heq]
  exact (h1.inter h2).inter h3

private lemma isOpen_triSmall : IsOpen triSmall := by
  have h1 : IsOpen {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) (3 / 4)} := isOpen_Ioo.preimage continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) (3 / 4)} := isOpen_Ioo.preimage continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | p.1 + p.2 < (3 / 4 : ℝ)} :=
    isOpen_lt (continuous_fst.add continuous_snd) continuous_const
  have heq :
      triSmall =
        ({p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) (3 / 4)} ∩ {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) (3 / 4)}) ∩
        {p : ℝ × ℝ | p.1 + p.2 < (3 / 4 : ℝ)} := by
    ext p
    simp [triSmall, and_assoc]
  rw [heq]
  exact (h1.inter h2).inter h3

private lemma tendsto_inv_nat_add_pos (c : ℝ) :
    Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + c)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + c) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop h1

private lemma measurePreserving_one_sub :
    MeasurePreserving (fun x : ℝ => (1 : ℝ) - x) volume volume := by
  have hneg : MeasurePreserving (fun x : ℝ => -x) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    ext s hs
    rw [Measure.map_apply measurable_neg hs]
    have hpre : (fun x : ℝ => -x) ⁻¹' s = (fun x : ℝ => (-1 : ℝ) * x) ⁻¹' s := by
      ext x
      simp
    rw [hpre, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have hcomp := (measurePreserving_add_left volume (1 : ℝ)).comp hneg
  have hfun : ((fun x : ℝ => (1 : ℝ) + x) ∘ (fun x : ℝ => -x)) = (fun x : ℝ => (1 : ℝ) - x) := by
    funext x
    simp [sub_eq_add_neg]
  rw [hfun] at hcomp
  exact hcomp

private lemma continuousOn_additive_linear {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (0 : ℝ) (3 / 4)))
    (hg_add_open : ∀ p ∈ triSmall, g (p.1 + p.2) = g p.1 + g p.2) :
    ∃ α : ℝ, ∀ s ∈ Icc (0 : ℝ) (3 / 4), g s = α * s := by
  have hg_add_closed :
      ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ (3 : ℝ) / 4 → g (s + t) = g s + g t := by
    intro s t hs ht hst
    let sn : ℕ → ℝ := fun n => (1 - 1 / ((n : ℝ) + 4)) * s + 1 / (8 * ((n : ℝ) + 4))
    let tn : ℕ → ℝ := fun n => (1 - 1 / ((n : ℝ) + 4)) * t + 1 / (8 * ((n : ℝ) + 4))
    have hmem : ∀ n : ℕ, (sn n, tn n) ∈ triSmall := by
      intro n
      have hk : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hkpos : (0 : ℝ) < (n : ℝ) + 4 := by linarith
      have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
      have hinv_le : 1 / ((n : ℝ) + 4) ≤ (1 : ℝ) / 4 := by
        rw [div_le_div_iff₀ hkpos (by norm_num : (0 : ℝ) < 4)]
        linarith
      have hcoeff : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 4) := by linarith
      have hsn_pos : 0 < sn n := by
        simp only [sn]
        have h1 : 0 ≤ (1 - 1 / ((n : ℝ) + 4)) * s := mul_nonneg (le_of_lt hcoeff) hs
        have h2 : (0 : ℝ) < 1 / (8 * ((n : ℝ) + 4)) := by positivity
        linarith
      have htn_pos : 0 < tn n := by
        simp only [tn]
        have h1 : 0 ≤ (1 - 1 / ((n : ℝ) + 4)) * t := mul_nonneg (le_of_lt hcoeff) ht
        have h2 : (0 : ℝ) < 1 / (8 * ((n : ℝ) + 4)) := by positivity
        linarith
      have hsum_lt : sn n + tn n < (3 : ℝ) / 4 := by
        simp only [sn, tn]
        have hsum_eq :
            ((1 - 1 / ((n : ℝ) + 4)) * s + 1 / (8 * ((n : ℝ) + 4))) +
            ((1 - 1 / ((n : ℝ) + 4)) * t + 1 / (8 * ((n : ℝ) + 4))) =
            (1 - 1 / ((n : ℝ) + 4)) * (s + t) + (1 / 4) * (1 / ((n : ℝ) + 4)) := by
          field_simp
          ring
        rw [hsum_eq]
        nlinarith
      exact ⟨⟨hsn_pos, by linarith⟩, ⟨htn_pos, by linarith⟩, hsum_lt⟩
    have hinv0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 4)) Filter.atTop (nhds 0) :=
      tendsto_inv_nat_add_pos 4
    have hsn_lim : Filter.Tendsto sn Filter.atTop (nhds s) := by
      have h1 : Filter.Tendsto (fun n : ℕ =>
          (1 - 1 / ((n : ℝ) + 4)) * s + (1 / 8 : ℝ) * (1 / ((n : ℝ) + 4)))
          Filter.atTop (nhds ((1 - 0) * s + (1 / 8 : ℝ) * 0)) :=
        ((tendsto_const_nhds.sub hinv0).mul_const s).add (hinv0.const_mul (1 / 8 : ℝ))
      have heq : (fun n : ℕ => (1 - 1 / ((n : ℝ) + 4)) * s + (1 / 8 : ℝ) * (1 / ((n : ℝ) + 4))) = sn := by
        funext n
        simp only [sn]
        have hne : (n : ℝ) + 4 ≠ 0 := by positivity
        field_simp
      rw [heq] at h1
      simpa using h1
    have htn_lim : Filter.Tendsto tn Filter.atTop (nhds t) := by
      have h1 : Filter.Tendsto (fun n : ℕ =>
          (1 - 1 / ((n : ℝ) + 4)) * t + (1 / 8 : ℝ) * (1 / ((n : ℝ) + 4)))
          Filter.atTop (nhds ((1 - 0) * t + (1 / 8 : ℝ) * 0)) :=
        ((tendsto_const_nhds.sub hinv0).mul_const t).add (hinv0.const_mul (1 / 8 : ℝ))
      have heq : (fun n : ℕ => (1 - 1 / ((n : ℝ) + 4)) * t + (1 / 8 : ℝ) * (1 / ((n : ℝ) + 4))) = tn := by
        funext n
        simp only [tn]
        have hne : (n : ℝ) + 4 ≠ 0 := by positivity
        field_simp
      rw [heq] at h1
      simpa using h1
    have hstn_lim : Filter.Tendsto (fun n => sn n + tn n) Filter.atTop (nhds (s + t)) :=
      hsn_lim.add htn_lim
    have hs_mem : s ∈ Icc (0 : ℝ) (3 / 4) := ⟨hs, by linarith⟩
    have ht_mem : t ∈ Icc (0 : ℝ) (3 / 4) := ⟨ht, by linarith⟩
    have hst_mem : s + t ∈ Icc (0 : ℝ) (3 / 4) := ⟨by linarith, hst⟩
    have hsn_in : ∀ n, sn n ∈ Icc (0 : ℝ) (3 / 4) := fun n => Ioo_subset_Icc_self (hmem n).1
    have htn_in : ∀ n, tn n ∈ Icc (0 : ℝ) (3 / 4) := fun n => Ioo_subset_Icc_self (hmem n).2.1
    have hstn_in : ∀ n, sn n + tn n ∈ Icc (0 : ℝ) (3 / 4) := fun n =>
      ⟨by linarith [(hmem n).1.1, (hmem n).2.1.1], le_of_lt (hmem n).2.2⟩
    have hlimL : Filter.Tendsto (fun n => g (sn n + tn n)) Filter.atTop (nhds (g (s + t))) :=
      (hg_cont (s + t) hst_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hstn_lim
          (Filter.Eventually.of_forall hstn_in))
    have hlimR1 : Filter.Tendsto (fun n => g (sn n)) Filter.atTop (nhds (g s)) :=
      (hg_cont s hs_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsn_lim
          (Filter.Eventually.of_forall hsn_in))
    have hlimR2 : Filter.Tendsto (fun n => g (tn n)) Filter.atTop (nhds (g t)) :=
      (hg_cont t ht_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htn_lim
          (Filter.Eventually.of_forall htn_in))
    have hlimR : Filter.Tendsto (fun n => g (sn n) + g (tn n)) Filter.atTop (nhds (g s + g t)) :=
      hlimR1.add hlimR2
    have hseq_eq : (fun n => g (sn n + tn n)) = (fun n => g (sn n) + g (tn n)) := by
      funext n
      exact hg_add_open (sn n, tn n) (hmem n)
    rw [hseq_eq] at hlimL
    exact tendsto_nhds_unique hlimL hlimR
  have hg0 : g 0 = 0 := by
    have h := hg_add_closed 0 0 (by norm_num) (by norm_num) (by norm_num)
    rw [add_zero] at h
    linarith
  have hg_nat_mul : ∀ (m : ℕ) (x : ℝ), 0 ≤ x → (m : ℝ) * x ≤ (3 : ℝ) / 4 →
      g ((m : ℝ) * x) = (m : ℝ) * g x := by
    intro m
    induction m with
    | zero =>
      intro x _ _
      simp [hg0]
    | succ m ih =>
      intro x hx hmx
      have hm_le : (m : ℝ) * x ≤ (3 : ℝ) / 4 := by
        have hsucc : ((m + 1 : ℕ) : ℝ) * x = (m : ℝ) * x + x := by push_cast; ring
        linarith
      have hsucc : ((m + 1 : ℕ) : ℝ) * x = (m : ℝ) * x + x := by push_cast; ring
      rw [hsucc, hg_add_closed ((m : ℝ) * x) x (mul_nonneg (Nat.cast_nonneg m) hx) hx
        (by linarith), ih x hx hm_le]
      push_cast
      ring
  refine ⟨2 * g ((1 : ℝ) / 2), ?_⟩
  intro s hs
  have hs0 : 0 ≤ s := hs.1
  let rn : ℕ → ℝ := fun n =>
    (Nat.floor (2 * ((n : ℝ) + 1) * s) : ℝ) / (2 * ((n : ℝ) + 1))
  have hrn_eq : ∀ n : ℕ, g (rn n) = (2 * g ((1 : ℝ) / 2)) * rn n := by
    intro n
    set k : ℕ := n + 1
    set m : ℕ := Nat.floor (2 * (k : ℝ) * s)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hstep_nonneg : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
    have hhalf : (k : ℝ) * (1 / (2 * (k : ℝ))) = (1 : ℝ) / 2 := by
      field_simp
    have hunit : g (1 / (2 * (k : ℝ))) = g ((1 : ℝ) / 2) / (k : ℝ) := by
      have h := hg_nat_mul k (1 / (2 * (k : ℝ))) hstep_nonneg (by rw [hhalf]; norm_num)
      rw [hhalf] at h
      rw [eq_div_iff (ne_of_gt hk_pos)]
      linarith
    have hm_le : (m : ℝ) ≤ 2 * (k : ℝ) * s := Nat.floor_le (by positivity)
    have hrn_val : rn n = (m : ℝ) * (1 / (2 * (k : ℝ))) := by
      simp only [rn, m, k]
      push_cast
      ring
    have hrn_le : (m : ℝ) * (1 / (2 * (k : ℝ))) ≤ (3 : ℝ) / 4 := by
      have h1 : (m : ℝ) * (1 / (2 * (k : ℝ))) ≤ s := by
        rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
        linarith
      linarith [hs.2]
    rw [hrn_val, hg_nat_mul m (1 / (2 * (k : ℝ))) hstep_nonneg hrn_le, hunit]
    ring
  have hrn_in : ∀ n : ℕ, rn n ∈ Icc (0 : ℝ) (3 / 4) := by
    intro n
    have hk_pos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    have hm_le : (Nat.floor (2 * ((n : ℝ) + 1) * s) : ℝ) ≤ 2 * ((n : ℝ) + 1) * s :=
      Nat.floor_le (by positivity)
    have hle_s : rn n ≤ s := by
      simp only [rn]
      rw [div_le_iff₀ hk_pos]
      linarith
    exact ⟨by simp only [rn]; positivity, hle_s.trans hs.2⟩
  have hrn_lim : Filter.Tendsto rn Filter.atTop (nhds s) := by
    have hinv0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_inv_nat_add_pos 1
    have hlow_lim : Filter.Tendsto (fun n : ℕ => s - (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds s) := by
      have h := tendsto_const_nhds (x := s) |>.sub (hinv0.const_mul (1 / 2 : ℝ))
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds ?_ ?_
    · intro n
      have hk_pos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      have hlt : 2 * ((n : ℝ) + 1) * s < (Nat.floor (2 * ((n : ℝ) + 1) * s) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      simp only [rn]
      have hlow_eq : s - (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) =
          (2 * ((n : ℝ) + 1) * s - 1) / (2 * ((n : ℝ) + 1)) := by
        field_simp
      rw [hlow_eq, div_le_div_iff_of_pos_right hk_pos]
      linarith
    · intro n
      have hk_pos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      have hm_le : (Nat.floor (2 * ((n : ℝ) + 1) * s) : ℝ) ≤ 2 * ((n : ℝ) + 1) * s :=
        Nat.floor_le (by positivity)
      simp only [rn]
      rw [div_le_iff₀ hk_pos]
      linarith
  have hlim1 : Filter.Tendsto (fun n => g (rn n)) Filter.atTop (nhds (g s)) :=
    (hg_cont s hs).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrn_lim
        (Filter.Eventually.of_forall hrn_in))
  have hlim2 : Filter.Tendsto (fun n => (2 * g ((1 : ℝ) / 2)) * rn n)
      Filter.atTop (nhds ((2 * g ((1 : ℝ) / 2)) * s)) :=
    hrn_lim.const_mul (2 * g ((1 : ℝ) / 2))
  have hseq : (fun n => g (rn n)) = (fun n => (2 * g ((1 : ℝ) / 2)) * rn n) := by
    funext n
    exact hrn_eq n
  rw [hseq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

private lemma rigidity_of_eq {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x ∈ Ioc (0 : ℝ) (1 / 4), |f x| ≤ C)
    (hf_pack : ∀ n : ℕ, n = 6 ∨ n = 8 → ∀ t : Fin n → ℝ,
      (∀ i, t i ∈ Ioc (0 : ℝ) (1 / 4)) → (∑ i, t i) = 1 → (∑ i, f (t i)) ≤ 1)
    (heq : ∫ x in (0 : ℝ)..(1 / 4 : ℝ), f x / (1 - x) = Real.log ((4 : ℝ) / 3) - 1 / 4) :
    volume {x : ℝ | x ∈ Ioc (0 : ℝ) (1 / 4) ∧ f x ≠ x} = 0 := by
  let b : ℝ → ℝ := fun x => f (x / 4) - x / 4
  let c : ℝ → ℝ := fun t => b (1 - t)
  rcases b_bounded hf_bdd with ⟨M, hM0, hM⟩
  have hb_meas : Measurable b :=
    (hf_meas.comp (measurable_id.div_const 4)).sub (measurable_id.div_const 4)
  have hc_meas : Measurable c := hb_meas.comp (measurable_const.sub measurable_id)
  have hdec := diff_decomp hf_meas hf_bdd
  dsimp only at hdec
  have hsym_nonpos : ∫ x in Ioo (0 : ℝ) 1, (b x + b (1 - x)) * kernelw x ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioo ?_
    intro x hx
    exact mul_nonpos_of_nonpos_of_nonneg (b_pair_le hf_pack hx)
      (by linarith [kernelw_ge (Ioo_subset_Icc_self hx)])
  have htri_nonpos :
      ∫ p in triDelta, (b p.1 + b p.2 + b (2 - p.1 - p.2)) * kernelh p.1
        ∂(volume.prod volume) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_triDelta ?_
    intro p hp
    exact mul_nonpos_of_nonpos_of_nonneg (b_triple_le hf_pack hp)
      (by linarith [kernelh_ge (Ioo_subset_Icc_self hp.1)])
  have hsym_zero : ∫ x in Ioo (0 : ℝ) 1, (b x + b (1 - x)) * kernelw x = 0 := by
    change (∫ x in (0 : ℝ)..(1 / 4 : ℝ), f x / (1 - x)) - (Real.log ((4 : ℝ) / 3) - 1 / 4) =
      (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) 1, (b x + b (1 - x)) * kernelw x) +
      (∫ p in triDelta, (b p.1 + b p.2 + b (2 - p.1 - p.2)) * kernelh p.1
        ∂(volume.prod volume)) at hdec
    linarith
  have htri_zero :
      ∫ p in triDelta, (b p.1 + b p.2 + b (2 - p.1 - p.2)) * kernelh p.1
        ∂(volume.prod volume) = 0 := by
    change (∫ x in (0 : ℝ)..(1 / 4 : ℝ), f x / (1 - x)) - (Real.log ((4 : ℝ) / 3) - 1 / 4) =
      (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) 1, (b x + b (1 - x)) * kernelw x) +
      (∫ p in triDelta, (b p.1 + b p.2 + b (2 - p.1 - p.2)) * kernelh p.1
        ∂(volume.prod volume)) at hdec
    linarith
  have hb_pair_ae : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → b x + b (1 - x) = 0 := by
    have hInt :
        IntegrableOn (fun x => -((b x + b (1 - x)) * kernelw x)) (Ioo (0 : ℝ) 1) volume := by
      have hmeas_sum : Measurable (fun x : ℝ => -(b x + b (1 - x))) :=
        (hb_meas.add hc_meas).neg
      have hbdd_sum : ∃ K : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |-(b x + b (1 - x))| ≤ K := by
        refine ⟨2 * M, ?_⟩
        intro x hx
        rw [abs_neg]
        have h1 : |b x| ≤ M := hM x (Ioo_subset_Ioc_self hx)
        have h2 : |b (1 - x)| ≤ M := hM (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        exact (abs_add_le _ _).trans (by linarith)
      have hw_meas : AEStronglyMeasurable kernelw (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (continuousOn_kernelw.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
      rcases isCompact_Icc.exists_bound_of_continuousOn continuousOn_kernelw with ⟨Kw, hKw⟩
      have hfun :
          (fun x : ℝ => -((b x + b (1 - x)) * kernelw x)) =
          (fun x : ℝ => -(b x + b (1 - x)) * kernelw x) := by
        funext x; ring
      rw [hfun]
      rcases hbdd_sum with ⟨K, hK⟩
      refine integrableOn_of_aestronglyMeasurable_bounded measurableSet_Ioo
        (by rw [Real.volume_Ioo]; simp)
        (hmeas_sum.aestronglyMeasurable.mul hw_meas) ⟨|K| * |Kw|, ?_⟩
      intro x hx
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |-(b x + b (1 - x))| ≤ |K| := (hK x hx).trans (le_abs_self K)
      have h2 : |kernelw x| ≤ |Kw| := by
        have hk := hKw x (Ioo_subset_Icc_self hx)
        rw [Real.norm_eq_abs] at hk
        exact hk.trans (le_abs_self Kw)
      exact mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
    have hnonneg :
        0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x => -((b x + b (1 - x)) * kernelw x)) := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      refine Filter.Eventually.of_forall ?_
      intro x hx
      have hw0 : 0 ≤ kernelw x := by linarith [kernelw_ge (Ioo_subset_Icc_self hx)]
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (b_pair_le hf_pack hx) hw0)
    have hneg_zero : ∫ x in Ioo (0 : ℝ) 1, -((b x + b (1 - x)) * kernelw x) = 0 := by
      rw [integral_neg, hsym_zero, neg_zero]
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hInt).mp hneg_zero
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae
    filter_upwards [hae] with x hx hmem
    have hprod : (b x + b (1 - x)) * kernelw x = 0 := by
      have h0 : -((b x + b (1 - x)) * kernelw x) = 0 := hx hmem
      linarith
    have hwpos : kernelw x ≠ 0 := by linarith [kernelw_ge (Ioo_subset_Icc_self hmem)]
    exact (mul_eq_zero.mp hprod).resolve_right hwpos
  have hc_pair_ae : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → c t + c (1 - t) = 0 := by
    filter_upwards [hb_pair_ae] with t ht hmem
    have h1 : c t + c (1 - t) = b t + b (1 - t) := by
      simp only [c, sub_sub_cancel]
      ring
    rw [h1]
    exact ht hmem
  have hb_tri_ae :
      ∀ᵐ p ∂(volume.prod volume), p ∈ triDelta → b p.1 + b p.2 + b (2 - p.1 - p.2) = 0 := by
    have hh_meas_delta :
        AEStronglyMeasurable (fun p : ℝ × ℝ => kernelh p.1)
          ((volume.prod volume).restrict triDelta) := by
      refine (continuousOn_kernelh.comp continuousOn_fst ?_).aestronglyMeasurable
        measurableSet_triDelta
      intro p hp
      exact Ioo_subset_Icc_self hp.1
    have hInt :
        IntegrableOn (fun p : ℝ × ℝ => -((b p.1 + b p.2 + b (2 - p.1 - p.2)) * kernelh p.1))
          triDelta (volume.prod volume) := by
      have hm_sum : Measurable (fun p : ℝ × ℝ => -(b p.1 + b p.2 + b (2 - p.1 - p.2))) :=
        (((hb_meas.comp measurable_fst).add (hb_meas.comp measurable_snd)).add
          (hb_meas.comp ((measurable_const.sub measurable_fst).sub measurable_snd))).neg
      have hfun :
          (fun p : ℝ × ℝ => -((b p.1 + b p.2 + b (2 - p.1 - p.2)) * kernelh p.1)) =
          (fun p : ℝ × ℝ => -(b p.1 + b p.2 + b (2 - p.1 - p.2)) * kernelh p.1) := by
        funext p; ring
      rw [hfun]
      refine integrableOn_of_aestronglyMeasurable_bounded measurableSet_triDelta
        volume_triDelta_ne_top (hm_sum.aestronglyMeasurable.mul hh_meas_delta)
        ⟨(3 * M) * (1 / 12 : ℝ), ?_⟩
      intro p hp
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      have h1 : |b p.1| ≤ M := hM p.1 (Ioo_subset_Ioc_self hp.1)
      have h2 : |b p.2| ≤ M := hM p.2 (Ioo_subset_Ioc_self hp.2.1)
      have h3 : |b (2 - p.1 - p.2)| ≤ M :=
        hM (2 - p.1 - p.2) ⟨by linarith [hp.1.2, hp.2.1.2], by linarith [hp.2.2]⟩
      have hsum : |b p.1 + b p.2 + b (2 - p.1 - p.2)| ≤ 3 * M := by
        have ha := abs_add_le (b p.1 + b p.2) (b (2 - p.1 - p.2))
        have hb' := abs_add_le (b p.1) (b p.2)
        linarith
      have hh : |kernelh p.1| ≤ 1 / 12 := by
        rw [abs_of_nonneg (by linarith [kernelh_ge (Ioo_subset_Icc_self hp.1)])]
        exact kernelh_le (Ioo_subset_Icc_self hp.1)
      exact mul_le_mul hsum hh (abs_nonneg _) (by positivity)
    have hnonneg :
        0 ≤ᵐ[(volume.prod volume).restrict triDelta]
          (fun p : ℝ × ℝ => -((b p.1 + b p.2 + b (2 - p.1 - p.2)) * kernelh p.1)) := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_triDelta]
      refine Filter.Eventually.of_forall ?_
      intro p hp
      have hh0 : 0 ≤ kernelh p.1 := by linarith [kernelh_ge (Ioo_subset_Icc_self hp.1)]
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (b_triple_le hf_pack hp) hh0)
    have hneg_zero :
        ∫ p in triDelta, -((b p.1 + b p.2 + b (2 - p.1 - p.2)) * kernelh p.1)
          ∂(volume.prod volume) = 0 := by
      rw [integral_neg, htri_zero, neg_zero]
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hInt).mp hneg_zero
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_triDelta] at hae
    filter_upwards [hae] with p hp hmem
    have hprod : (b p.1 + b p.2 + b (2 - p.1 - p.2)) * kernelh p.1 = 0 := by
      have h0 : -((b p.1 + b p.2 + b (2 - p.1 - p.2)) * kernelh p.1) = 0 := hp hmem
      linarith
    have hhpos : kernelh p.1 ≠ 0 := by linarith [kernelh_ge (Ioo_subset_Icc_self hmem.1)]
    exact (mul_eq_zero.mp hprod).resolve_right hhpos
  have hc_tri_ae1 :
      ∀ᵐ p ∂(volume.prod volume), p ∈ triLower → c p.1 + c p.2 + b (p.1 + p.2) = 0 := by
    have hmp :
        MeasurePreserving (Prod.map (fun s : ℝ => (1 : ℝ) - s) (fun t : ℝ => (1 : ℝ) - t))
          (volume.prod volume) (volume.prod volume) :=
      measurePreserving_one_sub.prod measurePreserving_one_sub
    have hpull := hmp.quasiMeasurePreserving.ae hb_tri_ae
    filter_upwards [hpull] with p hp hmem
    have hmem' : (1 - p.1, 1 - p.2) ∈ triDelta :=
      ⟨⟨by linarith [hmem.1.2], by linarith [hmem.1.1]⟩,
       ⟨by linarith [hmem.2.1.2], by linarith [hmem.2.1.1]⟩,
       by linarith [hmem.2.2]⟩
    have h0 := hp hmem'
    have h2 : 2 - (1 - p.1) - (1 - p.2) = p.1 + p.2 := by ring
    dsimp only [Prod.map] at h0
    rw [h2] at h0
    exact h0
  have hb_sum_pair_ae :
      ∀ᵐ p ∂(volume.prod volume), p ∈ triLower → b (p.1 + p.2) + c (p.1 + p.2) = 0 := by
    have hms :
        MeasurableSet {p : ℝ × ℝ | p ∈ triLower → b (p.1 + p.2) + c (p.1 + p.2) = 0} := by
      have h1 : MeasurableSet (triLowerᶜ) := isOpen_triLower.measurableSet.compl
      have h2 : MeasurableSet {p : ℝ × ℝ | b (p.1 + p.2) + c (p.1 + p.2) = 0} := by
        have hm : Measurable (fun p : ℝ × ℝ => b (p.1 + p.2) + c (p.1 + p.2)) :=
          (hb_meas.comp (measurable_fst.add measurable_snd)).add
            (hc_meas.comp (measurable_fst.add measurable_snd))
        exact measurableSet_eq_fun hm measurable_const
      have heqS :
          {p : ℝ × ℝ | p ∈ triLower → b (p.1 + p.2) + c (p.1 + p.2) = 0} =
          triLowerᶜ ∪ {p : ℝ × ℝ | b (p.1 + p.2) + c (p.1 + p.2) = 0} := by
        ext p; simp [imp_iff_not_or]
      rw [heqS]
      exact h1.union h2
    rw [Measure.ae_prod_iff_ae_ae hms]
    refine Filter.Eventually.of_forall ?_
    intro s
    have hshift := (measurePreserving_add_left volume s).quasiMeasurePreserving.ae hb_pair_ae
    filter_upwards [hshift] with t ht hmem
    have hst : s + t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hmem.1.1, hmem.2.1.1], hmem.2.2⟩
    exact ht hst
  have hc_add_ae :
      ∀ᵐ p ∂(volume.prod volume), p ∈ triLower → c (p.1 + p.2) = c p.1 + c p.2 := by
    filter_upwards [hc_tri_ae1, hb_sum_pair_ae] with p h1 h2 hmem
    linarith [h1 hmem, h2 hmem]
  let c0 : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator c
  have hc0_int : Integrable c0 volume := by
    have hIoo : IntegrableOn c (Ioo (0 : ℝ) 1) volume := by
      refine integrableOn_of_aestronglyMeasurable_bounded measurableSet_Ioo
        (by rw [Real.volume_Ioo]; simp) hc_meas.aestronglyMeasurable ⟨M, ?_⟩
      intro t ht
      rw [Real.norm_eq_abs]
      exact hM (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact (integrable_indicator_iff measurableSet_Ioo).mpr hIoo
  let C0 : ℝ → ℝ := fun u => ∫ r in (0 : ℝ)..u, c0 r
  let ctilde : ℝ → ℝ := fun s => 4 * (C0 (s + 1 / 4) - C0 s - C0 (1 / 4))
  have hC0_cont : Continuous C0 :=
    intervalIntegral.continuous_primitive (fun a b => hc0_int.intervalIntegrable) (0 : ℝ)
  have hctilde_cont_all : Continuous ctilde := by
    have h1 : Continuous (fun s : ℝ => C0 (s + 1 / 4)) :=
      hC0_cont.comp (continuous_id.add continuous_const)
    exact continuous_const.mul ((h1.sub hC0_cont).sub continuous_const)
  have hctilde_cont : ContinuousOn ctilde (Icc (0 : ℝ) (3 / 4)) :=
    hctilde_cont_all.continuousOn
  have hctilde_meas : Measurable ctilde := hctilde_cont_all.measurable
  have hc_eq_ctilde_ae : ∀ᵐ s ∂volume, s ∈ Ioo (0 : ℝ) (3 / 4) → c s = ctilde s := by
    have hms :
        MeasurableSet {p : ℝ × ℝ | p ∈ triLower → c (p.1 + p.2) = c p.1 + c p.2} := by
      have h1 : MeasurableSet (triLowerᶜ) := isOpen_triLower.measurableSet.compl
      have h2 : MeasurableSet {p : ℝ × ℝ | c (p.1 + p.2) = c p.1 + c p.2} :=
        measurableSet_eq_fun (hc_meas.comp (measurable_fst.add measurable_snd))
          ((hc_meas.comp measurable_fst).add (hc_meas.comp measurable_snd))
      have heqS :
          {p : ℝ × ℝ | p ∈ triLower → c (p.1 + p.2) = c p.1 + c p.2} =
          triLowerᶜ ∪ {p : ℝ × ℝ | c (p.1 + p.2) = c p.1 + c p.2} := by
        ext p; simp [imp_iff_not_or]
      rw [heqS]
      exact h1.union h2
    have haeae := (Measure.ae_prod_iff_ae_ae hms).mp hc_add_ae
    filter_upwards [haeae] with s hs_ae hs_mem
    have hcongr :
        ∫ t in (0 : ℝ)..(1 / 4 : ℝ), c0 (s + t) =
        ∫ t in (0 : ℝ)..(1 / 4 : ℝ), (c s + c0 t) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hs_ae] with t ht ht_mem
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at ht_mem
      have htri : (s, t) ∈ triLower :=
        ⟨⟨hs_mem.1, by linarith [hs_mem.2]⟩,
         ⟨ht_mem.1, by linarith [ht_mem.2]⟩,
         by linarith [hs_mem.2, ht_mem.2]⟩
      have hst_mem : s + t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs_mem.1, ht_mem.1], htri.2.2⟩
      have ht_Ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_mem.1, by linarith [ht_mem.2]⟩
      simp only [c0, indicator_of_mem hst_mem, indicator_of_mem ht_Ioo]
      exact ht htri
    have hlhs : ∫ t in (0 : ℝ)..(1 / 4 : ℝ), c0 (s + t) = C0 (s + 1 / 4) - C0 s := by
      rw [intervalIntegral.integral_comp_add_left c0 s]
      simp only [add_zero]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hc0_int.intervalIntegrable (a := (0 : ℝ)) (b := s))
        (hc0_int.intervalIntegrable (a := s) (b := s + 1 / 4))
      simp only [C0]
      linarith
    have hrhs : ∫ t in (0 : ℝ)..(1 / 4 : ℝ), (c s + c0 t) = (1 / 4 : ℝ) * c s + C0 (1 / 4) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hc0_int.intervalIntegrable),
        intervalIntegral.integral_const, smul_eq_mul]
      simp only [C0]
      ring
    simp only [ctilde]
    linarith
  have hctilde_add_ae :
      ∀ᵐ p ∂(volume.prod volume), p ∈ triSmall → ctilde (p.1 + p.2) = ctilde p.1 + ctilde p.2 := by
    have hp1 : ∀ᵐ p ∂(volume.prod volume), p ∈ triSmall → c p.1 = ctilde p.1 := by
      have hms :
          MeasurableSet {p : ℝ × ℝ | p ∈ triSmall → c p.1 = ctilde p.1} := by
        have h1 : MeasurableSet (triSmallᶜ) := isOpen_triSmall.measurableSet.compl
        have h2 : MeasurableSet {p : ℝ × ℝ | c p.1 = ctilde p.1} :=
          measurableSet_eq_fun (hc_meas.comp measurable_fst) (hctilde_meas.comp measurable_fst)
        have heqS :
            {p : ℝ × ℝ | p ∈ triSmall → c p.1 = ctilde p.1} =
            triSmallᶜ ∪ {p : ℝ × ℝ | c p.1 = ctilde p.1} := by
          ext p; simp [imp_iff_not_or]
        rw [heqS]
        exact h1.union h2
      rw [Measure.ae_prod_iff_ae_ae hms]
      filter_upwards [hc_eq_ctilde_ae] with s hs
      refine Filter.Eventually.of_forall ?_
      intro t hmem
      exact hs hmem.1
    have hp2 : ∀ᵐ p ∂(volume.prod volume), p ∈ triSmall → c p.2 = ctilde p.2 := by
      have hms :
          MeasurableSet {p : ℝ × ℝ | p ∈ triSmall → c p.2 = ctilde p.2} := by
        have h1 : MeasurableSet (triSmallᶜ) := isOpen_triSmall.measurableSet.compl
        have h2 : MeasurableSet {p : ℝ × ℝ | c p.2 = ctilde p.2} :=
          measurableSet_eq_fun (hc_meas.comp measurable_snd) (hctilde_meas.comp measurable_snd)
        have heqS :
            {p : ℝ × ℝ | p ∈ triSmall → c p.2 = ctilde p.2} =
            triSmallᶜ ∪ {p : ℝ × ℝ | c p.2 = ctilde p.2} := by
          ext p; simp [imp_iff_not_or]
        rw [heqS]
        exact h1.union h2
      rw [Measure.ae_prod_iff_ae_ae hms]
      refine Filter.Eventually.of_forall ?_
      intro s
      filter_upwards [hc_eq_ctilde_ae] with t ht hmem
      exact ht hmem.2.1
    have hp3 : ∀ᵐ p ∂(volume.prod volume), p ∈ triSmall → c (p.1 + p.2) = ctilde (p.1 + p.2) := by
      have hms :
          MeasurableSet {p : ℝ × ℝ | p ∈ triSmall → c (p.1 + p.2) = ctilde (p.1 + p.2)} := by
        have h1 : MeasurableSet (triSmallᶜ) := isOpen_triSmall.measurableSet.compl
        have h2 : MeasurableSet {p : ℝ × ℝ | c (p.1 + p.2) = ctilde (p.1 + p.2)} :=
          measurableSet_eq_fun (hc_meas.comp (measurable_fst.add measurable_snd))
            (hctilde_meas.comp (measurable_fst.add measurable_snd))
        have heqS :
            {p : ℝ × ℝ | p ∈ triSmall → c (p.1 + p.2) = ctilde (p.1 + p.2)} =
            triSmallᶜ ∪ {p : ℝ × ℝ | c (p.1 + p.2) = ctilde (p.1 + p.2)} := by
          ext p; simp [imp_iff_not_or]
        rw [heqS]
        exact h1.union h2
      rw [Measure.ae_prod_iff_ae_ae hms]
      refine Filter.Eventually.of_forall ?_
      intro s
      have hshift := (measurePreserving_add_left volume s).quasiMeasurePreserving.ae hc_eq_ctilde_ae
      filter_upwards [hshift] with t ht hmem
      exact ht ⟨by linarith [hmem.1.1, hmem.2.1.1], hmem.2.2⟩
    filter_upwards [hc_add_ae, hp1, hp2, hp3] with p hadd h1 h2 h3 hmem
    have hlow : p ∈ triLower :=
      ⟨⟨hmem.1.1, by linarith [hmem.1.2]⟩,
       ⟨hmem.2.1.1, by linarith [hmem.2.1.2]⟩,
       by linarith [hmem.2.2]⟩
    rw [← h3 hmem, ← h1 hmem, ← h2 hmem]
    exact hadd hlow
  have hctilde_add_open : ∀ p ∈ triSmall, ctilde (p.1 + p.2) = ctilde p.1 + ctilde p.2 := by
    intro p0 hp0
    by_contra hne
    let diff : ℝ × ℝ → ℝ := fun p => ctilde (p.1 + p.2) - (ctilde p.1 + ctilde p.2)
    have hdiff_cont : ContinuousOn diff triSmall := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => ctilde (p.1 + p.2)) triSmall :=
        (hctilde_cont_all.comp (continuous_fst.add continuous_snd)).continuousOn
      have h2 : ContinuousOn (fun p : ℝ × ℝ => ctilde p.1) triSmall :=
        (hctilde_cont_all.comp continuous_fst).continuousOn
      have h3 : ContinuousOn (fun p : ℝ × ℝ => ctilde p.2) triSmall :=
        (hctilde_cont_all.comp continuous_snd).continuousOn
      exact h1.sub (h2.add h3)
    let U : Set (ℝ × ℝ) := triSmall ∩ diff ⁻¹' ({0}ᶜ)
    have hU_open : IsOpen U :=
      hdiff_cont.isOpen_inter_preimage isOpen_triSmall isClosed_singleton.isOpen_compl
    have hU_nonempty : U.Nonempty := ⟨p0, hp0, sub_ne_zero.mpr hne⟩
    have hU_pos : 0 < (volume.prod volume) U :=
      hU_open.measure_pos (volume.prod volume) hU_nonempty
    have hU_zero : (volume.prod volume) U = 0 := by
      have hnull :
          (volume.prod volume) {p : ℝ × ℝ | ¬ (p ∈ triSmall → ctilde (p.1 + p.2) = ctilde p.1 + ctilde p.2)} = 0 :=
        ae_iff.mp hctilde_add_ae
      refine measure_mono_null ?_ hnull
      intro p hp
      simp only [U, mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff, diff] at hp
      simp only [mem_ofPred_eq, not_imp]
      exact ⟨hp.1, sub_ne_zero.mp hp.2⟩
    exact (ne_of_gt hU_pos) hU_zero
  rcases continuousOn_additive_linear hctilde_cont hctilde_add_open with ⟨α, hα⟩
  have hc_lin_ae : ∀ᵐ s ∂volume, s ∈ Ioo (0 : ℝ) (3 / 4) → c s = α * s := by
    filter_upwards [hc_eq_ctilde_ae] with s hs hmem
    rw [hs hmem, hα s (Ioo_subset_Icc_self hmem)]
  have hα_zero : α = 0 := by
    by_contra hα_ne
    have hflip := measurePreserving_one_sub.quasiMeasurePreserving.ae hc_lin_ae
    have hae_mid : ∀ᵐ s ∂volume, s ∈ Ioo (1 / 4 : ℝ) (3 / 4 : ℝ) → False := by
      filter_upwards [hc_lin_ae, hflip, hc_pair_ae] with s h1 h2 h3 hs
      have hs1 : s ∈ Ioo (0 : ℝ) (3 / 4) := ⟨by linarith [hs.1], hs.2⟩
      have hs2 : 1 - s ∈ Ioo (0 : ℝ) (3 / 4) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hs3 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have he1 := h1 hs1
      have he2 := h2 hs2
      have he3 := h3 hs3
      have hα0 : α = 0 := by linarith
      exact hα_ne hα0
    have hvol0 : volume (Ioo (1 / 4 : ℝ) (3 / 4 : ℝ)) = 0 := by
      have hnull := ae_iff.mp hae_mid
      refine measure_mono_null ?_ hnull
      intro s hs
      simp only [mem_ofPred_eq, not_imp, not_false_eq_true, and_true]
      exact hs
    rw [Real.volume_Ioo] at hvol0
    have hpos : (0 : ℝ) < 3 / 4 - 1 / 4 := by norm_num
    exact (ENNReal.ofReal_pos.mpr hpos).ne' hvol0
  have hc_zero_left : ∀ᵐ s ∂volume, s ∈ Ioo (0 : ℝ) (3 / 4) → c s = 0 := by
    filter_upwards [hc_lin_ae] with s hs hmem
    rw [hs hmem, hα_zero, zero_mul]
  have hc_zero_right : ∀ᵐ s ∂volume, s ∈ Ioo (1 / 4 : ℝ) 1 → c s = 0 := by
    have hflip := measurePreserving_one_sub.quasiMeasurePreserving.ae hc_zero_left
    filter_upwards [hflip, hc_pair_ae] with s h1 h2 hs
    have hs1 : 1 - s ∈ Ioo (0 : ℝ) (3 / 4) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hs2 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have h0 := h1 hs1
    have hsum := h2 hs2
    linarith
  have hc_zero_Ioo : ∀ᵐ s ∂volume, s ∈ Ioo (0 : ℝ) 1 → c s = 0 := by
    filter_upwards [hc_zero_left, hc_zero_right] with s hl hr hs
    by_cases hlt : s < (3 : ℝ) / 4
    · exact hl ⟨hs.1, hlt⟩
    · exact hr ⟨by linarith, hs.2⟩
  have hb_zero_Ioo : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → b x = 0 := by
    have hflip := measurePreserving_one_sub.quasiMeasurePreserving.ae hc_zero_Ioo
    filter_upwards [hflip] with x hx hx_mem
    have h1x : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx_mem.2], by linarith [hx_mem.1]⟩
    have h0 : c (1 - x) = 0 := hx h1x
    simpa [c, sub_sub_cancel] using h0
  have hS_b : volume {u : ℝ | u ∈ Ioo (0 : ℝ) 1 ∧ b u ≠ 0} = 0 := by
    have hnull := ae_iff.mp hb_zero_Ioo
    refine measure_mono_null ?_ hnull
    intro u hu
    simp only [mem_ofPred_eq, not_imp]
    exact hu
  have hS_Ioo : volume {x : ℝ | x ∈ Ioo (0 : ℝ) (1 / 4) ∧ f x ≠ x} = 0 := by
    have hpre :
        {x : ℝ | x ∈ Ioo (0 : ℝ) (1 / 4) ∧ f x ≠ x} =
        (fun x : ℝ => (4 : ℝ) * x) ⁻¹' {u : ℝ | u ∈ Ioo (0 : ℝ) 1 ∧ b u ≠ 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, b]
      have h4 : (4 : ℝ) * x / 4 = x := by ring
      rw [h4, sub_ne_zero]
      constructor
      · rintro ⟨⟨h1, h2⟩, hne⟩
        exact ⟨⟨by linarith, by linarith⟩, hne⟩
      · rintro ⟨⟨h1, h2⟩, hne⟩
        exact ⟨⟨by linarith, by linarith⟩, hne⟩
    rw [hpre, Real.volume_preimage_mul_left (by norm_num : (4 : ℝ) ≠ 0), hS_b, mul_zero]
  have hsub :
      {x : ℝ | x ∈ Ioc (0 : ℝ) (1 / 4) ∧ f x ≠ x} ⊆
      {x : ℝ | x ∈ Ioo (0 : ℝ) (1 / 4) ∧ f x ≠ x} ∪ {(1 : ℝ) / 4} := by
    intro x hx
    by_cases hq : x = (1 : ℝ) / 4
    · exact Or.inr hq
    · exact Or.inl ⟨⟨hx.1.1, lt_of_le_of_ne hx.1.2 hq⟩, hx.2⟩
  exact measure_mono_null hsub (measure_union_null hS_Ioo (measure_singleton _))

private lemma eq_of_ae_eq {f : ℝ → ℝ}
    (hzero : volume {x : ℝ | x ∈ Ioc (0 : ℝ) (1 / 4) ∧ f x ≠ x} = 0) :
    ∫ x in (0 : ℝ)..(1 / 4 : ℝ), f x / (1 - x) = Real.log ((4 : ℝ) / 3) - 1 / 4 := by
  rw [← baseline_integral]
  refine intervalIntegral.integral_congr_ae ?_
  rw [ae_iff]
  refine measure_mono_null ?_ hzero
  intro x hx
  simp only [mem_ofPred_eq, not_imp, uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hx
  refine ⟨hx.1, ?_⟩
  intro hfx
  exact hx.2 (by rw [hfx])

end QuarterPackingProof

theorem Conjectures.TwinPrimes.QuarterPackingIntegralAndRigidity : (by
  classical
  exact
    ∀ f : ℝ → ℝ, Measurable f →
    (∃ C : ℝ, ∀ x ∈ Set.Ioc (0:ℝ) (1/4), |f x| ≤ C) →
    (∀ n : ℕ, n = 6 ∨ n = 8 → ∀ t : Fin n → ℝ,
     (∀ i, t i ∈ Set.Ioc (0:ℝ) (1/4)) → (∑ i, t i) = 1 → (∑ i, f (t i)) ≤ 1) →
    let I := ∫ x in (0:ℝ)..(1/4:ℝ), f x/(1-x)
    let C := Real.log ((4:ℝ)/3)-1/4
    I ≤ C ∧ (I = C ↔ MeasureTheory.volume {x : ℝ | x ∈ Set.Ioc (0:ℝ) (1/4) ∧ f x ≠ x} = 0)) := by
  intro f hf_meas hf_bdd hf_pack
  refine ⟨QuarterPackingProof.main_inequality hf_meas hf_bdd hf_pack, ?_⟩
  exact ⟨QuarterPackingProof.rigidity_of_eq hf_meas hf_bdd hf_pack, QuarterPackingProof.eq_of_ae_eq⟩
