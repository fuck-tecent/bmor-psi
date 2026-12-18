import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.F05cV2.Poisson

namespace Conjectures.TriangleLogSaving.F05cV2

open Finset Real MeasureTheory
open scoped Topology

noncomputable section

/-- Smooth antiderivative of `W` normalized to transition from `0` on `(-∞, 1]` to `1` on `[2, ∞)`. -/
def etaCut (W : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ r in (1 : ℝ)..s, W r) / (∫ r in (1 : ℝ)..2, W r)

/-- Smooth antitone cutoff `wCut W Q₀ t = etaCut W (2 * Q₀ / t)`. -/
def wCut (W : ℝ → ℝ) (Q₀ : ℝ) (t : ℝ) : ℝ :=
  etaCut W (2 * Q₀ / t)

/-- `m`-fold division of `Φ` by `(-2π v)` for antiderivatives of `phiHat Φ`. -/
def phiDiv (Φ : ℝ → ℝ) (m : ℕ) (v : ℝ) : ℝ :=
  Φ v / (-2 * Real.pi * v) ^ m

lemma integral_W_pos {W : ℝ → ℝ} (hWc : Continuous W)
    (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) :
    0 < ∫ r in (1 : ℝ)..2, W r := by
  obtain ⟨α, β, w₀, hα1, hαβ, hβ2, hw₀, hlb⟩ :=
    exists_pos_interval_of_continuous hWc hWsupp hWpos
  rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have hsub : Set.Icc α β ⊆ Set.Ioc (1 : ℝ) 2 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hle1 : (β - α) * w₀ ≤ ∫ r in Set.Icc α β, W r := by
    have hconst : ∫ _r in Set.Icc α β, w₀ = (β - α) * w₀ := by
      rw [MeasureTheory.setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    rw [← hconst]
    exact MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hWc.continuousOn.integrableOn_Icc measurableSet_Icc hlb
  have hle2 : ∫ r in Set.Icc α β, W r ≤ ∫ r in Set.Ioc (1 : ℝ) 2, W r :=
    MeasureTheory.setIntegral_mono_set
      (hWc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall hW0) (Filter.Eventually.of_forall hsub)
  have hpos : 0 < (β - α) * w₀ := mul_pos (by linarith) hw₀
  linarith

lemma etaCut_hasDerivAt {W : ℝ → ℝ} (hWc : Continuous W) (s : ℝ) :
    HasDerivAt (etaCut W) (W s / (∫ r in (1 : ℝ)..2, W r)) s := by
  unfold etaCut
  have h1 : HasDerivAt (fun t : ℝ => ∫ r in (1 : ℝ)..t, W r) (W s) s :=
    intervalIntegral.integral_hasDerivAt_right (hWc.intervalIntegrable 1 s)
      hWc.stronglyMeasurable.stronglyMeasurableAtFilter hWc.continuousAt
  exact h1.div_const _

lemma etaCut_deriv {W : ℝ → ℝ} (hWc : Continuous W) :
    deriv (etaCut W) = fun s => W s / (∫ r in (1 : ℝ)..2, W r) :=
  funext (fun s => (etaCut_hasDerivAt hWc s).deriv)

lemma etaCut_contDiff {W : ℝ → ℝ} (hW : ∀ n : ℕ, ContDiff ℝ n W) (n : ℕ) :
    ContDiff ℝ n (etaCut W) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous (fun s => (etaCut_hasDerivAt (hW 0).continuous s).differentiableAt)
  | succ k _ =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun s => (etaCut_hasDerivAt (hW 0).continuous s).differentiableAt, by simp, ?_⟩
    rw [etaCut_deriv (hW 0).continuous]
    exact (hW k).div_const _

lemma etaCut_eq_zero_of_le_one {W : ℝ → ℝ} (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    {s : ℝ} (hs : s ≤ 1) : etaCut W s = 0 := by
  unfold etaCut
  have hzero : (∫ r in (1 : ℝ)..s, W r) = 0 := by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hs]
    have hcongr : ∀ r ∈ Set.Ioc s 1, W r = 0 := fun r hr =>
      hWsupp r (fun h => by linarith [h.1, hr.2])
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr, MeasureTheory.integral_zero, neg_zero]
  rw [hzero, zero_div]

lemma etaCut_eq_one_of_ge_two {W : ℝ → ℝ} (hWc : Continuous W)
    (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) {s : ℝ} (hs : 2 ≤ s) :
    etaCut W s = 1 := by
  have hIpos : 0 < ∫ r in (1 : ℝ)..2, W r := integral_W_pos hWc hWsupp hW0 hWpos
  unfold etaCut
  have hsplit : (∫ r in (1 : ℝ)..s, W r) = (∫ r in (1 : ℝ)..2, W r) + ∫ r in (2 : ℝ)..s, W r :=
    (intervalIntegral.integral_add_adjacent_intervals (hWc.intervalIntegrable 1 2)
      (hWc.intervalIntegrable 2 s)).symm
  have htail : (∫ r in (2 : ℝ)..s, W r) = 0 := by
    rw [intervalIntegral.integral_of_le hs]
    have hcongr : ∀ r ∈ Set.Ioc 2 s, W r = 0 := fun r hr =>
      hWsupp r (fun h => by linarith [h.2, hr.1])
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr, MeasureTheory.integral_zero]
  rw [hsplit, htail, add_zero, div_self hIpos.ne']

lemma etaCut_monotone {W : ℝ → ℝ} (hWc : Continuous W)
    (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) :
    Monotone (etaCut W) := by
  have hIpos : 0 < ∫ r in (1 : ℝ)..2, W r := integral_W_pos hWc hWsupp hW0 hWpos
  intro a b hab
  unfold etaCut
  refine div_le_div_of_nonneg_right ?_ hIpos.le
  have hsplit : (∫ r in (1 : ℝ)..b, W r) = (∫ r in (1 : ℝ)..a, W r) + ∫ r in a..b, W r :=
    (intervalIntegral.integral_add_adjacent_intervals (hWc.intervalIntegrable 1 a)
      (hWc.intervalIntegrable a b)).symm
  have hnn : 0 ≤ ∫ r in a..b, W r :=
    intervalIntegral.integral_nonneg hab (fun x _ => hW0 x)
  linarith

lemma etaCut_bounds {W : ℝ → ℝ} (hWc : Continuous W)
    (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) (s : ℝ) :
    0 ≤ etaCut W s ∧ etaCut W s ≤ 1 := by
  have hmono := etaCut_monotone hWc hWsupp hW0 hWpos
  constructor
  · by_cases h : s ≤ 1
    · rw [etaCut_eq_zero_of_le_one hWsupp h]
    · push Not at h
      calc (0 : ℝ) = etaCut W 1 := (etaCut_eq_zero_of_le_one hWsupp le_rfl).symm
        _ ≤ etaCut W s := hmono h.le
  · by_cases h : 2 ≤ s
    · rw [etaCut_eq_one_of_ge_two hWc hWsupp hW0 hWpos h]
    · push Not at h
      calc etaCut W s ≤ etaCut W 2 := hmono h.le
        _ = 1 := etaCut_eq_one_of_ge_two hWc hWsupp hW0 hWpos le_rfl

lemma etaCut_iteratedDeriv_zero_outside {W : ℝ → ℝ} (hW : ∀ n : ℕ, ContDiff ℝ n W)
    (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : s ≤ 1 ∨ 2 ≤ s) :
    iteratedDeriv k (etaCut W) s = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hsucc : iteratedDeriv (m + 1) (etaCut W) =
      iteratedDeriv m (fun t => W t / (∫ r in (1 : ℝ)..2, W r)) := by
    rw [iteratedDeriv_succ', etaCut_deriv (hW 0).continuous]
  rw [hsucc]
  -- By continuity of `iteratedDeriv m (fun t => W t / I)`, it suffices to check on the open sets `(-∞, 1)` and `(2, ∞)`
  have hcont : Continuous (iteratedDeriv m (fun t => W t / (∫ r in (1 : ℝ)..2, W r))) :=
    ((hW m).div_const _).continuous_iteratedDeriv m le_rfl
  have hvan_open : ∀ t : ℝ, (t < 1 ∨ 2 < t) →
      iteratedDeriv m (fun r => W r / (∫ y in (1 : ℝ)..2, W y)) t = 0 := by
    intro t ht
    have hloc : (fun r => W r / (∫ y in (1 : ℝ)..2, W y)) =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
      rcases ht with hlt | hgt
      · filter_upwards [gt_mem_nhds hlt] with r hr
        simp [hWsupp r (fun h => by linarith [h.1])]
      · filter_upwards [lt_mem_nhds hgt] with r hr
        simp [hWsupp r (fun h => by linarith [h.2])]
    rw [hloc.iteratedDeriv_eq m]
    have hzero_id : ∀ r : ℕ, iteratedDeriv r (fun _ : ℝ => (0 : ℝ)) t = 0 := by
      intro r
      induction r with
      | zero => simp
      | succ j ih =>
        rw [iteratedDeriv_succ', show deriv (fun _ : ℝ => (0 : ℝ)) = fun _ : ℝ => (0 : ℝ) from
          funext (fun _ => deriv_const _ _)]
        exact ih
    exact hzero_id m
  rcases hs with hle | hge
  · have htend : Filter.Tendsto (fun n : ℕ => s - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds s) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h0.const_sub s
    have hf : Filter.Tendsto (fun n : ℕ => iteratedDeriv m (fun r => W r / (∫ y in (1 : ℝ)..2, W y))
        (s - 1 / ((n : ℝ) + 1))) Filter.atTop
        (nhds (iteratedDeriv m (fun r => W r / (∫ y in (1 : ℝ)..2, W y)) s)) :=
      (hcont.tendsto s).comp htend
    have hconst : (fun n : ℕ => iteratedDeriv m (fun r => W r / (∫ y in (1 : ℝ)..2, W y))
        (s - 1 / ((n : ℝ) + 1))) = fun _ => 0 := by
      funext n
      exact hvan_open _ (Or.inl (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith))
    rw [hconst] at hf
    exact tendsto_nhds_unique hf tendsto_const_nhds
  · have htend : Filter.Tendsto (fun n : ℕ => s + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds s) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h0.const_add s
    have hf : Filter.Tendsto (fun n : ℕ => iteratedDeriv m (fun r => W r / (∫ y in (1 : ℝ)..2, W y))
        (s + 1 / ((n : ℝ) + 1))) Filter.atTop
        (nhds (iteratedDeriv m (fun r => W r / (∫ y in (1 : ℝ)..2, W y)) s)) :=
      (hcont.tendsto s).comp htend
    have hconst : (fun n : ℕ => iteratedDeriv m (fun r => W r / (∫ y in (1 : ℝ)..2, W y))
        (s + 1 / ((n : ℝ) + 1))) = fun _ => 0 := by
      funext n
      exact hvan_open _ (Or.inr (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith))
    rw [hconst] at hf
    exact tendsto_nhds_unique hf tendsto_const_nhds

lemma etaCut_iteratedDeriv_bound {W : ℝ → ℝ} (hW : ∀ n : ℕ, ContDiff ℝ n W)
    (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, |iteratedDeriv k (etaCut W) s| ≤ C := by
  cases k with
  | zero =>
    refine ⟨1, zero_lt_one, fun s => ?_⟩
    rw [iteratedDeriv_zero]
    have hb := etaCut_bounds (hW 0).continuous hWsupp hW0 hWpos s
    rw [abs_of_nonneg hb.1]
    exact hb.2
  | succ m =>
    have hcont : Continuous (iteratedDeriv (m + 1) (etaCut W)) :=
      (etaCut_contDiff hW (m + 1)).continuous_iteratedDeriv (m + 1) le_rfl
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s => ?_⟩
    by_cases hs : s ∈ Set.Icc (1 : ℝ) 2
    · have hle : |iteratedDeriv (m + 1) (etaCut W) s| ≤ M := by
        simpa [Real.norm_eq_abs] using hM s hs
      exact hle.trans (le_max_left _ _)
    · have hout : s ≤ 1 ∨ 2 ≤ s := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hs
        rcases hs with h | h
        · exact Or.inl h.le
        · exact Or.inr h.le
      rw [etaCut_iteratedDeriv_zero_outside hW hWsupp (by omega) hout, abs_zero]
      exact le_trans zero_le_one (le_max_right _ _)

lemma wCut_eq_one {W : ℝ → ℝ} (hWc : Continuous W)
    (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x)
    {Q₀ t : ℝ} (ht : 0 < t) (htQ : t ≤ Q₀) : wCut W Q₀ t = 1 := by
  unfold wCut
  refine etaCut_eq_one_of_ge_two hWc hWsupp hW0 hWpos ?_
  rw [le_div_iff₀ ht]; linarith

lemma wCut_eq_zero {W : ℝ → ℝ} (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    {Q₀ t : ℝ} (ht : 0 < t) (htQ : 2 * Q₀ ≤ t) : wCut W Q₀ t = 0 := by
  unfold wCut
  refine etaCut_eq_zero_of_le_one hWsupp ?_
  rw [div_le_one ht]; linarith

lemma wCut_antitone_pos {W : ℝ → ℝ} (hWc : Continuous W)
    (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x)
    {Q₀ t1 t2 : ℝ} (hQ : 0 ≤ Q₀) (ht1 : 0 < t1) (h12 : t1 ≤ t2) :
    wCut W Q₀ t2 ≤ wCut W Q₀ t1 := by
  unfold wCut
  refine etaCut_monotone hWc hWsupp hW0 hWpos ?_
  exact div_le_div_of_nonneg_left (by linarith) ht1 h12

lemma wCut_bounds {W : ℝ → ℝ} (hWc : Continuous W)
    (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) (Q₀ t : ℝ) :
    0 ≤ wCut W Q₀ t ∧ wCut W Q₀ t ≤ 1 :=
  etaCut_bounds hWc hWsupp hW0 hWpos (2 * Q₀ / t)

/-- Smooth truncation of `F N x` with weights `wCut W Q₀ q` on `2 ≤ q ≤ 2 Q₀`. -/
lemma smooth_trunc_F {Φ W : ℝ → ℝ} (hΦc : Continuous Φ)
    (hΦsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (hWc : Continuous W) (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N Q₀ : ℕ) (x : ℝ), 1 ≤ N → 2 ≤ Q₀ →
      ‖(∑ n ∈ Finset.Icc 1 (2 * N), ((Φ ((n : ℝ) / (N : ℝ)) * (singS n - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ))) -
        ∑ p ∈ indexPair 2 (2 * Q₀), (wCut W (Q₀ : ℝ) (p.1 : ℝ) : ℂ) * termP Φ N p.1 p.2 x‖ ≤
        C * (N : ℝ) ^ 2 / (Q₀ : ℝ) := by
  obtain ⟨MΦ, hMΦ⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hΦc.continuousOn
  let M : ℝ := max MΦ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΦb : ∀ y : ℝ, |Φ y| ≤ M := by
    intro y
    by_cases hy : y ∈ Set.Icc (1 : ℝ) 2
    · have hle : |Φ y| ≤ MΦ := by simpa [Real.norm_eq_abs] using hMΦ y hy
      exact hle.trans (le_max_left _ _)
    · have h0 : Φ y = 0 := hΦsupp y (fun h => hy ⟨h.1.le, h.2.le⟩)
      rw [h0, abs_zero]; exact hMpos.le
  refine ⟨32 * Real.exp 3 * M, by positivity, ?_⟩
  intro N Q₀ x hN hQ₀
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hQ0 : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (show 0 < Q₀ by omega)
  let Fval : ℂ := ∑ n ∈ Finset.Icc 1 (2 * N), ((Φ ((n : ℝ) / (N : ℝ)) * (singS n - 1) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ))
  -- Sharp truncation bound for every `B ≥ Q₀`:
  have hsharp : ∀ B : ℕ, Q₀ ≤ B →
      ‖Fval - blockSum Φ N 2 B x‖ ≤ 32 * Real.exp 3 * M * (N : ℝ) ^ 2 / (Q₀ : ℝ) := by
    intro B hB
    have hB1 : 1 ≤ B := by omega
    have hB0 : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
    have hBQ : (Q₀ : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hswap : blockSum Φ N 2 B x =
        ∑ n ∈ Finset.Icc 1 (2 * N),
          (Φ ((n : ℝ) / (N : ℝ)) : ℂ) *
            (∑ q ∈ Finset.Icc 2 B, (coeffA q : ℂ) * ramaNeg q n) *
            Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ)) := by
      unfold blockSum termP indexPair
      have hgrp : ∀ g : ℕ × ℕ → ℂ,
          (∑ p ∈ ((Finset.Icc 2 B) ×ˢ Finset.range B).filter
            (fun p => 0 < p.2 ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1), g p) =
          ∑ q ∈ Finset.Icc 2 B, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), g (q, r) := by
        intro g
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl (fun q hq => ?_)
        have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
        have hqB : q ≤ B := (Finset.mem_Icc.mp hq).2
        rw [Finset.sum_filter]
        have hsplit : (∑ r ∈ Finset.range B, if 0 < r ∧ r < q ∧ Nat.Coprime r q then g (q, r) else 0) =
            ∑ r ∈ Finset.range q, if 0 < r ∧ r < q ∧ Nat.Coprime r q then g (q, r) else 0 := by
          symm
          refine Finset.sum_subset (Finset.range_mono hqB) (fun r _ hr => ?_)
          rw [Finset.mem_range] at hr
          exact ite_eq_right_iff.mpr (fun h => absurd h.2.1 hr)
        rw [hsplit]
        refine Finset.sum_congr rfl (fun r hr => ?_)
        have hrq : r < q := Finset.mem_range.mp hr
        by_cases hrc : Nat.Coprime r q
        · have hr0 : 0 < r := by
            by_contra h0
            have hr0' : r = 0 := by omega
            subst hr0'
            rw [Nat.coprime_zero_left] at hrc
            omega
          simp [hr0, hrq]
        · simp [hrc]
      rw [hgrp]
      trans (∑ q ∈ Finset.Icc 2 B, ∑ n ∈ Finset.Icc 1 (2 * N),
          (Φ ((n : ℝ) / (N : ℝ)) : ℂ) * ((coeffA q : ℂ) * ramaNeg q n) *
            Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ)))
      · refine Finset.sum_congr rfl (fun q _ => ?_)
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        unfold ramaNeg
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * (x - (r : ℝ) / (q : ℝ)) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * (-(r : ℝ) / (q : ℝ)) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hexp]
        ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
    rw [hswap]
    have hsub : Fval - (∑ n ∈ Finset.Icc 1 (2 * N),
        (Φ ((n : ℝ) / (N : ℝ)) : ℂ) *
          (∑ q ∈ Finset.Icc 2 B, (coeffA q : ℂ) * ramaNeg q n) *
          Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ))) =
      ∑ n ∈ Finset.Icc 1 (2 * N),
        (Φ ((n : ℝ) / (N : ℝ)) : ℂ) *
          (((singS n - 1 : ℝ) : ℂ) - ∑ q ∈ Finset.Icc 2 B, (coeffA q : ℂ) * ramaNeg q n) *
          Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ)) := by
      unfold Fval
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      push_cast; ring
    rw [hsub]
    have hterm : ∀ n ∈ Finset.Icc 1 (2 * N),
        ‖(Φ ((n : ℝ) / (N : ℝ)) : ℂ) *
          (((singS n - 1 : ℝ) : ℂ) - ∑ q ∈ Finset.Icc 2 B, (coeffA q : ℂ) * ramaNeg q n) *
          Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ))‖ ≤
          M * (8 * Real.exp 3 * (N : ℝ) / (Q₀ : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn2N : n ≤ 2 * N := (Finset.mem_Icc.mp hn).2
      have hss := singular_series_eq_tsum hn1
      have hsum_norm : Summable (fun q : ℕ => ‖(coeffA q : ℂ) * ramaNeg q n‖) := hss.1
      have hsum_c : Summable (fun q : ℕ => (coeffA q : ℂ) * ramaNeg q n) := hsum_norm.of_norm
      have htail_eq : ((singS n - 1 : ℝ) : ℂ) - ∑ q ∈ Finset.Icc 2 B, (coeffA q : ℂ) * ramaNeg q n =
          ∑' q : ℕ, if B < q then (coeffA q : ℂ) * ramaNeg q n else 0 := by
        rw [hss.2]
        have hfin : ∑ q ∈ Finset.Icc 2 B, (coeffA q : ℂ) * ramaNeg q n =
            ∑ q ∈ Finset.range (B + 1), (coeffA q : ℂ) * ramaNeg q n := by
          refine Finset.sum_subset (fun q hq => by
            simp only [Finset.mem_Icc, Finset.mem_range] at hq ⊢; omega) (fun q hq hnot => ?_)
          simp only [Finset.mem_range, Finset.mem_Icc] at hq hnot
          have hqlt : q < 2 := by omega
          have h0 : coeffA q = 0 := by unfold coeffA; simp [show ¬ 2 ≤ q by omega]
          simp [h0]
        rw [hfin]
        have hsplit := (hsum_c.sum_add_tsum_compl (s := Finset.range (B + 1))).symm
        have hcomp : (∑' q : ↑((Finset.range (B + 1) : Set ℕ)ᶜ), (coeffA q.1 : ℂ) * ramaNeg q.1 n) =
            ∑' q : ℕ, if B < q then (coeffA q : ℂ) * ramaNeg q n else 0 := by
          rw [← tsum_subtype_eq_of_support_subset (s := (Finset.range (B + 1) : Set ℕ)ᶜ)
            (f := fun q => if B < q then (coeffA q : ℂ) * ramaNeg q n else 0)]
          · refine tsum_congr (fun q => ?_)
            have hqB : B < q.1 := by
              have hmem := q.2
              simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range] at hmem
              omega
            simp [hqB]
          · intro q hq
            simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hq
            simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range]
            rcases hq with ⟨hqB, _⟩
            omega
        rw [← hcomp]
        linear_combination hsplit
      have htail_norm : ‖((singS n - 1 : ℝ) : ℂ) - ∑ q ∈ Finset.Icc 2 B, (coeffA q : ℂ) * ramaNeg q n‖ ≤
          8 * Real.exp 3 * (N : ℝ) / (Q₀ : ℝ) := by
        rw [htail_eq]
        have hs1 : Summable (fun q : ℕ => ‖if B < q then (coeffA q : ℂ) * ramaNeg q n else 0‖) := by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hsum_norm
          split_ifs
          · exact le_rfl
          · rw [norm_zero]; exact norm_nonneg _
        have htail_a := summable_coeffA_and_tail B hB1
        have hle1 : ‖∑' q : ℕ, if B < q then (coeffA q : ℂ) * ramaNeg q n else 0‖ ≤
            ∑' q : ℕ, ‖if B < q then (coeffA q : ℂ) * ramaNeg q n else 0‖ :=
          norm_tsum_le_tsum_norm hs1
        have hle2 : (∑' q : ℕ, ‖if B < q then (coeffA q : ℂ) * ramaNeg q n else 0‖) ≤
            ∑' q : ℕ, (if B < q then coeffA q else 0) * (2 * (N : ℝ)) := by
          refine hs1.tsum_le_tsum (fun q => ?_) ((htail_a.1.indicator {q | B < q}).mul_right (2 * (N : ℝ)) |>.congr (fun q => by
            by_cases h : B < q <;> simp [Set.indicator, h]))
          by_cases hqB : B < q
          · simp only [hqB, ite_true, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (coeffA_nonneg q)]
            unfold coeffA
            split_ifs with hq2
            · have hrn := ramaNeg_norm_le hq2.2 hn1
              have hnR : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn2N
              exact mul_le_mul_of_nonneg_left (hrn.trans hnR) (by positivity)
            · simp
          · simp [hqB]
        rw [tsum_mul_right] at hle2
        calc ‖∑' q : ℕ, if B < q then (coeffA q : ℂ) * ramaNeg q n else 0‖
            ≤ (∑' q : ℕ, if B < q then coeffA q else 0) * (2 * (N : ℝ)) := hle1.trans hle2
          _ ≤ (4 * Real.exp 3 / (B : ℝ)) * (2 * (N : ℝ)) :=
              mul_le_mul_of_nonneg_right htail_a.2 (by positivity)
          _ ≤ (4 * Real.exp 3 / (Q₀ : ℝ)) * (2 * (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hQ0 hBQ) (by positivity)
          _ = 8 * Real.exp 3 * (N : ℝ) / (Q₀ : ℝ) := by ring
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_I_mul_ofReal, mul_one]
      exact mul_le_mul (hΦb _) htail_norm (norm_nonneg _) hMpos.le
    calc ‖∑ n ∈ Finset.Icc 1 (2 * N),
            (Φ ((n : ℝ) / (N : ℝ)) : ℂ) *
              (((singS n - 1 : ℝ) : ℂ) - ∑ q ∈ Finset.Icc 2 B, (coeffA q : ℂ) * ramaNeg q n) *
              Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ))‖
        ≤ ∑ n ∈ Finset.Icc 1 (2 * N),
            ‖(Φ ((n : ℝ) / (N : ℝ)) : ℂ) *
              (((singS n - 1 : ℝ) : ℂ) - ∑ q ∈ Finset.Icc 2 B, (coeffA q : ℂ) * ramaNeg q n) *
              Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 (2 * N), M * (8 * Real.exp 3 * (N : ℝ) / (Q₀ : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 (2 * N)).card : ℝ) * (M * (8 * Real.exp 3 * (N : ℝ) / (Q₀ : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * (N : ℝ)) * (M * (8 * Real.exp 3 * (N : ℝ) / (Q₀ : ℝ))) := by
          rw [Nat.card_Icc]; push_cast; ring
      _ ≤ 32 * Real.exp 3 * M * (N : ℝ) ^ 2 / (Q₀ : ℝ) := by
          have hnn : 0 ≤ Real.exp 3 * M * (N : ℝ) ^ 2 / (Q₀ : ℝ) := by positivity
          have : 2 * (N : ℝ) * (M * (8 * Real.exp 3 * (N : ℝ) / (Q₀ : ℝ))) =
              16 * (Real.exp 3 * M * (N : ℝ) ^ 2 / (Q₀ : ℝ)) := by ring
          have : 32 * Real.exp 3 * M * (N : ℝ) ^ 2 / (Q₀ : ℝ) =
              32 * (Real.exp 3 * M * (N : ℝ) ^ 2 / (Q₀ : ℝ)) := by ring
          linarith
  -- Now average `blockSum Φ N 2 B x` over `B ∈ Icc Q₀ (2 * Q₀)` with weights `p B = wCut B - wCut (B + 1)`
  let pwt : ℕ → ℝ := fun B => wCut W (Q₀ : ℝ) (B : ℝ) - wCut W (Q₀ : ℝ) ((B + 1 : ℕ) : ℝ)
  have hpwt_nn : ∀ B ∈ Finset.Icc Q₀ (2 * Q₀), 0 ≤ pwt B := by
    intro B hB
    have hBQ : Q₀ ≤ B := (Finset.mem_Icc.mp hB).1
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    unfold pwt
    have hle := wCut_antitone_pos hWc hWsupp hW0 hWpos hQ0.le hBpos
      (show (B : ℝ) ≤ ((B + 1 : ℕ) : ℝ) by push_cast; linarith)
    linarith
  have htele : ∀ A1 A2 : ℕ, A1 ≤ A2 →
      (∑ B ∈ Finset.Icc A1 A2, pwt B) =
        wCut W (Q₀ : ℝ) (A1 : ℝ) - wCut W (Q₀ : ℝ) ((A2 + 1 : ℕ) : ℝ) := by
    intro A1 A2 hle
    induction A2 with
    | zero =>
      have : A1 = 0 := by omega
      subst this; simp [pwt]
    | succ k ih =>
      by_cases hk : A1 = k + 1
      · subst hk; simp [pwt]
      · rw [Finset.sum_Icc_succ_top hle, ih (by omega)]
        unfold pwt; ring
  have hpwt_sum : ∑ B ∈ Finset.Icc Q₀ (2 * Q₀), pwt B = 1 := by
    rw [htele Q₀ (2 * Q₀) (by omega)]
    rw [wCut_eq_one hWc hWsupp hW0 hWpos hQ0 le_rfl,
      wCut_eq_zero hWsupp (by positivity : (0 : ℝ) < ((2 * Q₀ + 1 : ℕ) : ℝ)) (by push_cast; linarith)]
    ring
  have havg_eq : (∑ B ∈ Finset.Icc Q₀ (2 * Q₀), (pwt B : ℂ) * blockSum Φ N 2 B x) =
      ∑ p ∈ indexPair 2 (2 * Q₀), (wCut W (Q₀ : ℝ) (p.1 : ℝ) : ℂ) * termP Φ N p.1 p.2 x := by
    have hstep : ∀ B ∈ Finset.Icc Q₀ (2 * Q₀),
        blockSum Φ N 2 B x =
          ∑ p ∈ indexPair 2 (2 * Q₀), if p.1 ≤ B then termP Φ N p.1 p.2 x else 0 := by
      intro B hB
      have hB2Q : B ≤ 2 * Q₀ := (Finset.mem_Icc.mp hB).2
      unfold blockSum
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [indexPair, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      constructor
      · intro h; exact ⟨⟨⟨⟨h.1.1.1, h.1.1.2.trans hB2Q⟩, lt_of_lt_of_le h.1.2 hB2Q⟩, h.2⟩, h.1.1.2⟩
      · intro h; exact ⟨⟨⟨h.1.1.1.1, h.2⟩, lt_of_lt_of_le h.1.2.2.1 h.2⟩, h.1.2⟩
    trans (∑ B ∈ Finset.Icc Q₀ (2 * Q₀), ∑ p ∈ indexPair 2 (2 * Q₀),
        (pwt B : ℂ) * (if p.1 ≤ B then termP Φ N p.1 p.2 x else 0))
    · refine Finset.sum_congr rfl (fun B hB => ?_)
      rw [hstep B hB, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hp2 : 2 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
      have hp2Q : p.1 ≤ 2 * Q₀ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
      have hfil : (∑ B ∈ Finset.Icc Q₀ (2 * Q₀), (pwt B : ℂ) * (if p.1 ≤ B then termP Φ N p.1 p.2 x else 0)) =
          ((∑ B ∈ Finset.Icc (max p.1 Q₀) (2 * Q₀), pwt B : ℝ) : ℂ) * termP Φ N p.1 p.2 x := by
        have h1 : (∑ B ∈ Finset.Icc Q₀ (2 * Q₀), (pwt B : ℂ) * (if p.1 ≤ B then termP Φ N p.1 p.2 x else 0)) =
            ∑ B ∈ (Finset.Icc Q₀ (2 * Q₀)).filter (fun B => p.1 ≤ B), (pwt B : ℂ) * termP Φ N p.1 p.2 x := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun B _ => ?_)
          split_ifs <;> simp
        have hset : (Finset.Icc Q₀ (2 * Q₀)).filter (fun B => p.1 ≤ B) = Finset.Icc (max p.1 Q₀) (2 * Q₀) := by
          ext B; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [h1, hset, ← Finset.sum_mul]
        push_cast; rfl
      rw [hfil, htele (max p.1 Q₀) (2 * Q₀) (by omega),
        wCut_eq_zero hWsupp (by positivity : (0 : ℝ) < ((2 * Q₀ + 1 : ℕ) : ℝ)) (by push_cast; linarith),
        sub_zero]
      congr 2
      by_cases hle : p.1 ≤ Q₀
      · rw [max_eq_right hle, wCut_eq_one hWc hWsupp hW0 hWpos hQ0 le_rfl,
          wCut_eq_one hWc hWsupp hW0 hWpos (by exact_mod_cast (show 0 < p.1 by omega)) (by exact_mod_cast hle)]
      · rw [max_eq_left (by omega)]
  have hdiff : Fval - ∑ p ∈ indexPair 2 (2 * Q₀), (wCut W (Q₀ : ℝ) (p.1 : ℝ) : ℂ) * termP Φ N p.1 p.2 x =
      ∑ B ∈ Finset.Icc Q₀ (2 * Q₀), (pwt B : ℂ) * (Fval - blockSum Φ N 2 B x) := by
    rw [← havg_eq]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsumC : (∑ B ∈ Finset.Icc Q₀ (2 * Q₀), (pwt B : ℂ)) = 1 := by
      exact_mod_cast hpwt_sum
    rw [hsumC, one_mul]
  rw [hdiff]
  calc ‖∑ B ∈ Finset.Icc Q₀ (2 * Q₀), (pwt B : ℂ) * (Fval - blockSum Φ N 2 B x)‖
      ≤ ∑ B ∈ Finset.Icc Q₀ (2 * Q₀), ‖(pwt B : ℂ) * (Fval - blockSum Φ N 2 B x)‖ := norm_sum_le _ _
    _ ≤ ∑ B ∈ Finset.Icc Q₀ (2 * Q₀), pwt B * (32 * Real.exp 3 * M * (N : ℝ) ^ 2 / (Q₀ : ℝ)) := by
        refine Finset.sum_le_sum (fun B hB => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpwt_nn B hB)]
        exact mul_le_mul_of_nonneg_left (hsharp B (Finset.mem_Icc.mp hB).1) (hpwt_nn B hB)
    _ = (∑ B ∈ Finset.Icc Q₀ (2 * Q₀), pwt B) * (32 * Real.exp 3 * M * (N : ℝ) ^ 2 / (Q₀ : ℝ)) :=
        (Finset.sum_mul _ _ _).symm
    _ = 32 * Real.exp 3 * M * (N : ℝ) ^ 2 / (Q₀ : ℝ) := by rw [hpwt_sum, one_mul]

lemma phiDiv_supp {Φ : ℝ → ℝ} (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (m : ℕ) (x : ℝ) (hx : x ∉ Set.Ioo (1 : ℝ) 2) : phiDiv Φ m x = 0 := by
  unfold phiDiv
  rw [hsupp x hx, zero_div]

lemma phiDiv_contDiff {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) (m n : ℕ) :
    ContDiff ℝ n (phiDiv Φ m) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 1 / 2 < x
  · unfold phiDiv
    have hden : (-2 * Real.pi * x) ^ m ≠ 0 := by
      refine pow_ne_zero m ?_
      have := Real.pi_pos
      nlinarith
    exact (hΦ n).contDiffAt.div (((contDiffAt_const.mul contDiffAt_id).pow m)) hden
  · have hloc : phiDiv Φ m =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds (show x < 3 / 4 by linarith)] with t ht
      exact phiDiv_supp hsupp m t (fun h => by linarith [h.1])
    exact contDiffAt_const.congr_of_eventuallyEq hloc

lemma phiHat_phiDiv_hasDerivAt {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0) (m : ℕ) (u : ℝ) :
    HasDerivAt (fun s : ℝ => (-Complex.I) * phiHat (phiDiv Φ (m + 1)) s)
      (phiHat (phiDiv Φ m) u) u := by
  let F : ℝ → ℝ → ℂ := fun s v =>
    (phiDiv Φ (m + 1) v : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (v : ℂ))
  let F' : ℝ → ℝ → ℂ := fun s v =>
    Complex.I * ((phiDiv Φ m v : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (v : ℂ)))
  have hFm_cont : Continuous (fun v : ℝ => (phiDiv Φ m v : ℂ)) :=
    Complex.continuous_ofReal.comp (phiDiv_contDiff hΦ hsupp m 0).continuous
  have hFm_cs : HasCompactSupport (fun v : ℝ => (phiDiv Φ m v : ℂ)) :=
    phi_hasCompactSupport (phiDiv_supp hsupp m)
  have hFm1_cont : Continuous (fun v : ℝ => (phiDiv Φ (m + 1) v : ℂ)) :=
    Complex.continuous_ofReal.comp (phiDiv_contDiff hΦ hsupp (m + 1) 0).continuous
  have hFm1_cs : HasCompactSupport (fun v : ℝ => (phiDiv Φ (m + 1) v : ℂ)) :=
    phi_hasCompactSupport (phiDiv_supp hsupp (m + 1))
  have hbound_int : Integrable (fun v : ℝ => ‖(phiDiv Φ m v : ℂ)‖) :=
    (hFm_cont.integrable_of_hasCompactSupport hFm_cs).norm
  have hmeasF : ∀ᶠ s in nhds u, AEStronglyMeasurable (F s) volume :=
    Filter.Eventually.of_forall (fun s => by
      have hc : Continuous (F s) := by unfold F; exact hFm1_cont.mul (by fun_prop)
      exact hc.aestronglyMeasurable)
  have hintFu : Integrable (F u) volume := by
    have hc : Continuous (F u) := by unfold F; exact hFm1_cont.mul (by fun_prop)
    have hcs : HasCompactSupport (F u) := hFm1_cs.mul_right
    exact hc.integrable_of_hasCompactSupport hcs
  have hmeasF' : AEStronglyMeasurable (F' u) volume := by
    have hc : Continuous (F' u) := by unfold F'; exact continuous_const.mul (hFm_cont.mul (by fun_prop))
    exact hc.aestronglyMeasurable
  have hbound : ∀ᵐ v ∂volume, ∀ s ∈ Metric.ball u 1, ‖F' s v‖ ≤ ‖(phiDiv Φ m v : ℂ)‖ := by
    refine Filter.Eventually.of_forall (fun v s _ => ?_)
    unfold F'
    rw [norm_mul, Complex.norm_I, one_mul, norm_mul]
    have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (v : ℂ))‖ = 1 := by
      have : -2 * Real.pi * Complex.I * (s : ℂ) * (v : ℂ) =
          Complex.I * ((-2 * Real.pi * s * v : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_exp_I_mul_ofReal]
    rw [hexp, mul_one]
  have hdiff : ∀ᵐ v ∂volume, ∀ s ∈ Metric.ball u 1, HasDerivAt (fun r => F r v) (F' s v) s := by
    refine Filter.Eventually.of_forall (fun v s _ => ?_)
    have he1 : HasDerivAt (fun r : ℝ => -2 * Real.pi * Complex.I * (r : ℂ) * (v : ℂ))
        (-2 * Real.pi * Complex.I * (v : ℂ)) s := by
      have h := ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-2 * Real.pi * Complex.I)).mul_const (v : ℂ)
      simpa using h
    have he2 : HasDerivAt (fun r : ℝ => F r v)
        ((phiDiv Φ (m + 1) v : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (v : ℂ)) *
          (-2 * Real.pi * Complex.I * (v : ℂ)))) s :=
      (he1.cexp).const_mul (phiDiv Φ (m + 1) v : ℂ)
    convert he2 using 1
    unfold F' phiDiv
    by_cases hv : v ∈ Set.Ioo (1 : ℝ) 2
    · have hv0 : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hv.1])
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      rw [pow_succ]
      push_cast
      field_simp [hv0, hpi0]
    · simp [hsupp v hv]
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u zero_lt_one)
    hmeasF hintFu hmeasF' hbound hbound_int hdiff).2
  have hd_mul := hd.const_mul (-Complex.I)
  have hlhs : (fun s => (-Complex.I) * ∫ v : ℝ, F s v) =
      fun s => (-Complex.I) * phiHat (phiDiv Φ (m + 1)) s := rfl
  rw [hlhs] at hd_mul
  convert hd_mul using 1
  unfold F' phiHat
  rw [integral_const_mul, ← mul_assoc]
  have hi : (-Complex.I) * Complex.I = 1 := by simp
  rw [hi, one_mul]

/-- Repeated integration by parts for `∫_A^B etaCut W (c₀ + c₁ * u) * phiHat Φ u`. -/
lemma ibp_eta_phiHat {Φ W : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hΦsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (hW : ∀ n : ℕ, ContDiff ℝ n W) (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c₀ c₁ A B : ℝ), 0 < c₁ → A ≤ B →
      c₀ + c₁ * A ≤ 1 → 2 ≤ c₀ + c₁ * B →
      ‖∫ u in A..B, (etaCut W (c₀ + c₁ * u) : ℂ) * phiHat Φ u‖ ≤
        ‖phiHat (phiDiv Φ 1) B‖ + C * c₁ ^ m := by
  obtain ⟨CW, hCW, hWb⟩ := etaCut_iteratedDeriv_bound hW hWsupp hW0 hWpos m
  obtain ⟨CΦ, hCΦ, hΦb⟩ := phiHat_decay (phiDiv_contDiff hΦ hΦsupp m) (phiDiv_supp hΦsupp m) 2
  refine ⟨CW * CΦ * Real.pi, by positivity, ?_⟩
  intro c₀ c₁ A B hc₁ hAB hA hB
  have hiter_cd : ∀ (r : ℕ) (g : ℝ → ℝ), (∀ n : ℕ, ContDiff ℝ n g) →
      ∀ n : ℕ, ContDiff ℝ n (iteratedDeriv r g) := by
    intro r
    induction r with
    | zero => intro g hg n; simpa using hg n
    | succ j ih =>
      intro g hg n
      rw [iteratedDeriv_succ']
      refine ih (deriv g) (fun k => ?_) n
      have hk : ContDiff ℝ ((↑k : WithTop ℕ∞) + 1) g := by
        rw [← Nat.cast_succ]; exact hg (k + 1)
      exact (contDiff_succ_iff_deriv.mp hk).2.2
  have hpd0 : phiDiv Φ 0 = Φ := by
    ext v; unfold phiDiv
    by_cases hv : v ∈ Set.Ioo (1 : ℝ) 2
    · simp
    · simp [hΦsupp v hv]
  -- Step 1: one IBP from k=0 to k=1
  have hstep0 : (∫ u in A..B, (etaCut W (c₀ + c₁ * u) : ℂ) * phiHat Φ u) =
      (-Complex.I) * phiHat (phiDiv Φ 1) B -
      (c₁ : ℂ) * ∫ u in A..B, ((iteratedDeriv 1 (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) *
        ((-Complex.I) * phiHat (phiDiv Φ 1) u) := by
    let ufn : ℝ → ℂ := fun u => (etaCut W (c₀ + c₁ * u) : ℂ)
    let ufn' : ℝ → ℂ := fun u => (c₁ : ℂ) * ((iteratedDeriv 1 (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ)
    let vfn : ℝ → ℂ := fun u => (-Complex.I) * phiHat (phiDiv Φ 1) u
    let vfn' : ℝ → ℂ := fun u => phiHat Φ u
    have hu : ∀ x ∈ Set.uIcc A B, HasDerivAt ufn (ufn' x) x := by
      intro x _
      have haff : HasDerivAt (fun t : ℝ => c₀ + c₁ * t) c₁ x := by
        simpa using ((hasDerivAt_id x).const_mul c₁).const_add c₀
      have heta : HasDerivAt (etaCut W) (iteratedDeriv 1 (etaCut W) (c₀ + c₁ * x)) (c₀ + c₁ * x) := by
        rw [iteratedDeriv_one]
        exact ((etaCut_contDiff hW 1).differentiable (by simp) _).hasDerivAt
      have hc := (heta.comp x haff).ofReal_comp
      convert hc using 1
      · ext y; simp [ufn]
      · unfold ufn'; push_cast; ring
    have hv : ∀ x ∈ Set.uIcc A B, HasDerivAt vfn (vfn' x) x := by
      intro x _
      simpa [vfn, vfn', hpd0] using phiHat_phiDiv_hasDerivAt hΦ hΦsupp 0 x
    have hu'c : Continuous ufn' := by
      unfold ufn'
      exact continuous_const.mul (Complex.continuous_ofReal.comp
        (((etaCut_contDiff hW 1).continuous_iteratedDeriv 1 le_rfl).comp (by fun_prop)))
    have hv'c : Continuous vfn' := phiHat_continuous hΦ hΦsupp
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (hu'c.intervalIntegrable A B) (hv'c.intervalIntegrable A B)
    have hA0 : ufn A = 0 := by
      unfold ufn; rw [etaCut_eq_zero_of_le_one hWsupp hA]; simp
    have hB1 : ufn B = 1 := by
      unfold ufn; rw [etaCut_eq_one_of_ge_two (hW 0).continuous hWsupp hW0 hWpos hB]; simp
    rw [hB1, hA0, one_mul, zero_mul, sub_zero] at hibp
    rw [hibp]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext u; unfold ufn' vfn; ring
  -- Step 2: inductive shift from k ≥ 1 to k + 1 with ZERO boundary terms
  have hshift : ∀ k : ℕ, 1 ≤ k →
      ‖∫ u in A..B, ((iteratedDeriv k (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) * phiHat (phiDiv Φ k) u‖ =
      c₁ * ‖∫ u in A..B, ((iteratedDeriv (k + 1) (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) *
        phiHat (phiDiv Φ (k + 1)) u‖ := by
    intro k hk
    let ufn : ℝ → ℂ := fun u => ((iteratedDeriv k (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ)
    let ufn' : ℝ → ℂ := fun u => (c₁ : ℂ) * ((iteratedDeriv (k + 1) (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ)
    let vfn : ℝ → ℂ := fun u => (-Complex.I) * phiHat (phiDiv Φ (k + 1)) u
    let vfn' : ℝ → ℂ := fun u => phiHat (phiDiv Φ k) u
    have hu : ∀ x ∈ Set.uIcc A B, HasDerivAt ufn (ufn' x) x := by
      intro x _
      have haff : HasDerivAt (fun t : ℝ => c₀ + c₁ * t) c₁ x := by
        simpa using ((hasDerivAt_id x).const_mul c₁).const_add c₀
      have heta : HasDerivAt (iteratedDeriv k (etaCut W))
          (iteratedDeriv (k + 1) (etaCut W) (c₀ + c₁ * x)) (c₀ + c₁ * x) := by
        rw [show iteratedDeriv (k + 1) (etaCut W) (c₀ + c₁ * x) =
            deriv (iteratedDeriv k (etaCut W)) (c₀ + c₁ * x) from
          congr_fun (iteratedDeriv_succ (n := k) (f := etaCut W)) _]
        have hcd : ContDiff ℝ (1 : ℕ) (iteratedDeriv k (etaCut W)) :=
          hiter_cd k (etaCut W) (etaCut_contDiff hW) 1
        exact (hcd.differentiable (by simp) _).hasDerivAt
      have hc := (heta.comp x haff).ofReal_comp
      convert hc using 1
      · ext y; simp [ufn]
      · unfold ufn'; push_cast; ring
    have hv : ∀ x ∈ Set.uIcc A B, HasDerivAt vfn (vfn' x) x :=
      fun x _ => phiHat_phiDiv_hasDerivAt hΦ hΦsupp k x
    have hu'c : Continuous ufn' := by
      unfold ufn'
      exact continuous_const.mul (Complex.continuous_ofReal.comp
        (((etaCut_contDiff hW (k + 1)).continuous_iteratedDeriv (k + 1) le_rfl).comp (by fun_prop)))
    have hv'c : Continuous vfn' :=
      phiHat_continuous (phiDiv_contDiff hΦ hΦsupp k) (phiDiv_supp hΦsupp k)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (hu'c.intervalIntegrable A B) (hv'c.intervalIntegrable A B)
    have hA0 : ufn A = 0 := by
      unfold ufn; rw [etaCut_iteratedDeriv_zero_outside hW hWsupp hk (Or.inl hA)]; simp
    have hB0 : ufn B = 0 := by
      unfold ufn; rw [etaCut_iteratedDeriv_zero_outside hW hWsupp hk (Or.inr hB)]; simp
    rw [hB0, hA0, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
    have heq : (∫ u in A..B, ufn' u * vfn u) =
        ((c₁ : ℂ) * (-Complex.I)) * ∫ u in A..B, ((iteratedDeriv (k + 1) (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) *
          phiHat (phiDiv Φ (k + 1)) u := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext u; unfold ufn' vfn; ring
    change ‖∫ u in A..B, ufn u * vfn' u‖ = _
    rw [hibp, norm_neg, heq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc₁, norm_neg, Complex.norm_I, mul_one]
  -- Apply hshift (m - 1) times by induction
  have hind : ∀ r : ℕ,
      ‖∫ u in A..B, ((iteratedDeriv 1 (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) * phiHat (phiDiv Φ 1) u‖ =
      c₁ ^ r * ‖∫ u in A..B, ((iteratedDeriv (1 + r) (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) *
        phiHat (phiDiv Φ (1 + r)) u‖ := by
    intro r
    induction r with
    | zero => simp
    | succ j ih =>
      rw [ih, hshift (1 + j) (by omega), pow_succ]
      have : 1 + (j + 1) = 1 + j + 1 := by omega
      rw [this]; ring
  have h1m : 1 + (m - 1) = m := by omega
  have hnorm_step0 : ‖∫ u in A..B, (etaCut W (c₀ + c₁ * u) : ℂ) * phiHat Φ u‖ ≤
      ‖phiHat (phiDiv Φ 1) B‖ +
      c₁ * ‖∫ u in A..B, ((iteratedDeriv 1 (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) * phiHat (phiDiv Φ 1) u‖ := by
    rw [hstep0]
    calc ‖(-Complex.I) * phiHat (phiDiv Φ 1) B -
          (c₁ : ℂ) * ∫ u in A..B, ((iteratedDeriv 1 (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) *
            ((-Complex.I) * phiHat (phiDiv Φ 1) u)‖
        ≤ ‖(-Complex.I) * phiHat (phiDiv Φ 1) B‖ +
          ‖(c₁ : ℂ) * ∫ u in A..B, ((iteratedDeriv 1 (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) *
            ((-Complex.I) * phiHat (phiDiv Φ 1) u)‖ := norm_sub_le _ _
      _ = ‖phiHat (phiDiv Φ 1) B‖ +
          c₁ * ‖∫ u in A..B, ((iteratedDeriv 1 (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) * phiHat (phiDiv Φ 1) u‖ := by
          have hpull : (∫ u in A..B, ((iteratedDeriv 1 (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) *
              ((-Complex.I) * phiHat (phiDiv Φ 1) u)) =
              (-Complex.I) * ∫ u in A..B, ((iteratedDeriv 1 (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) *
                phiHat (phiDiv Φ 1) u := by
            rw [← intervalIntegral.integral_const_mul]
            congr 1; ext u; ring
          rw [hpull, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, one_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₁]
  have hlast : ‖∫ u in A..B, ((iteratedDeriv m (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) *
      phiHat (phiDiv Φ m) u‖ ≤ CW * CΦ * Real.pi := by
    have hcont_m : Continuous (fun u : ℝ => ((iteratedDeriv m (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) *
        phiHat (phiDiv Φ m) u) := by
      exact (Complex.continuous_ofReal.comp
        (((etaCut_contDiff hW m).continuous_iteratedDeriv m le_rfl).comp (by fun_prop))).mul
        (phiHat_continuous (phiDiv_contDiff hΦ hΦsupp m) (phiDiv_supp hΦsupp m))
    have hint_dom : Integrable (fun u : ℝ => CW * CΦ * ((1 : ℝ) / (1 + |u|) ^ 2)) :=
      integral_inv_one_add_abs_sq_le.1.const_mul (CW * CΦ)
    calc ‖∫ u in A..B, ((iteratedDeriv m (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) * phiHat (phiDiv Φ m) u‖
        ≤ ∫ u in A..B, ‖((iteratedDeriv m (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) * phiHat (phiDiv Φ m) u‖ :=
          intervalIntegral.norm_integral_le_integral_norm hAB
      _ ≤ ∫ u in A..B, CW * CΦ * ((1 : ℝ) / (1 + |u|) ^ 2) := by
          refine intervalIntegral.integral_mono_on hAB (hcont_m.norm.intervalIntegrable A B)
            hint_dom.intervalIntegrable (fun u _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |iteratedDeriv m (etaCut W) (c₀ + c₁ * u)| * ‖phiHat (phiDiv Φ m) u‖
              ≤ CW * (CΦ / (1 + |u|) ^ 2) :=
                mul_le_mul (hWb _) (hΦb u) (norm_nonneg _) hCW.le
            _ = CW * CΦ * ((1 : ℝ) / (1 + |u|) ^ 2) := by ring
      _ = ∫ u in Set.Ioc A B, CW * CΦ * ((1 : ℝ) / (1 + |u|) ^ 2) :=
          intervalIntegral.integral_of_le hAB
      _ ≤ ∫ u : ℝ, CW * CΦ * ((1 : ℝ) / (1 + |u|) ^ 2) :=
          MeasureTheory.setIntegral_le_integral hint_dom (Filter.Eventually.of_forall (fun _ => by positivity))
      _ = CW * CΦ * ∫ u : ℝ, (1 : ℝ) / (1 + |u|) ^ 2 := integral_const_mul _ _
      _ ≤ CW * CΦ * Real.pi := mul_le_mul_of_nonneg_left integral_inv_one_add_abs_sq_le.2 (by positivity)
  have hpow : c₁ * c₁ ^ (m - 1) = c₁ ^ m := by
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  calc ‖∫ u in A..B, (etaCut W (c₀ + c₁ * u) : ℂ) * phiHat Φ u‖
      ≤ ‖phiHat (phiDiv Φ 1) B‖ +
        c₁ * (c₁ ^ (m - 1) * ‖∫ u in A..B, ((iteratedDeriv m (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) *
          phiHat (phiDiv Φ m) u‖) := by
        have hi := hind (m - 1)
        rw [h1m] at hi
        rw [hi] at hnorm_step0
        exact hnorm_step0
    _ = ‖phiHat (phiDiv Φ 1) B‖ +
        c₁ ^ m * ‖∫ u in A..B, ((iteratedDeriv m (etaCut W) (c₀ + c₁ * u) : ℝ) : ℂ) *
          phiHat (phiDiv Φ m) u‖ := by rw [← mul_assoc, hpow]
    _ ≤ ‖phiHat (phiDiv Φ 1) B‖ + c₁ ^ m * (CW * CΦ * Real.pi) := by
        linarith [mul_le_mul_of_nonneg_left hlast (pow_nonneg hc₁.le m)]
    _ = ‖phiHat (phiDiv Φ 1) B‖ + (CW * CΦ * Real.pi) * c₁ ^ m := by ring

private lemma weighted_f2_dom_aux {N a x C0 C1 C2 : ℝ} (hN : 1 ≤ N) (ha : 1 ≤ a) (hx : 0 < x)
    (hNx : 1 ≤ N * x) (hC0 : 0 < C0) (hC1 : 0 < C1) (hC2 : 0 < C2) (u : ℝ) :
    (6 / a ^ 3) * (x + u / N) ^ 2 * (C0 / (1 + |u|) ^ 6) +
    (6 * N / a ^ 3) * |x + u / N| ^ 3 * (C1 / (1 + |u|) ^ 6) +
    (N ^ 2 / a ^ 3) * (x + u / N) ^ 4 * (C2 / (1 + |u|) ^ 6) ≤
    50 * (C0 + C1 + C2) * ((N * x ^ 2) ^ 2 / a ^ 3 + 1 / (N ^ 2 * a ^ 3)) * (1 / (1 + |u|) ^ 2) := by
  have hN0 : 0 < N := by linarith
  have ha0 : 0 < a := by linarith
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have h1u : 1 ≤ 1 + |u| := by linarith
  have h2b : (x + u / N) ^ 2 ≤ 2 * (x ^ 2 + |u| ^ 2 / N ^ 2) := by
    rw [sq_abs]
    have hsq : 0 ≤ (x - u / N) ^ 2 := sq_nonneg _
    have h2 : (x + u / N) ^ 2 ≤ 2 * (x ^ 2 + (u / N) ^ 2) := by nlinarith
    rw [div_pow] at h2
    exact h2
  have h3b : |x + u / N| ^ 3 ≤ 4 * (x ^ 3 + |u| ^ 3 / N ^ 3) := by
    have htri : |x + u / N| ≤ x + |u| / N := by
      calc |x + u / N| ≤ |x| + |u / N| := abs_add_le _ _
        _ = x + |u| / N := by rw [abs_of_pos hx, abs_div, abs_of_pos hN0]
    have hp3 : |x + u / N| ^ 3 ≤ (x + |u| / N) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) htri 3
    have hmax : (x + |u| / N) ^ 3 ≤ 4 * (x ^ 3 + (|u| / N) ^ 3) := by
      have : 0 ≤ (x - |u| / N) ^ 2 * (x + |u| / N) := by positivity
      nlinarith
    rw [div_pow] at hmax
    exact hp3.trans hmax
  have h4b : (x + u / N) ^ 4 ≤ 8 * (x ^ 4 + |u| ^ 4 / N ^ 4) := by
    have hsq : ((x + u / N) ^ 2) ^ 2 ≤ (2 * (x ^ 2 + |u| ^ 2 / N ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h2b 2
    have hsq2 : (x ^ 2 + |u| ^ 2 / N ^ 2) ^ 2 ≤ 2 * (x ^ 4 + (|u| ^ 2 / N ^ 2) ^ 2) := by
      nlinarith [sq_nonneg (x ^ 2 - |u| ^ 2 / N ^ 2)]
    have hp4 : (|u| ^ 2 / N ^ 2) ^ 2 = |u| ^ 4 / N ^ 4 := by ring
    rw [hp4] at hsq2
    nlinarith [show (x + u / N) ^ 4 = ((x + u / N) ^ 2) ^ 2 by ring]
  have hpow0 : (1 : ℝ) / (1 + |u|) ^ 6 ≤ 1 / (1 + |u|) ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ h1u (by norm_num))
  have hpow2 : |u| ^ 2 / (1 + |u|) ^ 6 ≤ 1 / (1 + |u|) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : |u| ≤ (1 + |u|) ^ 2 := by nlinarith [sq_nonneg |u|]
    have h2 : |u| ^ 2 ≤ ((1 + |u|) ^ 2) ^ 2 := pow_le_pow_left₀ hu0 h1 2
    nlinarith [pow_nonneg (by linarith : 0 ≤ 1 + |u|) 2]
  have hpow3 : |u| ^ 3 / (1 + |u|) ^ 6 ≤ 1 / (1 + |u|) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : |u| ^ 3 ≤ (1 + |u|) ^ 3 := pow_le_pow_left₀ hu0 (by linarith) 3
    have h2 : (1 + |u|) ^ 3 ≤ (1 + |u|) ^ 4 := pow_le_pow_right₀ h1u (by norm_num)
    nlinarith [pow_nonneg (by linarith : 0 ≤ 1 + |u|) 2]
  have hpow4 : |u| ^ 4 / (1 + |u|) ^ 6 ≤ 1 / (1 + |u|) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : |u| ^ 4 ≤ (1 + |u|) ^ 4 := pow_le_pow_left₀ hu0 (by linarith) 4
    nlinarith [pow_nonneg (by linarith : 0 ≤ 1 + |u|) 2]
  have hx2le : x ^ 2 ≤ (N * x ^ 2) ^ 2 := by
    have : 1 ≤ N ^ 2 * x ^ 2 := by nlinarith
    nlinarith
  have hx3le : N * x ^ 3 ≤ (N * x ^ 2) ^ 2 := by
    have : N * x ^ 3 * 1 ≤ N * x ^ 3 * (N * x) := mul_le_mul_of_nonneg_left hNx (by positivity)
    nlinarith
  have ht1 : (6 / a ^ 3) * (x + u / N) ^ 2 * (C0 / (1 + |u|) ^ 6) ≤
      12 * C0 * ((N * x ^ 2) ^ 2 / a ^ 3 + 1 / (N ^ 2 * a ^ 3)) * (1 / (1 + |u|) ^ 2) := by
    calc (6 / a ^ 3) * (x + u / N) ^ 2 * (C0 / (1 + |u|) ^ 6)
        ≤ (6 / a ^ 3) * (2 * (x ^ 2 + |u| ^ 2 / N ^ 2)) * (C0 / (1 + |u|) ^ 6) := by gcongr
      _ = 12 * C0 * ((x ^ 2 / a ^ 3) * (1 / (1 + |u|) ^ 6) +
          (1 / (N ^ 2 * a ^ 3)) * (|u| ^ 2 / (1 + |u|) ^ 6)) := by ring
      _ ≤ 12 * C0 * (((N * x ^ 2) ^ 2 / a ^ 3) * (1 / (1 + |u|) ^ 2) +
          (1 / (N ^ 2 * a ^ 3)) * (1 / (1 + |u|) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul (div_le_div_of_nonneg_right hx2le (by positivity)) hpow0 (by positivity) (by positivity)
          · exact mul_le_mul_of_nonneg_left hpow2 (by positivity)
      _ = _ := by ring
  have ht2 : (6 * N / a ^ 3) * |x + u / N| ^ 3 * (C1 / (1 + |u|) ^ 6) ≤
      24 * C1 * ((N * x ^ 2) ^ 2 / a ^ 3 + 1 / (N ^ 2 * a ^ 3)) * (1 / (1 + |u|) ^ 2) := by
    calc (6 * N / a ^ 3) * |x + u / N| ^ 3 * (C1 / (1 + |u|) ^ 6)
        ≤ (6 * N / a ^ 3) * (4 * (x ^ 3 + |u| ^ 3 / N ^ 3)) * (C1 / (1 + |u|) ^ 6) := by gcongr
      _ = 24 * C1 * ((N * x ^ 3 / a ^ 3) * (1 / (1 + |u|) ^ 6) +
          (1 / (N ^ 2 * a ^ 3)) * (|u| ^ 3 / (1 + |u|) ^ 6)) := by field_simp [hN0.ne', ha0.ne']; ring
      _ ≤ 24 * C1 * (((N * x ^ 2) ^ 2 / a ^ 3) * (1 / (1 + |u|) ^ 2) +
          (1 / (N ^ 2 * a ^ 3)) * (1 / (1 + |u|) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul (div_le_div_of_nonneg_right hx3le (by positivity)) hpow0 (by positivity) (by positivity)
          · exact mul_le_mul_of_nonneg_left hpow3 (by positivity)
      _ = _ := by ring
  have ht3 : (N ^ 2 / a ^ 3) * (x + u / N) ^ 4 * (C2 / (1 + |u|) ^ 6) ≤
      8 * C2 * ((N * x ^ 2) ^ 2 / a ^ 3 + 1 / (N ^ 2 * a ^ 3)) * (1 / (1 + |u|) ^ 2) := by
    calc (N ^ 2 / a ^ 3) * (x + u / N) ^ 4 * (C2 / (1 + |u|) ^ 6)
        ≤ (N ^ 2 / a ^ 3) * (8 * (x ^ 4 + |u| ^ 4 / N ^ 4)) * (C2 / (1 + |u|) ^ 6) := by gcongr
      _ = 8 * C2 * (((N * x ^ 2) ^ 2 / a ^ 3) * (1 / (1 + |u|) ^ 6) +
          (1 / (N ^ 2 * a ^ 3)) * (|u| ^ 4 / (1 + |u|) ^ 6)) := by field_simp [hN0.ne', ha0.ne']
      _ ≤ 8 * C2 * (((N * x ^ 2) ^ 2 / a ^ 3) * (1 / (1 + |u|) ^ 2) +
          (1 / (N ^ 2 * a ^ 3)) * (1 / (1 + |u|) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul_of_nonneg_left hpow0 (by positivity)
          · exact mul_le_mul_of_nonneg_left hpow4 (by positivity)
      _ = _ := by ring
  have hnn : 0 ≤ ((N * x ^ 2) ^ 2 / a ^ 3 + 1 / (N ^ 2 * a ^ 3)) * (1 / (1 + |u|) ^ 2) := by positivity
  nlinarith

/-- Derivative bounds for `wCut W Q₀` on `t > 0`. -/
lemma wCut_deriv_bounds {W : ℝ → ℝ} (hW : ∀ n : ℕ, ContDiff ℝ n W)
    (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) :
    ∃ Cw : ℝ, 0 < Cw ∧ ∀ (Q₀ : ℝ), 0 < Q₀ →
      let w1 : ℝ → ℝ := fun t => -(2 * Q₀ / t ^ 2) * iteratedDeriv 1 (etaCut W) (2 * Q₀ / t)
      let w2 : ℝ → ℝ := fun t =>
        (4 * Q₀ / t ^ 3) * iteratedDeriv 1 (etaCut W) (2 * Q₀ / t) +
        (4 * Q₀ ^ 2 / t ^ 4) * iteratedDeriv 2 (etaCut W) (2 * Q₀ / t)
      (∀ t : ℝ, 0 < t → HasDerivAt (wCut W Q₀) (w1 t) t) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt w1 (w2 t) t) ∧
      ContinuousOn w2 (Set.Ici (1 : ℝ)) ∧
      (∀ t : ℝ, 0 < t → |w1 t| ≤ Cw / t) ∧
      (∀ t : ℝ, 0 < t → |w2 t| ≤ Cw / t ^ 2) := by
  obtain ⟨C1, hC1, hb1⟩ := etaCut_iteratedDeriv_bound hW hWsupp hW0 hWpos 1
  obtain ⟨C2, hC2, hb2⟩ := etaCut_iteratedDeriv_bound hW hWsupp hW0 hWpos 2
  refine ⟨8 * C1 + 16 * C2, by positivity, ?_⟩
  intro Q₀ hQ₀ w1 w2
  have hinv_d : ∀ t : ℝ, t ≠ 0 → HasDerivAt (fun s : ℝ => 2 * Q₀ / s) (-2 * Q₀ / t ^ 2) t := by
    intro t ht
    have h := (hasDerivAt_inv ht).const_mul (2 * Q₀)
    convert h using 1
    · ext s; simp [div_eq_mul_inv]
    · field_simp [ht]
  have hd1 : ∀ t : ℝ, 0 < t → HasDerivAt (wCut W Q₀) (w1 t) t := by
    intro t ht
    have heta : HasDerivAt (etaCut W) (iteratedDeriv 1 (etaCut W) (2 * Q₀ / t)) (2 * Q₀ / t) := by
      rw [iteratedDeriv_one]
      exact ((etaCut_contDiff hW 1).differentiable (by simp) _).hasDerivAt
    have hc := heta.comp t (hinv_d t ht.ne')
    convert hc using 1
    · ext s; simp [wCut]
    · unfold w1; ring
  have hd2 : ∀ t : ℝ, 0 < t → HasDerivAt w1 (w2 t) t := by
    intro t ht
    have hpre : HasDerivAt (fun s : ℝ => -(2 * Q₀ / s ^ 2)) (4 * Q₀ / t ^ 3) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hi := (hp.inv (pow_ne_zero 2 ht.ne')).const_mul (-2 * Q₀)
      convert hi using 1
      · ext s; simp [div_eq_mul_inv]
      · field_simp [ht.ne']; ring
    have heta2 : HasDerivAt (iteratedDeriv 1 (etaCut W))
        (iteratedDeriv 2 (etaCut W) (2 * Q₀ / t)) (2 * Q₀ / t) := by
      rw [show iteratedDeriv 2 (etaCut W) (2 * Q₀ / t) =
          deriv (iteratedDeriv 1 (etaCut W)) (2 * Q₀ / t) from
        congr_fun (iteratedDeriv_succ (n := 1) (f := etaCut W)) _]
      have hcd : ContDiff ℝ (1 : ℕ) (iteratedDeriv 1 (etaCut W)) := by
        rw [iteratedDeriv_one, etaCut_deriv (hW 0).continuous]
        exact (hW 1).div_const _
      exact (hcd.differentiable (by simp) _).hasDerivAt
    have hcomp := heta2.comp t (hinv_d t ht.ne')
    have hprod := hpre.mul hcomp
    convert hprod using 1
    · ext s; simp [w1, Function.comp_def]
    · simp only [Function.comp_def]; unfold w2; field_simp [ht.ne']; ring
  have hcont : ContinuousOn w2 (Set.Ici (1 : ℝ)) := by
    have hdivc : ContinuousOn (fun t : ℝ => 2 * Q₀ / t) (Set.Ici (1 : ℝ)) :=
      continuousOn_const.div continuousOn_id (fun t ht => by
        change t ≠ 0; linarith [Set.mem_Ici.mp ht])
    have hc1 : Continuous (iteratedDeriv 1 (etaCut W)) :=
      (etaCut_contDiff hW 1).continuous_iteratedDeriv 1 le_rfl
    have hc2 : Continuous (iteratedDeriv 2 (etaCut W)) :=
      (etaCut_contDiff hW 2).continuous_iteratedDeriv 2 le_rfl
    unfold w2
    refine ContinuousOn.add ?_ ?_
    · exact (continuousOn_const.div (continuousOn_id.pow 3)
        (fun t ht => pow_ne_zero 3 (by change t ≠ 0; linarith [Set.mem_Ici.mp ht]))).mul
          (hc1.comp_continuousOn hdivc)
    · exact (continuousOn_const.div (continuousOn_id.pow 4)
        (fun t ht => pow_ne_zero 4 (by change t ≠ 0; linarith [Set.mem_Ici.mp ht]))).mul
          (hc2.comp_continuousOn hdivc)
  have hbw1 : ∀ t : ℝ, 0 < t → |w1 t| ≤ (8 * C1 + 16 * C2) / t := by
    intro t ht
    by_cases hmem : 2 * Q₀ / t ∈ Set.Ioo (1 : ℝ) 2
    · unfold w1
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Q₀ / t ^ 2)]
      have hqt : 2 * Q₀ / t ≤ 2 := hmem.2.le
      calc 2 * Q₀ / t ^ 2 * |iteratedDeriv 1 (etaCut W) (2 * Q₀ / t)|
          = (2 * Q₀ / t) / t * |iteratedDeriv 1 (etaCut W) (2 * Q₀ / t)| := by ring
        _ ≤ (2 / t) * C1 := mul_le_mul (div_le_div_of_nonneg_right hqt ht.le) (hb1 _) (abs_nonneg _) (by positivity)
        _ ≤ (8 * C1 + 16 * C2) / t := by
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right (by linarith) ht.le
    · have hout : 2 * Q₀ / t ≤ 1 ∨ 2 ≤ 2 * Q₀ / t := by
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hmem; exact hmem
      unfold w1
      rw [etaCut_iteratedDeriv_zero_outside hW hWsupp le_rfl hout, mul_zero, abs_zero]
      positivity
  have hbw2 : ∀ t : ℝ, 0 < t → |w2 t| ≤ (8 * C1 + 16 * C2) / t ^ 2 := by
    intro t ht
    by_cases hmem : 2 * Q₀ / t ∈ Set.Ioo (1 : ℝ) 2
    · unfold w2
      have hqt : 2 * Q₀ / t ≤ 2 := hmem.2.le
      calc |(4 * Q₀ / t ^ 3) * iteratedDeriv 1 (etaCut W) (2 * Q₀ / t) +
            (4 * Q₀ ^ 2 / t ^ 4) * iteratedDeriv 2 (etaCut W) (2 * Q₀ / t)|
          ≤ |(4 * Q₀ / t ^ 3) * iteratedDeriv 1 (etaCut W) (2 * Q₀ / t)| +
            |(4 * Q₀ ^ 2 / t ^ 4) * iteratedDeriv 2 (etaCut W) (2 * Q₀ / t)| := abs_add_le _ _
        _ = (2 * (2 * Q₀ / t) / t ^ 2) * |iteratedDeriv 1 (etaCut W) (2 * Q₀ / t)| +
            ((2 * Q₀ / t) ^ 2 / t ^ 2) * |iteratedDeriv 2 (etaCut W) (2 * Q₀ / t)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Q₀ / t ^ 3),
              abs_of_pos (by positivity : 0 < 4 * Q₀ ^ 2 / t ^ 4)]
            ring
        _ ≤ (4 / t ^ 2) * C1 + (4 / t ^ 2) * C2 := by
            refine add_le_add ?_ ?_
            · refine mul_le_mul ?_ (hb1 _) (abs_nonneg _) (by positivity)
              exact div_le_div_of_nonneg_right (by linarith) (by positivity)
            · refine mul_le_mul ?_ (hb2 _) (abs_nonneg _) (by positivity)
              have hsq : (2 * Q₀ / t) ^ 2 ≤ 4 := by nlinarith [hmem.1]
              exact div_le_div_of_nonneg_right hsq (by positivity)
        _ ≤ (8 * C1 + 16 * C2) / t ^ 2 := by
            have : (4 / t ^ 2) * C1 + (4 / t ^ 2) * C2 = (4 * C1 + 4 * C2) / t ^ 2 := by ring
            rw [this]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · have hout : 2 * Q₀ / t ≤ 1 ∨ 2 ≤ 2 * Q₀ / t := by
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hmem; exact hmem
      unfold w2
      rw [etaCut_iteratedDeriv_zero_outside hW hWsupp le_rfl hout,
        etaCut_iteratedDeriv_zero_outside hW hWsupp (by norm_num) hout]
      simp; positivity
  exact ⟨hd1, hd2, hcont, hbw1, hbw2⟩

/-- Pointwise second-derivative bound for `w(t) * (N / t^2) * h(N * (a / t - x))`. -/
private lemma weighted_fw2_pointwise_bound {N a x t Cw C0 C1 C2 w0 w1 w2 : ℝ} {h0 h1 h2 : ℂ}
    (hN0 : 0 < N) (ha0 : 0 < a) (ht0 : 0 < t) (hCw : 0 < Cw)
    (hC0 : 0 < C0) (hC1 : 0 < C1) (hC2 : 0 < C2)
    (hw0 : 0 ≤ w0 ∧ w0 ≤ 1) (hw1 : |w1| ≤ Cw / t) (hw2 : |w2| ≤ Cw / t ^ 2)
    (hb0 : ‖h0‖ ≤ C0 / (1 + |N * (a / t - x)|) ^ 6)
    (hb1 : ‖h1‖ ≤ C1 / (1 + |N * (a / t - x)|) ^ 6)
    (hb2 : ‖h2‖ ≤ C2 / (1 + |N * (a / t - x)|) ^ 6) :
    let u := N * (a / t - x)
    let f0 : ℂ := ((N / t ^ 2 : ℝ) : ℂ) * h0
    let f1 : ℂ := ((-2 * N / t ^ 3 : ℝ) : ℂ) * h0 - ((N ^ 2 * a / t ^ 4 : ℝ) : ℂ) * h1
    let f2 : ℂ := ((6 * N / t ^ 4 : ℝ) : ℂ) * h0 + ((6 * N ^ 2 * a / t ^ 5 : ℝ) : ℂ) * h1 +
        ((N ^ 3 * a ^ 2 / t ^ 6 : ℝ) : ℂ) * h2
    ‖(w2 : ℂ) * f0 + 2 * (w1 : ℂ) * f1 + (w0 : ℂ) * f2‖ ≤
      (1 + Cw) *
        ((6 / a ^ 3) * (x + u / N) ^ 2 * (C0 / (1 + |u|) ^ 6) +
         (6 * N / a ^ 3) * |x + u / N| ^ 3 * (C1 / (1 + |u|) ^ 6) +
         (N ^ 2 / a ^ 3) * (x + u / N) ^ 4 * (C2 / (1 + |u|) ^ 6)) * (N * a / t ^ 2) := by
  intro u f0 f1 f2
  have hfn : ‖f0‖ ≤ (N / t ^ 2) * (C0 / (1 + |u|) ^ 6) := by
    unfold f0; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left hb0 (by positivity)
  have hf1n : ‖f1‖ ≤ (2 * N / t ^ 3) * (C0 / (1 + |u|) ^ 6) +
      (N ^ 2 * a / t ^ 4) * (C1 / (1 + |u|) ^ 6) := by
    unfold f1
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show |-2 * N / t ^ 3| = 2 * N / t ^ 3 by
          rw [show -2 * N / t ^ 3 = -(2 * N / t ^ 3) by ring, abs_neg, abs_of_pos (by positivity)]]
      exact mul_le_mul_of_nonneg_left hb0 (by positivity)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hb1 (by positivity)
  have hf2n : ‖f2‖ ≤ (6 * N / t ^ 4) * (C0 / (1 + |u|) ^ 6) +
      (6 * N ^ 2 * a / t ^ 5) * (C1 / (1 + |u|) ^ 6) +
      (N ^ 3 * a ^ 2 / t ^ 6) * (C2 / (1 + |u|) ^ 6) := by
    unfold f2
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hb0 (by positivity)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hb1 (by positivity)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hb2 (by positivity)
  have hfw2n : ‖(w2 : ℂ) * f0 + 2 * (w1 : ℂ) * f1 + (w0 : ℂ) * f2‖ ≤ (1 + Cw) *
      ((6 * N / t ^ 4) * (C0 / (1 + |u|) ^ 6) +
       (6 * N ^ 2 * a / t ^ 5) * (C1 / (1 + |u|) ^ 6) +
       (N ^ 3 * a ^ 2 / t ^ 6) * (C2 / (1 + |u|) ^ 6)) := by
    have hn1 : ‖(w2 : ℂ) * f0‖ ≤ (Cw / t ^ 2) * ((N / t ^ 2) * (C0 / (1 + |u|) ^ 6)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hw2 hfn (norm_nonneg _) (by positivity)
    have hn2 : ‖2 * (w1 : ℂ) * f1‖ ≤ 2 * (Cw / t) *
        ((2 * N / t ^ 3) * (C0 / (1 + |u|) ^ 6) + (N ^ 2 * a / t ^ 4) * (C1 / (1 + |u|) ^ 6)) := by
      calc ‖2 * (w1 : ℂ) * f1‖ = ‖(2 : ℂ)‖ * ‖(w1 : ℂ)‖ * ‖f1‖ := by rw [norm_mul, norm_mul]
        _ = 2 * |w1| * ‖f1‖ := by rw [Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num]
        _ ≤ 2 * (Cw / t) * ((2 * N / t ^ 3) * (C0 / (1 + |u|) ^ 6) +
            (N ^ 2 * a / t ^ 4) * (C1 / (1 + |u|) ^ 6)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hw1 (by norm_num)) hf1n (norm_nonneg _) (by positivity)
    have hn3 : ‖(w0 : ℂ) * f2‖ ≤ ‖f2‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hw0.2
    have htri : ‖(w2 : ℂ) * f0 + 2 * (w1 : ℂ) * f1 + (w0 : ℂ) * f2‖ ≤
        ‖(w2 : ℂ) * f0‖ + ‖2 * (w1 : ℂ) * f1‖ + ‖(w0 : ℂ) * f2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hCA0 : 0 ≤ Cw * ((N / t ^ 4) * (C0 / (1 + |u|) ^ 6)) := by positivity
    have hCA1 : 0 ≤ Cw * ((N ^ 2 * a / t ^ 5) * (C1 / (1 + |u|) ^ 6)) := by positivity
    have hCA2 : 0 ≤ Cw * ((N ^ 3 * a ^ 2 / t ^ 6) * (C2 / (1 + |u|) ^ 6)) := by positivity
    have heq1 : (Cw / t ^ 2) * ((N / t ^ 2) * (C0 / (1 + |u|) ^ 6)) =
        Cw * ((N / t ^ 4) * (C0 / (1 + |u|) ^ 6)) := by ring
    have heq2 : 2 * (Cw / t) * ((2 * N / t ^ 3) * (C0 / (1 + |u|) ^ 6) +
        (N ^ 2 * a / t ^ 4) * (C1 / (1 + |u|) ^ 6)) =
        4 * (Cw * ((N / t ^ 4) * (C0 / (1 + |u|) ^ 6))) +
        2 * (Cw * ((N ^ 2 * a / t ^ 5) * (C1 / (1 + |u|) ^ 6))) := by ring
    have hrhs : (1 + Cw) *
        ((6 * N / t ^ 4) * (C0 / (1 + |u|) ^ 6) +
         (6 * N ^ 2 * a / t ^ 5) * (C1 / (1 + |u|) ^ 6) +
         (N ^ 3 * a ^ 2 / t ^ 6) * (C2 / (1 + |u|) ^ 6)) =
        6 * ((N / t ^ 4) * (C0 / (1 + |u|) ^ 6)) +
        6 * ((N ^ 2 * a / t ^ 5) * (C1 / (1 + |u|) ^ 6)) +
        ((N ^ 3 * a ^ 2 / t ^ 6) * (C2 / (1 + |u|) ^ 6)) +
        6 * (Cw * ((N / t ^ 4) * (C0 / (1 + |u|) ^ 6))) +
        6 * (Cw * ((N ^ 2 * a / t ^ 5) * (C1 / (1 + |u|) ^ 6))) +
        (Cw * ((N ^ 3 * a ^ 2 / t ^ 6) * (C2 / (1 + |u|) ^ 6))) := by ring
    have hf2' : ‖f2‖ ≤ 6 * ((N / t ^ 4) * (C0 / (1 + |u|) ^ 6)) +
        6 * ((N ^ 2 * a / t ^ 5) * (C1 / (1 + |u|) ^ 6)) +
        ((N ^ 3 * a ^ 2 / t ^ 6) * (C2 / (1 + |u|) ^ 6)) := by
      have : (6 * N / t ^ 4) * (C0 / (1 + |u|) ^ 6) +
          (6 * N ^ 2 * a / t ^ 5) * (C1 / (1 + |u|) ^ 6) +
          (N ^ 3 * a ^ 2 / t ^ 6) * (C2 / (1 + |u|) ^ 6) =
          6 * ((N / t ^ 4) * (C0 / (1 + |u|) ^ 6)) +
          6 * ((N ^ 2 * a / t ^ 5) * (C1 / (1 + |u|) ^ 6)) +
          ((N ^ 3 * a ^ 2 / t ^ 6) * (C2 / (1 + |u|) ^ 6)) := by ring
      linarith
    linarith
  have hxu : x + u / N = a / t := by
    unfold u; field_simp [hN0.ne', ht0.ne']; ring
  have he1 : 6 * N / t ^ 4 = (6 / a ^ 3) * (x + u / N) ^ 2 * (N * a / t ^ 2) := by
    rw [hxu]; field_simp [ha0.ne', ht0.ne']
  have he2 : 6 * N ^ 2 * a / t ^ 5 =
      (6 * N / a ^ 3) * |x + u / N| ^ 3 * (N * a / t ^ 2) := by
    rw [hxu, abs_of_pos (div_pos ha0 ht0)]; field_simp [ha0.ne', ht0.ne']
  have he3 : N ^ 3 * a ^ 2 / t ^ 6 =
      (N ^ 2 / a ^ 3) * (x + u / N) ^ 4 * (N * a / t ^ 2) := by
    rw [hxu]; field_simp [ha0.ne', ht0.ne']
  refine hfw2n.trans_eq ?_
  rw [he1, he2, he3]; ring

/-- Euler-Maclaurin discretization error for the weighted mean sum. -/
private lemma weighted_mean_em_bound {Φ W : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hΦsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (hW : ∀ n : ℕ, ContDiff ℝ n W) (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) {A : ℕ}
    {C0 C1 C2 Cw : ℝ} (hC0 : 0 < C0) (hC1 : 0 < C1) (hC2 : 0 < C2) (hCw : 0 < Cw)
    (hb0 : ∀ u : ℝ, ‖phiHat Φ u‖ ≤ C0 / (1 + |u|) ^ (A + 6))
    (hb1 : ∀ u : ℝ, ‖deriv (phiHat Φ) u‖ ≤ C1 / (1 + |u|) ^ 6)
    (hb2 : ∀ u : ℝ, ‖deriv (deriv (phiHat Φ)) u‖ ≤ C2 / (1 + |u|) ^ 6)
    (hWder : ∀ (Q₀ : ℝ), 0 < Q₀ →
      let w1 : ℝ → ℝ := fun t => -(2 * Q₀ / t ^ 2) * iteratedDeriv 1 (etaCut W) (2 * Q₀ / t)
      let w2 : ℝ → ℝ := fun t =>
        (4 * Q₀ / t ^ 3) * iteratedDeriv 1 (etaCut W) (2 * Q₀ / t) +
        (4 * Q₀ ^ 2 / t ^ 4) * iteratedDeriv 2 (etaCut W) (2 * Q₀ / t)
      (∀ t : ℝ, 0 < t → HasDerivAt (wCut W Q₀) (w1 t) t) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt w1 (w2 t) t) ∧
      ContinuousOn w2 (Set.Ici (1 : ℝ)) ∧
      (∀ t : ℝ, 0 < t → |w1 t| ≤ Cw / t) ∧
      (∀ t : ℝ, 0 < t → |w2 t| ≤ Cw / t ^ 2))
    {N Q₀ a : ℕ} {θ x : ℝ} (hN : 1 ≤ N) (hQ₀ : 2 ≤ Q₀) (ha : 1 ≤ a)
    (hθ : 0 < θ) (hθx : θ ≤ x) (hx4 : x ≤ 1 / 4) (hNx : 1 ≤ (N : ℝ) * x) :
    let fw : ℝ → ℂ := fun t =>
      (wCut W (Q₀ : ℝ) t : ℂ) * (((N : ℝ) / t ^ 2 : ℝ) : ℂ) *
        phiHat Φ ((N : ℝ) * ((a : ℝ) / t - x))
    ‖(∑ q ∈ Finset.Icc 1 (2 * Q₀), fw (q : ℝ)) - ∫ t in (1 : ℝ)..((2 * Q₀ : ℕ) : ℝ), fw t‖ ≤
      C0 * (2 : ℝ) ^ (A + 6) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) +
      (1 / 8 : ℝ) * (50 * Real.pi * (1 + Cw) * (C0 + C1 + C2)) *
        (((N : ℝ) * x ^ 2) ^ 2 / (a : ℝ) ^ 3 + 1 / ((N : ℝ) ^ 2 * (a : ℝ) ^ 3)) := by
  intro fw_out
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hQ0 : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (show 0 < Q₀ by omega)
  have hx0 : 0 < x := lt_of_lt_of_le hθ hθx
  obtain ⟨hw1_d, hw2_d, hw2_c, hbw1, hbw2⟩ := hWder (Q₀ : ℝ) hQ0
  let w : ℝ → ℝ := wCut W (Q₀ : ℝ)
  let w1 : ℝ → ℝ := fun t => -(2 * (Q₀ : ℝ) / t ^ 2) * iteratedDeriv 1 (etaCut W) (2 * (Q₀ : ℝ) / t)
  let w2 : ℝ → ℝ := fun t =>
    (4 * (Q₀ : ℝ) / t ^ 3) * iteratedDeriv 1 (etaCut W) (2 * (Q₀ : ℝ) / t) +
    (4 * (Q₀ : ℝ) ^ 2 / t ^ 4) * iteratedDeriv 2 (etaCut W) (2 * (Q₀ : ℝ) / t)
  let h : ℝ → ℂ := phiHat Φ
  let h1 : ℝ → ℂ := deriv h
  let h2 : ℝ → ℂ := deriv h1
  let φ : ℝ → ℝ := fun t => (N : ℝ) * ((a : ℝ) / t - x)
  let f : ℝ → ℂ := fun t => (((N : ℝ) / t ^ 2 : ℝ) : ℂ) * h (φ t)
  let f1 : ℝ → ℂ := fun t =>
    (((-2 * (N : ℝ) / t ^ 3 : ℝ) : ℂ)) * h (φ t) -
    ((((N : ℝ) ^ 2 * (a : ℝ) / t ^ 4 : ℝ) : ℂ)) * h1 (φ t)
  let f2 : ℝ → ℂ := fun t =>
    (((6 * (N : ℝ) / t ^ 4 : ℝ) : ℂ)) * h (φ t) +
    (((6 * (N : ℝ) ^ 2 * (a : ℝ) / t ^ 5 : ℝ) : ℂ)) * h1 (φ t) +
    ((((N : ℝ) ^ 3 * (a : ℝ) ^ 2 / t ^ 6 : ℝ) : ℂ)) * h2 (φ t)
  let fw : ℝ → ℂ := fun t => (w t : ℂ) * f t
  let fw1 : ℝ → ℂ := fun t => (w1 t : ℂ) * f t + (w t : ℂ) * f1 t
  let fw2 : ℝ → ℂ := fun t => (w2 t : ℂ) * f t + 2 * (w1 t : ℂ) * f1 t + (w t : ℂ) * f2 t
  have hφ_deriv : ∀ t : ℝ, t ≠ 0 → HasDerivAt φ (-(N : ℝ) * (a : ℝ) / t ^ 2) t := by
    intro t ht
    have h' := ((hasDerivAt_inv ht).const_mul (a : ℝ)).sub_const x |>.const_mul (N : ℝ)
    convert h' using 1
    · ext s; simp [φ, div_eq_mul_inv]
    · field_simp [ht]
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (h1 u) u :=
    fun u => ((phiHat_contDiff hΦ hΦsupp 2).differentiable (by norm_num) u).hasDerivAt
  have hh1_cd : ContDiff ℝ (1 : ℕ) h1 := by
    have h2' : ContDiff ℝ ((↑(1 : ℕ) : WithTop ℕ∞) + 1) h := by
      rw [← Nat.cast_succ]
      exact phiHat_contDiff hΦ hΦsupp 2
    exact (contDiff_succ_iff_deriv.mp h2').2.2
  have hh1_deriv : ∀ u : ℝ, HasDerivAt h1 (h2 u) u := fun u =>
    (hh1_cd.differentiable (by simp) u).hasDerivAt
  have hf1_d : ∀ t : ℝ, (1 : ℝ) ≤ t → HasDerivAt f (f1 t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hc1 : HasDerivAt (fun s : ℝ => (N : ℝ) / s ^ 2) (-2 * (N : ℝ) / t ^ 3) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hi := (hp.inv (pow_ne_zero 2 ht0)).const_mul (N : ℝ)
      convert hi using 1
      · ext s; simp [div_eq_mul_inv]
      · field_simp [ht0]
    have hc2 : HasDerivAt (fun s : ℝ => h (φ s)) (h1 (φ t) * (-(N : ℝ) * (a : ℝ) / t ^ 2 : ℝ)) t := by
      have hc := (hh_deriv (φ t)).scomp t (hφ_deriv t ht0)
      simpa [Function.comp_def, Complex.real_smul, mul_comm] using hc
    have hprod := (hc1.ofReal_comp).mul hc2
    convert hprod using 1
    unfold f1; push_cast; field_simp [ht0]; ring
  have hf2_d : ∀ t : ℝ, (1 : ℝ) ≤ t → HasDerivAt f1 (f2 t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hd3 : HasDerivAt (fun s : ℝ => -2 * (N : ℝ) / s ^ 3) (6 * (N : ℝ) / t ^ 4) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
      have hi := (hp.inv (pow_ne_zero 3 ht0)).const_mul (-2 * (N : ℝ))
      convert hi using 1
      · ext s; simp [div_eq_mul_inv]
      · field_simp [ht0]; ring
    have hd4 : HasDerivAt (fun s : ℝ => (N : ℝ) ^ 2 * (a : ℝ) / s ^ 4)
        (-4 * (N : ℝ) ^ 2 * (a : ℝ) / t ^ 5) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
      have hi := (hp.inv (pow_ne_zero 4 ht0)).const_mul ((N : ℝ) ^ 2 * (a : ℝ))
      convert hi using 1
      · ext s; simp [div_eq_mul_inv]
      · field_simp [ht0]
    have hc1 : HasDerivAt (fun s : ℝ => h (φ s)) (h1 (φ t) * (-(N : ℝ) * (a : ℝ) / t ^ 2 : ℝ)) t := by
      have hc := (hh_deriv (φ t)).scomp t (hφ_deriv t ht0)
      simpa [Function.comp_def, Complex.real_smul, mul_comm] using hc
    have hc2 : HasDerivAt (fun s : ℝ => h1 (φ s)) (h2 (φ t) * (-(N : ℝ) * (a : ℝ) / t ^ 2 : ℝ)) t := by
      have hc := (hh1_deriv (φ t)).scomp t (hφ_deriv t ht0)
      simpa [Function.comp_def, Complex.real_smul, mul_comm] using hc
    have hprod := ((hd3.ofReal_comp).mul hc1).sub ((hd4.ofReal_comp).mul hc2)
    convert hprod using 1
    unfold f2; push_cast; field_simp [ht0]; ring
  have hfw1_d : ∀ t : ℝ, (1 : ℝ) ≤ t → HasDerivAt fw (fw1 t) t := fun t ht => by
    have hprod := ((hw1_d t (by linarith)).ofReal_comp).mul (hf1_d t ht)
    convert hprod using 1
  have hfw2_d : ∀ t : ℝ, (1 : ℝ) ≤ t → HasDerivAt fw1 (fw2 t) t := fun t ht => by
    have h1' := ((hw2_d t (by linarith)).ofReal_comp).mul (hf1_d t ht)
    have h2' := ((hw1_d t (by linarith)).ofReal_comp).mul (hf2_d t ht)
    have hsum := h1'.add h2'
    convert hsum using 1
    unfold fw2; ring
  have hfw2_c : ContinuousOn fw2 (Set.Ici (1 : ℝ)) := by
    have hφc : ContinuousOn φ (Set.Ici (1 : ℝ)) :=
      continuousOn_const.mul ((continuousOn_const.div continuousOn_id
        (fun t ht => by change t ≠ 0; linarith [Set.mem_Ici.mp ht])).sub continuousOn_const)
    have hh0c : Continuous h := phiHat_continuous hΦ hΦsupp
    have hh1c : Continuous h1 := hh1_cd.continuous
    have hh2c : Continuous h2 := by
      have h3' : ContDiff ℝ ((↑(2 : ℕ) : WithTop ℕ∞) + 1) h := by
        rw [← Nat.cast_succ]; exact phiHat_contDiff hΦ hΦsupp 3
      have h2' : ContDiff ℝ ((↑(1 : ℕ) : WithTop ℕ∞) + 1) h1 := by
        rw [← Nat.cast_succ]; exact (contDiff_succ_iff_deriv.mp h3').2.2
      exact (contDiff_succ_iff_deriv.mp h2').2.2.continuous
    have hfc : ContinuousOn f (Set.Ici (1 : ℝ)) :=
      fun t ht => (hf1_d t ht).continuousAt.continuousWithinAt
    have hf1c : ContinuousOn f1 (Set.Ici (1 : ℝ)) :=
      fun t ht => (hf2_d t ht).continuousAt.continuousWithinAt
    have hwc : ContinuousOn w (Set.Ici (1 : ℝ)) :=
      fun t ht => (hw1_d t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
    have hw1c : ContinuousOn w1 (Set.Ici (1 : ℝ)) :=
      fun t ht => (hw2_d t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
    have hf2c : ContinuousOn f2 (Set.Ici (1 : ℝ)) := by
      unfold f2
      have c1 : ContinuousOn (fun t : ℝ => (((6 * (N : ℝ) / t ^ 4 : ℝ) : ℂ)) * h (φ t)) (Set.Ici (1 : ℝ)) :=
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div (continuousOn_id.pow 4)
          (fun t ht => pow_ne_zero 4 (by change t ≠ 0; linarith [Set.mem_Ici.mp ht])))).mul (hh0c.comp_continuousOn hφc)
      have c2 : ContinuousOn (fun t : ℝ => (((6 * (N : ℝ) ^ 2 * (a : ℝ) / t ^ 5 : ℝ) : ℂ)) * h1 (φ t)) (Set.Ici (1 : ℝ)) :=
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div (continuousOn_id.pow 5)
          (fun t ht => pow_ne_zero 5 (by change t ≠ 0; linarith [Set.mem_Ici.mp ht])))).mul (hh1c.comp_continuousOn hφc)
      have c3 : ContinuousOn (fun t : ℝ => ((((N : ℝ) ^ 3 * (a : ℝ) ^ 2 / t ^ 6 : ℝ) : ℂ)) * h2 (φ t)) (Set.Ici (1 : ℝ)) :=
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div (continuousOn_id.pow 6)
          (fun t ht => pow_ne_zero 6 (by change t ≠ 0; linarith [Set.mem_Ici.mp ht])))).mul (hh2c.comp_continuousOn hφc)
      exact (c1.add c2).add c3
    unfold fw2
    exact ((Complex.continuous_ofReal.comp_continuousOn hw2_c).mul hfc |>.add
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hw1c)).mul hf1c)).add
      ((Complex.continuous_ofReal.comp_continuousOn hwc).mul hf2c)
  -- Apply Euler-Maclaurin on `[1, 2 * Q₀]`
  have htr := trapezoid_Icc_bound (M := 2 * Q₀) (by omega) hfw1_d hfw2_d hfw2_c
  have h2Q0 : fw ((2 * Q₀ : ℕ) : ℝ) = 0 := by
    unfold fw w
    rw [wCut_eq_zero hWsupp (by positivity) (by push_cast; linarith)]
    simp
  rw [h2Q0, norm_zero, zero_div, add_zero] at htr
  -- Bound `∫ t in 1..(2 Q₀), ‖fw2 t‖`
  have h2Qge1 : (1 : ℝ) ≤ ((2 * Q₀ : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * Q₀ by omega)
  have hfw2_int : (∫ t in (1 : ℝ)..((2 * Q₀ : ℕ) : ℝ), ‖fw2 t‖) ≤
      50 * Real.pi * (1 + Cw) * (C0 + C1 + C2) *
        (((N : ℝ) * x ^ 2) ^ 2 / (a : ℝ) ^ 3 + 1 / ((N : ℝ) ^ 2 * (a : ℝ) ^ 3)) := by
    let gR : ℝ → ℝ := fun u =>
      (1 + Cw) *
        ((6 / (a : ℝ) ^ 3) * (x + u / (N : ℝ)) ^ 2 * (C0 / (1 + |u|) ^ 6) +
         (6 * (N : ℝ) / (a : ℝ) ^ 3) * |x + u / (N : ℝ)| ^ 3 * (C1 / (1 + |u|) ^ 6) +
         ((N : ℝ) ^ 2 / (a : ℝ) ^ 3) * (x + u / (N : ℝ)) ^ 4 * (C2 / (1 + |u|) ^ 6))
    have hpt : ∀ t ∈ Set.Icc (1 : ℝ) ((2 * Q₀ : ℕ) : ℝ),
        ‖fw2 t‖ ≤ gR (φ t) * ((N : ℝ) * (a : ℝ) / t ^ 2) := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have hwb := wCut_bounds (hW 0).continuous hWsupp hW0 hWpos (Q₀ : ℝ) t
      have hb0' : ‖h (φ t)‖ ≤ C0 / (1 + |φ t|) ^ 6 :=
        (hb0 (φ t)).trans (div_le_div_of_nonneg_left hC0.le (by positivity)
          (pow_le_pow_right₀ (by linarith [abs_nonneg (φ t)]) (by omega)))
      exact weighted_fw2_pointwise_bound hN0 ha0 ht0 hCw hC0 hC1 hC2
        hwb (hbw1 t ht0) (hbw2 t ht0) hb0' (hb1 (φ t)) (hb2 (φ t))
    have hgRc : Continuous gR := by
      have hden : Continuous (fun u : ℝ => (1 + |u|) ^ 6) :=
        (continuous_const.add continuous_abs).pow 6
      have hden_ne : ∀ u : ℝ, (1 + |u|) ^ 6 ≠ 0 :=
        fun u => pow_ne_zero 6 (by linarith [abs_nonneg u])
      have hlin : Continuous (fun u : ℝ => x + u / (N : ℝ)) :=
        continuous_const.add (continuous_id.div_const _)
      unfold gR
      refine continuous_const.mul (Continuous.add (Continuous.add ?_ ?_) ?_)
      · exact (continuous_const.mul (hlin.pow 2)).mul (continuous_const.div hden hden_ne)
      · exact (continuous_const.mul (hlin.abs.pow 3)).mul (continuous_const.div hden hden_ne)
      · exact (continuous_const.mul (hlin.pow 4)).mul (continuous_const.div hden hden_ne)
    have hφc : ContinuousOn φ (Set.uIcc (1 : ℝ) ((2 * Q₀ : ℕ) : ℝ)) := by
      rw [Set.uIcc_of_le h2Qge1]
      unfold φ
      exact continuousOn_const.mul ((continuousOn_const.div continuousOn_id
        (fun t ht => by change t ≠ 0; linarith [ht.1])).sub continuousOn_const)
    have hφdc : ContinuousOn (fun t : ℝ => -(N : ℝ) * (a : ℝ) / t ^ 2) (Set.uIcc (1 : ℝ) ((2 * Q₀ : ℕ) : ℝ)) := by
      rw [Set.uIcc_of_le h2Qge1]
      exact continuousOn_const.div (continuousOn_id.pow 2)
        (fun t ht => pow_ne_zero 2 (by change t ≠ 0; linarith [ht.1]))
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := (1 : ℝ)) (b := ((2 * Q₀ : ℕ) : ℝ))
      (f := φ) (f' := fun t => -(N : ℝ) * (a : ℝ) / t ^ 2) (g := gR)
      (fun t ht => hφ_deriv t (by rw [Set.uIcc_of_le h2Qge1] at ht; linarith [ht.1]))
      hφdc hgRc
    have hsub_pos : (∫ t in (1 : ℝ)..((2 * Q₀ : ℕ) : ℝ), gR (φ t) * ((N : ℝ) * (a : ℝ) / t ^ 2)) =
        ∫ u in φ ((2 * Q₀ : ℕ) : ℝ)..φ (1 : ℝ), gR u := by
      simp only [Function.comp_def] at hsub
      have hneg : (∫ t in (1 : ℝ)..((2 * Q₀ : ℕ) : ℝ), gR (φ t) * (-(N : ℝ) * (a : ℝ) / t ^ 2)) =
          -(∫ t in (1 : ℝ)..((2 * Q₀ : ℕ) : ℝ), gR (φ t) * ((N : ℝ) * (a : ℝ) / t ^ 2)) := by
        rw [← intervalIntegral.integral_neg]; congr 1; ext t; ring
      rw [hneg] at hsub
      rw [intervalIntegral.integral_symm (φ (1 : ℝ)) (φ ((2 * Q₀ : ℕ) : ℝ))]
      linarith
    have hφle : φ ((2 * Q₀ : ℕ) : ℝ) ≤ φ (1 : ℝ) := by
      unfold φ
      have := div_le_div_of_nonneg_left ha0.le zero_lt_one h2Qge1
      nlinarith
    let Bconst : ℝ := 50 * (1 + Cw) * (C0 + C1 + C2) *
        (((N : ℝ) * x ^ 2) ^ 2 / (a : ℝ) ^ 3 + 1 / ((N : ℝ) ^ 2 * (a : ℝ) ^ 3))
    have hint_dom : Integrable (fun u : ℝ => Bconst * ((1 : ℝ) / (1 + |u|) ^ 2)) :=
      integral_inv_one_add_abs_sq_le.1.const_mul Bconst
    calc (∫ t in (1 : ℝ)..((2 * Q₀ : ℕ) : ℝ), ‖fw2 t‖)
        ≤ ∫ t in (1 : ℝ)..((2 * Q₀ : ℕ) : ℝ), gR (φ t) * ((N : ℝ) * (a : ℝ) / t ^ 2) :=
          intervalIntegral.integral_mono_on h2Qge1
            ((hfw2_c.mono (fun t ht => by rw [Set.uIcc_of_le h2Qge1] at ht; exact ht.1)).norm.intervalIntegrable)
            (((hgRc.comp_continuousOn hφc).mul (continuousOn_const.div (continuousOn_id.pow 2)
              (fun t ht => pow_ne_zero 2 (by rw [Set.uIcc_of_le h2Qge1] at ht; change t ≠ 0; linarith [ht.1])))).intervalIntegrable)
            hpt
      _ = ∫ u in φ ((2 * Q₀ : ℕ) : ℝ)..φ (1 : ℝ), gR u := hsub_pos
      _ ≤ ∫ u in φ ((2 * Q₀ : ℕ) : ℝ)..φ (1 : ℝ), Bconst * ((1 : ℝ) / (1 + |u|) ^ 2) := by
          refine intervalIntegral.integral_mono_on hφle (hgRc.intervalIntegrable _ _)
            hint_dom.intervalIntegrable (fun u _ => ?_)
          have hd := weighted_f2_dom_aux hN1 ha1 hx0 hNx hC0 hC1 hC2 u
          unfold gR Bconst
          have h1Cw : 0 ≤ 1 + Cw := by positivity
          calc (1 + Cw) * _ ≤ (1 + Cw) * _ := mul_le_mul_of_nonneg_left hd h1Cw
            _ = _ := by ring
      _ = ∫ u in Set.Ioc (φ ((2 * Q₀ : ℕ) : ℝ)) (φ (1 : ℝ)), Bconst * ((1 : ℝ) / (1 + |u|) ^ 2) :=
          intervalIntegral.integral_of_le hφle
      _ ≤ ∫ u : ℝ, Bconst * ((1 : ℝ) / (1 + |u|) ^ 2) :=
          MeasureTheory.setIntegral_le_integral hint_dom (Filter.Eventually.of_forall (fun _ => by positivity))
      _ = Bconst * ∫ u : ℝ, (1 : ℝ) / (1 + |u|) ^ 2 := integral_const_mul _ _
      _ ≤ Bconst * Real.pi := mul_le_mul_of_nonneg_left integral_inv_one_add_abs_sq_le.2 (by positivity)
      _ = _ := by unfold Bconst; ring
  -- Bound `‖fw 1‖ / 2`
  have hfw1_bound : ‖fw 1‖ / 2 ≤ C0 * (2 : ℝ) ^ (A + 6) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) := by
    have hwb := wCut_bounds (hW 0).continuous hWsupp hW0 hWpos (Q₀ : ℝ) 1
    have h1 : ‖fw 1‖ ≤ ‖f 1‖ := by
      unfold fw w
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwb.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hwb.2
    have h2 : ‖f 1‖ / 2 ≤ C0 * (2 : ℝ) ^ (A + 6) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) := by
      unfold f φ
      simp only [one_pow, div_one]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN0]
      have harg : (N : ℝ) * (a : ℝ) / 2 ≤ |(N : ℝ) * ((a : ℝ) - x)| :=
        (by nlinarith : (N : ℝ) * (a : ℝ) / 2 ≤ (N : ℝ) * ((a : ℝ) - x)).trans (le_abs_self _)
      have h12 : 1 + (N : ℝ) * x ≤ 2 * (1 + |(N : ℝ) * ((a : ℝ) - x)|) := by nlinarith
      have hNa : (N : ℝ) * (a : ℝ) ≤ 2 * (1 + |(N : ℝ) * ((a : ℝ) - x)|) := by linarith
      have hp1 : (1 + (N : ℝ) * x) ^ A ≤ (2 : ℝ) ^ A * (1 + |(N : ℝ) * ((a : ℝ) - x)|) ^ A := by
        calc (1 + (N : ℝ) * x) ^ A ≤ (2 * (1 + |(N : ℝ) * ((a : ℝ) - x)|)) ^ A :=
              pow_le_pow_left₀ (by positivity) h12 A
          _ = (2 : ℝ) ^ A * (1 + |(N : ℝ) * ((a : ℝ) - x)|) ^ A := mul_pow _ _ _
      have hpow : (1 + (N : ℝ) * x) ^ A * ((N : ℝ) * (a : ℝ)) ≤
          (2 : ℝ) ^ (A + 1) * (1 + |(N : ℝ) * ((a : ℝ) - x)|) ^ (A + 1) := by
        calc (1 + (N : ℝ) * x) ^ A * ((N : ℝ) * (a : ℝ))
            ≤ ((2 : ℝ) ^ A * (1 + |(N : ℝ) * ((a : ℝ) - x)|) ^ A) *
              (2 * (1 + |(N : ℝ) * ((a : ℝ) - x)|)) := mul_le_mul hp1 hNa (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (A + 1) * (1 + |(N : ℝ) * ((a : ℝ) - x)|) ^ (A + 1) := by
              rw [pow_succ, pow_succ]; ring
      have hbh : ‖h ((N : ℝ) * ((a : ℝ) - x))‖ ≤ C0 / (1 + |(N : ℝ) * ((a : ℝ) - x)|) ^ (A + 1) :=
        (hb0 _).trans (div_le_div_of_nonneg_left hC0.le (by positivity)
          (pow_le_pow_right₀ (by linarith [abs_nonneg ((N : ℝ) * ((a : ℝ) - x))]) (by omega)))
      have h2le : (2 : ℝ) ^ (A + 1) ≤ (2 : ℝ) ^ (A + 6) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (N : ℝ) * ‖h ((N : ℝ) * ((a : ℝ) - x))‖ / 2
          ≤ (N : ℝ) * (C0 / (1 + |(N : ℝ) * ((a : ℝ) - x)|) ^ (A + 1)) := by
            have hmul := mul_le_mul_of_nonneg_left hbh hN0.le
            have : 0 ≤ (N : ℝ) * ‖h ((N : ℝ) * ((a : ℝ) - x))‖ := by positivity
            linarith
        _ ≤ C0 * (2 : ℝ) ^ (A + 1) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            have : (N : ℝ) * C0 * ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) =
                C0 * ((1 + (N : ℝ) * x) ^ A * ((N : ℝ) * (a : ℝ))) := by ring
            rw [this]; nlinarith [hpow]
        _ ≤ C0 * (2 : ℝ) ^ (A + 6) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) := by gcongr
    linarith
  have hfw_eq : fw_out = fw := by ext t; unfold fw_out fw w f h φ; ring
  rw [hfw_eq]
  have hstep1 := mul_le_mul_of_nonneg_left hfw2_int (by norm_num : (0 : ℝ) ≤ 1 / 8)
  linarith

/-- Main integral bound for the weighted mean sum via change of variable + IBP / Fourier zero. -/
private lemma weighted_mean_main_int_bound {Φ W : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hΦsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (hW : ∀ n : ℕ, ContDiff ℝ n W) (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) {A : ℕ}
    {C0 C1div Cibp : ℝ} (hC0 : 0 < C0) (hC1div : 0 < C1div) (hCibp : 0 < Cibp)
    (hb0 : ∀ u : ℝ, ‖phiHat Φ u‖ ≤ C0 / (1 + |u|) ^ (A + 6))
    (hb1div : ∀ u : ℝ, ‖phiHat (phiDiv Φ 1) u‖ ≤ C1div / (1 + |u|) ^ (A + 2))
    (hibp : ∀ (c₀ c₁ A_1 B : ℝ), 0 < c₁ → A_1 ≤ B → c₀ + c₁ * A_1 ≤ 1 → 2 ≤ c₀ + c₁ * B →
      ‖∫ u in A_1..B, (etaCut W (c₀ + c₁ * u) : ℂ) * phiHat Φ u‖ ≤
        ‖phiHat (phiDiv Φ 1) B‖ + Cibp * c₁ ^ A)
    {N Q₀ a : ℕ} {θ x : ℝ} (hN : 1 ≤ N) (hQ₀ : 2 ≤ Q₀) (ha : 1 ≤ a)
    (hθ : 0 < θ) (hθx : θ ≤ x) (_hx2θ : x ≤ 2 * θ) (hx4 : x ≤ 1 / 4) (hNx : 1 ≤ (N : ℝ) * x) :
    let fw : ℝ → ℂ := fun t =>
      (wCut W (Q₀ : ℝ) t : ℂ) * (((N : ℝ) / t ^ 2 : ℝ) : ℂ) *
        phiHat Φ ((N : ℝ) * ((a : ℝ) / t - x))
    ‖∫ t in (1 : ℝ)..((2 * Q₀ : ℕ) : ℝ), fw t‖ ≤
      (Real.pi * C0 * (2 : ℝ) ^ (A + 2) + C1div * (2 : ℝ) ^ (A + 2)) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) +
      (if (1 / 4 : ℝ) * θ * (Q₀ : ℝ) < (a : ℝ) then
        Cibp * (8 : ℝ) ^ A / ((a : ℝ) * ((N : ℝ) * θ) ^ A) else 0) := by
  intro fw_out
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hQ0 : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (show 0 < Q₀ by omega)
  have hx0 : 0 < x := lt_of_lt_of_le hθ hθx
  have h2Qge1 : (1 : ℝ) ≤ ((2 * Q₀ : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * Q₀ by omega)
  let w : ℝ → ℝ := wCut W (Q₀ : ℝ)
  let h : ℝ → ℂ := phiHat Φ
  let φ : ℝ → ℝ := fun t => (N : ℝ) * ((a : ℝ) / t - x)
  let f : ℝ → ℂ := fun t => (((N : ℝ) / t ^ 2 : ℝ) : ℂ) * h (φ t)
  let fw : ℝ → ℂ := fun t => (w t : ℂ) * f t
  have hφ_deriv : ∀ t : ℝ, t ≠ 0 → HasDerivAt φ (-(N : ℝ) * (a : ℝ) / t ^ 2) t := by
    intro t ht
    have h' := ((hasDerivAt_inv ht).const_mul (a : ℝ)).sub_const x |>.const_mul (N : ℝ)
    convert h' using 1
    · ext s; simp [φ, div_eq_mul_inv]
    · field_simp [ht]
  -- Change of variables on `∫ t in 1..(2 * Q₀), fw t`
  let c₀ : ℝ := 2 * (Q₀ : ℝ) * x / (a : ℝ)
  let c₁ : ℝ := 2 * (Q₀ : ℝ) / ((a : ℝ) * (N : ℝ))
  let uA : ℝ := φ ((2 * Q₀ : ℕ) : ℝ)
  let uB : ℝ := φ (1 : ℝ)
  have huAB : uA ≤ uB := by
    unfold uA uB φ
    have := div_le_div_of_nonneg_left ha0.le zero_lt_one h2Qge1
    nlinarith
  have hfw_int_eq : (∫ t in (1 : ℝ)..((2 * Q₀ : ℕ) : ℝ), fw t) =
      ((1 / (a : ℝ) : ℝ) : ℂ) * ∫ u in uA..uB, (etaCut W (c₀ + c₁ * u) : ℂ) * h u := by
    have hφdc : ContinuousOn (fun t : ℝ => -(N : ℝ) * (a : ℝ) / t ^ 2) (Set.uIcc (1 : ℝ) ((2 * Q₀ : ℕ) : ℝ)) := by
      rw [Set.uIcc_of_le h2Qge1]
      exact continuousOn_const.div (continuousOn_id.pow 2)
        (fun t ht => pow_ne_zero 2 (by change t ≠ 0; linarith [ht.1]))
    have hgc : Continuous (fun u : ℝ => (etaCut W (c₀ + c₁ * u) : ℂ) * h u) :=
      (Complex.continuous_ofReal.comp ((etaCut_contDiff hW 0).continuous.comp (by fun_prop))).mul
        (phiHat_continuous hΦ hΦsupp)
    let gC : ℝ → ℂ := fun u => (etaCut W (c₀ + c₁ * u) : ℂ) * h u
    have hre_sub := intervalIntegral.integral_comp_mul_deriv (a := (1 : ℝ)) (b := ((2 * Q₀ : ℕ) : ℝ))
      (f := φ) (f' := fun t => -(N : ℝ) * (a : ℝ) / t ^ 2) (g := fun u => (gC u).re)
      (fun t ht => hφ_deriv t (by rw [Set.uIcc_of_le h2Qge1] at ht; linarith [ht.1]))
      hφdc (Complex.continuous_re.comp hgc)
    have him_sub := intervalIntegral.integral_comp_mul_deriv (a := (1 : ℝ)) (b := ((2 * Q₀ : ℕ) : ℝ))
      (f := φ) (f' := fun t => -(N : ℝ) * (a : ℝ) / t ^ 2) (g := fun u => (gC u).im)
      (fun t ht => hφ_deriv t (by rw [Set.uIcc_of_le h2Qge1] at ht; linarith [ht.1]))
      hφdc (Complex.continuous_im.comp hgc)
    simp only [Function.comp_def] at hre_sub him_sub
    have hφc_u : ContinuousOn φ (Set.uIcc (1 : ℝ) ((2 * Q₀ : ℕ) : ℝ)) := by
      rw [Set.uIcc_of_le h2Qge1]; unfold φ
      exact continuousOn_const.mul ((continuousOn_const.div continuousOn_id
        (fun t ht => by change t ≠ 0; linarith [ht.1])).sub continuousOn_const)
    have hsub' : (∫ t in (1 : ℝ)..((2 * Q₀ : ℕ) : ℝ),
        (-(N : ℝ) * (a : ℝ) / t ^ 2 : ℝ) • gC (φ t)) = ∫ u in uB..uA, gC u := by
      have hlhs : (fun t : ℝ => (-(N : ℝ) * (a : ℝ) / t ^ 2 : ℝ) • gC (φ t)) =
          fun t => ((((gC (φ t)).re * (-(N : ℝ) * (a : ℝ) / t ^ 2) : ℝ) : ℂ)) +
            ((((gC (φ t)).im * (-(N : ℝ) * (a : ℝ) / t ^ 2) : ℝ) : ℂ)) * Complex.I := by
        ext t
        rw [Complex.real_smul]
        conv_lhs => rw [← Complex.re_add_im (gC (φ t))]
        push_cast; ring
      have hrhs : gC = fun u => (((gC u).re : ℝ) : ℂ) + (((gC u).im : ℝ) : ℂ) * Complex.I := by
        ext u; exact (Complex.re_add_im (gC u)).symm
      have hint_l1 : IntervalIntegrable
          (fun t : ℝ => ((((gC (φ t)).re * (-(N : ℝ) * (a : ℝ) / t ^ 2) : ℝ) : ℂ)))
          volume (1 : ℝ) ((2 * Q₀ : ℕ) : ℝ) :=
        (Complex.continuous_ofReal.comp_continuousOn
          (((Complex.continuous_re.comp hgc).comp_continuousOn hφc_u).mul hφdc)).intervalIntegrable
      have hint_l2 : IntervalIntegrable
          (fun t : ℝ => ((((gC (φ t)).im * (-(N : ℝ) * (a : ℝ) / t ^ 2) : ℝ) : ℂ)) * Complex.I)
          volume (1 : ℝ) ((2 * Q₀ : ℕ) : ℝ) :=
        ((Complex.continuous_ofReal.comp_continuousOn
          (((Complex.continuous_im.comp hgc).comp_continuousOn hφc_u).mul hφdc)).mul
          continuousOn_const).intervalIntegrable
      have hint_r1 : IntervalIntegrable (fun u : ℝ => (((gC u).re : ℝ) : ℂ)) volume uB uA :=
        (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hgc)).intervalIntegrable uB uA
      have hint_r2 : IntervalIntegrable (fun u : ℝ => (((gC u).im : ℝ) : ℂ) * Complex.I) volume uB uA :=
        ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp hgc)).mul continuous_const).intervalIntegrable uB uA
      rw [hlhs, intervalIntegral.integral_add hint_l1 hint_l2, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hre_sub, him_sub]
      conv_rhs => rw [hrhs]
      rw [intervalIntegral.integral_add hint_r1 hint_r2, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    have hcongr : ∀ t ∈ Set.uIcc (1 : ℝ) ((2 * Q₀ : ℕ) : ℝ),
        fw t = (-((1 / (a : ℝ) : ℝ) : ℂ)) *
          ((-(N : ℝ) * (a : ℝ) / t ^ 2 : ℝ) • gC (φ t)) := by
      intro t ht
      rw [Set.uIcc_of_le h2Qge1] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have harg : c₀ + c₁ * φ t = 2 * (Q₀ : ℝ) / t := by
        unfold c₀ c₁ φ; field_simp [ha0.ne', hN0.ne', ht0]; ring
      unfold gC
      rw [harg]
      unfold fw w wCut f
      rw [Complex.real_smul]
      have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      push_cast
      field_simp [haC, htC]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      hsub', intervalIntegral.integral_symm uB uA]
    unfold gC; ring
  -- Bound `‖∫ t in 1..(2 * Q₀), fw t‖` by cases on `(1/4) * θ * Q₀ < a`
  have hmain_int_bound : ‖∫ t in (1 : ℝ)..((2 * Q₀ : ℕ) : ℝ), fw t‖ ≤
      (Real.pi * C0 * (2 : ℝ) ^ (A + 2) + C1div * (2 : ℝ) ^ (A + 2)) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) +
      (if (1 / 4 : ℝ) * θ * (Q₀ : ℝ) < (a : ℝ) then
        Cibp * (8 : ℝ) ^ A / ((a : ℝ) * ((N : ℝ) * θ) ^ A) else 0) := by
    rw [hfw_int_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (a : ℝ))]
    by_cases hbig : (1 / 4 : ℝ) * θ * (Q₀ : ℝ) < (a : ℝ)
    · rw [ite_eq_left hbig]
      have hc₁pos : 0 < c₁ := by unfold c₁; positivity
      have hcA : c₀ + c₁ * uA ≤ 1 := by
        unfold c₀ c₁ uA φ
        push_cast
        have : 2 * (Q₀ : ℝ) * x / (a : ℝ) +
            2 * (Q₀ : ℝ) / ((a : ℝ) * (N : ℝ)) * ((N : ℝ) * ((a : ℝ) / (2 * (Q₀ : ℝ)) - x)) = 1 := by
          field_simp [ha0.ne', hN0.ne', hQ0.ne']; ring
        linarith
      have hcB : 2 ≤ c₀ + c₁ * uB := by
        unfold c₀ c₁ uB φ
        have : 2 * (Q₀ : ℝ) * x / (a : ℝ) +
            2 * (Q₀ : ℝ) / ((a : ℝ) * (N : ℝ)) * ((N : ℝ) * ((a : ℝ) / 1 - x)) = 2 * (Q₀ : ℝ) := by
          field_simp [ha0.ne', hN0.ne']; ring
        have hQ2 : (2 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ₀
        linarith
      have hib := hibp c₀ c₁ uA uB hc₁pos huAB hcA hcB
      have hc₁le : c₁ ≤ 8 / ((N : ℝ) * θ) := by
        unfold c₁
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hc₁pow : c₁ ^ A ≤ (8 : ℝ) ^ A / ((N : ℝ) * θ) ^ A := by
        calc c₁ ^ A ≤ (8 / ((N : ℝ) * θ)) ^ A := pow_le_pow_left₀ hc₁pos.le hc₁le A
          _ = (8 : ℝ) ^ A / ((N : ℝ) * θ) ^ A := div_pow _ _ _
      have huB_bound : ‖phiHat (phiDiv Φ 1) uB‖ ≤ C1div * (2 : ℝ) ^ (A + 2) / (1 + (N : ℝ) * x) ^ A := by
        have huB_ge : (N : ℝ) * x / 2 ≤ |uB| := by
          unfold uB φ
          have : (N : ℝ) * x / 2 ≤ (N : ℝ) * ((a : ℝ) / 1 - x) := by nlinarith
          exact this.trans (le_abs_self _)
        have h12 : 1 + (N : ℝ) * x ≤ 2 * (1 + |uB|) := by linarith
        have hpA : (1 + (N : ℝ) * x) ^ A ≤ (2 : ℝ) ^ A * (1 + |uB|) ^ A := by
          calc (1 + (N : ℝ) * x) ^ A ≤ (2 * (1 + |uB|)) ^ A := pow_le_pow_left₀ (by positivity) h12 A
            _ = (2 : ℝ) ^ A * (1 + |uB|) ^ A := mul_pow _ _ _
        have h2le : (2 : ℝ) ^ A ≤ (2 : ℝ) ^ (A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        calc ‖phiHat (phiDiv Φ 1) uB‖ ≤ C1div / (1 + |uB|) ^ (A + 2) := hb1div uB
          _ ≤ C1div / (1 + |uB|) ^ A := div_le_div_of_nonneg_left hC1div.le (by positivity)
              (pow_le_pow_right₀ (by linarith [abs_nonneg uB]) (by omega))
          _ ≤ C1div * (2 : ℝ) ^ A / (1 + (N : ℝ) * x) ^ A := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hpA]
          _ ≤ C1div * (2 : ℝ) ^ (A + 2) / (1 + (N : ℝ) * x) ^ A := by gcongr
      calc 1 / (a : ℝ) * ‖∫ u in uA..uB, (etaCut W (c₀ + c₁ * u) : ℂ) * h u‖
          ≤ 1 / (a : ℝ) * (C1div * (2 : ℝ) ^ (A + 2) / (1 + (N : ℝ) * x) ^ A +
              Cibp * ((8 : ℝ) ^ A / ((N : ℝ) * θ) ^ A)) := by
            refine mul_le_mul_of_nonneg_left (hib.trans (add_le_add huB_bound
              (mul_le_mul_of_nonneg_left hc₁pow hCibp.le))) (by positivity)
        _ ≤ _ := by
            have : 0 ≤ Real.pi * C0 * (2 : ℝ) ^ (A + 2) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) := by positivity
            have h1 : 1 / (a : ℝ) * (C1div * (2 : ℝ) ^ (A + 2) / (1 + (N : ℝ) * x) ^ A +
                Cibp * ((8 : ℝ) ^ A / ((N : ℝ) * θ) ^ A)) =
                C1div * (2 : ℝ) ^ (A + 2) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) +
                Cibp * (8 : ℝ) ^ A / ((a : ℝ) * ((N : ℝ) * θ) ^ A) := by ring
            rw [h1]; linarith [show (Real.pi * C0 * (2 : ℝ) ^ (A + 2) + C1div * (2 : ℝ) ^ (A + 2)) /
              ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) =
              Real.pi * C0 * (2 : ℝ) ^ (A + 2) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) +
              C1div * (2 : ℝ) ^ (A + 2) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) by ring]
    · rw [ite_eq_right hbig, add_zero]
      push Not at hbig
      -- Here `a ≤ (1/4) * θ * Q₀`, so `etaCut W (c₀ + c₁ * u) = 1` for all `u ≥ -N*x/2`!
      have hh_int : Integrable h := by
        refine (integral_inv_one_add_abs_sq_le.1.const_mul C0).mono'
          (phiHat_continuous hΦ hΦsupp).aestronglyMeasurable (Filter.Eventually.of_forall (fun u => ?_))
        calc ‖h u‖ ≤ C0 / (1 + |u|) ^ (A + 6) := hb0 u
          _ ≤ C0 / (1 + |u|) ^ 2 := div_le_div_of_nonneg_left hC0.le (by positivity)
              (pow_le_pow_right₀ (by linarith [abs_nonneg u]) (by omega))
          _ = C0 * (1 / (1 + |u|) ^ 2) := by ring
      let ind : ℝ → ℂ := Set.indicator (Set.Ioc uA uB) (fun u => (etaCut W (c₀ + c₁ * u) : ℂ) * h u)
      have hind_int : Integrable ind := by
        have hc : Continuous (fun u => (etaCut W (c₀ + c₁ * u) : ℂ) * h u) :=
          (Complex.continuous_ofReal.comp ((etaCut_contDiff hW 0).continuous.comp (by fun_prop))).mul
            (phiHat_continuous hΦ hΦsupp)
        exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self |>.integrable_indicator measurableSet_Ioc
      have heq_sub : (∫ u in uA..uB, (etaCut W (c₀ + c₁ * u) : ℂ) * h u) =
          ∫ u : ℝ, (ind u - h u) := by
        rw [integral_sub hind_int hh_int, phiHat_integral_zero hΦ hΦsupp, sub_zero,
          MeasureTheory.integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le huAB]
      rw [heq_sub]
      have huA_le : uA ≤ -((N : ℝ) * x) / 2 := by
        unfold uA φ
        have ha2Q : (a : ℝ) / ((2 * Q₀ : ℕ) : ℝ) ≤ x / 2 := by
          push_cast
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        nlinarith
      have huB_ge : (N : ℝ) * x / 2 ≤ uB := by
        unfold uB φ; nlinarith
      have hdiff_dom : ∀ u : ℝ,
          ‖ind u - h u‖ ≤ (C0 * (2 : ℝ) ^ A / (1 + (N : ℝ) * x) ^ A) * (1 / (1 + |u|) ^ 2) := by
        intro u
        by_cases hu : |u| < (N : ℝ) * x / 2
        · -- Inside `|u| < N*x/2`, `u ∈ (uA, uB]` AND `c₀ + c₁ * u ≥ 2`, so `ind u = h u`!
          have hlt := abs_lt.mp hu
          have hmem : u ∈ Set.Ioc uA uB := ⟨by linarith, by linarith⟩
          have hcge2 : 2 ≤ c₀ + c₁ * u := by
            unfold c₀ c₁
            have h1 : x / 2 < x + u / (N : ℝ) := by
              have : -(x / 2) < u / (N : ℝ) := by rw [lt_div_iff₀ hN0]; linarith
              linarith
            have h2 : 2 * (Q₀ : ℝ) * x / (a : ℝ) + 2 * (Q₀ : ℝ) / ((a : ℝ) * (N : ℝ)) * u =
                2 * (Q₀ : ℝ) * (x + u / (N : ℝ)) / (a : ℝ) := by field_simp [ha0.ne', hN0.ne']
            rw [h2, le_div_iff₀ ha0]
            nlinarith
          have hind_u : ind u = h u := by
            unfold ind
            rw [Set.indicator_of_mem hmem, etaCut_eq_one_of_ge_two (hW 0).continuous hWsupp hW0 hWpos hcge2]
            simp
          rw [hind_u, sub_self, norm_zero]
          positivity
        · push Not at hu
          have hle1 : ‖ind u - h u‖ ≤ ‖h u‖ := by
            unfold ind
            by_cases hm : u ∈ Set.Ioc uA uB
            · rw [Set.indicator_of_mem hm]
              have hwb := etaCut_bounds (hW 0).continuous hWsupp hW0 hWpos (c₀ + c₁ * u)
              have hsub : (etaCut W (c₀ + c₁ * u) : ℂ) * h u - h u =
                  ((etaCut W (c₀ + c₁ * u) - 1 : ℝ) : ℂ) * h u := by push_cast; ring
              rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have habs : |etaCut W (c₀ + c₁ * u) - 1| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith [hwb.1, hwb.2]
              exact mul_le_of_le_one_left (norm_nonneg _) habs
            · rw [Set.indicator_of_notMem hm, zero_sub, norm_neg]
          have h12 : 1 + (N : ℝ) * x ≤ 2 * (1 + |u|) := by linarith
          have hpA : (1 + (N : ℝ) * x) ^ A ≤ (2 : ℝ) ^ A * (1 + |u|) ^ A := by
            calc (1 + (N : ℝ) * x) ^ A ≤ (2 * (1 + |u|)) ^ A := pow_le_pow_left₀ (by positivity) h12 A
              _ = (2 : ℝ) ^ A * (1 + |u|) ^ A := mul_pow _ _ _
          calc ‖ind u - h u‖ ≤ ‖h u‖ := hle1
            _ ≤ C0 / (1 + |u|) ^ (A + 6) := hb0 u
            _ ≤ C0 / (1 + |u|) ^ (A + 2) := div_le_div_of_nonneg_left hC0.le (by positivity)
                (pow_le_pow_right₀ (by linarith [abs_nonneg u]) (by omega))
            _ = (C0 / (1 + |u|) ^ A) * (1 / (1 + |u|) ^ 2) := by
                rw [pow_add, ← div_div, div_eq_mul_one_div]
            _ ≤ (C0 * (2 : ℝ) ^ A / (1 + (N : ℝ) * x) ^ A) * (1 / (1 + |u|) ^ 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hpA]
      let K := C0 * (2 : ℝ) ^ A / (1 + (N : ℝ) * x) ^ A
      have hKint : Integrable (fun u : ℝ => K * (1 / (1 + |u|) ^ 2)) :=
        integral_inv_one_add_abs_sq_le.1.const_mul K
      have hnorm_le : ‖∫ u : ℝ, (ind u - h u)‖ ≤ Real.pi * C0 * (2 : ℝ) ^ A / (1 + (N : ℝ) * x) ^ A := by
        calc ‖∫ u : ℝ, (ind u - h u)‖
            ≤ ∫ u : ℝ, ‖ind u - h u‖ := MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ u : ℝ, K * (1 / (1 + |u|) ^ 2) :=
              MeasureTheory.integral_mono (hind_int.sub hh_int).norm hKint hdiff_dom
          _ = K * ∫ u : ℝ, (1 : ℝ) / (1 + |u|) ^ 2 := integral_const_mul _ _
          _ ≤ K * Real.pi := mul_le_mul_of_nonneg_left integral_inv_one_add_abs_sq_le.2 (by positivity)
          _ = Real.pi * C0 * (2 : ℝ) ^ A / (1 + (N : ℝ) * x) ^ A := by unfold K; ring
      have h2le : (2 : ℝ) ^ A ≤ (2 : ℝ) ^ (A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc 1 / (a : ℝ) * ‖∫ u : ℝ, (ind u - h u)‖
          ≤ 1 / (a : ℝ) * (Real.pi * C0 * (2 : ℝ) ^ A / (1 + (N : ℝ) * x) ^ A) :=
            mul_le_mul_of_nonneg_left hnorm_le (by positivity)
        _ ≤ Real.pi * C0 * (2 : ℝ) ^ (A + 2) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) := by
            have : 1 / (a : ℝ) * (Real.pi * C0 * (2 : ℝ) ^ A / (1 + (N : ℝ) * x) ^ A) =
                Real.pi * C0 * (2 : ℝ) ^ A / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) := by ring
            rw [this]; gcongr
        _ ≤ (Real.pi * C0 * (2 : ℝ) ^ (A + 2) + C1div * (2 : ℝ) ^ (A + 2)) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            linarith [show 0 ≤ C1div * (2 : ℝ) ^ (A + 2) by positivity]
  have hfw_eq : fw_out = fw := by ext t; unfold fw_out fw w f h φ; ring
  rw [hfw_eq]
  exact hmain_int_bound

/-- Weighted mean sum bound using 2nd-order Euler-Maclaurin + IBP on `etaCut`. -/
lemma weighted_mean_sum_bound {Φ W : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hΦsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (hW : ∀ n : ℕ, ContDiff ℝ n W) (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N Q₀ a : ℕ) (θ x : ℝ),
      1 ≤ N → 2 ≤ Q₀ → 1 ≤ a → 0 < θ → θ ≤ x → x ≤ 2 * θ → x ≤ 1 / 4 →
      1 ≤ (N : ℝ) * x →
      ‖∑ q ∈ Finset.Icc 1 (2 * Q₀),
        (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((N : ℝ) / (q : ℝ) ^ 2 : ℝ) : ℂ) *
          phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))‖ ≤
        C * (((N : ℝ) * x ^ 2) ^ 2 / (a : ℝ) ^ 3 + 1 / ((N : ℝ) ^ 2 * (a : ℝ) ^ 3) +
          1 / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) +
          if (1 / 4 : ℝ) * θ * (Q₀ : ℝ) < (a : ℝ) then 1 / ((a : ℝ) * ((N : ℝ) * θ) ^ A) else 0) := by
  obtain ⟨C0, hC0, hb0⟩ := phiHat_decay hΦ hΦsupp (A + 6)
  obtain ⟨C1, hC1, hb1⟩ := phiHat_deriv_decay hΦ hΦsupp 6
  obtain ⟨C2, hC2, hb2⟩ := phiHat_deriv2_decay hΦ hΦsupp 6
  obtain ⟨C1div, hC1div, hb1div⟩ :=
    phiHat_decay (phiDiv_contDiff hΦ hΦsupp 1) (phiDiv_supp hΦsupp 1) (A + 2)
  obtain ⟨Cw, hCw, hWder⟩ := wCut_deriv_bounds hW hWsupp hW0 hWpos
  obtain ⟨Cibp, hCibp, hibp⟩ := ibp_eta_phiHat hΦ hΦsupp hW hWsupp hW0 hWpos A hA
  let Ctot : ℝ := 100 * Real.pi * (1 + Cw) * (C0 + C1 + C2 + C1div + Cibp) * (8 : ℝ) ^ (A + 6)
  refine ⟨Ctot, by positivity, ?_⟩
  intro N Q₀ a θ x hN hQ₀ ha hθ hθx hx2θ hx4 hNx
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hx0 : 0 < x := lt_of_lt_of_le hθ hθx
  let fw : ℝ → ℂ := fun t =>
    (wCut W (Q₀ : ℝ) t : ℂ) * (((N : ℝ) / t ^ 2 : ℝ) : ℂ) *
      phiHat Φ ((N : ℝ) * ((a : ℝ) / t - x))
  have hem := weighted_mean_em_bound hΦ hΦsupp hW hWsupp hW0 hWpos hC0 hC1 hC2 hCw
    hb0 hb1 hb2 hWder hN hQ₀ ha hθ hθx hx4 hNx
  have hmain_int := weighted_mean_main_int_bound hΦ hΦsupp hW hWsupp hW0 hWpos hC0 hC1div hCibp
    hb0 hb1div hibp hN hQ₀ ha hθ hθx hx2θ hx4 hNx
  have htri : ‖∑ q ∈ Finset.Icc 1 (2 * Q₀), fw (q : ℝ)‖ ≤
      ‖(∑ q ∈ Finset.Icc 1 (2 * Q₀), fw (q : ℝ)) - ∫ t in (1 : ℝ)..((2 * Q₀ : ℕ) : ℝ), fw t‖ +
      ‖∫ t in (1 : ℝ)..((2 * Q₀ : ℕ) : ℝ), fw t‖ := by
    simpa using norm_add_le
      ((∑ q ∈ Finset.Icc 1 (2 * Q₀), fw (q : ℝ)) - ∫ t in (1 : ℝ)..((2 * Q₀ : ℕ) : ℝ), fw t)
      (∫ t in (1 : ℝ)..((2 * Q₀ : ℕ) : ℝ), fw t)
  have h2to8 : (2 : ℝ) ^ (A + 6) ≤ (8 : ℝ) ^ (A + 6) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2to8' : (2 : ℝ) ^ (A + 2) ≤ (8 : ℝ) ^ (A + 6) :=
    (pow_le_pow_right₀ (by norm_num) (by omega)).trans h2to8
  have h8to8 : (8 : ℝ) ^ A ≤ (8 : ℝ) ^ (A + 6) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1le8 : (1 : ℝ) ≤ (8 : ℝ) ^ (A + 6) := one_le_pow₀ (by norm_num)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hK1 : (1 / 8 : ℝ) * (50 * Real.pi * (1 + Cw) * (C0 + C1 + C2)) ≤ Ctot := by
    calc (1 / 8 : ℝ) * (50 * Real.pi * (1 + Cw) * (C0 + C1 + C2))
        ≤ (100 * Real.pi * (1 + Cw)) * (C0 + C1 + C2 + C1div + Cibp) := by
          have h1 : (1 / 8 : ℝ) * (50 * Real.pi * (1 + Cw)) ≤ 100 * Real.pi * (1 + Cw) := by
            have : 0 ≤ Real.pi * (1 + Cw) := by positivity
            linarith
          have h2 : C0 + C1 + C2 ≤ C0 + C1 + C2 + C1div + Cibp := by linarith
          have heq : (1 / 8 : ℝ) * (50 * Real.pi * (1 + Cw) * (C0 + C1 + C2)) =
              ((1 / 8 : ℝ) * (50 * Real.pi * (1 + Cw))) * (C0 + C1 + C2) := by ring
          rw [heq]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ Ctot := by
          unfold Ctot
          simpa using mul_le_mul_of_nonneg_left h1le8
            (show 0 ≤ 100 * Real.pi * (1 + Cw) * (C0 + C1 + C2 + C1div + Cibp) by positivity)
  have hK2 : C0 * (2 : ℝ) ^ (A + 6) + Real.pi * C0 * (2 : ℝ) ^ (A + 2) + C1div * (2 : ℝ) ^ (A + 2) ≤ Ctot := by
    have h1 : C0 * (2 : ℝ) ^ (A + 6) ≤ C0 * (8 : ℝ) ^ (A + 6) := mul_le_mul_of_nonneg_left h2to8 hC0.le
    have h2 : Real.pi * C0 * (2 : ℝ) ^ (A + 2) ≤ Real.pi * C0 * (8 : ℝ) ^ (A + 6) :=
      mul_le_mul_of_nonneg_left h2to8' (by positivity)
    have h3 : C1div * (2 : ℝ) ^ (A + 2) ≤ C1div * (8 : ℝ) ^ (A + 6) :=
      mul_le_mul_of_nonneg_left h2to8' hC1div.le
    have h4 : C0 + Real.pi * C0 + C1div ≤ 100 * Real.pi * (1 + Cw) * (C0 + C1 + C2 + C1div + Cibp) := by
      have hcoeff : 1 + Real.pi ≤ 100 * Real.pi * (1 + Cw) := by nlinarith [hpi3, hCw]
      have hsum : C0 + Real.pi * C0 + C1div ≤ (1 + Real.pi) * (C0 + C1 + C2 + C1div + Cibp) := by
        nlinarith [hpi3, hC0, hC1, hC2, hC1div, hCibp]
      exact hsum.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))
    calc C0 * (2 : ℝ) ^ (A + 6) + Real.pi * C0 * (2 : ℝ) ^ (A + 2) + C1div * (2 : ℝ) ^ (A + 2)
        ≤ (C0 + Real.pi * C0 + C1div) * (8 : ℝ) ^ (A + 6) := by
          linarith [show (C0 + Real.pi * C0 + C1div) * (8 : ℝ) ^ (A + 6) =
            C0 * (8 : ℝ) ^ (A + 6) + Real.pi * C0 * (8 : ℝ) ^ (A + 6) + C1div * (8 : ℝ) ^ (A + 6) by ring]
      _ ≤ Ctot := mul_le_mul_of_nonneg_right h4 (by positivity)
  have hK3 : Cibp * (8 : ℝ) ^ A ≤ Ctot := by
    have h1 : Cibp * (8 : ℝ) ^ A ≤ Cibp * (8 : ℝ) ^ (A + 6) := mul_le_mul_of_nonneg_left h8to8 hCibp.le
    have h2 : Cibp ≤ 100 * Real.pi * (1 + Cw) * (C0 + C1 + C2 + C1div + Cibp) := by
      have hcoeff : 1 ≤ 100 * Real.pi * (1 + Cw) := by nlinarith [hpi3, hCw]
      have hsum : Cibp ≤ C0 + C1 + C2 + C1div + Cibp := by linarith
      calc Cibp = 1 * Cibp := (one_mul _).symm
        _ ≤ (100 * Real.pi * (1 + Cw)) * (C0 + C1 + C2 + C1div + Cibp) :=
            mul_le_mul hcoeff hsum hCibp.le (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hterm_if : (if (1 / 4 : ℝ) * θ * (Q₀ : ℝ) < (a : ℝ) then
      Cibp * (8 : ℝ) ^ A / ((a : ℝ) * ((N : ℝ) * θ) ^ A) else 0) ≤
      Ctot * (if (1 / 4 : ℝ) * θ * (Q₀ : ℝ) < (a : ℝ) then 1 / ((a : ℝ) * ((N : ℝ) * θ) ^ A) else 0) := by
    split_ifs
    · rw [mul_one_div]; exact div_le_div_of_nonneg_right hK3 (by positivity)
    · simp
  have hden1 : 0 ≤ ((N : ℝ) * x ^ 2) ^ 2 / (a : ℝ) ^ 3 + 1 / ((N : ℝ) ^ 2 * (a : ℝ) ^ 3) := by positivity
  have hden2 : 0 ≤ 1 / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) := by positivity
  calc ‖∑ q ∈ Finset.Icc 1 (2 * Q₀), fw (q : ℝ)‖
      ≤ ‖(∑ q ∈ Finset.Icc 1 (2 * Q₀), fw (q : ℝ)) - ∫ t in (1 : ℝ)..((2 * Q₀ : ℕ) : ℝ), fw t‖ +
        ‖∫ t in (1 : ℝ)..((2 * Q₀ : ℕ) : ℝ), fw t‖ := htri
    _ ≤ (C0 * (2 : ℝ) ^ (A + 6) + Real.pi * C0 * (2 : ℝ) ^ (A + 2) + C1div * (2 : ℝ) ^ (A + 2)) *
          (1 / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A)) +
        ((1 / 8 : ℝ) * (50 * Real.pi * (1 + Cw) * (C0 + C1 + C2))) *
          (((N : ℝ) * x ^ 2) ^ 2 / (a : ℝ) ^ 3 + 1 / ((N : ℝ) ^ 2 * (a : ℝ) ^ 3)) +
        (if (1 / 4 : ℝ) * θ * (Q₀ : ℝ) < (a : ℝ) then
          Cibp * (8 : ℝ) ^ A / ((a : ℝ) * ((N : ℝ) * θ) ^ A) else 0) := by
        linarith [hem, hmain_int, show (Real.pi * C0 * (2 : ℝ) ^ (A + 2) + C1div * (2 : ℝ) ^ (A + 2)) /
            ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) +
            C0 * (2 : ℝ) ^ (A + 6) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A) =
            (C0 * (2 : ℝ) ^ (A + 6) + Real.pi * C0 * (2 : ℝ) ^ (A + 2) + C1div * (2 : ℝ) ^ (A + 2)) *
              (1 / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A)) by ring]
    _ ≤ Ctot * (1 / ((a : ℝ) * (1 + (N : ℝ) * x) ^ A)) +
        Ctot * (((N : ℝ) * x ^ 2) ^ 2 / (a : ℝ) ^ 3 + 1 / ((N : ℝ) ^ 2 * (a : ℝ) ^ 3)) +
        Ctot * (if (1 / 4 : ℝ) * θ * (Q₀ : ℝ) < (a : ℝ) then 1 / ((a : ℝ) * ((N : ℝ) * θ) ^ A) else 0) := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hK2 hden2) (mul_le_mul_of_nonneg_right hK1 hden1)) hterm_if
    _ = _ := by ring

end
end Conjectures.TriangleLogSaving.F05cV2
