import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsHyperbolaCore

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Smooth-`q'` Telescoping Hyperbola Core (`ScsSmoothHypCore`).

Replaces the sharp top cutoff `scsTopW P θ` (which had `q'`-derivative `P = x^(1/9)`)
with an exact smooth telescoping average over the Dirichlet hyperbola parameter `U ∈ [√x/4, √x/2]`
weighted by `scsHypWeight x U := scsHypW ((U - 1)/√x) - scsHypW (U/√x)`, where
`scsHypW t := 1 - scsDyadStep (2 * t)` has `O(1)` derivatives everywhere!

Exports:
1. `scsHypW`, `scsExpStep` (with universal `C^r` derivative bounds `scsExpStep_iteratedDeriv_bound`),
   `scsHypWeight`, and exact telescoping identities `sum_scsHypWeight_eq_one`,
   `sum_scsHypWeight_prefix`, `sum_scsHypWeight_gt`.
2. `scs_hyperbola_at_U`: exact Dirichlet hyperbola at any `U ∈ [√x/4, ⌊√x⌋₊]`.
3. `scs_main_sharp_U_diff`: main-term invariance `|Main_sharp(x, U, h) - Main_Q| ≤ C * x^(3/4 + 3δ)`.
4. `scsSmoothSum1`, `scsSmoothSum2`, and `scs_smooth_avg_hyperbola`: reduces
   `|∑_{n ≤ x} τ₃(n) d(n + h) - Main_Q|` to `|scsSmoothSum1 x h| + |scsSmoothSum2 x h| + O(x^(3/4 + 4δ))`.
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter BigOperators
open scoped Topology ContDiff

/-! ### 1. `scsHypW`, `scsExpStep`, and `scsHypWeight` telescoping -/

/-- Smooth hyperbola cutoff: `1` on `(-∞, 1/4]`, `0` on `[1/2, ∞)`, `ContDiff ℝ ∞`, `O(1)` derivatives. -/
def scsHypW (t : ℝ) : ℝ := 1 - scsDyadStep (2 * t)

/-- Exponential-coordinate smooth step `scsDyadStep (exp t)`: `0` on `(-∞, -log 2]`, `1` on `[0, ∞)`. -/
def scsExpStep (t : ℝ) : ℝ := scsDyadStep (Real.exp t)

/-- Discrete telescoping hyperbola weights on `U ∈ Icc 1 ⌊√x⌋₊`. -/
def scsHypWeight (x : ℝ) (U : ℕ) : ℝ :=
  scsHypW (((U - 1 : ℕ) : ℝ) / Real.sqrt x) - scsHypW ((U : ℝ) / Real.sqrt x)

theorem scsHypW_contDiff : ContDiff ℝ ∞ scsHypW :=
  contDiff_const.sub (scsDyadStep_contDiff.comp (contDiff_const.mul contDiff_id))

theorem scsHypW_nonneg (t : ℝ) : 0 ≤ scsHypW t := by
  unfold scsHypW; linarith [scsDyadStep_le_one (2 * t)]

theorem scsHypW_le_one (t : ℝ) : scsHypW t ≤ 1 := by
  unfold scsHypW; linarith [scsDyadStep_nonneg (2 * t)]

theorem scsHypW_one_of_le_quarter {t : ℝ} (ht : t ≤ 1 / 4) : scsHypW t = 1 := by
  unfold scsHypW; rw [scsDyadStep_zero_of_le_half (by linarith), sub_zero]

theorem scsHypW_zero_of_half_le {t : ℝ} (ht : 1 / 2 ≤ t) : scsHypW t = 0 := by
  unfold scsHypW; rw [scsDyadStep_one_of_one_le (by linarith), sub_self]

theorem scsDyadStep_monotone : Monotone scsDyadStep := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

theorem scsTau3_nonneg (n : ℕ) : 0 ≤ scsTau3 n :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem scsHypW_antitone : Antitone scsHypW := fun x y h => by
  unfold scsHypW; linarith [scsDyadStep_monotone (by linarith : 2 * x ≤ 2 * y)]

theorem scsExpStep_contDiff : ContDiff ℝ ∞ scsExpStep :=
  scsDyadStep_contDiff.comp Real.contDiff_exp

theorem scsExpStep_nonneg (t : ℝ) : 0 ≤ scsExpStep t :=
  scsDyadStep_nonneg (Real.exp t)

theorem scsExpStep_le_one (t : ℝ) : scsExpStep t ≤ 1 :=
  scsDyadStep_le_one (Real.exp t)

theorem scsExpStep_zero_of_le_neg_log2 {t : ℝ} (ht : t ≤ -Real.log 2) : scsExpStep t = 0 := by
  unfold scsExpStep
  apply scsDyadStep_zero_of_le_half
  calc Real.exp t ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr ht
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

theorem scsExpStep_one_of_nonneg {t : ℝ} (ht : 0 ≤ t) : scsExpStep t = 1 := by
  unfold scsExpStep
  exact scsDyadStep_one_of_one_le (Real.one_le_exp ht)

/-- Universal `C^r` derivative bound for `scsExpStep` on all of `ℝ` (compactly supported derivatives!). -/
theorem scsExpStep_iteratedDeriv_bound (r : ℕ) :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ t : ℝ, |iteratedDeriv r scsExpStep t| ≤ C_r := by
  have hcont : Continuous (iteratedDeriv r scsExpStep) :=
    scsExpStep_contDiff.continuous_iteratedDeriv r (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 1 + 1, by positivity, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (-2 : ℝ) 1
  · exact (hM t ht).trans (by linarith [le_max_left M 1])
  · rcases eq_or_ne r 0 with rfl | hr0
    · simp only [iteratedDeriv_zero, abs_of_nonneg (scsExpStep_nonneg t)]
      linarith [scsExpStep_le_one t, le_max_right M 1]
    · have hconst_zero : ∀ (c : ℝ), iteratedDeriv r (fun _ : ℝ => c) t = 0 := fun c => by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        rw [iteratedDeriv_succ']
        have h0 : deriv (fun _ : ℝ => c) = fun _ => (0 : ℝ) := funext fun _ => deriv_const _ _
        rw [h0]; clear h0 hr0
        have hzero_m : ∀ (m : ℕ) (x : ℝ), iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) x = 0 := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro x
            rw [iteratedDeriv_succ, show iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext ih, deriv_const]
        exact hzero_m m t
      have hlog2_lt : Real.log 2 < 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        have hlt : Real.log 2 < 2 - 1 := by
          have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
          exact this
        linarith
      have hhor : t < -2 ∨ 1 < t := by
        simp only [Set.mem_Icc] at ht
        rcases lt_or_ge t (-2) with h | h
        · exact Or.inl h
        · exact Or.inr (lt_of_not_ge fun h2 => ht ⟨h, h2⟩)
      have hzero : iteratedDeriv r scsExpStep t = 0 := by
        rcases hhor with hlt | hgt
        · have hev : scsExpStep =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds (by linarith : t < -Real.log 2)] with y hy
            exact scsExpStep_zero_of_le_neg_log2 hy.le
          rw [hev.iteratedDeriv_eq, hconst_zero]
        · have hev : scsExpStep =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds (by linarith : (0 : ℝ) < t)] with y hy
            exact scsExpStep_one_of_nonneg hy.le
          rw [hev.iteratedDeriv_eq, hconst_zero]
      rw [hzero, abs_zero]; positivity

/-- Lipschitz bound on `scsDyadStep` and `scsHypW` (`C_lip > 0`). -/
theorem scs_step_lipschitz :
    ∃ L : ℝ, 0 < L ∧
      (∀ s t : ℝ, |scsDyadStep s - scsDyadStep t| ≤ L * |s - t|) ∧
      (∀ s t : ℝ, |scsHypW s - scsHypW t| ≤ 2 * L * |s - t|) := by
  obtain ⟨C₁, hC₁_pos, hC₁_step, _, _⟩ := scs_smooth_iteratedDeriv_bounds 1
  refine ⟨C₁, hC₁_pos, fun s t => ?_, fun s t => ?_⟩
  · have hlip : LipschitzWith ⟨C₁, hC₁_pos.le⟩ scsDyadStep := by
      refine lipschitzWith_of_nnNorm_deriv_le (scsDyadStep_contDiff.differentiable (by norm_num)) fun y => ?_
      have h1 := hC₁_step y
      rw [iteratedDeriv_one] at h1
      exact_mod_cast h1
    have hd := hlip.dist_le_mul s t
    simp only [Real.dist_eq] at hd
    exact hd
  · unfold scsHypW
    have h1 : |(1 - scsDyadStep (2 * s)) - (1 - scsDyadStep (2 * t))| = |scsDyadStep (2 * t) - scsDyadStep (2 * s)| := by
      congr 1; ring
    rw [h1]
    have hlip : LipschitzWith ⟨C₁, hC₁_pos.le⟩ scsDyadStep := by
      refine lipschitzWith_of_nnNorm_deriv_le (scsDyadStep_contDiff.differentiable (by norm_num)) fun y => ?_
      have h2 := hC₁_step y
      rw [iteratedDeriv_one] at h2
      exact_mod_cast h2
    have hd := hlip.dist_le_mul (2 * t) (2 * s)
    simp only [Real.dist_eq] at hd
    calc |scsDyadStep (2 * t) - scsDyadStep (2 * s)| ≤ C₁ * |2 * t - 2 * s| := hd
      _ = 2 * C₁ * |s - t| := by
        rw [show 2 * t - 2 * s = -(2 * (s - t)) by ring, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring

theorem scsHypWeight_nonneg {x : ℝ} (_hx : 0 < x) (U : ℕ) : 0 ≤ scsHypWeight x U := by
  unfold scsHypWeight
  have hle : (((U - 1 : ℕ) : ℝ) / Real.sqrt x) ≤ (U : ℝ) / Real.sqrt x :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le U 1) (Real.sqrt_nonneg x)
  linarith [scsHypW_antitone hle]

theorem sum_scsHypWeight_Icc {x : ℝ} {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ U ∈ Finset.Icc a b, scsHypWeight x U) =
      scsHypW (((a - 1 : ℕ) : ℝ) / Real.sqrt x) - scsHypW ((b : ℝ) / Real.sqrt x) := by
  have hbij : (∑ U ∈ Finset.Icc a b, scsHypWeight x U) =
      ∑ k ∈ Finset.range (b + 1 - a),
        (scsHypW (((a - 1 + k : ℕ) : ℝ) / Real.sqrt x) - scsHypW (((a - 1 + (k + 1) : ℕ) : ℝ) / Real.sqrt x)) := by
    refine Finset.sum_bij (fun U _ => U - a)
      (fun U hU => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hU; omega))
      (fun U₁ hU₁ U₂ hU₂ heq => by have := Finset.mem_Icc.mp hU₁; have := Finset.mem_Icc.mp hU₂; omega)
      (fun k hk => ⟨a + k, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
      (fun U hU => by
        have hUI := Finset.mem_Icc.mp hU
        unfold scsHypWeight
        have h1 : U - 1 = a - 1 + (U - a) := by omega
        have h2 : U = a - 1 + (U - a + 1) := by omega
        refine congrArg₂ (· - ·) ?_ ?_
        · exact congrArg scsHypW (congrArg (· / Real.sqrt x) (by exact_mod_cast h1))
        · exact congrArg scsHypW (congrArg (· / Real.sqrt x) (by exact_mod_cast h2)))
  rw [hbij]
  have htel := Finset.sum_range_sub' (fun k : ℕ => scsHypW (((a - 1 + k : ℕ) : ℝ) / Real.sqrt x)) (b + 1 - a)
  rw [Nat.add_zero, show a - 1 + (b + 1 - a) = b by omega] at htel
  exact htel

theorem sum_scsHypWeight_eq_one {x : ℝ} (hx : 4 ≤ x) :
    (∑ U ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, scsHypWeight x U) = 1 := by
  have hsqrt : 2 ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hQ1 : 1 ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor (by norm_num; linarith)
  rw [sum_scsHypWeight_Icc le_rfl hQ1]
  have h0 : scsHypW (((1 - 1 : ℕ) : ℝ) / Real.sqrt x) = 1 := by
    simp only [Nat.sub_self, Nat.cast_zero, zero_div]
    exact scsHypW_one_of_le_quarter (by norm_num)
  have hQ_ge : 1 / 2 ≤ (⌊Real.sqrt x⌋₊ : ℝ) / Real.sqrt x := by
    have hlt : Real.sqrt x < (⌊Real.sqrt x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [h0, scsHypW_zero_of_half_le hQ_ge, sub_zero]

theorem scsHypWeight_support {x : ℝ} (hx : 4 ≤ x) {U : ℕ} (hU : 1 ≤ U) (hne : scsHypWeight x U ≠ 0) :
    Real.sqrt x / 4 < (U : ℝ) ∧ (U : ℝ) < Real.sqrt x / 2 + 1 := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  constructor
  · by_contra hle; push Not at hle
    have h1 : (U : ℝ) / Real.sqrt x ≤ 1 / 4 := (div_le_iff₀ hsqrt_pos).mpr (by linarith)
    have h2 : ((U - 1 : ℕ) : ℝ) / Real.sqrt x ≤ 1 / 4 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le U 1) hsqrt_pos.le).trans h1
    exact hne (by unfold scsHypWeight; rw [scsHypW_one_of_le_quarter h2, scsHypW_one_of_le_quarter h1, sub_self])
  · by_contra hge; push Not at hge
    have h1 : 1 / 2 ≤ ((U - 1 : ℕ) : ℝ) / Real.sqrt x := by
      rw [le_div_iff₀ hsqrt_pos, Nat.cast_sub hU, Nat.cast_one]; linarith
    have h2 : 1 / 2 ≤ (U : ℝ) / Real.sqrt x :=
      h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le U 1) hsqrt_pos.le)
    exact hne (by unfold scsHypWeight; rw [scsHypW_zero_of_half_le h1, scsHypW_zero_of_half_le h2, sub_self])

/-- Exact telescoping of initial sums weighted by `scsHypWeight`. -/
theorem sum_scsHypWeight_prefix {x : ℝ} (hx : 4 ≤ x) (f : ℕ → ℝ) :
    let Q := ⌊Real.sqrt x⌋₊
    (∑ U ∈ Finset.Icc 1 Q, scsHypWeight x U * ∑ q ∈ Finset.Icc 1 U, f q) =
      ∑ q ∈ Finset.Icc 1 Q, scsHypW (((q - 1 : ℕ) : ℝ) / Real.sqrt x) * f q := by
  intro Q
  have hsqrt : 2 ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hQ_ge : 1 / 2 ≤ (Q : ℝ) / Real.sqrt x := by
    have hlt : Real.sqrt x < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ (by linarith)]; linarith
  have hstep : ∀ U ∈ Finset.Icc 1 Q, scsHypWeight x U * (∑ q ∈ Finset.Icc 1 U, f q) =
      ∑ q ∈ Finset.Icc 1 Q, if q ≤ U then scsHypWeight x U * f q else 0 := fun U hU => by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q; simp only [Finset.mem_Icc, Finset.mem_filter]; have := (Finset.mem_Icc.mp hU).2; omega
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq1 := (Finset.mem_Icc.mp hq).1
  have hqQ := (Finset.mem_Icc.mp hq).2
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  have hfilt : (Finset.Icc 1 Q).filter (fun U => q ≤ U) = Finset.Icc q Q := by
    ext U; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hfilt, sum_scsHypWeight_Icc hq1 hqQ, scsHypW_zero_of_half_le hQ_ge, sub_zero]

/-- Exact telescoping of `d * U < n` indicator weighted by `scsHypWeight`. -/
theorem sum_scsHypWeight_gt {x : ℝ} (hx : 4 ≤ x) {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    let Q := ⌊Real.sqrt x⌋₊
    (∑ U ∈ (Finset.Icc 1 Q).filter (fun U => d * U < n), scsHypWeight x U) =
      scsDyadStep (2 * (((n - 1) / d : ℕ) : ℝ) / Real.sqrt x) := by
  intro Q
  have hsqrt : 2 ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsqrt_pos : 0 < Real.sqrt x := by linarith
  have hQ_ge : 1 / 2 ≤ (Q : ℝ) / Real.sqrt x := by
    have hlt : Real.sqrt x < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hsqrt_pos]; linarith
  set M := min Q ((n - 1) / d)
  have hfilt : (Finset.Icc 1 Q).filter (fun U => d * U < n) = Finset.Icc 1 M := by
    ext U; simp only [Finset.mem_filter, Finset.mem_Icc, M, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, hlt⟩
      refine ⟨h1, h2, (Nat.le_div_iff_mul_le hd).mpr ?_⟩
      rw [mul_comm]; omega
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      have := (Nat.le_div_iff_mul_le hd).mp h3
      rw [mul_comm] at this; omega
  rw [hfilt]
  rcases eq_or_ne M 0 with hM0 | hMne
  · have hemp : Finset.Icc 1 M = ∅ := by rw [hM0]; decide
    rw [hemp, Finset.sum_empty]
    have hdiv0 : (n - 1) / d = 0 := by
      have hQ1 : 1 ≤ Q := Nat.le_floor (by norm_num; linarith)
      dsimp only [M] at hM0; omega
    rw [hdiv0, Nat.cast_zero, mul_zero, zero_div, scsDyadStep_zero_of_le_half (by norm_num)]
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hMne
    rw [sum_scsHypWeight_Icc le_rfl hM1]
    have h0 : scsHypW (((1 - 1 : ℕ) : ℝ) / Real.sqrt x) = 1 := by
      simp only [Nat.sub_self, Nat.cast_zero, zero_div]
      exact scsHypW_one_of_le_quarter (by norm_num)
    rw [h0]
    unfold scsHypW
    rw [sub_sub_cancel]
    by_cases hle : (n - 1) / d ≤ Q
    · have hMeq : M = (n - 1) / d := min_eq_right hle
      rw [hMeq, mul_div_assoc]
    · push Not at hle
      have hMeq : M = Q := min_eq_left hle.le
      rw [hMeq]
      have h1 : 1 ≤ 2 * ((Q : ℝ) / Real.sqrt x) := by linarith
      have h2 : 1 ≤ 2 * (((n - 1) / d : ℕ) : ℝ) / Real.sqrt x := by
        rw [mul_div_assoc]
        exact h1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hle.le) hsqrt_pos.le) (by norm_num))
      rw [scsDyadStep_one_of_one_le h1, scsDyadStep_one_of_one_le h2]

/-! ### 2. Exact Dirichlet Hyperbola at Arbitrary `U` (`scs_hyperbola_at_U`) -/

/-- Exact divisor split `d(N) = #{q ∣ N : q ≤ U} + #{d ∣ N : d * U < N}` for any `N ≥ 1`, `U : ℕ`. -/
theorem card_divisors_split (N U : ℕ) (hN : 1 ≤ N) :
    (N.divisors.card : ℝ) =
      (((N.divisors.filter (fun q => q ≤ U)).card : ℕ) : ℝ) +
      (((N.divisors.filter (fun d => d * U < N)).card : ℕ) : ℝ) := by
  have hpart := Finset.card_filter_add_card_filter_not (s := N.divisors) (p := fun q => q ≤ U)
  have hbij : (N.divisors.filter (fun q => ¬ q ≤ U)).card = (N.divisors.filter (fun d => d * U < N)).card := by
    refine Finset.card_bij (fun q _ => N / q) (fun q hq => ?_) (fun q₁ hq₁ q₂ hq₂ heq => ?_) (fun d hd => ?_)
    · obtain ⟨hqd, hqgt⟩ := Finset.mem_filter.mp hq
      have hdvd : q ∣ N := Nat.dvd_of_mem_divisors hqd
      have hq_pos : 0 < q := Nat.pos_of_mem_divisors hqd
      have hdiv_pos : 0 < N / q := Nat.div_pos (Nat.le_of_dvd hN hdvd) hq_pos
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, by omega⟩, ?_⟩
      have hgt : U < q := by omega
      calc (N / q) * U < (N / q) * q := Nat.mul_lt_mul_of_pos_left hgt hdiv_pos
        _ = N := Nat.div_mul_cancel hdvd
    · have h1 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq₁).1
      have h2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq₂).1
      have hd1_pos : 0 < N / q₁ := Nat.div_pos (Nat.le_of_dvd hN h1) (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hq₁).1)
      have hmul : (N / q₁) * q₁ = (N / q₁) * q₂ := by
        rw [Nat.div_mul_cancel h1, heq, Nat.div_mul_cancel h2]
      exact Nat.eq_of_mul_eq_mul_left hd1_pos hmul
    · obtain ⟨hdd, hdlt⟩ := Finset.mem_filter.mp hd
      have hdvd : d ∣ N := Nat.dvd_of_mem_divisors hdd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hdd
      have hq_gt : U < N / d := by
        by_contra hle; push Not at hle
        have : N ≤ d * U := by
          calc N = d * (N / d) := (Nat.mul_div_cancel' hdvd).symm
            _ ≤ d * U := Nat.mul_le_mul_left d hle
        omega
      refine ⟨N / d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, by omega⟩, by omega⟩, ?_⟩
      exact Nat.div_div_self hdvd (by omega)
  rw [← hbij]; exact_mod_cast hpart.symm

set_option maxHeartbeats 800000 in
/-- Exact Dirichlet hyperbola at ANY `U` with `√x / 4 ≤ U ≤ ⌊√x⌋₊`:
error is `O_δ(x^(2/3 + δ))` uniformly in `U`! -/
theorem scs_hyperbola_at_U {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_u : ℝ, 0 < C_u ∧ ∀ (x : ℝ) (h U : ℕ), 2 ^ 18 ≤ x → 1 ≤ h → (h : ℝ) ≤ x ^ ((2 : ℝ) / 3) →
      Real.sqrt x / 4 ≤ (U : ℝ) → U ≤ ⌊Real.sqrt x⌋₊ →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * (((n + h).divisors.card : ℕ) : ℝ)) -
        ((∑ q ∈ Finset.Icc 1 U, scsAP x q h) +
         ∑ d ∈ Finset.Icc 1 ⌊x / (U : ℝ)⌋₊, (scsAP x d h - scsAP ((d * U : ℕ) : ℝ) d h))| ≤
        C_u * x ^ ((2 : ℝ) / 3 + δ) := by
  obtain ⟨C_t, hCt_pos, hCt⟩ := scsTau3_le_rpow (δ := δ / 2) (by positivity)
  have hlog_bd : ∃ C_l : ℝ, 0 < C_l ∧ ∀ x : ℝ, 2 ≤ x → 1 + Real.log (5 * Real.sqrt x) ≤ C_l * x ^ (δ / 2) := by
    refine ⟨10 + 4 / δ, by positivity, fun x hx => ?_⟩
    have hx_pos : 0 < x := by linarith
    have h5x : 5 * Real.sqrt x ≤ 5 * x := by
      have : Real.sqrt x ≤ x := by
        calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = x := Real.sqrt_sq hx_pos.le
      linarith
    have hlog5 : Real.log (5 * Real.sqrt x) ≤ Real.log 5 + Real.log x := by
      rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hx_pos).ne', Real.log_sqrt hx_pos.le]
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]
    have h5_le : Real.log 5 ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num); linarith
    have hlg : Real.log x ≤ (2 / δ) * x ^ (δ / 2) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < x ^ (δ / 2) by positivity)
      rw [Real.log_rpow hx_pos] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / δ by positivity)
      have hcan : (2 / δ) * (δ / 2 * Real.log x) = Real.log x := by field_simp [hδ.ne']
      have hpos : 0 < 2 / δ := by positivity
      linarith
    have hge1 : (1 : ℝ) ≤ x ^ (δ / 2) := Real.one_le_rpow (by linarith) (by positivity)
    have hpos : 0 < 2 / δ := by positivity
    have h4 : 4 / δ = 2 * (2 / δ) := by ring
    calc 1 + Real.log (5 * Real.sqrt x) ≤ 5 + (2 / δ) * x ^ (δ / 2) := by linarith
      _ ≤ (10 + 4 / δ) * x ^ (δ / 2) := by rw [add_mul, h4]; nlinarith
  obtain ⟨C_l, hCl_pos, hCl⟩ := hlog_bd
  refine ⟨10 * C_t * C_l, by positivity, fun x h U hx18 hh hhx hU_lo hU_hi => ?_⟩
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hU_pos : (0 : ℝ) < (U : ℝ) := by linarith
  have hU1 : 1 ≤ U := by
    have : (1 : ℝ) < Real.sqrt x / 4 := by
      have : (512 : ℝ) ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 512)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (U : ℝ))
  -- Upper bound on `d` in `(n + h) / U`: `h ≤ x / 4` since `x ≥ 2^18`!
  have hh_le_x4 : (h : ℝ) ≤ x / 4 := by
    have hx_third : (64 : ℝ) ≤ x ^ ((1 : ℝ) / 3) := by
      have h64 : (64 : ℝ) = ((2 ^ 18 : ℝ)) ^ ((1 : ℝ) / 3) := by
        rw [show (2 ^ 18 : ℝ) = (64 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h64]; exact Real.rpow_le_rpow (by positivity) hx18 (by norm_num)
    have hx_split : x = x ^ ((2 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    nlinarith [Real.rpow_nonneg hx_pos.le ((2 : ℝ) / 3)]
  set D_max : ℕ := ⌊(x + (h : ℝ)) / (U : ℝ)⌋₊
  have hD_le_5 : (D_max : ℝ) ≤ 5 * Real.sqrt x := by
    calc (D_max : ℝ) ≤ (x + (h : ℝ)) / (U : ℝ) := Nat.floor_le (by positivity)
      _ ≤ (5 / 4 * x) / (Real.sqrt x / 4) := div_le_div₀ (by positivity) (by linarith) (by positivity) hU_lo
      _ = 5 * (x / Real.sqrt x) := by ring
      _ = 5 * Real.sqrt x := by
        have : x / Real.sqrt x = Real.sqrt x := by
          rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hx_pos.le]
        rw [this]
  -- Expand LHS using `card_divisors_split`:
  have hlhs_eq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * (((n + h).divisors.card : ℕ) : ℝ)) =
      (∑ q ∈ Finset.Icc 1 U, scsAP x q h) +
      (∑ d ∈ Finset.Icc 1 D_max, ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ d * U < n + h), scsTau3 n) := by
    have hpt : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        scsTau3 n * (((n + h).divisors.card : ℕ) : ℝ) =
        (∑ q ∈ Finset.Icc 1 U, if q ∣ n + h then scsTau3 n else 0) +
        (∑ d ∈ Finset.Icc 1 D_max, if d ∣ n + h ∧ d * U < n + h then scsTau3 n else 0) := fun n hn => by
      have hn_le : (n : ℝ) ≤ x := (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
      have hnh_pos : 1 ≤ n + h := by omega
      rw [card_divisors_split (n + h) U hnh_pos, mul_add]
      congr 1
      · have hc1 : ((((n + h).divisors.filter (fun q => q ≤ U)).card : ℕ) : ℝ) =
            ∑ q ∈ Finset.Icc 1 U, if q ∣ n + h then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext q; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hd, _⟩, hle⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), hle⟩, hd⟩
          · rintro ⟨⟨hq1, hle⟩, hd⟩; exact ⟨⟨hd, by omega⟩, hle⟩
        rw [hc1, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      · have hc2 : ((((n + h).divisors.filter (fun d => d * U < n + h)).card : ℕ) : ℝ) =
            ∑ d ∈ Finset.Icc 1 D_max, if d ∣ n + h ∧ d * U < n + h then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hd, _⟩, hlt⟩
            refine ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), ?_⟩, hd, hlt⟩
            refine Nat.le_floor ((le_div_iff₀ hU_pos).mpr ?_)
            have h1 : ((d * U : ℕ) : ℝ) < ((n + h : ℕ) : ℝ) := by exact_mod_cast hlt
            push_cast at h1; linarith
          · rintro ⟨⟨_, _⟩, hd, hlt⟩; exact ⟨⟨hd, by omega⟩, hlt⟩
        rw [hc2, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => by unfold scsAP; rw [Finset.sum_filter]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => by rw [Finset.sum_filter]
  -- Rewrite the `d`-sum with `d * U < n` as `∑_{d ≤ ⌊x/U⌋} (scsAP x d h - scsAP (d*U) d h)`!
  have hmain_d : (∑ d ∈ Finset.Icc 1 D_max, ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ d * U < n), scsTau3 n) =
      ∑ d ∈ Finset.Icc 1 ⌊x / (U : ℝ)⌋₊, (scsAP x d h - scsAP ((d * U : ℕ) : ℝ) d h) := by
    have hsub : Finset.Icc 1 ⌊x / (U : ℝ)⌋₊ ⊆ Finset.Icc 1 D_max := by
      intro d hd; refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2.trans ?_⟩
      exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) h]) hU_pos.le)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hd_le : d * U ≤ ⌊x⌋₊ := by
        refine Nat.le_floor ?_
        have h1 : (d : ℝ) ≤ x / (U : ℝ) := (by exact_mod_cast (Finset.mem_Icc.mp hd).2 : (d : ℝ) ≤ (⌊x / (U : ℝ)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
        have h2 := (le_div_iff₀ hU_pos).mp h1
        exact_mod_cast h2
      unfold scsAP; rw [Nat.floor_natCast]
      have hpart := Finset.sum_filter_add_sum_filter_not
        (s := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h)) (p := fun n => d * U < n) (f := scsTau3)
      have hleft : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h)).filter (fun n => d * U < n) =
          (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ d * U < n) := by
        ext n; simp only [Finset.mem_filter]; tauto
      have hright : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h)).filter (fun n => ¬ d * U < n) =
          (Finset.Icc 1 (d * U)).filter (fun n => d ∣ n + h) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hleft, hright] at hpart; linarith
    · intro d hd hnot
      have hd1 := (Finset.mem_Icc.mp hd).1
      have hd_gt : ⌊x / (U : ℝ)⌋₊ < d := by
        by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hd1, not_lt.mp hle⟩)
      have hdU_gt : ⌊x⌋₊ < d * U := by
        have h1 : x / (U : ℝ) < (d : ℝ) := by
          have := Nat.lt_floor_add_one (x / (U : ℝ))
          have h2 : (⌊x / (U : ℝ)⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd_gt
          linarith
        have h2 : x < (d : ℝ) * (U : ℝ) := (div_lt_iff₀ hU_pos).mp h1
        have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
        exact_mod_cast (h3.trans_lt h2)
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      have hlt := (Finset.mem_filter.mp hn).2.2
      omega
  -- The difference is purely the nonnegative band `n ≤ d * U < n + h`!
  have hdiff_eq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, scsTau3 n * (((n + h).divisors.card : ℕ) : ℝ)) -
      ((∑ q ∈ Finset.Icc 1 U, scsAP x q h) +
       ∑ d ∈ Finset.Icc 1 ⌊x / (U : ℝ)⌋₊, (scsAP x d h - scsAP ((d * U : ℕ) : ℝ) d h)) =
      ∑ d ∈ Finset.Icc 1 D_max, ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ n ≤ d * U ∧ d * U < n + h), scsTau3 n := by
    rw [hlhs_eq, ← hmain_d]
    have hsub_d : ∀ d ∈ Finset.Icc 1 D_max,
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ d * U < n + h), scsTau3 n) -
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ d * U < n), scsTau3 n) =
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ n ≤ d * U ∧ d * U < n + h), scsTau3 n := fun d _ => by
      have hpart := Finset.sum_filter_add_sum_filter_not
        (s := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ d * U < n + h)) (p := fun n => d * U < n) (f := scsTau3)
      have hl : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ d * U < n + h)).filter (fun n => d * U < n) =
          (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ d * U < n) := by
        ext n; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2, _⟩, h4⟩ => ⟨h1, h2, h4⟩, fun ⟨h1, h2, h4⟩ => ⟨⟨h1, h2, by omega⟩, h4⟩⟩
      have hr : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ d * U < n + h)).filter (fun n => ¬ d * U < n) =
          (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ n ≤ d * U ∧ d * U < n + h) := by
        ext n; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, by omega, h3⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h4⟩, by omega⟩⟩
      rw [hl, hr] at hpart; linarith
    rw [← Finset.sum_congr rfl hsub_d, Finset.sum_sub_distrib]; ring
  rw [hdiff_eq]
  have hband_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 D_max,
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ n ≤ d * U ∧ d * U < n + h), scsTau3 n :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => scsTau3_nonneg _
  rw [abs_of_nonneg hband_nn]
  -- Bound each `d` by `C_t * x^(δ/2) * (h / d)`!
  have hd_bd : ∀ d ∈ Finset.Icc 1 D_max,
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ n ≤ d * U ∧ d * U < n + h), scsTau3 n) ≤
        C_t * x ^ (δ / 2) * ((h : ℝ) / (d : ℝ)) := fun d hd => by
    have hd1 := (Finset.mem_Icc.mp hd).1
    have hcard : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ n ≤ d * U ∧ d * U < n + h)).card ≤ h / d := by
      have hinj : ∀ n₁ ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ n ≤ d * U ∧ d * U < n + h),
          ∀ n₂ ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ n ≤ d * U ∧ d * U < n + h),
          (n₁ + h) / d - U = (n₂ + h) / d - U → n₁ = n₂ := fun n₁ h1 n₂ h2 heq => by
        have hd1' := (Finset.mem_filter.mp h1).2.1
        have hd2' := (Finset.mem_filter.mp h2).2.1
        have hlt1 := (Finset.mem_filter.mp h1).2.2.2
        have hlt2 := (Finset.mem_filter.mp h2).2.2.2
        have hm1 : U < (n₁ + h) / d := by
          by_contra hle; push Not at hle
          have : n₁ + h ≤ d * U := (Nat.mul_div_cancel' hd1').symm.trans_le (Nat.mul_le_mul_left d hle)
          omega
        have hm2 : U < (n₂ + h) / d := by
          by_contra hle; push Not at hle
          have : n₂ + h ≤ d * U := (Nat.mul_div_cancel' hd2').symm.trans_le (Nat.mul_le_mul_left d hle)
          omega
        have hdiv_eq : (n₁ + h) / d = (n₂ + h) / d := by omega
        have hmul : n₁ + h = n₂ + h := by rw [← Nat.mul_div_cancel' hd1', ← Nat.mul_div_cancel' hd2', hdiv_eq]
        omega
      have hmaps : ∀ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ n ≤ d * U ∧ d * U < n + h),
          (n + h) / d - U ∈ Finset.Icc 1 (h / d) := fun n hn => by
        obtain ⟨_, hdvd, hle, hlt⟩ := Finset.mem_filter.mp hn
        have hm_gt : U < (n + h) / d := by
          by_contra hle'; push Not at hle'
          have : n + h ≤ d * U := (Nat.mul_div_cancel' hdvd).symm.trans_le (Nat.mul_le_mul_left d hle')
          omega
        have hm_le : (n + h) / d ≤ U + h / d := by
          have : d * ((n + h) / d - U) ≤ h := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_div_cancel' hdvd]; omega
          have hdiv_le : (n + h) / d - U ≤ h / d := (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; exact this)
          omega
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact (Finset.card_le_card_of_injOn (fun n => (n + h) / d - U) hmaps hinj).trans_eq (by rw [Nat.card_Icc]; simp)
    have hpt_le : ∀ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ n ≤ d * U ∧ d * U < n + h),
        scsTau3 n ≤ C_t * x ^ (δ / 2) := fun n hn => by
      have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hn_le : (n : ℝ) ≤ x := (by exact_mod_cast hnI.2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
      exact (hCt n hnI.1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le (by positivity)) hCt_pos.le)
    calc _ ≤ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n + h ∧ n ≤ d * U ∧ d * U < n + h)).card : ℝ) * (C_t * x ^ (δ / 2)) :=
          (Finset.sum_le_sum hpt_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ ((h / d : ℕ) : ℝ) * (C_t * x ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ ((h : ℝ) / (d : ℝ)) * (C_t * x ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_div_le) (by positivity)
      _ = C_t * x ^ (δ / 2) * ((h : ℝ) / (d : ℝ)) := by ring
  -- Sum `1 / d` over `d ∈ Icc 1 D_max` (`≤ 1 + log (5 √x)`):
  have hharm : (∑ d ∈ Finset.Icc 1 D_max, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (5 * Real.sqrt x) := by
    rcases eq_or_ne D_max 0 with hD0 | hDne
    · rw [hD0]; simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
      have : (1 : ℝ) ≤ 5 * Real.sqrt x := by
        have : (1 : ℝ) ≤ Real.sqrt x := by rw [Real.one_le_sqrt]; linarith
        linarith
      linarith [Real.log_nonneg this]
    · have hD1 : 1 ≤ D_max := Nat.pos_of_ne_zero hDne
      have h1 : ∀ K : ℕ, 1 ≤ K → (∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (K : ℝ) := fun K hK => by
        induction K, hK using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k))]
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
            have hinv := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / ((k : ℝ) + 1) by positivity)
            rw [Real.log_div hk_pos.ne' (by positivity)] at hinv
            have hdiff : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by field_simp [(by positivity : (0 : ℝ) < (k : ℝ) + 1).ne']; ring
            push_cast; linarith
          linarith
      exact (h1 D_max hD1).trans (by linarith [Real.log_le_log (by exact_mod_cast hD1 : (0 : ℝ) < (D_max : ℝ)) hD_le_5])
  calc (∑ d ∈ Finset.Icc 1 D_max, _)
      ≤ ∑ d ∈ Finset.Icc 1 D_max, C_t * x ^ (δ / 2) * ((h : ℝ) / (d : ℝ)) := Finset.sum_le_sum hd_bd
    _ = C_t * x ^ (δ / 2) * (h : ℝ) * ∑ d ∈ Finset.Icc 1 D_max, (1 : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ C_t * x ^ (δ / 2) * x ^ ((2 : ℝ) / 3) * (C_l * x ^ (δ / 2)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hhx (by positivity))
          (hharm.trans (hCl x hx2)) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = C_t * C_l * x ^ ((2 : ℝ) / 3 + δ) := by
        have hpow : x ^ (δ / 2) * x ^ ((2 : ℝ) / 3) * x ^ (δ / 2) = x ^ ((2 : ℝ) / 3 + δ) := by
          rw [mul_assoc, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
        calc C_t * x ^ (δ / 2) * x ^ ((2 : ℝ) / 3) * (C_l * x ^ (δ / 2))
            = C_t * C_l * (x ^ (δ / 2) * x ^ ((2 : ℝ) / 3) * x ^ (δ / 2)) := by ring
          _ = C_t * C_l * x ^ ((2 : ℝ) / 3 + δ) := by rw [hpow]
    _ ≤ 10 * C_t * C_l * x ^ ((2 : ℝ) / 3 + δ) := by
          have : 0 ≤ C_t * C_l * x ^ ((2 : ℝ) / 3 + δ) := by positivity
          linarith

/-! ### 3. Main-Term Invariance `|Main_sharp(x, U, h) - Main_Q| ≤ C * x^(3/4 + 3δ)` -/

/-- Elementary harmonic difference: for `1 ≤ M ≤ N`,
`0 ≤ (H(M) - log M) - (H(N) - log N) ≤ 1 / M` (NO Euler constant needed!). -/
theorem harmonic_sub_log_diff_bounds {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    let H := fun K : ℕ => ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ)
    0 ≤ (H M - Real.log (M : ℝ)) - (H N - Real.log (N : ℝ)) ∧
    (H M - Real.log (M : ℝ)) - (H N - Real.log (N : ℝ)) ≤ 1 / (M : ℝ) := by
  intro H
  have hstep : ∀ k : ℕ, 1 ≤ k →
      0 ≤ (H k - Real.log (k : ℝ)) - (H (k + 1) - Real.log ((k + 1 : ℕ) : ℝ)) ∧
      (H k - Real.log (k : ℝ)) - (H (k + 1) - Real.log ((k + 1 : ℕ) : ℝ)) ≤
        1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := fun k hk => by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hH_step : H (k + 1) = H k + 1 / ((k + 1 : ℕ) : ℝ) := by
      dsimp only [H]
      exact Finset.sum_Icc_succ_top (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) (Nat.succ_le_succ (Nat.zero_le k))
    have hdiff : (H k - Real.log (k : ℝ)) - (H (k + 1) - Real.log ((k + 1 : ℕ) : ℝ)) =
        Real.log (((k : ℝ) + 1) / (k : ℝ)) - 1 / ((k : ℝ) + 1) := by
      rw [hH_step, Real.log_div (by positivity) hk_pos.ne']; push_cast; ring
    rw [hdiff]
    have hlb : 1 / ((k : ℝ) + 1) ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / ((k : ℝ) + 1) by positivity)
      rw [Real.log_div hk_pos.ne' (by positivity)] at h1
      rw [Real.log_div (by positivity) hk_pos.ne']
      have h2 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
        field_simp [(by positivity : (0 : ℝ) < (k : ℝ) + 1).ne']; ring
      linarith
    have hub : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
      calc Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ ((k : ℝ) + 1) / (k : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / (k : ℝ) := by field_simp [hk_pos.ne']; ring
    push_cast; constructor <;> linarith
  suffices hstrong : 0 ≤ (H M - Real.log (M : ℝ)) - (H N - Real.log (N : ℝ)) ∧
      (H M - Real.log (M : ℝ)) - (H N - Real.log (N : ℝ)) ≤ 1 / (M : ℝ) - 1 / (N : ℝ) by
    exact ⟨hstrong.1, hstrong.2.trans (by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity])⟩
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hs := hstep k (hM.trans hk)
    have htel : (H M - Real.log (M : ℝ)) - (H (k + 1) - Real.log ((k + 1 : ℕ) : ℝ)) =
        ((H M - Real.log (M : ℝ)) - (H k - Real.log (k : ℝ))) +
        ((H k - Real.log (k : ℝ)) - (H (k + 1) - Real.log ((k + 1 : ℕ) : ℝ))) := by ring
    rw [htel]; constructor <;> linarith

/-- Generic Dirichlet-divisor reindexing for `∑_{q ≤ N} A q` and `∑_{d ≤ N} d * A d * (log (d * W))^k`
whenever `∀ q ≥ 1, (q : ℝ) * A q = ∑ r ∈ q.divisors, B r`. -/
theorem sum_div_coeff_reindexing {A B : ℕ → ℝ} (hAB : ∀ q : ℕ, 1 ≤ q → (q : ℝ) * A q = ∑ r ∈ q.divisors, B r)
    {N : ℕ} {W : ℝ} (hW : 0 < W) (k : ℕ) :
    (∑ q ∈ Finset.Icc 1 N, A q) =
      ∑ r ∈ Finset.Icc 1 N, (B r / (r : ℝ)) * ∑ m ∈ Finset.Icc 1 (N / r), (1 : ℝ) / (m : ℝ) ∧
    (∑ d ∈ Finset.Icc 1 N, (d : ℝ) * A d * (Real.log ((d : ℝ) * W)) ^ k) =
      ∑ r ∈ Finset.Icc 1 N, B r * ∑ m ∈ Finset.Icc 1 (N / r), (Real.log ((r : ℝ) * W) + Real.log (m : ℝ)) ^ k := by
  have h1 : ∀ f : ℕ → ℝ, (∑ q ∈ Finset.Icc 1 N, (q : ℝ) * A q * f q) =
      ∑ r ∈ Finset.Icc 1 N, B r * ∑ m ∈ Finset.Icc 1 (N / r), f (r * m) := fun f => by
    have hstep : ∀ q ∈ Finset.Icc 1 N, (q : ℝ) * A q * f q =
        ∑ r ∈ Finset.Icc 1 N, if r ∣ q then B r * f q else 0 := fun q hq => by
      have hq1 := (Finset.mem_Icc.mp hq).1
      have hqN := (Finset.mem_Icc.mp hq).2
      rw [hAB q hq1, Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hqN⟩, hd⟩
      · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 := (Finset.mem_Icc.mp hr).1
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun q _ => q / r) (fun q hq => ?_) (fun q₁ hq₁ q₂ hq₂ heq => ?_) (fun m hm => ?_) (fun q hq => ?_)
    · obtain ⟨hqI, hrq⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hqI).1 hrq) hr1,
        Nat.div_le_div_right (Finset.mem_Icc.mp hqI).2⟩
    · have h1 := (Finset.mem_filter.mp hq₁).2
      have h2 := (Finset.mem_filter.mp hq₂).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
      refine ⟨r * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr1 hm1, ?_⟩, dvd_mul_right r m⟩,
        Nat.mul_div_cancel_left m hr1⟩
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr1).mp hmN
    · rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hq).2]
  constructor
  · have := h1 (fun q => 1 / (q : ℝ))
    have hlhs : (∑ q ∈ Finset.Icc 1 N, (q : ℝ) * A q * (1 / (q : ℝ))) = ∑ q ∈ Finset.Icc 1 N, A q :=
      Finset.sum_congr rfl fun q hq => by
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
        field_simp [hq_pos.ne']
    rw [← hlhs, this]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by push_cast; ring
  · rw [h1 (fun d => (Real.log ((d : ℝ) * W)) ^ k)]
    refine Finset.sum_congr rfl fun r hr => ?_
    congr 1; refine Finset.sum_congr rfl fun m hm => ?_
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    congr 1
    rw [Nat.cast_mul, show (r : ℝ) * (m : ℝ) * W = ((r : ℝ) * W) * (m : ℝ) by ring,
      Real.log_mul (by positivity) hm_pos.ne']

set_option maxHeartbeats 600000 in
/-- Single-`r` asymptotic for `W * ∑_{m ≤ N/r} (log(r*W) + log m)^k` (`k = 0, 1, 2`) when
`W * N ∈ [x - 2 √x, x]`, `W ≤ √x`, `r ≤ √x / 8`, `x ≥ 2^18`. -/
theorem scs_poly_W_single_r_bound {x : ℝ} {W N r : ℕ} (hx18 : 2 ^ 18 ≤ x)
    (hW1 : 1 ≤ W) (hW_le : (W : ℝ) ≤ Real.sqrt x)
    (hWN_lo : x - 2 * Real.sqrt x ≤ (W : ℝ) * (N : ℝ)) (hWN_hi : (W : ℝ) * (N : ℝ) ≤ x)
    (hr1 : 1 ≤ r) (hr_le : (r : ℝ) ≤ Real.sqrt x / 8) :
    let M : ℕ := N / r
    let Lx : ℝ := Real.log x
    |(W : ℝ) * (M : ℝ) - x / (r : ℝ)| ≤ 4 * Real.sqrt x ∧
    |(W : ℝ) * (∑ m ∈ Finset.Icc 1 M, (Real.log ((r : ℝ) * (W : ℝ)) + Real.log (m : ℝ))) -
      (x / (r : ℝ)) * (Lx - 1)| ≤ 64 * Real.sqrt x * (1 + Lx) ∧
    |(W : ℝ) * (∑ m ∈ Finset.Icc 1 M, (Real.log ((r : ℝ) * (W : ℝ)) + Real.log (m : ℝ)) ^ 2) -
      (x / (r : ℝ)) * (Lx ^ 2 - 2 * Lx + 2)| ≤ 256 * Real.sqrt x * (1 + Lx) ^ 2 := by
  intro M Lx
  have hx_pos : 0 < x := by linarith
  have hsqrt_ge : (512 : ℝ) ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 512)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsqrt_pos : 0 < Real.sqrt x := by linarith
  have hLx_nn : 0 ≤ Lx := Real.log_nonneg (by linarith)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hN_ge : Real.sqrt x / 2 ≤ (N : ℝ) := by
    have h1 : x / 2 ≤ (W : ℝ) * (N : ℝ) := by
      have : 2 * Real.sqrt x ≤ x / 2 := by
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
        nlinarith
      linarith
    have h2 : (W : ℝ) * (N : ℝ) ≤ Real.sqrt x * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hW_le (Nat.cast_nonneg _)
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    nlinarith
  have hM1 : 1 ≤ M := by
    refine (Nat.le_div_iff_mul_le hr1).mpr ?_
    rw [one_mul]; exact_mod_cast (by linarith : (r : ℝ) ≤ (N : ℝ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  -- Key sandwich: `x - 3 * r * √x ≤ r * W * M ≤ x`!
  have hrM_le : (r : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N r
  have hrM_ge : (N : ℝ) - (r : ℝ) ≤ (r : ℝ) * (M : ℝ) := by
    have h1 : N < r * (N / r) + r := by have := Nat.lt_div_mul_add (a := N) hr1; linarith
    have h2 : (N : ℝ) < (r : ℝ) * (M : ℝ) + (r : ℝ) := by exact_mod_cast h1
    linarith
  have hrWM_hi : (r : ℝ) * (W : ℝ) * (M : ℝ) ≤ x := by
    calc (r : ℝ) * (W : ℝ) * (M : ℝ) = (W : ℝ) * ((r : ℝ) * (M : ℝ)) := by ring
      _ ≤ (W : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hrM_le hW_pos.le
      _ ≤ x := hWN_hi
  have hrWM_lo : x - 3 * (r : ℝ) * Real.sqrt x ≤ (r : ℝ) * (W : ℝ) * (M : ℝ) := by
    have h1 : (W : ℝ) * (N : ℝ) - (W : ℝ) * (r : ℝ) ≤ (r : ℝ) * (W : ℝ) * (M : ℝ) := by nlinarith
    have h2 : (W : ℝ) * (r : ℝ) ≤ (r : ℝ) * Real.sqrt x := by nlinarith
    have h3 : (2 : ℝ) * Real.sqrt x ≤ 2 * (r : ℝ) * Real.sqrt x := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      nlinarith
    linarith
  have hrWM_ge_half : x / 2 ≤ (r : ℝ) * (W : ℝ) * (M : ℝ) := by
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    nlinarith
  -- Part 0: `|W * M - x / r| ≤ 3 * √x ≤ 4 * √x`!
  have hWM_diff : |(W : ℝ) * (M : ℝ) - x / (r : ℝ)| ≤ 3 * Real.sqrt x := by
    have hsub : (W : ℝ) * (M : ℝ) - x / (r : ℝ) = ((r : ℝ) * (W : ℝ) * (M : ℝ) - x) / (r : ℝ) := by
      field_simp [hr_pos.ne']
    rw [hsub, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos, abs_le]
    constructor <;> linarith
  -- Log difference: `0 ≤ Lx - log (r * W * M) ≤ 6 * r / √x`!
  set LrWM : ℝ := Real.log ((r : ℝ) * (W : ℝ) * (M : ℝ))
  have hLrWM_le : LrWM ≤ Lx := Real.log_le_log (by positivity) hrWM_hi
  have hLrWM_nn : 0 ≤ LrWM := Real.log_nonneg (by
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have h2 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
    have h3 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    nlinarith)
  have hLdiff : 0 ≤ Lx - LrWM ∧ Lx - LrWM ≤ 6 * (r : ℝ) / Real.sqrt x := by
    refine ⟨by linarith, ?_⟩
    have h1 : Lx - LrWM = Real.log (x / ((r : ℝ) * (W : ℝ) * (M : ℝ))) :=
      (Real.log_div hx_pos.ne' (by positivity)).symm
    rw [h1]
    calc Real.log (x / ((r : ℝ) * (W : ℝ) * (M : ℝ)))
        ≤ x / ((r : ℝ) * (W : ℝ) * (M : ℝ)) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (x - (r : ℝ) * (W : ℝ) * (M : ℝ)) / ((r : ℝ) * (W : ℝ) * (M : ℝ)) := by
          field_simp [(by positivity : (0 : ℝ) < (r : ℝ) * (W : ℝ) * (M : ℝ)).ne']
      _ ≤ (3 * (r : ℝ) * Real.sqrt x) / (x / 2) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hrWM_ge_half
      _ = 6 * (r : ℝ) / Real.sqrt x := by
          have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
          field_simp [hsqrt_pos.ne', hx_pos.ne']; nlinarith
  have hLrWM_split : LrWM = Real.log ((r : ℝ) * (W : ℝ)) + Real.log (M : ℝ) :=
    Real.log_mul (by positivity) hM_pos.ne'
  have hlogM_le : Real.log (M : ℝ) ≤ Lx := by
    have hM_le_x : (M : ℝ) ≤ x := by
      have : (1 : ℝ) ≤ (r : ℝ) * (W : ℝ) := by
        have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have h2 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
        nlinarith
      nlinarith
    exact Real.log_le_log hM_pos hM_le_x
  have hlogRW_le : Real.log ((r : ℝ) * (W : ℝ)) ≤ Lx := by
    have : (r : ℝ) * (W : ℝ) ≤ x := by
      have h3 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      nlinarith
    exact Real.log_le_log (by positivity) this
  have hlogRW_nn : 0 ≤ Real.log ((r : ℝ) * (W : ℝ)) := Real.log_nonneg (by
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have h2 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
    nlinarith)
  have hs1 := sum_log_asymp hM1
  have hs2 := sum_log_sq_asymp hM1
  refine ⟨hWM_diff.trans (by linarith), ?_, ?_⟩
  · -- `k = 1`:
    have hexp : (W : ℝ) * (∑ m ∈ Finset.Icc 1 M, (Real.log ((r : ℝ) * (W : ℝ)) + Real.log (m : ℝ))) -
        (x / (r : ℝ)) * (Lx - 1) =
        (W : ℝ) * ((∑ m ∈ Finset.Icc 1 M, Real.log (m : ℝ)) - (M : ℝ) * (Real.log (M : ℝ) - 1)) +
        ((W : ℝ) * (M : ℝ) - x / (r : ℝ)) * (LrWM - 1) -
        (x / (r : ℝ)) * (Lx - LrWM) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, hLrWM_split]
      ring
    rw [hexp]
    have ht1 : |(W : ℝ) * ((∑ m ∈ Finset.Icc 1 M, Real.log (m : ℝ)) - (M : ℝ) * (Real.log (M : ℝ) - 1))| ≤
        2 * Real.sqrt x * (1 + Lx) := by
      rw [abs_mul, abs_of_pos hW_pos]
      calc (W : ℝ) * |(∑ m ∈ Finset.Icc 1 M, Real.log (m : ℝ)) - (M : ℝ) * (Real.log (M : ℝ) - 1)|
          ≤ Real.sqrt x * (2 * (1 + Real.log (M : ℝ))) := mul_le_mul hW_le hs1 (abs_nonneg _) hsqrt_pos.le
        _ ≤ Real.sqrt x * (2 * (1 + Lx)) := by gcongr
        _ = 2 * Real.sqrt x * (1 + Lx) := by ring
    have ht2 : |((W : ℝ) * (M : ℝ) - x / (r : ℝ)) * (LrWM - 1)| ≤ 3 * Real.sqrt x * (1 + Lx) := by
      rw [abs_mul]
      have hLr : |LrWM - 1| ≤ 1 + Lx := by rw [abs_le]; constructor <;> linarith
      calc |(W : ℝ) * (M : ℝ) - x / (r : ℝ)| * |LrWM - 1|
          ≤ (3 * Real.sqrt x) * (1 + Lx) := mul_le_mul hWM_diff hLr (abs_nonneg _) (by positivity)
        _ = 3 * Real.sqrt x * (1 + Lx) := by ring
    have ht3 : |(x / (r : ℝ)) * (Lx - LrWM)| ≤ 6 * Real.sqrt x := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < x / (r : ℝ)), abs_of_nonneg hLdiff.1]
      calc (x / (r : ℝ)) * (Lx - LrWM) ≤ (x / (r : ℝ)) * (6 * (r : ℝ) / Real.sqrt x) :=
            mul_le_mul_of_nonneg_left hLdiff.2 (by positivity)
        _ = 6 * Real.sqrt x := by
            have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
            calc (x / (r : ℝ)) * (6 * (r : ℝ) / Real.sqrt x) = (6 * x) / Real.sqrt x := by field_simp [hr_pos.ne', hsqrt_pos.ne']
              _ = (6 * (Real.sqrt x * Real.sqrt x)) / Real.sqrt x := by rw [hsq]
              _ = 6 * Real.sqrt x := by field_simp [hsqrt_pos.ne']
    have htri : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := fun a b c => by
      linarith [abs_sub (a + b) c, abs_add_le a b]
    refine (htri _ _ _).trans ?_
    linarith [ht1, ht2, ht3, show (0 : ℝ) ≤ Real.sqrt x * Lx by positivity]
  · -- `k = 2`:
    have hexp : (W : ℝ) * (∑ m ∈ Finset.Icc 1 M, (Real.log ((r : ℝ) * (W : ℝ)) + Real.log (m : ℝ)) ^ 2) -
        (x / (r : ℝ)) * (Lx ^ 2 - 2 * Lx + 2) =
        2 * (W : ℝ) * Real.log ((r : ℝ) * (W : ℝ)) *
          ((∑ m ∈ Finset.Icc 1 M, Real.log (m : ℝ)) - (M : ℝ) * (Real.log (M : ℝ) - 1)) +
        (W : ℝ) * ((∑ m ∈ Finset.Icc 1 M, (Real.log (m : ℝ)) ^ 2) - (M : ℝ) * ((Real.log (M : ℝ)) ^ 2 - 2 * Real.log (M : ℝ) + 2)) +
        ((W : ℝ) * (M : ℝ) - x / (r : ℝ)) * (LrWM ^ 2 - 2 * LrWM + 2) -
        (x / (r : ℝ)) * (Lx - LrWM) * (Lx + LrWM - 2) := by
      have hsq_sum : (∑ m ∈ Finset.Icc 1 M, (Real.log ((r : ℝ) * (W : ℝ)) + Real.log (m : ℝ)) ^ 2) =
          (M : ℝ) * (Real.log ((r : ℝ) * (W : ℝ))) ^ 2 +
          2 * Real.log ((r : ℝ) * (W : ℝ)) * (∑ m ∈ Finset.Icc 1 M, Real.log (m : ℝ)) +
          (∑ m ∈ Finset.Icc 1 M, (Real.log (m : ℝ)) ^ 2) := by
        have hpt : ∀ m ∈ Finset.Icc 1 M, (Real.log ((r : ℝ) * (W : ℝ)) + Real.log (m : ℝ)) ^ 2 =
            (Real.log ((r : ℝ) * (W : ℝ))) ^ 2 + 2 * Real.log ((r : ℝ) * (W : ℝ)) * Real.log (m : ℝ) + (Real.log (m : ℝ)) ^ 2 :=
          fun _ _ => by ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum]
      rw [hsq_sum, hLrWM_split]; ring
    rw [hexp]
    have ht1 : |2 * (W : ℝ) * Real.log ((r : ℝ) * (W : ℝ)) *
        ((∑ m ∈ Finset.Icc 1 M, Real.log (m : ℝ)) - (M : ℝ) * (Real.log (M : ℝ) - 1))| ≤
        4 * Real.sqrt x * (1 + Lx) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc 2 * (W : ℝ) * Real.log ((r : ℝ) * (W : ℝ)) * |(∑ m ∈ Finset.Icc 1 M, Real.log (m : ℝ)) - (M : ℝ) * (Real.log (M : ℝ) - 1)|
          ≤ (2 * Real.sqrt x * (1 + Lx)) * (2 * (1 + Real.log (M : ℝ))) :=
            mul_le_mul (by nlinarith) hs1 (abs_nonneg _) (by positivity)
        _ ≤ (2 * Real.sqrt x * (1 + Lx)) * (2 * (1 + Lx)) := by gcongr
        _ = 4 * Real.sqrt x * (1 + Lx) ^ 2 := by ring
    have ht2 : |(W : ℝ) * ((∑ m ∈ Finset.Icc 1 M, (Real.log (m : ℝ)) ^ 2) - (M : ℝ) * ((Real.log (M : ℝ)) ^ 2 - 2 * Real.log (M : ℝ) + 2))| ≤
        6 * Real.sqrt x * (1 + Lx) ^ 2 := by
      rw [abs_mul, abs_of_pos hW_pos]
      calc (W : ℝ) * |(∑ m ∈ Finset.Icc 1 M, (Real.log (m : ℝ)) ^ 2) - (M : ℝ) * ((Real.log (M : ℝ)) ^ 2 - 2 * Real.log (M : ℝ) + 2)|
          ≤ Real.sqrt x * (6 * (1 + Real.log (M : ℝ)) ^ 2) := mul_le_mul hW_le hs2 (abs_nonneg _) hsqrt_pos.le
        _ ≤ Real.sqrt x * (6 * (1 + Lx) ^ 2) := by
            have : (1 + Real.log (M : ℝ)) ^ 2 ≤ (1 + Lx) ^ 2 :=
              pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ (M : ℝ))]) (by linarith) 2
            gcongr
        _ = 6 * Real.sqrt x * (1 + Lx) ^ 2 := by ring
    have ht3 : |((W : ℝ) * (M : ℝ) - x / (r : ℝ)) * (LrWM ^ 2 - 2 * LrWM + 2)| ≤ 6 * Real.sqrt x * (1 + Lx) ^ 2 := by
      rw [abs_mul]
      have hpoly : |LrWM ^ 2 - 2 * LrWM + 2| ≤ 2 * (1 + Lx) ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (LrWM - 1)]
      calc |(W : ℝ) * (M : ℝ) - x / (r : ℝ)| * |LrWM ^ 2 - 2 * LrWM + 2|
          ≤ (3 * Real.sqrt x) * (2 * (1 + Lx) ^ 2) := mul_le_mul hWM_diff hpoly (abs_nonneg _) (by positivity)
        _ = 6 * Real.sqrt x * (1 + Lx) ^ 2 := by ring
    have ht4 : |(x / (r : ℝ)) * (Lx - LrWM) * (Lx + LrWM - 2)| ≤ 12 * Real.sqrt x * (1 + Lx) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < x / (r : ℝ)), abs_of_nonneg hLdiff.1]
      have h1 : (x / (r : ℝ)) * (Lx - LrWM) ≤ 6 * Real.sqrt x := by
        have hdiv_can : (x / (r : ℝ)) * (6 * (r : ℝ) / Real.sqrt x) = 6 * Real.sqrt x := by
          have h0 : (x / (r : ℝ)) * (6 * (r : ℝ) / Real.sqrt x) = 6 * x / Real.sqrt x := by field_simp [hr_pos.ne', hsqrt_pos.ne']
          rw [h0, div_eq_iff hsqrt_pos.ne']; linarith [Real.mul_self_sqrt hx_pos.le]
        exact (mul_le_mul_of_nonneg_left hLdiff.2 (by positivity)).trans_eq hdiv_can
      have h2 : |Lx + LrWM - 2| ≤ 2 * (1 + Lx) ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith only [hLx_nn, hLrWM_nn, hLrWM_le]
      calc (x / (r : ℝ)) * (Lx - LrWM) * |Lx + LrWM - 2|
          ≤ (6 * Real.sqrt x) * (2 * (1 + Lx) ^ 2) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 12 * Real.sqrt x * (1 + Lx) ^ 2 := by ring
    have htri : ∀ a b c d : ℝ, |a + b + c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d =>
      (abs_sub _ _).trans (by linarith [abs_add_le (a + b) c, abs_add_le a b])
    refine (htri _ _ _ _).trans ?_
    linarith [ht1, ht2, ht3, ht4, show (0 : ℝ) ≤ Real.sqrt x * (1 + Lx) ^ 2 by positivity]

/-- Elementary lower bound `n ≤ φ(n) * d(n)` for all `n ≥ 1` (multiplicative check on prime powers!). -/
theorem le_totient_mul_card_divisors : ∀ {n : ℕ}, 1 ≤ n → n ≤ n.totient * n.divisors.card := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rcases eq_or_ne n 1 with rfl | hn1
    · norm_num
    · have hge2 : 2 ≤ n := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      set e := n.factorization p
      have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ e
      have hmul : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (pow_pos hp.pos e)
      have hcop : (p ^ e).Coprime m := by
        have hndvd : ¬ p ∣ m := by
          intro hpm
          have h1 : p ^ (e + 1) ∣ n := by
            rw [pow_succ, ← hmul]; exact mul_dvd_mul_left (p ^ e) hpm
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
          omega
        exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
      have hpe_bd : p ^ e ≤ (p ^ e).totient * (p ^ e).divisors.card := by
        rw [Nat.totient_prime_pow hp he_pos]
        have hcard2 : 2 ≤ (p ^ e).divisors.card := by
          have hsub : ({1, p ^ e} : Finset ℕ) ⊆ (p ^ e).divisors := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hp.pos e).ne'⟩
            · exact Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos hp.pos e).ne'⟩
          have hne : (1 : ℕ) ≠ p ^ e := by
            have : 2 ≤ p ^ e := (hp.two_le).trans (Nat.le_self_pow (by omega) p)
            omega
          calc 2 = ({1, p ^ e} : Finset ℕ).card := (Finset.card_pair hne).symm
            _ ≤ (p ^ e).divisors.card := Finset.card_le_card hsub
        have h2p : p ≤ (p - 1) * 2 := by have := hp.two_le; omega
        calc p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he_pos]
          _ ≤ p ^ (e - 1) * ((p - 1) * 2) := Nat.mul_le_mul_left _ h2p
          _ = p ^ (e - 1) * (p - 1) * 2 := by ring
          _ ≤ p ^ (e - 1) * (p - 1) * (p ^ e).divisors.card := Nat.mul_le_mul_left _ hcard2
      rcases eq_or_ne m 1 with hm1 | hmne
      · rw [hm1, mul_one] at hmul; rw [← hmul]; exact hpe_bd
      · have hm_lt : m < n := by
          have hpe2 : 2 ≤ p ^ e := (hp.two_le).trans (Nat.le_self_pow (by omega) p)
          nlinarith
        have hm_bd := ih m hm_lt hm_pos
        rw [← hmul, Nat.totient_mul hcop, hcop.card_divisors_mul]
        calc p ^ e * m ≤ ((p ^ e).totient * (p ^ e).divisors.card) * (m.totient * m.divisors.card) :=
              Nat.mul_le_mul hpe_bd hm_bd
          _ = (p ^ e).totient * m.totient * ((p ^ e).divisors.card * m.divisors.card) := by ring


end Bfi47Scs
