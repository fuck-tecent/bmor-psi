import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Filter Topology Real

namespace LaguerreM6Part1

def U (a x u v : ℝ) : ℝ :=
  ((List.range 5).foldl (fun z : ℝ × ℝ => fun i =>
    let j := (i : ℝ) + 2
    (z.2, (x + 2*j + a - 1)*z.2 - (j-1)*(j+a-1)*z.1)) (u,v)).2

def N (a x : ℝ) : ℝ := U a x 0 1
def D (a x : ℝ) : ℝ := U a x 1 (x+a+1)
noncomputable def R (a x : ℝ) : ℝ := N a x / D a x

lemma N_one_eq (x : ℝ) :
    N 1 x = 4320 + 7092*x + 3168*x^2 + 552*x^3 + 40*x^4 + x^5 := by
  unfold N U
  have hr : List.range 5 = ([0, 1, 2, 3, 4] : List ℕ) := rfl
  simp [hr]; ring

lemma D_one_eq (x : ℝ) :
    D 1 x = 5040 + 15120*x + 12600*x^2 + 4200*x^3 + 630*x^4 + 42*x^5 + x^6 := by
  unfold D U
  have hr : List.range 5 = ([0, 1, 2, 3, 4] : List ℕ) := rfl
  simp [hr]; ring

lemma N_two_eq (x : ℝ) :
    N 2 x = 9720 + 12600*x + 4716*x^2 + 708*x^3 + 45*x^4 + x^5 := by
  unfold N U
  have hr : List.range 5 = ([0, 1, 2, 3, 4] : List ℕ) := rfl
  simp [hr]; ring

lemma D_two_eq (x : ℝ) :
    D 2 x = 20160 + 40320*x + 25200*x^2 + 6720*x^3 + 840*x^4 + 48*x^5 + x^6 := by
  unfold D U
  have hr : List.range 5 = ([0, 1, 2, 3, 4] : List ℕ) := rfl
  simp [hr]; ring

lemma D_one_pos {x : ℝ} (hx : 0 < x) : 0 < D 1 x := by
  rw [D_one_eq]; positivity

lemma D_two_pos {x : ℝ} (hx : 0 < x) : 0 < D 2 x := by
  rw [D_two_eq]; positivity

lemma integrableOn_exp_neg_mul {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Ioi a) volume := by
  have hd : ∀ t ∈ Ici a, HasDerivAt (fun s : ℝ => -(c⁻¹ * Real.exp (-c * s)))
      (Real.exp (-c * t)) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => -c * s) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    have h2 := (h1.exp.const_mul c⁻¹).neg
    convert h2 using 1
    field_simp [hc.ne']
  have hlim : Tendsto (fun s : ℝ => -(c⁻¹ * Real.exp (-c * s))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -c * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    have h2 : Tendsto (fun s : ℝ => Real.exp (-c * s)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp h1
    simpa using (h2.const_mul c⁻¹).neg
  exact integrableOn_Ioi_deriv_of_nonneg' hd (fun t _ => (Real.exp_pos _).le) hlim

lemma integral_exp_neg_mul {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ t in Ioi a, Real.exp (-c * t) = c⁻¹ * Real.exp (-c * a) := by
  have hd : ∀ t ∈ Ici a, HasDerivAt (fun s : ℝ => -(c⁻¹ * Real.exp (-c * s)))
      (Real.exp (-c * t)) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => -c * s) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    have h2 := (h1.exp.const_mul c⁻¹).neg
    convert h2 using 1
    field_simp [hc.ne']
  have hlim : Tendsto (fun s : ℝ => -(c⁻¹ * Real.exp (-c * s))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -c * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    have h2 : Tendsto (fun s : ℝ => Real.exp (-c * s)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp h1
    simpa using (h2.const_mul c⁻¹).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun t _ => (Real.exp_pos _).le) hlim]
  ring

lemma pow_mul_exp_neg_le (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ k * Real.exp (-t) ≤ ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) * Real.exp (-(1/2 : ℝ) * t) := by
  have h1 : (t / 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (t / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ t / 2) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hle := Finset.single_le_sum
      (f := fun j => (t / 2) ^ j / (Nat.factorial j : ℝ))
      (fun j _ => by positivity) hmem
    exact hle.trans hsum
  have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h2 : t ^ k ≤ ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) * Real.exp (t / 2) := by
    rw [div_pow] at h1
    have h3 : t ^ k / (2 ^ k * (Nat.factorial k : ℝ)) ≤ Real.exp (t / 2) := by
      rwa [div_div] at h1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k * (Nat.factorial k : ℝ) := by positivity
    exact (div_le_iff₀ hpos).mp h3 |> fun h => by linarith [mul_comm (Real.exp (t / 2)) ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))]
  calc t ^ k * Real.exp (-t)
      ≤ ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) * Real.exp (t / 2) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (Real.exp (t / 2) * Real.exp (-t)) := by ring
    _ = ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) * Real.exp (-(1/2 : ℝ) * t) := by
        rw [← Real.exp_add]; congr 2; ring

lemma integrableOn_pow_mul_exp_neg (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-t)) (Ioi 0) volume := by
  have hdom : IntegrableOn (fun t : ℝ => ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) *
      Real.exp (-(1/2 : ℝ) * t)) (Ioi 0) volume :=
    (integrableOn_exp_neg_mul (by norm_num : (0 : ℝ) < 1/2) 0).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((continuous_pow k).mul (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_mul_exp_neg_le k ht0

lemma tendsto_pow_mul_exp_neg_atTop (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-t)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun t : ℝ => ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) *
      Real.exp (-(1/2 : ℝ) * t)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_mul_exp_neg_le k ht
  · have h1 : Tendsto (fun s : ℝ => -(1/2 : ℝ) * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    simpa using (tendsto_exp_atBot.comp h1).const_mul ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))

lemma integral_pow_mul_exp_neg (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-t) = (Nat.factorial k : ℝ) := by
  induction k with
  | zero =>
    have h := integral_exp_neg_mul (c := 1) zero_lt_one 0
    simpa using h
  | succ k ih =>
    have hd : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun s : ℝ => -(s ^ (k + 1) * Real.exp (-s)))
          (t ^ (k + 1) * Real.exp (-t) - ((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-t))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => s ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
        simpa using hasDerivAt_pow (k + 1) t
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      have h3 := (h1.mul h2).neg
      convert h3 using 1
      ring
    have hint : IntegrableOn
        (fun t : ℝ => t ^ (k + 1) * Real.exp (-t) - ((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-t)))
        (Ioi 0) volume :=
      (integrableOn_pow_mul_exp_neg (k + 1)).sub ((integrableOn_pow_mul_exp_neg k).const_mul _)
    have hlim : Tendsto (fun s : ℝ => -(s ^ (k + 1) * Real.exp (-s))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_mul_exp_neg_atTop (k + 1)).neg
    have h0 := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
    simp only [zero_pow (Nat.succ_ne_zero k), zero_mul, neg_zero, sub_zero] at h0
    rw [integral_sub (integrableOn_pow_mul_exp_neg (k + 1))
        ((integrableOn_pow_mul_exp_neg k).const_mul _),
      integral_const_mul, ih] at h0
    have hfac : ((Nat.factorial (k + 1) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac]
    linarith

lemma integrableOn_pow_exp_div {x : ℝ} (hx : 0 < x) (a : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ a * Real.exp (-t) / (x + t)) (Ioi 0) volume := by
  have hdom : IntegrableOn (fun t : ℝ => x⁻¹ * (t ^ a * Real.exp (-t))) (Ioi 0) volume :=
    (integrableOn_pow_mul_exp_neg a).const_mul x⁻¹
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have hpos : x + t ≠ 0 := ne_of_gt (add_pos hx ht)
    exact ((((continuous_pow a).mul (Real.continuous_exp.comp continuous_neg)).continuousAt).div
      ((continuous_const.add continuous_id).continuousAt) hpos).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hxt : x ≤ x + t := by linarith
    have hxt_pos : 0 < x + t := by linarith
    rw [Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    rw [mul_comm (x + t)⁻¹]
    calc t ^ a * Real.exp (-t) * (x + t)⁻¹
        = (x + t)⁻¹ * (t ^ a * Real.exp (-t)) := by ring
      _ ≤ x⁻¹ * (t ^ a * Real.exp (-t)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact inv_anti₀ hx hxt

lemma integrableOn_poly_exp_div {x : ℝ} (hx : 0 < x) (a : ℕ) (p : ℝ → ℝ)
    (hp : ∃ c : List ℝ, ∀ t, p t = (c.zipIdx.map (fun q => q.1 * t ^ q.2)).sum) :
    IntegrableOn (fun t : ℝ => p t * t ^ a * Real.exp (-t) / (x + t)) (Ioi 0) volume := by
  rcases hp with ⟨c, hc⟩
  have hrew : (fun t : ℝ => p t * t ^ a * Real.exp (-t) / (x + t)) =
      fun t : ℝ => (c.zipIdx.map (fun q => q.1 * (t ^ (q.2 + a) * Real.exp (-t) / (x + t)))).sum := by
    ext t
    rw [hc t]
    clear hc
    induction c.zipIdx with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [add_mul, add_mul, add_div, ih, pow_add]
      ring
  rw [hrew]
  clear hrew hc
  induction c.zipIdx with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact integrableOn_zero
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((integrableOn_pow_exp_div hx (hd.2 + a)).const_mul hd.1).add ih

lemma integral_list_poly_exp_neg (c : List ℝ) :
    IntegrableOn (fun t : ℝ => (c.zipIdx.map (fun q => q.1 * t ^ q.2)).sum * Real.exp (-t))
      (Ioi 0) volume ∧
    ∫ t in Ioi (0 : ℝ), (c.zipIdx.map (fun q => q.1 * t ^ q.2)).sum * Real.exp (-t) =
      (c.zipIdx.map (fun q => q.1 * (Nat.factorial q.2 : ℝ))).sum := by
  have haux : ∀ L : List (ℝ × ℕ),
      IntegrableOn (fun t : ℝ => (L.map (fun q => q.1 * t ^ q.2)).sum * Real.exp (-t))
        (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), (L.map (fun q => q.1 * t ^ q.2)).sum * Real.exp (-t) =
        (L.map (fun q => q.1 * (Nat.factorial q.2 : ℝ))).sum := by
    intro L
    induction L with
    | nil =>
      refine ⟨?_, ?_⟩
      · simp only [List.map_nil, List.sum_nil, zero_mul]
        exact integrableOn_zero
      · simp only [List.map_nil, List.sum_nil, zero_mul, integral_zero]
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      have hhd_eq : (fun t : ℝ => hd.1 * t ^ hd.2 * Real.exp (-t)) =
          fun t : ℝ => hd.1 * (t ^ hd.2 * Real.exp (-t)) := by ext t; ring
      have hhd_int : IntegrableOn (fun t : ℝ => hd.1 * t ^ hd.2 * Real.exp (-t)) (Ioi 0) volume := by
        rw [hhd_eq]; exact (integrableOn_pow_mul_exp_neg hd.2).const_mul hd.1
      refine ⟨hhd_int.add ih.1, ?_⟩
      rw [integral_add hhd_int ih.1, ih.2, hhd_eq, integral_const_mul, integral_pow_mul_exp_neg]
  exact haux c.zipIdx

lemma integrableOn_add_Ioi {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0) volume) (hg : IntegrableOn g (Ioi 0) volume) :
    IntegrableOn (fun t : ℝ => f t + g t) (Ioi 0) volume :=
  hf.add hg

lemma integral_add_Ioi {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0) volume) (hg : IntegrableOn g (Ioi 0) volume) :
    ∫ t in Ioi (0 : ℝ), (f t + g t) = (∫ t in Ioi (0 : ℝ), f t) + (∫ t in Ioi (0 : ℝ), g t) :=
  integral_add hf hg

lemma quadrature_lower_a1 {x : ℝ} (hx : 0 < x) :
    R 1 x ≤ ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / (x + t) := by
  let P1 : ℝ → ℝ := fun t =>
    5040 - 15120*t + 12600*t^2 - 4200*t^3 + 630*t^4 - 42*t^5 + t^6
  let Q1 : ℝ → ℝ := fun t =>
    (15120 + 12600*x + 4200*x^2 + 630*x^3 + 42*x^4 + x^5) +
    (-(12600 + 4200*x + 630*x^2 + 42*x^3 + x^4)) * t +
    (4200 + 630*x + 42*x^2 + x^3) * t^2 +
    (-(630 + 42*x + x^2)) * t^3 +
    (42 + x) * t^4 +
    (-1) * t^5
  have hQ1_eq : ∀ t : ℝ, D 1 x - P1 t = (x + t) * Q1 t := by
    intro t; rw [D_one_eq]; dsimp only [P1, Q1]; ring
  have hP1_sq : ∀ t : ℝ, 0 < t →
      (D 1 x) ^ 2 * (t * Real.exp (-t) / (x + t)) -
      (P1 t) ^ 2 * (t * Real.exp (-t) / (x + t)) =
      (D 1 x * Q1 t + Q1 t * P1 t) * t * Real.exp (-t) := by
    intro t ht
    have hxt : x + t ≠ 0 := ne_of_gt (add_pos hx ht)
    have hfac : (D 1 x) ^ 2 - (P1 t) ^ 2 = (x + t) * (D 1 x * Q1 t + Q1 t * P1 t) := by
      have h1 := hQ1_eq t
      calc (D 1 x) ^ 2 - (P1 t) ^ 2 = (D 1 x - P1 t) * (D 1 x + P1 t) := by ring
        _ = (x + t) * Q1 t * (D 1 x + P1 t) := by rw [h1]
        _ = (x + t) * (D 1 x * Q1 t + Q1 t * P1 t) := by ring
    field_simp [hxt]
    linarith [mul_comm ((D 1 x) ^ 2 - (P1 t) ^ 2) (t * Real.exp (-t)),
      congrArg (· * (t * Real.exp (-t))) hfac]
  -- Evaluate ∫_0^∞ (D 1 x * Q1 t + Q1 t * P1 t) * t * exp(-t) dt = D 1 x * N 1 x
  -- using exact coefficients of (Q1 t * t) and (Q1 t * P1 t * t)!
  let cQ1 : List ℝ :=
    [0,
     15120 + 12600*x + 4200*x^2 + 630*x^3 + 42*x^4 + x^5,
     -(12600 + 4200*x + 630*x^2 + 42*x^3 + x^4),
     4200 + 630*x + 42*x^2 + x^3,
     -(630 + 42*x + x^2),
     42 + x,
     -1]
  have hQ1_poly : ∀ t : ℝ, Q1 t * t = (cQ1.zipIdx.map (fun q => q.1 * t ^ q.2)).sum := by
    intro t
    simp only [cQ1, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Q1]
    ring
  have hQ1_int_val : ∫ t in Ioi (0 : ℝ), Q1 t * t * Real.exp (-t) = N 1 x := by
    have h := (integral_list_poly_exp_neg cQ1).2
    have heq : (fun t : ℝ => Q1 t * t * Real.exp (-t)) =
        fun t : ℝ => (cQ1.zipIdx.map (fun q => q.1 * t ^ q.2)).sum * Real.exp (-t) := by
      ext t; rw [hQ1_poly t]
    rw [heq, h, N_one_eq]
    simp only [cQ1, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.factorial]
    norm_num
    ring
  have hQ1_integrable : IntegrableOn (fun t : ℝ => Q1 t * t * Real.exp (-t)) (Ioi 0) volume := by
    have h := (integral_list_poly_exp_neg cQ1).1
    have heq : (fun t : ℝ => Q1 t * t * Real.exp (-t)) =
        fun t : ℝ => (cQ1.zipIdx.map (fun q => q.1 * t ^ q.2)).sum * Real.exp (-t) := by
      ext t; rw [hQ1_poly t]
    rwa [heq]
  -- Orthogonality: ∫_0^∞ t^k * P1 t * t * exp(-t) dt = 0 for k = 0..5
  have horth : ∀ k : ℕ, k ≤ 5 →
      IntegrableOn (fun t : ℝ => t ^ k * P1 t * t * Real.exp (-t)) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), t ^ k * P1 t * t * Real.exp (-t) = 0 := by
    intro k hk
    let L : List (ℝ × ℕ) :=
      [(5040, k + 1), (-15120, k + 2), (12600, k + 3),
       (-4200, k + 4), (630, k + 5), (-42, k + 6), (1, k + 7)]
    have hrew : (fun t : ℝ => t ^ k * P1 t * t * Real.exp (-t)) =
        fun t : ℝ =>
          5040 * (t ^ (k + 1) * Real.exp (-t)) +
          ((-15120) * (t ^ (k + 2) * Real.exp (-t)) +
          (12600 * (t ^ (k + 3) * Real.exp (-t)) +
          ((-4200) * (t ^ (k + 4) * Real.exp (-t)) +
          (630 * (t ^ (k + 5) * Real.exp (-t)) +
          ((-42) * (t ^ (k + 6) * Real.exp (-t)) +
          (1 * (t ^ (k + 7) * Real.exp (-t)))))))) := by
      ext t; dsimp only [P1]; ring
    rw [hrew]
    have hi1 := (integrableOn_pow_mul_exp_neg (k + 1)).const_mul (5040 : ℝ)
    have hi2 := (integrableOn_pow_mul_exp_neg (k + 2)).const_mul (-15120 : ℝ)
    have hi3 := (integrableOn_pow_mul_exp_neg (k + 3)).const_mul (12600 : ℝ)
    have hi4 := (integrableOn_pow_mul_exp_neg (k + 4)).const_mul (-4200 : ℝ)
    have hi5 := (integrableOn_pow_mul_exp_neg (k + 5)).const_mul (630 : ℝ)
    have hi6 := (integrableOn_pow_mul_exp_neg (k + 6)).const_mul (-42 : ℝ)
    have hi7 := (integrableOn_pow_mul_exp_neg (k + 7)).const_mul (1 : ℝ)
    have hi67 := integrableOn_add_Ioi hi6 hi7
    have hi57 := integrableOn_add_Ioi hi5 hi67
    have hi47 := integrableOn_add_Ioi hi4 hi57
    have hi37 := integrableOn_add_Ioi hi3 hi47
    have hi27 := integrableOn_add_Ioi hi2 hi37
    refine ⟨integrableOn_add_Ioi hi1 hi27, ?_⟩
    rw [integral_add_Ioi hi1 hi27, integral_add_Ioi hi2 hi37, integral_add_Ioi hi3 hi47,
      integral_add_Ioi hi4 hi57, integral_add_Ioi hi5 hi67, integral_add_Ioi hi6 hi7]
    simp only [integral_const_mul, integral_pow_mul_exp_neg]
    interval_cases k <;> norm_num [Nat.factorial]
  have hQP_int : IntegrableOn (fun t : ℝ => Q1 t * P1 t * t * Real.exp (-t)) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), Q1 t * P1 t * t * Real.exp (-t) = 0 := by
    let a0 := 15120 + 12600*x + 4200*x^2 + 630*x^3 + 42*x^4 + x^5
    let a1 := -(12600 + 4200*x + 630*x^2 + 42*x^3 + x^4)
    let a2 := 4200 + 630*x + 42*x^2 + x^3
    let a3 := -(630 + 42*x + x^2)
    let a4 := 42 + x
    let a5 := (-1 : ℝ)
    have hrew : (fun t : ℝ => Q1 t * P1 t * t * Real.exp (-t)) =
        fun t : ℝ =>
          a0 * (t ^ 0 * P1 t * t * Real.exp (-t)) +
          (a1 * (t ^ 1 * P1 t * t * Real.exp (-t)) +
          (a2 * (t ^ 2 * P1 t * t * Real.exp (-t)) +
          (a3 * (t ^ 3 * P1 t * t * Real.exp (-t)) +
          (a4 * (t ^ 4 * P1 t * t * Real.exp (-t)) +
          a5 * (t ^ 5 * P1 t * t * Real.exp (-t)))))) := by
      ext t; dsimp only [Q1, a0, a1, a2, a3, a4, a5]; ring
    rw [hrew]
    have h0 := horth 0 (by omega)
    have h1 := horth 1 (by omega)
    have h2 := horth 2 (by omega)
    have h3 := horth 3 (by omega)
    have h4 := horth 4 (by omega)
    have h5 := horth 5 (by omega)
    have hi0 := h0.1.const_mul a0
    have hi1 := h1.1.const_mul a1
    have hi2 := h2.1.const_mul a2
    have hi3 := h3.1.const_mul a3
    have hi4 := h4.1.const_mul a4
    have hi5 := h5.1.const_mul a5
    have hi45 := integrableOn_add_Ioi hi4 hi5
    have hi35 := integrableOn_add_Ioi hi3 hi45
    have hi25 := integrableOn_add_Ioi hi2 hi35
    have hi15 := integrableOn_add_Ioi hi1 hi25
    refine ⟨integrableOn_add_Ioi hi0 hi15, ?_⟩
    rw [integral_add_Ioi hi0 hi15, integral_add_Ioi hi1 hi25, integral_add_Ioi hi2 hi35,
      integral_add_Ioi hi3 hi45, integral_add_Ioi hi4 hi5]
    simp only [integral_const_mul, h0.2, h1.2, h2.2, h3.2, h4.2, h5.2, mul_zero, add_zero]
  have hP1sq_int : IntegrableOn (fun t : ℝ => (P1 t) ^ 2 * (t * Real.exp (-t) / (x + t)))
      (Ioi 0) volume := by
    have h := integrableOn_poly_exp_div hx 1 (fun t => (P1 t) ^ 2)
      ⟨[5040^2,
        2*5040*(-15120),
        (-15120)^2 + 2*5040*12600,
        2*5040*(-4200) + 2*(-15120)*12600,
        12600^2 + 2*5040*630 + 2*(-15120)*(-4200),
        2*5040*(-42) + 2*(-15120)*630 + 2*12600*(-4200),
        (-4200)^2 + 2*5040*1 + 2*(-15120)*(-42) + 2*12600*630,
        2*(-15120)*1 + 2*12600*(-42) + 2*(-4200)*630,
        630^2 + 2*12600*1 + 2*(-4200)*(-42),
        2*(-4200)*1 + 2*630*(-42),
        (-42)^2 + 2*630*1,
        2*(-42)*1,
        1], fun t => by
        simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, P1]
        ring⟩
    convert h using 1
    ext t; ring
  have hI_int : IntegrableOn (fun t : ℝ => t * Real.exp (-t) / (x + t)) (Ioi 0) volume := by
    simpa using integrableOn_pow_exp_div hx 1
  have hae : (fun t : ℝ => (D 1 x) ^ 2 * (t * Real.exp (-t) / (x + t)) -
      (P1 t) ^ 2 * (t * Real.exp (-t) / (x + t))) =ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ => D 1 x * (Q1 t * t * Real.exp (-t)) + Q1 t * P1 t * t * Real.exp (-t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hP1_sq t ht]; ring
  have heq := integral_congr_ae hae
  rw [integral_sub (hI_int.const_mul _) hP1sq_int, integral_const_mul,
    integral_add (hQ1_integrable.const_mul _) hQP_int.1,
    integral_const_mul, hQ1_int_val, hQP_int.2, add_zero] at heq
  have hnonneg : 0 ≤ ∫ t in Ioi (0 : ℝ), (P1 t) ^ 2 * (t * Real.exp (-t) / (x + t)) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hpos : 0 < x + t := add_pos hx ht
    positivity
  have hDpos : 0 < D 1 x := D_one_pos hx
  have hle : D 1 x * N 1 x ≤ (D 1 x) ^ 2 * ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / (x + t) := by
    linarith
  rw [R, div_le_iff₀ hDpos]
  nlinarith

lemma quadrature_lower_a2 {x : ℝ} (hx : 0 < x) :
    2 * R 2 x ≤ ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-t) / (x + t) := by
  let P2 : ℝ → ℝ := fun t =>
    20160 - 40320*t + 25200*t^2 - 6720*t^3 + 840*t^4 - 48*t^5 + t^6
  let Q2 : ℝ → ℝ := fun t =>
    (40320 + 25200*x + 6720*x^2 + 840*x^3 + 48*x^4 + x^5) +
    (-(25200 + 6720*x + 840*x^2 + 48*x^3 + x^4)) * t +
    (6720 + 840*x + 48*x^2 + x^3) * t^2 +
    (-(840 + 48*x + x^2)) * t^3 +
    (48 + x) * t^4 +
    (-1) * t^5
  have hQ2_eq : ∀ t : ℝ, D 2 x - P2 t = (x + t) * Q2 t := by
    intro t; rw [D_two_eq]; dsimp only [P2, Q2]; ring
  have hP2_sq : ∀ t : ℝ, 0 < t →
      (D 2 x) ^ 2 * (t ^ 2 * Real.exp (-t) / (x + t)) -
      (P2 t) ^ 2 * (t ^ 2 * Real.exp (-t) / (x + t)) =
      (D 2 x * Q2 t + Q2 t * P2 t) * t ^ 2 * Real.exp (-t) := by
    intro t ht
    have hxt : x + t ≠ 0 := ne_of_gt (add_pos hx ht)
    have hfac : (D 2 x) ^ 2 - (P2 t) ^ 2 = (x + t) * (D 2 x * Q2 t + Q2 t * P2 t) := by
      have h1 := hQ2_eq t
      calc (D 2 x) ^ 2 - (P2 t) ^ 2 = (D 2 x - P2 t) * (D 2 x + P2 t) := by ring
        _ = (x + t) * Q2 t * (D 2 x + P2 t) := by rw [h1]
        _ = (x + t) * (D 2 x * Q2 t + Q2 t * P2 t) := by ring
    field_simp [hxt]
    linarith [mul_comm ((D 2 x) ^ 2 - (P2 t) ^ 2) (t ^ 2 * Real.exp (-t)),
      congrArg (· * (t ^ 2 * Real.exp (-t))) hfac]
  let cQ2 : List ℝ :=
    [0, 0,
     40320 + 25200*x + 6720*x^2 + 840*x^3 + 48*x^4 + x^5,
     -(25200 + 6720*x + 840*x^2 + 48*x^3 + x^4),
     6720 + 840*x + 48*x^2 + x^3,
     -(840 + 48*x + x^2),
     48 + x,
     -1]
  have hQ2_poly : ∀ t : ℝ, Q2 t * t ^ 2 = (cQ2.zipIdx.map (fun q => q.1 * t ^ q.2)).sum := by
    intro t
    simp only [cQ2, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Q2]
    ring
  have hQ2_int_val : ∫ t in Ioi (0 : ℝ), Q2 t * t ^ 2 * Real.exp (-t) = 2 * N 2 x := by
    have h := (integral_list_poly_exp_neg cQ2).2
    have heq : (fun t : ℝ => Q2 t * t ^ 2 * Real.exp (-t)) =
        fun t : ℝ => (cQ2.zipIdx.map (fun q => q.1 * t ^ q.2)).sum * Real.exp (-t) := by
      ext t; rw [hQ2_poly t]
    rw [heq, h, N_two_eq]
    simp only [cQ2, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.factorial]
    norm_num
    ring
  have hQ2_integrable : IntegrableOn (fun t : ℝ => Q2 t * t ^ 2 * Real.exp (-t)) (Ioi 0) volume := by
    have h := (integral_list_poly_exp_neg cQ2).1
    have heq : (fun t : ℝ => Q2 t * t ^ 2 * Real.exp (-t)) =
        fun t : ℝ => (cQ2.zipIdx.map (fun q => q.1 * t ^ q.2)).sum * Real.exp (-t) := by
      ext t; rw [hQ2_poly t]
    rwa [heq]
  have horth : ∀ k : ℕ, k ≤ 5 →
      IntegrableOn (fun t : ℝ => t ^ k * P2 t * t ^ 2 * Real.exp (-t)) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), t ^ k * P2 t * t ^ 2 * Real.exp (-t) = 0 := by
    intro k hk
    have hrew : (fun t : ℝ => t ^ k * P2 t * t ^ 2 * Real.exp (-t)) =
        fun t : ℝ =>
          20160 * (t ^ (k + 2) * Real.exp (-t)) +
          ((-40320) * (t ^ (k + 3) * Real.exp (-t)) +
          (25200 * (t ^ (k + 4) * Real.exp (-t)) +
          ((-6720) * (t ^ (k + 5) * Real.exp (-t)) +
          (840 * (t ^ (k + 6) * Real.exp (-t)) +
          ((-48) * (t ^ (k + 7) * Real.exp (-t)) +
          (1 * (t ^ (k + 8) * Real.exp (-t)))))))) := by
      ext t; dsimp only [P2]; ring
    rw [hrew]
    have hi1 := (integrableOn_pow_mul_exp_neg (k + 2)).const_mul (20160 : ℝ)
    have hi2 := (integrableOn_pow_mul_exp_neg (k + 3)).const_mul (-40320 : ℝ)
    have hi3 := (integrableOn_pow_mul_exp_neg (k + 4)).const_mul (25200 : ℝ)
    have hi4 := (integrableOn_pow_mul_exp_neg (k + 5)).const_mul (-6720 : ℝ)
    have hi5 := (integrableOn_pow_mul_exp_neg (k + 6)).const_mul (840 : ℝ)
    have hi6 := (integrableOn_pow_mul_exp_neg (k + 7)).const_mul (-48 : ℝ)
    have hi7 := (integrableOn_pow_mul_exp_neg (k + 8)).const_mul (1 : ℝ)
    have hi67 := integrableOn_add_Ioi hi6 hi7
    have hi57 := integrableOn_add_Ioi hi5 hi67
    have hi47 := integrableOn_add_Ioi hi4 hi57
    have hi37 := integrableOn_add_Ioi hi3 hi47
    have hi27 := integrableOn_add_Ioi hi2 hi37
    refine ⟨integrableOn_add_Ioi hi1 hi27, ?_⟩
    rw [integral_add_Ioi hi1 hi27, integral_add_Ioi hi2 hi37, integral_add_Ioi hi3 hi47,
      integral_add_Ioi hi4 hi57, integral_add_Ioi hi5 hi67, integral_add_Ioi hi6 hi7]
    simp only [integral_const_mul, integral_pow_mul_exp_neg]
    interval_cases k <;> norm_num [Nat.factorial]
  have hQP_int : IntegrableOn (fun t : ℝ => Q2 t * P2 t * t ^ 2 * Real.exp (-t)) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), Q2 t * P2 t * t ^ 2 * Real.exp (-t) = 0 := by
    let a0 := 40320 + 25200*x + 6720*x^2 + 840*x^3 + 48*x^4 + x^5
    let a1 := -(25200 + 6720*x + 840*x^2 + 48*x^3 + x^4)
    let a2 := 6720 + 840*x + 48*x^2 + x^3
    let a3 := -(840 + 48*x + x^2)
    let a4 := 48 + x
    let a5 := (-1 : ℝ)
    have hrew : (fun t : ℝ => Q2 t * P2 t * t ^ 2 * Real.exp (-t)) =
        fun t : ℝ =>
          a0 * (t ^ 0 * P2 t * t ^ 2 * Real.exp (-t)) +
          (a1 * (t ^ 1 * P2 t * t ^ 2 * Real.exp (-t)) +
          (a2 * (t ^ 2 * P2 t * t ^ 2 * Real.exp (-t)) +
          (a3 * (t ^ 3 * P2 t * t ^ 2 * Real.exp (-t)) +
          (a4 * (t ^ 4 * P2 t * t ^ 2 * Real.exp (-t)) +
          a5 * (t ^ 5 * P2 t * t ^ 2 * Real.exp (-t)))))) := by
      ext t; dsimp only [Q2, a0, a1, a2, a3, a4, a5]; ring
    rw [hrew]
    have h0 := horth 0 (by omega)
    have h1 := horth 1 (by omega)
    have h2 := horth 2 (by omega)
    have h3 := horth 3 (by omega)
    have h4 := horth 4 (by omega)
    have h5 := horth 5 (by omega)
    have hi0 := h0.1.const_mul a0
    have hi1 := h1.1.const_mul a1
    have hi2 := h2.1.const_mul a2
    have hi3 := h3.1.const_mul a3
    have hi4 := h4.1.const_mul a4
    have hi5 := h5.1.const_mul a5
    have hi45 := integrableOn_add_Ioi hi4 hi5
    have hi35 := integrableOn_add_Ioi hi3 hi45
    have hi25 := integrableOn_add_Ioi hi2 hi35
    have hi15 := integrableOn_add_Ioi hi1 hi25
    refine ⟨integrableOn_add_Ioi hi0 hi15, ?_⟩
    rw [integral_add_Ioi hi0 hi15, integral_add_Ioi hi1 hi25, integral_add_Ioi hi2 hi35,
      integral_add_Ioi hi3 hi45, integral_add_Ioi hi4 hi5]
    simp only [integral_const_mul, h0.2, h1.2, h2.2, h3.2, h4.2, h5.2, mul_zero, add_zero]
  have hP2sq_int : IntegrableOn (fun t : ℝ => (P2 t) ^ 2 * (t ^ 2 * Real.exp (-t) / (x + t)))
      (Ioi 0) volume := by
    have h := integrableOn_poly_exp_div hx 2 (fun t => (P2 t) ^ 2)
      ⟨[20160^2,
        2*20160*(-40320),
        (-40320)^2 + 2*20160*25200,
        2*20160*(-6720) + 2*(-40320)*25200,
        25200^2 + 2*20160*840 + 2*(-40320)*(-6720),
        2*20160*(-48) + 2*(-40320)*840 + 2*25200*(-6720),
        (-6720)^2 + 2*20160*1 + 2*(-40320)*(-48) + 2*25200*840,
        2*(-40320)*1 + 2*25200*(-48) + 2*(-6720)*840,
        840^2 + 2*25200*1 + 2*(-6720)*(-48),
        2*(-6720)*1 + 2*840*(-48),
        (-48)^2 + 2*840*1,
        2*(-48)*1,
        1], fun t => by
        simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, P2]
        ring⟩
    convert h using 1
    ext t; ring
  have hI2_int : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t) / (x + t)) (Ioi 0) volume :=
    integrableOn_pow_exp_div hx 2
  have hae : (fun t : ℝ => (D 2 x) ^ 2 * (t ^ 2 * Real.exp (-t) / (x + t)) -
      (P2 t) ^ 2 * (t ^ 2 * Real.exp (-t) / (x + t))) =ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ => D 2 x * (Q2 t * t ^ 2 * Real.exp (-t)) + Q2 t * P2 t * t ^ 2 * Real.exp (-t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hP2_sq t ht]; ring
  have heq := integral_congr_ae hae
  rw [integral_sub (hI2_int.const_mul _) hP2sq_int, integral_const_mul,
    integral_add (hQ2_integrable.const_mul _) hQP_int.1,
    integral_const_mul, hQ2_int_val, hQP_int.2, add_zero] at heq
  have hnonneg : 0 ≤ ∫ t in Ioi (0 : ℝ), (P2 t) ^ 2 * (t ^ 2 * Real.exp (-t) / (x + t)) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hpos : 0 < x + t := add_pos hx ht
    positivity
  have hDpos : 0 < D 2 x := D_two_pos hx
  have hle : D 2 x * (2 * N 2 x) ≤ (D 2 x) ^ 2 * ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-t) / (x + t) := by
    linarith
  rw [R, mul_div_assoc', div_le_iff₀ hDpos]
  nlinarith

lemma quadrature_upper_a1 {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / (x + t)) ≤ (1 - 2 * R 2 x) / x := by
  have h1_int : IntegrableOn (fun t : ℝ => t * Real.exp (-t) / (x + t)) (Ioi 0) volume := by
    simpa using integrableOn_pow_exp_div hx 1
  have h2_int : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t) / (x + t)) (Ioi 0) volume :=
    integrableOn_pow_exp_div hx 2
  have hae : (fun t : ℝ => x * (t * Real.exp (-t) / (x + t)) + t ^ 2 * Real.exp (-t) / (x + t)) =ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ => t ^ 1 * Real.exp (-t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hxt : x + t ≠ 0 := ne_of_gt (add_pos hx ht)
    field_simp [hxt]
  have hsum := integral_congr_ae hae
  rw [integral_add (h1_int.const_mul x) h2_int, integral_const_mul, integral_pow_mul_exp_neg 1] at hsum
  norm_num [Nat.factorial] at hsum
  have hlow := quadrature_lower_a2 hx
  rw [le_div_iff₀ hx]
  linarith

theorem part1 :
    ∀ x : ℝ, 0 < x →
      let f := fun t : ℝ => t * Real.exp (-t) / (x+t)
      let I := MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) f
      0 < D 1 x ∧ 0 < D 2 x ∧
      MeasureTheory.IntegrableOn f (Set.Ioi 0) MeasureTheory.volume ∧
      R 1 x ≤ I ∧ I ≤ (1 - 2 * R 2 x) / x := by
  intro x hx
  refine ⟨D_one_pos hx, D_two_pos hx, ?_, quadrature_lower_a1 hx, quadrature_upper_a1 hx⟩
  simpa using integrableOn_pow_exp_div hx 1

lemma integral_inv_sq_mul_exp {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi (1 : ℝ), (u ^ 2)⁻¹ * Real.exp (-c * u) =
      Real.exp (-c) * ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / (c + t) := by
  have hint_sq : IntegrableOn (fun u : ℝ => (u ^ 2)⁻¹ * Real.exp (-c * u)) (Ioi 1) volume := by
    refine (integrableOn_exp_neg_mul hc 1).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u hu
      have hu0 : u ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (lt_trans zero_lt_one hu))
      exact (((continuous_pow 2).continuousAt.inv₀ hu0).mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt)).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : (1 : ℝ) ≤ u := le_of_lt hu
      have hu2 : (1 : ℝ) ≤ u ^ 2 := by nlinarith
      rw [Real.norm_of_nonneg (by positivity)]
      calc (u ^ 2)⁻¹ * Real.exp (-c * u) ≤ 1 * Real.exp (-c * u) :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hu2) (Real.exp_pos _).le
        _ = Real.exp (-c * u) := one_mul _
  have hint_inv : IntegrableOn (fun u : ℝ => u⁻¹ * Real.exp (-c * u)) (Ioi 1) volume := by
    refine (integrableOn_exp_neg_mul hc 1).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u hu
      have hu0 : u ≠ 0 := ne_of_gt (lt_trans zero_lt_one hu)
      exact ((continuousAt_inv₀ hu0).mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt)).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : (1 : ℝ) ≤ u := le_of_lt hu
      rw [Real.norm_of_nonneg (by positivity)]
      calc u⁻¹ * Real.exp (-c * u) ≤ 1 * Real.exp (-c * u) :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hu1) (Real.exp_pos _).le
        _ = Real.exp (-c * u) := one_mul _
  have hd : ∀ u ∈ Ici (1 : ℝ),
      HasDerivAt (fun s : ℝ => -(s⁻¹ * Real.exp (-c * s)))
        ((u ^ 2)⁻¹ * Real.exp (-c * u) + c * (u⁻¹ * Real.exp (-c * u))) u := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hu)
    have h1 : HasDerivAt (fun s : ℝ => s⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu0
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-c * s)) (-c * Real.exp (-c * u)) u := by
      have hlin : HasDerivAt (fun s : ℝ => -c * s) (-c) u := by
        simpa using (hasDerivAt_id u).const_mul (-c)
      simpa [mul_comm] using hlin.exp
    have h3 := (h1.mul h2).neg
    convert h3 using 1
    ring
  have hlim : Tendsto (fun s : ℝ => -(s⁻¹ * Real.exp (-c * s))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -c * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    have h2 : Tendsto (fun s : ℝ => Real.exp (-c * s)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp h1
    have h3 : Tendsto (fun s : ℝ => s⁻¹ * Real.exp (-c * s)) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul h2
    simpa using h3.neg
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (hint_sq.add (hint_inv.const_mul c)) hlim
  simp only [inv_one, one_mul, mul_one, zero_sub, neg_neg] at hibp
  rw [integral_add hint_sq (hint_inv.const_mul c), integral_const_mul] at hibp
  have hcov : c * ∫ u in Ioi (1 : ℝ), u⁻¹ * Real.exp (-c * u) =
      Real.exp (-c) * (c * ∫ t in Ioi (0 : ℝ), Real.exp (-t) / (c + t)) := by
    have hsub1 : (∫ s in Ioi (0 : ℝ), (s + 1)⁻¹ * Real.exp (-c * (s + 1))) =
        ∫ u in Ioi (1 : ℝ), u⁻¹ * Real.exp (-c * u) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      conv_rhs => rw [← MeasureTheory.integral_add_right_eq_self _ (1 : ℝ)]
      congr 1; ext s
      by_cases hs : 0 < s
      · have hs1 : 1 < s + 1 := by linarith
        simp [Set.indicator, hs, hs1]
      · have hs1 : ¬(1 < s + 1) := by linarith
        simp [Set.indicator, hs, hs1]
    have hsub2 := integral_comp_mul_left_Ioi
      (fun s : ℝ => (s + 1)⁻¹ * Real.exp (-c * (s + 1))) (0 : ℝ) (inv_pos.mpr hc)
    simp only [mul_zero, smul_eq_mul, inv_inv] at hsub2
    have h3 : ∫ t in Ioi (0 : ℝ), (c⁻¹ * t + 1)⁻¹ * Real.exp (-c * (c⁻¹ * t + 1)) =
        Real.exp (-c) * (c * ∫ t in Ioi (0 : ℝ), Real.exp (-t) / (c + t)) := by
      rw [← integral_const_mul, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      have hct : c + t ≠ 0 := ne_of_gt (add_pos hc ht)
      have hc0 : c ≠ 0 := hc.ne'
      have hexp : Real.exp (-c * (c⁻¹ * t + 1)) = Real.exp (-c) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; field_simp [hc0]; ring
      rw [hexp]
      field_simp [hc0, hct]
      rw [add_comm t c, div_self hct]
    rw [← hsub1, ← hsub2, h3]
  have hint0 : IntegrableOn (fun t : ℝ => Real.exp (-t) / (c + t)) (Ioi 0) volume := by
    simpa using integrableOn_pow_exp_div hc 0
  have hint1 : IntegrableOn (fun t : ℝ => t * Real.exp (-t) / (c + t)) (Ioi 0) volume := by
    simpa using integrableOn_pow_exp_div hc 1
  have hsplit : (∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / (c + t)) +
      c * (∫ t in Ioi (0 : ℝ), Real.exp (-t) / (c + t)) = 1 := by
    rw [← integral_const_mul, ← integral_add hint1 (hint0.const_mul c)]
    have hae : (fun t : ℝ => t * Real.exp (-t) / (c + t) + c * (Real.exp (-t) / (c + t))) =ᵐ[volume.restrict (Ioi 0)]
        (fun t : ℝ => t ^ 0 * Real.exp (-t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hct : c + t ≠ 0 := ne_of_gt (add_pos hc ht)
      field_simp [hct]; ring
    rw [integral_congr_ae hae, integral_pow_mul_exp_neg 0]
    norm_num [Nat.factorial]
  have hmul := congrArg (Real.exp (-c) * ·) hsplit
  rw [mul_add, mul_one] at hmul
  linarith

end LaguerreM6Part1
