import Conjectures.Cuts.Refute280c13264ade189b489321f9.Profile

/-
Copyright 2026 The Formal Conjectures Authors and Mira Leung.

Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/-
Adapted to Mathlib 4.36 and split into modules for the platform.
Source: https://github.com/miraleung/formal-conjectures-proofs/tree/c1c94d8ad5cf4b2b9718d0fc8488249825257322/arxiv-1701-08900-second-moment
Formalization by Mira Leung, following Tohid Atashbar's disproof.
Original disproof and verification: https://hexagonmath.org/abs/2611.01507v1
-/

namespace StableMarketCounterexample

open Filter MeasureTheory Finset
open scoped Topology BigOperators Nat

lemma beta_integral_Icc (a b : ℕ) (t : ℝ) :
    ∫ x in (0 : ℝ)..t, x ^ a * (t - x) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) * t ^ (a + b + 1) := by
  induction a generalizing b with
  | zero =>
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x ↦ -((t - x) ^ (b + 1) / (b + 1 : ℝ))) ((t - x) ^ b) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ ↦ t - x) (0 - 1) x :=
        (hasDerivAt_const x t).sub (hasDerivAt_id x)
      have h2 := ((h1.pow (b + 1)).div_const (b + 1 : ℝ)).neg
      refine h2.congr_deriv ?_
      have hne : (b + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
      ring
    have hint : IntervalIntegrable (fun x : ℝ ↦ (t - x) ^ b) volume 0 t :=
      ((continuous_const.sub continuous_id).pow b).intervalIntegrable _ _
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [pow_zero, one_mul, zero_add] at hval ⊢
    rw [hval]
    have hfact : ((b + 1).factorial : ℝ) = (b + 1 : ℝ) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hne : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hne1 : (b + 1 : ℝ) ≠ 0 := by positivity
    rw [hfact]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero b), sub_zero, Nat.factorial_zero,
      Nat.cast_one, one_mul]
    field_simp [hne, hne1]
    ring
  | succ a ih =>
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ x ^ (a + 1)) ((a + 1 : ℝ) * x ^ a) x := by
      intro x _
      simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (a + 1) x
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ -((t - x) ^ (b + 1) / (b + 1 : ℝ))) ((t - x) ^ b) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ ↦ t - x) (0 - 1) x :=
        (hasDerivAt_const x t).sub (hasDerivAt_id x)
      have h2 := ((h1.pow (b + 1)).div_const (b + 1 : ℝ)).neg
      refine h2.congr_deriv ?_
      have hne : (b + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
      ring
    have hiu : IntervalIntegrable (fun x : ℝ ↦ (a + 1 : ℝ) * x ^ a) volume 0 t :=
      (continuous_const.mul (continuous_id.pow a)).intervalIntegrable _ _
    have hiv : IntervalIntegrable (fun x : ℝ ↦ (t - x) ^ b) volume 0 t :=
      ((continuous_const.sub continuous_id).pow b).intervalIntegrable _ _
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hiu hiv
    have hsimp :
        ∫ x in (0 : ℝ)..t, ((a + 1 : ℝ) * x ^ a) * -((t - x) ^ (b + 1) / (b + 1 : ℝ)) =
          -((a + 1 : ℝ) / (b + 1 : ℝ)) * ∫ x in (0 : ℝ)..t, x ^ a * (t - x) ^ (b + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext x; ring
    rw [hparts, hsimp, ih (b + 1)]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero _), zero_div, neg_zero, mul_zero,
      zero_mul, sub_zero]
    have ha1 : ((a + 1).factorial : ℝ) = (a + 1 : ℝ) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hb1 : ((b + 1).factorial : ℝ) = (b + 1 : ℝ) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hab : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hab, ha1, hb1]
    have hne : (b + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hne]
    ring

lemma beta_integral_unit (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  simpa using beta_integral_Icc a b 1

lemma integral_one_sub_pow (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ k = 1 / (k + 1 : ℝ) := by
  have h := beta_integral_unit 0 k
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add] at h
  rw [h, Nat.factorial_succ]
  push_cast
  have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hne]

lemma integral_mul_one_sub_pow (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x * (1 - x) ^ k = 1 / ((k + 1 : ℝ) * (k + 2 : ℝ)) := by
  have h := beta_integral_unit 1 k
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h
  rw [h]
  have h1 : 1 + k + 1 = k + 2 := by omega
  rw [h1, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hne]
  ring

lemma hasDerivAt_exp_neg_mul (s t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-s * t)) (-s * Real.exp (-s * t)) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -s * t) (-s) t := by
    simpa using (hasDerivAt_id t).const_mul (-s)
  convert h1.exp using 1
  ring

lemma integral_exp_neg_mul {s : ℝ} (hs : 0 < s) :
    ∫ t in (0 : ℝ)..1, Real.exp (-s * t) = (1 - Real.exp (-s)) / s := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -(Real.exp (-s * t) / s)) (Real.exp (-s * t)) t := by
    intro t _
    have h2 := ((hasDerivAt_exp_neg_mul s t).div_const s).neg
    refine h2.congr_deriv ?_
    field_simp [hs.ne']
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-s * t)) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_zero, Real.exp_zero]
  ring

lemma integral_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) :
    ∫ t in (0 : ℝ)..1, t * Real.exp (-s * t) = (1 - (1 + s) * Real.exp (-s)) / s ^ 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -((t / s + 1 / s ^ 2) * Real.exp (-s * t)))
        (t * Real.exp (-s * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ ↦ t / s + 1 / s ^ 2) (1 / s) t := by
      simpa using ((hasDerivAt_id t).div_const s).add_const (1 / s ^ 2)
    have h2 := (h1.mul (hasDerivAt_exp_neg_mul s t)).neg
    refine h2.congr_deriv ?_
    field_simp [hs.ne']
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t * Real.exp (-s * t)) volume 0 1 :=
    (continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_zero, Real.exp_zero, zero_div, zero_add]
  field_simp [hs.ne']
  ring

lemma integral_sq_mul_exp_neg_mul_le {s : ℝ} (hs : 0 < s) :
    ∫ t in (0 : ℝ)..1, t ^ 2 * Real.exp (-s * t) ≤ 2 / s ^ 3 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -((t ^ 2 / s + 2 * t / s ^ 2 + 2 / s ^ 3) * Real.exp (-s * t)))
        (t ^ 2 * Real.exp (-s * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / s + 2 * t / s ^ 2 + 2 / s ^ 3)
        (2 * t / s + 2 / s ^ 2) t := by
      have ha : HasDerivAt (fun t : ℝ ↦ t ^ 2 / s) (2 * t / s) t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).div_const s
      have hb : HasDerivAt (fun t : ℝ ↦ 2 * t / s ^ 2) (2 / s ^ 2) t := by
        simpa using ((hasDerivAt_id t).const_mul 2).div_const (s ^ 2)
      exact (ha.add hb).add_const (2 / s ^ 3)
    have h2 := (h1.mul (hasDerivAt_exp_neg_mul s t)).neg
    refine h2.congr_deriv ?_
    field_simp [hs.ne']
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-s * t)) volume 0 1 :=
    ((continuous_id.pow 2).mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero,
    zero_add, Real.exp_zero]
  have hpos : 0 ≤ (1 / s + 2 / s ^ 2 + 2 / s ^ 3) * Real.exp (-s) := by positivity
  linarith

lemma integral_cube_mul_exp_neg_mul_le {s : ℝ} (hs : 0 < s) :
    ∫ t in (0 : ℝ)..1, t ^ 3 * Real.exp (-s * t) ≤ 6 / s ^ 4 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun t : ℝ ↦
          -((t ^ 3 / s + 3 * t ^ 2 / s ^ 2 + 6 * t / s ^ 3 + 6 / s ^ 4) * Real.exp (-s * t)))
        (t ^ 3 * Real.exp (-s * t)) t := by
    intro t _
    have h1 : HasDerivAt
        (fun t : ℝ ↦ t ^ 3 / s + 3 * t ^ 2 / s ^ 2 + 6 * t / s ^ 3 + 6 / s ^ 4)
        (3 * t ^ 2 / s + 6 * t / s ^ 2 + 6 / s ^ 3) t := by
      have ha : HasDerivAt (fun t : ℝ ↦ t ^ 3 / s) (3 * t ^ 2 / s) t := by
        simpa using (hasDerivAt_pow 3 t).div_const s
      have hb : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 / s ^ 2) (6 * t / s ^ 2) t := by
        refine (((hasDerivAt_pow 2 t).const_mul 3).div_const (s ^ 2)).congr_deriv ?_
        push_cast; ring
      have hc : HasDerivAt (fun t : ℝ ↦ 6 * t / s ^ 3) (6 / s ^ 3) t := by
        simpa using ((hasDerivAt_id t).const_mul 6).div_const (s ^ 3)
      exact ((ha.add hb).add hc).add_const (6 / s ^ 4)
    have h2 := (h1.mul (hasDerivAt_exp_neg_mul s t)).neg
    refine h2.congr_deriv ?_
    field_simp [hs.ne']
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ 3 * Real.exp (-s * t)) volume 0 1 :=
    ((continuous_id.pow 3).mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [one_pow, mul_one, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
    zero_div, mul_zero, zero_add, Real.exp_zero]
  have hpos : 0 ≤ (1 / s + 3 / s ^ 2 + 6 / s ^ 3 + 6 / s ^ 4) * Real.exp (-s) := by positivity
  linarith

lemma exp_neg_sub_sq_le_one_sub {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    Real.exp (-w - w ^ 2) ≤ 1 - w := by
  let g : ℝ → ℝ := fun x ↦ (1 - x) * Real.exp (x + x ^ 2)
  have hderiv : ∀ x, HasDerivAt g (x * (1 - 2 * x) * Real.exp (x + x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun x : ℝ ↦ x + x ^ 2) (1 + 2 * x) x := by
      refine ((hasDerivAt_id x).add (hasDerivAt_pow 2 x)).congr_deriv ?_
      push_cast; ring
    refine (h1.mul h2.exp).congr_deriv ?_
    ring
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact ((continuous_const.sub continuous_id).mul
        (Real.continuous_exp.comp (continuous_id.add (continuous_id.pow 2)))).continuousOn
    · intro x _; exact (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      have h1 : 0 ≤ x := hx.1.le
      have h2 : 0 ≤ 1 - 2 * x := by linarith [hx.2]
      positivity
  have hg : g 0 ≤ g w := hmono ⟨le_rfl, by norm_num⟩ ⟨hw0, hw1⟩ hw0
  simp only [g, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.exp_zero, mul_one] at hg
  have hpos : 0 < Real.exp (w + w ^ 2) := Real.exp_pos _
  have hmul : Real.exp (-w - w ^ 2) * Real.exp (w + w ^ 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  nlinarith

lemma one_sub_le_exp_neg (w : ℝ) : 1 - w ≤ Real.exp (-w) := by
  linarith [Real.add_one_le_exp (-w)]

lemma one_sub_mul_le_pow {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 1 - ((k + 1 : ℕ) : ℝ) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      push_cast
      have : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
      nlinarith
    exact h3.trans h2

lemma numDerangements_ge_factorial_div_three :
    ∀ a : ℕ, 2 ≤ a → (a.factorial : ℝ) / 3 ≤ (numDerangements a : ℝ) := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    match a with
    | 0 | 1 => omega
    | 2 => simp [numDerangements]; norm_num
    | 3 => simp [numDerangements]; norm_num
    | k + 4 =>
      have hk2 : 2 ≤ k + 2 := by omega
      have hk3 : 2 ≤ k + 3 := by omega
      have h1 := ih (k + 2) (by omega) hk2
      have h2 := ih (k + 3) (by omega) hk3
      have hrec : (numDerangements (k + 4) : ℝ) =
          (k + 3 : ℝ) * ((numDerangements (k + 2) : ℝ) + (numDerangements (k + 3) : ℝ)) := by
        have := numDerangements_add_two (k + 2)
        have heq : numDerangements (k + 4) =
            (k + 3) * (numDerangements (k + 2) + numDerangements (k + 3)) := by
          simpa [Nat.add_assoc] using this
        exact_mod_cast heq
      rw [hrec]
      have hfact : ((k + 4).factorial : ℝ) =
          (k + 3 : ℝ) * (((k + 2).factorial : ℝ) + ((k + 3).factorial : ℝ)) := by
        have h3 : ((k + 3).factorial : ℝ) = (k + 3 : ℝ) * ((k + 2).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have h4 : ((k + 4).factorial : ℝ) = (k + 4 : ℝ) * ((k + 3).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [h4, h3]; ring
      rw [hfact]
      have hpos : (0 : ℝ) ≤ (k + 3 : ℝ) := by positivity
      nlinarith

/- ### Module 2: Inductive Orthant-Integral Identity -/

def posOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ))

lemma measurableSet_posOrthant (n : ℕ) : MeasurableSet (posOrthant n) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioi)

lemma lintegral_Ioo_beta (a b : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ t in Set.Ioo (0 : ℝ) s, ENNReal.ofReal (t ^ a * (s - t) ^ b) =
      ENNReal.ofReal ((a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ)) *
        ENNReal.ofReal (s ^ (a + b + 1)) := by
  have hcont : Continuous (fun t : ℝ ↦ t ^ a * (s - t) ^ b) :=
    (continuous_id.pow a).mul ((continuous_const.sub continuous_id).pow b)
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ a * (s - t) ^ b) (Set.Ioc 0 s) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 s)] (fun t : ℝ ↦ t ^ a * (s - t) ^ b) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 : 0 ≤ t := ht.1.le
    have h2 : 0 ≤ s - t := sub_nonneg.mpr ht.2
    positivity
  have h1 : ∫⁻ t in Set.Ioo (0 : ℝ) s, ENNReal.ofReal (t ^ a * (s - t) ^ b) =
      ∫⁻ t in Set.Ioc (0 : ℝ) s, ENNReal.ofReal (t ^ a * (s - t) ^ b) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hs.le, beta_integral_Icc a b s, ENNReal.ofReal_mul]
  positivity

lemma lintegral_conv_step (a b : ℕ) {f : ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ a) *
        (∫⁻ s' in Set.Ioi (0 : ℝ), f (t + s') * ENNReal.ofReal (s' ^ b)) =
      ENNReal.ofReal ((a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ)) *
        ∫⁻ s in Set.Ioi (0 : ℝ), f s * ENNReal.ofReal (s ^ (a + b + 1)) := by
  let g : ℝ → ℝ → ENNReal := fun t s ↦
    if 0 < t ∧ t < s then f s * ENNReal.ofReal (t ^ a * (s - t) ^ b) else 0
  have hg_meas : Measurable (Function.uncurry g) := by
    have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := by
      change MeasurableSet ({p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | p.1 < p.2})
      exact (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    have hval : Measurable (fun p : ℝ × ℝ ↦
        f p.2 * ENNReal.ofReal (p.1 ^ a * (p.2 - p.1) ^ b)) :=
      (hf.comp measurable_snd).mul
        (ENNReal.measurable_ofReal.comp
          ((measurable_fst.pow_const a).mul ((measurable_snd.sub measurable_fst).pow_const b)))
    exact Measurable.ite hset hval measurable_const
  have hlhs :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ a) *
          (∫⁻ s' in Set.Ioi (0 : ℝ), f (t + s') * ENNReal.ofReal (s' ^ b)) =
        ∫⁻ t, ∫⁻ s, g t s := by
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; ext t
    by_cases ht : 0 < t
    · simp only [Set.indicator_of_mem (show t ∈ Set.Ioi 0 from ht)]
      have hshift :
          ∫⁻ s' in Set.Ioi (0 : ℝ), f (t + s') * ENNReal.ofReal (s' ^ b) =
            ∫⁻ s, (if t < s then f s * ENNReal.ofReal ((s - t) ^ b) else 0) := by
        rw [← lintegral_add_left_eq_self
          (fun s ↦ if t < s then f s * ENNReal.ofReal ((s - t) ^ b) else 0) t,
          ← lintegral_indicator measurableSet_Ioi]
        congr 1; ext s'
        by_cases hs' : 0 < s'
        · have hts : t < t + s' := by linarith
          simp [Set.indicator_of_mem (show s' ∈ Set.Ioi 0 from hs'), hts]
        · have hts : ¬ t < t + s' := by linarith
          simp [Set.indicator_of_notMem (show s' ∉ Set.Ioi 0 from hs'), hts]
      rw [hshift, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; ext s
      by_cases hts : t < s
      · simp only [g, ht, hts, and_self, ↓reduceIte]
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (t ^ a)), mul_assoc,
          ← ENNReal.ofReal_mul (pow_nonneg ht.le a)]
      · simp [g, ht, hts]
    · simp only [Set.indicator_of_notMem (show t ∉ Set.Ioi 0 from ht)]
      symm
      convert lintegral_zero with s
      simp [g, ht]
  rw [hlhs, lintegral_lintegral_swap hg_meas.aemeasurable]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioi]
  congr 1; ext s
  by_cases hs : 0 < s
  · simp only [Set.indicator_of_mem (show s ∈ Set.Ioi 0 from hs)]
    have hinner : ∫⁻ t, g t s =
        f s * ∫⁻ t in Set.Ioo (0 : ℝ) s, ENNReal.ofReal (t ^ a * (s - t) ^ b) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      have hmeas_ind : Measurable (Set.indicator (Set.Ioo (0 : ℝ) s)
          (fun t : ℝ ↦ ENNReal.ofReal (t ^ a * (s - t) ^ b))) :=
        (ENNReal.measurable_ofReal.comp
          ((measurable_id.pow_const a).mul ((measurable_const.sub measurable_id).pow_const b)))
          |>.indicator measurableSet_Ioo
      rw [← lintegral_const_mul _ hmeas_ind]
      congr 1; ext t
      by_cases hmem : t ∈ Set.Ioo (0 : ℝ) s
      · simp [g, hmem, hmem.1, hmem.2]
      · have hnot : ¬ (0 < t ∧ t < s) := hmem
        simp [g, hmem, hnot]
    rw [hinner, lintegral_Ioo_beta a b hs]
    ring
  · simp only [Set.indicator_of_notMem (show s ∉ Set.Ioi 0 from hs)]
    convert lintegral_zero with t
    have hnot : ¬ (0 < t ∧ t < s) := fun ⟨h1, h2⟩ ↦ hs (h1.trans h2)
    simp [g, hnot]

lemma lintegral_posOrthant_sum_mul_pow :
    ∀ {n : ℕ} (_ : 1 ≤ n) (a : Fin n → ℕ) {f : ℝ → ENNReal} (_ : Measurable f),
      ∫⁻ x in posOrthant n, f (∑ i, x i) * ∏ i, ENNReal.ofReal (x i ^ a i) =
        ENNReal.ofReal
          ((∏ i, (a i).factorial : ℝ) / ((∑ i, (a i + 1) - 1).factorial : ℝ)) *
        ∫⁻ s in Set.Ioi (0 : ℝ), f s * ENNReal.ofReal (s ^ (∑ i, (a i + 1) - 1)) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ a f _
      have hmp := volume_preserving_funUnique (Fin 1) ℝ
      let e := MeasurableEquiv.funUnique (Fin 1) ℝ
      have hsub :
          ∫⁻ x in posOrthant 1, f (∑ i, x i) * ∏ i, ENNReal.ofReal (x i ^ a i) =
            ∫⁻ s in Set.Ioi (0 : ℝ), f s * ENNReal.ofReal (s ^ a 0) := by
        rw [← lintegral_indicator (measurableSet_posOrthant 1),
          ← lintegral_indicator measurableSet_Ioi]
        have hcomp := hmp.lintegral_comp_emb e.measurableEmbedding
          (Set.indicator (Set.Ioi (0 : ℝ)) (fun s ↦ f s * ENNReal.ofReal (s ^ a 0)))
        rw [← hcomp]
        congr 1; ext x
        have hmem : x ∈ posOrthant 1 ↔ e x ∈ Set.Ioi (0 : ℝ) := by
          simp [posOrthant, e, Fin.forall_fin_one]
        by_cases hx : x ∈ posOrthant 1
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
          simp [e]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx)]
      rw [hsub]
      have hsum : ∑ i : Fin 1, (a i + 1) - 1 = a 0 := by simp
      have hprod : (∏ i : Fin 1, ((a i).factorial : ℝ)) = ((a 0).factorial : ℝ) := by simp
      have hne : ((a 0).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hsum, hprod, div_self hne, ENNReal.ofReal_one, one_mul]
    | succ k =>
      intro _ a f hf
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      let a' : Fin (k + 1) → ℕ := fun i ↦ a i.succ
      let B : ℕ := ∑ i : Fin (k + 1), (a' i + 1) - 1
      have hBpos : 1 ≤ ∑ i : Fin (k + 1), (a' i + 1) := by
        calc 1 ≤ a' 0 + 1 := by omega
          _ ≤ ∑ i : Fin (k + 1), (a' i + 1) :=
            Finset.single_le_sum (f := fun i : Fin (k + 1) ↦ a' i + 1)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (k + 1)))
      have hsum_eq : ∑ i : Fin (k + 2), (a i + 1) - 1 = a 0 + B + 1 := by
        rw [Fin.sum_univ_succ]
        change a 0 + 1 + ∑ i : Fin (k + 1), (a' i + 1) - 1 =
          a 0 + (∑ i : Fin (k + 1), (a' i + 1) - 1) + 1
        omega
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) 0
      have hmp : MeasurePreserving e volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) 0
      let F : ℝ × (Fin (k + 1) → ℝ) → ENNReal := fun p ↦
        Set.indicator (Set.Ioi (0 : ℝ)) (fun t ↦ ENNReal.ofReal (t ^ a 0)) p.1 *
        Set.indicator (posOrthant (k + 1))
          (fun y ↦ f (p.1 + ∑ i, y i) * ∏ i, ENNReal.ofReal (y i ^ a' i)) p.2
      have hF_meas : Measurable F := by
        have h1 : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) ↦
            Set.indicator (Set.Ioi (0 : ℝ)) (fun t ↦ ENNReal.ofReal (t ^ a 0)) p.1) :=
          ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const (a 0))).indicator
            measurableSet_Ioi).comp measurable_fst
        have hsum_m : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) ↦ p.1 + ∑ i, p.2 i) := by
          have hsum : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) ↦ ∑ i, p.2 i) :=
            Finset.measurable_sum Finset.univ fun i _ ↦
              ((measurable_pi_apply i).comp measurable_snd :
                Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) ↦ p.2 i))
          exact measurable_fst.add hsum
        have hprod_m : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) ↦
            ∏ i : Fin (k + 1), ENNReal.ofReal (p.2 i ^ a' i)) :=
          Finset.measurable_prod _ fun i _ ↦ ENNReal.measurable_ofReal.comp
            (((measurable_pi_apply i).comp measurable_snd).pow_const (a' i))
        have hset2 : MeasurableSet {p : ℝ × (Fin (k + 1) → ℝ) | p.2 ∈ posOrthant (k + 1)} :=
          (measurableSet_posOrthant (k + 1)).preimage measurable_snd
        have h2 : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) ↦
            Set.indicator (posOrthant (k + 1))
              (fun y ↦ f (p.1 + ∑ i, y i) * ∏ i, ENNReal.ofReal (y i ^ a' i)) p.2) := by
          have : (fun p : ℝ × (Fin (k + 1) → ℝ) ↦
              Set.indicator (posOrthant (k + 1))
                (fun y ↦ f (p.1 + ∑ i, y i) * ∏ i, ENNReal.ofReal (y i ^ a' i)) p.2) =
              Set.indicator {p | p.2 ∈ posOrthant (k + 1)}
                (fun p ↦ f (p.1 + ∑ i, p.2 i) * ∏ i, ENNReal.ofReal (p.2 i ^ a' i)) := by
            ext p; by_cases hp : p.2 ∈ posOrthant (k + 1) <;> simp [hp]
          rw [this]
          exact ((hf.comp hsum_m).mul hprod_m).indicator hset2
        exact h1.mul h2
      have hsplit :
          ∫⁻ x in posOrthant (k + 2), f (∑ i, x i) * ∏ i, ENNReal.ofReal (x i ^ a i) =
            ∫⁻ p, F p := by
        rw [← lintegral_indicator (measurableSet_posOrthant (k + 2)),
          ← hmp.lintegral_comp_emb e.measurableEmbedding F]
        congr 1; ext x
        have he : e x = (x 0, fun i ↦ x i.succ) := rfl
        have hmem : x ∈ posOrthant (k + 2) ↔ x 0 ∈ Set.Ioi (0 : ℝ) ∧
            (fun i ↦ x i.succ) ∈ posOrthant (k + 1) := by
          simp only [posOrthant, Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_succ]
        rw [he]
        by_cases hx : x ∈ posOrthant (k + 2)
        · obtain ⟨h0, h1⟩ := hmem.mp hx
          rw [Set.indicator_of_mem hx]
          dsimp only [F]
          rw [Set.indicator_of_mem h0, Set.indicator_of_mem h1,
            Fin.sum_univ_succ, Fin.prod_univ_succ]
          dsimp only [a']
          ring
        · rw [Set.indicator_of_notMem hx]
          dsimp only [F]
          by_cases h0 : x 0 ∈ Set.Ioi (0 : ℝ)
          · have h1 : (fun i ↦ x i.succ) ∉ posOrthant (k + 1) := fun h ↦ hx (hmem.mpr ⟨h0, h⟩)
            rw [Set.indicator_of_notMem h1, mul_zero]
          · rw [Set.indicator_of_notMem h0, zero_mul]
      rw [hsplit, Measure.volume_eq_prod, lintegral_prod F hF_meas.aemeasurable]
      have hstep :
          ∫⁻ t, ∫⁻ y, F (t, y) =
            ENNReal.ofReal ((∏ i, (a' i).factorial : ℝ) / (B.factorial : ℝ)) *
            ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ a 0) *
              ∫⁻ s' in Set.Ioi (0 : ℝ), f (t + s') * ENNReal.ofReal (s' ^ B) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator measurableSet_Ioi]
        congr 1; ext t
        by_cases ht : t ∈ Set.Ioi (0 : ℝ)
        · simp only [F, Set.indicator_of_mem ht]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_indicator (measurableSet_posOrthant (k + 1))]
          have hft : Measurable (fun s' : ℝ ↦ f (t + s')) :=
            hf.comp (measurable_const.add measurable_id)
          rw [ih hk1 a' hft]
          ring
        · simp only [F, Set.indicator_of_notMem ht, zero_mul, lintegral_zero]
      rw [hstep, lintegral_conv_step (a 0) B hf, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      rw [hsum_eq]
      congr 2
      have hprod : (∏ i : Fin (k + 2), ((a i).factorial : ℝ)) =
          ((a 0).factorial : ℝ) * ∏ i : Fin (k + 1), ((a' i).factorial : ℝ) :=
        Fin.prod_univ_succ (fun i : Fin (k + 2) ↦ ((a i).factorial : ℝ))
      rw [hprod]
      have hBne : (B.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)
      field_simp [hBne]

/- ### Module 3a: Permutation Counting and Worker Expectation Identities -/

end StableMarketCounterexample
