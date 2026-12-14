import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIElementary
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeISmallD

open scoped BigOperators Classical
open Finset Filter Topology MeasureTheory ArithmeticFunction

namespace FouvryIwaniec1997

noncomputable section

/-! ### Part 1: Additive Character, Parseval, and Gallagher Window-Multiplicity Large Sieve -/

/-- Continuity of a finite sum of continuous functions. -/
lemma continuous_finset_sum_aux {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Interval integrability of a finite sum of interval integrable functions. -/
lemma intervalIntegrable_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {s : Finset ι} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction_on with
  | empty => simpa using intervalIntegrable_const (c := (0 : E))
  | @insert x s hx ih =>
    have h1 : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert hx
    rw [h1]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Interval integral of a finite sum equals the finite sum of interval integrals. -/
lemma intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {s : Finset ι} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert hx
    rw [h1, Finset.sum_insert hx, intervalIntegral.integral_add
      (hf x (Finset.mem_insert_self x s))
      (intervalIntegrable_finset_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Additive character `e(x) = exp(2 π i x)`. -/
def e1 (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma e1_add (x y : ℝ) : e1 (x + y) = e1 x * e1 y := by
  unfold e1
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma e1_neg (x : ℝ) : e1 (-x) = starRingEnd ℂ (e1 x) := by
  unfold e1
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma e1_int (m : ℤ) : e1 (m : ℝ) = 1 := by
  unfold e1
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma e1_add_int (x : ℝ) (m : ℤ) : e1 (x + m) = e1 x := by
  rw [e1_add, e1_int, mul_one]

lemma norm_e1 (x : ℝ) : ‖e1 x‖ = 1 := by
  unfold e1
  exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_e1 : Continuous e1 := by
  unfold e1; fun_prop

lemma hasDerivAt_e1_mul (k : ℝ) (t : ℝ) :
    HasDerivAt (fun x => e1 (k * x)) (((2 * Real.pi * k : ℝ) : ℂ) * Complex.I * e1 (k * t)) t := by
  unfold e1
  have h1 : HasDerivAt (fun x : ℝ => (((2 * Real.pi * (k * x) : ℝ) : ℂ) * Complex.I))
      (((2 * Real.pi * k : ℝ) : ℂ) * Complex.I) t := by
    have hr : HasDerivAt (fun x : ℝ => 2 * Real.pi * (k * x)) (2 * Real.pi * k) t := by
      have := (hasDerivAt_id t).const_mul (2 * Real.pi * k)
      simpa [mul_assoc] using this
    exact (hr.ofReal_comp).mul_const Complex.I
  simpa [mul_comm] using h1.cexp

lemma integral_e1_int (m : ℤ) (a : ℝ) :
    ∫ t in a..(a + 1), e1 ((m : ℝ) * t) = if m = 0 then 1 else 0 := by
  have hrew : (∫ t in a..(a + 1), e1 ((m : ℝ) * t)) =
      ∫ t in a..(a + 1), Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold e1; congr 1; push_cast; ring
  rw [hrew]
  by_cases hm : m = 0
  · subst hm; simp
  · have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hc : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      rw [Complex.ofReal_ne_zero]
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmr
    rw [integral_exp_mul_complex hc]
    have hval : Complex.exp (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
      simpa [e1] using e1_int m
    have hexp : Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * ((a + 1 : ℝ) : ℂ)) =
        Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (a : ℂ)) := by
      have hcast : ((a + 1 : ℝ) : ℂ) = (a : ℂ) + 1 := by push_cast; ring
      rw [hcast, mul_add, Complex.exp_add, mul_one, hval, mul_one]
    rw [hexp, sub_self, zero_div, if_neg hm]

/-- Parseval identity for trigonometric polynomials on `[a, a + 1]`. -/
lemma parseval_trig (s : Finset ℕ) (c : ℕ → ℂ) (a : ℝ) :
    ∫ t in a..(a + 1), ‖∑ k ∈ s, c k * e1 ((k : ℝ) * t)‖ ^ 2 = ∑ k ∈ s, ‖c k‖ ^ 2 := by
  let S : ℝ → ℂ := fun t => ∑ k ∈ s, c k * e1 ((k : ℝ) * t)
  have hpoint : ∀ t : ℝ, ((‖S t‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ s, ∑ j ∈ s, (starRingEnd ℂ (c k) * c j) * e1 ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) := by
    intro t
    have hns : ((‖S t‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (S t) * S t := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rw [hns]
    simp only [S, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, ← e1_neg]
    have he : e1 (-((k : ℝ) * t)) * e1 ((j : ℝ) * t) = e1 ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) := by
      rw [← e1_add]; congr 1; push_cast; ring
    calc starRingEnd ℂ (c k) * e1 (-((k : ℝ) * t)) * (c j * e1 ((j : ℝ) * t))
        = (starRingEnd ℂ (c k) * c j) * (e1 (-((k : ℝ) * t)) * e1 ((j : ℝ) * t)) := by ring
      _ = _ := by rw [he]
  have hC : ((∫ t in a..(a + 1), ‖S t‖ ^ 2 : ℝ) : ℂ) = ((∑ k ∈ s, ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hcongr : ∫ t in a..(a + 1), ((‖S t‖ ^ 2 : ℝ) : ℂ) =
        ∫ t in a..(a + 1), ∑ k ∈ s, ∑ j ∈ s,
          (starRingEnd ℂ (c k) * c j) * e1 ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) :=
      intervalIntegral.integral_congr fun t _ => hpoint t
    rw [hcongr]
    have hint : ∀ k ∈ s, ∀ j ∈ s, IntervalIntegrable
        (fun t : ℝ => (starRingEnd ℂ (c k) * c j) * e1 ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t))
        volume a (a + 1) := by
      intro k _ j _
      exact (continuous_const.mul (continuous_e1.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral_finset_sum (fun k hk =>
      intervalIntegrable_finset_sum (fun j hj => hint k hk j hj))]
    have hinner : ∀ k ∈ s, (∫ t in a..(a + 1), ∑ j ∈ s,
          (starRingEnd ℂ (c k) * c j) * e1 ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t)) =
        ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
      intro k hk
      rw [intervalIntegral_finset_sum (fun j hj => hint k hk j hj)]
      have hterm : ∀ j ∈ s, (∫ t in a..(a + 1),
            (starRingEnd ℂ (c k) * c j) * e1 ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t)) =
          if j = k then ((‖c k‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro j _
        rw [intervalIntegral.integral_const_mul, integral_e1_int]
        by_cases hjk : j = k
        · subst hjk
          simp only [sub_self, ↓reduceIte, mul_one]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        · have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
          simp [hjk, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s k, if_pos hk]
    rw [Finset.sum_congr rfl hinner, Complex.ofReal_sum]
  exact Complex.ofReal_injective hC

/-- Gallagher's midpoint inequality for `C¹` complex functions:
`‖T x‖^2 ≤ (1 / δ) ∫_{x-δ/2}^{x+δ/2} ‖T t‖^2 dt + ∫_{x-δ/2}^{x+δ/2} ‖T t‖ * ‖T' t‖ dt`. -/
lemma gallagher_midpoint {T T' : ℝ → ℂ} (hderiv : ∀ t, HasDerivAt T (T' t) t)
    (hcont' : Continuous T') (x δ : ℝ) (hδ : 0 < δ) :
    ‖T x‖ ^ 2 ≤ (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), ‖T t‖ ^ 2) +
      ∫ t in (x - δ / 2)..(x + δ / 2), ‖T t‖ * ‖T' t‖ := by
  have hcontT : Continuous T := continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt
  let f : ℝ → ℝ := fun t => ‖T t‖ ^ 2
  let f' : ℝ → ℝ := fun t => 2 * ((T t).re * (T' t).re + (T t).im * (T' t).im)
  have hf_deriv : ∀ t, HasDerivAt f (f' t) t := by
    intro t
    have hre : HasDerivAt (fun u => (T u).re) (T' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t)
    have him : HasDerivAt (fun u => (T u).im) (T' t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t)
    have hsq : f = fun u => (T u).re ^ 2 + (T u).im ^ 2 := by
      ext u; dsimp only [f]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hsq]
    have h1 := (hre.pow 2).add (him.pow 2)
    convert h1 using 1; dsimp only [f']; ring
  have hf'_cont : Continuous f' := by
    dsimp only [f']; fun_prop
  have hf'_bd : ∀ t, |f' t| ≤ 2 * (‖T t‖ * ‖T' t‖) := by
    intro t
    have hcs : ((T t).re * (T' t).re + (T t).im * (T' t).im) ^ 2 ≤
        ((T t).re ^ 2 + (T t).im ^ 2) * ((T' t).re ^ 2 + (T' t).im ^ 2) := by
      have hid : ((T t).re ^ 2 + (T t).im ^ 2) * ((T' t).re ^ 2 + (T' t).im ^ 2) -
          ((T t).re * (T' t).re + (T t).im * (T' t).im) ^ 2 =
          ((T t).re * (T' t).im - (T t).im * (T' t).re) ^ 2 := by ring
      nlinarith [sq_nonneg ((T t).re * (T' t).im - (T t).im * (T' t).re)]
    have hns1 : (T t).re ^ 2 + (T t).im ^ 2 = ‖T t‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hns2 : (T' t).re ^ 2 + (T' t).im ^ 2 = ‖T' t‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [hns1, hns2] at hcs
    have habs : |(T t).re * (T' t).re + (T t).im * (T' t).im| ≤ ‖T t‖ * ‖T' t‖ := by
      rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow]
      exact hcs
    dsimp only [f']
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  -- For any t ∈ [x - δ/2, x + δ/2]:
  -- f x = f t + ∫ u in t..x, f' u
  -- Average over t ∈ [x - δ/2, x + δ/2]:
  -- Left half t ∈ [x - δ/2, x]: f x - f t ≤ ∫_{x-δ/2}^x |f' u| du (weighted by (u - (x-δ/2))/δ ≤ 1/2!)
  -- Right half t ∈ [x, x + δ/2]: f x - f t ≤ ∫_x^{x+δ/2} |f' u| du!
  have hpt : ∀ t ∈ Set.Icc (x - δ / 2) (x + δ / 2),
      f x ≤ f t + (if t ≤ x then ∫ u in (x - δ / 2)..x, |f' u| else ∫ u in x..(x + δ / 2), |f' u|) := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hf_deriv u)
      (hf'_cont.intervalIntegrable t x)
    have hdiff : f x - f t = ∫ u in t..x, f' u := hftc.symm
    by_cases htx : t ≤ x
    · rw [if_pos htx]
      have h1 : ∫ u in t..x, f' u ≤ ∫ u in t..x, |f' u| :=
        intervalIntegral.integral_mono_on htx (hf'_cont.intervalIntegrable _ _)
          (hf'_cont.abs.intervalIntegrable _ _) fun u _ => le_abs_self _
      have h2 : ∫ u in t..x, |f' u| ≤ ∫ u in (x - δ / 2)..x, |f' u| := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := x - δ / 2) (b := t) (c := x)
          (hf'_cont.abs.intervalIntegrable _ _) (hf'_cont.abs.intervalIntegrable _ _)
        have hnn : 0 ≤ ∫ u in (x - δ / 2)..t, |f' u| :=
          intervalIntegral.integral_nonneg ht.1 fun _ _ => abs_nonneg _
        linarith
      linarith
    · push Not at htx
      rw [if_neg (not_le.2 htx)]
      have hrev : ∫ u in t..x, f' u = -(∫ u in x..t, f' u) := intervalIntegral.integral_symm x t
      have h1 : -(∫ u in x..t, f' u) ≤ ∫ u in x..t, |f' u| := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_mono_on htx.le (hf'_cont.neg.intervalIntegrable _ _)
          (hf'_cont.abs.intervalIntegrable _ _) fun u _ => neg_le_abs _
      have h2 : ∫ u in x..t, |f' u| ≤ ∫ u in x..(x + δ / 2), |f' u| := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := x) (b := t) (c := x + δ / 2)
          (hf'_cont.abs.intervalIntegrable _ _) (hf'_cont.abs.intervalIntegrable _ _)
        have hnn : 0 ≤ ∫ u in t..(x + δ / 2), |f' u| :=
          intervalIntegral.integral_nonneg ht.2 fun _ _ => abs_nonneg _
        linarith
      linarith
  -- Integrate hpt over [x - δ/2, x] and [x, x + δ/2] separately and add!
  have hf_cont : Continuous f := hcontT.norm.pow 2
  have hleft : (δ / 2) * f x ≤ (∫ t in (x - δ / 2)..x, f t) + (δ / 2) * (∫ u in (x - δ / 2)..x, |f' u|) := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (a := x - δ / 2) (b := x)
      (f := fun _ => f x) (g := fun t => f t + ∫ u in (x - δ / 2)..x, |f' u|) (by linarith : x - δ / 2 ≤ x)
      intervalIntegrable_const ((hf_cont.intervalIntegrable _ _).add intervalIntegrable_const)
      (fun t ht => by
        have h := hpt t ⟨ht.1, by linarith [ht.2]⟩
        rwa [if_pos ht.2] at h)
    rw [intervalIntegral.integral_add (hf_cont.intervalIntegrable _ _) intervalIntegrable_const] at h1
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hright : (δ / 2) * f x ≤ (∫ t in x..(x + δ / 2), f t) + (δ / 2) * (∫ u in x..(x + δ / 2), |f' u|) := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (a := x) (b := x + δ / 2)
      (f := fun _ => f x) (g := fun t => f t + ∫ u in x..(x + δ / 2), |f' u|) (by linarith : x ≤ x + δ / 2)
      intervalIntegrable_const ((hf_cont.intervalIntegrable _ _).add intervalIntegrable_const)
      (fun t ht => by
        by_cases htx : t = x
        · rw [htx]
          have hnn : 0 ≤ ∫ u in x..(x + δ / 2), |f' u| :=
            intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _
          linarith
        · have h := hpt t ⟨by linarith [ht.1], ht.2⟩
          have hnot : ¬ t ≤ x := by
            have : x < t := lt_of_le_of_ne ht.1 (Ne.symm htx)
            linarith
          rwa [if_neg hnot] at h)
    rw [intervalIntegral.integral_add (hf_cont.intervalIntegrable _ _) intervalIntegrable_const] at h1
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hadd_f : (∫ t in (x - δ / 2)..x, f t) + ∫ t in x..(x + δ / 2), f t =
      ∫ t in (x - δ / 2)..(x + δ / 2), f t :=
    intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := x - δ / 2) (b := x) (c := x + δ / 2)
      ((hcontT.norm.pow 2).intervalIntegrable _ _) ((hcontT.norm.pow 2).intervalIntegrable _ _)
  have hadd_f' := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := x - δ / 2) (b := x) (c := x + δ / 2)
    (hf'_cont.abs.intervalIntegrable _ _) (hf'_cont.abs.intervalIntegrable _ _)
  have hcomb : δ * f x ≤ (∫ t in (x - δ / 2)..(x + δ / 2), f t) +
      (δ / 2) * (∫ u in (x - δ / 2)..(x + δ / 2), |f' u|) := by
    rw [← hadd_f, ← hadd_f', mul_add]
    linarith [hleft, hright]
  have hbd_int : ∫ u in (x - δ / 2)..(x + δ / 2), |f' u| ≤
      2 * ∫ u in (x - δ / 2)..(x + δ / 2), ‖T u‖ * ‖T' u‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) (hf'_cont.abs.intervalIntegrable _ _)
      ((continuous_const.mul (hcontT.norm.mul hcont'.norm)).intervalIntegrable _ _) fun u _ => hf'_bd u
  have hmul : δ * f x ≤ (∫ t in (x - δ / 2)..(x + δ / 2), f t) +
      δ * ∫ u in (x - δ / 2)..(x + δ / 2), ‖T u‖ * ‖T' u‖ := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hmul hδ.le
  rw [mul_div_cancel_left₀ _ hδ.ne', add_div, mul_div_cancel_left₀ _ hδ.ne'] at hdiv
  simpa [f, div_eq_inv_mul] using hdiv

/-- Period-1 integral of a 1-periodic continuous function is shift-invariant. -/
lemma integral_periodic_shift {f : ℝ → ℝ} (hcont : Continuous f) (hper : ∀ t, f (t + 1) = f t) (a : ℝ) :
    ∫ t in a..(a + 1), f t = ∫ t in (0 : ℝ)..1, f t := by
  have hper' : Function.Periodic f 1 := hper
  simpa using hper'.intervalIntegral_add_eq a 0

/-- Window-multiplicity Large Sieve: if every point `t ∈ [0, 1]` lies in at most `M` mod-1 windows
`[θ i - δ/2, θ i + δ/2]` (`0 < δ ≤ 1/2`), then for any trigonometric polynomial of degree `L`,
`∑_{i ∈ I} ‖P (θ i)‖^2 ≤ M * (1 / δ + 2 π L) * ∑_{k ∈ [1, L]} ‖c k‖^2`. -/
lemma large_sieve_window_mult {ι : Type*} (I : Finset ι) (θ : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hδhalf : δ ≤ 1 / 2) (M : ℕ)
    (hmult : ∀ t : ℝ, (I.filter (fun i => ∃ m : ℤ, |t - (θ i + (m : ℝ))| ≤ δ / 2)).card ≤ M)
    (L : ℕ) (c : ℕ → ℂ) :
    ∑ i ∈ I, ‖∑ k ∈ Finset.Icc 1 L, c k * e1 ((k : ℝ) * θ i)‖ ^ 2 ≤
      (M : ℝ) * (1 / δ + 2 * Real.pi * (L : ℝ)) * ∑ k ∈ Finset.Icc 1 L, ‖c k‖ ^ 2 := by
  let P : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 1 L, c k * e1 ((k : ℝ) * t)
  let P' : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 1 L,
    (c k * (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I)) * e1 ((k : ℝ) * t)
  have hderiv : ∀ t, HasDerivAt P (P' t) t := by
    intro t
    have h1 := HasDerivAt.fun_sum (u := Finset.Icc 1 L) fun k _ =>
      (hasDerivAt_e1_mul (k : ℝ) t).const_mul (c k)
    convert h1 using 1
    dsimp only [P']
    refine Finset.sum_congr rfl fun k _ => by ring
  have hcontP : Continuous P := continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt
  have hcontP' : Continuous P' := by
    dsimp only [P']
    exact continuous_finset_sum_aux _ _ fun k _ => continuous_const.mul (continuous_e1.comp (continuous_const.mul continuous_id))
  have hperP : ∀ t, P (t + 1) = P t := by
    intro t; dsimp only [P]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; rw [mul_add, mul_one, e1_add]
    have : e1 (k : ℝ) = 1 := by simpa using e1_int (k : ℤ)
    rw [this, mul_one]
  have hperP' : ∀ t, P' (t + 1) = P' t := by
    intro t; dsimp only [P']
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; rw [mul_add, mul_one, e1_add]
    have : e1 (k : ℝ) = 1 := by simpa using e1_int (k : ℤ)
    rw [this, mul_one]
  -- Helper: for any nonnegative continuous 1-periodic g, ∑_{i ∈ I} ∫_{θ i - δ/2}^{θ i + δ/2} g ≤ M * ∫_0^1 g
  have hwin_sum : ∀ g : ℝ → ℝ, Continuous g → (∀ t, 0 ≤ g t) → (∀ t, g (t + 1) = g t) →
      ∑ i ∈ I, (∫ t in (θ i - δ / 2)..(θ i + δ / 2), g t) ≤ (M : ℝ) * ∫ t in (0 : ℝ)..1, g t := by
    intro g hcg hgnn hgper
    -- Rewrite each integral over [θ i - δ/2, θ i + δ/2] as ∫_0^1 indicator_{∃ m, |t - (θ i + m)| ≤ δ/2} * g t
    let ind (i : ι) (t : ℝ) : ℝ := if ∃ m : ℤ, |t - (θ i + (m : ℝ))| ≤ δ / 2 then 1 else 0
    have hind_int : ∀ i : ι, ∫ t in (θ i - δ / 2)..(θ i + δ / 2), g t ≤
        ∫ t in (0 : ℝ)..1, ind i t * g t := by
      intro i
      -- Shift by integer k = ⌊θ i - δ/2⌋ so [a, a + δ] ⊆ [0, 2]; split at 1 if a + δ > 1
      let k : ℤ := ⌊θ i - δ / 2⌋
      let a : ℝ := (θ i - δ / 2) - (k : ℝ)
      have ha0 : 0 ≤ a := sub_nonneg.2 (Int.floor_le _)
      have ha1 : a < 1 := by
        dsimp only [a, k]; linarith [Int.lt_floor_add_one (θ i - δ / 2)]
      have hshift : ∫ t in (θ i - δ / 2)..(θ i + δ / 2), g t = ∫ t in a..(a + δ), g t := by
        have hper_k : ∀ t : ℝ, g (t + (k : ℝ)) = g t := by
          intro t; simpa using Function.Periodic.int_mul hgper k t
        have hcomp := intervalIntegral.integral_comp_add_right g (k : ℝ) (a := a) (b := a + δ)
        have heq1 : a + (k : ℝ) = θ i - δ / 2 := by dsimp only [a]; ring
        have heq2 : a + δ + (k : ℝ) = θ i + δ / 2 := by dsimp only [a]; ring
        rw [heq1, heq2] at hcomp
        rw [← hcomp]
        exact intervalIntegral.integral_congr fun t _ => hper_k t
      rw [hshift]
      have hmeas_ind : Measurable (fun t : ℝ => ind i t) := by
        have hset : {t : ℝ | ∃ m : ℤ, |t - (θ i + (m : ℝ))| ≤ δ / 2} =
            ⋃ m : ℤ, Set.Icc (θ i + (m : ℝ) - δ / 2) (θ i + (m : ℝ) + δ / 2) := by
          ext t; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_Icc, abs_le]
          constructor <;> rintro ⟨m, h1, h2⟩ <;> exact ⟨m, by linarith, by linarith⟩
        have hms : MeasurableSet {t : ℝ | ∃ m : ℤ, |t - (θ i + (m : ℝ))| ≤ δ / 2} := by
          rw [hset]; exact MeasurableSet.iUnion fun m => measurableSet_Icc
        exact measurable_const.ite hms measurable_const
      have hint_ind : IntervalIntegrable (fun t => ind i t * g t) volume 0 1 := by
        refine IntervalIntegrable.mono_fun (hcg.intervalIntegrable 0 1)
          (hmeas_ind.aestronglyMeasurable.mul hcg.aestronglyMeasurable) ?_
        filter_upwards with t
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgnn t)]
        have hi_le : |ind i t| ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
        nlinarith [hgnn t]
      by_cases hwrap : a + δ ≤ 1
      · -- Entire interval [a, a + δ] ⊆ [0, 1]
        have h1 : ∫ t in a..(a + δ), g t = ∫ t in a..(a + δ), ind i t * g t := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le (by linarith)] at ht
          have hmem : ∃ m : ℤ, |t - (θ i + (m : ℝ))| ≤ δ / 2 := by
            refine ⟨-k, ?_⟩
            rw [abs_le]; dsimp only [a] at ht ha1; push_cast; constructor <;> linarith [ht.1, ht.2, ha1]
          simp [ind, hmem]
        rw [h1]
        have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := a) (c := a + δ)
          (hint_ind.mono_set (Set.uIcc_subset_uIcc (by simp) (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha0, ha1.le⟩)))
          (hint_ind.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha0, ha1.le⟩)
            (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨by linarith, hwrap⟩)))
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := a + δ) (c := 1)
          (hint_ind.mono_set (Set.uIcc_subset_uIcc (by simp) (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨by linarith, hwrap⟩)))
          (hint_ind.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨by linarith, hwrap⟩) (by simp)))
        have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..a, ind i t * g t :=
          intervalIntegral.integral_nonneg ha0 fun t _ => mul_nonneg (by dsimp only [ind]; split_ifs <;> norm_num) (hgnn t)
        have hnn2 : 0 ≤ ∫ t in (a + δ)..1, ind i t * g t :=
          intervalIntegral.integral_nonneg hwrap fun t _ => mul_nonneg (by dsimp only [ind]; split_ifs <;> norm_num) (hgnn t)
        linarith
      · -- Splits as [a, 1] and [1, a + δ] → shifted to [0, a + δ - 1], disjoint since δ ≤ 1/2 < 1!
        push Not at hwrap
        have hmid_le : a + δ - 1 ≤ a := by linarith
        have hsplit_g := intervalIntegral.integral_add_adjacent_intervals (a := a) (b := 1) (c := a + δ)
          (μ := volume) (hcg.intervalIntegrable _ _) (hcg.intervalIntegrable _ _)
        have hpart2 : ∫ t in (1 : ℝ)..(a + δ), g t = ∫ t in (0 : ℝ)..(a + δ - 1), g t := by
          have hcomp := intervalIntegral.integral_comp_add_right g (1 : ℝ) (a := 0) (b := a + δ - 1)
          simp only [zero_add, sub_add_cancel] at hcomp
          rw [← hcomp]
          exact intervalIntegral.integral_congr fun t _ => hgper t
        have heq_right : ∫ t in a..1, g t = ∫ t in a..1, ind i t * g t := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le ha1.le] at ht
          have hmem : ∃ m : ℤ, |t - (θ i + (m : ℝ))| ≤ δ / 2 := by
            refine ⟨-k, ?_⟩
            rw [abs_le]; dsimp only [a] at ht hwrap; push_cast; constructor <;> linarith [ht.1, ht.2]
          simp [ind, hmem]
        have heq_left : ∫ t in (0 : ℝ)..(a + δ - 1), g t = ∫ t in (0 : ℝ)..(a + δ - 1), ind i t * g t := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ a + δ - 1)] at ht
          have hmem : ∃ m : ℤ, |t - (θ i + (m : ℝ))| ≤ δ / 2 := by
            refine ⟨-(k + 1), ?_⟩
            rw [abs_le]; dsimp only [a] at ht ha1; push_cast; constructor <;> linarith [ht.1, ht.2, ha1]
          simp [ind, hmem]
        have hs1 := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := a + δ - 1) (c := a)
          (hint_ind.mono_set (Set.uIcc_subset_uIcc (by simp) (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨by linarith, by linarith⟩)))
          (hint_ind.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨by linarith, by linarith⟩)
            (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha0, ha1.le⟩)))
        have hs2 := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := a) (c := 1)
          (hint_ind.mono_set (Set.uIcc_subset_uIcc (by simp) (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha0, ha1.le⟩)))
          (hint_ind.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha0, ha1.le⟩) (by simp)))
        have hnn_mid : 0 ≤ ∫ t in (a + δ - 1)..a, ind i t * g t :=
          intervalIntegral.integral_nonneg hmid_le fun t _ => mul_nonneg (by dsimp only [ind]; split_ifs <;> norm_num) (hgnn t)
        linarith
    have hsum1 : ∑ i ∈ I, ∫ t in (θ i - δ / 2)..(θ i + δ / 2), g t ≤
        ∑ i ∈ I, ∫ t in (0 : ℝ)..1, ind i t * g t := Finset.sum_le_sum fun i _ => hind_int i
    have hint_each : ∀ i ∈ I, IntervalIntegrable (fun t => ind i t * g t) volume 0 1 := by
      intro i _
      have hset : {t : ℝ | ∃ m : ℤ, |t - (θ i + (m : ℝ))| ≤ δ / 2} =
          ⋃ m : ℤ, Set.Icc (θ i + (m : ℝ) - δ / 2) (θ i + (m : ℝ) + δ / 2) := by
        ext t; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_Icc, abs_le]
        constructor <;> rintro ⟨m, h1, h2⟩ <;> exact ⟨m, by linarith, by linarith⟩
      have hmeas : Measurable (fun t : ℝ => ind i t) :=
        measurable_const.ite (by rw [hset]; exact MeasurableSet.iUnion fun m => measurableSet_Icc) measurable_const
      refine IntervalIntegrable.mono_fun (hcg.intervalIntegrable 0 1)
        (hmeas.aestronglyMeasurable.mul hcg.aestronglyMeasurable) ?_
      filter_upwards with t
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgnn t)]
      have hi_le : |ind i t| ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
      nlinarith [hgnn t]
    rw [← intervalIntegral_finset_sum hint_each] at hsum1
    have hpt_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∑ i ∈ I, ind i t * g t) ≤ (M : ℝ) * g t := by
      intro t _
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hgnn t)
      have hcard : ∑ i ∈ I, ind i t = ((I.filter (fun i => ∃ m : ℤ, |t - (θ i + (m : ℝ))| ≤ δ / 2)).card : ℝ) := by
        simp [ind, Finset.sum_ite]
      rw [hcard]
      exact_mod_cast hmult t
    have hbound : ∫ t in (0 : ℝ)..1, (∑ i ∈ I, ind i t * g t) ≤ ∫ t in (0 : ℝ)..1, (M : ℝ) * g t :=
      intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegrable_finset_sum hint_each)
        ((continuous_const.mul hcg).intervalIntegrable 0 1) hpt_le
    rw [intervalIntegral.integral_const_mul] at hbound
    exact hsum1.trans hbound
  -- Apply Gallagher midpoint to each θ i, sum, and use Parseval + Young's inequality
  have hstep : ∀ i ∈ I, ‖P (θ i)‖ ^ 2 ≤ (1 / δ) * (∫ t in (θ i - δ / 2)..(θ i + δ / 2), ‖P t‖ ^ 2) +
      ∫ t in (θ i - δ / 2)..(θ i + δ / 2), ‖P t‖ * ‖P' t‖ :=
    fun i _ => gallagher_midpoint hderiv hcontP' (θ i) δ hδ
  have hsum_gal : ∑ i ∈ I, ‖P (θ i)‖ ^ 2 ≤
      (1 / δ) * (∑ i ∈ I, ∫ t in (θ i - δ / 2)..(θ i + δ / 2), ‖P t‖ ^ 2) +
      ∑ i ∈ I, ∫ t in (θ i - δ / 2)..(θ i + δ / 2), ‖P t‖ * ‖P' t‖ := by
    calc ∑ i ∈ I, ‖P (θ i)‖ ^ 2
        ≤ ∑ i ∈ I, ((1 / δ) * (∫ t in (θ i - δ / 2)..(θ i + δ / 2), ‖P t‖ ^ 2) +
            ∫ t in (θ i - δ / 2)..(θ i + δ / 2), ‖P t‖ * ‖P' t‖) := Finset.sum_le_sum hstep
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hw1 := hwin_sum (fun t => ‖P t‖ ^ 2) (hcontP.norm.pow 2) (fun _ => sq_nonneg _)
    (fun t => by rw [hperP t])
  have hw2 := hwin_sum (fun t => ‖P t‖ * ‖P' t‖) (hcontP.norm.mul hcontP'.norm)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun t => by rw [hperP t, hperP' t])
  have hpar1 : ∫ t in (0 : ℝ)..1, ‖P t‖ ^ 2 = ∑ k ∈ Finset.Icc 1 L, ‖c k‖ ^ 2 := by
    simpa [P] using parseval_trig (Finset.Icc 1 L) c 0
  have hpar2 : ∫ t in (0 : ℝ)..1, ‖P' t‖ ^ 2 ≤
      (2 * Real.pi * (L : ℝ)) ^ 2 * ∑ k ∈ Finset.Icc 1 L, ‖c k‖ ^ 2 := by
    have hp := parseval_trig (Finset.Icc 1 L)
      (fun k => c k * (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I)) 0
    simp only [zero_add] at hp
    change ∫ t in (0 : ℝ)..1, ‖P' t‖ ^ 2 ≤ _
    rw [hp, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkL : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hk).2
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (k : ℝ)), mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hkL (by positivity)) 2
  -- AM-GM: ‖P t‖ * ‖P' t‖ ≤ (π L) ‖P t‖^2 + (1 / (4 π L)) ‖P' t‖^2 (handle L = 0 trivially!)
  have hcs_int : ∫ t in (0 : ℝ)..1, ‖P t‖ * ‖P' t‖ ≤
      (2 * Real.pi * (L : ℝ)) * ∑ k ∈ Finset.Icc 1 L, ‖c k‖ ^ 2 := by
    by_cases hL0 : L = 0
    · subst hL0
      have hP0 : ∀ t, P t = 0 := fun t => by simp [P]
      simp [hP0]
    · have hα : 0 < 2 * Real.pi * (L : ℝ) := by
        have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hL0)
        positivity
      have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖P t‖ * ‖P' t‖ ≤ (2 * Real.pi * (L : ℝ)) / 2 * ‖P t‖ ^ 2 + (1 / (2 * (2 * Real.pi * (L : ℝ)))) * ‖P' t‖ ^ 2 := by
        intro t _
        have hsq : 0 ≤ ((2 * Real.pi * (L : ℝ)) * ‖P t‖ - ‖P' t‖) ^ 2 := sq_nonneg _
        have hdiv := div_nonneg hsq (by positivity : 0 ≤ 2 * (2 * Real.pi * (L : ℝ)))
        have hexp : ((2 * Real.pi * (L : ℝ)) * ‖P t‖ - ‖P' t‖) ^ 2 / (2 * (2 * Real.pi * (L : ℝ))) =
            (2 * Real.pi * (L : ℝ)) / 2 * ‖P t‖ ^ 2 + (1 / (2 * (2 * Real.pi * (L : ℝ)))) * ‖P' t‖ ^ 2 -
            ‖P t‖ * ‖P' t‖ := by
          field_simp [hα.ne']; ring
        linarith
      have hint1 : IntervalIntegrable (fun t => (2 * Real.pi * (L : ℝ)) / 2 * ‖P t‖ ^ 2) volume 0 1 :=
        (continuous_const.mul (hcontP.norm.pow 2)).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable (fun t => (1 / (2 * (2 * Real.pi * (L : ℝ)))) * ‖P' t‖ ^ 2) volume 0 1 :=
        (continuous_const.mul (hcontP'.norm.pow 2)).intervalIntegrable 0 1
      have hint_lhs : IntervalIntegrable (fun t => ‖P t‖ * ‖P' t‖) volume 0 1 :=
        (hcontP.norm.mul hcontP'.norm).intervalIntegrable 0 1
      have hm := intervalIntegral.integral_mono_on (by norm_num) hint_lhs (hint1.add hint2) hpt
      rw [intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
      have hpar1' : ∫ t in (0 : ℝ)..1, ‖P t‖ ^ 2 = ∑ k ∈ Finset.Icc 1 L, ‖c k‖ ^ 2 := by
        simpa using hpar1
      rw [hpar1'] at hm
      have hterm2 := mul_le_mul_of_nonneg_left hpar2 (by positivity : (0 : ℝ) ≤ 1 / (2 * (2 * Real.pi * (L : ℝ))))
      have hsimpl : (2 * Real.pi * (L : ℝ)) / 2 * (∑ k ∈ Finset.Icc 1 L, ‖c k‖ ^ 2) +
          1 / (2 * (2 * Real.pi * (L : ℝ))) * ((2 * Real.pi * (L : ℝ)) ^ 2 * ∑ k ∈ Finset.Icc 1 L, ‖c k‖ ^ 2) =
          (2 * Real.pi * (L : ℝ)) * ∑ k ∈ Finset.Icc 1 L, ‖c k‖ ^ 2 := by
        field_simp [hα.ne']; ring
      linarith
  have h1 : (1 / δ) * (∑ i ∈ I, ∫ t in (θ i - δ / 2)..(θ i + δ / 2), ‖P t‖ ^ 2) ≤
      (1 / δ) * ((M : ℝ) * ∑ k ∈ Finset.Icc 1 L, ‖c k‖ ^ 2) := by
    rw [← hpar1]; exact mul_le_mul_of_nonneg_left hw1 (by positivity)
  have h2 : ∑ i ∈ I, ∫ t in (θ i - δ / 2)..(θ i + δ / 2), ‖P t‖ * ‖P' t‖ ≤
      (M : ℝ) * ((2 * Real.pi * (L : ℝ)) * ∑ k ∈ Finset.Icc 1 L, ‖c k‖ ^ 2) :=
    hw2.trans (mul_le_mul_of_nonneg_left hcs_int (by positivity))
  linarith

/-! ### Part 2: Dirichlet Approximation and Root-Fraction Window Multiplicity -/

/-- Dirichlet's approximation theorem: for any `θ : ℝ` and `Q ≥ 1`, there exist `1 ≤ q ≤ Q`
and `a : ℤ` such that `|q * θ - a| ≤ 1 / Q`. -/
lemma dirichlet_approx (θ : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ a : ℤ, |(q : ℝ) * θ - (a : ℝ)| ≤ 1 / (Q : ℝ) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  -- Map k ∈ {0, ..., Q} to bucket ⌊Q * fract (k * θ)⌋₊ ∈ {0, ..., Q - 1}
  let f : ℕ → ℕ := fun k => ⌊(Q : ℝ) * Int.fract ((k : ℝ) * θ)⌋₊
  have hmaps : ∀ k ∈ Finset.range (Q + 1), f k ∈ Finset.range Q := by
    intro k _
    refine Finset.mem_range.2 ?_
    have hlt : (Q : ℝ) * Int.fract ((k : ℝ) * θ) < (Q : ℝ) := by
      have h1 : Int.fract ((k : ℝ) * θ) < 1 := Int.fract_lt_one _
      nlinarith
    exact (Nat.floor_lt (mul_nonneg hQpos.le (Int.fract_nonneg _))).2 hlt
  have hcard : (Finset.range Q).card < (Finset.range (Q + 1)).card := by simp
  obtain ⟨k1, hk1, k2, hk2, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hk1' : k1 ≤ Q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk1)
  have hk2' : k2 ≤ Q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk2)
  have hdiff_lt : |Int.fract ((k1 : ℝ) * θ) - Int.fract ((k2 : ℝ) * θ)| ≤ 1 / (Q : ℝ) := by
    have h1lo : (f k1 : ℝ) ≤ (Q : ℝ) * Int.fract ((k1 : ℝ) * θ) :=
      Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg _))
    have h1hi : (Q : ℝ) * Int.fract ((k1 : ℝ) * θ) < (f k1 : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2lo : (f k2 : ℝ) ≤ (Q : ℝ) * Int.fract ((k2 : ℝ) * θ) :=
      Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg _))
    have h2hi : (Q : ℝ) * Int.fract ((k2 : ℝ) * θ) < (f k2 : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hfeq] at h1lo h1hi
    have habs : |(Q : ℝ) * (Int.fract ((k1 : ℝ) * θ) - Int.fract ((k2 : ℝ) * θ))| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hQpos] at habs
    rw [le_div_iff₀ hQpos]
    linarith
  by_cases hlt : k1 < k2
  · refine ⟨k2 - k1, by omega, by omega, ⌊(k2 : ℝ) * θ⌋ - ⌊(k1 : ℝ) * θ⌋, ?_⟩
    have hsub : ((k2 - k1 : ℕ) : ℝ) * θ - ((⌊(k2 : ℝ) * θ⌋ - ⌊(k1 : ℝ) * θ⌋ : ℤ) : ℝ) =
        Int.fract ((k2 : ℝ) * θ) - Int.fract ((k1 : ℝ) * θ) := by
      rw [Nat.cast_sub hlt.le, Int.cast_sub]
      simp only [Int.fract]; ring
    rw [hsub, abs_sub_comm]
    exact hdiff_lt
  · have hgt : k2 < k1 := by omega
    refine ⟨k1 - k2, by omega, by omega, ⌊(k1 : ℝ) * θ⌋ - ⌊(k2 : ℝ) * θ⌋, ?_⟩
    have hsub : ((k1 - k2 : ℕ) : ℝ) * θ - ((⌊(k1 : ℝ) * θ⌋ - ⌊(k2 : ℝ) * θ⌋ : ℤ) : ℝ) =
        Int.fract ((k1 : ℝ) * θ) - Int.fract ((k2 : ℝ) * θ) := by
      rw [Nat.cast_sub hgt.le, Int.cast_sub]
      simp only [Int.fract]; ring
    rw [hsub]
    exact hdiff_lt

/-- Window multiplicity bound for the root fractions `θ(d, r) = -h * (r * (d+1)/2) / d`:
for `d ∈ (D0, 2*D0]` good, `r^2 + 1 ≡ 0 (mod d)`, `1 ≤ |h| ≤ H1`, and window width `δ = 1 / (2 * √X)`,
every mod-1 interval of width `δ` contains at most `C * (D0 / X^{1/4} + 1) * X^{1/100}` pairs `(d, r)`. -/
lemma root_fraction_window_mult :
    ∃ C : ℝ, 0 < C ∧ ∀ (X D0 : ℕ) (h : ℤ), 16 ≤ X → 1 ≤ D0 → D0 ≤ X →
      1 ≤ h.natAbs → h.natAbs ≤ X →
      let I := ((Finset.Ioc D0 (2 * D0)).filter IsGoodModulus).sigma
        (fun d => (Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0))
      let θ : (Σ _d : ℕ, ℕ) → ℝ := fun p =>
        -((h : ℝ) * ((p.2 * ((p.1 + 1) / 2) : ℕ) : ℝ)) / (p.1 : ℝ)
      let δ : ℝ := 1 / (2 * Real.sqrt (X : ℝ))
      ∀ t : ℝ, ((I.filter (fun p => ∃ m : ℤ, |t - (θ p + (m : ℝ))| ≤ δ / 2)).card : ℝ) ≤
        C * ((D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) + 1) * (X : ℝ) ^ (1 / 100 : ℝ) := by
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow (ε := 1 / 800) (by norm_num)
  refine ⟨1000 * Cd ^ 2 + 1000, by positivity, fun X D0 h hX hD0 hD0X hh1 hhX => ?_⟩
  dsimp only
  set I := ((Finset.Ioc D0 (2 * D0)).filter IsGoodModulus).sigma
    (fun d => (Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0))
  set θ : (Σ _d : ℕ, ℕ) → ℝ := fun p =>
    -((h : ℝ) * ((p.2 * ((p.1 + 1) / 2) : ℕ) : ℝ)) / (p.1 : ℝ)
  set δ : ℝ := 1 / (2 * Real.sqrt (X : ℝ))
  intro t
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  let Q : ℕ := max 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hQ1 : 1 ≤ Q := le_max_left _ _
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  obtain ⟨q, hq1, hqQ, a, ha⟩ := dirichlet_approx (2 * t) Q hQ1
  -- Set M := ⌊10 * D0 / Q⌋₊ + 1; show every (d, r) in the window maps to some s ∈ [-M, M] with d ∣ (s^2 + (q*h)^2)
  let M : ℕ := ⌊10 * (D0 : ℝ) / (Q : ℝ)⌋₊ + 1
  let W := I.filter (fun p => ∃ m : ℤ, |t - (θ p + (m : ℝ))| ≤ δ / 2)
  -- For any (d, r) ∈ W, find s : ℤ with |s| ≤ M and d ∣ (s.natAbs^2 + (q * h.natAbs)^2)
  have hmap : ∀ p ∈ W, ∃ s ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      p.1 ∣ s.natAbs ^ 2 + (q * h.natAbs) ^ 2 := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpI, m, hm⟩
    rcases Finset.mem_sigma.1 hpI with ⟨hd_mem, hr_mem⟩
    rcases Finset.mem_filter.1 hd_mem with ⟨hd_Ioc, hd_good⟩
    rcases Finset.mem_Ioc.1 hd_Ioc with ⟨hd_gt, hd_le⟩
    rcases Finset.mem_filter.1 hr_mem with ⟨hr_lt, hr_sq⟩
    have hd_pos : 0 < p.1 := by omega
    have hdR : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hd_pos
    have hd_odd : p.1 % 2 = 1 := isGoodModulus_odd hd_good
    -- Notice 2 * ((p.1 + 1) / 2) = p.1 + 1, so 2 * θ p = -h * r / d - h * r
    have h2inv : 2 * ((p.1 + 1) / 2) = p.1 + 1 := by omega
    have h2θ : 2 * θ p = -((h : ℝ) * (p.2 : ℝ)) / (p.1 : ℝ) - (h : ℝ) * (p.2 : ℝ) := by
      dsimp only [θ]
      have hcast : ((p.2 * ((p.1 + 1) / 2) : ℕ) : ℝ) * 2 = (p.2 : ℝ) * ((p.1 : ℝ) + 1) := by
        have : p.2 * ((p.1 + 1) / 2) * 2 = p.2 * (p.1 + 1) := by nlinarith [h2inv]
        exact_mod_cast this
      field_simp [hdR.ne']
      linear_combination -((h : ℝ) * hcast)
    let b : ℤ := 2 * m - h * (p.2 : ℤ)
    have h2close : |2 * t - (-((h : ℝ) * (p.2 : ℝ)) / (p.1 : ℝ) + (b : ℝ))| ≤ δ := by
      have heq : 2 * t - (-((h : ℝ) * (p.2 : ℝ)) / (p.1 : ℝ) + (b : ℝ)) =
          2 * (t - (θ p + (m : ℝ))) := by
        dsimp only [b]; push_cast; linarith [h2θ]
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    -- Multiply by q * d and subtract a * d:
    -- s := q * (-h * r) + (q * b - a) * d
    let s : ℤ := -(q : ℤ) * h * (p.2 : ℤ) + ((q : ℤ) * b - a) * (p.1 : ℤ)
    have hs_real : (s : ℝ) = (p.1 : ℝ) * ((q : ℝ) * (-((h : ℝ) * (p.2 : ℝ)) / (p.1 : ℝ) + (b : ℝ) - 2 * t) +
        ((q : ℝ) * (2 * t) - (a : ℝ))) := by
      dsimp only [s]; field_simp [hdR.ne']; push_cast; ring
    have hs_abs : |(s : ℝ)| ≤ (M : ℝ) := by
      rw [hs_real, abs_mul, abs_of_pos hdR]
      have htri : |(q : ℝ) * (-((h : ℝ) * (p.2 : ℝ)) / (p.1 : ℝ) + (b : ℝ) - 2 * t) +
            ((q : ℝ) * (2 * t) - (a : ℝ))| ≤
          (q : ℝ) * δ + 1 / (Q : ℝ) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ha)
        rw [abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
        exact mul_le_mul_of_nonneg_left h2close (by positivity)
      have hqδ : (q : ℝ) * δ ≤ 1 / (Q : ℝ) := by
        -- q ≤ Q ≤ X^{1/4} + 1? Wait: Q = max 1 ⌊X^{1/4}⌋₊ ≤ X^{1/4}, so Q^2 ≤ √X, hence q * (1/(2√X)) ≤ Q / (2 Q^2) ≤ 1/Q!
        have hQ_le : (Q : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
          dsimp only [Q]
          rw [Nat.cast_max, Nat.cast_one]
          have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
          have h2 : (⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
          exact max_le h1 h2
        have hQsq : (Q : ℝ) ^ 2 ≤ Real.sqrt (X : ℝ) := by
          have := pow_le_pow_left₀ hQpos.le hQ_le 2
          have hr : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (X : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
          linarith
        have hqR : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
        dsimp only [δ]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) hQpos]
        nlinarith [hQsq, hqR]
      have hd_le2 : (p.1 : ℝ) ≤ 2 * (D0 : ℝ) := by exact_mod_cast hd_le
      have hbd : (p.1 : ℝ) * ((q : ℝ) * δ + 1 / (Q : ℝ)) ≤ 10 * (D0 : ℝ) / (Q : ℝ) := by
        have hsumQ : (q : ℝ) * δ + 1 / (Q : ℝ) ≤ 2 / (Q : ℝ) := by
          rw [show (2 : ℝ) / (Q : ℝ) = 1 / (Q : ℝ) + 1 / (Q : ℝ) by ring]; linarith [hqδ]
        calc (p.1 : ℝ) * ((q : ℝ) * δ + 1 / (Q : ℝ))
            ≤ (2 * (D0 : ℝ)) * (2 / (Q : ℝ)) :=
              mul_le_mul hd_le2 hsumQ (by positivity) (by positivity)
          _ = 4 * ((D0 : ℝ) / (Q : ℝ)) := by ring
          _ ≤ 10 * ((D0 : ℝ) / (Q : ℝ)) := by
              have : 0 ≤ (D0 : ℝ) / (Q : ℝ) := by positivity
              linarith
          _ = 10 * (D0 : ℝ) / (Q : ℝ) := by ring
      have hMge : 10 * (D0 : ℝ) / (Q : ℝ) ≤ (M : ℝ) := by
        dsimp only [M]; push_cast; exact (Nat.lt_floor_add_one _).le
      exact (mul_le_mul_of_nonneg_left htri hdR.le).trans (hbd.trans hMge)
    refine ⟨s, Finset.mem_Icc.2 ?_, ?_⟩
    · have habsZ : |s| ≤ (M : ℤ) := by exact_mod_cast hs_abs
      exact abs_le.1 habsZ
    · -- Show d ∣ s.natAbs^2 + (q * h.natAbs)^2 via ℤ divisibility!
      have hdvdZ : (p.1 : ℤ) ∣ s ^ 2 + ((q : ℤ) * h) ^ 2 := by
        have hmod : s ^ 2 + ((q : ℤ) * h) ^ 2 =
            ((q : ℤ) * h) ^ 2 * ((p.2 : ℤ) ^ 2 + 1) +
            (p.1 : ℤ) * ((((q : ℤ) * b - a) ^ 2) * (p.1 : ℤ) - 2 * (q : ℤ) * h * (p.2 : ℤ) * ((q : ℤ) * b - a)) := by
          dsimp only [s]; ring
        rw [hmod]
        have hr_dvd : (p.1 : ℤ) ∣ (p.2 : ℤ) ^ 2 + 1 := by
          exact_mod_cast Nat.dvd_of_mod_eq_zero hr_sq
        exact dvd_add (dvd_mul_of_dvd_right hr_dvd _) (dvd_mul_right _ _)
      have hcast : ((s.natAbs ^ 2 + (q * h.natAbs) ^ 2 : ℕ) : ℤ) = s ^ 2 + ((q : ℤ) * h) ^ 2 := by
        push_cast
        rw [sq_abs, mul_pow, sq_abs, ← mul_pow]
      exact Int.natCast_dvd_natCast.1 (hcast ▸ hdvdZ)
  -- Now bound W.card by ∑_{s ∈ [-M, M]} ∑_{d ∣ n(s)} rhoSqNegOne d ≤ (2M + 1) * (Cd * X^{1/200})^2!
  let F (s : ℤ) : Finset (Σ _d : ℕ, ℕ) :=
    ((Nat.divisors (s.natAbs ^ 2 + (q * h.natAbs) ^ 2)).filter IsGoodModulus).sigma
      (fun d => (Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0))
  have hW_sub : W ⊆ (Finset.Icc (-(M : ℤ)) (M : ℤ)).biUnion F := by
    intro p hp
    obtain ⟨s, hs, hdvd⟩ := hmap p hp
    refine Finset.mem_biUnion.2 ⟨s, hs, ?_⟩
    rcases Finset.mem_sigma.1 (Finset.mem_filter.1 hp).1 with ⟨hd_mem, hr_mem⟩
    have hd_good : IsGoodModulus p.1 := (Finset.mem_filter.1 hd_mem).2
    have hnpos : 0 < s.natAbs ^ 2 + (q * h.natAbs) ^ 2 := by
      have : 1 ≤ q * h.natAbs := Nat.mul_pos hq1 hh1
      nlinarith
    exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hdvd, by omega⟩, hd_good⟩, hr_mem⟩
  have hF_card : ∀ s ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ((F s).card : ℝ) ≤ (4 * Cd ^ 2) * (X : ℝ) ^ (1 / 100 : ℝ) := by
    intro s hs
    have hs_abs : s.natAbs ≤ M := by
      have habs : |s| ≤ (M : ℤ) := abs_le.2 (Finset.mem_Icc.1 hs)
      exact Int.ofNat_le.1 (by simpa [Int.natCast_natAbs] using habs)
    -- Bound n(s) = s.natAbs^2 + (q * h.natAbs)^2 ≤ 200 * X^4!
    have hM_le : M ≤ 12 * X := by
      have h1 : 10 * (D0 : ℝ) / (Q : ℝ) ≤ 10 * (X : ℝ) := by
        have hD : (D0 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hD0X
        have hQ : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
        calc 10 * (D0 : ℝ) / (Q : ℝ) ≤ 10 * (D0 : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hQ
          _ = 10 * (D0 : ℝ) := div_one _
          _ ≤ 10 * (X : ℝ) := by linarith
      have hfl : ⌊10 * (D0 : ℝ) / (Q : ℝ)⌋₊ ≤ 10 * X := Nat.floor_le_of_le (by exact_mod_cast h1)
      dsimp only [M]; omega
    have hq_le_X : q ≤ X := by
      have hQ_le : (Q : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
        dsimp only [Q]
        rw [Nat.cast_max, Nat.cast_one]
        exact max_le (Real.one_le_rpow hX1 (by norm_num)) (Nat.floor_le (by positivity))
      have hX14_le : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hX1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      have : (q : ℝ) ≤ (X : ℝ) := (by exact_mod_cast hqQ : (q : ℝ) ≤ (Q : ℝ)).trans (hQ_le.trans hX14_le)
      exact_mod_cast this
    set n := s.natAbs ^ 2 + (q * h.natAbs) ^ 2
    have hn_pos : 1 ≤ n := by
      have h1 : 1 ≤ q * h.natAbs := Nat.mul_pos hq1 hh1
      have h2 : 1 ≤ (q * h.natAbs) ^ 2 := by nlinarith
      dsimp only [n]; omega
    have hn_le : (n : ℝ) ≤ 200 * (X : ℝ) ^ 4 := by
      have h1 : s.natAbs ^ 2 ≤ (12 * X) ^ 2 := Nat.pow_le_pow_left (hs_abs.trans hM_le) 2
      have h2 : (q * h.natAbs) ^ 2 ≤ (X * X) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul hq_le_X hhX) 2
      have hn_nat : n ≤ 144 * X ^ 2 + X ^ 4 := by dsimp only [n]; nlinarith
      have hX2_le : (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 4 := by nlinarith [sq_nonneg ((X : ℝ) - 1)]
      have hnR : (n : ℝ) ≤ 144 * (X : ℝ) ^ 2 + (X : ℝ) ^ 4 := by exact_mod_cast hn_nat
      linarith
    have hdiv_n : ((Nat.divisors n).card : ℝ) ≤ Cd * (200 * (X : ℝ) ^ 4) ^ (1 / 800 : ℝ) :=
      (hdiv n hn_pos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn_le (by norm_num)) hCd.le)
    have h200 : (200 : ℝ) ^ (1 / 800 : ℝ) ≤ 2 := by
      have h1 : (200 : ℝ) ≤ (2 : ℝ) ^ (800 : ℕ) :=
        calc (200 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (800 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
      have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 800)
      rw [← Real.rpow_natCast (2 : ℝ) 800, ← Real.rpow_mul (by norm_num)] at h2
      norm_num at h2
      exact h2
    have hpow_n : (200 * (X : ℝ) ^ 4) ^ (1 / 800 : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 200 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (X : ℝ) 4,
        ← Real.rpow_mul hXpos.le]
      have hexp : ((4 : ℕ) : ℝ) * (1 / 800 : ℝ) = 1 / 200 := by norm_num
      rw [hexp]
      exact mul_le_mul_of_nonneg_right h200 (by positivity)
    have hF_le : (F s).card ≤ (Nat.divisors n).card * (Nat.divisors n).card := by
      rw [Finset.card_sigma]
      calc ∑ d ∈ (Nat.divisors n).filter IsGoodModulus, rhoSqNegOne d
          ≤ ∑ _d ∈ (Nat.divisors n).filter IsGoodModulus, (Nat.divisors n).card := by
            refine Finset.sum_le_sum fun d hd => ?_
            rcases Finset.mem_filter.1 hd with ⟨hdn, hdg⟩
            have hd_dvd : d ∣ n := (Nat.mem_divisors.1 hdn).1
            have hsub_d : Nat.divisors d ⊆ Nat.divisors n := Nat.divisors_subset_of_dvd (by omega) hd_dvd
            have hrho_d : rhoSqNegOne d ≤ (Nat.divisors d).card := by
              rw [rhoSqNegOne_eq_two_pow hdg, Nat.card_divisors (by have := hdg.1; omega)]
              have h2le : 2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by simp
              rw [h2le]
              refine Finset.prod_le_prod' fun p hp => ?_
              have hpos : 1 ≤ d.factorization p :=
                ((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization (by have := hdg.1; omega)).1
                  (Nat.dvd_of_mem_primeFactors hp)
              omega
            exact hrho_d.trans (Finset.card_le_card hsub_d)
        _ ≤ (Nat.divisors n).card * (Nat.divisors n).card := by
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    have hdiv_bd : ((Nat.divisors n).card : ℝ) ≤ 2 * Cd * (X : ℝ) ^ (1 / 200 : ℝ) := by
      calc ((Nat.divisors n).card : ℝ) ≤ Cd * (2 * (X : ℝ) ^ (1 / 200 : ℝ)) :=
            hdiv_n.trans (mul_le_mul_of_nonneg_left hpow_n hCd.le)
        _ = 2 * Cd * (X : ℝ) ^ (1 / 200 : ℝ) := by ring
    have hsq_rpow : (X : ℝ) ^ (1 / 200 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ) = (X : ℝ) ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    calc ((F s).card : ℝ) ≤ ((Nat.divisors n).card : ℝ) * ((Nat.divisors n).card : ℝ) := by
          exact_mod_cast hF_le
      _ ≤ (2 * Cd * (X : ℝ) ^ (1 / 200 : ℝ)) * (2 * Cd * (X : ℝ) ^ (1 / 200 : ℝ)) :=
          mul_le_mul hdiv_bd hdiv_bd (by positivity) (by positivity)
      _ = (4 * Cd ^ 2) * ((X : ℝ) ^ (1 / 200 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ)) := by ring
      _ = (4 * Cd ^ 2) * (X : ℝ) ^ (1 / 100 : ℝ) := by rw [hsq_rpow]
  -- Sum over s ∈ [-M, M]: (2*M + 1) ≤ 40 * (D0 / X^{1/4} + 1)!
  have hQ_ge : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) ≤ (Q : ℝ) := by
    have hX14 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      have h16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      have h2 := Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h16_4 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
          ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hfl : (X : ℝ) ^ (1 / 4 : ℝ) - 1 ≤ (⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 4 : ℝ))]
    have hleQ : (⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast le_max_right 1 _
    linarith
  have h2M : ((2 * M + 1 : ℕ) : ℝ) ≤ 50 * ((D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) + 1) := by
    have hM_le : (M : ℝ) ≤ 10 * (D0 : ℝ) / (Q : ℝ) + 1 := by
      dsimp only [M]; push_cast; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 10 * (D0 : ℝ) / (Q : ℝ))]
    have hdivQ : 10 * (D0 : ℝ) / (Q : ℝ) ≤ 20 * ((D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ)) := by
      calc 10 * (D0 : ℝ) / (Q : ℝ) ≤ 10 * (D0 : ℝ) / ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hQ_ge
        _ = 20 * ((D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ)) := by ring
    push_cast; linarith
  have hW_card : (W.card : ℝ) ≤ ∑ s ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((F s).card : ℝ) := by
    have h1 : W.card ≤ ((Finset.Icc (-(M : ℤ)) (M : ℤ)).biUnion F).card := Finset.card_le_card hW_sub
    have h2 : ((Finset.Icc (-(M : ℤ)) (M : ℤ)).biUnion F).card ≤
        ∑ s ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (F s).card := Finset.card_biUnion_le
    exact_mod_cast h1.trans h2
  have hIcc_card : ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) = ((2 * M + 1 : ℕ) : ℝ) := by
    have hc : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
      rw [Int.card_Icc]; omega
    exact_mod_cast hc
  calc (W.card : ℝ)
      ≤ ∑ s ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((4 * Cd ^ 2) * (X : ℝ) ^ (1 / 100 : ℝ)) :=
        hW_card.trans (Finset.sum_le_sum hF_card)
    _ = ((2 * M + 1 : ℕ) : ℝ) * ((4 * Cd ^ 2) * (X : ℝ) ^ (1 / 100 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hIcc_card]
    _ ≤ (50 * ((D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) + 1)) * ((4 * Cd ^ 2) * (X : ℝ) ^ (1 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_right h2M (by positivity)
    _ = (200 * Cd ^ 2) * ((D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) + 1) * (X : ℝ) ^ (1 / 100 : ℝ) := by ring
    _ ≤ (1000 * Cd ^ 2 + 1000) * ((D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) + 1) * (X : ℝ) ^ (1 / 100 : ℝ) := by
        have hnn : 0 ≤ ((D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) + 1) * (X : ℝ) ^ (1 / 100 : ℝ) := by positivity
        nlinarith [sq_nonneg Cd, hnn]

end

end FouvryIwaniec1997
