import Mathlib

namespace Shanks7

noncomputable section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Classical

/-! ### Part 1: 1D one-sided Gallagher-Sobolev L2 inequality -/

/-- Elementary Cauchy-Schwarz for continuous real functions on a compact interval. -/
private lemma sq_intervalIntegral_le {a b : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, (g t) ^ 2 := by
  let c : ℝ := (∫ t in a..b, g t) / (b - a)
  have hba : 0 < b - a := sub_pos.2 hab
  have hnn : 0 ≤ ∫ t in a..b, (g t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
  have hexp : ∫ t in a..b, (g t - c) ^ 2 =
      (∫ t in a..b, (g t) ^ 2) - 2 * c * (∫ t in a..b, g t) + c ^ 2 * (b - a) := by
    have h1 : ∀ t, (g t - c) ^ 2 = (g t) ^ 2 - 2 * c * g t + c ^ 2 := fun _ => by ring
    simp_rw [h1]
    have hi1 : IntervalIntegrable (fun t => (g t) ^ 2) volume a b := (hg.pow 2).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun t => 2 * c * g t) volume a b :=
      (continuous_const.mul hg).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun _ => c ^ 2) volume a b :=
      continuous_const.intervalIntegrable a b
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)]
  rw [hexp] at hnn
  have halg : (∫ t in a..b, (g t) ^ 2) - 2 * c * (∫ t in a..b, g t) + c ^ 2 * (b - a) =
      (∫ t in a..b, (g t) ^ 2) - (∫ t in a..b, g t) ^ 2 / (b - a) := by
    dsimp only [c]; field_simp [hba.ne']; ring
  rw [halg] at hnn
  have hdiv : (∫ t in a..b, g t) ^ 2 / (b - a) ≤ ∫ t in a..b, (g t) ^ 2 := by linarith
  have hmul := (div_le_iff₀ hba).1 hdiv
  linarith

/-- One-sided 1D Gallagher-Sobolev L2 inequality on [x0, x0 + h]:
    ‖f(x0)‖^2 ≤ (2 / h) ∫_{x0}^{x0+h} ‖f‖^2 + 2 h ∫_{x0}^{x0+h} ‖f'‖^2. -/
private lemma sobolev_1d_right_sq {f f' : ℝ → ℂ} (hf : Continuous f) (hf' : Continuous f')
    (hderiv : ∀ t, HasDerivAt f (f' t) t) (x0 : ℝ) {h : ℝ} (hh : 0 < h) :
    ‖f x0‖ ^ 2 ≤
      (2 / h) * (∫ u in x0..(x0 + h), ‖f u‖ ^ 2) +
      2 * h * (∫ t in x0..(x0 + h), ‖f' t‖ ^ 2) := by
  let b := x0 + h
  have hab : x0 < b := by dsimp only [b]; linarith
  have hba : b - x0 = h := by dsimp only [b]; ring
  have hpt : ∀ u ∈ Set.Icc x0 b, ‖f x0‖ ≤ ‖f u‖ + ∫ t in x0..b, ‖f' t‖ := by
    intro u hu
    have hftc : ∫ t in x0..u, f' t = f u - f x0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        (hf'.intervalIntegrable x0 u)
    have hnorm_sub : ‖f x0‖ ≤ ‖f u‖ + ‖∫ t in x0..u, f' t‖ := by
      calc ‖f x0‖ = ‖f u - (f u - f x0)‖ := by ring_nf
        _ ≤ ‖f u‖ + ‖f u - f x0‖ := norm_sub_le _ _
        _ = ‖f u‖ + ‖∫ t in x0..u, f' t‖ := by rw [hftc]
    have hseg : ‖∫ t in x0..u, f' t‖ ≤ ∫ t in x0..b, ‖f' t‖ := by
      calc ‖∫ t in x0..u, f' t‖
          ≤ ∫ t in x0..u, ‖f' t‖ := intervalIntegral.norm_integral_le_integral_norm hu.1
        _ ≤ ∫ t in x0..b, ‖f' t‖ :=
            intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
              (ae_of_all _ fun _ => norm_nonneg _) (hf'.norm.intervalIntegrable x0 b)
    linarith
  have hint_le : h * ‖f x0‖ ≤ (∫ u in x0..b, ‖f u‖) + h * (∫ t in x0..b, ‖f' t‖) := by
    have h1 : ∫ _u in x0..b, ‖f x0‖ ≤ ∫ u in x0..b, (‖f u‖ + ∫ t in x0..b, ‖f' t‖) :=
      intervalIntegral.integral_mono_on hab.le (continuous_const.intervalIntegrable x0 b)
        ((hf.norm.add continuous_const).intervalIntegrable x0 b) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, hba,
      intervalIntegral.integral_add (hf.norm.intervalIntegrable x0 b)
        (continuous_const.intervalIntegrable x0 b),
      intervalIntegral.integral_const, smul_eq_mul, hba] at h1
    exact h1
  have hlin : ‖f x0‖ ≤ (1 / h) * (∫ u in x0..b, ‖f u‖) + ∫ t in x0..b, ‖f' t‖ := by
    have hdiv := (le_div_iff₀' hh).2 hint_le
    calc ‖f x0‖ ≤ ((∫ u in x0..b, ‖f u‖) + h * ∫ t in x0..b, ‖f' t‖) / h := hdiv
      _ = (1 / h) * (∫ u in x0..b, ‖f u‖) + ∫ t in x0..b, ‖f' t‖ := by field_simp [hh.ne']
  have hcs1 : (∫ u in x0..b, ‖f u‖) ^ 2 ≤ h * ∫ u in x0..b, ‖f u‖ ^ 2 := by
    simpa [hba] using sq_intervalIntegral_le hab hf.norm
  have hcs2 : (∫ t in x0..b, ‖f' t‖) ^ 2 ≤ h * ∫ t in x0..b, ‖f' t‖ ^ 2 := by
    simpa [hba] using sq_intervalIntegral_le hab hf'.norm
  have hsq : ‖f x0‖ ^ 2 ≤
      2 * ((1 / h) * (∫ u in x0..b, ‖f u‖)) ^ 2 + 2 * (∫ t in x0..b, ‖f' t‖) ^ 2 := by
    have h2 : ((1 / h) * (∫ u in x0..b, ‖f u‖) + ∫ t in x0..b, ‖f' t‖) ^ 2 ≤
        2 * ((1 / h) * (∫ u in x0..b, ‖f u‖)) ^ 2 + 2 * (∫ t in x0..b, ‖f' t‖) ^ 2 := by
      nlinarith [sq_nonneg ((1 / h) * (∫ u in x0..b, ‖f u‖) - ∫ t in x0..b, ‖f' t‖)]
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hlin 2) h2
  have hterm1 : 2 * ((1 / h) * (∫ u in x0..b, ‖f u‖)) ^ 2 ≤
      (2 / h) * ∫ u in x0..b, ‖f u‖ ^ 2 := by
    have hrew : 2 * ((1 / h) * (∫ u in x0..b, ‖f u‖)) ^ 2 =
        (2 / h ^ 2) * (∫ u in x0..b, ‖f u‖) ^ 2 := by ring
    rw [hrew]
    calc (2 / h ^ 2) * (∫ u in x0..b, ‖f u‖) ^ 2
        ≤ (2 / h ^ 2) * (h * ∫ u in x0..b, ‖f u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs1 (by positivity)
      _ = (2 / h) * ∫ u in x0..b, ‖f u‖ ^ 2 := by field_simp [hh.ne']
  have hterm2 : 2 * (∫ t in x0..b, ‖f' t‖) ^ 2 ≤ 2 * h * ∫ t in x0..b, ‖f' t‖ ^ 2 := by
    linarith
  linarith

/-! ### Part 2: 3D trigonometric polynomials, continuity, derivatives, periodicity -/

/-- 3D trigonometric polynomial on Z^3. -/
def tp3 (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) (x y z : ℝ) : ℂ :=
  ∑ n ∈ s, c n * Complex.exp (2 * Real.pi * Complex.I * (((n 0 : ℝ) * x + (n 1 : ℝ) * y + (n 2 : ℝ) * z : ℝ) : ℂ))

/-- Explicit constant for the 3D additive large sieve. -/
def addLSConst : ℝ := 5000000

lemma addLSConst_pos : 0 < addLSConst := by
  unfold addLSConst
  norm_num

/-- Coefficient multiplier for differentiating tp3 with respect to coordinate i. -/
private def dC (i : Fin 3) (c : (Fin 3 → ℤ) → ℂ) : (Fin 3 → ℤ) → ℂ :=
  fun n => (2 * Real.pi * Complex.I * (n i : ℂ)) * c n

private lemma continuous_sum_finset {α β M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset β) (f : β → α → M)
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous (fun a => ∑ b ∈ s, f b a) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert b t hbt ih =>
    have hrew : (fun a => ∑ x ∈ insert b t, f x a) = fun a => f b a + ∑ x ∈ t, f x a := by
      ext a; exact Finset.sum_insert hbt
    rw [hrew]
    exact (hf b (mem_insert_self b t)).add (ih fun x hx => hf x (mem_insert_of_mem hx))

private lemma tp3_continuous_of {α : Type*} [TopologicalSpace α]
    (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ)
    {fx fy fz : α → ℝ} (hfx : Continuous fx) (hfy : Continuous fy) (hfz : Continuous fz) :
    Continuous (fun a => tp3 s c (fx a) (fy a) (fz a)) := by
  unfold tp3
  refine continuous_sum_finset s _ fun n _ => continuous_const.mul ?_
  refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
  exact ((continuous_const.mul hfx).add (continuous_const.mul hfy)).add (continuous_const.mul hfz)

private lemma tp3_continuous (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) :
    Continuous (fun p : ℝ × ℝ × ℝ => tp3 s c p.1 p.2.1 p.2.2) :=
  tp3_continuous_of s c continuous_fst (continuous_fst.comp continuous_snd)
    (continuous_snd.comp continuous_snd)

private lemma tp3_periodic (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ)
    (x y z : ℝ) (m0 m1 m2 : ℤ) :
    tp3 s c (x + (m0 : ℝ)) (y + (m1 : ℝ)) (z + (m2 : ℝ)) = tp3 s c x y z := by
  unfold tp3
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  have harg :
      2 * (Real.pi : ℂ) * Complex.I *
        (((n 0 : ℝ) * (x + (m0 : ℝ)) + (n 1 : ℝ) * (y + (m1 : ℝ)) + (n 2 : ℝ) * (z + (m2 : ℝ)) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I *
        (((n 0 : ℝ) * x + (n 1 : ℝ) * y + (n 2 : ℝ) * z : ℝ) : ℂ) +
      ((n 0 * m0 + n 1 * m1 + n 2 * m2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma tp3_hasDerivAt_x (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) (x y z : ℝ) :
    HasDerivAt (fun t => tp3 s c t y z) (tp3 s (dC 0 c) x y z) x := by
  unfold tp3 dC
  have h := HasDerivAt.fun_sum (u := s) fun n _ => by
    have h1 : HasDerivAt (fun t : ℝ => (n 0 : ℝ) * t + (n 1 : ℝ) * y + (n 2 : ℝ) * z) (n 0 : ℝ) x := by
      simpa using ((((hasDerivAt_id x).const_mul (n 0 : ℝ)).add_const ((n 1 : ℝ) * y)).add_const ((n 2 : ℝ) * z))
    have hlin : HasDerivAt (fun t : ℝ => (((n 0 : ℝ) * t + (n 1 : ℝ) * y + (n 2 : ℝ) * z : ℝ) : ℂ))
        ((n 0 : ℂ)) x := by
      convert h1.ofReal_comp using 1
    have hmul : HasDerivAt
        (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (((n 0 : ℝ) * t + (n 1 : ℝ) * y + (n 2 : ℝ) * z : ℝ) : ℂ))
        (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) x :=
      hlin.const_mul (2 * (Real.pi : ℂ) * Complex.I)
    exact hmul.cexp.const_mul (c n)
  convert h using 1
  refine Finset.sum_congr rfl fun n _ => by ring

private lemma tp3_hasDerivAt_y (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) (x y z : ℝ) :
    HasDerivAt (fun t => tp3 s c x t z) (tp3 s (dC 1 c) x y z) y := by
  unfold tp3 dC
  have h := HasDerivAt.fun_sum (u := s) fun n _ => by
    have h1 : HasDerivAt (fun t : ℝ => (n 0 : ℝ) * x + (n 1 : ℝ) * t + (n 2 : ℝ) * z) (n 1 : ℝ) y := by
      simpa using ((((hasDerivAt_id y).const_mul (n 1 : ℝ)).const_add ((n 0 : ℝ) * x)).add_const ((n 2 : ℝ) * z))
    have hlin : HasDerivAt (fun t : ℝ => (((n 0 : ℝ) * x + (n 1 : ℝ) * t + (n 2 : ℝ) * z : ℝ) : ℂ))
        ((n 1 : ℂ)) y := by
      convert h1.ofReal_comp using 1
    have hmul : HasDerivAt
        (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (((n 0 : ℝ) * x + (n 1 : ℝ) * t + (n 2 : ℝ) * z : ℝ) : ℂ))
        (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) y :=
      hlin.const_mul (2 * (Real.pi : ℂ) * Complex.I)
    exact hmul.cexp.const_mul (c n)
  convert h using 1
  refine Finset.sum_congr rfl fun n _ => by ring

private lemma tp3_hasDerivAt_z (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) (x y z : ℝ) :
    HasDerivAt (fun t => tp3 s c x y t) (tp3 s (dC 2 c) x y z) z := by
  unfold tp3 dC
  have h := HasDerivAt.fun_sum (u := s) fun n _ => by
    have h1 : HasDerivAt (fun t : ℝ => (n 0 : ℝ) * x + (n 1 : ℝ) * y + (n 2 : ℝ) * t) (n 2 : ℝ) z := by
      simpa using (((hasDerivAt_id z).const_mul (n 2 : ℝ)).const_add ((n 0 : ℝ) * x + (n 1 : ℝ) * y))
    have hlin : HasDerivAt (fun t : ℝ => (((n 0 : ℝ) * x + (n 1 : ℝ) * y + (n 2 : ℝ) * t : ℝ) : ℂ))
        ((n 2 : ℂ)) z := by
      convert h1.ofReal_comp using 1
    have hmul : HasDerivAt
        (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (((n 0 : ℝ) * x + (n 1 : ℝ) * y + (n 2 : ℝ) * t : ℝ) : ℂ))
        (2 * (Real.pi : ℂ) * Complex.I * (n 2 : ℂ)) z :=
      hlin.const_mul (2 * (Real.pi : ℂ) * Complex.I)
    exact hmul.cexp.const_mul (c n)
  convert h using 1
  refine Finset.sum_congr rfl fun n _ => by ring

/-! ### Part 3: Exact 3D Parseval identity on [0, 2]^3 -/

private lemma integral_exp_two_pi_I_int_two (k : ℤ) :
    ∫ t in (0 : ℝ)..2, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then 2 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    let α : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hα : α ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hk
    have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ => α⁻¹ * Complex.exp (α * (u : ℂ)))
        (Complex.exp (α * (t : ℂ))) t := by
      intro t
      have h1 : HasDerivAt (fun u : ℝ => α * (u : ℂ)) α t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
      have h2 := h1.cexp.const_mul α⁻¹
      have hsimp : α⁻¹ * (Complex.exp (α * (t : ℂ)) * α) = Complex.exp (α * (t : ℂ)) := by
        field_simp [hα]
      rwa [hsimp] at h2
    have hcont : Continuous (fun t : ℝ => Complex.exp (α * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont.intervalIntegrable 0 2)]
    have h2 : Complex.exp (α * ((2 : ℝ) : ℂ)) = 1 := by
      have : α * ((2 : ℝ) : ℂ) = ((2 * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [α]; push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have h0 : Complex.exp (α * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [h2, h0, sub_self]

private lemma intervalIntegrable_sum_finset {β : Type*} (s : Finset β) (f : β → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun τ => ∑ i ∈ s, f i τ) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hxt ih =>
    have hrew : (fun τ => ∑ i ∈ insert x t, f i τ) = fun τ => f x τ + ∑ i ∈ t, f i τ := by
      ext τ; exact Finset.sum_insert hxt
    rw [hrew]
    exact (hf x (mem_insert_self x t)).add (ih (fun i hi => hf i (mem_insert_of_mem hi)))

private lemma intervalIntegral_sum_finset {β : Type*} (s : Finset β) (f : β → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ τ in a..b, ∑ i ∈ s, f i τ = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hxt ih =>
    have hrew : (fun τ => ∑ i ∈ insert x t, f i τ) = fun τ => f x τ + ∑ i ∈ t, f i τ := by
      ext τ; exact Finset.sum_insert hxt
    rw [hrew, Finset.sum_insert hxt, intervalIntegral.integral_add
      (hf x (mem_insert_self x t))
      (intervalIntegrable_sum_finset t f a b (fun i hi => hf i (mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hf i (mem_insert_of_mem hi))]

/-- Exact 3D Parseval identity for tp3 over [0, 2]^3. -/
private lemma parseval_3d_tp3 (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) :
    ∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..2, ∫ z in (0 : ℝ)..2, ‖tp3 s c x y z‖ ^ 2 =
      8 * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  suffices hc : ((∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..2, ∫ z in (0 : ℝ)..2, ‖tp3 s c x y z‖ ^ 2 : ℝ) : ℂ) =
      ((8 * ∑ n ∈ s, ‖c n‖ ^ 2 : ℝ) : ℂ) by exact_mod_cast hc
  rw [← intervalIntegral.integral_ofReal]
  have hofReal_y : ∀ x : ℝ,
      ((∫ y in (0 : ℝ)..2, ∫ z in (0 : ℝ)..2, ‖tp3 s c x y z‖ ^ 2 : ℝ) : ℂ) =
      ∫ y in (0 : ℝ)..2, ∫ z in (0 : ℝ)..2, ((‖tp3 s c x y z‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun y _ => ?_
    exact (intervalIntegral.integral_ofReal).symm
  simp_rw [hofReal_y]
  have hexp : ∀ x y z : ℝ, ((‖tp3 s c x y z‖ ^ 2 : ℝ) : ℂ) =
      ∑ n1 ∈ s, ∑ n2 ∈ s,
        c n1 * starRingEnd ℂ (c n2) *
          Complex.exp (2 * Real.pi * Complex.I * ((n1 0 - n2 0 : ℤ) : ℂ) * (x : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((n1 1 - n2 1 : ℤ) : ℂ) * (y : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((n1 2 - n2 2 : ℤ) : ℂ) * (z : ℂ)) := by
    intro x y z
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold tp3
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n2 _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ
        (2 * (Real.pi : ℂ) * Complex.I * (((n2 0 : ℝ) * x + (n2 1 : ℝ) * y + (n2 2 : ℝ) * z : ℝ) : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I * (((n2 0 : ℝ) * x + (n2 1 : ℝ) * y + (n2 2 : ℝ) * z : ℝ) : ℂ)) := by
      rw [map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hconj]
    have hexp_mul :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((n1 0 : ℝ) * x + (n1 1 : ℝ) * y + (n1 2 : ℝ) * z : ℝ) : ℂ)) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (((n2 0 : ℝ) * x + (n2 1 : ℝ) * y + (n2 2 : ℝ) * z : ℝ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * ((n1 0 - n2 0 : ℤ) : ℂ) * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n1 1 - n2 1 : ℤ) : ℂ) * (y : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n1 2 - n2 2 : ℤ) : ℂ) * (z : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [mul_mul_mul_comm, hexp_mul]
    ring
  simp_rw [hexp]
  have hint_z : ∀ x y : ℝ,
      ∫ z in (0 : ℝ)..2,
        ∑ n1 ∈ s, ∑ n2 ∈ s,
          c n1 * starRingEnd ℂ (c n2) *
            Complex.exp (2 * Real.pi * Complex.I * ((n1 0 - n2 0 : ℤ) : ℂ) * (x : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((n1 1 - n2 1 : ℤ) : ℂ) * (y : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((n1 2 - n2 2 : ℤ) : ℂ) * (z : ℂ)) =
      ∑ n1 ∈ s, ∑ n2 ∈ s,
        c n1 * starRingEnd ℂ (c n2) *
          Complex.exp (2 * Real.pi * Complex.I * ((n1 0 - n2 0 : ℤ) : ℂ) * (x : ℂ)) *
          (if n1 2 - n2 2 = 0 then (2 : ℂ) else 0) *
          Complex.exp (2 * Real.pi * Complex.I * ((n1 1 - n2 1 : ℤ) : ℂ) * (y : ℂ)) := by
    intro x y
    rw [intervalIntegral_sum_finset]
    · refine Finset.sum_congr rfl fun n1 _ => ?_
      rw [intervalIntegral_sum_finset]
      · refine Finset.sum_congr rfl fun n2 _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int_two]
        ring
      · intro n2 _
        exact (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 2
    · intro n1 _
      exact (continuous_sum_finset s _ fun n2 _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 2
  simp_rw [hint_z]
  have hint_y : ∀ x : ℝ,
      ∫ y in (0 : ℝ)..2,
        ∑ n1 ∈ s, ∑ n2 ∈ s,
          c n1 * starRingEnd ℂ (c n2) *
            Complex.exp (2 * Real.pi * Complex.I * ((n1 0 - n2 0 : ℤ) : ℂ) * (x : ℂ)) *
            (if n1 2 - n2 2 = 0 then (2 : ℂ) else 0) *
            Complex.exp (2 * Real.pi * Complex.I * ((n1 1 - n2 1 : ℤ) : ℂ) * (y : ℂ)) =
      ∑ n1 ∈ s, ∑ n2 ∈ s,
        c n1 * starRingEnd ℂ (c n2) *
          (if n1 2 - n2 2 = 0 then (2 : ℂ) else 0) *
          (if n1 1 - n2 1 = 0 then (2 : ℂ) else 0) *
          Complex.exp (2 * Real.pi * Complex.I * ((n1 0 - n2 0 : ℤ) : ℂ) * (x : ℂ)) := by
    intro x
    rw [intervalIntegral_sum_finset]
    · refine Finset.sum_congr rfl fun n1 _ => ?_
      rw [intervalIntegral_sum_finset]
      · refine Finset.sum_congr rfl fun n2 _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int_two]
        ring
      · intro n2 _
        exact (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 2
    · intro n1 _
      exact (continuous_sum_finset s _ fun n2 _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 2
  simp_rw [hint_y]
  rw [intervalIntegral_sum_finset]
  · have hstep_x : ∀ n1 ∈ s,
        ∫ x in (0 : ℝ)..2,
          ∑ n2 ∈ s,
            c n1 * starRingEnd ℂ (c n2) *
              (if n1 2 - n2 2 = 0 then (2 : ℂ) else 0) *
              (if n1 1 - n2 1 = 0 then (2 : ℂ) else 0) *
              Complex.exp (2 * Real.pi * Complex.I * ((n1 0 - n2 0 : ℤ) : ℂ) * (x : ℂ)) =
        8 * ((‖c n1‖ ^ 2 : ℝ) : ℂ) := by
      intro n1 hn1
      rw [intervalIntegral_sum_finset]
      · have hterm : ∀ n2 ∈ s,
            ∫ x in (0 : ℝ)..2,
              c n1 * starRingEnd ℂ (c n2) *
                (if n1 2 - n2 2 = 0 then (2 : ℂ) else 0) *
                (if n1 1 - n2 1 = 0 then (2 : ℂ) else 0) *
                Complex.exp (2 * Real.pi * Complex.I * ((n1 0 - n2 0 : ℤ) : ℂ) * (x : ℂ)) =
            if n2 = n1 then 8 * ((‖c n1‖ ^ 2 : ℝ) : ℂ) else 0 := by
          intro n2 _
          rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int_two]
          by_cases heq : n2 = n1
          · subst heq
            simp only [sub_self, ↓reduceIte, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            ring
          · simp only [heq, ↓reduceIte]
            by_cases h0 : n1 0 - n2 0 = 0
            · by_cases h1 : n1 1 - n2 1 = 0
              · have h2 : n1 2 - n2 2 ≠ 0 := by
                  intro h20
                  apply heq
                  funext i
                  match i with
                  | ⟨0, _⟩ => exact (sub_eq_zero.1 h0).symm
                  | ⟨1, _⟩ => exact (sub_eq_zero.1 h1).symm
                  | ⟨2, _⟩ => exact (sub_eq_zero.1 h20).symm
                simp [h0, h1, h2]
              · simp [h0, h1]
            · simp [h0]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp [hn1]
      · intro n2 _
        exact (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 2
    rw [Finset.sum_congr rfl hstep_x, ← Finset.mul_sum]
    push_cast
    rfl
  · intro n1 _
    exact (continuous_sum_finset s _ fun n2 _ =>
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 2

/-! ### Part 4: Disjoint box packing in [0, 2)^3 -/

private lemma setIntegral_Ico_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ u in Set.Ico a b, g u = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ico_eq_integral_Ioo,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_box3_of_continuous {G : ℝ × ℝ × ℝ → ℝ} (hG : Continuous G)
    (a1 a2 b1 b2 c1 c2 : ℝ) :
    IntegrableOn G (Set.Ico a1 a2 ×ˢ (Set.Ico b1 b2 ×ˢ Set.Ico c1 c2)) volume := by
  have hsub : Set.Ico a1 a2 ×ˢ (Set.Ico b1 b2 ×ˢ Set.Ico c1 c2) ⊆
      Set.Icc a1 a2 ×ˢ (Set.Icc b1 b2 ×ˢ Set.Icc c1 c2) :=
    Set.prod_mono Set.Ico_subset_Icc_self (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
  have hcomp : IsCompact (Set.Icc a1 a2 ×ˢ (Set.Icc b1 b2 ×ˢ Set.Icc c1 c2)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  exact (hG.continuousOn.integrableOn_compact hcomp).mono_set hsub

private lemma setIntegral_box3_eq {G : ℝ × ℝ × ℝ → ℝ} (hG : Continuous G)
    {a1 a2 b1 b2 c1 c2 : ℝ} (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hc : c1 ≤ c2) :
    ∫ p in Set.Ico a1 a2 ×ˢ (Set.Ico b1 b2 ×ˢ Set.Ico c1 c2), G p =
      ∫ x in a1..a2, ∫ y in b1..b2, ∫ z in c1..c2, G (x, y, z) := by
  have hInt : IntegrableOn G (Set.Ico a1 a2 ×ˢ (Set.Ico b1 b2 ×ˢ Set.Ico c1 c2)) volume :=
    integrableOn_box3_of_continuous hG a1 a2 b1 b2 c1 c2
  have hprod1 : ∫ p in Set.Ico a1 a2 ×ˢ (Set.Ico b1 b2 ×ˢ Set.Ico c1 c2), G p =
      ∫ x in Set.Ico a1 a2, ∫ q in Set.Ico b1 b2 ×ˢ Set.Ico c1 c2, G (x, q) := by
    rw [MeasureTheory.Measure.volume_eq_prod]
    exact MeasureTheory.setIntegral_prod G hInt
  rw [hprod1]
  have hinner : ∀ x : ℝ, ∫ q in Set.Ico b1 b2 ×ˢ Set.Ico c1 c2, G (x, q) =
      ∫ y in b1..b2, ∫ z in c1..c2, G (x, y, z) := by
    intro x
    have hGx : Continuous (fun q : ℝ × ℝ => G (x, q)) :=
      hG.comp (continuous_const.prodMk continuous_id)
    have hInt2 : IntegrableOn (fun q : ℝ × ℝ => G (x, q)) (Set.Ico b1 b2 ×ˢ Set.Ico c1 c2) volume := by
      have hsub : Set.Ico b1 b2 ×ˢ Set.Ico c1 c2 ⊆ Set.Icc b1 b2 ×ˢ Set.Icc c1 c2 :=
        Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self
      exact (hGx.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
    have hprod2 : ∫ q in Set.Ico b1 b2 ×ˢ Set.Ico c1 c2, G (x, q) =
        ∫ y in Set.Ico b1 b2, ∫ z in Set.Ico c1 c2, G (x, y, z) := by
      rw [MeasureTheory.Measure.volume_eq_prod]
      exact MeasureTheory.setIntegral_prod (fun q : ℝ × ℝ => G (x, q)) hInt2
    rw [hprod2]
    simp_rw [setIntegral_Ico_eq_intervalIntegral hc]
    exact setIntegral_Ico_eq_intervalIntegral hb _
  simp_rw [hinner]
  exact setIntegral_Ico_eq_intervalIntegral ha _

private lemma packing_boxes_3d {ι : Type*} (I : Finset ι) (q : ι → Fin 3 → ℝ)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hq0 : ∀ p ∈ I, ∀ i, 0 ≤ q p i) (hq1 : ∀ p ∈ I, ∀ i, q p i < 1)
    (hsep : ∀ p1 ∈ I, ∀ p2 ∈ I, p1 ≠ p2 → ∃ i, h ≤ |q p1 i - q p2 i|)
    (G : ℝ → ℝ → ℝ → ℝ) (hG : Continuous (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2))
    (hGnn : ∀ x y z, 0 ≤ G x y z) :
    ∑ p ∈ I, (∫ x in (q p 0)..(q p 0 + h), ∫ y in (q p 1)..(q p 1 + h),
        ∫ z in (q p 2)..(q p 2 + h), G x y z) ≤
      ∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..2, ∫ z in (0 : ℝ)..2, G x y z := by
  let Gp : ℝ × ℝ × ℝ → ℝ := fun p => G p.1 p.2.1 p.2.2
  let B : ι → Set (ℝ × ℝ × ℝ) := fun p =>
    Set.Ico (q p 0) (q p 0 + h) ×ˢ (Set.Ico (q p 1) (q p 1 + h) ×ˢ Set.Ico (q p 2) (q p 2 + h))
  let U : Set (ℝ × ℝ × ℝ) := Set.Ico (0 : ℝ) 2 ×ˢ (Set.Ico (0 : ℝ) 2 ×ˢ Set.Ico (0 : ℝ) 2)
  have hB_sub : ∀ p ∈ I, B p ⊆ U := by
    intro p hp t ht
    rcases t with ⟨x, y, z⟩
    rcases ht with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩
    exact ⟨⟨by linarith [hq0 p hp 0], by linarith [hq1 p hp 0]⟩,
      ⟨by linarith [hq0 p hp 1], by linarith [hq1 p hp 1]⟩,
      ⟨by linarith [hq0 p hp 2], by linarith [hq1 p hp 2]⟩⟩
  have hB_meas : ∀ p, MeasurableSet (B p) := fun _ =>
    measurableSet_Ico.prod (measurableSet_Ico.prod measurableSet_Ico)
  have hB_disj : Set.PairwiseDisjoint (I : Set ι) B := by
    intro p1 hp1 p2 hp2 hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x, y, z⟩ ⟨⟨hx1a, hx1b⟩, ⟨hy1a, hy1b⟩, ⟨hz1a, hz1b⟩⟩
      ⟨⟨hx2a, hx2b⟩, ⟨hy2a, hy2b⟩, ⟨hz2a, hz2b⟩⟩
    rcases hsep p1 hp1 p2 hp2 hne with ⟨i, hi⟩
    match i, hi with
    | ⟨0, _⟩, hi =>
      change h ≤ |q p1 0 - q p2 0| at hi
      have hlt : |q p1 0 - q p2 0| < h := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith only [hi, hlt]
    | ⟨1, _⟩, hi =>
      change h ≤ |q p1 1 - q p2 1| at hi
      have hlt : |q p1 1 - q p2 1| < h := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith only [hi, hlt]
    | ⟨2, _⟩, hi =>
      change h ≤ |q p1 2 - q p2 2| at hi
      have hlt : |q p1 2 - q p2 2| < h := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith only [hi, hlt]
  have hIntU : IntegrableOn Gp U volume := integrableOn_box3_of_continuous hG 0 2 0 2 0 2
  have hB_eq : ∀ p ∈ I, ∫ t in B p, Gp t =
      ∫ x in (q p 0)..(q p 0 + h), ∫ y in (q p 1)..(q p 1 + h),
        ∫ z in (q p 2)..(q p 2 + h), G x y z := fun p _ =>
    setIntegral_box3_eq hG (by linarith) (by linarith) (by linarith)
  have hU_eq : ∫ t in U, Gp t =
      ∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..2, ∫ z in (0 : ℝ)..2, G x y z :=
    setIntegral_box3_eq hG (by norm_num) (by norm_num) (by norm_num)
  calc ∑ p ∈ I, (∫ x in (q p 0)..(q p 0 + h), ∫ y in (q p 1)..(q p 1 + h),
          ∫ z in (q p 2)..(q p 2 + h), G x y z)
      = ∑ p ∈ I, ∫ t in B p, Gp t := Finset.sum_congr rfl fun p hp => (hB_eq p hp).symm
    _ = ∫ t in ⋃ p ∈ I, B p, Gp t := by
        symm
        exact MeasureTheory.integral_biUnion_finset I (fun p _ => hB_meas p) hB_disj
          (fun p hp => hIntU.mono_set (hB_sub p hp))
    _ ≤ ∫ t in U, Gp t := by
        refine MeasureTheory.setIntegral_mono_set hIntU (ae_of_all _ fun t => hGnn t.1 t.2.1 t.2.2)
          (Eventually.of_forall fun t ht => ?_)
        simp only [Set.mem_iUnion] at ht
        rcases ht with ⟨p, hp, htp⟩
        exact hB_sub p hp htp
    _ = ∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..2, ∫ z in (0 : ℝ)..2, G x y z := hU_eq

/-! ### Part 5: Iterated Sobolev steps for tp3 and main 3D additive large sieve theorem -/

private lemma continuous_intervalIntegral_param {α : Type*} [TopologicalSpace α]
    (G : α → ℝ → ℝ) (hG : Continuous (fun p : α × ℝ => G p.1 p.2)) (a b : ℝ) :
    Continuous (fun x => ∫ t in a..b, G x t) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ a b
  have heq : Function.uncurry G = fun p : α × ℝ => G p.1 p.2 := by
    ext ⟨x, t⟩; rfl
  rw [heq]
  exact hG

private lemma continuous_tp3_norm_sq (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) :
    Continuous (fun p : ℝ × ℝ × ℝ => ‖tp3 s c p.1 p.2.1 p.2.2‖ ^ 2) :=
  (continuous_pow 2).comp (tp3_continuous s c).norm

private lemma continuous_tp3_norm_sq_pair (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => ‖tp3 s c p.1.1 p.1.2 p.2‖ ^ 2) :=
  (continuous_pow 2).comp
    (tp3_continuous_of s c (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst) continuous_snd).norm

private lemma continuous_tp3_norm_sq_xy (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) (z0 : ℝ) :
    Continuous (fun p : ℝ × ℝ => ‖tp3 s c p.1 p.2 z0‖ ^ 2) :=
  (continuous_pow 2).comp
    (tp3_continuous_of s c continuous_fst continuous_snd continuous_const).norm

private lemma tp3_continuous_x (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) (y z : ℝ) :
    Continuous (fun x => tp3 s c x y z) :=
  tp3_continuous_of s c continuous_id continuous_const continuous_const

private lemma tp3_continuous_y (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) (x z : ℝ) :
    Continuous (fun y => tp3 s c x y z) :=
  tp3_continuous_of s c continuous_const continuous_id continuous_const

private lemma tp3_continuous_z (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) (x y : ℝ) :
    Continuous (fun z => tp3 s c x y z) :=
  tp3_continuous_of s c continuous_const continuous_const continuous_id

private lemma tp3_sobolev_z_step (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ)
    (x0 y0 z0 : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ x in x0..(x0 + h), ∫ y in y0..(y0 + h), ‖tp3 s c x y z0‖ ^ 2 ≤
      (2 / h) * (∫ x in x0..(x0 + h), ∫ y in y0..(y0 + h), ∫ z in z0..(z0 + h), ‖tp3 s c x y z‖ ^ 2) +
      2 * h * (∫ x in x0..(x0 + h), ∫ y in y0..(y0 + h), ∫ z in z0..(z0 + h), ‖tp3 s (dC 2 c) x y z‖ ^ 2) := by
  have hcont_int_c : Continuous (fun q : ℝ × ℝ => ∫ z in z0..(z0 + h), ‖tp3 s c q.1 q.2 z‖ ^ 2) :=
    continuous_intervalIntegral_param (fun (q : ℝ × ℝ) z => ‖tp3 s c q.1 q.2 z‖ ^ 2)
      (continuous_tp3_norm_sq_pair s c) z0 (z0 + h)
  have hcont_int_dz : Continuous (fun q : ℝ × ℝ => ∫ z in z0..(z0 + h), ‖tp3 s (dC 2 c) q.1 q.2 z‖ ^ 2) :=
    continuous_intervalIntegral_param (fun (q : ℝ × ℝ) z => ‖tp3 s (dC 2 c) q.1 q.2 z‖ ^ 2)
      (continuous_tp3_norm_sq_pair s (dC 2 c)) z0 (z0 + h)
  have hinner : ∀ x : ℝ,
      ∫ y in y0..(y0 + h), ‖tp3 s c x y z0‖ ^ 2 ≤
        (2 / h) * (∫ y in y0..(y0 + h), ∫ z in z0..(z0 + h), ‖tp3 s c x y z‖ ^ 2) +
        2 * h * (∫ y in y0..(y0 + h), ∫ z in z0..(z0 + h), ‖tp3 s (dC 2 c) x y z‖ ^ 2) := by
    intro x
    have hpt : ∀ y : ℝ,
        ‖tp3 s c x y z0‖ ^ 2 ≤
          (2 / h) * (∫ z in z0..(z0 + h), ‖tp3 s c x y z‖ ^ 2) +
          2 * h * (∫ z in z0..(z0 + h), ‖tp3 s (dC 2 c) x y z‖ ^ 2) := fun y =>
      sobolev_1d_right_sq (tp3_continuous_z s c x y) (tp3_continuous_z s (dC 2 c) x y)
        (fun t => tp3_hasDerivAt_z s c x y t) z0 hh
    have hi_lhs : IntervalIntegrable (fun y => ‖tp3 s c x y z0‖ ^ 2) volume y0 (y0 + h) :=
      ((tp3_continuous_y s c x z0).norm.pow 2).intervalIntegrable _ _
    have hcy1 : Continuous (fun y => ∫ z in z0..(z0 + h), ‖tp3 s c x y z‖ ^ 2) :=
      continuous_intervalIntegral_param (fun y z => ‖tp3 s c x y z‖ ^ 2)
        ((continuous_pow 2).comp
          (tp3_continuous_of s c continuous_const continuous_fst continuous_snd).norm)
        z0 (z0 + h)
    have hcy2 : Continuous (fun y => ∫ z in z0..(z0 + h), ‖tp3 s (dC 2 c) x y z‖ ^ 2) :=
      continuous_intervalIntegral_param (fun y z => ‖tp3 s (dC 2 c) x y z‖ ^ 2)
        ((continuous_pow 2).comp
          (tp3_continuous_of s (dC 2 c) continuous_const continuous_fst continuous_snd).norm)
        z0 (z0 + h)
    have hi1 : IntervalIntegrable (fun y => (2 / h) * ∫ z in z0..(z0 + h), ‖tp3 s c x y z‖ ^ 2)
        volume y0 (y0 + h) :=
      (continuous_const.mul hcy1).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y => 2 * h * ∫ z in z0..(z0 + h), ‖tp3 s (dC 2 c) x y z‖ ^ 2)
        volume y0 (y0 + h) :=
      (continuous_const.mul hcy2).intervalIntegrable _ _
    have hm := intervalIntegral.integral_mono_on (by linarith) hi_lhs (hi1.add hi2) (fun y _ => hpt y)
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    exact hm
  have hc_lhs : Continuous (fun x => ∫ y in y0..(y0 + h), ‖tp3 s c x y z0‖ ^ 2) :=
    continuous_intervalIntegral_param (fun x y => ‖tp3 s c x y z0‖ ^ 2)
      (continuous_tp3_norm_sq_xy s c z0) y0 (y0 + h)
  have hc1 : Continuous (fun x => ∫ y in y0..(y0 + h), ∫ z in z0..(z0 + h), ‖tp3 s c x y z‖ ^ 2) :=
    continuous_intervalIntegral_param (fun x y => ∫ z in z0..(z0 + h), ‖tp3 s c x y z‖ ^ 2)
      hcont_int_c y0 (y0 + h)
  have hc2 : Continuous (fun x => ∫ y in y0..(y0 + h), ∫ z in z0..(z0 + h), ‖tp3 s (dC 2 c) x y z‖ ^ 2) :=
    continuous_intervalIntegral_param (fun x y => ∫ z in z0..(z0 + h), ‖tp3 s (dC 2 c) x y z‖ ^ 2)
      hcont_int_dz y0 (y0 + h)
  have hi_lhs : IntervalIntegrable (fun x => ∫ y in y0..(y0 + h), ‖tp3 s c x y z0‖ ^ 2) volume x0 (x0 + h) :=
    hc_lhs.intervalIntegrable _ _
  have hi1 : IntervalIntegrable
      (fun x => (2 / h) * ∫ y in y0..(y0 + h), ∫ z in z0..(z0 + h), ‖tp3 s c x y z‖ ^ 2) volume x0 (x0 + h) :=
    (continuous_const.mul hc1).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun x => 2 * h * ∫ y in y0..(y0 + h), ∫ z in z0..(z0 + h), ‖tp3 s (dC 2 c) x y z‖ ^ 2) volume x0 (x0 + h) :=
    (continuous_const.mul hc2).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on (by linarith) hi_lhs (hi1.add hi2) (fun x _ => hinner x)
  rw [intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  exact hm

private lemma tp3_sobolev_y_step (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ)
    (x0 y0 z0 : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ x in x0..(x0 + h), ‖tp3 s c x y0 z0‖ ^ 2 ≤
      (2 / h) * (∫ x in x0..(x0 + h), ∫ y in y0..(y0 + h), ‖tp3 s c x y z0‖ ^ 2) +
      2 * h * (∫ x in x0..(x0 + h), ∫ y in y0..(y0 + h), ‖tp3 s (dC 1 c) x y z0‖ ^ 2) := by
  have hpt : ∀ x : ℝ,
      ‖tp3 s c x y0 z0‖ ^ 2 ≤
        (2 / h) * (∫ y in y0..(y0 + h), ‖tp3 s c x y z0‖ ^ 2) +
        2 * h * (∫ y in y0..(y0 + h), ‖tp3 s (dC 1 c) x y z0‖ ^ 2) := fun x =>
    sobolev_1d_right_sq (tp3_continuous_y s c x z0) (tp3_continuous_y s (dC 1 c) x z0)
      (fun t => tp3_hasDerivAt_y s c x t z0) y0 hh
  have hc1 : Continuous (fun x => ∫ y in y0..(y0 + h), ‖tp3 s c x y z0‖ ^ 2) :=
    continuous_intervalIntegral_param (fun x y => ‖tp3 s c x y z0‖ ^ 2)
      (continuous_tp3_norm_sq_xy s c z0) y0 (y0 + h)
  have hc2 : Continuous (fun x => ∫ y in y0..(y0 + h), ‖tp3 s (dC 1 c) x y z0‖ ^ 2) :=
    continuous_intervalIntegral_param (fun x y => ‖tp3 s (dC 1 c) x y z0‖ ^ 2)
      (continuous_tp3_norm_sq_xy s (dC 1 c) z0) y0 (y0 + h)
  have hi_lhs : IntervalIntegrable (fun x => ‖tp3 s c x y0 z0‖ ^ 2) volume x0 (x0 + h) :=
    ((tp3_continuous_x s c y0 z0).norm.pow 2).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun x => (2 / h) * ∫ y in y0..(y0 + h), ‖tp3 s c x y z0‖ ^ 2)
      volume x0 (x0 + h) :=
    (continuous_const.mul hc1).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => 2 * h * ∫ y in y0..(y0 + h), ‖tp3 s (dC 1 c) x y z0‖ ^ 2)
      volume x0 (x0 + h) :=
    (continuous_const.mul hc2).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on (by linarith) hi_lhs (hi1.add hi2) (fun x _ => hpt x)
  rw [intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  exact hm

private lemma tp3_sobolev_x_step (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ)
    (x0 y0 z0 : ℝ) {h : ℝ} (hh : 0 < h) :
    ‖tp3 s c x0 y0 z0‖ ^ 2 ≤
      (2 / h) * (∫ x in x0..(x0 + h), ‖tp3 s c x y0 z0‖ ^ 2) +
      2 * h * (∫ x in x0..(x0 + h), ‖tp3 s (dC 0 c) x y0 z0‖ ^ 2) :=
  sobolev_1d_right_sq (tp3_continuous_x s c y0 z0) (tp3_continuous_x s (dC 0 c) y0 z0)
    (fun t => tp3_hasDerivAt_x s c t y0 z0) x0 hh

private lemma sum_norm_sq_dC_le {R : ℝ} (s : Finset (Fin 3 → ℤ))
    (hs : ∀ n ∈ s, ∀ i, |(n i : ℝ)| ≤ R) (i : Fin 3) (c : (Fin 3 → ℤ) → ℂ) :
    ∑ n ∈ s, ‖dC i c n‖ ^ 2 ≤ (4 * Real.pi ^ 2 * R ^ 2) * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hnorm : ‖dC i c n‖ ^ 2 = 4 * Real.pi ^ 2 * |(n i : ℝ)| ^ 2 * ‖c n‖ ^ 2 := by
    simp only [dC, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, Complex.norm_intCast, abs_of_pos Real.pi_pos, mul_one]
    ring
  rw [hnorm]
  have hsq : |(n i : ℝ)| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hs n hn i) 2
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq (by positivity)) (sq_nonneg _)

/-- 3D Additive Large Sieve for η-separated points in R^3 / Z^3 and frequencies in [-R, R]^3. -/
theorem additive_large_sieve_3d {ι : Type*} (I : Finset ι) (pts : ι → Fin 3 → ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hsep : ∀ p1 ∈ I, ∀ p2 ∈ I, p1 ≠ p2 → ∀ m : Fin 3 → ℤ, ∃ i, η ≤ |pts p1 i - pts p2 i - (m i : ℝ)|)
    (R : ℝ) (hR : 1 ≤ R) (s : Finset (Fin 3 → ℤ)) (hs : ∀ n ∈ s, ∀ i, |(n i : ℝ)| ≤ R)
    (c : (Fin 3 → ℤ) → ℂ) :
    ∑ p ∈ I, ‖tp3 s c (pts p 0) (pts p 1) (pts p 2)‖ ^ 2 ≤
      addLSConst * (1 / η ^ 3 + R ^ 3) * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  have hRpos : 0 < R := by linarith
  let h : ℝ := min η (1 / R)
  have hh0 : 0 < h := lt_min hη0 (by positivity)
  have hh_le_η : h ≤ η := min_le_left _ _
  have hh1 : h ≤ 1 := le_trans hh_le_η hη1
  have hh_le_invR : h ≤ 1 / R := min_le_right _ _
  let q : ι → Fin 3 → ℝ := fun p i => Int.fract (pts p i)
  have hq0 : ∀ p ∈ I, ∀ i, 0 ≤ q p i := fun p _ i => Int.fract_nonneg (pts p i)
  have hq1 : ∀ p ∈ I, ∀ i, q p i < 1 := fun p _ i => Int.fract_lt_one (pts p i)
  have hq_sep : ∀ p1 ∈ I, ∀ p2 ∈ I, p1 ≠ p2 → ∃ i, h ≤ |q p1 i - q p2 i| := by
    intro p1 hp1 p2 hp2 hne
    rcases hsep p1 hp1 p2 hp2 hne (fun i => Int.floor (pts p1 i) - Int.floor (pts p2 i)) with ⟨i, hi⟩
    refine ⟨i, le_trans hh_le_η ?_⟩
    have hdiff : q p1 i - q p2 i =
        pts p1 i - pts p2 i - ((Int.floor (pts p1 i) - Int.floor (pts p2 i) : ℤ) : ℝ) := by
      dsimp only [q, Int.fract]
      push_cast
      ring
    rwa [hdiff]
  have htp_eq : ∀ p ∈ I,
      tp3 s c (pts p 0) (pts p 1) (pts p 2) = tp3 s c (q p 0) (q p 1) (q p 2) := by
    intro p _
    have h0 : pts p 0 = q p 0 + (Int.floor (pts p 0) : ℝ) := by
      dsimp only [q, Int.fract]; ring
    have h1 : pts p 1 = q p 1 + (Int.floor (pts p 1) : ℝ) := by
      dsimp only [q, Int.fract]; ring
    have h2 : pts p 2 = q p 2 + (Int.floor (pts p 2) : ℝ) := by
      dsimp only [q, Int.fract]; ring
    rw [h0, h1, h2, tp3_periodic]
  have hsum_eq : ∑ p ∈ I, ‖tp3 s c (pts p 0) (pts p 1) (pts p 2)‖ ^ 2 =
      ∑ p ∈ I, ‖tp3 s c (q p 0) (q p 1) (q p 2)‖ ^ 2 :=
    Finset.sum_congr rfl fun p hp => by rw [htp_eq p hp]
  rw [hsum_eq]
  let A : ℝ := 4 * Real.pi ^ 2 * R ^ 2
  let M : ℝ := 2 / h + 2 * h * A
  have hM0 : 0 ≤ M := by dsimp only [M, A]; positivity
  -- Level 0: packing + 3D Parseval on [0, 2]^3
  have hL0 : ∀ c' : (Fin 3 → ℤ) → ℂ,
      ∑ p ∈ I, (∫ x in (q p 0)..(q p 0 + h), ∫ y in (q p 1)..(q p 1 + h),
          ∫ z in (q p 2)..(q p 2 + h), ‖tp3 s c' x y z‖ ^ 2) ≤
        8 * ∑ n ∈ s, ‖c' n‖ ^ 2 := by
    intro c'
    calc ∑ p ∈ I, (∫ x in (q p 0)..(q p 0 + h), ∫ y in (q p 1)..(q p 1 + h),
            ∫ z in (q p 2)..(q p 2 + h), ‖tp3 s c' x y z‖ ^ 2)
        ≤ ∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..2, ∫ z in (0 : ℝ)..2, ‖tp3 s c' x y z‖ ^ 2 :=
          packing_boxes_3d I q hh0 hh1 hq0 hq1 hq_sep
            (fun x y z => ‖tp3 s c' x y z‖ ^ 2)
            (continuous_tp3_norm_sq s c') (fun _ _ _ => sq_nonneg _)
      _ = 8 * ∑ n ∈ s, ‖c' n‖ ^ 2 := parseval_3d_tp3 s c'
  -- Level 1: Sobolev in z
  have hL1 : ∀ c' : (Fin 3 → ℤ) → ℂ,
      ∑ p ∈ I, (∫ x in (q p 0)..(q p 0 + h), ∫ y in (q p 1)..(q p 1 + h),
          ‖tp3 s c' x y (q p 2)‖ ^ 2) ≤
        (8 * M) * ∑ n ∈ s, ‖c' n‖ ^ 2 := by
    intro c'
    have h1 := Finset.sum_le_sum fun p (_ : p ∈ I) =>
      tp3_sobolev_z_step s c' (q p 0) (q p 1) (q p 2) hh0
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left (hL0 c') (by positivity : 0 ≤ 2 / h)
    have h3 := mul_le_mul_of_nonneg_left
      ((hL0 (dC 2 c')).trans (mul_le_mul_of_nonneg_left (sum_norm_sq_dC_le s hs 2 c') (by norm_num)))
      (by positivity : 0 ≤ 2 * h)
    have halg : (2 / h) * (8 * ∑ n ∈ s, ‖c' n‖ ^ 2) +
        2 * h * (8 * (A * ∑ n ∈ s, ‖c' n‖ ^ 2)) = (8 * M) * ∑ n ∈ s, ‖c' n‖ ^ 2 := by
      dsimp only [M, A]; ring
    linarith only [h1, h2, h3, halg]
  -- Level 2: Sobolev in y
  have hL2 : ∀ c' : (Fin 3 → ℤ) → ℂ,
      ∑ p ∈ I, (∫ x in (q p 0)..(q p 0 + h), ‖tp3 s c' x (q p 1) (q p 2)‖ ^ 2) ≤
        (8 * M ^ 2) * ∑ n ∈ s, ‖c' n‖ ^ 2 := by
    intro c'
    have h1 := Finset.sum_le_sum fun p (_ : p ∈ I) =>
      tp3_sobolev_y_step s c' (q p 0) (q p 1) (q p 2) hh0
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left (hL1 c') (by positivity : 0 ≤ 2 / h)
    have h3 := mul_le_mul_of_nonneg_left
      ((hL1 (dC 1 c')).trans (mul_le_mul_of_nonneg_left (sum_norm_sq_dC_le s hs 1 c') (by positivity)))
      (by positivity : 0 ≤ 2 * h)
    have halg : (2 / h) * ((8 * M) * ∑ n ∈ s, ‖c' n‖ ^ 2) +
        2 * h * ((8 * M) * (A * ∑ n ∈ s, ‖c' n‖ ^ 2)) = (8 * M ^ 2) * ∑ n ∈ s, ‖c' n‖ ^ 2 := by
      dsimp only [M, A]; ring
    linarith only [h1, h2, h3, halg]
  -- Level 3: Sobolev in x
  have hL3 : ∑ p ∈ I, ‖tp3 s c (q p 0) (q p 1) (q p 2)‖ ^ 2 ≤
      (8 * M ^ 3) * ∑ n ∈ s, ‖c n‖ ^ 2 := by
    have h1 := Finset.sum_le_sum fun p (_ : p ∈ I) =>
      tp3_sobolev_x_step s c (q p 0) (q p 1) (q p 2) hh0
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left (hL2 c) (by positivity : 0 ≤ 2 / h)
    have h3 := mul_le_mul_of_nonneg_left
      ((hL2 (dC 0 c)).trans (mul_le_mul_of_nonneg_left (sum_norm_sq_dC_le s hs 0 c) (by positivity)))
      (by positivity : 0 ≤ 2 * h)
    have halg : (2 / h) * ((8 * M ^ 2) * ∑ n ∈ s, ‖c n‖ ^ 2) +
        2 * h * ((8 * M ^ 2) * (A * ∑ n ∈ s, ‖c n‖ ^ 2)) = (8 * M ^ 3) * ∑ n ∈ s, ‖c n‖ ^ 2 := by
      dsimp only [M, A]; ring
    linarith only [h1, h2, h3, halg]
  -- Numeric bound: 8 * M^3 ≤ addLSConst * (1 / η^3 + R^3)
  have hpi_sq : Real.pi ^ 2 < 10 := by
    have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith only [h1, h2]
  have hhR : h * R ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hh_le_invR hRpos.le
    rwa [one_div_mul_cancel hRpos.ne'] at this
  have hM_le : M ≤ 82 / h := by
    have hhR2 : h ^ 2 * R ^ 2 ≤ 1 := by
      have : (h * R) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) hhR 2
      linarith [show (h * R) ^ 2 = h ^ 2 * R ^ 2 by ring]
    have h4pi : 4 * Real.pi ^ 2 * (h ^ 2 * R ^ 2) ≤ 40 := by
      nlinarith only [hpi_sq, hhR2, sq_nonneg Real.pi]
    have hM_rew : M = (2 / h) * (1 + 4 * Real.pi ^ 2 * (h ^ 2 * R ^ 2)) := by
      dsimp only [M, A]
      field_simp [hh0.ne']
    rw [hM_rew]
    have : (2 / h) * (1 + 4 * Real.pi ^ 2 * (h ^ 2 * R ^ 2)) ≤ (2 / h) * 41 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [show (2 / h) * 41 = 82 / h by ring]
  have hinv_h3 : 1 / h ^ 3 ≤ 1 / η ^ 3 + R ^ 3 := by
    by_cases hle : η ≤ 1 / R
    · have heq : h = η := min_eq_left hle
      rw [heq]
      have : 0 ≤ R ^ 3 := by positivity
      linarith
    · push Not at hle
      have heq : h = 1 / R := min_eq_right hle.le
      rw [heq]
      have h1 : 1 / (1 / R) ^ 3 = R ^ 3 := by field_simp [hRpos.ne']
      rw [h1]
      have : 0 ≤ 1 / η ^ 3 := by positivity
      linarith
  have hcoeff : 8 * M ^ 3 ≤ addLSConst * (1 / η ^ 3 + R ^ 3) := by
    have hM3 : M ^ 3 ≤ (82 / h) ^ 3 := pow_le_pow_left₀ hM0 hM_le 3
    have h8 : 8 * (82 / h) ^ 3 = 4410944 * (1 / h ^ 3) := by ring
    have hnum : (4410944 : ℝ) ≤ addLSConst := by unfold addLSConst; norm_num
    calc 8 * M ^ 3 ≤ 8 * (82 / h) ^ 3 := mul_le_mul_of_nonneg_left hM3 (by norm_num)
      _ = 4410944 * (1 / h ^ 3) := h8
      _ ≤ 4410944 * (1 / η ^ 3 + R ^ 3) := mul_le_mul_of_nonneg_left hinv_h3 (by norm_num)
      _ ≤ addLSConst * (1 / η ^ 3 + R ^ 3) := mul_le_mul_of_nonneg_right hnum (by positivity)
  have hsum_nn : 0 ≤ ∑ n ∈ s, ‖c n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hL3.trans (mul_le_mul_of_nonneg_right hcoeff hsum_nn)

end

end Shanks7
