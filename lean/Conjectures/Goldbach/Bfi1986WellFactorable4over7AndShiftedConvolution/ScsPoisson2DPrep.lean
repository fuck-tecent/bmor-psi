import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsHyperbolaCore
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsSmoothHypCore
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdAnalytic
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DCore

/-!
# Analytic & 1D Fourier Separation Preparation for SCS 2D Poisson (`ScsPoisson2DPrep`)

Provides the self-contained 1D smooth transition bumps (`scsBumpLog`, `scsBumpPos`),
closed-form `iteratedDeriv r` bounds for logarithmic characters `exp (I * γ * log (t / B))`,
and uniform 1D Fourier inversion + `L¹` + high-frequency tail bounds for `scsStepSep`,
`scsDyadLog`, and `scsWqLog`.
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter MeasureTheory Set Real Complex
open scoped Topology ContDiff BigOperators FourierTransform

/-! ### 1. Smooth Transition Bumps and Affine/Product Derivative Bounds -/

/-- Smooth bump on `ℝ`: `= 1` on `[-R, R]`, `= 0` outside `[-R - 1, R + 1]`, `0 ≤ ≤ 1`. -/
def scsBumpLog (R s : ℝ) : ℝ :=
  Real.smoothTransition (s + R + 1) * (1 - Real.smoothTransition (s - R))

/-- Smooth bump on `(0, ∞)`: for `0 < a ≤ b`, `= 1` on `[a, b]`, `= 0` outside `[a / 2, 2 * b]`. -/
def scsBumpPos (a b t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t / a - 1) * (1 - Real.smoothTransition (t / b - 1))

theorem scsBumpLog_contDiff (R : ℝ) : ContDiff ℝ ∞ (scsBumpLog R) := by
  unfold scsBumpLog
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (s + R + 1)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ (fun s : ℝ => 1 - Real.smoothTransition (s - R)) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  exact h1.mul h2

theorem scsBumpPos_contDiff (a b : ℝ) : ContDiff ℝ ∞ (scsBumpPos a b) := by
  unfold scsBumpPos
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (2 * t / a - 1)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => 1 - Real.smoothTransition (t / b - 1)) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  exact h1.mul h2

theorem scsBumpLog_nonneg (R s : ℝ) : 0 ≤ scsBumpLog R s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (by linarith [Real.smoothTransition.le_one (s - R)])

theorem scsBumpLog_le_one (R s : ℝ) : scsBumpLog R s ≤ 1 := by
  unfold scsBumpLog
  calc Real.smoothTransition (s + R + 1) * (1 - Real.smoothTransition (s - R))
      ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _)
        (by linarith [Real.smoothTransition.nonneg (s - R)])
        (by linarith [Real.smoothTransition.le_one (s - R)]) zero_le_one
    _ = 1 := one_mul 1

theorem scsBumpLog_eq_one {R s : ℝ} (hlo : -R ≤ s) (hhi : s ≤ R) : scsBumpLog R s = 1 := by
  unfold scsBumpLog
  rw [Real.smoothTransition.one_of_one_le (x := s + R + 1) (by linarith),
    Real.smoothTransition.zero_of_nonpos (x := s - R) (by linarith)]; ring

theorem scsBumpLog_eq_zero {R s : ℝ} (h : s < -R - 1 ∨ R + 1 < s) : scsBumpLog R s = 0 := by
  unfold scsBumpLog
  rcases h with hlo | hhi
  · rw [Real.smoothTransition.zero_of_nonpos (x := s + R + 1) (by linarith), zero_mul]
  · rw [Real.smoothTransition.one_of_one_le (x := s - R) (by linarith), sub_self, mul_zero]

theorem scsBumpLog_eq_zero_of_not_mem {R s : ℝ} (hs : s ∉ Set.Icc (-R - 1) (R + 1)) :
    scsBumpLog R s = 0 := by
  unfold scsBumpLog
  simp only [Set.mem_Icc, not_and_or, not_le] at hs
  rcases hs with hlo | hhi
  · rw [Real.smoothTransition.zero_of_nonpos (x := s + R + 1) (by linarith), zero_mul]
  · rw [Real.smoothTransition.one_of_one_le (x := s - R) (by linarith), sub_self, mul_zero]

theorem scsBumpPos_nonneg (a b t : ℝ) : 0 ≤ scsBumpPos a b t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (by linarith [Real.smoothTransition.le_one (t / b - 1)])

theorem scsBumpPos_le_one (a b t : ℝ) : scsBumpPos a b t ≤ 1 := by
  unfold scsBumpPos
  calc Real.smoothTransition (2 * t / a - 1) * (1 - Real.smoothTransition (t / b - 1))
      ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _)
        (by linarith [Real.smoothTransition.nonneg (t / b - 1)])
        (by linarith [Real.smoothTransition.le_one (t / b - 1)]) zero_le_one
    _ = 1 := one_mul 1

theorem scsBumpPos_eq_one {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hlo : a ≤ t) (hhi : t ≤ b) :
    scsBumpPos a b t = 1 := by
  unfold scsBumpPos
  have h1 : 1 ≤ 2 * t / a - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ ha]; linarith
  have h2 : t / b - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hb]; exact hhi
  rw [Real.smoothTransition.one_of_one_le (x := 2 * t / a - 1) h1,
    Real.smoothTransition.zero_of_nonpos (x := t / b - 1) h2]; ring

theorem scsBumpPos_eq_zero_of_not_mem {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∉ Set.Icc (a / 2) (2 * b)) : scsBumpPos a b t = 0 := by
  unfold scsBumpPos
  simp only [Set.mem_Icc, not_and_or, not_le] at ht
  rcases ht with hlo | hhi
  · have h1 : 2 * t / a - 1 ≤ 0 := by rw [sub_nonpos, div_le_one ha]; linarith
    rw [Real.smoothTransition.zero_of_nonpos (x := 2 * t / a - 1) h1, zero_mul]
  · have h2 : 1 ≤ t / b - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hb]; linarith
    rw [Real.smoothTransition.one_of_one_le (x := t / b - 1) h2, sub_self, mul_zero]

/-- Iterated derivative of affine composition `f (c * x + d)` for `C^∞` `f : ℝ → ℝ`. -/
theorem iteratedDeriv_comp_affine_smooth (r : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c d x : ℝ) :
    iteratedDeriv r (fun t => f (c * t + d)) x = c ^ r * iteratedDeriv r f (c * x + d) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun t => f (c * t + d)) =
        fun t => c ^ r * iteratedDeriv r f (c * t + d) := funext ih
    rw [hfun, deriv_const_mul_field]
    have hd_aff : HasDerivAt (fun t : ℝ => c * t + d) c x := by
      have h1 : HasDerivAt (fun t : ℝ => c * t) (c * 1) x := (hasDerivAt_id x).const_mul c
      simpa using h1.add_const d
    have hd_f : DifferentiableAt ℝ (iteratedDeriv r f) (c * x + d) :=
      hf.differentiable_iteratedDeriv r (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top r)) (c * x + d)
    have hc : HasDerivAt (fun t : ℝ => iteratedDeriv r f (c * t + d)) (deriv (iteratedDeriv r f) (c * x + d) * c) x := by
      simpa only [Function.comp_def] using hd_f.hasDerivAt.comp x hd_aff
    rw [hc.deriv]; ring

/-- Helper: `iteratedDeriv k (fun t => 1 - g t) x = - iteratedDeriv k g x` for `k ≥ 1` and `C^∞` `g`. -/
theorem iteratedDeriv_one_sub_smooth {k : ℕ} (hk : k ≠ 0) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    iteratedDeriv k (fun t => 1 - g t) x = - iteratedDeriv k g x := by
  have hsub : (fun t : ℝ => 1 - g t) = (fun _ : ℝ => (1 : ℝ)) - g := rfl
  rw [hsub, iteratedDeriv_sub (contDiff_const.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (hg.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  have hc0 : iteratedDeriv k (fun _ : ℝ => (1 : ℝ)) x = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [iteratedDeriv_succ']
    have : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => (0 : ℝ) := funext fun _ => deriv_const _ _
    rw [this]; clear this hk
    induction m generalizing x with
    | zero => simp
    | succ m ih => rw [iteratedDeriv_succ, show iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext ih, deriv_const]
  rw [hc0, zero_sub]

/-- Uniform derivative bound for `Real.smoothTransition` of any order `r`. -/
theorem smoothTransition_iteratedDeriv_bound (r : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |iteratedDeriv r Real.smoothTransition x| ≤ M := by
  obtain ⟨C, hC, hstep, _, _⟩ := scs_smooth_iteratedDeriv_bounds r
  refine ⟨max C 1 / (2 : ℝ) ^ r + 1, by positivity, fun x => ?_⟩
  have h1 := hstep ((x + 1) / 2)
  have hrew : scsDyadStep = fun t => Real.smoothTransition (2 * t + (-1)) := by
    funext t; unfold scsDyadStep; rw [sub_eq_add_neg]
  rw [hrew, iteratedDeriv_comp_affine_smooth r Real.smoothTransition.contDiff,
    show 2 * ((x + 1) / 2) + -1 = x by ring, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)] at h1
  have h2 : |iteratedDeriv r Real.smoothTransition x| ≤ C / (2 : ℝ) ^ r := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)]; linarith
  have h3 : C / (2 : ℝ) ^ r ≤ max C 1 / (2 : ℝ) ^ r :=
    div_le_div_of_nonneg_right (le_max_left C 1) (by positivity)
  linarith

/-- Uniform derivative bound for `scsBumpLog R` (completely independent of `R`). -/
theorem scsBumpLog_iteratedDeriv_bound (r : ℕ) :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ (R s : ℝ), |iteratedDeriv r (scsBumpLog R) s| ≤ C_r := by
  choose M hM_pos hM using smoothTransition_iteratedDeriv_bound
  let Mmax : ℝ := ∑ k ∈ Finset.range (r + 1), (M k + 1)
  have hMmax_pos : 0 < Mmax := Finset.sum_pos (fun k _ => by linarith [hM_pos k]) ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨(2 : ℝ) ^ r * Mmax ^ 2, by positivity, fun R s => ?_⟩
  let f1 : ℝ → ℝ := fun t => Real.smoothTransition (1 * t + (R + 1))
  let f2 : ℝ → ℝ := fun t => 1 - Real.smoothTransition (1 * t + (-R))
  have hf1 : ContDiff ℝ ∞ f1 := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hf2 : ContDiff ℝ ∞ f2 := contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hrew : scsBumpLog R = f1 * f2 := by
    funext t; unfold scsBumpLog; dsimp only [f1, f2, Pi.mul_apply]; congr 2; ring; rw [one_mul, sub_eq_add_neg]
  rw [hrew, iteratedDeriv_mul (n := r) (x := s)
    (hf1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (hf2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  have hf1_bd : ∀ k ≤ r, |iteratedDeriv k f1 s| ≤ Mmax := fun k hk => by
    dsimp only [f1]
    rw [iteratedDeriv_comp_affine_smooth k Real.smoothTransition.contDiff, one_pow, one_mul]
    have hmem : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun j => M j + 1) (fun j _ => by linarith [hM_pos j]) hmem
    exact (hM k _).trans (by linarith)
  have hf2_bd : ∀ k ≤ r, |iteratedDeriv k f2 s| ≤ Mmax := fun k hk => by
    have hmem : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun j => M j + 1) (fun j _ => by linarith [hM_pos j]) hmem
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [iteratedDeriv_zero]
      have h0 : |f2 s| ≤ 1 := by
        dsimp only [f2]; rw [abs_le]
        constructor <;> linarith [Real.smoothTransition.nonneg (1 * s + -R), Real.smoothTransition.le_one (1 * s + -R)]
      linarith [hM_pos 0]
    · dsimp only [f2]
      have hg : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (1 * t + (-R))) :=
        Real.smoothTransition.contDiff.comp (by fun_prop)
      rw [iteratedDeriv_one_sub_smooth hk0 hg,
        abs_neg, iteratedDeriv_comp_affine_smooth k Real.smoothTransition.contDiff, one_pow, one_mul]
      exact (hM k _).trans (by linarith)
  calc |∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * iteratedDeriv k f1 s * iteratedDeriv (r - k) f2 s|
      ≤ ∑ k ∈ Finset.range (r + 1), |(r.choose k : ℝ) * iteratedDeriv k f1 s * iteratedDeriv (r - k) f2 s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * Mmax ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc, sq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hf1_bd k hkr) (hf2_bd (r - k) (Nat.sub_le r k)) (abs_nonneg _) hMmax_pos.le)
          (Nat.cast_nonneg _)
    _ = (∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ)) * Mmax ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = (2 : ℝ) ^ r * Mmax ^ 2 := by congr 1; exact_mod_cast Nat.sum_range_choose r

/-- Uniform scaled derivative bound for `scsBumpPos a b` (`0 < a ≤ b`). -/
theorem scsBumpPos_iteratedDeriv_bound (r : ℕ) :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ {a b : ℝ}, 0 < a → a ≤ b → ∀ t : ℝ,
      |iteratedDeriv r (scsBumpPos a b) t| ≤ C_r * (1 / a) ^ r := by
  choose M hM_pos hM using smoothTransition_iteratedDeriv_bound
  let Mmax : ℝ := ∑ k ∈ Finset.range (r + 1), (M k + 1)
  have hMmax_pos : 0 < Mmax := Finset.sum_pos (fun k _ => by linarith [hM_pos k]) ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨(4 : ℝ) ^ r * Mmax ^ 2, by positivity, fun {a b} ha hab t => ?_⟩
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let f1 : ℝ → ℝ := fun u => Real.smoothTransition ((2 / a) * u + (-1))
  let f2 : ℝ → ℝ := fun u => 1 - Real.smoothTransition ((1 / b) * u + (-1))
  have hf1 : ContDiff ℝ ∞ f1 := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hf2 : ContDiff ℝ ∞ f2 := contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hrew : scsBumpPos a b = f1 * f2 := by
    funext u; unfold scsBumpPos; dsimp only [f1, f2]; congr 2 <;> ring
  rw [hrew, iteratedDeriv_mul (n := r) (x := t)
    (hf1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (hf2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  have hf1_bd : ∀ k ≤ r, |iteratedDeriv k f1 t| ≤ Mmax * (2 / a) ^ k := fun k hk => by
    dsimp only [f1]
    rw [iteratedDeriv_comp_affine_smooth k Real.smoothTransition.contDiff, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 / a) ^ k), mul_comm]
    have hmem : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun j => M j + 1) (fun j _ => by linarith [hM_pos j]) hmem
    exact mul_le_mul_of_nonneg_right ((hM k _).trans (by linarith)) (by positivity)
  have hf2_bd : ∀ k ≤ r, |iteratedDeriv k f2 t| ≤ Mmax * (2 / a) ^ k := fun k hk => by
    have hmem : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun j => M j + 1) (fun j _ => by linarith [hM_pos j]) hmem
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [iteratedDeriv_zero, pow_zero, mul_one]
      have h0 : |f2 t| ≤ 1 := by
        dsimp only [f2]; rw [abs_le]
        constructor <;> linarith [Real.smoothTransition.nonneg ((1 / b) * t + -1),
          Real.smoothTransition.le_one ((1 / b) * t + -1)]
      linarith [hM_pos 0]
    · dsimp only [f2]
      have hg : ContDiff ℝ ∞ (fun u : ℝ => Real.smoothTransition ((1 / b) * u + (-1))) :=
        Real.smoothTransition.contDiff.comp (by fun_prop)
      rw [iteratedDeriv_one_sub_smooth hk0 hg,
        abs_neg, iteratedDeriv_comp_affine_smooth k Real.smoothTransition.contDiff, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (1 / b) ^ k), mul_comm]
      have hinv : (1 / b) ^ k ≤ (2 / a) ^ k :=
        pow_le_pow_left₀ (by positivity) (by rw [div_le_div_iff₀ hb ha]; linarith) k
      exact mul_le_mul ((hM k _).trans (by linarith)) hinv (by positivity) hMmax_pos.le
  calc |∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * iteratedDeriv k f1 t * iteratedDeriv (r - k) f2 t|
      ≤ ∑ k ∈ Finset.range (r + 1), |(r.choose k : ℝ) * iteratedDeriv k f1 t * iteratedDeriv (r - k) f2 t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * (Mmax ^ 2 * (2 / a) ^ r) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc |iteratedDeriv k f1 t| * |iteratedDeriv (r - k) f2 t|
            ≤ (Mmax * (2 / a) ^ k) * (Mmax * (2 / a) ^ (r - k)) :=
              mul_le_mul (hf1_bd k hkr) (hf2_bd (r - k) (Nat.sub_le r k)) (abs_nonneg _) (by positivity)
          _ = Mmax ^ 2 * ((2 / a) ^ k * (2 / a) ^ (r - k)) := by ring
          _ = Mmax ^ 2 * (2 / a) ^ r := by rw [← pow_add, Nat.add_sub_of_le hkr]
    _ = (∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ)) * (Mmax ^ 2 * (2 / a) ^ r) := (Finset.sum_mul _ _ _).symm
    _ = (2 : ℝ) ^ r * (Mmax ^ 2 * (2 / a) ^ r) := by congr 1; exact_mod_cast Nat.sum_range_choose r
    _ = (4 : ℝ) ^ r * Mmax ^ 2 * (1 / a) ^ r := by
        rw [show (2 / a : ℝ) = 2 * (1 / a) by ring, mul_pow]
        have h4 : (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r := by rw [← mul_pow]; norm_num
        rw [h4]; ring

/-! ### 2. Closed-Form Derivatives of `exp (c * log (t / B))` -/

/-- Exact `r`-th derivative of `t ↦ exp (c * log (t / B))` on `t > 0`. -/
theorem iteratedDeriv_exp_mul_log_div (r : ℕ) (c : ℂ) {B t : ℝ} (hB : 0 < B) (ht : 0 < t) :
    iteratedDeriv r (fun u : ℝ => Complex.exp (c * (Real.log (u / B) : ℂ))) t =
      (∏ j ∈ Finset.range r, (c - (j : ℂ))) * ((t : ℂ) ^ r)⁻¹ *
        Complex.exp (c * (Real.log (t / B) : ℂ)) := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv r (fun u : ℝ => Complex.exp (c * (Real.log (u / B) : ℂ))) =ᶠ[𝓝 t]
        fun u : ℝ => (∏ j ∈ Finset.range r, (c - (j : ℂ))) * ((u : ℂ) ^ r)⁻¹ *
          Complex.exp (c * (Real.log (u / B) : ℂ)) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact ih hu
    rw [hev.deriv_eq]
    have htu : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hd_log : HasDerivAt (fun u : ℝ => (Real.log (u / B) : ℂ)) ((t : ℂ)⁻¹) t := by
      have h1 : HasDerivAt (fun u : ℝ => u / B) (1 / B) t := by
        simpa using (hasDerivAt_id t).div_const B
      have h2 : HasDerivAt (fun u : ℝ => Real.log (u / B)) (t⁻¹) t := by
        have h := (Real.hasDerivAt_log (div_pos ht hB).ne').comp t h1
        have heq : (t / B)⁻¹ * (1 / B) = t⁻¹ := by field_simp [ht.ne', hB.ne']
        rwa [heq] at h
      simpa using h2.ofReal_comp
    have hd_exp : HasDerivAt (fun u : ℝ => Complex.exp (c * (Real.log (u / B) : ℂ)))
        (Complex.exp (c * (Real.log (t / B) : ℂ)) * (c * (t : ℂ)⁻¹)) t :=
      (Complex.hasDerivAt_exp _).comp t (hd_log.const_mul c)
    have hd_pow : HasDerivAt (fun u : ℝ => ((u : ℂ) ^ r)⁻¹)
        (-((r : ℂ) * ((t : ℂ) ^ (r + 1))⁻¹)) t := by
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ r) ((r : ℂ) * (t : ℂ) ^ (r - 1)) t := by
        simpa only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast] using
          (hasDerivAt_pow r t).ofReal_comp
      have h2 := h1.inv (pow_ne_zero r htu)
      have heq : -((r : ℂ) * (t : ℂ) ^ (r - 1)) / ((t : ℂ) ^ r) ^ 2 = -((r : ℂ) * ((t : ℂ) ^ (r + 1))⁻¹) := by
        cases r with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel]
          field_simp [htu]; ring
      rwa [heq] at h2
    have hd_prod : HasDerivAt
        (fun u : ℝ => (∏ j ∈ Finset.range r, (c - (j : ℂ))) * ((u : ℂ) ^ r)⁻¹ *
          Complex.exp (c * (Real.log (u / B) : ℂ)))
        ((∏ j ∈ Finset.range r, (c - (j : ℂ))) * (-((r : ℂ) * ((t : ℂ) ^ (r + 1))⁻¹)) *
            Complex.exp (c * (Real.log (t / B) : ℂ)) +
          (∏ j ∈ Finset.range r, (c - (j : ℂ))) * ((t : ℂ) ^ r)⁻¹ *
            (Complex.exp (c * (Real.log (t / B) : ℂ)) * (c * (t : ℂ)⁻¹))) t :=
      (hd_pow.const_mul (∏ j ∈ Finset.range r, (c - (j : ℂ)))).mul hd_exp
    rw [hd_prod.deriv, Finset.prod_range_succ]
    field_simp [htu]; ring

/-- Pointwise derivative norm bound for `t ↦ exp (I * (γ * log (t / B)))` (`γ ∈ ℝ`, `t > 0`). -/
theorem norm_iteratedDeriv_exp_I_log_le (r : ℕ) (γ : ℝ) {B t : ℝ} (hB : 0 < B) (ht : 0 < t) :
    ‖iteratedDeriv r (fun u : ℝ => Complex.exp (Complex.I * ((γ * Real.log (u / B) : ℝ) : ℂ))) t‖ ≤
      (|γ| + (r : ℝ)) ^ r * (1 / t) ^ r := by
  have heq : (fun u : ℝ => Complex.exp (Complex.I * ((γ * Real.log (u / B) : ℝ) : ℂ))) =
      fun u : ℝ => Complex.exp ((Complex.I * (γ : ℂ)) * (Real.log (u / B) : ℂ)) := by
    funext u; congr 1; push_cast; ring
  rw [heq, iteratedDeriv_exp_mul_log_div r (Complex.I * (γ : ℂ)) hB ht]
  rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hexp1 : ‖Complex.exp ((Complex.I * (γ : ℂ)) * (Real.log (t / B) : ℂ))‖ = 1 := by
    rw [show (Complex.I * (γ : ℂ)) * (Real.log (t / B) : ℂ) = ((γ * Real.log (t / B) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp1, mul_one, norm_prod]
  have hprod : (∏ j ∈ Finset.range r, ‖Complex.I * (γ : ℂ) - (j : ℂ)‖) ≤ (|γ| + (r : ℝ)) ^ r := by
    calc (∏ j ∈ Finset.range r, ‖Complex.I * (γ : ℂ) - (j : ℂ)‖)
        ≤ ∏ _j ∈ Finset.range r, (|γ| + (r : ℝ)) := by
          gcongr with j hj
          have hjr : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
          calc ‖Complex.I * (γ : ℂ) - (j : ℂ)‖
              ≤ ‖Complex.I * (γ : ℂ)‖ + ‖(j : ℂ)‖ := norm_sub_le _ _
            _ = |γ| + (j : ℝ) := by
                rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
            _ ≤ |γ| + (r : ℝ) := by linarith
      _ = (|γ| + (r : ℝ)) ^ r := by rw [Finset.prod_const, Finset.card_range]
  calc (∏ j ∈ Finset.range r, ‖Complex.I * (γ : ℂ) - (j : ℂ)‖) * (t ^ r)⁻¹
      ≤ (|γ| + (r : ℝ)) ^ r * (t ^ r)⁻¹ := mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = (|γ| + (r : ℝ)) ^ r * (1 / t) ^ r := by rw [one_div, inv_pow]

/-- `ContDiff ℝ ∞` on `(0, ∞)` for `t ↦ exp (I * (γ * log (t / B)))`. -/
theorem contDiffOn_exp_I_log (γ : ℝ) {B : ℝ} (hB : 0 < B) :
    ContDiffOn ℝ ∞ (fun u : ℝ => Complex.exp (Complex.I * ((γ * Real.log (u / B) : ℝ) : ℂ))) (Set.Ioi 0) := by
  have hlog : ContDiffOn ℝ ∞ (fun u : ℝ => Real.log (u / B)) (Set.Ioi 0) :=
    ContDiffOn.log (contDiff_id.div_const B).contDiffOn (fun u hu => (div_pos hu hB).ne')
  have hmul : ContDiffOn ℝ ∞ (fun u : ℝ => ((γ * Real.log (u / B) : ℝ) : ℂ)) (Set.Ioi 0) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hlog)
  exact Complex.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hmul)

/-- Compactly supported smooth product `g(t) * exp (I * γ * log (t / B))` is `ContDiff ℝ ∞` on all of `ℝ`
when `g` vanishes outside `[a, b]` with `0 < a`. -/
theorem contDiff_mul_exp_I_log {g : ℝ → ℂ} {a b B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hg : ContDiff ℝ ∞ g) (hsupp : ∀ t ∉ Set.Icc a b, g t = 0) (γ : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => g t * Complex.exp (Complex.I * ((γ * Real.log (t / B) : ℝ) : ℂ))) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : a / 2 < t
  · have hopen : Set.Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds (by linarith)
    exact hg.contDiffAt.mul ((contDiffOn_exp_I_log γ hB).contDiffAt hopen)
  · have hev : (fun u : ℝ => g u * Complex.exp (Complex.I * ((γ * Real.log (u / B) : ℝ) : ℂ))) =ᶠ[𝓝 t]
        fun _ => (0 : ℂ) := by
      filter_upwards [Iio_mem_nhds (by linarith : t < a)] with u hu
      rw [hsupp u (fun h => not_lt.mpr h.1 hu), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-! ### 3. 1D Fourier Inversion `L¹` and Tail Decay Helpers -/

/-- Helper: integrability & exact value of `∫_{|ξ| > Ξ} |ξ|^{-k} dξ` for `k ≥ 2`, `Ξ > 0`. -/
theorem integrableOn_and_setIntegral_abs_rpow_neg (k : ℕ) (hk : 2 ≤ k) {Ξ : ℝ} (hΞ : 0 < Ξ) :
    IntegrableOn (fun ξ : ℝ => |ξ| ^ (-(k : ℝ))) {ξ : ℝ | Ξ < |ξ|} ∧
    (∫ ξ : ℝ in {ξ : ℝ | Ξ < |ξ|}, |ξ| ^ (-(k : ℝ))) = 2 / (((k : ℝ) - 1) * Ξ ^ ((k : ℝ) - 1)) := by
  have hk_lt : -(k : ℝ) < -1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hset : {ξ : ℝ | Ξ < |ξ|} = Set.Ioi Ξ ∪ Set.Iio (-Ξ) := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs, lt_neg]
  have hdisj : Disjoint (Set.Ioi Ξ) (Set.Iio (-Ξ)) :=
    Set.disjoint_left.mpr fun ξ h1 h2 => by linarith [Set.mem_Ioi.mp h1, Set.mem_Iio.mp h2]
  have hint_pos0 : IntegrableOn (fun ξ : ℝ => ξ ^ (-(k : ℝ))) (Set.Ioi Ξ) :=
    integrableOn_Ioi_rpow_of_lt hk_lt hΞ
  have hint_pos : IntegrableOn (fun ξ : ℝ => |ξ| ^ (-(k : ℝ))) (Set.Ioi Ξ) :=
    hint_pos0.congr_fun (fun ξ hξ => by dsimp only; rw [abs_of_pos (lt_trans hΞ hξ)]) measurableSet_Ioi
  have hneg_ind : ∀ x : ℝ, (Set.Iio (-Ξ)).indicator (fun ξ : ℝ => |ξ| ^ (-(k : ℝ))) (-x) =
      (Set.Ioi Ξ).indicator (fun ξ : ℝ => |ξ| ^ (-(k : ℝ))) x := fun x => by
    by_cases hx : Ξ < x
    · have h1 : -x ∈ Set.Iio (-Ξ) := by simp only [Set.mem_Iio]; linarith
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem hx, abs_neg]
    · have h1 : -x ∉ Set.Iio (-Ξ) := by simp only [Set.mem_Iio]; linarith
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hx]
  have hint_neg : IntegrableOn (fun ξ : ℝ => |ξ| ^ (-(k : ℝ))) (Set.Iio (-Ξ)) := by
    rw [← integrable_indicator_iff measurableSet_Iio]
    have h1 : Integrable (fun x : ℝ => (Set.Ioi Ξ).indicator (fun ξ : ℝ => |ξ| ^ (-(k : ℝ))) x) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hint_pos
    have h2 : Integrable (fun x : ℝ => (Set.Iio (-Ξ)).indicator (fun ξ : ℝ => |ξ| ^ (-(k : ℝ))) (-x)) :=
      h1.congr (Eventually.of_forall fun x => (hneg_ind x).symm)
    simpa only [neg_neg] using h2.comp_neg
  have hpos_eq : (∫ ξ in Set.Ioi Ξ, |ξ| ^ (-(k : ℝ))) = Ξ ^ (-(k : ℝ) + 1) / ((k : ℝ) - 1) := by
    have hcongr : Set.EqOn (fun ξ : ℝ => |ξ| ^ (-(k : ℝ))) (fun ξ : ℝ => ξ ^ (-(k : ℝ))) (Set.Ioi Ξ) :=
      fun ξ hξ => by dsimp only; rw [abs_of_pos (lt_trans hΞ hξ)]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_Ioi_rpow_of_lt hk_lt hΞ]
    have hne : (k : ℝ) - 1 ≠ 0 := by linarith
    have hne2 : -(k : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hne, hne2]; ring
  have hneg_eq : (∫ ξ in Set.Iio (-Ξ), |ξ| ^ (-(k : ℝ))) = ∫ ξ in Set.Ioi Ξ, |ξ| ^ (-(k : ℝ)) := by
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio]
    have h1 := integral_comp_neg_Ioi (f := fun ξ : ℝ => |ξ| ^ (-(k : ℝ))) Ξ
    simp only [abs_neg] at h1
    exact h1.symm
  refine ⟨hset ▸ hint_pos.union hint_neg, ?_⟩
  rw [hset, setIntegral_union hdisj measurableSet_Iio hint_pos hint_neg, hneg_eq, hpos_eq]
  have hrpow : Ξ ^ (-(k : ℝ) + 1) = (Ξ ^ ((k : ℝ) - 1))⁻¹ := by
    rw [← Real.rpow_neg hΞ.le]; congr 1; ring
  rw [hrpow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Unified 1D Fourier inversion, `L¹` norm bound, and high-frequency tail bound for `C^k` compactly
supported functions (`k ≥ 2`). -/
theorem scs_fourier_L1_and_tail {f : ℝ → ℂ} {a b M₀ M₂ Mk : ℝ} {k : ℕ}
    (hab : a ≤ b) (hk : 2 ≤ k) (hM₀ : 0 ≤ M₀) (hM₂ : 0 ≤ M₂) (hMk : 0 ≤ Mk)
    (hf : ContDiff ℝ k f) (hsupp : ∀ x ∉ Set.Icc a b, f x = 0)
    (hb0 : ∀ x, ‖f x‖ ≤ M₀) (hb2 : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ M₂)
    (hbk : ∀ x, ‖iteratedDeriv k f x‖ ≤ Mk) :
    Integrable (𝓕 f) ∧
    (∀ x : ℝ, f x = ∫ ξ : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) * 𝓕 f ξ) ∧
    (∫ ξ : ℝ, ‖𝓕 f ξ‖) ≤ 2 * (b - a) * (M₀ + M₂ / (2 * Real.pi) ^ 2) ∧
    (∀ Ξ : ℝ, 1 ≤ Ξ →
      (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f ξ‖) ≤
        2 * (b - a) * Mk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1) * Ξ ^ ((k : ℝ) - 1))) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast hk)
  obtain ⟨hint, hinv⟩ := Bfi47Spec.Watt.fourier_inv_c2_compact hab hf2 hsupp
  refine ⟨hint, hinv, ?_, ?_⟩
  · have hmeas1 : MeasurableSet {ξ : ℝ | |ξ| ≤ (1 : ℝ)} := measurableSet_le continuous_abs.measurable measurable_const
    have hmeas2 : MeasurableSet {ξ : ℝ | (1 : ℝ) < |ξ|} := measurableSet_lt measurable_const continuous_abs.measurable
    have hsplit : (∫ ξ : ℝ, ‖𝓕 f ξ‖) =
        (∫ ξ in {ξ : ℝ | |ξ| ≤ 1}, ‖𝓕 f ξ‖) + (∫ ξ in {ξ : ℝ | 1 < |ξ|}, ‖𝓕 f ξ‖) := by
      have hcompl : {ξ : ℝ | (1 : ℝ) < |ξ|} = ({ξ : ℝ | |ξ| ≤ (1 : ℝ)})ᶜ := by ext ξ; simp
      rw [hcompl]
      exact (MeasureTheory.integral_add_compl hmeas1 hint.norm).symm
    rw [hsplit]
    have hIcc : {ξ : ℝ | |ξ| ≤ (1 : ℝ)} = Set.Icc (-1 : ℝ) 1 := by ext ξ; simp [abs_le]
    have hlow : (∫ ξ in {ξ : ℝ | |ξ| ≤ 1}, ‖𝓕 f ξ‖) ≤ 2 * (b - a) * M₀ := by
      rw [hIcc]
      calc (∫ ξ in Set.Icc (-1 : ℝ) 1, ‖𝓕 f ξ‖)
          ≤ ∫ _ξ in Set.Icc (-1 : ℝ) 1, (b - a) * M₀ :=
            setIntegral_mono_on hint.norm.integrableOn (integrableOn_const (hs := by simp)) measurableSet_Icc
              fun ξ _ => (Bfi47Spec.Watt.fourier_ck_decay hab hM₀ hM₂ hf2 hsupp hb0 hb2 ξ).1
        _ = 2 * (b - a) * M₀ := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; ring
    obtain ⟨hint2, heq2⟩ := integrableOn_and_setIntegral_abs_rpow_neg 2 le_rfl zero_lt_one
    have hhi : (∫ ξ in {ξ : ℝ | 1 < |ξ|}, ‖𝓕 f ξ‖) ≤ 2 * (b - a) * (M₂ / (2 * Real.pi) ^ 2) := by
      have hpt : ∀ ξ ∈ {ξ : ℝ | (1 : ℝ) < |ξ|},
          ‖𝓕 f ξ‖ ≤ ((b - a) * M₂ / (2 * Real.pi) ^ 2) * |ξ| ^ (-((2 : ℕ) : ℝ)) := fun ξ hξ => by
        have h1 := (Bfi47Spec.Watt.fourier_ck_decay hab hM₀ hM₂ hf2 hsupp hb0 hb2 ξ).2
        have hξ_pos : 0 < |ξ| := lt_trans zero_lt_one hξ
        rw [mul_pow] at h1
        have h2 : ‖𝓕 f ξ‖ ≤ (b - a) * M₂ / ((2 * Real.pi) ^ 2 * |ξ| ^ 2) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have hr : |ξ| ^ (-((2 : ℕ) : ℝ)) = (|ξ| ^ 2)⁻¹ := by
          rw [Real.rpow_neg hξ_pos.le, Real.rpow_natCast]
        rw [hr]; calc ‖𝓕 f ξ‖ ≤ (b - a) * M₂ / ((2 * Real.pi) ^ 2 * |ξ| ^ 2) := h2
          _ = ((b - a) * M₂ / (2 * Real.pi) ^ 2) * (|ξ| ^ 2)⁻¹ := by ring
      calc (∫ ξ in {ξ : ℝ | 1 < |ξ|}, ‖𝓕 f ξ‖)
          ≤ ∫ ξ in {ξ : ℝ | 1 < |ξ|}, ((b - a) * M₂ / (2 * Real.pi) ^ 2) * |ξ| ^ (-((2 : ℕ) : ℝ)) :=
            setIntegral_mono_on hint.norm.integrableOn (hint2.const_mul _) hmeas2 hpt
        _ = ((b - a) * M₂ / (2 * Real.pi) ^ 2) * ∫ ξ in {ξ : ℝ | 1 < |ξ|}, |ξ| ^ (-((2 : ℕ) : ℝ)) :=
            integral_const_mul _ _
        _ = ((b - a) * M₂ / (2 * Real.pi) ^ 2) * (2 / ((((2 : ℕ) : ℝ) - 1) * (1 : ℝ) ^ ((((2 : ℕ) : ℝ) - 1)))) := by
            rw [heq2]
        _ = 2 * (b - a) * (M₂ / (2 * Real.pi) ^ 2) := by norm_num; ring
    linarith
  · intro Ξ hΞ
    have hΞ_pos : 0 < Ξ := by linarith
    have hmeas : MeasurableSet {ξ : ℝ | Ξ < |ξ|} := measurableSet_lt measurable_const continuous_abs.measurable
    obtain ⟨hintk, heqk⟩ := integrableOn_and_setIntegral_abs_rpow_neg k hk hΞ_pos
    have hpt : ∀ ξ ∈ {ξ : ℝ | Ξ < |ξ|},
        ‖𝓕 f ξ‖ ≤ ((b - a) * Mk / (2 * Real.pi) ^ k) * |ξ| ^ (-(k : ℝ)) := fun ξ hξ => by
      have h1 := (Bfi47Spec.Watt.fourier_ck_decay hab hM₀ hMk hf hsupp hb0 hbk ξ).2
      have hξ_pos : 0 < |ξ| := lt_trans hΞ_pos hξ
      rw [mul_pow] at h1
      have h2 : ‖𝓕 f ξ‖ ≤ (b - a) * Mk / ((2 * Real.pi) ^ k * |ξ| ^ k) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hr : |ξ| ^ (-(k : ℝ)) = (|ξ| ^ k)⁻¹ := by
        rw [Real.rpow_neg hξ_pos.le, Real.rpow_natCast]
      rw [hr]
      calc ‖𝓕 f ξ‖ ≤ (b - a) * Mk / ((2 * Real.pi) ^ k * |ξ| ^ k) := h2
        _ = ((b - a) * Mk / (2 * Real.pi) ^ k) * (|ξ| ^ k)⁻¹ := by ring
    calc (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f ξ‖)
        ≤ ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ((b - a) * Mk / (2 * Real.pi) ^ k) * |ξ| ^ (-(k : ℝ)) :=
          setIntegral_mono_on hint.norm.integrableOn (hintk.const_mul _) hmeas hpt
      _ = ((b - a) * Mk / (2 * Real.pi) ^ k) * ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, |ξ| ^ (-(k : ℝ)) :=
          integral_const_mul _ _
      _ = ((b - a) * Mk / (2 * Real.pi) ^ k) * (2 / (((k : ℝ) - 1) * Ξ ^ ((k : ℝ) - 1))) := by rw [heqk]
      _ = 2 * (b - a) * Mk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1) * Ξ ^ ((k : ℝ) - 1)) := by
          rw [div_mul_div_comm]; ring

/-- Smooth compactly-supported version of `scsExpStep (t₀ + w)` for `w ∈ [-4, 4]`. -/
def scsStepSep (t₀ w : ℝ) : ℂ :=
  ((scsBumpLog 4 w * scsExpStep (t₀ + w) : ℝ) : ℂ)

/-- Smooth compactly-supported log-coordinate dyadic bump `scsDyadW0 (exp s)`. -/
def scsDyadLog (s : ℝ) : ℂ :=
  (scsDyadW0 (Real.exp s) : ℂ)

/-- Smooth compactly-supported log-coordinate `q`-weight `scsDyadW0 (exp s) * scsHypW (α_q * exp s)`. -/
def scsWqLog (α_q s : ℝ) : ℂ :=
  ((scsDyadW0 (Real.exp s) * scsHypW (α_q * Real.exp s) : ℝ) : ℂ)

/-- Helper: `iteratedDeriv r (fun x => (f x : ℂ)) x = (iteratedDeriv r f x : ℂ)` for `C^∞` `f : ℝ → ℝ`. -/
theorem iteratedDeriv_ofReal_smooth (r : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    iteratedDeriv r (fun u : ℝ => (f u : ℂ)) x = ((iteratedDeriv r f x : ℝ) : ℂ) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun u : ℝ => (f u : ℂ)) = fun u => ((iteratedDeriv r f u : ℝ) : ℂ) := funext ih
    rw [hfun]
    have hd : DifferentiableAt ℝ (iteratedDeriv r f) x :=
      hf.differentiable_iteratedDeriv r (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top r)) x
    exact hd.hasDerivAt.ofReal_comp.deriv

set_option maxHeartbeats 600000 in
/-- Uniform Fourier inversion, `L¹`, and tail bounds for `scsStepSep t₀`, `scsDyadLog`, and `scsWqLog α_q`. -/
theorem scs_log_fourier_uniform (k : ℕ) (hk : 2 ≤ k) :
    ∃ C_k : ℝ, 0 < C_k ∧
      (∀ t₀ : ℝ,
        Integrable (𝓕 (scsStepSep t₀)) ∧
        (∀ w ∈ Set.Icc (-4 : ℝ) 4, (scsExpStep (t₀ + w) : ℂ) =
          ∫ ξ : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ)) * 𝓕 (scsStepSep t₀) ξ) ∧
        (∫ ξ : ℝ, ‖𝓕 (scsStepSep t₀) ξ‖) ≤ C_k ∧
        (∀ Ξ : ℝ, 1 ≤ Ξ → (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 (scsStepSep t₀) ξ‖) ≤ C_k * Ξ ^ (1 - (k : ℝ)))) ∧
      (Integrable (𝓕 scsDyadLog) ∧
        (∀ s : ℝ, scsDyadLog s =
          ∫ ν : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * (s : ℂ)) * 𝓕 scsDyadLog ν) ∧
        (∫ ν : ℝ, ‖𝓕 scsDyadLog ν‖) ≤ C_k ∧
        (∀ Ξ : ℝ, 1 ≤ Ξ → (∫ ν in {ν : ℝ | Ξ < |ν|}, ‖𝓕 scsDyadLog ν‖) ≤ C_k * Ξ ^ (1 - (k : ℝ)))) ∧
      (∀ α_q : ℝ, 0 ≤ α_q → α_q ≤ 1 →
        Integrable (𝓕 (scsWqLog α_q)) ∧
        (∀ s : ℝ, scsWqLog α_q s =
          ∫ μ : ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * (s : ℂ)) * 𝓕 (scsWqLog α_q) μ) ∧
        (∫ μ : ℝ, ‖𝓕 (scsWqLog α_q) μ‖) ≤ C_k ∧
        (∀ Ξ : ℝ, 1 ≤ Ξ → (∫ μ in {μ : ℝ | Ξ < |μ|}, ‖𝓕 (scsWqLog α_q) μ‖) ≤ C_k * Ξ ^ (1 - (k : ℝ)))) := by
  have hstep_deriv : ∀ r : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ t₀ w : ℝ, ‖iteratedDeriv r (scsStepSep t₀) w‖ ≤ M := fun r => by
    choose Mb hMb_pos hMb using scsBumpLog_iteratedDeriv_bound
    choose Me hMe_pos hMe using scsExpStep_iteratedDeriv_bound
    let Mmax : ℝ := ∑ j ∈ Finset.range (r + 1), (Mb j + Me j + 1)
    have hMmax_pos : 0 < Mmax := Finset.sum_pos (fun j _ => by linarith [hMb_pos j, hMe_pos j]) ⟨0, Finset.mem_range.mpr (by omega)⟩
    refine ⟨(2 : ℝ) ^ r * Mmax ^ 2, by positivity, fun t₀ w => ?_⟩
    let f1 : ℝ → ℝ := scsBumpLog 4
    let f2 : ℝ → ℝ := fun u => scsExpStep (1 * u + t₀)
    have hf1 : ContDiff ℝ ∞ f1 := scsBumpLog_contDiff 4
    have hf2 : ContDiff ℝ ∞ f2 := scsExpStep_contDiff.comp (by fun_prop)
    have hrew : scsStepSep t₀ = fun u => ((f1 u * f2 u : ℝ) : ℂ) := by
      funext u; unfold scsStepSep; dsimp only [f1, f2]; congr 3; ring
    rw [hrew, iteratedDeriv_ofReal_smooth r (hf1.mul hf2), Complex.norm_real, Real.norm_eq_abs,
      show iteratedDeriv r (fun u => f1 u * f2 u) w = iteratedDeriv r (f1 * f2) w from rfl,
      iteratedDeriv_mul (n := r) (x := w)
        (hf1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (hf2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
    calc |∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * iteratedDeriv j f1 w * iteratedDeriv (r - j) f2 w|
        ≤ ∑ j ∈ Finset.range (r + 1), |(r.choose j : ℝ) * iteratedDeriv j f1 w * iteratedDeriv (r - j) f2 w| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * Mmax ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hmem2 : r - j ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
          have hb1 : |iteratedDeriv j f1 w| ≤ Mmax :=
            (hMb j 4 w).trans (by
              have := Finset.single_le_sum (f := fun i => Mb i + Me i + 1) (fun i _ => by linarith [hMb_pos i, hMe_pos i]) hj
              linarith [hMe_pos j])
          have hb2 : |iteratedDeriv (r - j) f2 w| ≤ Mmax := by
            dsimp only [f2]
            rw [iteratedDeriv_comp_affine_smooth (r - j) scsExpStep_contDiff, one_pow, one_mul]
            exact (hMe (r - j) _).trans (by
              have := Finset.single_le_sum (f := fun i => Mb i + Me i + 1) (fun i _ => by linarith [hMb_pos i, hMe_pos i]) hmem2
              linarith [hMb_pos (r - j)])
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc, sq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hb1 hb2 (abs_nonneg _) hMmax_pos.le) (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ r * Mmax ^ 2 := by rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose r
  have hdyad_supp : ∀ s ∉ Set.Icc (-1 : ℝ) 1, scsDyadLog s = 0 := fun s hs => by
    unfold scsDyadLog
    simp only [Set.mem_Icc, not_and_or, not_le] at hs
    have hlog2 : Real.log 2 < 1 := by
      have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
        _ = 1 := Real.log_exp 1
    rcases hs with hlo | hhi
    · have hexp : Real.exp s ≤ 1 / 2 := by
        calc Real.exp s ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
          _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
      rw [scsDyadW0_zero_of_le_half hexp, Complex.ofReal_zero]
    · have hexp : 2 ≤ Real.exp s := by
        calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith)
      rw [scsDyadW0_zero_of_two_le hexp, Complex.ofReal_zero]
  have hdyad_smooth : ContDiff ℝ ∞ scsDyadLog :=
    Complex.ofRealCLM.contDiff.comp (scsDyadW0_contDiff.comp Real.contDiff_exp)
  have hdyad_deriv : ∀ r : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, ‖iteratedDeriv r scsDyadLog s‖ ≤ M := fun r => by
    have hcont : Continuous (fun s => ‖iteratedDeriv r scsDyadLog s‖) :=
      (hdyad_smooth.continuous_iteratedDeriv r (WithTop.coe_le_coe.mpr le_top)).norm
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M₀ 1 + 1, by positivity, fun s => ?_⟩
    by_cases hs : s ∈ Set.Icc (-2 : ℝ) 2
    · have h1 := hM₀ s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (by linarith [le_max_left M₀ 1])
    · have hev : scsDyadLog =ᶠ[𝓝 s] fun _ => (0 : ℂ) := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hs
        rcases hs with hlo | hhi
        · filter_upwards [Iio_mem_nhds (by linarith : s < -1)] with u hu
          exact hdyad_supp u (fun h => not_lt.mpr h.1 hu)
        · filter_upwards [Ioi_mem_nhds (by linarith : 1 < s)] with u hu
          exact hdyad_supp u (fun h => not_lt.mpr h.2 hu)
      rw [hev.iteratedDeriv_eq]
      have h0 : ∀ m : ℕ, ∀ x : ℝ, iteratedDeriv m (fun _ : ℝ => (0 : ℂ)) x = 0 := fun m => by
        induction m with
        | zero => intro x; simp
        | succ m ihm => intro x; rw [iteratedDeriv_succ, show iteratedDeriv m (fun _ : ℝ => (0 : ℂ)) = fun _ => 0 from funext ihm, deriv_const]
      rw [h0 r s, norm_zero]; positivity
  have hwq_supp : ∀ α_q s, s ∉ Set.Icc (-1 : ℝ) 1 → scsWqLog α_q s = 0 := fun α_q s hs => by
    unfold scsWqLog
    have h0 : scsDyadW0 (Real.exp s) = 0 := by
      have := hdyad_supp s hs; unfold scsDyadLog at this; exact_mod_cast this
    rw [h0, zero_mul, Complex.ofReal_zero]
  have hwq_deriv : ∀ r : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ α_q : ℝ, 0 ≤ α_q → α_q ≤ 1 → ∀ s : ℝ,
      ‖iteratedDeriv r (scsWqLog α_q) s‖ ≤ M := fun r => by
    choose Md hMd_pos hMd using hdyad_deriv
    choose Me hMe_pos hMe using scsExpStep_iteratedDeriv_bound
    let Mmax : ℝ := ∑ j ∈ Finset.range (r + 1), (Md j + Me j + 2)
    have hMmax_pos : 0 < Mmax := Finset.sum_pos (fun j _ => by linarith [hMd_pos j, hMe_pos j]) ⟨0, Finset.mem_range.mpr (by omega)⟩
    refine ⟨(2 : ℝ) ^ r * Mmax ^ 2, by positivity, fun α_q hα0 hα1 s => ?_⟩
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · have heq : scsWqLog 0 = scsDyadLog := by
        funext u; unfold scsWqLog scsDyadLog
        rw [zero_mul, scsHypW_one_of_le_quarter (by norm_num), mul_one]
      rw [heq]
      have hmem : r ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun i => Md i + Me i + 2) (fun i _ => by linarith [hMd_pos i, hMe_pos i]) hmem
      have h1 : 1 ≤ Mmax := by
        have := Finset.single_le_sum (f := fun i => Md i + Me i + 2) (fun i _ => by linarith [hMd_pos i, hMe_pos i])
          (Finset.mem_range.mpr (Nat.zero_lt_succ r))
        linarith [hMd_pos 0, hMe_pos 0]
      have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have hmd : ‖iteratedDeriv r scsDyadLog s‖ ≤ Mmax := (hMd r s).trans (by linarith [hMe_pos r])
      calc ‖iteratedDeriv r scsDyadLog s‖ ≤ Mmax := hmd
        _ ≤ Mmax * Mmax := le_mul_of_one_le_right hMmax_pos.le h1
        _ = 1 * Mmax ^ 2 := by ring
        _ ≤ (2 : ℝ) ^ r * Mmax ^ 2 := mul_le_mul_of_nonneg_right h2r (sq_nonneg _)
    · let t_α : ℝ := Real.log (2 * α_q)
      have hhyp_eq : (fun u : ℝ => scsHypW (α_q * Real.exp u)) = fun u => 1 - scsExpStep (1 * u + t_α) := by
        funext u; unfold scsHypW scsExpStep
        congr 2; rw [one_mul, Real.exp_add, Real.exp_log (by positivity)]; ring
      let f1 : ℝ → ℝ := fun u => scsDyadW0 (Real.exp u)
      let f2 : ℝ → ℝ := fun u => 1 - scsExpStep (1 * u + t_α)
      have hf1 : ContDiff ℝ ∞ f1 := scsDyadW0_contDiff.comp Real.contDiff_exp
      have hf2 : ContDiff ℝ ∞ f2 := contDiff_const.sub (scsExpStep_contDiff.comp (by fun_prop))
      have hrew : scsWqLog α_q = fun u => ((f1 u * f2 u : ℝ) : ℂ) := by
        funext u; unfold scsWqLog; dsimp only [f1, f2]; rw [← congrFun hhyp_eq u]
      rw [hrew, iteratedDeriv_ofReal_smooth r (hf1.mul hf2), Complex.norm_real, Real.norm_eq_abs,
        show iteratedDeriv r (fun u => f1 u * f2 u) s = iteratedDeriv r (f1 * f2) s from rfl,
        iteratedDeriv_mul (n := r) (x := s)
          (hf1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          (hf2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
      calc |∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * iteratedDeriv j f1 s * iteratedDeriv (r - j) f2 s|
          ≤ ∑ j ∈ Finset.range (r + 1), |(r.choose j : ℝ) * iteratedDeriv j f1 s * iteratedDeriv (r - j) f2 s| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * Mmax ^ 2 := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hmem2 : r - j ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
            have hb1 : |iteratedDeriv j f1 s| ≤ Mmax := by
              have h1 := hMd j s
              rw [show scsDyadLog = fun u => (f1 u : ℂ) from rfl, iteratedDeriv_ofReal_smooth j hf1,
                Complex.norm_real, Real.norm_eq_abs] at h1
              have := Finset.single_le_sum (f := fun i => Md i + Me i + 2) (fun i _ => by linarith [hMd_pos i, hMe_pos i]) hj
              linarith [hMe_pos j]
            have hb2 : |iteratedDeriv (r - j) f2 s| ≤ Mmax := by
              have hle := Finset.single_le_sum (f := fun i => Md i + Me i + 2) (fun i _ => by linarith [hMd_pos i, hMe_pos i]) hmem2
              rcases eq_or_ne (r - j) 0 with h0 | hne
              · rw [h0, iteratedDeriv_zero]
                have habs : |f2 s| ≤ 1 := by
                  dsimp only [f2]; rw [abs_le]
                  constructor <;> linarith [scsExpStep_nonneg (1 * s + t_α), scsExpStep_le_one (1 * s + t_α)]
                linarith [hMd_pos (r - j), hMe_pos (r - j)]
              · dsimp only [f2]
                have hcomp : ContDiff ℝ ∞ (fun u : ℝ => scsExpStep (1 * u + t_α)) :=
                  scsExpStep_contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
                rw [iteratedDeriv_one_sub_smooth hne hcomp,
                  abs_neg, iteratedDeriv_comp_affine_smooth (r - j) scsExpStep_contDiff, one_pow, one_mul]
                exact (hMe (r - j) _).trans (by linarith [hMd_pos (r - j)])
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc, sq]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hb1 hb2 (abs_nonneg _) hMmax_pos.le) (Nat.cast_nonneg _)
        _ = (2 : ℝ) ^ r * Mmax ^ 2 := by rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose r
  obtain ⟨Ms0, hMs0_pos, hMs0⟩ := hstep_deriv 0
  obtain ⟨Ms2, hMs2_pos, hMs2⟩ := hstep_deriv 2
  obtain ⟨Msk, hMsk_pos, hMsk⟩ := hstep_deriv k
  obtain ⟨Md0, hMd0_pos, hMd0⟩ := hdyad_deriv 0
  obtain ⟨Md2, hMd2_pos, hMd2⟩ := hdyad_deriv 2
  obtain ⟨Mdk, hMdk_pos, hMdk⟩ := hdyad_deriv k
  obtain ⟨Mq0, hMq0_pos, hMq0⟩ := hwq_deriv 0
  obtain ⟨Mq2, hMq2_pos, hMq2⟩ := hwq_deriv 2
  obtain ⟨Mqk, hMqk_pos, hMqk⟩ := hwq_deriv k
  have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpi2 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpik : (1 : ℝ) ≤ (2 * Real.pi) ^ k := one_le_pow₀ (by linarith [Real.pi_gt_three])
  let C_k : ℝ := 20 * (Ms0 + Ms2 + Msk + Md0 + Md2 + Mdk + Mq0 + Mq2 + Mqk + 1)
  have hCk_pos : 0 < C_k := by positivity
  refine ⟨C_k, hCk_pos, ?_, ?_, ?_⟩
  · intro t₀
    have hsm : ContDiff ℝ k (scsStepSep t₀) :=
      (Complex.ofRealCLM.contDiff.comp ((scsBumpLog_contDiff 4).mul (scsExpStep_contDiff.comp (by fun_prop)))).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hsupp : ∀ w ∉ Set.Icc (-5 : ℝ) 5, scsStepSep t₀ w = 0 := fun w hw => by
      unfold scsStepSep
      rw [scsBumpLog_eq_zero_of_not_mem (R := 4) (by convert hw using 2 <;> norm_num), zero_mul, Complex.ofReal_zero]
    have h4 := scs_fourier_L1_and_tail (a := -5) (b := 5) (by norm_num) hk hMs0_pos.le hMs2_pos.le hMsk_pos.le
      hsm hsupp (hMs0 t₀) (hMs2 t₀) (hMsk t₀)
    refine ⟨h4.1, fun w hw => ?_, ?_, fun Ξ hΞ => ?_⟩
    · have h1 := h4.2.1 w
      unfold scsStepSep at h1
      rw [scsBumpLog_eq_one hw.1 hw.2, one_mul] at h1
      exact h1
    · refine h4.2.2.1.trans ?_
      have hdiv : Ms2 / (2 * Real.pi) ^ 2 ≤ Ms2 := div_le_self hMs2_pos.le hpi2
      dsimp only [C_k]; nlinarith
    · refine (h4.2.2.2 Ξ hΞ).trans ?_
      have hrpow : (Ξ ^ ((k : ℝ) - 1))⁻¹ = Ξ ^ (1 - (k : ℝ)) := by
        rw [← Real.rpow_neg (by linarith : (0 : ℝ) ≤ Ξ)]; congr 1; ring
      have hden : (1 : ℝ) ≤ (2 * Real.pi) ^ k * ((k : ℝ) - 1) := one_le_mul_of_one_le_of_one_le hpik hk1
      calc 2 * (5 - -5) * Msk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1) * Ξ ^ ((k : ℝ) - 1))
          = (20 * Msk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1))) * Ξ ^ (1 - (k : ℝ)) := by
              rw [← hrpow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
        _ ≤ (20 * Msk) * Ξ ^ (1 - (k : ℝ)) :=
              mul_le_mul_of_nonneg_right (div_le_self (by positivity) hden) (by positivity)
        _ ≤ C_k * Ξ ^ (1 - (k : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity); dsimp only [C_k]; linarith
  · have h4 := scs_fourier_L1_and_tail (a := -1) (b := 1) (by norm_num) hk hMd0_pos.le hMd2_pos.le hMdk_pos.le
      (hdyad_smooth.of_le (WithTop.coe_le_coe.mpr le_top)) hdyad_supp hMd0 hMd2 hMdk
    refine ⟨h4.1, h4.2.1, ?_, fun Ξ hΞ => ?_⟩
    · refine h4.2.2.1.trans ?_
      have hdiv : Md2 / (2 * Real.pi) ^ 2 ≤ Md2 := div_le_self hMd2_pos.le hpi2
      dsimp only [C_k]; nlinarith
    · refine (h4.2.2.2 Ξ hΞ).trans ?_
      have hrpow : (Ξ ^ ((k : ℝ) - 1))⁻¹ = Ξ ^ (1 - (k : ℝ)) := by
        rw [← Real.rpow_neg (by linarith : (0 : ℝ) ≤ Ξ)]; congr 1; ring
      have hden : (1 : ℝ) ≤ (2 * Real.pi) ^ k * ((k : ℝ) - 1) := one_le_mul_of_one_le_of_one_le hpik hk1
      calc 2 * (1 - -1) * Mdk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1) * Ξ ^ ((k : ℝ) - 1))
          = (4 * Mdk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1))) * Ξ ^ (1 - (k : ℝ)) := by
              rw [← hrpow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
        _ ≤ (4 * Mdk) * Ξ ^ (1 - (k : ℝ)) :=
              mul_le_mul_of_nonneg_right (div_le_self (by positivity) hden) (by positivity)
        _ ≤ C_k * Ξ ^ (1 - (k : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity); dsimp only [C_k]; linarith
  · intro α_q hα0 hα1
    have hsm : ContDiff ℝ k (scsWqLog α_q) :=
      (Complex.ofRealCLM.contDiff.comp ((scsDyadW0_contDiff.comp Real.contDiff_exp).mul
        (scsHypW_contDiff.comp (contDiff_const.mul Real.contDiff_exp)))).of_le (WithTop.coe_le_coe.mpr le_top)
    have h4 := scs_fourier_L1_and_tail (a := -1) (b := 1) (by norm_num) hk hMq0_pos.le hMq2_pos.le hMqk_pos.le
      hsm (hwq_supp α_q) (hMq0 α_q hα0 hα1) (hMq2 α_q hα0 hα1) (hMqk α_q hα0 hα1)
    refine ⟨h4.1, h4.2.1, ?_, fun Ξ hΞ => ?_⟩
    · refine h4.2.2.1.trans ?_
      have hdiv : Mq2 / (2 * Real.pi) ^ 2 ≤ Mq2 := div_le_self hMq2_pos.le hpi2
      dsimp only [C_k]; nlinarith
    · refine (h4.2.2.2 Ξ hΞ).trans ?_
      have hrpow : (Ξ ^ ((k : ℝ) - 1))⁻¹ = Ξ ^ (1 - (k : ℝ)) := by
        rw [← Real.rpow_neg (by linarith : (0 : ℝ) ≤ Ξ)]; congr 1; ring
      have hden : (1 : ℝ) ≤ (2 * Real.pi) ^ k * ((k : ℝ) - 1) := one_le_mul_of_one_le_of_one_le hpik hk1
      calc 2 * (1 - -1) * Mqk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1) * Ξ ^ ((k : ℝ) - 1))
          = (4 * Mqk / ((2 * Real.pi) ^ k * ((k : ℝ) - 1))) * Ξ ^ (1 - (k : ℝ)) := by
              rw [← hrpow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
        _ ≤ (4 * Mqk) * Ξ ^ (1 - (k : ℝ)) :=
              mul_le_mul_of_nonneg_right (div_le_self (by positivity) hden) (by positivity)
        _ ≤ C_k * Ξ ^ (1 - (k : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity); dsimp only [C_k]; linarith

end Bfi47Scs
