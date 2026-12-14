import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS2PoissonCoreFI

/-!
# Type II Dispersion S2 2D Poisson: Order-8 Derivative Bounds and Polar Integral Sandwich

Provides the analytic test-function estimates for `s2PhiLo` and `s2PhiHi` defined in
`TypeIIDispersionS2PoissonCoreFI`:
1. Uniform derivative bounds for `safeInvSqrt`, `stepCinfLo`, and `stepCinfHi`.
2. Order-8 directional derivative bounds `s2Phi_deriv8_bounds` along the sheared
   anisotropic coordinates `(v, α_r * v + u)`, yielding `s2Phi_fourier_decay8`.
3. Exact 2D Jacobian change of variables (`wMap`) + polar coordinate integration,
   yielding `s2Phi_integral_sandwich_and_gap`:
   - `∬ s2PhiLo ≤ (|Δ| / (4 * 4^k)) * radIntegral M₀ M₁ * polarDispKernel δ_ang z₁ z₂ ≤ ∬ s2PhiHi`,
   - `∬ s2PhiHi - ∬ s2PhiLo ≤ 256 * (|Δ| / 4^k) * (η / δ_ang) * √(M₁ / D₀)`,
   - `∬ s2PhiHi ≤ 16 * (|Δ| / 4^k) * (1 / δ_ang) * √(M₁ / D₀)`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Uniform Derivative Bounds for `safeInvSqrt`, `stepCinfLo`, `stepCinfHi` -/

private lemma iteratedDeriv_zero_fun (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) x = 0 := by
  change iteratedDeriv n (0 : ℝ → ℝ) x = 0
  exact iteratedDeriv_const_zero (𝕜 := ℝ) (F := ℝ)

private lemma iteratedDeriv_const_eq_zero (n : ℕ) (c x : ℝ) (hn : 1 ≤ n) :
    iteratedDeriv n (fun _ : ℝ => c) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [iteratedDeriv_succ', show deriv (fun _ : ℝ => c) = fun _ => 0 by ext; simp]
  exact iteratedDeriv_zero_fun m x

private lemma iteratedDeriv_comp_const_mul (n : ℕ) (f : ℝ → ℝ) (a x : ℝ) :
    iteratedDeriv n (fun t => f (a * t)) x = a ^ n * iteratedDeriv n f (a * x) := by
  induction n generalizing f x with
  | zero => simp
  | succ m ih =>
    have h1 : iteratedDeriv (m + 1) (fun t => f (a * t)) x =
        deriv (fun t => iteratedDeriv m (fun s => f (a * s)) t) x := by
      rw [iteratedDeriv_succ]
    rw [h1]
    have hfun : (fun t => iteratedDeriv m (fun s => f (a * s)) t) =
        fun t => a ^ m * iteratedDeriv m f (a * t) := by
      ext t; exact ih f t
    rw [hfun, deriv_const_mul_field]
    have hcomp : deriv (fun t => iteratedDeriv m f (a * t)) x =
        a * deriv (iteratedDeriv m f) (a * x) := by
      by_cases hdm : DifferentiableAt ℝ (iteratedDeriv m f) (a * x)
      · have hlin : HasDerivAt (fun t => a * t) a x := by
          simpa using (hasDerivAt_id x).const_mul a
        have hc := hdm.hasDerivAt.comp x hlin
        have heq : (fun t => iteratedDeriv m f (a * t)) = iteratedDeriv m f ∘ fun t => a * t := rfl
        rw [heq, hc.deriv]; ring
      · by_cases ha0 : a = 0
        · subst ha0; simp
        · have hnd : ¬ DifferentiableAt ℝ (fun t => iteratedDeriv m f (a * t)) x := by
            intro hda
            have hinv : HasDerivAt (fun y => a⁻¹ * y) a⁻¹ (a * x) := by
              simpa using (hasDerivAt_id (a * x)).const_mul a⁻¹
            have hda_at : DifferentiableAt ℝ (fun t => iteratedDeriv m f (a * t)) (a⁻¹ * (a * x)) := by
              rwa [inv_mul_cancel_left₀ ha0]
            have hda' : DifferentiableAt ℝ ((fun t => iteratedDeriv m f (a * t)) ∘ fun y => a⁻¹ * y) (a * x) :=
              hda_at.comp (a * x) hinv.differentiableAt
            have heq : ((fun t => iteratedDeriv m f (a * t)) ∘ fun y => a⁻¹ * y) = iteratedDeriv m f := by
              ext y; simp [mul_inv_cancel_left₀ ha0]
            rw [heq] at hda'
            exact hdm hda'
          rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hdm, mul_zero]
    rw [hcomp, ← iteratedDeriv_succ, pow_succ]; ring

private lemma iteratedDeriv_comp_affine (n : ℕ) (f : ℝ → ℝ) (a b x : ℝ) :
    iteratedDeriv n (fun t => f (a * t + b)) x = a ^ n * iteratedDeriv n f (a * x + b) := by
  have h1 : (fun t => f (a * t + b)) = fun t => (fun y => f (y + b)) (a * t) := rfl
  rw [h1, iteratedDeriv_comp_const_mul n (fun y => f (y + b)) a x]
  have h2 := congrFun (iteratedDeriv_comp_add_const n f b) (a * x)
  rw [h2]

private lemma iteratedDeriv_eq_of_eqOn_open {n : ℕ} {f g : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hfg : Set.EqOn f g U) :
    Set.EqOn (iteratedDeriv n f) (iteratedDeriv n g) U := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hfg
  | succ m ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => ih hy))

private lemma iteratedDeriv_rpow_of_pos (j : ℕ) :
    ∀ α : ℝ, ∃ c : ℝ, ∀ t : ℝ, 0 < t →
      iteratedDeriv j (fun x : ℝ => x ^ α) t = c * t ^ (α - (j : ℝ)) := by
  induction j with
  | zero =>
    intro α; refine ⟨1, fun t _ => by simp⟩
  | succ m ih =>
    intro α
    obtain ⟨c, hc⟩ := ih (α - 1)
    refine ⟨α * c, fun t ht => ?_⟩
    rw [iteratedDeriv_succ']
    have heq : Set.EqOn (deriv (fun x : ℝ => x ^ α)) (fun x : ℝ => α * x ^ (α - 1)) (Set.Ioi 0) := by
      intro y hy
      exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv
    have h1 := iteratedDeriv_eq_of_eqOn_open (n := m) isOpen_Ioi heq ht
    rw [h1, iteratedDeriv_const_mul_field, hc t ht]
    have hexp : α - 1 - (m : ℝ) = α - ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp]; ring

/-- Uniform bound on all derivatives `j ≤ n` of `safeInvSqrt` on all of `ℝ`. -/
lemma exists_safeInvSqrt_deriv_bound (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j ≤ n, ∀ t : ℝ, |iteratedDeriv j safeInvSqrt t| ≤ C := by
  have hbd_each : ∀ j ∈ Finset.range (n + 1), ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, |iteratedDeriv j safeInvSqrt t| ≤ C := by
    intro j _
    have hcd : Continuous (iteratedDeriv j safeInvSqrt) :=
      ((safeInvSqrt_contDiff (j : ℕ∞)).continuous_iteratedDeriv j (by exact_mod_cast le_rfl))
    obtain ⟨C_mid, hC_mid⟩ := (isCompact_Icc (a := (1 : ℝ) / 32) (b := 2)).exists_bound_of_continuousOn
      hcd.continuousOn
    obtain ⟨c_rpow, hc_rpow⟩ := iteratedDeriv_rpow_of_pos j (-(1 : ℝ) / 2)
    refine ⟨max (max (max |C_mid| 4) |c_rpow|) 0, le_max_right _ _, fun t => ?_⟩
    by_cases ht1 : t < 1 / 16
    · have heq_lo : Set.EqOn safeInvSqrt (fun _ => (4 : ℝ)) (Set.Iio (1 / 16)) := by
        intro y hy
        have hy' : y < 1 / 16 := hy
        unfold safeInvSqrt safePos
        rw [stepInf_eq_one_of_ge (by linarith : (1 : ℝ) ≤ 2 - 16 * y)]
        have h16 : y + (1 / 16 - y) * 1 = 1 / 16 := by ring
        rw [h16]; norm_num
      have hder := iteratedDeriv_eq_of_eqOn_open (n := j) isOpen_Iio heq_lo ht1
      rw [hder]
      cases j with
      | zero =>
        simp only [iteratedDeriv_zero, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact (le_max_right |C_mid| 4).trans ((le_max_left _ _).trans (le_max_left _ _))
      | succ m =>
        rw [iteratedDeriv_const_eq_zero (m + 1) 4 t (Nat.succ_pos m), abs_zero]
        exact le_max_right _ _
    · push Not at ht1
      by_cases ht2 : t ≤ 2
      · have hmem : t ∈ Set.Icc ((1 : ℝ) / 32) 2 := ⟨by linarith, ht2⟩
        have h1 := hC_mid t hmem
        rw [Real.norm_eq_abs] at h1
        exact h1.trans ((le_abs_self C_mid).trans
          ((le_max_left |C_mid| 4).trans ((le_max_left _ _).trans (le_max_left _ _))))
      · push Not at ht2
        have heq_hi : Set.EqOn safeInvSqrt (fun y : ℝ => y ^ (-(1 : ℝ) / 2)) (Set.Ioi 1) := by
          intro y hy
          have hy1 : (1 : ℝ) < y := hy
          rw [safeInvSqrt_eq_of_ge (by linarith : (1 : ℝ) / 8 ≤ y)]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith : (0 : ℝ) ≤ y)]
          norm_num
        have ht_gt1 : t ∈ Set.Ioi (1 : ℝ) := by change (1 : ℝ) < t; linarith
        have hder := iteratedDeriv_eq_of_eqOn_open (n := j) isOpen_Ioi heq_hi ht_gt1
        rw [hder, hc_rpow t (by linarith), abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
        have hrp_le : t ^ (-(1 : ℝ) / 2 - (j : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])
        have hmul : |c_rpow| * t ^ (-(1 : ℝ) / 2 - (j : ℝ)) ≤ |c_rpow| := by
          nlinarith [abs_nonneg c_rpow]
        exact hmul.trans ((le_max_right _ _).trans (le_max_left _ _))
  choose Cf hCf_nn hCf_bd using hbd_each
  refine ⟨1 + ∑ j ∈ Finset.range (n + 1), if hj : j ∈ Finset.range (n + 1) then Cf j hj else 0, ?_, fun j hj t => ?_⟩
  · have hnn : 0 ≤ ∑ j ∈ Finset.range (n + 1), if hj : j ∈ Finset.range (n + 1) then Cf j hj else 0 :=
      Finset.sum_nonneg fun i hi => by simp [hi, hCf_nn i hi]
    linarith
  · have hmem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hsingle : Cf j hmem ≤ ∑ i ∈ Finset.range (n + 1), if hi : i ∈ Finset.range (n + 1) then Cf i hi else 0 := by
      have h1 := Finset.single_le_sum (f := fun i => if hi : i ∈ Finset.range (n + 1) then Cf i hi else 0)
        (fun i hi => by simp [hi, hCf_nn i hi]) hmem
      simpa [hmem] using h1
    linarith [hCf_bd j hmem t]

private lemma hermitePoly_iteratedDeriv_bound (j : ℕ) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |iteratedDeriv j hermitePoly u| ≤ 1200 := by
  have h1 : deriv hermitePoly = fun t => 30 * t ^ 4 - 60 * t ^ 3 + 30 * t ^ 2 := by
    ext t
    have hpoly : hermitePoly = ((fun y : ℝ => 6 * y ^ 5) - (fun y : ℝ => 15 * y ^ 4)) + (fun y : ℝ => 10 * y ^ 3) := by
      ext y; unfold hermitePoly; simp [Pi.sub_apply, Pi.add_apply]; ring
    have h5 := (hasDerivAt_pow 5 t).const_mul (6 : ℝ)
    have h4 := (hasDerivAt_pow 4 t).const_mul (15 : ℝ)
    have h3 := (hasDerivAt_pow 3 t).const_mul (10 : ℝ)
    rw [hpoly, ((h5.sub h4).add h3).deriv]; push_cast; ring
  have h2 : deriv (fun t : ℝ => 30 * t ^ 4 - 60 * t ^ 3 + 30 * t ^ 2) =
      fun t => 120 * t ^ 3 - 180 * t ^ 2 + 60 * t := by
    ext t
    have hpoly : (fun t : ℝ => 30 * t ^ 4 - 60 * t ^ 3 + 30 * t ^ 2) =
        ((fun y : ℝ => 30 * y ^ 4) - (fun y : ℝ => 60 * y ^ 3)) + (fun y : ℝ => 30 * y ^ 2) := rfl
    have h4 := (hasDerivAt_pow 4 t).const_mul (30 : ℝ)
    have h3 := (hasDerivAt_pow 3 t).const_mul (60 : ℝ)
    have h2' := (hasDerivAt_pow 2 t).const_mul (30 : ℝ)
    rw [hpoly, ((h4.sub h3).add h2').deriv]; push_cast; ring
  have h3 : deriv (fun t : ℝ => 120 * t ^ 3 - 180 * t ^ 2 + 60 * t) =
      fun t => 360 * t ^ 2 - 360 * t + 60 := by
    ext t
    have hpoly : (fun t : ℝ => 120 * t ^ 3 - 180 * t ^ 2 + 60 * t) =
        ((fun y : ℝ => 120 * y ^ 3) - (fun y : ℝ => 180 * y ^ 2)) + (fun y : ℝ => 60 * id y) := rfl
    have h3' := (hasDerivAt_pow 3 t).const_mul (120 : ℝ)
    have h2' := (hasDerivAt_pow 2 t).const_mul (180 : ℝ)
    have h1' := (hasDerivAt_id t).const_mul (60 : ℝ)
    rw [hpoly, ((h3'.sub h2').add h1').deriv]; push_cast; ring
  have h4 : deriv (fun t : ℝ => 360 * t ^ 2 - 360 * t + 60) = fun t => 720 * t - 360 := by
    ext t
    have hpoly : (fun t : ℝ => 360 * t ^ 2 - 360 * t + 60) =
        ((fun y : ℝ => 360 * y ^ 2) - (fun y : ℝ => 360 * id y)) + (fun _ : ℝ => (60 : ℝ)) := rfl
    have h2' := (hasDerivAt_pow 2 t).const_mul (360 : ℝ)
    have h1' := (hasDerivAt_id t).const_mul (360 : ℝ)
    rw [hpoly, ((h2'.sub h1').add (hasDerivAt_const t (60 : ℝ))).deriv]; push_cast; ring
  have h5 : deriv (fun t : ℝ => 720 * t - 360) = fun _ => (720 : ℝ) := by
    ext t
    have hpoly : (fun t : ℝ => 720 * t - 360) = (fun y : ℝ => 720 * id y) - (fun _ : ℝ => (360 : ℝ)) := rfl
    rw [hpoly, (((hasDerivAt_id t).const_mul (720 : ℝ)).sub (hasDerivAt_const t (360 : ℝ))).deriv]; ring
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u ≤ 1 := hu.2
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 := by nlinarith
  have hu4 : u ^ 4 ≤ 1 := by nlinarith
  have hu5 : u ^ 5 ≤ 1 := by nlinarith
  match j with
  | 0 =>
    rw [iteratedDeriv_zero]; unfold hermitePoly
    rw [abs_le]; constructor <;> nlinarith
  | 1 =>
    rw [iteratedDeriv_one, h1]
    rw [abs_le]; constructor <;> nlinarith
  | 2 =>
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2]
    rw [abs_le]; constructor <;> nlinarith
  | 3 =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, h2, h3]
    rw [abs_le]; constructor <;> nlinarith
  | 4 =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, h2, h3, h4]
    rw [abs_le]; constructor <;> nlinarith
  | 5 =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
        iteratedDeriv_one, h1, h2, h3, h4, h5]
    norm_num
  | m + 6 =>
    have h6 : iteratedDeriv 5 hermitePoly = fun _ => (720 : ℝ) := by
      ext t
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
          iteratedDeriv_one, h1, h2, h3, h4, h5]
    have hsucc : iteratedDeriv (m + 6) hermitePoly = iteratedDeriv (m + 1) (iteratedDeriv 5 hermitePoly) := by
      induction m with
      | zero => simp [iteratedDeriv_succ]
      | succ k ihk => rw [show k + 1 + 6 = (k + 6) + 1 by omega, iteratedDeriv_succ, ihk, ← iteratedDeriv_succ]
    rw [hsucc, h6, iteratedDeriv_const_eq_zero (m + 1) 720 u (Nat.succ_pos m), abs_zero]
    norm_num

/-- Uniform derivative bound `|iteratedDeriv j (stepCinfLo η) u| ≤ C / η^j` and similarly for `stepCinfHi` for `j ≤ 8`. -/
lemma exists_stepCinf_deriv_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (η : ℝ), 0 < η → η ≤ 1 / 8 →
      ∀ j ≤ 8, ∀ u : ℝ,
        |iteratedDeriv j (stepCinfLo η) u| ≤ C / η ^ j ∧
        |iteratedDeriv j (stepCinfHi η) u| ≤ C / η ^ j := by
  obtain ⟨Cs, hCs_pos, hCs_bd⟩ := exists_stepInf_deriv_bound
  let n : ℕ := 8
  let C1 : ℝ := max Cs 1
  have hC1_ge : 1 ≤ C1 := le_max_right _ _
  have hC1_s : ∀ j ≤ n, ∀ t : ℝ, |iteratedDeriv j stepInf t| ≤ C1 := fun j hj t =>
    (hCs_bd j hj t).trans (le_max_left _ _)
  let C_lo : ℝ := (2 : ℝ) ^ n * C1 * ((2 : ℝ) ^ n * (2 * C1) * 1200 + C1) + 1
  let C_hi : ℝ := (2 : ℝ) ^ n * C1 * (1 + C_lo) + C_lo
  refine ⟨max C_lo C_hi, ?_, fun η hη hη8 j hj u => ?_⟩
  · have hClo_ge : 1 ≤ C_lo := by
      have : 0 ≤ (2 : ℝ) ^ n * C1 * ((2 : ℝ) ^ n * (2 * C1) * 1200 + C1) := by positivity
      linarith
    exact hClo_ge.trans (le_max_left _ _)
  · have hη_le1 : η ≤ 1 := by linarith
    have hinv_ge1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη_le1
    have hstep_aff : ∀ (c : ℝ) (i : ℕ), i ≤ n → ∀ y : ℝ,
        |iteratedDeriv i (fun t => stepInf ((t - c) / η)) y| ≤ C1 / η ^ i := by
      intro c i hi y
      have hrew : (fun t => stepInf ((t - c) / η)) = fun t => stepInf (η⁻¹ * t + (-c / η)) := by
        ext t; congr 1; ring
      rw [hrew, iteratedDeriv_comp_affine i stepInf η⁻¹ (-c / η) y, abs_mul,
          abs_of_pos (pow_pos (inv_pos.mpr hη) i), inv_pow, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hC1_s i hi _) (pow_nonneg hη.le i)
    have hlo_all : ∀ i ≤ n, ∀ y : ℝ, |iteratedDeriv i (stepCinfLo η) y| ≤ C_lo / η ^ i := by
      intro i hi y
      by_cases hy0 : y < 0
      · have hzero : Set.EqOn (stepCinfLo η) (fun _ => (0 : ℝ)) (Set.Iio (η / 2)) := by
          intro t ht
          have ht' : t < η / 2 := ht
          exact stepCinfLo_eq_zero_of_le hη (by linarith : t ≤ η)
        have hder := iteratedDeriv_eq_of_eqOn_open (n := i) isOpen_Iio hzero (show y < η / 2 by linarith)
        rw [hder, iteratedDeriv_zero_fun, abs_zero]
        positivity
      · push Not at hy0
        by_cases hy1 : 1 < y
        · have hconst : Set.EqOn (stepCinfLo η) (fun _ => hermitePoly (1 - 2 * η)) (Set.Ioi (1 - η / 2)) := by
            intro t ht
            have ht' : 1 - η / 2 < t := ht
            unfold stepCinfLo
            rw [stepInf_eq_one_of_ge (by rw [le_div_iff₀ hη]; linarith),
                stepInf_eq_one_of_ge (by rw [le_div_iff₀ hη]; linarith)]
            ring
          have hder := iteratedDeriv_eq_of_eqOn_open (n := i) isOpen_Ioi hconst (show 1 - η / 2 < y by linarith)
          rw [hder]
          cases i with
          | zero =>
            rw [iteratedDeriv_zero, pow_zero, div_one]
            have hnn := hermitePoly_nonneg (by linarith : 0 ≤ 1 - 2 * η) (by linarith)
            have hle := hermitePoly_le_one (by linarith : 0 ≤ 1 - 2 * η) (by linarith)
            rw [abs_of_nonneg hnn]
            have : 1 ≤ C_lo := by
              have : 0 ≤ (2 : ℝ) ^ n * C1 * ((2 : ℝ) ^ n * (2 * C1) * 1200 + C1) := by positivity
              linarith
            linarith
          | succ m =>
            rw [iteratedDeriv_const_eq_zero (m + 1) _ y (Nat.succ_pos m), abs_zero]
            positivity
        · push Not at hy1
          -- `y ∈ [0, 1]`, apply `iteratedDeriv_mul_bound`
          have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy0, hy1⟩
          set s1 : ℝ → ℝ := fun t => stepInf ((t - η) / η)
          set s2 : ℝ → ℝ := fun t => stepInf ((t - (1 - 2 * η)) / η)
          have hs1_cd : ContDiff ℝ i s1 :=
            (stepInf_contDiff (i : ℕ∞)).comp ((contDiff_id.sub contDiff_const).div_const η)
          have hs2_cd : ContDiff ℝ i s2 :=
            (stepInf_contDiff (i : ℕ∞)).comp ((contDiff_id.sub contDiff_const).div_const η)
          have hp_cd : ContDiff ℝ i hermitePoly := by unfold hermitePoly; fun_prop
          have h1ms2_cd : ContDiff ℝ i (fun t => 1 - s2 t) := contDiff_const.sub hs2_cd
          have h1ms2_bd : ∀ k ≤ i, |iteratedDeriv k (fun t => 1 - s2 t) y| ≤ (2 * C1) / η ^ k := by
            intro k hk
            cases k with
            | zero =>
              rw [iteratedDeriv_zero, pow_zero, div_one]
              have h0 := stepInf_nonneg ((y - (1 - 2 * η)) / η)
              have h1 := stepInf_le_one ((y - (1 - 2 * η)) / η)
              rw [abs_of_nonneg (by linarith)]; linarith
            | succ m =>
              have hsub : iteratedDeriv (m + 1) (fun t => (1 : ℝ) - s2 t) y =
                  -iteratedDeriv (m + 1) s2 y := by
                have h1 : (fun t => (1 : ℝ) - s2 t) = (fun _ => (1 : ℝ)) - s2 := rfl
                rw [h1, iteratedDeriv_sub (contDiff_const.contDiffAt.of_le le_rfl)
                    ((hs2_cd.of_le (by exact_mod_cast hk)).contDiffAt.of_le le_rfl),
                    iteratedDeriv_const_eq_zero (m + 1) 1 y (Nat.succ_pos m), zero_sub]
              rw [hsub, abs_neg]
              have h2 := hstep_aff (1 - 2 * η) (m + 1) (hk.trans hi) y
              have hnn : 0 ≤ C1 / η ^ (m + 1) := by positivity
              have hrew : (2 * C1) / η ^ (m + 1) = 2 * (C1 / η ^ (m + 1)) := by ring
              rw [hrew]; linarith
          have hp_bd : ∀ k ≤ i, |iteratedDeriv k hermitePoly y| ≤ 1200 / η ^ k := by
            intro k _
            have h1 := hermitePoly_iteratedDeriv_bound k y hyIcc
            have hpow_le : η ^ k ≤ 1 := pow_le_one₀ hη.le hη_le1
            have hdiv : (1200 : ℝ) ≤ 1200 / η ^ k := by
              rw [le_div_iff₀ (pow_pos hη k)]; nlinarith
            exact h1.trans hdiv
          have hterm1 : ∀ k ≤ i, |iteratedDeriv k (fun t => (1 - s2 t) * hermitePoly t) y| ≤
              ((2 : ℝ) ^ n * (2 * C1) * 1200) / η ^ k := by
            intro k hk
            have hm' : |iteratedDeriv k (fun t => (1 - s2 t) * hermitePoly t) y| ≤
                (2 : ℝ) ^ k * ((2 * C1) / η ^ k) * 1200 := by
              have hprod : (fun t => (1 - s2 t) * hermitePoly t) = (fun t => 1 - s2 t) * hermitePoly := rfl
              rw [hprod, iteratedDeriv_mul ((h1ms2_cd.of_le (by exact_mod_cast hk)).contDiffAt.of_le le_rfl)
                  ((hp_cd.of_le (by exact_mod_cast hk)).contDiffAt.of_le le_rfl)]
              calc |∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * iteratedDeriv m (fun t => 1 - s2 t) y *
                      iteratedDeriv (k - m) hermitePoly y|
                  ≤ ∑ m ∈ Finset.range (k + 1), |(k.choose m : ℝ) * iteratedDeriv m (fun t => 1 - s2 t) y *
                      iteratedDeriv (k - m) hermitePoly y| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * (((2 * C1) / η ^ k) * 1200) := by
                    refine Finset.sum_le_sum fun m hm => ?_
                    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
                    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
                    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                    have h1 := (h1ms2_bd m (hmk.trans hk)).trans
                      (div_le_div_of_nonneg_left (by positivity) (pow_pos hη k) (pow_le_pow_of_le_one hη.le hη_le1 hmk))
                    exact mul_le_mul h1 (hermitePoly_iteratedDeriv_bound (k - m) y hyIcc) (abs_nonneg _) (by positivity)
                _ = (2 : ℝ) ^ k * ((2 * C1) / η ^ k) * 1200 := by
                    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; ring
            have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (hk.trans hi)
            calc |iteratedDeriv k (fun t => (1 - s2 t) * hermitePoly t) y|
                ≤ (2 : ℝ) ^ k * ((2 * C1) / η ^ k) * 1200 := hm'
              _ = (2 : ℝ) ^ k * ((2 * C1) * 1200 / η ^ k) := by ring
              _ ≤ (2 : ℝ) ^ n * ((2 * C1) * 1200 / η ^ k) :=
                  mul_le_mul_of_nonneg_right h2k (by positivity)
              _ = ((2 : ℝ) ^ n * (2 * C1) * 1200) / η ^ k := by ring
          have hterm2 : ∀ k ≤ i, |iteratedDeriv k (fun t => s2 t * hermitePoly (1 - 2 * η)) y| ≤ C1 / η ^ k := by
            intro k hk
            have hrew : (fun t => s2 t * hermitePoly (1 - 2 * η)) =
                fun t => hermitePoly (1 - 2 * η) * s2 t := by ext t; ring
            rw [hrew, iteratedDeriv_const_mul_field, abs_mul]
            have hhp_nn := hermitePoly_nonneg (by linarith : 0 ≤ 1 - 2 * η) (by linarith)
            have hhp_le := hermitePoly_le_one (by linarith : 0 ≤ 1 - 2 * η) (by linarith)
            rw [abs_of_nonneg hhp_nn]
            have hs := hstep_aff (1 - 2 * η) k (hk.trans hi) y
            calc hermitePoly (1 - 2 * η) * |iteratedDeriv k s2 y|
                ≤ 1 * (C1 / η ^ k) := mul_le_mul hhp_le hs (abs_nonneg _) zero_le_one
              _ = C1 / η ^ k := one_mul _
          have hsum_cd : ContDiff ℝ i (fun t => (1 - s2 t) * hermitePoly t + s2 t * hermitePoly (1 - 2 * η)) :=
            (h1ms2_cd.mul hp_cd).add (hs2_cd.mul contDiff_const)
          have hsum_bd : ∀ k ≤ i, |iteratedDeriv k (fun t => (1 - s2 t) * hermitePoly t + s2 t * hermitePoly (1 - 2 * η)) y| ≤
              ((2 : ℝ) ^ n * (2 * C1) * 1200 + C1) / η ^ k := by
            intro k hk
            have hadd : (fun t => (1 - s2 t) * hermitePoly t + s2 t * hermitePoly (1 - 2 * η)) =
                (fun t => (1 - s2 t) * hermitePoly t) + (fun t => s2 t * hermitePoly (1 - 2 * η)) := rfl
            rw [hadd, iteratedDeriv_add (((h1ms2_cd.mul hp_cd).of_le (by exact_mod_cast hk)).contDiffAt.of_le le_rfl)
                (((hs2_cd.mul contDiff_const).of_le (by exact_mod_cast hk)).contDiffAt.of_le le_rfl)]
            calc _ ≤ |iteratedDeriv k (fun t => (1 - s2 t) * hermitePoly t) y| +
                      |iteratedDeriv k (fun t => s2 t * hermitePoly (1 - 2 * η)) y| := abs_add_le _ _
              _ ≤ ((2 : ℝ) ^ n * (2 * C1) * 1200) / η ^ k + C1 / η ^ k := by
                  linarith [hterm1 k hk, hterm2 k hk]
              _ = ((2 : ℝ) ^ n * (2 * C1) * 1200 + C1) / η ^ k := by ring
          -- Note: `iteratedDeriv_mul_bound` on `s1 * sum` uses `A_m * B_{i-m} ≤ (C1/η^m) * (M/η^{i-m}) = C1*M/η^i`!
          -- So do the Leibniz sum directly in 6 lines to keep `η^i` exact (not `η^{2i}`)!
          have hstep_eq : stepCinfLo η = s1 * (fun t => (1 - s2 t) * hermitePoly t + s2 t * hermitePoly (1 - 2 * η)) := by
            ext t; unfold stepCinfLo; rfl
          rw [hstep_eq, iteratedDeriv_mul (hs1_cd.contDiffAt.of_le le_rfl) (hsum_cd.contDiffAt.of_le le_rfl)]
          calc |∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * iteratedDeriv k s1 y *
                  iteratedDeriv (i - k) (fun t => (1 - s2 t) * hermitePoly t + s2 t * hermitePoly (1 - 2 * η)) y|
              ≤ ∑ k ∈ Finset.range (i + 1), |(i.choose k : ℝ) * iteratedDeriv k s1 y *
                  iteratedDeriv (i - k) (fun t => (1 - s2 t) * hermitePoly t + s2 t * hermitePoly (1 - 2 * η)) y| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) *
                  ((C1 * ((2 : ℝ) ^ n * (2 * C1) * 1200 + C1)) / η ^ i) := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                have h1 := hstep_aff η k (hki.trans hi) y
                have h2 := hsum_bd (i - k) (Nat.sub_le i k)
                have hprod : |iteratedDeriv k s1 y| *
                    |iteratedDeriv (i - k) (fun t => (1 - s2 t) * hermitePoly t + s2 t * hermitePoly (1 - 2 * η)) y| ≤
                    (C1 * ((2 : ℝ) ^ n * (2 * C1) * 1200 + C1)) / η ^ i := by
                  calc _ ≤ (C1 / η ^ k) * (((2 : ℝ) ^ n * (2 * C1) * 1200 + C1) / η ^ (i - k)) :=
                        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
                    _ = (C1 * ((2 : ℝ) ^ n * (2 * C1) * 1200 + C1)) / (η ^ k * η ^ (i - k)) := by ring
                    _ = (C1 * ((2 : ℝ) ^ n * (2 * C1) * 1200 + C1)) / η ^ i := by
                        rw [← pow_add, Nat.add_sub_of_le hki]
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
            _ = (2 : ℝ) ^ i * ((C1 * ((2 : ℝ) ^ n * (2 * C1) * 1200 + C1)) / η ^ i) := by
                rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
            _ ≤ (2 : ℝ) ^ n * ((C1 * ((2 : ℝ) ^ n * (2 * C1) * 1200 + C1)) / η ^ i) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
            _ ≤ C_lo / η ^ i := by
                have hle : (2 : ℝ) ^ n * C1 * ((2 : ℝ) ^ n * (2 * C1) * 1200 + C1) ≤ C_lo := by
                  dsimp only [C_lo]; linarith
                calc (2 : ℝ) ^ n * ((C1 * ((2 : ℝ) ^ n * (2 * C1) * 1200 + C1)) / η ^ i)
                    = ((2 : ℝ) ^ n * C1 * ((2 : ℝ) ^ n * (2 * C1) * 1200 + C1)) / η ^ i := by ring
                  _ ≤ C_lo / η ^ i := div_le_div_of_nonneg_right hle (pow_nonneg hη.le i)
    refine ⟨(hlo_all j hj u).trans (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hη.le j)), ?_⟩
    -- Now bound `stepCinfHi η u = stepInf ((u + η) / η) * (1 - stepCinfLo η (1 - u))` by Leibniz rule
    set r1 : ℝ → ℝ := fun t => stepInf ((t + η) / η)
    set r2 : ℝ → ℝ := fun t => 1 - stepCinfLo η (1 - t)
    have hr1_cd : ContDiff ℝ j r1 :=
      (stepInf_contDiff (j : ℕ∞)).comp ((contDiff_id.add contDiff_const).div_const η)
    have hr2_cd : ContDiff ℝ j r2 :=
      contDiff_const.sub ((stepCinfLo_contDiff (j : ℕ∞) η).comp (contDiff_const.sub contDiff_id))
    have hr1_bd : ∀ k ≤ j, |iteratedDeriv k r1 u| ≤ C1 / η ^ k := fun k hk => by
      have heq : r1 = fun t => stepInf ((t - (-η)) / η) := by ext t; dsimp only [r1]; ring_nf
      rw [heq]; exact hstep_aff (-η) k (hk.trans hj) u
    have hr2_bd : ∀ k ≤ j, |iteratedDeriv k r2 u| ≤ (1 + C_lo) / η ^ k := by
      intro k hk
      cases k with
      | zero =>
        rw [iteratedDeriv_zero, pow_zero, div_one]
        have h0 := stepCinfLo_nonneg hη hη8 (1 - u)
        have h1 : stepCinfLo η (1 - u) ≤ 1 := (stepCinfLo_le_smoothStep hη hη8 (1 - u)).trans (smoothStep_le_one _)
        dsimp only [r2]; rw [abs_of_nonneg (by linarith)]
        have : 0 ≤ C_lo := by dsimp only [C_lo]; positivity
        linarith
      | succ m =>
        have hsub : iteratedDeriv (m + 1) r2 u = -iteratedDeriv (m + 1) (fun t => stepCinfLo η (1 - t)) u := by
          have h1 : r2 = (fun _ => (1 : ℝ)) - (fun t => stepCinfLo η (1 - t)) := rfl
          have hcd_lo : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (fun t => stepCinfLo η (1 - t)) :=
            ((stepCinfLo_contDiff (j : ℕ∞) η).comp (contDiff_const.sub contDiff_id)).of_le (by exact_mod_cast hk)
          rw [h1, iteratedDeriv_sub (contDiff_const.contDiffAt.of_le le_rfl) (hcd_lo.contDiffAt.of_le le_rfl),
              iteratedDeriv_const_eq_zero (m + 1) 1 u (Nat.succ_pos m), zero_sub]
        rw [hsub, abs_neg]
        have haff : (fun t => stepCinfLo η (1 - t)) = fun t => stepCinfLo η ((-1) * t + 1) := by
          ext t; ring_nf
        rw [haff, iteratedDeriv_comp_affine (m + 1) (stepCinfLo η) (-1) 1 u, abs_mul,
            abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hlo := hlo_all (m + 1) (hk.trans hj) ((-1) * u + 1)
        have hle : C_lo / η ^ (m + 1) ≤ (1 + C_lo) / η ^ (m + 1) :=
          div_le_div_of_nonneg_right (by linarith) (pow_nonneg hη.le _)
        exact hlo.trans hle
    have hhi_eq : stepCinfHi η = r1 * r2 := by ext t; unfold stepCinfHi; rfl
    rw [hhi_eq, iteratedDeriv_mul (hr1_cd.contDiffAt.of_le le_rfl) (hr2_cd.contDiffAt.of_le le_rfl)]
    calc |∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * iteratedDeriv k r1 u * iteratedDeriv (j - k) r2 u|
        ≤ ∑ k ∈ Finset.range (j + 1), |(j.choose k : ℝ) * iteratedDeriv k r1 u * iteratedDeriv (j - k) r2 u| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * ((C1 * (1 + C_lo)) / η ^ j) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hprod : |iteratedDeriv k r1 u| * |iteratedDeriv (j - k) r2 u| ≤ (C1 * (1 + C_lo)) / η ^ j := by
            calc _ ≤ (C1 / η ^ k) * ((1 + C_lo) / η ^ (j - k)) :=
                  mul_le_mul (hr1_bd k hkj) (hr2_bd (j - k) (Nat.sub_le j k)) (abs_nonneg _) (by positivity)
              _ = (C1 * (1 + C_lo)) / (η ^ k * η ^ (j - k)) := by ring
              _ = (C1 * (1 + C_lo)) / η ^ j := by rw [← pow_add, Nat.add_sub_of_le hkj]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ j * ((C1 * (1 + C_lo)) / η ^ j) := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (2 : ℝ) ^ n * ((C1 * (1 + C_lo)) / η ^ j) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
      _ ≤ (max C_lo C_hi) / η ^ j := by
          have hle : (2 : ℝ) ^ n * C1 * (1 + C_lo) ≤ C_hi := by
            dsimp only [C_hi]; have : 0 ≤ C_lo := by dsimp only [C_lo]; positivity
            linarith
          calc (2 : ℝ) ^ n * ((C1 * (1 + C_lo)) / η ^ j)
              = ((2 : ℝ) ^ n * C1 * (1 + C_lo)) / η ^ j := by ring
            _ ≤ (max C_lo C_hi) / η ^ j :=
                div_le_div_of_nonneg_right (hle.trans (le_max_right _ _)) (pow_nonneg hη.le j)

/-! ### Section 2: Order-8 Sheared Derivative Bounds and Anisotropic Fourier Decay -/

private lemma iteratedDeriv_quad_poly_le {a₀ a₁ a₂ M : ℝ} (hM : 0 ≤ M)
    (h0 : |a₀| ≤ M) (h1 : |a₁| ≤ M) (h2 : |a₂| ≤ M) (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |iteratedDeriv j (fun s : ℝ => a₀ + a₁ * s + a₂ * s ^ 2) t| ≤ 3 * M := by
  have ht_abs : |t| ≤ 1 := abs_le.mpr ht
  have ht_sq : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have hd1 : deriv (fun s : ℝ => a₀ + a₁ * s + a₂ * s ^ 2) = fun s => a₁ + 2 * a₂ * s := by
    ext s
    have hpoly : (fun s : ℝ => a₀ + a₁ * s + a₂ * s ^ 2) =
        ((fun _ : ℝ => a₀) + (fun y : ℝ => a₁ * id y)) + (fun y : ℝ => a₂ * y ^ 2) := rfl
    have ha1 := (hasDerivAt_id s).const_mul a₁
    have ha2 := (hasDerivAt_pow 2 s).const_mul a₂
    rw [hpoly, (((hasDerivAt_const s a₀).add ha1).add ha2).deriv]; push_cast; ring
  have hd2 : deriv (fun s : ℝ => a₁ + 2 * a₂ * s) = fun _ => 2 * a₂ := by
    ext s
    have hpoly : (fun s : ℝ => a₁ + 2 * a₂ * s) = (fun _ : ℝ => a₁) + (fun y : ℝ => (2 * a₂) * id y) := by
      ext y; simp [mul_assoc]
    rw [hpoly, ((hasDerivAt_const s a₁).add ((hasDerivAt_id s).const_mul (2 * a₂))).deriv]; ring
  match j with
  | 0 =>
    rw [iteratedDeriv_zero]
    calc |a₀ + a₁ * t + a₂ * t ^ 2| ≤ |a₀ + a₁ * t| + |a₂ * t ^ 2| := abs_add_le _ _
      _ ≤ |a₀| + |a₁ * t| + |a₂ * t ^ 2| := by linarith [abs_add_le a₀ (a₁ * t)]
      _ = |a₀| + |a₁| * |t| + |a₂| * t ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
      _ ≤ M + M * 1 + M * 1 := by nlinarith [abs_nonneg a₁, abs_nonneg a₂]
      _ = 3 * M := by ring
  | 1 =>
    rw [iteratedDeriv_one, hd1]
    calc |a₁ + 2 * a₂ * t| ≤ |a₁| + |2 * a₂ * t| := abs_add_le _ _
      _ = |a₁| + 2 * |a₂| * |t| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ M + 2 * M * 1 := by nlinarith [abs_nonneg a₂]
      _ = 3 * M := by ring
  | 2 =>
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  | m + 3 =>
    have h2eq : iteratedDeriv 2 (fun s : ℝ => a₀ + a₁ * s + a₂ * s ^ 2) = fun _ => 2 * a₂ := by
      ext s; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]
    have hsucc : iteratedDeriv (m + 3) (fun s : ℝ => a₀ + a₁ * s + a₂ * s ^ 2) =
        iteratedDeriv (m + 1) (iteratedDeriv 2 (fun s : ℝ => a₀ + a₁ * s + a₂ * s ^ 2)) := by
      induction m with
      | zero => simp [iteratedDeriv_succ]
      | succ k ihk => rw [show k + 1 + 3 = (k + 3) + 1 by omega, iteratedDeriv_succ, ihk, ← iteratedDeriv_succ]
    rw [hsucc, h2eq, iteratedDeriv_const_eq_zero (m + 1) (2 * a₂) t (Nat.succ_pos m), abs_zero]
    linarith

private lemma iteratedDeriv_mul_pow_scale {n : ℕ} {f g : ℝ → ℝ} {L A B x : ℝ}
    (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hfb : ∀ j ≤ n, |iteratedDeriv j f x| ≤ A * L ^ j)
    (hgb : ∀ j ≤ n, |iteratedDeriv j g x| ≤ B * L ^ j) :
    ∀ j ≤ n, |iteratedDeriv j (f * g) x| ≤ ((2 : ℝ) ^ n * A * B) * L ^ j := by
  intro j hj
  rw [iteratedDeriv_mul ((hf.of_le (by exact_mod_cast hj)).contDiffAt.of_le le_rfl)
      ((hg.of_le (by exact_mod_cast hj)).contDiffAt.of_le le_rfl)]
  calc |∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * iteratedDeriv k f x * iteratedDeriv (j - k) g x|
      ≤ ∑ k ∈ Finset.range (j + 1), |(j.choose k : ℝ) * iteratedDeriv k f x * iteratedDeriv (j - k) g x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (A * B * L ^ j) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hprod : |iteratedDeriv k f x| * |iteratedDeriv (j - k) g x| ≤ A * B * L ^ j := by
          calc _ ≤ (A * L ^ k) * (B * L ^ (j - k)) :=
                mul_le_mul (hfb k (hkj.trans hj)) (hgb (j - k) ((Nat.sub_le j k).trans hj)) (abs_nonneg _) (by positivity)
            _ = A * B * (L ^ k * L ^ (j - k)) := by ring
            _ = A * B * L ^ j := by rw [← pow_add, Nat.add_sub_of_le hkj]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ j * (A * B * L ^ j) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ n * (A * B * L ^ j) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    _ = ((2 : ℝ) ^ n * A * B) * L ^ j := by ring

private lemma s2Phi_w_poly_deriv_bound {k D₀ D₁ M₁ : ℕ} {δ_ang : ℝ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁2 : D₁ ≤ 2 * D₀)
    (hM₁ : 1 ≤ M₁) (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4)
    {z₁ z₂ : GaussianInt}
    (hz₁_lo : (D₀ : ℤ) ≤ z₁.norm) (hz₁_hi : z₁.norm ≤ (D₁ : ℤ))
    (hz₂_lo : (D₀ : ℤ) ≤ z₂.norm) (hz₂_hi : z₂.norm ≤ (D₁ : ℤ))
    (hΔ : gCross z₁ z₂ ≠ 0) (hdot : 0 < z₁.re * z₂.re + z₁.im * z₂.im)
    {v₀ v₁ u₀ u₁ : ℝ}
    (hv₀ : |v₀| ≤ 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ))
    (hv₁ : |v₁| ≤ 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ))
    (hu₀ : |u₀| ≤ (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) *
      (2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)))
    (hu₁ : |u₁| ≤ (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) *
      (2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ))) :
    let α_r : ℝ := Real.sqrt (Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ))
    let γ : ℝ → ℝ × ℝ := fun s => (v₀ + v₁ * s, α_r * (v₀ + v₁ * s) + (u₀ + u₁ * s))
    ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ j ≤ 8,
      |iteratedDeriv j (fun x => (wMap k z₁ z₂ (γ x)).1 / Real.sqrt (M₁ : ℝ)) s| ≤ 3 * ((100000 : ℝ) / δ_ang) ∧
      |iteratedDeriv j (fun x => (wMap k z₁ z₂ (γ x)).2 / Real.sqrt (M₁ : ℝ)) s| ≤ 3 * ((100000 : ℝ) / δ_ang) := by
  intro α_r γ
  set B : ℝ := 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
  set W : ℝ := (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B
  have hδ_le1 : δ_ang ≤ 1 := by linarith
  have hD₀R : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hD₁R : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (hD₀.trans hD₀₁)
  have hD₁2R : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁
  have hz₁_pos : 0 < z₁.norm := by omega
  have hz₂_pos : 0 < z₂.norm := by omega
  have hz₁R_lo : (D₀ : ℝ) ≤ (z₁.norm : ℝ) := by exact_mod_cast hz₁_lo
  have hz₁R_hi : (z₁.norm : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hz₁_hi
  have hz₂R_lo : (D₀ : ℝ) ≤ (z₂.norm : ℝ) := by exact_mod_cast hz₂_lo
  have hz₂R_hi : (z₂.norm : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hz₂_hi
  have hΔR_pos : 0 < |(gCross z₁ z₂ : ℝ)| := abs_pos.mpr (by exact_mod_cast hΔ)
  have hB_pos : 0 < B := by positivity
  have hW_nn : 0 ≤ W := by positivity
  have hB_sq : B ^ 2 = 4 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) / (4 ^ k : ℝ) := by
    dsimp only [B]
    have h4eq : ((2 ^ k : ℝ) ^ 2) = (4 ^ k : ℝ) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hrp : (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [div_pow, mul_pow, hrp, h4eq]; ring
  have h4kB2 : (4 ^ k : ℝ) * B ^ 2 = 4 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by
    rw [hB_sq]; field_simp [(by positivity : (4 ^ k : ℝ) ≠ 0)]
  have hα2 : α_r ^ 2 = Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ) := Real.sq_sqrt (by positivity)
  have hα_nn : 0 ≤ α_r := Real.sqrt_nonneg _
  have hα_le2 : α_r ≤ 2 := by
    have hsq : α_r ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num, hα2, div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      have hsr : Real.sqrt (z₂.norm : ℝ) ≤ 2 * Real.sqrt (z₁.norm : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith [Real.sqrt_nonneg (z₁.norm : ℝ)]
    exact (sq_le_sq₀ hα_nn (by norm_num : (0 : ℝ) ≤ 2)).mp hsq
  have hΔ_le_D1 : |(gCross z₁ z₂ : ℝ)| ≤ (D₁ : ℝ) := by
    have hsq : (gCross z₁ z₂ : ℝ) ^ 2 ≤ (D₁ : ℝ) ^ 2 := by
      have hlag : ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ)) ^ 2 + (gCross z₁ z₂ : ℝ) ^ 2 =
          (z₁.norm : ℝ) * (z₂.norm : ℝ) := by
        unfold gCross; rw [gnorm_eq, gnorm_eq]; push_cast; ring
      have hprod : (z₁.norm : ℝ) * (z₂.norm : ℝ) ≤ (D₁ : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul hz₁R_hi hz₂R_hi (by positivity) (by positivity)
      linarith [sq_nonneg ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ))]
    exact (sq_le_sq₀ (abs_nonneg _) hD₁R.le).mp (by rw [sq_abs]; exact hsq)
  have hW_le : W ≤ (32 / Real.sqrt δ_ang) * B := by
    dsimp only [W]
    have hrat : |(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ) ≤ 1 := (div_le_one hD₁R).mpr hΔ_le_D1
    have hnn : 0 ≤ (32 / Real.sqrt δ_ang) * B := by positivity
    calc (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B
        = (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * ((32 / Real.sqrt δ_ang) * B) := by ring
      _ ≤ 1 * ((32 / Real.sqrt δ_ang) * B) := mul_le_mul_of_nonneg_right hrat hnn
      _ = (32 / Real.sqrt δ_ang) * B := one_mul _
  have hsub := norm_scaled_sub_z_le hz₁_pos hz₂_pos hdot
  dsimp only at hsub
  set d_re := α_r ^ 2 * (z₁.re : ℝ) - (z₂.re : ℝ)
  set d_im := α_r ^ 2 * (z₁.im : ℝ) - (z₂.im : ℝ)
  have hsub' : d_re ^ 2 + d_im ^ 2 ≤ 2 * (gCross z₁ z₂ : ℝ) ^ 2 / (z₁.norm : ℝ) := by
    dsimp only [d_re, d_im]; rw [hα2]; exact hsub
  have hd_bd : |d_re| ≤ 2 * |(gCross z₁ z₂ : ℝ)| / Real.sqrt (D₁ : ℝ) ∧
      |d_im| ≤ 2 * |(gCross z₁ z₂ : ℝ)| / Real.sqrt (D₁ : ℝ) := by
    have hz1_ge : (D₁ : ℝ) / 2 ≤ (z₁.norm : ℝ) := by linarith
    have hsq_le : d_re ^ 2 + d_im ^ 2 ≤ (2 * |(gCross z₁ z₂ : ℝ)| / Real.sqrt (D₁ : ℝ)) ^ 2 := by
      rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt hD₁R.le]
      have h1 : 2 * (gCross z₁ z₂ : ℝ) ^ 2 / (z₁.norm : ℝ) ≤ 2 * (gCross z₁ z₂ : ℝ) ^ 2 / ((D₁ : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hz1_ge
      have h2 : 2 * (gCross z₁ z₂ : ℝ) ^ 2 / ((D₁ : ℝ) / 2) = 2 ^ 2 * (gCross z₁ z₂ : ℝ) ^ 2 / (D₁ : ℝ) := by ring
      linarith
    exact ⟨(sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; linarith [sq_nonneg d_im]),
           (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; linarith [sq_nonneg d_re])⟩
  have hscale : ∀ (d_c z_c : ℝ),
      |d_c| ≤ 2 * |(gCross z₁ z₂ : ℝ)| / Real.sqrt (D₁ : ℝ) →
      |z_c| ≤ Real.sqrt (D₁ : ℝ) →
      let K : ℝ := (4 ^ k : ℝ) / ((gCross z₁ z₂ : ℝ) * Real.sqrt (M₁ : ℝ))
      |K * (v₀ ^ 2 * d_c + (2 * α_r * v₀ * u₀ + u₀ ^ 2) * z_c)| ≤ (100000 : ℝ) / δ_ang ∧
      |K * ((2 * v₀ * v₁) * d_c + (2 * α_r * (v₀ * u₁ + v₁ * u₀) + 2 * u₀ * u₁) * z_c)| ≤ (100000 : ℝ) / δ_ang ∧
      |K * (v₁ ^ 2 * d_c + (2 * α_r * v₁ * u₁ + u₁ ^ 2) * z_c)| ≤ (100000 : ℝ) / δ_ang := by
    intro d_c z_c hdc hzc K
    have hK_abs : |K| = (4 ^ k : ℝ) / (|(gCross z₁ z₂ : ℝ)| * Real.sqrt (M₁ : ℝ)) := by
      dsimp only [K]; rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (4 ^ k : ℝ)),
        abs_of_pos (Real.sqrt_pos.mpr hM₁R)]
    have hKB2 : |K| * B ^ 2 = 4 * Real.sqrt (D₁ : ℝ) / |(gCross z₁ z₂ : ℝ)| := by
      rw [hK_abs, ← mul_div_right_comm, h4kB2, Real.sqrt_mul hM₁R.le]
      have hne : Real.sqrt (M₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₁R).ne'
      field_simp [hne, hΔR_pos.ne']
    have hT1 : |K| * B ^ 2 * |d_c| ≤ 8 := by
      rw [hKB2]
      calc 4 * Real.sqrt (D₁ : ℝ) / |(gCross z₁ z₂ : ℝ)| * |d_c|
          ≤ 4 * Real.sqrt (D₁ : ℝ) / |(gCross z₁ z₂ : ℝ)| * (2 * |(gCross z₁ z₂ : ℝ)| / Real.sqrt (D₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left hdc (by positivity)
        _ = 8 := by
            have hne : Real.sqrt (D₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD₁R).ne'
            field_simp [hne, hΔR_pos.ne']; ring
    have hT2 : |K| * (B * W) * |z_c| ≤ 128 / Real.sqrt δ_ang := by
      have hBW : |K| * (B * W) = (128 / Real.sqrt δ_ang) / Real.sqrt (D₁ : ℝ) := by
        have h1 : B * W = (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B ^ 2 := by
          dsimp only [W]; ring
        rw [h1, show |K| * ((32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B ^ 2) =
            (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * (|K| * B ^ 2) by ring, hKB2]
        have hsq : Real.sqrt (D₁ : ℝ) ^ 2 = (D₁ : ℝ) := Real.sq_sqrt hD₁R.le
        have hne : Real.sqrt (D₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD₁R).ne'
        calc (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * (4 * Real.sqrt (D₁ : ℝ) / |(gCross z₁ z₂ : ℝ)|)
            = (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (Real.sqrt (D₁ : ℝ) ^ 2)) * (4 * Real.sqrt (D₁ : ℝ) / |(gCross z₁ z₂ : ℝ)|) := by rw [hsq]
          _ = (128 / Real.sqrt δ_ang) / Real.sqrt (D₁ : ℝ) := by field_simp [hne, hΔR_pos.ne']; ring
      rw [hBW]
      calc (128 / Real.sqrt δ_ang) / Real.sqrt (D₁ : ℝ) * |z_c|
          ≤ (128 / Real.sqrt δ_ang) / Real.sqrt (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) :=
            mul_le_mul_of_nonneg_left hzc (by positivity)
        _ = 128 / Real.sqrt δ_ang := by
            have hne : Real.sqrt (D₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD₁R).ne'
            field_simp [hne]
    have hT3 : |K| * W ^ 2 * |z_c| ≤ 4096 / δ_ang := by
      have hW2 : W ^ 2 ≤ (32 / Real.sqrt δ_ang) * (B * W) := by
        rw [sq]; exact (mul_le_mul_of_nonneg_right hW_le hW_nn).trans_eq (mul_assoc _ _ _)
      have h1 : |K| * W ^ 2 * |z_c| ≤ (32 / Real.sqrt δ_ang) * (|K| * (B * W) * |z_c|) := by
        calc |K| * W ^ 2 * |z_c| ≤ |K| * ((32 / Real.sqrt δ_ang) * (B * W)) * |z_c| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW2 (abs_nonneg K)) (abs_nonneg z_c)
          _ = (32 / Real.sqrt δ_ang) * (|K| * (B * W) * |z_c|) := by ring
      calc |K| * W ^ 2 * |z_c|
          ≤ (32 / Real.sqrt δ_ang) * (128 / Real.sqrt δ_ang) :=
            h1.trans (mul_le_mul_of_nonneg_left hT2 (by positivity))
        _ = 4096 / δ_ang := by
            have hsq : Real.sqrt δ_ang * Real.sqrt δ_ang = δ_ang := Real.mul_self_sqrt hδ.le
            rw [div_mul_div_comm, hsq]; ring
    have h1_le : (1 : ℝ) ≤ 1 / δ_ang := (one_le_div hδ).mpr hδ_le1
    have hsq_le : 1 / Real.sqrt δ_ang ≤ 1 / δ_ang := by
      have hδ_le_sq : δ_ang ≤ Real.sqrt δ_ang :=
        calc δ_ang = Real.sqrt (δ_ang ^ 2) := (Real.sqrt_sq hδ.le).symm
          _ ≤ Real.sqrt δ_ang := Real.sqrt_le_sqrt (by
              calc δ_ang ^ 2 = δ_ang * δ_ang := sq _
                _ ≤ δ_ang * 1 := mul_le_mul_of_nonneg_left hδ_le1 hδ.le
                _ = δ_ang := mul_one _)
      exact div_le_div_of_nonneg_left zero_le_one hδ hδ_le_sq
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul]
      have htri : |v₀ ^ 2 * d_c + (2 * α_r * v₀ * u₀ + u₀ ^ 2) * z_c| ≤
          B ^ 2 * |d_c| + (4 * (B * W) + W ^ 2) * |z_c| := by
        have h1 := abs_add_le (v₀ ^ 2 * d_c) ((2 * α_r * v₀ * u₀ + u₀ ^ 2) * z_c)
        have h2 : |v₀ ^ 2 * d_c| ≤ B ^ 2 * |d_c| := by
          rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hv₀ 2) (abs_nonneg _)
        have h3 : |2 * α_r * v₀ * u₀ + u₀ ^ 2| ≤ 4 * (B * W) + W ^ 2 := by
          have h3a := abs_add_le (2 * α_r * v₀ * u₀) (u₀ ^ 2)
          have h3b : |2 * α_r * v₀ * u₀| ≤ 4 * (B * W) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hα_nn]
            have hv0u0 : |v₀| * |u₀| ≤ B * W := mul_le_mul hv₀ hu₀ (abs_nonneg _) hB_pos.le
            calc 2 * α_r * |v₀| * |u₀| = (2 * α_r) * (|v₀| * |u₀|) := by ring
              _ ≤ 4 * (B * W) := mul_le_mul (by linarith) hv0u0 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
          have h3c : |u₀ ^ 2| ≤ W ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu₀ 2
          linarith
        have h4 : |(2 * α_r * v₀ * u₀ + u₀ ^ 2) * z_c| ≤ (4 * (B * W) + W ^ 2) * |z_c| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
        linarith
      calc |K| * |v₀ ^ 2 * d_c + (2 * α_r * v₀ * u₀ + u₀ ^ 2) * z_c|
          ≤ |K| * (B ^ 2 * |d_c| + (4 * (B * W) + W ^ 2) * |z_c|) := mul_le_mul_of_nonneg_left htri (abs_nonneg _)
        _ = |K| * B ^ 2 * |d_c| + 4 * (|K| * (B * W) * |z_c|) + |K| * W ^ 2 * |z_c| := by ring
        _ ≤ 8 + 4 * (128 / Real.sqrt δ_ang) + 4096 / δ_ang := by linarith
        _ ≤ (100000 : ℝ) / δ_ang := by
            have : 4 * (128 / Real.sqrt δ_ang) = 512 * (1 / Real.sqrt δ_ang) := by ring
            have : 4096 / δ_ang = 4096 * (1 / δ_ang) := by ring
            have : (100000 : ℝ) / δ_ang = 100000 * (1 / δ_ang) := by ring
            linarith
    · rw [abs_mul]
      have htri : |(2 * v₀ * v₁) * d_c + (2 * α_r * (v₀ * u₁ + v₁ * u₀) + 2 * u₀ * u₁) * z_c| ≤
          2 * B ^ 2 * |d_c| + (8 * (B * W) + 2 * W ^ 2) * |z_c| := by
        have h1 := abs_add_le ((2 * v₀ * v₁) * d_c) ((2 * α_r * (v₀ * u₁ + v₁ * u₀) + 2 * u₀ * u₁) * z_c)
        have h2 : |(2 * v₀ * v₁) * d_c| ≤ 2 * B ^ 2 * |d_c| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hvv : |v₀| * |v₁| ≤ B ^ 2 := by rw [sq]; exact mul_le_mul hv₀ hv₁ (abs_nonneg _) hB_pos.le
          calc 2 * |v₀| * |v₁| * |d_c| = 2 * (|v₀| * |v₁|) * |d_c| := by ring
            _ ≤ 2 * B ^ 2 * |d_c| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        have h3 : |2 * α_r * (v₀ * u₁ + v₁ * u₀) + 2 * u₀ * u₁| ≤ 8 * (B * W) + 2 * W ^ 2 := by
          have h3a := abs_add_le (2 * α_r * (v₀ * u₁ + v₁ * u₀)) (2 * u₀ * u₁)
          have h3b : |2 * α_r * (v₀ * u₁ + v₁ * u₀)| ≤ 8 * (B * W) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hα_nn]
            have hvu1 : |v₀ * u₁| ≤ B * W := by rw [abs_mul]; exact mul_le_mul hv₀ hu₁ (abs_nonneg _) hB_pos.le
            have hvu2 : |v₁ * u₀| ≤ B * W := by rw [abs_mul]; exact mul_le_mul hv₁ hu₀ (abs_nonneg _) hB_pos.le
            have hsum : |v₀ * u₁ + v₁ * u₀| ≤ 2 * (B * W) := by linarith [abs_add_le (v₀ * u₁) (v₁ * u₀)]
            calc 2 * α_r * |v₀ * u₁ + v₁ * u₀| ≤ 4 * (2 * (B * W)) :=
                  mul_le_mul (by linarith) hsum (abs_nonneg _) (by norm_num)
              _ = 8 * (B * W) := by ring
          have h3c : |2 * u₀ * u₁| ≤ 2 * W ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), sq]
            have : |u₀| * |u₁| ≤ W * W := mul_le_mul hu₀ hu₁ (abs_nonneg _) hW_nn
            linarith
          linarith
        have h4 : |(2 * α_r * (v₀ * u₁ + v₁ * u₀) + 2 * u₀ * u₁) * z_c| ≤ (8 * (B * W) + 2 * W ^ 2) * |z_c| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
        linarith
      calc |K| * |(2 * v₀ * v₁) * d_c + (2 * α_r * (v₀ * u₁ + v₁ * u₀) + 2 * u₀ * u₁) * z_c|
          ≤ |K| * (2 * B ^ 2 * |d_c| + (8 * (B * W) + 2 * W ^ 2) * |z_c|) := mul_le_mul_of_nonneg_left htri (abs_nonneg _)
        _ = 2 * (|K| * B ^ 2 * |d_c|) + 8 * (|K| * (B * W) * |z_c|) + 2 * (|K| * W ^ 2 * |z_c|) := by ring
        _ ≤ 16 + 8 * (128 / Real.sqrt δ_ang) + 2 * (4096 / δ_ang) := by linarith
        _ ≤ (100000 : ℝ) / δ_ang := by
            have : 8 * (128 / Real.sqrt δ_ang) = 1024 * (1 / Real.sqrt δ_ang) := by ring
            have : 2 * (4096 / δ_ang) = 8192 * (1 / δ_ang) := by ring
            have : (100000 : ℝ) / δ_ang = 100000 * (1 / δ_ang) := by ring
            linarith
    · rw [abs_mul]
      have htri : |v₁ ^ 2 * d_c + (2 * α_r * v₁ * u₁ + u₁ ^ 2) * z_c| ≤
          B ^ 2 * |d_c| + (4 * (B * W) + W ^ 2) * |z_c| := by
        have h1 := abs_add_le (v₁ ^ 2 * d_c) ((2 * α_r * v₁ * u₁ + u₁ ^ 2) * z_c)
        have h2 : |v₁ ^ 2 * d_c| ≤ B ^ 2 * |d_c| := by
          rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hv₁ 2) (abs_nonneg _)
        have h3 : |2 * α_r * v₁ * u₁ + u₁ ^ 2| ≤ 4 * (B * W) + W ^ 2 := by
          have h3a := abs_add_le (2 * α_r * v₁ * u₁) (u₁ ^ 2)
          have h3b : |2 * α_r * v₁ * u₁| ≤ 4 * (B * W) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hα_nn]
            have hv1u1 : |v₁| * |u₁| ≤ B * W := mul_le_mul hv₁ hu₁ (abs_nonneg _) hB_pos.le
            calc 2 * α_r * |v₁| * |u₁| = (2 * α_r) * (|v₁| * |u₁|) := by ring
              _ ≤ 4 * (B * W) := mul_le_mul (by linarith) hv1u1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
          have h3c : |u₁ ^ 2| ≤ W ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu₁ 2
          linarith
        have h4 : |(2 * α_r * v₁ * u₁ + u₁ ^ 2) * z_c| ≤ (4 * (B * W) + W ^ 2) * |z_c| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
        linarith
      calc |K| * |v₁ ^ 2 * d_c + (2 * α_r * v₁ * u₁ + u₁ ^ 2) * z_c|
          ≤ |K| * (B ^ 2 * |d_c| + (4 * (B * W) + W ^ 2) * |z_c|) := mul_le_mul_of_nonneg_left htri (abs_nonneg _)
        _ = |K| * B ^ 2 * |d_c| + 4 * (|K| * (B * W) * |z_c|) + |K| * W ^ 2 * |z_c| := by ring
        _ ≤ 8 + 4 * (128 / Real.sqrt δ_ang) + 4096 / δ_ang := by linarith
        _ ≤ (100000 : ℝ) / δ_ang := by
            have : 4 * (128 / Real.sqrt δ_ang) = 512 * (1 / Real.sqrt δ_ang) := by ring
            have : 4096 / δ_ang = 4096 * (1 / δ_ang) := by ring
            have : (100000 : ℝ) / δ_ang = 100000 * (1 / δ_ang) := by ring
            linarith
  have hn1 : (z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2 = (z₁.norm : ℝ) := by rw [gnorm_eq]; push_cast; ring
  have hz1re : |(z₁.re : ℝ)| ≤ Real.sqrt (D₁ : ℝ) :=
    ((sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [sq_abs, Real.sq_sqrt (by linarith)]; linarith [sq_nonneg (z₁.im : ℝ)])).trans
      (Real.sqrt_le_sqrt hz₁R_hi)
  have hz1im : |(z₁.im : ℝ)| ≤ Real.sqrt (D₁ : ℝ) :=
    ((sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [sq_abs, Real.sq_sqrt (by linarith)]; linarith [sq_nonneg (z₁.re : ℝ)])).trans
      (Real.sqrt_le_sqrt hz₁R_hi)
  obtain ⟨h1a, h1b, h1c⟩ := hscale d_re (z₁.re : ℝ) hd_bd.1 hz1re
  obtain ⟨h2a, h2b, h2c⟩ := hscale (-d_im) (-(z₁.im : ℝ)) (by rw [abs_neg]; exact hd_bd.2) (by rw [abs_neg]; exact hz1im)
  set K : ℝ := (4 ^ k : ℝ) / ((gCross z₁ z₂ : ℝ) * Real.sqrt (M₁ : ℝ))
  have hw1_eq : (fun x => (wMap k z₁ z₂ (γ x)).1 / Real.sqrt (M₁ : ℝ)) = fun s =>
      K * (v₀ ^ 2 * d_re + (2 * α_r * v₀ * u₀ + u₀ ^ 2) * (z₁.re : ℝ)) +
      K * ((2 * v₀ * v₁) * d_re + (2 * α_r * (v₀ * u₁ + v₁ * u₀) + 2 * u₀ * u₁) * (z₁.re : ℝ)) * s +
      K * (v₁ ^ 2 * d_re + (2 * α_r * v₁ * u₁ + u₁ ^ 2) * (z₁.re : ℝ)) * s ^ 2 := by
    ext s; dsimp only [wMap, γ, K, d_re]; ring
  have hw2_eq : (fun x => (wMap k z₁ z₂ (γ x)).2 / Real.sqrt (M₁ : ℝ)) = fun s =>
      K * (v₀ ^ 2 * (-d_im) + (2 * α_r * v₀ * u₀ + u₀ ^ 2) * (-(z₁.im : ℝ))) +
      K * ((2 * v₀ * v₁) * (-d_im) + (2 * α_r * (v₀ * u₁ + v₁ * u₀) + 2 * u₀ * u₁) * (-(z₁.im : ℝ))) * s +
      K * (v₁ ^ 2 * (-d_im) + (2 * α_r * v₁ * u₁ + u₁ ^ 2) * (-(z₁.im : ℝ))) * s ^ 2 := by
    ext s; dsimp only [wMap, γ, K, d_im]; ring
  intro s hs j _
  rw [hw1_eq, hw2_eq]
  exact ⟨iteratedDeriv_quad_poly_le (by positivity) h1a h1b h1c j hs,
         iteratedDeriv_quad_poly_le (by positivity) h2a h2b h2c j hs⟩

/-- Helper: order-8 derivative bound for the normalized sine factor `4^k (a₀ + a₁ s)^2 / (√M₁ √|z|^2) * invRs s`. -/
private lemma s2Phi_s_factor_deriv8 {k D₀ D₁ M₁ : ℕ} {δ_ang M_invR M_cs : ℝ}
    (hD₀ : 1 ≤ D₀) (hD₁2 : D₁ ≤ 2 * D₀) (hM₁ : 1 ≤ M₁) (hδ : 0 < δ_ang)
    (hMinv_nn : 0 ≤ M_invR) (hMcs_ge : (2 : ℝ) ^ 8 * 200000 * M_invR ≤ M_cs)
    {z : GaussianInt} (hz_lo : (D₀ : ℤ) ≤ z.norm)
    {a₀ a₁ : ℝ}
    (ha₀ : |a₀| ≤ (34 / Real.sqrt δ_ang) * (2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)))
    (ha₁ : |a₁| ≤ (34 / Real.sqrt δ_ang) * (2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)))
    {invRs : ℝ → ℝ} (hinvRs_cd : ContDiff ℝ 8 invRs)
    (hinvRs_bd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ j ≤ 8, |iteratedDeriv j invRs s| ≤ M_invR / δ_ang ^ 16) :
    let f : ℝ → ℝ := fun s => ((4 ^ k : ℝ) * (a₀ + a₁ * s) ^ 2 / (Real.sqrt (M₁ : ℝ) * Real.sqrt (z.norm : ℝ))) * invRs s
    ContDiff ℝ 8 f ∧ ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ j ≤ 8, |iteratedDeriv j f s| ≤ M_cs / δ_ang ^ 17 := by
  intro f
  set B : ℝ := 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
  set q : ℝ → ℝ := fun s => (4 ^ k : ℝ) * (a₀ + a₁ * s) ^ 2 / (Real.sqrt (M₁ : ℝ) * Real.sqrt (z.norm : ℝ))
  have hD₀R : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hD₁2R : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁
  have hzR : (D₀ : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast hz_lo
  have h4kB2 : (4 ^ k : ℝ) * B ^ 2 = 4 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by
    dsimp only [B]
    have h4eq : ((2 ^ k : ℝ) ^ 2) = (4 ^ k : ℝ) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [div_pow, mul_pow, h4eq, mul_div_cancel₀ _ (pow_ne_zero k (by norm_num : (4 : ℝ) ≠ 0)),
        Real.sqrt_eq_rpow, ← Real.rpow_natCast (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) 2,
        ← Real.rpow_mul (by positivity)]
    norm_num
  have hq_cd : ContDiff ℝ 8 q := by dsimp only [q]; fun_prop
  refine ⟨hq_cd.mul hinvRs_cd, fun s hs j hj => ?_⟩
  have h4kB2_den : (4 ^ k : ℝ) * B ^ 2 / (Real.sqrt (M₁ : ℝ) * Real.sqrt (z.norm : ℝ)) ≤ 8 := by
    rw [h4kB2, Real.sqrt_mul hM₁R.le]
    have hD₁_nn : (0 : ℝ) ≤ (D₁ : ℝ) := by positivity
    have hz_ge : Real.sqrt (D₁ : ℝ) / 2 ≤ Real.sqrt (z.norm : ℝ) := by
      calc Real.sqrt (D₁ : ℝ) / 2 = Real.sqrt ((D₁ : ℝ) / 4) := by
            rw [Real.sqrt_div hD₁_nn, show Real.sqrt 4 = 2 by norm_num]
        _ ≤ Real.sqrt (z.norm : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hne : Real.sqrt (M₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₁R).ne'
    have h1 : 4 * (Real.sqrt (M₁ : ℝ) * Real.sqrt (D₁ : ℝ)) / (Real.sqrt (M₁ : ℝ) * Real.sqrt (z.norm : ℝ)) =
        4 * Real.sqrt (D₁ : ℝ) / Real.sqrt (z.norm : ℝ) := by field_simp [hne]
    rw [h1, div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
    linarith
  have hq_poly : ∀ i ≤ 8, |iteratedDeriv i q s| ≤ 200000 / δ_ang := by
    intro i _
    set c_den : ℝ := (4 ^ k : ℝ) / (Real.sqrt (M₁ : ℝ) * Real.sqrt (z.norm : ℝ))
    have hc_nn : 0 ≤ c_den := by positivity
    have hq_eq : q = fun x => c_den * a₀ ^ 2 + (c_den * (2 * a₀ * a₁)) * x + (c_den * a₁ ^ 2) * x ^ 2 := by
      ext x; dsimp only [q, c_den]; ring
    have hc_B2 : c_den * B ^ 2 ≤ 8 := by dsimp only [c_den]; rw [div_mul_eq_mul_div]; exact h4kB2_den
    have hcoef : ∀ u v : ℝ, |u| ≤ (34 / Real.sqrt δ_ang) * B → |v| ≤ (34 / Real.sqrt δ_ang) * B →
        |c_den * (u * v)| ≤ 10000 / δ_ang := by
      intro u v hu hv
      rw [abs_mul, abs_mul, abs_of_nonneg hc_nn]
      have huv : |u| * |v| ≤ (34 ^ 2 / δ_ang) * B ^ 2 := by
        calc |u| * |v| ≤ ((34 / Real.sqrt δ_ang) * B) * ((34 / Real.sqrt δ_ang) * B) :=
              mul_le_mul hu hv (abs_nonneg _) (by positivity)
          _ = (34 ^ 2 / (Real.sqrt δ_ang * Real.sqrt δ_ang)) * B ^ 2 := by ring
          _ = (34 ^ 2 / δ_ang) * B ^ 2 := by rw [Real.mul_self_sqrt hδ.le]
      calc c_den * (|u| * |v|) ≤ c_den * ((34 ^ 2 / δ_ang) * B ^ 2) := mul_le_mul_of_nonneg_left huv hc_nn
        _ = (34 ^ 2 / δ_ang) * (c_den * B ^ 2) := by ring
        _ ≤ (34 ^ 2 / δ_ang) * 8 := mul_le_mul_of_nonneg_left hc_B2 (by positivity)
        _ ≤ 10000 / δ_ang := by
            have : (34 ^ 2 / δ_ang) * 8 = 9248 / δ_ang := by ring
            rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hδ.le
    rw [hq_eq]
    have h0 : |c_den * a₀ ^ 2| ≤ 20000 / δ_ang := by
      rw [sq]; exact (hcoef a₀ a₀ ha₀ ha₀).trans (div_le_div_of_nonneg_right (by norm_num) hδ.le)
    have h1 : |c_den * (2 * a₀ * a₁)| ≤ 20000 / δ_ang := by
      rw [show c_den * (2 * a₀ * a₁) = 2 * (c_den * (a₀ * a₁)) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := hcoef a₀ a₁ ha₀ ha₁
      linarith [show (20000 : ℝ) / δ_ang = 2 * (10000 / δ_ang) by ring]
    have h2 : |c_den * a₁ ^ 2| ≤ 20000 / δ_ang := by
      rw [sq]; exact (hcoef a₁ a₁ ha₁ ha₁).trans (div_le_div_of_nonneg_right (by norm_num) hδ.le)
    exact (iteratedDeriv_quad_poly_le (by positivity) h0 h1 h2 i hs).trans
      (by have : 3 * (20000 / δ_ang) = 60000 / δ_ang := by ring
          rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hδ.le)
  have hm := iteratedDeriv_mul_pow_scale (n := j) one_pos (by positivity) (by positivity)
    (hq_cd.of_le (by exact_mod_cast hj)) (hinvRs_cd.of_le (by exact_mod_cast hj))
    (x := s) (A := 200000 / δ_ang) (B := M_invR / δ_ang ^ 16)
    (fun i hi => by rw [one_pow, mul_one]; exact hq_poly i (hi.trans hj))
    (fun i hi => by rw [one_pow, mul_one]; exact hinvRs_bd s hs i (hi.trans hj)) j le_rfl
  rw [one_pow, mul_one] at hm
  have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 8 := pow_le_pow_right₀ (by norm_num) hj
  calc |iteratedDeriv j f s| ≤ (2 : ℝ) ^ j * (200000 / δ_ang) * (M_invR / δ_ang ^ 16) := hm
    _ = (2 : ℝ) ^ j * ((200000 * M_invR) / δ_ang ^ 17) := by field_simp [hδ.ne']
    _ ≤ (2 : ℝ) ^ 8 * ((200000 * M_invR) / δ_ang ^ 17) := mul_le_mul_of_nonneg_right h2j (by positivity)
    _ ≤ M_cs / δ_ang ^ 17 := by
        calc (2 : ℝ) ^ 8 * ((200000 * M_invR) / δ_ang ^ 17)
            = ((2 : ℝ) ^ 8 * 200000 * M_invR) / δ_ang ^ 17 := by ring
          _ ≤ M_cs / δ_ang ^ 17 := div_le_div_of_nonneg_right hMcs_ge (by positivity)

/-- Helper: order-8 derivative bound for the quadrant cutoff `stepInf ((a₀ + a₁ s) / B_m)`. -/
private lemma s2Phi_quad_step_deriv8 {k D₀ D₁ M₀ M₁ : ℕ} {δ_ang η Kmax C_si : ℝ}
    (hD₀ : 1 ≤ D₀) (hD₁2 : D₁ ≤ 2 * D₀) (hM₀ : 1 ≤ M₀) (hM₁2 : M₁ ≤ 2 * M₀)
    (hδ : 0 < δ_ang) (hδ_le1 : δ_ang ≤ 1) (hη : 0 < η) (hη_le1 : η ≤ 1)
    (hKmax1 : 1 ≤ Kmax) (hCsi : ∀ m ≤ 8, ∀ u : ℝ, |iteratedDeriv m stepInf u| ≤ C_si)
    {z : GaussianInt} (hz_lo : (D₀ : ℤ) ≤ z.norm) {a₀ a₁ t : ℝ}
    (ha₁ : |a₁| ≤ (34 / Real.sqrt δ_ang) * (2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ))) :
    let B_m : ℝ := Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
    let F : ℝ → ℝ := fun s => stepInf ((a₀ + a₁ * s) / B_m)
    ContDiff ℝ 8 F ∧ ∀ j ≤ 8, |iteratedDeriv j F t| ≤ (Kmax * max C_si 1 * 4096 ^ 8) * (1 / (η * δ_ang ^ 17)) ^ j := by
  intro B_m F
  set B : ℝ := 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
  set L_tot : ℝ := 1 / (η * δ_ang ^ 17)
  set C_si1 : ℝ := max C_si 1
  have hD₀R : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hD₁2R : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
  have hM₀R : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hM₁2R : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁2
  have hzR : (D₀ : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast hz_lo
  have hM0z_pos : 0 < (M₀ : ℝ) * (z.norm : ℝ) := mul_pos hM₀R (lt_of_lt_of_le hD₀R hzR)
  have hsqδ_pos : 0 < Real.sqrt δ_ang := Real.sqrt_pos.mpr hδ
  have hL_tot_pos : 0 < L_tot := div_pos zero_lt_one (mul_pos hη (pow_pos hδ 17))
  have hF_cd : ContDiff ℝ 8 F :=
    (stepInf_contDiff 8).comp (((contDiff_const.add (contDiff_const.mul contDiff_id)).div_const B_m))
  refine ⟨hF_cd, fun j hj => ?_⟩
  have hBm_pos : 0 < B_m :=
    div_pos (mul_pos (Real.sqrt_pos.mpr (div_pos hδ (by norm_num))) (Real.rpow_pos_of_pos hM0z_pos _))
      (pow_pos (by norm_num) k)
  have hB_div_Bm : B / B_m ≤ 16 / Real.sqrt δ_ang := by
    have h4p : (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) ≤ 2 * (((M₀ : ℝ) * (z.norm : ℝ)) ^ ((1 : ℝ) / 4)) := by
      have hle16 : (M₁ : ℝ) * (D₁ : ℝ) ≤ 16 * ((M₀ : ℝ) * (z.norm : ℝ)) := by
        have hD2 : (D₁ : ℝ) ≤ 2 * (z.norm : ℝ) := by linarith
        calc (M₁ : ℝ) * (D₁ : ℝ) ≤ (2 * (M₀ : ℝ)) * (2 * (z.norm : ℝ)) :=
              mul_le_mul hM₁2R hD2 (Nat.cast_nonneg D₁) (by positivity)
          _ = 4 * ((M₀ : ℝ) * (z.norm : ℝ)) := by ring
          _ ≤ 16 * ((M₀ : ℝ) * (z.norm : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hM0z_pos.le
      calc ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)
          ≤ (16 * ((M₀ : ℝ) * (z.norm : ℝ))) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) hle16 (by norm_num)
        _ = (16 : ℝ) ^ ((1 : ℝ) / 4) * ((M₀ : ℝ) * (z.norm : ℝ)) ^ ((1 : ℝ) / 4) :=
            Real.mul_rpow (by norm_num) hM0z_pos.le
        _ = 2 * ((M₀ : ℝ) * (z.norm : ℝ)) ^ ((1 : ℝ) / 4) := by
            congr 1; rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
    have hsq16 : Real.sqrt (δ_ang / 16) = Real.sqrt δ_ang / 4 := by
      rw [Real.sqrt_div hδ.le, show Real.sqrt 16 = 4 by norm_num]
    dsimp only [B, B_m]
    rw [hsq16, div_div_div_cancel_right₀ (pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0)),
        div_le_iff₀ (mul_pos (div_pos hsqδ_pos (by norm_num)) (Real.rpow_pos_of_pos hM0z_pos _))]
    have hne : Real.sqrt δ_ang ≠ 0 := hsqδ_pos.ne'
    calc 2 * ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)
        ≤ 2 * (2 * ((M₀ : ℝ) * (z.norm : ℝ)) ^ ((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left h4p (by norm_num)
      _ = 16 / Real.sqrt δ_ang * (Real.sqrt δ_ang / 4 * ((M₀ : ℝ) * (z.norm : ℝ)) ^ ((1 : ℝ) / 4)) := by
          field_simp [hne]; ring
  have ha1_div : |a₁ / B_m| ≤ 4096 * L_tot := by
    rw [abs_div, abs_of_pos hBm_pos]
    calc |a₁| / B_m ≤ ((34 / Real.sqrt δ_ang) * B) / B_m := div_le_div_of_nonneg_right ha₁ hBm_pos.le
      _ = (34 / Real.sqrt δ_ang) * (B / B_m) := by ring
      _ ≤ (34 / Real.sqrt δ_ang) * (16 / Real.sqrt δ_ang) :=
          mul_le_mul_of_nonneg_left hB_div_Bm (div_nonneg (by norm_num) hsqδ_pos.le)
      _ = 544 / δ_ang := by rw [div_mul_div_comm, Real.mul_self_sqrt hδ.le]; ring
      _ ≤ 4096 * L_tot := by
          dsimp only [L_tot]
          have h1 : 1 / δ_ang ≤ 1 / (η * δ_ang ^ 17) := by
            have hηδ : η * δ_ang ^ 17 ≤ δ_ang := by
              have h16 : δ_ang ^ 16 ≤ 1 := pow_le_one₀ hδ.le hδ_le1
              have hprod : η * δ_ang ^ 16 ≤ 1 :=
                (mul_le_mul hη_le1 h16 (pow_nonneg hδ.le 16) zero_le_one).trans_eq (one_mul 1)
              calc η * δ_ang ^ 17 = (η * δ_ang ^ 16) * δ_ang := by ring
                _ ≤ 1 * δ_ang := mul_le_mul_of_nonneg_right hprod hδ.le
                _ = δ_ang := one_mul _
            exact div_le_div_of_nonneg_left zero_le_one (mul_pos hη (pow_pos hδ 17)) hηδ
          calc 544 / δ_ang = 544 * (1 / δ_ang) := by ring
            _ ≤ 544 * (1 / (η * δ_ang ^ 17)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
            _ ≤ 4096 * (1 / (η * δ_ang ^ 17)) :=
                mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg zero_le_one (mul_nonneg hη.le (pow_nonneg hδ.le 17)))
  have hrew : F = fun s => stepInf ((a₁ / B_m) * s + a₀ / B_m) := by ext s; dsimp only [F]; congr 1; ring
  rw [hrew, iteratedDeriv_comp_affine j stepInf (a₁ / B_m) (a₀ / B_m) t, abs_mul, abs_pow]
  have hCnn : 0 ≤ C_si1 := le_trans zero_le_one (le_max_right _ _)
  calc |a₁ / B_m| ^ j * |iteratedDeriv j stepInf _|
      ≤ (4096 * L_tot) ^ j * C_si1 :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha1_div j) ((hCsi j hj _).trans (le_max_left _ _))
          (abs_nonneg _) (pow_nonneg (mul_nonneg (by norm_num) hL_tot_pos.le) j)
    _ = C_si1 * 4096 ^ j * L_tot ^ j := by rw [mul_pow]; ring
    _ ≤ (Kmax * C_si1 * 4096 ^ 8) * L_tot ^ j := by
        have h1 : (4096 : ℝ) ^ j ≤ (4096 : ℝ) ^ 8 := pow_le_pow_right₀ (by norm_num) hj
        have h2 : C_si1 * 4096 ^ j ≤ Kmax * C_si1 * 4096 ^ 8 := by
          calc C_si1 * 4096 ^ j ≤ C_si1 * 4096 ^ 8 := mul_le_mul_of_nonneg_left h1 hCnn
            _ = 1 * (C_si1 * 4096 ^ 8) := (one_mul _).symm
            _ ≤ Kmax * (C_si1 * 4096 ^ 8) := mul_le_mul_of_nonneg_right hKmax1 (mul_nonneg hCnn (by norm_num))
            _ = Kmax * C_si1 * 4096 ^ 8 := by ring
        exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hL_tot_pos.le j)

/-- Helper: combine 8 `C⁸` functions with `A_i * L^j` derivative bounds into their 8-fold product. -/
private lemma iteratedDeriv_mul8_pow_scale {L A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ t : ℝ}
    (hL : 0 < L) (h1 : 0 ≤ A₁) (h2 : 0 ≤ A₂) (h3 : 0 ≤ A₃) (h4 : 0 ≤ A₄)
    (h5 : 0 ≤ A₅) (h6 : 0 ≤ A₆) (h7 : 0 ≤ A₇) (h8 : 0 ≤ A₈)
    {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : ℝ → ℝ}
    (hc₁ : ContDiff ℝ 8 f₁) (hc₂ : ContDiff ℝ 8 f₂) (hc₃ : ContDiff ℝ 8 f₃) (hc₄ : ContDiff ℝ 8 f₄)
    (hc₅ : ContDiff ℝ 8 f₅) (hc₆ : ContDiff ℝ 8 f₆) (hc₇ : ContDiff ℝ 8 f₇) (hc₈ : ContDiff ℝ 8 f₈)
    (hb₁ : ∀ j ≤ 8, |iteratedDeriv j f₁ t| ≤ A₁ * L ^ j)
    (hb₂ : ∀ j ≤ 8, |iteratedDeriv j f₂ t| ≤ A₂ * L ^ j)
    (hb₃ : ∀ j ≤ 8, |iteratedDeriv j f₃ t| ≤ A₃ * L ^ j)
    (hb₄ : ∀ j ≤ 8, |iteratedDeriv j f₄ t| ≤ A₄ * L ^ j)
    (hb₅ : ∀ j ≤ 8, |iteratedDeriv j f₅ t| ≤ A₅ * L ^ j)
    (hb₆ : ∀ j ≤ 8, |iteratedDeriv j f₆ t| ≤ A₆ * L ^ j)
    (hb₇ : ∀ j ≤ 8, |iteratedDeriv j f₇ t| ≤ A₇ * L ^ j)
    (hb₈ : ∀ j ≤ 8, |iteratedDeriv j f₈ t| ≤ A₈ * L ^ j) :
    |iteratedDeriv 8 (((f₁ * f₂) * (f₃ * f₄)) * ((f₅ * f₆) * (f₇ * f₈))) t| ≤
      ((2 : ℝ) ^ 8) ^ 7 * A₁ * A₂ * A₃ * A₄ * A₅ * A₆ * A₇ * A₈ * L ^ 8 := by
  have hp1 := iteratedDeriv_mul_pow_scale hL h1 h2 hc₁ hc₂ hb₁ hb₂
  have hp2 := iteratedDeriv_mul_pow_scale hL h3 h4 hc₃ hc₄ hb₃ hb₄
  have hp3 := iteratedDeriv_mul_pow_scale hL h5 h6 hc₅ hc₆ hb₅ hb₆
  have hp4 := iteratedDeriv_mul_pow_scale hL h7 h8 hc₇ hc₈ hb₇ hb₈
  have hp12 := iteratedDeriv_mul_pow_scale hL (by positivity) (by positivity) (hc₁.mul hc₂) (hc₃.mul hc₄) hp1 hp2
  have hp34 := iteratedDeriv_mul_pow_scale hL (by positivity) (by positivity) (hc₅.mul hc₆) (hc₇.mul hc₈) hp3 hp4
  have hp := iteratedDeriv_mul_pow_scale hL (by positivity) (by positivity)
    ((hc₁.mul hc₂).mul (hc₃.mul hc₄)) ((hc₅.mul hc₆).mul (hc₇.mul hc₈)) hp12 hp34 8 le_rfl
  exact hp.trans_eq (by ring)

/-- Unified order-8 derivative bound for `s2PhiLo` and `s2PhiHi` along any rescaled affine curve
`γ(t) = (v₀ + v₁ * t, α_r * (v₀ + v₁ * t) + (u₀ + u₁ * t))` with `|v₀|, |v₁| ≤ B` and `|u₀|, |u₁| ≤ W`. -/
lemma exists_s2Phi_affine_deriv8_bound :
    ∃ C_d8 : ℝ, 0 < C_d8 ∧
      ∀ {k D₀ D₁ M₀ M₁ : ℕ} {δ_ang η : ℝ},
        1 ≤ D₀ → D₀ ≤ D₁ → D₁ ≤ 2 * D₀ →
        1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
        0 < δ_ang → δ_ang ≤ 1 / 4 → 0 < η → η ≤ δ_ang / 4 →
        ∀ {z₁ z₂ : GaussianInt},
          (D₀ : ℤ) ≤ z₁.norm → z₁.norm ≤ (D₁ : ℤ) →
          (D₀ : ℤ) ≤ z₂.norm → z₂.norm ≤ (D₁ : ℤ) →
          gCross z₁ z₂ ≠ 0 → 0 < z₁.re * z₂.re + z₁.im * z₂.im →
          let α_r : ℝ := Real.sqrt (Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ))
          let B : ℝ := 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
          let W : ℝ := (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B
          ∀ {v₀ v₁ u₀ u₁ : ℝ}, |v₀| ≤ B → |v₁| ≤ B → |u₀| ≤ W → |u₁| ≤ W →
            ∀ t ∈ Set.Icc (-1 : ℝ) 1,
              |iteratedDeriv 8 (fun s => s2PhiLo k M₀ M₁ δ_ang η z₁ z₂
                (v₀ + v₁ * s, α_r * (v₀ + v₁ * s) + (u₀ + u₁ * s))) t| ≤
                C_d8 / (η ^ 8 * δ_ang ^ 136) ∧
              |iteratedDeriv 8 (fun s => s2PhiHi k M₀ M₁ δ_ang η z₁ z₂
                (v₀ + v₁ * s, α_r * (v₀ + v₁ * s) + (u₀ + u₁ * s))) t| ≤
                C_d8 / (η ^ 8 * δ_ang ^ 136) := by
  -- Pre-fetch universal Faà di Bruno constants for `j ≤ 8`
  obtain ⟨C_sis, hCsis1, hCsis⟩ := exists_safeInvSqrt_deriv_bound 8
  obtain ⟨C_sc, hCsc1, hCsc⟩ := exists_stepCinf_deriv_bound
  obtain ⟨C_si, hCsi_pos, hCsi⟩ := exists_stepInf_deriv_bound
  have hK_all : ∀ j ∈ Finset.range 9, ∃ K : ℝ, 0 < K ∧
      ∀ (S T : Set ℝ) (A L M : ℝ), 0 ≤ A → 1 ≤ L → 1 ≤ M →
        ∀ (f g : ℝ → ℝ), ContDiff ℝ j f → ContDiff ℝ j g →
          (∀ x ∈ S, g x ∈ T) →
          (∀ i ≤ j, ∀ y ∈ T, |iteratedDeriv i f y| ≤ A * L ^ i) →
          (∀ i, 1 ≤ i → i ≤ j → ∀ x ∈ S, |iteratedDeriv i g x| ≤ M) →
          ∀ x ∈ S, |iteratedDeriv j (fun t => f (g t)) x| ≤ K * A * (L * M) ^ j :=
    fun j _ => iteratedDeriv_comp_bound j
  choose Kf hKf_pos hKf_bd using hK_all
  let Kmax : ℝ := 1 + ∑ j ∈ Finset.range 9, if hj : j ∈ Finset.range 9 then Kf j hj else 0
  have hKmax_ge : ∀ j ≤ 8, ∀ hj : j ∈ Finset.range 9, Kf j hj ≤ Kmax := by
    intro j _ hj
    have hsingle := Finset.single_le_sum (f := fun i => if hi : i ∈ Finset.range 9 then Kf i hi else 0)
      (fun i hi => by simp [hi, (hKf_pos i hi).le]) hj
    simp only [hj, ↓reduceDIte] at hsingle
    dsimp only [Kmax]; linarith
  have hKmax1 : 1 ≤ Kmax := by
    have : 0 ≤ ∑ j ∈ Finset.range 9, if hj : j ∈ Finset.range 9 then Kf j hj else 0 :=
      Finset.sum_nonneg fun i hi => by simp [hi, (hKf_pos i hi).le]
    dsimp only [Kmax]; linarith
  let C_si1 : ℝ := max C_si 1
  -- Assemble explicit universal upper constant `C_d8`
  let M_w : ℝ := 100000
  let M_wn : ℝ := 2 * (2 ^ 8 * (3 * M_w) * (3 * M_w))
  let M_invR : ℝ := Kmax * C_sis * (M_wn) ^ 8
  let M_cs : ℝ := 2 * (2 ^ 8 * (3 * M_w) * M_invR) + (2 ^ 8 * 200000 * M_invR)
  let A_rad : ℝ := Kmax * C_sc * (4 * M_wn) ^ 8
  let A_ang : ℝ := Kmax * C_si1 * (M_cs) ^ 8
  let A_quad : ℝ := Kmax * C_si1 * (4096) ^ 8
  let C_d8 : ℝ := ((2 : ℝ) ^ 8) ^ 7 * A_rad ^ 2 * A_ang ^ 4 * A_quad ^ 2
  have hC_d8_pos : 0 < C_d8 := by positivity
  refine ⟨C_d8, hC_d8_pos, fun {k D₀ D₁ M₀ M₁ δ_ang η} hD₀ hD₀₁ hD₁2 hM₀ hM₀₁ hM₁2 hδ hδ4 hη hη4 {z₁ z₂} hz₁_lo hz₁_hi hz₂_lo hz₂_hi hΔ hdot => ?_⟩
  intro α_r B W v₀ v₁ u₀ u₁ hv₀ hv₁ hu₀ hu₁ t ht
  have hη8 : η ≤ 1 / 8 := by linarith
  have hδ_le1 : δ_ang ≤ 1 := by linarith
  have hη_le1 : η ≤ 1 := by linarith
  have hD₀R : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hD₁R : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (hD₀.trans hD₀₁)
  have hD₁2R : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
  have hM₀R : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (hM₀.trans hM₀₁)
  have hM₁2R : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁2
  have hz₁_pos : 0 < z₁.norm := by omega
  have hz₂_pos : 0 < z₂.norm := by omega
  have hz₁R_lo : (D₀ : ℝ) ≤ (z₁.norm : ℝ) := by exact_mod_cast hz₁_lo
  have hz₁R_hi : (z₁.norm : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hz₁_hi
  have hz₂R_lo : (D₀ : ℝ) ≤ (z₂.norm : ℝ) := by exact_mod_cast hz₂_lo
  have hz₂R_hi : (z₂.norm : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hz₂_hi
  have hΔR_pos : 0 < |(gCross z₁ z₂ : ℝ)| := abs_pos.mpr (by exact_mod_cast hΔ)
  have hB_pos : 0 < B := by positivity
  have hB_sq : B ^ 2 = 4 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) / (4 ^ k : ℝ) := by
    dsimp only [B]
    have h4eq : ((2 ^ k : ℝ) ^ 2) = (4 ^ k : ℝ) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hrp : (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [div_pow, mul_pow, hrp, h4eq]; ring
  have h4kB2 : (4 ^ k : ℝ) * B ^ 2 = 4 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by
    rw [hB_sq]; field_simp [(by positivity : (4 ^ k : ℝ) ≠ 0)]
  -- Basic geometric bounds: `α_r ≤ 2`, `|Δ| ≤ D₁`, `|z_j.re|, |z_j.im| ≤ √(z_j.norm) ≤ √D₁`, `W ≤ (32/√δ_ang) * B`
  have hα2 : α_r ^ 2 = Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ) := Real.sq_sqrt (by positivity)
  have hα_le2 : α_r ≤ 2 := by
    have hsq : α_r ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num, hα2, div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      have : Real.sqrt (z₂.norm : ℝ) ≤ 2 * Real.sqrt (z₁.norm : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith [Real.sqrt_nonneg (z₁.norm : ℝ)]
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp hsq
  have hα_nn : 0 ≤ α_r := Real.sqrt_nonneg _
  have hΔ_le_D1 : |(gCross z₁ z₂ : ℝ)| ≤ (D₁ : ℝ) := by
    have hsq : (gCross z₁ z₂ : ℝ) ^ 2 ≤ (D₁ : ℝ) ^ 2 := by
      have hlag : ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ)) ^ 2 + (gCross z₁ z₂ : ℝ) ^ 2 =
          (z₁.norm : ℝ) * (z₂.norm : ℝ) := by
        unfold gCross; rw [gnorm_eq, gnorm_eq]; push_cast; ring
      have hprod : (z₁.norm : ℝ) * (z₂.norm : ℝ) ≤ (D₁ : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul hz₁R_hi hz₂R_hi (by positivity) (by positivity)
      linarith [sq_nonneg ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ))]
    exact (sq_le_sq₀ (abs_nonneg _) hD₁R.le).mp (by rw [sq_abs]; exact hsq)
  have hre_le : ∀ z : GaussianInt, 0 < z.norm → |(z.re : ℝ)| ≤ Real.sqrt (z.norm : ℝ) ∧ |(z.im : ℝ)| ≤ Real.sqrt (z.norm : ℝ) := by
    intro z hz
    have hn : (z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2 = (z.norm : ℝ) := by rw [gnorm_eq]; push_cast; ring
    have hzR : (0 : ℝ) < (z.norm : ℝ) := by exact_mod_cast hz
    exact ⟨(sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [sq_abs, Real.sq_sqrt hzR.le]; linarith [sq_nonneg (z.im : ℝ)]),
           (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [sq_abs, Real.sq_sqrt hzR.le]; linarith [sq_nonneg (z.re : ℝ)])⟩
  have hW_le : W ≤ (32 / Real.sqrt δ_ang) * B := by
    dsimp only [W]
    have hrat : |(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ) ≤ 1 := (div_le_one hD₁R).mpr hΔ_le_D1
    have hnn : 0 ≤ (32 / Real.sqrt δ_ang) * B := by positivity
    calc (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B
        = (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * ((32 / Real.sqrt δ_ang) * B) := by ring
      _ ≤ 1 * ((32 / Real.sqrt δ_ang) * B) := mul_le_mul_of_nonneg_right hrat hnn
      _ = (32 / Real.sqrt δ_ang) * B := one_mul _
  -- Step 1: Bound the rescaled `w1(s) = (wMap (γ s)).1 / √M₁` and `w2(s) = (wMap (γ s)).2 / √M₁`
  -- Both are quadratic polynomials with coefficients `≤ M_w / δ_ang`!
  set γ : ℝ → ℝ × ℝ := fun s => (v₀ + v₁ * s, α_r * (v₀ + v₁ * s) + (u₀ + u₁ * s))
  set w1s : ℝ → ℝ := fun s => (wMap k z₁ z₂ (γ s)).1 / Real.sqrt (M₁ : ℝ)
  set w2s : ℝ → ℝ := fun s => (wMap k z₁ z₂ (γ s)).2 / Real.sqrt (M₁ : ℝ)
  have hw_poly_bd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ j ≤ 8,
      |iteratedDeriv j w1s s| ≤ 3 * (M_w / δ_ang) ∧ |iteratedDeriv j w2s s| ≤ 3 * (M_w / δ_ang) :=
    s2Phi_w_poly_deriv_bound hD₀ hD₀₁ hD₁2 (hM₀.trans hM₀₁) hδ hδ4 hz₁_lo hz₁_hi hz₂_lo hz₂_hi hΔ hdot hv₀ hv₁ hu₀ hu₁
  -- Step 2: Bound `wn_s(s) = wn(γ s) / M₁ = w1s(s)^2 + w2s(s)^2`
  set wns : ℝ → ℝ := fun s => w1s s ^ 2 + w2s s ^ 2
  have hw1_cd : ContDiff ℝ 8 w1s := by dsimp only [w1s, wMap, γ]; fun_prop
  have hw2_cd : ContDiff ℝ 8 w2s := by dsimp only [w2s, wMap, γ]; fun_prop
  have hwn_cd : ContDiff ℝ 8 wns := (hw1_cd.pow 2).add (hw2_cd.pow 2)
  have hwn_bd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ j ≤ 8, |iteratedDeriv j wns s| ≤ M_wn / δ_ang ^ 2 := by
    intro s hs j hj
    have hsq_bd : ∀ f : ℝ → ℝ, ContDiff ℝ 8 f →
        (∀ i ≤ 8, |iteratedDeriv i f s| ≤ 3 * (M_w / δ_ang)) →
        |iteratedDeriv j (fun x => f x ^ 2) s| ≤ (2 ^ 8 * (3 * M_w) * (3 * M_w)) / δ_ang ^ 2 := by
      intro f hf hfb
      have hrew : (fun x => f x ^ 2) = f * f := by ext x; simp [sq]
      rw [hrew]
      have h1 := iteratedDeriv_mul_pow_scale (n := j) one_pos (by positivity) (by positivity)
        (hf.of_le (by exact_mod_cast hj)) (hf.of_le (by exact_mod_cast hj)) (x := s)
        (A := 3 * (M_w / δ_ang)) (B := 3 * (M_w / δ_ang))
        (fun i hi => by rw [one_pow, mul_one]; exact hfb i (hi.trans hj))
        (fun i hi => by rw [one_pow, mul_one]; exact hfb i (hi.trans hj)) j le_rfl
      rw [one_pow, mul_one] at h1
      have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 8 := pow_le_pow_right₀ (by norm_num) hj
      calc |iteratedDeriv j (f * f) s| ≤ (2 : ℝ) ^ j * (3 * (M_w / δ_ang)) * (3 * (M_w / δ_ang)) := h1
        _ = (2 : ℝ) ^ j * (((3 * M_w) * (3 * M_w)) / δ_ang ^ 2) := by ring
        _ ≤ (2 : ℝ) ^ 8 * (((3 * M_w) * (3 * M_w)) / δ_ang ^ 2) := mul_le_mul_of_nonneg_right h2j (by positivity)
        _ = (2 ^ 8 * (3 * M_w) * (3 * M_w)) / δ_ang ^ 2 := by ring
    have hadd : wns = (fun x => w1s x ^ 2) + (fun x => w2s x ^ 2) := rfl
    rw [hadd, iteratedDeriv_add (((hw1_cd.pow 2).of_le (by exact_mod_cast hj)).contDiffAt.of_le le_rfl)
        (((hw2_cd.pow 2).of_le (by exact_mod_cast hj)).contDiffAt.of_le le_rfl)]
    have h1 := hsq_bd w1s hw1_cd (fun i hi => (hw_poly_bd s hs i hi).1)
    have h2 := hsq_bd w2s hw2_cd (fun i hi => (hw_poly_bd s hs i hi).2)
    have htri := abs_add_le (iteratedDeriv j (fun x => w1s x ^ 2) s) (iteratedDeriv j (fun x => w2s x ^ 2) s)
    dsimp only [M_wn]
    linarith [show 2 * (2 ^ 8 * (3 * M_w) * (3 * M_w)) / δ_ang ^ 2 =
      2 * (2 ^ 8 * (3 * M_w) * (3 * M_w) / δ_ang ^ 2) by ring]
  -- Step 3: Bound `invR_s(s) = safeInvSqrt (wns s)` via `iteratedDeriv_comp_bound`
  set invRs : ℝ → ℝ := fun s => safeInvSqrt (wns s)
  have hinvRs_cd : ContDiff ℝ 8 invRs := (safeInvSqrt_contDiff 8).comp hwn_cd
  have hinvRs_bd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ j ≤ 8, |iteratedDeriv j invRs s| ≤ M_invR / δ_ang ^ 16 := by
    intro s hs j hj
    have hj9 : j ∈ Finset.range 9 := Finset.mem_range.mpr (by omega)
    have hMge1 : 1 ≤ M_wn / δ_ang ^ 2 := by
      have hδ2 : δ_ang ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ_le1
      rw [le_div_iff₀ (by positivity)]; dsimp only [M_wn, M_w]; linarith
    have h1 := hKf_bd j hj9 (Set.Icc (-1 : ℝ) 1) Set.univ C_sis 1 (M_wn / δ_ang ^ 2)
      (by linarith) le_rfl hMge1 safeInvSqrt wns
      ((safeInvSqrt_contDiff 8).of_le (by exact_mod_cast hj))
      (hwn_cd.of_le (by exact_mod_cast hj))
      (fun _ _ => Set.mem_univ _)
      (fun i hi y _ => by rw [one_pow, mul_one]; exact hCsis i (hi.trans hj) y)
      (fun i _ hi x hx => hwn_bd x hx i (hi.trans hj)) s hs
    have hKf_le := hKmax_ge j hj hj9
    have hpow_le : (M_wn / δ_ang ^ 2) ^ j ≤ (M_wn / δ_ang ^ 2) ^ 8 := pow_le_pow_right₀ hMge1 hj
    calc |iteratedDeriv j invRs s| ≤ Kf j hj9 * C_sis * (1 * (M_wn / δ_ang ^ 2)) ^ j := h1
      _ = Kf j hj9 * C_sis * (M_wn / δ_ang ^ 2) ^ j := by rw [one_mul]
      _ ≤ Kmax * C_sis * (M_wn / δ_ang ^ 2) ^ 8 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hKf_le (by linarith)) hpow_le (by positivity) (by positivity)
      _ = M_invR / δ_ang ^ 16 := by dsimp only [M_invR]; rw [div_pow, ← pow_mul]; ring
  -- Step 4: Bound `c₁(s), s₁(s), c₂(s), s₂(s)` all by `M_cs / δ_ang ^ 17`
  set c1s : ℝ → ℝ := fun s => (w1s s * ((z₁.re : ℝ) / Real.sqrt (z₁.norm : ℝ)) - w2s s * ((z₁.im : ℝ) / Real.sqrt (z₁.norm : ℝ))) * invRs s
  set c2s : ℝ → ℝ := fun s => (w1s s * ((z₂.re : ℝ) / Real.sqrt (z₂.norm : ℝ)) - w2s s * ((z₂.im : ℝ) / Real.sqrt (z₂.norm : ℝ))) * invRs s
  set s1s : ℝ → ℝ := fun s => ((4 ^ k : ℝ) * (γ s).1 ^ 2 / (Real.sqrt (M₁ : ℝ) * Real.sqrt (z₁.norm : ℝ))) * invRs s
  set s2s : ℝ → ℝ := fun s => ((4 ^ k : ℝ) * (γ s).2 ^ 2 / (Real.sqrt (M₁ : ℝ) * Real.sqrt (z₂.norm : ℝ))) * invRs s
  have hc_bd : ∀ (z : GaussianInt), 0 < z.norm →
      let f : ℝ → ℝ := fun s => (w1s s * ((z.re : ℝ) / Real.sqrt (z.norm : ℝ)) - w2s s * ((z.im : ℝ) / Real.sqrt (z.norm : ℝ))) * invRs s
      ContDiff ℝ 8 f ∧ ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ j ≤ 8, |iteratedDeriv j f s| ≤ M_cs / δ_ang ^ 17 := by
    intro z hz f
    have hcd_lin : ContDiff ℝ 8 (fun s => w1s s * ((z.re : ℝ) / Real.sqrt (z.norm : ℝ)) - w2s s * ((z.im : ℝ) / Real.sqrt (z.norm : ℝ))) :=
      (hw1_cd.mul contDiff_const).sub (hw2_cd.mul contDiff_const)
    refine ⟨hcd_lin.mul hinvRs_cd, fun s hs j hj => ?_⟩
    have hzr : |(z.re : ℝ) / Real.sqrt (z.norm : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by exact_mod_cast hz))]
      exact (div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast hz))).mpr (hre_le z hz).1
    have hzi : |(z.im : ℝ) / Real.sqrt (z.norm : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by exact_mod_cast hz))]
      exact (div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast hz))).mpr (hre_le z hz).2
    have hlin_bd : ∀ i ≤ j, |iteratedDeriv i (fun x => w1s x * ((z.re : ℝ) / Real.sqrt (z.norm : ℝ)) -
        w2s x * ((z.im : ℝ) / Real.sqrt (z.norm : ℝ))) s| ≤ 2 * (3 * (M_w / δ_ang)) := by
      intro i hi
      have hsub : (fun x => w1s x * ((z.re : ℝ) / Real.sqrt (z.norm : ℝ)) - w2s x * ((z.im : ℝ) / Real.sqrt (z.norm : ℝ))) =
          (fun x => ((z.re : ℝ) / Real.sqrt (z.norm : ℝ)) * w1s x) - (fun x => ((z.im : ℝ) / Real.sqrt (z.norm : ℝ)) * w2s x) := by
        ext x; simp only [Pi.sub_apply]; ring
      rw [hsub, iteratedDeriv_sub (((contDiff_const.mul hw1_cd).of_le (by exact_mod_cast (hi.trans hj))).contDiffAt.of_le le_rfl)
          (((contDiff_const.mul hw2_cd).of_le (by exact_mod_cast (hi.trans hj))).contDiffAt.of_le le_rfl),
          iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
      have htri := abs_sub ((((z.re : ℝ) / Real.sqrt (z.norm : ℝ)) * iteratedDeriv i w1s s))
        ((((z.im : ℝ) / Real.sqrt (z.norm : ℝ)) * iteratedDeriv i w2s s))
      have h1 : |((z.re : ℝ) / Real.sqrt (z.norm : ℝ)) * iteratedDeriv i w1s s| ≤ 3 * (M_w / δ_ang) := by
        rw [abs_mul]; exact (mul_le_mul hzr (hw_poly_bd s hs i (hi.trans hj)).1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2 : |((z.im : ℝ) / Real.sqrt (z.norm : ℝ)) * iteratedDeriv i w2s s| ≤ 3 * (M_w / δ_ang) := by
        rw [abs_mul]; exact (mul_le_mul hzi (hw_poly_bd s hs i (hi.trans hj)).2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      linarith
    have hm := iteratedDeriv_mul_pow_scale (n := j) one_pos (by positivity) (by positivity)
      (hcd_lin.of_le (by exact_mod_cast hj)) (hinvRs_cd.of_le (by exact_mod_cast hj))
      (x := s) (A := 2 * (3 * (M_w / δ_ang))) (B := M_invR / δ_ang ^ 16)
      (fun i hi => by rw [one_pow, mul_one]; exact hlin_bd i hi)
      (fun i hi => by rw [one_pow, mul_one]; exact hinvRs_bd s hs i (hi.trans hj)) j le_rfl
    rw [one_pow, mul_one] at hm
    have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 8 := pow_le_pow_right₀ (by norm_num) hj
    calc |iteratedDeriv j f s| ≤ (2 : ℝ) ^ j * (2 * (3 * (M_w / δ_ang))) * (M_invR / δ_ang ^ 16) := hm
      _ = (2 : ℝ) ^ j * ((2 * (3 * M_w) * M_invR) / δ_ang ^ 17) := by field_simp [hδ.ne']
      _ ≤ (2 : ℝ) ^ 8 * ((2 * (3 * M_w) * M_invR) / δ_ang ^ 17) := mul_le_mul_of_nonneg_right h2j (by positivity)
      _ ≤ M_cs / δ_ang ^ 17 := by
          have hle : 2 * (2 ^ 8 * (3 * M_w) * M_invR) ≤ M_cs := by
            dsimp only [M_cs]; exact le_add_of_nonneg_right (by positivity)
          calc (2 : ℝ) ^ 8 * ((2 * (3 * M_w) * M_invR) / δ_ang ^ 17)
              = (2 * (2 ^ 8 * (3 * M_w) * M_invR)) / δ_ang ^ 17 := by ring
            _ ≤ M_cs / δ_ang ^ 17 := div_le_div_of_nonneg_right hle (by positivity)
  have hs_bd : ∀ (z : GaussianInt) (a₀ a₁ : ℝ), (D₀ : ℤ) ≤ z.norm →
      |a₀| ≤ (34 / Real.sqrt δ_ang) * B → |a₁| ≤ (34 / Real.sqrt δ_ang) * B →
      let f : ℝ → ℝ := fun s => ((4 ^ k : ℝ) * (a₀ + a₁ * s) ^ 2 / (Real.sqrt (M₁ : ℝ) * Real.sqrt (z.norm : ℝ))) * invRs s
      ContDiff ℝ 8 f ∧ ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ j ≤ 8, |iteratedDeriv j f s| ≤ M_cs / δ_ang ^ 17 :=
    fun z a₀ a₁ hz_lo ha₀ ha₁ => s2Phi_s_factor_deriv8 hD₀ hD₁2 (hM₀.trans hM₀₁) hδ (by positivity)
      (by dsimp only [M_cs]; exact le_add_of_nonneg_left (by positivity)) hz_lo ha₀ ha₁ hinvRs_cd hinvRs_bd
  have h1_le_inv_sq : (1 : ℝ) ≤ 1 / Real.sqrt δ_ang := (one_le_div (Real.sqrt_pos.mpr hδ)).mpr
    (Real.sqrt_le_one.mpr hδ_le1)
  have h34_ge1 : (1 : ℝ) ≤ 34 / Real.sqrt δ_ang := by
    have : 34 / Real.sqrt δ_ang = 34 * (1 / Real.sqrt δ_ang) := by ring
    linarith
  have hv0_34 : |v₀| ≤ (34 / Real.sqrt δ_ang) * B :=
    hv₀.trans (le_mul_of_one_le_left hB_pos.le h34_ge1)
  have hv1_34 : |v₁| ≤ (34 / Real.sqrt δ_ang) * B :=
    hv₁.trans (le_mul_of_one_le_left hB_pos.le h34_ge1)
  have hb2_0_34 : |α_r * v₀ + u₀| ≤ (34 / Real.sqrt δ_ang) * B := by
    calc |α_r * v₀ + u₀| ≤ |α_r * v₀| + |u₀| := abs_add_le _ _
      _ = α_r * |v₀| + |u₀| := by rw [abs_mul, abs_of_nonneg hα_nn]
      _ ≤ 2 * B + (32 / Real.sqrt δ_ang) * B := by linarith [mul_le_mul hα_le2 hv₀ (abs_nonneg _) (by norm_num), hu₀.trans hW_le]
      _ ≤ (34 / Real.sqrt δ_ang) * B := by
          have h2le : 2 * B ≤ (2 / Real.sqrt δ_ang) * B :=
            mul_le_mul_of_nonneg_right (by rw [show 2 / Real.sqrt δ_ang = 2 * (1 / Real.sqrt δ_ang) by ring]; linarith) hB_pos.le
          have : (2 / Real.sqrt δ_ang) * B + (32 / Real.sqrt δ_ang) * B = (34 / Real.sqrt δ_ang) * B := by ring
          linarith
  have hb2_1_34 : |α_r * v₁ + u₁| ≤ (34 / Real.sqrt δ_ang) * B := by
    calc |α_r * v₁ + u₁| ≤ |α_r * v₁| + |u₁| := abs_add_le _ _
      _ = α_r * |v₁| + |u₁| := by rw [abs_mul, abs_of_nonneg hα_nn]
      _ ≤ 2 * B + (32 / Real.sqrt δ_ang) * B := by linarith [mul_le_mul hα_le2 hv₁ (abs_nonneg _) (by norm_num), hu₁.trans hW_le]
      _ ≤ (34 / Real.sqrt δ_ang) * B := by
          have h2le : 2 * B ≤ (2 / Real.sqrt δ_ang) * B :=
            mul_le_mul_of_nonneg_right (by rw [show 2 / Real.sqrt δ_ang = 2 * (1 / Real.sqrt δ_ang) by ring]; linarith) hB_pos.le
          have : (2 / Real.sqrt δ_ang) * B + (32 / Real.sqrt δ_ang) * B = (34 / Real.sqrt δ_ang) * B := by ring
          linarith
  obtain ⟨hc1_cd, hc1_bd⟩ := hc_bd z₁ hz₁_pos
  obtain ⟨hc2_cd, hc2_bd⟩ := hc_bd z₂ hz₂_pos
  obtain ⟨hs1_cd, hs1_bd⟩ := hs_bd z₁ v₀ v₁ hz₁_lo hv0_34 hv1_34
  obtain ⟨hs2_cd, hs2_bd⟩ := hs_bd z₂ (α_r * v₀ + u₀) (α_r * v₁ + u₁) hz₂_lo hb2_0_34 hb2_1_34
  -- Step 5: Compose each of the 8 smooth factors with `L_tot = 1 / (η * δ_ang ^ 17)`
  set L_tot : ℝ := 1 / (η * δ_ang ^ 17)
  have hL_tot_pos : 0 < L_tot := by positivity
  have hL_tot_ge1 : 1 ≤ L_tot := by
    rw [le_div_iff₀ (by positivity)]
    have h17 : δ_ang ^ 17 ≤ 1 := pow_le_one₀ hδ.le hδ_le1
    have hprod : η * δ_ang ^ 17 ≤ 1 := (mul_le_mul hη_le1 h17 (by positivity) zero_le_one).trans_eq (one_mul 1)
    linarith
  have hcomp_rad : ∀ (isHi : Bool) (a b : ℝ), |a| ≤ 4 →
      let F : ℝ → ℝ := fun s => (if isHi then stepCinfHi η else stepCinfLo η) (a * wns s + b)
      ContDiff ℝ 8 F ∧ ∀ j ≤ 8, |iteratedDeriv j F t| ≤ A_rad * L_tot ^ j := by
    intro isHi a b ha F
    have hstep_cd : ContDiff ℝ 8 (if isHi then stepCinfHi η else stepCinfLo η) := by
      cases isHi
      · exact stepCinfLo_contDiff 8 η
      · exact stepCinfHi_contDiff 8 η
    have hg_cd : ContDiff ℝ 8 (fun s => a * wns s + b) := (contDiff_const.mul hwn_cd).add contDiff_const
    refine ⟨hstep_cd.comp hg_cd, fun j hj => ?_⟩
    have hj9 : j ∈ Finset.range 9 := Finset.mem_range.mpr (by omega)
    have hMge1 : 1 ≤ 4 * M_wn / δ_ang ^ 2 := by
      have : δ_ang ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ_le1
      rw [le_div_iff₀ (by positivity)]; dsimp only [M_wn, M_w]; linarith
    have hLge1 : 1 ≤ 1 / η := (one_le_div hη).mpr hη_le1
    have h1 := hKf_bd j hj9 (Set.Icc (-1 : ℝ) 1) Set.univ C_sc (1 / η) (4 * M_wn / δ_ang ^ 2)
      (by linarith) hLge1 hMge1 (if isHi then stepCinfHi η else stepCinfLo η) (fun s => a * wns s + b)
      (hstep_cd.of_le (by exact_mod_cast hj)) (hg_cd.of_le (by exact_mod_cast hj))
      (fun _ _ => Set.mem_univ _)
      (fun i hi y _ => by
        rw [one_div_pow, mul_one_div]
        cases isHi
        · exact (hCsc η hη hη8 i (hi.trans hj) y).1
        · exact (hCsc η hη hη8 i (hi.trans hj) y).2)
      (fun i hi1 hi x hx => by
        have hadd : (fun s => a * wns s + b) = (fun s => a * wns s) + (fun _ => b) := rfl
        rw [hadd, iteratedDeriv_add (((contDiff_const.mul hwn_cd).of_le (by exact_mod_cast (hi.trans hj))).contDiffAt.of_le le_rfl)
            (contDiff_const.contDiffAt.of_le le_rfl)]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rw [iteratedDeriv_const_eq_zero (m + 1) b x (Nat.succ_pos m), add_zero, iteratedDeriv_const_mul_field, abs_mul]
        calc |a| * |iteratedDeriv (m + 1) wns x| ≤ 4 * (M_wn / δ_ang ^ 2) :=
              mul_le_mul ha (hwn_bd x hx (m + 1) (hi.trans hj)) (abs_nonneg _) (by norm_num)
          _ = 4 * M_wn / δ_ang ^ 2 := by ring) t ht
    have hstep_le : ((1 / η) * (4 * M_wn / δ_ang ^ 2)) ^ j ≤ (4 * M_wn) ^ 8 * L_tot ^ j := by
      have hrat : (1 / η) * (4 * M_wn / δ_ang ^ 2) ≤ (4 * M_wn) * L_tot := by
        dsimp only [L_tot]
        have hδ15 : δ_ang ^ 17 ≤ δ_ang ^ 2 := pow_le_pow_of_le_one hδ.le hδ_le1 (by norm_num)
        have h1 : 1 / (η * δ_ang ^ 2) ≤ 1 / (η * δ_ang ^ 17) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hδ15 hη.le)
        calc (1 / η) * (4 * M_wn / δ_ang ^ 2) = (4 * M_wn) * (1 / (η * δ_ang ^ 2)) := by ring
          _ ≤ (4 * M_wn) * (1 / (η * δ_ang ^ 17)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      calc ((1 / η) * (4 * M_wn / δ_ang ^ 2)) ^ j ≤ ((4 * M_wn) * L_tot) ^ j :=
            pow_le_pow_left₀ (by positivity) hrat j
        _ = (4 * M_wn) ^ j * L_tot ^ j := mul_pow _ _ _
        _ ≤ (4 * M_wn) ^ 8 * L_tot ^ j :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by dsimp only [M_wn, M_w]; norm_num) hj) (by positivity)
    calc |iteratedDeriv j F t| ≤ Kf j hj9 * C_sc * ((1 / η) * (4 * M_wn / δ_ang ^ 2)) ^ j := h1
      _ ≤ Kmax * C_sc * ((4 * M_wn) ^ 8 * L_tot ^ j) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hKmax_ge j hj hj9) (by linarith)) hstep_le (by positivity) (by positivity)
      _ = A_rad * L_tot ^ j := by dsimp only [A_rad]; ring
  have hcomp_ang : ∀ (g : ℝ → ℝ) (shift : ℝ), ContDiff ℝ 8 g →
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ i ≤ 8, |iteratedDeriv i g s| ≤ M_cs / δ_ang ^ 17) →
      let F : ℝ → ℝ := fun s => stepInf ((g s + shift) / η)
      ContDiff ℝ 8 F ∧ ∀ j ≤ 8, |iteratedDeriv j F t| ≤ A_ang * L_tot ^ j := by
    intro g shift hg_cd hg_bd F
    have hF_eq : F = fun s => (fun y => stepInf ((y + shift) / η)) (g s) := rfl
    have hf_cd : ContDiff ℝ 8 (fun y => stepInf ((y + shift) / η)) :=
      (stepInf_contDiff 8).comp ((contDiff_id.add contDiff_const).div_const η)
    refine ⟨hf_cd.comp hg_cd, fun j hj => ?_⟩
    have hj9 : j ∈ Finset.range 9 := Finset.mem_range.mpr (by omega)
    have hMcs1 : 1 ≤ M_cs := by
      have h1 : 1 ≤ Kmax * C_sis := one_le_mul_of_one_le_of_one_le hKmax1 hCsis1
      have h2 : 1 ≤ M_wn := by dsimp only [M_wn, M_w]; norm_num
      have h3 : 1 ≤ M_invR := by
        dsimp only [M_invR]
        exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ h2)
      have h4 : 0 ≤ 2 * (2 ^ 8 * (3 * M_w) * M_invR) := by positivity
      dsimp only [M_cs]; linarith
    have hMge1 : 1 ≤ M_cs / δ_ang ^ 17 := by
      have : δ_ang ^ 17 ≤ 1 := pow_le_one₀ hδ.le hδ_le1
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hLge1 : 1 ≤ 1 / η := (one_le_div hη).mpr hη_le1
    have h1 := hKf_bd j hj9 (Set.Icc (-1 : ℝ) 1) Set.univ C_si1 (1 / η) (M_cs / δ_ang ^ 17)
      (by dsimp only [C_si1]; positivity) hLge1 hMge1 (fun y => stepInf ((y + shift) / η)) g
      (hf_cd.of_le (by exact_mod_cast hj)) (hg_cd.of_le (by exact_mod_cast hj))
      (fun _ _ => Set.mem_univ _)
      (fun i hi y _ => by
        have hrew : (fun z => stepInf ((z + shift) / η)) = fun z => stepInf (η⁻¹ * z + shift / η) := by
          ext z; congr 1; ring
        rw [hrew, iteratedDeriv_comp_affine i stepInf η⁻¹ (shift / η) y, abs_mul,
            abs_of_pos (pow_pos (inv_pos.mpr hη) i), one_div_pow, inv_pow, mul_comm (η ^ i)⁻¹, one_div]
        exact mul_le_mul_of_nonneg_right ((hCsi i (hi.trans hj) _).trans (le_max_left _ _))
          (inv_nonneg.mpr (pow_nonneg hη.le i)))
      (fun i _ hi x hx => hg_bd x hx i (hi.trans hj)) t ht
    have hstep_le : ((1 / η) * (M_cs / δ_ang ^ 17)) ^ j ≤ M_cs ^ 8 * L_tot ^ j := by
      have heq : (1 / η) * (M_cs / δ_ang ^ 17) = M_cs * L_tot := by dsimp only [L_tot]; ring
      rw [heq, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hMcs1 hj) (by positivity)
    rw [hF_eq]
    calc |iteratedDeriv j (fun s => stepInf ((g s + shift) / η)) t|
        ≤ Kf j hj9 * C_si1 * ((1 / η) * (M_cs / δ_ang ^ 17)) ^ j := h1
      _ ≤ Kmax * C_si1 * (M_cs ^ 8 * L_tot ^ j) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hKmax_ge j hj hj9) (by dsimp only [C_si1]; positivity))
            hstep_le (by positivity) (by positivity)
      _ = A_ang * L_tot ^ j := by dsimp only [A_ang]; ring
  have hcomp_quad : ∀ (z : GaussianInt) (a₀ a₁ : ℝ), (D₀ : ℤ) ≤ z.norm →
      |a₁| ≤ (34 / Real.sqrt δ_ang) * B →
      let B_m : ℝ := Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
      let F : ℝ → ℝ := fun s => stepInf ((a₀ + a₁ * s) / B_m)
      ContDiff ℝ 8 F ∧ ∀ j ≤ 8, |iteratedDeriv j F t| ≤ A_quad * L_tot ^ j :=
    fun z a₀ a₁ hz_lo ha₁ => s2Phi_quad_step_deriv8 hD₀ hD₁2 hM₀ hM₁2 hδ hδ_le1 hη hη_le1 hKmax1 hCsi hz_lo ha₁
  -- Step 6: Multiply all 8 factors together for both `s2PhiLo` and `s2PhiHi`!
  have hmul8 : ∀ (isHi : Bool),
      |iteratedDeriv 8 (fun s => (if isHi then s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ else s2PhiLo k M₀ M₁ δ_ang η z₁ z₂) (γ s)) t| ≤
        C_d8 / (η ^ 8 * δ_ang ^ 136) := by
    intro isHi
    have hM_rat : |(M₁ : ℝ) / ((M₀ : ℝ) / 2)| ≤ 4 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; linarith
    obtain ⟨hr1_cd, hr1_bd⟩ := hcomp_rad isHi ((M₁ : ℝ) / ((M₀ : ℝ) / 2)) (-1) hM_rat
    obtain ⟨hr2_cd, hr2_bd⟩ := hcomp_rad isHi (-1) 2 (by norm_num)
    obtain ⟨ha1c_cd, ha1c_bd⟩ := hcomp_ang c1s (if isHi then η else 0) hc1_cd hc1_bd
    obtain ⟨ha1s_cd, ha1s_bd⟩ := hcomp_ang s1s (if isHi then -(δ_ang - η) else -δ_ang) hs1_cd hs1_bd
    obtain ⟨ha2c_cd, ha2c_bd⟩ := hcomp_ang c2s (if isHi then η else 0) hc2_cd hc2_bd
    have hs2_eq : s2s = fun s => ((4 ^ k : ℝ) * ((α_r * v₀ + u₀) + (α_r * v₁ + u₁) * s) ^ 2 /
        (Real.sqrt (M₁ : ℝ) * Real.sqrt (z₂.norm : ℝ))) * invRs s := by
      ext s; dsimp only [s2s, γ]; ring
    obtain ⟨ha2s_cd, ha2s_bd⟩ := hcomp_ang s2s (if isHi then -(δ_ang - η) else -δ_ang)
      (hs2_eq ▸ hs2_cd) (hs2_eq ▸ hs2_bd)
    obtain ⟨hq1_cd, hq1_bd⟩ := hcomp_quad z₁ v₀ v₁ hz₁_lo hv1_34
    obtain ⟨hq2_cd, hq2_bd⟩ := hcomp_quad z₂ (α_r * v₀ + u₀) (α_r * v₁ + u₁) hz₂_lo hb2_1_34
    have hAr_nn : 0 ≤ A_rad := by dsimp only [A_rad, M_wn, M_w]; positivity
    have hAa_nn : 0 ≤ A_ang := by dsimp only [A_ang, C_si1, M_cs, M_invR, M_wn, M_w]; positivity
    have hAq_nn : 0 ≤ A_quad := by dsimp only [A_quad, C_si1]; positivity
    have hp_all := iteratedDeriv_mul8_pow_scale hL_tot_pos
      hAr_nn hAr_nn hAa_nn hAa_nn hAa_nn hAa_nn hAq_nn hAq_nn
      hr1_cd hr2_cd ha1c_cd ha1s_cd ha2c_cd ha2s_cd hq1_cd hq2_cd
      hr1_bd hr2_bd ha1c_bd ha1s_bd ha2c_bd ha2s_bd hq1_bd hq2_bd
    have heq_fun : (fun s => (if isHi then s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ else s2PhiLo k M₀ M₁ δ_ang η z₁ z₂) (γ s)) =
        ((((fun s => (if isHi then stepCinfHi η else stepCinfLo η) (((M₁ : ℝ) / ((M₀ : ℝ) / 2)) * wns s + -1)) *
           (fun s => (if isHi then stepCinfHi η else stepCinfLo η) ((-1) * wns s + 2))) *
          ((fun s => stepInf ((c1s s + (if isHi then η else 0)) / η)) *
           (fun s => stepInf ((s1s s + (if isHi then -(δ_ang - η) else -δ_ang)) / η)))) *
         (((fun s => stepInf ((c2s s + (if isHi then η else 0)) / η)) *
           (fun s => stepInf ((s2s s + (if isHi then -(δ_ang - η) else -δ_ang)) / η))) *
          ((fun s => stepInf ((v₀ + v₁ * s) / (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₁.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)))) *
           (fun s => stepInf (((α_r * v₀ + u₀) + (α_r * v₁ + u₁) * s) / (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₂.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ))))))) := by
      ext s
      have hwn_id : ((wMap k z₁ z₂ (γ s)).1 ^ 2 + (wMap k z₁ z₂ (γ s)).2 ^ 2) / (M₁ : ℝ) = wns s := by
        dsimp only [wns, w1s, w2s]
        rw [div_pow, div_pow, Real.sq_sqrt hM₁R.le]; ring
      have hwn_a : (((wMap k z₁ z₂ (γ s)).1 ^ 2 + (wMap k z₁ z₂ (γ s)).2 ^ 2) - (M₀ : ℝ) / 2) / ((M₀ : ℝ) / 2) =
          (M₁ : ℝ) / ((M₀ : ℝ) / 2) * wns s + -1 := by
        rw [← hwn_id]; field_simp [hM₁R.ne', hM₀R.ne']; ring
      have hwn_b : (2 * (M₁ : ℝ) - ((wMap k z₁ z₂ (γ s)).1 ^ 2 + (wMap k z₁ z₂ (γ s)).2 ^ 2)) / (M₁ : ℝ) =
          (-1) * wns s + 2 := by
        rw [← hwn_id]; field_simp [hM₁R.ne']; ring
      have hc1_id : ((wMap k z₁ z₂ (γ s)).1 * (z₁.re : ℝ) - (wMap k z₁ z₂ (γ s)).2 * (z₁.im : ℝ)) *
          (safeInvSqrt (((wMap k z₁ z₂ (γ s)).1 ^ 2 + (wMap k z₁ z₂ (γ s)).2 ^ 2) / (M₁ : ℝ)) / Real.sqrt (M₁ : ℝ)) /
          Real.sqrt (z₁.norm : ℝ) = c1s s := by
        rw [hwn_id]; dsimp only [c1s, invRs, w1s, w2s]; ring
      have hc2_id : ((wMap k z₁ z₂ (γ s)).1 * (z₂.re : ℝ) - (wMap k z₁ z₂ (γ s)).2 * (z₂.im : ℝ)) *
          (safeInvSqrt (((wMap k z₁ z₂ (γ s)).1 ^ 2 + (wMap k z₁ z₂ (γ s)).2 ^ 2) / (M₁ : ℝ)) / Real.sqrt (M₁ : ℝ)) /
          Real.sqrt (z₂.norm : ℝ) = c2s s := by
        rw [hwn_id]; dsimp only [c2s, invRs, w1s, w2s]; ring
      have hs1_id : (4 ^ k : ℝ) * (γ s).1 ^ 2 *
          (safeInvSqrt (((wMap k z₁ z₂ (γ s)).1 ^ 2 + (wMap k z₁ z₂ (γ s)).2 ^ 2) / (M₁ : ℝ)) / Real.sqrt (M₁ : ℝ)) /
          Real.sqrt (z₁.norm : ℝ) = s1s s := by
        rw [hwn_id]; dsimp only [s1s, invRs]; ring
      have hs2_id : (4 ^ k : ℝ) * (γ s).2 ^ 2 *
          (safeInvSqrt (((wMap k z₁ z₂ (γ s)).1 ^ 2 + (wMap k z₁ z₂ (γ s)).2 ^ 2) / (M₁ : ℝ)) / Real.sqrt (M₁ : ℝ)) /
          Real.sqrt (z₂.norm : ℝ) = s2s s := by
        rw [hwn_id]; dsimp only [s2s, invRs]; ring
      have hb2_id : (γ s).2 = (α_r * v₀ + u₀) + (α_r * v₁ + u₁) * s := by dsimp only [γ]; ring
      cases isHi
      · simp only [Bool.false_eq_true, ↓reduceIte, Pi.mul_apply]
        unfold s2PhiLo radCinfLo angCinfLo
        dsimp only
        rw [hwn_a, hwn_b, hc1_id, hc2_id, hs1_id, hs2_id, hb2_id]
        simp only [add_zero, show ∀ x y : ℝ, x + -y = x - y from fun x y => by ring]
        dsimp only [γ]; ring
      · simp only [↓reduceIte, Pi.mul_apply]
        unfold s2PhiHi radCinfHi angCinfHi
        dsimp only
        rw [hwn_a, hwn_b, hc1_id, hc2_id, hs1_id, hs2_id, hb2_id]
        simp only [show ∀ x y : ℝ, x + -y = x - y from fun x y => by ring]
        dsimp only [γ]; ring
    rw [heq_fun]
    have hL8 : L_tot ^ 8 = 1 / (η ^ 8 * δ_ang ^ 136) := by
      dsimp only [L_tot]; rw [one_div_pow, mul_pow, ← pow_mul]
    calc _ ≤ _ := hp_all
      _ = C_d8 / (η ^ 8 * δ_ang ^ 136) := by rw [hL8]; dsimp only [C_d8]; ring
  exact ⟨by simpa using hmul8 false, by simpa using hmul8 true⟩

/-- Pure `C⁸` anisotropic 2D Fourier decay for `s2PhiLo` and `s2PhiHi`. -/
theorem s2Phi_fourier_decay8 :
    ∃ C_f8 : ℝ, 0 < C_f8 ∧
      ∀ {k D₀ D₁ M₀ M₁ : ℕ} {δ_ang η : ℝ},
        1 ≤ D₀ → D₀ ≤ D₁ → D₁ ≤ 2 * D₀ →
        1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
        0 < δ_ang → δ_ang ≤ 1 / 4 → 0 < η → η ≤ δ_ang / 4 →
        ∀ {z₁ z₂ : GaussianInt},
          (D₀ : ℤ) ≤ z₁.norm → z₁.norm ≤ (D₁ : ℤ) →
          (D₀ : ℤ) ≤ z₂.norm → z₂.norm ≤ (D₁ : ℤ) →
          gCross z₁ z₂ ≠ 0 → 0 < z₁.re * z₂.re + z₁.im * z₂.im →
          let α_r : ℝ := Real.sqrt (Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ))
          let B : ℝ := 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
          let W : ℝ := (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B
          ∀ (ξ₁ ξ₂ : ℝ),
            ‖∫ x : ℝ, ∫ y : ℝ, ((s2PhiLo k M₀ M₁ δ_ang η z₁ z₂ (x, y) : ℝ) : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (x : ℂ) + (ξ₂ : ℂ) * (y : ℂ)))‖ ≤
              (C_f8 / (η ^ 8 * δ_ang ^ 136)) * B * W /
                (1 + max (|ξ₁ + α_r * ξ₂| * B) (|ξ₂| * W)) ^ 8 ∧
            ‖∫ x : ℝ, ∫ y : ℝ, ((s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ (x, y) : ℝ) : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (x : ℂ) + (ξ₂ : ℂ) * (y : ℂ)))‖ ≤
              (C_f8 / (η ^ 8 * δ_ang ^ 136)) * B * W /
                (1 + max (|ξ₁ + α_r * ξ₂| * B) (|ξ₂| * W)) ^ 8 := by
  obtain ⟨C_d8, hCd8_pos, hCd8⟩ := exists_s2Phi_affine_deriv8_bound
  refine ⟨100000 * (1 + C_d8), by positivity, fun {k D₀ D₁ M₀ M₁ δ_ang η} hD₀ hD₀₁ hD₁2 hM₀ hM₀₁ hM₁2 hδ hδ4 hη hη4 {z₁ z₂} hz₁_lo hz₁_hi hz₂_lo hz₂_hi hΔ hdot => ?_⟩
  intro α_r B W ξ₁ ξ₂
  have hη8 : η ≤ 1 / 8 := by linarith
  have hD₀R : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hD₁R : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (hD₀.trans hD₀₁)
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (hM₀.trans hM₀₁)
  have hΔR_pos : 0 < |(gCross z₁ z₂ : ℝ)| := abs_pos.mpr (by exact_mod_cast hΔ)
  have hB_pos : 0 < B := by positivity
  have hW_pos : 0 < W := by positivity
  have hC0_ge1 : (1 : ℝ) ≤ (1 + C_d8) / (η ^ 8 * δ_ang ^ 136) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : η ^ 8 ≤ 1 := pow_le_one₀ hη.le (by linarith)
    have h2 : δ_ang ^ 136 ≤ 1 := pow_le_one₀ hδ.le (by linarith)
    have hprod : η ^ 8 * δ_ang ^ 136 ≤ 1 := (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)
    linarith
  have happly : ∀ (isHi : Bool),
      ‖∫ x : ℝ, ∫ y : ℝ, (((if isHi then s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ else s2PhiLo k M₀ M₁ δ_ang η z₁ z₂) (x, y) : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (x : ℂ) + (ξ₂ : ℂ) * (y : ℂ)))‖ ≤
        (100000 * (1 + C_d8) / (η ^ 8 * δ_ang ^ 136)) * B * W /
          (1 + max (|ξ₁ + α_r * ξ₂| * B) (|ξ₂| * W)) ^ 8 := by
    intro isHi
    set Φ := if isHi then s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ else s2PhiLo k M₀ M₁ δ_ang η z₁ z₂
    have hΦ_cd : ContDiff ℝ 8 Φ := by
      dsimp only [Φ]; cases isHi
      · exact s2PhiLo_contDiff 8 k M₀ M₁ δ_ang η z₁ z₂
      · exact s2PhiHi_contDiff 8 k M₀ M₁ δ_ang η z₁ z₂
    have hΦ_supp : ∀ v u : ℝ, (v ∉ Set.Icc 0 B ∨ u ∉ Set.Icc (-W) W) → Φ (v, α_r * v + u) = 0 := by
      dsimp only [Φ]; cases isHi
      · exact s2PhiLo_sheared_support hD₀ hD₀₁ hD₁2 hM₀ hM₀₁ hM₁2 hδ hδ4 hη hη4 hz₁_lo hz₁_hi hz₂_lo hz₂_hi hΔ hdot
      · exact s2PhiHi_sheared_support hD₀ hD₀₁ hD₁2 hM₀ hM₀₁ hM₁2 hδ hδ4 hη hη4 hz₁_lo hz₁_hi hz₂_lo hz₂_hi hΔ hdot
    have hreg_u : ∀ v : ℝ, ContDiff ℝ 8 (fun u => Φ (v, α_r * v + u)) := fun v =>
      hΦ_cd.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id))
    have hreg_v : ∀ u : ℝ, ContDiff ℝ 8 (fun v => Φ (v, α_r * v + u)) := fun u =>
      hΦ_cd.comp (contDiff_id.prodMk ((contDiff_const.mul contDiff_id).add contDiff_const))
    have hΦ_bd0 : ∀ v u : ℝ, |Φ (v, α_r * v + u)| ≤ (1 + C_d8) / (η ^ 8 * δ_ang ^ 136) := by
      intro v u
      have hle1 : |Φ (v, α_r * v + u)| ≤ 1 := by
        dsimp only [Φ]; cases isHi
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [abs_of_nonneg (s2PhiLo_nonneg hη hη8 z₁ z₂ _)]; exact s2PhiLo_le_one hη hη8 z₁ z₂ _
        · simp only [↓reduceIte]
          rw [abs_of_nonneg (s2PhiHi_nonneg hη hη8 z₁ z₂ _)]; exact s2PhiHi_le_one hη hη8 z₁ z₂ _
      exact hle1.trans hC0_ge1
    have hΦ_bdv : ∀ v u : ℝ,
        |iteratedDeriv 8 (fun v' => Φ (v', α_r * v' + u)) v| ≤ ((1 + C_d8) / (η ^ 8 * δ_ang ^ 136)) / B ^ 8 := by
      intro v u
      by_cases hu : u ∈ Set.Icc (-W) W
      · by_cases hv : v ∈ Set.Icc 0 B
        · have hbd := hCd8 hD₀ hD₀₁ hD₁2 hM₀ hM₀₁ hM₁2 hδ hδ4 hη hη4 hz₁_lo hz₁_hi hz₂_lo hz₂_hi hΔ hdot
            (v₀ := 0) (v₁ := B) (u₀ := u) (u₁ := 0)
            (by rw [abs_zero]; exact hB_pos.le) (by rw [abs_of_pos hB_pos]) (abs_le.mpr hu) (by rw [abs_zero]; exact hW_pos.le)
            (v / B) ⟨by linarith [div_nonneg hv.1 hB_pos.le], (div_le_one hB_pos).mpr hv.2⟩
          have hresc := iteratedDeriv_comp_const_mul 8 (fun v' => Φ (v', α_r * v' + u)) B (v / B)
          rw [mul_div_cancel₀ _ hB_pos.ne'] at hresc
          have hfun_eq : (fun s => Φ (B * s, α_r * (B * s) + u)) =
              fun s => Φ (0 + B * s, α_r * (0 + B * s) + (u + 0 * s)) := by ext s; simp
          rw [hfun_eq] at hresc
          have hder_B : B ^ 8 * |iteratedDeriv 8 (fun v' => Φ (v', α_r * v' + u)) v| ≤ C_d8 / (η ^ 8 * δ_ang ^ 136) := by
            rw [← abs_of_pos (pow_pos hB_pos 8), ← abs_mul, ← hresc]
            dsimp only [Φ]; cases isHi
            · exact hbd.1
            · exact hbd.2
          have h1 : |iteratedDeriv 8 (fun v' => Φ (v', α_r * v' + u)) v| ≤ (C_d8 / (η ^ 8 * δ_ang ^ 136)) / B ^ 8 :=
            (le_div_iff₀' (pow_pos hB_pos 8)).mpr hder_B
          exact h1.trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity))
        · have hout : v < 0 ∨ B < v := by simp only [Set.mem_Icc, not_and_or, not_le] at hv; exact hv
          have h0 := (contDiff_iteratedDeriv_zero_outside (n := 8) hB_pos (hreg_v u)
            (fun v' hv' => hΦ_supp v' u (Or.inl hv')) 8 le_rfl).1 v hout
          rw [h0, abs_zero]; positivity
      · have hzero : (fun v' => Φ (v', α_r * v' + u)) = fun _ => 0 := by
          ext v'; exact hΦ_supp v' u (Or.inr hu)
        rw [hzero, iteratedDeriv_zero_fun, abs_zero]; positivity
    have hΦ_bdu : ∀ v u : ℝ,
        |iteratedDeriv 8 (fun u' => Φ (v, α_r * v + u')) u| ≤ ((1 + C_d8) / (η ^ 8 * δ_ang ^ 136)) / W ^ 8 := by
      intro v u
      by_cases hv : v ∈ Set.Icc 0 B
      · by_cases hu : u ∈ Set.Icc (-W) W
        · have hbd := hCd8 hD₀ hD₀₁ hD₁2 hM₀ hM₀₁ hM₁2 hδ hδ4 hη hη4 hz₁_lo hz₁_hi hz₂_lo hz₂_hi hΔ hdot
            (v₀ := v) (v₁ := 0) (u₀ := 0) (u₁ := W)
            (by rw [abs_of_nonneg hv.1]; exact hv.2) (by rw [abs_zero]; exact hB_pos.le)
            (by rw [abs_zero]; exact hW_pos.le) (by rw [abs_of_pos hW_pos])
            (u / W) ⟨(le_div_iff₀ hW_pos).mpr (by linarith [hu.1]), (div_le_one hW_pos).mpr hu.2⟩
          have hresc := iteratedDeriv_comp_const_mul 8 (fun u' => Φ (v, α_r * v + u')) W (u / W)
          rw [mul_div_cancel₀ _ hW_pos.ne'] at hresc
          have hfun_eq : (fun s => Φ (v, α_r * v + W * s)) =
              fun s => Φ (v + 0 * s, α_r * (v + 0 * s) + (0 + W * s)) := by ext s; simp
          rw [hfun_eq] at hresc
          have hder_W : W ^ 8 * |iteratedDeriv 8 (fun u' => Φ (v, α_r * v + u')) u| ≤ C_d8 / (η ^ 8 * δ_ang ^ 136) := by
            rw [← abs_of_pos (pow_pos hW_pos 8), ← abs_mul, ← hresc]
            dsimp only [Φ]; cases isHi
            · exact hbd.1
            · exact hbd.2
          have h1 : |iteratedDeriv 8 (fun u' => Φ (v, α_r * v + u')) u| ≤ (C_d8 / (η ^ 8 * δ_ang ^ 136)) / W ^ 8 :=
            (le_div_iff₀' (pow_pos hW_pos 8)).mpr hder_W
          exact h1.trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity))
        · have hout : u < -W ∨ W < u := by simp only [Set.mem_Icc, not_and_or, not_le] at hu; exact hu
          have h0 := (contDiff_iteratedDeriv_zero_outside (n := 8) (by linarith : -W < W) (hreg_u v)
            (fun u' hu' => hΦ_supp v u' (Or.inr hu')) 8 le_rfl).1 u hout
          rw [h0, abs_zero]; positivity
      · have hzero : (fun u' => Φ (v, α_r * v + u')) = fun _ => 0 := by
          ext u'; exact hΦ_supp v u' (Or.inl hv)
        rw [hzero, iteratedDeriv_zero_fun, abs_zero]; positivity
    have hdec := fourier2d_anisotropic_decay_c8_le Φ α_r B W ((1 + C_d8) / (η ^ 8 * δ_ang ^ 136))
      hB_pos hW_pos (by positivity) hΦ_cd.continuous hΦ_supp hreg_u hreg_v hΦ_bd0 hΦ_bdv hΦ_bdu ξ₁ ξ₂
    simpa [mul_div_assoc, mul_assoc] using hdec
  exact ⟨by simpa using happly false, by simpa using happly true⟩

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
