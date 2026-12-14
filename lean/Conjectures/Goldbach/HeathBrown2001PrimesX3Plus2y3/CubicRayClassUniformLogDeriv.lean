import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassUniformZeroFree

/-!
# Module 68c: Modulus-Uniform Logarithmic Derivative Bounds for Ray-Class Hecke L-Functions

Applies Borel-Caratheodory on the modulus-uniform Siegel-Walfisz zero-free region
from `CubicRayClassUniformZeroFree` to prove `norm_logDeriv_rayHeckeLExt_uniform`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators MeasureTheory
open scoped Classical Real

noncomputable section

/-! ## Section 4: Modulus-Uniform Logarithmic Derivative Bounds -/

/-- Auxiliary: uniform bound `‖rayHeckeL χ j k s‖ <= C2` on `Re(s) >= 2`. -/
private lemma norm_rayHeckeL_le_of_re_ge_two_unif :
    ∃ C2 : ℝ, 1 ≤ C2 ∧ ∀ (M : ℕ) (χ : RayChar M) (j k : ℤ) (s : ℂ),
      2 ≤ s.re → ‖rayHeckeL χ j k s‖ ≤ C2 := by
  have hsum : Summable (fun n : ℕ => (idealNormCount n : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) :=
    summable_idealNormCount_rpow (by norm_num : (1 : ℝ) < 2)
  refine ⟨(∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) + 1,
    by have : 0 ≤ ∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) :=
        tsum_nonneg fun _ => by positivity
       linarith, fun M χ j k s hs => ?_⟩
  unfold rayHeckeL
  have hdom : ∀ n : ℕ, ‖rayIdealCoeff χ j k n * (n : ℂ) ^ (-s)‖ ≤
      (idealNormCount n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [rayIdealCoeff_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
      exact mul_le_mul (norm_rayIdealCoeff_le χ j k n)
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
        (Real.rpow_nonneg hn_pos.le _) (Nat.cast_nonneg _)
  have hnorm_sum : Summable (fun n : ℕ => ‖rayIdealCoeff χ j k n * (n : ℂ) ^ (-s)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hsum
  calc ‖∑' n : ℕ, rayIdealCoeff χ j k n * (n : ℂ) ^ (-s)‖
      ≤ ∑' n : ℕ, ‖rayIdealCoeff χ j k n * (n : ℂ) ^ (-s)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := hnorm_sum.tsum_le_tsum hdom hsum
    _ ≤ (∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) + 1 := by linarith

/-- Log-derivative of `liftEulerFactor M (RayChar.trivial 1)` on `Re(s) >= 3/4` is bounded by `C * M^3`. -/
private lemma norm_logDeriv_liftEulerFactor_trivial_le :
    ∃ C_ef > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ s : ℂ, (3 : ℝ) / 4 ≤ s.re →
      ‖deriv (liftEulerFactor M (RayChar.trivial 1)) s /
        liftEulerFactor M (RayChar.trivial 1) s‖ ≤ C_ef * (M : ℝ) ^ 3 := by
  obtain ⟨C_dom, hCdom_pos, hCdom⟩ := card_fundDomainFinset_le_linear
  refine ⟨6 * C_dom + 1, by positivity, fun {M} hM s hs => ?_⟩
  -- Express `liftEulerFactor M (RayChar.trivial 1)` as a product over `S := (Icc 2 (M^3)).sigma primeIdealNormFinset`:
  let S : Finset (Σ n : ℕ, CubicInt) := (Finset.Icc 2 (M ^ 3)).sigma primeIdealNormFinset
  let fac : (Σ n : ℕ, CubicInt) → ℂ → ℂ := fun p z =>
    if ¬ Nat.Coprime p.1 M then 1 - rayGrossenchar (RayChar.trivial 1) 0 0 p.2 * (p.1 : ℂ) ^ (-z) else 1
  have hprod_eq : liftEulerFactor M (RayChar.trivial 1) = fun z => ∏ p ∈ S, fac p z := by
    ext z; unfold liftEulerFactor; rw [Finset.prod_sigma]
  have hfac_diff : ∀ p ∈ S, DifferentiableAt ℂ (fac p) s := by
    intro p hp
    have hn2 : 2 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
    have hn_ne : (p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hcop : Nat.Coprime p.1 M
    · have hfeq : fac p = fun _ => 1 := by ext z; simp [fac, hcop]
      rw [hfeq]; exact differentiableAt_const _
    · have hfeq : fac p = fun z => 1 - rayGrossenchar (RayChar.trivial 1) 0 0 p.2 * (p.1 : ℂ) ^ (-z) := by
        ext z; simp [fac, hcop]
      rw [hfeq]
      have hcpow : DifferentiableAt ℂ (fun z : ℂ => (p.1 : ℂ) ^ (-z)) s := by
        have : (fun z : ℂ => (p.1 : ℂ) ^ (-z)) = fun z => Complex.exp ((-z) * Complex.log (p.1 : ℂ)) := by
          ext z; rw [Complex.cpow_def_of_ne_zero hn_ne, mul_comm]
        rw [this]
        exact ((differentiableAt_id.neg).mul_const _).cexp
      exact (differentiableAt_const _).sub (hcpow.const_mul _)
  have hfac_ne : ∀ p ∈ S, fac p s ≠ 0 := by
    intro p hp
    have hn2 : 2 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
    have hn_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show 0 < p.1 by omega)
    dsimp only [fac]
    by_cases hcop : Nat.Coprime p.1 M
    · simp [hcop]
    · simp only [hcop, not_false_eq_true, ↓reduceIte]
      intro h0
      have h1 : rayGrossenchar (RayChar.trivial 1) 0 0 p.2 * (p.1 : ℂ) ^ (-s) = 1 :=
        (sub_eq_zero.mp h0).symm
      have hnorm := congrArg norm h1
      rw [norm_one, norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re] at hnorm
      have hle : (p.1 : ℝ) ^ (-s.re) < 1 := by
        calc (p.1 : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hn2) (by linarith)
          _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
          _ = 1 := Real.rpow_zero 2
      have hgr_le : ‖rayGrossenchar (RayChar.trivial 1) 0 0 p.2‖ * (p.1 : ℝ) ^ (-s.re) ≤ (p.1 : ℝ) ^ (-s.re) :=
        mul_le_of_le_one_left (Real.rpow_nonneg hn_pos.le _) (norm_rayGrossenchar_le_one (RayChar.trivial 1) 0 0 p.2)
      linarith
  -- Logarithmic derivative of a finite product = sum of logarithmic derivatives:
  have hlogderiv_prod : deriv (fun z => ∏ p ∈ S, fac p z) s / (∏ p ∈ S, fac p s) =
      ∑ p ∈ S, deriv (fac p) s / fac p s := by
    have hgen : ∀ T : Finset (Σ n : ℕ, CubicInt),
        (∀ p ∈ T, DifferentiableAt ℂ (fac p) s) → (∀ p ∈ T, fac p s ≠ 0) →
        DifferentiableAt ℂ (fun z => ∏ p ∈ T, fac p z) s ∧
        deriv (fun z => ∏ p ∈ T, fac p z) s / (∏ p ∈ T, fac p s) =
          ∑ p ∈ T, deriv (fac p) s / fac p s := by
      intro T
      classical
      refine Finset.induction_on T ?_ ?_
      · intro _ _; exact ⟨by simpa using differentiableAt_const (1 : ℂ), by simp⟩
      · intro a T ha ih hdiff hne
        have hda : DifferentiableAt ℂ (fac a) s := hdiff a (Finset.mem_insert_self a T)
        have hdiffT : ∀ p ∈ T, DifferentiableAt ℂ (fac p) s :=
          fun p hp => hdiff p (Finset.mem_insert_of_mem hp)
        have hneT : ∀ p ∈ T, fac p s ≠ 0 :=
          fun p hp => hne p (Finset.mem_insert_of_mem hp)
        have ⟨hdT, hih⟩ := ih hdiffT hneT
        have hmul : (fun z => ∏ p ∈ insert a T, fac p z) = fac a * fun z => ∏ p ∈ T, fac p z := by
          ext z; exact Finset.prod_insert ha
        refine ⟨by rw [hmul]; exact hda.mul hdT, ?_⟩
        rw [hmul, Finset.prod_insert ha, Finset.sum_insert ha,
          (hda.hasDerivAt.mul hdT.hasDerivAt).deriv]
        have ha_ne : fac a s ≠ 0 := hne a (Finset.mem_insert_self a T)
        have hT_ne : ∏ p ∈ T, fac p s ≠ 0 := Finset.prod_ne_zero_iff.mpr hneT
        rw [← hih]
        field_simp [ha_ne, hT_ne]
    exact (hgen S hfac_diff hfac_ne).2
  rw [hprod_eq, hlogderiv_prod]
  -- Bound each summand by `6`:
  have hterm_le : ∀ p ∈ S, ‖deriv (fac p) s / fac p s‖ ≤ 6 := by
    intro p hp
    have hn2 : 2 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
    have hn_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show 0 < p.1 by omega)
    have hn_ne : (p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hcop : Nat.Coprime p.1 M
    · have hfeq : fac p = fun _ => 1 := by ext z; simp [fac, hcop]
      rw [hfeq]; simp only [deriv_const, zero_div, norm_zero]; norm_num
    · have hfeq : fac p = fun z => 1 - rayGrossenchar (RayChar.trivial 1) 0 0 p.2 * (p.1 : ℂ) ^ (-z) := by
        ext z; simp [fac, hcop]
      rw [hfeq]
      have hhd : HasDerivAt (fun z : ℂ => 1 - rayGrossenchar (RayChar.trivial 1) 0 0 p.2 * (p.1 : ℂ) ^ (-z))
          (rayGrossenchar (RayChar.trivial 1) 0 0 p.2 * ((p.1 : ℂ) ^ (-s) * Complex.log (p.1 : ℂ))) s := by
        have hcpow : HasDerivAt (fun z : ℂ => (p.1 : ℂ) ^ (-z))
            (-((p.1 : ℂ) ^ (-s) * Complex.log (p.1 : ℂ))) s := by
          have h1 : HasDerivAt (fun z : ℂ => (-z) * Complex.log (p.1 : ℂ)) (-Complex.log (p.1 : ℂ)) s := by
            simpa using ((hasDerivAt_id s).neg).mul_const (Complex.log (p.1 : ℂ))
          have h2 : HasDerivAt (fun z : ℂ => Complex.exp ((-z) * Complex.log (p.1 : ℂ)))
              (Complex.exp ((-s) * Complex.log (p.1 : ℂ)) * (-Complex.log (p.1 : ℂ))) s := h1.cexp
          have heq : (fun z : ℂ => Complex.exp ((-z) * Complex.log (p.1 : ℂ))) =
              fun z : ℂ => (p.1 : ℂ) ^ (-z) := by
            ext z; rw [Complex.cpow_def_of_ne_zero hn_ne, mul_comm]
          have hval : Complex.exp ((-s) * Complex.log (p.1 : ℂ)) * (-Complex.log (p.1 : ℂ)) =
              -((p.1 : ℂ) ^ (-s) * Complex.log (p.1 : ℂ)) := by
            rw [Complex.cpow_def_of_ne_zero hn_ne, mul_comm (Complex.log _)]; ring
          rwa [heq, hval] at h2
        have h3 := (hasDerivAt_const s (1 : ℂ)).sub (hcpow.const_mul (rayGrossenchar (RayChar.trivial 1) 0 0 p.2))
        have h3' : HasDerivAt (fun z : ℂ => 1 - rayGrossenchar (RayChar.trivial 1) 0 0 p.2 * (p.1 : ℂ) ^ (-z))
            (0 - rayGrossenchar (RayChar.trivial 1) 0 0 p.2 * -((p.1 : ℂ) ^ (-s) * Complex.log (p.1 : ℂ))) s := h3
        convert h3' using 1; ring
      rw [hhd.deriv, norm_div, norm_mul, norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re,
        ← Complex.ofReal_log hn_pos.le, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p.1 by omega)))]
      have h2_pow : (2 : ℝ) ^ (-(3 : ℝ) / 4) ≤ 3 / 4 := by
        have h1 : ((2 : ℝ) ^ (-(3 : ℝ) / 4)) ^ (4 : ℕ) ≤ (3 / 4 : ℝ) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(3 : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        nlinarith [pow_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(3 : ℝ) / 4)) 2,
          sq_nonneg (((2 : ℝ) ^ (-(3 : ℝ) / 4)) ^ 2 - (3 / 4 : ℝ) ^ 2),
          Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(3 : ℝ) / 4)]
      have hr_le : (p.1 : ℝ) ^ (-s.re) ≤ 3 / 4 := by
        calc (p.1 : ℝ) ^ (-s.re) ≤ (p.1 : ℝ) ^ (-(3 : ℝ) / 4) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ p.1 by omega)) (by linarith)
          _ ≤ (2 : ℝ) ^ (-(3 : ℝ) / 4) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hn2) (by norm_num)
          _ ≤ 3 / 4 := h2_pow
      have hden_ge : (1 : ℝ) / 4 ≤ ‖1 - rayGrossenchar (RayChar.trivial 1) 0 0 p.2 * (p.1 : ℂ) ^ (-s)‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (rayGrossenchar (RayChar.trivial 1) 0 0 p.2 * (p.1 : ℂ) ^ (-s))
        have hnorm_rhs : ‖rayGrossenchar (RayChar.trivial 1) 0 0 p.2 * (p.1 : ℂ) ^ (-s)‖ =
            ‖rayGrossenchar (RayChar.trivial 1) 0 0 p.2‖ * (p.1 : ℝ) ^ (-s.re) := by
          rw [norm_mul, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
        rw [norm_one, hnorm_rhs] at htri
        have hprod_le : ‖rayGrossenchar (RayChar.trivial 1) 0 0 p.2‖ * (p.1 : ℝ) ^ (-s.re) ≤ 3 / 4 :=
          (mul_le_of_le_one_left (Real.rpow_nonneg hn_pos.le _) (norm_rayGrossenchar_le_one _ 0 0 p.2)).trans hr_le
        linarith only [htri, hprod_le]
      have hlog_rpow : (p.1 : ℝ) ^ (-s.re) * Real.log (p.1 : ℝ) ≤ 4 / 3 := by
        have h1 : Real.log ((p.1 : ℝ) ^ ((3 : ℝ) / 4)) ≤ (p.1 : ℝ) ^ ((3 : ℝ) / 4) :=
          (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos _)).trans (by linarith)
        rw [Real.log_rpow hn_pos] at h1
        have h2 : Real.log (p.1 : ℝ) ≤ (4 / 3 : ℝ) * (p.1 : ℝ) ^ ((3 : ℝ) / 4) := by linarith
        have h3 : (p.1 : ℝ) ^ (-s.re) ≤ (p.1 : ℝ) ^ (-(3 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ p.1 by omega)) (by linarith)
        calc (p.1 : ℝ) ^ (-s.re) * Real.log (p.1 : ℝ)
            ≤ (p.1 : ℝ) ^ (-(3 : ℝ) / 4) * ((4 / 3 : ℝ) * (p.1 : ℝ) ^ ((3 : ℝ) / 4)) := by
              exact mul_le_mul h3 h2 (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p.1 by omega)))
                (Real.rpow_nonneg hn_pos.le _)
          _ = (4 / 3 : ℝ) * ((p.1 : ℝ) ^ (-(3 : ℝ) / 4) * (p.1 : ℝ) ^ ((3 : ℝ) / 4)) := by ring
          _ = 4 / 3 := by
              rw [← Real.rpow_add hn_pos, show -(3 : ℝ) / 4 + 3 / 4 = 0 by ring, Real.rpow_zero, mul_one]
      have hnum_le : ‖rayGrossenchar (RayChar.trivial 1) 0 0 p.2‖ *
          ((p.1 : ℝ) ^ (-s.re) * Real.log (p.1 : ℝ)) ≤ 4 / 3 :=
        (mul_le_of_le_one_left (by positivity) (norm_rayGrossenchar_le_one _ 0 0 p.2)).trans hlog_rpow
      calc ‖rayGrossenchar (RayChar.trivial 1) 0 0 p.2‖ * ((p.1 : ℝ) ^ (-s.re) * Real.log (p.1 : ℝ)) /
            ‖1 - rayGrossenchar (RayChar.trivial 1) 0 0 p.2 * (p.1 : ℂ) ^ (-s)‖
          ≤ (4 / 3 : ℝ) / (1 / 4) := div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge
        _ ≤ 6 := by norm_num
  -- Bound `S.card <= (fundDomainFinset (M^3)).card <= C_dom * M^3`:
  have hS_card : (S.card : ℝ) ≤ C_dom * (M : ℝ) ^ 3 := by
    have hinj : S.card ≤ (fundDomainFinset ((M ^ 3 : ℕ) : ℝ)).card := by
      refine Finset.card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      · have h1 := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
        have ⟨hcp, hnorm⟩ := mem_primeIdealNormFinset_iff.mp (Finset.mem_sigma.mp hp).2
        have hpos : 0 < p.2.norm := norm_pos_of_inFundDomain hcp.1
        have hle : (p.2.norm : ℝ) ≤ ((M ^ 3 : ℕ) : ℝ) := by
          exact_mod_cast (show p.2.norm ≤ ((M ^ 3 : ℕ) : ℤ) by omega)
        exact mem_fundDomainFinset.mpr ⟨hcp.1, hle⟩
      · have h1 := (mem_primeIdealNormFinset_iff.mp (Finset.mem_sigma.mp hp₁).2).2
        have h2 := (mem_primeIdealNormFinset_iff.mp (Finset.mem_sigma.mp hp₂).2).2
        cases p₁; cases p₂; dsimp at heq h1 h2; subst heq; congr; omega
    have hM3_ge1 : (1 : ℝ) ≤ ((M ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.one_le_pow 3 M (by omega))
    have hdom := hCdom ((M ^ 3 : ℕ) : ℝ) hM3_ge1
    calc (S.card : ℝ) ≤ ((fundDomainFinset ((M ^ 3 : ℕ) : ℝ)).card : ℝ) := by exact_mod_cast hinj
      _ ≤ C_dom * ((M ^ 3 : ℕ) : ℝ) := hdom
      _ = C_dom * (M : ℝ) ^ 3 := by push_cast; ring
  calc ‖∑ p ∈ S, deriv (fac p) s / fac p s‖
      ≤ ∑ p ∈ S, ‖deriv (fac p) s / fac p s‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, (6 : ℝ) := Finset.sum_le_sum hterm_le
    _ = 6 * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 6 * (C_dom * (M : ℝ) ^ 3) := by gcongr
    _ ≤ (6 * C_dom + 1) * (M : ℝ) ^ 3 := by
        have : 0 ≤ (M : ℝ) ^ 3 := by positivity
        nlinarith

set_option maxHeartbeats 2400000 in
/-- **Modulus-Uniform Logarithmic Derivative Bound** for all ray-class Hecke L-functions
    of `Q(2^(1/3))` on the half-width Siegel-Walfisz zero-free region. -/
theorem norm_logDeriv_rayHeckeLExt_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ (c₀ C_ε C_ld : ℝ), 0 < c₀ ∧ c₀ ≤ 1 / 64 ∧ 0 < C_ε ∧ C_ε ≤ 1 / 64 ∧ 0 < C_ld ∧
      (∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (j k : ℤ) (s : ℂ),
        (χ.isNontrivial ∨ (j, k) ≠ (0, 0)) →
        1 - min (c₀ / Real.log ((M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4)))
                (C_ε * (M : ℝ) ^ (-ε)) ≤ s.re →
        s.re ≤ 2 →
        ‖deriv (rayHeckeLExt χ j k) s / rayHeckeLExt χ j k s‖ ≤
          C_ld * Real.log ((M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4)) *
            (Real.log ((M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4)) + (M : ℝ) ^ ε)) ∧
      (∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (s : ℂ),
        ¬ χ.isNontrivial → s ≠ 1 →
        1 - c₀ / Real.log (|s.im| + 4) ≤ s.re →
        s.re ≤ 2 →
        ‖deriv (rayHeckeLExt χ 0 0) s / rayHeckeLExt χ 0 0 s + 1 / (s - 1)‖ ≤
          C_ld * ((Real.log (|s.im| + 4)) ^ 2 + (M : ℝ) ^ 3)) := by
  obtain ⟨c_zf, C_zf, hczf_pos, hczf_le32, hCzf_pos, hCzf_le32, hzf⟩ :=
    rayHeckeLExt_zero_free_region_uniform ε hε
  obtain ⟨c_1, C_1, hc1_pos, hc1_le64, hC1_pos, _, hld_1⟩ :=
    norm_logDeriv_rayHeckeLExt_le (by norm_num : 1 ≤ 1)
  obtain ⟨c_1_zf, hc1zf_pos, _, hzf_1⟩ :=
    rayHeckeLExt_zero_free_region (by norm_num : 1 ≤ 1)
  obtain ⟨C_ext, hCext_pos, hCext_nt, _⟩ := norm_rayHeckeLExt_polyM
  obtain ⟨C_inv, hCinv_pos, hCinv⟩ := norm_inv_rayHeckeL_le
  obtain ⟨C2, hC2_ge1, hC2⟩ := norm_rayHeckeL_le_of_re_ge_two_unif
  obtain ⟨C_ef, hCef_pos, hCef⟩ := norm_logDeriv_liftEulerFactor_trivial_le
  set c₀ : ℝ := min (min c_1 c_1_zf) (c_zf / 16)
  set C_ε : ℝ := C_zf / 16
  have hc0_pos : 0 < c₀ := lt_min (lt_min hc1_pos hc1zf_pos) (by positivity)
  have hc0_le64 : c₀ ≤ 1 / 64 := ((min_le_left _ _).trans (min_le_left _ _)).trans hc1_le64
  have hCε_pos : 0 < C_ε := by positivity
  have hCε_le64 : C_ε ≤ 1 / 64 := by dsimp only [C_ε]; linarith
  set C_nt : ℝ := max C_ext C2
  have hCnt_pos : 0 < C_nt := lt_of_lt_of_le hCext_pos (le_max_left _ _)
  set A_nt : ℝ := max 2 (C_nt * C_inv * (1 / c₀ + 1 / C_ε) + 1)
  have hAnt_gt1 : 1 < A_nt := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set K_bc : ℝ := 128 * (1 / c₀ + 1 / C_ε) * (Real.log A_nt + 10 + ε)
  set C_ld : ℝ := max K_bc (C_1 + C_ef + 1)
  have hCld_pos : 0 < C_ld := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨c₀, C_ε, C_ld, hc0_pos, hc0_le64, hCε_pos, hCε_le64, hCld_pos, ?_, ?_⟩
  · -- Part 1: Nontrivial `(χ, j, k)` via Borel-Carathéodory (`norm_logDeriv_le_of_zero_free`)
    intro M hM χ j k s hnt hs_lo hs_hi
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    set H : ℝ := (M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4)
    have hH_ge4 : 4 ≤ H := by
      dsimp only [H]
      have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
      have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
      have h3 : (4 : ℝ) ≤ (|j| : ℝ) + (|k| : ℝ) + |s.im| + 4 := by linarith [abs_nonneg s.im]
      nlinarith
    have hlogH_ge1 : 1 ≤ Real.log H := by
      have hexp : Real.exp 1 ≤ H := Real.exp_one_lt_d9.le.trans (by linarith)
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
    set r : ℝ := min (c₀ / Real.log H) (C_ε * (M : ℝ) ^ (-ε))
    have hr_pos : 0 < r := lt_min (by positivity) (mul_pos hCε_pos (Real.rpow_pos_of_pos (by linarith) _))
    have hr_le64 : r ≤ 1 / 64 := by
      have : c₀ / Real.log H ≤ 1 / 64 := by rw [div_le_iff₀ (by linarith)]; linarith
      exact (min_le_left _ _).trans this
    have hinv_r : 1 / r ≤ (1 / c₀ + 1 / C_ε) * (Real.log H + (M : ℝ) ^ ε) := by
      have hMε_pos : 0 < (M : ℝ) ^ ε := Real.rpow_pos_of_pos (by linarith) ε
      have hmin_ge : min (c₀ / Real.log H) (C_ε * (M : ℝ) ^ (-ε)) = r := rfl
      rcases min_cases (c₀ / Real.log H) (C_ε * (M : ℝ) ^ (-ε)) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [show r = c₀ / Real.log H from heq, one_div_div]
        have h1 : Real.log H / c₀ = (1 / c₀) * Real.log H := by ring
        rw [h1]
        have : 0 ≤ (1 / C_ε) * Real.log H := by positivity
        have : 0 ≤ (1 / c₀ + 1 / C_ε) * (M : ℝ) ^ ε := by positivity
        nlinarith
      · rw [show r = C_ε * (M : ℝ) ^ (-ε) from heq]
        have h1 : 1 / (C_ε * (M : ℝ) ^ (-ε)) = (1 / C_ε) * (M : ℝ) ^ ε := by
          rw [Real.rpow_neg (by linarith)]; field_simp [hCε_pos.ne', hMε_pos.ne']
        rw [h1]
        have : 0 ≤ (1 / c₀) * (M : ℝ) ^ ε := by positivity
        have : 0 ≤ (1 / c₀ + 1 / C_ε) * Real.log H := by positivity
        nlinarith
    have hdisk : ∀ (s₀ : ℂ) (R : ℝ), r / 2 ≤ R → R ≤ 4 * r →
        1 + r ≤ s₀.re → s₀.re ≤ 2 → s₀.im = s.im →
        s ∈ Metric.closedBall s₀ (R / 2) →
        (∀ z ∈ Metric.closedBall s₀ R,
          1 - min (c_zf / Real.log ((M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |z.im| + 4)))
                  (C_zf * (M : ℝ) ^ (-ε)) ≤ z.re) →
        ‖deriv (rayHeckeLExt χ j k) s / rayHeckeLExt χ j k s‖ ≤
          C_ld * Real.log H * (Real.log H + (M : ℝ) ^ ε) := by
      intro s₀ R hR_lo hR_hi hs0_lo hs0_hi hs0_im hs_mem hball_zfr
      have hR_pos : 0 < R := by linarith
      have hball_re : ∀ z ∈ Metric.closedBall s₀ R, (3 : ℝ) / 4 ≤ z.re := by
        intro z hz
        have hdz : ‖z - s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hre : |z.re - s₀.re| ≤ R :=
          (by simpa using Complex.abs_re_le_norm (z - s₀) : |z.re - s₀.re| ≤ ‖z - s₀‖).trans hdz
        linarith [(abs_le.mp hre).1]
      have hdiff : DifferentiableOn ℂ (rayHeckeLExt χ j k) (Metric.closedBall s₀ R) :=
        fun z hz => (differentiableAt_rayHeckeLExt_nontrivial hM χ j k hnt
          (by linarith [hball_re z hz])).differentiableWithinAt
      have hne : ∀ z ∈ Metric.closedBall s₀ R, rayHeckeLExt χ j k z ≠ 0 := by
        intro z hz
        by_cases hgt : 1 < z.re
        · rw [rayHeckeLExt_eq_of_re_gt_one hM χ j k hgt]
          exact rayHeckeL_ne_zero_of_re_gt_one χ j k hgt
        · exact hzf hM χ j k z (by rcases hnt with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
            (hball_zfr z hz) (by linarith [not_lt.mp hgt])
      set M_bnd : ℝ := A_nt * (H ^ 8 * (Real.log H + (M : ℝ) ^ ε))
      have hMbnd_gt1 : 1 < M_bnd := by
        have h1 : (1 : ℝ) ≤ H ^ 8 := one_le_pow₀ (by linarith only [hH_ge4])
        have hMε_nn : 0 ≤ (M : ℝ) ^ ε := Real.rpow_nonneg (by linarith only [hM1]) ε
        have h2 : (1 : ℝ) ≤ Real.log H + (M : ℝ) ^ ε := by linarith only [hlogH_ge1, hMε_nn]
        have h12 : (1 : ℝ) ≤ H ^ 8 * (Real.log H + (M : ℝ) ^ ε) := one_le_mul_of_one_le_of_one_le h1 h2
        dsimp only [M_bnd]
        nlinarith only [hAnt_gt1, h12]
      have hbound : ∀ z ∈ Metric.closedBall s₀ R,
          ‖rayHeckeLExt χ j k z / rayHeckeLExt χ j k s₀‖ ≤ M_bnd := by
        intro z hz
        have hdz : ‖z - s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hnum : ‖rayHeckeLExt χ j k z‖ ≤ C_nt * H ^ 8 := by
          by_cases hz2 : z.re ≤ 2
          · have hnorm_s0 : ‖s₀‖ ≤ 2 + |s.im| := by
              calc ‖s₀‖ = ‖(s₀.re : ℂ) + (s₀.im : ℂ) * I‖ := by rw [Complex.re_add_im]
                _ ≤ ‖(s₀.re : ℂ)‖ + ‖(s₀.im : ℂ) * I‖ := norm_add_le _ _
                _ = |s₀.re| + |s₀.im| := by
                    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                      Complex.norm_real, Real.norm_eq_abs]
                _ ≤ 2 + |s.im| := by rw [abs_of_nonneg (by linarith only [hs0_lo, hr_pos]), hs0_im]; linarith only [hs0_hi]
            have h1z_le : 1 + ‖z‖ ≤ H := by
              have htri : ‖z‖ ≤ ‖z - s₀‖ + ‖s₀‖ := by
                calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
                  _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
              have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
              have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
              have hbase : 1 + ‖z‖ ≤ (|j| : ℝ) + (|k| : ℝ) + |s.im| + 4 := by
                linarith only [htri, hdz, hR_hi, hr_le64, hnorm_s0, h1, h2]
              dsimp only [H]
              exact hbase.trans (le_mul_of_one_le_left (by linarith only [h1, h2, abs_nonneg s.im]) hM1)
            have h1jk_le : 1 + (|j| : ℝ) + (|k| : ℝ) ≤ H := by
              have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
              have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
              dsimp only [H]
              exact (by linarith only [abs_nonneg s.im] : 1 + (|j| : ℝ) + (|k| : ℝ) ≤
                (|j| : ℝ) + (|k| : ℝ) + |s.im| + 4).trans
                (le_mul_of_one_le_left (by linarith only [h1, h2, abs_nonneg s.im]) hM1)
            have hM_le_H : (M : ℝ) ≤ H := by
              have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
              have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
              dsimp only [H]
              exact le_mul_of_one_le_right (by linarith only [hM1]) (by linarith only [h1, h2, abs_nonneg s.im])
            calc ‖rayHeckeLExt χ j k z‖
                ≤ C_ext * (M : ℝ) ^ 6 * (1 + (|j| : ℝ) + (|k| : ℝ)) * (1 + ‖z‖) :=
                  hCext_nt hM χ j k z hnt (hball_re z hz) hz2
              _ ≤ C_nt * H ^ 6 * H * H := by gcongr; exact le_max_left _ _
              _ = C_nt * H ^ 8 := by ring
          · have hz_gt2 : 2 < z.re := not_le.mp hz2
            rw [rayHeckeLExt_eq_of_re_gt_one hM χ j k (by linarith)]
            have hH8_ge1 : (1 : ℝ) ≤ H ^ 8 := one_le_pow₀ (by linarith)
            calc ‖rayHeckeL χ j k z‖ ≤ C2 := hC2 M χ j k z hz_gt2.le
              _ ≤ C_nt * 1 := by rw [mul_one]; exact le_max_right _ _
              _ ≤ C_nt * H ^ 8 := by gcongr
        have hinv : ‖(rayHeckeLExt χ j k s₀)⁻¹‖ ≤ C_inv / r := by
          have hs0_gt1 : 1 < s₀.re := by linarith
          rw [rayHeckeLExt_eq_of_re_gt_one hM χ j k hs0_gt1]
          have hs0_eq : s₀ = (s₀.re : ℂ) + (s₀.im : ℂ) * I := (Complex.re_add_im s₀).symm
          rw [hs0_eq]
          refine (hCinv M χ j k s₀.re s₀.im hs0_gt1 hs0_hi).trans ?_
          exact div_le_div_of_nonneg_left hCinv_pos.le hr_pos (by linarith)
        rw [div_eq_mul_inv, norm_mul]
        have hA_ge : C_nt * C_inv * (1 / c₀ + 1 / C_ε) ≤ A_nt := le_trans (by linarith) (le_max_right _ _)
        calc ‖rayHeckeLExt χ j k z‖ * ‖(rayHeckeLExt χ j k s₀)⁻¹‖
            ≤ (C_nt * H ^ 8) * (C_inv / r) := by gcongr
          _ = (C_nt * C_inv) * H ^ 8 * (1 / r) := by ring
          _ ≤ (C_nt * C_inv) * H ^ 8 * ((1 / c₀ + 1 / C_ε) * (Real.log H + (M : ℝ) ^ ε)) := by gcongr
          _ = (C_nt * C_inv * (1 / c₀ + 1 / C_ε)) * (H ^ 8 * (Real.log H + (M : ℝ) ^ ε)) := by ring
          _ ≤ A_nt * (H ^ 8 * (Real.log H + (M : ℝ) ^ ε)) := by
              have : 0 ≤ H ^ 8 * (Real.log H + (M : ℝ) ^ ε) := by
                have : 0 ≤ (M : ℝ) ^ ε := Real.rpow_nonneg (by linarith) ε
                positivity
              gcongr
      have hld := (norm_logDeriv_le_of_zero_free hR_pos hMbnd_gt1 hdiff hne hbound).2 s hs_mem
      have hlogM : Real.log M_bnd ≤ (Real.log A_nt + 10 + ε) * Real.log H := by
        have hMε_le : (M : ℝ) ^ ε ≤ H ^ ε :=
          Real.rpow_le_rpow (by linarith)
            (le_mul_of_one_le_right (by linarith)
              (by have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
                  have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
                  linarith [abs_nonneg s.im])) hε.le
        have hsum_le : Real.log H + (M : ℝ) ^ ε ≤ 2 * H ^ (1 + ε) := by
          have h1 : Real.log H ≤ H := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
          have h2 : H ≤ H ^ (1 + ε) := by
            calc H = H ^ (1 : ℝ) := (Real.rpow_one H).symm
              _ ≤ H ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          have h3 : H ^ ε ≤ H ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          linarith
        have hsum_pos : 0 < Real.log H + (M : ℝ) ^ ε := by
          have : 0 < (M : ℝ) ^ ε := Real.rpow_pos_of_pos (by linarith) ε
          linarith
        dsimp only [M_bnd]
        rw [Real.log_mul (by linarith) (by positivity), Real.log_mul (by positivity) hsum_pos.ne', Real.log_pow]
        have hlog_sum : Real.log (Real.log H + (M : ℝ) ^ ε) ≤ (2 + ε) * Real.log H := by
          calc Real.log (Real.log H + (M : ℝ) ^ ε)
              ≤ Real.log (2 * H ^ (1 + ε)) := Real.log_le_log hsum_pos hsum_le
            _ = Real.log 2 + (1 + ε) * Real.log H := by
                rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by linarith) _).ne',
                  Real.log_rpow (by linarith)]
            _ ≤ (2 + ε) * Real.log H := by
                have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
                nlinarith
        have hlogAnt_nn : 0 ≤ Real.log A_nt := (Real.log_pos hAnt_gt1).le
        push_cast; nlinarith only [hlog_sum, hlogAnt_nn, hlogH_ge1]
      have hlogM_nn : 0 ≤ Real.log M_bnd := (Real.log_pos hMbnd_gt1).le
      have hK_le : K_bc ≤ C_ld := le_max_left _ _
      calc ‖deriv (rayHeckeLExt χ j k) s / rayHeckeLExt χ j k s‖
          ≤ 32 * Real.log M_bnd / R := hld
        _ ≤ 32 * Real.log M_bnd / (r / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hR_lo
        _ = 64 * Real.log M_bnd * (1 / r) := by field_simp; ring
        _ ≤ 64 * ((Real.log A_nt + 10 + ε) * Real.log H) *
              ((1 / c₀ + 1 / C_ε) * (Real.log H + (M : ℝ) ^ ε)) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left hlogM (by norm_num)) hinv_r
                (by positivity) (by have := (Real.log_pos hAnt_gt1).le; positivity)
        _ ≤ K_bc * Real.log H * (Real.log H + (M : ℝ) ^ ε) := by
              dsimp only [K_bc]
              have hlogAnt_nn : 0 ≤ Real.log A_nt := (Real.log_pos hAnt_gt1).le
              have hnn1 : 0 ≤ (Real.log A_nt + 10 + ε) * Real.log H := by positivity
              have hnn2 : 0 ≤ (1 / c₀ + 1 / C_ε) * (Real.log H + (M : ℝ) ^ ε) := by
                have : 0 ≤ (M : ℝ) ^ ε := Real.rpow_nonneg (by linarith) ε
                positivity
              have hprod_nn : 0 ≤ ((Real.log A_nt + 10 + ε) * Real.log H) *
                  ((1 / c₀ + 1 / C_ε) * (Real.log H + (M : ℝ) ^ ε)) := mul_nonneg hnn1 hnn2
              have heq_rhs : 128 * (1 / c₀ + 1 / C_ε) * (Real.log A_nt + 10 + ε) *
                  Real.log H * (Real.log H + (M : ℝ) ^ ε) =
                  128 * (((Real.log A_nt + 10 + ε) * Real.log H) *
                    ((1 / c₀ + 1 / C_ε) * (Real.log H + (M : ℝ) ^ ε))) := by ring
              have heq_lhs : 64 * ((Real.log A_nt + 10 + ε) * Real.log H) *
                  ((1 / c₀ + 1 / C_ε) * (Real.log H + (M : ℝ) ^ ε)) =
                  64 * (((Real.log A_nt + 10 + ε) * Real.log H) *
                    ((1 / c₀ + 1 / C_ε) * (Real.log H + (M : ℝ) ^ ε))) := by ring
              rw [heq_lhs, heq_rhs]; linarith only [hprod_nn]
        _ ≤ C_ld * Real.log H * (Real.log H + (M : ℝ) ^ ε) := by
              have : 0 ≤ Real.log H * (Real.log H + (M : ℝ) ^ ε) := by
                have : 0 ≤ (M : ℝ) ^ ε := Real.rpow_nonneg (by linarith) ε
                positivity
              gcongr
    -- Choose `s₀` and `R`:
    by_cases hs_near : s.re ≤ 1 + r
    · -- Near the line `Re(s) = 1`: center `s₀ = (1 + r) + i s.im`, radius `R = 4 r`:
      set s₀ : ℂ := ((1 + r : ℝ) : ℂ) + (s.im : ℂ) * I
      refine hdisk s₀ (4 * r) (by linarith) le_rfl (by simp [s₀]) (by simp [s₀]; linarith)
        (by simp [s₀]) ?_ ?_
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : s - s₀ = ((s.re - (1 + r) : ℝ) : ℂ) :=
          Complex.ext (by simp [s₀]) (by simp [s₀])
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      · intro z hz
        have hdz : ‖z - s₀‖ ≤ 4 * r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hre : |z.re - (1 + r)| ≤ 4 * r := by
          have h1 := Complex.abs_re_le_norm (z - s₀)
          simp only [s₀, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at h1
          linarith only [h1, hdz]
        have him : |z.im - s.im| ≤ 4 * r := by
          have h1 := Complex.abs_im_le_norm (z - s₀)
          simp only [s₀, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at h1
          linarith only [h1, hdz]
        have hz_re_ge : 1 - 3 * r ≤ z.re := by linarith only [(abs_le.mp hre).1]
        have hHz_le : (M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |z.im| + 4) ≤ 2 * H := by
          have habs_z : |z.im| ≤ |s.im| + 1 := by
            have := abs_sub_abs_le_abs_sub z.im s.im; linarith only [this, him, hr_le64]
          dsimp only [H]
          have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
          have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
          have h3 : (0 : ℝ) ≤ |s.im| := abs_nonneg s.im
          nlinarith only [habs_z, hM1, h1, h2, h3]
        have hlog_Hz : Real.log ((M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |z.im| + 4)) ≤ 2 * Real.log H := by
          calc Real.log ((M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |z.im| + 4))
              ≤ Real.log (2 * H) := Real.log_le_log (by positivity) hHz_le
            _ = Real.log 2 + Real.log H := Real.log_mul (by norm_num) (by linarith)
            _ ≤ 2 * Real.log H := by
                have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
                linarith only [hlog2, hlogH_ge1]
        have h3r_le1 : 3 * r ≤ c_zf / Real.log ((M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |z.im| + 4)) := by
          have hr_c0 : r ≤ c₀ / Real.log H := min_le_left _ _
          have hc0_zf : c₀ ≤ c_zf / 16 := min_le_right _ _
          calc 3 * r ≤ 3 * (c₀ / Real.log H) := by linarith
            _ ≤ 3 * ((c_zf / 16) / Real.log H) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc0_zf (by linarith)) (by norm_num)
            _ ≤ c_zf / (2 * Real.log H) := by
                rw [show 3 * ((c_zf / 16) / Real.log H) = (3 / 16 : ℝ) * (c_zf / Real.log H) by ring,
                  show c_zf / (2 * Real.log H) = (1 / 2 : ℝ) * (c_zf / Real.log H) by ring]
                exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ ≤ c_zf / Real.log ((M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |z.im| + 4)) :=
                div_le_div_of_nonneg_left hczf_pos.le
                  (Real.log_pos (by
                    have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
                    have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
                    have h3 : (4 : ℝ) ≤ (|j| : ℝ) + (|k| : ℝ) + |z.im| + 4 := by linarith [abs_nonneg z.im]
                    nlinarith only [hM1, h3])) hlog_Hz
        have h3r_le2 : 3 * r ≤ C_zf * (M : ℝ) ^ (-ε) := by
          have hr_Cε : r ≤ C_ε * (M : ℝ) ^ (-ε) := min_le_right _ _
          have hMε : 0 ≤ (M : ℝ) ^ (-ε) := Real.rpow_nonneg (by linarith) _
          dsimp only [C_ε] at hr_Cε; nlinarith only [hr_Cε, hCzf_pos, hMε]
        have h3r_min : 3 * r ≤ min (c_zf / Real.log ((M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |z.im| + 4)))
            (C_zf * (M : ℝ) ^ (-ε)) := le_min h3r_le1 h3r_le2
        linarith only [hz_re_ge, h3r_min]
    · -- Away from `Re(s) = 1` (`1 + r < s.re <= 2`): center `s₀ = s`, radius `R = r / 2`:
      have hs_gt : 1 + r < s.re := not_le.mp hs_near
      refine hdisk s (r / 2) le_rfl (by linarith) hs_gt.le hs_hi rfl
        (Metric.mem_closedBall_self (by positivity)) ?_
      intro z hz
      have hdz : ‖z - s‖ ≤ r / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - s.re| ≤ r / 2 :=
        (by simpa using Complex.abs_re_le_norm (z - s) : |z.re - s.re| ≤ ‖z - s‖).trans hdz
      have hz_gt1 : 1 < z.re := by linarith [(abs_le.mp hre).1]
      have hmin_nn : 0 ≤ min (c_zf / Real.log ((M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |z.im| + 4)))
          (C_zf * (M : ℝ) ^ (-ε)) := by
        refine le_min (div_nonneg hczf_pos.le (Real.log_nonneg ?_))
          (mul_nonneg hCzf_pos.le (Real.rpow_nonneg (by linarith) _))
        have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
        have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
        have h3 : (4 : ℝ) ≤ (|j| : ℝ) + (|k| : ℝ) + |z.im| + 4 := by linarith [abs_nonneg z.im]
        nlinarith only [hM1, h3]
      linarith only [hz_gt1, hmin_nn]
  · -- Part 2: Trivial `χ` with `(j, k) = (0, 0)` → reduce to `M = 1` + `liftEulerFactor`!
    intro M hM χ s htriv hs_ne1 hs_lo hs_hi
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hlog_ge1 : 1 ≤ Real.log (|s.im| + 4) := by
      have hexp : Real.exp 1 ≤ |s.im| + 4 := (Real.exp_one_lt_d9.le).trans (by linarith [abs_nonneg s.im])
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
    have hs_ge34 : (3 : ℝ) / 4 ≤ s.re := by
      have : c₀ / Real.log (|s.im| + 4) ≤ 1 / 64 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    -- Relate `rayHeckeLExt χ 0 0` near `s` to `liftEulerFactor M (RayChar.trivial 1) * rayHeckeLExt (RayChar.trivial 1) 0 0`:
    have heq_triv : ∀ z : ℂ, (2 : ℝ) / 3 < z.re → z ≠ 1 →
        rayHeckeLExt χ 0 0 z =
          liftEulerFactor M (RayChar.trivial 1) z * rayHeckeLExt (RayChar.trivial 1) 0 0 z := by
      intro z hz hzne1
      have h1 : rayHeckeLExt χ 0 0 z = rayHeckeLExt (RayChar.trivial M) 0 0 z := by
        have htriv_M : ¬ (RayChar.trivial M).isNontrivial := by
          rintro ⟨r, hr, hne⟩; exact hne (by simp [RayChar.trivial, (Finset.mem_filter.mp hr).2])
        have hgr : ∀ w : CubicInt, rayGrossenchar χ 0 0 w = rayGrossenchar (RayChar.trivial M) 0 0 w :=
          fun w => rayGrossenchar_eq_trivial_of_not_isNontrivial hM htriv 0 0 w
        unfold rayHeckeLExt rayHeckeLRemainder
        simp only [htriv, htriv_M, false_or, hgr]
      have h2 := rayHeckeLExt_liftMul_eq_prod_mul (by norm_num : 1 ≤ 1) hM (RayChar.trivial 1) hz hzne1
      have hval : ∀ x : CubicInt, ((RayChar.trivial 1).liftMul (M₂ := M)).val x = (RayChar.trivial M).val x := by
        intro x; simp [RayChar.liftMul, RayChar.trivial]
      have hL_eq : rayHeckeLExt ((RayChar.trivial 1).liftMul (M₂ := M)) 0 0 z =
          rayHeckeLExt (RayChar.trivial M) 0 0 z := by
        have hth : thetaOf ((RayChar.trivial 1).liftMul (M₂ := M)) = thetaOf (RayChar.trivial M) := by
          unfold thetaOf; rw [hval]
        have hdel : deltaOf ((RayChar.trivial 1).liftMul (M₂ := M)) = deltaOf (RayChar.trivial M) := by
          unfold deltaOf; rw [hval]
        have hgr : ∀ x : CubicInt,
            rayGrossenchar ((RayChar.trivial 1).liftMul (M₂ := M)) 0 0 x =
              rayGrossenchar (RayChar.trivial M) 0 0 x := by
          intro x; unfold rayGrossenchar grossencharReal; rw [hval, hth, hdel]
        have hnt_l : ¬ ((RayChar.trivial 1).liftMul (M₂ := M)).isNontrivial := by
          rintro ⟨r, hr, hne⟩
          have hcop : Nat.Coprime r.norm.natAbs M := by
            simpa [one_mul] using (Finset.mem_filter.mp hr).2
          exact hne (by rw [hval]; simp [RayChar.trivial, hcop])
        have hnt_r : ¬ (RayChar.trivial M).isNontrivial := by
          rintro ⟨r, hr, hne⟩; exact hne (by simp [RayChar.trivial, (Finset.mem_filter.mp hr).2])
        have hres : rayPrincipalResidue (1 * M) = rayPrincipalResidue M := by rw [one_mul]
        unfold rayHeckeLExt rayHeckeLRemainder
        simp only [hnt_l, hnt_r, not_true_eq_false, false_or, ↓reduceIte, hgr, hres]
      rw [h1, ← hL_eq, h2]
    have hev : rayHeckeLExt χ 0 0 =ᶠ[𝓝 s]
        fun z => liftEulerFactor M (RayChar.trivial 1) z * rayHeckeLExt (RayChar.trivial 1) 0 0 z := by
      filter_upwards [(isOpen_lt (continuous_const (y := (2 : ℝ) / 3)) Complex.continuous_re).mem_nhds (by linarith : (2 : ℝ) / 3 < s.re),
        isOpen_ne.mem_nhds hs_ne1] with z hz1 hz2
      exact heq_triv z hz1 hz2
    have htriv1 : ¬ (RayChar.trivial 1).isNontrivial := by
      rintro ⟨r, hr, hne⟩; exact hne (by simp [RayChar.trivial, (Finset.mem_filter.mp hr).2])
    have hs_lo1 : 1 - c_1 / Real.log (|s.im| + 4) ≤ s.re := by
      have : c₀ / Real.log (|s.im| + 4) ≤ c_1 / Real.log (|s.im| + 4) :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
      linarith
    have hL1_ne : rayHeckeLExt (RayChar.trivial 1) 0 0 s ≠ 0 := by
      have hs_lo1' : 1 - c_1_zf / Real.log ((|(0 : ℤ)| : ℝ) + (|(0 : ℤ)| : ℝ) + |s.im| + 4) ≤ s.re := by
        simp only [abs_zero, Int.cast_zero, zero_add]
        have : c₀ / Real.log (|s.im| + 4) ≤ c_1_zf / Real.log (|s.im| + 4) :=
          div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
        linarith
      exact hzf_1 (RayChar.trivial 1) 0 0 s (Or.inr (Or.inr hs_ne1)) hs_lo1' hs_hi
    have hef_ne : liftEulerFactor M (RayChar.trivial 1) s ≠ 0 :=
      liftEulerFactor_ne_zero M (RayChar.trivial 1) (by linarith)
    have hd_ef : DifferentiableAt ℂ (liftEulerFactor M (RayChar.trivial 1)) s :=
      (liftEulerFactor_differentiableOn M (RayChar.trivial 1) s (by change (2 : ℝ) / 3 < s.re; linarith)).differentiableAt
        ((isOpen_lt (continuous_const (y := (2 : ℝ) / 3)) Complex.continuous_re).mem_nhds (by change (2 : ℝ) / 3 < s.re; linarith))
    have hd_L1 : DifferentiableAt ℂ (rayHeckeLExt (RayChar.trivial 1) 0 0) s :=
      differentiableAt_rayHeckeLExt (by norm_num) (RayChar.trivial 1) 0 0 (by linarith) hs_ne1
    have hld_split : deriv (rayHeckeLExt χ 0 0) s / rayHeckeLExt χ 0 0 s + 1 / (s - 1) =
        (deriv (liftEulerFactor M (RayChar.trivial 1)) s / liftEulerFactor M (RayChar.trivial 1) s) +
          (deriv (rayHeckeLExt (RayChar.trivial 1) 0 0) s / rayHeckeLExt (RayChar.trivial 1) 0 0 s + 1 / (s - 1)) := by
      rw [hev.deriv_eq, hev.self_of_nhds, deriv_fun_mul hd_ef hd_L1]
      field_simp [hef_ne, hL1_ne]
      try ring
    rw [hld_split]
    have h1 := hCef hM s hs_ge34
    have h2 := hld_1 (RayChar.trivial 1) s htriv1 hs_ne1 hs_lo1 hs_hi
    have hC_ge : C_1 + C_ef ≤ C_ld := le_trans (by linarith) (le_max_right _ _)
    calc ‖deriv (liftEulerFactor M (RayChar.trivial 1)) s / liftEulerFactor M (RayChar.trivial 1) s +
            (deriv (rayHeckeLExt (RayChar.trivial 1) 0 0) s / rayHeckeLExt (RayChar.trivial 1) 0 0 s + 1 / (s - 1))‖
        ≤ ‖deriv (liftEulerFactor M (RayChar.trivial 1)) s / liftEulerFactor M (RayChar.trivial 1) s‖ +
            ‖deriv (rayHeckeLExt (RayChar.trivial 1) 0 0) s / rayHeckeLExt (RayChar.trivial 1) 0 0 s + 1 / (s - 1)‖ :=
          norm_add_le _ _
      _ ≤ C_ef * (M : ℝ) ^ 3 + C_1 * (Real.log (|s.im| + 4)) ^ 2 := add_le_add h1 h2
      _ ≤ (C_1 + C_ef) * ((Real.log (|s.im| + 4)) ^ 2 + (M : ℝ) ^ 3) := by
          have hsq : 0 ≤ (Real.log (|s.im| + 4)) ^ 2 := sq_nonneg _
          have hM3 : 0 ≤ (M : ℝ) ^ 3 := by positivity
          nlinarith only [hC1_pos, hCef_pos, hsq, hM3]
      _ ≤ C_ld * ((Real.log (|s.im| + 4)) ^ 2 + (M : ℝ) ^ 3) := by gcongr

end

end HeathBrown2001
