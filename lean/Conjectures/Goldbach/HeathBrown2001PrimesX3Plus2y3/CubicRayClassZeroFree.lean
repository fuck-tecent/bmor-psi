import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassPIT
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicLandauNonvanishing
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicOddThetaContinuation
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicFinalClosureBridge

/-!
# Quantitative Zero-Free Region and Log-Derivative Bounds for Ray-Class Hecke L-Functions

For any fixed modulus `M >= 1`, this module establishes:
1. Uniform polynomial upper bounds on `rayHeckeLExt chi j k s` in `{3/4 <= Re(s) <= 2}`.
2. Borel-Caratheodory and Landau log-derivative inequalities on disks via Schwarz lemma
   and finite Blaschke factorization.
3. The classical de la Vallee Poussin zero-free region
   `Re(s) >= 1 - c_M / log(|j| + |k| + |Im(s)| + 4)` for all `(chi, j, k)` mod `M`.
4. Quantitative upper bounds `||L'/L(s)|| <= C_M * (log(|j| + |k| + |Im(s)| + 4))^2`
   inside the zero-free region.
-/

namespace HeathBrown2001

open Complex Filter Topology Metric Set
open scoped Classical

noncomputable section

/-! ## Section 1: Uniform Polynomial Bounds on `rayHeckeLExt` for `3/4 <= Re(s)` -/

/-- Explicit linear bound in `1 + |j| + |k|` on the ray-class counting error constant
    for any fixed modulus `M >= 1`. -/
lemma rayGrossenchar_const_le_linear {M : ℕ} (_hM : 1 ≤ M) :
    ∃ C_M > 0, ∀ (χ : RayChar M) (j k : ℤ),
      ((cubicUnitResidues M).card : ℝ) * omegaGrossenCongrConst M ((j : ℝ) + thetaOf χ) k ≤
        C_M * (1 + (|j| : ℝ) + (|k| : ℝ)) := by
  have hlog_pos : 0 < Real.log eps0 := Real.log_pos eps0_gt_one
  have hs27 : 0 < Real.sqrt 27 := Real.sqrt_pos.mpr (by norm_num)
  have heps_pos : 0 < eps0 := eps0_pos
  set A1 : ℝ := 208 * (2 * Real.pi / (3 * Real.log eps0))
  set A2 : ℝ := 96 + 208 * (|phi0| / (3 * Real.log eps0))
  set A0 : ℝ := A1 + 1
  set K_lip : ℝ := max (max A0 A1) A2
  have hA0_pos : 0 < A0 := by unfold A0 A1; positivity
  have hKlip_pos : 0 < K_lip := lt_of_lt_of_le hA0_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  have hlip_le : ∀ (χ : RayChar M) (j k : ℤ),
      omegaGrossenLip ((j : ℝ) + thetaOf χ) k ≤ K_lip * (1 + (|j| : ℝ) + (|k| : ℝ)) := by
    intro χ j k
    have hth0 : 0 ≤ thetaOf χ := thetaOf_nonneg χ
    have hth1 : thetaOf χ < 1 := thetaOf_lt_one χ
    have hμ_abs : |(j : ℝ) + thetaOf χ| ≤ (|j| : ℝ) + 1 := by
      have h1 := abs_add_le (j : ℝ) (thetaOf χ)
      rw [abs_of_nonneg hth0] at h1
      have hj : |(j : ℝ)| = (|j| : ℝ) := by norm_cast
      linarith
    have hden_pos : 0 < 3 * Real.log eps0 := by positivity
    have hα : |(2 * Real.pi * ((j : ℝ) + thetaOf χ) - (k : ℝ) * phi0) / (3 * Real.log eps0)| ≤
        (2 * Real.pi / (3 * Real.log eps0)) * ((|j| : ℝ) + 1) +
        (|phi0| / (3 * Real.log eps0)) * (|k| : ℝ) := by
      rw [abs_div, abs_of_pos hden_pos]
      have htri : |2 * Real.pi * ((j : ℝ) + thetaOf χ) - (k : ℝ) * phi0| ≤
          2 * Real.pi * |(j : ℝ) + thetaOf χ| + (|k| : ℝ) * |phi0| := by
        have h1 := abs_sub (2 * Real.pi * ((j : ℝ) + thetaOf χ)) ((k : ℝ) * phi0)
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_mul] at h1
        have hk : |(k : ℝ)| = (|k| : ℝ) := by norm_cast
        linarith
      have h2 : 2 * Real.pi * |(j : ℝ) + thetaOf χ| ≤ 2 * Real.pi * ((|j| : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hμ_abs (by positivity)
      rw [div_le_iff₀ hden_pos]
      calc |2 * Real.pi * ((j : ℝ) + thetaOf χ) - (k : ℝ) * phi0|
          ≤ 2 * Real.pi * ((|j| : ℝ) + 1) + (|k| : ℝ) * |phi0| := by linarith
        _ = ((2 * Real.pi / (3 * Real.log eps0)) * ((|j| : ℝ) + 1) +
            (|phi0| / (3 * Real.log eps0)) * (|k| : ℝ)) * (3 * Real.log eps0) := by
            field_simp [hden_pos.ne']
    have hK0 : A0 ≤ K_lip := le_trans (le_max_left _ _) (le_max_left _ _)
    have hK1 : A1 ≤ K_lip := le_trans (le_max_right _ _) (le_max_left _ _)
    have hK2 : A2 ≤ K_lip := le_max_right _ _
    have hj_nn : 0 ≤ (|j| : ℝ) := by positivity
    have hk_nn : 0 ≤ (|k| : ℝ) := by positivity
    unfold omegaGrossenLip
    calc 96 * (|k| : ℝ) +
          208 * |(2 * Real.pi * ((j : ℝ) + thetaOf χ) - (k : ℝ) * phi0) / (3 * Real.log eps0)| + 1
        ≤ 96 * (|k| : ℝ) +
          208 * ((2 * Real.pi / (3 * Real.log eps0)) * ((|j| : ℝ) + 1) +
            (|phi0| / (3 * Real.log eps0)) * (|k| : ℝ)) + 1 := by linarith
      _ = A0 + A1 * (|j| : ℝ) + A2 * (|k| : ℝ) := by unfold A0 A1 A2; ring
      _ ≤ K_lip * 1 + K_lip * (|j| : ℝ) + K_lip * (|k| : ℝ) := by nlinarith
      _ = K_lip * (1 + (|j| : ℝ) + (|k| : ℝ)) := by ring
  set B_base : ℝ :=
    (Real.sqrt 27)⁻¹ * (2 * (27000 * Real.pi) + 2 * (Real.pi * 96 ^ 3)) + 1 +
    (((fundDomainFinset ((20 * (M : ℝ)) ^ 3)).card : ℝ) + gamma0 * (20 : ℝ) ^ 3 + 1)
  set B_lip : ℝ := (Real.sqrt 27)⁻¹ * ((Real.pi / 2) * eps0 ^ 2) * K_lip
  have hBbase_pos : 0 < B_base := by
    have : 0 < gamma0 := by unfold gamma0; positivity
    unfold B_base; positivity
  have hBlip_pos : 0 < B_lip := by unfold B_lip; positivity
  set C_M : ℝ := (((cubicUnitResidues M).card : ℝ) + 1) * (B_base + B_lip)
  refine ⟨C_M, by positivity, fun χ j k => ?_⟩
  have h1jk : (1 : ℝ) ≤ 1 + (|j| : ℝ) + (|k| : ℝ) := by
    have : 0 ≤ (|j| : ℝ) := by positivity
    have : 0 ≤ (|k| : ℝ) := by positivity
    linarith
  have hcongr_le : omegaGrossenCongrConst M ((j : ℝ) + thetaOf χ) k ≤
      (B_base + B_lip) * (1 + (|j| : ℝ) + (|k| : ℝ)) := by
    unfold omegaGrossenCongrConst
    apply max_le
    · have hl := hlip_le χ j k
      have hfac_nn : 0 ≤ (Real.sqrt 27)⁻¹ * ((Real.pi / 2) * eps0 ^ 2) := by positivity
      have h1 : (Real.sqrt 27)⁻¹ *
          (2 * (27000 * Real.pi) + 2 * (Real.pi * 96 ^ 3) +
            omegaGrossenLip ((j : ℝ) + thetaOf χ) k * ((Real.pi / 2) * eps0 ^ 2)) + 1 ≤
          B_base + B_lip * (1 + (|j| : ℝ) + (|k| : ℝ)) := by
        have hstep := mul_le_mul_of_nonneg_left hl hfac_nn
        have hBsmall_nn : 0 ≤ ((fundDomainFinset ((20 * (M : ℝ)) ^ 3)).card : ℝ) +
            gamma0 * (20 : ℝ) ^ 3 + 1 := by
          have : 0 < gamma0 := by unfold gamma0; positivity
          positivity
        unfold B_base B_lip
        nlinarith
      nlinarith
    · have hsmall_le : ((fundDomainFinset ((20 * (M : ℝ)) ^ 3)).card : ℝ) +
          gamma0 * (20 : ℝ) ^ 3 + 1 ≤ B_base := by
        unfold B_base
        have : 0 ≤ (Real.sqrt 27)⁻¹ * (2 * (27000 * Real.pi) + 2 * (Real.pi * 96 ^ 3)) + 1 := by
          positivity
        linarith
      nlinarith
  have hcard_le : ((cubicUnitResidues M).card : ℝ) ≤ ((cubicUnitResidues M).card : ℝ) + 1 := by
    linarith
  have hcard_nn : 0 ≤ ((cubicUnitResidues M).card : ℝ) := by positivity
  calc ((cubicUnitResidues M).card : ℝ) * omegaGrossenCongrConst M ((j : ℝ) + thetaOf χ) k
      ≤ ((cubicUnitResidues M).card : ℝ) * ((B_base + B_lip) * (1 + (|j| : ℝ) + (|k| : ℝ))) :=
        mul_le_mul_of_nonneg_left hcongr_le hcard_nn
    _ ≤ (((cubicUnitResidues M).card : ℝ) + 1) * ((B_base + B_lip) * (1 + (|j| : ℝ) + (|k| : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = C_M * (1 + (|j| : ℝ) + (|k| : ℝ)) := by unfold C_M; ring

/-- Mean value bound for `n^(-s) - u^(-s)` for `1 ≤ n ≤ u` and `Re(s) > 0`. -/
lemma norm_nat_cpow_neg_sub_real_le {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hnu : (n : ℝ) ≤ u)
    {s : ℂ} (hs : 0 < s.re) :
    ‖(n : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) * (u - (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  have hderiv : ∀ t ∈ Set.Icc (n : ℝ) u,
      HasDerivWithinAt f ((-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc (n : ℝ) u) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
    have hslit : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [ht_pos])
    have h1 : HasDerivAt (fun x : ℂ => x ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1) * 1) (t : ℂ) :=
      (hasDerivAt_id (t : ℂ)).cpow_const hslit
    simpa [f] using h1.comp_ofReal.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (n : ℝ) u,
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos hn_pos ht.1 (by linarith)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (n : ℝ) u)
    (Set.left_mem_Icc.mpr hnu)
    (Set.right_mem_Icc.mpr hnu)
  have hdist : ‖u - (n : ℝ)‖ = u - (n : ℝ) := Real.norm_of_nonneg (by linarith)
  have hsub : f u - f (n : ℝ) = (u : ℂ) ^ (-s) - (n : ℂ) ^ (-s) := rfl
  rw [hsub, hdist] at hmv
  rw [norm_sub_rev]
  exact hmv

lemma norm_nat_cpow_neg_sub_succ_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have h := norm_nat_cpow_neg_sub_real_le hn (u := (n : ℝ) + 1) (by linarith) hs
  have h1 : (((n : ℝ) + 1 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [h1] at h
  simpa using h

/-- Uniform polynomial bound on `rayHeckeLRemainder χ j k s` for `3/4 <= s.re`. -/
theorem norm_rayHeckeLRemainder_le_of_re_ge {M : ℕ} (hM : 1 ≤ M) :
    ∃ C_M > 0, ∀ (χ : RayChar M) (j k : ℤ) (s : ℂ),
      (3 : ℝ) / 4 ≤ s.re →
      ‖rayHeckeLRemainder χ j k s‖ ≤ C_M * (1 + (|j| : ℝ) + (|k| : ℝ)) * (1 + ‖s‖) := by
  obtain ⟨C1, hC1_pos, hC1⟩ := rayGrossenchar_const_le_linear hM
  obtain ⟨C0, hC0_pos, hC0⟩ := sum_rayGrossenchar_trivial_main hM
  have hsum_conv : Summable (fun n : ℕ => ((n : ℝ) ^ (-(13 : ℝ) / 12))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  set S13 : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(13 : ℝ) / 12)
  have hS13_nn : 0 ≤ S13 := tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  set C_tot : ℝ := max C1 C0 * (S13 + 1) + 1
  refine ⟨C_tot, by positivity, fun χ j k s hs => ?_⟩
  have hs_pos : 0 < s.re := by linarith
  have h1jk : (1 : ℝ) ≤ 1 + (|j| : ℝ) + (|k| : ℝ) := by
    have : 0 ≤ (|j| : ℝ) := by positivity
    have : 0 ≤ (|k| : ℝ) := by positivity
    linarith
  let c : ℂ := if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then 0 else (rayPrincipalResidue M : ℂ)
  have hSn : ∀ n : ℕ, 1 ≤ n →
      ‖(∑ z ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ j k z) - c * (n : ℂ)‖ ≤
        max C1 C0 * (1 + (|j| : ℝ) + (|k| : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    by_cases hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0)
    · have hc0 : c = 0 := ite_eq_left_iff.mpr (fun h => absurd hnt h)
      rw [hc0, zero_mul, sub_zero]
      have hb := sum_rayGrossenchar_bound_explicit hM χ j k hnt (n : ℝ) hn1
      have hlin := hC1 χ j k
      have hpow_nn : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
      calc ‖∑ z ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ j k z‖
          ≤ ((cubicUnitResidues M).card : ℝ) * omegaGrossenCongrConst M ((j : ℝ) + thetaOf χ) k *
              (n : ℝ) ^ ((2 : ℝ) / 3) := hb
        _ ≤ (C1 * (1 + (|j| : ℝ) + (|k| : ℝ))) * (n : ℝ) ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right hlin hpow_nn
        _ ≤ (max C1 C0 * (1 + (|j| : ℝ) + (|k| : ℝ))) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
            gcongr; exact le_max_left _ _
    · have hc_val : c = (rayPrincipalResidue M : ℂ) := ite_eq_right_iff.mpr (fun h => absurd h hnt)
      rw [hc_val]
      push Not at hnt
      rcases hnt with ⟨htriv, hjk⟩
      have hj0 : j = 0 := congrArg Prod.fst hjk
      have hk0 : k = 0 := congrArg Prod.snd hjk
      subst hj0; subst hk0
      have hrew : ∑ z ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ 0 0 z =
          ∑ z ∈ fundDomainFinset (n : ℝ), rayGrossenchar (RayChar.trivial M) 0 0 z :=
        Finset.sum_congr rfl fun z _ =>
          rayGrossenchar_eq_trivial_of_not_isNontrivial hM htriv 0 0 z
      rw [hrew]
      have hmul : (rayPrincipalResidue M : ℂ) * (n : ℂ) =
          (((((cubicUnitResidues M).card : ℝ) / (M : ℝ) ^ 3) * gamma0 * (n : ℝ) : ℝ) : ℂ) := by
        unfold rayPrincipalResidue; push_cast; ring
      rw [hmul]
      have h0 := hC0 (n : ℝ) hn1
      have hpow_nn : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
      calc ‖(∑ z ∈ fundDomainFinset (n : ℝ), rayGrossenchar (RayChar.trivial M) 0 0 z) -
              (((((cubicUnitResidues M).card : ℝ) / (M : ℝ) ^ 3) * gamma0 * (n : ℝ) : ℝ) : ℂ)‖
          ≤ C0 * (n : ℝ) ^ ((2 : ℝ) / 3) := h0
        _ ≤ (max C1 C0 * (1 + (|(0 : ℤ)| : ℝ) + (|(0 : ℤ)| : ℝ))) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
            have hle : C0 ≤ max C1 C0 := le_max_right _ _
            simp only [abs_zero, Int.cast_zero, add_zero, mul_one]
            exact mul_le_mul_of_nonneg_right hle hpow_nn
  have hterm : ∀ n : ℕ,
      ‖if n = 0 then (0 : ℂ) else
        ((∑ z ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ j k z) - c * (n : ℂ)) *
          ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖ ≤
        (max C1 C0 * (1 + (|j| : ℝ) + (|k| : ℝ)) * ‖s‖) * (n : ℝ) ^ (-(13 : ℝ) / 12) := by
    intro n
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte, norm_zero]
      positivity
    · simp only [hn0, ↓reduceIte, norm_mul]
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h1 := hSn n hn1
      have h2 := norm_nat_cpow_neg_sub_succ_le hn1 hs_pos
      have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      have hpow : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-s.re - 1) ≤ (n : ℝ) ^ (-(13 : ℝ) / 12) := by
        rw [← Real.rpow_add hn_pos]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      calc ‖(∑ z ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ j k z) - c * (n : ℂ)‖ *
            ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖
          ≤ max C1 C0 * (1 + (|j| : ℝ) + (|k| : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / 3) *
              (‖s‖ * (n : ℝ) ^ (-s.re - 1)) := hmul
        _ = (max C1 C0 * (1 + (|j| : ℝ) + (|k| : ℝ)) * ‖s‖) *
              ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-s.re - 1)) := by ring
        _ ≤ (max C1 C0 * (1 + (|j| : ℝ) + (|k| : ℝ)) * ‖s‖) * (n : ℝ) ^ (-(13 : ℝ) / 12) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
  have hmaj : Summable (fun n : ℕ =>
      (max C1 C0 * (1 + (|j| : ℝ) + (|k| : ℝ)) * ‖s‖) * (n : ℝ) ^ (-(13 : ℝ) / 12)) :=
    hsum_conv.mul_left _
  have hsum_norm : Summable (fun n : ℕ =>
      ‖if n = 0 then (0 : ℂ) else
        ((∑ z ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ j k z) - c * (n : ℂ)) *
          ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖) :=
    hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  unfold rayHeckeLRemainder
  dsimp only
  calc ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else
          ((∑ z ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ j k z) - c * (n : ℂ)) *
            ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖
      ≤ ∑' n : ℕ, ‖if n = 0 then (0 : ℂ) else
          ((∑ z ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ j k z) - c * (n : ℂ)) *
            ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (max C1 C0 * (1 + (|j| : ℝ) + (|k| : ℝ)) * ‖s‖) * (n : ℝ) ^ (-(13 : ℝ) / 12) :=
        Summable.tsum_le_tsum hterm hsum_norm hmaj
    _ = (max C1 C0 * (1 + (|j| : ℝ) + (|k| : ℝ)) * ‖s‖) * S13 := by rw [tsum_mul_left]
    _ = (max C1 C0 * S13) * (1 + (|j| : ℝ) + (|k| : ℝ)) * ‖s‖ := by ring
    _ ≤ C_tot * (1 + (|j| : ℝ) + (|k| : ℝ)) * (1 + ‖s‖) := by
        have h1 : max C1 C0 * S13 ≤ C_tot := by
          unfold C_tot
          have hmax_pos : 0 < max C1 C0 := lt_of_lt_of_le hC1_pos (le_max_left _ _)
          linarith
        have h2 : ‖s‖ ≤ 1 + ‖s‖ := by linarith
        gcongr

/-- Elementary polynomial bound on `(s - 1) * riemannZeta s` on `{3/4 <= Re(s) <= 2}` via
    Euler-Maclaurin `riemannZeta s - 1 / (s - 1) = ∑_{n >= 1} ∫_n^{n+1} (n^(-s) - u^(-s)) du`. -/
lemma norm_sub_one_mul_riemannZeta_le :
    ∃ C_z > 0, ∀ s : ℂ, (3 : ℝ) / 4 ≤ s.re → s.re ≤ 2 →
      ‖(s - 1) * riemannZeta s‖ ≤ C_z * (1 + ‖s‖) ^ 2 := by
  let term : ℕ → ℂ → ℂ := fun n s =>
    if n = 0 then 0 else ∫ u in (n : ℝ)..((n : ℝ) + 1), ((n : ℂ) ^ (-s) - (u : ℂ) ^ (-s))
  have hterm_bnd : ∀ n : ℕ, ∀ s : ℂ, (3 : ℝ) / 4 ≤ s.re →
      ‖term n s‖ ≤ ‖s‖ * (n : ℝ) ^ (-(7 : ℝ) / 4) := by
    intro n s hs
    by_cases hn0 : n = 0
    · simp only [term, hn0, ↓reduceIte, norm_zero]; positivity
    · simp only [term, hn0, ↓reduceIte]
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hs_pos : 0 < s.re := by linarith
      have hint_bnd : ∀ u ∈ Set.uIoc (n : ℝ) ((n : ℝ) + 1),
          ‖(n : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
        intro u hu
        rw [Set.uIoc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)] at hu
        have hmv := norm_nat_cpow_neg_sub_real_le hn1 hu.1.le hs_pos
        have hlen : u - (n : ℝ) ≤ 1 := by linarith [hu.2]
        calc ‖(n : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖
            ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) * (u - (n : ℝ)) := hmv
          _ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) * 1 :=
              mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = ‖s‖ * (n : ℝ) ^ (-s.re - 1) := mul_one _
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hint_bnd
      have hlen : |((n : ℝ) + 1) - (n : ℝ)| = 1 := by norm_num
      rw [hlen, mul_one] at h1
      calc ‖∫ u in (n : ℝ)..((n : ℝ) + 1), ((n : ℂ) ^ (-s) - (u : ℂ) ^ (-s))‖
          ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := h1
        _ ≤ ‖s‖ * (n : ℝ) ^ (-(7 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) (norm_nonneg s)
  have hsum74 : Summable (fun n : ℕ => (n : ℝ) ^ (-(7 : ℝ) / 4)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  set S74 : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(7 : ℝ) / 4)
  have hS74_nn : 0 ≤ S74 := tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  -- Explicit formula for `term n s` when `n ≥ 1` and `s ≠ 1`:
  have hterm_eval : ∀ n : ℕ, 1 ≤ n → ∀ w : ℂ, w ≠ 1 →
      term n w = (n : ℂ) ^ (-w) -
        (((n + 1 : ℕ) : ℂ) ^ (1 - w) - (n : ℂ) ^ (1 - w)) / (1 - w) := by
    intro n hn1 w hw1
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hne : (1 - w : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
    simp only [term, hn0, ↓reduceIte]
    have hcont1 : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-w)) (Set.uIcc (n : ℝ) ((n : ℝ) + 1)) := by
      rw [Set.uIcc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)]
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hn_pos hu.1
      exact (Complex.continuousAt_ofReal_cpow_const u (-w) (Or.inr hu_pos.ne')).continuousWithinAt
    rw [intervalIntegral.integral_sub intervalIntegrable_const hcont1.intervalIntegrable,
      intervalIntegral.integral_const, Complex.real_smul]
    have hlen : ((n : ℝ) + 1) - (n : ℝ) = 1 := by ring
    rw [hlen, Complex.ofReal_one, one_mul]
    congr 1
    have hF : ∀ u ∈ Set.uIcc (n : ℝ) ((n : ℝ) + 1),
        HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - w) / (1 - w)) ((u : ℂ) ^ (-w)) u := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hn_pos hu.1
      have hslit : (u : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [hu_pos])
      have h1 : HasDerivAt (fun x : ℂ => x ^ (1 - w)) ((1 - w) * (u : ℂ) ^ (1 - w - 1) * 1) (u : ℂ) :=
        (hasDerivAt_id (u : ℂ)).cpow_const hslit
      have hd := h1.comp_ofReal.div_const (1 - w)
      convert hd using 1
      rw [mul_one, mul_div_cancel_left₀ _ hne]; congr 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont1.intervalIntegrable]
    have hcast : (((n : ℝ) + 1 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_natCast, sub_div]
  let Z : ℂ → ℂ := fun s => 1 + (s - 1) * ∑' n : ℕ, term n s
  let U : Set ℂ := {w : ℂ | (3 : ℝ) / 4 < w.re} \ {(1 : ℂ)}
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  -- Show `Z` is differentiable on `U` (we do NOT even need differentiability at `s = 1`!).
  have hZ_diff_U : DifferentiableOn ℂ Z U := by
    have hsum_diff : DifferentiableOn ℂ (fun s => ∑' n : ℕ, term n s) U := by
      intro s0 hs0
      have hs0_re : (3 : ℝ) / 4 < s0.re := hs0.1
      have hs0_ne1 : s0 ≠ 1 := by simpa using hs0.2
      set r0 : ℝ := min 1 (min ((s0.re - (3 : ℝ) / 4) / 2) (‖s0 - 1‖ / 2))
      have hr0_pos : 0 < r0 := by
        have h1 : 0 < s0.re - (3 : ℝ) / 4 := by linarith
        have h2 : 0 < ‖s0 - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs0_ne1)
        unfold r0; positivity
      have hsub : Metric.ball s0 r0 ⊆ U := by
        intro s hs
        have hdist : ‖s - s0‖ < r0 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have hre : |s.re - s0.re| ≤ ‖s - s0‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s0)
        have hr0_re : r0 ≤ (s0.re - (3 : ℝ) / 4) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hr0_1 : r0 ≤ ‖s0 - 1‖ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        refine ⟨by show (3 : ℝ) / 4 < s.re; linarith [(abs_le.mp hre).1], ?_⟩
        intro h1
        have heq : s = 1 := by simpa using h1
        rw [heq, norm_sub_rev] at hdist
        have : 0 < ‖s0 - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs0_ne1)
        linarith
      have hM : ∀ n : ℕ, ∀ s ∈ Metric.ball s0 r0,
          ‖term n s‖ ≤ (‖s0‖ + 1) * (n : ℝ) ^ (-(7 : ℝ) / 4) := by
        intro n s hs
        have hdist : ‖s - s0‖ < r0 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have hr0_le1 : r0 ≤ 1 := min_le_left _ _
        have hns : ‖s‖ ≤ ‖s0‖ + 1 := by
          have hrew : s = (s - s0) + s0 := by ring
          rw [hrew]; linarith [norm_add_le (s - s0) s0]
        exact (hterm_bnd n s (hsub hs).1.le).trans
          (mul_le_mul_of_nonneg_right hns (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ (term n) (Metric.ball s0 r0) := by
        intro n
        by_cases hn0 : n = 0
        · simp only [term, hn0, ↓reduceIte]; exact differentiableOn_const 0
        · have hn1 : 1 ≤ n := by omega
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          intro w hw
          have hw_ne1 : w ≠ 1 := by simpa using (hsub hw).2
          have hev : term n =ᶠ[𝓝 w] fun z =>
              (n : ℂ) ^ (-z) - (((n + 1 : ℕ) : ℂ) ^ (1 - z) - (n : ℂ) ^ (1 - z)) / (1 - z) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
            exact hterm_eval n hn1 z (by simpa using (hsub hz).2)
          refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev).differentiableWithinAt
          have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
          have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          have h1 : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ (-z)) w :=
            DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hn_ne)
          have h2 : DifferentiableAt ℂ (fun z : ℂ => ((n + 1 : ℕ) : ℂ) ^ (1 - z)) w :=
            DifferentiableAt.const_cpow ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl hn1_ne)
          have h3 : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ (1 - z)) w :=
            DifferentiableAt.const_cpow ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl hn_ne)
          exact h1.sub ((h2.sub h3).div ((differentiableAt_const 1).sub differentiableAt_id)
            (sub_ne_zero.mpr (Ne.symm hw_ne1)))
      have hdiff_ball : DifferentiableOn ℂ (fun s => ∑' n : ℕ, term n s) (Metric.ball s0 r0) :=
        differentiableOn_tsum_of_summable_norm (hsum74.mul_left (‖s0‖ + 1))
          hterm_diff Metric.isOpen_ball (fun n s hs => hM n s hs)
      exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0_pos))).differentiableWithinAt
    exact (differentiableOn_const 1).add
      ((differentiableOn_id.sub (differentiableOn_const 1)).mul hsum_diff)
  have hZ_eq_gt1 : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * riemannZeta s := by
    intro s hs
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
    have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hsum_term : Summable (fun n : ℕ => term n s) :=
      (hsum74.mul_left ‖s‖).of_norm_bounded fun n => hterm_bnd n s (by linarith)
    have hlim_Z : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), term n s)
        atTop (𝓝 (∑' n : ℕ, term n s)) :=
      (hsum_term.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), term n s =
        (∑ n ∈ Finset.range N, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) -
          (1 - ((N + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1) := by
      intro N
      have h0 : ∑ n ∈ Finset.range (N + 1), term n s =
          ∑ n ∈ Finset.range N, term (n + 1) s := by
        rw [Finset.sum_range_succ']; simp [term]
      rw [h0]
      have hval : ∀ n : ℕ, term (n + 1) s =
          (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s -
            (((n + 1 : ℕ) : ℂ) ^ (1 - s) - ((n + 2 : ℕ) : ℂ) ^ (1 - s)) / (s - 1) := by
        intro n
        rw [hterm_eval (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) s hs1, Complex.cpow_neg, one_div]
        have hsign : (1 - s : ℂ) = -(s - 1) := by ring
        rw [hsign]
        field_simp [hsm1]
        ring
      simp_rw [hval, Finset.sum_sub_distrib, ← Finset.sum_div]
      congr 1
      have htel : ∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℂ) ^ (1 - s) - ((n + 2 : ℕ) : ℂ) ^ (1 - s)) =
          1 - ((N + 1 : ℕ) : ℂ) ^ (1 - s) := by
        clear h0
        induction N with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      rw [htel]
    have hlim_zeta : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s)
        atTop (𝓝 (∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s)) :=
      ((Complex.summable_one_div_nat_cpow.mpr hs).comp_injective Nat.succ_injective).hasSum.tendsto_sum_nat
    have hlim_pow : Filter.Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ N : ℕ, ‖((N + 1 : ℕ) : ℂ) ^ (1 - s)‖ = ((N + 1 : ℕ) : ℝ) ^ (-(s.re - 1)) := by
        intro N
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
        congr 1
        simp only [Complex.sub_re, Complex.one_re]; ring
      simp_rw [hnorm]
      exact (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    have hlim_rhs : Filter.Tendsto
        (fun N : ℕ => (∑ n ∈ Finset.range N, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) -
          (1 - ((N + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1))
        atTop (𝓝 ((∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) - 1 / (s - 1))) := by
      have h1 := hlim_zeta.sub ((tendsto_const_nhds (x := (1 : ℂ)).sub hlim_pow).div_const (s - 1))
      rw [sub_zero] at h1
      exact h1
    have hsum_eq : ∑' n : ℕ, term n s =
        (∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) - 1 / (s - 1) := by
      have hlim_Z' : Filter.Tendsto
          (fun N : ℕ => (∑ n ∈ Finset.range N, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) -
            (1 - ((N + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1))
          atTop (𝓝 (∑' n : ℕ, term n s)) := by
        refine hlim_Z.congr (fun N => hpart N)
      exact tendsto_nhds_unique hlim_Z' hlim_rhs
    unfold Z; rw [hsum_eq]
    have hcast_sum : (∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) =
        ∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s := by
      congr 1; ext n; push_cast; rfl
    rw [hcast_sum]; field_simp [hsm1]; ring
  have hZ_eq_all : ∀ s : ℂ, (3 : ℝ) / 4 < s.re → s ≠ 1 → Z s = (s - 1) * riemannZeta s := by
    intro s hs hs1
    have hU_conn : IsPreconnected U := by
      have hseg : ∀ a b : ℂ, (∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • a + t • b ∈ U) →
          JoinedIn U a b := by
        intro a b hab
        refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b, by fun_prop⟩,
          by simp, by simp⟩, fun t => hab t.1 t.2.1 t.2.2⟩
      have hpc : IsPathConnected U := by
        refine ⟨(2 : ℂ), ⟨by norm_num, by norm_num⟩, fun w hw => ?_⟩
        have hw_re : (3 : ℝ) / 4 < w.re := hw.1
        have hw_ne1 : w ≠ 1 := by simpa using hw.2
        by_cases him : w.im ≠ 0
        · refine (hseg (2 : ℂ) (2 + (w.im : ℂ) * Complex.I) fun t ht0 ht1 => ?_).trans
            (hseg (2 + (w.im : ℂ) * Complex.I) w fun t ht0 ht1 => ?_)
          · refine ⟨?_, ?_⟩
            · simp only [Set.mem_setOf_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
                Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
              linarith
            · intro h1; have := congrArg Complex.re h1
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
                Complex.one_re, mul_zero, sub_zero, zero_mul, add_zero] at this
              linarith
          · refine ⟨?_, ?_⟩
            · simp only [Set.mem_setOf_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
                Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
              have hpos : 0 < (1 - t) * (2 - (3 : ℝ) / 4) + t * (w.re - 3 / 4) := by
                by_cases ht : t = 0
                · subst ht; norm_num
                · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
                  have h1 : 0 ≤ (1 - t) * (2 - (3 : ℝ) / 4) := mul_nonneg (by linarith) (by norm_num)
                  have h2 : 0 < t * (w.re - 3 / 4) := mul_pos ht_pos (by linarith)
                  linarith
              linarith
            · intro h1; have := congrArg Complex.im h1
              simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
                Complex.one_im, mul_zero, zero_mul, add_zero, mul_one, zero_add] at this
              exact him (by linarith)
        · push_neg at him
          refine (hseg (2 : ℂ) (2 + Complex.I) fun t ht0 ht1 => ?_).trans
            ((hseg (2 + Complex.I) (w + Complex.I) fun t ht0 ht1 => ?_).trans
            (hseg (w + Complex.I) w fun t ht0 ht1 => ?_))
          · refine ⟨?_, ?_⟩
            · simp only [Set.mem_setOf_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
                Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
              linarith
            · intro h1; have := congrArg Complex.re h1
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, Complex.re_ofNat,
                Complex.I_re, Complex.I_im, Complex.one_re, mul_zero, sub_zero, zero_mul, add_zero] at this
              linarith
          · refine ⟨?_, ?_⟩
            · simp only [Set.mem_setOf_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
                Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
              have hpos : 0 < (1 - t) * (2 - (3 : ℝ) / 4) + t * (w.re - 3 / 4) := by
                by_cases ht : t = 0
                · subst ht; norm_num
                · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
                  have h1 : 0 ≤ (1 - t) * (2 - (3 : ℝ) / 4) := mul_nonneg (by linarith) (by norm_num)
                  have h2 : 0 < t * (w.re - 3 / 4) := mul_pos ht_pos (by linarith)
                  linarith
              linarith
            · intro h1; have := congrArg Complex.im h1
              simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
                Complex.one_im, mul_zero, zero_mul, add_zero, mul_one, zero_add, him] at this
              linarith
          · refine ⟨?_, ?_⟩
            · simp only [Set.mem_setOf_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
                mul_zero, sub_zero, zero_mul, add_zero]
              nlinarith
            · intro h1; have := congrArg Complex.re h1
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
                mul_zero, sub_zero, zero_mul, add_zero] at this
              have hw1_re : w.re = 1 := by linarith
              exact hw_ne1 (Complex.ext hw1_re him)
      exact (IsPathConnected.isConnected hpc).isPreconnected
    have hZ_an : AnalyticOnNhd ℂ Z U := hZ_diff_U.analyticOnNhd hU_open
    have hR_an : AnalyticOnNhd ℂ (fun w => (w - 1) * riemannZeta w) U := by
      refine DifferentiableOn.analyticOnNhd ?_ hU_open
      intro w hw
      exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
        (differentiableAt_riemannZeta (by simpa using hw.2))).differentiableWithinAt
    have h2_mem : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
    have hev : Z =ᶠ[𝓝 (2 : ℂ)] (fun w => (w - 1) * riemannZeta w) := by
      have hopen1 : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
      exact hZ_eq_gt1 w hw
    exact hZ_an.eqOn_of_preconnected_of_eventuallyEq hR_an hU_conn h2_mem hev ⟨hs, hs1⟩
  refine ⟨S74 + 4, by positivity, fun s hs_lo _ => ?_⟩
  by_cases hs1 : s = 1
  · subst hs1; simp only [sub_self, zero_mul, norm_zero]; positivity
  · have hZ_bnd : ∀ w : ℂ, (3 : ℝ) / 4 ≤ w.re → ‖Z w‖ ≤ (S74 + 4) * (1 + ‖w‖) ^ 2 := by
      intro w hw
      have hmaj : Summable (fun n : ℕ => ‖w‖ * (n : ℝ) ^ (-(7 : ℝ) / 4)) :=
        hsum74.mul_left ‖w‖
      have hsum_norm : Summable (fun n : ℕ => ‖term n w‖) :=
        hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm_bnd n w hw)
      have hsum_le : ‖∑' n : ℕ, term n w‖ ≤ ‖w‖ * S74 := by
        calc ‖∑' n : ℕ, term n w‖
            ≤ ∑' n : ℕ, ‖term n w‖ := norm_tsum_le_tsum_norm hsum_norm
          _ ≤ ∑' n : ℕ, ‖w‖ * (n : ℝ) ^ (-(7 : ℝ) / 4) :=
              Summable.tsum_le_tsum (fun n => hterm_bnd n w hw) hsum_norm hmaj
          _ = ‖w‖ * S74 := by rw [tsum_mul_left]
      have hw1 : ‖w - 1‖ ≤ 1 + ‖w‖ := by
        calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le w 1
          _ = 1 + ‖w‖ := by rw [norm_one, add_comm]
      have hnw : 0 ≤ ‖w‖ := norm_nonneg w
      calc ‖Z w‖ = ‖1 + (w - 1) * ∑' n : ℕ, term n w‖ := rfl
        _ ≤ 1 + ‖w - 1‖ * ‖∑' n : ℕ, term n w‖ := (norm_add_le _ _).trans (by rw [norm_one, norm_mul])
        _ ≤ 1 + (1 + ‖w‖) * (‖w‖ * S74) := by
            have := mul_le_mul hw1 hsum_le (norm_nonneg _) (by positivity)
            linarith
        _ ≤ (S74 + 4) * (1 + ‖w‖) ^ 2 := by nlinarith
    by_cases hs_gt : (3 : ℝ) / 4 < s.re
    · rw [← hZ_eq_all s hs_gt hs1]
      exact hZ_bnd s hs_lo
    · have hcont : ContinuousAt (fun w : ℂ => (w - 1) * riemannZeta w) s :=
        ((differentiableAt_id.sub (differentiableAt_const 1)).mul
          (differentiableAt_riemannZeta hs1)).continuousAt
      have hseq : Filter.Tendsto (fun m : ℕ => s + (((1 : ℝ) / ((m : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 s) := by
        have h0 : Filter.Tendsto (fun m : ℕ => (((1 : ℝ) / ((m : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
          have hr : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
          have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
          rw [Complex.ofReal_zero] at hc
          exact hc
        simpa using tendsto_const_nhds.add h0
      have hlim_lhs : Filter.Tendsto (fun m : ℕ =>
          ‖(s + (((1 : ℝ) / ((m : ℝ) + 2) : ℝ) : ℂ) - 1) * riemannZeta (s + (((1 : ℝ) / ((m : ℝ) + 2) : ℝ) : ℂ))‖)
          atTop (𝓝 ‖(s - 1) * riemannZeta s‖) :=
        (hcont.norm.tendsto).comp hseq
      have hlim_rhs : Filter.Tendsto (fun m : ℕ =>
          (S74 + 4) * (1 + ‖s + (((1 : ℝ) / ((m : ℝ) + 2) : ℝ) : ℂ)‖) ^ 2)
          atTop (𝓝 ((S74 + 4) * (1 + ‖s‖) ^ 2)) :=
        (((continuous_const.add continuous_norm).pow 2).const_mul (S74 + 4)).continuousAt.tendsto.comp hseq
      refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
      filter_upwards [Filter.eventually_ge_atTop 3] with m hm
      have hre_gt : (3 : ℝ) / 4 < (s + (((1 : ℝ) / ((m : ℝ) + 2) : ℝ) : ℂ)).re := by
        simp only [Complex.add_re, Complex.ofReal_re]
        have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
        linarith
      have hne1 : s + (((1 : ℝ) / ((m : ℝ) + 2) : ℝ) : ℂ) ≠ 1 := by
        intro heq
        have hre := congrArg Complex.re heq
        simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hre
        have hm2 : (5 : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast (show 5 ≤ m + 2 by omega)
        have hsmall : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 5 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hs_eq : s.re = 3 / 4 := le_antisymm (not_lt.mp hs_gt) hs_lo
        linarith
      rw [← hZ_eq_all _ hre_gt hne1]
      exact hZ_bnd _ hre_gt.le

/-- Combined uniform polynomial upper bound on `rayHeckeLExt` (and `(s - 1) * rayHeckeLExt` for trivial)
    in `{3/4 <= Re(s) <= 2}` for fixed modulus `M >= 1`. -/
theorem norm_rayHeckeLExt_poly_bound {M : ℕ} (hM : 1 ≤ M) :
    ∃ C_M > 0,
      (∀ (χ : RayChar M) (j k : ℤ) (s : ℂ),
        (χ.isNontrivial ∨ (j, k) ≠ (0, 0)) → (3 : ℝ) / 4 ≤ s.re → s.re ≤ 2 →
        ‖rayHeckeLExt χ j k s‖ ≤ C_M * (1 + (|j| : ℝ) + (|k| : ℝ)) * (1 + ‖s‖)) ∧
      (∀ (χ : RayChar M) (s : ℂ),
        ¬ χ.isNontrivial → (3 : ℝ) / 4 ≤ s.re → s.re ≤ 2 →
        ‖(s - 1) * rayHeckeLExt χ 0 0 s‖ ≤ C_M * (1 + ‖s‖) ^ 2) := by
  obtain ⟨C1, hC1_pos, hC1⟩ := norm_rayHeckeLRemainder_le_of_re_ge hM
  obtain ⟨Cz, hCz_pos, hCz⟩ := norm_sub_one_mul_riemannZeta_le
  have hres_pos : 0 < rayPrincipalResidue M := rayPrincipalResidue_pos hM
  set C_M : ℝ := C1 + rayPrincipalResidue M * Cz + 1
  refine ⟨C_M, by positivity, ?_, ?_⟩
  · intro χ j k s hnt hs_lo _
    unfold rayHeckeLExt
    rw [if_pos hnt, zero_add]
    exact (hC1 χ j k s hs_lo).trans (by
      have : 0 ≤ (1 + (|j| : ℝ) + (|k| : ℝ)) * (1 + ‖s‖) := by positivity
      have : C1 ≤ C_M := by unfold C_M; linarith [mul_pos hres_pos hCz_pos]
      nlinarith)
  · intro χ s htriv hs_lo hs_hi
    have hnot : ¬ (χ.isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by simp [htriv]
    unfold rayHeckeLExt
    rw [if_neg hnot, mul_add]
    have h1 : ‖(s - 1) * ((rayPrincipalResidue M : ℂ) * riemannZeta s)‖ ≤
        rayPrincipalResidue M * Cz * (1 + ‖s‖) ^ 2 := by
      have hrew : (s - 1) * ((rayPrincipalResidue M : ℂ) * riemannZeta s) =
          (rayPrincipalResidue M : ℂ) * ((s - 1) * riemannZeta s) := by ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg hres_pos.le]
      have := hCz s hs_lo hs_hi
      nlinarith
    have h2 : ‖(s - 1) * rayHeckeLRemainder χ 0 0 s‖ ≤ C1 * (1 + ‖s‖) ^ 2 := by
      rw [norm_mul]
      have hs1 : ‖s - 1‖ ≤ 1 + ‖s‖ := by
        calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le s 1
          _ = 1 + ‖s‖ := by rw [norm_one, add_comm]
      have hr := hC1 χ 0 0 s hs_lo
      simp only [abs_zero, Int.cast_zero, add_zero, mul_one] at hr
      nlinarith [norm_nonneg (s - 1), norm_nonneg (rayHeckeLRemainder χ 0 0 s)]
    calc ‖(s - 1) * ((rayPrincipalResidue M : ℂ) * riemannZeta s) +
            (s - 1) * rayHeckeLRemainder χ 0 0 s‖
        ≤ ‖(s - 1) * ((rayPrincipalResidue M : ℂ) * riemannZeta s)‖ +
          ‖(s - 1) * rayHeckeLRemainder χ 0 0 s‖ := norm_add_le _ _
      _ ≤ (rayPrincipalResidue M * Cz + C1) * (1 + ‖s‖) ^ 2 := by linarith
      _ ≤ C_M * (1 + ‖s‖) ^ 2 := by
          have : 0 ≤ (1 + ‖s‖) ^ 2 := sq_nonneg _
          have : rayPrincipalResidue M * Cz + C1 ≤ C_M := by unfold C_M; linarith
          nlinarith

/-! ## Section 2: Lower Bound on `‖rayHeckeL χ j k (σ + it)‖` for `1 < σ ≤ 2` -/

/-- For `1 < σ ≤ 2` and any `(χ, j, k, t)`, `‖rayHeckeL χ j k (σ + it)‖⁻¹ ≤ C₀ / (σ - 1)`
    with an absolute constant `C₀` independent of `M, χ, j, k, t`. -/
lemma norm_inv_rayHeckeL_le :
    ∃ C₀ > 0, ∀ (M : ℕ) (χ : RayChar M) (j k : ℤ) (σ t : ℝ),
      1 < σ → σ ≤ 2 →
      ‖(rayHeckeL χ j k ((σ : ℂ) + (t : ℂ) * I))⁻¹‖ ≤ C₀ / (σ - 1) := by
  obtain ⟨C1, hC1_pos, _, hC1_triv⟩ := norm_rayHeckeLExt_poly_bound (M := 1) le_rfl
  refine ⟨9 * C1, by positivity, fun M χ j k σ t hσ1 hσ2 => ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  have hs_gt1 : 1 < s.re := by rw [hs_re]; exact hσ1
  have hσ_gt1 : 1 < ((σ : ℂ)).re := by simpa using hσ1
  rw [← exp_rayLogL_eq_rayHeckeL χ j k hs_gt1, ← Complex.exp_neg, Complex.norm_exp]
  have htriv1_val : ∀ π : CubicInt, π ≠ 0 → rayGrossenchar (RayChar.trivial 1) 0 0 π = 1 := by
    intro π hπ0
    have hcop : Nat.Coprime π.norm.natAbs 1 := Nat.coprime_one_right _
    have h1 : (RayChar.trivial 1).val π = 1 := by unfold RayChar.trivial; simp [hcop]
    have hfu : (RayChar.trivial 1).val CubicInt.fundUnit = 1 := by
      unfold RayChar.trivial; simp [Nat.coprime_one_right]
    have hneg : (RayChar.trivial 1).val (-1) = 1 := by
      unfold RayChar.trivial; simp [Nat.coprime_one_right]
    have hth : thetaOf (RayChar.trivial 1) = 0 := by
      unfold thetaOf; rw [hfu, Complex.arg_one]; simp
    have hdel : deltaOf (RayChar.trivial 1) = false := by
      unfold deltaOf; simp [hneg]; norm_num
    unfold rayGrossenchar
    rw [h1, one_mul, hth, hdel, Int.cast_zero, add_zero]
    unfold grossencharReal
    simp [hπ0]
  have hsum_triv_c : Summable (fun n : ℕ =>
      if 2 ≤ n then ∑ π ∈ primeIdealNormFinset n, rayLogTerm (RayChar.trivial 1) 0 0 (σ : ℂ) π else 0) := by
    have hdom : Summable (fun n : ℕ => 2 * ((idealNormCount n : ℝ) * (n : ℝ) ^ (-σ))) :=
      (summable_idealNormCount_rpow hσ1).mul_left 2
    refine hdom.of_norm_bounded fun n => ?_
    by_cases hn2 : 2 ≤ n
    · simp only [hn2, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hr_half : (n : ℝ) ^ (-σ) ≤ 1 / 2 := by
        calc (n : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hn2) (by linarith)
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      have hle : ∀ π ∈ primeIdealNormFinset n,
          ‖rayLogTerm (RayChar.trivial 1) 0 0 (σ : ℂ) π‖ ≤ 2 * (n : ℝ) ^ (-σ) := by
        intro π hπ
        have hnorm : π.norm.natAbs = n := (mem_primeIdealNormFinset_iff.mp hπ).2
        have hπ0 : π ≠ 0 := by intro h0; subst h0; simp at hnorm; omega
        set z : ℂ := rayGrossenchar (RayChar.trivial 1) 0 0 π * (n : ℂ) ^ (-(σ : ℂ))
        have hz_norm : ‖z‖ ≤ (n : ℝ) ^ (-σ) := by
          dsimp only [z]
          rw [htriv1_val π hπ0, one_mul, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re, Complex.ofReal_re]
        have hz_lt1 : ‖z‖ < 1 := by linarith
        have hlog_eq : rayLogTerm (RayChar.trivial 1) 0 0 (σ : ℂ) π =
            ∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := by
          unfold rayLogTerm; rw [hnorm]
        rw [hlog_eq]
        have hgeom : Summable (fun m : ℕ => ‖z‖ * ‖z‖ ^ m) :=
          (summable_geometric_of_lt_one (norm_nonneg _) hz_lt1).mul_left ‖z‖
        have hsn : Summable (fun m : ℕ => ‖z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖) := by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
          rw [norm_div, Complex.norm_pow, pow_succ', Complex.norm_natCast]
          exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m)
        have h1 : ‖∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖ ≤ ∑' m : ℕ, ‖z‖ * ‖z‖ ^ m :=
          (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun m => by
            rw [norm_div, Complex.norm_pow, pow_succ', Complex.norm_natCast]
            exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m)) hgeom)
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hz_lt1] at h1
        have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
        calc ‖∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖
            ≤ ‖z‖ * (1 - ‖z‖)⁻¹ := h1
          _ ≤ ‖z‖ * 2 := mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
          _ ≤ (n : ℝ) ^ (-σ) * 2 := mul_le_mul_of_nonneg_right hz_norm (by norm_num)
          _ = 2 * (n : ℝ) ^ (-σ) := by ring
      calc ‖∑ π ∈ primeIdealNormFinset n, rayLogTerm (RayChar.trivial 1) 0 0 (σ : ℂ) π‖
          ≤ ∑ π ∈ primeIdealNormFinset n, ‖rayLogTerm (RayChar.trivial 1) 0 0 (σ : ℂ) π‖ := norm_sum_le _ _
        _ ≤ ∑ _π ∈ primeIdealNormFinset n, (2 * (n : ℝ) ^ (-σ)) := Finset.sum_le_sum hle
        _ = (primeIdealNormCount n : ℝ) * (2 * (n : ℝ) ^ (-σ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
        _ ≤ (idealNormCount n : ℝ) * (2 * (n : ℝ) ^ (-σ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast primeIdealNormCount_le_idealNormCount n) (by positivity)
        _ = 2 * ((idealNormCount n : ℝ) * (n : ℝ) ^ (-σ)) := by ring
    · simp only [hn2, ↓reduceIte, norm_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hterm_le : ∀ n : ℕ,
      ‖if 2 ≤ n then ∑ π ∈ primeIdealNormFinset n, rayLogTerm χ j k s π else 0‖ ≤
      (if 2 ≤ n then ∑ π ∈ primeIdealNormFinset n, rayLogTerm (RayChar.trivial 1) 0 0 (σ : ℂ) π else 0).re := by
    intro n
    by_cases hn2 : 2 ≤ n
    · simp only [hn2, ↓reduceIte, Complex.re_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π hπ => ?_)
      have hnorm : π.norm.natAbs = n := (mem_primeIdealNormFinset_iff.mp hπ).2
      have hπ0 : π ≠ 0 := by intro h0; subst h0; simp at hnorm; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      set z : ℂ := rayGrossenchar χ j k π * (n : ℂ) ^ (-s)
      set r : ℝ := (n : ℝ) ^ (-σ)
      have hr_nn : 0 ≤ r := Real.rpow_nonneg hn_pos.le (-σ)
      have hr_lt : r < 1 := by
        dsimp only [r]
        rw [Real.rpow_neg hn_pos.le]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast (show 1 < n by omega)) (by linarith))
      have hz_le : ‖z‖ ≤ r := by
        dsimp only [z, r]
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.neg_re, hs_re]
        exact mul_le_of_le_one_left hr_nn (norm_rayGrossenchar_le_one χ j k π)
      have htriv_eq : rayLogTerm (RayChar.trivial 1) 0 0 (σ : ℂ) π =
          ∑' m : ℕ, ((r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        unfold rayLogTerm
        rw [hnorm, htriv1_val π hπ0]
        congr 1; ext m
        rw [one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow hn_pos.le]
        push_cast; rfl
      have hsum_r : Summable (fun m : ℕ => r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
        have hgeom : Summable (fun m : ℕ => r * r ^ m) :=
          (summable_geometric_of_lt_one hr_nn hr_lt).mul_left r
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hgeom
        rw [pow_succ']
        exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m)
      have hre_triv : (rayLogTerm (RayChar.trivial 1) 0 0 (σ : ℂ) π).re =
          ∑' m : ℕ, r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
        rw [htriv_eq, Complex.re_tsum (Complex.summable_ofReal.mpr hsum_r)]
        simp only [Complex.ofReal_re]
      rw [hre_triv]
      have hlog_eq : rayLogTerm χ j k s π = ∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := by
        unfold rayLogTerm; rw [hnorm]
      rw [hlog_eq]
      have hterm_m : ∀ m : ℕ, ‖z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖ ≤ r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
        intro m
        rw [norm_div, Complex.norm_pow, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz_le _) (by positivity)
      have hsn : Summable (fun m : ℕ => ‖z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_m hsum_r
      exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hterm_m hsum_r)
    · simp only [hn2, ↓reduceIte, norm_zero, Complex.zero_re, le_rfl]
  have hsum_rhs : Summable (fun n : ℕ =>
      (if 2 ≤ n then ∑ π ∈ primeIdealNormFinset n, rayLogTerm (RayChar.trivial 1) 0 0 (σ : ℂ) π else 0).re) :=
    Complex.reCLM.summable hsum_triv_c
  have hre_tsum : (rayLogL (RayChar.trivial 1) 0 0 (σ : ℂ)).re =
      ∑' n : ℕ, (if 2 ≤ n then ∑ π ∈ primeIdealNormFinset n, rayLogTerm (RayChar.trivial 1) 0 0 (σ : ℂ) π else 0).re :=
    Complex.reCLM.map_tsum hsum_triv_c
  have hlog_re : -(rayLogL χ j k s).re ≤ (rayLogL (RayChar.trivial 1) 0 0 (σ : ℂ)).re := by
    have h1 : -(rayLogL χ j k s).re ≤ ‖rayLogL χ j k s‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    refine h1.trans ?_
    rw [hre_tsum]
    unfold rayLogL
    have hsum_norm : Summable (fun n : ℕ =>
        ‖if 2 ≤ n then ∑ π ∈ primeIdealNormFinset n, rayLogTerm χ j k s π else 0‖) :=
      hsum_rhs.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
    exact (norm_tsum_le_tsum_norm hsum_norm).trans
      (Summable.tsum_le_tsum hterm_le hsum_norm hsum_rhs)
  have hexp_le : Real.exp (-(rayLogL χ j k s).re) ≤
      ‖rayHeckeL (RayChar.trivial 1) 0 0 (σ : ℂ)‖ := by
    rw [← exp_rayLogL_eq_rayHeckeL (RayChar.trivial 1) 0 0 hσ_gt1, Complex.norm_exp]
    exact Real.exp_le_exp.mpr hlog_re
  refine hexp_le.trans ?_
  rw [← rayHeckeLExt_eq_of_re_gt_one (M := 1) le_rfl (RayChar.trivial 1) 0 0 hσ_gt1]
  have htriv_not : ¬ (RayChar.trivial 1).isNontrivial := by
    rintro ⟨r, hr, hne⟩
    exact hne (by unfold RayChar.trivial; simp [(Finset.mem_filter.mp hr).2])
  have hmul := hC1_triv (RayChar.trivial 1) (σ : ℂ) htriv_not (by simp; linarith) (by simp; exact hσ2)
  rw [norm_mul] at hmul
  have hσ1_norm : ‖((σ : ℂ) - 1)‖ = σ - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hσ_norm : ‖(σ : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hσ2
  rw [hσ1_norm] at hmul
  rw [le_div_iff₀ (by linarith : 0 < σ - 1), mul_comm]
  calc (σ - 1) * ‖rayHeckeLExt (RayChar.trivial 1) 0 0 (σ : ℂ)‖
      ≤ C1 * (1 + ‖(σ : ℂ)‖) ^ 2 := hmul
    _ ≤ C1 * (1 + 2) ^ 2 := by gcongr
    _ = 9 * C1 := by ring

/-! ## Section 3: Borel-Caratheodory & Landau Log-Derivative Inequalities -/

/-- **Borel-Caratheodory Derivative Bound at the Center** (Schwarz Lemma proof). -/
lemma borel_caratheodory_deriv_center {g : ℂ → ℂ} {z₀ : ℂ} {R A : ℝ}
    (hR : 0 < R) (hA : 0 < A)
    (hg : DifferentiableOn ℂ g (Metric.ball z₀ R))
    (hg0 : g z₀ = 0)
    (hre : ∀ z ∈ Metric.ball z₀ R, (g z).re ≤ A) :
    ‖deriv g z₀‖ ≤ 2 * A / R := by
  let φ : ℂ → ℂ := fun z => g z / ((2 * A : ℂ) - g z)
  have hden_ne : ∀ z ∈ Metric.ball z₀ R, (2 * A : ℂ) - g z ≠ 0 := by
    intro z hz h0
    have heq : g z = (2 * A : ℂ) := (sub_eq_zero.mp h0).symm
    have h1 := hre z hz
    rw [heq] at h1; simp at h1; linarith
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball z₀ R) :=
    hg.div ((differentiableOn_const _).sub hg) hden_ne
  have hφ0 : φ z₀ = 0 := by simp [φ, hg0]
  have hφ_maps : Set.MapsTo φ (Metric.ball z₀ R) (Metric.closedBall (φ z₀) 1) := by
    intro z hz
    rw [hφ0, Metric.mem_closedBall, dist_zero_right]
    dsimp only [φ]
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hden_ne z hz))]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero,
      Complex.mul_im, zero_mul, add_zero, zero_sub, neg_mul, neg_neg]
    have h1 := hre z hz
    nlinarith
  have hsch := Complex.norm_deriv_le_div_of_mapsTo_ball hφ_diff hφ_maps hR
  have hderiv_φ : deriv φ z₀ = deriv g z₀ / (2 * A : ℂ) := by
    have hg_at : DifferentiableAt ℂ g z₀ :=
      hg.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
    have hden_at : DifferentiableAt ℂ (fun z => (2 * A : ℂ) - g z) z₀ :=
      (differentiableAt_const _).sub hg_at
    have hd := (hg_at.hasDerivAt.div hden_at.hasDerivAt (hden_ne z₀ (Metric.mem_ball_self hR))).deriv
    rw [hg0, sub_zero, zero_mul, sub_zero] at hd
    have h2A : (2 * A : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (2 * A : ℝ) ≠ 0)
    calc deriv φ z₀ = deriv g z₀ * (2 * A : ℂ) / ((2 * A : ℂ) ^ 2) := hd
      _ = deriv g z₀ / (2 * A : ℂ) := by field_simp [h2A]
  rw [hderiv_φ, norm_div] at hsch
  have hnorm2A : ‖(2 * A : ℂ)‖ = 2 * A := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [hnorm2A, div_le_iff₀ (by linarith : 0 < 2 * A)] at hsch
  linarith [show (1 : ℝ) / R * (2 * A) = 2 * A / R by ring]

/-- **Borel-Caratheodory Pointwise Bound** on `closedBall z₀ r` (`r < R`). -/
lemma borel_caratheodory_norm_le {g : ℂ → ℂ} {z₀ z : ℂ} {R r A : ℝ}
    (hR : 0 < R) (hr : 0 ≤ r) (hrR : r < R) (hA : 0 < A)
    (hg : DifferentiableOn ℂ g (Metric.ball z₀ R))
    (hg0 : g z₀ = 0)
    (hre : ∀ w ∈ Metric.ball z₀ R, (g w).re ≤ A)
    (hz : z ∈ Metric.closedBall z₀ r) :
    ‖g z‖ ≤ 2 * A * r / (R - r) := by
  let φ : ℂ → ℂ := fun w => g w / ((2 * A : ℂ) - g w)
  have hden_ne : ∀ w ∈ Metric.ball z₀ R, (2 * A : ℂ) - g w ≠ 0 := by
    intro w hw h0
    have heq : g w = (2 * A : ℂ) := (sub_eq_zero.mp h0).symm
    have h1 := hre w hw
    rw [heq] at h1; simp at h1; linarith
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball z₀ R) :=
    hg.div ((differentiableOn_const _).sub hg) hden_ne
  have hφ0 : φ z₀ = 0 := by simp [φ, hg0]
  have hφ_maps : Set.MapsTo φ (Metric.ball z₀ R) (Metric.closedBall (φ z₀) 1) := by
    intro w hw
    rw [hφ0, Metric.mem_closedBall, dist_zero_right]
    dsimp only [φ]
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hden_ne w hw))]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero,
      Complex.mul_im, zero_mul, add_zero, zero_sub, neg_mul, neg_neg]
    have h1 := hre w hw
    nlinarith
  have hz_ball : z ∈ Metric.ball z₀ R := Metric.closedBall_subset_ball hrR hz
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hφ_diff hφ_maps hz_ball
  rw [hφ0, dist_zero_right] at hsch
  have hdist_le : dist z z₀ ≤ r := Metric.mem_closedBall.mp hz
  have hφz_le : ‖φ z‖ ≤ r / R := by
    calc ‖φ z‖ ≤ 1 / R * dist z z₀ := hsch
      _ ≤ 1 / R * r := mul_le_mul_of_nonneg_left hdist_le (by positivity)
      _ = r / R := by ring
  have hden_pos : 0 < 1 - r / R := by rw [sub_pos, div_lt_one hR]; exact hrR
  have hg_eq : g z = (2 * A : ℂ) * φ z / (1 + φ z) := by
    have hne : (2 * A : ℂ) - g z ≠ 0 := hden_ne z hz_ball
    have h1p : (1 : ℂ) + φ z ≠ 0 := by
      intro h0
      have hφ1 : φ z = -1 := eq_neg_of_add_eq_zero_right h0
      have : ‖φ z‖ = 1 := by rw [hφ1, norm_neg, norm_one]
      have : r / R < 1 := (div_lt_one hR).mpr hrR
      linarith
    have hA_ne : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    dsimp only [φ]; field_simp [hne, h1p, hA_ne]; ring
  rw [hg_eq, norm_div, norm_mul]
  have hnorm2A : ‖(2 * A : ℂ)‖ = 2 * A := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [hnorm2A]
  have h1p_ge : 1 - r / R ≤ ‖(1 : ℂ) + φ z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-φ z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  calc 2 * A * ‖φ z‖ / ‖(1 : ℂ) + φ z‖
      ≤ 2 * A * (r / R) / (1 - r / R) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hφz_le (by positivity))
          hden_pos h1p_ge
    _ = 2 * A * r / (R - r) := by field_simp [hR.ne', (by linarith : R - r ≠ 0)]

/-- **Holomorphic Logarithm on a Ball**: if `h` is differentiable and zero-free on `closedBall c R`
    (`0 < R`), then there exists `g` differentiable on `ball c R` with `g c = 0`,
    `∀ z ∈ ball c R, deriv g z = deriv h z / h z`, and `∀ z ∈ ball c R, exp (g z) = h z / h c`. -/
lemma exists_holomorphic_log_on_ball {h : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R)
    (hh_diff : DifferentiableOn ℂ h (Metric.closedBall c R))
    (hh_ne : ∀ z ∈ Metric.closedBall c R, h z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball c R) ∧ g c = 0 ∧
      (∀ z ∈ Metric.ball c R, deriv g z = deriv h z / h z) ∧
      (∀ z ∈ Metric.ball c R, Complex.exp (g z) = h z / h c) := by
  let q : ℂ → ℂ := fun z => deriv h z / h z
  have hq_diff : DifferentiableOn ℂ q (Metric.ball c R) := by
    have hh_ball : DifferentiableOn ℂ h (Metric.ball c R) :=
      hh_diff.mono Metric.ball_subset_closedBall
    have hdh : DifferentiableOn ℂ (deriv h) (Metric.ball c R) :=
      hh_ball.deriv Metric.isOpen_ball
    exact hdh.div hh_ball (fun z hz => hh_ne z (Metric.ball_subset_closedBall hz))
  let a : ℕ → ℂ := fun n => iteratedDeriv n q c / (Nat.factorial n : ℂ)
  have hhasSum_q : ∀ z ∈ Metric.ball c R,
      HasSum (fun n : ℕ => a n * (z - c) ^ n) (q z) := by
    intro z hz
    have hdz : ‖z - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    set r : ℝ := (‖z - c‖ + R) / 2
    have hr_pos : 0 < r := by unfold r; linarith [norm_nonneg (z - c)]
    have hr_lt : r < R := by unfold r; linarith
    have hdz_lt : ‖z - c‖ < r := by unfold r; linarith
    have hq_cl : DifferentiableOn ℂ q (Metric.closedBall c r) :=
      hq_diff.mono (Metric.closedBall_subset_ball hr_lt)
    let rNN : NNReal := ⟨r, hr_pos.le⟩
    have hfps := hq_cl.hasFPowerSeriesOnBall (R := rNN) (by exact_mod_cast hr_pos)
    have hmem : z - c ∈ Metric.eball (0 : ℂ) (rNN : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm, ENNReal.coe_nnreal_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hdz_lt
    have hsum := hfps.hasSum hmem
    have hcoeff : ∀ n : ℕ, cauchyPowerSeries q c rNN n (fun _ => z - c) = a n * (z - c) ^ n := by
      intro n
      have h1 : (Nat.factorial n : ℂ) * cauchyPowerSeries q c rNN n (fun _ => 1) =
          iteratedDeriv n q c := by
        have hf := hfps.factorial_smul (1 : ℂ) n
        rw [nsmul_eq_mul] at hf
        rw [hf, ← iteratedDeriv_eq_iteratedFDeriv]
      have hhom : cauchyPowerSeries q c rNN n (fun _ => z - c) =
          (z - c) ^ n * cauchyPowerSeries q c rNN n (fun _ => 1) := by
        have := (cauchyPowerSeries q c rNN n).map_smul_univ (fun _ => z - c) (fun _ => (1 : ℂ))
        simpa [Finset.prod_const, Finset.card_fin, smul_eq_mul] using this
      rw [hhom]
      have hfac_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have heq : cauchyPowerSeries q c rNN n (fun _ => 1) = a n := by
        dsimp only [a]
        rw [← h1, mul_div_cancel_left₀ _ hfac_ne]
      rw [heq, mul_comm]
    simpa [hcoeff, add_sub_cancel] using hsum
  let g : ℂ → ℂ := fun z => ∑' n : ℕ, a n / ((n + 1 : ℕ) : ℂ) * (z - c) ^ (n + 1)
  have hg_hasDeriv : ∀ z ∈ Metric.ball c R, HasDerivAt g (q z) z := by
    intro z hz
    have hdz : ‖z - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    set r : ℝ := (‖z - c‖ + R) / 2
    have hr_pos : 0 < r := by unfold r; linarith [norm_nonneg (z - c)]
    have hr_lt : r < R := by unfold r; linarith
    have hdz_lt : ‖z - c‖ < r := by unfold r; linarith
    set r' : ℝ := (r + R) / 2
    have hr'_pos : 0 < r' := by unfold r'; linarith
    have hr'_lt : r' < R := by unfold r'; linarith
    have hr_lt_r' : r < r' := by unfold r'; linarith
    have hmem_r' : c + (r' : ℂ) ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hr'_pos.le]
      exact hr'_lt
    have hsum_r' := (hhasSum_q (c + (r' : ℂ)) hmem_r').summable
    have hbdd : ∃ C > 0, ∀ n : ℕ, ‖a n‖ * r' ^ n ≤ C := by
      have h0 := hsum_r'.tendsto_cofinite_zero.norm
      rw [norm_zero] at h0
      have h1 : ∀ᶠ n in cofinite, ‖a n * ((c + (r' : ℂ)) - c) ^ n‖ ≤ 1 := by
        have hmem_nhds : {x : ℝ | x ≤ 1} ∈ 𝓝 (0 : ℝ) :=
          Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one) fun x hx => by
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
            exact (le_abs_self x).trans hx
        exact h0.eventually hmem_nhds
      have hfin : ({n : ℕ | ¬ ‖a n * ((c + (r' : ℂ)) - c) ^ n‖ ≤ 1}).Finite :=
        Filter.eventually_cofinite.mp h1
      set C : ℝ := (∑ n ∈ hfin.toFinset, ‖a n‖ * r' ^ n) + 1
      refine ⟨C, by positivity, fun n => ?_⟩
      by_cases hn : n ∈ hfin.toFinset
      · have hle := Finset.single_le_sum (f := fun m => ‖a m‖ * r' ^ m) (fun _ _ => by positivity) hn
        unfold C; linarith
      · have hle : ‖a n * ((c + (r' : ℂ)) - c) ^ n‖ ≤ 1 := by
          by_contra hgt; exact hn (hfin.mem_toFinset.mpr hgt)
        rw [add_sub_cancel_left, norm_mul, Complex.norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr'_pos.le] at hle
        unfold C
        have : 0 ≤ ∑ m ∈ hfin.toFinset, ‖a m‖ * r' ^ m := Finset.sum_nonneg fun _ _ => by positivity
        linarith
    obtain ⟨C, hC_pos, hC⟩ := hbdd
    have hratio : r / r' < 1 := (div_lt_one hr'_pos).mpr hr_lt_r'
    have hsum_M : Summable (fun n : ℕ => C * (r / r') ^ n) :=
      (summable_geometric_of_lt_one (by positivity) hratio).mul_left C
    have hterm_diff : ∀ n : ℕ, ∀ w ∈ Metric.ball c r,
        HasDerivAt (fun x : ℂ => a n / ((n + 1 : ℕ) : ℂ) * (x - c) ^ (n + 1))
          (a n * (w - c) ^ n) w := by
      intro n w _
      have h1 : HasDerivAt (fun x : ℂ => (x - c) ^ (n + 1))
          (((n + 1 : ℕ) : ℂ) * (w - c) ^ n * 1) w :=
        ((hasDerivAt_id w).sub_const c).pow (n + 1)
      have h2 : HasDerivAt (fun x : ℂ => a n / ((n + 1 : ℕ) : ℂ) * (x - c) ^ (n + 1))
          (a n / ((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) * (w - c) ^ n * 1)) w :=
        h1.const_mul (a n / ((n + 1 : ℕ) : ℂ))
      have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hsimp : a n / ((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) * (w - c) ^ n * 1) =
          a n * (w - c) ^ n := by
        field_simp [hne]
      rwa [hsimp] at h2
    have hbound : ∀ n : ℕ, ∀ w ∈ Metric.ball c r,
        ‖a n * (w - c) ^ n‖ ≤ C * (r / r') ^ n := by
      intro n w hw
      have hdw : ‖w - c‖ ≤ r := by simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hw).le
      rw [norm_mul, Complex.norm_pow]
      calc ‖a n‖ * ‖w - c‖ ^ n
          ≤ ‖a n‖ * r ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdw n) (norm_nonneg _)
        _ = (‖a n‖ * r' ^ n) * (r / r') ^ n := by
            have hr_eq : r = r' * (r / r') := (mul_div_cancel₀ r hr'_pos.ne').symm
            conv_lhs => rw [hr_eq]
            rw [mul_pow]; ring
        _ ≤ C * (r / r') ^ n := mul_le_mul_of_nonneg_right (hC n) (by positivity)
    have hsum_g0 : Summable (fun n : ℕ => a n / ((n + 1 : ℕ) : ℂ) * (c - c) ^ (n + 1)) := by
      simp [summable_zero]
    have hderiv_ball := hasDerivAt_tsum_of_isPreconnected
      (g := fun n x => a n / ((n + 1 : ℕ) : ℂ) * (x - c) ^ (n + 1))
      (g' := fun n x => a n * (x - c) ^ n) (u := fun n => C * (r / r') ^ n)
      hsum_M Metric.isOpen_ball (convex_ball c r).isPreconnected
      (fun n w hw => hterm_diff n w hw)
      (fun n w hw => hbound n w hw)
      (Metric.mem_ball_self hr_pos) hsum_g0
      (by simpa [Metric.mem_ball, dist_eq_norm] using hdz_lt)
    rw [(hhasSum_q z hz).tsum_eq] at hderiv_ball
    exact hderiv_ball
  refine ⟨g, fun z hz => (hg_hasDeriv z hz).differentiableAt.differentiableWithinAt, ?_,
    fun z hz => (hg_hasDeriv z hz).deriv, ?_⟩
  · simp [g]
  · intro z hz
    let F : ℂ → ℂ := fun w => h w * Complex.exp (-g w)
    have hF_deriv : ∀ w ∈ Metric.ball c R, HasDerivAt F 0 w := by
      intro w hw
      have hh_at : DifferentiableAt ℂ h w :=
        (hh_diff.mono Metric.ball_subset_closedBall).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
      have hg_at := hg_hasDeriv w hw
      have hneg_at : HasDerivAt (fun x => -g x) (-(q w)) w := hg_at.neg
      have hexp_at : HasDerivAt (fun x => Complex.exp (-g x))
          (Complex.exp (-g w) * (-(q w))) w :=
        hneg_at.cexp
      have hmul : HasDerivAt F (deriv h w * Complex.exp (-g w) + h w * (Complex.exp (-g w) * -q w)) w :=
        hh_at.hasDerivAt.mul hexp_at
      have hne : h w ≠ 0 := hh_ne w (Metric.ball_subset_closedBall hw)
      have h0 : deriv h w * Complex.exp (-g w) + h w * (Complex.exp (-g w) * -q w) = 0 := by
        dsimp only [q]
        field_simp [hne]
        ring
      rwa [h0] at hmul
    have hF_eq : F z = F c :=
      (convex_ball c R).is_const_of_fderivWithin_eq_zero
        (fun w hw => (hF_deriv w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hw)
            (hF_deriv w hw).differentiableAt]
          have h1 := (hF_deriv w hw).hasFDerivAt.fderiv
          rw [h1]
          ext v; simp)
        hz (Metric.mem_ball_self hR)
    have hFc : F c = h c := by simp [F, g]
    have hFz : h z * Complex.exp (-g z) = h c := by rw [← hFc]; exact hF_eq
    have hhc : h c ≠ 0 := hh_ne c (Metric.mem_closedBall_self hR.le)
    rw [Complex.exp_neg] at hFz
    have hexp_ne : Complex.exp (g z) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hhc, hexp_ne] at hFz ⊢
    linear_combination -hFz

/-- **Zero-Free Log-Derivative Bound on a Disk** (from Borel-Caratheodory + Holomorphic Log). -/
lemma norm_logDeriv_le_of_zero_free {h : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 < M)
    (hh_diff : DifferentiableOn ℂ h (Metric.closedBall s₀ R))
    (hh_ne : ∀ z ∈ Metric.closedBall s₀ R, h z ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall s₀ R, ‖h z / h s₀‖ ≤ M) :
    ‖deriv h s₀ / h s₀‖ ≤ 2 * Real.log M / R ∧
    ∀ z ∈ Metric.closedBall s₀ (R / 2), ‖deriv h z / h z‖ ≤ 32 * Real.log M / R := by
  obtain ⟨g, hg_diff, hg0, hg_deriv, hg_exp⟩ := exists_holomorphic_log_on_ball hR hh_diff hh_ne
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM
  have hre_le : ∀ z ∈ Metric.ball s₀ R, (g z).re ≤ Real.log M := by
    intro z hz
    have h1 : Real.exp (g z).re = ‖h z / h s₀‖ := by
      rw [← Complex.norm_exp, hg_exp z hz]
    have h2 : Real.exp (g z).re ≤ Real.exp (Real.log M) := by
      rw [h1, Real.exp_log (by linarith)]
      exact hbound z (Metric.ball_subset_closedBall hz)
    exact Real.exp_le_exp.mp h2
  constructor
  · rw [← hg_deriv s₀ (Metric.mem_ball_self hR)]
    exact borel_caratheodory_deriv_center hR hlogM_pos hg_diff hg0 hre_le
  · intro z hz
    have hz_ball : z ∈ Metric.ball s₀ R := Metric.closedBall_subset_ball (by linarith) hz
    rw [← hg_deriv z hz_ball]
    have hsub : Metric.ball z (R / 4) ⊆ Metric.closedBall s₀ (3 * R / 4) := by
      intro w hw
      rw [Metric.mem_closedBall]
      have h1 : dist w z < R / 4 := Metric.mem_ball.mp hw
      have h2 : dist z s₀ ≤ R / 2 := Metric.mem_closedBall.mp hz
      linarith [dist_triangle w z s₀]
    have hg_ball : DifferentiableOn ℂ g (Metric.ball z (R / 4)) :=
      hg_diff.mono (hsub.trans (Metric.closedBall_subset_ball (by linarith)))
    have hmaps : Set.MapsTo g (Metric.ball z (R / 4)) (Metric.closedBall (g z) (8 * Real.log M)) := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hw_le := borel_caratheodory_norm_le hR (by positivity : 0 ≤ 3 * R / 4) (by linarith)
        hlogM_pos hg_diff hg0 hre_le (hsub hw)
      have hz_le := borel_caratheodory_norm_le hR (by positivity : 0 ≤ R / 2) (by linarith)
        hlogM_pos hg_diff hg0 hre_le hz
      have h1 : 2 * Real.log M * (3 * R / 4) / (R - 3 * R / 4) = 6 * Real.log M := by
        field_simp [hR.ne']; ring
      have h2 : 2 * Real.log M * (R / 2) / (R - R / 2) = 2 * Real.log M := by
        field_simp [hR.ne']; ring
      rw [h1] at hw_le
      rw [h2] at hz_le
      calc ‖g w - g z‖ ≤ ‖g w‖ + ‖g z‖ := norm_sub_le _ _
        _ ≤ 6 * Real.log M + 2 * Real.log M := add_le_add hw_le hz_le
        _ = 8 * Real.log M := by ring
    have hsch := Complex.norm_deriv_le_div_of_mapsTo_ball hg_ball hmaps (by positivity : 0 < R / 4)
    calc ‖deriv g z‖ ≤ 8 * Real.log M / (R / 4) := hsch
      _ = 32 * Real.log M / R := by field_simp [hR.ne']; ring

/-- **Single Blaschke Factor** on the disk `ball s₀ R` for a point `ρ ∈ ball s₀ R`. -/
def blaschkeFactor (s₀ ρ : ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))

lemma blaschkeFactor_den_ne_zero {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ ≤ R) :
    (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 := by
  intro h0
  have heq : (R : ℂ) ^ 2 = starRingEnd ℂ (ρ - s₀) * (z - s₀) := sub_eq_zero.mp h0
  have hnorm := congrArg norm heq
  rw [Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hnorm
  nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (z - s₀)]

lemma blaschkeFactor_differentiableOn {s₀ ρ : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) :
    DifferentiableOn ℂ (blaschkeFactor s₀ ρ R) (Metric.closedBall s₀ R) := by
  have hnum : DifferentiableOn ℂ (fun z : ℂ => (R : ℂ) * (z - ρ)) (Metric.closedBall s₀ R) :=
    (differentiableOn_const (R : ℂ)).mul (differentiableOn_id.sub (differentiableOn_const ρ))
  have hden : DifferentiableOn ℂ (fun z : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))
      (Metric.closedBall s₀ R) :=
    (differentiableOn_const ((R : ℂ) ^ 2)).sub
      ((differentiableOn_const (starRingEnd ℂ (ρ - s₀))).mul
        (differentiableOn_id.sub (differentiableOn_const s₀)))
  exact hnum.div hden fun z hz =>
    blaschkeFactor_den_ne_zero hR hρ (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)

lemma norm_blaschkeFactor_eq_one_on_sphere {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ = R) :
    ‖blaschkeFactor s₀ ρ R z‖ = 1 := by
  set u : ℂ := z - s₀
  set a : ℂ := ρ - s₀
  have hden_ne := blaschkeFactor_den_ne_zero hR hρ hz.le
  have hnum_eq : z - ρ = u - a := by unfold u a; ring
  unfold blaschkeFactor
  rw [hnum_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  rw [div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden_ne)]
  have hsq : (R * ‖u - a‖) ^ 2 = ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u‖ ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
    have hu2 : Complex.normSq u = R ^ 2 := by rw [← Complex.sq_norm, hz]
    have h1 : Complex.normSq (u - a) = Complex.normSq u + Complex.normSq a - 2 * (u * starRingEnd ℂ a).re := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]; ring
    have h2 : Complex.normSq ((R : ℂ) ^ 2 - starRingEnd ℂ a * u) =
        R ^ 4 + Complex.normSq a * Complex.normSq u - 2 * R ^ 2 * (u * starRingEnd ℂ a).re := by
      have hR2 : ((R : ℂ) ^ 2).re = R ^ 2 ∧ ((R : ℂ) ^ 2).im = 0 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨rfl, rfl⟩
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hR2.1, hR2.2, zero_sub,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [h1, h2, hu2]; ring
  have h1 : 0 ≤ R * ‖u - a‖ := by positivity
  have h2 : 0 ≤ ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u‖ := norm_nonneg _
  nlinarith [sq_nonneg (R * ‖u - a‖ - ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u‖)]

lemma norm_blaschkeFactor_at_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖blaschkeFactor s₀ ρ R s₀‖ = ‖ρ - s₀‖ / R := by
  unfold blaschkeFactor
  simp only [sub_self, mul_zero, sub_zero, norm_div, norm_mul, Complex.norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hR.le, norm_sub_rev s₀ ρ]
  field_simp [hR.ne']

lemma logDeriv_blaschkeFactor_center {s₀ ρ : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ_ne : ρ ≠ s₀) :
    deriv (blaschkeFactor s₀ ρ R) s₀ / blaschkeFactor s₀ ρ R s₀ =
      (s₀ - ρ)⁻¹ + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2 := by
  have hR_ne : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hsρ_ne : s₀ - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ_ne)
  have hnum : HasDerivAt (fun z => (R : ℂ) * (z - ρ)) (R : ℂ) s₀ := by
    simpa using ((hasDerivAt_id s₀).sub_const ρ).const_mul (R : ℂ)
  have hden : HasDerivAt (fun z => (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))
      (-starRingEnd ℂ (ρ - s₀)) s₀ := by
    have h1 : HasDerivAt (fun z : ℂ => starRingEnd ℂ (ρ - s₀) * (z - s₀)) (starRingEnd ℂ (ρ - s₀)) s₀ := by
      simpa using ((hasDerivAt_id s₀).sub_const s₀).const_mul (starRingEnd ℂ (ρ - s₀))
    have h2 : HasDerivAt (fun z : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))
        (0 - starRingEnd ℂ (ρ - s₀)) s₀ :=
      (hasDerivAt_const s₀ ((R : ℂ) ^ 2)).sub h1
    rwa [zero_sub] at h2
  have hden0 : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s₀ - s₀) ≠ 0 := by
    simp [pow_ne_zero 2 hR_ne]
  have hd_at : HasDerivAt (blaschkeFactor s₀ ρ R)
      (((R : ℂ) * ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s₀ - s₀)) -
        (R : ℂ) * (s₀ - ρ) * (-starRingEnd ℂ (ρ - s₀))) /
        ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s₀ - s₀)) ^ 2) s₀ :=
    hnum.div hden hden0
  have hd := hd_at.deriv
  have hval : blaschkeFactor s₀ ρ R s₀ = (R : ℂ) * (s₀ - ρ) / (R : ℂ) ^ 2 := by
    unfold blaschkeFactor; simp
  rw [hd, hval]
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hR_ne, hsρ_ne]
  ring

lemma re_logDeriv_blaschkeFactor_ge {s₀ ρ : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ ≤ R / 2) (hre : ρ.re < s₀.re) :
    (3 : ℝ) / 4 * ((s₀ - ρ)⁻¹).re ≤ ((s₀ - ρ)⁻¹ + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2).re := by
  have hne : s₀ - ρ ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hnsq_pos : 0 < Complex.normSq (s₀ - ρ) := Complex.normSq_pos.mpr hne
  have hnsq_le : Complex.normSq (s₀ - ρ) ≤ R ^ 2 / 4 := by
    rw [← Complex.sq_norm, norm_sub_rev]
    nlinarith [norm_nonneg (ρ - s₀)]
  have hinv_re : ((s₀ - ρ)⁻¹).re = (s₀.re - ρ.re) / Complex.normSq (s₀ - ρ) := by
    rw [Complex.inv_re, Complex.sub_re]
  have hconj_re : (starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2).re = -((s₀.re - ρ.re) / R ^ 2) := by
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.conj_re, Complex.sub_re]; ring
  rw [Complex.add_re, hinv_re, hconj_re]
  have hdiff_pos : 0 < s₀.re - ρ.re := by linarith
  have h1 : (1 : ℝ) / R ^ 2 ≤ (1 / 4) / Complex.normSq (s₀ - ρ) := by
    rw [div_le_div_iff₀ (by positivity) hnsq_pos]; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hdiff_pos.le
  linarith [show (s₀.re - ρ.re) * (1 / R ^ 2) = (s₀.re - ρ.re) / R ^ 2 by ring,
    show (s₀.re - ρ.re) * ((1 / 4) / Complex.normSq (s₀ - ρ)) =
      (1 / 4) * ((s₀.re - ρ.re) / Complex.normSq (s₀ - ρ)) by ring]

lemma re_logDeriv_blaschkeFactor_ge_quarter {s₀ ρ : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ ≤ R / 4) (hre : ρ.re < s₀.re) :
    (15 : ℝ) / 16 * ((s₀ - ρ)⁻¹).re ≤ ((s₀ - ρ)⁻¹ + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2).re := by
  have hne : s₀ - ρ ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hnsq_pos : 0 < Complex.normSq (s₀ - ρ) := Complex.normSq_pos.mpr hne
  have hnsq_le : Complex.normSq (s₀ - ρ) ≤ R ^ 2 / 16 := by
    rw [← Complex.sq_norm, norm_sub_rev]
    nlinarith [norm_nonneg (ρ - s₀)]
  have hinv_re : ((s₀ - ρ)⁻¹).re = (s₀.re - ρ.re) / Complex.normSq (s₀ - ρ) := by
    rw [Complex.inv_re, Complex.sub_re]
  have hconj_re : (starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2).re = -((s₀.re - ρ.re) / R ^ 2) := by
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.conj_re, Complex.sub_re]; ring
  rw [Complex.add_re, hinv_re, hconj_re]
  have hdiff_pos : 0 < s₀.re - ρ.re := by linarith
  have h1 : (1 : ℝ) / R ^ 2 ≤ (1 / 16) / Complex.normSq (s₀ - ρ) := by
    rw [div_le_div_iff₀ (by positivity) hnsq_pos]; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hdiff_pos.le
  linarith [show (s₀.re - ρ.re) * (1 / R ^ 2) = (s₀.re - ρ.re) / R ^ 2 by ring,
    show (s₀.re - ρ.re) * ((1 / 16) / Complex.normSq (s₀ - ρ)) =
      (1 / 16) * ((s₀.re - ρ.re) / Complex.normSq (s₀ - ρ)) by ring]

set_option maxHeartbeats 400000 in
/-- **Landau's Log-Derivative Inequality on a Disk** (with finite Blaschke factorization). -/
theorem landau_logDeriv_disk {f : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 < M)
    (hf_diff : DifferentiableOn ℂ f (Metric.closedBall s₀ R))
    (hf0 : f s₀ ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall s₀ R, ‖f z / f s₀‖ ≤ M)
    (hright : ∀ z ∈ Metric.closedBall s₀ (R / 2), s₀.re ≤ z.re → f z ≠ 0) :
    -(deriv f s₀ / f s₀).re ≤ 4 * Real.log M / R ∧
    (∀ ρ ∈ Metric.closedBall s₀ (R / 4), f ρ = 0 →
      -(deriv f s₀ / f s₀).re ≤ 4 * Real.log M / R - (15 : ℝ) / 16 * ((s₀ - ρ)⁻¹).re) := by
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball s₀ R) :=
    (hf_diff.mono Metric.ball_subset_closedBall).analyticOnNhd Metric.isOpen_ball
  have hf_not_ev0 : ∀ z ∈ Metric.closedBall s₀ (R / 2), ¬ ∀ᶠ w in 𝓝 z, f w = 0 := by
    intro z hz hev
    have hball_conn : IsPreconnected (Metric.ball s₀ R) := (convex_ball s₀ R).isPreconnected
    have hz_ball : z ∈ Metric.ball s₀ R := Metric.closedBall_subset_ball (by linarith) hz
    have hzero_all := hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hball_conn hz_ball hev
    exact hf0 (hzero_all (Metric.mem_ball_self hR))
  have hZ_fin : ({z : ℂ | z ∈ Metric.closedBall s₀ (R / 2) ∧ f z = 0}).Finite := by
    have hcomp : IsCompact (Metric.closedBall s₀ (R / 2)) := isCompact_closedBall s₀ (R / 2)
    by_contra hinf
    have hsub : {z : ℂ | z ∈ Metric.closedBall s₀ (R / 2) ∧ f z = 0} ⊆ Metric.closedBall s₀ (R / 2) :=
      fun _ hz => hz.1
    obtain ⟨z_acc, hz_acc_mem, hz_acc_pt⟩ :=
      (Set.not_finite.mp hinf).exists_accPt_of_subset_isCompact hcomp hsub
    have hz_ball : z_acc ∈ Metric.ball s₀ R := Metric.closedBall_subset_ball (by linarith) hz_acc_mem
    rcases (hf_an z_acc hz_ball).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exact hf_not_ev0 z_acc hz_acc_mem h0
    · rw [accPt_iff_nhds] at hz_acc_pt
      rw [eventually_nhdsWithin_iff] at hne
      obtain ⟨y, ⟨hyU, hyS⟩, hyne⟩ := hz_acc_pt {w | w ≠ z_acc → f w ≠ 0} hne
      exact hyU hyne hyS.2
  let Z : Finset ℂ := hZ_fin.toFinset
  have hZ_mem : ∀ z : ℂ, z ∈ Z ↔ z ∈ Metric.closedBall s₀ (R / 2) ∧ f z = 0 := by
    intro z; simp [Z]
  have hZ_norm_lt : ∀ ρ ∈ Z, ‖ρ - s₀‖ < R := by
    intro ρ hρ
    have hle : ‖ρ - s₀‖ ≤ R / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using ((hZ_mem ρ).mp hρ).1
    linarith
  have hZ_ne_s0 : ∀ ρ ∈ Z, ρ ≠ s₀ := by
    intro ρ hρ heq; rw [heq] at hρ; exact hf0 ((hZ_mem s₀).mp hρ).2
  have hZ_re_lt : ∀ ρ ∈ Z, ρ.re < s₀.re := by
    intro ρ hρ
    have h1 := (hZ_mem ρ).mp hρ
    by_contra hge
    exact hright ρ h1.1 (not_lt.mp hge) h1.2
  -- Local factorization `f(z) = (z - ρ)^(m ρ) * g_ρ(z)` near each `ρ ∈ Z` with `m ρ ≥ 1`, `g_ρ(ρ) ≠ 0`.
  have hfac_ex : ∀ ρ ∈ Z, ∃ (m : ℕ) (g : ℂ → ℂ),
      1 ≤ m ∧ AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧ ∀ᶠ z in 𝓝 ρ, f z = (z - ρ) ^ m * g z := by
    intro ρ hρ
    have hρ_cl := (hZ_mem ρ).mp hρ
    have hρ_ball : ρ ∈ Metric.ball s₀ R := Metric.closedBall_subset_ball (by linarith) hρ_cl.1
    obtain ⟨m, g, hg_an, hg0, hev⟩ :=
      ((hf_an ρ hρ_ball).exists_eventuallyEq_pow_smul_ne_zero_iff).mpr (hf_not_ev0 ρ hρ_cl.1)
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      have h0 := hev.self_of_nhds
      simp only [pow_zero, one_smul] at h0
      exact hg0 (h0.symm.trans hρ_cl.2)
    refine ⟨m, g, hm1, hg_an, hg0, hev.mono fun z hz => by simpa [smul_eq_mul] using hz⟩
  choose mf gf hmf_pos hgf_an hgf_ne hgf_ev using hfac_ex
  let m : ℂ → ℕ := fun ρ => if h : ρ ∈ Z then mf ρ h else 0
  let B : ℂ → ℂ := fun z => ∏ ρ ∈ Z, (blaschkeFactor s₀ ρ R z) ^ (m ρ)
  have hdiff_prod : ∀ (S : Finset ℂ), (∀ ρ ∈ S, ‖ρ - s₀‖ < R) →
      DifferentiableOn ℂ (fun z => ∏ ρ ∈ S, (blaschkeFactor s₀ ρ R z) ^ (m ρ)) (Metric.closedBall s₀ R) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simpa using differentiableOn_const (1 : ℂ)
    | insert a s ha ih =>
      have h1 : DifferentiableOn ℂ (fun z => (blaschkeFactor s₀ a R z) ^ (m a)) (Metric.closedBall s₀ R) :=
        (blaschkeFactor_differentiableOn hR (hS a (Finset.mem_insert_self a s))).pow (m a)
      have h2 := ih (fun ρ hρ => hS ρ (Finset.mem_insert_of_mem hρ))
      exact (h1.mul h2).congr (fun z _ => Finset.prod_insert ha)
  have hB_diff : DifferentiableOn ℂ B (Metric.closedBall s₀ R) :=
    hdiff_prod Z hZ_norm_lt
  have hB_ne_offZ : ∀ z ∈ Metric.closedBall s₀ R, z ∉ Z → B z ≠ 0 := by
    intro z hz hzZ
    refine Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero (m ρ) ?_
    unfold blaschkeFactor
    refine div_ne_zero (mul_ne_zero (by exact_mod_cast hR.ne') (sub_ne_zero.mpr (fun h => hzZ (h ▸ hρ)))) ?_
    exact blaschkeFactor_den_ne_zero hR (hZ_norm_lt ρ hρ)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
  -- Near each `ρ ∈ Z`, `f(z) / B(z)` agrees on `𝓝[≠] ρ` with an analytic nonzero function!
  have hquot_loc : ∀ ρ (hρ : ρ ∈ Z), ∃ q : ℂ → ℂ,
      AnalyticAt ℂ q ρ ∧ q ρ ≠ 0 ∧ ∀ᶠ z in 𝓝[≠] ρ, f z / B z = q z := by
    intro ρ hρ
    have hρ_ball : ρ ∈ Metric.ball s₀ R :=
      Metric.closedBall_subset_ball (by linarith) ((hZ_mem ρ).mp hρ).1
    let D_ρ : ℂ → ℂ := fun z =>
      ((R : ℂ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))) ^ (mf ρ hρ) *
      ∏ ρ' ∈ Z.erase ρ, (blaschkeFactor s₀ ρ' R z) ^ (m ρ')
    have hD_diff : DifferentiableOn ℂ D_ρ (Metric.closedBall s₀ R) := by
      have hden1 : DifferentiableOn ℂ (fun z : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))
          (Metric.closedBall s₀ R) :=
        (differentiableOn_const ((R : ℂ) ^ 2)).sub
          ((differentiableOn_const (starRingEnd ℂ (ρ - s₀))).mul
            (differentiableOn_id.sub (differentiableOn_const s₀)))
      have h1 : DifferentiableOn ℂ (fun z => (R : ℂ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)))
          (Metric.closedBall s₀ R) :=
        (differentiableOn_const (R : ℂ)).div hden1
          fun z hz => blaschkeFactor_den_ne_zero hR (hZ_norm_lt ρ hρ)
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
      have h2 := hdiff_prod (Z.erase ρ) (fun ρ' hρ' => hZ_norm_lt ρ' (Finset.mem_of_mem_erase hρ'))
      exact (h1.pow _).mul h2
    have hD_an : AnalyticAt ℂ D_ρ ρ :=
      (hD_diff.mono Metric.ball_subset_closedBall).analyticAt (Metric.isOpen_ball.mem_nhds hρ_ball)
    have hD_ne : D_ρ ρ ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (div_ne_zero (by exact_mod_cast hR.ne')
        (blaschkeFactor_den_ne_zero hR (hZ_norm_lt ρ hρ) (hZ_norm_lt ρ hρ).le))) ?_
      refine Finset.prod_ne_zero_iff.mpr fun ρ' hρ' => pow_ne_zero _ ?_
      have hne : ρ ≠ ρ' := (Finset.mem_erase.mp hρ').1.symm
      unfold blaschkeFactor
      exact div_ne_zero (mul_ne_zero (by exact_mod_cast hR.ne') (sub_ne_zero.mpr hne))
        (blaschkeFactor_den_ne_zero hR (hZ_norm_lt ρ' (Finset.mem_of_mem_erase hρ')) (hZ_norm_lt ρ hρ).le)
    refine ⟨fun z => gf ρ hρ z / D_ρ z, (hgf_an ρ hρ).div hD_an hD_ne,
      div_ne_zero (hgf_ne ρ hρ) hD_ne, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (hgf_ev ρ hρ), self_mem_nhdsWithin] with z hz_fac hz_ne
    have hB_eq : B z = (z - ρ) ^ (mf ρ hρ) * D_ρ z := by
      dsimp only [B, D_ρ]
      rw [← Finset.mul_prod_erase Z (fun ρ' => (blaschkeFactor s₀ ρ' R z) ^ (m ρ')) hρ]
      have hm_eq : m ρ = mf ρ hρ := dif_pos hρ
      rw [hm_eq]
      unfold blaschkeFactor
      rw [mul_div_right_comm, mul_pow]
      ring
    have hzρ_ne : (z - ρ) ^ (mf ρ hρ) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz_ne)
    rw [hz_fac, hB_eq, mul_div_mul_left _ _ hzρ_ne]
  choose qf hqf_an hqf_ne hqf_ev using hquot_loc
  -- Define `h` globally on `closedBall s₀ R` using `qf` on `Z` and `f / B` off `Z`.
  let h : ℂ → ℂ := fun z => if hz : z ∈ Z then qf z hz z else f z / B z
  have hh_eq_offZ : ∀ z, z ∉ Z → h z = f z / B z := fun z hz => dif_neg hz
  have hh_diff : DifferentiableOn ℂ h (Metric.closedBall s₀ R) := by
    intro z hz
    by_cases hzZ : z ∈ Z
    · -- On a punctured neighborhood of `z` (disjoint from `Z \ {z}`), `h` agrees with `qf z hz`!
      have hdisj : ({z} ∪ (Z.erase z : Set ℂ) : Set ℂ)ᶜ ∪ {z} ∈ 𝓝 z := by
        have hfin : ((Z.erase z : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 z :=
          (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds (by simp)
        filter_upwards [hfin] with w hw
        by_cases hweq : w = z
        · exact Or.inr hweq
        · left
          intro hmem
          rcases hmem with h1 | h2
          · exact hweq h1
          · exact hw h2
      have hnhds_q : ∀ᶠ w in 𝓝 z, h w = qf z hzZ w := by
        have h1 : ∀ᶠ w in 𝓝[≠] z, h w = qf z hzZ w := by
          filter_upwards [hqf_ev z hzZ, nhdsWithin_le_nhds ((Finset.finite_toSet (Z.erase z)).isClosed.isOpen_compl.mem_nhds (by simp)),
            self_mem_nhdsWithin] with w hw_q hw_er hw_ne
          have hw_notZ : w ∉ Z := fun hwZ => hw_er (Finset.mem_erase.mpr ⟨hw_ne, hwZ⟩)
          rw [hh_eq_offZ w hw_notZ, hw_q]
        rw [eventually_nhdsWithin_iff] at h1
        filter_upwards [h1] with w hw
        by_cases hweq : w = z
        · subst hweq; simp [h, hzZ]
        · exact hw hweq
      exact ((hqf_an z hzZ).differentiableAt.congr_of_eventuallyEq hnhds_q).differentiableWithinAt
    · have hnotZ_nhds : (Z : Set ℂ)ᶜ ∈ 𝓝 z :=
        (Finset.finite_toSet Z).isClosed.isOpen_compl.mem_nhds (by simpa using hzZ)
      have hev : h =ᶠ[𝓝[Metric.closedBall s₀ R] z] fun w => f w / B w := by
        filter_upwards [nhdsWithin_le_nhds hnotZ_nhds] with w hw
        exact hh_eq_offZ w (by simpa using hw)
      exact ((hf_diff z hz).div (hB_diff z hz) (hB_ne_offZ z hz hzZ)).congr_of_eventuallyEq hev
        (hh_eq_offZ z hzZ)
  have hh_ne_half : ∀ z ∈ Metric.closedBall s₀ (R / 2), h z ≠ 0 := by
    intro z hz
    by_cases hzZ : z ∈ Z
    · simp only [h, hzZ, ↓reduceDIte]; exact hqf_ne z hzZ
    · rw [hh_eq_offZ z hzZ]
      have hfz : f z ≠ 0 := fun h0 => hzZ ((hZ_mem z).mpr ⟨hz, h0⟩)
      exact div_ne_zero hfz (hB_ne_offZ z (Metric.closedBall_subset_closedBall (by linarith) hz) hzZ)
  -- Maximum Modulus Principle on `ball s₀ R`: `‖h z‖ ≤ M * ‖f s₀‖` on `closedBall s₀ R`.
  have hh_norm_le : ∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M * ‖f s₀‖ := by
    have hfront : ∀ z ∈ frontier (Metric.ball s₀ R), ‖h z‖ ≤ M * ‖f s₀‖ := by
      intro z hz
      rw [frontier_ball s₀ hR.ne'] at hz
      have hdist : ‖z - s₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have hz_cl : z ∈ Metric.closedBall s₀ R := by
        rw [Metric.mem_closedBall, dist_eq_norm, hdist]
      have hz_notZ : z ∉ Z := fun hZ => by linarith [hZ_norm_lt z hZ]
      rw [hh_eq_offZ z hz_notZ, norm_div]
      have hB1 : ‖B z‖ = 1 := by
        dsimp only [B]
        rw [norm_prod]
        refine Finset.prod_eq_one fun ρ hρ => ?_
        rw [Complex.norm_pow, norm_blaschkeFactor_eq_one_on_sphere hR (hZ_norm_lt ρ hρ) hdist, one_pow]
      rw [hB1, div_one]
      have hb := hbound z hz_cl
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hf0)] at hb
      exact hb
    have hdiff_cl : DiffContOnCl ℂ h (Metric.ball s₀ R) := by
      refine ⟨hh_diff.mono Metric.ball_subset_closedBall, ?_⟩
      rw [closure_ball s₀ hR.ne']
      exact hh_diff.continuousOn
    intro z hz
    have hz_clos : z ∈ closure (Metric.ball s₀ R) := by rwa [closure_ball s₀ hR.ne']
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff_cl hfront hz_clos
  -- At `s₀`: `‖B s₀‖ ≤ 1`, so `‖h s₀‖ ≥ ‖f s₀‖`, hence `‖h z / h s₀‖ ≤ M` on `closedBall s₀ (R/2)`.
  have hs0_notZ : s₀ ∉ Z := fun hZ => hf0 ((hZ_mem s₀).mp hZ).2
  have hB0_le1 : ‖B s₀‖ ≤ 1 := by
    dsimp only [B]
    rw [norm_prod]
    have hmem : 0 ≤ ∏ ρ ∈ Z, ‖blaschkeFactor s₀ ρ R s₀ ^ m ρ‖ ∧
        ∏ ρ ∈ Z, ‖blaschkeFactor s₀ ρ R s₀ ^ m ρ‖ ≤ 1 := by
      refine Finset.prod_induction (f := fun ρ => ‖blaschkeFactor s₀ ρ R s₀ ^ m ρ‖)
        (p := fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
        (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩)
        ⟨by norm_num, le_rfl⟩ fun ρ hρ => ⟨norm_nonneg _, ?_⟩
      rw [Complex.norm_pow, norm_blaschkeFactor_at_center hR]
      exact pow_le_one₀ (by positivity) ((div_le_one hR).mpr (hZ_norm_lt ρ hρ).le)
    exact hmem.2
  have hB0_ne : B s₀ ≠ 0 := hB_ne_offZ s₀ (Metric.mem_closedBall_self hR.le) hs0_notZ
  have hh0_ge : ‖f s₀‖ ≤ ‖h s₀‖ := by
    rw [hh_eq_offZ s₀ hs0_notZ, norm_div, le_div_iff₀ (norm_pos_iff.mpr hB0_ne)]
    exact mul_le_of_le_one_right (norm_nonneg _) hB0_le1
  have hh_ratio_le : ∀ z ∈ Metric.closedBall s₀ (R / 2), ‖h z / h s₀‖ ≤ M := by
    intro z hz
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hh_ne_half s₀ (Metric.mem_closedBall_self (by positivity))))]
    have h1 := hh_norm_le z (Metric.closedBall_subset_closedBall (by linarith) hz)
    have h2 : M * ‖f s₀‖ ≤ M * ‖h s₀‖ := mul_le_mul_of_nonneg_left hh0_ge (by linarith)
    exact h1.trans h2
  -- Apply `norm_logDeriv_le_of_zero_free` to `h` on `closedBall s₀ (R / 2)`.
  have hh_ld := (norm_logDeriv_le_of_zero_free (by positivity : 0 < R / 2) hM
    (hh_diff.mono (Metric.closedBall_subset_closedBall (by linarith))) hh_ne_half hh_ratio_le).1
  have h4log : 2 * Real.log M / (R / 2) = 4 * Real.log M / R := by field_simp [hR.ne']; ring
  rw [h4log] at hh_ld
  -- Compute `deriv f s₀ / f s₀ = deriv h s₀ / h s₀ + deriv B s₀ / B s₀`.
  have hlogDeriv_split : deriv f s₀ / f s₀ =
      deriv h s₀ / h s₀ + ∑ ρ ∈ Z, (m ρ : ℂ) * ((s₀ - ρ)⁻¹ + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2) := by
    have hs0_ball : s₀ ∈ Metric.ball s₀ R := Metric.mem_ball_self hR
    have hh_at : DifferentiableAt ℂ h s₀ :=
      (hh_diff.mono Metric.ball_subset_closedBall).differentiableAt (Metric.isOpen_ball.mem_nhds hs0_ball)
    have hB_at : DifferentiableAt ℂ B s₀ :=
      (hB_diff.mono Metric.ball_subset_closedBall).differentiableAt (Metric.isOpen_ball.mem_nhds hs0_ball)
    have hev_f : f =ᶠ[𝓝 s₀] fun z => h z * B z := by
      have hopen : Metric.ball s₀ R \ (Z : Set ℂ) ∈ 𝓝 s₀ :=
        (Metric.isOpen_ball.sdiff (Finset.finite_toSet Z).isClosed).mem_nhds ⟨hs0_ball, by simpa using hs0_notZ⟩
      filter_upwards [hopen] with z hz
      have hz_notZ : z ∉ Z := by simpa using hz.2
      rw [hh_eq_offZ z hz_notZ, div_mul_cancel₀ _ (hB_ne_offZ z (Metric.ball_subset_closedBall hz.1) hz_notZ)]
    have hdf : deriv f s₀ = deriv h s₀ * B s₀ + h s₀ * deriv B s₀ := by
      rw [hev_f.deriv_eq]
      exact (hh_at.hasDerivAt.mul hB_at.hasDerivAt).deriv
    have hf_eq : f s₀ = h s₀ * B s₀ := hev_f.self_of_nhds
    have hh0_ne : h s₀ ≠ 0 := hh_ne_half s₀ (Metric.mem_closedBall_self (by positivity))
    have hsplit1 : deriv f s₀ / f s₀ = deriv h s₀ / h s₀ + deriv B s₀ / B s₀ := by
      rw [hdf, hf_eq]; field_simp [hh0_ne, hB0_ne]
    rw [hsplit1]; congr 1
    -- Logarithmic derivative of finite product `B`:
    have hprod_ld : ∀ (S : Finset ℂ), (∀ ρ ∈ S, ρ ∈ Z) →
        deriv (fun z => ∏ ρ ∈ S, (blaschkeFactor s₀ ρ R z) ^ (m ρ)) s₀ /
          (∏ ρ ∈ S, (blaschkeFactor s₀ ρ R s₀) ^ (m ρ)) =
        ∑ ρ ∈ S, (m ρ : ℂ) * ((s₀ - ρ)⁻¹ + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert ρ S hρS ih =>
        intro hsub
        have hρZ : ρ ∈ Z := hsub ρ (Finset.mem_insert_self ρ S)
        have hSsub : ∀ ρ' ∈ S, ρ' ∈ Z := fun ρ' hρ' => hsub ρ' (Finset.mem_insert_of_mem hρ')
        have h1_at : DifferentiableAt ℂ (fun z => (blaschkeFactor s₀ ρ R z) ^ (m ρ)) s₀ :=
          ((blaschkeFactor_differentiableOn hR (hZ_norm_lt ρ hρZ)).pow (m ρ) |>.mono
            Metric.ball_subset_closedBall).differentiableAt (Metric.isOpen_ball.mem_nhds hs0_ball)
        have h2_at : DifferentiableAt ℂ (fun z => ∏ ρ' ∈ S, (blaschkeFactor s₀ ρ' R z) ^ (m ρ')) s₀ :=
          ((hdiff_prod S (fun ρ' hρ' => hZ_norm_lt ρ' (hSsub ρ' hρ'))).mono
            Metric.ball_subset_closedBall).differentiableAt (Metric.isOpen_ball.mem_nhds hs0_ball)
        have hbf_ne : blaschkeFactor s₀ ρ R s₀ ≠ 0 := by
          unfold blaschkeFactor
          exact div_ne_zero (mul_ne_zero (by exact_mod_cast hR.ne')
            (sub_ne_zero.mpr (Ne.symm (hZ_ne_s0 ρ hρZ))))
            (blaschkeFactor_den_ne_zero hR (hZ_norm_lt ρ hρZ) (by simp [hR.le]))
        have h1_ne : (blaschkeFactor s₀ ρ R s₀) ^ (m ρ) ≠ 0 := pow_ne_zero _ hbf_ne
        have h2_ne : (∏ ρ' ∈ S, (blaschkeFactor s₀ ρ' R s₀) ^ (m ρ')) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun ρ' hρ' => pow_ne_zero _ (by
            unfold blaschkeFactor
            exact div_ne_zero (mul_ne_zero (by exact_mod_cast hR.ne')
              (sub_ne_zero.mpr (Ne.symm (hZ_ne_s0 ρ' (hSsub ρ' hρ')))))
              (blaschkeFactor_den_ne_zero hR (hZ_norm_lt ρ' (hSsub ρ' hρ')) (by simp [hR.le])))
        have hfun : (fun z => ∏ ρ' ∈ insert ρ S, (blaschkeFactor s₀ ρ' R z) ^ (m ρ')) =
            fun z => (blaschkeFactor s₀ ρ R z) ^ (m ρ) * ∏ ρ' ∈ S, (blaschkeFactor s₀ ρ' R z) ^ (m ρ') := by
          ext z; exact Finset.prod_insert hρS
        have hmul_d : HasDerivAt
            (fun z => (blaschkeFactor s₀ ρ R z) ^ (m ρ) * ∏ ρ' ∈ S, (blaschkeFactor s₀ ρ' R z) ^ (m ρ'))
            (deriv (fun z => (blaschkeFactor s₀ ρ R z) ^ (m ρ)) s₀ *
              (∏ ρ' ∈ S, (blaschkeFactor s₀ ρ' R s₀) ^ (m ρ')) +
            (blaschkeFactor s₀ ρ R s₀) ^ (m ρ) *
              deriv (fun z => ∏ ρ' ∈ S, (blaschkeFactor s₀ ρ' R z) ^ (m ρ')) s₀) s₀ :=
          h1_at.hasDerivAt.mul h2_at.hasDerivAt
        rw [hfun, Finset.sum_insert hρS, Finset.prod_insert hρS, hmul_d.deriv]
        have hsp : (deriv (fun z => (blaschkeFactor s₀ ρ R z) ^ (m ρ)) s₀ *
              (∏ ρ' ∈ S, (blaschkeFactor s₀ ρ' R s₀) ^ (m ρ')) +
            (blaschkeFactor s₀ ρ R s₀) ^ (m ρ) *
              deriv (fun z => ∏ ρ' ∈ S, (blaschkeFactor s₀ ρ' R z) ^ (m ρ')) s₀) /
            ((blaschkeFactor s₀ ρ R s₀) ^ (m ρ) * ∏ ρ' ∈ S, (blaschkeFactor s₀ ρ' R s₀) ^ (m ρ')) =
            deriv (fun z => (blaschkeFactor s₀ ρ R z) ^ (m ρ)) s₀ / (blaschkeFactor s₀ ρ R s₀) ^ (m ρ) +
            deriv (fun z => ∏ ρ' ∈ S, (blaschkeFactor s₀ ρ' R z) ^ (m ρ')) s₀ /
              ∏ ρ' ∈ S, (blaschkeFactor s₀ ρ' R s₀) ^ (m ρ') := by
          field_simp [h1_ne, h2_ne]
        rw [hsp, ih hSsub]
        congr 1
        have hbf_at : DifferentiableAt ℂ (blaschkeFactor s₀ ρ R) s₀ :=
          ((blaschkeFactor_differentiableOn hR (hZ_norm_lt ρ hρZ)).mono
            Metric.ball_subset_closedBall).differentiableAt (Metric.isOpen_ball.mem_nhds hs0_ball)
        have hpow_d : HasDerivAt (fun z => (blaschkeFactor s₀ ρ R z) ^ (m ρ))
            ((m ρ : ℂ) * (blaschkeFactor s₀ ρ R s₀) ^ (m ρ - 1) * deriv (blaschkeFactor s₀ ρ R) s₀) s₀ :=
          hbf_at.hasDerivAt.pow (m ρ)
        rw [hpow_d.deriv, ← logDeriv_blaschkeFactor_center hR (hZ_ne_s0 ρ hρZ)]
        have hm1 : 1 ≤ m ρ := by simp only [m, hρZ, ↓reduceDIte]; exact hmf_pos ρ hρZ
        cases hk : m ρ with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel]
          rw [pow_succ]
          field_simp [hbf_ne]
    exact hprod_ld Z (fun _ h => h)
  -- Take `-Re(...)` of `hlogDeriv_split`!
  have hre_split : -(deriv f s₀ / f s₀).re =
      -(deriv h s₀ / h s₀).re -
      ∑ ρ ∈ Z, (m ρ : ℝ) * ((s₀ - ρ)⁻¹ + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2).re := by
    have h1 := congrArg Complex.re hlogDeriv_split
    simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero] at h1
    simp only [Complex.add_re]
    linarith [h1]
  have hh_re_le : -(deriv h s₀ / h s₀).re ≤ 4 * Real.log M / R :=
    ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans hh_ld
  have hterm_nn : ∀ ρ ∈ Z,
      0 ≤ (m ρ : ℝ) * ((s₀ - ρ)⁻¹ + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2).re := by
    intro ρ hρ
    have hρ_le : ‖ρ - s₀‖ ≤ R / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using ((hZ_mem ρ).mp hρ).1
    have hre_lt := hZ_re_lt ρ hρ
    have hge := re_logDeriv_blaschkeFactor_ge hR hρ_le hre_lt
    have hinv_pos : 0 < ((s₀ - ρ)⁻¹).re := by
      rw [Complex.inv_re, Complex.sub_re]
      exact div_pos (by linarith) (Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm (hZ_ne_s0 ρ hρ))))
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith [hge, hinv_pos])
  constructor
  · have hsum_nn : 0 ≤ ∑ ρ ∈ Z, (m ρ : ℝ) * ((s₀ - ρ)⁻¹ + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2).re :=
      Finset.sum_nonneg hterm_nn
    linarith [hre_split, hh_re_le, hsum_nn]
  · intro ρ hρ_cl hfρ
    have hρZ : ρ ∈ Z := (hZ_mem ρ).mpr ⟨Metric.closedBall_subset_closedBall (by linarith) hρ_cl, hfρ⟩
    have hsingle := Finset.single_le_sum hterm_nn hρZ
    have hρ_le4 : ‖ρ - s₀‖ ≤ R / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_cl
    have hge4 := re_logDeriv_blaschkeFactor_ge_quarter hR hρ_le4 (hZ_re_lt ρ hρZ)
    have hm1 : (1 : ℝ) ≤ (m ρ : ℝ) := by
      simp only [m, hρZ, ↓reduceDIte]
      exact_mod_cast hmf_pos ρ hρZ
    have hinv_pos : 0 < ((s₀ - ρ)⁻¹).re := by
      rw [Complex.inv_re, Complex.sub_re]
      exact div_pos (by linarith [hZ_re_lt ρ hρZ])
        (Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm (hZ_ne_s0 ρ hρZ))))
    have hge_m : (15 : ℝ) / 16 * ((s₀ - ρ)⁻¹).re ≤
        (m ρ : ℝ) * ((s₀ - ρ)⁻¹ + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2).re := by
      calc (15 : ℝ) / 16 * ((s₀ - ρ)⁻¹).re
          = 1 * ((15 : ℝ) / 16 * ((s₀ - ρ)⁻¹).re) := (one_mul _).symm
        _ ≤ (m ρ : ℝ) * ((s₀ - ρ)⁻¹ + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2).re :=
            mul_le_mul hm1 hge4 (by positivity) (by positivity)
    linarith [hre_split, hh_re_le, hsingle, hge_m]

end

end HeathBrown2001
