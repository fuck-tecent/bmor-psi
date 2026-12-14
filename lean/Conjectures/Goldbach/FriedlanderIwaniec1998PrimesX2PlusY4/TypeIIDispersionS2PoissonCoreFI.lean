import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionCleanDiagFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersion2DPoissonFI

/-!
# Type II Dispersion S2 Poisson Core: C-infinity Bumps, C8 Anisotropic Decay, and Polar Integrals (FI 1998)

Core analytic engine for `TypeIIDispersionS2PoissonFI.lean`:
1. `stepInf`: smooth `C^∞` step on `[0, 1]` built from Mathlib's `expNegInvGlue`, plus
   `C^∞` lower/upper sandwiches `stepCinfLo / stepCinfHi` for `smoothStep`,
   `radCinfLo / radCinfHi` for `radBump`, and `angCinfLo / angCinfHi` for the angular sector.
2. Universal Faà di Bruno `iteratedDeriv` composition and product bounds (`iteratedDeriv_comp_bound`,
   `iteratedDeriv_mul_bound`) yielding uniform `O(η^(-8))` pure 8th-derivative bounds with zero
   hand-differentiated polynomials.
3. `integral_exp_mul_ibp_eight` and `fourier2d_anisotropic_decay_c8_le`: pure `C⁸` anisotropic
   2D Fourier decay `I ≤ C * C₀ * B * W / (1 + max (|ξ₁ + α_r * ξ₂| * B) (|ξ₂| * W)) ^ 8`.
4. Exact 2D polar change of variables for `∬ Φ_lo` and `∬ Φ_hi`, matching
   `(|Δ| / (4 * 4 ^ k)) * radIntegral M₀ M₁ * polarDispKernel δ_ang z₁ z₂`, plus the smoothing gap
   bound `∬ (Φ_hi - Φ_lo) ≤ C * (|Δ| / 4 ^ k) * (η / δ_ang) * √(M₁ / D₁)`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: C-infinity Step and Smooth Sandwiches -/

/-- `C^∞` step function on `[0, 1]` built from `expNegInvGlue`. -/
noncomputable def stepInf (u : ℝ) : ℝ :=
  expNegInvGlue u / (expNegInvGlue u + expNegInvGlue (1 - u))

lemma expNegInvGlue_add_pos (u : ℝ) :
    0 < expNegInvGlue u + expNegInvGlue (1 - u) := by
  by_cases hu : 0 < u
  · have h1 := expNegInvGlue.pos_of_pos hu
    have h2 := expNegInvGlue.nonneg (1 - u)
    linarith
  · have h1 := expNegInvGlue.nonneg u
    have h2 := expNegInvGlue.pos_of_pos (by linarith : 0 < 1 - u)
    linarith

lemma stepInf_nonneg (u : ℝ) : 0 ≤ stepInf u := by
  unfold stepInf
  exact div_nonneg (expNegInvGlue.nonneg u) (expNegInvGlue_add_pos u).le

lemma stepInf_le_one (u : ℝ) : stepInf u ≤ 1 := by
  unfold stepInf
  rw [div_le_one (expNegInvGlue_add_pos u)]
  linarith [expNegInvGlue.nonneg (1 - u)]

lemma stepInf_eq_zero_of_le {u : ℝ} (hu : u ≤ 0) : stepInf u = 0 := by
  unfold stepInf
  rw [expNegInvGlue.zero_of_nonpos hu, zero_div]

lemma stepInf_eq_one_of_ge {u : ℝ} (hu : 1 ≤ u) : stepInf u = 1 := by
  unfold stepInf
  rw [expNegInvGlue.zero_of_nonpos (by linarith : 1 - u ≤ 0), add_zero]
  exact div_self (expNegInvGlue.pos_of_pos (by linarith : 0 < u)).ne'

lemma stepInf_contDiff (n : ℕ∞) : ContDiff ℝ n stepInf := by
  unfold stepInf
  refine (expNegInvGlue.contDiff (n := n)).div ?_ (fun u => (expNegInvGlue_add_pos u).ne')
  exact (expNegInvGlue.contDiff (n := n)).add
    ((expNegInvGlue.contDiff (n := n)).comp (contDiff_const.sub contDiff_id))

lemma stepInf_iteratedDeriv_zero_outside {m : ℕ} (hm : 1 ≤ m) {u : ℝ}
    (hu : u < 0 ∨ 1 < u) : iteratedDeriv m stepInf u = 0 := by
  rcases hu with hlt | hgt
  · have hev : stepInf =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hlt] with t ht
      exact stepInf_eq_zero_of_le ht.le
    rw [hev.iteratedDeriv_eq m, iteratedDeriv_const]
    exact ite_eq_right_iff.mpr (fun h => absurd h (by omega))
  · have hev : stepInf =ᶠ[nhds u] fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds hgt] with t ht
      exact stepInf_eq_one_of_ge ht.le
    rw [hev.iteratedDeriv_eq m, iteratedDeriv_const]
    exact ite_eq_right_iff.mpr (fun h => absurd h (by omega))

/-- Uniform bound on `|iteratedDeriv m stepInf u|` for all `m ≤ 8` and `u ∈ ℝ`. -/
lemma exists_stepInf_deriv_bound :
    ∃ M_s : ℝ, 1 ≤ M_s ∧ ∀ m ≤ 8, ∀ u : ℝ, |iteratedDeriv m stepInf u| ≤ M_s := by
  have hper : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |iteratedDeriv m stepInf u| ≤ C := by
    intro m
    by_cases hm : m = 0
    · subst hm
      refine ⟨1, zero_le_one, fun u => ?_⟩
      rw [iteratedDeriv_zero, abs_of_nonneg (stepInf_nonneg u)]
      exact stepInf_le_one u
    · have hcont : Continuous (fun u => |iteratedDeriv m stepInf u|) :=
        continuous_abs.comp ((stepInf_contDiff (m : ℕ∞)).continuous_iteratedDeriv m le_rfl)
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hcont.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun u => ?_⟩
      by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
      · have h1 := hC u hu
        rw [Real.norm_eq_abs, abs_abs] at h1
        exact h1.trans (le_max_left _ _)
      · have hout : u < 0 ∨ 1 < u := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hu
          exact hu
        rw [stepInf_iteratedDeriv_zero_outside (Nat.pos_of_ne_zero hm) hout, abs_zero]
        exact le_max_right _ _
  choose C hC_nn hC_bd using hper
  refine ⟨1 + ∑ m ∈ Finset.range 9, C m, ?_, fun m hm u => ?_⟩
  · have hnn : 0 ≤ ∑ m ∈ Finset.range 9, C m := Finset.sum_nonneg fun k _ => hC_nn k
    linarith
  · have hmem : m ∈ Finset.range 9 := Finset.mem_range.mpr (by omega)
    have hle : C m ≤ ∑ k ∈ Finset.range 9, C k :=
      Finset.single_le_sum (fun k _ => hC_nn k) hmem
    linarith [hC_bd m u]

/-- Quintic Hermite polynomial `10 u^3 - 15 u^4 + 6 u^5`. -/
def hermitePoly (u : ℝ) : ℝ := u ^ 3 * (10 - 15 * u + 6 * u ^ 2)

lemma hermitePoly_symm (u : ℝ) : hermitePoly (1 - u) = 1 - hermitePoly u := by
  unfold hermitePoly; ring

lemma hermitePoly_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    hermitePoly u ≤ hermitePoly v := by
  have hdiff : hermitePoly v - hermitePoly u =
      (v - u) * (10 * (v ^ 2 + v * u + u ^ 2) - 15 * (v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3) +
        6 * (v ^ 4 + v ^ 3 * u + v ^ 2 * u ^ 2 + v * u ^ 3 + u ^ 4)) := by
    unfold hermitePoly; ring
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt hermitePoly (30 * t ^ 2 * (1 - t) ^ 2) t := fun t _ => by
    have h1 : hermitePoly = fun x => 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5 := by
      ext x; unfold hermitePoly; ring
    rw [h1]
    have hd : HasDerivAt (fun x : ℝ => 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5)
        (10 * (3 * t ^ 2) - 15 * (4 * t ^ 3) + 6 * (5 * t ^ 4)) t := by
      have d3 := (hasDerivAt_pow 3 t).const_mul (10 : ℝ)
      have d4 := (hasDerivAt_pow 4 t).const_mul (15 : ℝ)
      have d5 := (hasDerivAt_pow 5 t).const_mul (6 : ℝ)
      exact (d3.sub d4).add d5
    convert hd using 1; ring
  have hmono : MonotoneOn hermitePoly (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (by unfold hermitePoly; fun_prop)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t (interior_subset ht)).deriv]
        positivity)
  exact hmono ⟨hu, by linarith⟩ ⟨by linarith, hv⟩ huv

lemma hermitePoly_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ hermitePoly u := by
  have h0 : hermitePoly 0 = 0 := by unfold hermitePoly; norm_num
  rw [← h0]; exact hermitePoly_mono le_rfl hu0 hu1

lemma hermitePoly_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : hermitePoly u ≤ 1 := by
  have h1 : hermitePoly 1 = 1 := by unfold hermitePoly; norm_num
  rw [← h1]; exact hermitePoly_mono hu0 hu1 le_rfl

lemma hermitePoly_le_ten_cube {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    hermitePoly u ≤ 10 * u ^ 3 := by
  unfold hermitePoly
  have h1 : 10 - 15 * u + 6 * u ^ 2 ≤ 10 := by nlinarith
  have h2 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
  nlinarith

lemma smoothStep_symm (u : ℝ) : smoothStep (1 - u) = 1 - smoothStep u := by
  by_cases h0 : u ≤ 0
  · rw [smoothStep_eq_zero_of_le h0, smoothStep_eq_one_of_ge (by linarith)]; norm_num
  · by_cases h1 : 1 ≤ u
    · rw [smoothStep_eq_one_of_ge h1, smoothStep_eq_zero_of_le (by linarith)]; norm_num
    · have h0' : ¬ 1 - u ≤ 0 := by linarith
      have h1' : ¬ 1 ≤ 1 - u := by linarith
      unfold smoothStep
      simp only [h0, h1, h0', h1', ↓reduceIte]
      ring

/-- `C^∞` lower majorant of `smoothStep` with transition width `η ∈ (0, 1/8]`. -/
noncomputable def stepCinfLo (η u : ℝ) : ℝ :=
  stepInf ((u - η) / η) *
    ((1 - stepInf ((u - (1 - 2 * η)) / η)) * hermitePoly u +
      stepInf ((u - (1 - 2 * η)) / η) * hermitePoly (1 - 2 * η))

/-- `C^∞` upper majorant of `smoothStep` with transition width `η ∈ (0, 1/8]`. -/
noncomputable def stepCinfHi (η u : ℝ) : ℝ :=
  stepInf ((u + η) / η) * (1 - stepCinfLo η (1 - u))

lemma stepCinfLo_contDiff (n : ℕ∞) (η : ℝ) : ContDiff ℝ n (stepCinfLo η) := by
  unfold stepCinfLo hermitePoly
  have h1 : ContDiff ℝ n (fun u : ℝ => stepInf ((u - η) / η)) :=
    (stepInf_contDiff n).comp ((contDiff_id.sub contDiff_const).div_const η)
  have h2 : ContDiff ℝ n (fun u : ℝ => stepInf ((u - (1 - 2 * η)) / η)) :=
    (stepInf_contDiff n).comp ((contDiff_id.sub contDiff_const).div_const η)
  have hp : ContDiff ℝ n (fun u : ℝ => u ^ 3 * (10 - 15 * u + 6 * u ^ 2)) := by fun_prop
  exact h1.mul (((contDiff_const.sub h2).mul hp).add (h2.mul contDiff_const))

lemma stepCinfHi_contDiff (n : ℕ∞) (η : ℝ) : ContDiff ℝ n (stepCinfHi η) := by
  unfold stepCinfHi
  have h1 : ContDiff ℝ n (fun u : ℝ => stepInf ((u + η) / η)) :=
    (stepInf_contDiff n).comp ((contDiff_id.add contDiff_const).div_const η)
  have h2 : ContDiff ℝ n (fun u : ℝ => 1 - stepCinfLo η (1 - u)) :=
    contDiff_const.sub ((stepCinfLo_contDiff n η).comp (contDiff_const.sub contDiff_id))
  exact h1.mul h2

lemma stepCinfLo_nonneg {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8) (u : ℝ) :
    0 ≤ stepCinfLo η u := by
  unfold stepCinfLo
  by_cases hu1 : u ≤ η
  · rw [stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), zero_mul]
  · push Not at hu1
    by_cases hu2 : 1 - η ≤ u
    · have hstep2 : stepInf ((u - (1 - 2 * η)) / η) = 1 :=
        stepInf_eq_one_of_ge (by rw [le_div_iff₀ hη]; linarith)
      rw [hstep2]
      have h1 : 0 ≤ hermitePoly (1 - 2 * η) := hermitePoly_nonneg (by linarith) (by linarith)
      have h2 := stepInf_nonneg ((u - η) / η)
      nlinarith
    · push Not at hu2
      have hp1 : 0 ≤ hermitePoly u := hermitePoly_nonneg (by linarith) (by linarith)
      have hp2 : 0 ≤ hermitePoly (1 - 2 * η) := hermitePoly_nonneg (by linarith) (by linarith)
      have hs1 := stepInf_nonneg ((u - η) / η)
      have hs2 := stepInf_nonneg ((u - (1 - 2 * η)) / η)
      have hs2' := stepInf_le_one ((u - (1 - 2 * η)) / η)
      exact mul_nonneg hs1 (by nlinarith)

lemma stepCinfLo_le_smoothStep {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8) (u : ℝ) :
    stepCinfLo η u ≤ smoothStep u := by
  unfold stepCinfLo
  by_cases hu1 : u ≤ η
  · rw [stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), zero_mul]
    exact smoothStep_nonneg u
  · push Not at hu1
    have hs1_nn := stepInf_nonneg ((u - η) / η)
    have hs1_le := stepInf_le_one ((u - η) / η)
    by_cases hu2 : 1 - η ≤ u
    · have hstep2 : stepInf ((u - (1 - 2 * η)) / η) = 1 :=
        stepInf_eq_one_of_ge (by rw [le_div_iff₀ hη]; linarith)
      rw [hstep2]
      have hp_le : hermitePoly (1 - 2 * η) ≤ smoothStep u := by
        unfold smoothStep
        split_ifs with h0 h1
        · linarith
        · exact hermitePoly_le_one (by linarith) (by linarith)
        · exact hermitePoly_mono (by linarith) (by linarith) (by linarith)
      have hp_nn : 0 ≤ hermitePoly (1 - 2 * η) := hermitePoly_nonneg (by linarith) (by linarith)
      nlinarith
    · push Not at hu2
      have hsm : smoothStep u = hermitePoly u := by
        unfold smoothStep hermitePoly
        have h0 : ¬ u ≤ 0 := by linarith
        have h1 : ¬ 1 ≤ u := by linarith
        simp [h0, h1]
      rw [hsm]
      by_cases hu3 : u ≤ 1 - 2 * η
      · have hstep2 : stepInf ((u - (1 - 2 * η)) / η) = 0 :=
          stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
        rw [hstep2]
        have hp_nn : 0 ≤ hermitePoly u := hermitePoly_nonneg (by linarith) (by linarith)
        nlinarith
      · push Not at hu3
        have hp_mono : hermitePoly (1 - 2 * η) ≤ hermitePoly u :=
          hermitePoly_mono (by linarith) (by linarith) (by linarith)
        have hp_nn : 0 ≤ hermitePoly u := hermitePoly_nonneg (by linarith) (by linarith)
        have hs2_nn := stepInf_nonneg ((u - (1 - 2 * η)) / η)
        have hs2_le := stepInf_le_one ((u - (1 - 2 * η)) / η)
        have hcomb : (1 - stepInf ((u - (1 - 2 * η)) / η)) * hermitePoly u +
            stepInf ((u - (1 - 2 * η)) / η) * hermitePoly (1 - 2 * η) ≤ hermitePoly u := by
          nlinarith
        have hcomb_nn : 0 ≤ (1 - stepInf ((u - (1 - 2 * η)) / η)) * hermitePoly u +
            stepInf ((u - (1 - 2 * η)) / η) * hermitePoly (1 - 2 * η) := by
          have := hermitePoly_nonneg (by linarith : 0 ≤ 1 - 2 * η) (by linarith)
          nlinarith
        nlinarith

lemma smoothStep_sub_stepCinfLo_le {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8) (u : ℝ) :
    smoothStep u - stepCinfLo η u ≤ 2 * η := by
  have h1m : 1 - hermitePoly (1 - 2 * η) ≤ 2 * η := by
    have hsym := hermitePoly_symm (2 * η)
    have h1 := hermitePoly_le_ten_cube (by linarith : 0 ≤ 2 * η) (by linarith)
    have hcube : 10 * (2 * η) ^ 3 ≤ 2 * η := by nlinarith [sq_nonneg η]
    linarith
  by_cases hu0 : u ≤ 0
  · rw [smoothStep_eq_zero_of_le hu0]
    linarith [stepCinfLo_nonneg hη hη8 u]
  · push Not at hu0
    by_cases hu2 : u ≤ 2 * η
    · have hsm_le : smoothStep u ≤ 2 * η := by
        have hsm : smoothStep u = hermitePoly u := by
          unfold smoothStep hermitePoly
          have h1 : ¬ u ≤ 0 := by linarith
          have h2 : ¬ 1 ≤ u := by linarith
          simp [h1, h2]
        rw [hsm]
        have h1 := hermitePoly_le_ten_cube hu0.le (by linarith)
        have hcube : 10 * u ^ 3 ≤ 10 * (2 * η) ^ 3 := by
          have : u ^ 3 ≤ (2 * η) ^ 3 := pow_le_pow_left₀ hu0.le hu2 3
          linarith
        nlinarith [sq_nonneg η]
      linarith [stepCinfLo_nonneg hη hη8 u]
    · push Not at hu2
      have hs1 : stepInf ((u - η) / η) = 1 :=
        stepInf_eq_one_of_ge (by rw [le_div_iff₀ hη]; linarith)
      by_cases hu3 : u ≤ 1 - 2 * η
      · have hs2 : stepInf ((u - (1 - 2 * η)) / η) = 0 :=
          stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
        have hsm : smoothStep u = hermitePoly u := by
          unfold smoothStep hermitePoly
          have h1 : ¬ u ≤ 0 := by linarith
          have h2 : ¬ 1 ≤ u := by linarith
          simp [h1, h2]
        unfold stepCinfLo
        rw [hs1, hs2, hsm]
        linarith
      · push Not at hu3
        have hlo_ge : hermitePoly (1 - 2 * η) ≤ stepCinfLo η u := by
          unfold stepCinfLo
          rw [hs1, one_mul]
          by_cases hu4 : 1 - η ≤ u
          · rw [stepInf_eq_one_of_ge (by rw [le_div_iff₀ hη]; linarith)]; linarith
          · push Not at hu4
            have hmono := hermitePoly_mono (by linarith : 0 ≤ 1 - 2 * η) hu3.le (by linarith)
            have hs2_le := stepInf_le_one ((u - (1 - 2 * η)) / η)
            nlinarith
        linarith [smoothStep_le_one u]

lemma smoothStep_le_stepCinfHi {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8) (u : ℝ) :
    smoothStep u ≤ stepCinfHi η u := by
  unfold stepCinfHi
  by_cases hu0 : u ≤ 0
  · rw [smoothStep_eq_zero_of_le hu0]
    have h1 := stepInf_nonneg ((u + η) / η)
    have h2 : stepCinfLo η (1 - u) ≤ 1 :=
      (stepCinfLo_le_smoothStep hη hη8 (1 - u)).trans (smoothStep_le_one _)
    nlinarith
  · push Not at hu0
    rw [stepInf_eq_one_of_ge (by rw [le_div_iff₀ hη]; linarith), one_mul]
    have h1 := stepCinfLo_le_smoothStep hη hη8 (1 - u)
    rw [smoothStep_symm u] at h1
    linarith

lemma stepCinfHi_le_one {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8) (u : ℝ) :
    stepCinfHi η u ≤ 1 := by
  unfold stepCinfHi
  have h1 := stepInf_nonneg ((u + η) / η)
  have h2 := stepInf_le_one ((u + η) / η)
  have h3 := stepCinfLo_nonneg hη hη8 (1 - u)
  have h4 : stepCinfLo η (1 - u) ≤ 1 :=
    (stepCinfLo_le_smoothStep hη hη8 (1 - u)).trans (smoothStep_le_one _)
  nlinarith

lemma stepCinfHi_nonneg {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8) (u : ℝ) :
    0 ≤ stepCinfHi η u :=
  (smoothStep_nonneg u).trans (smoothStep_le_stepCinfHi hη hη8 u)

lemma stepCinfHi_sub_smoothStep_le {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8) (u : ℝ) :
    stepCinfHi η u - smoothStep u ≤ 2 * η := by
  unfold stepCinfHi
  have h1 := smoothStep_sub_stepCinfLo_le hη hη8 (1 - u)
  rw [smoothStep_symm u] at h1
  have hle : 1 - stepCinfLo η (1 - u) ≤ smoothStep u + 2 * η := by linarith
  have hnn : 0 ≤ 1 - stepCinfLo η (1 - u) := by
    have := (stepCinfLo_le_smoothStep hη hη8 (1 - u)).trans (smoothStep_le_one _)
    linarith
  have hs := stepInf_le_one ((u + η) / η)
  nlinarith

lemma stepCinfHi_eq_zero_of_le {η u : ℝ} (hη : 0 < η) (hu : u ≤ -η) :
    stepCinfHi η u = 0 := by
  unfold stepCinfHi
  rw [stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), zero_mul]

lemma stepCinfLo_eq_zero_of_le {η u : ℝ} (hη : 0 < η) (hu : u ≤ η) :
    stepCinfLo η u = 0 := by
  unfold stepCinfLo
  rw [stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), zero_mul]

lemma radBump_eq_mul_smoothStep {M₀ M₁ t : ℝ} (hM₀ : 0 < M₀) (hM₀₁ : M₀ ≤ M₁) :
    radBump M₀ M₁ t = smoothStep ((t - M₀ / 2) / (M₀ / 2)) * smoothStep ((2 * M₁ - t) / M₁) := by
  unfold radBump
  have hM₁ : 0 < M₁ := by linarith
  split_ifs with h1 h2 h3 h4
  · rw [smoothStep_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), zero_mul]
  · have hs2 : smoothStep ((2 * M₁ - t) / M₁) = 1 :=
      smoothStep_eq_one_of_ge (by rw [le_div_iff₀ hM₁]; linarith)
    rw [hs2, mul_one]
  · have hs1 : smoothStep ((t - M₀ / 2) / (M₀ / 2)) = 1 :=
      smoothStep_eq_one_of_ge (by rw [le_div_iff₀ (by positivity : 0 < M₀ / 2)]; linarith)
    have hs2 : smoothStep ((2 * M₁ - t) / M₁) = 1 :=
      smoothStep_eq_one_of_ge (by rw [le_div_iff₀ hM₁]; linarith)
    rw [hs1, hs2, mul_one]
  · have hs1 : smoothStep ((t - M₀ / 2) / (M₀ / 2)) = 1 :=
      smoothStep_eq_one_of_ge (by rw [le_div_iff₀ (by positivity : 0 < M₀ / 2)]; linarith)
    rw [hs1, one_mul]
  · have hs2 : smoothStep ((2 * M₁ - t) / M₁) = 0 :=
      smoothStep_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hM₁.le)
    rw [hs2, mul_zero]

/-- `C^∞` lower radial sandwich for `radBump M₀ M₁ t`. -/
noncomputable def radCinfLo (M₀ M₁ η t : ℝ) : ℝ :=
  stepCinfLo η ((t - M₀ / 2) / (M₀ / 2)) * stepCinfLo η ((2 * M₁ - t) / M₁)

/-- `C^∞` upper radial sandwich for `radBump M₀ M₁ t`. -/
noncomputable def radCinfHi (M₀ M₁ η t : ℝ) : ℝ :=
  stepCinfHi η ((t - M₀ / 2) / (M₀ / 2)) * stepCinfHi η ((2 * M₁ - t) / M₁)

lemma radCinfLo_le_radBump {M₀ M₁ η t : ℝ} (hM₀ : 0 < M₀) (hM₀₁ : M₀ ≤ M₁)
    (hη : 0 < η) (hη8 : η ≤ 1 / 8) :
    radCinfLo M₀ M₁ η t ≤ radBump M₀ M₁ t := by
  rw [radBump_eq_mul_smoothStep hM₀ hM₀₁]
  unfold radCinfLo
  exact mul_le_mul (stepCinfLo_le_smoothStep hη hη8 _) (stepCinfLo_le_smoothStep hη hη8 _)
    (stepCinfLo_nonneg hη hη8 _) (smoothStep_nonneg _)

lemma radBump_le_radCinfHi {M₀ M₁ η t : ℝ} (hM₀ : 0 < M₀) (hM₀₁ : M₀ ≤ M₁)
    (hη : 0 < η) (hη8 : η ≤ 1 / 8) :
    radBump M₀ M₁ t ≤ radCinfHi M₀ M₁ η t := by
  rw [radBump_eq_mul_smoothStep hM₀ hM₀₁]
  unfold radCinfHi
  exact mul_le_mul (smoothStep_le_stepCinfHi hη hη8 _) (smoothStep_le_stepCinfHi hη hη8 _)
    (smoothStep_nonneg _) (stepCinfHi_nonneg hη hη8 _)

lemma radCinfHi_sub_radCinfLo_le {M₀ M₁ η t : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8) :
    radCinfHi M₀ M₁ η t - radCinfLo M₀ M₁ η t ≤ 8 * η := by
  unfold radCinfHi radCinfLo
  set a_hi := stepCinfHi η ((t - M₀ / 2) / (M₀ / 2))
  set a_lo := stepCinfLo η ((t - M₀ / 2) / (M₀ / 2))
  set b_hi := stepCinfHi η ((2 * M₁ - t) / M₁)
  set b_lo := stepCinfLo η ((2 * M₁ - t) / M₁)
  have ha_diff : a_hi - a_lo ≤ 4 * η := by
    dsimp only [a_hi, a_lo]
    linarith [stepCinfHi_sub_smoothStep_le hη hη8 ((t - M₀ / 2) / (M₀ / 2)),
              smoothStep_sub_stepCinfLo_le hη hη8 ((t - M₀ / 2) / (M₀ / 2))]
  have hb_diff : b_hi - b_lo ≤ 4 * η := by
    dsimp only [b_hi, b_lo]
    linarith [stepCinfHi_sub_smoothStep_le hη hη8 ((2 * M₁ - t) / M₁),
              smoothStep_sub_stepCinfLo_le hη hη8 ((2 * M₁ - t) / M₁)]
  have ha_lo_nn : 0 ≤ a_lo := stepCinfLo_nonneg hη hη8 _
  have ha_lo_le : a_lo ≤ 1 := (stepCinfLo_le_smoothStep hη hη8 _).trans (smoothStep_le_one _)
  have hb_hi_nn : 0 ≤ b_hi := stepCinfHi_nonneg hη hη8 _
  have hb_hi_le : b_hi ≤ 1 := stepCinfHi_le_one hη hη8 _
  have ha_ge : a_lo ≤ a_hi :=
    (stepCinfLo_le_smoothStep hη hη8 _).trans (smoothStep_le_stepCinfHi hη hη8 _)
  have hb_ge : b_lo ≤ b_hi :=
    (stepCinfLo_le_smoothStep hη hη8 _).trans (smoothStep_le_stepCinfHi hη hη8 _)
  have h1 : (a_hi - a_lo) * b_hi ≤ 4 * η := by nlinarith
  have h2 : a_lo * (b_hi - b_lo) ≤ 4 * η := by nlinarith
  linarith [show a_hi * b_hi - a_lo * b_lo = (a_hi - a_lo) * b_hi + a_lo * (b_hi - b_lo) by ring]

lemma radCinfHi_eq_zero_of_le {M₀ M₁ η t : ℝ} (hM₀ : 0 < M₀) (hη : 0 < η)
    (ht : t ≤ (1 - η) * (M₀ / 2)) : radCinfHi M₀ M₁ η t = 0 := by
  unfold radCinfHi
  have harg : (t - M₀ / 2) / (M₀ / 2) ≤ -η := by
    rw [div_le_iff₀ (by positivity)]; linarith
  rw [stepCinfHi_eq_zero_of_le hη harg, zero_mul]

lemma radCinfHi_eq_zero_of_ge {M₀ M₁ η t : ℝ} (hM₁ : 0 < M₁) (hη : 0 < η)
    (ht : (2 + η) * M₁ ≤ t) : radCinfHi M₀ M₁ η t = 0 := by
  unfold radCinfHi
  have harg : (2 * M₁ - t) / M₁ ≤ -η := by
    rw [div_le_iff₀ hM₁]; linarith
  rw [stepCinfHi_eq_zero_of_le hη harg, mul_zero]

/-- `C^∞` lower angular bump in algebraic `(cos, sin)` coordinates. -/
noncomputable def angCinfLo (η δ_ang c s : ℝ) : ℝ :=
  stepInf (c / η) * stepInf ((s - δ_ang) / η)

/-- `C^∞` upper angular bump in algebraic `(cos, sin)` coordinates. -/
noncomputable def angCinfHi (η δ_ang c s : ℝ) : ℝ :=
  stepInf ((c + η) / η) * stepInf ((s - (δ_ang - η)) / η)

lemma angCinfLo_nonneg (η δ_ang c s : ℝ) : 0 ≤ angCinfLo η δ_ang c s :=
  mul_nonneg (stepInf_nonneg _) (stepInf_nonneg _)

lemma angCinfLo_le_one (η δ_ang c s : ℝ) : angCinfLo η δ_ang c s ≤ 1 := by
  unfold angCinfLo
  exact (mul_le_mul (stepInf_le_one _) (stepInf_le_one _) (stepInf_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma angCinfHi_nonneg (η δ_ang c s : ℝ) : 0 ≤ angCinfHi η δ_ang c s :=
  mul_nonneg (stepInf_nonneg _) (stepInf_nonneg _)

lemma angCinfHi_le_one (η δ_ang c s : ℝ) : angCinfHi η δ_ang c s ≤ 1 := by
  unfold angCinfHi
  exact (mul_le_mul (stepInf_le_one _) (stepInf_le_one _) (stepInf_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma angCinfLo_le_indicator {η δ_ang c s : ℝ} (hη : 0 < η) :
    angCinfLo η δ_ang c s ≤ if 0 < c ∧ δ_ang ≤ s then 1 else 0 := by
  split_ifs with h
  · exact angCinfLo_le_one η δ_ang c s
  · unfold angCinfLo
    rw [not_and_or, not_lt, not_le] at h
    rcases h with hc | hs
    · rw [stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg hc hη.le), zero_mul]
    · have hs0 : stepInf ((s - δ_ang) / η) = 0 :=
        stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
      rw [hs0, mul_zero]

lemma indicator_le_angCinfHi {η δ_ang c s : ℝ} (hη : 0 < η) :
    (if 0 < c ∧ δ_ang ≤ s then (1 : ℝ) else 0) ≤ angCinfHi η δ_ang c s := by
  split_ifs with h
  · unfold angCinfHi
    have h1 : stepInf ((c + η) / η) = 1 :=
      stepInf_eq_one_of_ge (by rw [le_div_iff₀ hη]; linarith [h.1])
    have h2 : stepInf ((s - (δ_ang - η)) / η) = 1 :=
      stepInf_eq_one_of_ge (by rw [le_div_iff₀ hη]; linarith [h.2])
    rw [h1, h2, mul_one]
  · exact angCinfHi_nonneg η δ_ang c s

lemma angCinfHi_eq_zero_of_sin_le {η δ_ang c s : ℝ} (hη : 0 < η) (hs : s ≤ δ_ang - η) :
    angCinfHi η δ_ang c s = 0 := by
  unfold angCinfHi
  have h2 : stepInf ((s - (δ_ang - η)) / η) = 0 :=
    stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
  rw [h2, mul_zero]

/-- Smooth positive clamping `safePos t = t` for `t ≥ 1/8` and `safePos t ≥ 1/16` everywhere. -/
noncomputable def safePos (t : ℝ) : ℝ :=
  t + (1 / 16 - t) * stepInf (2 - 16 * t)

lemma safePos_contDiff (n : ℕ∞) : ContDiff ℝ n safePos := by
  unfold safePos
  exact contDiff_id.add
    ((contDiff_const.sub contDiff_id).mul
      ((stepInf_contDiff n).comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))

lemma safePos_ge (t : ℝ) : (1 : ℝ) / 16 ≤ safePos t := by
  unfold safePos
  by_cases h1 : t ≤ 1 / 16
  · rw [stepInf_eq_one_of_ge (by linarith)]; linarith
  · push Not at h1
    have hs_nn := stepInf_nonneg (2 - 16 * t)
    have hs_le := stepInf_le_one (2 - 16 * t)
    nlinarith

lemma safePos_eq_of_ge {t : ℝ} (ht : 1 / 8 ≤ t) : safePos t = t := by
  unfold safePos
  rw [stepInf_eq_zero_of_le (by linarith), mul_zero, add_zero]

/-- Smooth inverse square root `safeInvSqrt t = (Real.sqrt t)⁻¹` for `t ≥ 1/8`. -/
noncomputable def safeInvSqrt (t : ℝ) : ℝ := (Real.sqrt (safePos t))⁻¹

lemma safeInvSqrt_contDiff (n : ℕ∞) : ContDiff ℝ n safeInvSqrt := by
  unfold safeInvSqrt
  have hpos : ∀ t : ℝ, safePos t ≠ 0 := fun t => by linarith [safePos_ge t]
  have hsqrt : ContDiff ℝ n (fun t => Real.sqrt (safePos t)) :=
    (safePos_contDiff n).sqrt hpos
  exact hsqrt.inv (fun t => (Real.sqrt_pos.mpr (by linarith [safePos_ge t])).ne')

lemma safeInvSqrt_eq_of_ge {t : ℝ} (ht : 1 / 8 ≤ t) :
    safeInvSqrt t = (Real.sqrt t)⁻¹ := by
  unfold safeInvSqrt; rw [safePos_eq_of_ge ht]

/-! ### Section 2: Universal Faà di Bruno Composition and Product Bounds -/

lemma iteratedDeriv_mul_bound (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (S : Set ℝ) (A B L : ℝ), 0 ≤ A → 0 ≤ B → 1 ≤ L →
      ∀ (f g : ℝ → ℝ), ContDiff ℝ n f → ContDiff ℝ n g →
        (∀ j ≤ n, ∀ x ∈ S, |iteratedDeriv j f x| ≤ A * L ^ j) →
        (∀ j ≤ n, ∀ x ∈ S, |iteratedDeriv j g x| ≤ B * L ^ j) →
        ∀ x ∈ S, |iteratedDeriv n (fun t => f t * g t) x| ≤ K * (A * B) * L ^ n := by
  refine ⟨(2 : ℝ) ^ n, by positivity, fun S A B L hA hB hL f g hf hg hfb hgb x hx => ?_⟩
  have hmul : iteratedDeriv n (fun t => f t * g t) x =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x :=
    iteratedDeriv_mul (hf.contDiffAt.of_le le_rfl) (hg.contDiffAt.of_le le_rfl)
  rw [hmul]
  calc |∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x|
      ≤ ∑ i ∈ Finset.range (n + 1),
          |(n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ((A * B) * L ^ n) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have h1 := hfb i hi_le x hx
        have h2 := hgb (n - i) (Nat.sub_le n i) x hx
        have hpow : L ^ i * L ^ (n - i) = L ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hi_le]
        have hprod : |iteratedDeriv i f x| * |iteratedDeriv (n - i) g x| ≤ (A * B) * L ^ n := by
          calc _ ≤ (A * L ^ i) * (B * L ^ (n - i)) :=
                mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ = (A * B) * (L ^ i * L ^ (n - i)) := by ring
            _ = (A * B) * L ^ n := by rw [hpow]
        have hc_nn : (0 : ℝ) ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
        nlinarith
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * ((A * B) * L ^ n) :=
        (Finset.sum_mul _ _ _).symm
    _ = (2 : ℝ) ^ n * (A * B) * L ^ n := by
        have hsum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [hsum]; ring

lemma iteratedDeriv_comp_bound :
    ∀ n : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ (S T : Set ℝ) (A L M : ℝ), 0 ≤ A → 1 ≤ L → 1 ≤ M →
      ∀ (f g : ℝ → ℝ), ContDiff ℝ n f → ContDiff ℝ n g →
        (∀ x ∈ S, g x ∈ T) →
        (∀ j ≤ n, ∀ y ∈ T, |iteratedDeriv j f y| ≤ A * L ^ j) →
        (∀ j, 1 ≤ j → j ≤ n → ∀ x ∈ S, |iteratedDeriv j g x| ≤ M) →
        ∀ x ∈ S, |iteratedDeriv n (fun t => f (g t)) x| ≤ K * A * (L * M) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨1, one_pos, fun S T A L M hA hL hM f g _ _ hmaps hfb _ x hx => ?_⟩
      simpa using hfb 0 le_rfl (g x) (hmaps x hx)
    | succ m =>
      have hK_all : ∀ i ∈ Finset.range (m + 1), ∃ K : ℝ, 0 < K ∧
          ∀ (S T : Set ℝ) (A L M : ℝ), 0 ≤ A → 1 ≤ L → 1 ≤ M →
          ∀ (f g : ℝ → ℝ), ContDiff ℝ i f → ContDiff ℝ i g →
            (∀ x ∈ S, g x ∈ T) →
            (∀ j ≤ i, ∀ y ∈ T, |iteratedDeriv j f y| ≤ A * L ^ j) →
            (∀ j, 1 ≤ j → j ≤ i → ∀ x ∈ S, |iteratedDeriv j g x| ≤ M) →
            ∀ x ∈ S, |iteratedDeriv i (fun t => f (g t)) x| ≤ K * A * (L * M) ^ i :=
        fun i hi => ih i (Nat.lt_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      choose Kf hKf_pos hKf_bd using hK_all
      let K_tot : ℝ := ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * (if hi : i ∈ Finset.range (m + 1) then Kf i hi else 1)
      have hK_pos : 0 < K_tot := by
        have h0 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
        have hterm_pos : 0 < (m.choose 0 : ℝ) * (if hi : 0 ∈ Finset.range (m + 1) then Kf 0 hi else 1) := by
          simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, h0, ↓reduceDIte]
          exact hKf_pos 0 h0
        have hnn : ∀ i ∈ Finset.range (m + 1),
            0 ≤ (m.choose i : ℝ) * (if hi : i ∈ Finset.range (m + 1) then Kf i hi else 1) := by
          intro i hi
          simp only [hi, ↓reduceDIte]
          exact mul_nonneg (Nat.cast_nonneg _) (hKf_pos i hi).le
        exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnn h0)
      refine ⟨K_tot, hK_pos, fun S T A L M hA hL hM f g hf hg hmaps hfb hgb x hx => ?_⟩
      have hderiv_eq : deriv (fun t => f (g t)) = fun t => deriv f (g t) * deriv g t := by
        ext t
        have hdf := (hf.differentiable (by simp : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0) (g t)).hasDerivAt
        have hdg := (hg.differentiable (by simp : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0) t).hasDerivAt
        exact (hdf.comp t hdg).deriv
      have hdf_cd : ContDiff ℝ m (deriv f) := by
        have h1 : ContDiff ℝ ((m : ℕ) + 1 : ℕ) f := hf
        exact (contDiff_succ_iff_deriv.mp h1).2.2
      have hdg_cd : ContDiff ℝ m (deriv g) := by
        have h1 : ContDiff ℝ ((m : ℕ) + 1 : ℕ) g := hg
        exact (contDiff_succ_iff_deriv.mp h1).2.2
      have hcomp_cd : ContDiff ℝ m (fun t => deriv f (g t)) :=
        hdf_cd.comp (hg.of_le (by exact_mod_cast Nat.le_succ m))
      rw [iteratedDeriv_succ', hderiv_eq]
      change |iteratedDeriv m ((fun t => deriv f (g t)) * deriv g) x| ≤ _
      rw [iteratedDeriv_mul (hcomp_cd.contDiffAt.of_le le_rfl) (hdg_cd.contDiffAt.of_le le_rfl)]
      calc |∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * iteratedDeriv i (fun t => deriv f (g t)) x *
                iteratedDeriv (m - i) (deriv g) x|
          ≤ ∑ i ∈ Finset.range (m + 1),
              |(m.choose i : ℝ) * iteratedDeriv i (fun t => deriv f (g t)) x *
                iteratedDeriv (m - i) (deriv g) x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (m + 1),
              ((m.choose i : ℝ) * (if hi : i ∈ Finset.range (m + 1) then Kf i hi else 1)) *
                (A * (L * M) ^ (m + 1)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp only [hi, ↓reduceDIte]
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hdf_bd : ∀ j ≤ i, ∀ y ∈ T, |iteratedDeriv j (deriv f) y| ≤ (A * L) * L ^ j := by
              intro j hj y hy
              rw [← iteratedDeriv_succ']
              have h1 := hfb (j + 1) (by omega) y hy
              simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h1
            have h1 := hKf_bd i hi S T (A * L) L M (by positivity) hL hM (deriv f) g
              (hdf_cd.of_le (by exact_mod_cast hi_le))
              (hg.of_le (by exact_mod_cast (hi_le.trans (Nat.le_succ m))))
              hmaps hdf_bd (fun j hj1 hji => hgb j hj1 (by omega)) x hx
            have h2 : |iteratedDeriv (m - i) (deriv g) x| ≤ M := by
              rw [← iteratedDeriv_succ']
              exact hgb (m - i + 1) (by omega) (by omega) x hx
            have hLM1 : 1 ≤ L * M := by nlinarith
            have hpow_le : (L * M) ^ (i + 1) ≤ (L * M) ^ (m + 1) :=
              pow_le_pow_right₀ hLM1 (by omega)
            have hKf_nn : 0 ≤ Kf i hi := (hKf_pos i hi).le
            have hprod : |iteratedDeriv i (fun t => deriv f (g t)) x| *
                |iteratedDeriv (m - i) (deriv g) x| ≤ Kf i hi * (A * (L * M) ^ (m + 1)) := by
              calc _ ≤ (Kf i hi * (A * L) * (L * M) ^ i) * M :=
                    mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
                _ = Kf i hi * A * (L * M) ^ (i + 1) := by rw [pow_succ]; ring
                _ ≤ Kf i hi * A * (L * M) ^ (m + 1) :=
                    mul_le_mul_of_nonneg_left hpow_le (by positivity)
                _ = Kf i hi * (A * (L * M) ^ (m + 1)) := by ring
            have hc_nn : (0 : ℝ) ≤ (m.choose i : ℝ) := Nat.cast_nonneg _
            nlinarith
        _ = K_tot * A * (L * M) ^ (m + 1) := by
            rw [← Finset.sum_mul]; dsimp only [K_tot]; ring

/-! ### Section 3: Pure C8 Anisotropic 2D Fourier Decay -/

/-- Eightfold 1D integration by parts for a `C⁸` compactly supported function. -/
lemma integral_exp_mul_ibp_eight {h : ℝ → ℝ} {a b ξ : ℝ}
    (hab : a < b) (hξ : ξ ≠ 0) (hh : ContDiff ℝ 8 h)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc a b → h x = 0) :
    (∫ x : ℝ, (h x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (x : ℂ)))) =
      (1 / ((2 * Real.pi * Complex.I * (ξ : ℂ)) ^ 8)) *
        ∫ x : ℝ, ((iteratedDeriv 8 h x : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (x : ℂ))) := by
  have h4_1 : ContDiff ℝ 4 h := hh.of_le (by norm_num)
  have h4_2 : ContDiff ℝ 4 (iteratedDeriv 4 h) := by
    have h7 : ContDiff ℝ (7 : ℕ) (deriv h) := (contDiff_succ_iff_deriv.mp (hh : ContDiff ℝ ((7 : ℕ) + 1 : ℕ) h)).2.2
    have h6 : ContDiff ℝ (6 : ℕ) (deriv (deriv h)) := (contDiff_succ_iff_deriv.mp (h7 : ContDiff ℝ ((6 : ℕ) + 1 : ℕ) _)).2.2
    have h5 : ContDiff ℝ (5 : ℕ) (deriv (deriv (deriv h))) := (contDiff_succ_iff_deriv.mp (h6 : ContDiff ℝ ((5 : ℕ) + 1 : ℕ) _)).2.2
    have h4 : ContDiff ℝ (4 : ℕ) (deriv (deriv (deriv (deriv h)))) := (contDiff_succ_iff_deriv.mp (h5 : ContDiff ℝ ((4 : ℕ) + 1 : ℕ) _)).2.2
    have heq : iteratedDeriv 4 h = deriv (deriv (deriv (deriv h))) := by
      simp [iteratedDeriv_succ]
    rw [heq]; exact h4
  have hsupp4 : ∀ x : ℝ, x ∉ Set.Icc a b → iteratedDeriv 4 h x = 0 := by
    intro x hx
    have hout : x < a ∨ b < x := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hx; exact hx
    exact (contDiff_iteratedDeriv_zero_outside (n := 4) hab h4_1 hsupp 4 le_rfl).1 x hout
  rw [integral_exp_mul_ibp_four hab hξ h4_1 hsupp]
  rw [integral_exp_mul_ibp_four hab hξ h4_2 hsupp4]
  have h8 : iteratedDeriv 4 (iteratedDeriv 4 h) = iteratedDeriv 8 h := by
    simp [iteratedDeriv_succ]
  rw [h8]
  ring

/-- 1D order-8 Fourier decay bound for a `C⁸` function supported in `[a, b]`. -/
lemma norm_integral_exp_1d_decay8_le {h : ℝ → ℝ} {a b M0 M8 : ℝ}
    (hab : a < b) (hM0 : 0 ≤ M0) (hM8 : 0 ≤ M8)
    (hh : ContDiff ℝ 8 h)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc a b → h x = 0)
    (hb0 : ∀ x ∈ Set.Icc a b, |h x| ≤ M0)
    (hb8 : ∀ x ∈ Set.Icc a b, |iteratedDeriv 8 h x| ≤ M8) (ξ : ℝ) :
    ‖∫ x : ℝ, (h x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (x : ℂ)))‖ ≤
      128 * (M0 + M8 * (b - a) ^ 8) * (b - a) / (1 + |ξ| * (b - a)) ^ 8 := by
  set I := ‖∫ x : ℝ, (h x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (x : ℂ)))‖
  have hL : 0 < b - a := by linarith
  have h0 : I ≤ (b - a) * M0 := norm_integral_exp_1d_direct hab hM0 hsupp hb0 ξ
  have h8 : I * (|ξ| * (b - a)) ^ 8 ≤ (b - a) * (M8 * (b - a) ^ 8) := by
    by_cases hξ : ξ = 0
    · rw [hξ, abs_zero, zero_mul, zero_pow (by norm_num), mul_zero]; positivity
    · have hibp := integral_exp_mul_ibp_eight hab hξ hh hsupp
      have hsupp8 : ∀ x : ℝ, x ∉ Set.Icc a b → iteratedDeriv 8 h x = 0 := by
        intro x hx
        have hout : x < a ∨ b < x := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hx; exact hx
        exact (contDiff_iteratedDeriv_zero_outside (n := 8) hab hh hsupp 8 le_rfl).1 x hout
      have hdir8 := norm_integral_exp_1d_direct hab hM8 hsupp8 hb8 ξ
      have hden_norm : ‖(2 * Real.pi * Complex.I * (ξ : ℂ)) ^ 8‖ = (2 * Real.pi * |ξ|) ^ 8 := by
        rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have hI_le : I ≤ (b - a) * M8 / (2 * Real.pi * |ξ|) ^ 8 := by
        dsimp only [I]
        rw [hibp, norm_mul, norm_div, norm_one, hden_norm]
        calc (1 / (2 * Real.pi * |ξ|) ^ 8) * _
            ≤ (1 / (2 * Real.pi * |ξ|) ^ 8) * ((b - a) * M8) :=
              mul_le_mul_of_nonneg_left hdir8 (by positivity)
          _ = (b - a) * M8 / (2 * Real.pi * |ξ|) ^ 8 := by ring
      have h2pi8 : (1 : ℝ) ≤ (2 * Real.pi) ^ 8 :=
        one_le_pow₀ (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi)
      have hxi_pos : 0 < |ξ| := abs_pos.mpr hξ
      have hmul : I * (|ξ| * (b - a)) ^ 8 ≤
          ((b - a) * M8 / (2 * Real.pi * |ξ|) ^ 8) * (|ξ| * (b - a)) ^ 8 :=
        mul_le_mul_of_nonneg_right hI_le (by positivity)
      have hsimp : ((b - a) * M8 / (2 * Real.pi * |ξ|) ^ 8) * (|ξ| * (b - a)) ^ 8 =
          ((b - a) * (M8 * (b - a) ^ 8)) / (2 * Real.pi) ^ 8 := by
        rw [mul_pow, mul_pow]
        have hne : |ξ| ^ 8 ≠ 0 := pow_ne_zero 8 hxi_pos.ne'
        field_simp [hne]
      rw [hsimp] at hmul
      exact hmul.trans (div_le_self (by positivity) h2pi8)
  have hpow : (1 + |ξ| * (b - a)) ^ 8 ≤ 128 * (1 + (|ξ| * (b - a)) ^ 8) := by
    have ht : 0 ≤ |ξ| * (b - a) := by positivity
    have h2 : (1 + |ξ| * (b - a)) ^ 2 ≤ 2 * (1 + (|ξ| * (b - a)) ^ 2) := by
      nlinarith [sq_nonneg (1 - |ξ| * (b - a))]
    have h4 : (1 + |ξ| * (b - a)) ^ 4 ≤ 8 * (1 + (|ξ| * (b - a)) ^ 4) := by
      have ha : (1 + |ξ| * (b - a)) ^ 4 = ((1 + |ξ| * (b - a)) ^ 2) ^ 2 := by ring
      rw [ha]
      calc ((1 + |ξ| * (b - a)) ^ 2) ^ 2
          ≤ (2 * (1 + (|ξ| * (b - a)) ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        _ = 4 * (1 + (|ξ| * (b - a)) ^ 2) ^ 2 := by ring
        _ ≤ 4 * (2 * (1 + ((|ξ| * (b - a)) ^ 2) ^ 2)) := by
            nlinarith [sq_nonneg (1 - (|ξ| * (b - a)) ^ 2)]
        _ = 8 * (1 + (|ξ| * (b - a)) ^ 4) := by ring
    have ha : (1 + |ξ| * (b - a)) ^ 8 = ((1 + |ξ| * (b - a)) ^ 4) ^ 2 := by ring
    rw [ha]
    calc ((1 + |ξ| * (b - a)) ^ 4) ^ 2
        ≤ (8 * (1 + (|ξ| * (b - a)) ^ 4)) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      _ = 64 * (1 + (|ξ| * (b - a)) ^ 4) ^ 2 := by ring
      _ ≤ 64 * (2 * (1 + ((|ξ| * (b - a)) ^ 4) ^ 2)) := by
          nlinarith [sq_nonneg (1 - (|ξ| * (b - a)) ^ 4)]
      _ = 128 * (1 + (|ξ| * (b - a)) ^ 8) := by ring
  rw [le_div_iff₀ (by positivity)]
  calc I * (1 + |ξ| * (b - a)) ^ 8
      ≤ I * (128 * (1 + (|ξ| * (b - a)) ^ 8)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 128 * (I + I * (|ξ| * (b - a)) ^ 8) := by ring
    _ ≤ 128 * ((b - a) * M0 + (b - a) * (M8 * (b - a) ^ 8)) := by linarith
    _ = 128 * (M0 + M8 * (b - a) ^ 8) * (b - a) := by ring

/-- **Pure `C⁸` Anisotropic 2D Fourier Decay** (NO mixed derivatives required):
yields `I ≤ 100000 * C_0 * B * W / (1 + max (|ξ₁ + α_r * ξ₂| * B) (|ξ₂| * W)) ^ 8`,
giving full order-8 decay in the 1D dyadic shell `max (|ξ_v| * B, |ξ_u| * W)`. -/
theorem fourier2d_anisotropic_decay_c8_le
    (Φ : ℝ × ℝ → ℝ) (α_r B W C_0 : ℝ) (hB : 0 < B) (hW : 0 < W) (hC0 : 0 ≤ C_0)
    (hΦ_cont : Continuous Φ)
    (hsupp : ∀ v u : ℝ, (v ∉ Set.Icc 0 B ∨ u ∉ Set.Icc (-W) W) → Φ (v, α_r * v + u) = 0)
    (hreg_u : ∀ v : ℝ, ContDiff ℝ 8 (fun u => Φ (v, α_r * v + u)))
    (hreg_v : ∀ u : ℝ, ContDiff ℝ 8 (fun v => Φ (v, α_r * v + u)))
    (hbd00 : ∀ v u : ℝ, |Φ (v, α_r * v + u)| ≤ C_0)
    (hbd80 : ∀ v u : ℝ, |iteratedDeriv 8 (fun v' => Φ (v', α_r * v' + u)) v| ≤ C_0 / B ^ 8)
    (hbd08 : ∀ v u : ℝ, |iteratedDeriv 8 (fun u' => Φ (v, α_r * v + u')) u| ≤ C_0 / W ^ 8)
    (ξ₁ ξ₂ : ℝ) :
    ‖∫ x : ℝ, ∫ y : ℝ, (Φ (x, y) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((ξ₁ : ℂ) * (x : ℂ) + (ξ₂ : ℂ) * (y : ℂ))))‖ ≤
      100000 * C_0 * B * W / (1 + max (|ξ₁ + α_r * ξ₂| * B) (|ξ₂| * W)) ^ 8 := by
  set ξ_v : ℝ := ξ₁ + α_r * ξ₂
  set ξ_u : ℝ := ξ₂
  set I := ‖∫ x : ℝ, ∫ y : ℝ, (Φ (x, y) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (((ξ₁ : ℂ) * (x : ℂ) + (ξ₂ : ℂ) * (y : ℂ))))‖
  have hshear_cont : Continuous (fun p : ℝ × ℝ => Φ (p.1, α_r * p.1 + p.2)) :=
    hΦ_cont.comp (continuous_fst.prodMk ((continuous_const.mul continuous_fst).add continuous_snd))
  have hI_eq : I = ‖∫ v : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ)))) *
      ∫ u : ℝ, (Φ (v, α_r * v + u) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ))))‖ := by
    dsimp only [I, ξ_v, ξ_u]; rw [fourier2d_shear_eq]
  have hIu : I ≤ 100000 * C_0 * B * W / (1 + |ξ_u| * W) ^ 8 := by
    rw [hI_eq]
    have hM := norm_integral_exp_outer_le (a := 0) (b := B) (ξ := ξ_v) hB.le
      (F := fun v => ∫ u : ℝ, (Φ (v, α_r * v + u) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ)))))
      (M := 128 * (C_0 + (C_0 / W ^ 8) * (2 * W) ^ 8) * (2 * W) / (1 + |ξ_u| * (2 * W)) ^ 8)
      (fun v hv => MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun u => by
        simp [hsupp v u (Or.inl hv)])))
      (fun v _ => by
        have hd := norm_integral_exp_1d_decay8_le (a := -W) (b := W) (by linarith) hC0 (by positivity)
          (hreg_u v) (fun u hu => hsupp v u (Or.inr hu)) (fun u _ => hbd00 v u) (fun u _ => hbd08 v u) ξ_u
        simpa [show W - -W = 2 * W by ring] using hd)
    rw [sub_zero] at hM
    have hle_den : (1 + |ξ_u| * W) ^ 8 ≤ (1 + |ξ_u| * (2 * W)) ^ 8 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg ξ_u]) 8
    have hnum_eq : B * (128 * (C_0 + (C_0 / W ^ 8) * (2 * W) ^ 8) * (2 * W)) = 65792 * C_0 * B * W := by
      rw [mul_pow]; field_simp [hW.ne']; ring
    have hnn : 0 ≤ C_0 * B * W := by positivity
    calc _ ≤ B * (128 * (C_0 + (C_0 / W ^ 8) * (2 * W) ^ 8) * (2 * W) / (1 + |ξ_u| * (2 * W)) ^ 8) := hM
      _ = 65792 * C_0 * B * W / (1 + |ξ_u| * (2 * W)) ^ 8 := by rw [← mul_div_assoc, hnum_eq]
      _ ≤ 65792 * C_0 * B * W / (1 + |ξ_u| * W) ^ 8 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hle_den
      _ ≤ 100000 * C_0 * B * W / (1 + |ξ_u| * W) ^ 8 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hIv : I ≤ 100000 * C_0 * B * W / (1 + |ξ_v| * B) ^ 8 := by
    rw [hI_eq, fourier2d_swap_rect (g := fun p => Φ (p.1, α_r * p.1 + p.2)) hshear_cont hsupp ξ_v ξ_u]
    have hM := norm_integral_exp_outer_le (a := -W) (b := W) (ξ := ξ_u) (by linarith)
      (F := fun u => ∫ v : ℝ, (Φ (v, α_r * v + u) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ)))))
      (M := 128 * (C_0 + (C_0 / B ^ 8) * B ^ 8) * B / (1 + |ξ_v| * B) ^ 8)
      (fun u hu => MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun v => by
        simp [hsupp v u (Or.inr hu)])))
      (fun u _ => by
        have hd := norm_integral_exp_1d_decay8_le (a := 0) (b := B) hB hC0 (by positivity)
          (hreg_v u) (fun v hv => hsupp v u (Or.inl hv)) (fun v _ => hbd00 v u) (fun v _ => hbd80 v u) ξ_v
        simpa using hd)
    rw [show W - -W = 2 * W by ring] at hM
    have hnum_eq : 2 * W * (128 * (C_0 + (C_0 / B ^ 8) * B ^ 8) * B) = 512 * C_0 * B * W := by
      field_simp [hB.ne']; ring
    have hnn : 0 ≤ C_0 * B * W := by positivity
    calc _ ≤ 2 * W * (128 * (C_0 + (C_0 / B ^ 8) * B ^ 8) * B / (1 + |ξ_v| * B) ^ 8) := hM
      _ = 512 * C_0 * B * W / (1 + |ξ_v| * B) ^ 8 := by rw [← mul_div_assoc, hnum_eq]
      _ ≤ 100000 * C_0 * B * W / (1 + |ξ_v| * B) ^ 8 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
  rcases le_total (|ξ_v| * B) (|ξ_u| * W) with hle | hge
  · rwa [max_eq_right hle]
  · rwa [max_eq_left hge]

/-! ### Section 4: Smooth `S₂` Test Functions `s2PhiLo / s2PhiHi`, Support, and Uniform `C⁸` Bounds -/

/-- Continuous inversion map `(b₁, b₂) ↦ (w_re, w_im)` satisfying `(w * z_j).im = 4 ^ k * b_j ^ 2`. -/
noncomputable def wMap (k : ℕ) (z₁ z₂ : GaussianInt) (p : ℝ × ℝ) : ℝ × ℝ :=
  let Δ : ℝ := (gCross z₁ z₂ : ℝ)
  (((4 ^ k : ℝ) / Δ) * (p.2 ^ 2 * (z₁.re : ℝ) - p.1 ^ 2 * (z₂.re : ℝ)),
   ((4 ^ k : ℝ) / Δ) * (p.1 ^ 2 * (z₂.im : ℝ) - p.2 ^ 2 * (z₁.im : ℝ)))

lemma wMap_im_mul_z1 {k : ℕ} {z₁ z₂ : GaussianInt} (hΔ : gCross z₁ z₂ ≠ 0) (p : ℝ × ℝ) :
    (wMap k z₁ z₂ p).1 * (z₁.im : ℝ) + (wMap k z₁ z₂ p).2 * (z₁.re : ℝ) = (4 ^ k : ℝ) * p.1 ^ 2 := by
  unfold wMap
  have hΔR : (gCross z₁ z₂ : ℝ) ≠ 0 := by exact_mod_cast hΔ
  have hcr : (gCross z₁ z₂ : ℝ) = (z₁.re : ℝ) * (z₂.im : ℝ) - (z₁.im : ℝ) * (z₂.re : ℝ) := by
    unfold gCross; push_cast; rfl
  field_simp [hΔR]
  rw [hcr]; ring

lemma wMap_im_mul_z2 {k : ℕ} {z₁ z₂ : GaussianInt} (hΔ : gCross z₁ z₂ ≠ 0) (p : ℝ × ℝ) :
    (wMap k z₁ z₂ p).1 * (z₂.im : ℝ) + (wMap k z₁ z₂ p).2 * (z₂.re : ℝ) = (4 ^ k : ℝ) * p.2 ^ 2 := by
  unfold wMap
  have hΔR : (gCross z₁ z₂ : ℝ) ≠ 0 := by exact_mod_cast hΔ
  have hcr : (gCross z₁ z₂ : ℝ) = (z₁.re : ℝ) * (z₂.im : ℝ) - (z₁.im : ℝ) * (z₂.re : ℝ) := by
    unfold gCross; push_cast; rfl
  field_simp [hΔR]
  rw [hcr]; ring

lemma wMap_norm_sq_mul_z1 {k : ℕ} {z₁ z₂ : GaussianInt} (hΔ : gCross z₁ z₂ ≠ 0) (p : ℝ × ℝ) :
    ((wMap k z₁ z₂ p).1 * (z₁.re : ℝ) - (wMap k z₁ z₂ p).2 * (z₁.im : ℝ)) ^ 2 +
      ((4 ^ k : ℝ) * p.1 ^ 2) ^ 2 =
    ((wMap k z₁ z₂ p).1 ^ 2 + (wMap k z₁ z₂ p).2 ^ 2) * (z₁.norm : ℝ) := by
  rw [← wMap_im_mul_z1 hΔ p]
  have hn : (z₁.norm : ℝ) = (z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2 := by rw [gnorm_eq]; push_cast; ring
  rw [hn]; ring

lemma wMap_norm_sq_mul_z2 {k : ℕ} {z₁ z₂ : GaussianInt} (hΔ : gCross z₁ z₂ ≠ 0) (p : ℝ × ℝ) :
    ((wMap k z₁ z₂ p).1 * (z₂.re : ℝ) - (wMap k z₁ z₂ p).2 * (z₂.im : ℝ)) ^ 2 +
      ((4 ^ k : ℝ) * p.2 ^ 2) ^ 2 =
    ((wMap k z₁ z₂ p).1 ^ 2 + (wMap k z₁ z₂ p).2 ^ 2) * (z₂.norm : ℝ) := by
  rw [← wMap_im_mul_z2 hΔ p]
  have hn : (z₂.norm : ℝ) = (z₂.re : ℝ) ^ 2 + (z₂.im : ℝ) ^ 2 := by rw [gnorm_eq]; push_cast; ring
  rw [hn]; ring

/-- Lower smooth `C^∞` test function in `(b₁, b₂)` space for `subPairS2`. -/
noncomputable def s2PhiLo (k : ℕ) (M₀ M₁ : ℕ) (δ_ang η : ℝ) (z₁ z₂ : GaussianInt) (p : ℝ × ℝ) : ℝ :=
  let w := wMap k z₁ z₂ p
  let wn := w.1 ^ 2 + w.2 ^ 2
  let t := wn / (M₁ : ℝ)
  let invR := safeInvSqrt t / Real.sqrt (M₁ : ℝ)
  let c₁ := (w.1 * (z₁.re : ℝ) - w.2 * (z₁.im : ℝ)) * invR / Real.sqrt (z₁.norm : ℝ)
  let s₁ := ((4 ^ k : ℝ) * p.1 ^ 2) * invR / Real.sqrt (z₁.norm : ℝ)
  let c₂ := (w.1 * (z₂.re : ℝ) - w.2 * (z₂.im : ℝ)) * invR / Real.sqrt (z₂.norm : ℝ)
  let s₂ := ((4 ^ k : ℝ) * p.2 ^ 2) * invR / Real.sqrt (z₂.norm : ℝ)
  let B_min := Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₁.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
  let B_min2 := Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₂.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
  radCinfLo (M₀ : ℝ) (M₁ : ℝ) η wn *
    angCinfLo η δ_ang c₁ s₁ * angCinfLo η δ_ang c₂ s₂ *
    stepInf (p.1 / B_min) * stepInf (p.2 / B_min2)

/-- Upper smooth `C^∞` test function in `(b₁, b₂)` space for `subPairS2`. -/
noncomputable def s2PhiHi (k : ℕ) (M₀ M₁ : ℕ) (δ_ang η : ℝ) (z₁ z₂ : GaussianInt) (p : ℝ × ℝ) : ℝ :=
  let w := wMap k z₁ z₂ p
  let wn := w.1 ^ 2 + w.2 ^ 2
  let t := wn / (M₁ : ℝ)
  let invR := safeInvSqrt t / Real.sqrt (M₁ : ℝ)
  let c₁ := (w.1 * (z₁.re : ℝ) - w.2 * (z₁.im : ℝ)) * invR / Real.sqrt (z₁.norm : ℝ)
  let s₁ := ((4 ^ k : ℝ) * p.1 ^ 2) * invR / Real.sqrt (z₁.norm : ℝ)
  let c₂ := (w.1 * (z₂.re : ℝ) - w.2 * (z₂.im : ℝ)) * invR / Real.sqrt (z₂.norm : ℝ)
  let s₂ := ((4 ^ k : ℝ) * p.2 ^ 2) * invR / Real.sqrt (z₂.norm : ℝ)
  let B_min := Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₁.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
  let B_min2 := Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₂.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
  radCinfHi (M₀ : ℝ) (M₁ : ℝ) η wn *
    angCinfHi η δ_ang c₁ s₁ * angCinfHi η δ_ang c₂ s₂ *
    stepInf (p.1 / B_min) * stepInf (p.2 / B_min2)

lemma s2PhiLo_contDiff (n : ℕ∞) (k M₀ M₁ : ℕ) (δ_ang η : ℝ) (z₁ z₂ : GaussianInt) :
    ContDiff ℝ n (s2PhiLo k M₀ M₁ δ_ang η z₁ z₂) := by
  unfold s2PhiLo wMap angCinfLo radCinfLo
  have hw1 : ContDiff ℝ n (fun p : ℝ × ℝ =>
      ((4 ^ k : ℝ) / (gCross z₁ z₂ : ℝ)) * (p.2 ^ 2 * (z₁.re : ℝ) - p.1 ^ 2 * (z₂.re : ℝ))) := by fun_prop
  have hw2 : ContDiff ℝ n (fun p : ℝ × ℝ =>
      ((4 ^ k : ℝ) / (gCross z₁ z₂ : ℝ)) * (p.1 ^ 2 * (z₂.im : ℝ) - p.2 ^ 2 * (z₁.im : ℝ))) := by fun_prop
  have hwn := (hw1.pow 2).add (hw2.pow 2)
  have hinvR := ((safeInvSqrt_contDiff n).comp (hwn.div_const (M₁ : ℝ))).div_const (Real.sqrt (M₁ : ℝ))
  have hc1 := (((hw1.mul (contDiff_const (c := (z₁.re : ℝ)))).sub
    (hw2.mul (contDiff_const (c := (z₁.im : ℝ))))).mul hinvR).div_const (Real.sqrt (z₁.norm : ℝ))
  have hs1 := (((contDiff_const (c := (4 ^ k : ℝ))).mul (contDiff_fst.pow 2)).mul hinvR).div_const (Real.sqrt (z₁.norm : ℝ))
  have hc2 := (((hw1.mul (contDiff_const (c := (z₂.re : ℝ)))).sub
    (hw2.mul (contDiff_const (c := (z₂.im : ℝ))))).mul hinvR).div_const (Real.sqrt (z₂.norm : ℝ))
  have hs2 := (((contDiff_const (c := (4 ^ k : ℝ))).mul (contDiff_snd.pow 2)).mul hinvR).div_const (Real.sqrt (z₂.norm : ℝ))
  have hrad := ((stepCinfLo_contDiff n η).comp ((hwn.sub (contDiff_const (c := (M₀ : ℝ) / 2))).div_const ((M₀ : ℝ) / 2))).mul
    ((stepCinfLo_contDiff n η).comp (((contDiff_const (c := 2 * (M₁ : ℝ))).sub hwn).div_const (M₁ : ℝ)))
  have ha1 := ((stepInf_contDiff n).comp (hc1.div_const η)).mul
    ((stepInf_contDiff n).comp ((hs1.sub (contDiff_const (c := δ_ang))).div_const η))
  have ha2 := ((stepInf_contDiff n).comp (hc2.div_const η)).mul
    ((stepInf_contDiff n).comp ((hs2.sub (contDiff_const (c := δ_ang))).div_const η))
  have hq1 := (stepInf_contDiff n).comp ((contDiff_fst : ContDiff ℝ n (fun p : ℝ × ℝ => p.1)).div_const
    (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₁.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)))
  have hq2 := (stepInf_contDiff n).comp ((contDiff_snd : ContDiff ℝ n (fun p : ℝ × ℝ => p.2)).div_const
    (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₂.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)))
  exact (((hrad.mul ha1).mul ha2).mul hq1).mul hq2

lemma s2PhiHi_contDiff (n : ℕ∞) (k M₀ M₁ : ℕ) (δ_ang η : ℝ) (z₁ z₂ : GaussianInt) :
    ContDiff ℝ n (s2PhiHi k M₀ M₁ δ_ang η z₁ z₂) := by
  unfold s2PhiHi wMap angCinfHi radCinfHi
  have hw1 : ContDiff ℝ n (fun p : ℝ × ℝ =>
      ((4 ^ k : ℝ) / (gCross z₁ z₂ : ℝ)) * (p.2 ^ 2 * (z₁.re : ℝ) - p.1 ^ 2 * (z₂.re : ℝ))) := by fun_prop
  have hw2 : ContDiff ℝ n (fun p : ℝ × ℝ =>
      ((4 ^ k : ℝ) / (gCross z₁ z₂ : ℝ)) * (p.1 ^ 2 * (z₂.im : ℝ) - p.2 ^ 2 * (z₁.im : ℝ))) := by fun_prop
  have hwn := (hw1.pow 2).add (hw2.pow 2)
  have hinvR := ((safeInvSqrt_contDiff n).comp (hwn.div_const (M₁ : ℝ))).div_const (Real.sqrt (M₁ : ℝ))
  have hc1 := (((hw1.mul (contDiff_const (c := (z₁.re : ℝ)))).sub
    (hw2.mul (contDiff_const (c := (z₁.im : ℝ))))).mul hinvR).div_const (Real.sqrt (z₁.norm : ℝ))
  have hs1 := (((contDiff_const (c := (4 ^ k : ℝ))).mul (contDiff_fst.pow 2)).mul hinvR).div_const (Real.sqrt (z₁.norm : ℝ))
  have hc2 := (((hw1.mul (contDiff_const (c := (z₂.re : ℝ)))).sub
    (hw2.mul (contDiff_const (c := (z₂.im : ℝ))))).mul hinvR).div_const (Real.sqrt (z₂.norm : ℝ))
  have hs2 := (((contDiff_const (c := (4 ^ k : ℝ))).mul (contDiff_snd.pow 2)).mul hinvR).div_const (Real.sqrt (z₂.norm : ℝ))
  have hrad := ((stepCinfHi_contDiff n η).comp ((hwn.sub (contDiff_const (c := (M₀ : ℝ) / 2))).div_const ((M₀ : ℝ) / 2))).mul
    ((stepCinfHi_contDiff n η).comp (((contDiff_const (c := 2 * (M₁ : ℝ))).sub hwn).div_const (M₁ : ℝ)))
  have ha1 := ((stepInf_contDiff n).comp ((hc1.add (contDiff_const (c := η))).div_const η)).mul
    ((stepInf_contDiff n).comp ((hs1.sub (contDiff_const (c := δ_ang - η))).div_const η))
  have ha2 := ((stepInf_contDiff n).comp ((hc2.add (contDiff_const (c := η))).div_const η)).mul
    ((stepInf_contDiff n).comp ((hs2.sub (contDiff_const (c := δ_ang - η))).div_const η))
  have hq1 := (stepInf_contDiff n).comp ((contDiff_fst : ContDiff ℝ n (fun p : ℝ × ℝ => p.1)).div_const
    (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₁.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)))
  have hq2 := (stepInf_contDiff n).comp ((contDiff_snd : ContDiff ℝ n (fun p : ℝ × ℝ => p.2)).div_const
    (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₂.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)))
  exact (((hrad.mul ha1).mul ha2).mul hq1).mul hq2

lemma s2PhiLo_nonneg {k M₀ M₁ : ℕ} {δ_ang η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8)
    (z₁ z₂ : GaussianInt) (p : ℝ × ℝ) :
    0 ≤ s2PhiLo k M₀ M₁ δ_ang η z₁ z₂ p := by
  unfold s2PhiLo radCinfLo
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (stepCinfLo_nonneg hη hη8 _) (stepCinfLo_nonneg hη hη8 _))
    (angCinfLo_nonneg _ _ _ _)) (angCinfLo_nonneg _ _ _ _)) (stepInf_nonneg _)) (stepInf_nonneg _)

lemma s2PhiHi_nonneg {k M₀ M₁ : ℕ} {δ_ang η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8)
    (z₁ z₂ : GaussianInt) (p : ℝ × ℝ) :
    0 ≤ s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ p := by
  unfold s2PhiHi radCinfHi
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (stepCinfHi_nonneg hη hη8 _) (stepCinfHi_nonneg hη hη8 _))
    (angCinfHi_nonneg _ _ _ _)) (angCinfHi_nonneg _ _ _ _)) (stepInf_nonneg _)) (stepInf_nonneg _)

private lemma mul_le_one_of_le_one {a b : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_mul ha1 hb1 hb0 zero_le_one).trans_eq (one_mul 1)

lemma s2PhiHi_le_one {k M₀ M₁ : ℕ} {δ_ang η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8)
    (z₁ z₂ : GaussianInt) (p : ℝ × ℝ) :
    s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ p ≤ 1 := by
  unfold s2PhiHi radCinfHi
  dsimp only
  refine mul_le_one_of_le_one (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (stepCinfHi_nonneg hη hη8 _) (stepCinfHi_nonneg hη hη8 _))
    (angCinfHi_nonneg _ _ _ _)) (angCinfHi_nonneg _ _ _ _)) (stepInf_nonneg _)) ?_
    (stepInf_nonneg _) (stepInf_le_one _)
  refine mul_le_one_of_le_one (mul_nonneg (mul_nonneg
    (mul_nonneg (stepCinfHi_nonneg hη hη8 _) (stepCinfHi_nonneg hη hη8 _))
    (angCinfHi_nonneg _ _ _ _)) (angCinfHi_nonneg _ _ _ _)) ?_
    (stepInf_nonneg _) (stepInf_le_one _)
  refine mul_le_one_of_le_one (mul_nonneg
    (mul_nonneg (stepCinfHi_nonneg hη hη8 _) (stepCinfHi_nonneg hη hη8 _))
    (angCinfHi_nonneg _ _ _ _)) ?_
    (angCinfHi_nonneg _ _ _ _) (angCinfHi_le_one _ _ _ _)
  refine mul_le_one_of_le_one
    (mul_nonneg (stepCinfHi_nonneg hη hη8 _) (stepCinfHi_nonneg hη hη8 _)) ?_
    (angCinfHi_nonneg _ _ _ _) (angCinfHi_le_one _ _ _ _)
  exact mul_le_one_of_le_one (stepCinfHi_nonneg hη hη8 _) (stepCinfHi_le_one hη hη8 _)
    (stepCinfHi_nonneg hη hη8 _) (stepCinfHi_le_one hη hη8 _)

lemma s2PhiLo_le_one {k M₀ M₁ : ℕ} {δ_ang η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8)
    (z₁ z₂ : GaussianInt) (p : ℝ × ℝ) :
    s2PhiLo k M₀ M₁ δ_ang η z₁ z₂ p ≤ 1 := by
  unfold s2PhiLo radCinfLo
  dsimp only
  have hsle : ∀ u, stepCinfLo η u ≤ 1 := fun u =>
    (stepCinfLo_le_smoothStep hη hη8 u).trans (smoothStep_le_one u)
  refine mul_le_one_of_le_one (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (stepCinfLo_nonneg hη hη8 _) (stepCinfLo_nonneg hη hη8 _))
    (angCinfLo_nonneg _ _ _ _)) (angCinfLo_nonneg _ _ _ _)) (stepInf_nonneg _)) ?_
    (stepInf_nonneg _) (stepInf_le_one _)
  refine mul_le_one_of_le_one (mul_nonneg (mul_nonneg
    (mul_nonneg (stepCinfLo_nonneg hη hη8 _) (stepCinfLo_nonneg hη hη8 _))
    (angCinfLo_nonneg _ _ _ _)) (angCinfLo_nonneg _ _ _ _)) ?_
    (stepInf_nonneg _) (stepInf_le_one _)
  refine mul_le_one_of_le_one (mul_nonneg
    (mul_nonneg (stepCinfLo_nonneg hη hη8 _) (stepCinfLo_nonneg hη hη8 _))
    (angCinfLo_nonneg _ _ _ _)) ?_
    (angCinfLo_nonneg _ _ _ _) (angCinfLo_le_one _ _ _ _)
  refine mul_le_one_of_le_one
    (mul_nonneg (stepCinfLo_nonneg hη hη8 _) (stepCinfLo_nonneg hη hη8 _)) ?_
    (angCinfLo_nonneg _ _ _ _) (angCinfLo_le_one _ _ _ _)
  exact mul_le_one_of_le_one (stepCinfLo_nonneg hη hη8 _) (hsle _)
    (stepCinfLo_nonneg hη hη8 _) (hsle _)

/-- Pointwise sandwich for integer points `(b₁, b₂) ∈ ℕ × ℕ` with `w = wMap k z₁ z₂ (b₁, b₂) ∈ ℤ[i]`. -/
lemma s2Phi_sandwich_of_gint {k M₀ M₁ : ℕ} {δ_ang η : ℝ}
    (hM₀ : 1 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {z₁ z₂ w : GaussianInt} (hz₁ : 0 < z₁.norm) (hz₂ : 0 < z₂.norm) (hΔ : gCross z₁ z₂ ≠ 0)
    {b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hw_re : (w.re : ℝ) = (wMap k z₁ z₂ ((b₁ : ℝ), (b₂ : ℝ))).1)
    (hw_im : (w.im : ℝ) = (wMap k z₁ z₂ ((b₁ : ℝ), (b₂ : ℝ))).2) :
    s2PhiLo k M₀ M₁ δ_ang η z₁ z₂ ((b₁ : ℝ), (b₂ : ℝ)) ≤
      (radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
        if (1 ≤ (w * z₁).re ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
           (1 ≤ (w * z₂).re ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ))
        then (1 : ℝ) else 0) ∧
    (radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
        if (1 ≤ (w * z₁).re ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
           (1 ≤ (w * z₂).re ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ))
        then (1 : ℝ) else 0) ≤
      s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ ((b₁ : ℝ), (b₂ : ℝ)) := by
  have hη8 : η ≤ 1 / 8 := by linarith
  have hM₀R : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (hM₀.trans hM₀₁)
  have hM₀₁R : (M₀ : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₀₁
  have hM₁2R : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁2
  have hz₁R : (0 : ℝ) < (z₁.norm : ℝ) := by exact_mod_cast hz₁
  have hz₂R : (0 : ℝ) < (z₂.norm : ℝ) := by exact_mod_cast hz₂
  have hwn_eq : (wMap k z₁ z₂ ((b₁ : ℝ), (b₂ : ℝ))).1 ^ 2 +
      (wMap k z₁ z₂ ((b₁ : ℝ), (b₂ : ℝ))).2 ^ 2 = (w.norm : ℝ) := by
    rw [← hw_re, ← hw_im, gnorm_eq]; push_cast; ring
  have hwz1_re : (wMap k z₁ z₂ ((b₁ : ℝ), (b₂ : ℝ))).1 * (z₁.re : ℝ) -
      (wMap k z₁ z₂ ((b₁ : ℝ), (b₂ : ℝ))).2 * (z₁.im : ℝ) = ((w * z₁).re : ℝ) := by
    rw [← hw_re, ← hw_im, gmul_re]; push_cast; ring
  have hwz2_re : (wMap k z₁ z₂ ((b₁ : ℝ), (b₂ : ℝ))).1 * (z₂.re : ℝ) -
      (wMap k z₁ z₂ ((b₁ : ℝ), (b₂ : ℝ))).2 * (z₂.im : ℝ) = ((w * z₂).re : ℝ) := by
    rw [← hw_re, ← hw_im, gmul_re]; push_cast; ring
  have hwz1_im : (4 ^ k : ℝ) * (b₁ : ℝ) ^ 2 = ((w * z₁).im : ℝ) := by
    have h1 := wMap_im_mul_z1 (k := k) hΔ ((b₁ : ℝ), (b₂ : ℝ))
    rw [← hw_re, ← hw_im] at h1
    rw [← h1, gmul_im]; push_cast; ring
  have hwz2_im : (4 ^ k : ℝ) * (b₂ : ℝ) ^ 2 = ((w * z₂).im : ℝ) := by
    have h2 := wMap_im_mul_z2 (k := k) hΔ ((b₁ : ℝ), (b₂ : ℝ))
    rw [← hw_re, ← hw_im] at h2
    rw [← h2, gmul_im]; push_cast; ring
  have hwn_z1 : ((w * z₁).norm : ℝ) = (w.norm : ℝ) * (z₁.norm : ℝ) := by
    rw [Zsqrtd.norm_mul]; push_cast; rfl
  have hwn_z2 : ((w * z₂).norm : ℝ) = (w.norm : ℝ) * (z₂.norm : ℝ) := by
    rw [Zsqrtd.norm_mul]; push_cast; rfl
  -- Handle `w.norm ≤ M₀ / 2` first (both `radBump` and `radCinfLo` vanish!)
  by_cases hwn_lo : (w.norm : ℝ) ≤ (M₀ : ℝ) / 2
  · have hrb0 : radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) = 0 := radBump_eq_zero_of_le hwn_lo
    have hrlo0 : radCinfLo (M₀ : ℝ) (M₁ : ℝ) η (w.norm : ℝ) = 0 := by
      unfold radCinfLo
      rw [stepCinfLo_eq_zero_of_le hη (by rw [div_le_iff₀ (by positivity)]; nlinarith), zero_mul]
    rw [hrb0, zero_mul]
    refine ⟨?_, s2PhiHi_nonneg hη hη8 z₁ z₂ _⟩
    unfold s2PhiLo
    dsimp only
    rw [hwn_eq, hrlo0]; simp
  · push Not at hwn_lo
    have hwn_pos : (0 : ℝ) < (w.norm : ℝ) := by linarith
    have ht_ge : (1 : ℝ) / 8 ≤ (w.norm : ℝ) / (M₁ : ℝ) := by
      rw [le_div_iff₀ hM₁R]; linarith
    have hinvR_eq : safeInvSqrt ((w.norm : ℝ) / (M₁ : ℝ)) / Real.sqrt (M₁ : ℝ) =
        (Real.sqrt (w.norm : ℝ))⁻¹ := by
      rw [safeInvSqrt_eq_of_ge ht_ge, Real.sqrt_div hwn_pos.le]
      have h1 : Real.sqrt (M₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₁R).ne'
      have h2 : Real.sqrt (w.norm : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hwn_pos).ne'
      field_simp [h1, h2]
    have hsqrt1 : Real.sqrt ((w * z₁).norm : ℝ) = Real.sqrt (w.norm : ℝ) * Real.sqrt (z₁.norm : ℝ) := by
      rw [hwn_z1, Real.sqrt_mul hwn_pos.le]
    have hsqrt2 : Real.sqrt ((w * z₂).norm : ℝ) = Real.sqrt (w.norm : ℝ) * Real.sqrt (z₂.norm : ℝ) := by
      rw [hwn_z2, Real.sqrt_mul hwn_pos.le]
    have hden1 : 0 < Real.sqrt (w.norm : ℝ) * Real.sqrt (z₁.norm : ℝ) := by positivity
    have hden2 : 0 < Real.sqrt (w.norm : ℝ) * Real.sqrt (z₂.norm : ℝ) := by positivity
    have hc1_iff : 0 < ((w * z₁).re : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₁.norm : ℝ) ↔
        1 ≤ (w * z₁).re := by
      have h1 : ((w * z₁).re : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₁.norm : ℝ) =
          ((w * z₁).re : ℝ) / (Real.sqrt (w.norm : ℝ) * Real.sqrt (z₁.norm : ℝ)) := by ring
      rw [h1, div_pos_iff_of_pos_right hden1]
      constructor
      · intro h
        have h0 : (0 : ℤ) < (w * z₁).re := by exact_mod_cast h
        omega
      · intro h; exact_mod_cast (by omega : (0 : ℤ) < (w * z₁).re)
    have hc2_iff : 0 < ((w * z₂).re : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₂.norm : ℝ) ↔
        1 ≤ (w * z₂).re := by
      have h1 : ((w * z₂).re : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₂.norm : ℝ) =
          ((w * z₂).re : ℝ) / (Real.sqrt (w.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) := by ring
      rw [h1, div_pos_iff_of_pos_right hden2]
      constructor
      · intro h
        have h0 : (0 : ℤ) < (w * z₂).re := by exact_mod_cast h
        omega
      · intro h; exact_mod_cast (by omega : (0 : ℤ) < (w * z₂).re)
    have hs1_iff : δ_ang ≤ ((w * z₁).im : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₁.norm : ℝ) ↔
        δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ) := by
      have h1 : ((w * z₁).im : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₁.norm : ℝ) =
          ((w * z₁).im : ℝ) / (Real.sqrt (w.norm : ℝ) * Real.sqrt (z₁.norm : ℝ)) := by ring
      rw [h1, le_div_iff₀ hden1, hsqrt1]
    have hs2_iff : δ_ang ≤ ((w * z₂).im : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₂.norm : ℝ) ↔
        δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ) := by
      have h1 : ((w * z₂).im : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₂.norm : ℝ) =
          ((w * z₂).im : ℝ) / (Real.sqrt (w.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) := by ring
      rw [h1, le_div_iff₀ hden2, hsqrt2]
    constructor
    · -- Lower bound: `s2PhiLo ≤ radBump * indicator`
      unfold s2PhiLo
      dsimp only
      rw [hwn_eq, hinvR_eq, hwz1_re, hwz2_re, hwz1_im, hwz2_im]
      have hrad := radCinfLo_le_radBump hM₀R hM₀₁R hη hη8 (t := (w.norm : ℝ))
      have ha1 := angCinfLo_le_indicator (η := η) (δ_ang := δ_ang)
        (c := ((w * z₁).re : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₁.norm : ℝ))
        (s := ((w * z₁).im : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₁.norm : ℝ)) hη
      have ha2 := angCinfLo_le_indicator (η := η) (δ_ang := δ_ang)
        (c := ((w * z₂).re : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₂.norm : ℝ))
        (s := ((w * z₂).im : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₂.norm : ℝ)) hη
      simp only [hc1_iff, hs1_iff, hc2_iff, hs2_iff] at ha1 ha2
      have hq1 := stepInf_le_one ((b₁ : ℝ) /
        (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₁.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)))
      have hq2 := stepInf_le_one ((b₂ : ℝ) /
        (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₂.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)))
      split_ifs with hall
      · rcases hall with ⟨h1, h2⟩
        rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim)] at ha1
        rw [ite_eq_left_iff.mpr (fun hn => (hn h2).elim)] at ha2
        have hrad_nn : 0 ≤ radCinfLo (M₀ : ℝ) (M₁ : ℝ) η (w.norm : ℝ) := by
          unfold radCinfLo; exact mul_nonneg (stepCinfLo_nonneg hη hη8 _) (stepCinfLo_nonneg hη hη8 _)
        have hm1 : radCinfLo (M₀ : ℝ) (M₁ : ℝ) η (w.norm : ℝ) *
            angCinfLo η δ_ang
              (((w * z₁).re : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₁.norm : ℝ))
              (((w * z₁).im : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₁.norm : ℝ)) ≤
            radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) :=
          (mul_le_mul hrad ha1 (angCinfLo_nonneg _ _ _ _) (radBump_nonneg _ _ _)).trans_eq (mul_one _)
        have hm2 : radCinfLo (M₀ : ℝ) (M₁ : ℝ) η (w.norm : ℝ) *
            angCinfLo η δ_ang
              (((w * z₁).re : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₁.norm : ℝ))
              (((w * z₁).im : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₁.norm : ℝ)) *
            angCinfLo η δ_ang
              (((w * z₂).re : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₂.norm : ℝ))
              (((w * z₂).im : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₂.norm : ℝ)) ≤
            radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) :=
          (mul_le_mul hm1 ha2 (angCinfLo_nonneg _ _ _ _) (radBump_nonneg _ _ _)).trans_eq (mul_one _)
        have hnn123 : 0 ≤ radCinfLo (M₀ : ℝ) (M₁ : ℝ) η (w.norm : ℝ) *
            angCinfLo η δ_ang (((w * z₁).re : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₁.norm : ℝ))
              (((w * z₁).im : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₁.norm : ℝ)) *
            angCinfLo η δ_ang (((w * z₂).re : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₂.norm : ℝ))
              (((w * z₂).im : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₂.norm : ℝ)) :=
          mul_nonneg (mul_nonneg hrad_nn (angCinfLo_nonneg _ _ _ _)) (angCinfLo_nonneg _ _ _ _)
        have hq_le := (mul_le_mul hq1 hq2 (stepInf_nonneg _) zero_le_one).trans_eq (one_mul 1)
        rw [mul_assoc _ (stepInf _) (stepInf _)]
        exact mul_le_mul hm2 hq_le (mul_nonneg (stepInf_nonneg _) (stepInf_nonneg _)) (radBump_nonneg _ _ _)
      · rw [mul_zero]
        rw [not_and_or] at hall
        rcases hall with h1 | h2
        · rw [ite_eq_right_iff.mpr (fun hh => (h1 hh).elim)] at ha1
          have h0 : angCinfLo η δ_ang
              (((w * z₁).re : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₁.norm : ℝ))
              (((w * z₁).im : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₁.norm : ℝ)) = 0 :=
            le_antisymm ha1 (angCinfLo_nonneg _ _ _ _)
          rw [h0]; simp
        · rw [ite_eq_right_iff.mpr (fun hh => (h2 hh).elim)] at ha2
          have h0 : angCinfLo η δ_ang
              (((w * z₂).re : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₂.norm : ℝ))
              (((w * z₂).im : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₂.norm : ℝ)) = 0 :=
            le_antisymm ha2 (angCinfLo_nonneg _ _ _ _)
          rw [h0]; simp
    · -- Upper bound: `radBump * indicator ≤ s2PhiHi`
      split_ifs with hall
      · rcases hall with ⟨h1, h2⟩
        rw [mul_one]
        unfold s2PhiHi
        dsimp only
        rw [hwn_eq, hinvR_eq, hwz1_re, hwz2_re, hwz1_im, hwz2_im]
        have hrad := radBump_le_radCinfHi hM₀R hM₀₁R hη hη8 (t := (w.norm : ℝ))
        have ha1 := indicator_le_angCinfHi (η := η) (δ_ang := δ_ang)
          (c := ((w * z₁).re : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₁.norm : ℝ))
          (s := ((w * z₁).im : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₁.norm : ℝ)) hη
        have ha2 := indicator_le_angCinfHi (η := η) (δ_ang := δ_ang)
          (c := ((w * z₂).re : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₂.norm : ℝ))
          (s := ((w * z₂).im : ℝ) * (Real.sqrt (w.norm : ℝ))⁻¹ / Real.sqrt (z₂.norm : ℝ)) hη
        simp only [hc1_iff, hs1_iff, hc2_iff, hs2_iff] at ha1 ha2
        rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim)] at ha1
        rw [ite_eq_left_iff.mpr (fun hn => (hn h2).elim)] at ha2
        have ha1_eq : angCinfHi η δ_ang _ _ = 1 := le_antisymm (angCinfHi_le_one _ _ _ _) ha1
        have ha2_eq : angCinfHi η δ_ang _ _ = 1 := le_antisymm (angCinfHi_le_one _ _ _ _) ha2
        -- Show `b₁ ≥ B_min` and `b₂ ≥ B_min2` so `stepInf (b_j / B_min_j) = 1`
        have hb1_ge : Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₁.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ) ≤ (b₁ : ℝ) := by
          have hsq : (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₁.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)) ^ 2 ≤
              (b₁ : ℝ) ^ 2 := by
            have h4eq : ((2 ^ k : ℝ) ^ 2) = (4 ^ k : ℝ) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), h4eq]
            rw [div_le_iff₀ (by positivity)]
            have hrp : (((M₀ : ℝ) * (z₁.norm : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ((M₀ : ℝ) * (z₁.norm : ℝ)) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
            rw [hrp]
            have hsqrt_le : Real.sqrt ((M₀ : ℝ) * (z₁.norm : ℝ)) ≤ 2 * Real.sqrt ((w * z₁).norm : ℝ) := by
              rw [hwn_z1]
              have hle4 : (M₀ : ℝ) * (z₁.norm : ℝ) ≤ 4 * ((w.norm : ℝ) * (z₁.norm : ℝ)) := by
                have : (M₀ : ℝ) ≤ 4 * (w.norm : ℝ) := by linarith
                exact (mul_le_mul_of_nonneg_right this hz₁R.le).trans_eq (mul_assoc _ _ _)
              calc Real.sqrt ((M₀ : ℝ) * (z₁.norm : ℝ))
                  ≤ Real.sqrt (4 * ((w.norm : ℝ) * (z₁.norm : ℝ))) := Real.sqrt_le_sqrt hle4
                _ = 2 * Real.sqrt ((w.norm : ℝ) * (z₁.norm : ℝ)) := by
                    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
            have hstep1 : δ_ang / 16 * Real.sqrt ((M₀ : ℝ) * (z₁.norm : ℝ)) ≤
                δ_ang * Real.sqrt ((w * z₁).norm : ℝ) := by
              have h16 := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ δ_ang / 16)
              have hnn : 0 ≤ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) := by positivity
              linarith
            linarith [hstep1, h1.2, hwz1_im]
          exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
        have hb2_ge : Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₂.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ) ≤ (b₂ : ℝ) := by
          have hsq : (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₂.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)) ^ 2 ≤
              (b₂ : ℝ) ^ 2 := by
            have h4eq : ((2 ^ k : ℝ) ^ 2) = (4 ^ k : ℝ) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), h4eq]
            rw [div_le_iff₀ (by positivity)]
            have hrp : (((M₀ : ℝ) * (z₂.norm : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ((M₀ : ℝ) * (z₂.norm : ℝ)) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
            rw [hrp]
            have hsqrt_le : Real.sqrt ((M₀ : ℝ) * (z₂.norm : ℝ)) ≤ 2 * Real.sqrt ((w * z₂).norm : ℝ) := by
              rw [hwn_z2]
              have hle4 : (M₀ : ℝ) * (z₂.norm : ℝ) ≤ 4 * ((w.norm : ℝ) * (z₂.norm : ℝ)) := by
                have : (M₀ : ℝ) ≤ 4 * (w.norm : ℝ) := by linarith
                exact (mul_le_mul_of_nonneg_right this hz₂R.le).trans_eq (mul_assoc _ _ _)
              calc Real.sqrt ((M₀ : ℝ) * (z₂.norm : ℝ))
                  ≤ Real.sqrt (4 * ((w.norm : ℝ) * (z₂.norm : ℝ))) := Real.sqrt_le_sqrt hle4
                _ = 2 * Real.sqrt ((w.norm : ℝ) * (z₂.norm : ℝ)) := by
                    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
            have hstep1 : δ_ang / 16 * Real.sqrt ((M₀ : ℝ) * (z₂.norm : ℝ)) ≤
                δ_ang * Real.sqrt ((w * z₂).norm : ℝ) := by
              have h16 := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ δ_ang / 16)
              have hnn : 0 ≤ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) := by positivity
              linarith
            linarith [hstep1, h2.2, hwz2_im]
          exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
        have hq1_eq : stepInf ((b₁ : ℝ) / (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₁.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ))) = 1 :=
          stepInf_eq_one_of_ge ((one_le_div (by positivity)).mpr hb1_ge)
        have hq2_eq : stepInf ((b₂ : ℝ) / (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₂.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ))) = 1 :=
          stepInf_eq_one_of_ge ((one_le_div (by positivity)).mpr hb2_ge)
        rw [ha1_eq, ha2_eq, hq1_eq, hq2_eq, mul_one, mul_one, mul_one, mul_one]
        exact hrad
      · rw [mul_zero]; exact s2PhiHi_nonneg hη hη8 z₁ z₂ _

/-- Exact algebraic bound `|(z₂.norm / z₁.norm)^(1/2) * z₁ - z₂| ≤ √2 * |Δ| / |z₁|` when `z₁ · z₂ > 0`. -/
lemma norm_scaled_sub_z_le {z₁ z₂ : GaussianInt}
    (hz₁ : 0 < z₁.norm) (hz₂ : 0 < z₂.norm) (hdot : 0 < z₁.re * z₂.re + z₁.im * z₂.im) :
    let α2 := Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ)
    (α2 * (z₁.re : ℝ) - (z₂.re : ℝ)) ^ 2 + (α2 * (z₁.im : ℝ) - (z₂.im : ℝ)) ^ 2 ≤
      2 * ((gCross z₁ z₂ : ℝ) ^ 2) / (z₁.norm : ℝ) := by
  intro α2
  have hz₁R : (0 : ℝ) < (z₁.norm : ℝ) := by exact_mod_cast hz₁
  have hz₂R : (0 : ℝ) < (z₂.norm : ℝ) := by exact_mod_cast hz₂
  have hdotR : (0 : ℝ) < (z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ) := by exact_mod_cast hdot
  have hn1 : (z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2 = (z₁.norm : ℝ) := by rw [gnorm_eq]; push_cast; ring
  have hn2 : (z₂.re : ℝ) ^ 2 + (z₂.im : ℝ) ^ 2 = (z₂.norm : ℝ) := by rw [gnorm_eq]; push_cast; ring
  have hcr : (gCross z₁ z₂ : ℝ) = (z₁.re : ℝ) * (z₂.im : ℝ) - (z₁.im : ℝ) * (z₂.re : ℝ) := by
    unfold gCross; push_cast; rfl
  have hlag : ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ)) ^ 2 + (gCross z₁ z₂ : ℝ) ^ 2 =
      (z₁.norm : ℝ) * (z₂.norm : ℝ) := by
    rw [hcr, ← hn1, ← hn2]; ring
  set r1 := Real.sqrt (z₁.norm : ℝ)
  set r2 := Real.sqrt (z₂.norm : ℝ)
  have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr hz₁R
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr hz₂R
  have hr1_sq : r1 ^ 2 = (z₁.norm : ℝ) := Real.sq_sqrt hz₁R.le
  have hr2_sq : r2 ^ 2 = (z₂.norm : ℝ) := Real.sq_sqrt hz₂R.le
  have hlhs : (α2 * (z₁.re : ℝ) - (z₂.re : ℝ)) ^ 2 + (α2 * (z₁.im : ℝ) - (z₂.im : ℝ)) ^ 2 =
      2 * (r2 / r1) * (r1 * r2 - ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ))) := by
    dsimp only [α2]
    have h1 : (r2 / r1) ^ 2 * (z₁.norm : ℝ) = (z₂.norm : ℝ) := by
      rw [div_pow, hr1_sq, hr2_sq]; field_simp [hz₁R.ne']
    calc (r2 / r1 * (z₁.re : ℝ) - (z₂.re : ℝ)) ^ 2 + (r2 / r1 * (z₁.im : ℝ) - (z₂.im : ℝ)) ^ 2
        = (r2 / r1) ^ 2 * ((z₁.re : ℝ) ^ 2 + (z₁.im : ℝ) ^ 2) + ((z₂.re : ℝ) ^ 2 + (z₂.im : ℝ) ^ 2) -
            2 * (r2 / r1) * ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ)) := by ring
      _ = 2 * (z₂.norm : ℝ) - 2 * (r2 / r1) * ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ)) := by
            rw [hn1, hn2, h1]; ring
      _ = 2 * (r2 / r1) * (r1 * r2 - ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ))) := by
            rw [← hr2_sq]; field_simp [hr1_pos.ne']
  rw [hlhs]
  have hprod_eq : (r1 * r2 - ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ))) *
      (r1 * r2 + ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ))) = (gCross z₁ z₂ : ℝ) ^ 2 := by
    have hsq : (r1 * r2) ^ 2 = (z₁.norm : ℝ) * (z₂.norm : ℝ) := by rw [mul_pow, hr1_sq, hr2_sq]
    linarith [hlag]
  have hsum_ge : r1 * r2 ≤ r1 * r2 + ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ)) := by linarith
  have hsub_le : r1 * r2 - ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ)) ≤
      (gCross z₁ z₂ : ℝ) ^ 2 / (r1 * r2) := by
    rw [le_div_iff₀ (by positivity)]
    have hsum_pos : 0 < r1 * r2 + ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ)) := by positivity
    have hnn : 0 ≤ r1 * r2 - ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ)) := by
      nlinarith [sq_nonneg (gCross z₁ z₂ : ℝ), hprod_eq, hsum_pos]
    nlinarith
  calc 2 * (r2 / r1) * (r1 * r2 - ((z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ)))
      ≤ 2 * (r2 / r1) * ((gCross z₁ z₂ : ℝ) ^ 2 / (r1 * r2)) :=
        mul_le_mul_of_nonneg_left hsub_le (by positivity)
    _ = 2 * (gCross z₁ z₂ : ℝ) ^ 2 / (z₁.norm : ℝ) := by
        rw [← hr1_sq]; field_simp [hr1_pos.ne', hr2_pos.ne']

private lemma s2PhiHi_sheared_u_bound {k D₀ D₁ M₁ : ℕ} {δ_ang : ℝ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁2 : D₁ ≤ 2 * D₀)
    (hM₁ : 1 ≤ M₁) (hδ : 0 < δ_ang)
    {z₁ z₂ : GaussianInt} (hz₁_lo : (D₀ : ℤ) ≤ z₁.norm)
    (hz₂_lo : (D₀ : ℤ) ≤ z₂.norm) (hΔ : gCross z₁ z₂ ≠ 0)
    (hdot : 0 < z₁.re * z₂.re + z₁.im * z₂.im)
    {v u : ℝ} (hv_pos : 0 < v)
    (hwn_3M1 : (wMap k z₁ z₂ (v, Real.sqrt (Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ)) * v + u)).1 ^ 2 +
      (wMap k z₁ z₂ (v, Real.sqrt (Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ)) * v + u)).2 ^ 2 ≤ 3 * (M₁ : ℝ))
    (hb2_ge : (Real.sqrt δ_ang / 8) * (2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)) ≤
      Real.sqrt (Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ)) * v + u) :
    |u| ≤ (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) *
      (2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)) := by
  set α_r : ℝ := Real.sqrt (Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ))
  set B : ℝ := 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
  set b₂ : ℝ := α_r * v + u
  set w := wMap k z₁ z₂ (v, b₂)
  set wn := w.1 ^ 2 + w.2 ^ 2
  have hD₀R : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hD₁R : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (hD₀.trans hD₀₁)
  have hD₁2R : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁
  have hz₁_pos : 0 < z₁.norm := by omega
  have hz₂_pos : 0 < z₂.norm := by omega
  have hz₁R_lo : (D₀ : ℝ) ≤ (z₁.norm : ℝ) := by exact_mod_cast hz₁_lo
  have hB_pos : 0 < B := by positivity
  have hB_sq : B ^ 2 = 4 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) / (4 ^ k : ℝ) := by
    dsimp only [B]
    have h4eq : ((2 ^ k : ℝ) ^ 2) = (4 ^ k : ℝ) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hrp : (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [div_pow, mul_pow, hrp, h4eq]; ring
  have hα2 : α_r ^ 2 = Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hdiff_id : (4 ^ k : ℝ) * (b₂ ^ 2 - α_r ^ 2 * v ^ 2) =
      w.1 * ((z₂.im : ℝ) - α_r ^ 2 * (z₁.im : ℝ)) + w.2 * ((z₂.re : ℝ) - α_r ^ 2 * (z₁.re : ℝ)) := by
    have h1 := wMap_im_mul_z1 (k := k) hΔ (v, b₂)
    have h2 := wMap_im_mul_z2 (k := k) hΔ (v, b₂)
    dsimp only [w] at h1 h2 ⊢
    linear_combination α_r ^ 2 * h1 - h2
  have hcs : |w.1 * ((z₂.im : ℝ) - α_r ^ 2 * (z₁.im : ℝ)) + w.2 * ((z₂.re : ℝ) - α_r ^ 2 * (z₁.re : ℝ))| ^ 2 ≤
      wn * (((z₂.im : ℝ) - α_r ^ 2 * (z₁.im : ℝ)) ^ 2 + ((z₂.re : ℝ) - α_r ^ 2 * (z₁.re : ℝ)) ^ 2) := by
    rw [sq_abs]
    set A := (z₂.im : ℝ) - α_r ^ 2 * (z₁.im : ℝ)
    set C := (z₂.re : ℝ) - α_r ^ 2 * (z₁.re : ℝ)
    have hid : (w.1 ^ 2 + w.2 ^ 2) * (A ^ 2 + C ^ 2) - (w.1 * A + w.2 * C) ^ 2 = (w.1 * C - w.2 * A) ^ 2 := by ring
    dsimp only [wn]
    linarith [sq_nonneg (w.1 * C - w.2 * A)]
  have hnorm_sub := norm_scaled_sub_z_le hz₁_pos hz₂_pos hdot
  have hnorm_sub' : ((z₂.im : ℝ) - α_r ^ 2 * (z₁.im : ℝ)) ^ 2 +
      ((z₂.re : ℝ) - α_r ^ 2 * (z₁.re : ℝ)) ^ 2 ≤ 2 * (gCross z₁ z₂ : ℝ) ^ 2 / (z₁.norm : ℝ) := by
    rw [hα2]
    linarith [show ((z₂.im : ℝ) - Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ) * (z₁.im : ℝ)) ^ 2 +
        ((z₂.re : ℝ) - Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ) * (z₁.re : ℝ)) ^ 2 =
        (Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ) * (z₁.re : ℝ) - (z₂.re : ℝ)) ^ 2 +
        (Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ) * (z₁.im : ℝ) - (z₂.im : ℝ)) ^ 2 by ring]
  have h4k_diff_sq : ((4 ^ k : ℝ) * |b₂ ^ 2 - α_r ^ 2 * v ^ 2|) ^ 2 ≤
      wn * (2 * (gCross z₁ z₂ : ℝ) ^ 2 / (z₁.norm : ℝ)) := by
    have h1 : (4 ^ k : ℝ) * |b₂ ^ 2 - α_r ^ 2 * v ^ 2| = |(4 ^ k : ℝ) * (b₂ ^ 2 - α_r ^ 2 * v ^ 2)| := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < (4 ^ k : ℝ) by positivity)]
    rw [h1, hdiff_id]
    exact hcs.trans (mul_le_mul_of_nonneg_left hnorm_sub' (by positivity))
  have hrhs_le : wn * (2 * (gCross z₁ z₂ : ℝ) ^ 2 / (z₁.norm : ℝ)) ≤
      (4 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), sq_abs]
    have hz1_ge : (D₁ : ℝ) / 2 ≤ (z₁.norm : ℝ) := by linarith
    have h1 : wn * (2 * (gCross z₁ z₂ : ℝ) ^ 2 / (z₁.norm : ℝ)) ≤
        (3 * (M₁ : ℝ)) * (2 * (gCross z₁ z₂ : ℝ) ^ 2 / ((D₁ : ℝ) / 2)) := by
      refine mul_le_mul hwn_3M1 ?_ (by positivity) (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hz1_ge
    have h2 : (3 * (M₁ : ℝ)) * (2 * (gCross z₁ z₂ : ℝ) ^ 2 / ((D₁ : ℝ) / 2)) =
        12 * ((M₁ : ℝ) * (gCross z₁ z₂ : ℝ) ^ 2 / (D₁ : ℝ)) := by ring
    have h3 : (4 : ℝ) ^ 2 * ((M₁ : ℝ) * (D₁ : ℝ)) * ((gCross z₁ z₂ : ℝ) ^ 2 / (D₁ : ℝ) ^ 2) =
        16 * ((M₁ : ℝ) * (gCross z₁ z₂ : ℝ) ^ 2 / (D₁ : ℝ)) := by
      field_simp [hD₁R.ne']; ring
    rw [h2] at h1
    rw [h3]
    have hnn : 0 ≤ (M₁ : ℝ) * (gCross z₁ z₂ : ℝ) ^ 2 / (D₁ : ℝ) := by positivity
    linarith
  have h4k_diff : (4 ^ k : ℝ) * |b₂ ^ 2 - α_r ^ 2 * v ^ 2| ≤
      4 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp (h4k_diff_sq.trans hrhs_le)
  have hdiff_le : |b₂ ^ 2 - α_r ^ 2 * v ^ 2| ≤ B ^ 2 * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) := by
    rw [hB_sq]
    calc |b₂ ^ 2 - α_r ^ 2 * v ^ 2|
        ≤ (4 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ))) / (4 ^ k : ℝ) :=
          (le_div_iff₀' (by positivity)).mpr h4k_diff
      _ = 4 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) / (4 ^ k : ℝ) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) := by ring
  have hlb_pos : 0 < (Real.sqrt δ_ang / 8) * B :=
    mul_pos (div_pos (Real.sqrt_pos.mpr hδ) (by norm_num)) hB_pos
  have hsum_ge : (Real.sqrt δ_ang / 8) * B ≤ b₂ + α_r * v := by
    have : 0 ≤ α_r * v := mul_nonneg (Real.sqrt_nonneg _) hv_pos.le
    linarith
  have hfac : |b₂ ^ 2 - α_r ^ 2 * v ^ 2| = |u| * (b₂ + α_r * v) := by
    have h1 : b₂ ^ 2 - α_r ^ 2 * v ^ 2 = u * (b₂ + α_r * v) := by dsimp only [b₂]; ring
    rw [h1, abs_mul, abs_of_pos (lt_of_lt_of_le hlb_pos hsum_ge)]
  have hmul : |u| * ((Real.sqrt δ_ang / 8) * B) ≤ B ^ 2 * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) := by
    calc |u| * ((Real.sqrt δ_ang / 8) * B)
        ≤ |u| * (b₂ + α_r * v) := mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg u)
      _ = |b₂ ^ 2 - α_r ^ 2 * v ^ 2| := hfac.symm
      _ ≤ B ^ 2 * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) := hdiff_le
  calc |u| ≤ B ^ 2 * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) / ((Real.sqrt δ_ang / 8) * B) :=
        (le_div_iff₀ hlb_pos).mpr hmul
    _ = (8 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B := by
        have hs_ne : Real.sqrt δ_ang ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
        field_simp [hB_pos.ne', hs_ne]
    _ ≤ (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
            (div_nonneg (abs_nonneg _) hD₁R.le))
          hB_pos.le

/-- Anisotropic sheared support bound for `s2PhiHi` (and hence `s2PhiLo`):
setting `α_r = (z₂.norm / z₁.norm) ^ (1/4)`, `B = 2 * (M₁ * D₁)^(1/4) / 2^k`,
and `W = (32 / Real.sqrt δ_ang) * (|Δ| / D₁) * B`, both `s2PhiLo` and `s2PhiHi` vanish outside
`v ∈ [0, B]` and `u = b₂ - α_r * v ∈ [-W, W]`. -/
lemma s2PhiHi_sheared_support {k D₀ D₁ M₀ M₁ : ℕ} {δ_ang η : ℝ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁2 : D₁ ≤ 2 * D₀)
    (hM₀ : 1 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {z₁ z₂ : GaussianInt} (hz₁_lo : (D₀ : ℤ) ≤ z₁.norm) (hz₁_hi : z₁.norm ≤ (D₁ : ℤ))
    (hz₂_lo : (D₀ : ℤ) ≤ z₂.norm) (hz₂_hi : z₂.norm ≤ (D₁ : ℤ))
    (hΔ : gCross z₁ z₂ ≠ 0) (hdot : 0 < z₁.re * z₂.re + z₁.im * z₂.im) :
    let α_r : ℝ := Real.sqrt (Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ))
    let B : ℝ := 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
    let W : ℝ := (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B
    ∀ v u : ℝ, (v ∉ Set.Icc 0 B ∨ u ∉ Set.Icc (-W) W) →
      s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ (v, α_r * v + u) = 0 := by
  intro α_r B W v u hnot
  by_contra hne
  have hη8 : η ≤ 1 / 8 := by linarith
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
  set b₂ := α_r * v + u
  set w := wMap k z₁ z₂ (v, b₂)
  set wn := w.1 ^ 2 + w.2 ^ 2
  have hrad_ne : radCinfHi (M₀ : ℝ) (M₁ : ℝ) η wn ≠ 0 := by
    intro h0; apply hne; unfold s2PhiHi; dsimp only; rw [h0]; simp
  have hq1_ne : stepInf (v / (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₁.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ))) ≠ 0 := by
    intro h0; apply hne; unfold s2PhiHi; dsimp only; rw [h0]; simp
  have hq2_ne : stepInf (b₂ / (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z₂.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ))) ≠ 0 := by
    intro h0; apply hne; unfold s2PhiHi; dsimp only; rw [h0]; simp
  have ha2_ne : angCinfHi η δ_ang
      ((w.1 * (z₂.re : ℝ) - w.2 * (z₂.im : ℝ)) * (safeInvSqrt (wn / (M₁ : ℝ)) / Real.sqrt (M₁ : ℝ)) / Real.sqrt (z₂.norm : ℝ))
      (((4 ^ k : ℝ) * b₂ ^ 2) * (safeInvSqrt (wn / (M₁ : ℝ)) / Real.sqrt (M₁ : ℝ)) / Real.sqrt (z₂.norm : ℝ)) ≠ 0 := by
    intro h0; apply hne; unfold s2PhiHi; dsimp only; rw [h0]; simp
  have hv_pos : 0 < v := by
    by_contra hle; push Not at hle
    exact hq1_ne (stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg hle (by positivity)))
  have hb2_pos : 0 < b₂ := by
    by_contra hle; push Not at hle
    exact hq2_ne (stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg hle (by positivity)))
  have hwn_le : wn < (2 + η) * (M₁ : ℝ) := by
    by_contra hge; push Not at hge
    exact hrad_ne (radCinfHi_eq_zero_of_ge hM₁R hη hge)
  have hwn_ge : (1 - η) * ((M₀ : ℝ) / 2) < wn := by
    by_contra hle; push Not at hle
    exact hrad_ne (radCinfHi_eq_zero_of_le hM₀R hη hle)
  have hwn_3M1 : wn ≤ 3 * (M₁ : ℝ) := by nlinarith
  have hwn_ge_M1 : (M₁ : ℝ) / 8 ≤ wn := by nlinarith
  have hwn_pos : 0 < wn := by linarith
  have hB_sq : B ^ 2 = 4 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) / (4 ^ k : ℝ) := by
    dsimp only [B]
    have h4eq : ((2 ^ k : ℝ) ^ 2) = (4 ^ k : ℝ) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hrp : (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [div_pow, mul_pow, hrp, h4eq]; ring
  have hv_le_B : v ≤ B := by
    have h1 := wMap_norm_sq_mul_z1 (k := k) hΔ (v, b₂)
    have h4k_v2 : ((4 ^ k : ℝ) * v ^ 2) ^ 2 ≤ wn * (z₁.norm : ℝ) := by
      have : 0 ≤ (w.1 * (z₁.re : ℝ) - w.2 * (z₁.im : ℝ)) ^ 2 := sq_nonneg _
      linarith
    have h4k_le : (4 ^ k : ℝ) * v ^ 2 ≤ Real.sqrt (3 * (M₁ : ℝ) * (D₁ : ℝ)) := by
      have hprod : wn * (z₁.norm : ℝ) ≤ 3 * (M₁ : ℝ) * (D₁ : ℝ) := by
        calc wn * (z₁.norm : ℝ) ≤ (3 * (M₁ : ℝ)) * (D₁ : ℝ) :=
              mul_le_mul hwn_3M1 hz₁R_hi (by positivity) (by positivity)
          _ = 3 * (M₁ : ℝ) * (D₁ : ℝ) := by ring
      exact Real.le_sqrt_of_sq_le (h4k_v2.trans hprod)
    have hv_sq : v ^ 2 ≤ B ^ 2 := by
      rw [hB_sq, le_div_iff₀ (by positivity)]
      have hsqrt3 : Real.sqrt (3 * (M₁ : ℝ) * (D₁ : ℝ)) ≤ 4 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by
        rw [mul_assoc, Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 3 ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        nlinarith [Real.sqrt_nonneg ((M₁ : ℝ) * (D₁ : ℝ))]
      linarith
    nlinarith [show 0 ≤ B by positivity]
  have hb2_ge : (Real.sqrt δ_ang / 8) * B ≤ b₂ := by
    have ht_ge : (1 : ℝ) / 8 ≤ wn / (M₁ : ℝ) := (le_div_iff₀ hM₁R).mpr (by linarith)
    have hinvR_eq : safeInvSqrt (wn / (M₁ : ℝ)) / Real.sqrt (M₁ : ℝ) = (Real.sqrt wn)⁻¹ := by
      rw [safeInvSqrt_eq_of_ge ht_ge, Real.sqrt_div hwn_pos.le]
      have h1 : Real.sqrt (M₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₁R).ne'
      have h2 : Real.sqrt wn ≠ 0 := (Real.sqrt_pos.mpr hwn_pos).ne'
      field_simp [h1, h2]
    have hs2_gt : δ_ang - η < ((4 ^ k : ℝ) * b₂ ^ 2) * (Real.sqrt wn)⁻¹ / Real.sqrt (z₂.norm : ℝ) := by
      by_contra hle; push Not at hle
      rw [← hinvR_eq] at hle
      exact ha2_ne (angCinfHi_eq_zero_of_sin_le hη hle)
    have hs2_ge : δ_ang / 2 ≤ ((4 ^ k : ℝ) * b₂ ^ 2) / (Real.sqrt wn * Real.sqrt (z₂.norm : ℝ)) := by
      have heq : ((4 ^ k : ℝ) * b₂ ^ 2) * (Real.sqrt wn)⁻¹ / Real.sqrt (z₂.norm : ℝ) =
          ((4 ^ k : ℝ) * b₂ ^ 2) / (Real.sqrt wn * Real.sqrt (z₂.norm : ℝ)) := by ring
      linarith
    have h4b2 : (δ_ang / 2) * (Real.sqrt wn * Real.sqrt (z₂.norm : ℝ)) ≤ (4 ^ k : ℝ) * b₂ ^ 2 :=
      (le_div_iff₀ (by positivity)).mp hs2_ge
    have hwnz2 : ((M₁ : ℝ) * (D₁ : ℝ)) / 16 ≤ wn * (z₂.norm : ℝ) := by
      calc ((M₁ : ℝ) * (D₁ : ℝ)) / 16 = ((M₁ : ℝ) / 8) * ((D₁ : ℝ) / 2) := by ring
        _ ≤ wn * (z₂.norm : ℝ) := mul_le_mul hwn_ge_M1 (by linarith) (by positivity) (by positivity)
    have hsqrt_lb : Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) / 4 ≤ Real.sqrt wn * Real.sqrt (z₂.norm : ℝ) := by
      rw [← Real.sqrt_mul hwn_pos.le]
      calc Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) / 4
          = Real.sqrt (((M₁ : ℝ) * (D₁ : ℝ)) / 16) := by
            rw [Real.sqrt_div (by positivity), show Real.sqrt 16 = 4 by norm_num]
        _ ≤ Real.sqrt (wn * (z₂.norm : ℝ)) := Real.sqrt_le_sqrt hwnz2
    have hsq : ((Real.sqrt δ_ang / 8) * B) ^ 2 ≤ b₂ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hδ.le, hB_sq]
      have h1 : (δ_ang / 8 ^ 2) * (4 * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) / (4 ^ k : ℝ)) =
          (δ_ang / 16) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) / (4 ^ k : ℝ) := by ring
      rw [h1, div_le_iff₀ (by positivity)]
      have h2 : (δ_ang / 2) * (Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) / 4) ≤ (4 ^ k : ℝ) * b₂ ^ 2 :=
        (mul_le_mul_of_nonneg_left hsqrt_lb (by positivity)).trans h4b2
      have hnn : 0 ≤ δ_ang * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by positivity
      linarith
    exact (sq_le_sq₀ (by positivity) hb2_pos.le).mp hsq
  have hu_le_W : |u| ≤ W :=
    s2PhiHi_sheared_u_bound hD₀ hD₀₁ hD₁2 (hM₀.trans hM₀₁) hδ hz₁_lo hz₂_lo hΔ hdot hv_pos hwn_3M1 hb2_ge
  rcases hnot with hv_out | hu_out
  · exact hv_out ⟨hv_pos.le, hv_le_B⟩
  · exact hu_out (abs_le.mp hu_le_W)

lemma s2PhiLo_le_s2PhiHi {k M₀ M₁ : ℕ} {δ_ang η : ℝ}
    (hη : 0 < η) (hη8 : η ≤ 1 / 8) (z₁ z₂ : GaussianInt) (p : ℝ × ℝ) :
    s2PhiLo k M₀ M₁ δ_ang η z₁ z₂ p ≤ s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ p := by
  unfold s2PhiLo s2PhiHi radCinfLo radCinfHi angCinfLo angCinfHi
  have hstep : ∀ u, stepCinfLo η u ≤ stepCinfHi η u := fun u =>
    (stepCinfLo_le_smoothStep hη hη8 u).trans (smoothStep_le_stepCinfHi hη hη8 u)
  have hrad : ∀ u v, stepCinfLo η u * stepCinfLo η v ≤ stepCinfHi η u * stepCinfHi η v := fun u v =>
    mul_le_mul (hstep u) (hstep v) (stepCinfLo_nonneg hη hη8 v) (stepCinfHi_nonneg hη hη8 u)
  have hsinf_mono : ∀ a b : ℝ, a ≤ b → stepInf a ≤ stepInf b := by
    intro a b hab
    unfold stepInf
    have hpa := expNegInvGlue_add_pos a
    have hpb := expNegInvGlue_add_pos b
    rw [div_le_div_iff₀ hpa hpb]
    -- Show `expNegInvGlue` is monotone: `a ≤ b → expNegInvGlue a ≤ expNegInvGlue b`
    have hmono : ∀ x y : ℝ, x ≤ y → expNegInvGlue x ≤ expNegInvGlue y := by
      intro x y hxy
      by_cases hx : x ≤ 0
      · rw [expNegInvGlue.zero_of_nonpos hx]; exact expNegInvGlue.nonneg y
      · push Not at hx
        have hy : 0 < y := lt_of_lt_of_le hx hxy
        unfold expNegInvGlue
        simp only [not_le.mpr hx, not_le.mpr hy, ↓reduceIte]
        apply Real.exp_le_exp.mpr
        have hinv : y⁻¹ ≤ x⁻¹ := inv_anti₀ hx hxy
        linarith
    have h1 := hmono a b hab
    have h2 := hmono (1 - b) (1 - a) (by linarith)
    have hnn1 := expNegInvGlue.nonneg a
    have hnn2 := expNegInvGlue.nonneg b
    have hnn3 := expNegInvGlue.nonneg (1 - a)
    have hnn4 := expNegInvGlue.nonneg (1 - b)
    nlinarith
  have ha1 : ∀ c s : ℝ, angCinfLo η δ_ang c s ≤ angCinfHi η δ_ang c s := fun c s => by
    unfold angCinfLo angCinfHi
    exact mul_le_mul
      (hsinf_mono _ _ (div_le_div_of_nonneg_right (by linarith) hη.le))
      (hsinf_mono _ _ (div_le_div_of_nonneg_right (by linarith) hη.le))
      (stepInf_nonneg _) (stepInf_nonneg _)
  dsimp only
  have hrad_nn : ∀ u v, 0 ≤ stepCinfHi η u * stepCinfHi η v := fun u v =>
    mul_nonneg (stepCinfHi_nonneg hη hη8 u) (stepCinfHi_nonneg hη hη8 v)
  refine mul_le_mul_of_nonneg_right ?_ (stepInf_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ (stepInf_nonneg _)
  refine mul_le_mul ?_ (ha1 _ _) (angCinfLo_nonneg _ _ _ _)
    (mul_nonneg (hrad_nn _ _) (angCinfHi_nonneg _ _ _ _))
  exact mul_le_mul (hrad _ _) (ha1 _ _) (angCinfLo_nonneg _ _ _ _) (hrad_nn _ _)

lemma s2PhiLo_sheared_support {k D₀ D₁ M₀ M₁ : ℕ} {δ_ang η : ℝ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁2 : D₁ ≤ 2 * D₀)
    (hM₀ : 1 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {z₁ z₂ : GaussianInt} (hz₁_lo : (D₀ : ℤ) ≤ z₁.norm) (hz₁_hi : z₁.norm ≤ (D₁ : ℤ))
    (hz₂_lo : (D₀ : ℤ) ≤ z₂.norm) (hz₂_hi : z₂.norm ≤ (D₁ : ℤ))
    (hΔ : gCross z₁ z₂ ≠ 0) (hdot : 0 < z₁.re * z₂.re + z₁.im * z₂.im) :
    let α_r : ℝ := Real.sqrt (Real.sqrt (z₂.norm : ℝ) / Real.sqrt (z₁.norm : ℝ))
    let B : ℝ := 2 * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)
    let W : ℝ := (32 / Real.sqrt δ_ang) * (|(gCross z₁ z₂ : ℝ)| / (D₁ : ℝ)) * B
    ∀ v u : ℝ, (v ∉ Set.Icc 0 B ∨ u ∉ Set.Icc (-W) W) →
      s2PhiLo k M₀ M₁ δ_ang η z₁ z₂ (v, α_r * v + u) = 0 := by
  intro α_r B W v u hnot
  have h0 := s2PhiHi_sheared_support hD₀ hD₀₁ hD₁2 hM₀ hM₀₁ hM₁2 hδ hδ4 hη hη4
    hz₁_lo hz₁_hi hz₂_lo hz₂_hi hΔ hdot v u hnot
  have hle := s2PhiLo_le_s2PhiHi (k := k) (M₀ := M₀) (M₁ := M₁) (δ_ang := δ_ang) hη (by linarith) z₁ z₂ (v, α_r * v + u)
  have hnn := s2PhiLo_nonneg (k := k) (M₀ := M₀) (M₁ := M₁) (δ_ang := δ_ang) hη (by linarith) z₁ z₂ (v, α_r * v + u)
  linarith

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
