import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget_P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedRemainder
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgression_P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RightHalfPlaneLandau
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RectangleResidueMultiplicity
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.MellinDirichletIdentity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore_P04

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical Topology

open Complex MeasureTheory Set Filter ArithmeticFunction

noncomputable section

theorem effInterpWeight_deletion_contraction (prim : Bool) (coeff : Finset ℕ → ℝ) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {E R : Finset ℕ} (hE : ∀ p ∈ E, 3 ≤ p) (hR : R ⊆ E) :
    (∏ p ∈ R, (1 - 1 / ((p : ℝ) - 1))) *
        nontrivialConductorSum (upperConductorCoeff coeff (E \ R)) (effInterpWeight prim σ) (E \ R) ≤
      nontrivialConductorSum (upperConductorCoeff coeff E) (effInterpWeight prim σ) E := by
  cases prim with
  | true => exact primInterpWeight_deletion_contraction coeff hσ0 hσ1 hE hR
  | false =>
    refine iterate_folded_deletions coeff (effInterpWeight false σ) (fun p => 1 - 1 / ((p : ℝ) - 1)) E R hR ?_ ?_ ?_
    · intro p hp
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE p hp
      have hpos : 0 < (p : ℝ) - 1 := by linarith
      have hle1 : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      exact ⟨by linarith, sub_le_self 1 (by positivity)⟩
    · intro u hu; exact effInterpWeight_nonneg false fun p hp => hE p (hu hp)
    · intro p hpE u hu
      have hpU : p ∉ u := fun h => (Finset.notMem_erase p E) (hu h)
      have huE : ∀ ℓ ∈ u, 3 ≤ ℓ := fun ℓ hℓ => hE ℓ ((Finset.erase_subset p E) (hu hℓ))
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE p hpE
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [effInterpWeight_false_eq, effInterpWeight_false_eq,
        Finset.prod_insert hpU, Finset.prod_insert hpU,
        Real.mul_rpow hp_pos.le (Finset.prod_nonneg fun ℓ _ => Nat.cast_nonneg ℓ)]
      have hfac_ge : 1 - 1 / ((p : ℝ) - 1) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ (-σ) := by
        have hpow : (p : ℝ) ^ (-1 : ℝ) ≤ (p : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        rw [Real.rpow_neg_one] at hpow
        have h1 : 1 - 1 / ((p : ℝ) - 1) ≤ ((p : ℝ) - 1) * (p : ℝ)⁻¹ := by
          have h1' : (p : ℝ) - 1 ≠ 0 := by linarith
          rw [show (1 : ℝ) - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) by field_simp [h1']; ring]
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hp_pos]
          nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
      calc (1 - 1 / ((p : ℝ) - 1)) * ((∏ ℓ ∈ u, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ u, (ℓ : ℝ)) ^ (-σ))
          ≤ (((p : ℝ) - 1) * (p : ℝ) ^ (-σ)) * ((∏ ℓ ∈ u, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ u, (ℓ : ℝ)) ^ (-σ)) :=
            mul_le_mul_of_nonneg_right hfac_ge (by
              have := effInterpWeight_nonneg false (σ := σ) huE
              rwa [effInterpWeight_false_eq] at this)
        _ = ((p : ℝ) - 1) * (∏ ℓ ∈ u, ((ℓ : ℝ) - 1)) * ((p : ℝ) ^ (-σ) * (∏ ℓ ∈ u, (ℓ : ℝ)) ^ (-σ)) := by ring

theorem effInterpWeight_full_deletion_contraction (prim : Bool) (coeff : Finset ℕ → ℝ) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {E R : Finset ℕ} (hE : ∀ p ∈ E, 3 ≤ p) (hR : R ⊆ E) :
    (∏ p ∈ R, (1 - 1 / ((p : ℝ) - 1))) *
        fullConductorSum (upperConductorCoeff coeff (E \ R)) (effInterpWeight prim σ) (E \ R) ≤
      fullConductorSum (upperConductorCoeff coeff E) (effInterpWeight prim σ) E := by
  refine iterate_fullConductorSum_deletions coeff (effInterpWeight prim σ)
    (fun p => 1 - 1 / ((p : ℝ) - 1)) E R hR ?_ ?_ ?_
  · intro p hp
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE p hp
    have hpos : 0 < (p : ℝ) - 1 := by linarith
    have hle1 : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    exact ⟨by linarith, sub_le_self 1 (by positivity)⟩
  · intro u hu; exact effInterpWeight_nonneg prim fun p hp => hE p (hu hp)
  · intro p hpE u hu
    have hpU : p ∉ u := fun h => (Finset.notMem_erase p E) (hu h)
    have huE : ∀ ℓ ∈ u, 3 ≤ ℓ := fun ℓ hℓ => hE ℓ ((Finset.erase_subset p E) (hu hℓ))
    cases prim with
    | true =>
      rw [effInterpWeight_true_eq, effInterpWeight_true_eq, primInterpWeight_insert (hE p hpE) huE hpU]
      exact mul_le_mul_of_nonneg_right (primitive_moment_real_step (hE p hpE) hσ0 hσ1)
        (primInterpWeight_nonneg huE)
    | false =>
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE p hpE
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [effInterpWeight_false_eq, effInterpWeight_false_eq,
        Finset.prod_insert hpU, Finset.prod_insert hpU,
        Real.mul_rpow hp_pos.le (Finset.prod_nonneg fun ℓ _ => Nat.cast_nonneg ℓ)]
      have hfac_ge : 1 - 1 / ((p : ℝ) - 1) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ (-σ) := by
        have hpow : (p : ℝ) ^ (-1 : ℝ) ≤ (p : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        rw [Real.rpow_neg_one] at hpow
        have h1 : 1 - 1 / ((p : ℝ) - 1) ≤ ((p : ℝ) - 1) * (p : ℝ)⁻¹ := by
          have h1' : (p : ℝ) - 1 ≠ 0 := by linarith
          rw [show (1 : ℝ) - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) by field_simp [h1']; ring]
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hp_pos]
          nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
      calc (1 - 1 / ((p : ℝ) - 1)) * ((∏ ℓ ∈ u, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ u, (ℓ : ℝ)) ^ (-σ))
          ≤ (((p : ℝ) - 1) * (p : ℝ) ^ (-σ)) * ((∏ ℓ ∈ u, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ u, (ℓ : ℝ)) ^ (-σ)) :=
            mul_le_mul_of_nonneg_right hfac_ge (by
              have := effInterpWeight_nonneg false (σ := σ) huE
              rwa [effInterpWeight_false_eq] at this)
        _ = ((p : ℝ) - 1) * (∏ ℓ ∈ u, ((ℓ : ℝ) - 1)) * ((p : ℝ) ^ (-σ) * (∏ ℓ ∈ u, (ℓ : ℝ)) ^ (-σ)) := by ring

def primeCharSum (P : Finset ℕ) (w : ℕ → ℝ) {d : ℕ} (χ : DirichletCharacter ℂ d) (t : ℝ) : ℂ :=
  ∑ p ∈ P, ((w p : ℝ) : ℂ) * χ (p : ZMod d) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))

private lemma norm_prime_cpow_neg_half (p : ℕ) (hp : 0 < p) (t : ℝ) :
    ‖(p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ = 1 / Real.sqrt (p : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpR]
  have hre : (-((1 / 2 : ℂ) + (t : ℂ) * I)).re = -(1 / 2 : ℝ) := by simp
  rw [hre, Real.rpow_neg hpR.le, ← Real.sqrt_eq_rpow, one_div]

private lemma sum_all_char_mul_star {d : ℕ} [NeZero d] {p q : ℕ}
    (hp : Nat.Coprime p d) (hq : Nat.Coprime q d) :
    ∑ χ : DirichletCharacter ℂ d, χ (p : ZMod d) * star (χ (q : ZMod d)) =
      if d ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d : ℂ) else 0 := by
  obtain ⟨up, hup⟩ := (ZMod.isUnit_iff_coprime p d).mpr hp
  obtain ⟨uq, huq⟩ := (ZMod.isUnit_iff_coprime q d).mpr hq
  have hmul : ∀ χ : DirichletCharacter ℂ d,
      χ (p : ZMod d) * star (χ (q : ZMod d)) = χ (uq.val)⁻¹ * χ (p : ZMod d) := by
    intro χ
    rw [mul_comm, ← huq]
    congr 1
    have hunit : ‖χ uq.val‖ = 1 := χ.unit_norm_eq_one uq
    have hmul_s : χ uq.val * star (χ uq.val) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]; norm_num
    have hmul_i : χ uq.val * χ (uq.val)⁻¹ = 1 := by
      rw [← map_mul, ZMod.inv_coe_unit, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hne0 : χ uq.val ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul_s; exact zero_ne_one hmul_s
    exact mul_left_cancel₀ hne0 (hmul_s.trans hmul_i.symm)
  simp_rw [hmul]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Units.isUnit uq) (p : ZMod d), huq]
  have hiff : (q : ZMod d) = (p : ZMod d) ↔ d ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) := by
    rw [eq_comm, zmod_eq_iff_dvd_natAbs]
  simp only [hiff]

private lemma totient_prod_primes (U : Finset ℕ) (hU : ∀ ℓ ∈ U, ℓ.Prime) :
    (Nat.totient (∏ ℓ ∈ U, ℓ) : ℝ) = ∏ ℓ ∈ U, ((ℓ : ℝ) - 1) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert ℓ s hℓs ih =>
    have hℓ_pr : ℓ.Prime := hU ℓ (Finset.mem_insert_self ℓ s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr => hU r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime ℓ (∏ r ∈ s, r) :=
      Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes hℓ_pr (hs_pr r hr)).mpr (fun heq => hℓs (heq ▸ hr))
    rw [Finset.prod_insert hℓs, Finset.prod_insert hℓs, Nat.totient_mul hcop,
      Nat.totient_prime hℓ_pr, Nat.cast_mul, ih hs_pr, Nat.cast_sub hℓ_pr.one_lt.le, Nat.cast_one]

theorem mixed_char_l2_bound (prim : Bool)
    (U_h D_t : Finset ℕ)
    (hUh_pr : ∀ ℓ ∈ U_h, ℓ.Prime) (hUh3 : ∀ ℓ ∈ U_h, 3 ≤ ℓ)
    (hDt_pr : ∀ ℓ ∈ D_t, ℓ.Prime) (hDt3 : ∀ ℓ ∈ D_t, 3 ≤ ℓ)
    (hdisj : Disjoint U_h D_t)
    (P : Finset ℕ) (hP_pos : ∀ p ∈ P, 0 < p)
    (hP_cop : ∀ p ∈ P, Nat.Coprime p ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)))
    (a : ℕ → ℝ) (ha0 : ∀ p ∈ P, 0 ≤ a p)
    (M_diag M_off : ℝ) (hMd_nn : 0 ≤ M_diag) (hMo_nn : 0 ≤ M_off)
    (hdiag : ∑ p ∈ P, a p ^ 2 / (p : ℝ) ≤ M_diag)
    (hoff : ∀ G ∈ U_h.powerset,
      ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ ((∏ ℓ ∈ G, ℓ) * (∏ ℓ ∈ D_t, ℓ)) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
          a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤
        M_off / ((∏ ℓ ∈ G, (ℓ : ℝ)) * (∏ ℓ ∈ D_t, (ℓ : ℝ))))
    (t : ℝ) :
    let u_h := ∏ ℓ ∈ U_h, ℓ
    let d_t := ∏ ℓ ∈ D_t, ℓ
    let avg := (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) *
      ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2
    avg ≤ effDiagFactor prim U_h * M_diag + (effSpaceFactor prim U_h / (d_t : ℝ)) * M_off ∧
    Real.sqrt avg ≤
      Real.sqrt (effDiagFactor prim U_h) * Real.sqrt M_diag +
      Real.sqrt (effSpaceFactor prim U_h / (d_t : ℝ)) * Real.sqrt M_off := by
  intro u_h d_t avg
  have hu_ne : NeZero u_h := ⟨(prod_primes_pos hUh_pr).ne'⟩
  have hd_ne : NeZero d_t := ⟨(prod_primes_pos hDt_pr).ne'⟩
  have hdt_pos : (0 : ℝ) < (d_t : ℝ) := Nat.cast_pos.mpr (prod_primes_pos hDt_pr)
  have hphi_u_pos : 0 < ∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1) := Finset.prod_pos fun ℓ hℓ => by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hUh3 ℓ hℓ
    linarith
  have hphi_d_pos : 0 < ∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1) := Finset.prod_pos fun ℓ hℓ => by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hDt3 ℓ hℓ
    linarith
  have htot_u : (Nat.totient u_h : ℝ) = ∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1) := totient_prod_primes U_h hUh_pr
  have htot_d : (Nat.totient d_t : ℝ) = ∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1) := totient_prod_primes D_t hDt_pr
  have hcop_ud : Nat.Coprime u_h d_t :=
    Nat.Coprime.prod_left fun ℓ₁ h₁ => Nat.Coprime.prod_right fun ℓ₂ h₂ =>
      (Nat.coprime_primes (hUh_pr ℓ₁ h₁) (hDt_pr ℓ₂ h₂)).mpr
        (fun heq => Finset.disjoint_left.mp hdisj h₁ (heq ▸ h₂))
  have havg_nn : 0 ≤ avg := by
    dsimp [avg]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

  have hP_cop_u : ∀ p ∈ P, Nat.Coprime p u_h := fun p hp =>
    (hP_cop p hp).coprime_dvd_right (dvd_mul_right u_h d_t)
  have hP_cop_d : ∀ p ∈ P, Nat.Coprime p d_t := fun p hp =>
    (hP_cop p hp).coprime_dvd_right (dvd_mul_left d_t u_h)
  have hexpand_sq : ∀ (ψ_h : DirichletCharacter ℂ u_h) (χ_t : DirichletCharacter ℂ d_t),
      ((‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ P, ∑ q ∈ P,
          (((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
            star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
          (ψ_h (p : ZMod u_h) * star (ψ_h (q : ZMod u_h))) *
          (χ_t (p : ZMod d_t) * star (χ_t (q : ZMod d_t))) := by
    intro ψ_h χ_t
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
    unfold primeCharSum
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    rw [coprimeDirichletCharMul_eval_nat ψ_h χ_t (hP_cop p hp),
      coprimeDirichletCharMul_eval_nat ψ_h χ_t (hP_cop q hq)]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hmain : avg ≤ effDiagFactor prim U_h * M_diag + (effSpaceFactor prim U_h / (d_t : ℝ)) * M_off := by
    cases prim with
    | true =>

      have hsumC :
          ((∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
              ∑ χ_t : DirichletCharacter ℂ d_t,
                ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 : ℝ) : ℂ) =
          ∑ p ∈ P, ∑ q ∈ P,
            (((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
              star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
            (∏ ℓ ∈ U_h, (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then ((ℓ - 2 : ℕ) : ℂ) else -1)) *
            (if d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d_t : ℂ) else 0) := by
        rw [Complex.ofReal_sum]
        simp_rw [Complex.ofReal_sum, hexpand_sq]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive)) (t := P)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hfac :
            ∑ χ_t : DirichletCharacter ℂ d_t,
              ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
                (((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                  star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                (ψ_h (p : ZMod u_h) * star (ψ_h (q : ZMod u_h))) *
                (χ_t (p : ZMod d_t) * star (χ_t (q : ZMod d_t))) =
            (((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
              star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
            (∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
              ψ_h (p : ZMod u_h) * star (ψ_h (q : ZMod u_h))) *
            (∑ χ_t : DirichletCharacter ℂ d_t,
              χ_t (p : ZMod d_t) * star (χ_t (q : ZMod d_t))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ_t _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfac, sum_primitive_char_prod_primes U_h hUh_pr (hP_cop_u p hp) (hP_cop_u q hq),
          sum_all_char_mul_star (hP_cop_d p hp) (hP_cop_d q hq)]
      have hS_nn : 0 ≤ ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
          ∑ χ_t : DirichletCharacter ℂ d_t,
            ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnorm_le :
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
            ∑ χ_t : DirichletCharacter ℂ d_t,
              ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 ≤
          (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)) *
            ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) * (∑ p ∈ P, a p ^ 2 / (p : ℝ)) +
              ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
                  ∏ ℓ ∈ U_h, (1 + ((ℓ : ℝ) - 3) * (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0))) := by
        have hnorm_eq :
            ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
              ∑ χ_t : DirichletCharacter ℂ d_t,
                ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 =
            ‖((∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
              ∑ χ_t : DirichletCharacter ℂ d_t,
                ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hS_nn]
        rw [hnorm_eq, hsumC]
        calc ‖∑ p ∈ P, ∑ q ∈ P, _‖
            ≤ ∑ p ∈ P, ∑ q ∈ P,
                ‖(((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                  star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                (∏ ℓ ∈ U_h, (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then ((ℓ - 2 : ℕ) : ℂ) else -1)) *
                (if d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d_t : ℂ) else 0)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
          _ = (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)) *
                ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) * (∑ p ∈ P, a p ^ 2 / (p : ℝ)) +
                  ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                    (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
                      ∏ ℓ ∈ U_h, (1 + ((ℓ : ℝ) - 3) * (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0))) := by
              rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p hp => ?_
              have hsplit_q :
                  ∑ q ∈ P,
                    ‖(((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                      star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                    (∏ ℓ ∈ U_h, (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then ((ℓ - 2 : ℕ) : ℂ) else -1)) *
                    (if d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d_t : ℂ) else 0)‖ =
                  ‖(((a p * a p : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                    star ((p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                  (∏ ℓ ∈ U_h, (if ℓ ∣ Int.natAbs ((p : ℤ) - (p : ℤ)) then ((ℓ - 2 : ℕ) : ℂ) else -1)) *
                  (if d_t ∣ Int.natAbs ((p : ℤ) - (p : ℤ)) then (Nat.totient d_t : ℂ) else 0)‖ +
                  ∑ q ∈ P.filter (fun q => q ≠ p),
                    ‖(((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                      star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                    (∏ ℓ ∈ U_h, (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then ((ℓ - 2 : ℕ) : ℂ) else -1)) *
                    (if d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d_t : ℂ) else 0)‖ := by
                rw [← Finset.add_sum_erase _ _ hp]
                congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext q; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
              rw [hsplit_q]
              congr 1
              · simp only [sub_self, Int.natAbs_zero, dvd_zero, ↓reduceIte, norm_mul,
                  Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (ha0 p hp) (ha0 p hp)),
                  norm_star, norm_prime_cpow_neg_half p (hP_pos p hp) t, norm_prod,
                  Complex.norm_natCast, htot_d]
                have hsq_p : (1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) = 1 / (p : ℝ) := by
                  rw [one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg p)]
                have hprod_u : (∏ ℓ ∈ U_h, ((ℓ - 2 : ℕ) : ℝ)) = ∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2) :=
                  Finset.prod_congr rfl fun ℓ hℓ => by rw [Nat.cast_sub (by have := hUh3 ℓ hℓ; lia), Nat.cast_ofNat]
                rw [hprod_u]
                calc a p * a p * (1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) *
                        (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))
                    = (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) *
                        (a p * a p * ((1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)))) := by ring
                  _ = (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) * (a p ^ 2 / (p : ℝ)) := by
                        rw [hsq_p]; ring
              · rw [Finset.mul_sum, Finset.sum_filter (p := fun q => q ≠ p ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                  Finset.sum_filter (p := fun q => q ≠ p)]
                refine Finset.sum_congr rfl fun q hq => ?_
                by_cases hne : q ≠ p
                · by_cases hd : d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))
                  · have hqne : (q ≠ p) ↔ True := iff_true_intro hne
                    have hqhd : (d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))) ↔ True := iff_true_intro hd
                    simp only [hqne, hqhd, and_self, ↓reduceIte, norm_mul, Complex.norm_real,
                      Real.norm_of_nonneg (mul_nonneg (ha0 p hp) (ha0 q hq)), norm_star,
                      norm_prime_cpow_neg_half p (hP_pos p hp) t,
                      norm_prime_cpow_neg_half q (hP_pos q hq) t, norm_prod,
                      Complex.norm_natCast, htot_d]
                    have hnorm_u :
                        ∏ ℓ ∈ U_h, ‖if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then ((ℓ - 2 : ℕ) : ℂ) else -1‖ =
                        ∏ ℓ ∈ U_h, (1 + ((ℓ : ℝ) - 3) * (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)) :=
                      Finset.prod_congr rfl fun ℓ hℓ => norm_prime_primitive_orthog (hUh3 ℓ hℓ) _
                    rw [hnorm_u, Real.sqrt_mul (Nat.cast_nonneg p)]
                    ring
                  · simp [hne, hd]
                · simp [hne]

      have hoff_tot :
          ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
            (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
              ∏ ℓ ∈ U_h, (1 + ((ℓ : ℝ) - 3) * (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)) ≤
          ((∏ ℓ ∈ U_h, (2 * (ℓ : ℝ) - 3) / (ℓ : ℝ)) / (d_t : ℝ)) * M_off := by
        have hexp :
            ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
              (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
                ∏ ℓ ∈ U_h, (1 + ((ℓ : ℝ) - 3) * (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)) =
            ∑ G ∈ U_h.powerset, (∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) *
              ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ ((∏ ℓ ∈ G, ℓ) * d_t) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ)) := by
          calc _ = ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                ∑ G ∈ U_h.powerset, (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
                  ((∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) * (if (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)) := by
                refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                rw [prod_one_add_dvd_eq_sum_powerset U_h hUh_pr, Finset.mul_sum]
            _ = ∑ p ∈ P, ∑ G ∈ U_h.powerset,
                  ∑ q ∈ P.filter (fun q => q ≠ p ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                    (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
                      ((∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) * (if (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)) :=
                Finset.sum_congr rfl fun p _ => Finset.sum_comm
            _ = ∑ G ∈ U_h.powerset, ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                  (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
                    ((∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) * (if (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)) :=
                Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun G hG => ?_
                have hcop_Gd : Nat.Coprime (∏ ℓ ∈ G, ℓ) d_t :=
                  hcop_ud.coprime_dvd_left (prod_dvd_prod_of_subset (Finset.mem_powerset.mp hG))
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
                refine Finset.sum_congr rfl fun q _ => ?_
                have hmul_dvd : ((∏ ℓ ∈ G, ℓ) * d_t) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) ↔
                    d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) ∧ (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) :=
                  ⟨fun h => ⟨dvd_of_mul_left_dvd h, dvd_of_mul_right_dvd h⟩,
                   fun ⟨hd, hG'⟩ => hcop_Gd.mul_dvd_of_dvd_of_dvd hG' hd⟩
                by_cases h1 : q ≠ p <;> by_cases h2 : d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) <;>
                  by_cases h3 : (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) <;>
                  simp [h1, h2, h3, hmul_dvd]
                ring
        rw [hexp, ← sum_powerset_primSpace_eq U_h (fun ℓ hℓ => (hUh_pr ℓ hℓ).pos),
          Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_le_sum fun G hG => ?_
        have hG3 : ∀ ℓ ∈ G, 0 ≤ (ℓ : ℝ) - 3 := fun ℓ hℓ => by
          have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hUh3 ℓ ((Finset.mem_powerset.mp hG) hℓ)
          linarith
        have hcast_d : (∏ ℓ ∈ D_t, (ℓ : ℝ)) = (d_t : ℝ) := by dsimp [d_t]; rw [Nat.cast_prod]
        have hG_bd := hoff G hG
        rw [hcast_d] at hG_bd
        calc (∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) *
                ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ ((∏ ℓ ∈ G, ℓ) * d_t) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                  a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))
            ≤ (∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) * (M_off / ((∏ ℓ ∈ G, (ℓ : ℝ)) * (d_t : ℝ))) :=
              mul_le_mul_of_nonneg_left hG_bd (Finset.prod_nonneg hG3)
          _ = ((∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) / (∏ ℓ ∈ G, (ℓ : ℝ)) / (d_t : ℝ)) * M_off := by ring
      have hdiag_fac : (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) / (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) = primDiagFactor U_h := by
        unfold primDiagFactor; rw [Finset.prod_div_distrib]
      have hspace_fac : (∏ ℓ ∈ U_h, (2 * (ℓ : ℝ) - 3) / (ℓ : ℝ)) / (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) = primSpaceFactor U_h := by
        unfold primSpaceFactor; rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun ℓ _ => div_div _ _ _
      have hD_nn : 0 ≤ ∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2) := Finset.prod_nonneg fun ℓ hℓ => by
        have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hUh3 ℓ hℓ
        linarith
      dsimp only [avg, effDiagFactor, effSpaceFactor]
      simp only [↓reduceIte]
      calc (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) * _
          ≤ (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) *
              ((∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)) *
                ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) * M_diag +
                  ((∏ ℓ ∈ U_h, (2 * (ℓ : ℝ) - 3) / (ℓ : ℝ)) / (d_t : ℝ)) * M_off)) :=
            mul_le_mul_of_nonneg_left (hnorm_le.trans (mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hdiag hD_nn) hoff_tot) hphi_d_pos.le)) (by positivity)
        _ = ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) / (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1))) * M_diag +
              (((∏ ℓ ∈ U_h, (2 * (ℓ : ℝ) - 3) / (ℓ : ℝ)) / (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1))) / (d_t : ℝ)) * M_off := by
            field_simp [hphi_u_pos.ne', hphi_d_pos.ne', hdt_pos.ne']
        _ = primDiagFactor U_h * M_diag + (primSpaceFactor U_h / (d_t : ℝ)) * M_off := by
            rw [hdiag_fac, hspace_fac]
    | false =>

      have henlarge :
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
            ∑ χ_t : DirichletCharacter ℂ d_t,
              ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 ≤
          ∑ ψ_h : DirichletCharacter ℂ u_h,
            ∑ χ_t : DirichletCharacter ℂ d_t,
              ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsum_allC :
          ((∑ ψ_h : DirichletCharacter ℂ u_h, ∑ χ_t : DirichletCharacter ℂ d_t,
              ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 : ℝ) : ℂ) =
          ∑ p ∈ P, ∑ q ∈ P,
            (((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
              star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
            (if u_h ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient u_h : ℂ) else 0) *
            (if d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d_t : ℂ) else 0) := by
        rw [Complex.ofReal_sum]
        simp_rw [Complex.ofReal_sum, hexpand_sq]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (DirichletCharacter ℂ u_h))) (t := P)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hfac :
            ∑ χ_t : DirichletCharacter ℂ d_t, ∑ ψ_h : DirichletCharacter ℂ u_h,
              (((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
              (ψ_h (p : ZMod u_h) * star (ψ_h (q : ZMod u_h))) *
              (χ_t (p : ZMod d_t) * star (χ_t (q : ZMod d_t))) =
            (((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
              star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
            (∑ ψ_h : DirichletCharacter ℂ u_h, ψ_h (p : ZMod u_h) * star (ψ_h (q : ZMod u_h))) *
            (∑ χ_t : DirichletCharacter ℂ d_t, χ_t (p : ZMod d_t) * star (χ_t (q : ZMod d_t))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ_t _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfac, sum_all_char_mul_star (hP_cop_u p hp) (hP_cop_u q hq),
          sum_all_char_mul_star (hP_cop_d p hp) (hP_cop_d q hq)]
      have hSall_nn : 0 ≤ ∑ ψ_h : DirichletCharacter ℂ u_h, ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hall_le :
          ∑ ψ_h : DirichletCharacter ℂ u_h, ∑ χ_t : DirichletCharacter ℂ d_t,
            ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 ≤
          ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) *
            ((∑ p ∈ P, a p ^ 2 / (p : ℝ)) +
              ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ (u_h * d_t) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) := by
        have hnorm_eq :
            ∑ ψ_h : DirichletCharacter ℂ u_h, ∑ χ_t : DirichletCharacter ℂ d_t,
              ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 =
            ‖((∑ ψ_h : DirichletCharacter ℂ u_h, ∑ χ_t : DirichletCharacter ℂ d_t,
              ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hSall_nn]
        rw [hnorm_eq, hsum_allC]
        calc ‖∑ p ∈ P, ∑ q ∈ P, _‖
            ≤ ∑ p ∈ P, ∑ q ∈ P,
                ‖(((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                  star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                (if u_h ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient u_h : ℂ) else 0) *
                (if d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d_t : ℂ) else 0)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
          _ = _ := by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p hp => ?_
              have hsplit_q :
                  ∑ q ∈ P, ‖(((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                      star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                    (if u_h ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient u_h : ℂ) else 0) *
                    (if d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d_t : ℂ) else 0)‖ =
                  ‖(((a p * a p : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                    star ((p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                  (if u_h ∣ Int.natAbs ((p : ℤ) - (p : ℤ)) then (Nat.totient u_h : ℂ) else 0) *
                  (if d_t ∣ Int.natAbs ((p : ℤ) - (p : ℤ)) then (Nat.totient d_t : ℂ) else 0)‖ +
                  ∑ q ∈ P.filter (fun q => q ≠ p),
                    ‖(((a p * a q : ℝ) : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
                      star ((q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
                    (if u_h ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient u_h : ℂ) else 0) *
                    (if d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (Nat.totient d_t : ℂ) else 0)‖ := by
                rw [← Finset.add_sum_erase _ _ hp]
                congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext q; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
              rw [hsplit_q]
              congr 1
              · simp only [sub_self, Int.natAbs_zero, dvd_zero, ↓reduceIte, norm_mul,
                  Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (ha0 p hp) (ha0 p hp)),
                  norm_star, norm_prime_cpow_neg_half p (hP_pos p hp) t, Complex.norm_natCast,
                  htot_u, htot_d]
                have hsq_p : (1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) = 1 / (p : ℝ) := by
                  rw [one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg p)]
                calc a p * a p * (1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) *
                        (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))
                    = ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) *
                        (a p * a p * ((1 / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)))) := by ring
                  _ = _ := by rw [hsq_p]; ring
              · rw [Finset.mul_sum, Finset.sum_filter (p := fun q => q ≠ p ∧ (u_h * d_t) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                  Finset.sum_filter (p := fun q => q ≠ p)]
                refine Finset.sum_congr rfl fun q hq => ?_
                have hmul_dvd : (u_h * d_t) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) ↔
                    u_h ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) ∧ d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) :=
                  ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
                   fun ⟨h1, h2⟩ => hcop_ud.mul_dvd_of_dvd_of_dvd h1 h2⟩
                by_cases hne : q ≠ p <;> by_cases h1 : u_h ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) <;>
                  by_cases h2 : d_t ∣ Int.natAbs ((p : ℤ) - (q : ℤ))
                · have hqne : (q ≠ p) ↔ True := iff_true_intro hne
                  simp only [hqne, h1, h2, hmul_dvd, and_self, ↓reduceIte, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (mul_nonneg (ha0 p hp) (ha0 q hq)), norm_star,
                    norm_prime_cpow_neg_half p (hP_pos p hp) t,
                    norm_prime_cpow_neg_half q (hP_pos q hq) t, Complex.norm_natCast,
                    htot_u, htot_d]
                  rw [Real.sqrt_mul (Nat.cast_nonneg p)]
                  ring
                all_goals simp [hne, h1, h2, hmul_dvd]
      have hoff_U := hoff U_h (Finset.mem_powerset.mpr (Finset.Subset.refl U_h))
      have hcast_d : (∏ ℓ ∈ D_t, (ℓ : ℝ)) = (d_t : ℝ) := by dsimp [d_t]; rw [Nat.cast_prod]
      rw [hcast_d] at hoff_U
      dsimp only [avg, effDiagFactor, effSpaceFactor]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      have hprod_uh_pos : (0 : ℝ) < ∏ ℓ ∈ U_h, (ℓ : ℝ) :=
        Finset.prod_pos fun ℓ hℓ => Nat.cast_pos.mpr (hUh_pr ℓ hℓ).pos
      calc (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) * _
          ≤ (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) *
              (((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) *
                (M_diag + M_off / ((∏ ℓ ∈ U_h, (ℓ : ℝ)) * (d_t : ℝ)))) :=
            mul_le_mul_of_nonneg_left (henlarge.trans (hall_le.trans
              (mul_le_mul_of_nonneg_left (add_le_add hdiag hoff_U) (mul_nonneg hphi_u_pos.le hphi_d_pos.le))))
              (by positivity)
        _ = M_diag + (1 / (∏ ℓ ∈ U_h, (ℓ : ℝ)) / (d_t : ℝ)) * M_off := by
            field_simp [hphi_u_pos.ne', hphi_d_pos.ne', hdt_pos.ne', hprod_uh_pos.ne']
  refine ⟨hmain, ?_⟩
  have hD_nn := effDiagFactor_nonneg prim hUh3
  have hC_nn := effSpaceFactor_nonneg prim hUh3
  have hrhs_nn : 0 ≤ Real.sqrt (effDiagFactor prim U_h) * Real.sqrt M_diag +
      Real.sqrt (effSpaceFactor prim U_h / (d_t : ℝ)) * Real.sqrt M_off := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nn, hmain.trans ?_⟩
  have hsq1 : (Real.sqrt (effDiagFactor prim U_h) * Real.sqrt M_diag) ^ 2 = effDiagFactor prim U_h * M_diag := by
    rw [mul_pow, Real.sq_sqrt hD_nn, Real.sq_sqrt hMd_nn]
  have hsq2 : (Real.sqrt (effSpaceFactor prim U_h / (d_t : ℝ)) * Real.sqrt M_off) ^ 2 =
      (effSpaceFactor prim U_h / (d_t : ℝ)) * M_off := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hC_nn hdt_pos.le), Real.sq_sqrt hMo_nn]
  have hcross : 0 ≤ (Real.sqrt (effDiagFactor prim U_h) * Real.sqrt M_diag) *
      (Real.sqrt (effSpaceFactor prim U_h / (d_t : ℝ)) * Real.sqrt M_off) := by positivity
  nlinarith

theorem mixed_char_l1_bound (prim : Bool)
    (U_h D_t : Finset ℕ)
    (hUh_pr : ∀ ℓ ∈ U_h, ℓ.Prime) (hUh3 : ∀ ℓ ∈ U_h, 3 ≤ ℓ)
    (hDt_pr : ∀ ℓ ∈ D_t, ℓ.Prime) (hDt3 : ∀ ℓ ∈ D_t, 3 ≤ ℓ)
    (hdisj : Disjoint U_h D_t)
    (P : Finset ℕ) (hP_pos : ∀ p ∈ P, 0 < p)
    (hP_cop : ∀ p ∈ P, Nat.Coprime p ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)))
    (a : ℕ → ℝ) (ha0 : ∀ p ∈ P, 0 ≤ a p)
    (M_diag M_off : ℝ) (hMd_nn : 0 ≤ M_diag) (hMo_nn : 0 ≤ M_off)
    (hdiag : ∑ p ∈ P, a p ^ 2 / (p : ℝ) ≤ M_diag)
    (hoff : ∀ G ∈ U_h.powerset,
      ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ ((∏ ℓ ∈ G, ℓ) * (∏ ℓ ∈ D_t, ℓ)) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
          a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤
        M_off / ((∏ ℓ ∈ G, (ℓ : ℝ)) * (∏ ℓ ∈ D_t, (ℓ : ℝ))))
    (t : ℝ) :
    let u_h := ∏ ℓ ∈ U_h, ℓ
    let d_t := ∏ ℓ ∈ D_t, ℓ
    (1 / (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) *
      ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ≤
      effInterpWeight prim 0 U_h * Real.sqrt M_diag +
      effInterpWeight prim (1 / 2) U_h * (d_t : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt M_off := by
  intro u_h d_t
  have hu_ne : NeZero u_h := ⟨(prod_primes_pos hUh_pr).ne'⟩
  have hd_ne : NeZero d_t := ⟨(prod_primes_pos hDt_pr).ne'⟩
  have hdt_pos : (0 : ℝ) < (d_t : ℝ) := Nat.cast_pos.mpr (prod_primes_pos hDt_pr)
  have hphi_u_pos : 0 < ∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1) := Finset.prod_pos fun ℓ hℓ => by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hUh3 ℓ hℓ
    linarith
  have hphi_d_pos : 0 < ∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1) := Finset.prod_pos fun ℓ hℓ => by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hDt3 ℓ hℓ
    linarith
  set S_idx := ((Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive)) ×ˢ
    (Finset.univ : Finset (DirichletCharacter ℂ d_t))
  have hcard_dt : ((Finset.univ : Finset (DirichletCharacter ℂ d_t)).card : ℝ) = ∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1) := by
    have h1 : Fintype.card (DirichletCharacter ℂ d_t) = Nat.totient d_t := by
      obtain ⟨e⟩ := DirichletCharacter.mulEquiv_units (R := ℂ) (n := d_t)
      rw [Fintype.card_congr e.toEquiv, ZMod.card_units_eq_totient]
    rw [Finset.card_univ, h1, totient_prod_primes D_t hDt_pr]
  have hcard_S : (S_idx.card : ℝ) = (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)) := by
    rw [Finset.card_product, Nat.cast_mul, card_primitive_char_prod_primes U_h hUh_pr, hcard_dt]
  have hcard_le : (S_idx.card : ℝ) ≤ (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * effDiagFactor prim U_h * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)) := by
    rw [hcard_S]
    cases prim with
    | true =>
      dsimp [effDiagFactor, primDiagFactor]
      rw [Finset.prod_div_distrib]
      have : (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) / (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1))) =
          ∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2) := mul_div_cancel₀ _ hphi_u_pos.ne'
      rw [this]
    | false =>
      dsimp [effDiagFactor]; rw [mul_one]
      refine mul_le_mul_of_nonneg_right ?_ hphi_d_pos.le
      exact prod_le_prod_real U_h
        (fun ℓ hℓ => by
          have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hUh3 ℓ hℓ
          linarith)
        (fun ℓ _ => by linarith)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_idx (fun _ => (1 : ℝ))
    (fun pair => ‖primeCharSum P a (coprimeDirichletCharMul pair.1 pair.2) t‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum_nn : 0 ≤ ∑ pair ∈ S_idx, ‖primeCharSum P a (coprimeDirichletCharMul pair.1 pair.2) t‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq_sum_eq :
      ∑ pair ∈ S_idx, ‖primeCharSum P a (coprimeDirichletCharMul pair.1 pair.2) t‖ ^ 2 =
      ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 := Finset.sum_product ..
  have hsum_eq :
      ∑ pair ∈ S_idx, ‖primeCharSum P a (coprimeDirichletCharMul pair.1 pair.2) t‖ =
      ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ := Finset.sum_product ..
  have hl2 := (mixed_char_l2_bound prim U_h D_t hUh_pr hUh3 hDt_pr hDt3 hdisj P hP_pos hP_cop a ha0
    M_diag M_off hMd_nn hMo_nn hdiag hoff t).2
  set avg := (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) *
    ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
      ∑ χ_t : DirichletCharacter ℂ d_t,
        ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2
  have havg_nn : 0 ≤ avg := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsq_eq_mul :
      ∑ pair ∈ S_idx, ‖primeCharSum P a (coprimeDirichletCharMul pair.1 pair.2) t‖ ^ 2 =
      ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) * avg := by
    rw [hsq_sum_eq]; dsimp [avg]; field_simp [hphi_u_pos.ne', hphi_d_pos.ne']
  have hsum_le_sqrt :
      ∑ pair ∈ S_idx, ‖primeCharSum P a (coprimeDirichletCharMul pair.1 pair.2) t‖ ≤
      ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) * Real.sqrt (effDiagFactor prim U_h) *
        Real.sqrt avg := by
    have hD_nn := effDiagFactor_nonneg prim hUh3
    have hrhs_nn : 0 ≤ ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) *
        Real.sqrt (effDiagFactor prim U_h) * Real.sqrt avg := by positivity
    rw [← sq_le_sq₀ hsum_nn hrhs_nn]
    refine hcs.trans ?_
    rw [hsq_eq_mul]
    have hprod_le :
        (S_idx.card : ℝ) * (((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) * avg) ≤
        ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * effDiagFactor prim U_h * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) *
          (((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) * avg) :=
      mul_le_mul_of_nonneg_right hcard_le (by positivity)
    refine hprod_le.trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt hD_nn, Real.sq_sqrt havg_nn]; ring
  rw [← hsum_eq]
  have hD_nn := effDiagFactor_nonneg prim hUh3
  have hC_nn := effSpaceFactor_nonneg prim hUh3
  calc (1 / (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) * ∑ pair ∈ S_idx, ‖primeCharSum P a (coprimeDirichletCharMul pair.1 pair.2) t‖
      ≤ (1 / (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) *
          (((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) * Real.sqrt (effDiagFactor prim U_h) *
            Real.sqrt avg) := mul_le_mul_of_nonneg_left hsum_le_sqrt (by positivity)
    _ = (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * Real.sqrt (effDiagFactor prim U_h) * Real.sqrt avg := by
          field_simp [hphi_d_pos.ne']
    _ ≤ (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * Real.sqrt (effDiagFactor prim U_h) *
          (Real.sqrt (effDiagFactor prim U_h) * Real.sqrt M_diag +
            Real.sqrt (effSpaceFactor prim U_h / (d_t : ℝ)) * Real.sqrt M_off) :=
          mul_le_mul_of_nonneg_left hl2 (by positivity)
    _ = effInterpWeight prim 0 U_h * Real.sqrt M_diag +
          effInterpWeight prim (1 / 2) U_h * (d_t : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt M_off := by
          unfold effInterpWeight
          rw [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one,
            show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
            ← Real.sqrt_eq_rpow (effDiagFactor prim U_h),
            ← Real.sqrt_eq_rpow (effSpaceFactor prim U_h),
            Real.sqrt_div hC_nn, Real.rpow_neg hdt_pos.le, ← Real.sqrt_eq_rpow (d_t : ℝ),
            mul_add]
          congr 1
          · rw [← mul_assoc, mul_assoc (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)), Real.mul_self_sqrt hD_nn]
          · rw [div_eq_mul_inv]; ring

def rosserTailEval : Bool → ℕ → List (ℕ × ℕ) → Finset ℕ → Option (Bool × ℕ × ℝ)
  | side, cap, [], _ => some (side, cap, 1)
  | false, cap, (p, cost) :: rest, D =>
    if p ∈ D then
      if cost ≤ cap ∧ 3 * cost < cap then
        match rosserTailEval true (cap - cost) rest (D.erase p) with
        | none => none
        | some (s', k', sgn) => some (s', k', -sgn)
      else none
    else rosserTailEval false cap rest D
  | true, cap, (p, cost) :: rest, D =>
    if p ∈ D then
      if cost ≤ cap then
        match rosserTailEval false (cap - cost) rest (D.erase p) with
        | none => none
        | some (s', k', sgn) => some (s', k', -sgn)
      else none
    else rosserTailEval true cap rest D

theorem rosserTailEval_spec {side : Bool} {cap : ℕ} {tailPrimes : List (ℕ × ℕ)} {D : Finset ℕ}
    {s' : Bool} {k' : ℕ} {sgn : ℝ}
    (h : rosserTailEval side cap tailPrimes D = some (s', k', sgn)) :
    k' ≤ cap ∧ |sgn| = 1 := by
  induction tailPrimes generalizing side cap D s' k' sgn with
  | nil =>
    simp only [rosserTailEval, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    simp
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    cases side with
    | false =>
      simp only [rosserTailEval] at h
      by_cases hp : p ∈ D
      · simp only [hp, ↓reduceIte] at h
        by_cases hc : cost ≤ cap ∧ 3 * cost < cap
        · simp only [hc, and_self, ↓reduceIte] at h
          cases hrec : rosserTailEval true (cap - cost) rest (D.erase p) with
          | none => simp [hrec] at h
          | some tr =>
            rcases tr with ⟨s1, k1, sg1⟩
            simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            obtain ⟨hk, hsg⟩ := ih hrec
            exact ⟨hk.trans (Nat.sub_le cap cost), by rwa [abs_neg]⟩
        · simp [hc] at h
      · simp only [hp, ↓reduceIte] at h
        exact ih h
    | true =>
      simp only [rosserTailEval] at h
      by_cases hp : p ∈ D
      · simp only [hp, ↓reduceIte] at h
        by_cases hc : cost ≤ cap
        · simp only [hc, ↓reduceIte] at h
          cases hrec : rosserTailEval false (cap - cost) rest (D.erase p) with
          | none => simp [hrec] at h
          | some tr =>
            rcases tr with ⟨s1, k1, sg1⟩
            simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            obtain ⟨hk, hsg⟩ := ih hrec
            exact ⟨hk.trans (Nat.sub_le cap cost), by rwa [abs_neg]⟩
        · simp [hc] at h
      · simp only [hp, ↓reduceIte] at h
        exact ih h

theorem rosserSubsetWeight_append_split (side : Bool) (cap : ℕ)
    (tailPrimes headPrimes : List (ℕ × ℕ))
    (hdisj : ∀ a ∈ tailPrimes, ∀ b ∈ headPrimes, a.1 ≠ b.1)
    {D_t D_h : Finset ℕ}
    (hDt : D_t ⊆ (tailPrimes.map Prod.fst).toFinset)
    (hDh : D_h ⊆ (headPrimes.map Prod.fst).toFinset) :
    rosserSubsetWeight side cap (tailPrimes ++ headPrimes) (D_t ∪ D_h) =
      match rosserTailEval side cap tailPrimes D_t with
      | none => 0
      | some (s', k', sgn) => sgn * rosserSubsetWeight s' k' headPrimes D_h := by
  induction tailPrimes generalizing side cap D_t with
  | nil =>
    have hDt0 : D_t = ∅ := Finset.subset_empty.mp (by simpa using hDt)
    subst hDt0
    simp [rosserTailEval]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    have hdisj_r : ∀ a ∈ rest, ∀ b ∈ headPrimes, a.1 ≠ b.1 :=
      fun a ha b hb => hdisj a (List.mem_cons_of_mem _ ha) b hb
    have hp_not_Dh : p ∉ D_h := fun hm => by
      obtain ⟨b, hb, hbp⟩ := List.mem_map.mp (List.mem_toFinset.mp (hDh hm))
      exact hdisj (p, cost) (by simp) b hb hbp.symm
    have hmem_iff : p ∈ D_t ∪ D_h ↔ p ∈ D_t := by
      simp [Finset.mem_union, hp_not_Dh]
    have herase_union : (D_t ∪ D_h).erase p = D_t.erase p ∪ D_h := by
      ext x; simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hne, h1 | h2⟩
        · exact Or.inl ⟨hne, h1⟩
        · exact Or.inr h2
      · rintro (⟨hne, h1⟩ | h2)
        · exact ⟨hne, Or.inl h1⟩
        · exact ⟨fun h => hp_not_Dh (h ▸ h2), Or.inr h2⟩
    have hsub_erase : D_t.erase p ⊆ (rest.map Prod.fst).toFinset := by
      intro x hx
      obtain ⟨hne, hxDt⟩ := Finset.mem_erase.mp hx
      have hmem := hDt hxDt
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at hmem
      exact hmem.resolve_left hne
    have hsub_not : p ∉ D_t → D_t ⊆ (rest.map Prod.fst).toFinset := fun hpnt x hx => by
      have hmem := hDt hx
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at hmem
      exact hmem.resolve_left (fun h => hpnt (h ▸ hx))
    cases side with
    | false =>
      simp only [List.cons_append, rosserSubsetWeight, rosserTailEval, hmem_iff]
      by_cases hp : p ∈ D_t
      · simp only [hp, ↓reduceIte]
        by_cases hc : cost ≤ cap ∧ 3 * cost < cap
        · simp only [hc, and_self, ↓reduceIte, herase_union]
          rw [ih true (cap - cost) hdisj_r hsub_erase]
          cases rosserTailEval true (cap - cost) rest (D_t.erase p) with
          | none => simp
          | some tr => rcases tr with ⟨s', k', sgn⟩; simp
        · simp [hc]
      · simp only [hp, ↓reduceIte]
        exact ih false cap hdisj_r (hsub_not hp)
    | true =>
      simp only [List.cons_append, rosserSubsetWeight, rosserTailEval, hmem_iff]
      by_cases hp : p ∈ D_t
      · simp only [hp, ↓reduceIte]
        by_cases hc : cost ≤ cap
        · simp only [hc, ↓reduceIte, herase_union]
          rw [ih false (cap - cost) hdisj_r hsub_erase]
          cases rosserTailEval false (cap - cost) rest (D_t.erase p) with
          | none => simp
          | some tr => rcases tr with ⟨s', k', sgn⟩; simp
        · simp [hc]
      · simp only [hp, ↓reduceIte]
        exact ih true cap hdisj_r (hsub_not hp)

theorem rosserSubsetWeight_filter_not_mem (side : Bool) (cap : ℕ) (primes : List (ℕ × ℕ))
    {D : Finset ℕ} {q : ℕ} (hq : q ∉ D) :
    rosserSubsetWeight side cap (primes.filter (fun l => decide (l.1 ≠ q))) D =
      rosserSubsetWeight side cap primes D := by
  induction primes generalizing side cap D with
  | nil => simp [rosserSubsetWeight]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    by_cases hpq : p = q
    · subst hpq
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases side <;> simp only [rosserSubsetWeight, hq, ↓reduceIte] <;> exact ih _ _ hq
    · simp only [List.filter_cons, ne_eq, hpq, not_false_eq_true, decide_true, ↓reduceIte]
      cases side with
      | false =>
        simp only [rosserSubsetWeight]
        split_ifs with hp hc
        · rw [ih true (cap - cost) (fun h => hq (Finset.mem_of_mem_erase h))]
        · rfl
        · exact ih false cap hq
      | true =>
        simp only [rosserSubsetWeight]
        split_ifs with hp hc
        · rw [ih false (cap - cost) (fun h => hq (Finset.mem_of_mem_erase h))]
        · rfl
        · exact ih true cap hq

theorem mixed_tail_head_regrouping
    (E_t E_h : Finset ℕ)
    (hEt_pr : ∀ ℓ ∈ E_t, ℓ.Prime) (hEh_pr : ∀ ℓ ∈ E_h, ℓ.Prime)
    (hdisj : Disjoint E_t E_h)
    (w : Finset ℕ → ℝ) {N q r s : ℕ}
    (hq_pr : q.Prime) (hmN : q * r * s ≤ N)
    (hcopN_t : ∀ ℓ ∈ E_t, ¬ ℓ ∣ N) (hcopN_h : ∀ ℓ ∈ E_h, ¬ ℓ ∣ N)
    (hcop_qh : ∀ ℓ ∈ E_h, ¬ ℓ ∣ q)
    (hcop_rt : ∀ ℓ ∈ E_t, ¬ ℓ ∣ r) (hcop_rh : ∀ ℓ ∈ E_h, ¬ ℓ ∣ r)
    (hcop_st : ∀ ℓ ∈ E_t, ¬ ℓ ∣ s) (hcop_sh : ∀ ℓ ∈ E_h, ¬ ℓ ∣ s) :
    let m := q * r * s
    ((∑ D ∈ (E_t ∪ E_h).powerset, w D * (if (∏ ℓ ∈ D, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) =
      ((∑ D ∈ ((E_t ∪ E_h).erase q).powerset, w D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) : ℝ) : ℂ) +
      ∑ D_t ∈ E_t.powerset, ∑ U_h ∈ E_h.powerset,
        ((upperConductorCoeff (fun D_h => w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h U_h /
            (Nat.totient (∏ ℓ ∈ D_t, ℓ) : ℝ) : ℝ) : ℂ) *
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t ∈ (if U_h = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ D_t, ℓ))).erase 1
              else Finset.univ),
              coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)))⁻¹ *
                coprimeDirichletCharMul ψ_h χ_t (m : ZMod ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ))) := by
  intro m

  have hpow_union :
      ∀ (f : Finset ℕ → ℂ),
        ∑ D ∈ (E_t ∪ E_h).powerset, f D =
        ∑ D_t ∈ E_t.powerset, ∑ D_h ∈ E_h.powerset, f (D_t ∪ D_h) := by
    intro f
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_nbij (fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      exact Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp h1)
        (Finset.mem_powerset.mp h2))
    · intro p1 hp1 p2 hp2 heq
      obtain ⟨h1t, h1h⟩ := Finset.mem_product.mp hp1
      obtain ⟨h2t, h2h⟩ := Finset.mem_product.mp hp2
      have h1t' := Finset.mem_powerset.mp h1t
      have h1h' := Finset.mem_powerset.mp h1h
      have h2t' := Finset.mem_powerset.mp h2t
      have h2h' := Finset.mem_powerset.mp h2h
      dsimp only at heq
      refine Prod.ext ?_ ?_
      · ext x; constructor <;> intro hx
        · have hx' : x ∈ p2.1 ∪ p2.2 := by rw [← heq]; exact Finset.mem_union_left _ hx
          rcases Finset.mem_union.mp hx' with h | h
          · exact h
          · exact absurd (h2h' h) (Finset.disjoint_left.mp hdisj (h1t' hx))
        · have hx' : x ∈ p1.1 ∪ p1.2 := by rw [heq]; exact Finset.mem_union_left _ hx
          rcases Finset.mem_union.mp hx' with h | h
          · exact h
          · exact absurd (h1h' h) (Finset.disjoint_left.mp hdisj (h2t' hx))
      · ext x; constructor <;> intro hx
        · have hx' : x ∈ p2.1 ∪ p2.2 := by rw [← heq]; exact Finset.mem_union_right _ hx
          rcases Finset.mem_union.mp hx' with h | h
          · exact absurd (h1h' hx) (Finset.disjoint_left.mp hdisj (h2t' h))
          · exact h
        · have hx' : x ∈ p1.1 ∪ p1.2 := by rw [heq]; exact Finset.mem_union_right _ hx
          rcases Finset.mem_union.mp hx' with h | h
          · exact absurd (h2h' hx) (Finset.disjoint_left.mp hdisj (h1t' h))
          · exact h
    · intro D hD
      have hDE : D ⊆ E_t ∪ E_h := Finset.mem_powerset.mp (Finset.mem_coe.mp hD)
      refine ⟨(D ∩ E_t, D ∩ E_h), Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
         Finset.mem_powerset.mpr Finset.inter_subset_right⟩), ?_⟩
      ext x; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases Finset.mem_union.mp (hDE hx) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
  have hq_not_Eh : q ∉ E_h := fun h => hcop_qh q h (dvd_refl q)
  have herase_eq : (E_t ∪ E_h).erase q = E_t.erase q ∪ E_h := by
    ext x; simp only [Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hne, h1 | h2⟩
      · exact Or.inl ⟨hne, h1⟩
      · exact Or.inr h2
    · rintro (⟨hne, h1⟩ | h2)
      · exact ⟨hne, Or.inl h1⟩
      · exact ⟨fun h => hq_not_Eh (h ▸ h2), Or.inr h2⟩

  have hinner_Dt : ∀ D_t ∈ E_t.powerset,
      ((∑ D_h ∈ E_h.powerset,
          w (D_t ∪ D_h) * (if (∏ ℓ ∈ D_t ∪ D_h, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) =
      (if q ∉ D_t then
        ((∑ D_h ∈ E_h.powerset, w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_t ∪ D_h, ℓ) : ℝ) : ℝ) : ℂ)
       else 0) +
      ∑ U_h ∈ E_h.powerset,
        ((upperConductorCoeff (fun D_h => w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h U_h /
            (Nat.totient (∏ ℓ ∈ D_t, ℓ) : ℝ) : ℝ) : ℂ) *
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t ∈ (if U_h = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ D_t, ℓ))).erase 1
              else Finset.univ),
              coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)))⁻¹ *
                coprimeDirichletCharMul ψ_h χ_t (m : ZMod ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ))) := by
    intro D_t hDt
    have hDtE : D_t ⊆ E_t := Finset.mem_powerset.mp hDt
    have hDt_pr : ∀ ℓ ∈ D_t, ℓ.Prime := fun ℓ hℓ => hEt_pr ℓ (hDtE hℓ)
    set d_t := ∏ ℓ ∈ D_t, ℓ
    have hdt_pos : 0 < d_t := prod_primes_pos hDt_pr
    have hdt_ne : NeZero d_t := ⟨hdt_pos.ne'⟩
    by_cases hq_mem : q ∈ D_t
    ·
      have hq_dvd_dt : q ∣ d_t := Finset.dvd_prod_of_mem _ hq_mem
      have hq_dvd_m : q ∣ m := dvd_mul_of_dvd_left (dvd_mul_right q r) s
      have hq_nd_N : ¬ q ∣ N := hcopN_t q (hDtE hq_mem)
      have hlhs0 :
          ∑ D_h ∈ E_h.powerset,
            w (D_t ∪ D_h) * (if (∏ ℓ ∈ D_t ∪ D_h, ℓ) ∣ N - m then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun D_h _ => ?_
        have hnot : ¬ (∏ ℓ ∈ D_t ∪ D_h, ℓ) ∣ N - m := fun hdvd => by
          have hq_dvd_sub : q ∣ N - m :=
            (Finset.dvd_prod_of_mem _ (Finset.mem_union_left D_h hq_mem)).trans hdvd
          have hq_dvd_N : q ∣ N := by
            have := Nat.dvd_add hq_dvd_sub hq_dvd_m
            rwa [Nat.sub_add_cancel hmN] at this
          exact hq_nd_N hq_dvd_N
        simp [hnot]
      have hrhs0 :
          ∑ U_h ∈ E_h.powerset,
            ((upperConductorCoeff (fun D_h => w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h U_h /
                (Nat.totient d_t : ℝ) : ℝ) : ℂ) *
              ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
                ∑ χ_t ∈ (if U_h = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ d_t)).erase 1
                  else Finset.univ),
                  coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t))⁻¹ *
                    coprimeDirichletCharMul ψ_h χ_t (m : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t)) = 0 := by
        refine Finset.sum_eq_zero fun U_h _ => ?_
        rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun ψ_h _ => Finset.sum_eq_zero fun χ_t _ => ?_
        have hnot_u : ¬ IsUnit (m : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t)) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hcop
          have hq_dvd_1 : q ∣ 1 :=
            hcop.gcd_eq_one ▸ Nat.dvd_gcd hq_dvd_m (dvd_mul_of_dvd_right hq_dvd_dt _)
          exact hq_pr.ne_one (Nat.dvd_one.mp hq_dvd_1)
        rw [MulChar.map_nonunit _ hnot_u, mul_zero]
      change ((∑ D_h ∈ E_h.powerset,
          w (D_t ∪ D_h) * (if (∏ ℓ ∈ D_t ∪ D_h, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) =
        (if q ∉ D_t then _ else 0) +
        ∑ U_h ∈ E_h.powerset,
          ((upperConductorCoeff (fun D_h => w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h U_h /
              (Nat.totient d_t : ℝ) : ℝ) : ℂ) *
            ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
              ∑ χ_t ∈ (if U_h = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ d_t)).erase 1
                else Finset.univ),
                coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t))⁻¹ *
                  coprimeDirichletCharMul ψ_h χ_t (m : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t))
      rw [hlhs0, hrhs0, ite_eq_right (fun h => absurd hq_mem h)]
      simp
    ·
      simp only [hq_mem, not_false_eq_true, ↓reduceIte]
      have hcopM_t : ∀ ℓ ∈ D_t, ¬ ℓ ∣ m := fun ℓ hℓ hdvd => by
        have hℓ_pr := hDt_pr ℓ hℓ
        rcases hℓ_pr.dvd_mul.mp hdvd with hqr | hs'
        · rcases hℓ_pr.dvd_mul.mp hqr with hq' | hr'
          · exact hq_mem (((Nat.prime_dvd_prime_iff_eq hℓ_pr hq_pr).mp hq') ▸ hℓ)
          · exact hcop_rt ℓ (hDtE hℓ) hr'
        · exact hcop_st ℓ (hDtE hℓ) hs'
      have hcopM_h : ∀ ℓ ∈ E_h, ¬ ℓ ∣ m := fun ℓ hℓ hdvd => by
        have hℓ_pr := hEh_pr ℓ hℓ
        rcases hℓ_pr.dvd_mul.mp hdvd with hqr | hs'
        · rcases hℓ_pr.dvd_mul.mp hqr with hq' | hr'
          · exact hcop_qh ℓ hℓ hq'
          · exact hcop_rh ℓ hℓ hr'
        · exact hcop_sh ℓ hℓ hs'
      have hcopN_dt : Nat.Coprime N d_t := coprime_prod_primes_of_not_dvd hDt_pr (fun ℓ hℓ => hcopN_t ℓ (hDtE hℓ))
      have hcopM_dt : Nat.Coprime m d_t := coprime_prod_primes_of_not_dvd hDt_pr hcopM_t
      have hdisj_Dh : ∀ D_h ∈ E_h.powerset, Disjoint D_t D_h := fun D_h hDh =>
        hdisj.mono hDtE (Finset.mem_powerset.mp hDh)
      have hcop_Dh : ∀ D_h ∈ E_h.powerset, Nat.Coprime d_t (∏ ℓ ∈ D_h, ℓ) := fun D_h hDh =>
        Nat.Coprime.prod_left fun ℓ₁ h₁ => Nat.Coprime.prod_right fun ℓ₂ h₂ =>
          (Nat.coprime_primes (hDt_pr ℓ₁ h₁) (hEh_pr ℓ₂ ((Finset.mem_powerset.mp hDh) h₂))).mpr
            (fun heq => Finset.disjoint_left.mp (hdisj_Dh D_h hDh) h₁ (heq ▸ h₂))

      have hlhs_fac :
          ((∑ D_h ∈ E_h.powerset,
              w (D_t ∪ D_h) * (if (∏ ℓ ∈ D_t ∪ D_h, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) =
          (if d_t ∣ N - m then (1 : ℂ) else 0) *
            ((∑ D_h ∈ E_h.powerset,
                w (D_t ∪ D_h) * (if (∏ ℓ ∈ D_h, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
          Complex.ofReal_one, Complex.ofReal_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D_h hDh => ?_
        rw [Finset.prod_union (hdisj_Dh D_h hDh)]
        have hdvd_iff : (d_t * ∏ ℓ ∈ D_h, ℓ) ∣ N - m ↔ d_t ∣ N - m ∧ (∏ ℓ ∈ D_h, ℓ) ∣ N - m :=
          ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
           fun ⟨h1, h2⟩ => (hcop_Dh D_h hDh).mul_dvd_of_dvd_of_dvd h1 h2⟩
        change (w (D_t ∪ D_h) : ℂ) * (if (d_t * ∏ ℓ ∈ D_h, ℓ) ∣ N - m then 1 else 0) =
          (if d_t ∣ N - m then 1 else 0) * ((w (D_t ∪ D_h) : ℂ) * (if (∏ ℓ ∈ D_h, ℓ) ∣ N - m then 1 else 0))
        by_cases h1 : d_t ∣ N - m <;> by_cases h2 : (∏ ℓ ∈ D_h, ℓ) ∣ N - m <;>
          simp [hdvd_iff, h1, h2]
      rw [hlhs_fac]

      have hind_dt :
          (if d_t ∣ N - m then (1 : ℂ) else 0) =
          ((1 / (Nat.totient d_t : ℝ) : ℝ) : ℂ) *
            (1 + ∑ χ_t ∈ (Finset.univ : Finset (DirichletCharacter ℂ d_t)).erase 1,
              χ_t (N : ZMod d_t)⁻¹ * χ_t (m : ZMod d_t)) := by
        have h := indicator_dvd_sub_eq_char_sum (d := d_t) hmN hcopN_dt hcopM_dt
        have hfilt : (Finset.univ : Finset (DirichletCharacter ℂ d_t)).filter (· ≠ 1) =
            Finset.univ.erase 1 := by ext χ; simp [Finset.mem_erase]
        rw [hfilt] at h
        change (if d_t ∣ N - q * r * s then (1 : ℂ) else 0) = _
        rw [h, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      have hall_dt :
          1 + ∑ χ_t ∈ (Finset.univ : Finset (DirichletCharacter ℂ d_t)).erase 1,
            χ_t (N : ZMod d_t)⁻¹ * χ_t (m : ZMod d_t) =
          ∑ χ_t : DirichletCharacter ℂ d_t, χ_t (N : ZMod d_t)⁻¹ * χ_t (m : ZMod d_t) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ d_t))]
        have h1N : IsUnit ((N : ZMod d_t)⁻¹) := by
          obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime N d_t).mpr hcopN_dt
          rw [← hu, ZMod.inv_coe_unit]; exact Units.isUnit u⁻¹
        have h1m : IsUnit (m : ZMod d_t) := (ZMod.isUnit_iff_coprime m d_t).mpr hcopM_dt
        rw [MulChar.one_apply h1N, MulChar.one_apply h1m, one_mul]
      have hreg := primitive_conductor_regrouping E_h hEh_pr (fun D_h => w (D_t ∪ D_h)) hmN hcopN_h hcopM_h
      rw [hind_dt, hreg]
      set S_t_nonprinc : ℂ :=
        ∑ χ_t ∈ (Finset.univ : Finset (DirichletCharacter ℂ d_t)).erase 1,
          χ_t (N : ZMod d_t)⁻¹ * χ_t (m : ZMod d_t)
      set S_t_all : ℂ :=
        ∑ χ_t : DirichletCharacter ℂ d_t, χ_t (N : ZMod d_t)⁻¹ * χ_t (m : ZMod d_t)
      set P_h : ℝ := ∑ D_h ∈ E_h.powerset, w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)
      set coeff_h : Finset ℕ → ℝ := fun D_h => w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)

      have hsplit_Uh :
          ∑ U_h ∈ E_h.powerset,
            ((upperConductorCoeff coeff_h E_h U_h / (Nat.totient d_t : ℝ) : ℝ) : ℂ) *
              ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
                ∑ χ_t ∈ (if U_h = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ d_t)).erase 1
                  else Finset.univ),
                  coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t))⁻¹ *
                    coprimeDirichletCharMul ψ_h χ_t (m : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t)) =
          ((P_h / (Nat.totient d_t : ℝ) : ℝ) : ℂ) * S_t_nonprinc +
          ∑ U_h ∈ E_h.powerset.filter Finset.Nonempty,
            ((upperConductorCoeff coeff_h E_h U_h / (Nat.totient d_t : ℝ) : ℝ) : ℂ) *
              ((∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
                  ψ_h (N : ZMod (∏ ℓ ∈ U_h, ℓ))⁻¹ * ψ_h (m : ZMod (∏ ℓ ∈ U_h, ℓ))) * S_t_all) := by
        have h0_mem : (∅ : Finset ℕ) ∈ E_h.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
        rw [← Finset.add_sum_erase _ _ h0_mem]
        congr 1
        ·
          have huc0 : upperConductorCoeff coeff_h E_h ∅ = P_h := by
            unfold upperConductorCoeff
            simp [P_h, coeff_h]
          have hP1 : (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive) = {1} := by
            ext ψ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun _ => Subsingleton.elim ψ 1, fun h => by
              rw [h, DirichletCharacter.isPrimitive_def]; exact DirichletCharacter.conductor_one⟩
          change ((upperConductorCoeff coeff_h E_h ∅ / (Nat.totient d_t : ℝ) : ℝ) : ℂ) *
            ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive),
              ∑ χ_t ∈ (if (∅ : Finset ℕ) = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ d_t)).erase 1
                else Finset.univ),
                coprimeDirichletCharMul ψ_h χ_t (N : ZMod (1 * d_t))⁻¹ *
                  coprimeDirichletCharMul ψ_h χ_t (m : ZMod (1 * d_t)) = _
          rw [huc0, hP1, Finset.sum_singleton]
          simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun χ_t _ => ?_
          have hcl : ∀ (a : ℕ) (ha : Nat.Coprime a d_t),
              coprimeDirichletCharMul (1 : DirichletCharacter ℂ 1) χ_t (a : ZMod (1 * d_t)) = χ_t (a : ZMod d_t) := by
            intro a ha
            rw [coprimeDirichletCharMul_eval_nat 1 χ_t (by simpa using ha),
              MulChar.one_apply ((ZMod.isUnit_iff_coprime a 1).mpr (Nat.coprime_one_right a)), one_mul]
          have hN_inv : coprimeDirichletCharMul (1 : DirichletCharacter ℂ 1) χ_t (N : ZMod (1 * d_t))⁻¹ =
              χ_t (N : ZMod d_t)⁻¹ := by
            obtain ⟨u1, hu1⟩ := (ZMod.isUnit_iff_coprime N (1 * d_t)).mpr (by simpa using hcopN_dt)
            obtain ⟨u2, hu2⟩ := (ZMod.isUnit_iff_coprime N d_t).mpr hcopN_dt
            have hinv1 : coprimeDirichletCharMul (1 : DirichletCharacter ℂ 1) χ_t (N : ZMod (1 * d_t))⁻¹ =
                (coprimeDirichletCharMul (1 : DirichletCharacter ℂ 1) χ_t (N : ZMod (1 * d_t)))⁻¹ := by
              rw [← hu1, ZMod.inv_coe_unit]
              exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
            have hinv2 : χ_t (N : ZMod d_t)⁻¹ = (χ_t (N : ZMod d_t))⁻¹ := by
              rw [← hu2, ZMod.inv_coe_unit]
              exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
            rw [hinv1, hinv2, hcl N hcopN_dt]
          rw [hN_inv, hcl m hcopM_dt]
        ·
          have herase_eq' : E_h.powerset.erase ∅ = E_h.powerset.filter Finset.Nonempty := by
            ext U; simp [Finset.mem_erase, Finset.mem_filter, Finset.nonempty_iff_ne_empty, and_comm]
          rw [herase_eq']
          refine Finset.sum_congr rfl fun U_h hUh => ?_
          have hUhE : U_h ⊆ E_h := Finset.mem_powerset.mp (Finset.mem_filter.mp hUh).1
          have hUh_ne : U_h ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.mem_filter.mp hUh).2
          have hUh_pr : ∀ ℓ ∈ U_h, ℓ.Prime := fun ℓ hℓ => hEh_pr ℓ (hUhE hℓ)
          have hcopN_uh : Nat.Coprime N (∏ ℓ ∈ U_h, ℓ) :=
            coprime_prod_primes_of_not_dvd hUh_pr (fun ℓ hℓ => hcopN_h ℓ (hUhE hℓ))
          have hcopM_uh : Nat.Coprime m (∏ ℓ ∈ U_h, ℓ) :=
            coprime_prod_primes_of_not_dvd hUh_pr (fun ℓ hℓ => hcopM_h ℓ (hUhE hℓ))
          simp only [hUh_ne, ↓reduceIte]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ψ_h _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ_t _ => ?_
          have hN_cop : Nat.Coprime N ((∏ ℓ ∈ U_h, ℓ) * d_t) := hcopN_uh.mul_right hcopN_dt
          have hm_cop : Nat.Coprime m ((∏ ℓ ∈ U_h, ℓ) * d_t) := hcopM_uh.mul_right hcopM_dt
          have hN_inv :
              coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t))⁻¹ =
              ψ_h (N : ZMod (∏ ℓ ∈ U_h, ℓ))⁻¹ * χ_t (N : ZMod d_t)⁻¹ := by
            obtain ⟨u0, hu0⟩ := (ZMod.isUnit_iff_coprime N ((∏ ℓ ∈ U_h, ℓ) * d_t)).mpr hN_cop
            obtain ⟨u1, hu1⟩ := (ZMod.isUnit_iff_coprime N (∏ ℓ ∈ U_h, ℓ)).mpr hcopN_uh
            obtain ⟨u2, hu2⟩ := (ZMod.isUnit_iff_coprime N d_t).mpr hcopN_dt
            have hi0 : coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t))⁻¹ =
                (coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * d_t)))⁻¹ := by
              rw [← hu0, ZMod.inv_coe_unit]
              exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
            have hi1 : ψ_h (N : ZMod (∏ ℓ ∈ U_h, ℓ))⁻¹ = (ψ_h (N : ZMod (∏ ℓ ∈ U_h, ℓ)))⁻¹ := by
              rw [← hu1, ZMod.inv_coe_unit]
              exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
            have hi2 : χ_t (N : ZMod d_t)⁻¹ = (χ_t (N : ZMod d_t))⁻¹ := by
              rw [← hu2, ZMod.inv_coe_unit]
              exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
            rw [hi0, hi1, hi2, coprimeDirichletCharMul_eval_nat ψ_h χ_t hN_cop, mul_inv]
          rw [hN_inv, coprimeDirichletCharMul_eval_nat ψ_h χ_t hm_cop]
          ring
      have hprinc_eq :
          ((∑ D_h ∈ E_h.powerset, w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_t ∪ D_h, ℓ) : ℝ) : ℝ) : ℂ) =
          ((1 / (Nat.totient d_t : ℝ) : ℝ) : ℂ) * (P_h : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1
        dsimp [P_h]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D_h hDh => ?_
        rw [Finset.prod_union (hdisj_Dh D_h hDh), Nat.totient_mul (hcop_Dh D_h hDh), Nat.cast_mul]
        ring
      rw [hsplit_Uh, hprinc_eq]
      have hdt_cast : ∀ x : ℝ, ((x / (Nat.totient d_t : ℝ) : ℝ) : ℂ) =
          ((1 / (Nat.totient d_t : ℝ) : ℝ) : ℂ) * (x : ℂ) := fun x => by
        rw [← Complex.ofReal_mul]; congr 1; ring
      have hfactor_sum :
          ∑ U_h ∈ E_h.powerset.filter Finset.Nonempty,
            ((upperConductorCoeff coeff_h E_h U_h / (Nat.totient d_t : ℝ) : ℝ) : ℂ) *
              ((∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
                  ψ_h (N : ZMod (∏ ℓ ∈ U_h, ℓ))⁻¹ * ψ_h (m : ZMod (∏ ℓ ∈ U_h, ℓ))) * S_t_all) =
          ((1 / (Nat.totient d_t : ℝ) : ℝ) : ℂ) * S_t_all *
            ∑ U_h ∈ E_h.powerset.filter Finset.Nonempty,
              (upperConductorCoeff coeff_h E_h U_h : ℂ) *
                ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
                  ψ_h (N : ZMod (∏ ℓ ∈ U_h, ℓ))⁻¹ * ψ_h (m : ZMod (∏ ℓ ∈ U_h, ℓ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U_h _ => by
          rw [hdt_cast (upperConductorCoeff coeff_h E_h U_h)]; ring
      rw [hfactor_sum, hdt_cast P_h]
      have hall_eq : 1 + S_t_nonprinc = S_t_all := hall_dt
      change ((1 / (Nat.totient d_t : ℝ) : ℝ) : ℂ) * (1 + S_t_nonprinc) * ((P_h : ℂ) + _) = _
      rw [← hall_eq]; ring

  have hL :
      ((∑ D ∈ (E_t ∪ E_h).powerset, w D * (if (∏ ℓ ∈ D, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) =
      ∑ D_t ∈ E_t.powerset,
        ((∑ D_h ∈ E_h.powerset,
            w (D_t ∪ D_h) * (if (∏ ℓ ∈ D_t ∪ D_h, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum]
    exact hpow_union (fun D => ((w D * (if (∏ ℓ ∈ D, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ))
  have hP :
      ((∑ D ∈ ((E_t ∪ E_h).erase q).powerset, w D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) : ℝ) : ℂ) =
      ∑ D_t ∈ E_t.powerset,
        (if q ∉ D_t then
          ((∑ D_h ∈ E_h.powerset, w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_t ∪ D_h, ℓ) : ℝ) : ℝ) : ℂ)
        else 0) := by
    rw [herase_eq]
    have hdisj' : Disjoint (E_t.erase q) E_h := hdisj.mono_left (Finset.erase_subset q E_t)
    have hpow_er :
        ∑ D ∈ (E_t.erase q ∪ E_h).powerset, ((w D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) : ℝ) : ℂ) =
        ∑ D_t ∈ (E_t.erase q).powerset, ∑ D_h ∈ E_h.powerset,
          ((w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_t ∪ D_h, ℓ) : ℝ) : ℝ) : ℂ) := by
      have hpow_sub : (E_t.erase q ∪ E_h).powerset =
          ((E_t.erase q).powerset ×ˢ E_h.powerset).image (fun p => p.1 ∪ p.2) := by
        ext D; simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_product]
        constructor
        · intro hD
          refine ⟨(D ∩ E_t.erase q, D ∩ E_h), ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_⟩
          ext x; simp only [Finset.mem_union, Finset.mem_inter]
          exact ⟨fun h => h.elim And.left And.left, fun hx => (Finset.mem_union.mp (hD hx)).elim
            (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)⟩
        · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
          exact Finset.union_subset_union ha hb
      rw [hpow_sub, Finset.sum_image]
      · exact Finset.sum_product' (s := (E_t.erase q).powerset) (t := E_h.powerset)
          (f := fun D_t D_h => ((w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_t ∪ D_h, ℓ) : ℝ) : ℝ) : ℂ))
      · intro p1 hp1 p2 hp2 heq
        dsimp only at heq
        obtain ⟨h1t, h1h⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp1)
        obtain ⟨h2t, h2h⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp2)
        have h1t' := Finset.mem_powerset.mp h1t; have h1h' := Finset.mem_powerset.mp h1h
        have h2t' := Finset.mem_powerset.mp h2t; have h2h' := Finset.mem_powerset.mp h2h
        refine Prod.ext ?_ ?_
        · ext x; constructor <;> intro hx
          · rcases Finset.mem_union.mp (by rw [← heq]; exact Finset.mem_union_left _ hx) with h | h
            · exact h
            · exact absurd (h2h' h) (Finset.disjoint_left.mp hdisj' (h1t' hx))
          · rcases Finset.mem_union.mp (by rw [heq]; exact Finset.mem_union_left _ hx) with h | h
            · exact h
            · exact absurd (h1h' h) (Finset.disjoint_left.mp hdisj' (h2t' hx))
        · ext x; constructor <;> intro hx
          · rcases Finset.mem_union.mp (by rw [← heq]; exact Finset.mem_union_right _ hx) with h | h
            · exact absurd (h1h' hx) (Finset.disjoint_left.mp hdisj' (h2t' h))
            · exact h
          · rcases Finset.mem_union.mp (by rw [heq]; exact Finset.mem_union_right _ hx) with h | h
            · exact absurd (h2h' hx) (Finset.disjoint_left.mp hdisj' (h1t' h))
            · exact h
    rw [Complex.ofReal_sum, hpow_er]
    have hfilt_er : (E_t.erase q).powerset = E_t.powerset.filter (fun D_t => q ∉ D_t) := by
      ext D_t; simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_erase]
    rw [hfilt_er, Finset.sum_filter]
    refine Finset.sum_congr rfl fun D_t _ => ?_
    split_ifs <;> simp [Complex.ofReal_sum]
  rw [hL, hP, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hinner_Dt

end

end BuchstabSwitchingK2.FiniteSlabs
