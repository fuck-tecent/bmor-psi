import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.Criterion.BezoutStep
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# `θ`-Interpolated Archimedean Bézout Bounds and Vanishing Skew Norm

Adds the two final archimedean ingredients for `Criterion.lean`:
1. `chowSkewNorm_eq_zero_of_all_eval_zero`: if every homogeneous `H ∈ 𝔭` vanishes at `ω` (with `ω 0 = 1`),
   then `chowSkewNorm ω h𝔭 hdim = 0`.
2. `archimedean_bezout_dim0_theta` and `archimedean_bezout_step_theta`: given `B_in ∈ 𝔭` (`B_in(ω) ≠ 0`,
   giving uniform lower bound `δ_B ≤ pluckerDist ω (z_σ)`), `Q ∉ 𝔭` (deg `D ≥ 1`), and `θ ∈ [0, 1]` with
   `q₀ ≤ δ_B ^ θ`, yields the single-monomial `θ`-interpolated skew-norm bound
   `Fmax ^ (D - θ) * (chowSkewNorm ω h𝔭 hdim) ^ θ`!
-/

namespace Nesterenko1996.Criterion

open MvPolynomial Nesterenko1996.ChowForm

section VanishingSkewNorm

/-- If `ω 0 = 1` and every homogeneous polynomial in `𝔭` vanishes at `ω`, then
`chowSkewNorm ω h𝔭 hdim = 0`. -/
theorem chowSkewNorm_eq_zero_of_all_eval_zero {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    (hvan : ∀ (d : ℕ) (H : MvPolynomial (Fin 4) ℤ), H.IsHomogeneous d → H ∈ 𝔭 →
      MvPolynomial.eval₂ (Int.castRingHom ℂ) ω H = 0) :
    chowSkewNorm ω h𝔭 hdim = 0 := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  -- 1. Build `evAff : CoordRing 𝔭 →+* ℂ` sending `mk (X i) ↦ ω i.succ`
  let ev3 : MvPolynomial (Fin 3) ℤ →+* ℂ :=
    MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i => ω i.succ)
  have hev3_dehom : ∀ H : MvPolynomial (Fin 4) ℤ,
      ev3 (dehomogR ℤ H) = MvPolynomial.eval₂ (Int.castRingHom ℂ) ω H := by
    have hcomp : ev3.comp (dehomogR ℤ).toRingHom = MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ω := by
      apply MvPolynomial.ringHom_ext
      · intro n; simp [ev3]
      · intro k; refine Fin.cases ?_ (fun i => ?_) k
        · simp [ev3, hω0]
        · simp [ev3]
    exact fun H => RingHom.congr_fun hcomp H
  have hker_aff : ∀ g ∈ affPrime 𝔭, ev3 g = 0 := by
    intro g hg
    rw [mem_affPrime_iff_exists_preimage] at hg
    obtain ⟨H, hH, rfl⟩ := hg
    rw [hev3_dehom]
    have hHsum : H = ∑ d ∈ Finset.range (H.totalDegree + 1), MvPolynomial.homogeneousComponent d H :=
      (MvPolynomial.sum_homogeneousComponent H).symm
    rw [hHsum, MvPolynomial.eval₂_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    exact hvan d _ (MvPolynomial.homogeneousComponent_isHomogeneous d H) (h𝔭.isHomog H hH d)
  let evCoord : CoordRing 𝔭 →+* ℂ := Ideal.Quotient.lift (affPrime 𝔭) ev3 hker_aff
  -- 2. Factor `phiChow` through `CoordRing 𝔭`!
  let phiCoord : MvPolynomial (Fin (m + 1) × Fin 4) ℤ →+* MvPolynomial (Fin (m + 1) × Fin 3) (CoordRing 𝔭) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap ℤ (CoordRing 𝔭))) fun p =>
      Fin.cases (-∑ i : Fin 3, MvPolynomial.X (p.1, i) *
        MvPolynomial.C (Ideal.Quotient.mk (affPrime 𝔭) (MvPolynomial.X i)))
        (fun i : Fin 3 => MvPolynomial.X (p.1, i)) p.2
  have hphi_factor : MvPolynomial.map (algebraMap (CoordRing 𝔭) (FuncField 𝔭)) (phiCoord (chowForm h𝔭 hdim)) =
      phiChow 𝔭 m (chowForm h𝔭 hdim) := by
    have hcomp : (MvPolynomial.map (algebraMap (CoordRing 𝔭) (FuncField 𝔭))).comp phiCoord =
        (phiChow 𝔭 m).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro n
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, phiCoord,
          MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, phiChow, MvPolynomial.aeval_C]
        rfl
      · rintro ⟨j, k⟩
        refine Fin.cases ?_ (fun i => ?_) k
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, phiCoord,
            MvPolynomial.eval₂Hom_X', Fin.cases_zero, map_neg, map_sum, map_mul,
            MvPolynomial.map_X, MvPolynomial.map_C, phiChow, MvPolynomial.aeval_X, linForm, xiAff]
        · simp [phiCoord, phiChow]
    exact RingHom.congr_fun hcomp (chowForm h𝔭 hdim)
  have hphiCoord_zero : phiCoord (chowForm h𝔭 hdim) = 0 := by
    apply MvPolynomial.map_injective (algebraMap (CoordRing 𝔭) (FuncField 𝔭))
      (IsFractionRing.injective (CoordRing 𝔭) (FuncField 𝔭))
    rw [hphi_factor, (phiChow_eq_zero_iff_dvd h𝔭 hdim _).mpr dvd_rfl, map_zero]
  -- 3. Evaluate `evalSkewC ω (m + 1) (chowForm h𝔭 hdim)` at every `s`: equals image of `phiCoord` = 0!
  have hskew_zero : evalSkewC ω (m + 1) (chowForm h𝔭 hdim) = 0 := by
    refine mvPoly_eq_zero_of_eval_eq_zero fun s => ?_
    rw [eval_evalSkewC]
    let evS : MvPolynomial (Fin (m + 1) × Fin 3) (CoordRing 𝔭) →+* ℂ :=
      MvPolynomial.eval₂Hom evCoord fun p => skewVec ω (fun t => s (p.1, t)) p.2.succ
    have hcomp : evS.comp phiCoord = MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
        (fun p => skewVec ω (fun t => s (p.1, t)) p.2) := by
      apply MvPolynomial.ringHom_ext
      · intro n; simp [evS, phiCoord, evCoord, ev3]
      · rintro ⟨j, k⟩
        refine Fin.cases ?_ (fun i => ?_) k
        · simp only [RingHom.comp_apply, phiCoord, MvPolynomial.eval₂Hom_X', Fin.cases_zero,
            map_neg, map_sum, map_mul, evS, MvPolynomial.eval₂Hom_C]
          have hcoord : ∀ i : Fin 3,
              evCoord (Ideal.Quotient.mk (affPrime 𝔭) (MvPolynomial.X i)) = ω i.succ := fun i => by
            dsimp only [evCoord]; rw [Ideal.Quotient.lift_mk]; simp [ev3]
          simp_rw [hcoord]
          have hdot : ∑ r : Fin 4, skewVec ω (fun t => s (j, t)) r * ω r = 0 := by
            rw [dot_skewVec_eq_dot_plucker]
            refine Finset.sum_eq_zero fun t _ => ?_
            have hp0 : plucker ω ω t = 0 := by fin_cases t <;> simp [plucker] <;> ring
            rw [hp0, mul_zero]
          rw [Fin.sum_univ_succ, hω0, mul_one] at hdot
          exact eq_of_sub_eq_zero (by linear_combination -hdot)
        · simp [evS, phiCoord]
    have h0 := RingHom.congr_fun hcomp (chowForm h𝔭 hdim)
    rw [RingHom.comp_apply, hphiCoord_zero, map_zero] at h0
    exact h0.symm
  rw [chowSkewNorm, hskew_zero, l1Norm_zero]

end VanishingSkewNorm

section ThetaBezout

private lemma rpow_add_le_two_mul_rpow {q₀ δ ρ θ : ℝ}
    (hδ0 : 0 < δ) (hδρ : δ ≤ ρ) (hρ1 : ρ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hq₀_le : q₀ ≤ δ ^ θ) :
    q₀ + ρ ≤ 2 * ρ ^ θ := by
  have h1 : q₀ ≤ ρ ^ θ := hq₀_le.trans (Real.rpow_le_rpow hδ0.le hδρ hθ0)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hδ0 hδρ
  have h2 : ρ ≤ ρ ^ θ := by
    calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ ρ ^ θ := Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ1 hθ1
  linarith

/-- Pointwise `θ`-interpolated resultant bound at any `u` with `chowLead(u) ≠ 0`, given
`B_in ∈ 𝔭` (`B_in(ω) ≠ 0`), `Q` homog of deg `D ≥ 1`, and `θ ∈ [0, 1]` with `q₀ ≤ δ_B ^ θ`. -/
lemma pointwise_theta_resultant_at_good_u {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {DB : ℕ} (hDB : 1 ≤ DB) {B : MvPolynomial (Fin 4) ℤ} (hB_hom : B.IsHomogeneous DB)
    (hB_mem : B ∈ 𝔭) (hB_ne : MvPolynomial.eval₂ (Int.castRingHom ℂ) ω B ≠ 0)
    {D : ℕ} (hD : 1 ≤ D) {Q : MvPolynomial (Fin 4) ℤ} (hQ_hom : Q.IsHomogeneous D)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ_q₀ :
      let QC := Q.map (Int.castRingHom ℂ)
      let BC := B.map (Int.castRingHom ℂ)
      let δ_B := ‖MvPolynomial.eval ω BC‖ / (Real.sqrt 2 * (DB : ℝ) * l1Norm BC * (vecNorm ω) ^ DB)
      let q₀ := if l1Norm QC = 0 then 0
        else min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))
      q₀ ≤ δ_B ^ θ)
    (u : Fin m × Fin 4 → ℂ)
    (hlead : MvPolynomial.eval₂ (Int.castRingHom ℂ) u (chowLead h𝔭 hdim) ≠ 0) :
    let d := chowDeg h𝔭 hdim
    let QC := Q.map (Int.castRingHom ℂ)
    ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) u (resultant h𝔭 hdim hQ_hom)‖ ≤
      (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
        (l1Norm (chowLastPoly h𝔭 hdim u)) ^ ((D : ℝ) - θ) *
        (l1Norm (chowLastSkewPoly ω h𝔭 hdim u)) ^ θ := by
  intro d QC
  set BC := B.map (Int.castRingHom ℂ)
  set P_u := chowLastPoly h𝔭 hdim u
  set Q_u := chowLastSkewPoly ω h𝔭 hdim u
  set δ_B := ‖MvPolynomial.eval ω BC‖ / (Real.sqrt 2 * (DB : ℝ) * l1Norm BC * (vecNorm ω) ^ DB)
  set q₀ := if l1Norm QC = 0 then 0
    else min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))
  have hω_ge1 : 1 ≤ vecNorm ω := by
    have h := norm_coord_le_vecNorm ω 0; rwa [hω0, norm_one] at h
  have hω_pos : 0 < vecNorm ω := lt_of_lt_of_le zero_lt_one hω_ge1
  have hB0 : B ≠ 0 := fun h0 => hB_ne (by rw [h0, MvPolynomial.eval₂_zero])
  have hBC_pos : 0 < l1Norm BC := lt_of_lt_of_le zero_lt_one (l1Norm_ge_one_of_int_ne_zero hB0)
  have hBω_pos : 0 < ‖MvPolynomial.eval ω BC‖ := by
    rw [norm_pos_iff]; dsimp only [BC]; rwa [MvPolynomial.eval_map]
  have hδ_pos : 0 < δ_B := by dsimp only [δ_B]; positivity
  obtain ⟨z, hz0, hz_van, hchow_ev, hres_ev⟩ := chowForm_resultant_eval_complex h𝔭 hdim hQ_hom u hlead
  set cu := MvPolynomial.eval₂ (Int.castRingHom ℂ) u (chowLead h𝔭 hdim)
  set M_u : ℝ := ‖cu‖ * ∏ σ : Fin d, vecNorm (z σ)
  have hz_pos : ∀ σ : Fin d, 0 < vecNorm (z σ) := fun σ =>
    vecNorm_pos_of_ne_zero ⟨0, by rw [hz0 σ]; exact one_ne_zero⟩
  have hδ_le : ∀ σ : Fin d, δ_B ≤ pluckerDist ω (z σ) := fun σ => by
    dsimp only [δ_B]
    have hden_pos : 0 < Real.sqrt 2 * (DB : ℝ) * l1Norm BC * (vecNorm ω) ^ DB := by positivity
    rw [div_le_iff₀ hden_pos]
    have hvan : MvPolynomial.eval (z σ) BC = 0 := by
      dsimp only [BC]; rw [MvPolynomial.eval_map]; exact hz_van σ DB B hB_hom hB_mem
    have h1 := pluckerDist_ge_of_eval_zero (hB_hom.map (Int.castRingHom ℂ)) hω_pos (hz_pos σ) hvan
    linarith
  -- Handle `l1Norm QC = 0`
  by_cases hQ0 : l1Norm QC = 0
  · have hQC0 : QC = 0 := by by_contra hne; exact (l1Norm_pos_of_ne_zero hne).ne' hQ0
    have hQ_zero : Q = 0 := MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
      (hQC0.trans (map_zero _).symm)
    have hres0 : MvPolynomial.eval₂ (Int.castRingHom ℂ) u (resultant h𝔭 hdim hQ_hom) = 0 := by
      rw [hres_ev, hQ_zero]
      have hd_pos : 0 < d := chowDeg_pos h𝔭 hdim
      have h0 : ∏ σ : Fin d, MvPolynomial.eval₂ (Int.castRingHom ℂ) (z σ) (0 : MvPolynomial (Fin 4) ℤ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd_pos⟩) (by simp)
      rw [h0, mul_zero]
    rw [hres0, norm_zero, hQ0]
    have h1 := Real.rpow_nonneg (l1Norm_nonneg P_u) ((D : ℝ) - θ)
    have h2 := Real.rpow_nonneg (l1Norm_nonneg Q_u) θ
    positivity
  -- Main case `l1Norm QC > 0`: repeat Fischer bounds for `M_u` and `M_u * ∏ ρ_σ`
  have hQ_pos : 0 < l1Norm QC := lt_of_le_of_ne (l1Norm_nonneg QC) (Ne.symm hQ0)
  have hLin_hom : ∀ {ι : Type} [Fintype ι] (v : ι → ℂ),
      (∑ i : ι, MvPolynomial.C (v i) * MvPolynomial.X i).IsHomogeneous 1 := fun v =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
      simpa using (MvPolynomial.isHomogeneous_C _ (v i)).mul (MvPolynomial.isHomogeneous_X ℂ i)
  have hPu_eq : P_u = MvPolynomial.C cu * ∏ σ : Fin d, ∑ k : Fin 4, MvPolynomial.C (z σ k) * MvPolynomial.X k := by
    apply sub_eq_zero.mp
    refine mvPoly_eq_zero_of_eval_eq_zero fun x => ?_
    rw [map_sub, eval_chowLastPoly, hchow_ev, map_mul, MvPolynomial.eval_C, map_prod]
    have hfac : ∀ σ : Fin d,
        MvPolynomial.eval x (∑ k : Fin 4, MvPolynomial.C (z σ k) * MvPolynomial.X k) =
          ∑ k : Fin 4, x k * z σ k := fun σ => by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]
    rw [Finset.prod_congr rfl (fun σ _ => hfac σ), sub_self]
  have hQu_eq : Q_u = MvPolynomial.C cu * ∏ σ : Fin d,
      ∑ t : Fin 6, MvPolynomial.C (plucker ω (z σ) t) * MvPolynomial.X t := by
    apply sub_eq_zero.mp
    refine mvPoly_eq_zero_of_eval_eq_zero fun s => ?_
    rw [map_sub, eval_chowLastSkewPoly, hchow_ev, map_mul, MvPolynomial.eval_C, map_prod]
    have hfac : ∀ σ : Fin d,
        MvPolynomial.eval s (∑ t : Fin 6, MvPolynomial.C (plucker ω (z σ) t) * MvPolynomial.X t) =
          ∑ k : Fin 4, skewVec ω s k * z σ k := fun σ => by
      rw [map_sum, dot_skewVec_eq_dot_plucker]
      refine Finset.sum_congr rfl fun t _ => by rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]
    rw [Finset.prod_congr rfl (fun σ _ => hfac σ), sub_self]
  have hPu_hom : P_u.IsHomogeneous d := by
    rw [hPu_eq]
    have hgen : ∀ s : Finset (Fin d),
        (∏ σ ∈ s, ∑ k : Fin 4, MvPolynomial.C (z σ k) * MvPolynomial.X k).IsHomogeneous s.card := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one _ ℂ
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
        exact (hLin_hom (z a)).mul ih
    simpa using (MvPolynomial.isHomogeneous_C _ cu).mul (by simpa using hgen Finset.univ)
  have hQu_hom : Q_u.IsHomogeneous d := by
    rw [hQu_eq]
    have hgen : ∀ s : Finset (Fin d),
        (∏ σ ∈ s, ∑ t : Fin 6, MvPolynomial.C (plucker ω (z σ) t) * MvPolynomial.X t).IsHomogeneous s.card := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one _ ℂ
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
        exact (hLin_hom (plucker ω (z a))).mul ih
    simpa using (MvPolynomial.isHomogeneous_C _ cu).mul (by simpa using hgen Finset.univ)
  have hM_le_P : M_u ≤ Real.sqrt (d.factorial : ℝ) * l1Norm P_u := by
    have hsq : M_u ^ 2 ≤ (Real.sqrt (d.factorial : ℝ) * l1Norm P_u) ^ 2 := by
      rw [mul_pow (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _)]
      calc M_u ^ 2
          = ‖cu‖ ^ 2 * ∏ σ : Fin d, vecNormSq (z σ) := by
            dsimp only [M_u]; rw [mul_pow, ← Finset.prod_pow]
            congr 1; refine Finset.prod_congr rfl fun σ _ => Real.sq_sqrt (vecNormSq_nonneg _)
        _ = ‖cu‖ ^ 2 * ∏ σ : Fin d, fischerSq (∑ k : Fin 4, MvPolynomial.C (z σ k) * MvPolynomial.X k) := by
            congr 1; refine Finset.prod_congr rfl fun σ _ => (fischerSq_linearForm (z σ)).symm
        _ ≤ ‖cu‖ ^ 2 * fischerSq (∏ σ : Fin d, ∑ k : Fin 4, MvPolynomial.C (z σ k) * MvPolynomial.X k) :=
            mul_le_mul_of_nonneg_left (fischerSq_prod_ge Finset.univ _ (fun _ => 1)
              (fun σ _ => hLin_hom (z σ))) (sq_nonneg _)
        _ = fischerSq P_u := by rw [hPu_eq, fischerSq_C_mul]
        _ ≤ (d.factorial : ℝ) * (l1Norm P_u) ^ 2 := fischerSq_le_factorial_mul_l1Norm_sq hPu_hom
    have hL : 0 ≤ M_u := mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => vecNorm_nonneg _)
    have hR : 0 ≤ Real.sqrt (d.factorial : ℝ) * l1Norm P_u := mul_nonneg (Real.sqrt_nonneg _) (l1Norm_nonneg _)
    nlinarith
  have hMρ_le_Q : M_u * ∏ σ : Fin d, pluckerDist ω (z σ) ≤ Real.sqrt (d.factorial : ℝ) * l1Norm Q_u := by
    have hsq : (M_u * ∏ σ : Fin d, pluckerDist ω (z σ)) ^ 2 ≤ (Real.sqrt (d.factorial : ℝ) * l1Norm Q_u) ^ 2 := by
      rw [mul_pow (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _)]
      have hterm : ∀ σ : Fin d, (vecNorm (z σ) * pluckerDist ω (z σ)) ^ 2 ≤ pluckerNormSq ω (z σ) := fun σ => by
        have hc : vecNorm (z σ) * pluckerDist ω (z σ) = pluckerNorm ω (z σ) / vecNorm ω := by
          rw [pluckerDist]; field_simp [(hz_pos σ).ne']
        rw [hc, div_pow, pluckerNorm, Real.sq_sqrt (pluckerNormSq_nonneg _ _)]
        exact div_le_self (pluckerNormSq_nonneg _ _) (one_le_pow₀ hω_ge1)
      have hprod_le : (∏ σ : Fin d, (vecNorm (z σ) * pluckerDist ω (z σ)) ^ 2) ≤
          ∏ σ : Fin d, pluckerNormSq ω (z σ) := by
        have hgen : ∀ s : Finset (Fin d),
            ∏ σ ∈ s, (vecNorm (z σ) * pluckerDist ω (z σ)) ^ 2 ≤ ∏ σ ∈ s, pluckerNormSq ω (z σ) := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hterm a) ih (Finset.prod_nonneg fun _ _ => sq_nonneg _) (pluckerNormSq_nonneg _ _)
        exact hgen Finset.univ
      calc (M_u * ∏ σ : Fin d, pluckerDist ω (z σ)) ^ 2
          = ‖cu‖ ^ 2 * ∏ σ : Fin d, (vecNorm (z σ) * pluckerDist ω (z σ)) ^ 2 := by
            dsimp only [M_u]; rw [mul_assoc, ← Finset.prod_mul_distrib, mul_pow, ← Finset.prod_pow]
        _ ≤ ‖cu‖ ^ 2 * ∏ σ : Fin d, pluckerNormSq ω (z σ) := mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _)
        _ = ‖cu‖ ^ 2 * ∏ σ : Fin d, fischerSq (∑ t : Fin 6, MvPolynomial.C (plucker ω (z σ) t) * MvPolynomial.X t) := by
            congr 1; refine Finset.prod_congr rfl fun σ _ => (fischerSq_linearForm (plucker ω (z σ))).symm
        _ ≤ ‖cu‖ ^ 2 * fischerSq (∏ σ : Fin d, ∑ t : Fin 6, MvPolynomial.C (plucker ω (z σ) t) * MvPolynomial.X t) :=
            mul_le_mul_of_nonneg_left (fischerSq_prod_ge Finset.univ _ (fun _ => 1)
              (fun σ _ => hLin_hom (plucker ω (z σ)))) (sq_nonneg _)
        _ = fischerSq Q_u := by rw [hQu_eq, fischerSq_C_mul]
        _ ≤ (d.factorial : ℝ) * (l1Norm Q_u) ^ 2 := fischerSq_le_factorial_mul_l1Norm_sq hQu_hom
    have hL : 0 ≤ M_u * ∏ σ : Fin d, pluckerDist ω (z σ) :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => vecNorm_nonneg _))
        (Finset.prod_nonneg fun _ _ => pluckerDist_nonneg _ _)
    have hR : 0 ≤ Real.sqrt (d.factorial : ℝ) * l1Norm Q_u := mul_nonneg (Real.sqrt_nonneg _) (l1Norm_nonneg _)
    nlinarith
  -- Bound each `‖Q(z σ)‖ ≤ (2 √2 D l1Norm QC) * (vecNorm (z σ))^D * (pluckerDist ω (z σ))^θ`!
  have hQω_le : ‖MvPolynomial.eval ω QC‖ / (vecNorm ω) ^ D ≤
      Real.sqrt 2 * (D : ℝ) * l1Norm QC * q₀ := by
    have hraw : ‖MvPolynomial.eval ω QC‖ ≤ l1Norm QC * (vecNorm ω) ^ D := by
      rw [MvPolynomial.eval_eq', l1Norm, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
      rw [norm_mul, norm_prod]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hdeg : ∑ k : Fin 4, e k = D := by
        have hw := (hQ_hom.map (Int.castRingHom ℂ)) (MvPolynomial.mem_support_iff.mp he)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
      rw [← hdeg, ← Finset.prod_pow_eq_pow_sum]
      have hgen : ∀ s : Finset (Fin 4), ∏ k ∈ s, ‖ω k ^ e k‖ ≤ ∏ k ∈ s, (vecNorm ω) ^ e k := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert k s hk ih =>
          rw [Finset.prod_insert hk, Finset.prod_insert hk, norm_pow]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_coord_le_vecNorm ω k) _) ih
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      exact hgen Finset.univ
    have hfrac_le1 : ‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have h12 : (1 : ℝ) ≤ Real.sqrt 2 * (D : ℝ) := by nlinarith
      exact hraw.trans (by nlinarith [mul_nonneg hQ_pos.le (pow_nonneg hω_pos.le D)])
    have hq₀_eq : q₀ = ‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D) := by
      dsimp only [q₀]; rw [ite_eq_right hQ0, min_eq_right hfrac_le1]
    rw [hq₀_eq]
    have hden_ne : Real.sqrt 2 * (D : ℝ) * l1Norm QC ≠ 0 := by positivity
    have hωD_ne : (vecNorm ω) ^ D ≠ 0 := (pow_pos hω_pos D).ne'
    field_simp [hden_ne, hωD_ne]
    exact le_rfl
  have hQ_pt : ∀ σ : Fin d, ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (z σ) Q‖ ≤
      (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) * (vecNorm (z σ)) ^ D * (pluckerDist ω (z σ)) ^ θ := fun σ => by
    have hev_map : MvPolynomial.eval₂ (Int.castRingHom ℂ) (z σ) Q = MvPolynomial.eval (z σ) QC := by
      dsimp only [QC]; rw [MvPolynomial.eval_map]
    rw [hev_map]
    have h1 := norm_eval_le_of_pluckerDist (hQ_hom.map (Int.castRingHom ℂ)) hω_pos (hz_pos σ)
    have h2 := rpow_add_le_two_mul_rpow hδ_pos (hδ_le σ) (pluckerDist_le_one ω (z σ)) hθ0 hθ1 hθ_q₀
    calc ‖MvPolynomial.eval (z σ) QC‖
        ≤ (vecNorm (z σ)) ^ D * (‖MvPolynomial.eval ω QC‖ / (vecNorm ω) ^ D +
            Real.sqrt 2 * (D : ℝ) * l1Norm QC * pluckerDist ω (z σ)) := h1
      _ ≤ (vecNorm (z σ)) ^ D * (Real.sqrt 2 * (D : ℝ) * l1Norm QC * q₀ +
            Real.sqrt 2 * (D : ℝ) * l1Norm QC * pluckerDist ω (z σ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hQω_le le_rfl) (pow_nonneg (vecNorm_nonneg _) D)
      _ = (Real.sqrt 2 * (D : ℝ) * l1Norm QC) * (vecNorm (z σ)) ^ D * (q₀ + pluckerDist ω (z σ)) := by ring
      _ ≤ (Real.sqrt 2 * (D : ℝ) * l1Norm QC) * (vecNorm (z σ)) ^ D * (2 * (pluckerDist ω (z σ)) ^ θ) :=
          mul_le_mul_of_nonneg_left h2 (by have := vecNorm_nonneg (z σ); positivity)
      _ = (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) * (vecNorm (z σ)) ^ D * (pluckerDist ω (z σ)) ^ θ := by ring
  have hprod_Q : ∏ σ : Fin d, ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (z σ) Q‖ ≤
      (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (∏ σ : Fin d, vecNorm (z σ)) ^ D *
        (∏ σ : Fin d, pluckerDist ω (z σ)) ^ θ := by
    have hgen : ∀ s : Finset (Fin d),
        ∏ σ ∈ s, ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (z σ) Q‖ ≤
          ∏ σ ∈ s, ((2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) * (vecNorm (z σ)) ^ D *
            (pluckerDist ω (z σ)) ^ θ) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hza := vecNorm_nonneg (z a)
        have hpa := Real.rpow_nonneg (pluckerDist_nonneg ω (z a)) θ
        exact mul_le_mul (hQ_pt a) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    have hrpow_prod : (∏ σ : Fin d, (pluckerDist ω (z σ)) ^ θ) = (∏ σ : Fin d, pluckerDist ω (z σ)) ^ θ := by
      have hgen : ∀ s : Finset (Fin d),
          (∏ σ ∈ s, (pluckerDist ω (z σ)) ^ θ) = (∏ σ ∈ s, pluckerDist ω (z σ)) ^ θ := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
            Real.mul_rpow (pluckerDist_nonneg _ _) (Finset.prod_nonneg fun _ _ => pluckerDist_nonneg _ _)]
      exact hgen Finset.univ
    calc ∏ σ : Fin d, ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (z σ) Q‖
        ≤ ∏ σ : Fin d, ((2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) * (vecNorm (z σ)) ^ D *
            (pluckerDist ω (z σ)) ^ θ) := hgen Finset.univ
      _ = (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (∏ σ : Fin d, vecNorm (z σ)) ^ D *
            (∏ σ : Fin d, pluckerDist ω (z σ)) ^ θ := by
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow, hrpow_prod]; ring
  -- Combine `M_u ^ D * (∏ ρ_σ) ^ θ = M_u ^ (D - θ) * (M_u * ∏ ρ_σ) ^ θ`!
  have hM_pos : 0 < M_u := mul_pos (norm_pos_iff.mpr hlead) (Finset.prod_pos fun σ _ => hz_pos σ)
  have hDθ_nn : 0 ≤ (D : ℝ) - θ := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hM_split : M_u ^ D * (∏ σ : Fin d, pluckerDist ω (z σ)) ^ θ =
      M_u ^ ((D : ℝ) - θ) * (M_u * ∏ σ : Fin d, pluckerDist ω (z σ)) ^ θ := by
    rw [Real.mul_rpow hM_pos.le (Finset.prod_nonneg fun _ _ => pluckerDist_nonneg _ _), ← mul_assoc,
      ← Real.rpow_add hM_pos, sub_add_cancel, Real.rpow_natCast]
  have hfac1 : M_u ^ ((D : ℝ) - θ) ≤ (Real.sqrt (d.factorial : ℝ) * l1Norm P_u) ^ ((D : ℝ) - θ) :=
    Real.rpow_le_rpow hM_pos.le hM_le_P hDθ_nn
  have hfac2 : (M_u * ∏ σ : Fin d, pluckerDist ω (z σ)) ^ θ ≤
      (Real.sqrt (d.factorial : ℝ) * l1Norm Q_u) ^ θ :=
    Real.rpow_le_rpow
      (mul_nonneg hM_pos.le (Finset.prod_nonneg fun _ _ => pluckerDist_nonneg _ _)) hMρ_le_Q hθ0
  have hrt_pos : 0 < Real.sqrt (d.factorial : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos d)
  have hprod_bound : M_u ^ D * (∏ σ : Fin d, pluckerDist ω (z σ)) ^ θ ≤
      (Real.sqrt (d.factorial : ℝ)) ^ D * (l1Norm P_u) ^ ((D : ℝ) - θ) * (l1Norm Q_u) ^ θ := by
    calc M_u ^ D * (∏ σ : Fin d, pluckerDist ω (z σ)) ^ θ
        = M_u ^ ((D : ℝ) - θ) * (M_u * ∏ σ : Fin d, pluckerDist ω (z σ)) ^ θ := hM_split
      _ ≤ (Real.sqrt (d.factorial : ℝ) * l1Norm P_u) ^ ((D : ℝ) - θ) *
            (Real.sqrt (d.factorial : ℝ) * l1Norm Q_u) ^ θ :=
          mul_le_mul hfac1 hfac2 (Real.rpow_nonneg (mul_nonneg hM_pos.le
            (Finset.prod_nonneg fun _ _ => pluckerDist_nonneg _ _)) θ)
            (Real.rpow_nonneg (mul_nonneg hrt_pos.le (l1Norm_nonneg _)) _)
      _ = ((Real.sqrt (d.factorial : ℝ)) ^ ((D : ℝ) - θ) * (Real.sqrt (d.factorial : ℝ)) ^ θ) *
            (l1Norm P_u) ^ ((D : ℝ) - θ) * (l1Norm Q_u) ^ θ := by
          rw [Real.mul_rpow hrt_pos.le (l1Norm_nonneg _), Real.mul_rpow hrt_pos.le (l1Norm_nonneg _)]; ring
      _ = (Real.sqrt (d.factorial : ℝ)) ^ D * (l1Norm P_u) ^ ((D : ℝ) - θ) * (l1Norm Q_u) ^ θ := by
          rw [← Real.rpow_add hrt_pos, sub_add_cancel, Real.rpow_natCast]
  rw [hres_ev, norm_mul, norm_pow, norm_prod]
  calc ‖cu‖ ^ D * ∏ σ : Fin d, ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (z σ) Q‖
      ≤ ‖cu‖ ^ D * ((2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (∏ σ : Fin d, vecNorm (z σ)) ^ D *
          (∏ σ : Fin d, pluckerDist ω (z σ)) ^ θ) :=
        mul_le_mul_of_nonneg_left hprod_Q (pow_nonneg (norm_nonneg _) D)
    _ = (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (M_u ^ D * (∏ σ : Fin d, pluckerDist ω (z σ)) ^ θ) := by
        dsimp only [M_u]; rw [mul_pow]; ring
    _ ≤ (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d *
          ((Real.sqrt (d.factorial : ℝ)) ^ D * (l1Norm P_u) ^ ((D : ℝ) - θ) * (l1Norm Q_u) ^ θ) :=
        mul_le_mul_of_nonneg_left hprod_bound (by positivity)
    _ = _ := by ring

/-- Continuous extension of `pointwise_theta_resultant_at_good_u` to ALL `u : Fin m × Fin 4 → ℂ`. -/
theorem pointwise_theta_resultant_all_u {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {DB : ℕ} (hDB : 1 ≤ DB) {B : MvPolynomial (Fin 4) ℤ} (hB_hom : B.IsHomogeneous DB)
    (hB_mem : B ∈ 𝔭) (hB_ne : MvPolynomial.eval₂ (Int.castRingHom ℂ) ω B ≠ 0)
    {D : ℕ} (hD : 1 ≤ D) {Q : MvPolynomial (Fin 4) ℤ} (hQ_hom : Q.IsHomogeneous D)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ_q₀ :
      let QC := Q.map (Int.castRingHom ℂ)
      let BC := B.map (Int.castRingHom ℂ)
      let δ_B := ‖MvPolynomial.eval ω BC‖ / (Real.sqrt 2 * (DB : ℝ) * l1Norm BC * (vecNorm ω) ^ DB)
      let q₀ := if l1Norm QC = 0 then 0
        else min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))
      q₀ ≤ δ_B ^ θ)
    (u : Fin m × Fin 4 → ℂ) :
    let d := chowDeg h𝔭 hdim
    let QC := Q.map (Int.castRingHom ℂ)
    ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) u (resultant h𝔭 hdim hQ_hom)‖ ≤
      (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
        (l1Norm (chowLastPoly h𝔭 hdim u)) ^ ((D : ℝ) - θ) *
        (l1Norm (chowLastSkewPoly ω h𝔭 hdim u)) ^ θ := by
  intro d QC
  obtain ⟨v, ε₀, hε₀, hlead⟩ := exists_perturbation_lead_ne_zero h𝔭 hdim u
  have hF_last : ∀ e ∈ (chowForm h𝔭 hdim).support, ∑ k : Fin 4, e (Fin.last m, k) = d := fun e he => by
    have hw := chowForm_isWeightedHomogeneous h𝔭 hdim (Fin.last m) (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
    simp only [rowWeight, smul_eq_mul, mul_ite, mul_one, mul_zero] at hw
    rw [Fintype.sum_prod_type] at hw
    have hinner : ∀ x : Fin (m + 1), (∑ k : Fin 4, if x = Fin.last m then e (x, k) else 0) =
        if x = Fin.last m then ∑ k : Fin 4, e (x, k) else 0 := fun x => by split_ifs <;> simp
    simp_rw [hinner] at hw
    simpa [Finset.sum_ite_eq'] using hw
  have hcont_R : Continuous fun ε : ℝ =>
      ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (interpVec u v ε) (resultant h𝔭 hdim hQ_hom)‖ :=
    (continuous_eval₂_interpVec u v _).norm
  have hcont_P : Continuous fun ε : ℝ => l1Norm (chowLastPoly h𝔭 hdim (interpVec u v ε)) :=
    continuous_l1Norm_lastRow (fun k => MvPolynomial.X k) (fun k => MvPolynomial.isHomogeneous_X ℂ k)
      hF_last u v
  have hcont_Q : Continuous fun ε : ℝ => l1Norm (chowLastSkewPoly ω h𝔭 hdim (interpVec u v ε)) := by
    have hL : ∀ k : Fin 4,
        (MvPolynomial.rename (fun q : Fin 1 × Fin 6 => q.2) (skewLinPoly ω (0 : Fin 1) k)).IsHomogeneous 1 := fun k => by
      have hXC : ∀ (t : Fin 6) (c : ℂ),
          (MvPolynomial.X t * MvPolynomial.C c : MvPolynomial (Fin 6) ℂ).IsHomogeneous 1 := fun t c => by
        simpa using (MvPolynomial.isHomogeneous_X ℂ t).mul (MvPolynomial.isHomogeneous_C (Fin 6) c)
      fin_cases k
      · simp only [skewLinPoly, map_add, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C]
        exact ((hXC 0 (ω 1)).add (hXC 1 (ω 2))).add (hXC 2 (ω 3))
      · simp only [skewLinPoly, map_add, map_neg, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C]
        exact ((hXC 0 (ω 0)).neg.add (hXC 3 (ω 2))).add (hXC 4 (ω 3))
      · simp only [skewLinPoly, map_add, map_sub, map_neg, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C]
        exact ((hXC 1 (ω 0)).neg.sub (hXC 3 (ω 1))).add (hXC 5 (ω 3))
      · simp only [skewLinPoly, map_sub, map_neg, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C]
        exact ((hXC 2 (ω 0)).neg.sub (hXC 4 (ω 1))).sub (hXC 5 (ω 2))
    exact continuous_l1Norm_lastRow _ hL hF_last u v
  have hDθ_nn : 0 ≤ (D : ℝ) - θ := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hcont_Ppow : Continuous fun ε : ℝ => (l1Norm (chowLastPoly h𝔭 hdim (interpVec u v ε))) ^ ((D : ℝ) - θ) :=
    hcont_P.rpow_const fun _ => Or.inr hDθ_nn
  have hcont_Qpow : Continuous fun ε : ℝ => (l1Norm (chowLastSkewPoly ω h𝔭 hdim (interpVec u v ε))) ^ θ :=
    hcont_Q.rpow_const fun _ => Or.inr hθ0
  have hcont_RHS : Continuous fun ε : ℝ =>
      (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
        (l1Norm (chowLastPoly h𝔭 hdim (interpVec u v ε))) ^ ((D : ℝ) - θ) *
        (l1Norm (chowLastSkewPoly ω h𝔭 hdim (interpVec u v ε))) ^ θ :=
    (Continuous.mul continuous_const hcont_Ppow).mul hcont_Qpow
  have _ : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have hev_mem : Set.Ioo (0 : ℝ) ε₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT hε₀
  have hle := le_of_tendsto_of_tendsto
    (hcont_R.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hcont_RHS.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem hev_mem fun ε hε =>
      pointwise_theta_resultant_at_good_u hω0 h𝔭 hdim hDB hB_hom hB_mem hB_ne hD hQ_hom
        hθ0 hθ1 hθ_q₀ (interpVec u v ε) (hlead ε hε.1 hε.2))
  simpa [interpVec_zero] using hle

/-- Dimension-0 `θ`-interpolated archimedean Bézout bound! -/
theorem archimedean_bezout_dim0_theta {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔭 : AdmissiblePrime 𝔭) (hdim : HasDim h𝔭 0)
    {DB : ℕ} (hDB : 1 ≤ DB) {B : MvPolynomial (Fin 4) ℤ} (hB_hom : B.IsHomogeneous DB)
    (hB_mem : B ∈ 𝔭) (hB_ne : MvPolynomial.eval₂ (Int.castRingHom ℂ) ω B ≠ 0)
    {D : ℕ} (hD : 1 ≤ D) {Q : MvPolynomial (Fin 4) ℤ} (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ_q₀ :
      let QC := Q.map (Int.castRingHom ℂ)
      let BC := B.map (Int.castRingHom ℂ)
      let δ_B := ‖MvPolynomial.eval ω BC‖ / (Real.sqrt 2 * (DB : ℝ) * l1Norm BC * (vecNorm ω) ^ DB)
      let q₀ := if l1Norm QC = 0 then 0
        else min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))
      q₀ ≤ δ_B ^ θ) :
    let d := chowDeg h𝔭 hdim
    let QC := Q.map (Int.castRingHom ℂ)
    1 ≤ (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
          (chowNorm h𝔭 hdim) ^ ((D : ℝ) - θ) * (chowSkewNorm ω h𝔭 hdim) ^ θ := by
  intro d QC
  obtain ⟨a, ha0, hReq⟩ := resultant_dim0_eq_C h𝔭 hdim hQ_hom hQ
  set u0 : Fin 0 × Fin 4 → ℂ := fun p => Fin.elim0 p.1
  have h1_le : (1 : ℝ) ≤ ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) u0 (resultant h𝔭 hdim hQ_hom)‖ := by
    rw [hReq, MvPolynomial.eval₂_C]
    change (1 : ℝ) ≤ ‖(a : ℂ)‖
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs ha0
  have hpt := pointwise_theta_resultant_all_u hω0 h𝔭 hdim hDB hB_hom hB_mem hB_ne hD hQ_hom hθ0 hθ1 hθ_q₀ u0
  have hPu : l1Norm (chowLastPoly h𝔭 hdim u0) ≤ chowNorm h𝔭 hdim := by
    simpa using l1Norm_chowLastPoly_le h𝔭 hdim (u := u0) (M := 1) zero_le_one (fun p => Fin.elim0 p.1)
  have hQu : l1Norm (chowLastSkewPoly ω h𝔭 hdim u0) ≤ chowSkewNorm ω h𝔭 hdim := by
    have hu0 : u0 = fun p => skewVec ω (fun t => (fun q : Fin 0 × Fin 6 => Fin.elim0 q.1) (p.1, t)) p.2 := by
      funext p; exact Fin.elim0 p.1
    rw [hu0]
    exact l1Norm_chowLastSkewPoly_skew_le ω h𝔭 hdim (s := fun q => Fin.elim0 q.1) (fun q => Fin.elim0 q.1)
  have hDθ_nn : 0 ≤ (D : ℝ) - θ := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hPpow := Real.rpow_le_rpow (l1Norm_nonneg _) hPu hDθ_nn
  have hQpow := Real.rpow_le_rpow (l1Norm_nonneg _) hQu hθ0
  have hC_nn : 0 ≤ (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D := by
    have := l1Norm_nonneg QC; positivity
  refine h1_le.trans (hpt.trans ?_)
  have hmul := mul_le_mul hPpow hQpow (Real.rpow_nonneg (l1Norm_nonneg _) θ)
    (Real.rpow_nonneg (by linarith [chowNorm_ge_one h𝔭 hdim]) _)
  have hfinal := mul_le_mul_of_nonneg_left hmul hC_nn
  linarith

/-- Dimension-drop `θ`-interpolated archimedean Bézout step (`m' + 1 → m'`)! -/
theorem archimedean_bezout_step_theta {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔭 : AdmissiblePrime 𝔭) {m' : ℕ} (hdim : HasDim h𝔭 (m' + 1))
    {DB : ℕ} (hDB : 1 ≤ DB) {B : MvPolynomial (Fin 4) ℤ} (hB_hom : B.IsHomogeneous DB)
    (hB_mem : B ∈ 𝔭) (hB_ne : MvPolynomial.eval₂ (Int.castRingHom ℂ) ω B ≠ 0)
    {D : ℕ} (hD : 1 ≤ D) {Q : MvPolynomial (Fin 4) ℤ} (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ_q₀ :
      let QC := Q.map (Int.castRingHom ℂ)
      let BC := B.map (Int.castRingHom ℂ)
      let δ_B := ‖MvPolynomial.eval ω BC‖ / (Real.sqrt 2 * (DB : ℝ) * l1Norm BC * (vecNorm ω) ^ DB)
      let q₀ := if l1Norm QC = 0 then 0
        else min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))
      q₀ ≤ δ_B ^ θ) :
    let d := chowDeg h𝔭 hdim
    let m := m' + 1
    let QC := Q.map (Int.castRingHom ℂ)
    let Fmax : ℝ := (3 * vecNorm ω) ^ (m * d) * chowNorm h𝔭 hdim
    let TD : ℕ := m * (d * D)
    ∃ (n : ℕ) (𝔮 : Fin n → Ideal (MvPolynomial (Fin 4) ℤ))
      (h𝔮 : ∀ k, AdmissiblePrime (𝔮 k))
      (hdim_q : ∀ k, HasDim (h𝔮 k) m')
      (e : Fin n → ℕ),
      (∀ k, 𝔭 ≤ 𝔮 k ∧ Q ∈ 𝔮 k ∧ 1 ≤ e k) ∧
      (∑ k : Fin n, e k * chowDeg (h𝔮 k) (hdim_q k) ≤ d * D) ∧
      (∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k) ≤
        (((2 ^ (4 * m) * (4 * m) * (TD + 1)) ^ TD : ℕ) : ℝ) *
        ((TD + 1 : ℝ) ^ (4 * m)) *
        (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
        (chowNorm h𝔭 hdim) ^ D) ∧
      (∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k) ≤
        (((2 ^ (6 * m) * (6 * m) * (TD + 1)) ^ TD : ℕ) : ℝ) *
        ((TD + 1 : ℝ) ^ (6 * m)) *
        (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
        Fmax ^ ((D : ℝ) - θ) * (chowSkewNorm ω h𝔭 hdim) ^ θ) := by
  classical
  intro d m QC Fmax TD
  obtain ⟨a, H_lead, n, 𝔮, h𝔮, hdim_q, e, ha0, hH0, hHindep, _, hq_prop, hR_eq, hbez⟩ :=
    resultant_factorization h𝔭 hdim hQ_hom hQ
  set R := resultant h𝔭 hdim hQ_hom
  have hR_hom : R.IsHomogeneous TD := by
    intro u hu
    have hrow : ∀ j : Fin m, ∑ k : Fin 4, u (j, k) = d * D := fun j => by
      have hw := resultant_isWeightedHomogeneous h𝔭 hdim hQ_hom j hu
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
      simp only [rowWeightLt, smul_eq_mul, mul_ite, mul_one, mul_zero] at hw
      rw [Fintype.sum_prod_type] at hw
      have hinner : ∀ x : Fin m, (∑ k : Fin 4, if x = j then u (x, k) else 0) =
          if x = j then ∑ k : Fin 4, u (x, k) else 0 := fun x => by split_ifs <;> simp
      simp_rw [hinner] at hw
      simpa [Finset.sum_ite_eq'] using hw
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [Pi.one_apply, smul_eq_mul, mul_one, Fintype.sum_prod_type, hrow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rfl
  have hprod_hom : (∏ k : Fin n, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k)).IsHomogeneous
      (∑ k : Fin n, e k * (m * chowDeg (h𝔮 k) (hdim_q k))) := by
    have hgen : ∀ s : Finset (Fin n),
        (∏ k ∈ s, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k)).IsHomogeneous
          (∑ k ∈ s, e k * (m * chowDeg (h𝔮 k) (hdim_q k))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one _ ℤ
      | @insert k s hk ih =>
        rw [Finset.prod_insert hk, Finset.sum_insert hk]
        have hpow : ((chowForm (h𝔮 k) (hdim_q k)) ^ (e k)).IsHomogeneous
            (e k * (m * chowDeg (h𝔮 k) (hdim_q k))) := by
          simpa [smul_eq_mul, mul_comm, m] using (chowForm_isHomogeneous_total (h𝔮 k) (hdim_q k)).pow (e k)
        exact hpow.mul ih
    exact hgen Finset.univ
  have hCa0 : (MvPolynomial.C a : R1 ℤ m) ≠ 0 := fun h0 => ha0 (MvPolynomial.C_eq_zero.mp h0)
  have hprod0 : (∏ k : Fin n, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (chowForm_ne_zero (h𝔮 k) (hdim_q k))
  have hH_hom_ex : ∃ dH : ℕ, H_lead.IsHomogeneous dH ∧
      dH + ∑ k : Fin n, e k * (m * chowDeg (h𝔮 k) (hdim_q k)) = TD := by
    have hR_hom' := hR_hom; rw [hR_eq] at hR_hom'
    obtain ⟨d1, d2, hd1, hd2, hsum1⟩ := isWeightedHomogeneous_of_mul (mul_ne_zero (mul_ne_zero hCa0 hH0) hprod0) hR_hom'
    have hd2_eq : d2 = ∑ k : Fin n, e k * (m * chowDeg (h𝔮 k) (hdim_q k)) :=
      isWeightedHomogeneous_unique hprod0 hd2 hprod_hom
    obtain ⟨dCa, dH, hdCa, hdH, hsum2⟩ := isWeightedHomogeneous_of_mul (mul_ne_zero hCa0 hH0) hd1
    have hdCa_eq : dCa = 0 := isWeightedHomogeneous_unique hCa0 hdCa (MvPolynomial.isHomogeneous_C _ a)
    exact ⟨dH, hdH, by omega⟩
  obtain ⟨dH, hdH, hdeg_tot⟩ := hH_hom_ex
  have ha_ge1 : (1 : ℝ) ≤ ‖(a : ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs ha0
  let idx := Option ((k : Fin n) × Fin (e k))
  let deg : idx → ℕ | none => dH | some ⟨k, _⟩ => m * chowDeg (h𝔮 k) (hdim_q k)
  have hdeg_sum : ∑ i : idx, deg i = TD := by
    rw [Fintype.sum_option, Fintype.sum_sigma]; simpa [deg] using hdeg_tot
  refine ⟨n, 𝔮, h𝔮, hdim_q, e, hq_prop, hbez, ?_, ?_⟩
  · -- Height Bézout (identical to `archimedean_bezout_step`)
    set RC := R.map (Int.castRingHom ℂ)
    have hRC_hom : RC.IsHomogeneous TD := hR_hom.map _
    let fac : idx → MvPolynomial (Fin m × Fin 4) ℂ
      | none => H_lead.map (Int.castRingHom ℂ)
      | some ⟨k, _⟩ => (chowForm (h𝔮 k) (hdim_q k)).map (Int.castRingHom ℂ)
    have hfac_hom : ∀ i ∈ (Finset.univ : Finset idx), (fac i).IsHomogeneous (deg i) := by
      intro i _; rcases i with _ | ⟨k, _⟩
      · exact hdH.map _
      · exact (chowForm_isHomogeneous_total (h𝔮 k) (hdim_q k)).map _
    have hRC_fac : MvPolynomial.C (a : ℂ) * ∏ i : idx, fac i = RC := by
      have hinner : ∏ i : idx, fac i =
          H_lead.map (Int.castRingHom ℂ) * ∏ k : Fin n, ((chowForm (h𝔮 k) (hdim_q k)).map (Int.castRingHom ℂ)) ^ (e k) := by
        rw [Fintype.prod_option, Fintype.prod_sigma]
        refine congrArg (H_lead.map (Int.castRingHom ℂ) * ·) (Finset.prod_congr rfl fun k _ => by simp [fac])
      rw [hinner]; dsimp only [RC]
      rw [hR_eq, map_mul, map_mul, MvPolynomial.map_C, map_prod, mul_assoc]
      have hpow_eq : (∏ k : Fin n, ((chowForm (h𝔮 k) (hdim_q k)) ^ (e k)).map (Int.castRingHom ℂ)) =
          ∏ k : Fin n, ((chowForm (h𝔮 k) (hdim_q k)).map (Int.castRingHom ℂ)) ^ (e k) :=
        Finset.prod_congr rfl fun k _ => map_pow _ _ _
      rw [hpow_eq]; rfl
    have hcard_eq : Fintype.card (Fin m × Fin 4) = 4 * m := by simp [mul_comm]
    have hmax_eq : max (4 * m) 1 = 4 * m := max_eq_left (by omega)
    have hprod_bound := l1Norm_prod_le_of_eq_C_mul_prod Finset.univ (a : ℂ) fac deg hfac_hom
    rw [hRC_fac, hdeg_sum, hcard_eq, hmax_eq, Fintype.prod_option, Fintype.prod_sigma] at hprod_bound
    have hH_ge1 : (1 : ℝ) ≤ l1Norm (H_lead.map (Int.castRingHom ℂ)) := l1Norm_ge_one_of_int_ne_zero hH0
    have hLHS_le : ∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k) ≤
        ‖(a : ℂ)‖ * (l1Norm (fac none) * ∏ k : Fin n, ∏ _r : Fin (e k), l1Norm (fac (some ⟨k, _r⟩))) := by
      have heq_prod : ∏ k : Fin n, ∏ _r : Fin (e k), l1Norm (fac (some ⟨k, _r⟩)) =
          ∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k) :=
        Finset.prod_congr rfl fun k _ => by simp [fac, chowNorm]
      rw [heq_prod]
      have hP_nn : 0 ≤ ∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k) :=
        Finset.prod_nonneg fun k _ => pow_nonneg (l1Norm_nonneg _) _
      have h1 : 1 ≤ ‖(a : ℂ)‖ * l1Norm (fac none) :=
        one_mul (1 : ℝ) ▸ mul_le_mul ha_ge1 hH_ge1 zero_le_one (norm_nonneg _)
      calc ∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k)
          = 1 * ∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k) := (one_mul _).symm
        _ ≤ (‖(a : ℂ)‖ * l1Norm (fac none)) * ∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k) :=
            mul_le_mul_of_nonneg_right h1 hP_nn
        _ = _ := by ring
    set B_ord : ℕ := TD + 1
    have hRC_deg : ∀ u ∈ RC.support, ∀ p : Fin m × Fin 4, u p < B_ord := fun u hu p => by
      have hdeg : ∑ q : Fin m × Fin 4, u q = TD := by
        have hw := hRC_hom (MvPolynomial.mem_support_iff.mp hu)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
      have hle : u p ≤ TD :=
        hdeg ▸ Finset.single_le_sum (f := fun q => u q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
      omega
    set M_R : ℝ := (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d *
      (Real.sqrt (d.factorial : ℝ)) ^ D * (chowNorm h𝔭 hdim) ^ D
    have hMR_nn : 0 ≤ M_R := by
      dsimp only [M_R]; have := l1Norm_nonneg QC; have := chowNorm_ge_one h𝔭 hdim; positivity
    have hRC_sup : ∀ r : (Fin m × Fin 4) → Fin B_ord,
        ‖MvPolynomial.eval (fun p => rootOfUnity B_ord ^ (r p : ℕ)) RC‖ ≤ M_R := fun r => by
      set u : Fin m × Fin 4 → ℂ := fun p => rootOfUnity B_ord ^ (r p : ℕ)
      rw [show MvPolynomial.eval u RC = MvPolynomial.eval₂ (Int.castRingHom ℂ) u R by dsimp only [RC]; rw [MvPolynomial.eval_map]]
      have hpt := (pointwise_resultant_bounds_all_u hω0 h𝔭 hdim hD hQ_hom u).2
      have hPu : l1Norm (chowLastPoly h𝔭 hdim u) ≤ chowNorm h𝔭 hdim := by
        simpa using l1Norm_chowLastPoly_le h𝔭 hdim (u := u) (M := 1) zero_le_one
          (fun p => by dsimp only [u]; rw [norm_rootOfUnity_pow])
      refine hpt.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (l1Norm_nonneg _) hPu D) ?_)
      have := l1Norm_nonneg QC; positivity
    have hRC_le : l1Norm RC ≤ ((TD + 1 : ℝ) ^ (4 * m)) * M_R := by
      have h1 := l1Norm_le_of_sup_rootsOfUnity (B := B_ord) (by omega) RC hRC_deg hMR_nn hRC_sup
      rw [hcard_eq] at h1; simpa [B_ord] using h1
    calc ∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k)
        ≤ (((2 ^ (4 * m) * (4 * m) * (TD + 1)) ^ TD : ℕ) : ℝ) * l1Norm RC := hLHS_le.trans hprod_bound
      _ ≤ (((2 ^ (4 * m) * (4 * m) * (TD + 1)) ^ TD : ℕ) : ℝ) * (((TD + 1 : ℝ) ^ (4 * m)) * M_R) :=
          mul_le_mul_of_nonneg_left hRC_le (Nat.cast_nonneg _)
      _ = _ := by dsimp only [M_R]; ring
  · -- `θ`-Skew-Value Bézout!
    set RS := evalSkewC ω m R
    have hRS_hom : RS.IsHomogeneous TD := evalSkewC_isHomogeneous ω hR_hom
    let fac : idx → MvPolynomial (Fin m × Fin 6) ℂ
      | none => evalSkewC ω m H_lead
      | some ⟨k, _⟩ => evalSkewC ω m (chowForm (h𝔮 k) (hdim_q k))
    have hfac_hom : ∀ i ∈ (Finset.univ : Finset idx), (fac i).IsHomogeneous (deg i) := by
      intro i _; rcases i with _ | ⟨k, _⟩
      · exact evalSkewC_isHomogeneous ω hdH
      · exact evalSkewC_isHomogeneous ω (chowForm_isHomogeneous_total (h𝔮 k) (hdim_q k))
    have hRS_fac : MvPolynomial.C (a : ℂ) * ∏ i : idx, fac i = RS := by
      have hinner : ∏ i : idx, fac i =
          evalSkewC ω m H_lead * ∏ k : Fin n, (evalSkewC ω m (chowForm (h𝔮 k) (hdim_q k))) ^ (e k) := by
        rw [Fintype.prod_option, Fintype.prod_sigma]
        refine congrArg (evalSkewC ω m H_lead * ·) (Finset.prod_congr rfl fun k _ => by simp [fac])
      rw [hinner]; dsimp only [RS]
      rw [hR_eq, map_mul, map_mul, map_prod, mul_assoc]
      have hCa : evalSkewC ω m (MvPolynomial.C a) = MvPolynomial.C (a : ℂ) := by simp [evalSkewC]
      have hpow_eq : (∏ k : Fin n, evalSkewC ω m ((chowForm (h𝔮 k) (hdim_q k)) ^ (e k))) =
          ∏ k : Fin n, (evalSkewC ω m (chowForm (h𝔮 k) (hdim_q k))) ^ (e k) :=
        Finset.prod_congr rfl fun k _ => map_pow _ _ _
      rw [hCa, hpow_eq]
    have hcard_eq : Fintype.card (Fin m × Fin 6) = 6 * m := by simp [mul_comm]
    have hmax_eq : max (6 * m) 1 = 6 * m := max_eq_left (by omega)
    have hprod_bound := l1Norm_prod_le_of_eq_C_mul_prod Finset.univ (a : ℂ) fac deg hfac_hom
    rw [hRS_fac, hdeg_sum, hcard_eq, hmax_eq, Fintype.prod_option, Fintype.prod_sigma] at hprod_bound
    have hH_ge1 : (1 : ℝ) ≤ l1Norm (evalSkewC ω m H_lead) :=
      (l1Norm_ge_one_of_int_ne_zero hH0).trans (l1Norm_evalSkewC_Hlead_ge hω0 hHindep)
    have hLHS_le : ∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k) ≤
        ‖(a : ℂ)‖ * (l1Norm (fac none) * ∏ k : Fin n, ∏ _r : Fin (e k), l1Norm (fac (some ⟨k, _r⟩))) := by
      have heq_prod : ∏ k : Fin n, ∏ _r : Fin (e k), l1Norm (fac (some ⟨k, _r⟩)) =
          ∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k) :=
        Finset.prod_congr rfl fun k _ => by simp [fac, chowSkewNorm, m]
      rw [heq_prod]
      have hP_nn : 0 ≤ ∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k) :=
        Finset.prod_nonneg fun k _ => pow_nonneg (l1Norm_nonneg _) _
      have h1 : 1 ≤ ‖(a : ℂ)‖ * l1Norm (fac none) :=
        one_mul (1 : ℝ) ▸ mul_le_mul ha_ge1 hH_ge1 zero_le_one (norm_nonneg _)
      calc ∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k)
          = 1 * ∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k) := (one_mul _).symm
        _ ≤ (‖(a : ℂ)‖ * l1Norm (fac none)) * ∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k) :=
            mul_le_mul_of_nonneg_right h1 hP_nn
        _ = _ := by ring
    set B_ord : ℕ := TD + 1
    have hRS_deg : ∀ u ∈ RS.support, ∀ p : Fin m × Fin 6, u p < B_ord := fun u hu p => by
      have hdeg : ∑ q : Fin m × Fin 6, u q = TD := by
        have hw := hRS_hom (MvPolynomial.mem_support_iff.mp hu)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
      have hle : u p ≤ TD :=
        hdeg ▸ Finset.single_le_sum (f := fun q => u q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
      omega
    have hDθ_nn : 0 ≤ (D : ℝ) - θ := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      linarith
    have hFmax_nn : 0 ≤ Fmax := by
      dsimp only [Fmax]; have := vecNorm_nonneg ω; have := chowNorm_ge_one h𝔭 hdim; positivity
    set M_S : ℝ := (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
      Fmax ^ ((D : ℝ) - θ) * (chowSkewNorm ω h𝔭 hdim) ^ θ
    have hMS_nn : 0 ≤ M_S := by
      dsimp only [M_S]; have := l1Norm_nonneg QC
      have h1 := Real.rpow_nonneg hFmax_nn ((D : ℝ) - θ)
      have h2 := Real.rpow_nonneg (l1Norm_nonneg (evalSkewC ω (m + 1) (chowForm h𝔭 hdim))) θ
      dsimp only [chowSkewNorm]; positivity
    have hRS_sup : ∀ r : (Fin m × Fin 6) → Fin B_ord,
        ‖MvPolynomial.eval (fun p => rootOfUnity B_ord ^ (r p : ℕ)) RS‖ ≤ M_S := fun r => by
      set s : Fin m × Fin 6 → ℂ := fun p => rootOfUnity B_ord ^ (r p : ℕ)
      set u : Fin m × Fin 4 → ℂ := fun p => skewVec ω (fun t => s (p.1, t)) p.2
      have hs1 : ∀ p, ‖s p‖ ≤ 1 := fun p => by dsimp only [s]; rw [norm_rootOfUnity_pow]
      have hu_le : ∀ p, ‖u p‖ ≤ 3 * vecNorm ω := fun p =>
        norm_skewVec_le ω (fun t => s (p.1, t)) (fun t => hs1 (p.1, t)) p.2
      rw [eval_evalSkewC ω s R]
      have hpt := pointwise_theta_resultant_all_u hω0 h𝔭 hdim hDB hB_hom hB_mem hB_ne hD hQ_hom hθ0 hθ1 hθ_q₀ u
      have hPu : l1Norm (chowLastPoly h𝔭 hdim u) ≤ Fmax :=
        l1Norm_chowLastPoly_le h𝔭 hdim (mul_nonneg (by norm_num) (vecNorm_nonneg ω)) hu_le
      have hQu : l1Norm (chowLastSkewPoly ω h𝔭 hdim u) ≤ chowSkewNorm ω h𝔭 hdim :=
        l1Norm_chowLastSkewPoly_skew_le ω h𝔭 hdim hs1
      have hPpow := Real.rpow_le_rpow (l1Norm_nonneg _) hPu hDθ_nn
      have hQpow := Real.rpow_le_rpow (l1Norm_nonneg _) hQu hθ0
      have hC_nn : 0 ≤ (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D := by
        have := l1Norm_nonneg QC; positivity
      have hmul := mul_le_mul hPpow hQpow (Real.rpow_nonneg (l1Norm_nonneg _) θ) (Real.rpow_nonneg hFmax_nn _)
      have hfinal := mul_le_mul_of_nonneg_left hmul hC_nn
      dsimp only [M_S]
      linarith
    have hRS_le : l1Norm RS ≤ ((TD + 1 : ℝ) ^ (6 * m)) * M_S := by
      have h1 := l1Norm_le_of_sup_rootsOfUnity (B := B_ord) (by omega) RS hRS_deg hMS_nn hRS_sup
      rw [hcard_eq] at h1; simpa [B_ord] using h1
    calc ∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k)
        ≤ (((2 ^ (6 * m) * (6 * m) * (TD + 1)) ^ TD : ℕ) : ℝ) * l1Norm RS := hLHS_le.trans hprod_bound
      _ ≤ (((2 ^ (6 * m) * (6 * m) * (TD + 1)) ^ TD : ℕ) : ℝ) * (((TD + 1 : ℝ) ^ (6 * m)) * M_S) :=
          mul_le_mul_of_nonneg_left hRS_le (Nat.cast_nonneg _)
      _ = _ := by dsimp only [M_S]; ring

end ThetaBezout

end Nesterenko1996.Criterion
