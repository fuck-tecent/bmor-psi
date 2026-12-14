import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassZeroFree

/-!
# M-Uniform Polynomial & Log-Strip Bounds for Ray-Class Hecke L-Functions

Upgrades the fixed-modulus bounds in `CubicRayClassZeroFree` to explicit polynomial
dependence on the modulus `M >= 1` (with absolute constants independent of `M`):
1. `card_cubicUnitResidues_le`: `(cubicUnitResidues M).card <= M^3`,
   `rayPrincipalResidue_le_gamma0`, and `gamma0_div_cube_le_rayPrincipalResidue`.
2. `card_fundDomainFinset_le_linear`: `(fundDomainFinset X).card <= C_fd * X` for `X >= 1`.
3. `norm_rayGrossenchar_sum_sub_main_polyM`: `O(M^6 * (1 + |j| + |k|) * X^(2/3))` uniformly in `M`.
4. `norm_rayHeckeLExt_polyM`: on `3/4 <= Re(s) <= 2`,
   - nontrivial `(χ, j, k)`: `‖rayHeckeLExt χ j k s‖ <= C * M^6 * (1 + |j| + |k|) * (1 + ‖s‖)`;
   - trivial `χ`: `‖(s - 1) * rayHeckeLExt χ 0 0 s‖ <= C * M^6 * (1 + ‖s‖)^2`.
5. `norm_rayHeckeLExt_near_one_le_log` and `norm_deriv_rayHeckeLExt_near_one_le_log_sq`:
   for nontrivial `χ : RayChar M` (`j = k = 0`), on `1 - 1 / (60 * log (2 * M)) <= σ <= 1`,
   `‖rayHeckeLExt χ 0 0 σ‖ <= C * log (2 * M)` and
   `‖deriv (rayHeckeLExt χ 0 0) σ‖ <= C * (log (2 * M))^2`.
-/

namespace HeathBrown2001

open Complex Filter Topology BigOperators
open scoped Classical

noncomputable section

/-! ## Section 1: Explicit Cardinality and Residue Bounds in `M` -/

lemma card_cubicResidueFinset_le (M : ℕ) : (cubicResidueFinset M).card ≤ M ^ 3 := by
  unfold cubicResidueFinset
  calc (((Finset.range M ×ˢ Finset.range M) ×ˢ Finset.range M).image
          (fun t => (⟨(t.1.1 : ℤ), (t.1.2 : ℤ), (t.2 : ℤ)⟩ : CubicInt))).card
      ≤ ((Finset.range M ×ˢ Finset.range M) ×ˢ Finset.range M).card := Finset.card_image_le
    _ = M * M * M := by simp [Finset.card_product, Finset.card_range]
    _ = M ^ 3 := by ring

lemma card_cubicUnitResidues_le (M : ℕ) : (cubicUnitResidues M).card ≤ M ^ 3 :=
  (Finset.card_filter_le _ _).trans (card_cubicResidueFinset_le M)

lemma card_cubicUnitResidues_pos {M : ℕ} (hM : 1 ≤ M) : 1 ≤ (cubicUnitResidues M).card := by
  refine Finset.card_pos.mpr ⟨cubicMod M 1, ?_⟩
  refine Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM 1, ?_⟩
  rw [← coprime_norm_of_cubicCongr (cubicCongr_cubicMod 1)]
  have h1 : (1 : CubicInt).norm.natAbs = 1 := by unfold CubicInt.norm; norm_num
  rw [h1]
  exact Nat.coprime_one_left M

lemma rayPrincipalResidue_le_gamma0 {M : ℕ} (hM : 1 ≤ M) :
    rayPrincipalResidue M ≤ gamma0 := by
  unfold rayPrincipalResidue
  have hM3_pos : (0 : ℝ) < (M : ℝ) ^ 3 := by
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    positivity
  have hcard : ((cubicUnitResidues M).card : ℝ) ≤ (M : ℝ) ^ 3 := by
    exact_mod_cast card_cubicUnitResidues_le M
  have hrat : ((cubicUnitResidues M).card : ℝ) / (M : ℝ) ^ 3 ≤ 1 :=
    (div_le_one hM3_pos).mpr hcard
  have hg := gamma0_pos
  nlinarith

lemma gamma0_div_cube_le_rayPrincipalResidue {M : ℕ} (hM : 1 ≤ M) :
    gamma0 / (M : ℝ) ^ 3 ≤ rayPrincipalResidue M := by
  unfold rayPrincipalResidue
  have hM3_pos : (0 : ℝ) < (M : ℝ) ^ 3 := by
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    positivity
  have h1 : (1 : ℝ) ≤ ((cubicUnitResidues M).card : ℝ) := by
    exact_mod_cast card_cubicUnitResidues_pos hM
  have hg := gamma0_pos
  calc gamma0 / (M : ℝ) ^ 3 = (1 / (M : ℝ) ^ 3) * gamma0 := by ring
    _ ≤ (((cubicUnitResidues M).card : ℝ) / (M : ℝ) ^ 3) * gamma0 := by gcongr

/-! ## Section 2: Absolute Linear Bound on `fundDomainFinset X` -/

lemma card_fundDomainFinset_le_linear :
    ∃ C_fd > 0, ∀ X : ℝ, 1 ≤ X → ((fundDomainFinset X).card : ℝ) ≤ C_fd * X := by
  obtain ⟨C1, hC1_pos, hC1⟩ := card_fundDomainFinset_congr 1 le_rfl 0
  refine ⟨gamma0 + C1, by linarith [gamma0_pos], fun X hX => ?_⟩
  have hfilt : (fundDomainFinset X).filter (fun z => cubicCongr 1 z 0) = fundDomainFinset X := by
    refine Finset.filter_true_of_mem (fun z _ => ?_)
    exact ⟨⟨z.a, by simp⟩, ⟨z.b, by simp⟩, ⟨z.c, by simp⟩⟩
  have hbound := hC1 X hX
  rw [hfilt] at hbound
  simp only [Nat.cast_one, one_pow, div_one] at hbound
  have hle := (abs_le.mp hbound).2
  have hpow : X ^ ((2 : ℝ) / 3) ≤ X := by
    calc X ^ ((2 : ℝ) / 3) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
      _ = X := Real.rpow_one X
  nlinarith

/-! ## Section 3: Explicit `M^6` Polynomial Bound on Partial Sums & `rayHeckeLExt` -/

lemma omegaGrossenCongrConst_le_polyM :
    ∃ C_cg > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (j k : ℤ),
      omegaGrossenCongrConst M ((j : ℝ) + thetaOf χ) k ≤
        C_cg * (M : ℝ) ^ 3 * (1 + (|j| : ℝ) + (|k| : ℝ)) := by
  obtain ⟨C_fd, hCfd_pos, hCfd⟩ := card_fundDomainFinset_le_linear
  have hlog_pos : 0 < Real.log eps0 := Real.log_pos eps0_gt_one
  have hs27 : 0 < Real.sqrt 27 := Real.sqrt_pos.mpr (by norm_num)
  have heps_pos : 0 < eps0 := eps0_pos
  set A1 : ℝ := 208 * (2 * Real.pi / (3 * Real.log eps0))
  set A2 : ℝ := 96 + 208 * (|phi0| / (3 * Real.log eps0))
  set A0 : ℝ := A1 + 1
  set K_lip : ℝ := max (max A0 A1) A2
  have hA0_pos : 0 < A0 := by unfold A0 A1; positivity
  have hKlip_pos : 0 < K_lip := lt_of_lt_of_le hA0_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  have hlip_le : ∀ {M : ℕ} (χ : RayChar M) (j k : ℤ),
      omegaGrossenLip ((j : ℝ) + thetaOf χ) k ≤ K_lip * (1 + (|j| : ℝ) + (|k| : ℝ)) := by
    intro M χ j k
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
  set B1 : ℝ := (Real.sqrt 27)⁻¹ * (2 * (27000 * Real.pi) + 2 * (Real.pi * 96 ^ 3)) + 1
  set B2 : ℝ := (Real.sqrt 27)⁻¹ * ((Real.pi / 2) * eps0 ^ 2) * K_lip
  set B3 : ℝ := 8000 * C_fd + 8000 * gamma0 + 1
  set C_cg : ℝ := B1 + B2 + B3
  have hB1_pos : 0 < B1 := by unfold B1; positivity
  have hB2_pos : 0 < B2 := by unfold B2; positivity
  have hB3_pos : 0 < B3 := by unfold B3; have := gamma0_pos; positivity
  refine ⟨C_cg, by positivity, fun {M} hM χ j k => ?_⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM3_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ hM1
  have h1jk : (1 : ℝ) ≤ 1 + (|j| : ℝ) + (|k| : ℝ) := by
    have : 0 ≤ (|j| : ℝ) := by positivity
    have : 0 ≤ (|k| : ℝ) := by positivity
    linarith
  have h20M3_ge1 : (1 : ℝ) ≤ (20 * (M : ℝ)) ^ 3 := by nlinarith
  have hfd_20M : ((fundDomainFinset ((20 * (M : ℝ)) ^ 3)).card : ℝ) ≤
      8000 * C_fd * (M : ℝ) ^ 3 := by
    calc ((fundDomainFinset ((20 * (M : ℝ)) ^ 3)).card : ℝ)
        ≤ C_fd * (20 * (M : ℝ)) ^ 3 := hCfd _ h20M3_ge1
      _ = 8000 * C_fd * (M : ℝ) ^ 3 := by ring
  unfold omegaGrossenCongrConst
  apply max_le
  · have hl := hlip_le χ j k
    have hfac_nn : 0 ≤ (Real.sqrt 27)⁻¹ * ((Real.pi / 2) * eps0 ^ 2) := by positivity
    have h1 : (Real.sqrt 27)⁻¹ *
        (2 * (27000 * Real.pi) + 2 * (Real.pi * 96 ^ 3) +
          omegaGrossenLip ((j : ℝ) + thetaOf χ) k * ((Real.pi / 2) * eps0 ^ 2)) + 1 ≤
        B1 + B2 * (1 + (|j| : ℝ) + (|k| : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hl hfac_nn
      have hrew : (Real.sqrt 27)⁻¹ *
          (2 * (27000 * Real.pi) + 2 * (Real.pi * 96 ^ 3) +
            omegaGrossenLip ((j : ℝ) + thetaOf χ) k * ((Real.pi / 2) * eps0 ^ 2)) + 1 =
          B1 + (Real.sqrt 27)⁻¹ * ((Real.pi / 2) * eps0 ^ 2) *
            omegaGrossenLip ((j : ℝ) + thetaOf χ) k := by
        unfold B1; ring
      rw [hrew]
      have hrew2 : (Real.sqrt 27)⁻¹ * ((Real.pi / 2) * eps0 ^ 2) *
          (K_lip * (1 + (|j| : ℝ) + (|k| : ℝ))) = B2 * (1 + (|j| : ℝ) + (|k| : ℝ)) := by
        unfold B2; ring
      linarith
    have hB1_le : B1 ≤ B1 * (1 + (|j| : ℝ) + (|k| : ℝ)) := by nlinarith
    have h2 : B1 + B2 * (1 + (|j| : ℝ) + (|k| : ℝ)) ≤
        (B1 + B2) * (1 + (|j| : ℝ) + (|k| : ℝ)) := by linarith
    have h3 : (B1 + B2) * (1 + (|j| : ℝ) + (|k| : ℝ)) ≤
        C_cg * (M : ℝ) ^ 3 * (1 + (|j| : ℝ) + (|k| : ℝ)) := by
      have hle : B1 + B2 ≤ C_cg * (M : ℝ) ^ 3 := by
        have : B1 + B2 ≤ C_cg := by unfold C_cg; linarith
        nlinarith
      exact mul_le_mul_of_nonneg_right hle (by linarith)
    linarith
  · have hsmall_le : ((fundDomainFinset ((20 * (M : ℝ)) ^ 3)).card : ℝ) +
        gamma0 * (20 : ℝ) ^ 3 + 1 ≤ B3 * (M : ℝ) ^ 3 := by
      have hg := gamma0_pos
      unfold B3
      nlinarith
    have h3 : B3 * (M : ℝ) ^ 3 ≤ C_cg * (M : ℝ) ^ 3 * (1 + (|j| : ℝ) + (|k| : ℝ)) := by
      have hle : B3 ≤ C_cg := by unfold C_cg; linarith
      have hM3_nn : 0 ≤ (M : ℝ) ^ 3 := by positivity
      have h1 : B3 * (M : ℝ) ^ 3 ≤ C_cg * (M : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hle hM3_nn
      have hCcg_nn : 0 ≤ C_cg * (M : ℝ) ^ 3 := by positivity
      have h2 : C_cg * (M : ℝ) ^ 3 ≤ C_cg * (M : ℝ) ^ 3 * (1 + (|j| : ℝ) + (|k| : ℝ)) :=
        le_mul_of_one_le_right hCcg_nn h1jk
      linarith
    linarith

lemma sum_rayGrossenchar_trivial_main_polyM :
    ∃ C_tr > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ X : ℝ, 1 ≤ X →
      ‖(∑ z ∈ fundDomainFinset X, rayGrossenchar (RayChar.trivial M) 0 0 z) -
        ((rayPrincipalResidue M : ℂ) * (X : ℂ))‖ ≤
      C_tr * (M : ℝ) ^ 6 * X ^ ((2 : ℝ) / 3) := by
  obtain ⟨C_cg, hCcg_pos, hCcg⟩ := omegaGrossenCongrConst_le_polyM
  refine ⟨C_cg, hCcg_pos, fun {M} hM X hX => ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hs27 : 0 < Real.sqrt 27 := Real.sqrt_pos.mpr (by norm_num)
  have hval_fu : (RayChar.trivial M).val CubicInt.fundUnit = 1 := by
    have hfu : CubicInt.fundUnit.norm.natAbs = 1 := by unfold CubicInt.fundUnit CubicInt.norm; norm_num
    have hcop : Nat.Coprime CubicInt.fundUnit.norm.natAbs M := by rw [hfu]; exact Nat.coprime_one_left M
    unfold RayChar.trivial; dsimp only; split_ifs; rfl
  have hth : thetaOf (RayChar.trivial M) = 0 := by
    unfold thetaOf; rw [hval_fu, Complex.arg_one]; simp
  have hcg0 : omegaGrossenCongrConst M 0 0 ≤ C_cg * (M : ℝ) ^ 3 := by
    have h0 := hCcg hM (RayChar.trivial M) 0 0
    simp only [Int.cast_zero, hth, add_zero, abs_zero, mul_one] at h0
    exact h0
  have hsum_eq : ∑ z ∈ fundDomainFinset X, rayGrossenchar (RayChar.trivial M) 0 0 z =
      ∑ r ∈ cubicUnitResidues M,
        ((((fundDomainFinset X).filter (fun z => cubicCongr M z r)).card : ℝ) : ℂ) := by
    have hrew : ∑ z ∈ fundDomainFinset X, rayGrossenchar (RayChar.trivial M) 0 0 z =
        ∑ z ∈ (fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M), (1 : ℂ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (fundDomainFinset X)
          (fun z => Nat.Coprime z.norm.natAbs M)]
      have hzero : ∑ z ∈ (fundDomainFinset X).filter (fun z => ¬ Nat.Coprime z.norm.natAbs M),
          rayGrossenchar (RayChar.trivial M) 0 0 z = 0 := by
        refine Finset.sum_eq_zero (fun z hz => ?_)
        unfold rayGrossenchar
        rw [(RayChar.trivial M).eq_zero_of_not_coprime z (Finset.mem_filter.mp hz).2, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl (fun z hz => ?_)
      rw [rayGrossenchar_eq_on_fundDomain (RayChar.trivial M) 0 0 (Finset.mem_filter.mp hz).1]
      have h1 : (RayChar.trivial M).val z = 1 := by
        have hcop : Nat.Coprime z.norm.natAbs M := (Finset.mem_filter.mp hz).2
        unfold RayChar.trivial; dsimp only; split_ifs; rfl
      have h2 : omegaGrossen ((0 : ℤ) + thetaOf (RayChar.trivial M)) 0 (embedMap (toRC z)) = 1 := by
        rw [hth]; unfold omegaGrossen; simp
      rw [h1, h2, one_mul]
    rw [hrew]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M))
      (t := cubicUnitResidues M) (g := cubicMod M)
      (fun z hz => by
        refine Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM z, ?_⟩
        exact (coprime_norm_of_cubicCongr (cubicCongr_cubicMod z)).mp (Finset.mem_filter.mp hz).2)
      (fun _ => (1 : ℂ))
    rw [← hfib]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hset : ((fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M)).filter
        (fun z => cubicMod M z = r) =
        (fundDomainFinset X).filter (fun z => cubicCongr M z r) := by
      ext z
      simp only [Finset.mem_filter, and_assoc]
      constructor
      · rintro ⟨hzf, _, hmod⟩; exact ⟨hzf, hmod ▸ cubicCongr_cubicMod z⟩
      · rintro ⟨hzf, hcongr⟩
        have hcop : Nat.Coprime z.norm.natAbs M :=
          (coprime_norm_of_cubicCongr hcongr).mpr (Finset.mem_filter.mp hr).2
        have hmod : cubicMod M z = r :=
          cubicMod_eq_of_cubicCongr (cubicMod_mem_cubicResidueFinset hM z)
            (Finset.mem_filter.mp hr).1
            (cubicCongr_trans (cubicCongr_symm (cubicCongr_cubicMod z)) hcongr)
        exact ⟨hzf, hcop, hmod⟩
    rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.ofReal_natCast]
  have hmain_eq : (rayPrincipalResidue M : ℂ) * (X : ℂ) =
      ∑ _r ∈ cubicUnitResidues M, ((((gamma0 / (M : ℝ) ^ 3) * X : ℝ) : ℂ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 1
    unfold rayPrincipalResidue
    ring
  rw [hsum_eq, hmain_eq, ← Finset.sum_sub_distrib]
  have hR_pos : 0 < X ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
  have hR3 : (X ^ ((1 : ℝ) / 3)) ^ 3 = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ X)]; norm_num
  have hint : ∫ p in omegaSet (X ^ ((1 : ℝ) / 3)), omegaGrossen 0 0 p =
      ((Real.sqrt 27 * gamma0 * X : ℝ) : ℂ) := by
    have hfun : (fun p : ℝ × ℂ => omegaGrossen 0 0 p) = fun _ => (1 : ℂ) := by
      ext p; unfold omegaGrossen; simp
    have hlog_pos : 0 < Real.log eps0 := Real.log_pos eps0_gt_one
    have hvol_eq : Real.pi * Real.log eps0 * X = Real.sqrt 27 * gamma0 * X := by
      unfold gamma0; field_simp [hs27.ne']
    rw [hfun, MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def,
      volume_omegaSet hR_pos,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg Real.pi_pos.le hlog_pos.le) (pow_pos hR_pos 3).le),
      hR3, hvol_eq, Complex.real_smul, mul_one]
  have hterm : ∀ r ∈ cubicUnitResidues M,
      ‖((((fundDomainFinset X).filter (fun z => cubicCongr M z r)).card : ℝ) : ℂ) -
        (((gamma0 / (M : ℝ) ^ 3) * X : ℝ) : ℂ)‖ ≤
      C_cg * (M : ℝ) ^ 3 * X ^ ((2 : ℝ) / 3) := by
    intro r _
    have hspec := sum_omegaGrossen_congr_sub_integral_explicit M hM r 0 0 X hX
    have h1 : ∀ z : CubicInt, omegaGrossen 0 0 (embedMap (toRC z)) = 1 := fun _ => by
      unfold omegaGrossen; simp
    simp_rw [h1] at hspec
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hint] at hspec
    have hmain : (((Real.sqrt 27 * (M : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
        ((Real.sqrt 27 * gamma0 * X : ℝ) : ℂ) = (((gamma0 / (M : ℝ) ^ 3) * X : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      field_simp [hs27.ne', (pow_pos hMpos 3).ne']
    rw [hmain, ← Complex.ofReal_natCast] at hspec
    exact hspec.trans (mul_le_mul_of_nonneg_right hcg0 (Real.rpow_nonneg (by linarith) _))
  have hcard : ((cubicUnitResidues M).card : ℝ) ≤ (M : ℝ) ^ 3 := by
    exact_mod_cast card_cubicUnitResidues_le M
  calc ‖∑ r ∈ cubicUnitResidues M,
          (((((fundDomainFinset X).filter (fun z => cubicCongr M z r)).card : ℝ) : ℂ) -
            (((gamma0 / (M : ℝ) ^ 3) * X : ℝ) : ℂ))‖
      ≤ ∑ r ∈ cubicUnitResidues M,
          ‖((((fundDomainFinset X).filter (fun z => cubicCongr M z r)).card : ℝ) : ℂ) -
            (((gamma0 / (M : ℝ) ^ 3) * X : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ cubicUnitResidues M, C_cg * (M : ℝ) ^ 3 * X ^ ((2 : ℝ) / 3) :=
        Finset.sum_le_sum hterm
    _ = ((cubicUnitResidues M).card : ℝ) * (C_cg * (M : ℝ) ^ 3 * X ^ ((2 : ℝ) / 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) ^ 3 * (C_cg * (M : ℝ) ^ 3 * X ^ ((2 : ℝ) / 3)) := by
        gcongr
    _ = C_cg * (M : ℝ) ^ 6 * X ^ ((2 : ℝ) / 3) := by ring

theorem norm_rayGrossenchar_sum_sub_main_polyM :
    ∃ C_sum > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (j k : ℤ) (X : ℝ), 1 ≤ X →
      ‖(∑ z ∈ fundDomainFinset X, rayGrossenchar χ j k z) -
        (if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then (0 : ℂ) else (rayPrincipalResidue M : ℂ)) * (X : ℂ)‖ ≤
      C_sum * (M : ℝ) ^ 6 * (1 + (|j| : ℝ) + (|k| : ℝ)) * X ^ ((2 : ℝ) / 3) := by
  obtain ⟨C_cg, hCcg_pos, hCcg⟩ := omegaGrossenCongrConst_le_polyM
  obtain ⟨C_tr, hCtr_pos, hCtr⟩ := sum_rayGrossenchar_trivial_main_polyM
  refine ⟨max C_cg C_tr, lt_of_lt_of_le hCcg_pos (le_max_left _ _), fun {M} hM χ j k X hX => ?_⟩
  have hXpow_nn : 0 ≤ X ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
  by_cases hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0)
  · simp only [hnt, ↓reduceIte, zero_mul, sub_zero]
    have hb := sum_rayGrossenchar_bound_explicit hM χ j k hnt X hX
    have hcard : ((cubicUnitResidues M).card : ℝ) ≤ (M : ℝ) ^ 3 := by
      exact_mod_cast card_cubicUnitResidues_le M
    have hcg := hCcg hM χ j k
    have hle : C_cg ≤ max C_cg C_tr := le_max_left _ _
    have h1jk_nn : 0 ≤ 1 + (|j| : ℝ) + (|k| : ℝ) := by positivity
    calc ‖∑ z ∈ fundDomainFinset X, rayGrossenchar χ j k z‖
        ≤ ((cubicUnitResidues M).card : ℝ) * omegaGrossenCongrConst M ((j : ℝ) + thetaOf χ) k *
            X ^ ((2 : ℝ) / 3) := hb
      _ ≤ (M : ℝ) ^ 3 * (C_cg * (M : ℝ) ^ 3 * (1 + (|j| : ℝ) + (|k| : ℝ))) *
            X ^ ((2 : ℝ) / 3) := by
          gcongr
          exact (omegaGrossenCongrConst_pos M ((j : ℝ) + thetaOf χ) k).le
      _ = C_cg * (M : ℝ) ^ 6 * (1 + (|j| : ℝ) + (|k| : ℝ)) * X ^ ((2 : ℝ) / 3) := by ring
      _ ≤ max C_cg C_tr * (M : ℝ) ^ 6 * (1 + (|j| : ℝ) + (|k| : ℝ)) * X ^ ((2 : ℝ) / 3) := by
          gcongr
  · simp only [hnt, ↓reduceIte]
    push Not at hnt
    rcases hnt with ⟨htriv, hjk⟩
    have hj0 : j = 0 := congrArg Prod.fst hjk
    have hk0 : k = 0 := congrArg Prod.snd hjk
    subst hj0; subst hk0
    have hrew : ∑ z ∈ fundDomainFinset X, rayGrossenchar χ 0 0 z =
        ∑ z ∈ fundDomainFinset X, rayGrossenchar (RayChar.trivial M) 0 0 z :=
      Finset.sum_congr rfl fun z _ =>
        rayGrossenchar_eq_trivial_of_not_isNontrivial hM htriv 0 0 z
    rw [hrew]
    simp only [abs_zero, Int.cast_zero, add_zero, mul_one]
    have h0 := hCtr hM X hX
    have hle : C_tr ≤ max C_cg C_tr := le_max_right _ _
    calc ‖(∑ z ∈ fundDomainFinset X, rayGrossenchar (RayChar.trivial M) 0 0 z) -
            (rayPrincipalResidue M : ℂ) * (X : ℂ)‖
        ≤ C_tr * (M : ℝ) ^ 6 * X ^ ((2 : ℝ) / 3) := h0
      _ ≤ max C_cg C_tr * (M : ℝ) ^ 6 * X ^ ((2 : ℝ) / 3) := by gcongr

theorem norm_rayHeckeLRemainder_polyM :
    ∃ C_rem > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (j k : ℤ) (s : ℂ),
      (3 : ℝ) / 4 ≤ s.re →
      ‖rayHeckeLRemainder χ j k s‖ ≤
        C_rem * (M : ℝ) ^ 6 * (1 + (|j| : ℝ) + (|k| : ℝ)) * (1 + ‖s‖) := by
  obtain ⟨C_sum, hCsum_pos, hCsum⟩ := norm_rayGrossenchar_sum_sub_main_polyM
  have hsum_conv : Summable (fun n : ℕ => ((n : ℝ) ^ (-(13 : ℝ) / 12))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  set S13 : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(13 : ℝ) / 12)
  have hS13_nn : 0 ≤ S13 := tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  refine ⟨C_sum * (S13 + 1), by positivity, fun {M} hM χ j k s hs => ?_⟩
  have hs_pos : 0 < s.re := by linarith
  let c : ℂ := if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then 0 else (rayPrincipalResidue M : ℂ)
  have hterm : ∀ n : ℕ,
      ‖if n = 0 then (0 : ℂ) else
        ((∑ z ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ j k z) - c * (n : ℂ)) *
          ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖ ≤
        (C_sum * (M : ℝ) ^ 6 * (1 + (|j| : ℝ) + (|k| : ℝ)) * ‖s‖) *
          (n : ℝ) ^ (-(13 : ℝ) / 12) := by
    intro n
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte, norm_zero]
      positivity
    · simp only [hn0, ↓reduceIte, norm_mul]
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h1 := hCsum hM χ j k (n : ℝ) hn_ge1
      simp only [Complex.ofReal_natCast] at h1
      have h2 := norm_nat_cpow_neg_sub_succ_le hn1 hs_pos
      have hexp : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-s.re - 1) ≤
          (n : ℝ) ^ (-(13 : ℝ) / 12) := by
        rw [← Real.rpow_add hn_pos]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      calc ‖(∑ z ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ j k z) - c * (n : ℂ)‖ *
            ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖
          ≤ (C_sum * (M : ℝ) ^ 6 * (1 + (|j| : ℝ) + (|k| : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / 3)) *
              (‖s‖ * (n : ℝ) ^ (-s.re - 1)) := by gcongr
        _ = (C_sum * (M : ℝ) ^ 6 * (1 + (|j| : ℝ) + (|k| : ℝ)) * ‖s‖) *
              ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-s.re - 1)) := by ring
        _ ≤ (C_sum * (M : ℝ) ^ 6 * (1 + (|j| : ℝ) + (|k| : ℝ)) * ‖s‖) *
              (n : ℝ) ^ (-(13 : ℝ) / 12) := by gcongr
  have hnorm_sum : Summable (fun n : ℕ =>
      ‖if n = 0 then (0 : ℂ) else
        ((∑ z ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ j k z) - c * (n : ℂ)) *
          ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hsum_conv.mul_left _)
  calc ‖rayHeckeLRemainder χ j k s‖
      ≤ ∑' n : ℕ, ‖if n = 0 then (0 : ℂ) else
          ((∑ z ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ j k z) - c * (n : ℂ)) *
            ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (C_sum * (M : ℝ) ^ 6 * (1 + (|j| : ℝ) + (|k| : ℝ)) * ‖s‖) *
          (n : ℝ) ^ (-(13 : ℝ) / 12) :=
          Summable.tsum_le_tsum hterm hnorm_sum (hsum_conv.mul_left _)
    _ = C_sum * (M : ℝ) ^ 6 * (1 + (|j| : ℝ) + (|k| : ℝ)) * ‖s‖ * S13 := by
          rw [tsum_mul_left]
    _ ≤ C_sum * (S13 + 1) * (M : ℝ) ^ 6 * (1 + (|j| : ℝ) + (|k| : ℝ)) * (1 + ‖s‖) := by
          have hA_nn : 0 ≤ C_sum * (M : ℝ) ^ 6 * (1 + (|j| : ℝ) + (|k| : ℝ)) := by positivity
          have hs_nn : 0 ≤ ‖s‖ := norm_nonneg s
          nlinarith

/-- **M-Uniform Polynomial Upper Bound on `rayHeckeLExt`** on `{3/4 <= Re(s) <= 2}`. -/
theorem norm_rayHeckeLExt_polyM :
    ∃ C_ext > 0,
      (∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (j k : ℤ) (s : ℂ),
        (χ.isNontrivial ∨ (j, k) ≠ (0, 0)) → (3 : ℝ) / 4 ≤ s.re → s.re ≤ 2 →
        ‖rayHeckeLExt χ j k s‖ ≤
          C_ext * (M : ℝ) ^ 6 * (1 + (|j| : ℝ) + (|k| : ℝ)) * (1 + ‖s‖)) ∧
      (∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (s : ℂ),
        ¬ χ.isNontrivial → (3 : ℝ) / 4 ≤ s.re → s.re ≤ 2 →
        ‖(s - 1) * rayHeckeLExt χ 0 0 s‖ ≤
          C_ext * (M : ℝ) ^ 6 * (1 + ‖s‖) ^ 2) := by
  obtain ⟨C_rem, hCrem_pos, hCrem⟩ := norm_rayHeckeLRemainder_polyM
  obtain ⟨Cz, hCz_pos, hCz⟩ := norm_sub_one_mul_riemannZeta_le
  set C_ext : ℝ := C_rem + gamma0 * Cz + 1
  have hCext_pos : 0 < C_ext := by
    have := gamma0_pos; unfold C_ext; positivity
  refine ⟨C_ext, hCext_pos, ?_, ?_⟩
  · intro M hM χ j k s hnt hs_lo _
    unfold rayHeckeLExt
    simp only [hnt, ↓reduceIte, zero_add]
    have hle : C_rem ≤ C_ext := by unfold C_ext; have := gamma0_pos; nlinarith
    exact (hCrem hM χ j k s hs_lo).trans (by
      have : 0 ≤ (M : ℝ) ^ 6 * (1 + (|j| : ℝ) + (|k| : ℝ)) * (1 + ‖s‖) := by positivity
      nlinarith)
  · intro M hM χ s htriv hs_lo hs_hi
    have hnot : ¬ (χ.isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by simp [htriv]
    unfold rayHeckeLExt
    simp only [hnot, ↓reduceIte, mul_add]
    have hres_pos : 0 < rayPrincipalResidue M := rayPrincipalResidue_pos hM
    have hres_le : rayPrincipalResidue M ≤ gamma0 := rayPrincipalResidue_le_gamma0 hM
    have hM6_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hM)
    have h1 : ‖(s - 1) * ((rayPrincipalResidue M : ℂ) * riemannZeta s)‖ ≤
        gamma0 * Cz * (M : ℝ) ^ 6 * (1 + ‖s‖) ^ 2 := by
      have hrew : (s - 1) * ((rayPrincipalResidue M : ℂ) * riemannZeta s) =
          (rayPrincipalResidue M : ℂ) * ((s - 1) * riemannZeta s) := by ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg hres_pos.le]
      have hCz_s := hCz s hs_lo hs_hi
      have hsq : 0 ≤ (1 + ‖s‖) ^ 2 := sq_nonneg _
      have hg_nn : 0 ≤ gamma0 := gamma0_pos.le
      have hM6_mul : gamma0 * Cz ≤ gamma0 * Cz * (M : ℝ) ^ 6 :=
        le_mul_of_one_le_right (by positivity) hM6_ge1
      calc rayPrincipalResidue M * ‖(s - 1) * riemannZeta s‖
          ≤ gamma0 * (Cz * (1 + ‖s‖) ^ 2) := by gcongr
        _ = (gamma0 * Cz) * (1 + ‖s‖) ^ 2 := by ring
        _ ≤ (gamma0 * Cz * (M : ℝ) ^ 6) * (1 + ‖s‖) ^ 2 :=
            mul_le_mul_of_nonneg_right hM6_mul hsq
        _ = gamma0 * Cz * (M : ℝ) ^ 6 * (1 + ‖s‖) ^ 2 := by ring
    have h2 : ‖(s - 1) * rayHeckeLRemainder χ 0 0 s‖ ≤
        C_rem * (M : ℝ) ^ 6 * (1 + ‖s‖) ^ 2 := by
      rw [norm_mul]
      have hs1 : ‖s - 1‖ ≤ 1 + ‖s‖ := by
        calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le s 1
          _ = 1 + ‖s‖ := by rw [norm_one, add_comm]
      have hr := hCrem hM χ 0 0 s hs_lo
      simp only [abs_zero, Int.cast_zero, add_zero, mul_one] at hr
      nlinarith [norm_nonneg (s - 1), norm_nonneg (rayHeckeLRemainder χ 0 0 s)]
    calc ‖(s - 1) * ((rayPrincipalResidue M : ℂ) * riemannZeta s) +
            (s - 1) * rayHeckeLRemainder χ 0 0 s‖
        ≤ ‖(s - 1) * ((rayPrincipalResidue M : ℂ) * riemannZeta s)‖ +
          ‖(s - 1) * rayHeckeLRemainder χ 0 0 s‖ := norm_add_le _ _
      _ ≤ (gamma0 * Cz + C_rem) * (M : ℝ) ^ 6 * (1 + ‖s‖) ^ 2 := by linarith
      _ ≤ C_ext * (M : ℝ) ^ 6 * (1 + ‖s‖) ^ 2 := by
          have : 0 ≤ (M : ℝ) ^ 6 * (1 + ‖s‖) ^ 2 := by positivity
          have : gamma0 * Cz + C_rem ≤ C_ext := by unfold C_ext; linarith
          nlinarith

/-! ## Section 4: `O(log(2M))` Bound on `L(s, χ)` and `O((log(2M))^2)` on `L'(s, χ)` Near `s = 1` -/

private lemma sum_inv_Icc_le_log (U : ℕ) (hU : 1 ≤ U) :
    ∑ n ∈ Finset.Icc 1 U, ((n : ℝ)⁻¹) ≤ Real.log (U : ℝ) + 1 := by
  induction U with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hih := ih hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ) := by
        have h1 : 1 - ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = (((k + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp [hk1_pos.ne']; ring
        have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
        linarith
      linarith

private lemma tsum_nat_rpow_tail_le (U : ℕ) (hU : 2 ≤ U) :
    ∑' n : ℕ, (if U ≤ n then (n : ℝ) ^ (-(29 : ℝ) / 24) else 0) ≤
      10 * (U : ℝ) ^ (-(5 : ℝ) / 24) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-(29 : ℝ) / 24)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hsum_ite : Summable (fun n : ℕ => if U ≤ n then (n : ℝ) ^ (-(29 : ℝ) / 24) else 0) :=
    Summable.of_nonneg_of_le
      (fun n => by split_ifs <;> [exact Real.rpow_nonneg (Nat.cast_nonneg n) _; exact le_rfl])
      (fun n => by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (Nat.cast_nonneg n) _])
      hsum
  have hterm_le : ∀ n : ℕ, U ≤ n →
      (n : ℝ) ^ (-(29 : ℝ) / 24) ≤
        ((24 : ℝ) / 5) * (((n - 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 24) - (n : ℝ) ^ (-(5 : ℝ) / 24)) := by
    intro n hn
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast (show 0 < n - 1 by omega)
    have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by
      have : n - 1 < n := by omega
      exact_mod_cast this
    have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      linarith
    have hdiff : ∀ x ∈ Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ),
        HasDerivAt (fun t : ℝ => t ^ (-(5 : ℝ) / 24))
          ((-(5 : ℝ) / 24) * x ^ (-(29 : ℝ) / 24)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hn1_pos hx.1
      have h := Real.hasDerivAt_rpow_const (p := (-(5 : ℝ) / 24)) (Or.inl hx_pos.ne')
      convert h using 1
      ring_nf
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
      (fun t : ℝ => t ^ (-(5 : ℝ) / 24))
      (fun x => (-(5 : ℝ) / 24) * x ^ (-(29 : ℝ) / 24))
      hlt
      (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt)
      (fun x hx => hdiff x (Set.Ioo_subset_Icc_self hx))
    rw [hsub1, div_one] at hc_eq
    have hc_pos : 0 < c := lt_trans hn1_pos hc_mem.1
    have hc_le : (n : ℝ) ^ (-(29 : ℝ) / 24) ≤ c ^ (-(29 : ℝ) / 24) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (by norm_num)
    linarith
  have hpart : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (if U ≤ n then (n : ℝ) ^ (-(29 : ℝ) / 24) else 0) ≤
        ((24 : ℝ) / 5) * (((U - 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 24)) := by
    intro N
    have hle_sum : ∑ n ∈ Finset.range N, (if U ≤ n then (n : ℝ) ^ (-(29 : ℝ) / 24) else 0) ≤
        ∑ n ∈ (Finset.range N).filter (fun n => U ≤ n),
          ((24 : ℝ) / 5) * (((n - 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 24) - (n : ℝ) ^ (-(5 : ℝ) / 24)) := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum fun n hn => hterm_le n (Finset.mem_filter.mp hn).2
    refine hle_sum.trans ?_
    by_cases hUN : U < N
    · have hfilt : (Finset.range N).filter (fun n => U ≤ n) = Finset.Ico U N := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt, ← Finset.mul_sum]
      have htel : ∑ n ∈ Finset.Ico U N,
          (((n - 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 24) - (n : ℝ) ^ (-(5 : ℝ) / 24)) =
          ((U - 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 24) - ((N - 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 24) := by
        have hbij : ∑ n ∈ Finset.Ico U N,
            (((n - 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 24) - (n : ℝ) ^ (-(5 : ℝ) / 24)) =
            ∑ k ∈ Finset.Ico (U - 1) (N - 1),
              ((k : ℝ) ^ (-(5 : ℝ) / 24) - ((k + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 24)) := by
          refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
          · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
          · intro k hk; simp only [Finset.mem_Ico] at hk
            refine ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro n hn; simp only [Finset.mem_Ico] at hn
            have : n - 1 + 1 = n := by omega
            rw [this]
        have hneg : ∑ k ∈ Finset.Ico (U - 1) (N - 1),
            ((k : ℝ) ^ (-(5 : ℝ) / 24) - ((k + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 24)) =
            -(∑ k ∈ Finset.Ico (U - 1) (N - 1),
              (((k + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 24) - (k : ℝ) ^ (-(5 : ℝ) / 24))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hbij, hneg, Finset.sum_Ico_sub (fun k : ℕ => (k : ℝ) ^ (-(5 : ℝ) / 24)) (by omega)]
        ring
      rw [htel]
      have hnn : 0 ≤ ((N - 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 24) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      linarith
    · have hemp : (Finset.range N).filter (fun n => U ≤ n) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty]
      positivity
  have htsum_le : ∑' n : ℕ, (if U ≤ n then (n : ℝ) ^ (-(29 : ℝ) / 24) else 0) ≤
      ((24 : ℝ) / 5) * (((U - 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 24)) :=
    hsum_ite.tsum_le_of_sum_range_le hpart
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hUm1_ge : (U : ℝ) / 2 ≤ ((U - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ U)]; simp
    have : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
    linarith
  have hpow_le : ((U - 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 24) ≤ 2 * (U : ℝ) ^ (-(5 : ℝ) / 24) := by
    have h1 : ((U - 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 24) ≤ ((U : ℝ) / 2) ^ (-(5 : ℝ) / 24) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hUm1_ge (by norm_num)
    have h2 : ((U : ℝ) / 2) ^ (-(5 : ℝ) / 24) =
        (2 : ℝ) ^ ((5 : ℝ) / 24) * (U : ℝ) ^ (-(5 : ℝ) / 24) := by
      rw [Real.div_rpow hU_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf
    have h2pow : (2 : ℝ) ^ ((5 : ℝ) / 24) ≤ 2 := by
      calc (2 : ℝ) ^ ((5 : ℝ) / 24) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hUpow_nn : 0 ≤ (U : ℝ) ^ (-(5 : ℝ) / 24) := Real.rpow_nonneg hU_pos.le _
    calc ((U - 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 24)
        ≤ (2 : ℝ) ^ ((5 : ℝ) / 24) * (U : ℝ) ^ (-(5 : ℝ) / 24) := by linarith
      _ ≤ 2 * (U : ℝ) ^ (-(5 : ℝ) / 24) := mul_le_mul_of_nonneg_right h2pow hUpow_nn
  have hUpow_nn : 0 ≤ (U : ℝ) ^ (-(5 : ℝ) / 24) := Real.rpow_nonneg hU_pos.le _
  linarith

/-- For nontrivial `χ : RayChar M` (`j = k = 0`), `‖rayHeckeLExt χ 0 0 z‖ ≤ C * log (2 * M)`
    whenever `1 - 1 / (30 * log (2 * M)) ≤ z.re` and `‖z‖ ≤ 3`. -/
theorem norm_rayHeckeLExt_near_one_le_log :
    ∃ C_L > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (z : ℂ),
      χ.isNontrivial →
      1 - 1 / (30 * Real.log (2 * (M : ℝ))) ≤ z.re →
      ‖z‖ ≤ 3 →
      ‖rayHeckeLExt χ 0 0 z‖ ≤ C_L * Real.log (2 * (M : ℝ)) := by
  obtain ⟨C_fd, hCfd_pos, hCfd⟩ := card_fundDomainFinset_le_linear
  obtain ⟨C_sum, hCsum_pos, hCsum⟩ := norm_rayGrossenchar_sum_sub_main_polyM
  set C_L : ℝ := 300 * C_fd + 60 * C_sum + 1
  refine ⟨C_L, by positivity, fun {M} hM χ z hnt hz_re hz_norm => ?_⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h2M_ge2 : (2 : ℝ) ≤ 2 * (M : ℝ) := by linarith
  have hlog2M_pos : 0 < Real.log (2 * (M : ℝ)) := Real.log_pos (by linarith)
  have hlog2M_ge : (1 : ℝ) / 2 ≤ Real.log (2 * (M : ℝ)) := by
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    exact hlog2.trans (Real.log_le_log (by norm_num) h2M_ge2)
  have hz_re_ge78 : (7 : ℝ) / 8 ≤ z.re := by
    have h1 : 1 / (30 * Real.log (2 * (M : ℝ))) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hz_re_pos : 0 < z.re := by linarith
  -- Unfold `rayHeckeLExt` to `rayHeckeLRemainder` for nontrivial `χ`.
  have hext : rayHeckeLExt χ 0 0 z = rayHeckeLRemainder χ 0 0 z := by
    unfold rayHeckeLExt
    simp only [Or.inl hnt, ↓reduceIte, zero_add]
  rw [hext]
  unfold rayHeckeLRemainder
  simp only [Or.inl hnt, ↓reduceIte, zero_mul, sub_zero]
  obtain ⟨U, hU_eq⟩ : ∃ U : ℕ, U = (2 * M) ^ 30 := ⟨(2 * M) ^ 30, rfl⟩
  have hU_ge2 : 2 ≤ U := by
    rw [hU_eq]
    have h2M : 2 ≤ 2 * M := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      _ ≤ (2 * M) ^ 30 := Nat.pow_le_pow_left h2M 30
  have hU_cast : (U : ℝ) = (2 * (M : ℝ)) ^ 30 := by
    rw [hU_eq]; push_cast; ring
  have hlogU : Real.log (U : ℝ) = 30 * Real.log (2 * (M : ℝ)) := by
    rw [hU_cast, Real.log_pow]; ring
  let f : ℕ → ℂ := fun n =>
    if n = 0 then 0 else
      (∑ w ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ 0 0 w) *
        ((n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z))
  -- Tail bound for `n >= U`:
  have htail_pt : ∀ n : ℕ, U ≤ n →
      ‖f n‖ ≤ (C_sum * (M : ℝ) ^ 6 * 3) * (n : ℝ) ^ (-(29 : ℝ) / 24) := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    dsimp only [f]
    simp only [hn0, ↓reduceIte, norm_mul]
    have hS := hCsum hM χ 0 0 (n : ℝ) hn_ge1
    simp only [Or.inl hnt, ↓reduceIte, zero_mul, sub_zero, abs_zero, Int.cast_zero, add_zero,
      mul_one] at hS
    have hd := norm_nat_cpow_neg_sub_succ_le hn1 hz_re_pos
    have hexp : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-z.re - 1) ≤
        (n : ℝ) ^ (-(29 : ℝ) / 24) := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    calc ‖∑ w ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ 0 0 w‖ *
          ‖(n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z)‖
        ≤ (C_sum * (M : ℝ) ^ 6 * (n : ℝ) ^ ((2 : ℝ) / 3)) * (‖z‖ * (n : ℝ) ^ (-z.re - 1)) := by
          gcongr
      _ ≤ (C_sum * (M : ℝ) ^ 6 * (n : ℝ) ^ ((2 : ℝ) / 3)) * (3 * (n : ℝ) ^ (-z.re - 1)) := by
          gcongr
      _ = (C_sum * (M : ℝ) ^ 6 * 3) * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-z.re - 1)) := by
          ring
      _ ≤ (C_sum * (M : ℝ) ^ 6 * 3) * (n : ℝ) ^ (-(29 : ℝ) / 24) := by gcongr
  have hsum_rpow : Summable (fun n : ℕ => (n : ℝ) ^ (-(29 : ℝ) / 24)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hf_norm_sum : Summable (fun n : ℕ => ‖f n‖) := by
    rw [← summable_nat_add_iff U]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => htail_pt (n + U) (by omega)) ?_
    exact ((summable_nat_add_iff U).mpr hsum_rpow).mul_left _
  have hf_sum : Summable f := hf_norm_sum.of_norm
  -- Split `∑' n, f n` into `∑ n ∈ range U, f n` and `∑' n, f (n + U)`:
  have hsplit : ∑' n : ℕ, f n = (∑ n ∈ Finset.range U, f n) + ∑' n : ℕ, f (n + U) :=
    (hf_sum.sum_add_tsum_nat_add U).symm
  change ‖∑' n : ℕ, f n‖ ≤ C_L * Real.log (2 * (M : ℝ))
  rw [hsplit]
  -- Bound head `‖∑ n ∈ range U, f n‖`:
  have hhead_le : ‖∑ n ∈ Finset.range U, f n‖ ≤ 300 * C_fd * Real.log (2 * (M : ℝ)) := by
    have hpt_head : ∀ n ∈ Finset.range U,
        ‖f n‖ ≤ if n = 0 then 0 else (9 * C_fd) * ((n : ℝ)⁻¹) := by
      intro n hn
      by_cases hn0 : n = 0
      · simp [f, hn0]
      · simp only [f, hn0, ↓reduceIte, norm_mul]
        have hn1 : 1 ≤ n := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hn_leU : (n : ℝ) ≤ (U : ℝ) := by exact_mod_cast (Finset.mem_range.mp hn).le
        have hS_le : ‖∑ w ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ 0 0 w‖ ≤
            C_fd * (n : ℝ) := by
          calc ‖∑ w ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ 0 0 w‖
              ≤ ∑ w ∈ fundDomainFinset (n : ℝ), ‖rayGrossenchar χ 0 0 w‖ := norm_sum_le _ _
            _ ≤ ∑ _w ∈ fundDomainFinset (n : ℝ), (1 : ℝ) :=
                Finset.sum_le_sum fun w _ => norm_rayGrossenchar_le_one χ 0 0 w
            _ = ((fundDomainFinset (n : ℝ)).card : ℝ) := by simp
            _ ≤ C_fd * (n : ℝ) := hCfd (n : ℝ) hn_ge1
        have hd := norm_nat_cpow_neg_sub_succ_le hn1 hz_re_pos
        have hpow_le3 : (n : ℝ) ^ (1 - z.re) ≤ 3 := by
          by_cases h1z : 1 ≤ z.re
          · calc (n : ℝ) ^ (1 - z.re) ≤ (n : ℝ) ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
              _ = 1 := Real.rpow_zero _
              _ ≤ 3 := by norm_num
          · have h1mz_nn : 0 ≤ 1 - z.re := by linarith
            have h1mz_le : 1 - z.re ≤ 1 / Real.log (U : ℝ) := by rw [hlogU]; linarith
            have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
            have hlogU_pos : 0 < Real.log (U : ℝ) := by rw [hlogU]; positivity
            calc (n : ℝ) ^ (1 - z.re) ≤ (U : ℝ) ^ (1 - z.re) :=
                  Real.rpow_le_rpow hn_pos.le hn_leU h1mz_nn
              _ = Real.exp ((1 - z.re) * Real.log (U : ℝ)) := by
                  rw [Real.rpow_def_of_pos hU_pos, mul_comm]
              _ ≤ Real.exp 1 := by
                  apply Real.exp_le_exp.mpr
                  exact (mul_le_mul_of_nonneg_right h1mz_le hlogU_pos.le).trans
                    (by rw [one_div_mul_cancel hlogU_pos.ne'])
              _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have hpow_eq : (n : ℝ) * (n : ℝ) ^ (-z.re - 1) = (n : ℝ) ^ (1 - z.re) * (n : ℝ)⁻¹ := by
          calc (n : ℝ) * (n : ℝ) ^ (-z.re - 1)
              = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-z.re - 1) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ ((1 : ℝ) + (-z.re - 1)) := (Real.rpow_add hn_pos _ _).symm
            _ = (n : ℝ) ^ ((1 - z.re) + (-1 : ℝ)) := by congr 1; ring
            _ = (n : ℝ) ^ (1 - z.re) * (n : ℝ) ^ (-1 : ℝ) := Real.rpow_add hn_pos _ _
            _ = (n : ℝ) ^ (1 - z.re) * (n : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
        calc ‖∑ w ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ 0 0 w‖ *
              ‖(n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z)‖
            ≤ (C_fd * (n : ℝ)) * (‖z‖ * (n : ℝ) ^ (-z.re - 1)) := by gcongr
          _ ≤ (C_fd * (n : ℝ)) * (3 * (n : ℝ) ^ (-z.re - 1)) := by gcongr
          _ = 3 * C_fd * ((n : ℝ) * (n : ℝ) ^ (-z.re - 1)) := by ring
          _ = 3 * C_fd * ((n : ℝ) ^ (1 - z.re) * (n : ℝ)⁻¹) := by rw [hpow_eq]
          _ ≤ 3 * C_fd * (3 * (n : ℝ)⁻¹) := by gcongr
          _ = 9 * C_fd * (n : ℝ)⁻¹ := by ring
    have hsum_sub : ∑ n ∈ Finset.range U, (if n = 0 then (0 : ℝ) else (9 * C_fd) * ((n : ℝ)⁻¹)) ≤
        (9 * C_fd) * ∑ n ∈ Finset.Icc 1 U, ((n : ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      have hsub : (Finset.range U).filter (fun n => n ≠ 0) ⊆ Finset.Icc 1 U := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hn ⊢
        omega
      have hrew : ∑ n ∈ Finset.range U, (if n = 0 then (0 : ℝ) else (9 * C_fd) * ((n : ℝ)⁻¹)) =
          ∑ n ∈ (Finset.range U).filter (fun n => n ≠ 0), (9 * C_fd) * ((n : ℝ)⁻¹) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => by by_cases h : n = 0 <;> simp [h]
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    calc ‖∑ n ∈ Finset.range U, f n‖
        ≤ ∑ n ∈ Finset.range U, ‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range U, (if n = 0 then (0 : ℝ) else (9 * C_fd) * ((n : ℝ)⁻¹)) :=
          Finset.sum_le_sum hpt_head
      _ ≤ (9 * C_fd) * ∑ n ∈ Finset.Icc 1 U, ((n : ℝ)⁻¹) := hsum_sub
      _ ≤ (9 * C_fd) * (Real.log (U : ℝ) + 1) := by
          gcongr
          exact sum_inv_Icc_le_log U (by omega)
      _ = (9 * C_fd) * (30 * Real.log (2 * (M : ℝ)) + 1) := by rw [hlogU]
      _ ≤ 300 * C_fd * Real.log (2 * (M : ℝ)) := by nlinarith
  -- Bound tail `‖∑' n, f (n + U)‖`:
  have htail_le : ‖∑' n : ℕ, f (n + U)‖ ≤ 60 * C_sum * Real.log (2 * (M : ℝ)) := by
    have hsum_shift : Summable (fun n : ℕ => ‖f (n + U)‖) := (summable_nat_add_iff U).mpr hf_norm_sum
    have hsum_ite : Summable (fun n : ℕ => if U ≤ n then (n : ℝ) ^ (-(29 : ℝ) / 24) else 0) :=
      Summable.of_nonneg_of_le
        (fun n => by split_ifs <;> [exact Real.rpow_nonneg (Nat.cast_nonneg n) _; exact le_rfl])
        (fun n => by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (Nat.cast_nonneg n) _])
        hsum_rpow
    have hshift_eq : ∑' n : ℕ, ((n + U : ℕ) : ℝ) ^ (-(29 : ℝ) / 24) =
        ∑' n : ℕ, (if U ≤ n then (n : ℝ) ^ (-(29 : ℝ) / 24) else 0) := by
      have h1 := hsum_ite.sum_add_tsum_nat_add U
      have hzero : ∑ n ∈ Finset.range U, (if U ≤ n then (n : ℝ) ^ (-(29 : ℝ) / 24) else 0) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnot : ¬ (U ≤ n) := by have := Finset.mem_range.mp hn; omega
        simp [hnot]
      rw [hzero, zero_add] at h1
      rw [← h1]
      refine tsum_congr fun n => ?_
      have hle : U ≤ n + U := by omega
      simp [hle]
    have hM6U : (M : ℝ) ^ 6 * (U : ℝ) ^ (-(5 : ℝ) / 24) ≤ 1 := by
      have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by linarith
      have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
      rw [hU_cast, ← Real.rpow_natCast (2 * (M : ℝ)) 30, ← Real.rpow_mul h2M_pos.le]
      have hexp : (30 : ℕ) * (-(5 : ℝ) / 24) = -(25 : ℝ) / 4 := by norm_num
      rw [hexp]
      have hle1 : (2 * (M : ℝ)) ^ (-(25 : ℝ) / 4) ≤ (M : ℝ) ^ (-(25 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_nonpos hM_pos (by linarith) (by norm_num)
      have hle2 : (M : ℝ) ^ (-(25 : ℝ) / 4) ≤ (M : ℝ) ^ (-6 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      have hM6 : (M : ℝ) ^ 6 * (M : ℝ) ^ (-6 : ℝ) = 1 := by
        rw [← Real.rpow_natCast (M : ℝ) 6, ← Real.rpow_add hM_pos]
        norm_num
      have hM6_nn : 0 ≤ (M : ℝ) ^ 6 := by positivity
      calc (M : ℝ) ^ 6 * (2 * (M : ℝ)) ^ (-(25 : ℝ) / 4)
          ≤ (M : ℝ) ^ 6 * (M : ℝ) ^ (-6 : ℝ) :=
            mul_le_mul_of_nonneg_left (hle1.trans hle2) hM6_nn
        _ = 1 := hM6
    calc ‖∑' n : ℕ, f (n + U)‖
        ≤ ∑' n : ℕ, ‖f (n + U)‖ := norm_tsum_le_tsum_norm hsum_shift
      _ ≤ ∑' n : ℕ, (C_sum * (M : ℝ) ^ 6 * 3) * ((n + U : ℕ) : ℝ) ^ (-(29 : ℝ) / 24) :=
          Summable.tsum_le_tsum (fun n => htail_pt (n + U) (by omega)) hsum_shift
            (((summable_nat_add_iff U).mpr hsum_rpow).mul_left _)
      _ = (C_sum * (M : ℝ) ^ 6 * 3) * ∑' n : ℕ, ((n + U : ℕ) : ℝ) ^ (-(29 : ℝ) / 24) := by
          rw [tsum_mul_left]
      _ = (C_sum * (M : ℝ) ^ 6 * 3) *
            ∑' n : ℕ, (if U ≤ n then (n : ℝ) ^ (-(29 : ℝ) / 24) else 0) := by rw [hshift_eq]
      _ ≤ (C_sum * (M : ℝ) ^ 6 * 3) * (10 * (U : ℝ) ^ (-(5 : ℝ) / 24)) := by
          gcongr
          exact tsum_nat_rpow_tail_le U hU_ge2
      _ = 30 * C_sum * ((M : ℝ) ^ 6 * (U : ℝ) ^ (-(5 : ℝ) / 24)) := by ring
      _ ≤ 30 * C_sum * 1 := by gcongr
      _ ≤ 60 * C_sum * Real.log (2 * (M : ℝ)) := by nlinarith
  calc ‖(∑ n ∈ Finset.range U, f n) + ∑' n : ℕ, f (n + U)‖
      ≤ ‖∑ n ∈ Finset.range U, f n‖ + ‖∑' n : ℕ, f (n + U)‖ := norm_add_le _ _
    _ ≤ 300 * C_fd * Real.log (2 * (M : ℝ)) + 60 * C_sum * Real.log (2 * (M : ℝ)) := by linarith
    _ ≤ C_L * Real.log (2 * (M : ℝ)) := by unfold C_L; nlinarith

/-- For nontrivial `χ : RayChar M` (`j = k = 0`) and real `σ` with
    `1 - 1 / (60 * log (2 * M)) ≤ σ ≤ 1`,
    `‖deriv (rayHeckeLExt χ 0 0) σ‖ ≤ C * (log (2 * M))^2`. -/
theorem norm_deriv_rayHeckeLExt_near_one_le_log_sq :
    ∃ C_dL > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (σ : ℝ),
      χ.isNontrivial →
      1 - 1 / (60 * Real.log (2 * (M : ℝ))) ≤ σ →
      σ ≤ 1 →
      ‖deriv (rayHeckeLExt χ 0 0) (σ : ℂ)‖ ≤ C_dL * (Real.log (2 * (M : ℝ))) ^ 2 := by
  obtain ⟨C_L, hCL_pos, hCL⟩ := norm_rayHeckeLExt_near_one_le_log
  refine ⟨60 * C_L, by positivity, fun {M} hM χ σ hnt hσ_lo hσ_hi => ?_⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h2M_ge2 : (2 : ℝ) ≤ 2 * (M : ℝ) := by linarith
  have hlog2M_pos : 0 < Real.log (2 * (M : ℝ)) := Real.log_pos (by linarith)
  have hlog2M_ge : (1 : ℝ) / 2 ≤ Real.log (2 * (M : ℝ)) := by
    have h := Real.log_two_gt_d9
    exact (by linarith : (1 : ℝ) / 2 ≤ Real.log 2).trans (Real.log_le_log (by norm_num) h2M_ge2)
  set r : ℝ := 1 / (60 * Real.log (2 * (M : ℝ)))
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 30 := by
    dsimp only [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hσ_ge : (1 : ℝ) / 2 ≤ σ := by linarith
  have hdiff : DiffContOnCl ℂ (rayHeckeLExt χ 0 0) (Metric.ball (σ : ℂ) r) := by
    refine DifferentiableOn.diffContOnCl ?_
    intro z hz
    have hz' : z ∈ Metric.closedBall (σ : ℂ) r := Metric.closure_ball_subset_closedBall hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz'
    have hre : |z.re - σ| ≤ r := by
      have := Complex.abs_re_le_norm (z - (σ : ℂ))
      simpa using this.trans hz'
    have hz_re : (2 : ℝ) / 3 < z.re := by linarith [(abs_le.mp hre).1]
    exact (differentiableAt_rayHeckeLExt_nontrivial hM χ 0 0 (Or.inl hnt) hz_re).differentiableWithinAt
  have hsphere : ∀ z ∈ Metric.sphere (σ : ℂ) r,
      ‖rayHeckeLExt χ 0 0 z‖ ≤ C_L * Real.log (2 * (M : ℝ)) := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hre : |z.re - σ| ≤ r := by
      have := Complex.abs_re_le_norm (z - (σ : ℂ))
      simpa using this.trans hz.le
    have hz_re : 1 - 1 / (30 * Real.log (2 * (M : ℝ))) ≤ z.re := by
      have h2r : 2 * r = 1 / (30 * Real.log (2 * (M : ℝ))) := by
        dsimp only [r]; field_simp [hlog2M_pos.ne']; ring
      linarith [(abs_le.mp hre).1]
    have hz_norm : ‖z‖ ≤ 3 := by
      have htri : ‖z‖ ≤ ‖z - (σ : ℂ)‖ + ‖(σ : ℂ)‖ := by
        calc ‖z‖ = ‖(z - (σ : ℂ)) + (σ : ℂ)‖ := by ring_nf
          _ ≤ ‖z - (σ : ℂ)‖ + ‖(σ : ℂ)‖ := norm_add_le _ _
      rw [hz, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at htri
      linarith
    exact hCL hM χ z hnt hz_re hz_norm
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hdiff hsphere
  have hrew : C_L * Real.log (2 * (M : ℝ)) / r = 60 * C_L * (Real.log (2 * (M : ℝ))) ^ 2 := by
    dsimp only [r]
    field_simp [hlog2M_pos.ne']
  rw [hrew] at hcauchy
  exact hcauchy

end

end HeathBrown2001
