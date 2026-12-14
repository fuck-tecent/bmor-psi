import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeSWSector
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassPolyM

/-!
# Short Minkowski Sector Congruence Lattice Counts and `z_*`-Rough Fundamental Lemma

Provides the ideal-side lattice counting engine matching `sw_short_sector_prime_ideal_asymptotic`:
1. `fundDomainIoc X Δ` and `sectorFundDomainIoc X Δ a b c d`: canonical elements in `fundDomain`
   with norm in `(X, X + Δ]` and torus coordinates `(torusU, torusV) ∈ [a, b] × [c, d]`.
2. `sector_congr_count`: power-saving congruence-class lattice count in any short Minkowski sector
   via `sum_omegaGrossen_congr_sub_integral_explicit` and Fejer interval majorants/minorants.
3. `card_cubicUnitResidues_div_cube_eq`: exact Euler product formula
   `(cubicUnitResidues M).card / M^3 = ∏_{p | M} idealLocalSurvival p` for all `M >= 1`.
4. `sector_zstar_rough_asymptotic`: arbitrary log-power Brun Fundamental Lemma for `z_*`-rough
   canonical elements (`z_* = floor(exp((log X)^(1/4)))`) in any short Minkowski sector mod `M`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

/-! ## Section 1: Short-Interval Congruence Grossencharacter Bounds -/

/-- Canonical fundamental-domain elements with norm in `(X, X + Δ]`. -/
def fundDomainIoc (X Δ : ℝ) : Finset CubicInt :=
  (fundDomainFinset (X + Δ)).filter (fun z => X < (z.norm : ℝ))

lemma mem_fundDomainIoc_iff {X Δ : ℝ} {z : CubicInt} :
    z ∈ fundDomainIoc X Δ ↔ inFundDomain z ∧ X < (z.norm : ℝ) ∧ (z.norm : ℝ) ≤ X + Δ := by
  unfold fundDomainIoc
  rw [Finset.mem_filter, mem_fundDomainFinset]
  tauto

/-- Canonical elements in a short Minkowski sector `(X, X + Δ] × [a, b] × [c, d]`. -/
def sectorFundDomainIoc (X Δ a b c d : ℝ) : Finset CubicInt :=
  (fundDomainIoc X Δ).filter (fun z =>
    a ≤ torusU z ∧ torusU z ≤ b ∧ inMod1Interval c d (torusV z))

lemma sum_fundDomainIoc_eq_sub {α : Type*} [AddCommGroup α] {X Δ : ℝ} (hΔ : 0 ≤ Δ)
    (P : CubicInt → Prop) (f : CubicInt → α) :
    (∑ z ∈ (fundDomainIoc X Δ).filter P, f z) =
      (∑ z ∈ (fundDomainFinset (X + Δ)).filter P, f z) -
      (∑ z ∈ (fundDomainFinset X).filter P, f z) := by
  have hsub : (fundDomainFinset X).filter P ⊆ (fundDomainFinset (X + Δ)).filter P := by
    intro z hz
    rw [Finset.mem_filter, mem_fundDomainFinset] at hz ⊢
    exact ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩
  have hsdiff : (fundDomainFinset (X + Δ)).filter P \ (fundDomainFinset X).filter P =
      (fundDomainIoc X Δ).filter P := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_filter, mem_fundDomainIoc_iff, mem_fundDomainFinset]
    constructor
    · rintro ⟨⟨⟨hd, hle⟩, hP⟩, hnot⟩
      refine ⟨⟨hd, ?_, hle⟩, hP⟩
      by_contra hleX; push Not at hleX
      exact hnot ⟨⟨hd, hleX⟩, hP⟩
    · rintro ⟨⟨hd, hgt, hle⟩, hP⟩
      exact ⟨⟨⟨hd, hle⟩, hP⟩, fun h => not_lt_of_ge h.1.2 hgt⟩
  rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]

lemma omegaGrossen_eq_eTor_of_inFundDomain (j k : ℤ) {z : CubicInt} (hz : inFundDomain z) :
    omegaGrossen (j : ℝ) k (embedMap (toRC z)) =
      eTor ((j : ℝ) * torusU z + (k : ℝ) * torusV z) := by
  rw [← grossencharReal_eq_omegaGrossen (δ := false) hz,
    grossencharReal_eq_eTor (j : ℝ) k false (ne_zero_of_inFundDomain hz) hz.1]

/-- Explicit congruence-class Grossencharacter exponential sum bound on `fundDomainIoc X Δ`. -/
theorem norm_sum_eTor_fundDomainIoc_congr :
    ∃ C > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ (r : CubicInt) (j k : ℤ) {X Δ : ℝ},
      1 ≤ X → 0 ≤ Δ → Δ ≤ X →
      ‖(∑ z ∈ (fundDomainIoc X Δ).filter (fun z => cubicCongr M z r),
          eTor ((j : ℝ) * torusU z + (k : ℝ) * torusV z)) -
        (if (j, k) = (0, 0) then ((gamma0 * Δ / (M : ℝ) ^ 3 : ℝ) : ℂ) else 0)‖ ≤
        C * (M : ℝ) ^ 3 * (1 + (|j| : ℝ) + (|k| : ℝ)) * X ^ ((2 : ℝ) / 3) := by
  obtain ⟨C_cg, hCcg_pos, hCcg⟩ := omegaGrossenCongrConst_le_polyM
  refine ⟨4 * C_cg, by positivity, fun {M} hM r j k {X} {Δ} hX hΔ0 hΔX => ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hXpos : 0 < X := by linarith
  have hXΔ1 : 1 ≤ X + Δ := by linarith
  have hXΔ_le : (X + Δ) ^ ((2 : ℝ) / 3) ≤ 2 * X ^ ((2 : ℝ) / 3) := by
    calc (X + Δ) ^ ((2 : ℝ) / 3) ≤ (2 * X) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ ((2 : ℝ) / 3) * X ^ ((2 : ℝ) / 3) :=
          Real.mul_rpow (by norm_num) hXpos.le
      _ ≤ 2 * X ^ ((2 : ℝ) / 3) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have hval_fu : (RayChar.trivial M).val CubicInt.fundUnit = 1 := by
    have hfu : CubicInt.fundUnit.norm.natAbs = 1 := by unfold CubicInt.fundUnit CubicInt.norm; norm_num
    have hcop : Nat.Coprime CubicInt.fundUnit.norm.natAbs M := by rw [hfu]; exact Nat.coprime_one_left M
    unfold RayChar.trivial; dsimp only; split_ifs; rfl
  have hth0 : thetaOf (RayChar.trivial M) = 0 := by
    unfold thetaOf; rw [hval_fu, Complex.arg_one]; simp
  have hcg_le : omegaGrossenCongrConst M (j : ℝ) k ≤
      C_cg * (M : ℝ) ^ 3 * (1 + (|j| : ℝ) + (|k| : ℝ)) := by
    have h := hCcg hM (RayChar.trivial M) j k
    simpa only [hth0, add_zero] using h
  have hsum_eq :
      (∑ z ∈ (fundDomainIoc X Δ).filter (fun z => cubicCongr M z r),
        eTor ((j : ℝ) * torusU z + (k : ℝ) * torusV z)) =
      (∑ z ∈ (fundDomainFinset (X + Δ)).filter (fun z => cubicCongr M z r),
        omegaGrossen (j : ℝ) k (embedMap (toRC z))) -
      (∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r),
        omegaGrossen (j : ℝ) k (embedMap (toRC z))) := by
    rw [sum_fundDomainIoc_eq_sub hΔ0]
    congr 1
    · refine Finset.sum_congr rfl fun z hz =>
        (omegaGrossen_eq_eTor_of_inFundDomain j k (mem_fundDomainFinset.mp (Finset.mem_filter.mp hz).1).1).symm
    · refine Finset.sum_congr rfl fun z hz =>
        (omegaGrossen_eq_eTor_of_inFundDomain j k (mem_fundDomainFinset.mp (Finset.mem_filter.mp hz).1).1).symm
  rw [hsum_eq]
  have hb1 := sum_omegaGrossen_congr_sub_integral_explicit M hM r (j : ℝ) k (X + Δ) hXΔ1
  have hb2 := sum_omegaGrossen_congr_sub_integral_explicit M hM r (j : ℝ) k X hX
  have hint_diff :
      (((Real.sqrt 27 * (M : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
        (∫ p in omegaSet ((X + Δ) ^ ((1 : ℝ) / 3)), omegaGrossen (j : ℝ) k p) -
      (((Real.sqrt 27 * (M : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
        (∫ p in omegaSet (X ^ ((1 : ℝ) / 3)), omegaGrossen (j : ℝ) k p) =
      if (j, k) = (0, 0) then ((gamma0 * Δ / (M : ℝ) ^ 3 : ℝ) : ℂ) else 0 := by
    by_cases hjk : (j, k) = (0, 0)
    · rw [if_pos hjk]
      have hj0 : j = 0 := congrArg Prod.fst hjk
      have hk0 : k = 0 := congrArg Prod.snd hjk
      subst hj0; subst hk0
      have h1 : ∀ p, omegaGrossen (0 : ℝ) 0 p = 1 := fun _ => by unfold omegaGrossen; simp
      have hint_val : ∀ Y : ℝ, 0 < Y →
          (∫ p in omegaSet (Y ^ ((1 : ℝ) / 3)), omegaGrossen (0 : ℝ) 0 p) =
            ((Real.pi * Real.log eps0 * Y : ℝ) : ℂ) := by
        intro Y hY
        simp only [h1, MeasureTheory.setIntegral_const]
        rw [MeasureTheory.Measure.real, volume_omegaSet (Real.rpow_pos_of_pos hY _)]
        have hr3 : (Y ^ ((1 : ℝ) / 3)) ^ 3 = Y := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hY.le]; norm_num
        rw [hr3, ENNReal.toReal_ofReal (by have := log_eps0_pos; positivity)]
        simp [Complex.real_smul]
      simp only [Int.cast_zero]
      rw [hint_val (X + Δ) (by linarith), hint_val X hXpos]
      unfold gamma0
      have hs27 : (Real.sqrt 27 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 27)).ne'
      have hM3 : ((M : ℝ) ^ 3 : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hMpos 3).ne'
      push_cast; field_simp [hs27, hM3]; ring
    · rw [if_neg hjk,
        integral_omegaGrossen_eq_zero (R := (X + Δ) ^ ((1 : ℝ) / 3)) hjk (Real.rpow_pos_of_pos (by linarith) _),
        integral_omegaGrossen_eq_zero (R := X ^ ((1 : ℝ) / 3)) hjk (Real.rpow_pos_of_pos hXpos _)]
      simp
  set S1 := ∑ z ∈ (fundDomainFinset (X + Δ)).filter (fun z => cubicCongr M z r),
    omegaGrossen (j : ℝ) k (embedMap (toRC z))
  set S2 := ∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r),
    omegaGrossen (j : ℝ) k (embedMap (toRC z))
  set I1 := (((Real.sqrt 27 * (M : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
    (∫ p in omegaSet ((X + Δ) ^ ((1 : ℝ) / 3)), omegaGrossen (j : ℝ) k p)
  set I2 := (((Real.sqrt 27 * (M : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
    (∫ p in omegaSet (X ^ ((1 : ℝ) / 3)), omegaGrossen (j : ℝ) k p)
  rw [← hint_diff]
  have hrearr : (S1 - S2) - (I1 - I2) = (S1 - I1) - (S2 - I2) := by ring
  change ‖(S1 - S2) - (I1 - I2)‖ ≤ _
  rw [hrearr]
  have htri := (norm_sub_le (S1 - I1) (S2 - I2)).trans (add_le_add hb1 hb2)
  have hpos_cg : 0 ≤ omegaGrossenCongrConst M (j : ℝ) k := (omegaGrossenCongrConst_pos M (j : ℝ) k).le
  have hcomb : omegaGrossenCongrConst M (j : ℝ) k * (X + Δ) ^ ((2 : ℝ) / 3) +
      omegaGrossenCongrConst M (j : ℝ) k * X ^ ((2 : ℝ) / 3) ≤
      3 * omegaGrossenCongrConst M (j : ℝ) k * X ^ ((2 : ℝ) / 3) := by
    have h1 := mul_le_mul_of_nonneg_left hXΔ_le hpos_cg; linarith
  have hfin : 3 * omegaGrossenCongrConst M (j : ℝ) k * X ^ ((2 : ℝ) / 3) ≤
      4 * C_cg * (M : ℝ) ^ 3 * (1 + (|j| : ℝ) + (|k| : ℝ)) * X ^ ((2 : ℝ) / 3) := by
    have h1 := mul_le_mul_of_nonneg_right hcg_le (Real.rpow_nonneg hXpos.le ((2 : ℝ) / 3))
    have hnn : 0 ≤ C_cg * (M : ℝ) ^ 3 * (1 + (|j| : ℝ) + (|k| : ℝ)) * X ^ ((2 : ℝ) / 3) := by
      have : 0 ≤ (|j| : ℝ) := by positivity
      have : 0 ≤ (|k| : ℝ) := by positivity
      positivity
    linarith
  linarith

/-! ## Section 2: Short Minkowski Sector Congruence Count (`sector_congr_count`) -/

private lemma fejer_smoothed_congr_bound {M K : ℕ} (hK : 1 ≤ K)
    (r : CubicInt) {X Δ a' b' c' d' C0 : ℝ}
    (hX : 1 ≤ X) (hab : a' ≤ b') (hba : b' - a' ≤ 1) (hcd : c' ≤ d') (hdc : d' - c' ≤ 1)
    (hC0 : 0 < C0)
    (hbound : ∀ (j k : ℤ),
      ‖(∑ z ∈ (fundDomainIoc X Δ).filter (fun z => cubicCongr M z r),
          eTor ((j : ℝ) * torusU z + (k : ℝ) * torusV z)) -
        (if (j, k) = (0, 0) then ((gamma0 * Δ / (M : ℝ) ^ 3 : ℝ) : ℂ) else 0)‖ ≤
        C0 * (M : ℝ) ^ 3 * (1 + (|j| : ℝ) + (|k| : ℝ)) * X ^ ((2 : ℝ) / 3)) :
    |(∑ z ∈ (fundDomainIoc X Δ).filter (fun z => cubicCongr M z r),
        fejerIntervalReal K a' b' (torusU z) * fejerIntervalReal K c' d' (torusV z)) -
      gamma0 * (b' - a') * (d' - c') * Δ / (M : ℝ) ^ 3| ≤
      24 * C0 * (K : ℝ) ^ 3 * (M : ℝ) ^ 3 * X ^ ((2 : ℝ) / 3) := by
  set S := (fundDomainIoc X Δ).filter (fun z => cubicCongr M z r)
  set I_K := Finset.Ioo (-(K : ℤ)) (K : ℤ)
  have hsum_C :
      (((∑ z ∈ S, fejerIntervalReal K a' b' (torusU z) * fejerIntervalReal K c' d' (torusV z) : ℝ) : ℂ)) =
      ∑ j ∈ I_K, ∑ k ∈ I_K,
        fejerIntervalCoeff K a' b' j * fejerIntervalCoeff K c' d' k *
          ∑ z ∈ S, eTor ((j : ℝ) * torusU z + (k : ℝ) * torusV z) := by
    rw [Complex.ofReal_sum]
    have hpt : ∀ z ∈ S,
        ((fejerIntervalReal K a' b' (torusU z) * fejerIntervalReal K c' d' (torusV z) : ℝ) : ℂ) =
        ∑ j ∈ I_K, ∑ k ∈ I_K,
          fejerIntervalCoeff K a' b' j * fejerIntervalCoeff K c' d' k *
            eTor ((j : ℝ) * torusU z + (k : ℝ) * torusV z) := by
      intro z _
      rw [Complex.ofReal_mul, ← fejerInterval_eq_ofReal_fejerIntervalReal hK,
        ← fejerInterval_eq_ofReal_fejerIntervalReal hK]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eTor_add]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  have h0_mem : (0 : ℤ) ∈ I_K := by simp only [I_K, Finset.mem_Ioo]; omega
  have hcoeff0_ab : fejerIntervalCoeff K a' b' 0 = ((b' - a' : ℝ) : ℂ) := by
    unfold fejerIntervalCoeff; simp
  have hcoeff0_cd : fejerIntervalCoeff K c' d' 0 = ((d' - c' : ℝ) : ℂ) := by
    unfold fejerIntervalCoeff; simp
  have hmain_C :
      ((gamma0 * (b' - a') * (d' - c') * Δ / (M : ℝ) ^ 3 : ℝ) : ℂ) =
      ∑ j ∈ I_K, ∑ k ∈ I_K,
        fejerIntervalCoeff K a' b' j * fejerIntervalCoeff K c' d' k *
          (if (j, k) = (0, 0) then ((gamma0 * Δ / (M : ℝ) ^ 3 : ℝ) : ℂ) else 0) := by
    have hinner : ∀ j ∈ I_K,
        (∑ k ∈ I_K, fejerIntervalCoeff K a' b' j * fejerIntervalCoeff K c' d' k *
          (if (j, k) = (0, 0) then ((gamma0 * Δ / (M : ℝ) ^ 3 : ℝ) : ℂ) else 0)) =
        if j = 0 then fejerIntervalCoeff K a' b' 0 * fejerIntervalCoeff K c' d' 0 *
          ((gamma0 * Δ / (M : ℝ) ^ 3 : ℝ) : ℂ) else 0 := by
      intro j _
      by_cases hj : j = 0
      · subst hj; rw [if_pos rfl, Finset.sum_eq_single (0 : ℤ)]
        · simp
        · intro k _ hk; simp [hk]
        · intro h0; exact absurd h0_mem h0
      · rw [if_neg hj]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : (j, k) ≠ (0, 0) := fun h => hj (congrArg Prod.fst h)
        simp [hne]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' I_K 0, if_pos h0_mem, hcoeff0_ab, hcoeff0_cd]
    push_cast; ring
  have habs :
      |(∑ z ∈ S, fejerIntervalReal K a' b' (torusU z) * fejerIntervalReal K c' d' (torusV z)) -
        gamma0 * (b' - a') * (d' - c') * Δ / (M : ℝ) ^ 3| =
      ‖(((∑ z ∈ S, fejerIntervalReal K a' b' (torusU z) * fejerIntervalReal K c' d' (torusV z) : ℝ) : ℂ)) -
        ((gamma0 * (b' - a') * (d' - c') * Δ / (M : ℝ) ^ 3 : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [habs, hsum_C, hmain_C, ← Finset.sum_sub_distrib]
  have hcard_IK : (I_K.card : ℝ) ≤ 2 * (K : ℝ) := by
    have hnat : I_K.card ≤ 2 * K := by dsimp only [I_K]; rw [Int.card_Ioo]; omega
    exact_mod_cast hnat
  calc ‖∑ j ∈ I_K, ((∑ k ∈ I_K, fejerIntervalCoeff K a' b' j * fejerIntervalCoeff K c' d' k *
            ∑ z ∈ S, eTor ((j : ℝ) * torusU z + (k : ℝ) * torusV z)) -
          (∑ k ∈ I_K, fejerIntervalCoeff K a' b' j * fejerIntervalCoeff K c' d' k *
            (if (j, k) = (0, 0) then ((gamma0 * Δ / (M : ℝ) ^ 3 : ℝ) : ℂ) else 0)))‖
      ≤ ∑ j ∈ I_K, ∑ k ∈ I_K,
          ‖fejerIntervalCoeff K a' b' j * fejerIntervalCoeff K c' d' k *
            ((∑ z ∈ S, eTor ((j : ℝ) * torusU z + (k : ℝ) * torusV z)) -
              (if (j, k) = (0, 0) then ((gamma0 * Δ / (M : ℝ) ^ 3 : ℝ) : ℂ) else 0))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [← mul_sub]
    _ ≤ ∑ j ∈ I_K, ∑ k ∈ I_K,
          C0 * (M : ℝ) ^ 3 * (3 * (K : ℝ)) * X ^ ((2 : ℝ) / 3) := by
        refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => ?_
        rw [norm_mul, norm_mul]
        have hc1 := norm_fejerIntervalCoeff_le_one hK hab hba hj
        have hc2 := norm_fejerIntervalCoeff_le_one hK hcd hdc hk
        have h12 : ‖fejerIntervalCoeff K a' b' j‖ * ‖fejerIntervalCoeff K c' d' k‖ ≤ 1 := by
          calc _ ≤ 1 * 1 := mul_le_mul hc1 hc2 (norm_nonneg _) (by norm_num)
            _ = 1 := one_mul 1
        have hjk_le : 1 + (|j| : ℝ) + (|k| : ℝ) ≤ 3 * (K : ℝ) := by
          have hj_lt : |j| < (K : ℤ) := by have := Finset.mem_Ioo.mp hj; rw [abs_lt]; exact this
          have hk_lt : |k| < (K : ℤ) := by have := Finset.mem_Ioo.mp hk; rw [abs_lt]; exact this
          have hjR : (|j| : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj_lt.le
          have hkR : (|k| : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_lt.le
          have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
          linarith
        calc ‖fejerIntervalCoeff K a' b' j‖ * ‖fejerIntervalCoeff K c' d' k‖ *
              ‖(∑ z ∈ S, eTor ((j : ℝ) * torusU z + (k : ℝ) * torusV z)) -
                (if (j, k) = (0, 0) then ((gamma0 * Δ / (M : ℝ) ^ 3 : ℝ) : ℂ) else 0)‖
            ≤ 1 * (C0 * (M : ℝ) ^ 3 * (1 + (|j| : ℝ) + (|k| : ℝ)) * X ^ ((2 : ℝ) / 3)) :=
              mul_le_mul h12 (hbound j k) (norm_nonneg _) (by norm_num)
          _ ≤ C0 * (M : ℝ) ^ 3 * (3 * (K : ℝ)) * X ^ ((2 : ℝ) / 3) := by rw [one_mul]; gcongr
    _ = (I_K.card : ℝ) * ((I_K.card : ℝ) * (C0 * (M : ℝ) ^ 3 * (3 * (K : ℝ)) * X ^ ((2 : ℝ) / 3))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (K : ℝ)) * ((2 * (K : ℝ)) * (C0 * (M : ℝ) ^ 3 * (3 * (K : ℝ)) * X ^ ((2 : ℝ) / 3))) := by
        gcongr
    _ = 12 * C0 * (K : ℝ) ^ 3 * (M : ℝ) ^ 3 * X ^ ((2 : ℝ) / 3) := by ring
    _ ≤ 24 * C0 * (K : ℝ) ^ 3 * (M : ℝ) ^ 3 * X ^ ((2 : ℝ) / 3) := by
        have hnn : 0 ≤ C0 * (K : ℝ) ^ 3 * (M : ℝ) ^ 3 * X ^ ((2 : ℝ) / 3) := by positivity
        linarith

set_option maxHeartbeats 1200000 in
/-- **Power-Saving Short Minkowski Sector Congruence Count**:
    Uniformly for `X >= 16`, `0 <= Δ <= X`, `1 <= M`, `r : CubicInt`, and short torus rectangles
    `0 <= a <= b <= 1` (`b - a <= 1/2`), `c <= d` (`d - c <= 1/2`), the number of canonical
    elements `z ∈ sectorFundDomainIoc X Δ a b c d` with `z ≡ r (mod M)` equals
    `gamma0 * (b - a) * (d - c) * Δ / M^3` up to `C * M^3 * X^(35/36)`. -/
theorem sector_congr_count :
    ∃ C > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ (r : CubicInt) {X Δ a b c d : ℝ},
      16 ≤ X → 0 ≤ Δ → Δ ≤ X →
      0 ≤ a → a ≤ b → b ≤ 1 → b - a ≤ 1 / 2 →
      c ≤ d → d - c ≤ 1 / 2 →
      |(((sectorFundDomainIoc X Δ a b c d).filter (fun z => cubicCongr M z r)).card : ℝ) -
        gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3| ≤
        C * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := norm_sum_eTor_fundDomainIoc_congr
  set C : ℝ := 10 ^ 12 * (C0 + gamma0 + 1)
  refine ⟨C, by have := gamma0_pos; positivity, fun {M} hM r {X} {Δ} {a} {b} {c} {d}
    hX hΔ0 hΔX ha0 hab hb1 hba hcd hdc => ?_⟩
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM3 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ hM1
  set δ : ℝ := X ^ (-(1 : ℝ) / 36) / 8
  have hδ_pos : 0 < δ := by positivity
  have hδ_le8 : δ ≤ 1 / 8 := by
    have h1 : X ^ (-(1 : ℝ) / 36) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
    dsimp only [δ]; linarith
  -- Use `K = ceil(2048 * X^(1/12)) + 1` so `1 / (4 * K * (δ/2)^2) <= δ/2`.
  set K : ℕ := ⌈(2048 : ℝ) * X ^ ((1 : ℝ) / 12)⌉₊ + 1
  have hK1 : 1 ≤ K := by omega
  have hK_ge : 2048 * X ^ ((1 : ℝ) / 12) ≤ (K : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
  have hK_le : (K : ℝ) ≤ 2060 * X ^ ((1 : ℝ) / 12) := by
    have h1 : (⌈(2048 : ℝ) * X ^ ((1 : ℝ) / 12)⌉₊ : ℝ) < 2048 * X ^ ((1 : ℝ) / 12) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hX12 : (1 : ℝ) ≤ X ^ ((1 : ℝ) / 12) := Real.one_le_rpow hX1 (by norm_num)
    have hKeq : (K : ℝ) = (⌈(2048 : ℝ) * X ^ ((1 : ℝ) / 12)⌉₊ : ℝ) + 1 := by push_cast [K]; rfl
    linarith
  have hinvK_half : 1 / (4 * (K : ℝ) * (δ / 2) ^ 2) ≤ δ / 2 := by
    have hprod : 4 * (K : ℝ) * (δ / 2) ^ 3 ≥ 1 := by
      have hδ3 : (δ / 2) ^ 3 = X ^ (-(1 : ℝ) / 12) / 4096 := by
        dsimp only [δ]
        rw [div_div, show (8 : ℝ) * 2 = 16 by norm_num, div_pow,
          ← Real.rpow_natCast (X ^ (-(1 : ℝ) / 36)) 3, ← Real.rpow_mul hXpos.le]
        norm_num
      have hXinv : X ^ ((1 : ℝ) / 12) * X ^ (-(1 : ℝ) / 12) = 1 := by
        rw [← Real.rpow_add hXpos]; norm_num
      have h1 : 4 * (2048 * X ^ ((1 : ℝ) / 12)) * (X ^ (-(1 : ℝ) / 12) / 4096) = 2 := by
        calc _ = 2 * (X ^ ((1 : ℝ) / 12) * X ^ (-(1 : ℝ) / 12)) := by ring
          _ = 2 := by rw [hXinv, mul_one]
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hK_ge (by norm_num : (0 : ℝ) ≤ 4))
        (by positivity : 0 ≤ X ^ (-(1 : ℝ) / 12) / 4096)
      rw [hδ3]; linarith
    have h1 : 4 * (K : ℝ) * (δ / 2) ^ 2 * (δ / 2) = 4 * (K : ℝ) * (δ / 2) ^ 3 := by ring
    rw [div_le_iff₀ (by positivity)]
    linarith only [hprod, h1]
  have hinvK4 : 1 / (4 * (K : ℝ) * δ ^ 2) ≤ δ := by
    have hsq : 4 * (K : ℝ) * (δ / 2) ^ 2 ≤ 4 * (K : ℝ) * δ ^ 2 := by
      have h1 : (δ / 2) ^ 2 ≤ δ ^ 2 := by
        rw [div_pow]; have : 0 ≤ δ ^ 2 := sq_nonneg δ; linarith
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h1 : 1 / (4 * (K : ℝ) * δ ^ 2) ≤ 1 / (4 * (K : ℝ) * (δ / 2) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hsq
    linarith only [h1, hinvK_half, hδ_pos]
  set S_all := (fundDomainIoc X Δ).filter (fun z => cubicCongr M z r)
  set S_sec := (sectorFundDomainIoc X Δ a b c d).filter (fun z => cubicCongr M z r)
  have hSsec_sub : S_sec ⊆ S_all := by
    intro z hz
    simp only [S_sec, S_all, sectorFundDomainIoc, Finset.mem_filter] at hz ⊢
    exact ⟨hz.1.1, hz.2⟩
  have hSall_card : (S_all.card : ℝ) ≤ (gamma0 + C0) * (M : ℝ) ^ 3 * X := by
    have h0 := hC0 hM r 0 0 hX1 hΔ0 hΔX
    simp only [Int.cast_zero, zero_mul, add_zero, eTor_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one, ↓reduceIte, abs_zero] at h0
    have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans h0)).2
    rw [Complex.sub_re, Complex.natCast_re, Complex.ofReal_re] at hre
    have hdiv : gamma0 * Δ / (M : ℝ) ^ 3 ≤ gamma0 * X :=
      le_trans (div_le_self (mul_nonneg gamma0_pos.le hΔ0) hM3)
        (mul_le_mul_of_nonneg_left hΔX gamma0_pos.le)
    have hX23 : X ^ ((2 : ℝ) / 3) ≤ X := by
      calc X ^ ((2 : ℝ) / 3) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = X := Real.rpow_one X
    have h1 : gamma0 * X ≤ gamma0 * (M : ℝ) ^ 3 * X := by
      calc gamma0 * X = (gamma0 * X) * 1 := by ring
        _ ≤ (gamma0 * X) * (M : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hM3 (by have := gamma0_pos; positivity)
        _ = gamma0 * (M : ℝ) ^ 3 * X := by ring
    have h2 : C0 * (M : ℝ) ^ 3 * 1 * X ^ ((2 : ℝ) / 3) ≤ C0 * (M : ℝ) ^ 3 * X := by
      rw [mul_one]; exact mul_le_mul_of_nonneg_left hX23 (by positivity)
    dsimp only [S_all]; linarith
  have hEsm_le : 24 * C0 * (K : ℝ) ^ 3 * (M : ℝ) ^ 3 * X ^ ((2 : ℝ) / 3) ≤
      24 * 2060 ^ 3 * C0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by
    have hK3 : (K : ℝ) ^ 3 ≤ 2060 ^ 3 * X ^ ((1 : ℝ) / 4) := by
      calc (K : ℝ) ^ 3 ≤ (2060 * X ^ ((1 : ℝ) / 12)) ^ 3 := pow_le_pow_left₀ (by positivity) hK_le 3
        _ = 2060 ^ 3 * (X ^ ((1 : ℝ) / 12)) ^ 3 := mul_pow _ _ _
        _ = 2060 ^ 3 * X ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 12)) 3, ← Real.rpow_mul hXpos.le]; norm_num
    have hXcomb : X ^ ((1 : ℝ) / 4) * X ^ ((2 : ℝ) / 3) ≤ X ^ ((35 : ℝ) / 36) := by
      rw [← Real.rpow_add hXpos]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    calc 24 * C0 * (K : ℝ) ^ 3 * (M : ℝ) ^ 3 * X ^ ((2 : ℝ) / 3)
        ≤ 24 * C0 * (2060 ^ 3 * X ^ ((1 : ℝ) / 4)) * (M : ℝ) ^ 3 * X ^ ((2 : ℝ) / 3) := by gcongr
      _ = 24 * 2060 ^ 3 * C0 * (M : ℝ) ^ 3 * (X ^ ((1 : ℝ) / 4) * X ^ ((2 : ℝ) / 3)) := by ring
      _ ≤ 24 * 2060 ^ 3 * C0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by gcongr
  have hδX : δ * X = (1 / 8) * X ^ ((35 : ℝ) / 36) := by
    dsimp only [δ]
    calc X ^ (-(1 : ℝ) / 36) / 8 * X = (1 / 8) * (X ^ (-(1 : ℝ) / 36) * X ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = (1 / 8) * X ^ ((35 : ℝ) / 36) := by rw [← Real.rpow_add hXpos]; congr 2; norm_num
  have hδ_Sall : δ * (S_all.card : ℝ) ≤ (gamma0 + C0) * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by
    calc δ * (S_all.card : ℝ) ≤ δ * ((gamma0 + C0) * (M : ℝ) ^ 3 * X) :=
          mul_le_mul_of_nonneg_left hSall_card hδ_pos.le
      _ = (gamma0 + C0) * (M : ℝ) ^ 3 * (δ * X) := by ring
      _ = (1 / 8) * ((gamma0 + C0) * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) := by rw [hδX]; ring
      _ ≤ (gamma0 + C0) * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by
          have : 0 ≤ (gamma0 + C0) * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by have := gamma0_pos; positivity
          linarith
  have hM3X_nn : 0 ≤ (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by positivity
  -- Upper bound via majorant `fejerIntervalReal K (a - δ) (b + δ) * fejerIntervalReal K (c - δ) (d + δ)`.
  have h_upper : (S_sec.card : ℝ) - gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3 ≤
      C * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by
    have hpt : ∀ z ∈ S_all,
        (if z ∈ S_sec then (1 : ℝ) else 0) ≤
          fejerIntervalReal K (a - δ) (b + δ) (torusU z) *
            fejerIntervalReal K (c - δ) (d + δ) (torusV z) + 2 * δ := by
      intro z _
      have hf1_nn := fejerIntervalReal_nonneg K (a := a - δ) (b := b + δ) (by linarith) (torusU z)
      have hf2_nn := fejerIntervalReal_nonneg K (a := c - δ) (b := d + δ) (by linarith) (torusV z)
      by_cases hin : z ∈ S_sec
      · rw [if_pos hin]
        have hz_sec := (Finset.mem_filter.mp (Finset.mem_filter.mp hin).1).2
        have hu_in : inMod1Interval a b (torusU z) := ⟨0, by simpa using hz_sec.1, by simpa using hz_sec.2.1⟩
        have hm1 : 1 - 1 / (4 * (K : ℝ) * δ ^ 2) ≤ fejerIntervalReal K (a - δ) (b + δ) (torusU z) := by
          have := one_le_fejerInterval_majorant hK1 hδ_pos (by linarith) hab (by linarith) hu_in
          change 1 ≤ fejerIntervalReal K (a - δ) (b + δ) (torusU z) + 1 / (4 * (K : ℝ) * δ ^ 2) at this
          linarith
        have hm2 : 1 - 1 / (4 * (K : ℝ) * δ ^ 2) ≤ fejerIntervalReal K (c - δ) (d + δ) (torusV z) := by
          have := one_le_fejerInterval_majorant hK1 hδ_pos (by linarith) hcd (by linarith) hz_sec.2.2
          change 1 ≤ fejerIntervalReal K (c - δ) (d + δ) (torusV z) + 1 / (4 * (K : ℝ) * δ ^ 2) at this
          linarith
        have h1d : 1 - δ ≤ fejerIntervalReal K (a - δ) (b + δ) (torusU z) := by linarith
        have h2d : 1 - δ ≤ fejerIntervalReal K (c - δ) (d + δ) (torusV z) := by linarith
        have hmul : (1 - δ) * (1 - δ) ≤
            fejerIntervalReal K (a - δ) (b + δ) (torusU z) * fejerIntervalReal K (c - δ) (d + δ) (torusV z) :=
          mul_le_mul h1d h2d (by linarith) hf1_nn
        have hsq : 1 - 2 * δ ≤ (1 - δ) * (1 - δ) := by
          have : 0 ≤ δ ^ 2 := sq_nonneg δ
          linarith [show (1 - δ) * (1 - δ) = 1 - 2 * δ + δ ^ 2 by ring]
        linarith
      · rw [if_neg hin]
        have hmul_nn : 0 ≤ fejerIntervalReal K (a - δ) (b + δ) (torusU z) *
            fejerIntervalReal K (c - δ) (d + δ) (torusV z) := mul_nonneg hf1_nn hf2_nn
        linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter] at hsum
    have hfeq : S_all.filter (fun z => z ∈ S_sec) = S_sec := by
      ext z; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hSsec_sub h
    rw [hfeq, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    have hsm := fejer_smoothed_congr_bound hK1 r hX1 (a' := a - δ) (b' := b + δ)
      (c' := c - δ) (d' := d + δ) (by linarith) (by linarith) (by linarith) (by linarith) hC0_pos
      (fun j k => hC0 hM r j k hX1 hΔ0 hΔX)
    have hsm_hi : (∑ z ∈ S_all,
          fejerIntervalReal K (a - δ) (b + δ) (torusU z) *
            fejerIntervalReal K (c - δ) (d + δ) (torusV z)) -
        gamma0 * ((b + δ) - (a - δ)) * ((d + δ) - (c - δ)) * Δ / (M : ℝ) ^ 3 ≤
        24 * C0 * (K : ℝ) ^ 3 * (M : ℝ) ^ 3 * X ^ ((2 : ℝ) / 3) := (abs_sub_le_iff.mp hsm).1
    have harea_diff :
        gamma0 * ((b + δ) - (a - δ)) * ((d + δ) - (c - δ)) * Δ / (M : ℝ) ^ 3 -
        gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3 ≤ 4 * gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by
      have heq : gamma0 * ((b + δ) - (a - δ)) * ((d + δ) - (c - δ)) * Δ / (M : ℝ) ^ 3 -
          gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3 =
          gamma0 * (2 * δ * (b - a + (d - c) + 2 * δ)) * (Δ / (M : ℝ) ^ 3) := by ring
      rw [heq]
      have hfac1 : 2 * δ * (b - a + (d - c) + 2 * δ) ≤ 4 * δ := by
        calc 2 * δ * (b - a + (d - c) + 2 * δ) ≤ 2 * δ * 2 :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 4 * δ := by ring
      have hdiv : Δ / (M : ℝ) ^ 3 ≤ X := le_trans (div_le_self hΔ0 hM3) hΔX
      have h1 : gamma0 * (2 * δ * (b - a + (d - c) + 2 * δ)) * (Δ / (M : ℝ) ^ 3) ≤
          gamma0 * (4 * δ) * X := by
        have hnn1 : 0 ≤ 2 * δ * (b - a + (d - c) + 2 * δ) :=
          mul_nonneg (by positivity) (by linarith)
        calc _ ≤ gamma0 * (4 * δ) * (Δ / (M : ℝ) ^ 3) := by
              have := mul_le_mul_of_nonneg_left hfac1 gamma0_pos.le
              exact mul_le_mul_of_nonneg_right this (div_nonneg hΔ0 (by positivity))
          _ ≤ gamma0 * (4 * δ) * X :=
              mul_le_mul_of_nonneg_left hdiv (by have := gamma0_pos; positivity)
      have h2 : gamma0 * (4 * δ) * X = 4 * gamma0 * (δ * X) := by ring
      rw [h2, hδX] at h1
      have hgX_nn : 0 ≤ gamma0 * X ^ ((35 : ℝ) / 36) := by have := gamma0_pos; positivity
      have hM3_g : gamma0 * X ^ ((35 : ℝ) / 36) ≤ gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by
        calc gamma0 * X ^ ((35 : ℝ) / 36) = (gamma0 * X ^ ((35 : ℝ) / 36)) * 1 := by ring
          _ ≤ (gamma0 * X ^ ((35 : ℝ) / 36)) * (M : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hM3 hgX_nn
          _ = gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by ring
      linarith
    have hmul_comm : (S_all.card : ℝ) * (2 * δ) = 2 * (δ * (S_all.card : ℝ)) := by ring
    have hC0_nn : 0 ≤ C0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by positivity
    have hg_nn : 0 ≤ gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by have := gamma0_pos; positivity
    have hδ_Sall' : (gamma0 + C0) * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) =
        gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) + C0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by ring
    have hdiff : (S_sec.card : ℝ) - gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3 ≤
        (24 * 2060 ^ 3 + 2) * (C0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) +
        6 * (gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) := by
      have hEsm_le' : 24 * 2060 ^ 3 * C0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) =
          (24 * 2060 ^ 3) * (C0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) := by ring
      linarith only [hsum, hsm_hi, hEsm_le, hEsm_le', harea_diff, hδ_Sall, hδ_Sall', hmul_comm]
    have hC1 : (24 * 2060 ^ 3 + 2 : ℝ) ≤ 10 ^ 12 := by norm_num
    have hC2 : (6 : ℝ) ≤ 10 ^ 12 := by norm_num
    have h1 := mul_le_mul_of_nonneg_right hC1 hC0_nn
    have h2 := mul_le_mul_of_nonneg_right hC2 hg_nn
    have h3 : 0 ≤ (10 : ℝ) ^ 12 * ((M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) := by positivity
    have hC_exp : C * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) =
        10 ^ 12 * (C0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) +
        10 ^ 12 * (gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) +
        10 ^ 12 * ((M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) := by dsimp only [C]; ring
    linarith only [hdiff, h1, h2, h3, hC_exp]
  -- Lower bound via minorant `fejerIntervalReal K (a + δ) (b - δ) * fejerIntervalReal K (c + δ) (d - δ)`.
  have h_lower : gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3 - (S_sec.card : ℝ) ≤
      C * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by
    by_cases hthin : b - a ≤ 2 * δ ∨ d - c ≤ 2 * δ
    · have hprod : (b - a) * (d - c) ≤ 2 * δ := by
        rcases hthin with h1 | h2
        · calc (b - a) * (d - c) ≤ (2 * δ) * (1 / 2) := mul_le_mul h1 hdc (by linarith) (by positivity)
            _ ≤ 2 * δ := by linarith
        · calc (b - a) * (d - c) ≤ (1 / 2) * (2 * δ) := mul_le_mul hba h2 (by linarith) (by positivity)
            _ ≤ 2 * δ := by linarith
      have hdiv : Δ / (M : ℝ) ^ 3 ≤ X := le_trans (div_le_self hΔ0 hM3) hΔX
      have hmain : gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3 ≤ 2 * gamma0 * (δ * X) := by
        rw [show gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3 =
          gamma0 * ((b - a) * (d - c)) * (Δ / (M : ℝ) ^ 3) by ring]
        calc _ ≤ gamma0 * (2 * δ) * X := by
              have h1 := mul_le_mul_of_nonneg_left hprod gamma0_pos.le
              exact mul_le_mul h1 hdiv (div_nonneg hΔ0 (by positivity)) (by have := gamma0_pos; positivity)
          _ = 2 * gamma0 * (δ * X) := by ring
      rw [hδX] at hmain
      have hcard_nn : (0 : ℝ) ≤ (S_sec.card : ℝ) := Nat.cast_nonneg _
      have hC0_nn : 0 ≤ (10 : ℝ) ^ 12 * (C0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) := by positivity
      have hg_nn : 0 ≤ gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by have := gamma0_pos; positivity
      have hM3_nn : 0 ≤ (10 : ℝ) ^ 12 * ((M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) := by positivity
      have hgX_nn : 0 ≤ gamma0 * X ^ ((35 : ℝ) / 36) := by have := gamma0_pos; positivity
      have hM3_g : gamma0 * X ^ ((35 : ℝ) / 36) ≤ gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by
        calc gamma0 * X ^ ((35 : ℝ) / 36) = (gamma0 * X ^ ((35 : ℝ) / 36)) * 1 := by ring
          _ ≤ (gamma0 * X ^ ((35 : ℝ) / 36)) * (M : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hM3 hgX_nn
          _ = gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by ring
      have h1 : (1 : ℝ) * (gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) ≤
          10 ^ 12 * (gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) :=
        mul_le_mul_of_nonneg_right (by norm_num) hg_nn
      have hC_exp : C * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) =
          10 ^ 12 * (C0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) +
          10 ^ 12 * (gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) +
          10 ^ 12 * ((M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) := by dsimp only [C]; ring
      linarith only [hmain, hcard_nn, hC_exp, hC0_nn, h1, hM3_nn, hM3_g]
    · push Not at hthin
      have hba_gt : 2 * δ < b - a := hthin.1
      have hdc_gt : 2 * δ < d - c := hthin.2
      have hpt : ∀ z ∈ S_all,
          fejerIntervalReal K (a + δ) (b - δ) (torusU z) *
            fejerIntervalReal K (c + δ) (d - δ) (torusV z) ≤
          (if z ∈ S_sec then (1 : ℝ) else 0) + δ := by
        intro z hz
        have hdom : inFundDomain z := (mem_fundDomainIoc_iff.mp (Finset.mem_filter.mp hz).1).1
        have hcong : cubicCongr M z r := (Finset.mem_filter.mp hz).2
        have hu_Ico := torusU_mem_Ico_of_inFundDomain hdom
        have hf1_nn := fejerIntervalReal_nonneg K (a := a + δ) (b := b - δ) (by linarith) (torusU z)
        have hf2_nn := fejerIntervalReal_nonneg K (a := c + δ) (b := d - δ) (by linarith) (torusV z)
        have hf1_le := fejerIntervalReal_le_one hK1 (a := a + δ) (b := b - δ) (by linarith) (by linarith) (torusU z)
        have hf2_le := fejerIntervalReal_le_one hK1 (a := c + δ) (b := d - δ) (by linarith) (by linarith) (torusV z)
        by_cases hin : z ∈ S_sec
        · rw [if_pos hin]
          have hmul : fejerIntervalReal K (a + δ) (b - δ) (torusU z) *
              fejerIntervalReal K (c + δ) (d - δ) (torusV z) ≤ 1 * 1 :=
            mul_le_mul hf1_le hf2_le hf2_nn zero_le_one
          linarith
        · rw [if_neg hin, zero_add]
          have hnot_and : ¬ (a ≤ torusU z ∧ torusU z ≤ b ∧ inMod1Interval c d (torusV z)) := by
            intro h
            exact hin (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, h⟩, hcong⟩)
          by_cases hu_in : a ≤ torusU z ∧ torusU z ≤ b
          · have hv_out : ∀ m : ℤ, ¬ (c ≤ torusV z - (m : ℝ) ∧ torusV z - (m : ℝ) ≤ d) :=
              fun m hm => hnot_and ⟨hu_in.1, hu_in.2, ⟨m, hm⟩⟩
            have hmin := fejerInterval_minorant_le hK1 hδ_pos (by linarith) (by linarith) hv_out
            change fejerIntervalReal K (c + δ) (d - δ) (torusV z) ≤ 1 / (4 * (K : ℝ) * δ ^ 2) at hmin
            have hle_d : fejerIntervalReal K (c + δ) (d - δ) (torusV z) ≤ δ := by linarith
            calc fejerIntervalReal K (a + δ) (b - δ) (torusU z) *
                  fejerIntervalReal K (c + δ) (d - δ) (torusV z)
                ≤ 1 * δ := mul_le_mul hf1_le hle_d hf2_nn zero_le_one
              _ = δ := one_mul δ
          · -- Shrink `[a, b]` to `[a + δ/2, b - δ/2]` so no wraparound `m ≠ 0` can hit `u ∈ [0, 1)`.
            have hu_out : ∀ m : ℤ, ¬ (a + δ / 2 ≤ torusU z - (m : ℝ) ∧ torusU z - (m : ℝ) ≤ b - δ / 2) := by
              intro m hm
              rcases lt_trichotomy m 0 with hlt | rfl | hgt
              · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
                linarith [hu_Ico.1, hm.2, hb1, hδ_pos]
              · simp only [Int.cast_zero, sub_zero] at hm
                exact hu_in ⟨by linarith, by linarith⟩
              · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
                linarith [hu_Ico.2, hm.1, ha0, hδ_pos]
            have hmin := fejerInterval_minorant_le hK1 (show 0 < δ / 2 by linarith)
              (a := a + δ / 2) (b := b - δ / 2) (by linarith) (by linarith) hu_out
            have heq1 : a + δ / 2 + δ / 2 = a + δ := by ring
            have heq2 : b - δ / 2 - δ / 2 = b - δ := by ring
            rw [heq1, heq2] at hmin
            change fejerIntervalReal K (a + δ) (b - δ) (torusU z) ≤ 1 / (4 * (K : ℝ) * (δ / 2) ^ 2) at hmin
            have hle_d : fejerIntervalReal K (a + δ) (b - δ) (torusU z) ≤ δ := by linarith
            calc fejerIntervalReal K (a + δ) (b - δ) (torusU z) *
                  fejerIntervalReal K (c + δ) (d - δ) (torusV z)
                ≤ δ * 1 := mul_le_mul hle_d hf2_le hf2_nn hδ_pos.le
              _ = δ := mul_one δ
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter] at hsum
      have hfeq : S_all.filter (fun z => z ∈ S_sec) = S_sec := by
        ext z; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hSsec_sub h
      rw [hfeq, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
      have hsm := fejer_smoothed_congr_bound hK1 r hX1 (a' := a + δ) (b' := b - δ)
        (c' := c + δ) (d' := d - δ) (by linarith) (by linarith) (by linarith) (by linarith) hC0_pos
        (fun j k => hC0 hM r j k hX1 hΔ0 hΔX)
      have hsm_lo : gamma0 * ((b - δ) - (a + δ)) * ((d - δ) - (c + δ)) * Δ / (M : ℝ) ^ 3 -
          (∑ z ∈ S_all,
            fejerIntervalReal K (a + δ) (b - δ) (torusU z) *
              fejerIntervalReal K (c + δ) (d - δ) (torusV z)) ≤
          24 * C0 * (K : ℝ) ^ 3 * (M : ℝ) ^ 3 * X ^ ((2 : ℝ) / 3) := (abs_sub_le_iff.mp hsm).2
      have harea_diff :
          gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3 -
          gamma0 * ((b - δ) - (a + δ)) * ((d - δ) - (c + δ)) * Δ / (M : ℝ) ^ 3 ≤
          4 * gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by
        have heq : gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3 -
            gamma0 * ((b - δ) - (a + δ)) * ((d - δ) - (c + δ)) * Δ / (M : ℝ) ^ 3 =
            gamma0 * (2 * δ * (b - a + (d - c) - 2 * δ)) * (Δ / (M : ℝ) ^ 3) := by ring
        rw [heq]
        have hfac1 : 2 * δ * (b - a + (d - c) - 2 * δ) ≤ 2 * δ := by
          calc 2 * δ * (b - a + (d - c) - 2 * δ) ≤ 2 * δ * 1 :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 2 * δ := mul_one _
        have hdiv : Δ / (M : ℝ) ^ 3 ≤ X := le_trans (div_le_self hΔ0 hM3) hΔX
        have h1 : gamma0 * (2 * δ * (b - a + (d - c) - 2 * δ)) * (Δ / (M : ℝ) ^ 3) ≤
            gamma0 * (2 * δ) * X := by
          have := mul_le_mul_of_nonneg_left hfac1 gamma0_pos.le
          exact mul_le_mul this hdiv (div_nonneg hΔ0 (by positivity)) (by have := gamma0_pos; positivity)
        have h2 : gamma0 * (2 * δ) * X = 2 * gamma0 * (δ * X) := by ring
        rw [h2, hδX] at h1
        have hgX_nn : 0 ≤ gamma0 * X ^ ((35 : ℝ) / 36) := by have := gamma0_pos; positivity
        have hM3_g : gamma0 * X ^ ((35 : ℝ) / 36) ≤ gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by
          calc gamma0 * X ^ ((35 : ℝ) / 36) = (gamma0 * X ^ ((35 : ℝ) / 36)) * 1 := by ring
            _ ≤ (gamma0 * X ^ ((35 : ℝ) / 36)) * (M : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hM3 hgX_nn
            _ = gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by ring
        linarith
      have hmul_comm : (S_all.card : ℝ) * δ = δ * (S_all.card : ℝ) := by ring
      have hC0_nn : 0 ≤ C0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by positivity
      have hg_nn : 0 ≤ gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by have := gamma0_pos; positivity
      have hδ_Sall' : (gamma0 + C0) * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) =
          gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) + C0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) := by ring
      have hdiff : gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3 - (S_sec.card : ℝ) ≤
          (24 * 2060 ^ 3 + 1) * (C0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) +
          5 * (gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) := by
        have hEsm_le' : 24 * 2060 ^ 3 * C0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) =
            (24 * 2060 ^ 3) * (C0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) := by ring
        linarith only [hsum, hsm_lo, hEsm_le, hEsm_le', harea_diff, hδ_Sall, hδ_Sall', hmul_comm]
      have hC1 : (24 * 2060 ^ 3 + 1 : ℝ) ≤ 10 ^ 12 := by norm_num
      have hC2 : (5 : ℝ) ≤ 10 ^ 12 := by norm_num
      have h1 := mul_le_mul_of_nonneg_right hC1 hC0_nn
      have h2 := mul_le_mul_of_nonneg_right hC2 hg_nn
      have h3 : 0 ≤ (10 : ℝ) ^ 12 * ((M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) := by positivity
      have hC_exp : C * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) =
          10 ^ 12 * (C0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) +
          10 ^ 12 * (gamma0 * (M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) +
          10 ^ 12 * ((M : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) := by dsimp only [C]; ring
      linarith only [hdiff, h1, h2, h3, hC_exp]
  exact abs_sub_le_iff.mpr ⟨h_upper, h_lower⟩

/-! ## Section 3: Exact Euler Product for `cubicUnitResidues` & CRT Mod-`(M * t)` Count -/

set_option maxHeartbeats 800000 in
/-- Exact Euler product formula for `(cubicUnitResidues M).card / M^3`, proved via
    uniqueness of limits comparing `sum_rayGrossenchar_trivial_main_polyM` and
    `typeI_ideal_count_B_all` inclusion-exclusion over `M.primeFactors.biUnion canonPrimesOver`. -/
theorem card_cubicUnitResidues_div_cube_eq {M : ℕ} (hM : 1 ≤ M) :
    ((cubicUnitResidues M).card : ℝ) / (M : ℝ) ^ 3 =
      ∏ p ∈ M.primeFactors, idealLocalSurvival p := by
  have hM0 : M ≠ 0 := by omega
  have hg_pos : 0 < gamma0 := gamma0_pos
  -- Limit 1: from `sum_rayGrossenchar_trivial_main_polyM`.
  have hlim1 : Tendsto (fun X : ℝ =>
      (((fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M)).card : ℝ) / X)
      atTop (nhds ((((cubicUnitResidues M).card : ℝ) / (M : ℝ) ^ 3) * gamma0)) := by
    obtain ⟨C_tr, hCtr_pos, hCtr⟩ := sum_rayGrossenchar_trivial_main_polyM
    have hpow : Tendsto (fun X : ℝ => C_tr * (M : ℝ) ^ 6 * X ^ (-((1 : ℝ) / 3))) atTop (nhds 0) := by
      have h1 : Tendsto (fun X : ℝ => X ^ (-((1 : ℝ) / 3))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      simpa using h1.const_mul (C_tr * (M : ℝ) ^ 6)
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine ⟨max X₁ 1, fun X hX => ?_⟩
    have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
    have hXpos : 0 < X := by linarith
    have hsum_eq : ∑ z ∈ fundDomainFinset X, rayGrossenchar (RayChar.trivial M) 0 0 z =
        ((((fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M)).card : ℝ) : ℂ) := by
      have hval_fu : (RayChar.trivial M).val CubicInt.fundUnit = 1 := by
        have hfu : CubicInt.fundUnit.norm.natAbs = 1 := by unfold CubicInt.fundUnit CubicInt.norm; norm_num
        have hcop : Nat.Coprime CubicInt.fundUnit.norm.natAbs M := by rw [hfu]; exact Nat.coprime_one_left M
        unfold RayChar.trivial; dsimp only; split_ifs; rfl
      have hth0 : thetaOf (RayChar.trivial M) = 0 := by unfold thetaOf; rw [hval_fu, Complex.arg_one]; simp
      rw [← Finset.sum_filter_add_sum_filter_not (fundDomainFinset X) (fun z => Nat.Coprime z.norm.natAbs M)]
      have h0 : ∑ z ∈ (fundDomainFinset X).filter (fun z => ¬ Nat.Coprime z.norm.natAbs M),
          rayGrossenchar (RayChar.trivial M) 0 0 z = 0 :=
        Finset.sum_eq_zero fun z hz => by
          unfold rayGrossenchar
          rw [(RayChar.trivial M).eq_zero_of_not_coprime z (Finset.mem_filter.mp hz).2, zero_mul]
      rw [h0, add_zero]
      have h1 : ∑ z ∈ (fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M),
          rayGrossenchar (RayChar.trivial M) 0 0 z =
          ∑ _z ∈ (fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M), (1 : ℂ) := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hdom := (mem_fundDomainFinset.mp (Finset.mem_filter.mp hz).1).1
        have hcop := (Finset.mem_filter.mp hz).2
        unfold rayGrossenchar
        have hv : (RayChar.trivial M).val z = 1 := by unfold RayChar.trivial; dsimp only; rw [if_pos hcop]
        rw [hv, one_mul, grossencharReal_eq_omegaGrossen hdom, Int.cast_zero, hth0, zero_add]
        unfold omegaGrossen; simp
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.ofReal_natCast]
    have hb := hCtr hM X hX1
    rw [hsum_eq] at hb
    unfold rayPrincipalResidue at hb
    have habs_le :
        |(((fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M)).card : ℝ) -
          (((cubicUnitResidues M).card : ℝ) / (M : ℝ) ^ 3 * gamma0) * X| ≤
        C_tr * (M : ℝ) ^ 6 * X ^ ((2 : ℝ) / 3) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hb
      exact hb
    rw [Real.dist_eq]
    have hdiv_eq :
        (((fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M)).card : ℝ) / X -
          ((cubicUnitResidues M).card : ℝ) / (M : ℝ) ^ 3 * gamma0 =
        ((((fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M)).card : ℝ) -
          (((cubicUnitResidues M).card : ℝ) / (M : ℝ) ^ 3 * gamma0) * X) / X := by
      field_simp [hXpos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hXpos]
    have hstep : C_tr * (M : ℝ) ^ 6 * X ^ ((2 : ℝ) / 3) / X = C_tr * (M : ℝ) ^ 6 * X ^ (-((1 : ℝ) / 3)) := by
      rw [mul_div_assoc]; congr 1
      calc X ^ ((2 : ℝ) / 3) / X = X ^ ((2 : ℝ) / 3) / X ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = X ^ (-((1 : ℝ) / 3)) := by rw [← Real.rpow_sub hXpos]; congr 1; norm_num
    have hlt := hX₁ X (le_trans (le_max_left _ _) hX)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    calc |(((fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M)).card : ℝ) -
            (((cubicUnitResidues M).card : ℝ) / (M : ℝ) ^ 3 * gamma0) * X| / X
        ≤ (C_tr * (M : ℝ) ^ 6 * X ^ ((2 : ℝ) / 3)) / X := div_le_div_of_nonneg_right habs_le hXpos.le
      _ = C_tr * (M : ℝ) ^ 6 * X ^ (-((1 : ℝ) / 3)) := hstep
      _ < ε := hlt
  -- Limit 2: from `typeI_ideal_count_B_all` inclusion-exclusion over `S_M = M.primeFactors.biUnion canonPrimesOver`.
  set S_M : Finset CubicInt := M.primeFactors.biUnion canonPrimesOver
  have hSM_cp : ∀ π ∈ S_M, isCanonPrime π := by
    intro π hπ
    obtain ⟨p, hp, hπp⟩ := Finset.mem_biUnion.mp hπ
    exact ((mem_canonPrimesOver_iff (Nat.prime_of_mem_primeFactors hp)).mp hπp).1
  have hprod_SM : (∏ π ∈ S_M, (1 - 1 / (π.norm.natAbs : ℝ))) =
      ∏ p ∈ M.primeFactors, idealLocalSurvival p := by
    unfold S_M idealLocalSurvival
    rw [Finset.prod_biUnion]
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h1 h2
    have hcp := ((mem_canonPrimesOver_iff (Nat.prime_of_mem_primeFactors hp₁)).mp h1).1
    obtain ⟨p₀, _, huniq⟩ := mem_canonPrimesOver_unique hcp
    have hp1_eq := huniq p₁ ⟨Nat.prime_of_mem_primeFactors hp₁, h1⟩
    have hp2_eq := huniq p₂ ⟨Nat.prime_of_mem_primeFactors hp₂, h2⟩
    exact hne (hp1_eq.trans hp2_eq.symm)
  have hlim2 : Tendsto (fun X : ℝ =>
      (((fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M)).card : ℝ) / X)
      atTop (nhds ((∏ p ∈ M.primeFactors, idealLocalSurvival p) * gamma0)) := by
    obtain ⟨C_I, hCI_pos, hCI⟩ := typeI_ideal_count_B_all
    have hpow : Tendsto (fun X : ℝ => (2 : ℝ) ^ S_M.card * C_I * X ^ (-((1 : ℝ) / 3))) atTop (nhds 0) := by
      have h1 : Tendsto (fun X : ℝ => X ^ (-((1 : ℝ) / 3))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      simpa using h1.const_mul ((2 : ℝ) ^ S_M.card * C_I)
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine ⟨max X₁ 1, fun X hX => ?_⟩
    have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
    have hXpos : 0 < X := by linarith
    have hcop_eq : (fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M) =
        (fundDomainFinset X).filter (fun z => ∀ π ∈ S_M, ¬ π ∣ z) := by
      ext z; simp only [Finset.mem_filter]; refine and_congr_right fun hz => ?_
      have hne : z ≠ 0 := ne_zero_of_inFundDomain (mem_fundDomainFinset.mp hz).1
      rw [Nat.coprime_iff_gcd_eq_one]
      constructor
      · intro hgcd π hπ hπz
        obtain ⟨p, hp, hπp⟩ := Finset.mem_biUnion.mp hπ
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hp_dvd_z : p ∣ z.norm.natAbs :=
          (prime_dvd_norm_natAbs_iff hp_pr hne).mpr ⟨π, hπp, hπz⟩
        have hp_dvd_M : p ∣ M := Nat.dvd_of_mem_primeFactors hp
        have hp1 : p ∣ 1 := hgcd ▸ Nat.dvd_gcd hp_dvd_z hp_dvd_M
        exact hp_pr.not_dvd_one hp1
      · intro hno
        by_contra hne1
        obtain ⟨p, hp_pr, hpg⟩ := Nat.exists_prime_and_dvd hne1
        have hpz : p ∣ z.norm.natAbs := dvd_trans hpg (Nat.gcd_dvd_left _ _)
        have hpM : p ∣ M := dvd_trans hpg (Nat.gcd_dvd_right _ _)
        obtain ⟨π, hπp, hπz⟩ := (prime_dvd_norm_natAbs_iff hp_pr hne).mp hpz
        exact hno π (Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp_pr, hpM, hM0⟩, hπp⟩) hπz
    have hincl : (((fundDomainFinset X).filter (fun z => ∀ π ∈ S_M, ¬ π ∣ z)).card : ℝ) =
        ∑ T ∈ S_M.powerset, (-1 : ℝ) ^ T.card *
          (((fundDomainFinset X).filter (fun z => (∏ π ∈ T, π) ∣ z)).card : ℝ) := by
      have hind : ∀ z ∈ fundDomainFinset X,
          (if ∀ π ∈ S_M, ¬ π ∣ z then (1 : ℝ) else 0) =
            ∑ T ∈ S_M.powerset, (-1 : ℝ) ^ T.card * (if (∏ π ∈ T, π) ∣ z then (1 : ℝ) else 0) := by
        intro z _
        set D := S_M.filter (fun π => π ∣ z)
        have hT_dvd : ∀ T ⊆ S_M, ((∏ π ∈ T, π) ∣ z ↔ ∀ π ∈ T, π ∣ z) := by
          intro T hT
          induction T using Finset.induction_on with
          | empty => simp
          | insert q s hqs ih =>
            have hq_cp := hSM_cp q (hT (Finset.mem_insert_self q s))
            have hs_sub : s ⊆ S_M := Finset.Subset.trans (Finset.subset_insert q s) hT
            rw [Finset.prod_insert hqs]
            have hmul : q * (∏ π ∈ s, π) ∣ z ↔ q ∣ z ∧ (∏ π ∈ s, π) ∣ z := by
              constructor
              · intro h; exact ⟨dvd_trans (dvd_mul_right q _) h, dvd_trans (dvd_mul_left _ q) h⟩
              · rintro ⟨hqz, hsz⟩
                rcases hqz with ⟨k, rfl⟩
                have hcop_qs : ∀ π ∈ s, ¬ Associated q π := fun π hπ hass => by
                  have hπ_cp := hSM_cp π (hs_sub hπ)
                  have heq := canonRep_eq_of_associated hass
                  rw [canonRep_eq_self_of_inFundDomain hq_cp.1,
                      canonRep_eq_self_of_inFundDomain hπ_cp.1] at heq
                  exact hqs (heq ▸ hπ)
                have hprod_dvd_k : (∏ π ∈ s, π) ∣ k := by
                  have hstep : ∀ U : Finset CubicInt, ∀ k0 : CubicInt,
                      (∀ π ∈ U, isCanonPrime π ∧ ¬ Associated q π) →
                      (∏ π ∈ U, π) ∣ q * k0 → (∏ π ∈ U, π) ∣ k0 := by
                    intro U
                    induction U using Finset.induction_on with
                    | empty => intros; simp
                    | insert a t hat iht =>
                      intro k0 hU hdvd
                      rw [Finset.prod_insert hat] at hdvd ⊢
                      have ha_cp := (hU a (Finset.mem_insert_self a t)).1
                      have ha_nass := (hU a (Finset.mem_insert_self a t)).2
                      have ha_dvd_qk : a ∣ q * k0 := dvd_trans (dvd_mul_right a _) hdvd
                      have ha_dvd_k : a ∣ k0 := by
                        rcases ha_cp.2.dvd_or_dvd ha_dvd_qk with haq | hak
                        · exfalso
                          rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mpr hq_cp.2).dvd_iff.mp haq with hu | hass
                          · exact ha_cp.2.not_isUnit hu
                          · exact ha_nass hass
                        · exact hak
                      rcases ha_dvd_k with ⟨k', rfl⟩
                      have hdvd' : (∏ π ∈ t, π) ∣ q * k' := by
                        have hrearr : a * (∏ π ∈ t, π) ∣ a * (q * k') := by
                          simpa [mul_left_comm, mul_assoc] using hdvd
                        exact (mul_dvd_mul_iff_left (ne_zero_of_inFundDomain ha_cp.1)).mp hrearr
                      have ht_dvd_k' := iht k' (fun π hπ => hU π (Finset.mem_insert_of_mem hπ)) hdvd'
                      exact mul_dvd_mul_left a ht_dvd_k'
                  exact hstep s k (fun π hπ => ⟨hSM_cp π (hs_sub hπ), hcop_qs π hπ⟩) hsz
                exact mul_dvd_mul_left q hprod_dvd_k
            rw [hmul, ih hs_sub]
            simp only [Finset.mem_insert, forall_eq_or_imp]
        have hsum_D : ∑ T ∈ S_M.powerset, (-1 : ℝ) ^ T.card * (if (∏ π ∈ T, π) ∣ z then (1 : ℝ) else 0) =
            ∑ T ∈ D.powerset, (-1 : ℝ) ^ T.card := by
          rw [← Finset.sum_subset (Finset.powerset_mono.mpr (Finset.filter_subset (fun π => π ∣ z) S_M))]
          · refine Finset.sum_congr rfl fun T hT => ?_
            have hTD := Finset.mem_powerset.mp hT
            have hTS : T ⊆ S_M := fun π hπ => (Finset.mem_filter.mp (hTD hπ)).1
            rw [if_pos ((hT_dvd T hTS).mpr fun π hπ => (Finset.mem_filter.mp (hTD hπ)).2), mul_one]
          · intro T hTS hnotD
            have hSub := Finset.mem_powerset.mp hTS
            have hndvd : ¬ (∏ π ∈ T, π) ∣ z := by
              intro hdvd; apply hnotD; rw [Finset.mem_powerset]; intro π hπ
              exact Finset.mem_filter.mpr ⟨hSub hπ, (hT_dvd T hSub).mp hdvd π hπ⟩
            rw [if_neg hndvd, mul_zero]
        rw [hsum_D]
        have hbinom : ∑ T ∈ D.powerset, (-1 : ℝ) ^ T.card = ((-1 : ℝ) + 1) ^ D.card := by
          have := Finset.prod_add (fun _ : CubicInt => (-1 : ℝ)) (fun _ : CubicInt => (1 : ℝ)) D
          simp only [Finset.prod_const, one_pow, mul_one] at this; exact this.symm
        rw [hbinom, neg_add_cancel]
        by_cases hD : D = ∅
        · have hall : ∀ π ∈ S_M, ¬ π ∣ z := fun π hπ hdvd => by
            have : π ∈ D := Finset.mem_filter.mpr ⟨hπ, hdvd⟩
            rw [hD] at this; exact Finset.notMem_empty π this
          rw [hD, Finset.card_empty, pow_zero, if_pos hall]
        · obtain ⟨π, hπ⟩ := Finset.nonempty_iff_ne_empty.mpr hD
          have hnot : ¬ ∀ π ∈ S_M, ¬ π ∣ z := fun hall =>
            hall π (Finset.mem_filter.mp hπ).1 (Finset.mem_filter.mp hπ).2
          rw [if_neg hnot, zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hD))]
      calc (((fundDomainFinset X).filter (fun z => ∀ π ∈ S_M, ¬ π ∣ z)).card : ℝ)
          = ∑ z ∈ fundDomainFinset X, (if ∀ π ∈ S_M, ¬ π ∣ z then (1 : ℝ) else 0) := by
              rw [Finset.sum_boole, Finset.filter_congr_decidable]
        _ = ∑ z ∈ fundDomainFinset X, ∑ T ∈ S_M.powerset,
              (-1 : ℝ) ^ T.card * (if (∏ π ∈ T, π) ∣ z then (1 : ℝ) else 0) := Finset.sum_congr rfl hind
        _ = ∑ T ∈ S_M.powerset, ∑ z ∈ fundDomainFinset X,
              (-1 : ℝ) ^ T.card * (if (∏ π ∈ T, π) ∣ z then (1 : ℝ) else 0) := Finset.sum_comm
        _ = ∑ T ∈ S_M.powerset, (-1 : ℝ) ^ T.card *
              (((fundDomainFinset X).filter (fun z => (∏ π ∈ T, π) ∣ z)).card : ℝ) := by
              refine Finset.sum_congr rfl fun T _ => by
                rw [← Finset.mul_sum, Finset.sum_boole, Finset.filter_congr_decidable]
    have hmain_exp : (∏ π ∈ S_M, (1 - 1 / (π.norm.natAbs : ℝ))) * gamma0 * X =
        ∑ T ∈ S_M.powerset, (-1 : ℝ) ^ T.card *
          (gamma0 * X / (((∏ π ∈ T, π).norm.natAbs : ℕ) : ℝ)) := by
      have hpow_exp : ∏ π ∈ S_M, (1 - 1 / (π.norm.natAbs : ℝ)) =
          ∑ T ∈ S_M.powerset, (-1 : ℝ) ^ T.card * (∏ π ∈ T, (1 / (π.norm.natAbs : ℝ))) := by
        have h := Finset.prod_add (fun π : CubicInt => -(1 / (π.norm.natAbs : ℝ))) (fun _ => (1 : ℝ)) S_M
        have hl : ∏ π ∈ S_M, (-(1 / (π.norm.natAbs : ℝ)) + 1) = ∏ π ∈ S_M, (1 - 1 / (π.norm.natAbs : ℝ)) :=
          Finset.prod_congr rfl fun _ _ => by ring
        rw [← hl, h]
        refine Finset.sum_congr rfl fun T _ => ?_
        simp only [Finset.prod_const_one, mul_one]
        rw [show (∏ π ∈ T, -(1 / (π.norm.natAbs : ℝ))) = ∏ π ∈ T, ((-1 : ℝ) * (1 / (π.norm.natAbs : ℝ))) from
          Finset.prod_congr rfl fun _ _ => by ring, Finset.prod_mul_distrib, Finset.prod_const]
      rw [hpow_exp, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hnorm_prod : (((∏ π ∈ T, π).norm.natAbs : ℕ) : ℝ) = ∏ π ∈ T, (π.norm.natAbs : ℝ) := by
        have hnat : ∀ U : Finset CubicInt, (∏ π ∈ U, π).norm.natAbs = ∏ π ∈ U, π.norm.natAbs := by
          intro U
          induction U using Finset.induction_on with
          | empty => simp [CubicInt.norm_one]
          | insert a s has ih => rw [Finset.prod_insert has, Finset.prod_insert has, CubicInt.norm_mul, Int.natAbs_mul, ih]
        rw [hnat T, Nat.cast_prod]
      rw [hnorm_prod, Finset.prod_div_distrib, Finset.prod_const_one]; ring
    have habs_le :
        |(((fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M)).card : ℝ) -
          (∏ p ∈ M.primeFactors, idealLocalSurvival p) * gamma0 * X| ≤
        (2 : ℝ) ^ S_M.card * C_I * X ^ ((2 : ℝ) / 3) := by
      rw [hcop_eq, hincl, ← hprod_SM, hmain_exp, ← Finset.sum_sub_distrib]
      calc |∑ T ∈ S_M.powerset, ((-1 : ℝ) ^ T.card *
              (((fundDomainFinset X).filter (fun z => (∏ π ∈ T, π) ∣ z)).card : ℝ) -
              (-1 : ℝ) ^ T.card * (gamma0 * X / (((∏ π ∈ T, π).norm.natAbs : ℕ) : ℝ)))|
          ≤ ∑ T ∈ S_M.powerset, |(((fundDomainFinset X).filter (fun z => (∏ π ∈ T, π) ∣ z)).card : ℝ) -
              gamma0 * X / (((∏ π ∈ T, π).norm.natAbs : ℕ) : ℝ)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T _ => ?_)
            rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ ≤ ∑ _T ∈ S_M.powerset, C_I * X ^ ((2 : ℝ) / 3) := by
            refine Finset.sum_le_sum fun T hT => ?_
            have hT_sub := Finset.mem_powerset.mp hT
            have hne : (∏ π ∈ T, π) ≠ 0 := by
              rw [Finset.prod_ne_zero_iff]
              exact fun π hπ => ne_zero_of_inFundDomain (hSM_cp π (hT_sub hπ)).1
            have h1 := hCI (∏ π ∈ T, π) hne X hXpos
            have hnorm_ge1 : (1 : ℝ) ≤ (((∏ π ∈ T, π).norm.natAbs : ℕ) : ℝ) := by
              exact_mod_cast Int.natAbs_pos.mpr (mt (CubicInt.norm_eq_zero_iff _).mp hne)
            have hdiv_le : X / (((∏ π ∈ T, π).norm.natAbs : ℕ) : ℝ) ≤ X := div_le_self hXpos.le hnorm_ge1
            exact h1.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hdiv_le (by norm_num)) hCI_pos.le)
        _ = (2 : ℝ) ^ S_M.card * C_I * X ^ ((2 : ℝ) / 3) := by
            rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    rw [Real.dist_eq]
    have hdiv_eq :
        (((fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M)).card : ℝ) / X -
          (∏ p ∈ M.primeFactors, idealLocalSurvival p) * gamma0 =
        ((((fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M)).card : ℝ) -
          (∏ p ∈ M.primeFactors, idealLocalSurvival p) * gamma0 * X) / X := by
      field_simp [hXpos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hXpos]
    have hstep : (2 : ℝ) ^ S_M.card * C_I * X ^ ((2 : ℝ) / 3) / X =
        (2 : ℝ) ^ S_M.card * C_I * X ^ (-((1 : ℝ) / 3)) := by
      rw [mul_div_assoc]; congr 1
      calc X ^ ((2 : ℝ) / 3) / X = X ^ ((2 : ℝ) / 3) / X ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = X ^ (-((1 : ℝ) / 3)) := by rw [← Real.rpow_sub hXpos]; congr 1; norm_num
    have hlt := hX₁ X (le_trans (le_max_left _ _) hX)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    calc _ ≤ ((2 : ℝ) ^ S_M.card * C_I * X ^ ((2 : ℝ) / 3)) / X := div_le_div_of_nonneg_right habs_le hXpos.le
      _ = (2 : ℝ) ^ S_M.card * C_I * X ^ (-((1 : ℝ) / 3)) := hstep
      _ < ε := hlt
  have heq := tendsto_nhds_unique hlim1 hlim2
  exact mul_right_cancel₀ hg_pos.ne' heq

/-- CRT bijection on `cubicResidueFinset (M * t)` for coprime `M, t >= 1`. -/
lemma card_cubicResidue_congr_dvd_eq {M t : ℕ} (hM : 1 ≤ M) (ht : 1 ≤ t)
    (ht_sqf : Squarefree t) (hcop : Nat.Coprime M t) {r : CubicInt} (hr : r ∈ cubicResidueFinset M) :
    (((cubicResidueFinset (M * t)).filter (fun r' => cubicCongr M r' r ∧ t ∣ r'.norm.natAbs)).card : ℝ) =
      (t : ℝ) ^ 3 * idealTypeIDensityMul t := by
  -- Step 1: Biject onto `{s ∈ cubicResidueFinset t : t ∣ s.norm.natAbs}` via CRT on each coordinate.
  have hbij_Mt :
      ((cubicResidueFinset (M * t)).filter (fun r' => cubicCongr M r' r ∧ t ∣ r'.norm.natAbs)).card =
      ((cubicResidueFinset t).filter (fun s => t ∣ s.norm.natAbs)).card := by
    refine Finset.card_bij (fun r' _ => cubicMod t r') ?_ ?_ ?_
    · intro r' hr'
      have ⟨_, _, htdvd⟩ := Finset.mem_filter.mp hr'
      refine Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset ht r', ?_⟩
      have hdvd := cubicCongr_norm_dvd (cubicCongr_cubicMod (M := t) r')
      have htZ : (t : ℤ) ∣ r'.norm := Int.natCast_dvd.mpr htdvd
      have hmodZ : (t : ℤ) ∣ (cubicMod t r').norm := by
        have := dvd_sub htZ hdvd; simpa using this
      exact Int.natCast_dvd.mp hmodZ
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := Finset.mem_filter.mp hr₁
      have h2 := Finset.mem_filter.mp hr₂
      have hcM : cubicCongr M r₁ r₂ := cubicCongr_trans h1.2.1 (cubicCongr_symm h2.2.1)
      have hcT : cubicCongr t r₁ r₂ :=
        cubicCongr_trans (cubicCongr_cubicMod (M := t) r₁)
          (heq ▸ cubicCongr_symm (cubicCongr_cubicMod (M := t) r₂))
      have hcMt : cubicCongr (M * t) r₁ r₂ := by
        have hcopZ : IsCoprime (M : ℤ) (t : ℤ) := by exact_mod_cast hcop.isCoprime
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.cast_mul]; exact hcopZ.mul_dvd hcM.1 hcT.1
        · rw [Nat.cast_mul]; exact hcopZ.mul_dvd hcM.2.1 hcT.2.1
        · rw [Nat.cast_mul]; exact hcopZ.mul_dvd hcM.2.2 hcT.2.2
      exact cubicMod_eq_of_cubicCongr h1.1 h2.1 hcMt
    · intro s hs
      have ⟨hs_mem, hs_dvd⟩ := Finset.mem_filter.mp hs
      have hcrt1d : ∀ (a b : ℤ), ∃ x : ℤ, 0 ≤ x ∧ x < ((M * t : ℕ) : ℤ) ∧
          (M : ℤ) ∣ x - a ∧ (t : ℤ) ∣ x - b := by
        intro a b
        have hbez := Nat.gcd_eq_gcd_ab M t
        rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
        set y : ℤ := a * (t : ℤ) * Nat.gcdB M t + b * (M : ℤ) * Nat.gcdA M t
        set x : ℤ := y % ((M * t : ℕ) : ℤ)
        have hMt_pos : (0 : ℤ) < ((M * t : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hM ht
        refine ⟨x, Int.emod_nonneg _ hMt_pos.ne', Int.emod_lt_of_pos _ hMt_pos, ?_, ?_⟩
        · have h1 : (M : ℤ) ∣ x - y := by
            have hd : ((M * t : ℕ) : ℤ) ∣ y - x := ⟨y / ((M * t : ℕ) : ℤ), by
              dsimp only [x]; linarith [Int.mul_ediv_add_emod y ((M * t : ℕ) : ℤ)]⟩
            have hd' : (M : ℤ) ∣ y - x := dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) hd
            simpa [neg_sub] using dvd_neg.mpr hd'
          have h2 : (M : ℤ) ∣ y - a := by
            have hid : y - a = (M : ℤ) * (b * Nat.gcdA M t - a * Nat.gcdA M t) := by
              dsimp only [y]; linear_combination a * hbez.symm
            exact ⟨_, hid⟩
          simpa [sub_add_sub_cancel] using dvd_add h1 h2
        · have h1 : (t : ℤ) ∣ x - y := by
            have hd : ((M * t : ℕ) : ℤ) ∣ y - x := ⟨y / ((M * t : ℕ) : ℤ), by
              dsimp only [x]; linarith [Int.mul_ediv_add_emod y ((M * t : ℕ) : ℤ)]⟩
            have hd' : (t : ℤ) ∣ y - x := dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) hd
            simpa [neg_sub] using dvd_neg.mpr hd'
          have h2 : (t : ℤ) ∣ y - b := by
            have hid : y - b = (t : ℤ) * (a * Nat.gcdB M t - b * Nat.gcdB M t) := by
              dsimp only [y]; linear_combination b * hbez.symm
            exact ⟨_, hid⟩
          simpa [sub_add_sub_cancel] using dvd_add h1 h2
      obtain ⟨xa, hxa0, hxaMt, hxaM, hxaT⟩ := hcrt1d r.a s.a
      obtain ⟨xb, hxb0, hxbMt, hxbM, hxbT⟩ := hcrt1d r.b s.b
      obtain ⟨xc, hxc0, hxcMt, hxcM, hxcT⟩ := hcrt1d r.c s.c
      let r' : CubicInt := ⟨xa, xb, xc⟩
      have hr'_mem : r' ∈ cubicResidueFinset (M * t) :=
        mem_cubicResidueFinset_iff.mpr ⟨⟨hxa0, hxaMt⟩, ⟨hxb0, hxbMt⟩, ⟨hxc0, hxcMt⟩⟩
      have hr'_cM : cubicCongr M r' r := ⟨hxaM, hxbM, hxcM⟩
      have hr'_cT : cubicCongr t r' s := ⟨hxaT, hxbT, hxcT⟩
      have hr'_dvd : t ∣ r'.norm.natAbs := by
        have hd := cubicCongr_norm_dvd hr'_cT
        have hsZ : (t : ℤ) ∣ s.norm := Int.natCast_dvd.mpr hs_dvd
        have h1 : (t : ℤ) ∣ r'.norm := by have := dvd_add hd hsZ; simpa using this
        exact Int.natCast_dvd.mp h1
      refine ⟨r', Finset.mem_filter.mpr ⟨hr'_mem, hr'_cM, hr'_dvd⟩, ?_⟩
      exact cubicMod_eq_of_cubicCongr (cubicMod_mem_cubicResidueFinset ht r') hs_mem
        (cubicCongr_trans (cubicCongr_symm (cubicCongr_cubicMod (M := t) r')) hr'_cT)
  rw [hbij_Mt]
  -- Step 2: Multiplicativity of `f(t) = #{s ∈ cubicResidueFinset t : t ∣ s.norm.natAbs}` on squarefree `t`.
  have hcard_all : ∀ k : ℕ, (cubicResidueFinset k).card = k ^ 3 := by
    intro k
    unfold cubicResidueFinset
    rw [Finset.card_image_of_injective]
    · simp [Finset.card_product]; ring
    · intro ⟨⟨a1, b1⟩, c1⟩ ⟨⟨a2, b2⟩, c2⟩ h
      have h' := CubicInt.ext_iff.mp h
      dsimp only at h'
      have ha : a1 = a2 := by exact_mod_cast h'.1
      have hb : b1 = b2 := by exact_mod_cast h'.2.1
      have hc : c1 = c2 := by exact_mod_cast h'.2.2
      simp [ha, hb, hc]
  have hprime : ∀ p : ℕ, p.Prime →
      (((cubicResidueFinset p).filter (fun s => p ∣ s.norm.natAbs)).card : ℝ) =
        (p : ℝ) ^ 3 * idealTypeIDensity p := by
    intro p hp
    have hsplit : ((cubicResidueFinset p).filter (fun s => p ∣ s.norm.natAbs)).card +
        (cubicUnitResidues p).card = p ^ 3 := by
      rw [← hcard_all p]
      have heq : cubicUnitResidues p = (cubicResidueFinset p).filter (fun s => ¬ p ∣ s.norm.natAbs) := by
        ext s; simp only [cubicUnitResidues, Finset.mem_filter]
        exact and_congr_right fun _ => Nat.coprime_comm.trans hp.coprime_iff_not_dvd
      rw [heq]
      exact Finset.card_filter_add_card_filter_not _
    have hunit := card_cubicUnitResidues_div_cube_eq hp.one_le
    rw [hp.primeFactors, Finset.prod_singleton] at hunit
    have hp3 : (0 : ℝ) < (p : ℝ) ^ 3 := by exact_mod_cast pow_pos hp.pos 3
    have hunit' : ((cubicUnitResidues p).card : ℝ) = (p : ℝ) ^ 3 * idealLocalSurvival p := by
      rw [mul_comm]; exact (div_eq_iff hp3.ne').mp hunit
    have hsplitR : (((cubicResidueFinset p).filter (fun s => p ∣ s.norm.natAbs)).card : ℝ) +
        ((cubicUnitResidues p).card : ℝ) = (p : ℝ) ^ 3 := by exact_mod_cast hsplit
    unfold idealTypeIDensity; linarith
  have hmul : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → Nat.Coprime u v →
      ((cubicResidueFinset (u * v)).filter (fun s => u * v ∣ s.norm.natAbs)).card =
      ((cubicResidueFinset u).filter (fun s => u ∣ s.norm.natAbs)).card *
      ((cubicResidueFinset v).filter (fun s => v ∣ s.norm.natAbs)).card := by
    intro u v hu hv huv
    rw [← Finset.card_product]
    refine Finset.card_bij (fun s _ => (cubicMod u s, cubicMod v s)) ?_ ?_ ?_
    · intro s hs
      have ⟨_, hdvd⟩ := Finset.mem_filter.mp hs
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hu s, ?_⟩,
        Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hv s, ?_⟩⟩
      · have hd1 := cubicCongr_norm_dvd (cubicCongr_cubicMod (M := u) s)
        have hsu : (u : ℤ) ∣ s.norm := Int.natCast_dvd.mpr (dvd_trans (dvd_mul_right u v) hdvd)
        exact Int.natCast_dvd.mp (by have := dvd_sub hsu hd1; simpa using this)
      · have hd1 := cubicCongr_norm_dvd (cubicCongr_cubicMod (M := v) s)
        have hsv : (v : ℤ) ∣ s.norm := Int.natCast_dvd.mpr (dvd_trans (dvd_mul_left v u) hdvd)
        exact Int.natCast_dvd.mp (by have := dvd_sub hsv hd1; simpa using this)
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := (Finset.mem_filter.mp hs₁).1
      have h2 := (Finset.mem_filter.mp hs₂).1
      have hcu : cubicCongr u s₁ s₂ := by
        have h1eq : cubicMod u s₁ = cubicMod u s₂ := congrArg Prod.fst heq
        exact cubicCongr_trans (cubicCongr_cubicMod (M := u) s₁)
          (by rw [h1eq]; exact cubicCongr_symm (cubicCongr_cubicMod (M := u) s₂))
      have hcv : cubicCongr v s₁ s₂ := by
        have h2eq : cubicMod v s₁ = cubicMod v s₂ := congrArg Prod.snd heq
        exact cubicCongr_trans (cubicCongr_cubicMod (M := v) s₁)
          (by rw [h2eq]; exact cubicCongr_symm (cubicCongr_cubicMod (M := v) s₂))
      have huvZ : IsCoprime (u : ℤ) (v : ℤ) := by exact_mod_cast huv.isCoprime
      exact cubicMod_eq_of_cubicCongr h1 h2
        ⟨by rw [Nat.cast_mul]; exact huvZ.mul_dvd hcu.1 hcv.1,
         by rw [Nat.cast_mul]; exact huvZ.mul_dvd hcu.2.1 hcv.2.1,
         by rw [Nat.cast_mul]; exact huvZ.mul_dvd hcu.2.2 hcv.2.2⟩
    · intro ⟨su, sv⟩ hsuv
      obtain ⟨hsu, hsv⟩ := Finset.mem_product.mp hsuv
      have ⟨hsu_m, hsu_d⟩ := Finset.mem_filter.mp hsu
      have ⟨hsv_m, hsv_d⟩ := Finset.mem_filter.mp hsv
      have hcrt1d : ∀ (a b : ℤ), ∃ x : ℤ, 0 ≤ x ∧ x < ((u * v : ℕ) : ℤ) ∧
          (u : ℤ) ∣ x - a ∧ (v : ℤ) ∣ x - b := by
        intro a b
        have hbez := Nat.gcd_eq_gcd_ab u v
        rw [huv.gcd_eq_one, Nat.cast_one] at hbez
        set y : ℤ := a * (v : ℤ) * Nat.gcdB u v + b * (u : ℤ) * Nat.gcdA u v
        set x : ℤ := y % ((u * v : ℕ) : ℤ)
        have huv_pos : (0 : ℤ) < ((u * v : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hu hv
        refine ⟨x, Int.emod_nonneg _ huv_pos.ne', Int.emod_lt_of_pos _ huv_pos, ?_, ?_⟩
        · have h1 : (u : ℤ) ∣ x - y := by
            have hd : ((u * v : ℕ) : ℤ) ∣ y - x := ⟨y / ((u * v : ℕ) : ℤ), by
              dsimp only [x]; linarith [Int.mul_ediv_add_emod y ((u * v : ℕ) : ℤ)]⟩
            simpa [neg_sub] using dvd_neg.mpr (dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) hd)
          have h2 : (u : ℤ) ∣ y - a := ⟨b * Nat.gcdA u v - a * Nat.gcdA u v, by
            dsimp only [y]; linear_combination a * hbez.symm⟩
          simpa [sub_add_sub_cancel] using dvd_add h1 h2
        · have h1 : (v : ℤ) ∣ x - y := by
            have hd : ((u * v : ℕ) : ℤ) ∣ y - x := ⟨y / ((u * v : ℕ) : ℤ), by
              dsimp only [x]; linarith [Int.mul_ediv_add_emod y ((u * v : ℕ) : ℤ)]⟩
            simpa [neg_sub] using dvd_neg.mpr (dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) hd)
          have h2 : (v : ℤ) ∣ y - b := ⟨a * Nat.gcdB u v - b * Nat.gcdB u v, by
            dsimp only [y]; linear_combination b * hbez.symm⟩
          simpa [sub_add_sub_cancel] using dvd_add h1 h2
      obtain ⟨xa, hxa0, hxaM, hxau, hxav⟩ := hcrt1d su.a sv.a
      obtain ⟨xb, hxb0, hxbM, hxbu, hxbv⟩ := hcrt1d su.b sv.b
      obtain ⟨xc, hxc0, hxcM, hxcu, hxcv⟩ := hcrt1d su.c sv.c
      let s : CubicInt := ⟨xa, xb, xc⟩
      have hsm : s ∈ cubicResidueFinset (u * v) :=
        mem_cubicResidueFinset_iff.mpr ⟨⟨hxa0, hxaM⟩, ⟨hxb0, hxbM⟩, ⟨hxc0, hxcM⟩⟩
      have hcu : cubicCongr u s su := ⟨hxau, hxbu, hxcu⟩
      have hcv : cubicCongr v s sv := ⟨hxav, hxbv, hxcv⟩
      have hdu : u ∣ s.norm.natAbs :=
        Int.natCast_dvd.mp (by have := dvd_add (cubicCongr_norm_dvd hcu) (Int.natCast_dvd.mpr hsu_d); simpa using this)
      have hdv : v ∣ s.norm.natAbs :=
        Int.natCast_dvd.mp (by have := dvd_add (cubicCongr_norm_dvd hcv) (Int.natCast_dvd.mpr hsv_d); simpa using this)
      refine ⟨s, Finset.mem_filter.mpr ⟨hsm, huv.mul_dvd_of_dvd_of_dvd hdu hdv⟩, Prod.ext ?_ ?_⟩
      · exact cubicMod_eq_of_cubicCongr (cubicMod_mem_cubicResidueFinset hu s) hsu_m
          (cubicCongr_trans (cubicCongr_symm (cubicCongr_cubicMod (M := u) s)) hcu)
      · exact cubicMod_eq_of_cubicCongr (cubicMod_mem_cubicResidueFinset hv s) hsv_m
          (cubicCongr_trans (cubicCongr_symm (cubicCongr_cubicMod (M := v) s)) hcv)
  -- Induct over `t.primeFactors`.
  have hprod_t : ∏ p ∈ t.primeFactors, p = t := prod_primeFactors_eq_of_squarefree ht_sqf
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (((cubicResidueFinset (∏ p ∈ S, p)).filter (fun s => (∏ p ∈ S, p) ∣ s.norm.natAbs)).card : ℝ) =
        ((∏ p ∈ S, p : ℕ) : ℝ) ^ 3 * ∏ p ∈ S, idealTypeIDensity p := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty, Nat.cast_one, one_pow, mul_one, one_dvd, Finset.filter_true]
      exact_mod_cast hcard_all 1
    | insert q s hqs ih =>
      intro hS
      have hq := hS q (Finset.mem_insert_self q s)
      have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      have hcop_qs : Nat.Coprime q (∏ p ∈ s, p) :=
        Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes hq (hs p hp)).mpr (fun h => hqs (h ▸ hp))
      rw [Finset.prod_insert hqs, Finset.prod_insert hqs,
        hmul q (∏ p ∈ s, p) hq.one_le (prod_primes_pos hs) hcop_qs,
        Nat.cast_mul, hprime q hq, ih hs, Nat.cast_mul, mul_pow]
      ring
  have hres := hgen t.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [hprod_t] at hres
  exact hres

/-- Congruence-class + squarefree norm-divisibility count in a short Minkowski sector. -/
theorem sector_congr_dvd_count :
    ∃ C > 0, ∀ {M t : ℕ}, 1 ≤ M → 1 ≤ t → Squarefree t → Nat.Coprime M t →
      ∀ {r : CubicInt}, r ∈ cubicResidueFinset M →
      ∀ {X Δ a b c d : ℝ},
        16 ≤ X → 0 ≤ Δ → Δ ≤ X →
        0 ≤ a → a ≤ b → b ≤ 1 → b - a ≤ 1 / 2 →
        c ≤ d → d - c ≤ 1 / 2 →
        |(((sectorFundDomainIoc X Δ a b c d).filter
            (fun z => cubicCongr M z r ∧ t ∣ z.norm.natAbs)).card : ℝ) -
          (gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3) * idealTypeIDensityMul t| ≤
          C * (M : ℝ) ^ 3 * (t : ℝ) ^ 6 * X ^ ((35 : ℝ) / 36) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := sector_congr_count
  refine ⟨C0, hC0_pos, fun {M} {t} hM ht ht_sqf hcop {r} hr {X} {Δ} {a} {b} {c} {d}
    hX hΔ0 hΔX ha0 hab hb1 hba hcd hdc => ?_⟩
  set R_Mt := (cubicResidueFinset (M * t)).filter (fun r' => cubicCongr M r' r ∧ t ∣ r'.norm.natAbs)
  have hpart :
      (((sectorFundDomainIoc X Δ a b c d).filter
          (fun z => cubicCongr M z r ∧ t ∣ z.norm.natAbs)).card : ℝ) =
      ∑ r' ∈ R_Mt,
        (((sectorFundDomainIoc X Δ a b c d).filter (fun z => cubicCongr (M * t) z r')).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_biUnion]
    · congr 1; ext z
      simp only [Finset.mem_filter, Finset.mem_biUnion, R_Mt]
      constructor
      · rintro ⟨hz, hcM, htdvd⟩
        let r' := cubicMod (M * t) z
        have hr'_mem : r' ∈ cubicResidueFinset (M * t) :=
          cubicMod_mem_cubicResidueFinset (Nat.mul_pos hM ht) z
        have hczr' : cubicCongr (M * t) z r' := cubicCongr_cubicMod z
        have hr'M : cubicCongr M r' r :=
          cubicCongr_trans ⟨dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) (cubicCongr_symm hczr').1,
            dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) (cubicCongr_symm hczr').2.1,
            dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) (cubicCongr_symm hczr').2.2⟩ hcM
        have hr't : t ∣ r'.norm.natAbs := by
          have ht_dvd_Mt : (t : ℤ) ∣ ((M * t : ℕ) : ℤ) := by rw [Nat.cast_mul]; exact dvd_mul_left (t : ℤ) (M : ℤ)
          have hd : (t : ℤ) ∣ z.norm - r'.norm := dvd_trans ht_dvd_Mt (cubicCongr_norm_dvd hczr')
          have hzZ : (t : ℤ) ∣ z.norm := Int.natCast_dvd.mpr htdvd
          exact Int.natCast_dvd.mp (by have := dvd_sub hzZ hd; simpa using this)
        exact ⟨r', ⟨hr'_mem, hr'M, hr't⟩, hz, hczr'⟩
      · rintro ⟨r', ⟨_, hr'M, hr't⟩, hz, hczr'⟩
        refine ⟨hz, cubicCongr_trans
          ⟨dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) hczr'.1,
           dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) hczr'.2.1,
           dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) hczr'.2.2⟩ hr'M, ?_⟩
        have ht_dvd_Mt : (t : ℤ) ∣ ((M * t : ℕ) : ℤ) := by rw [Nat.cast_mul]; exact dvd_mul_left (t : ℤ) (M : ℤ)
        have hd : (t : ℤ) ∣ z.norm - r'.norm := dvd_trans ht_dvd_Mt (cubicCongr_norm_dvd hczr')
        have hr'Z : (t : ℤ) ∣ r'.norm := Int.natCast_dvd.mpr hr't
        exact Int.natCast_dvd.mp (by have := dvd_add hd hr'Z; simpa using this)
    · intro r₁ hr₁ r₂ hr₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      have hc1 := (Finset.mem_filter.mp hz₁).2
      have hc2 := (Finset.mem_filter.mp hz₂).2
      exact hne (cubicMod_eq_of_cubicCongr (Finset.mem_filter.mp hr₁).1 (Finset.mem_filter.mp hr₂).1
        (cubicCongr_trans (cubicCongr_symm hc1) hc2))
  have hR_card : (R_Mt.card : ℝ) = (t : ℝ) ^ 3 * idealTypeIDensityMul t :=
    card_cubicResidue_congr_dvd_eq hM ht ht_sqf hcop hr
  have hmain_eq :
      (gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3) * idealTypeIDensityMul t =
      ∑ _r' ∈ R_Mt, gamma0 * (b - a) * (d - c) * Δ / ((M * t : ℕ) : ℝ) ^ 3 := by
    rw [Finset.sum_const, nsmul_eq_mul, hR_card, Nat.cast_mul, mul_pow]
    have ht3 : (t : ℝ) ^ 3 ≠ 0 := by exact_mod_cast (pow_pos ht 3).ne'
    have hM3 : (M : ℝ) ^ 3 ≠ 0 := by exact_mod_cast (pow_pos hM 3).ne'
    field_simp [ht3, hM3]
  have hR_le : (R_Mt.card : ℝ) ≤ (t : ℝ) ^ 3 := by
    rw [hR_card]
    have hid_le1 : idealTypeIDensityMul t ≤ 1 := by
      unfold idealTypeIDensityMul
      have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∏ p ∈ S, idealTypeIDensity p ≤ 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => intros; simp
        | insert q s hqs ih =>
          intro hS
          have hq := hS q (Finset.mem_insert_self q s)
          have hq_nn := idealTypeIDensity_nonneg hq
          have hq_le1 : idealTypeIDensity q ≤ 1 := by unfold idealTypeIDensity; linarith [idealLocalSurvival_pos hq]
          have hs_nn : 0 ≤ ∏ p ∈ s, idealTypeIDensity p :=
            Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (hS p (Finset.mem_insert_of_mem hp))
          rw [Finset.prod_insert hqs]
          calc idealTypeIDensity q * ∏ p ∈ s, idealTypeIDensity p
              ≤ 1 * 1 := mul_le_mul hq_le1 (ih fun p hp => hS p (Finset.mem_insert_of_mem hp)) hs_nn zero_le_one
            _ = 1 := one_mul 1
      exact hgen t.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
    simpa using mul_le_mul_of_nonneg_left hid_le1 (show 0 ≤ (t : ℝ) ^ 3 by positivity)
  rw [hpart, hmain_eq, ← Finset.sum_sub_distrib]
  calc |∑ r' ∈ R_Mt, ((((sectorFundDomainIoc X Δ a b c d).filter (fun z => cubicCongr (M * t) z r')).card : ℝ) -
          gamma0 * (b - a) * (d - c) * Δ / ((M * t : ℕ) : ℝ) ^ 3)|
      ≤ ∑ r' ∈ R_Mt, |(((sectorFundDomainIoc X Δ a b c d).filter (fun z => cubicCongr (M * t) z r')).card : ℝ) -
          gamma0 * (b - a) * (d - c) * Δ / ((M * t : ℕ) : ℝ) ^ 3| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r' ∈ R_Mt, C0 * ((M * t : ℕ) : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36) :=
        Finset.sum_le_sum fun r' _ => hC0 (Nat.mul_pos hM ht) r' hX hΔ0 hΔX ha0 hab hb1 hba hcd hdc
    _ = (R_Mt.card : ℝ) * (C0 * ((M * t : ℕ) : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (t : ℝ) ^ 3 * (C0 * ((M * t : ℕ) : ℝ) ^ 3 * X ^ ((35 : ℝ) / 36)) :=
        mul_le_mul_of_nonneg_right hR_le (by positivity)
    _ = C0 * (M : ℝ) ^ 3 * (t : ℝ) ^ 6 * X ^ ((35 : ℝ) / 36) := by rw [Nat.cast_mul, mul_pow]; ring

/-! ## Section 4: Sector-Level `z_*`-Rough Fundamental Lemma (`z_* = ⌊exp((log X)^(1/4))⌋`) -/

/-- Smooth-model sifting cutoff `zStar X = ⌊exp((log X)^(1/4))⌋₊`. -/
def zStar (X : ℝ) : ℕ := ⌊Real.exp ((Real.log X) ^ ((1 : ℝ) / 4))⌋₊

lemma zStar_pos_of_ge {X : ℝ} (hX : 16 ≤ X) : 1 ≤ zStar X := by
  unfold zStar
  refine Nat.le_floor ?_
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hrp : 0 ≤ (Real.log X) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hlog _
  exact Real.one_le_exp hrp

set_option maxHeartbeats 1600000 in
/-- **Sector-Level `z_*`-Rough Brun Fundamental Lemma**:
    For every `A, D : ℕ`, there exist `C > 0` and `X₀ >= 16` such that uniformly over
    `X >= X₀`, `1 <= M <= (log X)^A`, `r ∈ cubicUnitResidues M`, `0 <= Δ <= X`, and short torus
    rectangles `[a, b] × [c, d]`, the count of `z_*`-rough canonical elements
    `z ∈ sectorFundDomainIoc X Δ a b c d` with `z ≡ r (mod M)` equals
      `(gamma0 * (b - a) * (d - c) * Δ / (cubicUnitResidues M).card) * ∏_{p < zStar X} idealLocalSurvival p`
    up to `C * (X / (log X)^D)`. -/
theorem sector_zstar_rough_asymptotic (A D : ℕ) :
    ∃ (C X₀ : ℝ), 0 < C ∧ 16 ≤ X₀ ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ {r : CubicInt}, r ∈ cubicUnitResidues M →
        ∀ {X Δ a b c d : ℝ},
          X₀ ≤ X → (M : ℝ) ≤ (Real.log X) ^ A →
          0 ≤ Δ → Δ ≤ X →
          0 ≤ a → a ≤ b → b ≤ 1 → b - a ≤ 1 / 2 →
          c ≤ d → d - c ≤ 1 / 2 →
          |((((sectorFundDomainIoc X Δ a b c d).filter (fun z =>
              cubicCongr M z r ∧
              ∀ p : ℕ, p.Prime → p < zStar X → ¬ p ∣ z.norm.natAbs)).card : ℝ) -
            (gamma0 * (b - a) * (d - c) * Δ / ((cubicUnitResidues M).card : ℝ)) *
              (∏ p ∈ (Finset.range (zStar X)).filter Nat.Prime, idealLocalSurvival p))| ≤
            C * (X / (Real.log X) ^ D) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := sector_congr_dvd_count
  -- Asymptotic decay limits in `u = Real.log X`.
  have hlim_M : Tendsto (fun X : ℝ => (Real.log X) ^ A / Real.exp ((Real.log X) ^ ((1 : ℝ) / 4)))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ (4 * A) / Real.exp t) atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * A)).congr fun t => by
        rw [Real.exp_neg, div_eq_mul_inv]
    have hcomp : Tendsto (fun X : ℝ => (Real.log X) ^ ((1 : ℝ) / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp Real.tendsto_log_atTop
    refine (h1.comp hcomp).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with X hX
    have hlog_nn : 0 ≤ Real.log X := by
      have := Real.log_le_log (Real.exp_pos 1) hX; rw [Real.log_exp] at this; linarith
    dsimp only [Function.comp]
    rw [← Real.rpow_natCast ((Real.log X) ^ ((1 : ℝ) / 4)) (4 * A), ← Real.rpow_mul hlog_nn,
      show ((1 : ℝ) / 4) * ((4 * A : ℕ) : ℝ) = (A : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hlim_rem : Tendsto (fun X : ℝ =>
      (Real.log X) ^ (3 * A + D) * Real.exp (22 * (Real.log X) ^ ((3 : ℝ) / 4)) /
        X ^ ((1 : ℝ) / 36)) atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => u ^ (3 * A + D) * Real.exp (-(u / 72))) atTop (nhds 0) := by
      have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (3 * A + D)).comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 72) tendsto_id)
      have hmul := h0.const_mul ((72 : ℝ) ^ (3 * A + D))
      rw [mul_zero] at hmul
      refine hmul.congr fun u => ?_
      dsimp only [Function.comp, id]
      rw [← mul_assoc, ← mul_pow, show (72 : ℝ) * (1 / 72 * u) = u by ring]
      congr 2; ring
    have hcomp := h1.comp Real.tendsto_log_atTop
    refine squeeze_zero' ?_ ?_ hcomp
    · filter_upwards [Filter.eventually_ge_atTop 16] with X hX
      have hlog_pos : 0 < Real.log X := Real.log_pos (by linarith)
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (Real.exp ((22 * 72 : ℝ) ^ (4 : ℕ) + 1))] with X hX
      have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
      have hu : (22 * 72 : ℝ) ^ (4 : ℕ) + 1 ≤ Real.log X := by
        have := Real.log_le_log (Real.exp_pos _) hX; rwa [Real.log_exp] at this
      set u : ℝ := Real.log X
      have hu_pos : 0 < u := by linarith
      have hu34 : 22 * u ^ ((3 : ℝ) / 4) ≤ u / 72 := by
        have h1 : (22 * 72 : ℝ) ≤ u ^ ((1 : ℝ) / 4) := by
          have hp4 : ((22 * 72 : ℝ) ^ (4 : ℕ)) ≤ u := by linarith
          have hpow := Real.rpow_le_rpow (by positivity) hp4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_natCast (22 * 72 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at hpow
          norm_num at hpow; linarith
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu_pos.le ((3 : ℝ) / 4))
        rw [← Real.rpow_add hu_pos, show (1 : ℝ) / 4 + 3 / 4 = 1 by norm_num, Real.rpow_one] at hmul
        linarith
      have hX36 : X ^ ((1 : ℝ) / 36) = Real.exp (u / 36) := by
        rw [Real.rpow_def_of_pos hXpos]; congr 1; dsimp [u]; ring
      dsimp only [Function.comp]
      rw [hX36, div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hlim_tail : Tendsto (fun X : ℝ =>
      (Real.log X) ^ D * Real.exp (-((1 : ℝ) / 2) * (Real.log X) ^ ((1 : ℝ) / 2))) atTop (nhds 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * D)).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop))
    have hmul := h0.const_mul ((2 : ℝ) ^ (2 * D))
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with X hX
    have hlog_nn : 0 ≤ Real.log X := by
      have := Real.log_le_log (Real.exp_pos 1) hX; rw [Real.log_exp] at this; linarith
    dsimp only [Function.comp]
    rw [← mul_assoc, ← mul_pow,
      show (2 : ℝ) * (1 / 2 * (Real.log X) ^ ((1 : ℝ) / 2)) = (Real.log X) ^ ((1 : ℝ) / 2) by ring,
      ← Real.rpow_natCast ((Real.log X) ^ ((1 : ℝ) / 2)) (2 * D), ← Real.rpow_mul hlog_nn,
      show ((1 : ℝ) / 2) * ((2 * D : ℕ) : ℝ) = (D : ℝ) by push_cast; ring, Real.rpow_natCast]
    congr 2; ring
  obtain ⟨X1, hX1⟩ := (Metric.tendsto_atTop.mp hlim_M) (1 / 2 : ℝ) (by norm_num)
  obtain ⟨X2, hX2⟩ := (Metric.tendsto_atTop.mp hlim_rem) 1 zero_lt_one
  obtain ⟨X3, hX3⟩ := (Metric.tendsto_atTop.mp hlim_tail) 1 zero_lt_one
  set X₀ : ℝ := max (max X1 (max X2 X3)) (Real.exp (10 ^ 8))
  have hX₀16 : 16 ≤ X₀ := by
    have h1 : (16 : ℝ) ≤ Real.exp (10 ^ 8) := by
      have := Real.add_one_le_exp ((10 ^ 8 : ℝ))
      linarith
    exact le_trans h1 (le_max_right _ _)
  refine ⟨C0 + gamma0 + 1, X₀, by have := gamma0_pos; positivity, hX₀16, ?_⟩
  intro M hM r hr X Δ a b c d hX hM_le hΔ0 hΔX ha0 hab hb1 hba hcd hdc
  have hXpos : 0 < X := by linarith [le_trans hX₀16 hX]
  have hu_ge : (10 ^ 8 : ℝ) ≤ Real.log X := by
    have h1 := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hX)
    rwa [Real.log_exp] at h1
  set u : ℝ := Real.log X
  have hu_pos : 0 < u := by linarith
  have hu_ge1 : 1 ≤ u := by linarith
  have hu14_ge : (100 : ℝ) ≤ u ^ ((1 : ℝ) / 4) := by
    have hp : (100 : ℝ) ^ (4 : ℕ) ≤ u := by norm_num; linarith
    have := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (100 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at this
    norm_num at this; exact this
  have hu12_eq : u ^ ((1 : ℝ) / 2) = u ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hu_pos]; congr 1; norm_num
  have hu12_ge : (10000 : ℝ) ≤ u ^ ((1 : ℝ) / 2) := by
    rw [hu12_eq]
    calc (10000 : ℝ) = 100 * 100 := by norm_num
      _ ≤ u ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 4) := mul_le_mul hu14_ge hu14_ge (by norm_num) (by positivity)
  have hu34_eq : u ^ ((3 : ℝ) / 4) = u ^ ((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hu_pos]; congr 1; norm_num
  set z : ℕ := zStar X
  have hz_pos : 1 ≤ z := zStar_pos_of_ge (le_trans hX₀16 hX)
  have hz_ge_M_plus : M < z := by
    have h1 := hX1 X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2 : u ^ A < (1 / 2) * Real.exp (u ^ ((1 : ℝ) / 4)) := (div_lt_iff₀ (Real.exp_pos _)).mp h1
    have hfl : Real.exp (u ^ ((1 : ℝ) / 4)) - 1 < (z : ℝ) := by
      have := Nat.lt_floor_add_one (Real.exp (u ^ ((1 : ℝ) / 4)))
      dsimp only [z, zStar]; linarith
    have hexp_ge4 : 4 ≤ Real.exp (u ^ ((1 : ℝ) / 4)) := by
      linarith [Real.add_one_le_exp (u ^ ((1 : ℝ) / 4))]
    have hM_lt : (M : ℝ) < (z : ℝ) := by linarith
    exact_mod_cast hM_lt
  -- Apply `fundamental_lemma_sieve` on `I = (sectorFundDomainIoc X Δ a b c d).filter (cubicCongr M · r)`.
  set I : Finset CubicInt := (sectorFundDomainIoc X Δ a b c d).filter (fun w => cubicCongr M w r)
  set P : Finset ℕ := ((Finset.range z).filter Nat.Prime).filter (fun p => ¬ p ∣ M)
  set rB : ℕ := ⌊u ^ ((1 : ℝ) / 2)⌋₊
  have hrB_le : (rB : ℝ) ≤ u ^ ((1 : ℝ) / 2) := Nat.floor_le (by positivity)
  have hrB_gt : u ^ ((1 : ℝ) / 2) - 1 < (rB : ℝ) := by
    have := Nat.lt_floor_add_one (u ^ ((1 : ℝ) / 2)); linarith
  set m : ℕ := 2 * rB + 1
  have hm_ge : u ^ ((1 : ℝ) / 2) ≤ (m : ℝ) := by
    have : (m : ℝ) = 2 * (rB : ℝ) + 1 := by push_cast [m]; ring
    linarith
  have hm_le : (m : ℝ) ≤ 3 * u ^ ((1 : ℝ) / 2) := by
    have : (m : ℝ) = 2 * (rB : ℝ) + 1 := by push_cast [m]; ring
    linarith
  have hm_pos : 0 < m := by omega
  have hmain_pos : 0 ≤ gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3 := by
    have := gamma0_pos; positivity
  have hfl_sieve := fundamental_lemma_sieve I (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    P (fun p w => p ∣ w.norm.natAbs)
    (gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3) hmain_pos
    idealTypeIDensity (fun p hp => idealTypeIDensity_nonneg (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2) rB
  -- Identify the sifted LHS with our target count (since `r ∈ cubicUnitResidues M` already excludes `p ∣ M`).
  have hfilt_eq :
      I.filter (fun w => ∀ p ∈ P, ¬ p ∣ w.norm.natAbs) =
      (sectorFundDomainIoc X Δ a b c d).filter (fun w =>
        cubicCongr M w r ∧ ∀ p : ℕ, p.Prime → p < z → ¬ p ∣ w.norm.natAbs) := by
    ext w
    simp only [I, P, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hsec, hcw⟩, hno⟩
      refine ⟨hsec, hcw, fun p hp hpz hpw => ?_⟩
      by_cases hpM : p ∣ M
      · have hcop_w : Nat.Coprime w.norm.natAbs M :=
          (coprime_norm_of_cubicCongr hcw).mpr (Finset.mem_filter.mp hr).2
        exact hp.not_dvd_one (hcop_w.gcd_eq_one ▸ Nat.dvd_gcd hpw hpM)
      · exact hno p ⟨⟨hpz, hp⟩, hpM⟩ hpw
    · rintro ⟨hsec, hcw, hno⟩
      exact ⟨⟨hsec, hcw⟩, fun p ⟨⟨hpz, hp⟩, _⟩ => hno p hp hpz⟩
  -- Identify the main product: `((gamma0 * ... / M^3) * ∏_{p ∈ P} idealLocalSurvival p) = ...`.
  have hprod_eq :
      (gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3) * (∏ p ∈ P, (1 - idealTypeIDensity p)) =
      (gamma0 * (b - a) * (d - c) * Δ / ((cubicUnitResidues M).card : ℝ)) *
        (∏ p ∈ (Finset.range z).filter Nat.Prime, idealLocalSurvival p) := by
    have hP_surv : ∏ p ∈ P, (1 - idealTypeIDensity p) = ∏ p ∈ P, idealLocalSurvival p :=
      Finset.prod_congr rfl fun p _ => by unfold idealTypeIDensity; ring
    rw [hP_surv]
    have hsplit_P : (Finset.range z).filter Nat.Prime = M.primeFactors ∪ P := by
      ext p; simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hpz, hpr⟩
        by_cases hpM : p ∣ M
        · exact Or.inl ⟨hpr, hpM, by omega⟩
        · exact Or.inr ⟨⟨hpz, hpr⟩, hpM⟩
      · rintro (⟨hpr, hpM, _⟩ | ⟨⟨hpz, hpr⟩, _⟩)
        · exact ⟨lt_of_le_of_lt (Nat.le_of_dvd (by omega) hpM) hz_ge_M_plus, hpr⟩
        · exact ⟨hpz, hpr⟩
    have hdisj_P : Disjoint M.primeFactors P := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      exact (Finset.mem_filter.mp hp2).2 (Nat.dvd_of_mem_primeFactors hp1)
    rw [hsplit_P, Finset.prod_union hdisj_P, ← card_cubicUnitResidues_div_cube_eq hM]
    have hphi_pos : (0 : ℝ) < ((cubicUnitResidues M).card : ℝ) := by
      exact_mod_cast card_cubicUnitResidues_pos hM
    have hM3_pos : (0 : ℝ) < (M : ℝ) ^ 3 := by positivity
    have hrew : ∀ (x y z w : ℝ), y ≠ 0 → z ≠ 0 → x / z * w = x / y * (y / z * w) := by
      intro x y z w hy hz; field_simp [hy, hz]
    exact hrew _ _ _ _ hphi_pos.ne' hM3_pos.ne'
  rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul, mul_one, hprod_eq] at hfl_sieve
  -- Error 1 (Brun tail): `S_P = ∑_{p ∈ P} idealTypeIDensity p <= 8 * u^(1/4)`.
  set S_P : ℝ := ∑ p ∈ P, idealTypeIDensity p
  have hSP_nn : 0 ≤ S_P := Finset.sum_nonneg fun p hp =>
    idealTypeIDensity_nonneg (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hSP_le : S_P ≤ 8 * u ^ ((1 : ℝ) / 4) := by
    have h1 : S_P ≤ ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (4 : ℝ) / (p : ℝ) := by
      have hsub : P ⊆ (Finset.Icc 1 z).filter Nat.Prime := by
        intro p hp
        have ⟨hpr, _⟩ := Finset.mem_filter.mp hp
        have ⟨hpz, hp_pr⟩ := Finset.mem_filter.mp hpr
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_le, (Finset.mem_range.mp hpz).le⟩, hp_pr⟩
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        idealTypeIDensity_nonneg (Finset.mem_filter.mp hp).2) ?_
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2
      by_cases hp5 : 5 ≤ p
      · exact idealTypeIDensity_le_four_div hpr hp5
      · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hle1 : idealTypeIDensity p ≤ 1 := by
          unfold idealTypeIDensity; linarith [idealLocalSurvival_pos hpr]
        have h1_le : (1 : ℝ) ≤ 4 / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos, one_mul]; exact_mod_cast (show p ≤ 4 by omega)
        linarith
    have h2 : ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (4 : ℝ) / (p : ℝ) ≤
        4 * (Real.log (z : ℝ) + 1) := by
      have h3 : ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (4 : ℝ) / (p : ℝ) =
          4 * ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h3]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
        (sum_inv_Icc_le_log_add_one z hz_pos)
    have hlogz : Real.log (z : ℝ) ≤ u ^ ((1 : ℝ) / 4) := by
      have hz_le : (z : ℝ) ≤ Real.exp (u ^ ((1 : ℝ) / 4)) := Nat.floor_le (Real.exp_pos _).le
      have h1 := Real.log_le_log (by exact_mod_cast hz_pos) hz_le
      rwa [Real.log_exp] at h1
    linarith
  have hmain_le_gX : gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3 ≤ gamma0 * X := by
    have hM3 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hM)
    have hprod : (b - a) * (d - c) ≤ 1 := by
      calc (b - a) * (d - c) ≤ (1 / 2) * (1 / 2) := mul_le_mul hba hdc (by linarith) (by norm_num)
        _ ≤ 1 := by norm_num
    have hdiv : Δ / (M : ℝ) ^ 3 ≤ X := le_trans (div_le_self hΔ0 hM3) hΔX
    calc gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3
        = gamma0 * ((b - a) * (d - c)) * (Δ / (M : ℝ) ^ 3) := by ring
      _ ≤ gamma0 * 1 * X := by
          have h1 := mul_le_mul_of_nonneg_left hprod gamma0_pos.le
          exact mul_le_mul h1 hdiv (div_nonneg hΔ0 (by positivity)) (by have := gamma0_pos; positivity)
      _ = gamma0 * X := by ring
  have htail_bd :
      (gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3) *
        (S_P ^ m / ((m.factorial : ℕ) : ℝ)) * Real.exp S_P ≤
      gamma0 * (X / u ^ D) := by
    -- Elementary Stirling lower bound: `(m : ℝ)^m / m! ≤ exp(m)`.
    have hstir : ((m : ℝ) ^ m) / ((m.factorial : ℕ) : ℝ) ≤ Real.exp (m : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) by positivity) (m + 1)
      have hterm : ((m : ℝ) ^ m) / ((m.factorial : ℕ) : ℝ) ≤
          ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / ((i.factorial : ℕ) : ℝ) :=
        Finset.single_le_sum (f := fun i => (m : ℝ) ^ i / ((i.factorial : ℕ) : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
      exact le_trans hterm hsum
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hfac_bound : S_P ^ m / ((m.factorial : ℕ) : ℝ) ≤ (Real.exp 1 * S_P / (m : ℝ)) ^ m := by
      have hrew : S_P ^ m / ((m.factorial : ℕ) : ℝ) =
          (S_P / (m : ℝ)) ^ m * (((m : ℝ) ^ m) / ((m.factorial : ℕ) : ℝ)) := by
        rw [div_pow]; field_simp [hm_rpos.ne']
      rw [hrew, show Real.exp 1 * S_P / (m : ℝ) = (S_P / (m : ℝ)) * Real.exp 1 by ring,
        mul_pow, ← Real.exp_nat_mul, mul_one]
      exact mul_le_mul_of_nonneg_left hstir (by positivity)
    have hratio : Real.exp 1 * S_P / (m : ℝ) ≤ Real.exp (-1) := by
      have he_le3 : Real.exp 1 ≤ 3 := by
        have := Real.exp_one_lt_d9; linarith
      have hm_100 : 100 * u ^ ((1 : ℝ) / 4) ≤ (m : ℝ) := by
        have h1 : 100 * u ^ ((1 : ℝ) / 4) ≤ u ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hu14_ge (by positivity)
        rw [← hu12_eq] at h1; linarith
      have he_inv : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) he_le3
      have hfrac : Real.exp 1 * S_P / (m : ℝ) ≤ 1 / 3 := by
        rw [div_le_iff₀ hm_rpos]
        have hnum : Real.exp 1 * S_P ≤ 3 * (8 * u ^ ((1 : ℝ) / 4)) :=
          mul_le_mul he_le3 hSP_le hSP_nn (by norm_num)
        linarith
      exact le_trans hfrac he_inv
    have hpow_exp : (Real.exp 1 * S_P / (m : ℝ)) ^ m * Real.exp S_P ≤
        Real.exp (-((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 2)) := by
      have h1 : (Real.exp 1 * S_P / (m : ℝ)) ^ m ≤ Real.exp (-(m : ℝ)) := by
        calc (Real.exp 1 * S_P / (m : ℝ)) ^ m
            ≤ (Real.exp (-1)) ^ m := pow_le_pow_left₀ (by positivity) hratio m
          _ = Real.exp (-(m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      calc (Real.exp 1 * S_P / (m : ℝ)) ^ m * Real.exp S_P
          ≤ Real.exp (-(m : ℝ)) * Real.exp S_P := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (S_P - (m : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 2)) := by
            apply Real.exp_le_exp.mpr
            have hSP_half : S_P ≤ ((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 2) := by
              have h16 : 16 * u ^ ((1 : ℝ) / 4) ≤ u ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              rw [← hu12_eq] at h16; linarith
            linarith
    have htail_lt1 : u ^ D * Real.exp (-((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 2)) < 1 := by
      have hX3_le : X3 ≤ X :=
        le_trans (le_max_right X2 X3) (le_trans (le_max_right X1 _) (le_trans (le_max_left _ _) hX))
      have h1 := hX3 X hX3_le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1
    have hexp_le_div : Real.exp (-((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 2)) ≤ 1 / u ^ D := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_comm (u ^ D) (Real.exp (-((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 2)))]
    calc (gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3) *
            (S_P ^ m / ((m.factorial : ℕ) : ℝ)) * Real.exp S_P
        ≤ (gamma0 * X) * ((Real.exp 1 * S_P / (m : ℝ)) ^ m * Real.exp S_P) := by
            rw [mul_assoc]
            exact mul_le_mul hmain_le_gX
              (mul_le_mul_of_nonneg_right hfac_bound (Real.exp_pos _).le)
              (by positivity) (by have := gamma0_pos; positivity)
      _ ≤ (gamma0 * X) * (1 / u ^ D) :=
            mul_le_mul_of_nonneg_left (le_trans hpow_exp hexp_le_div) (by have := gamma0_pos; positivity)
      _ = gamma0 * (X / u ^ D) := by ring
  -- Error 2 (Remainder sum): `∑_{T ⊆ P, |T| ≤ m} |R T| ≤ C0 * (X / u ^ D)`.
  have hrem_bd :
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ m),
        |(∑ _w ∈ I.filter (fun w => ∀ p ∈ T, p ∣ w.norm.natAbs), (1 : ℝ)) -
          (gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3) * ∏ p ∈ T, idealTypeIDensity p| ≤
      C0 * (X / u ^ D) := by
    have hcard_filt : ((P.powerset.filter (fun T => T.card ≤ m)).card : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) * (z : ℝ) ^ m := by
      have hcard_nat : (P.powerset.filter (fun T => T.card ≤ m)).card ≤ (m + 1) * z ^ m := by
        have hdecomp : P.powerset.filter (fun T => T.card ≤ m) =
            (Finset.range (m + 1)).biUnion (fun k => P.powersetCard k) := by
          ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
            Finset.mem_range, Finset.mem_powersetCard]
          constructor
          · rintro ⟨hT, hle⟩; exact ⟨T.card, Nat.lt_succ_of_le hle, hT, rfl⟩
          · rintro ⟨k, hk, hT, rfl⟩; exact ⟨hT, Nat.lt_succ_iff.mp hk⟩
        rw [hdecomp]
        have hP_le : P.card ≤ z := by
          calc P.card ≤ ((Finset.range z).filter Nat.Prime).card := Finset.card_filter_le _ _
            _ ≤ (Finset.range z).card := Finset.card_filter_le _ _
            _ = z := Finset.card_range z
        calc ((Finset.range (m + 1)).biUnion (fun k => P.powersetCard k)).card
            ≤ ∑ k ∈ Finset.range (m + 1), (P.powersetCard k).card := Finset.card_biUnion_le
          _ = ∑ k ∈ Finset.range (m + 1), P.card.choose k := by
              refine Finset.sum_congr rfl fun k _ => Finset.card_powersetCard k P
          _ ≤ ∑ _k ∈ Finset.range (m + 1), z ^ m := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              calc P.card.choose k
                    ≤ k.factorial * P.card.choose k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
                  _ = P.card.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose P.card k).symm
                  _ ≤ P.card ^ k := Nat.descFactorial_le_pow P.card k
                  _ ≤ z ^ k := Nat.pow_le_pow_left hP_le k
                  _ ≤ z ^ m := Nat.pow_le_pow_right hz_pos hkm
          _ = (m + 1) * z ^ m := by simp
      exact_mod_cast hcard_nat
    have hterm_bd : ∀ T ∈ P.powerset.filter (fun T => T.card ≤ m),
        |(∑ _w ∈ I.filter (fun w => ∀ p ∈ T, p ∣ w.norm.natAbs), (1 : ℝ)) -
          (gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3) * ∏ p ∈ T, idealTypeIDensity p| ≤
        C0 * (M : ℝ) ^ 3 * ((z : ℝ) ^ m) ^ 6 * X ^ ((35 : ℝ) / 36) := by
      intro T hT
      have hT_sub : T ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hT_card : T.card ≤ m := (Finset.mem_filter.mp hT).2
      have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp (hT_sub hp)).1).2
      have hT_lt : ∀ p ∈ T, p < z := fun p hp => Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hT_sub hp)).1).1
      have hT_ndvd : ∀ p ∈ T, ¬ p ∣ M := fun p hp => (Finset.mem_filter.mp (hT_sub hp)).2
      set t : ℕ := ∏ p ∈ T, p
      have ht_pos : 1 ≤ t := prod_primes_pos hT_pr
      have ht_sqf : Squarefree t := by
        dsimp only [t]
        clear * - hT_pr
        induction T using Finset.induction_on with
        | empty => simp [squarefree_one]
        | insert q s hqs ih =>
          have hq := hT_pr q (Finset.mem_insert_self q s)
          have hs : ∀ p ∈ s, p.Prime := fun p hp => hT_pr p (Finset.mem_insert_of_mem hp)
          rw [Finset.prod_insert hqs]
          have hcop : Nat.Coprime q (∏ p ∈ s, p) :=
            Nat.Coprime.prod_right fun p hp =>
              (Nat.coprime_primes hq (hs p hp)).mpr fun h => hqs (h ▸ hp)
          exact (Nat.squarefree_mul hcop).mpr ⟨hq.squarefree, ih hs⟩
      have ht_cop : Nat.Coprime M t :=
        Nat.Coprime.prod_right fun p hp => ((hT_pr p hp).coprime_iff_not_dvd.mpr (hT_ndvd p hp)).symm
      have ht_pf : t.primeFactors = T := by
        dsimp only [t]
        clear * - hT_pr
        induction T using Finset.induction_on with
        | empty => simp
        | insert q s hqs ih =>
          have hq := hT_pr q (Finset.mem_insert_self q s)
          have hs : ∀ p ∈ s, p.Prime := fun p hp => hT_pr p (Finset.mem_insert_of_mem hp)
          rw [Finset.prod_insert hqs, Nat.primeFactors_mul hq.ne_zero (prod_primes_pos hs).ne',
            hq.primeFactors, ih hs, Finset.singleton_union]
      have hid_eq : ∏ p ∈ T, idealTypeIDensity p = idealTypeIDensityMul t := by
        unfold idealTypeIDensityMul; rw [ht_pf]
      have hfilt_t : I.filter (fun w => ∀ p ∈ T, p ∣ w.norm.natAbs) =
          (sectorFundDomainIoc X Δ a b c d).filter (fun w => cubicCongr M w r ∧ t ∣ w.norm.natAbs) := by
        ext w; simp only [I, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hsec, hcw⟩, hall⟩
          refine ⟨hsec, hcw, ?_⟩
          dsimp only [t]
          clear * - hT_pr hall
          induction T using Finset.induction_on with
          | empty => simp
          | insert q s hqs ih =>
            have hq := hT_pr q (Finset.mem_insert_self q s)
            have hs : ∀ p ∈ s, p.Prime := fun p hp => hT_pr p (Finset.mem_insert_of_mem hp)
            have hcop : Nat.Coprime q (∏ p ∈ s, p) :=
              Nat.Coprime.prod_right fun p hp =>
                (Nat.coprime_primes hq (hs p hp)).mpr fun h => hqs (h ▸ hp)
            rw [Finset.prod_insert hqs]
            exact hcop.mul_dvd_of_dvd_of_dvd (hall q (Finset.mem_insert_self q s))
              (ih hs fun p hp => hall p (Finset.mem_insert_of_mem hp))
        · rintro ⟨hsec, hcw, htdvd⟩
          exact ⟨⟨hsec, hcw⟩, fun p hp => dvd_trans (Finset.dvd_prod_of_mem _ hp) htdvd⟩
      have ht_le : (t : ℝ) ≤ (z : ℝ) ^ m := by
        have ht_nat : t ≤ z ^ m := by
          calc t = ∏ p ∈ T, p := rfl
            _ ≤ ∏ _p ∈ T, z := Finset.prod_le_prod' fun p hp => (hT_lt p hp).le
            _ = z ^ T.card := Finset.prod_const z
            _ ≤ z ^ m := Nat.pow_le_pow_right hz_pos hT_card
        exact_mod_cast ht_nat
      rw [hfilt_t, Finset.sum_const, nsmul_eq_mul, mul_one, hid_eq]
      have hsec_bd := hC0 hM ht_pos ht_sqf ht_cop (Finset.mem_filter.mp hr).1
        (le_trans hX₀16 hX) hΔ0 hΔX ha0 hab hb1 hba hcd hdc
      refine le_trans hsec_bd ?_
      have ht6 : (t : ℝ) ^ 6 ≤ ((z : ℝ) ^ m) ^ 6 := pow_le_pow_left₀ (by positivity) ht_le 6
      have h1 := mul_le_mul_of_nonneg_left ht6 (show 0 ≤ C0 * (M : ℝ) ^ 3 by positivity)
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hz_le_exp : (z : ℝ) ≤ Real.exp (u ^ ((1 : ℝ) / 4)) := Nat.floor_le (Real.exp_pos _).le
    have hzm7 : ((m + 1 : ℕ) : ℝ) * (z : ℝ) ^ m * ((z : ℝ) ^ m) ^ 6 ≤
        Real.exp (22 * u ^ ((3 : ℝ) / 4)) := by
      have hm1_exp : ((m + 1 : ℕ) : ℝ) ≤ Real.exp (u ^ ((3 : ℝ) / 4)) := by
        have h1 : ((m + 1 : ℕ) : ℝ) ≤ 4 * u ^ ((1 : ℝ) / 2) := by
          have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          linarith
        have h2 : 4 * u ^ ((1 : ℝ) / 2) ≤ u ^ ((3 : ℝ) / 4) := by
          rw [hu34_eq, mul_comm (u ^ ((1 : ℝ) / 2))]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith [Real.add_one_le_exp (u ^ ((3 : ℝ) / 4))]
      have hzpow : (z : ℝ) ^ m * ((z : ℝ) ^ m) ^ 6 ≤ Real.exp (21 * u ^ ((3 : ℝ) / 4)) := by
        have hpow_eq : (z : ℝ) ^ m * ((z : ℝ) ^ m) ^ 6 = (z : ℝ) ^ (7 * m) := by ring
        rw [hpow_eq]
        calc (z : ℝ) ^ (7 * m)
            ≤ (Real.exp (u ^ ((1 : ℝ) / 4))) ^ (7 * m) := pow_le_pow_left₀ (by positivity) hz_le_exp _
          _ = Real.exp (((7 * m : ℕ) : ℝ) * u ^ ((1 : ℝ) / 4)) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (21 * u ^ ((3 : ℝ) / 4)) := by
              apply Real.exp_le_exp.mpr
              have h7m : ((7 * m : ℕ) : ℝ) ≤ 21 * u ^ ((1 : ℝ) / 2) := by
                push_cast; linarith
              calc ((7 * m : ℕ) : ℝ) * u ^ ((1 : ℝ) / 4)
                  ≤ (21 * u ^ ((1 : ℝ) / 2)) * u ^ ((1 : ℝ) / 4) :=
                    mul_le_mul_of_nonneg_right h7m (by positivity)
                _ = 21 * u ^ ((3 : ℝ) / 4) := by rw [hu34_eq]; ring
      calc ((m + 1 : ℕ) : ℝ) * (z : ℝ) ^ m * ((z : ℝ) ^ m) ^ 6
          = ((m + 1 : ℕ) : ℝ) * ((z : ℝ) ^ m * ((z : ℝ) ^ m) ^ 6) := by ring
        _ ≤ Real.exp (u ^ ((3 : ℝ) / 4)) * Real.exp (21 * u ^ ((3 : ℝ) / 4)) :=
            mul_le_mul hm1_exp hzpow (by positivity) (Real.exp_pos _).le
        _ = Real.exp (22 * u ^ ((3 : ℝ) / 4)) := by rw [← Real.exp_add]; congr 1; ring
    have hrem_lt1 : u ^ (3 * A + D) * Real.exp (22 * u ^ ((3 : ℝ) / 4)) / X ^ ((1 : ℝ) / 36) < 1 := by
      have hX2_le : X2 ≤ X :=
        le_trans (le_max_left X2 X3) (le_trans (le_max_right X1 _) (le_trans (le_max_left _ _) hX))
      have h1 := hX2 X hX2_le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1
    have hM3_le : (M : ℝ) ^ 3 ≤ u ^ (3 * A) := by
      calc (M : ℝ) ^ 3 ≤ (u ^ A) ^ 3 := pow_le_pow_left₀ (by positivity) hM_le 3
        _ = u ^ (3 * A) := by rw [← pow_mul]; congr 1; ring
    have hXsplit : X ^ ((35 : ℝ) / 36) = X / X ^ ((1 : ℝ) / 36) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos hXpos _).ne', ← Real.rpow_add hXpos]
      norm_num
    calc ∑ T ∈ P.powerset.filter (fun T => T.card ≤ m),
            |(∑ _w ∈ I.filter (fun w => ∀ p ∈ T, p ∣ w.norm.natAbs), (1 : ℝ)) -
              (gamma0 * (b - a) * (d - c) * Δ / (M : ℝ) ^ 3) * ∏ p ∈ T, idealTypeIDensity p|
        ≤ ∑ _T ∈ P.powerset.filter (fun T => T.card ≤ m),
            C0 * (M : ℝ) ^ 3 * ((z : ℝ) ^ m) ^ 6 * X ^ ((35 : ℝ) / 36) :=
          Finset.sum_le_sum hterm_bd
      _ = ((P.powerset.filter (fun T => T.card ≤ m)).card : ℝ) *
            (C0 * (M : ℝ) ^ 3 * ((z : ℝ) ^ m) ^ 6 * X ^ ((35 : ℝ) / 36)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((m + 1 : ℕ) : ℝ) * (z : ℝ) ^ m) *
            (C0 * (M : ℝ) ^ 3 * ((z : ℝ) ^ m) ^ 6 * X ^ ((35 : ℝ) / 36)) :=
          mul_le_mul_of_nonneg_right hcard_filt (by positivity)
      _ = C0 * (M : ℝ) ^ 3 * (((m + 1 : ℕ) : ℝ) * (z : ℝ) ^ m * ((z : ℝ) ^ m) ^ 6) *
            X ^ ((35 : ℝ) / 36) := by ring
      _ ≤ C0 * u ^ (3 * A) * Real.exp (22 * u ^ ((3 : ℝ) / 4)) * X ^ ((35 : ℝ) / 36) := by
          have h1 := mul_le_mul hM3_le hzm7 (by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 hC0_pos.le
          have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ X ^ ((35 : ℝ) / 36))
          simpa [mul_assoc] using h3
      _ = C0 * (X / u ^ D) *
            (u ^ (3 * A + D) * Real.exp (22 * u ^ ((3 : ℝ) / 4)) / X ^ ((1 : ℝ) / 36)) := by
          rw [hXsplit, pow_add]; field_simp [(pow_pos hu_pos D).ne', (Real.rpow_pos_of_pos hXpos _).ne']
      _ ≤ C0 * (X / u ^ D) * 1 :=
          mul_le_mul_of_nonneg_left hrem_lt1.le (by positivity)
      _ = C0 * (X / u ^ D) := mul_one _
  have hcomb :
      |((((sectorFundDomainIoc X Δ a b c d).filter (fun w =>
          cubicCongr M w r ∧ ∀ p : ℕ, p.Prime → p < z → ¬ p ∣ w.norm.natAbs)).card : ℝ) -
        (gamma0 * (b - a) * (d - c) * Δ / ((cubicUnitResidues M).card : ℝ)) *
          (∏ p ∈ (Finset.range z).filter Nat.Prime, idealLocalSurvival p))| ≤
      gamma0 * (X / u ^ D) + C0 * (X / u ^ D) := by
    dsimp only [m] at htail_bd hrem_bd
    dsimp only at hfl_sieve
    refine le_trans hfl_sieve (add_le_add htail_bd ?_)
    refine le_trans (le_of_eq ?_) hrem_bd
    refine Finset.sum_congr rfl fun T _ => ?_
    congr 2
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w; simp only [Finset.mem_filter]
  have hXu_nn : 0 ≤ X / u ^ D := by positivity
  linarith

end

end HeathBrown2001
