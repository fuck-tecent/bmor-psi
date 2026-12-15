import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1KuzBridge
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1ArchPrep

/-!
Layer 2D Part 3A (`BfiS1KuzDispatch`):
Shared analytic & spectral dispatch primitives for Case 1, Case 2A, and Case 2B:
1. Uniform Poisson tail truncation bounds (`s1_b_poisson_tail_bound_unif`,
   `s1_shifted_b_poisson_tail_bound_unif`) with a single global constant `C_tr`,
2. Smooth dyadic `dispPhiTight` cover (`dyad_dispPhiTight_cover`),
3. Lossless 5-term `Y₂`-balance lemma (`y2_balance_bound`, `y2_balance_sqrt_le`) eliminating all
   `Y₂` case splits simultaneously for `bi` and `rb`,
4. `ξ`-integrated Kuznetsov shell dispatchers:
   - `s1_nonzero_kuz_shell_bi_or_rb` (Case 1 & Case 2A: dispatches cleanly between
     `bfi_kuz_bilateral_avg_factored_bound` and `bfi_kuz_right_bilateral_bound`),
   - `s1_nonzero_kuz_shell_rb_only` (Case 2B: arbitrary `p`-dependent `a_c p j` via
     `bfi_kuz_right_bilateral_bound`).
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

private theorem continuous_finset_sum_kuz {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Uniform Poisson tail truncation bounds -/

/-- Uniform version of `s1_b_poisson_tail_bound`: a single constant `C_tr` for all `K₀, M, J_max, N'`. -/
theorem s1_b_poisson_tail_bound_unif {N_dec : ℕ} (hN : 2 ≤ N_dec) :
    ∃ C_tr : ℝ, 0 < C_tr ∧
      ∀ {K₀ M J_max : ℕ} [NeZero M], 1 ≤ K₀ → 1 ≤ M → 1 ≤ J_max → ∀ (N' : ZMod M),
        ‖(∑' j : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / (M : ℝ)) * kloostermanSum M (j : ZMod M) N') -
          (∑ j ∈ Finset.Icc (-(J_max : ℤ)) (J_max : ℤ),
            𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / (M : ℝ)) * kloostermanSum M (j : ZMod M) N')‖ ≤
          C_tr * (M : ℝ) * (((K₀ : ℝ) / (M : ℝ)) * (J_max : ℝ))⁻¹ ^ (N_dec - 1) * ((M : ℝ) / (K₀ : ℝ)) := by
  obtain ⟨C_tr, hCtr_pos, hTrunc⟩ := fourier_tsum_trunc_bound dispPhiS hN
  refine ⟨C_tr, hCtr_pos, fun {K₀ M J_max} _ hK₀ hM hJ N' => ?_⟩
  have hα : (0 : ℝ) < (K₀ : ℝ) / (M : ℝ) := by positivity
  have hkl (j : ℤ) : ‖kloostermanSum M (j : ZMod M) N'‖ ≤ (M : ℝ) := by
    unfold kloostermanSum
    calc _ ≤ ∑ _x : (ZMod M)ˣ, (1 : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => by
          have hz : ((j : ZMod M) * (x : ZMod M) + N' * (↑x⁻¹ : ZMod M)) =
              ((((j : ZMod M) * (x : ZMod M) + N' * (↑x⁻¹ : ZMod M)).val : ℤ) : ZMod M) := by simp
          rw [hz, stdAddChar_intCast_eq_e M _, crossCuspExp_norm])
      _ = (Fintype.card (ZMod M)ˣ : ℝ) := by simp
      _ = (Nat.totient M : ℝ) := by rw [ZMod.card_units_eq_totient]
      _ ≤ (M : ℝ) := by exact_mod_cast Nat.totient_le M
  have hbd := hTrunc hα (by positivity : (0 : ℝ) ≤ (M : ℝ)) hJ
    (c := fun j : ℤ => kloostermanSum M (j : ZMod M) N') hkl
  have hrew : (fun j : ℤ => 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * ((K₀ : ℝ) / (M : ℝ))) * kloostermanSum M (j : ZMod M) N') =
      (fun j : ℤ => 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / (M : ℝ)) * kloostermanSum M (j : ZMod M) N') := by
    funext j; rw [mul_div_assoc]
  rw [hrew] at hbd
  refine hbd.trans_eq ?_
  rw [one_div, inv_div]

/-- Uniform version of `s1_shifted_b_poisson_tail_bound`: a single constant `C_tr` for all parameters. -/
theorem s1_shifted_b_poisson_tail_bound_unif {N_dec : ℕ} (hN : 2 ≤ N_dec) :
    ∃ C_tr : ℝ, 0 < C_tr ∧
      ∀ {K₀ f₁ M J_max : ℕ} [NeZero M], 1 ≤ K₀ → 1 ≤ f₁ → 1 ≤ M → 1 ≤ J_max →
        ∀ (k₁ : ℕ) (N' : ZMod M),
        ‖(∑' j : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) *
            s1InvPhaseBfi f₁ M (j * (k₁ : ℤ)) * kloostermanSum M (j : ZMod M) N') -
          (∑ j ∈ Finset.Icc (-(J_max : ℤ)) (J_max : ℤ),
            𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) *
            s1InvPhaseBfi f₁ M (j * (k₁ : ℤ)) * kloostermanSum M (j : ZMod M) N')‖ ≤
          C_tr * (M : ℝ) * (((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) * (J_max : ℝ))⁻¹ ^ (N_dec - 1) *
            (((f₁ * M : ℕ) : ℝ) / (K₀ : ℝ)) := by
  obtain ⟨C_tr, hCtr_pos, hTrunc⟩ := fourier_tsum_trunc_bound dispPhiS hN
  refine ⟨C_tr, hCtr_pos, fun {K₀ f₁ M J_max} _ hK₀ hf₁ hM hJ k₁ N' => ?_⟩
  have hα : (0 : ℝ) < (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ) := by positivity
  have hcoef (j : ℤ) : ‖s1InvPhaseBfi f₁ M (j * (k₁ : ℤ)) * kloostermanSum M (j : ZMod M) N'‖ ≤ (M : ℝ) := by
    rw [norm_mul]
    have hkl : ‖kloostermanSum M (j : ZMod M) N'‖ ≤ (M : ℝ) := by
      unfold kloostermanSum
      calc _ ≤ ∑ _x : (ZMod M)ˣ, (1 : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => by
            have hz : ((j : ZMod M) * (x : ZMod M) + N' * (↑x⁻¹ : ZMod M)) =
                ((((j : ZMod M) * (x : ZMod M) + N' * (↑x⁻¹ : ZMod M)).val : ℤ) : ZMod M) := by simp
            rw [hz, stdAddChar_intCast_eq_e M _, crossCuspExp_norm])
        _ = (Nat.totient M : ℝ) := by simp [ZMod.card_units_eq_totient]
        _ ≤ (M : ℝ) := by exact_mod_cast Nat.totient_le M
    exact (mul_le_mul (norm_s1InvPhaseBfi_le_one _ _ _) hkl (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hbd := hTrunc hα (by positivity : (0 : ℝ) ≤ (M : ℝ)) hJ
    (c := fun j : ℤ => s1InvPhaseBfi f₁ M (j * (k₁ : ℤ)) * kloostermanSum M (j : ZMod M) N') hcoef
  have hrew : (fun j : ℤ => 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * ((K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ))) *
        (s1InvPhaseBfi f₁ M (j * (k₁ : ℤ)) * kloostermanSum M (j : ZMod M) N')) =
      (fun j : ℤ => 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₀ : ℝ) / ((f₁ * M : ℕ) : ℝ)) *
        s1InvPhaseBfi f₁ M (j * (k₁ : ℤ)) * kloostermanSum M (j : ZMod M) N') := by
    funext j; rw [mul_div_assoc, mul_assoc]
  rw [hrew] at hbd
  refine hbd.trans_eq ?_
  rw [one_div, inv_div]

/-! ### 2. Smooth dyadic `dispPhiTight` cover and `dispPhiTightS` / `dyadPart 0` `C^4` bounds -/

/-- Every integer `f ∈ Finset.Icc 1 F_max` is covered with weight `≥ 1` by the nonnegative
`dispPhiTight` shells at `2^k` and `(3/2) * 2^k` (`k ≤ Nat.log 2 F_max`). -/
theorem dyad_dispPhiTight_cover {F_max f : ℕ} (hf1 : 1 ≤ f) (hf2 : f ≤ F_max) :
    (1 : ℝ) ≤ ∑ k ∈ Finset.range (Nat.log 2 F_max + 1),
      (dispPhiTight ((f : ℝ) / (2 : ℝ) ^ k) + dispPhiTight ((f : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k))) := by
  set k₀ : ℕ := Nat.log 2 f
  have hk₀_mem : k₀ ∈ Finset.range (Nat.log 2 F_max + 1) := by
    rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Nat.log_mono_right hf2)
  have hlo : (2 : ℝ) ^ k₀ ≤ (f : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hhi : (f : ℝ) < (2 : ℝ) ^ (k₀ + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) f
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k₀ := by positivity
  have hterm : (1 : ℝ) ≤ dispPhiTight ((f : ℝ) / (2 : ℝ) ^ k₀) +
      dispPhiTight ((f : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k₀)) := by
    by_cases hmid : (f : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ k₀
    · have hmem : (f : ℝ) / (2 : ℝ) ^ k₀ ∈ Set.Icc (1 : ℝ) (3 / 2) :=
        ⟨(one_le_div h2k_pos).mpr hlo, (div_le_iff₀ h2k_pos).mpr hmid⟩
      rw [dispPhiTight_eq_one hmem]
      linarith only [dispPhiTight_nonneg ((f : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k₀))]
    · push Not at hmid
      have hmem : (f : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k₀) ∈ Set.Icc (1 : ℝ) (3 / 2) := by
        refine ⟨(one_le_div (by positivity)).mpr hmid.le, (div_le_iff₀ (by positivity)).mpr ?_⟩
        rw [pow_succ'] at hhi; linarith only [hhi, h2k_pos]
      rw [dispPhiTight_eq_one hmem]
      linarith only [dispPhiTight_nonneg ((f : ℝ) / (2 : ℝ) ^ k₀)]
  exact hterm.trans (Finset.single_le_sum (f := fun k =>
    dispPhiTight ((f : ℝ) / (2 : ℝ) ^ k) + dispPhiTight ((f : ℝ) / ((3 / 2 : ℝ) * (2 : ℝ) ^ k)))
    (fun k _ => add_nonneg (dispPhiTight_nonneg _) (dispPhiTight_nonneg _)) hk₀_mem)

/-- Uniform `C^4` derivative bound for `x ↦ dispPhiTightS (x / F)` and `dyadPart 0`. -/
theorem exists_dispPhiTight_and_dyad0_C4_bound :
    ∃ C_sm : ℝ, 1 ≤ C_sm ∧
      (∀ (F : ℝ), 1 ≤ F →
        ContDiff ℝ 4 (fun x : ℝ => dispPhiTightS (x / F)) ∧
        (∀ x ∉ Set.Icc (F / 2) (2 * F), dispPhiTightS (x / F) = 0) ∧
        ∀ k ≤ 4, ∀ x : ℝ, ‖iteratedDeriv k (fun y : ℝ => dispPhiTightS (y / F)) x‖ ≤ C_sm * F ^ (-(k : ℤ))) ∧
      (ContDiff ℝ 2 dyadBumpC ∧
        (∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, dyadBumpC t = 0) ∧
        ∀ k ≤ 2, ∀ t : ℝ, ‖iteratedDeriv k dyadBumpC t‖ ≤ C_sm) := by
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := exists_schwartz_Ck_bound dispPhiTightS 4
  have hcomp0 : HasCompactSupport dyadBumpC :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)) fun x hx => by
      by_contra hnot; exact hx (dyadBumpC_eq_zero_of_not_mem hnot)
  let d0S : 𝓢(ℝ, ℂ) := hcomp0.toSchwartzMap dyadBumpC_contDiff
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := exists_schwartz_Ck_bound d0S 2
  refine ⟨max 1 (max K₁ K₂), le_max_left _ _, ?_, ?_⟩
  · intro F hF
    have hFpos : 0 < F := by linarith only [hF]
    refine ⟨(dispPhiTightS.smooth 4).comp (contDiff_id.div_const F), ?_, ?_⟩
    · intro x hx
      rw [dispPhiTightS_apply, dispPhiTight_eq_zero_of_not_mem, Complex.ofReal_zero]
      intro hmem; apply hx
      exact ⟨(le_div_iff₀ hFpos).mp hmem.1 |>.trans_eq' (by ring), (div_le_iff₀ hFpos).mp hmem.2⟩
    · intro k hk x
      have hS := (schwartz_dilate_Ck_bound dispPhiTightS (n := 4) (K := K₁) (M := F) hFpos
        (fun j hj y => hK₁ j hj y)).2 k hk x
      have hK1_le : K₁ ≤ max 1 (max K₁ K₂) := (le_max_left _ _).trans (le_max_right _ _)
      exact hS.trans (mul_le_mul_of_nonneg_right hK1_le (zpow_nonneg hFpos.le _))
  · refine ⟨dyadBumpC_contDiff.of_le (WithTop.coe_le_coe.mpr le_top), ?_, ?_⟩
    · intro t ht; exact dyadBumpC_eq_zero_of_not_mem ht
    · intro k hk t
      exact (hK₂ k hk t).trans ((le_max_right _ _).trans (le_max_right _ _))

/-! ### 3. Lossless 5-term `Y₂`-balance lemma (zero case splits downstream!) -/

/-- Optimal choice `Y₂ := max 1 (min Q (T₁ / T₂))` satisfies `1 ≤ Y₂ ≤ Q`,
`√(T₁ + T₂ * Y₂) ≤ √2 * (√T₁ + √T₂)`, and the lossless 5-term product bound! -/
theorem y2_balance_bound {Q T₁ T₂ Z₁ : ℝ} (hQ : 1 ≤ Q) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hZ₁ : 0 < Z₁) :
    let Y₂ : ℝ := max 1 (min Q (T₁ / T₂))
    1 ≤ Y₂ ∧ Y₂ ≤ Q ∧
    Real.sqrt (T₁ + T₂ * Y₂) ≤ Real.sqrt 2 * (Real.sqrt T₁ + Real.sqrt T₂) ∧
    (max 1 (Z₁ / Y₂)) ^ ((1 : ℝ) / 4) * Real.sqrt (T₁ + T₂ * Y₂) ≤
      Real.sqrt 2 * (Real.sqrt T₁ + Real.sqrt T₂ +
        Z₁ ^ ((1 : ℝ) / 4) * (Q ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
          T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) := by
  intro Y₂
  have hQpos : 0 < Q := by linarith only [hQ]
  have hY₂_ge1 : 1 ≤ Y₂ := le_max_left _ _
  have hY₂_leQ : Y₂ ≤ Q := max_le hQ (min_le_left _ _)
  have hT_le_2max : T₁ + T₂ * Y₂ ≤ 2 * max T₁ T₂ := by
    by_cases h12 : T₂ ≤ T₁
    · have hrat1 : 1 ≤ T₁ / T₂ := (one_le_div hT₂).mpr h12
      have hY_le : Y₂ ≤ T₁ / T₂ := max_le hrat1 (min_le_right _ _)
      have hmul : T₂ * Y₂ ≤ T₁ := (mul_le_mul_of_nonneg_left hY_le hT₂.le).trans_eq (mul_div_cancel₀ _ hT₂.ne')
      rw [max_eq_left h12]; linarith only [hmul]
    · push Not at h12
      have hrat1 : T₁ / T₂ ≤ 1 := (div_le_one hT₂).mpr h12.le
      have hY_eq : Y₂ = 1 := max_eq_left ((min_le_right _ _).trans hrat1)
      rw [hY_eq, mul_one, max_eq_right h12.le]; linarith only [h12]
  have hsqrt_le : Real.sqrt (T₁ + T₂ * Y₂) ≤ Real.sqrt 2 * (Real.sqrt T₁ + Real.sqrt T₂) := by
    have h1 : Real.sqrt (T₁ + T₂ * Y₂) ≤ Real.sqrt (2 * max T₁ T₂) := Real.sqrt_le_sqrt hT_le_2max
    rw [Real.sqrt_mul (by norm_num)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2))
    by_cases h12 : T₂ ≤ T₁
    · rw [max_eq_left h12]; linarith only [Real.sqrt_nonneg T₂]
    · push Not at h12; rw [max_eq_right h12.le]; linarith only [Real.sqrt_nonneg T₁]
  refine ⟨hY₂_ge1, hY₂_leQ, hsqrt_le, ?_⟩
  have hZ_pow_le : (max 1 (Z₁ / Y₂)) ^ ((1 : ℝ) / 4) ≤ 1 + (Z₁ / Y₂) ^ ((1 : ℝ) / 4) := by
    by_cases hZ : Z₁ / Y₂ ≤ 1
    · rw [max_eq_left hZ, Real.one_rpow]; linarith only [Real.rpow_nonneg (div_nonneg hZ₁.le (by linarith only [hY₂_ge1])) ((1 : ℝ) / 4)]
    · push Not at hZ; rw [max_eq_right hZ.le]; exact le_add_of_nonneg_left zero_le_one
  have hprod1 : (max 1 (Z₁ / Y₂)) ^ ((1 : ℝ) / 4) * Real.sqrt (T₁ + T₂ * Y₂) ≤
      Real.sqrt 2 * (Real.sqrt T₁ + Real.sqrt T₂) + (Z₁ / Y₂) ^ ((1 : ℝ) / 4) * Real.sqrt (T₁ + T₂ * Y₂) := by
    calc _ ≤ (1 + (Z₁ / Y₂) ^ ((1 : ℝ) / 4)) * Real.sqrt (T₁ + T₂ * Y₂) :=
          mul_le_mul_of_nonneg_right hZ_pow_le (Real.sqrt_nonneg _)
      _ = Real.sqrt (T₁ + T₂ * Y₂) + (Z₁ / Y₂) ^ ((1 : ℝ) / 4) * Real.sqrt (T₁ + T₂ * Y₂) := by ring
      _ ≤ _ := add_le_add hsqrt_le le_rfl
  refine hprod1.trans ?_
  have hpart2 : (Z₁ / Y₂) ^ ((1 : ℝ) / 4) * Real.sqrt (T₁ + T₂ * Y₂) ≤
      Real.sqrt 2 * (Z₁ ^ ((1 : ℝ) / 4) * (Q ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
        T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) := by
    by_cases h12 : T₂ ≤ T₁
    · have hrat1 : 1 ≤ T₁ / T₂ := (one_le_div hT₂).mpr h12
      have hY_eq : Y₂ = min Q (T₁ / T₂) := max_eq_right (le_min hQ hrat1)
      have hY_le : Y₂ ≤ T₁ / T₂ := hY_eq.le.trans (min_le_right _ _)
      have hTR_2T1 : Real.sqrt (T₁ + T₂ * Y₂) ≤ Real.sqrt 2 * Real.sqrt T₁ := by
        have hmul : T₂ * Y₂ ≤ T₁ := (mul_le_mul_of_nonneg_left hY_le hT₂.le).trans_eq (mul_div_cancel₀ _ hT₂.ne')
        exact (Real.sqrt_le_sqrt (by linarith only [hmul])).trans_eq (Real.sqrt_mul (by norm_num) T₁)
      have hZ_div : (Z₁ / Y₂) ^ ((1 : ℝ) / 4) = Z₁ ^ ((1 : ℝ) / 4) * Y₂ ^ (-(1 / 4 : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow hZ₁.le (inv_nonneg.mpr (by linarith only [hY₂_ge1])),
          Real.inv_rpow (by linarith only [hY₂_ge1]), ← Real.rpow_neg (by linarith only [hY₂_ge1])]
      rw [hZ_div]
      have hY_inv : Y₂ ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ ≤
          Q ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ + T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) := by
        by_cases hQmin : Q ≤ T₁ / T₂
        · have hYQ : Y₂ = Q := hY_eq.trans (min_eq_left hQmin)
          rw [hYQ]; linarith only [mul_nonneg (Real.rpow_nonneg hT₁.le ((1 : ℝ) / 4)) (Real.rpow_nonneg hT₂.le ((1 : ℝ) / 4))]
        · push Not at hQmin
          have hYT : Y₂ = T₁ / T₂ := hY_eq.trans (min_eq_right hQmin.le)
          rw [hYT, Real.rpow_neg (div_nonneg hT₁.le hT₂.le), Real.div_rpow hT₁.le hT₂.le, inv_div,
            Real.sqrt_eq_rpow]
          have heq : (T₂ ^ ((1 : ℝ) / 4) / T₁ ^ ((1 : ℝ) / 4)) * T₁ ^ ((1 : ℝ) / 2) =
              T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) := by
            have hT1_split : T₁ ^ ((1 : ℝ) / 2) = T₁ ^ ((1 : ℝ) / 4) * T₁ ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_add hT₁]; norm_num
            rw [hT1_split]; field_simp [(Real.rpow_pos_of_pos hT₁ _).ne']
          rw [heq]
          linarith only [mul_nonneg (Real.rpow_nonneg hQpos.le (-(1 / 4 : ℝ))) (Real.rpow_nonneg hT₁.le ((1 : ℝ) / 2))]
      calc (Z₁ ^ ((1 : ℝ) / 4) * Y₂ ^ (-(1 / 4 : ℝ))) * Real.sqrt (T₁ + T₂ * Y₂)
          ≤ (Z₁ ^ ((1 : ℝ) / 4) * Y₂ ^ (-(1 / 4 : ℝ))) * (Real.sqrt 2 * Real.sqrt T₁) :=
            mul_le_mul_of_nonneg_left hTR_2T1 (by positivity)
        _ = Real.sqrt 2 * (Z₁ ^ ((1 : ℝ) / 4) * (Y₂ ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁)) := by ring
        _ ≤ Real.sqrt 2 * (Z₁ ^ ((1 : ℝ) / 4) * (Q ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
              T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hZ₁.le _)) (Real.sqrt_nonneg 2)
            linarith only [hY_inv, Real.sqrt_nonneg T₂]
    · push Not at h12
      have hrat1 : T₁ / T₂ ≤ 1 := (div_le_one hT₂).mpr h12.le
      have hY_eq : Y₂ = 1 := max_eq_left ((min_le_right _ _).trans hrat1)
      rw [hY_eq, div_one, mul_one]
      have hTR_2T2 : Real.sqrt (T₁ + T₂) ≤ Real.sqrt 2 * Real.sqrt T₂ :=
        (Real.sqrt_le_sqrt (by linarith only [h12])).trans_eq (Real.sqrt_mul (by norm_num) T₂)
      calc Z₁ ^ ((1 : ℝ) / 4) * Real.sqrt (T₁ + T₂)
          ≤ Z₁ ^ ((1 : ℝ) / 4) * (Real.sqrt 2 * Real.sqrt T₂) :=
            mul_le_mul_of_nonneg_left hTR_2T2 (Real.rpow_nonneg hZ₁.le _)
        _ = Real.sqrt 2 * (Z₁ ^ ((1 : ℝ) / 4) * Real.sqrt T₂) := by ring
        _ ≤ Real.sqrt 2 * (Z₁ ^ ((1 : ℝ) / 4) * (Q ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
              T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hZ₁.le _)) (Real.sqrt_nonneg 2)
            have hnn1 : 0 ≤ Q ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ := by positivity
            have hnn2 : 0 ≤ T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) := by positivity
            linarith only [hnn1, hnn2]
  linarith only [hpart2, show Real.sqrt 2 * (Real.sqrt T₁ + Real.sqrt T₂) +
      Real.sqrt 2 * (Z₁ ^ ((1 : ℝ) / 4) * (Q ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
        T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) =
      Real.sqrt 2 * (Real.sqrt T₁ + Real.sqrt T₂ +
        Z₁ ^ ((1 : ℝ) / 4) * (Q ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
          T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) by ring]

/-! ### 4. Shared `ξ`-integrated Kuznetsov shell dispatcher for Case 1 & Case 2A (`bi` / `rb`) -/

private theorem s1_prod_coeffSq_le {d_f k_j : ℕ} {F_eff M_j M_tot C_τ δ K_Φ_const C_di ξ : ℝ}
    (hd_f : 1 ≤ d_f) (hFeff1 : 1 ≤ F_eff) (hMj1 : 1 ≤ M_j) (hMtot1 : 1 ≤ M_tot)
    (hδ : 0 < δ) (hCτ_pos : 0 < C_τ) (hKΦ_pos : 0 < K_Φ_const) (hCdi_pos : 0 < C_di)
    (hCτ : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C_τ * (m : ℝ) ^ (δ / 2))
    (Φ_arg : ℝ → ℂ) (hΦ0_bd : ∀ f : ℕ, ‖Φ_arg (f : ℝ)‖ ≤ K_Φ_const)
    (hDi0_bd : ∀ j : ℕ, ‖dyadPartInv k_j (j : ℝ)‖ ≤ C_di)
    (w : ℂ) (hw : ‖w‖ ≤ 1)
    (S_m : Finset ℕ) (hSm_rng : ∀ m ∈ S_m, 1 ≤ m ∧ (m : ℝ) ≤ 4 * M_tot) :
    coeffSq S_m (fun m => w *
        ∑ f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
          if d_f * f * j = m then
            Φ_arg (f : ℝ) * (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j)))
          else 0) ≤
      4 * C_τ * (4 * M_tot) ^ (δ / 2) * K_Φ_const ^ 2 * C_di ^ 2 * F_eff * M_j := by
  unfold coeffSq
  have hper_m (m : ℕ) (hm : m ∈ S_m) :
      ‖w * ∑ f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
          if d_f * f * j = m then
            Φ_arg (f : ℝ) * (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j)))
          else 0‖ ^ 2 ≤
        (C_τ * (4 * M_tot) ^ (δ / 2)) *
          ∑ f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
            if d_f * f * j = m then K_Φ_const ^ 2 * C_di ^ 2 else 0 := by
    obtain ⟨hm1, hm_le⟩ := hSm_rng m hm
    set Act := (((Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd) ×ˢ Finset.Icc 1 ⌊2 * M_j⌋₊).filter (fun fj => d_f * fj.1 * fj.2 = m)
    have hAct_card : (Act.card : ℝ) ≤ C_τ * (4 * M_tot) ^ (δ / 2) := by
      have hinj : Set.InjOn (fun fj : ℕ × ℕ => fj.1) (Act : Set (ℕ × ℕ)) := fun x hx y hy hxy => by
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        have hdx_pos : 0 < d_f * x.1 := Nat.mul_pos hd_f (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1).1).1
        have h1 : x.1 = y.1 := hxy
        rw [← h1] at hy'
        exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left hdx_pos (hx'.trans hy'.symm))
      have himg : Act.image (fun fj : ℕ × ℕ => fj.1) ⊆ m.divisors := fun f hf => by
        obtain ⟨fj, hfj, rfl⟩ := Finset.mem_image.mp hf
        exact Nat.mem_divisors.mpr ⟨⟨d_f * fj.2, by
          have h := (Finset.mem_filter.mp hfj).2; rw [← h]; ring⟩, by omega⟩
      have hc1 : Act.card ≤ m.divisors.card := by
        rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg
      exact ((Nat.cast_le.mpr hc1).trans (hCτ m hm1)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le (by positivity)) hCτ_pos.le)
    have hsum_eq :
        (∑ f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
          if d_f * f * j = m then Φ_arg (f : ℝ) * (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) else 0) =
        ∑ fj ∈ Act, Φ_arg (fj.1 : ℝ) * (dyadPartInv k_j (fj.2 : ℝ) * crossCuspExp (-ξ * Real.log ((fj.2 : ℝ) / M_j))) := by
      rw [← Finset.sum_product', ← Finset.sum_filter]
    have hnorm_le :
        ‖w * ∑ f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
            if d_f * f * j = m then Φ_arg (f : ℝ) * (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) else 0‖ ≤
          (Act.card : ℝ) * (K_Φ_const * C_di) := by
      rw [norm_mul, hsum_eq]
      have h1 := (mul_le_mul_of_nonneg_right hw (norm_nonneg (∑ fj ∈ Act,
        Φ_arg (fj.1 : ℝ) * (dyadPartInv k_j (fj.2 : ℝ) * crossCuspExp (-ξ * Real.log ((fj.2 : ℝ) / M_j)))))).trans_eq (one_mul _)
      refine h1.trans ((norm_sum_le _ _).trans ?_)
      calc _ ≤ ∑ _fj ∈ Act, (K_Φ_const * C_di) := Finset.sum_le_sum fun fj _ => by
            rw [norm_mul, norm_mul, crossCuspExp_norm, mul_one]
            exact mul_le_mul (hΦ0_bd fj.1) (hDi0_bd fj.2) (norm_nonneg _) hKΦ_pos.le
        _ = (Act.card : ℝ) * (K_Φ_const * C_di) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_act : (Act.card : ℝ) * (K_Φ_const ^ 2 * C_di ^ 2) =
        ∑ f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
          if d_f * f * j = m then K_Φ_const ^ 2 * C_di ^ 2 else 0 := by
      rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ ((Act.card : ℝ) * (K_Φ_const * C_di)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = (Act.card : ℝ) * ((Act.card : ℝ) * (K_Φ_const ^ 2 * C_di ^ 2)) := by ring
      _ ≤ (C_τ * (4 * M_tot) ^ (δ / 2)) * ((Act.card : ℝ) * (K_Φ_const ^ 2 * C_di ^ 2)) :=
          mul_le_mul_of_nonneg_right hAct_card (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      _ = _ := by rw [hsum_act]
  have hcF : (((Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd).card : ℝ) ≤ 2 * F_eff := by
    have h1 : ((Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd).card ≤ ⌊2 * F_eff⌋₊ :=
      (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith only [hFeff1]))
  have hcM : ((Finset.Icc 1 ⌊2 * M_j⌋₊).card : ℝ) ≤ 2 * M_j := by
    have h1 : (Finset.Icc 1 ⌊2 * M_j⌋₊).card ≤ ⌊2 * M_j⌋₊ := by rw [Nat.card_Icc]; omega
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith only [hMj1]))
  have hCτM_nn : 0 ≤ C_τ * (4 * M_tot) ^ (δ / 2) :=
    mul_nonneg hCτ_pos.le (Real.rpow_nonneg (by linarith only [hMtot1]) _)
  have hKC_nn : 0 ≤ K_Φ_const ^ 2 * C_di ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc _ ≤ ∑ m ∈ S_m, (C_τ * (4 * M_tot) ^ (δ / 2)) *
          ∑ f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
            if d_f * f * j = m then K_Φ_const ^ 2 * C_di ^ 2 else 0 := Finset.sum_le_sum hper_m
    _ = (C_τ * (4 * M_tot) ^ (δ / 2)) *
          ∑ f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
            ∑ m ∈ S_m, if d_f * f * j = m then K_Φ_const ^ 2 * C_di ^ 2 else 0 := by
        rw [← Finset.mul_sum]; refine congrArg ((C_τ * (4 * M_tot) ^ (δ / 2)) * ·) ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => Finset.sum_comm
    _ ≤ (C_τ * (4 * M_tot) ^ (δ / 2)) *
          ∑ _f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd, ∑ _j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, (K_Φ_const ^ 2 * C_di ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun j _ => ?_) hCτM_nn
        by_cases hm : d_f * f * j ∈ S_m
        · rw [Finset.sum_eq_single (d_f * f * j)]
          · rw [ite_eq_left rfl]
          · intro m _ hne; rw [ite_eq_right (Ne.symm hne)]
          · intro hnot; exact absurd hm hnot
        · rw [Finset.sum_eq_zero (fun m hm' => ite_eq_right (fun (heq : d_f * f * j = m) => hm (heq ▸ hm')))]
          exact hKC_nn
    _ = (C_τ * (4 * M_tot) ^ (δ / 2)) *
          ((((Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd).card : ℝ) * (((Finset.Icc 1 ⌊2 * M_j⌋₊).card : ℝ) * (K_Φ_const ^ 2 * C_di ^ 2))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_τ * (4 * M_tot) ^ (δ / 2)) * ((2 * F_eff) * ((2 * M_j) * (K_Φ_const ^ 2 * C_di ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hcF (mul_le_mul_of_nonneg_right hcM hKC_nn)
            (mul_nonneg (Nat.cast_nonneg _) hKC_nn) (by linarith only [hFeff1])) hCτM_nn
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- Unified `ξ`-integrated Kuznetsov shell bound for Case 1 & Case 2A (general `d_f ∣ g_tot * p.1 * p.2`
and direct `C_arg ≥ 1`): integrates `mellinSep_j_c_identity` over `ξ : ℝ`, handles `F' / d_f < 1`
automatically via `unitBump1`, dispatches between `bfi_kuz_bilateral_avg_factored_dvd_bound` (`bi`)
and `bfi_kuz_right_bilateral_bound` (`rb`), and eliminates `Y₂` via `y2_balance_bound`! -/
theorem s1_nonzero_kuz_shell_bi_or_rb_dvd {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_sh : ℝ, 0 < C_sh ∧
      ∀ (U₀ scale g_tot d_f : ℕ), 1 ≤ U₀ → 1 ≤ scale → 1 ≤ g_tot → 1 ≤ d_f → Odd d_f →
      let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
      ∀ (R₀ S₀ : ℝ), 1 ≤ R₀ → 1 ≤ S₀ →
      ∀ (Pairs : Finset (ℕ × ℕ)) (r_f s_f : (ℕ × ℕ) → ℕ),
        (∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2 ∧
          Odd (r_f p) ∧ Odd (s_f p) ∧ (r_f p).Coprime (s_f p) ∧
          r_f p * s_f p = g_tot * p.1 * p.2 ∧
          R₀ ≤ (r_f p : ℝ) ∧ (r_f p : ℝ) ≤ 16 * R₀ ∧
          S₀ ≤ (s_f p : ℝ) ∧ (s_f p : ℝ) ≤ 16 * S₀) →
        (∀ p ∈ Pairs, d_f ∣ g_tot * p.1 * p.2) →
      ∀ (εp : (ℕ × ℕ) → ℤ), (∀ p ∈ Pairs, |εp p| = 1) →
      ∀ (w_p : ℝ → (ℕ × ℕ) → ℂ), (∀ p ∈ Pairs, Continuous (fun ξ => w_p ξ p)) →
        (∀ ξ, ∀ p ∈ Pairs, ‖w_p ξ p‖ ≤ 1) →
      ∀ (v k_j : ℕ) (C_arg F' B N₀ y_j Kw : ℝ),
        1 ≤ C_arg → 1 ≤ F' → (d_f : ℝ) ≤ 2 * F' →
        1 ≤ B → 1 ≤ N₀ → N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ) → 0 ≤ Kw →
      ∀ (W₁ W₂ : ℝ → ℂ),
        ContDiff ℝ 4 W₁ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        let F_eff : ℝ := max 1 (F' / (d_f : ℝ))
        let M_j : ℝ := (2 : ℝ) ^ k_j
        let M_tot : ℝ := (d_f : ℝ) * F_eff * M_j
        let N_tot : ℝ := (2 : ℝ) ^ v * N₀
        let X_ref : ℝ := 4 * Real.pi * Real.sqrt (M_tot * N_tot) / (S₀ * C_arg * Real.sqrt R₀)
        let Z_ref : ℝ := max 1 ((4 * Real.pi / X_ref) ^ 2)
        let T₁ : ℝ := (max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 *
          min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))
        let T₂ : ℝ := B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * N₀ / Q_lev
        let can_bil : Prop := B ≤ 4 * (U₀ : ℝ) ∧ 4 * (d_f : ℝ) * F_eff ≤ Q_lev ∧
          M_tot ≤ Q_lev ∧ ((d_f : ℝ) * F_eff) ^ 3 * M_j ≤ Q_lev ^ (2 - δ)
        ‖∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
          (∑ p ∈ Pairs, w_p ξ p *
            ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
            ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
              dispPhiTightS (((d_f * f : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 scale p.1 p.2 n *
              geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) (d_f * f * j) (2 ^ v * n))‖ ≤
          C_sh * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
            ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
            if can_bil then
              Real.sqrt ((Q_lev / (d_f : ℝ)) * F_eff * M_j) *
                (Real.sqrt T₁ + Real.sqrt T₂ +
                  (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) *
                    (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                      T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂))
            else
              (1 + 4 * M_tot / Q_lev) * (4 * M_tot) ^ (δ / 4) *
                Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) *
                (U₀ : ℝ) * Real.sqrt (F_eff * M_j) *
                ((Real.sqrt T₁ + Real.sqrt T₂ +
                    Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                      T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
                  (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂)) := by
  obtain ⟨C_bi, hCbi_pos, hBi⟩ := bfi_kuz_bilateral_avg_factored_dvd_bound hδ
  obtain ⟨C_rb, hCrb_pos, hRb⟩ := bfi_kuz_right_bilateral_bound hδ
  obtain ⟨C_sep, hCsep_pos, hSep⟩ := exists_mellinSepInvS32_fourier_bound_N 20
  obtain ⟨C_sm, hCsm1, hTight, hD0⟩ := exists_dispPhiTight_and_dyad0_C4_bound
  obtain ⟨C_ub, hCub1, hUb⟩ := exists_unitBump1_C4_bound
  obtain ⟨C_di, hCdi_pos, hDi⟩ := exists_dyadPartInv_C4_bound
  obtain ⟨C_τ, hCτ_pos, hCτ⟩ := nat_divisors_card_le_rpow (η := δ / 2) (by positivity)
  set K_Φ_const : ℝ := max C_sm C_ub
  have hKΦ_pos : 0 < K_Φ_const := lt_of_lt_of_le zero_lt_one (le_max_of_le_left hCsm1)
  set C_sh_val : ℝ := Real.pi * C_sep * Real.sqrt 2 *
    max (C_bi * K_Φ_const * (2000000 * C_di) * C_sm)
      (C_rb * C_sm * (2 * Real.sqrt C_τ * K_Φ_const * C_di))
  refine ⟨max 1 C_sh_val, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro U₀ scale g_tot d_f hU₀ hscale hg_pos hd_f hd_odd Q_lev R₀ S₀ hR₀ hS₀
    Pairs r_f s_f hPairs hdvd εp hεp w_p hwp_cont hwp v k_j C_arg F' B N₀ y_j Kw
    hC_arg hF' hdf_le hB1 hN1 hN2 hKw W₁ W₂ hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd
    F_eff M_j M_tot N_tot X_ref Z_ref T₁ T₂ can_bil
  have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
  have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  have hg1 : (1 : ℝ) ≤ (g_tot : ℝ) := by exact_mod_cast hg_pos
  have hdf1 : (1 : ℝ) ≤ (d_f : ℝ) := by exact_mod_cast hd_f
  have hQlev1 : 1 ≤ Q_lev := by
    unfold Q_lev
    exact one_le_mul_of_one_le_of_one_le hg1 (one_le_pow₀ hU1)
  have hFeff1 : 1 ≤ F_eff := le_max_left _ _
  have hMj1 : 1 ≤ M_j := one_le_pow₀ (by norm_num)
  have hMtot1 : 1 ≤ M_tot := by
    unfold M_tot; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hdf1 hFeff1) hMj1
  have hNtot1 : 1 ≤ N_tot := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hN1
  have hXref_pos : 0 < X_ref := by unfold X_ref; positivity
  have hZref1 : 1 ≤ Z_ref := le_max_left _ _
  have hT₁_pos : 0 < T₁ := by
    unfold T₁
    have hmin_pos : 0 < min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) := lt_min zero_lt_one (by positivity)
    have hmax_pos : 0 < max 1 (B / (U₀ : ℝ)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hT₂_pos : 0 < T₂ := by
    unfold T₂
    have hmax_pos : 0 < max 1 ((U₀ : ℝ) / B) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  -- Define `Φ_arg` matching `dispPhiTightS ((d_f * f) / F')` on ALL `f ∈ (Icc 1 ⌊2 * F'⌋₊).filter Odd`!
  let Φ_arg : ℝ → ℂ :=
    if 1 ≤ F' / (d_f : ℝ) then fun x => dispPhiTightS (x / F_eff)
    else fun x => dispPhiTightS ((d_f : ℝ) / F') * unitBump1 x
  have hΦ_props : ContDiff ℝ 4 Φ_arg ∧ (∀ x ∉ Set.Icc (F_eff / 2) (2 * F_eff), Φ_arg x = 0) ∧
      (∀ k ≤ 4, ∀ x : ℝ, ‖iteratedDeriv k Φ_arg x‖ ≤ K_Φ_const * F_eff ^ (-(k : ℤ))) := by
    dsimp only [Φ_arg]
    split_ifs with h1
    · obtain ⟨hsm, hsupp, hbd⟩ := hTight F_eff hFeff1
      exact ⟨hsm, hsupp, fun k hk x => (hbd k hk x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
    · push Not at h1
      have hFeq : F_eff = 1 := max_eq_left h1.le
      refine ⟨contDiff_const.mul (unitBump1_contDiff.of_le (by simp)), ?_, ?_⟩
      · intro x hx
        rw [hFeq] at hx
        have hnot32 : x ∉ Set.Icc (1 / 2 : ℝ) (3 / 2) := fun hm => hx ⟨hm.1, by linarith only [hm.2]⟩
        dsimp only; rw [unitBump1_eq_zero_of_not_mem hnot32, mul_zero]
      · intro k hk x
        rw [iteratedDeriv_const_mul_field, norm_mul, hFeq, one_zpow, mul_one]
        have hdp1 : ‖dispPhiTightS ((d_f : ℝ) / F')‖ ≤ 1 := by
          rw [dispPhiTightS_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dispPhiTight_nonneg _)]
          exact dispPhiTight_le_one _
        calc ‖dispPhiTightS ((d_f : ℝ) / F')‖ * ‖iteratedDeriv k unitBump1 x‖
            ≤ 1 * C_ub := mul_le_mul hdp1 (hUb k hk x) (norm_nonneg _) zero_le_one
          _ ≤ K_Φ_const := by rw [one_mul]; exact le_max_right _ _
  have hΦ_eq_sum (ξ : ℝ) (p : ℕ × ℕ) :
      (∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
        ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
        ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
          dispPhiTightS (((d_f * f : ℕ) : ℝ) / F') *
          (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
          bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 scale p.1 p.2 n *
          geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) (d_f * f * j) (2 ^ v * n)) =
      ∑ f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd,
        ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
        ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
          Φ_arg (f : ℝ) *
          (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
          bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 scale p.1 p.2 n *
          geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) (d_f * f * j) (2 ^ v * n) := by
    have hFeff_le : F_eff ≤ F' := max_le hF' (div_le_self (by linarith only [hF']) hdf1)
    have hsub : (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd ⊆ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd :=
      Finset.filter_subset_filter Odd (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith only [hFeff_le])))
    have hpt_f (f : ℕ) (hf : f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd) :
        dispPhiTightS (((d_f * f : ℕ) : ℝ) / F') = Φ_arg (f : ℝ) := by
      dsimp only [Φ_arg]
      split_ifs with h1
      · have hFeq : F_eff = F' / (d_f : ℝ) := max_eq_right h1
        rw [hFeq]; congr 1; push_cast; field_simp [show (d_f : ℝ) ≠ 0 by positivity, show F' ≠ 0 by positivity]
      · push Not at h1
        have hFeq : F_eff = 1 := max_eq_left h1.le
        have hf_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1
        have hf_le2 : f ≤ 2 := by rw [hFeq] at hf_icc; exact hf_icc.2.trans (by norm_num)
        have hf_odd : Odd f := (Finset.mem_filter.mp hf).2
        have hf1 : f = 1 := by rcases hf_odd with ⟨m, rfl⟩; omega
        subst hf1; simp [unitBump1_apply_one]
    symm
    refine Finset.sum_subset_zero_on_sdiff hsub (fun f hf => ?_) (fun f hf => by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => ?_
      rw [hpt_f f hf])
    have hmem := Finset.mem_sdiff.mp hf
    have hf1 : 1 ≤ f := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem.1).1).1
    have hf_gt : ⌊2 * F_eff⌋₊ < f := by
      by_contra hle; exact hmem.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf1, by omega⟩, (Finset.mem_filter.mp hmem.1).2⟩)
    have hfR : 2 * F_eff < (f : ℝ) := (Nat.lt_floor_add_one (2 * F_eff)).trans_le (by exact_mod_cast hf_gt)
    have hgt2 : 2 < ((d_f * f : ℕ) : ℝ) / F' := by
      push_cast
      rw [lt_div_iff₀ (by positivity)]
      have h1 : F' / (d_f : ℝ) ≤ F_eff := le_max_right _ _
      have h2 : 2 * F' ≤ 2 * (d_f : ℝ) * F_eff := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (d_f : ℝ))
        have heq : 2 * (d_f : ℝ) * (F' / (d_f : ℝ)) = 2 * F' := by field_simp [show (d_f : ℝ) ≠ 0 by positivity]
        linarith only [this, heq]
      have h3 : 2 * (d_f : ℝ) * F_eff < (d_f : ℝ) * (f : ℝ) := by nlinarith only [hfR, hdf1]
      linarith only [h2, h3]
    have hzero : dispPhiTightS (((d_f * f : ℕ) : ℝ) / F') = 0 := by
      rw [dispPhiTightS_apply, dispPhiTight_eq_zero_of_not_mem (fun hm => by linarith only [hm.2, hgt2]),
        Complex.ofReal_zero]
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun n _ => by rw [hzero]; ring
  -- Core integrand function `G ξ` and integrability + pointwise bound!
  let G : ℝ → ℂ := fun ξ =>
    ∑ p ∈ Pairs, w_p ξ p *
      ∑ f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd,
      ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
      ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
        Φ_arg (f : ℝ) *
        (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
        bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 scale p.1 p.2 n *
        geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) (d_f * f * j) (2 ^ v * n)
  have hG_eq (ξ : ℝ) :
      (∑ p ∈ Pairs, w_p ξ p *
        ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
        ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
        ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
          dispPhiTightS (((d_f * f : ℕ) : ℝ) / F') *
          (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
          bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 scale p.1 p.2 n *
          geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) (d_f * f * j) (2 ^ v * n)) = G ξ :=
    Finset.sum_congr rfl fun p _ => by rw [hΦ_eq_sum ξ p]
  have hG_cont : Continuous G := by
    unfold G
    refine continuous_finset_sum_kuz Pairs fun p hp => (hwp_cont p hp).mul <|
      continuous_finset_sum_kuz _ fun f _ => continuous_finset_sum_kuz _ fun j _ =>
        continuous_finset_sum_kuz _ fun n _ => ?_
    have hc1 : Continuous (fun ξ : ℝ => crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) := by
      unfold crossCuspExp; fun_prop
    have hc2 : Continuous (fun ξ : ℝ => geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) (d_f * f * j) (2 ^ v * n)) := by
      unfold geomDisp
      refine continuous_finset_sum_kuz _ fun c _ => ?_
      split_ifs
      · unfold crossCuspExp; fun_prop
      · exact continuous_const
    exact ((continuous_const.mul (continuous_const.mul hc1)).mul continuous_const).mul hc2
  -- Define the RHS core `B_rhs` (independent of `ξ`)!
  set B_branch : ℝ :=
    if can_bil then
      Real.sqrt ((Q_lev / (d_f : ℝ)) * F_eff * M_j) *
        (Real.sqrt T₁ + Real.sqrt T₂ +
          (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) *
            (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
              T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂))
    else
      (1 + 4 * M_tot / Q_lev) * (4 * M_tot) ^ (δ / 4) *
        Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) *
        (U₀ : ℝ) * Real.sqrt (F_eff * M_j) *
        ((Real.sqrt T₁ + Real.sqrt T₂ +
            Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
              T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
          (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂))
  have hBbr_nn : 0 ≤ B_branch := by unfold B_branch; split_ifs <;> positivity
  set C_core : ℝ := Real.sqrt 2 *
    max (C_bi * K_Φ_const * (2000000 * C_di) * C_sm)
      (C_rb * C_sm * (2 * Real.sqrt C_τ * K_Φ_const * C_di))
  have hCcore_nn : 0 ≤ C_core := by unfold C_core; positivity
  set B_tot : ℝ := (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
    ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
    Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 * B_branch
  have hBtot_nn : 0 ≤ B_tot := by unfold B_tot; positivity
  -- Pointwise bound on `‖G ξ‖ ≤ C_core * (1 + |ξ|)^18 * B_tot`!
  have hG_bd (ξ : ℝ) : ‖G ξ‖ ≤ C_core * (1 + |ξ|) ^ 18 * B_tot := by
    by_cases hbil : can_bil
    · -- Branch 1: `bfi_kuz_bilateral_avg_factored_bound`!
      obtain ⟨hB2, h4F, hFM, hcube⟩ := hbil
      set Y₁ : ℝ := Q_lev / ((d_f : ℝ) * F_eff)
      have hY₁_ge1 : 1 ≤ Y₁ := (one_le_div (by positivity)).mpr (by nlinarith only [h4F, hdf1, hFeff1])
      have hFY₁ : (d_f : ℝ) * F_eff * Y₁ ≤ Q_lev := by
        unfold Y₁; rw [mul_div_cancel₀ _ (by positivity)]
      obtain ⟨hY₂_ge1, hY₂_leQ, _, hY₂_prod⟩ := y2_balance_bound hQlev1 hT₁_pos hT₂_pos
        (show 0 < Z_ref / Y₁ by positivity)
      set Y₂ : ℝ := max 1 (min Q_lev (T₁ / T₂))
      let W_ξ : ℝ → ℂ := fun x => if 0 < x then dyadPartInv k_j x * crossCuspExp (-ξ * Real.log (x / M_j)) else 0
      obtain ⟨hWξ_sm, hWξ_supp, hWξ_bd⟩ := smooth_mul_logExp_deriv_bound_C4 (W := dyadPartInv k_j) (M := M_j) (K := C_di)
        hMj1 hCdi_pos.le ((dyadPartInv_contDiff k_j).of_le (by simp))
        (fun x hx => dyadPartInv_eq_zero_of_not_mem hx) (fun k hk x => hDi k_j k hk x) (-ξ)
      dsimp only at hWξ_sm hWξ_supp hWξ_bd
      have hG_rew : G ξ = ∑ p ∈ Pairs, w_p ξ p *
          ∑ f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd,
          ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
          ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
            Φ_arg (f : ℝ) * W_ξ (j : ℝ) *
            bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 scale p.1 p.2 n *
            geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) (d_f * f * j) (2 ^ v * n) := by
        refine Finset.sum_congr rfl fun p _ => congrArg (w_p ξ p * ·) <|
          Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun n _ => ?_
        have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        dsimp only [W_ξ]; rw [ite_eq_left hjpos]
      rw [hG_rew]
      have hbi_app := hBi U₀ scale g_tot d_f hU₀ hscale hg_pos hd_f hd_odd R₀ S₀ hR₀ hS₀
        Pairs r_f s_f hPairs hdvd εp hεp (w_p ξ) (hwp ξ) v C_arg F_eff M_j B N₀ Y₁ Y₂
        K_Φ_const (2000000 * C_di * (1 + |-ξ|) ^ 4) C_sm Kw 0 0 (-ξ)
        hC_arg hFeff1 hMj1 h4F hFM hcube hY₁_ge1 hFY₁ hB1 hB2 hN1 hN2 hY₂_ge1 hY₂_leQ
        hKΦ_pos.le (by positivity) (by linarith only [hCsm1]) hKw
        Φ_arg W_ξ dyadBumpC W₁ W₂
        hΦ_props.1 hΦ_props.2.1 hΦ_props.2.2 hWξ_sm hWξ_supp hWξ_bd
        hD0.1 hD0.2.1 hD0.2.2 hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd
      simp only [abs_neg, abs_zero, mul_zero, zero_mul, sub_zero, add_zero, one_pow, mul_one] at hbi_app
      have hZ_eq : Z_ref / (Y₁ * Y₂) = (Z_ref / Y₁) / Y₂ := (div_div Z_ref Y₁ Y₂).symm
      have hZY1_eq : Z_ref / Y₁ = Z_ref * ((d_f : ℝ) * F_eff) / Q_lev := by
        unfold Y₁; field_simp [show (d_f : ℝ) ≠ 0 by positivity, show F_eff ≠ 0 by positivity, show Q_lev ≠ 0 by positivity]
      have hTR_le :
          (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
            B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev ≤ T₁ + T₂ * Y₂ := by
        have h1 : (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) ≤ T₁ := by
          unfold T₁
          have hge1 : (1 : ℝ) ≤ (max 1 (B / (U₀ : ℝ))) ^ 2 := one_le_pow₀ (le_max_left _ _)
          have hmin_nn : 0 ≤ min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) := le_min zero_le_one (by positivity)
          have := mul_le_mul_of_nonneg_right hge1 (mul_nonneg (mul_nonneg (sq_nonneg (U₀ : ℝ)) (sq_nonneg B)) hmin_nn)
          linarith only [this, show (1 : ℝ) * ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) =
            (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) by ring,
            show (max 1 (B / (U₀ : ℝ))) ^ 2 * ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) =
            (max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) by ring]
        have h2 : B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev = T₂ * Y₂ := by
          unfold T₂; ring
        linarith only [h1, h2]
      have hY2_step :
          (max 1 (Z_ref / (Y₁ * Y₂))) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
              B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev) ≤
          Real.sqrt 2 * (Real.sqrt T₁ + Real.sqrt T₂ +
            (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) *
              (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ + T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) := by
        rw [hZ_eq]
        exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTR_le) (by positivity)).trans (by rw [← hZY1_eq]; exact hY₂_prod)
      have hbil' : can_bil := ⟨hB2, h4F, hFM, hcube⟩
      have hBbr_eq : B_branch = Real.sqrt ((Q_lev / (d_f : ℝ)) * F_eff * M_j) *
          (Real.sqrt T₁ + Real.sqrt T₂ +
            (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) *
              (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ + T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) :=
        ite_eq_left hbil'
      have hC_le : Real.sqrt 2 * (C_bi * K_Φ_const * (2000000 * C_di) * C_sm) ≤ C_core := by
        unfold C_core; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg 2)
      have hpow18 : (1 + |ξ|) ^ 14 * (1 + |ξ|) ^ 4 = (1 + |ξ|) ^ 18 := by ring
      have hQ_def : (g_tot : ℝ) * (U₀ : ℝ) ^ 2 = Q_lev := rfl
      have hM_def : (d_f : ℝ) * F_eff * M_j = M_tot := rfl
      have hN_def : (2 : ℝ) ^ v * N₀ = N_tot := rfl
      have hX_def : 4 * Real.pi * Real.sqrt (M_tot * N_tot) / (S₀ * C_arg * Real.sqrt R₀) = X_ref := rfl
      have hZ_def : max 1 ((4 * Real.pi / X_ref) ^ 2) = Z_ref := rfl
      rw [hQ_def, hM_def, hN_def, hX_def, hZ_def] at hbi_app
      refine hbi_app.trans ?_
      calc _ = C_bi * K_Φ_const * (2000000 * C_di) * C_sm * ((1 + |ξ|) ^ 14 * (1 + |ξ|) ^ 4) *
            ((1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
              Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
              Real.sqrt ((Q_lev / (d_f : ℝ)) * F_eff * M_j)) *
            ((max 1 (Z_ref / (Y₁ * Y₂))) ^ ((1 : ℝ) / 4) *
              Real.sqrt ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
                B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev)) := by ac_rfl
        _ ≤ C_bi * K_Φ_const * (2000000 * C_di) * C_sm * (1 + |ξ|) ^ 18 *
            ((1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
              Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
              Real.sqrt ((Q_lev / (d_f : ℝ)) * F_eff * M_j)) *
            (Real.sqrt 2 * (Real.sqrt T₁ + Real.sqrt T₂ +
              (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) *
                (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ + T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂))) := by
            rw [hpow18]
            exact mul_le_mul_of_nonneg_left hY2_step (by positivity)
        _ = (Real.sqrt 2 * (C_bi * K_Φ_const * (2000000 * C_di) * C_sm)) * (1 + |ξ|) ^ 18 * B_tot := by
            unfold B_tot; rw [hBbr_eq]; ac_rfl
        _ ≤ C_core * (1 + |ξ|) ^ 18 * B_tot := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (by positivity)) hBtot_nn
    · -- Branch 2: `bfi_kuz_right_bilateral_bound`!
      obtain ⟨hY₂_ge1, hY₂_leQ, hY₂_sqrt, hY₂_prod⟩ := y2_balance_bound hQlev1 hT₁_pos hT₂_pos
        (show 0 < Z_ref by positivity)
      set Y₂ : ℝ := max 1 (min Q_lev (T₁ / T₂))
      set S_m : Finset ℕ := (Finset.Icc 1 ⌊4 * M_tot⌋₊).filter (fun m => M_tot / 4 ≤ (m : ℝ))
      let a_c (p : ℕ × ℕ) (m : ℕ) : ℂ := w_p ξ p *
        ∑ f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
          if d_f * f * j = m then Φ_arg (f : ℝ) * (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) else 0
      set A_sq : ℝ := 4 * C_τ * (4 * M_tot) ^ (δ / 2) * K_Φ_const ^ 2 * C_di ^ 2 * F_eff * M_j
      have hAsq_nn : 0 ≤ A_sq := by unfold A_sq; positivity
      have hSm_rng (m : ℕ) (hm : m ∈ S_m) : M_tot / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 4 * M_tot := by
        have hf := Finset.mem_filter.mp hm
        exact ⟨hf.2, (Nat.cast_le.mpr (Finset.mem_Icc.mp hf.1).2).trans (Nat.floor_le (by positivity))⟩
      have hG_rew : G ξ = ∑ p ∈ Pairs, ∑ m ∈ S_m, ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
          a_c p m * bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 scale p.1 p.2 n *
            geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) m (2 ^ v * n) := by
        unfold G; refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [a_c]
        simp_rw [mul_assoc (w_p ξ p), ← Finset.mul_sum]
        congr 1
        have hswapL :
            (∑ f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
              ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
                Φ_arg (f : ℝ) * (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 scale p.1 p.2 n *
                geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) (d_f * f * j) (2 ^ v * n)) =
            ∑ f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
              (Φ_arg (f : ℝ) * (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j)))) *
              ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
                bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 scale p.1 p.2 n *
                geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) (d_f * f * j) (2 ^ v * n) := by
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun j _ => ?_
          simp_rw [mul_assoc (Φ_arg (f : ℝ) * _), ← Finset.mul_sum]
        have hswapR :
            (∑ m ∈ S_m, ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
              (∑ f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                if d_f * f * j = m then Φ_arg (f : ℝ) * (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) else 0) *
              bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 scale p.1 p.2 n *
              geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) m (2 ^ v * n)) =
            ∑ m ∈ S_m,
              (∑ f ∈ (Finset.Icc 1 ⌊2 * F_eff⌋₊).filter Odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                if d_f * f * j = m then Φ_arg (f : ℝ) * (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) else 0) *
              ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
                bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 scale p.1 p.2 n *
                geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) m (2 ^ v * n) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [hswapL, hswapR]
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        symm
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f hf => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj => ?_
        by_cases h0 : Φ_arg (f : ℝ) * dyadPartInv k_j (j : ℝ) = 0
        · have hterm0 : Φ_arg (f : ℝ) * (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) = 0 := by
            rw [← mul_assoc, h0, zero_mul]
          rw [hterm0, zero_mul]; refine Finset.sum_eq_zero fun m _ => by split_ifs <;> simp
        · have hf_mem : (f : ℝ) ∈ Set.Icc (F_eff / 2) (2 * F_eff) := by
            by_contra hnot; exact h0 (by rw [hΦ_props.2.1 _ hnot, zero_mul])
          have hj_mem : (j : ℝ) ∈ Set.Icc (M_j / 2) (2 * M_j) := by
            by_contra hnot; exact h0 (by rw [dyadPartInv_eq_zero_of_not_mem hnot, mul_zero])
          have hm_mem : d_f * f * j ∈ S_m := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
              ⟨Nat.mul_pos (Nat.mul_pos hd_f (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1) (Finset.mem_Icc.mp hj).1,
               Nat.le_floor ?_⟩, ?_⟩
            · push_cast; unfold M_tot
              calc (d_f : ℝ) * (f : ℝ) * (j : ℝ) ≤ (d_f : ℝ) * (2 * F_eff) * (2 * M_j) := by
                    have hf0 : 0 ≤ (f : ℝ) := Nat.cast_nonneg _
                    gcongr; exact hf_mem.2; exact hj_mem.2
                _ = 4 * ((d_f : ℝ) * F_eff * M_j) := by ring
            · push_cast; unfold M_tot
              calc (d_f : ℝ) * F_eff * M_j / 4 = (d_f : ℝ) * (F_eff / 2) * (M_j / 2) := by ring
                _ ≤ (d_f : ℝ) * (f : ℝ) * (j : ℝ) := by
                    have hF0 : 0 ≤ F_eff / 2 := by linarith only [hFeff1]
                    gcongr; exact hf_mem.1; exact hj_mem.1
          rw [Finset.sum_eq_single (d_f * f * j)]
          · rw [ite_eq_left rfl]
          · intro m _ hne; rw [ite_eq_right (Ne.symm hne)]
          · intro hnot; exact absurd hm_mem hnot
      -- Bound `coeffSq S_m (a_c p) ≤ A_sq` via divisor-count CS (`s1_prod_coeffSq_le`)!
      have ha_sq (p : ℕ × ℕ) (hp : p ∈ Pairs) : coeffSq S_m (a_c p) ≤ A_sq :=
        s1_prod_coeffSq_le hd_f hFeff1 hMj1 hMtot1 hδ hCτ_pos hKΦ_pos hCdi_pos hCτ
          Φ_arg (fun f => by simpa [iteratedDeriv_zero] using hΦ_props.2.2 0 (by decide) (f : ℝ))
          (fun j => by simpa [iteratedDeriv_zero] using hDi k_j 0 (by decide) (j : ℝ))
          (w_p ξ p) (hwp ξ p hp) S_m (fun m hm => ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, (hSm_rng m hm).2⟩)
      rw [hG_rew]
      have hrb_app := hRb U₀ scale g_tot hU₀ hscale hg_pos R₀ S₀ hR₀ hS₀
        Pairs r_f s_f hPairs εp hεp v C_arg M_tot B N₀ Y₂ A_sq C_sm Kw 0 0 (-ξ)
        hC_arg hMtot1 hB1 hN1 hN2 hY₂_ge1 hY₂_leQ hAsq_nn (by linarith only [hCsm1]) hKw
        S_m a_c hSm_rng ha_sq dyadBumpC W₁ W₂
        hD0.1 hD0.2.1 hD0.2.2 hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd
      simp only [abs_neg, abs_zero, mul_zero, zero_mul, sub_zero, add_zero, one_pow, mul_one] at hrb_app
      have hTR_eq :
          (max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
            B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev = T₁ + T₂ * Y₂ := by
        unfold T₁ T₂; ring
      rw [hTR_eq] at hrb_app
      have hsqA : Real.sqrt A_sq = (2 * Real.sqrt C_τ * K_Φ_const * C_di) * (4 * M_tot) ^ (δ / 4) * Real.sqrt (F_eff * M_j) := by
        have h1 : A_sq = (2 * Real.sqrt C_τ * K_Φ_const * C_di * (4 * M_tot) ^ (δ / 4)) ^ 2 * (F_eff * M_j) := by
          unfold A_sq
          have hCτ_sq : Real.sqrt C_τ ^ 2 = C_τ := Real.sq_sqrt hCτ_pos.le
          have h4M_sq : ((4 * M_tot) ^ (δ / 4)) ^ 2 = (4 * M_tot) ^ (δ / 2) := by
            rw [← Real.rpow_natCast ((4 * M_tot) ^ (δ / 4)) 2, ← Real.rpow_mul (by positivity)]; ring_nf
          simp only [mul_pow, hCτ_sq, h4M_sq]; ring
        rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have hY2_comb :
          ((max 1 (Z_ref / Y₂)) ^ ((1 : ℝ) / 4) + (1 + 4 * N₀ / Q_lev)) * Real.sqrt (T₁ + T₂ * Y₂) ≤
          Real.sqrt 2 * ((Real.sqrt T₁ + Real.sqrt T₂ +
              Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
            (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂)) := by
        rw [add_mul]
        have h2 := mul_le_mul_of_nonneg_left hY₂_sqrt (by positivity : 0 ≤ 1 + 4 * N₀ / Q_lev)
        linarith only [hY₂_prod, h2]
      have hpow6_18 : (1 + |ξ|) ^ 6 ≤ (1 + |ξ|) ^ 18 :=
        pow_le_pow_right₀ (by linarith only [abs_nonneg ξ]) (by decide : 6 ≤ 18)
      have hBbr_eq : B_branch = (1 + 4 * M_tot / Q_lev) * (4 * M_tot) ^ (δ / 4) *
          Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) * (U₀ : ℝ) * Real.sqrt (F_eff * M_j) *
          ((Real.sqrt T₁ + Real.sqrt T₂ +
              Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
            (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂)) := ite_eq_right hbil
      have hC_le : Real.sqrt 2 * (C_rb * C_sm * (2 * Real.sqrt C_τ * K_Φ_const * C_di)) ≤ C_core := by
        unfold C_core; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg 2)
      have hQ_def : (g_tot : ℝ) * (U₀ : ℝ) ^ 2 = Q_lev := rfl
      have hN_def : (2 : ℝ) ^ v * N₀ = N_tot := rfl
      have hX_def : 4 * Real.pi * Real.sqrt (M_tot * N_tot) / (S₀ * C_arg * Real.sqrt R₀) = X_ref := rfl
      have hZ_def : max 1 ((4 * Real.pi / X_ref) ^ 2) = Z_ref := rfl
      rw [hQ_def, hN_def, hX_def, hZ_def] at hrb_app
      refine hrb_app.trans ?_
      rw [hsqA]
      calc _ = C_rb * C_sm * (2 * Real.sqrt C_τ * K_Φ_const * C_di) * (1 + |ξ|) ^ 6 *
            ((1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
              Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
              (1 + 4 * M_tot / Q_lev) * (4 * M_tot) ^ (δ / 4) *
              Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) * (U₀ : ℝ) * Real.sqrt (F_eff * M_j)) *
            (((max 1 (Z_ref / Y₂)) ^ ((1 : ℝ) / 4) + (1 + 4 * N₀ / Q_lev)) * Real.sqrt (T₁ + T₂ * Y₂)) := by ac_rfl
        _ ≤ C_rb * C_sm * (2 * Real.sqrt C_τ * K_Φ_const * C_di) * (1 + |ξ|) ^ 6 *
            ((1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
              Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
              (1 + 4 * M_tot / Q_lev) * (4 * M_tot) ^ (δ / 4) *
              Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) * (U₀ : ℝ) * Real.sqrt (F_eff * M_j)) *
            (Real.sqrt 2 * ((Real.sqrt T₁ + Real.sqrt T₂ +
                Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                  T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
              (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂))) :=
            mul_le_mul_of_nonneg_left hY2_comb (by positivity)
        _ ≤ C_rb * C_sm * (2 * Real.sqrt C_τ * K_Φ_const * C_di) * (1 + |ξ|) ^ 18 *
            ((1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
              Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
              (1 + 4 * M_tot / Q_lev) * (4 * M_tot) ^ (δ / 4) *
              Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) * (U₀ : ℝ) * Real.sqrt (F_eff * M_j)) *
            (Real.sqrt 2 * ((Real.sqrt T₁ + Real.sqrt T₂ +
                Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                  T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
              (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow6_18 (by positivity)) (by positivity))
              (by positivity)
        _ = (Real.sqrt 2 * (C_rb * C_sm * (2 * Real.sqrt C_τ * K_Φ_const * C_di))) * (1 + |ξ|) ^ 18 * B_tot := by
            unfold B_tot; rw [hBbr_eq]; ac_rfl
        _ ≤ C_core * (1 + |ξ|) ^ 18 * B_tot :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (by positivity)) hBtot_nn
  -- Integrate over `ξ : ℝ` using `‖𝓕 (mellinSepInvS32 y_j) ξ‖ ≤ C_sep / (1 + |ξ|)^20`!
  have hpt_ξ (ξ : ℝ) :
      ‖𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) * G ξ‖ ≤
        (C_sep * C_core * B_tot) * (1 + ξ ^ 2)⁻¹ := by
    rw [norm_mul, norm_mul, crossCuspExp_norm, mul_one]
    have hsq : 1 + ξ ^ 2 ≤ (1 + |ξ|) ^ 2 := by have := sq_abs ξ; nlinarith only [this, abs_nonneg ξ]
    have hrat : (1 + |ξ|) ^ 18 / (1 + |ξ|) ^ 20 ≤ (1 + ξ ^ 2)⁻¹ := by
      have hdiv : (1 + |ξ|) ^ 18 / (1 + |ξ|) ^ 20 = ((1 + |ξ|) ^ 2)⁻¹ := by
        have hpos : (0 : ℝ) < 1 + |ξ| := by positivity
        field_simp [hpos.ne']
      rw [hdiv]; exact inv_anti₀ (by positivity) hsq
    calc ‖𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ‖ * ‖G ξ‖
        ≤ (C_sep / (1 + |ξ|) ^ 20) * (C_core * (1 + |ξ|) ^ 18 * B_tot) :=
          mul_le_mul (hSep y_j ξ) (hG_bd ξ) (norm_nonneg _) (by positivity)
      _ = (C_sep * C_core * B_tot) * ((1 + |ξ|) ^ 18 / (1 + |ξ|) ^ 20) := by
          simp only [div_eq_mul_inv]; ac_rfl
      _ ≤ (C_sep * C_core * B_tot) * (1 + ξ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hrat (mul_nonneg (mul_nonneg hCsep_pos.le hCcore_nn) hBtot_nn)
  have hint_dom : Integrable (fun ξ : ℝ => (C_sep * C_core * B_tot) * (1 + ξ ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  have hcont_tot : Continuous (fun ξ : ℝ => 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) * G ξ) := by
    have hF : Continuous (𝓕 (mellinSepInvS32 y_j : ℝ → ℂ)) := by
      have h := (𝓕 (mellinSepInvS32 y_j) : 𝓢(ℝ, ℂ)).continuous
      have heq : (𝓕 (mellinSepInvS32 y_j : ℝ → ℂ)) = ⇑(𝓕 (mellinSepInvS32 y_j) : 𝓢(ℝ, ℂ)) := by
        funext u; exact congrFun (SchwartzMap.fourier_coe (mellinSepInvS32 y_j)).symm u
      rw [heq]; exact h
    have hE : Continuous (fun ξ : ℝ => crossCuspExp (ξ * Real.log 4)) := by unfold crossCuspExp; fun_prop
    exact (hF.mul hE).mul hG_cont
  have hint_tot : Integrable (fun ξ : ℝ => 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) * G ξ) :=
    hint_dom.mono' hcont_tot.aestronglyMeasurable (Eventually.of_forall hpt_ξ)
  have hrew_int :
      (∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
        (∑ p ∈ Pairs, w_p ξ p *
          ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
          ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
            dispPhiTightS (((d_f * f : ℕ) : ℝ) / F') *
            (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
            bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 scale p.1 p.2 n *
            geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) (d_f * f * j) (2 ^ v * n))) =
      ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) * G ξ :=
    integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; rw [hG_eq ξ])
  rw [hrew_int]
  calc ‖∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) * G ξ‖
      ≤ ∫ ξ : ℝ, ‖𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) * G ξ‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : ℝ, (C_sep * C_core * B_tot) * (1 + ξ ^ 2)⁻¹ :=
        integral_mono hint_tot.norm hint_dom hpt_ξ
    _ = (Real.pi * C_sep * C_core) * B_tot := by
        rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring
    _ ≤ max 1 C_sh_val * B_tot := by
        refine mul_le_mul_of_nonneg_right ?_ hBtot_nn
        exact le_trans (by unfold C_sh_val C_core; ring_nf; exact le_rfl) (le_max_right _ _)
    _ = _ := by unfold B_tot B_branch; simp only [mul_assoc]

/-- Specialization of `s1_nonzero_kuz_shell_bi_or_rb_dvd` when `g_tot = c_r * d_f` and `C_arg = C_s / d_f`. -/
theorem s1_nonzero_kuz_shell_bi_or_rb {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_sh : ℝ, 0 < C_sh ∧
      ∀ (U₀ scale c_r d_f : ℕ), 1 ≤ U₀ → 1 ≤ scale → 1 ≤ c_r → 1 ≤ d_f → Odd d_f →
      let g_tot : ℕ := c_r * d_f
      let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
      ∀ (R₀ S₀ : ℝ), 1 ≤ R₀ → 1 ≤ S₀ →
      ∀ (Pairs : Finset (ℕ × ℕ)) (r_f s_f : (ℕ × ℕ) → ℕ),
        (∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2 ∧
          Odd (r_f p) ∧ Odd (s_f p) ∧ (r_f p).Coprime (s_f p) ∧
          r_f p * s_f p = g_tot * p.1 * p.2 ∧
          R₀ ≤ (r_f p : ℝ) ∧ (r_f p : ℝ) ≤ 16 * R₀ ∧
          S₀ ≤ (s_f p : ℝ) ∧ (s_f p : ℝ) ≤ 16 * S₀) →
      ∀ (εp : (ℕ × ℕ) → ℤ), (∀ p ∈ Pairs, |εp p| = 1) →
      ∀ (w_p : ℝ → (ℕ × ℕ) → ℂ), (∀ p ∈ Pairs, Continuous (fun ξ => w_p ξ p)) →
        (∀ ξ, ∀ p ∈ Pairs, ‖w_p ξ p‖ ≤ 1) →
      ∀ (v k_j : ℕ) (C_s F' B N₀ y_j Kw : ℝ),
        1 ≤ C_s / (d_f : ℝ) → 1 ≤ F' → (d_f : ℝ) ≤ 2 * F' →
        1 ≤ B → 1 ≤ N₀ → N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ) → 0 ≤ Kw →
      ∀ (W₁ W₂ : ℝ → ℂ),
        ContDiff ℝ 4 W₁ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        let F_eff : ℝ := max 1 (F' / (d_f : ℝ))
        let M_j : ℝ := (2 : ℝ) ^ k_j
        let C_arg : ℝ := C_s / (d_f : ℝ)
        let M_tot : ℝ := (d_f : ℝ) * F_eff * M_j
        let N_tot : ℝ := (2 : ℝ) ^ v * N₀
        let X_ref : ℝ := 4 * Real.pi * Real.sqrt (M_tot * N_tot) / (S₀ * C_arg * Real.sqrt R₀)
        let Z_ref : ℝ := max 1 ((4 * Real.pi / X_ref) ^ 2)
        let T₁ : ℝ := (max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 *
          min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))
        let T₂ : ℝ := B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * N₀ / Q_lev
        let can_bil : Prop := B ≤ 4 * (U₀ : ℝ) ∧ 4 * (d_f : ℝ) * F_eff ≤ Q_lev ∧
          M_tot ≤ Q_lev ∧ ((d_f : ℝ) * F_eff) ^ 3 * M_j ≤ Q_lev ^ (2 - δ)
        ‖∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
          (∑ p ∈ Pairs, w_p ξ p *
            ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
            ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
              dispPhiTightS (((d_f * f : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 scale p.1 p.2 n *
              geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) (d_f * f * j) (2 ^ v * n))‖ ≤
          C_sh * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
            ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
            if can_bil then
              Real.sqrt ((Q_lev / (d_f : ℝ)) * F_eff * M_j) *
                (Real.sqrt T₁ + Real.sqrt T₂ +
                  (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) *
                    (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                      T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂))
            else
              (1 + 4 * M_tot / Q_lev) * (4 * M_tot) ^ (δ / 4) *
                Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) *
                (U₀ : ℝ) * Real.sqrt (F_eff * M_j) *
                ((Real.sqrt T₁ + Real.sqrt T₂ +
                    Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                      T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
                  (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂)) := by
  obtain ⟨C_sh, hCsh_pos, hSh⟩ := s1_nonzero_kuz_shell_bi_or_rb_dvd hδ
  refine ⟨C_sh, hCsh_pos, ?_⟩
  intro U₀ scale c_r d_f hU₀ hscale hc_r hd_f hd_odd g_tot Q_lev R₀ S₀ hR₀ hS₀
    Pairs r_f s_f hPairs εp hεp w_p hwp_cont hwp v k_j C_s F' B N₀ y_j Kw hC_arg hF' hdf_le hB1 hN1 hN2 hKw
    W₁ W₂ hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd
  exact hSh U₀ scale (c_r * d_f) d_f hU₀ hscale (Nat.mul_pos hc_r hd_f) hd_f hd_odd R₀ S₀ hR₀ hS₀
    Pairs r_f s_f hPairs (fun p _ => ⟨c_r * p.1 * p.2, by ring⟩) εp hεp w_p
    hwp_cont hwp
    v k_j (C_s / (d_f : ℝ)) F' B N₀ y_j Kw hC_arg hF' hdf_le hB1 hN1 hN2 hKw
    W₁ W₂ hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd

/-! ### 5. Shared `ξ`-integrated Kuznetsov shell dispatcher for Case 2B (`rb` only, `p`-dependent Left twist!) -/

set_option maxHeartbeats 1200000 in
/-- Unified `ξ`-integrated Kuznetsov shell bound for Case 2B:
absorbs arbitrary unit-modulus `p`-dependent Left twists `a_twist p j` (`‖a_twist p j‖ ≤ 1`,
e.g. `w_p p * s1InvPhaseBfi f₁ (s_base p) j`) directly into `bfi_kuz_right_bilateral_bound`
with NO `B ≤ 4 * U₀` cap, and eliminates `Y₂` via `y2_balance_bound`! -/
theorem s1_nonzero_kuz_shell_rb_only {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_rb2 : ℝ, 0 < C_rb2 ∧
      ∀ (U₀ scale g_tot : ℕ), 1 ≤ U₀ → 1 ≤ scale → 1 ≤ g_tot →
      let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
      ∀ (R₀ S₀ : ℝ), 1 ≤ R₀ → 1 ≤ S₀ →
      ∀ (Pairs : Finset (ℕ × ℕ)) (r_f s_f : (ℕ × ℕ) → ℕ),
        (∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2 ∧
          Odd (r_f p) ∧ Odd (s_f p) ∧ (r_f p).Coprime (s_f p) ∧
          r_f p * s_f p = g_tot * p.1 * p.2 ∧
          R₀ ≤ (r_f p : ℝ) ∧ (r_f p : ℝ) ≤ 16 * R₀ ∧
          S₀ ≤ (s_f p : ℝ) ∧ (s_f p : ℝ) ≤ 16 * S₀) →
      ∀ (εp : (ℕ × ℕ) → ℤ), (∀ p ∈ Pairs, |εp p| = 1) →
      ∀ (a_twist : ℝ → (ℕ × ℕ) → ℕ → ℂ),
        (∀ p ∈ Pairs, ∀ j, Continuous (fun ξ => a_twist ξ p j)) →
        (∀ ξ, ∀ p ∈ Pairs, ∀ j, ‖a_twist ξ p j‖ ≤ 1) →
      ∀ (v k_j : ℕ) (C_arg B N₀ y_j Kw : ℝ),
        1 ≤ C_arg → 1 ≤ B → 1 ≤ N₀ → N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ) → 0 ≤ Kw →
      ∀ (W₁ W₂ : ℝ → ℂ),
        ContDiff ℝ 4 W₁ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        let M_j : ℝ := (2 : ℝ) ^ k_j
        let N_tot : ℝ := (2 : ℝ) ^ v * N₀
        let X_ref : ℝ := 4 * Real.pi * Real.sqrt (M_j * N_tot) / (S₀ * C_arg * Real.sqrt R₀)
        let Z_ref : ℝ := max 1 ((4 * Real.pi / X_ref) ^ 2)
        let T₁ : ℝ := (max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 *
          min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))
        let T₂ : ℝ := B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * N₀ / Q_lev
        ‖∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
          (∑ p ∈ Pairs,
            ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
            ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
              a_twist ξ p j *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 scale p.1 p.2 n *
              geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) j (2 ^ v * n))‖ ≤
          C_rb2 * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
            ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            (1 + 4 * M_j / Q_lev) * Real.sqrt ((Nat.log 2 ⌊4 * M_j⌋₊ + 2 : ℕ) : ℝ) *
            Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
            (U₀ : ℝ) * Real.sqrt M_j *
            ((Real.sqrt T₁ + Real.sqrt T₂ +
                Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                  T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
              (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂)) := by
  obtain ⟨C_rb, hCrb_pos, hRb⟩ := bfi_kuz_right_bilateral_bound hδ
  obtain ⟨C_sep, hCsep_pos, hSep⟩ := exists_mellinSepInvS32_fourier_bound_N 8
  obtain ⟨C_sm, hCsm1, _, hD0⟩ := exists_dispPhiTight_and_dyad0_C4_bound
  obtain ⟨C_di, hCdi_pos, hDi⟩ := exists_dyadPartInv_C4_bound
  set C_core : ℝ := Real.sqrt 2 * (C_rb * C_sm * (Real.sqrt 2 * C_di))
  set C_val : ℝ := Real.pi * C_sep * C_core
  refine ⟨max 1 C_val, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro U₀ scale g_tot hU₀ hscale hg_tot Q_lev R₀ S₀ hR₀ hS₀ Pairs r_f s_f hPairs εp hεp
    a_twist htw_cont htw v k_j C_arg B N₀ y_j Kw hC_arg hB1 hN1 hN2 hKw
    W₁ W₂ hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd M_j N_tot X_ref Z_ref T₁ T₂
  have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
  have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  have hg1 : (1 : ℝ) ≤ (g_tot : ℝ) := by exact_mod_cast hg_tot
  have hQlev1 : 1 ≤ Q_lev := by unfold Q_lev; exact one_le_mul_of_one_le_of_one_le hg1 (one_le_pow₀ hU1)
  have hMj1 : 1 ≤ M_j := one_le_pow₀ (by norm_num)
  have hNtot1 : 1 ≤ N_tot := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hN1
  have hXref_pos : 0 < X_ref := by unfold X_ref; positivity
  have hZref1 : 1 ≤ Z_ref := le_max_left _ _
  have hT₁_pos : 0 < T₁ := by
    unfold T₁
    have hmin_pos : 0 < min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) := lt_min zero_lt_one (by positivity)
    have hmax_pos : 0 < max 1 (B / (U₀ : ℝ)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hT₂_pos : 0 < T₂ := by
    unfold T₂
    have hmax_pos : 0 < max 1 ((U₀ : ℝ) / B) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  obtain ⟨hY₂_ge1, hY₂_leQ, hY₂_sqrt, hY₂_prod⟩ := y2_balance_bound hQlev1 hT₁_pos hT₂_pos (show 0 < Z_ref by positivity)
  set Y₂ : ℝ := max 1 (min Q_lev (T₁ / T₂))
  set S_m : Finset ℕ := (Finset.Icc 1 ⌊2 * M_j⌋₊).filter (fun j => M_j / 2 ≤ (j : ℝ))
  have hSm_sub : S_m ⊆ Finset.Icc 1 ⌊2 * M_j⌋₊ := Finset.filter_subset _ _
  have hSm_rng (j : ℕ) (hj : j ∈ S_m) : M_j / 4 ≤ (j : ℝ) ∧ (j : ℝ) ≤ 4 * M_j := by
    have hf := Finset.mem_filter.mp hj
    have hle : (j : ℝ) ≤ 2 * M_j := (Nat.cast_le.mpr (Finset.mem_Icc.mp hf.1).2).trans (Nat.floor_le (by positivity))
    exact ⟨by linarith only [hf.2, hMj1], by linarith only [hle, hMj1]⟩
  let G : ℝ → ℂ := fun ξ =>
    ∑ p ∈ Pairs,
      ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
      ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
        a_twist ξ p j *
        (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
        bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 scale p.1 p.2 n *
        geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) j (2 ^ v * n)
  have hG_cont : Continuous G := by
    unfold G
    refine continuous_finset_sum_kuz Pairs fun p hp => continuous_finset_sum_kuz _ fun j _ =>
      continuous_finset_sum_kuz _ fun n _ => ?_
    have hc1 : Continuous (fun ξ : ℝ => crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) := by
      unfold crossCuspExp; fun_prop
    have hc2 : Continuous (fun ξ : ℝ => geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) j (2 ^ v * n)) := by
      unfold geomDisp; refine continuous_finset_sum_kuz _ fun c _ => ?_; split_ifs
      · unfold crossCuspExp; fun_prop
      · exact continuous_const
    exact (((htw_cont p hp j).mul (continuous_const.mul hc1)).mul continuous_const).mul hc2
  set B_tot : ℝ := (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
    ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
    (1 + 4 * M_j / Q_lev) * Real.sqrt ((Nat.log 2 ⌊4 * M_j⌋₊ + 2 : ℕ) : ℝ) *
    Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
    (U₀ : ℝ) * Real.sqrt M_j *
    ((Real.sqrt T₁ + Real.sqrt T₂ +
        Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
          T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
      (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂))
  have hBtot_nn : 0 ≤ B_tot := by unfold B_tot; positivity
  have hG_bd (ξ : ℝ) : ‖G ξ‖ ≤ C_core * (1 + |ξ|) ^ 6 * B_tot := by
    let a_c (p : ℕ × ℕ) (j : ℕ) : ℂ :=
      a_twist ξ p j * (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j)))
    have hG_sub : G ξ = ∑ p ∈ Pairs, ∑ j ∈ S_m, ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
        a_c p j * bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 scale p.1 p.2 n *
          geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) j (2 ^ v * n) := by
      unfold G; refine Finset.sum_congr rfl fun p _ => ?_
      symm; refine Finset.sum_subset hSm_sub fun j hj hnot => ?_
      have hlt : (j : ℝ) < M_j / 2 := by
        by_contra hge; push Not at hge; exact hnot (Finset.mem_filter.mpr ⟨hj, hge⟩)
      have hd0 : dyadPartInv k_j (j : ℝ) = 0 := dyadPartInv_eq_zero_of_not_mem (fun hm => by linarith only [hm.1, hlt])
      exact Finset.sum_eq_zero fun n _ => by dsimp only [a_c]; rw [hd0]; ring
    have ha_sq (p : ℕ × ℕ) (hp : p ∈ Pairs) : coeffSq S_m (a_c p) ≤ 2 * C_di ^ 2 * M_j := by
      unfold coeffSq
      calc (∑ j ∈ S_m, ‖a_c p j‖ ^ 2)
          ≤ ∑ _j ∈ S_m, C_di ^ 2 := Finset.sum_le_sum fun j _ => by
              dsimp only [a_c]; rw [norm_mul, norm_mul, crossCuspExp_norm, mul_one]
              have hdi0 : ‖dyadPartInv k_j (j : ℝ)‖ ≤ C_di := by
                simpa [iteratedDeriv_zero] using hDi k_j 0 (by decide) (j : ℝ)
              have h1 : ‖a_twist ξ p j‖ * ‖dyadPartInv k_j (j : ℝ)‖ ≤ C_di :=
                (mul_le_mul (htw ξ p hp j) hdi0 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
              exact pow_le_pow_left₀ (by positivity) h1 2
        _ = (S_m.card : ℝ) * C_di ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * M_j) * C_di ^ 2 := by
            have hc : (S_m.card : ℝ) ≤ 2 * M_j :=
              ((Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega))).trans
                (Nat.floor_le (by positivity)))
            exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
        _ = 2 * C_di ^ 2 * M_j := by ring
    rw [hG_sub]
    have hrb_app := hRb U₀ scale g_tot hU₀ hscale hg_tot R₀ S₀ hR₀ hS₀
      Pairs r_f s_f hPairs εp hεp v C_arg M_j B N₀ Y₂ (2 * C_di ^ 2 * M_j) C_sm Kw 0 0 (-ξ)
      hC_arg hMj1 hB1 hN1 hN2 hY₂_ge1 hY₂_leQ (by positivity) (by linarith only [hCsm1]) hKw
      S_m a_c hSm_rng ha_sq dyadBumpC W₁ W₂
      hD0.1 hD0.2.1 hD0.2.2 hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd
    simp only [abs_neg, abs_zero, mul_zero, zero_mul, sub_zero, add_zero, one_pow, mul_one] at hrb_app
    have hTR_eq :
        (max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
          B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev = T₁ + T₂ * Y₂ := by
      unfold T₁ T₂; ring
    rw [hTR_eq] at hrb_app
    have hsqA : Real.sqrt (2 * C_di ^ 2 * M_j) = Real.sqrt 2 * C_di * Real.sqrt M_j := by
      have h1 : 2 * C_di ^ 2 * M_j = (Real.sqrt 2 * C_di) ^ 2 * M_j := by
        symm; rw [mul_pow, Real.sq_sqrt (by norm_num)]
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hY2_comb :
        ((max 1 (Z_ref / Y₂)) ^ ((1 : ℝ) / 4) + (1 + 4 * N₀ / Q_lev)) * Real.sqrt (T₁ + T₂ * Y₂) ≤
        Real.sqrt 2 * ((Real.sqrt T₁ + Real.sqrt T₂ +
            Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
              T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
          (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂)) := by
      rw [add_mul]
      have h2 := mul_le_mul_of_nonneg_left hY₂_sqrt (by positivity : 0 ≤ 1 + 4 * N₀ / Q_lev)
      linarith only [hY₂_prod, h2]
    have hQ_def : (g_tot : ℝ) * (U₀ : ℝ) ^ 2 = Q_lev := rfl
    have hN_def : (2 : ℝ) ^ v * N₀ = N_tot := rfl
    have hX_def : 4 * Real.pi * Real.sqrt (M_j * N_tot) / (S₀ * C_arg * Real.sqrt R₀) = X_ref := rfl
    have hZ_def : max 1 ((4 * Real.pi / X_ref) ^ 2) = Z_ref := rfl
    rw [hQ_def, hN_def, hX_def, hZ_def] at hrb_app
    refine hrb_app.trans ?_
    rw [hsqA]
    calc _ = C_rb * C_sm * (Real.sqrt 2 * C_di) * (1 + |ξ|) ^ 6 *
          ((1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            (1 + 4 * M_j / Q_lev) * Real.sqrt ((Nat.log 2 ⌊4 * M_j⌋₊ + 2 : ℕ) : ℝ) *
            Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 * (U₀ : ℝ) * Real.sqrt M_j) *
          (((max 1 (Z_ref / Y₂)) ^ ((1 : ℝ) / 4) + (1 + 4 * N₀ / Q_lev)) * Real.sqrt (T₁ + T₂ * Y₂)) := by ac_rfl
      _ ≤ C_rb * C_sm * (Real.sqrt 2 * C_di) * (1 + |ξ|) ^ 6 *
          ((1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            (1 + 4 * M_j / Q_lev) * Real.sqrt ((Nat.log 2 ⌊4 * M_j⌋₊ + 2 : ℕ) : ℝ) *
            Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 * (U₀ : ℝ) * Real.sqrt M_j) *
          (Real.sqrt 2 * ((Real.sqrt T₁ + Real.sqrt T₂ +
              Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
            (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂))) :=
          mul_le_mul_of_nonneg_left hY2_comb (by positivity)
      _ = C_core * (1 + |ξ|) ^ 6 * B_tot := by unfold C_core B_tot; ac_rfl
  have hpt_ξ (ξ : ℝ) :
      ‖𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) * G ξ‖ ≤
        (C_sep * C_core * B_tot) * (1 + ξ ^ 2)⁻¹ := by
    rw [norm_mul, norm_mul, crossCuspExp_norm, mul_one]
    have hsq : 1 + ξ ^ 2 ≤ (1 + |ξ|) ^ 2 := by have := sq_abs ξ; nlinarith only [this, abs_nonneg ξ]
    have hrat : (1 + |ξ|) ^ 6 / (1 + |ξ|) ^ 8 ≤ (1 + ξ ^ 2)⁻¹ := by
      have hdiv : (1 + |ξ|) ^ 6 / (1 + |ξ|) ^ 8 = ((1 + |ξ|) ^ 2)⁻¹ := by
        have hpos : (0 : ℝ) < 1 + |ξ| := by positivity
        field_simp [hpos.ne']
      rw [hdiv]; exact inv_anti₀ (by positivity) hsq
    calc ‖𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ‖ * ‖G ξ‖
        ≤ (C_sep / (1 + |ξ|) ^ 8) * (C_core * (1 + |ξ|) ^ 6 * B_tot) :=
          mul_le_mul (hSep y_j ξ) (hG_bd ξ) (norm_nonneg _) (by positivity)
      _ = (C_sep * C_core * B_tot) * ((1 + |ξ|) ^ 6 / (1 + |ξ|) ^ 8) := by
          simp only [div_eq_mul_inv]; ac_rfl
      _ ≤ (C_sep * C_core * B_tot) * (1 + ξ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hrat (by unfold C_core; positivity)
  have hint_dom : Integrable (fun ξ : ℝ => (C_sep * C_core * B_tot) * (1 + ξ ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  have hcont_tot : Continuous (fun ξ : ℝ => 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) * G ξ) := by
    have hF : Continuous (𝓕 (mellinSepInvS32 y_j : ℝ → ℂ)) := by
      have h := (𝓕 (mellinSepInvS32 y_j) : 𝓢(ℝ, ℂ)).continuous
      have heq : (𝓕 (mellinSepInvS32 y_j : ℝ → ℂ)) = ⇑(𝓕 (mellinSepInvS32 y_j) : 𝓢(ℝ, ℂ)) := by
        funext u; exact congrFun (SchwartzMap.fourier_coe (mellinSepInvS32 y_j)).symm u
      rw [heq]; exact h
    have hE : Continuous (fun ξ : ℝ => crossCuspExp (ξ * Real.log 4)) := by unfold crossCuspExp; fun_prop
    exact (hF.mul hE).mul hG_cont
  have hint_tot : Integrable (fun ξ : ℝ => 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) * G ξ) :=
    hint_dom.mono' hcont_tot.aestronglyMeasurable (Eventually.of_forall hpt_ξ)
  calc ‖∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) * G ξ‖
      ≤ ∫ ξ : ℝ, ‖𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) * G ξ‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : ℝ, (C_sep * C_core * B_tot) * (1 + ξ ^ 2)⁻¹ :=
        integral_mono hint_tot.norm hint_dom hpt_ξ
    _ = C_val * B_tot := by rw [integral_const_mul, integral_univ_inv_one_add_sq]; unfold C_val; ring
    _ ≤ max 1 C_val * B_tot := mul_le_mul_of_nonneg_right (le_max_right _ _) hBtot_nn
    _ = _ := by unfold B_tot; simp only [mul_assoc]

end
end Bfi47
