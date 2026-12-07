import Mathlib
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2
import Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrh
import Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.Helpers

/-!
# Major-arc main term lower bound for `SingleNPrimeSquareConditionalBridgeGrh`

Splits the major-arc sum at `R₁ = max R₁_const ⌈(log M)^((2 C₂ + 2)/θ)⌉₊`:
1. Tail `R₁ < r ≤ R₀` is bounded using the assumed `S_P` estimate and `totient_inv_rpow_le (θ/2)`.
2. Head `1 ≤ r ≤ R₁` uses odd-`r` parity cancellation, double summation by parts (`tail_integral_V_sq_le`),
   `GrhProgressionError` + Abel summation (`sum_phi_vonMangoldt_ap_diff`), and the Euler-product
   lower bound for `∑ f(r)` over odd squarefree `r ≤ R₁`.
-/

namespace Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.MajorMain

open scoped BigOperators
open Complex MeasureTheory Finset Filter Topology
open Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux
open Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrhAux hiding e e_add e_zero e_int e_add_int norm_e conj_e e_continuous
open Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.Helpers

noncomputable section

def S_P_fn (φ : ℝ → ℝ) (M : ℕ) (θ : ℝ) : ℂ :=
  Finset.sum (Finset.Icc 1 M) (fun n =>
    ((φ ((n : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      SingleNSquareShiftFiveHalvesGrhAux.e ((n : ℝ) ^ 2 * θ))

lemma S_P_continuous (φ : ℝ → ℝ) (M : ℕ) : Continuous (S_P_fn φ M) := by
  unfold S_P_fn
  exact cont_finset_sum _ fun _ _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

lemma S_P_periodic (φ : ℝ → ℝ) (M : ℕ) : Function.Periodic (S_P_fn φ M) 1 := by
  intro θ
  unfold S_P_fn
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : (n : ℝ) ^ 2 * (θ + 1) = (n : ℝ) ^ 2 * θ + (((n : ℤ) ^ 2 : ℤ) : ℝ) := by
    push_cast; ring
  rw [h, SingleNSquareShiftFiveHalvesGrhAux.e_add_int]

/-! ## Section 1: Elementary rpow-series tail and initial-segment bounds via weighted AM-GM -/

lemma amgm_sub_pow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (r : ℕ) (hr : 2 ≤ r) :
    ((r - 1 : ℕ) : ℝ) ^ (-α) - (r : ℝ) ^ (-α) ≥ α * (r : ℝ) ^ (-1 - α) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrm1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrm1_eq : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  set u : ℝ := ((r - 1 : ℕ) : ℝ) / (r : ℝ)
  have hu_pos : 0 < u := div_pos hrm1_pos hr_pos
  have hu_eq : 1 - u = 1 / (r : ℝ) := by
    dsimp only [u]; rw [hrm1_eq]; field_simp [hr_pos.ne']; ring
  have ham := Real.geom_mean_le_arith_mean2_weighted hα0.le (by linarith : 0 ≤ 1 - α)
    hu_pos.le zero_le_one (by ring : α + (1 - α) = 1)
  simp only [Real.one_rpow, mul_one] at ham
  have ham2 : u ^ α ≤ 1 - α / (r : ℝ) := by
    have hrw : α * u + (1 - α) = 1 - α * (1 - u) := by ring
    rw [hrw, hu_eq, mul_one_div] at ham
    exact ham
  have h1sub_pos : 0 < 1 - α / (r : ℝ) := by
    have : α / (r : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hr_pos]
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    linarith
  have hinv_le : (1 + α / (r : ℝ)) * (1 - α / (r : ℝ)) ≤ 1 := by
    have : (1 + α / (r : ℝ)) * (1 - α / (r : ℝ)) = 1 - (α / (r : ℝ)) ^ 2 := by ring
    nlinarith [sq_nonneg (α / (r : ℝ))]
  have hpow_neg : u ^ (-α) = ((r : ℝ) ^ (-α))⁻¹ * ((r - 1 : ℕ) : ℝ) ^ (-α) := by
    dsimp only [u]
    rw [Real.rpow_neg hu_pos.le, Real.div_rpow hrm1_pos.le hr_pos.le, inv_div, div_eq_mul_inv,
      Real.rpow_neg hr_pos.le, inv_inv, Real.rpow_neg hrm1_pos.le]
  have hu_neg : 1 + α / (r : ℝ) ≤ u ^ (-α) := by
    have hu_α_pos : 0 < u ^ α := Real.rpow_pos_of_pos hu_pos α
    rw [Real.rpow_neg hu_pos.le]
    calc 1 + α / (r : ℝ) ≤ 1 / (1 - α / (r : ℝ)) := by
          rw [le_div_iff₀ h1sub_pos]; exact hinv_le
      _ ≤ 1 / (u ^ α) := div_le_div_of_nonneg_left zero_le_one hu_α_pos ham2
      _ = (u ^ α)⁻¹ := one_div _
  have hmul := mul_le_mul_of_nonneg_left hu_neg (Real.rpow_nonneg hr_pos.le (-α))
  have hcancel : (r : ℝ) ^ (-α) * u ^ (-α) = ((r - 1 : ℕ) : ℝ) ^ (-α) := by
    rw [hpow_neg, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hr_pos (-α)).ne', one_mul]
  rw [hcancel, mul_add, mul_one] at hmul
  have hexp : (r : ℝ) ^ (-α) * (α / (r : ℝ)) = α * (r : ℝ) ^ (-1 - α) := by
    have h1 : (r : ℝ) ^ (-α) / (r : ℝ) = (r : ℝ) ^ (-1 - α) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hr_pos]
      congr 1; ring
    calc (r : ℝ) ^ (-α) * (α / (r : ℝ)) = α * ((r : ℝ) ^ (-α) / (r : ℝ)) := by ring
      _ = α * (r : ℝ) ^ (-1 - α) := by rw [h1]
  linarith [hmul, hexp]

lemma sum_rpow_neg_one_sub {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (R₁ R₀ : ℕ) (hR₁ : 1 ≤ R₁) :
    ∑ r ∈ Finset.Ioc R₁ R₀, (r : ℝ) ^ (-1 - α) ≤ (1 / α) * (R₁ : ℝ) ^ (-α) := by
  by_cases hle : R₁ ≤ R₀
  · have hstep : ∀ r ∈ Finset.Ioc R₁ R₀,
        (r : ℝ) ^ (-1 - α) ≤ (1 / α) * (((r - 1 : ℕ) : ℝ) ^ (-α) - (r : ℝ) ^ (-α)) := by
      intro r hr
      have hr2 : 2 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
      have h := amgm_sub_pow_le hα0 hα1 r hr2
      have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / α)
      rw [← mul_assoc, one_div_mul_cancel hα0.ne', one_mul] at hmul
      exact hmul
    have htele : ∀ m : ℕ, ∑ r ∈ Finset.Ioc R₁ (R₁ + m),
        (((r - 1 : ℕ) : ℝ) ^ (-α) - (r : ℝ) ^ (-α)) =
        (R₁ : ℝ) ^ (-α) - ((R₁ + m : ℕ) : ℝ) ^ (-α) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Ioc R₁ (R₁ + (k + 1)) = insert (R₁ + k + 1) (Finset.Ioc R₁ (R₁ + k)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih]
        have h1 : R₁ + k + 1 - 1 = R₁ + k := by omega
        have h2 : R₁ + (k + 1) = R₁ + k + 1 := by omega
        rw [h1, h2]; ring
    have hR₀ : R₀ = R₁ + (R₀ - R₁) := by omega
    calc ∑ r ∈ Finset.Ioc R₁ R₀, (r : ℝ) ^ (-1 - α)
        ≤ ∑ r ∈ Finset.Ioc R₁ R₀, (1 / α) * (((r - 1 : ℕ) : ℝ) ^ (-α) - (r : ℝ) ^ (-α)) :=
          Finset.sum_le_sum hstep
      _ = (1 / α) * ∑ r ∈ Finset.Ioc R₁ R₀, (((r - 1 : ℕ) : ℝ) ^ (-α) - (r : ℝ) ^ (-α)) :=
          (Finset.mul_sum ..).symm
      _ = (1 / α) * ((R₁ : ℝ) ^ (-α) - (R₀ : ℝ) ^ (-α)) := by
          conv_lhs => arg 2; rw [hR₀, htele (R₀ - R₁), ← hR₀]
      _ ≤ (1 / α) * (R₁ : ℝ) ^ (-α) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [Real.rpow_nonneg (Nat.cast_nonneg R₀) (-α)]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

lemma sum_rpow_neg_one_add {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (R₀ : ℕ) :
    ∑ r ∈ Finset.Icc 1 R₀, (r : ℝ) ^ (-1 + α) ≤ (1 / α) * (R₀ : ℝ) ^ α := by
  have hstep : ∀ r ∈ Finset.Icc 1 R₀,
      (r : ℝ) ^ (-1 + α) ≤ (1 / α) * ((r : ℝ) ^ α - ((r - 1 : ℕ) : ℝ) ^ α) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hdiff : α * (r : ℝ) ^ (-1 + α) ≤ (r : ℝ) ^ α - ((r - 1 : ℕ) : ℝ) ^ α := by
      by_cases h1 : r = 1
      · subst h1
        simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
          Real.zero_rpow hα0.ne', sub_zero]
        simpa using hα1
      · have hr2 : 2 ≤ r := by omega
        have hrm1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hrm1_eq : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub hr1, Nat.cast_one]
        set u : ℝ := ((r - 1 : ℕ) : ℝ) / (r : ℝ)
        have hu_pos : 0 < u := div_pos hrm1_pos hr_pos
        have hu_eq : 1 - u = 1 / (r : ℝ) := by
          dsimp only [u]; rw [hrm1_eq]; field_simp [hr_pos.ne']; ring
        have ham := Real.geom_mean_le_arith_mean2_weighted hα0.le (by linarith : 0 ≤ 1 - α)
          hu_pos.le zero_le_one (by ring : α + (1 - α) = 1)
        simp only [Real.one_rpow, mul_one] at ham
        have ham2 : u ^ α ≤ 1 - α / (r : ℝ) := by
          have hrw : α * u + (1 - α) = 1 - α * (1 - u) := by ring
          rw [hrw, hu_eq, mul_one_div] at ham
          exact ham
        have hmul := mul_le_mul_of_nonneg_right ham2 (Real.rpow_nonneg hr_pos.le α)
        have hcancel : u ^ α * (r : ℝ) ^ α = ((r - 1 : ℕ) : ℝ) ^ α := by
          dsimp only [u]
          rw [Real.div_rpow hrm1_pos.le hr_pos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr_pos α).ne']
        rw [hcancel, sub_mul, one_mul] at hmul
        have hexp : (α / (r : ℝ)) * (r : ℝ) ^ α = α * (r : ℝ) ^ (-1 + α) := by
          rw [div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hr_pos]
          congr 2; ring
        linarith [hmul, hexp]
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 1 / α)
    rw [← mul_assoc, one_div_mul_cancel hα0.ne', one_mul] at hmul
    exact hmul
  have htele : ∀ n : ℕ, ∑ r ∈ Finset.Icc 1 n, ((r : ℝ) ^ α - ((r - 1 : ℕ) : ℝ) ^ α) =
      (n : ℝ) ^ α := by
    intro n
    induction n with
    | zero => simp [Real.zero_rpow hα0.ne']
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
      ring
  calc ∑ r ∈ Finset.Icc 1 R₀, (r : ℝ) ^ (-1 + α)
      ≤ ∑ r ∈ Finset.Icc 1 R₀, (1 / α) * ((r : ℝ) ^ α - ((r - 1 : ℕ) : ℝ) ^ α) :=
        Finset.sum_le_sum hstep
    _ = (1 / α) * ∑ r ∈ Finset.Icc 1 R₀, ((r : ℝ) ^ α - ((r - 1 : ℕ) : ℝ) ^ α) :=
        (Finset.mul_sum ..).symm
    _ = (1 / α) * (R₀ : ℝ) ^ α := by rw [htele R₀]

/-! ## Section 2: Prime-quadratic singular series lower bound -/

private lemma card_coprime_Icc_filter_dvd (K r d : ℕ) (hr : 1 ≤ r) (hsq : Squarefree r)
    (hdr : d ∣ r) :
    (((Finset.Icc 1 r).filter (fun a => Nat.Coprime a r ∧ Nat.mod (a * a) d = Nat.mod K d)).card : ℝ) =
      (Nat.totient (r / d) : ℝ) * (coprimeQuadRootCount K d : ℝ) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdr hr
  have hrd_pos : 0 < r / d := Nat.div_pos (Nat.le_of_dvd hr hdr) hd_pos
  have hmul_r : d * (r / d) = r := Nat.mul_div_cancel' hdr
  have hcop : d.Coprime (r / d) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd d (r / d)
    have hg1 : g ∣ d := Nat.gcd_dvd_left d (r / d)
    have hg2 : g ∣ r / d := Nat.gcd_dvd_right d (r / d)
    have hgsq : g * g ∣ r := by
      rw [← hmul_r]; exact mul_dvd_mul hg1 hg2
    exact Nat.isUnit_iff.mp (hsq g hgsq)
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : NeZero (r / d) := ⟨hrd_pos.ne'⟩
  have : NeZero r := ⟨by omega⟩
  let eZ : ZMod r ≃+* ZMod d × ZMod (r / d) := by
    have h := ZMod.chineseRemainder hcop
    rwa [hmul_r] at h
  norm_cast
  rw [coprimeQuadRootCount_eq_zmod_card K d, mul_comm]
  set S := (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r ∧ Nat.mod (a * a) d = Nat.mod K d)
  set Sd := Finset.univ.filter (fun z : ZMod d => IsUnit z ∧ z * z = (K : ZMod d))
  set Srd := Finset.univ.filter (fun w : ZMod (r / d) => IsUnit w)
  have hSrd_card : Srd.card = Nat.totient (r / d) := by
    rw [Nat.totient_eq_card_coprime]
    refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
    · intro w hw
      have hu := (Finset.mem_filter.mp hw).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt w), ?_⟩
      exact ((ZMod.isUnit_iff_coprime w.val (r / d)).mp (by simpa [ZMod.natCast_zmod_val] using hu)).symm
    · intro w₁ _ w₂ _ h
      exact ZMod.val_injective (r / d) h
    · intro b hb
      obtain ⟨hb_lt, hb_cop⟩ := Finset.mem_filter.mp hb
      refine ⟨(b : ZMod (r / d)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [← ZMod.coe_unitOfCoprime b hb_cop.symm]; exact Units.isUnit _
      · exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hb_lt)
  rw [← hSrd_card, ← Finset.card_product]
  refine Finset.card_bij (fun a _ => eZ (a : ZMod r)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨haI, hcop_ar, hmod_sq⟩ := Finset.mem_filter.mp ha
    have ha_unit : IsUnit (a : ZMod r) := by
      rw [← ZMod.coe_unitOfCoprime a hcop_ar]; exact Units.isUnit _
    have he_unit : IsUnit (eZ (a : ZMod r)) := ha_unit.map eZ.toRingHom
    rw [Prod.isUnit_iff] at he_unit
    have ha_cast1 : (eZ (a : ZMod r)).1 = (a : ZMod d) := by
      have : eZ ((a : ℕ) : ZMod r) = ((a : ℕ) : ZMod d × ZMod (r / d)) := map_natCast eZ a
      exact congrArg Prod.fst this
    have hsq_d : (eZ (a : ZMod r)).1 * (eZ (a : ZMod r)).1 = (K : ZMod d) := by
      rw [ha_cast1, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
      exact hmod_sq
    rw [Finset.mem_product]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_unit.1, hsq_d⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_unit.2⟩⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have ha₁I := Finset.mem_Icc.mp (Finset.mem_filter.mp ha₁).1
    have ha₂I := Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂).1
    have h1 := eZ.injective heq
    have hmod := (ZMod.natCast_eq_natCast_iff a₁ a₂ r).mp h1
    change a₁ % r = a₂ % r at hmod
    by_cases h₁ : a₁ = r <;> by_cases h₂ : a₂ = r
    · omega
    · rw [h₁, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [h₂, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  · intro p hp
    obtain ⟨hz, hw⟩ := Finset.mem_product.mp hp
    obtain ⟨_, hz_u, hz_sq⟩ := Finset.mem_filter.mp hz
    have hw_u := (Finset.mem_filter.mp hw).2
    set x := eZ.symm p
    have hx_unit : IsUnit x := (Prod.isUnit_iff.mpr ⟨hz_u, hw_u⟩).map eZ.symm.toRingHom
    set a := if x.val = 0 then r else x.val
    have ha_Icc : a ∈ Finset.Icc 1 r := by
      dsimp only [a]; split_ifs with h0
      · exact Finset.mem_Icc.mpr ⟨hr, le_rfl⟩
      · exact Finset.mem_Icc.mpr ⟨by omega, (ZMod.val_lt x).le⟩
    have ha_cast : (a : ZMod r) = x := by
      dsimp only [a]; split_ifs with h0
      · rw [ZMod.natCast_self]
        symm; exact (ZMod.val_eq_zero x).mp h0
      · exact ZMod.natCast_zmod_val x
    have ha_cop : Nat.Coprime a r :=
      (ZMod.isUnit_iff_coprime a r).mp (ha_cast ▸ hx_unit)
    have ha_cast_d : (eZ (a : ZMod r)).1 = p.1 := by
      rw [ha_cast, eZ.apply_symm_apply]
    have ha_cast_d2 : (eZ (a : ZMod r)).1 = (a : ZMod d) := by
      have : eZ ((a : ℕ) : ZMod r) = ((a : ℕ) : ZMod d × ZMod (r / d)) := map_natCast eZ a
      exact congrArg Prod.fst this
    have hsq_mod : Nat.mod (a * a) d = Nat.mod K d := by
      change Nat.ModEq d (a * a) K
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ← ha_cast_d2, ha_cast_d]
      exact hz_sq
    refine ⟨a, Finset.mem_filter.mpr ⟨ha_Icc, ha_cop, hsq_mod⟩, ?_⟩
    rw [ha_cast, eZ.apply_symm_apply]

private lemma odd_sqf_prime_factor_prod_bound (K r : ℕ) (hodd : ¬ 2 ∣ r) (hsq : Squarefree r) :
    |(∏ p ∈ r.primeFactors,
        (((p : ℝ) * (coprimeQuadRootCount K p : ℝ) - ((p : ℝ) - 1)) / ((p : ℝ) - 1) ^ 3))| ≤
      6 / ((r : ℝ) ^ (5 / 4 : ℝ)) := by
  have hr0 : r ≠ 0 := hsq.ne_zero
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
  have hphi_prod : (Nat.totient r : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
    rw [Nat.totient_eq_prod_factorization hr0, Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hfac1 : r.factorization p = 1 := by
      have hge1 := (hpr.dvd_iff_one_le_factorization hr0).mp (Nat.dvd_of_mem_primeFactors hp)
      have hle1 : r.factorization p ≤ 1 := by
        by_contra hgt
        exact hpr.not_isUnit (hsq p (by rw [← sq]; exact (hpr.pow_dvd_iff_le_factorization hr0).mpr (by omega)))
      omega
    rw [hfac1, Nat.sub_self, pow_zero, one_mul, Nat.cast_sub hpr.one_le, Nat.cast_one]
  have habs_p : ∀ p ∈ r.primeFactors,
      |((p : ℝ) * (coprimeQuadRootCount K p : ℝ) - ((p : ℝ) - 1)) / ((p : ℝ) - 1) ^ 3| ≤
        (((p : ℝ) + 1) / ((p : ℝ) - 1)) / ((p : ℝ) - 1) ^ 2 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have hp3 : 3 ≤ p := by have := hpr.two_le; omega
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hqle : coprimeQuadRootCount K p ≤ 2 := coprimeQuadRootCount_prime_le K p hpr
    have hqR : (coprimeQuadRootCount K p : ℝ) ≤ 2 := by exact_mod_cast hqle
    have hqnn : (0 : ℝ) ≤ (coprimeQuadRootCount K p : ℝ) := Nat.cast_nonneg _
    have hnum_abs : |(p : ℝ) * (coprimeQuadRootCount K p : ℝ) - ((p : ℝ) - 1)| ≤ (p : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [abs_div, abs_of_nonneg (pow_nonneg (show 0 ≤ (p : ℝ) - 1 by linarith) 3)]
    calc |(p : ℝ) * (coprimeQuadRootCount K p : ℝ) - ((p : ℝ) - 1)| / ((p : ℝ) - 1) ^ 3
        ≤ ((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 3 :=
          div_le_div_of_nonneg_right hnum_abs (pow_nonneg (show 0 ≤ (p : ℝ) - 1 by linarith) 3)
      _ = (((p : ℝ) + 1) / ((p : ℝ) - 1)) / ((p : ℝ) - 1) ^ 2 := by
          have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hp1_ne]
  have hprod_split :
      (∏ p ∈ r.primeFactors, (((p : ℝ) + 1) / ((p : ℝ) - 1)) / ((p : ℝ) - 1) ^ 2) =
      (∏ p ∈ r.primeFactors, ((p : ℝ) + 1) / ((p : ℝ) - 1)) / (Nat.totient r : ℝ) ^ 2 := by
    rw [Finset.prod_div_distrib, hphi_prod, Finset.prod_pow]
  have hnum_bound : ∏ p ∈ r.primeFactors, ((p : ℝ) + 1) / ((p : ℝ) - 1) ≤ 3 * (r : ℝ) ^ (1 / 4 : ℝ) := by
    set S₁ := r.primeFactors.filter (fun p => p ≤ 5)
    set S₂ := r.primeFactors.filter (fun p => 7 ≤ p)
    have hpart : r.primeFactors = S₁ ∪ S₂ := by
      ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hp_ne2 : p ≠ 2 := fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hp)
        by_cases hp5 : p ≤ 5
        · exact Or.inl ⟨hp, hp5⟩
        · have : p ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hpr)
          exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    rw [hpart, Finset.prod_union hdisj]
    have hS₁_le : ∏ p ∈ S₁, ((p : ℝ) + 1) / ((p : ℝ) - 1) ≤ 3 := by
      have hsub : S₁ ⊆ ({3, 5} : Finset ℕ) := by
        intro p hp
        obtain ⟨hpf, hp5⟩ := Finset.mem_filter.mp hp
        have hpr := Nat.prime_of_mem_primeFactors hpf
        have hp_ne2 : p ≠ 2 := fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hpf)
        have : p = 3 ∨ p = 5 := by
          have := hpr.two_le
          by_cases h4 : p = 4
          · exfalso; exact (by decide : ¬ Nat.Prime 4) (h4 ▸ hpr)
          · omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact this
      have hge1 : ∀ p ∈ ({3, 5} : Finset ℕ), 1 ≤ ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> norm_num
      calc ∏ p ∈ S₁, ((p : ℝ) + 1) / ((p : ℝ) - 1)
          ≤ ∏ p ∈ ({3, 5} : Finset ℕ), ((p : ℝ) + 1) / ((p : ℝ) - 1) :=
            Finset.prod_le_prod_of_subset_of_one_le₀ hsub
              (fun p hp => by linarith [hge1 p (hsub hp)]) fun p hp _ => hge1 p hp
        _ = 3 := by norm_num
    have hS₂_le : ∏ p ∈ S₂, ((p : ℝ) + 1) / ((p : ℝ) - 1) ≤ (r : ℝ) ^ (1 / 4 : ℝ) := by
      have hpt : ∏ p ∈ S₂, ((p : ℝ) + 1) / ((p : ℝ) - 1) ≤ ∏ p ∈ S₂, (p : ℝ) ^ (1 / 4 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun p hp => by
          have hp7 : 7 ≤ p := (Finset.mem_filter.mp hp).2
          have hpR : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
          exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
        have hp7 : 7 ≤ p := (Finset.mem_filter.mp hp).2
        have hpR : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
        have hratio : ((p : ℝ) + 1) / ((p : ℝ) - 1) ≤ 4 / 3 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have hpow4 : ((4 / 3 : ℝ) ^ 4 : ℝ) ≤ (p : ℝ) := by norm_num at hratio ⊢; linarith
        have h14 : (4 / 3 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 := Real.rpow_le_rpow (by positivity) hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          have h2 : ((4 / 3 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 4 / 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          rwa [h2] at h1
        exact hratio.trans h14
      have hprod_le_r : ∏ p ∈ S₂, (p : ℝ) ^ (1 / 4 : ℝ) ≤ (r : ℝ) ^ (1 / 4 : ℝ) := by
        have hnat : ∏ p ∈ S₂, p ≤ r := by
          have h1 : ∏ p ∈ S₂, p ∣ ∏ p ∈ r.primeFactors, p :=
            Finset.prod_dvd_prod_of_subset S₂ r.primeFactors id (Finset.filter_subset ..)
          exact Nat.le_of_dvd hr_pos (h1.trans (Nat.prod_primeFactors_dvd r))
        have hpow : ∏ p ∈ S₂, (p : ℝ) ^ (1 / 4 : ℝ) = ((∏ p ∈ S₂, p : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Nat.cast_prod, Real.finsetProd_rpow S₂ (fun p => (p : ℝ)) (fun p _ => Nat.cast_nonneg p)]
        rw [hpow]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnat) (by norm_num)
      exact hpt.trans hprod_le_r
    have hS₁_nn : 0 ≤ ∏ p ∈ S₁, ((p : ℝ) + 1) / ((p : ℝ) - 1) :=
      Finset.prod_nonneg fun p hp => by
        have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        exact div_nonneg (by linarith) (by linarith)
    have hS₂_nn : 0 ≤ ∏ p ∈ S₂, ((p : ℝ) + 1) / ((p : ℝ) - 1) :=
      Finset.prod_nonneg fun p hp => by
        have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
        exact div_nonneg (by linarith) (by linarith)
    exact mul_le_mul hS₁_le hS₂_le hS₂_nn (by norm_num)
  have htot := odd_sqf_totient_sq_ge r hodd hsq
  have htot_pos : 0 < (Nat.totient r : ℝ) ^ 2 := by
    have := Nat.totient_pos.mpr hr_pos; positivity
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  calc |∏ p ∈ r.primeFactors,
          (((p : ℝ) * (coprimeQuadRootCount K p : ℝ) - ((p : ℝ) - 1)) / ((p : ℝ) - 1) ^ 3)|
      = ∏ p ∈ r.primeFactors,
          |((p : ℝ) * (coprimeQuadRootCount K p : ℝ) - ((p : ℝ) - 1)) / ((p : ℝ) - 1) ^ 3| :=
        Finset.abs_prod ..
    _ ≤ ∏ p ∈ r.primeFactors, (((p : ℝ) + 1) / ((p : ℝ) - 1)) / ((p : ℝ) - 1) ^ 2 :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) habs_p
    _ = (∏ p ∈ r.primeFactors, ((p : ℝ) + 1) / ((p : ℝ) - 1)) / (Nat.totient r : ℝ) ^ 2 :=
        hprod_split
    _ ≤ (3 * (r : ℝ) ^ (1 / 4 : ℝ)) / ((r : ℝ) ^ (3 / 2 : ℝ) / 2) := by
        refine div_le_div₀ (by positivity) hnum_bound (by positivity) (by linarith)
    _ = 6 / (r : ℝ) ^ (5 / 4 : ℝ) := by
        have hr54 : (r : ℝ) ^ (3 / 2 : ℝ) = (r : ℝ) ^ (1 / 4 : ℝ) * (r : ℝ) ^ (5 / 4 : ℝ) := by
          rw [← Real.rpow_add hr_rpos]; congr 1; norm_num
        rw [hr54]
        have h1 : (r : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
        have h2 : (r : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2]; ring

lemma prime_quad_singular_lower (K R₁ : ℕ) (hR : 85000000 ≤ R₁) :
    (1 / 4 : ℝ) ≤ ∑ r ∈ (Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 3) *
        ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
          (d : ℝ) * (Nat.totient (r / d) : ℝ) * (coprimeQuadRootCount K d : ℝ) := by
  let f : ℕ → ℝ := fun r =>
    (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 3) *
      ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
        (d : ℝ) * (Nat.totient (r / d) : ℝ) * (coprimeQuadRootCount K d : ℝ)
  have hf_prod : ∀ r : ℕ, ¬ 2 ∣ r → Squarefree r →
      f r = ∏ p ∈ r.primeFactors,
        (((p : ℝ) * (coprimeQuadRootCount K p : ℝ) - ((p : ℝ) - 1)) / ((p : ℝ) - 1) ^ 3) := by
    intro r hodd hsq
    have hr0 : r ≠ 0 := hsq.ne_zero
    have hmu2 : ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hphi : (Nat.totient r : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
      rw [Nat.totient_eq_prod_factorization hr0, Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hfac1 : r.factorization p = 1 := by
        have hge1 := (hpr.dvd_iff_one_le_factorization hr0).mp (Nat.dvd_of_mem_primeFactors hp)
        have hle1 : r.factorization p ≤ 1 := by
          by_contra hgt
          exact hpr.not_isUnit (hsq p (by rw [← sq]; exact (hpr.pow_dvd_iff_le_factorization hr0).mpr (by omega)))
        omega
      rw [hfac1, Nat.sub_self, pow_zero, one_mul, Nat.cast_sub hpr.one_le, Nat.cast_one]
    have hconv : ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
          (d : ℝ) * (Nat.totient (r / d) : ℝ) * (coprimeQuadRootCount K d : ℝ) =
        ∏ p ∈ r.primeFactors, ((p : ℝ) * (coprimeQuadRootCount K p : ℝ) - ((p : ℝ) - 1)) := by
      have hprod_eq : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
      have hbij : ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
            (d : ℝ) * (Nat.totient (r / d) : ℝ) * (coprimeQuadRootCount K d : ℝ) =
          ∑ s ∈ r.primeFactors.powerset,
            ((ArithmeticFunction.moebius (∏ p ∈ r.primeFactors \ s, p) : ℤ) : ℝ) *
              ((∏ p ∈ s, p : ℕ) : ℝ) * (Nat.totient (∏ p ∈ r.primeFactors \ s, p) : ℝ) *
              (coprimeQuadRootCount K (∏ p ∈ s, p) : ℝ) := by
        refine (Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_).symm
        · intro s hs
          rw [Nat.mem_divisors]
          exact ⟨hprod_eq ▸ Finset.prod_dvd_prod_of_subset s r.primeFactors id (Finset.mem_powerset.mp hs), hr0⟩
        · intro s₁ hs₁ s₂ hs₂ heq
          have h1 := Finset.mem_powerset.mp hs₁
          have h2 := Finset.mem_powerset.mp hs₂
          ext p
          have hmem : ∀ s ⊆ r.primeFactors, p ∈ s ↔ p.Prime ∧ p ∣ ∏ q ∈ s, q := fun s hs => by
            constructor
            · intro hps; exact ⟨Nat.prime_of_mem_primeFactors (hs hps), Finset.dvd_prod_of_mem _ hps⟩
            · rintro ⟨hp, hdvd⟩
              obtain ⟨q, hqs, hpq⟩ := (prime_dvd_finset_prod_iff hp).mp hdvd
              exact (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hs hqs))).mp hpq ▸ hqs
          rw [hmem s₁ h1, hmem s₂ h2, heq]
        · intro d hd
          obtain ⟨hdr, _⟩ := Nat.mem_divisors.mp hd
          exact ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdr hr0),
            Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hdr)⟩
        · intro s hs
          have hsub := Finset.mem_powerset.mp hs
          have hmul : (∏ p ∈ r.primeFactors \ s, p) * (∏ p ∈ s, p) = r := by
            rw [Finset.prod_sdiff hsub, hprod_eq]
          have hpos : 0 < ∏ p ∈ s, p :=
            Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).pos
          have hdiv : r / (∏ p ∈ s, p) = ∏ p ∈ r.primeFactors \ s, p := by
            conv_lhs => rw [← hmul]; exact Nat.mul_div_cancel _ hpos
          rw [hdiv]
      rw [hbij]
      have hterm : ∀ s ∈ r.primeFactors.powerset,
          ((ArithmeticFunction.moebius (∏ p ∈ r.primeFactors \ s, p) : ℤ) : ℝ) *
            ((∏ p ∈ s, p : ℕ) : ℝ) * (Nat.totient (∏ p ∈ r.primeFactors \ s, p) : ℝ) *
            (coprimeQuadRootCount K (∏ p ∈ s, p) : ℝ) =
          (∏ p ∈ r.primeFactors \ s, (-(((p : ℝ) - 1)))) *
            (∏ p ∈ s, ((p : ℝ) * (coprimeQuadRootCount K p : ℝ))) := by
        intro s hs
        have hsub := Finset.mem_powerset.mp hs
        have hds_dvd : (∏ p ∈ s, p) ∣ r :=
          hprod_eq ▸ Finset.prod_dvd_prod_of_subset s r.primeFactors id hsub
        have hds := hsq.squarefree_of_dvd hds_dvd
        have hds_pos : 0 < ∏ p ∈ s, p :=
          Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).pos
        have hpf_s : (∏ p ∈ s, p).primeFactors = s :=
          primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
        have hqr : (coprimeQuadRootCount K (∏ p ∈ s, p) : ℝ) =
            ∏ p ∈ s, (coprimeQuadRootCount K p : ℝ) := by
          rw [coprimeQuadRootCount_eq_prod_primes K _ hds_pos hds, hpf_s, Nat.cast_prod]
        have hdt_dvd : (∏ p ∈ r.primeFactors \ s, p) ∣ r := by
          conv_rhs => rw [← hprod_eq]
          exact Finset.prod_dvd_prod_of_subset _ r.primeFactors id Finset.sdiff_subset
        have hdt := hsq.squarefree_of_dvd hdt_dvd
        have hdt_pos : 0 < ∏ p ∈ r.primeFactors \ s, p :=
          Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)).pos
        have hpf_t : (∏ p ∈ r.primeFactors \ s, p).primeFactors = r.primeFactors \ s :=
          primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
        have hmu_t : ((ArithmeticFunction.moebius (∏ p ∈ r.primeFactors \ s, p) : ℤ) : ℝ) =
            ∏ _p ∈ r.primeFactors \ s, (-1 : ℝ) :=
          moebius_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
        have hphi_t : (Nat.totient (∏ p ∈ r.primeFactors \ s, p) : ℝ) =
            ∏ p ∈ r.primeFactors \ s, ((p : ℝ) - 1) := by
          set T := ∏ p ∈ r.primeFactors \ s, p
          rw [Nat.totient_eq_prod_factorization hdt_pos.ne', Finsupp.prod, Nat.support_factorization,
            hpf_t, Nat.cast_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpr := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
          have hfac1 : T.factorization p = 1 := by
            have hge1 := (hpr.dvd_iff_one_le_factorization hdt_pos.ne').mp (Finset.dvd_prod_of_mem _ hp)
            have hle1 : T.factorization p ≤ 1 := by
              by_contra hgt
              exact hpr.not_isUnit (hdt p (by rw [← sq]; exact (hpr.pow_dvd_iff_le_factorization hdt_pos.ne').mpr (by omega)))
            omega
          rw [hfac1, Nat.sub_self, pow_zero, one_mul, Nat.cast_sub hpr.one_le, Nat.cast_one]
        rw [hmu_t, hphi_t, hqr, Nat.cast_prod]
        have hP1 : (∏ _p ∈ r.primeFactors \ s, (-1 : ℝ)) * ∏ p ∈ r.primeFactors \ s, ((p : ℝ) - 1) =
            ∏ p ∈ r.primeFactors \ s, (-((p : ℝ) - 1)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun _ _ => by ring
        have hP2 : (∏ p ∈ s, (p : ℝ)) * ∏ p ∈ s, (coprimeQuadRootCount K p : ℝ) =
            ∏ p ∈ s, (p : ℝ) * (coprimeQuadRootCount K p : ℝ) := by
          rw [← Finset.prod_mul_distrib]
        calc (((∏ _p ∈ r.primeFactors \ s, (-1 : ℝ)) * ∏ p ∈ s, (p : ℝ)) *
              ∏ p ∈ r.primeFactors \ s, ((p : ℝ) - 1)) * ∏ p ∈ s, (coprimeQuadRootCount K p : ℝ)
            = ((∏ _p ∈ r.primeFactors \ s, (-1 : ℝ)) * ∏ p ∈ r.primeFactors \ s, ((p : ℝ) - 1)) *
              ((∏ p ∈ s, (p : ℝ)) * ∏ p ∈ s, (coprimeQuadRootCount K p : ℝ)) := by ring
          _ = _ := by rw [hP1, hP2]
      rw [Finset.sum_congr rfl hterm]
      have hsub_add : ∏ p ∈ r.primeFactors, ((p : ℝ) * (coprimeQuadRootCount K p : ℝ) - ((p : ℝ) - 1)) =
          ∏ p ∈ r.primeFactors, ((p : ℝ) * (coprimeQuadRootCount K p : ℝ) + (-((p : ℝ) - 1))) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [hsub_add, Finset.prod_add]
      refine Finset.sum_congr rfl fun s _ => mul_comm ..
    dsimp only [f]
    rw [hmu2, hphi, hconv, one_div, inv_mul_eq_div, Finset.prod_div_distrib, Finset.prod_pow]
  set P := (Finset.Icc 3 R₁).filter Nat.Prime
  set E : ℝ := ∏ p ∈ P,
    (1 + ((p : ℝ) * (coprimeQuadRootCount K p : ℝ) - ((p : ℝ) - 1)) / ((p : ℝ) - 1) ^ 3)
  have hE_lower : (1 / 2 : ℝ) ≤ E := by
    have h1 : ∏ p ∈ P, (1 - 1 / (((p : ℝ) - 1) ^ 2)) ≤ E := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
        have hle : 1 / (((p : ℝ) - 1) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
        linarith
      · have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hden : 0 < ((p : ℝ) - 1) ^ 3 := by positivity
        have hqnn : (0 : ℝ) ≤ (coprimeQuadRootCount K p : ℝ) := Nat.cast_nonneg _
        have hfrac : -(1 / (((p : ℝ) - 1) ^ 2)) = -((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 3 := by
          field_simp [hp1_pos.ne']
        have hdiv : -((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 3 ≤
            ((p : ℝ) * (coprimeQuadRootCount K p : ℝ) - ((p : ℝ) - 1)) / ((p : ℝ) - 1) ^ 3 :=
          div_le_div_of_nonneg_right (by nlinarith) hden.le
        linarith [hfrac]
    have h2 : ∏ n ∈ Finset.Icc 2 (R₁ - 1), (1 - 1 / ((n : ℝ) ^ 2)) ≤
        ∏ p ∈ P, (1 - 1 / (((p : ℝ) - 1) ^ 2)) := by
      have himg : P.image (fun p : ℕ => p - 1) ⊆ Finset.Icc 2 (R₁ - 1) := by
        intro n hn
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hp3, hpR⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hprod_eq : ∏ p ∈ P, (1 - 1 / (((p : ℝ) - 1) ^ 2)) =
          ∏ n ∈ P.image (fun p : ℕ => p - 1), (1 - 1 / (((n : ℕ) : ℝ) ^ 2)) := by
        rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun p hp => ?_
          have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        · intro a ha b hb hab
          dsimp only at hab
          have ha3 : 3 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).1
          have hb3 : 3 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).1
          omega
      rw [hprod_eq]
      have hle1 : ∀ n ∈ Finset.Icc 2 (R₁ - 1), (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) ^ 2) ∧ 1 - 1 / ((n : ℝ) ^ 2) ≤ 1 := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hpos : 0 < 1 / ((n : ℝ) ^ 2) := by positivity
        have hle : 1 / ((n : ℝ) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        exact ⟨by linarith, by linarith⟩
      rw [← Finset.prod_sdiff himg]
      have hsdiff_le1 : ∏ n ∈ Finset.Icc 2 (R₁ - 1) \ P.image (fun p : ℕ => p - 1), (1 - 1 / ((n : ℝ) ^ 2)) ≤ 1 :=
        Finset.prod_le_one₀ (fun n hn => (hle1 n (Finset.sdiff_subset hn)).1)
          (fun n hn => (hle1 n (Finset.sdiff_subset hn)).2)
      have himg_nn : 0 ≤ ∏ n ∈ P.image (fun p : ℕ => p - 1), (1 - 1 / (((n : ℕ) : ℝ) ^ 2)) :=
        Finset.prod_nonneg fun n hn => (hle1 n (himg hn)).1
      nlinarith
    exact (telescoping_one_sub_inv_sq (R₁ - 1) (by omega)).trans (h2.trans h1)
  set R_smooth := P.powerset.image (fun s => ∏ p ∈ s, p)
  have hE_eq : E = ∑ r ∈ R_smooth, f r := by
    dsimp only [E]
    rw [Finset.prod_one_add]
    refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
    · intro s hs; exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := Finset.mem_powerset.mp hs₁
      have h2 := Finset.mem_powerset.mp hs₂
      ext p
      have hmem : ∀ s ⊆ P, p ∈ s ↔ p.Prime ∧ p ∣ ∏ q ∈ s, q := fun s hs => by
        constructor
        · intro hps; exact ⟨(Finset.mem_filter.mp (hs hps)).2, Finset.dvd_prod_of_mem _ hps⟩
        · rintro ⟨hp, hdvd⟩
          obtain ⟨q, hqs, hpq⟩ := (prime_dvd_finset_prod_iff hp).mp hdvd
          exact (Nat.prime_dvd_prime_iff_eq hp (Finset.mem_filter.mp (hs hqs)).2).mp hpq ▸ hqs
      rw [hmem s₁ h1, hmem s₂ h2, heq]
    · intro r hr; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr; exact ⟨s, hs, rfl⟩
    · intro s hs
      have hsub := Finset.mem_powerset.mp hs
      have hodd : ¬ 2 ∣ ∏ p ∈ s, p := by
        intro hdvd
        obtain ⟨q, hqs, h2q⟩ := (prime_dvd_finset_prod_iff Nat.prime_two).mp hdvd
        have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hqs)).1).1
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Finset.mem_filter.mp (hsub hqs)).2).mp h2q
        omega
      have hsq := squarefree_prod_primes fun p hp => (Finset.mem_filter.mp (hsub hp)).2
      have hpf := primeFactors_prod_primes fun p hp => (Finset.mem_filter.mp (hsub hp)).2
      rw [hf_prod _ hodd hsq, hpf]
  have hsum_eq_filt : ∑ r ∈ (Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r), f r =
      ∑ r ∈ R_smooth.filter (fun r => r ≤ R₁), f r := by
    have hsub1 : R_smooth.filter (fun r => r ≤ R₁) ⊆ (Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r) := by
      intro r hr
      obtain ⟨hRs, hrR⟩ := Finset.mem_filter.mp hr
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hRs
      have hsub := Finset.mem_powerset.mp hs
      have hpos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hsub hp)).2.pos
      have hodd : ¬ 2 ∣ ∏ p ∈ s, p := by
        intro hdvd
        obtain ⟨q, hqs, h2q⟩ := (prime_dvd_finset_prod_iff Nat.prime_two).mp hdvd
        have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hqs)).1).1
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Finset.mem_filter.mp (hsub hqs)).2).mp h2q
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hrR⟩, hodd⟩
    refine (Finset.sum_subset hsub1 fun r hr hnot => ?_).symm
    obtain ⟨hrIcc, hodd⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr1, hrR⟩ := Finset.mem_Icc.mp hrIcc
    by_cases hsq : Squarefree r
    · exfalso
      apply hnot
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨r.primeFactors, Finset.mem_powerset.mpr fun p hp => ?_,
        Nat.prod_primeFactors_of_squarefree hsq⟩, hrR⟩
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      have hp_le : p ≤ R₁ := (Nat.le_of_dvd hr1 hp_dvd).trans hrR
      have hp_ne2 : p ≠ 2 := fun h => hodd (h ▸ hp_dvd)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := hpr.two_le; omega, hp_le⟩, hpr⟩
    · dsimp only [f]
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simp
  have hsplit_E : E = (∑ r ∈ R_smooth.filter (fun r => r ≤ R₁), f r) +
      (∑ r ∈ R_smooth.filter (fun r => R₁ < r), f r) := by
    rw [hE_eq, ← Finset.sum_filter_add_sum_filter_not R_smooth (fun r => r ≤ R₁)]
    congr 2; ext r; simp [not_le]
  have htail_le : |∑ r ∈ R_smooth.filter (fun r => R₁ < r), f r| ≤ 1 / 4 := by
    set Mmax := R_smooth.sup id
    have hsub_Ioc : R_smooth.filter (fun r => R₁ < r) ⊆ Finset.Ioc R₁ Mmax := fun r hr =>
      Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hr).2, Finset.le_sup (f := id) (Finset.mem_filter.mp hr).1⟩
    have habs_term : ∀ r ∈ R_smooth.filter (fun r => R₁ < r),
        |f r| ≤ 6 * (r : ℝ) ^ (-1 - (1 / 4 : ℝ)) := by
      intro r hr
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).1
      have hsub := Finset.mem_powerset.mp hs
      have hodd : ¬ 2 ∣ ∏ p ∈ s, p := by
        intro hdvd
        obtain ⟨q, hqs, h2q⟩ := (prime_dvd_finset_prod_iff Nat.prime_two).mp hdvd
        have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hqs)).1).1
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Finset.mem_filter.mp (hsub hqs)).2).mp h2q
        omega
      have hsq := squarefree_prod_primes fun p hp => (Finset.mem_filter.mp (hsub hp)).2
      rw [hf_prod _ hodd hsq]
      refine (odd_sqf_prime_factor_prod_bound K _ hodd hsq).trans_eq ?_
      rw [show (-1 - (1 / 4 : ℝ)) = -(5 / 4 : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
        ← div_eq_mul_inv]
    calc |∑ r ∈ R_smooth.filter (fun r => R₁ < r), f r|
        ≤ ∑ r ∈ R_smooth.filter (fun r => R₁ < r), |f r| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ r ∈ R_smooth.filter (fun r => R₁ < r), 6 * (r : ℝ) ^ (-1 - (1 / 4 : ℝ)) :=
          Finset.sum_le_sum habs_term
      _ ≤ ∑ r ∈ Finset.Ioc R₁ Mmax, 6 * (r : ℝ) ^ (-1 - (1 / 4 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc fun _ _ _ => by positivity
      _ = 6 * ∑ r ∈ Finset.Ioc R₁ Mmax, (r : ℝ) ^ (-1 - (1 / 4 : ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ 6 * ((1 / (1 / 4 : ℝ)) * (R₁ : ℝ) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_one_sub (by norm_num) (by norm_num) R₁ Mmax (by omega))
            (by norm_num)
      _ = 24 / (R₁ : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv]; ring_nf
      _ ≤ 1 / 4 := by
          have h96 : (96 : ℝ) ≤ (R₁ : ℝ) ^ (1 / 4 : ℝ) := by
            have h96_4 : (96 : ℝ) ^ 4 ≤ (R₁ : ℝ) := by
              have : (96 : ℕ) ^ 4 ≤ 85000000 := by decide
              exact_mod_cast this.trans hR
            have h1 := Real.rpow_le_rpow (by positivity) h96_4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
            have h2 : ((96 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 96 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
            rwa [h2] at h1
          have hpos : 0 < (R₁ : ℝ) ^ (1 / 4 : ℝ) := by positivity
          rw [div_le_div_iff₀ hpos (by norm_num)]
          linarith
  have habs_le := (abs_le.mp htail_le).2
  change _ ≤ ∑ r ∈ (Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r), f r
  rw [hsum_eq_filt]
  linarith

/-! ## Section 3: Parity reduction and tail/head major-arc evaluation for `S_P_fn` -/

lemma major_arc_rc_sum_eq_vm (W φ : ℝ → ℝ) (N M R₀ K r : ℕ)
    (hKeq : N = 2 * K) (hM2K : M ^ 2 ≤ K) (hr1 : 1 ≤ r) :
    let V : ℝ → ℂ := fun β => ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)
    let M_arc : ℕ → ℝ → ℂ := fun q β =>
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * V β
    let SP := S_P_fn φ M
    ∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
      (intervalIntegral (fun β : ℝ =>
        (M_arc ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
          M_arc ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
        SP ((c : ℝ) / (r : ℝ) + 2 * β))
        (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
        ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume) =
    if ¬ 2 ∣ r then
      ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, ((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
          (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
            e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) *
          intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
            (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
            ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume
    else 0 := by
  intro V M_arc SP
  have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hVcont : Continuous V := continuous_sum_complex _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
  have hinteg_eq : ∀ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r), ∀ β : ℝ,
      (M_arc ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
        M_arc ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
      SP ((c : ℝ) / (r : ℝ) + 2 * β) =
      (if ¬ 2 ∣ r then
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, ((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
            e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ))) *
            (V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
      else 0) := by
    intro c hc β
    have hcop : Nat.Coprime c r := (Finset.mem_filter.mp hc).2
    have he_shift : e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β)) =
        e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) := by
      have harg : -(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) =
          -(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β) + ((-K : ℤ) : ℝ) := by
        have hNR : (N : ℝ) = 2 * (K : ℝ) := by exact_mod_cast hKeq
        rw [hNR]; push_cast; field_simp [hrne]; ring
      rw [harg, e_add, e_int, mul_one]
    rw [he_shift]
    set q₁ := (2 * r) / Nat.gcd c (2 * r)
    set q₂ := (2 * r) / Nat.gcd (c + r) (2 * r)
    have hfactor : M_arc q₁ β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
        M_arc q₂ β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) =
        (((((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ)) ^ 2 +
          (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) ^ 2 : ℝ) : ℂ) *
        (V β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β))) := by
      dsimp only [M_arc]; push_cast; ring
    rw [hfactor]
    by_cases hodd : ¬ 2 ∣ r
    · rw [if_pos hodd, odd_r_arc_coeff_eq hodd hcop]
      dsimp only [SP, S_P_fn]
      rw [mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
      have hm2K : m ^ 2 ≤ K := (Nat.pow_le_pow_left hmM 2).trans hM2K
      have h2m2N : 2 * m ^ 2 ≤ N := by omega
      have hNR : (N : ℝ) = 2 * (K : ℝ) := by exact_mod_cast hKeq
      have harg : -(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β) + (m : ℝ) ^ 2 * ((c : ℝ) / (r : ℝ) + 2 * β) =
          -(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)) + -(((N - 2 * m ^ 2 : ℕ) : ℝ) * β) := by
        rw [Nat.cast_sub hm2K, Nat.cast_sub h2m2N, hNR]
        push_cast; field_simp [hrne]; ring
      have he_conv : SingleNSquareShiftFiveHalvesGrhAux.e ((m : ℝ) ^ 2 * ((c : ℝ) / (r : ℝ) + 2 * β)) =
          e ((m : ℝ) ^ 2 * ((c : ℝ) / (r : ℝ) + 2 * β)) := rfl
      rw [he_conv]
      calc V β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) *
            (((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
              e ((m : ℝ) ^ 2 * ((c : ℝ) / (r : ℝ) + 2 * β)))
          = ((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
              (e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) * e ((m : ℝ) ^ 2 * ((c : ℝ) / (r : ℝ) + 2 * β))) *
              V β ^ 2 := by ring
        _ = ((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
              (e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ))) * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β))) *
              V β ^ 2 := by rw [← e_add, harg, e_add]
        _ = ((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
              e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ))) *
              (V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β))) := by ring
    · rw [if_neg hodd]
      have hev : 2 ∣ r := by tauto
      rw [even_r_arc_coeff_zero hr1 hev hcop]
      simp
  by_cases hodd : ¬ 2 ∣ r
  · rw [if_pos hodd]
    have hsum1 : ∀ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
        intervalIntegral (fun β : ℝ =>
          (M_arc ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            M_arc ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          SP ((c : ℝ) / (r : ℝ) + 2 * β))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume =
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, ((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
            e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ))) *
            intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
              (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
              ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume := by
      intro c hc
      have hcongr : intervalIntegral (fun β : ℝ =>
          (M_arc ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            M_arc ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          SP ((c : ℝ) / (r : ℝ) + 2 * β))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume =
          intervalIntegral (fun β : ℝ =>
            ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
              ∑ m ∈ Finset.Icc 1 M, ((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
                e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ))) *
                (V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β))))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume :=
        intervalIntegral.integral_congr fun β _ => by rw [hinteg_eq c hc β, if_pos hodd]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_finset_sum_complex]
      · congr 1
        refine Finset.sum_congr rfl fun m _ => intervalIntegral.integral_const_mul _ _
      · intro m _
        have h1 : Continuous (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β))) :=
          (hVcont.pow 2).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)
        exact (continuous_const.mul h1).intervalIntegrable _ _
    rw [Finset.sum_congr rfl hsum1, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ => by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
  · rw [if_neg hodd]
    have hzero : ∀ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
        intervalIntegral (fun β : ℝ =>
          (M_arc ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            M_arc ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          SP ((c : ℝ) / (r : ℝ) + 2 * β))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume = 0 := by
      intro c hc
      have hcongr : intervalIntegral (fun β : ℝ =>
          (M_arc ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            M_arc ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          SP ((c : ℝ) / (r : ℝ) + 2 * β))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume =
          intervalIntegral (fun _ : ℝ => (0 : ℂ))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume :=
        intervalIntegral.integral_congr fun β _ => by rw [hinteg_eq c hc β, if_neg hodd]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]

private lemma totient_rc_ge_totient_r (r c : ℕ) (hr : 1 ≤ r) (hcop : Nat.Coprime c r) :
    Nat.totient r ≤ Nat.totient ((2 * r) / Nat.gcd c (2 * r)) ∧
    Nat.totient r ≤ Nat.totient ((2 * r) / Nat.gcd (c + r) (2 * r)) ∧
    1 ≤ (2 * r) / Nat.gcd c (2 * r) ∧
    1 ≤ (2 * r) / Nat.gcd (c + r) (2 * r) ∧
    (2 * r) / Nat.gcd c (2 * r) ≤ 2 * r ∧
    (2 * r) / Nat.gcd (c + r) (2 * r) ≤ 2 * r := by
  have hAux : ∀ x : ℕ, Nat.Coprime x r →
      Nat.totient r ≤ Nat.totient ((2 * r) / Nat.gcd x (2 * r)) ∧
      1 ≤ (2 * r) / Nat.gcd x (2 * r) ∧
      (2 * r) / Nat.gcd x (2 * r) ≤ 2 * r := by
    intro x hcx
    set g := Nat.gcd x (2 * r)
    have hgd1 : g ∣ x := Nat.gcd_dvd_left x (2 * r)
    have hgd2 : g ∣ 2 * r := Nat.gcd_dvd_right x (2 * r)
    have hcop_gr : Nat.Coprime g r := hcx.coprime_dvd_left hgd1
    have hg_dvd2 : g ∣ 2 := hcop_gr.dvd_of_dvd_mul_right hgd2
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x (by omega)
    have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by norm_num) hg_dvd2
    have hg_cases : g = 1 ∨ g = 2 := by omega
    rcases hg_cases with h1 | h2
    · rw [h1, Nat.div_one]
      have hmul : r ∣ 2 * r := ⟨2, by ring⟩
      have htot := Nat.totient_dvd_of_dvd hmul
      refine ⟨Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) htot, by omega, le_rfl⟩
    · rw [h2, Nat.mul_div_cancel_left _ (by norm_num)]
      exact ⟨le_rfl, by omega, by omega⟩
  have hcr : Nat.Coprime (c + r) r := (Nat.coprime_add_self_right.mpr hcop.symm).symm
  have ha := hAux c hcop
  have hb := hAux (c + r) hcr
  exact ⟨ha.1, hb.1, ha.2.1, hb.2.1, ha.2.2, hb.2.2⟩

lemma major_arc_tail_bound {φ : ℝ → ℝ} {θ δ C₁ C₂ K_tot : ℝ}
    (hθ0 : 0 < θ) (hθ12 : θ ≤ 1 / 2) (hδ0 : 0 < δ) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hK : 1 ≤ K_tot)
    (hTot : ∀ r : ℕ, 1 ≤ r → (r : ℝ) / (Nat.totient r : ℝ) ≤ K_tot * (r : ℝ) ^ (θ / 2))
    (hSP : ∀ (M r : ℕ) (c : ℤ) (η : ℝ), 2 ≤ M → 1 ≤ r → r ≤ M → Int.gcd c r = 1 →
      |η| ≤ 1 / ((r : ℝ) * (M : ℝ)) →
      ‖S_P_fn φ M ((c : ℝ) / (r : ℝ) + η)‖ ≤
        C₁ * (M : ℝ) * (((r : ℝ) * (1 + (M : ℝ) ^ 2 * |η|)) ^ (-θ) + (M : ℝ) ^ (-δ)) *
          (Real.log (M : ℝ)) ^ C₂)
    {N M R₀ R₁ : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (h10 : 10 * R₀ ≤ M) (hR₁1 : 1 ≤ R₁) (hR₁R₀ : R₁ ≤ R₀) :
    let V : ℝ → ℂ := fun β => ∑ n ∈ Finset.Icc 1 N, (W_fn ((n : ℝ) / (N : ℝ)) : ℂ) *
      SingleNMajorMainAndSieveL2Aux.e ((n : ℝ) * β)
    let M_arc : ℕ → ℝ → ℂ := fun q β =>
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * V β
    ‖Finset.sum (Finset.Ioc R₁ R₀) (fun r =>
      Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c =>
        let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
        let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
        let rad : ℝ := (R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)
        intervalIntegral (fun β : ℝ =>
          (M_arc q₁ β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            M_arc q₂ β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) (-rad) rad volume))‖ ≤
      (4 * K_tot * C₁ / θ) * ((R₁ : ℝ) ^ (-(θ / 2)) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (θ / 2)) *
        (Real.log (M : ℝ)) ^ C₂ * ((M : ℝ) * (N : ℝ)) := by
  intro V M_arc
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have h10R : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10
  have hV_eq : ∀ q β, M_arc q β = M_arc_fn W_fn N q β := fun _ _ => rfl
  have hterm_r : ∀ r ∈ Finset.Ioc R₁ R₀,
      ‖Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c =>
        let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
        let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
        let rad : ℝ := (R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)
        intervalIntegral (fun β : ℝ =>
          (M_arc q₁ β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            M_arc q₂ β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) (-rad) rad volume)‖ ≤
      2 * K_tot * C₁ * ((r : ℝ) ^ (-1 - θ / 2) + (M : ℝ) ^ (-δ) * (r : ℝ) ^ (-1 + θ / 2)) *
        (Real.log (M : ℝ)) ^ C₂ * ((M : ℝ) * (N : ℝ)) := by
    intro r hr
    obtain ⟨hr_gt, hr_le⟩ := Finset.mem_Ioc.mp hr
    have hr1 : 1 ≤ r := by omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hr_le_M : r ≤ M := hr_le.trans (by omega)
    set rad : ℝ := (R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)
    have hrad0 : 0 ≤ rad := by dsimp only [rad]; positivity
    have h2rad_le : 2 * rad ≤ 1 / ((r : ℝ) * (M : ℝ)) := by
      dsimp only [rad]
      have : 2 * ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) = (R₀ : ℝ) / (4 * (r : ℝ) * (M : ℝ) ^ 2) := by ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [h10R, mul_nonneg hr_pos.le hMpos.le]
    have hrad_half : ∀ q : ℕ, 1 ≤ q → q ≤ 2 * r → rad ≤ 1 / 2 := by
      intro q hq1 _
      dsimp only [rad]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      nlinarith
    set B_r : ℝ := C₁ * (M : ℝ) * ((r : ℝ) ^ (-θ) + (M : ℝ) ^ (-δ)) * (Real.log (M : ℝ)) ^ C₂
    have hBr_nn : 0 ≤ B_r := by dsimp only [B_r]; positivity
    have hterm_c : ∀ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
        ‖intervalIntegral (fun β : ℝ =>
          (M_arc ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            M_arc ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) (-rad) rad volume‖ ≤
        B_r * (2 * ((N : ℝ) / (Nat.totient r : ℝ) ^ 2)) := by
      intro c hc
      have hcop := (Finset.mem_filter.mp hc).2
      have htrc := totient_rc_ge_totient_r r c hr1 hcop
      set q₁ := (2 * r) / Nat.gcd c (2 * r)
      set q₂ := (2 * r) / Nat.gcd (c + r) (2 * r)
      have hSP_bd : ∀ β ∈ Set.Icc (-rad) rad, ‖S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)‖ ≤ B_r := by
        intro β hβ
        have hβabs : |2 * β| ≤ 1 / ((r : ℝ) * (M : ℝ)) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have : |β| ≤ rad := abs_le.mpr (Set.mem_Icc.mp hβ)
          linarith [h2rad_le]
        have hcopZ : Int.gcd (c : ℤ) r = 1 := by simpa using hcop
        have hsp := hSP M r (c : ℤ) (2 * β) hM hr1 hr_le_M hcopZ hβabs
        have hpow_mono : ((r : ℝ) * (1 + (M : ℝ) ^ 2 * |2 * β|)) ^ (-θ) ≤ (r : ℝ) ^ (-θ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg hr_pos.le]
          refine inv_anti₀ (Real.rpow_pos_of_pos hr_pos θ) ?_
          exact Real.rpow_le_rpow hr_pos.le (by nlinarith [show 0 ≤ (M : ℝ) ^ 2 * |2 * β| by positivity]) hθ0.le
        calc ‖S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)‖
            ≤ C₁ * (M : ℝ) * (((r : ℝ) * (1 + (M : ℝ) ^ 2 * |2 * β|)) ^ (-θ) + (M : ℝ) ^ (-δ)) *
                (Real.log (M : ℝ)) ^ C₂ := by simpa using hsp
          _ ≤ B_r := by
              dsimp only [B_r]
              gcongr
      have hM_int : ∀ q : ℕ, 1 ≤ q → q ≤ 2 * r → Nat.totient r ≤ Nat.totient q →
          intervalIntegral (fun β : ℝ => ‖M_arc q β‖ ^ 2) (-rad) rad volume ≤
            (N : ℝ) / (Nat.totient r : ℝ) ^ 2 := by
        intro q hq1 hq2 hq_phi
        have h1 := parseval_Marc_le N q hq1 rad hrad0 (hrad_half q hq1 hq2)
        have hphi_pos : (0 : ℝ) < (Nat.totient r : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
        have hle : (Nat.totient r : ℝ) ^ 2 ≤ (Nat.totient q : ℝ) ^ 2 :=
          pow_le_pow_left₀ hphi_pos.le (by exact_mod_cast hq_phi) 2
        exact h1.trans (div_le_div_of_nonneg_left hNpos.le (sq_pos_of_pos hphi_pos) hle)
      have hM1 := hM_int q₁ htrc.2.2.1 htrc.2.2.2.2.1 htrc.1
      have hM2 := hM_int q₂ htrc.2.2.2.1 htrc.2.2.2.2.2 htrc.2.1
      have hcont_L : Continuous (fun β : ℝ =>
          (M_arc q₁ β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            M_arc q₂ β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) := by
        have hP1 := M_arc_continuous W_fn N q₁
        have hP2 := M_arc_continuous W_fn N q₂
        have hE1 : Continuous (fun β : ℝ => e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β))) :=
          continuous_e.comp (continuous_const.mul (continuous_const.add continuous_id))
        have hE2 : Continuous (fun β : ℝ => e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) :=
          continuous_e.comp (continuous_const.mul (continuous_const.add continuous_id))
        have hS : Continuous (fun β : ℝ => S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) :=
          (S_P_continuous φ M).comp (continuous_const.add (continuous_const.mul continuous_id))
        exact (((hP1.pow 2).mul hE1).add ((hP2.pow 2).mul hE2)).mul hS
      have hcont_R : Continuous (fun β : ℝ => B_r * (‖M_arc q₁ β‖ ^ 2 + ‖M_arc q₂ β‖ ^ 2)) :=
        continuous_const.mul
          (((continuous_norm.comp (M_arc_continuous W_fn N q₁)).pow 2).add
            ((continuous_norm.comp (M_arc_continuous W_fn N q₂)).pow 2))
      calc ‖intervalIntegral _ (-rad) rad volume‖
          ≤ intervalIntegral (fun β : ℝ =>
              ‖(M_arc q₁ β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
                  M_arc q₂ β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
                S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)‖) (-rad) rad volume :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ intervalIntegral (fun β : ℝ => B_r * (‖M_arc q₁ β‖ ^ 2 + ‖M_arc q₂ β‖ ^ 2)) (-rad) rad volume := by
            refine intervalIntegral.integral_mono_on (by linarith) ((continuous_norm.comp hcont_L).intervalIntegrable _ _)
              (hcont_R.intervalIntegrable _ _) fun β hβ => ?_
            rw [norm_mul]
            have hnorm_sum : ‖M_arc q₁ β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
                  M_arc q₂ β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))‖ ≤
                ‖M_arc q₁ β‖ ^ 2 + ‖M_arc q₂ β‖ ^ 2 := by
              refine (norm_add_le ..).trans_eq ?_
              rw [norm_mul, norm_mul, norm_pow, norm_pow,
                SingleNMajorMainAndSieveL2Aux.norm_e, SingleNMajorMainAndSieveL2Aux.norm_e, mul_one, mul_one]
            calc ‖_‖ * ‖S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)‖
                ≤ (‖M_arc q₁ β‖ ^ 2 + ‖M_arc q₂ β‖ ^ 2) * B_r :=
                  mul_le_mul hnorm_sum (hSP_bd β hβ) (norm_nonneg _) (by positivity)
              _ = B_r * (‖M_arc q₁ β‖ ^ 2 + ‖M_arc q₂ β‖ ^ 2) := mul_comm ..
        _ = B_r * (intervalIntegral (fun β : ℝ => ‖M_arc q₁ β‖ ^ 2) (-rad) rad volume +
              intervalIntegral (fun β : ℝ => ‖M_arc q₂ β‖ ^ 2) (-rad) rad volume) := by
            have hC1 : Continuous (fun β : ℝ => ‖M_arc_fn W_fn N q₁ β‖ ^ 2) :=
              (continuous_norm.comp (M_arc_continuous W_fn N q₁)).pow 2
            have hC2 : Continuous (fun β : ℝ => ‖M_arc_fn W_fn N q₂ β‖ ^ 2) :=
              (continuous_norm.comp (M_arc_continuous W_fn N q₂)).pow 2
            have hadd := intervalIntegral.integral_add
              (hC1.intervalIntegrable (μ := volume) (-rad) rad)
              (hC2.intervalIntegrable (μ := volume) (-rad) rad)
            simp_rw [hV_eq]
            rw [intervalIntegral.integral_const_mul]
            exact congrArg (B_r * ·) hadd
        _ ≤ B_r * ((N : ℝ) / (Nat.totient r : ℝ) ^ 2 + (N : ℝ) / (Nat.totient r : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hM1 hM2) hBr_nn
        _ = B_r * (2 * ((N : ℝ) / (Nat.totient r : ℝ) ^ 2)) := by ring
    have hcard_c : (((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)).card : ℝ) = (Nat.totient r : ℝ) := by
      exact_mod_cast card_coprime_Icc r hr1
    have hphi_pos : (0 : ℝ) < (Nat.totient r : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
    have htot_r := hTot r hr1
    have hinv_phi : 1 / (Nat.totient r : ℝ) ≤ K_tot * (r : ℝ) ^ (-(1 : ℝ) + θ / 2) := by
      rw [div_le_iff₀ hphi_pos] at htot_r
      have h1 : 1 / (Nat.totient r : ℝ) ≤ K_tot * (r : ℝ) ^ (θ / 2) / (r : ℝ) := by
        rw [div_le_div_iff₀ hphi_pos hr_pos]; linarith
      refine h1.trans_eq ?_
      rw [mul_div_assoc, ← Real.rpow_sub_one hr_pos.ne']
      congr 2; ring
    have hpow_comb : ((r : ℝ) ^ (-θ) + (M : ℝ) ^ (-δ)) * (r : ℝ) ^ (-(1 : ℝ) + θ / 2) =
        (r : ℝ) ^ (-1 - θ / 2) + (M : ℝ) ^ (-δ) * (r : ℝ) ^ (-1 + θ / 2) := by
      have h1 : (r : ℝ) ^ (-θ) * (r : ℝ) ^ (-(1 : ℝ) + θ / 2) = (r : ℝ) ^ (-1 - θ / 2) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      rw [add_mul, h1]
    calc ‖Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) _‖
        ≤ Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun _ =>
            B_r * (2 * ((N : ℝ) / (Nat.totient r : ℝ) ^ 2))) :=
          (norm_sum_le ..).trans (Finset.sum_le_sum hterm_c)
      _ = (Nat.totient r : ℝ) * (B_r * (2 * ((N : ℝ) / (Nat.totient r : ℝ) ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_c]
      _ = 2 * B_r * (N : ℝ) * (1 / (Nat.totient r : ℝ)) := by field_simp [hphi_pos.ne']
      _ ≤ 2 * B_r * (N : ℝ) * (K_tot * (r : ℝ) ^ (-(1 : ℝ) + θ / 2)) :=
          mul_le_mul_of_nonneg_left hinv_phi (by positivity)
      _ = 2 * K_tot * C₁ * (((r : ℝ) ^ (-θ) + (M : ℝ) ^ (-δ)) * (r : ℝ) ^ (-(1 : ℝ) + θ / 2)) *
            (Real.log (M : ℝ)) ^ C₂ * ((M : ℝ) * (N : ℝ)) := by dsimp only [B_r]; ring
      _ = 2 * K_tot * C₁ * ((r : ℝ) ^ (-1 - θ / 2) + (M : ℝ) ^ (-δ) * (r : ℝ) ^ (-1 + θ / 2)) *
            (Real.log (M : ℝ)) ^ C₂ * ((M : ℝ) * (N : ℝ)) := by rw [hpow_comb]
  have hsum1 : ∑ r ∈ Finset.Ioc R₁ R₀, (r : ℝ) ^ (-1 - θ / 2) ≤ (2 / θ) * (R₁ : ℝ) ^ (-(θ / 2)) := by
    have h := sum_rpow_neg_one_sub (by positivity : 0 < θ / 2) (by linarith) R₁ R₀ hR₁1
    simpa [one_div_div] using h
  have hsum2 : ∑ r ∈ Finset.Ioc R₁ R₀, (r : ℝ) ^ (-1 + θ / 2) ≤ (2 / θ) * (R₀ : ℝ) ^ (θ / 2) := by
    have hsub : Finset.Ioc R₁ R₀ ⊆ Finset.Icc 1 R₀ := fun r hr => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hr
      exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    calc ∑ r ∈ Finset.Ioc R₁ R₀, (r : ℝ) ^ (-1 + θ / 2)
        ≤ ∑ r ∈ Finset.Icc 1 R₀, (r : ℝ) ^ (-1 + θ / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ ≤ (1 / (θ / 2)) * (R₀ : ℝ) ^ (θ / 2) := sum_rpow_neg_one_add (by positivity) (by linarith) R₀
      _ = (2 / θ) * (R₀ : ℝ) ^ (θ / 2) := by ring
  calc ‖∑ r ∈ Finset.Ioc R₁ R₀, _‖
      ≤ ∑ r ∈ Finset.Ioc R₁ R₀,
          2 * K_tot * C₁ * ((r : ℝ) ^ (-1 - θ / 2) + (M : ℝ) ^ (-δ) * (r : ℝ) ^ (-1 + θ / 2)) *
            (Real.log (M : ℝ)) ^ C₂ * ((M : ℝ) * (N : ℝ)) :=
        (norm_sum_le ..).trans (Finset.sum_le_sum hterm_r)
    _ = 2 * K_tot * C₁ * ((∑ r ∈ Finset.Ioc R₁ R₀, (r : ℝ) ^ (-1 - θ / 2)) +
          (M : ℝ) ^ (-δ) * (∑ r ∈ Finset.Ioc R₁ R₀, (r : ℝ) ^ (-1 + θ / 2))) *
          (Real.log (M : ℝ)) ^ C₂ * ((M : ℝ) * (N : ℝ)) := by
        have hrw : ∀ a b : ℝ,
            2 * K_tot * C₁ * (a + (M : ℝ) ^ (-δ) * b) * (Real.log (M : ℝ)) ^ C₂ * ((M : ℝ) * (N : ℝ)) =
            (2 * K_tot * C₁ * (Real.log (M : ℝ)) ^ C₂ * ((M : ℝ) * (N : ℝ))) * a +
            (2 * K_tot * C₁ * (M : ℝ) ^ (-δ) * (Real.log (M : ℝ)) ^ C₂ * ((M : ℝ) * (N : ℝ))) * b :=
          fun _ _ => by ring
        simp_rw [hrw, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * K_tot * C₁ * ((2 / θ) * (R₁ : ℝ) ^ (-(θ / 2)) +
          (M : ℝ) ^ (-δ) * ((2 / θ) * (R₀ : ℝ) ^ (θ / 2))) *
          (Real.log (M : ℝ)) ^ C₂ * ((M : ℝ) * (N : ℝ)) := by
        gcongr
    _ = (4 * K_tot * C₁ / θ) * ((R₁ : ℝ) ^ (-(θ / 2)) + (M : ℝ) ^ (-δ) * (R₀ : ℝ) ^ (θ / 2)) *
          (Real.log (M : ℝ)) ^ C₂ * ((M : ℝ) * (N : ℝ)) := by ring

private lemma major_arc_head_int_diff
    {KW0 KW1 KW2 : ℝ} (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1) (hKW2 : 0 ≤ KW2)
    (hWbdd : ∀ x, |W_fn x| ≤ KW0) (hWlip : ∀ x y, |W_fn x - W_fn y| ≤ KW1 * |x - y|)
    (hW2nd : ∀ x h : ℝ, |W_fn (x + 2 * h) - 2 * W_fn (x + h) + W_fn x| ≤ KW2 * h ^ 2)
    {N M R₀ r m : ℕ} (hN20 : 20 ≤ N) (hNpos : (0 : ℝ) < (N : ℝ)) (hM2 : 2 ≤ M)
    (hr1 : 1 ≤ r) (hrR₀ : r ≤ R₀) (h10 : 10 * R₀ ≤ M)
    (hM2_sqrt : (M : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ)) (h2M2_lt : 5 * (2 * M ^ 2) < N)
    (hm : m ∈ Finset.Icc 1 M) :
    let V : ℝ → ℂ := fun β => ∑ n ∈ Finset.Icc 1 N, (W_fn ((n : ℝ) / (N : ℝ)) : ℂ) *
      SingleNMajorMainAndSieveL2Aux.e ((n : ℝ) * β)
    let J0 : ℝ := ∑ n ∈ Finset.Icc 1 N, W_fn ((n : ℝ) / (N : ℝ)) * W_fn (((N - n : ℕ) : ℝ) / (N : ℝ))
    ‖intervalIntegral (fun β : ℝ => V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
      (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
      ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume - (J0 : ℂ)‖ ≤
      2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
        KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2) := by
  intro V J0
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hVcont : Continuous V := continuous_sum_complex _ fun _ _ =>
    continuous_const.mul (SingleNMajorMainAndSieveL2Aux.continuous_e.comp (continuous_const.mul continuous_id))
  let J : ℕ → ℝ := fun k =>
    ∑ n ∈ Finset.Icc 1 (N - 2 * k ^ 2),
      if n ≤ N ∧ (N - 2 * k ^ 2) - n ≤ N ∧ 1 ≤ (N - 2 * k ^ 2) - n then
        W_fn ((n : ℝ) / (N : ℝ)) * W_fn ((((N - 2 * k ^ 2) - n : ℕ) : ℝ) / (N : ℝ))
      else 0
  set rad : ℝ := (R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)
  have hrad0 : 0 < rad := by positivity
  have hrad_le : rad ≤ 1 / 2 := by
    dsimp only [rad]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h10R : (10 : ℝ) * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10
    have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    nlinarith
  let fβ : ℝ → ℂ := fun β => V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β))
  have hfcont : Continuous fβ :=
    (hVcont.pow 2).mul (SingleNMajorMainAndSieveL2Aux.continuous_e.comp (continuous_const.mul continuous_id).neg)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hfcont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) (-rad))
    (hfcont.intervalIntegrable (μ := volume) (-rad) rad)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hfcont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) rad)
    (hfcont.intervalIntegrable (μ := volume) rad (1 / 2 : ℝ))
  have hfull := full_integral_V_sq (W := W_fn) N (N - 2 * m ^ 2) (Nat.sub_le ..)
  have hdiff_tail : intervalIntegral fβ (-rad) rad volume - (J m : ℂ) =
      -(intervalIntegral fβ (-(1 / 2 : ℝ)) (-rad) volume + intervalIntegral fβ rad (1 / 2 : ℝ) volume) := by
    have hJeq : (J m : ℂ) = intervalIntegral fβ (-(1 / 2 : ℝ)) (1 / 2 : ℝ) volume := by
      rw [← hfull]
      exact intervalIntegral.integral_congr fun β _ => by dsimp only [fβ]; rw [neg_mul]
    rw [hJeq, ← hsplit2, ← hsplit1]; ring
  have htail_norm : ‖intervalIntegral fβ (-rad) rad volume - (J m : ℂ)‖ ≤
      KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * rad ^ 3) := by
    rw [hdiff_tail, norm_neg]
    have htri := norm_add_le (intervalIntegral fβ (-(1 / 2 : ℝ)) (-rad) volume)
      (intervalIntegral fβ rad (1 / 2 : ℝ) volume)
    have hL : ‖intervalIntegral fβ (-(1 / 2 : ℝ)) (-rad) volume‖ ≤
        intervalIntegral (fun β => ‖V β‖ ^ 2) (-(1 / 2 : ℝ)) (-rad) volume := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq ?_
      refine intervalIntegral.integral_congr fun β _ => ?_
      rw [norm_mul, norm_pow, SingleNMajorMainAndSieveL2Aux.norm_e, mul_one]
    have hR : ‖intervalIntegral fβ rad (1 / 2 : ℝ) volume‖ ≤
        intervalIntegral (fun β => ‖V β‖ ^ 2) rad (1 / 2 : ℝ) volume := by
      refine (intervalIntegral.norm_integral_le_integral_norm hrad_le).trans_eq ?_
      refine intervalIntegral.integral_congr fun β _ => ?_
      rw [norm_mul, norm_pow, SingleNMajorMainAndSieveL2Aux.norm_e, mul_one]
    exact htri.trans ((add_le_add hL hR).trans
      (tail_integral_V_sq_le hKW2 W_fn_support hW2nd hN20 hrad0 hrad_le))
  have hJmJ0 : ‖(J m : ℂ) - (J0 : ℂ)‖ ≤ 2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact Jm_diff_J0_le hKW0 hKW1 W_fn_support hWbdd hWlip hNpos hM2_sqrt h2M2_lt m hm
  have hrad_inv : KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * rad ^ 3) ≤
      KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2) := by
    have hrR' : (r : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hrR₀
    have heq : KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * rad ^ 3) =
        (KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)) * ((r : ℝ) / (R₀ : ℝ)) ^ 3 := by
      dsimp only [rad]
      field_simp [hNpos.ne', hR₀pos.ne', hMpos.ne', show (r : ℝ) ≠ 0 by positivity]; ring
    rw [heq]
    have hfrac : ((r : ℝ) / (R₀ : ℝ)) ^ 3 ≤ 1 := by
      have h1 : (r : ℝ) / (R₀ : ℝ) ≤ 1 := (div_le_one hR₀pos).mpr hrR'
      exact (pow_le_pow_left₀ (by positivity) h1 3).trans_eq (one_pow 3)
    calc _ ≤ (KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = _ := mul_one _
  calc ‖intervalIntegral fβ (-rad) rad volume - (J0 : ℂ)‖
      = ‖(intervalIntegral fβ (-rad) rad volume - (J m : ℂ)) + ((J m : ℂ) - (J0 : ℂ))‖ := by ring_nf
    _ ≤ ‖intervalIntegral fβ (-rad) rad volume - (J m : ℂ)‖ + ‖(J m : ℂ) - (J0 : ℂ)‖ := norm_add_le ..
    _ ≤ KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2) + 2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) :=
        (add_le_add (htail_norm.trans hrad_inv) hJmJ0)
    _ = _ := by ring

private lemma ramanujan_sum_abs_le (r K m : ℕ) (hr : 1 ≤ r) :
    |∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
      (if d ∣ (K - m ^ 2) then (d : ℝ) else 0)| ≤ (Nat.totient r : ℝ) := by
  have hc : ((∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
        (if d ∣ (K - m ^ 2) then (d : ℝ) else 0) : ℝ) : ℂ) =
      ∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
        SingleNMajorMainAndSieveL2Aux.e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ))) :=
    (ramanujan_sum_eq r (K - m ^ 2) hr).symm
  have htriv : ‖∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
        SingleNMajorMainAndSieveL2Aux.e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))‖ ≤
      (Nat.totient r : ℝ) := by
    calc _ ≤ ∑ _c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r), (1 : ℝ) :=
          (norm_sum_le ..).trans (Finset.sum_le_sum fun c _ => (SingleNMajorMainAndSieveL2Aux.norm_e _).le)
      _ = (((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (Nat.totient r : ℝ) := by exact_mod_cast card_coprime_Icc r hr
  rw [← hc, Complex.norm_real, Real.norm_eq_abs] at htriv
  exact htriv

private lemma major_arc_head_per_r {φ : ℝ → ℝ} {Kφ0 Kφ1 C_grh : ℝ}
    (hKφ0 : 0 ≤ Kφ0) (hKφ1 : 0 ≤ Kφ1) (hCgrh : 0 < C_grh)
    (hφcont : Continuous φ) (hφsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0) (hφlip : ∀ x y, |φ x - φ y| ≤ Kφ1 * |x - y|)
    (hGrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {M R₁ r K : ℕ} (hM2 : 2 ≤ M) (hr1 : 1 ≤ r) (hrR₁ : r ≤ R₁) (hr_le_M : r ≤ M) (hM2K : M ^ 2 ≤ K) :
    let Φ : ℝ := ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ))
    |(2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
      ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m *
        (∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
          (if d ∣ (K - m ^ 2) then (d : ℝ) else 0))) -
     2 * Φ * ((((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 3) *
      ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
        (d : ℝ) * (Nat.totient (r / d) : ℝ) * (coprimeQuadRootCount K d : ℝ))| ≤
    2 * Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (R₁ : ℝ) * (M : ℝ))) ^ 2 +
      4 * Kφ0 * (R₁ : ℝ) * (Real.log (M : ℝ)) ^ 2 := by
  intro Φ
  have hphi_pos : (0 : ℝ) < (Nat.totient r : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
  have hphi1 : (1 : ℝ) ≤ (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
  by_cases hsq : Squarefree r
  · set M_cop := (Finset.Icc 1 M).filter (fun m => Nat.Coprime m r)
    set M_noncop := (Finset.Icc 1 M).filter (fun m => ¬ Nat.Coprime m r)
    have hpart : Finset.Icc 1 M = M_cop ∪ M_noncop := by
      ext m; simp only [M_cop, M_noncop, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint M_cop M_noncop := by
      rw [Finset.disjoint_left]; intro m h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    let ram : ℕ → ℝ := fun m =>
      ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
        (if d ∣ (K - m ^ 2) then (d : ℝ) else 0)
    have hram_bd : ∀ m : ℕ, |ram m| ≤ (Nat.totient r : ℝ) := fun m => ramanujan_sum_abs_le r K m hr1
    have hmu2_eq : ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hnoncop_err :
        |2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
          ∑ m ∈ M_noncop, φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m * ram m| ≤
        4 * Kφ0 * (R₁ : ℝ) * (Real.log (M : ℝ)) ^ 2 := by
      have hvm_noncop : ∑ m ∈ M_noncop, ArithmeticFunction.vonMangoldt m ≤
          2 * (r : ℝ) * (Real.log (M : ℝ)) ^ 2 := by
        let suppM := M_noncop.filter (fun m => IsPrimePow m)
        have hsum_eq : ∑ m ∈ M_noncop, ArithmeticFunction.vonMangoldt m =
            ∑ m ∈ suppM, ArithmeticFunction.vonMangoldt m := by
          conv_rhs => dsimp only [suppM]; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs with hpp
          · rfl
          · exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
        let g : ℕ → ℕ × ℕ := fun m => (m.minFac, m.factorization m.minFac)
        have hsub_img : suppM.image g ⊆ r.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 M) := by
          intro pk hpk
          rw [Finset.mem_image] at hpk
          rcases hpk with ⟨m, hm, rfl⟩
          obtain ⟨hm_nc, hpp⟩ := Finset.mem_filter.mp hm
          obtain ⟨hmI, hnotcop⟩ := Finset.mem_filter.mp hm_nc
          obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hmI
          have hm_ne1 : m ≠ 1 := fun h1 => by rw [h1] at hpp; exact not_isPrimePow_one hpp
          obtain ⟨q, k, hq_pr, hk_pos, hqk⟩ := hpp
          have hq_nat : Nat.Prime q := Nat.prime_iff.mpr hq_pr
          have hp_pr := Nat.minFac_prime hm_ne1
          have hmin_eq : m.minFac = q :=
            (Nat.prime_dvd_prime_iff_eq hp_pr hq_nat).mp
              (hp_pr.dvd_of_dvd_pow ((Nat.minFac_dvd m).trans hqk.symm.dvd))
          have hfac_eq : m.factorization m.minFac = k := by
            rw [hmin_eq, ← hqk, hq_nat.factorization_pow]; simp
          have hq_dvd_r : q ∣ r := by
            by_contra hndvd
            have hcop_qr : Nat.Coprime q r := hq_nat.coprime_iff_not_dvd.mpr hndvd
            exact hnotcop (hqk ▸ hcop_qr.pow_left k)
          have h2k : 2 ^ k ≤ M := by
            calc 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq_nat.two_le k
              _ = m := hqk
              _ ≤ M := hmM
          have hk_log : k ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by norm_num) h2k
          rw [Finset.mem_product, Finset.mem_Icc]
          dsimp only [g]
          refine ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hmin_eq ▸ hq_dvd_r, by omega⟩, ?_⟩
          rw [hfac_eq]; exact ⟨hk_pos, hk_log⟩
        have hinj : Set.InjOn g (suppM : Set ℕ) := by
          intro m₁ hm₁ m₂ hm₂ heq
          have hpow : ∀ m : ℕ, IsPrimePow m → m.minFac ^ m.factorization m.minFac = m := by
            intro m hpp
            obtain ⟨q, k, hq_pr, hk_pos, hqk⟩ := hpp
            have hq_nat := Nat.prime_iff.mpr hq_pr
            have hm1 : m ≠ 1 := Nat.ne_of_gt (hqk ▸ one_lt_pow₀ hq_nat.one_lt hk_pos.ne')
            have hp_pr := Nat.minFac_prime hm1
            have hmin : m.minFac = q :=
              (Nat.prime_dvd_prime_iff_eq hp_pr hq_nat).mp
                (hp_pr.dvd_of_dvd_pow ((Nat.minFac_dvd m).trans hqk.symm.dvd))
            rw [hmin, ← hqk, hq_nat.factorization_pow]; simp
          have hm₁_eq := hpow m₁ (Finset.mem_filter.mp hm₁).2
          have hm₂_eq := hpow m₂ (Finset.mem_filter.mp hm₂).2
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp only [g] at h1 h2
          calc m₁ = m₁.minFac ^ m₁.factorization m₁.minFac := hm₁_eq.symm
            _ = m₂.minFac ^ m₂.factorization m₂.minFac := congrArg₂ (· ^ ·) h1 h2
            _ = m₂ := hm₂_eq
        have hcard_supp : suppM.card ≤ r * Nat.log 2 M := by
          calc suppM.card = (suppM.image g).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (r.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 M)).card := Finset.card_le_card hsub_img
            _ = r.primeFactors.card * Nat.log 2 M := by rw [Finset.card_product, Nat.card_Icc]; simp
            _ ≤ r * Nat.log 2 M := Nat.mul_le_mul_right _ (by
                have hsub_pf : r.primeFactors ⊆ Finset.Icc 1 r := fun p hp =>
                  Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
                    Nat.le_of_dvd hr1 (Nat.dvd_of_mem_primeFactors hp)⟩
                exact (Finset.card_le_card hsub_pf).trans (by simp))
        have hlog2_le : (Nat.log 2 M : ℝ) ≤ 2 * Real.log (M : ℝ) := by
          have h2 : (2 : ℝ) ^ Nat.log 2 M ≤ (M : ℝ) :=
            by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          have hlog := Real.log_le_log (by positivity) h2
          rw [Real.log_pow] at hlog
          have hlog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith [show (0 : ℝ) ≤ (Nat.log 2 M : ℝ) from Nat.cast_nonneg _]
        have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
        rw [hsum_eq]
        calc ∑ m ∈ suppM, ArithmeticFunction.vonMangoldt m
            ≤ ∑ _m ∈ suppM, Real.log (M : ℝ) := Finset.sum_le_sum fun m hm => by
              have hmI := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
              exact (ArithmeticFunction.vonMangoldt_le_log).trans
                (Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp hmI).1)
                  (by exact_mod_cast (Finset.mem_Icc.mp hmI).2))
          _ = (suppM.card : ℝ) * Real.log (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((r : ℝ) * (Nat.log 2 M : ℝ)) * Real.log (M : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_supp) hlog_nn
          _ ≤ ((r : ℝ) * (2 * Real.log (M : ℝ))) * Real.log (M : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg _)) hlog_nn
          _ = 2 * (r : ℝ) * (Real.log (M : ℝ)) ^ 2 := by ring
      have hsum_nc : |∑ m ∈ M_noncop, φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m * ram m| ≤
          Kφ0 * (Nat.totient r : ℝ) * (2 * (r : ℝ) * (Real.log (M : ℝ)) ^ 2) := by
        calc _ ≤ ∑ m ∈ M_noncop, |φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m * ram m| :=
              Finset.abs_sum_le_sum_abs ..
          _ ≤ ∑ m ∈ M_noncop, (Kφ0 * (Nat.totient r : ℝ)) * ArithmeticFunction.vonMangoldt m := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              have h2 : |φ ((m : ℝ) / (M : ℝ))| * ArithmeticFunction.vonMangoldt m ≤
                  Kφ0 * ArithmeticFunction.vonMangoldt m :=
                mul_le_mul_of_nonneg_right (hφbdd _) ArithmeticFunction.vonMangoldt_nonneg
              calc |φ ((m : ℝ) / (M : ℝ))| * ArithmeticFunction.vonMangoldt m * |ram m|
                  ≤ (Kφ0 * ArithmeticFunction.vonMangoldt m) * (Nat.totient r : ℝ) :=
                    mul_le_mul h2 (hram_bd m) (abs_nonneg _) (by positivity)
                _ = _ := by ring
          _ = (Kφ0 * (Nat.totient r : ℝ)) * ∑ m ∈ M_noncop, ArithmeticFunction.vonMangoldt m :=
              (Finset.mul_sum ..).symm
          _ ≤ (Kφ0 * (Nat.totient r : ℝ)) * (2 * (r : ℝ) * (Real.log (M : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hvm_noncop (by positivity)
      have hrR₁' : (r : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hrR₁
      have hfrac_le : (r : ℝ) / (Nat.totient r : ℝ) ≤ (R₁ : ℝ) :=
        (div_le_self (Nat.cast_nonneg _) hphi1).trans hrR₁'
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc 2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
            |∑ m ∈ M_noncop, _|
          ≤ 2 * (1 / (Nat.totient r : ℝ) ^ 2) *
              (Kφ0 * (Nat.totient r : ℝ) * (2 * (r : ℝ) * (Real.log (M : ℝ)) ^ 2)) := by
            rw [div_pow, hmu2_eq]
            exact mul_le_mul_of_nonneg_left hsum_nc (by positivity)
        _ = 4 * Kφ0 * ((r : ℝ) / (Nat.totient r : ℝ)) * (Real.log (M : ℝ)) ^ 2 := by
            field_simp [hphi_pos.ne']; ring
        _ ≤ 4 * Kφ0 * (R₁ : ℝ) * (Real.log (M : ℝ)) ^ 2 := by gcongr
    set S_r := (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r)
    have hM_cop_part : ∑ m ∈ M_cop, φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m * ram m =
        ∑ a ∈ S_r, ram a * ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % r = a % r),
          φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m := by
      have hbij_set : M_cop = S_r.biUnion (fun a => (Finset.Icc 1 M).filter (fun m => m % r = a % r)) := by
        ext m
        simp only [M_cop, S_r, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
        constructor
        · rintro ⟨hmI, hcop_mr⟩
          let a := if m % r = 0 then r else m % r
          have haI : 1 ≤ a ∧ a ≤ r := by
            dsimp only [a]; split_ifs with h0
            · exact ⟨hr1, le_rfl⟩
            · exact ⟨by omega, (Nat.mod_lt m hr1).le⟩
          have ha_mod : m % r = a % r := by
            dsimp only [a]; split_ifs with h0
            · rw [h0, Nat.mod_self]
            · exact (Nat.mod_eq_of_lt (Nat.mod_lt m hr1)).symm
          have hcop_ar : Nat.Coprime a r := by
            dsimp only [a]; split_ifs with h0
            · have hdiv : r ∣ m := Nat.dvd_of_mod_eq_zero h0
              have hr_eq1 : r = 1 := Nat.eq_one_of_dvd_one
                (hcop_mr.gcd_eq_one ▸ Nat.dvd_gcd hdiv dvd_rfl)
              simp [hr_eq1]
            · unfold Nat.Coprime at hcop_mr ⊢
              rw [← Nat.gcd_rec, Nat.gcd_comm]
              exact hcop_mr
          exact ⟨a, ⟨haI, hcop_ar⟩, hmI, ha_mod⟩
        · rintro ⟨a, ⟨_, hcop_ar⟩, hmI, hmod⟩
          refine ⟨hmI, ?_⟩
          have hcop_mod : Nat.Coprime (a % r) r := by
            unfold Nat.Coprime at hcop_ar ⊢
            rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hcop_ar
          rw [← hmod] at hcop_mod
          unfold Nat.Coprime at hcop_mod ⊢
          rw [Nat.gcd_comm, Nat.gcd_rec]
          exact hcop_mod
      have hdisj_Sr : Set.PairwiseDisjoint (S_r : Set ℕ)
          (fun a => (Finset.Icc 1 M).filter (fun m => m % r = a % r)) := by
        intro a ha b hb hab
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro m hma hmb
        have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
        have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
        have heq : a % r = b % r :=
          (Finset.mem_filter.mp hma).2.symm.trans (Finset.mem_filter.mp hmb).2
        by_cases ha' : a = r <;> by_cases hb' : b = r
        · exact hab (ha'.trans hb'.symm)
        · rw [ha', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [hb', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; exact hab heq
      rw [hbij_set, Finset.sum_biUnion hdisj_Sr]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      have hm_mod := (Finset.mem_filter.mp hm).2
      have hm2K : m ^ 2 ≤ K := (Nat.pow_le_pow_left hmI.2 2).trans hM2K
      have ha2K : a ^ 2 ≤ K := (Nat.pow_le_pow_left (haI.2.trans hr_le_M) 2).trans hM2K
      have hram_eq : ram m = ram a := by
        dsimp only [ram]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdr : d ∣ r := Nat.dvd_of_mem_divisors hd
        have hmd : m % d = a % d := Nat.ModEq.of_dvd hdr hm_mod
        have hiff : d ∣ K - m ^ 2 ↔ d ∣ K - a ^ 2 := by
          rw [← Nat.modEq_iff_dvd' hm2K, ← Nat.modEq_iff_dvd' ha2K]
          have hsq_mod : m ^ 2 ≡ a ^ 2 [MOD d] := by
            rw [sq, sq]; exact Nat.ModEq.mul hmd hmd
          exact ⟨fun h => hsq_mod.symm.trans h, fun h => hsq_mod.trans h⟩
        simp only [hiff]
      rw [hram_eq]; ring
    have hS_main_r_eq :
        2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
          (∑ a ∈ S_r, ram a * (Φ / (Nat.totient r : ℝ))) =
        2 * Φ * ((((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 3) *
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
            (d : ℝ) * (Nat.totient (r / d) : ℝ) * (coprimeQuadRootCount K d : ℝ)) := by
      have hswap : ∑ a ∈ S_r, ram a =
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
            (d : ℝ) * (Nat.totient (r / d) : ℝ) * (coprimeQuadRootCount K d : ℝ) := by
        dsimp only [ram]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdr : d ∣ r := Nat.dvd_of_mem_divisors hd
        have hsum_a : ∑ a ∈ S_r, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
              (if d ∣ (K - a ^ 2) then (d : ℝ) else 0) =
            ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (d : ℝ) *
              (((S_r.filter (fun a => (a * a) % d = K % d)).card : ℝ)) := by
          have hfilt_eq : S_r.filter (fun a => d ∣ (K - a ^ 2)) =
              S_r.filter (fun a => (a * a) % d = K % d) := by
            ext a; simp only [S_r, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨haI, hcop⟩, hdvd⟩
              have ha2K : a ^ 2 ≤ K := (Nat.pow_le_pow_left (haI.2.trans hr_le_M) 2).trans hM2K
              refine ⟨⟨haI, hcop⟩, ?_⟩
              rw [← sq]; exact (Nat.modEq_iff_dvd' ha2K).mpr hdvd
            · rintro ⟨⟨haI, hcop⟩, hmod⟩
              have ha2K : a ^ 2 ≤ K := (Nat.pow_le_pow_left (haI.2.trans hr_le_M) 2).trans hM2K
              refine ⟨⟨haI, hcop⟩, ?_⟩
              rw [← Nat.modEq_iff_dvd' ha2K, sq]; exact hmod
          rw [← Finset.mul_sum, ← Finset.sum_filter, hfilt_eq]
          have hsum_const : ∑ _a ∈ S_r.filter (fun a => (a * a) % d = K % d), (d : ℝ) =
              (d : ℝ) * ((S_r.filter (fun a => (a * a) % d = K % d)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [hsum_const, mul_assoc]
        rw [hsum_a]
        have hcard_d : ((S_r.filter (fun a => (a * a) % d = K % d)).card : ℝ) =
            (Nat.totient (r / d) : ℝ) * (coprimeQuadRootCount K d : ℝ) := by
          have hfilt_eq2 : S_r.filter (fun a => (a * a) % d = K % d) =
              (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r ∧ (a * a) % d = K % d) := by
            ext a; simp only [S_r, Finset.mem_filter]; tauto
          rw [hfilt_eq2]
          exact card_coprime_Icc_filter_dvd K r d hr1 hsq hdr
        rw [hcard_d]; ring
      rw [← Finset.sum_mul, hswap]; ring
    have hcop_err :
        |2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
          (∑ a ∈ S_r, ram a *
            ((∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % r = a % r),
                φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) - Φ / (Nat.totient r : ℝ)))| ≤
        2 * Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (R₁ : ℝ) * (M : ℝ))) ^ 2 := by
      have hcard_Sr : (S_r.card : ℝ) = (Nat.totient r : ℝ) := by
        exact_mod_cast card_coprime_Icc r hr1
      have hsum_a_bd :
          |∑ a ∈ S_r, ram a *
            ((∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % r = a % r),
                φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) - Φ / (Nat.totient r : ℝ))| ≤
          (Nat.totient r : ℝ) ^ 2 *
            (Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (R₁ : ℝ) * (M : ℝ))) ^ 2) := by
        calc _ ≤ ∑ a ∈ S_r, |ram a| *
              |(∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % r = a % r),
                  φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) - Φ / (Nat.totient r : ℝ)| := by
              refine (Finset.abs_sum_le_sum_abs ..).trans_eq ?_
              refine Finset.sum_congr rfl fun a _ => abs_mul ..
          _ ≤ ∑ _a ∈ S_r, (Nat.totient r : ℝ) *
                (Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (R₁ : ℝ) * (M : ℝ))) ^ 2) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have habel := sum_phi_vonMangoldt_ap_diff hKφ0 hKφ1 hφcont hφsupp hφbdd hφlip
                hCgrh hGrh M r a hM2 hr1 (Finset.mem_filter.mp ha).2
              have hlog_r_R1 : Real.log (2 * (r : ℝ) * (M : ℝ)) ≤ Real.log (2 * (R₁ : ℝ) * (M : ℝ)) := by
                refine Real.log_le_log (by positivity) ?_
                have : (r : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hrR₁
                nlinarith
              have hlog_nn : 0 ≤ Real.log (2 * (r : ℝ) * (M : ℝ)) := by
                refine Real.log_nonneg ?_
                have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
                have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
                nlinarith
              have habel2 := habel.trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hlog_nn hlog_r_R1 2) (by positivity))
              exact mul_le_mul (hram_bd a) habel2 (abs_nonneg _) (by positivity)
          _ = (S_r.card : ℝ) * ((Nat.totient r : ℝ) *
                (Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (R₁ : ℝ) * (M : ℝ))) ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (Nat.totient r : ℝ) ^ 2 *
                (Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (R₁ : ℝ) * (M : ℝ))) ^ 2) := by
              rw [hcard_Sr]; ring
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc 2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
            |∑ a ∈ S_r, _|
          ≤ 2 * (1 / (Nat.totient r : ℝ) ^ 2) *
              ((Nat.totient r : ℝ) ^ 2 *
                (Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (R₁ : ℝ) * (M : ℝ))) ^ 2)) := by
            rw [div_pow, hmu2_eq]
            exact mul_le_mul_of_nonneg_left hsum_a_bd (by positivity)
        _ = _ := by field_simp [hphi_pos.ne']
    have hsplit_r : ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m * ram m =
        (∑ m ∈ M_cop, φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m * ram m) +
        ∑ m ∈ M_noncop, φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m * ram m := by
      rw [hpart, Finset.sum_union hdisj]
    have hdiff_id :
        (2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
          ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m * ram m) -
        2 * Φ * ((((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 3) *
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
            (d : ℝ) * (Nat.totient (r / d) : ℝ) * (coprimeQuadRootCount K d : ℝ)) =
        2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
          (∑ a ∈ S_r, ram a *
            ((∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % r = a % r),
                φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) - Φ / (Nat.totient r : ℝ))) +
        2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
          ∑ m ∈ M_noncop, φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m * ram m := by
      rw [hsplit_r, hM_cop_part, ← hS_main_r_eq]
      have halg : ∀ x, ram x * ((∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % r = x % r),
            φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) - Φ / (Nat.totient r : ℝ)) =
          ram x * (∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % r = x % r),
            φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m) -
          ram x * (Φ / (Nat.totient r : ℝ)) := fun _ => mul_sub ..
      simp_rw [halg, Finset.sum_sub_distrib]
      ring
    rw [hdiff_id]
    exact (abs_add_le ..).trans (add_le_add hcop_err hnoncop_err)
  · have hmu0 : ArithmeticFunction.moebius r = 0 :=
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    simp only [hmu0, Int.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_mul, sub_self, abs_zero]
    positivity

lemma major_arc_head_lower {φ : ℝ → ℝ} {Kφ0 Kφ1 cW cφ C_grh : ℝ}
    (hKφ0 : 0 ≤ Kφ0) (hKφ1 : 0 ≤ Kφ1) (hcW : 0 < cW) (hcφ : 0 < cφ) (hCgrh : 0 < C_grh)
    (hφcont : Continuous φ) (hφnn : ∀ x, 0 ≤ φ x) (hφsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0) (hφlip : ∀ x y, |φ x - φ y| ≤ Kφ1 * |x - y|)
    (hGrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {KW0 KW1 KW2 : ℝ} (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1) (hKW2 : 0 ≤ KW2)
    (hWbdd : ∀ x, |W_fn x| ≤ KW0) (hWlip : ∀ x y, |W_fn x - W_fn y| ≤ KW1 * |x - y|)
    (hW2nd : ∀ x h : ℝ, |W_fn (x + 2 * h) - 2 * W_fn (x + h) + W_fn x| ≤ KW2 * h ^ 2)
    {N M R₀ R₁ K : ℕ} (hN100 : 100 ≤ N) (hKeq : N = 2 * K) (hM2 : 2 ≤ M)
    (hR₁ : 85000000 ≤ R₁) (hR₁R₀ : R₁ ≤ R₀) (h10 : 10 * R₀ ≤ M) (hM2K : M ^ 2 ≤ K)
    (hM2_sqrt : (M : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ)) (h2M2_lt : 5 * (2 * M ^ 2) < N)
    (hJ0_ge : cW * (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, W_fn ((n : ℝ) / (N : ℝ)) * W_fn (((N - n : ℕ) : ℝ) / (N : ℝ)))
    (hΦ_ge : cφ * (M : ℝ) ≤ ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)))
    (hΛ_le : ∑ m ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt m ≤ 2 * (M : ℝ))
    (hHeadErr : 2 * (R₁ : ℝ) * (Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (R₁ : ℝ) * (M : ℝ))) ^ 2) +
      4 * Kφ0 * (R₁ : ℝ) ^ 2 * (Real.log (M : ℝ)) ^ 2 ≤ (cφ / 4) * (M : ℝ))
    (hReplErr : (R₁ : ℝ) * (4 * Kφ0 * (M : ℝ)) *
      (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) + KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)) ≤
      (cW * cφ / 12) * ((M : ℝ) * (N : ℝ))) :
    let V : ℝ → ℂ := fun β => ∑ n ∈ Finset.Icc 1 N, (W_fn ((n : ℝ) / (N : ℝ)) : ℂ) *
      SingleNMajorMainAndSieveL2Aux.e ((n : ℝ) * β)
    let M_arc : ℕ → ℝ → ℂ := fun q β =>
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * V β
    (cW * cφ / 6) * ((M : ℝ) * (N : ℝ)) ≤
      (Finset.sum (Finset.Icc 1 R₁) (fun r =>
        Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c =>
          let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
          let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
          let rad : ℝ := (R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)
          intervalIntegral (fun β : ℝ =>
            (M_arc q₁ β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
              M_arc q₂ β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) (-rad) rad volume))).re := by
  intro V M_arc
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_eq : V = fun β => ∑ n ∈ Finset.Icc 1 N, (W_fn ((n : ℝ) / (N : ℝ)) : ℂ) *
      SingleNMajorMainAndSieveL2Aux.e ((n : ℝ) * β) := rfl
  have hrc_eq : ∀ r ∈ Finset.Icc 1 R₁,
      ∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
        intervalIntegral (fun β : ℝ =>
          (M_arc ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            M_arc ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          S_P_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume =
      if ¬ 2 ∣ r then
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, ((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
            (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
              SingleNMajorMainAndSieveL2Aux.e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) *
            intervalIntegral (fun β : ℝ => V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
              (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
              ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume
      else 0 := fun r hr => major_arc_rc_sum_eq_vm W_fn φ N M R₀ K r hKeq hM2K (Finset.mem_Icc.mp hr).1
  rw [Finset.sum_congr rfl hrc_eq, ← Finset.sum_filter]
  let J0 : ℝ := ∑ n ∈ Finset.Icc 1 N, W_fn ((n : ℝ) / (N : ℝ)) * W_fn (((N - n : ℕ) : ℝ) / (N : ℝ))
  let totalC : ℂ :=
    ∑ r ∈ (Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r),
      ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, ((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
          (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
            SingleNMajorMainAndSieveL2Aux.e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) *
          intervalIntegral (fun β : ℝ => V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
            (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
            ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume
  let mainC : ℂ :=
    ∑ r ∈ (Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r),
      ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, ((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
          (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
            SingleNMajorMainAndSieveL2Aux.e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) * (J0 : ℂ)
  have hInt_diff : ∀ r ∈ (Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r), ∀ m ∈ Finset.Icc 1 M,
      ‖intervalIntegral (fun β : ℝ => V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
        (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
        ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume - (J0 : ℂ)‖ ≤
        2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
          KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2) := fun r hr m hm =>
    major_arc_head_int_diff hKW0 hKW1 hKW2 hWbdd hWlip hW2nd (by omega : 20 ≤ N) hNpos hM2
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      ((Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2.trans hR₁R₀)
      h10 hM2_sqrt h2M2_lt hm
  have hram_triv : ∀ r : ℕ, 1 ≤ r → ∀ m : ℕ,
      ‖∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
        SingleNMajorMainAndSieveL2Aux.e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))‖ ≤ (Nat.totient r : ℝ) := by
    intro r hr m
    calc _ ≤ ∑ _c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r), (1 : ℝ) :=
          (norm_sum_le ..).trans (Finset.sum_le_sum fun c _ => (SingleNMajorMainAndSieveL2Aux.norm_e _).le)
      _ = (((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (Nat.totient r : ℝ) := by exact_mod_cast card_coprime_Icc r hr
  have hdiff_eq : totalC - mainC =
      ∑ r ∈ (Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r),
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, ((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
            (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
              SingleNMajorMainAndSieveL2Aux.e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) *
            (intervalIntegral (fun β : ℝ => V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
              (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
              ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume - (J0 : ℂ)) := by
    dsimp only [totalC, mainC]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun m _ => by ring
  have hrepl_norm : ‖totalC - mainC‖ ≤ (cW * cφ / 12) * ((M : ℝ) * (N : ℝ)) := by
    rw [hdiff_eq]
    have hsum_phi_vm : ∑ m ∈ Finset.Icc 1 M, |φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m| ≤
        2 * Kφ0 * (M : ℝ) := by
      calc ∑ m ∈ Finset.Icc 1 M, |φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m|
          ≤ ∑ m ∈ Finset.Icc 1 M, Kφ0 * ArithmeticFunction.vonMangoldt m := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_mul_of_nonneg_right (hφbdd _) ArithmeticFunction.vonMangoldt_nonneg
        _ = Kφ0 * ∑ m ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt m := (Finset.mul_sum ..).symm
        _ ≤ Kφ0 * (2 * (M : ℝ)) := mul_le_mul_of_nonneg_left hΛ_le hKφ0
        _ = 2 * Kφ0 * (M : ℝ) := by ring
    have hterm_r : ∀ r ∈ (Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r),
        ‖((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, ((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
            (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
              SingleNMajorMainAndSieveL2Aux.e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) *
            (intervalIntegral (fun β : ℝ => V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
              (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
              ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume - (J0 : ℂ))‖ ≤
        4 * Kφ0 * (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
          KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      have hphi1 : (1 : ℝ) ≤ (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
      have hmu_le : ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 ≤ 1 := by
        by_cases hsq : Squarefree r
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
      have hcoef : 2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
          (Nat.totient r : ℝ) ≤ 2 := by
        rw [div_pow]
        have hne : (Nat.totient r : ℝ) ≠ 0 := by linarith
        have heq : 2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2) *
            (Nat.totient r : ℝ) =
            2 * ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (Nat.totient r : ℝ) := by
          field_simp [hne]
        rw [heq, div_le_iff₀ (by linarith)]
        nlinarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      set E0 := 2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) + KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)
      have hsum_m : ‖∑ m ∈ Finset.Icc 1 M, ((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
            (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
              SingleNMajorMainAndSieveL2Aux.e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) *
            (intervalIntegral (fun β : ℝ => V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
              (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
              ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume - (J0 : ℂ))‖ ≤
          (2 * Kφ0 * (M : ℝ)) * ((Nat.totient r : ℝ) * E0) := by
        calc _ ≤ ∑ m ∈ Finset.Icc 1 M,
              ‖((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ *
              ‖∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
                SingleNMajorMainAndSieveL2Aux.e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))‖ *
              ‖intervalIntegral _ _ _ volume - (J0 : ℂ)‖ :=
            (norm_sum_le ..).trans (Finset.sum_le_sum fun m _ => by rw [norm_mul, norm_mul])
          _ ≤ ∑ m ∈ Finset.Icc 1 M,
              |φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m| * ((Nat.totient r : ℝ) * E0) := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [Complex.norm_real, Real.norm_eq_abs, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (hram_triv r hr1 m) (hInt_diff r hr m hm)
              (norm_nonneg _) (by positivity)) (abs_nonneg _)
          _ = (∑ m ∈ Finset.Icc 1 M, |φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m|) *
              ((Nat.totient r : ℝ) * E0) := (Finset.sum_mul ..).symm
          _ ≤ (2 * Kφ0 * (M : ℝ)) * ((Nat.totient r : ℝ) * E0) :=
              mul_le_mul_of_nonneg_right hsum_phi_vm (by positivity)
      calc _ ≤ 2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
            ((2 * Kφ0 * (M : ℝ)) * ((Nat.totient r : ℝ) * E0)) :=
            mul_le_mul_of_nonneg_left hsum_m (by positivity)
        _ = (2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 * (Nat.totient r : ℝ)) *
              (2 * Kφ0 * (M : ℝ) * E0) := by ring
        _ ≤ 2 * (2 * Kφ0 * (M : ℝ) * E0) := mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = 4 * Kφ0 * (M : ℝ) * E0 := by ring
    have hcard_R1 : (((Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r)).card : ℝ) ≤ (R₁ : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset ..)).trans_eq (by rw [Nat.card_Icc]; omega)
    calc ‖∑ r ∈ (Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r), _‖
        ≤ (((Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r)).card : ℝ) *
            (4 * Kφ0 * (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
              KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2))) := by
          refine (norm_sum_le ..).trans ?_
          calc _ ≤ ∑ _r ∈ (Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r),
                  4 * Kφ0 * (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
                    KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)) := Finset.sum_le_sum hterm_r
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R₁ : ℝ) * (4 * Kφ0 * (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
            KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right hcard_R1 (by positivity)
      _ ≤ (cW * cφ / 12) * ((M : ℝ) * (N : ℝ)) := (mul_assoc ..).symm.trans_le hReplErr
  -- Now evaluate mainC.re
  let Φ : ℝ := ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ))
  let S_actual : ℝ :=
    ∑ r ∈ (Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r),
      2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
        ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m *
          (∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
            (if d ∣ (K - m ^ 2) then (d : ℝ) else 0))
  have hmain_real : mainC = ((J0 * S_actual : ℝ) : ℂ) := by
    dsimp only [mainC]
    rw [Complex.ofReal_mul]
    conv_rhs =>
      arg 2
      dsimp only [S_actual]
      rw [Complex.ofReal_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hram_m : ∀ m ∈ Finset.Icc 1 M,
        ((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
          (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
            SingleNMajorMainAndSieveL2Aux.e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) * (J0 : ℂ) =
        (J0 : ℂ) * ((φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m *
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
            (if d ∣ (K - m ^ 2) then (d : ℝ) else 0) : ℝ) : ℂ) := by
      intro m _
      rw [ramanujan_sum_eq r (K - m ^ 2) hr1, ← Complex.ofReal_mul, mul_comm _ (J0 : ℂ)]
    rw [Finset.sum_congr rfl hram_m, ← Finset.mul_sum, ← Complex.ofReal_sum]
    push_cast; ring
  let S_main : ℝ :=
    ∑ r ∈ (Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 3) *
        ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
          (d : ℝ) * (Nat.totient (r / d) : ℝ) * (coprimeQuadRootCount K d : ℝ)
  have hS_main_ge : (1 / 4 : ℝ) ≤ S_main := prime_quad_singular_lower K R₁ hR₁
  have hS_actual_diff : |S_actual - 2 * Φ * S_main| ≤
      2 * (R₁ : ℝ) * (Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (R₁ : ℝ) * (M : ℝ))) ^ 2) +
      4 * Kφ0 * (R₁ : ℝ) ^ 2 * (Real.log (M : ℝ)) ^ 2 := by
    have hper_r : ∀ r ∈ (Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r),
        |(2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
          ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m *
            (∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
              (if d ∣ (K - m ^ 2) then (d : ℝ) else 0))) -
         2 * Φ * ((((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 3) *
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
            (d : ℝ) * (Nat.totient (r / d) : ℝ) * (coprimeQuadRootCount K d : ℝ))| ≤
        2 * Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (R₁ : ℝ) * (M : ℝ))) ^ 2 +
          4 * Kφ0 * (R₁ : ℝ) * (Real.log (M : ℝ)) ^ 2 := by
      intro r hr
      exact major_arc_head_per_r hKφ0 hKφ1 hCgrh hφcont hφsupp hφbdd hφlip hGrh hM2
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
        (((Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2.trans hR₁R₀).trans (by omega))
        hM2K
    have hcard_R1 : (((Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r)).card : ℝ) ≤ (R₁ : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset ..)).trans_eq (by rw [Nat.card_Icc]; omega)
    dsimp only [S_actual, S_main]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ (Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r),
            ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
              ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * ArithmeticFunction.vonMangoldt m *
                (∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
                  (if d ∣ (K - m ^ 2) then (d : ℝ) else 0))) -
             2 * Φ * ((((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 3) *
              ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
                (d : ℝ) * (Nat.totient (r / d) : ℝ) * (coprimeQuadRootCount K d : ℝ)))|
        ≤ ∑ _r ∈ (Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r),
            (2 * Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (R₁ : ℝ) * (M : ℝ))) ^ 2 +
              4 * Kφ0 * (R₁ : ℝ) * (Real.log (M : ℝ)) ^ 2) :=
          (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum hper_r)
      _ = (((Finset.Icc 1 R₁).filter (fun r => ¬ 2 ∣ r)).card : ℝ) *
            (2 * Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (R₁ : ℝ) * (M : ℝ))) ^ 2 +
              4 * Kφ0 * (R₁ : ℝ) * (Real.log (M : ℝ)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R₁ : ℝ) *
            (2 * Kφ1 * (C_grh + 1) * Real.sqrt (M : ℝ) * (Real.log (2 * (R₁ : ℝ) * (M : ℝ))) ^ 2 +
              4 * Kφ0 * (R₁ : ℝ) * (Real.log (M : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_R1 (by positivity)
      _ = _ := by ring
  have hS_actual_ge : (cφ / 4) * (M : ℝ) ≤ S_actual := by
    have hlo := (abs_le.mp (hS_actual_diff.trans hHeadErr)).1
    have hΦ_nn : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => hφnn _
    have h2Phi : (cφ / 2) * (M : ℝ) ≤ 2 * Φ * S_main := by
      calc (cφ / 2) * (M : ℝ) = 2 * (cφ * (M : ℝ)) * (1 / 4 : ℝ) := by ring
        _ ≤ 2 * Φ * S_main :=
            mul_le_mul (mul_le_mul_of_nonneg_left hΦ_ge (by norm_num)) hS_main_ge (by norm_num) (by positivity)
    calc (cφ / 4) * (M : ℝ)
        = (cφ / 2) * (M : ℝ) + -((cφ / 4) * (M : ℝ)) := by ring
      _ ≤ 2 * Φ * S_main + (S_actual - 2 * Φ * S_main) := add_le_add h2Phi hlo
      _ = S_actual := by ring
  have hmain_ge : (cW * cφ / 4) * ((M : ℝ) * (N : ℝ)) ≤ mainC.re := by
    rw [hmain_real, Complex.ofReal_re]
    have hJ0_nn : 0 ≤ J0 := (mul_pos hcW hNpos).le.trans hJ0_ge
    calc (cW * cφ / 4) * ((M : ℝ) * (N : ℝ))
        = (cW * (N : ℝ)) * ((cφ / 4) * (M : ℝ)) := by ring
      _ ≤ J0 * S_actual := mul_le_mul hJ0_ge hS_actual_ge (by positivity) hJ0_nn
  have hre_diff : |totalC.re - mainC.re| ≤ ‖totalC - mainC‖ := by
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hlow : -((cW * cφ / 12) * ((M : ℝ) * (N : ℝ))) ≤ totalC.re - mainC.re :=
    (abs_le.mp (hre_diff.trans hrepl_norm)).1
  change (cW * cφ / 6) * ((M : ℝ) * (N : ℝ)) ≤ totalC.re
  calc (cW * cφ / 6) * ((M : ℝ) * (N : ℝ))
      = (cW * cφ / 4) * ((M : ℝ) * (N : ℝ)) + -((cW * cφ / 12) * ((M : ℝ) * (N : ℝ))) := by ring
    _ ≤ mainC.re + (totalC.re - mainC.re) := add_le_add hmain_ge hlow
    _ = totalC.re := by ring

end

end Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.MajorMain
