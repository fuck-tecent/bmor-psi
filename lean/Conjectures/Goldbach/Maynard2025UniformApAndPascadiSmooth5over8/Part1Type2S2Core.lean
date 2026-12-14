import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type2S1Aux

/-!
`Part1Type2S2Core`: Core Fejér-kernel, linear-congruence counting, 1D Poisson in `n₂`,
and `ℓ = 0` closure lemmas for Part 1 Type II Stage 2 (`Part1Type2S2`).

Provides:
1. `conj_stdAddChar`: conjugation identity for `ZMod.stdAddChar`.
2. `fourier_dispPhiS_zero_nonneg_real`: `𝓕 dispPhiS 0 = (I0 : ℂ)` with `0 ≤ I0`.
3. `fejerZMod`, `fejerZMod_nonneg`, `fejerZMod_zero`, `fejerZMod_eq_complex_sum`,
   `sum_fejerZMod_nonzero_le`, `sum_fejerZMod_over_s2_le`: exact divisor-free discrete Fejér bounds.
4. `card_sh_cong_le`: `≤ 4 * H_G` count of `(s₁, h)` solving `c₀ * s₁ = h` in `ZMod s₂` (`H_G < s₂`).
5. `type2_poisson_n2_eq` and `type2_poisson_n2_tail_bound`: 1D Poisson in `n₂ mod (dg * s₂)`
   producing `kloostermanSum s₂ (ℓ * dg⁻¹) B` and general-order (`K_dec ≥ 2`) truncation tail.
6. `type2S2OscBlock`: Stage-2 truncated (`1 ≤ |ℓ| ≤ L_G`) oscillatory block passed to Stage 3.
7. `type2_s2_l0_bound`: complete Stage-2 `ℓ = 0` bound via Parseval + `card_sh_cong_le` + Fejér.
-/

namespace MaynardPascadi.Part1Type2S2

open Finset Filter MeasureTheory Set Real Complex
open scoped ContDiff SchwartzMap FourierTransform BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1A
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part1Type1
open MaynardPascadi.Part1Type2S1Core
open MaynardPascadi.Part1Type2S1

noncomputable section

/-! ### 1. Basic character conjugation and reality of `𝓕 dispPhiS 0` -/

lemma conj_stdAddChar {m : ℕ} [NeZero m] (y : ZMod m) :
    starRingEnd ℂ (ZMod.stdAddChar y) = ZMod.stdAddChar (-y) := by
  have hy : y = ((y.val : ℤ) : ZMod m) := by simp
  have hny : -y = ((-(y.val : ℤ) : ℤ) : ZMod m) := by rw [Int.cast_neg, ← hy]
  conv_lhs => rw [hy]
  conv_rhs => rw [hny]
  rw [stdAddChar_intCast_eq_e, stdAddChar_intCast_eq_e]
  unfold crossCuspExp
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma norm_stdAddChar {m : ℕ} [NeZero m] (y : ZMod m) :
    ‖ZMod.stdAddChar y‖ = 1 := by
  have hy : y = ((y.val : ℤ) : ZMod m) := by simp
  rw [hy, stdAddChar_intCast_eq_e, crossCuspExp_norm]

lemma fourier_dispPhiS_zero_nonneg_real :
    ∃ I0 : ℝ, 0 ≤ I0 ∧ 𝓕 (dispPhiS : ℝ → ℂ) 0 = (I0 : ℂ) := by
  refine ⟨∫ x : ℝ, dispPhi x, MeasureTheory.integral_nonneg dispPhi_nonneg, ?_⟩
  rw [Real.fourier_eq']
  simp only [inner_zero_right, neg_zero, Real.fourierChar_apply, mul_zero, zero_mul,
    Complex.ofReal_zero, Complex.exp_zero, one_smul, dispPhiS_apply]
  exact integral_ofReal (f := dispPhi)

lemma sum_stdAddChar_univ {m : ℕ} [NeZero m] (a : ZMod m) :
    (∑ x : ZMod m, ZMod.stdAddChar (a * x)) = if a = 0 then (m : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, ↓reduceIte]
  · rw [ite_eq_right ha]
    have hshift : ∀ y : ZMod m,
        ZMod.stdAddChar (a * y) * (∑ x : ZMod m, ZMod.stdAddChar (a * x)) =
        ∑ x : ZMod m, ZMod.stdAddChar (a * x) := fun y => by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => y + x) (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => add_left_cancel h) (fun z _ => ⟨z - y, Finset.mem_univ _, by ring⟩) fun x _ => ?_
      rw [← AddChar.map_add_eq_mul, mul_add]
    have hex : ∃ y : ZMod m, ZMod.stdAddChar (a * y) ≠ 1 := by
      refine ⟨1, ?_⟩
      rw [mul_one]
      have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
      have ha_lt : a.val < m := ZMod.val_lt a
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
      have ha_cast : a = ((a.val : ℤ) : ZMod m) := by simp
      rw [ha_cast, stdAddChar_intCast_eq_e]
      unfold crossCuspExp
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hre : (a.val : ℝ) / (m : ℝ) = (k : ℝ) := by
        have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hC : (((a.val : ℝ) / (m : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
          apply mul_left_cancel₀ h2piI
          calc (2 * (Real.pi : ℂ) * Complex.I) * (((a.val : ℝ) / (m : ℝ) : ℝ) : ℂ)
              = 2 * (Real.pi : ℂ) * Complex.I * ((((a.val : ℤ) : ℝ) / (m : ℝ) : ℝ) : ℂ) := by push_cast; ring
            _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
            _ = (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℝ) : ℂ) := by push_cast; ring
        exact Complex.ofReal_injective hC
      have h0lt : (0 : ℝ) < (k : ℝ) := by rw [← hre]; positivity
      have hlt1 : (k : ℝ) < 1 := by
        rw [← hre, div_lt_one hm_pos]; exact_mod_cast ha_lt
      have hk_pos : (0 : ℤ) < k := by exact_mod_cast h0lt
      have hk_lt1 : k < 1 := by exact_mod_cast hlt1
      omega
    obtain ⟨y, hy⟩ := hex
    have hmul := hshift y
    have hsub : (ZMod.stdAddChar (a * y) - 1) * (∑ x : ZMod m, ZMod.stdAddChar (a * x)) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hy)

/-! ### 2. Discrete Fejér kernel on `ZMod m` and divisor-free sums -/

/-- Discrete Fejér kernel of length `K` on `ZMod m`. -/
def fejerZMod (K : ℕ) {m : ℕ} [NeZero m] (x : ZMod m) : ℝ :=
  (1 / (K : ℝ)) * ‖∑ k ∈ Finset.range K, ZMod.stdAddChar ((k : ZMod m) * x)‖ ^ 2

lemma fejerZMod_nonneg (K : ℕ) {m : ℕ} [NeZero m] (x : ZMod m) :
    0 ≤ fejerZMod K x := by
  unfold fejerZMod; positivity

lemma fejerZMod_zero {K : ℕ} (hK : 1 ≤ K) {m : ℕ} [NeZero m] :
    fejerZMod K (0 : ZMod m) = (K : ℝ) := by
  unfold fejerZMod
  simp only [mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Complex.norm_natCast]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  field_simp [hKpos.ne']

/-- Exact Fourier expansion of `fejerZMod K x`. -/
theorem fejerZMod_eq_complex_sum {K : ℕ} (hK : 1 ≤ K) {m : ℕ} [NeZero m] (x : ZMod m) :
    ((fejerZMod K x : ℝ) : ℂ) =
      ∑ h ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (((1 - (h.natAbs : ℝ) / (K : ℝ) : ℝ) : ℂ)) * ZMod.stdAddChar ((h : ZMod m) * x) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKne : (K : ℂ) ≠ 0 := by exact_mod_cast hKpos.ne'
  have hsq : ((‖∑ k ∈ Finset.range K, ZMod.stdAddChar ((k : ZMod m) * x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
        ZMod.stdAddChar ((((k₁ : ℤ) - (k₂ : ℤ)) : ZMod m) * x) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [conj_stdAddChar, ← AddChar.map_add_eq_mul]
    congr 1; push_cast; ring
  have hfib : (∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
        ZMod.stdAddChar ((((k₁ : ℤ) - (k₂ : ℤ)) : ZMod m) * x)) =
      ∑ h ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (((K - h.natAbs : ℕ) : ℂ)) * ZMod.stdAddChar ((h : ZMod m) * x) := by
    rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ Finset.range K ×ˢ Finset.range K,
        ((p.1 : ℤ) - (p.2 : ℤ)) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      have h1' := Finset.mem_range.mp h1
      have h2' := Finset.mem_range.mp h2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hhI := Finset.mem_Icc.mp hh
    have hcongr : (∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h),
          ZMod.stdAddChar ((((p.1 : ℤ) - (p.2 : ℤ)) : ZMod m) * x)) =
        (((Finset.range K ×ˢ Finset.range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card : ℂ) *
          ZMod.stdAddChar ((h : ZMod m) * x) := by
      calc _ = ∑ _p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h),
              ZMod.stdAddChar ((h : ZMod m) * x) :=
            Finset.sum_congr rfl fun p hp => by rw [← Int.cast_sub, (Finset.mem_filter.mp hp).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    congr 1
    have hcard : ((Finset.range K ×ˢ Finset.range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
        K - h.natAbs := by
      by_cases h0 : 0 ≤ h
      · have hbi : ((Finset.range K ×ˢ Finset.range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
            (Finset.range (K - h.natAbs)).card := by
          refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            obtain ⟨hpP, hpeq⟩ := Finset.mem_filter.mp hp
            have h1 := Finset.mem_range.mp (Finset.mem_product.mp hpP).1
            exact Finset.mem_range.mpr (by omega)
          · intro p₁ hp₁ p₂ hp₂ h2
            have he1 := (Finset.mem_filter.mp hp₁).2
            have he2 := (Finset.mem_filter.mp hp₂).2
            ext <;> omega
          · intro k₂ hk₂
            have hk2' := Finset.mem_range.mp hk₂
            refine ⟨(k₂ + h.natAbs, k₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
        rw [hbi, Finset.card_range]
      · have hbi : ((Finset.range K ×ˢ Finset.range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
            (Finset.range (K - h.natAbs)).card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp
            obtain ⟨hpP, hpeq⟩ := Finset.mem_filter.mp hp
            have h2 := Finset.mem_range.mp (Finset.mem_product.mp hpP).2
            exact Finset.mem_range.mpr (by omega)
          · intro p₁ hp₁ p₂ hp₂ h1
            have he1 := (Finset.mem_filter.mp hp₁).2
            have he2 := (Finset.mem_filter.mp hp₂).2
            ext <;> omega
          · intro k₁ hk₁
            have hk1' := Finset.mem_range.mp hk₁
            refine ⟨(k₁, k₁ + h.natAbs), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
        rw [hbi, Finset.card_range]
    exact_mod_cast hcard
  unfold fejerZMod
  rw [Complex.ofReal_mul, hsq, hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hhI := Finset.mem_Icc.mp hh
  have hle : h.natAbs ≤ K := by omega
  rw [← mul_assoc]
  congr 1
  have hrat : (1 / (K : ℝ)) * ((K - h.natAbs : ℕ) : ℝ) = 1 - (h.natAbs : ℝ) / (K : ℝ) := by
    rw [Nat.cast_sub hle]; field_simp [hKpos.ne']
  exact_mod_cast hrat

/-- Exact divisor-free Fejér sum bound over nonzero residues mod `m`:
`∑_{x ≠ 0} fejerZMod K x ≤ m`. -/
theorem sum_fejerZMod_nonzero_le {K m : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) [NeZero m] :
    (∑ x ∈ (Finset.univ : Finset (ZMod m)).filter (· ≠ 0), fejerZMod K x) ≤ (m : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  -- Evaluate `∑ x : ZMod m, fejerZMod K x` via Parseval on `ZMod m`
  have htotC : (((∑ x : ZMod m, fejerZMod K x : ℝ) : ℂ)) =
      (((m : ℝ) / (K : ℝ) : ℝ) : ℂ) *
        ((((Finset.range K ×ˢ Finset.range K).filter
            (fun p => ((p.1 : ZMod m) = (p.2 : ZMod m)))).card : ℕ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have h1 : (∑ x : ZMod m, ((fejerZMod K x : ℝ) : ℂ)) =
        (((1 / (K : ℝ) : ℝ) : ℂ)) *
          ∑ x : ZMod m, ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
            ZMod.stdAddChar ((((k₁ : ℤ) - (k₂ : ℤ)) : ZMod m) * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold fejerZMod
      rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [conj_stdAddChar, ← AddChar.map_add_eq_mul]
      congr 1; push_cast; ring
    rw [h1]
    have hswap : (∑ x : ZMod m, ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K,
          ZMod.stdAddChar ((((k₁ : ℤ) - (k₂ : ℤ)) : ZMod m) * x)) =
        ∑ p ∈ Finset.range K ×ˢ Finset.range K,
          ∑ x : ZMod m, ZMod.stdAddChar ((((p.1 : ℤ) - (p.2 : ℤ)) : ZMod m) * x) := by
      calc _ = ∑ k₁ ∈ Finset.range K, ∑ x : ZMod m, ∑ k₂ ∈ Finset.range K,
              ZMod.stdAddChar ((((k₁ : ℤ) - (k₂ : ℤ)) : ZMod m) * x) := Finset.sum_comm
        _ = ∑ k₁ ∈ Finset.range K, ∑ k₂ ∈ Finset.range K, ∑ x : ZMod m,
              ZMod.stdAddChar ((((k₁ : ℤ) - (k₂ : ℤ)) : ZMod m) * x) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := (Finset.sum_product' _ _ _).symm
    rw [hswap]
    have hsum_orth : (∑ p ∈ Finset.range K ×ˢ Finset.range K,
          ∑ x : ZMod m, ZMod.stdAddChar ((((p.1 : ℤ) - (p.2 : ℤ)) : ZMod m) * x)) =
        (m : ℂ) * ((((Finset.range K ×ˢ Finset.range K).filter
            (fun p => ((p.1 : ZMod m) = (p.2 : ZMod m)))).card : ℕ) : ℂ) := by
      have hpt : ∀ p ∈ Finset.range K ×ˢ Finset.range K,
          (∑ x : ZMod m, ZMod.stdAddChar ((((p.1 : ℤ) - (p.2 : ℤ)) : ZMod m) * x)) =
          if ((p.1 : ZMod m) = (p.2 : ZMod m)) then (m : ℂ) else 0 := fun p _ => by
        rw [sum_stdAddChar_univ]
        have hiff : ((((p.1 : ℤ) - (p.2 : ℤ)) : ZMod m) = 0) ↔ ((p.1 : ZMod m) = (p.2 : ZMod m)) := by
          push_cast; exact sub_eq_zero
        by_cases hc : ((p.1 : ZMod m) = (p.2 : ZMod m))
        · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
        · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum_orth, ← mul_assoc]
    congr 1; push_cast; ring
  -- Count pairs `(k₁, k₂) ∈ range K × range K` with `k₁ ≡ k₂ (mod m)`:
  -- Write `K = qm * m + rm` (`rm = K % m`).
  set qm := K / m
  set rm := K % m
  have hdivmod : m * qm + rm = K := Nat.div_add_mod K m
  have hrm_lt : rm < m := Nat.mod_lt K hm
  have hcard_pairs : ((Finset.range K ×ˢ Finset.range K).filter
        (fun p => ((p.1 : ZMod m) = (p.2 : ZMod m)))).card =
      rm * (qm + 1) ^ 2 + (m - rm) * qm ^ 2 := by
    have hfib : ((Finset.range K ×ˢ Finset.range K).filter
          (fun p => ((p.1 : ZMod m) = (p.2 : ZMod m)))).card =
        ∑ r ∈ Finset.range m, ((Finset.range K).filter (fun k => k % m = r)).card ^ 2 := by
      have h1 : ∀ p ∈ Finset.range K ×ˢ Finset.range K,
          ((p.1 : ZMod m) = (p.2 : ZMod m)) ↔ p.1 % m = p.2 % m := fun p _ =>
        ZMod.natCast_eq_natCast_iff' p.1 p.2 m
      rw [Finset.card_filter, Finset.sum_product]
      have hstep : ∀ k₁ ∈ Finset.range K,
          (∑ k₂ ∈ Finset.range K, if (k₁ : ZMod m) = (k₂ : ZMod m) then 1 else 0) =
          ((Finset.range K).filter (fun k₂ => k₂ % m = k₁ % m)).card := fun k₁ _ => by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        have heq : ((k₁ : ZMod m) = (k₂ : ZMod m)) ↔ k₂ % m = k₁ % m := by
          rw [ZMod.natCast_eq_natCast_iff', eq_comm]
        by_cases hc : k₂ % m = k₁ % m
        · rw [ite_eq_left (heq.mpr hc), ite_eq_left hc]
        · rw [ite_eq_right (mt heq.mp hc), ite_eq_right hc]
      rw [Finset.sum_congr rfl hstep]
      have hmaps : ∀ k ∈ Finset.range K, k % m ∈ Finset.range m := fun k _ =>
        Finset.mem_range.mpr (Nat.mod_lt k hm)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun r _ => ?_
      calc ∑ k₁ ∈ (Finset.range K).filter (fun k => k % m = r),
              ((Finset.range K).filter (fun k₂ => k₂ % m = k₁ % m)).card
          = ∑ _k₁ ∈ (Finset.range K).filter (fun k => k % m = r),
              ((Finset.range K).filter (fun k₂ => k₂ % m = r)).card :=
            Finset.sum_congr rfl fun k₁ hk₁ => by rw [(Finset.mem_filter.mp hk₁).2]
        _ = ((Finset.range K).filter (fun k => k % m = r)).card ^ 2 := by
            rw [Finset.sum_const, smul_eq_mul, sq]
    rw [hfib]
    have hcount_r : ∀ r ∈ Finset.range m,
        ((Finset.range K).filter (fun k => k % m = r)).card = if r < rm then qm + 1 else qm := by
      intro r hr
      have hr_lt : r < m := Finset.mem_range.mp hr
      set cnt := if r < rm then qm + 1 else qm
      have hbi : ((Finset.range K).filter (fun k => k % m = r)).card = (Finset.range cnt).card := by
        refine Finset.card_bij (fun k _ => k / m) ?_ ?_ ?_
        · intro k hk
          obtain ⟨hkK, hkm⟩ := Finset.mem_filter.mp hk
          have hk_lt : k < K := Finset.mem_range.mp hkK
          have hdm : m * (k / m) + r = k := by rw [← hkm]; exact Nat.div_add_mod k m
          refine Finset.mem_range.mpr ?_
          dsimp only [cnt]; split_ifs with hlt <;> nlinarith
        · intro k₁ hk₁ k₂ hk₂ hqeq
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          have hd1 := Nat.div_add_mod k₁ m
          have hd2 := Nat.div_add_mod k₂ m
          rw [hqeq] at hd1; omega
        · intro t ht
          have ht_lt : t < cnt := Finset.mem_range.mp ht
          have hval_lt : m * t + r < K := by dsimp only [cnt] at ht_lt; split_ifs at ht_lt <;> nlinarith
          have hmod : (m * t + r) % m = r := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
          have hdiv : (m * t + r) / m = t := by
            rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hr_lt, add_zero]
          exact ⟨m * t + r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hval_lt, hmod⟩, hdiv⟩
      rw [hbi, Finset.card_range]
    rw [Finset.sum_congr rfl fun r hr => by rw [hcount_r r hr]]
    have hsplit : Finset.range m = (Finset.range m).filter (· < rm) ∪ (Finset.range m).filter (fun r => ¬ r < rm) :=
      (Finset.filter_union_filter_not_eq _ _).symm
    have hdisj : Disjoint ((Finset.range m).filter (· < rm)) ((Finset.range m).filter (fun r => ¬ r < rm)) :=
      Finset.disjoint_filter_filter_not _ _ _
    rw [hsplit, Finset.sum_union hdisj]
    have hL : (∑ r ∈ (Finset.range m).filter (· < rm), (if r < rm then qm + 1 else qm) ^ 2) =
        rm * (qm + 1) ^ 2 := by
      have hf : (Finset.range m).filter (· < rm) = Finset.range rm := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
      calc ∑ r ∈ Finset.range rm, (if r < rm then qm + 1 else qm) ^ 2
          = ∑ _r ∈ Finset.range rm, (qm + 1) ^ 2 :=
            Finset.sum_congr rfl fun r hr => by rw [ite_eq_left (Finset.mem_range.mp hr)]
        _ = rm * (qm + 1) ^ 2 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hR : (∑ r ∈ (Finset.range m).filter (fun r => ¬ r < rm), (if r < rm then qm + 1 else qm) ^ 2) =
        (m - rm) * qm ^ 2 := by
      have hcard_c : ((Finset.range m).filter (fun r => ¬ r < rm)).card = m - rm := by
        have h1 := Finset.card_union_of_disjoint hdisj
        rw [← hsplit, Finset.card_range] at h1
        have hf : ((Finset.range m).filter (· < rm)).card = rm := by
          have : (Finset.range m).filter (· < rm) = Finset.range rm := by
            ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [this, Finset.card_range]
        omega
      calc ∑ r ∈ (Finset.range m).filter (fun r => ¬ r < rm), (if r < rm then qm + 1 else qm) ^ 2
          = ∑ _r ∈ (Finset.range m).filter (fun r => ¬ r < rm), qm ^ 2 :=
            Finset.sum_congr rfl fun r hr => by rw [ite_eq_right (Finset.mem_filter.mp hr).2]
        _ = (m - rm) * qm ^ 2 := by rw [Finset.sum_const, hcard_c, smul_eq_mul]
    rw [hL, hR]
  have htotR : (∑ x : ZMod m, fejerZMod K x) =
      ((m : ℝ) / (K : ℝ)) * ((rm * (qm + 1) ^ 2 + (m - rm) * qm ^ 2 : ℕ) : ℝ) := by
    have hC : (((∑ x : ZMod m, fejerZMod K x : ℝ) : ℂ)) =
        ((((m : ℝ) / (K : ℝ)) * ((rm * (qm + 1) ^ 2 + (m - rm) * qm ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [htotC, hcard_pairs]; push_cast; ring
    exact Complex.ofReal_injective hC
  have halg : (m : ℝ) * ((rm * (qm + 1) ^ 2 + (m - rm) * qm ^ 2 : ℕ) : ℝ) =
      (K : ℝ) ^ 2 + (rm : ℝ) * ((m : ℝ) - (rm : ℝ)) := by
    have hK_eq : (K : ℝ) = (m : ℝ) * (qm : ℝ) + (rm : ℝ) := by exact_mod_cast hdivmod.symm
    have hsub : ((m - rm : ℕ) : ℝ) = (m : ℝ) - (rm : ℝ) := Nat.cast_sub hrm_lt.le
    push_cast [hsub]; rw [hK_eq]; ring
  have hsplit_zero : (∑ x : ZMod m, fejerZMod K x) =
      fejerZMod K (0 : ZMod m) + ∑ x ∈ (Finset.univ : Finset (ZMod m)).filter (· ≠ 0), fejerZMod K x := by
    have herase : (Finset.univ : Finset (ZMod m)).filter (· ≠ 0) = Finset.univ.erase (0 : ZMod m) := by
      ext x; simp [Finset.mem_filter, Finset.mem_erase]
    rw [herase]
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _)).symm
  have hnonzero_eq : (∑ x ∈ (Finset.univ : Finset (ZMod m)).filter (· ≠ 0), fejerZMod K x) =
      (rm : ℝ) * ((m : ℝ) - (rm : ℝ)) / (K : ℝ) := by
    have h1 : (∑ x : ZMod m, fejerZMod K x) = (K : ℝ) + (rm : ℝ) * ((m : ℝ) - (rm : ℝ)) / (K : ℝ) := by
      rw [htotR]
      calc ((m : ℝ) / (K : ℝ)) * ((rm * (qm + 1) ^ 2 + (m - rm) * qm ^ 2 : ℕ) : ℝ)
          = ((m : ℝ) * ((rm * (qm + 1) ^ 2 + (m - rm) * qm ^ 2 : ℕ) : ℝ)) / (K : ℝ) := by ring
        _ = ((K : ℝ) ^ 2 + (rm : ℝ) * ((m : ℝ) - (rm : ℝ))) / (K : ℝ) := by rw [halg]
        _ = (K : ℝ) + (rm : ℝ) * ((m : ℝ) - (rm : ℝ)) / (K : ℝ) := by field_simp [hKpos.ne']
    rw [hsplit_zero, fejerZMod_zero hK] at h1
    linarith only [h1]
  rw [hnonzero_eq]
  have hrm_le_K : (rm : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : rm ≤ K)
  have hm_sub_le : (m : ℝ) - (rm : ℝ) ≤ (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) rm]
  have hm_sub_nn : 0 ≤ (m : ℝ) - (rm : ℝ) := by
    have : (rm : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm_lt.le
    linarith
  calc (rm : ℝ) * ((m : ℝ) - (rm : ℝ)) / (K : ℝ)
      ≤ (K : ℝ) * (m : ℝ) / (K : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul hrm_le_K hm_sub_le hm_sub_nn (by positivity)) hKpos.le
    _ = (m : ℝ) := by field_simp [hKpos.ne']

/-- Reduction of `fejerZMod K (t * s₂⁻¹ : ZMod s₁)` modulo `m = s₁ / gcd(t.val, s₁)` and
divisor-free bound over `s₂ ∈ Icc 1 (2 * s₁)` with `s₂.Coprime s₁`: at most `2 * s₁`. -/
theorem sum_fejerZMod_over_s2_le {K s₁ : ℕ} (hK : 1 ≤ K) (hs1 : 1 ≤ s₁) [NeZero s₁]
    {t : ZMod s₁} (ht : t ≠ 0) :
    (∑ s₂ ∈ (Finset.Icc 1 (2 * s₁)).filter (fun s₂ : ℕ => s₂.Coprime s₁),
      fejerZMod K (t * (s₂ : ZMod s₁)⁻¹)) ≤ 2 * (s₁ : ℝ) := by
  set k := Nat.gcd t.val s₁
  set m := s₁ / k
  have hk_dvd_t : k ∣ t.val := Nat.gcd_dvd_left t.val s₁
  have hk_dvd_s1 : k ∣ s₁ := Nat.gcd_dvd_right t.val s₁
  have hk1 : 1 ≤ k := Nat.gcd_pos_of_pos_right _ hs1
  have hkm : k * m = s₁ := Nat.mul_div_cancel' hk_dvd_s1
  have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hs1 hk_dvd_s1) hk1
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm_eq1 : m = 1 := by omega
    have hk_eq : k = s₁ := by rw [← hkm, hm_eq1, mul_one]
    have hs1_dvd : s₁ ∣ t.val := by rwa [hk_eq] at hk_dvd_t
    have ht_lt : t.val < s₁ := ZMod.val_lt t
    have ht_zero : t.val = 0 := Nat.eq_zero_of_dvd_of_lt hs1_dvd ht_lt
    exact ht ((ZMod.val_eq_zero t).mp ht_zero)
  let : NeZero m := ⟨by omega⟩
  set t₀ := t.val / k
  have hkt0 : k * t₀ = t.val := Nat.mul_div_cancel' hk_dvd_t
  have hcop_t0m : t₀.Coprime m := Nat.coprime_div_gcd_div_gcd hk1
  -- Pointwise equality `fejerZMod K (t * s₂⁻¹ : ZMod s₁) = fejerZMod K ((t₀ : ZMod m) * (s₂ : ZMod m)⁻¹)`
  have hfejer_eq : ∀ s₂ ∈ (Finset.Icc 1 (2 * s₁)).filter (fun s₂ : ℕ => s₂.Coprime s₁),
      fejerZMod K (t * (s₂ : ZMod s₁)⁻¹) =
      fejerZMod K ((t₀ : ZMod m) * (s₂ : ZMod m)⁻¹) := by
    intro s₂ hs₂
    have hs2c : s₂.Coprime s₁ := (Finset.mem_filter.mp hs₂).2
    have hs2m : s₂.Coprime m := hs2c.coprime_dvd_right ⟨k, by rw [mul_comm, hkm]⟩
    unfold fejerZMod
    refine congrArg (fun z : ℂ => (1 / (K : ℝ)) * ‖z‖ ^ 2) (Finset.sum_congr rfl fun j _ => ?_)
    set u₁ : ℕ := ((s₂ : ZMod s₁)⁻¹).val
    have hu1_mul : (s₂ : ZMod s₁) * (u₁ : ZMod s₁) = 1 := by
      simp only [u₁, ZMod.natCast_zmod_val]
      exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime s₂ s₁).mpr hs2c)
    have hu1_m : (s₂ : ZMod m) * (u₁ : ZMod m) = 1 := by
      have hdiv : s₁ ∣ (s₂ * u₁ - 1) ∨ (s₂ * u₁ : ℤ) ≡ 1 [ZMOD (s₁ : ℤ)] := Or.inr (by
        rw [← ZMod.intCast_eq_intCast_iff]; push_cast; exact hu1_mul)
      have hz : ((s₂ * u₁ : ℤ) - 1) ≡ 0 [ZMOD (s₁ : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; push_cast; rw [sub_eq_zero]; exact hu1_mul
      have hdvd_s1 : (s₁ : ℤ) ∣ ((s₂ * u₁ : ℤ) - 1) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ s₁).mp (by
        push_cast; rw [sub_eq_zero]; exact hu1_mul)
      have hdvd_m : (m : ℤ) ∣ ((s₂ * u₁ : ℤ) - 1) :=
        dvd_trans ⟨(k : ℤ), by exact_mod_cast (by rw [mul_comm]; exact hkm.symm)⟩ hdvd_s1
      have hm0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdvd_m
      push_cast at hm0; exact sub_eq_zero.mp hm0
    have hu1_inv_m : (u₁ : ZMod m) = (s₂ : ZMod m)⁻¹ := by
      have hmul := congrArg ((s₂ : ZMod m)⁻¹ * ·) hu1_m
      rw [← mul_assoc, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime s₂ m).mpr hs2m), one_mul, mul_one] at hmul
      exact hmul
    have hL : (j : ZMod s₁) * (t * (s₂ : ZMod s₁)⁻¹) =
        (((j * (k * t₀) * u₁ : ℕ) : ℤ) : ZMod s₁) := by
      have ht_eq : t = ((k * t₀ : ℕ) : ZMod s₁) := by rw [hkt0, ZMod.natCast_zmod_val]
      have hu_eq : (s₂ : ZMod s₁)⁻¹ = (u₁ : ZMod s₁) := by simp [u₁]
      rw [ht_eq, hu_eq]; push_cast; ring
    have hR : (j : ZMod m) * ((t₀ : ZMod m) * (s₂ : ZMod m)⁻¹) =
        (((j * t₀ * u₁ : ℕ) : ℤ) : ZMod m) := by
      rw [← hu1_inv_m]; push_cast; ring
    rw [hL, hR, stdAddChar_intCast_eq_e, stdAddChar_intCast_eq_e]
    unfold crossCuspExp
    congr 1; congr 1; congr 1
    have hkmR : (s₁ : ℝ) = (k : ℝ) * (m : ℝ) := by exact_mod_cast hkm.symm
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [hkmR]; push_cast
    calc (j : ℝ) * ((k : ℝ) * (t₀ : ℝ)) * (u₁ : ℝ) / ((k : ℝ) * (m : ℝ))
        = ((k : ℝ) / (k : ℝ)) * ((j : ℝ) * (t₀ : ℝ) * (u₁ : ℝ) / (m : ℝ)) := by ring
      _ = (j : ℝ) * (t₀ : ℝ) * (u₁ : ℝ) / (m : ℝ) := by rw [div_self hkR, one_mul]
  rw [Finset.sum_congr rfl hfejer_eq]
  -- Partition `s₂` by `y = (t₀ : ZMod m) * (s₂ : ZMod m)⁻¹ ∈ (ZMod m) \ {0}`; each fiber has size `≤ 2 * k`!
  have hmaps : ∀ s₂ ∈ (Finset.Icc 1 (2 * s₁)).filter (fun s₂ : ℕ => s₂.Coprime s₁),
      (t₀ : ZMod m) * (s₂ : ZMod m)⁻¹ ∈ (Finset.univ : Finset (ZMod m)).filter (· ≠ 0) := by
    intro s₂ hs₂
    have hs2c : s₂.Coprime s₁ := (Finset.mem_filter.mp hs₂).2
    have hs2m : s₂.Coprime m := hs2c.coprime_dvd_right ⟨k, by rw [mul_comm, hkm]⟩
    have hu : IsUnit ((t₀ : ZMod m) * (s₂ : ZMod m)⁻¹) :=
      ((ZMod.isUnit_iff_coprime t₀ m).mpr hcop_t0m).mul
        (isUnit_of_dvd_one ⟨(s₂ : ZMod m), (ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime s₂ m).mpr hs2m)).symm⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => ?_⟩
    rw [h0] at hu
    haveI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
    exact not_isUnit_zero hu
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hper_y : ∀ y ∈ (Finset.univ : Finset (ZMod m)).filter (· ≠ 0),
      (∑ s₂ ∈ ((Finset.Icc 1 (2 * s₁)).filter (fun s₂ : ℕ => s₂.Coprime s₁)).filter
          (fun s₂ : ℕ => (t₀ : ZMod m) * (s₂ : ZMod m)⁻¹ = y),
        fejerZMod K ((t₀ : ZMod m) * (s₂ : ZMod m)⁻¹)) ≤
      (2 * (k : ℝ)) * fejerZMod K y := by
    intro y hy
    have hconst : (∑ s₂ ∈ ((Finset.Icc 1 (2 * s₁)).filter (fun s₂ : ℕ => s₂.Coprime s₁)).filter
          (fun s₂ : ℕ => (t₀ : ZMod m) * (s₂ : ZMod m)⁻¹ = y),
        fejerZMod K ((t₀ : ZMod m) * (s₂ : ZMod m)⁻¹)) =
        ((((Finset.Icc 1 (2 * s₁)).filter (fun s₂ : ℕ => s₂.Coprime s₁)).filter
          (fun s₂ : ℕ => (t₀ : ZMod m) * (s₂ : ZMod m)⁻¹ = y)).card : ℝ) * fejerZMod K y := by
      calc _ = ∑ _s₂ ∈ ((Finset.Icc 1 (2 * s₁)).filter (fun s₂ : ℕ => s₂.Coprime s₁)).filter
              (fun s₂ : ℕ => (t₀ : ZMod m) * (s₂ : ZMod m)⁻¹ = y), fejerZMod K y :=
            Finset.sum_congr rfl fun s₂ hs₂ => by rw [(Finset.mem_filter.mp hs₂).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine mul_le_mul_of_nonneg_right ?_ (fejerZMod_nonneg K y)
    -- Fiber cardinality is `≤ 2 * k`: every `s₂` in the fiber has fixed `s₂ % m` and `1 ≤ s₂ ≤ 2 * k * m`!
    by_cases hne : (((Finset.Icc 1 (2 * s₁)).filter (fun s₂ : ℕ => s₂.Coprime s₁)).filter
        (fun s₂ : ℕ => (t₀ : ZMod m) * (s₂ : ZMod m)⁻¹ = y)).Nonempty
    · obtain ⟨s₀, hs₀⟩ := hne
      have hs0_eq : (t₀ : ZMod m) * (s₀ : ZMod m)⁻¹ = y := (Finset.mem_filter.mp hs₀).2
      have hsub : ((Finset.Icc 1 (2 * s₁)).filter (fun s₂ : ℕ => s₂.Coprime s₁)).filter
            (fun s₂ : ℕ => (t₀ : ZMod m) * (s₂ : ZMod m)⁻¹ = y) ⊆
          (Finset.range (2 * k)).image (fun q => q * m + s₀ % m) := by
        intro s₂ hs₂
        obtain ⟨hs2f, hy2⟩ := Finset.mem_filter.mp hs₂
        obtain ⟨hs2I, hs2c⟩ := Finset.mem_filter.mp hs2f
        have hs2m : s₂.Coprime m := hs2c.coprime_dvd_right ⟨k, by rw [mul_comm, hkm]⟩
        have hs0c : s₀.Coprime s₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hs₀).1).2
        have hs0m : s₀.Coprime m := hs0c.coprime_dvd_right ⟨k, by rw [mul_comm, hkm]⟩
        have hinv_eq : (s₂ : ZMod m)⁻¹ = (s₀ : ZMod m)⁻¹ := by
          have ht0U : IsUnit (t₀ : ZMod m) := (ZMod.isUnit_iff_coprime t₀ m).mpr hcop_t0m
          have h1 := congrArg ((t₀ : ZMod m)⁻¹ * ·) (hy2.trans hs0_eq.symm)
          rwa [← mul_assoc, ← mul_assoc, ZMod.inv_mul_of_unit _ ht0U, one_mul, one_mul] at h1
        have hs2_eq_s0 : (s₂ : ZMod m) = (s₀ : ZMod m) := by
          have h1 : (s₂ : ZMod m) * (s₂ : ZMod m)⁻¹ = 1 :=
            ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime s₂ m).mpr hs2m)
          have h2 : (s₀ : ZMod m) * (s₀ : ZMod m)⁻¹ = 1 :=
            ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime s₀ m).mpr hs0m)
          rw [hinv_eq] at h1
          have hmul := congrArg (· * (s₀ : ZMod m)) (h1.trans h2.symm)
          calc (s₂ : ZMod m) = (s₂ : ZMod m) * ((s₀ : ZMod m)⁻¹ * (s₀ : ZMod m)) := by
                rw [ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime s₀ m).mpr hs0m), mul_one]
            _ = (s₂ : ZMod m) * (s₀ : ZMod m)⁻¹ * (s₀ : ZMod m) := by ring
            _ = (s₀ : ZMod m) * (s₀ : ZMod m)⁻¹ * (s₀ : ZMod m) := hmul
            _ = (s₀ : ZMod m) := by rw [h2, one_mul]
        have hmod : s₂ % m = s₀ % m := (ZMod.natCast_eq_natCast_iff' s₂ s₀ m).mp hs2_eq_s0
        have hs2_pos : 1 ≤ s₂ := (Finset.mem_Icc.mp hs2I).1
        have hs2_le : s₂ ≤ 2 * k * m := by have := (Finset.mem_Icc.mp hs2I).2; nlinarith [hkm]
        have hmod_pos : 0 < s₀ % m := by
          by_contra h0
          have hm0 : s₀ % m = 0 := by omega
          have hdvd : m ∣ s₀ := Nat.dvd_of_mod_eq_zero hm0
          have hgcd : Nat.gcd s₀ m = m := Nat.gcd_eq_right hdvd
          rw [Nat.Coprime] at hs0m; omega
        have hq_lt : s₂ / m < 2 * k := by
          have hdm := Nat.div_add_mod s₂ m
          rw [hmod] at hdm; nlinarith
        refine Finset.mem_image.mpr ⟨s₂ / m, Finset.mem_range.mpr hq_lt, ?_⟩
        rw [← hmod, mul_comm]; exact Nat.div_add_mod s₂ m
      have hc : (((Finset.Icc 1 (2 * s₁)).filter (fun s₂ : ℕ => s₂.Coprime s₁)).filter
            (fun s₂ : ℕ => (t₀ : ZMod m) * (s₂ : ZMod m)⁻¹ = y)).card ≤ 2 * k :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
      exact_mod_cast hc
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  calc _ ≤ ∑ y ∈ (Finset.univ : Finset (ZMod m)).filter (· ≠ 0), (2 * (k : ℝ)) * fejerZMod K y :=
        Finset.sum_le_sum hper_y
    _ = (2 * (k : ℝ)) * ∑ y ∈ (Finset.univ : Finset (ZMod m)).filter (· ≠ 0), fejerZMod K y :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (k : ℝ)) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_fejerZMod_nonzero_le hK hm1) (by positivity)
    _ = 2 * (s₁ : ℝ) := by
        have hkmR : (k : ℝ) * (m : ℝ) = (s₁ : ℝ) := by exact_mod_cast hkm
        linarith only [hkmR]

/-! ### 3. Counting `(s₁, h)` solving `c₀ * s₁ = h` in `ZMod s₂` -/

/-- For `H_G < s₂`, the number of pairs `(s₁, h) ∈ Icc 1 (2 * s₂) × (Icc (-H_G) H_G \ {0})`
solving `c₀ * s₁ = h` in `ZMod s₂` is at most `4 * H_G` (uniformly in `c₀ : ZMod s₂`). -/
theorem card_sh_cong_le {s₂ H_G : ℕ} (hs2 : 1 ≤ s₂) (hHG : 1 ≤ H_G) (hHG_lt : H_G < s₂) [NeZero s₂]
    (c₀ : ZMod s₂) :
    (((Finset.Icc 1 (2 * s₂) ×ˢ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter
        (fun sh : ℕ × ℤ => c₀ * (sh.1 : ZMod s₂) = (sh.2 : ZMod s₂))).card : ℝ) ≤
      4 * (H_G : ℝ) := by
  by_cases hc0 : c₀ = 0
  · subst hc0
    have hemp : (Finset.Icc 1 (2 * s₂) ×ˢ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter
        (fun sh : ℕ × ℤ => (0 : ZMod s₂) * (sh.1 : ZMod s₂) = (sh.2 : ZMod s₂)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro sh hsh
      rw [zero_mul, eq_comm]
      intro h0
      have hdvd : (s₂ : ℤ) ∣ sh.2 := (ZMod.intCast_zmod_eq_zero_iff_dvd sh.2 s₂).mp h0
      have hdvdN : s₂ ∣ sh.2.natAbs := Int.natCast_dvd.mp hdvd
      have hh := Finset.mem_filter.mp (Finset.mem_product.mp hsh).2
      have hhI := Finset.mem_Icc.mp hh.1
      have hpos : 0 < sh.2.natAbs := Int.natAbs_pos.mpr hh.2
      have hle : s₂ ≤ sh.2.natAbs := Nat.le_of_dvd hpos hdvdN
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  · set k := Nat.gcd c₀.val s₂
    set m := s₂ / k
    have hk_dvd_c : k ∣ c₀.val := Nat.gcd_dvd_left c₀.val s₂
    have hk_dvd_s2 : k ∣ s₂ := Nat.gcd_dvd_right c₀.val s₂
    have hk1 : 1 ≤ k := Nat.gcd_pos_of_pos_right _ hs2
    have hkm : k * m = s₂ := Nat.mul_div_cancel' hk_dvd_s2
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hs2 hk_dvd_s2) hk1
    let : NeZero m := ⟨by omega⟩
    set c₁ := c₀.val / k
    have hkc1 : k * c₁ = c₀.val := Nat.mul_div_cancel' hk_dvd_c
    have hcop_c1m : c₁.Coprime m := Nat.coprime_div_gcd_div_gcd hk1
    -- Express card as `∑ h ∈ {h ≠ 0, |h| ≤ H_G, k ∣ h}, #{s₁ ∈ [1, 2 s₂] : c₀ * s₁ = h}`
    have hcard_eq : ((Finset.Icc 1 (2 * s₂) ×ˢ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter
          (fun sh : ℕ × ℤ => c₀ * (sh.1 : ZMod s₂) = (sh.2 : ZMod s₂))).card =
        ∑ h ∈ ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter (fun h : ℤ => (k : ℤ) ∣ h),
          ((Finset.Icc 1 (2 * s₂)).filter (fun s₁ : ℕ => c₀ * (s₁ : ZMod s₂) = (h : ZMod s₂))).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hkh : (k : ℤ) ∣ h
      · rw [ite_eq_left hkh, Finset.card_filter]
      · rw [ite_eq_right hkh]
        refine Finset.sum_eq_zero fun s₁ _ => ite_eq_right fun heq => hkh ?_
        have hdvd_s2 : (s₂ : ℤ) ∣ ((c₀.val : ℤ) * (s₁ : ℤ) - h) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [ZMod.natCast_zmod_val, heq, sub_self]
        have hk_s2 : (k : ℤ) ∣ (s₂ : ℤ) := by exact_mod_cast hk_dvd_s2
        have hk_c : (k : ℤ) ∣ (c₀.val : ℤ) * (s₁ : ℤ) := dvd_mul_of_dvd_left (by exact_mod_cast hk_dvd_c) _
        have hk_diff := dvd_trans hk_s2 hdvd_s2
        have : h = (c₀.val : ℤ) * (s₁ : ℤ) - ((c₀.val : ℤ) * (s₁ : ℤ) - h) := by ring
        rw [this]; exact dvd_sub hk_c hk_diff
    -- For each fixed `h` with `k ∣ h`, `s₁` is uniquely fixed mod `m`, so `≤ 2 * k` solutions in `[1, 2 k m]`!
    have hper_h : ∀ h ∈ ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter (fun h : ℤ => (k : ℤ) ∣ h),
        ((Finset.Icc 1 (2 * s₂)).filter (fun s₁ : ℕ => c₀ * (s₁ : ZMod s₂) = (h : ZMod s₂))).card ≤ 2 * k := by
      intro h hh
      obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hh).2
      set r₀ : ℕ := ((t : ZMod m) * (c₁ : ZMod m)⁻¹).val
      have hsub : (Finset.Icc 1 (2 * s₂)).filter (fun s₁ : ℕ => c₀ * (s₁ : ZMod s₂) = (h : ZMod s₂)) ⊆
          (Finset.range (2 * k)).image (fun q => q * m + (if r₀ = 0 then m else r₀)) := by
        intro s₁ hs₁
        obtain ⟨hs1I, heq⟩ := Finset.mem_filter.mp hs₁
        have hdvd_s2 : (s₂ : ℤ) ∣ ((c₀.val : ℤ) * (s₁ : ℤ) - h) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [ZMod.natCast_zmod_val, heq, sub_self]
        have hdvd_m : (m : ℤ) ∣ ((c₁ : ℤ) * (s₁ : ℤ) - t) := by
          obtain ⟨u, hu⟩ := hdvd_s2
          refine ⟨u, ?_⟩
          have hkZ : (k : ℤ) ≠ 0 := by omega
          have h1 : (k : ℤ) * ((c₁ : ℤ) * (s₁ : ℤ) - t) = (k : ℤ) * ((m : ℤ) * u) := by
            have hkcZ : (k : ℤ) * (c₁ : ℤ) = (c₀.val : ℤ) := by exact_mod_cast hkc1
            have hkmZ : (k : ℤ) * (m : ℤ) = (s₂ : ℤ) := by exact_mod_cast hkm
            calc (k : ℤ) * ((c₁ : ℤ) * (s₁ : ℤ) - t)
                = ((k : ℤ) * (c₁ : ℤ)) * (s₁ : ℤ) - (k : ℤ) * t := by ring
              _ = (c₀.val : ℤ) * (s₁ : ℤ) - h := by rw [hkcZ, ← ht]
              _ = (s₂ : ℤ) * u := hu
              _ = (k : ℤ) * ((m : ℤ) * u) := by rw [← hkmZ]; ring
          exact mul_left_cancel₀ hkZ h1
        have hs1_mod : (s₁ : ZMod m) = (r₀ : ZMod m) := by
          have hm0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdvd_m
          push_cast at hm0
          have hc1U : IsUnit (c₁ : ZMod m) := (ZMod.isUnit_iff_coprime c₁ m).mpr hcop_c1m
          have h1 := congrArg (· * (c₁ : ZMod m)⁻¹) (sub_eq_zero.mp hm0)
          have hL : (c₁ : ZMod m) * (s₁ : ZMod m) * (c₁ : ZMod m)⁻¹ = (s₁ : ZMod m) := by
            calc _ = (c₁ : ZMod m) * (c₁ : ZMod m)⁻¹ * (s₁ : ZMod m) := by ring
              _ = (s₁ : ZMod m) := by rw [ZMod.mul_inv_of_unit _ hc1U, one_mul]
          rw [hL] at h1
          dsimp only [r₀]; rwa [ZMod.natCast_zmod_val]
        have hs1_pos : 1 ≤ s₁ := (Finset.mem_Icc.mp hs1I).1
        have hs1_le : s₁ ≤ 2 * k * m := by have := (Finset.mem_Icc.mp hs1I).2; nlinarith [hkm]
        have hr0_lt : r₀ < m := ZMod.val_lt _
        have hmod : s₁ % m = r₀ := by
          have := (ZMod.natCast_eq_natCast_iff' s₁ r₀ m).mp hs1_mod
          rwa [Nat.mod_eq_of_lt hr0_lt] at this
        by_cases hr0 : r₀ = 0
        · rw [ite_eq_left hr0]
          have hdvd_s1 : m ∣ s₁ := Nat.dvd_of_mod_eq_zero (hmod.trans hr0)
          have hq_pos : 1 ≤ s₁ / m := Nat.div_pos (Nat.le_of_dvd hs1_pos hdvd_s1) hm1
          have hq_le : s₁ / m ≤ 2 * k := by
            have := Nat.mul_div_cancel' hdvd_s1; nlinarith
          refine Finset.mem_image.mpr ⟨s₁ / m - 1, Finset.mem_range.mpr (by omega), ?_⟩
          have h1 := Nat.mul_div_cancel' hdvd_s1
          have h2 : (s₁ / m - 1) * m + m = m * (s₁ / m) := by
            have : s₁ / m - 1 + 1 = s₁ / m := by omega
            calc (s₁ / m - 1) * m + m = (s₁ / m - 1 + 1) * m := by ring
              _ = (s₁ / m) * m := by rw [this]
              _ = m * (s₁ / m) := mul_comm _ _
          exact h2.trans h1
        · rw [ite_eq_right hr0]
          have hdm := Nat.div_add_mod s₁ m
          rw [hmod] at hdm
          have hr0_pos : 1 ≤ r₀ := by omega
          have hq_lt : s₁ / m < 2 * k := by nlinarith
          refine Finset.mem_image.mpr ⟨s₁ / m, Finset.mem_range.mpr hq_lt, ?_⟩
          rw [mul_comm]; exact hdm
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
    -- Number of `h ∈ [-H_G, H_G] \ {0}` with `k ∣ h` is `≤ 2 * (H_G / k)`!
    have hcard_h : (((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter
          (fun h : ℤ => (k : ℤ) ∣ h)).card ≤ 2 * (H_G / k) := by
      have hsub : ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter
            (fun h : ℤ => (k : ℤ) ∣ h) ⊆
          (Finset.Icc 1 (H_G / k)).image (fun t : ℕ => ((k * t : ℕ) : ℤ)) ∪
          (Finset.Icc 1 (H_G / k)).image (fun t : ℕ => -((k * t : ℕ) : ℤ)) := by
        intro h hh
        obtain ⟨hh1, hkh⟩ := Finset.mem_filter.mp hh
        obtain ⟨hhI, hh0⟩ := Finset.mem_filter.mp hh1
        have hhI' := Finset.mem_Icc.mp hhI
        have hdvdN : k ∣ h.natAbs := Int.natCast_dvd.mp hkh
        have hpos : 1 ≤ h.natAbs := Int.natAbs_pos.mpr hh0
        have hle : h.natAbs ≤ H_G := by omega
        set t := h.natAbs / k
        have hkt : k * t = h.natAbs := Nat.mul_div_cancel' hdvdN
        have ht1 : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd hpos hdvdN) hk1
        have ht_le : t ≤ H_G / k := Nat.div_le_div_right hle
        have htM : t ∈ Finset.Icc 1 (H_G / k) := Finset.mem_Icc.mpr ⟨ht1, ht_le⟩
        by_cases hsgn : 0 ≤ h
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, htM, ?_⟩)
          rw [hkt]; omega
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, htM, ?_⟩)
          rw [hkt]; omega
      calc _ ≤ ((Finset.Icc 1 (H_G / k)).image (fun t : ℕ => ((k * t : ℕ) : ℤ)) ∪
              (Finset.Icc 1 (H_G / k)).image (fun t : ℕ => -((k * t : ℕ) : ℤ))).card :=
            Finset.card_le_card hsub
        _ ≤ ((Finset.Icc 1 (H_G / k)).image (fun t : ℕ => ((k * t : ℕ) : ℤ))).card +
            ((Finset.Icc 1 (H_G / k)).image (fun t : ℕ => -((k * t : ℕ) : ℤ))).card :=
            Finset.card_union_le _ _
        _ ≤ (Finset.Icc 1 (H_G / k)).card + (Finset.Icc 1 (H_G / k)).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * (H_G / k) := by rw [Nat.card_Icc, Nat.add_sub_cancel]; ring
    have htotN : ((Finset.Icc 1 (2 * s₂) ×ˢ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter
          (fun sh : ℕ × ℤ => c₀ * (sh.1 : ZMod s₂) = (sh.2 : ZMod s₂))).card ≤ 4 * H_G := by
      rw [hcard_eq]
      calc _ ≤ ∑ _h ∈ ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter (fun h : ℤ => (k : ℤ) ∣ h),
              (2 * k) := Finset.sum_le_sum hper_h
        _ = (((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter (fun h : ℤ => (k : ℤ) ∣ h)).card * (2 * k) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * (H_G / k)) * (2 * k) := Nat.mul_le_mul_right _ hcard_h
        _ = 4 * (k * (H_G / k)) := by ring
        _ ≤ 4 * H_G := Nat.mul_le_mul_left 4 (Nat.mul_div_le H_G k)
    exact_mod_cast htotN

/-! ### 4. 1D Poisson summation in `n₂ mod (dg * s₂)` with 2-way CRT -/

/-- Exact 1D Poisson summation for the smoothed `n₂`-sum modulo `dg * s₂` (`dg.Coprime s₂`):
factors into a `dg` additive phase times `kloostermanSum s₂ (ℓ * dg⁻¹) B`. -/
theorem type2_poisson_n2_eq {dg s₂ N_cap : ℕ} {N : ℝ}
    (hdg : 1 ≤ dg) (hs2 : 1 ≤ s₂) (hcop : dg.Coprime s₂)
    (hN : 0 < N) (hNcap : ⌈3 * N⌉₊ ≤ N_cap)
    [NeZero dg] [NeZero s₂]
    (x0 : ZMod dg) (B : ZMod s₂) :
    Summable (fun ℓ : ℤ =>
      𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((dg * s₂ : ℕ) : ℝ)) *
        ZMod.stdAddChar ((x0 * (ℓ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod dg)) *
        kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime dg hcop)⁻¹ : ZMod s₂)) B) ∧
    (∑ n₂ ∈ Finset.Icc 1 N_cap,
      if h : n₂.Coprime s₂ ∧ (n₂ : ZMod dg) = x0 then
        ((dispPhi ((n₂ : ℝ) / N) : ℝ) : ℂ) *
          ZMod.stdAddChar (B * (↑(ZMod.unitOfCoprime n₂ h.1)⁻¹ : ZMod s₂))
      else 0) =
    (((N / ((dg * s₂ : ℕ) : ℝ) : ℝ) : ℂ)) *
      ∑' ℓ : ℤ,
        𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((dg * s₂ : ℕ) : ℝ)) *
          ZMod.stdAddChar ((x0 * (ℓ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod dg)) *
          kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime dg hcop)⁻¹ : ZMod s₂)) B := by
  obtain ⟨C2, hC2, hdec2⟩ := schwartz_fourier_decay dispPhiS 2
  set W := dg * s₂
  have hW1 : 1 ≤ W := Nat.mul_pos hdg hs2
  -- Partition `n₂` by its unit residue `b : (ZMod s₂)ˣ` using `Nat.chineseRemainder hcop`!
  let crb : (ZMod s₂)ˣ → ℕ := fun b =>
    (Nat.chineseRemainder hcop x0.val ((b : ZMod s₂).val)).val
  have hcrb_dg : ∀ b : (ZMod s₂)ˣ, (crb b : ZMod dg) = x0 := fun b => by
    have hm := (Nat.chineseRemainder hcop x0.val ((b : ZMod s₂).val)).property.1
    rw [(ZMod.natCast_eq_natCast_iff _ _ dg).mpr hm, ZMod.natCast_zmod_val]
  have hcrb_s2 : ∀ b : (ZMod s₂)ˣ, (crb b : ZMod s₂) = (b : ZMod s₂) := fun b => by
    have hm := (Nat.chineseRemainder hcop x0.val ((b : ZMod s₂).val)).property.2
    rw [(ZMod.natCast_eq_natCast_iff _ _ s₂).mpr hm, ZMod.natCast_zmod_val]
  have hfib : (∑ n₂ ∈ Finset.Icc 1 N_cap,
        if h : n₂.Coprime s₂ ∧ (n₂ : ZMod dg) = x0 then
          ((dispPhi ((n₂ : ℝ) / N) : ℝ) : ℂ) *
            ZMod.stdAddChar (B * (↑(ZMod.unitOfCoprime n₂ h.1)⁻¹ : ZMod s₂))
        else 0) =
      ∑ b : (ZMod s₂)ˣ,
        ZMod.stdAddChar (B * (↑b⁻¹ : ZMod s₂)) *
          ∑ n₂ ∈ (Finset.Icc 1 N_cap).filter (fun n₂ : ℕ =>
              (n₂ : ℤ) ≡ (crb b : ℤ) [ZMOD (W : ℤ)]),
            dispPhiS ((n₂ : ℝ) / N) := by
    have h1 : (∑ n₂ ∈ Finset.Icc 1 N_cap,
          if h : n₂.Coprime s₂ ∧ (n₂ : ZMod dg) = x0 then
            ((dispPhi ((n₂ : ℝ) / N) : ℝ) : ℂ) *
              ZMod.stdAddChar (B * (↑(ZMod.unitOfCoprime n₂ h.1)⁻¹ : ZMod s₂))
          else 0) =
        ∑ n₂ ∈ (Finset.Icc 1 N_cap).filter (fun n₂ : ℕ => n₂.Coprime s₂ ∧ (n₂ : ZMod dg) = x0),
          ZMod.stdAddChar (B * (n₂ : ZMod s₂)⁻¹) * dispPhiS ((n₂ : ℝ) / N) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      by_cases h : n₂.Coprime s₂ ∧ (n₂ : ZMod dg) = x0
      · have hu : (↑(ZMod.unitOfCoprime n₂ h.1)⁻¹ : ZMod s₂) = (n₂ : ZMod s₂)⁻¹ := by
          have hmul : (n₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime n₂ h.1)⁻¹ : ZMod s₂) = 1 := by
            have := Units.mul_inv (ZMod.unitOfCoprime n₂ h.1)
            simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val this
          have hu2 : IsUnit (n₂ : ZMod s₂) := (ZMod.isUnit_iff_coprime n₂ s₂).mpr h.1
          have hmul2 := congrArg ((n₂ : ZMod s₂)⁻¹ * ·) hmul
          rwa [← mul_assoc, ZMod.inv_mul_of_unit _ hu2, one_mul, mul_one] at hmul2
        rw [dite_eq_left h, ite_eq_left h, dispPhiS_apply, mul_comm, hu]
      · rw [dite_eq_right h, ite_eq_right h]
    rw [h1]
    have hmaps : ∀ n₂ ∈ (Finset.Icc 1 N_cap).filter (fun n₂ : ℕ => n₂.Coprime s₂ ∧ (n₂ : ZMod dg) = x0),
        (if hc : n₂.Coprime s₂ then ZMod.unitOfCoprime n₂ hc else 1) ∈ (Finset.univ : Finset (ZMod s₂)ˣ) :=
      fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hset : ((Finset.Icc 1 N_cap).filter (fun n₂ : ℕ => n₂.Coprime s₂ ∧ (n₂ : ZMod dg) = x0)).filter
          (fun n₂ => (if hc : n₂.Coprime s₂ then ZMod.unitOfCoprime n₂ hc else 1) = b) =
        (Finset.Icc 1 N_cap).filter (fun n₂ : ℕ => (n₂ : ℤ) ≡ (crb b : ℤ) [ZMOD (W : ℤ)]) := by
      ext n₂
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hnI, hnc, hdg_eq⟩, hbeq⟩
        refine ⟨hnI, ?_⟩
        rw [dite_eq_left hnc] at hbeq
        have hs2_eq : (n₂ : ZMod s₂) = (b : ZMod s₂) := by
          rw [← hbeq, ZMod.coe_unitOfCoprime]
        have hmod1 : n₂ ≡ crb b [MOD dg] :=
          (ZMod.natCast_eq_natCast_iff n₂ (crb b) dg).mp (hdg_eq.trans (hcrb_dg b).symm)
        have hmod2 : n₂ ≡ crb b [MOD s₂] :=
          (ZMod.natCast_eq_natCast_iff n₂ (crb b) s₂).mp (hs2_eq.trans (hcrb_s2 b).symm)
        exact Int.natCast_modEq_iff.mpr ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod1, hmod2⟩)
      · rintro ⟨hnI, hmodW⟩
        have hmodN : n₂ ≡ crb b [MOD dg * s₂] := Int.natCast_modEq_iff.mp hmodW
        obtain ⟨hmod1, hmod2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hmodN
        have hdg_eq : (n₂ : ZMod dg) = x0 :=
          ((ZMod.natCast_eq_natCast_iff n₂ (crb b) dg).mpr hmod1).trans (hcrb_dg b)
        have hs2_eq : (n₂ : ZMod s₂) = (b : ZMod s₂) :=
          ((ZMod.natCast_eq_natCast_iff n₂ (crb b) s₂).mpr hmod2).trans (hcrb_s2 b)
        have hnc : n₂.Coprime s₂ := (ZMod.isUnit_iff_coprime n₂ s₂).mp (hs2_eq ▸ b.isUnit)
        refine ⟨⟨hnI, hnc, hdg_eq⟩, ?_⟩
        rw [dite_eq_left hnc]; ext; simp [ZMod.coe_unitOfCoprime, hs2_eq]
    rw [hset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ hn₂ => ?_
    have hmodW := (Finset.mem_filter.mp hn₂).2
    have hmodN : n₂ ≡ crb b [MOD dg * s₂] := Int.natCast_modEq_iff.mp hmodW
    obtain ⟨_, hmod2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hmodN
    have hs2_eq : (n₂ : ZMod s₂) = (b : ZMod s₂) :=
      ((ZMod.natCast_eq_natCast_iff n₂ (crb b) s₂).mpr hmod2).trans (hcrb_s2 b)
    have hinv_eq : (n₂ : ZMod s₂)⁻¹ = (↑b⁻¹ : ZMod s₂) := by
      rw [hs2_eq]
      have hmul : (b : ZMod s₂) * (↑b⁻¹ : ZMod s₂) = 1 := by
        simpa using congrArg Units.val (Units.mul_inv b)
      have hmul2 := congrArg ((b : ZMod s₂)⁻¹ * ·) hmul
      rw [← mul_assoc, ZMod.inv_mul_of_unit _ b.isUnit, one_mul, mul_one] at hmul2
      exact hmul2.symm
    rw [hinv_eq]
  -- Apply `poisson_Icc_modEq` to each `b : (ZMod s₂)ˣ`
  have hsuppS : ∀ x : ℝ, x ∉ Set.Icc (1 / 2 : ℝ) (5 / 2) → dispPhiS x = 0 := fun x hx => by
    rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hx, Complex.ofReal_zero]
  have hpois_b : ∀ b : (ZMod s₂)ˣ,
      (∑ n₂ ∈ (Finset.Icc 1 N_cap).filter (fun n₂ : ℕ =>
          (n₂ : ℤ) ≡ (crb b : ℤ) [ZMOD (W : ℤ)]),
        dispPhiS ((n₂ : ℝ) / N)) =
      (((N / (W : ℝ)) : ℝ) : ℂ) *
        ∑' ℓ : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / (W : ℝ)) *
          (ZMod.stdAddChar ((x0 * (ℓ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod dg)) *
           ZMod.stdAddChar (((b : ZMod s₂) * (ℓ : ZMod s₂)) * (↑(ZMod.unitOfCoprime dg hcop)⁻¹ : ZMod s₂))) := by
    intro b
    rw [poisson_Icc_modEq dispPhiS hsuppS hN hW1 hNcap (crb b : ℤ)]
    refine congrArg (fun z : ℂ => (((N / (W : ℝ)) : ℝ) : ℂ) * z) (tsum_congr fun ℓ => ?_)
    refine congrArg (fun z : ℂ => 𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / (W : ℝ)) * z) ?_
    have hWcast : (W : ℝ) = (dg : ℝ) * (s₂ : ℝ) := by dsimp only [W]; push_cast; ring
    rw [hWcast, ← crossCuspExp_reciprocity hcop ((crb b : ℤ) * ℓ)]
    rw [mul_comm (ZMod.stdAddChar _) (ZMod.stdAddChar _)]
    congr 1
    · congr 1; push_cast; rw [hcrb_dg b]
    · congr 1; push_cast; rw [hcrb_s2 b]
  have hsumm_b : ∀ b : (ZMod s₂)ˣ,
      Summable (fun ℓ : ℤ =>
        ZMod.stdAddChar (B * (↑b⁻¹ : ZMod s₂)) *
          (𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / (W : ℝ)) *
            (ZMod.stdAddChar ((x0 * (ℓ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod dg)) *
             ZMod.stdAddChar (((b : ZMod s₂) * (ℓ : ZMod s₂)) * (↑(ZMod.unitOfCoprime dg hcop)⁻¹ : ZMod s₂))))) := by
    intro b
    obtain ⟨hs_int, _⟩ := tsum_int_nonzero_inv_sq_le (div_pos hN (Nat.cast_pos.mpr hW1))
    have hs0 : Summable (fun ℓ : ℤ => if ℓ = 0 then C2 else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun ℓ hℓ => ite_eq_right (by simpa using hℓ))
    refine Summable.of_norm_bounded ((hs_int.mul_left C2).add hs0) fun ℓ => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_stdAddChar, norm_stdAddChar, norm_stdAddChar,
      one_mul, mul_one, mul_one]
    have hF := hdec2 ((ℓ : ℝ) * N / (W : ℝ))
    have habs : |(ℓ : ℝ) * N / (W : ℝ)| = (N / (W : ℝ)) * |(ℓ : ℝ)| := by
      rw [abs_div, abs_mul, abs_of_pos hN, abs_of_pos (Nat.cast_pos.mpr hW1 : (0 : ℝ) < (W : ℝ))]; ring
    rw [habs] at hF
    by_cases hℓ : ℓ = 0
    · subst hℓ
      simp only [ite_eq_right (not_not.mpr rfl), mul_zero, zero_add] at hF ⊢
      have : (if (0 : ℤ) = 0 then C2 else 0) = C2 := by simp
      simpa using hF
    · rw [ite_eq_left hℓ, ite_eq_right hℓ, add_zero]
      calc ‖𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / (W : ℝ))‖
          ≤ C2 / (1 + N / (W : ℝ) * |(ℓ : ℝ)|) ^ 2 := hF
        _ = C2 * (1 / (1 + N / (W : ℝ) * |(ℓ : ℝ)|) ^ 2) := by ring
  have hcomb : ∀ ℓ : ℤ,
      (∑ b : (ZMod s₂)ˣ,
        ZMod.stdAddChar (B * (↑b⁻¹ : ZMod s₂)) *
          (𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / (W : ℝ)) *
            (ZMod.stdAddChar ((x0 * (ℓ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod dg)) *
             ZMod.stdAddChar (((b : ZMod s₂) * (ℓ : ZMod s₂)) * (↑(ZMod.unitOfCoprime dg hcop)⁻¹ : ZMod s₂))))) =
      𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / (W : ℝ)) *
        ZMod.stdAddChar ((x0 * (ℓ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod dg)) *
        kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime dg hcop)⁻¹ : ZMod s₂)) B := fun ℓ => by
    unfold kloostermanSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hadd : ZMod.stdAddChar (B * (↑b⁻¹ : ZMod s₂)) *
        ZMod.stdAddChar (((b : ZMod s₂) * (ℓ : ZMod s₂)) * (↑(ZMod.unitOfCoprime dg hcop)⁻¹ : ZMod s₂)) =
        ZMod.stdAddChar ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime dg hcop)⁻¹ : ZMod s₂) * (b : ZMod s₂) +
          B * (↑b⁻¹ : ZMod s₂)) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    calc _ = (𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / (W : ℝ)) *
              ZMod.stdAddChar ((x0 * (ℓ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod dg))) *
            (ZMod.stdAddChar (B * (↑b⁻¹ : ZMod s₂)) *
              ZMod.stdAddChar (((b : ZMod s₂) * (ℓ : ZMod s₂)) * (↑(ZMod.unitOfCoprime dg hcop)⁻¹ : ZMod s₂))) := by ring
      _ = _ := by rw [hadd]
  have hsumm_tot : Summable (fun ℓ : ℤ =>
      𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / (W : ℝ)) *
        ZMod.stdAddChar ((x0 * (ℓ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod dg)) *
        kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime dg hcop)⁻¹ : ZMod s₂)) B) := by
    have h1 := summable_sum (s := (Finset.univ : Finset (ZMod s₂)ˣ)) (fun b _ => hsumm_b b)
    exact h1.congr hcomb
  refine ⟨hsumm_tot, ?_⟩
  rw [hfib]
  calc ∑ b : (ZMod s₂)ˣ, ZMod.stdAddChar (B * (↑b⁻¹ : ZMod s₂)) *
          ∑ n₂ ∈ (Finset.Icc 1 N_cap).filter (fun n₂ : ℕ => (n₂ : ℤ) ≡ (crb b : ℤ) [ZMOD (W : ℤ)]),
            dispPhiS ((n₂ : ℝ) / N)
      = ∑ b : (ZMod s₂)ˣ, (((N / (W : ℝ)) : ℝ) : ℂ) *
          ∑' ℓ : ℤ, ZMod.stdAddChar (B * (↑b⁻¹ : ZMod s₂)) *
            (𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / (W : ℝ)) *
              (ZMod.stdAddChar ((x0 * (ℓ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod dg)) *
               ZMod.stdAddChar (((b : ZMod s₂) * (ℓ : ZMod s₂)) * (↑(ZMod.unitOfCoprime dg hcop)⁻¹ : ZMod s₂)))) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hpois_b b, mul_left_comm, ← tsum_mul_left]
    _ = (((N / (W : ℝ)) : ℝ) : ℂ) *
          ∑' ℓ : ℤ, ∑ b : (ZMod s₂)ˣ, ZMod.stdAddChar (B * (↑b⁻¹ : ZMod s₂)) *
            (𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / (W : ℝ)) *
              (ZMod.stdAddChar ((x0 * (ℓ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod dg)) *
               ZMod.stdAddChar (((b : ZMod s₂) * (ℓ : ZMod s₂)) * (↑(ZMod.unitOfCoprime dg hcop)⁻¹ : ZMod s₂)))) := by
        rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun b _ => hsumm_b b)]
    _ = _ := congrArg (fun z : ℂ => (((N / (W : ℝ)) : ℝ) : ℂ) * z) (tsum_congr hcomb)

/-- General-order (`K_dec ≥ 2`) truncation bound for the `|ℓ| > L_G` tail of `type2_poisson_n2_eq`. -/
theorem type2_poisson_n2_tail_bound {K_dec : ℕ} (hK : 2 ≤ K_dec)
    {C_tr : ℝ} (hC_tr : 0 < C_tr)
    (hdec : ∀ ξ : ℝ, ‖𝓕 (dispPhiS : ℝ → ℂ) ξ‖ ≤ C_tr / (1 + |ξ|) ^ K_dec)
    {dg s₂ L_G : ℕ} {N T_trunc : ℝ}
    (hdg : 1 ≤ dg) (hs2 : 1 ≤ s₂) (hcop : dg.Coprime s₂) (hLG : 1 ≤ L_G)
    (hN : 0 < N) (hT : 1 ≤ T_trunc)
    (hLG_ge : ((dg * s₂ : ℕ) : ℝ) / N * T_trunc ≤ (L_G : ℝ))
    [NeZero dg] [NeZero s₂]
    (x0 : ZMod dg) (B : ZMod s₂) :
    ‖(((N / ((dg * s₂ : ℕ) : ℝ) : ℝ) : ℂ)) *
      ((∑' ℓ : ℤ,
          𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((dg * s₂ : ℕ) : ℝ)) *
            ZMod.stdAddChar ((x0 * (ℓ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod dg)) *
            kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime dg hcop)⁻¹ : ZMod s₂)) B) -
        (𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum s₂ 0 B +
          ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
            𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((dg * s₂ : ℕ) : ℝ)) *
              ZMod.stdAddChar ((x0 * (ℓ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod dg)) *
              kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime dg hcop)⁻¹ : ZMod s₂)) B))‖ ≤
      2 * C_tr * (s₂ : ℝ) * T_trunc⁻¹ ^ (K_dec - 1) := by
  set W := dg * s₂
  have hW1 : 1 ≤ W := Nat.mul_pos hdg hs2
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  have hα : 0 < N / (W : ℝ) := div_pos hN hWpos
  set f : ℤ → ℂ := fun ℓ =>
    𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / (W : ℝ)) *
      ZMod.stdAddChar ((x0 * (ℓ : ZMod dg)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod dg)) *
      kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime dg hcop)⁻¹ : ZMod s₂)) B
  have hsumm : Summable f := (type2_poisson_n2_eq hdg hs2 hcop hN le_rfl x0 B).1
  have hf0 : f 0 = 𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum s₂ 0 B := by
    simp [f]
  have hsplit_fin : (∑' ℓ : ℤ, f ℓ) - (f 0 + ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0), f ℓ) =
      ∑' ℓ : ℤ, if L_G < ℓ.natAbs then f ℓ else 0 := by
    have hIcc_eq : f 0 + ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0), f ℓ =
        ∑ ℓ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), f ℓ := by
      have herase : (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0) =
          (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).erase 0 := by
        ext ℓ; simp [Finset.mem_filter, Finset.mem_erase, and_comm]
      rw [herase]
      exact Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [hIcc_eq]
    have hsum_fin : (∑ ℓ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), f ℓ) =
        ∑' ℓ : ℤ, if L_G < ℓ.natAbs then 0 else f ℓ := by
      rw [tsum_eq_sum (s := Finset.Icc (-(L_G : ℤ)) (L_G : ℤ))]
      · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        have hI := Finset.mem_Icc.mp hℓ
        exact (ite_eq_right (by omega : ¬ L_G < ℓ.natAbs)).symm
      · intro ℓ hℓ
        have hgt : L_G < ℓ.natAbs := by
          rw [Finset.mem_Icc] at hℓ; omega
        exact ite_eq_left hgt
    have hs_head : Summable (fun ℓ : ℤ => if L_G < ℓ.natAbs then 0 else f ℓ) :=
      summable_of_ne_finset_zero (s := Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)) fun ℓ hℓ =>
        ite_eq_left (by rw [Finset.mem_Icc] at hℓ; omega)
    rw [hsum_fin, ← hsumm.tsum_sub hs_head]
    exact tsum_congr fun ℓ => by split_ifs <;> simp
  rw [← hf0, hsplit_fin, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]
  obtain ⟨hs_tail_R, htail_le⟩ := tsum_tail_inv_one_add_pow_le hK hLG hα
  have hK_triv : ∀ ℓ : ℤ, ‖kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime dg hcop)⁻¹ : ZMod s₂)) B‖ ≤ (s₂ : ℝ) := fun ℓ => by
    unfold kloostermanSum
    calc ‖∑ x : (ZMod s₂)ˣ, _‖ ≤ ∑ x : (ZMod s₂)ˣ, ‖ZMod.stdAddChar _‖ := norm_sum_le _ _
      _ = ((Finset.univ : Finset (ZMod s₂)ˣ).card : ℝ) := by simp [norm_stdAddChar]
      _ = (Nat.totient s₂ : ℝ) := by rw [Finset.card_univ, ZMod.card_units_eq_totient]
      _ ≤ (s₂ : ℝ) := by exact_mod_cast Nat.totient_le s₂
  have hnorm_le : ‖∑' ℓ : ℤ, if L_G < ℓ.natAbs then f ℓ else 0‖ ≤
      ∑' ℓ : ℤ, (C_tr * (s₂ : ℝ)) * (if L_G < ℓ.natAbs then 1 / (1 + (N / (W : ℝ)) * |(ℓ : ℝ)|) ^ K_dec else 0) := by
    refine (norm_tsum_le_tsum_norm (hsumm.norm.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun ℓ => by split_ifs <;> simp [norm_nonneg]))).trans ?_
    refine Summable.tsum_le_tsum (fun ℓ => ?_)
      (hsumm.norm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by split_ifs <;> simp [norm_nonneg]))
      (hs_tail_R.mul_left (C_tr * (s₂ : ℝ)))
    by_cases hgt : L_G < ℓ.natAbs
    · rw [ite_eq_left hgt, ite_eq_left hgt]
      dsimp only [f]
      rw [norm_mul, norm_mul, norm_stdAddChar, mul_one]
      have hF := hdec ((ℓ : ℝ) * N / (W : ℝ))
      have habs : |(ℓ : ℝ) * N / (W : ℝ)| = (N / (W : ℝ)) * |(ℓ : ℝ)| := by
        rw [abs_div, abs_mul, abs_of_pos hN, abs_of_pos hWpos]; ring
      rw [habs] at hF
      calc ‖𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / (W : ℝ))‖ * ‖kloostermanSum _ _ _‖
          ≤ (C_tr / (1 + N / (W : ℝ) * |(ℓ : ℝ)|) ^ K_dec) * (s₂ : ℝ) :=
            mul_le_mul hF (hK_triv ℓ) (norm_nonneg _) (by positivity)
        _ = (C_tr * (s₂ : ℝ)) * (1 / (1 + N / (W : ℝ) * |(ℓ : ℝ)|) ^ K_dec) := by ring
    · rw [ite_eq_right hgt, ite_eq_right hgt, norm_zero, mul_zero]
  have hαLG : T_trunc ≤ (N / (W : ℝ)) * (L_G : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hLG_ge hα.le
    calc T_trunc = (N / (W : ℝ)) * ((W : ℝ) / N * T_trunc) := by field_simp [hN.ne', hWpos.ne']
      _ ≤ (N / (W : ℝ)) * (L_G : ℝ) := h1
  have hpow_le : ((N / (W : ℝ)) * (L_G : ℝ))⁻¹ ^ (K_dec - 1) ≤ T_trunc⁻¹ ^ (K_dec - 1) :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) hαLG) _
  calc (N / (W : ℝ)) * ‖∑' ℓ : ℤ, if L_G < ℓ.natAbs then f ℓ else 0‖
      ≤ (N / (W : ℝ)) * ((C_tr * (s₂ : ℝ)) * (2 / ((N / (W : ℝ)) * ((N / (W : ℝ)) * (L_G : ℝ)) ^ (K_dec - 1)))) := by
        refine mul_le_mul_of_nonneg_left (hnorm_le.trans ?_) hα.le
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left htail_le (by positivity)
    _ = 2 * C_tr * (s₂ : ℝ) * ((N / (W : ℝ)) * (L_G : ℝ))⁻¹ ^ (K_dec - 1) := by
        rw [inv_pow]; field_simp [hα.ne', (show (0 : ℝ) < (N / (W : ℝ)) * (L_G : ℝ) by positivity).ne']
    _ ≤ 2 * C_tr * (s₂ : ℝ) * T_trunc⁻¹ ^ (K_dec - 1) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-! ### 5. Stage-2 oscillatory block definition and `ℓ = 0` closure -/

/-- Stage-2 truncated (`1 ≤ |ℓ| ≤ L_G`) oscillatory block passed to Stage 3. -/
def type2S2OscBlock (D_set N_set : Finset ℕ) (R_set : ℕ → Finset ℕ)
    (β : ℕ → ℂ) (a : ℕ → ℕ → ℤ) (c : ℕ → ℕ → ℂ)
    (M N : ℝ) (G H_G L_G : ℕ) : ℂ :=
  ∑ d ∈ D_set,
    ∑ g ∈ Finset.Ico G (2 * G),
      ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
        ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => g ∣ r₁'),
          let s₁ := r₁ / g
          let s₁' := r₁' / g
          c d r₁ * starRingEnd ℂ (c d r₁') * (((1 / ((s₁ : ℝ) * (s₁' : ℝ)) : ℝ) : ℂ)) *
            ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))),
                β n₁ * starRingEnd ℂ (β n₁') *
                  ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g),
                    let s₂ := r₂ / g
                    (((N / ((d * g * s₂ : ℕ) : ℝ) : ℝ) : ℂ)) *
                      ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                        ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                            starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))) *
                            (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                              starRingEnd ℂ (type2PhaseDG d g s₁' s₂ n₁' (a d r₁') h')) *
                            (type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                              starRingEnd ℂ (type2PhaseS1 d g s₁' s₂ n₁' (a d r₁') h')) *
                            if hcop : 1 ≤ d * g ∧ 1 ≤ s₂ ∧ (d * g).Coprime s₂ ∧
                                s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ (a d r₁).natAbs.Coprime (d * g) then
                              let : NeZero (d * g) := ⟨by omega⟩
                              let : NeZero s₂ := ⟨by omega⟩
                              let x0 : ZMod (d * g) :=
                                (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹
                              let B : ZMod s₂ :=
                                ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.1)⁻¹ : ZMod s₂) -
                                 (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.1)⁻¹ : ZMod s₂)) *
                                (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)
                              ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                                𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((d * g * s₂ : ℕ) : ℝ)) *
                                  ZMod.stdAddChar ((x0 * (ℓ : ZMod (d * g))) *
                                    (↑(ZMod.unitOfCoprime s₂ hcop.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                                  kloostermanSum s₂
                                    ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)) B
                            else 0

/-- Stage-2 `ℓ = 0` sum `W₂(ℓ = 0)` extracted after 1D Poisson in `n₂`. -/
def type2S2L0Sum (D_set N_set : Finset ℕ) (R_set : ℕ → Finset ℕ)
    (β : ℕ → ℂ) (a : ℕ → ℕ → ℤ) (c : ℕ → ℕ → ℂ)
    (M N : ℝ) (G H_G : ℕ) : ℂ :=
  ∑ d ∈ D_set,
    ∑ g ∈ Finset.Ico G (2 * G),
      ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => g ∣ r₂),
        let s₂ := r₂ / g
        (((N / ((d * g * s₂ : ℕ) : ℝ) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
          ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
            ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => Nat.gcd r₁' r₂ = g),
              let s₁ := r₁ / g
              let s₁' := r₁' / g
              c d r₁ * starRingEnd ℂ (c d r₁') * (((1 / ((s₁ : ℝ) * (s₁' : ℝ)) : ℝ) : ℂ)) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))),
                    β n₁ * starRingEnd ℂ (β n₁') *
                      ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                        ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                            starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))) *
                            (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                              starRingEnd ℂ (type2PhaseDG d g s₁' s₂ n₁' (a d r₁') h')) *
                            (type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                              starRingEnd ℂ (type2PhaseS1 d g s₁' s₂ n₁' (a d r₁') h')) *
                            if hcop : 1 ≤ d * g ∧ 1 ≤ s₂ ∧ (d * g).Coprime s₂ ∧
                                s₁.Coprime s₂ ∧ s₁'.Coprime s₂ then
                              let : NeZero s₂ := ⟨by omega⟩
                              let B : ZMod s₂ :=
                                ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.1)⁻¹ : ZMod s₂) -
                                 (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2)⁻¹ : ZMod s₂)) *
                                (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)
                              kloostermanSum s₂ 0 B
                            else 0

end
end MaynardPascadi.Part1Type2S2
