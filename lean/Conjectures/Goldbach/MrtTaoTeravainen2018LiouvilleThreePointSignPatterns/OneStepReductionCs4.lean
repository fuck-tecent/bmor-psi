import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionLattice

/-!
# Fourier Peeling and Four-Step Cauchy-Schwarz Box Reduction
-/

namespace MrtTt2018

open Finset

noncomputable section
/-- Optional complex conjugation indexed by a Bool parity flag. -/
def conjIf (b : Bool) (z : ℂ) : ℂ := if b then starRingEnd ℂ z else z

lemma norm_conjIf (b : Bool) (z : ℂ) : ‖conjIf b z‖ = ‖z‖ := by
  cases b <;> simp [conjIf]

lemma conjIf_mul (b : Bool) (z w : ℂ) : conjIf b (z * w) = conjIf b z * conjIf b w := by
  cases b <;> simp [conjIf]

lemma conjIf_eR (b : Bool) (t : ℝ) : conjIf b (eR t) = eR ((if b then -1 else 1) * t) := by
  cases b
  · simp [conjIf]
  · simp [conjIf, star_eR]

lemma fourierL1_conjIf {P : ℕ} [NeZero P] (b : Bool) (f : ZMod P → ℂ) :
    fourierL1 P (fun x => conjIf b (f x)) = fourierL1 P f := by
  cases b
  · rfl
  · exact fourierL1_conj P f

/-! ## Fourier Peeling Helpers -/

lemma fourier_peel_one {ι : Type*} (T : Finset ι) {Q : ℕ} [NeZero Q]
    (g : ZMod Q → ℂ) {B R : ℝ} (hB : 0 < B) (hg : fourierL1 Q g ≤ B)
    (idx : ι → ZMod Q) (E : ι → ℂ)
    (hsum : R ≤ ‖∑ t ∈ T, g (idx t) * E t‖) :
    ∃ ξ : ZMod Q, R / B ≤ ‖∑ t ∈ T, eP Q (ξ * idx t) * E t‖ := by
  have hexp : ∑ t ∈ T, g (idx t) * E t =
      ∑ ξ : ZMod Q, dft Q g ξ * ∑ t ∈ T, eP Q (ξ * idx t) * E t := by
    calc ∑ t ∈ T, g (idx t) * E t
        = ∑ t ∈ T, ∑ ξ : ZMod Q, dft Q g ξ * (eP Q (ξ * idx t) * E t) :=
          Finset.sum_congr rfl fun t _ => by
            rw [fourier_inversion Q g (idx t), Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ ξ : ZMod Q, ∑ t ∈ T, dft Q g ξ * (eP Q (ξ * idx t) * E t) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
  by_contra hno; push Not at hno
  have hlt : ‖∑ t ∈ T, g (idx t) * E t‖ < R := by
    rw [hexp]
    by_cases hR0 : R ≤ 0
    · have : ∀ ξ : ZMod Q, ‖∑ t ∈ T, eP Q (ξ * idx t) * E t‖ < 0 := fun ξ =>
        lt_of_lt_of_le (hno ξ) (div_nonpos_of_nonpos_of_nonneg hR0 hB.le)
      exact absurd (this 0) (not_lt_of_ge (norm_nonneg _))
    · push Not at hR0
      have h1 : ‖∑ ξ : ZMod Q, dft Q g ξ * ∑ t ∈ T, eP Q (ξ * idx t) * E t‖ ≤
          ∑ ξ : ZMod Q, ‖dft Q g ξ‖ * ‖∑ t ∈ T, eP Q (ξ * idx t) * E t‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
      by_cases hL1 : fourierL1 Q g = 0
      · have hz : ∀ ξ, ‖dft Q g ξ‖ = 0 := fun ξ =>
          le_antisymm ((Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ ξ)).trans_eq hL1)
            (norm_nonneg _)
        have h0 : ∑ ξ : ZMod Q, ‖dft Q g ξ‖ * ‖∑ t ∈ T, eP Q (ξ * idx t) * E t‖ = 0 :=
          Finset.sum_eq_zero fun ξ _ => by rw [hz ξ, zero_mul]
        linarith
      · have hne : ∃ ξ : ZMod Q, 0 < ‖dft Q g ξ‖ := by
          by_contra hall; push Not at hall
          exact hL1 (Finset.sum_eq_zero fun ξ _ => le_antisymm (hall ξ) (norm_nonneg _))
        obtain ⟨ξ₀, hξ₀⟩ := hne
        have hstrict : ∑ ξ : ZMod Q, ‖dft Q g ξ‖ * ‖∑ t ∈ T, eP Q (ξ * idx t) * E t‖ <
            ∑ ξ : ZMod Q, ‖dft Q g ξ‖ * (R / B) :=
          Finset.sum_lt_sum (fun ξ _ => mul_le_mul_of_nonneg_left (hno ξ).le (norm_nonneg _))
            ⟨ξ₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hno ξ₀) hξ₀⟩
        rw [← Finset.sum_mul] at hstrict
        have h2 : fourierL1 Q g * (R / B) ≤ B * (R / B) :=
          mul_le_mul_of_nonneg_right hg (div_nonneg hR0.le hB.le)
        rw [mul_div_cancel₀ R hB.ne'] at h2
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le hstrict h2)
  linarith

lemma fourier_peel_finset {ι κ : Type*} [DecidableEq κ] (T : Finset ι) {Q : ℕ} [NeZero Q]
    (Kset : Finset κ) (g : κ → ZMod Q → ℂ) {B : ℝ} (hB : 0 < B)
    (hg : ∀ k ∈ Kset, fourierL1 Q (g k) ≤ B) (idx : κ → ι → ZMod Q) :
    ∀ (E : ι → ℂ) (R : ℝ), R ≤ ‖∑ t ∈ T, (∏ k ∈ Kset, g k (idx k t)) * E t‖ →
      ∃ ξ : κ → ZMod Q, R / B ^ Kset.card ≤ ‖∑ t ∈ T, (∏ k ∈ Kset, eP Q (ξ k * idx k t)) * E t‖ := by
  induction Kset using Finset.induction_on with
  | empty =>
    intro E R hsum; refine ⟨fun _ => 0, ?_⟩; simpa using hsum
  | insert a s has ih =>
    intro E R hsum
    have hrew : ∑ t ∈ T, (∏ k ∈ insert a s, g k (idx k t)) * E t =
        ∑ t ∈ T, g a (idx a t) * ((∏ k ∈ s, g k (idx k t)) * E t) :=
      Finset.sum_congr rfl fun t _ => by rw [Finset.prod_insert has, mul_assoc]
    rw [hrew] at hsum
    obtain ⟨ξa, hξa⟩ := fourier_peel_one T (g a) hB (hg a (Finset.mem_insert_self a s)) (idx a) _ hsum
    have hrew2 : ∑ t ∈ T, eP Q (ξa * idx a t) * ((∏ k ∈ s, g k (idx k t)) * E t) =
        ∑ t ∈ T, (∏ k ∈ s, g k (idx k t)) * (eP Q (ξa * idx a t) * E t) :=
      Finset.sum_congr rfl fun t _ => by ring
    rw [hrew2] at hξa
    obtain ⟨ξs, hξs⟩ := ih (fun k hk => hg k (Finset.mem_insert_of_mem hk)) _ _ hξa
    refine ⟨Function.update ξs a ξa, ?_⟩
    rw [Finset.card_insert_of_notMem has, pow_succ', ← div_div]
    refine hξs.trans_eq (congrArg norm (Finset.sum_congr rfl fun t _ => ?_))
    rw [Finset.prod_insert has, Function.update_self]
    have hprod : ∏ k ∈ s, eP Q (Function.update ξs a ξa k * idx k t) =
        ∏ k ∈ s, eP Q (ξs k * idx k t) :=
      Finset.prod_congr rfl fun k hk => by
        rw [Function.update_of_ne (fun h : k = a => has (h ▸ hk))]
    rw [hprod]; ring

/-! ## Four-Step Cauchy-Schwarz Box Reduction -/

set_option maxHeartbeats 800000 in
/-- Four-step Cauchy-Schwarz reduction on `[0, U_s) × [0, V_s)`: eliminates arbitrary
1-bounded weights `a_c, b_c` and extracts a base `(u₀, v₀)` whose 16-fold cube sum
over `u₁, u₂, v₁, v₂` is at least `(η^16 / 729) * U_s^2 * V_s^2`. -/
theorem four_step_cs_box {U_s V_s : ℕ} (hU : 1 ≤ U_s) (hV : 1 ≤ V_s)
    (a_c b_c : ℕ → ℂ) (ha : ∀ u ∈ Finset.range U_s, ‖a_c u‖ ≤ 1)
    (hb : ∀ v ∈ Finset.range V_s, ‖b_c v‖ ≤ 1)
    (F : ℕ → ℕ → ℂ) {η : ℝ} (hη : 0 < η)
    (hsum : η * (U_s : ℝ) * (V_s : ℝ) ≤
      ‖∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, a_c u * b_c v * F u v‖) :
    ∃ u₀ ∈ Finset.range U_s, ∃ v₀ ∈ Finset.range V_s,
      (η ^ 16 / 729) * (U_s : ℝ) ^ 2 * (V_s : ℝ) ^ 2 ≤
        ‖∑ u₁ ∈ Icc (-(u₀ : ℤ)) ((U_s : ℤ) - 1 - (u₀ : ℤ)),
          ∑ u₂ ∈ Icc (-(u₀ : ℤ)) ((U_s : ℤ) - 1 - (u₀ : ℤ)),
          ∑ v₁ ∈ Icc (-(v₀ : ℤ)) ((V_s : ℤ) - 1 - (v₀ : ℤ)),
          ∑ v₂ ∈ Icc (-(v₀ : ℤ)) ((V_s : ℤ) - 1 - (v₀ : ℤ)),
            (if 0 ≤ (u₀ : ℤ) + u₁ + u₂ ∧ (u₀ : ℤ) + u₁ + u₂ < (U_s : ℤ) ∧
                0 ≤ (v₀ : ℤ) + v₁ + v₂ ∧ (v₀ : ℤ) + v₁ + v₂ < (V_s : ℤ) then
              ∏ ω₁ : Bool, ∏ ω₂ : Bool, ∏ η₁ : Bool, ∏ η₂ : Bool,
                conjIf (xor ω₁ (xor ω₂ (xor η₁ η₂)))
                  (F ((u₀ : ℤ) + (if ω₁ then u₁ else 0) + (if ω₂ then u₂ else 0)).toNat
                     ((v₀ : ℤ) + (if η₁ then v₁ else 0) + (if η₂ then v₂ else 0)).toNat)
            else 0)‖ := by
  classical
  have hUR : (0 : ℝ) < (U_s : ℝ) := Nat.cast_pos.mpr hU
  have hVR : (0 : ℝ) < (V_s : ℝ) := Nat.cast_pos.mpr hV
  -- CS 1: eliminate `a_c`
  have hcs1 : η ^ 2 * (U_s : ℝ) * (V_s : ℝ) ^ 2 ≤
      ∑ u ∈ Finset.range U_s, ‖∑ v ∈ Finset.range V_s, b_c v * F u v‖ ^ 2 := by
    have h1 : η * (U_s : ℝ) * (V_s : ℝ) ≤
        ∑ u ∈ Finset.range U_s, (1 : ℝ) * ‖∑ v ∈ Finset.range V_s, b_c v * F u v‖ := by
      calc η * (U_s : ℝ) * (V_s : ℝ)
          ≤ ∑ u ∈ Finset.range U_s, ‖a_c u * ∑ v ∈ Finset.range V_s, b_c v * F u v‖ := by
            refine hsum.trans ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun u _ => ?_))
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
        _ ≤ ∑ u ∈ Finset.range U_s, (1 : ℝ) * ‖∑ v ∈ Finset.range V_s, b_c v * F u v‖ :=
            Finset.sum_le_sum fun u hu => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha u hu) (norm_nonneg _)
    have hsq := (pow_le_pow_left₀ (by positivity) h1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range U_s) (fun _ => (1 : ℝ)) _)
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsq
    nlinarith [show (η * (U_s : ℝ) * (V_s : ℝ)) ^ 2 = (U_s : ℝ) * (η ^ 2 * (U_s : ℝ) * (V_s : ℝ) ^ 2) by ring]
  -- CS 2: expand in `v, v'` and eliminate `b_c`
  let H0 : ℕ → ℕ → ℕ → ℕ → ℂ := fun u u' v v' =>
    F u v * starRingEnd ℂ (F u' v) * starRingEnd ℂ (F u v') * F u' v'
  have hcs2_C : η ^ 4 * (U_s : ℝ) ^ 2 * (V_s : ℝ) ^ 2 ≤
      ‖∑ u ∈ Finset.range U_s, ∑ u' ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, ∑ v' ∈ Finset.range V_s,
        H0 u u' v v'‖ := by
    have hexp1 : ((∑ u ∈ Finset.range U_s, ‖∑ v ∈ Finset.range V_s, b_c v * F u v‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ Finset.range V_s ×ˢ Finset.range V_s,
          (b_c p.1 * starRingEnd ℂ (b_c p.2)) * ∑ u ∈ Finset.range U_s, F u p.1 * starRingEnd ℂ (F u p.2) := by
      rw [Complex.ofReal_sum, Finset.sum_product]
      calc ∑ u ∈ Finset.range U_s, ((‖∑ v ∈ Finset.range V_s, b_c v * F u v‖ ^ 2 : ℝ) : ℂ)
          = ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, ∑ v' ∈ Finset.range V_s,
              (b_c v * starRingEnd ℂ (b_c v')) * (F u v * starRingEnd ℂ (F u v')) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => by
              rw [map_mul]; ring
        _ = ∑ v ∈ Finset.range V_s, ∑ u ∈ Finset.range U_s, ∑ v' ∈ Finset.range V_s, _ := Finset.sum_comm
        _ = ∑ v ∈ Finset.range V_s, ∑ v' ∈ Finset.range V_s,
              (b_c v * starRingEnd ℂ (b_c v')) * ∑ u ∈ Finset.range U_s, F u v * starRingEnd ℂ (F u v') := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    have h2 : η ^ 2 * (U_s : ℝ) * (V_s : ℝ) ^ 2 ≤
        ∑ p ∈ Finset.range V_s ×ˢ Finset.range V_s, (1 : ℝ) * ‖∑ u ∈ Finset.range U_s, F u p.1 * starRingEnd ℂ (F u p.2)‖ := by
      have hnn : 0 ≤ ∑ u ∈ Finset.range U_s, ‖∑ v ∈ Finset.range V_s, b_c v * F u v‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnorm : ∑ u ∈ Finset.range U_s, ‖∑ v ∈ Finset.range V_s, b_c v * F u v‖ ^ 2 =
          ‖((∑ u ∈ Finset.range U_s, ‖∑ v ∈ Finset.range V_s, b_c v * F u v‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      rw [hnorm, hexp1] at hcs1
      refine hcs1.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_))
      rw [norm_mul, norm_mul, starRingEnd_apply, norm_star]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul (hb p.1 (Finset.mem_product.mp hp).1) (hb p.2 (Finset.mem_product.mp hp).2)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)) (norm_nonneg _)
    have hsq := (pow_le_pow_left₀ (by positivity) h2 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range V_s ×ˢ Finset.range V_s) (fun _ => (1 : ℝ)) _)
    simp only [one_pow, Finset.sum_const, Finset.card_product, Finset.card_range, Nat.cast_mul,
      nsmul_eq_mul, mul_one] at hsq
    have hVsq : η ^ 4 * (U_s : ℝ) ^ 2 * (V_s : ℝ) ^ 2 ≤
        ∑ p ∈ Finset.range V_s ×ˢ Finset.range V_s, ‖∑ u ∈ Finset.range U_s, F u p.1 * starRingEnd ℂ (F u p.2)‖ ^ 2 := by
      have hVV : (0 : ℝ) < (V_s : ℝ) * (V_s : ℝ) := mul_pos hVR hVR
      nlinarith [show (η ^ 2 * (U_s : ℝ) * (V_s : ℝ) ^ 2) ^ 2 =
        ((V_s : ℝ) * (V_s : ℝ)) * (η ^ 4 * (U_s : ℝ) ^ 2 * (V_s : ℝ) ^ 2) by ring]
    have hexp2 : ((∑ p ∈ Finset.range V_s ×ˢ Finset.range V_s,
          ‖∑ u ∈ Finset.range U_s, F u p.1 * starRingEnd ℂ (F u p.2)‖ ^ 2 : ℝ) : ℂ) =
        ∑ u ∈ Finset.range U_s, ∑ u' ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, ∑ v' ∈ Finset.range V_s,
          H0 u u' v v' := by
      rw [Complex.ofReal_sum, Finset.sum_product]
      calc ∑ v ∈ Finset.range V_s, ∑ v' ∈ Finset.range V_s,
            ((‖∑ u ∈ Finset.range U_s, F u v * starRingEnd ℂ (F u v')‖ ^ 2 : ℝ) : ℂ)
          = ∑ v ∈ Finset.range V_s, ∑ v' ∈ Finset.range V_s,
              ∑ u ∈ Finset.range U_s, ∑ u' ∈ Finset.range U_s, H0 u u' v v' := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => by
              dsimp only [H0]; rw [map_mul, starRingEnd_self_apply]; ring
        _ = ∑ v ∈ Finset.range V_s, ∑ u ∈ Finset.range U_s, ∑ v' ∈ Finset.range V_s, ∑ u' ∈ Finset.range U_s,
              H0 u u' v v' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, ∑ v' ∈ Finset.range V_s, ∑ u' ∈ Finset.range U_s,
              H0 u u' v v' := Finset.sum_comm
        _ = ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, ∑ u' ∈ Finset.range U_s, ∑ v' ∈ Finset.range V_s,
              H0 u u' v v' := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hnn : 0 ≤ ∑ p ∈ Finset.range V_s ×ˢ Finset.range V_s,
        ‖∑ u ∈ Finset.range U_s, F u p.1 * starRingEnd ℂ (F u p.2)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, hexp2] at hVsq
    exact hVsq
  -- Reindex `u' = u + u₁`, `v' = v + v₁`
  set DU : Finset ℤ := Icc (-(U_s : ℤ)) (U_s : ℤ)
  set DV : Finset ℤ := Icc (-(V_s : ℤ)) (V_s : ℤ)
  have hDU_card : (DU.card : ℝ) ≤ 3 * (U_s : ℝ) := by
    have hc : DU.card = 2 * U_s + 1 := by dsimp [DU]; rw [Int.card_Icc]; omega
    rw [hc]; push_cast
    have h1 : (1 : ℝ) ≤ (U_s : ℝ) := by exact_mod_cast hU
    linarith
  have hDV_card : (DV.card : ℝ) ≤ 3 * (V_s : ℝ) := by
    have hc : DV.card = 2 * V_s + 1 := by dsimp [DV]; rw [Int.card_Icc]; omega
    rw [hc]; push_cast
    have h1 : (1 : ℝ) ≤ (V_s : ℝ) := by exact_mod_cast hV
    linarith
  let G : ℤ → ℤ → ℕ → ℕ → ℂ := fun u₁ v₁ u v =>
    if 0 ≤ (u : ℤ) + u₁ ∧ (u : ℤ) + u₁ < (U_s : ℤ) ∧ 0 ≤ (v : ℤ) + v₁ ∧ (v : ℤ) + v₁ < (V_s : ℤ) then
      H0 u ((u : ℤ) + u₁).toNat v ((v : ℤ) + v₁).toNat
    else 0
  have hreidx : ∑ u ∈ Finset.range U_s, ∑ u' ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, ∑ v' ∈ Finset.range V_s,
        H0 u u' v v' =
      ∑ u₁ ∈ DU, ∑ v₁ ∈ DV, ∑ v ∈ Finset.range V_s, ∑ u ∈ Finset.range U_s, G u₁ v₁ u v := by
    have h1 : ∀ u ∈ Finset.range U_s, ∀ v ∈ Finset.range V_s,
        ∑ u' ∈ Finset.range U_s, ∑ v' ∈ Finset.range V_s, H0 u u' v v' =
        ∑ u₁ ∈ DU, ∑ v₁ ∈ DV, G u₁ v₁ u v := by
      intro u hu v hv
      have hu' := Finset.mem_range.mp hu; have hv' := Finset.mem_range.mp hv
      rw [← Finset.sum_product', ← Finset.sum_product']
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun p : ℤ × ℤ => (((u : ℤ) + p.1).toNat, ((v : ℤ) + p.2).toNat))
        (fun p hp => by
          have hc := (Finset.mem_filter.mp hp).2
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)
        (fun p₁ hp₁ p₂ hp₂ hEq => by
          have c1 := (Finset.mem_filter.mp hp₁).2; have c2 := (Finset.mem_filter.mp hp₂).2
          simp only [Prod.mk.injEq] at hEq; exact Prod.ext (by omega) (by omega))
        (fun q hq => by
          rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
          have q1 := Finset.mem_range.mp hq1; have q2 := Finset.mem_range.mp hq2
          refine ⟨((q.1 : ℤ) - (u : ℤ), (q.2 : ℤ) - (v : ℤ)),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
              mem_Icc.mpr ⟨by omega, by omega⟩⟩, by omega⟩,
            Prod.ext (by change ((u : ℤ) + ((q.1 : ℤ) - (u : ℤ))).toNat = q.1; omega)
              (by change ((v : ℤ) + ((q.2 : ℤ) - (v : ℤ))).toNat = q.2; omega)⟩)
        (fun _ _ => rfl)
    calc ∑ u ∈ Finset.range U_s, ∑ u' ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, ∑ v' ∈ Finset.range V_s,
          H0 u u' v v'
        = ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, ∑ u' ∈ Finset.range U_s, ∑ v' ∈ Finset.range V_s,
          H0 u u' v v' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, ∑ u₁ ∈ DU, ∑ v₁ ∈ DV, G u₁ v₁ u v :=
          Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => h1 u hu v hv
      _ = ∑ u ∈ Finset.range U_s, ∑ u₁ ∈ DU, ∑ v ∈ Finset.range V_s, ∑ v₁ ∈ DV, G u₁ v₁ u v :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u₁ ∈ DU, ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, ∑ v₁ ∈ DV, G u₁ v₁ u v := Finset.sum_comm
      _ = ∑ u₁ ∈ DU, ∑ u ∈ Finset.range U_s, ∑ v₁ ∈ DV, ∑ v ∈ Finset.range V_s, G u₁ v₁ u v :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u₁ ∈ DU, ∑ v₁ ∈ DV, ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, G u₁ v₁ u v :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hreidx] at hcs2_C
  -- CS 3: Cauchy-Schwarz over `(u₁, v₁, v)` expanding `u, u'`
  set T3 := (DU ×ˢ DV) ×ˢ Finset.range V_s
  have hT3_card : (T3.card : ℝ) ≤ 9 * (U_s : ℝ) * (V_s : ℝ) ^ 2 := by
    simp only [T3, Finset.card_product, Finset.card_range, Nat.cast_mul]
    nlinarith [mul_le_mul hDU_card hDV_card (Nat.cast_nonneg _) (by positivity)]
  have hcs3 : (η ^ 8 / 9) * (U_s : ℝ) ^ 3 * (V_s : ℝ) ^ 2 ≤
      ∑ u₁ ∈ DU, ∑ v₁ ∈ DV, ∑ u ∈ Finset.range U_s, ∑ u' ∈ Finset.range U_s,
        ‖∑ v ∈ Finset.range V_s, G u₁ v₁ u v * starRingEnd ℂ (G u₁ v₁ u' v)‖ := by
    have h1 : η ^ 4 * (U_s : ℝ) ^ 2 * (V_s : ℝ) ^ 2 ≤
        ∑ t ∈ T3, (1 : ℝ) * ‖∑ u ∈ Finset.range U_s, G t.1.1 t.1.2 u t.2‖ := by
      have hrw : ∑ u₁ ∈ DU, ∑ v₁ ∈ DV, ∑ v ∈ Finset.range V_s, ∑ u ∈ Finset.range U_s, G u₁ v₁ u v =
          ∑ t ∈ T3, ∑ u ∈ Finset.range U_s, G t.1.1 t.1.2 u t.2 := by
        simp only [T3, Finset.sum_product]
      rw [hrw] at hcs2_C
      exact hcs2_C.trans ((norm_sum_le _ _).trans_eq (by simp))
    have hsq := (pow_le_pow_left₀ (by positivity) h1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq T3 (fun _ => (1 : ℝ)) _)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hsq
    have hsq2 : (η ^ 8 / 9) * (U_s : ℝ) ^ 3 * (V_s : ℝ) ^ 2 ≤
        ∑ t ∈ T3, ‖∑ u ∈ Finset.range U_s, G t.1.1 t.1.2 u t.2‖ ^ 2 := by
      have hcomb := hsq.trans (mul_le_mul_of_nonneg_right hT3_card (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      nlinarith [show (η ^ 4 * (U_s : ℝ) ^ 2 * (V_s : ℝ) ^ 2) ^ 2 =
        (9 * (U_s : ℝ) * (V_s : ℝ) ^ 2) * ((η ^ 8 / 9) * (U_s : ℝ) ^ 3 * (V_s : ℝ) ^ 2) by ring,
        show (0 : ℝ) < 9 * (U_s : ℝ) * (V_s : ℝ) ^ 2 by positivity]
    have hexp3 : ((∑ t ∈ T3, ‖∑ u ∈ Finset.range U_s, G t.1.1 t.1.2 u t.2‖ ^ 2 : ℝ) : ℂ) =
        ∑ u₁ ∈ DU, ∑ v₁ ∈ DV, ∑ u ∈ Finset.range U_s, ∑ u' ∈ Finset.range U_s,
          ∑ v ∈ Finset.range V_s, G u₁ v₁ u v * starRingEnd ℂ (G u₁ v₁ u' v) := by
      rw [Complex.ofReal_sum]; simp only [T3, Finset.sum_product]
      refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ => ?_
      calc ∑ v ∈ Finset.range V_s, ((‖∑ u ∈ Finset.range U_s, G u₁ v₁ u v‖ ^ 2 : ℝ) : ℂ)
          = ∑ v ∈ Finset.range V_s, ∑ u ∈ Finset.range U_s, ∑ u' ∈ Finset.range U_s,
              G u₁ v₁ u v * starRingEnd ℂ (G u₁ v₁ u' v) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
        _ = ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, ∑ u' ∈ Finset.range U_s,
              G u₁ v₁ u v * starRingEnd ℂ (G u₁ v₁ u' v) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hnn : 0 ≤ ∑ t ∈ T3, ‖∑ u ∈ Finset.range U_s, G t.1.1 t.1.2 u t.2‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, hexp3] at hsq2
    exact hsq2.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))))
  -- CS 4: Cauchy-Schwarz over `(u₁, v₁, u, u')` expanding `v, v'`
  set T4 := (DU ×ˢ DV) ×ˢ (Finset.range U_s ×ˢ Finset.range U_s)
  have hT4_card : (T4.card : ℝ) ≤ 9 * (U_s : ℝ) ^ 3 * (V_s : ℝ) := by
    simp only [T4, Finset.card_product, Finset.card_range, Nat.cast_mul]
    have hmul := mul_le_mul hDU_card hDV_card (Nat.cast_nonneg _) (by positivity)
    nlinarith [sq_nonneg (U_s : ℝ)]
  have hcs4 : (η ^ 16 / 729) * (U_s : ℝ) ^ 3 * (V_s : ℝ) ^ 3 ≤
      ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s,
        ‖∑ u₁ ∈ DU, ∑ u' ∈ Finset.range U_s, ∑ v₁ ∈ DV, ∑ v' ∈ Finset.range V_s,
          (G u₁ v₁ u v * starRingEnd ℂ (G u₁ v₁ u' v)) *
            starRingEnd ℂ (G u₁ v₁ u v' * starRingEnd ℂ (G u₁ v₁ u' v'))‖ := by
    have h1 : (η ^ 8 / 9) * (U_s : ℝ) ^ 3 * (V_s : ℝ) ^ 2 ≤
        ∑ t ∈ T4, (1 : ℝ) * ‖∑ v ∈ Finset.range V_s, G t.1.1 t.1.2 t.2.1 v * starRingEnd ℂ (G t.1.1 t.1.2 t.2.2 v)‖ := by
      simpa only [T4, Finset.sum_product, one_mul] using hcs3
    have hsq := (pow_le_pow_left₀ (by positivity) h1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq T4 (fun _ => (1 : ℝ)) _)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hsq
    have hsq2 : (η ^ 16 / 729) * (U_s : ℝ) ^ 3 * (V_s : ℝ) ^ 3 ≤
        ∑ t ∈ T4, ‖∑ v ∈ Finset.range V_s, G t.1.1 t.1.2 t.2.1 v * starRingEnd ℂ (G t.1.1 t.1.2 t.2.2 v)‖ ^ 2 := by
      have hcomb := hsq.trans (mul_le_mul_of_nonneg_right hT4_card (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      nlinarith [show ((η ^ 8 / 9) * (U_s : ℝ) ^ 3 * (V_s : ℝ) ^ 2) ^ 2 =
        (9 * (U_s : ℝ) ^ 3 * (V_s : ℝ)) * ((η ^ 16 / 729) * (U_s : ℝ) ^ 3 * (V_s : ℝ) ^ 3) by ring,
        show (0 : ℝ) < 9 * (U_s : ℝ) ^ 3 * (V_s : ℝ) by positivity]
    have hexp4 : ((∑ t ∈ T4, ‖∑ v ∈ Finset.range V_s,
          G t.1.1 t.1.2 t.2.1 v * starRingEnd ℂ (G t.1.1 t.1.2 t.2.2 v)‖ ^ 2 : ℝ) : ℂ) =
        ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s,
          ∑ u₁ ∈ DU, ∑ u' ∈ Finset.range U_s, ∑ v₁ ∈ DV, ∑ v' ∈ Finset.range V_s,
            (G u₁ v₁ u v * starRingEnd ℂ (G u₁ v₁ u' v)) *
              starRingEnd ℂ (G u₁ v₁ u v' * starRingEnd ℂ (G u₁ v₁ u' v')) := by
      rw [Complex.ofReal_sum]; simp only [T4, Finset.sum_product]
      have hinner : ∀ u₁ u' v₁ u,
          ((‖∑ v ∈ Finset.range V_s, G u₁ v₁ u v * starRingEnd ℂ (G u₁ v₁ u' v)‖ ^ 2 : ℝ) : ℂ) =
          ∑ v ∈ Finset.range V_s, ∑ v' ∈ Finset.range V_s,
            (G u₁ v₁ u v * starRingEnd ℂ (G u₁ v₁ u' v)) *
              starRingEnd ℂ (G u₁ v₁ u v' * starRingEnd ℂ (G u₁ v₁ u' v')) := fun u₁ u' v₁ u => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
      simp_rw [hinner]
      let K6 : ℤ → ℤ → ℕ → ℕ → ℕ → ℕ → ℂ := fun u₁ v₁ u u' v v' =>
        (G u₁ v₁ u v * starRingEnd ℂ (G u₁ v₁ u' v)) *
          starRingEnd ℂ (G u₁ v₁ u v' * starRingEnd ℂ (G u₁ v₁ u' v'))
      change ∑ u₁ ∈ DU, ∑ v₁ ∈ DV, ∑ u ∈ Finset.range U_s, ∑ u' ∈ Finset.range U_s,
          ∑ v ∈ Finset.range V_s, ∑ v' ∈ Finset.range V_s, K6 u₁ v₁ u u' v v' =
        ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, ∑ u₁ ∈ DU, ∑ u' ∈ Finset.range U_s,
          ∑ v₁ ∈ DV, ∑ v' ∈ Finset.range V_s, K6 u₁ v₁ u u' v v'
      calc ∑ u₁ ∈ DU, ∑ v₁ ∈ DV, ∑ u ∈ Finset.range U_s, ∑ u' ∈ Finset.range U_s,
            ∑ v ∈ Finset.range V_s, ∑ v' ∈ Finset.range V_s, K6 u₁ v₁ u u' v v'
          = ∑ u₁ ∈ DU, ∑ u ∈ Finset.range U_s, ∑ v₁ ∈ DV, ∑ u' ∈ Finset.range U_s,
              ∑ v ∈ Finset.range V_s, ∑ v' ∈ Finset.range V_s, K6 u₁ v₁ u u' v v' :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u ∈ Finset.range U_s, ∑ u₁ ∈ DU, ∑ v₁ ∈ DV, ∑ u' ∈ Finset.range U_s,
              ∑ v ∈ Finset.range V_s, ∑ v' ∈ Finset.range V_s, K6 u₁ v₁ u u' v v' := Finset.sum_comm
        _ = ∑ u ∈ Finset.range U_s, ∑ u₁ ∈ DU, ∑ u' ∈ Finset.range U_s, ∑ v₁ ∈ DV,
              ∑ v ∈ Finset.range V_s, ∑ v' ∈ Finset.range V_s, K6 u₁ v₁ u u' v v' :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u ∈ Finset.range U_s, ∑ u₁ ∈ DU, ∑ u' ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s,
              ∑ v₁ ∈ DV, ∑ v' ∈ Finset.range V_s, K6 u₁ v₁ u u' v v' :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u ∈ Finset.range U_s, ∑ u₁ ∈ DU, ∑ v ∈ Finset.range V_s, ∑ u' ∈ Finset.range U_s,
              ∑ v₁ ∈ DV, ∑ v' ∈ Finset.range V_s, K6 u₁ v₁ u u' v v' :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hnn : 0 ≤ ∑ t ∈ T4, ‖∑ v ∈ Finset.range V_s,
        G t.1.1 t.1.2 t.2.1 v * starRingEnd ℂ (G t.1.1 t.1.2 t.2.2 v)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, hexp4] at hsq2
    exact hsq2.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
  -- Pigeonhole `(u₀, v₀) ∈ range U_s × range V_s`
  have hex_uv : ∃ u₀ ∈ Finset.range U_s, ∃ v₀ ∈ Finset.range V_s,
      (η ^ 16 / 729) * (U_s : ℝ) ^ 2 * (V_s : ℝ) ^ 2 ≤
        ‖∑ u₁ ∈ DU, ∑ u' ∈ Finset.range U_s, ∑ v₁ ∈ DV, ∑ v' ∈ Finset.range V_s,
          (G u₁ v₁ u₀ v₀ * starRingEnd ℂ (G u₁ v₁ u' v₀)) *
            starRingEnd ℂ (G u₁ v₁ u₀ v' * starRingEnd ℂ (G u₁ v₁ u' v'))‖ := by
    by_contra hno; push Not at hno
    have hlt : ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s,
        ‖∑ u₁ ∈ DU, ∑ u' ∈ Finset.range U_s, ∑ v₁ ∈ DV, ∑ v' ∈ Finset.range V_s,
          (G u₁ v₁ u v * starRingEnd ℂ (G u₁ v₁ u' v)) *
            starRingEnd ℂ (G u₁ v₁ u v' * starRingEnd ℂ (G u₁ v₁ u' v'))‖ <
        (η ^ 16 / 729) * (U_s : ℝ) ^ 3 * (V_s : ℝ) ^ 3 := by
      have hneU : (Finset.range U_s).Nonempty := ⟨0, Finset.mem_range.mpr hU⟩
      have hneV : (Finset.range V_s).Nonempty := ⟨0, Finset.mem_range.mpr hV⟩
      calc _ < ∑ _u ∈ Finset.range U_s, ∑ _v ∈ Finset.range V_s,
              ((η ^ 16 / 729) * (U_s : ℝ) ^ 2 * (V_s : ℝ) ^ 2) :=
            Finset.sum_lt_sum_of_nonempty hneU fun u hu =>
              Finset.sum_lt_sum_of_nonempty hneV fun v hv => hno u hu v hv
        _ = (η ^ 16 / 729) * (U_s : ℝ) ^ 3 * (V_s : ℝ) ^ 3 := by simp; ring
    linarith
  obtain ⟨u₀, hu₀, v₀, hv₀, huv_lb⟩ := hex_uv
  have hu₀' := Finset.mem_range.mp hu₀; have hv₀' := Finset.mem_range.mp hv₀
  refine ⟨u₀, hu₀, v₀, hv₀, huv_lb.trans_eq (congrArg norm ?_)⟩
  -- Rewrite the `(u₁, u', v₁, v')` sum to `(u₁, u₂, v₁, v₂)` with `u₂ = u' - u₀`, `v₂ = v' - v₀`
  have hterm_eq : ∀ (u₁ u₂ v₁ v₂ : ℤ),
      -(u₀ : ℤ) ≤ u₁ → u₁ ≤ (U_s : ℤ) - 1 - (u₀ : ℤ) →
      -(u₀ : ℤ) ≤ u₂ → u₂ ≤ (U_s : ℤ) - 1 - (u₀ : ℤ) →
      -(v₀ : ℤ) ≤ v₁ → v₁ ≤ (V_s : ℤ) - 1 - (v₀ : ℤ) →
      -(v₀ : ℤ) ≤ v₂ → v₂ ≤ (V_s : ℤ) - 1 - (v₀ : ℤ) →
      (G u₁ v₁ u₀ v₀ * starRingEnd ℂ (G u₁ v₁ ((u₀ : ℤ) + u₂).toNat v₀)) *
        starRingEnd ℂ (G u₁ v₁ u₀ ((v₀ : ℤ) + v₂).toNat *
          starRingEnd ℂ (G u₁ v₁ ((u₀ : ℤ) + u₂).toNat ((v₀ : ℤ) + v₂).toNat)) =
      if 0 ≤ (u₀ : ℤ) + u₁ + u₂ ∧ (u₀ : ℤ) + u₁ + u₂ < (U_s : ℤ) ∧
         0 ≤ (v₀ : ℤ) + v₁ + v₂ ∧ (v₀ : ℤ) + v₁ + v₂ < (V_s : ℤ) then
        ∏ ω₁ : Bool, ∏ ω₂ : Bool, ∏ η₁ : Bool, ∏ η₂ : Bool,
          conjIf (xor ω₁ (xor ω₂ (xor η₁ η₂)))
            (F ((u₀ : ℤ) + (if ω₁ then u₁ else 0) + (if ω₂ then u₂ else 0)).toNat
               ((v₀ : ℤ) + (if η₁ then v₁ else 0) + (if η₂ then v₂ else 0)).toNat)
      else 0 := by
    intro u₁ u₂ v₁ v₂ h1a h1b h2a h2b h3a h3b h4a h4b
    have hc00 : 0 ≤ (u₀ : ℤ) + u₁ ∧ (u₀ : ℤ) + u₁ < (U_s : ℤ) ∧ 0 ≤ (v₀ : ℤ) + v₁ ∧ (v₀ : ℤ) + v₁ < (V_s : ℤ) := by omega
    have hu2_toNat : (((u₀ : ℤ) + u₂).toNat : ℤ) = (u₀ : ℤ) + u₂ := Int.toNat_of_nonneg (by omega)
    have hv2_toNat : (((v₀ : ℤ) + v₂).toNat : ℤ) = (v₀ : ℤ) + v₂ := Int.toNat_of_nonneg (by omega)
    dsimp only [G]
    rw [ite_eq_left hc00, hu2_toNat, hv2_toNat]
    by_cases hcond : 0 ≤ (u₀ : ℤ) + u₁ + u₂ ∧ (u₀ : ℤ) + u₁ + u₂ < (U_s : ℤ) ∧
        0 ≤ (v₀ : ℤ) + v₁ + v₂ ∧ (v₀ : ℤ) + v₁ + v₂ < (V_s : ℤ)
    · have hc10 : 0 ≤ (u₀ : ℤ) + u₂ + u₁ ∧ (u₀ : ℤ) + u₂ + u₁ < (U_s : ℤ) ∧
          0 ≤ (v₀ : ℤ) + v₁ ∧ (v₀ : ℤ) + v₁ < (V_s : ℤ) := by omega
      have hc01 : 0 ≤ (u₀ : ℤ) + u₁ ∧ (u₀ : ℤ) + u₁ < (U_s : ℤ) ∧
          0 ≤ (v₀ : ℤ) + v₂ + v₁ ∧ (v₀ : ℤ) + v₂ + v₁ < (V_s : ℤ) := by omega
      have hc11 : 0 ≤ (u₀ : ℤ) + u₂ + u₁ ∧ (u₀ : ℤ) + u₂ + u₁ < (U_s : ℤ) ∧
          0 ≤ (v₀ : ℤ) + v₂ + v₁ ∧ (v₀ : ℤ) + v₂ + v₁ < (V_s : ℤ) := by omega
      rw [ite_eq_left hc10, ite_eq_left hc01, ite_eq_left hc11, ite_eq_left hcond]
      simp only [H0, conjIf, map_mul, starRingEnd_self_apply, Fintype.prod_bool,
        Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false,
        ↓reduceIte, Bool.false_eq_true, Int.toNat_natCast, add_zero,
        show (u₀ : ℤ) + u₂ + u₁ = (u₀ : ℤ) + u₁ + u₂ by ring,
        show (v₀ : ℤ) + v₂ + v₁ = (v₀ : ℤ) + v₁ + v₂ by ring]
      ring
    · rw [ite_eq_right hcond]
      have hnot : ¬ (0 ≤ (u₀ : ℤ) + u₂ + u₁ ∧ (u₀ : ℤ) + u₂ + u₁ < (U_s : ℤ) ∧
          0 ≤ (v₀ : ℤ) + v₂ + v₁ ∧ (v₀ : ℤ) + v₂ + v₁ < (V_s : ℤ)) := fun h => hcond (by omega)
      rw [ite_eq_right hnot]; simp
  have hsubU : Icc (-(u₀ : ℤ)) ((U_s : ℤ) - 1 - (u₀ : ℤ)) ⊆ DU := fun x hx =>
    mem_Icc.mpr (by have := mem_Icc.mp hx; omega)
  have hsubV : Icc (-(v₀ : ℤ)) ((V_s : ℤ) - 1 - (v₀ : ℤ)) ⊆ DV := fun x hx =>
    mem_Icc.mpr (by have := mem_Icc.mp hx; omega)
  rw [← Finset.sum_subset hsubU (fun u₁ _ hu₁ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun v₁ _ =>
    Finset.sum_eq_zero fun _ _ => by
      have hbad : ¬ (0 ≤ (u₀ : ℤ) + u₁ ∧ (u₀ : ℤ) + u₁ < (U_s : ℤ) ∧
          0 ≤ (v₀ : ℤ) + v₁ ∧ (v₀ : ℤ) + v₁ < (V_s : ℤ)) := fun hc => hu₁ (mem_Icc.mpr ⟨by omega, by omega⟩)
      simp [G, hbad])]
  refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
  have hu₁I := mem_Icc.mp hu₁
  refine Finset.sum_nbij (fun u' : ℕ => (u' : ℤ) - (u₀ : ℤ))
    (fun u' hu' => mem_Icc.mpr (by have := Finset.mem_range.mp hu'; omega))
    (fun a _ b _ h => by dsimp only at h; omega)
    (fun u₂ hu₂ => ⟨((u₀ : ℤ) + u₂).toNat, Finset.mem_range.mpr (by have := mem_Icc.mp hu₂; omega),
      by dsimp only; have := mem_Icc.mp hu₂; omega⟩)
    (fun u' hu' => ?_)
  have hu'' := Finset.mem_range.mp hu'
  have hu2_eq : ((u₀ : ℤ) + ((u' : ℤ) - (u₀ : ℤ))).toNat = u' := by omega
  rw [← Finset.sum_subset hsubV (fun v₁ _ hv₁ => Finset.sum_eq_zero fun _ _ => by
      have hbad : ¬ (0 ≤ (u₀ : ℤ) + u₁ ∧ (u₀ : ℤ) + u₁ < (U_s : ℤ) ∧
          0 ≤ (v₀ : ℤ) + v₁ ∧ (v₀ : ℤ) + v₁ < (V_s : ℤ)) := fun hc => hv₁ (mem_Icc.mpr ⟨by omega, by omega⟩)
      simp [G, hbad])]
  refine Finset.sum_congr rfl fun v₁ hv₁ => ?_
  have hv₁I := mem_Icc.mp hv₁
  refine Finset.sum_nbij (fun v' : ℕ => (v' : ℤ) - (v₀ : ℤ))
    (fun v' hv' => mem_Icc.mpr (by have := Finset.mem_range.mp hv'; omega))
    (fun a _ b _ h => by dsimp only at h; omega)
    (fun v₂ hv₂ => ⟨((v₀ : ℤ) + v₂).toNat, Finset.mem_range.mpr (by have := mem_Icc.mp hv₂; omega),
      by dsimp only; have := mem_Icc.mp hv₂; omega⟩)
    (fun v' hv' => ?_)
  have hv'' := Finset.mem_range.mp hv'
  have hv2_eq : ((v₀ : ℤ) + ((v' : ℤ) - (v₀ : ℤ))).toNat = v' := by omega
  have ht := hterm_eq u₁ ((u' : ℤ) - (u₀ : ℤ)) v₁ ((v' : ℤ) - (v₀ : ℤ))
    hu₁I.1 hu₁I.2 (by omega) (by omega) hv₁I.1 hv₁I.2 (by omega) (by omega)
  rwa [hu2_eq, hv2_eq] at ht

end

end MrtTt2018
