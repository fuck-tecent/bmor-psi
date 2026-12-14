import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart2
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart5
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart6
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.ModePNT
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Primary
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7EmbBox
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BoxSWa

/-! Primary-ball Siegel-Walfisz, prime-power bounds, prime-supported and prime-annulus
Siegel-Walfisz, and `boxW` / `rescaledBoxW` prime asymptotics on `𝓞 K7`. -/

open NumberField Filter Finset CMGold
open scoped BigOperators Classical

noncomputable section

namespace Shanks7

/-- Siegel-Walfisz bound on `kPrimaryBall X` for unit-trivial nonprincipal characters `χ ≠ 1`. -/
theorem kPrimaryBall_sw_nonprincipal (A B : ℝ) (_hA : 0 < A) (_hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ {d : 𝓞 K7}, d ≠ 0 → (CMGold.nrm d : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
      ∀ χ : CMGold.QChar d, (∀ u : (𝓞 K7)ˣ, CMGold.qCharEval χ (u : 𝓞 K7) = 1) → χ ≠ 1 →
        ‖∑ z ∈ kPrimaryBall X, (CMGold.wt z : ℂ) * CMGold.qCharEval χ z‖ ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨k, hk⟩ := mode_pnt7
  let a_nat : ℕ := ⌈A⌉₊ + 1
  let b_nat : ℕ := ⌈B⌉₊ + 1
  let B_mode : ℕ := k * b_nat + a_nat
  obtain ⟨C_m, hCm_pos, hmode⟩ := hk B_mode
  let C_large : ℝ := C_m * (3 : ℝ) ^ k
  let C_small : ℝ := 2 * kBallConst * Real.log 2 * (Real.log 2) ^ A + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have _hkb_pos := kBallConst_pos
  have hC_small_pos : 0 < C_small := by dsimp [C_small]; positivity
  refine ⟨max C_small C_large, hC_small_pos.trans_le (le_max_left _ _), ?_⟩
  intro X hX d hd hd_le χ hu hχ
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    hlog2_pos.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hden_pos : 0 < (Real.log (X : ℝ)) ^ A := Real.rpow_pos_of_pos hlogX_pos A
  by_cases hX3 : 3 ≤ X
  · have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
      have hexp1 : Real.exp 1 ≤ (X : ℝ) := by
        have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have h2 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
        exact h1.le.trans h2
      have h := Real.log_le_log (Real.exp_pos 1) hexp1
      rwa [Real.log_exp] at h
    let me0 : RIdx K7 := (0, fun _ => false)
    have hmode0 : ∀ y : Arch K7, modeR χ me0 y = 1 := fun y => by
      have hcl : posCharLin χ (posLogCoord y) = 0 := by
        unfold posCharLin
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hu (posUnit i)]
        simp [unitPhase]
      simp [me0, modeR, sgnChar_false, radModeR, hcl, fourierWave, circleE_zero]
    have hmc : ModeCompatR χ me0 := fun u => by
      rw [hu u, hmode0, mul_one]
    have hsum_eq : (∑ z ∈ kPrimaryBall X, (CMGold.wt z : ℂ) * CMGold.qCharEval χ z) =
        ∑ I ∈ CMGold.idealBall K7 X,
          boxCross7 (dedekindZeta_residue K7)⁻¹ χ I * modeR χ me0 (CMGold.emb (CMGold.gen I)) := by
      rw [sum_kPrimaryBall_eq_sum_idealBall]
      refine Finset.sum_congr rfl fun I _ => ?_
      obtain ⟨u, hu_eq⟩ := CMGold.spanI_eq_iff_exists_unit.mp (spanI_idealRep I)
      rw [hmode0, mul_one, boxCross7, ite_eq_right hχ, sub_zero, CMGold.wt, spanI_idealRep,
        hu_eq, CMGold.qCharEval_mul, hu u, mul_one]
    rw [hsum_eq]
    have hm := hmode hd χ me0 hmc X hX
    have hfreq0 : ‖fun i : Fin (NumberField.Units.rank K7) => ((me0.1 i : ℤ) : ℝ)‖ = 0 := by
      have hfn : (fun i : Fin (NumberField.Units.rank K7) => ((me0.1 i : ℤ) : ℝ)) = 0 := by
        funext i; simp [me0]
      rw [hfn, norm_zero]
    rw [hfreq0, add_zero] at hm
    have hB_le : B ≤ (b_nat : ℝ) :=
      (Nat.le_ceil B).trans (by exact_mod_cast Nat.le_succ _)
    have hd_pow : ((CMGold.nrm d : ℝ) + 2) ^ k ≤ (3 : ℝ) ^ k * (Real.log (X : ℝ)) ^ (k * b_nat) := by
      have h1 : (CMGold.nrm d : ℝ) ≤ (Real.log (X : ℝ)) ^ b_nat := by
        refine hd_le.trans ?_
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hlogX_ge1 hB_le
      have h2 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ b_nat := one_le_pow₀ hlogX_ge1
      have h3 : (CMGold.nrm d : ℝ) + 2 ≤ 3 * (Real.log (X : ℝ)) ^ b_nat := by linarith only [h1, h2]
      calc ((CMGold.nrm d : ℝ) + 2) ^ k
          ≤ (3 * (Real.log (X : ℝ)) ^ b_nat) ^ k := pow_le_pow_left₀ (by positivity) h3 k
        _ = (3 : ℝ) ^ k * ((Real.log (X : ℝ)) ^ b_nat) ^ k := mul_pow _ _ _
        _ = (3 : ℝ) ^ k * (Real.log (X : ℝ)) ^ (k * b_nat) := by
            rw [← pow_mul, mul_comm b_nat k]
    have hA_le : A ≤ (a_nat : ℝ) :=
      (Nat.le_ceil A).trans (by exact_mod_cast Nat.le_succ _)
    have hlog_den : (Real.log (X : ℝ)) ^ (k * b_nat) * (Real.log (X : ℝ)) ^ A ≤
        (Real.log (X : ℝ)) ^ B_mode := by
      have h1 : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ a_nat := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hlogX_ge1 hA_le
      calc (Real.log (X : ℝ)) ^ (k * b_nat) * (Real.log (X : ℝ)) ^ A
          ≤ (Real.log (X : ℝ)) ^ (k * b_nat) * (Real.log (X : ℝ)) ^ a_nat :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Real.log (X : ℝ)) ^ B_mode := by dsimp [B_mode]; rw [← pow_add]
    have hstep : C_m * ((CMGold.nrm d : ℝ) + 2) ^ k * (X : ℝ) / (Real.log (X : ℝ)) ^ B_mode ≤
        C_large * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      calc C_m * ((CMGold.nrm d : ℝ) + 2) ^ k * (X : ℝ) / (Real.log (X : ℝ)) ^ B_mode
          ≤ (C_m * ((3 : ℝ) ^ k * (Real.log (X : ℝ)) ^ (k * b_nat)) * (X : ℝ)) /
              ((Real.log (X : ℝ)) ^ (k * b_nat) * (Real.log (X : ℝ)) ^ A) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_pow hCm_pos.le) hX_pos.le)
              (by positivity) hlog_den
        _ = C_large * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
            have hpow_ne : (Real.log (X : ℝ)) ^ (k * b_nat) ≠ 0 := (pow_pos hlogX_pos _).ne'
            dsimp [C_large]
            field_simp [hpow_ne, hden_pos.ne']
    exact (hm.trans hstep).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C_small C_large) hX_pos.le) hden_pos.le)
  · have hX_eq2 : X = 2 := by omega
    subst hX_eq2
    have hsum_le : ‖∑ z ∈ kPrimaryBall 2, (CMGold.wt z : ℂ) * CMGold.qCharEval χ z‖ ≤
        2 * kBallConst * Real.log 2 := by
      calc ‖∑ z ∈ kPrimaryBall 2, (CMGold.wt z : ℂ) * CMGold.qCharEval χ z‖
          ≤ ∑ z ∈ kPrimaryBall 2, ‖(CMGold.wt z : ℂ) * CMGold.qCharEval χ z‖ := norm_sum_le _ _
        _ ≤ ∑ _z ∈ kPrimaryBall 2, Real.log 2 := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hw_nn : 0 ≤ CMGold.wt z := CMGold.vm_nonneg _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nn]
            refine (mul_le_of_le_one_right hw_nn (CMGold.norm_qCharEval_le_one hd χ z)).trans ?_
            rcases mem_kPrimaryBall.mp hz with ⟨hzp, hz2⟩
            have hz_pos : (0 : ℝ) < (CMGold.nrm z : ℝ) := by
              exact_mod_cast (nrm_pos_iff z).2 (isPrimary_ne_zero hzp)
            have h1 : CMGold.wt z ≤ Real.log (CMGold.nrm z : ℝ) := by
              unfold CMGold.wt
              exact (CMGold.vm_le_log_absNorm _).trans_eq (by rw [CMGold.absNorm_spanI])
            exact h1.trans (Real.log_le_log hz_pos (by exact_mod_cast hz2))
        _ = ((kPrimaryBall 2).card : ℝ) * Real.log 2 := by simp
        _ ≤ (kBallConst * (2 : ℝ)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right (card_kPrimaryBall_le 2) hlog2_pos.le
        _ = 2 * kBallConst * Real.log 2 := by ring
    have hsmall_le : 2 * kBallConst * Real.log 2 ≤
        C_small * ((2 : ℕ) : ℝ) / (Real.log ((2 : ℕ) : ℝ)) ^ A := by
      rw [Nat.cast_ofNat, le_div_iff₀ (Real.rpow_pos_of_pos hlog2_pos A)]
      dsimp [C_small]
      have hnn : 0 ≤ 2 * kBallConst * Real.log 2 * (Real.log 2) ^ A := by positivity
      linarith only [hnn]
    exact (hsum_le.trans hsmall_le).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C_small C_large) (by norm_num))
      (Real.rpow_pos_of_pos hlog2_pos A).le)

/-! ### Part 5: Prime-power bounds, prime-supported SW, and `boxW` / `rescaledBoxW` asymptotics -/

private lemma embBox_pwt_sub_wt_of_fiber_le {L U : InfinitePlace K7 → ℝ} {S c_hi : ℝ}
    (hS : 2 ≤ S) (hhi : 1 ≤ c_hi)
    (hLU : ∀ v, 0 < L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S)
    {M : ℕ} (hfiber : ∀ I : Ideal (𝓞 K7),
      ((embBox L U).filter (fun x => CMGold.spanI x = I)).card ≤ M) :
    ∑ x ∈ embBox L U, |CMGold.pwt x - CMGold.wt x| ≤
      ((M : ℝ) * kBallConst * c_hi ^ 2 * (12 * Real.log c_hi + 8) * (6 * Real.log c_hi + 3)) *
        S ^ (3 / (2 : ℝ)) * (Real.log S) ^ 2 := by
  have hS_pos : 0 < S := by linarith only [hS]
  have hlogS_ge : (1 / 2 : ℝ) ≤ Real.log S := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact h2.trans (Real.log_le_log (by norm_num) hS)
  have _hlogS_pos : 0 < Real.log S := by linarith only [hlogS_ge]
  have _hlogc_nn : 0 ≤ Real.log c_hi := Real.log_nonneg hhi
  have _hkb_pos := kBallConst_pos
  let Y : ℕ := ⌊(c_hi * S) ^ 3⌋₊
  have hY_le : (Y : ℝ) ≤ (c_hi * S) ^ 3 := Nat.floor_le (by positivity)
  have hn_le_r : ∀ x ∈ embBox L U, (CMGold.nrm x : ℝ) ≤ (c_hi * S) ^ 3 := fun x hx => by
    refine (embBox_nrm_bounds (fun v => (hLU v).1) hx).2.trans ?_
    calc (∏ v : InfinitePlace K7, U v)
        ≤ ∏ _v : InfinitePlace K7, (c_hi * S) :=
          Finset.prod_le_prod₀ (fun v _ => (embBox_pos (fun w => (hLU w).1) hx v).le.trans
            ((mem_embBox.1 hx) v).2) (fun v _ => (hLU v).2.2)
      _ = (c_hi * S) ^ 3 := by
          rw [Finset.prod_const, Finset.card_univ, card_inf_eq_deg, deg_K7]
  have hn_le_Y : ∀ x ∈ embBox L U, CMGold.nrm x ≤ Y := fun x hx =>
    Nat.le_floor (hn_le_r x hx)
  let s : Finset (𝓞 K7) := (embBox L U).filter (fun x => CMGold.pwt x ≠ CMGold.wt x)
  have hsum_s : ∑ x ∈ embBox L U, |CMGold.pwt x - CMGold.wt x| =
      ∑ x ∈ s, |CMGold.pwt x - CMGold.wt x| := by
    dsimp [s]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hne : CMGold.pwt x ≠ CMGold.wt x
    · rw [ite_eq_left hne]
    · push Not at hne
      rw [ite_eq_right (not_not.mpr hne), hne, sub_self, abs_zero]
  let T : Finset (Ideal (𝓞 K7)) :=
    ((CMGold.idealBall K7 Y.sqrt) ×ˢ Finset.range (Nat.log 2 Y + 1)).image (fun p => p.1 ^ p.2)
  have hmap : Set.MapsTo CMGold.spanI (s : Set (𝓞 K7)) (T : Set (Ideal (𝓞 K7))) := by
    intro x hx
    obtain ⟨hxB, hd⟩ := Finset.mem_filter.mp hx
    obtain ⟨P, k, _, _, hP, hk, he⟩ := CMGold.proper_power_of_pwt_ne_wt hd (hn_le_Y x hxB)
    exact Finset.mem_image.mpr ⟨(P, k), Finset.mem_product.mpr
      ⟨hP, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩, he⟩
  have hT_card : T.card ≤ (CMGold.idealBall K7 Y.sqrt).card * (Nat.log 2 Y + 1) :=
    Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range])
  have hs_card_nat : s.card ≤ ((CMGold.idealBall K7 Y.sqrt).card * (Nat.log 2 Y + 1)) * M := by
    calc s.card = ∑ I ∈ T, (s.filter fun x => CMGold.spanI x = I).card :=
          Finset.card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _I ∈ T, M := by
          refine Finset.sum_le_sum fun I _ => (Finset.card_le_card ?_).trans (hfiber I)
          intro x hx
          obtain ⟨hx', he⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx').1, he⟩
      _ = T.card * M := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ((CMGold.idealBall K7 Y.sqrt).card * (Nat.log 2 Y + 1)) * M :=
          Nat.mul_le_mul_right M hT_card
  have hball_le : ((CMGold.idealBall K7 Y.sqrt).card : ℝ) ≤
      kBallConst * (c_hi ^ 2 * S ^ (3 / (2 : ℝ))) := by
    have h1 : ((CMGold.idealBall K7 Y.sqrt).card : ℝ) ≤ kBallConst * (Y.sqrt : ℝ) := by
      rw [← card_kPrimaryBall Y.sqrt]
      exact card_kPrimaryBall_le Y.sqrt
    have h2 : (Y.sqrt : ℝ) ≤ Real.sqrt (Y : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity), sq]
      exact_mod_cast Nat.sqrt_le Y
    have hS32_sq : (S ^ (3 / (2 : ℝ))) ^ 2 = S ^ 3 := by
      rw [← Real.rpow_natCast (S ^ (3 / (2 : ℝ))) 2, ← Real.rpow_mul hS_pos.le,
        show (3 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h3 : Real.sqrt (Y : ℝ) ≤ c_hi ^ 2 * S ^ (3 / (2 : ℝ)) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, hY_le.trans ?_⟩
      have hc34 : c_hi ^ 3 ≤ c_hi ^ 4 := pow_le_pow_right₀ hhi (by norm_num)
      calc (c_hi * S) ^ 3 = c_hi ^ 3 * S ^ 3 := mul_pow _ _ _
        _ ≤ c_hi ^ 4 * S ^ 3 := mul_le_mul_of_nonneg_right hc34 (by positivity)
        _ = (c_hi ^ 2) ^ 2 * (S ^ (3 / (2 : ℝ))) ^ 2 := by rw [hS32_sq]; ring
        _ = (c_hi ^ 2 * S ^ (3 / (2 : ℝ))) ^ 2 := (mul_pow _ _ _).symm
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) kBallConst_pos.le)
  have hlogY_le : ((Nat.log 2 Y : ℝ) + 1) ≤ (12 * Real.log c_hi + 8) * Real.log S := by
    by_cases hY0 : Y = 0
    · rw [hY0]
      simp only [Nat.log_zero_right, Nat.cast_zero, zero_add]
      nlinarith [hlogS_ge, _hlogc_nn]
    · have hpow : (2 : ℝ) ^ Nat.log 2 Y ≤ (c_hi * S) ^ 3 :=
        (by exact_mod_cast Nat.pow_log_le_self 2 hY0 : (2 : ℝ) ^ Nat.log 2 Y ≤ (Y : ℝ)).trans hY_le
      have hl := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow,
        Real.log_mul (zero_lt_one.trans_le hhi).ne' hS_pos.ne'] at hl
      push_cast at hl
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hmul2 := mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg (Nat.log 2 Y))
      nlinarith [hl, hmul2, hlogS_ge, _hlogc_nn]
  have hterm_le : ∀ x ∈ s, |CMGold.pwt x - CMGold.wt x| ≤ (6 * Real.log c_hi + 3) * Real.log S :=
    fun x hx => by
      have hxB : x ∈ embBox L U := (Finset.mem_filter.mp hx).1
      have hx0 : x ≠ 0 := embBox_ne_zero (fun v => (hLU v).1) hxB
      have hn_pos : (0 : ℝ) < (CMGold.nrm x : ℝ) := by exact_mod_cast (nrm_pos_iff x).2 hx0
      have h1 := CMGold.abs_pwt_sub_wt x
      have h2 : Real.log (CMGold.nrm x : ℝ) ≤ 3 * (Real.log c_hi + Real.log S) := by
        refine (Real.log_le_log hn_pos (hn_le_r x hxB)).trans_eq ?_
        rw [Real.log_pow, Real.log_mul (zero_lt_one.trans_le hhi).ne' hS_pos.ne']
        ring
      nlinarith [h1, h2, hlogS_ge, _hlogc_nn]
  have hs_card_r : (s.card : ℝ) ≤
      (kBallConst * (c_hi ^ 2 * S ^ (3 / (2 : ℝ)))) *
        ((12 * Real.log c_hi + 8) * Real.log S) * (M : ℝ) := by
    have h1 : (s.card : ℝ) ≤
        (((CMGold.idealBall K7 Y.sqrt).card : ℝ) * ((Nat.log 2 Y : ℝ) + 1)) * (M : ℝ) := by
      exact_mod_cast hs_card_nat
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hball_le hlogY_le (by positivity) (by positivity)) (Nat.cast_nonneg M))
  rw [hsum_s]
  calc ∑ x ∈ s, |CMGold.pwt x - CMGold.wt x|
      ≤ ∑ _x ∈ s, (6 * Real.log c_hi + 3) * Real.log S := Finset.sum_le_sum hterm_le
    _ = (s.card : ℝ) * ((6 * Real.log c_hi + 3) * Real.log S) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((kBallConst * (c_hi ^ 2 * S ^ (3 / (2 : ℝ)))) *
          ((12 * Real.log c_hi + 8) * Real.log S) * (M : ℝ)) *
          ((6 * Real.log c_hi + 3) * Real.log S) :=
        mul_le_mul_of_nonneg_right hs_card_r (by positivity)
    _ = ((M : ℝ) * kBallConst * c_hi ^ 2 * (12 * Real.log c_hi + 8) * (6 * Real.log c_hi + 3)) *
          S ^ (3 / (2 : ℝ)) * (Real.log S) ^ 2 := by ring

/-- Proper prime-power discrepancy `∑ |pwt x - wt x| ≪ S^(3/2) * (log S)^2` on any 3D embedding box
with `0 < L v`, `U v < 2 * L v`, and `U v ≤ c_hi * S`. -/
theorem embBox_pwt_sub_wt_bound {c_hi : ℝ} (hhi : 1 ≤ c_hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : ℝ}, 2 ≤ S →
      ∀ {L U : InfinitePlace K7 → ℝ},
      (∀ v, 0 < L v ∧ L v ≤ U v ∧ U v < 2 * L v ∧ U v ≤ c_hi * S) →
        ∑ x ∈ embBox L U, |CMGold.pwt x - CMGold.wt x| ≤
          C * S ^ (3 / (2 : ℝ)) * (Real.log S) ^ 2 := by
  have _hlogc_nn : 0 ≤ Real.log c_hi := Real.log_nonneg hhi
  have _hkb_pos := kBallConst_pos
  let C : ℝ := 1 * kBallConst * c_hi ^ 2 * (12 * Real.log c_hi + 8) * (6 * Real.log c_hi + 3)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro S hS L U hLU
  have hinj := spanI_injOn_embBox (fun v => (hLU v).1) (fun v => (hLU v).2.2.1)
  have hfiber : ∀ I : Ideal (𝓞 K7),
      ((embBox L U).filter (fun x => CMGold.spanI x = I)).card ≤ 1 := fun I => by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨hxB, hxI⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyB, hyI⟩ := Finset.mem_filter.mp hy
    exact hinj hxB hyB (hxI.trans hyI.symm)
  simpa only [Nat.cast_one, C] using embBox_pwt_sub_wt_of_fiber_le hS hhi
    (fun v => ⟨(hLU v).1, (hLU v).2.1, (hLU v).2.2.2⟩) hfiber

private lemma embBox_pwt_sub_wt_balanced {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : ℝ}, 2 ≤ S →
      ∀ {L U : InfinitePlace K7 → ℝ},
      (∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S) →
        ∑ x ∈ embBox L U, |CMGold.pwt x - CMGold.wt x| ≤
          C * S ^ (3 / (2 : ℝ)) * (Real.log S) ^ 2 := by
  let U_fin := (CMGold.finite_bounded_units K7 (c_hi / c_lo)).toFinset
  let M : ℕ := max 1 U_fin.card
  have _hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
  have _hlogc_nn : 0 ≤ Real.log c_hi := Real.log_nonneg hhi
  have _hkb_pos := kBallConst_pos
  let C : ℝ := (M : ℝ) * kBallConst * c_hi ^ 2 * (12 * Real.log c_hi + 8) * (6 * Real.log c_hi + 3)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro S hS L U hLU
  have hS_pos : 0 < S := by linarith only [hS]
  have hLU_pos : ∀ v, 0 < L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S := fun v =>
    ⟨(mul_pos hlo hS_pos).trans_le (hLU v).1, (hLU v).2.1, (hLU v).2.2⟩
  have hfiber : ∀ I : Ideal (𝓞 K7),
      ((embBox L U).filter (fun x => CMGold.spanI x = I)).card ≤ M := fun I => by
    let F := (embBox L U).filter (fun x => CMGold.spanI x = I)
    by_cases hne : F.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      obtain ⟨hx0B, hx0I⟩ := Finset.mem_filter.mp hx0
      have hsub : F ⊆ U_fin.image (fun u : (𝓞 K7)ˣ => x0 * (u : 𝓞 K7)) := by
        intro x hx
        obtain ⟨hxB, hxI⟩ := Finset.mem_filter.mp hx
        obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (hx0I.trans hxI.symm)
        refine Finset.mem_image.mpr ⟨u, ?_, hu⟩
        rw [Set.Finite.mem_toFinset]
        intro v
        have hx0v_pos : 0 < realVal x0 v := embBox_pos (fun w => (hLU_pos w).1) hx0B v
        have hxv_pos : 0 < realVal x v := embBox_pos (fun w => (hLU_pos w).1) hxB v
        have huv_eq : realVal x v = realVal x0 v * realVal (u : 𝓞 K7) v := by
          rw [← hu, realVal_mul]
        have huv_pos : 0 < realVal (u : 𝓞 K7) v :=
          pos_of_mul_pos_right (huv_eq ▸ hxv_pos) hx0v_pos.le
        rw [norm_emb_eq_abs_realVal, abs_of_pos huv_pos]
        have h1 : realVal (u : 𝓞 K7) v = realVal x v / realVal x0 v := by
          rw [huv_eq, mul_div_cancel_left₀ _ hx0v_pos.ne']
        rw [h1]
        calc realVal x v / realVal x0 v
            ≤ (c_hi * S) / (c_lo * S) :=
              div_le_div₀ (by positivity) (((mem_embBox.1 hxB) v).2.trans (hLU v).2.2)
                (mul_pos hlo hS_pos) ((hLU v).1.trans ((mem_embBox.1 hx0B) v).1)
          _ = c_hi / c_lo := mul_div_mul_right c_hi c_lo hS_pos.ne'
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (le_max_right 1 _)
    · change F.card ≤ M
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le M
  exact embBox_pwt_sub_wt_of_fiber_le hS hhi hLU_pos hfiber

private lemma rpow_three_halves_log_sq_le_cube_div_log_rpow7 {S A : ℝ}
    (hS : 2 ≤ S) (hA : 0 < A) :
    S ^ (3 / (2 : ℝ)) * (Real.log S) ^ 2 ≤
      (((2 * ((⌈A⌉₊ + 3 : ℕ) : ℝ) / 3) ^ (⌈A⌉₊ + 3) + 1)) * S ^ 3 / (Real.log S) ^ A := by
  let m : ℕ := ⌈A⌉₊ + 3
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  let K : ℝ := (2 * (m : ℝ) / 3) ^ m + 1
  have hS1 : 1 ≤ S := by linarith only [hS]
  have hS_pos : 0 < S := zero_lt_one.trans_le hS1
  have hlog_pos : 0 < Real.log S :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le (Real.log_le_log (by norm_num) hS)
  have hden_pos : 0 < (Real.log S) ^ A := Real.rpow_pos_of_pos hlog_pos A
  have hprod_le : (Real.log S) ^ 2 * (Real.log S) ^ A ≤ K * S ^ (3 / (2 : ℝ)) := by
    by_cases hlog1 : 1 ≤ Real.log S
    · have hAm : A ≤ ((⌈A⌉₊ + 1 : ℕ) : ℝ) :=
        (Nat.le_ceil A).trans (by exact_mod_cast Nat.le_succ _)
      have hpowA : (Real.log S) ^ A ≤ (Real.log S) ^ (⌈A⌉₊ + 1) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hlog1 hAm
      have h1 : (Real.log S) ^ 2 * (Real.log S) ^ A ≤ (Real.log S) ^ m := by
        calc (Real.log S) ^ 2 * (Real.log S) ^ A
            ≤ (Real.log S) ^ 2 * (Real.log S) ^ (⌈A⌉₊ + 1) :=
              mul_le_mul_of_nonneg_left hpowA (sq_nonneg _)
          _ = (Real.log S) ^ m := by
              rw [← pow_add]; congr 1; dsimp [m]; omega
      have h2 := log_pow_le_rpow7 hS1 (by norm_num : (0 : ℝ) < 3 / 2) m hm1
      rw [show (m : ℝ) / (3 / (2 : ℝ)) = 2 * (m : ℝ) / 3 by ring] at h2
      have h3 : (2 * (m : ℝ) / 3) ^ m ≤ K := by dsimp [K]; linarith only
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    · push Not at hlog1
      have hsq_le1 : (Real.log S) ^ 2 ≤ 1 := by nlinarith [hlog_pos, hlog1]
      have hpow_le1 : (Real.log S) ^ A ≤ 1 := by
        have h0 := Real.rpow_le_rpow hlog_pos.le hlog1.le hA.le
        rwa [Real.one_rpow] at h0
      have h1 : (Real.log S) ^ 2 * (Real.log S) ^ A ≤ 1 :=
        (mul_le_of_le_one_right (sq_nonneg _) hpow_le1).trans hsq_le1
      have hK1 : 1 ≤ K := by
        dsimp [K]
        have : 0 ≤ (2 * (m : ℝ) / 3) ^ m := by positivity
        linarith only [this]
      have hS32_1 : 1 ≤ S ^ (3 / (2 : ℝ)) := Real.one_le_rpow hS1 (by norm_num)
      exact h1.trans (one_le_mul_of_one_le_of_one_le hK1 hS32_1)
  have hS32_mul : S ^ (3 / (2 : ℝ)) * S ^ (3 / (2 : ℝ)) = S ^ 3 := by
    rw [← Real.rpow_add hS_pos, show (3 / (2 : ℝ)) + (3 / (2 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  rw [le_div_iff₀ hden_pos]
  calc S ^ (3 / (2 : ℝ)) * (Real.log S) ^ 2 * (Real.log S) ^ A
      = S ^ (3 / (2 : ℝ)) * ((Real.log S) ^ 2 * (Real.log S) ^ A) := by ring
    _ ≤ S ^ (3 / (2 : ℝ)) * (K * S ^ (3 / (2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = K * (S ^ (3 / (2 : ℝ)) * S ^ (3 / (2 : ℝ))) := by ring
    _ = K * S ^ 3 := by rw [hS32_mul]

/-- Prime-supported (`CMGold.pwt`) Siegel-Walfisz bound on any balanced 3D `embBox L U`. -/
theorem embBox_sw_pwt_nonprincipal {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : ℝ}, 2 ≤ S →
      ∀ {L U : InfinitePlace K7 → ℝ},
      (∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S) →
      ∀ {d : 𝓞 K7}, d ≠ 0 → (CMGold.nrm d : ℝ) ≤ (Real.log S) ^ B →
      ∀ χ : CMGold.QChar d, χ ≠ 1 →
        ‖∑ x ∈ embBox L U, (CMGold.pwt x : ℂ) * CMGold.qCharEval χ x‖ ≤
          C * S ^ 3 / (Real.log S) ^ A := by
  obtain ⟨C1, hC1, hsw⟩ := embBox_sw_nonprincipal hlo hhi A B hA hB
  obtain ⟨Cp, hCp, hpwt⟩ := embBox_pwt_sub_wt_balanced hlo hhi
  let K_pow : ℝ := (2 * ((⌈A⌉₊ + 3 : ℕ) : ℝ) / 3) ^ (⌈A⌉₊ + 3) + 1
  have hK_pos : 0 < K_pow := by dsimp [K_pow]; positivity
  refine ⟨C1 + Cp * K_pow, add_pos hC1 (mul_pos hCp hK_pos), ?_⟩
  intro S hS L U hLU d hd hd_le χ hχ
  have hdiff : ‖(∑ x ∈ embBox L U, (CMGold.pwt x : ℂ) * CMGold.qCharEval χ x) -
      (∑ x ∈ embBox L U, (CMGold.wt x : ℂ) * CMGold.qCharEval χ x)‖ ≤
      Cp * K_pow * S ^ 3 / (Real.log S) ^ A := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ x ∈ embBox L U,
            ((CMGold.pwt x : ℂ) * CMGold.qCharEval χ x - (CMGold.wt x : ℂ) * CMGold.qCharEval χ x)‖
        ≤ ∑ x ∈ embBox L U,
            ‖(CMGold.pwt x : ℂ) * CMGold.qCharEval χ x - (CMGold.wt x : ℂ) * CMGold.qCharEval χ x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x ∈ embBox L U, |CMGold.pwt x - CMGold.wt x| := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (CMGold.norm_qCharEval_le_one hd χ x)
      _ ≤ Cp * S ^ (3 / (2 : ℝ)) * (Real.log S) ^ 2 := hpwt hS hLU
      _ = Cp * (S ^ (3 / (2 : ℝ)) * (Real.log S) ^ 2) := by ring
      _ ≤ Cp * (K_pow * S ^ 3 / (Real.log S) ^ A) :=
          mul_le_mul_of_nonneg_left (rpow_three_halves_log_sq_le_cube_div_log_rpow7 hS hA) hCp.le
      _ = Cp * K_pow * S ^ 3 / (Real.log S) ^ A := by ring
  have htri := norm_le_norm_sub_add
    (∑ x ∈ embBox L U, (CMGold.pwt x : ℂ) * CMGold.qCharEval χ x)
    (∑ x ∈ embBox L U, (CMGold.wt x : ℂ) * CMGold.qCharEval χ x)
  calc ‖∑ x ∈ embBox L U, (CMGold.pwt x : ℂ) * CMGold.qCharEval χ x‖
      ≤ Cp * K_pow * S ^ 3 / (Real.log S) ^ A + C1 * S ^ 3 / (Real.log S) ^ A :=
        htri.trans (add_le_add hdiff (hsw hS hLU hd hd_le χ hχ))
    _ = (C1 + Cp * K_pow) * S ^ 3 / (Real.log S) ^ A := by ring

/-- Prime-supported (`CMGold.pwt`) Siegel-Walfisz bound on any half-open `subEmbBox L U closedHi`. -/
theorem subEmbBox_sw_pwt_nonprincipal {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : ℝ}, 2 ≤ S →
      ∀ {L U : InfinitePlace K7 → ℝ} (closedHi : InfinitePlace K7 → Bool),
      (∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S) →
      ∀ {d : 𝓞 K7}, d ≠ 0 → (CMGold.nrm d : ℝ) ≤ (Real.log S) ^ B →
      ∀ χ : CMGold.QChar d, χ ≠ 1 →
        ‖∑ x ∈ subEmbBox L U closedHi, (CMGold.pwt x : ℂ) * CMGold.qCharEval χ x‖ ≤
          C * S ^ 3 / (Real.log S) ^ A := by
  obtain ⟨C1, hC1, hsw⟩ := subEmbBox_sw_nonprincipal hlo hhi A B hA hB
  obtain ⟨Cp, hCp, hpwt⟩ := embBox_pwt_sub_wt_balanced hlo hhi
  let K_pow : ℝ := (2 * ((⌈A⌉₊ + 3 : ℕ) : ℝ) / 3) ^ (⌈A⌉₊ + 3) + 1
  have hK_pos : 0 < K_pow := by dsimp [K_pow]; positivity
  refine ⟨C1 + Cp * K_pow, add_pos hC1 (mul_pos hCp hK_pos), ?_⟩
  intro S hS L U closedHi hLU d hd hd_le χ hχ
  have hdiff : ‖(∑ x ∈ subEmbBox L U closedHi, (CMGold.pwt x : ℂ) * CMGold.qCharEval χ x) -
      (∑ x ∈ subEmbBox L U closedHi, (CMGold.wt x : ℂ) * CMGold.qCharEval χ x)‖ ≤
      Cp * K_pow * S ^ 3 / (Real.log S) ^ A := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ x ∈ subEmbBox L U closedHi,
            ((CMGold.pwt x : ℂ) * CMGold.qCharEval χ x - (CMGold.wt x : ℂ) * CMGold.qCharEval χ x)‖
        ≤ ∑ x ∈ subEmbBox L U closedHi,
            ‖(CMGold.pwt x : ℂ) * CMGold.qCharEval χ x - (CMGold.wt x : ℂ) * CMGold.qCharEval χ x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x ∈ subEmbBox L U closedHi, |CMGold.pwt x - CMGold.wt x| := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (CMGold.norm_qCharEval_le_one hd χ x)
      _ ≤ ∑ x ∈ embBox L U, |CMGold.pwt x - CMGold.wt x| :=
          Finset.sum_le_sum_of_subset_of_nonneg (subEmbBox_subset_embBox L U closedHi)
            (fun _ _ _ => abs_nonneg _)
      _ ≤ Cp * S ^ (3 / (2 : ℝ)) * (Real.log S) ^ 2 := hpwt hS hLU
      _ = Cp * (S ^ (3 / (2 : ℝ)) * (Real.log S) ^ 2) := by ring
      _ ≤ Cp * (K_pow * S ^ 3 / (Real.log S) ^ A) :=
          mul_le_mul_of_nonneg_left (rpow_three_halves_log_sq_le_cube_div_log_rpow7 hS hA) hCp.le
      _ = Cp * K_pow * S ^ 3 / (Real.log S) ^ A := by ring
  have htri := norm_le_norm_sub_add
    (∑ x ∈ subEmbBox L U closedHi, (CMGold.pwt x : ℂ) * CMGold.qCharEval χ x)
    (∑ x ∈ subEmbBox L U closedHi, (CMGold.wt x : ℂ) * CMGold.qCharEval χ x)
  calc ‖∑ x ∈ subEmbBox L U closedHi, (CMGold.pwt x : ℂ) * CMGold.qCharEval χ x‖
      ≤ Cp * K_pow * S ^ 3 / (Real.log S) ^ A + C1 * S ^ 3 / (Real.log S) ^ A :=
        htri.trans (add_le_add hdiff (hsw hS closedHi hLU hd hd_le χ hχ))
    _ = (C1 + Cp * K_pow) * S ^ 3 / (Real.log S) ^ A := by ring

set_option maxHeartbeats 400000 in
/-- Unweighted prime asymptotic on `rescaledBoxW w d` for any balanced totally-positive `w`
and any totally-positive archimedeanly balanced `d`. -/
theorem rescaledBoxW_prime_asymp {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w d : 𝓞 K7}, IsBalancedTP w →
      (∀ v, 0 < realVal d v) →
      (∀ v, c_lo * (CMGold.nrm d : ℝ) ^ (1 / (3 : ℝ)) ≤ realVal d v ∧
        realVal d v ≤ c_hi * (CMGold.nrm d : ℝ) ^ (1 / (3 : ℝ))) →
      2 ≤ (CMGold.nrm w : ℝ) / (CMGold.nrm d : ℝ) →
      |((rescaledBoxWPrimes w d).card : ℝ) -
        boxWMain w / ((CMGold.nrm d : ℝ) * Real.log ((CMGold.nrm w : ℝ) / (CMGold.nrm d : ℝ)))| ≤
        C * ((CMGold.nrm w : ℝ) / (CMGold.nrm d : ℝ)) /
          (Real.log ((CMGold.nrm w : ℝ) / (CMGold.nrm d : ℝ))) ^ 2 := by
  have _hcmin := cmin7_pos
  have _hcmax := cmax7_pos
  have _hκ := κ7_pos
  let b_lo : ℝ := (4999 / 10000 : ℝ) * cmin7 / c_hi
  let b_hi : ℝ := max 1 ((5001 / 10000 : ℝ) * cmax7 / c_lo)
  have hb_lo : 0 < b_lo := by dsimp [b_lo]; positivity
  have hb_hi : 1 ≤ b_hi := le_max_left _ _
  obtain ⟨C_pnt, hC_pnt, hpnt⟩ := embBox_pnt_vm hb_lo hb_hi 1 zero_lt_one
  obtain ⟨C_pow, hC_pow, hpow⟩ := embBox_pwt_sub_wt_bound hb_hi
  let C_12 : ℝ := 3 * C_pnt + 24 * C_pow
  let C_pcard : ℝ := max (2 * ((κ7 / 7) * (2 / 10000 : ℝ) ^ 3 + C_12))
    (8 * (1 + 500 * (1 + b_hi ^ 2)))
  let C_large : ℝ := 4 * C_pcard + C_12
  let C_small : ℝ := (κ7 / 7) * (2 / 10000 : ℝ) ^ 3 * Real.log 8 + 1
  have _hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hC_small_pos : 0 < C_small := by dsimp [C_small]; positivity
  refine ⟨max C_small C_large, hC_small_pos.trans_le (le_max_left _ _), ?_⟩
  intro w d hw hd_pos hd_bal hY
  set Y : ℝ := (CMGold.nrm w : ℝ) / (CMGold.nrm d : ℝ)
  have hY_pos : 0 < Y := by linarith only [hY]
  have hlogY_pos : 0 < Real.log Y :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le (Real.log_le_log (by norm_num) hY)
  have hd_ne : d ≠ 0 := by
    intro h0; subst h0
    obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
    have := hd_pos v0; simp at this
  have hw_ne : w ≠ 0 := by
    intro h0; subst h0
    obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
    have := hw.1 v0; simp at this
  have hnrm_d_pos : (0 : ℝ) < (CMGold.nrm d : ℝ) := by exact_mod_cast (nrm_pos_iff d).2 hd_ne
  have hnrm_w_pos : (0 : ℝ) < (CMGold.nrm w : ℝ) := by exact_mod_cast (nrm_pos_iff w).2 hw_ne
  have hLd_pos : ∀ v, 0 < boxWLo w v / realVal d v := fun v =>
    div_pos (by unfold boxWLo; exact mul_pos (by norm_num) (hw.1 v)) (hd_pos v)
  have hprod_lo : ∏ v : InfinitePlace K7, (boxWLo w v / realVal d v) =
      (4999 / 10000 : ℝ) ^ 3 * Y := by
    rw [Finset.prod_div_distrib, prod_realVal_of_pos hd_pos]
    unfold boxWLo
    rw [Finset.prod_mul_distrib, prod_realVal_of_pos hw.1, Finset.prod_const,
      Finset.card_univ, card_inf_eq_deg, deg_K7]
    dsimp [Y]; ring
  have hprod_hi : ∏ v : InfinitePlace K7, (boxWHi w v / realVal d v) =
      (5001 / 10000 : ℝ) ^ 3 * Y := by
    rw [Finset.prod_div_distrib, prod_realVal_of_pos hd_pos]
    unfold boxWHi
    rw [Finset.prod_mul_distrib, prod_realVal_of_pos hw.1, Finset.prod_const,
      Finset.card_univ, card_inf_eq_deg, deg_K7]
    dsimp [Y]; ring
  by_cases hY8 : 8 ≤ Y
  · -- Main regime: 8 ≤ Y, so S = Y^(1/3) ≥ 2
    let S : ℝ := Y ^ (1 / (3 : ℝ))
    have hS3 : S ^ 3 = Y := by
      dsimp [S]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hY_pos.le,
        show (1 / (3 : ℝ)) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hS : 2 ≤ S := by
      have h28 : (2 : ℝ) = (8 : ℝ) ^ (1 / (3 : ℝ)) := by
        have h8 : (8 : ℝ) = (2 : ℝ) ^ ((3 : ℕ) : ℝ) := by norm_num
        rw [h8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rw [h28]; exact Real.rpow_le_rpow (by norm_num) hY8 (by norm_num)
    have hS_pos : 0 < S := by linarith only [hS]
    have hlogS_pos : 0 < Real.log S :=
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le (Real.log_le_log (by norm_num) hS)
    have hlogY_eq : Real.log Y = 3 * Real.log S := by
      rw [← hS3, Real.log_pow]; norm_num
    have hS_div : S = (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) / (CMGold.nrm d : ℝ) ^ (1 / (3 : ℝ)) :=
      Real.div_rpow hnrm_w_pos.le hnrm_d_pos.le (1 / (3 : ℝ))
    have hLU_bal : ∀ v, b_lo * S ≤ boxWLo w v / realVal d v ∧
        boxWLo w v / realVal d v ≤ boxWHi w v / realVal d v ∧
        boxWHi w v / realVal d v ≤ b_hi * S := fun v => by
      refine ⟨?_, ?_, ?_⟩
      · rw [hS_div]
        dsimp [b_lo, boxWLo]
        rw [show (4999 / 10000 : ℝ) * cmin7 / c_hi *
              ((CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) / (CMGold.nrm d : ℝ) ^ (1 / (3 : ℝ))) =
            ((4999 / 10000 : ℝ) * (cmin7 * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)))) /
              (c_hi * (CMGold.nrm d : ℝ) ^ (1 / (3 : ℝ))) by ring]
        exact div_le_div₀ (mul_pos (by norm_num) (hw.1 v)).le
          (mul_le_mul_of_nonneg_left (hw.2 v).1 (by norm_num))
          (hd_pos v) (hd_bal v).2
      · exact div_le_div_of_nonneg_right
          (by unfold boxWLo boxWHi; linarith [hw.1 v]) (hd_pos v).le
      · have hb_ge : (5001 / 10000 : ℝ) * cmax7 / c_lo ≤ b_hi := le_max_right _ _
        refine ( ?_ : boxWHi w v / realVal d v ≤
          ((5001 / 10000 : ℝ) * cmax7 / c_lo) * S).trans
          (mul_le_mul_of_nonneg_right hb_ge hS_pos.le)
        rw [hS_div]
        unfold boxWHi
        rw [show (5001 / 10000 : ℝ) * cmax7 / c_lo *
              ((CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) / (CMGold.nrm d : ℝ) ^ (1 / (3 : ℝ))) =
            ((5001 / 10000 : ℝ) * (cmax7 * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)))) /
              (c_lo * (CMGold.nrm d : ℝ) ^ (1 / (3 : ℝ))) by ring]
        exact div_le_div₀
          (mul_nonneg (by norm_num) (mul_nonneg _hcmax.le (Real.rpow_nonneg hnrm_w_pos.le _)))
          (mul_le_mul_of_nonneg_left (hw.2 v).2 (by norm_num))
          (mul_pos hlo (Real.rpow_pos_of_pos hnrm_d_pos _)) (hd_bal v).1
    have hLU_2 : ∀ v, 0 < boxWLo w v / realVal d v ∧
        boxWLo w v / realVal d v ≤ boxWHi w v / realVal d v ∧
        boxWHi w v / realVal d v < 2 * (boxWLo w v / realVal d v) ∧
        boxWHi w v / realVal d v ≤ b_hi * S := fun v =>
      ⟨hLd_pos v, (hLU_bal v).2.1, by
        rw [show 2 * (boxWLo w v / realVal d v) = (2 * boxWLo w v) / realVal d v by ring]
        exact div_lt_div_of_pos_right (by unfold boxWLo boxWHi; linarith [hw.1 v]) (hd_pos v),
        (hLU_bal v).2.2⟩
    have hvol_eq : (κ7 / 7) * ∏ v : InfinitePlace K7,
          (boxWHi w v / realVal d v - boxWLo w v / realVal d v) =
        boxWMain w / (CMGold.nrm d : ℝ) := by
      have hsub : ∀ v, boxWHi w v / realVal d v - boxWLo w v / realVal d v =
          (boxWHi w v - boxWLo w v) / realVal d v := fun v => by
        field_simp [(hd_pos v).ne']
      simp_rw [hsub]
      rw [Finset.prod_div_distrib, prod_boxW_width hw.1, prod_realVal_of_pos hd_pos]
      unfold boxWMain; ring
    have h1_pnt := hpnt hS hLU_bal
    change |(∑ x ∈ rescaledBoxW w d, CMGold.wt x) - _| ≤ _ at h1_pnt
    rw [hvol_eq, Real.rpow_one, hS3] at h1_pnt
    have h1_pnt' : |(∑ x ∈ rescaledBoxW w d, CMGold.wt x) - boxWMain w / (CMGold.nrm d : ℝ)| ≤
        3 * C_pnt * Y / Real.log Y := by
      refine h1_pnt.trans_eq ?_
      rw [hlogY_eq]; field_simp [hlogS_pos.ne']
    have h2_pow := hpow hS hLU_2
    change ∑ x ∈ rescaledBoxW w d, |CMGold.pwt x - CMGold.wt x| ≤ _ at h2_pow
    have hpow_32 : S ^ (3 / (2 : ℝ)) * (Real.log S) ^ 2 ≤ 24 * Y / Real.log Y := by
      have hlog3 : (Real.log S) ^ 3 ≤ 8 * S ^ (3 / (2 : ℝ)) := by
        by_cases hlog1 : 1 ≤ Real.log S
        · have hl := log_pow_le_rpow7 (by linarith only [hS] : 1 ≤ S)
            (by norm_num : (0 : ℝ) < 3 / 2) 3 (by norm_num)
          simpa only [show ((3 : ℕ) : ℝ) / (3 / (2 : ℝ)) = 2 by norm_num,
            show (2 : ℝ) ^ 3 = 8 by norm_num] using hl
        · push Not at hlog1
          have hlt1 : (Real.log S) ^ 3 ≤ 1 := by nlinarith [hlogS_pos, hlog1, sq_nonneg (Real.log S)]
          have hge1 : 1 ≤ S ^ (3 / (2 : ℝ)) :=
            Real.one_le_rpow (by linarith only [hS]) (by norm_num)
          linarith only [hlt1, hge1]
      have hS32_mul : S ^ (3 / (2 : ℝ)) * S ^ (3 / (2 : ℝ)) = Y := by
        rw [← Real.rpow_add hS_pos, show (3 / (2 : ℝ)) + (3 / (2 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, hS3]
      rw [hlogY_eq, le_div_iff₀ (by positivity)]
      calc S ^ (3 / (2 : ℝ)) * (Real.log S) ^ 2 * (3 * Real.log S)
          = 3 * (S ^ (3 / (2 : ℝ)) * (Real.log S) ^ 3) := by ring
        _ ≤ 3 * (S ^ (3 / (2 : ℝ)) * (8 * S ^ (3 / (2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog3 (by positivity)) (by norm_num)
        _ = 24 * (S ^ (3 / (2 : ℝ)) * S ^ (3 / (2 : ℝ))) := by ring
        _ = 24 * Y := by rw [hS32_mul]
    have h12 : |(∑ x ∈ rescaledBoxW w d, CMGold.pwt x) - boxWMain w / (CMGold.nrm d : ℝ)| ≤
        C_12 * Y / Real.log Y := by
      have hdiff_pwt : |(∑ x ∈ rescaledBoxW w d, CMGold.pwt x) -
          (∑ x ∈ rescaledBoxW w d, CMGold.wt x)| ≤ 24 * C_pow * Y / Real.log Y := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ x ∈ rescaledBoxW w d, (CMGold.pwt x - CMGold.wt x)|
            ≤ ∑ x ∈ rescaledBoxW w d, |CMGold.pwt x - CMGold.wt x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ C_pow * (S ^ (3 / (2 : ℝ)) * (Real.log S) ^ 2) := by
              linarith only [h2_pow]
          _ ≤ C_pow * (24 * Y / Real.log Y) := mul_le_mul_of_nonneg_left hpow_32 hC_pow.le
          _ = 24 * C_pow * Y / Real.log Y := by ring
      have htri : |(∑ x ∈ rescaledBoxW w d, CMGold.pwt x) - boxWMain w / (CMGold.nrm d : ℝ)| ≤
          |(∑ x ∈ rescaledBoxW w d, CMGold.pwt x) - (∑ x ∈ rescaledBoxW w d, CMGold.wt x)| +
            |(∑ x ∈ rescaledBoxW w d, CMGold.wt x) - boxWMain w / (CMGold.nrm d : ℝ)| := by
        simpa only [sub_add_sub_cancel] using
          abs_add_le ((∑ x ∈ rescaledBoxW w d, CMGold.pwt x) - (∑ x ∈ rescaledBoxW w d, CMGold.wt x))
            ((∑ x ∈ rescaledBoxW w d, CMGold.wt x) - boxWMain w / (CMGold.nrm d : ℝ))
      calc |(∑ x ∈ rescaledBoxW w d, CMGold.pwt x) - boxWMain w / (CMGold.nrm d : ℝ)|
          ≤ 24 * C_pow * Y / Real.log Y + 3 * C_pnt * Y / Real.log Y :=
            htri.trans (add_le_add hdiff_pwt h1_pnt')
        _ = C_12 * Y / Real.log Y := by dsimp [C_12]; ring
    have hpwt_sum : ∑ x ∈ rescaledBoxW w d, CMGold.pwt x =
        ∑ p ∈ rescaledBoxWPrimes w d, Real.log (CMGold.nrm p : ℝ) := by
      unfold rescaledBoxWPrimes CMGold.pwt
      rw [Finset.sum_filter]
    -- Every prime p ∈ rescaledBoxWPrimes w d has |log N(p) - log Y| ≤ 4
    have hlog_p_diff : ∀ p ∈ rescaledBoxWPrimes w d,
        |Real.log (CMGold.nrm p : ℝ) - Real.log Y| ≤ 4 := fun p hp => by
      have hpB : p ∈ rescaledBoxW w d := (Finset.mem_filter.mp hp).1
      obtain ⟨hlo_n, hhi_n⟩ := embBox_nrm_bounds hLd_pos hpB
      rw [hprod_lo] at hlo_n
      rw [hprod_hi] at hhi_n
      have hl1 := Real.log_le_log (by positivity) hlo_n
      have hl2 := Real.log_le_log
        (lt_of_lt_of_le (by positivity) hlo_n) hhi_n
      rw [Real.log_mul (by norm_num) hY_pos.ne'] at hl1 hl2
      have h_lo_c : -4 ≤ Real.log ((4999 / 10000 : ℝ) ^ 3) := by
        have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp 1; linarith only [this]
        have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
          have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h4]
          calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp1 4
        have hexp_neg4 : Real.exp (-4) ≤ (4999 / 10000 : ℝ) ^ 3 := by
          rw [Real.exp_neg]
          have hinv : (Real.exp 4)⁻¹ ≤ (1 / 16 : ℝ) := by
            rw [ ← one_div]
            exact one_div_le_one_div_of_le (by norm_num) hexp4
          exact hinv.trans (by norm_num)
        have hl := Real.log_le_log (Real.exp_pos (-4)) hexp_neg4
        rwa [Real.log_exp] at hl
      have h_hi_c : Real.log ((5001 / 10000 : ℝ) ^ 3) ≤ 0 :=
        Real.log_nonpos (by norm_num) (by norm_num)
      rw [abs_le]
      exact ⟨by linarith only [hl1, h_lo_c], by linarith only [hl2, h_hi_c]⟩
    -- Bound ((rescaledBoxWPrimes w d).card : ℝ) ≤ C_pcard * Y / Real.log Y
    have hpcard_le : ((rescaledBoxWPrimes w d).card : ℝ) ≤ C_pcard * Y / Real.log Y := by
      by_cases hexp8 : Real.exp 8 ≤ Y
      · have hlogY_ge8 : 8 ≤ Real.log Y := by
          have h := Real.log_le_log (Real.exp_pos 8) hexp8
          rwa [Real.log_exp] at h
        have hsum_lo : ((1 / 2 : ℝ) * Real.log Y) * ((rescaledBoxWPrimes w d).card : ℝ) ≤
            ∑ p ∈ rescaledBoxWPrimes w d, Real.log (CMGold.nrm p : ℝ) := by
          calc ((1 / 2 : ℝ) * Real.log Y) * ((rescaledBoxWPrimes w d).card : ℝ)
              = ∑ _p ∈ rescaledBoxWPrimes w d, ((1 / 2 : ℝ) * Real.log Y) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ p ∈ rescaledBoxWPrimes w d, Real.log (CMGold.nrm p : ℝ) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hd4 := (abs_le.mp (hlog_p_diff p hp)).1
                linarith only [hd4, hlogY_ge8]
        have hsum_hi : ∑ p ∈ rescaledBoxWPrimes w d, Real.log (CMGold.nrm p : ℝ) ≤
            ((κ7 / 7) * (2 / 10000 : ℝ) ^ 3 + C_12) * Y := by
          rw [← hpwt_sum]
          have hmain_eq : boxWMain w / (CMGold.nrm d : ℝ) =
              (κ7 / 7) * (2 / 10000 : ℝ) ^ 3 * Y := by
            unfold boxWMain; dsimp [Y]; ring
          have h12_hi := (abs_le.mp h12).2
          rw [hmain_eq] at h12_hi
          have hdiv_le : C_12 * Y / Real.log Y ≤ C_12 * Y :=
            div_le_self (by dsimp [C_12]; positivity) (by linarith only [hlogY_ge8])
          linarith only [h12_hi, hdiv_le]
        have h1 : ((rescaledBoxWPrimes w d).card : ℝ) ≤
            2 * ((κ7 / 7) * (2 / 10000 : ℝ) ^ 3 + C_12) * Y / Real.log Y := by
          rw [le_div_iff₀ hlogY_pos]
          linarith only [hsum_lo, hsum_hi]
        exact h1.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hY_pos.le) hlogY_pos.le)
      · push Not at hexp8
        have hlogY_le8 : Real.log Y ≤ 8 := by
          have h := Real.log_le_log hY_pos hexp8.le
          rwa [Real.log_exp] at h
        have hLU_w : ∀ v, boxWLo w v / realVal d v ≤ boxWHi w v / realVal d v ∧
            boxWHi w v / realVal d v - boxWLo w v / realVal d v ≤ b_hi * S := fun v =>
          ⟨(hLU_bal v).2.1, by linarith only [hLd_pos v, (hLU_bal v).2.2]⟩
        have hcard_box := (abs_le.mp (card_embBox_approx (by positivity) hLU_w)).2
        change ((rescaledBoxW w d).card : ℝ) - _ ≤ _ at hcard_box
        have hvol_le : (∏ v : InfinitePlace K7,
            (boxWHi w v / realVal d v - boxWLo w v / realVal d v)) / 7 ≤ Y := by
          have hsub : ∀ v, boxWHi w v / realVal d v - boxWLo w v / realVal d v =
              (boxWHi w v - boxWLo w v) / realVal d v := fun v => by
            field_simp [(hd_pos v).ne']
          simp_rw [hsub]
          rw [Finset.prod_div_distrib, prod_boxW_width hw.1, prod_realVal_of_pos hd_pos]
          change ((2 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ)) / (CMGold.nrm d : ℝ) / 7 ≤ Y
          have : ((2 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ)) / (CMGold.nrm d : ℝ) / 7 =
              ((2 / 10000 : ℝ) ^ 3 / 7) * Y := by dsimp [Y]; ring
          rw [this]
          exact mul_le_of_le_one_left hY_pos.le (by norm_num)
        have hS2_le_Y : S ^ 2 ≤ Y := by
          rw [← hS3]
          have : S ^ 2 * 1 ≤ S ^ 2 * S :=
            mul_le_mul_of_nonneg_left (by linarith only [hS]) (sq_nonneg S)
          linarith only [this, show S ^ 2 * S = S ^ 3 by ring]
        have hbox_le : ((rescaledBoxW w d).card : ℝ) ≤ (1 + 500 * (1 + b_hi ^ 2)) * Y := by
          have h1 : 1 ≤ Y := by linarith only [hY8]
          have h2 : (b_hi * S) ^ 2 ≤ b_hi ^ 2 * Y := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hS2_le_Y (sq_nonneg b_hi)
          linarith only [hcard_box, hvol_le, h1, h2]
        have hp_le_box : ((rescaledBoxWPrimes w d).card : ℝ) ≤ ((rescaledBoxW w d).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le (rescaledBoxW w d) Prime
        have h1 : ((rescaledBoxWPrimes w d).card : ℝ) ≤
            8 * (1 + 500 * (1 + b_hi ^ 2)) * Y / Real.log Y := by
          rw [le_div_iff₀ hlogY_pos]
          calc ((rescaledBoxWPrimes w d).card : ℝ) * Real.log Y
              ≤ ((1 + 500 * (1 + b_hi ^ 2)) * Y) * 8 :=
                mul_le_mul (hp_le_box.trans hbox_le) hlogY_le8 hlogY_pos.le (by positivity)
            _ = 8 * (1 + 500 * (1 + b_hi ^ 2)) * Y := by ring
        exact h1.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hY_pos.le) hlogY_pos.le)
    -- Compare card * log Y with pwt sum and divide by log Y
    have hcard_log :
        |((rescaledBoxWPrimes w d).card : ℝ) * Real.log Y -
          ∑ x ∈ rescaledBoxW w d, CMGold.pwt x| ≤ 4 * C_pcard * Y / Real.log Y := by
      rw [hpwt_sum]
      have hrw : ((rescaledBoxWPrimes w d).card : ℝ) * Real.log Y -
            ∑ p ∈ rescaledBoxWPrimes w d, Real.log (CMGold.nrm p : ℝ) =
          ∑ p ∈ rescaledBoxWPrimes w d, (Real.log Y - Real.log (CMGold.nrm p : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hrw]
      calc |∑ p ∈ rescaledBoxWPrimes w d, (Real.log Y - Real.log (CMGold.nrm p : ℝ))|
          ≤ ∑ p ∈ rescaledBoxWPrimes w d, |Real.log Y - Real.log (CMGold.nrm p : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ rescaledBoxWPrimes w d, (4 : ℝ) :=
            Finset.sum_le_sum fun p hp => by
              rw [abs_sub_comm]; exact hlog_p_diff p hp
        _ = 4 * ((rescaledBoxWPrimes w d).card : ℝ) := by simp [mul_comm]
        _ ≤ 4 * (C_pcard * Y / Real.log Y) := mul_le_mul_of_nonneg_left hpcard_le (by norm_num)
        _ = 4 * C_pcard * Y / Real.log Y := by ring
    have hnum_err :
        |((rescaledBoxWPrimes w d).card : ℝ) * Real.log Y -
          boxWMain w / (CMGold.nrm d : ℝ)| ≤ C_large * Y / Real.log Y := by
      have htri :
          |((rescaledBoxWPrimes w d).card : ℝ) * Real.log Y - boxWMain w / (CMGold.nrm d : ℝ)| ≤
            |((rescaledBoxWPrimes w d).card : ℝ) * Real.log Y -
                ∑ x ∈ rescaledBoxW w d, CMGold.pwt x| +
              |(∑ x ∈ rescaledBoxW w d, CMGold.pwt x) - boxWMain w / (CMGold.nrm d : ℝ)| := by
        simpa only [sub_add_sub_cancel] using
          abs_add_le (((rescaledBoxWPrimes w d).card : ℝ) * Real.log Y -
              ∑ x ∈ rescaledBoxW w d, CMGold.pwt x)
            ((∑ x ∈ rescaledBoxW w d, CMGold.pwt x) - boxWMain w / (CMGold.nrm d : ℝ))
      calc _ ≤ 4 * C_pcard * Y / Real.log Y + C_12 * Y / Real.log Y :=
            htri.trans (add_le_add hcard_log h12)
        _ = C_large * Y / Real.log Y := by dsimp [C_large]; ring
    have hdiv_eq :
        |((rescaledBoxWPrimes w d).card : ℝ) -
          boxWMain w / ((CMGold.nrm d : ℝ) * Real.log Y)| =
        |((rescaledBoxWPrimes w d).card : ℝ) * Real.log Y -
          boxWMain w / (CMGold.nrm d : ℝ)| / Real.log Y := by
      have hinner :
          (((rescaledBoxWPrimes w d).card : ℝ) * Real.log Y -
            boxWMain w / (CMGold.nrm d : ℝ)) / Real.log Y =
          ((rescaledBoxWPrimes w d).card : ℝ) -
            boxWMain w / ((CMGold.nrm d : ℝ) * Real.log Y) := by
        rw [sub_div, mul_div_cancel_right₀ _ hlogY_pos.ne', div_div]
      rw [← hinner, abs_div, abs_of_pos hlogY_pos]
    rw [hdiv_eq]
    have htot :
        |((rescaledBoxWPrimes w d).card : ℝ) * Real.log Y -
          boxWMain w / (CMGold.nrm d : ℝ)| / Real.log Y ≤
        C_large * Y / (Real.log Y) ^ 2 := by
      calc _ ≤ (C_large * Y / Real.log Y) / Real.log Y :=
            div_le_div_of_nonneg_right hnum_err hlogY_pos.le
        _ = C_large * Y / (Real.log Y) ^ 2 := by rw [div_div, ← sq]
    exact htot.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C_small C_large) hY_pos.le) (sq_nonneg _))
  · -- Tiny regime: 2 ≤ Y < 8, where every element of rescaledBoxW w d has norm < 7, so 0 primes!
    push Not at hY8
    have hemp : rescaledBoxWPrimes w d = ∅ := by
      ext p
      simp only [rescaledBoxWPrimes, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hpB hpP
      have h7 : (7 : ℝ) ≤ (CMGold.nrm p : ℝ) := by exact_mod_cast nrm_prime_ge_seven hpP
      have hhi_n := (embBox_nrm_bounds hLd_pos hpB).2
      rw [hprod_hi] at hhi_n
      have hlt7 : (5001 / 10000 : ℝ) ^ 3 * Y < 7 := by nlinarith [hY8]
      linarith only [h7, hhi_n, hlt7]
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg]
    have hmain_eq : boxWMain w / ((CMGold.nrm d : ℝ) * Real.log Y) =
        (κ7 / 7) * (2 / 10000 : ℝ) ^ 3 * Y / Real.log Y := by
      unfold boxWMain; dsimp [Y]
      field_simp [hnrm_d_pos.ne', hlogY_pos.ne']
    rw [hmain_eq, abs_of_pos (by positivity)]
    have hlogY_le8 : Real.log Y ≤ Real.log 8 := Real.log_le_log hY_pos hY8.le
    have htot : (κ7 / 7) * (2 / 10000 : ℝ) ^ 3 * Y / Real.log Y ≤
        C_small * Y / (Real.log Y) ^ 2 := by
      rw [div_le_div_iff₀ hlogY_pos (sq_pos_of_pos hlogY_pos)]
      have h1 : (κ7 / 7) * (2 / 10000 : ℝ) ^ 3 * Y * (Real.log Y) ^ 2 =
          ((κ7 / 7) * (2 / 10000 : ℝ) ^ 3 * Real.log Y) * Y * Real.log Y := by ring
      rw [h1]
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ hY_pos.le) hlogY_pos.le
      dsimp [C_small]
      have hmul := mul_le_mul_of_nonneg_left hlogY_le8
        (by positivity : 0 ≤ (κ7 / 7) * (2 / 10000 : ℝ) ^ 3)
      linarith only [hmul]
    exact htot.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C_small C_large) hY_pos.le) (sq_nonneg _))

/-- Unweighted prime asymptotic on `boxW w` around `boxWMain w / Real.log (CMGold.nrm w : ℝ)`
for any balanced totally-positive `w : 𝓞 K7`. -/
theorem boxW_prime_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : 𝓞 K7}, IsBalancedTP w → 2 ≤ CMGold.nrm w →
      |((boxWPrimes w).card : ℝ) - boxWMain w / Real.log (CMGold.nrm w : ℝ)| ≤
        C * (CMGold.nrm w : ℝ) / (Real.log (CMGold.nrm w : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hasymp⟩ := rescaledBoxW_prime_asymp (c_lo := 1) (c_hi := 1) zero_lt_one le_rfl
  refine ⟨C, hC, fun {w} hw hn => ?_⟩
  have hd_pos : ∀ v : InfinitePlace K7, 0 < realVal (1 : 𝓞 K7) v := fun v => by
    rw [realVal_one]; exact zero_lt_one
  have hd_bal : ∀ v : InfinitePlace K7,
      1 * (CMGold.nrm (1 : 𝓞 K7) : ℝ) ^ (1 / (3 : ℝ)) ≤ realVal (1 : 𝓞 K7) v ∧
        realVal (1 : 𝓞 K7) v ≤ 1 * (CMGold.nrm (1 : 𝓞 K7) : ℝ) ^ (1 / (3 : ℝ)) := fun v => by
    rw [realVal_one, nrm_one, Nat.cast_one, Real.one_rpow, mul_one]
    exact ⟨le_rfl, le_rfl⟩
  have hY : 2 ≤ (CMGold.nrm w : ℝ) / (CMGold.nrm (1 : 𝓞 K7) : ℝ) := by
    rw [nrm_one, Nat.cast_one, div_one]; exact_mod_cast hn
  have h := hasymp hw hd_pos hd_bal hY
  have hbox_eq : rescaledBoxWPrimes w 1 = boxWPrimes w := by
    have hr : rescaledBoxW w 1 = boxW w := by
      unfold rescaledBoxW boxW
      have h1 : (fun v => boxWLo w v / realVal (1 : 𝓞 K7) v) = boxWLo w := by
        funext v; rw [realVal_one, div_one]
      have h2 : (fun v => boxWHi w v / realVal (1 : 𝓞 K7) v) = boxWHi w := by
        funext v; rw [realVal_one, div_one]
      rw [h1, h2]
    unfold rescaledBoxWPrimes boxWPrimes
    rw [hr]
  simpa only [hbox_eq, nrm_one, Nat.cast_one, div_one, one_mul] using h

/-- Upper bound on `(rescaledBoxWPrimes w d).card` for Chen switching (`IsPrimary d`). -/
theorem rescaledBoxW_prime_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ {w d : 𝓞 K7}, IsBalancedTP w → IsPrimary d →
      2 ≤ (CMGold.nrm w : ℝ) / (CMGold.nrm d : ℝ) →
      ((rescaledBoxWPrimes w d).card : ℝ) ≤
        boxWMain w / ((CMGold.nrm d : ℝ) * Real.log ((CMGold.nrm w : ℝ) / (CMGold.nrm d : ℝ))) +
        C * ((CMGold.nrm w : ℝ) / (CMGold.nrm d : ℝ)) /
          (Real.log ((CMGold.nrm w : ℝ) / (CMGold.nrm d : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hasymp⟩ := rescaledBoxW_prime_asymp cmin7_pos one_le_cmax7
  refine ⟨C, hC, fun {w d} hw hd hY => ?_⟩
  have h := hasymp hw (realVal_pos_of_isPrimary hd) (realVal_bounds_of_isPrimary hd) hY
  linarith [(abs_le.mp h).2]

set_option maxHeartbeats 400000 in
private lemma card_embBox_norm_shell_le {L U : InfinitePlace K7 → ℝ} {S c_lo c_hi : ℝ}
    (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi) (hS : 2 ≤ S)
    (hLU : ∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S)
    {M0 : ℕ} (hM0 : 1 ≤ M0) (hM0_S : (M0 : ℝ) ≤ S)
    {T_lo T_hi K_sh : ℝ} (hT_pos : 0 < T_lo) (hK_nn : 0 ≤ K_sh)
    (hT_hi : T_hi ≤ (1 + K_sh / (M0 : ℝ)) * T_lo) :
    let R_col := c_hi / c_lo
    let C_w := K_sh + 2 * R_col + R_col ^ 2 + K_sh * (2 * R_col + R_col ^ 2)
    let W_col := c_hi * (1 + C_w)
    (((embBox L U).filter (fun x =>
        T_lo ≤ (CMGold.nrm x : ℝ) ∧ (CMGold.nrm x : ℝ) ≤ T_hi)).card : ℝ) ≤
      W_col ^ 3 * S ^ 3 / (M0 : ℝ) + (500 + 500 * W_col ^ 2) * S ^ 2 := by
  intro R_col C_w W_col
  have hS_pos : 0 < S := by linarith only [hS]
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast hM0
  have hM0_1 : (1 : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast hM0
  have hR_nn : 0 ≤ R_col := by dsimp [R_col]; positivity
  have hCw_nn : 0 ≤ C_w := by dsimp [C_w]; positivity
  have _hW_pos : 0 < W_col := by dsimp [W_col]; positivity
  let ePlace : Fin 3 ≃ InfinitePlace K7 := Equiv.ofBijective placeOfFin placeOfFin_bijective
  let v0 : InfinitePlace K7 := ePlace 0
  let v1 : InfinitePlace K7 := ePlace 1
  let v2 : InfinitePlace K7 := ePlace 2
  let h0 : ℝ := (U v0 - L v0) / (M0 : ℝ)
  let h1 : ℝ := (U v1 - L v1) / (M0 : ℝ)
  have hh0_nn : 0 ≤ h0 := div_nonneg (sub_nonneg.mpr (hLU v0).2.1) hM0_pos.le
  have hh1_nn : 0 ≤ h1 := div_nonneg (sub_nonneg.mpr (hLU v1).2.1) hM0_pos.le
  have hh0_le : h0 ≤ c_hi * S / (M0 : ℝ) :=
    div_le_div_of_nonneg_right
      (by linarith only [(mul_pos hlo hS_pos).trans_le (hLU v0).1, (hLU v0).2.2]) hM0_pos.le
  have hh1_le : h1 ≤ c_hi * S / (M0 : ℝ) :=
    div_le_div_of_nonneg_right
      (by linarith only [(mul_pos hlo hS_pos).trans_le (hLU v1).1, (hLU v1).2.2]) hM0_pos.le
  let a0 (i : ℕ) : ℝ := L v0 + (i : ℝ) * h0
  let b0 (i : ℕ) : ℝ := L v0 + ((i + 1 : ℕ) : ℝ) * h0
  let a1 (j : ℕ) : ℝ := L v1 + (j : ℝ) * h1
  let b1 (j : ℕ) : ℝ := L v1 + ((j + 1 : ℕ) : ℝ) * h1
  have ha0_ge (i : ℕ) : c_lo * S ≤ a0 i :=
    (hLU v0).1.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hh0_nn))
  have ha1_ge (j : ℕ) : c_lo * S ≤ a1 j :=
    (hLU v1).1.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh1_nn))
  have hb0_sub (i : ℕ) : b0 i - a0 i = h0 := by dsimp [a0, b0]; push_cast; ring
  have hb1_sub (j : ℕ) : b1 j - a1 j = h1 := by dsimp [a1, b1]; push_cast; ring
  have ha0_le_b0 (i : ℕ) : a0 i ≤ b0 i := by linarith only [hb0_sub i, hh0_nn]
  have ha1_le_b1 (j : ℕ) : a1 j ≤ b1 j := by linarith only [hb1_sub j, hh1_nn]
  have hb0_ratio (i : ℕ) : b0 i ≤ a0 i * (1 + R_col / (M0 : ℝ)) := by
    have hstep : h0 ≤ (R_col / (M0 : ℝ)) * a0 i := by
      have hcs : c_hi * S / (M0 : ℝ) = (R_col / (M0 : ℝ)) * (c_lo * S) := by
        dsimp [R_col]; field_simp [hlo.ne', hM0_pos.ne']
      calc h0 ≤ c_hi * S / (M0 : ℝ) := hh0_le
        _ = (R_col / (M0 : ℝ)) * (c_lo * S) := hcs
        _ ≤ (R_col / (M0 : ℝ)) * a0 i :=
            mul_le_mul_of_nonneg_left (ha0_ge i) (by positivity)
    linarith only [hb0_sub i, hstep]
  have hb1_ratio (j : ℕ) : b1 j ≤ a1 j * (1 + R_col / (M0 : ℝ)) := by
    have hstep : h1 ≤ (R_col / (M0 : ℝ)) * a1 j := by
      have hcs : c_hi * S / (M0 : ℝ) = (R_col / (M0 : ℝ)) * (c_lo * S) := by
        dsimp [R_col]; field_simp [hlo.ne', hM0_pos.ne']
      calc h1 ≤ c_hi * S / (M0 : ℝ) := hh1_le
        _ = (R_col / (M0 : ℝ)) * (c_lo * S) := hcs
        _ ≤ (R_col / (M0 : ℝ)) * a1 j :=
            mul_le_mul_of_nonneg_left (ha1_ge j) (by positivity)
    linarith only [hb1_sub j, hstep]
  -- 1D closed interval covering helper
  have hcov1d : ∀ (a b t : ℝ), a ≤ t → t ≤ b →
      ∃ i ∈ Finset.range M0,
        a + (i : ℝ) * ((b - a) / (M0 : ℝ)) ≤ t ∧
        t ≤ a + ((i + 1 : ℕ) : ℝ) * ((b - a) / (M0 : ℝ)) := by
    intro a b t hat htb
    by_cases heq : b = a
    · have ht : t = a := le_antisymm (htb.trans_eq heq) hat
      refine ⟨0, Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · simp [heq, ht]
      · simp [heq, ht]
    · have hlt : a < b := lt_of_le_of_ne (hat.trans htb) (Ne.symm heq)
      set st := (b - a) / (M0 : ℝ)
      have hst_pos : 0 < st := div_pos (sub_pos.mpr hlt) hM0_pos
      set k := ⌊(t - a) / st⌋₊
      have hdiv_nn : 0 ≤ (t - a) / st := div_nonneg (sub_nonneg.mpr hat) hst_pos.le
      by_cases hk : M0 - 1 ≤ k
      · refine ⟨M0 - 1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
        · have hk_le : ((M0 - 1 : ℕ) : ℝ) ≤ (t - a) / st :=
            (by exact_mod_cast hk : ((M0 - 1 : ℕ) : ℝ) ≤ (k : ℝ)).trans (Nat.floor_le hdiv_nn)
          have hlo_t := (le_div_iff₀ hst_pos).mp hk_le
          linarith only [hlo_t]
        · have hlast : (M0 - 1 + 1 : ℕ) = M0 := by omega
          rw [hlast]
          have hhi_eq : a + (M0 : ℝ) * st = b := by
            dsimp [st]; rw [mul_div_cancel₀ _ hM0_pos.ne']; ring
          exact htb.trans_eq hhi_eq.symm
      · push Not at hk
        refine ⟨k, Finset.mem_range.mpr (by omega), ?_, ?_⟩
        · have hk_lo := (le_div_iff₀ hst_pos).mp (Nat.floor_le hdiv_nn)
          linarith only [hk_lo]
        · have hk_hi : (t - a) / st < ((k + 1 : ℕ) : ℝ) := by
            push_cast; exact Nat.lt_floor_add_one _
          have hhi_t := (div_lt_iff₀ hst_pos).mp hk_hi
          linarith only [hhi_t]
  let lo2 (p : ℕ × ℕ) : ℝ := max (L v2) (T_lo / (b0 p.1 * b1 p.2))
  let hi2 (p : ℕ × ℕ) : ℝ := min (U v2) (T_hi / (a0 p.1 * a1 p.2))
  let L_fin (p : ℕ × ℕ) (k : Fin 3) : ℝ :=
    if k = 0 then a0 p.1 else if k = 1 then a1 p.2 else lo2 p
  let U_fin (p : ℕ × ℕ) (k : Fin 3) : ℝ :=
    if k = 0 then b0 p.1 else if k = 1 then b1 p.2 else hi2 p
  let ColBox (p : ℕ × ℕ) : Finset (𝓞 K7) :=
    embBox (fun v => L_fin p (ePlace.symm v)) (fun v => U_fin p (ePlace.symm v))
  let Idx2 : Finset (ℕ × ℕ) := (Finset.range M0) ×ˢ (Finset.range M0)
  let Shell : Finset (𝓞 K7) :=
    (embBox L U).filter (fun x => T_lo ≤ (CMGold.nrm x : ℝ) ∧ (CMGold.nrm x : ℝ) ≤ T_hi)
  have hcov : Shell ⊆ Idx2.biUnion ColBox := by
    intro x hx
    obtain ⟨hxB, hTlo_x, hThi_x⟩ := Finset.mem_filter.mp hx
    have hx_pos : ∀ v, 0 < realVal x v :=
      embBox_pos (fun v => (mul_pos hlo hS_pos).trans_le (hLU v).1) hxB
    have hxv := mem_embBox.mp hxB
    obtain ⟨i, hi_mem, hai, hbi⟩ := hcov1d (L v0) (U v0) (realVal x v0) (hxv v0).1 (hxv v0).2
    obtain ⟨j, hj_mem, haj, hbj⟩ := hcov1d (L v1) (U v1) (realVal x v1) (hxv v1).1 (hxv v1).2
    have hnrm_eq : (CMGold.nrm x : ℝ) = realVal x v0 * realVal x v1 * realVal x v2 := by
      rw [← prod_realVal_of_pos hx_pos]
      have hp : (∏ v : InfinitePlace K7, realVal x v) = ∏ k : Fin 3, realVal x (ePlace k) :=
        (Equiv.prod_comp ePlace (fun v => realVal x v)).symm
      rw [hp, Fin.prod_univ_three]
    have ha0_pos : 0 < a0 i := (mul_pos hlo hS_pos).trans_le (ha0_ge i)
    have ha1_pos : 0 < a1 j := (mul_pos hlo hS_pos).trans_le (ha1_ge j)
    have hb0_pos : 0 < b0 i := ha0_pos.trans_le (ha0_le_b0 i)
    have hb1_pos : 0 < b1 j := ha1_pos.trans_le (ha1_le_b1 j)
    have hx2_lo : lo2 (i, j) ≤ realVal x v2 := by
      refine max_le (hxv v2).1 ?_
      rw [div_le_iff₀ (mul_pos hb0_pos hb1_pos)]
      have h01 : realVal x v0 * realVal x v1 ≤ b0 i * b1 j :=
        mul_le_mul hbi hbj (hx_pos v1).le hb0_pos.le
      have hmul := mul_le_mul_of_nonneg_right h01 (hx_pos v2).le
      linarith only [hTlo_x, hnrm_eq, hmul]
    have hx2_hi : realVal x v2 ≤ hi2 (i, j) := by
      refine le_min (hxv v2).2 ?_
      rw [le_div_iff₀ (mul_pos ha0_pos ha1_pos)]
      have h01 : a0 i * a1 j ≤ realVal x v0 * realVal x v1 :=
        mul_le_mul hai haj ha1_pos.le (hx_pos v0).le
      have hmul := mul_le_mul_of_nonneg_right h01 (hx_pos v2).le
      linarith only [hThi_x, hnrm_eq, hmul]
    refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi_mem, hj_mem⟩, ?_⟩
    rw [mem_embBox]
    intro v
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, ePlace.symm v = k := ⟨_, rfl⟩
    have hv : v = ePlace k := by rw [← hk, ePlace.apply_symm_apply]
    rw [hk, hv]
    fin_cases k
    · dsimp [L_fin, U_fin]; exact ⟨hai, hbi⟩
    · dsimp [L_fin, U_fin]; exact ⟨haj, hbj⟩
    · dsimp [L_fin, U_fin]; exact ⟨hx2_lo, hx2_hi⟩
  -- Multiplier inequality (1 + K_sh / M0) * (1 + R_col / M0)^2 ≤ 1 + C_w / M0
  have hmult_le : (1 + K_sh / (M0 : ℝ)) * (1 + R_col / (M0 : ℝ)) ^ 2 ≤
      1 + C_w / (M0 : ℝ) := by
    have hM3_pos : (0 : ℝ) < (M0 : ℝ) ^ 3 := pow_pos hM0_pos 3
    suffices hpoly : ((M0 : ℝ) + K_sh) * ((M0 : ℝ) + R_col) ^ 2 ≤
        (M0 : ℝ) ^ 3 + C_w * (M0 : ℝ) ^ 2 by
      have hlhs : (1 + K_sh / (M0 : ℝ)) * (1 + R_col / (M0 : ℝ)) ^ 2 =
          (((M0 : ℝ) + K_sh) * ((M0 : ℝ) + R_col) ^ 2) / (M0 : ℝ) ^ 3 := by
        field_simp [hM0_pos.ne']
      have hrhs : 1 + C_w / (M0 : ℝ) = ((M0 : ℝ) ^ 3 + C_w * (M0 : ℝ) ^ 2) / (M0 : ℝ) ^ 3 := by
        field_simp [hM0_pos.ne']
      rw [hlhs, hrhs]
      exact div_le_div_of_nonneg_right hpoly hM3_pos.le
    have hM_le_M2 : (M0 : ℝ) ≤ (M0 : ℝ) ^ 2 := by nlinarith only [hM0_1]
    have h1_le_M2 : (1 : ℝ) ≤ (M0 : ℝ) ^ 2 := one_le_pow₀ hM0_1
    have hKR : 0 ≤ K_sh * R_col := mul_nonneg hK_nn hR_nn
    have hKR2 : 0 ≤ K_sh * R_col ^ 2 := mul_nonneg hK_nn (sq_nonneg R_col)
    dsimp [C_w]
    nlinarith [sq_nonneg R_col, hM_le_M2, h1_le_M2, hKR, hKR2]
  -- Bound each column box
  have hcol_card : ∀ p ∈ Idx2, ((ColBox p).card : ℝ) ≤
      W_col ^ 3 * S ^ 3 / (M0 : ℝ) ^ 3 + 500 + 500 * W_col ^ 2 * S ^ 2 / (M0 : ℝ) ^ 2 := by
    intro p _
    by_cases hle2 : lo2 p ≤ hi2 p
    · have ha0_pos : 0 < a0 p.1 := (mul_pos hlo hS_pos).trans_le (ha0_ge p.1)
      have ha1_pos : 0 < a1 p.2 := (mul_pos hlo hS_pos).trans_le (ha1_ge p.2)
      have hb0_pos : 0 < b0 p.1 := ha0_pos.trans_le (ha0_le_b0 p.1)
      have hb1_pos : 0 < b1 p.2 := ha1_pos.trans_le (ha1_le_b1 p.2)
      set Q_lo := T_lo / (b0 p.1 * b1 p.2)
      set Q_hi := T_hi / (a0 p.1 * a1 p.2)
      have hQlo_pos : 0 < Q_lo := div_pos hT_pos (mul_pos hb0_pos hb1_pos)
      have hQlo_le_hiS : Q_lo ≤ c_hi * S := by
        have h1 : Q_lo ≤ lo2 p := le_max_right _ _
        have h2 : hi2 p ≤ U v2 := min_le_left _ _
        exact (h1.trans (hle2.trans h2)).trans (hLU v2).2.2
      have hQhi_le : Q_hi ≤ Q_lo * (1 + C_w / (M0 : ℝ)) := by
        have h1 : Q_hi * (a0 p.1 * a1 p.2) = T_hi :=
          div_mul_cancel₀ T_hi (mul_pos ha0_pos ha1_pos).ne'
        have h2 : T_lo = Q_lo * (b0 p.1 * b1 p.2) :=
          (div_mul_cancel₀ T_lo (mul_pos hb0_pos hb1_pos).ne').symm
        have hb01 : b0 p.1 * b1 p.2 ≤
            (a0 p.1 * a1 p.2) * (1 + R_col / (M0 : ℝ)) ^ 2 := by
          calc b0 p.1 * b1 p.2
              ≤ (a0 p.1 * (1 + R_col / (M0 : ℝ))) * (a1 p.2 * (1 + R_col / (M0 : ℝ))) :=
                mul_le_mul (hb0_ratio p.1) (hb1_ratio p.2) hb1_pos.le (by positivity)
            _ = (a0 p.1 * a1 p.2) * (1 + R_col / (M0 : ℝ)) ^ 2 := by ring
        have h3 : Q_hi * (a0 p.1 * a1 p.2) ≤
            (Q_lo * ((1 + K_sh / (M0 : ℝ)) * (1 + R_col / (M0 : ℝ)) ^ 2)) *
              (a0 p.1 * a1 p.2) := by
          calc Q_hi * (a0 p.1 * a1 p.2)
              ≤ (1 + K_sh / (M0 : ℝ)) * (Q_lo * (b0 p.1 * b1 p.2)) := by
                rw [h1, ← h2]; exact hT_hi
            _ ≤ (1 + K_sh / (M0 : ℝ)) *
                  (Q_lo * ((a0 p.1 * a1 p.2) * (1 + R_col / (M0 : ℝ)) ^ 2)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hb01 hQlo_pos.le) (by positivity)
            _ = (Q_lo * ((1 + K_sh / (M0 : ℝ)) * (1 + R_col / (M0 : ℝ)) ^ 2)) *
                  (a0 p.1 * a1 p.2) := by ring
        have h4 : Q_hi ≤ Q_lo * ((1 + K_sh / (M0 : ℝ)) * (1 + R_col / (M0 : ℝ)) ^ 2) :=
          le_of_mul_le_mul_right h3 (mul_pos ha0_pos ha1_pos)
        exact h4.trans (mul_le_mul_of_nonneg_left hmult_le hQlo_pos.le)
      have hdiff2 : hi2 p - lo2 p ≤ W_col * S / (M0 : ℝ) := by
        have h1 : hi2 p - lo2 p ≤ Q_hi - Q_lo := by
          have ha : hi2 p ≤ Q_hi := min_le_right _ _
          have hb : Q_lo ≤ lo2 p := le_max_right _ _
          linarith only [ha, hb]
        have h2 : Q_hi - Q_lo ≤ Q_lo * (C_w / (M0 : ℝ)) := by linarith only [hQhi_le]
        have h3 : Q_lo * (C_w / (M0 : ℝ)) ≤ (c_hi * C_w) * S / (M0 : ℝ) := by
          calc Q_lo * (C_w / (M0 : ℝ))
              ≤ (c_hi * S) * (C_w / (M0 : ℝ)) :=
                mul_le_mul_of_nonneg_right hQlo_le_hiS (by positivity)
            _ = (c_hi * C_w) * S / (M0 : ℝ) := by ring
        have h4 : c_hi * C_w ≤ W_col := by dsimp [W_col]; linarith only [hhi]
        exact (h1.trans (h2.trans h3)).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hS_pos.le) hM0_pos.le)
      have hchi_le_W : c_hi * S / (M0 : ℝ) ≤ W_col * S / (M0 : ℝ) := by
        have hcW : c_hi ≤ W_col := by
          dsimp [W_col]; exact le_mul_of_one_le_right (zero_le_one.trans hhi) (by linarith only [hCw_nn])
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcW hS_pos.le) hM0_pos.le
      have hLU_col : ∀ v, L_fin p (ePlace.symm v) ≤ U_fin p (ePlace.symm v) ∧
          U_fin p (ePlace.symm v) - L_fin p (ePlace.symm v) ≤ W_col * S / (M0 : ℝ) := fun v => by
        obtain ⟨k, hk⟩ : ∃ k : Fin 3, ePlace.symm v = k := ⟨_, rfl⟩
        rw [hk]
        fin_cases k
        · dsimp [L_fin, U_fin]
          exact ⟨ha0_le_b0 p.1, (hb0_sub p.1).trans_le (hh0_le.trans hchi_le_W)⟩
        · dsimp [L_fin, U_fin]
          exact ⟨ha1_le_b1 p.2, (hb1_sub p.2).trans_le (hh1_le.trans hchi_le_W)⟩
        · dsimp [L_fin, U_fin]
          exact ⟨hle2, hdiff2⟩
      have hb := (abs_le.mp (card_embBox_approx (by positivity) hLU_col)).2
      change ((ColBox p).card : ℝ) - _ ≤ _ at hb
      have hvol : (∏ v : InfinitePlace K7,
          (U_fin p (ePlace.symm v) - L_fin p (ePlace.symm v))) / 7 ≤
          W_col ^ 3 * S ^ 3 / (M0 : ℝ) ^ 3 := by
        have hp1 : ∏ v : InfinitePlace K7,
            (U_fin p (ePlace.symm v) - L_fin p (ePlace.symm v)) ≤
            (W_col * S / (M0 : ℝ)) ^ 3 := by
          calc ∏ v : InfinitePlace K7, (U_fin p (ePlace.symm v) - L_fin p (ePlace.symm v))
              ≤ ∏ _v : InfinitePlace K7, (W_col * S / (M0 : ℝ)) :=
                Finset.prod_le_prod₀ (fun v _ => sub_nonneg.mpr (hLU_col v).1)
                  (fun v _ => (hLU_col v).2)
            _ = (W_col * S / (M0 : ℝ)) ^ 3 := by
                rw [Finset.prod_const, Finset.card_univ, card_inf_eq_deg, deg_K7]
        have hp2 : (∏ v : InfinitePlace K7,
            (U_fin p (ePlace.symm v) - L_fin p (ePlace.symm v))) / 7 ≤
            ∏ v : InfinitePlace K7, (U_fin p (ePlace.symm v) - L_fin p (ePlace.symm v)) :=
          div_le_self (Finset.prod_nonneg fun v _ => sub_nonneg.mpr (hLU_col v).1) (by norm_num)
        refine (hp2.trans hp1).trans_eq ?_
        rw [div_pow, mul_pow]
      have hsurf : 500 * (1 + (W_col * S / (M0 : ℝ)) ^ 2) =
          500 + 500 * W_col ^ 2 * S ^ 2 / (M0 : ℝ) ^ 2 := by
        rw [div_pow, mul_pow]; ring
      linarith only [hb, hvol, hsurf]
    · push Not at hle2
      have hemp : ColBox p = ∅ := by
        refine embBox_eq_empty_of_lt (v := v2) ?_
        dsimp [v2]
        rw [ePlace.symm_apply_apply]
        dsimp [L_fin, U_fin]
        exact hle2
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  have hnat : Shell.card ≤ ∑ p ∈ Idx2, (ColBox p).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hcard_Idx2 : (Idx2.card : ℝ) = (M0 : ℝ) ^ 2 := by
    dsimp [Idx2]
    rw [Finset.card_product, Finset.card_range, Nat.cast_mul, sq]
  calc (Shell.card : ℝ)
      ≤ ∑ p ∈ Idx2, ((ColBox p).card : ℝ) := by exact_mod_cast hnat
    _ ≤ ∑ _p ∈ Idx2,
          (W_col ^ 3 * S ^ 3 / (M0 : ℝ) ^ 3 + 500 + 500 * W_col ^ 2 * S ^ 2 / (M0 : ℝ) ^ 2) :=
        Finset.sum_le_sum hcol_card
    _ = (M0 : ℝ) ^ 2 *
          (W_col ^ 3 * S ^ 3 / (M0 : ℝ) ^ 3 + 500 + 500 * W_col ^ 2 * S ^ 2 / (M0 : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_Idx2]
    _ = W_col ^ 3 * S ^ 3 / (M0 : ℝ) + 500 * (M0 : ℝ) ^ 2 + 500 * W_col ^ 2 * S ^ 2 := by
        field_simp [hM0_pos.ne']
    _ ≤ W_col ^ 3 * S ^ 3 / (M0 : ℝ) + (500 + 500 * W_col ^ 2) * S ^ 2 := by
        have hM2_le : (M0 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hM0_pos.le hM0_S 2
        rw [add_mul]
        linarith only [hM2_le]

set_option maxHeartbeats 800000 in
/-- Unweighted prime-annulus Siegel-Walfisz bound on any balanced 3D `embBox L U`, uniform in all
norm cutoffs `N1, N2 : ℕ` and all nonprincipal characters `χ ≠ 1 : CMGold.QChar d`. -/
theorem embBox_sw_prime_annulus_nonprincipal {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : ℝ}, 2 ≤ S →
      ∀ {L U : InfinitePlace K7 → ℝ},
      (∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S) →
      ∀ (N1 N2 : ℕ) {d : 𝓞 K7}, d ≠ 0 → (CMGold.nrm d : ℝ) ≤ (Real.log S) ^ B →
      ∀ χ : CMGold.QChar d, χ ≠ 1 →
        ‖∑ k ∈ (embBox L U).filter (fun k => Prime k ∧ N1 ≤ CMGold.nrm k ∧ CMGold.nrm k < N2),
          CMGold.qCharEval χ k‖ ≤
          C * S ^ 3 / (Real.log S) ^ A := by
  let a_nat : ℕ := ⌈A⌉₊ + 1
  let m_exp : ℕ := a_nat + 1
  let A_sub : ℝ := ((3 * m_exp + a_nat : ℕ) : ℝ)
  have hA_sub : 0 < A_sub := by dsimp [A_sub, m_exp, a_nat]; positivity
  obtain ⟨C_sub, hC_sub, hsw_sub⟩ := subEmbBox_sw_pwt_nonprincipal hlo hhi A_sub B hA_sub hB
  let R_col : ℝ := c_hi / c_lo
  let K_sh : ℝ := 7 * R_col
  let K_sh2 : ℝ := 2 * K_sh + K_sh ^ 2
  let C_w : ℝ := K_sh2 + 2 * R_col + R_col ^ 2 + K_sh2 * (2 * R_col + R_col ^ 2)
  let W_col : ℝ := c_hi * (1 + C_w)
  let c0 : ℝ := min c_lo 1
  have hc0_pos : 0 < c0 := lt_min hlo zero_lt_one
  let K_mexp : ℝ := (2 * (m_exp : ℝ)) ^ m_exp
  let S0 : ℝ := max (max (Real.exp (R_col + 2)) ((2 * K_mexp + 2) ^ 2)) ((1 / c0 ^ 2) + 16)
  have hS0_ge16 : 16 ≤ S0 := by
    have : 0 < 1 / c0 ^ 2 := by positivity
    exact (by linarith only [this] : (16 : ℝ) ≤ (1 / c0 ^ 2) + 16).trans (le_max_right _ _)
  have _hS0_pos : 0 < S0 := by linarith only [hS0_ge16]
  have _hlogS0_pos : 0 < Real.log S0 :=
    Real.log_pos (by linarith only [hS0_ge16] : (1 : ℝ) < S0)
  let C_sq : ℝ := ((⌈A⌉₊ + 2 : ℕ) : ℝ) ^ (⌈A⌉₊ + 2)
  have _hCsq_nn : 0 ≤ C_sq := by dsimp [C_sq]; positivity
  let C_card : ℝ := c_hi ^ 3 + 1000 * c_hi ^ 2
  let C_large : ℝ := 8 * C_sub + K_sh * C_card + 2 * W_col ^ 3 +
    4 * (500 + 500 * W_col ^ 2) * C_sq
  let M_small : ℝ := (c_hi * S0) ^ 3 + 500 * (1 + (c_hi * S0) ^ 2)
  let C_small : ℝ := M_small * (Real.log S0) ^ A / 8 + 1
  have hC_small_pos : 0 < C_small := by dsimp [C_small, M_small]; positivity
  refine ⟨max C_small C_large, hC_small_pos.trans_le (le_max_left _ _), ?_⟩
  intro S hS L U hLU N1 N2 d hd hd_le χ hχ
  have hS_pos : 0 < S := by linarith only [hS]
  have hlogS_pos : 0 < Real.log S :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le (Real.log_le_log (by norm_num) hS)
  have hden_pos : 0 < (Real.log S) ^ A := Real.rpow_pos_of_pos hlogS_pos A
  let P_ann (k : 𝓞 K7) : Prop := Prime k ∧ N1 ≤ CMGold.nrm k ∧ CMGold.nrm k < N2
  by_cases hlarge : S0 ≤ S
  · -- Large-S regime: M0^3 gridSubBox partition + thin-norm-shell boundary bound
    have hS_exp : Real.exp (R_col + 2) ≤ S :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hlarge
    have hS_km : (2 * K_mexp + 2) ^ 2 ≤ S :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hlarge
    have hS_c0 : (1 / c0 ^ 2) + 16 ≤ S := (le_max_right _ _).trans hlarge
    have hlogS_ge_R2 : R_col + 2 ≤ Real.log S := by
      have h := Real.log_le_log (Real.exp_pos _) hS_exp
      rwa [Real.log_exp] at h
    have hR_pos : 0 < R_col := by dsimp [R_col]; positivity
    have hlogS_ge1 : 1 ≤ Real.log S := by linarith only [hlogS_ge_R2, hR_pos]
    let M0 : ℕ := ⌈(Real.log S) ^ m_exp⌉₊
    have hM0_ge : (Real.log S) ^ m_exp ≤ (M0 : ℝ) := Nat.le_ceil _
    have hM0_1 : 1 ≤ M0 := by
      have : (1 : ℝ) ≤ (M0 : ℝ) := (one_le_pow₀ hlogS_ge1).trans hM0_ge
      exact_mod_cast this
    have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast hM0_1
    have hM0_le2 : (M0 : ℝ) ≤ 2 * (Real.log S) ^ m_exp := by
      have h1 : (M0 : ℝ) < (Real.log S) ^ m_exp + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ (Real.log S) ^ m_exp := one_le_pow₀ hlogS_ge1
      linarith only [h1, h2]
    have hM0_le_S : (M0 : ℝ) ≤ S := by
      have hm1 : 1 ≤ m_exp := by dsimp [m_exp]; omega
      have hlp := log_pow_le_rpow7 (by linarith only [hS] : 1 ≤ S)
        (by norm_num : (0 : ℝ) < 1 / 2) m_exp hm1
      rw [show (m_exp : ℝ) / (1 / (2 : ℝ)) = 2 * (m_exp : ℝ) by ring,
        ← Real.sqrt_eq_rpow] at hlp
      have hkm_le_sqrt : 2 * K_mexp ≤ Real.sqrt S := by
        have h1 : 2 * K_mexp + 2 ≤ Real.sqrt S := by
          rw [← Real.sqrt_sq (by dsimp [K_mexp]; positivity : 0 ≤ 2 * K_mexp + 2)]
          exact Real.sqrt_le_sqrt hS_km
        linarith only [h1]
      calc (M0 : ℝ) ≤ 2 * (Real.log S) ^ m_exp := hM0_le2
        _ ≤ 2 * (K_mexp * Real.sqrt S) := mul_le_mul_of_nonneg_left hlp (by norm_num)
        _ = (2 * K_mexp) * Real.sqrt S := by ring
        _ ≤ Real.sqrt S * Real.sqrt S :=
            mul_le_mul_of_nonneg_right hkm_le_sqrt (Real.sqrt_nonneg S)
        _ = S := Real.mul_self_sqrt hS_pos.le
    have hR_le_M0 : R_col ≤ (M0 : ℝ) := by
      have h1 : R_col ≤ Real.log S := by linarith only [hlogS_ge_R2]
      have h2 : Real.log S = (Real.log S) ^ 1 := (pow_one _).symm
      have h3 : (Real.log S) ^ 1 ≤ (Real.log S) ^ m_exp :=
        pow_le_pow_right₀ hlogS_ge1 (by dsimp [m_exp]; omega)
      exact (h1.trans (h2.trans_le h3)).trans hM0_ge
    have hA_le : A ≤ (a_nat : ℝ) :=
      (Nat.le_ceil A).trans (by exact_mod_cast Nat.le_succ _)
    have hpowA_le : (Real.log S) ^ A ≤ (Real.log S) ^ a_nat := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlogS_ge1 hA_le
    have hpowA_le_M0 : (Real.log S) ^ A ≤ (M0 : ℝ) :=
      (hpowA_le.trans (pow_le_pow_right₀ hlogS_ge1 (by dsimp [m_exp]; omega))).trans hM0_ge
    -- Grid norms N_lo r and N_hi r
    let N_lo (r : InfinitePlace K7 → ℕ) : ℝ :=
      ∏ v : InfinitePlace K7, gridLo L U M0 r v
    let N_hi (r : InfinitePlace K7 → ℕ) : ℝ :=
      ∏ v : InfinitePlace K7, gridHi L U M0 r v
    have hLU_le : ∀ v, L v ≤ U v := fun v => (hLU v).2.1
    have hgrid_LU : ∀ r ∈ gridIdx M0, ∀ v,
        c_lo * S ≤ gridLo L U M0 r v ∧
        gridLo L U M0 r v ≤ gridHi L U M0 r v ∧
        gridHi L U M0 r v ≤ c_hi * S := fun r hr v => by
      have hg := gridLo_le_gridHi hLU_le hM0_1 hr v
      exact ⟨(hLU v).1.trans hg.1, hg.2.1, hg.2.2.trans (hLU v).2.2⟩
    have hNlo_ge_S : ∀ r ∈ gridIdx M0, S ≤ N_lo r := fun r hr => by
      have h1 : (c_lo * S) ^ 3 ≤ N_lo r := by
        calc (c_lo * S) ^ 3 = ∏ _v : InfinitePlace K7, (c_lo * S) := by
              rw [Finset.prod_const, Finset.card_univ, card_inf_eq_deg, deg_K7]
          _ ≤ ∏ v : InfinitePlace K7, gridLo L U M0 r v :=
              Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun v _ => (hgrid_LU r hr v).1)
      have hc0_le : c0 ≤ c_lo := min_le_left _ _
      have hc0_le1 : c0 ≤ 1 := min_le_right _ _
      have hc03_S2 : 1 ≤ c_lo ^ 3 * S ^ 2 := by
        have h_c0_S : 1 ≤ c0 ^ 2 * S := by
          have hmul := mul_le_mul_of_nonneg_left
            (show 1 / c0 ^ 2 ≤ S by linarith only [hS_c0]) (sq_nonneg c0)
          rw [mul_one_div_cancel (pow_pos hc0_pos 2).ne'] at hmul
          exact hmul
        have h_c03_S2 : 1 ≤ c0 ^ 3 * S ^ 2 := by
          have h_c0_S' : 1 ≤ c0 * S := by
            have : c0 ^ 2 * S ≤ c0 * S :=
              mul_le_mul_of_nonneg_right (by nlinarith only [hc0_pos, hc0_le1]) hS_pos.le
            exact h_c0_S.trans this
          calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
            _ ≤ (c0 ^ 2 * S) * (c0 * S) := mul_le_mul h_c0_S h_c0_S' zero_le_one (by positivity)
            _ = c0 ^ 3 * S ^ 2 := by ring
        exact h_c03_S2.trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0_pos.le hc0_le 3) (sq_nonneg S))
      calc S = 1 * S := (one_mul S).symm
        _ ≤ (c_lo ^ 3 * S ^ 2) * S := mul_le_mul_of_nonneg_right hc03_S2 hS_pos.le
        _ = (c_lo * S) ^ 3 := by ring
        _ ≤ N_lo r := h1
    have hNhi_ratio : ∀ r ∈ gridIdx M0, N_hi r ≤ (1 + K_sh / (M0 : ℝ)) * N_lo r := fun r hr => by
      have hcoord : ∀ v, gridHi L U M0 r v ≤
          (1 + R_col / (M0 : ℝ)) * gridLo L U M0 r v := fun v => by
        have hsub := gridHi_sub_gridLo (L := L) (U := U) hM0_1 hr v
        have hstep : (U v - L v) / (M0 : ℝ) ≤ (R_col / (M0 : ℝ)) * gridLo L U M0 r v := by
          have h1 : U v - L v ≤ c_hi * S := by
            linarith only [(mul_pos hlo hS_pos).trans_le (hLU v).1, (hLU v).2.2]
          have h2 : c_hi * S / (M0 : ℝ) = (R_col / (M0 : ℝ)) * (c_lo * S) := by
            dsimp [R_col]; field_simp [hlo.ne', hM0_pos.ne']
          calc (U v - L v) / (M0 : ℝ) ≤ c_hi * S / (M0 : ℝ) :=
                div_le_div_of_nonneg_right h1 hM0_pos.le
            _ = (R_col / (M0 : ℝ)) * (c_lo * S) := h2
            _ ≤ (R_col / (M0 : ℝ)) * gridLo L U M0 r v :=
                mul_le_mul_of_nonneg_left (hgrid_LU r hr v).1 (by positivity)
        linarith only [hsub, hstep]
      have hprod : N_hi r ≤ (1 + R_col / (M0 : ℝ)) ^ 3 * N_lo r := by
        calc (∏ v : InfinitePlace K7, gridHi L U M0 r v)
            ≤ ∏ v : InfinitePlace K7, ((1 + R_col / (M0 : ℝ)) * gridLo L U M0 r v) :=
              Finset.prod_le_prod₀
                (fun v _ => (mul_pos hlo hS_pos).le.trans
                  ((hgrid_LU r hr v).1.trans (hgrid_LU r hr v).2.1))
                (fun v _ => hcoord v)
          _ = (1 + R_col / (M0 : ℝ)) ^ 3 * N_lo r := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                card_inf_eq_deg, deg_K7]
      have hδ1 : R_col / (M0 : ℝ) ≤ 1 := (div_le_one hM0_pos).mpr hR_le_M0
      have hδ0 : 0 ≤ R_col / (M0 : ℝ) := by positivity
      have hcube : (1 + R_col / (M0 : ℝ)) ^ 3 ≤ 1 + K_sh / (M0 : ℝ) := by
        dsimp [K_sh]
        rw [show (7 * R_col) / (M0 : ℝ) = 7 * (R_col / (M0 : ℝ)) by ring]
        nlinarith only [sq_nonneg (R_col / (M0 : ℝ)), hδ0, hδ1]
      exact hprod.trans (mul_le_mul_of_nonneg_right hcube (hS_pos.le.trans (hNlo_ge_S r hr)))
    have hgrid_nrm : ∀ r ∈ gridIdx M0, ∀ x ∈ gridSubBox L U M0 r,
        N_lo r ≤ (CMGold.nrm x : ℝ) ∧ (CMGold.nrm x : ℝ) ≤ N_hi r := fun r hr x hx =>
      embBox_nrm_bounds
        (fun v => (mul_pos hlo hS_pos).trans_le (hgrid_LU r hr v).1)
        (subEmbBox_subset_embBox _ _ _ hx)
    -- Partition sum over gridIdx M0
    have hdisj := pairwiseDisjoint_gridSubBox hLU_le hM0_1
    have hdisj_filt : Set.PairwiseDisjoint (↑(gridIdx M0) : Set (InfinitePlace K7 → ℕ))
        (fun r => (gridSubBox L U M0 r).filter P_ann) :=
      fun r1 hr1 r2 hr2 hne =>
        (hdisj hr1 hr2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiu_filt : (embBox L U).filter P_ann =
        (gridIdx M0).biUnion (fun r => (gridSubBox L U M0 r).filter P_ann) := by
      rw [← biUnion_gridSubBox hLU_le hM0_1]
      ext k
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨⟨r, hr, hk⟩, hp⟩ => ⟨r, hr, hk, hp⟩,
        fun ⟨r, hr, hk, hp⟩ => ⟨⟨r, hr, hk⟩, hp⟩⟩
    rw [hbiu_filt, Finset.sum_biUnion hdisj_filt]
    let S_cell (r : InfinitePlace K7 → ℕ) : ℂ :=
      ∑ k ∈ (gridSubBox L U M0 r).filter P_ann, CMGold.qCharEval χ k
    change ‖∑ r ∈ gridIdx M0, S_cell r‖ ≤ _
    let IntIdx := (gridIdx M0).filter (fun r => (N1 : ℝ) ≤ N_lo r ∧ N_hi r < (N2 : ℝ))
    let ExtIdx := (gridIdx M0).filter (fun r => N_hi r < (N1 : ℝ) ∨ (N2 : ℝ) ≤ N_lo r)
    let Bdry1 := (gridIdx M0).filter (fun r => N_lo r < (N1 : ℝ) ∧ (N1 : ℝ) ≤ N_hi r)
    let Bdry2 := (gridIdx M0).filter (fun r => N_lo r < (N2 : ℝ) ∧ (N2 : ℝ) ≤ N_hi r)
    have hsplit_idx : (∑ r ∈ gridIdx M0, S_cell r) =
        (∑ r ∈ gridIdx M0 \ IntIdx, S_cell r) + (∑ r ∈ IntIdx, S_cell r) :=
      (Finset.sum_sdiff (Finset.filter_subset _ _)).symm
    -- Bound total embBox cardinality ≤ C_card * S^3
    have hcard_tot : ((embBox L U).card : ℝ) ≤ C_card * S ^ 3 := by
      have hLU_w : ∀ v, L v ≤ U v ∧ U v - L v ≤ c_hi * S := fun v =>
        ⟨(hLU v).2.1, by linarith only [(mul_pos hlo hS_pos).trans_le (hLU v).1, (hLU v).2.2]⟩
      have hb := (abs_le.mp (card_embBox_approx (by positivity) hLU_w)).2
      have hvol : (∏ v : InfinitePlace K7, (U v - L v)) / 7 ≤ c_hi ^ 3 * S ^ 3 := by
        have h1 : ∏ v : InfinitePlace K7, (U v - L v) ≤ (c_hi * S) ^ 3 := by
          calc ∏ v : InfinitePlace K7, (U v - L v)
              ≤ ∏ _v : InfinitePlace K7, (c_hi * S) :=
                Finset.prod_le_prod₀ (fun v _ => sub_nonneg.mpr (hLU_w v).1)
                  (fun v _ => (hLU_w v).2)
            _ = (c_hi * S) ^ 3 := by
                rw [Finset.prod_const, Finset.card_univ, card_inf_eq_deg, deg_K7]
        have h2 : (∏ v : InfinitePlace K7, (U v - L v)) / 7 ≤
            ∏ v : InfinitePlace K7, (U v - L v) :=
          div_le_self (Finset.prod_nonneg fun v _ => sub_nonneg.mpr (hLU_w v).1) (by norm_num)
        exact (h2.trans h1).trans_eq (mul_pow _ _ _)
      have h1_le : (1 : ℝ) ≤ c_hi ^ 2 * S ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hhi) (by nlinarith only [hS])
      have hS2_le_S3 : S ^ 2 ≤ S ^ 3 := by nlinarith only [sq_nonneg S, hS]
      have hc2S2 : c_hi ^ 2 * S ^ 2 ≤ c_hi ^ 2 * S ^ 3 :=
        mul_le_mul_of_nonneg_left hS2_le_S3 (sq_nonneg c_hi)
      dsimp [C_card]
      rw [mul_pow] at hb
      rw [show (c_hi ^ 3 + 1000 * c_hi ^ 2) * S ^ 3 =
        c_hi ^ 3 * S ^ 3 + 1000 * (c_hi ^ 2 * S ^ 3) by ring]
      linarith only [hb, hvol, h1_le, hc2S2]
    -- 1. Bound interior cells IntIdx
    have hint_bound : ‖∑ r ∈ IntIdx, S_cell r‖ ≤
        (8 * C_sub + K_sh * C_card) * S ^ 3 / (Real.log S) ^ A := by
      have hper_int : ∀ r ∈ IntIdx, ‖S_cell r‖ ≤
          (K_sh / ((M0 : ℝ) * Real.log S)) * ((gridSubBox L U M0 r).card : ℝ) +
            C_sub * S ^ 3 / (Real.log S) ^ A_sub := fun r hrI => by
        obtain ⟨hrG, hN1_r, hN2_r⟩ := Finset.mem_filter.mp hrI
        have hfilt_eq : (gridSubBox L U M0 r).filter P_ann =
            (gridSubBox L U M0 r).filter Prime := by
          ext k
          simp only [Finset.mem_filter, P_ann]
          refine ⟨fun ⟨hk, hp, _, _⟩ => ⟨hk, hp⟩, fun ⟨hk, hp⟩ => ⟨hk, hp, ?_, ?_⟩⟩
          · have hlo_k := (hgrid_nrm r hrG k hk).1
            exact_mod_cast (hN1_r.trans hlo_k)
          · have hhi_k := (hgrid_nrm r hrG k hk).2
            exact_mod_cast (hhi_k.trans_lt hN2_r)
        let L_r : ℝ := Real.log (N_lo r)
        have hLr_ge : Real.log S ≤ L_r :=
          Real.log_le_log hS_pos (hNlo_ge_S r hrG)
        have hLr_ge1 : 1 ≤ L_r := hlogS_ge1.trans hLr_ge
        have hLr_pos : 0 < L_r := zero_lt_one.trans_le hLr_ge1
        have hpwt_eq : ∑ x ∈ gridSubBox L U M0 r, (CMGold.pwt x : ℂ) * CMGold.qCharEval χ x =
            ∑ k ∈ (gridSubBox L U M0 r).filter Prime,
              (Real.log (CMGold.nrm k : ℝ) : ℂ) * CMGold.qCharEval χ k := by
          unfold CMGold.pwt
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hpx : Prime x <;> simp [hpx]
        have hdiff_r :
            ‖S_cell r - ((L_r : ℂ)⁻¹ *
              ∑ x ∈ gridSubBox L U M0 r, (CMGold.pwt x : ℂ) * CMGold.qCharEval χ x)‖ ≤
            (K_sh / ((M0 : ℝ) * Real.log S)) * ((gridSubBox L U M0 r).card : ℝ) := by
          dsimp [S_cell]
          rw [hfilt_eq, hpwt_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
          calc ‖∑ k ∈ (gridSubBox L U M0 r).filter Prime,
                (CMGold.qCharEval χ k -
                  (L_r : ℂ)⁻¹ * ((Real.log (CMGold.nrm k : ℝ) : ℂ) * CMGold.qCharEval χ k))‖
              ≤ ∑ k ∈ (gridSubBox L U M0 r).filter Prime,
                  ‖CMGold.qCharEval χ k -
                    (L_r : ℂ)⁻¹ * ((Real.log (CMGold.nrm k : ℝ) : ℂ) * CMGold.qCharEval χ k)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _k ∈ (gridSubBox L U M0 r).filter Prime,
                  (K_sh / ((M0 : ℝ) * Real.log S)) := by
                refine Finset.sum_le_sum fun k hk => ?_
                obtain ⟨hkB, _⟩ := Finset.mem_filter.mp hk
                obtain ⟨hk_lo, hk_hi⟩ := hgrid_nrm r hrG k hkB
                have hNlo_pos : 0 < N_lo r := hS_pos.trans_le (hNlo_ge_S r hrG)
                have hlog_lo : L_r ≤ Real.log (CMGold.nrm k : ℝ) :=
                  Real.log_le_log hNlo_pos hk_lo
                have hlog_hi : Real.log (CMGold.nrm k : ℝ) - L_r ≤ K_sh / (M0 : ℝ) := by
                  have h1 : Real.log (CMGold.nrm k : ℝ) ≤ Real.log (N_hi r) :=
                    Real.log_le_log (hNlo_pos.trans_le hk_lo) hk_hi
                  have h2 : Real.log (N_hi r) - L_r = Real.log (N_hi r / N_lo r) := by
                    dsimp [L_r]
                    rw [Real.log_div (lt_of_lt_of_le (hNlo_pos.trans_le hk_lo) hk_hi).ne'
                      hNlo_pos.ne']
                  have h3 : Real.log (N_hi r / N_lo r) ≤ N_hi r / N_lo r - 1 :=
                    Real.log_le_sub_one_of_pos
                      (div_pos (lt_of_lt_of_le (hNlo_pos.trans_le hk_lo) hk_hi) hNlo_pos)
                  have h4 : N_hi r / N_lo r - 1 ≤ K_sh / (M0 : ℝ) := by
                    have hd' := (div_le_iff₀ hNlo_pos).mpr (hNhi_ratio r hrG)
                    linarith only [hd']
                  linarith only [h1, h2, h3, h4]
                have hfac : CMGold.qCharEval χ k -
                      (L_r : ℂ)⁻¹ * ((Real.log (CMGold.nrm k : ℝ) : ℂ) * CMGold.qCharEval χ k) =
                    (((1 - Real.log (CMGold.nrm k : ℝ) / L_r : ℝ) : ℂ)) * CMGold.qCharEval χ k := by
                  push_cast; ring
                rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
                refine (mul_le_of_le_one_right (abs_nonneg _)
                  (CMGold.norm_qCharEval_le_one hd χ k)).trans ?_
                have habs_eq : |1 - Real.log (CMGold.nrm k : ℝ) / L_r| =
                    (Real.log (CMGold.nrm k : ℝ) - L_r) / L_r := by
                  have hrew : 1 - Real.log (CMGold.nrm k : ℝ) / L_r =
                      -((Real.log (CMGold.nrm k : ℝ) - L_r) / L_r) := by
                    field_simp [hLr_pos.ne']; ring
                  rw [hrew, abs_neg,
                    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hlog_lo) hLr_pos.le)]
                rw [habs_eq]
                calc (Real.log (CMGold.nrm k : ℝ) - L_r) / L_r
                    ≤ (K_sh / (M0 : ℝ)) / Real.log S :=
                      div_le_div₀ (by dsimp [K_sh]; positivity) hlog_hi hlogS_pos hLr_ge
                  _ = K_sh / ((M0 : ℝ) * Real.log S) := div_div _ _ _
            _ = (((gridSubBox L U M0 r).filter Prime).card : ℝ) *
                  (K_sh / ((M0 : ℝ) * Real.log S)) := by simp
            _ ≤ ((gridSubBox L U M0 r).card : ℝ) * (K_sh / ((M0 : ℝ) * Real.log S)) :=
                mul_le_mul_of_nonneg_right
                  (by exact_mod_cast Finset.card_filter_le _ _)
                  (by dsimp [K_sh]; positivity)
            _ = (K_sh / ((M0 : ℝ) * Real.log S)) * ((gridSubBox L U M0 r).card : ℝ) :=
                mul_comm _ _
        have hsw_r :
            ‖(L_r : ℂ)⁻¹ *
              ∑ x ∈ gridSubBox L U M0 r, (CMGold.pwt x : ℂ) * CMGold.qCharEval χ x‖ ≤
            C_sub * S ^ 3 / (Real.log S) ^ A_sub := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLr_pos]
          have hinv_le1 : L_r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hLr_ge1
          exact (mul_le_of_le_one_left (norm_nonneg _) hinv_le1).trans
            (hsw_sub hS (gridClosed M0 r) (hgrid_LU r hrG) hd hd_le χ hχ)
        have htri_r := norm_le_norm_sub_add (S_cell r)
          ((L_r : ℂ)⁻¹ * ∑ x ∈ gridSubBox L U M0 r, (CMGold.pwt x : ℂ) * CMGold.qCharEval χ x)
        exact htri_r.trans (add_le_add hdiff_r hsw_r)
      have hsum_cards : ∑ r ∈ IntIdx, ((gridSubBox L U M0 r).card : ℝ) ≤
          ((embBox L U).card : ℝ) := by
        have h1 : ∑ r ∈ IntIdx, ((gridSubBox L U M0 r).card : ℝ) ≤
            ∑ r ∈ gridIdx M0, ((gridSubBox L U M0 r).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _)
        have h2 : ∑ r ∈ gridIdx M0, (gridSubBox L U M0 r).card = (embBox L U).card := by
          rw [← Finset.card_biUnion hdisj, biUnion_gridSubBox hLU_le hM0_1]
        exact h1.trans_eq (by exact_mod_cast h2)
      have hint_card : (IntIdx.card : ℝ) ≤ (M0 : ℝ) ^ 3 := by
        have h1 : IntIdx.card ≤ (gridIdx M0).card := Finset.card_filter_le _ _
        rw [card_gridIdx] at h1
        exact_mod_cast h1
      have hterm1 : (K_sh / ((M0 : ℝ) * Real.log S)) *
            ∑ r ∈ IntIdx, ((gridSubBox L U M0 r).card : ℝ) ≤
          K_sh * C_card * S ^ 3 / (Real.log S) ^ A := by
        have hM0_log : (Real.log S) ^ A ≤ (M0 : ℝ) * Real.log S :=
          hpowA_le_M0.trans (le_mul_of_one_le_right hM0_pos.le hlogS_ge1)
        calc (K_sh / ((M0 : ℝ) * Real.log S)) *
              ∑ r ∈ IntIdx, ((gridSubBox L U M0 r).card : ℝ)
            ≤ (K_sh / ((Real.log S) ^ A)) * (C_card * S ^ 3) :=
              mul_le_mul (div_le_div_of_nonneg_left (by dsimp [K_sh]; positivity) hden_pos hM0_log)
                (hsum_cards.trans hcard_tot) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
                (by dsimp [K_sh]; positivity)
          _ = K_sh * C_card * S ^ 3 / (Real.log S) ^ A := by ring
      have hterm2 : (IntIdx.card : ℝ) * (C_sub * S ^ 3 / (Real.log S) ^ A_sub) ≤
          8 * C_sub * S ^ 3 / (Real.log S) ^ A := by
        have hM3 : (M0 : ℝ) ^ 3 ≤ 8 * (Real.log S) ^ (3 * m_exp) := by
          calc (M0 : ℝ) ^ 3 ≤ (2 * (Real.log S) ^ m_exp) ^ 3 :=
                pow_le_pow_left₀ hM0_pos.le hM0_le2 3
            _ = 8 * (Real.log S) ^ (3 * m_exp) := by
                rw [mul_pow, ← pow_mul, mul_comm m_exp 3]; norm_num
        have hden_sub : (Real.log S) ^ (3 * m_exp) * (Real.log S) ^ A ≤
            (Real.log S) ^ A_sub := by
          dsimp [A_sub]
          rw [Real.rpow_natCast, pow_add]
          exact mul_le_mul_of_nonneg_left hpowA_le (by positivity)
        calc (IntIdx.card : ℝ) * (C_sub * S ^ 3 / (Real.log S) ^ A_sub)
            ≤ (8 * (Real.log S) ^ (3 * m_exp)) * (C_sub * S ^ 3) /
                ((Real.log S) ^ (3 * m_exp) * (Real.log S) ^ A) := by
              rw [mul_div_assoc']
              exact div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right (hint_card.trans hM3) (by positivity))
                (by positivity) hden_sub
          _ = 8 * C_sub * S ^ 3 / (Real.log S) ^ A := by
              have hpow_ne : (Real.log S) ^ (3 * m_exp) ≠ 0 := (pow_pos hlogS_pos _).ne'
              field_simp [hpow_ne, hden_pos.ne']
      calc ‖∑ r ∈ IntIdx, S_cell r‖
          ≤ ∑ r ∈ IntIdx, ‖S_cell r‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ IntIdx,
              ((K_sh / ((M0 : ℝ) * Real.log S)) * ((gridSubBox L U M0 r).card : ℝ) +
                C_sub * S ^ 3 / (Real.log S) ^ A_sub) := Finset.sum_le_sum hper_int
        _ = (K_sh / ((M0 : ℝ) * Real.log S)) * (∑ r ∈ IntIdx, ((gridSubBox L U M0 r).card : ℝ)) +
              (IntIdx.card : ℝ) * (C_sub * S ^ 3 / (Real.log S) ^ A_sub) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ K_sh * C_card * S ^ 3 / (Real.log S) ^ A +
              8 * C_sub * S ^ 3 / (Real.log S) ^ A := (add_le_add hterm1 hterm2)
        _ = (8 * C_sub + K_sh * C_card) * S ^ 3 / (Real.log S) ^ A := by ring
    -- 2. Bound single boundary set Bdry(N0) for any N0 : ℕ
    have hbdry_one : ∀ N0 : ℕ,
        (((((gridIdx M0).filter (fun r => N_lo r < (N0 : ℝ) ∧ (N0 : ℝ) ≤ N_hi r)).biUnion
          (gridSubBox L U M0)).card : ℕ) : ℝ) ≤
        (W_col ^ 3 + 2 * (500 + 500 * W_col ^ 2) * C_sq) * S ^ 3 / (Real.log S) ^ A :=
      fun N0 => by
        let B0 := (gridIdx M0).filter (fun r => N_lo r < (N0 : ℝ) ∧ (N0 : ℝ) ≤ N_hi r)
        by_cases hneB : B0.Nonempty
        · obtain ⟨r0, hr0⟩ := hneB
          obtain ⟨hr0G, hNlo_lt, _⟩ := Finset.mem_filter.mp hr0
          have hN0_pos : (0 : ℝ) < (N0 : ℝ) :=
            lt_trans (lt_of_lt_of_le hS_pos (hNlo_ge_S r0 hr0G)) hNlo_lt
          have hfac_pos : 0 < 1 + K_sh / (M0 : ℝ) := by dsimp [K_sh]; positivity
          let T_lo0 : ℝ := (N0 : ℝ) / (1 + K_sh / (M0 : ℝ))
          let T_hi0 : ℝ := (1 + K_sh / (M0 : ℝ)) * (N0 : ℝ)
          have hTlo0_pos : 0 < T_lo0 := div_pos hN0_pos hfac_pos
          have hThi0_le : T_hi0 ≤ (1 + K_sh2 / (M0 : ℝ)) * T_lo0 := by
            have hM1 : (1 : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast hM0_1
            have _hK_nn : 0 ≤ K_sh := by dsimp [K_sh]; positivity
            have hsq_le : (1 + K_sh / (M0 : ℝ)) ^ 2 ≤ 1 + K_sh2 / (M0 : ℝ) := by
              have hdiv_le : (K_sh / (M0 : ℝ)) ^ 2 ≤ K_sh ^ 2 / (M0 : ℝ) := by
                rw [div_pow]
                exact div_le_div_of_nonneg_left (sq_nonneg K_sh) hM0_pos
                  (by nlinarith only [hM1])
              dsimp [K_sh2]
              linarith only [hdiv_le, show (1 + K_sh / (M0 : ℝ)) ^ 2 =
                1 + (2 * K_sh) / (M0 : ℝ) + (K_sh / (M0 : ℝ)) ^ 2 by ring,
                show (2 * K_sh + K_sh ^ 2) / (M0 : ℝ) =
                (2 * K_sh) / (M0 : ℝ) + K_sh ^ 2 / (M0 : ℝ) by ring]
            calc T_hi0 = (1 + K_sh / (M0 : ℝ)) ^ 2 * T_lo0 := by
                  dsimp [T_hi0, T_lo0]; field_simp [hfac_pos.ne']
              _ ≤ (1 + K_sh2 / (M0 : ℝ)) * T_lo0 :=
                  mul_le_mul_of_nonneg_right hsq_le hTlo0_pos.le
          have hsub_shell : B0.biUnion (gridSubBox L U M0) ⊆
              (embBox L U).filter (fun x =>
                T_lo0 ≤ (CMGold.nrm x : ℝ) ∧ (CMGold.nrm x : ℝ) ≤ T_hi0) := by
            intro x hx
            obtain ⟨r, hrB0, hx_r⟩ := Finset.mem_biUnion.mp hx
            obtain ⟨hrG, hlt_N0, hle_Nhi⟩ := Finset.mem_filter.mp hrB0
            have hx_box : x ∈ embBox L U := by
              rw [← biUnion_gridSubBox hLU_le hM0_1]
              exact Finset.mem_biUnion.mpr ⟨r, hrG, hx_r⟩
            obtain ⟨hn_lo, hn_hi⟩ := hgrid_nrm r hrG x hx_r
            have hrat := hNhi_ratio r hrG
            have h1 : T_lo0 ≤ N_lo r :=
              (div_le_iff₀ hfac_pos).mpr (hle_Nhi.trans (hrat.trans_eq (mul_comm _ _)))
            have h2 : N_hi r ≤ T_hi0 :=
              hrat.trans (mul_le_mul_of_nonneg_left hlt_N0.le hfac_pos.le)
            exact Finset.mem_filter.mpr ⟨hx_box, h1.trans hn_lo, hn_hi.trans h2⟩
          have hshell := card_embBox_norm_shell_le hlo hhi hS hLU hM0_1 hM0_le_S
            hTlo0_pos (by dsimp [K_sh2, K_sh]; positivity) hThi0_le
          have hcard_le : (((B0.biUnion (gridSubBox L U M0)).card : ℕ) : ℝ) ≤
              W_col ^ 3 * S ^ 3 / (M0 : ℝ) + (500 + 500 * W_col ^ 2) * S ^ 2 :=
            (by exact_mod_cast Finset.card_le_card hsub_shell :
              (((B0.biUnion (gridSubBox L U M0)).card : ℕ) : ℝ) ≤ _).trans hshell
          have hW1 : W_col ^ 3 * S ^ 3 / (M0 : ℝ) ≤ W_col ^ 3 * S ^ 3 / (Real.log S) ^ A :=
            div_le_div_of_nonneg_left (by dsimp [W_col, C_w, K_sh2, K_sh]; positivity)
              hden_pos hpowA_le_M0
          have hW2 : (500 + 500 * W_col ^ 2) * S ^ 2 ≤
              2 * (500 + 500 * W_col ^ 2) * C_sq * S ^ 3 / (Real.log S) ^ A := by
            have hS2 : S ^ 2 ≤ 2 * (S ^ 2 * Real.log S) := by
              have : (1 : ℝ) ≤ 2 * Real.log S := by linarith only [hlogS_ge1]
              nlinarith only [sq_nonneg S, this]
            calc (500 + 500 * W_col ^ 2) * S ^ 2
                ≤ (500 + 500 * W_col ^ 2) * (2 * (S ^ 2 * Real.log S)) :=
                  mul_le_mul_of_nonneg_left hS2 (by positivity)
              _ ≤ (500 + 500 * W_col ^ 2) * (2 * (C_sq * S ^ 3 / (Real.log S) ^ A)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (sq_mul_log_le_cube_div_log_rpow7 hS hA)
                      (by norm_num)) (by positivity)
              _ = 2 * (500 + 500 * W_col ^ 2) * C_sq * S ^ 3 / (Real.log S) ^ A := by ring
          calc (((B0.biUnion (gridSubBox L U M0)).card : ℕ) : ℝ)
              ≤ W_col ^ 3 * S ^ 3 / (Real.log S) ^ A +
                  2 * (500 + 500 * W_col ^ 2) * C_sq * S ^ 3 / (Real.log S) ^ A :=
                hcard_le.trans (add_le_add hW1 hW2)
            _ = (W_col ^ 3 + 2 * (500 + 500 * W_col ^ 2) * C_sq) * S ^ 3 / (Real.log S) ^ A := by
                ring
        · change (((B0.biUnion (gridSubBox L U M0)).card : ℕ) : ℝ) ≤ _
          rw [Finset.not_nonempty_iff_eq_empty.mp hneB, Finset.biUnion_empty, Finset.card_empty,
            Nat.cast_zero]
          have : 0 ≤ W_col ^ 3 := by dsimp [W_col, C_w, K_sh2, K_sh]; positivity
          positivity
    -- 3. Combine exterior (= 0) and boundary (⊆ Bdry1 ∪ Bdry2) cells on gridIdx M0 \ IntIdx
    have hcomp_bound : ‖∑ r ∈ gridIdx M0 \ IntIdx, S_cell r‖ ≤
        2 * (W_col ^ 3 + 2 * (500 + 500 * W_col ^ 2) * C_sq) * S ^ 3 / (Real.log S) ^ A := by
      have hext_zero : ∀ r ∈ ExtIdx, S_cell r = 0 := fun r hrE => by
        obtain ⟨hrG, hExt⟩ := Finset.mem_filter.mp hrE
        dsimp [S_cell]
        refine Finset.sum_eq_zero fun k hk => ?_
        obtain ⟨hkB, _, hk1, hk2⟩ := Finset.mem_filter.mp hk
        obtain ⟨hn_lo, hn_hi⟩ := hgrid_nrm r hrG k hkB
        rcases hExt with hlt1 | hge2
        · exfalso
          have h1 : (N1 : ℝ) ≤ (CMGold.nrm k : ℝ) := by exact_mod_cast hk1
          linarith only [h1, hn_hi, hlt1]
        · exfalso
          have h2 : (CMGold.nrm k : ℝ) < (N2 : ℝ) := by exact_mod_cast hk2
          linarith only [h2, hn_lo, hge2]
      have hper_comp : ∀ r ∈ gridIdx M0 \ IntIdx,
          ‖S_cell r‖ ≤ if r ∈ Bdry1 ∪ Bdry2 then ((gridSubBox L U M0 r).card : ℝ) else 0 :=
        fun r hrC => by
          obtain ⟨hrG, hnotI⟩ := Finset.mem_sdiff.mp hrC
          by_cases hrE : r ∈ ExtIdx
          · rw [hext_zero r hrE, norm_zero]
            split_ifs <;> positivity
          · have hrB : r ∈ Bdry1 ∪ Bdry2 := by
              have hnI : ¬ ((N1 : ℝ) ≤ N_lo r ∧ N_hi r < (N2 : ℝ)) := fun h =>
                hnotI (Finset.mem_filter.mpr ⟨hrG, h⟩)
              have hnE : ¬ (N_hi r < (N1 : ℝ) ∨ (N2 : ℝ) ≤ N_lo r) := fun h =>
                hrE (Finset.mem_filter.mpr ⟨hrG, h⟩)
              rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
              by_cases h1 : N_lo r < (N1 : ℝ)
              · exact Or.inl ⟨hrG, h1, by push Not at hnE; exact hnE.1⟩
              · push Not at h1 hnE
                have h2 : (N2 : ℝ) ≤ N_hi r := by
                  by_contra hlt2; push Not at hlt2
                  exact hnI ⟨h1, hlt2⟩
                exact Or.inr ⟨hrG, hnE.2, h2⟩
            rw [ite_eq_left hrB]
            dsimp [S_cell]
            calc ‖∑ k ∈ (gridSubBox L U M0 r).filter P_ann, CMGold.qCharEval χ k‖
                ≤ ∑ k ∈ (gridSubBox L U M0 r).filter P_ann, ‖CMGold.qCharEval χ k‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ _k ∈ (gridSubBox L U M0 r).filter P_ann, (1 : ℝ) :=
                  Finset.sum_le_sum fun k _ => CMGold.norm_qCharEval_le_one hd χ k
              _ = (((gridSubBox L U M0 r).filter P_ann).card : ℝ) := by simp
              _ ≤ ((gridSubBox L U M0 r).card : ℝ) := by
                  exact_mod_cast Finset.card_filter_le _ _
      have hsum_bdry : ∑ r ∈ gridIdx M0 \ IntIdx,
            (if r ∈ Bdry1 ∪ Bdry2 then ((gridSubBox L U M0 r).card : ℝ) else 0) ≤
          ∑ r ∈ Bdry1, ((gridSubBox L U M0 r).card : ℝ) +
            ∑ r ∈ Bdry2, ((gridSubBox L U M0 r).card : ℝ) := by
        rw [← Finset.sum_filter]
        have hsub_u : (gridIdx M0 \ IntIdx).filter (fun r => r ∈ Bdry1 ∪ Bdry2) ⊆
            Bdry1 ∪ Bdry2 := fun _ hr => (Finset.mem_filter.mp hr).2
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_u
          (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
        have hun : ∑ r ∈ Bdry1 ∪ Bdry2, ((gridSubBox L U M0 r).card : ℝ) +
            ∑ r ∈ Bdry1 ∩ Bdry2, ((gridSubBox L U M0 r).card : ℝ) =
            ∑ r ∈ Bdry1, ((gridSubBox L U M0 r).card : ℝ) +
              ∑ r ∈ Bdry2, ((gridSubBox L U M0 r).card : ℝ) :=
          Finset.sum_union_inter
        have hint_nn : 0 ≤ ∑ r ∈ Bdry1 ∩ Bdry2, ((gridSubBox L U M0 r).card : ℝ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        linarith only [hun, hint_nn]
      have hbiu1 : ∑ r ∈ Bdry1, ((gridSubBox L U M0 r).card : ℝ) =
          (((Bdry1.biUnion (gridSubBox L U M0)).card : ℕ) : ℝ) := by
        have h1 : ∑ r ∈ Bdry1, (gridSubBox L U M0 r).card =
            (Bdry1.biUnion (gridSubBox L U M0)).card :=
          (Finset.card_biUnion
            (hdisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).symm
        exact_mod_cast h1
      have hbiu2 : ∑ r ∈ Bdry2, ((gridSubBox L U M0 r).card : ℝ) =
          (((Bdry2.biUnion (gridSubBox L U M0)).card : ℕ) : ℝ) := by
        have h1 : ∑ r ∈ Bdry2, (gridSubBox L U M0 r).card =
            (Bdry2.biUnion (gridSubBox L U M0)).card :=
          (Finset.card_biUnion
            (hdisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).symm
        exact_mod_cast h1
      calc ‖∑ r ∈ gridIdx M0 \ IntIdx, S_cell r‖
          ≤ ∑ r ∈ gridIdx M0 \ IntIdx, ‖S_cell r‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ gridIdx M0 \ IntIdx,
              (if r ∈ Bdry1 ∪ Bdry2 then ((gridSubBox L U M0 r).card : ℝ) else 0) :=
            Finset.sum_le_sum hper_comp
        _ ≤ ∑ r ∈ Bdry1, ((gridSubBox L U M0 r).card : ℝ) +
              ∑ r ∈ Bdry2, ((gridSubBox L U M0 r).card : ℝ) := hsum_bdry
        _ ≤ (W_col ^ 3 + 2 * (500 + 500 * W_col ^ 2) * C_sq) * S ^ 3 / (Real.log S) ^ A +
              (W_col ^ 3 + 2 * (500 + 500 * W_col ^ 2) * C_sq) * S ^ 3 / (Real.log S) ^ A := by
            rw [hbiu1, hbiu2]
            exact add_le_add (hbdry_one N1) (hbdry_one N2)
        _ = 2 * (W_col ^ 3 + 2 * (500 + 500 * W_col ^ 2) * C_sq) * S ^ 3 / (Real.log S) ^ A := by
            ring
    rw [hsplit_idx]
    have htot : ‖(∑ r ∈ gridIdx M0 \ IntIdx, S_cell r) + (∑ r ∈ IntIdx, S_cell r)‖ ≤
        C_large * S ^ 3 / (Real.log S) ^ A := by
      calc _ ≤ ‖∑ r ∈ gridIdx M0 \ IntIdx, S_cell r‖ + ‖∑ r ∈ IntIdx, S_cell r‖ :=
            norm_add_le _ _
        _ ≤ 2 * (W_col ^ 3 + 2 * (500 + 500 * W_col ^ 2) * C_sq) * S ^ 3 / (Real.log S) ^ A +
              (8 * C_sub + K_sh * C_card) * S ^ 3 / (Real.log S) ^ A :=
            (add_le_add hcomp_bound hint_bound)
        _ = C_large * S ^ 3 / (Real.log S) ^ A := by dsimp [C_large]; ring
    exact htot.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C_small C_large) (by positivity)) hden_pos.le)
  · -- Small-S regime: 2 ≤ S < S0
    push Not at hlarge
    have hS_le : S ≤ S0 := hlarge.le
    have hlogS_le : Real.log S ≤ Real.log S0 := Real.log_le_log hS_pos hS_le
    have hLU_w : ∀ v, L v ≤ U v ∧ U v - L v ≤ c_hi * S := fun v =>
      ⟨(hLU v).2.1, by linarith only [(mul_pos hlo hS_pos).trans_le (hLU v).1, (hLU v).2.2]⟩
    have hcard : ((embBox L U).card : ℝ) ≤ M_small := by
      have hb := (abs_le.mp (card_embBox_approx (by positivity) hLU_w)).2
      have hprod : (∏ v : InfinitePlace K7, (U v - L v)) / 7 ≤ (c_hi * S0) ^ 3 := by
        have h1 : ∏ v : InfinitePlace K7, (U v - L v) ≤ (c_hi * S) ^ 3 := by
          calc ∏ v : InfinitePlace K7, (U v - L v)
              ≤ ∏ _v : InfinitePlace K7, (c_hi * S) :=
                Finset.prod_le_prod₀ (fun v _ => sub_nonneg.mpr (hLU_w v).1)
                  (fun v _ => (hLU_w v).2)
            _ = (c_hi * S) ^ 3 := by
                rw [Finset.prod_const, Finset.card_univ, card_inf_eq_deg, deg_K7]
        have h2 : (c_hi * S) ^ 3 ≤ (c_hi * S0) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hS_le (by positivity)) 3
        have h3 : (∏ v : InfinitePlace K7, (U v - L v)) / 7 ≤
            ∏ v : InfinitePlace K7, (U v - L v) :=
          div_le_self (Finset.prod_nonneg fun v _ => sub_nonneg.mpr (hLU_w v).1) (by norm_num)
        exact h3.trans (h1.trans h2)
      have hsq : (c_hi * S) ^ 2 ≤ (c_hi * S0) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hS_le (by positivity)) 2
      dsimp [M_small]
      linarith only [hb, hprod, hsq]
    have hsum_le : ‖∑ k ∈ (embBox L U).filter P_ann, CMGold.qCharEval χ k‖ ≤ M_small := by
      calc ‖∑ k ∈ (embBox L U).filter P_ann, CMGold.qCharEval χ k‖
          ≤ ∑ k ∈ (embBox L U).filter P_ann, ‖CMGold.qCharEval χ k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ (embBox L U).filter P_ann, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => CMGold.norm_qCharEval_le_one hd χ k
        _ = (((embBox L U).filter P_ann).card : ℝ) := by simp
        _ ≤ ((embBox L U).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        _ ≤ M_small := hcard
    have hS3_ge8 : (8 : ℝ) ≤ S ^ 3 := by
      have h23 : (8 : ℝ) = 2 ^ 3 := by norm_num
      rw [h23]; exact pow_le_pow_left₀ (by norm_num) hS 3
    have hpowA : (Real.log S) ^ A ≤ (Real.log S0) ^ A :=
      Real.rpow_le_rpow hlogS_pos.le hlogS_le hA.le
    have hM_le : M_small ≤ C_small * S ^ 3 / (Real.log S) ^ A := by
      rw [le_div_iff₀ hden_pos]
      have hM_nn : 0 ≤ M_small := by dsimp [M_small]; positivity
      calc M_small * (Real.log S) ^ A
          ≤ M_small * (Real.log S0) ^ A := mul_le_mul_of_nonneg_left hpowA hM_nn
        _ = (M_small * (Real.log S0) ^ A / 8) * 8 := by ring
        _ ≤ C_small * S ^ 3 := by
            refine mul_le_mul ?_ hS3_ge8 (by norm_num) hC_small_pos.le
            dsimp [C_small]; linarith only
    exact (hsum_le.trans hM_le).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C_small C_large) (by positivity)) hden_pos.le)

end Shanks7
end
