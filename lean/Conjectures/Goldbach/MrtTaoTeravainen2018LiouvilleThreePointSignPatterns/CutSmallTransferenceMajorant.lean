import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.CutSmallTransferenceChangeVar
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.CutSmallTransferenceGowers
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.CutSmallTransferenceDenseModel
import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.HarmonicSquarefree

/-!
# Selberg Order-4 Majorant and Dense Model for W-Tricked von Mangoldt

Pure Mathlib module (zero `Main`, zero `P792`):
- `selberg4*`, `gtNu4`, and `GtNuLinearForms4Prop` (definitionally identical to
  `GreenTao.gtNu_linear_forms 4 (by omega)` by `rfl`),
- `primeDenseModel_of_gtNuLinearForms4`: produces a `C0`-bounded dense model (`C0 = 8192`)
  for `wTrickedLamOnZMod` in `CutSmall3` using `denseModel3_proved`, `TZPS.sqfHarmonic_approx`,
  `cutSmall3_sub_one_of_linearForms4`, and `Chebyshev.psi_sub_theta_le`.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real

noncomputable section

abbrev selberg4Supp (W R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter (fun d => Squarefree d ∧ Nat.Coprime d W)

abbrev selberg4G (W R : ℕ) : ℝ := TZPS.sqfHarmonic W R

abbrev selberg4Z (W R e : ℕ) : ℝ :=
  if e ∈ selberg4Supp W R then
    (ArithmeticFunction.moebius e : ℝ) / ((e.totient : ℝ) * selberg4G W R)
  else 0

abbrev selberg4Lam (W R d : ℕ) : ℝ :=
  (d : ℝ) * ∑ e ∈ (selberg4Supp W R).filter (fun e => d ∣ e),
    (ArithmeticFunction.moebius (e / d) : ℝ) * selberg4Z W R e

abbrev selberg4Sum (W R m : ℕ) : ℝ :=
  ∑ d ∈ (selberg4Supp W R).filter (fun d => d ∣ m), selberg4Lam W R d

abbrev selberg4Nu (W R b n : ℕ) : ℝ :=
  selberg4G W R * selberg4Sum W R (W * n + b) ^ 2

abbrev gtExpo4 : ℕ := 16 * 4 * 2 ^ 4

abbrev gtR4 (N : ℕ) : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / (gtExpo4 : ℝ))⌋₊

abbrev gtW4 (w : ℕ) : ℕ := TZPS.primorial w

abbrev gtNu4 (w N b : ℕ) (x : ZMod N) : ℝ :=
  selberg4Nu (gtW4 w) (gtR4 N) b x.val

/-- Exact type of `GreenTao.gtNu_linear_forms 4 (by omega)` (definitionally equal by `rfl`). -/
def GtNuLinearForms4Prop : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N.Prime → N₀ ≤ N →
      ∀ b : ℕ, b < gtW4 w → Nat.Coprime b (gtW4 w) →
        LinearForms4 N (gtNu4 w N b) η

lemma gtW4_eq_primorialW (w : ℕ) : gtW4 w = primorialW w := by
  unfold gtW4 TZPS.primorial primorialW
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨by omega, h2⟩, hp⟩,
    fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨hp.two_le, h2⟩, hp⟩⟩

private lemma selberg4G_pos {W R : ℕ} (hR : 1 ≤ R) : 0 < selberg4G W R := by
  unfold selberg4G TZPS.sqfHarmonic
  have h1 : (1 : ℕ) ∈ selberg4Supp W R :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one, Nat.coprime_one_left W⟩
  have hle := Finset.single_le_sum (f := fun d : ℕ => (1 : ℝ) / (d.totient : ℝ))
    (fun _ _ => by positivity) h1
  simp only [Nat.totient_one, Nat.cast_one, div_one] at hle
  linarith

private lemma selberg4Nu_nonneg (W R b n : ℕ) : 0 ≤ selberg4Nu W R b n :=
  mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg _)

private lemma selberg4Lam_one {W R : ℕ} (hR : 1 ≤ R) : selberg4Lam W R 1 = 1 := by
  have hG := selberg4G_pos (W := W) hR
  unfold selberg4Lam
  rw [Finset.filter_true_of_mem (fun e _ => one_dvd e), Nat.cast_one, one_mul]
  have hpt : ∀ e ∈ selberg4Supp W R,
      (ArithmeticFunction.moebius (e / 1) : ℝ) * selberg4Z W R e =
        ((1 : ℝ) / (e.totient : ℝ)) / selberg4G W R := fun e he => by
    unfold selberg4Z
    rw [Nat.div_one, ite_eq_left he, ← mul_div_assoc, ← sq,
      TZPS.moebius_sq_of_squarefree (Finset.mem_filter.mp he).2.1, div_div]
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_div]
  exact div_self hG.ne'

private lemma selberg4Nu_of_prime {W R b n : ℕ} (hR1 : 1 ≤ R)
    (hp : (W * n + b).Prime) (hR : R < W * n + b) :
    selberg4Nu W R b n = selberg4G W R := by
  unfold selberg4Nu selberg4Sum
  have hfilt : (selberg4Supp W R).filter (fun d => d ∣ W * n + b) = {1} := by
    ext d; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hdvd⟩
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · rfl
      · have := (Finset.mem_Icc.mp hd.1).2; omega
    · rintro rfl
      exact ⟨⟨Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩, squarefree_one, Nat.coprime_one_left W⟩, one_dvd _⟩
  rw [hfilt, Finset.sum_singleton, selberg4Lam_one hR1]; ring

private lemma log_le_four_rpow_quarter {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
  have hy0 : 0 < y := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 (1 / 4 : ℝ))
  rw [Real.log_rpow hy0] at h
  linarith

set_option maxHeartbeats 800000 in
/-- Combining `GtNuLinearForms4Prop`, `denseModel3_proved`, `TZPS.sqfHarmonic_approx`,
and `Chebyshev.psi_sub_theta_le` produces a `C0`-bounded dense model `g` for
`wTrickedLamOnZMod` in `CutSmall3`, with absolute constant `C0 = 8 * gtExpo4 = 8192`. -/
theorem primeDenseModel_of_gtNuLinearForms4 (hGtLF : GtNuLinearForms4Prop) :
    ∀ ε : ℝ, 0 < ε →
      ∃ w₀ : ℕ, 2 ≤ w₀ ∧ ∀ w : ℕ, w₀ ≤ w →
        ∃ P₀ : ℕ, 5 ≤ P₀ ∧ ∀ (P : ℕ) [NeZero P], P.Prime → P₀ ≤ P →
          ∀ (H b : ℕ), 1 ≤ H → H < P → b < primorialW w → Nat.Coprime b (primorialW w) →
            ∃ g : ZMod P → ℝ,
              (∀ x, 0 ≤ g x ∧ g x ≤ 8 * (gtExpo4 : ℝ)) ∧
              CutSmall3 P (fun x => wTrickedLamOnZMod w b H P x - g x) ε := by
  intro ε hε
  set C0 : ℝ := 8 * (gtExpo4 : ℝ)
  have hC0_pos : 0 < C0 := by dsimp only [C0, gtExpo4]; positivity
  obtain ⟨ε', hε', hDM⟩ := denseModel3_proved (ε / (2 * C0)) (by positivity)
  set η : ℝ := (ε' / 2) ^ 8 / 256
  have hη_pos : 0 < η := by positivity
  obtain ⟨w_lf, hLF⟩ := hGtLF η hη_pos
  refine ⟨max w_lf 2, le_max_right _ _, fun w hw => ?_⟩
  obtain ⟨N₀, hLFw⟩ := hLF w (le_trans (le_max_left _ _) hw)
  set W : ℕ := primorialW w
  have hW_pos : 0 < W := primorialW_pos w
  have hW_posR : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW_pos
  have hφ_pos : 0 < W.totient := Nat.totient_pos.mpr hW_pos
  have hφ_posR : (0 : ℝ) < (W.totient : ℝ) := Nat.cast_pos.mpr hφ_pos
  obtain ⟨C_W, hC_W, hsqf⟩ := TZPS.sqfHarmonic_approx hW_pos
  let Lmin : ℝ := max (4 * (gtExpo4 : ℝ) * Real.log 2)
    (4 * (gtExpo4 : ℝ) * C_W * ((W : ℝ) / (W.totient : ℝ)))
  let P₀ : ℕ := max (max N₀ 5) (max (W + 2) (max ⌈Real.exp Lmin⌉₊ (⌈(48 * (W : ℝ) / ε) ^ (4 : ℕ)⌉₊ + 1)))
  refine ⟨P₀, le_trans (le_max_right _ _) (le_max_left _ _), fun P _ hPp hP₀ H b hH1 hHP hb hbcop => ?_⟩
  have hPN₀ : N₀ ≤ P := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP₀
  have hP5 : 5 ≤ P := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP₀
  have hPW : W + 2 ≤ P := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hP₀)
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hPp.pos
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
  have hlogP_ge : Lmin ≤ Real.log (P : ℝ) := by
    have h1 : Real.exp Lmin ≤ (P : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hP₀))))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hR1 : 1 ≤ gtR4 P := Nat.le_floor (Real.one_le_rpow hP1 (by positivity))
  have hR1R : (1 : ℝ) ≤ (gtR4 P : ℝ) := by exact_mod_cast hR1
  have hG_lower : ((W.totient : ℝ) / (W : ℝ)) * (1 / (4 * (gtExpo4 : ℝ))) * Real.log (P : ℝ) ≤
      selberg4G W (gtR4 P) := by
    have h2R : (P : ℝ) ^ ((1 : ℝ) / (gtExpo4 : ℝ)) ≤ 2 * (gtR4 P : ℝ) := by
      have hlt : (P : ℝ) ^ ((1 : ℝ) / (gtExpo4 : ℝ)) < (gtR4 P : ℝ) + 1 :=
        Nat.lt_floor_add_one ((P : ℝ) ^ ((1 : ℝ) / (gtExpo4 : ℝ)))
      linarith
    have hlogR : (1 / (gtExpo4 : ℝ)) * Real.log (P : ℝ) - Real.log 2 ≤ Real.log (gtR4 P : ℝ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hPpos _) h2R
      rw [Real.log_rpow hPpos, Real.log_mul (by norm_num) (by positivity)] at h1
      linarith
    have hEpos : (0 : ℝ) < (gtExpo4 : ℝ) := by dsimp only [gtExpo4]; positivity
    have hlog2_le : Real.log 2 ≤ (1 / (4 * (gtExpo4 : ℝ))) * Real.log (P : ℝ) := by
      have h1 : 4 * (gtExpo4 : ℝ) * Real.log 2 ≤ Real.log (P : ℝ) :=
        (le_max_left _ _).trans hlogP_ge
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (4 * (gtExpo4 : ℝ)) by positivity)
      have hlhs : 1 / (4 * (gtExpo4 : ℝ)) * (4 * (gtExpo4 : ℝ) * Real.log 2) = Real.log 2 := by
        field_simp [hEpos.ne']
      linarith
    have hlogR2 : (1 / (2 * (gtExpo4 : ℝ))) * Real.log (P : ℝ) ≤ Real.log (gtR4 P : ℝ) := by
      have : (1 / (gtExpo4 : ℝ)) * Real.log (P : ℝ) =
          (1 / (2 * (gtExpo4 : ℝ))) * Real.log (P : ℝ) +
          2 * ((1 / (4 * (gtExpo4 : ℝ))) * Real.log (P : ℝ)) := by field_simp [hEpos.ne']; ring
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    have hCW_le : C_W ≤ ((W.totient : ℝ) / (W : ℝ)) * (1 / (4 * (gtExpo4 : ℝ))) * Real.log (P : ℝ) := by
      have h1 : 4 * (gtExpo4 : ℝ) * C_W * ((W : ℝ) / (W.totient : ℝ)) ≤ Real.log (P : ℝ) :=
        (le_max_right _ _).trans hlogP_ge
      have h2 := mul_le_mul_of_nonneg_left h1
        (show 0 ≤ ((W.totient : ℝ) / (W : ℝ)) * (1 / (4 * (gtExpo4 : ℝ))) by positivity)
      have hlhs : ((W.totient : ℝ) / (W : ℝ)) * (1 / (4 * (gtExpo4 : ℝ))) *
          (4 * (gtExpo4 : ℝ) * C_W * ((W : ℝ) / (W.totient : ℝ))) = C_W := by
        field_simp [hEpos.ne', hW_posR.ne', hφ_posR.ne']
      linarith
    have happ := (abs_le.mp (hsqf (gtR4 P) hR1)).1
    have hmul := mul_le_mul_of_nonneg_left hlogR2 (show 0 ≤ (W.totient : ℝ) / (W : ℝ) by positivity)
    have hhalf : ((W.totient : ℝ) / (W : ℝ)) * ((1 / (2 * (gtExpo4 : ℝ))) * Real.log (P : ℝ)) =
        2 * (((W.totient : ℝ) / (W : ℝ)) * (1 / (4 * (gtExpo4 : ℝ))) * Real.log (P : ℝ)) := by ring
    change ((W.totient : ℝ) / (W : ℝ)) * (1 / (4 * (gtExpo4 : ℝ))) * Real.log (P : ℝ) ≤
      TZPS.sqfHarmonic W (gtR4 P)
    linarith
  let Λ_prim : ZMod P → ℝ := fun x =>
    if (1 ≤ x.val ∧ x.val ≤ H) ∧ (W * x.val + b).Prime ∧ gtR4 P < W * x.val + b then
      ((W.totient : ℝ) / (W : ℝ)) * ArithmeticFunction.vonMangoldt (W * x.val + b)
    else 0
  have hmaj : ∀ x : ZMod P, 0 ≤ C0⁻¹ * Λ_prim x ∧ C0⁻¹ * Λ_prim x ≤ gtNu4 w P b x := by
    intro x
    dsimp only [Λ_prim]
    by_cases hc : (1 ≤ x.val ∧ x.val ≤ H) ∧ (W * x.val + b).Prime ∧ gtR4 P < W * x.val + b
    · rw [ite_eq_left hc]
      refine ⟨mul_nonneg (inv_nonneg.mpr hC0_pos.le)
        (mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg), ?_⟩
      have hnu_eq : gtNu4 w P b x = selberg4G W (gtR4 P) := by
        unfold gtNu4; rw [gtW4_eq_primorialW]
        exact selberg4Nu_of_prime hR1 hc.2.1 hc.2.2
      rw [hnu_eq]
      have hleP2 : W * x.val + b ≤ P * P := by
        have hxP : x.val + 1 ≤ P := ZMod.val_lt x
        have h1 : W * x.val + b ≤ W * (x.val + 1) := by nlinarith
        exact h1.trans (Nat.mul_le_mul (by omega) hxP)
      have hvM : ArithmeticFunction.vonMangoldt (W * x.val + b) ≤ 2 * Real.log (P : ℝ) := by
        rw [ArithmeticFunction.vonMangoldt_apply_prime hc.2.1]
        have h1 := Real.log_le_log (by exact_mod_cast hc.2.1.pos)
          (by exact_mod_cast hleP2 : ((W * x.val + b : ℕ) : ℝ) ≤ (P : ℝ) * (P : ℝ))
        rw [Real.log_mul hPpos.ne' hPpos.ne'] at h1; linarith
      calc C0⁻¹ * (((W.totient : ℝ) / (W : ℝ)) * ArithmeticFunction.vonMangoldt (W * x.val + b))
          ≤ C0⁻¹ * (((W.totient : ℝ) / (W : ℝ)) * (2 * Real.log (P : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hvM (by positivity)) (inv_nonneg.mpr hC0_pos.le)
        _ = ((W.totient : ℝ) / (W : ℝ)) * (1 / (4 * (gtExpo4 : ℝ))) * Real.log (P : ℝ) := by
            dsimp only [C0]; field_simp [(by dsimp only [gtExpo4]; positivity : (gtExpo4 : ℝ) ≠ 0)]; ring
        _ ≤ selberg4G W (gtR4 P) := hG_lower
    · rw [ite_eq_right hc, mul_zero]
      exact ⟨le_rfl, selberg4Nu_nonneg _ _ _ _⟩
  have hLF_P : LinearForms4 P (gtNu4 w P b) η :=
    hLFw P hPp hPN₀ b (by rwa [gtW4_eq_primorialW]) (by rwa [gtW4_eq_primorialW])
  have hcut_nu : CutSmall3 P (fun x => gtNu4 w P b x - 1) ε' := by
    refine cutSmall3_sub_one_of_linearForms4 hPp hP5 hε'.le hLF_P ?_
    dsimp only [η]
    rw [show (256 : ℝ) * ((ε' / 2) ^ 8 / 256) = (ε' / 2) ^ 8 by ring]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 8
  obtain ⟨g0, hg0_b, hg0_cut⟩ := hDM P (gtNu4 w P b) (fun x => C0⁻¹ * Λ_prim x) hcut_nu hmaj
  let g : ZMod P → ℝ := fun x => C0 * g0 x
  have hg_b : ∀ x, 0 ≤ g x ∧ g x ≤ C0 := fun x =>
    ⟨mul_nonneg hC0_pos.le (hg0_b x).1,
     (mul_le_mul_of_nonneg_left (hg0_b x).2 hC0_pos.le).trans_eq (mul_one C0)⟩
  have hg_cut : CutSmall3 P (fun x => Λ_prim x - g x) (ε / 2) := by
    have hsm := cutSmall3_smul C0 hg0_cut
    rw [abs_of_pos hC0_pos, show C0 * (ε / (2 * C0)) = ε / 2 by field_simp [hC0_pos.ne']] at hsm
    have heq : (fun x => C0 * (C0⁻¹ * Λ_prim x - g0 x)) = fun x => Λ_prim x - g x := by
      ext x; dsimp only [g]; field_simp [hC0_pos.ne']
    rwa [heq] at hsm
  have herr_l1 : (∑ x : ZMod P, |wTrickedLamOnZMod w b H P x - Λ_prim x|) / (P : ℝ) ≤ ε / 2 := by
    have hpt_le : ∀ x : ZMod P,
        |wTrickedLamOnZMod w b H P x - Λ_prim x| ≤
        if 1 ≤ x.val ∧ x.val ≤ H then
          (if W * x.val + b ≤ gtR4 P then ArithmeticFunction.vonMangoldt (W * x.val + b) else 0) +
          (if ¬ (W * x.val + b).Prime then ArithmeticFunction.vonMangoldt (W * x.val + b) else 0)
        else 0 := fun x => by
      unfold wTrickedLamOnZMod; dsimp only [Λ_prim, W]
      have hφle1 : (W.totient : ℝ) / (W : ℝ) ≤ 1 :=
        (div_le_one hW_posR).mpr (by exact_mod_cast Nat.totient_le W)
      have hv0 : 0 ≤ ArithmeticFunction.vonMangoldt (W * x.val + b) :=
        ArithmeticFunction.vonMangoldt_nonneg
      by_cases hI : 1 ≤ x.val ∧ x.val ≤ H
      · rw [ite_eq_left hI, ite_eq_left hI]
        by_cases hpr : (W * x.val + b).Prime
        · by_cases hgt : gtR4 P < W * x.val + b
          · have hc : (1 ≤ x.val ∧ x.val ≤ H) ∧ (W * x.val + b).Prime ∧ gtR4 P < W * x.val + b :=
              ⟨hI, hpr, hgt⟩
            rw [ite_eq_left hc, sub_self, abs_zero]
            split_ifs <;> linarith
          · have hleR : W * x.val + b ≤ gtR4 P := by omega
            have hnot : ¬ ((1 ≤ x.val ∧ x.val ≤ H) ∧ (W * x.val + b).Prime ∧ gtR4 P < W * x.val + b) :=
              fun ⟨_, _, h⟩ => hgt h
            rw [ite_eq_right hnot, sub_zero, ite_eq_left hleR, abs_of_nonneg (mul_nonneg (by positivity) hv0)]
            have h1 := mul_le_mul_of_nonneg_right hφle1 hv0
            rw [one_mul] at h1
            have h2 : 0 ≤ if ¬ (W * x.val + b).Prime then ArithmeticFunction.vonMangoldt (W * x.val + b) else 0 := by
              split_ifs <;> linarith
            linarith
        · have hnot : ¬ ((1 ≤ x.val ∧ x.val ≤ H) ∧ (W * x.val + b).Prime ∧ gtR4 P < W * x.val + b) :=
            fun ⟨_, h, _⟩ => hpr h
          rw [ite_eq_right hnot, sub_zero, ite_eq_left hpr, abs_of_nonneg (mul_nonneg (by positivity) hv0)]
          have h1 := mul_le_mul_of_nonneg_right hφle1 hv0
          rw [one_mul] at h1
          have h2 : 0 ≤ if W * x.val + b ≤ gtR4 P then ArithmeticFunction.vonMangoldt (W * x.val + b) else 0 := by
            split_ifs <;> linarith
          linarith
      · have hnot : ¬ ((1 ≤ x.val ∧ x.val ≤ H) ∧ (W * x.val + b).Prime ∧ gtR4 P < W * x.val + b) :=
          fun ⟨h, _⟩ => hI h
        rw [ite_eq_right hI, ite_eq_right hnot, ite_eq_right hI, sub_self, abs_zero]
    have hsum_Icc :
        ∑ x : ZMod P, (if 1 ≤ x.val ∧ x.val ≤ H then
          (if W * x.val + b ≤ gtR4 P then ArithmeticFunction.vonMangoldt (W * x.val + b) else 0) +
          (if ¬ (W * x.val + b).Prime then ArithmeticFunction.vonMangoldt (W * x.val + b) else 0)
        else 0) =
        (∑ h ∈ (Finset.Icc 1 H).filter (fun h => W * h + b ≤ gtR4 P),
          ArithmeticFunction.vonMangoldt (W * h + b)) +
        (∑ h ∈ (Finset.Icc 1 H).filter (fun h => ¬ (W * h + b).Prime),
          ArithmeticFunction.vonMangoldt (W * h + b)) := by
      rw [← Finset.sum_filter]
      have hbij :
          ∑ x ∈ Finset.univ.filter (fun x : ZMod P => 1 ≤ x.val ∧ x.val ≤ H),
            ((if W * x.val + b ≤ gtR4 P then ArithmeticFunction.vonMangoldt (W * x.val + b) else 0) +
             (if ¬ (W * x.val + b).Prime then ArithmeticFunction.vonMangoldt (W * x.val + b) else 0)) =
          ∑ h ∈ Finset.Icc 1 H,
            ((if W * h + b ≤ gtR4 P then ArithmeticFunction.vonMangoldt (W * h + b) else 0) +
             (if ¬ (W * h + b).Prime then ArithmeticFunction.vonMangoldt (W * h + b) else 0)) :=
        Finset.sum_nbij (fun x : ZMod P => x.val)
          (fun _ hx => Finset.mem_Icc.mpr (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h => ZMod.val_injective P h)
          (fun h hh => ⟨(h : ZMod P), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp hh).2 hHP)]
            exact Finset.mem_Icc.mp hh⟩,
            ZMod.val_natCast_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp hh).2 hHP)⟩)
          (fun _ _ => rfl)
      rw [hbij, Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
    have hlogWP : Real.log ((W * P : ℕ) : ℝ) ≤ 8 * (P : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Real.log ((W * P : ℕ) : ℝ) ≤ Real.log ((P : ℝ) * (P : ℝ)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (Nat.mul_le_mul_right P (by omega : W ≤ P)))
      rw [Real.log_mul hPpos.ne' hPpos.ne'] at h1
      linarith [log_le_four_rpow_quarter hP1]
    have hpart1 :
        ∑ h ∈ (Finset.Icc 1 H).filter (fun h => W * h + b ≤ gtR4 P),
          ArithmeticFunction.vonMangoldt (W * h + b) ≤ 8 * (P : ℝ) ^ (3 / 4 : ℝ) := by
      have hsub : (Finset.Icc 1 H).filter (fun h => W * h + b ≤ gtR4 P) ⊆ Finset.Icc 1 (gtR4 P) :=
        fun h hh => by
          rcases Finset.mem_filter.mp hh with ⟨hI, hle⟩
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, by nlinarith [hW_pos]⟩
      have hcard : ((Finset.Icc 1 H).filter (fun h => W * h + b ≤ gtR4 P)).card ≤ gtR4 P :=
        (Finset.card_le_card hsub).trans_eq (by simp)
      have hterm : ∀ h ∈ (Finset.Icc 1 H).filter (fun h => W * h + b ≤ gtR4 P),
          ArithmeticFunction.vonMangoldt (W * h + b) ≤ 8 * (P : ℝ) ^ (1 / 4 : ℝ) := fun h hh => by
        have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
        have hleWP : W * h + b ≤ W * P := by nlinarith
        exact ArithmeticFunction.vonMangoldt_le_log.trans <|
          (Real.log_le_log (by exact_mod_cast (show 0 < W * h + b by nlinarith [hW_pos]))
            (by exact_mod_cast hleWP)).trans hlogWP
      have hRle : (gtR4 P : ℝ) ≤ (P : ℝ) ^ (1 / 2 : ℝ) :=
        (Nat.floor_le (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le hP1 (by dsimp only [gtExpo4]; norm_num))
      calc _ ≤ ∑ _h ∈ (Finset.Icc 1 H).filter (fun h => W * h + b ≤ gtR4 P),
              (8 * (P : ℝ) ^ (1 / 4 : ℝ)) := Finset.sum_le_sum hterm
        _ ≤ (gtR4 P : ℝ) * (8 * (P : ℝ) ^ (1 / 4 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ ≤ (P : ℝ) ^ (1 / 2 : ℝ) * (8 * (P : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hRle (by positivity)
        _ = 8 * (P : ℝ) ^ (3 / 4 : ℝ) := by
            rw [show (P : ℝ) ^ (1 / 2 : ℝ) * (8 * (P : ℝ) ^ (1 / 4 : ℝ)) =
                8 * ((P : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ (1 / 4 : ℝ)) by ring, ← Real.rpow_add hPpos]
            norm_num
    have hpart2 :
        ∑ h ∈ (Finset.Icc 1 H).filter (fun h => ¬ (W * h + b).Prime),
          ArithmeticFunction.vonMangoldt (W * h + b) ≤ 16 * (W : ℝ) * (P : ℝ) ^ (3 / 4 : ℝ) := by
      let Snp := (Finset.Icc 1 H).filter (fun h => ¬ (W * h + b).Prime)
      have hinj : Set.InjOn (fun h => W * h + b) (Snp : Set ℕ) := fun h1 _ h2 _ heq =>
        Nat.eq_of_mul_eq_mul_left hW_pos (Nat.add_right_cancel heq)
      have hsub : Snp.image (fun h => W * h + b) ⊆
          (Finset.Ioc 0 (W * P)).filter (fun n => ¬ n.Prime) := fun n hn => by
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hn
        rcases Finset.mem_filter.mp hh with ⟨hI, hnp⟩
        have hI' := Finset.mem_Icc.mp hI
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by nlinarith [hW_pos], by nlinarith⟩, hnp⟩
      have hcheb : ∑ n ∈ (Finset.Ioc 0 (W * P)).filter (fun n => ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n ≤ 2 * Real.sqrt ((W * P : ℕ) : ℝ) * Real.log ((W * P : ℕ) : ℝ) := by
        have heq := Chebyshev.psi_sub_theta_eq_sum_not_prime ((W * P : ℕ) : ℝ)
        rw [Nat.floor_natCast] at heq
        rw [← heq]
        exact Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ W * P by nlinarith [hW_pos]))
      have hsqrt_le : Real.sqrt ((W * P : ℕ) : ℝ) ≤ (W : ℝ) * (P : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Nat.cast_mul, Real.sqrt_mul hW_posR.le, Real.sqrt_eq_rpow (P : ℝ)]
        have hWsq : Real.sqrt (W : ℝ) ≤ (W : ℝ) := by
          refine Real.sqrt_le_iff.mpr ⟨hW_posR.le, ?_⟩
          have : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_pos
          nlinarith
        exact mul_le_mul_of_nonneg_right hWsq (Real.rpow_nonneg hPpos.le _)
      calc ∑ h ∈ Snp, ArithmeticFunction.vonMangoldt (W * h + b)
          = ∑ n ∈ Snp.image (fun h => W * h + b), ArithmeticFunction.vonMangoldt n :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑ n ∈ (Finset.Ioc 0 (W * P)).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ 2 * Real.sqrt ((W * P : ℕ) : ℝ) * Real.log ((W * P : ℕ) : ℝ) := hcheb
        _ ≤ 2 * ((W : ℝ) * (P : ℝ) ^ (1 / 2 : ℝ)) * (8 * (P : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hlogWP
              (Real.log_nonneg (by exact_mod_cast (show 1 ≤ W * P by nlinarith [hW_pos]))) (by positivity)
        _ = 16 * (W : ℝ) * (P : ℝ) ^ (3 / 4 : ℝ) := by
            rw [show 2 * ((W : ℝ) * (P : ℝ) ^ (1 / 2 : ℝ)) * (8 * (P : ℝ) ^ (1 / 4 : ℝ)) =
                16 * (W : ℝ) * ((P : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ (1 / 4 : ℝ)) by ring, ← Real.rpow_add hPpos]
            norm_num
    have hP_ge_4 : (48 * (W : ℝ) / ε) ^ (4 : ℕ) ≤ (P : ℝ) := by
      have h1 : ⌈(48 * (W : ℝ) / ε) ^ (4 : ℕ)⌉₊ ≤ P :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hP₀)))
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hP14 : 48 * (W : ℝ) / ε ≤ (P : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hP_ge_4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1; exact h1
    have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_pos
    have htot : ∑ x : ZMod P, |wTrickedLamOnZMod w b H P x - Λ_prim x| ≤
        24 * (W : ℝ) * (P : ℝ) ^ (3 / 4 : ℝ) := by
      calc _ ≤ _ := Finset.sum_le_sum fun x _ => hpt_le x
        _ = _ := hsum_Icc
        _ ≤ 8 * (P : ℝ) ^ (3 / 4 : ℝ) + 16 * (W : ℝ) * (P : ℝ) ^ (3 / 4 : ℝ) := add_le_add hpart1 hpart2
        _ ≤ 24 * (W : ℝ) * (P : ℝ) ^ (3 / 4 : ℝ) := by nlinarith [Real.rpow_nonneg hPpos.le (3 / 4 : ℝ)]
    rw [div_le_iff₀ hPpos]
    have hsplitP : (P : ℝ) = (P : ℝ) ^ (1 / 4 : ℝ) * (P : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hPpos]; norm_num
    have h24 : 24 * (W : ℝ) ≤ (ε / 2) * (P : ℝ) ^ (1 / 4 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hP14 (show 0 ≤ ε / 2 by linarith)
      have hlhs : ε / 2 * (48 * (W : ℝ) / ε) = 24 * (W : ℝ) := by field_simp [hε.ne']; ring
      linarith
    calc ∑ x : ZMod P, |wTrickedLamOnZMod w b H P x - Λ_prim x|
        ≤ 24 * (W : ℝ) * (P : ℝ) ^ (3 / 4 : ℝ) := htot
      _ ≤ ((ε / 2) * (P : ℝ) ^ (1 / 4 : ℝ)) * (P : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h24 (by positivity)
      _ = (ε / 2) * (P : ℝ) := by rw [mul_assoc, ← hsplitP]
  refine ⟨g, hg_b, ?_⟩
  have hdiff : (fun x => wTrickedLamOnZMod w b H P x - g x) =
      fun x => (wTrickedLamOnZMod w b H P x - Λ_prim x) + (Λ_prim x - g x) := by ext x; ring
  rw [hdiff, show ε = ε / 2 + ε / 2 by ring]
  exact cutSmall3_add (cutSmall3_of_l1 herr_l1) hg_cut

end

end MrtTt2018
