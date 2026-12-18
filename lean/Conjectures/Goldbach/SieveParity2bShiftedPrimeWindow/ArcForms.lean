import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Combine
import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Ramare
import Conjectures.Goldbach.ChowlaMajorArcBilinearForm
import Conjectures.Goldbach.ChowlaMinorArcDeterminantForm

/-
Adapted under Apache-2.0 from caciniep (CacinieP), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/SieveParity/FordDivisorParityGrhClosure.lean
Commit bd297fbee6b2212a0535985d0d03c57621402c22.
Changes include splitting out the required lemmas into a new namespace for the window problem.
The dyadic argument is applied to every coefficient of the remaining k factors at once.
-/

open scoped BigOperators Classical

namespace ShiftedPrimeWindow

set_option maxHeartbeats 4000000 in
lemma norm_sub_add_norm_le_real {S : ℝ} {M : ℂ} {B₁ B₂ : ℝ}
    (hS : 0 ≤ S) (h1 : ‖(S : ℂ) - M‖ ≤ B₁) (h2 : ‖M‖ ≤ B₂) : S ≤ B₁ + B₂ := by
  have htri : ‖(S : ℂ)‖ ≤ ‖(S : ℂ) - M‖ + ‖M‖ := by
    simpa [sub_add_cancel] using norm_add_le ((S : ℂ) - M) M
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS] at htri
  linarith

open Classical in
set_option maxHeartbeats 4000000 in
lemma frozen_forms (k : ℕ)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (C_β A : ℝ) (hCβ : 0 < C_β) (hA : 0 < A) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
      ∀ (H : ℕ), H₀ ≤ H → Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
        ∀ (J : Finset ℕ), J ∈ (Finset.range B).powersetCard (3 * ((k + 1) * K₀)) →
        ∀ (b : ℕ → ℝ), (∀ r, |b r| ≤ L ^ C_β) →

        ∃ J' : Finset ℕ, J' ⊆ J ∧ J'.card = (k + 1) * K₀ ∧
          ∀ J₀ ∈ J'.powersetCard K₀, ∀ c : ℕ → ℝ, (∀ d, |c d| ≤ (tauK k d : ℝ)) →
          ∀ X : ℕ, X ≤ H →
          |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
            ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ patBlock ε H J (H - m * r)),
              (ArithmeticFunction.moebius m : ℝ) * b r * frozen ε H K₀ J' J₀ c (H - m * r)| ≤
            C * (H : ℝ) / L ^ A := by
  classical
  obtain ⟨η, hη_smooth, hη_supp, hη_range, hη_part⟩ := exists_smooth_eta
  obtain ⟨ψ, hψ_smooth, hψ_one, hψ_zero, hψ_even, hψ_range⟩ := exists_smooth_psi
  let E_k : ℕ := 4 * (k + 1) ^ 4 + 10
  let P_K : ℝ := 2 * (A + C_β + (E_k : ℝ) + 10)
  let A_Q : ℝ := 2 * (A + 2 * P_K + (E_k : ℝ) + 10)
  let P_sq : ℝ := A + 2 * P_K + C_β + (E_k : ℝ) + 15
  have hAQ : 0 < A_Q := by simp only [A_Q, P_K]; positivity
  obtain ⟨A₀, hA0, K₀, hK₀, C_min, hCmin, H_min, _, hmin_prop⟩ :=
    Conjectures.Goldbach.ChowlaMinorArcDeterminantForm ε hε0 hε1 C_β A_Q hCβ hAQ η hη_smooth hη_supp hη_range
      ψ hψ_smooth hψ_one hψ_zero hψ_even hψ_range
  obtain ⟨C_maj, hCmaj, H_maj, _, hmaj_prop⟩ :=
    Conjectures.Goldbach.ChowlaMajorArcBilinearForm ε hε0 hε1 A₀ hA0 K₀ hK₀ C_β A_Q hCβ hAQ η hη_smooth hη_supp hη_range
      ψ hψ_smooth hψ_one hψ_zero hψ_even hψ_range
  let C_Y : ℝ := C_maj + C_min
  have hCY : 0 < C_Y := by simp only [C_Y]; linarith
  let C_gen : ℝ := ((k+1 : ℕ) : ℝ) ^ K₀ * (Real.sqrt C_Y + 1) + 4
  have hCgen : 0 < C_gen := by simp only [C_gen]; positivity
  obtain ⟨L_z, _, hLz⟩ := exists_rpow_le_exp_rpow (by norm_num : (0 : ℝ) < (3 : ℝ) / 4)
    (by positivity : (0 : ℝ) ≤ 2 * A + 2 * C_β + 2 * (E_k : ℝ) + 3)
  obtain ⟨L_e1, _, hLe1⟩ := exists_rpow_le_exp_rpow (by positivity : (0 : ℝ) < ε / 8)
    (by simp only [P_sq, P_K]; positivity : (0 : ℝ) ≤ 2 * P_sq + 2)
  obtain ⟨L_100, _, hL100⟩ := exists_rpow_le_exp_rpow (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
    (by simp only [P_K]; positivity : (0 : ℝ) ≤ P_K + 1)
  let L_base : ℝ := max 10000 (180 * (2 : ℝ) ^ (2 * E_k + 2) * ((2 * (k + 1) : ℕ) : ℝ) ^ 2)
  let L_thr : ℝ := max (max (max L_base L_z) (max L_e1 L_100)) 10000
  let H₀ : ℕ := max (max H_min H_maj) (max 16 (Nat.ceil (Real.exp L_thr)))
  refine ⟨K₀, hK₀, C_gen, hCgen, H₀, by omega, ?_⟩
  intro H hH_ge hHeven L B z W J hJ b hb
  have hH16 : 16 ≤ H := le_trans (le_trans (le_max_left 16 _) (le_max_right _ _)) hH_ge
  have hH : 4 ≤ H := by omega
  have hH_min : H_min ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH_ge
  have hH_maj : H_maj ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH_ge
  have hL_ge : L_thr ≤ L := by
    have h1 : Real.exp L_thr ≤ (H : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH_ge)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hLbase_H : L_base ≤ L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hL_ge
  have hLz_H := hLz L (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hL_ge)
  have hLe1_H := hLe1 L (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hL_ge)
  have hL100_H := hL100 L (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hL_ge)
  obtain ⟨J', hJ'mem, hJ'sub, hJ'spaced⟩ := extract_3spaced_subset hJ
  have hJ'card : J'.card = (k + 1) * K₀ := (Finset.mem_powersetCard.mp hJ'mem).2
  have hJ'range : J' ⊆ Finset.range B := (Finset.mem_powersetCard.mp hJ'mem).1

  refine ⟨J', hJ'sub, hJ'card, ?_⟩
  intro J₀ hJ₀ c hc X' hX'
  rcases Finset.mem_powersetCard.mp hJ₀ with ⟨hJ₀sub, hJ₀card⟩
  have hJ₀B : J₀ ∈ (Finset.range B).powersetCard K₀ :=
    Finset.mem_powersetCard.mpr ⟨hJ₀sub.trans hJ'range, hJ₀card⟩
  have hJ₀spaced : ∀ j₁ ∈ J₀, ∀ j₂ ∈ J₀, j₁ < j₂ → j₁ + 3 ≤ j₂ :=
    fun j₁ hj₁ j₂ hj₂ hlt => hJ'spaced j₁ (hJ₀sub hj₁) j₂ (hJ₀sub hj₂) hlt

  have hram := ramare_window (J := J) hH hε0 hε1 hK₀ hJ₀B hJ₀sub c
  have hfq_bd : ∀ q, |extracted ε H K₀ J J' J₀ c q| ≤
      ((k + 1 : ℕ) : ℝ) ^ K₀ * (tauK (k+1) q : ℝ) := fun q => by
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ K₀ := one_le_pow₀ (by exact_mod_cast Nat.succ_pos _)
    exact (abs_extracted ε H K₀ J J' J₀ hc q).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h1)
  refine typeII_dyadic_combine_gen (k_div := k + 1) (Nat.succ_pos k) hH hX' hε0 hε1 hK₀ hCβ hA hCY.le
    hLbase_H hLz_H hLe1_H hL100_H hη_supp hη_range hη_part hJ₀B hb
    (abs_frozen ε H K₀ J' J₀ hc) hfq_bd hram.1 hram.2 ?_
  intro M N₀ M₁ M₂ N₁ N₂ Y hM_H100 hN_H100 hMM1 hM12 hM2 hNN1 hN12 hN2 hM2N2
    hY1 hY_lo hY_hi hH_le_YMN
  have hβ_norm : ∀ n, ‖(b n : ℂ)‖ ≤ L ^ C_β := fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hb n
  have hmin_b := hmin_prop H hH_min hHeven J₀ hJ₀B hJ₀spaced M N₀ M₁ M₂ N₁ N₂ Y
    hM_H100 hN_H100 hMM1 hM12 hM2 hNN1 hN12 hN2 hM2N2 hY1 hY_lo hY_hi hH_le_YMN (fun n => (b n : ℂ)) hβ_norm
  have hmaj_b := hmaj_prop H hH_maj hHeven J₀ hJ₀B hJ₀spaced M N₀ M₁ M₂ N₁ N₂ Y
    hM_H100 hN_H100 hMM1 hM12 hM2 hNN1 hN12 hN2 hM2N2 hY1 hY_lo hY_hi hH_le_YMN (fun n => (b n : ℂ)) hβ_norm
  exact (norm_sub_add_norm_le_real (Finset.sum_nonneg fun _ _ => sq_nonneg _) hmin_b hmaj_b).trans_eq
    (by simp only [C_Y]; ring)

end ShiftedPrimeWindow
