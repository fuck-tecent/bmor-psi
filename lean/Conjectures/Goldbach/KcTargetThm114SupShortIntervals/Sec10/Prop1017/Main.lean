import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Assembly
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Fiber
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Reduction
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Prop1017A
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.Step1
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.QYwCell
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.Step3
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.Step7
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.Final
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.L53W
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.MinBadW
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.TransferW
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.A11
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Prop101.RoughSieve
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Prop101.PairS
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Prop1017.Scale
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Prop1017.Sum

/-! **Proposition 10.17** (`KcThm114.Prop1017AStmt`), assembled from its Steps:
Step 1 (`Cells.step1_nuY`, `h → 1_U`), Step 2 (`Cells.QYw_cell`), Step 3 (`Cells.step3_major`
with `MajW.majW`), Step 4 (`W.lemma53w`), Step 5 (`W.minBadW_at` with the third test of
`Cells.extCond_G3`, Step 7), Step 6 (`W.TR.minTransferAt_w`), the model bound A.11
(`MW.propA11`) and Step 8 (Lemma 5.6 `pairAw_le`, (10.5) `MinRed.sum_normSqF_le2`, one scale
`scale_bound`, the sum over `D` `dyadic_sum`).  The exponents are `E♮ = E + d₁ + 1` for the
error terms and `A₀ = t + d₁ + 3` with `F < t` close to `F`.  Owner KTf. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcSec10.P1017

open KcThm26 KcThm26.MinRed

set_option maxHeartbeats 40000000 in
open Classical in
theorem prop1017A : KcThm114.Prop1017AStmt := by
  intro θ₂ ζ ι ϱ hθ0 hθ12 hθζ hζ1 hι0 hθιϱ hϱ δ C E d₁ hδ hδ2 hC hE hd₁ roughβ F hF0 k hk2F hkF
  set ζβ : ℝ := (if roughβ then ζ else 0) with hζβdef
  have hFdef : F = E + 4 * C - ζ - ζβ := rfl
  have hζ0 : 0 < ζ := by linarith
  have hϱ0 : 0 < ϱ := by linarith
  have hk1 : 1 ≤ k := by
    have h1 : 0 < ι * (k : ℝ) := by linarith
    have h2 : (0 : ℝ) < (k : ℝ) := by
      by_contra hcon
      push Not at hcon
      have : ι * (k : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hι0.le hcon
      linarith
    have : 0 < k := by exact_mod_cast h2
    omega
  have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkι : 0 ≤ (k : ℝ) * ι := mul_nonneg (Nat.cast_nonneg _) hι0.le
  set ε : ℝ := min ((ι * (k : ℝ) - 2 * F - ϱ) / 4) ((ι * (k : ℝ) - F - d₁ - ϱ) / 2) with hεdef
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ (ι * (k : ℝ) - 2 * F - ϱ) / 4 := min_le_left _ _
  have hε2 : ε ≤ (ι * (k : ℝ) - F - d₁ - ϱ) / 2 := min_le_right _ _
  set t : ℝ := F + ε with htdef
  have hFt : F < t := by linarith
  have hk1t : 2 * t + ϱ < ι * k := by linarith
  have hk2t : t + d₁ + ϱ < ι * k := by linarith
  set A₀ : ℝ := t + d₁ + 3 with hA₀def
  have hA₀ : 0 < A₀ := by linarith
  set Eh : ℝ := E + d₁ + 1 with hEhdef
  have hEh : 0 < Eh := by linarith
  set A₁ : ℝ := (Eh + 2) + 17 * A₀ + 4 * C + 5 with hA₁def
  have hK0 : 0 ≤ KcSec10.Cells.K0of d₁ := by unfold KcSec10.Cells.K0of; linarith
  set B₁ : ℝ := max 2 (max (KcSec10.MW.BfunA11 k t A₀ d₁)
    (max (12 * (2 * (k : ℝ) * ι + Eh + 4 * C + 3 * A₀ + 3)) (max (A₁ + 2)
      (max ((k : ℝ) * ι + 10 * KcSec10.Cells.K0of d₁ + (3 * A₀ - 1) + 3 + ((Eh + 2) + 4 * C + 3 * A₀))
        (3 * A₀ + 3))))) with hB₁def
  refine ⟨A₀, A₁, B₁, hA₀, by linarith, le_max_left _ _, by linarith, ?_⟩
  intro γ₀ hγ₁ hγ₂ B hB
  rw [hB₁def] at hB
  simp only [max_le_iff] at hB
  obtain ⟨hB_2, hBf, hB53, hB3, hB7, hB6⟩ := hB
  have hη := KcThm26.isBump_bump0
  have hψ := KcThm26.isCutoff_cutoff0
  obtain ⟨C53, hC53, N53, h53⟩ := KcSec10.W.lemma53w θ₂ ζ ι hθ0 hθ12 hθζ hζ1 hι0 (by linarith)
    C Eh A₀ hC hEh hA₀ k hk1 KcThm26.bump0 KcThm26.cutoff0 hη hψ B hB53 δ hδ hδ2
  obtain ⟨C3, hC3, N3, h3⟩ := KcSec10.Cells.step3_major KcSec10.MajW.majW θ₂ ζ hθ0 hθ12 hθζ hζ1
    C Eh A₀ hC hEh hA₀ KcThm26.bump0 KcThm26.cutoff0 hη hψ k hk1 B hB_2 hB3 δ hδ hδ2
  set K' : ℝ := (k : ℝ) * ι + 8 * KcSec10.Cells.K0of d₁ + γ₀ + 3 with hK'def
  have hK' : 0 ≤ K' := by rw [hK'def]; linarith
  have hBad := KcSec10.W.minBadW_at KcThm26.fiberEqui θ₂ ζ ι ϱ hθ0 hθ12 hι0 hθιϱ hϱ A₀ hA₀ k hk1
    C (Eh + 2) hC (by linarith) KcThm26.bump0 KcThm26.cutoff0 hη hψ B hB_2 (by linarith)
    K' (2 ^ (k + 9)) (144 * 2 ^ k) hK' (by positivity) (by positivity)
  obtain ⟨C1, hC1, N1, _, h1⟩ := hBad δ hδ hδ2
  obtain ⟨C₂, hC₂, H₂, _, hTr⟩ := KcSec10.W.TR.minTransferAt_w KcThm26.fiberEqui θ₂ ι ϱ δ k
    (F + d₁) hθ0 hι0 hθιϱ hϱ hδ hδ2 hk1 (by linarith)
  obtain ⟨C₄, hC₄, N₄, hA11⟩ := KcSec10.MW.propA11 θ₂ ι ϱ hθ0 hθ12 hι0 hθιϱ hϱ F t A₀ d₁ γ₀
    hF0 hFt hd₁ (by linarith) le_rfl k hk1 hk1t hk2t KcThm26.bump0 KcThm26.cutoff0 hη hψ B hB_2 hBf
  obtain ⟨Cr, hCr, Hr, hrough_count⟩ := KcSec10.RoughSieve.rough_count ζ δ hζ0 hζ1 hδ
  obtain ⟨L₀, hL₀1, hL₀⟩ := L_large (θ₂ := θ₂) (ζ := ζ) (ι := ι) (δ := δ) (ηc := 1) (k := k)
    hθ0 (by linarith) hθζ (by linarith) hδ one_pos hk1
  obtain ⟨L₁, hL₁1, hL₁⟩ := ev_mul_rpow_le_exp (144 * 2 ^ k) K' θ₂ hK' hθ0
  set KL : ℝ := Real.exp (2 / (θ₂ + ι)) with hKLdef
  have hrcases : (roughβ = false ∧ ζβ = 0 ∧ (if roughβ then (1 : ℝ) else 0) = 0) ∨
      (roughβ = true ∧ ζβ = ζ ∧ (if roughβ then (1 : ℝ) else 0) = 1) := by
    cases roughβ <;> simp [hζβdef]
  have hζβ0 : 0 ≤ ζβ := by
    rcases hrcases with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> rw [h] <;> linarith
  have hζβ1 : ζβ ≤ ζ := by
    rcases hrcases with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> rw [h] <;> linarith
  set cβ : ℝ := (if roughβ then (1 : ℝ) else 0) * Cr + (1 - (if roughβ then (1 : ℝ) else 0))
    with hcβdef
  have hcβ : 0 ≤ cβ := by
    rcases hrcases with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [hcβdef, h] <;> linarith
  set cMN : ℝ := Cr * cβ with hcMNdef
  have hcMN : 0 ≤ cMN := mul_nonneg hCr.le hcβ
  set K1 : ℝ := 1040 * Real.exp (9 * (k : ℝ)) * KL * (8 * cMN + 1) * ((C₂ + 15 * C₄) + 1)
    with hK1def
  set K4 : ℝ := (6 : ℝ) ^ (2 * k) * K1 * (6 * KL) with hK4def
  have hKLpos : 0 < KL := Real.exp_pos _
  have hK1pos : 0 < K1 := by
    rw [hK1def]
    have h8 : 0 < 8 * cMN + 1 := by linarith
    have hc : 0 < (C₂ + 15 * C₄) + 1 := by linarith
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) hKLpos) h8) hc
  have hK4pos : 0 < K4 := by
    rw [hK4def]; exact mul_pos (mul_pos (by positivity) hK1pos) (by linarith)
  set C_tot : ℝ := C53 + C3 + C1 + K4 + 1 with hC_totdef
  have hC_tot : 0 < C_tot := by rw [hC_totdef]; linarith
  refine ⟨16 * C_tot, by positivity, max (max (max N53 N3) (max N1 H₂))
    (max (max N₄ Hr) (max (⌈Real.exp L₀⌉₊ + 4) (⌈Real.exp L₁⌉₊ + 4))), ?_⟩
  intro H hNZ hH lam hFam M N₀ M₁ M₂ N₁ N₂ hM_lo hN₀_lo hlowMN hMN_le hM1 hM2 hN01 hN2 α β hCo
    hrough hMP hHP l T hcells Y hY1 υ₁ hυ0 hυ1 hυL h hh hsup
  simp only [max_le_iff] at hH
  obtain ⟨⟨⟨hH53, hH3'⟩, hH1, hH2⟩, ⟨hH4', hHr⟩, hHe0, hHe1⟩ := hH
  have hH4 : 4 ≤ H := by omega
  have hH3 : 3 ≤ H := by omega
  set L := Real.log (H : ℝ) with hLdef
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH4
  have hLpos : (0 : ℝ) < L := by linarith
  have hLL₀ : L₀ ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have h1' : Real.exp L₀ ≤ (⌈Real.exp L₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : ((⌈Real.exp L₀⌉₊ : ℕ) : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast (by omega : ⌈Real.exp L₀⌉₊ ≤ H)
    linarith
  have hLL₁ : L₁ ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have h1' : Real.exp L₁ ≤ (⌈Real.exp L₁⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : ((⌈Real.exp L₁⌉₊ : ℕ) : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast (by omega : ⌈Real.exp L₁⌉₊ ≤ H)
    linarith
  obtain ⟨hL20, hLθ2, hζbig, hδbig, hdybig, h6k_le_L, -, hkL⟩ := hL₀ L hLL₀
  have hZL := hL₁ L hLL₁
  obtain ⟨hT40, hlamk, hHsub⟩ := family_large hFam hB_2 hθ12 hL20
  have hB0 : 0 < B := by linarith
  have hlam : 0 < lam 1 := by linarith
  have hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1) := fun i =>
    lam_one_le hFam hB0 hH3 ((i : ℕ) + 1) (by omega) (by omega)
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet H k lam i) (markSet H k lam j) :=
    fun i j hij => markSet_disjoint hFam hB0 hH3 hij
  obtain ⟨_, hV_lo, hV_hi⟩ := Vi_bounds hFam hB0 hH4 hT40 hlamk hHsub
  have hCo' := hCo
  obtain ⟨hα, hβ, _, _⟩ := hCo
  set C_β : ℝ := 2 * C with hCβdef
  have hCβ : 0 < C_β := by linarith
  have hLC : L ^ C = L ^ (C_β / 2) := by rw [hCβdef]; congr 1; ring
  have hα' : ∀ m, ‖α m‖ ≤ L ^ (C_β / 2) := fun m => (hα m).trans_eq hLC
  have hβ' : ∀ n, ‖β n‖ ≤ L ^ (C_β / 2) := fun n => (hβ n).trans_eq hLC
  -- the factor `u = (υ₁ υ₂)^(1/2)`
  set υ : ℝ := υ₁ * min 1 (l / ((M : ℝ) * (N₀ : ℝ))) with hυdef
  have hυpos : 0 < υ := lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hυL
  set u : ℝ := Real.sqrt υ with hudef
  have hu : 0 < u := Real.sqrt_pos.mpr hυpos
  have hud : L ^ (-d₁) ≤ u := by
    have h2 : L ^ (-(2 * d₁)) = (L ^ (-d₁)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
    have := Real.sqrt_le_sqrt hυL
    rw [h2, Real.sqrt_sq (Real.rpow_nonneg hLpos.le _)] at this
    exact this
  have hEh_le : L ^ (-Eh) ≤ L ^ (-E) * u := by
    have h1' : L ^ (-Eh) = L ^ (-E) * L ^ (-d₁) * L ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, hEhdef]; congr 1; ring
    have h2' : L ^ (-(1 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL.le (by norm_num)
    rw [h1']
    calc L ^ (-E) * L ^ (-d₁) * L ^ (-(1 : ℝ)) ≤ L ^ (-E) * L ^ (-d₁) * 1 :=
          mul_le_mul_of_nonneg_left h2' (by positivity)
      _ ≤ L ^ (-E) * u := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hud (by positivity)
  -- Step 1
  set K : ℝ := C_tot * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) * L ^ (-E) * u with hKdef
  have hK0 : 0 ≤ K := by positivity
  suffices hU : ∀ U ⊆ (AY H k lam Y).filter (fun a => KcThm114.nuY H k lam T Y a ≤ υ₁),
      ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)),
        ‖KcThm114.SYT H k lam KcThm26.bump0 (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β
          (fun a => if a ∈ U then 1 else 0) T Y q‖ ^ 2 ≤ K by
    refine (KcSec10.Cells.step1_nuY H k lam KcThm26.bump0 (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂)
      α β T Y υ₁ _ K hU h hh hsup).trans (le_of_eq ?_)
    rw [hKdef, hudef]; ring
  intro U hU
  -- Step 2
  set W := KcSec10.W.cellTW U T with hWdef
  have hQ := KcSec10.Cells.QYw_cell H k lam KcThm26.bump0 (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂)
    α β U T Y
  have hnn : 0 ≤ ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)),
      ‖KcThm114.SYT H k lam KcThm26.bump0 (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β
        (fun a => if a ∈ U then 1 else 0) T Y q‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hQn : ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)),
      ‖KcThm114.SYT H k lam KcThm26.bump0 (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β
        (fun a => if a ∈ U then 1 else 0) T Y q‖ ^ 2 =
      ‖KcSec10.W.QYw H k lam KcThm26.bump0 (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β Y W‖ := by
    rw [← hQ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [hQn]
  -- degenerate cases
  by_cases hAY : (AY H k lam Y).Nonempty
  swap
  · have h0 : KcSec10.W.QYw H k lam KcThm26.bump0 (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β Y W
        = 0 := by
      unfold KcSec10.W.QYw; rw [Finset.not_nonempty_iff_eq_empty.mp hAY]; simp
    rw [h0, norm_zero]; exact hK0
  by_cases hM12 : M₁ ≤ M₂
  swap
  · have hI : Finset.Ioc M₁ M₂ = ∅ := Finset.Ioc_eq_empty (by omega)
    have h0 : KcSec10.W.QYw H k lam KcThm26.bump0 (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β Y W
        = 0 := by
      unfold KcSec10.W.QYw; rw [hI]; simp
    rw [h0, norm_zero]; exact hK0
  by_cases hN12 : N₁ ≤ N₂
  swap
  · have hI : Finset.Ioc N₁ N₂ = ∅ := Finset.Ioc_eq_empty (by omega)
    have h0 : KcSec10.W.QYw H k lam KcThm26.bump0 (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β Y W
        = 0 := by
      unfold KcSec10.W.QYw; rw [hI]; simp
    rw [h0, norm_zero]; exact hK0
  -- size facts
  have hMN_nat : M * N₀ ≤ H := by exact_mod_cast hMN_le
  have hHδ1 : (1 : ℝ) ≤ (H : ℝ) ^ δ :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) hδ.le
  have hM_ge1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := hHδ1.trans hM_lo
    exact_mod_cast this
  have hN₀_ge1 : 1 ≤ N₀ := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := hHδ1.trans hN₀_lo
    exact_mod_cast this
  have hY_4 : Real.exp (lam 1) < 4 * (Y : ℝ) := AY_lower hFam hB0 hH3 hk1 hdisj hAY
  have hY_hi : (Y : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) := by
    obtain ⟨a₀, ha₀⟩ := hAY
    obtain ⟨⟨hYa, _⟩, _, _, _, hab⟩ := AY_mem_facts hFam hB0 hH3 hdisj ha₀
    have : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast hYa
    linarith only [this, hab]
  have hkL2 : 2 ≤ (k : ℝ) * L ^ θ₂ := by
    nlinarith only [hkr, hLθ2]
  have hz : ∀ i : Fin k, ∀ p ∈ markSet H k lam i, (p : ℝ) < Real.exp (L ^ ζ) := by
    intro i p hp
    have h1' := (mark_bounds hFam hB0 hH3 hp).2
    refine h1'.trans_lt (Real.exp_lt_exp.mpr ?_)
    nlinarith only [hζbig, hkr, hLθ2]
  have hHYMN : (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by
    have hLB : L ^ B ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hLpos]
      exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hFam.1)
    have hsplit : L ^ B = L ^ (γ₀ + 1) * L ^ (B - (γ₀ + 1)) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have h4 : (4 : ℝ) ≤ L ^ (B - (γ₀ + 1)) := by
      have h2' : L ^ (2 : ℝ) ≤ L ^ (B - (γ₀ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
      have h20 : (2 : ℝ) ≤ L := by
        have := Real.add_one_le_exp (20 : ℝ); linarith
      have hsq : (4 : ℝ) ≤ L ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith only [h20]
      linarith only [h2', hsq]
    have hLg : 0 < L ^ (γ₀ + 1) := Real.rpow_pos_of_pos hLpos _
    have hYL : L ^ (γ₀ + 1) ≤ (Y : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h4 hLg.le
      linarith only [hm, hsplit, hLB, hY_4]
    have hinv : L ^ (-γ₀ - 1) * L ^ (γ₀ + 1) = 1 := by
      rw [← Real.rpow_add hLpos, show -γ₀ - 1 + (γ₀ + 1) = (0 : ℝ) by ring, Real.rpow_zero]
    calc (H : ℝ) = ((H : ℝ) * L ^ (-γ₀ - 1)) * L ^ (γ₀ + 1) := by rw [mul_assoc, hinv, mul_one]
      _ ≤ ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) := mul_le_mul hlowMN hYL hLg.le (by positivity)
      _ = (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by ring
  -- V, J, R and the dyadic scales
  set V := Vmass H k lam with hVdef
  set J := ⌊L ^ ι⌋₊ with hJdef
  set m_exp := ⌊(ϱ * Real.log L / Real.log 2)⌋₊ with hm_exp
  set R : ℕ := 2 ^ m_exp with hRdef
  set DyR := KcSec10.W.DyadicR lam J Y with hDyRdef
  have hJ_ge1 : 1 ≤ J := Nat.le_floor (by
    push_cast; exact Real.one_le_rpow hL.le hι0.le)
  have hR_ge1 : 1 ≤ R := Nat.one_le_pow m_exp 2 (by norm_num)
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hVsq_le_L : V ^ 2 ≤ L := by
    calc V ^ 2 ≤ ((6 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ hV_pos.le hV_hi 2
      _ = (6 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
      _ ≤ L := h6k_le_L
  have hlog4Y : Real.log ((4 * Y : ℕ) : ℝ) ≤ 3 * (k : ℝ) * L ^ θ₂ := by
    have h4Y_le : ((4 * Y : ℕ) : ℝ) ≤ Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := by
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.exp_one_gt_d9
        have h22 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [this, h22]
      push_cast
      calc 4 * (Y : ℝ) ≤ Real.exp 2 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
            mul_le_mul he2 hY_hi (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := by rw [← Real.exp_add]
    have := (Real.log_le_log (by positivity) h4Y_le).trans_eq (Real.log_exp _)
    linarith only [this, hkL2]
  have hJ_le_r : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hLθι1 : 1 ≤ L ^ (θ₂ + ι) := Real.one_le_rpow hL.le (by linarith)
  have hDyadic_card : (DyR.card : ℝ) ≤ L := by
    have hcard1 : DyR.card ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) + 1 := by
      rw [hDyRdef]; unfold KcSec10.W.DyadicR
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hlog_bd : (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) ≤ 12 * (k : ℝ) * L ^ (θ₂ + ι) := by
      have hpow_le : ((2 : ℝ) ^ Nat.log 2 ((4 * Y) ^ (2 * J))) ≤ (((4 * Y) ^ (2 * J) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0))
      have hlog_ineq : (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) * Real.log 2 ≤
          (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) := by
        have h1' := Real.log_le_log (by positivity) hpow_le
        rw [Real.log_pow, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h1'
        exact h1'
      have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hprod : (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) ≤ 6 * (k : ℝ) * L ^ (θ₂ + ι) := by
        have h1' : (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) ≤
            (2 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) :=
          mul_le_mul (by linarith only [hJ_le_r]) hlog4Y
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * Y))) (by positivity)
        have h2' : (2 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) = 6 * (k : ℝ) * L ^ (θ₂ + ι) := by
          rw [Real.rpow_add hLpos]; ring
        linarith only [h1', h2']
      have h3' : (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) * (1 / 2) ≤ 6 * (k : ℝ) * L ^ (θ₂ + ι) := by
        have := mul_le_mul_of_nonneg_left hlog2_gt.le
          (Nat.cast_nonneg (Nat.log 2 ((4 * Y) ^ (2 * J))))
        linarith only [this, hlog_ineq, hprod]
      linarith only [h3']
    have hcard_r : (DyR.card : ℝ) ≤ (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) + 1 := by
      exact_mod_cast hcard1
    have : (1 : ℝ) ≤ 6 * (k : ℝ) * L ^ (θ₂ + ι) := by nlinarith only [hkr, hLθι1]
    linarith only [hcard_r, hlog_bd, hdybig, this]
  have h2R_gt : L ^ (θ₂ + ι) < 2 * (R : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : ϱ * Real.log L / Real.log 2 < (m_exp : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : ϱ * Real.log L < ((m_exp : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2_pos).mp hlt
    have hexp1 : L ^ ϱ = Real.exp (ϱ * Real.log L) := by
      rw [Real.rpow_def_of_pos hLpos, mul_comm]
    have hexp2 : 2 * (R : ℝ) = Real.exp (((m_exp : ℝ) + 1) * Real.log 2) := by
      show 2 * ((2 ^ m_exp : ℕ) : ℝ) = _
      rw [show 2 * ((2 ^ m_exp : ℕ) : ℝ) = (2 : ℝ) ^ (m_exp + 1) by push_cast; rw [pow_succ'],
        ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Nat.cast_add,
        Nat.cast_one, mul_comm]
    have hle' : L ^ (θ₂ + ι) ≤ L ^ ϱ := Real.rpow_le_rpow_of_exponent_le hL.le hθιϱ.le
    have : L ^ ϱ < 2 * (R : ℝ) := by rw [hexp1, hexp2]; exact Real.exp_lt_exp.mpr hmul
    linarith
  have hθι0 : 0 < θ₂ + ι := by linarith
  have hR0 : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_ge1
  have hLR : L ^ (1 / (R : ℝ)) ≤ KL := by
    rw [Real.rpow_def_of_pos hLpos, hKLdef]
    apply Real.exp_le_exp.mpr
    have hlog := Real.log_le_rpow_div hLpos.le hθι0
    have h1' : Real.log L * (θ₂ + ι) ≤ L ^ (θ₂ + ι) := (le_div_iff₀ hθι0).mp hlog
    rw [mul_one_div, div_le_div_iff₀ hR0 hθι0]
    linarith
  have hDy_props : ∀ r ∈ DyR,
      1 ≤ 2 ^ r ∧ Real.exp ((J : ℝ) * lam 1) / 2 ≤ ((2 ^ r : ℕ) : ℝ) ∧
        2 ^ r ≤ (4 * Y) ^ (2 * J) := by
    intro r hr
    rw [hDyRdef] at hr; unfold KcSec10.W.DyadicR at hr
    rcases Finset.mem_filter.mp hr with ⟨hr_rng, hr_lo⟩
    have hr_le : r ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_rng)
    refine ⟨Nat.one_le_pow r 2 (by norm_num), hr_lo, ?_⟩
    exact (Nat.pow_le_pow_right (by norm_num) hr_le).trans
      (Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0)))
  -- the rough parts (10.5)
  set z := Real.exp (L ^ ζ) with hzdef
  set I_M := (Finset.Ioc M₁ M₂).filter
    (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H) with hI_M
  have hIMb : (I_M.card : ℝ) ≤ Cr * (M : ℝ) * L ^ (-ζ) := by
    have hsub : I_M ⊆ (Finset.Ioc M₁ M₂).filter
        (fun m => Real.exp (Real.log (H : ℝ) ^ ζ) < (m.minFac : ℝ)) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, h1', _⟩
      have hm2 : 2 ≤ m := by have := (Finset.mem_Ioc.mp hmI).1; omega
      refine Finset.mem_filter.mpr ⟨hmI, ?_⟩
      rcases h1' with h1' | h1'
      · omega
      · exact h1'
    refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
    exact hrough_count H hHr M M₁ M₂ hM_lo (by omega)
  have hINb : (((Finset.Ioc N₁ N₂).filter (fun n => β n ≠ 0)).card : ℝ) ≤
      cβ * (N₀ : ℝ) * L ^ (-ζβ) := by
    rcases hrcases with ⟨hrb, hz0, hi⟩ | ⟨hrb, hz0, hi⟩
    · rw [hcβdef, hi, hz0, neg_zero, Real.rpow_zero]
      have h1' : ((Finset.Ioc N₁ N₂).filter (fun n => β n ≠ 0)).card ≤ N₀ := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Nat.card_Ioc]; omega
      have h2' : (((Finset.Ioc N₁ N₂).filter (fun n => β n ≠ 0)).card : ℝ) ≤ (N₀ : ℝ) := by
        exact_mod_cast h1'
      linarith
    · rw [hcβdef, hi, hz0]
      have hsub : (Finset.Ioc N₁ N₂).filter (fun n => β n ≠ 0) ⊆ (Finset.Ioc N₁ N₂).filter
          (fun m => Real.exp (Real.log (H : ℝ) ^ ζ) < (m.minFac : ℝ)) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnI, hβn⟩
        have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hnI).1; omega
        refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
        by_contra hcon
        apply hβn
        refine hrough hrb n ?_
        intro hR
        rcases hR with hR | hR
        · omega
        · exact hcon hR
      have h1' := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
      have h2' := hrough_count H hHr N₀ N₁ N₂ hN₀_lo (by omega)
      have h3' : (1 : ℝ) * Cr + (1 - 1) = Cr := by ring
      rw [h3']
      exact h1'.trans h2'
  -- abbreviations
  set cs : ℕ → ℂ := fun r => ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) with hcs
  set pT : ℕ → ℂ := fun D => KcSec10.W.pairTw H k lam KcThm26.bump0 KcThm26.cutoff0 A₀ J M N₀ Y D
    I_M (Finset.Ioc N₁ N₂) (fun m => star (α m)) β W with hpT
  set pA : ℕ → ℂ := fun D => KcSec10.W.pairAw H k lam KcThm26.bump0 KcThm26.cutoff0 A₀ J M N₀ Y D
    I_M (Finset.Ioc N₁ N₂) (fun m => star (α m)) β W
    (KcSec10.W.goodExt H k lam Y D (fun c ρ =>
      KcSec10.Cells.G3 H k lam T Y D d₁ γ₀ ((M : ℝ) * (N₀ : ℝ)) c ρ)) with hpA
  set Qw := KcSec10.W.QYw H k lam KcThm26.bump0 (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β Y W
    with hQw
  set Qm := KcSec10.W.QmajYw H k lam KcThm26.bump0 KcThm26.cutoff0 A₀ (Finset.Ioc M₁ M₂)
    (Finset.Ioc N₁ N₂) α β Y W with hQm
  -- Pieces 1, 2 (Steps 4 and 3)
  have hP1 : ‖Qw - Qm - ∑ r ∈ DyR, cs r * pT (2 ^ r)‖ ≤
      C53 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) * L ^ (-Eh) :=
    h53 H hH53 lam hFam M N₀ M₁ M₂ N₁ N₂ hM_lo hN₀_lo hMN_nat hM1 hM2 hN01 hN2 α β hCo' W Y hY1
      hAY
  have hP2 : ‖Qm‖ ≤
      C3 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) * L ^ (-Eh) :=
    h3 H hH3' lam hFam hHP M N₀ M₁ M₂ N₁ N₂ hM_lo hN₀_lo hMN_le hM1 hM2 hN01 hN2 α β hCo' hMP
      Y hY1 hAY U l T hcells
  -- Piece 3 (Step 5 with the third test of Step 7)
  have hExt : ∀ D : ℕ, 1 ≤ D → KcSec10.W.ExtCond H k lam ι A₀ C (Eh + 2) Y D K' (2 ^ (k + 9))
      (144 * 2 ^ k) (fun c ρ => KcSec10.Cells.G3 H k lam T Y D d₁ γ₀ ((M : ℝ) * (N₀ : ℝ)) c ρ) :=
    fun D hD => KcSec10.Cells.extCond_G3 hFam hB_2 hθ12 hL20 hk1 T Y D d₁ γ₀
      ((M : ℝ) * (N₀ : ℝ)) ι A₀ C (Eh + 2) hd₁ (by linarith) hι0.le hD (by linarith)
  have hLAQ_pos : 0 < L ^ Eh := Real.rpow_pos_of_pos hLpos Eh
  have hP3 : ‖∑ r ∈ DyR, cs r * (pT (2 ^ r) - pA (2 ^ r))‖ ≤
      C1 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) * L ^ (-Eh) := by
    have hper : ∀ r ∈ DyR,
        ‖cs r * (pT (2 ^ r) - pA (2 ^ r))‖ ≤
          V ^ 2 * C1 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ (Eh + 2) := by
      intro r hr
      obtain ⟨hD1, _, hD_hi⟩ := hDy_props r hr
      have hbad_D : ‖pT (2 ^ r) - pA (2 ^ r)‖ ≤
          C1 * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ (Eh + 2) :=
        h1 H hH1 lam hFam M N₀ M₁ M₂ N₁ N₂ Y (2 ^ r) hM_lo hN₀_lo hM1 hM12 hM2 hN01 hN12 hN2 hY1
          hHYMN hAY hD1 hD_hi (fun m => star (α m)) β (fun m => by rw [norm_star]; exact hα m) hβ
          W _ (hExt (2 ^ r) hD1)
      have hD_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      have hscal_nn : 0 ≤ V ^ 2 / ((2 ^ r : ℕ) : ℝ) := div_nonneg (sq_nonneg V) hD_pos.le
      show ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * (pT (2 ^ r) - pA (2 ^ r))‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscal_nn]
      calc (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) * _
          ≤ (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
              (C1 * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ (Eh + 2)) :=
            mul_le_mul_of_nonneg_left hbad_D hscal_nn
        _ = V ^ 2 * C1 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ (Eh + 2) := by
            field_simp [hD_pos.ne']
    have hLE_eq : L ^ (Eh + 2) = L ^ Eh * (L * L) := by
      rw [Real.rpow_add hLpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    have hneg : L ^ (-Eh) = 1 / L ^ Eh := by rw [Real.rpow_neg hLpos.le, one_div]
    calc _ ≤ ∑ r ∈ DyR, ‖cs r * (pT (2 ^ r) - pA (2 ^ r))‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ DyR, V ^ 2 * C1 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ (Eh + 2) :=
          Finset.sum_le_sum hper
      _ = ((DyR.card : ℝ) * V ^ 2) * (C1 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ (Eh + 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (L * L) * (C1 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ (Eh + 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hDyadic_card hVsq_le_L (sq_nonneg V) hLpos.le)
            (div_nonneg (mul_nonneg (mul_nonneg hC1.le (mul_nonneg (Nat.cast_nonneg M)
              (Nat.cast_nonneg N₀))) (Nat.cast_nonneg Y)) (Real.rpow_nonneg hLpos.le _))
      _ = C1 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) * L ^ (-Eh) := by
          rw [hLE_eq, hneg]; field_simp [hLpos.ne', hLAQ_pos.ne']
  -- Piece 4 (Step 8): one scale
  set sDf : ℕ → ℝ := fun r => ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1)) *
    ∑ c ∈ (Finset.Icc 1 (8 * 2 ^ r * Y)).filter
      (fun c => KcSec10.W.IsProdCard H k lam (J + 1) c ∧ 2 ^ r * Y ≤ 2 * c), (1 : ℝ) / (c : ℝ)
    with hsDf
  have hsD_nn : ∀ r, 0 ≤ sDf r := fun r =>
    mul_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg _) k) (pow_nonneg hV_pos.le _))
      (Finset.sum_nonneg fun c _ => by positivity)
  have hFE : 2 * C_β - (ζ + ζβ) - F = -E := by rw [hFdef, hCβdef]; ring
  have hP4r : ∀ r ∈ DyR, ‖cs r * pA (2 ^ r)‖ ≤
      V ^ 2 * K1 * (((M : ℝ) * (N₀ : ℝ) * (Y : ℝ)) * (L ^ (-E) * u)) *
        (sDf r) ^ (1 - 1 / (2 * (R : ℝ))) := by
    intro r hr
    obtain ⟨hD1, _, hD_hi⟩ := hDy_props r hr
    let P : KcSec10.W.TR.PrmW :=
      { θ₂ := θ₂, ι := ι, ϱ := ϱ, δ := δ, A₀ := A₀, k := k, η := KcThm26.bump0,
        ψ := KcThm26.cutoff0, H := H, lam := lam, M := M, N₀ := N₀, Y := Y, D := 2 ^ r,
        g₁ := 1 / 5, g₂ := 7 / 10, U := U, T := T,
        ext := fun c ρ => KcSec10.Cells.G3 H k lam T Y (2 ^ r) d₁ γ₀ ((M : ℝ) * (N₀ : ℝ)) c ρ }
    have hHyp : KcSec10.W.TR.HypW P :=
      { hθ0 := hθ0, hθ1 := hθ12, hι := hι0, hϱι := hθιϱ, hϱ1 := hϱ, hδ0 := hδ, hδ1 := hδ2,
        hA₀ := hA₀, hk := hk1, hg₁ := by norm_num, hη := hη.2.2, hψ := hψ.2.2.2.2,
        hψ5 := hψ.2.2.1, hH := hH4,
        hlam1 := by
          have h1' : B * Real.log L ≤ lam 1 := hFam.1
          have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL.le
          show 2 * Real.log L ≤ lam 1
          nlinarith only [h1', hlogL, hB_2],
        hlamk := hFam.2.1, hlam7 := hFam.2.2, hM := hM_lo, hN := hN₀_lo, hMN := hMN_nat,
        hY1 := hY1, hHYMN := hHYMN, hAY := hAY, hD1 := hD1, hDhi := hD_hi,
        hext_per := fun c ρ m => KcSec10.Cells.G3_add_int H k lam T Y (2 ^ r) d₁ γ₀ _ c ρ m,
        hext_sw := by
          intro c hc
          have hc' := Finset.mem_filter.mp hc
          have hcI := Finset.mem_Icc.mp hc'.1
          obtain ⟨_, _, Z, hZc, _, hZsw⟩ := hExt (2 ^ r) hD1 c hcI.1 hcI.2 hc'.2
          refine ⟨Z, le_trans hZc ?_, hZsw⟩
          show 144 * 2 ^ k * L ^ K' * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) ≤
            Real.exp (L ^ θ₂) * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ)
          have hD0 : (0 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
          have hY0 : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg _
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZL hD0) hY0 }
    have htrans := hTr P rfl rfl rfl rfl rfl hHyp (by show H₂ ≤ H; omega)
    have hA26 : ∀ b ∈ U, b ∈ AY H k lam Y → KcThm114.nuY H k lam T Y b ≤ υ₁ :=
      fun b hb _ => (Finset.mem_filter.mp (hU hb)).2
    have hmodel := hA11 P rfl rfl rfl rfl rfl rfl rfl le_rfl le_rfl (by show N₄ ≤ H; omega) hFam
      hM_ge1 hN₀_ge1 hY1 hAY hD1 hD_hi hlowMN l υ₁ hcells hυ0 hυ1 hυL hA26 (fun c ρ => Iff.rfl)
    have hS_D := sum_normSqF_le2 (J := J) (ζ := ζ) (lam := lam) (C_β := C_β) (M₁ := M₁)
      (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (D := 2 ^ r) hH4 hk1 hCβ hdisj hlam hle hM1 hM2 hN01 hN2
      hY1 hD1 hV_pos hα' hβ' hIMb hINb
    have hS_D' : (∑ g ∈ Finset.range H, KcSec10.W.kappaJ H k lam J *
        ∑ u ∈ KcSec10.W.SFiber H k lam J M N₀ Y (2 ^ r) g,
          ‖KcSec10.W.fD I_M (Finset.Ioc N₁ N₂) (fun m => star (α m)) β u‖ ^ 2) ≤
        8 * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (Cr * (M : ℝ) * L ^ (-ζ)) *
          (cβ * (N₀ : ℝ) * L ^ (-ζβ)) * L ^ (2 * C_β) * sDf r := hS_D
    have hXp : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) :=
      mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
        (Nat.cast_pos.mpr (by omega))) (Nat.cast_pos.mpr (by omega))
    have hS_eq : 8 * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (Cr * (M : ℝ) * L ^ (-ζ)) *
        (cβ * (N₀ : ℝ) * L ^ (-ζβ)) * L ^ (2 * C_β) * sDf r =
        8 * cMN * (((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          L ^ (2 * C_β - (ζ + ζβ)) * sDf r := by
      rw [hcMNdef, show 2 * C_β - (ζ + ζβ) = -ζ + -ζβ + 2 * C_β by ring,
        Real.rpow_add hLpos, Real.rpow_add hLpos]
      ring
    have hS0 : 0 ≤ 8 * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (Cr * (M : ℝ) * L ^ (-ζ)) *
        (cβ * (N₀ : ℝ) * L ^ (-ζβ)) * L ^ (2 * C_β) * sDf r := by
      rw [hS_eq]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcMN) hXp.le)
        (Real.rpow_nonneg hLpos.le _)) (hsD_nn r)
    have hmain : ‖cs r * pA (2 ^ r)‖ ≤
        V ^ 2 * K1 * ((M : ℝ) * (N₀ : ℝ) * (Y : ℝ)) * (L ^ (-E) * u) *
          sDf r ^ (1 - 1 / (2 * (R : ℝ))) :=
      scale_bound P rfl rfl hψ.2.2.2.1 (x₁ := M₁) (x₂ := M₂) (y₁ := N₁) (y₂ := N₂) (ζ := ζ)
        (C_β := C_β) (ζs := ζ + ζβ) (F := F) (E := E) (d₁ := d₁) (u := u)
        (sD := sDf r) (C₂ := C₂) (C₄ := C₄) (cMN := cMN) (KL := KL)
        hH4 hk1 hCβ hdisj hlam hle hM_ge1 hN₀_ge1 hMN_nat hY1 hD1 hz hV_pos
        (fun m => by rw [norm_star]; exact hα' m) hβ' I_M rfl hS_D' hS0 hS_eq.le hu hud
        hC₂.le hC₄.le htrans hmodel hcMN (hsD_nn r) (by linarith) (by linarith) hFE hJ_ge1 hD_hi
        hJ_le_r hlog4Y h2R_gt hLR
    exact hmain.trans (le_of_eq (by ring))
  have hP4 : ‖∑ r ∈ DyR, cs r * pA (2 ^ r)‖ ≤
      K4 * (((M : ℝ) * (N₀ : ℝ) * (Y : ℝ)) * (L ^ (-E) * u)) := by
    refine (norm_sum_le _ _).trans ?_
    have hsum := dyadic_sum (H := H) (k := k) (J := J) (Y := Y) (lam := lam) (R := R) (L := L)
      (KL := KL) (K1 := K1) (X := ((M : ℝ) * (N₀ : ℝ) * (Y : ℝ)) * (L ^ (-E) * u))
      hk1 hY1 hR_ge1 hL hKLpos.le hK1pos.le (by positivity) hdisj hV_pos hV_hi DyR
      (fun r hr => (hDy_props r hr).2.2) hDyadic_card hLR (fun r => ‖cs r * pA (2 ^ r)‖) hP4r
    exact hsum.trans_eq (by rw [hK4def]; ring)
  -- the four pieces
  have hdecomp : Qw = (Qw - Qm - ∑ r ∈ DyR, cs r * pT (2 ^ r)) + Qm +
      ∑ r ∈ DyR, cs r * (pT (2 ^ r) - pA (2 ^ r)) + ∑ r ∈ DyR, cs r * pA (2 ^ r) := by
    have hsplit : ∑ r ∈ DyR, cs r * (pT (2 ^ r) - pA (2 ^ r)) + ∑ r ∈ DyR, cs r * pA (2 ^ r) =
        ∑ r ∈ DyR, cs r * pT (2 ^ r) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
    linear_combination -hsplit
  rw [hdecomp]
  have hXY : 0 ≤ ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) := by positivity
  have e1 : C53 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) * L ^ (-Eh) ≤
      C53 * (((M : ℝ) * (N₀ : ℝ) * (Y : ℝ)) * (L ^ (-E) * u)) := by
    have := mul_le_mul_of_nonneg_left hEh_le (mul_nonneg hC53.le hXY)
    linarith only [this]
  have e2 : C3 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) * L ^ (-Eh) ≤
      C3 * (((M : ℝ) * (N₀ : ℝ) * (Y : ℝ)) * (L ^ (-E) * u)) := by
    have := mul_le_mul_of_nonneg_left hEh_le (mul_nonneg hC3.le hXY)
    linarith only [this]
  have e3 : C1 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) * L ^ (-Eh) ≤
      C1 * (((M : ℝ) * (N₀ : ℝ) * (Y : ℝ)) * (L ^ (-E) * u)) := by
    have := mul_le_mul_of_nonneg_left hEh_le (mul_nonneg hC1.le hXY)
    linarith only [this]
  have hXu : 0 ≤ ((M : ℝ) * (N₀ : ℝ) * (Y : ℝ)) * (L ^ (-E) * u) := by positivity
  have hKeq : K = (C53 + C3 + C1 + K4) * (((M : ℝ) * (N₀ : ℝ) * (Y : ℝ)) * (L ^ (-E) * u)) +
      ((M : ℝ) * (N₀ : ℝ) * (Y : ℝ)) * (L ^ (-E) * u) := by
    rw [hKdef, hC_totdef]; ring
  have htot := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hP1 hP2)) hP3)) hP4)
  refine htot.trans ?_
  rw [hKeq]
  linarith only [e1, e2, e3, hXu]

end KcSec10.P1017
