import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.L1Interface
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseFourier
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseTaperDual
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseWeylElim
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseReadoutBase

/-!
# Peluse Single-Slot Readout Engine (`PeluseReadout`)

Completes Part B (Single-Slot Readout) of the serial inverse geometry:
1. `SingleSlotReadoutHyp` (exact contract consumed by serial single-slot deletion).
2. Terminal two-slot finite DFT on `J_m`, Parseval split, reverse-degree Weyl elimination,
   `ZMod M` frequency counting (`PeluseExt.card_weylFreqSet_le`), and shifted sub-block selection
   (`terminal_block_extract_char`).
3. Global `q`-step-Lipschitz correlator assembly via
   `PeluseExt.exists_global_stepLipschitz_of_block_chars`, proving
   `single_slot_readout_of_slotPeel`.
-/

namespace Conjectures.Goldbach.Ogp07.PeluseReadout

open Finset
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Exact Verbatim Single-Slot Readout Contract -/

/-- Part B single-slot readout contract: given a strictly increasing positive-degree tail
`P : Fin (r + 2) → Polynomial ℤ` (`P 0 = 0`, `(P i).eval 0 = 0`) and linear phase `β`
(`β = 0 ∨ 2 ≤ deg (P 1)`), extracts a global `1`-bounded `q`-step-Lipschitz test `ψ`
correlating with `f (Fin.succ 0)` over `[1 - A_P * L₁, Z + A_P * L₁]`. -/
def SingleSlotReadoutHyp : Prop :=
  ∀ (r : ℕ) (P : Fin (r + 2) → Polynomial ℤ),
    P 0 = 0 →
    (∀ i : Fin (r + 2), (P i).eval 0 = 0) →
    (∀ i j : Fin (r + 2), i < j → (P i).natDegree < (P j).natDegree) →
    ∃ (C₁ B c₁ c₀ : ℝ) (Y₀ : ℕ),
      1 ≤ C₁ ∧ 1 ≤ B ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 < c₀ ∧ 1 ≤ Y₀ ∧
      ∀ (Y Z : ℕ), Y₀ ≤ Y → Y ^ (P (Fin.last (r + 1))).natDegree ≤ Z →
        let L₁ : ℕ := Y ^ (P (Fin.succ (0 : Fin (r + 1)))).natDegree
        let A_P : ℕ := ∑ t ∈ Finset.range ((P (Fin.succ (0 : Fin (r + 1)))).natDegree + 1),
          ((P (Fin.succ (0 : Fin (r + 1)))).coeff t).natAbs
        ∀ (β : ℝ) (f : Fin (r + 2) → ℤ → ℂ) (δ : ℝ),
          (β = 0 ∨ 2 ≤ (P (Fin.succ (0 : Fin (r + 1)))).natDegree) →
          0 < δ → δ ≤ 1 →
          (∀ i n, ‖f i n‖ ≤ 1) →
          (∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → f 0 n = 0) →
          δ * ((Z : ℝ) * (Y : ℝ)) ≤
            ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
              Common.eC (β * (y : ℝ)) *
                ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
                  ∏ i : Fin (r + 2), f i (x + (P i).eval y)‖ →
          δ ≤ (Y : ℝ) ^ (-c₀) ∨
            ∃ (q : ℕ) (ψ : ℤ → ℂ),
              1 ≤ q ∧ (q : ℝ) ≤ C₁ * δ ^ (-B) ∧
              (∀ n : ℤ, ‖ψ n‖ ≤ 1) ∧
              PeluseExt.IsStepLipschitz q (C₁ * δ ^ (-B) / (L₁ : ℝ)) ψ ∧
              c₁ * δ ^ B * (Z : ℝ) ≤
                ‖∑ n ∈ Finset.Icc (1 - (A_P : ℤ) * (L₁ : ℤ)) ((Z : ℤ) + (A_P : ℤ) * (L₁ : ℤ)),
                  f (Fin.succ (0 : Fin (r + 1))) n * ψ n‖

/-! ### 2. Step B2 + B3: Terminal Two-Slot DFT and Frequency Extraction -/

/-- Finite DFT + Parseval split on a single length-`L₁` block `I_m`: isolates the set `GoodF` of
frequencies `ξ ∈ range M` whose `y`-exponential sum exceeds `γ * Y`. -/
private lemma terminal_dft_good_sum {M L₁ A_P Y : ℕ} {x₀ : ℤ} {ρ : ℝ}
    (hY : 1 ≤ Y) (hL₁ : 1 ≤ L₁) (hAP : 1 ≤ A_P) (hM : M = (2 * A_P + 2) * L₁)
    (hρ0 : 0 < ρ)
    {P1 : Polynomial ℤ} (hEvalBd : ∀ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), |P1.eval y| ≤ (A_P : ℤ) * (L₁ : ℤ))
    (R : ℤ → ℝ) {a g : ℤ → ℂ} (ha1 : ∀ n, ‖a n‖ ≤ 1) (hg1 : ∀ n, ‖g n‖ ≤ 1)
    (hCorr : ρ * ((L₁ : ℝ) * (Y : ℝ)) ≤
      ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), Common.eC (R y) *
        ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L₁ : ℤ)), a x * g (x + P1.eval y)‖) :
    let J_m : Finset ℤ := Finset.Icc (x₀ + 1 - (A_P : ℤ) * (L₁ : ℤ)) (x₀ + (L₁ : ℤ) + (A_P : ℤ) * (L₁ : ℤ))
    let S_A : ℝ := 2 * (A_P : ℝ) + 1
    let γ : ℝ := ρ / (2 * S_A)
    let yExp : ℕ → ℂ := fun ξ =>
      ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        Common.eC (R y + ((ξ : ℝ) / (M : ℝ)) * ((P1.eval y : ℤ) : ℝ))
    (ρ / 2) * (L₁ : ℝ) ≤
      ∑ ξ ∈ (Finset.range M).filter (fun ξ => γ * (Y : ℝ) ≤ ‖yExp ξ‖),
        ‖Peluse.dftS M J_m g ξ‖ := by
  intro J_m S_A γ yExp
  let I_m : Finset ℤ := Finset.Icc (x₀ + 1) (x₀ + (L₁ : ℤ))
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.mul_pos (by omega) hL₁
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hL₁Pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (show 0 < L₁ by omega)
  have hSA3 : (3 : ℝ) ≤ S_A := by
    have : (1 : ℝ) ≤ (A_P : ℝ) := by exact_mod_cast hAP
    dsimp [S_A]; linarith
  have hL₁LeM : (L₁ : ℝ) ≤ (M : ℝ) := by
    have : L₁ ≤ M := by rw [hM]; exact Nat.le_mul_of_pos_left L₁ (by omega)
    exact_mod_cast this
  let loJ : ℤ := x₀ + 1 - (A_P : ℤ) * (L₁ : ℤ)
  have hJmSub : J_m ⊆ Finset.Icc loJ (loJ + (M : ℤ) - 1) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
    have hMeq : (M : ℤ) = (2 * (A_P : ℤ) + 2) * (L₁ : ℤ) := by rw [hM]; push_cast; ring
    have hL₁Z : (0 : ℤ) < (L₁ : ℤ) := by exact_mod_cast (show 0 < L₁ by omega)
    exact Finset.mem_Icc.mpr ⟨h1, by dsimp [loJ]; linarith⟩
  have hImSub : I_m ⊆ Finset.Icc loJ (loJ + (M : ℤ) - 1) := by
    intro n hn
    refine hJmSub ?_
    rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
    have hAL0 : (0 : ℤ) ≤ (A_P : ℤ) * (L₁ : ℤ) := by positivity
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let aHat : ℕ → ℂ := fun ξ => ∑ x ∈ I_m, a x * Common.eC (((ξ : ℝ) * (x : ℝ)) / (M : ℝ))
  have hDFTId :
      ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), Common.eC (R y) * ∑ x ∈ I_m, a x * g (x + P1.eval y) =
      ((M : ℂ)⁻¹) * ∑ ξ ∈ Finset.range M, Peluse.dftS M J_m g ξ * aHat ξ * yExp ξ := by
    have hStep1 :
        ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), Common.eC (R y) * ∑ x ∈ I_m, a x * g (x + P1.eval y) =
        ((M : ℂ)⁻¹) * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ∑ x ∈ I_m, ∑ ξ ∈ Finset.range M,
          Peluse.dftS M J_m g ξ * (a x * Common.eC (((ξ : ℝ) * (x : ℝ)) / (M : ℝ))) *
            Common.eC (R y + ((ξ : ℝ) / (M : ℝ)) * ((P1.eval y : ℤ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hMemJ : x + P1.eval y ∈ J_m := by
        rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
        rcases abs_le.mp (hEvalBd y hy) with ⟨hLo, hHi⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hInv := Peluse.dftS_inversion hM1 hJmSub g hMemJ
      rw [← hInv, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have hArg : ((ξ : ℝ) * ((x + P1.eval y : ℤ) : ℝ)) / (M : ℝ) =
          ((ξ : ℝ) * (x : ℝ)) / (M : ℝ) + ((ξ : ℝ) / (M : ℝ)) * ((P1.eval y : ℤ) : ℝ) := by
        push_cast; ring
      rw [hArg, Peluse.eC_add, eC_eq_peluse, eC_eq_peluse, eC_eq_peluse, Peluse.eC_add]
      ring
    rw [hStep1]
    congr 1
    calc
      ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ∑ x ∈ I_m, ∑ ξ ∈ Finset.range M,
          Peluse.dftS M J_m g ξ * (a x * Common.eC (((ξ : ℝ) * (x : ℝ)) / (M : ℝ))) *
            Common.eC (R y + ((ξ : ℝ) / (M : ℝ)) * ((P1.eval y : ℤ) : ℝ))
          = ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ∑ ξ ∈ Finset.range M, ∑ x ∈ I_m,
              Peluse.dftS M J_m g ξ * (a x * Common.eC (((ξ : ℝ) * (x : ℝ)) / (M : ℝ))) *
                Common.eC (R y + ((ξ : ℝ) / (M : ℝ)) * ((P1.eval y : ℤ) : ℝ)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ ξ ∈ Finset.range M, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ∑ x ∈ I_m,
            Peluse.dftS M J_m g ξ * (a x * Common.eC (((ξ : ℝ) * (x : ℝ)) / (M : ℝ))) *
              Common.eC (R y + ((ξ : ℝ) / (M : ℝ)) * ((P1.eval y : ℤ) : ℝ)) :=
            Finset.sum_comm
      _ = ∑ ξ ∈ Finset.range M, Peluse.dftS M J_m g ξ * aHat ξ * yExp ξ := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            dsimp [aHat, yExp]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
  have hCSParseval :
      ∑ ξ ∈ Finset.range M, ‖Peluse.dftS M J_m g ξ‖ * ‖aHat ξ‖ ≤ (M : ℝ) * (L₁ : ℝ) * S_A := by
    have hP1 : ∑ ξ ∈ Finset.range M, ‖Peluse.dftS M J_m g ξ‖ ^ 2 ≤ (M : ℝ) * ((L₁ : ℝ) * S_A) := by
      rw [Peluse.dftS_parseval hM1 hJmSub g]
      refine mul_le_mul_of_nonneg_left ?_ hMPos.le
      calc
        ∑ n ∈ J_m, ‖g n‖ ^ 2 ≤ ∑ _n ∈ J_m, (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => by
              have h := pow_le_pow_left₀ (norm_nonneg (g n)) (hg1 n) 2
              simpa using h
        _ = (J_m.card : ℝ) := by simp
        _ = (L₁ : ℝ) * S_A := by
            have hCard : J_m.card = (2 * A_P + 1) * L₁ := by
              dsimp [J_m]; rw [Int.card_Icc]
              have hEq : x₀ + (L₁ : ℤ) + (A_P : ℤ) * (L₁ : ℤ) + 1 -
                  (x₀ + 1 - (A_P : ℤ) * (L₁ : ℤ)) = (((2 * A_P + 1) * L₁ : ℕ) : ℤ) := by
                push_cast; ring
              rw [hEq, Int.toNat_natCast]
            rw [hCard]; dsimp [S_A]; push_cast; ring
    have hP2 : ∑ ξ ∈ Finset.range M, ‖aHat ξ‖ ^ 2 ≤ (M : ℝ) * (L₁ : ℝ) := by
      have hNormA : ∀ ξ : ℕ, ‖aHat ξ‖ = ‖Peluse.dftS M I_m (fun x => star (a x)) ξ‖ := by
        intro ξ
        have hSt : star (aHat ξ) = Peluse.dftS M I_m (fun x => star (a x)) ξ := by
          dsimp [aHat]; unfold Peluse.dftS
          rw [map_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [map_mul, ← Complex.star_def, eC_eq_peluse, Peluse.star_eC]
        rw [← norm_star, hSt]
      simp_rw [hNormA]
      rw [Peluse.dftS_parseval hM1 hImSub (fun x => star (a x))]
      refine mul_le_mul_of_nonneg_left ?_ hMPos.le
      calc
        ∑ x ∈ I_m, ‖star (a x)‖ ^ 2 ≤ ∑ _x ∈ I_m, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => by
              rw [norm_star]
              have h := pow_le_pow_left₀ (norm_nonneg (a x)) (ha1 x) 2
              simpa using h
        _ = (L₁ : ℝ) := by
            have hCard : I_m.card = L₁ := by dsimp [I_m]; rw [Int.card_Icc]; omega
            simp [hCard]
    have hSq : (∑ ξ ∈ Finset.range M, ‖Peluse.dftS M J_m g ξ‖ * ‖aHat ξ‖) ^ 2 ≤
        ((M : ℝ) * (L₁ : ℝ) * S_A) ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M)
        (fun ξ => ‖Peluse.dftS M J_m g ξ‖) (fun ξ => ‖aHat ξ‖)
      have h2 : (∑ ξ ∈ Finset.range M, ‖Peluse.dftS M J_m g ξ‖ ^ 2) *
          (∑ ξ ∈ Finset.range M, ‖aHat ξ‖ ^ 2) ≤
          ((M : ℝ) * ((L₁ : ℝ) * S_A)) * ((M : ℝ) * (L₁ : ℝ)) :=
        mul_le_mul hP1 hP2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have h3 : ((M : ℝ) * ((L₁ : ℝ) * S_A)) * ((M : ℝ) * (L₁ : ℝ)) ≤
          ((M : ℝ) * (L₁ : ℝ) * S_A) ^ 2 := by
        have hMLSq : 0 ≤ ((M : ℝ) * (L₁ : ℝ)) ^ 2 := sq_nonneg _
        have hSAle : S_A ≤ S_A ^ 2 := by nlinarith
        have hEq1 : ((M : ℝ) * ((L₁ : ℝ) * S_A)) * ((M : ℝ) * (L₁ : ℝ)) =
            ((M : ℝ) * (L₁ : ℝ)) ^ 2 * S_A := by ring
        have hEq2 : ((M : ℝ) * (L₁ : ℝ) * S_A) ^ 2 = ((M : ℝ) * (L₁ : ℝ)) ^ 2 * S_A ^ 2 := by ring
        rw [hEq1, hEq2]; exact mul_le_mul_of_nonneg_left hSAle hMLSq
      exact h1.trans (h2.trans h3)
    have hSumNN : 0 ≤ ∑ ξ ∈ Finset.range M, ‖Peluse.dftS M J_m g ξ‖ * ‖aHat ξ‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [show 0 ≤ (M : ℝ) * (L₁ : ℝ) * S_A by positivity]
  let GoodF := (Finset.range M).filter (fun ξ => γ * (Y : ℝ) ≤ ‖yExp ξ‖)
  let BadF := (Finset.range M).filter (fun ξ => ¬ (γ * (Y : ℝ) ≤ ‖yExp ξ‖))
  have hNormAll :
      ρ * ((L₁ : ℝ) * (Y : ℝ)) ≤
        (M : ℝ)⁻¹ * ∑ ξ ∈ Finset.range M, ‖Peluse.dftS M J_m g ξ‖ * ‖aHat ξ‖ * ‖yExp ξ‖ := by
    refine hCorr.trans ?_
    rw [hDFTId, norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hMPos.le)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
    rw [norm_mul, norm_mul]
  have hSplit :
      ∑ ξ ∈ Finset.range M, ‖Peluse.dftS M J_m g ξ‖ * ‖aHat ξ‖ * ‖yExp ξ‖ =
        (∑ ξ ∈ GoodF, ‖Peluse.dftS M J_m g ξ‖ * ‖aHat ξ‖ * ‖yExp ξ‖) +
        ∑ ξ ∈ BadF, ‖Peluse.dftS M J_m g ξ‖ * ‖aHat ξ‖ * ‖yExp ξ‖ :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range M)
      (fun ξ => γ * (Y : ℝ) ≤ ‖yExp ξ‖) _).symm
  have hBad :
      (M : ℝ)⁻¹ * ∑ ξ ∈ BadF, ‖Peluse.dftS M J_m g ξ‖ * ‖aHat ξ‖ * ‖yExp ξ‖ ≤
        (ρ / 2) * ((L₁ : ℝ) * (Y : ℝ)) := by
    have h1 : ∑ ξ ∈ BadF, ‖Peluse.dftS M J_m g ξ‖ * ‖aHat ξ‖ * ‖yExp ξ‖ ≤
        (∑ ξ ∈ Finset.range M, ‖Peluse.dftS M J_m g ξ‖ * ‖aHat ξ‖) * (γ * (Y : ℝ)) := by
      calc
        ∑ ξ ∈ BadF, ‖Peluse.dftS M J_m g ξ‖ * ‖aHat ξ‖ * ‖yExp ξ‖
            ≤ ∑ ξ ∈ BadF, (‖Peluse.dftS M J_m g ξ‖ * ‖aHat ξ‖) * (γ * (Y : ℝ)) := by
              refine Finset.sum_le_sum fun ξ hξ => ?_
              have hNot := (Finset.mem_filter.mp hξ).2
              exact mul_le_mul_of_nonneg_left (le_of_not_ge hNot) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (∑ ξ ∈ BadF, ‖Peluse.dftS M J_m g ξ‖ * ‖aHat ξ‖) * (γ * (Y : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ ξ ∈ Finset.range M, ‖Peluse.dftS M J_m g ξ‖ * ‖aHat ξ‖) * (γ * (Y : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (by dsimp [γ]; positivity)
    calc
      (M : ℝ)⁻¹ * ∑ ξ ∈ BadF, ‖Peluse.dftS M J_m g ξ‖ * ‖aHat ξ‖ * ‖yExp ξ‖
          ≤ (M : ℝ)⁻¹ * (((M : ℝ) * (L₁ : ℝ) * S_A) * (γ * (Y : ℝ))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hCSParseval (by dsimp [γ]; positivity)))
              (inv_nonneg.mpr hMPos.le)
      _ = (ρ / 2) * ((L₁ : ℝ) * (Y : ℝ)) := by
            dsimp [γ]; field_simp [hMPos.ne', (show S_A ≠ 0 by linarith)]
  have hGoodUp :
      (M : ℝ)⁻¹ * ∑ ξ ∈ GoodF, ‖Peluse.dftS M J_m g ξ‖ * ‖aHat ξ‖ * ‖yExp ξ‖ ≤
        (∑ ξ ∈ GoodF, ‖Peluse.dftS M J_m g ξ‖) * (Y : ℝ) := by
    have haHatLe : ∀ ξ : ℕ, ‖aHat ξ‖ ≤ (M : ℝ) := by
      intro ξ
      calc
        ‖aHat ξ‖ ≤ ∑ x ∈ I_m, ‖a x * Common.eC (((ξ : ℝ) * (x : ℝ)) / (M : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ I_m, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
              rw [norm_mul, eC_eq_peluse, Peluse.norm_eC, mul_one]; exact ha1 x
        _ = (L₁ : ℝ) := by
              have hCard : I_m.card = L₁ := by dsimp [I_m]; rw [Int.card_Icc]; omega
              simp [hCard]
        _ ≤ (M : ℝ) := hL₁LeM
    have hyExpLe : ∀ ξ : ℕ, ‖yExp ξ‖ ≤ (Y : ℝ) := by
      intro ξ
      calc
        ‖yExp ξ‖ ≤ ∑ _y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), (1 : ℝ) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => by rw [eC_eq_peluse, Peluse.norm_eC])
        _ = (Y : ℝ) := by
              have hCard : (Finset.Icc (1 : ℤ) (Y : ℤ)).card = Y := by rw [Int.card_Icc]; omega
              simp [hCard]
    calc
      (M : ℝ)⁻¹ * ∑ ξ ∈ GoodF, ‖Peluse.dftS M J_m g ξ‖ * ‖aHat ξ‖ * ‖yExp ξ‖
          ≤ (M : ℝ)⁻¹ * ∑ ξ ∈ GoodF, ‖Peluse.dftS M J_m g ξ‖ * (M : ℝ) * (Y : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (inv_nonneg.mpr hMPos.le)
            have h1 := mul_le_mul_of_nonneg_left (haHatLe ξ) (norm_nonneg (Peluse.dftS M J_m g ξ))
            exact mul_le_mul h1 (hyExpLe ξ) (norm_nonneg _) (by positivity)
      _ = (∑ ξ ∈ GoodF, ‖Peluse.dftS M J_m g ξ‖) * (Y : ℝ) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            field_simp [hMPos.ne']
  rw [hSplit, mul_add] at hNormAll
  have hCombined : ((ρ / 2) * (L₁ : ℝ)) * (Y : ℝ) ≤ (∑ ξ ∈ GoodF, ‖Peluse.dftS M J_m g ξ‖) * (Y : ℝ) := by
    linarith
  exact le_of_mul_le_mul_right hCombined hYPos

/-- Step B2 + B3 on a single good length-`L₁` block `m`: extracts a near-rational character `(q, α)`
and shifted `L₁`-block index `m + k` (`k < 2 * A_P + 1`) correlating with `G t = g (t - A_P * L₁)`. -/
private lemma terminal_block_extract_char {r : ℕ} (P : Fin (r + 2) → Polynomial ℤ)
    (hP0 : P 0 = 0)
    (hDegMono : ∀ i j : Fin (r + 2), i < j → (P i).natDegree < (P j).natDegree)
    {C_w B_w : ℝ} (hCw1 : 1 ≤ C_w) (hBw1 : 1 ≤ B_w)
    (hWeyl : ∀ (Y : ℕ), 1 ≤ Y →
      ∀ (β : ℝ) (θ : Fin (r + 2) → ℝ) (α γ : ℝ),
        (β = 0 ∨ 2 ≤ (P (Fin.succ (0 : Fin (r + 1)))).natDegree) →
        0 < γ → γ ≤ 1 →
        γ * (Y : ℝ) ≤
          ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
            Common.eC ((phasePoly P 1 β θ).eval (y : ℝ) +
              α * (((P (Fin.succ (0 : Fin (r + 1)))).eval y : ℤ) : ℝ))‖ →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C_w * γ ^ (-B_w) ∧
          Peluse.distInt ((q : ℝ) * α) ≤
            C_w * γ ^ (-B_w) / (Y : ℝ) ^ (P (Fin.succ (0 : Fin (r + 1)))).natDegree)
    {Y m : ℕ} (hY : 1 ≤ Y) {β : ℝ} (hβOr : β = 0 ∨ 2 ≤ (P (Fin.succ (0 : Fin (r + 1)))).natDegree)
    (θ : Fin (r + 2) → ℝ) {a g : ℤ → ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha1 : ∀ n, ‖a n‖ ≤ 1) (hg1 : ∀ n, ‖g n‖ ≤ 1)
    (hCorr : ρ * (((Y ^ (P (Fin.succ (0 : Fin (r + 1)))).natDegree : ℕ) : ℝ) * (Y : ℝ)) ≤
      ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        Common.eC ((phasePoly P 1 β θ).eval (y : ℝ)) *
          ∑ x ∈ Finset.Icc ((m : ℤ) * ((Y ^ (P (Fin.succ (0 : Fin (r + 1)))).natDegree : ℕ) : ℤ) + 1)
              ((m : ℤ) * ((Y ^ (P (Fin.succ (0 : Fin (r + 1)))).natDegree : ℕ) : ℤ) +
                ((Y ^ (P (Fin.succ (0 : Fin (r + 1)))).natDegree : ℕ) : ℤ)),
            a x * g (x + (P (Fin.succ (0 : Fin (r + 1)))).eval y)‖) :
    let P1 := P (Fin.succ (0 : Fin (r + 1)))
    let L₁ : ℕ := Y ^ P1.natDegree
    let A_P : ℕ := PeluseExt.polyL1Norm P1
    let S_A : ℝ := 2 * (A_P : ℝ) + 1
    let E_bnd : ℝ := C_w * (ρ / (2 * S_A)) ^ (-B_w)
    let Q_max : ℕ := ⌈E_bnd⌉₊
    let G : ℤ → ℂ := fun t => g (t - (A_P : ℤ) * (L₁ : ℤ))
    ∃ (k q : ℕ) (α : ℝ),
      k ∈ Finset.range (2 * A_P + 1) ∧
      1 ≤ q ∧ q ≤ Q_max ∧
      Peluse.distInt ((q : ℝ) * α) ≤ E_bnd / (L₁ : ℝ) ∧
      ρ / (64 * S_A * (S_A + 3) * E_bnd ^ 2) * (L₁ : ℝ) ≤
        ‖∑ t ∈ Finset.Icc (((m + k : ℕ) : ℤ) * (L₁ : ℤ) + 1)
            ((((m + k : ℕ) : ℤ) + 1) * (L₁ : ℤ)), G t * Common.eC (α * (t : ℝ))‖ := by
  intro P1 L₁ A_P S_A E_bnd Q_max G
  have hDeg1 : 1 ≤ P1.natDegree := deg_succ_zero_pos hP0 hDegMono
  have hAP1 : 1 ≤ A_P := PeluseExt.polyL1Norm_pos_of_natDegree_pos hDeg1
  have hL₁1 : 1 ≤ L₁ := Nat.one_le_pow _ _ (by omega)
  have hL₁Pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (show 0 < L₁ by omega)
  have hSA3 : (3 : ℝ) ≤ S_A := by
    have : (1 : ℝ) ≤ (A_P : ℝ) := by exact_mod_cast hAP1
    dsimp [S_A]; linarith
  let γ : ℝ := ρ / (2 * S_A)
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : γ ≤ 1 := by dsimp [γ]; rw [div_le_one (by linarith)]; linarith
  have hEbnd1 : 1 ≤ E_bnd := by
    have hPow1 : 1 ≤ γ ^ (-B_w) := by
      rw [Real.rpow_neg hγ0.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hγ0 B_w)).mpr (Real.rpow_le_one hγ0.le hγ1 (by linarith))
    change 1 ≤ C_w * γ ^ (-B_w)
    exact one_le_mul_of_one_le_of_one_le hCw1 hPow1
  have hQ1 : 1 ≤ Q_max := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hQLe : (Q_max : ℝ) ≤ 2 * E_bnd := by
    have hLt := Nat.ceil_lt_add_one (show 0 ≤ E_bnd by linarith)
    dsimp [Q_max]; linarith
  let x₀ : ℤ := (m : ℤ) * (L₁ : ℤ)
  let J_m : Finset ℤ := Finset.Icc (x₀ + 1 - (A_P : ℤ) * (L₁ : ℤ)) (x₀ + (L₁ : ℤ) + (A_P : ℤ) * (L₁ : ℤ))
  let M : ℕ := (2 * A_P + 2) * L₁
  have hM1 : 1 ≤ M := Nat.mul_pos (by omega) hL₁1
  let yExp : ℕ → ℂ := fun ξ =>
    ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
      Common.eC ((phasePoly P 1 β θ).eval (y : ℝ) + ((ξ : ℝ) / (M : ℝ)) * ((P1.eval y : ℤ) : ℝ))
  let GoodF := (Finset.range M).filter (fun ξ => γ * (Y : ℝ) ≤ ‖yExp ξ‖)
  have hEvalBd : ∀ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), |P1.eval y| ≤ (A_P : ℤ) * (L₁ : ℤ) :=
    fun y hy => by
      have h1 := abs_eval_le_polyL1Norm_mul_pow (p := P1) hY hy
      simpa [A_P, L₁] using h1
  have hGoodSum : (ρ / 2) * (L₁ : ℝ) ≤ ∑ ξ ∈ GoodF, ‖Peluse.dftS M J_m g ξ‖ :=
    terminal_dft_good_sum (M := M) (L₁ := L₁) (A_P := A_P) (x₀ := x₀) hY hL₁1 hAP1 rfl hρ0
      hEvalBd (fun y => (phasePoly P 1 β θ).eval (y : ℝ)) ha1 hg1 hCorr
  -- Cardinality bound on `GoodF` via `hWeyl` + `PeluseExt.card_weylFreqSet_le`
  have hMNeZero : NeZero M := ⟨by omega⟩
  let δ_max : ℝ := E_bnd / (L₁ : ℝ)
  have hGoodCardLe : (GoodF.card : ℝ) ≤ 32 * (S_A + 3) * E_bnd ^ 2 := by
    let castZ : ℕ → ZMod M := fun ξ => (ξ : ZMod M)
    have hInj : Set.InjOn castZ (GoodF : Set ℕ) := by
      intro a ha b hb hab
      have haLt : a < M := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hbLt : b < M := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hv := congrArg ZMod.val hab
      dsimp [castZ] at hv
      rwa [ZMod.val_natCast_of_lt haLt, ZMod.val_natCast_of_lt hbLt] at hv
    have hImgSub : GoodF.image castZ ⊆ PeluseExt.weylFreqSet M 1 0 Q_max δ_max := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨ξ, hξ, rfl⟩
      have hξLt : ξ < M := Finset.mem_range.mp (Finset.mem_filter.mp hξ).1
      have hξBd : γ * (Y : ℝ) ≤ ‖yExp ξ‖ := (Finset.mem_filter.mp hξ).2
      obtain ⟨q, hq1, hqLeE, hDist⟩ := hWeyl Y hY β θ ((ξ : ℝ) / (M : ℝ)) γ hβOr hγ0 hγ1 hξBd
      have hqQ : q ≤ Q_max := Nat.cast_le (α := ℝ).mp (hqLeE.trans (Nat.le_ceil E_bnd))
      unfold PeluseExt.weylFreqSet
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqQ⟩, ?_⟩
      dsimp [castZ]
      rw [ZMod.val_natCast_of_lt hξLt]
      simpa [δ_max, E_bnd, γ, L₁, P1] using hDist
    have hCard1 : (GoodF.card : ℝ) ≤ ((PeluseExt.weylFreqSet M 1 0 Q_max δ_max).card : ℝ) := by
      have hNat : GoodF.card ≤ (PeluseExt.weylFreqSet M 1 0 Q_max δ_max).card := by
        rw [← Finset.card_image_of_injOn hInj]
        exact Finset.card_le_card hImgSub
      exact_mod_cast hNat
    have hCard2 := PeluseExt.card_weylFreqSet_le M (c := 1) (by norm_num) 0 hQ1 (by positivity : 0 ≤ δ_max)
    have hMδ : (M : ℝ) * δ_max = (S_A + 1) * E_bnd := by
      dsimp [M, δ_max, S_A]; push_cast; field_simp [hL₁Pos.ne']; ring
    calc
      (GoodF.card : ℝ)
          ≤ 16 * (Q_max : ℝ) * ((M : ℝ) * δ_max + (Q_max : ℝ) * ((1 : ℤ).natAbs : ℝ)) :=
            hCard1.trans hCard2
      _ ≤ 16 * (2 * E_bnd) * ((S_A + 1) * E_bnd + 2 * E_bnd) := by
            rw [hMδ]
            simp only [Int.natAbs_one, Nat.cast_one, mul_one]
            refine mul_le_mul (mul_le_mul_of_nonneg_left hQLe (by norm_num))
              (by linarith) (by positivity) (by positivity)
      _ = 32 * (S_A + 3) * E_bnd ^ 2 := by ring
  -- Pigeonhole `ξ ∈ GoodF`, apply `hWeyl`, and subdivide shifted `J_m` into `2 * A_P + 1` blocks
  have hGoodNe : GoodF.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    rw [hEmp, Finset.sum_empty] at hGoodSum
    have : 0 < (ρ / 2) * (L₁ : ℝ) := by positivity
    linarith
  have hExistXi : ∃ ξ ∈ GoodF,
      ρ / (64 * (S_A + 3) * E_bnd ^ 2) * (L₁ : ℝ) ≤ ‖Peluse.dftS M J_m g ξ‖ := by
    by_contra hAll
    have hLt : ∀ ξ ∈ GoodF, ‖Peluse.dftS M J_m g ξ‖ < ρ / (64 * (S_A + 3) * E_bnd ^ 2) * (L₁ : ℝ) :=
      fun ξ hξ => lt_of_not_ge fun hGe => hAll ⟨ξ, hξ, hGe⟩
    have hSumLt := Finset.sum_lt_sum_of_nonempty hGoodNe hLt
    simp only [Finset.sum_const, nsmul_eq_mul] at hSumLt
    have hUp : (GoodF.card : ℝ) * (ρ / (64 * (S_A + 3) * E_bnd ^ 2) * (L₁ : ℝ)) ≤
        (ρ / 2) * (L₁ : ℝ) := by
      calc
        (GoodF.card : ℝ) * (ρ / (64 * (S_A + 3) * E_bnd ^ 2) * (L₁ : ℝ))
            ≤ (32 * (S_A + 3) * E_bnd ^ 2) * (ρ / (64 * (S_A + 3) * E_bnd ^ 2) * (L₁ : ℝ)) :=
              mul_le_mul_of_nonneg_right hGoodCardLe (by positivity)
        _ = (ρ / 2) * (L₁ : ℝ) := by
              have hS3 : S_A + 3 ≠ 0 := by linarith
              have hE0 : E_bnd ≠ 0 := by linarith
              field_simp [hS3, hE0]; ring
    linarith
  rcases hExistXi with ⟨ξ, hξMem, hξDft⟩
  have hξBd : γ * (Y : ℝ) ≤ ‖yExp ξ‖ := (Finset.mem_filter.mp hξMem).2
  obtain ⟨q, hq1, hqLeE, hDistPos⟩ := hWeyl Y hY β θ ((ξ : ℝ) / (M : ℝ)) γ hβOr hγ0 hγ1 hξBd
  have hqQ : q ≤ Q_max := Nat.cast_le (α := ℝ).mp (hqLeE.trans (Nat.le_ceil E_bnd))
  let α : ℝ := -((ξ : ℝ) / (M : ℝ))
  have hDistα : Peluse.distInt ((q : ℝ) * α) ≤ E_bnd / (L₁ : ℝ) := by
    dsimp [α]; rw [mul_neg, Peluse.distInt_neg]
    simpa [E_bnd, γ, L₁, P1] using hDistPos
  have hShiftNorm :
      ‖Peluse.dftS M J_m g ξ‖ =
        ‖∑ t ∈ Finset.Icc (x₀ + 1) (x₀ + (((2 * A_P + 1) * L₁ : ℕ) : ℤ)),
          G t * Common.eC (α * (t : ℝ))‖ := by
    let sh : ℤ := (A_P : ℤ) * (L₁ : ℤ)
    have hEqHi : x₀ + (((2 * A_P + 1) * L₁ : ℕ) : ℤ) = x₀ + (L₁ : ℤ) + 2 * sh := by
      dsimp [sh]; ring
    have hEq :
        Peluse.dftS M J_m g ξ =
          Common.eC (-(α * (sh : ℝ))) *
            ∑ t ∈ Finset.Icc (x₀ + 1) (x₀ + (((2 * A_P + 1) * L₁ : ℕ) : ℤ)),
              G t * Common.eC (α * (t : ℝ)) := by
      unfold Peluse.dftS
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n + sh) ?_ ?_ ?_ ?_
      · intro n hn
        rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
        rw [hEqHi]
        exact Finset.mem_Icc.mpr ⟨by dsimp [sh] at h1 ⊢; omega, by dsimp [sh] at h2 ⊢; omega⟩
      · intro a _ b _ h; omega
      · intro t ht
        rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩
        rw [hEqHi] at h2
        exact ⟨t - sh, Finset.mem_Icc.mpr ⟨by dsimp [sh]; omega, by dsimp [sh]; omega⟩, sub_add_cancel t sh⟩
      · intro n _
        dsimp [G, sh]
        rw [add_sub_cancel_right]
        have hRearr :
            Common.eC (-(α * (((A_P : ℤ) * (L₁ : ℤ) : ℤ) : ℝ))) *
              (g n * Common.eC (α * ((n + (A_P : ℤ) * (L₁ : ℤ) : ℤ) : ℝ))) =
            g n * (Peluse.eC (-(α * (((A_P : ℤ) * (L₁ : ℤ) : ℤ) : ℝ))) *
              Peluse.eC (α * ((n + (A_P : ℤ) * (L₁ : ℤ) : ℤ) : ℝ))) := by
          rw [eC_eq_peluse, eC_eq_peluse]; ring
        rw [hRearr, ← Peluse.eC_add]
        congr 2; dsimp [α]; push_cast; ring
    rw [hEq, norm_mul, eC_eq_peluse, Peluse.norm_eC, one_mul]
  have hSubdiv :
      ‖Peluse.dftS M J_m g ξ‖ ≤
        ∑ k ∈ Finset.range (2 * A_P + 1),
          ‖∑ t ∈ Finset.Icc (((m + k : ℕ) : ℤ) * (L₁ : ℤ) + 1) ((((m + k : ℕ) : ℤ) + 1) * (L₁ : ℤ)),
            G t * Common.eC (α * (t : ℝ))‖ := by
    rw [hShiftNorm, sum_Icc_block_subdivide x₀ (2 * A_P + 1) L₁ (fun t => G t * Common.eC (α * (t : ℝ)))]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hLo : x₀ + (k : ℤ) * (L₁ : ℤ) + 1 = ((m + k : ℕ) : ℤ) * (L₁ : ℤ) + 1 := by
      dsimp [x₀]; ring
    have hHi : x₀ + (k : ℤ) * (L₁ : ℤ) + (L₁ : ℤ) = (((m + k : ℕ) : ℤ) + 1) * (L₁ : ℤ) := by
      dsimp [x₀]; ring
    rw [hLo, hHi]
  have hExistK : ∃ k ∈ Finset.range (2 * A_P + 1),
      ρ / (64 * S_A * (S_A + 3) * E_bnd ^ 2) * (L₁ : ℝ) ≤
        ‖∑ t ∈ Finset.Icc (((m + k : ℕ) : ℤ) * (L₁ : ℤ) + 1) ((((m + k : ℕ) : ℤ) + 1) * (L₁ : ℤ)),
          G t * Common.eC (α * (t : ℝ))‖ := by
    by_contra hAll
    have hLt : ∀ k ∈ Finset.range (2 * A_P + 1),
        ‖∑ t ∈ Finset.Icc (((m + k : ℕ) : ℤ) * (L₁ : ℤ) + 1) ((((m + k : ℕ) : ℤ) + 1) * (L₁ : ℤ)),
          G t * Common.eC (α * (t : ℝ))‖ <
          ρ / (64 * S_A * (S_A + 3) * E_bnd ^ 2) * (L₁ : ℝ) :=
      fun k hk => lt_of_not_ge fun hGe => hAll ⟨k, hk, hGe⟩
    have hNeK : (Finset.range (2 * A_P + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hSumLt := Finset.sum_lt_sum_of_nonempty hNeK hLt
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hSumLt
    have hCardSA : ((2 * A_P + 1 : ℕ) : ℝ) = S_A := by dsimp [S_A]; push_cast; ring
    rw [hCardSA] at hSumLt
    have hCancel : S_A * (ρ / (64 * S_A * (S_A + 3) * E_bnd ^ 2) * (L₁ : ℝ)) =
        ρ / (64 * (S_A + 3) * E_bnd ^ 2) * (L₁ : ℝ) := by
      field_simp [(show S_A ≠ 0 by linarith)]
    rw [hCancel] at hSumLt
    linarith
  rcases hExistK with ⟨k, hk, hBlockCorr⟩
  exact ⟨k, q, α, hk, hq1, hqQ, hDistα, hBlockCorr⟩

/-! ### 3. Step B4: Global `q`-Step-Lipschitz Readout Theorem -/

/-- Pigeonhole over a finite range of shifts `k ∈ range R_sh`: isolates a single shift `k₀`
whose fiber inside `Good₁` has size at least `L / R_sh`. -/
private lemma pigeonhole_shift_fiber {Good₁ : Finset ℕ} {R_sh : ℕ} (hR : 1 ≤ R_sh)
    (kOf : ∀ m ∈ Good₁, ℕ) (hk : ∀ m (hm : m ∈ Good₁), kOf m hm ∈ Finset.range R_sh)
    {L : ℝ} (hCard : L ≤ (Good₁.card : ℝ)) :
    ∃ k₀ ∈ Finset.range R_sh,
      L / (R_sh : ℝ) ≤ ((Good₁.filter (fun m => ∃ hm : m ∈ Good₁, kOf m hm = k₀)).card : ℝ) := by
  let fibK (k : ℕ) : Finset ℕ := Good₁.filter (fun m => ∃ hm : m ∈ Good₁, kOf m hm = k)
  have hFibSum : ∑ k ∈ Finset.range R_sh, ((fibK k).card : ℝ) = (Good₁.card : ℝ) := by
    let mapK : ℕ → ℕ := fun m => if hm : m ∈ Good₁ then kOf m hm else 0
    have hMapIn : ∀ m ∈ Good₁, mapK m ∈ Finset.range R_sh := fun m hm => by
      dsimp [mapK]; simp only [eq_true hm, ↓reduceDIte]; exact hk m hm
    have hF := Finset.sum_card_fiberwise_eq_card_filter (s := Good₁) (t := Finset.range R_sh) (g := mapK)
    rw [Finset.filter_true_of_mem hMapIn] at hF
    have hMatch : ∀ k ∈ Finset.range R_sh,
        (Good₁.filter (fun m => mapK m = k)).card = (fibK k).card := by
      intro k _; congr 1; ext m; simp only [fibK, mapK, Finset.mem_filter]
      constructor
      · rintro ⟨hm, hEq⟩; simp only [eq_true hm, ↓reduceDIte] at hEq; exact ⟨hm, hm, hEq⟩
      · rintro ⟨hm, _, hEq⟩; refine ⟨hm, ?_⟩; simp only [eq_true hm, ↓reduceDIte]; exact hEq
    have hNat : ∑ k ∈ Finset.range R_sh, (fibK k).card = Good₁.card := by
      rw [← hF]; exact Finset.sum_congr rfl fun k hk' => (hMatch k hk').symm
    exact_mod_cast hNat
  have hRPos : (0 : ℝ) < (R_sh : ℝ) := by exact_mod_cast (show 0 < R_sh by omega)
  by_contra hAll
  have hLt : ∀ k ∈ Finset.range R_sh, ((fibK k).card : ℝ) < L / (R_sh : ℝ) :=
    fun k hk' => lt_of_not_ge fun hGe => hAll ⟨k, hk', hGe⟩
  have hNe : (Finset.range R_sh).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hSumLt := Finset.sum_lt_sum_of_nonempty hNe hLt
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hSumLt
  have hCancel : (R_sh : ℝ) * (L / (R_sh : ℝ)) = L := mul_div_cancel₀ L hRPos.ne'
  rw [hFibSum, hCancel] at hSumLt
  linarith

/-- Step 4 & 5 assembly: given shifted block characters on `Good₁ ⊆ range M₁`, pigeonholes a
single shift `k₀`, invokes `PeluseExt.exists_global_stepLipschitz_of_block_chars`, and unshifts
back to `[1 - A_P * L₁, Z + A_P * L₁]` (or exits via the small-scale branch `δ ≤ Y ^ (-c₀_out)`). -/
private lemma assemble_global_from_shift_chars
    {Y Z M₁ L₁ A_P Q_max : ℕ}
    {δ ρ E_bnd c_η B_η C_q B_q C_out B_out c_out c₀_out : ℝ}
    {f1 : ℤ → ℂ} {Good₁ : Finset ℕ}
    (hY1 : 1 ≤ Y) (hM₁1 : 1 ≤ M₁) (hL₁1 : 1 ≤ L₁) (hAP1 : 1 ≤ A_P) (hQ1 : 1 ≤ Q_max)
    (hYLeL₁ : Y ≤ L₁) (hZLeM1 : Z ≤ M₁ * L₁)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hρ0 : 0 < ρ)
    (hEbnd1 : 1 ≤ E_bnd) (hcη0 : 0 < c_η) (hcη1 : c_η ≤ 1) (hBη1 : 1 ≤ B_η)
    (hCq2 : 2 ≤ C_q) (hBq1 : 1 ≤ B_q) (hCout1 : 1 ≤ C_out) (_hBout1 : 1 ≤ B_out)
    (hc₀Le : c₀_out ≤ 1 / (2 * B_out))
    (hCoutSqrt : C_out ≤ (Y : ℝ) ^ ((1 : ℝ) / 2))
    (hCqLeOut : C_q ≤ C_out)
    (hBoutEq : B_out = 3 * B_η + B_q)
    (hCoutEq : C_out = 512 * C_q ^ 2 / c_η ^ 2)
    (hcoutEq : c_out = c_η ^ 3 / (256 * C_q))
    (hBqLeBη : B_q ≤ B_η)
    (hQLe : (Q_max : ℝ) ≤ C_q * δ ^ (-B_q))
    (hEbndLe : E_bnd ≤ C_q * δ ^ (-B_q))
    (hηLeShift : c_η * δ ^ B_η ≤ ρ / (2 * (A_P : ℝ) + 1) ^ 2)
    (hηLeBlock : c_η * δ ^ B_η ≤ ρ / (64 * (2 * (A_P : ℝ) + 1) * (2 * (A_P : ℝ) + 4) * E_bnd ^ 2))
    (hf1 : ∀ n : ℤ, ‖f1 n‖ ≤ 1)
    (hGoodSub : Good₁ ⊆ Finset.range M₁)
    (hGoodCard : ρ * (M₁ : ℝ) ≤ (Good₁.card : ℝ))
    (hEachGood : ∀ m ∈ Good₁,
      let J_Z := Finset.Icc (1 - (A_P : ℤ) * (L₁ : ℤ)) ((Z : ℤ) + (A_P : ℤ) * (L₁ : ℤ))
      let G : ℤ → ℂ := fun t => if t - (A_P : ℤ) * (L₁ : ℤ) ∈ J_Z then f1 (t - (A_P : ℤ) * (L₁ : ℤ)) else 0
      ∃ (k q : ℕ) (α : ℝ),
        k ∈ Finset.range (2 * A_P + 1) ∧
        1 ≤ q ∧ q ≤ Q_max ∧
        Peluse.distInt ((q : ℝ) * α) ≤ E_bnd / (L₁ : ℝ) ∧
        ρ / (64 * (2 * (A_P : ℝ) + 1) * (2 * (A_P : ℝ) + 4) * E_bnd ^ 2) * (L₁ : ℝ) ≤
          ‖∑ t ∈ Finset.Icc (((m + k : ℕ) : ℤ) * (L₁ : ℤ) + 1)
              ((((m + k : ℕ) : ℤ) + 1) * (L₁ : ℤ)), G t * Common.eC (α * (t : ℝ))‖) :
    δ ≤ (Y : ℝ) ^ (-c₀_out) ∨
      ∃ (q : ℕ) (ψ : ℤ → ℂ),
        1 ≤ q ∧ (q : ℝ) ≤ C_out * δ ^ (-B_out) ∧
        (∀ n : ℤ, ‖ψ n‖ ≤ 1) ∧
        PeluseExt.IsStepLipschitz q (C_out * δ ^ (-B_out) / (L₁ : ℝ)) ψ ∧
        c_out * δ ^ B_out * (Z : ℝ) ≤
          ‖∑ n ∈ Finset.Icc (1 - (A_P : ℤ) * (L₁ : ℤ)) ((Z : ℤ) + (A_P : ℤ) * (L₁ : ℤ)),
            f1 n * ψ n‖ := by
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hL₁Pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (show 0 < L₁ by omega)
  let S_A : ℝ := 2 * (A_P : ℝ) + 1
  have hSA3 : (3 : ℝ) ≤ S_A := by
    have : (1 : ℝ) ≤ (A_P : ℝ) := by exact_mod_cast hAP1
    dsimp [S_A]; linarith
  let J_Z : Finset ℤ := Finset.Icc (1 - (A_P : ℤ) * (L₁ : ℤ)) ((Z : ℤ) + (A_P : ℤ) * (L₁ : ℤ))
  let f1_tr : ℤ → ℂ := fun n => if n ∈ J_Z then f1 n else 0
  let G : ℤ → ℂ := fun t => f1_tr (t - (A_P : ℤ) * (L₁ : ℤ))
  choose kOf qOf αOf hkOf hq1Of hqQOf hDistOf hCorrOf using fun (m : ℕ) (hm : m ∈ Good₁) => hEachGood m hm
  obtain ⟨k₀, hk₀Mem, hFibK0Card⟩ :=
    pigeonhole_shift_fiber (R_sh := 2 * A_P + 1) (by omega) kOf hkOf hGoodCard
  have hk₀Lt : k₀ < 2 * A_P + 1 := Finset.mem_range.mp hk₀Mem
  let fibK0 : Finset ℕ := Good₁.filter (fun m => ∃ hm : m ∈ Good₁, kOf m hm = k₀)
  let K' : ℕ := M₁ + 2 * A_P
  let Z' : ℕ := K' * L₁
  have hK'1 : 1 ≤ K' := by dsimp [K']; omega
  let GoodM' : Finset ℕ := fibK0.image (fun m => m + k₀)
  have hGoodM'Sub : GoodM' ⊆ Finset.range K' := by
    intro m' hm'
    rcases Finset.mem_image.mp hm' with ⟨m, hm, rfl⟩
    have hmLt : m < M₁ := Finset.mem_range.mp (hGoodSub (Finset.mem_filter.mp hm).1)
    exact Finset.mem_range.mpr (by dsimp [K']; omega)
  have hGoodM'CardEq : GoodM'.card = fibK0.card :=
    Finset.card_image_of_injective _ (fun a b h => by omega)
  let η_fin : ℝ := c_η * δ ^ B_η
  have hηfin0 : 0 < η_fin := mul_pos hcη0 (Real.rpow_pos_of_pos hδ0 _)
  have hηfin1 : η_fin ≤ 1 := by
    have h1 : δ ^ B_η ≤ 1 := Real.rpow_le_one hδ0.le hδ1 (by linarith)
    dsimp [η_fin]; nlinarith
  have hGoodM'Card : η_fin * (K' : ℝ) ≤ (GoodM'.card : ℝ) := by
    have hK'Le : (K' : ℝ) ≤ S_A * (M₁ : ℝ) := by
      have hNat : K' ≤ (2 * A_P + 1) * M₁ := by dsimp [K']; nlinarith
      have hCast : (K' : ℝ) ≤ ((2 * A_P + 1 : ℕ) : ℝ) * (M₁ : ℝ) := by exact_mod_cast hNat
      have hSAEq : ((2 * A_P + 1 : ℕ) : ℝ) = S_A := by dsimp [S_A]; push_cast; ring
      rwa [hSAEq] at hCast
    have hSAEq : ((2 * A_P + 1 : ℕ) : ℝ) = S_A := by dsimp [S_A]; push_cast; ring
    have hFib' : (ρ / S_A) * (M₁ : ℝ) ≤ (fibK0.card : ℝ) := by
      rw [hSAEq] at hFibK0Card
      refine le_trans ?_ hFibK0Card
      ring_nf; rfl
    rw [hGoodM'CardEq]
    calc
      η_fin * (K' : ℝ) ≤ (ρ / S_A ^ 2) * (S_A * (M₁ : ℝ)) :=
          mul_le_mul hηLeShift hK'Le (Nat.cast_nonneg _) (by positivity)
      _ = (ρ / S_A) * (M₁ : ℝ) := by field_simp [(show S_A ≠ 0 by linarith)]
      _ ≤ (fibK0.card : ℝ) := hFib'
  have hSmallScaleCheck :
      32 * Real.pi * (Q_max : ℝ) * E_bnd / η_fin ^ 2 ≤ (C_out / 4) * δ ^ (-B_out) := by
    have hPi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
    have hNum : 32 * Real.pi * (Q_max : ℝ) * E_bnd ≤ 128 * C_q ^ 2 * δ ^ (-(2 * B_q)) := by
      have h1 : 32 * Real.pi * ((Q_max : ℝ) * E_bnd) ≤
          (32 * 4) * ((C_q * δ ^ (-B_q)) * (C_q * δ ^ (-B_q))) :=
        mul_le_mul (by linarith) (mul_le_mul hQLe hEbndLe (by linarith) (by positivity))
          (by positivity) (by positivity)
      have h2 : (C_q * δ ^ (-B_q)) * (C_q * δ ^ (-B_q)) = C_q ^ 2 * δ ^ (-(2 * B_q)) := by
        have : δ ^ (-B_q) * δ ^ (-B_q) = δ ^ (-(2 * B_q)) := by
          rw [← Real.rpow_add hδ0]; congr 1; ring
        calc
          (C_q * δ ^ (-B_q)) * (C_q * δ ^ (-B_q)) = C_q ^ 2 * (δ ^ (-B_q) * δ ^ (-B_q)) := by ring
          _ = C_q ^ 2 * δ ^ (-(2 * B_q)) := by rw [this]
      linarith
    have hDen : η_fin ^ 2 = c_η ^ 2 * δ ^ (2 * B_η) := by
      dsimp [η_fin]; rw [mul_pow, ← Real.rpow_natCast (δ ^ B_η) 2, ← Real.rpow_mul hδ0.le]
      congr 2; push_cast; ring
    have hExpLe : 2 * B_q + 2 * B_η ≤ B_out := by linarith
    have hPowMono : δ ^ (-(2 * B_q + 2 * B_η)) ≤ δ ^ (-B_out) :=
      Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (neg_le_neg hExpLe)
    calc
      32 * Real.pi * (Q_max : ℝ) * E_bnd / η_fin ^ 2
          ≤ (128 * C_q ^ 2 * δ ^ (-(2 * B_q))) / (c_η ^ 2 * δ ^ (2 * B_η)) := by
            rw [hDen]; exact div_le_div_of_nonneg_right hNum (by positivity)
      _ = (128 * C_q ^ 2 / c_η ^ 2) * δ ^ (-(2 * B_q + 2 * B_η)) := by
            rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hδ0.le]
            have hA : δ ^ (-(2 * B_q)) * δ ^ (-(2 * B_η)) = δ ^ (-(2 * B_q + 2 * B_η)) := by
              rw [← Real.rpow_add hδ0]; congr 1; ring
            calc
              128 * C_q ^ 2 * δ ^ (-(2 * B_q)) * ((c_η ^ 2)⁻¹ * δ ^ (-(2 * B_η)))
                  = (128 * C_q ^ 2 / c_η ^ 2) * (δ ^ (-(2 * B_q)) * δ ^ (-(2 * B_η))) := by
                    rw [div_eq_mul_inv]; ring
              _ = (128 * C_q ^ 2 / c_η ^ 2) * δ ^ (-(2 * B_q + 2 * B_η)) := by rw [hA]
      _ ≤ (C_out / 4) * δ ^ (-B_out) := by
            have hCEq : C_out / 4 = 128 * C_q ^ 2 / c_η ^ 2 := by rw [hCoutEq]; ring
            rw [hCEq]
            exact mul_le_mul_of_nonneg_left hPowMono (by positivity)
  by_cases hSmallScale : 32 * Real.pi * (Q_max : ℝ) * E_bnd ≤ η_fin ^ 2 * (L₁ : ℝ)
  · right
    have hG1 : ∀ n : ℤ, ‖G n‖ ≤ 1 := fun n => by
      dsimp [G, f1_tr]; split_ifs
      · exact hf1 _
      · rw [norm_zero]; exact zero_le_one
    have hZ'GeNat : Z + 2 * A_P * L₁ ≤ Z' := by
      dsimp [Z', K']; rw [Nat.add_mul]
      exact Nat.add_le_add_right hZLeM1 (2 * A_P * L₁)
    have hGSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z' : ℤ) → G n = 0 := by
      intro n hn
      dsimp [G, f1_tr]
      have hNotJZ : n - (A_P : ℤ) * (L₁ : ℤ) ∉ J_Z := by
        intro hMem
        rcases Finset.mem_Icc.mp hMem with ⟨h1, h2⟩
        have hZ'Ge : (Z : ℤ) + 2 * ((A_P : ℤ) * (L₁ : ℤ)) ≤ (Z' : ℤ) := by
          have hCast : ((Z + 2 * A_P * L₁ : ℕ) : ℤ) ≤ (Z' : ℤ) := by exact_mod_cast hZ'GeNat
          push_cast at hCast; linarith
        exact hn (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simp only [eq_false hNotJZ, ↓reduceIte]
    have hBlocks : ∃ GoodM : Finset ℕ, GoodM ⊆ Finset.range K' ∧
        η_fin * (K' : ℝ) ≤ (GoodM.card : ℝ) ∧
        ∀ m' ∈ GoodM, ∃ (q : ℕ) (α : ℝ), 1 ≤ q ∧ q ≤ Q_max ∧
          Peluse.distInt ((q : ℝ) * α) ≤ E_bnd / (L₁ : ℝ) ∧
          η_fin * (L₁ : ℝ) ≤
            ‖∑ n ∈ Finset.Icc ((m' : ℤ) * (L₁ : ℤ) + 1) (((m' : ℤ) + 1) * (L₁ : ℤ)),
              G n * Common.eC (α * (n : ℝ))‖ := by
      refine ⟨GoodM', hGoodM'Sub, hGoodM'Card, fun m' hm' => ?_⟩
      rcases Finset.mem_image.mp hm' with ⟨m, hmFib, rfl⟩
      rcases Finset.mem_filter.mp hmFib with ⟨hmG, _, hkEq⟩
      refine ⟨qOf m hmG, αOf m hmG, hq1Of m hmG, hqQOf m hmG, hDistOf m hmG, ?_⟩
      have hCorr := hCorrOf m hmG
      rw [hkEq] at hCorr
      exact (mul_le_mul_of_nonneg_right hηLeBlock hL₁Pos.le).trans hCorr
    obtain ⟨q, H, ψ_sh, hq1, hqQ, _hH1, hHLo, hψsh1, hψshLip, hψshCorr⟩ :=
      PeluseExt.exists_global_stepLipschitz_of_block_chars hK'1 hL₁1 hQ1 le_rfl
        hηfin0 hηfin1 hEbnd1 hG1 hGSupp hBlocks hSmallScale
    let ψ : ℤ → ℂ := fun n => ψ_sh (n + (A_P : ℤ) * (L₁ : ℤ))
    have hqLeOut : (q : ℝ) ≤ C_out * δ ^ (-B_out) := by
      have h1 : (q : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast hqQ
      have h3 : δ ^ (-B_q) ≤ δ ^ (-B_out) :=
        Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (neg_le_neg (by linarith))
      exact h1.trans (hQLe.trans (mul_le_mul hCqLeOut h3 (Real.rpow_nonneg hδ0.le _) (by positivity)))
    have hLipOut : PeluseExt.IsStepLipschitz q (C_out * δ ^ (-B_out) / (L₁ : ℝ)) ψ := by
      intro n
      have h1 : ‖ψ (n + (q : ℤ)) - ψ n‖ ≤ 2 / (H : ℝ) := by
        dsimp [ψ]
        have hArg : n + (q : ℤ) + (A_P : ℤ) * (L₁ : ℤ) = (n + (A_P : ℤ) * (L₁ : ℤ)) + (q : ℤ) := by ring
        rw [hArg]; exact hψshLip (n + (A_P : ℤ) * (L₁ : ℤ))
      have h2 : 2 / (H : ℝ) ≤ C_out * δ ^ (-B_out) / (L₁ : ℝ) := by
        have hHLoPos : 0 < η_fin ^ 2 * (L₁ : ℝ) / (64 * Real.pi * (Q_max : ℝ) * E_bnd) := by
          have : 0 < Real.pi := Real.pi_pos; positivity
        have hStep : 2 / (H : ℝ) ≤
            2 / (η_fin ^ 2 * (L₁ : ℝ) / (64 * Real.pi * (Q_max : ℝ) * E_bnd)) :=
          div_le_div_of_nonneg_left (by norm_num) hHLoPos hHLo
        have hEq : 2 / (η_fin ^ 2 * (L₁ : ℝ) / (64 * Real.pi * (Q_max : ℝ) * E_bnd)) =
            4 * (32 * Real.pi * (Q_max : ℝ) * E_bnd / η_fin ^ 2) / (L₁ : ℝ) := by
          have hPi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
          have hQ0 : (Q_max : ℝ) ≠ 0 := by exact_mod_cast (show Q_max ≠ 0 by omega)
          field_simp [hPi0, hQ0, (show E_bnd ≠ 0 by linarith), hηfin0.ne', hL₁Pos.ne']
          ring
        refine hStep.trans (by rw [hEq]; exact div_le_div_of_nonneg_right (by linarith) hL₁Pos.le)
      exact h1.trans h2
    have hUnshiftSum :
        ∑ t ∈ Finset.Icc (1 : ℤ) (Z' : ℤ), G t * ψ_sh t = ∑ n ∈ J_Z, f1 n * ψ n := by
      let sh : ℤ := (A_P : ℤ) * (L₁ : ℤ)
      have hBij :
          ∑ t ∈ Finset.Icc (1 : ℤ) (Z' : ℤ), G t * ψ_sh t =
            ∑ n ∈ Finset.Icc (1 - sh) ((Z' : ℤ) - sh), f1_tr n * ψ n := by
        refine Finset.sum_bij (fun t _ => t - sh) ?_ ?_ ?_ ?_
        · intro t ht; rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a _ b _ h; omega
        · intro n hn; rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
          exact ⟨n + sh, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, add_sub_cancel_right n sh⟩
        · intro t _; dsimp [G, ψ, sh]; rw [sub_add_cancel]
      rw [hBij]
      have hSub : J_Z ⊆ Finset.Icc (1 - sh) ((Z' : ℤ) - sh) := by
        intro n hn
        rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
        have hZ'Ge : (Z : ℤ) + 2 * sh ≤ (Z' : ℤ) := by
          have hCast : ((Z + 2 * A_P * L₁ : ℕ) : ℤ) ≤ (Z' : ℤ) := by exact_mod_cast hZ'GeNat
          dsimp [sh]; push_cast at hCast; linarith
        exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
      rw [← Finset.sum_subset hSub fun n _ hnNot => by
        dsimp [f1_tr]; simp only [eq_false hnNot, ↓reduceIte, zero_mul]]
      refine Finset.sum_congr rfl fun n hn => by
        dsimp [f1_tr]; simp only [eq_true hn, ↓reduceIte]
    have hCorrOut : c_out * δ ^ B_out * (Z : ℝ) ≤ ‖∑ n ∈ J_Z, f1 n * ψ n‖ := by
      rw [← hUnshiftSum]
      refine le_trans ?_ hψshCorr
      have hZLeZ' : (Z : ℝ) ≤ ((K' * L₁ : ℕ) : ℝ) := by
        have hNat : Z ≤ K' * L₁ := le_trans (Nat.le_add_right Z (2 * A_P * L₁)) hZ'GeNat
        exact_mod_cast hNat
      have hCoeff : c_out * δ ^ B_out ≤ η_fin ^ 3 / (256 * (Q_max : ℝ)) := by
        have hQ0 : (0 : ℝ) < (Q_max : ℝ) := by exact_mod_cast (show 0 < Q_max by omega)
        have hNumEq : η_fin ^ 3 = c_η ^ 3 * δ ^ (3 * B_η) := by
          dsimp [η_fin]; rw [mul_pow, ← Real.rpow_natCast (δ ^ B_η) 3, ← Real.rpow_mul hδ0.le]
          congr 2; push_cast; ring
        have hDen : 256 * (Q_max : ℝ) ≤ 256 * (C_q * δ ^ (-B_q)) :=
          mul_le_mul_of_nonneg_left hQLe (by norm_num)
        have h1 : c_η ^ 3 * δ ^ (3 * B_η) / (256 * (C_q * δ ^ (-B_q))) ≤
            η_fin ^ 3 / (256 * (Q_max : ℝ)) := by
          rw [hNumEq]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
        refine le_trans ?_ h1
        have hEq : c_η ^ 3 * δ ^ (3 * B_η) / (256 * (C_q * δ ^ (-B_q))) = c_out * δ ^ B_out := by
          rw [hcoutEq, hBoutEq, div_eq_mul_inv, mul_inv, mul_inv, ← Real.rpow_neg hδ0.le, neg_neg]
          have hAdd : δ ^ (3 * B_η) * δ ^ B_q = δ ^ (3 * B_η + B_q) := (Real.rpow_add hδ0 _ _).symm
          calc
            c_η ^ 3 * δ ^ (3 * B_η) * (256⁻¹ * (C_q⁻¹ * δ ^ B_q))
                = (c_η ^ 3 / (256 * C_q)) * (δ ^ (3 * B_η) * δ ^ B_q) := by
                  rw [div_eq_mul_inv, mul_inv]; ring
            _ = (c_η ^ 3 / (256 * C_q)) * δ ^ (3 * B_η + B_q) := by rw [hAdd]
        exact hEq.symm.le
      calc
        c_out * δ ^ B_out * (Z : ℝ)
            ≤ (η_fin ^ 3 / (256 * (Q_max : ℝ))) * ((K' * L₁ : ℕ) : ℝ) :=
              mul_le_mul hCoeff hZLeZ' (Nat.cast_nonneg Z) (by positivity)
        _ = η_fin ^ 3 * ((K' * L₁ : ℕ) : ℝ) / (256 * (Q_max : ℝ)) := by ring
    exact ⟨q, ψ, hq1, hqLeOut, fun n => hψsh1 _, hLipOut, hCorrOut⟩
  · left
    have hYLeL₁R : (Y : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hYLeL₁
    have hL₁Lt : (L₁ : ℝ) < C_out * δ ^ (-B_out) := by
      have h1 : (L₁ : ℝ) < 32 * Real.pi * (Q_max : ℝ) * E_bnd / η_fin ^ 2 := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      have h2 : (C_out / 4) * δ ^ (-B_out) ≤ C_out * δ ^ (-B_out) := by
        have : 0 ≤ C_out * δ ^ (-B_out) := by positivity
        linarith
      linarith
    have hInvBd : C_out⁻¹ * δ ^ B_out ≤ (Y : ℝ) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg hYPos.le, Real.rpow_one]
      have h1 : (Y : ℝ) ≤ C_out * δ ^ (-B_out) := hYLeL₁R.trans hL₁Lt.le
      have h2 : (C_out * δ ^ (-B_out))⁻¹ ≤ (Y : ℝ)⁻¹ := inv_anti₀ hYPos h1
      refine le_trans ?_ h2
      rw [mul_inv, ← Real.rpow_neg hδ0.le, neg_neg]
    exact delta_le_Y_neg_of_threshold hY1 hδ0 (inv_pos.mpr (by linarith)) (by linarith)
      hc₀Le (by rw [inv_inv]; exact hCoutSqrt) hInvBd

/-- **Main Part B Theorem (`single_slot_readout_of_slotPeel`)**:
proves `SingleSlotReadoutHyp` from `∀ l, 1 ≤ l → SlotPeelStatement l` via downward multi-block
peeling, terminal two-slot DFT + reverse-degree Weyl elimination, and global `boxAvgAdjoint`
assembly (`PeluseExt.exists_global_stepLipschitz_of_block_chars`). -/
theorem single_slot_readout_of_slotPeel
    (hPeel : ∀ l, 1 ≤ l → SlotPeelStatement l) : SingleSlotReadoutHyp := by
  intro r P hP0 hEval0 hDegMono
  let P1 : Polynomial ℤ := P (Fin.succ (0 : Fin (r + 1)))
  let A_P : ℕ := PeluseExt.polyL1Norm P1
  have hDeg1 : 1 ≤ P1.natDegree := deg_succ_zero_pos hP0 hDegMono
  have hAP1 : 1 ≤ A_P := PeluseExt.polyL1Norm_pos_of_natDegree_pos hDeg1
  let S_A : ℝ := 2 * (A_P : ℝ) + 1
  have hSA3 : (3 : ℝ) ≤ S_A := by
    have : (1 : ℝ) ≤ (A_P : ℝ) := by exact_mod_cast hAP1
    dsimp [S_A]; linarith
  obtain ⟨c_r, B_r, c₀_r, Y₀_r, hcr0, hcr1, hBr1, hc₀r0, hY₀r1, hPeelAll⟩ :=
    peel_blocks_to_one P hP0 hEval0 hDegMono hPeel r le_rfl
  obtain ⟨C_w, B_w, hCw1, hBw1, hWeyl⟩ := weyl_elim_tail_freq P hP0 hDegMono
  let c_a : ℝ := c_r * (1 / 2 : ℝ) ^ (B_r + 1)
  have hca0 : 0 < c_a := mul_pos hcr0 (Real.rpow_pos_of_pos (by norm_num) _)
  have hca1 : c_a ≤ 1 := by
    have h1 : (1 / 2 : ℝ) ^ (B_r + 1) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    dsimp [c_a]; nlinarith
  let C_q : ℝ := 2 * C_w * (2 * S_A / c_a) ^ B_w
  let B_q : ℝ := B_r * B_w
  have hCq2 : 2 ≤ C_q := by
    have hBase : (1 : ℝ) ≤ 2 * S_A / c_a := by rw [one_le_div hca0]; linarith
    have hPow : (1 : ℝ) ≤ (2 * S_A / c_a) ^ B_w := Real.one_le_rpow hBase (by linarith)
    dsimp [C_q]; nlinarith
  have hBq1 : 1 ≤ B_q := by dsimp [B_q]; nlinarith
  let c_η : ℝ := c_a / (64 * S_A * (S_A + 3) * C_q ^ 2)
  let B_η : ℝ := B_r + 2 * B_q
  have hcη0 : 0 < c_η := by dsimp [c_η]; positivity
  have hCqSq1 : (1 : ℝ) ≤ C_q ^ 2 := by nlinarith
  have hDen1 : (1 : ℝ) ≤ 64 * S_A * (S_A + 3) * C_q ^ 2 := by
    have hS : (1 : ℝ) ≤ 64 * S_A * (S_A + 3) := by nlinarith
    nlinarith
  have hcη1 : c_η ≤ 1 := by dsimp [c_η]; rw [div_le_one (by positivity)]; linarith
  have hBη1 : 1 ≤ B_η := by dsimp [B_η]; linarith
  let B_out : ℝ := 3 * B_η + B_q
  let C_out : ℝ := 512 * C_q ^ 2 / c_η ^ 2
  let c_out : ℝ := c_η ^ 3 / (256 * C_q)
  let c₀_out : ℝ := min (c₀_r / 2) (1 / (2 * B_out))
  have hBout1 : 1 ≤ B_out := by dsimp [B_out]; linarith
  have hCout1 : 1 ≤ C_out := by
    dsimp [C_out]; rw [one_le_div (by positivity)]
    have h1 : c_η ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hcout0 : 0 < c_out := by dsimp [c_out]; positivity
  have hcout1 : c_out ≤ 1 := by
    dsimp [c_out]; rw [div_le_one (by positivity)]
    have h1 : c_η ^ 3 ≤ 1 := pow_le_one₀ hcη0.le hcη1
    linarith
  have hc₀out0 : 0 < c₀_out := lt_min (by positivity) (by positivity)
  let Y_thr1 : ℕ := ⌈(2 : ℝ) ^ (2 / c₀_r)⌉₊ + 2
  let Y_thr2 : ℕ := ⌈C_out ^ (2 : ℕ)⌉₊ + 2
  let Y₀_out : ℕ := max Y₀_r (max Y_thr1 Y_thr2)
  have hY₀out1 : 1 ≤ Y₀_out := le_trans hY₀r1 (le_max_left _ _)
  refine ⟨C_out, B_out, c_out, c₀_out, Y₀_out, hCout1, hBout1, hcout0, hcout1, hc₀out0, hY₀out1, ?_⟩
  intro Y Z hY hLtopLeZ L₁ A_P' β f δ hβOr hδ0 hδ1 hf1 hf0Supp hCorr
  have hYr : Y₀_r ≤ Y := (le_max_left _ _).trans hY
  have hY1 : 1 ≤ Y := hY₀out1.trans hY
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  let L_top : ℕ := Y ^ (P (Fin.last (r + 1))).natDegree
  have hLtop1 : 1 ≤ L_top := Nat.one_le_pow _ _ (by omega)
  have hL₁1 : 1 ≤ L₁ := Nat.one_le_pow _ _ (by omega)
  have hL₁Pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (show 0 < L₁ by omega)
  -- Step 1: Truncate `f (Fin.succ 0)` to `J_Z = [1 - A_P * L₁, Z + A_P * L₁]` and pad `[1, Z]` to `W`
  let J_Z : Finset ℤ := Finset.Icc (1 - (A_P : ℤ) * (L₁ : ℤ)) ((Z : ℤ) + (A_P : ℤ) * (L₁ : ℤ))
  let f1_tr : ℤ → ℂ := fun n => if n ∈ J_Z then f (Fin.succ (0 : Fin (r + 1))) n else 0
  let f_w : Fin (r + 2) → ℤ → ℂ := Function.update f (Fin.succ (0 : Fin (r + 1))) f1_tr
  have hfw1 : ∀ i n, ‖f_w i n‖ ≤ 1 := by
    intro i n
    by_cases hi : i = Fin.succ (0 : Fin (r + 1))
    · subst hi; dsimp only [f_w]; rw [Function.update_self]; dsimp only [f1_tr]; split_ifs
      · exact hf1 _ n
      · rw [norm_zero]; exact zero_le_one
    · dsimp only [f_w]; rw [Function.update_of_ne hi]; exact hf1 i n
  let M_top : ℕ := (Z + L_top - 1) / L_top
  have hMtop1 : 1 ≤ M_top := by dsimp [M_top]; exact Nat.div_pos (by omega) (by omega)
  have hZLeW : Z ≤ M_top * L_top := by
    have hRem := Nat.div_add_mod (Z + L_top - 1) L_top
    have hModLt : (Z + L_top - 1) % L_top < L_top := Nat.mod_lt _ (by omega)
    dsimp [M_top]; rw [mul_comm]; omega
  have hWLe2Z : M_top * L_top ≤ 2 * Z := by
    have h1 : M_top * L_top ≤ Z + L_top - 1 := by
      dsimp [M_top]; rw [mul_comm]; exact Nat.mul_div_le (Z + L_top - 1) L_top
    omega
  let a_init : ℕ → ℤ → ℂ := fun m x =>
    if x ∈ Finset.Icc ((m : ℤ) * (L_top : ℤ) + 1) ((m : ℤ) * (L_top : ℤ) + (L_top : ℤ))
    then f 0 x else 0
  let θ_init : ℕ → Fin (r + 2) → ℝ := fun _ _ => 0
  have haInit1 : ∀ (m : ℕ) (n : ℤ), ‖a_init m n‖ ≤ 1 := fun m n => by
    dsimp [a_init]; split_ifs
    · exact hf1 0 n
    · rw [norm_zero]; exact zero_le_one
  have haInitSupp : ∀ (m : ℕ) (n : ℤ),
      n ∉ Finset.Icc ((m : ℤ) * (L_top : ℤ) + 1) ((m : ℤ) * (L_top : ℤ) + (L_top : ℤ)) →
      a_init m n = 0 := fun m n hn => by
    dsimp [a_init]; simp only [eq_false hn, ↓reduceIte]
  have hInitSum :
      (δ / 2) * (((M_top * L_top : ℕ) : ℝ) * (Y : ℝ)) ≤
        ∑ m ∈ Finset.range M_top, ‖blockCorr P (r + 1) le_rfl Y β f_w m (a_init m) (θ_init m)‖ := by
    have hEqPad :
        ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          Common.eC (β * (y : ℝ)) *
            ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ∏ i : Fin (r + 2), f i (x + (P i).eval y) =
        ∑ m ∈ Finset.range M_top, blockCorr P (r + 1) le_rfl Y β f_w m (a_init m) (θ_init m) := by
      have hInner : ∀ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ∏ i : Fin (r + 2), f i (x + (P i).eval y) =
          ∑ m ∈ Finset.range M_top,
            ∑ x ∈ Finset.Icc ((m : ℤ) * (L_top : ℤ) + 1) ((m : ℤ) * (L_top : ℤ) + (L_top : ℤ)),
              a_init m x * ∏ i : Fin (r + 1),
                f_w ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y) := by
        intro y hy
        have hSubZ : Finset.Icc (1 : ℤ) (Z : ℤ) ⊆ Finset.Icc (1 : ℤ) ((M_top * L_top : ℕ) : ℤ) := by
          intro x hx; rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨h1, h2.trans (by exact_mod_cast hZLeW)⟩
        have hExtend :
            ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ∏ i : Fin (r + 2), f i (x + (P i).eval y) =
            ∑ x ∈ Finset.Icc (1 : ℤ) ((M_top * L_top : ℕ) : ℤ),
              f 0 x * ∏ i : Fin (r + 1),
                f_w ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y) := by
          have hOnZ :
              ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ∏ i : Fin (r + 2), f i (x + (P i).eval y) =
              ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
                f 0 x * ∏ i : Fin (r + 1),
                  f_w ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Fin.prod_univ_succ, hP0, Polynomial.eval_zero, add_zero]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            have hIdxEq : i.succ = ⟨i.val + 1, by omega⟩ := rfl
            rw [hIdxEq]
            by_cases hi1 : (⟨i.val + 1, by omega⟩ : Fin (r + 2)) = Fin.succ (0 : Fin (r + 1))
            · rw [hi1]; dsimp only [f_w]; rw [Function.update_self]; dsimp only [f1_tr]
              have hEvalBd : |P1.eval y| ≤ (A_P : ℤ) * (L₁ : ℤ) := by
                have h1 := abs_eval_le_polyL1Norm_mul_pow (p := P1) hY1 hy
                simpa only [A_P, L₁, P1, Nat.cast_pow] using h1
              have hMemJ : x + P1.eval y ∈ J_Z := by
                rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
                rcases abs_le.mp hEvalBd with ⟨hLo, hHi⟩
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              change f (Fin.succ (0 : Fin (r + 1))) (x + P1.eval y) =
                if x + P1.eval y ∈ J_Z then f (Fin.succ (0 : Fin (r + 1))) (x + P1.eval y) else 0
              simp only [eq_true hMemJ, ↓reduceIte]
            · dsimp only [f_w]; rw [Function.update_of_ne hi1]
          rw [hOnZ]
          refine Finset.sum_subset hSubZ fun x _ hxNot => ?_
          rw [hf0Supp x hxNot, zero_mul]
        rw [hExtend]
        have hSubdiv := sum_Icc_block_subdivide 0 M_top L_top
          (fun x => f 0 x * ∏ i : Fin (r + 1),
            f_w ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y))
        simp only [zero_add] at hSubdiv
        rw [hSubdiv]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x hx => ?_
        dsimp [a_init]; simp only [eq_true hx, ↓reduceIte]
      calc
        ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          Common.eC (β * (y : ℝ)) *
            ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ∏ i : Fin (r + 2), f i (x + (P i).eval y)
            = ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ∑ m ∈ Finset.range M_top,
                Common.eC (β * (y : ℝ)) *
                  ∑ x ∈ Finset.Icc ((m : ℤ) * (L_top : ℤ) + 1) ((m : ℤ) * (L_top : ℤ) + (L_top : ℤ)),
                    a_init m x * ∏ i : Fin (r + 1),
                      f_w ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y) := by
              refine Finset.sum_congr rfl fun y hy => by rw [hInner y hy, Finset.mul_sum]
        _ = ∑ m ∈ Finset.range M_top, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
              Common.eC (β * (y : ℝ)) *
                ∑ x ∈ Finset.Icc ((m : ℤ) * (L_top : ℤ) + 1) ((m : ℤ) * (L_top : ℤ) + (L_top : ℤ)),
                  a_init m x * ∏ i : Fin (r + 1),
                    f_w ⟨i.val + 1, by omega⟩ (x + (P ⟨i.val + 1, by omega⟩).eval y) :=
              Finset.sum_comm
        _ = ∑ m ∈ Finset.range M_top, blockCorr P (r + 1) le_rfl Y β f_w m (a_init m) (θ_init m) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              unfold blockCorr
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [phasePoly_top_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
              dsimp only [L_top]; rfl
    have hHalf : (δ / 2) * (((M_top * L_top : ℕ) : ℝ) * (Y : ℝ)) ≤ δ * ((Z : ℝ) * (Y : ℝ)) := by
      have hW2 : ((M_top * L_top : ℕ) : ℝ) ≤ 2 * (Z : ℝ) := by exact_mod_cast hWLe2Z
      have h1 := mul_le_mul_of_nonneg_right hW2 hYPos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ δ / 2 by linarith)
      linarith
    exact hHalf.trans (hCorr.trans (by rw [hEqPad]; exact norm_sum_le _ _))
  -- Step 2: Run downward multi-block peel from `r + 1` down to `1`
  rcases hPeelAll Y M_top β f_w (δ / 2) a_init θ_init hYr hMtop1 (by linarith) (by linarith)
      hfw1 haInit1 haInitSupp hInitSum with hSmallPeel | ⟨M₁, a₁, θ₁, hM₁1, hM₁Eq, ha₁1, hLvl1⟩
  · left
    have h2Le : (2 : ℝ) ≤ (Y : ℝ) ^ (c₀_r / 2) := by
      have hYge : (Y_thr1 : ℝ) ≤ (Y : ℝ) := by
        exact_mod_cast (le_trans (le_max_left _ _) (le_max_right _ _)).trans hY
      have hCeil : (2 : ℝ) ^ (2 / c₀_r) ≤ (Y : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp [Y_thr1] at hYge; push_cast at hYge; linarith)
      have hPow := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hCeil (by positivity : 0 ≤ c₀_r / 2)
      rw [← Real.rpow_mul (by norm_num)] at hPow
      have hCancel : (2 / c₀_r) * (c₀_r / 2) = 1 := by field_simp [hc₀r0.ne']
      rwa [hCancel, Real.rpow_one] at hPow
    have hEq1 : (1 / 2 : ℝ) * δ ^ (1 : ℝ) ≤ (Y : ℝ) ^ (-c₀_r) := by rw [Real.rpow_one]; linarith
    exact delta_le_Y_neg_of_threshold hY1 hδ0 (by norm_num) zero_lt_one
      (by dsimp [c₀_out]; exact (min_le_left _ _).trans (by ring_nf; rfl))
      (by simpa using h2Le) hEq1
  · -- Step 3: Markov good blocks at level `1` + per-block terminal DFT/Weyl extraction
    let η₁ : ℝ := c_r * (δ / 2) ^ B_r
    let ρ : ℝ := η₁ / 2
    have hρEq : ρ = c_a * δ ^ B_r := by
      dsimp only [ρ, η₁, c_a]
      have hDiv : δ / 2 = (1 / 2 : ℝ) * δ := by ring
      rw [hDiv, Real.mul_rpow (by norm_num) hδ0.le, Real.rpow_add (by norm_num), Real.rpow_one]
      ring
    have hρ0 : 0 < ρ := by rw [hρEq]; exact mul_pos hca0 (Real.rpow_pos_of_pos hδ0 _)
    have hρ1 : ρ ≤ 1 := by
      rw [hρEq]
      have h1 : δ ^ B_r ≤ 1 := Real.rpow_le_one hδ0.le hδ1 (by linarith)
      exact (mul_le_mul hca1 h1 (Real.rpow_nonneg hδ0.le _) zero_le_one).trans_eq (mul_one 1)
    let Good₁ := (Finset.range M₁).filter
      (fun m => ρ * ((L₁ : ℝ) * (Y : ℝ)) ≤ ‖blockCorr P 1 (by omega) Y β f_w m (a₁ m) (θ₁ m)‖)
    have hGood₁Card : ρ * (M₁ : ℝ) ≤ (Good₁.card : ℝ) := by
      have hLHS : η₁ * ((M₁ : ℝ) * ((L₁ : ℝ) * (Y : ℝ))) = η₁ * (((M₁ * L₁ : ℕ) : ℝ) * (Y : ℝ)) := by
        push_cast; ring
      have hη₁NN : 0 ≤ η₁ := mul_nonneg hcr0.le (Real.rpow_nonneg (by linarith) _)
      exact markov_good_blocks hη₁NN (mul_pos hL₁Pos hYPos)
        (fun m _ => norm_blockCorr_le P 1 (by omega) Y β f_w hfw1 m (a₁ m) (ha₁1 m) (θ₁ m))
        (hLHS.le.trans hLvl1)
    let E_bnd : ℝ := C_w * (ρ / (2 * S_A)) ^ (-B_w)
    let Q_max : ℕ := ⌈E_bnd⌉₊
    have hEbndEq : E_bnd = (C_q / 2) * δ ^ (-B_q) := by
      dsimp [E_bnd, C_q, B_q]
      rw [hρEq]
      have hBase : c_a * δ ^ B_r / (2 * S_A) = (2 * S_A / c_a)⁻¹ * δ ^ B_r := by
        field_simp [hca0.ne', (show S_A ≠ 0 by linarith)]
      rw [hBase, Real.mul_rpow (inv_nonneg.mpr (by positivity)) (Real.rpow_nonneg hδ0.le _),
        Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
        ← Real.rpow_mul hδ0.le]
      have hNeg : B_r * (-B_w) = -(B_r * B_w) := by ring
      rw [hNeg]; ring
    have hEbnd1 : 1 ≤ E_bnd := by
      rw [hEbndEq]
      have h1 : 1 ≤ δ ^ (-B_q) := by
        rw [Real.rpow_neg hδ0.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos hδ0 _)).mpr (Real.rpow_le_one hδ0.le hδ1 (by linarith))
      exact one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ C_q / 2) h1
    have hQ1 : 1 ≤ Q_max := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    have hQLe : (Q_max : ℝ) ≤ C_q * δ ^ (-B_q) := by
      have hLt := Nat.ceil_lt_add_one (show 0 ≤ E_bnd by linarith)
      dsimp [Q_max]; linarith
    have hEbndLe : E_bnd ≤ C_q * δ ^ (-B_q) := by
      rw [hEbndEq]
      exact mul_le_mul_of_nonneg_right (by linarith : C_q / 2 ≤ C_q) (Real.rpow_nonneg hδ0.le _)
    have hηLeShift : c_η * δ ^ B_η ≤ ρ / (2 * (A_P : ℝ) + 1) ^ 2 := by
      rw [hρEq]; dsimp only [c_η, B_η]
      have hPowLe : δ ^ (B_r + 2 * B_q) ≤ δ ^ B_r :=
        Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by linarith)
      have hDenLe : S_A ^ 2 ≤ 64 * S_A * (S_A + 3) * C_q ^ 2 := by
        have h1 : S_A ^ 2 ≤ 64 * S_A * (S_A + 3) := by
          have hMul : S_A * S_A ≤ S_A * (64 * (S_A + 3)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          linarith [sq S_A]
        exact h1.trans (le_mul_of_one_le_right (by positivity) hCqSq1)
      have hCoeffLe : c_a / (64 * S_A * (S_A + 3) * C_q ^ 2) ≤ c_a / S_A ^ 2 :=
        div_le_div_of_nonneg_left hca0.le (by positivity) hDenLe
      calc
        c_a / (64 * S_A * (S_A + 3) * C_q ^ 2) * δ ^ (B_r + 2 * B_q)
            ≤ (c_a / S_A ^ 2) * δ ^ B_r :=
              mul_le_mul hCoeffLe hPowLe (Real.rpow_nonneg hδ0.le _) (by positivity)
        _ = c_a * δ ^ B_r / (2 * (A_P : ℝ) + 1) ^ 2 := by dsimp [S_A]; ring
    have hηLeBlock :
        c_η * δ ^ B_η ≤ ρ / (64 * (2 * (A_P : ℝ) + 1) * (2 * (A_P : ℝ) + 4) * E_bnd ^ 2) := by
      rw [show 64 * (2 * (A_P : ℝ) + 1) * (2 * (A_P : ℝ) + 4) * E_bnd ^ 2 =
          64 * S_A * (S_A + 3) * E_bnd ^ 2 by dsimp [S_A]; ring]
      rw [hρEq, hEbndEq]; dsimp only [c_η, B_η]
      have hDenEq : (64 * S_A * (S_A + 3) * ((C_q / 2) * δ ^ (-B_q)) ^ 2) =
          (16 * S_A * (S_A + 3) * C_q ^ 2) * δ ^ (-(2 * B_q)) := by
        rw [mul_pow, ← Real.rpow_natCast (δ ^ (-B_q)) 2, ← Real.rpow_mul hδ0.le]
        have hExp : (-B_q) * ((2 : ℕ) : ℝ) = -(2 * B_q) := by push_cast; ring
        rw [hExp]; ring
      have hDen16 : 16 * S_A * (S_A + 3) * C_q ^ 2 ≤ 64 * S_A * (S_A + 3) * C_q ^ 2 := by
        have hP : 0 ≤ S_A * (S_A + 3) * C_q ^ 2 := by positivity
        have hM := mul_le_mul_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 64) hP
        linarith
      have hCoeff : c_a / (64 * S_A * (S_A + 3) * C_q ^ 2) ≤ c_a / (16 * S_A * (S_A + 3) * C_q ^ 2) :=
        div_le_div_of_nonneg_left hca0.le (by positivity) hDen16
      have hRHS : c_a * δ ^ B_r / (16 * S_A * (S_A + 3) * C_q ^ 2 * δ ^ (-(2 * B_q))) =
          (c_a / (16 * S_A * (S_A + 3) * C_q ^ 2)) * δ ^ (B_r + 2 * B_q) := by
        rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hδ0.le, neg_neg]
        have hAdd : δ ^ B_r * δ ^ (2 * B_q) = δ ^ (B_r + 2 * B_q) := (Real.rpow_add hδ0 _ _).symm
        calc
          c_a * δ ^ B_r * ((16 * S_A * (S_A + 3) * C_q ^ 2)⁻¹ * δ ^ (2 * B_q))
              = (c_a / (16 * S_A * (S_A + 3) * C_q ^ 2)) * (δ ^ B_r * δ ^ (2 * B_q)) := by
                rw [div_eq_mul_inv]; ring
          _ = (c_a / (16 * S_A * (S_A + 3) * C_q ^ 2)) * δ ^ (B_r + 2 * B_q) := by rw [hAdd]
      rw [hDenEq, hRHS]
      exact mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg hδ0.le _)
    have hCqLeOut : C_q ≤ C_out := by
      dsimp only [C_out]; rw [le_div_iff₀ (by positivity)]
      have h1 : c_η ^ 2 ≤ 1 := by
        have := mul_le_mul hcη1 hcη1 hcη0.le zero_le_one
        rw [mul_one, ← sq] at this; exact this
      have h2 : C_q * c_η ^ 2 ≤ C_q := mul_le_of_le_one_right (by linarith) h1
      have h3 : C_q ≤ 512 * C_q ^ 2 := by
        have hM : C_q * 1 ≤ C_q * (512 * C_q) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith [sq C_q]
      exact h2.trans h3
    have hCoutSqrt : C_out ≤ (Y : ℝ) ^ ((1 : ℝ) / 2) := by
      have hYge : (Y_thr2 : ℝ) ≤ (Y : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _)).trans hY
      have hSq : C_out ^ (2 : ℕ) ≤ (Y : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp [Y_thr2] at hYge; push_cast at hYge; linarith)
      have hPow := Real.rpow_le_rpow (pow_nonneg (by linarith) 2) hSq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast C_out 2, ← Real.rpow_mul (by linarith)] at hPow
      simpa using hPow
    have hYLeL₁ : Y ≤ L₁ := by dsimp [L₁]; exact Nat.le_self_pow (show P1.natDegree ≠ 0 by omega) Y
    have hZLeM1 : Z ≤ M₁ * L₁ := hZLeW.trans_eq hM₁Eq.symm
    have hEachGood : ∀ m ∈ Good₁,
        let G : ℤ → ℂ := fun t => if t - (A_P : ℤ) * (L₁ : ℤ) ∈ J_Z then
          f (Fin.succ (0 : Fin (r + 1))) (t - (A_P : ℤ) * (L₁ : ℤ)) else 0
        ∃ (k q : ℕ) (α : ℝ),
          k ∈ Finset.range (2 * A_P + 1) ∧
          1 ≤ q ∧ q ≤ Q_max ∧
          Peluse.distInt ((q : ℝ) * α) ≤ E_bnd / (L₁ : ℝ) ∧
          ρ / (64 * (2 * (A_P : ℝ) + 1) * (2 * (A_P : ℝ) + 4) * E_bnd ^ 2) * (L₁ : ℝ) ≤
            ‖∑ t ∈ Finset.Icc (((m + k : ℕ) : ℤ) * (L₁ : ℤ) + 1)
                ((((m + k : ℕ) : ℤ) + 1) * (L₁ : ℤ)), G t * Common.eC (α * (t : ℝ))‖ := by
      intro m hm
      have hmBd := (Finset.mem_filter.mp hm).2
      have hf1tr1 : ∀ n, ‖f1_tr n‖ ≤ 1 := fun n => by
        dsimp only [f1_tr]; split_ifs
        · exact hf1 _ n
        · rw [norm_zero]; exact zero_le_one
      have hCorrM : ρ * ((L₁ : ℝ) * (Y : ℝ)) ≤
          ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
            Common.eC ((phasePoly P 1 β (θ₁ m)).eval (y : ℝ)) *
              ∑ x ∈ Finset.Icc ((m : ℤ) * (L₁ : ℤ) + 1) ((m : ℤ) * (L₁ : ℤ) + (L₁ : ℤ)),
                a₁ m x * f1_tr (x + P1.eval y)‖ := by
        refine hmBd.trans_eq ?_
        unfold blockCorr
        refine congrArg norm (Finset.sum_congr rfl fun y _ => congrArg _ (Finset.sum_congr rfl fun x _ => ?_))
        congr 1
        rw [Fin.prod_univ_one]
        have hIdx : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin (r + 2)) = Fin.succ (0 : Fin (r + 1)) := rfl
        rw [hIdx]; dsimp only [f_w, P1]; rw [Function.update_self]
      obtain ⟨k, q, α, hk, hq1, hqQ, hDist, hBlk⟩ :=
        terminal_block_extract_char (Y := Y) (m := m) (β := β) (a := a₁ m) (g := f1_tr) (ρ := ρ)
          P hP0 hDegMono hCw1 hBw1 hWeyl hY1 hβOr (θ₁ m) hρ0 hρ1 (ha₁1 m) hf1tr1 hCorrM
      refine ⟨k, q, α, hk, hq1, hqQ, hDist, ?_⟩
      refine le_trans ?_ hBlk
      have hEqDen : 64 * (2 * (A_P : ℝ) + 1) * (2 * (A_P : ℝ) + 4) * E_bnd ^ 2 =
          64 * S_A * (S_A + 3) * E_bnd ^ 2 := by dsimp [S_A]; ring
      rw [hEqDen]
    exact assemble_global_from_shift_chars hY1 hM₁1 hL₁1 hAP1 hQ1 hYLeL₁ hZLeM1 hδ0 hδ1 hρ0
      hEbnd1 hcη0 hcη1 hBη1 hCq2 hBq1 hCout1 hBout1 (min_le_right _ _) hCoutSqrt hCqLeOut
      rfl rfl rfl (by dsimp [B_η]; linarith) hQLe hEbndLe hηLeShift hηLeBlock
      (fun n => hf1 _ n) (Finset.filter_subset _ _) hGood₁Card hEachGood

end

end Conjectures.Goldbach.Ogp07.PeluseReadout
