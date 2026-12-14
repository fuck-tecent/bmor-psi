import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseSlotPeelA

/-!
# Inductive Slot-Peeling Step E_{ell+1} via Finite ZMod M Descent (PeluseSlotPeelB)

Completes Astra 1038Z Section 2 non-circular slot-peeling induction:
1. Modular dual-function, zero-wraparound periodization, Weyl-cardinality,
   Fourier-matching, and hat-unfolding helpers.
2. peel_slot_step: proves SlotPeelStatement (ell_0 + 1) from Cor38PhaseBoxHyp,
   boxPowR_le_gU_zmod, zmod_descent_to_fourier, and peel_down_to_weyl.
3. slot_peel_all: proves forall ell >= 1, SlotPeelStatement ell.
-/

namespace Conjectures.Goldbach.Ogp07.PeluseExt

open Finset
open Conjectures.Goldbach.Ogp07.Common (eC)
open scoped BigOperators Classical

noncomputable section

/-! ### 6A. Modular Dual-Function and Zero-Wraparound Helpers -/

private def peelStepIbox {ℓ : ℕ} (P : Fin (ℓ + 1) → Polynomial ℤ) (L : ℕ) : Finset ℤ :=
  Finset.Icc (-((polyL1Sum P * L : ℕ) : ℤ)) (((polyL1Sum P + 1) * L : ℕ) : ℤ)

private def peelStepFS {ℓ : ℕ} (P : Fin (ℓ + 1) → Polynomial ℤ) (L : ℕ) (x₀ : ℤ)
    (f : Fin (ℓ + 1) → ℤ → ℂ) : Fin (ℓ + 1) → ℤ → ℂ :=
  fun i n =>
    if i = 0 then (if n ∈ Finset.Icc (1 : ℤ) (L : ℤ) then f 0 (x₀ + n) else 0)
    else (if n ∈ peelStepIbox P L then f i (x₀ + n) else 0)

private def peelStepDual {ℓ : ℕ} (P : Fin (ℓ + 1) → Polynomial ℤ) (Y L : ℕ)
    (R : Polynomial ℝ) (x₀ : ℤ) (f : Fin (ℓ + 1) → ℤ → ℂ) : ℤ → ℂ :=
  fun n =>
    if n ∈ peelStepIbox P L then
      (((Y : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        eC (R.eval (y : ℝ)) *
          ∏ i : Fin ℓ, peelStepFS P L x₀ f i.castSucc
            (n + (P i.castSucc).eval y - (P (Fin.last ℓ)).eval y)
    else 0

private def peelStepFDual {ℓ : ℕ} (P : Fin (ℓ + 1) → Polynomial ℤ) (Y L : ℕ)
    (R : Polynomial ℝ) (x₀ : ℤ) (f : Fin (ℓ + 1) → ℤ → ℂ) : Fin (ℓ + 1) → ℤ → ℂ :=
  fun i n =>
    if i = Fin.last ℓ then star (peelStepDual P Y L R x₀ f n) else peelStepFS P L x₀ f i n

private lemma peelStepFS_norm_le_one {ℓ : ℕ} (P : Fin (ℓ + 1) → Polynomial ℤ) (L : ℕ) (x₀ : ℤ)
    {f : Fin (ℓ + 1) → ℤ → ℂ} (hf1 : ∀ i n, ‖f i n‖ ≤ 1) (i : Fin (ℓ + 1)) (n : ℤ) :
    ‖peelStepFS P L x₀ f i n‖ ≤ 1 := by
  dsimp only [peelStepFS]; split_ifs
  · exact hf1 0 _
  · rw [norm_zero]; exact zero_le_one
  · exact hf1 i _
  · rw [norm_zero]; exact zero_le_one

private lemma peelStepFS_zero_supp {ℓ : ℕ} (P : Fin (ℓ + 1) → Polynomial ℤ) (L : ℕ) (x₀ : ℤ)
    (f : Fin (ℓ + 1) → ℤ → ℂ) {n : ℤ} (hn : n ∉ Finset.Icc (1 : ℤ) (L : ℤ)) :
    peelStepFS P L x₀ f 0 n = 0 := by
  dsimp only [peelStepFS]; simp only [↓reduceIte, eq_false hn]

private lemma peelStepFS_box_supp {ℓ : ℕ} (P : Fin (ℓ + 1) → Polynomial ℤ) (L : ℕ) (x₀ : ℤ)
    (f : Fin (ℓ + 1) → ℤ → ℂ) (i : Fin (ℓ + 1)) {n : ℤ} (hn : n ∉ peelStepIbox P L) :
    peelStepFS P L x₀ f i n = 0 := by
  dsimp only [peelStepFS]
  by_cases hi0 : i = 0
  · subst hi0; simp only [↓reduceIte]
    split_ifs with h1L
    · exfalso; apply hn
      rcases Finset.mem_Icc.mp h1L with ⟨ha, hb⟩
      have hCP1 : 1 ≤ polyL1Sum P := polyL1Sum_pos P
      have hCP_nn : (0 : ℤ) ≤ ((polyL1Sum P * L : ℕ) : ℤ) := Nat.cast_nonneg _
      have hHi : (L : ℤ) ≤ (((polyL1Sum P + 1) * L : ℕ) : ℤ) := by
        exact_mod_cast (show L ≤ (polyL1Sum P + 1) * L by
          calc L = 1 * L := (one_mul L).symm
            _ ≤ (polyL1Sum P + 1) * L := Nat.mul_le_mul_right L (by omega))
      exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
    · rfl
  · simp only [eq_false hi0, eq_false hn, ↓reduceIte]

private lemma peelStepDual_norm_le_one {ℓ : ℕ} (P : Fin (ℓ + 1) → Polynomial ℤ) {Y : ℕ} (hY1 : 1 ≤ Y)
    (L : ℕ) (R : Polynomial ℝ) (x₀ : ℤ) {f : Fin (ℓ + 1) → ℤ → ℂ} (hf1 : ∀ i n, ‖f i n‖ ≤ 1)
    (n : ℤ) : ‖peelStepDual P Y L R x₀ f n‖ ≤ 1 := by
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  dsimp only [peelStepDual]
  split_ifs with hn
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hYPos.le)]
    calc
      (Y : ℝ)⁻¹ * ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
          ∏ i : Fin ℓ, peelStepFS P L x₀ f i.castSucc
            (n + (P i.castSucc).eval y - (P (Fin.last ℓ)).eval y)‖
          ≤ (Y : ℝ)⁻¹ * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ‖eC (R.eval (y : ℝ)) *
              ∏ i : Fin ℓ, peelStepFS P L x₀ f i.castSucc
                (n + (P i.castSucc).eval y - (P (Fin.last ℓ)).eval y)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hYPos.le)
      _ ≤ (Y : ℝ)⁻¹ * ∑ _y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (inv_nonneg.mpr hYPos.le)
            rw [norm_mul, norm_eC, one_mul, norm_prod]
            have hP : ∀ S : Finset (Fin ℓ),
                ∏ i ∈ S, ‖peelStepFS P L x₀ f i.castSucc
                  (n + (P i.castSucc).eval y - (P (Fin.last ℓ)).eval y)‖ ≤ 1 := by
              intro S; induction S using Finset.induction_on with
              | empty => simp
              | @insert a t ha ih =>
                rw [Finset.prod_insert ha]
                exact (mul_le_mul (peelStepFS_norm_le_one P L x₀ hf1 _ _) ih
                  (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
            exact hP Finset.univ
      _ = 1 := by
            simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
            have hC : (((Y : ℤ) + 1 - 1).toNat : ℝ) = (Y : ℝ) := by
              exact_mod_cast (show ((Y : ℤ) + 1 - 1).toNat = Y by omega)
            rw [hC, inv_mul_cancel₀ hYPos.ne']
  · rw [norm_zero]; exact zero_le_one

private lemma peelStepDual_supp {ℓ : ℕ} (P : Fin (ℓ + 1) → Polynomial ℤ) (Y L : ℕ)
    (R : Polynomial ℝ) (x₀ : ℤ) (f : Fin (ℓ + 1) → ℤ → ℂ) {n : ℤ} (hn : n ∉ peelStepIbox P L) :
    peelStepDual P Y L R x₀ f n = 0 := by
  dsimp only [peelStepDual]; simp only [eq_false hn, ↓reduceIte]

private lemma peel_step_dual_pairing {ℓ Y : ℕ} (hℓ : 1 ≤ ℓ) (hY1 : 1 ≤ Y)
    {P : Fin (ℓ + 1) → Polynomial ℤ} (hP0 : P 0 = 0)
    (hDegLe : ∀ i : Fin (ℓ + 1), (P i).natDegree ≤ (P (Fin.last ℓ)).natDegree)
    (R : Polynomial ℝ) (x₀ : ℤ) (f : Fin (ℓ + 1) → ℤ → ℂ) (g : ℤ → ℂ) :
    let L : ℕ := Y ^ (P (Fin.last ℓ)).natDegree
    ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
        ∑ x' ∈ Finset.Icc (1 : ℤ) (L : ℤ),
          (∏ i : Fin ℓ, peelStepFS P L x₀ f i.castSucc (x' + (P i.castSucc).eval y)) *
            g (x' + (P (Fin.last ℓ)).eval y) =
      (Y : ℂ) * ∑ n ∈ peelStepIbox P L, peelStepDual P Y L R x₀ f n * g n := by
  intro L
  have hEachY (y : ℤ) (hy : y ∈ Finset.Icc (1 : ℤ) (Y : ℤ)) :
      ∑ x' ∈ Finset.Icc (1 : ℤ) (L : ℤ),
          (∏ i : Fin ℓ, peelStepFS P L x₀ f i.castSucc (x' + (P i.castSucc).eval y)) *
            g (x' + (P (Fin.last ℓ)).eval y) =
        ∑ n ∈ peelStepIbox P L,
          (∏ i : Fin ℓ, peelStepFS P L x₀ f i.castSucc
            (n + (P i.castSucc).eval y - (P (Fin.last ℓ)).eval y)) * g n := by
    have hImg : (Finset.Icc (1 : ℤ) (L : ℤ)).image (fun x' : ℤ => x' + (P (Fin.last ℓ)).eval y) ⊆
        peelStepIbox P L := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨x', hx', rfl⟩
      exact eval_in_support_box hY1 hDegLe hx' hy (Fin.last ℓ)
    rw [← Finset.sum_subset hImg]
    · rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
      refine Finset.sum_congr rfl fun x' _ => ?_
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) rfl
      congr 1; ring
    · intro n _ hnNot
      have hNot1L : n - (P (Fin.last ℓ)).eval y ∉ Finset.Icc (1 : ℤ) (L : ℤ) := fun hMem =>
        hnNot (Finset.mem_image.mpr ⟨n - (P (Fin.last ℓ)).eval y, hMem, sub_add_cancel _ _⟩)
      have hZero : ∏ i : Fin ℓ, peelStepFS P L x₀ f i.castSucc
          (n + (P i.castSucc).eval y - (P (Fin.last ℓ)).eval y) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin ℓ)) ?_
        have h0 : (⟨0, by omega⟩ : Fin ℓ).castSucc = (0 : Fin (ℓ + 1)) := rfl
        rw [h0, hP0, Polynomial.eval_zero, add_zero]
        exact peelStepFS_zero_supp P L x₀ f hNot1L
      rw [hZero, zero_mul]
  calc
    ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
        ∑ x' ∈ Finset.Icc (1 : ℤ) (L : ℤ),
          (∏ i : Fin ℓ, peelStepFS P L x₀ f i.castSucc (x' + (P i.castSucc).eval y)) *
            g (x' + (P (Fin.last ℓ)).eval y)
        = ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
            ∑ n ∈ peelStepIbox P L,
              (∏ i : Fin ℓ, peelStepFS P L x₀ f i.castSucc
                (n + (P i.castSucc).eval y - (P (Fin.last ℓ)).eval y)) * g n :=
          Finset.sum_congr rfl fun y hy => congrArg (eC (R.eval (y : ℝ)) * ·) (hEachY y hy)
    _ = ∑ n ∈ peelStepIbox P L, (∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
          ∏ i : Fin ℓ, peelStepFS P L x₀ f i.castSucc
            (n + (P i.castSucc).eval y - (P (Fin.last ℓ)).eval y)) * g n := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring
    _ = (Y : ℂ) * ∑ n ∈ peelStepIbox P L, peelStepDual P Y L R x₀ f n * g n := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn => ?_
          dsimp only [peelStepDual]; simp only [eq_true hn, ↓reduceIte]
          have hYne : (Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hCancel : (Y : ℂ) * (((Y : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
            rw [Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel₀ hYne]
          calc
            (∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
                ∏ i : Fin ℓ, peelStepFS P L x₀ f i.castSucc
                  (n + (P i.castSucc).eval y - (P (Fin.last ℓ)).eval y)) * g n
                = ((Y : ℂ) * (((Y : ℝ)⁻¹ : ℝ) : ℂ)) *
                    ((∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
                      ∏ i : Fin ℓ, peelStepFS P L x₀ f i.castSucc
                        (n + (P i.castSucc).eval y - (P (Fin.last ℓ)).eval y)) * g n) := by
                    rw [hCancel, one_mul]
            _ = _ := by ring

private lemma peel_step_dual_corr {ℓ Y : ℕ} (hℓ : 1 ≤ ℓ) (hY1 : 1 ≤ Y)
    {P : Fin (ℓ + 1) → Polynomial ℤ} (hP0 : P 0 = 0)
    (hDegLe : ∀ i : Fin (ℓ + 1), (P i).natDegree ≤ (P (Fin.last ℓ)).natDegree)
    (R : Polynomial ℝ) (x₀ : ℤ) {f : Fin (ℓ + 1) → ℤ → ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hf1 : ∀ i n, ‖f i n‖ ≤ 1)
    (hCorr : let L : ℕ := Y ^ (P (Fin.last ℓ)).natDegree
      ρ * ((L : ℝ) * (Y : ℝ)) ≤
        ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
          ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)), ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)‖) :
    let L : ℕ := Y ^ (P (Fin.last ℓ)).natDegree
    let C_P : ℕ := polyL1Sum P
    let f_dual : Fin (ℓ + 1) → ℤ → ℂ := peelStepFDual P Y L R x₀ f
    (∀ i n, ‖f_dual i n‖ ≤ 1) ∧
    (∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (L : ℤ) → f_dual 0 n = 0) ∧
    (∀ i n, n ∉ peelStepIbox P L → f_dual i n = 0) ∧
    ((1 / (2 * (C_P : ℝ) + 2)) * ρ ^ 2) * ((L : ℝ) * (Y : ℝ)) ≤
      ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
        ∑ x' ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∏ i : Fin (ℓ + 1), f_dual i (x' + (P i).eval y)‖ := by
  intro L C_P f_dual
  have hL1 : 1 ≤ L := Nat.one_le_pow _ Y hY1
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hLPos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have h0Ne : (0 : Fin (ℓ + 1)) ≠ Fin.last ℓ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hfdual1 : ∀ i n, ‖f_dual i n‖ ≤ 1 := fun i n => by
    dsimp only [f_dual, peelStepFDual]; split_ifs
    · rw [norm_star]; exact peelStepDual_norm_le_one P hY1 L R x₀ hf1 n
    · exact peelStepFS_norm_le_one P L x₀ hf1 i n
  have hfdual0 : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (L : ℤ) → f_dual 0 n = 0 := fun n hn => by
    dsimp only [f_dual, peelStepFDual]
    split_ifs with h0
    · exact absurd h0 h0Ne
    · exact peelStepFS_zero_supp P L x₀ f hn
  have hfdualSupp : ∀ i n, n ∉ peelStepIbox P L → f_dual i n = 0 := fun i n hn => by
    dsimp only [f_dual, peelStepFDual]; split_ifs
    · rw [peelStepDual_supp P Y L R x₀ f hn, star_zero]
    · exact peelStepFS_box_supp P L x₀ f i hn
  refine ⟨hfdual1, hfdual0, hfdualSupp, ?_⟩
  have hDualPairing := peel_step_dual_pairing hℓ hY1 hP0 hDegLe R x₀ f
  have hOrigEq :
      ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
          ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)), ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y) =
        (Y : ℂ) * ∑ n ∈ peelStepIbox P L,
          peelStepDual P Y L R x₀ f n * peelStepFS P L x₀ f (Fin.last ℓ) n := by
    rw [← hDualPairing (peelStepFS P L x₀ f (Fin.last ℓ))]
    refine Finset.sum_congr rfl fun y hy => congrArg (eC (R.eval (y : ℝ)) * ·) ?_
    refine Finset.sum_bij (fun x _ => x - x₀) ?_ ?_ ?_ ?_
    · intro x hx; rcases Finset.mem_Icc.mp hx with ⟨a1, a2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ h; omega
    · intro x' hx'; rcases Finset.mem_Icc.mp hx' with ⟨a1, a2⟩
      exact ⟨x₀ + x', Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
    · intro x hx
      rw [Fin.prod_univ_castSucc]
      have hx' : x - x₀ ∈ Finset.Icc (1 : ℤ) (L : ℤ) := by
        rcases Finset.mem_Icc.mp hx with ⟨a1, a2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) ?_
      · have hIn : x - x₀ + (P i.castSucc).eval y ∈ peelStepIbox P L :=
          eval_in_support_box hY1 hDegLe hx' hy i.castSucc
        by_cases hi0 : i.castSucc = 0
        · dsimp only [L] at hx'
          simp only [hi0, hP0, Polynomial.eval_zero, add_zero]
          dsimp only [peelStepFS]
          simp only [↓reduceIte, eq_true hx', add_sub_cancel]
        · dsimp only [L] at hIn
          dsimp only [peelStepFS]
          simp only [eq_false hi0, ↓reduceIte]
          split_ifs; congr 1; ring
      · have hIn : x - x₀ + (P (Fin.last ℓ)).eval y ∈ peelStepIbox P L :=
          eval_in_support_box hY1 hDegLe hx' hy (Fin.last ℓ)
        have hLastNe0 : Fin.last ℓ ≠ (0 : Fin (ℓ + 1)) := h0Ne.symm
        dsimp only [peelStepFS]
        simp only [eq_false hLastNe0, ↓reduceIte]
        split_ifs; congr 1; ring
  have hIboxCard : ((peelStepIbox P L).card : ℝ) ≤ (2 * (C_P : ℝ) + 2) * (L : ℝ) := by
    have hNat : (peelStepIbox P L).card ≤ (2 * C_P + 2) * L := by
      dsimp only [peelStepIbox]; rw [Int.card_Icc]
      have hEq : (((polyL1Sum P + 1) * L : ℕ) : ℤ) + 1 - -((polyL1Sum P * L : ℕ) : ℤ) =
          ((2 * C_P * L + L + 1 : ℕ) : ℤ) := by dsimp [C_P]; ring
      rw [hEq, Int.toNat_natCast]
      have hDist : (2 * C_P + 2) * L = 2 * C_P * L + L + L := by ring
      omega
    exact_mod_cast hNat
  have hDualL2 : (1 / (2 * (C_P : ℝ) + 2)) * ρ ^ 2 * (L : ℝ) ≤
      ∑ n ∈ peelStepIbox P L, ‖peelStepDual P Y L R x₀ f n‖ ^ 2 := by
    have hCorr' := hCorr
    dsimp only at hCorr'
    rw [hOrigEq, norm_mul, Complex.norm_natCast] at hCorr'
    have hSumNorm : ρ * (L : ℝ) ≤
        ‖∑ n ∈ peelStepIbox P L, peelStepDual P Y L R x₀ f n * peelStepFS P L x₀ f (Fin.last ℓ) n‖ :=
      le_of_mul_le_mul_right (by linarith) hYPos
    have hSumAbs : ρ * (L : ℝ) ≤ ∑ n ∈ peelStepIbox P L, ‖peelStepDual P Y L R x₀ f n‖ := by
      refine hSumNorm.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_))
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (peelStepFS_norm_le_one P L x₀ hf1 (Fin.last ℓ) n)
        (norm_nonneg _)).trans_eq (mul_one _)
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (peelStepIbox P L)
      (fun n => ‖peelStepDual P Y L R x₀ f n‖) (fun _ => (1 : ℝ))
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hCS
    have hSq : (ρ * (L : ℝ)) ^ 2 ≤
        (∑ n ∈ peelStepIbox P L, ‖peelStepDual P Y L R x₀ f n‖ ^ 2) * ((2 * (C_P : ℝ) + 2) * (L : ℝ)) := by
      calc
        (ρ * (L : ℝ)) ^ 2 ≤ (∑ n ∈ peelStepIbox P L, ‖peelStepDual P Y L R x₀ f n‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hSumAbs 2
        _ ≤ (∑ n ∈ peelStepIbox P L, ‖peelStepDual P Y L R x₀ f n‖ ^ 2) * ((peelStepIbox P L).card : ℝ) := hCS
        _ ≤ (∑ n ∈ peelStepIbox P L, ‖peelStepDual P Y L R x₀ f n‖ ^ 2) * ((2 * (C_P : ℝ) + 2) * (L : ℝ)) :=
              mul_le_mul_of_nonneg_left hIboxCard (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hDenPos : (0 : ℝ) < (2 * (C_P : ℝ) + 2) * (L : ℝ) := by positivity
    have hDiv := (div_le_iff₀ hDenPos).mpr hSq
    refine le_trans ?_ hDiv
    field_simp [hLPos.ne', (show (2 * (C_P : ℝ) + 2) ≠ 0 by positivity)]; exact le_rfl
  have hEq : ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
        ∑ x' ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∏ i : Fin (ℓ + 1), f_dual i (x' + (P i).eval y) =
      (Y : ℂ) * ∑ n ∈ peelStepIbox P L,
        peelStepDual P Y L R x₀ f n * star (peelStepDual P Y L R x₀ f n) := by
    rw [← hDualPairing (fun n => star (peelStepDual P Y L R x₀ f n))]
    refine Finset.sum_congr rfl fun y _ => congrArg (eC (R.eval (y : ℝ)) * ·) ?_
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Fin.prod_univ_castSucc]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) ?_
    · have hNe : i.castSucc ≠ Fin.last ℓ := Fin.castSucc_ne_last i
      dsimp only [f_dual, peelStepFDual]; simp only [eq_false hNe, ↓reduceIte]; rfl
    · dsimp only [f_dual, peelStepFDual]; simp only [↓reduceIte]
  rw [hEq, norm_mul, Complex.norm_natCast]
  have hRealSum : ∑ n ∈ peelStepIbox P L,
        peelStepDual P Y L R x₀ f n * star (peelStepDual P Y L R x₀ f n) =
      ((∑ n ∈ peelStepIbox P L, ‖peelStepDual P Y L R x₀ f n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hRealSum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_left hDualL2 hYPos.le
  linarith

private lemma peel_step_dual_star_per_eq {ℓ Y M : ℕ} [NeZero M] (hℓ : 1 ≤ ℓ) (hY1 : 1 ≤ Y)
    {P : Fin (ℓ + 1) → Polynomial ℤ} (hP0 : P 0 = 0)
    (hDegLe : ∀ i : Fin (ℓ + 1), (P i).natDegree ≤ (P (Fin.last ℓ)).natDegree)
    (R : Polynomial ℝ) (x₀ : ℤ) (f : Fin (ℓ + 1) → ℤ → ℂ)
    (hPadM : (3 * polyL1Sum P + 2) * (Y ^ (P (Fin.last ℓ)).natDegree) < M) :
    let L : ℕ := Y ^ (P (Fin.last ℓ)).natDegree
    let C_P : ℕ := polyL1Sum P
    let a₀ : ℤ := -((C_P * L : ℕ) : ℤ)
    let W₀ : ℕ := (2 * C_P + 2) * L
    let fSPer : Fin ℓ → ZMod M → ℂ := fun i => periodizeIcc M a₀ W₀ (peelStepFS P L x₀ f i.castSucc)
    let gY : ℤ → ZMod M → ℂ := fun y z =>
      star (eC (R.eval (y : ℝ))) *
        ∏ i : Fin ℓ, star (fSPer i (z + (((P i.castSucc).eval y - (P (Fin.last ℓ)).eval y : ℤ) : ZMod M)))
    periodizeIcc M a₀ W₀ (peelStepFDual P Y L R x₀ f (Fin.last ℓ)) = fun z =>
      ((((Finset.Icc (1 : ℤ) (Y : ℤ)).card : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), gY y z := by
  intro L C_P a₀ W₀ fSPer gY
  have hL1 : 1 ≤ L := Nat.one_le_pow _ Y hY1
  have hW0Def : W₀ = 2 * (C_P * L) + 2 * L := by dsimp [W₀]; ring
  have hPadU : W₀ + C_P * L < M := by
    have hEq : W₀ + C_P * L = (3 * C_P + 2) * L := by dsimp [W₀]; ring
    rw [hEq]; exact hPadM
  have hYCard : ((Finset.Icc (1 : ℤ) (Y : ℤ)).card : ℝ) = (Y : ℝ) := by
    have : (Finset.Icc (1 : ℤ) (Y : ℤ)).card = Y := by rw [Int.card_Icc]; omega
    exact_mod_cast this
  have hfSPer0_supp : ∀ u : ZMod M, ¬ (C_P * L + 1 ≤ u.val ∧ u.val ≤ (C_P + 1) * L) →
      fSPer ⟨0, by omega⟩ u = 0 := by
    intro u hu
    have h0cs : (⟨0, by omega⟩ : Fin ℓ).castSucc = (0 : Fin (ℓ + 1)) := rfl
    dsimp only [fSPer, periodizeIcc]; rw [h0cs]
    dsimp only [peelStepFS]; simp only [↓reduceIte]
    split_ifs with hlt hmem
    · exfalso; apply hu
      rcases Finset.mem_Icc.mp hmem with ⟨h1, h2⟩
      have hMulEq : (C_P + 1) * L = C_P * L + L := by ring
      dsimp only [a₀] at h1 h2; omega
    · rfl
    · rfl
  ext z
  rw [hYCard]
  have hEachY (y : ℤ) (hy : y ∈ Finset.Icc (1 : ℤ) (Y : ℤ)) :
      (if z.val < W₀ ∧ a₀ + (z.val : ℤ) ∈ peelStepIbox P L then
          star (eC (R.eval (y : ℝ))) *
            ∏ i : Fin ℓ, star (peelStepFS P L x₀ f i.castSucc
              (a₀ + (z.val : ℤ) + (P i.castSucc).eval y - (P (Fin.last ℓ)).eval y))
        else 0) = gY y z := by
    have hPyAbs : |(P (Fin.last ℓ)).eval y| ≤ ((C_P * L : ℕ) : ℤ) := by
      rcases Finset.mem_Icc.mp hy with ⟨hy1, hyY⟩
      have h1 := abs_poly_eval_le (P (Fin.last ℓ)) hY1 le_rfl (abs_le.mpr ⟨by omega, hyY⟩)
      have h2 : (polyL1Norm (P (Fin.last ℓ)) : ℤ) ≤ (C_P : ℤ) := by
        exact_mod_cast polyL1Norm_le_polyL1Sum P (Fin.last ℓ)
      have hLeq : (Y : ℤ) ^ (P (Fin.last ℓ)).natDegree = (L : ℤ) :=
        (Nat.cast_pow Y (P (Fin.last ℓ)).natDegree).symm
      rw [hLeq] at h1; rw [Nat.cast_mul]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg L))
    let u : ZMod M := z + ((-(P (Fin.last ℓ)).eval y : ℤ) : ZMod M)
    by_cases huIn : C_P * L + 1 ≤ u.val ∧ u.val ≤ (C_P + 1) * L
    · have hMulEq : (C_P + 1) * L = C_P * L + L := by ring
      have h2MulEq : (2 * C_P + 1) * L = 2 * (C_P * L) + L := by ring
      have hzInt : 1 ≤ (u.val : ℤ) + (P (Fin.last ℓ)).eval y ∧
          (u.val : ℤ) + (P (Fin.last ℓ)).eval y ≤ ((2 * C_P + 1) * L : ℕ) := by
        rcases abs_le.mp hPyAbs with ⟨hp1, hp2⟩
        constructor <;> omega
      have hzMod : z = ((((u.val : ℤ) + (P (Fin.last ℓ)).eval y).toNat : ℕ) : ZMod M) := by
        have hTo : ((((u.val : ℤ) + (P (Fin.last ℓ)).eval y).toNat : ℕ) : ℤ) =
            (u.val : ℤ) + (P (Fin.last ℓ)).eval y := Int.toNat_of_nonneg (by omega)
        have hCast : ((((u.val : ℤ) + (P (Fin.last ℓ)).eval y).toNat : ℕ) : ZMod M) =
            (((u.val : ℤ) + (P (Fin.last ℓ)).eval y : ℤ) : ZMod M) := by rw [← hTo]; push_cast; rfl
        rw [hCast]; push_cast; rw [ZMod.natCast_zmod_val]
        dsimp only [u]; push_cast; ring
      have hzToLtW : ((u.val : ℤ) + (P (Fin.last ℓ)).eval y).toNat < W₀ := by omega
      have hzToLtM : ((u.val : ℤ) + (P (Fin.last ℓ)).eval y).toNat < M := by omega
      have hzVal : z.val = ((u.val : ℤ) + (P (Fin.last ℓ)).eval y).toNat := by
        rw [hzMod, ZMod.val_natCast_of_lt hzToLtM]
      have hzLtW : z.val < W₀ := by omega
      have hzZ : (z.val : ℤ) = (u.val : ℤ) + (P (Fin.last ℓ)).eval y := by
        rw [hzVal]; exact Int.toNat_of_nonneg (by omega)
      have hzInBox : a₀ + (z.val : ℤ) ∈ peelStepIbox P L := by
        change a₀ + (z.val : ℤ) ∈ Finset.Icc (-((C_P * L : ℕ) : ℤ)) (((C_P + 1) * L : ℕ) : ℤ)
        rw [hMulEq]; dsimp only [a₀]
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [eq_true hzLtW, eq_true hzInBox, and_self, ↓reduceIte]
      dsimp only [gY]
      refine congrArg (star (eC (R.eval (y : ℝ))) * ·) (Finset.prod_congr rfl fun i _ => congrArg star ?_)
      have hPiAbs : |(P i.castSucc).eval y| ≤ ((C_P * L : ℕ) : ℤ) := by
        rcases Finset.mem_Icc.mp hy with ⟨hy1, hyY⟩
        have h1 := abs_poly_eval_le (P i.castSucc) hY1 (hDegLe i.castSucc) (abs_le.mpr ⟨by omega, hyY⟩)
        have h2 : (polyL1Norm (P i.castSucc) : ℤ) ≤ (C_P : ℤ) := by
          exact_mod_cast polyL1Norm_le_polyL1Sum P i.castSucc
        have hLeq : (Y : ℤ) ^ (P (Fin.last ℓ)).natDegree = (L : ℤ) :=
          (Nat.cast_pow Y (P (Fin.last ℓ)).natDegree).symm
        rw [hLeq] at h1; rw [Nat.cast_mul]
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg L))
      have huLtW : u.val < W₀ := by omega
      have hfSSuppW : ∀ n : ℤ, n ∉ Finset.Icc a₀ (a₀ + (W₀ : ℤ) - 1) →
          peelStepFS P L x₀ f i.castSucc n = 0 := by
        intro n hn
        apply peelStepFS_box_supp P L x₀ f i.castSucc
        intro hMem; apply hn
        change n ∈ Finset.Icc (-((C_P * L : ℕ) : ℤ)) (((C_P + 1) * L : ℕ) : ℤ) at hMem
        rcases Finset.mem_Icc.mp hMem with ⟨hb1, hb2⟩
        rw [hMulEq] at hb2; rw [hW0Def]; dsimp only [a₀]
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hShiftZ : z + (((P i.castSucc).eval y - (P (Fin.last ℓ)).eval y : ℤ) : ZMod M) =
          (u.val : ZMod M) + (((P i.castSucc).eval y : ℤ) : ZMod M) := by
        rw [ZMod.natCast_zmod_val]; dsimp only [u]; push_cast; ring
      have hEvalPer := periodizeIcc_add_int (M := M) (a := a₀) (L := W₀) (B := C_P * L)
        hfSSuppW hPadU huLtW hPiAbs
      dsimp only [fSPer]; rw [hShiftZ, hEvalPer]
      congr 1; rw [hzZ]; ring
    · have hgY0 : gY y z = 0 := by
        dsimp only [gY]
        have hProd0 : ∏ i : Fin ℓ, star (fSPer i
            (z + (((P i.castSucc).eval y - (P (Fin.last ℓ)).eval y : ℤ) : ZMod M))) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin ℓ)) ?_
          have h0 : (⟨0, by omega⟩ : Fin ℓ).castSucc = (0 : Fin (ℓ + 1)) := rfl
          rw [h0, hP0, Polynomial.eval_zero, zero_sub]
          rw [hfSPer0_supp u huIn, star_zero]
        rw [hProd0, mul_zero]
      rw [hgY0]
      split_ifs with hCond
      · rcases hCond with ⟨hzLtW, _⟩
        have hProd0 : ∏ i : Fin ℓ, star (peelStepFS P L x₀ f i.castSucc
            (a₀ + (z.val : ℤ) + (P i.castSucc).eval y - (P (Fin.last ℓ)).eval y)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin ℓ)) ?_
          have h0 : (⟨0, by omega⟩ : Fin ℓ).castSucc = (0 : Fin (ℓ + 1)) := rfl
          rw [h0, hP0, Polynomial.eval_zero, add_zero]
          have hNot1L : a₀ + (z.val : ℤ) - (P (Fin.last ℓ)).eval y ∉ Finset.Icc (1 : ℤ) (L : ℤ) := by
            intro hMem; apply huIn
            rcases Finset.mem_Icc.mp hMem with ⟨h1, h2⟩
            have hMulEq : (C_P + 1) * L = C_P * L + L := by ring
            have hValZ : (z.val : ℤ) - (P (Fin.last ℓ)).eval y =
                ((C_P * L : ℕ) : ℤ) + (a₀ + (z.val : ℤ) - (P (Fin.last ℓ)).eval y) := by
              dsimp only [a₀]; ring
            have huEq : u = ((((z.val : ℤ) - (P (Fin.last ℓ)).eval y).toNat : ℕ) : ZMod M) := by
              have hTo : ((((z.val : ℤ) - (P (Fin.last ℓ)).eval y).toNat : ℕ) : ℤ) =
                  (z.val : ℤ) - (P (Fin.last ℓ)).eval y := Int.toNat_of_nonneg (by omega)
              have hCast : ((((z.val : ℤ) - (P (Fin.last ℓ)).eval y).toNat : ℕ) : ZMod M) =
                  (((z.val : ℤ) - (P (Fin.last ℓ)).eval y : ℤ) : ZMod M) := by rw [← hTo]; push_cast; rfl
              rw [hCast]; push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [u]; push_cast; ring
            have huLtM : ((z.val : ℤ) - (P (Fin.last ℓ)).eval y).toNat < M := by omega
            rw [huEq, ZMod.val_natCast_of_lt huLtM]; omega
          rw [peelStepFS_zero_supp P L x₀ f hNot1L, star_zero]
        rw [hProd0, mul_zero]
      · rfl
  dsimp only [periodizeIcc, peelStepFDual]
  simp only [↓reduceIte]
  by_cases hzW : z.val < W₀
  · simp only [eq_true hzW, ↓reduceIte]
    dsimp only [peelStepDual]
    by_cases hzBox : a₀ + (z.val : ℤ) ∈ peelStepIbox P L
    · simp only [eq_true hzBox, ↓reduceIte, Complex.star_def, map_mul, map_sum, map_prod]
      rw [Complex.conj_ofReal]
      refine congrArg ((((Y : ℝ)⁻¹ : ℝ) : ℂ) * ·) (Finset.sum_congr rfl fun y hy => ?_)
      rw [← hEachY y hy]
      simp only [eq_true hzW, eq_true hzBox, and_self, ↓reduceIte, Complex.star_def]
    · simp only [eq_false hzBox, ↓reduceIte, star_zero]
      symm; rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [← hEachY y hy]; simp only [eq_false hzBox, and_false, ↓reduceIte]
  · simp only [eq_false hzW, ↓reduceIte]
    symm; rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [← hEachY y hy]; simp only [eq_false hzW, false_and, ↓reduceIte]

private lemma peel_step_omega_card {M L : ℕ} [NeZero M] {C₀ B₀ c_dn B_dn C_M1 ε : ℝ} {lc : ℤ}
    (hL1 : 1 ≤ L) (hC₀1 : 1 ≤ C₀) (hB₀1 : 1 ≤ B₀) (hcdn0 : 0 < c_dn) (hcdn1 : c_dn ≤ 1)
    (hBdn1 : 1 ≤ B_dn) (hCM1_ge2 : (2 : ℝ) ≤ C_M1) (hML_le : (M : ℝ) ≤ C_M1 * (L : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlc : lc ≠ 0) :
    let η_w : ℝ := c_dn * (ε / C_M1) ^ B_dn
    let Q_max : ℕ := ⌈C₀ * η_w ^ (-B₀)⌉₊
    let δ_max : ℝ := C₀ * η_w ^ (-B₀) / (L : ℝ)
    let K_w : ℝ := c_dn⁻¹ * C_M1 ^ B_dn
    let K_q : ℝ := C₀ * K_w ^ B₀ + 1
    let C_w : ℝ := 16 * K_q * (C_M1 * K_q + K_q * (lc.natAbs : ℝ) + 1)
    let B_w : ℝ := 2 * B_dn * B₀
    ((weylFreqSet M (-lc) 0 Q_max δ_max).card : ℝ) ≤ C_w * ε ^ (-B_w) := by
  intro η_w Q_max δ_max K_w K_q C_w B_w
  have hLPos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hKw1 : 1 ≤ K_w := one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hcdn0).mpr hcdn1)
    (Real.one_le_rpow (by linarith) (by linarith))
  have hKq1 : 1 ≤ K_q := by
    have h1 : 1 ≤ C₀ * K_w ^ B₀ :=
      one_le_mul_of_one_le_of_one_le hC₀1 (Real.one_le_rpow hKw1 (show (0 : ℝ) ≤ B₀ by linarith))
    dsimp [K_q]; linarith
  have hηw0 : 0 < η_w := by dsimp [η_w]; positivity
  have hQ1 : 1 ≤ Q_max := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hCard := card_weylFreqSet_le M (neg_ne_zero.mpr hlc) 0 hQ1 (by dsimp [δ_max]; positivity : 0 ≤ δ_max)
  rw [Int.natAbs_neg] at hCard
  have hηwNeg : η_w ^ (-B₀) = K_w ^ B₀ * ε ^ (-(B_dn * B₀)) := by
    have hEq : η_w = K_w⁻¹ * ε ^ B_dn := by
      dsimp [η_w, K_w]
      rw [Real.div_rpow hε0.le (by linarith), mul_inv, inv_inv]; ring
    rw [hEq, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by linarith),
      Real.rpow_neg (by linarith), inv_inv, ← Real.rpow_mul hε0.le]
    congr 2; ring
  have hεNeg1 : 1 ≤ ε ^ (-(B_dn * B₀)) := by
    rw [Real.rpow_neg hε0.le, one_le_inv₀ (Real.rpow_pos_of_pos hε0 _)]
    exact Real.rpow_le_one hε0.le hε1 (by positivity)
  have hQLe : (Q_max : ℝ) ≤ K_q * ε ^ (-(B_dn * B₀)) := by
    have h1 : (Q_max : ℝ) ≤ C₀ * η_w ^ (-B₀) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    rw [hηwNeg] at h1; dsimp [K_q]; nlinarith
  have hMδLe : (M : ℝ) * δ_max ≤ C_M1 * K_q * ε ^ (-(B_dn * B₀)) := by
    dsimp [δ_max]
    have h1 : (M : ℝ) * (C₀ * η_w ^ (-B₀) / (L : ℝ)) ≤ C_M1 * (C₀ * η_w ^ (-B₀)) := by
      have hEq : C_M1 * (C₀ * η_w ^ (-B₀)) = (C_M1 * (L : ℝ)) * (C₀ * η_w ^ (-B₀) / (L : ℝ)) := by
        field_simp [hLPos.ne']
      rw [hEq]; exact mul_le_mul_of_nonneg_right hML_le (by positivity)
    refine h1.trans ?_
    rw [hηwNeg]
    have hC0Le : C₀ * K_w ^ B₀ ≤ K_q := by dsimp [K_q]; linarith
    calc
      C_M1 * (C₀ * (K_w ^ B₀ * ε ^ (-(B_dn * B₀))))
          = C_M1 * (C₀ * K_w ^ B₀) * ε ^ (-(B_dn * B₀)) := by ring
      _ ≤ C_M1 * K_q * ε ^ (-(B_dn * B₀)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC0Le (by linarith)) (by positivity)
  have hInner : (M : ℝ) * δ_max + (Q_max : ℝ) * (lc.natAbs : ℝ) + 1 ≤
      (C_M1 * K_q + K_q * (lc.natAbs : ℝ) + 1) * ε ^ (-(B_dn * B₀)) := by
    have h2 := mul_le_mul_of_nonneg_right hQLe (Nat.cast_nonneg lc.natAbs)
    linarith
  have hDrop1 : 16 * (Q_max : ℝ) * ((M : ℝ) * δ_max + (Q_max : ℝ) * (lc.natAbs : ℝ)) ≤
      16 * (Q_max : ℝ) * ((M : ℝ) * δ_max + (Q_max : ℝ) * (lc.natAbs : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hA_nn : (0 : ℝ) ≤ (M : ℝ) * δ_max + (Q_max : ℝ) * (lc.natAbs : ℝ) + 1 := by
    have h0 : 0 ≤ (M : ℝ) * δ_max := by dsimp [δ_max]; positivity
    have h1 : 0 ≤ (Q_max : ℝ) * (lc.natAbs : ℝ) := by positivity
    linarith
  have hB_nn : (0 : ℝ) ≤ 16 * (K_q * ε ^ (-(B_dn * B₀))) := by
    have h1 : 0 ≤ ε ^ (-(B_dn * B₀)) := Real.rpow_nonneg hε0.le _
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K_q) h1]
  have hProd : 16 * (Q_max : ℝ) * ((M : ℝ) * δ_max + (Q_max : ℝ) * (lc.natAbs : ℝ) + 1) ≤
      C_w * ε ^ (-B_w) := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hQLe (by norm_num : (0 : ℝ) ≤ 16)) hInner hA_nn hB_nn
    refine h1.trans_eq ?_
    have hP2 : ε ^ (-(B_dn * B₀)) * ε ^ (-(B_dn * B₀)) = ε ^ (-B_w) := by
      rw [← Real.rpow_add hε0]; congr 1; dsimp [B_w]; ring
    calc
      16 * (K_q * ε ^ (-(B_dn * B₀))) *
          ((C_M1 * K_q + K_q * (lc.natAbs : ℝ) + 1) * ε ^ (-(B_dn * B₀)))
          = C_w * (ε ^ (-(B_dn * B₀)) * ε ^ (-(B_dn * B₀))) := by dsimp [C_w]; ring
      _ = C_w * ε ^ (-B_w) := by rw [hP2]
  exact hCard.trans (hDrop1.trans hProd)

private lemma peel_step_hat_match {ℓ₀ Y L M C_P r : ℕ} [NeZero M]
    (hℓ₀ : 1 ≤ ℓ₀) (hY1 : 1 ≤ Y) (_hL1 : 1 ≤ L) (hr1 : 1 ≤ r)
    (hMLt : (C_P + 1) * L < M)
    {P : Fin ((ℓ₀ + 1) + 1) → Polynomial ℤ} (hP0 : P 0 = 0)
    (R : Polynomial ℝ) (fSPer : Fin (ℓ₀ + 1) → ZMod M → ℂ)
    (hfSPer0 : ∀ u : ZMod M, ¬ (C_P * L + 1 ≤ u.val ∧ u.val ≤ (C_P + 1) * L) →
      fSPer ⟨0, by omega⟩ u = 0)
    (kVec : Fin r → ZMod M) (a : ZMod M) :
    let ℓ : ℕ := ℓ₀ + 1
    let gY : ℤ → ZMod M → ℂ := fun y z =>
      star (eC (R.eval (y : ℝ))) *
        ∏ i : Fin ℓ, star (fSPer i (z + (((P i.castSucc).eval y - (P (Fin.last ℓ)).eval y : ℤ) : ZMod M)))
    let H_i : Fin ℓ → ZMod M → ℂ := fun i => zDelta kVec (fun z => star (fSPer i z))
    let P_lo : Fin (ℓ₀ + 1) → Polynomial ℤ := fun i => P i.castSucc
    let hLo : Fin (ℓ₀ + 1) → ℤ → ℂ := fun i n =>
      if i = 0 then
        if n ∈ Finset.Icc (1 : ℤ) (L : ℤ) then
          H_i ⟨0, by omega⟩ (((C_P * L : ℕ) : ZMod M) + (n : ZMod M)) *
            zChar M (-a) (((C_P * L : ℕ) : ZMod M) + (n : ZMod M))
        else 0
      else H_i i (((C_P * L : ℕ) : ZMod M) + (n : ZMod M))
    let R_neg : Polynomial ℝ := Polynomial.C (-((a.val : ℝ) / (M : ℝ))) * (P (Fin.last ℓ)).map (Int.castRingHom ℝ)
    ‖zHat M (fun z => ((((Finset.Icc (1 : ℤ) (Y : ℤ)).card : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), zDelta kVec (gY y) z) a‖ =
      ((M : ℝ) * (Y : ℝ))⁻¹ *
        ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R_neg.eval (y : ℝ)) *
          ∑ x ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∏ i : Fin (ℓ₀ + 1), hLo i (x + (P_lo i).eval y)‖ := by
  intro ℓ gY H_i P_lo hLo R_neg
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (NeZero.pos M)
  have hMulEq : (C_P + 1) * L = C_P * L + L := by ring
  have hYCard : ((Finset.Icc (1 : ℤ) (Y : ℤ)).card : ℝ) = (Y : ℝ) := by
    have : (Finset.Icc (1 : ℤ) (Y : ℤ)).card = Y := by rw [Int.card_Icc]; omega
    exact_mod_cast this
  have hHi0_supp : ∀ u : ZMod M, ¬ (C_P * L + 1 ≤ u.val ∧ u.val ≤ (C_P + 1) * L) →
      H_i ⟨0, by omega⟩ u = 0 := by
    intro u hu
    dsimp only [H_i]; unfold zDelta
    refine Finset.prod_eq_zero (Finset.mem_univ (fun _ : Fin r => false)) ?_
    have hw0 : Peluse.boolWeight (fun _ : Fin r => false) = 0 := by unfold Peluse.boolWeight; simp
    simp only [hw0, Peluse.conjPow_zero, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero]
    rw [hfSPer0 u hu, star_zero]
  have hDelY (y : ℤ) (z : ZMod M) :
      zDelta kVec (gY y) z =
        ∏ i : Fin ℓ, H_i i (z + (((P i.castSucc).eval y - (P (Fin.last ℓ)).eval y : ℤ) : ZMod M)) := by
    dsimp only [gY]
    rw [zDelta_const_mul hr1 kVec (by rw [norm_star, norm_eC]), zDelta_finset_prod]
    refine Finset.prod_congr rfl fun i _ => zDelta_translate kVec (fun w => star (fSPer i w)) _ z
  unfold zHat; rw [hYCard]
  have hSumEq :
      ∑ z : ZMod M, ((((Y : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), zDelta kVec (gY y) z) * zChar M (-a) z =
        (((Y : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R_neg.eval (y : ℝ)) *
          ∑ x ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∏ i : Fin (ℓ₀ + 1), hLo i (x + (P_lo i).eval y) := by
    have hStep1 :
        ∑ z : ZMod M, ((((Y : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), zDelta kVec (gY y) z) * zChar M (-a) z =
          (((Y : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
            ∑ z : ZMod M, zDelta kVec (gY y) z * zChar M (-a) z := by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
    rw [hStep1]; refine congrArg ((((Y : ℝ)⁻¹ : ℝ) : ℂ) * ·) (Finset.sum_congr rfl fun y _ => ?_)
    have hShiftU :
        ∑ z : ZMod M, zDelta kVec (gY y) z * zChar M (-a) z =
          zChar M (-a) (((P (Fin.last ℓ)).eval y : ℤ) : ZMod M) *
            ∑ u : ZMod M, (∏ i : Fin ℓ, H_i i (u + (((P i.castSucc).eval y : ℤ) : ZMod M))) * zChar M (-a) u := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun z _ => z - (((P (Fin.last ℓ)).eval y : ℤ) : ZMod M))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => sub_left_inj.mp h)
        (fun u _ => ⟨u + (((P (Fin.last ℓ)).eval y : ℤ) : ZMod M), Finset.mem_univ _, add_sub_cancel_right _ _⟩)
        (fun z _ => ?_)
      rw [hDelY y z]
      have hArg (i : Fin ℓ) :
          z + (((P i.castSucc).eval y - (P (Fin.last ℓ)).eval y : ℤ) : ZMod M) =
            z - (((P (Fin.last ℓ)).eval y : ℤ) : ZMod M) + (((P i.castSucc).eval y : ℤ) : ZMod M) := by
        push_cast; ring
      simp_rw [hArg]
      have hCh : zChar M (-a) z =
          zChar M (-a) (((P (Fin.last ℓ)).eval y : ℤ) : ZMod M) *
            zChar M (-a) (z - (((P (Fin.last ℓ)).eval y : ℤ) : ZMod M)) := by
        rw [← zChar_add_right]; congr 1; ring
      rw [hCh]; ring
    rw [hShiftU]
    have hPhaseEq : zChar M (-a) (((P (Fin.last ℓ)).eval y : ℤ) : ZMod M) = eC (R_neg.eval (y : ℝ)) := by
      rw [zChar_neg_left, zChar_intCast_right, ← eC_neg]
      congr 1; dsimp only [R_neg]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
        Polynomial.eval₂_at_intCast, Int.coe_castRingHom, Int.cast_id]
      ring
    rw [hPhaseEq]; refine congrArg (eC (R_neg.eval (y : ℝ)) * ·) ?_
    have hFilt :
        ∑ u : ZMod M, (∏ i : Fin ℓ, H_i i (u + (((P i.castSucc).eval y : ℤ) : ZMod M))) * zChar M (-a) u =
          ∑ u ∈ Finset.univ.filter (fun u : ZMod M => C_P * L + 1 ≤ u.val ∧ u.val ≤ (C_P + 1) * L),
            (∏ i : Fin ℓ, H_i i (u + (((P i.castSucc).eval y : ℤ) : ZMod M))) * zChar M (-a) u := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun u _ huNot => ?_).symm
      have h0 : ∏ i : Fin ℓ, H_i i (u + (((P i.castSucc).eval y : ℤ) : ZMod M)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin ℓ)) ?_
        have h0i : (⟨0, by omega⟩ : Fin ℓ).castSucc = (0 : Fin (ℓ + 1)) := rfl
        rw [h0i, hP0, Polynomial.eval_zero, Int.cast_zero, add_zero]
        exact hHi0_supp u fun h => huNot (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
      rw [h0, zero_mul]
    rw [hFilt]; symm
    refine Finset.sum_bij (fun x _ => (((C_P * L : ℕ) : ZMod M) + (x : ZMod M))) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
      have hTo : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
      have hCast : (((C_P * L : ℕ) : ZMod M) + (x : ZMod M)) = ((C_P * L + x.toNat : ℕ) : ZMod M) := by
        rw [← hTo]; push_cast; rfl
      have hLtM : C_P * L + x.toNat < M := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hCast, ZMod.val_natCast_of_lt hLtM]; constructor <;> omega
    · intro x₁ hx₁ x₂ hx₂ hEq
      rcases Finset.mem_Icc.mp hx₁ with ⟨h1a, h1b⟩
      rcases Finset.mem_Icc.mp hx₂ with ⟨h2a, h2b⟩
      have hC1 : (((C_P * L : ℕ) : ZMod M) + (x₁ : ZMod M)) = ((C_P * L + x₁.toNat : ℕ) : ZMod M) := by
        rw [← Int.toNat_of_nonneg (by omega : 0 ≤ x₁)]; push_cast; rfl
      have hC2 : (((C_P * L : ℕ) : ZMod M) + (x₂ : ZMod M)) = ((C_P * L + x₂.toNat : ℕ) : ZMod M) := by
        rw [← Int.toNat_of_nonneg (by omega : 0 ≤ x₂)]; push_cast; rfl
      have hLt1 : C_P * L + x₁.toNat < M := by omega
      have hLt2 : C_P * L + x₂.toNat < M := by omega
      rw [hC1, hC2] at hEq
      have hVal := congrArg ZMod.val hEq
      rw [ZMod.val_natCast_of_lt hLt1, ZMod.val_natCast_of_lt hLt2] at hVal; omega
    · intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨h1, h2⟩
      refine ⟨((u.val - C_P * L : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hEqN : (((C_P * L : ℕ) : ZMod M) + (((u.val - C_P * L : ℕ) : ℤ) : ZMod M)) = (u.val : ZMod M) := by
        rw [Int.cast_natCast, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]
      rw [hEqN, ZMod.natCast_zmod_val]
    · intro x hx
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (ℓ₀ + 1)))]
      conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin ℓ))]
      have hHead : hLo 0 (x + (P_lo 0).eval y) =
          H_i ⟨0, by omega⟩ ((((C_P * L : ℕ) : ZMod M) + (x : ZMod M)) +
            (((P (⟨0, by omega⟩ : Fin ℓ).castSucc).eval y : ℤ) : ZMod M)) *
            zChar M (-a) (((C_P * L : ℕ) : ZMod M) + (x : ZMod M)) := by
        have h0i : (⟨0, by omega⟩ : Fin ℓ).castSucc = (0 : Fin (ℓ + 1)) := rfl
        have h0cs : (0 : Fin (ℓ₀ + 1)).castSucc = (0 : Fin (ℓ + 1)) := rfl
        dsimp only [hLo, P_lo]
        simp only [↓reduceIte, h0i, h0cs, hP0, Polynomial.eval_zero, add_zero, Int.cast_zero, eq_true hx]
      rw [hHead, mul_right_comm]
      refine congrArg (· * zChar M (-a) (((C_P * L : ℕ) : ZMod M) + (x : ZMod M))) ?_
      refine congrArg (H_i ⟨0, by omega⟩ _ * ·) (Finset.prod_congr rfl fun i hi => ?_)
      have hiNe : i ≠ 0 := (Finset.mem_erase.mp hi).1
      dsimp only [hLo, P_lo]; simp only [eq_false hiNe, ↓reduceIte]; push_cast; ring_nf
  rw [hSumEq, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private lemma peel_step_unfold_hat {ℓ Y M : ℕ} [NeZero M] (hℓ : 1 ≤ ℓ) (hY1 : 1 ≤ Y)
    {P : Fin (ℓ + 1) → Polynomial ℤ} (hP0 : P 0 = 0)
    (hDegLe : ∀ i : Fin (ℓ + 1), (P i).natDegree ≤ (P (Fin.last ℓ)).natDegree)
    (R : Polynomial ℝ) (x₀ : ℤ) (f : Fin (ℓ + 1) → ℤ → ℂ) (a : ZMod M)
    (hW0M : (2 * polyL1Sum P + 2) * (Y ^ (P (Fin.last ℓ)).natDegree) < M) :
    let L : ℕ := Y ^ (P (Fin.last ℓ)).natDegree
    let C_P : ℕ := polyL1Sum P
    let a₀ : ℤ := -((C_P * L : ℕ) : ℤ)
    let W₀ : ℕ := (2 * C_P + 2) * L
    let θ : ℝ := (a.val : ℝ) / (M : ℝ)
    ‖zHat M (periodizeIcc M a₀ W₀ (peelStepFDual P Y L R x₀ f (Fin.last ℓ))) a‖ =
      ((M : ℝ) * (Y : ℝ))⁻¹ *
        ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          eC (R.eval (y : ℝ) + θ * (((P (Fin.last ℓ)).eval y : ℤ) : ℝ)) *
            ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)),
              ∏ i : Fin ℓ, (if i.val = 0 then f 0 (x + (P i.castSucc).eval y) *
                eC (θ * ((x + (P i.castSucc).eval y : ℤ) : ℝ)) else f i.castSucc (x + (P i.castSucc).eval y))‖ := by
  intro L C_P a₀ W₀ θ
  have hL1 : 1 ≤ L := Nat.one_le_pow _ Y hY1
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (NeZero.pos M)
  have hW0Def : W₀ = 2 * (C_P * L) + 2 * L := by dsimp [W₀]; ring
  have hMulEq : (C_P + 1) * L = C_P * L + L := by ring
  rw [← norm_star]
  have hStarHat :
      star (zHat M (periodizeIcc M a₀ W₀ (peelStepFDual P Y L R x₀ f (Fin.last ℓ))) a) =
        ((((M : ℝ) * (Y : ℝ))⁻¹ : ℝ) : ℂ) *
          eC (θ * (((C_P * L : ℕ) : ℝ) - (x₀ : ℝ))) *
          ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
            eC (R.eval (y : ℝ) + θ * (((P (Fin.last ℓ)).eval y : ℤ) : ℝ)) *
              ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)),
                ∏ i : Fin ℓ, (if i.val = 0 then f 0 (x + (P i.castSucc).eval y) *
                  eC (θ * ((x + (P i.castSucc).eval y : ℤ) : ℝ)) else f i.castSucc (x + (P i.castSucc).eval y)) := by
    have hConj := zHat_conj M (periodizeIcc M a₀ W₀ (peelStepFDual P Y L R x₀ f (Fin.last ℓ))) (-a)
    rw [neg_neg] at hConj
    rw [← hConj]
    unfold zHat
    simp_rw [neg_neg]
    have hDualPer : ∀ z : ZMod M,
        star (periodizeIcc M a₀ W₀ (peelStepFDual P Y L R x₀ f (Fin.last ℓ)) z) =
          periodizeIcc M a₀ W₀ (peelStepDual P Y L R x₀ f) z := fun z => by
      dsimp only [periodizeIcc, peelStepFDual]; simp only [↓reduceIte]; split_ifs <;> simp
    simp_rw [hDualPer]
    have hW0M' : W₀ < M := hW0M
    have hIboxEq : peelStepIbox P L = Finset.Icc (-((C_P * L : ℕ) : ℤ)) (((C_P + 1) * L : ℕ) : ℤ) := rfl
    have hZtoIbox :
        ∑ z : ZMod M, periodizeIcc M a₀ W₀ (peelStepDual P Y L R x₀ f) z * zChar M a z =
          eC (θ * ((C_P * L : ℕ) : ℝ)) *
            ∑ n ∈ peelStepIbox P L, peelStepDual P Y L R x₀ f n * eC (θ * (n : ℝ)) := by
      have hFilt :
          ∑ z : ZMod M, periodizeIcc M a₀ W₀ (peelStepDual P Y L R x₀ f) z * zChar M a z =
            ∑ z ∈ Finset.univ.filter (fun z : ZMod M => z.val < W₀ ∧ a₀ + (z.val : ℤ) ∈ peelStepIbox P L),
              peelStepDual P Y L R x₀ f (a₀ + (z.val : ℤ)) * zChar M a z := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun z : ZMod M => z.val < W₀ ∧ a₀ + (z.val : ℤ) ∈ peelStepIbox P L) Finset.univ)]
        · refine Finset.sum_congr rfl fun z hz => ?_
          have hW := (Finset.mem_filter.mp hz).2.1
          dsimp only [periodizeIcc]; simp only [eq_true hW, ↓reduceIte]
        · intro z _ hzNot
          dsimp only [periodizeIcc]; split_ifs with hlt
          · have hNotBox : a₀ + (z.val : ℤ) ∉ peelStepIbox P L := fun h =>
              hzNot (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hlt, h⟩)
            rw [peelStepDual_supp P Y L R x₀ f hNotBox, zero_mul]
          · rw [zero_mul]
      rw [hFilt, Finset.mul_sum]; symm
      refine Finset.sum_bij (fun n _ => (((n - a₀).toNat : ℕ) : ZMod M)) ?_ ?_ ?_ ?_
      · intro n hn
        have hn' := hn; rw [hIboxEq, hMulEq] at hn'
        rcases Finset.mem_Icc.mp hn' with ⟨h1, h2⟩
        have hTo : ((n - a₀).toNat : ℤ) = n - a₀ := Int.toNat_of_nonneg (by dsimp only [a₀] at *; omega)
        have hLtW : (n - a₀).toNat < W₀ := by rw [hW0Def]; dsimp only [a₀] at *; omega
        have hLtM : (n - a₀).toNat < M := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [ZMod.val_natCast_of_lt hLtM]; exact hLtW
        · rw [ZMod.val_natCast_of_lt hLtM, hTo, add_sub_cancel]; exact hn
      · intro n₁ hn₁ n₂ hn₂ hEq
        rw [hIboxEq, hMulEq] at hn₁ hn₂
        rcases Finset.mem_Icc.mp hn₁ with ⟨h1a, h1b⟩
        rcases Finset.mem_Icc.mp hn₂ with ⟨h2a, h2b⟩
        have hLt1W : (n₁ - a₀).toNat < W₀ := by rw [hW0Def]; dsimp only [a₀] at *; omega
        have hLt2W : (n₂ - a₀).toNat < W₀ := by rw [hW0Def]; dsimp only [a₀] at *; omega
        have hLt1 : (n₁ - a₀).toNat < M := by omega
        have hLt2 : (n₂ - a₀).toNat < M := by omega
        have hVal := congrArg ZMod.val hEq
        rw [ZMod.val_natCast_of_lt hLt1, ZMod.val_natCast_of_lt hLt2] at hVal
        dsimp only [a₀] at h1a h2a hVal; omega
      · intro z hz
        rcases (Finset.mem_filter.mp hz).2 with ⟨_, hBox⟩
        refine ⟨a₀ + (z.val : ℤ), hBox, ?_⟩
        have hEqN : (a₀ + (z.val : ℤ) - a₀).toNat = z.val := by omega
        rw [hEqN, ZMod.natCast_zmod_val]
      · intro n hn
        rw [hIboxEq, hMulEq] at hn
        rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
        have hTo : ((n - a₀).toNat : ℤ) = n - a₀ := Int.toNat_of_nonneg (by dsimp only [a₀] at *; omega)
        have hLtW : (n - a₀).toNat < W₀ := by rw [hW0Def]; dsimp only [a₀] at *; omega
        have hLtM : (n - a₀).toNat < M := by omega
        have hVal : ((((n - a₀).toNat : ℕ) : ZMod M)).val = (n - a₀).toNat := ZMod.val_natCast_of_lt hLtM
        have hArg : a₀ + (((((n - a₀).toNat : ℕ) : ZMod M)).val : ℤ) = n := by rw [hVal, hTo]; ring
        rw [hArg]
        have hCh : zChar M a (((n - a₀).toNat : ℕ) : ZMod M) = eC (θ * ((C_P * L : ℕ) : ℝ)) * eC (θ * (n : ℝ)) := by
          unfold zChar; rw [hVal, ← eC_add]; congr 1
          dsimp only [θ]
          rw [Nat.cast_mul, show (((n - a₀).toNat : ℕ) : ℝ) = (n : ℝ) - (a₀ : ℝ) by exact_mod_cast hTo]
          dsimp only [a₀]; push_cast; ring
        rw [hCh]; ring
    rw [hZtoIbox]
    have hPair := peel_step_dual_pairing hℓ hY1 hP0 hDegLe R x₀ f (fun n => eC (θ * (n : ℝ)))
    have hYne : (Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hInvPair : ∑ n ∈ peelStepIbox P L, peelStepDual P Y L R x₀ f n * eC (θ * (n : ℝ)) =
        (((Y : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
          ∑ x' ∈ Finset.Icc (1 : ℤ) (L : ℤ),
            (∏ i : Fin ℓ, peelStepFS P L x₀ f i.castSucc (x' + (P i.castSucc).eval y)) *
              eC (θ * ((x' + (P (Fin.last ℓ)).eval y : ℤ) : ℝ)) := by
      rw [hPair, ← mul_assoc]
      have h1 : (((Y : ℝ)⁻¹ : ℝ) : ℂ) * (Y : ℂ) = 1 := by
        rw [Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ hYne]
      rw [h1, one_mul]
    rw [hInvPair]
    have hShiftBack :
        eC (θ * ((C_P * L : ℕ) : ℝ)) *
            (∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
              ∑ x' ∈ Finset.Icc (1 : ℤ) (L : ℤ),
                (∏ i : Fin ℓ, peelStepFS P L x₀ f i.castSucc (x' + (P i.castSucc).eval y)) *
                  eC (θ * ((x' + (P (Fin.last ℓ)).eval y : ℤ) : ℝ))) =
          eC (θ * (((C_P * L : ℕ) : ℝ) - (x₀ : ℝ))) *
            ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ) + θ * (((P (Fin.last ℓ)).eval y : ℤ) : ℝ)) *
              ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)),
                ∏ i : Fin ℓ, (if i.val = 0 then f 0 (x + (P i.castSucc).eval y) *
                  eC (θ * ((x + (P i.castSucc).eval y : ℤ) : ℝ)) else f i.castSucc (x + (P i.castSucc).eval y)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [eC_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun x' _ => x₀ + x') ?_ ?_ ?_ ?_
      · intro x' hx'; rcases Finset.mem_Icc.mp hx' with ⟨a1, a2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ h; omega
      · intro x hx; rcases Finset.mem_Icc.mp hx with ⟨a1, a2⟩
        exact ⟨x - x₀, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
      · intro x' hx'
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin ℓ))]
        conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin ℓ))]
        have h0i : (⟨0, by omega⟩ : Fin ℓ).castSucc = (0 : Fin (ℓ + 1)) := rfl
        have hTailEq :
            ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
                peelStepFS P L x₀ f i.castSucc (x' + (P i.castSucc).eval y) =
              ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
                if i.val = 0 then f 0 (x₀ + x' + (P i.castSucc).eval y) *
                  eC (θ * ((x₀ + x' + (P i.castSucc).eval y : ℤ) : ℝ))
                else f i.castSucc (x₀ + x' + (P i.castSucc).eval y) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hiNe : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
          have hiValNe : i.val ≠ 0 := fun h => hiNe (Fin.ext h)
          have hiCsNe : i.castSucc ≠ (0 : Fin (ℓ + 1)) := fun h => hiValNe (congrArg Fin.val h)
          have hIn : x' + (P i.castSucc).eval y ∈ peelStepIbox P L :=
            eval_in_support_box hY1 hDegLe hx' hy i.castSucc
          dsimp only [peelStepFS]
          simp only [eq_false hiCsNe, eq_false hiValNe, ↓reduceIte]
          split_ifs; congr 1; ring
        rw [hTailEq]
        have hF0Eq : peelStepFS P L x₀ f (⟨0, by omega⟩ : Fin ℓ).castSucc
            (x' + (P (⟨0, by omega⟩ : Fin ℓ).castSucc).eval y) = f 0 (x₀ + x') := by
          rw [h0i, hP0, Polynomial.eval_zero, add_zero]
          dsimp only [peelStepFS]; simp only [↓reduceIte, eq_true hx']
        rw [hF0Eq]
        simp only [↓reduceIte, h0i, hP0, Polynomial.eval_zero, add_zero]
        have hPhaseSplit :
            eC (θ * ((C_P * L : ℕ) : ℝ)) * eC (θ * ((x' + (P (Fin.last ℓ)).eval y : ℤ) : ℝ)) =
              eC (θ * (((C_P * L : ℕ) : ℝ) - (x₀ : ℝ))) * eC (θ * (((P (Fin.last ℓ)).eval y : ℤ) : ℝ)) *
                eC (θ * ((x₀ + x' : ℤ) : ℝ)) := by
          rw [← eC_add, ← eC_add, ← eC_add]; congr 1; push_cast; ring
        calc
          eC (θ * ((C_P * L : ℕ) : ℝ)) * (eC (R.eval (y : ℝ)) *
              (f 0 (x₀ + x') * (∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
                if i.val = 0 then f 0 (x₀ + x' + (P i.castSucc).eval y) *
                  eC (θ * ((x₀ + x' + (P i.castSucc).eval y : ℤ) : ℝ))
                else f i.castSucc (x₀ + x' + (P i.castSucc).eval y)) *
                eC (θ * ((x' + (P (Fin.last ℓ)).eval y : ℤ) : ℝ))))
              = (eC (θ * ((C_P * L : ℕ) : ℝ)) * eC (θ * ((x' + (P (Fin.last ℓ)).eval y : ℤ) : ℝ))) *
                  (eC (R.eval (y : ℝ)) * f 0 (x₀ + x') *
                    ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
                      if i.val = 0 then f 0 (x₀ + x' + (P i.castSucc).eval y) *
                        eC (θ * ((x₀ + x' + (P i.castSucc).eval y : ℤ) : ℝ))
                      else f i.castSucc (x₀ + x' + (P i.castSucc).eval y)) := by ring
          _ = _ := by rw [hPhaseSplit]; ring
    calc
      (((M : ℝ)⁻¹ : ℝ) : ℂ) * (eC (θ * ((C_P * L : ℕ) : ℝ)) *
          ((((Y : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
            ∑ x' ∈ Finset.Icc (1 : ℤ) (L : ℤ),
              (∏ i : Fin ℓ, peelStepFS P L x₀ f i.castSucc (x' + (P i.castSucc).eval y)) *
                eC (θ * ((x' + (P (Fin.last ℓ)).eval y : ℤ) : ℝ))))
          = ((((M : ℝ) * (Y : ℝ))⁻¹ : ℝ) : ℂ) *
              (eC (θ * ((C_P * L : ℕ) : ℝ)) * ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
                ∑ x' ∈ Finset.Icc (1 : ℤ) (L : ℤ),
                  (∏ i : Fin ℓ, peelStepFS P L x₀ f i.castSucc (x' + (P i.castSucc).eval y)) *
                    eC (θ * ((x' + (P (Fin.last ℓ)).eval y : ℤ) : ℝ))) := by
              rw [mul_inv, Complex.ofReal_mul]; ring
      _ = _ := by rw [hShiftBack, mul_assoc]
  rw [hStarHat, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), norm_eC, mul_one]

/-! ### 6B. Descent Tail Verification Helper and Inductive Step `E_{ℓ+1}` -/

private lemma peel_step_descent_tails {ℓ₀ D_max Y M C_P : ℕ} [NeZero M]
    (hℓ₀ : 1 ≤ ℓ₀) (hY1 : 1 ≤ Y)
    {P : Fin ((ℓ₀ + 1) + 1) → Polynomial ℤ}
    (hP0 : P 0 = 0)
    (hDegTopPos : 1 ≤ (P (Fin.last (ℓ₀ + 1))).natDegree)
    (hDegMax : (P (Fin.last (ℓ₀ + 1))).natDegree ≤ D_max)
    (hPloMono : ∀ i j : Fin (ℓ₀ + 1), i < j → (P i.castSucc).natDegree < (P j.castSucc).natDegree)
    (hPloDegLt : (P (Fin.last ℓ₀).castSucc).natDegree < (P (Fin.last (ℓ₀ + 1))).natDegree)
    (hLcNe : (P (Fin.last (ℓ₀ + 1))).leadingCoeff ≠ 0)
    {C₀ B₀ c_dn B_dn c₀_dn C_M1 : ℝ}
    (hC₀1 : 1 ≤ C₀) (hB₀1 : 1 ≤ B₀) (hcdn0 : 0 < c_dn) (hcdn1 : c_dn ≤ 1)
    (hBdn1 : 1 ≤ B_dn) (hc₀dn0 : 0 < c₀_dn) (hCM1_ge2 : (2 : ℝ) ≤ C_M1)
    (hML_le : (M : ℝ) ≤ C_M1 * ((Y ^ (P (Fin.last (ℓ₀ + 1))).natDegree : ℕ) : ℝ))
    (hLM_le : ((Y ^ (P (Fin.last (ℓ₀ + 1))).natDegree : ℕ) : ℝ) ≤ (M : ℝ))
    (hCP1L : (C_P + 1) * (Y ^ (P (Fin.last (ℓ₀ + 1))).natDegree) < M)
    (hWeyl : ∀ (N : ℕ), 1 ≤ N → ∀ (γ : ℝ), 0 < γ → γ ≤ 1 → ∀ (a : ℕ → ℝ),
      γ * (N : ℝ) ≤ ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        eC (∑ i ∈ Finset.range (D_max + 1), a i * (n : ℝ) ^ i)‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C₀ * γ ^ (-B₀) ∧
        ∀ i ∈ Finset.Icc 1 D_max, Peluse.distInt ((q : ℝ) * a i) ≤ C₀ * γ ^ (-B₀) / (N : ℝ) ^ i)
    (hDownY : ∀ (L_big : ℕ), Y ^ (P (Fin.last ℓ₀).castSucc).natDegree ≤ L_big →
      ∀ (R : Polynomial ℝ), R.natDegree ≤ D_max →
      ∀ (x₀ : ℤ) (f : Fin (ℓ₀ + 1) → ℤ → ℂ) (ρ : ℝ),
        0 < ρ → ρ ≤ 1 → (∀ i n, ‖f i n‖ ≤ 1) →
        (∀ n : ℤ, n ∉ Finset.Icc (x₀ + 1) (x₀ + (L_big : ℤ)) → f 0 n = 0) →
        ρ * ((L_big : ℝ) * (Y : ℝ)) ≤
          ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
            ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L_big : ℤ)), ∏ i : Fin (ℓ₀ + 1), f i (x + (P i.castSucc).eval y)‖ →
        ρ ≤ (Y : ℝ) ^ (-c₀_dn) ∨
          ∃ θ : Fin ℓ₀ → ℝ,
            c_dn * ρ ^ B_dn * (Y : ℝ) ≤
              ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
                eC (R.eval (y : ℝ) + ∑ i : Fin ℓ₀, θ i * (((P i.succ.castSucc).eval y : ℤ) : ℝ))‖)
    (R : Polynomial ℝ)
    (fSPer : Fin (ℓ₀ + 1) → ZMod M → ℂ)
    (hfSPer1 : ∀ i z, ‖fSPer i z‖ ≤ 1)
    (hfSPer0 : ∀ u : ZMod M,
      ¬ (C_P * (Y ^ (P (Fin.last (ℓ₀ + 1))).natDegree) + 1 ≤ u.val ∧
          u.val ≤ (C_P + 1) * (Y ^ (P (Fin.last (ℓ₀ + 1))).natDegree)) →
      fSPer ⟨0, by omega⟩ u = 0)
    {r : ℕ} (hr1 : 1 ≤ r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let ℓ : ℕ := ℓ₀ + 1
    let d_top : ℕ := (P (Fin.last ℓ)).natDegree
    let B_sm : ℝ := (d_top : ℝ) / c₀_dn
    let C_sm : ℝ := C_M1 * C_M1 ^ B_sm
    let K_w : ℝ := c_dn⁻¹ * C_M1 ^ B_dn
    let K_q : ℝ := C₀ * K_w ^ B₀ + 1
    let C_w : ℝ := 16 * K_q * (C_M1 * K_q + K_q * ((P (Fin.last ℓ)).leadingCoeff.natAbs : ℝ) + 1)
    let B_w : ℝ := 2 * B_dn * B₀
    let C_Ω : ℝ := max C_sm C_w
    let B_Ω : ℝ := max B_sm B_w
    let gY : ℤ → ZMod M → ℂ := fun y z =>
      star (eC (R.eval (y : ℝ))) *
        ∏ i : Fin ℓ, star (fSPer i (z + (((P i.castSucc).eval y - (P (Fin.last ℓ)).eval y : ℤ) : ZMod M)))
    ∃ Ω : Finset (ZMod M), (∀ b ∈ Ω, -b ∈ Ω) ∧
      (Ω.card : ℝ) ≤ C_Ω * ε ^ (-B_Ω) ∧
      ∀ (kVec : Fin r → ZMod M) (a : ZMod M), a ∉ Ω →
        ‖zHat M (fun z => ((((Finset.Icc (1 : ℤ) (Y : ℤ)).card : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), zDelta kVec (gY y) z) a‖ ≤ ε := by
  intro ℓ d_top B_sm C_sm K_w K_q C_w B_w C_Ω B_Ω gY
  let L : ℕ := Y ^ d_top
  have hL1 : 1 ≤ L := Nat.one_le_pow d_top Y hY1
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hLPos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (NeZero.pos M)
  have hBsm_pos : 0 < B_sm := by dsimp [B_sm]; positivity
  have hCsm1 : 1 ≤ C_sm := one_le_mul_of_one_le_of_one_le (by linarith)
    (Real.one_le_rpow (by linarith) hBsm_pos.le)
  have hCΩ1 : 1 ≤ C_Ω := le_trans hCsm1 (le_max_left _ _)
  let ε₁ : ℝ := ε / C_M1
  have hε₁0 : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hε₁1 : ε₁ ≤ 1 := by dsimp [ε₁]; rw [div_le_one (by linarith)]; linarith
  by_cases hSmallEps : ε₁ ≤ (Y : ℝ) ^ (-c₀_dn)
  · refine ⟨Finset.univ, fun _ _ => Finset.mem_univ _, ?_, fun _ a ha => absurd (Finset.mem_univ a) ha⟩
    have hYPow : (Y : ℝ) ^ c₀_dn ≤ C_M1 * ε⁻¹ := by
      rw [Real.rpow_neg hYPos.le] at hSmallEps
      have h1 := (inv_le_inv₀ (inv_pos.mpr (Real.rpow_pos_of_pos hYPos c₀_dn)) hε₁0).mpr hSmallEps
      rw [inv_inv] at h1
      refine h1.trans_eq ?_; dsimp [ε₁]; field_simp [hε0.ne', (show C_M1 ≠ 0 by linarith)]
    have hLBound : (L : ℝ) ≤ C_M1 ^ B_sm * ε ^ (-B_sm) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hYPos.le c₀_dn) hYPow hBsm_pos.le
      rw [← Real.rpow_mul hYPos.le,
        show c₀_dn * B_sm = (d_top : ℝ) by dsimp [B_sm]; field_simp [hc₀dn0.ne'],
        Real.rpow_natCast, Real.mul_rpow (by linarith) (by positivity),
        Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le] at h1
      have hLeq : (Y : ℝ) ^ d_top = (L : ℝ) := (Nat.cast_pow Y d_top).symm
      rwa [hLeq] at h1
    have hCardM : ((Finset.univ : Finset (ZMod M)).card : ℝ) = (M : ℝ) := by
      rw [Finset.card_univ, ZMod.card]
    rw [hCardM]
    calc
      (M : ℝ) ≤ C_M1 * (L : ℝ) := hML_le
      _ ≤ C_M1 * (C_M1 ^ B_sm * ε ^ (-B_sm)) := mul_le_mul_of_nonneg_left hLBound (by linarith)
      _ = C_sm * ε ^ (-B_sm) := by dsimp [C_sm]; ring
      _ ≤ C_Ω * ε ^ (-B_Ω) :=
            mul_le_mul (le_max_left _ _)
              (Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (neg_le_neg (le_max_left _ _)))
              (by positivity) (by linarith)
  · rw [not_le] at hSmallEps
    let η_w : ℝ := c_dn * ε₁ ^ B_dn
    have hηw0 : 0 < η_w := by dsimp [η_w]; positivity
    have hηw1 : η_w ≤ 1 :=
      (mul_le_mul hcdn1 (Real.rpow_le_one hε₁0.le hε₁1 (by linarith))
        (Real.rpow_nonneg hε₁0.le B_dn) zero_le_one).trans_eq (mul_one 1)
    let Q_max : ℕ := ⌈C₀ * η_w ^ (-B₀)⌉₊
    let δ_max : ℝ := C₀ * η_w ^ (-B₀) / (L : ℝ)
    let Ω : Finset (ZMod M) := weylFreqSet M (-(P (Fin.last ℓ)).leadingCoeff) 0 Q_max δ_max
    refine ⟨Ω, weylFreqSet_symm M _ Q_max δ_max, ?_, ?_⟩
    · have hCwBound := peel_step_omega_card (M := M) (L := L) hL1 hC₀1 hB₀1 hcdn0 hcdn1 hBdn1
        hCM1_ge2 hML_le hε0 hε1 hLcNe
      exact hCwBound.trans (mul_le_mul (le_max_right _ _)
        (Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (neg_le_neg (le_max_right _ _)))
        (by positivity) (by linarith))
    · intro kVec a haNot
      by_contra hGt
      rw [not_le] at hGt
      let H_i : Fin ℓ → ZMod M → ℂ := fun i => zDelta kVec (fun z => star (fSPer i z))
      have hHi1 : ∀ i z, ‖H_i i z‖ ≤ 1 := fun i z =>
        norm_zDelta_le_one kVec (fun w => by rw [norm_star]; exact hfSPer1 i w) z
      let hLo : Fin (ℓ₀ + 1) → ℤ → ℂ := fun i n =>
        if i = 0 then
          if n ∈ Finset.Icc (1 : ℤ) (L : ℤ) then
            H_i ⟨0, by omega⟩ (((C_P * L : ℕ) : ZMod M) + (n : ZMod M)) *
              zChar M (-a) (((C_P * L : ℕ) : ZMod M) + (n : ZMod M))
          else 0
        else H_i i (((C_P * L : ℕ) : ZMod M) + (n : ZMod M))
      have hhLo1 : ∀ i n, ‖hLo i n‖ ≤ 1 := fun i n => by
        dsimp only [hLo]; split_ifs
        · rw [norm_mul, norm_zChar, mul_one]; exact hHi1 _ _
        · rw [norm_zero]; exact zero_le_one
        · exact hHi1 _ _
      have hhLo0Supp : ∀ n : ℤ, n ∉ Finset.Icc ((0 : ℤ) + 1) ((0 : ℤ) + (L : ℤ)) → hLo 0 n = 0 := by
        intro n hn; rw [zero_add, zero_add] at hn
        dsimp only [hLo]; simp only [↓reduceIte, eq_false hn]
      let R_neg : Polynomial ℝ := Polynomial.C (-((a.val : ℝ) / (M : ℝ))) * (P (Fin.last ℓ)).map (Int.castRingHom ℝ)
      have hRnegDeg : R_neg.natDegree ≤ D_max := by
        dsimp only [R_neg]
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact Polynomial.natDegree_map_le.trans hDegMax
      have hHatMatch := peel_step_hat_match hℓ₀ hY1 hL1 hr1 hCP1L hP0 R fSPer hfSPer0 kVec a
      rw [hHatMatch] at hGt
      have hCorrLo : ε₁ * ((L : ℝ) * (Y : ℝ)) ≤
          ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R_neg.eval (y : ℝ)) *
            ∑ x ∈ Finset.Icc ((0 : ℤ) + 1) ((0 : ℤ) + (L : ℤ)),
              ∏ i : Fin (ℓ₀ + 1), hLo i (x + (P i.castSucc).eval y)‖ := by
        rw [zero_add, zero_add]
        have h1 : ε * ((M : ℝ) * (Y : ℝ)) ≤
            ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R_neg.eval (y : ℝ)) *
              ∑ x ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∏ i : Fin (ℓ₀ + 1), hLo i (x + (P i.castSucc).eval y)‖ := by
          have hMul := mul_le_mul_of_nonneg_left hGt.le (mul_nonneg hMPos.le hYPos.le)
          have hMYne : (M : ℝ) * (Y : ℝ) ≠ 0 := mul_ne_zero hMPos.ne' hYPos.ne'
          rw [← mul_assoc, mul_inv_cancel₀ hMYne, one_mul] at hMul
          linarith
        refine le_trans ?_ h1
        have hε₁Le : ε₁ * (L : ℝ) ≤ ε * (M : ℝ) := by
          dsimp [ε₁]
          calc
            ε / C_M1 * (L : ℝ) ≤ ε * (L : ℝ) :=
              mul_le_mul_of_nonneg_right (div_le_self hε0.le (by linarith)) hLPos.le
            _ ≤ ε * (M : ℝ) := mul_le_mul_of_nonneg_left hLM_le hε0.le
        have h2 := mul_le_mul_of_nonneg_right hε₁Le hYPos.le
        linarith
      have hLgeLo : Y ^ (P (Fin.last ℓ₀).castSucc).natDegree ≤ L :=
        Nat.pow_le_pow_right hY1 hPloDegLt.le
      rcases hDownY L hLgeLo R_neg hRnegDeg 0 hLo ε₁ hε₁0 hε₁1 hhLo1 hhLo0Supp hCorrLo with
        hContr | ⟨θ_lo, hWeylLo⟩
      · linarith
      · let R_lo : Polynomial ℝ := ∑ i : Fin ℓ₀, Polynomial.C (θ_lo i) * (P i.succ.castSucc).map (Int.castRingHom ℝ)
        have hdTopEq : d_top = (P (Fin.last (ℓ₀ + 1))).natDegree := rfl
        have hRloDeg : R_lo.natDegree < d_top := by
          have hLe : R_lo.natDegree ≤ (P (Fin.last ℓ₀).castSucc).natDegree := by
            dsimp only [R_lo]
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
            refine (Polynomial.natDegree_mul_le).trans ?_
            rw [Polynomial.natDegree_C, zero_add]
            refine Polynomial.natDegree_map_le.trans ?_
            by_cases hEq : i.succ = Fin.last ℓ₀
            · rw [hEq]
            · exact (hPloMono i.succ (Fin.last ℓ₀) (Fin.lt_last_iff_ne_last.mpr hEq)).le
          omega
        have hRloCoeff0 : R_lo.coeff d_top = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hRloDeg
        have hRloEval (y : ℤ) : R_lo.eval (y : ℝ) = ∑ i : Fin ℓ₀, θ_lo i * (((P i.succ.castSucc).eval y : ℤ) : ℝ) := by
          dsimp only [R_lo]
          change (Polynomial.evalRingHom (y : ℝ))
            (∑ i : Fin ℓ₀, Polynomial.C (θ_lo i) * (P i.succ.castSucc).map (Int.castRingHom ℝ)) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change (Polynomial.C (θ_lo i) * (P i.succ.castSucc).map (Int.castRingHom ℝ)).eval (y : ℝ) = _
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
            Polynomial.eval₂_at_intCast, Int.coe_castRingHom, Int.cast_id]
        have hSumW : η_w * (Y : ℝ) ≤
            ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
              eC (R_lo.eval (y : ℝ) + ((-1 : ℤ) : ℝ) * (((a.val : ℝ) / (M : ℝ)) * (((P (Fin.last ℓ)).eval y : ℤ) : ℝ)))‖ := by
          refine hWeylLo.trans_eq ?_
          refine congrArg (‖·‖) (Finset.sum_congr rfl fun y _ => congrArg eC ?_)
          rw [hRloEval y]
          dsimp only [R_neg]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
            Polynomial.eval₂_at_intCast, Int.coe_castRingHom, Int.cast_id]
          push_cast; ring
        have hMem := weyl_freq_mem_of_poly_sum hWeyl hY1 hDegTopPos hDegMax hηw0 hηw1
          (rfl : (P (Fin.last ℓ)).natDegree = d_top) (by omega : R_lo.natDegree ≤ D_max) (-1) a hSumW
        have hEqL : (Y : ℝ) ^ d_top = (L : ℝ) := (Nat.cast_pow Y d_top).symm
        rw [hRloCoeff0, hEqL, neg_one_mul] at hMem
        exact haNot hMem

theorem peel_slot_step (hW : WeylPolyInverseHyp) (hC : Cor38PhaseBoxHyp)
    {ℓ₀ : ℕ} (hℓ₀ : 1 ≤ ℓ₀) (hIH : ∀ m : ℕ, 1 ≤ m → m ≤ ℓ₀ → SlotPeelStatement m) :
    SlotPeelStatement (ℓ₀ + 1) := by
  intro P D_max _ hP0 hEval0 hDegMono hDegMax
  let ℓ : ℕ := ℓ₀ + 1
  have hℓ1 : 1 ≤ ℓ := by omega
  have hDeg0 : (P 0).natDegree = 0 := by rw [hP0, Polynomial.natDegree_zero]
  have hDegTopPos : 1 ≤ (P (Fin.last ℓ)).natDegree := by
    have hLt := hDegMono 0 (Fin.last ℓ) (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; dsimp [ℓ]; omega)
    omega
  have hDmax1 : 1 ≤ D_max := by
    have h1 : 1 ≤ (P (Fin.last (ℓ₀ + 1))).natDegree := hDegTopPos
    omega
  let d_top : ℕ := (P (Fin.last ℓ)).natDegree
  have hDegLeAll : ∀ i : Fin (ℓ + 1), (P i).natDegree ≤ d_top := fun i => by
    by_cases hi : i = Fin.last ℓ
    · subst hi; exact le_rfl
    · exact (hDegMono i (Fin.last ℓ) (Fin.lt_last_iff_ne_last.mpr hi)).le
  have hLcNe : (P (Fin.last ℓ)).leadingCoeff ≠ 0 := by
    intro h0
    have hZ : P (Fin.last ℓ) = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
    rw [hZ, Polynomial.natDegree_zero] at hDegTopPos; omega
  obtain ⟨s, q₀, c₃₈, B₃₈, c₀₃₈, Y₀₃₈, hs2, hq₀1, hc₃₈, hB₃₈, hc₀₃₈, hY₀₃₈, hCor38⟩ :=
    hC ℓ P D_max hℓ1 hP0 hEval0 hDegMono hDegMax
  obtain ⟨C₀, B₀, hC₀1, hB₀1, hWeyl⟩ := hW D_max hDmax1
  let P_lo : Fin (ℓ₀ + 1) → Polynomial ℤ := fun i => P i.castSucc
  have hPlo0 : P_lo 0 = 0 := hP0
  have hPloEval : ∀ i, (P_lo i).eval 0 = 0 := fun i => hEval0 i.castSucc
  have hPloMono : ∀ i j : Fin (ℓ₀ + 1), i < j → (P_lo i).natDegree < (P_lo j).natDegree :=
    fun i j hij => hDegMono i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
  have hPloDegLt : (P_lo (Fin.last ℓ₀)).natDegree < d_top :=
    hDegMono (Fin.last ℓ₀).castSucc (Fin.last ℓ)
      (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; dsimp [ℓ]; omega)
  have hPloDegMax : (P_lo (Fin.last ℓ₀)).natDegree ≤ D_max := by
    have h1 : (P_lo (Fin.last ℓ₀)).natDegree < (P (Fin.last (ℓ₀ + 1))).natDegree := hPloDegLt
    omega
  obtain ⟨c_dn, B_dn, c₀_dn, Y₀_dn, hcdn0, hcdn1, hBdn1, hc₀dn0, hY₀dn1, hDown⟩ :=
    peel_down_to_weyl hℓ₀ hIH P_lo D_max hPlo0 hPloEval hPloMono hPloDegMax
  let C_P : ℕ := polyL1Sum P
  have hCP1 : 1 ≤ C_P := polyL1Sum_pos P
  let C_M : ℕ := 4 * C_P + 4 + 2 * s * q₀
  have hCM1 : 1 ≤ C_M := by dsimp [C_M]; omega
  let C_M1 : ℝ := (C_M : ℝ) + 1
  have hCM1_ge2 : (2 : ℝ) ≤ C_M1 := by
    have : (1 : ℝ) ≤ (C_M : ℝ) := by exact_mod_cast hCM1
    dsimp [C_M1]; linarith
  let B_sm : ℝ := (d_top : ℝ) / c₀_dn
  let C_sm : ℝ := C_M1 * C_M1 ^ B_sm
  have hBsm_pos : 0 < B_sm := by dsimp [B_sm]; positivity
  have hCsm1 : 1 ≤ C_sm := one_le_mul_of_one_le_of_one_le (by linarith)
    (Real.one_le_rpow (by linarith) hBsm_pos.le)
  let K_w : ℝ := c_dn⁻¹ * C_M1 ^ B_dn
  have hKw1 : 1 ≤ K_w := one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hcdn0).mpr hcdn1)
    (Real.one_le_rpow (by linarith) (by linarith))
  let K_q : ℝ := C₀ * K_w ^ B₀ + 1
  have hKq1 : 1 ≤ K_q := by
    have h1 : 1 ≤ C₀ * K_w ^ B₀ :=
      one_le_mul_of_one_le_of_one_le hC₀1 (Real.one_le_rpow hKw1 (show (0 : ℝ) ≤ B₀ by linarith))
    dsimp [K_q]; linarith
  let C_w : ℝ := 16 * K_q * (C_M1 * K_q + K_q * ((P (Fin.last ℓ)).leadingCoeff.natAbs : ℝ) + 1)
  let B_w : ℝ := 2 * B_dn * B₀
  have hCw1 : 1 ≤ C_w := by
    have hB : (1 : ℝ) ≤ C_M1 * K_q + K_q * ((P (Fin.last ℓ)).leadingCoeff.natAbs : ℝ) + 1 := by
      have : (0 : ℝ) ≤ C_M1 * K_q + K_q * ((P (Fin.last ℓ)).leadingCoeff.natAbs : ℝ) := by positivity
      linarith
    dsimp [C_w]; exact one_le_mul_of_one_le_of_one_le (by linarith) hB
  have hBw1 : 1 ≤ B_w := by
    have h1 := one_le_mul_of_one_le_of_one_le hBdn1 hB₀1
    dsimp [B_w]; linarith
  let C_Ω : ℝ := max C_sm C_w
  let B_Ω : ℝ := max B_sm B_w
  obtain ⟨c_f, B_f, hcf0, hBf1, hDescent⟩ :=
    zmod_descent_to_fourier hs2 (le_trans hCsm1 (le_max_left _ _)) (le_trans hBw1 (le_max_right _ _))
  let c_cs : ℝ := 1 / (2 * (C_P : ℝ) + 2)
  have hccs0 : 0 < c_cs := by dsimp [c_cs]; positivity
  have hccs1 : c_cs ≤ 1 := by dsimp [c_cs]; rw [div_le_one (by positivity)]; linarith
  let c_η_raw : ℝ := min 1 ((min c₃₈ 1 / C_M1) ^ (s + 1) * c_cs ^ (B₃₈ * ((s + 1 : ℕ) : ℝ)))
  have hcη0 : 0 < c_η_raw := lt_min zero_lt_one (by positivity)
  have hcη1 : c_η_raw ≤ 1 := min_le_left _ _
  let B_η : ℝ := 2 * B₃₈ * ((s + 1 : ℕ) : ℝ)
  have hBη1 : 1 ≤ B_η := one_le_mul_of_one_le_of_one_le (by linarith)
    (by exact_mod_cast (show 1 ≤ s + 1 by omega))
  let c_out : ℝ := min 1 (c_f * c_η_raw ^ B_f)
  let B_out : ℝ := B_η * B_f
  let c₀_out : ℝ := c₀₃₈ / 4
  let Y₀_thr : ℕ := ⌈(c_cs⁻¹) ^ (2 / c₀₃₈)⌉₊ + 2
  let Y₀_out : ℕ := max (max Y₀₃₈ Y₀_dn) Y₀_thr
  refine ⟨c_out, B_out, c₀_out, Y₀_out, lt_min zero_lt_one (by positivity), min_le_left _ _,
    one_le_mul_of_one_le_of_one_le hBη1 hBf1, by dsimp [c₀_out]; positivity,
    le_trans hY₀₃₈ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro Y hY L R hRDeg x₀ f ρ hρ0 hρ1 hf1 _ hCorr
  have hYY38 : Y₀₃₈ ≤ Y := (le_max_left _ _).trans ((le_max_left _ _).trans hY)
  have hYYdn : Y₀_dn ≤ Y := (le_max_right _ _).trans ((le_max_left _ _).trans hY)
  have hYYthr : Y₀_thr ≤ Y := (le_max_right _ _).trans hY
  have hY1 : 1 ≤ Y := le_trans hY₀₃₈ hYY38
  have hL1 : 1 ≤ L := Nat.one_le_pow d_top Y hY1
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hLPos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  -- Step 1: Dual function `f_dual` + Cauchy-Schwarz correlation bound via `peel_step_dual_corr`!
  let f_dual : Fin (ℓ + 1) → ℤ → ℂ := peelStepFDual P Y L R x₀ f
  obtain ⟨hfdual1, hfdual0, hfdualSupp, hDualCorr⟩ :=
    peel_step_dual_corr hℓ1 hY1 hP0 hDegLeAll R x₀ hρ0 hf1 hCorr
  let ρ₁ : ℝ := c_cs * ρ ^ 2
  have hρ₁0 : 0 < ρ₁ := by dsimp [ρ₁]; positivity
  have hρ₁1 : ρ₁ ≤ 1 :=
    (mul_le_mul hccs1 (by nlinarith : ρ ^ 2 ≤ 1) (sq_nonneg ρ) zero_le_one).trans_eq (mul_one 1)
  -- Step 2: Apply `Cor38PhaseBoxHyp` to `f_dual`!
  rcases hCor38 Y hYY38 R hRDeg f_dual ρ₁ hρ₁0 hρ₁1 hfdual1 hfdual0 hfdualSupp hDualCorr with
    hSmall38 | ⟨H, hH1, hHLo, hHLeL, hBoxLo⟩
  · left
    have hYGe : (c_cs⁻¹) ^ (2 / c₀₃₈) ≤ (Y : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(c_cs⁻¹) ^ (2 / c₀₃₈)⌉₊ ≤ Y by dsimp [Y₀_thr] at hYYthr; omega))
    have hInvLe : c_cs⁻¹ ≤ (Y : ℝ) ^ (c₀₃₈ / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hYGe (by positivity : (0 : ℝ) ≤ c₀₃₈ / 2)
      rw [← Real.rpow_mul (by positivity), show (2 / c₀₃₈) * (c₀₃₈ / 2) = 1 by field_simp [hc₀₃₈.ne'],
        Real.rpow_one] at h1
      exact h1
    have hρSq : ρ ^ 2 ≤ (Y : ℝ) ^ (-c₀₃₈ / 2) := by
      calc
        ρ ^ 2 = c_cs⁻¹ * ρ₁ := by dsimp [ρ₁]; field_simp [hccs0.ne']
        _ ≤ (Y : ℝ) ^ (c₀₃₈ / 2) * (Y : ℝ) ^ (-c₀₃₈) := mul_le_mul hInvLe hSmall38 hρ₁0.le (by positivity)
        _ = (Y : ℝ) ^ (-c₀₃₈ / 2) := by rw [← Real.rpow_add hYPos]; congr 1; ring
    have hRoot := Real.sqrt_le_sqrt hρSq
    rw [Real.sqrt_sq hρ0.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hYPos.le] at hRoot
    refine hRoot.trans_eq ?_; congr 1; dsimp [c₀_out]; ring
  · -- Step 3: Embed `boxPowR` of `f_dual (Fin.last ℓ)` into `ZMod M` (`M = C_M * L + 1`)!
    right
    let M : ℕ := C_M * L + 1
    have hM1 : 1 ≤ M := by dsimp [M]; omega
    have : NeZero M := ⟨by omega⟩
    have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hML_le : (M : ℝ) ≤ C_M1 * (L : ℝ) := by
      have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      dsimp [M, C_M1]; push_cast; nlinarith
    have hLM_le : (L : ℝ) ≤ (M : ℝ) := by
      have h1 : L ≤ C_M * L := Nat.le_mul_of_pos_left L hCM1
      have h2 : L ≤ M := by dsimp [M]; omega
      exact_mod_cast h2
    let a₀ : ℤ := -((C_P * L : ℕ) : ℤ)
    let W₀ : ℕ := (2 * C_P + 2) * L
    have hPadBox : W₀ + 2 * s * q₀ * H < M := by
      have hH : 2 * s * q₀ * H ≤ 2 * s * q₀ * L := Nat.mul_le_mul_left _ hHLeL
      have hEq : W₀ + 2 * s * q₀ * L = (2 * C_P + 2 + 2 * s * q₀) * L := by dsimp [W₀]; ring
      have hLe : (2 * C_P + 2 + 2 * s * q₀) * L ≤ C_M * L :=
        Nat.mul_le_mul_right L (by dsimp [C_M]; omega)
      dsimp [M]; omega
    have hPad3 : (3 * C_P + 2) * L < M := by
      have hLe : (3 * C_P + 2) * L ≤ C_M * L := Nat.mul_le_mul_right L (by dsimp [C_M]; omega)
      dsimp [M]; omega
    have hW0M : W₀ < M := by
      have hLe : W₀ ≤ C_M * L := Nat.mul_le_mul_right L (by dsimp [C_M]; omega)
      dsimp [W₀, M] at hLe ⊢; omega
    have hStarDualSupp : ∀ n : ℤ, n ∉ Finset.Icc a₀ (a₀ + (W₀ : ℤ) - 1) → f_dual (Fin.last ℓ) n = 0 := by
      intro n hn
      apply hfdualSupp (Fin.last ℓ) n
      intro hMem; apply hn
      change n ∈ Finset.Icc (-((C_P * L : ℕ) : ℤ)) (((C_P + 1) * L : ℕ) : ℤ) at hMem
      rcases Finset.mem_Icc.mp hMem with ⟨hb1, hb2⟩
      have hW0Def : W₀ = 2 * (C_P * L) + 2 * L := by dsimp [W₀]; ring
      have hMulEq : (C_P + 1) * L = C_P * L + L := by ring
      rw [hMulEq] at hb2; rw [hW0Def]; dsimp only [a₀]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let DualStarPer : ZMod M → ℂ := periodizeIcc M a₀ W₀ (f_dual (Fin.last ℓ))
    have hEmbed := boxPowR_le_gU_zmod (M := M) (s := s) (L := W₀) (q₀ := q₀) (H := H) (a := a₀)
      hs2 (Nat.mul_pos (by omega) hL1) hq₀1 hH1 hPadBox hStarDualSupp
    have hHPos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    have hHM_lo : (min c₃₈ 1 / C_M1) * ρ₁ ^ B₃₈ ≤ (H : ℝ) / (M : ℝ) := by
      have h1 : (min c₃₈ 1) * ρ₁ ^ B₃₈ * (L : ℝ) ≤ (H : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hLPos.le) hHLo
      have h2 := div_le_div_of_nonneg_right h1 hMPos.le
      have h3 : (min c₃₈ 1) * ρ₁ ^ B₃₈ * (L : ℝ) / (C_M1 * (L : ℝ)) ≤ (min c₃₈ 1) * ρ₁ ^ B₃₈ * (L : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hMPos hML_le
      refine le_trans ?_ (h3.trans h2)
      field_simp [hLPos.ne', (show C_M1 ≠ 0 by linarith)]; exact le_rfl
    have hBoxDivM : (min c₃₈ 1 / C_M1) * ρ₁ ^ B₃₈ ≤
        (M : ℝ)⁻¹ * Peluse.boxPowR
          (fun _ : Fin s => (Peluse.DirWeight.unifIcc 1 (H : ℤ) (by exact_mod_cast hH1)).scale (q₀ : ℤ))
          (f_dual (Fin.last ℓ)) := by
      have h1 : (min c₃₈ 1) * ρ₁ ^ B₃₈ * (L : ℝ) ≤
          Peluse.boxPowR
            (fun _ : Fin s => (Peluse.DirWeight.unifIcc 1 (H : ℤ) (by exact_mod_cast hH1)).scale (q₀ : ℤ))
            (f_dual (Fin.last ℓ)) :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hLPos.le) hBoxLo
      rw [← div_eq_inv_mul]
      have h2 := div_le_div_of_nonneg_right h1 hMPos.le
      have h3 : (min c₃₈ 1) * ρ₁ ^ B₃₈ * (L : ℝ) / (C_M1 * (L : ℝ)) ≤ (min c₃₈ 1) * ρ₁ ^ B₃₈ * (L : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hMPos hML_le
      refine le_trans ?_ (h3.trans h2)
      field_simp [hLPos.ne', (show C_M1 ≠ 0 by linarith)]; exact le_rfl
    let η : ℝ := c_η_raw * ρ ^ B_η
    have hη0 : 0 < η := by dsimp [η]; positivity
    have hη1 : η ≤ 1 :=
      (mul_le_mul hcη1 (Real.rpow_le_one hρ0.le hρ1 (by linarith))
        (Real.rpow_nonneg hρ0.le B_η) zero_le_one).trans_eq (mul_one 1)
    have hgULo : η ≤ gU M s DualStarPer := by
      have hMul := mul_le_mul_of_nonneg_left hEmbed (by positivity : (0 : ℝ) ≤ ((H : ℝ) / (M : ℝ)) ^ s)
      have hCancel : ((H : ℝ) / (M : ℝ)) ^ s * (((M : ℝ) / (H : ℝ)) ^ s * gU M s DualStarPer) = gU M s DualStarPer := by
        rw [← mul_assoc, ← mul_pow, div_mul_div_cancel₀ hMPos.ne', div_self hHPos.ne', one_pow, one_mul]
      rw [hCancel] at hMul
      have hProdLo : ((min c₃₈ 1 / C_M1) * ρ₁ ^ B₃₈) ^ (s + 1) ≤ gU M s DualStarPer := by
        rw [pow_succ']
        have hBoxNN : (0 : ℝ) ≤ (M : ℝ)⁻¹ * Peluse.boxPowR
            (fun _ : Fin s => (Peluse.DirWeight.unifIcc 1 (H : ℤ) (by exact_mod_cast hH1)).scale (q₀ : ℤ))
            (f_dual (Fin.last ℓ)) := le_trans (by positivity) hBoxDivM
        exact (mul_le_mul hBoxDivM (pow_le_pow_left₀ (by positivity) hHM_lo s) (by positivity) hBoxNN).trans (by linarith)
      refine le_trans ?_ hProdLo
      rw [mul_pow, ← Real.rpow_natCast (ρ₁ ^ B₃₈), ← Real.rpow_mul hρ₁0.le]
      dsimp [η, ρ₁, B_η]
      rw [Real.mul_rpow hccs0.le (sq_nonneg ρ), show (ρ ^ 2 : ℝ) = ρ ^ (2 : ℝ) from (Real.rpow_two ρ).symm,
        ← Real.rpow_mul hρ0.le]
      have hExpEq : (2 : ℝ) * (B₃₈ * ((s + 1 : ℕ) : ℝ)) = 2 * B₃₈ * ((s + 1 : ℕ) : ℝ) := by ring
      rw [hExpEq]
      have hC_le : c_η_raw ≤ (min c₃₈ 1 / C_M1) ^ (s + 1) * c_cs ^ (B₃₈ * ((s + 1 : ℕ) : ℝ)) := by
        dsimp [c_η_raw]; exact min_le_right _ _
      calc
        c_η_raw * ρ ^ (2 * B₃₈ * ((s + 1 : ℕ) : ℝ))
            ≤ ((min c₃₈ 1 / C_M1) ^ (s + 1) * c_cs ^ (B₃₈ * ((s + 1 : ℕ) : ℝ))) * ρ ^ (2 * B₃₈ * ((s + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hC_le (by positivity)
        _ = (min c₃₈ 1 / C_M1) ^ (s + 1) * (c_cs ^ (B₃₈ * ((s + 1 : ℕ) : ℝ)) * ρ ^ (2 * B₃₈ * ((s + 1 : ℕ) : ℝ))) := by ring
    -- Step 4: Exact zero-wraparound representation `DualStarPer = E_{y ∈ [1,Y]} gY y`!
    let fSPer : Fin ℓ → ZMod M → ℂ := fun i => periodizeIcc M a₀ W₀ (peelStepFS P L x₀ f i.castSucc)
    have hfSPer1 : ∀ i z, ‖fSPer i z‖ ≤ 1 := fun i z => by
      dsimp only [fSPer, periodizeIcc]; split_ifs
      · exact peelStepFS_norm_le_one P L x₀ hf1 _ _
      · rw [norm_zero]; exact zero_le_one
    let gY : ℤ → ZMod M → ℂ := fun y z =>
      star (eC (R.eval (y : ℝ))) *
        ∏ i : Fin ℓ, star (fSPer i (z + (((P i.castSucc).eval y - (P (Fin.last ℓ)).eval y : ℤ) : ZMod M)))
    have hgY1 : ∀ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), ∀ z, ‖gY y z‖ ≤ 1 := fun y _ z => by
      dsimp only [gY]; rw [norm_mul, norm_star, norm_eC, one_mul, norm_prod]
      have hP : ∀ S : Finset (Fin ℓ),
          ∏ i ∈ S, ‖star (fSPer i (z + (((P i.castSucc).eval y - (P (Fin.last ℓ)).eval y : ℤ) : ZMod M)))‖ ≤ 1 := by
        intro S; induction S using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha, norm_star]
          exact (mul_le_mul (hfSPer1 a _) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
      exact hP Finset.univ
    have hYNe : (Finset.Icc (1 : ℤ) (Y : ℤ)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hY1⟩⟩
    have hfSPer0_supp : ∀ u : ZMod M, ¬ (C_P * L + 1 ≤ u.val ∧ u.val ≤ (C_P + 1) * L) →
        fSPer ⟨0, by omega⟩ u = 0 := by
      intro u hu
      have h0cs : (⟨0, by omega⟩ : Fin ℓ).castSucc = (0 : Fin (ℓ + 1)) := rfl
      dsimp only [fSPer, periodizeIcc]; rw [h0cs]
      dsimp only [peelStepFS]; simp only [↓reduceIte]
      split_ifs with hlt hmem
      · exfalso; apply hu
        rcases Finset.mem_Icc.mp hmem with ⟨h1, h2⟩
        have hMulEq : (C_P + 1) * L = C_P * L + L := by ring
        dsimp only [a₀] at h1 h2; omega
      · rfl
      · rfl
    have hDualStarEq := peel_step_dual_star_per_eq (M := M) hℓ1 hY1 hP0 hDegLeAll R x₀ f hPad3
    -- Step 5: Verify `hTail` of `zmod_descent_to_fourier` via `peel_step_descent_tails`!
    have hCP1L : (C_P + 1) * L < M := by
      have hLe : (C_P + 1) * L ≤ (3 * C_P + 2) * L := Nat.mul_le_mul_right L (by omega)
      omega
    have hDescentTails : ∀ (r : ℕ), 1 ≤ r → r + 2 ≤ s → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∃ Ω : Finset (ZMod M), (∀ b ∈ Ω, -b ∈ Ω) ∧
          (Ω.card : ℝ) ≤ C_Ω * ε ^ (-B_Ω) ∧
          ∀ (kVec : Fin r → ZMod M) (a : ZMod M), a ∉ Ω →
            ‖zHat M (fun z => ((((Finset.Icc (1 : ℤ) (Y : ℤ)).card : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), zDelta kVec (gY y) z) a‖ ≤ ε :=
      fun r hr1 _ ε hε0 hε1 =>
        peel_step_descent_tails (M := M) (C_P := C_P) hℓ₀ hY1 hP0 hDegTopPos hDegMax
          hPloMono hPloDegLt hLcNe hC₀1 hB₀1 hcdn0 hcdn1 hBdn1 hc₀dn0 hCM1_ge2 hML_le hLM_le hCP1L
          hWeyl (fun L_big hLb => hDown Y L_big hYYdn hLb) R fSPer hfSPer1 hfSPer0_supp hr1 hε0 hε1
    -- Step 6: Run `zmod_descent_to_fourier` and unfold `‖zHat M DualStarPer a‖` via `peel_step_unfold_hat`!
    have hDualStarEq' : DualStarPer = fun z =>
        ((((Finset.Icc (1 : ℤ) (Y : ℤ)).card : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), gY y z := hDualStarEq
    rw [hDualStarEq'] at hgULo
    obtain ⟨a, haLo⟩ := hDescent M (Finset.Icc (1 : ℤ) (Y : ℤ)) hYNe gY hgY1 hη0 hη1 hDescentTails hgULo
    let θ : ℝ := (a.val : ℝ) / (M : ℝ)
    refine ⟨θ, ?_⟩
    rw [← hDualStarEq'] at haLo
    have hUnfold : ‖zHat M DualStarPer a‖ =
        ((M : ℝ) * (Y : ℝ))⁻¹ *
          ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
            eC (R.eval (y : ℝ) + θ * (((P (Fin.last ℓ)).eval y : ℤ) : ℝ)) *
              ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)),
                ∏ i : Fin ℓ, (if i.val = 0 then f 0 (x + (P i.castSucc).eval y) *
                  eC (θ * ((x + (P i.castSucc).eval y : ℤ) : ℝ)) else f i.castSucc (x + (P i.castSucc).eval y))‖ :=
      peel_step_unfold_hat (M := M) hℓ1 hY1 hP0 hDegLeAll R x₀ f a hW0M
    rw [hUnfold] at haLo
    have hMul := mul_le_mul_of_nonneg_left haLo (mul_nonneg hMPos.le hYPos.le)
    have hMYne : (M : ℝ) * (Y : ℝ) ≠ 0 := mul_ne_zero hMPos.ne' hYPos.ne'
    rw [← mul_assoc ((M : ℝ) * (Y : ℝ)) ((M : ℝ) * (Y : ℝ))⁻¹, mul_inv_cancel₀ hMYne, one_mul] at hMul
    refine le_trans ?_ hMul
    have hCoeff : c_out * ρ ^ B_out ≤ c_f * η ^ B_f := by
      dsimp [η, B_out]
      rw [Real.mul_rpow hcη0.le (by positivity), ← Real.rpow_mul hρ0.le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    calc
      c_out * ρ ^ B_out * ((L : ℝ) * (Y : ℝ))
          ≤ (c_f * η ^ B_f) * ((L : ℝ) * (Y : ℝ)) := mul_le_mul_of_nonneg_right hCoeff (by positivity)
      _ ≤ (c_f * η ^ B_f) * ((M : ℝ) * (Y : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLM_le hYPos.le) (by positivity)
      _ = (M : ℝ) * (Y : ℝ) * (c_f * η ^ B_f) := by ring

/-- **Complete Non-Circular Inductive Slot-Peeling Theorem `E_ℓ`** (`∀ ℓ ≥ 1`). -/
theorem slot_peel_all (hW : WeylPolyInverseHyp) (hC : Cor38PhaseBoxHyp) :
    ∀ ℓ : ℕ, 1 ≤ ℓ → SlotPeelStatement ℓ := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases Nat.eq_or_lt_of_le hn with rfl | hgt
    · exact peel_slot_base hW
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact peel_slot_step hW hC (by omega) (fun k hk1 hkm => ih k (by omega) hk1)

end

end Conjectures.Goldbach.Ogp07.PeluseExt
