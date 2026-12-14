import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.L1Interface
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseTaperDual
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseDirectExit
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseAutocorr

/-!
# Peluse Arbitrary-Weight Elimination (`PeluseWeightExit`)

Completes the Astra `0956Z` + `0957Z` Wave-1 weight elimination reduction without Teräväinen
Thm 4.1, dummy-degree insertion, or real polynomial phase absorption:
1. `exists_distinctDeg_base_ne_pos`: selects a distinct-degree base `b ≠ j` for any top-degree `j`.
2. `good_shifts_card_lower`: exact Cauchy-Schwarz + `x`-reindex yielding `≥ (ρ²/2) N` unweighted
   difference shifts `h ∈ [1 - N, N - 1]` with `‖Λ h‖ ≥ ρ² / 4`.
3. `unweighted_diff_rebase_eq`: exact rebasing `x ∈ [1, N]` → `x' ∈ [1, M]` onto `Q i = P i - P b`.
4. Exports both unweighted top-slot contracts (`UnweightedTopSlotBoxAvgHyp`,
   `UnweightedTopSlotLipschitzHyp`) and proves:
   - `unweightedBoxAvg_of_unweightedLipschitz`
   - `peluseGlobalU2_of_unweightedBoxAvg : UnweightedTopSlotBoxAvgHyp → PeluseGlobalU2Hyp`
   - `peluseGlobalU2_of_unweightedLipschitz : UnweightedTopSlotLipschitzHyp → PeluseGlobalU2Hyp`
-/

namespace Conjectures.Goldbach.Ogp07.PeluseExt

open Finset
open Conjectures.Goldbach.Ogp07.Common
open scoped BigOperators Classical

noncomputable section

private lemma prod_norm_le_one {ι : Type*} (s : Finset ι) (g : ι → ℂ)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) : ‖∏ i ∈ s, g i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, norm_mul]
    have ha1 : ‖g a‖ ≤ 1 := hg a (Finset.mem_insert_self a t)
    have ht1 : ‖∏ i ∈ t, g i‖ ≤ 1 := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    exact (mul_le_mul ha1 ht1 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma log_ge_one_of_ge_three {M : ℕ} (hM : 3 ≤ M) : 1 ≤ Real.log (M : ℝ) := by
  have hExp3 : Real.exp 1 ≤ (3 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h3M : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h1 := Real.log_le_log (Real.exp_pos 1) (hExp3.trans h3M)
  rwa [Real.log_exp] at h1

private lemma rpow_add_le_two_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp0 : 0 < p)
    (hp1 : p ≤ 1) : (a + b) ^ p ≤ 2 * (a ^ p + b ^ p) := by
  have hMax : a + b ≤ 2 * max a b := by
    have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith
  have h2p : (2 : ℝ) ^ p ≤ 2 := by
    calc
      (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
      _ = 2 := Real.rpow_one 2
  have hPowMax : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
    · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]
  calc
    (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) hMax hp0.le
    _ = (2 : ℝ) ^ p * (max a b) ^ p := Real.mul_rpow (by norm_num) (le_trans ha (le_max_left a b))
    _ ≤ 2 * (a ^ p + b ^ p) :=
      mul_le_mul h2p hPowMax (Real.rpow_nonneg (le_trans ha (le_max_left a b)) p) (by norm_num)

/-! ### 1. Distinct-Degree Base Selection, Step-1 CS/Reindex, and Rebasing -/

/-- Any distinct-degree polynomial tuple with unique top-degree slot `j` admits a distinct-degree
base `b ≠ j` such that `Q i := P i - P b` has `Q b = 0`, unique maximum degree at `j`, and
`PolyDeg Q = PolyDeg P`. -/
lemma exists_distinctDeg_base_ne_pos {k : ℕ} {P : Fin (k + 1) → Polynomial ℤ}
    (hk : 1 ≤ k) (hP0 : P 0 = 0) (hInj : Function.Injective P) (hEval0 : ∀ i, (P i).eval 0 = 0)
    (hG : DistinctDegCond P) {j : Fin (k + 1)}
    (hjTop : ∀ i, i ≠ j → (P j - P i).natDegree = PolyDeg P) :
    ∃ b : Fin (k + 1), b ≠ j ∧
      (∀ i₁ i₂, i₁ ≠ b → i₂ ≠ b → i₁ ≠ i₂ → (P i₁ - P b).natDegree ≠ (P i₂ - P b).natDegree) ∧
      (∀ i, i ≠ j → (P i - P b).natDegree < (P j - P b).natDegree) ∧
      PolyDeg (fun i => P i - P b) = PolyDeg P := by
  have hD1 : 1 ≤ PolyDeg P := polyDeg_pos hk hP0 hInj hEval0
  have hDegLe (i b : Fin (k + 1)) : (P i - P b).natDegree ≤ PolyDeg P := by
    have h1 : (P i - P b).natDegree ≤ max (P i).natDegree (P b).natDegree :=
      Polynomial.natDegree_sub_le _ _
    have h2 : (P i).natDegree ≤ PolyDeg P :=
      Finset.le_sup (f := fun l => (P l).natDegree) (Finset.mem_univ i)
    have h3 : (P b).natDegree ≤ PolyDeg P :=
      Finset.le_sup (f := fun l => (P l).natDegree) (Finset.mem_univ b)
    exact h1.trans (max_le h2 h3)
  have hChoose : ∃ b : Fin (k + 1), b ≠ j ∧
      (∀ i₁ i₂, i₁ ≠ b → i₂ ≠ b → i₁ ≠ i₂ → (P i₁ - P b).natDegree ≠ (P i₂ - P b).natDegree) := by
    by_cases hk1 : k = 1
    · let b : Fin (k + 1) := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hbj : b ≠ j := by
        intro hEq
        have hVal := congrArg Fin.val hEq
        by_cases hj0 : j.val = 0
        · simp [b, hj0] at hVal
        · simp [b, hj0] at hVal; omega
      refine ⟨b, hbj, fun i₁ i₂ hi₁ hi₂ h12 => ?_⟩
      exfalso
      have h1 : i₁.val ≠ b.val := fun h => hi₁ (Fin.ext h)
      have h2 : i₂.val ≠ b.val := fun h => hi₂ (Fin.ext h)
      have h3 : i₁.val ≠ i₂.val := fun h => h12 (Fin.ext h)
      have := i₁.isLt; have := i₂.isLt; have := b.isLt
      omega
    · rcases hG with ⟨b, hb⟩
      have hbj : b ≠ j := by
        intro hEq
        subst hEq
        have hk2 : 2 ≤ k := by omega
        let a₁ : Fin (k + 1) := if b.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        let a₂ : Fin (k + 1) :=
          if b.val = 0 then ⟨2, by omega⟩ else if b.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
        have ha₁ : a₁ ≠ b := by
          intro h
          have hv := congrArg Fin.val h
          by_cases hb0 : b.val = 0
          · simp [a₁, hb0] at hv
          · simp [a₁, hb0] at hv; omega
        have ha₂ : a₂ ≠ b := by
          intro h
          have hv := congrArg Fin.val h
          by_cases hb0 : b.val = 0
          · simp [a₂, hb0] at hv
          · by_cases hb1 : b.val = 1
            · simp [a₂, hb1] at hv
            · simp [a₂, hb0, hb1] at hv; omega
        have ha12 : a₁ ≠ a₂ := by
          intro h
          have hv := congrArg Fin.val h
          by_cases hb0 : b.val = 0
          · simp [a₁, a₂, hb0] at hv
          · by_cases hb1 : b.val = 1
            · simp [a₁, a₂, hb1] at hv
            · simp [a₁, a₂, hb0, hb1] at hv
        have hd1 : (P a₁ - P b).natDegree = PolyDeg P := by
          rw [show P a₁ - P b = -(P b - P a₁) by ring, Polynomial.natDegree_neg]
          exact hjTop a₁ ha₁
        have hd2 : (P a₂ - P b).natDegree = PolyDeg P := by
          rw [show P a₂ - P b = -(P b - P a₂) by ring, Polynomial.natDegree_neg]
          exact hjTop a₂ ha₂
        exact hb a₁ a₂ ha₁ ha₂ ha12 (hd1.trans hd2.symm)
      exact ⟨b, hbj, hb⟩
  rcases hChoose with ⟨b, hbj, hbDist⟩
  have hjDeg : (P j - P b).natDegree = PolyDeg P := hjTop b hbj
  have hStrict : ∀ i, i ≠ j → (P i - P b).natDegree < (P j - P b).natDegree := by
    intro i hij
    rw [hjDeg]
    by_cases hib : i = b
    · subst hib
      simp only [sub_self, Polynomial.natDegree_zero]
      omega
    · have hLe := hDegLe i b
      have hNe := hbDist i j hib hbj.symm hij
      rw [hjDeg] at hNe
      omega
  have hPolyDegEq : PolyDeg (fun i => P i - P b) = PolyDeg P := by
    apply le_antisymm
    · unfold PolyDeg
      exact Finset.sup_le fun i _ => hDegLe i b
    · rw [← hjDeg]
      exact Finset.le_sup (f := fun i => (P i - P b).natDegree) (Finset.mem_univ j)
  exact ⟨b, hbj, hbDist, hStrict, hPolyDegEq⟩

/-- Exact Step 1 Cauchy-Schwarz + `x`-reindex counting bound (Astra `0956Z`):
produces at least `(ρ² / 2) N` integer shifts `h ∈ [1 - N, N - 1]` whose unweighted difference
correlation has magnitude `≥ ρ² / 4`. -/
lemma good_shifts_card_lower {k N Y : ℕ} (hN : 1 ≤ N) (hY : 1 ≤ Y)
    {P : Fin (k + 1) → Polynomial ℤ} (hP0 : P 0 = 0)
    {u : Fin (k + 1) → ℤ → ℂ} {w : ℕ → ℂ}
    (hu0 : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (N : ℤ) → u 0 n = 0)
    (hu1 : ∀ i n, ‖u i n‖ ≤ 1)
    (hw1 : ∀ y, ‖w y‖ ≤ 1) :
    let S_x := Finset.Icc (1 : ℤ) (N : ℤ)
    let Λ : ℤ → ℂ := fun h =>
      ((((N : ℝ) * (Y : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ S_x,
          ∏ i, (u i (x + (P i).eval (y : ℤ)) * star (u i (x + (P i).eval (y : ℤ) + h)))
    let ρ : ℝ := ((N : ℝ) * (Y : ℝ))⁻¹ *
      ‖∑ y ∈ Finset.Icc 1 Y, w y * ∑ x ∈ S_x, ∏ i, u i (x + (P i).eval (y : ℤ))‖
    (∀ h : ℤ, ‖Λ h‖ ≤ 1) ∧
    ρ ^ 2 * (N : ℝ) / 2 ≤
      (((Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)).filter (fun h => ρ ^ 2 / 4 ≤ ‖Λ h‖)).card : ℝ) := by
  intro S_x Λ ρ
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hCardSx : S_x.card = N := by dsimp [S_x]; rw [Int.card_Icc]; omega
  have hCardY : (Finset.Icc 1 Y).card = Y := by rw [Nat.card_Icc]; omega
  have hΛ1 : ∀ h : ℤ, ‖Λ h‖ ≤ 1 := by
    intro h
    dsimp [Λ]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (mul_nonneg hNpos.le hYpos.le))]
    calc
      ((N : ℝ) * (Y : ℝ))⁻¹ *
          ‖∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ S_x,
            ∏ i, (u i (x + (P i).eval (y : ℤ)) * star (u i (x + (P i).eval (y : ℤ) + h)))‖
          ≤ ((N : ℝ) * (Y : ℝ))⁻¹ *
              ∑ y ∈ Finset.Icc 1 Y, ∑ _x ∈ S_x, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
                  prod_norm_le_one Finset.univ _ fun i _ => ?_)))
              (inv_nonneg.mpr (mul_nonneg hNpos.le hYpos.le))
            rw [norm_mul, norm_star]
            exact (mul_le_mul (hu1 i _) (hu1 i _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
      _ = 1 := by
            simp only [Finset.sum_const, hCardSx, hCardY, nsmul_eq_mul, mul_one]
            field_simp [hNpos.ne', hYpos.ne']
  let H : ℕ → ℂ := fun y => (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x ∈ S_x, ∏ i, u i (x + (P i).eval (y : ℤ))
  have hCSy : ρ ^ 2 ≤ (Y : ℝ)⁻¹ * ∑ y ∈ Finset.Icc 1 Y, ‖H y‖ ^ 2 := by
    have hρLe : ρ ≤ (Y : ℝ)⁻¹ * ∑ y ∈ Finset.Icc 1 Y, ‖H y‖ := by
      have hEq :
          ∑ y ∈ Finset.Icc 1 Y, w y * ∑ x ∈ S_x, ∏ i, u i (x + (P i).eval (y : ℤ)) =
            (N : ℂ) * ∑ y ∈ Finset.Icc 1 Y, w y * H y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp [H]
        have hNneC : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
        rw [Complex.ofReal_inv, Complex.ofReal_natCast]
        calc
          w y * ∑ x ∈ S_x, ∏ i, u i (x + (P i).eval (y : ℤ))
              = w y * (((N : ℂ) * ((N : ℂ)⁻¹)) * ∑ x ∈ S_x, ∏ i, u i (x + (P i).eval (y : ℤ))) := by
                rw [mul_inv_cancel₀ hNneC, one_mul]
          _ = (N : ℂ) * (w y * (((N : ℂ)⁻¹) * ∑ x ∈ S_x, ∏ i, u i (x + (P i).eval (y : ℤ)))) := by
                ring
      dsimp [ρ]
      rw [hEq, norm_mul, Complex.norm_natCast]
      have hNormSum : ‖∑ y ∈ Finset.Icc 1 Y, w y * H y‖ ≤ ∑ y ∈ Finset.Icc 1 Y, ‖H y‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw1 y)
      calc
        ((N : ℝ) * (Y : ℝ))⁻¹ * ((N : ℝ) * ‖∑ y ∈ Finset.Icc 1 Y, w y * H y‖)
            = (Y : ℝ)⁻¹ * ‖∑ y ∈ Finset.Icc 1 Y, w y * H y‖ := by
              field_simp [hNpos.ne', hYpos.ne']
        _ ≤ (Y : ℝ)⁻¹ * ∑ y ∈ Finset.Icc 1 Y, ‖H y‖ :=
              mul_le_mul_of_nonneg_left hNormSum (inv_nonneg.mpr hYpos.le)
    have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
    calc
      ρ ^ 2 ≤ ((Y : ℝ)⁻¹ * ∑ y ∈ Finset.Icc 1 Y, ‖H y‖) ^ 2 := pow_le_pow_left₀ hρ0 hρLe 2
      _ = ((Y : ℝ)⁻¹) ^ 2 * (∑ y ∈ Finset.Icc 1 Y, ‖H y‖ * 1) ^ 2 := by simp [mul_pow]
      _ ≤ ((Y : ℝ)⁻¹) ^ 2 * ((∑ y ∈ Finset.Icc 1 Y, ‖H y‖ ^ 2) * (∑ _y ∈ Finset.Icc 1 Y, (1 : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)
      _ = (Y : ℝ)⁻¹ * ∑ y ∈ Finset.Icc 1 Y, ‖H y‖ ^ 2 := by
            simp only [one_pow, Finset.sum_const, hCardY, nsmul_eq_mul, mul_one]
            field_simp [hYpos.ne']
  let H_N := Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)
  have hReindex :
      (((Y : ℝ)⁻¹ * ∑ y ∈ Finset.Icc 1 Y, ‖H y‖ ^ 2 : ℝ) : ℂ) =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ h ∈ H_N, Λ h := by
    have hForY (y : ℕ) :
        ((‖H y‖ ^ 2 : ℝ) : ℂ) =
          ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
            ∑ h ∈ H_N, ∑ x ∈ S_x,
              ∏ i, (u i (x + (P i).eval (y : ℤ)) * star (u i (x + (P i).eval (y : ℤ) + h))) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      dsimp only [H]
      rw [map_mul, map_sum, Complex.conj_ofReal]
      have hSqInv : ((((N : ℝ)⁻¹ : ℝ) : ℂ)) * ((((N : ℝ)⁻¹ : ℝ) : ℂ)) =
          ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, inv_pow]
      have hExpand :
          ((((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x₁ ∈ S_x, ∏ i, u i (x₁ + (P i).eval (y : ℤ))) *
              ((((N : ℝ)⁻¹ : ℝ) : ℂ) *
                ∑ x₂ ∈ S_x, (starRingEnd ℂ) (∏ i, u i (x₂ + (P i).eval (y : ℤ)))) =
          ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
            ∑ x₁ ∈ S_x, ∑ x₂ ∈ S_x,
              ∏ i, (u i (x₁ + (P i).eval (y : ℤ)) * star (u i (x₂ + (P i).eval (y : ℤ)))) := by
        calc
          _ = ((((N : ℝ)⁻¹ : ℝ) : ℂ) * (((N : ℝ)⁻¹ : ℝ) : ℂ)) *
                ((∑ x₁ ∈ S_x, ∏ i, u i (x₁ + (P i).eval (y : ℤ))) *
                  (∑ x₂ ∈ S_x, (starRingEnd ℂ) (∏ i, u i (x₂ + (P i).eval (y : ℤ))))) := by ring
          _ = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
                ∑ x₁ ∈ S_x, ∑ x₂ ∈ S_x,
                  ∏ i, (u i (x₁ + (P i).eval (y : ℤ)) * star (u i (x₂ + (P i).eval (y : ℤ)))) := by
                rw [hSqInv]
                congr 1
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun x₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x₂ _ => ?_
                rw [map_prod, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun i _ => ?_
                rw [Complex.star_def]
      rw [hExpand]
      congr 1
      have hShift (x₁ : ℤ) (hx₁ : x₁ ∈ S_x) :
          ∑ x₂ ∈ S_x, ∏ i, (u i (x₁ + (P i).eval (y : ℤ)) * star (u i (x₂ + (P i).eval (y : ℤ)))) =
            ∑ h ∈ H_N,
              ∏ i, (u i (x₁ + (P i).eval (y : ℤ)) * star (u i (x₁ + (P i).eval (y : ℤ) + h))) := by
        rcases Finset.mem_Icc.mp hx₁ with ⟨h1, hN1⟩
        have hSub : S_x.image (fun x₂ => x₂ - x₁) ⊆ H_N := by
          intro h hh
          rcases Finset.mem_image.mp hh with ⟨x₂, hx₂, rfl⟩
          rcases Finset.mem_Icc.mp hx₂ with ⟨h2, hN2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hImg :
            ∑ x₂ ∈ S_x, ∏ i, (u i (x₁ + (P i).eval (y : ℤ)) * star (u i (x₂ + (P i).eval (y : ℤ)))) =
              ∑ h ∈ S_x.image (fun x₂ => x₂ - x₁),
                ∏ i, (u i (x₁ + (P i).eval (y : ℤ)) * star (u i (x₁ + (P i).eval (y : ℤ) + h))) := by
          rw [Finset.sum_image (fun a _ b _ hab => sub_left_inj.mp hab)]
          refine Finset.sum_congr rfl fun x₂ _ => Finset.prod_congr rfl fun i _ => ?_
          congr 2; ring
        rw [hImg]
        refine Finset.sum_subset hSub fun h _ hhNot => ?_
        have hNotSx : x₁ + h ∉ S_x := fun hMem =>
          hhNot (Finset.mem_image.mpr ⟨x₁ + h, hMem, add_sub_cancel_left x₁ h⟩)
        refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) ?_
        rw [hP0, Polynomial.eval_zero, add_zero, hu0 _ hNotSx, star_zero, mul_zero]
      rw [Finset.sum_congr rfl hShift, Finset.sum_comm]
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    calc
      (((Y : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Finset.Icc 1 Y, ((‖H y‖ ^ 2 : ℝ) : ℂ)
          = (((Y : ℝ)⁻¹ : ℝ) : ℂ) * ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
              ∑ y ∈ Finset.Icc 1 Y, ∑ h ∈ H_N, ∑ x ∈ S_x,
                ∏ i, (u i (x + (P i).eval (y : ℤ)) * star (u i (x + (P i).eval (y : ℤ) + h))) := by
            rw [Finset.sum_congr rfl (fun y _ => hForY y), ← Finset.mul_sum, ← mul_assoc]
      _ = (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ h ∈ H_N, Λ h := by
            dsimp [Λ]
            rw [← Finset.mul_sum, ← mul_assoc, Finset.sum_comm]
            congr 1
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
            congr 1
            field_simp [hNpos.ne', hYpos.ne']
  have hSumLower : ρ ^ 2 * (N : ℝ) ≤ ∑ h ∈ H_N, ‖Λ h‖ := by
    have hNormEq : (Y : ℝ)⁻¹ * ∑ y ∈ Finset.Icc 1 Y, ‖H y‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ h ∈ H_N, ‖Λ h‖ := by
      have h0 : 0 ≤ (Y : ℝ)⁻¹ * ∑ y ∈ Finset.Icc 1 Y, ‖H y‖ ^ 2 :=
        mul_nonneg (inv_nonneg.mpr hYpos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc
        (Y : ℝ)⁻¹ * ∑ y ∈ Finset.Icc 1 Y, ‖H y‖ ^ 2
            = ‖(((Y : ℝ)⁻¹ * ∑ y ∈ Finset.Icc 1 Y, ‖H y‖ ^ 2 : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
        _ = ‖(((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ h ∈ H_N, Λ h‖ := by rw [hReindex]
        _ = (N : ℝ)⁻¹ * ‖∑ h ∈ H_N, Λ h‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
        _ ≤ (N : ℝ)⁻¹ * ∑ h ∈ H_N, ‖Λ h‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
    have h1 := mul_le_mul_of_nonneg_right (hCSy.trans hNormEq) hNpos.le
    rw [mul_comm ((N : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hNpos.ne', mul_one] at h1
    exact h1
  let G := H_N.filter (fun h => ρ ^ 2 / 4 ≤ ‖Λ h‖)
  let B := H_N.filter (fun h => ¬ (ρ ^ 2 / 4 ≤ ‖Λ h‖))
  have hSplit : ∑ h ∈ H_N, ‖Λ h‖ = (∑ h ∈ G, ‖Λ h‖) + ∑ h ∈ B, ‖Λ h‖ :=
    (Finset.sum_filter_add_sum_filter_not H_N (fun h => ρ ^ 2 / 4 ≤ ‖Λ h‖) (fun h => ‖Λ h‖)).symm
  have hGBound : ∑ h ∈ G, ‖Λ h‖ ≤ (G.card : ℝ) := by
    calc
      ∑ h ∈ G, ‖Λ h‖ ≤ ∑ _h ∈ G, (1 : ℝ) := Finset.sum_le_sum fun h _ => hΛ1 h
      _ = (G.card : ℝ) := by simp
  have hBBound : ∑ h ∈ B, ‖Λ h‖ ≤ ρ ^ 2 * (N : ℝ) / 2 := by
    have hBCard : B.card ≤ 2 * N := by
      have h1 : B.card ≤ H_N.card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : H_N.card ≤ 2 * N := by dsimp [H_N]; rw [Int.card_Icc]; omega
      omega
    calc
      ∑ h ∈ B, ‖Λ h‖ ≤ ∑ _h ∈ B, (ρ ^ 2 / 4) := by
            refine Finset.sum_le_sum fun h hh => ?_
            have hlt : ¬ (ρ ^ 2 / 4 ≤ ‖Λ h‖) := (Finset.mem_filter.mp hh).2
            linarith
      _ = (B.card : ℝ) * (ρ ^ 2 / 4) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * N : ℕ) : ℝ) * (ρ ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hBCard) (by positivity)
      _ = ρ ^ 2 * (N : ℝ) / 2 := by push_cast; ring
  exact ⟨hΛ1, by linarith⟩

/-- Exact rebasing identity for unweighted difference averages (`x ∈ [1, N]` → `x' ∈ [1, M]`). -/
lemma unweighted_diff_rebase_eq {k N M : ℕ} {P : Fin (k + 1) → Polynomial ℤ}
    (hP0 : P 0 = 0) {b : Fin (k + 1)} {y : ℕ}
    {F : Fin (k + 1) → ℤ → ℂ}
    (hF0 : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (N : ℤ) → F 0 n = 0)
    (hFb : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (M : ℤ) → F b n = 0) :
    ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∏ i, F i (x + (P i).eval (y : ℤ)) =
      ∑ x' ∈ Finset.Icc (1 : ℤ) (M : ℤ), ∏ i, F i (x' + (P i - P b).eval (y : ℤ)) := by
  let shift : ℤ := (P b).eval (y : ℤ)
  let I_N := Finset.Icc (1 : ℤ) (N : ℤ)
  let I_M := Finset.Icc (1 : ℤ) (M : ℤ)
  let S_hi := I_N.image (fun x => x + shift)
  let S_common := S_hi.filter (fun x' => x' ∈ I_M)
  have hLHS :
      ∑ x ∈ I_N, ∏ i, F i (x + (P i).eval (y : ℤ)) =
        ∑ x' ∈ S_common, ∏ i, F i (x' + (P i - P b).eval (y : ℤ)) := by
    have hImg :
        ∑ x ∈ I_N, ∏ i, F i (x + (P i).eval (y : ℤ)) =
          ∑ x' ∈ S_hi, ∏ i, F i (x' + (P i - P b).eval (y : ℤ)) := by
      rw [Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)]
      refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => ?_
      rw [Polynomial.eval_sub]
      congr 1; dsimp [shift]; ring
    rw [hImg]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun x' hx' hxNot => ?_).symm
    have hxNotM : x' ∉ I_M := fun hMem => hxNot (Finset.mem_filter.mpr ⟨hx', hMem⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    rw [sub_self, Polynomial.eval_zero, add_zero]
    exact hFb x' hxNotM
  have hRHS :
      ∑ x' ∈ I_M, ∏ i, F i (x' + (P i - P b).eval (y : ℤ)) =
        ∑ x' ∈ S_common, ∏ i, F i (x' + (P i - P b).eval (y : ℤ)) := by
    have hSub : S_common ⊆ I_M := fun x' hx' => (Finset.mem_filter.mp hx').2
    refine (Finset.sum_subset hSub fun x' hx'M hxNot => ?_).symm
    have hxNotHi : x' ∉ S_hi := fun hMem => hxNot (Finset.mem_filter.mpr ⟨hMem, hx'M⟩)
    have hxNotN : x' - shift ∉ I_N := fun hMem =>
      hxNotHi (Finset.mem_image.mpr ⟨x' - shift, hMem, sub_add_cancel _ _⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) ?_
    rw [Polynomial.eval_sub, hP0, Polynomial.eval_zero, zero_sub]
    have hArg : x' + -(P b).eval (y : ℤ) = x' - shift := by dsimp [shift]; ring
    rw [hArg]
    exact hF0 _ hxNotN
  exact hLHS.trans hRHS.symm

/-! ### 2. Unweighted Top-Slot Contracts and Lipschitz → Box-Average Bridge -/

/-- Unweighted top-slot box-average inverse contract (Astra `0956Z`, Shao-Wang Prop 2.5):
for any rebased distinct-degree tuple `Q` (`Q b = 0`, unique top-degree slot `j ≠ b`) and scale
ratio `K ≥ 1` (`Z = K * N`, `Y = ⌊N^(1/D)⌋₊`), an unweighted correlation `≥ γ Z Y` implies either
the small-scale bound `γ ≤ Z^(-c₀)` or a `q`-step box-average `L²` lower bound on `F j`. -/
def UnweightedTopSlotBoxAvgHyp : Prop :=
  ∀ (k : ℕ) (Q : Fin (k + 1) → Polynomial ℤ) (b j : Fin (k + 1)) (K : ℕ),
    1 ≤ k → 1 ≤ K → b ≠ j → Q b = 0 → Function.Injective Q → (∀ i, (Q i).eval 0 = 0) →
    (∀ i₁ i₂, i₁ ≠ b → i₂ ≠ b → i₁ ≠ i₂ → (Q i₁).natDegree ≠ (Q i₂).natDegree) →
    (∀ i, i ≠ j → (Q i).natDegree < (Q j).natDegree) →
    ∃ C₁ B c₁ c₀ : ℝ, 0 < C₁ ∧ 0 < B ∧ 0 < c₁ ∧ 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let Z : ℕ := K * N
      let Y : ℕ := ⌊(N : ℝ) ^ (1 / (PolyDeg Q : ℝ))⌋₊
      ∀ (F : Fin (k + 1) → ℤ → ℂ) (γ : ℝ),
        0 < γ → γ ≤ 1 →
        (∀ i n, ‖F i n‖ ≤ 1) →
        (∀ i n, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → F i n = 0) →
        γ * ((Z : ℝ) * (Y : ℝ)) ≤
          ‖∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
            ∏ i, F i (x + (Q i).eval (y : ℤ))‖ →
        γ ≤ (Z : ℝ) ^ (-c₀) ∨
        ∃ q H : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C₁ * γ ^ (-B) ∧
          1 ≤ H ∧ c₁ * γ ^ B * (Z : ℝ) ≤ (H : ℝ) ∧
          c₁ * γ ^ B * (Z : ℝ) ≤
            ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ), ‖boxAvg q H (F j) x‖ ^ 2

/-- Unweighted top-slot slow-Lipschitz inverse contract (Astra `0957Z`, Shao-Wang Thm 1.3):
same setup, returning a `1`-bounded `(q, C₁ γ^(-B) / Z)`-step-Lipschitz correlator `ψ` of `F j`. -/
def UnweightedTopSlotLipschitzHyp : Prop :=
  ∀ (k : ℕ) (Q : Fin (k + 1) → Polynomial ℤ) (b j : Fin (k + 1)) (K : ℕ),
    1 ≤ k → 1 ≤ K → b ≠ j → Q b = 0 → Function.Injective Q → (∀ i, (Q i).eval 0 = 0) →
    (∀ i₁ i₂, i₁ ≠ b → i₂ ≠ b → i₁ ≠ i₂ → (Q i₁).natDegree ≠ (Q i₂).natDegree) →
    (∀ i, i ≠ j → (Q i).natDegree < (Q j).natDegree) →
    ∃ C₁ B c₁ c₀ : ℝ, 0 < C₁ ∧ 0 < B ∧ 0 < c₁ ∧ 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let Z : ℕ := K * N
      let Y : ℕ := ⌊(N : ℝ) ^ (1 / (PolyDeg Q : ℝ))⌋₊
      ∀ (F : Fin (k + 1) → ℤ → ℂ) (γ : ℝ),
        0 < γ → γ ≤ 1 →
        (∀ i n, ‖F i n‖ ≤ 1) →
        (∀ i n, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → F i n = 0) →
        γ * ((Z : ℝ) * (Y : ℝ)) ≤
          ‖∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
            ∏ i, F i (x + (Q i).eval (y : ℤ))‖ →
        γ ≤ (Z : ℝ) ^ (-c₀) ∨
        ∃ (q : ℕ) (ψ : ℤ → ℂ), 1 ≤ q ∧ (q : ℝ) ≤ C₁ * γ ^ (-B) ∧
          (∀ n : ℤ, ‖ψ n‖ ≤ 1) ∧
          IsStepLipschitz q (C₁ * γ ^ (-B) / (Z : ℝ)) ψ ∧
          c₁ * γ ^ B * (Z : ℝ) ≤ ‖∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), F j n * ψ n‖

/-- Formal Shao-Wang Thm 1.3 slow-Lipschitz contract immediately implies the box-average contract
(Astra `0957Z`). -/
theorem unweightedBoxAvg_of_unweightedLipschitz
    (hLip : UnweightedTopSlotLipschitzHyp) : UnweightedTopSlotBoxAvgHyp := by
  intro k Q b j K hk hK hbj hQb hInj hEval0 hDist hTop
  obtain ⟨C₁, B, c₁, c₀, hC₁, hB, hc₁, hc₀, N₀, hMain⟩ :=
    hLip k Q b j K hk hK hbj hQb hInj hEval0 hDist hTop
  let C' : ℝ := max C₁ 1
  let c' : ℝ := min c₁ 1
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'Ge : C₁ ≤ C' := le_max_left _ _
  have hc'Pos : 0 < c' := lt_min hc₁ zero_lt_one
  have hc'Le1 : c' ≤ 1 := min_le_right _ _
  have hc'Le : c' ≤ c₁ := min_le_left _ _
  let B' : ℝ := 2 * B
  let c₁' : ℝ := min (c' / (4 * C')) (c' ^ 2 / 8)
  let c₀' : ℝ := min c₀ (1 / (4 * B))
  have hB' : 0 < B' := by dsimp [B']; positivity
  have hc₁' : 0 < c₁' := by dsimp [c₁']; positivity
  have hc₀' : 0 < c₀' := by dsimp [c₀']; positivity
  let M_thr : ℕ := ⌈(2 * C' / c') ^ (2 : ℕ)⌉₊ + 2
  refine ⟨C', B', c₁', c₀', by positivity, hB', hc₁', hc₀', max N₀ M_thr, ?_⟩
  intro N hN Z Y F γ hγ0 hγ1 hF1 hFSupp hCorr
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hNM : M_thr ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by dsimp [M_thr] at hNM; omega
  have hZ1 : 1 ≤ Z := by dsimp [Z]; exact Nat.mul_le_mul hK hN1
  have hZPos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have hZGeM : (M_thr : ℝ) ≤ (Z : ℝ) := by
    have h1 : N ≤ Z := by dsimp [Z]; exact Nat.le_mul_of_pos_left N (by omega)
    exact_mod_cast hNM.trans h1
  rcases hMain N hN0 F γ hγ0 hγ1 hF1 hFSupp hCorr with hSmall | ⟨q, ψ, hq1, hqLe, hψ1, hψLip, hψCorr⟩
  · left
    exact hSmall.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hZ1)
      (neg_le_neg (min_le_left _ _)))
  · have hγPowB : γ ^ B ≤ 1 := Real.rpow_le_one hγ0.le hγ1 hB.le
    have hγPowBPos : 0 < γ ^ B := Real.rpow_pos_of_pos hγ0 B
    have hγNegBLe : γ ^ (-B) ≤ γ ^ (-B') := by
      refine Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1 ?_
      dsimp [B']; linarith
    let t : ℝ := (c' / (2 * C')) * γ ^ B' * (Z : ℝ)
    by_cases ht1 : t < 1
    · left
      have hγB'Lt : γ ^ B' < (2 * C' / c') / (Z : ℝ) := by
        have hPos : 0 < c' / (2 * C') := by positivity
        have hProd : (c' / (2 * C')) * (γ ^ B' * (Z : ℝ)) < 1 := by
          dsimp [t] at ht1; linarith
        have h1 : γ ^ B' * (Z : ℝ) < 2 * C' / c' := by
          have h2 := (lt_div_iff₀' hPos).mpr hProd
          have hEq : 1 / (c' / (2 * C')) = 2 * C' / c' := by
            field_simp [hc'Pos.ne', (show C' ≠ 0 by linarith)]
          linarith
        exact (lt_div_iff₀ hZPos).mpr h1
      have hRatioLe : 2 * C' / c' ≤ (Z : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (2 * C' / c') ^ 2 ≤ (Z : ℝ) := by
          have h2 : (2 * C' / c') ^ (2 : ℕ) ≤ (⌈(2 * C' / c') ^ (2 : ℕ)⌉₊ : ℝ) := Nat.le_ceil _
          have h3 : (⌈(2 * C' / c') ^ (2 : ℕ)⌉₊ : ℝ) ≤ (M_thr : ℝ) := by
            dsimp [M_thr]; push_cast; linarith
          linarith
        have hRoot := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow] at hRoot
        exact hRoot
      have hγB'Le : γ ^ B' ≤ (Z : ℝ) ^ (-(1 / 2 : ℝ)) := by
        calc
          γ ^ B' ≤ (2 * C' / c') / (Z : ℝ) := hγB'Lt.le
          _ ≤ (Z : ℝ) ^ (1 / 2 : ℝ) / (Z : ℝ) := div_le_div_of_nonneg_right hRatioLe hZPos.le
          _ = (Z : ℝ) ^ (1 / 2 : ℝ) * (Z : ℝ) ^ (-1 : ℝ) := by rw [div_eq_mul_inv, Real.rpow_neg_one]
          _ = (Z : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hZPos]; norm_num
      have hγLe : γ ≤ (Z : ℝ) ^ (-(1 / (4 * B))) := by
        have h1 := Real.rpow_le_rpow (by positivity) hγB'Le (inv_nonneg.mpr hB'.le)
        rw [← Real.rpow_mul hγ0.le, mul_inv_cancel₀ hB'.ne', Real.rpow_one,
          ← Real.rpow_mul hZPos.le] at h1
        have hExp : -(1 / 2 : ℝ) * B'⁻¹ = -(1 / (4 * B)) := by dsimp [B']; field_simp [hB.ne']; ring
        rwa [hExp] at h1
      exact hγLe.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hZ1)
        (neg_le_neg (min_le_right _ _)))
    · right
      have htGe1 : 1 ≤ t := not_lt.mp ht1
      let H : ℕ := ⌊t⌋₊
      have hH1 : 1 ≤ H := Nat.le_floor htGe1
      have hHLe : (H : ℝ) ≤ t := Nat.floor_le (by linarith)
      have hHGe : t / 2 ≤ (H : ℝ) := by
        have hLt : t < (H : ℝ) + 1 := Nat.lt_floor_add_one t
        have h1R : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
        linarith
      have hqLe' : (q : ℝ) ≤ C' * γ ^ (-B) :=
        hqLe.trans (mul_le_mul_of_nonneg_right hC'Ge (by positivity))
      have hqLeB' : (q : ℝ) ≤ C' * γ ^ (-B') :=
        hqLe'.trans (mul_le_mul_of_nonneg_left hγNegBLe (by positivity))
      have hHLower : c₁' * γ ^ B' * (Z : ℝ) ≤ (H : ℝ) := by
        have hc1Le : c₁' ≤ c' / (4 * C') := min_le_left _ _
        calc
          c₁' * γ ^ B' * (Z : ℝ) ≤ (c' / (4 * C')) * γ ^ B' * (Z : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc1Le (by positivity)) hZPos.le
          _ = t / 2 := by dsimp [t]; ring
          _ ≤ (H : ℝ) := hHGe
      have hStep : (H : ℝ) * (C₁ * γ ^ (-B) / (Z : ℝ)) ≤ (c' * γ ^ B) / 2 := by
        have hγBB : γ ^ B' * γ ^ (-B) = γ ^ B := by
          rw [← Real.rpow_add hγ0]; dsimp [B']; congr 1; ring
        calc
          (H : ℝ) * (C₁ * γ ^ (-B) / (Z : ℝ))
              ≤ t * (C' * γ ^ (-B) / (Z : ℝ)) :=
                mul_le_mul hHLe
                  (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hC'Ge (by positivity)) hZPos.le)
                  (by positivity) (by linarith)
          _ = (c' / 2) * (γ ^ B' * γ ^ (-B)) := by
                dsimp [t]; field_simp [hZPos.ne', (show C' ≠ 0 by linarith)]
          _ = (c' * γ ^ B) / 2 := by rw [hγBB]; ring
      have hqHLeZ : (q : ℝ) * (H : ℝ) ≤ (Z : ℝ) := by
        have hγBB : γ ^ (-B) * γ ^ B' = γ ^ B := by
          rw [← Real.rpow_add hγ0]; dsimp [B']; congr 1; ring
        calc
          (q : ℝ) * (H : ℝ) ≤ (C' * γ ^ (-B)) * t :=
            mul_le_mul hqLe' hHLe (Nat.cast_nonneg H) (by positivity)
          _ = (c' / 2) * (γ ^ (-B) * γ ^ B') * (Z : ℝ) := by
            dsimp [t]; field_simp [(show C' ≠ 0 by linarith)]
          _ = (c' / 2) * γ ^ B * (Z : ℝ) := by rw [hγBB]
          _ ≤ 1 * 1 * (Z : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hZPos.le
            exact mul_le_mul (by linarith) hγPowB (by positivity) zero_le_one
          _ = (Z : ℝ) := by ring
      have hCorr' : (c' * γ ^ B) * (Z : ℝ) ≤ ‖∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), F j n * ψ n‖ :=
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc'Le (by positivity)) hZPos.le).trans hψCorr
      have hBox := boxAvg_l2_of_stepLipschitz_corr hZ1 hH1 (by positivity)
        (hFSupp j) (fun n _ => hF1 j n) hψ1 hψLip hCorr' hStep
      have hEnergy : c₁' * γ ^ B' * (Z : ℝ) ≤
          ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ), ‖boxAvg q H (F j) x‖ ^ 2 := by
        have hSqPow : (γ ^ B) ^ 2 = γ ^ B' := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hγ0.le]; dsimp [B']; congr 1; ring
        have hDenLe : 4 * ((Z : ℝ) + (q : ℝ) * (H : ℝ)) ≤ 8 * (Z : ℝ) := by linarith
        calc
          c₁' * γ ^ B' * (Z : ℝ) ≤ (c' ^ 2 / 8) * γ ^ B' * (Z : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hZPos.le
          _ = (c' * γ ^ B) ^ 2 * (Z : ℝ) ^ 2 / (8 * (Z : ℝ)) := by
            rw [mul_pow, hSqPow]; field_simp [hZPos.ne']
          _ ≤ (c' * γ ^ B) ^ 2 * (Z : ℝ) ^ 2 / (4 * ((Z : ℝ) + (q : ℝ) * (H : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hDenLe
          _ ≤ ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ), ‖boxAvg q H (F j) x‖ ^ 2 := hBox
      exact ⟨q, H, hq1, hqLeB', hH1, hHLower, hEnergy⟩

/-! ### 3. Modular Helpers for the Full Wave-1 Reduction (`→ PeluseGlobalU2Hyp`) -/

/-- Zero-extended `ℤ`-array matching `f 0` on `[1, N]` and `f i` (`i ≠ 0`) on `[1, M]`. -/
private def extSlot {k : ℕ} (N M : ℕ) (f : Fin (k + 1) → ℕ → ℂ) (i : Fin (k + 1)) (n : ℤ) : ℂ :=
  if i = 0 then
    if n ∈ Finset.Icc (1 : ℤ) (N : ℤ) then f 0 n.toNat else 0
  else
    if n ∈ Finset.Icc (1 : ℤ) (M : ℤ) then f i n.toNat else 0

private lemma extSlot_supp_M {k N M : ℕ} (hNleM : N ≤ M) (f : Fin (k + 1) → ℕ → ℂ)
    (i : Fin (k + 1)) (n : ℤ) (hn : n ∉ Finset.Icc (1 : ℤ) (M : ℤ)) :
    extSlot N M f i n = 0 := by
  unfold extSlot
  by_cases hi0 : i = 0
  · simp only [eq_true hi0, ↓reduceIte]
    have hnN : n ∉ Finset.Icc (1 : ℤ) (N : ℤ) := fun hMem => by
      rcases Finset.mem_Icc.mp hMem with ⟨h1, h2⟩
      exact hn (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
    simp only [eq_false hnN, ↓reduceIte]
  · simp only [eq_false hi0, eq_false hn, ↓reduceIte]

private lemma extSlot_zero_supp {k N M : ℕ} (f : Fin (k + 1) → ℕ → ℂ)
    (n : ℤ) (hn : n ∉ Finset.Icc (1 : ℤ) (N : ℤ)) :
    extSlot N M f 0 n = 0 := by
  unfold extSlot
  simp only [↓reduceIte, eq_false hn]

private lemma norm_extSlot_le_one {k N M : ℕ} (hNleM : N ≤ M) {f : Fin (k + 1) → ℕ → ℂ}
    (hf1 : ∀ i n, 0 < n → n ≤ M → ‖f i n‖ ≤ 1) (i : Fin (k + 1)) (n : ℤ) :
    ‖extSlot N M f i n‖ ≤ 1 := by
  unfold extSlot
  by_cases hi0 : i = 0
  · simp only [eq_true hi0, ↓reduceIte]
    by_cases hn : n ∈ Finset.Icc (1 : ℤ) (N : ℤ)
    · simp only [eq_true hn, ↓reduceIte]
      rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
      exact hf1 0 n.toNat (by omega) (by omega)
    · simp only [eq_false hn, ↓reduceIte, norm_zero]; exact zero_le_one
  · simp only [eq_false hi0, ↓reduceIte]
    by_cases hn : n ∈ Finset.Icc (1 : ℤ) (M : ℤ)
    · simp only [eq_true hn, ↓reduceIte]
      rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
      exact hf1 i n.toNat (by omega) (by omega)
    · simp only [eq_false hn, ↓reduceIte, norm_zero]; exact zero_le_one

/-- Exact equality rewriting the `polyValid` weighted sum via `extSlot`. -/
private lemma valid_sum_eq_extSlot_sum {k N : ℕ} {P : Fin (k + 1) → Polynomial ℤ}
    (hD1 : 1 ≤ PolyDeg P) (hP0 : P 0 = 0) (hNleM : N ≤ (polyScale P * N) / 2)
    (f : Fin (k + 1) → ℕ → ℂ) (w : ℕ → ℂ) :
    let M : ℕ := (polyScale P * N) / 2
    let Y : ℕ := ⌊(N : ℝ) ^ (1 / (PolyDeg P : ℝ))⌋₊
    ∑ z ∈ polyValid P N, w z.2 * ∏ i, f i (polyVal P z i).toNat =
      ∑ y ∈ Finset.Icc 1 Y, w y *
        ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∏ i, extSlot N M f i (x + (P i).eval (y : ℤ)) := by
  intro M Y
  unfold polyValid
  rw [Finset.sum_filter, polyBox, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mul_sum]
  have hIccImg : Finset.Icc (1 : ℤ) (N : ℤ) = (Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ)) := by
    ext z; simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩; omega
  rw [hIccImg, Finset.sum_image (fun a _ b _ hab => by exact_mod_cast hab)]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases hPos : ∀ i, 0 < polyVal P (x, y) i
  · simp only [eq_true hPos, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hMemV : (x, y) ∈ polyValid P N :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hPos⟩
    have hValM := polyVal_mem_Icc_halfX hD1 hMemV i
    rcases Finset.mem_Icc.mp hValM with ⟨h1, h2⟩
    have hValPos : 0 < (x : ℤ) + (P i).eval (y : ℤ) := hPos i
    unfold extSlot
    by_cases hi0 : i = 0
    · subst hi0
      rcases Finset.mem_Icc.mp hx with ⟨hx1, hxN⟩
      have hxI : (x : ℤ) + (P 0).eval (y : ℤ) ∈ Finset.Icc (1 : ℤ) (N : ℤ) := by
        rw [hP0, Polynomial.eval_zero, add_zero]
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [↓reduceIte, eq_true hxI]
      rfl
    · have hxM : (x : ℤ) + (P i).eval (y : ℤ) ∈ Finset.Icc (1 : ℤ) (M : ℤ) := by
        have hToNat : ((x : ℤ) + (P i).eval (y : ℤ)).toNat ≤ M := h2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [eq_false hi0, ↓reduceIte, eq_true hxM]
      rfl
  · simp only [eq_false hPos, ↓reduceIte]
    have hEx : ∃ i, ¬ (0 < polyVal P (x, y) i) := not_forall.mp hPos
    rcases hEx with ⟨i₀, hi₀⟩
    have hProd0 : ∏ i, extSlot N M f i ((x : ℤ) + (P i).eval (y : ℤ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      have hNotM : (x : ℤ) + (P i₀).eval (y : ℤ) ∉ Finset.Icc (1 : ℤ) (M : ℤ) := by
        rw [Finset.mem_Icc]; intro h; dsimp [polyVal] at hi₀; omega
      exact extSlot_supp_M hNleM f i₀ _ hNotM
    rw [hProd0, mul_zero]

/-- Uniform Fourier bound for `extSlot N M f j` covering BOTH `j = 0` (via `PeluseDirectExit`'s
zero-`log M`-loss interval adapter) and `j ≠ 0` directly. -/
private lemma fourier_bound_of_extSlot {k N M : ℕ} {δ : ℝ}
    (hM1 : 1 ≤ M) (hNleM : N ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (j : Fin (k + 1))
    {f : Fin (k + 1) → ℕ → ℂ} (hf1 : ∀ i n, 0 < n → n ≤ M → ‖f i n‖ ≤ 1)
    (hF : ∀ α : ℝ, ‖∑ n ∈ Finset.Icc 1 M, f j n * eC (α * n)‖ ≤ δ * (M : ℝ)) (α : ℝ) :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), extSlot N M f j n * eC (α * (n : ℝ))‖ ≤
      (3 * δ ^ (2 / 3 : ℝ) + 2 / (M : ℝ)) * (M : ℝ) := by
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hIccImg : Finset.Icc (1 : ℤ) (M : ℤ) = (Finset.Icc 1 M).image (fun n : ℕ => (n : ℤ)) := by
    ext z; simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩; omega
  rw [hIccImg, Finset.sum_image (fun x _ y _ hxy => by exact_mod_cast hxy)]
  by_cases hj0 : j = 0
  · subst hj0
    have hDrop :
        ∑ n ∈ Finset.Icc 1 M, extSlot N M f 0 (n : ℤ) * eC (α * ((n : ℤ) : ℝ)) =
          ∑ n ∈ Finset.Icc 1 N, f 0 n * eC (α * (n : ℝ)) := by
      have hSub : Finset.Icc 1 N ⊆ Finset.Icc 1 M := fun n hn =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hNleM⟩
      rw [← Finset.sum_subset hSub]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hnI : (n : ℤ) ∈ Finset.Icc (1 : ℤ) (N : ℤ) := by
          rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        unfold extSlot
        simp only [↓reduceIte, eq_true hnI, Int.cast_natCast]
        rfl
      · intro n _ hnNot
        have hnNotI : (n : ℤ) ∉ Finset.Icc (1 : ℤ) (N : ℤ) := by
          intro hMem; rcases Finset.mem_Icc.mp hMem with ⟨h1, h2⟩
          exact hnNot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [extSlot_zero_supp f _ hnNotI, zero_mul]
    rw [hDrop]
    have hInt := interval_fourier_le_of_global_fourier hM1 le_rfl hNleM hδ0.le hδ1 α
      (fun n hn => hf1 0 n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2) hF
    have hEqR : 3 * (M : ℝ) * δ ^ (2 / 3 : ℝ) + 2 =
        (3 * δ ^ (2 / 3 : ℝ) + 2 / (M : ℝ)) * (M : ℝ) := by
      field_simp [hMPos.ne']
    rwa [hEqR] at hInt
  · have hEqM :
        ∑ n ∈ Finset.Icc 1 M, extSlot N M f j (n : ℤ) * eC (α * ((n : ℤ) : ℝ)) =
          ∑ n ∈ Finset.Icc 1 M, f j n * eC (α * (n : ℝ)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnI : (n : ℤ) ∈ Finset.Icc (1 : ℤ) (M : ℤ) := by
        rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      unfold extSlot
      simp only [eq_false hj0, ↓reduceIte, eq_true hnI, Int.cast_natCast]
      rfl
    rw [hEqM]
    have hδLe : δ ≤ 3 * δ ^ (2 / 3 : ℝ) + 2 / (M : ℝ) := by
      have h1 : δ ≤ δ ^ (2 / 3 : ℝ) := by
        calc
          δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
          _ ≤ δ ^ (2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by norm_num)
      have h2 : 0 ≤ δ ^ (2 / 3 : ℝ) := Real.rpow_nonneg hδ0.le _
      have h3 : 0 ≤ 2 / (M : ℝ) := by positivity
      linarith
    exact (hF α).trans (mul_le_mul_of_nonneg_right hδLe hMPos.le)

/-- Quantitative closing step (Step 3 pigeonhole + Step 4 autocorrelation Parseval):
given `GoodH` with `|GoodH| ≥ 2 γ M`, shared `H₀ ≥ t₀ / 2`, and per-`h` `q_h ∈ [1, Q_max]`
box-average energy `≥ (c' / 4) γ^B M`, derives the final power bound on `ρ`. -/
private lemma rho_bound_of_pigeonhole_energy
    {N M K : ℕ} {B C' c' δ ρ cFinal : ℝ}
    (hM3 : 3 ≤ M) (hNleM : N ≤ M) (hK1 : 1 ≤ K) (hMeq : M = K * N)
    (hB : 0 < B) (hC'1 : 1 ≤ C') (hc'Pos : 0 < c')
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hρPos : 0 < ρ) (hρLe1 : ρ ≤ 1)
    (hcFinalPos : 0 < cFinal)
    (hcFinalLe23 : cFinal ≤ 2 * (2 / (2 + 7 * B)) / 3)
    {u : ℤ → ℂ} (huSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (M : ℤ) → u n = 0)
    (hu1 : ∀ n : ℤ, ‖u n‖ ≤ 1)
    (hFourierU : ∀ α : ℝ,
      ‖∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), u n * eC (α * (n : ℝ))‖ ≤
        (3 * δ ^ (2 / 3 : ℝ) + 2 / (M : ℝ)) * (M : ℝ))
    {GoodH : Finset ℤ} (hGoodSub : GoodH ⊆ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1))
    (hGoodCard : ρ ^ 2 * (N : ℝ) / 2 ≤ (GoodH.card : ℝ))
    {H₀ : ℕ} (hH₀1 : 1 ≤ H₀)
    (hH₀Ge : (c' * Real.sqrt c' / 2) * (ρ ^ 2 / (4 * (K : ℝ))) ^ (3 * B / 2) * (M : ℝ) / 2 ≤ (H₀ : ℝ))
    (hGoodBox : ∀ h ∈ GoodH,
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ ⌊C' * (ρ ^ 2 / (4 * (K : ℝ))) ^ (-B)⌋₊ ∧
        (c' / 4) * (ρ ^ 2 / (4 * (K : ℝ))) ^ B * (M : ℝ) ≤
          ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H₀ : ℤ)) (M : ℤ),
            ‖boxAvg q H₀ (fun n => u n * star (u (n + h))) x‖ ^ 2) :
    let expDen : ℝ := 2 + 7 * B
    let p : ℝ := 2 / expDen
    let A_const : ℝ := (c' ^ 2 * Real.sqrt c') / (8 * C')
    ρ ≤ Real.sqrt (4 * (K : ℝ)) * (A_const⁻¹) ^ (1 / expDen) * (2 * 3 ^ p) *
      (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal)) := by
  intro expDen p A_const
  have hM1 : 1 ≤ M := by omega
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hKPos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hexpDenPos : 0 < expDen := by dsimp [expDen]; linarith
  have hpPos : 0 < p := by dsimp [p]; positivity
  have hpLe1 : p ≤ 1 := by dsimp [p, expDen]; rw [div_le_one hexpDenPos]; linarith
  have hAPos : 0 < A_const := by dsimp [A_const]; positivity
  have hcFinalLeP : cFinal ≤ p := hcFinalLe23.trans (by linarith)
  let γ : ℝ := ρ ^ 2 / (4 * (K : ℝ))
  have hγPos : 0 < γ := by dsimp [γ]; positivity
  have hγLe1 : γ ≤ 1 := by
    dsimp [γ]
    have hKGe1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hρSq : ρ ^ 2 ≤ 1 := by nlinarith
    rw [div_le_one (by positivity)]; nlinarith
  let Q_max : ℕ := ⌊C' * γ ^ (-B)⌋₊
  have hγNegB1 : 1 ≤ γ ^ (-B) := by
    rw [Real.rpow_neg hγPos.le, one_le_inv₀ (Real.rpow_pos_of_pos hγPos B)]
    exact Real.rpow_le_one hγPos.le hγLe1 hB.le
  have hQ1 : 1 ≤ Q_max := Nat.le_floor (by rw [Nat.cast_one]; nlinarith)
  have hQPos : (0 : ℝ) < (Q_max : ℝ) := by exact_mod_cast (show 0 < Q_max by omega)
  have hQLe : (Q_max : ℝ) ≤ C' * γ ^ (-B) := Nat.floor_le (by positivity)
  have hGoodBox' : ∀ h ∈ GoodH,
      ∃ q : ℕ, q ∈ Finset.Icc 1 Q_max ∧
        (c' / 4) * γ ^ B * (M : ℝ) ≤
          ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H₀ : ℤ)) (M : ℤ),
            ‖boxAvg q H₀ (fun n => u n * star (u (n + h))) x‖ ^ 2 := by
    intro h hh
    rcases hGoodBox h hh with ⟨q, hq1, hqQ, hE⟩
    exact ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqQ⟩, hE⟩
  choose qOf hqMem hqEnergy using hGoodBox'
  let fib (q : ℕ) : Finset ℤ := GoodH.filter (fun h => ∃ hh : h ∈ GoodH, qOf h hh = q)
  have hCover : GoodH ⊆ (Finset.Icc 1 Q_max).biUnion fib := by
    intro h hh
    rw [Finset.mem_biUnion]
    exact ⟨qOf h hh, hqMem h hh, Finset.mem_filter.mpr ⟨hh, hh, rfl⟩⟩
  have hQne : (Finset.Icc 1 Q_max).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hQ1⟩⟩
  obtain ⟨q₀, hq₀Mem, hq₀Max⟩ := Finset.exists_max_image (Finset.Icc 1 Q_max) (fun q => (fib q).card) hQne
  have hFibCard : (GoodH.card : ℝ) ≤ (Q_max : ℝ) * ((fib q₀).card : ℝ) := by
    have hNat : GoodH.card ≤ Q_max * (fib q₀).card := by
      calc
        GoodH.card ≤ ((Finset.Icc 1 Q_max).biUnion fib).card := Finset.card_le_card hCover
        _ ≤ ∑ q ∈ Finset.Icc 1 Q_max, (fib q).card := Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ Finset.Icc 1 Q_max, (fib q₀).card := Finset.sum_le_sum fun q hq => hq₀Max q hq
        _ = Q_max * (fib q₀).card := by
          have hC : (Finset.Icc 1 Q_max).card = Q_max := by rw [Nat.card_Icc]; omega
          simp [hC]
    exact_mod_cast hNat
  have hq₀1 : 1 ≤ q₀ := (Finset.mem_Icc.mp hq₀Mem).1
  let η' : ℝ := 3 * δ ^ (2 / 3 : ℝ) + 2 / (M : ℝ)
  have hη'Pos : 0 ≤ η' := by dsimp [η']; positivity
  have hUpperEnergy := sum_boxAvg_diff_l2_le_of_fourier_bound hM1 hq₀1 hH₀1 huSupp
    (fun n _ => hu1 n) hFourierU
  have hFibSub : fib q₀ ⊆ Finset.Icc (1 - (M : ℤ)) ((M : ℤ) - 1) := by
    intro h hh
    have hhN := hGoodSub (Finset.mem_filter.mp hh).1
    rcases Finset.mem_Icc.mp hhN with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hLowerEnergy :
      ((fib q₀).card : ℝ) * ((c' / 4) * γ ^ B * (M : ℝ)) ≤
        η' ^ 2 * (M : ℝ) ^ 3 / (H₀ : ℝ) := by
    calc
      ((fib q₀).card : ℝ) * ((c' / 4) * γ ^ B * (M : ℝ))
          = ∑ _h ∈ fib q₀, ((c' / 4) * γ ^ B * (M : ℝ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ fib q₀, ∑ x ∈ Finset.Icc (1 - (q₀ : ℤ) * (H₀ : ℤ)) (M : ℤ),
            ‖boxAvg q₀ H₀ (fun n => u n * star (u (n + h))) x‖ ^ 2 := by
            refine Finset.sum_le_sum fun h hh => ?_
            rcases (Finset.mem_filter.mp hh).2 with ⟨hhG, rfl⟩
            exact hqEnergy h hhG
      _ ≤ ∑ h ∈ Finset.Icc (1 - (M : ℤ)) ((M : ℤ) - 1),
            ∑ x ∈ Finset.Icc (1 - (q₀ : ℤ) * (H₀ : ℤ)) (M : ℤ),
              ‖boxAvg q₀ H₀ (fun n => u n * star (u (n + h))) x‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hFibSub
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ η' ^ 2 * (M : ℝ) ^ 3 / (H₀ : ℝ) := hUpperEnergy
  have hMainIneq : A_const * γ ^ (expDen / 2) ≤ η' ^ 2 := by
    have hGoodM : 2 * γ * (M : ℝ) ≤ (GoodH.card : ℝ) := by
      have hEq : 2 * γ * (M : ℝ) = ρ ^ 2 * (N : ℝ) / 2 := by
        dsimp [γ]; rw [hMeq]; push_cast
        field_simp [hKPos.ne']; ring
      rw [hEq]; exact hGoodCard
    have hFibLo : (2 * γ * (M : ℝ)) / (C' * γ ^ (-B)) ≤ ((fib q₀).card : ℝ) := by
      calc
        (2 * γ * (M : ℝ)) / (C' * γ ^ (-B))
            ≤ (GoodH.card : ℝ) / (Q_max : ℝ) := by
              have h1 : (2 * γ * (M : ℝ)) / (C' * γ ^ (-B)) ≤ (2 * γ * (M : ℝ)) / (Q_max : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hQPos hQLe
              exact h1.trans (div_le_div_of_nonneg_right hGoodM hQPos.le)
        _ ≤ ((fib q₀).card : ℝ) := (div_le_iff₀ hQPos).mpr (by linarith)
    have hH₀Pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (show 0 < H₀ by omega)
    have hMulH₀ : ((fib q₀).card : ℝ) * ((c' / 4) * γ ^ B * (M : ℝ)) * (H₀ : ℝ) ≤
        η' ^ 2 * (M : ℝ) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right hLowerEnergy hH₀Pos.le
      rwa [div_mul_cancel₀ _ hH₀Pos.ne'] at h1
    have hLHS :
        A_const * γ ^ (expDen / 2) * (M : ℝ) ^ 3 ≤
          ((fib q₀).card : ℝ) * ((c' / 4) * γ ^ B * (M : ℝ)) * (H₀ : ℝ) := by
      have h1 :
          ((2 * γ * (M : ℝ)) / (C' * γ ^ (-B))) * ((c' / 4) * γ ^ B * (M : ℝ)) *
              ((c' * Real.sqrt c' / 2) * γ ^ (3 * B / 2) * (M : ℝ) / 2) ≤
            ((fib q₀).card : ℝ) * ((c' / 4) * γ ^ B * (M : ℝ)) * (H₀ : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hFibLo (by positivity)) hH₀Ge
          (by positivity) (by positivity)
      have hPow : γ * (γ ^ (-B))⁻¹ * γ ^ B * γ ^ (3 * B / 2) = γ ^ (expDen / 2) := by
        calc
          γ * (γ ^ (-B))⁻¹ * γ ^ B * γ ^ (3 * B / 2)
              = γ ^ (1 : ℝ) * γ ^ B * γ ^ B * γ ^ (3 * B / 2) := by
                rw [Real.rpow_one, ← Real.rpow_neg hγPos.le, neg_neg]
          _ = γ ^ (1 + B + B + 3 * B / 2) := by
                rw [← Real.rpow_add hγPos, ← Real.rpow_add hγPos, ← Real.rpow_add hγPos]
          _ = γ ^ (expDen / 2) := by congr 1; dsimp [expDen]; ring
      have hEq :
          ((2 * γ * (M : ℝ)) / (C' * γ ^ (-B))) * ((c' / 4) * γ ^ B * (M : ℝ)) *
              ((c' * Real.sqrt c' / 2) * γ ^ (3 * B / 2) * (M : ℝ) / 2) =
            A_const * γ ^ (expDen / 2) * (M : ℝ) ^ 3 := by
        dsimp [A_const]
        rw [← hPow]
        have hC'Ne : C' ≠ 0 := by linarith
        have hγNe : γ ^ (-B) ≠ 0 := (Real.rpow_pos_of_pos hγPos (-B)).ne'
        field_simp [hC'Ne, hγNe]; ring
      rwa [hEq] at h1
    exact le_of_mul_le_mul_right (hLHS.trans hMulH₀) (by positivity)
  have hγPowLe : γ ^ (expDen / 2) ≤ A_const⁻¹ * η' ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hMainIneq (inv_nonneg.mpr hAPos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hAPos.ne', one_mul] at h1
  have hγBound : γ ≤ (A_const⁻¹) ^ (2 / expDen) * η' ^ (2 * p) := by
    have h1 := Real.rpow_le_rpow (by positivity) hγPowLe (show 0 ≤ 2 / expDen by positivity)
    rw [← Real.rpow_mul hγPos.le, Real.mul_rpow (by positivity) (sq_nonneg η')] at h1
    have hE1 : expDen / 2 * (2 / expDen) = 1 := by field_simp [hexpDenPos.ne']
    have hE2 : (η' ^ 2) ^ (2 / expDen) = η' ^ (2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hη'Pos]
      dsimp [p]
    rwa [hE1, Real.rpow_one, hE2] at h1
  have hρSq : ρ ^ 2 ≤ (4 * (K : ℝ) * (A_const⁻¹) ^ (2 / expDen)) * η' ^ (2 * p) := by
    have h1 := mul_le_mul_of_nonneg_left hγBound (show (0 : ℝ) ≤ 4 * (K : ℝ) by positivity)
    dsimp [γ] at h1
    have hCancel : 4 * (K : ℝ) * (ρ ^ 2 / (4 * (K : ℝ))) = ρ ^ 2 := by field_simp [hKPos.ne']
    linarith
  have hρη' : ρ ≤ Real.sqrt (4 * (K : ℝ)) * (A_const⁻¹) ^ (1 / expDen) * η' ^ p := by
    have hRoot := Real.sqrt_le_sqrt hρSq
    rw [Real.sqrt_sq hρPos.le, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)] at hRoot
    have hS1 : Real.sqrt ((A_const⁻¹) ^ (2 / expDen)) = (A_const⁻¹) ^ (1 / expDen) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (inv_nonneg.mpr hAPos.le)]
      congr 1; ring
    have hS2 : Real.sqrt (η' ^ (2 * p)) = η' ^ p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hη'Pos]
      congr 1; ring
    rwa [hS1, hS2] at hRoot
  have hLogGe1 : 1 ≤ Real.log (M : ℝ) := log_ge_one_of_ge_three hM3
  have hLogLeM : Real.log (M : ℝ) ≤ (M : ℝ) :=
    (Real.log_le_sub_one_of_pos hMPos).trans (by linarith)
  have hPowToLog : (M : ℝ) ^ (-p) ≤ (Real.log (M : ℝ)) ^ (-cFinal) := by
    calc
      (M : ℝ) ^ (-p) ≤ (M : ℝ) ^ (-cFinal) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (neg_le_neg hcFinalLeP)
      _ ≤ (Real.log (M : ℝ)) ^ (-cFinal) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hLogLeM (by linarith)
  have hη'p : η' ^ p ≤ (2 * 3 ^ p) * (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal)) := by
    have hSub := rpow_add_le_two_mul (show 0 ≤ 3 * δ ^ (2 / 3 : ℝ) by positivity)
      (show 0 ≤ 2 / (M : ℝ) by positivity) hpPos hpLe1
    have hTerm1 : (3 * δ ^ (2 / 3 : ℝ)) ^ p ≤ 3 ^ p * δ ^ cFinal := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδ0.le _),
        ← Real.rpow_mul hδ0.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hcLe : cFinal ≤ 2 / 3 * p := by linarith
      exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hcLe
    have hTerm2 : (2 / (M : ℝ)) ^ p ≤ 3 ^ p * (Real.log (M : ℝ)) ^ (-cFinal) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hMPos.le),
        ← Real.rpow_neg_one (M : ℝ), ← Real.rpow_mul hMPos.le]
      have h23 : (2 : ℝ) ^ p ≤ 3 ^ p :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) hpPos.le
      have hNeg : (-1 : ℝ) * p = -p := by ring
      rw [hNeg]
      exact mul_le_mul h23 hPowToLog (by positivity) (by positivity)
    calc
      η' ^ p ≤ 2 * ((3 * δ ^ (2 / 3 : ℝ)) ^ p + (2 / (M : ℝ)) ^ p) := hSub
      _ ≤ 2 * (3 ^ p * δ ^ cFinal + 3 ^ p * (Real.log (M : ℝ)) ^ (-cFinal)) :=
        mul_le_mul_of_nonneg_left (add_le_add hTerm1 hTerm2) (by norm_num)
      _ = (2 * 3 ^ p) * (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal)) := by ring
  calc
    ρ ≤ Real.sqrt (4 * (K : ℝ)) * (A_const⁻¹) ^ (1 / expDen) * η' ^ p := hρη'
    _ ≤ Real.sqrt (4 * (K : ℝ)) * (A_const⁻¹) ^ (1 / expDen) *
          ((2 * 3 ^ p) * (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal))) :=
        mul_le_mul_of_nonneg_left hη'p (by positivity)
    _ = Real.sqrt (4 * (K : ℝ)) * (A_const⁻¹) ^ (1 / expDen) * (2 * 3 ^ p) *
          (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal)) := by ring

/-- Single-shift reblocking step: transfers a variable-window `H` energy lower bound `≥ c' γ^B M`
to the shared window `H₀ ≤ (c' √c' / 2) γ^(3B/2) M` losing at most a factor of `1/4`. -/
private lemma reblock_boxAvg_half_energy {M q H₀ H : ℕ} {B c' γ : ℝ}
    (hH₀1 : 1 ≤ H₀) (hB : 0 < B) (hc'Pos : 0 < c') (hc'Le1 : c' ≤ 1)
    (hγPos : 0 < γ) (hγLe1 : γ ≤ 1)
    (hH₀Le : (H₀ : ℝ) ≤ (c' * Real.sqrt c' / 2) * γ ^ (3 * B / 2) * (M : ℝ))
    (hHLo : c' * γ ^ B * (M : ℝ) ≤ (H : ℝ))
    {F : ℤ → ℂ} (hFSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (M : ℤ) → F n = 0)
    (hF1 : ∀ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), ‖F n‖ ≤ 1)
    (hELo : c' * γ ^ B * (M : ℝ) ≤
      ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (M : ℤ), ‖boxAvg q H F x‖ ^ 2) :
    (c' / 4) * γ ^ B * (M : ℝ) ≤
      ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H₀ : ℤ)) (M : ℤ), ‖boxAvg q H₀ F x‖ ^ 2 := by
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  by_cases hMzero : M = 0
  · subst hMzero; simp only [Nat.cast_zero, mul_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hγB2 : γ ^ (3 * B / 2) ≤ γ ^ B :=
    Real.rpow_le_rpow_of_exponent_ge hγPos hγLe1 (by linarith)
  have hSqrtLe : Real.sqrt c' ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hc'Le1
  have hα₀Le : c' * Real.sqrt c' / 2 ≤ c' := by nlinarith
  have hH₀LeH : H₀ ≤ H := by
    have hR : (H₀ : ℝ) ≤ (H : ℝ) := by
      calc
        (H₀ : ℝ) ≤ (c' * Real.sqrt c' / 2) * γ ^ (3 * B / 2) * (M : ℝ) := hH₀Le
        _ ≤ c' * γ ^ B * (M : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hα₀Le hγB2 (by positivity) hc'Pos.le) hM0
        _ ≤ (H : ℝ) := hHLo
    exact_mod_cast hR
  have hReb := boxAvg_reblock_l2_le (q := q) hH₀1 hH₀LeH hFSupp hF1
  have hTailHalf : ((H₀ : ℝ) / (H : ℝ)) * Real.sqrt (M : ℝ) ≤
      (1 / 2) * Real.sqrt (c' * γ ^ B * (M : ℝ)) := by
    have hRatio : (H₀ : ℝ) / (H : ℝ) ≤ (Real.sqrt c' / 2) * γ ^ (B / 2) := by
      have hNum : (H₀ : ℝ) ≤ (Real.sqrt c' / 2) * γ ^ (B / 2) * (c' * γ ^ B * (M : ℝ)) := by
        have hPow : γ ^ (B / 2) * γ ^ B = γ ^ (3 * B / 2) := by
          rw [← Real.rpow_add hγPos]; congr 1; ring
        have hEq : (Real.sqrt c' / 2) * γ ^ (B / 2) * (c' * γ ^ B * (M : ℝ)) =
            (c' * Real.sqrt c' / 2) * γ ^ (3 * B / 2) * (M : ℝ) := by
          rw [← hPow]; ring
        rw [hEq]; exact hH₀Le
      have hDenPos : 0 < c' * γ ^ B * (M : ℝ) := by positivity
      calc
        (H₀ : ℝ) / (H : ℝ) ≤ (H₀ : ℝ) / (c' * γ ^ B * (M : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg H₀) hDenPos hHLo
        _ ≤ (Real.sqrt c' / 2) * γ ^ (B / 2) := (div_le_iff₀ hDenPos).mpr hNum
    have hSqrtProd : Real.sqrt (c' * γ ^ B * (M : ℝ)) =
        Real.sqrt c' * γ ^ (B / 2) * Real.sqrt (M : ℝ) := by
      have hB2 : B * (1 / 2 : ℝ) = B / 2 := by ring
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hc'Pos.le,
        Real.sqrt_eq_rpow (γ ^ B), ← Real.rpow_mul hγPos.le, hB2]
    rw [hSqrtProd]
    have h1 := mul_le_mul_of_nonneg_right hRatio (Real.sqrt_nonneg (M : ℝ))
    linarith
  have hSqrtLo : (1 / 2) * Real.sqrt (c' * γ ^ B * (M : ℝ)) ≤
      Real.sqrt (∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H₀ : ℤ)) (M : ℤ), ‖boxAvg q H₀ F x‖ ^ 2) := by
    have h1 := Real.sqrt_le_sqrt hELo
    linarith
  have hSq := pow_le_pow_left₀ (by positivity) hSqrtLo 2
  rw [mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hSq
  linarith

/-- Per-slot Wave-1 reduction: for a fixed top-degree slot `j`, `UnweightedTopSlotBoxAvgHyp`
implies the full arbitrarily-weighted global-Fourier cancellation bound. -/
private lemma peluseGlobalU2_for_j_of_unweightedBoxAvg
    (hBox : UnweightedTopSlotBoxAvgHyp)
    {k : ℕ} (P : Fin (k + 1) → Polynomial ℤ)
    (hk : 1 ≤ k) (hP0 : P 0 = 0) (hInj : Function.Injective P) (hEval0 : ∀ i, (P i).eval 0 = 0)
    (hG : DistinctDegCond P) (j : Fin (k + 1))
    (hjTop : ∀ i, i ≠ j → (P j - P i).natDegree = PolyDeg P) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let M : ℕ := (polyScale P * N) / 2
      ∀ (f : Fin (k + 1) → ℕ → ℂ) (w : ℕ → ℂ) (δ : ℝ),
        0 < δ → δ ≤ 1 →
        (∀ i n, 0 < n → n ≤ M → ‖f i n‖ ≤ 1) → (∀ y, ‖w y‖ ≤ 1) →
        (∀ α : ℝ, ‖∑ n ∈ Finset.Icc 1 M, f j n * eC (α * n)‖ ≤ δ * (M : ℝ)) →
        ‖∑ z ∈ polyValid P N, w z.2 * ∏ i, f i (polyVal P z i).toNat‖ ≤
          ((polyBox P N).card : ℝ) * C * (δ ^ c + (Real.log (M : ℝ)) ^ (-c)) := by
  have hD1 : 1 ≤ PolyDeg P := polyDeg_pos hk hP0 hInj hEval0
  obtain ⟨b, hbj, hbDist, hbStrict, hDegQ⟩ :=
    exists_distinctDeg_base_ne_pos hk hP0 hInj hEval0 hG hjTop
  let Q : Fin (k + 1) → Polynomial ℤ := fun i => P i - P b
  let K : ℕ := polyScale P / 2
  have hScale16 : 16 ≤ polyScale P := polyScale_ge_16 P
  have hK8 : 8 ≤ K := by dsimp [K]; omega
  have hK1 : 1 ≤ K := by omega
  have hEven : 2 * K = polyScale P := by
    have h1 := two_mul_half_polyScale_mul P 1
    simp only [mul_one] at h1
    exact h1
  have hMQ : ∀ N : ℕ, (polyScale P * N) / 2 = K * N := fun N => by
    have h1 : polyScale P * N = 2 * (K * N) := by rw [← hEven]; ring
    rw [h1, Nat.mul_div_right _ (by norm_num)]
  have hQb : Q b = 0 := sub_self _
  have hQInj : Function.Injective Q := fun i₁ i₂ hEq => hInj (sub_left_inj.mp hEq)
  have hQEval0 : ∀ i, (Q i).eval 0 = 0 := fun i => by
    dsimp [Q]; rw [Polynomial.eval_sub, hEval0 i, hEval0 b, sub_self]
  obtain ⟨C₁, B, c₁, c₀, hC₁, hB, hc₁, hc₀, N₀, hUnw⟩ :=
    hBox k Q b j K hk hK1 hbj hQb hQInj hQEval0 hbDist hbStrict
  let C' : ℝ := max C₁ 1
  let c' : ℝ := min c₁ 1
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'Ge : C₁ ≤ C' := le_max_left _ _
  have hc'Pos : 0 < c' := lt_min hc₁ zero_lt_one
  have hc'Le1 : c' ≤ 1 := min_le_right _ _
  have hc'Le : c' ≤ c₁ := min_le_left _ _
  let α₀ : ℝ := c' * Real.sqrt c' / 2
  have hα₀Pos : 0 < α₀ := by dsimp [α₀]; positivity
  have hα₀Le : α₀ ≤ c' := by
    dsimp [α₀]
    have hSqrtLe : Real.sqrt c' ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hc'Le1
    nlinarith
  let expDen : ℝ := 2 + 7 * B
  let p : ℝ := 2 / expDen
  have hexpDenPos : 0 < expDen := by dsimp [expDen]; linarith
  have hpPos : 0 < p := by dsimp [p]; positivity
  let cFinal : ℝ := min (min (c₀ / 2) (1 / (3 * B))) (2 * p / 3)
  have hcFinalPos : 0 < cFinal := by dsimp [cFinal]; positivity
  let C_b1 : ℝ := Real.sqrt (4 * (K : ℝ))
  let C_b2a : ℝ := Real.sqrt (4 * (K : ℝ) * (1 / α₀) ^ (2 / (3 * B)))
  let A_const : ℝ := (c' ^ 2 * Real.sqrt c') / (8 * C')
  let C_b2b : ℝ := Real.sqrt (4 * (K : ℝ)) * (A_const⁻¹) ^ (1 / expDen) * (2 * 3 ^ p)
  let CFinal : ℝ := max (max C_b1 C_b2a) (max C_b2b 1)
  have hCFinalPos : 0 < CFinal :=
    lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨CFinal, cFinal, hCFinalPos, hcFinalPos, max N₀ 3, ?_⟩
  intro N hN M f w δ hδ0 hδ1 hf1 hw1 hF
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hMeq : M = K * N := hMQ N
  have hM3 : 3 ≤ M := by rw [hMeq]; nlinarith
  have hM1 : 1 ≤ M := by omega
  have hNleM : N ≤ M := by rw [hMeq]; nlinarith
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let Y : ℕ := ⌊(N : ℝ) ^ (1 / (PolyDeg P : ℝ))⌋₊
  have hY1 : 1 ≤ Y := Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hN1) (by positivity))
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hBoxCard : ((polyBox P N).card : ℝ) = (N : ℝ) * (Y : ℝ) := by
    have hC : (polyBox P N).card = N * Y := by
      unfold polyBox; rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
      dsimp [Y]
    exact_mod_cast hC
  have hLogGe1 : 1 ≤ Real.log (M : ℝ) := log_ge_one_of_ge_three hM3
  have hLogLeM : Real.log (M : ℝ) ≤ (M : ℝ) :=
    (Real.log_le_sub_one_of_pos hMPos).trans (by linarith)
  have hPowToLog : ∀ r : ℝ, cFinal ≤ r → (M : ℝ) ^ (-r) ≤ (Real.log (M : ℝ)) ^ (-cFinal) := by
    intro r hr
    calc
      (M : ℝ) ^ (-r) ≤ (M : ℝ) ^ (-cFinal) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (neg_le_neg hr)
      _ ≤ (Real.log (M : ℝ)) ^ (-cFinal) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hLogLeM (by linarith)
  let u := extSlot N M f
  have huSuppM := extSlot_supp_M hNleM f
  have hu0Supp := extSlot_zero_supp (N := N) (M := M) f
  have hu1 := norm_extSlot_le_one hNleM hf1
  have hSumEq := valid_sum_eq_extSlot_sum hD1 hP0 hNleM f w
  let ρ : ℝ := ((N : ℝ) * (Y : ℝ))⁻¹ *
    ‖∑ y ∈ Finset.Icc 1 Y, w y *
      ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∏ i, u i (x + (P i).eval (y : ℤ))‖
  suffices hρBound : ρ ≤ CFinal * (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal)) by
    rw [hSumEq, hBoxCard]
    have h1 := mul_le_mul_of_nonneg_left hρBound (mul_nonneg hNPos.le hYPos.le)
    have hCancel : ((N : ℝ) * (Y : ℝ)) * ρ =
        ‖∑ y ∈ Finset.Icc 1 Y, w y *
          ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∏ i, u i (x + (P i).eval (y : ℤ))‖ := by
      dsimp [ρ]; field_simp [hNPos.ne', hYPos.ne']
    linarith
  have hρNonneg : 0 ≤ ρ := by dsimp [ρ]; positivity
  by_cases hρ0 : ρ = 0
  · rw [hρ0]; positivity
  have hρPos : 0 < ρ := lt_of_le_of_ne hρNonneg (Ne.symm hρ0)
  have hρLe1 : ρ ≤ 1 := by
    dsimp [ρ]
    calc
      ((N : ℝ) * (Y : ℝ))⁻¹ *
          ‖∑ y ∈ Finset.Icc 1 Y, w y *
            ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∏ i, u i (x + (P i).eval (y : ℤ))‖
          ≤ ((N : ℝ) * (Y : ℝ))⁻¹ *
              ∑ y ∈ Finset.Icc 1 Y, ∑ _x ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_))
              (inv_nonneg.mpr (mul_nonneg hNPos.le hYPos.le))
            rw [norm_mul]
            refine (mul_le_of_le_one_left (norm_nonneg _) (hw1 y)).trans
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
                prod_norm_le_one Finset.univ _ fun i _ => hu1 i _))
      _ = 1 := by
            have hCN : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by rw [Int.card_Icc]; omega
            have hCY : (Finset.Icc 1 Y).card = Y := by rw [Nat.card_Icc]; omega
            simp only [Finset.sum_const, hCN, hCY, nsmul_eq_mul, mul_one]
            field_simp [hNPos.ne', hYPos.ne']
  obtain ⟨_, hGoodCard⟩ := good_shifts_card_lower hN1 hY1 hP0 hu0Supp hu1 hw1
  let Λ : ℤ → ℂ := fun h =>
    ((((N : ℝ) * (Y : ℝ))⁻¹ : ℝ) : ℂ) *
      ∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∏ i, (u i (x + (P i).eval (y : ℤ)) * star (u i (x + (P i).eval (y : ℤ) + h)))
  let GoodH := (Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)).filter (fun h => ρ ^ 2 / 4 ≤ ‖Λ h‖)
  let γ : ℝ := ρ ^ 2 / (4 * (K : ℝ))
  have hγPos : 0 < γ := by dsimp [γ]; positivity
  have hγLe1 : γ ≤ 1 := by
    dsimp [γ]
    have hKGe1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hρSq : ρ ^ 2 ≤ 1 := by nlinarith
    rw [div_le_one (by positivity)]; nlinarith
  have hUnwForH (h : ℤ) (hh : h ∈ GoodH) :
      γ ≤ (M : ℝ) ^ (-c₀) ∨
      ∃ q H : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C₁ * γ ^ (-B) ∧
        1 ≤ H ∧ c₁ * γ ^ B * (M : ℝ) ≤ (H : ℝ) ∧
        c₁ * γ ^ B * (M : ℝ) ≤
          ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (M : ℤ),
            ‖boxAvg q H (fun n => u j n * star (u j (n + h))) x‖ ^ 2 := by
    let F_h : Fin (k + 1) → ℤ → ℂ := fun i n => u i n * star (u i (n + h))
    have hFh1 : ∀ i n, ‖F_h i n‖ ≤ 1 := fun i n => by
      change ‖u i n * star (u i (n + h))‖ ≤ 1
      rw [norm_mul, norm_star]
      exact (mul_le_mul (hu1 i n) (hu1 i (n + h)) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hFhSuppM : ∀ i n, n ∉ Finset.Icc (1 : ℤ) (M : ℤ) → F_h i n = 0 := fun i n hn => by
      change u i n * star (u i (n + h)) = 0; dsimp only [u]; rw [huSuppM i n hn, zero_mul]
    have hFh0Supp : ∀ n, n ∉ Finset.Icc (1 : ℤ) (N : ℤ) → F_h 0 n = 0 := fun n hn => by
      change u 0 n * star (u 0 (n + h)) = 0; dsimp only [u]; rw [hu0Supp n hn, zero_mul]
    have hΛLo : ρ ^ 2 / 4 ≤ ‖Λ h‖ := (Finset.mem_filter.mp hh).2
    have hRebSum :
        ∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ i, F_h i (x + (P i).eval (y : ℤ)) =
          ∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (M : ℤ),
            ∏ i, F_h i (x + (Q i).eval (y : ℤ)) :=
      Finset.sum_congr rfl fun y _ => unweighted_diff_rebase_eq hP0 hFh0Supp (hFhSuppM b)
    have hCorr : γ * ((M : ℝ) * (Y : ℝ)) ≤
        ‖∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (M : ℤ),
          ∏ i, F_h i (x + (Q i).eval (y : ℤ))‖ := by
      have hMul := mul_le_mul_of_nonneg_right hΛLo (mul_nonneg hNPos.le hYPos.le)
      dsimp only [Λ] at hMul
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (mul_nonneg hNPos.le hYPos.le))] at hMul
      have hCancel : ((N : ℝ) * (Y : ℝ))⁻¹ *
          ‖∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ i, F_h i (x + (P i).eval (y : ℤ))‖ * ((N : ℝ) * (Y : ℝ)) =
          ‖∑ y ∈ Finset.Icc 1 Y, ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ i, F_h i (x + (P i).eval (y : ℤ))‖ := by
        field_simp [hNPos.ne', hYPos.ne']
      rw [hCancel, hRebSum] at hMul
      have hEqLHS : γ * ((M : ℝ) * (Y : ℝ)) = ρ ^ 2 / 4 * ((N : ℝ) * (Y : ℝ)) := by
        dsimp [γ]; rw [hMeq]; push_cast
        have hKPos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
        field_simp [hKPos.ne']
      rwa [hEqLHS]
    have hRes := hUnw N hN0 F_h γ hγPos hγLe1 hFh1 (by rw [← hMeq]; exact hFhSuppM)
      (by rw [← hMeq, hDegQ]; exact hCorr)
    simpa only [← hMeq] using hRes
  by_cases hBranch1 : γ ≤ (M : ℝ) ^ (-c₀)
  · have hρSq : ρ ^ 2 ≤ 4 * (K : ℝ) * (M : ℝ) ^ (-c₀) := by
      have h1 := mul_le_mul_of_nonneg_left hBranch1 (show (0 : ℝ) ≤ 4 * (K : ℝ) by positivity)
      dsimp [γ] at h1
      have hKPos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      have hCancel : 4 * (K : ℝ) * (ρ ^ 2 / (4 * (K : ℝ))) = ρ ^ 2 := by field_simp [hKPos.ne']
      linarith
    have hρ1 : ρ ≤ C_b1 * (M : ℝ) ^ (-(c₀ / 2)) := by
      have hRoot := Real.sqrt_le_sqrt hρSq
      rw [Real.sqrt_sq hρPos.le, Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow ((M : ℝ) ^ (-c₀)), ← Real.rpow_mul hMPos.le] at hRoot
      have hExp : -c₀ * (1 / 2 : ℝ) = -(c₀ / 2) := by ring
      rwa [hExp] at hRoot
    have hLog := hPowToLog (c₀ / 2) ((min_le_left _ _).trans (min_le_left _ _))
    have hCLe : C_b1 ≤ CFinal := (le_max_left _ _).trans (le_max_left _ _)
    have hδTerm : 0 ≤ δ ^ cFinal := Real.rpow_nonneg hδ0.le _
    calc
      ρ ≤ C_b1 * (M : ℝ) ^ (-(c₀ / 2)) := hρ1
      _ ≤ CFinal * (Real.log (M : ℝ)) ^ (-cFinal) :=
        mul_le_mul hCLe hLog (by positivity) hCFinalPos.le
      _ ≤ CFinal * (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCFinalPos.le
  · let t₀ : ℝ := α₀ * γ ^ (3 * B / 2) * (M : ℝ)
    by_cases ht0 : t₀ < 1
    · have hγPow : γ ^ (3 * B / 2) ≤ (1 / α₀) * (M : ℝ) ^ (-1 : ℝ) := by
        have hProd : α₀ * (γ ^ (3 * B / 2) * (M : ℝ)) < 1 := by dsimp [t₀] at ht0; linarith
        have h1 : γ ^ (3 * B / 2) * (M : ℝ) < 1 / α₀ := (lt_div_iff₀' hα₀Pos).mpr hProd
        have h2 := (lt_div_iff₀ hMPos).mpr h1
        rw [div_eq_mul_inv] at h2
        rw [Real.rpow_neg_one]
        exact h2.le
      have hγLe : γ ≤ (1 / α₀) ^ (2 / (3 * B)) * (M : ℝ) ^ (-(2 / (3 * B))) := by
        have h1 := Real.rpow_le_rpow (by positivity) hγPow (show 0 ≤ 2 / (3 * B) by positivity)
        rw [← Real.rpow_mul hγPos.le, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hMPos.le] at h1
        have hE1 : 3 * B / 2 * (2 / (3 * B)) = 1 := by field_simp [hB.ne']
        have hE2 : (-1 : ℝ) * (2 / (3 * B)) = -(2 / (3 * B)) := by ring
        rwa [hE1, Real.rpow_one, hE2] at h1
      have hρSq : ρ ^ 2 ≤ (4 * (K : ℝ) * (1 / α₀) ^ (2 / (3 * B))) * (M : ℝ) ^ (-(2 / (3 * B))) := by
        have h1 := mul_le_mul_of_nonneg_left hγLe (show (0 : ℝ) ≤ 4 * (K : ℝ) by positivity)
        dsimp [γ] at h1
        have hKPos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
        have hCancel : 4 * (K : ℝ) * (ρ ^ 2 / (4 * (K : ℝ))) = ρ ^ 2 := by field_simp [hKPos.ne']
        linarith
      have hρ1 : ρ ≤ C_b2a * (M : ℝ) ^ (-(1 / (3 * B))) := by
        have hRoot := Real.sqrt_le_sqrt hρSq
        rw [Real.sqrt_sq hρPos.le, Real.sqrt_mul (by positivity),
          Real.sqrt_eq_rpow ((M : ℝ) ^ (-(2 / (3 * B)))), ← Real.rpow_mul hMPos.le] at hRoot
        have hExp : -(2 / (3 * B)) * (1 / 2 : ℝ) = -(1 / (3 * B)) := by ring
        rwa [hExp] at hRoot
      have hLog := hPowToLog (1 / (3 * B)) ((min_le_left _ _).trans (min_le_right _ _))
      have hCLe : C_b2a ≤ CFinal := (le_max_right _ _).trans (le_max_left _ _)
      have hδTerm : 0 ≤ δ ^ cFinal := Real.rpow_nonneg hδ0.le _
      calc
        ρ ≤ C_b2a * (M : ℝ) ^ (-(1 / (3 * B))) := hρ1
        _ ≤ CFinal * (Real.log (M : ℝ)) ^ (-cFinal) :=
          mul_le_mul hCLe hLog (by positivity) hCFinalPos.le
        _ ≤ CFinal * (δ ^ cFinal + (Real.log (M : ℝ)) ^ (-cFinal)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCFinalPos.le
    · have ht0Ge1 : 1 ≤ t₀ := not_lt.mp ht0
      let H₀ : ℕ := ⌊t₀⌋₊
      have hH₀1 : 1 ≤ H₀ := Nat.le_floor ht0Ge1
      have hH₀Le : (H₀ : ℝ) ≤ t₀ := Nat.floor_le (by linarith)
      have hH₀Ge : t₀ / 2 ≤ (H₀ : ℝ) := by
        have hLt : t₀ < (H₀ : ℝ) + 1 := Nat.lt_floor_add_one t₀
        have h1R : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH₀1
        linarith
      have hGoodBox : ∀ h ∈ GoodH,
          ∃ q : ℕ, 1 ≤ q ∧ q ≤ ⌊C' * γ ^ (-B)⌋₊ ∧
            (c' / 4) * γ ^ B * (M : ℝ) ≤
              ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H₀ : ℤ)) (M : ℤ),
                ‖boxAvg q H₀ (fun n => u j n * star (u j (n + h))) x‖ ^ 2 := by
        intro h hh
        rcases hUnwForH h hh with hB1 | ⟨q, H, hq1, hqLe, _hH1, hHLo, hELo⟩
        · exact absurd hB1 hBranch1
        · have hqLeQ : q ≤ ⌊C' * γ ^ (-B)⌋₊ :=
            Nat.le_floor (hqLe.trans (mul_le_mul_of_nonneg_right hC'Ge (by positivity)))
          have hFSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (M : ℤ) →
              u j n * star (u j (n + h)) = 0 := fun n hn => by
                dsimp only [u]; rw [huSuppM j n hn, zero_mul]
          have hF1 : ∀ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), ‖u j n * star (u j (n + h))‖ ≤ 1 :=
            fun n _ => by
              rw [norm_mul, norm_star]
              exact (mul_le_mul (hu1 j n) (hu1 j (n + h)) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
          have hELo' : c' * γ ^ B * (M : ℝ) ≤
              ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (M : ℤ),
                ‖boxAvg q H (fun n => u j n * star (u j (n + h))) x‖ ^ 2 :=
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc'Le (by positivity)) hMPos.le).trans hELo
          have hHLo' : c' * γ ^ B * (M : ℝ) ≤ (H : ℝ) :=
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc'Le (by positivity)) hMPos.le).trans hHLo
          exact ⟨q, hq1, hqLeQ, reblock_boxAvg_half_energy hH₀1 hB hc'Pos hc'Le1 hγPos hγLe1
            hH₀Le hHLo' hFSupp hF1 hELo'⟩
      have hFourierU := fourier_bound_of_extSlot hM1 hNleM hδ0 hδ1 j hf1 hF
      have hClosed := rho_bound_of_pigeonhole_energy hM3 hNleM hK1 hMeq hB hC'1 hc'Pos
        hδ0 hδ1 hρPos hρLe1 hcFinalPos (min_le_right _ _) (huSuppM j) (hu1 j) hFourierU
        (Finset.filter_subset _ _) hGoodCard hH₀1 hH₀Ge hGoodBox
      have hCLe : C_b2b ≤ CFinal := (le_max_left _ _).trans (le_max_right _ _)
      exact hClosed.trans (mul_le_mul_of_nonneg_right hCLe (by positivity))

/-- Main Wave-1 reduction (Astra `0956Z`): unweighted top-slot box-average inverse theorem
implies the full arbitrarily-weighted `PeluseGlobalU2Hyp` (`L3 + L4`). -/
theorem peluseGlobalU2_of_unweightedBoxAvg
    (hBox : UnweightedTopSlotBoxAvgHyp) : PeluseGlobalU2Hyp := by
  intro k P hk hP0 hInj hEval0 hG
  have hEach (j : Fin (k + 1)) :
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ,
        (∀ i, i ≠ j → (P j - P i).natDegree = PolyDeg P) →
        ∀ N : ℕ, N₀ ≤ N →
          let M : ℕ := (polyScale P * N) / 2
          ∀ (f : Fin (k + 1) → ℕ → ℂ) (w : ℕ → ℂ) (δ : ℝ),
            0 < δ → δ ≤ 1 →
            (∀ i n, 0 < n → n ≤ M → ‖f i n‖ ≤ 1) → (∀ y, ‖w y‖ ≤ 1) →
            (∀ α : ℝ, ‖∑ n ∈ Finset.Icc 1 M, f j n * eC (α * n)‖ ≤ δ * (M : ℝ)) →
            ‖∑ z ∈ polyValid P N, w z.2 * ∏ i, f i (polyVal P z i).toNat‖ ≤
              ((polyBox P N).card : ℝ) * C * (δ ^ c + (Real.log (M : ℝ)) ^ (-c)) := by
    by_cases hjTop : ∀ i, i ≠ j → (P j - P i).natDegree = PolyDeg P
    · obtain ⟨C, c, hC, hc, N₀, hM⟩ :=
        peluseGlobalU2_for_j_of_unweightedBoxAvg hBox P hk hP0 hInj hEval0 hG j hjTop
      exact ⟨C, c, hC, hc, N₀, fun _ => hM⟩
    · exact ⟨1, 1, zero_lt_one, zero_lt_one, 1, fun h => absurd h hjTop⟩
  choose Cj cj hCj hcj N₀j hMj using hEach
  have hU : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  let C : ℝ := Finset.univ.sup' hU Cj
  let c : ℝ := Finset.univ.inf' hU cj
  let N₀ : ℕ := max 3 (Finset.univ.sup N₀j)
  have hCpos : 0 < C := lt_of_lt_of_le (hCj 0) (Finset.le_sup' Cj (Finset.mem_univ 0))
  have hcpos : 0 < c := by
    rw [Finset.lt_inf'_iff]; intro j _; exact hcj j
  refine ⟨C, c, hCpos, hcpos, N₀, ?_⟩
  intro N hN M j f w δ hjTop hδ0 hδ1 hf1 hw1 hF
  have hNj : N₀j j ≤ N :=
    ((Finset.le_sup (f := N₀j) (Finset.mem_univ j)).trans (le_max_right 3 _)).trans hN
  have hN3 : 3 ≤ N := (le_max_left 3 _).trans hN
  have hM3 : 3 ≤ M := by
    have h1 : 16 * 3 ≤ polyScale P * N := Nat.mul_le_mul (polyScale_ge_16 P) hN3
    dsimp [M]; omega
  have hLogGe1 : 1 ≤ Real.log (M : ℝ) := log_ge_one_of_ge_three hM3
  have hCLe : Cj j ≤ C := Finset.le_sup' Cj (Finset.mem_univ j)
  have hcLe : c ≤ cj j := Finset.inf'_le cj (Finset.mem_univ j)
  have hδMono : δ ^ (cj j) ≤ δ ^ c := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hcLe
  have hLogMono : (Real.log (M : ℝ)) ^ (-(cj j)) ≤ (Real.log (M : ℝ)) ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le hLogGe1 (neg_le_neg hcLe)
  have hBound := hMj j hjTop N hNj f w δ hδ0 hδ1 hf1 hw1 hF
  refine hBound.trans ?_
  refine mul_le_mul ?_ (add_le_add hδMono hLogMono) (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left hCLe (Nat.cast_nonneg _)

/-- Main Wave-1 reduction from formal Shao-Wang Thm 1.3 slow-Lipschitz output (Astra `0957Z`):
`UnweightedTopSlotLipschitzHyp → PeluseGlobalU2Hyp` (`L3 + L4`). -/
theorem peluseGlobalU2_of_unweightedLipschitz
    (hLip : UnweightedTopSlotLipschitzHyp) : PeluseGlobalU2Hyp :=
  peluseGlobalU2_of_unweightedBoxAvg (unweightedBoxAvg_of_unweightedLipschitz hLip)

end

end Conjectures.Goldbach.Ogp07.PeluseExt
