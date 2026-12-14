import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RectCRT
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RectExpand
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights

/- Rectangular averaging of the expansion from RectExpand. The error bookkeeping
   follows the contributors of GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms. -/
namespace GBDiag
noncomputable section
open Finset GreenTao
open scoped BigOperators

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
namespace Rect

omit [DecidableEq σ] in
private theorem wt_le (W : σ → ℕ) (Z : ℕ) (f : σ → ℕ × ℕ) : |wt W Z f| ≤ 1 := by
  rw [wt, Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro s _
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_selbergLam_le_one _ _ _)).trans
    (abs_selbergLam_le_one _ _ _)

omit [DecidableEq σ] in
private theorem scale_le (W : σ → ℕ) (Z : ℕ) : scale W Z ≤ (Z : ℝ)^Fintype.card σ := by
  rw [scale, ← Finset.card_univ (α := σ), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => selbergG_nonneg _ _) (fun _ _ => G_le _ _)

private theorem avg_term {W : σ → ℕ} {Z : ℕ}
    (M : ℕ) (hM : 1 ≤ M) (I : ι → Finset ℤ)
    (hI : ∀ i, ∃ a b : ℤ, I i = Icc a b) (hl : ∀ i, M ≤ (I i).card)
    (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime)
    (Lp : (p : ℕ) → σ → (ι → ZMod p) → ZMod p) (α : ℕ → Finset σ → ℝ)
    (hα : ∀ p ∈ Pr, ∀ [NeZero p], ∀ A : Finset σ, (∀ s ∈ A, ¬ p ∣ W s) →
      ((univ.filter (fun z => ∀ s ∈ A, Lp p s z = 0)).card : ℝ) /
        (p:ℝ)^Fintype.card ι = α p A)
    {f : σ → ℕ × ℕ} (hf : f ∈ choices W Z) :
    |(𝔼 y ∈ Fintype.piFinset I, ∏ p ∈ active Pr f, test Lp f p (fun i => (y i : ZMod p))) -
      ∏ p ∈ Pr, α p (blk7_Sp p f)| ≤ 2^Fintype.card ι * (Z:ℝ)^(2 * Fintype.card σ) / M := by
  let S := fun p => α p (blk7_Sp p f) * (p:ℝ)^Fintype.card ι
  have hp' : ∀ p ∈ active Pr f, p.Prime := fun p h => hPr p (Finset.mem_filter.mp h).1
  have hc : ∀ p z, 0 ≤ test Lp f p z ∧ test Lp f p z ≤ 1 := by
    intro p z
    unfold test
    split <;> norm_num
  have hS : ∀ p ∈ active Pr f, ∀ [NeZero p], ∑ z, test Lp f p z = S p := by
    intro p hp _
    have h := hα p (Finset.mem_filter.mp hp).1 (blk7_Sp p f) (allowed hf (hp' p hp))
    have hp0 : (p:ℝ)^Fintype.card ι ≠ 0 := pow_ne_zero _ (by exact_mod_cast (hp' p hp).ne_zero)
    rw [div_eq_iff hp0] at h
    unfold S
    rw [← h]
    let A := fun z => ∀ s ∈ blk7_Sp p f, Lp p s z = 0
    trans ∑ z ∈ univ.filter A, (1:ℝ)
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases ha : A z
      · exact (ite_eq_left ha).trans (ite_eq_left ha).symm
      · exact (ite_eq_right ha).trans (ite_eq_right ha).symm
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h := rectCRT M hM I hI hl (active Pr f) hp' (test Lp f) hc S hS
  have hprod : (∏ p ∈ active Pr f, S p / (p:ℝ)^Fintype.card ι) =
      ∏ p ∈ Pr, α p (blk7_Sp p f) := by
    trans ∏ p ∈ active Pr f, α p (blk7_Sp p f)
    · apply Finset.prod_congr rfl
      intro p hp
      have hp0 := (hp' p hp).pos
      exact mul_div_cancel_right₀ _ (by positivity)
    · apply Finset.prod_subset (Finset.filter_subset _ _)
      intro p hp hnot
      have hemp : blk7_Sp p f = ∅ := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hp, Finset.nonempty_iff_ne_empty.mpr hne⟩)
      have hp0 := (hPr p hp).pos
      have : NeZero p := ⟨hp0.ne'⟩
      rw [hemp, ← hα p hp ∅ (by simp)]
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
        Finset.card_univ, Fintype.card_fun, ZMod.card, Nat.cast_pow]
      exact div_self (by positivity)
  rw [hprod] at h
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (modulus Pr hPr hf) (by positivity)) (by positivity))

end Rect
open Rect

theorem rectApprox (W : σ → ℕ) (Z M : ℕ) (hZ : 1 ≤ Z) (hM : 1 ≤ M)
    (I : ι → Finset ℤ) (hI : ∀ i, ∃ a b : ℤ, I i = Icc a b)
    (hl : ∀ i, M ≤ (I i).card)
    (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime)
    (hcov : ∀ s, ∀ d ∈ selbergSupp (W s) Z, ∀ p, p.Prime → p ∣ d → p ∈ Pr)
    (L : σ → (ι → ℤ) → ℤ) (Lp : (p : ℕ) → σ → (ι → ZMod p) → ZMod p)
    (hcast : ∀ p ∈ Pr, ∀ s y, (L s y : ZMod p) = Lp p s (fun i => (y i : ZMod p)))
    (α : ℕ → Finset σ → ℝ)
    (hα : ∀ p ∈ Pr, ∀ [NeZero p], ∀ A : Finset σ, (∀ s ∈ A, ¬ p ∣ W s) →
      ((univ.filter (fun z => ∀ s ∈ A, Lp p s z = 0)).card : ℝ) /
        (p:ℝ)^Fintype.card ι = α p A) :
    |(𝔼 y ∈ Fintype.piFinset I, ∏ s, nu (W s) Z (L s y)) - rectMain W Z Pr α| ≤
        2^Fintype.card ι * (Z:ℝ)^(5 * Fintype.card σ) / M := by
  let B := fun f : σ → ℕ × ℕ => 𝔼 y ∈ Fintype.piFinset I,
    ∏ p ∈ active Pr f, test Lp f p (fun i => (y i : ZMod p))
  let μ := fun f : σ → ℕ × ℕ => ∏ p ∈ Pr, α p (blk7_Sp p f)
  let E := 2^Fintype.card ι * (Z:ℝ)^(2 * Fintype.card σ) / M
  have hsum : (𝔼 y ∈ Fintype.piFinset I, ∏ s, nu (W s) Z (L s y)) =
      scale W Z * ∑ f ∈ choices W Z, wt W Z f * B f := by
    simp only [B, Finset.expect_eq_sum_div_card, expand W Z Pr hPr hcov L Lp hcast]
    rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.mul_sum, mul_div_assoc]
  have hb : ∀ f ∈ choices W Z, |B f - μ f| ≤ E :=
    fun _ hf => avg_term M hM I hI hl Pr hPr Lp α hα hf
  have hmain : rectMain W Z Pr α = scale W Z * ∑ f ∈ choices W Z, wt W Z f * μ f := rfl
  have hg : 0 ≤ scale W Z :=
    Finset.prod_nonneg (fun s _ => (selbergG_pos (W s) Z hZ).le)
  rw [hsum, hmain, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hg]
  have he : 0 ≤ E := by unfold E; positivity
  calc scale W Z * |∑ f ∈ choices W Z, (wt W Z f * B f - wt W Z f * μ f)|
      ≤ scale W Z * ∑ f ∈ choices W Z, |wt W Z f * B f - wt W Z f * μ f| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hg
    _ ≤ scale W Z * ∑ _f ∈ choices W Z, E := by
        apply mul_le_mul_of_nonneg_left _ hg
        apply Finset.sum_le_sum
        intro f hf
        rw [← mul_sub, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (wt_le W Z f)).trans (hb f hf)
    _ = scale W Z * (choices W Z).card * E := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (Z : ℝ)^Fintype.card σ * (Z:ℝ)^(2 * Fintype.card σ) * E :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (scale_le W Z) (Rect.card W Z) (by positivity) (by positivity)) he
    _ = _ := by
        unfold E
        rw [show 5 * Fintype.card σ =
          Fintype.card σ + 2 * Fintype.card σ + 2 * Fintype.card σ by ring, pow_add, pow_add]
        ring

end
end GBDiag
