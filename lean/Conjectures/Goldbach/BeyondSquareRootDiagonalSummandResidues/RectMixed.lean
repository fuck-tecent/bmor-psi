import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RectForms

/- Mixed rectangular linear forms estimate via subset expansion.
   Given rectForms as an explicit universal hypothesis over finite index types
   (in particular subtypes of sigma), we expand the product of shifted and
   unshifted Selberg majorants over subsets of mask and bound each term,
   then instantiate with GBDiag.rectForms. -/
namespace GBDiag
noncomputable section
open Finset GreenTao
open scoped BigOperators

universe u v

private theorem prod_mask_expand {σ : Type v} [Fintype σ] [DecidableEq σ]
    (mask : Finset σ) (g : σ → ℝ) :
    ∏ s : σ, ((if s ∈ mask then (1 : ℝ) else 0) + g s) =
      ∑ A ∈ mask.powerset, ∏ s : ↥(A ∪ maskᶜ), g s.1 := by
  rw [← Finset.prod_mul_prod_compl mask]
  have h1 : ∏ s ∈ mask, ((if s ∈ mask then (1 : ℝ) else 0) + g s) =
      ∏ s ∈ mask, (1 + g s) := by
    apply Finset.prod_congr rfl
    intro s hs
    simp [hs]
  have h2 : ∏ s ∈ maskᶜ, ((if s ∈ mask then (1 : ℝ) else 0) + g s) =
      ∏ s ∈ maskᶜ, g s := by
    apply Finset.prod_congr rfl
    intro s hs
    have hns : s ∉ mask := Finset.mem_compl.mp hs
    simp [hns]
  rw [h1, h2, Finset.prod_one_add, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A hA
  have hdisj : Disjoint A maskᶜ :=
    disjoint_compl_right.mono_left (Finset.mem_powerset.mp hA)
  rw [← Finset.prod_union hdisj, ← Finset.prod_coe_sort]

private theorem rhs_mono {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    (Z M d : ℕ) (hZ : 1 ≤ Z) (Pr : Finset ℕ) (e : ℕ → ℕ) :
    (∏ p ∈ Pr, (1 + (36 : ℝ) ^ n₁ / (p : ℝ) ^ e p) - 1) +
        2 ^ d * (Z : ℝ) ^ (5 * n₁) / M ≤
      (∏ p ∈ Pr, (1 + (36 : ℝ) ^ n₂ / (p : ℝ) ^ e p) - 1) +
        2 ^ d * (Z : ℝ) ^ (5 * n₂) / M := by
  apply add_le_add
  · apply sub_le_sub_right
    apply Finset.prod_le_prod₀
    · intro p _
      positivity
    · intro p _
      apply add_le_add le_rfl
      apply div_le_div_of_nonneg_right
      · exact pow_le_pow_right₀ (by norm_num) hn
      · positivity
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_right₀ (by exact_mod_cast hZ) (Nat.mul_le_mul_left 5 hn)

theorem rectMixed_of_rectForms {ι : Type u} {σ : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (hrect : ∀ {ι' : Type u} {τ : Type v}
      [Fintype ι'] [DecidableEq ι'] [Fintype τ] [DecidableEq τ]
      (W : τ → ℕ) (Z M : ℕ), 1 ≤ Z → 1 ≤ M →
      ∀ (I : ι' → Finset ℤ), (∀ i, ∃ a b : ℤ, I i = Icc a b) →
      (∀ i, M ≤ (I i).card) →
      ∀ (Pr : Finset ℕ), (∀ p ∈ Pr, p.Prime) →
      (∀ s, ∀ d ∈ selbergSupp (W s) Z, ∀ p, p.Prime → p ∣ d → p ∈ Pr) →
      ∀ (L : τ → (ι' → ℤ) → ℤ) (Lp : (p : ℕ) → τ → (ι' → ZMod p) → ZMod p),
      (∀ p ∈ Pr, ∀ s y, (L s y : ZMod p) = Lp p s (fun i => (y i : ZMod p))) →
      ∀ (e : ℕ → ℕ), (∀ p ∈ Pr, e p ≤ 2) →
      (∀ p ∈ Pr, ∀ [NeZero p], ∀ s, ¬ p ∣ W s →
        ((univ.filter (fun z => Lp p s z = 0)).card : ℝ) / (p : ℝ) ^ Fintype.card ι' = 1 / p) →
      (∀ p ∈ Pr, ∀ [NeZero p], 2 ≤ e p → ∀ s t, s ≠ t → ¬ p ∣ W s → ¬ p ∣ W t →
        ((univ.filter (fun z => Lp p s z = 0 ∧ Lp p t z = 0)).card : ℝ) /
          (p : ℝ) ^ Fintype.card ι' ≤ 1 / (p : ℝ) ^ 2) →
      |(𝔼 y ∈ Fintype.piFinset I, ∏ s, nu (W s) Z (L s y)) - 1| ≤
        (∏ p ∈ Pr, (1 + (36 : ℝ) ^ Fintype.card τ / (p : ℝ) ^ e p) - 1) +
          2 ^ Fintype.card ι' * (Z : ℝ) ^ (5 * Fintype.card τ) / M)
    (W : σ → ℕ) (Z M : ℕ) (hZ : 1 ≤ Z) (hM : 1 ≤ M)
    (I : ι → Finset ℤ) (hI : ∀ i, ∃ a b : ℤ, I i = Icc a b)
    (hl : ∀ i, M ≤ (I i).card)
    (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime)
    (hcov : ∀ s, ∀ d ∈ selbergSupp (W s) Z, ∀ p, p.Prime → p ∣ d → p ∈ Pr)
    (L : σ → (ι → ℤ) → ℤ) (Lp : (p : ℕ) → σ → (ι → ZMod p) → ZMod p)
    (hcast : ∀ p ∈ Pr, ∀ s y, (L s y : ZMod p) = Lp p s (fun i => (y i : ZMod p)))
    (e : ℕ → ℕ) (he : ∀ p ∈ Pr, e p ≤ 2)
    (hone : ∀ p ∈ Pr, ∀ [NeZero p], ∀ s, ¬ p ∣ W s →
      ((univ.filter (fun z => Lp p s z = 0)).card : ℝ) / (p : ℝ) ^ Fintype.card ι = 1 / p)
    (htwo : ∀ p ∈ Pr, ∀ [NeZero p], 2 ≤ e p → ∀ s t, s ≠ t → ¬ p ∣ W s → ¬ p ∣ W t →
      ((univ.filter (fun z => Lp p s z = 0 ∧ Lp p t z = 0)).card : ℝ) /
        (p : ℝ) ^ Fintype.card ι ≤ 1 / (p : ℝ) ^ 2)
    (mask : Finset σ) :
    |(𝔼 y ∈ Fintype.piFinset I,
        ∏ s, ((if s ∈ mask then 1 else 0) + nu (W s) Z (L s y))) - (2 : ℝ) ^ mask.card| ≤
      (2 : ℝ) ^ mask.card *
        ((∏ p ∈ Pr, (1 + (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ e p) - 1) +
          2 ^ Fintype.card ι * (Z : ℝ) ^ (5 * Fintype.card σ) / M) := by
  have hexp :
      (𝔼 y ∈ Fintype.piFinset I,
          ∏ s, ((if s ∈ mask then 1 else 0) + nu (W s) Z (L s y))) =
        ∑ A ∈ mask.powerset,
          𝔼 y ∈ Fintype.piFinset I,
            ∏ s : ↥(A ∪ maskᶜ), nu (W s.1) Z (L s.1 y) := by
    have hpt :
        ∀ y ∈ Fintype.piFinset I,
          ∏ s, ((if s ∈ mask then (1 : ℝ) else 0) + nu (W s) Z (L s y)) =
            ∑ A ∈ mask.powerset, ∏ s : ↥(A ∪ maskᶜ), nu (W s.1) Z (L s.1 y) :=
      fun y _ => prod_mask_expand mask (fun s => nu (W s) Z (L s y))
    rw [Finset.expect_eq_sum_div_card, Finset.sum_congr rfl hpt, Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro A _
    rw [Finset.expect_eq_sum_div_card]
  have hpow : (2 : ℝ) ^ mask.card = ∑ _A ∈ mask.powerset, (1 : ℝ) := by
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hdiff :
      (𝔼 y ∈ Fintype.piFinset I,
          ∏ s, ((if s ∈ mask then 1 else 0) + nu (W s) Z (L s y))) - (2 : ℝ) ^ mask.card =
        ∑ A ∈ mask.powerset,
          ((𝔼 y ∈ Fintype.piFinset I,
              ∏ s : ↥(A ∪ maskᶜ), nu (W s.1) Z (L s.1 y)) - 1) := by
    rw [hexp, hpow, ← Finset.sum_sub_distrib]
  rw [hdiff]
  calc
    |∑ A ∈ mask.powerset,
        ((𝔼 y ∈ Fintype.piFinset I,
            ∏ s : ↥(A ∪ maskᶜ), nu (W s.1) Z (L s.1 y)) - 1)|
        ≤ ∑ A ∈ mask.powerset,
            |(𝔼 y ∈ Fintype.piFinset I,
                ∏ s : ↥(A ∪ maskᶜ), nu (W s.1) Z (L s.1 y)) - 1| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _A ∈ mask.powerset,
          ((∏ p ∈ Pr, (1 + (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ e p) - 1) +
            2 ^ Fintype.card ι * (Z : ℝ) ^ (5 * Fintype.card σ) / M) := by
          apply Finset.sum_le_sum
          intro A _
          let S : Finset σ := A ∪ maskᶜ
          have hsub :
              |(𝔼 y ∈ Fintype.piFinset I, ∏ s : ↥S, nu (W s.1) Z (L s.1 y)) - 1| ≤
                (∏ p ∈ Pr, (1 + (36 : ℝ) ^ Fintype.card ↥S / (p : ℝ) ^ e p) - 1) +
                  2 ^ Fintype.card ι * (Z : ℝ) ^ (5 * Fintype.card ↥S) / M := by
            exact hrect (fun s : ↥S => W s.1) Z M hZ hM I hI hl Pr hPr
              (fun s => hcov s.1)
              (fun s => L s.1) (fun p s => Lp p s.1)
              (fun p hp s y => hcast p hp s.1 y)
              e he
              (fun p hp inst s hs => @hone p hp inst s.1 hs)
              (fun p hp inst he2 s t hst hs ht =>
                @htwo p hp inst he2 s.1 t.1 (fun h => hst (Subtype.ext h)) hs ht)
          have hcard : Fintype.card ↥S ≤ Fintype.card σ := by
            rw [Fintype.card_coe]
            exact Finset.card_le_univ S
          exact hsub.trans (rhs_mono hcard Z M (Fintype.card ι) hZ Pr e)
    _ = (2 : ℝ) ^ mask.card *
          ((∏ p ∈ Pr, (1 + (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ e p) - 1) +
            2 ^ Fintype.card ι * (Z : ℝ) ^ (5 * Fintype.card σ) / M) := by
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem rectMixed {ι : Type u} {σ : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (W : σ → ℕ) (Z M : ℕ) (hZ : 1 ≤ Z) (hM : 1 ≤ M)
    (I : ι → Finset ℤ) (hI : ∀ i, ∃ a b : ℤ, I i = Icc a b)
    (hl : ∀ i, M ≤ (I i).card)
    (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime)
    (hcov : ∀ s, ∀ d ∈ selbergSupp (W s) Z, ∀ p, p.Prime → p ∣ d → p ∈ Pr)
    (L : σ → (ι → ℤ) → ℤ) (Lp : (p : ℕ) → σ → (ι → ZMod p) → ZMod p)
    (hcast : ∀ p ∈ Pr, ∀ s y, (L s y : ZMod p) = Lp p s (fun i => (y i : ZMod p)))
    (e : ℕ → ℕ) (he : ∀ p ∈ Pr, e p ≤ 2)
    (hone : ∀ p ∈ Pr, ∀ [NeZero p], ∀ s, ¬ p ∣ W s →
      ((univ.filter (fun z => Lp p s z = 0)).card : ℝ) / (p : ℝ) ^ Fintype.card ι = 1 / p)
    (htwo : ∀ p ∈ Pr, ∀ [NeZero p], 2 ≤ e p → ∀ s t, s ≠ t → ¬ p ∣ W s → ¬ p ∣ W t →
      ((univ.filter (fun z => Lp p s z = 0 ∧ Lp p t z = 0)).card : ℝ) /
        (p : ℝ) ^ Fintype.card ι ≤ 1 / (p : ℝ) ^ 2)
    (mask : Finset σ) :
    |(𝔼 y ∈ Fintype.piFinset I,
        ∏ s, ((if s ∈ mask then 1 else 0) + nu (W s) Z (L s y))) - (2 : ℝ) ^ mask.card| ≤
      (2 : ℝ) ^ mask.card *
        ((∏ p ∈ Pr, (1 + (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ e p) - 1) +
          2 ^ Fintype.card ι * (Z : ℝ) ^ (5 * Fintype.card σ) / M) :=
  rectMixed_of_rectForms rectForms W Z M hZ hM I hI hl Pr hPr hcov L Lp hcast e he hone htwo mask

end
end GBDiag
