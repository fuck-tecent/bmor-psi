import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.MomentDefs

/-! ## The two local second moments and the four-point centered energy

At fixed center the two copies of a pattern are independent averages.
Use the uncentered flatness bounds on the first copy and on both copies
to expand the variance. In the energy all four slots are centered.
-/

noncomputable section
namespace ShortAP

open Finset
open scoped BigOperators

variable {ι : Type} {Ω : Finset ι} {q : ℕ} [NeZero q] {w : ι → ZMod q → ℝ} {ε : ℝ}

private def quadEquiv (G : Type) : (G × G × G × G) ≃ (Fin 4 → G) where
  toFun := fun ⟨a,b,c,d⟩ => ![a,b,c,d]
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv := by rintro ⟨a,b,c,d⟩; rfl
  right_inv x := by funext i; fin_cases i <;> rfl

private theorem avg_two {G : Type} [Fintype G] (f : (Fin 2 → G) → ℝ) :
    (𝔼 x, f x) = 𝔼 a, 𝔼 b, f ![a,b] := by
  rw [← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (finTwoArrowEquiv G).symm _ _ fun _ => rfl).symm

private theorem avg_four {G : Type} [Fintype G] (f : (Fin 4 → G) → ℝ) :
    (𝔼 x, f x) = 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, f ![a,b,c,d] := by
  simp only [← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (quadEquiv G) _ _ fun _ => rfl).symm

private theorem atOne {γ β : Type} [Fintype γ] [Fintype β] [DecidableEq β]
    {g : γ → β → ZMod q} (h : Flat Ω w g ε) (t : Finset β)
    {f : ι → ℝ} (hf : ∀ i, (𝔼 x, ∏ j ∈ t, w i (g x j)) = f i) :
    |(𝔼 i ∈ Ω, f i) - 1| ≤ ε := by
  simpa only [prod_empty, one_mul, hf, ite_true] using h ∅ t (disjoint_empty_left _)

private theorem square_error (hΩ : Ω.Nonempty) {f : ι → ℝ}
    (h₁ : |(𝔼 i ∈ Ω, f i) - 1| ≤ ε) (h₂ : |(𝔼 i ∈ Ω, f i ^ 2) - 1| ≤ ε) :
    (𝔼 i ∈ Ω, (f i - 1)^2) ≤ 3*ε := by
  have he : ∀ i, (f i - 1)^2 = f i ^ 2 - 2*f i + 1 := fun i => by ring
  simp only [he, expect_add_distrib, expect_sub_distrib, ← mul_expect, expect_const hΩ]
  linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).2]

theorem errP_of_flat (hΩ : Ω.Nonempty) (h : ∀ z, Flat Ω w (formsP z) ε) :
    (𝔼 i ∈ Ω, errP (w i)) ≤ 3*ε := by
  unfold errP
  rw [expect_comm]
  refine (expect_le_expect (g := fun _ => 3*ε) ?_).trans_eq (Fintype.expect_const _)
  intro z _
  apply square_error hΩ (f := fun i => P (w i) z)
  · refine atOne (h z) {1,2} (fun i => ?_)
    rw [avg_two]
    norm_num [formsP, P, Fintype.expect_const]
  · refine atOne (h z) {1,2,3,4} (fun i => ?_)
    rw [avg_two]
    simp only [P, sq, expect_mul]
    norm_num [formsP, mul_expect, mul_assoc]

theorem errT_of_flat (hΩ : Ω.Nonempty) (h : ∀ z, Flat Ω w (formsT z) ε) :
    (𝔼 i ∈ Ω, errT (w i)) ≤ 3*ε := by
  unfold errT
  rw [expect_comm]
  refine (expect_le_expect (g := fun _ => 3*ε) ?_).trans_eq (Fintype.expect_const _)
  intro z _
  apply square_error hΩ (f := fun i => T (w i) z)
  · refine atOne (h z) {1,2,3} (fun i => ?_)
    rw [avg_four]
    norm_num [formsT, T, Fintype.expect_const, mul_assoc]
  · refine atOne (h z) {1,2,3,4,5,6} (fun i => ?_)
    rw [avg_four]
    simp only [T, sq, expect_mul]
    norm_num [formsT, mul_expect, mul_assoc]

theorem energy_of_flat (h : ∀ z, Flat Ω w (formsEnergy z) ε) :
    (𝔼 i ∈ Ω, energy (Δ (w i))) ≤ ε := by
  unfold energy
  rw [expect_comm]
  refine (expect_le_expect (g := fun _ => ε) ?_).trans_eq (Fintype.expect_const _)
  intro z _
  have he := h z univ ∅ (disjoint_empty_right _)
  simp only [prod_empty, mul_one, ite_eq_right (univ_nonempty.ne_empty), sub_zero] at he
  refine le_trans (le_of_eq ?_) (le_trans (le_abs_self _) he)
  refine expect_congr rfl fun i _ => ?_
  rw [avg_two]
  norm_num [Fin.prod_univ_four, formsEnergy, T, mul_expect, mul_assoc]

end ShortAP
