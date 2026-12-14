import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.MomentSignedDefs
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.MomentLocal

/-! ## Signed square moments and the cost of local collisions

At a colliding tuple we dominate the uncentered factors separately.
The centered factor is bounded by the sum of its weight and one,
giving exactly two uncentered collision averages.
-/

noncomputable section
namespace ShortAP
open Finset
open scoped BigOperators
open private ShortAP.avg_two ShortAP.avg_four from Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.MomentLocal

variable {ι : Type} {Ω : Finset ι} {q : ℕ} [NeZero q]
  {w F : ι → ZMod q → ℝ} {δ ε : ℝ}

theorem signedP_eq (Ω : Finset ι) (w F : ι → ZMod q → ℝ) :
    (𝔼 i ∈ Ω, signedP (w i) (F i)) =
      𝔼 i ∈ Ω, 𝔼 z, 𝔼 x, Δ (w i) (formsP z x 0) *
        (∏ j ∈ univ.erase 0, F i (formsP z x j)) := by
  unfold signedP
  refine expect_congr rfl fun i _ => expect_congr rfl fun z _ => ?_
  rw [ShortAP.avg_two, show (univ : Finset (Fin 5)).erase 0 = {1,2,3,4} by decide]
  simp only [P, sq, expect_mul]
  norm_num [formsP, mul_expect, mul_assoc]

theorem signedT_eq (Ω : Finset ι) (w F : ι → ZMod q → ℝ) :
    (𝔼 i ∈ Ω, signedT (w i) (F i)) =
      𝔼 i ∈ Ω, 𝔼 z, 𝔼 x, Δ (w i) (formsT z x 0) *
        (∏ j ∈ univ.erase 0, F i (formsT z x j)) := by
  unfold signedT
  refine expect_congr rfl fun i _ => expect_congr rfl fun z _ => ?_
  rw [ShortAP.avg_four, show (univ : Finset (Fin 7)).erase 0 = {1,2,3,4,5,6} by decide]
  simp only [T, sq, expect_mul]
  norm_num [formsT, mul_expect, mul_assoc]

section
omit [NeZero q]
variable {β γ : Type} [Fintype β] [Fintype γ] [Zero β] [DecidableEq β]

theorem separated_error (g : γ → β → ZMod q)
    (hw : ∀ i ∈ Ω, ∀ t, 0 ≤ F i t ∧ F i t ≤ w i t) :
    |(𝔼 i ∈ Ω, 𝔼 x, Δ (w i) (g x 0) * (∏ j ∈ univ.erase 0, F i (g x j))) -
      separated Ω w F g| ≤ collisionCost Ω w g univ + collisionCost Ω w g (univ.erase 0) := by
  simp only [separated, collisionCost, ← expect_sub_distrib, ← expect_add_distrib]
  refine (abs_expect_le _ _).trans (expect_le_expect fun i hi => ?_)
  refine (abs_expect_le _ _).trans (expect_le_expect fun x _ => ?_)
  by_cases h : loss g x = 0
  · simp [h]
  have hp : 0 < loss g x := Nat.pos_of_ne_zero h
  have h₀ : 0 ≤ w i (g x 0) := (hw i hi _).1.trans (hw i hi _).2
  have hΔ : |Δ (w i) (g x 0)| ≤ w i (g x 0) + 1 := by
    simpa only [Δ, abs_of_nonneg h₀, abs_one] using abs_sub (w i (g x 0)) 1
  have hf : 0 ≤ ∏ j ∈ univ.erase 0, F i (g x j) :=
    prod_nonneg fun j _ => (hw i hi _).1
  rw [ite_eq_right h, ite_eq_left hp, ite_eq_left hp, sub_zero, abs_mul, abs_of_nonneg hf,
    ← mul_prod_erase univ (fun j => w i (g x j)) (mem_univ 0), ← add_one_mul]
  exact mul_le_mul hΔ (prod_le_prod₀ (fun j _ => (hw i hi _).1)
    (fun j _ => (hw i hi _).2)) hf (by positivity)

private theorem signed_le {g : γ → β → ZMod q}
    (hw : ∀ i ∈ Ω, ∀ t, 0 ≤ F i t ∧ F i t ≤ w i t)
    (hd : |separated Ω w F g| ≤ δ) (hc : ∀ s, collisionCost Ω w g s ≤ ε) :
    |𝔼 i ∈ Ω, 𝔼 x, Δ (w i) (g x 0) * (∏ j ∈ univ.erase 0, F i (g x j))| ≤ δ + 2*ε := by
  have h := (abs_sub_abs_le_abs_sub _ _).trans (separated_error g hw)
  linarith only [h, hd, hc univ, hc (univ.erase 0)]
end

theorem signedP_le (hw : ∀ i ∈ Ω, ∀ t, 0 ≤ F i t ∧ F i t ≤ w i t)
    (hd : ∀ z, |separated Ω w F (formsP z)| ≤ δ)
    (hc : ∀ z s, collisionCost Ω w (formsP z) s ≤ ε) :
    |𝔼 i ∈ Ω, signedP (w i) (F i)| ≤ δ + 2*ε := by
  rw [signedP_eq, expect_comm]
  refine (abs_expect_le _ _).trans ?_
  exact (expect_le_expect (g := fun _ => δ + 2*ε)
    (fun z _ => signed_le hw (hd z) (hc z))).trans_eq (Fintype.expect_const _)

theorem signedT_le (hw : ∀ i ∈ Ω, ∀ t, 0 ≤ F i t ∧ F i t ≤ w i t)
    (hd : ∀ z, |separated Ω w F (formsT z)| ≤ δ)
    (hc : ∀ z s, collisionCost Ω w (formsT z) s ≤ ε) :
    |𝔼 i ∈ Ω, signedT (w i) (F i)| ≤ δ + 2*ε := by
  rw [signedT_eq, expect_comm]
  refine (abs_expect_le _ _).trans ?_
  exact (expect_le_expect (g := fun _ => δ + 2*ε)
    (fun z _ => signed_le hw (hd z) (hc z))).trans_eq (Fintype.expect_const _)

end ShortAP
