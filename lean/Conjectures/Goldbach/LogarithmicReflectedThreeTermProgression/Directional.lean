import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalApply
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalBuild
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalTail

/-! Directional estimates for both lifted progression patterns. -/
noncomputable section
namespace ShortAP.Directional
open Finset Filter


private theorem parameters {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {m a b : ℕ} (p : Scheme m a b), p.C = 2^200 →
      p.Variance δ → lossOne p.q p.L p.A p.B p.r p.s ≤ δ →
      lossTwo p.q p.L p.A p.B p.r p.s ≤ δ → TestBound p.q p.A p.B p.W p.ν p.f p.E p.J p.Z ε :=
  by
    apply Scheme.choose_delta hε
    positivity

theorem test_P (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ {q : ℕ} {ν : ℤ → ℝ} {E J Y : Finset ℤ}
      {A B : Vec 2 → Fin 2 → ℤ} {r s : ℤ},
      q.Prime → L X ^ 59 ≤ q ^ 10 → 20 * q * W X ≤ H X →
      LiftP q A B r s → LinearShift A r → LinearShift B s →
      (∀ l ∈ box 2 q, ∀ i, |A l i| ≤ 10*(q:ℤ)) →
      (∀ l ∈ box 2 q, ∀ i, |B l i| ≤ 10*(q:ℤ)) →
      Sieve X ν → Long X J → Long X Y →
      (∀ x ∈ J, (X:ℤ) ≤ 4*x ∧ 10*x ≤ 19*(X:ℤ)) →
      (∀ n ∈ E, ∀ x ∈ J, n-x ∈ Y) →
      (X:ℝ) ≤ (E.card:ℝ) * (L X:ℝ)^R → (∀ n ∈ E, |n| ≤ 2*(X:ℤ)) →
      TestBound q A B (W X) ν (f X) E J (Z X) ε := by
  obtain ⟨δ,hδ,hd⟩ := parameters hε
  filter_upwards [test_of_scheme R hδ hd,
    L_tendsto.eventually (loss_P_small 1 δ zero_lt_one hδ)] with X htest hsmall
  intro q ν E J Y A B r s hq hlow hhigh hl
  have ht := hsmall q hq hlow A B r s hl
  rw [one_mul] at ht
  have hr := hl.1
  have hs := hl.2.1
  exact htest (by decide : 2 ≤ 4) (by decide : 2 ≤ 2) (by decide : 2 ≤ 4)
    (by rw [abs_le]; omega) (by rw [abs_le]; omega) hq hhigh ht.1 ht.2

theorem test_T (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ {q : ℕ} {ν : ℤ → ℝ} {E J Y : Finset ℤ}
      {A : Vec 4 → Fin 2 → ℤ} {B : Vec 4 → Fin 4 → ℤ} {r s : ℤ},
      q.Prime → L X ^ 59 ≤ q ^ 10 → 20 * q * W X ≤ H X →
      LiftT q A B r s → LinearShift A r → LinearShift B s →
      (∀ l ∈ box 4 q, ∀ i, |A l i| ≤ 10*(q:ℤ)) →
      (∀ l ∈ box 4 q, ∀ i, |B l i| ≤ 10*(q:ℤ)) →
      Sieve X ν → Long X J → Long X Y →
      (∀ x ∈ J, (X:ℤ) ≤ 4*x ∧ 10*x ≤ 19*(X:ℤ)) →
      (∀ n ∈ E, ∀ x ∈ J, n-x ∈ Y) →
      (X:ℝ) ≤ (E.card:ℝ) * (L X:ℝ)^R → (∀ n ∈ E, |n| ≤ 2*(X:ℤ)) →
      TestBound q A B (W X) ν (f X) E J (Z X) ε := by
  obtain ⟨δ,hδ,hd⟩ := parameters hε
  filter_upwards [test_of_scheme R hδ hd,
    L_tendsto.eventually (loss_T_small 1 δ zero_lt_one hδ)] with X htest hsmall
  intro q ν E J Y A B r s hq hlow hhigh hl
  have ht := hsmall q hq hlow A B r s hl
  rw [one_mul] at ht
  have hs := hl.1
  have hr := hl.2.1
  exact htest (by decide : 4 ≤ 4) (by decide : 2 ≤ 2) (by decide : 4 ≤ 4)
    (by rw [abs_le]; omega) (by rw [abs_le]; omega) hq hhigh ht.1 ht.2

end ShortAP.Directional
