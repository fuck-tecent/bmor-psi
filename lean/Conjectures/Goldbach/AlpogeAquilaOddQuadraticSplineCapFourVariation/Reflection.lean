import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Minima
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Exclusions

noncomputable section

open Set Finset MeasureTheory

namespace AquilaSpline

def reflects (m : ℕ) (R : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x, f (R-x) = (-1:ℝ)^(m+1)*f x

theorem reflects_step {m : ℕ} {R : ℝ} {f : ℝ → ℝ} (hf : reflects m R f) (a : ℝ) :
    reflects (m+1) (R-a) (stepDiff a f) := by
  intro x
  unfold stepDiff
  rw [show R-a-x = R-(x+a) by ring, show R-(x+a)+a = R-x by ring, hf (x+a), hf x, pow_succ]
  ring

theorem diff_reflect_zero {ι : Type*} [Fintype ι] {m : ℕ} {R : ℝ} {f : ℝ → ℝ}
    (hf : reflects m R f) (x : ι → ℝ) (hx : ∑ i, x i = R) (hn : ¬ Odd (Fintype.card ι+m)) :
    diff f x = 0 := by
  classical
  let F := fun J : Finset ι ↦ (-1:ℝ)^J.card * f (∑ j ∈ J, x j)
  have heven : Even (Fintype.card ι + m) := Nat.not_odd_iff_even.mp hn
  have hsign : (-1:ℝ)^(Fintype.card ι)*(-1)^(m+1) = -1 := by
    rw [← pow_add, ← Nat.add_assoc, pow_succ, heven.neg_one_pow]
    ring
  have hcompl (J : Finset ι) : (-1:ℝ)^Jᶜ.card = (-1:ℝ)^(Fintype.card ι)*(-1)^J.card := by
    have hc : Fintype.card ι = Jᶜ.card + J.card := by simp [Finset.card_compl, Nat.sub_add_cancel J.card_le_univ]
    rw [hc, pow_add, mul_assoc, ← pow_add]
    have he : Even (J.card+J.card) := ⟨J.card,rfl⟩
    rw [he.neg_one_pow,mul_one]
  have hF (J : Finset ι) : F Jᶜ = -F J := by
    have hs : ∑ j ∈ Jᶜ, x j = R - ∑ j ∈ J, x j := by linarith [J.sum_compl_add_sum x]
    dsimp only [F]
    rw [hs, hf, hcompl]
    calc
      _ = ((-1:ℝ)^Fintype.card ι*(-1)^(m+1))*((-1)^J.card*f (∑ j ∈ J, x j)) := by ring
      _ = _ := by rw [hsign]; ring
  let e : Finset ι ≃ Finset ι := Function.Involutive.toPerm compl compl_involutive
  have h := e.sum_comp F
  change (∑ J : Finset ι, F Jᶜ) = ∑ J : Finset ι, F J at h
  simp only [hF,Finset.sum_neg_distrib] at h
  change (∑ J ∈ (univ : Finset ι).powerset, F J) = 0
  rw [Finset.powerset_univ]
  linarith

theorem step_support {f : ℝ → ℝ} {a L U : ℝ} (ha : 0 ≤ a) (h : Function.support f ⊆ Icc L U) :
    Function.support (stepDiff a f) ⊆ Icc (L-a) U := by
  intro x hx
  change f x-f (x+a) ≠ 0 at hx
  by_cases hh : f x = 0
  · have h' : f (x+a) ≠ 0 := fun he ↦ hx (by rw [hh,he,sub_self])
    exact ⟨by linarith [(h h').1],by linarith [(h h').2]⟩
  · exact ⟨by linarith [(h hh).1],(h hh).2⟩

end AquilaSpline
