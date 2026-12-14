import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.CutSmallTransferenceBase

/- Successive removal of three difference distributions. Positivity is used only
after another direction has been averaged, including its diagonal. -/
namespace GBDiag.FejerGroup

noncomputable section
open Finset
open scoped BigOperators

variable {P : ℕ} [NeZero P]

def squareFace (f : ZMod P → ℝ) (u v x : ZMod P) : ℝ :=
  f x * f (x + u) * f (x + v) * f (x + u + v)

def corr (f : ZMod P → ℝ) (u v z : ZMod P) : ℝ :=
  𝔼 x, squareFace f u v x * squareFace f u v (x + z)

def sample (S : Finset ℤ) (p : ℤ → ZMod P) (g : ZMod P → ℝ) : ℝ :=
  𝔼 i ∈ S, 𝔼 j ∈ S, g (p j - p i)

private lemma sample_comm (S : Finset ℤ) (p : ℤ → ZMod P) (g : ZMod P → ZMod P → ℝ) :
    sample S p (fun z => 𝔼 x, g z x) = 𝔼 x, sample S p (fun z => g z x) := by
  unfold sample
  rw [expect_comm univ]
  exact expect_congr rfl (fun _ _ => expect_comm _ _ _)

omit [NeZero P] in
private lemma sample_nonneg (S : Finset ℤ) (p : ℤ → ZMod P) (g : ZMod P → ℝ)
    (hg : ∀ z, 0 ≤ g z) : 0 ≤ sample S p g :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => hg _

private lemma sample_le {S : Finset ℤ} {p : ℤ → ZMod P} (hS : S.Nonempty)
    (hp : Set.InjOn p S) (g : ZMod P → ℝ) (hg : ∀ z, 0 ≤ g z) :
    sample S p g ≤ ((P : ℝ) / S.card) * (𝔼 z, g z) := by
  classical
  refine expect_le hS (fun i _ => ?_)
  have h : Set.InjOn (fun j => p j - p i) S :=
    fun _ hj _ hk he => hp hj hk (sub_left_inj.mp he)
  have hs : (∑ j ∈ S, g (p j - p i)) ≤ ∑ z, g z := by
    rw [← sum_image h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hg z
  have hcard := Fintype.card_mul_expect g
  rw [ZMod.card] at hcard
  rw [expect_eq_sum_div_card, div_mul_eq_mul_div, hcard]
  exact div_le_div_of_nonneg_right hs (by positivity)

private lemma sample_corr_nonneg (S : Finset ℤ) (p : ℤ → ZMod P)
    (f : ZMod P → ℝ) (u v : ZMod P) : 0 ≤ sample S p (corr f u v) := by
  let a := squareFace f u v
  have h (i j : ℤ) :
      corr f u v (p j - p i) = 𝔼 x, a (x + p i) * a (x + p j) := by
    symm
    exact Fintype.expect_equiv (Equiv.addRight (p i)) _ _ fun x => by
      change a (x + p i) * a (x + p j) = a (x + p i) * a (x + p i + (p j - p i))
      rw [show x + p i + (p j - p i) = x + p j by abel]
  have he : sample S p (corr f u v) = 𝔼 x, (𝔼 i ∈ S, a (x + p i)) ^ 2 := by
    unfold sample
    simp_rw [h, sq, expect_mul_expect]
    rw [expect_comm univ]
    exact expect_congr rfl (fun _ _ => expect_comm _ _ _)
  rw [he]
  exact expect_nonneg fun _ _ => sq_nonneg _

private lemma corr_swap (f : ZMod P → ℝ) (u v z : ZMod P) :
    corr f u v z = corr f u z v := by
  unfold corr
  refine expect_congr rfl fun x _ => ?_
  unfold squareFace
  rw [add_right_comm x z u, add_right_comm x v u]
  rw [add_right_comm x z v, add_right_comm (x+u) z v]
  ring

private lemma corr_nonneg (f : ZMod P → ℝ) (u z : ZMod P) : 0 ≤ 𝔼 v, corr f u v z := by
  simp_rw [corr_swap f u _ z]
  let a := squareFace f u z
  have h (x : ZMod P) : (𝔼 v, a (x + v)) = 𝔼 v, a v :=
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  change 0 ≤ 𝔼 v, 𝔼 x, a x * a (x + v)
  rw [expect_comm]
  simp_rw [← mul_expect, h, ← expect_mul]
  exact mul_self_nonneg _

private lemma corr_u3 (f : ZMod P → ℝ) :
    (𝔼 u, 𝔼 v, 𝔼 z, corr f u v z) = MrtTt2018.u3Pow8Real f := by
  unfold corr
  conv_rhs => unfold MrtTt2018.u3Pow8Real
  have e (u v z x : ZMod P) :
      squareFace f u v x * squareFace f u v (x + z) =
        f x * f (x+u) * f (x+v) * f (x+z) * f (x+u+v) * f (x+u+z) *
          f (x+v+z) * f (x+u+v+z) := by
    unfold squareFace
    rw [add_right_comm x z u, add_right_comm x z v, add_right_comm (x+u) z v]
    ring
  simp_rw [e]
  conv_lhs =>
    enter [2, u, 2, v]
    rw [expect_comm]
  conv_lhs =>
    enter [2, u]
    rw [expect_comm]
  rw [expect_comm]
  simp_rw [Fintype.expect_eq_sum_div_card, ZMod.card, ← sum_div]
  ring

private lemma strip_inner {S : Finset ℤ} {p : ℤ → ZMod P} (hS : S.Nonempty)
    (hp : Set.InjOn p S) (f : ZMod P → ℝ) (u : ZMod P) :
    (𝔼 v, sample S p (corr f u v)) ≤ (P : ℝ) / S.card * (𝔼 v, 𝔼 z, corr f u v z) := by
  rw [← sample_comm S p (fun z v => corr f u v z), expect_comm]
  exact sample_le hS hp _ (corr_nonneg f u)

theorem sample_cube_le (f : ZMod P → ℝ)
    {S₁ S₂ S₃ : Finset ℤ} {p₁ p₂ p₃ : ℤ → ZMod P}
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) (h₃ : S₃.Nonempty)
    (i₁ : Set.InjOn p₁ S₁) (i₂ : Set.InjOn p₂ S₂) (i₃ : Set.InjOn p₃ S₃) :
    sample S₁ p₁ (fun u => sample S₂ p₂ (fun v => sample S₃ p₃ (corr f u v))) ≤
      (P : ℝ) / S₁.card * (P / (S₂.card : ℝ) *
        (P / (S₃.card : ℝ) * MrtTt2018.u3Pow8Real f)) := by
  refine (sample_le h₁ i₁ _ (fun u => sample_nonneg _ _ _
    (fun v => sample_corr_nonneg _ _ _ u v))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← corr_u3, mul_expect, mul_expect]
  refine expect_le_expect fun u _ => ?_
  refine (sample_le h₂ i₂ _ (fun v => sample_corr_nonneg _ _ _ u v)).trans ?_
  exact mul_le_mul_of_nonneg_left (strip_inner h₃ i₃ f u) (by positivity)

end
end GBDiag.FejerGroup
