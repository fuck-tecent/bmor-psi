import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ContractError

open Finset
open scoped BigOperators
namespace Five.Contract
variable {X ι A B J : Type} [AddCommGroup X] [Fintype X] [Fintype ι] [Nonempty ι]
  [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
  {Z : X → ℝ} {GA : Tri A → Prop} {GB : Tri B → Prop}

theorem edge (n : X) (v : ι → X) (hZ : ∀ x, 0 ≤ Z x) (hm : (𝔼 x, Z x) = 1)
    (S : Finset J) (z : ι → A → B → J → ℝ)
    (hz : ∀ a s r j, j ∈ S → z a s r j ≤ 1) (hz0 : ∀ a s r j, j ∈ S → 0 ≤ z a s r j)
    {g : X → Tri B → J → ℝ} {g' : X → Tri A → J → ℝ}
    (hg : Energy Z GB S (level z) g) (hg' : Energy Z GA S (level z) g')
    (hhel : 0.9497 ≤ 𝔼 t, Real.sqrt (d2 Z v t * d3 Z v (n-t)))
    (hA : 0.99999 ≤ prob GA) (hB : 0.99999 ≤ prob GB) :
    ∃ t a b c s r, ok Z GB (t - v a) r ∧ ok Z GA (n - t - v b - v c) s ∧
      (∑ j ∈ S, g (t - v a) r j * g' (n - t - v b - v c) s j * piece z a b c s r j) ≤ 0.996
    := by
  have hmass := mass hZ hm hhel hA hB
  have herr := error n v hZ hm S z hz hz0 hg hg'
  by_contra hn
  have hle : (𝔼 t, 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 s, 𝔼 r, weight Z v n GA GB t a b c s r) * 0.996 ≤
      0.944 := by
    refine le_trans ?_ herr
    simp only [expect_mul]
    refine expect_le_expect fun t _ => expect_le_expect fun a _ => expect_le_expect fun b _ =>
      expect_le_expect fun c _ => expect_le_expect fun s _ => expect_le_expect fun r _ => ?_
    by_cases hw : weight Z v n GA GB t a b c s r = 0
    · rw [hw, zero_mul, zero_mul]
    obtain ⟨hr, hs⟩ := weight_ok hw
    exact mul_le_mul_of_nonneg_left
      (le_of_not_ge fun h => hn ⟨t, a, b, c, s, r, hr, hs, h⟩)
      (weight_nonneg hZ t a b c s r)
  linarith only [hmass, hle]

end Five.Contract
