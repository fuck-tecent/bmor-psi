import Mathlib
theorem Conjectures.Goldbach.AlpogeWangShortSideExponentBudget : (by
  classical
  exact
    ∀ a b y : ℝ, 0 < a → 0 ≤ b →
      y < 1/4+min (3*(a+b)/38) (9*a/50) →
      let s := min (32*(a+b)/57) (32*a/25)
      let lambda0 := min a (a+b-s)
      ∃ κ : ℝ, 0 < κ ∧
        2*y-1/2+s*(7/64)-lambda0/2 ≤ -κ ∧
        y-1/4-(1/4-7/64)*s ≤ -κ ∧
        2*(y-1/4)-lambda0 ≤ -κ) := by
  intro a b y ha hb hy s l
  let u := min (3*(a+b)/38) (9*a/50)
  have h1 : u ≤ 3*(a+b)/38 := min_le_left _ _
  have h2 : u ≤ 9*a/50 := min_le_right _ _
  have h0 : 0 ≤ u := le_min (by positivity) (by positivity)
  have hs : s = (64/9)*u := by
    dsimp only [s,u]
    rw [min_def,min_def]
    split_ifs <;> linarith
  have hl : 50/9*u ≤ l := le_min (by linarith only [h2]) (by linarith only [h1,hs])
  change y < 1/4+u at hy
  refine ⟨1/4+u-y,by linarith,?_,?_,?_⟩ <;> linarith