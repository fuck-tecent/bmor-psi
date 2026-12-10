import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleQuadrant

namespace LiouvilleQuadrant
open Finset

/-- With at most `A n^t` short tuples, row savings of order `t+2` and Gram
savings of order `2t+4` absorb every tuple. The exceptional rectangle retains
its original density, independently of `A` and the number of tuples. -/
theorem normalized {α β ι : Type*} [DecidableEq α] [DecidableEq β]
    (rows : Finset α) (cols : Finset β) (er : Finset α) (ec : Finset β)
    (hr : er ⊆ rows) (hc : ec ⊆ cols) (hrn : rows.Nonempty) (hcn : cols.Nonempty)
    (T : Finset ι) (W : ι → α → β → ℝ) (n : ℕ) (hn : 0 < n) (t : ℕ)
    (A R G : ℝ) (hR : 0 ≤ R) (hG : 0 ≤ G) (hT : T.card ≤ A * (n : ℝ)^t)
    (hu : ∀ x ∈ er, ∀ y ∈ ec, |∑ d ∈ T, W d x y| ≤ 1)
    (hrow : ∀ d ∈ T, ∀ x ∈ rows \ er, |∑ y ∈ cols, W d x y| ≤
      (cols.card : ℝ) * (R / (n : ℝ)^(t+2)))
    (henergy : ∀ d ∈ T, ∑ x ∈ rows, (∑ y ∈ cols \ ec, W d x y)^2 ≤
      (rows.card : ℝ) * ((cols.card : ℝ) * (G/(n:ℝ)^(t+2)))^2) :
    (∑ x ∈ rows, |∑ y ∈ cols, ∑ d ∈ T, W d x y|) / ((rows.card : ℝ) * cols.card) ≤
      ((er.card : ℝ) / rows.card) * ((ec.card : ℝ) / cols.card) + A*(R+G)/(n:ℝ)^2 := by
  classical
  let X := (rows.card : ℝ)
  let Y := (cols.card : ℝ)
  let N := (n:ℝ)^(t+2)
  have hx : 0 < X := by dsimp [X]; exact_mod_cast hrn.card_pos
  have hy : 0 < Y := by dsimp [Y]; exact_mod_cast hcn.card_pos
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < N := by dsimp [N]; positivity
  have he : (er.card : ℝ) ≤ X := by dsimp [X]; exact_mod_cast card_le_card hr
  have hs : ((rows \ er).card : ℝ) ≤ X := by dsimp [X]; exact_mod_cast card_le_card (sdiff_subset (s:=rows) (t:=er))
  have hsq : Real.sqrt ((er.card : ℝ) * (X*(Y*(G/N))^2)) ≤ X*(Y*(G/N)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc _ ≤ X * (X*(Y*(G/N))^2) := mul_le_mul_of_nonneg_right he (by positivity)
         _ = _ := by ring
  have hquad := mixed_square_quadrant rows cols er ec hr hc T W
    (fun _ => Y*(R/N)) (fun _ => X*(Y*(G/N))^2) hu hrow henergy
  simp only [sum_const, nsmul_eq_mul] at hquad
  apply (div_le_iff₀ (show 0 < X*Y by positivity)).mpr
  refine hquad.trans ?_
  calc
    _ ≤ X*((T.card:ℝ)*(Y*(R/N))) + (er.card:ℝ)*ec.card + (T.card:ℝ)*(X*(Y*(G/N))) := by
      gcongr
    _ = (er.card:ℝ)*ec.card + X*Y*((T.card:ℝ)*((R+G)/N)) := by ring
    _ ≤ (er.card:ℝ)*ec.card + X*Y*((A*(n:ℝ)^t)*((R+G)/N)) := by gcongr
    _ = _ := by
      change _ = ((er.card/X)*(ec.card/Y) + A*(R+G)/(n:ℝ)^2)*(X*Y)
      dsimp only [N]
      rw [pow_add]
      field_simp

end LiouvilleQuadrant
