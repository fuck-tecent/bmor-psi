import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DecoupleRow

/-! Truncation and passage to arbitrary bounded tests of the reflected variable. -/
noncomputable section
namespace ShortAP.Decouple

open Finset
open scoped BigOperators Classical

private def clip (x : ℝ) := if |x| ≤ 3 then x else 0

private theorem abs_clip (x : ℝ) : |clip x| ≤ 3 := by
  unfold clip
  split
  · assumption
  · norm_num

private theorem clip_error {x v : ℝ} (hx : |x| ≤ v) :
    x^2 ≤ x * clip x + 9 * (v-2)^2 := by
  unfold clip
  split
  · nlinarith only [sq_nonneg (v-2)]
  · rename_i h
    have h1 : |x| ≤ 3 * (v-2) := by linarith only [hx, lt_of_not_ge h]
    nlinarith only [sq_abs x, pow_le_pow_left₀ (abs_nonneg _) h1 2]

variable {E J Y : Finset ℤ} {Z δ : ℝ} {g B : ℤ → ℝ}

private theorem row_error (p : Input E J Y Z δ g B) (hE : E.Nonempty) :
    (∑ y ∈ Y, row E J g y ^ 2) ≤
      (∑ y ∈ Y, row E J g y * clip (row E J g y)) + 9 * (δ^2 * Z) := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left p.Vvar (by norm_num : (0:ℝ) ≤ 9)))
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  rw [expect_sub_distrib, expect_const hE]
  apply clip_error
  apply (abs_expect_le _ _).trans
  apply expect_le_expect
  intro n hn
  unfold restricted
  split
  · exact p.gV _ (by assumption)
  · rw [abs_zero]
    exact p.V0 n hn y hy

private theorem pointwise_payment {b u x : ℝ} (hb : 0 ≤ b) (hu : b ≤ u)
    (hδ : 0 < δ) : δ * |x*b| ≤ δ^2 * u + u*x^2 := by
  rw [abs_mul, abs_of_nonneg hb]
  have h : δ * |x| ≤ δ^2 + x^2 := by
    nlinarith only [sq_nonneg (δ - |x|), sq_abs x,sq_nonneg x,sq_nonneg δ]
  have h1 := mul_le_mul h hu hb (by positivity)
  linarith only [h1]

private theorem paid (p : Input E J Y Z δ g B)
    (hE : E.Nonempty) (hZ : 0 < Z) (hδ : 0 < δ)
    (hY : ∀ n ∈ E, ∀ x ∈ J, n-x ∈ Y) :
    δ * |(𝔼 n ∈ E, (∑ x ∈ J, g x * B (n-x)) / Z)| ≤
      161*δ^2 + (𝔼 n ∈ E, (∑ x ∈ J, g x * clip (row E J g (n-x))) / Z) := by
  rw [← expect_div, ← expect_div, row_sum hY g B,
    row_sum hY g (fun y => clip (row E J g y)), abs_div, abs_of_pos hZ,
    ← mul_div_assoc, div_le_iff₀ hZ, add_mul, div_mul_cancel₀ _ hZ.ne']
  let R := row E J g
  calc
    _ ≤ δ * (∑ y ∈ Y, |R y * B y|) :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hδ.le
    _ ≤ ∑ y ∈ Y, (δ^2 * p.U y + p.U y * R y ^ 2) := by
        rw [mul_sum]
        exact sum_le_sum fun y hy => pointwise_payment (p.BU y hy).1 (p.BU y hy).2 hδ
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        have he := p.excess hE hδ hZ hY
        simp only [sub_mul, one_mul, sum_sub_distrib] at he
        unfold R
        linarith only [he, mul_le_mul_of_nonneg_left p.Umass (sq_nonneg δ), row_error p hE]

theorem estimate {ι : Type} {E J Y : Finset ℤ} {Z δ : ℝ}
    (hE : E.Nonempty) (hZ : 0 < Z) (hδ : 0 < δ)
    (hY : ∀ n ∈ E, ∀ x ∈ J, n-x ∈ Y)
    (S : Finset ι) (A : ι → Prop) (g B : ι → ℤ → ℝ)
    (hm : ∀ l ∈ S, A l → Nonempty (Input E J Y Z δ (g l) (B l)))
    (hz : ∀ l ∈ S, ¬ A l → ∀ y ∈ Y, B l y = 0)
    (ht : ∀ D : ι → ℤ → ℝ, (∀ l y, |D l y| ≤ 3) →
      (∀ l y, D l y ≠ 0 → A l) →
      |(𝔼 l ∈ S, 𝔼 n ∈ E, (∑ x ∈ J, g l x * D l (n-x)) / Z)| ≤ δ^2) :
    |(𝔼 l ∈ S, 𝔼 n ∈ E, (∑ x ∈ J, g l x * B l (n-x)) / Z)| ≤ 200*δ := by
  by_cases hs : S.Nonempty
  · let D (l : ι) (y : ℤ) := if A l then clip (row E J (g l) y) else 0
    have hD : ∀ l y, |D l y| ≤ 3 := by
      intro l y
      unfold D
      split
      · exact abs_clip _
      · norm_num
    have hA : ∀ l y, D l y ≠ 0 → A l := by
      intro l y h
      by_contra hn
      exact h (ite_eq_right hn)
    let value (C : ι → ℤ → ℝ) (l : ι) :=
      𝔼 n ∈ E, (∑ x ∈ J, g l x * C l (n-x)) / Z
    have ht' : (𝔼 l ∈ S, value D l) ≤ δ^2 := (le_abs_self _).trans (ht D hD hA)
    apply le_of_mul_le_mul_left _ hδ
    calc
      _ ≤ δ * (𝔼 l ∈ S, |value B l|) :=
        mul_le_mul_of_nonneg_left (abs_expect_le _ _) hδ.le
      _ ≤ 𝔼 l ∈ S, (161*δ^2 + value D l) := by
        rw [mul_expect]
        refine expect_le_expect fun l hl => ?_
        by_cases ha : A l
        · obtain ⟨p⟩ := hm l hl ha
          simpa only [value, D, ha, ite_true] using paid p hE hZ hδ hY
        · have hzero : value B l = 0 := by
            unfold value
            refine (expect_congr rfl (g := fun _ => (0:ℝ)) ?_).trans (expect_const hE _)
            intro n hn
            have : (∑ x ∈ J, g l x * B l (n-x)) = 0 :=
              sum_eq_zero fun x hx => by rw [hz l hl ha _ (hY n hn x hx), mul_zero]
            rw [this,zero_div]
          rw [hzero]
          simp [value,D,ha]
          positivity
      _ ≤ _ := by
        rw [expect_add_distrib, expect_const hs]
        linarith only [ht',sq_nonneg δ]
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp
    positivity

end ShortAP.Decouple
