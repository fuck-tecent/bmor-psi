import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BadJ

/- The two differences inside a sample are independent. For u+v and u-v
freeze the second difference before averaging the first. -/
namespace GBDiag.Schedule

open Finset
open scoped BigOperators
noncomputable section

private theorem inner_ne {P : ℕ} (h : 1 ≤ P) : (seg P).Nonempty :=
  ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩

private theorem step_abs {m P : ℕ} {z z' x : ℤ} (hP : P ≤ m^6)
    (hx : x.natAbs ≤ m^7) (hz : z ∈ seg P) (hz' : z' ∈ seg P) :
    (x * (z'-z)).natAbs ≤ m^13 := by
  obtain ⟨hz₁, hz₂⟩ := mem_Icc.mp hz
  obtain ⟨hz₁', hz₂'⟩ := mem_Icc.mp hz'
  rw [Int.natAbs_mul, show m^13 = m^7*m^6 by ring]
  exact Nat.mul_le_mul hx (le_trans (by omega : (z'-z).natAbs ≤ P) hP)

private theorem shift_avg {w m P : ℕ} {δ : ℝ} (hw : AffineBudget w 2 256 δ)
    (hm : 2 ≤ m) (hl : m ≤ P) (hP : P ≤ m^6)
    {x : ℤ} (hx : x.natAbs ≤ m^7) (hx0 : x ≠ 0)
    {z : ℤ} (hz : z ∈ seg P) {b : ℤ} (hb : b.natAbs ≤ m^13) :
    (𝔼 z' ∈ seg P, ellLoss w 2 256 (x*(z'-z)+b)) ≤ ellLoss w 2 512 x + δ := by
  let c := b - x*z
  have hu (z' : ℤ) : x*z' + c = x*(z'-z)+b := by unfold c; ring
  have H := hw 256 le_rfl x c 1 ↑P hx0 (by
    intro z' hz'
    rw [hu, Int.card_Icc]
    apply (Int.natAbs_add_le _ _).trans
    apply (Nat.add_le_add (step_abs hP hx hz hz') hb).trans
    calc
      _ = 2 * m^13 := by ring
      _ ≤ m * m^13 := Nat.mul_le_mul_right _ hm
      _ = m^14 := by ring
      _ ≤ m^16 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 16)
  simpa only [seg, hu] using H

private theorem inner_row {w m P : ℕ} {δ : ℝ} (hw : AffineBudget w 2 256 δ)
    (hm : 2 ≤ m) (hl : m ≤ P) (hP : P ≤ m^6)
    {x : ℤ} (hx : x.natAbs ≤ m^7) (hx0 : x ≠ 0)
    {z : ℤ} (hz : z ∈ seg P) {v : ℤ} (hv : v.natAbs ≤ m^13) :
    (𝔼 z' ∈ seg P,
      let u := x*(z'-z)
      ellLoss w 2 32 (u*v*(u-v)*(u+v))) ≤
      3 * (ellLoss w 2 512 x + δ) + ellLoss w 2 256 v := by
  have hu := shift_avg hw hm hl hP hx hx0 hz (b:=0) (by simp)
  have hp := shift_avg hw hm hl hP hx hx0 hz hv
  have hn := shift_avg hw hm hl hP hx hx0 hz (b := -v) (by simpa using hv)
  simp only [add_zero] at hu
  apply le_trans (expect_le_expect fun z' _ =>
    ellLoss_four w (by norm_num : (0:ℝ) ≤ 2) 32 (x*(z'-z)) v (x*(z'-z)-v) (x*(z'-z)+v))
  rw [expect_add_distrib, expect_add_distrib, expect_add_distrib, expect_const (inner_ne (by omega))]
  simp only [sub_eq_add_neg, show 32 * 8 = 256 by decide]
  simp only [sub_eq_add_neg] at hu hp hn
  linarith only [hu,hp,hn]


private theorem box_swap {P Q : ℕ} (F : ℤ → ℤ → ℤ → ℤ → ℝ) :
    (𝔼 z ∈ ((seg P ×ˢ seg P) ×ˢ (seg Q ×ˢ seg Q)), F z.1.1 z.1.2 z.2.1 z.2.2) =
    (𝔼 t ∈ seg Q, 𝔼 t' ∈ seg Q, 𝔼 z ∈ seg P, 𝔼 z' ∈ seg P, F z z' t t') := by
  rw [expect_product, expect_comm]
  simp only [expect_product]

theorem disc_inner {w m P Q : ℕ} {δ : ℝ} (hw : AffineBudget w 2 256 δ)
    (hδ : 0 ≤ δ) (hm : 2 ≤ m) (hl : m ≤ P) (hl' : m ≤ Q) (hP : P ≤ m^6) (hQ : Q ≤ m^6)
    {x y : ℤ} (hx : x.natAbs ≤ m^7) (hy : y.natAbs ≤ m^7) :
    (𝔼 z ∈ ((seg P ×ˢ seg P) ×ˢ (seg Q ×ˢ seg Q)),
      let u := x*(z.1.2-z.1.1)
      let v := y*(z.2.2-z.2.1)
      ellLoss w 2 32 (u*v*(u-v)*(u+v))) ≤
      3 * (ellLoss w 2 512 x + δ) + (ellLoss w 2 512 y + δ) := by
  have hK : (0:ℝ) ≤ 2 := by norm_num
  have hneP := inner_ne (P:=P) (by omega)
  have hneQ := inner_ne (P:=Q) (by omega)
  have hR : 0 ≤ 3 * (ellLoss w 2 512 x + δ) + (ellLoss w 2 512 y + δ) := add_nonneg (mul_nonneg (by norm_num) (add_nonneg (ellLoss_nonneg w hK _ x) hδ))
      (add_nonneg (ellLoss_nonneg w hK _ y) hδ)
  have hne := (hneP.product hneP).product (hneQ.product hneQ)
  by_cases hx0 : x = 0
  · apply le_trans _ hR
    apply expect_le hne
    intro i _
    simp only [hx0, zero_mul, ellLoss_zero, le_refl]
  by_cases hy0 : y = 0
  · apply le_trans _ hR
    apply expect_le hne
    intro i _
    simp only [hy0, zero_mul, mul_zero, ellLoss_zero, le_refl]
  rw [box_swap (P:=P) (Q:=Q) (fun z z' t t' =>
    let u := x*(z'-z)
    let v := y*(t'-t)
    ellLoss w 2 32 (u*v*(u-v)*(u+v)))]
  apply expect_le hneQ
  intro t ht
  calc
    _ ≤ 𝔼 t' ∈ seg Q, (3 * (ellLoss w 2 512 x + δ) + ellLoss w 2 256 (y*(t'-t))) := by
      apply expect_le_expect
      intro t' ht'
      apply expect_le hneP
      intro z hz
      exact inner_row hw hm hl hP hx hx0 hz (step_abs hQ hy ht ht')
    _ ≤ _ := by
      rw [expect_add_distrib, expect_const hneQ]
      apply add_le_add_right
      simpa only [add_zero] using shift_avg hw hm hl' hQ hy hy0 ht (b:=0) (by simp)

end
end GBDiag.Schedule
