import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BadInner
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScheduleStep

/- The discriminant contains a fixed finite number of affine factors. The
constant obtained for its averaged sixteenth power does not depend on this
number, since the prime threshold is chosen after the number of factors. -/
namespace GBDiag.Schedule

open Finset Filter
open scoped BigOperators
noncomputable section

private theorem rad_shift_avg {w m Y C r l : ℕ} {δ : ℝ} (hw : AffineBudget w 2 l δ)
    (hr : r ≤ l) (hm : 2 ≤ m) (hmY : m ≤ Y) (hY : Y ≤ m^6)
    (hc : 0 < C) (hC : C ≤ m) (hcw : C ≤ w) {x : ℤ} (hx : x.natAbs ≤ m^7) :
    (𝔼 g ∈ rad Y, ellLoss w 2 r ((C:ℤ)*(x+g))) ≤ δ := by
  have hu (g : ℤ) : (C:ℤ)*g + (C:ℤ)*x = (C:ℤ)*(x+g) := by ring
  have h := hw.small hr (by omega : (C:ℤ) ≠ 0) (by omega) ((C:ℤ)*x) (-(Y:ℤ)) Y (by
    intro g hg
    rw [hu, Int.natAbs_mul, Int.natAbs_natCast]
    change _ ≤ (rad Y).card ^ 16
    rw [bad_rad_size]
    have hg' := (bad_rad_abs (Z:=Y) hg).trans (hY.trans
      (Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 6 ≤ 7)))
    apply (Nat.mul_le_mul hC ((Int.natAbs_add_le _ _).trans (Nat.add_le_add hx hg'))).trans
    calc
      _ = m * (2 * m^7) := by ring
      _ ≤ m * (m * m^7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm)
      _ = m^9 := by ring
      _ ≤ m^16 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _)
  simpa only [hu, rad] using h

private theorem coeff_size {m a Z : ℕ} (hm : 2 ≤ m) (ha : a ≤ m) (hZ : Z ≤ m^6)
    {x : ℤ} (hx : x ∈ rad Z) {z : ℤ} (hz : z = 1 ∨ z = x) :
    ((a:ℤ)*z).natAbs ≤ m^7 := by
  rw [Int.natAbs_mul, Int.natAbs_natCast, show m^7 = m*m^6 by ring]
  apply Nat.mul_le_mul ha
  rcases hz with rfl | rfl
  · simpa only [Int.natAbs_one] using Nat.one_le_pow 6 m (by omega)
  · exact (bad_rad_abs hx).trans hZ

private theorem coeff_avg {w m Z a l : ℕ} {δ : ℝ} (hw : AffineBudget w 2 l δ)
    (hl : 512 ≤ l) (hδ : 0 ≤ δ) (hm : 2 ≤ m) (hmZ : m ≤ Z) (hZ : Z ≤ m^6)
    (ha : 0 < a) (ham : a ≤ m) (haw : a ≤ w)
    (z : ℤ → ℤ) (hz : z = (fun _ => 1) ∨ z = id) :
    (𝔼 h ∈ rad Z, ellLoss w 2 512 ((a:ℤ) * z h)) ≤ δ := by
  rcases hz with rfl | rfl
  · rw [expect_const (rad_ne _), mul_one, ellLoss_of_small _ _ _ (by simpa using haw : (a:ℤ).natAbs ≤ w)]
    exact hδ
  · simpa only [zero_add, id_eq] using rad_shift_avg hw hl hm hmZ hZ ha ham haw
      (x:=0) (by simp)

private def stepSum (j C B w : ℕ) (h g : ℤ) : ℝ :=
  ∑ i ∈ band B, ellLoss w 2 (32 * 2^B) ((C:ℤ) * ((i:ℤ) * (if j = 3 then h else 1) + g))

private theorem stepSum_avg {w m Z Y C B : ℕ} {δ : ℝ}
    (hw : AffineBudget w 2 (512 + 32 * 2^B) δ)
    (hm : 2 ≤ m) (hmY : m ≤ Y) (hY : Y ≤ m^6) (hZ : Z ≤ m^6)
    (hc : 0 < C) (hC : C ≤ m) (hcw : C ≤ w) (hB : 2*B ≤ m)
    (j : ℕ) {h : ℤ} (hh : h ∈ rad Z) :
    (𝔼 g ∈ rad Y, stepSum j C B w h g) ≤ B * δ := by
  unfold stepSum
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ _ ∈ band B, δ := by
      apply sum_le_sum
      intro i hi
      have him := (mem_Ico.mp hi).2.le.trans hB
      exact rad_shift_avg hw (Nat.le_add_left _ _) hm hmY hY hc hC hcw
        (coeff_size hm him hZ hh (by split <;> simp))
    _ = _ := by rw [sum_const, nsmul_eq_mul, band_card]

private def innerCost (w j a b C B : ℕ) (δ : ℝ) (h g : ℤ) : ℝ :=
  3 * (ellLoss w 2 512 ((a:ℤ)*(if j = 1 then 1 else h)) + δ) +
    (ellLoss w 2 512 ((b:ℤ)*(if j = 3 then g else 1)) + δ) +
    stepSum j C B w h g

private theorem cost_bound {w m Z Y P Q B j a b C : ℕ} {δ : ℝ} (hw : AffineBudget w 2 256 δ)
    (hδ : 0 ≤ δ) (hm : 2 ≤ m) (ha : a ≤ m) (hb : b ≤ m)
    (hl : m ≤ P) (hl' : m ≤ Q) (hZ : Z ≤ m^6) (hY : Y ≤ m^6)
    (hP : P ≤ m^6) (hQ : Q ≤ m^6) {h g : ℤ} (hh : h ∈ rad Z) (hg : g ∈ rad Y) :
    (𝔼 z ∈ (seg P ×ˢ seg P) ×ˢ (seg Q ×ˢ seg Q),
      ellLoss w 2 16 (disc j a b C B ((h,g),z))) ≤ innerCost w j a b C B δ h g := by
  have hK : (0:ℝ) ≤ 2 := by norm_num
  have hneP := Bessel.seg_ne (N := P) (by omega)
  have hneQ := Bessel.seg_ne (N := Q) (by omega)
  have hne := (hneP.product hneP).product (hneQ.product hneQ)
  let x := (a:ℤ)*(if j = 1 then 1 else h)
  let y := (b:ℤ)*(if j = 3 then g else 1)
  have hx : x.natAbs ≤ m^7 := coeff_size hm ha hZ hh (by split <;> simp)
  have hy : y.natAbs ≤ m^7 := coeff_size hm hb hY hg (by split <;> simp)
  calc
    _ ≤ 𝔼 z ∈ (seg P ×ˢ seg P) ×ˢ (seg Q ×ˢ seg Q),
        let u := x*(z.1.2-z.1.1)
        let v := y*(z.2.2-z.2.1)
        ellLoss w 2 32 (u*v*(u-v)*(u+v)) + stepSum j C B w h g := by
      apply expect_le_expect
      intro z _
      unfold disc
      apply (ellLoss_mul w hK 16 _ _).trans
      apply add_le_add le_rfl
      have he := ellLoss_prod w hK 32 (band B) (k j C ((h,g),z))
      rw [band_card] at he
      exact he
    _ ≤ _ := by
      simp only [expect_add_distrib, expect_const hne]
      exact add_le_add (disc_inner hw hδ hm hl hl' hP hQ hx hy) le_rfl

private theorem cost_avg {w m Z Y B j a b C : ℕ} {δ : ℝ}
    (hw : AffineBudget w 2 (512 + 32 * 2^B) δ)
    (hδ : 0 ≤ δ) (hm : 2 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < C)
    (ham : a ≤ m) (hbm : b ≤ m) (hcm : C ≤ m)
    (haw : a ≤ w) (hbw : b ≤ w) (hcw : C ≤ w) (hB : 2*B ≤ m)
    (hmZ : m ≤ Z) (hmY : m ≤ Y) (hZ : Z ≤ m^6) (hY : Y ≤ m^6) :
    (𝔼 h ∈ rad Z, 𝔼 g ∈ rad Y, innerCost w j a b C B δ h g) ≤
      (8 + (B:ℝ)) * δ := by
  have hx := coeff_avg hw (Nat.le_add_right _ _) hδ hm hmZ hZ ha ham haw
    (fun h => if j = 1 then 1 else h) (by by_cases hj : j = 1 <;> simp [hj]; exact Or.inr rfl)
  have hy := coeff_avg hw (Nat.le_add_right _ _) hδ hm hmY hY hb hbm hbw
    (fun g => if j = 3 then g else 1) (by by_cases hj : j = 3 <;> simp [hj]; exact Or.inr rfl)
  have hs : (𝔼 h ∈ rad Z, 𝔼 g ∈ rad Y, stepSum j C B w h g) ≤ B * δ :=
    expect_le (rad_ne _) (fun _ hh => stepSum_avg hw hm hmY hY hZ hc hcm hcw hB j hh)
  simp only [innerCost, expect_add_distrib, ← mul_expect, expect_const (rad_ne _)]
  linarith only [hx,hy,hs]

/-- A single high-moment bound holds in all three steps, including zero
coefficients and repeated step lengths. -/
theorem disc_moment (B j a b C : ℕ) (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) :
    ∀ᶠ w : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      ∀ Z Y P Q : ℕ, m ≤ Z → m ≤ Y → m ≤ P → m ≤ Q →
        Z ≤ m^6 → Y ≤ m^6 → P ≤ m^6 → Q ≤ m^6 →
        (𝔼 s ∈ space Z Y P Q, ell w 2 (disc j a b C B s)^16) ≤ 4 := by
  let δ : ℝ := 1 / (8 + (B:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hK : (0:ℝ) ≤ 2 := by norm_num
  filter_upwards [affine_budget hK 256 hδ, affine_budget hK (512 + 32 * 2^B) hδ,
    eventually_ge_atTop a, eventually_ge_atTop b, eventually_ge_atTop C] with w hi ho haw hbw hcw
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop a, eventually_ge_atTop b,
    eventually_ge_atTop C, eventually_ge_atTop (2*B)] with
    m hm ham hbm hcm hB Z Y P Q hmZ hmY hmP hmQ hZ hY hP hQ
  have h : (𝔼 s ∈ space Z Y P Q, ellLoss w 2 16 (disc j a b C B s)) ≤
      (8 + (B:ℝ)) * δ := by
    rw [space, expect_product, expect_product]
    apply le_trans _ (cost_avg (j:=j) ho hδ.le hm ha hb hC ham hbm hcm
      haw hbw hcw hB hmZ hmY hZ hY)
    apply expect_le_expect
    intro x hx
    apply expect_le_expect
    intro y hy
    exact cost_bound hi hδ.le hm ham hbm hmP hmQ hZ hY hP hQ hx hy
  have hnorm : (8 + (B:ℝ)) * δ = 1 := by
    unfold δ
    exact mul_one_div_cancel (by positivity)
  have hne := space_ne Z Y (P:=P) (Q:=Q) (by omega) (by omega)
  simp only [ellLoss, expect_sub_distrib, expect_const hne, hnorm] at h
  linarith

end
end GBDiag.Schedule
