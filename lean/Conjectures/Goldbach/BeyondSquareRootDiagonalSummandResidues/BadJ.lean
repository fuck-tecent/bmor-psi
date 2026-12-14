import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BadInterval
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.CollisionEuler

namespace GBDiag
open Finset Filter
open scoped BigOperators
noncomputable section

theorem ellLoss_four (w : ℕ) {K : ℝ} (hK : 0 ≤ K) (k : ℕ) (x y z t : ℤ) :
    ellLoss w K k (x*y*z*t) ≤
      ellLoss w K (k*8) x + ellLoss w K (k*8) y +
      ellLoss w K (k*8) z + ellLoss w K (k*8) t := by
  apply (ellLoss_mul w hK k _ _).trans
  apply add_le_add _ (ellLoss_mono w hK (by omega) _)
  apply (ellLoss_mul w hK (k*2) _ _).trans
  apply add_le_add _ (ellLoss_mono w hK (by omega) _)
  simpa only [show k*2*2*2 = k*8 by ring] using ellLoss_mul w hK (k*2*2) x y

theorem bad_rad_size (Z : ℕ) : (rad Z).card = 2 * Z + 1 := by
  rw [rad, Int.card_Icc]
  omega

theorem bad_rad_abs {x : ℤ} {Z : ℕ} (hx : x ∈ rad Z) : x.natAbs ≤ Z := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  omega

private theorem bad_rad_ne (Z : ℕ) : (rad Z).Nonempty :=
  ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩

private theorem bad_J_inner {w : ℕ} {K δ : ℝ} (hw : AffineBudget w K 8 δ)
    (hw' : 1 ≤ w) (Y : ℕ) (h : ℤ) (hh : h.natAbs ≤ 2*Y) :
    (𝔼 g ∈ rad Y, ellLoss w K 8 g) ≤ δ ∧
    (𝔼 g ∈ rad Y, ellLoss w K 8 (h+g)) ≤ δ ∧
    (𝔼 g ∈ rad Y, ellLoss w K 8 (h-g)) ≤ δ := by
  have hbound (a b : ℤ) (ha : a.natAbs = 1) (hb : b.natAbs ≤ 2*Y) :
      (𝔼 g ∈ rad Y, ellLoss w K 8 (a*g+b)) ≤ δ := by
    apply hw.small le_rfl (show a ≠ 0 by omega) (ha.le.trans hw')
    intro g hg
    change _ ≤ (rad Y).card ^ 16
    have hg' := bad_rad_abs (Z := Y) hg
    rw [bad_rad_size]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul, ha, one_mul]
    exact le_trans (by nlinarith : g.natAbs + b.natAbs ≤ (2*Y+1)^2)
      (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 16))
  refine ⟨?_, ?_, ?_⟩
  · simpa using hbound 1 0 (by simp) (by simp)
  · simpa only [one_mul, add_comm] using hbound 1 h (by simp) hh
  · simpa only [neg_one_mul, sub_eq_add_neg, add_comm] using hbound (-1) h (by simp) hh

private theorem bad_J_loss {w : ℕ} {K δ : ℝ} (hK : 0 ≤ K) (hw : AffineBudget w K 8 δ)
    {D Y d : ℕ} (hD : 0 < D) (hY : 2*D*D ≤ Y) (hd : d ∈ band D) (hwD : 2*D ≤ w) :
    (𝔼 h₀ ∈ rad (Y / D), 𝔼 g ∈ rad Y,
      let h := (d : ℤ) * h₀
      ellLoss w K 1 (h*g*(h+g)*(h-g))) ≤ 4 * δ := by
  obtain ⟨hd₁, hd₂⟩ := mem_Ico.mp hd
  have hd0 : (d : ℤ) ≠ 0 := by omega
  have hout : (𝔼 h₀ ∈ rad (Y / D), ellLoss w K 8 ((d : ℤ) * h₀)) ≤ δ := by
    have hdw : (d : ℤ).natAbs ≤ w := by omega
    have hdY : d ≤ Y / D := hd₂.le.trans ((Nat.le_div_iff_mul_le hD).mpr hY)
    simpa only [add_zero, rad] using (hw.small le_rfl hd0 hdw 0 (-(↑(Y/D) : ℤ)) ↑(Y/D) (by
      intro x hx
      change _ ≤ (rad (Y/D)).card ^ 16
      rw [add_zero, Int.natAbs_mul, Int.natAbs_natCast, bad_rad_size]
      have hx' := bad_rad_abs (Z := Y / D) hx
      exact (Nat.mul_le_mul hdY hx').trans (by
        rw [← pow_two]
        exact (Nat.pow_le_pow_left (by omega : Y/D ≤ 2*(Y/D)+1) 2).trans
          (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 16)))))
  calc
    _ ≤ 𝔼 h₀ ∈ rad (Y / D), (ellLoss w K 8 ((d : ℤ) * h₀) + 3 * δ) := by
      apply expect_le_expect
      intro h₀ hh
      let h := (d : ℤ) * h₀
      have hab : h.natAbs ≤ 2*Y := by
        rw [show h = _ from rfl, Int.natAbs_mul, Int.natAbs_natCast]
        apply (Nat.mul_le_mul hd₂.le (bad_rad_abs hh)).trans
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_div_le Y D)
      obtain ⟨hg,hp,hm⟩ := bad_J_inner hw (by omega) Y h hab
      apply le_trans (expect_le_expect (fun g _ => ellLoss_four w hK 1 h g (h+g) (h-g)))
      rw [expect_add_distrib, expect_add_distrib, expect_add_distrib, expect_const (bad_rad_ne Y)]
      change ellLoss w K 8 h + _ + _ + _ ≤ ellLoss w K 8 h + 3 * δ
      norm_num only [one_mul]
      linarith
    _ ≤ _ := by
      rw [expect_add_distrib, expect_const (bad_rad_ne _)]
      linarith

theorem bad_J {D : ℕ} (hD : 0 < D) {K : ℝ} (hK : 0 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w₀ : ℕ in atTop, ∀ᶠ Y : ℕ in atTop,
    ∀ d ∈ band D, ∀ Pr : Finset ℕ, (∀ p ∈ Pr, p.Prime ∧ w₀ < p) →
    (𝔼 h₀ ∈ rad (Y / D), 𝔼 g ∈ rad Y,
      let h := (d : ℤ) * h₀
      let J := h*g*(h+g)*(h-g)
      if J = 0 then 0 else
        (∏ p ∈ Pr, (1 + K / (p:ℝ) ^ (if (p:ℤ) ∣ J then 1 else 2 : ℕ))) - 1) ≤ ε := by
  let δ := ε / (8 * (1 + ε / 2))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [collision_ell hK (half_pos hε), affine_budget hK 8 hδ,
    eventually_ge_atTop (2*D)] with w hc hw hwD
  filter_upwards [eventually_ge_atTop (2*D*D)] with Y hY d hd Pr hPr
  have hbound := bad_J_loss hK hw hD hY hd hwD
  calc
    _ ≤ 𝔼 h₀ ∈ rad (Y / D), 𝔼 g ∈ rad Y,
        let h := (d : ℤ) * h₀
        (1 + ε / 2) * ellLoss w K 1 (h*g*(h+g)*(h-g)) + ε / 2 := by
      apply expect_le_expect
      intro h₀ _
      apply expect_le_expect
      intro g _
      dsimp only
      split
      · exact add_nonneg (mul_nonneg (by positivity) (ellLoss_nonneg w hK _ _)) (by positivity)
      · simpa only [ellLoss, pow_one] using hc Pr hPr _ ‹_›
    _ ≤ ε := by
      simp only [expect_add_distrib, ← mul_expect, expect_const (bad_rad_ne _)]
      apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left hbound
        (by positivity : 0 ≤ 1 + ε / 2)) (ε / 2))
      unfold δ
      field_simp
      linarith

end
end GBDiag
