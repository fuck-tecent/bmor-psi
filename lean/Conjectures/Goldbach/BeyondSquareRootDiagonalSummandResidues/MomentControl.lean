import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentLocal
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BadJ

/- Averaging over the two outer displacement variables absorbs the bad
   prime factors of h g (h+g) (h-g), independently of the row family. -/
namespace GBDiag
open Finset GreenTao Filter
open scoped BigOperators

namespace MF
noncomputable section

private theorem rad_ne (n : ℕ) : (rad n).Nonempty :=
  ⟨0, mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg _), Int.natCast_nonneg _⟩⟩

def screened (Pr : Finset ℕ) (h g : ℤ) : ℝ :=
  if h*g*(h+g)*(h-g) = 0 then 0 else defect Pr h g

def bounded (Y D d w₀ Z : ℕ) (η : ℝ) : Prop :=
  (𝔼 h₀ ∈ rad (Y / D), 𝔼 g ∈ rad Y,
    screened (support w₀ Z) ((d:ℤ)*h₀) g) ≤ η

private theorem aggregate {Y D d w₀ Z M : ℕ} {η : ℝ} (hb : bounded Y D d w₀ Z η)
    (hs : (Z:ℝ)^240 / M ≤ η) (A N₁ N₂ H : ℕ)
    (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (F : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℝ)
    (hlocal : ∀ h g, zAv N₁ N₂ H (A/d) (F h g) ≤ B + C * cost w₀ Z M h g) :
    (momAv Y D A d N₁ N₂ fun h g i j k =>
      if nondeg h g then 𝔼 x ∈ seg H, F h g i j k x else 0) ≤
      B + C * (2^48 * (η + 2^9 * η)) := by
  unfold momAv
  calc
    _ ≤ 𝔼 h₀ ∈ rad (Y / D), 𝔼 g ∈ rad Y, (B +
          C * (2^48 * (screened (support w₀ Z) ((d:ℤ)*h₀) g + 2^9 * (Z:ℝ)^240 / M))) := by
      refine expect_le_expect fun h₀ _ => expect_le_expect fun g _ => ?_
      by_cases he : nondeg ((d:ℤ)*h₀) g
      · simp only [ite_eq_left he, screened, ite_eq_right he]
        exact hlocal _ _
      · have he' := not_ne_iff.mp he
        simp only [ite_eq_right he, expect_const_zero, screened, ite_eq_left he']
        positivity
    _ ≤ _ := by
      simp only [expect_add_distrib, ← mul_expect, expect_const (rad_ne _)]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC)
      refine mul_le_mul_of_nonneg_left (add_le_add hb ?_) (by positivity)
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hs (by positivity)

theorem local_to_global {Y D A d w₀ w Z M T N₁ N₂ H : ℕ} {η ε : ℝ}
    (ctx : Context w₀ w (A/d) Z M N₁ N₂ H)
    (hb : bounded Y D d w₀ Z η) (hs : (Z:ℝ)^240 / M ≤ η) (hT : M ≤ T)
    (he : 2^48 * (η + 2^9 * η) ≤ 1)
    (hv : 2^26 * (2^48 * (η + 2^9 * η)) ≤ ε^2) (a b : ℕ) :
    MomentBounds Y D A d N₁ N₂ H T (gtW w₀) a
      (majorX (gtW w) Z b) (majorT (gtW w₀) Z a) ε := by
  let μ := majorX (gtW w) Z b
  let ρ := majorT (gtW w₀) Z a
  let V := gtW w₀
  have small (B : ℝ) (hB : 0 ≤ B) (F : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℝ)
      (hf : ∀ h g, zAv N₁ N₂ H (A / d) (F h g) ≤ B + cost w₀ Z M h g) :
      (momAv Y D A d N₁ N₂ fun h g i j k =>
        if nondeg h g then 𝔼 x ∈ seg H, F h g i j k x else 0) ≤ B + 1 := by
    have ha := aggregate hb hs A N₁ N₂ H B 1 hB zero_le_one (F := F)
    simp only [one_mul] at ha
    exact (ha hf).trans (add_le_add le_rfl he)
  constructor
  · exact (small 2 (by norm_num) (fun _ _ _ _ _ => μ) (first_le ctx b)).trans (by norm_num)
  · exact (small (2^2) (by norm_num) (fun h g i _ _ => momA₂ μ V h g i)
      (second_le ctx b)).trans (by norm_num)
  · exact (small (2^4) (by norm_num) (fun h g i j _ => momA₃ μ V h g i j)
      (third_le ctx b)).trans (by norm_num)
  · exact (small (2^8) (by norm_num) (momU μ V) fun h g =>
      sub_le_iff_le_add'.mp (abs_le.mp (u_est ctx b h g)).2).trans (by norm_num)
  · intro S hS
    exact (small (2^20) (by norm_num) (fun h g i j k x =>
        momU μ V h g i j k x * (𝔼 t ∈ S, momG μ ρ V a h g i j k x t))
      (fun h g => edge_le ctx a b h g T S hS)).trans (by norm_num)
  · have ha := aggregate hb hs A N₁ N₂ H 0 (2^26) le_rfl (by norm_num)
      (fun h g i j k x => momU μ V h g i j k x *
        ((𝔼 t ∈ boxT T, momG μ ρ V a h g i j k x t) - 2^12)^2)
      (fun h g => by rw [zero_add]; exact var_le ctx a b h g T hT)
    rw [zero_add] at ha
    exact ha.trans hv

end
end MF

set_option maxRecDepth 4096 in
theorem moment_bounds {D : ℕ} (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ w₀ : ℕ in atTop, ∀ᶠ Y : ℕ in atTop,
      ∀ d ∈ band D, ∀ w A a b Z H T N₁ N₂ M : ℕ, w₀ ≤ w →
      (∀ p : ℕ, p.Prime → w₀ < p → ¬ p ∣ A) → d ∣ A →
      1 ≤ Z → 1 ≤ M → M ≤ H → M ≤ N₁ → M ≤ N₂ → M ≤ T →
      (Z:ℝ)^240 / M ≤ η →
      MomentBounds Y D A d N₁ N₂ H T (gtW w₀) a
        (majorX (gtW w) Z b) (majorT (gtW w₀) Z a) ε := by
  let η := min 1 (ε^2) / 2^100
  have hη : 0 < η := by unfold η; positivity
  have he : 2^48 * (η + 2^9*η) ≤ 1 := by
    unfold η
    linarith only [min_le_left (1:ℝ) (ε^2)]
  have hv : 2^26 * (2^48 * (η + 2^9*η)) ≤ ε^2 := by
    unfold η
    linarith only [min_le_right (1:ℝ) (ε^2), sq_nonneg ε]
  refine ⟨η, hη, ?_⟩
  filter_upwards [bad_J hD (K := 36^48) (by positivity) hη] with w₀ hw₀
  filter_upwards [hw₀] with Y hy d hd w A a b Z H T N₁ N₂ M hw hA hdiv hZ hM hH h₁ h₂ hT hs
  have hb : MF.bounded Y D d w₀ Z η :=
    hy d hd (MF.support w₀ Z) fun _ hp => MF.support_mem hp
  have hc : ∀ p : ℕ, p.Prime → w₀ < p → ¬ p ∣ A/d := fun p hp hgt hp' =>
    hA p hp hgt (hp'.trans (Nat.div_dvd_of_dvd hdiv))
  exact MF.local_to_global ⟨hw, hc, hZ, hM, h₁, h₂, hH⟩ hb hs hT he hv a b

end GBDiag
