import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentIterate
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentEdge

/- Removing the remaining weights requires the variance with the octuple
majorant inside the average. Both end strips are dealt with separately. -/
namespace GBDiag.Moment
open Finset
open scoped BigOperators
noncomputable section

private abbrev Family := ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℝ

private def full (Y D A d N₁ N₂ H : ℕ) (F : Family) : ℝ :=
  active Y D A d N₁ N₂ fun h g i j k => 𝔼 x ∈ seg H, F h g i j k x

variable {Y D A d N₁ N₂ H T W a : ℕ} {f μ ρ : ℤ → ℝ} {C ε η : ℝ}

private theorem full_add (F G : Family) :
    (full Y D A d N₁ N₂ H fun h g i j k x => F h g i j k x + G h g i j k x) =
      full Y D A d N₁ N₂ H F + full Y D A d N₁ N₂ H G := by
  have hi (P : Prop) [Decidable P] (s t : ℝ) :
      (if P then s + t else 0) = (if P then s else 0) + (if P then t else 0) := by
    split <;> simp
  simp only [full, active, momAv, expect_add_distrib, hi]

private theorem full_mul (C : ℝ) (F : Family) :
    (full Y D A d N₁ N₂ H fun h g i j k x => C * F h g i j k x) =
      C * full Y D A d N₁ N₂ H F := by
  have hi (P : Prop) [Decidable P] (s : ℝ) :
      (if P then C * s else 0) = C * (if P then s else 0) := by
    split <;> simp
  simp only [full, active, momAv, ← mul_expect, hi]

private theorem full_mono {F G : Family} (hA : A / d * N₁ ≤ N₂)
    (hle : ∀ h g i j k x, |i| ≤ (N₂ : ℤ) → |j| ≤ (N₂ : ℤ) → |k| ≤ (N₂ : ℤ) →
      F h g i j k x ≤ G h g i j k x) :
    full Y D A d N₁ N₂ H F ≤ full Y D A d N₁ N₂ H G := by
  simp only [full, active, momAv]
  refine expect_le_expect fun u _ => expect_le_expect fun g _ =>
    expect_le_expect fun i hi => expect_le_expect fun i' hi' =>
    expect_le_expect fun j hj => expect_le_expect fun j' hj' =>
    expect_le_expect fun k hk => expect_le_expect fun k' hk' => ?_
  split
  · refine expect_le_expect fun x _ => hle _ _ _ _ _ _ ?_ ?_ ?_
    · rw [mul_sub, abs_le]
      have := shifts₁ hA hi
      have := shifts₁ hA hi'
      omega
    · have := mem_Icc.mp hj
      have := mem_Icc.mp hj'
      rw [abs_le]
      omega
    · have := mem_Icc.mp hk
      have := mem_Icc.mp hk'
      rw [abs_le]
      omega
  · exact le_rfl

private theorem full_cs (F G : Family) (hF : ∀ h g i j k x, 0 ≤ F h g i j k x) :
    (full Y D A d N₁ N₂ H fun h g i j k x => F h g i j k x * |G h g i j k x|) ^ 2 ≤
      full Y D A d N₁ N₂ H F *
        (full Y D A d N₁ N₂ H fun h g i j k x => F h g i j k x * G h g i j k x ^ 2) := by
  suffices hs : Trial 1
      (full Y D A d N₁ N₂ H fun h g i j k x => F h g i j k x * |G h g i j k x|)
      (full Y D A d N₁ N₂ H F)
      (full Y D A d N₁ N₂ H fun h g i j k x => F h g i j k x * G h g i j k x ^ 2) by
    simpa only [one_mul] using hs.sq
  simp only [full, active, momAv]
  refine Trial.avg zero_le_one fun _ _ => Trial.avg zero_le_one fun _ _ =>
    Trial.avg zero_le_one fun _ _ => Trial.avg zero_le_one fun _ _ =>
    Trial.avg zero_le_one fun _ _ => Trial.avg zero_le_one fun _ _ =>
    Trial.avg zero_le_one fun _ _ => Trial.avg zero_le_one fun _ _ => ?_
  split
  · refine Trial.avg zero_le_one fun _ _ => ⟨hF _ _ _ _ _ _, mul_nonneg (hF _ _ _ _ _ _)
      (sq_nonneg _), ?_⟩
    rw [mul_pow, sq_abs, one_mul, sq, mul_assoc]
  · exact Trial.null _

private theorem cut_bound {v u D e b l r : ℝ} (hv : |v| ≤ D * u)
    (he : |e - b| ≤ 3 * η * (l + r)) :
    v * e ≤ 2 ^ 12 * v + D * (u * |b - 2 ^ 12| + 3 * η * (u * l + u * r)) := by
  have hs : |e - 2 ^ 12| ≤ |b - 2 ^ 12| + 3 * η * (l + r) := by
    rw [add_comm]
    exact (abs_sub_le e b _).trans (add_le_add_left he _)
  calc
    v * e = 2 ^ 12 * v + v * (e - 2 ^ 12) := by ring
    _ ≤ 2 ^ 12 * v + |v * (e - 2 ^ 12)| := by gcongr; apply le_abs_self
    _ ≤ 2 ^ 12 * v + D * u * (|b - 2 ^ 12| + 3 * η * (l + r)) := by
      rw [abs_mul]
      exact add_le_add_right (mul_le_mul hv hs (abs_nonneg _) ((abs_nonneg _).trans hv)) _
    _ = _ := by ring

private theorem full_fluctuation (hε : 0 ≤ ε) (hμ : ∀ x, 0 ≤ μ x)
    (hm : MomentBounds Y D A d N₁ N₂ H T W a μ ρ ε) :
    (full Y D A d N₁ N₂ H fun h g i j k x =>
      momU μ W h g i j k x * |(𝔼 t ∈ boxT T, momG μ ρ W a h g i j k x t) - 2 ^ 12|) ≤
        2 ^ 9 * ε := by
  let F := momU μ W
  let G : Family := fun h g i j k x => (𝔼 t ∈ boxT T, momG μ ρ W a h g i j k x t) - 2 ^ 12
  have hs : (full Y D A d N₁ N₂ H fun h g i j k x => F h g i j k x * |G h g i j k x|) ^ 2 ≤
      (2 ^ 9 * ε) ^ 2 := by
    have h0 : 0 ≤ (full Y D A d N₁ N₂ H fun h g i j k x => F h g i j k x * G h g i j k x ^ 2) := by
      simp only [full, active, momAv]
      refine expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
        expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
        expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
        expect_nonneg fun _ _ => expect_nonneg fun _ _ => ?_
      split
      · exact expect_nonneg fun _ _ => mul_nonneg (momU_nn hμ _ _ _ _ _ _ _) (sq_nonneg _)
      · exact le_rfl
    refine (full_cs F G (momU_nn hμ W)).trans ?_
    rw [mul_pow]
    exact mul_le_mul (hm.mass.trans (by norm_num)) hm.variance h0 (by positivity)
  exact le_of_sq_le_sq hs (by positivity)

theorem clean (hT : 0 < T) (hA : A / d * N₁ ≤ N₂) (hη : (N₂ : ℝ) ≤ η * T)
    (hε : 0 ≤ ε) (hμ : ∀ x, 0 ≤ μ x) (hρ : ∀ t, 0 ≤ ρ t)
    (hb : ∀ x, |f x| ≤ C * μ x) (hm : MomentBounds Y D A d N₁ N₂ H T W a μ ρ ε) :
    active Y D A d N₁ N₂ (last H T W a f μ (cutT T ρ)) ≤
      2 ^ 12 * (active Y D A d N₁ N₂ fun h g i j k => cube H f (-h * W * i) (-g * W * j)
        (-(h + g) * W * k)) + C ^ 8 * (2 ^ 9 * ε + 6 * 2 ^ 21 * η) := by
  let E : Finset ℤ → Family := fun S h g i j k x => 𝔼 t ∈ S, momG μ ρ W a h g i j k x t
  let U := momU μ W
  let V := momU f W
  let B : Finset ℤ → Family := fun S h g i j k x => U h g i j k x * E S h g i j k x
  let A₀ : Family := fun h g i j k x => U h g i j k x * |E (boxT T) h g i j k x - 2 ^ 12|
  let c : Family := fun h g i j k x =>
    V h g i j k x * (𝔼 t ∈ boxT T, momG μ (cutT T ρ) W a h g i j k x t)
  let L := stripL T N₂
  let R := stripR T N₂
  have hη₀ : 0 ≤ η :=
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg N₂).trans hη) (by exact_mod_cast hT)
  have hL : full Y D A d N₁ N₂ H (B L) ≤ 2 ^ 21 := hm.edge _ (Or.inl rfl)
  have hR : full Y D A d N₁ N₂ H (B R) ≤ 2 ^ 21 := hm.edge _ (Or.inr rfl)
  have he : full Y D A d N₁ N₂ H A₀ ≤ 2 ^ 9 * ε := full_fluctuation hε hμ hm
  change full Y D A d N₁ N₂ H c ≤ 2 ^ 12 * full Y D A d N₁ N₂ H V + _
  calc
    _ ≤ full Y D A d N₁ N₂ H (fun h g i j k x =>
        2 ^ 12 * V h g i j k x + C ^ 8 * (A₀ h g i j k x +
          3 * η * (B L h g i j k x + B R h g i j k x))) := by
      refine full_mono hA fun h g i j k x hi hj hk => ?_
      exact cut_bound (momU_dom hb W h g i j k x)
        (momG_boundary (W₀ := W) (a := a) hT hη hμ hρ h g i j k x hi hj hk)
    _ ≤ _ := by
      rw [full_add, full_mul, full_mul, full_add, full_mul, full_add]
      refine add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add he ?_) (by positivity)) _
      exact (mul_le_mul_of_nonneg_left (add_le_add hL hR)
        (by positivity : 0 ≤ 3 * η)).trans_eq (by ring)

end
end GBDiag.Moment
