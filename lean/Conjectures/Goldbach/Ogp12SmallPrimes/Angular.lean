import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIMajorDisks

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Filter Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardIdealAnalytic MaynardHeckeBoundary MaynardFiniteRay
open scoped Classical nonZeroDivisors
noncomputable section

def AngularEstimate (D : ℕ) [NeZero D] (X : ℝ) (k j : ℕ) : Prop :=
  ∀ N : ℕ, (N : ℝ) ≤ X → ∀ d : Ideal (𝓞 (ImagQuad D)), d ≠ 0 → (d.absNorm : ℝ) ≤ Real.log X ^ k →
  ∀ χ : MulChar (𝓞 (ImagQuad D) ⧸ d) ℂ, ∀ m : ℤ, |(m : ℝ)| ≤ Real.log X ^ k →
  ∀ ξ : Ideal (𝓞 (ImagQuad D)) →*₀ ℂ, AngularRealizes χ (imagQuadMode D m) ξ →
    ‖∑ I ∈ idealBall (ImagQuad D) N, (ArithmeticFunction.moebius I.absNorm : ℂ) * ξ I‖ ≤
      X / Real.log X ^ j

def AngularSaving : Prop := ∀ k j : ℕ, ∃ B : ℕ, ∀ᶠ X : ℝ in atTop,
  ∀ (D : ℕ) [NeZero D], B ≤ D → (D : ℝ) ≤ Real.log X ^ k → AngularEstimate D X k j

lemma integral_ball_count (D : ℕ) [NeZero D] (M : ℕ) (hm : 1 ≤ M)
    (S : Finset (𝓞 (ImagQuad D))) (hS : ∀ w ∈ S, nrm w ≤ M) :
    (S.card : ℝ) ≤ 36 * (D : ℝ) ^ 2 * M := by
  let R : ℤ := (Nat.sqrt ((2 * D) ^ 2 * M) : ℤ)
  let box : Finset (ℤ × ℤ) := Icc (-R) R ×ˢ Icc (-R) R
  let g : 𝓞 (ImagQuad D) → ℤ × ℤ := fun w =>
    let h := imagQuad_twoD_mul_int D w
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  have hg_eq (w : 𝓞 (ImagQuad D)) :
      ((2 * D : ℕ) : 𝓞 (ImagQuad D)) * w =
        ((g w).1 : 𝓞 (ImagQuad D)) + ((g w).2 : 𝓞 (ImagQuad D)) * omega D :=
    Classical.choose_spec (Classical.choose_spec (imagQuad_twoD_mul_int D w))
  have hg_inj : Function.Injective g := by
    intro w₁ w₂ heq
    have h1 := hg_eq w₁
    have h2 := hg_eq w₂
    rw [heq] at h1
    have h2D0 : ((2 * D : ℕ) : 𝓞 (ImagQuad D)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := Nat.pos_of_ne_zero (NeZero.ne D); omega)
    exact mul_left_cancel₀ h2D0 (h1.trans h2.symm)
  have hmap : ∀ w ∈ S, g w ∈ box := by
    intro w hw
    have hnrm : nrm (((2 * D : ℕ) : 𝓞 (ImagQuad D)) * w) ≤ (2 * D) ^ 2 * M := by
      rw [nrm_mul, nrm_natCast, deg_eq, imagQuad_finrank D]
      exact Nat.mul_le_mul_left _ (hS w hw)
    rw [hg_eq w, imagQuad_nrm_linear D] at hnrm
    have hnonneg : (0 : ℤ) ≤ (g w).1 ^ 2 + (D : ℤ) * (g w).2 ^ 2 := by positivity
    have hint : (g w).1 ^ 2 + (D : ℤ) * (g w).2 ^ 2 ≤ ((2 * D) ^ 2 * M : ℕ) := by
      have := Int.natAbs_of_nonneg hnonneg
      omega
    have hr : ((2 * D) ^ 2 * M : ℕ) < (Nat.sqrt ((2 * D) ^ 2 * M) + 1) ^ 2 :=
      Nat.lt_succ_sqrt' _
    have hR2 : (((2 * D) ^ 2 * M : ℕ) : ℤ) < (R + 1) ^ 2 := by unfold R; exact_mod_cast hr
    have h1sq : (g w).1 ^ 2 < (R + 1) ^ 2 := by
      linarith [show 0 ≤ (D : ℤ) * (g w).2 ^ 2 by positivity]
    have h2sq : (g w).2 ^ 2 < (R + 1) ^ 2 := by
      have hD : (1 : ℤ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
      nlinarith [sq_nonneg (g w).1, sq_nonneg (g w).2]
    have hRnn : (0 : ℤ) ≤ R := by dsimp [R]; positivity
    have habs1 : |(g w).1| < R + 1 := by nlinarith [sq_abs (g w).1, abs_nonneg (g w).1]
    have habs2 : |(g w).2| < R + 1 := by nlinarith [sq_abs (g w).2, abs_nonneg (g w).2]
    exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp (by omega)), mem_Icc.mpr (abs_le.mp (by omega))⟩
  have hc := card_le_card_of_injOn g hmap hg_inj.injOn
  have hr : 1 ≤ R := by
    have hd : 1 ≤ D := Nat.pos_of_ne_zero (NeZero.ne D)
    have h := Nat.sqrt_pos.mpr (by positivity : 0 < (2 * D) ^ 2 * M)
    unfold R; omega
  have hbox : ((Icc (-R) R).card : ℝ) ≤ 3 * (R : ℝ) := by
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [show 1 ≤ (R : ℝ) by exact_mod_cast hr]
  have hs : (R : ℝ) ^ 2 ≤ (2 * (D : ℝ)) ^ 2 * M := by
    unfold R; exact_mod_cast Nat.sqrt_le' ((2 * D) ^ 2 * M)
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [show box = Icc (-R) R ×ˢ Icc (-R) R from rfl, card_product, ← sq, Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hbox 2).trans ?_
  nlinarith only [hs]

lemma unit_count (D : ℕ) [NeZero D] [Fintype (𝓞 (ImagQuad D))ˣ] :
    (Fintype.card (𝓞 (ImagQuad D))ˣ : ℝ) ≤ 36 * (D : ℝ) ^ 2 := by
  let U := (univ : Finset (𝓞 (ImagQuad D))ˣ).image Units.val
  have hu : U.card = Fintype.card (𝓞 (ImagQuad D))ˣ := (card_image_of_injective _
    Units.val_injective).trans card_univ
  rw [← hu, ← mul_one (36 * (D : ℝ) ^ 2), ← Nat.cast_one (R := ℝ)]
  refine integral_ball_count D 1 le_rfl U ?_
  intro w hw
  obtain ⟨v, _, rfl⟩ := mem_image.mp hw
  rw [← absNorm_spanI, spanI, Ideal.span_singleton_eq_top.mpr v.isUnit, Ideal.absNorm_top]

lemma ellipse_count (D : ℕ) [NeZero D] (J : Ideal (𝓞 (ImagQuad D))) (hJ : J ≠ 0) (Y : ℕ) :
    ((idealElemBall D J Y).card : ℝ) ≤ 36 * (D : ℝ) ^ 2 * (J.absNorm : ℝ) * Y := by
  rcases Nat.eq_zero_or_pos Y with rfl | hy
  · have he : idealElemBall D J 0 = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => ?_
      obtain ⟨hw0, _, hn⟩ := (mem_idealElemBall D).mp hw
      rw [mul_zero] at hn
      exact hw0 (nrm_eq_zero.mp (Nat.eq_zero_of_le_zero hn))
    simp [he]
  rw [mul_assoc, ← Nat.cast_mul]
  exact integral_ball_count D _ (Nat.mul_pos (CMGold.absNorm_pos hJ) hy) _
    fun _ hw => ((mem_idealElemBall D).mp hw).2.2

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
