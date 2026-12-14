import Conjectures.Goldbach.Ogp12SmallPrimes.GridSum
import Conjectures.Goldbach.Ogp12SmallPrimes.SmallClasses

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Filter Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardClassOrbit MaynardFiniteRay MaynardIdealGrid
open scoped Classical nonZeroDivisors
noncomputable section

variable {D : ℕ} [NeZero D] {d : Ideal (𝓞 (ImagQuad D))} {χ : MulChar (𝓞 (ImagQuad D) ⧸ d) ℂ}
  {ψ : Arch (ImagQuad D) → ℂ} {L : ℝ} {ξ : Ideal (𝓞 (ImagQuad D)) →*₀ ℂ}

def sizeBound (D : ℕ) (q : ℝ) := (4 * D * q * (2 * D) : ℝ) ^ 2

def shiftCost (D : ℕ) (q L : ℝ) :=
  936 * D ^ 2 * L * (2 * D * (sizeBound D q * q)) ^ 3 * sizeBound D q

theorem shifted_sum (hd : d ≠ 0) (χ : MulChar (𝓞 (ImagQuad D) ⧸ d) ℂ)
    (hψ : GoodMode ψ L) (J : (Ideal (𝓞 (ImagQuad D)))⁰) {a N : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ N)
    (hper : J.val.absNorm * d.absNorm ∣ a - 1) :
    ‖(∑' x : 𝓞 (ImagQuad D), latticeWeight χ J.val x * smWeight ψ (a ^ 2 * N) x) -
      (a : ℂ) ^ 2 * ∑' x : 𝓞 (ImagQuad D), latticeWeight χ J.val x * smWeight ψ N x‖ ≤
      (a : ℝ) ^ 2 * (936 * D ^ 2 * L * (2 * D * (J.val.absNorm * (d.absNorm : ℝ))) ^ 3 *
        (N : ℝ) ^ (3 / 4 : ℝ)) := by
  let m := J.val.absNorm * d.absNorm
  let F := latticeWeight χ J.val
  let W := fun M (x : 𝓞 (ImagQuad D)) => F x * smWeight ψ M x
  have hW (M : ℕ) (hm : 1 ≤ M) : Function.HasFiniteSupport (W M) :=
    Function.HasFiniteSupport.mul_right F (angular_weight_finite ψ hm)
  have hbig : 1 ≤ a ^ 2 * N := Nat.mul_pos (Nat.pow_pos ha) hn
  have ha0 : (a : 𝓞 (ImagQuad D)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hper' (y : 𝓞 (ImagQuad D)) : F (a * y) = F y := by
    apply lattice_period
    rw [← sub_one_mul]
    have he : (m : 𝓞 (ImagQuad D)) ∣ ((a - 1 : ℕ) : 𝓞 (ImagQuad D)) := Nat.cast_dvd_cast hper
    rw [Nat.cast_sub ha, Nat.cast_one] at he
    exact dvd_mul_of_dvd_left he _
  have hscale (x : 𝓞 (ImagQuad D)) : W (a ^ 2 * N) (a * x) = W N x := by
    have he : emb ((a : 𝓞 (ImagQuad D)) * x) = (a : ℝ) • emb x := by
      funext v; simp [emb, Complex.real_smul]
    have h₁ := scaled_weight N ha x
    simp only [smWeight, mul_one, nrm_natCast, deg_eq, imagQuad_finrank] at h₁
    unfold W
    rw [hper', smWeight, smWeight, h₁]
    by_cases hx : x = 0
    · simp [hx, shape_zero]
    rw [he, hψ.scale _ (emb_ne_zero hx) _ (Nat.cast_pos.mpr ha)]
  obtain ⟨u, hu, hud, hut⟩ := shift_lifts (D := D) ha hper
  have hH : 1 ≤ 2 * (D : ℝ) * m := by
    have hD : 1 ≤ (D : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
    exact one_le_mul_of_one_le_of_one_le (by linarith) (Nat.one_le_cast.mpr
      (Nat.mul_pos (Ideal.absNorm_pos_of_nonZeroDivisors J) (CMGold.absNorm_pos hd)))
  have hh := norm_finsum_sub_nrm_mul_le ha0 u hu (W (a ^ 2 * N)) (hW _ hbig)
    (fun r => periodic_grid_sum hψ ha hn hH (u r) (hut r) F (latticeWeight_bound χ hd J.val)
      (fun y => lattice_period χ (by rw [add_sub_cancel_left]; exact hud r)))
  simp only [hscale, nrm_natCast, deg_eq, imagQuad_finrank, Nat.cast_pow, m, Nat.cast_mul] at hh
  change ‖(∑' x, W (a ^ 2 * N) x) - (a : ℂ) ^ 2 * ∑' x, W N x‖ ≤ _
  rwa [tsum_eq_finsum (hW _ hbig), tsum_eq_finsum (hW _ hn)]

lemma class_dilate (hd : d ≠ 0) (hψ : GoodMode ψ L) (hξ : AngularRealizes χ ψ ξ)
    (J : (Ideal (𝓞 (ImagQuad D)))⁰) (hc : IsCoprime J.val d)
    (hj : (J.val.absNorm : ℝ) ≤ sizeBound D d.absNorm) {a N : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ N)
    (hper : J.val.absNorm * d.absNorm ∣ a - 1) :
    ‖(∑ I ∈ classBall J (a ^ 2 * N), (tri (a ^ 2 * N) I.absNorm : ℂ) * ξ I) - (a : ℂ) ^ 2 *
      ∑ I ∈ classBall J N, (tri N I.absNorm : ℂ) * ξ I‖ ≤
      (a : ℝ) ^ 2 * (shiftCost D d.absNorm L * (N : ℝ) ^ (3 / 4 : ℝ)) := by
  have hL := zero_lt_one.trans_le hψ.one_le
  have hj0 := Ideal.absNorm_pos_of_nonZeroDivisors J
  have hh := shifted_sum hd χ hψ J ha (Nat.mul_pos hj0 hn) hper
  rw [mul_left_comm (a ^ 2), angular_orbit_smoothed hξ hd hψ J (Nat.mul_pos (Nat.pow_pos ha) hn),
    angular_orbit_smoothed hξ hd hψ J hn, mul_left_comm ((a : ℂ) ^ 2) (ξ J.val), ← mul_sub,
    norm_mul, hξ.norm_of_coprime hd hψ J hc, one_mul, Nat.cast_mul, Real.mul_rpow
      (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_assoc _ ((J.val.absNorm : ℝ) ^ (3 / 4 : ℝ))] at hh
  have hle := (Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hj0 : 1 ≤ (J.val.absNorm : ℝ))
    (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans hj
  unfold shiftCost
  exact hh.trans (by gcongr; unfold sizeBound; positivity)

theorem smooth_dilate (hd : d ≠ 0) (hψ : GoodMode ψ L) (hξ : AngularRealizes χ ψ ξ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ a N : ℕ, 1 ≤ a → 1 ≤ N → m ∣ a - 1 →
      ‖smCount ξ (a ^ 2 * N) - (a : ℂ) ^ 2 * smCount ξ N‖ ≤
        (a : ℝ) ^ 2 * ((4 * D : ℝ) ^ 3 * shiftCost D d.absNorm L * (N : ℝ) ^ (3 / 4 : ℝ)) := by
  choose r hr hc hb using coprime_class d hd
  let m := ∏ C, (r C).val.absNorm * d.absNorm
  refine ⟨m, Finset.prod_pos (fun C _ => Nat.mul_pos (Ideal.absNorm_pos_of_nonZeroDivisors _)
    (CMGold.absNorm_pos hd)), ?_⟩
  intro a N ha hn hm
  have hL := zero_lt_one.trans_le hψ.one_le
  have hcost : 0 ≤ shiftCost D d.absNorm L := by unfold shiftCost sizeBound; positivity
  rw [smoothed_split ξ _ r hr, smoothed_split ξ N r hr, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun C _ => class_dilate hd hψ hξ (r C) (hc C)
    (hb C) ha hn ((dvd_prod_of_mem _ (mem_univ C)).trans hm)).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_left_comm, ← mul_assoc _ (shiftCost _ _ _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (class_bound D) hcost) (by positivity)) (by positivity)

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
