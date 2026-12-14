import Conjectures.Goldbach.Ogp12SmallPrimes.Angular

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Filter Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardMixedGrid MaynardFiniteRay MaynardIdealGrid
open scoped Classical nonZeroDivisors
noncomputable section

variable {D : ℕ} [NeZero D]

lemma quad_norm_place (x : Arch (ImagQuad D)) (v : InfinitePlace (ImagQuad D)) : ‖x v‖ = ‖x‖ := by
  apply le_antisymm (norm_le_pi_norm x v)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun w => ?_
  rw [imagQuadPlace_unique D w, imagQuadPlace_unique D v]

lemma quad_norm_sq (w : 𝓞 (ImagQuad D)) : ‖emb w‖ ^ 2 = (nrm w : ℝ) := by
  rw [← quad_norm_place (emb w) (imagQuadPlace D), imagQuad_norm_emb_sq]

lemma quad_shape {w z : 𝓞 (ImagQuad D)} (hw : w ≠ 0) (hz : z ≠ 0) :
    shape (emb w) = shape (emb z) := by
  let C := Classical.choose (balance_arch (ImagQuad D))
  let B := 2 * (Fintype.card (InfinitePlace (ImagQuad D)) : ℝ) * C ^ 2
  have hb (x : Arch (ImagQuad D)) (hx : ∀ v, x v ≠ 0) : shapeBump B x = 1 := by
    apply shapeBump_eq_one
    · exact fun he => hx (imagQuadPlace D) (by rw [he]; rfl)
    intro i j
    rw [quad_norm_place, quad_norm_place]
    exact le_mul_of_one_le_left (norm_nonneg _) (Classical.choose_spec (balance_arch (ImagQuad D))).1
  have hu (x : 𝓞 (ImagQuad D)) (hx : x ≠ 0) (u : (𝓞 (ImagQuad D))ˣ) :
      shapeBump B (emb (u : 𝓞 (ImagQuad D)) * emb x) = 1 :=
    hb _ fun v => mul_ne_zero (emb_ne_zero u.ne_zero v) (emb_ne_zero hx v)
  change shapeBump B (emb w) / (∑' u : (𝓞 (ImagQuad D))ˣ, shapeBump B (emb u.val * emb w)) =
    shapeBump B (emb z) / (∑' u : (𝓞 (ImagQuad D))ˣ, shapeBump B (emb u.val * emb z))
  simp only [hu w hw, hu z hz, hb _ (emb_ne_zero hw), hb _ (emb_ne_zero hz)]

private theorem weight_mul_diff {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a * b - c * d‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a * d) _).trans ?_
  rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, add_comm]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hd)
    (mul_le_of_le_one_left (norm_nonneg _) ha)

private theorem smWeight_regular_diff {K : Type} [Field K] [NumberField K]
    {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L) {N : ℕ} (hN : 1 ≤ N)
    {x y : 𝓞 K} {r : ℝ} (hr : 0 < r) (hx : ∀ v, r ≤ ‖emb x v‖) (hy : ∀ v, r ≤ ‖emb y v‖) :
    ‖smWeight ψ N x - smWeight ψ N y‖ ≤
      |shape (emb x) - shape (emb y)| + ((deg K : ℝ) + L) * ‖emb (x-y)‖ / r := by
  have hn {z : 𝓞 K} (hz : ∀ v, r ≤ ‖emb z v‖) : z ≠ 0 := by
    rintro rfl
    have h := hr.trans_le (hz (Classical.arbitrary _))
    simp at h
  have ht : |tri N (nrm x) - tri N (nrm y)| ≤ (deg K : ℝ) * ‖emb (x-y)‖ / r :=
    (abs_tri_sub_le_log hN (mt nrm_eq_zero.mp (hn hx)) (mt nrm_eq_zero.mp (hn hy))).trans
      (log_nrm_sub_of_norm_emb hr hx hy)
  have hm := hψ.lip (emb x) (emb y) r hr hx hy
  rw [← emb_sub] at hm
  have htx : ‖(tri N (nrm x) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg (tri_nonneg _ _)]
    exact tri_le_one _ _
  have hs (z : 𝓞 K) : ‖(shape (emb z) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg (shape_nonneg _)]
    exact MaynardMixedShape.shape_le_one _
  have hxw : ‖(tri N (nrm x) : ℂ) * (shape (emb x) : ℂ)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) htx).trans (hs x)
  unfold smWeight
  refine (weight_mul_diff hxw (hψ.norm _ (emb_ne_zero (hn hy))).le).trans ?_
  refine (add_le_add (weight_mul_diff htx (hs y)) hm).trans ?_
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  rw [add_mul, add_div]
  linarith only [ht]

lemma norm_scaled_emb (a : ℕ) (y : 𝓞 (ImagQuad D)) :
    ‖emb ((a : 𝓞 (ImagQuad D)) * y)‖ = (a : ℝ) * ‖emb y‖ := by
  have he : emb ((a : 𝓞 (ImagQuad D)) * y) = (a : ℝ) • emb y := by
    funext v; simp [emb, Complex.real_smul]
  rw [he, norm_smul]; simp

lemma grid_outer {ψ : Arch (ImagQuad D) → ℂ} {L : ℝ} (hψ : GoodMode ψ L) {a M : ℕ}
    (ha : 1 ≤ a) (hM : 1 ≤ M) {S H : ℝ} (hS : 1 ≤ S) (hH : 1 ≤ H)
    {t y : 𝓞 (ImagQuad D)} (ht : ‖emb t‖ ≤ a * H) (hy : S ≤ ‖emb y‖) :
    ‖smWeight ψ M (a * y + t) - smWeight ψ M (a * y)‖ ≤ 6 * L * H / S := by
  have hL := hψ.one_le
  have hL0 := zero_lt_one.trans_le hL
  have hS0 := zero_lt_one.trans_le hS
  have hH0 := zero_lt_one.trans_le hH
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  by_cases hbig : 2 * H ≤ S
  · let r : ℝ := a * S / 2
    have hpos : 0 < r := by unfold r; positivity
    have hx : 2 * r ≤ ‖emb ((a : 𝓞 (ImagQuad D)) * y)‖ := by
      rw [norm_scaled_emb]; unfold r; nlinarith
    have ht' : ‖emb t‖ ≤ r := by unfold r; nlinarith
    have hx' : r ≤ ‖emb ((a : 𝓞 (ImagQuad D)) * y + t)‖ := by
      rw [emb_add]
      linarith [norm_sub_le (emb ((a : 𝓞 (ImagQuad D)) * y) + emb t) (emb t),
        show ‖emb ((a : 𝓞 (ImagQuad D)) * y) + emb t - emb t‖ = ‖emb ((a : 𝓞 (ImagQuad D)) * y)‖ by simp]
    have hz {w : 𝓞 (ImagQuad D)} (hw : r ≤ ‖emb w‖) : w ≠ 0 := by
      rintro rfl; simp at hw; linarith
    have hx0 : r ≤ ‖emb ((a : 𝓞 (ImagQuad D)) * y)‖ := by linarith
    have he := smWeight_regular_diff hψ hM hpos
      (fun v => (hx'.trans_eq (quad_norm_place _ v).symm))
      (fun v => (hx0.trans_eq (quad_norm_place _ v).symm))
    rw [quad_shape (hz hx') (hz hx0), sub_self, abs_zero, zero_add, add_sub_cancel_left,
      deg_eq, imagQuad_finrank, Nat.cast_ofNat] at he
    refine he.trans ?_
    calc
      _ ≤ (3 * L) * (a * H) / r := by gcongr; linarith
      _ = _ := by unfold r; field_simp; ring
  · refine (norm_sub_le _ _).trans ((add_le_add (MaynardMixedGrid.norm_smWeight_le_one hψ _ _)
      (MaynardMixedGrid.norm_smWeight_le_one hψ _ _)).trans ?_)
    rw [le_div_iff₀ hS0]
    nlinarith

lemma grid_support {ψ : Arch (ImagQuad D) → ℂ} {a N : ℕ}
    (ha : 1 ≤ a) {S H : ℝ} (hS : 1 ≤ S) (hH : 1 ≤ H) (hN : (N : ℝ) = (S ^ 2) ^ 2)
    {t y : 𝓞 (ImagQuad D)} (ht : ‖emb t‖ ≤ a * H)
    (hy : smWeight ψ (a ^ 2 * N) (a * y + t) ≠ 0) : ‖emb y‖ ≤ 2 * H * S ^ 2 := by
  have hn : nrm ((a : 𝓞 (ImagQuad D)) * y + t) ≤ a ^ 2 * N := by
    by_contra! hn
    have hp : 1 ≤ N := Nat.one_le_cast.mp ((one_le_pow₀ (one_le_pow₀ hS)).trans_eq hN.symm)
    exact hy (by rw [smWeight, tri_of_lt (Nat.mul_pos (Nat.pow_pos ha) hp) hn]; simp)
  have hs : ‖emb ((a : 𝓞 (ImagQuad D)) * y + t)‖ ≤ (a : ℝ) * S ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [quad_norm_sq, mul_pow, ← hN]
    exact_mod_cast hn
  have ha0 : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  apply le_of_mul_le_mul_left _ ha0
  rw [← norm_scaled_emb]
  rw [emb_add] at hs
  have htr := norm_sub_le (emb ((a : 𝓞 (ImagQuad D)) * y) + emb t) (emb t)
  rw [add_sub_cancel_right] at htr
  refine htr.trans ((add_le_add hs ht).trans ?_)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ ha0.le
  nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hS) (by linarith : 0 ≤ H),
    mul_le_mul_of_nonneg_right hH (sq_nonneg S)]

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
