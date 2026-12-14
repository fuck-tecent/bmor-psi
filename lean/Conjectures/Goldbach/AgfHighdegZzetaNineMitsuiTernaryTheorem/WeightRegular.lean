import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.LatticeDefs
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.LogGeometry

open NumberField

noncomputable section
namespace CMGoldNine

/-- The radial tent has Lipschitz constant one in logarithmic coordinates.
This includes intervals that straddle the endpoint of its support. -/
private theorem tri_sub_le_log {N a b : ℕ} (hN : 1 ≤ N) (ha : a ≠ 0) (hb : b ≠ 0) :
    tri N a - tri N b ≤ |Real.log (a : ℝ) - Real.log (b : ℝ)| := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
  have hlog : 1 - (a : ℝ) / b ≤ |Real.log (a : ℝ) - Real.log (b : ℝ)| := by
    have h := Real.log_le_sub_one_of_pos (div_pos ha' hb')
    rw [Real.log_div ha'.ne' hb'.ne'] at h
    exact (show _ ≤ -(Real.log (a : ℝ) - Real.log (b : ℝ)) by linarith only [h]).trans
      (neg_le_abs _)
  by_cases haN : a ≤ N
  · rw [tri_of_le haN]
    by_cases hbN : b ≤ N
    · rw [tri_of_le hbN]
      have hdiv : (b : ℝ) / N ≤ 1 := (div_le_one hN').mpr (by exact_mod_cast hbN)
      calc 1 - (a : ℝ) / N - (1 - (b : ℝ) / N)
          = ((b : ℝ) / N) * (1 - (a : ℝ) / b) := by field_simp; ring
        _ ≤ ((b : ℝ) / N) * |Real.log (a : ℝ) - Real.log (b : ℝ)| :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hdiv
    · have hNb := lt_of_not_ge hbN
      rw [tri_of_lt hN hNb, sub_zero]
      exact (sub_le_sub_left (div_le_div_of_nonneg_left ha'.le hN'
        (by exact_mod_cast hNb.le)) 1).trans hlog
  rw [tri_of_lt hN (lt_of_not_ge haN)]
  exact (sub_nonpos.mpr (tri_nonneg N b)).trans (abs_nonneg _)

theorem abs_tri_sub_le_log {N a b : ℕ} (hN : 1 ≤ N) (ha : a ≠ 0) (hb : b ≠ 0) :
    |tri N a - tri N b| ≤ |Real.log (a : ℝ) - Real.log (b : ℝ)| :=
  abs_sub_le_iff.mpr ⟨tri_sub_le_log hN ha hb, by rw [abs_sub_comm]; exact tri_sub_le_log hN hb ha⟩

variable {K : Type} [Field K] [NumberField K] {ψ : Arch K → ℂ} {L : ℝ}

theorem norm_smWeight_le_shape (hψ : GoodMode ψ L) (N : ℕ) (x : 𝓞 K) :
    ‖smWeight ψ N x‖ ≤ shape (emb x) := by
  by_cases hx : x = 0
  · rw [hx, smWeight, emb_zero, shape_zero, Complex.ofReal_zero, mul_zero, zero_mul, norm_zero]
  rw [smWeight, norm_mul, hψ.norm _ (emb_ne_zero hx), mul_one, norm_mul,
    Complex.norm_of_nonneg (tri_nonneg _ _), Complex.norm_of_nonneg (shape_nonneg _)]
  exact mul_le_of_le_one_left (shape_nonneg _) (tri_le_one _ _)

variable [IsTotallyComplex K]

theorem norm_smWeight_le_one (hψ : GoodMode ψ L) (N : ℕ) (x : 𝓞 K) :
    ‖smWeight ψ N x‖ ≤ 1 :=
  (norm_smWeight_le_shape hψ N x).trans (shape_le_one _)

private theorem weight_mul_diff {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a * b - c * d‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a * d) _).trans ?_
  rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, add_comm]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hd)
    (mul_le_of_le_one_left (norm_nonneg _) ha)

/-- On a region bounded away from the coordinate hyperplanes, the three
factors have separate bounds. -/
private theorem smWeight_regular_diff (hψ : GoodMode ψ L) {N : ℕ} (hN : 1 ≤ N)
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
    exact shape_le_one _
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

/-- A uniform bound on the change of the smooth lattice weight, at
the scale of the first point. No regularity of the second point is required. -/
theorem smWeight_lipschitz (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      ∀ N : ℕ, 1 ≤ N → ∀ x y : 𝓞 K, x ≠ 0 →
        ‖smWeight ψ N x - smWeight ψ N y‖ ≤ C * L * ‖emb (x-y)‖ / ‖emb x‖ := by
  obtain ⟨A, hA, hshape⟩ := shape_lipschitz K
  obtain ⟨B, hB, hsupp⟩ := shape_support K
  let C := A + 4 * B * ((deg K : ℝ) + 1)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hA0 := zero_le_one.trans hA
  have hd : 0 ≤ (deg K : ℝ) := Nat.cast_nonneg _
  have hBD := mul_nonneg hB0.le hd
  have hAC : A ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, hA.trans hAC, fun {ψ L} hψ N hN x y hx => ?_⟩
  have hCL : C ≤ C * L := le_mul_of_one_le_right (hA0.trans hAC) hψ.one_le
  have hX : 0 < ‖emb x‖ := (norm_pos_iff.mpr (emb_ne_zero hx (Classical.arbitrary _))).trans_le
    (norm_le_pi_norm _ _)
  have hshape' := hshape (emb x) (emb y) hX
  rw [← emb_sub] at hshape'
  by_cases hs : shape (emb x) = 0
  · rw [hs, zero_sub, abs_neg, abs_of_nonneg (shape_nonneg _)] at hshape'
    have hz : smWeight ψ N x = 0 := by
      rw [smWeight, hs, Complex.ofReal_zero, mul_zero, zero_mul]
    rw [hz, zero_sub, norm_neg]
    exact (norm_smWeight_le_shape hψ N y).trans (hshape'.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hAC.trans hCL) (norm_nonneg _)) hX.le))
  let r := ‖emb x‖ / (2 * B)
  have hr : 0 < r := by dsimp [r]; positivity
  by_cases hsmall : ‖emb (x-y)‖ ≤ r
  · have hx2 (v : InfinitePlace K) : 2 * r ≤ ‖emb x v‖ := by
      calc 2 * r = ‖emb x‖ / B := by dsimp [r]; field_simp
        _ ≤ ‖emb x v‖ := (div_le_iff₀ hB0).mpr (by rw [mul_comm]; exact hsupp _ hs v)
    have hxl (v : InfinitePlace K) : r ≤ ‖emb x v‖ := by linarith only [hx2 v, hr]
    have hyl (v : InfinitePlace K) : r ≤ ‖emb y v‖ := by
      have hv : ‖emb x v‖ - ‖emb y v‖ ≤ ‖emb (x-y)‖ := by
        rw [emb_sub]
        exact (norm_sub_norm_le _ _).trans (norm_le_pi_norm (emb x - emb y) v)
      linarith only [hv, hx2 v, hsmall]
    have hcoeff : A + ((deg K : ℝ) + L) * (2 * B) ≤ C * L := by
      have h1 := mul_le_mul_of_nonneg_left hψ.one_le hA0
      have h2 := mul_le_mul_of_nonneg_left hψ.one_le hBD
      have h3 := mul_le_mul_of_nonneg_left hψ.one_le hB0.le
      dsimp only [C]
      linarith only [h1, h2, h3, hBD, hB0]
    refine (smWeight_regular_diff hψ hN hr hxl hyl).trans ((add_le_add hshape' le_rfl).trans ?_)
    calc A * ‖emb (x-y)‖ / ‖emb x‖ + ((deg K : ℝ) + L) * ‖emb (x-y)‖ / r
        = (A + ((deg K : ℝ) + L) * (2 * B)) * ‖emb (x-y)‖ / ‖emb x‖ := by
          dsimp [r]; rw [div_div_eq_mul_div]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)) hX.le
  · have hbig : ‖emb x‖ ≤ ‖emb (x-y)‖ * (2 * B) :=
      (div_le_iff₀ (by positivity : 0 < 2 * B)).mp (le_of_not_ge hsmall)
    have hcoeff : 4 * B ≤ C * L := by
      refine le_trans ?_ hCL
      dsimp only [C]; linarith only [hBD, hA0]
    have htwo : ‖smWeight ψ N x - smWeight ψ N y‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      linarith only [norm_smWeight_le_one hψ N x, norm_smWeight_le_one hψ N y]
    refine htwo.trans ((le_div_iff₀ hX).mpr ?_)
    exact (show 2 * ‖emb x‖ ≤ 4 * B * ‖emb (x-y)‖ by linarith only [hbig]).trans
      (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

end CMGoldNine
end
