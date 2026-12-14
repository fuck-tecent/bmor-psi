import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.ModePNT
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Geometry
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.LogGeometry
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.QCharBasic
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.CycloCounts
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.CharShifts

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.WeightSupport (Apache-2.0). -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

/-- A nonzero smoothed weight forces the input of the affine map
into a cube on the scale of the degree root of the norm cutoff. -/
theorem smWeight_support (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a t y : 𝓞 K} {r H : ℝ}, 0 < r → 1 ≤ H →
      (∀ v, r ≤ ‖emb a v‖ ∧ ‖emb a v‖ ≤ H*r) → ht t ≤ H*r →
      ∀ {ψ : Arch K → ℂ} {N : ℕ}, 1 ≤ N →
      smWeight ψ (nrm a * N) (a*y + t) ≠ 0 →
      ht y ≤ C * H * (N:ℝ)^(1/(deg K:ℝ)) := by
  obtain ⟨D,hD,hs⟩ := shape_support K
  have hg := one_le_geoConst K
  have hg0 := geoConst_pos K
  have hD0 := zero_lt_one.trans_le hD
  refine ⟨geoConst K ^ 2 * (geoConst K * D + 1),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hg) (le_add_of_nonneg_left (by positivity)), ?_⟩
  intro a t y r H hr hH ha ht0 ψ N hN hw
  let R := (N:ℝ)^(1/(deg K:ℝ))
  have hR : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  have hRpow : R ^ deg K = (N:ℝ) := by
    unfold R
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (deg_pos K).ne']
  have hH0 := zero_lt_one.trans_le hH
  have han : 0 < nrm a := Nat.cast_pos.mp
    ((pow_pos hr (deg K)).trans_le (nrm_lower_of_le_emb hr.le (fun v => (ha v).1)))
  let x := a*y + t
  have hx : shape (emb x) ≠ 0 := by
    intro h
    exact hw (by rw [smWeight, show a*y+t = x from rfl, h]; simp)
  have hn : nrm x ≤ nrm a * N := by
    by_contra! h
    exact hw (by rw [smWeight, show a*y+t = x from rfl, tri_of_lt (Nat.mul_pos han hN) h]; simp)
  have he : ‖emb x‖ ≤ D * (H*r*R) := by
    rw [mul_comm D, ← div_le_iff₀ hD0]
    apply le_of_pow_le_pow_left₀ (deg_pos K).ne' (by positivity)
    calc
      _ ≤ (nrm x:ℝ) := nrm_lower_of_le_emb (by positivity) fun v =>
        (div_le_iff₀ hD0).mpr (by rw [mul_comm]; exact hs _ hx v)
      _ ≤ (nrm a:ℝ) * N := by exact_mod_cast hn
      _ ≤ (H*r)^deg K * N := mul_le_mul_of_nonneg_right
        (nrm_upper_of_emb_le (by positivity) (fun v => (ha v).2)) (Nat.cast_nonneg _)
      _ = _ := by rw [mul_pow (H*r), hRpow]
  have hxy : ht (a*y) ≤ ht x + ht t := by
    simpa only [x,add_sub_cancel_right] using ht_sub_le x t
  apply le_of_mul_le_mul_left _ hr
  calc
    _ ≤ geoConst K^2 * ht (a*y) := ht_mul_inverse hr.le (fun v => (ha v).1)
    _ ≤ geoConst K^2 * (ht x + ht t) := mul_le_mul_of_nonneg_left hxy (sq_nonneg _)
    _ ≤ geoConst K^2 * (geoConst K * (D * (H*r*R)) + H*r*R) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg _)
      · exact (ht_le_norm_emb x).trans (mul_le_mul_of_nonneg_left he hg0.le)
      · exact ht0.trans (le_mul_of_one_le_right (by positivity) hR)
    _ = _ := by unfold R; ring

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.WeightRegular (Apache-2.0). -/

open NumberField

noncomputable section
namespace CMGold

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

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LatticeShift (Apache-2.0). -/

/- Lattice translation estimate for a family of dilates. The cutoff
radius for the inner cube is the square root of the natural length.
On its complement the relative displacement is small. -/
open NumberField Finset
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

omit [IsTotallyComplex K] in
private lemma count_cube (K : Type) [Field K] [NumberField K] {R : ℝ} (hR : 1 ≤ R) :
    ((cube K ⌈R⌉₊).card : ℝ) ≤ (5 * R) ^ deg K := by
  rw [card_cube]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.ceil_lt_add_one (show 0 ≤ R by linarith)])
    (deg K)

private lemma shift_large (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      ∀ {a t y : 𝓞 K} {r H S : ℝ}, 0 < r → 1 ≤ H → 1 ≤ S →
        (∀ v, r ≤ ‖emb a v‖) → ht t ≤ H*r → S ≤ ht y →
      ∀ M : ℕ, 1 ≤ M →
        ‖smWeight ψ M (a*y+t) - smWeight ψ M (a*y)‖ ≤ A * L * H / S := by
  obtain ⟨B,hB,hb⟩ := smWeight_lipschitz K
  have hg := one_le_geoConst K
  have hg0 := geoConst_pos K
  refine ⟨B * geoConst K ^ 4, one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hg), ?_⟩
  intro ψ L hψ a t y r H S hr hH hS ha ht0 hy M hM
  have hB0 := zero_lt_one.trans_le hB
  have hL0 := zero_lt_one.trans_le hψ.one_le
  have hH0 := zero_lt_one.trans_le hH
  have hS0 := zero_lt_one.trans_le hS
  have hlow : r*S ≤ (geoConst K)^3 * ‖emb (a*y)‖ := by
    calc
      r*S ≤ r*ht y := mul_le_mul_of_nonneg_left hy hr.le
      _ ≤ _ := ht_mul_inverse hr.le ha
      _ ≤ (geoConst K)^2 * (geoConst K * ‖emb (a*y)‖) :=
        mul_le_mul_of_nonneg_left (ht_le_norm_emb _) (sq_nonneg _)
      _ = _ := by ring
  have hpos : 0 < ‖emb (a*y)‖ := pos_of_mul_pos_right
    ((mul_pos hr hS0).trans_le hlow) (by positivity)
  have hxy : a*y ≠ 0 := by intro he; rw [he, emb_zero, norm_zero] at hpos; exact lt_irrefl _ hpos
  rw [norm_sub_rev]
  refine (hb hψ M hM (a*y) (a*y+t) hxy).trans ?_
  rw [show a*y - (a*y+t) = -t by ring, div_le_div_iff₀ hpos hS0]
  have hu : ‖emb (-t)‖ ≤ geoConst K * (H*r) := by
    refine (norm_emb_le _).trans ?_
    rw [ht_neg]
    exact mul_le_mul_of_nonneg_left ht0 hg0.le
  calc
    _ ≤ B * L * (geoConst K * (H*r)) * S := by gcongr
    _ = B * L * geoConst K * H * (r*S) := by ring
    _ ≤ B * L * geoConst K * H * ((geoConst K)^3 * ‖emb (a*y)‖) := by gcongr
    _ = _ := by ring

omit [IsTotallyComplex K] in
private lemma grid_sum_bound (K : Type) [Field K] [NumberField K]
    (f : 𝓞 K → ℝ) {S B C H : ℝ} (hS : 1 ≤ S) (hB : 0 ≤ B) (hC : 1 ≤ C) (hH : 1 ≤ H)
    (hSupp : ∀ y, f y ≠ 0 → ht y ≤ C * H * S^2)
    (hTiny : ∀ y, f y ≤ 2)
    (hBig : ∀ y, S ≤ ht y → f y ≤ B) :
    (∑ᶠ y, f y) ≤ 2 * (5*S) ^ deg K + (5 * (C*H*S^2)) ^ deg K * B := by
  let R := C*H*S^2
  let s := cube K ⌈S⌉₊
  let t := cube K ⌈R⌉₊
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC hH) (one_le_pow₀ hS)
  have hs : Function.support f ⊆ (t : Set (𝓞 K)) := by
    intro y hy
    exact mem_cube.mpr ((hSupp y hy).trans (Nat.le_ceil R))
  rw [finsum_eq_sum_of_support_subset _ hs]
  have hh (y : 𝓞 K) : f y ≤ (if y ∈ s then (2:ℝ) else 0) + B := by
    split_ifs with hy
    · exact (hTiny y).trans (le_add_of_nonneg_right hB)
    · rw [zero_add]
      exact hBig y (le_of_not_ge (fun hl => hy (mem_cube.mpr (hl.trans (Nat.le_ceil S)))))
  refine (sum_le_sum (fun y _ => hh y)).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  apply add_le_add
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (count_cube K hS)) (by norm_num)
    exact Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2))
  · exact mul_le_mul_of_nonneg_right (count_cube K hR) hB


private lemma grid_arith {n : ℕ} (hn : 1 ≤ n)
    {S A C L H : ℝ} (hS : 1 ≤ S) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    2 * (5*S) ^ n + (5 * (C*H*S^2)) ^ n * (A*L*H/S) ≤
    (2 * 5^n + (5*C)^n * A) * L * H^(n+1) * (S^(2*n) / S) := by
  have hs := zero_lt_one.trans_le hS
  have hh : 1 ≤ L * H^(n+1) :=
    one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hH)
  have hi : S ^ n * S ≤ S ^ (2*n) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hS (by omega)
  rw [add_mul, add_mul, add_mul]
  apply add_le_add
  · calc
      _ = (2 * 5^n) * S^n := by rw [mul_pow]; ring
      _ ≤ (2 * 5^n) * (S^(2*n) / S) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hs).mpr hi) (by positivity)
      _ ≤ (2 * 5^n) * (S^(2*n) / S) * (L * H^(n+1)) :=
        le_mul_of_one_le_right (by positivity) hh
      _ = _ := by ring
  · exact le_of_eq (by simp only [mul_pow, pow_mul, pow_succ]; ring)


/-- The inner cube can be discarded at the cost of a power of the volume.
The complement admits a relative displacement estimate of the same strength. -/
theorem grid_bound (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ δ C : ℝ, ∃ k : ℕ, 0 < δ ∧ δ ≤ 1/2 ∧ 1 ≤ C ∧ 1 ≤ k ∧ GridBound K δ C k := by
  obtain ⟨A,hA,hlarge⟩ := shift_large K
  obtain ⟨C,hC,hsupp⟩ := smWeight_support K
  have hn := deg_pos K
  have hn' : 0 < (deg K : ℝ) := Nat.cast_pos.mpr hn
  let δ : ℝ := 1 / ((2 * deg K : ℕ) : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 2 ≤ 2 * deg K by omega))
  have hA0 := zero_lt_one.trans_le hA
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨δ, 2 * 5 ^ deg K + (5*C)^deg K * A, deg K + 1, hδ, hδ', ?_, by omega, ?_⟩
  · exact (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 2)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5))).trans (le_add_of_nonneg_right (by positivity))
  intro ψ L hψ a t r H hr hH ha ht0 N hN
  have hL0 := zero_lt_one.trans_le hψ.one_le
  have hH0 := zero_lt_one.trans_le hH
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 := zero_lt_one.trans_le hN'
  have han : 0 < nrm a := Nat.cast_pos.mp
    ((pow_pos hr (deg K)).trans_le (nrm_lower_of_le_emb hr.le (fun v => (ha v).1)))
  let S := (N:ℝ)^δ
  have hS : 1 ≤ S := Real.one_le_rpow hN' hδ.le
  have hS0 := zero_lt_one.trans_le hS
  have hs2 : S^2 = (N:ℝ)^(1/(deg K:ℝ)) := by
    unfold S δ
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1
    push_cast
    field_simp
  have hsN : S^(2*deg K) = (N:ℝ) := by
    rw [pow_mul, hs2, one_div, Real.rpow_inv_natCast_pow hN0.le hn.ne']
  let f := fun y : 𝓞 K => ‖smWeight ψ (nrm a*N) (a*y+t) - smWeight ψ (nrm a*N) (a*y)‖
  have hsupp' (y : 𝓞 K) (hy : f y ≠ 0) : ht y ≤ C * H * S^2 := by
    rw [hs2]
    by_cases h : smWeight ψ (nrm a*N) (a*y+t) = 0
    · apply hsupp (t := 0) (ψ := ψ) hr hH ha (by rw [ht_zero]; positivity) hN
      rw [add_zero]
      exact fun h' => hy (by simp [f,h,h'])
    exact hsupp hr hH ha ht0 hN h
  have htiny (y : 𝓞 K) : f y ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    linarith only [norm_smWeight_le_one hψ (nrm a*N) (a*y+t),
      norm_smWeight_le_one hψ (nrm a*N) (a*y)]
  have hbig (y : 𝓞 K) (hy : S ≤ ht y) : f y ≤ A*L*H/S :=
    hlarge hψ hr hH hS (fun v => (ha v).1) ht0 hy _ (Nat.mul_pos han hN)
  refine (grid_sum_bound K f hS (by positivity : 0 ≤ A*L*H/S) hC hH hsupp' htiny hbig).trans ?_
  have har := grid_arith (A := A) (C := C) hn hS hψ.one_le hH
  rw [hsN] at har
  rw [Real.rpow_sub hN0, Real.rpow_one]
  exact har

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SmPartial (Apache-2.0). -/

open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

theorem qDirSum_idealOne (K : Type) [Field K] [NumberField K] (N : ℕ) :
    qDirSum (idealOne K) N = ((idealBall K N).card : ℂ) := by
  unfold qDirSum
  calc
    _ = ∑ _ ∈ idealBall K N, (1 : ℂ) :=
      Finset.sum_congr rfl fun _ h => idealOne_apply (mem_idealBall.mp h).1
    _ = _ := by simp

private theorem tri_mul_eq_card {n N : ℕ} (hn : n ≤ N) :
    (N : ℂ) * (tri N n : ℂ) = (((Finset.range N).filter fun k => n ≤ k).card : ℂ) := by
  have he : ((Finset.range N).filter fun k => n ≤ k) = Finset.Ico n N := by
    ext k
    simp [and_comm]
  rw [he, Nat.card_Ico, Nat.cast_sub hn, tri_of_le hn]
  by_cases hN : N = 0
  · have h := Nat.eq_zero_of_le_zero (hn.trans_eq hN)
    simp [hN, h]
  · push_cast
    field_simp

/-- Summing the sharp cutoffs gives the triangular smoothing exactly,
also at the zero endpoint. -/
theorem sm_partial (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) :
    (N : ℂ) * smCount ξ N = ∑ n ∈ Finset.range N, qDirSum ξ n := by
  have hf (n : ℕ) (hn : n ∈ Finset.range N) :
      qDirSum ξ n = ∑ I ∈ idealBall K N, if Ideal.absNorm I ≤ n then ξ I else 0 := by
    have hi : (idealBall K N).filter (fun I => Ideal.absNorm I ≤ n) = idealBall K n := by
      ext I
      simp only [Finset.mem_filter, mem_idealBall]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (Finset.mem_range.mp hn).le⟩, h.2⟩⟩
    rw [← Finset.sum_filter, hi, qDirSum]
  rw [Finset.sum_congr rfl hf, Finset.sum_comm, smCount, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [← mul_assoc, tri_mul_eq_card (mem_idealBall.mp hI).2, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]

theorem smRatio_eq_partial (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) :
    smRatio ξ N = (∑ n ∈ Finset.range N, qDirSum ξ n) / (N : ℂ) ^ 2 := by
  rw [smRatio, ← sm_partial]
  by_cases hN : N = 0
  · simp [hN]
  · field_simp

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Desmooth (Apache-2.0). -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

lemma idealBall_mono {n m : ℕ} (h : n ≤ m) : idealBall K n ⊆ idealBall K m := by
  intro I hI
  obtain ⟨hne, hle⟩ := mem_idealBall.mp hI
  exact mem_idealBall.mpr ⟨hne, hle.trans h⟩

private def countAt (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  (idealBall K n).card

private def countMass (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, countAt K k

private def sumMass (ξ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, qDirSum ξ k

private lemma countAt_mono (K : Type) [Field K] [NumberField K] :
    Monotone (countAt K) := by
  intro n m h
  exact Nat.cast_le.mpr (Finset.card_le_card (idealBall_mono h))

private lemma countMass_diff (K : Type) [Field K] [NumberField K] (n h : ℕ) :
    countMass K (n + h) - countMass K n = ∑ k ∈ Finset.range h, countAt K (n + k) := by
  rw [countMass, countMass, Finset.sum_range_add, add_sub_cancel_left]

private lemma countMass_front (K : Type) [Field K] [NumberField K] (n h : ℕ) :
    (h : ℝ) * countAt K n ≤ countMass K (n + h) - countMass K n := by
  rw [countMass_diff]
  calc
    _ = ∑ _ ∈ Finset.range h, countAt K n := by simp
    _ ≤ _ := Finset.sum_le_sum fun k _ => countAt_mono K (Nat.le_add_right n k)

private lemma countMass_back (K : Type) [Field K] [NumberField K] {n h : ℕ} (hh : h ≤ n) :
    countMass K n - countMass K (n - h) ≤ (h : ℝ) * countAt K n := by
  have e := countMass_diff K (n - h) h
  rw [Nat.sub_add_cancel hh] at e
  rw [e]
  calc
    _ ≤ ∑ _ ∈ Finset.range h, countAt K n := Finset.sum_le_sum fun k hk =>
      countAt_mono K (by have := Finset.mem_range.mp hk; omega)
    _ = _ := by simp

private lemma qDirSum_diff_le {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    {n m : ℕ} (hnm : n ≤ m) :
    ‖qDirSum ξ m - qDirSum ξ n‖ ≤ countAt K m - countAt K n := by
  have h := idealBall_mono (K := K) hnm
  rw [qDirSum, qDirSum, ← Finset.sum_sdiff_eq_sub h]
  calc
    _ ≤ ∑ I ∈ idealBall K m \ idealBall K n, ‖ξ I‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ idealBall K m \ idealBall K n, (1 : ℝ) := Finset.sum_le_sum fun I _ => hξ I
    _ = _ := by rw [Finset.sum_sdiff_eq_sub h]; simp [countAt]

private lemma sumMass_variation {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1) (n h : ℕ) :
    ‖sumMass ξ (n + h) - sumMass ξ n - (h : ℂ) * qDirSum ξ n‖ ≤
      countMass K (n + h) - countMass K n - (h : ℝ) * countAt K n := by
  calc
    _ = ‖∑ k ∈ Finset.range h, (qDirSum ξ (n + k) - qDirSum ξ n)‖ := by
      simp [sumMass, Finset.sum_range_add, Finset.sum_sub_distrib]
    _ ≤ ∑ k ∈ Finset.range h, ‖qDirSum ξ (n + k) - qDirSum ξ n‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range h, (countAt K (n + k) - countAt K n) :=
      Finset.sum_le_sum fun k _ => qDirSum_diff_le hξ (Nat.le_add_right n k)
    _ = _ := by simp [countMass_diff, Finset.sum_sub_distrib]

private lemma desmooth_step {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ h : ℕ, 0 < (h : ℝ) ∧ h ≤ n ∧ (n : ℝ)^(1-δ/2) ≤ h ∧
      (h : ℝ) ≤ 2 * (n : ℝ)^(1-δ/2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : (1 : ℝ) ≤ (n : ℝ)^(1-δ/2) := Real.one_le_rpow hn' (by linarith)
  have hu : (n : ℝ)^(1-δ/2) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (show 1-δ/2 ≤ 1 by linarith)
  have hc := Nat.le_ceil ((n : ℝ)^(1-δ/2))
  refine ⟨_, lt_of_lt_of_le zero_lt_one (hl.trans hc), Nat.ceil_le.mpr hu, hc, ?_⟩
  linarith only [hl, Nat.ceil_lt_add_one (zero_le_one.trans hl)]

private lemma desmooth_power {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    {n h : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : R = (n : ℝ)^(1-δ/2))
    (hh : R ≤ (h : ℝ)) {m : ℕ} (hm : m ≤ 2*n) :
    (m : ℝ)^(2-δ) ≤ 4 * (h : ℝ) * R := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hr : 0 ≤ R := by rw [hR]; positivity
  have ht : (2 : ℝ)^(2-δ) ≤ 4 := by
    have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show 2-δ ≤ 2 by linarith)
    norm_num [Real.rpow_two] at ht
    exact ht
  calc
    _ ≤ (2 * (n : ℝ))^(2-δ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) (by linarith)
    _ = (2 : ℝ)^(2-δ) * (R * R) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn'.le, hR, ← Real.rpow_add hn',
        show 1-δ/2+(1-δ/2) = 2-δ by ring]
    _ ≤ 4 * ((h : ℝ) * R) := mul_le_mul ht (mul_le_mul_of_nonneg_right hh hr)
      (by positivity) (by norm_num)
    _ = _ := by ring

private lemma sumMass_error {ξ : Ideal (𝓞 K) →*₀ ℂ} {δ D : ℝ} {b : ℂ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hD : 1 ≤ D) (herr : SmError ξ δ D b)
    {n h : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : R = (n : ℝ)^(1-δ/2))
    (hh : R ≤ (h : ℝ)) {m : ℕ} (hm : m ≤ 2*n) :
    ‖sumMass ξ m - (m : ℂ)^2 * b‖ ≤ 4 * D * (h : ℝ) * R := by
  have hr : 0 ≤ R := by rw [hR]; positivity
  rcases eq_or_ne m 0 with rfl|hm'
  · simp only [sumMass, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_self, norm_zero]
    positivity
  have hmpos : 0 < (m : ℝ) := by positivity
  rw [sumMass, ← sm_partial, show (m : ℂ)^2 * b = m * (m * b) by ring, ← mul_sub,
    norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (m : ℝ) * (D * (m : ℝ)^(1-δ)) :=
      mul_le_mul_of_nonneg_left (herr m (by omega)) hmpos.le
    _ = D * (m : ℝ)^(2-δ) := by
      rw [show 2-δ = 1+(1-δ) by ring, Real.rpow_add hmpos, Real.rpow_one]
      ring
    _ ≤ D * (4 * (h : ℝ) * R) := mul_le_mul_of_nonneg_left
      (desmooth_power hδ hδ' hn hR hh hm) (by linarith)
    _ = _ := by ring

private lemma countMass_error {δ C r : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hC : 1 ≤ C)
    (hmn : SmError (idealOne K) δ C ((r : ℂ)/2))
    {n h : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : R = (n : ℝ)^(1-δ/2))
    (hh : R ≤ (h : ℝ)) {m : ℕ} (hm : m ≤ 2*n) :
    |countMass K m - (m : ℝ)^2 * r / 2| ≤ 4 * C * (h : ℝ) * R := by
  have e : sumMass (idealOne K) m = (countMass K m : ℂ) := by
    simp [sumMass, qDirSum_idealOne, countMass, countAt]
  have h := sumMass_error hδ hδ' hC hmn hn hR hh hm
  rw [e, show (countMass K m : ℂ) - (m : ℂ)^2 * ((r : ℂ)/2) =
    ((countMass K m - (m : ℝ)^2 * r / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- The two differences bound the sharp count as well as its average
variation over the interval to the right. -/
private lemma count_and_variation {δ C r : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hC : 1 ≤ C)
    (hr : 0 ≤ r) (hmn : SmError (idealOne K) δ C ((r : ℂ)/2))
    {n h : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : R = (n : ℝ)^(1-δ/2))
    (hp : 0 < (h : ℝ)) (hle : h ≤ n) (hl : R ≤ (h : ℝ)) (hu : (h : ℝ) ≤ 2*R) :
    |countAt K n - (n : ℝ)*r| ≤ (8*C+r)*R ∧
    countMass K (n+h) - countMass K n - (h : ℝ) * countAt K n ≤
      2*(8*C+r)*(h : ℝ)*R := by
  have e₀ := abs_le.mp (countMass_error hδ hδ' hC hmn hn hR hl
    (show n ≤ 2*n by omega))
  have e₁ := (abs_le.mp (countMass_error hδ hδ' hC hmn hn hR hl
    (show n+h ≤ 2*n by omega))).2
  have e₂ := (abs_le.mp (countMass_error hδ hδ' hC hmn hn hR hl
    (show n-h ≤ 2*n by omega))).2
  rw [Nat.cast_add] at e₁
  rw [Nat.cast_sub hle] at e₂
  have eqd : (h : ℝ)^2 * r / 2 ≤ r * (h : ℝ) * R := by
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (h : ℝ) * r by positivity)]
  have ef : countMass K (n+h) - countMass K n ≤
      (h : ℝ)*n*r + (8*C+r)*(h : ℝ)*R := by
    linarith only [e₀.1, e₁, eqd]
  have eb : (h : ℝ)*n*r - (8*C+r)*(h : ℝ)*R ≤ (h : ℝ)*countAt K n := by
    linarith only [e₀.1, e₂, eqd, countMass_back K hle]
  constructor
  · rw [abs_le]
    constructor
    · apply (mul_le_mul_iff_right₀ hp).mp
      linarith only [eb]
    · apply (mul_le_mul_iff_right₀ hp).mp
      linarith only [ef, countMass_front K n h]
  · linarith only [ef, eb]

private lemma desmooth_of_zero {ξ : Ideal (𝓞 K) →*₀ ℂ} {δ D L : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hD : 1 ≤ D) (hL : 0 ≤ L)
    (hξ : ∀ I, ‖ξ I‖ ≤ 1) (herr : SmError ξ δ D 0)
    {n h : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : R = (n : ℝ)^(1-δ/2))
    (hp : 0 < (h : ℝ)) (hle : h ≤ n) (hl : R ≤ (h : ℝ))
    (hv : countMass K (n+h) - countMass K n - (h : ℝ) * countAt K n ≤
      2*L*(h : ℝ)*R) :
    ‖qDirSum ξ n‖ ≤ ((8+2*L)*D)*R := by
  have hr : 0 ≤ R := by rw [hR]; positivity
  have e₀ := sumMass_error hδ hδ' hD herr hn hR hl (show n ≤ 2*n by omega)
  have e₁ := sumMass_error hδ hδ' hD herr hn hR hl (show n+h ≤ 2*n by omega)
  simp only [mul_zero, sub_zero] at e₀ e₁
  have e₂ := (sumMass_variation hξ n h).trans hv
  have e₃ := norm_sub_le (sumMass ξ (n+h) - sumMass ξ n)
    (sumMass ξ (n+h) - sumMass ξ n - (h : ℂ) * qDirSum ξ n)
  rw [sub_sub_cancel, norm_mul, Complex.norm_natCast] at e₃
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [e₀, e₁, e₂, e₃, norm_sub_le (sumMass ξ (n+h)) (sumMass ξ n),
    mul_le_mul_of_nonneg_left hD (show 0 ≤ L * (h : ℝ) * R by positivity)]

/-- Recover sharp counts and character sum bounds from the triangular averages.
The constant is independent of the character and of its error constant. -/
theorem desmooth (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] {δ C : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hC : 1 ≤ C)
    (hmain : SmError (idealOne K) δ C ((dedekindZeta_residue K : ℂ)/2)) :
    ∃ E : ℝ, 1 ≤ E ∧
    (∀ N : ℕ, 1 ≤ N → |((idealBall K N).card:ℝ) - (N:ℝ) * dedekindZeta_residue K| ≤
      E * (N:ℝ)^(1-δ/2)) ∧
    ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) → ∀ D : ℝ, 1 ≤ D →
      SmError ξ δ D 0 → DirBound ξ (δ/2) (E*D) := by
  have hr := (dedekindZeta_residue_pos K).le
  have hL : 0 ≤ 8*C + dedekindZeta_residue K := by positivity
  refine ⟨8 + 2*(8*C + dedekindZeta_residue K), by linarith only [hL], ?_, ?_⟩
  · intro n hn
    obtain ⟨h, hp, hle, hl, hu⟩ := desmooth_step hδ hδ' hn
    exact (count_and_variation hδ hδ' hC hr hmain hn rfl hp hle hl hu).1.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity))
  · intro ξ hξ D hD herr n hn
    obtain ⟨h, hp, hle, hl, hu⟩ := desmooth_step hδ hδ' hn
    exact desmooth_of_zero hδ hδ' hD hL hξ herr hn rfl hp hle hl
      (count_and_variation hδ hδ' hC hr hmain hn rfl hp hle hl hu).2

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LatticeOrbit (Apache-2.0). -/

/- Passing from compactly supported lattice sums to ideal sums.
The unit orbit of a generator is counted with total weight one.
Dilation of the argument translates the unit partition but does not change its mass. -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

private lemma sm_zero (ψ : Arch K → ℂ) (N : ℕ) : smWeight ψ N 0 = 0 := by
  rw [smWeight, emb_zero, shape_zero, Complex.ofReal_zero, mul_zero, zero_mul]

variable [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)]

/-- There are finitely many relevant ideals and only finitely many relevant
generators of each ideal. -/
theorem smWeight_finite {ψ : Arch K → ℂ} {L : ℝ} (_hψ : GoodMode ψ L)
    {N : ℕ} (hN : 1 ≤ N) : (Function.support (smWeight ψ N)).Finite := by
  let U (I : Ideal (𝓞 K)) :=
    Function.support (fun u : (𝓞 K)ˣ => shape (emb (u : 𝓞 K) * emb (gen I)))
  let S (I : Ideal (𝓞 K)) := (fun u : (𝓞 K)ˣ => gen I * (u : 𝓞 K)) '' U I
  have hS (I : Ideal (𝓞 K)) : (S I).Finite := (shape_finite (gen I)).image _
  refine ((idealBall K N).finite_toSet.biUnion (t := S) (fun I _ => hS I)).subset ?_
  intro x hx
  change smWeight ψ N x ≠ 0 at hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (sm_zero _ _)
  have hn : nrm x ≤ N := by
    by_contra! h
    exact hx (by rw [smWeight, tri_of_lt hN h, Complex.ofReal_zero, zero_mul, zero_mul])
  have hs : shape (emb x) ≠ 0 := by
    intro h
    exact hx (by rw [smWeight, h, Complex.ofReal_zero, mul_zero, zero_mul])
  have hi : spanI x ∈ idealBall K N :=
    mem_idealBall.mpr ⟨mt spanI_eq_zero.mp hx0, by rwa [absNorm_spanI]⟩
  obtain ⟨u, hu⟩ := spanI_eq_iff_exists_unit.mp (show spanI x = spanI x from rfl)
  refine Set.mem_iUnion₂.mpr ⟨spanI x, hi, u, ?_, hu.symm⟩
  change shape (emb (u : 𝓞 K) * emb (gen (spanI x))) ≠ 0
  rwa [← emb_mul, mul_comm, ← hu]

/-- An affine change with nonzero slope preserves finite support. -/
theorem smWeight_finite_affine {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    {N : ℕ} (hN : 1 ≤ N) {a : 𝓞 K} (ha : a ≠ 0) (t : 𝓞 K) :
    (Function.support (fun y : 𝓞 K => smWeight ψ N (a * y + t))).Finite := by
  have hinj : Function.Injective (fun y => a*y+t) := fun _ _ h =>
    mul_left_cancel₀ ha (add_right_cancel h)
  exact (smWeight_finite hψ hN).preimage hinj.injOn

theorem smWeight_finite_diff {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    {N : ℕ} (hN : 1 ≤ N) {a : 𝓞 K} (ha : a ≠ 0) (t : 𝓞 K) :
    (Function.support (fun y : 𝓞 K => smWeight ψ N (a * y + t) - smWeight ψ N (a * y))).Finite := by
  have h₀ := smWeight_finite_affine hψ hN ha 0
  simp only [add_zero] at h₀
  exact Function.HasFiniteSupport.sub (smWeight_finite_affine hψ hN ha t) h₀

omit [IsTotallyComplex K] in
private def generatorEquiv {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    (𝓞 K)ˣ ≃ {z : 𝓞 K // spanI z = I} :=
  Equiv.ofBijective (fun u => ⟨gen I * (u : 𝓞 K), spanI_eq_iff_exists_unit.mpr ⟨u, rfl⟩⟩) (by
    constructor
    · intro u v h
      exact Units.ext (mul_left_cancel₀ (gen_ne_zero hI) (congrArg Subtype.val h))
    · intro z
      obtain ⟨u, hu⟩ := spanI_eq_iff_exists_unit.mp z.property
      exact ⟨u, Subtype.ext hu.symm⟩)

/-- The argument of the shape may be multiplied by any fixed nonzero integer
of the field. All the other factors must depend only on the generated ideal. -/
private theorem sum_shape_orbits {N : ℕ} (hN : 1 ≤ N) {a : 𝓞 K} (ha : a ≠ 0)
    (ξ : Ideal (𝓞 K) →*₀ ℂ) (b : ℂ) (F : 𝓞 K → ℂ)
    (hf : (Function.support F).Finite) (hzero : F 0 = 0)
    (he : ∀ x, x ≠ 0 → F x =
      b * ((tri N (nrm x) : ℂ) * ξ (spanI x)) * (shape (emb (a*x)) : ℂ)) :
    (∑ᶠ x, F x) = b * smCount ξ N := by
  have hsum : Summable F := summable_of_hasFiniteSupport hf
  have hpart := hsum.hasSum.tsum_fiberwise spanI
  change HasSum (fun I : Ideal (𝓞 K) => ∑' x : {z : 𝓞 K // spanI z = I}, F x.val)
    (∑' x, F x) at hpart
  calc
    _ = ∑' x, F x := (tsum_eq_finsum hf).symm
    _ = ∑' I : Ideal (𝓞 K), ∑' x : {z : 𝓞 K // spanI z = I}, F x.val := hpart.tsum_eq.symm
    _ = ∑ I ∈ idealBall K N, ∑' x : {z : 𝓞 K // spanI z = I}, F x.val := by
      refine tsum_eq_sum fun I hI => ?_
      refine (tsum_congr (g := fun _ => (0 : ℂ)) fun x => ?_).trans tsum_zero
      by_cases hx : x.val = 0
      · rw [hx, hzero]
      have hlarge : N < nrm x.val := by
        by_contra! hn
        have hm := mem_idealBall.mpr
          ⟨mt spanI_eq_zero.mp hx, (absNorm_spanI x.val).le.trans hn⟩
        exact hI (x.property ▸ hm)
      rw [he _ hx, tri_of_lt hN hlarge, Complex.ofReal_zero, zero_mul, mul_zero, zero_mul]
    _ = _ := by
      rw [smCount, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I hI => ?_
      have hI0 := (mem_idealBall.mp hI).1
      have hg := gen_ne_zero hI0
      rw [← (generatorEquiv hI0).tsum_eq]
      have hunit (u : (𝓞 K)ˣ) :
          F (gen I * (u : 𝓞 K)) =
            b * ((tri N (Ideal.absNorm I) : ℂ) * ξ I) *
              (shape (emb (u : 𝓞 K) * emb (a * gen I)) : ℂ) := by
        have hu : spanI (gen I * (u : 𝓞 K)) = I := spanI_eq_iff_exists_unit.mpr ⟨u, rfl⟩
        rw [he _ (mul_ne_zero hg u.ne_zero), ← absNorm_spanI, hu,
          show a * (gen I * (u : 𝓞 K)) = (u : 𝓞 K) * (a * gen I) by ring,
          emb_mul (u : 𝓞 K)]
      change (∑' u : (𝓞 K)ˣ, F (gen I * (u : 𝓞 K))) = _
      simp_rw [hunit]
      rw [tsum_mul_left, ← Complex.ofReal_tsum, (shape_hasSum (mul_ne_zero ha hg)).tsum_eq,
        Complex.ofReal_one, mul_one]

theorem sm_orbit {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L) {N : ℕ} (hN : 1 ≤ N)
    {d : 𝓞 K} (_hd : d ≠ 0) (χ : QChar d) (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (hξ : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * ψ (emb x)) :
    (∑ᶠ x : 𝓞 K, qCharEval χ x * smWeight ψ N x) = smCount ξ N := by
  have hf := (smWeight_finite hψ hN).subset
    (Function.support_mul_subset_right (qCharEval χ) (smWeight ψ N))
  refine (sum_shape_orbits hN (one_ne_zero : (1 : 𝓞 K) ≠ 0) ξ 1
    (fun x => qCharEval χ x * smWeight ψ N x) hf ?_ ?_).trans (one_mul _)
  · rw [sm_zero, mul_zero]
  · intro x hx
    rw [smWeight, hξ x hx, one_mul, one_mul]
    ring

theorem sm_orbit_mul {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    {N : ℕ} (hN : 1 ≤ N) {a : 𝓞 K} (ha : a ≠ 0) (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (hξ : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x)) :
    (∑ᶠ y : 𝓞 K, smWeight ψ (nrm a * N) (a*y)) = ψ (emb a) * smCount ξ N := by
  have hna : 0 < nrm a := Nat.pos_of_ne_zero (mt nrm_eq_zero.mp ha)
  have hinj : Function.Injective (fun y => a*y) := fun _ _ h => mul_left_cancel₀ ha h
  have hf := (smWeight_finite hψ (Nat.mul_pos hna hN)).preimage hinj.injOn
  refine sum_shape_orbits hN ha ξ (ψ (emb a)) (fun y => smWeight ψ (nrm a * N) (a*y)) hf ?_ ?_
  · rw [mul_zero, sm_zero]
  · intro x hx
    have ht : tri (nrm a * N) (nrm (a*x)) = tri N (nrm x) := by
      rw [nrm_mul, tri, tri, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_left _ _ (by positivity : (nrm a : ℝ) ≠ 0)]
    rw [smWeight, ht, hξ x hx, emb_mul, hψ.mul (emb_ne_zero ha) (emb_ne_zero hx)]
    ring

theorem sm_orbit_pure {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    {N : ℕ} (hN : 1 ≤ N) (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (hξ : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x)) :
    (∑ᶠ y : 𝓞 K, smWeight ψ N y) = smCount ξ N := by
  have h1 : ψ (emb (1 : 𝓞 K)) = 1 := by
    rw [← hξ _ one_ne_zero, show spanI (1 : 𝓞 K) = 1 by simp [spanI, Ideal.one_eq_top], map_one]
  simpa only [show nrm (1 : 𝓞 K) = 1 by simp [nrm], one_mul, h1] using
    sm_orbit_mul hψ hN one_ne_zero ξ hξ

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Dilation (Apache-2.0). -/

open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

variable {ξ : Ideal (𝓞 K) →*₀ ℂ} {δ D : ℝ}

private theorem ball_zero (K : Type) [Field K] [NumberField K] :
    idealBall K 0 = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr (fun I hI => ?_)
  obtain ⟨hi, hn⟩ := mem_idealBall.mp hI
  exact hi (Ideal.absNorm_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn))

private theorem partial_linear_bound (hξ : ∀ I, ‖ξ I‖ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖qDirSum ξ n‖ ≤ C * n := by
  obtain ⟨C, hC⟩ := (tendsto_card_idealBall_div K).bddAbove_range
  refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn, qDirSum, ball_zero]
  have hc : ((idealBall K n).card : ℝ) / n ≤ C := hC (Set.mem_range_self n)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ idealBall K n, (1 : ℝ) := Finset.sum_le_sum fun I _ => hξ I
    _ = ((idealBall K n).card : ℝ) := by simp
    _ ≤ max C 0 * (n : ℝ) := (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mp
      (hc.trans (le_max_left _ _))

private theorem sq_mul_smRatio (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) :
    (N : ℂ) ^ 2 * smRatio ξ N = ∑ i ∈ Finset.range N, qDirSum ξ i := by
  rw [smRatio_eq_partial]
  by_cases hN : N = 0
  · simp [hN]
  · exact mul_div_cancel₀ _ (by positivity)

private theorem smRatio_scaled_sub {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖qDirSum ξ n‖ ≤ C * n) {m n : ℕ} (hmn : m ≤ n) :
    ‖(n : ℂ) ^ 2 * smRatio ξ n - (m : ℂ) ^ 2 * smRatio ξ m‖ ≤
      C * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
  rw [sq_mul_smRatio, sq_mul_smRatio, ← Finset.sum_Ico_eq_sub _ hmn]
  calc
    _ ≤ ∑ i ∈ Finset.Ico m n, ‖qDirSum ξ i‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.Ico m n, C * (n : ℝ) := by
      refine Finset.sum_le_sum fun i hi => (hb i).trans ?_
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.mem_Ico.mp hi).2.le) hC
    _ = ((n : ℝ) - m) * (C * n) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmn]
    _ ≤ C * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
      have hn : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith only [mul_nonneg (sub_nonneg.mpr hn) (mul_nonneg hC (Nat.cast_nonneg m))]

private theorem smRatio_norm_bound {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖qDirSum ξ n‖ ≤ C * n) (n : ℕ) : ‖smRatio ξ n‖ ≤ C := by
  by_cases hn : n = 0
  · simpa [hn, smRatio] using hC
  have h := smRatio_scaled_sub hC hb (Nat.zero_le n)
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, sub_zero, norm_mul, norm_pow, Complex.norm_natCast] at h
  rw [mul_comm C] at h
  exact le_of_mul_le_mul_left h (by positivity)

private theorem smRatio_variation {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖qDirSum ξ n‖ ≤ C * n) {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n) :
    ‖smRatio ξ n - smRatio ξ m‖ ≤ 2 * C * (1 - ((m : ℝ) / n) ^ 2) := by
  have hs : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
  have hnorm : ‖(n : ℂ) ^ 2 - (m : ℂ) ^ 2‖ = (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
    rw [← Complex.ofReal_natCast n, ← Complex.ofReal_natCast m, ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hs)]
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) ^ 2 by positivity)
  calc
    _ = ‖(n : ℂ) ^ 2 * (smRatio ξ n - smRatio ξ m)‖ := by
      rw [norm_mul, norm_pow, Complex.norm_natCast]
    _ = ‖((n : ℂ) ^ 2 * smRatio ξ n - (m : ℂ) ^ 2 * smRatio ξ m) -
        ((n : ℂ) ^ 2 - (m : ℂ) ^ 2) * smRatio ξ m‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ ≤ C * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) + ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) * C := by
      rw [norm_mul, hnorm]
      exact add_le_add (smRatio_scaled_sub hC hb hmn)
        (mul_le_mul_of_nonneg_left (smRatio_norm_bound hC hb _) (sub_nonneg.mpr hs))
    _ = _ := by field_simp; ring

/-- The multiples of a fixed index by perfect powers have relative gaps
tending to zero. -/
private theorem dilation_grid {d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m) :
    ∃ k : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ k n ^ d * m ≤ n) ∧
      Tendsto (fun n : ℕ => ((k n ^ d * m : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let t (n : ℕ) : ℝ := ((n : ℝ) / m) ^ (d : ℝ)⁻¹
  let k (n : ℕ) := ⌊t n⌋₊
  have ht : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hd')).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const hm')
  have hp (n : ℕ) : t n ^ d = (n : ℝ) / m :=
    Real.rpow_inv_natCast_pow (by positivity) hd.ne'
  refine ⟨k, ?_, ?_⟩
  · filter_upwards [(tendsto_nat_floor_atTop.comp ht).eventually (eventually_ge_atTop 1)]
      with n hn
    refine ⟨hn, ?_⟩
    have hk : (k n : ℝ) ≤ t n := Nat.floor_le (by unfold t; positivity)
    have hk' := pow_le_pow_left₀ (Nat.cast_nonneg _) hk d
    rw [hp] at hk'
    exact_mod_cast (le_div_iff₀ hm').mp hk'
  · have h : Tendsto (fun n => ((k n : ℝ) / t n) ^ d) atTop (𝓝 1) := by
      simpa only [Function.comp_def, one_pow] using
        ((tendsto_nat_floor_div_atTop (R := ℝ)).comp ht).pow d
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_pow, hp, Nat.cast_mul, Nat.cast_pow]
    field_simp

private theorem smRatio_dilate (hd : DilationBound ξ δ D) {N k : ℕ}
    (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ‖smRatio ξ (k ^ deg K * N) - smRatio ξ N‖ ≤ D * (N : ℝ) ^ (-δ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
  have he : smRatio ξ (k ^ deg K * N) - smRatio ξ N =
      (smCount ξ (k ^ deg K * N) - (k : ℂ) ^ deg K * smCount ξ N) /
        ((k : ℂ) ^ deg K * N) := by
    rw [smRatio, smRatio, Nat.cast_mul, Nat.cast_pow]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    field_simp
  rw [he, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (hd N k hN hk).trans_eq ?_
  rw [Real.rpow_sub hn, Real.rpow_one, Real.rpow_neg hn.le]
  ring

private theorem smRatio_limit_bound {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖qDirSum ξ n‖ ≤ C * n) (hd : DilationBound ξ δ D)
    {b : ℂ} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (ht : Tendsto (smRatio ξ ∘ φ) atTop (𝓝 b)) {m : ℕ} (hm : 1 ≤ m) :
    ‖smRatio ξ m - b‖ ≤ D * (m : ℝ) ^ (-δ) := by
  obtain ⟨k, hk, hl⟩ := dilation_grid (deg_pos K) hm
  have hl' : Tendsto (fun n : ℕ =>
      2 * C * (1 - (((k n ^ deg K * m : ℕ) : ℝ) / n) ^ 2) + D * (m : ℝ) ^ (-δ))
      atTop (𝓝 (D * (m : ℝ) ^ (-δ))) := by
    simpa only [one_pow, sub_self, mul_zero, zero_add] using
      (((hl.pow 2).const_sub 1).const_mul (2 * C)).add_const (D * (m : ℝ) ^ (-δ))
  rw [norm_sub_rev]
  apply le_of_tendsto_of_tendsto (ht.sub_const (smRatio ξ m)).norm (hl'.comp hφ)
  filter_upwards [hφ.eventually hk, hφ.eventually (eventually_gt_atTop 0)] with n hkn hn
  let j := k (φ n) ^ deg K * m
  calc
    _ = ‖(smRatio ξ (φ n) - smRatio ξ j) + (smRatio ξ j - smRatio ξ m)‖ := by
      rw [sub_add_sub_cancel, Function.comp_apply]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add (smRatio_variation hC hb hkn.2 hn) (smRatio_dilate hd hm hkn.1)

/-- A bound at all positive integral dilates already determines a unique
main term, with no increase of the error constant. -/
theorem sm_limit {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1) {δ D : ℝ}
    (hδ : 0 < δ) (_hD : 1 ≤ D) (hd : DilationBound ξ δ D) :
    ∃ b : ℂ, SmError ξ δ D b ∧ Tendsto (smRatio ξ) atTop (𝓝 b) := by
  obtain ⟨C, hC, hb⟩ := partial_linear_bound hξ
  have hmem (n : ℕ) : smRatio ξ n ∈ Metric.closedBall (0 : ℂ) C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact smRatio_norm_bound hC hb n
  obtain ⟨b, _, φ, hφ, ht⟩ := (isCompact_closedBall (0 : ℂ) C).tendsto_subseq hmem
  have h (m : ℕ) (hm : 1 ≤ m) : ‖smRatio ξ m - b‖ ≤ D * (m : ℝ) ^ (-δ) :=
    smRatio_limit_bound hC hb hd hφ.tendsto_atTop ht hm
  refine ⟨b, ?_, ?_⟩
  · intro N hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    have he : smCount ξ N - (N : ℂ) * b = (N : ℂ) * (smRatio ξ N - b) := by
      rw [smRatio, mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))]
    rw [he, norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (h N hN) hn.le).trans_eq ?_
    rw [Real.rpow_sub hn, Real.rpow_one, Real.rpow_neg hn.le]
    ring
  · have he : Tendsto (fun n : ℕ => D * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul D
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' _ _ he
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · exact (eventually_ge_atTop 1).mono fun n hn => h n hn

/-- The triangular average of a function with linear growth has half
its leading coefficient. Bound the normalized errors by their Cesaro means. -/
private theorem triangular_mean {u : ℕ → ℝ} {r : ℝ} (hu0 : u 0 = 0)
    (hu : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 r)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, u n) / (N : ℝ) ^ 2) atTop (𝓝 (r / 2)) := by
  let e (n : ℕ) := u n / n - r
  have he : Tendsto (fun n => ‖e n‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hu.sub_const r).norm
  have haux (n : ℕ) : u n - (n : ℝ) * r = (n : ℝ) * e n := by
    by_cases hn : n = 0
    · simp [hn, hu0]
    · unfold e
      rw [mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
  have herr : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, (u n - (n : ℝ) * r)) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he.cesaro
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [sub_zero, norm_div, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg N)]
    calc
      _ ≤ (∑ n ∈ Finset.range N, (N : ℝ) * ‖e n‖) / (N : ℝ) ^ 2 := by
        refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (sq_nonneg _)
        refine Finset.sum_le_sum fun n hn => ?_
        rw [haux, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hn).le)
          (norm_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; field_simp
  have hmain : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, (n : ℝ) * r) / (N : ℝ) ^ 2) atTop (𝓝 (r / 2)) := by
    have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun n : ℕ => (1 - (n : ℝ)⁻¹) * (r / 2)) atTop (𝓝 (r / 2)) := by
      simpa only [sub_zero, one_mul] using (hi.const_sub 1).mul_const (r / 2)
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hs : (∑ i ∈ Finset.range N, (i : ℝ)) * 2 = (N : ℝ) * (N - 1 : ℝ) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two N)
      simpa only [Nat.cast_mul, Nat.cast_sub hN, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_one] using h
    have hs' := (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr hs
    rw [← Finset.sum_mul, hs']
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    field_simp
  have h := herr.add hmain
  rw [zero_add] at h
  exact h.congr (fun N => by rw [Finset.sum_sub_distrib, ← add_div, sub_add_cancel])

theorem sm_limit_idealOne (K : Type) [Field K] [NumberField K] :
    Tendsto (smRatio (idealOne K)) atTop (𝓝 ((dedekindZeta_residue K : ℂ) / 2)) := by
  have h := triangular_mean (u := fun n => ((idealBall K n).card : ℝ))
    (by simp [ball_zero]) (tendsto_card_idealBall_div K)
  rw [show smRatio (idealOne K) = _ from funext (smRatio_eq_partial (idealOne K))]
  simpa only [smRatio_eq_partial, qDirSum_idealOne, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat] using h.ofReal

/-- An additional twisted dilation with nontrivial multiplier forces the
limit of the normalized means to vanish. -/
theorem sm_limit_zero_of_twist {b z : ℂ} {m : ℕ} {E : ℝ}
    (ht : Tendsto (smRatio ξ) atTop (𝓝 b)) (hm : 1 ≤ m)
    (hz : z ≠ 1) (hδ : 0 < δ)
    (h : ∀ N : ℕ, 1 ≤ N →
      ‖smCount ξ (m * N) - (m : ℂ) * z * smCount ξ N‖ ≤ E * (N : ℝ) ^ (1 - δ)) :
    b = 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hs : Tendsto (fun n : ℕ => m * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id
  have he : Tendsto (fun n : ℕ => E * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul E
  have hlim : ‖(m : ℂ) * b - (m : ℂ) * z * b‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto
      (((ht.comp hs).const_mul (m : ℂ)).sub (ht.const_mul ((m : ℂ) * z))).norm he
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    have hid : (m : ℂ) * smRatio ξ (m * N) - (m : ℂ) * z * smRatio ξ N =
        (smCount ξ (m * N) - (m : ℂ) * z * smCount ξ N) / (N : ℂ) := by
      rw [smRatio, smRatio, Nat.cast_mul]
      field_simp
    rw [Function.comp_apply, hid, norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ hn).mpr
    refine (h N hN).trans_eq ?_
    rw [Real.rpow_sub hn, Real.rpow_one, Real.rpow_neg hn.le]
    ring
  have heq := sub_eq_zero.mp (norm_le_zero_iff.mp hlim)
  rw [mul_assoc] at heq
  have hb := mul_left_cancel₀ hm0 heq
  by_contra hb'
  exact hz (mul_right_cancel₀ hb' (hb.symm.trans (one_mul b).symm))

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LatticePure (Apache-2.0). -/

open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

private lemma pure_regular_lower {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ v, 2 * r ≤ ‖x v‖ := by
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image Finset.univ (fun v => ‖x v‖) Finset.univ_nonempty
  have hpos := norm_pos_iff.mpr (hx v)
  refine ⟨‖x v‖ / 2, by positivity, fun w => ?_⟩
  linarith only [hv w (Finset.mem_univ w)]

lemma GoodMode.continuousAt {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (x : Arch K) (hx : ∀ v, x v ≠ 0) : ContinuousAt ψ x := by
  obtain ⟨r, hr, hx'⟩ := pure_regular_lower hx
  have hL : 0 < L := zero_lt_one.trans_le hψ.one_le
  refine Metric.continuousAt_iff.mpr fun ε hε => ⟨min r (ε*r/L), by positivity, ?_⟩
  intro y hy
  rw [dist_eq_norm] at hy ⊢
  obtain ⟨hy₁, hy₂⟩ := lt_min_iff.mp hy
  have hy' : ∀ v, r ≤ ‖y v‖ := by
    intro v
    have hd : ‖y v - x v‖ ≤ ‖y - x‖ := norm_le_pi_norm (y-x) v
    have hm := norm_sub_norm_le (x v) (y v)
    rw [norm_sub_rev] at hm
    linarith only [hy₁, hx' v, hd, hm]
  refine (hψ.lip y x r hr hy' (fun v => by linarith only [hx' v, hr])).trans_lt ?_
  rw [div_lt_iff₀ hr, mul_comm L]
  exact (lt_div_iff₀ hL).mp hy₂

variable [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)]

/-- A grid comparison for an arbitrary sublattice generated by one element.
The mode at the generator gives the twist in the second term. -/
private theorem pure_grid_compare {δ C : ℝ} {k : ℕ} (hg : GridBound K δ C k)
    {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (ξ : Ideal (𝓞 K) →*₀ ℂ) (hξ : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x))
    {a : 𝓞 K} (ha : a ≠ 0) (rep : QMod a → 𝓞 K) (hrep : ∀ u, qModMk a (rep u) = u)
    {r H : ℝ} (hr : 0 < r) (hH : 1 ≤ H)
    (hreg : ∀ v, r ≤ ‖emb a v‖ ∧ ‖emb a v‖ ≤ H*r) (ht : ∀ u, ht (rep u) ≤ H*r)
    (N : ℕ) (hN : 1 ≤ N) :
    ‖smCount ξ (nrm a * N) - (nrm a : ℂ) * ψ (emb a) * smCount ξ N‖ ≤
      (nrm a : ℝ) * (C * L * H ^ k) * (N : ℝ) ^ (1-δ) := by
  have hna : 0 < nrm a := Nat.pos_of_ne_zero (mt nrm_eq_zero.mp ha)
  have hbig : 1 ≤ nrm a * N := Nat.mul_pos hna hN
  have hc := norm_finsum_sub_nrm_mul_le ha rep hrep (smWeight ψ (nrm a * N))
    (smWeight_finite hψ hbig) (fun u => hg hψ hr hH hreg (ht u) N hN)
  rw [sm_orbit_pure hψ hbig ξ hξ, sm_orbit_mul hψ hN ha ξ hξ, ← mul_assoc, ← mul_assoc] at hc
  exact hc

/-- Positive rational integer dilations scale every embedding by the same
amount, leaving the mode unchanged. -/
private theorem pure_dilation {δ C : ℝ} {k : ℕ} (hg : GridBound K δ C k)
    {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (ξ : Ideal (𝓞 K) →*₀ ℂ) (hξ : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x)) :
    DilationBound ξ δ (C*L) := by
  intro N m hN hm
  have ha : (m : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hr : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : emb (m : 𝓞 K) = (m : ℝ) • emb (1 : 𝓞 K) := by
    funext v
    simp [emb, Complex.real_smul]
  have hmode : ψ (emb (m : 𝓞 K)) = 1 := by
    rw [he, hψ.scale _ (emb_ne_zero one_ne_zero) _ hr, ← hξ _ one_ne_zero,
      show spanI (1 : 𝓞 K) = 1 by simp [spanI, Ideal.one_eq_top], map_one]
  have hreg (v : InfinitePlace K) :
      (m : ℝ) ≤ ‖emb (m : 𝓞 K) v‖ ∧ ‖emb (m : 𝓞 K) v‖ ≤ 1 * (m : ℝ) := by
    simp [emb]
  have hc := pure_grid_compare hg hψ ξ hξ ha (qRepNat K hm) (qModMk_qRepNat K hm)
    hr le_rfl hreg (fun u => by rw [one_mul]; exact ht_qRepNat_le K hm u) N hN
  simpa only [hmode, mul_one, one_pow, nrm_natCast, Nat.cast_pow] using hc

/-- Integral dilations give a limit. Comparing with a fixed sublattice
whose generator has nontrivial mode forces this limit to vanish. -/
theorem pure_sm_error {δ C : ℝ} {k : ℕ} (hδ : 0 < δ) (hC : 1 ≤ C) (hg : GridBound K δ C k)
    {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (ξ : Ideal (𝓞 K) →*₀ ℂ) (hξ : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x)) :
    ∃ b : ℂ, SmError ξ δ (C*L) b ∧ Tendsto (smRatio ξ) atTop (𝓝 b) ∧
      (¬ TrivialMode ψ → b = 0) := by
  have hnorm (I : Ideal (𝓞 K)) : ‖ξ I‖ ≤ 1 := by
    by_cases hI : I = 0
    · rw [hI, map_zero, norm_zero]
      exact zero_le_one
    have hi := gen_ne_zero hI
    rw [← spanI_gen I, hξ _ hi, hψ.norm _ (emb_ne_zero hi)]
  obtain ⟨b, hb, ht⟩ := sm_limit hnorm hδ (one_le_mul_of_one_le_of_one_le hC hψ.one_le)
    (pure_dilation hg hψ ξ hξ)
  refine ⟨b, hb, ht, ?_⟩
  intro hnt
  unfold TrivialMode at hnt
  push Not at hnt
  obtain ⟨a, ha, hmode⟩ := exists_nontrivial_emb hψ.scale hψ.continuousAt hnt
  obtain ⟨r, hr, hlo⟩ := pure_regular_lower (emb_ne_zero ha)
  let H := max 1 (max ‖emb a‖ (nrm a : ℝ) / r)
  have hH : 1 ≤ H := le_max_left _ _
  have hu : max ‖emb a‖ (nrm a : ℝ) ≤ H*r := (div_le_iff₀ hr).mp (le_max_right _ _)
  have hreg (v : InfinitePlace K) : r ≤ ‖emb a v‖ ∧ ‖emb a v‖ ≤ H*r :=
    ⟨by linarith only [hr, hlo v], (norm_le_pi_norm (emb a) v).trans ((le_max_left _ _).trans hu)⟩
  have hrep (u : QMod a) : CMGold.ht (qRep ha u) ≤ H*r :=
    (ht_qRep_le ha u).trans ((le_max_right _ _).trans hu)
  have hm : 1 ≤ nrm a := Nat.pos_of_ne_zero (mt nrm_eq_zero.mp ha)
  exact sm_limit_zero_of_twist ht hm hmode hδ
    (pure_grid_compare hg hψ ξ hξ ha (qRep ha) (qModMk_qRep ha) hr hH hreg hrep)

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LatticeCancel (Apache-2.0). -/

open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

private lemma goodMode_const_one (K : Type) [Field K] [NumberField K] :
    GoodMode (fun _ : Arch K => (1 : ℂ)) 1 where
  one_le := le_rfl
  norm _ _ := norm_one
  mul _ _ := (one_mul _).symm
  scale _ _ _ _ := rfl
  lip x y r hr _ _ := by
    rw [sub_self, norm_zero]
    positivity

/-- A principal finite character imposes no constraint on units. Hence its
angular factor alone already defines an ideal character at level one. -/
private lemma pure_ideal_of_principal [IsPrincipalIdealRing (𝓞 K)] {d : 𝓞 K}
    {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (hξ : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval (1 : QChar d) x * ψ (emb x)) :
    ∃ η : Ideal (𝓞 K) →*₀ ℂ, ∀ x : 𝓞 K, x ≠ 0 → η (spanI x) = ψ (emb x) := by
  have hu (u : (𝓞 K)ˣ) :
      qCharEval (1 : QChar (1 : 𝓞 K)) (u : 𝓞 K) * ψ (emb (u : 𝓞 K)) = 1 := by
    have h := hξ u u.ne_zero
    have hs : spanI (u : 𝓞 K) = 1 := by
      rw [spanI, Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.one_eq_top]
    rw [hs, map_one, qCharEval_one_apply, ite_eq_left (qIsCoprime_unit d u)] at h
    rw [qCharEval_one_apply, ite_eq_left (qIsCoprime_unit 1 u)]
    exact h.symm
  obtain ⟨η, _, hη⟩ := exists_charIdeal one_ne_zero 1 ψ hψ.norm hψ.mul hu
  refine ⟨η, fun x hx => ?_⟩
  rw [hη x hx, qCharEval_one_apply, ite_eq_left isCoprime_one_right, one_mul]

variable [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)]

/-- The finite residue average kills nonprincipal characters. In the principal
case the remaining average is controlled by the pure angular estimate. -/
theorem lattice_cancel {δ C : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hC : 1 ≤ C) (hg : GridBound K δ C k) :
    SmoothLatticeBound K δ (2*C) k := by
  constructor
  · have hξ (x : 𝓞 K) (hx : x ≠ 0) : idealOne K (spanI x) = 1 :=
      idealOne_apply (mt spanI_eq_zero.mp hx)
    obtain ⟨b, hmain, ht, _⟩ := pure_sm_error hδ hC hg (goodMode_const_one K) (idealOne K) hξ
    rw [tendsto_nhds_unique ht (sm_limit_idealOne K), mul_one] at hmain
    intro N hN
    exact (hmain N hN).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  intro d hd χ ψ L hψ hmode ξ _ hξ N hN
  have hn : 1 ≤ (nrm d : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hd))
  have hL := hψ.one_le
  let E := C * L * (nrm d : ℝ) ^ k * (N : ℝ) ^ (1-δ)
  have hshift (t : 𝓞 K) (ht : ht t ≤ (nrm d : ℝ)) :
      ∑ᶠ y, ‖smWeight ψ N (y+t) - smWeight ψ N y‖ ≤ E := by
    have hreg (v : InfinitePlace K) :
        1 ≤ ‖emb (1 : 𝓞 K) v‖ ∧ ‖emb (1 : 𝓞 K) v‖ ≤ (nrm d : ℝ) * 1 := by
      simpa only [emb_one, Pi.one_apply, norm_one, mul_one] using And.intro le_rfl hn
    simpa only [show nrm (1 : 𝓞 K) = 1 by simp [nrm], one_mul, E] using
      hg hψ zero_lt_one hn hreg (t := t) (by rwa [mul_one]) N hN
  rw [mul_zero, sub_zero, ← sm_orbit hψ hN hd χ ξ hξ,
    show 2*C*L*(nrm d : ℝ)^k*(N : ℝ)^(1-δ) = E + E by unfold E; ring]
  have hf := smWeight_finite hψ hN
  by_cases hχ : χ = 1
  · subst χ
    obtain ⟨η, hη⟩ := pure_ideal_of_principal hψ ξ hξ
    obtain ⟨b, hb, _, hz⟩ := pure_sm_error hδ hC hg hψ η hη
    have hp := hb N hN
    rw [hz (hmode.resolve_left (fun h => h rfl)), mul_zero, sub_zero] at hp
    refine (norm_finsum_qCharEval_mul_le_add hd 1 _ hf hshift).trans ?_
    rw [sm_orbit_pure hψ hN η hη]
    have hpow : C * L ≤ C * L * (nrm d : ℝ) ^ k :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn)
    exact add_le_add (hp.trans (mul_le_mul_of_nonneg_right hpow (by positivity))) le_rfl
  · exact (norm_finsum_qCharEval_mul_le hd hχ _ hf hshift).trans
      (le_add_of_nonneg_right (by unfold E; positivity))

/-- The triangular and sharp counts obey the same uniform bound in the
finite level and the angular complexity, with half the saving exponent. -/
theorem lattice_bound_of_grid {δ C : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hC : 1 ≤ C) (hg : GridBound K δ C k) :
    ∃ E : ℝ, 1 ≤ E ∧ LatticeBound K (δ/2) E k := by
  obtain ⟨hmain, hcancel⟩ := lattice_cancel hδ hC hg
  have h2C : 1 ≤ 2*C := by linarith
  obtain ⟨E, hE, hcount, hsharp⟩ := desmooth K hδ hδ' h2C hmain
  refine ⟨E*(2*C), one_le_mul_of_one_le_of_one_le hE h2C, ?_, ?_⟩
  · intro N hN
    exact (hcount N hN).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) h2C) (by positivity))
  intro d hd χ ψ L hψ hmode ξ hnorm hξ
  have hn : 1 ≤ (nrm d : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hd))
  have hD := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h2C hψ.one_le) (one_le_pow₀ (n := k) hn)
  simpa only [mul_assoc] using
    hsharp ξ hnorm _ hD (hcancel hd hψ hmode ξ hnorm hξ)

omit [IsTotallyComplex K] in
/-- In a principal ideal ring the value on a generator determines the value
on the ideal. Thus the finite real modes satisfy the same estimate. -/
theorem LatticeBound.ray {δ C : ℝ} {k : ℕ} (hl : LatticeBound K δ C k) :
    RayBound K δ C k := by
  intro d hd χ hχ _ ξ hξ
  have hnorm (I : Ideal (𝓞 K)) : ‖ξ I‖ ≤ 1 := by
    by_cases hI : I = 0
    · rw [hI, map_zero, norm_zero]
      exact zero_le_one
    rw [← spanI_gen I, hξ _ (gen_ne_zero hI)]
    exact norm_qCharEval_le_one hd χ _
  have h := hl.2 hd (goodMode_const_one K) (Or.inl hχ) ξ hnorm
    (fun x hx => by rw [hξ _ hx, mul_one])
  rwa [mul_one] at h

end CMGold
end

end
