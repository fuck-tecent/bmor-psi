import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2.QGold2Shared
import Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2.QGold2SectorSW

/-!
# Box Siegel-Walfisz Theorem (`box_siegel_walfisz : BoxSiegelWalfiszProp`)

We deduce the uniform Box Siegel-Walfisz estimate on arbitrary sub-rectangles
`rectBox u1 u2 v1 v2 ⊆ primeBox z` from the Hyperbolic Sector Siegel-Walfisz Theorem
(`qgold_sector_sw` in `QGold2SectorSW.lean`) by:
1. Tiling `(Nlo, Nhi] × [-1, 2)` into an `R × R` grid of hyperbolic cells with
   `R = ⌈(log (qnorm z))^(B + 2)⌉₊`.
2. Bounding Euclidean coordinate oscillation inside each cell by `δ_box = 1100 * √N / R`.
3. Identifying the hyperbolic areas `L_int`, `L_ext` of the interior/exterior cell sets
   with `(2 * log phi / √8)⁻¹ * (u2 - u1 + 1) * (v2 - v1 + 1) + O(N / R)` by scaling
   by `M → ∞` and applying `card_sector_congruence_approx` at `d = 1`.
4. Summing `qgold_sector_sw` over the `≤ R^2` cells to conclude `box_siegel_walfisz`.
-/

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter Topology

/- Adapted for ℤ[√2] from AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5SiegelWalfisz
   by zc635, goldbach-proofs commit af7eef370. -/
namespace QGold2Mitsui

noncomputable section

/-! ### Section 1: Scaled Box Geometry and Hyperbolic Coordinates -/

/-- Inverse hyperbolic coordinate map `(r, θ) ↦ (u, v)` on `r ≥ 0`. -/
def hypEmb1 (r θ : ℝ) : ℝ := Real.sqrt r * phi ^ (2 * θ)
def hypEmb2 (r θ : ℝ) : ℝ := Real.sqrt r * phi ^ (-(2 * θ))
def hypU (r θ : ℝ) : ℝ := (phi * hypEmb2 r θ - phiBar * hypEmb1 r θ) / Real.sqrt 8
def hypV (r θ : ℝ) : ℝ := (hypEmb1 r θ - hypEmb2 r θ) / Real.sqrt 8

lemma hypEmb_of_isTP {x : QGold} (htp : IsTP x) {M : ℕ} (hM : 1 ≤ M) :
    hypEmb1 ((qnorm x : ℝ) / (M : ℝ) ^ 2) (theta x) = emb1 x / (M : ℝ) ∧
    hypEmb2 ((qnorm x : ℝ) / (M : ℝ) ^ 2) (theta x) = emb2 x / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h1 : 0 < emb1 x := htp.emb1_pos
  have h2 : 0 < emb2 x := htp.emb2_pos
  have hprod : emb1 x * emb2 x = (qnorm x : ℝ) := htp.norm_eq_qnorm.symm
  have hrat : emb1 x / emb2 x = phi ^ (4 * theta x) := emb1_div_emb2_eq_phi_rpow htp
  have hsqrt : Real.sqrt ((qnorm x : ℝ) / (M : ℝ) ^ 2) = Real.sqrt (qnorm x : ℝ) / (M : ℝ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hMpos.le]
  have he1 : Real.sqrt (qnorm x : ℝ) * phi ^ (2 * theta x) = emb1 x := by
    have hsq : (Real.sqrt (qnorm x : ℝ) * phi ^ (2 * theta x)) ^ 2 = (emb1 x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Real.rpow_natCast (phi ^ (2 * theta x)) 2,
        ← Real.rpow_mul phi_pos.le, show 2 * theta x * ((2 : ℕ) : ℝ) = 4 * theta x by push_cast; ring,
        ← hrat, ← hprod]
      field_simp [h2.ne']
    have hnn : 0 ≤ Real.sqrt (qnorm x : ℝ) * phi ^ (2 * theta x) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg phi_pos.le _)
    nlinarith only [hsq, hnn, h1]
  have he2 : Real.sqrt (qnorm x : ℝ) * phi ^ (-(2 * theta x)) = emb2 x := by
    have hsq : (Real.sqrt (qnorm x : ℝ) * phi ^ (-(2 * theta x))) ^ 2 = (emb2 x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Real.rpow_natCast (phi ^ (-(2 * theta x))) 2,
        ← Real.rpow_mul phi_pos.le, show -(2 * theta x) * ((2 : ℕ) : ℝ) = -(4 * theta x) by push_cast; ring,
        Real.rpow_neg phi_pos.le, ← hrat, inv_div, ← hprod]
      field_simp [h1.ne']
    have hnn : 0 ≤ Real.sqrt (qnorm x : ℝ) * phi ^ (-(2 * theta x)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg phi_pos.le _)
    nlinarith only [hsq, hnn, h2]
  constructor
  · dsimp only [hypEmb1]; rw [hsqrt, div_mul_eq_mul_div, he1]
  · dsimp only [hypEmb2]; rw [hsqrt, div_mul_eq_mul_div, he2]

lemma hypUV_of_isTP {x : QGold} (htp : IsTP x) {M : ℕ} (hM : 1 ≤ M) :
    hypU ((qnorm x : ℝ) / (M : ℝ) ^ 2) (theta x) = (x.re : ℝ) / (M : ℝ) ∧
    hypV ((qnorm x : ℝ) / (M : ℝ) ^ 2) (theta x) = (x.im : ℝ) / (M : ℝ) := by
  obtain ⟨he1, he2⟩ := hypEmb_of_isTP htp hM
  constructor
  · dsimp only [hypU]; rw [he1, he2, re_eq_emb_comb]; ring
  · dsimp only [hypV]; rw [he1, he2, im_eq_emb_sub]; ring

/-- Elementary Lipschitz bound for `phi ^ t` on `[-4, 4]`. -/
private lemma abs_phi_rpow_sub_le {a b : ℝ} (ha1 : -4 ≤ a) (ha2 : a ≤ 4) (hb1 : -4 ≤ b) (hb2 : b ≤ 4) :
    |phi ^ a - phi ^ b| ≤ 40 * |a - b| := by
  have hlog_le : Real.log phi ≤ 1 := by
    have h1 : phi ≤ Real.exp 1 := by
      unfold phi; linarith only [sqrt8_lt_three, Real.exp_one_gt_d9]
    have h2 := Real.log_le_log phi_pos h1; rwa [Real.log_exp] at h2
  have hphi4 : phi ^ (4 : ℝ) ≤ 40 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hφ : phi ≤ 5 / 2 := by unfold phi; linarith only [sqrt8_lt_three]
    have h1 : phi ^ 4 ≤ (5 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ phi_pos.le hφ 4
    norm_num at h1; linarith only [h1]
  have hphi_eq : ∀ t : ℝ, phi ^ t = Real.exp (t * Real.log phi) := fun t => by
    rw [Real.rpow_def_of_pos phi_pos, mul_comm]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ => phi ^ u) (phi ^ t * Real.log phi) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (u * Real.log phi))
        (Real.exp (t * Real.log phi) * (1 * Real.log phi)) t :=
      ((hasDerivAt_id t).mul_const (Real.log phi)).exp
    have hfn : (fun u : ℝ => phi ^ u) = (fun u : ℝ => Real.exp (u * Real.log phi)) := funext hphi_eq
    rw [hfn, hphi_eq t]
    simpa only [one_mul] using h1
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t : ℝ => phi ^ t)
    (s := Set.Icc (-4 : ℝ) 4)
    (fun t _ => (hderiv t).differentiableAt)
    (fun t ht => by
      rw [(hderiv t).deriv, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg phi_pos.le _) (Real.log_pos one_lt_phi).le)]
      have h1 : phi ^ t ≤ phi ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_lt_phi.le ht.2
      calc phi ^ t * Real.log phi ≤ 40 * 1 :=
            mul_le_mul (h1.trans hphi4) hlog_le (Real.log_pos one_lt_phi).le (by norm_num)
        _ = 40 := mul_one 40)
    (convex_Icc (-4 : ℝ) 4) ⟨hb1, hb2⟩ ⟨ha1, ha2⟩
  simpa only [Real.norm_eq_abs] using hlip

/-- Uniform Lipschitz bound for `hypU, hypV` on `[N / 250, N] × [-1, 2]`. -/
lemma hypUV_lipschitz {N : ℝ} (hN : 0 < N) {r1 r2 θ1 θ2 : ℝ}
    (hr1_lo : N / 250 ≤ r1) (_hr1_hi : r1 ≤ N) (hr2_lo : N / 250 ≤ r2) (hr2_hi : r2 ≤ N)
    (hθ1_lo : -1 ≤ θ1) (hθ1_hi : θ1 ≤ 2) (hθ2_lo : -1 ≤ θ2) (hθ2_hi : θ2 ≤ 2) :
    |hypU r1 θ1 - hypU r2 θ2| ≤ 400 / Real.sqrt N * |r1 - r2| + 100 * Real.sqrt N * |θ1 - θ2| ∧
    |hypV r1 θ1 - hypV r2 θ2| ≤ 400 / Real.sqrt N * |r1 - r2| + 100 * Real.sqrt N * |θ1 - θ2| := by
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hr1_pos : 0 < r1 := by linarith only [hr1_lo, hN]
  have hr2_pos : 0 < r2 := by linarith only [hr2_lo, hN]
  have hsq_r1_ge : Real.sqrt N / 16 ≤ Real.sqrt r1 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    have hsq : Real.sqrt N ^ 2 ≤ (16 * Real.sqrt r1) ^ 2 := by
      rw [Real.sq_sqrt hN.le, mul_pow, Real.sq_sqrt hr1_pos.le]
      have h16 : (16 : ℝ) ^ 2 = 256 := by norm_num
      linarith only [hr1_lo, h16, hN]
    nlinarith only [hsq, hsqN, Real.sqrt_nonneg r1]
  have hsq_r2_ge : Real.sqrt N / 16 ≤ Real.sqrt r2 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    have hsq : Real.sqrt N ^ 2 ≤ (16 * Real.sqrt r2) ^ 2 := by
      rw [Real.sq_sqrt hN.le, mul_pow, Real.sq_sqrt hr2_pos.le]
      have h16 : (16 : ℝ) ^ 2 = 256 := by norm_num
      linarith only [hr2_lo, h16, hN]
    nlinarith only [hsq, hsqN, Real.sqrt_nonneg r2]
  have hsq_r2_le : Real.sqrt r2 ≤ Real.sqrt N := Real.sqrt_le_sqrt hr2_hi
  have hsq_diff : |Real.sqrt r1 - Real.sqrt r2| ≤ 8 / Real.sqrt N * |r1 - r2| := by
    have hsum_pos : 0 < Real.sqrt r1 + Real.sqrt r2 := by positivity
    have hsum_ge : Real.sqrt N / 8 ≤ Real.sqrt r1 + Real.sqrt r2 := by linarith only [hsq_r1_ge, hsq_r2_ge]
    have hmul : (Real.sqrt r1 - Real.sqrt r2) * (Real.sqrt r1 + Real.sqrt r2) = r1 - r2 := by
      have h1 := Real.sq_sqrt hr1_pos.le; have h2 := Real.sq_sqrt hr2_pos.le; nlinarith only [h1, h2]
    have heq : |Real.sqrt r1 - Real.sqrt r2| = |r1 - r2| / (Real.sqrt r1 + Real.sqrt r2) := by
      rw [eq_div_iff hsum_pos.ne', ← abs_of_pos hsum_pos, ← abs_mul, hmul]
    rw [heq]
    calc |r1 - r2| / (Real.sqrt r1 + Real.sqrt r2)
        ≤ |r1 - r2| / (Real.sqrt N / 8) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsum_ge
      _ = 8 / Real.sqrt N * |r1 - r2| := by ring
  have hphi4 : phi ^ (4 : ℝ) ≤ 40 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hφ : phi ≤ 5 / 2 := by unfold phi; linarith only [sqrt8_lt_three]
    have h1 : phi ^ 4 ≤ (5 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ phi_pos.le hφ 4
    norm_num at h1; linarith only [h1]
  have hphi_e1 : phi ^ (2 * θ1) ≤ 40 :=
    (Real.rpow_le_rpow_of_exponent_le one_lt_phi.le (by linarith only [hθ1_hi])).trans hphi4
  have hphi_e2 : phi ^ (-(2 * θ1)) ≤ 40 :=
    (Real.rpow_le_rpow_of_exponent_le one_lt_phi.le (by linarith only [hθ1_lo])).trans hphi4
  have he1_diff : |hypEmb1 r1 θ1 - hypEmb1 r2 θ2| ≤
      320 / Real.sqrt N * |r1 - r2| + 80 * Real.sqrt N * |θ1 - θ2| := by
    dsimp only [hypEmb1]
    have hsplit : Real.sqrt r1 * phi ^ (2 * θ1) - Real.sqrt r2 * phi ^ (2 * θ2) =
        (Real.sqrt r1 - Real.sqrt r2) * phi ^ (2 * θ1) +
        Real.sqrt r2 * (phi ^ (2 * θ1) - phi ^ (2 * θ2)) := by ring
    rw [hsplit]
    have ht1 : |(Real.sqrt r1 - Real.sqrt r2) * phi ^ (2 * θ1)| ≤ 320 / Real.sqrt N * |r1 - r2| := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos phi_pos _)]
      calc |Real.sqrt r1 - Real.sqrt r2| * phi ^ (2 * θ1)
          ≤ (8 / Real.sqrt N * |r1 - r2|) * 40 := mul_le_mul hsq_diff hphi_e1 (Real.rpow_nonneg phi_pos.le _) (by positivity)
        _ = 320 / Real.sqrt N * |r1 - r2| := by ring
    have ht2 : |Real.sqrt r2 * (phi ^ (2 * θ1) - phi ^ (2 * θ2))| ≤ 80 * Real.sqrt N * |θ1 - θ2| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hlip := abs_phi_rpow_sub_le (a := 2 * θ1) (b := 2 * θ2)
        (by linarith only [hθ1_lo]) (by linarith only [hθ1_hi])
        (by linarith only [hθ2_lo]) (by linarith only [hθ2_hi])
      have h2t : |2 * θ1 - 2 * θ2| = 2 * |θ1 - θ2| := by
        rw [show 2 * θ1 - 2 * θ2 = 2 * (θ1 - θ2) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h2t] at hlip
      calc Real.sqrt r2 * |phi ^ (2 * θ1) - phi ^ (2 * θ2)|
          ≤ Real.sqrt N * (40 * (2 * |θ1 - θ2|)) := mul_le_mul hsq_r2_le hlip (abs_nonneg _) hsqN.le
        _ = 80 * Real.sqrt N * |θ1 - θ2| := by ring
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  have he2_diff : |hypEmb2 r1 θ1 - hypEmb2 r2 θ2| ≤
      320 / Real.sqrt N * |r1 - r2| + 80 * Real.sqrt N * |θ1 - θ2| := by
    dsimp only [hypEmb2]
    have hsplit : Real.sqrt r1 * phi ^ (-(2 * θ1)) - Real.sqrt r2 * phi ^ (-(2 * θ2)) =
        (Real.sqrt r1 - Real.sqrt r2) * phi ^ (-(2 * θ1)) +
        Real.sqrt r2 * (phi ^ (-(2 * θ1)) - phi ^ (-(2 * θ2))) := by ring
    rw [hsplit]
    have ht1 : |(Real.sqrt r1 - Real.sqrt r2) * phi ^ (-(2 * θ1))| ≤ 320 / Real.sqrt N * |r1 - r2| := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos phi_pos _)]
      calc |Real.sqrt r1 - Real.sqrt r2| * phi ^ (-(2 * θ1))
          ≤ (8 / Real.sqrt N * |r1 - r2|) * 40 := mul_le_mul hsq_diff hphi_e2 (Real.rpow_nonneg phi_pos.le _) (by positivity)
        _ = 320 / Real.sqrt N * |r1 - r2| := by ring
    have ht2 : |Real.sqrt r2 * (phi ^ (-(2 * θ1)) - phi ^ (-(2 * θ2)))| ≤ 80 * Real.sqrt N * |θ1 - θ2| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hlip := abs_phi_rpow_sub_le (a := -(2 * θ1)) (b := -(2 * θ2))
        (by linarith only [hθ1_hi]) (by linarith only [hθ1_lo])
        (by linarith only [hθ2_hi]) (by linarith only [hθ2_lo])
      have h2t : |-(2 * θ1) - -(2 * θ2)| = 2 * |θ1 - θ2| := by
        rw [show -(2 * θ1) - -(2 * θ2) = (-2) * (θ1 - θ2) by ring, abs_mul, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h2t] at hlip
      calc Real.sqrt r2 * |phi ^ (-(2 * θ1)) - phi ^ (-(2 * θ2))|
          ≤ Real.sqrt N * (40 * (2 * |θ1 - θ2|)) := mul_le_mul hsq_r2_le hlip (abs_nonneg _) hsqN.le
        _ = 80 * Real.sqrt N * |θ1 - θ2| := by ring
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  let B := 400 / Real.sqrt N * |r1 - r2| + 100 * Real.sqrt N * |θ1 - θ2|
  have hB : 0 ≤ B := by unfold B; positivity
  have hD : 320 / Real.sqrt N * |r1 - r2| + 80 * Real.sqrt N * |θ1 - θ2| ≤ B := by
    unfold B
    exact add_le_add (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) hsqN.le) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hsqN.le) (abs_nonneg _))
  have hD1 := he1_diff.trans hD
  have hD2 := he2_diff.trans hD
  constructor
  · dsimp only [hypU]
    rw [← sub_div, abs_div, abs_of_pos sqrt8_pos]
    rw [div_le_iff₀ sqrt8_pos]
    have hrew : phi * hypEmb2 r1 θ1 - phiBar * hypEmb1 r1 θ1 - (phi * hypEmb2 r2 θ2 - phiBar * hypEmb1 r2 θ2) =
        phi * (hypEmb2 r1 θ1 - hypEmb2 r2 θ2) - phiBar * (hypEmb1 r1 θ1 - hypEmb1 r2 θ2) := by ring
    rw [hrew]
    have h1 := abs_sub (phi * (hypEmb2 r1 θ1 - hypEmb2 r2 θ2)) (phiBar * (hypEmb1 r1 θ1 - hypEmb1 r2 θ2))
    rw [abs_mul, abs_mul, abs_of_pos phi_pos] at h1
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hD2 phi_pos.le
    have h3 := mul_le_mul_of_nonneg_left hD1 (abs_nonneg phiBar)
    rw [abs_of_neg phiBar_neg] at h3 ⊢
    calc
      _ ≤ phi * B + (-phiBar) * B := add_le_add h2 h3
      _ = B * Real.sqrt 8 := by rw [← phi_sub_phiBar]; ring
  · dsimp only [hypV]
    rw [← sub_div, abs_div, abs_of_pos sqrt8_pos]
    rw [div_le_iff₀ sqrt8_pos]
    have hrew : hypEmb1 r1 θ1 - hypEmb2 r1 θ1 - (hypEmb1 r2 θ2 - hypEmb2 r2 θ2) =
        (hypEmb1 r1 θ1 - hypEmb1 r2 θ2) - (hypEmb2 r1 θ1 - hypEmb2 r2 θ2) := by ring
    rw [hrew]
    have h1 := abs_sub (hypEmb1 r1 θ1 - hypEmb1 r2 θ2) (hypEmb2 r1 θ1 - hypEmb2 r2 θ2)
    refine h1.trans (le_trans (add_le_add hD1 hD2) ?_)
    change B + B ≤ B * Real.sqrt 8
    nlinarith only [hB, sqrt8_gt_two]

/-- Any point `x : QGold` whose scaled coordinates `x / M` lie inside `primeBox z` is totally positive
with `M^2 * (qnorm z / 100) ≤ qnorm x ≤ M^2 * (qnorm z / 2)` and `-1 ≤ theta x < 2`. -/
lemma scaled_primeBox_hyperbolic_bounds {z x : QGold} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    {M : ℕ} (hM : 1 ≤ M)
    (hx1 : (M : ℝ) * ((z.re / 3 - (boxHalfWidth z : ℤ) : ℤ) : ℝ) ≤ (x.re : ℝ))
    (hx2 : (x.re : ℝ) ≤ (M : ℝ) * ((z.re / 3 + (boxHalfWidth z : ℤ) : ℤ) : ℝ))
    (hy1 : (M : ℝ) * ((z.im / 3 - (boxHalfWidth z : ℤ) : ℤ) : ℝ) ≤ (x.im : ℝ))
    (hy2 : (x.im : ℝ) ≤ (M : ℝ) * ((z.im / 3 + (boxHalfWidth z : ℤ) : ℤ) : ℝ)) :
    IsTP x ∧
    (M : ℝ) ^ 2 * ((qnorm z : ℝ) / 100) ≤ (qnorm x : ℝ) ∧
    (qnorm x : ℝ) ≤ (M : ℝ) ^ 2 * ((qnorm z : ℝ) / 2) ∧
    -1 ≤ theta x ∧ theta x < 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set S : ℝ := Real.sqrt (qnorm z : ℝ)
  have hS100 : (100 : ℝ) ≤ S := by
    have h1 : (10000 : ℝ) ≤ (qnorm z : ℝ) := by exact_mod_cast hN
    have h2 : Real.sqrt (10000 : ℝ) ≤ S := Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (10000 : ℝ) = 100 := by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith only [h2, h3]
  have hSpos : 0 < S := by linarith only [hS100]
  obtain ⟨h2lo, h2hi, h1lo, h1hi⟩ := hz.emb_bounds
  have hL_le : (boxHalfWidth z : ℝ) ≤ S / 40 := Nat.floor_le (by positivity)
  have hdiv_a : |((z.re / 3 : ℤ) : ℝ) - (z.re : ℝ) / 3| ≤ 2/3 := by
    have hmod := Int.mul_ediv_add_emod z.re 3
    have hr0 : (0 : ℝ) ≤ ((z.re % 3 : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg z.re (by decide)
    have hr3 : ((z.re % 3 : ℤ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : z.re % 3 ≤ 2)
    have hreal : 3 * ((z.re / 3 : ℤ) : ℝ) + ((z.re % 3 : ℤ) : ℝ) = (z.re : ℝ) := by exact_mod_cast hmod
    rw [abs_le]; constructor <;> linarith only [hreal, hr0, hr3]
  have hdiv_b : |((z.im / 3 : ℤ) : ℝ) - (z.im : ℝ) / 3| ≤ 2/3 := by
    have hmod := Int.mul_ediv_add_emod z.im 3
    have hr0 : (0 : ℝ) ≤ ((z.im % 3 : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg z.im (by decide)
    have hr3 : ((z.im % 3 : ℤ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : z.im % 3 ≤ 2)
    have hreal : 3 * ((z.im / 3 : ℤ) : ℝ) + ((z.im % 3 : ℤ) : ℝ) = (z.im : ℝ) := by exact_mod_cast hmod
    rw [abs_le]; constructor <;> linarith only [hreal, hr0, hr3]
  have hda : |(x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3| ≤ S / 40 + 2/3 := by
    have ha1 : ((z.re / 3 : ℤ) : ℝ) - (boxHalfWidth z : ℝ) ≤ (x.re : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hMpos]; push_cast at hx1; linarith only [hx1]
    have ha2 : (x.re : ℝ) / (M : ℝ) ≤ ((z.re / 3 : ℤ) : ℝ) + (boxHalfWidth z : ℝ) := by
      rw [div_le_iff₀ hMpos]; push_cast at hx2; linarith only [hx2]
    have h1 : |(x.re : ℝ) / (M : ℝ) - ((z.re / 3 : ℤ) : ℝ)| ≤ (boxHalfWidth z : ℝ) := by
      rw [abs_le]; constructor <;> linarith only [ha1, ha2]
    calc |(x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3|
        = |((x.re : ℝ) / (M : ℝ) - ((z.re / 3 : ℤ) : ℝ)) + (((z.re / 3 : ℤ) : ℝ) - (z.re : ℝ) / 3)| := by ring_nf
      _ ≤ |(x.re : ℝ) / (M : ℝ) - ((z.re / 3 : ℤ) : ℝ)| + |((z.re / 3 : ℤ) : ℝ) - (z.re : ℝ) / 3| := abs_add_le _ _
      _ ≤ S / 40 + 2/3 := by linarith only [h1, hL_le, hdiv_a]
  have hdb : |(x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3| ≤ S / 40 + 2/3 := by
    have hb1 : ((z.im / 3 : ℤ) : ℝ) - (boxHalfWidth z : ℝ) ≤ (x.im : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hMpos]; push_cast at hy1; linarith only [hy1]
    have hb2 : (x.im : ℝ) / (M : ℝ) ≤ ((z.im / 3 : ℤ) : ℝ) + (boxHalfWidth z : ℝ) := by
      rw [div_le_iff₀ hMpos]; push_cast at hy2; linarith only [hy2]
    have h1 : |(x.im : ℝ) / (M : ℝ) - ((z.im / 3 : ℤ) : ℝ)| ≤ (boxHalfWidth z : ℝ) := by
      rw [abs_le]; constructor <;> linarith only [hb1, hb2]
    calc |(x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3|
        = |((x.im : ℝ) / (M : ℝ) - ((z.im / 3 : ℤ) : ℝ)) + (((z.im / 3 : ℤ) : ℝ) - (z.im : ℝ) / 3)| := by ring_nf
      _ ≤ |(x.im : ℝ) / (M : ℝ) - ((z.im / 3 : ℤ) : ℝ)| + |((z.im / 3 : ℤ) : ℝ) - (z.im : ℝ) / 3| := abs_add_le _ _
      _ ≤ S / 40 + 2/3 := by linarith only [h1, hL_le, hdiv_b]
  have hphi_lt : phi < 49 / 20 := by
    unfold phi
    have hsq5 : Real.sqrt 8 < 29 / 10 := by
      have : Real.sqrt 8 ^ 2 < (29 / 10 : ℝ) ^ 2 := by rw [sqrt8_sq]; norm_num
      nlinarith only [this, sqrt8_pos]
    linarith only [hsq5]
  have hphi2_lt : phi ^ 2 < 59 / 10 := by rw [phi_sq]; linarith only [hphi_lt]
  have hphiBar_abs : |phiBar| < 9 / 20 := by rw [abs_of_neg phiBar_neg]; linarith only [phi_add_phiBar, hphi_lt]
  have he1_diff : |emb1 x / (M : ℝ) - emb1 z / 3| ≤ (69 / 20 : ℝ) * (S / 40 + 2/3) := by
    have heq : emb1 x / (M : ℝ) - emb1 z / 3 =
        ((x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3) + ((x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3) * phi := by
      simp only [emb1]; ring
    rw [heq]
    calc |((x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3) + ((x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3) * phi|
        ≤ |(x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3| + |((x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3) * phi| := abs_add_le _ _
      _ = |(x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3| + |(x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3| * phi := by
          rw [abs_mul, abs_of_pos phi_pos]
      _ ≤ (S / 40 + 2/3) + (S / 40 + 2/3) * (49 / 20) := by
          nlinarith only [hda, hdb, hphi_lt, abs_nonneg ((x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3)]
      _ = (69 / 20) * (S / 40 + 2/3) := by ring
  have he2_diff : |emb2 x / (M : ℝ) - emb2 z / 3| ≤ (29 / 20 : ℝ) * (S / 40 + 2/3) := by
    have heq : emb2 x / (M : ℝ) - emb2 z / 3 =
        ((x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3) + ((x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3) * phiBar := by
      simp only [emb2]; ring
    rw [heq]
    calc |((x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3) + ((x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3) * phiBar|
        ≤ |(x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3| + |((x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3) * phiBar| := abs_add_le _ _
      _ = |(x.re : ℝ) / (M : ℝ) - (z.re : ℝ) / 3| + |(x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3| * |phiBar| := by
          rw [abs_mul]
      _ ≤ (S / 40 + 2/3) + (S / 40 + 2/3) * (9 / 20) := by
          nlinarith only [hda, hdb, hphiBar_abs, abs_nonneg ((x.im : ℝ) / (M : ℝ) - (z.im : ℝ) / 3), abs_nonneg phiBar]
      _ = (29 / 20) * (S / 40 + 2/3) := by ring
  rcases abs_le.mp he1_diff with ⟨h1a, h1b⟩
  rcases abs_le.mp he2_diff with ⟨h2a, h2b⟩
  have h2lo' : S / 6 < emb2 z := by
    have hdiv : S / 6 < S / phi ^ 2 :=
      div_lt_div_of_pos_left hSpos (pow_pos phi_pos 2) (by linarith only [hphi2_lt])
    linarith only [hdiv, h2lo]
  have h1hi' : emb1 z < (59 / 10 : ℝ) * S := by nlinarith only [h1hi, hphi2_lt, hSpos]
  have he1_lo : (1 / 5 : ℝ) * S ≤ emb1 x / (M : ℝ) := by linarith only [h1a, h1lo, hS100]
  have he1_hi : emb1 x / (M : ℝ) ≤ (21 / 10 : ℝ) * S := by linarith only [h1b, h1hi', hS100]
  have he2_lo : (1 / 200 : ℝ) * S ≤ emb2 x / (M : ℝ) := by linarith only [h2a, h2lo', hS100]
  have he2_hi : emb2 x / (M : ℝ) ≤ (2 / 5 : ℝ) * S := by linarith only [h2b, h2hi, hS100]
  have h1rel : (1 / 5 : ℝ) * emb1 z ≤ emb1 x / (M : ℝ) := by linarith only [h1a, h1lo, hS100]
  have h2rel : (1 / 20 : ℝ) * emb2 z ≤ emb2 x / (M : ℝ) := by linarith only [h2a, h2lo', hS100]
  have h1rel' : emb1 x / (M : ℝ) ≤ (1 / 2 : ℝ) * emb1 z := by linarith only [h1b, h1lo, hS100]
  have h2rel' : emb2 x / (M : ℝ) ≤ emb2 z := by linarith only [h2b, h2lo', hS100]
  have htp : IsTP x := by
    rw [isTP_iff_emb]
    exact ⟨by have : 0 < emb1 x / (M : ℝ) := by linarith only [he1_lo, hSpos]
              exact (div_pos_iff_of_pos_right hMpos).mp this,
           by have : 0 < emb2 x / (M : ℝ) := by linarith only [he2_lo, hSpos]
              exact (div_pos_iff_of_pos_right hMpos).mp this⟩
  have hprod_eq : (emb1 x / (M : ℝ)) * (emb2 x / (M : ℝ)) = (qnorm x : ℝ) / (M : ℝ) ^ 2 := by
    rw [div_mul_div_comm, ← sq, htp.norm_eq_qnorm.symm]
  have hqn_lo : (M : ℝ) ^ 2 * ((qnorm z : ℝ) / 100) ≤ (qnorm x : ℝ) := by
    have h1 : (qnorm z : ℝ) / 100 ≤ (qnorm x : ℝ) / (M : ℝ) ^ 2 := by
      rw [← hprod_eq, hz.isTP.norm_eq_qnorm]
      have h := mul_le_mul h1rel h2rel
        (mul_nonneg (by norm_num) hz.emb2_pos.le) (div_nonneg htp.emb1_pos.le hMpos.le)
      linarith only [h]
    have := (le_div_iff₀ (sq_pos_of_pos hMpos)).mp h1; linarith only [this]
  have hqn_hi : (qnorm x : ℝ) ≤ (M : ℝ) ^ 2 * ((qnorm z : ℝ) / 2) := by
    have h1 : (qnorm x : ℝ) / (M : ℝ) ^ 2 ≤ (qnorm z : ℝ) / 2 := by
      rw [← hprod_eq, hz.isTP.norm_eq_qnorm]
      have h := mul_le_mul h1rel' h2rel'
        (div_nonneg htp.emb2_pos.le hMpos.le) (mul_nonneg (by norm_num) hz.emb1_pos.le)
      linarith only [h]
    have := (div_le_iff₀ (sq_pos_of_pos hMpos)).mp h1; linarith only [this]
  have hlogphi : 0 < Real.log phi := Real.log_pos one_lt_phi
  have hphi4_gt : (25 : ℝ) < phi ^ 4 := by
    have h2 : (5 : ℝ) < phi ^ 2 := by rw [phi_sq]; unfold phi; linarith only [sqrt8_gt_two]
    have : phi ^ 4 = (phi ^ 2) ^ 2 := by ring
    rw [this]; nlinarith only [h2]
  have hphi8_gt : (625 : ℝ) < phi ^ 8 := by
    have : phi ^ 8 = (phi ^ 4) ^ 2 := by ring
    rw [this]; nlinarith only [hphi4_gt]
  have hrat_eq : emb1 x / emb2 x = (emb1 x / (M : ℝ)) / (emb2 x / (M : ℝ)) := by field_simp [hMpos.ne']
  have hth_lo : -1 ≤ theta x := by
    unfold theta
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.log phi)]
    have h1 : phi ^ (-4 : ℝ) ≤ emb1 x / emb2 x := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg phi_pos.le, Real.rpow_natCast, hrat_eq]
      have hlo_div : (2 / 5 : ℝ) ≤ (emb1 x / (M : ℝ)) / (emb2 x / (M : ℝ)) := by
        rw [le_div_iff₀ (by linarith only [he2_lo, hSpos])]; linarith only [he1_lo, he2_hi, hSpos]
      have hinv : (phi ^ 4)⁻¹ ≤ 2 / 5 := by
        rw [inv_le_comm₀ (pow_pos phi_pos 4) (by norm_num)]; linarith only [hphi4_gt]
      exact hinv.trans hlo_div
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos phi_pos _) h1
    rw [Real.log_rpow phi_pos] at hlog; linarith only [hlog]
  have hth_hi : theta x < 2 := by
    unfold theta
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * Real.log phi)]
    have h1 : emb1 x / emb2 x < phi ^ (8 : ℝ) := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hrat_eq]
      have hhi_div : (emb1 x / (M : ℝ)) / (emb2 x / (M : ℝ)) ≤ 420 := by
        rw [div_le_iff₀ (by linarith only [he2_lo, hSpos])]; linarith only [he1_hi, he2_lo, hSpos]
      linarith only [hhi_div, hphi8_gt]
    have hlog := Real.log_lt_log (div_pos htp.emb1_pos htp.emb2_pos) h1
    rw [Real.log_rpow phi_pos] at hlog; linarith only [hlog]
  exact ⟨htp, hqn_lo, hqn_hi, hth_lo, hth_hi⟩

/-! ### Section 2: Lattice Box Cardinality & Scaling-by-`M` Area Lemma -/

private lemma card_int_Icc_real_bounds (a b : ℝ) (hab : a ≤ b) :
    (b - a - 2 ≤ (((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℕ) : ℝ)) ∧
    ((((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℕ) : ℝ) ≤ b - a + 2) := by
  rw [Int.card_Icc]
  have ha1 : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
  have ha2 : (⌈a⌉ : ℝ) < a + 1 := Int.ceil_lt_add_one a
  have hb1 : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
  have hb2 : b - 1 < (⌊b⌋ : ℝ) := Int.sub_one_lt_floor b
  by_cases hnonneg : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉
  · have hto : ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℝ) = (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by
      have h1 : ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) = ⌊b⌋ + 1 - ⌈a⌉ := Int.toNat_of_nonneg hnonneg
      exact_mod_cast h1
    rw [hto]
    constructor <;> linarith only [ha1, ha2, hb1, hb2]
  · push Not at hnonneg
    have hto : (⌊b⌋ + 1 - ⌈a⌉).toNat = 0 := Int.toNat_eq_zero.mpr hnonneg.le
    rw [hto, Nat.cast_zero]
    have hle : (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) ≤ 0 := by exact_mod_cast hnonneg.le
    constructor <;> linarith only [ha1, ha2, hb1, hb2, hle, hab]

/-- Real-box lattice finset `{x : QGold | a1 ≤ x.re ≤ a2 ∧ b1 ≤ x.im ≤ b2}`. -/
private def realBox (a1 a2 b1 b2 : ℝ) : Finset QGold :=
  rectBox ⌈a1⌉ ⌊a2⌋ ⌈b1⌉ ⌊b2⌋

private lemma mem_realBox {a1 a2 b1 b2 : ℝ} {x : QGold} :
    x ∈ realBox a1 a2 b1 b2 ↔
      a1 ≤ (x.re : ℝ) ∧ (x.re : ℝ) ≤ a2 ∧ b1 ≤ (x.im : ℝ) ∧ (x.im : ℝ) ≤ b2 := by
  rw [realBox, mem_rectBox]
  simp only [Int.ceil_le, Int.le_floor]

private lemma card_realBox (a1 a2 b1 b2 : ℝ) :
    (realBox a1 a2 b1 b2).card = (Finset.Icc ⌈a1⌉ ⌊a2⌋).card * (Finset.Icc ⌈b1⌉ ⌊b2⌋).card := by
  unfold realBox rectBox
  rw [Finset.card_image_of_injective _ (fun p1 p2 h => by
    exact Prod.ext (congrArg QuadraticAlgebra.re h) (congrArg QuadraticAlgebra.im h)),
    Finset.card_product]

set_option maxHeartbeats 800000 in
/-- **Scaling-by-`M` Hyperbolic Area Identity**: relates the sum `L_int` / `L_ext` of cell
areas `(nGrid (i+1) - nGrid i) * (θGrid (j+1) - θGrid j)` to `(u2 - u1) * (v2 - v1)` with
error `O(N / R)` using `card_sector_congruence_approx` at `d = 1` as `M → ∞`. -/
private lemma area_S_int_ext_bounds {z : QGold} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    {u1 u2 v1 v2 : ℤ}
    (hu1 : z.re / 3 - (boxHalfWidth z : ℤ) ≤ u1) (hu12 : u1 ≤ u2) (hu2 : u2 ≤ z.re / 3 + (boxHalfWidth z : ℤ))
    (hv1 : z.im / 3 - (boxHalfWidth z : ℤ) ≤ v1) (hv12 : v1 ≤ v2) (hv2 : v2 ≤ z.im / 3 + (boxHalfWidth z : ℤ))
    {R : ℕ} (hR : 2 ≤ R) (hR_le : (R : ℝ) ≤ Real.sqrt (qnorm z : ℝ) / 50) :
    let N : ℕ := qnorm z
    let Nlo : ℕ := N / 200
    let Nhi : ℕ := N / 2 + 1
    let nGrid : ℕ → ℕ := fun i => ⌊(Nlo : ℝ) + ((i : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ))⌋₊
    let θGrid : ℕ → ℝ := fun j => -1 + 3 * (j : ℝ) / (R : ℝ)
    let δ_box : ℝ := 1100 * Real.sqrt (N : ℝ) / (R : ℝ)
    let uC : ℕ × ℕ → ℝ := fun p => hypU (nGrid p.1 : ℝ) (θGrid p.2)
    let vC : ℕ × ℕ → ℝ := fun p => hypV (nGrid p.1 : ℝ) (θGrid p.2)
    let S_int : Finset (ℕ × ℕ) := (Finset.range R ×ˢ Finset.range R).filter fun p =>
      (u1 : ℝ) + δ_box ≤ uC p ∧ uC p ≤ (u2 : ℝ) - δ_box ∧
      (v1 : ℝ) + δ_box ≤ vC p ∧ vC p ≤ (v2 : ℝ) - δ_box
    let S_ext : Finset (ℕ × ℕ) := (Finset.range R ×ˢ Finset.range R).filter fun p =>
      (u1 : ℝ) - δ_box ≤ uC p ∧ uC p ≤ (u2 : ℝ) + δ_box ∧
      (v1 : ℝ) - δ_box ≤ vC p ∧ vC p ≤ (v2 : ℝ) + δ_box
    let cellArea : ℕ × ℕ → ℝ := fun p => ((nGrid (p.1 + 1) : ℝ) - (nGrid p.1 : ℝ)) * (θGrid (p.2 + 1) - θGrid p.2)
    ((u2 - u1 : ℝ) * (v2 - v1 : ℝ) - 4 * δ_box * ((u2 - u1 : ℝ) + (v2 - v1 : ℝ)) ≤
      (2 * Real.log phi / Real.sqrt 8) * ∑ p ∈ S_int, cellArea p) ∧
    ((2 * Real.log phi / Real.sqrt 8) * ∑ p ∈ S_int, cellArea p ≤ (u2 - u1 : ℝ) * (v2 - v1 : ℝ)) ∧
    ((u2 - u1 : ℝ) * (v2 - v1 : ℝ) ≤ (2 * Real.log phi / Real.sqrt 8) * ∑ p ∈ S_ext, cellArea p) ∧
    ((2 * Real.log phi / Real.sqrt 8) * ∑ p ∈ S_ext, cellArea p ≤
      ((u2 - u1 : ℝ) + 4 * δ_box) * ((v2 - v1 : ℝ) + 4 * δ_box)) := by
  intro N Nlo Nhi nGrid θGrid δ_box uC vC S_int S_ext cellArea
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hδpos : 0 < δ_box := by dsimp only [δ_box]; positivity
  have hNlo_ge : (N : ℝ) / 250 ≤ (Nlo : ℝ) := by
    have h1 : N / 250 ≤ Nlo := by dsimp [Nlo]; omega
    have h2 : (N : ℝ) / 250 ≤ (N / 250 : ℕ) + 1 := by
      have := Nat.div_add_mod N 250
      have hmod : N % 250 < 250 := Nat.mod_lt N (by norm_num)
      have h1r : (250 : ℝ) * ((N / 250 : ℕ) : ℝ) + ((N % 250 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast this
      have hmr : ((N % 250 : ℕ) : ℝ) < 250 := by exact_mod_cast hmod
      linarith only [h1r, hmr]
    have h3 : (N / 250 : ℕ) + 1 ≤ Nlo := by dsimp [Nlo]; omega
    have h3r : ((N / 250 : ℕ) : ℝ) + 1 ≤ (Nlo : ℝ) := by exact_mod_cast h3
    linarith only [h2, h3r]
  have hNlo_lt : (Nlo : ℝ) < (N : ℝ) / 100 := by
    have : Nlo ≤ N / 200 := le_rfl
    have h1 : (200 : ℝ) * (Nlo : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 200
    linarith only [h1, hNpos]
  have hNhi_gt : (N : ℝ) / 2 < (Nhi : ℝ) := by
    dsimp [Nhi]; push_cast
    have h1 := Nat.div_add_mod N 2
    have hmod : N % 2 < 2 := Nat.mod_lt N (by norm_num)
    have h1r : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast h1
    have hmr : ((N % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast hmod
    linarith only [h1r, hmr]
  have hNhi_le : (Nhi : ℝ) ≤ (N : ℝ) := by
    have : Nhi ≤ N := by dsimp [Nhi]; omega
    exact_mod_cast this
  have hNlo_le_Nhi : (Nlo : ℝ) ≤ (Nhi : ℝ) := by linarith only [hNlo_lt, hNhi_gt, hNpos]
  have hnGrid_0 : nGrid 0 = Nlo := by dsimp [nGrid]; simp
  have hnGrid_R : nGrid R = Nhi := by
    dsimp [nGrid]; rw [div_self hRpos.ne', one_mul, add_sub_cancel, Nat.floor_natCast]
  have hnGrid_mono : ∀ i ≤ R, nGrid i ≤ nGrid (i + 1) := fun i _ => by
    dsimp [nGrid]
    refine Nat.floor_mono ?_
    have hle : ((i : ℝ) / (R : ℝ)) ≤ (((i + 1 : ℕ) : ℝ) / (R : ℝ)) :=
      div_le_div_of_nonneg_right (by push_cast; linarith only) hRpos.le
    nlinarith only [hle, hNlo_le_Nhi]
  have hnGrid_bounds : ∀ i ≤ R, (N : ℝ) / 250 ≤ (nGrid i : ℝ) ∧ (nGrid i : ℝ) ≤ (N : ℝ) := fun i hi => by
    constructor
    · have h1 : Nlo ≤ nGrid i := by
        dsimp [nGrid]
        refine Nat.le_floor ?_
        have hnn : 0 ≤ ((i : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ)) := mul_nonneg (by positivity) (by linarith only [hNlo_le_Nhi])
        linarith only [hnn]
      exact hNlo_ge.trans (by exact_mod_cast h1)
    · have h1 : nGrid i ≤ Nhi := by
        dsimp [nGrid]
        refine Nat.floor_le_of_le ?_
        have hle : (i : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast hi)
        nlinarith only [hle, hNlo_le_Nhi]
      exact (show (nGrid i : ℝ) ≤ (Nhi : ℝ) by exact_mod_cast h1).trans hNhi_le
  have hnGrid_step : ∀ i < R, (nGrid (i + 1) : ℝ) - (nGrid i : ℝ) ≤ 2 * (N : ℝ) / (R : ℝ) := fun i _ => by
    dsimp [nGrid]
    have hhi := Nat.floor_le (a := (Nlo : ℝ) + (((i + 1 : ℕ) : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ))) (by
      have : 0 ≤ (Nhi : ℝ) - (Nlo : ℝ) := by linarith only [hNlo_le_Nhi]
      positivity)
    have hlo := Nat.sub_one_lt_floor ((Nlo : ℝ) + ((i : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ)))
    have hdiff : ((Nlo : ℝ) + (((i + 1 : ℕ) : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ))) -
        ((Nlo : ℝ) + ((i : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ))) = ((Nhi : ℝ) - (Nlo : ℝ)) / (R : ℝ) := by
      push_cast; ring
    have h1_le : (1 : ℝ) ≤ (N : ℝ) / (R : ℝ) := by
      rw [one_le_div hRpos]
      have hsq_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        rw [Real.sqrt_le_left hNpos.le]; nlinarith only [hNpos, show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N)]
      linarith only [hR_le, hsq_le, hsqN]
    have hsub_le : ((Nhi : ℝ) - (Nlo : ℝ)) / (R : ℝ) ≤ (N : ℝ) / (R : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hNhi_le, Nat.cast_nonneg (α := ℝ) Nlo]) hRpos.le
    linarith only [hhi, hlo, hdiff, h1_le, hsub_le, show 2 * (N : ℝ) / (R : ℝ) = 2 * ((N : ℝ) / (R : ℝ)) by ring]
  have hθ_bounds : ∀ j ≤ R, -1 ≤ θGrid j ∧ θGrid j ≤ 2 := fun j hj => by
    dsimp [θGrid]
    have h1 : (0 : ℝ) ≤ (j : ℝ) / (R : ℝ) := by positivity
    have h2 : (j : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast hj)
    have h3 : 3 * (j : ℝ) / (R : ℝ) = 3 * ((j : ℝ) / (R : ℝ)) := by ring
    constructor <;> linarith only [h1, h2, h3]
  have hθ_step : ∀ j : ℕ, θGrid (j + 1) - θGrid j = 3 / (R : ℝ) := fun j => by
    dsimp [θGrid]; push_cast; ring
  -- Scaled cell C_M p
  let cellM : ℕ → ℕ × ℕ → Finset QGold := fun M p =>
    qSector ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)) (θGrid p.2) (θGrid (p.2 + 1)) \
    qSector ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))
  -- Cell membership characterization
  have hmem_cellM : ∀ (M : ℕ), 1 ≤ M → ∀ p ∈ Finset.range R ×ˢ Finset.range R, ∀ x : QGold,
      x ∈ cellM M p ↔ IsTP x ∧
        (M : ℝ) ^ 2 * (nGrid p.1 : ℝ) < (qnorm x : ℝ) ∧
        (qnorm x : ℝ) ≤ (M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ) ∧
        θGrid p.2 ≤ theta x ∧ theta x < θGrid (p.2 + 1) := by
    intro M hM p hp x
    have hi : p.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    have hj : p.2 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    have hθa : -2 ≤ θGrid p.2 := by linarith only [(hθ_bounds p.2 hj.le).1]
    have hθb := (hθ_bounds (p.2 + 1) hj).2
    dsimp only [cellM]
    rw [Finset.mem_sdiff, mem_qSector (by positivity) hθa hθb, mem_qSector (by positivity) hθa hθb]
    constructor
    · rintro ⟨⟨htp, hle, hta, htb⟩, hnot⟩
      refine ⟨htp, ?_, hle, hta, htb⟩
      by_contra h; push Not at h; exact hnot ⟨htp, h, hta, htb⟩
    · rintro ⟨htp, hgt, hle, hta, htb⟩
      exact ⟨⟨htp, hle, hta, htb⟩, fun h => by linarith only [hgt, h.2.1]⟩
  -- Pairwise disjointness of cellM M on range R ×ˢ range R
  have hdisj_cellM : ∀ (M : ℕ), 1 ≤ M →
      Set.PairwiseDisjoint ((Finset.range R ×ˢ Finset.range R : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (cellM M) := by
    intro M hM p1 hp1 p2 hp2 hne
    have hp1' : p1 ∈ Finset.range R ×ˢ Finset.range R := Finset.mem_coe.mp hp1
    have hp2' : p2 ∈ Finset.range R ×ˢ Finset.range R := Finset.mem_coe.mp hp2
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    obtain ⟨_, hgt1, hle1, hta1, htb1⟩ := (hmem_cellM M hM p1 hp1' x).mp hx1
    obtain ⟨_, hgt2, hle2, hta2, htb2⟩ := (hmem_cellM M hM p2 hp2' x).mp hx2
    have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by
      have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      positivity
    have hi1 : p1.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp1').1
    have hi2 : p2.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp2').1
    have hj1 : p1.2 < R := Finset.mem_range.mp (Finset.mem_product.mp hp1').2
    have hj2 : p2.2 < R := Finset.mem_range.mp (Finset.mem_product.mp hp2').2
    have heq1 : p1.1 = p2.1 := by
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have hmon : nGrid (p1.1 + 1) ≤ nGrid p2.1 := by
          have : ∀ a b : ℕ, a ≤ b → b ≤ R → nGrid a ≤ nGrid b := fun a b hab hb => by
            dsimp [nGrid]; refine Nat.floor_mono ?_
            have : (a : ℝ) / (R : ℝ) ≤ (b : ℝ) / (R : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hab) hRpos.le
            nlinarith only [this, hNlo_le_Nhi]
          exact this (p1.1 + 1) p2.1 (by omega) hi2.le
        have hmonR : (nGrid (p1.1 + 1) : ℝ) ≤ (nGrid p2.1 : ℝ) := by exact_mod_cast hmon
        nlinarith only [hle1, hgt2, hmonR, hM2]
      · have hmon : nGrid (p2.1 + 1) ≤ nGrid p1.1 := by
          dsimp [nGrid]; refine Nat.floor_mono ?_
          have : ((p2.1 + 1 : ℕ) : ℝ) / (R : ℝ) ≤ (p1.1 : ℝ) / (R : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : p2.1 + 1 ≤ p1.1)) hRpos.le
          nlinarith only [this, hNlo_le_Nhi]
        have hmonR : (nGrid (p2.1 + 1) : ℝ) ≤ (nGrid p1.1 : ℝ) := by exact_mod_cast hmon
        nlinarith only [hle2, hgt1, hmonR, hM2]
    have heq2 : p1.2 = p2.2 := by
      by_contra hne2
      rcases lt_or_gt_of_ne hne2 with hlt | hgt
      · have : θGrid (p1.2 + 1) ≤ θGrid p2.2 := by
          dsimp [θGrid]
          have : ((p1.2 + 1 : ℕ) : ℝ) ≤ (p2.2 : ℝ) := by exact_mod_cast (by omega : p1.2 + 1 ≤ p2.2)
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 3)) hRpos.le
          linarith only [this]
        linarith only [htb1, hta2, this]
      · have : θGrid (p2.2 + 1) ≤ θGrid p1.2 := by
          dsimp [θGrid]
          have : ((p2.2 + 1 : ℕ) : ℝ) ≤ (p1.2 : ℝ) := by exact_mod_cast (by omega : p2.2 + 1 ≤ p1.2)
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 3)) hRpos.le
          linarith only [this]
        linarith only [htb2, hta1, this]
    exact hne (Prod.ext heq1 heq2)
  -- Oscillation inside each cellM M p is ≤ δ_box
  have hcell_osc : ∀ (M : ℕ), 1 ≤ M → ∀ p ∈ Finset.range R ×ˢ Finset.range R, ∀ x ∈ cellM M p,
      |(x.re : ℝ) / (M : ℝ) - uC p| ≤ δ_box ∧ |(x.im : ℝ) / (M : ℝ) - vC p| ≤ δ_box := by
    intro M hM p hp x hx
    have hi : p.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    have hj : p.2 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    obtain ⟨htp, hgt, hle, hta, htb⟩ := (hmem_cellM M hM p hp x).mp hx
    have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by
      have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      positivity
    set r : ℝ := (qnorm x : ℝ) / (M : ℝ) ^ 2
    have hr_lo : (nGrid p.1 : ℝ) < r := (lt_div_iff₀ hM2).mpr (by linarith only [hgt])
    have hr_hi : r ≤ (nGrid (p.1 + 1) : ℝ) := (div_le_iff₀ hM2).mpr (by linarith only [hle])
    obtain ⟨hgi_lo, hgi_hi⟩ := hnGrid_bounds p.1 hi.le
    obtain ⟨hgi1_lo, hgi1_hi⟩ := hnGrid_bounds (p.1 + 1) hi
    obtain ⟨hθj_lo, hθj_hi⟩ := hθ_bounds p.2 hj.le
    obtain ⟨hθj1_lo, hθj1_hi⟩ := hθ_bounds (p.2 + 1) hj
    have hlip := hypUV_lipschitz hNpos (by linarith only [hgi_lo, hr_lo]) (hr_hi.trans hgi1_hi)
      hgi_lo hgi_hi (hθj_lo.trans hta) (htb.le.trans hθj1_hi) hθj_lo hθj_hi
    obtain ⟨hu_eq, hv_eq⟩ := hypUV_of_isTP htp hM
    rw [← hu_eq, ← hv_eq]
    have hdr : |r - (nGrid p.1 : ℝ)| ≤ 2 * (N : ℝ) / (R : ℝ) := by
      rw [abs_of_nonneg (by linarith only [hr_lo])]
      exact (by linarith only [hr_hi] : r - (nGrid p.1 : ℝ) ≤ (nGrid (p.1 + 1) : ℝ) - (nGrid p.1 : ℝ)).trans (hnGrid_step p.1 hi)
    have hdθ : |theta x - θGrid p.2| ≤ 3 / (R : ℝ) := by
      rw [abs_of_nonneg (by linarith only [hta])]
      linarith only [htb, hθ_step p.2]
    have hcomb : 400 / Real.sqrt (N : ℝ) * |r - (nGrid p.1 : ℝ)| + 100 * Real.sqrt (N : ℝ) * |theta x - θGrid p.2| ≤ δ_box := by
      have h1 : 400 / Real.sqrt (N : ℝ) * |r - (nGrid p.1 : ℝ)| ≤ 800 * Real.sqrt (N : ℝ) / (R : ℝ) := by
        calc 400 / Real.sqrt (N : ℝ) * |r - (nGrid p.1 : ℝ)|
            ≤ 400 / Real.sqrt (N : ℝ) * (2 * (N : ℝ) / (R : ℝ)) := mul_le_mul_of_nonneg_left hdr (by positivity)
          _ = 800 * ((N : ℝ) / Real.sqrt (N : ℝ)) / (R : ℝ) := by ring
          _ = 800 * Real.sqrt (N : ℝ) / (R : ℝ) := by rw [Real.div_sqrt]
      have h2 : 100 * Real.sqrt (N : ℝ) * |theta x - θGrid p.2| ≤ 300 * Real.sqrt (N : ℝ) / (R : ℝ) := by
        calc 100 * Real.sqrt (N : ℝ) * |theta x - θGrid p.2|
            ≤ 100 * Real.sqrt (N : ℝ) * (3 / (R : ℝ)) := mul_le_mul_of_nonneg_left hdθ (by positivity)
          _ = 300 * Real.sqrt (N : ℝ) / (R : ℝ) := by ring
      dsimp only [δ_box]
      linarith only [h1, h2, show 1100 * Real.sqrt (N : ℝ) / (R : ℝ) =
        800 * Real.sqrt (N : ℝ) / (R : ℝ) + 300 * Real.sqrt (N : ℝ) / (R : ℝ) by ring]
    exact ⟨hlip.1.trans hcomb, hlip.2.trans hcomb⟩
  -- Every x ∈ realBox (M * u1) (M * u2) (M * v1) (M * v2) belongs to some cellM M p
  have hcover : ∀ (M : ℕ), 1 ≤ M → ∀ x ∈ realBox ((M : ℝ) * (u1 : ℝ)) ((M : ℝ) * (u2 : ℝ))
      ((M : ℝ) * (v1 : ℝ)) ((M : ℝ) * (v2 : ℝ)),
      ∃ p ∈ Finset.range R ×ˢ Finset.range R, x ∈ cellM M p := by
    intro M hM x hx
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos hMpos
    rcases mem_realBox.mp hx with ⟨hx1, hx2, hy1, hy2⟩
    have hsc := scaled_primeBox_hyperbolic_bounds hz hN hM
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast hu1) hMpos.le).trans hx1)
      (hx2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hu2) hMpos.le))
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast hv1) hMpos.le).trans hy1)
      (hy2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hv2) hMpos.le))
    rcases hsc with ⟨htp, hqn_lo, hqn_hi, hth_lo, hth_hi⟩
    have hr_gt0 : (M : ℝ) ^ 2 * (nGrid 0 : ℝ) < (qnorm x : ℝ) := by
      rw [hnGrid_0]; nlinarith only [hNlo_lt, hqn_lo, hM2]
    have hr_leR : (qnorm x : ℝ) ≤ (M : ℝ) ^ 2 * (nGrid R : ℝ) := by
      rw [hnGrid_R]; nlinarith only [hNhi_gt, hqn_hi, hM2]
    -- Find unique i < R with M^2 * nGrid i < qnorm x ≤ M^2 * nGrid (i + 1)
    have hex_i : ∃ i < R, (M : ℝ) ^ 2 * (nGrid i : ℝ) < (qnorm x : ℝ) ∧
        (qnorm x : ℝ) ≤ (M : ℝ) ^ 2 * (nGrid (i + 1) : ℝ) := by
      let T := (Finset.range (R + 1)).filter (fun k => (M : ℝ) ^ 2 * (nGrid k : ℝ) < (qnorm x : ℝ))
      have h0T : 0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr_gt0⟩
      let i := T.max' ⟨0, h0T⟩
      have hiT : i ∈ T := Finset.max'_mem T ⟨0, h0T⟩
      rcases Finset.mem_filter.mp hiT with ⟨hi_rng, hi_lt⟩
      have hi_ltR : i < R := by
        have hleR : i ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_rng)
        by_contra hge
        have heq : i = R := by omega
        rw [heq] at hi_lt; linarith only [hi_lt, hr_leR]
      refine ⟨i, hi_ltR, hi_lt, ?_⟩
      by_contra hnot; push Not at hnot
      have hmem1 : i + 1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
      have hle := Finset.le_max' T (i + 1) hmem1
      omega
    -- Find unique j < R with θGrid j ≤ theta x < θGrid (j + 1)
    have hex_j : ∃ j < R, θGrid j ≤ theta x ∧ theta x < θGrid (j + 1) := by
      let j : ℕ := ⌊(theta x + 1) * (R : ℝ) / 3⌋₊
      have hj_lt : j < R := by
        have h1 : (theta x + 1) * (R : ℝ) / 3 < (R : ℝ) := by
          rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]; nlinarith only [hth_hi, hRpos]
        exact (Nat.floor_lt (by
          have : 0 ≤ theta x + 1 := by linarith only [hth_lo]
          positivity)).mpr h1
      refine ⟨j, hj_lt, ?_, ?_⟩
      · dsimp only [θGrid, j]
        have hfl := Nat.floor_le (a := (theta x + 1) * (R : ℝ) / 3) (by
          have : 0 ≤ theta x + 1 := by linarith only [hth_lo]
          positivity)
        have h1 : 3 * (⌊(theta x + 1) * (R : ℝ) / 3⌋₊ : ℝ) / (R : ℝ) ≤ theta x + 1 := by
          rw [div_le_iff₀ hRpos]; linarith only [hfl]
        linarith only [h1]
      · dsimp only [θGrid, j]
        have hfl := Nat.lt_floor_add_one ((theta x + 1) * (R : ℝ) / 3)
        push_cast
        have h1 : theta x + 1 < 3 * ((⌊(theta x + 1) * (R : ℝ) / 3⌋₊ : ℝ) + 1) / (R : ℝ) := by
          rw [lt_div_iff₀ hRpos]; linarith only [hfl]
        linarith only [h1]
    rcases hex_i with ⟨i, hi, hi1, hi2⟩
    rcases hex_j with ⟨j, hj, hj1, hj2⟩
    refine ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, ?_⟩
    exact (hmem_cellM M hM (i, j) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩) x).mpr
      ⟨htp, hi1, hi2, hj1, hj2⟩
  -- Asymptotic cardinality of ⋃_{p ∈ S} cellM M p for any S ⊆ range R ×ˢ range R
  have hcard_union_approx : ∀ (S : Finset (ℕ × ℕ)), S ⊆ Finset.range R ×ˢ Finset.range R →
      ∀ (M : ℕ), 1 ≤ M →
        |(((S.biUnion (cellM M)).card : ℕ) : ℝ) -
          (M : ℝ) ^ 2 * ((2 * Real.log phi / Real.sqrt 8) * ∑ p ∈ S, cellArea p)| ≤
          (R : ℝ) ^ 2 * (80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20) := by
    intro S hS M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hdisjS : Set.PairwiseDisjoint (S : Set (ℕ × ℕ)) (cellM M) :=
      (hdisj_cellM M hM).subset (by exact_mod_cast hS)
    rw [Finset.card_biUnion hdisjS, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hcell_bnd : ∀ p ∈ S,
        |((cellM M p).card : ℝ) - (M : ℝ) ^ 2 * ((2 * Real.log phi / Real.sqrt 8) * cellArea p)| ≤
          80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20 := by
      intro p hp
      have hp' := hS hp
      have hi : p.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp').1
      have hj : p.2 < R := Finset.mem_range.mp (Finset.mem_product.mp hp').2
      have hθa1 := (hθ_bounds p.2 hj.le).1
      have hθa : -2 ≤ θGrid p.2 := by linarith only [hθa1]
      have hθb := (hθ_bounds (p.2 + 1) hj).2
      have hθab : θGrid p.2 ≤ θGrid (p.2 + 1) := by
        have : (0 : ℝ) ≤ 3 / (R : ℝ) := by positivity
        linarith only [hθ_step p.2, this]
      have hsub : qSector ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ)) (θGrid p.2) (θGrid (p.2 + 1)) ⊆
          qSector ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)) (θGrid p.2) (θGrid (p.2 + 1)) := by
        intro x hx
        rw [mem_qSector (by positivity) hθa hθb] at hx ⊢
        have hmon : (nGrid p.1 : ℝ) ≤ (nGrid (p.1 + 1) : ℝ) := by exact_mod_cast hnGrid_mono p.1 hi.le
        exact ⟨hx.1, hx.2.1.trans (mul_le_mul_of_nonneg_left hmon (sq_nonneg _)), hx.2.2⟩
      have hcard_diff : ((cellM M p).card : ℝ) =
          ((qSector ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))).card : ℝ) -
          ((qSector ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))).card : ℝ) := by
        dsimp only [cellM]
        rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
      have hfilt1 : ∀ X : ℝ, ((qSector X (θGrid p.2) (θGrid (p.2 + 1))).filter (fun y => (1 : QGold) ∣ y - 0)) =
          qSector X (θGrid p.2) (θGrid (p.2 + 1)) := fun X => by
        ext y; simp
      have ha1 := card_sector_congruence_approx (X := (M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)) (by positivity)
        one_ne_zero 0 hθa1 hθab hθb
      have ha2 := card_sector_congruence_approx (X := (M : ℝ) ^ 2 * (nGrid p.1 : ℝ)) (by positivity)
        one_ne_zero 0 hθa1 hθab hθb
      rw [hfilt1, qnorm_one, Nat.cast_one, div_one] at ha1 ha2
      have hsq1 : Real.sqrt ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)) ≤ (M : ℝ) * Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMpos.le]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hnGrid_bounds (p.1 + 1) hi).2) hMpos.le
      have hsq2 : Real.sqrt ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ)) ≤ (M : ℝ) * Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMpos.le]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hnGrid_bounds p.1 hi.le).2) hMpos.le
      rw [hcard_diff]
      have hrew : ((qSector ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))).card : ℝ) -
            ((qSector ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))).card : ℝ) -
            (M : ℝ) ^ 2 * ((2 * Real.log phi / Real.sqrt 8) * cellArea p) =
          (((qSector ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))).card : ℝ) -
            (2 * Real.log phi / Real.sqrt 8) * (θGrid (p.2 + 1) - θGrid p.2) * ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ))) -
          (((qSector ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))).card : ℝ) -
            (2 * Real.log phi / Real.sqrt 8) * (θGrid (p.2 + 1) - θGrid p.2) * ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ))) := by
        dsimp only [cellArea]; ring
      rw [hrew]
      have htri := abs_sub
        (((qSector ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))).card : ℝ) -
          (2 * Real.log phi / Real.sqrt 8) * (θGrid (p.2 + 1) - θGrid p.2) * ((M : ℝ) ^ 2 * (nGrid (p.1 + 1) : ℝ)))
        (((qSector ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ)) (θGrid p.2) (θGrid (p.2 + 1))).card : ℝ) -
          (2 * Real.log phi / Real.sqrt 8) * (θGrid (p.2 + 1) - θGrid p.2) * ((M : ℝ) ^ 2 * (nGrid p.1 : ℝ)))
      linarith only [htri, ha1, ha2, hsq1, hsq2]
    have hcardS : (S.card : ℝ) ≤ (R : ℝ) ^ 2 := by
      have h1 : S.card ≤ (Finset.range R ×ˢ Finset.range R).card := Finset.card_le_card hS
      rw [Finset.card_product, Finset.card_range] at h1
      have h1r : (S.card : ℝ) ≤ (R : ℝ) * (R : ℝ) := by exact_mod_cast h1
      linarith only [h1r, show (R : ℝ) * (R : ℝ) = (R : ℝ) ^ 2 by ring]
    calc |∑ p ∈ S, (((cellM M p).card : ℝ) - (M : ℝ) ^ 2 * ((2 * Real.log phi / Real.sqrt 8) * cellArea p))|
        ≤ ∑ p ∈ S, |((cellM M p).card : ℝ) - (M : ℝ) ^ 2 * ((2 * Real.log phi / Real.sqrt 8) * cellArea p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S, (80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20) := Finset.sum_le_sum hcell_bnd
      _ = (S.card : ℝ) * (80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R : ℝ) ^ 2 * (80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20) :=
          mul_le_mul_of_nonneg_right hcardS (by positivity)
  have hS_int_sub : S_int ⊆ Finset.range R ×ˢ Finset.range R := Finset.filter_subset _ _
  have hS_ext_sub : S_ext ⊆ Finset.range R ×ˢ Finset.range R := Finset.filter_subset _ _
  -- Helper to pass M → ∞ via le_of_forall_pos_le_add
  have hlim_le : ∀ {A B K1 K2 : ℝ}, 0 ≤ K1 → 0 ≤ K2 →
      (∀ M : ℕ, 1 ≤ M → (M : ℝ) ^ 2 * A ≤ (M : ℝ) ^ 2 * B + K1 * (M : ℝ) + K2) → A ≤ B := by
    intro A B K1 K2 hK1 hK2 hM_all
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let M : ℕ := ⌈(K1 + K2 + 1) / ε⌉₊ + 1
    have hM1 : 1 ≤ M := by omega
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hM_big : (K1 + K2 + 1) / ε ≤ (M : ℝ) := by
      dsimp only [M]; push_cast; linarith only [Nat.le_ceil ((K1 + K2 + 1) / ε)]
    have h1 := hM_all M hM1
    have h2 : K1 * (M : ℝ) + K2 ≤ ε * (M : ℝ) ^ 2 := by
      have h3 : K1 * (M : ℝ) + K2 ≤ (K1 + K2 + 1) * (M : ℝ) := by nlinarith only [hK1, hK2, hMge1]
      have h4 : K1 + K2 + 1 ≤ ε * (M : ℝ) := by linarith only [(div_le_iff₀ hε).mp hM_big]
      have h5 : (K1 + K2 + 1) * (M : ℝ) ≤ (ε * (M : ℝ)) * (M : ℝ) := mul_le_mul_of_nonneg_right h4 hMpos.le
      linarith only [h3, h5, show (ε * (M : ℝ)) * (M : ℝ) = ε * (M : ℝ) ^ 2 by ring]
    have h6 : (M : ℝ) ^ 2 * A ≤ (M : ℝ) ^ 2 * (B + ε) := by linarith only [h1, h2]
    exact le_of_mul_le_mul_left h6 (sq_pos_of_pos hMpos)
  have hu12r : (u1 : ℝ) ≤ (u2 : ℝ) := by exact_mod_cast hu12
  have hv12r : (v1 : ℝ) ≤ (v2 : ℝ) := by exact_mod_cast hv12
  have hL_int_nn : 0 ≤ (2 * Real.log phi / Real.sqrt 8) * ∑ p ∈ S_int, cellArea p := by
    have h1 : 0 ≤ 2 * Real.log phi / Real.sqrt 8 := div_nonneg (mul_nonneg (by norm_num) (Real.log_pos one_lt_phi).le) sqrt8_pos.le
    refine mul_nonneg h1 (Finset.sum_nonneg fun p hp => ?_)
    have hp' := hS_int_sub hp
    have hi : p.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp').1
    have hmon : (nGrid p.1 : ℝ) ≤ (nGrid (p.1 + 1) : ℝ) := by exact_mod_cast hnGrid_mono p.1 hi.le
    dsimp only [cellArea]; rw [hθ_step p.2]; exact mul_nonneg (by linarith only [hmon]) (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Lower bound on L_int
    by_cases hthin : (u2 : ℝ) - (u1 : ℝ) ≤ 4 * δ_box ∨ (v2 : ℝ) - (v1 : ℝ) ≤ 4 * δ_box
    · rcases hthin with hu_t | hv_t
      · have h1 : ((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ)) ≤ 4 * δ_box * ((v2 : ℝ) - (v1 : ℝ)) :=
          mul_le_mul_of_nonneg_right hu_t (by linarith only [hv12r])
        have h2 : 0 ≤ 4 * δ_box * ((u2 : ℝ) - (u1 : ℝ)) := mul_nonneg (by positivity) (by linarith only [hu12r])
        linarith only [h1, h2, hL_int_nn]
      · have h1 : ((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ)) ≤ ((u2 : ℝ) - (u1 : ℝ)) * (4 * δ_box) :=
          mul_le_mul_of_nonneg_left hv_t (by linarith only [hu12r])
        have h2 : 0 ≤ 4 * δ_box * ((v2 : ℝ) - (v1 : ℝ)) := mul_nonneg (by positivity) (by linarith only [hv12r])
        linarith only [h1, h2, hL_int_nn]
    · push Not at hthin
      rcases hthin with ⟨hu_wide, hv_wide⟩
      have hsq_le : ((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ)) -
          4 * δ_box * (((u2 : ℝ) - (u1 : ℝ)) + ((v2 : ℝ) - (v1 : ℝ))) ≤
          ((u2 : ℝ) - (u1 : ℝ) - 4 * δ_box) * ((v2 : ℝ) - (v1 : ℝ) - 4 * δ_box) := by
        nlinarith only [sq_nonneg δ_box]
      refine hsq_le.trans ?_
      refine hlim_le (K1 := 2 * ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) + (R : ℝ) ^ 2 * (80 * Real.sqrt (N : ℝ)))
        (K2 := 4 + (R : ℝ) ^ 2 * 20) (by
          have : 0 ≤ (u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ) := by linarith only [hu12r, hv12r]
          positivity) (by positivity) fun M hM => ?_
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      let B_in := realBox ((M : ℝ) * ((u1 : ℝ) + 2 * δ_box)) ((M : ℝ) * ((u2 : ℝ) - 2 * δ_box))
        ((M : ℝ) * ((v1 : ℝ) + 2 * δ_box)) ((M : ℝ) * ((v2 : ℝ) - 2 * δ_box))
      have hB_sub : B_in ⊆ S_int.biUnion (cellM M) := by
        intro x hx
        rcases mem_realBox.mp hx with ⟨hx1, hx2, hy1, hy2⟩
        have hxin : x ∈ realBox ((M : ℝ) * (u1 : ℝ)) ((M : ℝ) * (u2 : ℝ)) ((M : ℝ) * (v1 : ℝ)) ((M : ℝ) * (v2 : ℝ)) :=
          mem_realBox.mpr ⟨by nlinarith only [hx1, hδpos, hMpos], by nlinarith only [hx2, hδpos, hMpos],
            by nlinarith only [hy1, hδpos, hMpos], by nlinarith only [hy2, hδpos, hMpos]⟩
        obtain ⟨p, hp, hxp⟩ := hcover M hM x hxin
        obtain ⟨hox, hoy⟩ := hcell_osc M hM p hp x hxp
        rcases abs_le.mp hox with ⟨hox1, hox2⟩
        rcases abs_le.mp hoy with ⟨hoy1, hoy2⟩
        have hx1' : (u1 : ℝ) + 2 * δ_box ≤ (x.re : ℝ) / (M : ℝ) := (le_div_iff₀ hMpos).mpr (by linarith only [hx1])
        have hx2' : (x.re : ℝ) / (M : ℝ) ≤ (u2 : ℝ) - 2 * δ_box := (div_le_iff₀ hMpos).mpr (by linarith only [hx2])
        have hy1' : (v1 : ℝ) + 2 * δ_box ≤ (x.im : ℝ) / (M : ℝ) := (le_div_iff₀ hMpos).mpr (by linarith only [hy1])
        have hy2' : (x.im : ℝ) / (M : ℝ) ≤ (v2 : ℝ) - 2 * δ_box := (div_le_iff₀ hMpos).mpr (by linarith only [hy2])
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, by linarith only [hx1', hox2],
          by linarith only [hx2', hox1], by linarith only [hy1', hoy2], by linarith only [hy2', hoy1]⟩, hxp⟩
      have hcard_le : (B_in.card : ℝ) ≤ ((S_int.biUnion (cellM M)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hB_sub
      have hU := card_int_Icc_real_bounds ((M : ℝ) * ((u1 : ℝ) + 2 * δ_box)) ((M : ℝ) * ((u2 : ℝ) - 2 * δ_box))
        (by nlinarith only [hu_wide, hMpos])
      have hV := card_int_Icc_real_bounds ((M : ℝ) * ((v1 : ℝ) + 2 * δ_box)) ((M : ℝ) * ((v2 : ℝ) - 2 * δ_box))
        (by nlinarith only [hv_wide, hMpos])
      have hB_card : (B_in.card : ℝ) = (((Finset.Icc ⌈(M : ℝ) * ((u1 : ℝ) + 2 * δ_box)⌉
          ⌊(M : ℝ) * ((u2 : ℝ) - 2 * δ_box)⌋).card : ℕ) : ℝ) *
          (((Finset.Icc ⌈(M : ℝ) * ((v1 : ℝ) + 2 * δ_box)⌉
          ⌊(M : ℝ) * ((v2 : ℝ) - 2 * δ_box)⌋).card : ℕ) : ℝ) := by
        dsimp only [B_in]; rw [card_realBox, Nat.cast_mul]
      have hB_lo : (M : ℝ) ^ 2 * (((u2 : ℝ) - (u1 : ℝ) - 4 * δ_box) * ((v2 : ℝ) - (v1 : ℝ) - 4 * δ_box)) -
          2 * ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) * (M : ℝ) ≤ (B_in.card : ℝ) := by
        set aM := (M : ℝ) * ((u2 : ℝ) - (u1 : ℝ) - 4 * δ_box)
        set bM := (M : ℝ) * ((v2 : ℝ) - (v1 : ℝ) - 4 * δ_box)
        have haM : 0 ≤ aM := by dsimp [aM]; nlinarith only [hu_wide, hMpos]
        have hbM : 0 ≤ bM := by dsimp [bM]; nlinarith only [hv_wide, hMpos]
        have hU1 : aM - 2 ≤ (((Finset.Icc ⌈(M : ℝ) * ((u1 : ℝ) + 2 * δ_box)⌉
            ⌊(M : ℝ) * ((u2 : ℝ) - 2 * δ_box)⌋).card : ℕ) : ℝ) := by
          dsimp [aM]; linarith only [hU.1]
        have hV1 : bM - 2 ≤ (((Finset.Icc ⌈(M : ℝ) * ((v1 : ℝ) + 2 * δ_box)⌉
            ⌊(M : ℝ) * ((v2 : ℝ) - 2 * δ_box)⌋).card : ℕ) : ℝ) := by
          dsimp [bM]; linarith only [hV.1]
        have hprod : aM * bM - 2 * (aM + bM) ≤ (B_in.card : ℝ) := by
          rw [hB_card]
          by_cases ha2 : 2 ≤ aM
          · by_cases hb2 : 2 ≤ bM
            · have hmul := mul_le_mul hU1 hV1 (by linarith only [hb2]) (Nat.cast_nonneg _)
              nlinarith only [hmul]
            · have hnn : 0 ≤ (((Finset.Icc ⌈(M : ℝ) * ((u1 : ℝ) + 2 * δ_box)⌉
                ⌊(M : ℝ) * ((u2 : ℝ) - 2 * δ_box)⌋).card : ℕ) : ℝ) *
                (((Finset.Icc ⌈(M : ℝ) * ((v1 : ℝ) + 2 * δ_box)⌉
                ⌊(M : ℝ) * ((v2 : ℝ) - 2 * δ_box)⌋).card : ℕ) : ℝ) :=
                mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              nlinarith only [haM, hbM, hb2, hnn]
          · have hnn : 0 ≤ (((Finset.Icc ⌈(M : ℝ) * ((u1 : ℝ) + 2 * δ_box)⌉
              ⌊(M : ℝ) * ((u2 : ℝ) - 2 * δ_box)⌋).card : ℕ) : ℝ) *
              (((Finset.Icc ⌈(M : ℝ) * ((v1 : ℝ) + 2 * δ_box)⌉
              ⌊(M : ℝ) * ((v2 : ℝ) - 2 * δ_box)⌋).card : ℕ) : ℝ) :=
              mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            nlinarith only [haM, hbM, ha2, hnn]
        have hab_le : aM + bM ≤ ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) * (M : ℝ) := by
          dsimp [aM, bM]; nlinarith only [hδpos, hMpos]
        have hab_eq : aM * bM = (M : ℝ) ^ 2 * (((u2 : ℝ) - (u1 : ℝ) - 4 * δ_box) * ((v2 : ℝ) - (v1 : ℝ) - 4 * δ_box)) := by
          dsimp [aM, bM]; ring
        linarith only [hprod, hab_le, hab_eq]
      have happrox := (abs_le.mp (hcard_union_approx S_int hS_int_sub M hM)).2
      linarith only [hB_lo, hcard_le, happrox,
        show (R : ℝ) ^ 2 * (80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20) =
          (R : ℝ) ^ 2 * (80 * Real.sqrt (N : ℝ)) * (M : ℝ) + (R : ℝ) ^ 2 * 20 by ring]
  · -- 2. Upper bound on L_int
    refine hlim_le (K1 := 2 * ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) + (R : ℝ) ^ 2 * (80 * Real.sqrt (N : ℝ)))
      (K2 := 4 + (R : ℝ) ^ 2 * 20) (by
        have : 0 ≤ (u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ) := by linarith only [hu12r, hv12r]
        positivity) (by positivity) fun M hM => ?_
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    let B_mid := realBox ((M : ℝ) * (u1 : ℝ)) ((M : ℝ) * (u2 : ℝ)) ((M : ℝ) * (v1 : ℝ)) ((M : ℝ) * (v2 : ℝ))
    have hsub : S_int.biUnion (cellM M) ⊆ B_mid := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨p, hp, hxp⟩
      rcases Finset.mem_filter.mp hp with ⟨hp_rng, h1, h2, h3, h4⟩
      obtain ⟨hox, hoy⟩ := hcell_osc M hM p hp_rng x hxp
      rcases abs_le.mp hox with ⟨hox1, hox2⟩
      rcases abs_le.mp hoy with ⟨hoy1, hoy2⟩
      exact mem_realBox.mpr ⟨by rw [mul_comm]; exact (le_div_iff₀ hMpos).mp (by linarith only [h1, hox1]),
        by rw [mul_comm]; exact (div_le_iff₀ hMpos).mp (by linarith only [h2, hox2]),
        by rw [mul_comm]; exact (le_div_iff₀ hMpos).mp (by linarith only [h3, hoy1]),
        by rw [mul_comm]; exact (div_le_iff₀ hMpos).mp (by linarith only [h4, hoy2])⟩
    have hcard_le : ((S_int.biUnion (cellM M)).card : ℝ) ≤ (B_mid.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hU := card_int_Icc_real_bounds ((M : ℝ) * (u1 : ℝ)) ((M : ℝ) * (u2 : ℝ)) (by nlinarith only [hu12r, hMpos])
    have hV := card_int_Icc_real_bounds ((M : ℝ) * (v1 : ℝ)) ((M : ℝ) * (v2 : ℝ)) (by nlinarith only [hv12r, hMpos])
    have hB_hi : (B_mid.card : ℝ) ≤ (M : ℝ) ^ 2 * (((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ))) +
        2 * ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) * (M : ℝ) + 4 := by
      dsimp only [B_mid]; rw [card_realBox, Nat.cast_mul]
      have hmul := mul_le_mul hU.2 hV.2 (Nat.cast_nonneg _) (by nlinarith only [hu12r, hMpos])
      linarith only [hmul, show ((M : ℝ) * (u2 : ℝ) - (M : ℝ) * (u1 : ℝ) + 2) *
        ((M : ℝ) * (v2 : ℝ) - (M : ℝ) * (v1 : ℝ) + 2) =
        (M : ℝ) ^ 2 * (((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ))) +
        2 * ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) * (M : ℝ) + 4 by ring]
    have happrox := (abs_le.mp (hcard_union_approx S_int hS_int_sub M hM)).1
    linarith only [happrox, hcard_le, hB_hi,
      show (R : ℝ) ^ 2 * (80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20) =
        (R : ℝ) ^ 2 * (80 * Real.sqrt (N : ℝ)) * (M : ℝ) + (R : ℝ) ^ 2 * 20 by ring]
  · -- 3. Lower bound on L_ext
    refine hlim_le (K1 := 2 * ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) + (R : ℝ) ^ 2 * (80 * Real.sqrt (N : ℝ)))
      (K2 := 4 + (R : ℝ) ^ 2 * 20) (by
        have : 0 ≤ (u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ) := by linarith only [hu12r, hv12r]
        positivity) (by positivity) fun M hM => ?_
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    let B_mid := realBox ((M : ℝ) * (u1 : ℝ)) ((M : ℝ) * (u2 : ℝ)) ((M : ℝ) * (v1 : ℝ)) ((M : ℝ) * (v2 : ℝ))
    have hsub : B_mid ⊆ S_ext.biUnion (cellM M) := by
      intro x hx
      obtain ⟨p, hp, hxp⟩ := hcover M hM x hx
      rcases mem_realBox.mp hx with ⟨hx1, hx2, hy1, hy2⟩
      obtain ⟨hox, hoy⟩ := hcell_osc M hM p hp x hxp
      rcases abs_le.mp hox with ⟨hox1, hox2⟩
      rcases abs_le.mp hoy with ⟨hoy1, hoy2⟩
      have hx1' : (u1 : ℝ) ≤ (x.re : ℝ) / (M : ℝ) := (le_div_iff₀ hMpos).mpr (by linarith only [hx1])
      have hx2' : (x.re : ℝ) / (M : ℝ) ≤ (u2 : ℝ) := (div_le_iff₀ hMpos).mpr (by linarith only [hx2])
      have hy1' : (v1 : ℝ) ≤ (x.im : ℝ) / (M : ℝ) := (le_div_iff₀ hMpos).mpr (by linarith only [hy1])
      have hy2' : (x.im : ℝ) / (M : ℝ) ≤ (v2 : ℝ) := (div_le_iff₀ hMpos).mpr (by linarith only [hy2])
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, by linarith only [hx1', hox2],
        by linarith only [hx2', hox1], by linarith only [hy1', hoy2], by linarith only [hy2', hoy1]⟩, hxp⟩
    have hcard_le : (B_mid.card : ℝ) ≤ ((S_ext.biUnion (cellM M)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hU := card_int_Icc_real_bounds ((M : ℝ) * (u1 : ℝ)) ((M : ℝ) * (u2 : ℝ)) (by nlinarith only [hu12r, hMpos])
    have hV := card_int_Icc_real_bounds ((M : ℝ) * (v1 : ℝ)) ((M : ℝ) * (v2 : ℝ)) (by nlinarith only [hv12r, hMpos])
    have hB_lo : (M : ℝ) ^ 2 * (((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ))) -
        2 * ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) * (M : ℝ) ≤ (B_mid.card : ℝ) := by
      dsimp only [B_mid]; rw [card_realBox, Nat.cast_mul]
      set aM := (M : ℝ) * ((u2 : ℝ) - (u1 : ℝ))
      set bM := (M : ℝ) * ((v2 : ℝ) - (v1 : ℝ))
      have haM : 0 ≤ aM := by dsimp [aM]; nlinarith only [hu12r, hMpos]
      have hbM : 0 ≤ bM := by dsimp [bM]; nlinarith only [hv12r, hMpos]
      have hU1 : aM - 2 ≤ (((Finset.Icc ⌈(M : ℝ) * (u1 : ℝ)⌉ ⌊(M : ℝ) * (u2 : ℝ)⌋).card : ℕ) : ℝ) := by
        dsimp [aM]; linarith only [hU.1]
      have hV1 : bM - 2 ≤ (((Finset.Icc ⌈(M : ℝ) * (v1 : ℝ)⌉ ⌊(M : ℝ) * (v2 : ℝ)⌋).card : ℕ) : ℝ) := by
        dsimp [bM]; linarith only [hV.1]
      have hprod : aM * bM - 2 * (aM + bM) ≤ (((Finset.Icc ⌈(M : ℝ) * (u1 : ℝ)⌉ ⌊(M : ℝ) * (u2 : ℝ)⌋).card : ℕ) : ℝ) *
          (((Finset.Icc ⌈(M : ℝ) * (v1 : ℝ)⌉ ⌊(M : ℝ) * (v2 : ℝ)⌋).card : ℕ) : ℝ) := by
        by_cases ha2 : 2 ≤ aM
        · by_cases hb2 : 2 ≤ bM
          · have hmul := mul_le_mul hU1 hV1 (by linarith only [hb2]) (Nat.cast_nonneg _)
            nlinarith only [hmul]
          · have hnn : 0 ≤ (((Finset.Icc ⌈(M : ℝ) * (u1 : ℝ)⌉ ⌊(M : ℝ) * (u2 : ℝ)⌋).card : ℕ) : ℝ) *
              (((Finset.Icc ⌈(M : ℝ) * (v1 : ℝ)⌉ ⌊(M : ℝ) * (v2 : ℝ)⌋).card : ℕ) : ℝ) :=
              mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            nlinarith only [haM, hbM, hb2, hnn]
        · have hnn : 0 ≤ (((Finset.Icc ⌈(M : ℝ) * (u1 : ℝ)⌉ ⌊(M : ℝ) * (u2 : ℝ)⌋).card : ℕ) : ℝ) *
            (((Finset.Icc ⌈(M : ℝ) * (v1 : ℝ)⌉ ⌊(M : ℝ) * (v2 : ℝ)⌋).card : ℕ) : ℝ) :=
            mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          nlinarith only [haM, hbM, ha2, hnn]
      linarith only [hprod, show aM * bM - 2 * (aM + bM) =
        (M : ℝ) ^ 2 * (((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ))) -
        2 * ((u2 : ℝ) - (u1 : ℝ) + (v2 : ℝ) - (v1 : ℝ)) * (M : ℝ) by dsimp [aM, bM]; ring]
    have happrox := (abs_le.mp (hcard_union_approx S_ext hS_ext_sub M hM)).2
    linarith only [hB_lo, hcard_le, happrox,
      show (R : ℝ) ^ 2 * (80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20) =
        (R : ℝ) ^ 2 * (80 * Real.sqrt (N : ℝ)) * (M : ℝ) + (R : ℝ) ^ 2 * 20 by ring]
  · -- 4. Upper bound on L_ext
    refine hlim_le (K1 := 2 * (((u2 : ℝ) - (u1 : ℝ) + 4 * δ_box) + ((v2 : ℝ) - (v1 : ℝ) + 4 * δ_box)) +
        (R : ℝ) ^ 2 * (80 * Real.sqrt (N : ℝ)))
      (K2 := 4 + (R : ℝ) ^ 2 * 20) (by
        have : 0 ≤ ((u2 : ℝ) - (u1 : ℝ) + 4 * δ_box) + ((v2 : ℝ) - (v1 : ℝ) + 4 * δ_box) := by
          linarith only [hu12r, hv12r, hδpos]
        positivity)
      (by positivity) fun M hM => ?_
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    let B_out := realBox ((M : ℝ) * ((u1 : ℝ) - 2 * δ_box)) ((M : ℝ) * ((u2 : ℝ) + 2 * δ_box))
      ((M : ℝ) * ((v1 : ℝ) - 2 * δ_box)) ((M : ℝ) * ((v2 : ℝ) + 2 * δ_box))
    have hsub : S_ext.biUnion (cellM M) ⊆ B_out := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨p, hp, hxp⟩
      rcases Finset.mem_filter.mp hp with ⟨hp_rng, h1, h2, h3, h4⟩
      obtain ⟨hox, hoy⟩ := hcell_osc M hM p hp_rng x hxp
      rcases abs_le.mp hox with ⟨hox1, hox2⟩
      rcases abs_le.mp hoy with ⟨hoy1, hoy2⟩
      exact mem_realBox.mpr ⟨by rw [mul_comm]; exact (le_div_iff₀ hMpos).mp (by linarith only [h1, hox1]),
        by rw [mul_comm]; exact (div_le_iff₀ hMpos).mp (by linarith only [h2, hox2]),
        by rw [mul_comm]; exact (le_div_iff₀ hMpos).mp (by linarith only [h3, hoy1]),
        by rw [mul_comm]; exact (div_le_iff₀ hMpos).mp (by linarith only [h4, hoy2])⟩
    have hcard_le : ((S_ext.biUnion (cellM M)).card : ℝ) ≤ (B_out.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hU := card_int_Icc_real_bounds ((M : ℝ) * ((u1 : ℝ) - 2 * δ_box)) ((M : ℝ) * ((u2 : ℝ) + 2 * δ_box))
      (by nlinarith only [hu12r, hδpos, hMpos])
    have hV := card_int_Icc_real_bounds ((M : ℝ) * ((v1 : ℝ) - 2 * δ_box)) ((M : ℝ) * ((v2 : ℝ) + 2 * δ_box))
      (by nlinarith only [hv12r, hδpos, hMpos])
    have hB_hi : (B_out.card : ℝ) ≤ (M : ℝ) ^ 2 * (((u2 : ℝ) - (u1 : ℝ) + 4 * δ_box) * ((v2 : ℝ) - (v1 : ℝ) + 4 * δ_box)) +
        2 * (((u2 : ℝ) - (u1 : ℝ) + 4 * δ_box) + ((v2 : ℝ) - (v1 : ℝ) + 4 * δ_box)) * (M : ℝ) + 4 := by
      dsimp only [B_out]; rw [card_realBox, Nat.cast_mul]
      have hmul := mul_le_mul hU.2 hV.2 (Nat.cast_nonneg _) (by nlinarith only [hu12r, hδpos, hMpos])
      linarith only [hmul, show ((M : ℝ) * ((u2 : ℝ) + 2 * δ_box) - (M : ℝ) * ((u1 : ℝ) - 2 * δ_box) + 2) *
        ((M : ℝ) * ((v2 : ℝ) + 2 * δ_box) - (M : ℝ) * ((v1 : ℝ) - 2 * δ_box) + 2) =
        (M : ℝ) ^ 2 * (((u2 : ℝ) - (u1 : ℝ) + 4 * δ_box) * ((v2 : ℝ) - (v1 : ℝ) + 4 * δ_box)) +
        2 * (((u2 : ℝ) - (u1 : ℝ) + 4 * δ_box) + ((v2 : ℝ) - (v1 : ℝ) + 4 * δ_box)) * (M : ℝ) + 4 by ring]
    have happrox := (abs_le.mp (hcard_union_approx S_ext hS_ext_sub M hM)).1
    linarith only [happrox, hcard_le, hB_hi,
      show (R : ℝ) ^ 2 * (80 * (M : ℝ) * Real.sqrt (N : ℝ) + 20) =
        (R : ℝ) ^ 2 * (80 * Real.sqrt (N : ℝ)) * (M : ℝ) + (R : ℝ) ^ 2 * 20 by ring]

/-! ### Section 3: Main Theorem `box_siegel_walfisz` -/

set_option maxHeartbeats 4200000 in
/-- **Box Siegel-Walfisz Theorem for `QGold`**:
matches `BoxSiegelWalfiszProp` in `QGold2Shared.lean` identically. -/
theorem box_siegel_walfisz : BoxSiegelWalfiszProp := by
  intro A B hA hB
  let A' : ℝ := 2 * A + 1
  let B' : ℝ := 3 * B + 6
  have hA' : 0 < A' := by dsimp [A']; linarith only [hA]
  have hB' : 0 < B' := by dsimp [B']; linarith only [hB]
  obtain ⟨Csw, hCsw, hsw⟩ := qgold_sector_sw A' B' hA' hB'
  -- Threshold N₀ above which log N ≥ 2, (log N)^(B+2) ≤ √N / 100, and (log N)^(2A) ≤ (log (N/250))^(2A+1)
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (B + 2) (by norm_num : (0 : ℝ) < 1 / 4)
  have hev2 : ∀ᶠ x : ℝ in atTop, (100 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    filter_upwards [eventually_ge_atTop ((100 : ℝ) ^ 4)] with x hx
    have h := Real.rpow_le_rpow (by positivity) hx (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (100 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h; exact h
  have hev3 : ∀ᶠ x : ℝ in atTop,
      (62500 : ℝ) ≤ x ∧ Real.exp (max 4 ((2 : ℝ) ^ (2 * A + 1))) ≤ x :=
    (eventually_ge_atTop (62500 : ℝ)).and (eventually_ge_atTop _)
  have hev := hev1.and (hev2.and hev3)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 100000 ⌈X0⌉₊
  let Csmall : ℝ := (Real.log (N0 : ℝ) + 4) * (Real.log (N0 : ℝ)) ^ B
  let Cbig : ℝ := 8 * Csw * (2 : ℝ) ^ B' + 2 * 10 ^ 8
  refine ⟨max Csmall Cbig, lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro z hz hN10000 q hq hq_le u1 u2 v1 v2 hu1 hu12 hu2 hv1 hv12 hv2 b hcop
  set N : ℕ := qnorm z
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have htot_eq : qTotient (q : QGold) = qTotientNat q := qTotient_natCast hq
  have hq_ne : (q : QGold) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have htot_pos : (0 : ℝ) < (qTotientNat q : ℝ) := by rw [← htot_eq]; exact_mod_cast qTotient_pos hq_ne
  have htot_ge1 : (1 : ℝ) ≤ (qTotientNat q : ℝ) := by rw [← htot_eq]; exact_mod_cast qTotient_pos hq_ne
  have hrect_sub : rectBox u1 u2 v1 v2 ⊆ primeBox z := by
    intro x hx
    rcases mem_rectBox.mp hx with ⟨h1, h2, h3, h4⟩
    exact mem_primeBox.mpr ⟨hu1.trans h1, h2.trans hu2, hv1.trans h3, h4.trans hv2⟩
  have hside_u : ((u2 - u1 : ℤ) : ℝ) ≤ Real.sqrt (N : ℝ) / 20 := by
    have h1 : u2 - u1 ≤ 2 * (boxHalfWidth z : ℤ) := by omega
    have h1r : ((u2 - u1 : ℤ) : ℝ) ≤ 2 * (boxHalfWidth z : ℝ) := by exact_mod_cast h1
    have hL : (boxHalfWidth z : ℝ) ≤ Real.sqrt (N : ℝ) / 40 := Nat.floor_le (by positivity)
    linarith only [h1r, hL]
  have hside_v : ((v2 - v1 : ℤ) : ℝ) ≤ Real.sqrt (N : ℝ) / 20 := by
    have h1 : v2 - v1 ≤ 2 * (boxHalfWidth z : ℤ) := by omega
    have h1r : ((v2 - v1 : ℤ) : ℝ) ≤ 2 * (boxHalfWidth z : ℝ) := by exact_mod_cast h1
    have hL : (boxHalfWidth z : ℝ) ≤ Real.sqrt (N : ℝ) / 40 := Nat.floor_le (by positivity)
    linarith only [h1r, hL]
  have hu12r : (u1 : ℝ) ≤ (u2 : ℝ) := by exact_mod_cast hu12
  have hv12r : (v1 : ℝ) ≤ (v2 : ℝ) := by exact_mod_cast hv12
  have hcard_rect : (((rectBox u1 u2 v1 v2).card : ℕ) : ℝ) =
      (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) := by
    unfold rectBox
    rw [Finset.card_image_of_injective _ (fun p1 p2 h =>
      Prod.ext (congrArg QuadraticAlgebra.re h) (congrArg QuadraticAlgebra.im h)),
      Finset.card_product, Int.card_Icc, Int.card_Icc, Nat.cast_mul]
    have h1 : ((u2 + 1 - u1).toNat : ℝ) = ((u2 - u1 + 1 : ℤ) : ℝ) := by
      have : ((u2 + 1 - u1).toNat : ℤ) = u2 - u1 + 1 := by omega
      exact_mod_cast this
    have h2 : ((v2 + 1 - v1).toNat : ℝ) = ((v2 - v1 + 1 : ℤ) : ℝ) := by
      have : ((v2 + 1 - v1).toNat : ℤ) = v2 - v1 + 1 := by omega
      exact_mod_cast this
    rw [h1, h2]
  have harea_le_N : (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) ≤ (N : ℝ) := by
    have hsq100 : (100 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have h1 : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10000
      have h2 := Real.sqrt_le_sqrt h1
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2; exact h2
    have ha : ((u2 - u1 + 1 : ℤ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
      push_cast at hside_u ⊢; linarith only [hside_u, hsq100]
    have hb : ((v2 - v1 + 1 : ℤ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
      push_cast at hside_v ⊢; linarith only [hside_v, hsq100]
    have hnn1 : 0 ≤ ((u2 - u1 + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ u2 - u1 + 1)
    have hnn2 : 0 ≤ ((v2 - v1 + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ v2 - v1 + 1)
    calc _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := mul_le_mul ha hb hnn2 hsqN.le
      _ = (N : ℝ) := Real.mul_self_sqrt hNpos.le
  -- Constant c_phi = √8 / (2 log φ) ≤ 4
  have hcphi_pos : 0 < Real.sqrt 8 / (2 * Real.log phi) :=
    div_pos sqrt8_pos (mul_pos (by norm_num) (Real.log_pos one_lt_phi))
  have hcphi_le4 : Real.sqrt 8 / (2 * Real.log phi) ≤ 4 := by
    have hlogphi_ge : 1 / 2 ≤ Real.log phi := by
      have hphi_ge : (2 : ℝ) ≤ phi := by unfold phi; linarith only [sqrt8_gt_two]
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h := Real.exp_one_lt_d9
        have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [h, h2, Real.exp_pos (1 / 2 : ℝ)]
      have hlog := Real.log_le_log (Real.exp_pos _) (hexp.trans hphi_ge)
      rwa [Real.log_exp] at hlog
    have hsq5_lt : Real.sqrt 8 ≤ 3 := sqrt8_lt_three.le
    rw [div_le_iff₀ (by positivity)]
    linarith only [hlogphi_ge, hsq5_lt]
  -- Case 1: N ≤ N0 (absorb into Csmall)
  by_cases hsmall : N ≤ N0
  · have hsum_nn : 0 ≤ ∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : QGold) ∣ x - b), qLambda x :=
      Finset.sum_nonneg fun x _ => qLambda_nonneg x
    have hsum_le : ∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : QGold) ∣ x - b), qLambda x ≤
        (N : ℝ) * Real.log (N : ℝ) := by
      calc _ ≤ ∑ x ∈ rectBox u1 u2 v1 v2, qLambda x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => qLambda_nonneg _
        _ ≤ ∑ _x ∈ rectBox u1 u2 v1 v2, Real.log (N : ℝ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxp := hrect_sub hx
            have htp := isTP_of_mem_primeBox hz hN10000 hxp
            have hqn_le := qnorm_le_of_mem_primeBox hz hN10000 hxp
            have hgn_pos : (0 : ℝ) < (qnorm x : ℝ) := by exact_mod_cast (qnorm_pos_iff x).mpr htp.ne_zero
            exact (qLambda_le_log_qnorm htp.ne_zero).trans (Real.log_le_log hgn_pos (by exact_mod_cast hqn_le))
        _ = ((rectBox u1 u2 v1 v2).card : ℝ) * Real.log (N : ℝ) := by simp
        _ ≤ (N : ℝ) * Real.log (N : ℝ) := by rw [hcard_rect]; exact mul_le_mul_of_nonneg_right harea_le_N hlogN_pos.le
    have hmain_nn : 0 ≤ (Real.sqrt 8 / (2 * Real.log phi * (qTotientNat q : ℝ))) *
        (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) := by
      have h1 : 0 ≤ ((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ) :=
        mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ u2 - u1 + 1))
          (by exact_mod_cast (by omega : (0 : ℤ) ≤ v2 - v1 + 1))
      have h2 := Real.log_pos one_lt_phi
      have h3 := sqrt8_pos
      positivity
    have hmain_le : (Real.sqrt 8 / (2 * Real.log phi * (qTotientNat q : ℝ))) *
        (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) ≤ 4 * (N : ℝ) := by
      have hfac : Real.sqrt 8 / (2 * Real.log phi * (qTotientNat q : ℝ)) ≤ 4 := by
        rw [show Real.sqrt 8 / (2 * Real.log phi * (qTotientNat q : ℝ)) =
          (Real.sqrt 8 / (2 * Real.log phi)) / (qTotientNat q : ℝ) by ring]
        exact (div_le_self hcphi_pos.le htot_ge1).trans hcphi_le4
      have h1 : 0 ≤ ((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ) :=
        mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ u2 - u1 + 1))
          (by exact_mod_cast (by omega : (0 : ℤ) ≤ v2 - v1 + 1))
      exact (mul_le_mul hfac harea_le_N h1 (by norm_num)).trans_eq (by ring)
    have habs : |(∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : QGold) ∣ x - b), qLambda x) -
        (Real.sqrt 8 / (2 * Real.log phi * (qTotientNat q : ℝ))) *
          (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ))| ≤ (Real.log (N0 : ℝ) + 4) * (N : ℝ) := by
      have hlog_le : Real.log (N : ℝ) ≤ Real.log (N0 : ℝ) := Real.log_le_log hNpos (by exact_mod_cast hsmall)
      have h1 : (N : ℝ) * Real.log (N : ℝ) ≤ Real.log (N0 : ℝ) * (N : ℝ) := by nlinarith only [hlog_le, hNpos]
      rw [abs_le]; constructor <;> linarith only [hsum_nn, hsum_le, hmain_nn, hmain_le, h1, hNpos]
    have hlogB_le : (Real.log (N : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlogN_pos.le (Real.log_le_log hNpos (by exact_mod_cast hsmall)) hB.le
    calc _ ≤ (Real.log (N0 : ℝ) + 4) * (N : ℝ) := habs
      _ = ((Real.log (N0 : ℝ) + 4) * (Real.log (N : ℝ)) ^ B) * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
          field_simp [(Real.rpow_pos_of_pos hlogN_pos B).ne']
      _ ≤ Csmall * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hNpos.le) (by positivity)
          dsimp only [Csmall]
          have h1 : 0 < Real.log (N0 : ℝ) + 4 := by
            have : 0 < Real.log (N0 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N0))
            linarith only [this]
          exact mul_le_mul_of_nonneg_left hlogB_le h1.le
      _ ≤ max Csmall Cbig * (N : ℝ) / (Real.log (N : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hNpos.le) (by positivity)
  -- Case 2: N > N0 (full hyperbolic tiling + qgold_sector_sw)
  · push Not at hsmall
    have hN_ge_X0 : X0 ≤ (N : ℝ) := by
      have h1 : (⌈X0⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 100000 ⌈X0⌉₊
      have h2 : (N0 : ℝ) < (N : ℝ) := by exact_mod_cast hsmall
      linarith only [Nat.le_ceil X0, h1, h2]
    obtain ⟨hlog_N14, h100_N14, hN62500, hNexp⟩ := hX0 (N : ℝ) hN_ge_X0
    have hlog_ge_max : max 4 ((2 : ℝ) ^ (2 * A + 1)) ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hNexp; rwa [Real.log_exp] at this
    have hL4 : 4 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlog_ge_max
    have hL1 : 1 ≤ Real.log (N : ℝ) := by linarith only [hL4]
    let L : ℝ := Real.log (N : ℝ)
    let R : ℕ := ⌈L ^ (B + 2)⌉₊
    have hLB2_ge4 : 4 ≤ L ^ (B + 2) := by
      calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hL4 zero_le_one
        _ ≤ L ^ (B + 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hB])
    have hR_ge2 : 2 ≤ R := by
      have h1 : (2 : ℝ) ≤ (R : ℝ) := (show (2 : ℝ) ≤ L ^ (B + 2) by linarith only [hLB2_ge4]).trans (Nat.le_ceil _)
      exact_mod_cast h1
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hR_ge : L ^ (B + 2) ≤ (R : ℝ) := Nat.le_ceil _
    have hR_le_2 : (R : ℝ) ≤ 2 * L ^ (B + 2) := by
      have hlt : (R : ℝ) < L ^ (B + 2) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith only [hlt, hLB2_ge4]
    have hR_le_sqrt : (R : ℝ) ≤ Real.sqrt (N : ℝ) / 50 := by
      have h1 : L ^ (B + 2) ≤ Real.sqrt (N : ℝ) / 100 := by
        rw [Real.sqrt_eq_rpow, le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
        calc L ^ (B + 2) * 100 ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul hlog_N14 h100_N14 (by norm_num) (by positivity)
          _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
      linarith only [hR_le_2, h1]
    let Nlo : ℕ := N / 200
    let Nhi : ℕ := N / 2 + 1
    let nGrid : ℕ → ℕ := fun i => ⌊(Nlo : ℝ) + ((i : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ))⌋₊
    let θGrid : ℕ → ℝ := fun j => -1 + 3 * (j : ℝ) / (R : ℝ)
    let δ_box : ℝ := 1100 * Real.sqrt (N : ℝ) / (R : ℝ)
    let uC : ℕ × ℕ → ℝ := fun p => hypU (nGrid p.1 : ℝ) (θGrid p.2)
    let vC : ℕ × ℕ → ℝ := fun p => hypV (nGrid p.1 : ℝ) (θGrid p.2)
    let S_int : Finset (ℕ × ℕ) := (Finset.range R ×ˢ Finset.range R).filter fun p =>
      (u1 : ℝ) + δ_box ≤ uC p ∧ uC p ≤ (u2 : ℝ) - δ_box ∧
      (v1 : ℝ) + δ_box ≤ vC p ∧ vC p ≤ (v2 : ℝ) - δ_box
    let S_ext : Finset (ℕ × ℕ) := (Finset.range R ×ˢ Finset.range R).filter fun p =>
      (u1 : ℝ) - δ_box ≤ uC p ∧ uC p ≤ (u2 : ℝ) + δ_box ∧
      (v1 : ℝ) - δ_box ≤ vC p ∧ vC p ≤ (v2 : ℝ) + δ_box
    let cellArea : ℕ × ℕ → ℝ := fun p => ((nGrid (p.1 + 1) : ℝ) - (nGrid p.1 : ℝ)) * (θGrid (p.2 + 1) - θGrid p.2)
    let cell1 : ℕ × ℕ → Finset QGold := fun p =>
      qSector (nGrid (p.1 + 1) : ℝ) (θGrid p.2) (θGrid (p.2 + 1)) \
      qSector (nGrid p.1 : ℝ) (θGrid p.2) (θGrid (p.2 + 1))
    -- Area bounds from Section 2
    obtain ⟨hA_int_lo, hA_int_hi, hA_ext_lo, hA_ext_hi⟩ :=
      area_S_int_ext_bounds hz hN10000 hu1 hu12 hu2 hv1 hv12 hv2 hR_ge2 hR_le_sqrt
    -- Compare cell-sum of qLambda with rectBox sum via M = 1 inclusions
    have hNlo_ge : (N : ℝ) / 250 ≤ (Nlo : ℝ) := by
      have h2 : (N : ℝ) / 250 ≤ (N / 250 : ℕ) + 1 := by
        have h1r : (250 : ℝ) * ((N / 250 : ℕ) : ℝ) + ((N % 250 : ℕ) : ℝ) = (N : ℝ) := by
          exact_mod_cast Nat.div_add_mod N 250
        have hmr : ((N % 250 : ℕ) : ℝ) < 250 := by exact_mod_cast Nat.mod_lt N (by norm_num)
        linarith only [h1r, hmr]
      have h3r : ((N / 250 : ℕ) : ℝ) + 1 ≤ (Nlo : ℝ) := by exact_mod_cast (by dsimp [Nlo]; omega : N / 250 + 1 ≤ Nlo)
      linarith only [h2, h3r]
    have hNlo_lt : (Nlo : ℝ) < (N : ℝ) / 100 := by
      have h1 : (200 : ℝ) * (Nlo : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 200
      linarith only [h1, hNpos]
    have hNhi_gt : (N : ℝ) / 2 < (Nhi : ℝ) := by
      dsimp [Nhi]; push_cast
      have h1r : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Nat.div_add_mod N 2
      have hmr : ((N % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast Nat.mod_lt N (by norm_num)
      linarith only [h1r, hmr]
    have hNhi_le : (Nhi : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by dsimp [Nhi]; omega : Nhi ≤ N)
    have hNlo_le_Nhi : (Nlo : ℝ) ≤ (Nhi : ℝ) := by linarith only [hNlo_lt, hNhi_gt, hNpos]
    have hnGrid_bounds : ∀ i ≤ R, (N : ℝ) / 250 ≤ (nGrid i : ℝ) ∧ (nGrid i : ℝ) ≤ (N : ℝ) := fun i hi => by
      constructor
      · have h1 : Nlo ≤ nGrid i := Nat.le_floor (by
          have hnn : 0 ≤ ((i : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ)) :=
            mul_nonneg (by positivity) (by linarith only [hNlo_le_Nhi])
          linarith only [hnn])
        exact hNlo_ge.trans (by exact_mod_cast h1)
      · have h1 : nGrid i ≤ Nhi := Nat.floor_le_of_le (by
          have hle : (i : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast hi)
          nlinarith only [hle, hNlo_le_Nhi])
        exact (show (nGrid i : ℝ) ≤ (Nhi : ℝ) by exact_mod_cast h1).trans hNhi_le
    have hnGrid_mono : ∀ i ≤ R, nGrid i ≤ nGrid (i + 1) := fun i _ => by
      dsimp [nGrid]; refine Nat.floor_mono ?_
      have hle : (i : ℝ) / (R : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (R : ℝ) :=
        div_le_div_of_nonneg_right (by push_cast; linarith only) hRpos.le
      nlinarith only [hle, hNlo_le_Nhi]
    have hnGrid_step : ∀ i < R, (nGrid (i + 1) : ℝ) - (nGrid i : ℝ) ≤ 2 * (N : ℝ) / (R : ℝ) := fun i _ => by
      dsimp [nGrid]
      have hhi := Nat.floor_le (a := (Nlo : ℝ) + (((i + 1 : ℕ) : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ))) (by
        have : 0 ≤ (Nhi : ℝ) - (Nlo : ℝ) := by linarith only [hNlo_le_Nhi]
        positivity)
      have hlo := Nat.sub_one_lt_floor ((Nlo : ℝ) + ((i : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ)))
      have hdiff : ((Nlo : ℝ) + (((i + 1 : ℕ) : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ))) -
          ((Nlo : ℝ) + ((i : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ))) = ((Nhi : ℝ) - (Nlo : ℝ)) / (R : ℝ) := by
        push_cast; ring
      have h1_le : (1 : ℝ) ≤ (N : ℝ) / (R : ℝ) := by
        rw [one_le_div hRpos]
        have hsq_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
          rw [Real.sqrt_le_left hNpos.le]; nlinarith only [hNpos, show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N)]
        linarith only [hR_le_sqrt, hsq_le, hsqN]
      have hsub_le : ((Nhi : ℝ) - (Nlo : ℝ)) / (R : ℝ) ≤ (N : ℝ) / (R : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hNhi_le, Nat.cast_nonneg (α := ℝ) Nlo]) hRpos.le
      linarith only [hhi, hlo, hdiff, h1_le, hsub_le, show 2 * (N : ℝ) / (R : ℝ) = 2 * ((N : ℝ) / (R : ℝ)) by ring]
    have hθ_bounds : ∀ j ≤ R, -1 ≤ θGrid j ∧ θGrid j ≤ 2 := fun j hj => by
      dsimp [θGrid]
      have h1 : (0 : ℝ) ≤ (j : ℝ) / (R : ℝ) := by positivity
      have h2 : (j : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast hj)
      have h3 : 3 * (j : ℝ) / (R : ℝ) = 3 * ((j : ℝ) / (R : ℝ)) := by ring
      constructor <;> linarith only [h1, h2, h3]
    have hθ_step : ∀ j : ℕ, θGrid (j + 1) - θGrid j = 3 / (R : ℝ) := fun j => by dsimp [θGrid]; push_cast; ring
    have hmem_cell1 : ∀ p ∈ Finset.range R ×ˢ Finset.range R, ∀ x : QGold,
        x ∈ cell1 p ↔ IsTP x ∧ (nGrid p.1 : ℝ) < (qnorm x : ℝ) ∧
          (qnorm x : ℝ) ≤ (nGrid (p.1 + 1) : ℝ) ∧ θGrid p.2 ≤ theta x ∧ theta x < θGrid (p.2 + 1) := by
      intro p hp x
      have hj : p.2 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      have hθa : -2 ≤ θGrid p.2 := by linarith only [(hθ_bounds p.2 hj.le).1]
      have hθb := (hθ_bounds (p.2 + 1) hj).2
      dsimp only [cell1]
      rw [Finset.mem_sdiff, mem_qSector (Nat.cast_nonneg _) hθa hθb, mem_qSector (Nat.cast_nonneg _) hθa hθb]
      constructor
      · rintro ⟨⟨htp, hle, hta, htb⟩, hnot⟩
        exact ⟨htp, by by_contra h; push Not at h; exact hnot ⟨htp, h, hta, htb⟩, hle, hta, htb⟩
      · rintro ⟨htp, hgt, hle, hta, htb⟩
        exact ⟨⟨htp, hle, hta, htb⟩, fun h => by linarith only [hgt, h.2.1]⟩
    have hcell1_osc : ∀ p ∈ Finset.range R ×ˢ Finset.range R, ∀ x ∈ cell1 p,
        |(x.re : ℝ) - uC p| ≤ δ_box ∧ |(x.im : ℝ) - vC p| ≤ δ_box := by
      intro p hp x hx
      have hi : p.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      have hj : p.2 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      obtain ⟨htp, hgt, hle, hta, htb⟩ := (hmem_cell1 p hp x).mp hx
      obtain ⟨hgi_lo, hgi_hi⟩ := hnGrid_bounds p.1 hi.le
      obtain ⟨_, hgi1_hi⟩ := hnGrid_bounds (p.1 + 1) hi
      obtain ⟨hθj_lo, hθj_hi⟩ := hθ_bounds p.2 hj.le
      obtain ⟨_, hθj1_hi⟩ := hθ_bounds (p.2 + 1) hj
      have hlip := hypUV_lipschitz hNpos (by linarith only [hgi_lo, hgt]) (hle.trans hgi1_hi)
        hgi_lo hgi_hi (hθj_lo.trans hta) (htb.le.trans hθj1_hi) hθj_lo hθj_hi
      have huv := hypUV_of_isTP htp le_rfl
      simp only [Nat.cast_one, one_pow, div_one] at huv
      rw [← huv.1, ← huv.2]
      have hdr : |(qnorm x : ℝ) - (nGrid p.1 : ℝ)| ≤ 2 * (N : ℝ) / (R : ℝ) := by
        rw [abs_of_nonneg (by linarith only [hgt])]
        exact (by linarith only [hle] : (qnorm x : ℝ) - (nGrid p.1 : ℝ) ≤ (nGrid (p.1 + 1) : ℝ) - (nGrid p.1 : ℝ)).trans (hnGrid_step p.1 hi)
      have hdθ : |theta x - θGrid p.2| ≤ 3 / (R : ℝ) := by
        rw [abs_of_nonneg (by linarith only [hta])]; linarith only [htb, hθ_step p.2]
      have hcomb : 400 / Real.sqrt (N : ℝ) * |(qnorm x : ℝ) - (nGrid p.1 : ℝ)| +
          100 * Real.sqrt (N : ℝ) * |theta x - θGrid p.2| ≤ δ_box := by
        have h1 : 400 / Real.sqrt (N : ℝ) * |(qnorm x : ℝ) - (nGrid p.1 : ℝ)| ≤ 800 * Real.sqrt (N : ℝ) / (R : ℝ) := by
          calc _ ≤ 400 / Real.sqrt (N : ℝ) * (2 * (N : ℝ) / (R : ℝ)) := mul_le_mul_of_nonneg_left hdr (by positivity)
            _ = 800 * ((N : ℝ) / Real.sqrt (N : ℝ)) / (R : ℝ) := by ring
            _ = 800 * Real.sqrt (N : ℝ) / (R : ℝ) := by rw [Real.div_sqrt]
        have h2 : 100 * Real.sqrt (N : ℝ) * |theta x - θGrid p.2| ≤ 300 * Real.sqrt (N : ℝ) / (R : ℝ) := by
          calc _ ≤ 100 * Real.sqrt (N : ℝ) * (3 / (R : ℝ)) := mul_le_mul_of_nonneg_left hdθ (by positivity)
            _ = 300 * Real.sqrt (N : ℝ) / (R : ℝ) := by ring
        dsimp only [δ_box]
        linarith only [h1, h2, show 1100 * Real.sqrt (N : ℝ) / (R : ℝ) =
          800 * Real.sqrt (N : ℝ) / (R : ℝ) + 300 * Real.sqrt (N : ℝ) / (R : ℝ) by ring]
      exact ⟨hlip.1.trans hcomb, hlip.2.trans hcomb⟩
    have hdisj_cell1 : Set.PairwiseDisjoint ((Finset.range R ×ˢ Finset.range R : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) cell1 := by
      intro p1 hp1 p2 hp2 hne
      have hp1' : p1 ∈ Finset.range R ×ˢ Finset.range R := Finset.mem_coe.mp hp1
      have hp2' : p2 ∈ Finset.range R ×ˢ Finset.range R := Finset.mem_coe.mp hp2
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      obtain ⟨_, hgt1, hle1, hta1, htb1⟩ := (hmem_cell1 p1 hp1' x).mp hx1
      obtain ⟨_, hgt2, hle2, hta2, htb2⟩ := (hmem_cell1 p2 hp2' x).mp hx2
      have hi1 : p1.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp1').1
      have hi2 : p2.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp2').1
      have heq1 : p1.1 = p2.1 := by
        by_contra hne1; rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · have hmon : nGrid (p1.1 + 1) ≤ nGrid p2.1 := by
            dsimp [nGrid]; refine Nat.floor_mono ?_
            have : ((p1.1 + 1 : ℕ) : ℝ) / (R : ℝ) ≤ (p2.1 : ℝ) / (R : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast (by omega : p1.1 + 1 ≤ p2.1)) hRpos.le
            nlinarith only [this, hNlo_le_Nhi]
          have : (nGrid (p1.1 + 1) : ℝ) ≤ (nGrid p2.1 : ℝ) := by exact_mod_cast hmon
          linarith only [hle1, hgt2, this]
        · have hmon : nGrid (p2.1 + 1) ≤ nGrid p1.1 := by
            dsimp [nGrid]; refine Nat.floor_mono ?_
            have : ((p2.1 + 1 : ℕ) : ℝ) / (R : ℝ) ≤ (p1.1 : ℝ) / (R : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast (by omega : p2.1 + 1 ≤ p1.1)) hRpos.le
            nlinarith only [this, hNlo_le_Nhi]
          have : (nGrid (p2.1 + 1) : ℝ) ≤ (nGrid p1.1 : ℝ) := by exact_mod_cast hmon
          linarith only [hle2, hgt1, this]
      have heq2 : p1.2 = p2.2 := by
        by_contra hne2; rcases lt_or_gt_of_ne hne2 with hlt | hgt
        · have : θGrid (p1.2 + 1) ≤ θGrid p2.2 := by
            dsimp [θGrid]
            have : ((p1.2 + 1 : ℕ) : ℝ) ≤ (p2.2 : ℝ) := by exact_mod_cast (by omega : p1.2 + 1 ≤ p2.2)
            linarith only [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 3)) hRpos.le]
          linarith only [htb1, hta2, this]
        · have : θGrid (p2.2 + 1) ≤ θGrid p1.2 := by
            dsimp [θGrid]
            have : ((p2.2 + 1 : ℕ) : ℝ) ≤ (p1.2 : ℝ) := by exact_mod_cast (by omega : p2.2 + 1 ≤ p1.2)
            linarith only [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 3)) hRpos.le]
          linarith only [htb2, hta1, this]
      exact hne (Prod.ext heq1 heq2)
    have hsub_int : S_int.biUnion (fun p => (cell1 p).filter (fun x => (q : QGold) ∣ x - b)) ⊆
        (rectBox u1 u2 v1 v2).filter (fun x => (q : QGold) ∣ x - b) := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨p, hp, hxp⟩
      rcases Finset.mem_filter.mp hxp with ⟨hxc, hdvd⟩
      rcases Finset.mem_filter.mp hp with ⟨hp_rng, h1, h2, h3, h4⟩
      obtain ⟨hox, hoy⟩ := hcell1_osc p hp_rng x hxc
      rcases abs_le.mp hox with ⟨hox1, hox2⟩
      rcases abs_le.mp hoy with ⟨hoy1, hoy2⟩
      refine Finset.mem_filter.mpr ⟨mem_rectBox.mpr ⟨?_, ?_, ?_, ?_⟩, hdvd⟩
      · exact_mod_cast (show (u1 : ℝ) ≤ (x.re : ℝ) by linarith only [h1, hox1])
      · exact_mod_cast (show (x.re : ℝ) ≤ (u2 : ℝ) by linarith only [h2, hox2])
      · exact_mod_cast (show (v1 : ℝ) ≤ (x.im : ℝ) by linarith only [h3, hoy1])
      · exact_mod_cast (show (x.im : ℝ) ≤ (v2 : ℝ) by linarith only [h4, hoy2])
    have hsub_ext : (rectBox u1 u2 v1 v2).filter (fun x => (q : QGold) ∣ x - b) ⊆
        S_ext.biUnion (fun p => (cell1 p).filter (fun x => (q : QGold) ∣ x - b)) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxr, hdvd⟩
      rcases mem_rectBox.mp hxr with ⟨hx1, hx2, hy1, hy2⟩
      have hsc := scaled_primeBox_hyperbolic_bounds hz hN10000 (M := 1) le_rfl
        (by simp only [Nat.cast_one, one_mul]; exact_mod_cast hu1.trans hx1)
        (by simp only [Nat.cast_one, one_mul]; exact_mod_cast hx2.trans hu2)
        (by simp only [Nat.cast_one, one_mul]; exact_mod_cast hv1.trans hy1)
        (by simp only [Nat.cast_one, one_mul]; exact_mod_cast hy2.trans hv2)
      simp only [Nat.cast_one, one_pow, one_mul] at hsc
      rcases hsc with ⟨htp, hqn_lo, hqn_hi, hth_lo, hth_hi⟩
      have hnGrid_0 : nGrid 0 = Nlo := by dsimp [nGrid]; simp
      have hnGrid_R : nGrid R = Nhi := by
        dsimp [nGrid]; rw [div_self hRpos.ne', one_mul, add_sub_cancel, Nat.floor_natCast]
      have hr_gt0 : (nGrid 0 : ℝ) < (qnorm x : ℝ) := by rw [hnGrid_0]; linarith only [hNlo_lt, hqn_lo]
      have hr_leR : (qnorm x : ℝ) ≤ (nGrid R : ℝ) := by rw [hnGrid_R]; linarith only [hNhi_gt, hqn_hi]
      let T := (Finset.range (R + 1)).filter (fun k => (nGrid k : ℝ) < (qnorm x : ℝ))
      have h0T : 0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr_gt0⟩
      let i := T.max' ⟨0, h0T⟩
      have hiT : i ∈ T := Finset.max'_mem T ⟨0, h0T⟩
      rcases Finset.mem_filter.mp hiT with ⟨hi_rng, hi_lt⟩
      have hi_ltR : i < R := by
        have hleR : i ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_rng)
        by_contra hge; have heq : i = R := by omega
        rw [heq] at hi_lt; linarith only [hi_lt, hr_leR]
      have hi_le1 : (qnorm x : ℝ) ≤ (nGrid (i + 1) : ℝ) := by
        by_contra hnot; push Not at hnot
        have hmem1 : i + 1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
        have hle := Finset.le_max' T (i + 1) hmem1; omega
      let j : ℕ := ⌊(theta x + 1) * (R : ℝ) / 3⌋₊
      have hj_lt : j < R := by
        have h1 : (theta x + 1) * (R : ℝ) / 3 < (R : ℝ) := by
          rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]; nlinarith only [hth_hi, hRpos]
        exact (Nat.floor_lt (by
          have : 0 ≤ theta x + 1 := by linarith only [hth_lo]
          positivity)).mpr h1
      have hj1 : θGrid j ≤ theta x := by
        dsimp only [θGrid, j]
        have hfl := Nat.floor_le (a := (theta x + 1) * (R : ℝ) / 3) (by
          have : 0 ≤ theta x + 1 := by linarith only [hth_lo]
          positivity)
        have h1 : 3 * (⌊(theta x + 1) * (R : ℝ) / 3⌋₊ : ℝ) / (R : ℝ) ≤ theta x + 1 := by
          rw [div_le_iff₀ hRpos]; linarith only [hfl]
        linarith only [h1]
      have hj2 : theta x < θGrid (j + 1) := by
        dsimp only [θGrid, j]; push_cast
        have hfl := Nat.lt_floor_add_one ((theta x + 1) * (R : ℝ) / 3)
        have h1 : theta x + 1 < 3 * ((⌊(theta x + 1) * (R : ℝ) / 3⌋₊ : ℝ) + 1) / (R : ℝ) := by
          rw [lt_div_iff₀ hRpos]; linarith only [hfl]
        linarith only [h1]
      have hp_rng : (i, j) ∈ Finset.range R ×ˢ Finset.range R :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi_ltR, Finset.mem_range.mpr hj_lt⟩
      have hxc : x ∈ cell1 (i, j) := (hmem_cell1 (i, j) hp_rng x).mpr ⟨htp, hi_lt, hi_le1, hj1, hj2⟩
      obtain ⟨hox, hoy⟩ := hcell1_osc (i, j) hp_rng x hxc
      rcases abs_le.mp hox with ⟨hox1, hox2⟩
      rcases abs_le.mp hoy with ⟨hoy1, hoy2⟩
      have hx1r : (u1 : ℝ) ≤ (x.re : ℝ) := by exact_mod_cast hx1
      have hx2r : (x.re : ℝ) ≤ (u2 : ℝ) := by exact_mod_cast hx2
      have hy1r : (v1 : ℝ) ≤ (x.im : ℝ) := by exact_mod_cast hy1
      have hy2r : (x.im : ℝ) ≤ (v2 : ℝ) := by exact_mod_cast hy2
      exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hp_rng,
        by linarith only [hx1r, hox2], by linarith only [hx2r, hox1],
        by linarith only [hy1r, hoy2], by linarith only [hy2r, hoy1]⟩,
        Finset.mem_filter.mpr ⟨hxc, hdvd⟩⟩
    -- Apply qgold_sector_sw to every cell p ∈ Finset.range R ×ˢ Finset.range R
    have hcell_sw : ∀ p ∈ Finset.range R ×ˢ Finset.range R,
        |(∑ x ∈ (cell1 p).filter (fun x => (q : QGold) ∣ x - b), qLambda x) -
          cellArea p / (qTotientNat q : ℝ)| ≤
          2 * Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B' := by
      intro p hp
      have hi : p.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      have hj : p.2 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      have hθa := (hθ_bounds p.2 hj.le).1
      have hθa2 : -2 ≤ θGrid p.2 := by linarith only [hθa]
      have hθb := (hθ_bounds (p.2 + 1) hj).2
      have hθab : θGrid p.2 ≤ θGrid (p.2 + 1) := by
        have : (0 : ℝ) ≤ 3 / (R : ℝ) := by positivity
        linarith only [hθ_step p.2, this]
      have hlog_ge : ∀ i ≤ R, 2 ≤ nGrid i ∧ L / 2 ≤ Real.log (nGrid i : ℝ) ∧
          (qnorm (q : QGold) : ℝ) ≤ (Real.log (nGrid i : ℝ)) ^ A' := by
        intro i hi'
        obtain ⟨hlo, _⟩ := hnGrid_bounds i hi'
        have hge250 : (250 : ℝ) ≤ (nGrid i : ℝ) := by linarith only [hlo, hN62500]
        have hge2 : 2 ≤ nGrid i := by exact_mod_cast (show (2 : ℝ) ≤ (nGrid i : ℝ) by linarith only [hge250])
        have hsqrtN_le : Real.sqrt (N : ℝ) ≤ (nGrid i : ℝ) := by
          have h1 : (250 : ℝ) ≤ Real.sqrt (N : ℝ) := by
            have := Real.sqrt_le_sqrt hN62500
            rw [show (62500 : ℝ) = 250 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this; exact this
          have h2 : Real.sqrt (N : ℝ) * 250 ≤ (N : ℝ) := by
            have := Real.mul_self_sqrt hNpos.le; nlinarith only [h1, this, hsqN]
          linarith only [hlo, h2]
        have hlog_half : L / 2 ≤ Real.log (nGrid i : ℝ) := by
          have h1 := Real.log_le_log hsqN hsqrtN_le
          rw [Real.log_sqrt hNpos.le] at h1; exact h1
        have hlog_pos : 0 < Real.log (nGrid i : ℝ) := by linarith only [hlog_half, hL4]
        have hqnorm_eq : (qnorm (q : QGold) : ℝ) = (q : ℝ) ^ 2 := by
          have h1 : qnorm (q : QGold) = q ^ 2 := by
            rw [qnorm, QuadraticAlgebra.norm_def]
            have hre : ((q : QGold)).re = (q : ℤ) := rfl
            have him : ((q : QGold)).im = 0 := rfl
            rw [hre, him]; simp only [mul_zero, sub_zero, add_zero, sq]
            rw [← Int.natCast_mul, Int.natAbs_natCast]
          exact_mod_cast h1
        have hq2_le : (qnorm (q : QGold) : ℝ) ≤ L ^ (2 * A) := by
          rw [hqnorm_eq]
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le 2
          rw [← Real.rpow_natCast (L ^ A) 2, ← Real.rpow_mul hlogN_pos.le] at h1
          simpa only [show A * ((2 : ℕ) : ℝ) = 2 * A by push_cast; ring] using h1
        have hL_to_log : L ^ (2 * A) ≤ (Real.log (nGrid i : ℝ)) ^ A' := by
          have h2A : (2 : ℝ) ^ (2 * A) ≤ Real.log (nGrid i : ℝ) := by
            have h1 : (2 : ℝ) ^ (2 * A + 1) ≤ L := (le_max_right _ _).trans hlog_ge_max
            rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)] at h1
            linarith only [h1, hlog_half]
          calc L ^ (2 * A) ≤ (2 * Real.log (nGrid i : ℝ)) ^ (2 * A) :=
                Real.rpow_le_rpow hlogN_pos.le (by linarith only [hlog_half]) (by positivity)
            _ = (2 : ℝ) ^ (2 * A) * (Real.log (nGrid i : ℝ)) ^ (2 * A) :=
                Real.mul_rpow (by norm_num) hlog_pos.le
            _ ≤ Real.log (nGrid i : ℝ) * (Real.log (nGrid i : ℝ)) ^ (2 * A) :=
                mul_le_mul_of_nonneg_right h2A (by positivity)
            _ = (Real.log (nGrid i : ℝ)) ^ A' := by
                rw [mul_comm, ← Real.rpow_add_one hlog_pos.ne']
        exact ⟨hge2, hlog_half, hq2_le.trans hL_to_log⟩
      obtain ⟨hg1_2, hg1_log, hg1_q⟩ := hlog_ge (p.1 + 1) hi
      obtain ⟨hg0_2, hg0_log, hg0_q⟩ := hlog_ge p.1 hi.le
      have hsw1 := hsw (nGrid (p.1 + 1)) hg1_2 (q : QGold) hq_ne hg1_q b hcop (θGrid p.2) (θGrid (p.2 + 1)) hθa hθab hθb
      have hsw0 := hsw (nGrid p.1) hg0_2 (q : QGold) hq_ne hg0_q b hcop (θGrid p.2) (θGrid (p.2 + 1)) hθa hθab hθb
      rw [htot_eq] at hsw1 hsw0
      have hsub_s : (qSector (nGrid p.1 : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : QGold) ∣ x - b) ⊆
          (qSector (nGrid (p.1 + 1) : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : QGold) ∣ x - b) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxs, hdvd⟩
        rw [mem_qSector (Nat.cast_nonneg _) hθa2 hθb] at hxs
        have hmon : (nGrid p.1 : ℝ) ≤ (nGrid (p.1 + 1) : ℝ) := by exact_mod_cast hnGrid_mono p.1 hi.le
        exact Finset.mem_filter.mpr ⟨(mem_qSector (Nat.cast_nonneg _) hθa2 hθb).mpr
          ⟨hxs.1, hxs.2.1.trans hmon, hxs.2.2⟩, hdvd⟩
      have hfilt_diff : (cell1 p).filter (fun x => (q : QGold) ∣ x - b) =
          (qSector (nGrid (p.1 + 1) : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : QGold) ∣ x - b) \
          (qSector (nGrid p.1 : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : QGold) ∣ x - b) := by
        ext x
        dsimp only [cell1]
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun h => ⟨⟨h.1.1,h.2⟩, fun hu => h.1.2 hu.1⟩,
          fun h => ⟨⟨h.1.1,fun hu => h.2 ⟨hu,h.1.2⟩⟩,h.1.2⟩⟩
      have hsum_diff : ∑ x ∈ (cell1 p).filter (fun x => (q : QGold) ∣ x - b), qLambda x =
          (∑ x ∈ (qSector (nGrid (p.1 + 1) : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : QGold) ∣ x - b), qLambda x) -
          (∑ x ∈ (qSector (nGrid p.1 : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : QGold) ∣ x - b), qLambda x) := by
        rw [hfilt_diff]
        have := Finset.sum_sdiff hsub_s (f := qLambda)
        linarith only [this]
      have herr_le : ∀ i ≤ R, Csw * (nGrid i : ℝ) / (Real.log (nGrid i : ℝ)) ^ B' ≤
          Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B' := fun i hi' => by
        obtain ⟨_, hlog_h, _⟩ := hlog_ge i hi'
        have hleN := (hnGrid_bounds i hi').2
        have hpow : (L / 2) ^ B' ≤ (Real.log (nGrid i : ℝ)) ^ B' :=
          Real.rpow_le_rpow (by positivity) hlog_h hB'.le
        calc Csw * (nGrid i : ℝ) / (Real.log (nGrid i : ℝ)) ^ B'
            ≤ Csw * (N : ℝ) / (L / 2) ^ B' :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hleN hCsw.le) (by positivity) hpow
          _ = Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B' := by
              have hLpos : 0 < L := hlogN_pos
              rw [Real.div_rpow hLpos.le (by norm_num)]
              field_simp [(Real.rpow_pos_of_pos hLpos B').ne']
      rw [hsum_diff]
      have hrew : (∑ x ∈ (qSector (nGrid (p.1 + 1) : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : QGold) ∣ x - b), qLambda x) -
            (∑ x ∈ (qSector (nGrid p.1 : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : QGold) ∣ x - b), qLambda x) -
            cellArea p / (qTotientNat q : ℝ) =
          ((∑ x ∈ (qSector (nGrid (p.1 + 1) : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : QGold) ∣ x - b), qLambda x) -
            (θGrid (p.2 + 1) - θGrid p.2) * (nGrid (p.1 + 1) : ℝ) / (qTotientNat q : ℝ)) -
          ((∑ x ∈ (qSector (nGrid p.1 : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : QGold) ∣ x - b), qLambda x) -
            (θGrid (p.2 + 1) - θGrid p.2) * (nGrid p.1 : ℝ) / (qTotientNat q : ℝ)) := by
        dsimp only [cellArea]; ring
      rw [hrew]
      have htri := abs_sub
        ((∑ x ∈ (qSector (nGrid (p.1 + 1) : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : QGold) ∣ x - b), qLambda x) -
          (θGrid (p.2 + 1) - θGrid p.2) * (nGrid (p.1 + 1) : ℝ) / (qTotientNat q : ℝ))
        ((∑ x ∈ (qSector (nGrid p.1 : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : QGold) ∣ x - b), qLambda x) -
          (θGrid (p.2 + 1) - θGrid p.2) * (nGrid p.1 : ℝ) / (qTotientNat q : ℝ))
      have he1 := hsw1.trans (herr_le (p.1 + 1) hi)
      have he0 := hsw0.trans (herr_le p.1 hi.le)
      linarith only [htri, he1, he0,
        show 2 * Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B' =
          Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B' + Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B' by ring]
    -- Sum hcell_sw over any S ⊆ range R ×ˢ range R
    have hsum_cells_sw : ∀ S : Finset (ℕ × ℕ), S ⊆ Finset.range R ×ˢ Finset.range R →
        |(∑ x ∈ S.biUnion (fun p => (cell1 p).filter (fun x => (q : QGold) ∣ x - b)), qLambda x) -
          (∑ p ∈ S, cellArea p) / (qTotientNat q : ℝ)| ≤
          8 * Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B := by
      intro S hS
      have hdisjS : Set.PairwiseDisjoint (S : Set (ℕ × ℕ))
          (fun p => (cell1 p).filter (fun x => (q : QGold) ∣ x - b)) := by
        intro p1 hp1 p2 hp2 hne
        exact (hdisj_cell1 (Finset.mem_coe.mpr (hS (Finset.mem_coe.mp hp1)))
          (Finset.mem_coe.mpr (hS (Finset.mem_coe.mp hp2))) hne).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [Finset.sum_biUnion hdisjS, Finset.sum_div, ← Finset.sum_sub_distrib]
      have hcardS : (S.card : ℝ) ≤ 4 * L ^ (2 * B + 4) := by
        have h1 : S.card ≤ (Finset.range R ×ˢ Finset.range R).card := Finset.card_le_card hS
        rw [Finset.card_product, Finset.card_range] at h1
        have h1r : (S.card : ℝ) ≤ (R : ℝ) ^ 2 := by
          have : (S.card : ℝ) ≤ (R : ℝ) * (R : ℝ) := by exact_mod_cast h1
          linarith only [this, show (R : ℝ) * (R : ℝ) = (R : ℝ) ^ 2 by ring]
        have h2 : (R : ℝ) ^ 2 ≤ 4 * L ^ (2 * B + 4) := by
          have h := pow_le_pow_left₀ hRpos.le hR_le_2 2
          rw [mul_pow, ← Real.rpow_natCast (L ^ (B + 2)) 2, ← Real.rpow_mul hlogN_pos.le] at h
          simpa only [show (B + 2) * ((2 : ℕ) : ℝ) = 2 * B + 4 by push_cast; ring,
            show (2 : ℝ) ^ 2 = 4 by norm_num] using h
        exact h1r.trans h2
      calc |∑ p ∈ S, ((∑ x ∈ (cell1 p).filter (fun x => (q : QGold) ∣ x - b), qLambda x) -
              cellArea p / (qTotientNat q : ℝ))|
          ≤ ∑ p ∈ S, |(∑ x ∈ (cell1 p).filter (fun x => (q : QGold) ∣ x - b), qLambda x) -
              cellArea p / (qTotientNat q : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ S, (2 * Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B') := Finset.sum_le_sum fun p hp => hcell_sw p (hS hp)
        _ = (S.card : ℝ) * (2 * Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B') := by simp
        _ ≤ (4 * L ^ (2 * B + 4)) * (2 * Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B') :=
            mul_le_mul_of_nonneg_right hcardS (by positivity)
        _ = 8 * Csw * (2 : ℝ) ^ B' * (N : ℝ) * (L ^ (2 * B + 4) / L ^ B') := by ring
        _ ≤ 8 * Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B := by
            rw [div_eq_mul_inv (8 * Csw * (2 : ℝ) ^ B' * (N : ℝ)) (L ^ B)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.rpow_add hlogN_pos]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [B']; linarith only [hB])
    have hsw_int := (abs_le.mp (hsum_cells_sw S_int (Finset.filter_subset _ _))).1
    have hsw_ext := (abs_le.mp (hsum_cells_sw S_ext (Finset.filter_subset _ _))).2
    have hmono_int : ∑ x ∈ S_int.biUnion (fun p => (cell1 p).filter (fun x => (q : QGold) ∣ x - b)), qLambda x ≤
        ∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : QGold) ∣ x - b), qLambda x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_int fun _ _ _ => qLambda_nonneg _
    have hmono_ext : ∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : QGold) ∣ x - b), qLambda x ≤
        ∑ x ∈ S_ext.biUnion (fun p => (cell1 p).filter (fun x => (q : QGold) ∣ x - b)), qLambda x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_ext fun _ _ _ => qLambda_nonneg _
    -- Bound geometric discrepancy between L_int / qTotient, L_ext / qTotient, and main term by 2 * 10^8 * N / L^B
    have hNR_le : (N : ℝ) / (R : ℝ) ≤ (N : ℝ) / L ^ B := by
      refine div_le_div_of_nonneg_left hNpos.le (by positivity) ?_
      exact (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only)).trans hR_ge
    have hsqN_le_NR : Real.sqrt (N : ℝ) ≤ (N : ℝ) / (R : ℝ) := by
      rw [le_div_iff₀ hRpos]
      have h1 := mul_le_mul_of_nonneg_left hR_le_sqrt hsqN.le
      have h2 := Real.mul_self_sqrt hNpos.le
      nlinarith only [h1, h2]
    have hδ_sq_le : δ_box ^ 2 ≤ 1210000 * ((N : ℝ) / (R : ℝ)) := by
      dsimp only [δ_box]
      rw [div_pow, mul_pow, Real.sq_sqrt hNpos.le]
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
      have hdiv : (N : ℝ) / (R : ℝ) ^ 2 ≤ (N : ℝ) / (R : ℝ) :=
        div_le_div_of_nonneg_left hNpos.le hRpos (by nlinarith only [hR1])
      have h1100 : (1100 : ℝ) ^ 2 * (N : ℝ) / (R : ℝ) ^ 2 = 1210000 * ((N : ℝ) / (R : ℝ) ^ 2) := by ring
      linarith only [hdiv, h1100]
    have hδ_side : δ_box * (((u2 : ℝ) - (u1 : ℝ)) + ((v2 : ℝ) - (v1 : ℝ))) ≤ 110 * ((N : ℝ) / (R : ℝ)) := by
      have hsum : ((u2 : ℝ) - (u1 : ℝ)) + ((v2 : ℝ) - (v1 : ℝ)) ≤ Real.sqrt (N : ℝ) / 10 := by
        push_cast at hside_u hside_v; linarith only [hside_u, hside_v]
      calc δ_box * (((u2 : ℝ) - (u1 : ℝ)) + ((v2 : ℝ) - (v1 : ℝ)))
          ≤ (1100 * Real.sqrt (N : ℝ) / (R : ℝ)) * (Real.sqrt (N : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left hsum (by dsimp [δ_box]; positivity)
        _ = 110 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / (R : ℝ) := by ring
        _ = 110 * ((N : ℝ) / (R : ℝ)) := by rw [Real.mul_self_sqrt hNpos.le]; ring
    have hplus1_diff : (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) -
        ((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ)) ≤ 2 * ((N : ℝ) / (R : ℝ)) := by
      push_cast at hside_u hside_v ⊢
      have h1 : (((u2 : ℝ) - (u1 : ℝ) + 1) * ((v2 : ℝ) - (v1 : ℝ) + 1)) -
          ((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ)) =
          ((u2 : ℝ) - (u1 : ℝ)) + ((v2 : ℝ) - (v1 : ℝ)) + 1 := by ring
      rw [h1]
      have h1_le_sq : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt zero_le_one hNpos.le]; exact_mod_cast (by omega : 1 ≤ N)
      linarith only [hside_u, hside_v, h1_le_sq, hsqN_le_NR]
    have hfactor : (Real.sqrt 8 / (2 * Real.log phi * (qTotientNat q : ℝ))) =
        (Real.sqrt 8 / (2 * Real.log phi)) / (qTotientNat q : ℝ) := by ring
    have hdiv_cphi : ∀ X : ℝ, X / (qTotientNat q : ℝ) =
        (Real.sqrt 8 / (2 * Real.log phi * (qTotientNat q : ℝ))) * ((2 * Real.log phi / Real.sqrt 8) * X) := fun X => by
      have hlp : Real.log phi ≠ 0 := (Real.log_pos one_lt_phi).ne'
      have hsq5 : Real.sqrt 8 ≠ 0 := sqrt8_pos.ne'
      field_simp [htot_pos.ne', hlp, hsq5]
    have hcoef_le4 : Real.sqrt 8 / (2 * Real.log phi * (qTotientNat q : ℝ)) ≤ 4 := by
      rw [hfactor]; exact (div_le_self hcphi_pos.le htot_ge1).trans hcphi_le4
    have hcoef_pos : 0 < Real.sqrt 8 / (2 * Real.log phi * (qTotientNat q : ℝ)) := by
      rw [hfactor]; exact div_pos hcphi_pos htot_pos
    have hgeo_lo : (Real.sqrt 8 / (2 * Real.log phi * (qTotientNat q : ℝ))) *
          (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) - 2 * 10 ^ 8 * ((N : ℝ) / L ^ B) ≤
        (∑ p ∈ S_int, cellArea p) / (qTotientNat q : ℝ) := by
      rw [hdiv_cphi]
      have h1 : (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) -
          (2 * Real.log phi / Real.sqrt 8) * ∑ p ∈ S_int, cellArea p ≤ 500 * ((N : ℝ) / (R : ℝ)) := by
        linarith only [hA_int_lo, hδ_side, hplus1_diff, hNR_le, show 0 ≤ (N : ℝ) / (R : ℝ) by positivity]
      have h2 : (Real.sqrt 8 / (2 * Real.log phi * (qTotientNat q : ℝ))) *
          ((((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) -
            (2 * Real.log phi / Real.sqrt 8) * ∑ p ∈ S_int, cellArea p) ≤
          2 * 10 ^ 8 * ((N : ℝ) / L ^ B) := by
        calc _ ≤ (Real.sqrt 8 / (2 * Real.log phi * (qTotientNat q : ℝ))) * (500 * ((N : ℝ) / (R : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 hcoef_pos.le
          _ ≤ 4 * (500 * ((N : ℝ) / L ^ B)) :=
              mul_le_mul hcoef_le4 (mul_le_mul_of_nonneg_left hNR_le (by norm_num)) (by positivity) (by norm_num)
          _ ≤ 2 * 10 ^ 8 * ((N : ℝ) / L ^ B) := by
              have hnn : 0 ≤ (N : ℝ) / L ^ B := by positivity
              linarith only [hnn]
      linarith only [h2]
    have hgeo_hi : (∑ p ∈ S_ext, cellArea p) / (qTotientNat q : ℝ) ≤
        (Real.sqrt 8 / (2 * Real.log phi * (qTotientNat q : ℝ))) *
          (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) + 2 * 10 ^ 8 * ((N : ℝ) / L ^ B) := by
      rw [hdiv_cphi]
      have hplus1_ge : ((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ)) ≤
          (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) := by
        push_cast; nlinarith only [hu12r, hv12r]
      have h1 : (2 * Real.log phi / Real.sqrt 8) * ∑ p ∈ S_ext, cellArea p -
          (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) ≤ 2 * 10 ^ 7 * ((N : ℝ) / (R : ℝ)) := by
        have hexp : (((u2 : ℝ) - (u1 : ℝ) + 4 * δ_box) * ((v2 : ℝ) - (v1 : ℝ) + 4 * δ_box)) -
            ((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ)) =
            4 * (δ_box * (((u2 : ℝ) - (u1 : ℝ)) + ((v2 : ℝ) - (v1 : ℝ)))) + 16 * δ_box ^ 2 := by ring
        have hnn : 0 ≤ (N : ℝ) / (R : ℝ) := by positivity
        linarith only [hA_ext_hi, hplus1_ge, hexp, hδ_side, hδ_sq_le, hnn]
      have h2 : (Real.sqrt 8 / (2 * Real.log phi * (qTotientNat q : ℝ))) *
          ((2 * Real.log phi / Real.sqrt 8) * ∑ p ∈ S_ext, cellArea p -
            (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ))) ≤
          2 * 10 ^ 8 * ((N : ℝ) / L ^ B) := by
        calc _ ≤ (Real.sqrt 8 / (2 * Real.log phi * (qTotientNat q : ℝ))) * (2 * 10 ^ 7 * ((N : ℝ) / (R : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 hcoef_pos.le
          _ ≤ 4 * (2 * 10 ^ 7 * ((N : ℝ) / L ^ B)) :=
              mul_le_mul hcoef_le4 (mul_le_mul_of_nonneg_left hNR_le (by norm_num)) (by positivity) (by norm_num)
          _ ≤ 2 * 10 ^ 8 * ((N : ℝ) / L ^ B) := by
              have hnn : 0 ≤ (N : ℝ) / L ^ B := by positivity
              linarith only [hnn]
      linarith only [h2]
    have habs : |(∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : QGold) ∣ x - b), qLambda x) -
        (Real.sqrt 8 / (2 * Real.log phi * (qTotientNat q : ℝ))) *
          (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ))| ≤ Cbig * (N : ℝ) / L ^ B := by
      rw [abs_le]
      have hCeq : Cbig * (N : ℝ) / L ^ B =
          8 * Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B + 2 * 10 ^ 8 * ((N : ℝ) / L ^ B) := by
        dsimp only [Cbig]; ring
      constructor <;> linarith only [hmono_int, hmono_ext, hsw_int, hsw_ext, hgeo_lo, hgeo_hi, hCeq]
    exact habs.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hNpos.le) (by positivity))

end

end QGold2Mitsui
