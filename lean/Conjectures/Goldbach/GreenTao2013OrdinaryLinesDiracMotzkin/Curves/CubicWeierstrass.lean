import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicHelpers
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicSingularNF
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicSingularClassify
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicFlex
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.ConicCases12

namespace Conjectures.Goldbach.GreenTao2013

def weierstrassCubic (a b d : ℝ) : CubicForm :=
  fun i =>
    if i = 0 then -1
    else if i = 2 then -a
    else if i = 5 then -b
    else if i = 7 then 1
    else if i = 9 then -d
    else 0

lemma evalCubic_weierstrass (a b d : ℝ) (v : Vec3) :
    evalCubic (weierstrassCubic a b d) v =
      v.2.1 ^ 2 * v.2.2 - v.1 ^ 3 - a * v.1 ^ 2 * v.2.2 - b * v.1 * v.2.2 ^ 2 - d * v.2.2 ^ 3 := by
  simp only [evalCubic, weierstrassCubic]
  norm_num
  ring

private lemma gl3_inv_inv_mat (g : GL3) : g.inv.inv.mat = g.mat := by
  change (g.mat⁻¹)⁻¹ = g.mat
  exact Matrix.nonsing_inv_nonsing_inv g.mat (isUnit_iff_ne_zero.mpr g.det_ne)

private lemma cubic_c0_ne_zero_of_flex (F : CubicForm) (hF : IsIrredCubic F)
    (h6 : F 6 = 0) (h3 : F 3 = 0) (h1 : F 1 = 0) : F 0 ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hrep⟩ := (mkRP2_eq_iff unit_z_ne_zero (repVec_ne_zero lineZ0)).mp (mkRP2_repVec lineZ0).symm
  let Q : QuadForm := fun i =>
    c⁻¹ * (if i = 0 then F 2 else if i = 1 then F 4 else if i = 2 then F 5
      else if i = 3 then F 7 else if i = 4 then F 8 else F 9)
  apply hF.2 lineZ0 Q
  apply cubicForm_ext_eval
  intro v
  rw [evalCubic_mulLinQuad, evalLin_linOfLine, hrep]
  simp only [evalCubic, evalQuad, Q, smul3, dot3, h0, h1, h3, h6]
  norm_num
  field_simp

private lemma weierstrass_reduce (F : CubicForm) (h6 : F 6 = 0) (h3 : F 3 = 0) (h1 : F 1 = 0)
    (h7 : F 7 ≠ 0) (h0 : F 0 ≠ 0) :
    ∃ (g : GL3) (c a b d : ℝ), c ≠ 0 ∧
      pullbackCubic g.inv.mat F = c • weierstrassCubic a b d := by
  obtain ⟨lam, hlam3⟩ := exists_real_cbrt (-F 7 / F 0)
  have hlam : lam ≠ 0 := by
    intro h; rw [h] at hlam3; norm_num at hlam3
    exact div_ne_zero (neg_ne_zero.mpr h7) h0 hlam3.symm
  let p := -F 4 / (2 * F 7)
  let q := -F 8 / (2 * F 7)
  let M : Mat3 := matOfCols (lam, p * lam, 0) (0, 1, 0) (0, q, 1)
  have hdet : M.det ≠ 0 := by
    rw [show M.det = lam by simp only [M, matOfCols, Matrix.det_fin_three, Matrix.of_apply, toFin3]; ring]
    exact hlam
  let ginv : GL3 := ⟨M, hdet⟩
  let c := F 7
  let a := -c⁻¹ * (F 2 * lam ^ 2 + F 7 * (p * lam) ^ 2 + F 4 * lam * (p * lam))
  let b := -c⁻¹ * (F 5 * lam + 2 * F 7 * (p * lam) * q + F 4 * lam * q + F 8 * (p * lam))
  let d := -c⁻¹ * (F 9 + F 7 * q ^ 2 + F 8 * q)
  refine ⟨ginv.inv, c, a, b, d, h7, ?_⟩
  apply cubicForm_ext_eval
  intro v
  rw [gl3_inv_inv_mat, evalCubic_pullback]
  have hv : actVec ginv.mat v = (lam * v.1, p * lam * v.1 + v.2.1 + q * v.2.2, v.2.2) := by
    simp only [ginv, M, actVec, matOfCols, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply]
    ext <;> simp
  rw [hv]
  have hsc : evalCubic (c • weierstrassCubic a b d) v = c * evalCubic (weierstrassCubic a b d) v := by
    simp only [evalCubic, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsc, evalCubic_weierstrass]
  have hF0 : F 0 = -F 7 / lam ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hlam)]; rw [hlam3]; field_simp
  simp only [evalCubic, h6, h3, h1, hF0]
  dsimp only [a, b, d, c, p, q]
  field_simp
  ring

private lemma flex_line_alg {c1 c4 c8 c0 c2 c5 c9 x0 s t : ℝ} (hs0 : s ≠ 0)
    (hs2 : s ^ 2 = (c1 * x0 ^ 2 + c4 * x0 + c8) ^ 2 - 4 * (c0 * x0 ^ 3 + c2 * x0 ^ 2 + c5 * x0 + c9))
    (hflex : 2 * ((c1 * x0 ^ 2 + c4 * x0 + c8) ^ 2 - 4 * (c0 * x0 ^ 3 + c2 * x0 ^ 2 + c5 * x0 + c9)) *
        (2 * (2 * c1 * x0 + c4) ^ 2 + 4 * c1 * (c1 * x0 ^ 2 + c4 * x0 + c8) - 4 * (6 * c0 * x0 + 2 * c2)) -
      (2 * (c1 * x0 ^ 2 + c4 * x0 + c8) * (2 * c1 * x0 + c4) - 4 * (3 * c0 * x0 ^ 2 + 2 * c2 * x0 + c5)) ^ 2 =
      8 * c1 * ((c1 * x0 ^ 2 + c4 * x0 + c8) ^ 2 - 4 * (c0 * x0 ^ 3 + c2 * x0 ^ 2 + c5 * x0 + c9)) * s) :
    let Qx0 := c1 * x0 ^ 2 + c4 * x0 + c8
    let Q'x0 := 2 * c1 * x0 + c4
    let P'x0 := 2 * Qx0 * Q'x0 - 4 * (3 * c0 * x0 ^ 2 + 2 * c2 * x0 + c5)
    let y0 := (s - Qx0) / 2
    let m := (P'x0 / (2 * s) - Q'x0) / 2
    (y0 + m * t) ^ 2 + (c1 * (x0 + t) ^ 2 + c4 * (x0 + t) + c8) * (y0 + m * t) +
      (c0 * (x0 + t) ^ 3 + c2 * (x0 + t) ^ 2 + c5 * (x0 + t) + c9) = (c0 + c1 * m) * t ^ 3 := by
  intro Qx0 Q'x0 P'x0 y0 m
  have hconst : y0 ^ 2 + Qx0 * y0 + (c0 * x0 ^ 3 + c2 * x0 ^ 2 + c5 * x0 + c9) = 0 := by
    dsimp only [y0, Qx0]; linear_combination (1 / 4 : ℝ) * hs2
  have hlin : (2 * y0 + Qx0) * m + (Q'x0 * y0 + (3 * c0 * x0 ^ 2 + 2 * c2 * x0 + c5)) = 0 := by
    dsimp only [y0, m, P'x0, Qx0, Q'x0]; field_simp; ring
  have hquad : m ^ 2 + Q'x0 * m + c1 * y0 + (3 * c0 * x0 + c2) = 0 := by
    let P''x0 := 2 * Q'x0 ^ 2 + 4 * c1 * Qx0 - 4 * (6 * c0 * x0 + 2 * c2)
    have hfl : 2 * s ^ 2 * P''x0 - P'x0 ^ 2 = 8 * c1 * s ^ 2 * s := by
      rw [hs2]; exact hflex
    dsimp only [y0, m]
    field_simp
    have hfl' : 2 * s ^ 2 * (2 * Q'x0 ^ 2 + 4 * c1 * Qx0 - 4 * (6 * c0 * x0 + 2 * c2)) - P'x0 ^ 2 =
        8 * c1 * s ^ 3 := by linear_combination hfl
    linear_combination -hfl'
  have hid : (y0 + m * t) ^ 2 + (c1 * (x0 + t) ^ 2 + c4 * (x0 + t) + c8) * (y0 + m * t) +
      (c0 * (x0 + t) ^ 3 + c2 * (x0 + t) ^ 2 + c5 * (x0 + t) + c9) - (c0 + c1 * m) * t ^ 3 =
      (y0 ^ 2 + Qx0 * y0 + (c0 * x0 ^ 3 + c2 * x0 ^ 2 + c5 * x0 + c9)) +
      t * ((2 * y0 + Qx0) * m + (Q'x0 * y0 + (3 * c0 * x0 ^ 2 + 2 * c2 * x0 + c5))) +
      t ^ 2 * (m ^ 2 + Q'x0 * m + c1 * y0 + (3 * c0 * x0 + c2)) := by
    dsimp only [Qx0, Q'x0]; ring
  rw [hconst, hlin, hquad] at hid; linarith

private lemma exists_flex_to_normal (F1 : CubicForm) (hirr : IsIrredCubic F1)
    (hsmooth : IsSmoothCubic F1) (h6 : F1 6 = 0) (h3 : F1 3 = 0) (h7 : F1 7 ≠ 0) (h1 : F1 1 ≠ 0) :
    ∃ g : GL3,
      pullbackCubic g.inv.mat F1 6 = 0 ∧
      pullbackCubic g.inv.mat F1 3 = 0 ∧
      pullbackCubic g.inv.mat F1 1 = 0 ∧
      pullbackCubic g.inv.mat F1 7 ≠ 0 := by
  let inv7 := (F1 7)⁻¹
  let c1 := inv7 * F1 1; let c4 := inv7 * F1 4; let c8 := inv7 * F1 8
  let c0 := inv7 * F1 0; let c2 := inv7 * F1 2; let c5 := inv7 * F1 5; let c9 := inv7 * F1 9
  have hc1 : c1 ≠ 0 := mul_ne_zero (inv_ne_zero h7) h1
  have hF0 : F1 0 = F1 7 * c0 := by dsimp only [c0, inv7]; field_simp
  have hF1 : F1 1 = F1 7 * c1 := by dsimp only [c1, inv7]; field_simp
  have hF2 : F1 2 = F1 7 * c2 := by dsimp only [c2, inv7]; field_simp
  have hF4 : F1 4 = F1 7 * c4 := by dsimp only [c4, inv7]; field_simp
  have hF5 : F1 5 = F1 7 * c5 := by dsimp only [c5, inv7]; field_simp
  have hF8 : F1 8 = F1 7 * c8 := by dsimp only [c8, inv7]; field_simp
  have hF9 : F1 9 = F1 7 * c9 := by dsimp only [c9, inv7]; field_simp
  have hF1_aff : ∀ x y : ℝ, evalCubic F1 (x, y, 1) =
      F1 7 * (y ^ 2 + (c1 * x ^ 2 + c4 * x + c8) * y + (c0 * x ^ 3 + c2 * x ^ 2 + c5 * x + c9)) := by
    intro x y; simp only [evalCubic, h6, h3, hF0, hF1, hF2, hF4, hF5, hF8, hF9]; ring
  have hsm : ∀ x : ℝ,
      (c1 * x ^ 2 + c4 * x + c8) ^ 2 - 4 * (c0 * x ^ 3 + c2 * x ^ 2 + c5 * x + c9) = 0 →
      2 * (c1 * x ^ 2 + c4 * x + c8) * (2 * c1 * x + c4) - 4 * (3 * c0 * x ^ 2 + 2 * c2 * x + c5) ≠ 0 := by
    intro x hP0 hP'0
    let y := -(c1 * x ^ 2 + c4 * x + c8) / 2
    have hvne : (x, y, (1 : ℝ)) ≠ (0, 0, 0) := by intro h; simp at h
    apply hsmooth (mkRP2 (x, y, 1) hvne)
    rw [isSingularCubic_iff_mkRP2]
    have hfx : (gradCubic F1 (x, y, 1)).1 = 0 := by
      simp only [gradCubic, h6, h3, hF0, hF1, hF2, hF4, hF5]; dsimp only [y]
      linear_combination -(F1 7 / 4) * hP'0
    have hfy : (gradCubic F1 (x, y, 1)).2.1 = 0 := by
      simp only [gradCubic, h6, h3, hF1, hF4, hF8]; dsimp only [y]; ring
    have hev : evalCubic F1 (x, y, 1) = 0 := by
      rw [hF1_aff]; dsimp only [y]
      have hsq : (-(c1 * x ^ 2 + c4 * x + c8) / 2) ^ 2 +
          (c1 * x ^ 2 + c4 * x + c8) * (-(c1 * x ^ 2 + c4 * x + c8) / 2) +
          (c0 * x ^ 3 + c2 * x ^ 2 + c5 * x + c9) = 0 := by linarith
      rw [hsq, mul_zero]
    have hfz : (gradCubic F1 (x, y, 1)).2.2 = 0 := by
      have heu := euler_cubic F1 (x, y, 1)
      simp only [dot3, hfx, hfy, hev] at heu; linarith
    exact Prod.ext hfx (Prod.ext hfy hfz)
  have hno_line : ∀ L b : ℝ, ¬ ∀ x : ℝ,
      (L * x + b) ^ 2 + (c1 * x ^ 2 + c4 * x + c8) * (L * x + b) +
        (c0 * x ^ 3 + c2 * x ^ 2 + c5 * x + c9) = 0 := by
    intro L b hall
    have hlne : (L, (-1 : ℝ), b) ≠ (0, 0, 0) := by intro h; simp at h
    let l : RP2 := mkRP2 (L, -1, b) hlne
    let pt : ℕ → RP2 := fun n => mkRP2 ((n : ℝ), L * (n : ℝ) + b, 1) (by intro h; simp at h)
    have hpt_inj : Function.Injective pt := by
      intro m n h
      obtain ⟨t, _, hv⟩ := (mkRP2_eq_iff _ _).mp h
      have ht1 : t = 1 := by have := congrArg (fun u => u.2.2) hv; simp [smul3] at this; exact this.symm
      have hmn : n = m := by
        have := congrArg (fun u => u.1) hv; simp [smul3, ht1] at this; exact this
      exact hmn.symm
    let S : Finset RP2 := ({0, 1, 2, 3} : Finset ℕ).image pt
    have hcard : S.card = 4 := by
      rw [Finset.card_image_of_injective _ hpt_inj]; decide
    have hbez := line_cubic_bezout F1 l S (by omega)
      (fun p hp => by
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hp
        rw [incident_mkRP2]; simp only [dot3]; ring)
      (fun p hp => by
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hp
        change evalCubic F1 ((n : ℝ), L * (n : ℝ) + b, 1) = 0
        rw [hF1_aff, hall (n : ℝ), mul_zero])
    obtain ⟨Q, hQ⟩ := hbez
    exact hirr.2 l Q hQ
  obtain ⟨x0, s, hs2, hs0, hflex⟩ := exists_flex_param hc1 hsm hno_line
  let Qx0 := c1 * x0 ^ 2 + c4 * x0 + c8
  let Q'x0 := 2 * c1 * x0 + c4
  let P'x0 := 2 * Qx0 * Q'x0 - 4 * (3 * c0 * x0 ^ 2 + 2 * c2 * x0 + c5)
  let y0 := (s - Qx0) / 2
  let m := (P'x0 / (2 * s) - Q'x0) / 2
  let M : Mat3 := matOfCols (1, m, 0) (x0, y0, 1) (0, 1, 0)
  have hdet : M.det ≠ 0 := by
    rw [show M.det = -1 by simp only [M, matOfCols, Matrix.det_fin_three, Matrix.of_apply, toFin3]; ring]
    norm_num
  let ginv : GL3 := ⟨M, hdet⟩
  have hline : ∀ t : ℝ, evalCubic (pullbackCubic ginv.mat F1) (t, 1, 0) =
      F1 7 * (c0 + c1 * m) * t ^ 3 := by
    intro t
    rw [evalCubic_pullback]
    have hv : actVec ginv.mat (t, 1, 0) = (x0 + t, y0 + m * t, 1) := by
      simp only [ginv, M, actVec, matOfCols, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply]
      ext <;> simp <;> ring
    rw [hv, hF1_aff, mul_assoc (F1 7)]; exact congrArg (F1 7 * ·) (flex_line_alg hs0 hs2 hflex)
  have ht : ∀ t : ℝ, evalCubic (pullbackCubic ginv.mat F1) (t, 1, 0) =
      pullbackCubic ginv.mat F1 0 * t ^ 3 + pullbackCubic ginv.mat F1 1 * t ^ 2 +
      pullbackCubic ginv.mat F1 3 * t + pullbackCubic ginv.mat F1 6 := by
    intro t; simp only [evalCubic]; ring
  have h0 := hline 0; rw [ht 0] at h0
  have h1' := hline 1; rw [ht 1] at h1'
  have hm1 := hline (-1); rw [ht (-1)] at hm1
  have h2 := hline 2; rw [ht 2] at h2
  refine ⟨ginv.inv, ?_, ?_, ?_, ?_⟩
  · rw [gl3_inv_inv_mat]; linarith
  · rw [gl3_inv_inv_mat]; linarith
  · rw [gl3_inv_inv_mat]; linarith
  · rw [gl3_inv_inv_mat]
    have hz : ∀ t : ℝ, evalCubic (pullbackCubic ginv.mat F1) (0, 1, t) = F1 7 * (t ^ 2 + s * t) := by
      intro t
      rw [evalCubic_pullback]
      have hv : actVec ginv.mat (0, 1, t) = (x0, y0 + t, 1) := by
        simp only [ginv, M, actVec, matOfCols, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.of_apply]
        ext <;> simp
      rw [hv, hF1_aff]; congr 1
      dsimp only [y0, Qx0]; linear_combination (1 / 4 : ℝ) * hs2
    have hzt : ∀ t : ℝ, evalCubic (pullbackCubic ginv.mat F1) (0, 1, t) =
        pullbackCubic ginv.mat F1 9 * t ^ 3 + pullbackCubic ginv.mat F1 8 * t ^ 2 +
        pullbackCubic ginv.mat F1 7 * t + pullbackCubic ginv.mat F1 6 := by
      intro t; simp only [evalCubic]; ring
    have hz0 := hz 0; rw [hzt 0] at hz0
    have hz1 := hz 1; rw [hzt 1] at hz1
    have hzm1 := hz (-1); rw [hzt (-1)] at hzm1
    have hz2 := hz 2; rw [hzt 2] at hz2
    have h7eq : pullbackCubic ginv.mat F1 7 = F1 7 * s := by linarith
    rw [h7eq]
    exact mul_ne_zero h7 hs0

theorem smooth_cubic_to_weierstrass (F : CubicForm) (hirr : IsIrredCubic F)
    (hsmooth : IsSmoothCubic F) :
    ∃ (g : GL3) (c a b d : ℝ), c ≠ 0 ∧
      pullbackCubic g.inv.mat F = c • weierstrassCubic a b d := by
  obtain ⟨x0, y0, hxy_ne, hroot⟩ := cubic_hom2_has_root (F 0) (F 1) (F 3) (F 6)
  have hv0 : (x0, y0, (0 : ℝ)) ≠ (0, 0, 0) := by
    intro h; rcases h with ⟨rfl, rfl, _⟩; exact hxy_ne rfl
  let p0 : RP2 := mkRP2 (x0, y0, 0) hv0
  have hp0_van : vanishesCubic F p0 := by
    change evalCubic F (x0, y0, 0) = 0; simp only [evalCubic]; linarith
  have hgrad_ne : gradCubic F (x0, y0, 0) ≠ (0, 0, 0) := by
    intro h0; exact hsmooth p0 ((isSingularCubic_iff_mkRP2 F hv0).mpr h0)
  let l0 : RP2 := mkRP2 (gradCubic F (x0, y0, 0)) hgrad_ne
  have hinc : incident p0 l0 := by
    rw [incident_mkRP2, euler_cubic]
    have : evalCubic F (x0, y0, 0) = 0 := by simp only [evalCubic]; linarith
    linarith
  obtain ⟨g0, hg0_l, hg0_p⟩ := exists_gl3_line_point_to_z0_y l0 p0 hinc
  generalize hF1_def : pullbackCubic g0.inv.mat F = F1
  have hF1_irred : IsIrredCubic F1 := hF1_def ▸ isIrredCubic_pullback_inv g0 F hirr
  have hF1_smooth : IsSmoothCubic F1 := fun p hs => by
    apply hsmooth (actRP2 g0.inv p)
    have hsp := isSingularCubic_pullback_inv g0 F (actRP2 g0.inv p)
    rw [hF1_def, actRP2_inv_right] at hsp
    exact hsp.mp hs
  have hF1_6 : F1 6 = 0 := by
    have hv : vanishesCubic F1 (mkRP2 (0, 1, 0) unit_y_ne_zero) := by
      rw [← hF1_def, ← hg0_p, vanishesCubic_pullback_inv]; exact hp0_van
    change evalCubic F1 (0, 1, 0) = 0 at hv; simp only [evalCubic] at hv; linarith
  have hF1_3 : F1 3 = 0 := by
    have hg_eq : p0 = actRP2 g0.inv (mkRP2 (0, 1, 0) unit_y_ne_zero) := by
      rw [← hg0_p, actRP2_inv_left]
    rw [actRP2_mkRP2] at hg_eq
    obtain ⟨t, _, htv⟩ := (mkRP2_eq_iff hv0 _).mp hg_eq
    have hgp := gradCubic_pullback g0.inv.mat F (0, 1, 0)
    rw [hF1_def, htv, gradCubic_smul] at hgp
    have hinc_x : incident (mkRP2 (1, 0, 0) unit_x_ne_zero) (actLine g0 l0) := by
      rw [hg0_l, lineZ0, incident_mkRP2]; simp [dot3]
    have hinc2 : incident (actRP2 g0.inv (mkRP2 (1, 0, 0) unit_x_ne_zero)) l0 := by
      rw [← incident_actRP2 g0, actRP2_inv_right]; exact hinc_x
    rw [actRP2_mkRP2, incident_mkRP2] at hinc2
    have hdot0 : dot3 (gradCubic F1 (0, 1, 0)) (1, 0, 0) = 0 := by
      rw [hgp]
      have hsm_a : actVec (Matrix.transpose g0.inv.mat) (smul3 (t ^ 2) (gradCubic F (x0, y0, 0))) =
          smul3 (t ^ 2) (actVec (Matrix.transpose g0.inv.mat) (gradCubic F (x0, y0, 0))) := by
        simp only [actVec, smul3, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ext <;> simp <;> ring
      rw [hsm_a, dot3_smul_left, dot3_comm, ← dot3_actVec, hinc2, mul_zero]
    simp only [gradCubic, dot3] at hdot0; linarith
  have hF1_7 : F1 7 ≠ 0 := by
    intro h7
    apply hF1_smooth (mkRP2 (0, 1, 0) unit_y_ne_zero)
    rw [isSingularCubic_iff_mkRP2]
    simp only [gradCubic, hF1_6, hF1_3, h7]; ext <;> norm_num
  by_cases h1 : F1 1 = 0
  · have h0 := cubic_c0_ne_zero_of_flex F1 hF1_irred hF1_6 hF1_3 h1
    obtain ⟨g2, c, a, b, d, hc, hF2⟩ := weierstrass_reduce F1 hF1_6 hF1_3 h1 hF1_7 h0
    refine ⟨g2.mul g0, c, a, b, d, hc, ?_⟩
    rw [pullbackCubic_mul_inv_eq, hF1_def, hF2]
  · obtain ⟨g1, h2_6, h2_3, h2_1, h2_7⟩ := exists_flex_to_normal F1 hF1_irred hF1_smooth hF1_6 hF1_3 hF1_7 h1
    generalize hF2_def : pullbackCubic g1.inv.mat F1 = F2
    rw [hF2_def] at h2_6 h2_3 h2_1 h2_7
    have hF2_irred : IsIrredCubic F2 := hF2_def ▸ isIrredCubic_pullback_inv g1 F1 hF1_irred
    have h2_0 := cubic_c0_ne_zero_of_flex F2 hF2_irred h2_6 h2_3 h2_1
    obtain ⟨g2, c, a, b, d, hc, hF3⟩ := weierstrass_reduce F2 h2_6 h2_3 h2_1 h2_7 h2_0
    refine ⟨g2.mul (g1.mul g0), c, a, b, d, hc, ?_⟩
    rw [pullbackCubic_mul_inv_eq, pullbackCubic_mul_inv_eq, hF1_def, hF2_def, hF3]

end Conjectures.Goldbach.GreenTao2013
