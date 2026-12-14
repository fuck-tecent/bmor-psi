import Conjectures.Tfc.Tf000.BoundaryScalar
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Exact differential identities in the existing Newton noncrossing proof

F032 translates G2 and the differential comparison part of G5. These identities
take genuine one-variable functions and explicit differential equations. They
do not construct the original potential, its inverse radius, endpoint limits,
or positivity/noncrossing. No original-ground uniqueness is asserted here.
-/

noncomputable section

namespace TfcTf000.NewtonPohozaev

def amplitudePrimitive (p q s : ℝ) : ℝ :=
  (2 - p) / 2 * s ^ 2 + (q - p) / q * s ^ q

def radialJ (N : ℝ) (V w H K : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ N * (w r ^ 2 / 2 + H (V r)) - N * r ^ (N - 1) * w r * K (V r)

def levelY (N : ℝ) (r w H K : ℝ → ℝ) (t : ℝ) : ℝ :=
  r t * w t / 2 + r t * H t / w t - N * K t

theorem amplitudePrimitive_hasDerivAt {p q s : ℝ} (hs : 0 < s) (hq : q ≠ 0) :
    HasDerivAt (amplitudePrimitive p q)
      ((2 - p) * s + (q - p) * s ^ (q - 1)) s := by
  have h := (((hasDerivAt_id s).pow 2).const_mul ((2 - p) / 2)).add
    ((Real.hasDerivAt_rpow_const (x := s) (p := q) (Or.inl hs.ne')).const_mul ((q - p) / q))
  apply h.congr_deriv
  simp only [id_eq, pow_one, mul_one]
  field_simp [hq]
  <;> ring

/-- The lower primitive constant really vanishes at the proved jump value. -/
theorem amplitudePrimitive_zero_of_jump_power {p q L : ℝ}
    (hL : 0 < L) (hq : q ≠ 0) (hqp : q - p ≠ 0)
    (hjump : L ^ (q - 2) = q * (p - 2) / (2 * (q - p))) :
    amplitudePrimitive p q L = 0 := by
  have hpow : L ^ q = L ^ (2 : ℕ) * L ^ (q - 2) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL]
    congr 1
    norm_num
  rw [amplitudePrimitive, hpow, hjump]
  field_simp [hq, hqp]
  <;> ring

theorem amplitudePrimitive_at_jumpValue {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    amplitudePrimitive p q (BoundaryScalar.jumpValue p q) = 0 := by
  have hq : 0 < q := by linarith
  have hbase : 0 < q * (p - 2) / (2 * (q - p)) := by positivity
  have hL : 0 < BoundaryScalar.jumpValue p q := Real.rpow_pos_of_pos hbase _
  apply amplitudePrimitive_zero_of_jump_power hL hq.ne' (sub_pos.mpr hpq).ne'
  unfold BoundaryScalar.jumpValue
  rw [← Real.rpow_mul hbase.le]
  have hq2 : q - 2 ≠ 0 := by linarith
  rw [one_div_mul_cancel hq2, Real.rpow_one]

/-- A genuine derivative of H/F, rather than an independent formal symbol K'. -/
theorem primitive_ratio_hasDerivAt {H F : ℝ → ℝ} {t Fp : ℝ}
    (hH : HasDerivAt H (F t) t) (hF : HasDerivAt F Fp t) (hnz : F t ≠ 0) :
    HasDerivAt (fun s => H s / F s) (1 - H t * Fp / (F t) ^ 2) t := by
  apply (hH.div hF hnz).congr_deriv
  field_simp [hnz]
  <;> ring

/-- Radial Pohozaev identity G2.3, with the actual ODE and primitive relation. -/
theorem radialJ_hasDerivAt {N x F Kp : ℝ} {V w H K : ℝ → ℝ}
    (hN : N ≠ 0) (hx : 0 < x)
    (hV : HasDerivAt V (-w x) x)
    (hw : HasDerivAt w (F - (N - 1) * w x / x) x)
    (hH : HasDerivAt H F (V x)) (hK : HasDerivAt K Kp (V x))
    (hHK : H (V x) = F * K (V x)) :
    HasDerivAt (radialJ N V w H K)
      (N * x ^ (N - 1) * (w x) ^ 2 * (Kp - (N - 2) / (2 * N))) x := by
  have hn := Real.hasDerivAt_rpow_const (x := x) (p := N) (Or.inl hx.ne')
  have hn1 := Real.hasDerivAt_rpow_const (x := x) (p := N - 1) (Or.inl hx.ne')
  have h := (hn.mul (((hw.pow 2).div_const 2).add (hH.comp x hV))).sub
    (((hn1.const_mul N).mul hw).mul (hK.comp x hV))
  apply h.congr_deriv
  have hp : x ^ N = x ^ (N - 1) * x := by
    calc
      _ = x ^ ((N - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
  have hp1 : x ^ ((N - 1) - 1) = x ^ (N - 1) / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, id_eq]
  norm_num only [Pi.pow_apply, Function.comp_apply]
  rw [hp, hp1, hHK]
  field_simp [hx.ne', hN]
  <;> ring

/-- The quotient representation of Y uses nonzero physical slope. -/
theorem radialJ_quotient {N x : ℝ} {V w H K : ℝ → ℝ}
    (hx : 0 < x) (hw : w x ≠ 0) :
    radialJ N V w H K x / (x ^ (N - 1) * w x) =
      x * w x / 2 + x * H (V x) / w x - N * K (V x) := by
  have hpow : x ^ N = x ^ (N - 1) * x := by
    calc
      _ = x ^ ((N - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
  unfold radialJ
  rw [hpow]
  field_simp [hw, (Real.rpow_pos_of_pos hx (N - 1)).ne']
  <;> ring

/-- Inverse-level identity G2.4. Radius and slope obey their actual inverse ODE. -/
theorem levelY_hasDerivAt {N t F Kp : ℝ} {r w H K : ℝ → ℝ}
    (hN : N ≠ 0) (hr : r t ≠ 0) (hw : w t ≠ 0)
    (hdr : HasDerivAt r (-1 / w t) t)
    (hdw : HasDerivAt w ((N - 1) / r t - F / w t) t)
    (hdH : HasDerivAt H F t) (hdK : HasDerivAt K Kp t)
    (hHK : H t = F * K t) :
    HasDerivAt (levelY N r w H K)
      (-N * (Kp - (N - 2) / (2 * N)) + F / (w t) ^ 2 * levelY N r w H K t) t := by
  have h := (((hdr.mul hdw).div_const 2).add ((hdr.mul hdH).div hdw hw)).sub
    (hdK.const_mul N)
  apply h.congr_deriv
  unfold levelY
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  rw [hHK]
  field_simp [hN, hr, hw]
  <;> ring

/-- Subtracting two genuine Y equations retains the complete shared term. -/
theorem level_difference_hasDerivAt {Y1 Y2 : ℝ → ℝ} {N Phi F w1 w2 t : ℝ}
    (h1 : HasDerivAt Y1 (-N * Phi + F / w1 ^ 2 * Y1 t) t)
    (h2 : HasDerivAt Y2 (-N * Phi + F / w2 ^ 2 * Y2 t) t) :
    HasDerivAt (fun s => Y1 s - Y2 s)
      (F / w1 ^ 2 * (Y1 t - Y2 t) + F * Y2 t * (1 / w1 ^ 2 - 1 / w2 ^ 2)) t := by
  apply (h1.sub h2).congr_deriv
  ring

theorem compact_boundary_levelY {N beta R : ℝ} {r w H K : ℝ → ℝ}
    (hR : R ≠ 0) (hr : r beta = R) (hw : w beta = (N - 2) * beta / R)
    (hH : H beta = 0) (hK : K beta = 0) :
    levelY N r w H K beta = (N - 2) * beta / 2 := by
  simp only [levelY, hr, hw, hH, hK, mul_zero, zero_div, add_zero, sub_zero]
  field_simp [hR]
  <;> ring

end TfcTf000.NewtonPohozaev
