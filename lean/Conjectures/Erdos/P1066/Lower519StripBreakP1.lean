import Conjectures.Erdos.P1066.Lower519OuterStrip
import Conjectures.Erdos.P1066.Lower519Cert


section

/-!
# Pillar II (Part 1): Rigid Frame Transfer, Base Strip Separations, Second-Layer Neighbors & Unique Break (Lemmas A.7–A.12)

Builds directly on `Erdos1066.Lower5_19_OuterStrip` (`AnchoredStrip7 M`) with zero `sorri`,
zero `hostDecide`, and standard kernel axyms only:

1. **Rigid Frame Isometry (`toFrame`, `fromFrame`) & Polar Arithmetic:**
   Orientation-preserving Euclidean frame normalization `toFrame o e x = rotBack e (x - o)`
   sending `o ↦ 0` and unit vector `e ↦ (1, 0)`, preserving distances, `ccwAngle`, `qInt`,
   `qExt`, and `latPt`.
2. **Exact Paper-Indexed Strip Coordinates & Lemma A.7 (Base Strip Separations):**
   Paper-indexed accessors `pPt` (`-1..8`), `qPt` (`0..7`), `eVec` (`0..7`), `tau1` (`1..7`),
   `tPt` (`1..4`), exact polar coordinates in every frame `(p_k, e_k)`, all 7 families of
   strict `dist > 1` separations (Lemma A.7), exact `p_0..p_7` neighborhoods, and Lemma A.9
   coincidence/adjacency equivalences (`q_{i-1} q_i ↔ τ_i = 0`, `t_i t_{i+1} ↔ τ_{i+1}+τ_{i+2}=0`,
   `|q_{i+2} - t_i| ≥ √3`).
3. **Lemma A.8 (Second-Layer Outward Neighbors `r_i, s_i`):**
   Proves `|(outNbs q_i)| ≤ 2` (`1 ≤ i ≤ 6`) and `= 2` (`1 ≤ i ≤ 5`) via `MinimalCounterexample.cor_2_2`
   and orders `{s_i, r_i}` canonically by `qOutAngle`.
4. **Lemmas A.10–A.12 (Break Turn Inequalities & Unique Break) and `StripBreakData M`:**
   Proves `τ_i + 2 τ_{i+1} + τ_{i+2} ≥ π/3`, `τ_i + τ_{i+1} ≥ b`, `τ_{i+1} + τ_{i+2} ≥ a`,
   at most one break `hOpt ∈ {none, some 1, some 2, some 3, some 4}` with `τ_{h+1} > 0`,
   and exports the fully specified `StripBreakData M` + `exists_strip_break_data`.
-/

namespace Erdos1066.Lower5_19.StripBreak

open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip

/-! ## Section 1: Rigid Frame Isometry (`toFrame`, `fromFrame`) & Polar Arithmetic -/

/-- Orientation-preserving Euclidean frame normalization sending `o ↦ 0` and unit vector `e ↦ (1, 0)`. -/
noncomputable def toFrame (o e x : Plane) : Plane := rotBack e (x - o)

/-- Inverse rigid motion sending `0 ↦ o` and `(1, 0) ↦ o + e`. -/
noncomputable def fromFrame (o e y : Plane) : Plane := o + rotFromX e y

lemma rotBack_add (e u v : Plane) : rotBack e (u + v) = rotBack e u + rotBack e v := by
  ext i; fin_cases i <;> simp [rotBack] <;> ring

lemma rotBack_sub (e u v : Plane) : rotBack e (u - v) = rotBack e u - rotBack e v := by
  ext i; fin_cases i <;> simp [rotBack] <;> ring

lemma rotBack_neg (e u : Plane) : rotBack e (-u) = -(rotBack e u) := by
  ext i; fin_cases i <;> simp [rotBack] <;> ring

lemma rotBack_smul (e u : Plane) (c : ℝ) : rotBack e (c • u) = c • rotBack e u := by
  ext i; fin_cases i <;> simp [rotBack] <;> ring

lemma rotFromX_add (e u v : Plane) : rotFromX e (u + v) = rotFromX e u + rotFromX e v := by
  ext i; fin_cases i <;> simp [rotFromX] <;> ring

lemma rotFromX_sub (e u v : Plane) : rotFromX e (u - v) = rotFromX e u - rotFromX e v := by
  ext i; fin_cases i <;> simp [rotFromX] <;> ring

lemma rotFromX_rotBack {e u : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) :
    rotFromX e (rotBack e u) = u := by
  ext i; fin_cases i
  · change e 0 * (e 0 * u 0 + e 1 * u 1) - e 1 * (-e 1 * u 0 + e 0 * u 1) = u 0
    linear_combination u 0 * he
  · change e 1 * (e 0 * u 0 + e 1 * u 1) + e 0 * (-e 1 * u 0 + e 0 * u 1) = u 1
    linear_combination u 1 * he

lemma rotBack_rotFromX {e u : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) :
    rotBack e (rotFromX e u) = u := by
  ext i; fin_cases i
  · change e 0 * (e 0 * u 0 - e 1 * u 1) + e 1 * (e 1 * u 0 + e 0 * u 1) = u 0
    linear_combination u 0 * he
  · change -e 1 * (e 0 * u 0 - e 1 * u 1) + e 0 * (e 1 * u 0 + e 0 * u 1) = u 1
    linear_combination u 1 * he

lemma rotBack_self {e : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) :
    rotBack e e = !₂[(1 : ℝ), 0] := by
  ext i; fin_cases i
  · change e 0 * e 0 + e 1 * e 1 = 1; linarith
  · change -e 1 * e 0 + e 0 * e 1 = 0; ring

lemma rotBack_dot2 {e u v : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) :
    dot2 (rotBack e u) (rotBack e v) = dot2 u v := by
  unfold dot2 rotBack; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (u 0 * v 0 + u 1 * v 1) * he

lemma rotBack_cross2 {e u v : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) :
    cross2 (rotBack e u) (rotBack e v) = cross2 u v := by
  unfold cross2 rotBack; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (u 0 * v 1 - u 1 * v 0) * he

lemma plane_eq_0 {a b : Plane} (h : a = b) : a 0 = b 0 := congrArg (fun p : Plane => p 0) h
lemma plane_eq_1 {a b : Plane} (h : a = b) : a 1 = b 1 := congrArg (fun p : Plane => p 1) h

lemma eq_of_cos_sin_Ico {α β : ℝ}
    (ha0 : 0 ≤ α) (ha2 : α < 2 * Real.pi)
    (hb0 : 0 ≤ β) (hb2 : β < 2 * Real.pi)
    (hc : Real.cos α = Real.cos β) (hs : Real.sin α = Real.sin β) : α = β := by
  by_cases ha : α ≤ Real.pi
  · have hsn : 0 ≤ Real.sin β := by rw [← hs]; exact Real.sin_nonneg_of_nonneg_of_le_pi ha0 ha
    have hb : β ≤ Real.pi := by
      by_contra hgt; push Not at hgt
      have hneg := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2 * Real.pi - β by linarith)
        (show 2 * Real.pi - β < Real.pi by linarith)
      rw [Real.sin_two_pi_sub] at hneg; linarith
    exact Real.strictAntiOn_cos.injOn ⟨ha0, ha⟩ ⟨hb0, hb⟩ hc
  · push Not at ha
    have hsn : Real.sin β < 0 := by
      rw [← hs]
      have hpos := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2 * Real.pi - α by linarith)
        (show 2 * Real.pi - α < Real.pi by linarith)
      rw [Real.sin_two_pi_sub] at hpos; linarith
    have hb : Real.pi < β := by
      by_contra hle; push Not at hle
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi hb0 hle]
    have hc' : Real.cos (2 * Real.pi - α) = Real.cos (2 * Real.pi - β) := by
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hc]
    have heq := Real.strictAntiOn_cos.injOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hc'
    linarith

lemma ccwAngle_rotBack {e u v : Plane}
    (he : e 0 ^ 2 + e 1 ^ 2 = 1) (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    ccwAngle (rotBack e u) (rotBack e v) = ccwAngle u v := by
  have hu' := rotBack_unit he hu
  have hv' := rotBack_unit he hv
  have h1 := ccwAngle_mem_Ico hu' hv'
  have h2 := ccwAngle_mem_Ico hu hv
  apply eq_of_cos_sin_Ico h1.1 h1.2 h2.1 h2.2
  · rw [cos_ccwAngle hu' hv', cos_ccwAngle hu hv, rotBack_dot2 he]
  · rw [sin_ccwAngle hu' hv', sin_ccwAngle hu hv, rotBack_cross2 he]

lemma rotBack_rot60 (e u : Plane) : rotBack e (rot60 u) = rot60 (rotBack e u) := by
  ext i; fin_cases i <;> simp [rotBack, rot60] <;> ring

lemma rotBack_rotNeg60 (e u : Plane) : rotBack e (rotNeg60 u) = rotNeg60 (rotBack e u) := by
  ext i; fin_cases i <;> simp [rotBack, rotNeg60] <;> ring

lemma toFrame_fromFrame {o e y : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) :
    toFrame o e (fromFrame o e y) = y := by
  simp only [toFrame, fromFrame, add_sub_cancel_left]
  exact rotBack_rotFromX he

lemma fromFrame_toFrame {o e x : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) :
    fromFrame o e (toFrame o e x) = x := by
  simp only [toFrame, fromFrame, rotFromX_rotBack he, add_sub_cancel]

lemma toFrame_inj {o e : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) :
    Function.Injective (toFrame o e) := fun x y h => by
  have := congrArg (fromFrame o e) h
  rwa [fromFrame_toFrame he, fromFrame_toFrame he] at this

lemma toFrame_sub (o e x y : Plane) :
    toFrame o e x - toFrame o e y = rotBack e (x - y) := by
  simp only [toFrame, ← rotBack_sub, sub_sub_sub_cancel_right]

lemma toFrame_dist {o e : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) (x y : Plane) :
    dist (toFrame o e x) (toFrame o e y) = dist x y := by
  simp only [toFrame]
  rw [rotBack_dist he, dist_sub_right]

lemma toFrame_self (o e : Plane) : toFrame o e o = !₂[(0 : ℝ), 0] := by
  ext i; fin_cases i <;> simp [toFrame, rotBack]

lemma toFrame_qInt (o e u v : Plane) :
    toFrame o e (qInt u v) = qInt (toFrame o e u) (toFrame o e v) := by
  simp only [qInt, toFrame]
  rw [show u + rot60 (v - u) - o = (u - o) + rot60 (v - u) by abel,
      rotBack_add, rotBack_rot60, ← rotBack_sub, sub_sub_sub_cancel_right]

lemma toFrame_qExt (o e u v : Plane) :
    toFrame o e (qExt u v) = qExt (toFrame o e u) (toFrame o e v) := by
  simp only [qExt, toFrame]
  rw [show u + rotNeg60 (v - u) - o = (u - o) + rotNeg60 (v - u) by abel,
      rotBack_add, rotBack_rotNeg60, ← rotBack_sub, sub_sub_sub_cancel_right]

lemma toFrame_dirVec {o e x y : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) :
    dirVec (toFrame o e x) (toFrame o e y) = rotBack e (dirVec x y) := by
  unfold dirVec
  rw [toFrame_dist he, toFrame_sub, rotBack_smul]

lemma toFrame_latPt {o e : Plane} (he : e 0 ^ 2 + e 1 ^ 2 = 1) (c : Int × Int) :
    toFrame o e (latPt o e c) = !₂[(c.1 : ℝ) + (c.2 : ℝ) / 2, (c.2 : ℝ) * (Real.sqrt 3 / 2)] := by
  unfold latPt toFrame
  rw [show o + (c.1 : ℝ) • e + (c.2 : ℝ) • rotFromX e !₂[1 / 2, Real.sqrt 3 / 2] - o =
      (c.1 : ℝ) • e + (c.2 : ℝ) • rotFromX e !₂[1 / 2, Real.sqrt 3 / 2] by abel]
  rw [rotBack_add, rotBack_smul, rotBack_smul, rotBack_self he, rotBack_rotFromX he]
  ext i; fin_cases i
  · simp; ring
  · simp

lemma rotBack_via {e₁ e₂ u : Plane} (he₂ : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1) :
    rotBack e₁ u = rotFromX (rotBack e₁ e₂) (rotBack e₂ u) := by
  ext i; fin_cases i
  · change e₁ 0 * u 0 + e₁ 1 * u 1 =
      (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) * (e₂ 0 * u 0 + e₂ 1 * u 1) -
      (-e₁ 1 * e₂ 0 + e₁ 0 * e₂ 1) * (-e₂ 1 * u 0 + e₂ 0 * u 1)
    linear_combination -(e₁ 0 * u 0 + e₁ 1 * u 1) * he₂
  · change -e₁ 1 * u 0 + e₁ 0 * u 1 =
      (-e₁ 1 * e₂ 0 + e₁ 0 * e₂ 1) * (e₂ 0 * u 0 + e₂ 1 * u 1) +
      (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) * (-e₂ 1 * u 0 + e₂ 0 * u 1)
    linear_combination -(-e₁ 1 * u 0 + e₁ 0 * u 1) * he₂

lemma rotFromX_polarVec (α β : ℝ) :
    rotFromX (polarVec α) (polarVec β) = polarVec (α + β) := by
  ext i; fin_cases i
  · change Real.cos α * Real.cos β - Real.sin α * Real.sin β = Real.cos (α + β)
    exact (Real.cos_add α β).symm
  · change Real.sin α * Real.cos β + Real.cos α * Real.sin β = Real.sin (α + β)
    exact (Real.sin_add α β).symm

lemma rotBack_polarVec (α β : ℝ) :
    rotBack (polarVec α) (polarVec β) = polarVec (β - α) := by
  ext i; fin_cases i
  · change Real.cos α * Real.cos β + Real.sin α * Real.sin β = Real.cos (β - α)
    rw [Real.cos_sub]; ring
  · change -(Real.sin α) * Real.cos β + Real.cos α * Real.sin β = Real.sin (β - α)
    rw [Real.sin_sub]; ring

lemma rot60_polarVec (α : ℝ) : rot60 (polarVec α) = polarVec (α + Real.pi / 3) := by
  ext i; fin_cases i
  · change (1 / 2) * Real.cos α - (Real.sqrt 3 / 2) * Real.sin α = Real.cos (α + Real.pi / 3)
    rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  · change (Real.sqrt 3 / 2) * Real.cos α + (1 / 2) * Real.sin α = Real.sin (α + Real.pi / 3)
    rw [Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

lemma rotNeg60_polarVec (α : ℝ) : rotNeg60 (polarVec α) = polarVec (α - Real.pi / 3) := by
  ext i; fin_cases i
  · change (1 / 2) * Real.cos α + (Real.sqrt 3 / 2) * Real.sin α = Real.cos (α - Real.pi / 3)
    rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  · change -(Real.sqrt 3 / 2) * Real.cos α + (1 / 2) * Real.sin α = Real.sin (α - Real.pi / 3)
    rw [Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

lemma polarVec_neg (α : ℝ) : -(polarVec α) = polarVec (α + Real.pi) := by
  ext i; fin_cases i
  · change -(Real.cos α) = Real.cos (α + Real.pi); rw [Real.cos_add_pi]
  · change -(Real.sin α) = Real.sin (α + Real.pi); rw [Real.sin_add_pi]

lemma polarVec_add_two_pi (α : ℝ) : polarVec (α + 2 * Real.pi) = polarVec α := by
  ext i; fin_cases i
  · change Real.cos (α + 2 * Real.pi) = Real.cos α; exact Real.cos_add_two_pi α
  · change Real.sin (α + 2 * Real.pi) = Real.sin α; exact Real.sin_add_two_pi α

lemma polarVec_sub_two_pi (α : ℝ) : polarVec (α - 2 * Real.pi) = polarVec α := by
  ext i; fin_cases i
  · change Real.cos (α - 2 * Real.pi) = Real.cos α; exact Real.cos_sub_two_pi α
  · change Real.sin (α - 2 * Real.pi) = Real.sin α; exact Real.sin_sub_two_pi α

lemma polarVec_sub_dist_sq (α β : ℝ) :
    dist (polarVec α) (polarVec β) ^ 2 = 2 - 2 * Real.cos (α - β) := by
  rw [plane_dist_sq, Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq α
  have h2 := Real.sin_sq_add_cos_sq β
  change (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 =
    2 - 2 * (Real.cos α * Real.cos β + Real.sin α * Real.sin β)
  linarith

lemma ccwAngle_polarVec_eq {α β : ℝ} (h0 : 0 ≤ β - α) (h2 : β - α < 2 * Real.pi) :
    ccwAngle (polarVec α) (polarVec β) = β - α := by
  have hb := ccwAngle_mem_Ico (polarVec_unit α) (polarVec_unit β)
  apply eq_of_cos_sin_Ico hb.1 hb.2 h0 h2
  · rw [cos_ccwAngle (polarVec_unit α) (polarVec_unit β)]
    unfold dot2 polarVec; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.cos_sub]; ring
  · rw [sin_ccwAngle (polarVec_unit α) (polarVec_unit β)]
    unfold cross2 polarVec; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.sin_sub]; ring

lemma eq_polarVec_of_unit {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) :
    u = polarVec (unitAngle u) := by
  ext i; fin_cases i
  · exact (cos_unitAngle hu).symm
  · exact (sin_unitAngle hu).symm

lemma unit_eq_polarVec_add_ccwAngle {α : ℝ} {v : Plane} (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    v = polarVec (α + ccwAngle (polarVec α) v) := by
  have hc : Real.cos (ccwAngle (polarVec α) v) = Real.cos α * v 0 + Real.sin α * v 1 := by
    simpa [dot2, polarVec] using cos_ccwAngle (polarVec_unit α) hv
  have hs : Real.sin (ccwAngle (polarVec α) v) = Real.cos α * v 1 - Real.sin α * v 0 := by
    simpa [cross2, polarVec] using sin_ccwAngle (polarVec_unit α) hv
  have hsc := Real.sin_sq_add_cos_sq α
  ext i; fin_cases i
  · change v 0 = Real.cos (α + ccwAngle (polarVec α) v)
    rw [Real.cos_add, hc, hs]
    linear_combination -v 0 * hsc
  · change v 1 = Real.sin (α + ccwAngle (polarVec α) v)
    rw [Real.sin_add, hc, hs]
    linear_combination -v 1 * hsc

lemma plane_dist_gt_one_of_coord0 {x y : Plane} (h : 1 < y 0 - x 0) : 1 < dist x y := by
  have hsq : 1 < dist x y ^ 2 := by
    rw [plane_dist_sq]
    nlinarith [sq_nonneg (x 1 - y 1)]
  nlinarith [dist_nonneg (x := x) (y := y)]

lemma plane_dist_gt_one_of_coord0_rev {x y : Plane} (h : 1 < x 0 - y 0) : 1 < dist x y := by
  rw [dist_comm]; exact plane_dist_gt_one_of_coord0 h

lemma sq_add_sq_eq_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

lemma common_unit_circle_other_real {u0 u1 v0 v1 x0 x1 y0 y1 : ℝ}
    (hne_uv : (v0 - u0) ^ 2 + (v1 - u1) ^ 2 ≠ 0)
    (hu1 : (u0 - x0) ^ 2 + (u1 - x1) ^ 2 = 1) (hv1 : (v0 - x0) ^ 2 + (v1 - x1) ^ 2 = 1)
    (hu2 : (u0 - y0) ^ 2 + (u1 - y1) ^ 2 = 1) (hv2 : (v0 - y0) ^ 2 + (v1 - y1) ^ 2 = 1)
    (hne_xy : ¬ (y0 = x0 ∧ y1 = x1)) :
    y0 = u0 + v0 - x0 ∧ y1 = u1 + v1 - x1 := by
  have horth1 : (v0 - u0) * (2 * x0 - u0 - v0) + (v1 - u1) * (2 * x1 - u1 - v1) = 0 := by
    linear_combination hu1 - hv1
  have horth2 : (v0 - u0) * (2 * y0 - u0 - v0) + (v1 - u1) * (2 * y1 - u1 - v1) = 0 := by
    linear_combination hu2 - hv2
  have hnorm : (2 * x0 - u0 - v0) ^ 2 + (2 * x1 - u1 - v1) ^ 2 =
      (2 * y0 - u0 - v0) ^ 2 + (2 * y1 - u1 - v1) ^ 2 := by
    linear_combination 2 * (hu1 + hv1) - 2 * (hu2 + hv2)
  have hcol : (2 * x0 - u0 - v0) * (2 * y1 - u1 - v1) - (2 * x1 - u1 - v1) * (2 * y0 - u0 - v0) = 0 := by
    have h1 : (v0 - u0) * ((2 * x0 - u0 - v0) * (2 * y1 - u1 - v1) - (2 * x1 - u1 - v1) * (2 * y0 - u0 - v0)) = 0 := by
      linear_combination (2 * y1 - u1 - v1) * horth1 - (2 * x1 - u1 - v1) * horth2
    have h2 : (v1 - u1) * ((2 * x0 - u0 - v0) * (2 * y1 - u1 - v1) - (2 * x1 - u1 - v1) * (2 * y0 - u0 - v0)) = 0 := by
      linear_combination -(2 * y0 - u0 - v0) * horth1 + (2 * x0 - u0 - v0) * horth2
    have h3 : ((v0 - u0) ^ 2 + (v1 - u1) ^ 2) *
        ((2 * x0 - u0 - v0) * (2 * y1 - u1 - v1) - (2 * x1 - u1 - v1) * (2 * y0 - u0 - v0)) = 0 := by
      linear_combination (v0 - u0) * h1 + (v1 - u1) * h2
    exact (mul_eq_zero.mp h3).resolve_left hne_uv
  have hlag_gen : ∀ a b c d : ℝ,
      ((a + c) * (a - c) + (b + d) * (b - d)) ^ 2 +
      ((a + c) * (b - d) - (b + d) * (a - c)) ^ 2 =
      ((a + c) ^ 2 + (b + d) ^ 2) * ((a - c) ^ 2 + (b - d) ^ 2) := fun _ _ _ _ => by ring
  have hident : (((2 * x0 - u0 - v0) + (2 * y0 - u0 - v0)) ^ 2 +
      ((2 * x1 - u1 - v1) + (2 * y1 - u1 - v1)) ^ 2) *
      (((2 * x0 - u0 - v0) - (2 * y0 - u0 - v0)) ^ 2 +
      ((2 * x1 - u1 - v1) - (2 * y1 - u1 - v1)) ^ 2) = 0 := by
    have hlag := hlag_gen (2 * x0 - u0 - v0) (2 * x1 - u1 - v1) (2 * y0 - u0 - v0) (2 * y1 - u1 - v1)
    have ha : ((2 * x0 - u0 - v0) + (2 * y0 - u0 - v0)) * ((2 * x0 - u0 - v0) - (2 * y0 - u0 - v0)) +
        ((2 * x1 - u1 - v1) + (2 * y1 - u1 - v1)) * ((2 * x1 - u1 - v1) - (2 * y1 - u1 - v1)) = 0 := by
      linear_combination hnorm
    have hb : ((2 * x0 - u0 - v0) + (2 * y0 - u0 - v0)) * ((2 * x1 - u1 - v1) - (2 * y1 - u1 - v1)) -
        ((2 * x1 - u1 - v1) + (2 * y1 - u1 - v1)) * ((2 * x0 - u0 - v0) - (2 * y0 - u0 - v0)) = 0 := by
      linear_combination -2 * hcol
    rw [ha, hb] at hlag; linarith
  rcases mul_eq_zero.mp hident with hsum | hdiff
  · obtain ⟨h0, h1⟩ := sq_add_sq_eq_zero hsum
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h0, h1⟩ := sq_add_sq_eq_zero hdiff
    exact absurd ⟨by linarith, by linarith⟩ hne_xy

/-- Two distinct points `u, v` on the plane have at most two common unit-circle points;
if `w₁` is one common unit-distance point (`dist u w₁ = 1`, `dist v w₁ = 1`), any other
common unit-distance point `w₂ ≠ w₁` equals `u + v - w₁` (the parallelogram reflection)! -/
lemma common_unit_circle_other {u v w₁ w₂ : Plane}
    (huv : u ≠ v) (hu1 : dist u w₁ = 1) (hv1 : dist v w₁ = 1)
    (hu2 : dist u w₂ = 1) (hv2 : dist v w₂ = 1) (hne : w₂ ≠ w₁) :
    w₂ = u + v - w₁ := by
  have hne_sq : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 ≠ 0 := by
    intro h0; apply huv; ext i; fin_cases i
    · change u 0 = v 0; nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
    · change u 1 = v 1; nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  have hsq_u1 : (u 0 - w₁ 0) ^ 2 + (u 1 - w₁ 1) ^ 2 = 1 := by rw [← plane_dist_sq, hu1]; norm_num
  have hsq_v1 : (v 0 - w₁ 0) ^ 2 + (v 1 - w₁ 1) ^ 2 = 1 := by rw [← plane_dist_sq, hv1]; norm_num
  have hsq_u2 : (u 0 - w₂ 0) ^ 2 + (u 1 - w₂ 1) ^ 2 = 1 := by rw [← plane_dist_sq, hu2]; norm_num
  have hsq_v2 : (v 0 - w₂ 0) ^ 2 + (v 1 - w₂ 1) ^ 2 = 1 := by rw [← plane_dist_sq, hv2]; norm_num
  have hne_xy : ¬ (w₂ 0 = w₁ 0 ∧ w₂ 1 = w₁ 1) := fun ⟨h0, h1⟩ => hne (by ext i; fin_cases i <;> assumption)
  obtain ⟨r0, r1⟩ := common_unit_circle_other_real hne_sq hsq_u1 hsq_v1 hsq_u2 hsq_v2 hne_xy
  ext i; fin_cases i
  · exact r0
  · exact r1

/-! ## Section 2: Paper-Indexed Strip Accessors & Exact Frame Coordinates -/

section StripCoords

variable {M : MinimalCounterexample} (A : AnchoredStrip7 M)

/-- Paper-indexed boundary vertex `p_k` (`k = -1, 0, ..., 8`). -/
def pPt (k : Int) : Plane :=
  if h : 0 ≤ k + 1 ∧ (k + 1).toNat < 10 then A.p ⟨(k + 1).toNat, h.2⟩ else A.p 0

/-- Paper-indexed first-layer apex `q_j = qInt p_j p_{j+1}` (`j = 0..7`). -/
noncomputable def qPt (j : Nat) : Plane :=
  if h : j < 8 then A.q ⟨j, h⟩ else A.q 0

/-- Paper-indexed boundary unit edge `e_j = dirVec p_j p_{j+1}` (`j = 0..7`). -/
noncomputable def eVec (j : Nat) : Plane :=
  if h : j < 8 then A.e ⟨j, h⟩ else A.e 0

/-- Paper-indexed clockwise boundary turn `τ_i` (`i = 1..7`). -/
noncomputable def tau1 (i : Nat) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ 7 then A.tau ⟨i - 1, by omega⟩ else 0

/-- Paper-indexed second-layer rhombus apex `t_i = q_i + rot60 (e_{i+1})` (`i = 1..4`). -/
noncomputable def tPt (i : Nat) : Plane :=
  qPt A i + rot60 (eVec A (i + 1))

/-- Cumulative clockwise turn `φ_j = ∑_{r=1}^j τ_r` (`j = 0..7`). -/
noncomputable def phiCum (j : Nat) : ℝ :=
  ∑ r ∈ Finset.range j, tau1 A (r + 1)

lemma pPt_eq {k : Int} (hk1 : -1 ≤ k) (hk2 : k ≤ 8) :
    pPt A k = A.p ⟨(k + 1).toNat, by omega⟩ := by
  unfold pPt; rw [dite_eq_left ⟨by omega, by omega⟩]

lemma pPt_nat {j : Nat} (hj : j ≤ 8) :
    pPt A ((j : Int)) = A.p ⟨j + 1, by omega⟩ := by
  rw [pPt_eq A (by omega) (by omega)]
  exact congrArg A.p (Fin.ext (by dsimp only; omega))

lemma pPt_0 : pPt A 0 = A.p 1 := pPt_nat A (j := 0) (by omega)
lemma pPt_1 : pPt A 1 = A.p 2 := pPt_nat A (j := 1) (by omega)

lemma pPt_neg1 : pPt A (-1) = A.p 0 := by
  rw [pPt_eq A (by omega) (by omega)]; rfl

lemma pPt_mem {k : Int} (hk1 : -1 ≤ k) (hk2 : k ≤ 8) : pPt A k ∈ M.X := by
  rw [pPt_eq A hk1 hk2]; exact A.p_mem _

lemma qPt_eq {j : Nat} (hj : j ≤ 7) : qPt A j = A.q ⟨j, by omega⟩ := by
  unfold qPt; rw [dite_eq_left (by omega)]

lemma qPt_mem {j : Nat} (hj : j ≤ 7) : qPt A j ∈ M.X := by
  rw [qPt_eq A hj]; exact A.q_mem _

lemma eVec_eq {j : Nat} (hj : j ≤ 7) : eVec A j = A.e ⟨j, by omega⟩ := by
  unfold eVec; rw [dite_eq_left (by omega)]

lemma tau1_eq {i : Nat} (hi1 : 1 ≤ i) (hi7 : i ≤ 7) :
    tau1 A i = A.tau ⟨i - 1, by omega⟩ := by
  unfold tau1; rw [dite_eq_left ⟨hi1, hi7⟩]

lemma tau1_nonneg (i : Nat) : 0 ≤ tau1 A i := by
  unfold tau1; split_ifs with h
  · exact A.tau_nonneg ⟨i - 1, by omega⟩
  · exact le_refl 0

lemma tau1_sum_eq : (∑ r ∈ Finset.range 7, tau1 A (r + 1)) = ∑ i : Fin 7, A.tau i := by
  refine Finset.sum_bij (fun r hr => (⟨r, Finset.mem_range.mp hr⟩ : Fin 7))
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => congrArg Fin.val h)
    (fun i _ => ⟨i.val, Finset.mem_range.mpr i.isLt, Fin.ext rfl⟩) ?_
  intro r hr
  have hr' := Finset.mem_range.mp hr
  rw [tau1_eq A (by omega) (by omega)]
  congr 1

lemma phiCum_zero : phiCum A 0 = 0 := by simp [phiCum]

lemma phiCum_succ (j : Nat) : phiCum A (j + 1) = phiCum A j + tau1 A (j + 1) :=
  Finset.sum_range_succ _ j

lemma phiCum_nonneg (j : Nat) : 0 ≤ phiCum A j :=
  Finset.sum_nonneg fun r _ => tau1_nonneg A (r + 1)

lemma phiCum_mono {a b : Nat} (hab : a ≤ b) : phiCum A a ≤ phiCum A b := by
  induction hab with
  | refl => exact le_refl _
  | @step m _ ih => rw [phiCum_succ]; linarith [tau1_nonneg A (m + 1)]

lemma phiCum_sub_eq {a b : Nat} (hab : a ≤ b) :
    phiCum A b - phiCum A a = ∑ r ∈ Finset.Ico a b, tau1 A (r + 1) := by
  induction hab with
  | refl => simp
  | @step m h ih =>
    rw [phiCum_succ, Finset.sum_Ico_succ_top h]; linarith

lemma phiCum_seven_lt : phiCum A 7 < Real.pi / 3 := by
  unfold phiCum
  have hsum : ∑ r ∈ Finset.range 7, tau1 A (r + 1) = ∑ i : Fin 7, A.tau i := by
    refine Finset.sum_bij (fun r hr => (⟨r, Finset.mem_range.mp hr⟩ : Fin 7))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => congrArg Fin.val h)
      (fun i _ => ⟨i.val, Finset.mem_range.mpr i.isLt, Fin.ext rfl⟩) ?_
    intro r hr
    have hr' := Finset.mem_range.mp hr
    rw [tau1_eq A (by omega) (by omega)]
    congr 1
  rw [hsum]
  exact A.tau_sum_lt

lemma phiCum_lt {j : Nat} (hj : j ≤ 7) : phiCum A j < Real.pi / 3 :=
  lt_of_le_of_lt (phiCum_mono A hj) (phiCum_seven_lt A)

lemma phiCum_diff_lt {a b : Nat} (ha : a ≤ 7) (hb : b ≤ 7) :
    |phiCum A a - phiCum A b| < Real.pi / 3 := by
  have ha0 := phiCum_nonneg A a
  have hb0 := phiCum_nonneg A b
  have ha1 := phiCum_lt A ha
  have hb1 := phiCum_lt A hb
  rw [abs_lt]; constructor <;> linarith

lemma tau1_lt {i : Nat} (hi1 : 1 ≤ i) (hi7 : i ≤ 7) : tau1 A i < Real.pi / 3 := by
  have h1 : tau1 A i = phiCum A i - phiCum A (i - 1) := by
    have := phiCum_succ A (i - 1)
    rw [show i - 1 + 1 = i by omega] at this; linarith
  linarith [phiCum_nonneg A (i - 1), phiCum_lt A hi7]

lemma pPt_edge_dist {j : Nat} (hj : j ≤ 7) :
    dist (pPt A ((j : Int))) (pPt A (((j + 1 : Nat) : Int))) = 1 := by
  rw [pPt_nat A (by omega), pPt_nat A (by omega)]
  have hm := A.hlen
  have hn : A.C.poly.next ⟨j + 1, by omega⟩ = ⟨j + 2, by omega⟩ := by
    ext; simp [SimplePoly.next, Nat.mod_eq_of_lt (by omega : j + 1 + 1 < A.C.poly.verts.length)]
  change dist (A.C.poly.v ⟨j + 1, by omega⟩) (A.C.poly.v ⟨j + 2, by omega⟩) = 1
  rw [← hn]; exact A.C.edge_dist_one _

lemma pPt_neg1_p0_dist : dist (pPt A (-1)) (pPt A 0) = 1 := by
  rw [pPt_neg1, pPt_0]
  have hm := A.hlen
  have hn : A.C.poly.next ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    ext; simp [SimplePoly.next, Nat.mod_eq_of_lt (by omega : 0 + 1 < A.C.poly.verts.length)]
  change dist (A.C.poly.v ⟨0, by omega⟩) (A.C.poly.v ⟨1, by omega⟩) = 1
  rw [← hn]; exact A.C.edge_dist_one _

lemma eVec_eq_sub {j : Nat} (hj : j ≤ 7) :
    eVec A j = pPt A (((j + 1 : Nat) : Int)) - pPt A ((j : Int)) := by
  have hd : dist (A.p ⟨j + 1, by omega⟩) (A.p ⟨j + 2, by omega⟩) = 1 := by
    have h := pPt_edge_dist A hj
    rwa [pPt_nat A (by omega), pPt_nat A (by omega)] at h
  rw [eVec_eq A hj, pPt_nat A (by omega), pPt_nat A (by omega)]
  unfold AnchoredStrip7.e
  exact dirVec_of_dist_one hd

lemma eVec_unit {j : Nat} (hj : j ≤ 7) :
    (eVec A j) 0 ^ 2 + (eVec A j) 1 ^ 2 = 1 := by
  rw [eVec_eq_sub A hj]
  have hd := pPt_edge_dist A hj
  have hsq := plane_dist_sq (pPt A (((j + 1 : Nat) : Int))) (pPt A ((j : Int)))
  rw [dist_comm, hd] at hsq
  simpa [PiLp.sub_apply] using hsq.symm

lemma qPt_def_eq {j : Nat} (hj : j ≤ 7) :
    qPt A j = pPt A ((j : Int)) + rot60 (eVec A j) := by
  rw [qPt_eq A hj, eVec_eq_sub A hj, pPt_nat A (by omega), pPt_nat A (by omega)]
  rfl

lemma qPt_dists {j : Nat} (hj : j ≤ 7) :
    dist (pPt A ((j : Int))) (qPt A j) = 1 ∧ dist (pPt A (((j + 1 : Nat) : Int))) (qPt A j) = 1 := by
  have hd : dist (A.p ⟨j + 1, by omega⟩) (A.p ⟨j + 2, by omega⟩) = 1 := by
    have h := pPt_edge_dist A hj
    rwa [pPt_nat A (by omega), pPt_nat A (by omega)] at h
  rw [qPt_eq A hj, pPt_nat A (by omega), pPt_nat A (by omega)]
  exact qInt_dists hd

lemma tPt_eq_parallelogram {i : Nat} (hi : i ≤ 6) :
    tPt A i = qPt A i + qPt A (i + 1) - pPt A (((i + 1 : Nat) : Int)) := by
  unfold tPt
  rw [qPt_def_eq A (by omega : i + 1 ≤ 7)]
  abel

lemma tPt_dists {i : Nat} (hi : i ≤ 6) :
    dist (qPt A i) (tPt A i) = 1 ∧ dist (qPt A (i + 1)) (tPt A i) = 1 := by
  constructor
  · have hsq : dist (qPt A i) (tPt A i) ^ 2 = 1 := by
      unfold tPt; rw [plane_dist_sq]
      have hu := eVec_unit A (by omega : i + 1 ≤ 7)
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      simp only [PiLp.add_apply, rot60, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : (qPt A i 0 - (qPt A i 0 + (1 / 2 * eVec A (i + 1) 0 - Real.sqrt 3 / 2 * eVec A (i + 1) 1))) ^ 2 +
          (qPt A i 1 - (qPt A i 1 + (Real.sqrt 3 / 2 * eVec A (i + 1) 0 + 1 / 2 * eVec A (i + 1) 1))) ^ 2 =
          (1 / 4 + Real.sqrt 3 ^ 2 / 4) * (eVec A (i + 1) 0 ^ 2 + eVec A (i + 1) 1 ^ 2) := by ring
      rw [this, h3, hu]; norm_num
    nlinarith [dist_nonneg (x := qPt A i) (y := tPt A i)]
  · rw [tPt_eq_parallelogram A hi]
    have h1 := (qPt_dists A (by omega : i ≤ 7)).2
    have heq : dist (qPt A (i + 1)) (qPt A i + qPt A (i + 1) - pPt A (((i + 1 : Nat) : Int))) =
        dist (pPt A (((i + 1 : Nat) : Int))) (qPt A i) := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1; abel
    rw [heq]; exact h1

/-- Step rotation relation between consecutive strip edges:
`rotBack (e_j) (e_{j+1}) = polarVec (-τ_{j+1})` for every `j ≤ 6`! -/
lemma rotBack_eVec_succ {j : Nat} (hj : j ≤ 6) :
    rotBack (eVec A j) (eVec A (j + 1)) = polarVec (-(tau1 A (j + 1))) := by
  have hm := A.hlen
  have htau : A.C.poly.polyAngle ⟨j + 2, by omega⟩ = Real.pi + tau1 A (j + 1) := by
    rw [tau1_eq A (by omega) (by omega)]; unfold AnchoredStrip7.tau
    simp only [Nat.add_sub_cancel]; ring
  have hnext : A.C.poly.next ⟨j + 2, by omega⟩ = ⟨j + 3, by omega⟩ := by
    ext; simp [SimplePoly.next, Nat.mod_eq_of_lt (by omega : j + 2 + 1 < A.C.poly.verts.length)]
  have hprev : A.C.poly.prev ⟨j + 2, by omega⟩ = ⟨j + 1, by omega⟩ := by
    ext; simp only [SimplePoly.prev]
    rw [show j + 2 + A.C.poly.verts.length - 1 = (j + 1) + A.C.poly.verts.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hang : ccwAngle (eVec A (j + 1)) (-(eVec A j)) = Real.pi + tau1 A (j + 1) := by
    rw [← htau]; unfold SimplePoly.polyAngle
    rw [hnext, hprev]
    have hd1 : dirVec (A.C.poly.v ⟨j + 2, by omega⟩) (A.C.poly.v ⟨j + 3, by omega⟩) = eVec A (j + 1) := by
      rw [eVec_eq A (by omega)]; rfl
    have hd2 : dirVec (A.C.poly.v ⟨j + 2, by omega⟩) (A.C.poly.v ⟨j + 1, by omega⟩) = -(eVec A j) := by
      have hd := pPt_edge_dist A (by omega : j ≤ 7)
      rw [pPt_nat A (by omega), pPt_nat A (by omega)] at hd
      rw [dirVec_of_dist_one (by rwa [dist_comm]), eVec_eq_sub A (by omega),
          pPt_nat A (by omega), pPt_nat A (by omega)]
      simp only [AnchoredStrip7.p]; abel
    rw [hd1, hd2]
  have hu1 := eVec_unit A (by omega : j + 1 ≤ 7)
  have hu0 := eVec_unit A (by omega : j ≤ 7)
  have hneg0 : (-(eVec A j)) 0 ^ 2 + (-(eVec A j)) 1 ^ 2 = 1 := by simp; linarith
  have hdot := cos_ccwAngle hu1 hneg0
  have hcross := sin_ccwAngle hu1 hneg0
  rw [hang, add_comm Real.pi] at hdot hcross
  rw [Real.cos_add_pi] at hdot
  rw [Real.sin_add_pi] at hcross
  unfold dot2 at hdot; unfold cross2 at hcross
  simp only [PiLp.neg_apply] at hdot hcross
  ext i; fin_cases i
  · change eVec A j 0 * eVec A (j + 1) 0 + eVec A j 1 * eVec A (j + 1) 1 = Real.cos (-(tau1 A (j + 1)))
    rw [Real.cos_neg]; linarith
  · change -(eVec A j 1) * eVec A (j + 1) 0 + eVec A j 0 * eVec A (j + 1) 1 = Real.sin (-(tau1 A (j + 1)))
    rw [Real.sin_neg]; linarith

/-- **Fundamental Strip Edge Rotation Theorem:**
In frame `e_k` (`k ≤ 7`), EVERY strip edge `e_j` (`j ≤ 7`) has exact polar vector
`polarVec (phiCum k - phiCum j)`! -/
theorem rotBack_eVec_eq {k j : Nat} (hk : k ≤ 7) (hj : j ≤ 7) :
    rotBack (eVec A k) (eVec A j) = polarVec (phiCum A k - phiCum A j) := by
  -- First prove for `k = 0` by induction on `j`:
  have h0 : ∀ m ≤ 7, rotBack (eVec A 0) (eVec A m) = polarVec (-(phiCum A m)) := by
    intro m hm
    induction m with
    | zero =>
      rw [phiCum_zero, neg_zero, rotBack_self (eVec_unit A (by omega))]
      ext i; fin_cases i <;> simp [polarVec]
    | succ m ih =>
      rw [rotBack_via (eVec_unit A (by omega : m ≤ 7)), ih (by omega),
          rotBack_eVec_succ A (by omega), rotFromX_polarVec, phiCum_succ]
      congr 1; ring
  have h1 := h0 k hk
  have h2 := h0 j hj
  rw [rotBack_via (eVec_unit A (by omega : 0 ≤ 7))]
  -- Need `rotBack (e_k) (e_0) = polarVec (phiCum k)`
  have hinv : rotBack (eVec A k) (eVec A 0) = polarVec (phiCum A k) := by
    have hc : eVec A 0 0 * eVec A k 0 + eVec A 0 1 * eVec A k 1 = Real.cos (-(phiCum A k)) :=
      plane_eq_0 h1
    have hs : -(eVec A 0 1) * eVec A k 0 + eVec A 0 0 * eVec A k 1 = Real.sin (-(phiCum A k)) :=
      plane_eq_1 h1
    rw [Real.cos_neg] at hc; rw [Real.sin_neg] at hs
    ext i; fin_cases i
    · change eVec A k 0 * eVec A 0 0 + eVec A k 1 * eVec A 0 1 = Real.cos (phiCum A k); linarith
    · change -(eVec A k 1) * eVec A 0 0 + eVec A k 0 * eVec A 0 1 = Real.sin (phiCum A k); linarith
  rw [hinv, h2, rotFromX_polarVec, sub_eq_add_neg]

lemma toFrame_pPt_diff_succ {k j : Nat} (hk : k ≤ 7) (hj : j ≤ 7) :
    toFrame (pPt A ((k : Int))) (eVec A k) (pPt A (((j + 1 : Nat) : Int))) -
    toFrame (pPt A ((k : Int))) (eVec A k) (pPt A ((j : Int))) =
      polarVec (phiCum A k - phiCum A j) := by
  rw [toFrame_sub, ← eVec_eq_sub A hj, rotBack_eVec_eq A hk hj]

lemma toFrame_pPt_sub_eq_sum {k a b : Nat} (hk : k ≤ 7) (hab : a ≤ b) (hb : b ≤ 8) :
    toFrame (pPt A ((k : Int))) (eVec A k) (pPt A ((b : Int))) -
    toFrame (pPt A ((k : Int))) (eVec A k) (pPt A ((a : Int))) =
      ∑ j ∈ Finset.Ico a b, polarVec (phiCum A k - phiCum A j) := by
  induction hab with
  | refl => simp
  | @step m h ih =>
    rw [Finset.sum_Ico_succ_top h, ← ih (by omega), ← toFrame_pPt_diff_succ A hk (by omega)]
    abel

lemma toFrame_qPt_eq {k j : Nat} (hk : k ≤ 7) (hj : j ≤ 7) :
    toFrame (pPt A ((k : Int))) (eVec A k) (qPt A j) =
      toFrame (pPt A ((k : Int))) (eVec A k) (pPt A ((j : Int))) +
        polarVec (phiCum A k - phiCum A j + Real.pi / 3) := by
  rw [qPt_def_eq A hj]
  unfold toFrame
  rw [show pPt A ((j : Int)) + rot60 (eVec A j) - pPt A ((k : Int)) =
      (pPt A ((j : Int)) - pPt A ((k : Int))) + rot60 (eVec A j) by abel,
      rotBack_add, rotBack_rot60, rotBack_eVec_eq A hk hj, rot60_polarVec]

lemma toFrame_qPt_sub_pPt_succ {k j : Nat} (hk : k ≤ 7) (hj : j ≤ 7) :
    toFrame (pPt A ((k : Int))) (eVec A k) (qPt A j) -
    toFrame (pPt A ((k : Int))) (eVec A k) (pPt A (((j + 1 : Nat) : Int))) =
      polarVec (phiCum A k - phiCum A j + 2 * Real.pi / 3) := by
  rw [toFrame_qPt_eq A hk hj]
  have hsub := toFrame_pPt_diff_succ A hk hj
  have h1 : toFrame (pPt A ((k : Int))) (eVec A k) (pPt A ((j : Int))) +
      polarVec (phiCum A k - phiCum A j + Real.pi / 3) -
      toFrame (pPt A ((k : Int))) (eVec A k) (pPt A (((j + 1 : Nat) : Int))) =
      polarVec (phiCum A k - phiCum A j + Real.pi / 3) - polarVec (phiCum A k - phiCum A j) := by
    rw [← hsub]; abel
  rw [h1]
  set α := phiCum A k - phiCum A j
  ext i; fin_cases i
  · change Real.cos (α + Real.pi / 3) - Real.cos α = Real.cos (α + 2 * Real.pi / 3)
    rw [Real.cos_add, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  · change Real.sin (α + Real.pi / 3) - Real.sin α = Real.sin (α + 2 * Real.pi / 3)
    rw [Real.sin_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

lemma toFrame_pPt_succ_sub_qPt {k j : Nat} (hk : k ≤ 7) (hj : j ≤ 7) :
    toFrame (pPt A ((k : Int))) (eVec A k) (pPt A (((j + 1 : Nat) : Int))) -
    toFrame (pPt A ((k : Int))) (eVec A k) (qPt A j) =
      polarVec (phiCum A k - phiCum A j - Real.pi / 3) := by
  have h := toFrame_qPt_sub_pPt_succ A hk hj
  have hneg : toFrame (pPt A ((k : Int))) (eVec A k) (pPt A (((j + 1 : Nat) : Int))) -
      toFrame (pPt A ((k : Int))) (eVec A k) (qPt A j) =
      -(polarVec (phiCum A k - phiCum A j + 2 * Real.pi / 3)) := by rw [← h]; abel
  rw [hneg, polarVec_neg, ← polarVec_sub_two_pi]
  congr 1; ring

lemma toFrame_tPt_eq {k j : Nat} (hk : k ≤ 7) (hj : j ≤ 6) :
    toFrame (pPt A ((k : Int))) (eVec A k) (tPt A j) =
      toFrame (pPt A ((k : Int))) (eVec A k) (qPt A j) +
        polarVec (phiCum A k - phiCum A (j + 1) + Real.pi / 3) := by
  unfold tPt toFrame
  rw [show qPt A j + rot60 (eVec A (j + 1)) - pPt A ((k : Int)) =
      (qPt A j - pPt A ((k : Int))) + rot60 (eVec A (j + 1)) by abel,
      rotBack_add, rotBack_rot60, rotBack_eVec_eq A hk (by omega), rot60_polarVec]

lemma toFrame_tPt_sub_qPt_succ {k j : Nat} (hk : k ≤ 7) (hj : j ≤ 6) :
    toFrame (pPt A ((k : Int))) (eVec A k) (tPt A j) -
    toFrame (pPt A ((k : Int))) (eVec A k) (qPt A (j + 1)) =
      polarVec (phiCum A k - phiCum A j + 2 * Real.pi / 3) := by
  rw [tPt_eq_parallelogram A hj, toFrame_sub,
      show qPt A j + qPt A (j + 1) - pPt A (((j + 1 : Nat) : Int)) - qPt A (j + 1) =
        qPt A j - pPt A (((j + 1 : Nat) : Int)) by abel,
      ← toFrame_sub]
  exact toFrame_qPt_sub_pPt_succ A hk (by omega)

lemma toFrame_qPt_succ_sub_tPt {k j : Nat} (hk : k ≤ 7) (hj : j ≤ 6) :
    toFrame (pPt A ((k : Int))) (eVec A k) (qPt A (j + 1)) -
    toFrame (pPt A ((k : Int))) (eVec A k) (tPt A j) =
      polarVec (phiCum A k - phiCum A j - Real.pi / 3) := by
  have h := toFrame_tPt_sub_qPt_succ A hk hj
  have hneg : toFrame (pPt A ((k : Int))) (eVec A k) (qPt A (j + 1)) -
      toFrame (pPt A ((k : Int))) (eVec A k) (tPt A j) =
      -(polarVec (phiCum A k - phiCum A j + 2 * Real.pi / 3)) := by rw [← h]; abel
  rw [hneg, polarVec_neg, ← polarVec_sub_two_pi]
  congr 1; ring

/-- Polar angle of `p_{-1}` around `p_0` in frame `(p_0, e_0)` is `θ_0 = C.poly.polyAngle ⟨1, _⟩ ∈ [2π/3, 5π/3)`! -/
lemma toFrame_pm1_polar :
    let θ0 := A.C.poly.polyAngle ⟨1, by have := A.hlen; omega⟩
    toFrame (pPt A 0) (eVec A 0) (pPt A (-1)) = polarVec θ0 ∧
    2 * Real.pi / 3 ≤ θ0 ∧ θ0 < 5 * Real.pi / 3 := by
  have hm := A.hlen
  set θ0 := A.C.poly.polyAngle ⟨1, by omega⟩
  have hnext : A.C.poly.next ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
    ext; simp [SimplePoly.next, Nat.mod_eq_of_lt (by omega : 1 + 1 < A.C.poly.verts.length)]
  have hprev : A.C.poly.prev ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    ext; simp only [SimplePoly.prev]
    rw [show 1 + A.C.poly.verts.length - 1 = 0 + A.C.poly.verts.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hθ0_eq : θ0 = ccwAngle (eVec A 0) (pPt A (-1) - pPt A 0) := by
    change A.C.poly.polyAngle ⟨1, by omega⟩ = _
    unfold SimplePoly.polyAngle; rw [hnext, hprev]
    have hd1 : dirVec (A.C.poly.v ⟨1, by omega⟩) (A.C.poly.v ⟨2, by omega⟩) = eVec A 0 := by
      rw [eVec_eq A (by omega)]; rfl
    have hd2 : dirVec (A.C.poly.v ⟨1, by omega⟩) (A.C.poly.v ⟨0, by omega⟩) = pPt A (-1) - pPt A 0 := by
      have hdist : dist (A.C.poly.v ⟨1, by omega⟩) (A.C.poly.v ⟨0, by omega⟩) = 1 := by
        have h := pPt_neg1_p0_dist A
        rw [pPt_neg1, pPt_0, dist_comm] at h; exact h
      rw [dirVec_of_dist_one hdist, pPt_neg1, pPt_0]; rfl
    rw [hd1, hd2]
  have hu0 := eVec_unit A (by omega : 0 ≤ 7)
  have hupm : (pPt A (-1) - pPt A 0) 0 ^ 2 + (pPt A (-1) - pPt A 0) 1 ^ 2 = 1 := by
    have hd := pPt_neg1_p0_dist A
    have hsq := plane_dist_sq (pPt A (-1)) (pPt A 0)
    rw [hd] at hsq; simpa [PiLp.sub_apply] using hsq.symm
  have htf : toFrame (pPt A 0) (eVec A 0) (pPt A (-1)) = polarVec θ0 := by
    have hc := cos_ccwAngle hu0 hupm
    have hs := sin_ccwAngle hu0 hupm
    rw [← hθ0_eq] at hc hs
    ext i; fin_cases i
    · change eVec A 0 0 * (pPt A (-1) 0 - pPt A 0 0) + eVec A 0 1 * (pPt A (-1) 1 - pPt A 0 1) = Real.cos θ0
      unfold dot2 at hc; simp only [PiLp.sub_apply] at hc; linarith
    · change -(eVec A 0 1) * (pPt A (-1) 0 - pPt A 0 0) + eVec A 0 0 * (pPt A (-1) 1 - pPt A 0 1) = Real.sin θ0
      unfold cross2 at hs; simp only [PiLp.sub_apply] at hs; linarith
  have hge : 2 * Real.pi / 3 ≤ θ0 := by
    have h := outer_vertex_angle_ge_deg M.hX A.C ⟨1, by omega⟩
    rw [A.deg_p0] at h; norm_num at h; linarith
  have hle : θ0 ≤ 5 * Real.pi / 3 := by
    have hd01 : dist (pPt A 0) (pPt A 1) = 1 := pPt_edge_dist A (j := 0) (by omega)
    have hd0m : dist (pPt A 0) (pPt A (-1)) = 1 := by rw [dist_comm]; exact pPt_neg1_p0_dist A
    have hne : pPt A 1 ≠ pPt A (-1) := by
      rw [pPt_1, pPt_neg1]
      intro h; have := congrArg Fin.val (A.C.poly.v_inj h); dsimp only at this; omega
    have h1m : 1 ≤ dist (pPt A 1) (pPt A (-1)) :=
      M.hX (pPt_mem A (by omega) (by omega)) (pPt_mem A (by omega) (by omega)) hne
    have hbd := (ccwAngle_unit_nb_bounds hd01 hd0m h1m).2
    have he0 : eVec A 0 = pPt A 1 - pPt A 0 := eVec_eq_sub A (j := 0) (by omega)
    rw [dirVec_of_dist_one hd01, dirVec_of_dist_one hd0m, ← he0, ← hθ0_eq] at hbd
    exact hbd
  have hne5 : θ0 ≠ 5 * Real.pi / 3 := by
    intro heq
    have hqext : pPt A (-1) = qExt (pPt A 0) (pPt A 1) := by
      apply toFrame_inj (o := pPt A 0) (e := eVec A 0) hu0
      rw [htf, heq, toFrame_qExt, toFrame_self]
      have hp1 : toFrame (pPt A 0) (eVec A 0) (pPt A 1) = !₂[(1 : ℝ), 0] := by
        have he0 : eVec A 0 = pPt A 1 - pPt A 0 := eVec_eq_sub A (j := 0) (by omega)
        unfold toFrame; rw [← he0, rotBack_self hu0]
      rw [hp1]
      ext i; fin_cases i
      · change Real.cos (5 * Real.pi / 3) = 0 + (1 / 2 * (1 - 0) + Real.sqrt 3 / 2 * (0 - 0))
        rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
            Real.cos_pi_div_three]; ring
      · change Real.sin (5 * Real.pi / 3) = 0 + (-(Real.sqrt 3 / 2) * (1 - 0) + 1 / 2 * (0 - 0))
        rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub,
            Real.sin_pi_div_three]; ring
    have hnot := A.C.qExt_not_mem ⟨1, by omega⟩
    rw [hnext] at hnot
    have hmem : qExt (A.C.poly.v ⟨1, by omega⟩) (A.C.poly.v ⟨2, by omega⟩) ∈ M.X := by
      have : qExt (pPt A 0) (pPt A 1) = qExt (A.C.poly.v ⟨1, by omega⟩) (A.C.poly.v ⟨2, by omega⟩) := by
        rw [pPt_0, pPt_1]; rfl
      rw [← this, ← hqext]; exact pPt_mem A (by omega) (by omega)
    exact hnot hmem
  exact ⟨htf, hge, lt_of_le_of_ne hle hne5⟩

/-- **Lemma A.7(1a):** In frame `(p_0, e_0)`, `Re(p_{-1}) < 1/2` strictly! -/
lemma re_pm1_lt_half : (toFrame (pPt A 0) (eVec A 0) (pPt A (-1))) 0 < 1 / 2 := by
  obtain ⟨htf, hge, hlt⟩ := toFrame_pm1_polar A
  rw [htf]
  change Real.cos _ < 1 / 2
  set θ0 := A.C.poly.polyAngle ⟨1, by have := A.hlen; omega⟩
  by_cases hpi : θ0 ≤ Real.pi
  · have h1 : Real.cos θ0 ≤ Real.cos (2 * Real.pi / 3) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hpi⟩ hge
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three] at h1
    linarith
  · push Not at hpi
    have h1 : Real.cos (2 * Real.pi - θ0) < Real.cos (Real.pi / 3) :=
      Real.strictAntiOn_cos
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith)
    rw [Real.cos_two_pi_sub, Real.cos_pi_div_three] at h1
    exact h1

/-! ## Section 3: Lemma A.7 (Base Strip Separations), Lemma A.9, and Exact `p_0..p_7` Neighborhoods -/

lemma cos_gt_half_of_abs_lt_pi_div_three {α : ℝ} (h : |α| < Real.pi / 3) :
    1 / 2 < Real.cos α := by
  have h1 : Real.cos |α| > Real.cos (Real.pi / 3) :=
    Real.strictAntiOn_cos
      ⟨abs_nonneg α, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h
  rw [Real.cos_abs, Real.cos_pi_div_three] at h1
  exact h1

lemma cos_ge_half_of_Icc {α : ℝ} (h1 : -(Real.pi / 3) ≤ α) (h2 : α ≤ Real.pi / 3) :
    1 / 2 ≤ Real.cos α := by
  have habs : |α| ≤ Real.pi / 3 := abs_le.mpr ⟨h1, h2⟩
  have hc : Real.cos (Real.pi / 3) ≤ Real.cos |α| :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg α, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs
  rw [Real.cos_abs, Real.cos_pi_div_three] at hc
  exact hc

lemma re_pPt_step_gt_half {k j : Nat} (hk : k ≤ 7) (hj : j ≤ 7) :
    1 / 2 < (polarVec (phiCum A k - phiCum A j)) 0 :=
  cos_gt_half_of_abs_lt_pi_div_three (phiCum_diff_lt A hk hj)

lemma plane_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Plane) (c : Fin 2) :
    (∑ j ∈ s, f j) c = ∑ j ∈ s, (f j) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

lemma re_pPt_diff_gt_half_mul {k a b : Nat} (hk : k ≤ 7) (hab : a ≤ b) (hb : b ≤ 8) :
    ((b - a : Nat) : ℝ) / 2 ≤
      (toFrame (pPt A ((k : Int))) (eVec A k) (pPt A ((b : Int)))) 0 -
      (toFrame (pPt A ((k : Int))) (eVec A k) (pPt A ((a : Int)))) 0 := by
  have hsub := toFrame_pPt_sub_eq_sum A hk hab hb
  have h0 : (toFrame (pPt A ((k : Int))) (eVec A k) (pPt A ((b : Int)))) 0 -
      (toFrame (pPt A ((k : Int))) (eVec A k) (pPt A ((a : Int)))) 0 =
      ∑ j ∈ Finset.Ico a b, (polarVec (phiCum A k - phiCum A j)) 0 := by
    have := plane_eq_0 hsub
    rw [PiLp.sub_apply, plane_sum_apply] at this
    exact this
  rw [h0]
  calc ((b - a : Nat) : ℝ) / 2 = ∑ _j ∈ Finset.Ico a b, (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    _ ≤ ∑ j ∈ Finset.Ico a b, (polarVec (phiCum A k - phiCum A j)) 0 :=
        Finset.sum_le_sum fun j hj => le_of_lt (re_pPt_step_gt_half A hk (by
          have := (Finset.mem_Ico.mp hj).2; omega))

lemma re_pPt_diff_strict_gt_half_mul {k a b : Nat} (hk : k ≤ 7) (hab : a < b) (hb : b ≤ 8) :
    ((b - a : Nat) : ℝ) / 2 <
      (toFrame (pPt A ((k : Int))) (eVec A k) (pPt A ((b : Int)))) 0 -
      (toFrame (pPt A ((k : Int))) (eVec A k) (pPt A ((a : Int)))) 0 := by
  have hsub := toFrame_pPt_sub_eq_sum A hk (le_of_lt hab) hb
  have h0 : (toFrame (pPt A ((k : Int))) (eVec A k) (pPt A ((b : Int)))) 0 -
      (toFrame (pPt A ((k : Int))) (eVec A k) (pPt A ((a : Int)))) 0 =
      ∑ j ∈ Finset.Ico a b, (polarVec (phiCum A k - phiCum A j)) 0 := by
    have := plane_eq_0 hsub
    rw [PiLp.sub_apply, plane_sum_apply] at this
    exact this
  rw [h0]
  have hne : (Finset.Ico a b).Nonempty := ⟨a, Finset.mem_Ico.mpr ⟨le_refl _, hab⟩⟩
  calc ((b - a : Nat) : ℝ) / 2 = ∑ _j ∈ Finset.Ico a b, (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    _ < ∑ j ∈ Finset.Ico a b, (polarVec (phiCum A k - phiCum A j)) 0 :=
        Finset.sum_lt_sum_of_nonempty hne fun j hj => re_pPt_step_gt_half A hk (by
          have := (Finset.mem_Ico.mp hj).2; omega)

/-- **Lemma A.7(1b):** `dist p_{-1} p_j > 1` (`1 ≤ j ≤ 8`). -/
theorem sep_pm1_p {j : Nat} (hj1 : 1 ≤ j) (hj8 : j ≤ 8) :
    1 < dist (pPt A (-1)) (pPt A ((j : Int))) := by
  by_cases hj : j = 1
  · subst hj
    change 1 < dist (pPt A (-1)) (pPt A 1)
    rw [← toFrame_dist (o := pPt A 0) (e := eVec A 0) (eVec_unit A (by omega))]
    obtain ⟨htf, _, _⟩ := toFrame_pm1_polar A
    have hre := re_pm1_lt_half A
    have hp1 : toFrame (pPt A 0) (eVec A 0) (pPt A 1) = !₂[(1 : ℝ), 0] := by
      have he0 : eVec A 0 = pPt A 1 - pPt A 0 := eVec_eq_sub A (j := 0) (by omega)
      unfold toFrame; rw [← he0, rotBack_self (eVec_unit A (by omega))]
    have hsq : 1 < dist (toFrame (pPt A 0) (eVec A 0) (pPt A (-1))) (toFrame (pPt A 0) (eVec A 0) (pPt A 1)) ^ 2 := by
      rw [plane_dist_sq, htf, hp1]
      have hsc := Real.sin_sq_add_cos_sq (A.C.poly.polyAngle ⟨1, by have := A.hlen; omega⟩)
      rw [htf] at hre
      change (Real.cos _ - 1) ^ 2 + (Real.sin _ - 0) ^ 2 > 1
      change Real.cos _ < 1 / 2 at hre
      linarith
    nlinarith [dist_nonneg (x := toFrame (pPt A 0) (eVec A 0) (pPt A (-1)))
      (y := toFrame (pPt A 0) (eVec A 0) (pPt A 1))]
  · rw [← toFrame_dist (o := pPt A 0) (e := eVec A 0) (eVec_unit A (by omega))]
    apply plane_dist_gt_one_of_coord0
    have hre := re_pm1_lt_half A
    have hp0 : (toFrame (pPt A 0) (eVec A 0) (pPt A 0)) 0 = 0 := by rw [toFrame_self]; rfl
    have hp1 : (toFrame (pPt A 0) (eVec A 0) (pPt A 1)) 0 = 1 := by
      have h := plane_eq_0 (toFrame_pPt_diff_succ A (k := 0) (j := 0) (by omega) (by omega))
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, PiLp.sub_apply, sub_self, polarVec,
        Real.cos_zero, hp0, sub_zero, Fin.isValue, Matrix.cons_val_zero] at h
      exact h
    have hdiff := re_pPt_diff_strict_gt_half_mul A (k := 0) (a := 1) (b := j) (by omega) (by omega) hj8
    simp only [Nat.cast_zero, Nat.cast_one] at hdiff
    have hj_ge : (1 : ℝ) ≤ ((j - 1 : Nat) : ℝ) := by exact_mod_cast (show 1 ≤ j - 1 by omega)
    linarith

/-- **Lemma A.7(1c):** `dist p_{-1} q_j > 1` (`1 ≤ j ≤ 7`). -/
theorem sep_pm1_q {j : Nat} (hj1 : 1 ≤ j) (hj7 : j ≤ 7) :
    1 < dist (pPt A (-1)) (qPt A j) := by
  rw [← toFrame_dist (o := pPt A 0) (e := eVec A 0) (eVec_unit A (by omega))]
  apply plane_dist_gt_one_of_coord0
  have hre := re_pm1_lt_half A
  have hp0 : (toFrame (pPt A 0) (eVec A 0) (pPt A 0)) 0 = 0 := by rw [toFrame_self]; rfl
  have hp1 : (toFrame (pPt A 0) (eVec A 0) (pPt A 1)) 0 = 1 := by
    have h := plane_eq_0 (toFrame_pPt_diff_succ A (k := 0) (j := 0) (by omega) (by omega))
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, PiLp.sub_apply, sub_self, polarVec,
      Real.cos_zero, hp0, sub_zero, Fin.isValue, Matrix.cons_val_zero] at h
    exact h
  have hpj : 1 ≤ (toFrame (pPt A 0) (eVec A 0) (pPt A ((j : Int)))) 0 := by
    have h := re_pPt_diff_gt_half_mul A (k := 0) (a := 1) (b := j) (by omega) hj1 (by omega)
    simp only [Nat.cast_zero, Nat.cast_one] at h
    have : (0 : ℝ) ≤ ((j - 1 : Nat) : ℝ) / 2 := by positivity
    linarith
  have hq := plane_eq_0 (toFrame_qPt_eq A (k := 0) (j := j) (by omega) hj7)
  simp only [Nat.cast_zero, PiLp.add_apply] at hq
  have hcos : 1 / 2 ≤ (polarVec (phiCum A 0 - phiCum A j + Real.pi / 3)) 0 :=
    cos_ge_half_of_Icc (by linarith [phiCum_zero A, phiCum_lt A hj7, Real.pi_pos])
      (by linarith [phiCum_zero A, phiCum_nonneg A j])
  linarith

/-- **Lemma A.7(1d):** `dist p_{-1} t_j > 1` (`1 ≤ j ≤ 4`). -/
theorem sep_pm1_t {j : Nat} (hj1 : 1 ≤ j) (hj6 : j ≤ 6) :
    1 < dist (pPt A (-1)) (tPt A j) := by
  rw [← toFrame_dist (o := pPt A 0) (e := eVec A 0) (eVec_unit A (by omega))]
  apply plane_dist_gt_one_of_coord0
  have hre := re_pm1_lt_half A
  have hp0 : (toFrame (pPt A 0) (eVec A 0) (pPt A 0)) 0 = 0 := by rw [toFrame_self]; rfl
  have hp1 : (toFrame (pPt A 0) (eVec A 0) (pPt A 1)) 0 = 1 := by
    have h := plane_eq_0 (toFrame_pPt_diff_succ A (k := 0) (j := 0) (by omega) (by omega))
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, PiLp.sub_apply, sub_self, polarVec,
      Real.cos_zero, hp0, sub_zero, Fin.isValue, Matrix.cons_val_zero] at h
    exact h
  have hpj : 1 ≤ (toFrame (pPt A 0) (eVec A 0) (pPt A ((j : Int)))) 0 := by
    have h := re_pPt_diff_gt_half_mul A (k := 0) (a := 1) (b := j) (by omega) hj1 (by omega)
    simp only [Nat.cast_zero, Nat.cast_one] at h
    have : (0 : ℝ) ≤ ((j - 1 : Nat) : ℝ) / 2 := by positivity
    linarith
  have hq := plane_eq_0 (toFrame_qPt_eq A (k := 0) (j := j) (by omega) (by omega))
  have ht := plane_eq_0 (toFrame_tPt_eq A (k := 0) (j := j) (by omega) hj6)
  simp only [Nat.cast_zero, PiLp.add_apply] at hq ht
  have hc1 : 1 / 2 ≤ (polarVec (phiCum A 0 - phiCum A j + Real.pi / 3)) 0 :=
    cos_ge_half_of_Icc (by linarith [phiCum_zero A, phiCum_lt A (by omega : j ≤ 7), Real.pi_pos])
      (by linarith [phiCum_zero A, phiCum_nonneg A j])
  have hc2 : 1 / 2 ≤ (polarVec (phiCum A 0 - phiCum A (j + 1) + Real.pi / 3)) 0 :=
    cos_ge_half_of_Icc (by linarith [phiCum_zero A, phiCum_lt A (by omega : j + 1 ≤ 7), Real.pi_pos])
      (by linarith [phiCum_zero A, phiCum_nonneg A (j + 1)])
  linarith

/-- **Lemma A.7(2):** `dist p_a p_b > 1` for `0 ≤ a`, `a + 2 ≤ b ≤ 8`. -/
theorem sep_p_p {a b : Nat} (hab : a + 2 ≤ b) (hb : b ≤ 8) :
    1 < dist (pPt A ((a : Int))) (pPt A ((b : Int))) := by
  rw [← toFrame_dist (o := pPt A ((a : Int))) (e := eVec A a) (eVec_unit A (by omega))]
  apply plane_dist_gt_one_of_coord0
  have ha0 : (toFrame (pPt A ((a : Int))) (eVec A a) (pPt A ((a : Int)))) 0 = 0 := by
    rw [toFrame_self]; rfl
  have ha1 : (toFrame (pPt A ((a : Int))) (eVec A a) (pPt A (((a + 1 : Nat) : Int)))) 0 = 1 := by
    have h := plane_eq_0 (toFrame_pPt_diff_succ A (k := a) (j := a) (by omega) (by omega))
    simp only [PiLp.sub_apply, sub_self, polarVec, Real.cos_zero, ha0, sub_zero] at h
    exact h
  have hdiff := re_pPt_diff_strict_gt_half_mul A (k := a) (a := a + 1) (b := b) (by omega) (by omega) hb
  have hge : (1 : ℝ) ≤ ((b - (a + 1) : Nat) : ℝ) := by exact_mod_cast (show 1 ≤ b - (a + 1) by omega)
  linarith

/-- **Lemma A.7(3):** `dist p_a q_b > 1` for `0 ≤ a ≤ 8`, `0 ≤ b ≤ 7`, `a ≠ b ∧ a ≠ b + 1`. -/
theorem sep_p_q {a b : Nat} (ha : a ≤ 8) (hb : b ≤ 7) (hne1 : a ≠ b) (hne2 : a ≠ b + 1) :
    1 < dist (pPt A ((a : Int))) (qPt A b) := by
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · -- `a < b`: project in frame `(p_a, e_a)`!
    rw [← toFrame_dist (o := pPt A ((a : Int))) (e := eVec A a) (eVec_unit A (by omega))]
    apply plane_dist_gt_one_of_coord0
    have ha0 : (toFrame (pPt A ((a : Int))) (eVec A a) (pPt A ((a : Int)))) 0 = 0 := by
      rw [toFrame_self]; rfl
    have ha1 : (toFrame (pPt A ((a : Int))) (eVec A a) (pPt A (((a + 1 : Nat) : Int)))) 0 = 1 := by
      have h := plane_eq_0 (toFrame_pPt_diff_succ A (k := a) (j := a) (by omega) (by omega))
      simp only [PiLp.sub_apply, sub_self, polarVec, Real.cos_zero, ha0, sub_zero] at h
      exact h
    have hpb : 1 ≤ (toFrame (pPt A ((a : Int))) (eVec A a) (pPt A ((b : Int)))) 0 := by
      have h := re_pPt_diff_gt_half_mul A (k := a) (a := a + 1) (b := b) (by omega) (by omega) (by omega)
      have : (0 : ℝ) ≤ ((b - (a + 1) : Nat) : ℝ) / 2 := by positivity
      linarith
    have hq := plane_eq_0 (toFrame_qPt_eq A (k := a) (j := b) (by omega) hb)
    simp only [PiLp.add_apply] at hq
    have hc : 1 / 2 ≤ (polarVec (phiCum A a - phiCum A b + Real.pi / 3)) 0 :=
      cos_ge_half_of_Icc
        (by linarith [phiCum_diff_lt A (by omega : a ≤ 7) hb, abs_lt.mp (phiCum_diff_lt A (by omega : a ≤ 7) hb)])
        (by linarith [phiCum_mono A (le_of_lt hlt)])
    linarith
  · -- `a ≥ b + 2`: project in frame `(p_b, e_b)`!
    have hba : b + 2 ≤ a := by omega
    rw [← toFrame_dist (o := pPt A ((b : Int))) (e := eVec A b) (eVec_unit A hb)]
    apply plane_dist_gt_one_of_coord0_rev
    have hb0 : (toFrame (pPt A ((b : Int))) (eVec A b) (pPt A ((b : Int)))) 0 = 0 := by
      rw [toFrame_self]; rfl
    have hqb : (toFrame (pPt A ((b : Int))) (eVec A b) (qPt A b)) 0 = 1 / 2 := by
      have h := plane_eq_0 (toFrame_qPt_eq A (k := b) (j := b) hb hb)
      simp only [PiLp.add_apply, sub_self, zero_add, polarVec, Real.cos_pi_div_three, hb0] at h
      exact h
    have hb1 : (toFrame (pPt A ((b : Int))) (eVec A b) (pPt A (((b + 1 : Nat) : Int)))) 0 = 1 := by
      have h := plane_eq_0 (toFrame_pPt_diff_succ A (k := b) (j := b) hb hb)
      simp only [PiLp.sub_apply, sub_self, polarVec, Real.cos_zero, hb0, sub_zero] at h
      exact h
    have hdiff := re_pPt_diff_strict_gt_half_mul A (k := b) (a := b + 1) (b := a) hb (by omega) ha
    have hge : (1 : ℝ) ≤ ((a - (b + 1) : Nat) : ℝ) := by exact_mod_cast (show 1 ≤ a - (b + 1) by omega)
    linarith

/-- Helper: `‖polarVec α + polarVec β‖² = 2 + 2 * cos(α - β)`. -/
lemma polarVec_add_norm_sq (α β : ℝ) :
    (polarVec α 0 + polarVec β 0) ^ 2 + (polarVec α 1 + polarVec β 1) ^ 2 =
      2 + 2 * Real.cos (α - β) := by
  rw [Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq α
  have h2 := Real.sin_sq_add_cos_sq β
  simp only [polarVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- **Lemma A.7(4):** `dist p_a t_b > 1` for ALL `0 ≤ a ≤ 8`, `0 ≤ b ≤ 6`. -/
theorem sep_p_t {a b : Nat} (ha : a ≤ 8) (hb : b ≤ 6) :
    1 < dist (pPt A ((a : Int))) (tPt A b) := by
  by_cases hlt : a < b
  · -- `a < b`: in frame `(p_a, e_a)`, `t_b 0 ≥ 1 + 1/2 + 1/2 = 2 > 1`!
    rw [← toFrame_dist (o := pPt A ((a : Int))) (e := eVec A a) (eVec_unit A (by omega))]
    apply plane_dist_gt_one_of_coord0
    have ha0 : (toFrame (pPt A ((a : Int))) (eVec A a) (pPt A ((a : Int)))) 0 = 0 := by
      rw [toFrame_self]; rfl
    have ha1 : (toFrame (pPt A ((a : Int))) (eVec A a) (pPt A (((a + 1 : Nat) : Int)))) 0 = 1 := by
      have h := plane_eq_0 (toFrame_pPt_diff_succ A (k := a) (j := a) (by omega) (by omega))
      simp only [PiLp.sub_apply, sub_self, polarVec, Real.cos_zero, ha0, sub_zero] at h
      exact h
    have hpb : 1 ≤ (toFrame (pPt A ((a : Int))) (eVec A a) (pPt A ((b : Int)))) 0 := by
      have h := re_pPt_diff_gt_half_mul A (k := a) (a := a + 1) (b := b) (by omega) (by omega) (by omega)
      have : (0 : ℝ) ≤ ((b - (a + 1) : Nat) : ℝ) / 2 := by positivity
      linarith
    have hq := plane_eq_0 (toFrame_qPt_eq A (k := a) (j := b) (by omega) (by omega))
    have ht := plane_eq_0 (toFrame_tPt_eq A (k := a) (j := b) (by omega) hb)
    simp only [PiLp.add_apply] at hq ht
    have hc1 : 1 / 2 ≤ (polarVec (phiCum A a - phiCum A b + Real.pi / 3)) 0 :=
      cos_ge_half_of_Icc
        (by linarith [abs_lt.mp (phiCum_diff_lt A (by omega : a ≤ 7) (by omega : b ≤ 7))])
        (by linarith [phiCum_mono A (le_of_lt hlt)])
    have hc2 : 1 / 2 ≤ (polarVec (phiCum A a - phiCum A (b + 1) + Real.pi / 3)) 0 :=
      cos_ge_half_of_Icc
        (by linarith [abs_lt.mp (phiCum_diff_lt A (by omega : a ≤ 7) (by omega : b + 1 ≤ 7))])
        (by linarith [phiCum_mono A (by omega : a ≤ b + 1)])
    linarith
  · by_cases hab0 : a = b
    · -- `a = b`: `|t_b - p_b|^2 = |polarVec (π/3) + polarVec (π/3 - τ_{b+1})|^2 = 2 + 2 cos(τ_{b+1}) > 3 > 1`!
      subst hab0
      rw [← toFrame_dist (o := pPt A ((a : Int))) (e := eVec A a) (eVec_unit A (by omega))]
      have ha0 : toFrame (pPt A ((a : Int))) (eVec A a) (pPt A ((a : Int))) = !₂[(0 : ℝ), 0] :=
        toFrame_self _ _
      have hq := toFrame_qPt_eq A (k := a) (j := a) (by omega) (by omega)
      have ht := toFrame_tPt_eq A (k := a) (j := a) (by omega) hb
      rw [hq, ha0] at ht
      have hsq : 1 < dist (toFrame (pPt A ((a : Int))) (eVec A a) (pPt A ((a : Int))))
          (toFrame (pPt A ((a : Int))) (eVec A a) (tPt A a)) ^ 2 := by
        rw [plane_dist_sq, ha0, ht]
        have hsum : (0 - ((0 + polarVec (phiCum A a - phiCum A a + Real.pi / 3) 0) +
              polarVec (phiCum A a - phiCum A (a + 1) + Real.pi / 3) 0)) ^ 2 +
            (0 - ((0 + polarVec (phiCum A a - phiCum A a + Real.pi / 3) 1) +
              polarVec (phiCum A a - phiCum A (a + 1) + Real.pi / 3) 1)) ^ 2 =
            2 + 2 * Real.cos ((phiCum A a - phiCum A a + Real.pi / 3) -
              (phiCum A a - phiCum A (a + 1) + Real.pi / 3)) := by
          have := polarVec_add_norm_sq (phiCum A a - phiCum A a + Real.pi / 3)
            (phiCum A a - phiCum A (a + 1) + Real.pi / 3)
          linarith
        have hcos : 1 / 2 < Real.cos ((phiCum A a - phiCum A a + Real.pi / 3) -
            (phiCum A a - phiCum A (a + 1) + Real.pi / 3)) := by
          rw [show (phiCum A a - phiCum A a + Real.pi / 3) -
              (phiCum A a - phiCum A (a + 1) + Real.pi / 3) = phiCum A (a + 1) - phiCum A a by ring]
          exact cos_gt_half_of_abs_lt_pi_div_three (phiCum_diff_lt A (by omega) (by omega))
        simp only [PiLp.add_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      nlinarith [dist_nonneg (x := toFrame (pPt A ((a : Int))) (eVec A a) (pPt A ((a : Int))))
        (y := toFrame (pPt A ((a : Int))) (eVec A a) (tPt A a))]
    · by_cases hab1 : a = b + 1
      · -- `a = b + 1`: `|t_b - p_{b+1}|^2 = |polarVec (2π/3) + polarVec (π/3 - τ_{b+1})|^2 = 2 + 2 cos(π/3 + τ_{b+1}) > 1`!
        subst hab1
        rw [← toFrame_dist (o := pPt A ((b : Int))) (e := eVec A b) (eVec_unit A (by omega))]
        have hdiff : toFrame (pPt A ((b : Int))) (eVec A b) (tPt A b) -
            toFrame (pPt A ((b : Int))) (eVec A b) (pPt A (((b + 1 : Nat) : Int))) =
            polarVec (2 * Real.pi / 3) + polarVec (Real.pi / 3 - tau1 A (b + 1)) := by
          have h1 := toFrame_tPt_eq A (k := b) (j := b) (by omega) hb
          have h2 := toFrame_qPt_sub_pPt_succ A (k := b) (j := b) (by omega) (by omega)
          have h3 : phiCum A b - phiCum A (b + 1) = -(tau1 A (b + 1)) := by rw [phiCum_succ]; ring
          rw [h1, h3, show -(tau1 A (b + 1)) + Real.pi / 3 = Real.pi / 3 - tau1 A (b + 1) by ring]
          have h4 : toFrame (pPt A ((b : Int))) (eVec A b) (qPt A b) +
              polarVec (Real.pi / 3 - tau1 A (b + 1)) -
              toFrame (pPt A ((b : Int))) (eVec A b) (pPt A (((b + 1 : Nat) : Int))) =
              (toFrame (pPt A ((b : Int))) (eVec A b) (qPt A b) -
               toFrame (pPt A ((b : Int))) (eVec A b) (pPt A (((b + 1 : Nat) : Int)))) +
              polarVec (Real.pi / 3 - tau1 A (b + 1)) := by abel
          rw [h4, h2, sub_self, zero_add]
        have hsq : 1 < dist (toFrame (pPt A ((b : Int))) (eVec A b) (pPt A (((b + 1 : Nat) : Int))))
            (toFrame (pPt A ((b : Int))) (eVec A b) (tPt A b)) ^ 2 := by
          rw [dist_comm, plane_dist_sq]
          have hc0 := plane_eq_0 hdiff; have hc1 := plane_eq_1 hdiff
          simp only [PiLp.sub_apply, PiLp.add_apply] at hc0 hc1
          rw [hc0, hc1, polarVec_add_norm_sq]
          have hcos : -(1 / 2) < Real.cos (2 * Real.pi / 3 - (Real.pi / 3 - tau1 A (b + 1))) := by
            have hlt1 := tau1_lt A (by omega : 1 ≤ b + 1) (by omega : b + 1 ≤ 7)
            have hnn := tau1_nonneg A (b + 1)
            have h2 : Real.cos (2 * Real.pi / 3) < Real.cos (Real.pi / 3 + tau1 A (b + 1)) :=
              Real.strictAntiOn_cos
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                (by linarith)
            rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
                Real.cos_pi_div_three] at h2
            rw [show 2 * Real.pi / 3 - (Real.pi / 3 - tau1 A (b + 1)) = Real.pi / 3 + tau1 A (b + 1) by ring]
            linarith
          linarith
        nlinarith [dist_nonneg (x := toFrame (pPt A ((b : Int))) (eVec A b) (pPt A (((b + 1 : Nat) : Int))))
          (y := toFrame (pPt A ((b : Int))) (eVec A b) (tPt A b))]
      · by_cases hab2 : a = b + 2
        · -- `a = b + 2`: `p_{b+2} - t_b = polarVec (-π/3 + τ_{b+1}) + polarVec (-π/3)` in frame `e_{b+1}`!
          subst hab2
          rw [← toFrame_dist (o := pPt A (((b + 1 : Nat) : Int))) (e := eVec A (b + 1)) (eVec_unit A (by omega))]
          have hdiff : toFrame (pPt A (((b + 1 : Nat) : Int))) (eVec A (b + 1)) (pPt A (((b + 2 : Nat) : Int))) -
              toFrame (pPt A (((b + 1 : Nat) : Int))) (eVec A (b + 1)) (tPt A b) =
              polarVec (tau1 A (b + 1) - Real.pi / 3) + polarVec (-(Real.pi / 3)) := by
            have h1 := toFrame_pPt_succ_sub_qPt A (k := b + 1) (j := b + 1) (by omega) (by omega)
            have h2 := toFrame_qPt_succ_sub_tPt A (k := b + 1) (j := b) (by omega) hb
            have h3 : phiCum A (b + 1) - phiCum A b = tau1 A (b + 1) := by rw [phiCum_succ]; ring
            have h4 : toFrame (pPt A (((b + 1 : Nat) : Int))) (eVec A (b + 1)) (pPt A (((b + 2 : Nat) : Int))) -
                toFrame (pPt A (((b + 1 : Nat) : Int))) (eVec A (b + 1)) (tPt A b) =
                (toFrame (pPt A (((b + 1 : Nat) : Int))) (eVec A (b + 1)) (qPt A (b + 1)) -
                 toFrame (pPt A (((b + 1 : Nat) : Int))) (eVec A (b + 1)) (tPt A b)) +
                (toFrame (pPt A (((b + 1 : Nat) : Int))) (eVec A (b + 1)) (pPt A (((b + 2 : Nat) : Int))) -
                 toFrame (pPt A (((b + 1 : Nat) : Int))) (eVec A (b + 1)) (qPt A (b + 1))) := by abel
            rw [h4, h2, h1, h3, sub_self, zero_sub]
          have hsq : 1 < dist (toFrame (pPt A (((b + 1 : Nat) : Int))) (eVec A (b + 1)) (pPt A (((b + 2 : Nat) : Int))))
              (toFrame (pPt A (((b + 1 : Nat) : Int))) (eVec A (b + 1)) (tPt A b)) ^ 2 := by
            rw [plane_dist_sq]
            have hc0 := plane_eq_0 hdiff; have hc1 := plane_eq_1 hdiff
            simp only [PiLp.sub_apply, PiLp.add_apply] at hc0 hc1
            rw [hc0, hc1, polarVec_add_norm_sq]
            have hcos : 1 / 2 < Real.cos ((tau1 A (b + 1) - Real.pi / 3) - -(Real.pi / 3)) := by
              rw [show (tau1 A (b + 1) - Real.pi / 3) - -(Real.pi / 3) = tau1 A (b + 1) by ring]
              exact cos_gt_half_of_abs_lt_pi_div_three (by
                rw [abs_of_nonneg (tau1_nonneg A (b + 1))]
                exact tau1_lt A (by omega) (by omega))
            linarith
          nlinarith [dist_nonneg (x := toFrame (pPt A (((b + 1 : Nat) : Int))) (eVec A (b + 1)) (pPt A (((b + 2 : Nat) : Int))))
            (y := toFrame (pPt A (((b + 1 : Nat) : Int))) (eVec A (b + 1)) (tPt A b))]
        · -- `a ≥ b + 3`: in frame `(p_{b+1}, e_{b+1})`, `Re(p_a - t_b) > 1/2 + 1/2 + 1/2 = 3/2 > 1`!
          have ha3 : b + 3 ≤ a := by omega
          rw [← toFrame_dist (o := pPt A (((b + 1 : Nat) : Int))) (e := eVec A (b + 1)) (eVec_unit A (by omega))]
          apply plane_dist_gt_one_of_coord0_rev
          have h1 := plane_eq_0 (toFrame_qPt_succ_sub_tPt A (k := b + 1) (j := b) (by omega) hb)
          have h2 := plane_eq_0 (toFrame_pPt_succ_sub_qPt A (k := b + 1) (j := b + 1) (by omega) (by omega))
          have h3 := re_pPt_diff_strict_gt_half_mul A (k := b + 1) (a := b + 2) (b := a) (by omega) (by omega) ha
          simp only [PiLp.sub_apply, sub_self, zero_sub] at h1 h2
          have hc1 : 1 / 2 ≤ (polarVec (phiCum A (b + 1) - phiCum A b - Real.pi / 3)) 0 := by
            have hd : phiCum A (b + 1) - phiCum A b = tau1 A (b + 1) := by rw [phiCum_succ]; ring
            rw [hd]
            exact cos_ge_half_of_Icc (by linarith [tau1_nonneg A (b + 1)])
              (by linarith [tau1_lt A (by omega : 1 ≤ b + 1) (by omega : b + 1 ≤ 7), Real.pi_pos])
          have hc2 : (polarVec (-(Real.pi / 3))) 0 = 1 / 2 := by
            change Real.cos (-(Real.pi / 3)) = 1 / 2; rw [Real.cos_neg, Real.cos_pi_div_three]
          have hge : (1 : ℝ) ≤ ((a - (b + 2) : Nat) : ℝ) := by exact_mod_cast (show 1 ≤ a - (b + 2) by omega)
          linarith

/-- **Lemma A.7(5):** `dist q_a q_b > 1` for `0 ≤ a`, `a + 2 ≤ b ≤ 7`. -/
theorem sep_q_q {a b : Nat} (hab : a + 2 ≤ b) (hb : b ≤ 7) :
    1 < dist (qPt A a) (qPt A b) := by
  rw [← toFrame_dist (o := pPt A ((a : Int))) (e := eVec A a) (eVec_unit A (by omega))]
  apply plane_dist_gt_one_of_coord0
  have h1 := plane_eq_0 (toFrame_pPt_succ_sub_qPt A (k := a) (j := a) (by omega) (by omega))
  have h2 := re_pPt_diff_strict_gt_half_mul A (k := a) (a := a + 1) (b := b) (by omega) (by omega) (by omega)
  have h3 := plane_eq_0 (toFrame_qPt_eq A (k := a) (j := b) (by omega) hb)
  simp only [PiLp.sub_apply, PiLp.add_apply, sub_self, zero_sub] at h1 h3
  have hc1 : (polarVec (-(Real.pi / 3))) 0 = 1 / 2 := by
    change Real.cos (-(Real.pi / 3)) = 1 / 2; rw [Real.cos_neg, Real.cos_pi_div_three]
  have hc3 : 1 / 2 ≤ (polarVec (phiCum A a - phiCum A b + Real.pi / 3)) 0 :=
    cos_ge_half_of_Icc
      (by linarith [abs_lt.mp (phiCum_diff_lt A (by omega : a ≤ 7) hb)])
      (by linarith [phiCum_mono A (by omega : a ≤ b)])
  have hge : (1 : ℝ) ≤ ((b - (a + 1) : Nat) : ℝ) := by exact_mod_cast (show 1 ≤ b - (a + 1) by omega)
  linarith

/-- **Lemma A.7(6):** `dist q_a t_b > 1` for `0 ≤ a ≤ 7`, `0 ≤ b ≤ 6`, `a ≠ b ∧ a ≠ b + 1`. -/
theorem sep_q_t {a b : Nat} (ha : a ≤ 7) (hb : b ≤ 6) (hne1 : a ≠ b) (hne2 : a ≠ b + 1) :
    1 < dist (qPt A a) (tPt A b) := by
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · -- `a < b`: in frame `(p_a, e_a)`, `t_b - q_a = (p_{a+1} - q_a) + (p_b - p_{a+1}) + (q_b - p_b) + (t_b - q_b)`!
    rw [← toFrame_dist (o := pPt A ((a : Int))) (e := eVec A a) (eVec_unit A ha)]
    apply plane_dist_gt_one_of_coord0
    have h1 := plane_eq_0 (toFrame_pPt_succ_sub_qPt A (k := a) (j := a) ha ha)
    have h2 := re_pPt_diff_gt_half_mul A (k := a) (a := a + 1) (b := b) ha (by omega) (by omega)
    have h3 := plane_eq_0 (toFrame_qPt_eq A (k := a) (j := b) ha (by omega))
    have h4 := plane_eq_0 (toFrame_tPt_eq A (k := a) (j := b) ha hb)
    simp only [PiLp.sub_apply, PiLp.add_apply, sub_self, zero_sub] at h1 h3 h4
    have hc1 : (polarVec (-(Real.pi / 3))) 0 = 1 / 2 := by
      change Real.cos (-(Real.pi / 3)) = 1 / 2; rw [Real.cos_neg, Real.cos_pi_div_three]
    have hc3 : 1 / 2 ≤ (polarVec (phiCum A a - phiCum A b + Real.pi / 3)) 0 :=
      cos_ge_half_of_Icc
        (by linarith [abs_lt.mp (phiCum_diff_lt A ha (by omega : b ≤ 7))])
        (by linarith [phiCum_mono A (by omega : a ≤ b)])
    have hc4 : 1 / 2 ≤ (polarVec (phiCum A a - phiCum A (b + 1) + Real.pi / 3)) 0 :=
      cos_ge_half_of_Icc
        (by linarith [abs_lt.mp (phiCum_diff_lt A ha (by omega : b + 1 ≤ 7))])
        (by linarith [phiCum_mono A (by omega : a ≤ b + 1)])
    have hnn : (0 : ℝ) ≤ ((b - (a + 1) : Nat) : ℝ) / 2 := by positivity
    linarith
  · -- `a ≥ b + 2`: in frame `(p_{b+1}, e_{b+1})`, `q_a - t_b = (q_{b+1} - t_b) + (p_{b+2} - q_{b+1}) + (p_a - p_{b+2}) + (q_a - p_a)`!
    have ha2 : b + 2 ≤ a := by omega
    rw [← toFrame_dist (o := pPt A (((b + 1 : Nat) : Int))) (e := eVec A (b + 1)) (eVec_unit A (by omega))]
    apply plane_dist_gt_one_of_coord0_rev
    have h1 := plane_eq_0 (toFrame_qPt_succ_sub_tPt A (k := b + 1) (j := b) (by omega) hb)
    have h2 := plane_eq_0 (toFrame_pPt_succ_sub_qPt A (k := b + 1) (j := b + 1) (by omega) (by omega))
    have h3 := re_pPt_diff_gt_half_mul A (k := b + 1) (a := b + 2) (b := a) (by omega) ha2 (by omega)
    have h4 := plane_eq_0 (toFrame_qPt_eq A (k := b + 1) (j := a) (by omega) ha)
    simp only [PiLp.sub_apply, PiLp.add_apply, sub_self, zero_sub] at h1 h2 h4
    have hc1 : 1 / 2 ≤ (polarVec (phiCum A (b + 1) - phiCum A b - Real.pi / 3)) 0 := by
      have hd : phiCum A (b + 1) - phiCum A b = tau1 A (b + 1) := by rw [phiCum_succ]; ring
      rw [hd]
      exact cos_ge_half_of_Icc (by linarith [tau1_nonneg A (b + 1)])
        (by linarith [tau1_lt A (by omega : 1 ≤ b + 1) (by omega : b + 1 ≤ 7), Real.pi_pos])
    have hc2 : (polarVec (-(Real.pi / 3))) 0 = 1 / 2 := by
      change Real.cos (-(Real.pi / 3)) = 1 / 2; rw [Real.cos_neg, Real.cos_pi_div_three]
    have hc4 : 1 / 2 ≤ (polarVec (phiCum A (b + 1) - phiCum A a + Real.pi / 3)) 0 :=
      cos_ge_half_of_Icc
        (by linarith [abs_lt.mp (phiCum_diff_lt A (by omega : b + 1 ≤ 7) ha)])
        (by linarith [phiCum_mono A (by omega : b + 1 ≤ a)])
    have hnn : (0 : ℝ) ≤ ((a - (b + 2) : Nat) : ℝ) / 2 := by positivity
    linarith

/-- **Lemma A.7(7):** `dist t_a t_b > 1` for `0 ≤ a`, `a + 2 ≤ b ≤ 6`. -/
theorem sep_t_t {a b : Nat} (hab : a + 2 ≤ b) (hb : b ≤ 6) :
    1 < dist (tPt A a) (tPt A b) := by
  rw [← toFrame_dist (o := pPt A (((a + 1 : Nat) : Int))) (e := eVec A (a + 1)) (eVec_unit A (by omega))]
  apply plane_dist_gt_one_of_coord0
  have h1 := plane_eq_0 (toFrame_qPt_succ_sub_tPt A (k := a + 1) (j := a) (by omega) (by omega))
  have h2 := plane_eq_0 (toFrame_pPt_succ_sub_qPt A (k := a + 1) (j := a + 1) (by omega) (by omega))
  have h3 := re_pPt_diff_gt_half_mul A (k := a + 1) (a := a + 2) (b := b) (by omega) hab (by omega)
  have h4 := plane_eq_0 (toFrame_qPt_eq A (k := a + 1) (j := b) (by omega) (by omega))
  have h5 := plane_eq_0 (toFrame_tPt_eq A (k := a + 1) (j := b) (by omega) hb)
  simp only [PiLp.sub_apply, PiLp.add_apply, sub_self, zero_sub] at h1 h2 h4 h5
  have hc1 : 1 / 2 ≤ (polarVec (phiCum A (a + 1) - phiCum A a - Real.pi / 3)) 0 := by
    have hd : phiCum A (a + 1) - phiCum A a = tau1 A (a + 1) := by rw [phiCum_succ]; ring
    rw [hd]
    exact cos_ge_half_of_Icc (by linarith [tau1_nonneg A (a + 1)])
      (by linarith [tau1_lt A (by omega : 1 ≤ a + 1) (by omega : a + 1 ≤ 7), Real.pi_pos])
  have hc2 : (polarVec (-(Real.pi / 3))) 0 = 1 / 2 := by
    change Real.cos (-(Real.pi / 3)) = 1 / 2; rw [Real.cos_neg, Real.cos_pi_div_three]
  have hc4 : 1 / 2 ≤ (polarVec (phiCum A (a + 1) - phiCum A b + Real.pi / 3)) 0 :=
    cos_ge_half_of_Icc
      (by linarith [abs_lt.mp (phiCum_diff_lt A (by omega : a + 1 ≤ 7) (by omega : b ≤ 7))])
      (by linarith [phiCum_mono A (by omega : a + 1 ≤ b)])
  have hc5 : 1 / 2 ≤ (polarVec (phiCum A (a + 1) - phiCum A (b + 1) + Real.pi / 3)) 0 :=
    cos_ge_half_of_Icc
      (by linarith [abs_lt.mp (phiCum_diff_lt A (by omega : a + 1 ≤ 7) (by omega : b + 1 ≤ 7))])
      (by linarith [phiCum_mono A (by omega : a + 1 ≤ b + 1)])
  have hnn : (0 : ℝ) ≤ ((b - (a + 2) : Nat) : ℝ) / 2 := by positivity
  linarith

/-- **Lemma A.9(1):** Exact distance between consecutive `q_{i-1}, q_i` (`1 ≤ i ≤ 7`):
`dist q_{i-1} q_i ^ 2 = 2 - 2 * cos(π/3 + τ_i)`, so `dist q_{i-1} q_i = 1 ↔ τ_i = 0` and
`1 < dist q_{i-1} q_i ↔ 0 < τ_i`! -/
theorem dist_q_prev_sq {i : Nat} (hi1 : 1 ≤ i) (hi7 : i ≤ 7) :
    dist (qPt A (i - 1)) (qPt A i) ^ 2 = 2 - 2 * Real.cos (Real.pi / 3 + tau1 A i) := by
  rw [← toFrame_dist (o := pPt A ((i : Int))) (e := eVec A i) (eVec_unit A hi7)]
  have h0 : toFrame (pPt A ((i : Int))) (eVec A i) (pPt A ((i : Int))) = !₂[(0 : ℝ), 0] :=
    toFrame_self _ _
  have hq_i := toFrame_qPt_eq A (k := i) (j := i) hi7 hi7
  rw [h0, sub_self, zero_add] at hq_i
  have hq_prev := toFrame_qPt_sub_pPt_succ A (k := i) (j := i - 1) hi7 (by omega)
  rw [show i - 1 + 1 = i by omega, h0] at hq_prev
  have hd : phiCum A i - phiCum A (i - 1) = tau1 A i := by
    have := phiCum_succ A (i - 1); rw [show i - 1 + 1 = i by omega] at this; linarith
  rw [hd] at hq_prev
  have hqp_eq : toFrame (pPt A ((i : Int))) (eVec A i) (qPt A (i - 1)) =
      polarVec (tau1 A i + 2 * Real.pi / 3) := by
    ext c; fin_cases c
    · have h := plane_eq_0 hq_prev; simpa [PiLp.sub_apply] using h
    · have h := plane_eq_1 hq_prev; simpa [PiLp.sub_apply] using h
  have hqi_eq : toFrame (pPt A ((i : Int))) (eVec A i) (qPt A i) = polarVec (Real.pi / 3) := by
    rw [hq_i]; ext c; fin_cases c <;> simp
  rw [hqp_eq, hqi_eq, polarVec_sub_dist_sq]
  rw [show tau1 A i + 2 * Real.pi / 3 - Real.pi / 3 = Real.pi / 3 + tau1 A i by ring]

theorem dist_q_prev_eq_one_iff {i : Nat} (hi1 : 1 ≤ i) (hi7 : i ≤ 7) :
    dist (qPt A (i - 1)) (qPt A i) = 1 ↔ tau1 A i = 0 := by
  have hsq := dist_q_prev_sq A hi1 hi7
  have hnn := tau1_nonneg A i
  have hlt := tau1_lt A hi1 hi7
  constructor
  · intro hd
    rw [hd] at hsq
    have hcos : Real.cos (Real.pi / 3 + tau1 A i) = Real.cos (Real.pi / 3) := by
      rw [Real.cos_pi_div_three]; linarith
    have hinj := Real.strictAntiOn_cos.injOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos
    linarith
  · intro ht0
    rw [ht0, add_zero, Real.cos_pi_div_three] at hsq
    nlinarith [dist_nonneg (x := qPt A (i - 1)) (y := qPt A i)]

theorem dist_q_prev_gt_one_of_pos {i : Nat} (hi1 : 1 ≤ i) (hi7 : i ≤ 7) (hpos : 0 < tau1 A i) :
    1 < dist (qPt A (i - 1)) (qPt A i) := by
  have hsq := dist_q_prev_sq A hi1 hi7
  have hlt := tau1_lt A hi1 hi7
  have hcos : Real.cos (Real.pi / 3 + tau1 A i) < Real.cos (Real.pi / 3) :=
    Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
  rw [Real.cos_pi_div_three] at hcos
  nlinarith [dist_nonneg (x := qPt A (i - 1)) (y := qPt A i)]

/-- **Lemma A.9(2):** Exact distance between consecutive `t_i, t_{i+1}` (`0 ≤ i ≤ 5`):
`dist t_i t_{i+1} ^ 2 = 2 - 2 * cos(π/3 + τ_{i+1} + τ_{i+2})`, so
`dist t_i t_{i+1} = 1 ↔ τ_{i+1} = 0 ∧ τ_{i+2} = 0`! -/
theorem dist_t_succ_sq {i : Nat} (hi : i ≤ 5) :
    dist (tPt A i) (tPt A (i + 1)) ^ 2 =
      2 - 2 * Real.cos (Real.pi / 3 + tau1 A (i + 1) + tau1 A (i + 2)) := by
  rw [← toFrame_dist (o := pPt A (((i + 1 : Nat) : Int))) (e := eVec A (i + 1)) (eVec_unit A (by omega))]
  have hq := toFrame_qPt_succ_sub_tPt A (k := i + 1) (j := i) (by omega) (by omega)
  have ht := toFrame_tPt_eq A (k := i + 1) (j := i + 1) (by omega) (by omega)
  have hdiff : toFrame (pPt A (((i + 1 : Nat) : Int))) (eVec A (i + 1)) (tPt A (i + 1)) -
      toFrame (pPt A (((i + 1 : Nat) : Int))) (eVec A (i + 1)) (tPt A i) =
      polarVec (tau1 A (i + 1) - Real.pi / 3) + polarVec (Real.pi / 3 - tau1 A (i + 2)) := by
    have hd1 : phiCum A (i + 1) - phiCum A i = tau1 A (i + 1) := by rw [phiCum_succ A i]; ring
    have hd2 : phiCum A (i + 1) - phiCum A (i + 2) = -(tau1 A (i + 2)) := by
      rw [show i + 2 = (i + 1) + 1 by omega, phiCum_succ A (i + 1)]; ring
    rw [ht, hd2, show -(tau1 A (i + 2)) + Real.pi / 3 = Real.pi / 3 - tau1 A (i + 2) by ring]
    have h4 : toFrame (pPt A (((i + 1 : Nat) : Int))) (eVec A (i + 1)) (qPt A (i + 1)) +
        polarVec (Real.pi / 3 - tau1 A (i + 2)) -
        toFrame (pPt A (((i + 1 : Nat) : Int))) (eVec A (i + 1)) (tPt A i) =
        (toFrame (pPt A (((i + 1 : Nat) : Int))) (eVec A (i + 1)) (qPt A (i + 1)) -
         toFrame (pPt A (((i + 1 : Nat) : Int))) (eVec A (i + 1)) (tPt A i)) +
        polarVec (Real.pi / 3 - tau1 A (i + 2)) := by abel
    rw [h4, hq, hd1]
  rw [dist_comm, plane_dist_sq]
  have hc0 := plane_eq_0 hdiff; have hc1 := plane_eq_1 hdiff
  simp only [PiLp.sub_apply, PiLp.add_apply] at hc0 hc1
  rw [hc0, hc1, polarVec_add_norm_sq]
  have hcos_eq : Real.cos ((tau1 A (i + 1) - Real.pi / 3) - (Real.pi / 3 - tau1 A (i + 2))) =
      -(Real.cos (Real.pi / 3 + tau1 A (i + 1) + tau1 A (i + 2))) := by
    rw [show (tau1 A (i + 1) - Real.pi / 3) - (Real.pi / 3 - tau1 A (i + 2)) =
        (Real.pi / 3 + tau1 A (i + 1) + tau1 A (i + 2)) - Real.pi by ring,
        Real.cos_sub_pi]
  linarith

theorem dist_t_succ_eq_one_iff {i : Nat} (hi : i ≤ 5) :
    dist (tPt A i) (tPt A (i + 1)) = 1 ↔ tau1 A (i + 1) = 0 ∧ tau1 A (i + 2) = 0 := by
  have hsq := dist_t_succ_sq A hi
  have hnn1 := tau1_nonneg A (i + 1)
  have hnn2 := tau1_nonneg A (i + 2)
  have hsum_lt : tau1 A (i + 1) + tau1 A (i + 2) < Real.pi / 3 := by
    have h1 : phiCum A (i + 2) - phiCum A i = tau1 A (i + 1) + tau1 A (i + 2) := by
      rw [phiCum_succ, phiCum_succ]; ring
    linarith [phiCum_nonneg A i, phiCum_lt A (by omega : i + 2 ≤ 7)]
  constructor
  · intro hd
    rw [hd] at hsq
    have hcos : Real.cos (Real.pi / 3 + tau1 A (i + 1) + tau1 A (i + 2)) = Real.cos (Real.pi / 3) := by
      rw [Real.cos_pi_div_three]; linarith
    have hinj := Real.strictAntiOn_cos.injOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2, add_zero, add_zero, Real.cos_pi_div_three] at hsq
    nlinarith [dist_nonneg (x := tPt A i) (y := tPt A (i + 1))]

theorem dist_t_succ_gt_one_of_ne {i : Nat} (hi : i ≤ 5)
    (hne : ¬ (tau1 A (i + 1) = 0 ∧ tau1 A (i + 2) = 0)) :
    1 < dist (tPt A i) (tPt A (i + 1)) := by
  have hsq := dist_t_succ_sq A hi
  have hnn1 := tau1_nonneg A (i + 1)
  have hnn2 := tau1_nonneg A (i + 2)
  have hpos : 0 < tau1 A (i + 1) + tau1 A (i + 2) := by
    by_contra hle; push Not at hle; exact hne ⟨by linarith, by linarith⟩
  have hsum_lt : tau1 A (i + 1) + tau1 A (i + 2) < Real.pi / 3 := by
    have h1 : phiCum A (i + 2) - phiCum A i = tau1 A (i + 1) + tau1 A (i + 2) := by
      rw [phiCum_succ, phiCum_succ]; ring
    linarith [phiCum_nonneg A i, phiCum_lt A (by omega : i + 2 ≤ 7)]
  have hcos : Real.cos (Real.pi / 3 + tau1 A (i + 1) + tau1 A (i + 2)) < Real.cos (Real.pi / 3) :=
    Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
  rw [Real.cos_pi_div_three] at hcos
  nlinarith [dist_nonneg (x := tPt A i) (y := tPt A (i + 1))]

/-- Exact 3-neighbor decomposition of `p_0`: `unitNbs M.X p_0 = {p_{-1}, p_1, q_0}`! -/
theorem unitNbs_p0 :
    unitNbs M.X (pPt A 0) = {pPt A (-1), pPt A 1, qPt A 0} := by
  have hm1_nb : pPt A (-1) ∈ unitNbs M.X (pPt A 0) :=
    Finset.mem_filter.mpr ⟨pPt_mem A (by omega) (by omega), by rw [dist_comm]; exact pPt_neg1_p0_dist A⟩
  have hp1_nb : pPt A 1 ∈ unitNbs M.X (pPt A 0) :=
    Finset.mem_filter.mpr ⟨pPt_mem A (by omega) (by omega), pPt_edge_dist A (by omega : 0 ≤ 7)⟩
  have hq0_nb : qPt A 0 ∈ unitNbs M.X (pPt A 0) :=
    Finset.mem_filter.mpr ⟨qPt_mem A (by omega), (qPt_dists A (by omega : 0 ≤ 7)).1⟩
  have hsub : ({pPt A (-1), pPt A 1, qPt A 0} : Finset Plane) ⊆ unitNbs M.X (pPt A 0) := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hne1 : pPt A (-1) ≠ pPt A 1 :=
    dist_ne_zero.mp (by
      have h := sep_pm1_p A (j := 1) (by omega) (by omega)
      simp only [Nat.cast_one] at h; linarith)
  have hne2 : pPt A (-1) ≠ qPt A 0 := by
    intro heq
    have hre := re_pm1_lt_half A
    rw [heq] at hre
    have hq := plane_eq_0 (toFrame_qPt_eq A (k := 0) (j := 0) (by omega) (by omega))
    have h0 : (toFrame (pPt A 0) (eVec A 0) (pPt A 0)) 0 = 0 := by rw [toFrame_self]; rfl
    simp only [Nat.cast_zero, PiLp.add_apply, h0, zero_add, sub_self, polarVec,
      Real.cos_pi_div_three, Fin.isValue, Matrix.cons_val_zero] at hq
    linarith
  have hne3 : pPt A 1 ≠ qPt A 0 :=
    dist_ne_zero.mp (by
      have h := (qPt_dists A (j := 0) (by omega)).2
      simp only [zero_add, Nat.cast_one] at h; rw [h]; norm_num)
  have hcard : ({pPt A (-1), pPt A 1, qPt A 0} : Finset Plane).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne3]
    · simp [hne1, hne2]
  have hdeg : (unitNbs M.X (pPt A 0)).card = 3 := by
    rw [pPt_0]; exact A.deg_p0
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Exact 4-neighbor decomposition of `p_i` (`1 ≤ i ≤ 7`):
`unitNbs M.X p_i = {p_{i-1}, p_{i+1}, q_{i-1}, q_i}`! -/
theorem unitNbs_pi {i : Nat} (hi1 : 1 ≤ i) (hi7 : i ≤ 7) :
    unitNbs M.X (pPt A ((i : Int))) =
      {pPt A (((i - 1 : Nat) : Int)), pPt A (((i + 1 : Nat) : Int)), qPt A (i - 1), qPt A i} := by
  have hm_nb : pPt A (((i - 1 : Nat) : Int)) ∈ unitNbs M.X (pPt A ((i : Int))) :=
    Finset.mem_filter.mpr ⟨pPt_mem A (by omega) (by omega), by
      rw [dist_comm]; have := pPt_edge_dist A (by omega : i - 1 ≤ 7)
      rwa [show i - 1 + 1 = i by omega] at this⟩
  have hp_nb : pPt A (((i + 1 : Nat) : Int)) ∈ unitNbs M.X (pPt A ((i : Int))) :=
    Finset.mem_filter.mpr ⟨pPt_mem A (by omega) (by omega), pPt_edge_dist A hi7⟩
  have hqm_nb : qPt A (i - 1) ∈ unitNbs M.X (pPt A ((i : Int))) :=
    Finset.mem_filter.mpr ⟨qPt_mem A (by omega), by
      have := (qPt_dists A (by omega : i - 1 ≤ 7)).2
      rwa [show i - 1 + 1 = i by omega] at this⟩
  have hqi_nb : qPt A i ∈ unitNbs M.X (pPt A ((i : Int))) :=
    Finset.mem_filter.mpr ⟨qPt_mem A hi7, (qPt_dists A hi7).1⟩
  have hsub : ({pPt A (((i - 1 : Nat) : Int)), pPt A (((i + 1 : Nat) : Int)), qPt A (i - 1), qPt A i} : Finset Plane) ⊆
      unitNbs M.X (pPt A ((i : Int))) := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hne_mp : pPt A (((i - 1 : Nat) : Int)) ≠ pPt A (((i + 1 : Nat) : Int)) :=
    dist_ne_zero.mp (by linarith [sep_p_p A (a := i - 1) (b := i + 1) (by omega) (by omega)])
  have hne_mqm : pPt A (((i - 1 : Nat) : Int)) ≠ qPt A (i - 1) :=
    dist_ne_zero.mp (by rw [(qPt_dists A (by omega : i - 1 ≤ 7)).1]; norm_num)
  have hne_mqi : pPt A (((i - 1 : Nat) : Int)) ≠ qPt A i :=
    dist_ne_zero.mp (by linarith [sep_p_q A (a := i - 1) (b := i) (by omega) hi7 (by omega) (by omega)])
  have hne_pqm : pPt A (((i + 1 : Nat) : Int)) ≠ qPt A (i - 1) :=
    dist_ne_zero.mp (by linarith [sep_p_q A (a := i + 1) (b := i - 1) (by omega) (by omega) (by omega) (by omega)])
  have hne_pqi : pPt A (((i + 1 : Nat) : Int)) ≠ qPt A i :=
    dist_ne_zero.mp (by rw [(qPt_dists A hi7).2]; norm_num)
  have hne_qq : qPt A (i - 1) ≠ qPt A i := by
    intro heq
    have hsq := dist_q_prev_sq A hi1 hi7
    rw [heq, dist_self] at hsq
    have hcos : Real.cos (Real.pi / 3 + tau1 A i) ≤ 1 / 2 := by
      have h1 : Real.cos (Real.pi / 3 + tau1 A i) ≤ Real.cos (Real.pi / 3) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos, tau1_nonneg A i], by linarith [tau1_lt A hi1 hi7, Real.pi_pos]⟩
          (by linarith [tau1_nonneg A i])
      rwa [Real.cos_pi_div_three] at h1
    linarith
  have hcard : ({pPt A (((i - 1 : Nat) : Int)), pPt A (((i + 1 : Nat) : Int)), qPt A (i - 1), qPt A i} : Finset Plane).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact hne_qq
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_pqm, hne_pqi⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_mp, hne_mqm, hne_mqi⟩
  have hdeg : (unitNbs M.X (pPt A ((i : Int)))).card = 4 := by
    rw [pPt_nat A (by omega)]
    have h := A.deg_mid ⟨i - 1, by omega⟩
    have hidx : (⟨i + 1, by have := A.hlen; omega⟩ : Fin A.C.poly.verts.length) =
        ⟨(i - 1) + 2, by have := A.hlen; omega⟩ := by ext; dsimp only; omega
    change (unitNbs M.X (A.C.poly.v ⟨i + 1, _⟩)).card = 4
    rw [hidx]; exact h
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-! ## Section 4: Lemma A.8 (Second-Layer Outward Neighbors `r_i, s_i` at `k = 5`) -/

/-- Outward neighbors of `q_i` (`1 ≤ i ≤ 6`), outside the local strip set `{p_i, p_{i+1}, q_{i-1}, q_{i+1}}`. -/
noncomputable def outNbs (i : Nat) : Finset Plane :=
  (unitNbs M.X (qPt A i)).filter (fun w =>
    w ≠ pPt A ((i : Int)) ∧ w ≠ pPt A (((i + 1 : Nat) : Int)) ∧
    w ≠ qPt A (i - 1) ∧ w ≠ qPt A (i + 1))

/-- Canonical CCW outward angle around `q_i` measured from `q_i → p_{i+1}` (`0` at `p_{i+1}`, `5π/3` at `p_i`). -/
noncomputable def qOutAngle (i : Nat) (w : Plane) : ℝ :=
  ccwAngle (dirVec (qPt A i) (pPt A (((i + 1 : Nat) : Int)))) (dirVec (qPt A i) w)

lemma ccwAngle_p_q_qprev {i : Nat} (hi1 : 1 ≤ i) (hi7 : i ≤ 7) :
    ccwAngle (dirVec (pPt A ((i : Int))) (qPt A i))
      (dirVec (pPt A ((i : Int))) (qPt A (i - 1))) = Real.pi / 3 + tau1 A i := by
  have he := eVec_unit A hi7
  have h1 : dirVec (pPt A ((i : Int))) (qPt A i) = qPt A i - pPt A ((i : Int)) :=
    dirVec_of_dist_one (qPt_dists A hi7).1
  have h2 : dirVec (pPt A ((i : Int))) (qPt A (i - 1)) = qPt A (i - 1) - pPt A ((i : Int)) := by
    have hd := (qPt_dists A (by omega : i - 1 ≤ 7)).2
    rw [show i - 1 + 1 = i by omega] at hd
    exact dirVec_of_dist_one hd
  have hu1 : (dirVec (pPt A ((i : Int))) (qPt A i)) 0 ^ 2 +
      (dirVec (pPt A ((i : Int))) (qPt A i)) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by rw [(qPt_dists A hi7).1]; norm_num))
  have hu2 : (dirVec (pPt A ((i : Int))) (qPt A (i - 1))) 0 ^ 2 +
      (dirVec (pPt A ((i : Int))) (qPt A (i - 1))) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by
      have hd := (qPt_dists A (by omega : i - 1 ≤ 7)).2
      rw [show i - 1 + 1 = i by omega] at hd; rw [hd]; norm_num))
  rw [← ccwAngle_rotBack he hu1 hu2, h1, h2]
  have hr1 : rotBack (eVec A i) (qPt A i - pPt A ((i : Int))) = polarVec (Real.pi / 3) := by
    have h := toFrame_qPt_eq A (k := i) (j := i) hi7 hi7
    rw [toFrame_self, sub_self, zero_add] at h
    change toFrame (pPt A ((i : Int))) (eVec A i) (qPt A i) = _
    rw [h]; ext c; fin_cases c <;> simp
  have hr2 : rotBack (eVec A i) (qPt A (i - 1) - pPt A ((i : Int))) =
      polarVec (tau1 A i + 2 * Real.pi / 3) := by
    have h := toFrame_qPt_sub_pPt_succ A (k := i) (j := i - 1) hi7 (by omega)
    rw [show i - 1 + 1 = i by omega, toFrame_sub] at h
    have hd : phiCum A i - phiCum A (i - 1) = tau1 A i := by
      have := phiCum_succ A (i - 1); rw [show i - 1 + 1 = i by omega] at this; linarith
    rw [hd] at h; exact h
  rw [hr1, hr2, ccwAngle_polarVec_eq]
  · ring
  · linarith [tau1_nonneg A i, Real.pi_pos]
  · linarith [tau1_lt A hi1 hi7, Real.pi_pos]

lemma ccwAngle_q_pnext_p {j : Nat} (hj : j ≤ 7) :
    ccwAngle (dirVec (qPt A j) (pPt A (((j + 1 : Nat) : Int))))
      (dirVec (qPt A j) (pPt A ((j : Int)))) = 5 * Real.pi / 3 := by
  have he := eVec_unit A hj
  have h1 : dirVec (qPt A j) (pPt A (((j + 1 : Nat) : Int))) =
      pPt A (((j + 1 : Nat) : Int)) - qPt A j :=
    dirVec_of_dist_one (by rw [dist_comm]; exact (qPt_dists A hj).2)
  have h2 : dirVec (qPt A j) (pPt A ((j : Int))) = pPt A ((j : Int)) - qPt A j :=
    dirVec_of_dist_one (by rw [dist_comm]; exact (qPt_dists A hj).1)
  have hu1 : (dirVec (qPt A j) (pPt A (((j + 1 : Nat) : Int)))) 0 ^ 2 +
      (dirVec (qPt A j) (pPt A (((j + 1 : Nat) : Int)))) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by rw [dist_comm, (qPt_dists A hj).2]; norm_num))
  have hu2 : (dirVec (qPt A j) (pPt A ((j : Int)))) 0 ^ 2 +
      (dirVec (qPt A j) (pPt A ((j : Int)))) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by rw [dist_comm, (qPt_dists A hj).1]; norm_num))
  rw [← ccwAngle_rotBack he hu1 hu2, h1, h2]
  have hr1 : rotBack (eVec A j) (pPt A (((j + 1 : Nat) : Int)) - qPt A j) =
      polarVec (-(Real.pi / 3)) := by
    have h := toFrame_pPt_succ_sub_qPt A (k := j) (j := j) hj hj
    rw [toFrame_sub, sub_self, zero_sub] at h; exact h
  have hr2 : rotBack (eVec A j) (pPt A ((j : Int)) - qPt A j) =
      polarVec (4 * Real.pi / 3) := by
    have h := toFrame_qPt_eq A (k := j) (j := j) hj hj
    rw [toFrame_self, sub_self, zero_add] at h
    have hsub : rotBack (eVec A j) (pPt A ((j : Int)) - qPt A j) =
        -(toFrame (pPt A ((j : Int))) (eVec A j) (qPt A j)) := by
      rw [← toFrame_sub, toFrame_self]; ext c; fin_cases c <;> simp
    rw [hsub, h, show !₂[(0 : ℝ), 0] + polarVec (Real.pi / 3) = polarVec (Real.pi / 3) by
      ext c; fin_cases c <;> simp, polarVec_neg]
    congr 1; ring
  rw [hr1, hr2, ccwAngle_polarVec_eq]
  · ring
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

lemma dist_q_prev_ge_one {i : Nat} (hi1 : 1 ≤ i) (hi7 : i ≤ 7) :
    1 ≤ dist (qPt A (i - 1)) (qPt A i) := by
  have hsq := dist_q_prev_sq A hi1 hi7
  have hcos : Real.cos (Real.pi / 3 + tau1 A i) ≤ 1 / 2 := by
    have h1 := Real.strictAntiOn_cos.antitoneOn
      (a := Real.pi / 3) (b := Real.pi / 3 + tau1 A i)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos, tau1_nonneg A i], by linarith [tau1_lt A hi1 hi7, Real.pi_pos]⟩
      (by linarith [tau1_nonneg A i])
    rwa [Real.cos_pi_div_three] at h1
  nlinarith [dist_nonneg (x := qPt A (i - 1)) (y := qPt A i)]

/-- Exact angle sector `[2π/3 - τ_{i+1}, π + τ_i]` for every outward neighbor of `q_i` (`1 ≤ i ≤ 6`). -/
lemma qOutAngle_bounds {i : Nat} (hi1 : 1 ≤ i) (hi6 : i ≤ 6) {w : Plane} (hw : w ∈ outNbs A i) :
    2 * Real.pi / 3 - tau1 A (i + 1) ≤ qOutAngle A i w ∧
    qOutAngle A i w ≤ Real.pi + tau1 A i := by
  have hwf := Finset.mem_filter.mp hw
  have hw_nb := Finset.mem_filter.mp hwf.1
  have hwX : w ∈ M.X := hw_nb.1
  have hqw : dist (qPt A i) w = 1 := hw_nb.2
  rcases hwf.2 with ⟨hne_pi, hne_pip1, hne_qm, hne_qp⟩
  have hq_pi : dist (qPt A i) (pPt A ((i : Int))) = 1 := by rw [dist_comm]; exact (qPt_dists A (by omega)).1
  have hq_pip1 : dist (qPt A i) (pPt A (((i + 1 : Nat) : Int))) = 1 := by rw [dist_comm]; exact (qPt_dists A (by omega)).2
  have hw_pi : 1 ≤ dist w (pPt A ((i : Int))) := M.hX hwX (pPt_mem A (by omega) (by omega)) hne_pi
  have hw_pip1 : 1 ≤ dist w (pPt A (((i + 1 : Nat) : Int))) := M.hX hwX (pPt_mem A (by omega) (by omega)) hne_pip1
  have hw_qm : 1 ≤ dist w (qPt A (i - 1)) := M.hX hwX (qPt_mem A (by omega)) hne_qm
  have hw_qp : 1 ≤ dist w (qPt A (i + 1)) := M.hX hwX (qPt_mem A (by omega)) hne_qp
  -- Angle additivity around `q_i`: `qOutAngle w + ccwAngle (q_i → w) (q_i → p_i) = 5π/3`!
  have hbd_p1 := ccwAngle_unit_nb_bounds hq_pip1 hqw (by rwa [dist_comm])
  have hu_p1 : (dirVec (qPt A i) (pPt A (((i + 1 : Nat) : Int)))) 0 ^ 2 +
      (dirVec (qPt A i) (pPt A (((i + 1 : Nat) : Int)))) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by rw [hq_pip1]; norm_num))
  have hu_w : (dirVec (qPt A i) w) 0 ^ 2 + (dirVec (qPt A i) w) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by rw [hqw]; norm_num))
  have hu_p0 : (dirVec (qPt A i) (pPt A ((i : Int)))) 0 ^ 2 +
      (dirVec (qPt A i) (pPt A ((i : Int)))) 1 ^ 2 = 1 :=
    dirVec_unit (dist_ne_zero.mp (by rw [hq_pi]; norm_num))
  have hsum_q : qOutAngle A i w + ccwAngle (dirVec (qPt A i) w) (dirVec (qPt A i) (pPt A ((i : Int)))) =
      5 * Real.pi / 3 := by
    have hle : ccwAngle (dirVec (qPt A i) (pPt A (((i + 1 : Nat) : Int)))) (dirVec (qPt A i) w) ≤
        ccwAngle (dirVec (qPt A i) (pPt A (((i + 1 : Nat) : Int)))) (dirVec (qPt A i) (pPt A ((i : Int)))) := by
      rw [ccwAngle_q_pnext_p A (by omega)]; exact hbd_p1.2
    have hadd := ccwAngle_add hu_p1 hu_w hu_p0 hle
    rw [ccwAngle_q_pnext_p A (by omega)] at hadd
    exact hadd
  -- Lower bound via Directed Lemma A.2 on `(q_i, p_{i+1})` with `(w, q_{i+1})`:
  have hlo : 2 * Real.pi / 3 - tau1 A (i + 1) ≤ qOutAngle A i w := by
    have hqq : 1 ≤ dist (qPt A (i + 1)) (qPt A i) := by
      have h := dist_q_prev_ge_one A (i := i + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h; rwa [dist_comm]
    have hA2 := directed_lemma_A_2_plane hq_pip1 hqw (qPt_dists A (by omega : i + 1 ≤ 7)).1
      hw_pip1 hqq hw_qp
    have hang := ccwAngle_p_q_qprev A (i := i + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hang
    rw [hang] at hA2
    change Real.pi ≤ qOutAngle A i w + (Real.pi / 3 + tau1 A (i + 1)) at hA2
    linarith
  -- Upper bound via Directed Lemma A.2 on `(p_i, q_i)` with `(q_{i-1}, w)`:
  have hhi : qOutAngle A i w ≤ Real.pi + tau1 A i := by
    have hA2 := directed_lemma_A_2_plane (qPt_dists A (by omega : i ≤ 7)).1
      (by have := (qPt_dists A (by omega : i - 1 ≤ 7)).2; rwa [show i - 1 + 1 = i by omega] at this)
      hqw (dist_q_prev_ge_one A hi1 (by omega))
      hw_pi (by rwa [dist_comm])
    rw [ccwAngle_p_q_qprev A hi1 (by omega)] at hA2
    linarith
  exact ⟨hlo, hhi⟩

/-- **Lemma A.8 (Upper Bound):** Every `q_i` (`1 ≤ i ≤ 6`) has at most `2` outward neighbors! -/
theorem outNbs_card_le_two {i : Nat} (hi1 : 1 ≤ i) (hi6 : i ≤ 6) :
    (outNbs A i).card ≤ 2 := by
  classical
  by_cases hemp : (outNbs A i).Nonempty
  · set e0 := dirVec (qPt A i) (pPt A (((i + 1 : Nat) : Int)))
    have hq_pip1 : dist (qPt A i) (pPt A (((i + 1 : Nat) : Int))) = 1 := by
      rw [dist_comm]; exact (qPt_dists A (by omega)).2
    have he0 : e0 0 ^ 2 + e0 1 ^ 2 = 1 := dirVec_unit (dist_ne_zero.mp (by rw [hq_pip1]; norm_num))
    let f : Plane → Plane := fun w => rotBack e0 (w - qPt A i)
    let S : Finset Plane := (outNbs A i).image f
    have hinj : Set.InjOn f (outNbs A i : Set Plane) := by
      intro x _ y _ hxy
      have h1 := congrArg (rotFromX e0) hxy
      dsimp only [f] at h1
      rw [rotFromX_rotBack he0, rotFromX_rotBack he0] at h1
      exact sub_left_inj.mp h1
    have hScard : S.card = (outNbs A i).card := Finset.card_image_of_injOn hinj
    have hpack := unit_circle_arc_packing S (hemp.image f)
      (by
        intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
        have hqw : dist (qPt A i) w = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
        have hwu : (w - qPt A i) 0 ^ 2 + (w - qPt A i) 1 ^ 2 = 1 := by
          have := plane_dist_sq w (qPt A i); rw [dist_comm, hqw] at this
          simpa [PiLp.sub_apply] using this.symm
        exact rotBack_unit he0 hwu)
      (by
        intro u hu v hv huv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
        have hxy : x ≠ y := fun h => huv (by rw [h])
        change 1 ≤ dist (rotBack e0 (x - qPt A i)) (rotBack e0 (y - qPt A i))
        rw [rotBack_dist he0, dist_sub_right]
        exact M.hX (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1 hxy)
      (a := 2 * Real.pi / 3 - tau1 A (i + 1)) (b := Real.pi + tau1 A i)
      (by
        intro u hu; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
        have hqw : dist (qPt A i) w = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
        have hwu : (w - qPt A i) 0 ^ 2 + (w - qPt A i) 1 ^ 2 = 1 := by
          have := plane_dist_sq w (qPt A i); rw [dist_comm, hqw] at this
          simpa [PiLp.sub_apply] using this.symm
        have hang : unitAngle (f w) = qOutAngle A i w := by
          dsimp only [f]; rw [unitAngle_rotBack he0 hwu, ← dirVec_of_dist_one hqw]; rfl
        rw [hang]; exact qOutAngle_bounds A hi1 hi6 hw)
    have hsum_lt : tau1 A i + tau1 A (i + 1) < Real.pi / 3 := by
      have hi_eq : (i - 1) + 1 = i := by omega
      have h1 := phiCum_succ A (i - 1)
      rw [hi_eq] at h1
      have h2 := phiCum_succ A i
      linarith [phiCum_nonneg A (i - 1), phiCum_lt A (by omega : i + 1 ≤ 7)]
    rw [hScard] at hpack
    by_contra hgt; push Not at hgt
    have hge2 : (2 : ℝ) ≤ ((outNbs A i).card - 1 : Nat) := by exact_mod_cast (show 2 ≤ (outNbs A i).card - 1 by omega)
    nlinarith [Real.pi_pos]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp

/-- Helper: `unitNbs M.X (q_i)` is covered by `{p_i, p_{i+1}, q_{i-1}, q_{i+1}} ∪ outNbs A i`. -/
lemma unitNbs_q_subset {i : Nat} :
    unitNbs M.X (qPt A i) ⊆
      {pPt A ((i : Int)), pPt A (((i + 1 : Nat) : Int)), qPt A (i - 1), qPt A (i + 1)} ∪ outNbs A i := by
  intro w hw
  by_cases h1 : w = pPt A ((i : Int)) ∨ w = pPt A (((i + 1 : Nat) : Int)) ∨
      w = qPt A (i - 1) ∨ w = qPt A (i + 1)
  · rcases h1 with rfl | rfl | rfl | rfl <;> simp
  · push Not at h1
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h1⟩)

lemma openNb_mem_unitNbs {S : Finset Plane} {y : Plane} (hy : y ∈ openNbPlane M.X S) :
    ∃ x ∈ S, y ∈ unitNbs M.X x := by
  obtain ⟨hyX, _, x, hxS, hxy⟩ := Finset.mem_filter.mp hy
  exact ⟨x, hxS, Finset.mem_filter.mpr ⟨hyX, hxy⟩⟩

lemma ne_of_dist_gt_one {x y : Plane} (h : 1 < dist x y) : x ≠ y :=
  dist_ne_zero.mp (by linarith)

lemma card_insert_le_succ {α : Type*} [DecidableEq α] {a : α} {s : Finset α} {n : Nat}
    (h : s.card ≤ n) : (insert a s).card ≤ n + 1 :=
  le_trans (Finset.card_insert_le a s) (Nat.add_le_add_right h 1)

lemma unitNbs_pi_int {k : Nat} (h1 : 1 ≤ k) (h7 : k ≤ 7) :
    unitNbs M.X (pPt A (k : Int)) =
      {pPt A ((k : Int) - 1), pPt A ((k : Int) + 1), qPt A (k - 1), qPt A k} := by
  have h := unitNbs_pi A h1 h7
  rwa [show (((k - 1 : Nat) : Int)) = (k : Int) - 1 by omega,
       show (((k + 1 : Nat) : Int)) = (k : Int) + 1 by omega] at h

lemma outNbs_card_ge_two_i1 : 2 ≤ (outNbs A 1).card := by
  classical
  by_contra hlt; have hle1 : (outNbs A 1).card ≤ 1 := by omega
  set S : Finset Plane := {pPt A 3, pPt A 0, qPt A 1}
  have h1 : pPt A 3 ≠ pPt A 0 := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_p_p A (a := 0) (b := 3) (by omega) (by omega))
  have h2 : pPt A 3 ≠ qPt A 1 := ne_of_dist_gt_one (by simpa using sep_p_q A (a := 3) (b := 1) (by omega) (by omega) (by omega) (by omega))
  have h3 : pPt A 0 ≠ qPt A 1 := ne_of_dist_gt_one (by simpa using sep_p_q A (a := 0) (b := 1) (by omega) (by omega) (by omega) (by omega))
  have hcardS : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h3]
    · simp [h1, h2]
  have hsubX : S ⊆ M.X := by
    intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact pPt_mem A (by omega) (by omega)
    · exact pPt_mem A (by omega) (by omega)
    · exact qPt_mem A (by omega)
  have hind : IsIndepPlane S := by
    intro x hx y hy hne; simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals try exact (hne rfl).elim
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_p A (a := 0) (b := 3) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_q A (a := 3) (b := 1) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_p A (a := 0) (b := 3) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_q A (a := 0) (b := 1) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_q A (a := 3) (b := 1) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_q A (a := 0) (b := 1) (by omega) (by omega) (by omega) (by omega))
  have hcov : openNbPlane M.X S ⊆
      ({pPt A (-1), pPt A 1, pPt A 2, pPt A 4, qPt A 0, qPt A 2, qPt A 3} : Finset Plane) ∪ outNbs A 1 := by
    intro y hy; obtain ⟨x, hxS, hxy⟩ := openNb_mem_unitNbs hy
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl
    · have hnb : unitNbs M.X (pPt A 3) = {pPt A 2, pPt A 4, qPt A 2, qPt A 3} := unitNbs_pi_int A (k := 3) (by omega) (by omega)
      rw [hnb] at hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl | rfl <;> simp
    · rw [unitNbs_p0 A] at hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl <;> simp
    · rcases Finset.mem_union.mp (unitNbs_q_subset A (i := 1) hxy) with hl | hr
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> simp
      · exact Finset.mem_union_right _ hr
  have hcor := M.cor_2_2 hsubX (by omega) (by omega) hind
  have hbase : ({pPt A (-1), pPt A 1, pPt A 2, pPt A 4, qPt A 0, qPt A 2, qPt A 3} : Finset Plane).card ≤ 7 := by
    repeat apply card_insert_le_succ
    simp
  have hle_open := le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  omega

lemma outNbs_card_ge_two_i2 : 2 ≤ (outNbs A 2).card := by
  classical
  by_contra hlt; have hle1 : (outNbs A 2).card ≤ 1 := by omega
  obtain ⟨Upm, hUpm_card, hUpm_sub⟩ := A.pm1_nb_decomp
  have hpm_sub : unitNbs M.X (pPt A (-1)) ⊆ {pPt A 0, qPt A 0} ∪ Upm := by
    rw [pPt_neg1, pPt_0, qPt_eq A (by omega)]; exact hUpm_sub
  set S : Finset Plane := {pPt A 4, pPt A 1, pPt A (-1), qPt A 2}
  have hcardS : S.card = 4 := by
    have h41 : pPt A 4 ≠ pPt A 1 := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_p_p A (a := 1) (b := 4) (by omega) (by omega))
    have h4m : pPt A 4 ≠ pPt A (-1) := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_pm1_p A (j := 4) (by omega) (by omega))
    have h4q : pPt A 4 ≠ qPt A 2 := ne_of_dist_gt_one (by simpa using sep_p_q A (a := 4) (b := 2) (by omega) (by omega) (by omega) (by omega))
    have h1m : pPt A 1 ≠ pPt A (-1) := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_pm1_p A (j := 1) (by omega) (by omega))
    have h1q : pPt A 1 ≠ qPt A 2 := ne_of_dist_gt_one (by simpa using sep_p_q A (a := 1) (b := 2) (by omega) (by omega) (by omega) (by omega))
    have hmq : pPt A (-1) ≠ qPt A 2 := ne_of_dist_gt_one (sep_pm1_q A (j := 2) (by omega) (by omega))
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hmq]
    · simp [h1m, h1q]
    · simp [h41, h4m, h4q]
  have hsubX : S ⊆ M.X := by
    intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact pPt_mem A (by omega) (by omega)
    · exact pPt_mem A (by omega) (by omega)
    · exact pPt_mem A (by omega) (by omega)
    · exact qPt_mem A (by omega)
  have hind : IsIndepPlane S := by
    intro x hx y hy hne; simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals try exact (hne rfl).elim
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_p A (a := 1) (b := 4) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_pm1_p A (j := 4) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_q A (a := 4) (b := 2) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_p A (a := 1) (b := 4) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_pm1_p A (j := 1) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_q A (a := 1) (b := 2) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_pm1_p A (j := 4) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_pm1_p A (j := 1) (by omega) (by omega))
    · exact ne_of_gt (sep_pm1_q A (j := 2) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_q A (a := 4) (b := 2) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_q A (a := 1) (b := 2) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; exact sep_pm1_q A (j := 2) (by omega) (by omega))
  have hcov : openNbPlane M.X S ⊆
      ({pPt A 0, pPt A 2, pPt A 3, pPt A 5, qPt A 0, qPt A 1, qPt A 3, qPt A 4} : Finset Plane) ∪ Upm ∪ outNbs A 2 := by
    intro y hy; obtain ⟨x, hxS, hxy⟩ := openNb_mem_unitNbs hy
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl | rfl
    · have hnb : unitNbs M.X (pPt A 4) = {pPt A 3, pPt A 5, qPt A 3, qPt A 4} := unitNbs_pi_int A (k := 4) (by omega) (by omega)
      rw [hnb] at hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl | rfl <;> simp
    · have hnb : unitNbs M.X (pPt A 1) = {pPt A 0, pPt A 2, qPt A 0, qPt A 1} := unitNbs_pi_int A (k := 1) (by omega) (by omega)
      rw [hnb] at hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl | rfl <;> simp
    · rcases Finset.mem_union.mp (hpm_sub hxy) with hl | hr
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> simp
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)
    · rcases Finset.mem_union.mp (unitNbs_q_subset A (i := 2) hxy) with hl | hr
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> simp
      · exact Finset.mem_union_right _ hr
  have hcor := M.cor_2_2 hsubX (by omega) (by omega) hind
  have hbase : ({pPt A 0, pPt A 2, pPt A 3, pPt A 5, qPt A 0, qPt A 1, qPt A 3, qPt A 4} : Finset Plane).card ≤ 8 := by
    repeat apply card_insert_le_succ
    simp
  have hle_open := le_trans (Finset.card_le_card hcov)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

lemma outNbs_card_ge_two_i3 : 2 ≤ (outNbs A 3).card := by
  classical
  by_contra hlt; have hle1 : (outNbs A 3).card ≤ 1 := by omega
  set S : Finset Plane := {pPt A 5, pPt A 2, pPt A 0, qPt A 3}
  have hcardS : S.card = 4 := by
    have h52 : pPt A 5 ≠ pPt A 2 := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_p_p A (a := 2) (b := 5) (by omega) (by omega))
    have h50 : pPt A 5 ≠ pPt A 0 := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_p_p A (a := 0) (b := 5) (by omega) (by omega))
    have h5q : pPt A 5 ≠ qPt A 3 := ne_of_dist_gt_one (by simpa using sep_p_q A (a := 5) (b := 3) (by omega) (by omega) (by omega) (by omega))
    have h20 : pPt A 2 ≠ pPt A 0 := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_p_p A (a := 0) (b := 2) (by omega) (by omega))
    have h2q : pPt A 2 ≠ qPt A 3 := ne_of_dist_gt_one (by simpa using sep_p_q A (a := 2) (b := 3) (by omega) (by omega) (by omega) (by omega))
    have h0q : pPt A 0 ≠ qPt A 3 := ne_of_dist_gt_one (by simpa using sep_p_q A (a := 0) (b := 3) (by omega) (by omega) (by omega) (by omega))
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h0q]
    · simp [h20, h2q]
    · simp [h52, h50, h5q]
  have hsubX : S ⊆ M.X := by
    intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact pPt_mem A (by omega) (by omega)
    · exact pPt_mem A (by omega) (by omega)
    · exact pPt_mem A (by omega) (by omega)
    · exact qPt_mem A (by omega)
  have hind : IsIndepPlane S := by
    intro x hx y hy hne; simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals try exact (hne rfl).elim
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_p A (a := 2) (b := 5) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_p A (a := 0) (b := 5) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_q A (a := 5) (b := 3) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_p A (a := 2) (b := 5) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_p A (a := 0) (b := 2) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_q A (a := 2) (b := 3) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_p A (a := 0) (b := 5) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_p A (a := 0) (b := 2) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_q A (a := 0) (b := 3) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_q A (a := 5) (b := 3) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_q A (a := 2) (b := 3) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_q A (a := 0) (b := 3) (by omega) (by omega) (by omega) (by omega))
  have hcov : openNbPlane M.X S ⊆
      ({pPt A (-1), pPt A 1, pPt A 3, pPt A 4, pPt A 6, qPt A 0, qPt A 1, qPt A 2, qPt A 4, qPt A 5} : Finset Plane) ∪ outNbs A 3 := by
    intro y hy; obtain ⟨x, hxS, hxy⟩ := openNb_mem_unitNbs hy
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl | rfl
    · have hnb : unitNbs M.X (pPt A 5) = {pPt A 4, pPt A 6, qPt A 4, qPt A 5} := unitNbs_pi_int A (k := 5) (by omega) (by omega)
      rw [hnb] at hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl | rfl <;> simp
    · have hnb : unitNbs M.X (pPt A 2) = {pPt A 1, pPt A 3, qPt A 1, qPt A 2} := unitNbs_pi_int A (k := 2) (by omega) (by omega)
      rw [hnb] at hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl | rfl <;> simp
    · rw [unitNbs_p0 A] at hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl <;> simp
    · rcases Finset.mem_union.mp (unitNbs_q_subset A (i := 3) hxy) with hl | hr
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> simp
      · exact Finset.mem_union_right _ hr
  have hcor := M.cor_2_2 hsubX (by omega) (by omega) hind
  have hbase : ({pPt A (-1), pPt A 1, pPt A 3, pPt A 4, pPt A 6, qPt A 0, qPt A 1, qPt A 2, qPt A 4, qPt A 5} : Finset Plane).card ≤ 10 := by
    repeat apply card_insert_le_succ
    simp
  have hle_open := le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  omega
end StripCoords

end Erdos1066.Lower5_19.StripBreak


