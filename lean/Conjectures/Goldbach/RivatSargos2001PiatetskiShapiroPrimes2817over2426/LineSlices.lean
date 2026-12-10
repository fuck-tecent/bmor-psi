import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Line sections of the Piatetski–Shapiro strip

This is the interval count in Rivat–Sargos, *Nombres premiers de la forme*
⌊nᶜ⌋, Lemma 6 (p. 426). A nonvertical line is written as y = mx + b.
The domain D can already contain the box restrictions on x and y, and the
level interval W may have either endpoint open or closed.
-/

namespace RivatSargos2001

open Set

noncomputable def linePhase (A B γ m b x : ℝ) : ℝ :=
  A * x ^ γ - B * (m * x + b) ^ γ

private theorem affine_le_interval (a b c d : ℝ) :
    OrdConnected {x : ℝ | a * x + b ≤ c * x + d} := by
  constructor
  intro x hx y hy t ht
  change a * x + b ≤ c * x + d at hx
  change a * y + b ≤ c * y + d at hy
  change a * t + b ≤ c * t + d
  rcases le_total a c with hac | hca
  · nlinarith only [hx, mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr ht.1)]
  · nlinarith only [hy, mul_nonneg (sub_nonneg.mpr hca) (sub_nonneg.mpr ht.2)]

private theorem line_hasDerivAt {A B γ m b x : ℝ} (hx : 0 < x) (hy : 0 < m * x + b) :
    HasDerivAt (linePhase A B γ m b)
      (A * (γ * x ^ (γ - 1)) - B * (m * γ * (m * x + b) ^ (γ - 1))) x := by
  have hy' : HasDerivAt (fun t : ℝ => m * t + b) m x := (hasDerivAt_const_mul m).add_const b
  exact ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl hx.ne')).const_mul A).sub
    ((hy'.rpow_const (p := γ) (Or.inl hy.ne')).const_mul B)

/-- For a positive slope the sign of the derivative changes exactly when the
line crosses the ray y = kx, unless it lies on that ray throughout. -/
theorem line_derivative_factor {A B γ m b x k : ℝ} (hA : 0 < A) (hk : 0 < k)
    (hkpow : k ^ (1 - γ) = B * m / A) (hx : 0 < x) (hy : 0 < m * x + b) :
    HasDerivAt (linePhase A B γ m b)
      (γ * A / (x ^ (1 - γ) * (m * x + b) ^ (1 - γ)) *
        ((m * x + b) ^ (1 - γ) - (k * x) ^ (1 - γ))) x := by
  convert line_hasDerivAt (A := A) (B := B) (γ := γ) hx hy using 1
  rw [Real.mul_rpow hk.le hx.le, hkpow, show γ - 1 = -(1 - γ) by ring,
    Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  have hx' := (Real.rpow_pos_of_pos hx (1 - γ)).ne'
  have hy' := (Real.rpow_pos_of_pos hy (1 - γ)).ne'
  field_simp [hA.ne', hx', hy']

/-- Along any nonvertical line a strip of levels is the union of at most two
intervals in the line coordinate, including empty or one-point intervals. -/
theorem line_band_two_intervals {A B γ m b : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hγ : 0 < γ) (hγ1 : γ < 1) {D W : Set ℝ} (hD : OrdConnected D)
    (hW : OrdConnected W) (hpos : ∀ x ∈ D, 0 < x ∧ 0 < m * x + b) :
    ∃ S T : Set ℝ, OrdConnected S ∧ OrdConnected T ∧
      D ∩ (linePhase A B γ m b) ⁻¹' W = S ∪ T := by
  let f := linePhase A B γ m b
  by_cases hm : 0 < m
  · let e := 1 - γ
    have he : 0 < e := sub_pos.mpr hγ1
    let k : ℝ := (B * m / A) ^ e⁻¹
    have hk : 0 < k := Real.rpow_pos_of_pos (div_pos (mul_pos hB hm) hA) _
    have hkpow : k ^ e = B * m / A := Real.rpow_inv_rpow (div_nonneg (mul_nonneg hB.le hm.le) hA.le) he.ne'
    let P := D ∩ {x : ℝ | k * x ≤ m * x + b}
    let Q := D ∩ {x : ℝ | m * x + b ≤ k * x}
    have hP : OrdConnected P := hD.inter (by simpa only [add_zero] using affine_le_interval k 0 m b)
    have hQ : OrdConnected Q := hD.inter (by simpa only [add_zero] using affine_le_interval m b k 0)
    let g := fun x : ℝ => γ * A / (x ^ e * (m * x + b) ^ e) *
      ((m * x + b) ^ e - (k * x) ^ e)
    have hder (x : ℝ) (hx : x ∈ D) : HasDerivAt f (g x) x :=
      line_derivative_factor hA hk hkpow (hpos x hx).1 (hpos x hx).2
    have hcoef (x : ℝ) (hx : x ∈ D) : 0 ≤ γ * A / (x ^ e * (m * x + b) ^ e) :=
      (div_pos (mul_pos hγ hA) (mul_pos (Real.rpow_pos_of_pos (hpos x hx).1 _)
        (Real.rpow_pos_of_pos (hpos x hx).2 _))).le
    have hmono : MonotoneOn f P := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) hP.convex
      · exact fun x hx => (hder x hx.1).continuousAt.continuousWithinAt
      · exact fun x hx => (hder x (interior_subset hx).1).hasDerivWithinAt
      · intro x hx
        have hxP : x ∈ P := interior_subset hx
        exact mul_nonneg (hcoef x hxP.1) (sub_nonneg.mpr
          (Real.rpow_le_rpow (mul_nonneg hk.le (hpos x hxP.1).1.le) hxP.2 he.le))
    have hanti : AntitoneOn f Q := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) hQ.convex
      · exact fun x hx => (hder x hx.1).continuousAt.continuousWithinAt
      · exact fun x hx => (hder x (interior_subset hx).1).hasDerivWithinAt
      · intro x hx
        have hxQ : x ∈ Q := interior_subset hx
        exact mul_nonpos_of_nonneg_of_nonpos (hcoef x hxQ.1) (sub_nonpos.mpr
          (Real.rpow_le_rpow (hpos x hxQ.1).2.le hxQ.2 he.le))
    obtain ⟨S, hS, hSeq⟩ := hW.preimage_monotoneOn hmono
    obtain ⟨T, hT, hTeq⟩ := hW.preimage_antitoneOn hanti
    refine ⟨P ∩ f ⁻¹' W, Q ∩ f ⁻¹' W, hSeq.symm ▸ hP.inter hS,
      hTeq.symm ▸ hQ.inter hT, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, hw⟩
      rcases le_total (k * x) (m * x + b) with h | h
      · exact Or.inl ⟨⟨hx, h⟩, hw⟩
      · exact Or.inr ⟨⟨hx, h⟩, hw⟩
    · rintro (⟨⟨hx, _⟩, hw⟩ | ⟨⟨hx, _⟩, hw⟩) <;> exact ⟨hx, hw⟩
  · have hmono : MonotoneOn f D := by
      intro x hx y hy hxy
      apply sub_le_sub
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hpos x hx).1.le hxy hγ.le) hA.le
      · have hh : m * y + b ≤ m * x + b := by linarith only [mul_le_mul_of_nonpos_left hxy (le_of_not_gt hm)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hpos y hy).2.le hh hγ.le) hB.le
    obtain ⟨S, hS, hSeq⟩ := hW.preimage_monotoneOn hmono
    exact ⟨D ∩ S, ∅, hD.inter hS, ordConnected_empty, by simpa only [union_empty] using hSeq⟩

/-- The dyadic box and the level band of Lemma 6, on a nonvertical line. -/
theorem dyadic_strip_line_sections {A B γ m b N U : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hN : 0 ≤ N) :
    ∃ S T : Set ℝ, OrdConnected S ∧ OrdConnected T ∧
      (Ioc N (2 * N) ∩ (fun x : ℝ => m * x + b) ⁻¹' Ioc N (2 * N)) ∩
        (linePhase A B γ m b) ⁻¹' Ioc U (2 * U) = S ∪ T := by
  have hI : OrdConnected (Ioc N (2 * N)) := inferInstance
  have hpre : OrdConnected ((fun x : ℝ => m * x + b) ⁻¹' Ioc N (2 * N)) := by
    rcases le_total 0 m with hm | hm
    · apply hI.preimage_mono
      intro x y hxy
      linarith only [mul_le_mul_of_nonneg_left hxy hm]
    · apply hI.preimage_anti
      intro x y hxy
      linarith only [mul_le_mul_of_nonpos_left hxy hm]
  apply line_band_two_intervals hA hB hγ hγ1 (hI.inter hpre) (by infer_instance)
  exact fun _ hx => ⟨hN.trans_lt hx.1.1, hN.trans_lt hx.2.1⟩

/-- A vertical line section is a single interval in its y-coordinate. -/
theorem vertical_band_interval {A B x γ : ℝ} (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    {D W : Set ℝ} (hD : OrdConnected D) (hW : OrdConnected W) (hpos : ∀ y ∈ D, 0 ≤ y) :
    OrdConnected (D ∩ (fun y : ℝ => A * x ^ γ - B * y ^ γ) ⁻¹' W) := by
  have hanti : AntitoneOn (fun y : ℝ => A * x ^ γ - B * y ^ γ) D := by
    intro y hy z _ hyz
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hpos y hy) hyz hγ) hB) _
  obtain ⟨S, hS, hEq⟩ := hW.preimage_antitoneOn hanti
  rw [hEq]
  exact hD.inter hS

end RivatSargos2001
