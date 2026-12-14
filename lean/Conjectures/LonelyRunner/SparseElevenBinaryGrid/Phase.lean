import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Freq

/- Real Fourier conversion adapted from ThreeSupportRelationRanks and
   TwoSupportRelationComponents. Here we use the integer lift of the
   unreduced step directly, including for nonunits. -/
open Finset
open scoped ComplexConjugate
namespace SGrid
noncomputable section

def poly (c : ℤ → ℂ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc (-189 : ℤ) 189,
    c k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))).re

def twist (c : ℤ → ℂ) (φ : ℚ) (k : Frequency) : ℂ :=
  c k.val * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (φ : ℂ))

lemma twist_zero (c : ℤ → ℂ) (φ : ℚ) : twist c φ ⟨0,by decide⟩ = c 0 := by
  simp [twist]

private lemma norm_twist (c : ℤ → ℂ) (φ : ℚ) (k : Frequency) :
    ‖twist c φ k‖ = ‖c k.val‖ := by
  have e : 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (φ : ℂ) =
      ((2 * Real.pi * (k.val : ℝ) * (φ : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [twist, norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma twist_cube (c : ℤ → ℂ) (φ : ℚ) :
    (∑ k, ‖twist c φ k‖^3) = ∑ k ∈ Finset.Icc (-189 : ℤ) 189, ‖c k‖^3 := by
  simp only [norm_twist]
  exact (Finset.sum_subtype (Finset.Icc (-189 : ℤ) 189)
    (p := fun k => k ∈ Finset.Icc (-189 : ℤ) 189) (fun _ => Iff.rfl)
    (fun k => ‖c k‖^3)).symm

private lemma poly_real (c : ℤ → ℂ) (hc : ∀ k, c (-k) = star (c k)) (x : ℝ) :
    (poly c x : ℂ) = ∑ k ∈ Finset.Icc (-189 : ℤ) 189,
      c k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) := by
  let f : ℤ → ℂ := fun k =>
    c k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))
  let b := Finset.Icc (-189 : ℤ) 189
  have hsymm : conj (∑ k ∈ b, f k) = ∑ k ∈ b, f k := by
    rw [map_sum]
    refine sum_bij' (fun k _ => -k) (fun k _ => -k) ?_ ?_ ?_ ?_ ?_
    · simp [b]; omega
    · simp [b]; omega
    · simp
    · simp
    · intro k _
      simp only [f, hc, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
        Complex.conj_I, Int.cast_neg, Complex.star_def, map_ofNat, map_intCast]
      congr 2; ring
  have him := congrArg Complex.im hsymm
  simp only [Complex.conj_im] at him
  change (((∑ k ∈ b, f k).re : ℝ) : ℂ) = ∑ k ∈ b, f k
  apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im]; linarith

lemma twist_series {h : ℕ} [NeZero h] (a : ℕ) (φ : ℚ) (c : ℤ → ℂ)
    (hc : ∀ k, c (-k) = star (c k)) (l : ZMod h) :
    (poly c ((φ:ℝ)+(l.val:ℝ)*a/h) : ℂ) = series (a:ZMod h) (twist c φ) l := by
  rw [poly_real c hc, series, Finset.sum_subtype (Finset.Icc (-189 : ℤ) 189)
    (p := fun k => k ∈ Finset.Icc (-189 : ℤ) 189) (fun _ => Iff.rfl)]
  refine sum_congr rfl (fun k _ => ?_)
  have hm : ((k.val : ZMod h) * (a : ZMod h) * l) =
      ((k.val * (a : ℤ) * (l.val : ℤ) : ℤ) : ZMod h) := by
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [twist, mode, hm, ZMod.stdAddChar_coe, mul_assoc (c k.val), ← Complex.exp_add]
  push_cast
  congr 2; ring

lemma meanR_re {h : ℕ} [NeZero h] {f : ZMod h → ℝ} {g : ZMod h → ℂ}
    (hf : ∀ l, (f l : ℂ) = g l) : (∑ l, f l)/(h:ℝ) = (meanC g).re := by
  have he : (((∑ l, f l)/(h:ℝ) : ℝ) : ℂ) = meanC g := by
    simp only [meanC, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, hf]
  exact congrArg Complex.re he

end
end SGrid
