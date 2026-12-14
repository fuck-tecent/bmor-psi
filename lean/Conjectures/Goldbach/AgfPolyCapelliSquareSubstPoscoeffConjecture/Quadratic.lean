import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Reflection

/-! If an endpoint minus one is square, give the opposite summand
leading coefficient two or three and middle coefficient one. The two
monic choices for the reflected summand cannot both have integer roots.
The monic quadratic lemmas are adapted from the Direct module of
AlgfPolyPoscoeffEqualDegreeConjecture. -/

namespace CapelliSplit.Quadratic
open Polynomial PosSplit

private noncomputable def quad (u r : ℤ) : Polynomial ℤ := X^2 + C u * X + C r

private theorem quad_deg (u r : ℤ) : (quad u r).natDegree = 2 := by
  simpa only [quad, map_one, one_mul] using
    (natDegree_quadratic (b := u) (c := r) (one_ne_zero : (1:ℤ) ≠ 0))

private theorem quad_irr {u r : ℤ} (hne : ∀ x : ℤ, x^2 + u*x + r ≠ 0) :
    Irreducible (quad u r) := by
  have hm : Monic (quad u r) := by
    rw [Monic.def, leadingCoeff, quad_deg]
    simp only [quad, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hd := quad_deg u r
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three hd.ge (by omega),
    roots_eq_zero_iff_not_isRoot hm.ne_zero]
  intro x
  simpa only [IsRoot, quad, eval_add, eval_pow, eval_X, eval_mul, eval_C] using hne x


private theorem strongQuad {u r : ℤ} (hr : 1 ≤ r) (hs : ∀ t : ℤ, r ≠ t^2)
    (hne : ∀ x : ℤ, x^2 + u*x + r ≠ 0) : Strong (quad u r) := by
  have hc : (quad u r).coeff 0 = r := by
    simp [quad]
  apply strongOfEnds (quad_irr hne) (by omega)
  · rw [leadingCoeff,quad_deg]
    simp only [quad,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
    norm_num
  · intro a b h _ _
    exact hs a (hc.symm.trans h)

private theorem belowSquare {r t d : ℤ} (hr : 2 ≤ r) (he : r = t^2)
    (hd : 1 ≤ d) (hu : d ≤ 2) : 1 ≤ r-d ∧ ∀ x : ℤ, r-d ≠ x^2 := by
  have h : 2 ≤ |t| := by
    by_contra! h
    obtain ⟨hL,hU⟩ := abs_lt.mp h
    interval_cases t <;> norm_num at he <;> omega
  have h4 : 4 ≤ r := by nlinarith [sq_abs t]
  refine ⟨by omega,?_⟩
  intro x hx
  have hl : |x| < |t| := by
    by_contra! he'
    nlinarith [sq_abs x,sq_abs t,abs_nonneg t]
  have hu' : |x| ≤ |t|-1 := by omega
  nlinarith [sq_abs t,sq_abs x,abs_nonneg x]

private theorem rootChoice (u r : ℤ) (hs : ∀ t : ℤ, r-1 ≠ t^2) :
    (∀ x : ℤ, x^2 + u*x + (r-1) ≠ 0) ∨
    (∀ x : ℤ, x^2 + u*x + (r-2) ≠ 0) := by
  by_contra! h
  obtain ⟨⟨x,hx⟩,y,hy⟩ := h
  have he : (y-x)*(y+x+u) = 1 := by nlinarith
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp he with h|h <;>
    apply hs x <;> rw [show u = -2*x by omega] at hx <;> nlinarith

private noncomputable def second (b s : ℤ) : ℤ[X] := C b * X^2 + C 1 * X + C s

private theorem secondDeg {b s : ℤ} (hb : 2 ≤ b) : (second b s).natDegree = 2 :=
  natDegree_quadratic (by omega)

private theorem strongSecond {b s : ℤ} (hb : 2 ≤ b) (hu : b ≤ 3) (hs : 2 ≤ s) :
    Strong (second b s) := by
  have hp : (second b s).IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have h := (C_dvd_iff_dvd_coeff _ _).mp hr 1
    apply isUnit_of_dvd_one
    simp only [second,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h
    norm_num at h
    exact h
  have hi : Irreducible (second b s) := by
    rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp]
    let p : ℚ[X] := C (b : ℚ) * X^2 + C (1:ℚ) * X + C (s : ℚ)
    have e : (second b s).map (Int.castRingHom ℚ) = p := by simp [p,second]
    have hb' : (2:ℚ) ≤ b := by exact_mod_cast hb
    have hs' : (2:ℚ) ≤ s := by exact_mod_cast hs
    have hd : p.natDegree = 2 := natDegree_quadratic (by linarith)
    have hz : p ≠ 0 := fun h => by simp [h] at hd
    rw [e,irreducible_iff_roots_eq_zero_of_degree_le_three hd.ge (by omega),
      roots_eq_zero_iff_not_isRoot hz]
    intro x hx
    simp [p,IsRoot] at hx
    nlinarith [sq_nonneg (2*x+1),mul_nonneg (by linarith : 0 ≤ (b : ℚ)-1) (sq_nonneg x)]
  refine smallEdge hi (secondDeg hb) ?_
  simp only [second,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num
  omega


private theorem shifted {f : ℤ[X]} (hf : Good f 2) {d : ℤ}
    (hd : 1 ≤ d) (hu : d ≤ 2) (hr : 1 ≤ f.coeff 2 - 1 - d)
    (hs : ∀ x : ℤ, f.coeff 2 - 1 - d ≠ x^2)
    (hne : ∀ x : ℤ, x^2 + (f.coeff 1 - 1)*x + (f.coeff 2 - 1 - d) ≠ 0) :
    Solved f 2 := by
  have h0 := hf.2 0 (by decide)
  have h1 := hf.2 1 (by decide)
  refine withReverse hf (quad_deg _ _) (secondDeg (by omega : 2 ≤ d+1))
    (strongQuad hr hs hne) (strongSecond (s := f.coeff 0-1) (by omega) (by omega) (by omega)) ?_
  intro i hi
  interval_cases i <;>
    simp only [quad,second,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] <;>
    norm_num <;> omega

private theorem squareEnd {f : ℤ[X]} (hf : Good f 2) (h : ∃ t : ℤ, f.coeff 2-1 = t^2) :
    Solved f 2 := by
  obtain ⟨t,ht⟩ := h
  have h2 := hf.2 2 le_rfl
  have h₁ := belowSquare (by omega) ht (le_refl 1) (by decide)
  have h₂ := belowSquare (by omega) ht (by decide) (le_refl 2)
  rcases rootChoice (f.coeff 1-1) _ h₁.2 with h|h
  · exact shifted hf (le_refl 1) (by decide) h₁.1 h₁.2 h
  · exact shifted hf (by decide) (le_refl 2) h₂.1 h₂.2 h

theorem degreeTwo {f : ℤ[X]} (hf : Good f 2) : Solved f 2 := by
  by_cases h : ∃ t : ℤ, f.coeff 2-1 = t^2
  · exact squareEnd hf h
  by_cases h' : ∃ t : ℤ, f.coeff 0-1 = t^2
  · apply back hf
    apply squareEnd (goodReverse hf)
    rw [coeff_reverse,hf.1,revAt_le (le_refl 2),Nat.sub_self]
    exact h'
  push Not at h h'
  have h₀ := hf.2 0 (by decide)
  have h₁ := hf.2 1 (by decide)
  have h₂ := hf.2 2 (by decide)
  obtain ⟨u,hu,hv,hr,hs⟩ := quadratic_choice (R := f.coeff 2-1) (S := f.coeff 0-1)
    h₁ (by omega) (by omega)
  refine withReverse hf (quad_deg _ _) (quad_deg _ _)
    (strongQuad (by omega) h hr) (strongQuad (by omega) h' hs) ?_
  intro i hi
  interval_cases i <;> simp only [quad,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] <;>
    norm_num <;> omega

end CapelliSplit.Quadratic
