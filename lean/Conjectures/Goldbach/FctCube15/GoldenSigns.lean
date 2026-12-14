import Conjectures.Goldbach.FctCube15.GoldenEuclid
import Mathlib.NumberTheory.Real.GoldenRatio

namespace FctCube15.Golden
open Real

private noncomputable def plus : R →ₐ[ℤ] ℝ :=
  QuadraticAlgebra.lift ⟨goldenRatio, by simp [←sq,goldenRatio_sq,add_comm]⟩

private noncomputable def minus : R →ₐ[ℤ] ℝ :=
  QuadraticAlgebra.lift ⟨goldenConj, by simp [←sq,goldenConj_sq,add_comm]⟩

private theorem non_zero (f : R →ₐ[ℤ] ℝ) {x : R} (hx : x≠0) : f x≠0 := by
  intro h
  have hh := congrArg f (QuadraticAlgebra.algebraMap_norm_eq_mul_star x)
  rw [map_mul,h,zero_mul,AlgHom.commutes] at hh
  apply norm_ne hx
  simpa using hh

private theorem phi_plus : plus phi = goldenRatio := by
  simp [plus,phi]

private theorem phi_minus : minus phi = goldenConj := by
  simp [minus,phi]

private theorem mapped (f : R →ₐ[ℤ] ℝ) {x d : R} (h : P x d)
    (h0 : x≠0) (h1 : x+A*d^2 ≠ 0) (h2 : x+B*d^2 ≠ 0) :
    0 < f x * f (x+A*d^2) * f (x+B*d^2) := by
  have m := IsSquare.nonneg (IsSquare.map f h)
  rw [map_mul,map_mul] at m
  exact m.lt_of_ne (mul_ne_zero (mul_ne_zero (non_zero f h0) (non_zero f h1))
    (non_zero f h2)).symm

private theorem signs {x d : R} (h : P x d) (h0 : x≠0) (h1 : x+A*d^2 ≠ 0) (h2 : x+B*d^2 ≠ 0) :
    0 < plus (x+A*d^2) ∧ 0 < minus (x+B*d^2) := by
  constructor
  · have ha : 0 < plus A := by
      norm_num [map_ofNat,A, delta, phi_plus]
      linarith [one_lt_goldenRatio]
    have hb : plus B < plus A := by
      norm_num [map_ofNat,A, B, delta, phi_plus]
      nlinarith [one_lt_goldenRatio, goldenRatio_sq]
    have hh := mapped plus h h0 h1 h2
    simp only [map_add,map_mul,map_pow] at hh ⊢
    by_contra! he
    have hle := (mul_le_mul_of_nonneg_right hb.le (sq_nonneg (plus d)))
    have hne := mul_nonneg ha.le (sq_nonneg (plus d))
    exact not_le.mpr hh (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) he) (by linarith))
  · have ha : 0 < minus B := by
      norm_num [map_ofNat,B, delta, phi_minus]
      linarith [goldenConj_neg]
    have hb : minus A < minus B := by
      norm_num [map_ofNat,A,B,delta,phi_minus]
      linarith [goldenConj_neg]
    have hh := mapped minus h h0 h1 h2
    simp only [map_add,map_mul,map_pow] at hh ⊢
    by_contra! he
    have hle := (mul_le_mul_of_nonneg_right hb.le (sq_nonneg (minus d)))
    have hne := mul_nonneg ha.le (sq_nonneg (minus d))
    exact not_le.mpr hh (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) he)

private theorem class_pos (f : R →ₐ[ℤ] ℝ) {x k : R} (h : IsSquareClass x k)
    (hx : 0 < f x) : 0 < f k := by
  obtain ⟨z,hz⟩ := h
  rw [hz,map_mul,map_pow] at hx
  exact pos_of_mul_pos_left hx (sq_nonneg _)

private theorem small_pos (f : R →ₐ[ℤ] ℝ) {x : R} (h : Small x)
    (hx : 0 < f x) : IsSquareClass x 1 := by
  exact h.resolve_right (fun hk => by have := class_pos f hk hx; norm_num [map_ofNat] at this)

private theorem class_one {x : R} (h : IsSquareClass x 1) : IsSquare x := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,by rw [hz,one_mul,sq]⟩

theorem signs_main {x d : R} (h : P x d) (h0 : x≠0) (h1 : x+A*d^2 ≠ 0) (h2 : x+B*d^2 ≠ 0)
    (h0' : Small x) (h1' : Small (x+A*d^2)) (h2' : Small (x+B*d^2)) :
    IsSquare x ∧ IsSquare (x+A*d^2) ∧ IsSquare (x+B*d^2) := by
  obtain ⟨ha,hb⟩ := signs h h0 h1 h2
  have a := class_one (small_pos plus h1' ha)
  have b := class_one (small_pos minus h2' hb)
  have hb' := (b.map plus).nonneg
  have hx := pos_of_mul_pos_left (pos_of_mul_pos_left (mapped plus h h0 h1 h2) hb') ha.le
  exact ⟨class_one (small_pos plus h0' hx),a,b⟩

theorem signs_term {x d : R} (h : P x d) (h0 : x≠0) (h1 : x+A*d^2 ≠ 0) (h2 : x+B*d^2 ≠ 0)
    (h0' : IsSquareClass x (-phi) ∨ IsSquareClass x (3*phi))
    (h1' : Small (x+A*d^2) ∨ IsSquareClass (x+A*d^2) (-delta*phi) ∨ IsSquareClass (x+A*d^2) (3*delta*phi)) :
    IsSquareClass x (-phi) ∧ (IsSquareClass (x+A*d^2) 1 ∨ IsSquareClass (x+A*d^2) (3*delta*phi)) := by
  obtain ⟨ha,hb⟩ := signs h h0 h1 h2
  have ha' : IsSquareClass (x+A*d^2) 1 ∨ IsSquareClass (x+A*d^2) (3*delta*phi) := by
    rcases h1' with he|he|he
    · exact .inl (small_pos plus he ha)
    · have := class_pos plus he ha
      norm_num [map_ofNat,delta,phi_plus] at this
      nlinarith [one_lt_goldenRatio,goldenRatio_sq]
    · exact .inr he
  have hn : 0 ≤ minus (x+A*d^2) := by
    rcases ha' with he|⟨z,he⟩
    · exact ((class_one he).map minus).nonneg
    · rw [he,map_mul,map_pow]
      apply mul_nonneg _ (sq_nonneg _)
      norm_num [map_ofNat,delta,phi_minus]
      nlinarith [goldenConj_neg]
  have hx := pos_of_mul_pos_left (pos_of_mul_pos_left (mapped minus h h0 h1 h2) hb.le) hn
  refine ⟨h0'.resolve_right ?_,ha'⟩
  intro he
  have := class_pos minus he hx
  rw [map_mul,map_ofNat,phi_minus] at this
  exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num) goldenConj_neg.le) this

end FctCube15.Golden
