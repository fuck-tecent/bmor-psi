import Conjectures.Cuts.Refute7e801a1b67262a93d7fc0d2a.MX6Polynomial
import Conjectures.Cuts.Refute7e801a1b67262a93d7fc0d2a.MX6Chain
import Conjectures.Cuts.Refute7e801a1b67262a93d7fc0d2a.MX6Inverse
import Mathlib.Algebra.Polynomial.Roots

open Polynomial
open scoped ComplexConjugate

namespace AR.MX6

theorem numPoly_reflection (l : List ℂ) : numPoly l = Reflection.numerator l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [numPoly_cons, Reflection.numerator, ih]

theorem denPoly_reflection (l : List ℂ) : denPoly l = Reflection.denominator l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [denPoly_cons, Reflection.denominator, ih]

theorem numPoly_append (l r : List ℂ) : numPoly (l++r) = numPoly l*numPoly r := by
  simp [numPoly]

theorem denPoly_append (l r : List ℂ) : denPoly (l++r) = denPoly l*denPoly r := by
  simp [denPoly]

theorem numPoly_eval (l : List ℂ) (z : ℂ) : (numPoly l).eval z = rootNumerator l z := by
  induction l with
  | nil => simp [numPoly, rootNumerator]
  | cons a l ih => simp [numPoly_cons, rootNumerator, ih]

theorem denPoly_eval (l : List ℂ) (z : ℂ) : (denPoly l).eval z = rootDenominator l z := by
  induction l with
  | nil => simp [denPoly, rootDenominator]
  | cons a l ih => simp [denPoly_cons, rootDenominator, ih]

theorem polynomial_endpoint_relation (k : ℕ) (f : ℕ → ℂ → ℂ)
    (p q : Polynomial ℂ) (h0 : ∀ z, f 0 z = p.eval z) (hk : ∀ z, f k z = q.eval z)
    (hm : ∀ j < k, rootMove (f j) (f (j+1)) ∨ rootMove (f (j+1)) (f j)) :
    ∃ l r : List ℂ, l.length+r.length=k ∧
      (∀ a ∈ l, ‖a‖ < 1) ∧ (∀ a ∈ r, ‖a‖ < 1) ∧
      denPoly l*numPoly r*p = numPoly l*denPoly r*q := by
  obtain ⟨l,r,hlen,hl,hr,he⟩ := chain_factorization k f hm
  refine ⟨l,r,hlen,hl,hr,Polynomial.funext (fun z => ?_)⟩
  simpa only [eval_mul, numPoly_eval, denPoly_eval, ← h0, ← hk] using he z

theorem square_endpoint_relation (l r : List ℂ) (p q A B : Polynomial ℂ)
    (he : denPoly l*numPoly r*p = numPoly l*denPoly r*q)
    (hA : (1-X)*A = p^2) (hB : (1-X)*B = q^2) :
    denPoly (l++l)*numPoly (r++r)*A = numPoly (l++l)*denPoly (r++r)*B := by
  have hne : (1-X : Polynomial ℂ) ≠ 0 := by
    intro hh
    have h := congrArg (Polynomial.eval (0 : ℂ)) hh
    simpa using h
  apply mul_left_cancel₀ hne
  have hs := congrArg (fun p : Polynomial ℂ => p^2) he
  simp only [numPoly_append, denPoly_append]
  linear_combination (denPoly l*numPoly r)^2*hA - (numPoly l*denPoly r)^2*hB + hs

theorem common_polynomial_of_relation (l r : List ℂ)
    (hl : ∀ a ∈ l, ‖a‖ < 1) (hr : ∀ a ∈ r, ‖a‖ < 1)
    (p q : Polynomial ℂ)
    (he : denPoly l*numPoly r*p = numPoly l*denPoly r*q) :
    ∃ u v : List ℂ, ∃ Q : Polynomial ℂ,
      u.length+v.length ≤ l.length+r.length ∧
      (∀ a ∈ u, ‖a‖ < 1) ∧ (∀ a ∈ v, ‖a‖ < 1) ∧
      (Q : PowerSeries ℂ)=product u*(q : PowerSeries ℂ) ∧
      (Q : PowerSeries ℂ)=product v*(p : PowerSeries ℂ) := by
  obtain ⟨u,v,H,hlen,hu,hv,hp,hq⟩ := common_factor_after_reduction l r hl hr p q he
  let Q := numPoly u*numPoly v*H
  refine ⟨u,v,Q,hlen,hu,hv,?_,?_⟩
  · apply (polynomial_product_iff u Q q).mpr
    rw [← numPoly_reflection, ← denPoly_reflection, hq]
    dsimp [Q]
    ring
  · apply (polynomial_product_iff v Q p).mpr
    rw [← numPoly_reflection, ← denPoly_reflection, hp]
    dsimp [Q]
    ring

theorem chain_triangular_common (k : ℕ) (f : ℕ → ℂ → ℂ)
    (p q A B : Polynomial ℂ) (h0 : ∀ z, f 0 z = p.eval z) (hk : ∀ z, f k z = q.eval z)
    (hm : ∀ j < k, rootMove (f j) (f (j+1)) ∨ rootMove (f (j+1)) (f j))
    (hA : (1-X)*A = p^2) (hB : (1-X)*B = q^2) :
    ∃ l r : List ℂ, ∃ Q : Polynomial ℂ, l.length+r.length ≤ 2*k ∧
      (∀ a ∈ l, ‖a‖ < 1) ∧ (∀ a ∈ r, ‖a‖ < 1) ∧
      (Q : PowerSeries ℂ)=product l*(B : PowerSeries ℂ) ∧
      (Q : PowerSeries ℂ)=product r*(A : PowerSeries ℂ) := by
  obtain ⟨l,r,hlen,hl,hr,he⟩ := polynomial_endpoint_relation k f p q h0 hk hm
  have hl' : ∀ a ∈ l++l, ‖a‖ < 1 := by simpa using hl
  have hr' : ∀ a ∈ r++r, ‖a‖ < 1 := by simpa using hr
  obtain ⟨u,v,Q,huv,hu,hv,hleft,hright⟩ := common_polynomial_of_relation (l++l) (r++r)
    hl' hr' A B (square_endpoint_relation l r p q A B he hA hB)
  refine ⟨u,v,Q,?_,hu,hv,hleft,hright⟩
  simp only [List.length_append] at huv
  omega

theorem phase_triangular_relation (p A : Polynomial ℂ) (w : ℂ)
    (hA : (1-X)*A=p^2) : (1-X)*(C (w^2)*A) = (C w*p)^2 := by
  calc
    _ = C (w^2)*((1-X)*A) := by ring
    _ = C (w^2)*p^2 := by rw [hA]
    _ = _ := by rw [map_pow, mul_pow]

theorem phase_coeff_norm (p : Polynomial ℂ) (w : ℂ) (hw : ‖w‖=1) (n : ℕ) :
    ‖(C (w^2)*p).coeff n‖ = ‖p.coeff n‖ := by
  rw [coeff_C_mul, norm_mul, norm_pow, hw, one_pow, one_mul]


end AR.MX6
