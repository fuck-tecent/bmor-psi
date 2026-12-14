import Mathlib
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Certificate
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Counting
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Sampling

/- Polynomial eighth moment on arbitrary supports.
   The published triple-collision theorem supplies the cubic estimate and the
   arithmetic-limit and logarithmic-differential results used for sampling.
   Six-moment source at goldbach-proofs commit
   15638e9f764de930ec15a9dc857ec208f84beb09.
   The absolute envelope adapts the proof of chart_lift in OpenAI math
   0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
   The argument here uses mixed signed levels, two Cartier projections,
   finite specialization, and a relative and absolute determinant estimate.
   The valuation chart also adapts AffineChart and PrimeIdeals from the
   same work. See Sampling and Valuations for the changes. Earlier work
   by Davidson and Wooley on systems of powers informs the approach to
   exceptional sets. Here the level is a single signed polynomial sum. -/

namespace EightCertificate
open EightStable BLLarge BLRowField Polynomial

theorem subpower (P : Polynomial ℤ) (hp : 4 ≤ P.natDegree)
    (d : ℕ) (_hd : 0 < d) : EightPower.Subpower P d := by
  classical
  by_contra bad
  obtain ⟨l,M,n,S,h⟩ := EightPower.rows P d bad
  obtain ⟨A⟩ := prepare h (by omega)
  obtain ⟨x,hx,hz,_,ha⟩ := EightBudget.witness BLUpstream.ar BLUpstream.iso A
  let z := coord A.F₀ x
  let j := (Subtype.val : ↥A.s → Fin 4)
  let Q := P.map (algebraMap ℤ ℚ)
  have hd : 4 ≤ Q.natDegree := by
    unfold Q
    rwa [natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) Int.cast_injective]
  have hi : AlgebraicIndependent ℚ z :=
    AlgebraicIndependent.of_comp ((H A.F₀ x).val.restrictScalars ℚ) (A.indep _ hx)
  let m : A.F₀ := ⟨level l n, A.n_mem_F₀⟩
  have hn : Transcendental ℚ m := by
    intro hm
    exact A.n_trans (hm.algHom A.F₀.val)
  have he : aeval (z 0) Q + aeval (z 1) Q - aeval (z 2) Q - aeval (z 3) Q = algebraMap A.F₀ (H A.F₀ x) m := by
    apply (H A.F₀ x).val.injective
    simp only [Q, map_sub, map_add, aeval_map_algebraMap]
    have hmap (i) : (H A.F₀ x).val (aeval (z i) P) = aeval (x i) P :=
      (aeval_algHom_apply ((H A.F₀ x).val.restrictScalars ℤ) (z i) P).symm
    exact (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) (hmap 0) (hmap 1)) (hmap 2)) (hmap 3)).trans (A.eqn _ hx)
  let : Algebra.EssFiniteType A.F₀ (H A.F₀ x) :=
    IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_of_finite (Set.finite_range x))
  let : Algebra.EssFiniteType ℚ A.F₀ := IntermediateField.essFiniteType_iff.mpr A.fg
  exact ha (CE.row hi j hz Q hd m hn.ne_zero he)

end EightCertificate

theorem Conjectures.Goldbach.PolynomialEighthMomentSupport : (by
  classical
  exact ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
    let K := fun t : ℝ => ∑ n ∈ A, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℤ) : ℤ) : ℂ) * (t : ℂ))
    intervalIntegral (fun t : ℝ => ‖K t‖^8) 0 1 MeasureTheory.volume ≤ C * (M : ℝ)^ε * (A.card : ℝ)^(if P.natDegree = 3 then (5 : ℕ) else 4)) := by
  apply EightMoment.conditional
  intro P hp t ht
  obtain ⟨b,G,h⟩ := EightCertificate.subpower P hp t ht
  exact ⟨b,G.val,G.property,h⟩
