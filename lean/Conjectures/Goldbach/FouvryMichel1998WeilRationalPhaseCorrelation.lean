import Mathlib
import Conjectures.Goldbach.FouvryMichel1998WeilRationalPhaseCorrelation.Bound

theorem Conjectures.Goldbach.FouvryMichel1998WeilRationalPhaseCorrelation : (letI := Classical.propDecidable;
∀ (p : ℕ) (a b h : ℤ),
  Nat.Prime p → 3 ≤ p →
  Nat.Coprime a.natAbs p → Nat.Coprime h.natAbs p →
  ‖∑ x ∈ (Finset.Icc 1 (p - 1)).filter
      (fun x : ℕ => ¬ ((p : ℤ) ∣ ((x : ℤ) + h))),
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((a * ((x : ZMod p)⁻¹.val : ℤ) -
           a * ((((x : ℤ) + h : ℤ) : ZMod p)⁻¹.val : ℤ) +
           b * (x : ℤ)) : ℤ) : ℂ) / (p : ℂ))‖ ≤
    4 * Real.sqrt (p : ℝ)) := by
  apply FouvryMichelCorrelation.of_nonzero_bound
  intro p _ a b h _ _ hb hh
  apply FouvryMichelCorrelation.bound_of_square_point_count p a b h hb hh
  intro k K _ _ _ _ u v t c hv hs hcard
  exact FouvryMichelCorrelation.Point.square_point_bound p k u v t c hv hs hcard
