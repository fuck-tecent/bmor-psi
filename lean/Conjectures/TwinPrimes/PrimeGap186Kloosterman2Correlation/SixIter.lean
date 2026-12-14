import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.SixMap
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.PairData
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Family

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.SixIter.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! The Frobenius trace on the six-dimensional summand. The three-dimensional
quotient is constant, so only its ordinary power traces must be subtracted. -/

noncomputable section
namespace Dwork.Birch.Split

variable {p : ℕ} [Fact p.Prime]
variable {A : Matrix I9 I9 (TateDisk p (rc p))} {Z : Matrix (Fin 3) (Fin 3) ℂ_[p]}

lemma quotient_eval
    (hQ : quotient * A = Z.map (algebraMap ℂ_[p] (TateDisk p (rc p))) * quotient)
    (f : TateDisk p (rc p) →ₐ[ℂ_[p]] ℂ_[p]) :
    quotient * A.map f = Z * quotient := by
  have h := congrArg (fun M => Matrix.map M f.toRingHom) hQ
  have hf : (Z.map (algebraMap ℂ_[p] (TateDisk p (rc p)))).map f.toRingHom = Z := by
    ext i j
    exact f.commutes (Z i j)
  simp only [Matrix.map_mul, quotient_map, hf] at h
  exact h

lemma quotient_AIter9
    (hQ : quotient * A = Z.map (algebraMap ℂ_[p] (TateDisk p (rc p))) * quotient)
    (r : ℕ) (s : ℂ_[p]) (hs : ‖s‖ ≤ 1) :
    quotient * AIter9 A r s hs = Z ^ r * quotient := by
  induction r with
  | zero => rw [AIter9, pow_zero, Matrix.mul_one, Matrix.one_mul]
  | succ r ih =>
    rw [AIter9, ← Matrix.mul_assoc, quotient_eval hQ, Matrix.mul_assoc, ih, pow_succ',
      Matrix.mul_assoc]

lemma cut6_AIter9
    (hQ : quotient * A = Z.map (algebraMap ℂ_[p] (TateDisk p (rc p))) * quotient)
    (r : ℕ) (s : ℂ_[p]) (hs : ‖s‖ ≤ 1) :
    cut6 (AIter9 A r s hs) = frobMatIter (rc_gt p) p (cut6 A) r s hs := by
  induction r with
  | zero => rw [AIter9, cut6_one, frobMatIter_zero]
  | succ r ih =>
    rw [AIter9, cut6_mul (quotient_zero (quotient_AIter9 hQ r s hs)), ih, frobMatIter_succ]
    exact congrArg (· * _) (cut6_map (TateDisk.eval (s ^ (p ^ r))
      ((Iter.norm_pow_le s hs _).trans (rc_gt p).le)).toRingHom A).symm

theorem trace_AIter9
    (hQ : quotient * A = Z.map (algebraMap ℂ_[p] (TateDisk p (rc p))) * quotient)
    (hZ : Graded Fin.val (p : ℂ_[p]) Z) (r : ℕ) (s : ℂ_[p]) (hs : ‖s‖ ≤ 1) :
    Matrix.trace (AIter9 A r s hs) =
      Matrix.trace (frobMatIter (rc_gt p) p (cut6 A) r s hs) +
        (1 + (p : ℂ_[p]) ^ r + ((p : ℂ_[p]) ^ r) ^ 2) := by
  rw [trace_split, cut6_AIter9 hQ, cut3, quotient_AIter9 hQ, Matrix.mul_assoc,
    quotient_lift3, Matrix.mul_one, (hZ.pow r).trace3]

end Dwork.Birch.Split
