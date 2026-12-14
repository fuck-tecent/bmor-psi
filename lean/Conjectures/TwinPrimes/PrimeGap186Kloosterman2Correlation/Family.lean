import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Matrix
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Radii
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchDefs
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.Family.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
noncomputable section
namespace Dwork.Birch

/-- The rank-six logarithmic family on the curve with exponents three and one. -/
structure Family (p : ℕ) [Fact p.Prime] (a b : (ZMod p)ˣ) where
  G : Matrix (Fin 6) (Fin 6) (TateDisk p (rb p))
  M : Matrix (Fin 6) (Fin 6) (TateDisk p (rc p))
  hG0 : ∀ i j, TateDisk.evalZero (G i j) = L6 i j
  hM0_lower : ∀ (i j : Fin 6), i ≠ j → wt6 i ≤ wt6 j → TateDisk.evalZero (M i j) = 0
  hM0_diag : ∀ j, TateDisk.evalZero (M j j) = (p : ℂ_[p]) ^ wt6 j
  hode : ∀ i j, TateDisk.D (M i j) +
        (p : ℂ_[p]) • ∑ l, TateDisk.frob p (Fact.out : p.Prime).pos (G i l) * M l j =
      ∑ l, M i l * TateDisk.restrict (PosReal.le_pow (rc_gt p).le (Fact.out : p.Prime).one_le)
        (G l j)
  hss : IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
    (-(G.map (ofTateDiskField (p := p) (PosReal.one_lt_pow (rc_gt p) (Fact.out : p.Prime).pos)))))
  htrace : ∀ (r : ℕ), 1 ≤ r → ∀ s : (FqSubfield p 1 r)ˣ,
    Matrix.trace (frobMatIter (rc_gt p) p M r (teichLift p (s : FqSubfield p 1 r).1)
      (norm_teichLift_le_one _)) = -CAt p r a b s (dworkTheta p 1) dworkTheta_one_pow_p

end Dwork.Birch
