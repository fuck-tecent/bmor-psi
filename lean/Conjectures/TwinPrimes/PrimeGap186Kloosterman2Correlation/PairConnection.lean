import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.PairBoundary
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.PairTrace

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PairConnection.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# Frobenius equation on the quotient
We take the limit of the finite telescoping equations. The boundary
estimate uses the two radii and the coefficient decay of the original product.
-/

noncomputable section
namespace Dwork.Birch
open Filter Topology
open scoped Matrix.Norms.Elementwise

variable (p : ℕ) [Fact p.Prime] (hp : 64 < p)

theorem A9_matrix_ode {a b : ℂ_[p]}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ha' : a ^ p = a) (hb' : b ^ p = b) :
    let G := G9 (xVar (rb p) a) (yVar (rb p) b)
    (A9 p hp a b).map TateDisk.D + p • (G.map (Pair.fp p) * A9 p hp a b) =
      A9 p hp a b * G.map (Pair.rp p) := by
  let G := G9 (xVar (rb p) a) (yVar (rb p) b)
  have h := hasSum_A9Term p hp ha hb
  have hD : HasSum (fun k => (A9Term p hp a b k).map TateDisk.D)
      ((A9 p hp a b).map TateDisk.D) := by
    refine Pair.hasSum_entry.mpr fun i j => ?_
    exact (Pair.hasSum_entry.mp h i j).map TateDisk.D
      (Pair.continuous_contract _ TateDisk.norm_D_le)
  have hsum := (hD.add ((h.mul_left (G.map (Pair.fp p))).const_smul p)).sub
    (h.mul_right (G.map (Pair.rp p)))
  have ht := hsum.tendsto_sum_nat
  have htel (n : ℕ) :
      ∑ k ∈ Finset.range n, ((A9Term p hp a b k).map TateDisk.D +
        p • (G.map (Pair.fp p) * A9Term p hp a b k) -
        A9Term p hp a b k * G.map (Pair.rp p)) = Pair.boundary p hp a b n := by
    refine (Finset.sum_congr rfl fun k _ => Pair.term_difference p hp ha' hb' k).trans ?_
    rw [Finset.sum_range_sub, Pair.boundary_zero, sub_zero]
  simp only [htel] at ht
  exact sub_eq_zero.mp (tendsto_nhds_unique ht (Pair.boundary_tends p hp ha hb))

theorem A9_ode {a b : ℂ_[p]}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ha' : a ^ p = a) (hb' : b ^ p = b)
    (i j : I9) :
    let G := G9 (xVar (rb p) a) (yVar (rb p) b)
    TateDisk.D (A9 p hp a b i j) +
        (p : ℂ_[p]) • ∑ k, TateDisk.frob p (Fact.out : p.Prime).pos (G i k) * A9 p hp a b k j =
      ∑ k, A9 p hp a b i k *
        TateDisk.restrict (PosReal.le_pow (rc_gt p).le (Fact.out : p.Prime).one_le) (G k j) := by
  have h := congrArg (fun M : Matrix I9 I9 (TateDisk p (rc p)) => M i j)
    (A9_matrix_ode p hp ha hb ha' hb')
  dsimp only
  rw [Nat.cast_smul_eq_nsmul]
  exact h

end Dwork.Birch
