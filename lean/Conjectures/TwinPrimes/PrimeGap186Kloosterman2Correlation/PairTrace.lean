import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.PairFrob
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.PairTeich
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.JApply

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PairTrace.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# Trace of the quotient Frobenius at Teichmüller points
-/

noncomputable section
namespace Dwork.Birch
open Filter Topology
open scoped Matrix.Norms.Elementwise

theorem Pair.continuous_contract {R S : Type*} [NormedAddCommGroup R]
    [NormedAddCommGroup S] {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S]
    (f : F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) : Continuous (f : R → S) := by
  refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
  rw [dist_eq_norm, ← map_sub]
  rw [dist_eq_norm] at hy
  exact (hf _).trans_lt hy

variable (p : ℕ) [Fact p.Prime] (hp : 64 < p)

theorem A9Term_eval (a b z : ℂ_[p]) (hz : ‖z‖ ≤ 1) (k : ℕ) :
    (A9Term p hp a b k).map (TateDisk.eval z (hz.trans (rc_gt p).le)) =
      JDisk.C N9 ((dworkGamma p)⁻¹ • J9 (dworkGamma p ^ 2 * a * (z ^ p) ^ 3)
        (dworkGamma p ^ 2 * b * (z ^ p))) k * Iter.T (pairCoeff p hp a b) z hz 1 k 0 := by
  rw [A9Term, Matrix.map_mul, Iter.T_one, ite_eq_left (Nat.zero_le _), Nat.sub_zero,
    ← JDisk.C9_eval a b (z ^ p) ((Iter.norm_pow_le z hz _).trans (rb_gt p).le)]
  congr 1
  apply Matrix.ext
  intro i j
  exact Iter.eval_frob p (Fact.out : p.Prime).pos z (hz.trans (rc_gt p).le)
    (JDisk.C9 a b k i j)

theorem A9_eval {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    (A9 p hp a b).map (TateDisk.eval z (hz.trans (rc_gt p).le)) =
      JDisk.U N9 ((dworkGamma p)⁻¹ • J9 (dworkGamma p ^ 2 * a * (z ^ p) ^ 3)
        (dworkGamma p ^ 2 * b * (z ^ p))) (Iter.T (pairCoeff p hp a b) z hz 1) 0 := by
  let e := TateDisk.eval z (p := p) (hz.trans (rc_gt p).le)
  have hs : HasSum (fun k => (A9Term p hp a b k).map e) ((A9 p hp a b).map e) := by
    refine Pair.hasSum_entry.mpr fun i j => ?_
    exact (summable_A9Term p hp ha hb i j).hasSum.map e
      (Pair.continuous_contract _ (TateDisk.norm_eval_le _ _))
  unfold JDisk.U
  exact hs.tsum_eq.symm.trans (tsum_congr (A9Term_eval p hp a b z hz))

theorem A9_trace {r : ℕ} (hr : 1 ≤ r)
    (a b : (ZMod p)ˣ) (s : (FqSubfield p 1 r)ˣ) :
    Matrix.trace (AIter9 (A9 p hp (teichLift p (zmodUnitInFq p 1 r a : FqSubfield p 1 r).1)
                                      (teichLift p (zmodUnitInFq p 1 r b : FqSubfield p 1 r).1))
         r (teichLift p (s : FqSubfield p 1 r).1) (norm_teichLift_le_one _)) =
      -BAt p r a b s (dworkTheta p 1) dworkTheta_one_pow_p := by
  obtain ⟨ha, hpa⟩ := pair_teich_props p hr a
  obtain ⟨hb, hpb⟩ := pair_teich_props p hr b
  exact (JDisk.U_iter_trace hp ha hb (pairCoeff_step p hp hpa hpb)
    (pairCoeff_bound p hp ha hb) (A9_eval p hp ha hb) hr s).trans
      (congrArg Neg.neg (pair_eval_teich p hp hr a b s))

end Dwork.Birch
