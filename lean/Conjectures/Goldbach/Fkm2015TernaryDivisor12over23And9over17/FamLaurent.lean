import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Laurent
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.DirectFrob
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.TensorDiffPurity
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.TeichmullerLift

/-!
A common trace family for the two three-variable Laurent sums.
Adapted from FriedlanderIwaniec1985Tau3Ap58over115/Family.lean (Apache-2.0).
Tensor purity is supplied after checking the connection for each rank.
-/

noncomputable section
namespace Dwork.FKM

structure Family (p n r s : ℕ) [Fact p.Prime] {R : PosReal} (hR : 1 < R.1)
    (a b c : ZMod p) where
  G : Matrix (Fin n) (Fin n) (TateDisk p (R.pow p))
  M : Matrix (Fin n) (Fin n) (TateDisk p R)
  hode : Birch.Direct.Compatible hR p (Fact.out : p.Prime).two_le M G
  hpure : ∀ k : ℕ, 1 ≤ k → ∀ (N : ℕ) (e : (Fin (2*k) → Fin n) ≃ Fin N),
    Birch.Direct.PureAt hR p (Fact.out : p.Prime).two_le ((p : ℂ_[p]) ^ (3*k))
      ((tensorMatrixProd (fun _ : Fin (2*k) => M)).reindex e e)
      ((tensorMatrixSum (fun _ : Fin (2*k) => G)).reindex e e)
  htrace : ∀ m : ℕ, 1 ≤ m → ∀ t : (FqSubfield p 1 m)ˣ,
    Matrix.trace (frobMatIter hR p M m (teichLift p (t : FqSubfield p 1 m).1)
      (norm_teichLift_le_one _)) = -SAt p m r s a b c t (dworkTheta p 1) dworkTheta_one_pow_p

end Dwork.FKM
