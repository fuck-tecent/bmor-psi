import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.DirectFrob
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Family
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchMoment
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.TwoChainPurity

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.DirectTrace.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/- Adapted from the community formalization Deligne1977HyperKloostermanKl3PrimeBound,
   based on Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DworkFrobeniusTrace.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

/-! The even powers of the trace of a rank-six family, summed over twists. -/

noncomputable section

namespace Dwork.Birch
open scoped BigOperators Matrix

namespace Direct
variable {p : ℕ} [Fact p.Prime]

private lemma frobMatIter_tensorMatrixProd_reindex {N n M q : ℕ} {R : PosReal} (hR : 1 < R.1)
    (eIdx : (Fin M → Fin n) ≃ Fin N)
    (A : Fin M → Matrix (Fin n) (Fin n) (TateDisk p R)) (r : ℕ) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    frobMatIter hR q ((tensorMatrixProd A).reindex eIdx eIdx) r z hz =
      (tensorMatrixProd (fun i => frobMatIter hR q (A i) r z hz)).reindex eIdx eIdx := by
  induction r with
  | zero =>
    simp only [frobMatIter_zero, tensorMatrixProd_one]
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  | succ r ih =>
    rw [frobMatIter_succ, ih]
    simp_rw [frobMatIter_succ]
    have hreidx_mul : ∀ X Y : Matrix (Fin M → Fin n) (Fin M → Fin n) ℂ_[p],
        (X * Y).reindex eIdx eIdx = X.reindex eIdx eIdx * Y.reindex eIdx eIdx := fun X Y => by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      exact (Equiv.sum_comp eIdx.symm (fun k => X (eIdx.symm i) k * Y k (eIdx.symm j))).symm
    rw [← tensorMatrixProd_mul, hreidx_mul]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      tensorMatrixProd_apply, map_prod]

variable {k N : ℕ} (e : (Fin (2 * k) → Fin 6) ≃ Fin N)

def powerM {a b : (ZMod p)ˣ} (H : Family p a b) :
    Matrix (Fin N) (Fin N) (TateDisk p (rc p)) :=
  (tensorMatrixProd (fun _ : Fin (2 * k) => H.M)).reindex e e

def powerG {a b : (ZMod p)ˣ} (H : Family p a b) :
    Matrix (Fin N) (Fin N) (TateDisk p (rb p)) :=
  (tensorMatrixSum (fun _ : Fin (2 * k) => H.G)).reindex e e

theorem compatible_power {a b : (ZMod p)ˣ} (H : Family p a b) :
    Compatible (rc_gt p) p (Fact.out : p.Prime).two_le (powerM e H) (powerG e H) :=
  tensorMatrixProd_reindex_ode p (Fact.out : p.Prime).two_le (rc p) (rc_gt p) e
    (fun _ => H.G) (fun _ => H.M) (fun _ => H.hode)

theorem pure_power (hk : 1 ≤ k) {a b : (ZMod p)ˣ} (H : Family p a b) :
    PureAt (rc_gt p) p (Fact.out : p.Prime).two_le ((p:ℂ_[p]) ^ (5*k))
      (powerM e H) (powerG e H) := by
  intro v hv hD μ hμ
  exact eigenvalue_eq_of_dwork_tensor_frob hk p (Fact.out : p.Prime).two_le (rc p)
    (rc_gt p) e (fun _ => H.G) (fun _ => H.M) (fun _ => H.hG0)
    (fun _ => H.hM0_lower) (fun _ => H.hM0_diag) (fun _ => H.hode) (fun _ => H.hss)
    v hv hD hμ

theorem trace_power {a b : (ZMod p)ˣ} (H : Family p a b) {r : ℕ} (hr : 1 ≤ r)
    (s : (FqSubfield p 1 r)ˣ) :
    Matrix.trace (frobMatIter (rc_gt p) p (powerM e H) r (teichLift p (s : FqSubfield p 1 r).1)
      (norm_teichLift_le_one _)) =
      CAt p r a b s (dworkTheta p 1) dworkTheta_one_pow_p ^ (2 * k) := by
  have ht : ∀ X : Matrix (Fin (2*k) → Fin 6) (Fin (2*k) → Fin 6) ℂ_[p],
      Matrix.trace (X.reindex e e) = Matrix.trace X :=
    fun X => e.symm.sum_comp (fun u => X u u)
  unfold powerM
  rw [frobMatIter_tensorMatrixProd_reindex, ht, trace_tensorMatrixProd]
  simp only [H.htrace r hr s, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [pow_mul, pow_mul, neg_sq]

theorem trace_sum (a b : (ZMod p)ˣ) (H : ∀ a b : (ZMod p)ˣ, Family p a b)
    {L : ℕ} (E : Fin N × (ZMod p)ˣ ≃ Fin L)
    {r : ℕ} (hr : 1 ≤ r) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ r - 1)) :
    (MM p a b k r : ℂ_[p]) = ∑ t : Fin (p ^ r - 1), Matrix.trace
      (frobMatIter (rc_gt p) p
        (blocks E (fun c => powerM e (H (c^2 * a) (c^2 * b)))) r (ζ ^ t.1)
          (norm_pow_le_one_of_isPrimitiveRoot
            (one_le_pow_sub_one (Fact.out : p.Prime).two_le hr) hζ t.1)) := by
  have hz : IsPrimitiveRoot ζ (p ^ (1*r) - 1) := by simpa only [one_mul] using hζ
  obtain ⟨eU, heU⟩ := exists_teichLift_units_equiv (p := p) (d := 1) le_rfl hr hz
  let eFin : (FqSubfield p 1 r)ˣ ≃ Fin (p ^ r - 1) := eU.trans (finCongr (by rw [one_mul]))
  have heFin (s : (FqSubfield p 1 r)ˣ) :
      ζ ^ (eFin s).1 = teichLift p (s : FqSubfield p 1 r).1 := by
    simp only [eFin, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    exact (heU s).symm
  rw [← sum_CAt_pow_eq_MM (ω := dworkTheta p 1) dworkTheta_one_pow_p
    dworkTheta_one_ne_one hr, Finset.sum_comm, ← eFin.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [iter_blocks, trace_blocks]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← trace_power e (H (c^2 * a) (c^2 * b)) hr s]
  congr 2
  exact (heFin s).symm

end Direct
end Dwork.Birch
