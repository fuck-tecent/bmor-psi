import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.FamLaurent
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.LaurentZeta
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.DirectGrowth

/-!
The sum of the even powers over the conjugate characters is the trace
of a block diagonal operator on tensor powers. Its growth follows from
the rationality estimate with weight 3k. This argument is common to
both ranks and both choices of exponents.

Adapted from FriedlanderIwaniec1985Tau3Ap58over115/DirectTrace.lean and
BirchMomentBound.lean (Apache-2.0). The tensor calculation in DirectTrace
comes from the community formalization Deligne1977HyperKloostermanKl3PrimeBound,
based on Google DeepMind formal-papers under Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DworkFrobeniusTrace.lean
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace Dwork.FKM.LaurentMoment
open scoped BigOperators Matrix
open Birch.Direct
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

variable {R : PosReal} {hR : 1 < R.1} {n r s k N : ℕ} (e : (Fin (2*k) → Fin n) ≃ Fin N)

private def powerM {a b c : ZMod p} (H : Family p n r s hR a b c) :
    Matrix (Fin N) (Fin N) (TateDisk p R) :=
  (tensorMatrixProd (fun _ : Fin (2*k) => H.M)).reindex e e

private def powerG {a b c : ZMod p} (H : Family p n r s hR a b c) :
    Matrix (Fin N) (Fin N) (TateDisk p (R.pow p)) :=
  (tensorMatrixSum (fun _ : Fin (2*k) => H.G)).reindex e e

private theorem compatible_power {a b c : ZMod p} (H : Family p n r s hR a b c) :
    Compatible hR p (Fact.out : p.Prime).two_le (powerM e H) (powerG e H) :=
  tensorMatrixProd_reindex_ode p (Fact.out : p.Prime).two_le R hR e
    (fun _ => H.G) (fun _ => H.M) (fun _ => H.hode)

private theorem trace_power {a b c : ZMod p} (H : Family p n r s hR a b c) {m : ℕ}
    (hm : 1 ≤ m) (t : (FqSubfield p 1 m)ˣ) :
    Matrix.trace (frobMatIter hR p (powerM e H) m (teichLift p (t : FqSubfield p 1 m).1)
      (norm_teichLift_le_one _)) =
      SAt p m r s a b c t (dworkTheta p 1) dworkTheta_one_pow_p ^ (2*k) := by
  have ht : ∀ X : Matrix (Fin (2*k) → Fin n) (Fin (2*k) → Fin n) ℂ_[p],
      Matrix.trace (X.reindex e e) = Matrix.trace X :=
    fun X => e.symm.sum_comp (fun u => X u u)
  unfold powerM
  rw [frobMatIter_tensorMatrixProd_reindex, ht, trace_tensorMatrixProd]
  simp only [H.htrace m hm t, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [pow_mul, pow_mul, neg_sq]

private theorem trace_sum (a b c : ZMod p)
    (H : ∀ h : (ZMod p)ˣ, Family p n r s hR
      ((h : ZMod p)^2 * a) ((h : ZMod p)^2 * b) ((h : ZMod p)^4 * c))
    {L : ℕ} (E : Fin N × (ZMod p)ˣ ≃ Fin L)
    {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ m - 1)) :
    (MM p r s a b c k m : ℂ_[p]) = ∑ z : Fin (p ^ m - 1), Matrix.trace
      (frobMatIter hR p (blocks E (fun h => powerM e (H h))) m (ζ ^ z.1)
        (norm_pow_le_one_of_isPrimitiveRoot
          (one_le_pow_sub_one (Fact.out : p.Prime).two_le hm) hζ z.1)) := by
  have hz : IsPrimitiveRoot ζ (p ^ (1*m) - 1) := by simpa only [one_mul] using hζ
  obtain ⟨eU, heU⟩ := exists_teichLift_units_equiv (p := p) (d := 1) le_rfl hm hz
  let eFin : (FqSubfield p 1 m)ˣ ≃ Fin (p ^ m - 1) := eU.trans (finCongr (by rw [one_mul]))
  have heFin (t : (FqSubfield p 1 m)ˣ) :
      ζ ^ (eFin t).1 = teichLift p (t : FqSubfield p 1 m).1 := by
    simp only [eFin, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    exact (heU t).symm
  rw [← sum_SAt_pow_eq_MM (ω := dworkTheta p 1) dworkTheta_one_pow_p
    dworkTheta_one_ne_one hm, Finset.sum_comm, ← eFin.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [iter_blocks, trace_blocks]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← trace_power e (H h) hm t]
  congr 2
  exact (heFin t).symm

theorem moment_bound (a b c : ZMod p)
    (H : ∀ h : (ZMod p)ˣ, Family p n r s hR
      ((h : ZMod p)^2 * a) ((h : ZMod p)^2 * b) ((h : ZMod p)^4 * c))
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ m : ℕ, 1 ≤ m →
      (MM p r s a b c k m : ℝ) ≤ C * ((m + 1 : ℝ) ^ (d + 1)) * ((p : ℝ) ^ (3*k + 1)) ^ m := by
  let N := n ^ (2*k)
  let e : (Fin (2*k) → Fin n) ≃ Fin N := Fintype.equivFinOfCardEq (by simp [N])
  let E := Fintype.equivFin (Fin N × (ZMod p)ˣ)
  let M := fun h : (ZMod p)ˣ => powerM e (H h)
  let G := fun h : (ZMod p)ˣ => powerG e (H h)
  have hp := (Fact.out : p.Prime).two_le
  have hc := compatible_blocks E hR p hp M G (fun h => compatible_power e (H h))
  have hpure := pure_blocks E hR p hp ((p:ℂ_[p]) ^ (3*k)) M G
    (fun h => (H h).hpure k hk N e)
  exact growth (3*k) hR (blocks E M) (blocks E G) hc hpure (MM p r s a b c k)
    (momentZetaCoeff p r s a b c k) (momentZetaSeries p r s a b c k)
    (fun _ hm _ hζ => trace_sum e a b c H E hm hζ)
    (constantCoeff_momentZetaSeries p r s a b c k)
    (X_mul_derivative_momentZetaSeries p r s a b c k)
    (coeff_momentZetaSeries_eq_intCast p r s a b c k) (abs_momentZetaCoeff_le p r s a b c k)
    (fun _ hm => moment_div_le_momentZetaCoeff hm) (MM_nonneg p r s a b c k)

end Dwork.FKM.LaurentMoment
