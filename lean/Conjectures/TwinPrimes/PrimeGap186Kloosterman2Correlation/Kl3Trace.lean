import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Kl3Frobenius
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.Kl3Trace.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Along a closed Frobenius orbit the two endpoint changes of basis coincide.
The trace formula therefore survives the change of basis. -/

noncomputable section
namespace Dwork.Birch.Kl3
open scoped Matrix

variable {p : ℕ} [Fact p.Prime]

private lemma norm_pow_le_one (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) (k : ℕ) : ‖z ^ k‖ ≤ 1 := by
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg z) hz _).trans_eq (one_pow _)

private def evalH (h : Space p) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :=
  (H h).map (TateDisk.eval z ((hz.trans (rk_gt p).le).trans (kr_le_rad p)))

private lemma evalH_congr (h : Space p) {x y : ℂ_[p]} (he : x = y) (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) : evalH h x hx = evalH h y hy := by
  subst y
  rfl

private lemma restrict_eval {r s : PosReal} (hr : r.1 ≤ s.1) (M : Mat p s)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ r.1) :
    (M.map (TateDisk.restrict hr)).map (TateDisk.eval z hz) =
      M.map (TateDisk.eval z (hz.trans hr)) := by
  apply Matrix.ext
  intro i j
  rfl

private lemma pull_eval (h : Space p) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    (frobH h).map (TateDisk.eval z (hz.trans (rk_gt p).le)) =
      evalH h (z ^ p) (norm_pow_le_one z hz p) := by
  apply Matrix.ext
  intro i j
  exact eval_tateFrobRes p (Fact.out : p.Prime).pos (krPow_le_rad p) z
    (hz.trans (rk_gt p).le) (H h i j)

private lemma eval_step (h : Space p) (hs : ‖h - 1‖ < 1) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    evalH h (z ^ p) (norm_pow_le_one z hz p) * (mat h).map (TateDisk.eval z (hz.trans (rk_gt p).le)) =
      (dworkFrobMatrixQ p 2 1 1).map (TateDisk.eval z (hz.trans (one_lt_dworkRadiusQ p 2 1).le)) *
        evalH h z hz := by
  have he := congrArg (fun X => X.map (TateDisk.eval z (hz.trans (rk_gt p).le))) (intertwine h hs)
  have ho : (orig p).map (TateDisk.eval z (hz.trans (rk_gt p).le)) =
      (dworkFrobMatrixQ p 2 1 1).map (TateDisk.eval z (hz.trans (one_lt_dworkRadiusQ p 2 1).le)) :=
    restrict_eval (kr_le_orig p) (dworkFrobMatrixP p 2 1) z (hz.trans (rk_gt p).le)
  have hb : (baseH h).map (TateDisk.eval z (hz.trans (rk_gt p).le)) = evalH h z hz :=
    restrict_eval (kr_le_rad p) (H h) z (hz.trans (rk_gt p).le)
  simp only [Matrix.map_mul, pull_eval h z hz, ho, hb] at he
  exact he

private lemma eval_iter (h : Space p) (hs : ‖h - 1‖ < 1) (r : ℕ)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    evalH h (z ^ (p ^ r)) (norm_pow_le_one z hz _) *
      frobMatIter (rk_gt p) p (mat h) r z hz =
      frobMatIter (one_lt_dworkRadiusQ p 2 1) p (dworkFrobMatrixQ p 2 1 1) r z hz *
        evalH h z hz := by
  induction r with
  | zero =>
    rw [frobMatIter_zero, frobMatIter_zero, one_mul, mul_one]
    exact evalH_congr h (by rw [pow_zero, pow_one]) _ _
  | succ r ih =>
    have he : z ^ (p ^ (r + 1)) = (z ^ (p ^ r)) ^ p := by rw [pow_succ, pow_mul]
    have hz' := norm_pow_le_one z hz (p ^ r)
    rw [frobMatIter_succ, frobMatIter_succ, ← mul_assoc, evalH_congr h he _ (norm_pow_le_one _ hz' p),
      eval_step h hs _ hz', mul_assoc, ih, mul_assoc]

private lemma trace_conjugate {R : Type*} [CommRing R] {U B C : Matrix (Fin 3) (Fin 3) R}
    (hu : IsUnit U) (he : U * B = C * U) : Matrix.trace B = Matrix.trace C := by
  obtain ⟨u, rfl⟩ := hu
  calc
    _ = Matrix.trace (↑(u⁻¹) * (↑u * B)) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = _ := by rw [he, Matrix.trace_mul_comm, mul_assoc, Units.mul_inv, mul_one]

private lemma iter_trace (h : Space p) (hs : ‖h - 1‖ < 1) (r : ℕ)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) (he : z ^ (p ^ r) = z) :
    Matrix.trace (frobMatIter (rk_gt p) p (mat h) r z hz) =
      Matrix.trace (frobMatIter (one_lt_dworkRadiusQ p 2 1) p (dworkFrobMatrixQ p 2 1 1) r z hz) := by
  have hu : IsUnit (evalH h z hz) :=
    (H_unit h hs).map (TateDisk.eval z ((hz.trans (rk_gt p).le).trans (kr_le_rad p))).mapMatrix
  apply trace_conjugate hu
  exact (congrArg (fun X => X * _) (evalH_congr h he _ hz).symm).trans (eval_iter h hs r z hz)

theorem mat_trace (h : Space p) (hs : ‖h - 1‖ < 1) {r : ℕ} (hr : 1 ≤ r)
    (a : (FqSubfield p 1 r)ˣ) :
    Matrix.trace (frobMatIter (rk_gt p) p (mat h) r
      (teichLift p (a : FqSubfield p 1 r).1) (norm_teichLift_le_one _)) =
      AddChar.hyperKloostermanSum (canonicalAddChar p 1 r (dworkTheta p 1) dworkTheta_one_pow_p) 3 a := by
  have hf : (a : FqSubfield p 1 r).1 ^ (p ^ (1 * r)) = (a : FqSubfield p 1 r).1 :=
    (mem_fqSubfield_of_pos (le_refl 1) hr).mp (a : FqSubfield p 1 r).2
  rw [one_mul] at hf
  rw [iter_trace h hs r _ _ (teichLift_pow_eq_self hr hf)]
  have he := frobMatIter_dworkFrobMatrixQ_eq p 2 1 (le_refl 1) r hr
    (teichLift p (a : FqSubfield p 1 r).1) (norm_teichLift_le_one _)
  rw [pow_one] at he
  rw [he, trace_dworkFrobMatrixQ_eval_teichLift (by decide : 1 ≤ 2) 1 (le_refl 1) hr a,
    neg_sq, one_pow, one_mul]
  rfl

end Dwork.Birch.Kl3
