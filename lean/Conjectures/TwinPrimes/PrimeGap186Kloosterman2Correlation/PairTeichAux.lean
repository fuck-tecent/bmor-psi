import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.PairData
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.IterTrace
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.AHTheta
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchDefs

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PairTeichAux.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Evaluation of the two pulled-back factors and of their common scalar twist. -/

noncomputable section
namespace Dwork.Birch
open scoped Kronecker Matrix.Norms.Elementwise

theorem pair_teich_props (p : ℕ) [Fact p.Prime] {r : ℕ} (_hr : 1 ≤ r) (a : (ZMod p)ˣ) :
    let α := teichLift p (zmodUnitInFq p 1 r a : FqSubfield p 1 r).1
    ‖α‖ = 1 ∧ α ^ p = α := by
  dsimp only
  rw [zmodUnitInFq_coe, ← teichLift_pow, ← map_pow, ZMod.pow_card]
  exact ⟨norm_teichLift_eq_one (fun h => a.ne_zero
    ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
      (h.trans (map_zero _).symm))), rfl⟩

namespace Pair
variable {p : ℕ} [Fact p.Prime]

private lemma eval_scaled_eq {ρ : PosReal} (s : ℂ_[p]) (hs : ‖s‖ ≤ (rc p).1)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ (rd p).1) (f : TateDisk p ρ) (u : TateDisk p (rc p))
    (hf : Decays (rd p) (scaled u f)) {x : ℂ_[p]} (hx : ‖x‖ ≤ ρ.1)
    (he : TateDisk.eval s hs u * z = x) :
    TateDisk.eval z hz (specialization s hs (scaled u f) hf) =
      TateDisk.eval x hx f := by
  subst x
  exact eval_scaled _ _ _ _ _ _ _ _

variable (θ : TateDisk p (rd p)) (K : Matrix (Fin 3) (Fin 3) (TateDisk p (rk p)))
    {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)

private lemma diskM_apply (s : ℂ_[p]) (hs : ‖s‖ ≤ 1) (i j : I9) :
    Iter.diskM (bound θ K ha hb) s hs i j =
      specialization s (hs.trans (rc_gt p).le) _ (series_decays θ K ha hb i j) := by
  apply TateDisk.ext
  intro n
  rw [Iter.coeff_diskM]
  rfl

include ha hb in
private lemma evalM_pull (s z : ℂ_[p]) (hs : ‖s‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    {x y : ℂ_[p]} (hx : ‖x‖ ≤ (rk p).1) (hy : ‖y‖ ≤ (rk p).1)
    (hex : a * s ^ 3 * z = x) (hey : b * s * z = y) :
    Iter.evalM (m θ K a b) s hs z =
      TateDisk.eval z (hz.trans (rd_gt p).le) θ •
        (K.map (TateDisk.eval x hx) ⊗ₖ K.map (TateDisk.eval y hy)) := by
  ext i j
  rw [← Iter.eval_diskM (bound θ K ha hb) _ _ _ hz, diskM_apply θ K ha hb]
  let hθ := scaled_theta θ
  let h₁ := scaled_left ha (K i.1 j.1)
  let h₂ := scaled_right hb (K i.2 j.2)
  let hrc := hs.trans (rc_gt p).le
  let hrd := hz.trans (rd_gt p).le
  change TateDisk.eval z hrd (specialization s hrc _ (hθ.mul (h₁.mul h₂))) =
      TateDisk.eval z hrd θ * (TateDisk.eval x hx (K i.1 j.1) * TateDisk.eval y hy (K i.2 j.2))
  rw [specialization_mul s hrc hθ (h₁.mul h₂), specialization_mul s hrc h₁ h₂,
    map_mul, map_mul, eval_scaled_eq s hrc z hrd θ 1 hθ hrd (by simp),
    eval_scaled_eq s hrc z hrd _ _ h₁ hx (by simpa [smul_eq_mul] using hex),
    eval_scaled_eq s hrc z hrd _ _ h₂ hy (by simpa [smul_eq_mul] using hey)]

private lemma fixed_pow {x : ℂ_[p]} (h : x ^ p = x) (r : ℕ) : x ^ (p ^ r) = x := by
  induction r with
  | zero => rw [pow_zero, pow_one]
  | succ r ih => rw [pow_succ, pow_mul, ih, h]

include ha hb in
theorem evalH_pull (ha' : a ^ p = a) (hb' : b ^ p = b)
    (s z : ℂ_[p]) (hs : ‖s‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    {x y : ℂ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hex : a * s ^ 3 * z = x) (hey : b * s * z = y) (r : ℕ) :
    Iter.evalH (m θ K a b) s hs r z =
      (∏ i ∈ Finset.range r, TateDisk.eval (z ^ (p ^ i))
        ((Iter.norm_pow_le z hz _).trans (rd_gt p).le) θ) •
        (frobMatIter (rk_gt p) p K r x hx ⊗ₖ frobMatIter (rk_gt p) p K r y hy) := by
  induction r with
  | zero =>
    simp only [Iter.evalH_zero, frobMatIter_zero, Finset.range_zero, Finset.prod_empty,
      Matrix.one_kronecker_one, one_smul]
  | succ r ih =>
    have hx' : ‖x ^ (p ^ r)‖ ≤ (rk p).1 := (Iter.norm_pow_le x hx _).trans (rk_gt p).le
    have hy' : ‖y ^ (p ^ r)‖ ≤ (rk p).1 := (Iter.norm_pow_le y hy _).trans (rk_gt p).le
    have h₁ : a * (s ^ (p ^ r)) ^ 3 * (z ^ (p ^ r)) = x ^ (p ^ r) := by
      rw [← hex, mul_pow, mul_pow, fixed_pow ha', ← pow_mul, ← pow_mul, Nat.mul_comm 3]
    have h₂ : b * (s ^ (p ^ r)) * (z ^ (p ^ r)) = y ^ (p ^ r) := by
      rw [← hey, mul_pow, mul_pow, fixed_pow hb']
    rw [Iter.evalH_succ, ih, frobMatIter_succ, frobMatIter_succ,
      evalM_pull θ K ha hb _ _ (Iter.norm_pow_le s hs _) (Iter.norm_pow_le z hz _) hx' hy' h₁ h₂,
      Finset.prod_range_succ, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (TateDisk.eval _ _ θ),
      Matrix.mul_kronecker_mul]

end Pair

/-- The ordered product of the rank-nine coefficient matrix gives the twisted
pair of complete sums once the rank-three trace has been identified. -/
theorem pair_eval_teich_of_trace (p : ℕ) [Fact p.Prime] (hp : 64 < p) {r : ℕ} (hr : 1 ≤ r)
    (K : Matrix (Fin 3) (Fin 3) (TateDisk p (rk p)))
    (hK : ∀ v : (FqSubfield p 1 r)ˣ,
      Matrix.trace (frobMatIter (rk_gt p) p K r
        (teichLift p (v : FqSubfield p 1 r).1) (norm_teichLift_le_one _)) =
        AddChar.hyperKloostermanSum
          (canonicalAddChar p 1 r (dworkTheta p 1) dworkTheta_one_pow_p) 3 v)
    (a b : (ZMod p)ˣ) (s : (FqSubfield p 1 r)ˣ) :
    let α := teichLift p (zmodUnitInFq p 1 r a : FqSubfield p 1 r).1
    let β := teichLift p (zmodUnitInFq p 1 r b : FqSubfield p 1 r).1
    (∑ j : (FqSubfield p 1 r)ˣ, Matrix.trace
      (Iter.evalH (Pair.m (AH.theta p hp) K α β)
         (teichLift p (s : FqSubfield p 1 r).1) (norm_teichLift_le_one _) r
         (teichLift p (j : FqSubfield p 1 r).1))) =
      BAt p r a b s (dworkTheta p 1) dworkTheta_one_pow_p := by
  obtain ⟨ha, ha'⟩ := pair_teich_props p hr a
  obtain ⟨hb, hb'⟩ := pair_teich_props p hr b
  let lift := fun u : (FqSubfield p 1 r)ˣ => teichLift p (u : FqSubfield p 1 r).1
  change (∑ j : (FqSubfield p 1 r)ˣ, _) = _
  unfold BAt B
  refine Finset.sum_congr rfl fun j _ => ?_
  let x := zmodUnitInFq p 1 r a * s ^ 3 * j
  let y := zmodUnitInFq p 1 r b * s * j
  have hex : lift (zmodUnitInFq p 1 r a) * lift s ^ 3 * lift j = lift x := by
    simp only [lift, x, Units.val_mul, Units.val_pow_eq_pow_val, Subfield.coe_mul,
      teichLift_mul, ← teichLift_pow]
    rfl
  have hey : lift (zmodUnitInFq p 1 r b) * lift s * lift j = lift y := by
    simp only [lift, y, Units.val_mul, Subfield.coe_mul, teichLift_mul]
  rw [Pair.evalH_pull (AH.theta p hp) K ha hb ha' hb' _ _ _ (norm_teichLift_le_one (j : FqSubfield p 1 r).1)
      (norm_teichLift_le_one (x : FqSubfield p 1 r).1)
      (norm_teichLift_le_one (y : FqSubfield p 1 r).1) hex hey,
    Matrix.trace_smul, Matrix.trace_kronecker, hK x, hK y, smul_eq_mul,
    AH.prod_theta p hp hr (j : FqSubfield p 1 r), mul_assoc]

end Dwork.Birch
