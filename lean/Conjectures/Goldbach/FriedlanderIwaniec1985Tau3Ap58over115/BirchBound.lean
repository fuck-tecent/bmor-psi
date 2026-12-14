import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.SixConnection
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.SixIter
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PairConnection
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.JGrade
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.SixReduction
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.Radius
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.BirchMomentBound
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.BirchUpper

/-!
A uniform estimate for the cubic correlation.

The image of the tensor residue has rank six. Its complementary quotient has
constant Frobenius with graded eigenvalues 1, p and p². Removing this part of
the trace gives exactly the centered character sum used in the moments.
-/
noncomputable section
namespace Dwork.Birch
open Split

variable {p : ℕ} [Fact p.Prime] (hp : 101 < p)

private lemma grade_pairZero : Graded wt9 (p : ℂ_[p]) (pairZero p hp) := by
  apply Graded.pair
  intro i j hij
  by_cases h : i = j
  · subst i
    rw [ite_eq_left rfl, Matrix.map_apply, KMat_evalZero_diag]
  rw [ite_eq_right h, Matrix.map_apply, KMat_evalZero_eq_zero_of_lt p hp]
  exact lt_of_le_of_ne (show i ≤ j from hij) h

private lemma pairZero_comm :
    pairZero p hp * N9 = (p : ℂ_[p]) • (N9 * pairZero p hp) := by
  have h := pairCoeff_step p hp (a := 1) (b := 1) (one_pow _) (one_pow _) 1
    (norm_one.le) 0
  have he : Iter.atS (pairCoeff p hp 1 1) 1 norm_one.le 0 = pairZero p hp := by
    rw [Iter.atS, pairCoeff_zero]
    ext i j
    exact AlgHom.commutes (TateDisk.eval (1 : ℂ_[p]) (norm_one.le.trans (rc_gt p).le)) _
  simpa only [he, ite_eq_right (lt_irrefl (0 : ℕ)),
    ite_eq_right (not_le.mpr (Fact.out : p.Prime).pos), Nat.cast_zero, zero_smul, add_zero] using h

private lemma grade_quotient {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    Graded wt6 (p : ℂ_[p]) ((cut6 (A9 p hp a b)).map TateDisk.evalZero) ∧
      quotient * A9 p hp a b =
        (cut3 (pairZero p hp)).map (algebraMap ℂ_[p] (TateDisk p (rc p))) * quotient := by
  have hg := JDisk.graded_and_quotient a b (A := A9 p hp a b)
    (pairCoeff_zero p hp a b) (fun n => ⟨_, pairCoeff_evalZero p hp a b n⟩)
    (grade_pairZero hp) (fun i j => (summable_A9Term p hp ha hb i j).hasSum)
  constructor
  · rw [show (cut6 (A9 p hp a b)).map TateDisk.evalZero =
      cut6 ((A9 p hp a b).map TateDisk.evalZero) from
        cut6_map TateDisk.evalZero.toRingHom _]
    exact hg.1.cut6_grade
  rw [hg.2]
  have hq := cut3_quotient (quotient_zero_of_comm (pairZero_comm hp))
  have h := congrArg (fun M => M.map (algebraMap ℂ_[p] (TateDisk p (rc p)))) hq.symm
  simpa only [Matrix.map_mul, quotient_map] using h

private def lift (a : (ZMod p)ˣ) : ℂ_[p] :=
  teichLift p (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (a : ZMod p))

private lemma centered_trace (a b : (ZMod p)ˣ) {r : ℕ} (hr : 1 ≤ r)
    (s : (FqSubfield p 1 r)ˣ) :
    Matrix.trace (frobMatIter (rc_gt p) p (cut6 (A9 p hp (lift a) (lift b)))
      r (teichLift p (s : FqSubfield p 1 r).1) (norm_teichLift_le_one _)) =
        -CAt p r a b s (dworkTheta p 1) dworkTheta_one_pow_p := by
  have ha : ‖lift a‖ = 1 := (pair_teich_props p hr a).1
  have hb : ‖lift b‖ = 1 := (pair_teich_props p hr b).1
  have h := trace_AIter9 (grade_quotient hp ha hb).2 (grade_pairZero hp).cut3_grade
    r (teichLift p (s : FqSubfield p 1 r).1) (norm_teichLift_le_one _)
  have h' := h.symm.trans (A9_trace p hp hr a b s)
  rw [CAt, C, card_fqSubfield p 1 r le_rfl hr, one_mul, Nat.cast_pow]
  rw [BAt] at h'
  exact (eq_sub_of_add_eq h').trans (by ring)

def family (a b : (ZMod p)ˣ) : Family p a b := by
  have ha : ‖lift a‖ = 1 ∧ lift a ^ p = lift a := pair_teich_props p (r:=1) le_rfl a
  have hb : ‖lift b‖ = 1 ∧ lift b ^ p = lift b := pair_teich_props p (r:=1) le_rfl b
  obtain ⟨hg, hq⟩ := grade_quotient hp ha.1 hb.1
  have hode := ode_cut6 (xVar (rb p) (lift a)) (yVar (rb p) (lift b)) _
    (quotient_zero hq) (A9_ode p hp ha.1 hb.1 ha.2 hb.2)
  exact {
    G := G6 (xVar (rb p) (lift a)) (yVar (rb p) (lift b))
    M := cut6 (A9 p hp (lift a) (lift b))
    hG0 := origin _ _
    hM0_lower := fun _ _ hne hw => hg.zero hne hw
    hM0_diag := fun i => hg.diag i
    hode := hode
    hss := semisimple_of_no_stable (n := 6) (by decide) (rc_gt p) _ _
      (hg.det_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hode
      (noStable_G6 hp ha.1 hb.1)
    htrace := fun _ hr => centered_trace hp a b hr }

/-- Uniform square-root cancellation in the twisted product of two cubic sums. -/
theorem norm_B_bound (p : ℕ) [Fact p.Prime] (a b : (ZMod p)ˣ) :
    ‖B ZMod.stdAddChar a b‖ ≤ (10^8 : ℝ) * (p : ℝ) ^ (5/2 : ℝ) :=
  norm_B_of_centered a b (fun h =>
    norm_centered_of_moments a b (family h a b) (fun k hk => moment_bound a b k hk (family h)))

end Dwork.Birch
