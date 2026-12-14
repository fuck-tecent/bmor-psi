import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.HorizontalFrob
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.OriginFrob
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.CurveAction
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TraceFrob
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositiveTower

/-!
# Frobenius on the two quotient connections

The horizontal matrix, its special fiber at zero and the trace formula use
the same normal form and the same polynomial family of operators. In the
six-dimensional case the unused parameter is one on the whole disk.
-/

noncomputable section
namespace Dwork.FKM
open Birch

variable {p : ℕ} [Fact p.Prime]

namespace Curve
variable {n : ℕ} {large : Bool} {A : Curve p large}
  {B : Fin n → W p} {C : Fin n → W p →L[ℂ_[p]] ℂ_[p]}
  {M : Matrix (Fin n) (Fin n) (TateDisk p (rc p))}
  (hp : 101 < p) (Q : Tower A.par)

private def basepoint (p : ℕ) [Fact p.Prime] : ParamPt p :=
  ⟨0, by simpa only [norm_zero] using (rb p).2.le⟩

private theorem fiber_zero
    (hev : ∀ (z : ℂ_[p]) (hz : ‖z‖ ≤ (rc p).1) (i j : Fin n),
      TateDisk.eval z hz (M i j) = C i (Q.P (next z hz) (A.op hp z hz (B j))))
    (i j : Fin n) : (M.map TateDisk.evalZero) i j =
      C i (Q.P (basepoint p) (Shift.T0 p hp large A.l (B j))) := by
  have hz : ‖(0:ℂ_[p])‖ ≤ (rc p).1 := (norm_zero).le.trans (rc p).2.le
  have hn : next 0 hz = basepoint p := Subtype.ext (zero_pow (by omega))
  have hop : A.op hp 0 hz = Shift.T0 p hp large A.l := by
    cases large
    · simp [op, par, point, r, s, Shift.T0, A.small rfl]
    · simp [op, par, point, r, s, Shift.T0]
  change TateDisk.eval 0 hz (M i j) = _
  rw [hev 0 hz, hn, hop]

private theorem iter_fixed {x : ℂ_[p]} (hx : x ^ p = x) (i : ℕ) :
    x ^ (p ^ i) = x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_mul, ih, hx]

private theorem fiber_trace (chart : Chart large B C)
    (hev : ∀ (z : ℂ_[p]) (hz : ‖z‖ ≤ (rc p).1) (i j : Fin n),
      TateDisk.eval z hz (M i j) = C i (Q.P (next z hz) (A.op hp z hz (B j))))
    {a b c : ZMod p} (ha : a ≠ 0) (hc : c ≠ 0) (hb : large = true ↔ b ≠ 0)
    (hA : A.a = teichA a) (hB : A.b = teichB large b) (hL : A.l = teichL large a b c)
    (m : ℕ) (hm : 1 ≤ m) (u : (FqSubfield p 1 m)ˣ) :
    Matrix.trace (frobMatIter (rc_gt p) p M m (teichLift p (u : FqSubfield p 1 m).1)
      (norm_teichLift_le_one _)) =
      -SAt p m (r large) (s large) a b c u (dworkTheta p 1) dworkTheta_one_pow_p := by
  let z := teichLift p (u : FqSubfield p 1 m).1
  have hz : ‖z‖ ≤ 1 := norm_teichLift_le_one _
  let t (i : ℕ) : ParamPt p := point (z^(p^i)) (Tr.eval_norm (rc_gt p) hz i)
  have hcycle : t m = t 0 := by
    apply Subtype.ext
    change z^(p^m) = z^(p^0)
    rw [pow_zero, pow_one]
    apply teichLift_pow_eq_self hm
    simpa only [one_mul] using (mem_fqSubfield_of_pos le_rfl hm).mp (u : FqSubfield p 1 m).2
  refine Tr.trace_frob_S hp hm (rc_gt p) Q t hcycle z hz M C B
    (fun i => chart.decomp (Q.step6 (t i)).toProj) chart.dual ?_ ha hc hb u rfl ?_ ?_ ?_
  · intro i j k
    have hn : next (z^(p^i)) (Tr.eval_norm (rc_gt p) hz i) = t (i+1) := by
      apply Subtype.ext
      change (z^(p^i))^p = z^(p^(i+1))
      rw [pow_succ, pow_mul]
    change TateDisk.eval (z^(p^i)) (Tr.eval_norm (rc_gt p) hz i) (M j k) = _
    rw [hev, hn]
    rfl
  · intro i
    change A.a * (z^(p^i))^(r large) = _
    rw [← hA, mul_pow, iter_fixed A.ha, ← pow_mul, ← pow_mul, mul_comm (p^i)]
  · intro i
    change A.b * (z^(p^i))^(if large then s large else 0) = _
    rw [← hB, mul_pow, iter_fixed A.hb, ← pow_mul, ← pow_mul, mul_comm (p^i)]
  · intro i
    change A.l * (z^(p^i))^(if large then 0 else s large) = _
    rw [← hL, mul_pow, iter_fixed A.hl, ← pow_mul, ← pow_mul, mul_comm (p^i)]

end Curve

/-- The rank-eight connection when neither of the two shifts degenerates. -/
theorem exists_frob8 (hp : 101 < p) {a b c : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hab : c ≠ a*b) :
    let A := teichA a
    let B := teichB true b
    let l := teichL true a b c
    ∃ M : Matrix (Fin 8) (Fin 8) (TateDisk p (rc p)),
      Direct.Compatible (rc_gt p) p (Fact.out : p.Prime).two_le M
        (G8 ((dworkGamma p ^ 2 * A) • TateDisk.T ^ 5)
          ((dworkGamma p ^ 2 * B) • TateDisk.T ^ 3) (algebraMap ℂ_[p] _ l)) ∧
      (M.map TateDisk.evalZero) 0 0 = 1 ∧
      (M.map TateDisk.evalZero) * X₁₈ l = (p:ℂ_[p]) • (X₁₈ l * M.map TateDisk.evalZero) ∧
      (M.map TateDisk.evalZero) * X₂₈ l = (p:ℂ_[p]) • (X₂₈ l * M.map TateDisk.evalZero) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ t : (FqSubfield p 1 m)ˣ,
        Matrix.trace (frobMatIter (rc_gt p) p M m (teichLift p (t : FqSubfield p 1 m).1)
          (norm_teichLift_le_one _)) = - SAt p m 5 3 a b c t (dworkTheta p 1) dworkTheta_one_pow_p := by
  have hbt : true = true ↔ b ≠ 0 := iff_of_true rfl hb
  let A := Curve.ofTeich ha hc hab hbt
  let Q := buildTower hp A.par
  have hl : A.l ≠ 1 := by
    intro h
    have h1 := A.big rfl
    rw [h, sub_self, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨M,hcomp,hev⟩ := Curve.exists_horizontal Q (chart8 hl) (A.action8 Q) hp
  have h0 := origin_frob8 hp Q (Curve.basepoint p) A.l
    (by simp [Curve.par, Curve.basepoint, r]) (by simp [Curve.par, Curve.basepoint, s])
    (by simp [Curve.par]) hl A.hl (M.map TateDisk.evalZero)
    (Curve.fiber_zero hp Q (B := basis8 p A.l) (C := coord8 p A.l) (M := M) hev)
  exact ⟨M,hcomp,h0.1,h0.2.1,h0.2.2,Curve.fiber_trace hp Q (chart8 hl)
    (M := M) hev ha hc hbt rfl rfl rfl⟩

/-- The rank-six connection when the second shift vanishes. -/
theorem exists_frob6 (hp : 101 < p) {a c : ZMod p} (ha : a ≠ 0) (hc : c ≠ 0) :
    let A := teichA a
    let l := teichL false a 0 c
    ∃ M : Matrix (Fin 6) (Fin 6) (TateDisk p (rc p)),
      Direct.Compatible (rc_gt p) p (Fact.out : p.Prime).two_le M
        (G6 (xVar (rb p) A) (yVar (rb p) l)) ∧
      (M.map TateDisk.evalZero) 0 0 = 1 ∧
      (M.map TateDisk.evalZero) * X₁₆ ℂ_[p] = (p:ℂ_[p]) • (X₁₆ ℂ_[p] * M.map TateDisk.evalZero) ∧
      (M.map TateDisk.evalZero) * X₂₆ ℂ_[p] = (p:ℂ_[p]) • (X₂₆ ℂ_[p] * M.map TateDisk.evalZero) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ t : (FqSubfield p 1 m)ˣ,
        Matrix.trace (frobMatIter (rc_gt p) p M m (teichLift p (t : FqSubfield p 1 m).1)
          (norm_teichLift_le_one _)) = - SAt p m 3 1 a 0 c t (dworkTheta p 1) dworkTheta_one_pow_p := by
  have hbf : false = true ↔ (0 : ZMod p) ≠ 0 := by simp
  let A := Curve.ofTeich ha hc (b := 0) (by simpa only [mul_zero] using hc) hbf
  let Q := buildTower hp A.par
  obtain ⟨M,hcomp,hev⟩ := Curve.exists_horizontal Q chart6 (A.action6 Q) hp
  have h0 := origin_frob6 hp Q (Curve.basepoint p) A.l
    (by simp [Curve.par, Curve.basepoint, r]) (by simp [Curve.par, A.small rfl])
    (by simp [Curve.par, Curve.basepoint, s]) (M.map TateDisk.evalZero)
    (Curve.fiber_zero hp Q (B := basis6 p) (C := coord6 p) (M := M) hev)
  exact ⟨M,hcomp,h0.1,h0.2.1,h0.2.2,Curve.fiber_trace hp Q chart6
    (M := M) hev ha hc hbf rfl rfl rfl⟩

end Dwork.FKM
