import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.QuotientODE
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.CurveShift
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftHorizontal
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.DirectFrob
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.IterTrace

/-!
# A horizontal matrix on the small disk

Each term of the polynomial family of ambient operators contributes one
shifted Frobenius pullback of the analytic normal form. The ambient Euler
identity and descent along the six divisions turn the resulting equation
into the matrix equation of the connection.
-/

noncomputable section
namespace Dwork.FKM.Curve
open Birch TateDisk

variable {p n : ℕ} [Fact p.Prime] {large : Bool} {A : Curve p large}
  (Q : Tower A.par) (C : Fin n → W p →L[ℂ_[p]] ℂ_[p])

private theorem frob_D (f : TateDisk p (PosReal.pow (rc p) p)) :
    D (frob p (Fact.out : p.Prime).pos f : TateDisk p (rc p)) =
      (p : ℂ_[p]) • frob p (Fact.out : p.Prime).pos (D f) := by
  apply TateDisk.ext
  intro k
  rw [coeff_D, coeff_frob, coeff_smul, coeff_frob]
  split_ifs with hk
  · rw [coeff_D, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hk]
  · simp

private def pull : TateDisk p (rb p) →ₐ[ℂ_[p]] TateDisk p (rc p) :=
  frob p (Fact.out : p.Prime).pos

private theorem pull_D (f : TateDisk p (rb p)) :
    D (pull f) = (p : ℂ_[p]) • pull (D f) := frob_D f

private theorem eval_pull (z : ℂ_[p]) (hz : ‖z‖ ≤ (rc p).1) (f : TateDisk p (rb p)) :
    eval z hz (pull f) = eval (next z hz).val (next z hz).property f :=
  Iter.eval_frob p (Fact.out : p.Prime).pos z hz f

private def shifted (k : ℕ) (i : Fin n) (v : W p) : TateDisk p (rc p) :=
  T ^ k * pull (Q.row (C i) v)

private theorem eval_shifted (z : ℂ_[p]) (hz : ‖z‖ ≤ (rc p).1)
    (k : ℕ) (i : Fin n) (v : W p) :
    eval z hz (shifted Q C k i v) = z ^ k * C i (Q.P (next z hz) v) := by
  rw [shifted, map_mul, map_pow, eval_T, eval_pull, Q.eval_row _ (next z hz)]

variable {C} {B : Fin n → W p} {G : Matrix (Fin n) (Fin n) (TateDisk p (rb p))}
  (hc : Chart large B C) (ha : Action Q B G)
include hc ha

private theorem shifted_ode (k : ℕ) (i : Fin n) (v : W p) :
    D (shifted Q C k i v) + (p : ℂ_[p]) •
      ∑ l, pull (G i l) * shifted Q C k l v =
    (k : ℂ_[p]) • shifted Q C k i v + (p : ℂ_[p]) • shifted Q C k i (H large v) := by
  have hsum : (∑ l, pull (G i l) *
        shifted Q C k l v) =
      T ^ k * pull (∑ l, G i l * Q.row (C l) v) := by
    simp only [shifted, map_sum, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hsum, shifted, shifted, D_mul, disk_D_T_pow, pull_D, smul_mul_assoc,
    mul_smul_comm, add_assoc, ← smul_add, ← mul_add, ← map_add, row_ode Q hc ha]

private theorem finite_ode (N : ℕ) (v : ℕ → W p) (i : Fin n) :
    D (∑ k ∈ Finset.range N, shifted Q C k i (v k)) + (p : ℂ_[p]) •
      ∑ l, pull (G i l) *
        (∑ k ∈ Finset.range N, shifted Q C k l (v k)) =
    ∑ k ∈ Finset.range N, ((k : ℂ_[p]) • shifted Q C k i (v k) +
      (p : ℂ_[p]) • shifted Q C k i (H large (v k))) := by
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => shifted_ode Q hc ha k i (v k)


omit hc in
private theorem target (hp : 101 < p) (z : ℂ_[p]) (hz : ‖z‖ ≤ (rc p).1) (i j : Fin n) :
    C i (Q.P (next z hz) (A.op hp z hz (H large (B j)))) =
      ∑ l, C i (Q.P (next z hz) (A.op hp z hz (B l))) *
        eval (point z hz).val (point z hz).property (G l j) := by
  rw [← A.desc hp Q, ha (point z hz) j, A.desc hp Q]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

omit hc ha in
private theorem eval_lhs (hp : 101 < p)
    (N : ℕ) (v : ℕ → W p) (z : ℂ_[p]) (hz : ‖z‖ ≤ (rc p).1)
    (w : W p) (h0 : A.op hp z hz w = ∑ k ∈ Finset.range N, z^k • v k)
    (h1 : (∑ k ∈ Finset.range N, ((k:ℂ_[p]) * z^k) • v k) +
      (p:ℂ_[p]) • H large (A.op hp z hz w) = A.op hp z hz (H large w)) (i : Fin n) :
    eval z hz (∑ k ∈ Finset.range N, ((k : ℂ_[p]) • shifted Q C k i (v k) +
      (p : ℂ_[p]) • shifted Q C k i (H large (v k)))) =
    C i (Q.P (next z hz) (A.op hp z hz (H large w))) := by
  rw [← h1, h0]
  simp only [map_sum, map_add, map_smul, eval_shifted, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

omit hc ha in
private def shrink : TateDisk p (rb p) →ₐ[ℂ_[p]] TateDisk p (rc p) :=
  TateDisk.restrict (posReal_le_pow (rc_gt p) (Fact.out : p.Prime).pos)

omit hc ha in
private theorem eval_shrink (z : ℂ_[p]) (hz : ‖z‖ ≤ (rc p).1) (f : TateDisk p (rb p)) :
    eval z hz (shrink f) = eval (point z hz).val (point z hz).property f := rfl

/-- The analytic matrix and its fiberwise formula on the entire small disk. -/
theorem exists_horizontal (hp : 101 < p) :
    ∃ M : Matrix (Fin n) (Fin n) (TateDisk p (rc p)),
      Direct.Compatible (rc_gt p) p (Fact.out : p.Prime).two_le M G ∧
      ∀ (z : ℂ_[p]) (hz : ‖z‖ ≤ (rc p).1) (i j : Fin n),
        eval z hz (M i j) = C i (Q.P (next z hz) (A.op hp z hz (B j))) := by
  obtain ⟨V,N,hV⟩ := Shift.T_horizontal p hp large A.a A.b A.l
  let M : Matrix (Fin n) (Fin n) (TateDisk p (rc p)) :=
    fun i j => ∑ k ∈ Finset.range N, shifted Q C k i (V k (B j))
  have hev (z : ℂ_[p]) (hz : ‖z‖ ≤ (rc p).1) (i j : Fin n) :
      eval z hz (M i j) = C i (Q.P (next z hz) (A.op hp z hz (B j))) := by
    have hs : A.op hp z hz (B j) = ∑ k ∈ Finset.range N, z^k • V k (B j) := (hV z (B j)).1
    rw [hs]
    simp only [M, map_sum, map_smul, eval_shifted, smul_eq_mul]
  refine ⟨M, ?_, hev⟩
  intro i j
  change D (M i j) + (p : ℂ_[p]) • ∑ l, pull (G i l) * M l j =
    ∑ l, M i l * shrink (G l j)
  have hd := finite_ode Q hc ha N (fun k => V k (B j)) i
  refine hd.trans ?_
  apply rc_ext
  intro z hz
  have ht := eval_lhs (C := C) Q hp N (fun k => V k (B j)) z hz (B j)
    (hV z (B j)).1 (hV z (B j)).2 i
  rw [ht, target Q ha hp z hz i j]
  simp only [map_sum, map_mul, eval_shrink, hev]

end Dwork.FKM.Curve
