import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound
import Mathlib.LinearAlgebra.Matrix.Reindex

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.DirectFrob.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Finite direct sums of overconvergent Frobenius systems. Putting all
conjugates into one matrix lets us apply the Fredholm determinant theorem
directly, even at zeros of several numerator and denominator factors. -/

noncomputable section

namespace Dwork.Birch
open scoped BigOperators Matrix

namespace Direct
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n N : ℕ}
  (e : (Fin n × ι) ≃ Fin N)

def blocks {R : Type*} [Zero R] (A : ι → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin N) (Fin N) R :=
  (Matrix.blockDiagonal A).reindex e e

omit [Fintype ι] in
theorem blocks_entry {R : Type*} [Zero R] (A : ι → Matrix (Fin n) (Fin n) R)
    (i j : Fin n) (c d : ι) :
    blocks e A (e (i,c)) (e (j,d)) = if c = d then A c i j else 0 := by
  simp only [blocks, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.blockDiagonal_apply']

omit [Fintype ι] in
theorem blocks_map {R S : Type*} [Zero R] [Zero S] (A : ι → Matrix (Fin n) (Fin n) R)
    (f : R → S) (hf : f 0 = 0) :
    (blocks e A).map f = blocks e (fun c => (A c).map f) := by
  rw [blocks, ← Matrix.reindex_map, Matrix.blockDiagonal_map A f hf]
  rfl

omit [Fintype ι] in
theorem blocks_one {R : Type*} [Zero R] [One R] :
    blocks e (fun _ => (1 : Matrix (Fin n) (Fin n) R)) = 1 := by
  change blocks e (1 : ι → Matrix (Fin n) (Fin n) R) = 1
  unfold blocks
  rw [Matrix.blockDiagonal_one]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, e.symm.injective.eq_iff]

theorem blocks_mul {R : Type*} [Semiring R] (A B : ι → Matrix (Fin n) (Fin n) R) :
    blocks e (fun c => A c * B c) = blocks e A * blocks e B := by
  unfold blocks
  rw [Matrix.blockDiagonal_mul]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (e.symm.sum_comp (fun l => Matrix.blockDiagonal A (e.symm i) l *
    Matrix.blockDiagonal B l (e.symm j))).symm

theorem trace_blocks {R : Type*} [AddCommMonoid R] (A : ι → Matrix (Fin n) (Fin n) R) :
    Matrix.trace (blocks e A) = ∑ c, Matrix.trace (A c) := by
  rw [← Matrix.trace_blockDiagonal A]
  exact e.symm.sum_comp fun z => Matrix.blockDiagonal A z z

theorem blocks_vec {R : Type*} [Semiring R] (A : ι → Matrix (Fin n) (Fin n) R)
    (v : Fin N → R) (c : ι) (i : Fin n) :
    (∑ j, blocks e A (e (i,c)) j * v j) = ∑ j, A c i j * v (e (j,c)) := by
  rw [← e.sum_comp (fun j => blocks e A (e (i,c)) j * v j), Fintype.sum_prod_type]
  simp [blocks_entry]

variable {p : ℕ} [Fact p.Prime] {r : PosReal} (hr : 1 < r.1) (q : ℕ)

theorem iter_blocks (M : ι → Matrix (Fin n) (Fin n) (TateDisk p r)) (m : ℕ)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    frobMatIter hr q (blocks e M) m z hz =
      blocks e (fun c => frobMatIter hr q (M c) m z hz) := by
  induction m with
  | zero => exact (blocks_one e).symm
  | succ m ih =>
    simp only [frobMatIter_succ, ih]
    rw [blocks_map _ _ _ (map_zero _), blocks_mul]

def Compatible {r : PosReal} (hr : 1 < r.1) (q : ℕ) (hq : 2 ≤ q)
    (M : Matrix (Fin n) (Fin n) (TateDisk p r))
    (G : Matrix (Fin n) (Fin n) (TateDisk p (r.pow q))) : Prop :=
  ∀ i j, TateDisk.D (M i j) + (q : ℂ_[p]) •
      ∑ l, TateDisk.frob q (by omega) (G i l) * M l j =
    ∑ l, M i l * TateDisk.restrict (posReal_le_pow hr (by omega)) (G l j)

variable (hq : 2 ≤ q)

theorem compatible_blocks
    (M : ι → Matrix (Fin n) (Fin n) (TateDisk p r))
    (G : ι → Matrix (Fin n) (Fin n) (TateDisk p (r.pow q)))
    (h : ∀ c, Compatible hr q hq (M c) (G c)) :
    Compatible hr q hq (blocks e M) (blocks e G) := by
  intro i j
  obtain ⟨⟨i,c⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨j,d⟩, rfl⟩ := e.surjective j
  have he : ∀ f : Fin N → TateDisk p r, (∑ l, f l) = ∑ l : Fin n, ∑ z, f (e (l,z)) := by
    intro f
    rw [← e.sum_comp f, Fintype.sum_prod_type]
  rw [he, he]
  by_cases hcd : c = d
  · subst d
    simpa [blocks_entry, apply_ite, ite_mul, mul_ite] using h c i j
  · simp [blocks_entry, apply_ite, ite_mul, hcd]

def PureAt {r : PosReal} (hr : 1 < r.1) (q : ℕ) (hq : 2 ≤ q)
    (R : ℂ_[p]) (M : Matrix (Fin n) (Fin n) (TateDisk p r))
    (G : Matrix (Fin n) (Fin n) (TateDisk p (r.pow q))) : Prop :=
  ∀ (v : Fin n → TateDisk p r), v ≠ 0 →
    (∀ i, TateDisk.D (v i) + ∑ j, TateDisk.restrict (posReal_le_pow hr (le_trans (Nat.le_succ 1) hq))
        (G i j) * v j = 0) →
    ∀ μ : ℂ_[p], (M.map TateDisk.evalZero) *ᵥ (fun i => TateDisk.evalZero (v i)) =
      μ • (fun i => TateDisk.evalZero (v i)) → μ = R

theorem pure_blocks (R : ℂ_[p])
    (M : ι → Matrix (Fin n) (Fin n) (TateDisk p r))
    (G : ι → Matrix (Fin n) (Fin n) (TateDisk p (r.pow q)))
    (h : ∀ c, PureAt hr q hq R (M c) (G c)) :
    PureAt hr q hq R (blocks e M) (blocks e G) := by
  intro v hv hd μ he
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! H
    exact hv (funext H)
  obtain ⟨⟨i,c⟩, rfl⟩ := e.surjective i
  refine h c (fun j => v (e (j,c))) (fun h0 => hi (congrFun h0 i)) ?_ μ ?_
  · intro j
    let res := TateDisk.restrict (p := p) (posReal_le_pow hr (q := q) (by omega))
    have H := hd (e (j,c))
    change TateDisk.D (v (e (j,c))) +
      ∑ l, ((blocks e G).map res) (e (j,c)) l * v l = 0 at H
    rw [blocks_map _ _ _ (map_zero _), blocks_vec] at H
    exact H
  · funext j
    have H := congrFun he (e (j,c))
    rw [blocks_map _ _ _ (map_zero _)] at H
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, blocks_vec] at H ⊢
    exact H

end Direct
end Dwork.Birch
