import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.OriginWeight
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PurityWeights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.DirectFrob
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.TensorDiffPurity

/- Adapted in part from the verified community modules
   FriedlanderIwaniec1985Tau3Ap58over115.TwoChainPurity and TwoChainWeights,
   based on Google DeepMind formal-papers, Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/TensorDiffPurity.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

/-!
# Centered chains in ranks six and eight

Use the weight formalism of the community proof
FriedlanderIwaniec1985Tau3Ap58over115.PurityWeights. The formulas for the
lowering matrices below are specific to the two Laurent systems.

Both operators have four weight spaces, with block maps A, B, C from
bottom to top. The lowering maps are 3CB/(CBA), B⁻¹ + 3AC/(CBA), 3BA/(CBA).
We clear the denominators before checking their commutators. In rank eight
the middle block has determinant 120(l-1).
-/

noncomputable section
namespace Dwork.FKM
open Birch.Weights

section Chains

variable {K : Type*} [Field K] {n : ℕ}

private theorem relations_scaled (w : Fin n → ℕ) (X Y : Matrix (Fin n) (Fin n) K)
    {c : K} (hc : c ≠ 0)
    (h : X * Y - Y * X = c • Matrix.diagonal (fun i => 2 * (w i : K) - 3))
    (hx : ∀ i j, X i j ≠ 0 → w i = w j + 1)
    (hy : ∀ i j, Y i j ≠ 0 → w j = w i + 1) :
    ∃ Z, Relations (fun i => 2 * (w i : K) - 3) X Z := by
  refine ⟨c⁻¹ • Y, ?_, ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, h, inv_smul_smul₀ hc]
  · ext i j
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply]
    by_cases hz : X i j = 0
    · simp [hz]
    rw [hx i j hz, Nat.cast_add, Nat.cast_one]
    ring
  · ext i j
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
      Matrix.add_apply, Matrix.smul_apply]
    by_cases hz : Y i j = 0
    · simp [hz]
    rw [hy i j hz, Nat.cast_add, Nat.cast_one, smul_eq_mul]
    ring

private def num6 : Matrix (Fin 6) (Fin 6) K :=
  !![0, 60,   0, 4,  0,  0;
     0,  0,  69, 0, 16,  0;
     0,  0,   0, 0,  0, 64;
     0,  0, -27, 0, 96,  0;
     0,  0,   0, 0,  0, 60;
     0,  0,   0, 0,  0,  0]

private def num8 (l : K) : Matrix (Fin 8) (Fin 8) K :=
  !![0, 9*(l-1), 25*(l-1), 30*(l-1),   0,       0,       0,                  0;
     0,       0,        0,        0, -25, 55*l-30,    25*l,                  0;
     0,       0,        0,        0,  -9,     9*l, 39*l-30,                  0;
     0,       0,        0,        0,  15, 24*l-39, 40*l-55,                  0;
     0,       0,        0,        0,   0,       0,       0, (30+64*l)*(l-1);
     0,       0,        0,        0,   0,       0,       0,           55*(l-1);
     0,       0,        0,        0,   0,       0,       0,           39*(l-1);
     0,       0,        0,        0,   0,       0,       0,                  0]

variable [CharZero K]

set_option maxHeartbeats 1000000 in
theorem chains6 : ∃ Z, Relations (fun i => 2 * (wt6 i : K) - 3) L6 Z := by
  refine relations_scaled wt6 L6 num6 (show (84 : K) ≠ 0 by norm_num) ?_ ?_ ?_
  · ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [L6, num6, wt6, Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [L6, wt6]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [num6, wt6]

set_option maxHeartbeats 2000000 in
theorem chains8 {l : K} (hl : l ≠ 1) :
    ∃ Z, Relations (fun i => 2 * (wt8 i : K) - 3) (L8 l) Z := by
  have hc : 120 * (l - 1) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hl)
  refine relations_scaled wt8 (L8 l) (num8 l) hc ?_ ?_ ?_
  · ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;>
      simp [L8, num8, wt8, Fin.sum_univ_succ] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [L8, wt8]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [num8, wt8]

end Chains

/-!
# Weight three halves on the Laurent systems

The centered-chain calculation uses the public weight and tensor formalism of
FriedlanderIwaniec1985Tau3Ap58over115.PurityWeights and
Deligne1977HyperKloostermanKl3PrimeBound.TensorDiffPurity. We transport the
three commutators through the reindexing, so the horizontal vector and its
dual can stay in their original coordinates.
-/

open scoped Matrix

namespace Powers

variable {K : Type*} [Field K] {n N k : ℕ}

private theorem rel_reindex {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → K}
    {X Y : Matrix ι ι K} (h : Relations w X Y) (e : ι ≃ Fin N) :
    Relations (fun i => w (e.symm i)) (X.reindex e e) (Y.reindex e e) := by
  let f := Matrix.reindexAlgEquiv K K e
  have hd : f (Matrix.diagonal w) = Matrix.diagonal (fun i => w (e.symm i)) :=
    Matrix.submatrix_diagonal w e.symm e.symm.injective
  change Relations (fun i => w (e.symm i)) (f X) (f Y)
  constructor
  · simpa only [map_sub, map_mul, hd] using congrArg f h.xy
  · simpa only [map_sub, map_mul, hd, map_add] using congrArg f h.hx
  · simpa only [map_sub, map_mul, hd, map_neg, map_add] using congrArg f h.hy

private def weight (w : Fin n → ℕ) (e : (Fin (2*k) → Fin n) ≃ Fin N) (i : Fin N) : ℕ :=
  ∑ r, w (e.symm i r)

private theorem rel_power (w : Fin n → ℕ) {X Y : Matrix (Fin n) (Fin n) K}
    (h : Relations (fun i => 2 * (w i : K) - 3) X Y)
    (e : (Fin (2*k) → Fin n) ≃ Fin N) :
    Relations (fun i => 2 * (weight w e i : K) - 2 * ((3*k:ℕ) : K))
      ((rep (2*k) X).reindex e e) ((rep (2*k) Y).reindex e e) := by
  have he : (fun i => ∑ r : Fin (2*k), (2 * (w (e.symm i r) : K) - 3)) =
      fun i => 2 * (weight w e i : K) - 2 * ((3*k:ℕ) : K) := by
    funext i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, weight, Nat.cast_sum]
    push_cast
    ring
  rw [← he]
  exact rel_reindex (h.tensor _) e

private theorem weight_lt {w : Fin n → ℕ} (hn : 4 ≤ n) (hw : ∀ i, w i ≤ 3)
    (e : (Fin (2*k) → Fin n) ≃ Fin N) (i : Fin N) : weight w e i < N := by
  have hN : N = n ^ (2*k) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using (Fintype.card_congr e).symm
  have hb : weight w e i ≤ ∑ _ : Fin (2*k), 3 := Finset.sum_le_sum fun _ _ => hw _
  have hg (s : ℕ) : 3*s < 4^s := by
    induction s with
    | zero => decide
    | succ s ih => rw [pow_succ]; omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hb
  apply hb.trans_lt
  rw [hN]
  exact (hg _).trans_le (Nat.pow_le_pow_left hn _)

private theorem mapped_sum {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {m : ℕ} (e : (Fin m → Fin n) ≃ Fin N)
    (G : Matrix (Fin n) (Fin n) R) :
    ((tensorMatrixSum (fun _ : Fin m => G)).reindex e e).map f =
      (tensorMatrixSum (fun _ : Fin m => G.map f)).reindex e e := by
  rw [← Matrix.reindex_map, tensorMatrixSum_map]

private theorem mapped_prod {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {m : ℕ} (e : (Fin m → Fin n) ≃ Fin N)
    (M : Matrix (Fin n) (Fin n) R) :
    ((tensorMatrixProd (fun _ : Fin m => M)).reindex e e).map f =
      (tensorMatrixProd (fun _ : Fin m => M.map f)).reindex e e := by
  rw [← Matrix.reindex_map, tensorMatrixProd_map]

variable {p : ℕ} [Fact p.Prime] {R : PosReal} {hR : 1 < R.1}

private theorem pure_of_rel {m : ℕ} {w : Fin N → ℕ}
    {G : Matrix (Fin N) (Fin N) (TateDisk p (R.pow p))}
    {M : Matrix (Fin N) (Fin N) (TateDisk p R)}
    {Y : Matrix (Fin N) (Fin N) ℂ_[p]}
    (hrel : Relations (fun i => 2 * (w i : ℂ_[p]) - 2 * (m : ℂ_[p])) (G.map TateDisk.evalZero) Y)
    (hw : ∀ i, w i < N)
    (hM0_lower : ∀ i j, i ≠ j → w i ≤ w j → TateDisk.evalZero (M i j) = 0)
    (hM0_diag : ∀ j, TateDisk.evalZero (M j j) = (p : ℂ_[p]) ^ w j)
    (hode : Birch.Direct.Compatible hR p (Fact.out : p.Prime).two_le M G)
    (hss : IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
      (-(G.map (ofTateDiskField (p := p) (PosReal.one_lt_pow hR (Fact.out : p.Prime).pos)))))) :
    Birch.Direct.PureAt hR p (Fact.out : p.Prime).two_le ((p : ℂ_[p]) ^ m) M G := by
  intro v hv hvD μ he
  have hp : p.Prime := Fact.out
  have hnil : (G.map TateDisk.evalZero) ^ N = 0 := nil_of_weight w _ hrel hw
  obtain ⟨φ, hφ, hφker, hφeig⟩ :=
    exists_dual_evalZero_eigenvector_of_isDiffSemisimple hp.two_le hR G M hnil hode hss v hv hvD he
  refine pure w m hrel hp.two_le (M.map TateDisk.evalZero) hM0_lower hM0_diag
    ?_ ?_ he hφ hφker hφeig
  · intro hz
    let res := TateDisk.restrict (p := p) (PosReal.le_pow hR.le hp.pos)
    have hres : (G.map res).map TateDisk.evalZero = G.map TateDisk.evalZero := by
      ext i j
      simp [res, TateDisk.evalZero_apply]
    apply hv
    exact TateDisk.eq_zero_of_ode_evalZero_eq_zero (G.map res) (by rw [hres]; exact hnil) v hvD
      (fun i => congrFun hz i)
  · ext i
    have hi := congrArg TateDisk.evalZero (hvD i)
    have hD0 : TateDisk.evalZero (TateDisk.D (v i)) = 0 := by simp [TateDisk.evalZero_apply]
    have hres0 : ∀ f : TateDisk p (R.pow p),
        TateDisk.evalZero (TateDisk.restrict (PosReal.le_pow hR.le hp.pos) f) =
          TateDisk.evalZero f := fun _ => rfl
    simp only [map_add, map_sum, map_mul, map_zero, hD0, zero_add, hres0] at hi
    simpa [Matrix.mulVec, dotProduct] using hi

theorem pure_tensor {w : Fin n → ℕ} {L : Matrix (Fin n) (Fin n) ℂ_[p]}
    (hn : 4 ≤ n) (hw : ∀ i, w i ≤ 3)
    (hl : ∃ Y, Relations (fun i => 2 * (w i : ℂ_[p]) - 3) L Y)
    {G : Matrix (Fin n) (Fin n) (TateDisk p (R.pow p))}
    {M : Matrix (Fin n) (Fin n) (TateDisk p R)}
    (hG0 : ∀ i j, TateDisk.evalZero (G i j) = L i j)
    (hM0_lower : ∀ i j, i ≠ j → w i ≤ w j → TateDisk.evalZero (M i j) = 0)
    (hM0_diag : ∀ j, TateDisk.evalZero (M j j) = (p : ℂ_[p]) ^ w j)
    (hode : Birch.Direct.Compatible hR p (Fact.out : p.Prime).two_le M G)
    (hss : IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
      (-(G.map (ofTateDiskField (p := p) (PosReal.one_lt_pow hR (Fact.out : p.Prime).pos)))))) :
    ∀ k : ℕ, 1 ≤ k → ∀ (N : ℕ) (e : (Fin (2*k) → Fin n) ≃ Fin N),
    Birch.Direct.PureAt hR p (Fact.out : p.Prime).two_le ((p : ℂ_[p]) ^ (3*k))
      ((tensorMatrixProd (fun _ : Fin (2*k) => M)).reindex e e)
      ((tensorMatrixSum (fun _ : Fin (2*k) => G)).reindex e e) := by
  intro k _ N e
  have hp : p.Prime := Fact.out
  let Gt := (tensorMatrixSum (fun _ : Fin (2*k) => G)).reindex e e
  let Mt := (tensorMatrixProd (fun _ : Fin (2*k) => M)).reindex e e
  have hGt : Gt.map TateDisk.evalZero = (rep (2*k) L).reindex e e := by
    have h0 : G.map TateDisk.evalZero = L := Matrix.ext hG0
    rw [← h0]
    exact mapped_sum (TateDisk.evalZero (p := p) (r := R.pow p)).toRingHom e G
  have hMt : Mt.map TateDisk.evalZero =
      (tensorMatrixProd (fun _ : Fin (2*k) => M.map TateDisk.evalZero)).reindex e e :=
    mapped_prod (TateDisk.evalZero (p := p) (r := R)).toRingHom e M
  obtain ⟨Y,hY⟩ := hl
  have ht := rel_power w hY e
  rw [← hGt] at ht
  refine pure_of_rel (M := Mt) (hR := hR) ht (weight_lt hn hw e) ?_ ?_ ?_ ?_
  · intro i j hij hle
    change (Mt.map TateDisk.evalZero) i j = 0
    rw [hMt]
    exact tensor_lower w (fun _ : Fin (2*k) => M.map TateDisk.evalZero)
      (fun _ => hM0_lower) _ _ (e.symm.injective.ne hij) hle
  · intro j
    change (Mt.map TateDisk.evalZero) j j = _
    rw [hMt]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, tensorMatrixProd_apply,
      Matrix.map_apply, hM0_diag, Finset.prod_pow_eq_pow_sum, weight]
  · exact tensorMatrixProd_reindex_ode p hp.two_le R hR e (fun _ => G) (fun _ => M)
      (fun _ => hode)
  · let f := ofTateDiskField (p := p) (PosReal.one_lt_pow hR hp.pos)
    have hmap : Gt.map f =
        (tensorMatrixSum (fun _ : Fin (2*k) => G.map f)).reindex e e :=
      mapped_sum f.toRingHom e G
    rw [hmap]
    exact isDiffSemisimple_ofMatrix_tensorMatrixSum (isConstField_overconvergentField p) e
      (fun _ => G.map f) (fun _ => hss)

end Powers

variable {p : ℕ} [Fact p.Prime] {R : PosReal} {hR : 1 < R.1}

theorem pureAt6
    {G : Matrix (Fin 6) (Fin 6) (TateDisk p (R.pow p))}
    {M : Matrix (Fin 6) (Fin 6) (TateDisk p R)}
    (hG0 : ∀ i j, TateDisk.evalZero (G i j) = L6 i j)
    (hM0_lower : ∀ i j, i ≠ j → wt6 i ≤ wt6 j → TateDisk.evalZero (M i j) = 0)
    (hM0_diag : ∀ j, TateDisk.evalZero (M j j) = (p : ℂ_[p]) ^ wt6 j)
    (hode : Birch.Direct.Compatible hR p (Fact.out : p.Prime).two_le M G)
    (hss : IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
      (-(G.map (ofTateDiskField (p := p) (PosReal.one_lt_pow hR (Fact.out : p.Prime).pos)))))) :
    ∀ k : ℕ, 1 ≤ k → ∀ (N : ℕ) (e : (Fin (2*k) → Fin 6) ≃ Fin N),
    Birch.Direct.PureAt hR p (Fact.out : p.Prime).two_le ((p : ℂ_[p]) ^ (3*k))
      ((tensorMatrixProd (fun _ : Fin (2*k) => M)).reindex e e)
      ((tensorMatrixSum (fun _ : Fin (2*k) => G)).reindex e e) := by
  exact Powers.pure_tensor (w := wt6) (by decide) (fun i => by fin_cases i <;> decide) chains6
    hG0 hM0_lower hM0_diag hode hss

theorem pureAt8 {l : ℂ_[p]} (hl : l ≠ 1)
    {G : Matrix (Fin 8) (Fin 8) (TateDisk p (R.pow p))}
    {M : Matrix (Fin 8) (Fin 8) (TateDisk p R)}
    (hG0 : ∀ i j, TateDisk.evalZero (G i j) = L8 l i j)
    (hM0_lower : ∀ i j, i ≠ j → wt8 i ≤ wt8 j → TateDisk.evalZero (M i j) = 0)
    (hM0_diag : ∀ j, TateDisk.evalZero (M j j) = (p : ℂ_[p]) ^ wt8 j)
    (hode : Birch.Direct.Compatible hR p (Fact.out : p.Prime).two_le M G)
    (hss : IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
      (-(G.map (ofTateDiskField (p := p) (PosReal.one_lt_pow hR (Fact.out : p.Prime).pos)))))) :
    ∀ k : ℕ, 1 ≤ k → ∀ (N : ℕ) (e : (Fin (2*k) → Fin 8) ≃ Fin N),
    Birch.Direct.PureAt hR p (Fact.out : p.Prime).two_le ((p : ℂ_[p]) ^ (3*k))
      ((tensorMatrixProd (fun _ : Fin (2*k) => M)).reindex e e)
      ((tensorMatrixSum (fun _ : Fin (2*k) => G)).reindex e e) := by
  exact Powers.pure_tensor (w := wt8) (by decide) (fun i => by fin_cases i <;> decide) (chains8 hl)
    hG0 hM0_lower hM0_diag hode hss

end Dwork.FKM
