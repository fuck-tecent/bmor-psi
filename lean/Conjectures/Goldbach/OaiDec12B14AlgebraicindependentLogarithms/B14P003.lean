import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Matrix
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P002
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.

-- MatrixApprox.Factor
section
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q K : Type*} {A : Matrix m n K}

section basisMap

section

variable (K) [Zero K] [One K]

open Classical in

def basisMap (f : n → m) : Matrix m n K := (1 : Matrix m m K).submatrix id f

theorem basisMap_apply [DecidableEq m] (f : n → m) (i j) :
    basisMap K f i j = if i = f j then 1 else 0 := by
  simp only [basisMap, submatrix_apply, Matrix.one_apply, id_eq]
  congr

@[simp]
theorem basisMap_id [DecidableEq m] :
    basisMap K (id : m → m) = 1 := by
  ext; rw [basisMap_apply, Matrix.one_apply]; rfl

theorem basisMap_transpose (e : m ≃ n) :
    (basisMap K e)ᵀ = basisMap K e.symm := by
  classical
  ext i j
  rw [transpose_apply, basisMap_apply, basisMap_apply]
  simp only [eq_comm (a := j), e.eq_symm_apply]

theorem basisMap_map {L : Type*} [Zero L] [One L]
    {F : Type*} [FunLike F K L] [ZeroHomClass F K L] [OneHomClass F K L]
    (f : n → m) (σ : F) :
    (basisMap K f).map σ = basisMap L f := by
  classical
  ext
  rw [map_apply, basisMap_apply, basisMap_apply, apply_ite σ, map_one, map_zero]

end

section

variable [Semiring K]

theorem mul_basisMap [Fintype n] (A : Matrix m n K) (f : p → n) :
    A * basisMap K f = A.submatrix id f := by
  classical
  ext
  simp [Matrix.mul_apply, basisMap_apply]

theorem basisMap_transpose_mul [Fintype m] (f : p → m) (A : Matrix m n K) :
    (basisMap K f)ᵀ * A = A.submatrix f id := by
  classical
  ext
  simp [Matrix.mul_apply, basisMap_apply]

theorem submatrix_eq [Fintype m] [Fintype n] (A : Matrix m n K) (f : p → m) (g : q → n) :
    A.submatrix f g = (basisMap K f)ᵀ * A * basisMap K g := by
  rw [mul_basisMap, basisMap_transpose_mul]; rfl

theorem basisMap_mul [Fintype m] (e : m ≃ p) (A : Matrix m n K) :
    basisMap K e * A = A.submatrix e.symm id := by
  simpa [basisMap_transpose] using basisMap_transpose_mul e.symm A

theorem basisMap_comp (K : Type*) [Semiring K] [Fintype n] (f : n → m) (g : p → n) :
    basisMap K (f ∘ g) = basisMap K f * basisMap K g := by
  rw [mul_basisMap]
  rfl

variable {f : m → p}

theorem basisMap_left_inv [Fintype p] [DecidableEq m] (hf : Function.Injective f) :
    (basisMap K f)ᵀ * basisMap K f = 1 := by
  classical
  rw [basisMap_transpose_mul]
  ext i j
  simp only [submatrix_apply, id_eq, basisMap_apply, Matrix.one_apply, hf.eq_iff]

variable [Fintype m]

theorem basisMap_mul_apply (hf : Function.Injective f) (A : Matrix m n K) (i j) :
    (basisMap K f * A) (f i) j = A i j := by
  classical
  simp [Matrix.mul_apply, basisMap_apply, hf.eq_iff]

theorem basisMap_mul_apply_of_notMem {i} (hi : i ∉ Set.range f)
    (A : Matrix m n K) (j) :
    (basisMap K f * A) i j = 0 := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [basisMap_apply, ite_eq_right (fun e => hi ⟨k, e.symm⟩), zero_mul]

theorem mul_basisMap_transpose_apply (hf : Function.Injective f) (A : Matrix n m K) (i j) :
    (A * (basisMap K f)ᵀ) i (f j) = A i j := by
  classical
  simp [Matrix.mul_apply, basisMap_apply, hf.eq_iff]

theorem mul_basisMap_transpose_apply_of_notMem {j} (hj : j ∉ Set.range f)
    (A : Matrix n m K) (i) :
    (A * (basisMap K f)ᵀ) i j = 0 := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [transpose_apply, basisMap_apply, ite_eq_right (fun e => hj ⟨k, e.symm⟩), mul_zero]

theorem extend_mul_extend [Fintype p] (hf : Function.Injective f)
    (X : Matrix n m K) (Y : Matrix m q K) :
    X * (basisMap K f)ᵀ * (basisMap K f * Y) = X * Y := by
  classical
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y, basisMap_left_inv hf, Matrix.one_mul]

end

section

variable [NormedField K] {a r : ℝ}

theorem basisMap_small (f : n → m) : MatSmall 0 (basisMap K f) := by
  classical
  intro i j; rw [basisMap_apply]; split <;> simp

theorem MatSmall.extend_rows [Fintype m] {f : m → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (basisMap K f * A) := by
  intro i j
  by_cases hi : i ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hi
    rw [basisMap_mul_apply hf]; exact h i j
  · rw [basisMap_mul_apply_of_notMem hi, norm_zero]
    exact (Real.exp_pos _).le

theorem MatSmall.extend_cols [Fintype n] {f : n → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (A * (basisMap K f)ᵀ) := by
  simpa only [transpose_mul, transpose_transpose] using (h.transpose.extend_rows hf).transpose

variable [Fintype n] {A' : Matrix m n K}

theorem Near.extend_rows [Fintype m] {f : m → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (basisMap K f * A) (basisMap K f * A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left (basisMap K f), by
    simpa only [Matrix.mul_sub] using e.extend_rows hf⟩

theorem Near.extend_cols [Fintype p] {f : n → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (A * (basisMap K f)ᵀ) (A' * (basisMap K f)ᵀ) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right (basisMap K f)ᵀ, by
    simpa only [Matrix.sub_mul] using e.extend_cols hf⟩

end

end basisMap

theorem range_le_iff_exists_mul [CommSemiring K] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix m p K) :
    A.mulVecLin.range ≤ B.mulVecLin.range ↔ ∃ X : Matrix p n K, B * X = A := by
  constructor
  · intro h
    rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff] at h
    change ∀ i, ∃ x, B *ᵥ x = A.col i at h
    choose x hx using h
    exact ⟨(Matrix.of x)ᵀ, Matrix.ext fun i j => congrFun (hx j) i⟩
  · rintro ⟨X, rfl⟩
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

section rank

variable [Field K] [Fintype n] [Fintype p]

theorem exists_factor_cols (g : p → n) (h : A.rank ≤ (A.submatrix id g).rank) :
    ∃ Y : Matrix p n K, A.submatrix id g * Y = A := by
  rw [← range_le_iff_exists_mul]
  refine ge_of_eq (Submodule.eq_of_le_of_finrank_le ?_ h)
  exact (range_le_iff_exists_mul ..).mpr ⟨_, mul_basisMap A g⟩

section

variable [DecidableEq p]

theorem skeleton (hr : A.rank ≤ Fintype.card p) {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) :
    A.submatrix id g * (A.submatrix f g)⁻¹ * A.submatrix f id = A := by
  obtain ⟨Y, hY⟩ := exists_factor_cols g
    (hr.trans (le_rank_of_submatrix_det_ne_zero (f := f) (g := id) h))
  have e : A.submatrix f id = A.submatrix f g * Y :=
    congrArg (fun M => M.submatrix f id) hY.symm
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul, hY]

variable [Fintype m]

theorem le_rank_iff_op (A : Matrix m n K) :
    Fintype.card p ≤ A.rank ↔
      ∃ L : Matrix p m K, ∃ R : Matrix n p K, L * A * R = 1 := by
  constructor
  · intro h
    obtain ⟨f, g, hfg⟩ := A.exists_submatrix_det_ne_zero h
    refine ⟨(A.submatrix f g)⁻¹ * (basisMap K f)ᵀ, basisMap K g, ?_⟩
    rw [Matrix.mul_assoc _ _ A, Matrix.mul_assoc, ← submatrix_eq]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hfg)
  · rintro ⟨L, R, e⟩
    simpa only [e, rank_one] using ((L*A).rank_mul_le_left R).trans (L.rank_mul_le_right A)

end

variable [Fintype m]

theorem op_to_rank (A : Matrix m n K) :
    ∃ L : Matrix (Fin A.rank) m K, ∃ R : Matrix n (Fin A.rank) K, L * A * R = 1 :=
  (le_rank_iff_op A).mp (Fintype.card_fin _).le

theorem factor_rank (A : Matrix m n K) :
    ∃ X : Matrix m (Fin A.rank) K, ∃ Y : Matrix (Fin A.rank) n K, X * Y = A := by
  obtain ⟨f, g, h⟩ := (A.le_rank_iff_minor _).mp le_rfl
  exact ⟨_, _, skeleton (Fintype.card_fin _).ge h⟩

theorem rank_le_iff_factor (A : Matrix m n K) :
    A.rank ≤ Fintype.card p ↔
      ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A := by
  constructor
  · intro h
    obtain ⟨X, Y, e⟩ := factor_rank A
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le h)
    exact ⟨_, _, (extend_mul_extend f.injective X Y).trans e⟩
  · rintro ⟨X, Y, rfl⟩
    exact (X.rank_mul_le_left Y).trans X.rank_le_card_width

variable {r : ℝ}

omit [Fintype m] in
theorem LowRank.le_floor (h : LowRank r A) : A.rank ≤ ⌊r⌋₊ :=
  Nat.le_floor h

theorem LowRank.factor (h : LowRank r A) (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A :=
  (rank_le_iff_factor A).mp (h.le_floor.trans hp)

theorem LowRank.factor_fin (h : LowRank r A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K, X * Y = A :=
  h.factor (Fintype.card_fin _).ge

theorem LowRank.map (h : LowRank r A) {L : Type*} [Field L] (σ : K →+* L) :
    LowRank r (A.map σ) := by
  simpa only [LowRank, rank_map]

end rank

section minor

variable [Fintype p] [DecidableEq p]

theorem det_minor_update_col [Field K] {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) (j : p) (k : n) :
    (A.submatrix f (Function.update g j k)).det =
      ((A.submatrix f g)⁻¹ * A.submatrix f id) j k * (A.submatrix f g).det := by
  let M := A.submatrix f g
  let Y := M⁻¹ * A.submatrix f id
  have e : M * Y = A.submatrix f id := by
    unfold Y
    rw [← Matrix.mul_assoc, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  refine Eq.trans ?_ (det_updateCol_sum M j (fun i => Y i k))
  congr 1
  ext x y
  rw [updateCol_apply]
  split
  next hy =>
    subst y
    rw [submatrix_apply, Function.update_self]
    simpa only [Matrix.mul_apply, mul_comm, smul_eq_mul, submatrix_apply, id_eq] using
      (Matrix.ext_iff.mpr e x k).symm
  next hy =>
    rw [submatrix_apply, Function.update_of_ne hy]; rfl

variable [NormedField K]

structure MaxMinor (A : Matrix m n K) (f : p → m) (g : p → n) : Prop where
  ne_zero : (A.submatrix f g).det ≠ 0
  le (u : p → m) (v : p → n) : ‖(A.submatrix u v).det‖ ≤ ‖(A.submatrix f g).det‖

variable {f : p → m} {g : p → n}

namespace MaxMinor

theorem transpose (h : MaxMinor A f g) : MaxMinor Aᵀ g f := by
  constructor
  · rw [← transpose_submatrix, det_transpose]
    exact h.ne_zero
  · intro v u
    rw [← transpose_submatrix, ← transpose_submatrix, det_transpose, det_transpose]
    exact h.le u v

theorem inj_rows (h : MaxMinor A f g) : Function.Injective f := by
  intro i j e
  by_contra ne
  exact h.ne_zero (det_zero_of_row_eq ne (by ext; simp only [submatrix_apply, e]))

theorem inj_cols (h : MaxMinor A f g) : Function.Injective g :=
  h.transpose.inj_rows

theorem small_right (h : MaxMinor A f g) :
    MatSmall 0 ((A.submatrix f g)⁻¹ * A.submatrix f id) := by
  intro j k
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h.ne_zero)
  rw [Real.exp_zero, one_mul, ← norm_mul, ← det_minor_update_col h.ne_zero j k]
  exact h.le ..

theorem small_left (h : MaxMinor A f g) :
    MatSmall 0 (A.submatrix id g * (A.submatrix f g)⁻¹) := by
  have := h.transpose.small_right.transpose
  rwa [transpose_mul, transpose_nonsing_inv, transpose_submatrix, transpose_submatrix,
       transpose_transpose] at this

end MaxMinor

theorem exists_maxMinor [Fintype m] [Fintype n] (hp : Fintype.card p ≤ A.rank) :
    ∃ f : p ↪ m, ∃ g : p ↪ n, MaxMinor A f g := by
  obtain ⟨u, v, h⟩ := A.exists_submatrix_det_ne_zero hp
  have : Nonempty ((p → m) × (p → n)) := ⟨(u, v)⟩
  obtain ⟨⟨f, g⟩, hfg⟩ := Finite.exists_max
    (fun t : (p → m) × (p → n) => ‖(A.submatrix t.1 t.2).det‖)
  have mm : MaxMinor A f g :=
    ⟨norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le (hfg (u, v))), fun a b => hfg (a, b)⟩
  exact ⟨⟨f, mm.inj_rows⟩, ⟨g, mm.inj_cols⟩, mm⟩

end minor

section

variable [NormedField K] [Fintype m] [Fintype n] [Fintype p] {a r : ℝ}

theorem exists_interpolation [DecidableEq p] (hp : Fintype.card p = A.rank) :
    ∃ g : p ↪ n, ∃ Y : Matrix p n K,
      A.submatrix id g * Y = A ∧ MatSmall 0 Y ∧ Y.submatrix id g = 1 := by
  obtain ⟨f, g, mm⟩ := exists_maxMinor hp.le
  refine ⟨g, _, ?_, mm.small_right, ?_⟩
  · rw [← Matrix.mul_assoc, skeleton hp.ge mm.ne_zero]
  · exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr mm.ne_zero)

theorem factor_small (hs : MatSmall a A) (hp : A.rank ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y := by
  obtain ⟨g, Y, e, hY, _⟩ := exists_interpolation (A := A) (Fintype.card_fin _)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le hp)
  exact ⟨_, _, (extend_mul_extend f.injective _ _).trans e,
    (hs.submatrix _ _).extend_cols f.injective, hY.extend_rows f.injective⟩

theorem LowRank.factor_small (h : LowRank r A) (hs : MatSmall a A)
    (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  MatrixApprox.factor_small hs (h.le_floor.trans hp)

theorem LowRank.factor_small_fin (h : LowRank r A) (hs : MatSmall a A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  h.factor_small hs (Fintype.card_fin _).ge

end

section block

variable {ι : Type*} [DecidableEq ι]
variable {μ ν : ι → Type*} {M N : ∀ i, Matrix (μ i) (ν i) K}
variable {P Q : ι → Matrix m n K} {r : ι → ℝ} {a : ℝ}

theorem MatSmall.blockDiagonal' [NormedField K] (h : ∀ i, MatSmall a (M i)) :
    MatSmall a (blockDiagonal' M) := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  by_cases e : i = j
  · subst j; rw [blockDiagonal'_apply_eq]
    exact h i x y
  · rw [blockDiagonal'_apply_ne _ _ _ e, norm_zero]
    exact (Real.exp_pos _).le

theorem MatSmall.blockDiagonal [NormedField K] (h : ∀ i, MatSmall a (P i)) :
    MatSmall a (blockDiagonal P) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (MatSmall.blockDiagonal' h).submatrix _ _

variable [Fintype ι] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] [Fintype m] [Fintype n]

theorem rank_blockDiagonal' [Field K] (M : ∀ i, Matrix (μ i) (ν i) K) :
    (blockDiagonal' M).rank = ∑ i, (M i).rank := by
  calc
    _ = Fintype.card (Σ i, Fin (M i).rank) := ?_
    _ = _ := by simp only [Fintype.card_sigma, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (M i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (blockDiagonal'_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (M i))
    refine (le_rank_iff_op _).mpr ⟨blockDiagonal' L, blockDiagonal' R, ?_⟩
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext e)

theorem rank_blockDiagonal [Field K] (P : ι → Matrix m n K) :
    (blockDiagonal P).rank = ∑ i, (P i).rank := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← rank_blockDiagonal' P]
  exact rank_submatrix _
    ((Equiv.prodComm m ι).trans (Equiv.sigmaEquivProd ι m).symm)
    ((Equiv.prodComm n ι).trans (Equiv.sigmaEquivProd ι n).symm)

theorem LowRank.blockDiagonal' [Field K] (h : ∀ i, LowRank (r i) (M i)) :
    LowRank (∑ i, r i) (blockDiagonal' M) := by
  rw [LowRank, rank_blockDiagonal', Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)

theorem LowRank.blockDiagonal [Field K] (h : ∀ i, LowRank (r i) (P i)) :
    LowRank (∑ i, r i) (blockDiagonal P) := by
  rw [LowRank, rank_blockDiagonal, Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)

theorem Near.blockDiagonal' [NormedField K] (h : ∀ i, Near (r i) a (M i) (N i)) :
    Near (∑ i, r i) a (blockDiagonal' M) (blockDiagonal' N) := by
  unfold Near at h
  choose X hX e using h
  refine ⟨_, LowRank.blockDiagonal' hX, ?_⟩
  rw [← blockDiagonal'_sub, ← blockDiagonal'_sub]
  exact MatSmall.blockDiagonal' e

theorem Near.blockDiagonal [NormedField K] (h : ∀ i, Near (r i) a (P i) (Q i)) :
    Near (∑ i, r i) a (blockDiagonal P) (blockDiagonal Q) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (Near.blockDiagonal' h).submatrix _ _

end block

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- Compiler.Slots.Packing
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Compiler MatrixApprox
open Fintype (card)
open MumfordTate.L (layout)

section

variable {F X A C A' C' M M' : Type}

theorem Compiler.submatrix_warp [Semiring F] [Fintype A] [Fintype C]
    {A'' C'' : Type} (f : C'' → C') (g : A'' → A')
    (L : Matrix C' C F) (R : Matrix A A' F) (T : Matrix (C × M') (A × M) F) :
    (warp L R T).submatrix (Prod.map f id) (Prod.map g id) =
      warp (L.submatrix f id) (R.submatrix id g) T := rfl

theorem Compiler.warp_sub [Ring F] [Fintype A] [Fintype C]
    (L : Matrix C' C F) (R : Matrix A A' F) (T U : Matrix (C × M') (A × M) F) :
    warp L R (T - U) = warp L R T - warp L R U := by
  ext
  simp only [warp_apply, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

namespace MatrixApprox

variable {h r a b : ℝ}
  {T U : Matrix (C × M') (A × M) F} {L : Matrix C' C F} {R : Matrix A A' F}

section
variable [Fintype A] [Fintype C]

theorem MatSmall.warp [NormedField F]
    (g : MatSmall h T) (l : MatSmall a L) (m : MatSmall b R) :
    MatSmall (h + a + b + Real.log (card C) + Real.log (card A)) (warp L R T) := by
  rintro ⟨i,y⟩ ⟨j,x⟩
  change ‖cut y x (Compiler.warp L R T) i j‖ ≤ _
  rw [cut_warp]
  have : MatSmall h (cut y x T) := g.submatrix _ _
  exact ((l.mul this).mul m).mono (by linarith) i j

variable [Fintype A'] [Fintype M] [Fintype M']

theorem LowRank.warp [Field F] (g : LowRank r T) (L : Matrix C' C F) (R : Matrix A A' F) :
    LowRank r (warp L R T) := by
  classical
  rw [warp_eq_kron]
  exact (g.mul_left _).mul_right _

theorem Near.warp [NormedField F]
    (g : Near r h T U) (l : MatSmall a L) (m : MatSmall b R) :
    Near r (h + a + b + Real.log (card C) + Real.log (card A)) (warp L R T) (warp L R U) := by
  obtain ⟨X, low, small⟩ := g
  exact ⟨_, low.warp L R, by simpa only [warp_sub] using small.warp l m⟩

end

variable [DecidableEq X] {d : X → ℝ} {P Q : X → Matrix (C × M') (A × M) F}

theorem MatSmall.stack [NormedField F] (g : ∀ x, MatSmall h (P x)) :
    MatSmall h (stack P) :=
  (MatSmall.blockDiagonal g).submatrix _ _

variable [Fintype X] [Fintype A] [Fintype C] [Fintype M] [Fintype M']

theorem LowRank.stack [Field F] (g : ∀ x, LowRank (d x) (P x)) :
    LowRank (∑ x, d x) (stack P) :=
  (LowRank.blockDiagonal g).submatrix _ _

theorem Near.stack [NormedField F] (g : ∀ x, Near (d x) h (P x) (Q x)) :
    Near (∑ x, d x) h (stack P) (stack Q) :=
  (Near.blockDiagonal g).submatrix _ _

end MatrixApprox
end

namespace Compiler.Slots

namespace CloseFrom

variable {F : Type} [NormedField F] {A C M M' A' C' A'' C'' : Type}
  [Fintype A] [Fintype M] [Fintype A'] [Fintype C']
  {T : Matrix (C × M') (A × M) F}
  {U : Matrix (C' × M') (A' × M) F}
  {V : Matrix (C'' × M') (A'' × M) F}
  {r h s k : ℝ}

theorem mono (g : CloseFrom r h T U) (hr : r ≤ s) (hk : h ≤ k) : CloseFrom s k T U := by
  obtain ⟨_,_,ne⟩ := g
  exact ⟨_,_,ne.mono hr hk⟩

theorem of_near [Fintype C] {Y : Matrix (C × M') (A × M) F}
    (g : Near r h T Y) : CloseFrom r h T Y := by
  classical
  exact ⟨1,1, by rw [warp_one]; exact g⟩

theorem of_warp {L : Matrix C C' F} {R : Matrix A' A F}
    (e : T = warp L R U) (hr : 0 ≤ r) :
    CloseFrom r h T U :=
  ⟨L, R, by rw [e]; exact (Near.refl h _).mono hr le_rfl⟩

theorem of_near_left {Y : Matrix (C × M') (A × M) F}
    (g : CloseFrom r h T U) (n : Near s k Y T) :
    CloseFrom (s+r) (max k h + 1) Y U := by
  obtain ⟨_,_,ne⟩ := g
  exact ⟨_,_,n.trans ne⟩

variable [Fintype A'']

theorem trans_exact [Fintype C''] (g : CloseFrom r h T U)
    {L : Matrix C' C'' F} {R : Matrix A'' A' F} (e : U = warp L R V) :
    CloseFrom r h T V := by
  obtain ⟨_,_,ne⟩ := g
  rw [e, warp_warp] at ne
  exact ⟨_,_,ne⟩

theorem trans_submatrix [Fintype C''] (g : CloseFrom r h T U)
    {f : C' → C''} {j : A' → A''}
    (e : U = V.submatrix (Prod.map f id) (Prod.map j id)) :
    CloseFrom r h T V := by
  classical
  exact g.trans_exact (e.trans (warp_pick V f j).symm)

theorem submatrix (g : CloseFrom r h T U) (f : C'' → C) (j : A'' → A) :
    CloseFrom r h (T.submatrix (Prod.map f id) (Prod.map j id)) U := by
  obtain ⟨L,R,ne⟩ := g
  exact ⟨L.submatrix f id, R.submatrix id j, ne.submatrix _ _⟩

variable [Fintype C] [Fintype M']

theorem warp (g : CloseFrom r h T U)
    {L : Matrix C'' C F} {R : Matrix A A'' F}
    {a b : ℝ} (l : MatSmall a L) (m : MatSmall b R) :
    CloseFrom r (h + a + b + Real.log (card C) + Real.log (card A)) (warp L R T) U := by
  obtain ⟨_,_,ne⟩ := g
  have := ne.warp l m
  rw [warp_warp] at this
  exact ⟨_,_,this⟩

theorem falters [CharZero F] {t d P c b : ℝ} {G : Tensor.Sensor.Game b c}
    (g : CloseFrom d (-P) T U) (cost : r + d ≤ s) (loss : G.lost t s U) :
    Falters G t r P T := by
  obtain ⟨L,R,ne⟩ := g
  exact (loss.warp L R).near ne cost

variable {X : Type} [Fintype X] [DecidableEq X]
  {P : X → Matrix (C × M') (A × M) F}
  {Q : X → Matrix (C' × M') (A' × M) F}

theorem stack_sum {d : X → ℝ} (g : ∀ x, CloseFrom (d x) h (P x) (Q x)) :
    CloseFrom (∑ x, d x) h (stack P) (stack Q) := by
  choose L R ne using g
  exact ⟨_,_, stack_warp L R Q ▸ Near.stack ne⟩

theorem stack (g : ∀ x, CloseFrom r h (P x) (Q x)) :
    CloseFrom (card X * r) h (stack P) (stack Q) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using stack_sum g

end CloseFrom
end Compiler.Slots

namespace Compiler

section
variable {X Z : Type} [DecidableEq X] {B H V U Y M Y' M' : Type}

theorem Plays.stack {R : Type} [Semiring R] [Fintype V]
    {A : X → Matrix (Z × V) (Z × U) R} {x : X}
    {i j : Z} {v : V → R} {u : U → R}
    (h : Plays (A x) i v j u) :
    Plays (stack A) (x,i) v (x,j) u := by
  apply h.lift (Prod.mk x) (by intro _ _ e; exact congrArg Prod.snd e)
  · simp [stack_apply]
  · rintro ⟨y,k⟩ hy v u
    have : x ≠ y := by rintro rfl; exact hy ⟨k,rfl⟩
    simp [stack_apply, this]

theorem Reads.stack [Fintype Y'] [Fintype M']
    {A : X → Matrix (Z × Y' × M') (Z × Y × M) ℂ} {x : X}
    {y' : Y' → H →₀ ℕ} {m' : M' → B ⊕ H →₀ ℕ}
    {y : Y → H →₀ ℕ} {m : M → B ⊕ H →₀ ℕ}
    {i : Z} {w : B → ℂ}
    (h : Reads (A x) y' m' y m i w) :
    Reads (stack A) y' m' y m (x,i) w :=
  fun v b t => (h v b t).stack

theorem Expands.stack {A : X → Matrix (Z × V) (Z × U) ℂ}
    {w : X → Z → B → ℂ} {K : Kernel B V U}
    (h : ∀ x, Expands (w x) K (A x)) :
    Expands (fun z => w z.1 z.2) K (stack A) := by
  choose a r e using h
  refine ⟨fun t => stackWire (fun x => a x t), ?_, ?_⟩
  · rintro t ⟨x,i⟩ ⟨y,j⟩
    by_cases hy : x = y
    · subst y
      simpa only [stackWire_apply, ite_true] using r x t i j
    · simp [stackWire_apply, hy]
  · rintro ⟨x,i⟩ ⟨y,j⟩ v u
    by_cases hy : x = y <;> simp [stack_apply, stackWire_apply, hy, e]

variable {R : Type} [Zero R]

theorem layout_stack (A : X → Matrix (Z × Y' × M') (Z × Y × M) R) :
    layout (stack A) = (stack (fun x => layout (A x))).submatrix
      (Prod.map (Equiv.prodAssoc ..) id) (Prod.map (Equiv.prodAssoc ..) id) := by
  ext
  simp only [MumfordTate.L.layout, Matrix.submatrix_apply, stack_apply]
  rfl

theorem stack_layout (A : X → Matrix (Z × Y' × M') (Z × Y × M) R) :
    stack (fun x => layout (A x)) = (layout (stack A)).submatrix
      (Prod.map (Equiv.prodAssoc ..).symm id) (Prod.map (Equiv.prodAssoc ..).symm id) := by
  rw [layout_stack]
  rfl

end

namespace Slots.Scale

variable {p : Scale}

theorem rank_mul (p : Scale) (b h : ℕ) (x z : ℝ) :
    p.rank b h (x*z) = x * p.rank b h z := by
  simp only [rank, mass, div_eq_mul_inv, mul_assoc]

theorem rank_prod (p : Scale) (b h : ℕ) (X Z : Type) [Fintype X] [Fintype Z] :
    p.rank b h (card (X × Z)) = card X * p.rank b h (card Z) := by
  rw [Fintype.card_prod, Nat.cast_mul, rank_mul]

variable {X B H Z Y M Y' M' A C A' C' : Type}
  [Fintype X] [DecidableEq X] [Fintype B] [Fintype H] [Fintype Z]
  [Fintype Y] [Fintype M] [Fintype Y'] [Fintype A] [Fintype A']
  {T : Matrix (C × M') (A × M) ℂ}
  {T' : Matrix (C' × M') (A' × M) ℂ}
  {F : X → Matrix (C × M') (A × M) ℂ}

section
variable [Fintype M'] [Fintype C] [Fintype C']
  {e : p.Chart B H Y M Y' M'}
  {pick : Z → (B → ℂ) → Prop}

theorem ready_iff :
    p.Ready e pick T ↔
    ∃ U : Matrix (Z × Y' × M') (Z × Y × M) ℂ,
      CloseFrom (p.rank (card B) (card H) (card Z)) (-p.target) (layout U) T ∧
      MatSmall (p.a * p.m) (layout U) ∧
      ∀ i w, pick i w → Reads U e.y' e.x' e.y e.x i w := by
  constructor
  · rintro ⟨_,_,_,n,s,r⟩
    exact ⟨_, ⟨_,_,n.symm⟩, s, r⟩
  · rintro ⟨_,⟨_,_,n⟩,s,r⟩
    exact ⟨_,_,_,n.symm,s,r⟩

theorem Ready.mono {pick' : Z → (B → ℂ) → Prop}
    (g : p.Ready e pick T) (sub : ∀ i w, pick' i w → pick i w) :
    p.Ready e pick' T := by
  obtain ⟨_,_,_,n,s,r⟩ := g
  exact ⟨_,_,_,n,s,fun i w h => r i w (sub i w h)⟩

theorem Ready.of_warp (g : p.Ready e pick T)
    {L : Matrix C C' ℂ} {R : Matrix A' A ℂ} (eq : T = warp L R T') :
    p.Ready e pick T' := by
  obtain ⟨_,n,s,r⟩ := ready_iff.mp g
  exact ready_iff.mpr ⟨_, n.trans_exact eq, s, r⟩

theorem Ready.stack {pick : X → Z → (B → ℂ) → Prop}
    (g : ∀ x, p.Ready e (pick x) (F x)) :
    p.Ready e (fun z : X × Z => pick z.1 z.2) (stack F) := by
  choose U ne s r using fun x => ready_iff.mp (g x)
  refine ready_iff.mpr ⟨Compiler.stack U, ?_, ?_, fun i w h =>
    Reads.stack (r i.1 i.2 w h)⟩
  · rw [rank_prod, layout_stack]
    exact (CloseFrom.stack ne).submatrix _ _
  · rw [layout_stack]
    exact (MatSmall.stack s).submatrix _ _

end

variable {h : ℕ} {P Q : ℝ} {K : Kernel B (Y' × M') (Y × M)}
  {w : Z → B → ℂ}

theorem ends_iff :
    p.Ends h P K w T ↔
    ∃ U, Expands w K U ∧
      CloseFrom (p.rank (card B) h (card Z)) (-P) T (layout U) := by
  constructor
  · rintro ⟨_,_,_,a,n⟩
    exact ⟨_, a, _, _, n⟩
  · rintro ⟨_,a,_,_,n⟩
    exact ⟨_,_,_,a,n⟩

theorem Ends.mono (g : p.Ends h P K w T) (le : Q ≤ P) : p.Ends h Q K w T := by
  obtain ⟨_,_,_,a,n⟩ := g
  exact ⟨_,_,_,a,n.mono le_rfl (neg_le_neg le)⟩

theorem Ends.submatrix (g : p.Ends h P K w T) (f : C' → C) (j : A' → A) :
    p.Ends h P K w (T.submatrix (Prod.map f id) (Prod.map j id)) := by
  obtain ⟨_,a,n⟩ := ends_iff.mp g
  exact ends_iff.mpr ⟨_, a, n.submatrix f j⟩

variable [Fintype M'] [Fintype C]

theorem Ends.warp (g : p.Ends h P K w T)
    {L : Matrix C' C ℂ} {R : Matrix A A' ℂ}
    {a b : ℝ} (l : MatSmall a L) (m : MatSmall b R)
    (le : Q + a + b + Real.log (card C) + Real.log (card A) ≤ P) :
    p.Ends h Q K w (warp L R T) := by
  obtain ⟨_,e,n⟩ := ends_iff.mp g
  exact ends_iff.mpr ⟨_, e, (n.warp l m).mono le_rfl (by linarith only [le])⟩

theorem Ends.stack {w : X → Z → B → ℂ} (g : ∀ x, p.Ends h P K (w x) (F x)) :
    p.Ends h P K (fun z : X × Z => w z.1 z.2) (stack F) := by
  choose U a ne using fun x => ends_iff.mp (g x)
  refine ends_iff.mpr ⟨Compiler.stack U, Expands.stack a, ?_⟩
  rw [rank_prod]
  exact (CloseFrom.stack ne).trans_submatrix (stack_layout U)

end Slots.Scale
end Compiler

end OAI.NumberTheory.Transcendence
end
end
end

-- Compiler.Core.Idle
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Idle

open Tensor.Sensor MatrixApprox
open scoped Kronecker

variable (D : Type) [Fintype D] [DecidableEq D]
variable {p q : Ports} {K K' : Type} {L cost : ℝ}

abbrev ports (p : Ports) : Ports where
  A := D × p.A
  C := D × p.C
  W := p.W
  B := p.B

def inflate [Zero K] (M : Gate p K) : Gate (ports D p) K :=
  stack (fun _ : D => M)

theorem add [AddMonoid K] (M N : Gate p K) :
    inflate D (M + N) = inflate D M + inflate D N := by
  ext cb aw
  simp only [inflate, ports, stack_apply, Matrix.add_apply]
  split
  · rfl
  · rw [add_zero]

theorem sub [AddGroup K] (M N : Gate p K) :
    inflate D (M - N) = inflate D M - inflate D N :=
  eq_sub_of_add_eq (by rw [← add, sub_add_cancel])

theorem map [Semiring K] [Semiring K'] (M : Gate p K) (f : K →+* K') :
    inflate D (p := p) (M.map f) = (inflate D M).map f :=
  (map_stack f (map_zero f) (fun _ : D => M)).symm

theorem lowRank [Field K] {M : Gate p K} {r : ℝ} (h : LowRank r M) :
    LowRank (Fintype.card D * r) (inflate D M) := by
  simpa [inflate] using LowRank.stack (fun _ : D => h)

theorem small [NormedField K] {M : Gate p K} {r : ℝ} (h : MatSmall r M) :
    MatSmall r (inflate D M) :=
  MatSmall.stack (fun _ : D => h)

def restr [Zero K] (g : Restr p q K) : Restr (ports D p) (ports D q) K where
  a := stackWire (fun _ => g.a)
  c := stackWire (fun _ => g.c)
  b := g.b
  w := g.w

omit [Fintype D] in
theorem stack_kron {C C' B B' : Type} [Semiring K]
    (a : D → Matrix C' C K) (b : Matrix B' B K) :
    stack (fun i => a i ⊗ₖ b) = (stackWire a) ⊗ₖ b := by
  ext cb aw
  simp [stack_apply, stackWire_apply, ite_mul]

theorem act [Semiring K] (g : Restr p q K) (M : Gate p K) :
    inflate D (g.act M) = (restr D g).act (inflate D M) := by
  simp only [inflate, Restr.act, restr, ports, Matrix.kronecker]
  rw [stack_mul _ _, stack_mul _ _, stack_kron D (fun _ => g.c),
    stack_kron D (fun _ => g.a)]

open MvPolynomial in
theorem mem_zcl [Field K] {S : Set (Gate (ports D p) K)} {M : Gate p K}
    (h : M.asFn ∈ zcl (Gate.asFn '' {A | inflate D A ∈ S})) :
    (inflate D M).asFn ∈ zcl (Gate.asFn '' S) := by
  let indet : Gate p (MvPolynomial p.Index K) := Matrix.of fun i j => X (i,j)
  have he (A : Gate p K) :
      (fun i => eval A.asFn ((inflate D indet).asFn i)) = (inflate D A).asFn := by
    have eq : indet.map (eval A.asFn) = A := Matrix.ext fun _ _ => eval_X _
    change Gate.asFn ((inflate D indet).map (eval A.asFn)) = _
    rw [← map, eq]
  rw [← he]
  apply mapsTo_zcl_of_polynomial _ _ h
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨_, hA, (he A).symm⟩

def game (G : Game L cost) : Game L cost where
  defeated t r M := G.defeated t (Fintype.card D * r) (inflate D M)
  mono ht hr := G.mono ht (mul_le_mul_of_nonneg_left hr (by positivity))
  restrict g h := by
    rw [act]
    exact G.restrict _ h
  addRank h hl := by
    rw [add]
    refine G.addRank ?_ (lowRank D hl)
    rwa [← mul_add]
  map_iff φ := by
    intros
    rw [map]
    exact G.map_iff _
  of_mem_zcl h := G.of_mem_zcl (mem_zcl D h)
  step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost hheight hstep :=
    G.step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost
      (fun v => by rw [← map]; exact small D (hheight v))
      (by
        intro v hv
        obtain ⟨N,hN,hm⟩ := hstep v hv
        exact ⟨_, hN, by rw [← map, ← sub]; exact small D hm⟩)

theorem defeated (G : Game L cost) {t r : ℝ} [Field K] [CharZero K] (M : Gate p K) :
    (game D G).defeated t r M ↔ G.defeated t (Fintype.card D * r) (inflate D M) := Iff.rfl

abbrev target (s : Target) : Target := { s with I := D × s.I, finI := inferInstance }

def split (s : Target) : (target D s).ports.A ≃ D × s.ports.A :=
  Equiv.prodAssoc D s.I _

theorem split_ideal (s : Target) [Zero K] [One K] :
    (target D s).ideal K = (inflate D (s.ideal K)).submatrix
      (Prod.map (split D s) id) (Prod.map (split D s) id) := by
  ext ⟨⟨⟨d',i'⟩,w',y'⟩,z,h'⟩ ⟨⟨⟨d,i⟩,w,h⟩,x,y⟩
  simp only [Target.ideal, target, ports, Target.ports, Matrix.of_apply, inflate,
    Matrix.submatrix_apply, stack_apply, Prod.map, split, Equiv.prodAssoc_apply, id_eq]
  split_ifs with h₁ h₂ h₃ h₂ h₃ <;> try rfl
  · cases h₁; exact (h₃ rfl).elim
  · cases h₁; exact (h₂ rfl).elim
  · cases h₃; cases h₂; exact (h₁ rfl).elim

theorem good {s : Target} (G : Defender (target D s)) {M : Gate s.ports ℂ}
    (h : (game D G.toGame).defeated 0 0 M)
    (he : MatSmall (-(s.R ^ 100 * s.L)) (M - s.ideal ℂ)) : False := by
  let f := Prod.map (split D s) (@id s.ports.B)
  let g := Prod.map (split D s) (@id s.ports.W)
  apply G.good (M := (inflate D M).submatrix f g)
  · rw [defeated, mul_zero] at h
    exact Game.lost.submatrix h (split D s) id (split D s) id
  · have e := small D he
    rw [sub] at e
    rw [split_ideal]
    exact fun i j => e (f i) (g j)

end Idle

end OAI.NumberTheory.Transcendence.Compiler
end
end
end
