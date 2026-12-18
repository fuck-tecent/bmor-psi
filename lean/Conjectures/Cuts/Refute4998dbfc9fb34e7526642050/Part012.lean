import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part011

open Matrix

namespace Port322
section Source038
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Port322.Matrix
open Real (exp log)
variable {m n p q K : Type*} {A : Matrix m n K}
section basisMap
section
variable (K) [Zero K] [One K]
open Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def basisMap (f : n → m) : Matrix m n K := (1 : Matrix m m K).submatrix id f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem basisMap_apply [DecidableEq m] (f : n → m) (i j) :
    basisMap K f i j = if i = f j then 1 else 0 := by
  simp only [basisMap, submatrix_apply, Matrix.one_apply, id_eq]
  congr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem basisMap_id [DecidableEq m] :
    basisMap K (id : m → m) = 1 := by
  ext; rw [basisMap_apply, Matrix.one_apply]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem basisMap_transpose (e : m ≃ n) :
    (basisMap K e)ᵀ = basisMap K e.symm := by
  classical
  ext i j
  rw [transpose_apply, basisMap_apply, basisMap_apply]
  simp only [eq_comm (a := j), e.eq_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_basisMap [Fintype n] (A : Matrix m n K) (f : p → n) :
    A * basisMap K f = A.submatrix id f := by
  classical
  ext
  simp [Matrix.mul_apply, basisMap_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem basisMap_transpose_mul [Fintype m] (f : p → m) (A : Matrix m n K) :
    (basisMap K f)ᵀ * A = A.submatrix f id := by
  classical
  ext
  simp [Matrix.mul_apply, basisMap_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem submatrix_eq [Fintype m] [Fintype n] (A : Matrix m n K) (f : p → m) (g : q → n) :
    A.submatrix f g = (basisMap K f)ᵀ * A * basisMap K g := by
  rw [mul_basisMap, basisMap_transpose_mul]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem basisMap_mul [Fintype m] (e : m ≃ p) (A : Matrix m n K) :
    basisMap K e * A = A.submatrix e.symm id := by
  simpa [basisMap_transpose] using basisMap_transpose_mul e.symm A
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem basisMap_comp (K : Type*) [Semiring K] [Fintype n] (f : n → m) (g : p → n) :
    basisMap K (f ∘ g) = basisMap K f * basisMap K g := by
  rw [mul_basisMap]
  rfl
variable {f : m → p}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem basisMap_left_inv [Fintype p] [DecidableEq m] (hf : Function.Injective f) :
    (basisMap K f)ᵀ * basisMap K f = 1 := by
  classical
  rw [basisMap_transpose_mul]
  ext i j
  simp only [submatrix_apply, id_eq, basisMap_apply, Matrix.one_apply, hf.eq_iff]
variable [Fintype m]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem basisMap_mul_apply (hf : Function.Injective f) (A : Matrix m n K) (i j) :
    (basisMap K f * A) (f i) j = A i j := by
  classical
  simp [Matrix.mul_apply, basisMap_apply, hf.eq_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem basisMap_mul_apply_of_notMem {i} (hi : i ∉ Set.range f)
    (A : Matrix m n K) (j) :
    (basisMap K f * A) i j = 0 := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [basisMap_apply, ite_eq_right (fun e => hi ⟨k, e.symm⟩), zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_basisMap_transpose_apply (hf : Function.Injective f) (A : Matrix n m K) (i j) :
    (A * (basisMap K f)ᵀ) i (f j) = A i j := by
  classical
  simp [Matrix.mul_apply, basisMap_apply, hf.eq_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_basisMap_transpose_apply_of_notMem {j} (hj : j ∉ Set.range f)
    (A : Matrix n m K) (i) :
    (A * (basisMap K f)ᵀ) i j = 0 := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [transpose_apply, basisMap_apply, ite_eq_right (fun e => hj ⟨k, e.symm⟩), mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem extend_mul_extend [Fintype p] (hf : Function.Injective f)
    (X : Matrix n m K) (Y : Matrix m q K) :
    X * (basisMap K f)ᵀ * (basisMap K f * Y) = X * Y := by
  classical
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y, basisMap_left_inv hf, Matrix.one_mul]
end
section
variable [NormedField K] {a r : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem basisMap_small (f : n → m) : MatSmall 0 (basisMap K f) := by
  classical
  intro i j; rw [basisMap_apply]; split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem MatSmall.extend_rows [Fintype m] {f : m → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (basisMap K f * A) := by
  intro i j
  by_cases hi : i ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hi
    rw [basisMap_mul_apply hf]; exact h i j
  · rw [basisMap_mul_apply_of_notMem hi, norm_zero]
    exact (Real.exp_pos _).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem MatSmall.extend_cols [Fintype n] {f : n → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (A * (basisMap K f)ᵀ) := by
  simpa only [transpose_mul, transpose_transpose] using (h.transpose.extend_rows hf).transpose
variable [Fintype n] {A' : Matrix m n K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Near.extend_rows [Fintype m] {f : m → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (basisMap K f * A) (basisMap K f * A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left (basisMap K f), by
    simpa only [Matrix.mul_sub] using e.extend_rows hf⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Near.extend_cols [Fintype p] {f : n → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (A * (basisMap K f)ᵀ) (A' * (basisMap K f)ᵀ) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right (basisMap K f)ᵀ, by
    simpa only [Matrix.sub_mul] using e.extend_cols hf⟩
end
end basisMap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_factor_cols (g : p → n) (h : A.rank ≤ (A.submatrix id g).rank) :
    ∃ Y : Matrix p n K, A.submatrix id g * Y = A := by
  rw [← range_le_iff_exists_mul]
  refine ge_of_eq (Submodule.eq_of_le_of_finrank_le ?_ h)
  exact (range_le_iff_exists_mul ..).mpr ⟨_, mul_basisMap A g⟩
section
variable [DecidableEq p]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem le_rank_iff_op (A : Matrix m n K) :
    Fintype.card p ≤ A.rank ↔
      ∃ L : Matrix p m K, ∃ R : Matrix n p K, L * A * R = 1 := by
  constructor
  · intro h
    obtain ⟨f, g, hfg⟩ := Port322.Matrix.exists_submatrix_det_ne_zero A h
    refine ⟨(A.submatrix f g)⁻¹ * (basisMap K f)ᵀ, basisMap K g, ?_⟩
    rw [Matrix.mul_assoc _ _ A, Matrix.mul_assoc, ← submatrix_eq]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hfg)
  · rintro ⟨L, R, e⟩
    simpa only [e, rank_one] using ((L*A).rank_mul_le_left R).trans (L.rank_mul_le_right A)
end
variable [Fintype m]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem op_to_rank (A : Matrix m n K) :
    ∃ L : Matrix (Fin A.rank) m K, ∃ R : Matrix n (Fin A.rank) K, L * A * R = 1 :=
  (le_rank_iff_op A).mp (Fintype.card_fin _).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factor_rank (A : Matrix m n K) :
    ∃ X : Matrix m (Fin A.rank) K, ∃ Y : Matrix (Fin A.rank) n K, X * Y = A := by
  obtain ⟨f, g, h⟩ := (Port322.Matrix.le_rank_iff_minor A _).mp le_rfl
  exact ⟨_, _, skeleton (Fintype.card_fin _).ge h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LowRank.le_floor (h : LowRank r A) : A.rank ≤ ⌊r⌋₊ :=
  Nat.le_floor h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LowRank.factor (h : LowRank r A) (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A :=
  (rank_le_iff_factor A).mp (h.le_floor.trans hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LowRank.factor_fin (h : LowRank r A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K, X * Y = A :=
  h.factor (Fintype.card_fin _).ge
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LowRank.map (h : LowRank r A) {L : Type*} [Field L] (σ : K →+* L) :
    LowRank r (A.map σ) := by
  simpa only [LowRank, rank_map]
end rank
section minor
variable [Fintype p] [DecidableEq p]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure MaxMinor (A : Matrix m n K) (f : p → m) (g : p → n) : Prop where
  ne_zero : (A.submatrix f g).det ≠ 0
  le (u : p → m) (v : p → n) : ‖(A.submatrix u v).det‖ ≤ ‖(A.submatrix f g).det‖
variable {f : p → m} {g : p → n}
namespace MaxMinor
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transpose (h : MaxMinor A f g) : MaxMinor Aᵀ g f := by
  constructor
  · rw [← transpose_submatrix, det_transpose]
    exact h.ne_zero
  · intro v u
    rw [← transpose_submatrix, ← transpose_submatrix, det_transpose, det_transpose]
    exact h.le u v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inj_rows (h : MaxMinor A f g) : Function.Injective f := by
  intro i j e
  by_contra ne
  exact h.ne_zero (det_zero_of_row_eq ne (by ext; simp only [submatrix_apply, e]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inj_cols (h : MaxMinor A f g) : Function.Injective g :=
  h.transpose.inj_rows
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_right (h : MaxMinor A f g) :
    MatSmall 0 ((A.submatrix f g)⁻¹ * A.submatrix f id) := by
  intro j k
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h.ne_zero)
  rw [Real.exp_zero, one_mul, ← norm_mul, ← det_minor_update_col h.ne_zero j k]
  exact h.le ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_left (h : MaxMinor A f g) :
    MatSmall 0 (A.submatrix id g * (A.submatrix f g)⁻¹) := by
  have := h.transpose.small_right.transpose
  rwa [transpose_mul, transpose_nonsing_inv, transpose_submatrix, transpose_submatrix,
       transpose_transpose] at this
end MaxMinor
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_maxMinor [Fintype m] [Fintype n] (hp : Fintype.card p ≤ A.rank) :
    ∃ f : p ↪ m, ∃ g : p ↪ n, MaxMinor A f g := by
  obtain ⟨u, v, h⟩ := Port322.Matrix.exists_submatrix_det_ne_zero A hp
  have : Nonempty ((p → m) × (p → n)) := ⟨(u, v)⟩
  obtain ⟨⟨f, g⟩, hfg⟩ := Finite.exists_max
    (fun t : (p → m) × (p → n) => ‖(A.submatrix t.1 t.2).det‖)
  have mm : MaxMinor A f g :=
    ⟨norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le (hfg (u, v))), fun a b => hfg (a, b)⟩
  exact ⟨⟨f, mm.inj_rows⟩, ⟨g, mm.inj_cols⟩, mm⟩
end minor
section
variable [NormedField K] [Fintype m] [Fintype n] [Fintype p] {a r : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_interpolation [DecidableEq p] (hp : Fintype.card p = A.rank) :
    ∃ g : p ↪ n, ∃ Y : Matrix p n K,
      A.submatrix id g * Y = A ∧ MatSmall 0 Y ∧ Y.submatrix id g = 1 := by
  obtain ⟨f, g, mm⟩ := exists_maxMinor hp.le
  refine ⟨g, _, ?_, mm.small_right, ?_⟩
  · rw [← Matrix.mul_assoc, skeleton hp.ge mm.ne_zero]
  · exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr mm.ne_zero)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factor_small (hs : MatSmall a A) (hp : A.rank ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y := by
  obtain ⟨g, Y, e, hY, _⟩ := exists_interpolation (A := A) (Fintype.card_fin _)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le hp)
  exact ⟨_, _, (extend_mul_extend f.injective _ _).trans e,
    (hs.submatrix _ _).extend_cols f.injective, hY.extend_rows f.injective⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LowRank.factor_small (h : LowRank r A) (hs : MatSmall a A)
    (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  MatrixApprox.factor_small hs (h.le_floor.trans hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LowRank.factor_small_fin (h : LowRank r A) (hs : MatSmall a A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  h.factor_small hs (Fintype.card_fin _).ge
end
section block
variable {ι : Type*} [DecidableEq ι]
variable {μ ν : ι → Type*} {M N : ∀ i, Matrix (μ i) (ν i) K}
variable {P Q : ι → Matrix m n K} {r : ι → ℝ} {a : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem MatSmall.blockDiagonal' [NormedField K] (h : ∀ i, MatSmall a (M i)) :
    MatSmall a (blockDiagonal' M) := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  by_cases e : i = j
  · subst j; rw [blockDiagonal'_apply_eq]
    exact h i x y
  · rw [blockDiagonal'_apply_ne _ _ _ e, norm_zero]
    exact (Real.exp_pos _).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem MatSmall.blockDiagonal [NormedField K] (h : ∀ i, MatSmall a (P i)) :
    MatSmall a (blockDiagonal P) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (MatSmall.blockDiagonal' h).submatrix _ _
variable [Fintype ι] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] [Fintype m] [Fintype n]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_blockDiagonal [Field K] (P : ι → Matrix m n K) :
    (blockDiagonal P).rank = ∑ i, (P i).rank := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← rank_blockDiagonal' P]
  exact rank_submatrix _
    ((Equiv.prodComm m ι).trans (Equiv.sigmaEquivProd ι m).symm)
    ((Equiv.prodComm n ι).trans (Equiv.sigmaEquivProd ι n).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LowRank.blockDiagonal' [Field K] (h : ∀ i, LowRank (r i) (M i)) :
    LowRank (∑ i, r i) (blockDiagonal' M) := by
  rw [LowRank, rank_blockDiagonal', Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LowRank.blockDiagonal [Field K] (h : ∀ i, LowRank (r i) (P i)) :
    LowRank (∑ i, r i) (blockDiagonal P) := by
  rw [LowRank, rank_blockDiagonal, Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Near.blockDiagonal' [NormedField K] (h : ∀ i, Near (r i) a (M i) (N i)) :
    Near (∑ i, r i) a (blockDiagonal' M) (blockDiagonal' N) := by
  unfold Near at h
  choose X hX e using h
  refine ⟨_, LowRank.blockDiagonal' hX, ?_⟩
  rw [← blockDiagonal'_sub, ← blockDiagonal'_sub]
  exact MatSmall.blockDiagonal' e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Near.blockDiagonal [NormedField K] (h : ∀ i, Near (r i) a (P i) (Q i)) :
    Near (∑ i, r i) a (blockDiagonal P) (blockDiagonal Q) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (Near.blockDiagonal' h).submatrix _ _
end block
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end Source038
end Port322
namespace Port322
section Source001
section
noncomputable section
namespace OAI.NumberTheory.ABC
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Scale where
  S : ℝ
  hS : 10 ^ 10 ≤ S
  n : ℕ
  hn : 1 ≤ n
namespace Scale
variable (σ : Scale)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Cstar : ℝ := σ.S ^ 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rho : ℝ := 1 / σ.S ^ 3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def zeta : ℝ := 1 / σ.S
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def B : ℝ := σ.S ^ 200
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mstar : ℕ := ⌈Real.exp (100 * σ.n * σ.B)⌉₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def separation : ℝ := 1 + 64 * σ.mstar / σ.zeta
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def N : ℕ := ⌈Real.exp (1000 * σ.n * σ.B)⌉₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def gamma : ℝ := 1 / σ.S ^ 3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def a : ℝ := 1 / σ.S ^ 7
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def beta : ℝ := 1 / σ.S ^ 10
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lam : ℝ := 1 / σ.S ^ 5
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def kappa : ℝ := σ.S ^ 11
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cmask : ℝ := σ.S ^ 20
end Scale
end OAI.NumberTheory.ABC
end
end
end Source001
section Source002
section
noncomputable section
namespace OAI.NumberTheory.ABC
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure SeedCore (σ : Scale) (ν : ℕ) where
  s : ℕ
  s_lo : 10 ^ 6 ≤ s
  s_hi : s ≤ σ.S
  Axis : Type
  [axisFin : Fintype Axis]
  [axisDec : DecidableEq Axis]
  [axisNe : Nonempty Axis]
  Q : ℕ
  two_le_Q : 2 ≤ Q
  power_two : ∃ l : ℕ, Q = 2 ^ l
  card_le_Q : Fintype.card Axis ≤ Q
  n_mult : Q ^ 2 ∣ σ.n
  k : ℝ
  k_lo : Real.exp (σ.S ^ 225) ≤ k
  z : Fin ν → Axis → ℤ
  H : Fin ν → ℝ
  H_ge_sq : ∀ i, k ^ 2 ≤ H i
  H_ge_log : ∀ i, k * Real.log (Fintype.card Axis) ≤ H i
  H_sep : ∀ i j, i < j → σ.separation * H i ≤ H j
  small : ∀ i x, |(z i x : ℝ)| ≤ Real.exp (2 * H i / k)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Seed (σ : Scale) := SeedCore σ σ.N
end OAI.NumberTheory.ABC
end
end
end Source002
section Source019
section
namespace OAI.NumberTheory.ABC.Scale
variable (σ : Scale)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem S_pos : 0 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem S_gt_one : 1 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem n_pos : 0 < σ.n := σ.hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Cstar_pos : 0 < σ.Cstar := pow_pos σ.S_pos _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rho_pos : 0 < σ.rho := one_div_pos.mpr (pow_pos σ.S_pos _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zeta_pos : 0 < σ.zeta := one_div_pos.mpr σ.S_pos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zeta_lt_one : σ.zeta < 1 := (div_lt_one σ.S_pos).mpr σ.S_gt_one
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zeta_le_one : σ.zeta ≤ 1 := σ.zeta_lt_one.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem B_pos : 0 < σ.B := pow_pos σ.S_pos _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mstar_pos : 0 < σ.mstar := Nat.ceil_pos.mpr (Real.exp_pos _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem N_pos : 0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev n_ne : NeZero σ.n := ⟨σ.n_pos.ne'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev mstar_ne : NeZero σ.mstar := ⟨σ.mstar_pos.ne'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev N_ne : NeZero σ.N := ⟨σ.N_pos.ne'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separation_gt_one : 1 < σ.separation :=
  lt_add_of_pos_right _ (div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.mstar_pos)) σ.zeta_pos)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separation_pos : 0 < σ.separation := zero_lt_one.trans σ.separation_gt_one
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gamma_pos : 0 < σ.gamma := σ.rho_pos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem a_pos : 0 < σ.a := one_div_pos.mpr (pow_pos σ.S_pos _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem beta_pos : 0 < σ.beta := one_div_pos.mpr (pow_pos σ.S_pos _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lam_pos : 0 < σ.lam := one_div_pos.mpr (pow_pos σ.S_pos _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kappa_pos : 0 < σ.kappa := pow_pos σ.S_pos _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cmask_pos : 0 < σ.cmask := pow_pos σ.S_pos _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem N_gt_one : 1 < σ.N := by
  apply Nat.lt_ceil.mpr
  rw [Nat.cast_one, Real.one_lt_exp_iff]
  exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.n_pos)) σ.B_pos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mstar_gt_one : 1 < σ.mstar := by
  apply Nat.lt_ceil.mpr
  rw [Nat.cast_one, Real.one_lt_exp_iff]
  exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.n_pos)) σ.B_pos
end OAI.NumberTheory.ABC.Scale
end
end Source019
section Source021
section
noncomputable section
namespace OAI.NumberTheory.ABC.Assembly
variable {σ : Scale}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure PlanCore (ν μ : ℕ) (seed : SeedCore σ ν) where
  A : Fin μ → seed.Axis → ℤ
  signs : ∀ j x, |A j x| = 1
  moments : @Polar.Moments (Fin μ) seed.Axis inferInstance seed.axisFin A
  start : ℝ
  hub : ℝ
  far : Fin ν → ℝ
  start_eq : start = 100 * σ.S ^ 196
  hub_grid : ∃ t : ℕ, hub = (1 + 1 / (8 * (seed.s : ℝ))) ^ t * start
  hub_lo : σ.S ^ 214 ≤ hub
  hub_hi : hub ≤ 2 * σ.S ^ 214
  far_grid (i) : ∃ t : ℕ, far i = (1 + 1 / (8 * (seed.s : ℝ))) ^ t * hub
  far_lo (i) : 10 * (seed.H i / seed.k) ≤ far i
  far_hi (i) : far i ≤ 20 * (seed.H i / seed.k)

abbrev Plan (seed : Seed σ) := PlanCore σ.N σ.n seed

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Plan.y {seed : Seed σ} (r : Plan seed) (i : Fin σ.N) (j : Fin σ.n) : ℤ :=
  letI := seed.axisFin
  ∑ x, r.A j x * seed.z i x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Fits (σ : Scale) (T q : ℕ) : Prop where
  two_le_q : 2 ≤ q
  q_le : q ≤ T ^ 2
  lo : σ.gamma * σ.n * q ≤ T
  hi : (T : ℝ) ≤ 2 * σ.gamma * σ.n * q
end OAI.NumberTheory.ABC.Assembly
end
end
end Source021
section Source022
section
namespace OAI.NumberTheory.ABC
namespace Scale
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_power_le (σ : Scale) {c : ℝ} {a b : ℕ} (hc : c ≤ 10 ^ 10) (hab : a < b) :
    c * σ.S ^ a ≤ σ.S ^ b := by
  calc
    c * σ.S ^ a ≤ σ.S * σ.S ^ a :=
      mul_le_mul_of_nonneg_right (hc.trans σ.hS) (pow_pos σ.S_pos a).le
    _ = σ.S ^ (a+1) := (pow_succ' σ.S a).symm
    _ ≤ σ.S ^ b := pow_le_pow_right₀ σ.S_gt_one.le hab
end Scale
end OAI.NumberTheory.ABC
end
end Source022
section Source023
section
namespace OAI.NumberTheory.ABC
open Real Filter
variable {σ : Scale}
namespace Seed
variable (seed : Seed σ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_le_s : 2 ≤ seed.s := le_trans (by norm_num) seed.s_lo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem s_pos : 0 < seed.s := lt_of_lt_of_le (by decide) seed.two_le_s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev s_ne : NeZero seed.s := ⟨seed.s_pos.ne'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pow_le_k : σ.S ^ 225 ≤ seed.k :=
  calc
    σ.S ^ 225 ≤ σ.S ^ 225 + 1 := le_add_of_nonneg_right zero_le_one
    _ ≤ Real.exp (σ.S ^ 225) := Real.add_one_le_exp _
    _ ≤ seed.k := seed.k_lo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_le_k : 1 ≤ seed.k := (one_le_pow₀ σ.S_gt_one.le).trans seed.pow_le_k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem k_pos : 0 < seed.k := zero_lt_one.trans_le seed.one_le_k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem k_le_div (i) : seed.k ≤ seed.H i / seed.k := by
  rw [le_div_iff₀ seed.k_pos, ← pow_two]
  exact seed.H_ge_sq i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_le_H (i) : 1 ≤ seed.H i := (one_le_pow₀ seed.one_le_k).trans (seed.H_ge_sq i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem H_pos (i) : 0 < seed.H i := zero_lt_one.trans_le (seed.one_le_H i)
end Seed
namespace Assembly
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_grid_scale {u x s : ℝ} (hs : 1 ≤ s) (hu : 0 < u) (hx : u ≤ x) :
    ∃ v, (∃ t : ℕ, v = (1 + 1 / (8 * s)) ^ t * u) ∧ x ≤ v ∧ v ≤ 2 * x := by
  let r := 1 + 1 / (8 * s)
  have hs' : 0 < 8 * s := by positivity
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  have hr' : r ≤ 2 :=
    (add_le_add_right ((div_le_one hs').mpr (by linarith)) 1).trans (by norm_num)
  obtain ⟨t, h, h'⟩ := exists_nat_pow_near ((one_le_div hu).mpr hx) hr
  refine ⟨_, ⟨t+1, rfl⟩, ((div_lt_iff₀ hu).mp h').le, ?_⟩
  change r ^ _ * _ ≤ _
  rw [pow_succ', mul_assoc]
  have hr0 : 0 ≤ r := by positivity
  exact mul_le_mul hr' ((le_div_iff₀ hu).mp h) (by positivity) (by norm_num)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem plan_exists (signs : Polar.SignsStatement) (seed : Seed σ) : Nonempty (Plan seed) := by
  letI := seed.axisFin
  obtain ⟨A, hs, hm⟩ :=
    signs seed.Q seed.two_le_Q seed.power_two seed.Axis σ.n seed.card_le_Q seed.n_mult
  have hs' : (1:ℝ) ≤ seed.s := by exact_mod_cast seed.s_pos
  have S := σ.S_pos
  obtain ⟨hub, grid_hub, lo, hi⟩ := exists_grid_scale (u := 100 * σ.S ^ 196) (x := σ.S ^ 214)
    hs' (by positivity) (σ.mul_power_le (by norm_num) (by decide))
  have lower (i) : hub ≤ 10 * (seed.H i / seed.k) := by
    calc
      _ ≤ 2 * σ.S ^ 214 := hi
      _ ≤ 10 * (seed.H i / seed.k) := by
        gcongr
        · norm_num
        · exact (pow_le_pow_right₀ σ.S_gt_one.le (by decide : 214 ≤ 225)).trans
            (seed.pow_le_k.trans (seed.k_le_div i))
  choose far grid_far lo' hi' using
    fun i => exists_grid_scale hs' (lt_of_lt_of_le (by positivity) lo) (lower i)
  refine ⟨⟨A,hs,hm,_,hub,far,rfl,grid_hub,lo,hi,grid_far,lo',fun i => ?_⟩⟩
  calc
    far i ≤ 2 * (10 * (seed.H i / seed.k)) := hi' i
    _ = 20 * (seed.H i / seed.k) := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rounded (c : ℝ) (hc : 0 < c) (L : ℕ) :
    ∀ᶠ T : ℕ in atTop,
      ∃ q : ℕ, L ≤ q ∧ q ≤ T ^ 2 ∧ c * q ≤ T ∧ (T : ℝ) ≤ 2 * c * q := by
  have hu : Tendsto (fun T : ℕ => (T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun T : ℕ => (T : ℝ) / (2*c)) atTop atTop :=
    hu.atTop_div_const (by positivity)
  filter_upwards [hv.eventually (eventually_ge_atTop (L : ℝ)),
    hv.eventually (eventually_ge_atTop 1),
    hu.eventually (eventually_ge_atTop (1 / c))] with T hL h1 hc'
  set x := (T : ℝ) / (2*c)
  have h : (⌈x⌉₊ : ℝ) ≤ (T : ℝ) / c := by
    calc
      _ ≤ x + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ x + x := by gcongr
      _ = _ := by dsimp [x]; field_simp; ring
  refine ⟨⌈x⌉₊, ?_, ?_, by rwa [mul_comm, ← le_div_iff₀ hc], ?_⟩
  · exact_mod_cast hL.trans (Nat.le_ceil x)
  · have hh : (T : ℝ) / c ≤ T ^ 2 := by
      rw [div_eq_mul_one_div, pow_two]
      exact mul_le_mul_of_nonneg_left hc' (by positivity)
    exact_mod_cast h.trans hh
  · rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_fit (σ : Scale) {p : ℕ → Prop} (h : ∀ᶠ q in atTop, p q) :
    ∀ᶠ T in atTop, ∃ q, Fits σ T q ∧ p q := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and h)
  filter_upwards [rounded (σ.gamma * σ.n) (mul_pos σ.gamma_pos (Nat.cast_pos.mpr σ.n_pos))
    L] with T hT
  obtain ⟨q,hq,hle,hlo,hhi⟩ := hT
  rw [← mul_assoc 2 σ.gamma] at hhi
  exact ⟨q, ⟨(hL q hq).1, hle, hlo, hhi⟩, (hL q hq).2⟩
end Assembly
end OAI.NumberTheory.ABC
end
end Source023
section Source024
section
namespace OAI.NumberTheory.ABC
open Real
variable {σ : Scale}
namespace Scale
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem a_le (σ : Scale) : σ.a ≤ 1 / 4 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact (le_trans (by norm_num) σ.hS).trans
    (le_self_pow₀ σ.S_gt_one.le (by decide))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inv_a (σ : Scale) : 1 / σ.a = σ.S ^ 7 := by
  simp [a]
end Scale
namespace Assembly.Plan
variable {seed : Seed σ} (r : Plan seed)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem start_le_hub : r.start ≤ r.hub := by
  rw [r.start_eq]
  exact (σ.mul_power_le (by norm_num) (by decide)).trans r.hub_lo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem start_pos : 0 < r.start := by
  rw [r.start_eq]
  exact mul_pos (by norm_num) (pow_pos σ.S_pos _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hub_pos : 0 < r.hub := r.start_pos.trans_le r.start_le_hub
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hub_le_far (i) : r.hub ≤ r.far i := by
  obtain ⟨t, ht⟩ := r.far_grid i
  have hstep : (1 : ℝ) ≤ 1 + 1 / (8 * (seed.s : ℝ)) :=
    le_add_of_nonneg_right (by positivity)
  rw [ht]
  exact le_mul_of_one_le_left r.hub_pos.le (one_le_pow₀ hstep)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem far_pos (i) : 0 < r.far i := r.hub_pos.trans_le (r.hub_le_far i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem threshold : (σ.S ^ 7)^8 ≤ r.start := by
  rw [r.start_eq, ← pow_mul]
  exact (pow_le_pow_right₀ σ.S_gt_one.le (by decide : 7*8 ≤ 196)).trans
    (le_mul_of_one_le_left (pow_nonneg σ.S_pos.le _) (by norm_num))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem threshold' : (seed.s : ℝ) ^ 4 ≤ r.start := by
  apply le_trans _ r.threshold
  rw [← pow_mul]
  exact (pow_le_pow_left₀ (by positivity) seed.s_hi 4).trans
    (pow_le_pow_right₀ σ.S_gt_one.le (by decide))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget_start : 4 * (seed.s : ℝ)^3 * r.start ≤ σ.B := by
  have h := σ.S_pos
  rw [r.start_eq]
  calc
    _ ≤ 4 * σ.S^3 * (100 * σ.S^196) := by gcongr; exact seed.s_hi
    _ = 400 * σ.S^199 := by ring
    _ ≤ σ.S^200 := σ.mul_power_le (by norm_num) (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget_hub : 4 * (seed.s : ℝ)^3 * r.hub ≤ σ.cmask * σ.B := by
  have h := σ.S_pos
  have h' := r.hub_pos
  calc
    _ ≤ 4 * σ.S^3 * (2 * σ.S^214) := by
      gcongr
      · exact seed.s_hi
      · exact r.hub_hi
    _ = 8 * σ.S^217 := by ring
    _ ≤ σ.S^220 := σ.mul_power_le (by norm_num) (by decide)
    _ = σ.S^20 * σ.S^200 := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem y_small (i j) : |(r.y i j : ℝ)| ≤ exp (r.far i / 2) := by
  letI := seed.axisFin
  letI := seed.axisNe
  have cardinal : (Fintype.card seed.Axis : ℝ) ≤ exp (seed.H i / seed.k) := by
    rw [← log_le_iff_le_exp (Nat.cast_pos.mpr Fintype.card_pos), le_div_iff₀ seed.k_pos, mul_comm]
    exact seed.H_ge_log i
  unfold y
  push_cast
  calc
    _ ≤ ∑ x, |(r.A j x : ℝ) * seed.z i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : seed.Axis, exp (2 * seed.H i / seed.k) := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul, ← Int.cast_abs, r.signs, Int.cast_one, one_mul]
      exact seed.small i x
    _ = (Fintype.card seed.Axis : ℝ) * exp (2 * seed.H i / seed.k) := by simp
    _ ≤ exp (seed.H i / seed.k) * exp (2 * seed.H i / seed.k) :=
      mul_le_mul_of_nonneg_right cardinal (exp_pos _).le
    _ ≤ exp (r.far i / 2) := by
      rw [← exp_add, exp_le_exp, mul_div_assoc]
      linarith [r.far_lo i, r.far_pos i]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem leak_start :
    exp (-r.start / (64 * seed.s)) ≤ exp (-σ.lam * σ.B) := by
  have hs : 0 < (seed.s : ℝ) := Nat.cast_pos.mpr seed.s_pos
  rw [exp_le_exp, neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity), r.start_eq]
  have h := σ.S_pos
  calc
    _ ≤ σ.lam * σ.B * (64 * σ.S) := by
      have := σ.lam_pos
      have := σ.B_pos
      gcongr
      exact seed.s_hi
    _ = 64 * σ.S ^ 196 := by unfold Scale.lam Scale.B; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem leak_after (i) :
    exp (-r.hub / (64 * seed.s)) + exp (-r.far i / (16 * seed.s)) +
      exp (-r.hub / (64 * seed.s)) ≤ exp (-σ.kappa * σ.B) := by
  have hs : 0 < (seed.s : ℝ) := Nat.cast_pos.mpr seed.s_pos
  have hhub := r.hub_pos
  have hfar := r.far_pos i
  calc
    _ ≤ 3 * exp (-r.hub / (64 * seed.s)) := by
      have h : exp (-r.far i / (16 * seed.s)) ≤ exp (-r.hub / (64 * seed.s)) := by
        rw [neg_div, neg_div, exp_le_exp, neg_le_neg_iff]
        gcongr
        · exact r.hub_le_far i
        · norm_num
      linarith
    _ ≤ exp 2 * exp (-r.hub / (64 * seed.s)) := by
      gcongr
      exact le_trans (by norm_num) (add_one_le_exp 2)
    _ ≤ exp (-σ.kappa * σ.B) := by
      rw [← exp_add, exp_le_exp, neg_div, neg_mul]
      have h : 2 + σ.kappa * σ.B ≤ r.hub / (64 * seed.s) := by
        have S := σ.S_pos
        rw [le_div_iff₀ (by positivity), Scale.kappa, Scale.B, ← pow_add]
        calc
          _ ≤ 3 * σ.S ^ 211 * (64 * σ.S) := by
            gcongr
            · change 2 + σ.S ^ 211 ≤ _
              linarith only [one_le_pow₀ (n := 211) σ.S_gt_one.le]
            · exact seed.s_hi
          _ = 192 * σ.S ^ 212 := by ring
          _ ≤ σ.S ^ 214 := σ.mul_power_le (by norm_num) (by decide)
          _ ≤ _ := r.hub_lo
      linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem travel_price :
    60 * exp r.hub / seed.k ≤ σ.zeta * σ.gamma / 4 := by
  have hS := σ.S_pos
  have h : (240 * σ.S ^ 4) * exp r.hub ≤ seed.k := by
    calc
      _ ≤ exp (σ.S ^ 214) * exp (2 * σ.S ^ 214) := by
        gcongr
        · calc
            _ ≤ σ.S ^ 214 := σ.mul_power_le (by norm_num) (by decide)
            _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
        · exact r.hub_hi
      _ = exp (3 * σ.S ^ 214) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (σ.S ^ 225) := exp_le_exp.mpr (σ.mul_power_le (by norm_num) (by decide))
      _ ≤ _ := seed.k_lo
  rw [div_le_iff₀ seed.k_pos]
  calc
    _ = σ.zeta * σ.gamma / 4 * ((240 * σ.S ^ 4) * exp r.hub) := by
      unfold Scale.zeta Scale.gamma
      field_simp; ring
    _ ≤ _ := by
      have := σ.zeta_pos
      have := σ.gamma_pos
      gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem height {T q : ℕ} (f : Fits σ T q) (i) :
    let a := (q : ℝ) * r.hub * exp r.start
    let b := (q : ℝ) * r.far i * exp r.hub
    (b + 0 + b) + a ≤ σ.zeta * (T * seed.H i) / (4 * σ.n) := by
  intro a b
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hH := seed.H_pos i
  have hn : 0 < (σ.n : ℝ) := Nat.cast_pos.mpr σ.n_pos
  calc
    _ ≤ 3 * b := by
      have h : a ≤ b := by
        have := r.far_pos i
        unfold a b
        gcongr
        · exact r.hub_le_far i
        · exact r.start_le_hub
      linarith
    _ ≤ 3 * (q * (20 * (seed.H i / seed.k)) * exp r.hub) := by
      unfold b
      gcongr
      exact r.far_hi i
    _ = 60 * exp r.hub / seed.k * (q * seed.H i) := by ring
    _ ≤ σ.zeta * σ.gamma / 4 * (q * seed.H i) :=
      mul_le_mul_of_nonneg_right r.travel_price (by positivity)
    _ = σ.zeta * ((σ.gamma * σ.n * q) * seed.H i) / (4 * σ.n) := by field_simp
    _ ≤ _ := by
      have := σ.zeta_pos
      gcongr
      exact f.lo
end Assembly.Plan
end OAI.NumberTheory.ABC
end
end Source024
end Port322
namespace Port322
section Source203
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S S' X Y Z : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bits_nonneg (X : Type) : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bits_congr (e : X ≃ Y) : bits X = bits Y := by
  rw [bits,bits,Nat.card_congr e]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bits_eq (X : Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X) := by rw [bits, Nat.card_eq_fintype_card]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bits_le_iff (X : Type) [Fintype X] [Nonempty X] (r : ℝ) :
    bits X ≤ r ↔ (Fintype.card X : ℝ) ≤ (2 : ℝ)^r := by
  rw [bits_eq, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rpow_bits (X : Type) [Fintype X] [Nonempty X] :
    (2 : ℝ)^(bits X) = Fintype.card X := by
  rw [bits_eq, Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_le_rpow_bits (X : Type) [Fintype X] :
    (Fintype.card X : ℝ) ≤ (2 : ℝ)^(bits X) := by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  rw [rpow_bits]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bits_subsingleton (X : Type) [Subsingleton X] : bits X = 0 := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bits_fun (X Y : Type) [Finite X] :
    bits (X → Y) = Nat.card X * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bits_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bits_pi {I : Type} [Fintype I] (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    bits (∀ i, X i) = ∑ i, bits (X i) := by
  rw [bits,Nat.card_pi,Nat.cast_prod,Real.logb_prod _ _
    (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
namespace Wires
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  finE := W.finE
  finA := W.finA
  nonempty := W.nonempty
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem layout_map (W : Wires S) (f : S → S') :
    (W.map f).layout = W.layout.map f := by
  simp [map, layout, Layout.wire, Layout.map_pi, Layout.map_prod, Layout.map_atom]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_map_le [Dist S] [Dist S'] (W : Wires S) (f : S → S') {c : ℝ}
    (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    (W.map f).cost ≤ c * W.cost := by
  simp only [map,cost,Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _ _) (bits_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def empty (S : Type) : Wires S where
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  alphabet := fun _ => Unit
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def single (s t : S) (X : Type) [Finite X] [Nonempty X] : Wires S where
  E := Unit
  src := fun _ => s
  dst := fun _ => t
  alphabet := fun _ => X
  finA := fun _ => Fintype.ofFinite X
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def append (V W : Wires S) : Wires S where
  E := V.E ⊕ W.E
  finE := by
    let _fe := @Wires.finE
    infer_instance
  src := Sum.elim V.src W.src
  dst := Sum.elim V.dst W.dst
  alphabet := Sum.elim V.alphabet W.alphabet
  finA := Sum.rec V.finA W.finA
  nonempty := Sum.rec V.nonempty W.nonempty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_append [Dist S] (V W : Wires S) :
    (V.append W).cost = V.cost + W.cost := by
  let _fe := @Wires.finE
  exact Fintype.sum_sum_type (fun i : V.E ⊕ W.E =>
    dist ((V.append W).src i) ((V.append W).dst i) * bits ((V.append W).alphabet i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def join (V W : Wires S) (p : V.Index × W.Index) : (V.append W).Index :=
  Sum.rec p.1 p.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tensor_join (V W : Wires S) (p : V.Index × W.Index) (K : Type) [CommSemiring K] :
    (V.append W).tensor K (V.join W p) = tmul (V.tensor K) (W.tensor K) p := by
  let _fe := @Wires.finE
  exact Fintype.prod_sum_type (fun i : V.E ⊕ W.E =>
    wire ((V.append W).alphabet i) K (V.join W p i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_join (V W : Wires S) :
    (V.layout.prod W.layout).Local (V.append W).layout (V.join W) := by
  intro s x y h i
  cases i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i
end Wires
variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Wires.supply (W : Wires S) : Supply W.layout (W.tensor ℂ) W.cost := by
  let _fe := @Wires.finE
  let _fa := @Wires.finA
  exact ⟨W, le_rfl, W.layout.res_refl _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Supply.mono (h : Supply L T p) (hp : p ≤ q) : Supply L T q := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw.trans hp,e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Supply.res [Finite X] (h : Supply L T p) (hr : L.Res T M U) :
    Supply M U p := by
  obtain ⟨W,hw,e⟩ := h
  let _fe := @Wires.finE
  let _fa := @Wires.finA
  exact ⟨W,hw,e.trans hr⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Supply.pull [Finite X] (h : Supply L T p)
    {f : Y → X} (hf : M.Local L f) : Supply M (fun y => T (f y)) p :=
  h.res (Layout.res_pull T hf)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Supply.map [Dist S'] (h : Supply L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    Supply (L.map f) T (c * p) := by
  obtain ⟨W,hw,e⟩ := h
  refine ⟨W.map f, (W.cost_map_le f hf).trans (mul_le_mul_of_nonneg_left hw hc), ?_⟩
  rw [W.layout_map f]
  exact e.map f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Supply.tmul (h : Supply L T p) (k : Supply M U q) :
    Supply (L.prod M) (tmul T U) (p + q) := by
  obtain ⟨V,hv,e⟩ := h
  obtain ⟨W,hw,e'⟩ := k
  let _fe := @Wires.finE
  let _fa := @Wires.finA
  have z := (V.append W).supply.pull (V.local_join W)
  rw [funext (fun p => V.tensor_join W p ℂ), Wires.cost_append] at z
  exact (z.res (e.tmul e')).mono (add_le_add hv hw)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Layout.Pure.supply (h : L.Pure T) : Supply L T 0 := by
  let _fe := @Wires.finE
  let _fa := @Wires.finA
  let W := Wires.empty S
  let a : W.Index := fun i => Empty.elim i
  have hc : W.cost = 0 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.cost]
  have he : W.tensor ℂ a = 1 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.tensor, tpi]
  have z := W.supply.res
    (Layout.res_pull_mul _ (L.local_const W.layout a) h)
  simpa only [hc,he,one_mul] using z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supply_wire (s t : S) (X : Type) [Finite X] :
    Supply (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [bits_subsingleton, mul_zero]
    have e : wire X ℂ = fun _ => 1 := funext fun p => isEmptyElim p.1
    rw [e]
    exact (Layout.pure_const ..).supply
  let _fe := @Wires.finE
  let _fa := @Wires.finA
  let W := Wires.single s t X
  let a (p : X × X) : W.Index := fun _ => p
  have ha : (Layout.wire s t X).Local W.layout a := fun _ _ _ h _ => h
  have hc : W.cost = dist s t * bits X := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    simp only [Wires.cost]
    change (∑ _ : W.E, dist s t * bits X) = _
    rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
  have he (p) : W.tensor ℂ (a p) = wire X ℂ p := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    change (∏ _ : W.E, wire X ℂ p) = _
    rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]
  simpa only [hc,he] using W.supply.pull ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Supply.mul [Finite X] (h : Supply L T p) (k : Supply L T' q) :
    Supply L (fun x => T x * T' x) (p + q) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supply_prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Supply L (T i) (p i)) :
    Supply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supply_tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, Supply (L i) (T i) (p i)) :
    Supply (Layout.pi L) (tpi T) (∑ i, p i) :=
  supply_prod (fun i _ => (h i).pull (Layout.local_eval L i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Supply.tpow [Finite X] (h : Supply L T p) (n : ℕ) :
    Supply (L.pow n) (tpow T n) (n * p) := by
  simpa using supply_tpi (fun _ : Fin n => h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Supply.short (h : Supply L T p) : ShortSupply L T p 0 :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩
namespace ShortSupply
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero (L : Layout S X) (p r : ℝ) : ShortSupply L 0 p r :=
  ⟨Empty, inferInstance, Empty.elim,
    by simp only [Fintype.card_empty, Nat.cast_zero]; positivity, fun i => i.elim, by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (h : ShortSupply L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    ShortSupply L T q d := by
  obtain ⟨I,inst,W,hc,hw,e⟩ := h
  exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    fun i => (hw i).mono hp,e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map [Dist S'] (h : ShortSupply L T p r) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    ShortSupply (L.map f) T (c * p) r := by
  obtain ⟨I,inst,W,hI,hw,e⟩ := h
  exact ⟨I,inst,W,hI,fun i => (hw i).map f hc hf,e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem res [Finite X] (h : ShortSupply L T p r) (hr : L.Res T M U) :
    ShortSupply M U p r := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩ := hr
  obtain ⟨I,inst,W,hI,hw,he⟩ := h
  refine ⟨I,inst,fun i y => ∑ x, W i x * f (x,y), hI,
    fun i => (hw i).res (Layout.res_kernel (W i) hf), ?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pull [Finite X] (h : ShortSupply L T p r)
    {f : Y → X} (hf : M.Local L f) : ShortSupply M (fun y => T (f y)) p r :=
  h.res (Layout.res_pull T hf)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tmul (h : ShortSupply L T p r) (k : ShortSupply M U q d) :
    ShortSupply (L.prod M) (tmul T U) (p + q) (r + d) := by
  obtain ⟨I,inst,V,hI,hv,rfl⟩ := h
  obtain ⟨J,inst',W,hJ,hw,rfl⟩ := k
  refine ⟨I × J, inferInstance, fun a => Tensor.tmul (V a.1) (W a.2), ?_,
    fun a => (hv a.1).tmul (hw a.2), ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hI hJ (by positivity) (by positivity)
  · funext a
    simp only [Fintype.sum_prod_type, tmul_apply, Finset.sum_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul [Finite X] (h : ShortSupply L T p r) (k : ShortSupply L T' q d) :
    ShortSupply L (fun x => T x * T' x) (p + q) (r + d) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
end ShortSupply
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Supply.tp [Finite X] (h : Supply L T p) : TP L T p :=
  fun ε hε => Filter.Eventually.of_forall fun n =>
    (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
      (mul_nonneg hε.le (Nat.cast_nonneg n))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Layout.Pure.tp [Finite X] (h : L.Pure T) : TP L T 0 := h.supply.tp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Layout.At.tp [Finite X] {s : S} (h : L.At s T) : TP L T 0 := h.pure.tp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Wires.tp (W : Wires S) : TP W.layout (W.tensor ℂ) W.cost := by
  let _fe := @Wires.finE
  let _fa := @Wires.finA
  exact W.supply.tp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tp_wire (s t : S) (X : Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) :=
  (supply_wire ..).tp
namespace TP
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (h : TP L T p) (hp : p ≤ q) : TP L T q := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem congr (h : TP L T p) (e : ∀ x, T x = T' x) : TP L T' p := funext e ▸ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_forall_lt (h : ∀ q, p < q → TP L T q) : TP L T p := by
  intro ε hε
  filter_upwards [h (p + ε/2) (by linarith) _ (half_pos hε)] with n hn
  exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero (L : Layout S X) (p : ℝ) : TP L 0 p := by
  intro ε _
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have e : tpow (0 : X → ℂ) n = 0 := by funext x; simp [tpow_apply, hn.ne']
  rw [e]
  exact ShortSupply.zero ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem const (L : Layout S X) [Finite X] (c : ℂ) : TP L (fun _ => c) 0 :=
  (L.pure_const c).tp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem res [Finite X] (h : TP L T p) (hr : L.Res T M U) : TP M U p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pull [Finite X] (h : TP L T p) {f : Y → X} (hf : M.Local L f) :
    TP M (fun y => T (f y)) p := h.res (Layout.res_pull T hf)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map [Dist S'] (h : TP L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    TP (L.map f) T (c * p) := by
  intro ε hε
  let δ := ε / (c+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : c * δ + δ = ε := by unfold δ; field_simp
  filter_upwards [h δ hδ] with n hn
  replace hn := hn.map f hc hf
  rw [Layout.pow, Layout.map_pi, ← mul_assoc, mul_add] at hn
  exact hn.mono (by gcongr; linarith) (by gcongr; linarith [mul_nonneg hc hδ.le])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul [Finite X] (h : TP L T p) (k : TP L T' q) :
    TP L (fun x => T x * T' x) (p + q) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  have e : tpow (fun x => T x * T' x) n = fun x => tpow T n x * tpow T' n x := by
    funext x; simp [tpow_apply, Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tmul [Finite X] [Finite Y] (h : TP L T p) (k : TP M U q) :
    TP (L.prod M) (tmul T U) (p + q) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smul [Finite X] (h : TP L T p) (c : ℂ) : TP L (c • T) p :=
  ((const L c).mul h).mono (zero_add p).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, TP L (T i) (p i)) :
    TP L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L 1
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, TP (L i) (T i) (p i)) :
    TP (Layout.pi L) (tpi T) (∑ i, p i) :=
  prod (fun i _ => (h i).pull (Layout.local_eval L i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tpow [Finite X] (h : TP L T p) (n : ℕ) :
    TP (L.pow n) (tpow T n) (n * p) := by
  simpa using tpi (fun _ : Fin n => h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem contract [Finite X] [Fintype Y] {V : X × Y → ℂ} (h : TP (L.prod M) V p) :
    TP L (fun x => ∑ y, V (x,y)) p :=
  h.res (L.res_contract M V)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trace [Finite X] [Fintype Y] {s t : S} {V : X × Y × Y → ℂ}
    (h : TP (L.prod (Layout.wire s t Y)) V p) :
    TP L (fun x => ∑ y, V (x,y,y)) (p + dist s t * bits Y) := by
  refine (h.mul ((tp_wire s t Y).pull (L.local_snd _))).contract.congr (fun x => ?_)
  classical
  simp [wire,Fintype.sum_prod_type]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem send [Finite X] [Finite Y] {s t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) {g : X → Y} (hg : L.At s g) :
    TP L (fun x => V (x, g x)) (p + dist s t * bits Y) := by
  let := Fintype.ofFinite Y
  have hf : (L.prod (Layout.atom t Y)).Local (Layout.wire s t Y)
      (fun u => (g u.1,u.2)) :=
    (hg.local_atom.comp (L.local_fst _)).prod (L.local_snd _)
  refine (h.mul ((tp_wire s t Y).pull hf)).contract.congr (fun x => ?_)
  classical
  simp [wire]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem move [Finite X] [Finite Y] {t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) (s : S) :
    TP (L.prod (Layout.atom s Y)) V (p + dist s t * bits Y) := by
  let M := L.prod (Layout.atom s Y)
  have hf : (M.prod (Layout.atom t Y)).Local (L.prod (Layout.atom t Y))
      (fun u => (u.1.1,u.2)) := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hg : M.At s Prod.snd := fun _ _ h => h.2 rfl
  exact (h.pull hf).send hg
end TP
namespace Width
variable {A B : Set S}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (h : Width A p) (hp : p ≤ q) : Width A q where
  nonneg := h.nonneg.trans hp
  tp f hf X := (h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subset (h : Width A p) (hB : B ⊆ A) : Width B p where
  nonneg := h.nonneg
  tp f hf X := h.tp f (fun i => hB (hf i)) X
end Width
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TP.sum_res [Finite X] [Finite Y] (h : TP L T p)
    {I : Type} [Fintype I] {U : I → Y → ℂ} {w : ℝ}
    (hw : Width (L.supp ∪ M.supp) w)
    (hr : ∀ i, L.Res T M (U i)) :
    TP M (fun y => ∑ i, U i y) (p + w * bits I) := by
  let s := (L.finite_supp.union M.finite_supp).toFinset
  have he : (s : Set S) = L.supp ∪ M.supp := by simp [s]
  have hw' := hw.tp (fun i : s => (i:S))
    (by rw [← he]; exact fun i => i.property) I
  exact (h.tmul hw').res
    (Layout.res_sum_shared s
      (by rw [he]; exact Set.subset_union_left)
      (by rw [he]; exact Set.subset_union_right) hr)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end Source203
section Source204
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S X Y I : Type} [Dist S] {L : Layout S X} {T : X → ℂ}
variable {p q r d : ℝ}
namespace ShortSupply
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem congr (h : ShortSupply L T p r) {U : X → ℂ} (e : ∀ x, T x = U x) :
    ShortSupply L U p r := funext e ▸ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p r : I → ℝ}
    (h : ∀ i ∈ s, ShortSupply L (T i) (p i) (r i)) :
    ShortSupply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply.short
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, ShortSupply L (T i) p r) :
    ShortSupply L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold ShortSupply at h
  choose J fin U hc hu he using h
  refine ⟨Σ i, J i, inferInstance, fun a => U a.1 a.2, ?_, fun a => hu a.1 a.2, ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ ∑ _i : I, (2:ℝ)^r := Finset.sum_le_sum (fun i _ => hc i)
      _ = (Fintype.card I : ℝ) * _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits _) (by positivity)
  · funext x
    simp only [Fintype.sum_sigma, he, Finset.sum_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem format [Finite X] (L : Layout S X) (T : X → ℂ) :
    ShortSupply L T 0 (bits X) := by
  classical
  let := Fintype.ofFinite X
  let U (i x : X) := T i * (if x = i then (1 : ℂ) else 0)
  refine ⟨X, inferInstance, U, card_le_rpow_bits _, ?_, ?_⟩
  · exact fun i => ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).supply
  · funext x; simp [U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pow_add [Finite X] {m n : ℕ}
    (h : ShortSupply (L.pow m) (tpow T m) p r)
    (k : ShortSupply (L.pow n) (tpow T n) q d) :
    ShortSupply (L.pow (m+n)) (tpow T (m+n)) (p+q) (r+d) := by
  have hf : (L.pow (m+n)).Local (L.pow m) (fun x i => x (Fin.castAdd n i)) :=
    fun _ _ _ e i => e _
  have hg : (L.pow (m+n)).Local (L.pow n) (fun x i => x (Fin.natAdd m i)) :=
    fun _ _ _ e i => e _
  exact ((h.pull hf).mul (k.pull hg)).congr
    (fun x => (Fin.prod_univ_add (fun i => T (x i))).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pow_mul [Finite X] {m n : ℕ}
    (h : ShortSupply ((L.pow n).pow m) (tpow (tpow T n) m) p r) :
    ShortSupply (L.pow (m*n)) (tpow T (m*n)) p r := by
  have hf : (L.pow (m*n)).Local ((L.pow n).pow m)
      (fun x i j => x (finProdFinEquiv (i,j))) :=
    fun _ _ _ e i j => e _
  refine (h.pull hf).congr (fun x => ?_)
  simpa only [Fintype.prod_prod_type,tpow_apply] using
    (finProdFinEquiv.prod_comp (fun i => T (x i)))
end ShortSupply
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Rate (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Rate.mono (h : Rate L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    Rate L T q d := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, fun n => (h n).mono (by gcongr) (by gcongr)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shortSupply_initial [Finite X] (L : Layout S X) (T : X → ℂ)
    (p r : ℝ) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i < n,
      ShortSupply (L.pow i) (tpow T i) (p*i+c) (r*i+c) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih
    let x := - (p*n)
    let y := bits (Fin n → X) - r*n
    let z := max c (max x y)
    have hcz : c ≤ z := le_max_left ..
    refine ⟨z,hc.trans hcz,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact (h i hi).mono (by gcongr) (by gcongr)
    · have hx : x ≤ z := le_max_of_le_right (le_max_left ..)
      have hy : y ≤ z := le_max_of_le_right (le_max_right ..)
      unfold x at hx
      unfold y at hy
      exact (ShortSupply.format ..).mono (by linarith) (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TP.rate [Finite X] (h : TP L T p) (ε : ℝ) (hε : 0 < ε) :
    Rate L T (p+ε) ε := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (h ε hε)
  obtain ⟨c,hc,h⟩ := shortSupply_initial L T (p+ε) ε n
  refine ⟨c,fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact h i hi
  · exact (hn i hi).mono (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TP.of_rate (h : ∀ ε : ℝ, 0 < ε → Rate L T (p+ε) ε) : TP L T p := by
  intro ε hε
  obtain ⟨c,h⟩ := h _ (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ)
      (Filter.eventually_ge_atTop (c / (ε/2)))] with n hn
  have hcn : c ≤ n * (ε/2) := (div_le_iff₀ (half_pos hε)).mp hn
  exact (h n).mono (by linarith) (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Rate.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : Rate (L.pow m) (tpow T m) (p*m) (r*m)) :
    Rate L T p r := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,_,k⟩ := shortSupply_initial L T p r m
  refine ⟨c+d,?_⟩
  intro n
  obtain ⟨a,b,hb,rfl⟩ : ∃ a b, b < m ∧ n = a*m + b :=
    ⟨_,_, Nat.mod_lt n hm, (Nat.div_add_mod' n m).symm⟩
  push_cast
  exact ((h a).pow_mul.pow_add (k b hb)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TP.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : TP (L.pow m) (Tensor.tpow T m) (m * p)) : TP L T p := by
  refine TP.of_rate (fun ε hε => Rate.of_tpow hm ?_)
  exact (h.rate (ε * m) (by positivity)).mono (le_of_eq (by ring)) le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ShortSupply.word [Finite X] [Fintype I]
    {Tp : I → X → ℂ} {p r c : I → ℝ}
    (h : ∀ i (n : ℕ),
      ShortSupply (L.pow n) (tpow (Tp i) n) (p i*n + c i) (r i*n + c i))
    {n : ℕ} (f : Fin n → I) :
    ShortSupply (L.pow n) (tpi fun j => Tp (f j))
      ((∑ j, p (f j)) + ∑ i, c i) ((∑ j, r (f j)) + ∑ i, c i) := by
  classical
  let V (i : I) (x : Fin n → X) := ∏ j : {j // f j = i}, Tp (f j.val) (x j)
  have hi (i : I) :
      ShortSupply (L.pow n) (V i)
        ((∑ j : {j // f j = i}, p (f j.val)) + c i)
        ((∑ j : {j // f j = i}, r (f j.val)) + c i) := by
    let m := Fintype.card {j // f j = i}
    let e : Fin m ≃ {j // f j = i} := (Fintype.equivFin _).symm
    have ha : (L.pow n).Local (L.pow m) (fun x j => x (e j)) :=
      fun _ _ _ k j => k _
    have hz (d : I → ℝ) : ∑ j : {j // f j = i}, d (f j.val) = d i*m := by
      simp [show ∀ j : {j // f j = i}, f j.val = i from Subtype.property, m, mul_comm]
    rw [hz,hz]
    exact ((h i m).pull ha).congr (fun x =>
      Fintype.prod_equiv e _ _ (fun j => by rw [(e j).property]))
  have z := ShortSupply.prod (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => p (f j)),
      Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => r (f j))] at z
  exact z.congr (fun x => Fintype.prod_fiberwise f (fun j => Tp (f j) (x j)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Rate.sum [Finite X] [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, Rate L (T i) p r) :
    Rate L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold Rate at h
  obtain ⟨c,h⟩ := Classical.axiomOfChoice h
  refine ⟨∑ i, c i, fun n => ?_⟩
  have hw (f : Fin n → I) :
      ShortSupply (L.pow n) (tpi fun j => T (f j)) (p*n + ∑ i, c i) (r*n + ∑ i, c i) := by
    simpa [mul_comm] using
      ShortSupply.word (p := fun _ => p) (r := fun _ => r) (c := c) h f
  have hz := ShortSupply.sum hw
  rw [bits_fun, Nat.card_fin] at hz
  exact (hz.mono le_rfl (le_of_eq (by ring))).congr
    (fun x => (Fintype.prod_sum (fun j i => T i (x j))).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tp_of_blocks [Finite X]
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → ℂ),
        0 < n ∧ bits I ≤ ε * n ∧
        (∀ i, TP (L.pow n) (U i) ((p+ε)*n)) ∧
        (∀ x, tpow T n x = ∑ i, U i x)) :
    TP L T p := by
  refine TP.of_rate (fun ε hε => ?_)
  obtain ⟨n,I,inst,U,hn,hI,hu,e⟩ := h _ (half_pos hε)
  refine Rate.of_tpow hn ?_
  rw [funext e]
  exact (Rate.sum (fun i => (hu i).rate (ε/2*n) (by positivity))).mono
    (le_of_eq (by ring)) (by linarith)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end Source204
section Source205
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {I : Type} {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wordType (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem perm_of_wordType_eq {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, g (e j) = f j := by
  classical
  have hc (i : I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩
open Filter in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_poly_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (↑(n+1 : ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n) := by
  let r := (2:ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he : ∀ᶠ m : ℕ in atTop, (m:ℝ)^k / r^m ≤ 1/r :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
  have h := (div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
  rwa [pow_succ', ← mul_assoc, one_div, inv_mul_cancel₀ hr0.ne', one_mul,
       show r = (2:ℝ)^ε from rfl, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h
open Filter in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_bits_types (I : Type) [Finite I] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bits (I → Fin (n+1)) ≤ ε*n := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bits_wordType_fiber [Fintype I] (f : Fin n → I)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j, ℓ (f j) := by
  classical
  let len (g : Fin n → I) := ∑ j, ℓ (g j)
  let W (g : Fin n → I) := (2:ℝ)^(-len g)
  have hw : ∑ g, W g ≤ 1 := by
    calc
      _ = ∑ g : Fin n → I, ∏ j, (2:ℝ)^(-ℓ (g j)) := by
        simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), Finset.sum_neg_distrib]
      _ = (∑ i, (2:ℝ)^(-ℓ i))^n := by
        simpa using (Fintype.prod_sum (fun (_ : Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _ := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a : I → Fin (n+1)) := ∑ g : {g // wordType g = a}, W g
  have ha : weight (wordType f) ≤ 1 := by
    have hsum : ∑ a, weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a) : 0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g : {g // wordType g = wordType f}) : W g = W f := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
    have : len g = len f := Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
  have : Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha
variable {S X : Type} [Dist S] {L : Layout S X}
omit [Dist S] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem res_of_wordType_eq [Finite X] {f g : Fin n → I} (h : wordType f = wordType g)
    (L : Layout S X) (T : I → X → ℂ) :
    (L.pow n).Res (tpi fun j => T (f j)) (L.pow n) (tpi fun j => T (g j)) := by
  obtain ⟨e,he⟩ := perm_of_wordType_eq h
  have ha : (L.pow n).Local (L.pow n) (fun x j => x (e j)) := fun _ _ _ h j => h _
  have eq : (fun x => tpi (fun j => T (f j)) (fun j => x (e j))) =
      tpi (fun j => T (g j)) := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.res_pull _ ha
variable [Finite X] {w p q : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tp_sum_length [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1)
    (h : ∀ i, TP L (T i) (p - w * ℓ i)) :
    TP L (fun x => ∑ i, T i x) p := by
  classical
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n,hn,hcard⟩ :=
    ((Filter.eventually_gt_atTop 0).and (eventually_bits_types I hε)).exists
  let U (f : Fin n → I) := tpi (fun j => T (f j))
  let V (a : I → Fin (n+1)) (x : Fin n → X) :=
    ∑ f : {f // wordType f = a}, U f x
  refine ⟨n, I → Fin (n+1), inferInstance, V, hn, hcard, ?_, ?_⟩
  · intro a
    rcases isEmpty_or_nonempty {f // wordType f = a} with he | hne
    · exact (TP.zero _ _).congr (fun x => by simp [V])
    obtain ⟨⟨f,rfl⟩⟩ := hne
    have hu := TP.tpi (fun j => h (f j))
    have hw' : Width ((L.pow n).supp ∪ (L.pow n).supp) w :=
      hw.subset (Set.union_subset (L.supp_pow n) (L.supp_pow n))
    have hv := hu.sum_res hw' (fun g : {g // wordType g = wordType f} =>
      res_of_wordType_eq g.property.symm L T)
    refine hv.mono ?_
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f ℓ hℓ) hw.nonneg,
                   mul_nonneg hε.le (Nat.cast_nonneg n)]
  · intro x
    exact (Fintype.prod_sum (fun j i => T i (x j))).trans
      (Fintype.sum_fiberwise wordType (fun f => U f x)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TP.sum [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i, TP L (T i) p) :
    TP L (fun x => ∑ i, T i x) (p + w * bits I) := by
  refine tp_sum_length hw (fun _ => bits I) ?_ (fun i => (h i).mono (by linarith))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TP.sum_sharp [Fintype I] {T : I → X → ℂ} {p : I → ℝ}
    (hw : Width L.supp w) (hw0 : 0 < w)
    (h : ∀ i, TP L (T i) (p i))
    (hq : ∑ i, (2:ℝ)^(p i/w) ≤ (2:ℝ)^(q/w)) :
    TP L (fun x => ∑ i, T i x) q := by
  refine tp_sum_length hw (fun i => q/w - p i/w) ?_ (fun i => (h i).mono ?_)
  · simp only [neg_sub, Real.rpow_sub (by norm_num : (0:ℝ)<2), ← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hq
  · exact le_of_eq (by field_simp; ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TP.sum_finset {s : Finset I} {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i ∈ s, TP L (T i) p) :
    TP L (fun x => ∑ i ∈ s, T i x) (p + w * Real.logb 2 s.card) := by
  have h' := TP.sum hw (fun i : s => h i i.property)
  rw [bits_eq, Fintype.card_coe] at h'
  exact h'.congr (fun x =>
    (s.sum_subtype (p := (· ∈ s)) (fun _ => Iff.rfl) (fun i => T i x)).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TP.add {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T + U) (max p q + w) := by
  let V (i : Bool) := if i then T else U
  have hv : ∀ i, TP L (V i) (max p q) := by
    intro i
    cases i
    · exact k.mono (le_max_right ..)
    · exact h.mono (le_max_left ..)
  have z := TP.sum hw hv
  rw [bits_bool,mul_one] at z
  exact z.congr (fun x => by simp [V])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TP.neg {T : X → ℂ} (h : TP L T p) : TP L (-T) p := by
  simpa using h.smul (-1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TP.sub {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T - U) (max p q + w) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg hw
end OAI.NumberTheory.Transcendence.Tensor
end
end
end Source205
end Port322
namespace Port322
section Source003
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
class ProofSystem (P : Type*) (K : outParam (Type*)) [outParam (Field K)] where
  abv : P → AbsoluteValue K ℝ
  IsArch : P → Prop
  nonarch (v : P) : ¬ IsArch v → IsNonarchimedean (abv v)
  mean : (P → ℝ) → ℝ
  light : (P → ℝ) → Prop
export ProofSystem (abv IsArch mean)
variable {P K : Type*} [Field K] [ProofSystem P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Light (f : P → ℝ) : Prop := ProofSystem.light f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def arch (v : P) (c : ℝ) : ℝ := if IsArch v then c else 0
class Laws (P : Type*) {K : outParam (Type*)} [outParam (Field K)] [outParam (ProofSystem P K)] : Prop where
  light_arch (c : ℝ) : Light fun v : P => arch v c
  light_log (x : K) : Light fun v : P => log (abv v x)
  light_of_le {f g : P → ℝ} (hg : Light g)
    (h : ∀ v, |f v| ≤ |g v|) : Light f
  light_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    Light fun v => f v + g v
  light_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    Light fun v => c * f v
  mean_arch (c : ℝ) : mean (fun v : P => arch v c) = c
  product_formula (x : K) : mean (fun v : P => log (abv v x)) = 0
  mean_mono {f g : P → ℝ} (hf : Light f) (hg : Light g)
    (h : ∀ v, f v ≤ g v) : mean f ≤ mean g
  mean_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    mean (fun v => f v + g v) = mean f + mean g
  mean_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    mean (fun v => c * f v) = c * mean f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure IsSeminorm (v : P) (g : V → ℝ) : Prop where
  /- field -/ nonneg (x) : 0 ≤ g x
  /- field -/ add_le (x y) : g (x + y) ≤ g x + g y
  /- field -/ smul (a : K) (x) : g (a • x) = abv v a * g x
  /- field -/ nonarch : ¬ IsArch v → IsNonarchimedean g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure IsGauge (v : P) (g : V → ℝ) : Prop extends IsSeminorm v g where
  bound (f : V →ₗ[K] K) : ∃ C : ℝ, ∀ x, abv v (f x) ≤ C * g x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Good (g : P → V → ℝ) : Prop where
  seminorm (v) : IsSeminorm v (g v)
  upper (x) : ∃ E, Light E ∧ ∀ v, g v x ≤ exp (E v)
  lower (f : V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x, abv v (f x) ≤ exp (E v) * g v x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def height (g : P → V → ℝ) (x : V) : ℝ := mean fun v => log (g v x)
variable {ι : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def frameCost [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b a : Basis ι K V) : ℝ :=
  (∑ i, log (g (a i))) - log (abv v (b.det a))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def logDet [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b : Basis ι K V) : ℝ :=
  ⨅ a, frameCost v g b a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cost (g : P → V → ℝ) : ℝ :=
  if _ : FiniteDimensional K V then mean fun v => logDet v (g v) (Module.finBasis K V)
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sup (v : P) (x : ι → K) : ℝ := ⨆ i, abv v (x i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def test (v : P) (f : V →ₗ[K] (ι → K)) (x : V) : ℝ := sup v (f x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def quotient (g : V → ℝ) (p : V →ₗ[K] W) (y : W) : ℝ :=
  sInf (g '' {x | p x = y})
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def copies (g : V → ℝ) (x : ι → V) : ℝ := ⨆ i, g (x i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tensor (v : P) (g : V → ℝ) (h : W → ℝ) (z : V ⊗[K] W) : ℝ :=
  sSup { a | ∃ r, IsSeminorm v r ∧ (∀ x y, r (x ⊗ₜ y) ≤ g x * h y) ∧ r z = a }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def dual (v : P) (g : V → ℝ) (f : V →ₗ[K] K) : ℝ :=
  ⨆ x, abv v (f x) / g x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Detect (g : P → V → ℝ) (E : P → ℝ) : Prop :=
  ∀ S : Submodule K V, S ≠ ⊥ →
    ∃ f : V →ₗ[K] K, (∃ x ∈ S, f x ≠ 0) ∧
      ∀ v, ∀ x ∈ S, abv v (f x) ≤ exp (E v) * g v x
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end Source003
section Source004
section
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FinPlace := HeightOneSpectrum (𝓞 K)
inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)
variable {K}
variable {L : Type*} [Field L] [NumberField L]
namespace FinPlace
variable (v : FinPlace K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev place : Place K := .fin v
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma place_eq : v.place = Place.fin v := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e : ℕ := v.asIdeal.ramificationIdx ℤ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def f : ℕ := v.asIdeal.inertiaDeg ℤ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def deg : ℕ := v.e * v.f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma e_pos : 0 < v.e := v.asIdeal.ramificationIdx_pos ℤ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma f_pos : 0 < v.f := v.asIdeal.inertiaDeg_pos ℤ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def abv : AbsoluteValue K ℝ := {
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  , add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w
omit [NumberField K] [NumberField L] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_asIdeal (g : K →+* L) (w : FinPlace L) :
    (w.comap g).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom g) := rfl
omit [NumberField K] [NumberField L] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm
end FinPlace
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}
variable {p : ℕ}
namespace PPlace
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def place (v : PPlace K p) : Place K := .fin v.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by rw [FinPlace.resPrime_comap, w.property]⟩
end PPlace
namespace Place
variable (v : Place K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def IsInf : Prop := v.base = none
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)
section
variable (w : InfinitePlace K) (z : FinPlace K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_inf : (inf w).abv = w.val := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma deg_fin : (fin z).deg = z.deg := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma base_inf : (inf w).base = none := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma base_fin : (fin z).base = some z.resPrime := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isInf_inf : (inf w).IsInf := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finPlace_eq : z.place = fin z := rfl
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf w => exact (h (isInf_inf w)).elim
  | fin w => exact w.isNonarchimedean
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def comap (f : K →+* L) (w : Place L) : Place K := match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)
omit [NumberField K] [NumberField L] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_inf (f : K →+* L) (z : InfinitePlace L) :
    (inf z).comap f = inf (z.comap f) := rfl
omit [NumberField K] [NumberField L] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_fin (f : K →+* L) (z : FinPlace L) :
    (fin z).comap f = fin (z.comap f) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma base_comap (f : K →+* L) (w : Place L) :
    (w.comap f).base = w.base := by
  cases w <;> simp [comap, base, FinPlace.resPrime_comap]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isInf_comap (f : K →+* L) (w : Place L) :
    (w.comap f).IsInf ↔ w.IsInf := by
  simp [IsInf, base_comap]
end Place
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x
namespace Place
variable (v : Place K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_one_lt_abv : ∃ x, 1 < v.abv x := by
  cases v with
  | inf w =>
    refine ⟨((2:ℕ):K), ?_⟩
    change 1 < w _
    rw [InfinitePlace.map_natCast]
    norm_num
  | fin w =>
    refine ⟨(w.resPrime.val : K)⁻¹, ?_⟩
    have h := (w.abv_lt_one_iff _).mpr w.resPrime_mem
    have h0 := w.resPrime.property.ne_zero
    change 1 < w.abv ((w.resPrime.val : K)⁻¹)
    rw [map_inv₀, one_lt_inv₀]
    · simpa using h
    · exact w.abv.pos (by exact_mod_cast h0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Completion where
  toRaw : AbsoluteValue.Completion v.abv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev completionNormedField : NormedField v.Completion :=
  letI : NormedField v.Completion := v.completionEquivRaw.normedField
  let e : v.Completion ≃+* v.abv.Completion :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K v.abv.Completion q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def completionEquiv :
    letI := @completionNormedField
    v.Completion ≃+* v.abv.Completion :=
  letI := @completionNormedField
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev completionAlgebra :
    letI := @completionNormedField
    Algebra K v.Completion :=
  letI := @completionNormedField
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma completionCharZero :
    letI := @completionNormedField
    letI := @completionAlgebra
    CharZero v.Completion :=
  letI := @completionNormedField
  letI := @completionAlgebra
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma completionEquiv_isometry :
    letI := @completionNormedField
    Isometry v.completionEquiv :=
  letI := @completionNormedField
  Isometry.of_dist_eq fun _ _ => rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma completionCompleteSpace :
    letI := @completionNormedField
    CompleteSpace v.Completion :=
  letI := @completionNormedField
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_algebraMap (x : K) :
    letI := @completionNormedField
    letI := @completionAlgebra
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  letI := @completionNormedField
  letI := @completionAlgebra
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma denseRange_algebraMap :
    letI := @completionNormedField
    letI := @completionAlgebra
    DenseRange (algebraMap K v.Completion) := by
  let _cnf := v.completionNormedField
  let _ca := v.completionAlgebra
  let e : UniformSpace.Completion (WithAbs v.abv) ≃ᵢ v.Completion :=
    (AbsoluteValue.Completion.isometryEquiv v.abv).symm.trans
      ⟨v.completionEquiv.symm.toEquiv, Isometry.of_dist_eq fun _ _ => rfl⟩
  have h := e.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y, rfl⟩
  exact ⟨y.ofAbs, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev completionNontriviallyNormedField :
    letI := @completionNormedField
    letI := @completionAlgebra
    NontriviallyNormedField v.Completion :=
  letI := @completionNormedField
  letI := @completionAlgebra
  ⟨by
    obtain ⟨x, hx⟩ := v.exists_one_lt_abv
    exact ⟨algebraMap K v.Completion x, by rwa [v.norm_algebraMap]⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isUltrametricDist (h : ¬v.IsInf) :
    letI := @completionNormedField
    letI := @completionAlgebra
    IsUltrametricDist v.Completion := by
  let _cnf := v.completionNormedField
  let _ca := v.completionAlgebra
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma completionUltraFin (z : FinPlace K) :
    letI := @completionNormedField
    IsUltrametricDist (fin z).Completion :=
  letI := @completionNormedField
  (fin z).isUltrametricDist (not_isInf_fin z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma completionUltraP (z : PPlace K p) :
    letI := @completionNormedField
    IsUltrametricDist z.place.Completion :=
  letI := @completionNormedField
  completionUltraFin z.val
section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)
include hf
omit [CompleteSpace F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def extend :
    letI := @completionNormedField
    v.Completion →+* F :=
  letI := @completionNormedField
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp
      ((AbsoluteValue.Completion.toCompletion (v := v.abv)).comp v.completionEquiv.toRingHom)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma extend_isometry :
    letI := @completionNormedField
    Isometry (v.extend f hf) :=
  letI := @completionNormedField
  (v.isometry_comp_withAbs f hf).completion_extension.comp
    ((AbsoluteValue.Completion.isometry_toCompletion v.abv).comp v.completionEquiv_isometry)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma extend_apply (x : K) :
    letI := @completionNormedField
    letI := @completionAlgebra
    v.extend f hf (algebraMap K v.Completion x) = f x :=
  letI := @completionNormedField
  letI := @completionAlgebra
  UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_extend (x : v.Completion) :
    letI := @completionNormedField
    ‖v.extend f hf x‖ = ‖x‖ := by
  let _cnf := v.completionNormedField
  simpa using (v.extend_isometry f hf).dist_eq x 0
end
end Place
namespace PPlace
variable (v : PPlace K p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_place : v.place.abv = v.val.abv := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma deg_place : v.place.deg = v.val.deg := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma base_place : v.place.base = some v.val.resPrime := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end Source004
section Source005
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Module (Basis finrank)
open scoped Classical
variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lowSpan (S : Set V) (h : V → ℝ) (t : ℝ) : Submodule K V :=
  Submodule.span K {x ∈ S | h x ≤ t}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def minimum (S : Set V) (h : V → ℝ) (i : ℕ) : ℝ :=
  sInf {t | i < finrank K (lowSpan K S h t)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure DiscreteCost (S : Set V) (h : V → ℝ) : Prop where
  span : Submodule.span K S = ⊤
  finite (t : ℝ) : (h '' {x ∈ S | h x ≤ t}).Finite
end OAI.NumberTheory.Transcendence.Arith
end
end
end Source005
section Source006
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical
universe u v
variable {K : Type u} [Field K] [NumberField K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev placeSystem : ProofSystem (Place K) K where
  abv := Place.abv
  IsArch := Place.IsInf
  nonarch := Place.isNonarchimedean
  mean f := ∑ᶠ v, v.weight * f v
  light := Function.HasFiniteSupport
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abv_place (w : Place K) : letI := @placeSystem.{u}; abv w = w.abv := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isArch_place (w : Place K) : letI := @placeSystem.{u}; IsArch w ↔ w.IsInf := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_place (f : Place K → ℝ) :
    letI := @placeSystem.{u}
    mean f = ∑ᶠ w, w.weight * f w := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem light_place (f : Place K → ℝ) :
    letI := @placeSystem.{u}
    Light f ↔ Function.HasFiniteSupport f := Iff.rfl
variable {V : Type v}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ball (g : Place K → V → ℝ) (t : ℝ) : Set V :=
  letI := @placeSystem.{u}
  {x | ∀ w, g w x ≤ exp (arch w t)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_ball {g : Place K → V → ℝ} {t : ℝ} {x : V} :
    letI := @placeSystem.{u}
    x ∈ ball g t ↔ ∀ w, g w x ≤ exp (arch w t) := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Rounds (g : Place K → V → ℝ) (E : Place K → ℝ) : Prop where
  light : letI := @placeSystem.{u}; Light E
  nonneg (w) : 0 ≤ E w
  up (w : Place K) (hw : ¬ w.IsInf) (x : V) :
    ∃ a : K, g w x ≤ w.abv a ∧ w.abv a ≤ exp (E w) * g w x
variable [AddCommGroup V] [Module K V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev minHeight (g : Place K → V → ℝ) : ℕ → ℝ :=
  letI := @placeSystem.{u}
  minimum K Set.univ (height g)
variable (K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def spanLoss : ℝ :=
  max 0 (sInf {t | 0 ≤ t ∧ ∃ b : Basis (Fin (finrank ℚ K)) ℚ K,
    (∀ i, IsIntegral ℤ (b i)) ∧ ∀ w : NumberField.InfinitePlace K,
      (∑ i, w (b i)) ≤ exp t})
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fieldLoss : ℝ :=
  100 + |log (NumberField.discr K)| / finrank ℚ K + spanLoss K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spanLoss_nonneg : 0 ≤ spanLoss K := le_max_left ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fieldLoss_ge : 100 ≤ fieldLoss K :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (spanLoss_nonneg _)
variable {K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def loss (n : ℕ) (E : Place K → ℝ) : ℝ :=
  letI := @placeSystem.{u}
  fieldLoss K + mean E + 4 * log ((n : ℝ) + 1)
class ScalarCover : Prop where
  cover {K : Type u} [Field K] [NumberField K] {R : Place K → ℝ} (hR : letI := @placeSystem.{u}; Light R)
    (hfinite : ∀ w : Place K, ¬ w.IsInf → ∃ a : K, w.abv a = exp (R w))
    (hmean : letI := @placeSystem.{u}; fieldLoss K ≤ mean R) (c : Place K → K) (hc : Function.HasFiniteSupport c) :
    ∃ a : K, a ≠ 0 ∧ ∀ w, w.abv (a - c w) ≤ exp (R w)
class MinkowskiLaws : Prop where
  finite {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : letI := @placeSystem.{u}; Good g) (t : ℝ) :
    (ball g t).Finite
  height_le {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : letI := @placeSystem.{u}; Good g) {t : ℝ} {x : V}
    (hx : x ∈ ball g t) (hne : x ≠ 0) : letI := @placeSystem.{u}; height g x ≤ t
  represent {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : letI := @placeSystem.{u}; Good g) {E : Place K → ℝ} (hE : Rounds g E)
    (x : V) :
    letI := @placeSystem.{u}
    ∃ a : K, a ≠ 0 ∧ a • x ∈ ball g (height g x + fieldLoss K + mean E)
  discrete {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : letI := @placeSystem.{u}; Good g) :
    letI := @placeSystem.{u}
    DiscreteCost K Set.univ (height g)
  sum_minHeight {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : letI := @placeSystem.{u}; Good g) {E : Place K → ℝ} (hE : Rounds g E) :
    letI := @placeSystem.{u}
    (∑ i ∈ Finset.range (finrank K V), minHeight g i) - cost g ∈
      Set.Icc 0 (finrank K V * loss (finrank K V) E)
  log_count {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : letI := @placeSystem.{u}; Good g) {E : Place K → ℝ} (hE : Rounds g E)
    (t : ℝ) :
    |log (ball g t).ncard / finrank ℚ K -
        ∑ i ∈ Finset.range (finrank K V), max 0 (t - minHeight g i)| ≤
      finrank K V * loss (finrank K V) E
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end Source006
end Port322

