import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.PowerSeries.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part061Horizontal
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part059Exchange
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part060Growth

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Height
section

/-!
# Height calculus for the exchange and bridge

Operations respecting `GateHeight` etc.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open MvPolynomial
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm Kronecker

variable {m n k l ι V : Type*} {b b' : ℝ} {d d' : qbar}
variable {A : Matrix m n (MvPolynomial V qbar)}

theorem C_mem_ints : C d ∈ ints V ↔ IsIntegral ℤ d :=
  C_mem_coeffsSubring

theorem ints_mul {x y : (MvPolynomial V qbar)} (h : C d * x ∈ ints V) (h' : C d' * y ∈ ints V) :
    C (d * d') * (x * y) ∈ ints V := by
  rw [map_mul, mul_mul_mul_comm]
  exact mul_mem h h'

theorem clears_one : Clears 1 A ↔ ∀ i j, A i j ∈ ints V := by
  simp only [Clears, map_one, one_mul]

namespace Clears

theorem zero : Clears d (0 : Matrix m n (MvPolynomial V qbar)) := by
  intro i j
  rw [Matrix.zero_apply, mul_zero]
  exact zero_mem _

theorem one [DecidableEq m] : Clears 1 (1 : Matrix m m (MvPolynomial V qbar)) := by
  refine clears_one.mpr fun i j ↦ ?_
  rw [Matrix.one_apply]
  split
  · exact one_mem _
  · exact zero_mem _

theorem mul_right (h : Clears d A) (h' : IsIntegral ℤ d') : Clears (d * d') A := by
  intro i j
  rw [map_mul, mul_right_comm]
  exact mul_mem (h i j) (C_mem_ints.mpr h')

theorem add {B : Matrix m n (MvPolynomial V qbar)} (h : Clears d A) (h' : Clears d B) :
    Clears d (A + B) := by
  intro i j
  rw [Matrix.add_apply, mul_add]
  exact add_mem (h i j) (h' i j)

theorem sum {s : Finset ι} {A : ι → Matrix m n (MvPolynomial V qbar)} (h : ∀ i ∈ s, Clears d (A i)) :
    Clears d (∑ i ∈ s, A i) := by
  intro i j
  rw [Matrix.sum_apply, Finset.mul_sum]
  exact sum_mem fun t ht ↦ h t ht i j

theorem mul [Fintype n] {B : Matrix n k (MvPolynomial V qbar)} (h : Clears d A) (h' : Clears d' B) :
    Clears (d * d') (A * B) := by
  intro i j
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact sum_mem fun t _ ↦ ints_mul (h i t) (h' t j)

theorem kronecker {B : Matrix k l (MvPolynomial V qbar)} (h : Clears d A) (h' : Clears d' B) :
    Clears (d * d') (A ⊗ₖ B) :=
  fun i j ↦ ints_mul (h i.1 j.1) (h' i.2 j.2)

theorem submatrix (h : Clears d A) (u : k → m) (v : l → n) :
    Clears d (A.submatrix u v) :=
  fun i j ↦ h (u i) (v j)

theorem blockDiagonal [DecidableEq ι] {A : ι → Matrix m n (MvPolynomial V qbar)} (h : ∀ i, Clears d (A i)) :
    Clears d (Matrix.blockDiagonal A) := by
  intro i j
  rw [Matrix.blockDiagonal_apply]
  split
  · exact h _ _ _
  · rw [mul_zero]; exact zero_mem _

end Clears

section
variable {R S F : Type*} [Semiring R] [Semiring S] [FunLike F R S] [RingHomClass F R S]

theorem mapMat_kronecker (f : F) (A : Matrix m n R) (B : Matrix k l R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f :=
  Matrix.ext fun i j ↦ map_mul f (A i.1 j.1) (B i.2 j.2)

theorem mapMat_sum (f : F) (s : Finset ι) (A : ι → Matrix m n R) :
    (∑ i ∈ s, A i).map f = ∑ i ∈ s, (A i).map f :=
  Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]

end

variable [Fintype m] [Fintype n] [Fintype k] [Fintype l]

namespace House

theorem mono (h : House b A) (hle : b ≤ b') : House b' A :=
  fun σ ↦ (h σ).trans (Real.exp_le_exp.mpr hle)

theorem zero : House b (0 : Matrix m n (MvPolynomial V qbar)) := by
  intro σ
  rw [Matrix.map_zero _ (map_zero _), norm_zero]
  exact (Real.exp_pos _).le

theorem one [DecidableEq m] : House 0 (1 : Matrix m m (MvPolynomial V qbar)) := by
  intro σ
  rw [Matrix.map_one _ (map_zero _) (map_one _), Real.exp_zero]
  exact Matrix.opNorm_one_le

theorem mul {B : Matrix n k (MvPolynomial V qbar)} (h : House b A) (h' : House b' B) :
    House (b + b') (A * B) := by
  intro σ
  rw [Matrix.map_mul, Real.exp_add]
  exact (Matrix.linfty_opNorm_mul ..).trans
    (mul_le_mul (h σ) (h' σ) (norm_nonneg _) (Real.exp_pos _).le)

theorem kronecker {B : Matrix k l (MvPolynomial V qbar)} (h : House b A) (h' : House b' B) :
    House (b + b') (A ⊗ₖ B) := by
  intro σ
  rw [mapMat_kronecker, Real.exp_add]
  exact (Matrix.opNorm_kronecker_le ..).trans
    (mul_le_mul (h σ) (h' σ) (norm_nonneg _) (Real.exp_pos _).le)

theorem submatrix (h : House b A) (u : k → m) {v : l → n} (hv : Function.Injective v) :
    House b (A.submatrix u v) :=
  fun σ ↦ ((A.map (map σ)).opNorm_submatrix_le u hv).trans (h σ)

theorem blockDiagonal [Fintype ι] [DecidableEq ι] {A : ι → Matrix m n (MvPolynomial V qbar)}
    (h : ∀ i, House b (A i)) : House b (Matrix.blockDiagonal A) := by
  intro σ
  rw [Matrix.blockDiagonal_map _ _ (map_zero _)]
  exact Matrix.opNorm_blockDiagonal_le (Real.exp_pos _).le fun i ↦ h i σ

theorem sum {s : Finset ι} {A : ι → Matrix m n (MvPolynomial V qbar)} (h : ∀ i ∈ s, House b (A i))
    (hle : s.card * Real.exp b ≤ Real.exp b') :
    House b' (∑ i ∈ s, A i) := by
  intro σ
  rw [mapMat_sum]
  refine (norm_sum_le ..).trans (le_trans ?_ hle)
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ h i hi σ

end House

namespace Budget

theorem mono (h : Budget b d A) (hle : b ≤ b') : Budget b' d A :=
  ⟨h.den.mono hle, h.clears, h.house.mono hle⟩

theorem height (h : Budget b d A) : GateHeight b A := ⟨d, h⟩

theorem zero (h : Den b d) : Budget b d (0 : Matrix m n (MvPolynomial V qbar)) :=
  ⟨h, .zero, .zero⟩

theorem one [DecidableEq m] : Budget 0 1 (1 : Matrix m m (MvPolynomial V qbar)) :=
  ⟨.one, .one, .one⟩

theorem mul {B : Matrix n k (MvPolynomial V qbar)} (h : Budget b d A) (h' : Budget b' d' B) :
    Budget (b + b') (d * d') (A * B) :=
  ⟨h.den.mul h'.den, h.clears.mul h'.clears, h.house.mul h'.house⟩

theorem kronecker {B : Matrix k l (MvPolynomial V qbar)} (h : Budget b d A) (h' : Budget b' d' B) :
    Budget (b + b') (d * d') (A ⊗ₖ B) :=
  ⟨h.den.mul h'.den, h.clears.kronecker h'.clears, h.house.kronecker h'.house⟩

theorem submatrix (h : Budget b d A) (u : k → m) {v : l → n} (hv : Function.Injective v) :
    Budget b d (A.submatrix u v) :=
  ⟨h.den, h.clears.submatrix u v, h.house.submatrix u hv⟩

theorem blockDiagonal [Fintype ι] [DecidableEq ι] {A : ι → Matrix m n (MvPolynomial V qbar)}
    (hd : Den b d) (h : ∀ i, Budget b d (A i)) : Budget b d (Matrix.blockDiagonal A) :=
  ⟨hd, .blockDiagonal (fun i ↦ (h i).clears), .blockDiagonal (fun i ↦ (h i).house)⟩

theorem sum {s : Finset ι} {A : ι → Matrix m n (MvPolynomial V qbar)}
    (hd : Den b' d) (h : ∀ i ∈ s, Budget b d (A i))
    (hle : s.card * Real.exp b ≤ Real.exp b') :
    Budget b' d (∑ i ∈ s, A i) :=
  ⟨hd, .sum (fun i hi ↦ (h i hi).clears), .sum (fun i hi ↦ (h i hi).house) hle⟩

end Budget

namespace GateHeight

theorem mono (h : GateHeight b A) (hle : b ≤ b') : GateHeight b' A :=
  let ⟨_, h⟩ := h; (h.mono hle).height

theorem zero : GateHeight 0 (0 : Matrix m n (MvPolynomial V qbar)) :=
  (Budget.zero .one).height

theorem one [DecidableEq m] : GateHeight 0 (1 : Matrix m m (MvPolynomial V qbar)) :=
  Budget.one.height

theorem mul {B : Matrix n k (MvPolynomial V qbar)} (h : GateHeight b A) (h' : GateHeight b' B) :
    GateHeight (b + b') (A * B) :=
  let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'
  (h.mul h').height

theorem kronecker {B : Matrix k l (MvPolynomial V qbar)} (h : GateHeight b A) (h' : GateHeight b' B) :
    GateHeight (b + b') (A ⊗ₖ B) :=
  let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'
  (h.kronecker h').height

theorem submatrix (h : GateHeight b A) (u : k → m) {v : l → n} (hv : Function.Injective v) :
    GateHeight b (A.submatrix u v) :=
  let ⟨_, h⟩ := h; (h.submatrix u hv).height

end GateHeight

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.PolyAction.Triangular
section

/-!
# Translation and triangularity

Binomial formula for translation matrices on monomials; top-degree
block depends only on the linear part.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial

variable {σ τ R : Type*} [Fintype σ] [CommSemiring R] {d : ℕ}

section shift
variable [DecidableEq σ]

lemma bind₁_affine_shift (b : σ → R) : bind₁ (affine 1 b) = translate b := by
  ext i
  simp [affine, Matrix.one_apply, add_comm]

lemma coeff_monoEval_affine_shift (b : σ → R) (m n : σ →₀ ℕ) :
    coeff n (monoEval m (affine 1 b)) = (m.choose n : R) * monoEval (m - n) b := by
  rw [← bind₁_monomial_one, bind₁_affine_shift, coeff_translate, hasse_monomial,
    mul_one, eval_monomial]
  rfl

lemma coeff_monoEval_affine_shift_prod (b : σ → R) (m n : σ →₀ ℕ) :
    coeff n (monoEval m (affine 1 b)) =
      ∏ i, (((m i).choose (n i) : R) * b i ^ (m i - n i)) := by
  rw [coeff_monoEval_affine_shift, monoEval_prod, Finsupp.choose_fintype, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  simp [Finsupp.tsub_apply]

lemma affMat_shift_apply (b : σ → R) (m n : Mon σ d) :
    affMat d 1 b m n = (m.val.choose n.val : R) * monoEval (m.val - n.val) b :=
  coeff_monoEval_affine_shift ..

@[simp] lemma affMat_shift_diag (b : σ → R) (m : Mon σ d) :
    affMat d 1 b m m = 1 := by
  simp [affMat_shift_apply]

lemma affMat_shift_eq_zero (b : σ → R) {m n : Mon σ d} (h : ¬ n.val ≤ m.val) :
    affMat d 1 b m n = 0 := by
  rw [affMat_shift_apply, Finsupp.choose_eq_zero_iff.mpr h, Nat.cast_zero, zero_mul]

lemma affMat_shift_of_degree_le (b : σ → R) {m n : Mon σ d}
    (h : m.val.degree ≤ n.val.degree) :
    affMat d 1 b m n = if m = n then 1 else 0 := by
  split_ifs with hmn
  · subst n; rw [affMat_shift_diag]
  apply affMat_shift_eq_zero
  intro hn
  obtain ⟨z, hz⟩ := exists_add_of_le hn
  rw [hz, map_add] at h
  have hz0 := (Finsupp.degree_eq_zero_iff z).mp (show z.degree = 0 by omega)
  rw [hz0, add_zero] at hz
  exact hmn (Mon.ext hz)

end shift

variable [Fintype τ]

lemma affMat_of_degree_le (M : Matrix τ σ R) (b : τ → R) {m : Mon τ d} {n : Mon σ d}
    (h : m.val.degree ≤ n.val.degree) :
    affMat d M b m n = affMat d M 0 m n := by
  classical
  have hmul := affMat_mul d 1 b M 0
  rw [Matrix.one_mul, Matrix.mulVec_zero, zero_add] at hmul
  rw [← hmul, Matrix.mul_apply, Finset.sum_eq_single m]
  · rw [affMat_shift_diag, one_mul]
  · intro k _ hkm
    by_cases hk : affMat d M 0 k n = 0
    · rw [hk, mul_zero]
    rw [affMat_shift_of_degree_le b (h.trans (degree_le_of_affMat hk)), ite_eq_right (Ne.symm hkm),
      zero_mul]
  simp

end OAI.NumberTheory.Transcendence.PolyAction

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Affine
section

/-!
# Affine substitutions on joint clocks and operator filtration

Upper affine substitutions preserve all masks. Their conjugation
action—also for rectangular operators—preserves the filtration, since
for any chosen origin we may change the origin on the other side of the
substitution and just need the support of a linear substitution.

Thus we get gauges. We also give basic operation and base-change lemmas.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Clock

open PolyAction MvPolynomial
open scoped Matrix

variable {I C Y : Type} {R S : Type*}

section
variable [CommSemiring R]
variable {M N : Matrix (Alphabet I C Y) (Alphabet I C Y) R}

namespace Upper

theorem grade_single_le (h : Upper M) (i : I) (c : Option C) {x y} (hxy : M x y ≠ 0) :
    grade i c (Finsupp.single y 1) ≤ grade i c (Finsupp.single x 1) := by
  classical
  cases c with
  | none => simp [totalGrade_single, h.sample_eq hxy]
  | some c =>
    by_cases hy : y = (.inl c, i)
    · subst y; rw [h.scalar_eq hxy]
    · simp [Finsupp.single_apply, hy]

theorem inFlag (h : Upper M) {x y} (hxy : M x y ≠ 0)
    {i : I} {c : C} (hx : InFlag i c x) : InFlag i c y := by
  rcases y with ⟨c' | z, j⟩
  · rwa [h.scalar_eq hxy] at hx
  · change j = i
    rw [← show x.2 = j from h.sample_eq hxy]
    rcases x with ⟨c' | z', j'⟩
    · exact hx.1
    · exact hx

theorem flag_single_le (h : Upper M) (i : I) (c : C) {x y} (hxy : M x y ≠ 0) :
    flag i c (Finsupp.single x 1) ≤ flag i c (Finsupp.single y 1) := by
  classical
  rw [flag_single, flag_single]
  split
  · rename_i hx
    rw [ite_eq_left (h.inFlag hxy hx)]
  · exact Nat.zero_le _

variable [Fintype I] [Fintype C] [Fintype Y]

theorem grade_le_of_affine (h : Upper M) {v : Alphabet I C Y → R} (i : I) (c : Option C)
    {d e : Mon I C Y} (he : e ∈ (monoEval d (affine M v)).support) :
    grade i c e ≤ grade i c d := by
  refine mem_support_monoEval_affine_rel (fun a b ↦ grade i c b ≤ grade i c a)
    le_rfl ?_ (fun _ _ ↦ h.grade_single_le i c) ?_ he
  · intro _ _ _ _ h₁ h₂; rw [map_add, map_add]; exact add_le_add h₁ h₂
  · intro _ _; rw [map_zero]; exact Nat.zero_le _

theorem closedOn (h : Upper M) (k : Clock I C Y) (v : Alphabet I C Y → R) :
    ClosedOn (Idx.val (k := k)) (Idx.val (k := k)) (affine M v) :=
  fun d e he ↦ ⟨⟨e, fun i c ↦ (h.grade_le_of_affine i c he).trans (d.mem i c)⟩, rfl⟩

theorem flag_le_of_linear (h : Upper M) (i : I) (c : C)
    {d e : Mon I C Y} (he : e ∈ (monoEval d (affine M 0)).support) :
    flag i c d ≤ flag i c e := by
  refine mem_support_monoEval_affine_rel (fun a b ↦ flag i c a ≤ flag i c b)
    le_rfl ?_ (fun _ _ ↦ h.flag_single_le i c) (fun _ hn ↦ (hn rfl).elim) he
  intro _ _ _ _ h₁ h₂; rw [map_add, map_add]; exact add_le_add h₁ h₂

end Upper

variable [Fintype I] [Fintype C] [Fintype Y] (k : Clock I C Y)

theorem aff_apply (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R) (v) (d e) :
    k.aff M v d e = coeff d.val (monoEval e.val (affine M v)) := rfl

theorem aff_mul (h : Upper N) (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (v w : Alphabet I C Y → R) :
    k.aff M v * k.aff N w = k.aff (N * M) (N *ᵥ v + w) := by
  rw [aff, aff, aff, ← Matrix.transpose_mul,
    subMat_mul_of_closed Idx.val_injective (h.closedOn k w)]
  simp_rw [bind₁_affine_affine]

theorem aff_map [CommSemiring S] (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (v) (f : R →+* S) :
    (k.aff M v).map f = k.aff (M.map f) (f ∘ v) := by
  rw [aff, Matrix.transpose_map, map_subMat, aff]
  simp_rw [map_affine]

theorem aff_zero_map [CommSemiring S] (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (f : R →+* S) :
    (k.aff M 0).map f = k.aff (M.map f) 0 := by
  rw [aff_map, show f ∘ (0 : Alphabet I C Y → R) = 0 from funext fun _ ↦ map_zero f]

theorem aff_rise (h : Upper M) (v : Alphabet I C Y → R) : Routed RiseRel (k.aff M v) :=
  fun _ _ hne i c ↦ Nat.add_le_add_right
    (h.grade_le_of_affine i c (mem_support_iff.mpr hne)) _

theorem aff_zero_drop (h : Upper M) : Routed (DropRel 0) (k.aff M 0) :=
  fun _ _ hne i c ↦ h.flag_le_of_linear i c (mem_support_iff.mpr hne)

theorem shift_mul_aff (h : Upper M) (u v : Alphabet I C Y → R) :
    k.shift u * k.aff M v = k.aff M (M *ᵥ u + v) := by
  classical
  rw [shift_eq, aff_mul _ h, Matrix.mul_one]

theorem aff_mul_shift (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (v u : Alphabet I C Y → R) :
    k.aff M v * k.shift u = k.aff M (v + u) := by
  classical
  rw [shift_eq, aff_mul _ Upper.one, Matrix.one_mul, Matrix.one_mulVec]

theorem aff_comm_shift (h : Upper M) (v) {u : Alphabet I C Y → R}
    (hu : ∀ y i, u (.inr y, i) = 0) :
    k.aff M v * k.shift u = k.shift u * k.aff M v := by
  rw [aff_mul_shift, shift_mul_aff _ h, h.mulVec_eq hu, add_comm]

theorem shift_mul (u v : Alphabet I C Y → R) :
    k.shift u * k.shift v = k.shift (u + v) := by
  classical
  rw [k.shift_eq u, aff_mul_shift, shift_eq]

theorem shift_map [CommSemiring S] (u : Alphabet I C Y → R) (f : R →+* S) :
    (k.shift u).map f = k.shift (f ∘ u) := by
  classical
  rw [shift_eq, aff_map, Matrix.map_one _ (map_zero f) (map_one f), shift_eq]

theorem shift_rise (u : Alphabet I C Y → R) : Routed RiseRel (k.shift u) := by
  classical
  rw [shift_eq]
  exact aff_rise _ Upper.one _

theorem shift_apply (u : Alphabet I C Y → R) (d e : k.Idx) :
    k.shift u d e = (e.val.choose d.val : R) * monoEval (e.val - d.val) u := by
  classical
  rw [shift_eq, aff_apply]
  exact coeff_monoEval_affine_shift ..

theorem shift_zero_row (u : Alphabet I C Y → R) (e : k.Idx) :
    k.shift u 0 e = monoEval e.val u := by
  simp [shift_apply]

theorem shift_eq_zero (u : Alphabet I C Y → R) {d e : k.Idx} (h : ¬d.val ≤ e.val) :
    k.shift u d e = 0 := by
  rw [shift_apply, Finsupp.choose_eq_zero_iff.mpr h, Nat.cast_zero, zero_mul]

theorem yLift_mul (M N : I → Matrix Y Y R) :
    k.yLift (fun i ↦ M i * N i) = k.yLift N * k.yLift M := by
  rw [yLift, yLift, yLift, aff_mul _ (yMat_upper M), Matrix.mulVec_zero, zero_add, yMat_mul]

theorem yLift_map [CommSemiring S] (M : I → Matrix Y Y R) (f : R →+* S) :
    (k.yLift M).map f = k.yLift (fun i ↦ (M i).map f) := by
  rw [yLift, aff_zero_map, yMat_map, yLift]

variable [DecidableEq I] [DecidableEq C] [DecidableEq Y]

@[simp] theorem aff_one : k.aff (R := R) 1 0 = 1 := by
  rw [aff, affine_one, subMat_X _ Idx.val_injective, Matrix.transpose_one]

theorem shift_zero : k.shift (R := R) 0 = 1 := by
  rw [shift_eq, aff_one]

theorem yLift_one : k.yLift (R := R) (fun _ ↦ 1) = 1 := by
  rw [yLift, yMat_one, aff_one]

end

/-! ## Recentering, products, base change -/

variable [Fintype I] [Fintype C] [Fintype Y] [CommRing R] [CommRing S]
variable {a b c : Clock I C Y} {q r : I → ℕ}

/-- Express an operator relative to another origin. -/
def center (u : Alphabet I C Y → R) (F : Matrix b.Idx a.Idx R) : Matrix b.Idx a.Idx R :=
  b.shift u * F * a.shift (-u)

theorem center_mul_shift (u : Alphabet I C Y → R) (F : Matrix b.Idx a.Idx R) :
    center u F * a.shift u = b.shift u * F := by
  classical
  rw [center, Matrix.mul_assoc, shift_mul, neg_add_cancel, shift_zero, Matrix.mul_one]

theorem center_one [DecidableEq I] [DecidableEq C] [DecidableEq Y]
    (u : Alphabet I C Y → R) : center u (1 : Matrix a.Idx a.Idx R) = 1 := by
  rw [center, Matrix.mul_one, shift_mul, add_neg_cancel, shift_zero]

theorem center_mul (u : Alphabet I C Y → R)
    (F : Matrix c.Idx b.Idx R) (G : Matrix b.Idx a.Idx R) :
    center u (F * G) = center u F * center u G := by
  rw [center, center.eq_1 u G, ← Matrix.mul_assoc (center u F), ← Matrix.mul_assoc (center u F),
    center_mul_shift, Matrix.mul_assoc (c.shift u) F G]

@[simp] theorem zero_center (F : Matrix b.Idx a.Idx R) : center 0 F = F := by
  classical simp [center, shift_zero]

theorem center_center (u v : Alphabet I C Y → R) (F : Matrix b.Idx a.Idx R) :
    center u (center v F) = center (u + v) F := by
  simp only [center, neg_add_rev, ← shift_mul, Matrix.mul_assoc]

theorem center_map (u : Alphabet I C Y → R) (F : Matrix b.Idx a.Idx R) (f : R →+* S) :
    (center u F).map f = center (f ∘ u) (F.map f) := by
  have h : f ∘ (-u) = -(f ∘ u) := funext fun _ ↦ map_neg f _
  rw [center, Matrix.map_mul, Matrix.map_mul, shift_map, shift_map, h, center]

/-- Recentering by an indeterminate shift. Specializes to all rings. -/
def symbol (F : Matrix b.Idx a.Idx R) : Matrix b.Idx a.Idx (MvPolynomial (Alphabet I C Y) R) :=
  center X (F.map MvPolynomial.C)

theorem eval₂_symbol (F : Matrix b.Idx a.Idx R) (f : R →+* S) (u : Alphabet I C Y → S) :
    (symbol F).map (eval₂Hom f u) = center u (F.map f) := by
  rw [symbol, center_map]
  rw [show (eval₂Hom f u) ∘ X = u from funext (eval₂Hom_X' f u)]
  exact congrArg (center u) (Matrix.ext fun i j ↦ eval₂Hom_C f u (F i j))

theorem eval_symbol (F : Matrix b.Idx a.Idx R) (u : Alphabet I C Y → R) :
    (symbol F).map (eval u) = center u F :=
  eval₂_symbol F (RingHom.id R) u

namespace Filtered

variable {F : Matrix b.Idx a.Idx R}

theorem drop_center (h : Filtered q F) (u : Alphabet I C Y → R) :
    Routed (DropRel q) (center u F) :=
  h.drop u

theorem drop_here (h : Filtered q F) : Routed (DropRel q) F := by
  simpa only [zero_center] using h.drop_center 0

theorem one [DecidableEq I] [DecidableEq C] [DecidableEq Y] :
    Filtered q (1 : Matrix a.Idx a.Idx R) where
  rise := .one RiseRel.refl
  drop u := by
    change Routed _ (center u 1)
    rw [center_one]
    exact .one DropRel.refl

theorem mul {F : Matrix c.Idx b.Idx R} {G : Matrix b.Idx a.Idx R}
    (h : Filtered q F) (h' : Filtered r G) :
    Filtered (q + r) (F * G) where
  rise := h.rise.mul h'.rise (fun _ _ _ ↦ RiseRel.trans)
  drop u := by
    change Routed _ (center u (F * G))
    rw [center_mul]
    exact (h.drop_center u).mul (h'.drop_center u) (fun _ _ _ ↦ DropRel.trans)

variable [Infinite R] [IsDomain R] in
theorem drop_symbol (h : Filtered q F) : Routed (DropRel q) (symbol F) := by
  intro x y hne
  by_contra hxy
  apply hne
  apply MvPolynomial.funext
  intro u
  rw [map_zero]
  change (symbol F).map (eval u) x y = 0
  rw [eval_symbol]
  exact (h.drop_center u).eq_zero hxy

theorem map [Infinite R] [IsDomain R] (h : Filtered q F) (f : R →+* S) :
    Filtered q (F.map f) where
  rise := h.rise.map f (map_zero f)
  drop u := by
    change Routed _ (center u (F.map f))
    rw [← eval₂_symbol]
    exact h.drop_symbol.map _ (map_zero _)

theorem center (h : Filtered q F) (u : Alphabet I C Y → R) :
    Filtered q (center u F) where
  rise :=
    let h₁ : Routed RiseRel (b.shift u * F) :=
      (shift_rise b u).mul h.rise (fun _ _ _ ↦ RiseRel.trans)
    h₁.mul (shift_rise a _) (fun _ _ _ ↦ RiseRel.trans)
  drop v := by
    change Routed _ (Clock.center v (Clock.center u F))
    rw [center_center]
    exact h.drop_center _

end Filtered

/-! ## Gauge conjugation -/

variable {M N : Matrix (Alphabet I C Y) (Alphabet I C Y) R}
    {v w : Alphabet I C Y → R}

theorem center_aff (k : Clock I C Y) (hM : Upper M) (v u : Alphabet I C Y → R) :
    center u (k.aff M v) = k.aff M (M *ᵥ u + v - u) := by
  rw [center, shift_mul_aff _ hM, aff_mul_shift, sub_eq_add_neg]

variable [DecidableEq I] [DecidableEq C] [DecidableEq Y]

theorem inverse_vec (hMN : M * N = 1) (h : M *ᵥ w + v = 0) :
    N *ᵥ v + w = 0 := by
  have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
  rw [add_comm] at h
  apply_fun (N *ᵥ ·) at h
  rwa [Matrix.mulVec_add, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec, Matrix.mulVec_zero] at h

theorem center_aff_conj (hM : Upper M) (hN : Upper N)
    (hMN : M * N = 1) (h : M *ᵥ w + v = 0)
    (u : Alphabet I C Y → R) (F : Matrix b.Idx a.Idx R) :
    center u (b.aff M v * F * a.aff N w) =
      b.aff M 0 * center (M *ᵥ u + v) F * a.aff N 0 := by
  let t := M *ᵥ u + v
  have left : b.shift u * b.aff M v = b.aff M 0 * b.shift t := by
    rw [shift_mul_aff _ hM, aff_mul_shift, zero_add]
  have right : a.aff N w * a.shift (-u) = a.shift (-t) * a.aff N 0 := by
    have hu : N *ᵥ t + w = u := by
      rw [show t = M *ᵥ u + v from rfl, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        mul_eq_one_comm.mp hMN, Matrix.one_mulVec, add_assoc, inverse_vec hMN h, add_zero]
    rw [aff_mul_shift, shift_mul_aff _ hN, add_zero, Matrix.mulVec_neg]
    rw [show w + -u = -(N *ᵥ t) by rw [← hu, neg_add_rev, add_neg_cancel_left]]
  rw [center, ← Matrix.mul_assoc (b.shift u), ← Matrix.mul_assoc (b.shift u), left,
    Matrix.mul_assoc _ (a.aff N w), right]
  simp only [Matrix.mul_assoc, center, t]

theorem Filtered.aff_conj {F : Matrix b.Idx a.Idx R}
    (hF : Filtered q F) (hM : Upper M) (hN : Upper N)
    (hMN : M * N = 1) (h : M *ᵥ w + v = 0) :
    Filtered q (b.aff M v * F * a.aff N w) where
  rise :=
    let h₁ : Routed RiseRel (b.aff M v * F) :=
      (aff_rise _ hM _).mul hF.rise (fun _ _ _ ↦ RiseRel.trans)
    h₁.mul (aff_rise _ hN _) (fun _ _ _ ↦ RiseRel.trans)
  drop u := by
    change Routed _ (Clock.center u _)
    rw [center_aff_conj hM hN hMN h]
    rw [show q = 0 + q + 0 by simp]
    refine Routed.mul (p := DropRel (0 + q)) ?_ (aff_zero_drop _ hN)
      (fun _ _ _ ↦ DropRel.trans)
    exact (aff_zero_drop _ hM).mul (hF.drop_center _) (fun _ _ _ ↦ DropRel.trans)

namespace Gauge

def ofAffine (hM : Upper M) (hN : Upper N) (hMN : M * N = 1) (h : M *ᵥ w + v = 0) :
    Gauge I C Y R where
  g k := k.aff M v
  back k := k.aff N w
  g_back k := by rw [aff_mul _ hN, mul_eq_one_comm.mp hMN, inverse_vec hMN h, aff_one]
  back_g k := by rw [aff_mul _ hM, hMN, h, aff_one]
  comm_shift k := aff_comm_shift k hM v
  conj hF := hF.aff_conj hM hN hMN h
  back_conj hF := hF.aff_conj hN hM (mul_eq_one_comm.mp hMN) (inverse_vec hMN h)

theorem ofAffine_g (hM : Upper M) (hN : Upper N) (hMN : M * N = 1) (h : M *ᵥ w + v = 0)
    (k : Clock I C Y) :
    (ofAffine hM hN hMN h).g k = k.aff M v := rfl

theorem ofAffine_back (hM : Upper M) (hN : Upper N) (hMN : M * N = 1) (h : M *ᵥ w + v = 0)
    (k : Clock I C Y) :
    (ofAffine hM hN hMN h).back k = k.aff N w := rfl

theorem back_comm_shift (G : Gauge I C Y R) (k : Clock I C Y)
    (hv : ∀ y i, v (.inr y, i) = 0) :
    G.back k * k.shift v = k.shift v * G.back k := by
  calc
    _ = G.back k * (k.shift v * G.g k) * G.back k := by
      simp only [Matrix.mul_assoc, g_back, Matrix.mul_one]
    _ = _ := by
      rw [← G.comm_shift k hv, ← Matrix.mul_assoc (G.back k), back_g, Matrix.one_mul]

end Gauge
end OAI.NumberTheory.Transcendence.CurvePeriods.Clock

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Bounds
section

/-!
# Clock bounds and frame changes

Norm, degree and integral-ring estimates for basic affine operators.

We also establish the filtration bound for frame corrections in loop
models. For power series matrices acting on slow variables from slice
`i`, equal to the identity modulo `X ^ l i`, the joint matrix's `n`th
coefficient lies in filtration `n / l i`. This amounts, after recentering,
to divisibility bounds for translation matrices.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods

open PolyAction
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {I C Y : Type} [Fintype I] [Fintype C] [Fintype Y]
variable {R V : Type*}

namespace Clock

/-! ## Norm and degree -/

section
variable [SeminormedCommRing R] [NormOneClass R]
variable (k : Clock I C Y) {B : ℝ}
variable {M : Matrix (Alphabet I C Y) (Alphabet I C Y) R} {v : Alphabet I C Y → R}

theorem norm_aff_le_of_sum (hB : 1 ≤ B) (h : ∀ x, (∑ y, ‖M x y‖) + ‖v x‖ ≤ B) :
    ‖k.aff M v‖ ≤ Fintype.card k.Idx * B ^ k.order :=
  Matrix.opNorm_le_card (by positivity) fun d e ↦
    norm_affMat_le_of_sum hB h (Idx.toMon k e) (Idx.toMon k d)

theorem norm_aff_le (hB : 1 ≤ B) (hM : ∀ x y, ‖M x y‖ ≤ B) (hv : ∀ x, ‖v x‖ ≤ B) :
    ‖k.aff M v‖ ≤ Fintype.card k.Idx *
      ((Fintype.card (Alphabet I C Y) + 1 : ℝ) * B) ^ k.order :=
  Matrix.opNorm_le_card (by positivity) fun d e ↦
    norm_affMat_le hB hM hv (Idx.toMon k e) (Idx.toMon k d)

theorem norm_shift_le (hB : 0 ≤ B) (hv : ∀ x, ‖v x‖ ≤ B) :
    ‖k.shift v‖ ≤ Fintype.card k.Idx * (1 + B) ^ k.order := by
  classical
  rw [shift_eq]
  apply norm_aff_le_of_sum _ (le_add_of_nonneg_right hB)
  intro x
  exact add_le_add ((Matrix.row_le_opNorm _ x).trans Matrix.opNorm_one_le) (hv x)

theorem norm_yMat_le (hB : 1 ≤ B) {M : I → Matrix Y Y R} (hM : ∀ i, ‖M i‖ ≤ B) :
    ‖yMat C M‖ ≤ B := by
  classical
  rw [yMat_eq]
  apply Matrix.opNorm_blockDiagonal_le (by positivity)
  intro i
  apply (Matrix.opNorm_fromBlocks_le ..).trans
  rw [norm_zero, norm_zero, add_zero, zero_add]
  exact max_le (Matrix.opNorm_one_le.trans hB) (hM i)

theorem norm_yLift_le (hB : 1 ≤ B) {M : I → Matrix Y Y R} (hM : ∀ i, ‖M i‖ ≤ B) :
    ‖k.yLift M‖ ≤ Fintype.card k.Idx * B ^ k.order := by
  apply norm_aff_le_of_sum _ hB
  intro x
  simpa using ((yMat C M).row_le_opNorm x).trans (norm_yMat_le hB hM)

end

section
variable [CommSemiring R] (k : Clock I C Y)

theorem yLift_graded [DecidableEq I] (P : ℕ → R → Prop)
    (zero : ∀ n, P n 0) (one : P 0 1)
    (add : ∀ {n a b}, P n a → P n b → P n (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    (mono : ∀ {m n a}, P m a → m ≤ n → P n a)
    (i : I) {M : I → Matrix Y Y R} (hM : ∀ j x y, P (if j = i then 1 else 0) (M j x y)) (d e) :
    P (k.total i) (k.yLift M d e) := by
  classical
  refine mono ?_ (e.total_le i)
  rw [yLift, aff_apply]
  refine coeff_monoEval_graded (fun m ↦ P (totalGrade i m))
    (fun _ ↦ zero _) (by rwa [map_zero]) (fun h ↦ add h)
    (fun h h' ↦ by rw [map_add]; exact mul h h') ?_ _ _
  intro x
  refine coeff_affine_prop (P _) (zero _) ?_ (zero _)
  intro y
  rw [yMat_eq, Matrix.blockDiagonal_apply]
  split
  · rcases x with ⟨c | z, j⟩ <;> rcases y with ⟨c' | z', j'⟩
    · rw [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      split
      · exact mono one (Nat.zero_le _)
      · exact zero _
    · exact zero _
    · exact zero _
    · rw [totalGrade_single]; exact hM j z z'
  · exact zero _

open MvPolynomial

theorem weight_yLift [DecidableEq I] (w : (V →₀ ℕ) →+ ℕ) (i : I)
    {M : I → Matrix Y Y (MvPolynomial V R)}
    (hM : ∀ j x y, ∀ n ∈ (M j x y).support, w n ≤ if j = i then 1 else 0) (d e) :
    ∀ n ∈ (k.yLift M d e).support, w n ≤ k.total i := by
  classical
  refine yLift_graded k (fun m a ↦ ∀ n ∈ support a, w n ≤ m)
    (by simp) ?_ ?_ ?_ (fun h hle n hn ↦ (h n hn).trans hle) i hM d e
  · intro n hn
    have : n = 0 := by
      by_contra h
      exact mem_support_iff.mp hn (by simp [coeff_one, Ne.symm h])
    rw [this, map_zero]
  · intro _ _ _ ha hb n hn
    exact (Finset.mem_union.mp (support_add hn)).elim (ha n) (hb n)
  · intro _ _ _ _ ha hb n hn
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_support_mul hn
    rw [map_add]
    exact add_le_add (ha p hp) (hb q hq)

variable {v : Alphabet I C Y → MvPolynomial V R} {D : ℕ}

theorem degree_aff_le {M : Matrix (Alphabet I C Y) (Alphabet I C Y) (MvPolynomial V R)}
    (hM : ∀ x y, (M x y).totalDegree ≤ D) (hv : ∀ x, (v x).totalDegree ≤ D) (d e) :
    (k.aff M v d e).totalDegree ≤ k.order * D :=
  totalDegree_affMat_le hM hv (Idx.toMon k e) (Idx.toMon k d)

theorem degree_shift_le (hv : ∀ x, (v x).totalDegree ≤ D) (d e) :
    (k.shift v d e).totalDegree ≤ k.order * D := by
  classical
  rw [shift_eq]
  refine degree_aff_le k ?_ hv d e
  intro x y
  rw [Matrix.one_apply]
  split <;> simp

end

/-! ## Integrality -/

section
open Bridge MvPolynomial

variable (k : Clock I C Y) {v : Alphabet I C Y → MvPolynomial V qbar}

theorem clears_aff {M : Matrix (Alphabet I C Y) (Alphabet I C Y) (MvPolynomial V qbar)}
    (hM : ∀ x y, M x y ∈ ints V) (hv : ∀ x, v x ∈ ints V) :
    Clears 1 (k.aff M v) := by
  rw [clears_one]
  intro d e
  rw [aff_apply]
  refine coeff_monoEval_graded (fun _ a ↦ a ∈ ints V)
    (fun _ ↦ zero_mem _) (one_mem _) (fun h ↦ add_mem h) (fun h ↦ mul_mem h) ?_ _ _
  exact fun x ↦ coeff_affine_prop (· ∈ ints V) (zero_mem _) (hM x) (hv x)

theorem clears_shift (hv : ∀ x, v x ∈ ints V) : Clears 1 (k.shift v) := by
  classical
  rw [shift_eq]
  exact clears_aff k (clears_one.mp Clears.one) hv

end
end Clock

namespace Bridge
open MvPolynomial

theorem map_int_mem (p : MvPolynomial V ℤ) : map (Int.castRingHom qbar) p ∈ ints V := by
  refine mem_ints.mpr fun e ↦ ?_
  rw [coeff_map_apply]
  exact isIntegral_intCast _

theorem Clears.of_int {m n : Type*} (A : Matrix m n (MvPolynomial V ℤ)) :
    Clears 1 (A.map (map (Int.castRingHom qbar))) :=
  clears_one.mpr fun x y ↦ map_int_mem (A x y)

end Bridge

/-! ## Frame corrections -/

namespace Clock

variable [CommRing R]

section
variable {S : Type*} [CommRing S] [Algebra R S] {m n p : Type*} [Fintype n]

theorem matrix_linear_mul (f : S →ₗ[R] R) (A : Matrix m n R) (B : Matrix n p S) :
    (A.map (algebraMap R S) * B).map f = A * B.map f :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, ← Algebra.smul_def, map_smul,
      smul_eq_mul]

theorem matrix_mul_linear (f : S →ₗ[R] R) (A : Matrix m n S) (B : Matrix n p R) :
    (A * B.map (algebraMap R S)).map f = A.map f * B := by
  apply Matrix.transpose_injective
  rw [← Matrix.transpose_map, Matrix.transpose_mul, ← Matrix.transpose_map,
    matrix_linear_mul, Matrix.transpose_mul, Matrix.transpose_map]

theorem center_linear {a b : Clock I C Y} (f : S →ₗ[R] R)
    (u : Alphabet I C Y → R) (F : Matrix b.Idx a.Idx S) :
    center u (F.map f) = (center (algebraMap R S ∘ u) F).map f := by
  have h : -(algebraMap R S ∘ u) = algebraMap R S ∘ (-u) :=
    funext fun x ↦ (map_neg (algebraMap R S) (u x)).symm
  rw [center, center, h, ← shift_map, ← shift_map, matrix_mul_linear, matrix_linear_mul]

end

section
variable (k : Clock I C Y)
    {M : Matrix (Alphabet I C Y) (Alphabet I C Y) R}
    {v : Alphabet I C Y → R} {z : R} {i : I}

omit [Fintype I] [Fintype C] [Fintype Y] in
theorem dvd_monoEval (h : ∀ x, x.2 = i → z ∣ v x) (c : C) (d : Mon I C Y) :
    z ^ flag i c d ∣ monoEval d v := by
  classical
  induction d using MvPolynomial.Finsupp.induction_single_one with
  | zero => simp
  | step d x ih =>
    rw [map_add, flag_single, pow_add, monoEval_add, monoEval_single, pow_one]
    apply mul_dvd_mul ih
    split
    · rename_i hx
      rw [pow_one]
      apply h
      rcases x with ⟨c' | y, _⟩
      · exact hx.1
      · exact hx
    · rw [pow_zero]; exact one_dvd _

theorem dvd_shift (h : ∀ x, x.2 = i → z ∣ v x) (c : C) (d e : k.Idx) :
    z ^ (flag i c e.val - flag i c d.val) ∣ k.shift v d e := by
  by_cases hle : d.val ≤ e.val
  · have hf := congrArg (flag i c) (tsub_add_cancel_of_le hle)
    rw [map_add] at hf
    have : flag i c e.val - flag i c d.val = flag i c (e.val - d.val) := by omega
    rw [this, shift_apply]
    exact dvd_mul_of_dvd_right (dvd_monoEval h c _) _
  · rw [shift_eq_zero _ _ hle]
    exact dvd_zero _

theorem dvd_aff (hM : Upper M) (h : ∀ x, x.2 = i → z ∣ v x) (c : C) (d e : k.Idx) :
    z ^ (flag i c e.val - flag i c d.val) ∣ k.aff M v d e := by
  have : k.aff M v = k.aff M 0 * k.shift v := by rw [aff_mul_shift, zero_add]
  rw [this, Matrix.mul_apply]
  apply Finset.dvd_sum
  intro f _
  by_cases h0 : k.aff M 0 d f = 0
  · rw [h0, zero_mul]; exact dvd_zero _
  have hf : flag i c f.val ≤ flag i c d.val := aff_zero_drop k hM h0 i c
  apply dvd_mul_of_dvd_right
  exact (pow_dvd_pow z (Nat.sub_le_sub_left hf _)).trans (dvd_shift k h c f e)

variable [DecidableEq Y]

theorem dvd_center_yLift {M : I → Matrix Y Y R} (h : ∀ x y, z ∣ (M i - 1) x y)
    (u : Alphabet I C Y → R) (c : C) (d e : k.Idx) :
    z ^ (flag i c e.val - flag i c d.val) ∣ center u (k.yLift M) d e := by
  classical
  rw [yLift, center_aff k (yMat_upper _), add_zero]
  refine dvd_aff k (yMat_upper _) ?_ c d e
  intro x hx
  have : yMat C M *ᵥ u - u = (yMat C M - yMat C (fun _ ↦ 1)) *ᵥ u := by
    rw [Matrix.sub_mulVec, yMat_one, Matrix.one_mulVec]
  rw [this]
  apply Finset.dvd_sum
  intro y _
  apply dvd_mul_of_dvd_left
  beta_reduce
  rw [Matrix.sub_apply, yMat_eq, yMat_eq, Matrix.blockDiagonal_apply, Matrix.blockDiagonal_apply]
  split
  · rw [hx]
    rcases x with ⟨c' | v, j⟩ <;> rcases y with ⟨c'' | w, j'⟩
    · simp
    · simp
    · simp
    · exact h v w
  · simp

end

open PowerSeries

/-- Frame correction filtration. -/
theorem filtered_yLift_coeff [DecidableEq Y] (k : Clock I C Y)
    {M : I → Matrix Y Y (PowerSeries R)} {l : I → ℕ} (hl : ∀ i, 0 < l i)
    (h : ∀ i x y, X ^ l i ∣ (M i - 1) x y) (n : ℕ) :
    Filtered (fun i ↦ n / l i) ((k.yLift M).map (coeff n)) where
  rise := (aff_rise k (yMat_upper M) 0).map _ (map_zero _)
  drop u := by
    change Routed _ (center u _)
    rw [center_linear]
    intro d e hne i c
    by_contra hle
    apply hne
    rw [Matrix.map_apply]
    have hd := dvd_center_yLift k (h i) (algebraMap R (PowerSeries R) ∘ u) c d e
    rw [← pow_mul, Nat.mul_comm, X_pow_dvd_iff] at hd
    apply hd n
    rw [← Nat.div_lt_iff_lt_mul (hl i)]
    beta_reduce at hle
    omega

end Clock
end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.MaskCost
section

/-!
# Growth costs for exchange

The buffer price has linear exponent `lam^20 * N` in gate
amplification; as a mere dimension the buffer is cheap. The clock
dimensions and costs of fixed affine gauges are also cheap.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Clock Asymptotics Filter
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-! ## Buffer -/

variable {L : ℕ}

theorem M_le (p : Pace L) : (M p : ℝ) ≤ lam L ^ 20 * p.N :=
  Nat.floor_le (mul_nonneg (pow_nonneg (lam_pos L).le _) (Nat.cast_nonneg _))

theorem M_le_N (p : Pace L) : M p ≤ p.N :=
  Nat.cast_le (α := ℝ) |>.mp ((M_le p).trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (pow_le_one₀ (lam_pos L).le (lam_le_one L))))

theorem sublight_M (L : ℕ) : Sublight (fun p : Pace L ↦ (M p : ℝ)) :=
  (N_sublight L).nat_mono M_le_N

theorem M_eq (L : ℕ) : ∀ᶠ p in fast L, (M p : ℝ) = lam L ^ 20 * p.N := by
  let d := ((2 : ℕ) ^ (L ^ 2)) ^ 20
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [eventually_dvd L hd] with p hp
  have dvd : d ∣ p.N := by rw [← p.N_eq 0]; exact dvd_mul_of_dvd_right (hp 0) _
  have he : ((p.N / d : ℕ) : ℝ) = lam L ^ 20 * p.N := by
    rw [Nat.cast_div_charZero dvd, lam, inv_pow, div_eq_inv_mul]
    simp [d]
  rw [M, ← he, Nat.floor_natCast]

theorem tendsto_M (L : ℕ) : Tendsto M (fast L) atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp (tendsto_N L)).const_mul_atTop (pow_pos (lam_pos L) 20))

namespace Tiles

theorem sublight_head (t : Tiles) (L : ℕ) :
    Sublight (fun p : Pace L ↦ (Fintype.card (t.Head p) : ℝ)) := by
  simp only [Head, Buffer, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact (Sublight.const _).mul (sublight_M L)

theorem sublight_slot (t : Tiles) (L : ℕ) :
    Sublight (fun p : Pace L ↦ (Fintype.card (t.Slot p) : ℝ)) := by
  exact ((t.sublight_head L).mul (Sublight.const (Fintype.card t.Track))).congr fun p ↦ by
    simp [Slot]

end Tiles

/-! ## Clock sizes -/

variable {Y : Type}

/-- A family of masks with suitably small degree growth. -/
def LightMask (k : Pace L → StageClock L Y) : Prop :=
  (fun p ↦ ((k p).order : ℝ)) =o[fast L] light

namespace LightMask

variable {k : Pace L → StageClock L Y}

theorem of_total (h : ∀ i, (fun p ↦ ((k p).total i : ℝ)) =o[fast L] light) :
    LightMask k := by
  unfold LightMask
  simp only [order, Nat.cast_sum]
  convert IsLittleO.sum (s := Finset.univ)
    (A := fun i p ↦ ((k p).total i : ℝ)) (fun i _ ↦ h i) using 1
  funext p
  simp only [Finset.sum_apply]

theorem bound (h : LightMask k) (d : ℕ) :
    ∀ᶠ p in fast L, (k p).order * d ≤ p.N := by
  filter_upwards [little_light_bound (IsLittleO.const_mul_left h (d : ℝ)) zero_lt_one] with p hp
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, mul_comm]
  rw [one_mul] at hp
  exact hp.trans p.light_le

theorem card [Fintype Y] (h : LightMask k) :
    Sublight (fun p ↦ (Fintype.card (k p).Idx : ℝ)) := by
  have hs : Sublight (fun p ↦ ((k p).order : ℝ)) :=
    (Sublight.exp h).mono (fun _ ↦ Nat.cast_nonneg _) fun _ ↦
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine Sublight.nat_mono ?_ (fun p ↦ Idx.card_le _)
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact (hs.add (Sublight.const 1)).pow _

end LightMask

theorem light_aMask (L : ℕ) (Y : Type) : LightMask (fun p : Pace L ↦ aMask p Y) := by
  apply LightMask.of_total
  intro i
  simpa only [aMask, Nat.cast_add, Nat.cast_mul] using
    (slowLen_little_light i).add ((D_little_light i).const_mul_left (m L : ℝ))

theorem light_cMask (L : ℕ) (Y : Type) : LightMask (fun p : Pace L ↦ cMask p Y) := by
  apply LightMask.of_total
  intro i
  simpa only [cMask, Nat.cast_add, Nat.cast_mul] using
    (slowLen_little_light i).add ((D_little_light i).const_mul_left ((3 * m L : ℕ) : ℝ))

variable [Fintype Y]

theorem Tiles.sublight_gateIdx (t : Tiles) (L : ℕ) (Y : Type) [Fintype Y] :
    Sublight (fun p : Pace L ↦ (Fintype.card (t.GateIdx p Y) : ℝ)) :=
  ((light_aMask L Y).card.mul (t.sublight_slot L)).congr fun p ↦ by simp [Tiles.GateIdx]

/-! ## Fixed affine substitution costs -/

namespace LightMask

variable {k : Pace L → StageClock L Y} {S : Type*}

section
variable [SeminormedCommRing S] [NormOneClass S]

theorem aff (h : LightMask k) (M : Matrix (Alphabet (Samples L) (Cells L) Y) (Alphabet (Samples L) (Cells L) Y) S) (v : (Alphabet (Samples L) (Cells L) Y) → S) :
    Sublight (fun p ↦ ‖(k p).aff M v‖) :=
  (h.card.mul (Sublight.const_pow h (max 1 (‖M‖ + ‖v‖)))).mono (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_aff_le_of_sum _ (le_max_left ..) fun x ↦
      (add_le_add (M.row_le_opNorm x) (norm_le_pi_norm v x)).trans (le_max_right ..))

theorem shift (h : LightMask k) (v : (Alphabet (Samples L) (Cells L) Y) → S) :
    Sublight (fun p ↦ ‖(k p).shift v‖) := by
  classical
  simp only [shift_eq]
  exact h.aff 1 v

theorem yLift (h : LightMask k) (M : Samples L → Matrix Y Y S) :
    Sublight (fun p ↦ ‖(k p).yLift M‖) :=
  h.aff _ _

end

theorem degree_aff (h : LightMask k) (M : Matrix (Alphabet (Samples L) (Cells L) Y) (Alphabet (Samples L) (Cells L) Y) (Poly L)) (v : (Alphabet (Samples L) (Cells L) Y) → Poly L) :
    ∀ᶠ p in fast L, ∀ i j, ((k p).aff M v i j).totalDegree ≤ p.N := by
  obtain ⟨d, hd⟩ := Finite.exists_le fun i : (Alphabet (Samples L) (Cells L) Y) × (Alphabet (Samples L) (Cells L) Y) ↦ (M i.1 i.2).totalDegree
  obtain ⟨e, he⟩ := Finite.exists_le fun i ↦ (v i).totalDegree
  filter_upwards [h.bound (max d e)] with p hp i j
  exact (degree_aff_le _ (fun x y ↦ le_max_of_le_left (hd (x, y)))
    (fun x ↦ le_max_of_le_right (he x)) i j).trans hp

theorem degree_shift (h : LightMask k) (v : (Alphabet (Samples L) (Cells L) Y) → Poly L) :
    ∀ᶠ p in fast L, ∀ i j, ((k p).shift v i j).totalDegree ≤ p.N := by
  classical
  simp only [shift_eq]
  exact h.degree_aff 1 v

theorem gaugeBound [DecidableEq Y] {M N : Matrix (Alphabet (Samples L) (Cells L) Y) (Alphabet (Samples L) (Cells L) Y) (Poly L)} {v w : (Alphabet (Samples L) (Cells L) Y) → Poly L}
    (h : LightMask k) (hM : Upper M) (hN : Upper N) (hMN : M * N = 1) (hv : M *ᵥ w + v = 0) :
    ∀ᶠ p in fast L, GaugeBound p (k p) (Gauge.ofAffine hM hN hMN hv) := by
  filter_upwards [(h.aff M v).bound_one, (h.aff N w).bound_one,
    h.degree_aff M v, h.degree_aff N w] with p h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

end LightMask

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

end
end
end
