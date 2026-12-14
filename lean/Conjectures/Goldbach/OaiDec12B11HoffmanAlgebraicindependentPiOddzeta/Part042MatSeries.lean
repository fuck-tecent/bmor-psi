import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.PowerSeries.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part000Puiseux
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part022PathTopology
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part032Uniformization
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.MumfordTate.L.Tape
section

/-!
# Arithmetic jet programs (§L.3 of paper 1)

This file defines the matrix of a program of sandwiches over a commutative
ring. The program is specified by length multipliers, centers (one chain per
sandwich), and a sequence of power series matrices called stations. All
bases are explicit. With a memory factor we take the order jet-state-memory
and say explicitly how to view the same matrix in the layout for a sensor.

Convention: Represent a finite jet wherever it is based by the **global**
coefficients of the unique polynomial representative in the length bound.
Thus the forward step in continuation shortens a polynomial by taking its
remainder mod `(X-x)^m`.

Here and throughout the jet theory matrices act on columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open scoped Kronecker

/-! ## Sequences of matrices -/

variable {K L X Y : Type}

/-- Execution of the first `s` steps of a sequence of matrices, with
index types `V i` at interface number `i`. -/
def msteps [Semiring K] {V : ℕ → Type} [∀ i, Fintype (V i)]
    [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) :
    ∀ s : ℕ, Matrix (V s) (V 0) K
  | 0 => 1
  | i+1 => A i * msteps A i

/-! ## Polynomial operations -/

/-- Polynomial re-expansion. `q` coefficients at the old center →
first `p` coefficients at the new center, displacement `x`. -/
def shiftMatrix [Semiring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  Matrix.of fun i j => (j.val.choose i.val : K) * x ^ (j.val - i.val)

/-- Shorten by taking remainder mod `(t-x)^p`. -/
def trim [Ring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  shiftMatrix p p (-x) * shiftMatrix p q x

/-- Apply a power series matrix to vector polynomials, reading the
output through length `p`. -/
def conv [Semiring K] (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin p × Y) (Fin q × X) K :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val
    then PowerSeries.coeff (i.1.val - j.1.val) (F i.2 j.2)
    else 0

/-! ## The tape -/

/-- Sequence of chains of centers.
Index `j = 0` on a chain is at the output end (`size` omits this length);
index `j = depth - 1` is the center closest to the cusp.
No validity conditions needed. -/
structure Tape (K : Type) where
  depth : ℕ
  size : ℕ → ℕ
  center : ℕ → ℕ → K

namespace Tape

variable (t : Tape K)

/-- Map all centers. -/
def map (f : K → L) : Tape L :=
  ⟨t.depth, t.size, fun i j => f (t.center i j)⟩

/-- Length at a station or internal step.
Written this way to preserve definitional equality under `map`. -/
abbrev len (m j : ℕ) : ℕ :=
  Nat.casesOn j m (fun e => (t.size e) * m)

@[simp] theorem len_zero (m : ℕ) : t.len m 0 = m := rfl
theorem len_succ (m j : ℕ) : t.len m (j+1) = t.size j * m := rfl

variable [Ring K]

/-- Matrix taking a polynomial obtained at internal step `j` to the output,
by `j` successive shortenings. -/
def shifts (m i : ℕ) :
    ∀ j : ℕ, Matrix (Fin m) (Fin (t.len m j)) K
  | 0 => (1 : Matrix (Fin m) (Fin m) K)
  | j+1 => shifts m i j *
      trim (t.len m j) (t.len m (j+1)) (t.center i j)

/-- Sandwich at stage `i`. Apply the station at the cusp and shorten
successively. -/
def sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin m × Y) (Fin m × X) K :=
  ((t.shifts m i t.depth) ⊗ₖ (1 : Matrix Y Y K)) *
    conv (t.len m t.depth) m F

/-- Run a tape for `stages` sandwiches with given stations.
`m` is the length of the input/output jets. -/
def exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    Matrix (Fin m × V stages) (Fin m × V 0) K :=
  msteps (V := fun i => Fin m × V i)
    (fun i => t.sandwich m i (F i)) stages

end Tape

/-! ## Memory layout -/

def layout {I J P Q : Type}
    (A : Matrix (I × X × P) (J × Y × Q) K) :
    Matrix ((I × X) × P) ((J × Y) × Q) K :=
  A.submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)

variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

/-- Type abbreviation for a step sequence involving state and memory. -/
abbrev Steps (S M : ℕ → Type) (K : Type) :=
  ∀ i, Matrix (S (i+1) × M (i+1)) (S i × M i) K

def Tape.gate [Ring K] (t : Tape K) (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    Matrix ((Fin m × S stages) × M stages) ((Fin m × S 0) × M 0) K :=
  layout (t.exec m stages (V := fun i => S i × M i) F)

/-! ## Functoriality -/

variable [Ring K] [Ring L] (f : K →+* L)

theorem map_msteps {V : ℕ → Type} [∀ i, Fintype (V i)] [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) (s : ℕ) :
    (msteps A s).map f = msteps (fun i => (A i).map f) s := by
  induction s with
  | zero => rw [msteps, msteps, Matrix.map_one _ (map_zero f) (map_one f)]
  | succ s ih => rw [msteps, msteps, Matrix.map_mul, ih]

theorem map_tensor {U W : Type} (A : Matrix X Y K) (B : Matrix U W K) :
    (A ⊗ₖ B).map f = (A.map f) ⊗ₖ (B.map f) := by
  ext i j
  exact map_mul f _ _

theorem map_conv (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (conv p q F).map f = conv p q (F.map (PowerSeries.map f)) := by
  ext i j
  simp only [conv, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_map]
  split
  · rfl
  · exact map_zero f

theorem map_shiftMatrix (p q : ℕ) (x : K) :
    (shiftMatrix p q x).map f = shiftMatrix p q (f x) := by
  ext i j
  simp only [shiftMatrix, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, map_natCast]

theorem map_trim (p q : ℕ) (x : K) :
    (trim p q x).map f = trim p q (f x) := by
  rw [trim, trim, Matrix.map_mul, map_shiftMatrix, map_shiftMatrix, map_neg]

namespace Tape

variable (t : Tape K)

theorem map_shifts (m i j : ℕ) :
    (t.shifts m i j).map f = (t.map f).shifts m i j := by
  induction j with
  | zero =>
    rw [shifts, shifts]
    exact Matrix.map_one f (map_zero f) (map_one f)
  | succ j ih =>
    rw [shifts, shifts, Matrix.map_mul, ih, map_trim]
    rfl

theorem map_sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (t.sandwich m i F).map f =
      (t.map f).sandwich m i (F.map (PowerSeries.map f)) := by
  rw [sandwich, sandwich, Matrix.map_mul, map_tensor,
    Matrix.map_one f (map_zero f) (map_one f), map_shifts, map_conv]
  rfl

theorem map_exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    (t.exec m stages F).map f =
      (t.map f).exec m stages (fun i => (F i).map (PowerSeries.map f)) := by
  simp only [exec, map_msteps, map_sandwich]

theorem map_gate (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    (t.gate m stages F).map f =
      (t.map f).gate m stages (fun i => (F i).map (PowerSeries.map f)) :=
  congrArg layout (t.map_exec f m stages (V := fun i => S i × M i) F)

end Tape
end OAI.NumberTheory.Transcendence.MumfordTate.L

end
end
end

-- OAI.NumberTheory.Transcendence.MumfordTate.L.TapeAlgebra
section

/-!
# Matrix identities for jets

`pack n` stacks the first `n` coefficients of a power series matrix vertically.
Multiplying power series = lower triangular convolution on coefficients.
For polynomials (`packPoly`), we also consider translation.

Also `probe`, stacking coefficients horizontally in reverse order:
`probe n A * pack n B` is a single coefficient of a product.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open scoped Kronecker Polynomial PowerSeries

variable {K I J S T : Type}

section Pack
variable [CommSemiring K]

def pack (n : ℕ) (A : Matrix I J K⟦X⟧) : Matrix (Fin n × I) J K :=
  Matrix.of fun i j => PowerSeries.coeff i.1 (A i.2 j)

theorem pack_apply (n : ℕ) (A : Matrix I J K⟦X⟧) (i j) :
    pack n A i j = PowerSeries.coeff i.1 (A i.2 j) := rfl

def asSeries (A : Matrix I J K[X]) : Matrix I J K⟦X⟧ :=
  A.map Polynomial.coeToPowerSeries.ringHom

def packPoly (n : ℕ) (A : Matrix I J K[X]) : Matrix (Fin n × I) J K :=
  pack n (asSeries A)

theorem packPoly_apply (n : ℕ) (A : Matrix I J K[X]) (i j) :
    packPoly n A i j = (A i.2 j).coeff i.1 :=
  Polynomial.coeff_coe ..

@[simp] theorem asSeries_apply (A : Matrix I J K[X]) (i j) :
    asSeries A i j = A i j := rfl

theorem asSeries_mul [Fintype S] (A : Matrix I S K[X]) (B : Matrix S J K[X]) :
    asSeries (A * B) = asSeries A * asSeries B :=
  Matrix.map_mul (f := Polynomial.coeToPowerSeries.ringHom) ..

variable {n : ℕ}

def unpack (M : Matrix (Fin n × I) J K) : Matrix I J K[X] :=
  Matrix.of fun i j => ∑ k, Polynomial.monomial (k : Fin n) (M (k,i) j)

theorem coeff_unpack (M : Matrix (Fin n × I) J K) (i j) (k : ℕ) :
    (unpack M i j).coeff k = if h : k < n then M (⟨k,h⟩, i) j else 0 := by
  simp only [unpack, Matrix.of_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply]
  split
  · next h =>
      have (x : Fin n) : x.val = k ↔ x = ⟨k,h⟩ := by rw [Fin.ext_iff]
      simp [this]
  · exact Finset.sum_eq_zero fun _ _ => if_neg (by omega)

theorem degree_unpack (M : Matrix (Fin n × I) J K) (i j) :
    (unpack M i j).degree < n := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  exact fun k hk => by rw [coeff_unpack, dite_eq_right (not_lt.mpr hk)]

@[simp] theorem packPoly_unpack (M : Matrix (Fin n × I) J K) :
    packPoly n (unpack M) = M := by
  ext ⟨k,i⟩ j
  simp [packPoly_apply, coeff_unpack]

theorem unpack_packPoly (A : Matrix I J K[X]) (h : ∀ i j, (A i j).degree < n) :
    unpack (packPoly n A) = A := by
  ext i j k
  rw [coeff_unpack]
  split
  · exact packPoly_apply ..
  · exact ((Polynomial.degree_lt_iff_coeff_zero ..).mp (h i j) k (by omega)).symm

end Pack

section Conv
open PowerSeries

variable [CommSemiring K] {n m l : ℕ}

/-- Coefficient product with user-specified range, needed for matrix convolution. -/
theorem coeff_mul_range (d n : ℕ) (a b : K⟦X⟧)
    (h : ∀ k, n ≤ k → k ≤ d → coeff k b = 0) :
    (∑ k : Fin n, (if k.val ≤ d then coeff (d-k) a else 0) * coeff k b)
      = coeff d (a*b) := by
  rw [mul_comm a, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr_of_eq_on_inter <;>
    simp only [Finset.mem_range] <;> intro k hk hk'
  · simp [hk, show ¬k ≤ d by omega]
  · rw [h k (by omega) (by omega), zero_mul]
  · simp only [hk, ↓reduceDIte, show k ≤ d by omega, ↓reduceIte, mul_comm]

theorem conv_mul_pack_of_vanish [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧)
    (h : ∀ i j k, n ≤ k → k < m → coeff k (B i j) = 0) :
    conv m n A * pack n B = pack m (A*B) := by
  ext ⟨d,i⟩ j
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, pack_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun s _ =>
    coeff_mul_range d n (A i s) (B s j) (fun k hk hkd => h s j k hk (by omega))

theorem conv_mul_pack [Fintype S] (hm : m ≤ n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    conv m n A * pack n B = pack m (A*B) :=
  conv_mul_pack_of_vanish A B (by intros; omega)

theorem conv_mul_packPoly [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K[X]) (h : ∀ i j, (B i j).degree < n) :
    conv m n A * packPoly n B = pack m (A * asSeries B) :=
  conv_mul_pack_of_vanish A (asSeries B) fun i j k hk _ => by
    simpa using (Polynomial.degree_lt_iff_coeff_zero ..).mp (h i j) k hk

theorem conv_mul [Fintype S] (A : Matrix I S K⟦X⟧) (M : Matrix (Fin n × S) J K) :
    conv m n A * M = pack m (A * asSeries (unpack M)) := by
  simpa using conv_mul_packPoly (m := m) A (unpack M) (degree_unpack M)

theorem conv_eq_pack (A : Matrix I J K⟦X⟧) :
    conv m n A = pack m (Matrix.of fun i j => A i j.2 * X^j.1.val) := by
  ext ⟨d,i⟩ ⟨e,j⟩
  simp [conv, pack_apply, coeff_mul_X_pow']

theorem conv_mul_conv [Fintype S] (hm : m ≤ n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    conv m n A * conv n l B = conv m l (A*B) := by
  -- Permit infinite J by lifting columns.

  rw [conv_eq_pack B, conv_eq_pack (A*B), conv_mul_pack hm]
  congr 1
  ext i j : 1
  simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]

theorem conv_map_C (A : Matrix I J K) :
    conv n n (A.map C) = (1 : Matrix (Fin n) (Fin n) K) ⊗ₖ A := by
  ext ⟨d,i⟩ ⟨e,j⟩
  by_cases h : d = e
  · simp [h, conv]
  · simp only [conv, Matrix.of_apply, Matrix.map_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, h, ↓reduceIte, zero_mul]
    split
    · rw [coeff_C, ite_eq_right (by omega)]
    · rfl

@[simp] theorem conv_one [DecidableEq I] :
    conv n n (1 : Matrix I I K⟦X⟧) = 1 := by
  simpa using conv_map_C (n := n) (1 : Matrix I I K)

theorem conv_add (A B : Matrix I J K⟦X⟧) :
    conv m n (A + B) = conv m n A + conv m n B := by
  ext; simp only [conv, Matrix.of_apply, Matrix.add_apply, map_add]
  split <;> simp

@[simp] theorem conv_zero : conv m n (0 : Matrix I J K⟦X⟧) = 0 := by
  ext; simp [conv]

theorem conv_smul (a : K) (A : Matrix I J K⟦X⟧) :
    conv m n (a • A) = a • conv m n A := by
  ext
  simp only [conv, Matrix.of_apply, Matrix.smul_apply, map_smul]
  split <;> simp

def convLinear (m n : ℕ) :
    Matrix I J K⟦X⟧ →ₗ[K] Matrix (Fin m × I) (Fin n × J) K where
  toFun := conv m n
  map_add' := conv_add
  map_smul' := conv_smul

theorem conv_sum {α : Type*} (s : Finset α) (A : α → Matrix I J K⟦X⟧) :
    conv m n (∑ i ∈ s, A i) = ∑ i ∈ s, conv m n (A i) :=
  map_sum (convLinear m n) ..

def probe (n : ℕ) (A : Matrix I J K⟦X⟧) : Matrix I (Fin n × J) K :=
  Matrix.of fun i j => coeff j.1.rev (A i j.2)

theorem probe_apply (A : Matrix I J K⟦X⟧) (i j) :
    probe n A i j = coeff j.1.rev (A i j.2) := rfl

theorem probe_transpose (A : Matrix I J K⟦X⟧) :
    (probe n A).transpose =
      (pack n A.transpose).submatrix (Fin.revPerm.prodCongr (Equiv.refl J)) id := rfl

theorem probe_eq_submatrix (hn : 0 < n) (A : Matrix I J K⟦X⟧) :
    probe n A = (conv n n A).submatrix (fun i => (⟨n-1, by omega⟩, i)) id := by
  ext i ⟨j,k⟩
  simp only [probe_apply, conv, Fin.val_rev, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
    show j.val ≤ n-1 by omega, ↓reduceIte]
  rw [show n - (j.val + 1) = n - 1 - j.val by omega]

theorem probe_mul_pack [Fintype S] (hn : 0 < n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) (i j) :
    (probe n A * pack n B) i j = coeff (n-1) ((A*B) i j) := by
  rw [probe_eq_submatrix hn]
  exact Matrix.ext_iff.mpr (conv_mul_pack (le_refl n) A B) (⟨n-1, by omega⟩,i) j

theorem probe_mul_conv [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    probe n A * conv n n B = probe n (A*B) := by
  ext i j
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j.1)
  rw [probe_eq_submatrix hn, probe_eq_submatrix hn, ← conv_mul_conv (le_refl n)]
  rfl

end Conv

section Shift
open Polynomial

variable [CommSemiring K] {n m : ℕ}

def move (x : K) (A : Matrix I J K[X]) := A.map (taylor x)

@[simp] theorem move_apply (x : K) (A : Matrix I J K[X]) (i j) :
    move x A i j = taylor x (A i j) := rfl

@[simp] theorem move_zero (A : Matrix I J K[X]) : move 0 A = A := by ext; simp

theorem move_move (x y : K) (A : Matrix I J K[X]) :
    move x (move y A) = move (x + y) A := by
  ext; simp [taylor_taylor]

theorem move_mul [Fintype S] (x : K) (A : Matrix I S K[X]) (B : Matrix S J K[X]) :
    move x (A * B) = move x A * move x B :=
  Matrix.map_mul (f := taylorAlgHom x) ..

theorem shiftMatrix_mulVec_monomials (m : ℕ) (x : K) (a : Fin n → K) (i : Fin m) :
    (shiftMatrix m n x).mulVec a i =
      (taylor x (∑ j : Fin n, monomial j (a j))).coeff i := by
  rw [Matrix.mulVec, dotProduct, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [taylor_monomial, coeff_C_mul, coeff_X_add_C_pow, shiftMatrix, Matrix.of_apply]
  ac_rfl

theorem shiftMatrix_mulVec (m : ℕ) (x : K) (p : K[X]) (h : p.degree < n)
    (i : Fin m) :
    (shiftMatrix m n x).mulVec (fun j => p.coeff j) i = (taylor x p).coeff i := by
  rw [shiftMatrix_mulVec_monomials]
  suffices (∑ j : Fin n, monomial j (p.coeff j)) = p by rw [this]
  simpa [unpack, packPoly_apply] using Matrix.ext_iff.mpr
    (unpack_packPoly (Matrix.of (fun _ _ => p)) (fun _ _ => h)) () ()

theorem shiftMatrix_mul_shiftMatrix {l : ℕ} (m : ℕ) (hn : l ≤ n) (x y : K) :
    shiftMatrix m n x * shiftMatrix n l y = shiftMatrix m l (x+y) := by
  ext i j
  rw [Matrix.mul_apply]
  have hm (x : K) {n : ℕ} (i : Fin n) :
      shiftMatrix n l x i j = (taylor x (X^j.val)).coeff i := by
    simp [shiftMatrix, coeff_X_add_C_pow, mul_comm]
  simp_rw [hm]
  rw [← taylor_taylor]
  refine shiftMatrix_mulVec m x (taylor y (X^j.val)) ?_ i
  rw [degree_taylor]
  exact lt_of_le_of_lt (degree_X_pow_le _) (Nat.cast_lt.mpr (by omega))

theorem shiftMatrix_zero_apply (i : Fin m) (j : Fin n) :
    shiftMatrix m n (0:K) i j = if i.val = j.val then 1 else 0 := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · simp [shiftMatrix, h.ne, zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp [shiftMatrix, h]
  · simp [shiftMatrix, h.ne', Nat.choose_eq_zero_of_lt h]

@[simp] theorem shiftMatrix_zero : shiftMatrix n n (0:K) = 1 := by
  ext
  simp [shiftMatrix_zero_apply, Matrix.one_apply, Fin.ext_iff]

variable [Fintype I] [DecidableEq I]

theorem shiftMatrix_mul_packPoly (m : ℕ) (x : K) (A : Matrix I J K[X])
    (h : ∀ i j, (A i j).degree < n) :
    (shiftMatrix m n x ⊗ₖ 1) * packPoly n A = packPoly m (move x A) := by
  ext ⟨k,i⟩ j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, packPoly_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact shiftMatrix_mulVec m x (A i j) (h i j) k

theorem shiftMatrix_mul (m : ℕ) (x : K) (M : Matrix (Fin n × I) J K) :
    (shiftMatrix m n x ⊗ₖ 1) * M = packPoly m (move x (unpack M)) := by
  simpa using shiftMatrix_mul_packPoly m x _ (degree_unpack M)

end Shift

section Trim
variable [CommRing K] (m n : ℕ)

@[simp] theorem shiftMatrix_mul_neg (x : K) :
    shiftMatrix m m x * shiftMatrix m m (-x) = 1 := by
  rw [shiftMatrix_mul_shiftMatrix _ le_rfl, add_neg_cancel, shiftMatrix_zero]

@[simp] theorem shiftMatrix_neg_mul (x : K) :
    shiftMatrix m m (-x) * shiftMatrix m m x = 1 := by
  rw [shiftMatrix_mul_shiftMatrix _ le_rfl, neg_add_cancel, shiftMatrix_zero]

theorem shiftMatrix_mul_trim (x : K) :
    shiftMatrix m m x * trim m n x = shiftMatrix m n x := by
  rw [trim, ← Matrix.mul_assoc, shiftMatrix_mul_neg, Matrix.one_mul]

theorem trim_of_le (h : n ≤ m) (x : K) : trim m n x = shiftMatrix m n 0 := by
  rw [trim, shiftMatrix_mul_shiftMatrix _ h, neg_add_cancel]

@[simp] theorem trim_self (x : K) : trim m m x = 1 := by
  rw [trim_of_le _ _ le_rfl, shiftMatrix_zero]

end Trim

section Layout
variable {X Y P Q U : Type}

theorem layout_apply (A : Matrix (I × X × P) (J × Y × Q) K) (i j) :
    layout A i j = A (i.1.1, i.1.2, i.2) (j.1.1, j.1.2, j.2) := rfl

@[simp] theorem layout_one [Zero K] [One K] [DecidableEq I] [DecidableEq X] [DecidableEq P] :
    layout (1 : Matrix (I × X × P) (I × X × P) K) = 1 :=
  Matrix.submatrix_one_equiv _

theorem layout_mul [AddCommMonoid K] [Mul K] [Fintype S] [Fintype T] [Fintype U]
    (A : Matrix (I × X × P) (S × T × U) K) (B : Matrix (S × T × U) (J × Y × Q) K) :
    layout (A * B) = layout A * layout B :=
  (Matrix.submatrix_mul_equiv ..).symm

theorem layout_tensor [Semigroup K] (A : Matrix I J K)
    (B : Matrix X Y K) (C : Matrix P Q K) :
    layout (A ⊗ₖ (B ⊗ₖ C)) = (A ⊗ₖ B) ⊗ₖ C :=
  Matrix.ext fun _ _ => (mul_assoc ..).symm

theorem layout_tensor_one [Semiring K] [DecidableEq X] [DecidableEq P] (A : Matrix I J K) :
    layout (A ⊗ₖ (1 : Matrix (X × P) (X × P) K)) = (A ⊗ₖ 1) ⊗ₖ 1 := by
  rw [← layout_tensor, Matrix.one_kronecker_one]

theorem layout_conv_tensor [CommSemiring K] (m n : ℕ)
    (A : Matrix I J K⟦X⟧) (B : Matrix P Q K) :
    layout (conv m n (A ⊗ₖ (B.map PowerSeries.C))) = conv m n A ⊗ₖ B := by
  ext
  simp only [layout_apply, conv, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.map_apply]
  split <;> simp

theorem layout_conv_tensor_one [CommSemiring K] [DecidableEq P] (m n : ℕ)
    (A : Matrix I J K⟦X⟧) :
    layout (conv m n (A ⊗ₖ (1 : Matrix P P K⟦X⟧))) = conv m n A ⊗ₖ 1 := by
  simpa using layout_conv_tensor m n A (1 : Matrix P P K)

theorem layout_sandwich [Ring K]
    [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
    (t : Tape K) (m i : ℕ) (F : Matrix (X × P) (Y × Q) K⟦X⟧) :
    layout (t.sandwich m i F) =
      ((t.shifts m i t.depth ⊗ₖ 1) ⊗ₖ 1) * layout (conv (t.len m t.depth) m F) := by
  rw [Tape.sandwich, layout_mul, layout_tensor_one]

end Layout

namespace Tape
variable [Ring K] (t : Tape K) (m : ℕ)
variable {V M : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

theorem exec_zero (F : ∀ i, Matrix (V (i+1)) (V i) K⟦X⟧) :
    t.exec m 0 F = 1 := rfl

theorem exec_succ (s : ℕ) (F : ∀ i, Matrix (V (i+1)) (V i) K⟦X⟧) :
    t.exec m (s+1) F = t.sandwich m s (F s) * t.exec m s F := by
  rw [exec, exec, msteps]

theorem gate_zero (F : Steps V M K⟦X⟧) : t.gate m 0 F = 1 := by
  rw [gate, exec_zero, layout_one]

theorem gate_succ (s : ℕ) (F : Steps V M K⟦X⟧) :
    t.gate m (s+1) F = layout (t.sandwich m s (F s)) * t.gate m s F := by
  rw [gate, gate, exec_succ, layout_mul]

end Tape

section Memory
variable {P Q : Type}

/-- Fix the second indices to read a block. -/
def band (A : Matrix (I × P) (J × Q) K) (p : P) (q : Q) : Matrix I J K :=
  Matrix.of fun i j => A (i,p) (j,q)

theorem band_tensor_left [Semiring K] [Fintype S] [Fintype P] [DecidableEq P]
    (A : Matrix I S K) (B : Matrix (S × P) (J × Q) K) (p q) :
    band ((A ⊗ₖ 1) * B) p q = A * band B p q := by
  ext
  simp [band, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem band_tensor_right [Semiring K] [Fintype S] [Fintype Q] [DecidableEq Q]
    (A : Matrix (I × P) (S × Q) K) (B : Matrix S J K) (p q) :
    band (A * (B ⊗ₖ 1)) p q = band A p q * B := by
  ext
  simp [band, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem band_layout_conv [Semiring K]
    (A : Matrix (I × P) (J × Q) K⟦X⟧) (m n : ℕ) (p q) :
    band (layout (conv m n A)) p q = conv m n (band A p q) := rfl

end Memory

section Map
variable [CommSemiring K] {L : Type} [CommSemiring L] (f : K →+* L)

theorem map_pack (n : ℕ) (A : Matrix I J K⟦X⟧) :
    (pack n A).map f = pack n (A.map (PowerSeries.map f)) := by
  ext; simp [pack_apply]

theorem map_packPoly (n : ℕ) (A : Matrix I J K[X]) :
    (packPoly n A).map f = packPoly n (A.map (Polynomial.map f)) := by
  ext; simp [packPoly_apply]

theorem map_probe (n : ℕ) (A : Matrix I J K⟦X⟧) :
    (probe n A).map f = probe n (A.map (PowerSeries.map f)) := by
  ext; simp [probe_apply]

theorem map_asSeries (A : Matrix I J K[X]) :
    (asSeries A).map (PowerSeries.map f) = asSeries (A.map (Polynomial.map f)) := by
  ext; simp

theorem map_move (A : Matrix I J K[X]) (x : K) :
    (move x A).map (Polynomial.map f) = move (f x) (A.map (Polynomial.map f)) := by
  ext i j : 1
  simp [Polynomial.taylor_apply, Polynomial.map_comp]

end Map

end OAI.NumberTheory.Transcendence.MumfordTate.L

end
end
end

-- OAI.NumberTheory.Transcendence.MumfordTate.L.Space
section

/-!
# Measurement core interface (paper 1, §§M and L)

We isolate the linear data for the archimedean stations and raw cusp germs.
It will be accompanied by markings on finite covers, separately specified.
This data is for proving the headlines of paper 1; not intended to state a
measurement characterization or to be a full notion of measured space.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Curves
open Matrix
open Path.Homotopic.Quotient

open Polynomial in
/-- Punctured line with a small positive rational anchor `a` near the cusp 0.
The choice of scale in `shape` anticipates uniform denominator bounds at every
finite place; `sep` has its ordinary algebraic meaning, not a metric bound. -/
structure Base where
  line : Line ℚ
  sep : line.d.Separable
  shape : ∃ Q : ℤ[X], Q.coeff 0 = 1 ∧ line.d = X * Q.map (algebraMap ℤ ℚ)
  card : 2 ≤ (line.poles (algebraMap ℚ ℂ)).card
  a : ℚ
  pos : 0 < a
  small : 10 * a ≤ 1
  clear : ∀ z ∈ line.poles (algebraMap ℚ ℂ), z ≠ 0 → 10 * (a:ℝ) < ‖z‖

namespace Base

variable (B : Base)

/-- Finite punctures. -/
abbrev poles : Finset ℂ := B.line.poles (algebraMap ℚ ℂ)

/-- The analytic punctured plane. -/
abbrev plane : Set ℂ := U B.poles

lemma pos_real : 0 < (B.a:ℝ) := by exact_mod_cast B.pos

lemma norm_a : ‖(B.a:ℂ)‖ = (B.a:ℝ) := by
  simp [abs_of_pos B.pos_real]

lemma zero_mem : (0:ℂ) ∈ B.poles := by
  obtain ⟨Q, -, hd⟩ := B.shape
  rw [poles, B.line.mem_poles, hd, Polynomial.eval₂_mul, Polynomial.eval₂_X, zero_mul]

lemma ne_zero (z : B.plane) : (z:ℂ) ≠ 0 :=
  fun h => z.prop (h.symm ▸ B.zero_mem)

lemma mem_plane {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ ≤ 10 * (B.a:ℝ)) :
    z ∈ B.plane :=
  fun h => (B.clear z h hz).not_ge hz'

/-- Reference Betti fiber is at this point. -/
abbrev anchor : B.plane :=
  ⟨B.a, B.mem_plane (by exact_mod_cast B.pos.ne') (by rw [B.norm_a]; linarith [B.pos_real])⟩

/-- Loops at the reference point. -/
abbrev Loop := πpath B.anchor B.anchor

/-- The path lies inside a punctured cusp disk. -/
def InCusp {x y : B.plane} (p : Path x y) : Prop :=
  ∀ t, ‖(p t : ℂ)‖ < 2 * (B.a:ℝ)

end Base

/-- Path-chart data and row reader in the supplied lattice bases. -/
structure FlatData (T F : Type) [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    extends Base where
  /-- Monodromy on E = F ⊕ T, bottom F then top T. -/
  M : toBase.Loop → GL (F ⊕ T) ℤ
  /-- Reader row. -/
  R : F ⊕ T → ℤ
  /-- Writer column in bottom coordinates. -/
  W : F → ℂ

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]

namespace FlatData
variable (C : FlatData T F)

/-- Extension of scalars of the monodromy. -/
abbrev MC (p : C.Loop) : GL (F ⊕ T) ℂ :=
  GeneralLinearGroup.map (algebraMap ℤ ℂ) (C.M p)

/-- Transported station reader covector along a loop. -/
def readRow (p : C.Loop) : F ⊕ T → ℤ := C.R ᵥ* (C.M p)⁻¹.val

/-- Extension of scalars of the transported reader row. -/
def readC (p : C.Loop) : F ⊕ T → ℂ := fun i => ↑(C.readRow p i)

/-- Transported station writer column along a loop. -/
def writeCol (p : C.Loop) : F → ℂ :=
  (C.MC p).val.toBlocks₁₁ *ᵥ C.W

end FlatData

/-- `PSDenom` means a denominator bound for the entire series, not
per-coefficient bounded exponential growth. -/
def PSDenom (s : PowerSeries ℚ) : Prop :=
  ∃ d : ℕ, d ≠ 0 ∧ ∀ j, IsIntegral ℤ ((d:ℚ) * PowerSeries.coeff j s)

/--
Measurement core, common to many tests and levels. Only the parts of measured data
needed by stations are stored: for example, no Gauss–Manin connection matrix,
p-adic quotient periods, or primitivity condition on the reader is needed here.
-/
structure Core (T F : Type) [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    extends FlatData T F where
  reader_ne : ∃ i : F, R (.inl i) ≠ 0
  reader_span : Submodule.span ℂ (Set.range toFlatData.readC) = ⊤
  writer_span : Submodule.span ℂ (Set.range toFlatData.writeCol) = ⊤
  P : GL T ℂ
  /-- Betti (flat) to dR (raw) pathwise chart. -/
  A : {x : toFlatData.plane} → πpath toFlatData.anchor x → GL (F ⊕ T) ℂ
  A_mon (p : toFlatData.Loop) {x} (q : πpath toFlatData.anchor x) :
    A (p.trans q) = A q * toFlatData.MC p
  A₂₁ {x} (p : πpath toFlatData.anchor x) : (A p).val.toBlocks₂₁ = 0
  A₂₂ {x} (p : πpath toFlatData.anchor x) : (A p).val.toBlocks₂₂ = P.val
  A_analytic {x} (p : πpath toFlatData.anchor x) (i j) :
    AnalyticAt ℂ (fun y => (A (p.trans (direct x (toU _ y)))).val i j) (x : ℂ)
  rd : F ⊕ T → PowerSeries ℚ
  wd : F → PowerSeries ℚ
  rd_denom (i) : PSDenom (rd i)
  wd_denom (i) : PSDenom (wd i)
  matches_cusp : ∃ δ : ℝ, 0 < δ ∧
    ∀ (x : toFlatData.plane), ‖(x:ℂ)‖ < δ →
    ∀ p : Path toFlatData.anchor x, toFlatData.InCusp p →
      (∀ i, HasSum (fun j => ((PowerSeries.coeff j (rd i):ℚ) : ℂ) * (x:ℂ)^j)
        (((fun i => (R i : ℂ)) ᵥ* (A (mk p))⁻¹.val) i)) ∧
      (∀ i, HasSum (fun j => ((PowerSeries.coeff j (wd i):ℚ) : ℂ) * (x:ℂ)^j)
        (((A (mk p)).val.toBlocks₁₁ *ᵥ W) i))

end OAI.NumberTheory.Transcendence.MumfordTate.L

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.TaylorShift
section

/-!
# Binomial translation of holomorphic Taylor coefficients
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence

open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℂ → E} {x y : ℂ} {r : ℝ}

/-- Normalized derivative. -/
def tcoeff (f : ℂ → E) (x : ℂ) (n : ℕ) :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n f x

open Filter Topology

theorem tcoeff_congr {g : ℂ → E} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    tcoeff f x n = tcoeff g x n := by
  rw [tcoeff, tcoeff, h.iteratedDeriv_eq]

variable [CompleteSpace E]

theorem hasSum_tcoeff_shift (hf : DifferentiableOn ℂ f (ball x r))
    (hy : y ∈ ball x r) (i : ℕ) :
    HasSum (fun j => ((j.choose i : ℂ) * (y - x) ^ (j - i)) • tcoeff f x j)
      (tcoeff f y i) := by
  have hd : DifferentiableOn ℂ (iteratedDeriv i f) (ball x r) := by
    intro z hz
    refine AnalyticAt.differentiableAt ?_ |>.differentiableWithinAt
    induction i with
    | zero =>
      rw [iteratedDeriv_zero]
      exact hf.analyticAt (isOpen_ball.mem_nhds hz)
    | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
  refine (hasSum_nat_add_iff' i).mp ?_
  rw [Finset.sum_eq_zero (by
    intro j hj; rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero,
      zero_mul, zero_smul]), sub_zero]
  refine ((Complex.hasSum_taylorSeries_on_ball hd hy).const_smul (i.factorial : ℂ)⁻¹).congr_fun ?_
  intro j
  simp only [Nat.add_sub_cancel, tcoeff, iteratedDeriv_eq_iterate, smul_smul,
    Function.iterate_add_apply]
  congr 1
  have hn (m : ℕ) : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp [hn]
  rw [← Nat.add_choose_mul_factorial_mul_factorial]
  simp only [Nat.cast_mul]
  ring

theorem norm_tcoeff_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    {C : ℝ} (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖tcoeff f x n‖ ≤ C / r ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
  rw [tcoeff, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀]
  · rwa [← mul_div_assoc]
  exact_mod_cast n.factorial_pos

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.MumfordTate.L.Payload
section

/-!
# Jets in a payload (§§L.2–9 of paper 1, analytic part)

This file states the complex-analytic jet programming theorem we need
(`JetTheorem`). It combines:

* uniform continuation for the good operation;
* localization (extraction of paths) for the terminal operation;
* the generic-rank mechanism for bridging two payloads.

Think of a payload as the same operator script in two languages:
a raw one over the ring of power series and a model one in flat coordinates.
It also specifies the changes of coordinates. With regularity and quantitative
bounds on this data, `JetTheorem` guarantees approximations of **single gates**,
each comprising many jet shortenings and station calls.

We allow bad conditioning in the raw coordinates, useful for working in
algebraic bundle frames with uniformity in the number of sheets (see the
application in §B). Analytic bounds can instead be expressed via
auxiliary physical coordinates. This setting handles even the *good* operation,
asked only to work modulo low rank. When bridging, raw coordinates suffice.

Norm bounds are mostly logarithmic; logs natural throughout. Inputs use
operator norms (on sup-norm spaces); results use `MatrixApprox.Near`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Curves.Kernel MatrixApprox
open Matrix
open scoped Kronecker Matrix.Norms.Operator

/-! ## Coordinate conventions -/

variable {K X X' Y Y' : Type}

/-- Act on just the state. -/
def warped [Semiring K]
    [Fintype Y] [Fintype X]
    {T U : Type} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]
    (C : Matrix Y' Y K) (A : Matrix (Y × T) (X × U) K) (D : Matrix X X' K) :
    Matrix (Y' × T) (X' × U) K :=
  (C ⊗ₖ 1) * A * (D ⊗ₖ 1)

/-- Taylor expansion of a function into matrices. -/
def matSeries (x : ℂ) (f : ℂ → Matrix Y X ℂ) :
    Matrix Y X (PowerSeries ℂ) :=
  of fun i j => taylorSeries x (fun z => f z i j)

variable {B : Base}

/-- Forward change of jet coordinates: global coefficients in raw basis
to coefficients at anchor in basis given by `g`. -/
def intoJet [Fintype X] [DecidableEq X] (m : ℕ)
    (g : B.plane → GL X ℂ) : Matrix (Fin m × X) (Fin m × X) ℂ :=
  conv m m (matSeries B.a (fun z => (g (toU B.poles z)).val)) *
    (shiftMatrix m m (B.a : ℂ) ⊗ₖ 1)

/-- Backward change. -/
def fromJet [Fintype X] [DecidableEq X] (m : ℕ)
    (g : B.plane → GL X ℂ) : Matrix (Fin m × X) (Fin m × X) ℂ :=
  (shiftMatrix m m (-(B.a : ℂ)) ⊗ₖ 1) *
    conv m m (matSeries B.a (fun z => (g (toU B.poles z))⁻¹.val))

abbrev GateMat (S M : ℕ → Type) (K : Type) (m q : ℕ) :=
  Matrix ((Fin m × S q) × M q) ((Fin m × S 0) × M 0) K

abbrev Meters (B : Base) (S : ℕ → Type)
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] :=
  ∀ i, B.plane → GL (S i) ℂ

variable {S M : ℕ → Type}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

/-- Gate in jet coordinates determined by `H` as above. -/
def Tape.view (t : Tape ℂ) (m q : ℕ) (H : Meters B S)
    (F : Steps S M (PowerSeries ℂ)) :
    GateMat S M ℂ m q :=
  warped (intoJet m (H q)) (t.gate m q F) (fromJet m (H 0))

/-! ## Payload specification -/

open Path.Homotopic.Quotient

/-- At a state interface: analytic change of coordinates.
Chart carries the flat coordinates to the raw coordinates. -/
structure Stage (B : Base) (X : Type) [Fintype X] [DecidableEq X] where
  mon : B.Loop → GL X ℂ
  chart : {x : B.plane} → πpath B.anchor x → GL X ℂ

structure Stage.Valid [Fintype X] [DecidableEq X] (s : Stage B X) : Prop where
  trans (p : B.Loop) {x : B.plane} (q : πpath B.anchor x) :
    s.chart (p.trans q) = s.chart q * s.mon p
  analytic {x} (p : πpath B.anchor x) (i j) :
    AnalyticAt ℂ (fun y => (s.chart (p.trans (direct x (toU _ y)))).val i j) (x : ℂ)

structure Payload (B : Base) (S M : ℕ → Type)
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] where
  stage : ∀ i, Stage B (S i)
  model : Steps S M ℂ
  station : Steps S M (PowerSeries ℂ)

namespace Payload

variable (P : Payload B S M)

/-- Station action along a path. -/
def along (i : ℕ) {x : B.plane} (p : πpath B.anchor x) :=
  warped ((P.stage (i+1)).chart p).val (P.model i) ((P.stage i).chart p)⁻¹.val

structure Valid (q : ℕ) : Prop where
  stage (i) : i ≤ q → (P.stage i).Valid
  cusp (i) : i < q → ∃ δ : ℝ, 0 < δ ∧ ∀ (x : B.plane), ‖(x:ℂ)‖ < δ →
    ∀ p : Path B.anchor x, B.InCusp p → ∀ j k,
      HasSum (fun n => PowerSeries.coeff n (P.station i j k) * (x:ℂ)^n)
        (P.along i (Path.Homotopic.Quotient.mk p) j k)

abbrev flat : Meters B S := fun i x => ((P.stage i).chart (direct B.anchor x))⁻¹

def flatGate (t : Tape ℂ) (m q : ℕ) : GateMat S M ℂ m q :=
  t.view m q P.flat P.station

end Payload

/-! ## Quantitative regularity of the data -/

def BothLE [Fintype X] [DecidableEq X] (r : ℝ) (g : GL X ℂ) : Prop :=
  ‖g.val‖ ≤ r ∧ ‖g⁻¹.val‖ ≤ r

/-- A meter at an interface is an auxiliary raw-to-physical coordinate
change `g`. It needn't vary analytically (except near the anchor), but we
ask that it's analytic up to reindexing, more generally up to isometries,
and that it has moderate growth. There is no bound on `C` below. -/
def Moderate [Fintype X] [DecidableEq X] (g : B.plane → GL X ℂ) (d : ℕ) : Prop :=
  (∃ C : ℝ, ∀ x : B.plane, BothLE
    (C * (max 1 ‖(x:ℂ)‖)^d / ‖B.line.d.eval₂ (algebraMap ℚ ℂ) x‖)
    (g x)) ∧
  (∃ v : (x : B.plane) → πpath B.anchor x → GL X ℂ,
    (∀ x p, BothLE 1 (v x p * (g x)⁻¹)) ∧
    ∀ x (p : πpath B.anchor x) (i j),
      AnalyticAt ℂ (fun y => (v _ (p.trans (direct x (toU _ y)))).val i j) (x : ℂ))

/-- Analytic at least on the anchor disk, in the indicated coordinates. -/
def Around [Fintype X] [DecidableEq X] (g : B.plane → GL X ℂ) (R : ℝ) : Prop :=
  ∀ i j, AnalyticOnNhd ℂ (fun z => (g (toU _ z)).val i j) (Metric.ball B.a (1/R))

/-- `d`: moderateness exponent. `R`: gross geometry allowance.
`L`: cutoff parameter, assumed sufficiently large depending on geometry,
precision and rank tolerance, *not* on `m` or payloads.
All norm growths are tested via paths of bounded length.

For the ordinary case (physical = raw), take `g = 1`.
-/
structure Payload.Mild (P : Payload B S M) (q m d : ℕ) (R L : ℝ) (g : Meters B S) :
    Prop extends P.Valid q where
  regular : g = 1 ∨ ∀ i, i ≤ q → Moderate (g i) d ∧ Around (g i) R
  growth (i) : i ≤ q → ∀ x (p : πpath B.anchor x),
    Short L ⌈L⌉₊ p → BothLE (Real.exp (m / L)) (g i x * (P.stage i).chart p)
  size (i) : i < q → ‖P.model i‖ ≤ Real.exp (m / L)

/-- State-memory size bound at all interfaces. -/
def Cap (S M : ℕ → Type)
    [∀ i, Fintype (S i)] [∀ i, Fintype (M i)] (q : ℕ) (D : ℝ) : Prop :=
  ∀ i, i ≤ q → (Fintype.card (S i × M i) : ℝ) ≤ D

/-! ## Path expansions -/

namespace Payload
variable (P : Payload B S M)

/-- A step with output loop `u` and input loop `v`. -/
def letter (i : ℕ) (u v : B.Loop) :=
  warped ((P.stage (i+1)).mon u).val (P.model i) ((P.stage i).mon v)⁻¹.val

/-- A path word. -/
def word (q : ℕ) (u v : ℕ → B.Loop) :=
  msteps (V := fun i => S i × M i)
    (fun i => P.letter i (u i) (v i)) q

/-- Good action target. -/
def ideal (m q : ℕ) (u : ℕ → B.Loop) : GateMat S M ℂ m q :=
  layout (1 ⊗ₖ P.word q u u)

end Payload

/-- A finite alphabet of itineraries for path expansions.
Independent of payload. -/
structure Alphabet (B : Base) where
  Tag : Type
  [finite : Fintype Tag]
  out : Tag → ℕ → B.Loop
  inp : Tag → ℕ → B.Loop

instance fieldb527p0 : OAI.projectionType (@Alphabet.finite) := @Alphabet.finite

def Payload.expansion (P : Payload B S M) (m q : ℕ) (A : Alphabet B)
    (f : A.Tag → Matrix (Fin m) (Fin m) ℂ) :
    GateMat S M ℂ m q :=
  layout (∑ a, f a ⊗ₖ P.word q (A.out a) (A.inp a))

/-- Loop length test. -/
def Quick (N : ℝ) (p : B.Loop) : Prop :=
  Short N ⌈N⌉₊ p

/-! ## Bridge test -/

namespace Payload

/-- Change of state transported along `p`. -/
def via (P P' : Payload B S M) (W : ∀ i, GL (S i) ℂ) (i : ℕ) (p : B.Loop) :=
  (P'.stage i).mon p * W i * ((P.stage i).mon p)⁻¹

def defect (P P' : Payload B S M) (W : ∀ i, GL (S i) ℂ)
    (i : ℕ) (p : B.Loop) :
    Matrix (S (i+1) × M (i+1)) (S i × M i) ℂ :=
  ((via P P' W (i+1) p).val ⊗ₖ 1) * P.model i -
  P'.model i * ((via P P' W i p).val ⊗ₖ 1)

/-- Bridge test from `P` to `P'`, tolerating minor exceptions at the
individual stations. E.g. the columns of each defect might be supported in
an exceptional set independent of the loop. We express this via a common
low-rank right multiplier. -/
def Linked (P P' : Payload B S M) (q : ℕ) (D N h : ℝ) : Prop :=
  ∃ W : ∀ i, GL (S i) ℂ,
    (∀ i, i ≤ q → BothLE (Real.exp h) (W i)) ∧
    ∀ i, i < q → ∃ E : Matrix (S i × M i) (S i × M i) ℂ,
      LowRank (D / N) E ∧
      ∀ p, Quick N p → P.defect P' W i p * E = P.defect P' W i p

end Payload

/-! ## The quantitative theorem -/

structure JetGeometry (B : Base) (R : ℝ) : Prop extends Geometry B.poles R where
  clear : 10 ≤ R * (B.a:ℝ)
  denom : (B.a.den:ℝ) ≤ R

/-- Tape format and height guarantee. -/
structure Tape.Special (t : Tape qbar) (a : ℚ) (H : ℝ) : Prop where
  depth_pos : 0 < t.depth
  depth_le : (t.depth:ℝ) ≤ H
  size_pos (j) : 0 < t.size j
  size_le (j) : (t.size j:ℝ) ≤ H
  size_mono : Monotone t.size
  start (i) : t.center i 0 = a
  arch (σ : qbar →+* ℂ) (i j) : ‖σ (t.center i j)‖ ≤ H
  cleared : ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ H ∧ ∀ i j, ∃ s t' : ℤ,
    (n:ℂ) * (t.center i j:ℂ) = s + t' * Complex.I

/-- Budget in loop length and log alphabet size; inverse bad-rank fraction. -/
def reach (H K ρ : ℝ) : ℝ := (H * K / ρ) ^ 100

/-- State-side restrictions, bounded. -/
def StateFrom {X Y U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (h : ℝ)
    (A B : Matrix (Y × V) (X × U) ℂ) : Prop :=
  ∃ (C : Matrix Y Y ℂ) (D : Matrix X X ℂ),
    MatSmall h C ∧ MatSmall h D ∧ A = warped C B D

abbrev Tape.here (t : Tape qbar) : Tape ℂ := t.map (algebraMap qbar ℂ)

/-- Guarantees for one payload. -/
structure Guarantees (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar)
    (d : ℕ) (R H K ρ N L : ℝ) (A : Alphabet B)
    (P : Payload B S M) (g : Meters B S) (m : ℕ) (D : ℝ) : Prop where
  good :
    Near (ρ * m * D) (-(R*m)) (P.flatGate t.here m q) (P.ideal m q u)
  ideal : MatSmall m (P.ideal m q u)
  terminal (σ : qbar →+* ℂ) :
    ∃ f, (∀ a, MatSmall (H*m) (f a)) ∧ MatSmall (H*m) (P.expansion m q A f) ∧
      Near (ρ * m * D) (-(K*m)) (P.flatGate (t.map σ) m q) (P.expansion m q A f)
  physical (t' : Tape ℂ) :
    StateFrom (H*m) (P.flatGate t' m q) (t'.view m q g P.station) ∧
    StateFrom (H*m) (t'.view m q g P.station) (P.flatGate t' m q)

  ordinary (hg : g = 1) (t' : Tape ℂ) :
    StateFrom (H*m) (P.flatGate t' m q) (t'.gate m q P.station) ∧
    StateFrom (H*m) (t'.gate m q P.station) (P.flatGate t' m q)
  ordinary_small (hg : g = 1) (σ : qbar →+* ℂ) :
    MatSmall (H*m) ((t.map σ).gate m q P.station)
  bridge (hg : g = 1) (P' : Payload B S M)
      (h' : P'.Mild q m d R L 1)
      (h : P.Linked P' q D N (m / L))
      (σ : qbar →+* ℂ) :
    ∃ C F, MatSmall (H*m) C ∧ MatSmall (H*m) F ∧
      Near (ρ * m * D) (-(K*m)) ((t.map σ).gate m q P.station)
        (warped C ((t.map σ).gate m q P'.station) F)

structure GuaranteesAll (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar)
    (d : ℕ) (R H K ρ N L : ℝ) (A : Alphabet B) : Prop where
  le : N ≤ L
  count : (Fintype.card A.Tag:ℝ) ≤ Real.exp N
  quick (a i) : Quick N (A.out a i) ∧ Quick N (A.inp a i)
  run {S M : ℕ → Type}
      [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
      [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
      {P : Payload B S M} {g : Meters B S} {m : ℕ} {D : ℝ} :
    L ≤ m → Cap S M q D → P.Mild q m d R L g →
    Guarantees q u t d R H K ρ N L A P g m D

/-- Specification for a tape furnished by the jet theorem. -/
structure Runs (R H : ℝ) (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar) :
    Prop extends t.Special B.a H where
  guarantees (d : ℕ) {K ρ : ℝ} : 1 ≤ K → 0 < ρ → ρ ≤ 1 →
    ∃ L A, GuaranteesAll q u t d R H K ρ (reach H K ρ) L A

/-- A loose absolute bound for the cost parameter. -/
def jetCost (R : ℝ) : ℝ := Real.exp^[100] R

/--
**Analytic jet programming theorem.**

Fix a base, number of steps, and desired station transport loops, bounding
all sizes as well as desired good-action precision by `R`.

There is a tape with fixed size and height allowances bounded by
`jetCost R`. That same tape works at all precision requests `K` for the
terminal action and bridges, and all rank fraction requests `ρ`.
Namely it has the above guarantees uniformly in the payload, including
dimension, for sufficiently large jet lengths `m`, provided the regularity
and growth tests hold to a sufficiently large cutoff.
-/
class JetTheorem : Prop where
  program {B : Base} {R : ℝ} (geom : JetGeometry B R)
      (q : ℕ) (u : ℕ → B.Loop) (hq : q ≤ R) (hu : ∀ i, i < q → Quick R (u i)) :
    ∃ t, Runs R (jetCost R) q u t

end OAI.NumberTheory.Transcendence.MumfordTate.L

end
end
end

-- OAI.NumberTheory.Transcendence.MumfordTate.L.TapeBounds
section

/-!
# Cost of jet programs

For the norm bounds here we use the supremum entry norm in ultrametric
spaces, and otherwise the ℓ∞ operator norm (max absolute row sum).
This convention makes rectangular multiplication always submultiplicative.
(The former is also an ℓ∞ operator norm, though not the one given by row
sums.)

`Paid b A` indicates the norm bound exp b in this convention.
There is no rank/dimension factor in the resulting tape bounds.

Logs natural throughout.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Matrix MatrixApprox
open Real (exp)
open scoped Matrix.Norms.Operator Kronecker

variable {K U V W X Y : Type} [NormedField K]
  [Fintype U] [Fintype V] [Fintype W] [Fintype X] [Fintype Y]
  {a b : ℝ} {A B : Matrix U V K}

open Classical in
/-- Charge for adding two terms at the same cost bound. -/
def fee (K : Type) [NormedField K] : ℝ :=
  if IsUltrametricDist K then 0 else 1

theorem fee_free (K : Type) [NormedField K] [IsUltrametricDist K] : fee K = 0 :=
  ite_eq_left ‹_›

theorem fee_nonneg : 0 ≤ fee K := by unfold fee; split <;> norm_num
theorem fee_le : fee K ≤ 1 := by unfold fee; split <;> norm_num

open Classical in
def Paid (b : ℝ) (A : Matrix U V K) : Prop :=
  if IsUltrametricDist K then MatSmall b A else ‖A‖ ≤ exp b

namespace Paid

theorem ultra [h : IsUltrametricDist K] : Paid a A ↔ MatSmall a A := by
  rw [Paid, ite_eq_left h]

theorem arch (h : ¬ IsUltrametricDist K) : Paid a A ↔ ‖A‖ ≤ exp a := by
  rw [Paid, ite_eq_right h]

theorem mono (h : Paid a A) (hab : a ≤ b) : Paid b A := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.mono hab
  · exact h.trans (Real.exp_le_exp.mpr hab)

theorem of_op (h : ‖A‖ ≤ exp a) : Paid a A := by
  unfold Paid
  split
  · exact MatSmall.of_op h
  · exact h

theorem small (h : Paid a A) : MatSmall a A := by
  unfold Paid at h
  split at h
  · exact h
  · exact MatSmall.of_op h

theorem op {A : Matrix U V ℂ} (h : Paid a A) : ‖A‖ ≤ exp a := by
  have hc : ¬ IsUltrametricDist ℂ := by
    intro
    have := IsUltrametricDist.norm_natCast_le_one ℂ 2
    norm_num at this
  exact (arch hc).mp h

theorem zero : Paid a (0 : Matrix U V K) :=
  of_op (by rw [norm_zero]; exact Real.exp_nonneg _)

theorem one [DecidableEq U] : Paid 0 (1 : Matrix U U K) :=
  of_op (by rw [Real.exp_zero]; exact opNorm_one_le)

theorem neg (h : Paid a A) : Paid a (-A) := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.neg
  · rwa [norm_neg]

private theorem two_le_exp : 2 ≤ exp 1 := by
  simpa [one_add_one_eq_two] using Real.add_one_le_exp 1

theorem add (h : Paid a A) (k : Paid a B) : Paid (a + fee K) (A + B) := by
  unfold Paid fee at *
  split_ifs at h k ⊢
  · rw [add_zero]
    exact fun i j => (IsUltrametricDist.norm_add_le_max (A i j) (B i j)).trans
      (max_le (h i j) (k i j))
  · refine (norm_add_le ..).trans ((add_le_add h k).trans ?_)
    rw [Real.exp_add, ← mul_two]
    exact mul_le_mul_of_nonneg_left two_le_exp (Real.exp_nonneg _)

theorem sub (h : Paid a A) (k : Paid a B) : Paid (a + fee K) (A - B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Paid a A) {B : Matrix V W K} (k : Paid b B) : Paid (a + b) (A * B) := by
  unfold Paid at *
  split_ifs at h k ⊢
  · intro i j
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _)
      fun _ _ => norm_mul_le_exp (h ..) (k ..)
  · rw [Real.exp_add]
    exact (linfty_opNorm_mul ..).trans (mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _))

theorem kron (h : Paid a A) {B : Matrix X Y K} (k : Paid b B) :
    Paid (a + b) (A ⊗ₖ B) := by
  unfold Paid at *
  split_ifs at h k ⊢
  · exact fun _ _ => norm_mul_le_exp (h ..) (k ..)
  · rw [Real.exp_add]
    exact (opNorm_kronecker_le ..).trans (mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _))

theorem kron_one (h : Paid a A) (X : Type) [Fintype X] [DecidableEq X] :
    Paid a (A ⊗ₖ (1 : Matrix X X K)) := by
  simpa only [add_zero] using h.kron (one (U := X))

theorem submatrix (h : Paid a A) (u : X → U) {v : Y → V} (hv : Function.Injective v) :
    Paid a (A.submatrix u v) := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.submatrix _ _
  · exact (opNorm_submatrix_le A u hv).trans h

theorem layout {U' : Type} [Fintype U']
    {A : Matrix (U' × U × V) (W × X × Y) K} (h : Paid a A) :
    Paid a (layout A) :=
  h.submatrix _ (Equiv.prodAssoc ..).injective

private theorem blocks_exp (n : ℕ) (a : ℝ) : n * exp a ≤ exp (a + n) := by
  rw [Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) (Real.exp_nonneg _)

theorem blocks {A : Matrix (U × X) (V × Y) K} (h : ∀ i j, Paid a (A.prodBlock i j)) :
    Paid (a + Fintype.card V * fee K) A := by
  unfold Paid fee at *
  split_ifs with hu
  · rw [mul_zero, add_zero]
    simp only [hu, ite_true] at h
    exact fun i j => h i.1 j.1 i.2 j.2
  · rw [mul_one]
    simp only [hu, ite_false] at h
    exact (opNorm_le_card_block (Real.exp_nonneg _) h).trans (blocks_exp ..)

theorem entries (h : MatSmall a A) : Paid (a + Fintype.card V * fee K) A := by
  unfold Paid fee
  split_ifs
  · rwa [mul_zero, add_zero]
  · rw [mul_one]
    exact h.op.trans (blocks_exp ..)

theorem steps {X : ℕ → Type} [∀ i, Fintype (X i)] [DecidableEq (X 0)]
    {A : ∀ i, Matrix (X (i + 1)) (X i) K} {n : ℕ}
    (h : ∀ i < n, Paid a (A i)) :
    Paid (a * n) (msteps A n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero, L.msteps]
    exact one
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, add_comm _ a, L.msteps]
    exact (h n (by omega)).mul (ih (fun i hi => h i (by omega)))

theorem conv (p q : ℕ) {F : Matrix Y X (PowerSeries K)}
    (h : ∀ i < p, Paid a (F.map (PowerSeries.coeff i))) :
    Paid (a + q * fee K) (conv p q F) := by
  rw [show (q : ℝ) = Fintype.card (Fin q) by rw [Fintype.card_fin]]
  refine blocks (fun i j => ?_)
  by_cases e : j.val ≤ i.val
  · rw [show (L.conv p q F).prodBlock i j = F.map (PowerSeries.coeff (i.val - j.val)) by
      ext; simp [L.conv, e]]
    exact h _ (by omega)
  · rw [show (L.conv p q F).prodBlock i j = 0 by ext; simp [L.conv, e]]
    exact zero

private theorem norm_choose (n k : ℕ) : ‖(n.choose k : K)‖ ≤ exp (n * fee K) := by
  unfold fee
  split
  · rw [mul_zero, Real.exp_zero]
    exact IsUltrametricDist.norm_natCast_le_one ..
  rw [Real.exp_nat_mul]
  have h := Nat.norm_cast_le (α := K) (n.choose k)
  rw [norm_one, mul_one] at h
  exact h.trans <|
    (show (n.choose k : ℝ) ≤ 2 ^ n by exact_mod_cast Nat.choose_le_two_pow ..).trans <|
      pow_le_pow_left₀ (by norm_num) two_le_exp n

theorem shiftMatrix (p q : ℕ) {x : K} (ha : 0 ≤ a) (hx : ‖x‖ ≤ exp a) :
    Paid (q * (2 * fee K + a)) (shiftMatrix p q x) := by
  rw [show (q : ℝ) * (2 * fee K + a) =
      q * fee K + q * a + Fintype.card (Fin q) * fee K by rw [Fintype.card_fin]; ring]
  refine entries (fun i j => norm_mul_le_exp ?_ ?_)
  · exact (norm_choose ..).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt.le) fee_nonneg))
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hx _).trans (by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) ha))

theorem trim (p q : ℕ) {x : K} (ha : 0 ≤ a) (hx : ‖x‖ ≤ exp a) :
    Paid ((p + (q : ℝ)) * (2 * fee K + a)) (trim p q x) := by
  rw [add_mul]
  exact (shiftMatrix p p ha (x := -x) (by rwa [norm_neg])).mul (shiftMatrix p q ha hx)

end Paid

namespace Tape

variable {H : ℝ}

theorem shifts_paid (t : Tape K) (m i j : ℕ)
    (h : ∀ k < j, Paid a
      (trim (t.len m k) (t.len m (k + 1)) (t.center i k))) :
    Paid (j * a) (t.shifts m i j) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact Paid.one
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, shifts]
    exact (ih (fun k hk => h k (by omega))).mul (h _ (by omega))

theorem sandwich_paid [DecidableEq Y] (t : Tape K) (m i : ℕ)
    (F : Matrix Y X (PowerSeries K))
    (h : Paid a (t.shifts m i t.depth))
    (k : ∀ j < t.len m t.depth, Paid b (F.map (PowerSeries.coeff j))) :
    Paid (a + (b + m * fee K)) (t.sandwich m i F) :=
  (h.kron_one Y).mul (Paid.conv _ _ k)

/-- Depth and size bounds, center cost. -/
structure Budget (t : Tape K) (q : ℕ) (H a : ℝ) : Prop where
  min : 1 ≤ H
  depth_le : t.depth ≤ H
  size_le : ∀ j < t.depth, t.size j ≤ H
  nonneg : 0 ≤ a
  centers : ∀ i < q, ∀ j < t.depth, ‖t.center i j‖ ≤ exp a

namespace Budget

variable {t : Tape K} {q : ℕ} (h : t.Budget q H a)
include h

theorem len (m : ℕ) {j : ℕ} (hj : j ≤ t.depth) : t.len m j ≤ H * m := by
  cases j with
  | zero => simpa using mul_le_mul_of_nonneg_right h.min (Nat.cast_nonneg m)
  | succ j =>
    rw [len_succ, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (h.size_le j hj) (Nat.cast_nonneg _)

theorem trim (m : ℕ) {i j : ℕ} (hi : i < q) (hj : j < t.depth) :
    Paid (2 * (H * m) * (2 * fee K + a))
      (trim (t.len m j) (t.len m (j + 1)) (t.center i j)) := by
  refine (Paid.trim _ _ h.nonneg (h.centers i hi j hj)).mono ?_
  rw [two_mul (H * _)]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (h.len _ hj.le) (h.len _ hj))
    (add_nonneg (mul_nonneg (by norm_num) fee_nonneg) h.nonneg)

theorem shifts (m : ℕ) {i j : ℕ} (hi : i < q) (hj : j ≤ t.depth) :
    Paid (2 * H ^ 2 * m * (2 * fee K + a))
      (t.shifts m i j) := by
  refine (t.shifts_paid m i j (fun k hk => h.trim m hi (hk.trans_le hj))).mono ?_
  rw [show 2 * H ^ 2 * m * (2 * fee K + a) =
      H * (2 * (H * m) * (2 * fee K + a)) by ring]
  apply mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans h.depth_le)
  have hH := zero_le_one.trans h.min
  exact mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (by norm_num) fee_nonneg) h.nonneg)

theorem sandwich [DecidableEq Y] (m : ℕ) {i : ℕ} (hi : i < q)
    (F : Matrix Y X (PowerSeries K))
    (k : ∀ j < t.len m t.depth, Paid b (F.map (PowerSeries.coeff j))) :
    Paid (2 * H ^ 2 * m * (2 * fee K + a) + (b + m * fee K)) (t.sandwich m i F) :=
  t.sandwich_paid _ _ F (h.shifts m hi le_rfl) k

variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (M i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (M i)]

theorem gate (m : ℕ) (F : Steps S M (PowerSeries K))
    (k : ∀ i < q, ∀ j < t.len m t.depth, Paid b ((F i).map (PowerSeries.coeff j))) :
    Paid ((2 * H ^ 2 * m * (2 * fee K + a) + (b + m * fee K)) * q)
      (t.gate m q F) :=
  Paid.layout (A := t.exec m q (V := fun i => S i × M i) F)
    (Paid.steps (X := fun i => Fin m × S i × M i)
      (fun i hi => h.sandwich m hi (F i) (k i hi)))

/-- In the ultrametric case, entrywise bound charging only stations
and centers. -/
theorem finite_gate [IsUltrametricDist K]
    (m : ℕ) (F : Steps S M (PowerSeries K))
    (k : ∀ i < q, ∀ a b' j, ‖PowerSeries.coeff j (F i a b')‖ ≤ exp b) :
    MatSmall ((2 * H ^ 2 * m * a + b) * q) (t.gate m q F) := by
  simpa [fee_free] using
    (h.gate m F (b := b)
      (fun i hi j _ => Paid.ultra.mpr (fun a b => k i hi a b j))).small

end Budget
end Tape

end OAI.NumberTheory.Transcendence.MumfordTate.L

end
end
end

-- OAI.NumberTheory.Transcendence.MumfordTate.L.MatSeries
section

/-!
# Matrix series in the jet theory

Taylor expansion API, norm estimates in the sup operator norm, inverse
coordinate change formulas.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Matrix
open scoped Kronecker Matrix.Norms.Operator Polynomial PowerSeries Topology
open Filter Metric

section
variable {I J S T : Type} {f f' : ℂ → Matrix I J ℂ} {g : ℂ → Matrix J S ℂ}
  {x : ℂ} {r : ℝ}

theorem matSeries_apply (x : ℂ) (f : ℂ → Matrix I J ℂ) (i j) :
    matSeries x f i j = taylorSeries x (fun z => f z i j) := rfl

theorem matSeries_congr (h : f =ᶠ[𝓝 x] f') :
    matSeries x f = matSeries x f' := by
  refine Matrix.ext fun i j => taylorSeries_congr ?_
  filter_upwards [h] with z hz using congrArg (· i j) hz

theorem matSeries_const (x : ℂ) (C : Matrix I J ℂ) :
    matSeries x (fun _ => C) = C.map PowerSeries.C :=
  Matrix.ext fun _ _ => taylorSeries_const ..

@[simp] theorem matSeries_zero (x : ℂ) : matSeries x (fun _ => (0 : Matrix I J ℂ)) = 0 := by
  rw [matSeries_const]; simp

@[simp] theorem matSeries_one [DecidableEq I] (x : ℂ) :
    matSeries x (fun _ => (1 : Matrix I I ℂ)) = 1 := by
  rw [matSeries_const]; simp

theorem matSeries_kronecker_one [DecidableEq S] (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    matSeries x (fun z => f z ⊗ₖ (1 : Matrix S S ℂ)) = matSeries x f ⊗ₖ 1 := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i.2 = j.2 <;>
    simp [matSeries_apply, Matrix.one_apply, h]

@[simp] theorem matSeries_constantCoeff (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    (matSeries x f).map PowerSeries.constantCoeff = f x :=
  Matrix.ext fun _ _ => constantCoeff_taylorSeries ..

theorem matSeries_poly (x : ℂ) (A : Matrix I J ℂ[X]) :
    matSeries x (fun z => A.map (Polynomial.eval z)) = asSeries (move x A) :=
  Matrix.ext fun _ _ => taylorSeries_polynomial ..

theorem matSeries_poly_zero (A : Matrix I J ℂ[X]) :
    matSeries 0 (fun z => A.map (Polynomial.eval z)) = asSeries A := by
  rw [matSeries_poly, move_zero]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype T]

theorem analyticAt_op_poly (x : ℂ) (A : Matrix I J ℂ[X]) :
    AnalyticAt ℂ (fun z => A.map (Polynomial.eval z)) x :=
  analyticAt_op_iff.mpr fun i j => AnalyticOnNhd.eval_polynomial (A i j) _ trivial

theorem matSeries_add (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ f' x) :
    matSeries x (fun z => f z + f' z) = matSeries x f + matSeries x f' :=
  Matrix.ext fun i j => taylorSeries_add (h.op_apply i j) (h'.op_apply i j)

theorem matSeries_sub (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ f' x) :
    matSeries x (fun z => f z - f' z) = matSeries x f - matSeries x f' :=
  Matrix.ext fun i j => taylorSeries_sub (h.op_apply i j) (h'.op_apply i j)

private lemma taylorSeries_fun_sum {ι : Type*} {s : Finset ι}
    {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, taylorSeries x (f i) := by
  rw [← taylorSeries_sum h]
  congr 1
  funext z
  rw [Finset.sum_apply]

theorem matSeries_mul (h : AnalyticAt ℂ f x) (k : AnalyticAt ℂ g x) :
    matSeries x (fun z => f z * g z) = matSeries x f * matSeries x g := by
  refine Matrix.ext fun i j => ?_
  simp only [matSeries_apply, Matrix.mul_apply]
  rw [taylorSeries_fun_sum (f := fun a z => f z i a * g z a j)
    (fun a _ => (h.op_apply i a).mul (k.op_apply a j))]
  exact Finset.sum_congr rfl fun a _ => taylorSeries_mul (h.op_apply i a) (k.op_apply a j)

theorem AnalyticAt.op_kron {k : ℂ → Matrix S T ℂ}
    (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ k x) :
    AnalyticAt ℂ (fun z => f z ⊗ₖ k z) x :=
  analyticAt_op_iff.mpr fun i j => (h.op_apply i.1 j.1).mul (h'.op_apply i.2 j.2)

theorem Matrix.hasSum_iff_entry {I J R α : Type*} [AddCommMonoid R]
    [TopologicalSpace R] {f : α → Matrix I J R} {A : Matrix I J R} {L : SummationFilter α} :
    HasSum f A L ↔ ∀ i j, HasSum (fun n => f n i j) (A i j) L := by
  unfold HasSum
  change Tendsto (fun s i j => (∑ n ∈ s, f n) i j) _ (𝓝 (fun i j => A i j)) ↔ _
  simp only [Matrix.sum_apply]
  exact tendsto_pi_nhds.trans (forall_congr' fun _ => tendsto_pi_nhds)

theorem matSeries_coeff (h : AnalyticAt ℂ f x) (n : ℕ) :
    (matSeries x f).map (PowerSeries.coeff n) = tcoeff f x n := by
  obtain ⟨r, hr, hb⟩ := eventually_nhds_iff_ball.mp h.eventually_analyticAt
  have hd : DifferentiableOn ℂ f (ball x r) := AnalyticOnNhd.differentiableOn hb
  refine Matrix.ext fun i j => coeff_taylorSeries_of_eventually_hasSum
    (a := fun n => tcoeff f x n i j) ?_ n
  filter_upwards [ball_mem_nhds x hr] with z hz
  refine (Matrix.hasSum_iff_entry.mp
    (Complex.hasSum_taylorSeries_on_ball hd hz) i j).congr_fun ?_
  intro k
  simp only [tcoeff, Matrix.smul_apply, smul_eq_mul]
  ring

theorem hasSum_matSeries (hf : DifferentiableOn ℂ f (ball x r)) {z} (hz : z ∈ ball x r) :
    HasSum (fun n => (z-x)^n • (matSeries x f).map (PowerSeries.coeff n)) (f z) := by
  have ha := hf.analyticAt (ball_mem_nhds x (pos_of_mem_ball hz))
  refine (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun ?_
  intro n
  rw [matSeries_coeff ha, tcoeff, smul_comm]

theorem norm_matSeries_coeff_le (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r)) {C : ℝ}
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖(matSeries x f).map (PowerSeries.coeff n)‖ ≤ C / r ^ n := by
  rw [matSeries_coeff (hf x (mem_closedBall_self hr.le))]
  exact norm_tcoeff_le hr (hf.differentiableOn.diffContOnCl_ball Set.Subset.rfl) hb n

open Real

theorem paid_matSeries_coeff {a b : ℝ} (hr : exp (-a) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r))
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ exp b) (n : ℕ) :
    Paid (b + n * a) ((matSeries x f).map (PowerSeries.coeff n)) := by
  refine Paid.of_op ((norm_matSeries_coeff_le ((exp_pos _).trans_le hr) hf hb n).trans ?_)
  rw [exp_add, ← div_inv_eq_mul, ← exp_neg, ← mul_neg, exp_nat_mul]
  exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
    (pow_le_pow_left₀ (exp_pos _).le hr n)

theorem paid_conv_matSeries (p q : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hr : exp (-a) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r))
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ exp b) :
    Paid (b + p * a + q) (conv p q (matSeries x f)) := by
  refine (Paid.conv (a := b + p * a) p q (fun i hi => (paid_matSeries_coeff hr hf hb i).mono
      (by gcongr))).mono ?_
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) fee_le)

/-! ## Action on finite jets -/

/-- Action by multiplication on `m`-jets at `x`. -/
abbrev germJet (m : ℕ) (x : ℂ) (f : ℂ → Matrix I J ℂ) :=
  conv m m (matSeries x f)

variable (m : ℕ)

section
omit [Fintype I] [Fintype J]
theorem germJet_congr (h : f =ᶠ[𝓝 x] f') :
    germJet m x f = germJet m x f' := by rw [germJet, matSeries_congr h]

theorem germJet_const (x : ℂ) (A : Matrix I J ℂ) :
    germJet m x (fun _ => A) = 1 ⊗ₖ A := by rw [germJet, matSeries_const, conv_map_C]

@[simp] theorem germJet_one [DecidableEq I] (x : ℂ) :
    germJet m x (fun _ => (1 : Matrix I I ℂ)) = 1 := by
  rw [germJet_const, one_kronecker_one]

omit [Fintype S] in
theorem layout_germJet_kron_one [DecidableEq S] (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    layout (germJet m x (fun z => f z ⊗ₖ (1 : Matrix S S ℂ))) =
      germJet m x f ⊗ₖ 1 := by rw [germJet, matSeries_kronecker_one, layout_conv_tensor_one]
end

theorem germJet_mul (h : AnalyticAt ℂ f x) (k : AnalyticAt ℂ g x) :
    germJet m x (fun z => f z * g z) = germJet m x f * germJet m x g := by
  unfold germJet
  rw [matSeries_mul h k, conv_mul_conv le_rfl]

variable [DecidableEq I]

theorem AnalyticAt.op_unit_inv {u : ℂ → GL I ℂ}
    (h : AnalyticAt ℂ (fun z => (u z).val) x) :
    AnalyticAt ℂ (fun z => (u z)⁻¹.val) x := by
  simp only [GeneralLinearGroup.coe_inv]
  exact h.op_inv (u x).isUnit

theorem germJet_mul_inv {u : ℂ → GL I ℂ} (h : AnalyticAt ℂ (fun z => (u z).val) x) :
    germJet m x (fun z => (u z).val) * germJet m x (fun z => (u z)⁻¹.val) = 1 := by
  rw [← germJet_mul m h (AnalyticAt.op_unit_inv h)]
  simp only [Units.mul_inv, germJet_one]

variable {B : Base} {u v : B.plane → GL I ℂ}

/-- Approach a gauge in local coordinate. -/
abbrev localMat (u : B.plane → GL I ℂ) (z : ℂ) :=
  (u (toU B.poles z)).val

theorem intoJet_mul_fromJet_aux (u v : B.plane → GL I ℂ) :
    intoJet m u * fromJet m v =
      germJet m B.a (localMat u) * germJet m B.a (localMat v⁻¹) := by
  rw [intoJet, fromJet, Matrix.mul_assoc, ← Matrix.mul_assoc (_ ⊗ₖ _),
    ← mul_kronecker_mul, shiftMatrix_mul_neg, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]
  rfl

theorem intoJet_mul_fromJet_self (h : AnalyticAt ℂ (localMat u) B.a) :
    intoJet m u * fromJet m u = 1 :=
  (intoJet_mul_fromJet_aux m u u).trans (germJet_mul_inv m
    (u := fun z => u (toU _ z)) h)

theorem fromJet_mul_intoJet_self (h : AnalyticAt ℂ (localMat u) B.a) :
    fromJet m u * intoJet m u = 1 :=
  mul_eq_one_comm.mp (intoJet_mul_fromJet_self m h)

theorem AnalyticAt.localMat_inv (h : AnalyticAt ℂ (localMat u) x) :
    AnalyticAt ℂ (localMat u⁻¹) x :=
  AnalyticAt.op_unit_inv (u := fun z => u (toU _ z)) h

theorem intoJet_mul_fromJet (h : AnalyticAt ℂ (localMat u) B.a)
    (k : AnalyticAt ℂ (localMat v) B.a) :
    intoJet m u * fromJet m v = germJet m B.a (localMat (u * v⁻¹)) :=
  (intoJet_mul_fromJet_aux m u v).trans (germJet_mul m h (AnalyticAt.localMat_inv k)).symm

theorem intoJet_one :
    intoJet m (1 : B.plane → GL I ℂ) = shiftMatrix m m (B.a:ℂ) ⊗ₖ 1 := by
  unfold intoJet
  change germJet m B.a (fun _ => 1) * _ = _
  rw [germJet_one, Matrix.one_mul]

theorem fromJet_one :
    fromJet m (1 : B.plane → GL I ℂ) = shiftMatrix m m (-(B.a:ℂ)) ⊗ₖ 1 := by
  unfold fromJet
  change _ * germJet m B.a (fun _ => 1) = _
  rw [germJet_one, Matrix.mul_one]

end
/-! ## Memory and warping -/

variable {K X X' X'' Y Y' Y'' U V : Type}
  [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V]

theorem warped_id [Semiring K] [DecidableEq X] [DecidableEq Y]
    (A : Matrix (Y × V) (X × U) K) :
    warped 1 A 1 = A := by
  rw [warped, one_kronecker_one, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

theorem warped_warped [CommSemiring K] (D : Matrix Y'' Y' K) (C : Matrix Y' Y K)
    (A : Matrix (Y × V) (X × U) K) (E : Matrix X X' K) (F : Matrix X' X'' K) :
    warped D (warped C A E) F = warped (D * C) A (E * F) := by
  unfold warped
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]

theorem Paid.warped [NormedField K] {a b c : ℝ} {C : Matrix Y' Y K}
    {A : Matrix (Y × V) (X × U) K} {E : Matrix X X' K}
    (ha : Paid a C) (hb : Paid b A) (hc : Paid c E) :
    Paid (a + b + c) (warped C A E) :=
  ((ha.kron_one V).mul hb).mul (hc.kron_one U)

theorem warped_mul [CommSemiring K] {Z W : Type} [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq W]
    (C : Matrix Y'' Y K) (A : Matrix (Y × V) (X × U) K)
    {E : Matrix X X' K} {F : Matrix X' X K} (h : E * F = 1)
    (B : Matrix (X × U) (Z × W) K) (G : Matrix Z X'' K) :
    warped C A E * warped F B G = warped C (A * B) G := by
  unfold warped
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E ⊗ₖ _), ← Matrix.mul_assoc (E ⊗ₖ _),
    ← mul_kronecker_mul, h, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

variable {B : Base} {S M : ℕ → Type}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

namespace Tape

variable (t : Tape ℂ) (m q : ℕ) (H : Meters B S) (F : Steps S M (PowerSeries ℂ))

theorem gate_eq_warped_view
    (h : AnalyticAt ℂ (localMat (H 0)) B.a)
    (k : AnalyticAt ℂ (localMat (H q)) B.a) :
    t.gate m q F =
      warped (fromJet m (H q)) (t.view m q H F) (intoJet m (H 0)) := by
  rw [view, warped_warped, fromJet_mul_intoJet_self m h, fromJet_mul_intoJet_self m k,
    warped_id]

theorem view_eq_warped (H' : Meters B S)
    (h : AnalyticAt ℂ (localMat (H 0)) B.a)
    (k : AnalyticAt ℂ (localMat (H q)) B.a)
    (h' : AnalyticAt ℂ (localMat (H' 0)) B.a)
    (k' : AnalyticAt ℂ (localMat (H' q)) B.a) :
    t.view m q H F =
      warped (germJet m B.a (localMat (H q * (H' q)⁻¹))) (t.view m q H' F)
        (germJet m B.a (localMat (H' 0 * (H 0)⁻¹))) := by
  rw [view, gate_eq_warped_view t m q H' F h' k', warped_warped,
    intoJet_mul_fromJet m k k', intoJet_mul_fromJet m h' h]

theorem view_zero (h : AnalyticAt ℂ (localMat (H 0)) B.a) : t.view m 0 H F = 1 := by
  rw [view, warped, gate_zero, Matrix.mul_one, ← mul_kronecker_mul,
    intoJet_mul_fromJet_self m h, Matrix.one_mul, one_kronecker_one]

theorem view_succ (h : AnalyticAt ℂ (localMat (H q)) B.a) :
    t.view m (q+1) H F =
      warped (intoJet m (H (q+1))) (layout (t.sandwich m q (F q))) (fromJet m (H q))
        * t.view m q H F := by
  rw [view, gate_succ, view, warped_mul _ _ (fromJet_mul_intoJet_self m h)]

end Tape
end OAI.NumberTheory.Transcendence.MumfordTate.L

namespace AnalyticAt
alias op_unit_inv := OAI.NumberTheory.Transcendence.MumfordTate.L.AnalyticAt.op_unit_inv
alias op_kron := OAI.NumberTheory.Transcendence.MumfordTate.L.AnalyticAt.op_kron
alias localMat_inv := OAI.NumberTheory.Transcendence.MumfordTate.L.AnalyticAt.localMat_inv
end AnalyticAt
namespace Matrix
alias hasSum_iff_entry := OAI.NumberTheory.Transcendence.MumfordTate.L.Matrix.hasSum_iff_entry
end Matrix

end
end
end
