import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part024RectField

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Shared.Matrix.Shift
section

/-!
# Matrices on ℤ-graded groups

`ShiftGE d e k M` means supported in shifts ≥ k from columns of degree `e` to rows
of degree `d`; square at k=0 is Mathlib BlockTriangular (degree order dual).
`ShiftHomog` means supported in shift exactly k.
`shiftPart` projects to this shift. `TriDeg d x M` is used in mixed Tate theory:
shift ≥ 0 with diagonal action by x^degree.
-/

section

open Matrix

namespace OAI.NumberTheory.Transcendence

variable {m n l R S : Type*} {d : m → ℤ} {e : n → ℤ} {f : l → ℤ} {a b : ℤ}
variable {M : Matrix m n R} {N : Matrix n l R}

def ShiftGE [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Prop :=
  ∀ ⦃i j⦄, d i - e j < a → M i j = 0

def ShiftHomog [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Prop :=
  ∀ ⦃i j⦄, d i - e j ≠ a → M i j = 0

def shiftPart [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Matrix m n R :=
  .of fun i j => if d i - e j = a then M i j else 0

theorem ShiftHomog.ge [Zero R] (h : ShiftHomog d e a M) : ShiftGE d e a M :=
  fun _ _ hij => h hij.ne

theorem ShiftGE.down [Zero R] (h : ShiftGE d e a M) (hle : b ≤ a) :
    ShiftGE d e b M := fun _ _ hij => h (hij.trans_le hle)

namespace ShiftGE

protected theorem zero [Zero R] : ShiftGE d e a (0 : Matrix m n R) :=
  fun _ _ _ => rfl

theorem add [AddZeroClass R] {M' : Matrix m n R}
    (h : ShiftGE d e a M) (h' : ShiftGE d e a M') : ShiftGE d e a (M + M') :=
  fun _ _ hij => by rw [Matrix.add_apply, h hij, h' hij, zero_add]

theorem sub [AddGroup R] {M' : Matrix m n R}
    (h : ShiftGE d e a M) (h' : ShiftGE d e a M') : ShiftGE d e a (M - M') :=
  fun _ _ hij => by rw [Matrix.sub_apply, h hij, h' hij, sub_self]

theorem smul [Zero R] [SMulZeroClass S R]
    (h : ShiftGE d e a M) (s : S) : ShiftGE d e a (s • M) :=
  fun _ _ hij => by rw [Matrix.smul_apply, h hij, smul_zero]

theorem map' [Zero R] [Zero S] (h : ShiftGE d e a M) (g : R → S) (hg : g 0 = 0) :
    ShiftGE d e a (M.map g) :=
  fun _ _ hij => by rw [Matrix.map_apply, h hij, hg]

theorem mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f b N) :
    ShiftGE d f (a+b) (M*N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : d i - e k < a
  · rw [h hk, zero_mul]
  · rw [h' (i := k) (j := j) (by omega), mul_zero]

protected theorem mul_zero [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f 0 N) :
    ShiftGE d f a (M*N) := add_zero a ▸ h.mul h'

protected theorem zero_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e 0 M) (h' : ShiftGE e f b N) :
    ShiftGE d f b (M*N) := zero_add b ▸ h.mul h'

end ShiftGE

namespace ShiftHomog

protected theorem zero [Zero R] : ShiftHomog d e a (0 : Matrix m n R) :=
  fun _ _ _ => rfl

theorem add [AddZeroClass R] {M' : Matrix m n R}
    (h : ShiftHomog d e a M) (h' : ShiftHomog d e a M') : ShiftHomog d e a (M + M') :=
  fun _ _ hij => by rw [Matrix.add_apply, h hij, h' hij, zero_add]

theorem sub [AddGroup R] {M' : Matrix m n R}
    (h : ShiftHomog d e a M) (h' : ShiftHomog d e a M') : ShiftHomog d e a (M - M') :=
  fun _ _ hij => by rw [Matrix.sub_apply, h hij, h' hij, sub_self]

theorem smul [Zero R] [SMulZeroClass S R]
    (h : ShiftHomog d e a M) (s : S) : ShiftHomog d e a (s • M) :=
  fun _ _ hij => by rw [Matrix.smul_apply, h hij, smul_zero]

theorem map' [Zero R] [Zero S] (h : ShiftHomog d e a M) (g : R → S) (hg : g 0 = 0) :
    ShiftHomog d e a (M.map g) :=
  fun _ _ hij => by rw [Matrix.map_apply, h hij, hg]

theorem mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e a M) (h' : ShiftHomog e f b N) :
    ShiftHomog d f (a+b) (M*N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : d i - e k ≠ a
  · rw [h hk, zero_mul]
  · rw [h' (i := k) (j := j) (by omega), mul_zero]

protected theorem mul_zero [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e a M) (h' : ShiftHomog e f 0 N) :
    ShiftHomog d f a (M*N) := add_zero a ▸ h.mul h'

protected theorem zero_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e 0 M) (h' : ShiftHomog e f b N) :
    ShiftHomog d f b (M*N) := zero_add b ▸ h.mul h'

end ShiftHomog

theorem shiftPart_apply [Zero R] (i) (j) :
    shiftPart d e a M i j = if d i - e j = a then M i j else 0 := rfl

theorem shiftHomog_shiftPart [Zero R] :
    ShiftHomog d e a (shiftPart d e a M) := by
  intro i j hij
  rw [shiftPart_apply, ite_eq_right hij]

theorem ShiftHomog.part_eq [Zero R] (h : ShiftHomog d e a M) :
    shiftPart d e a M = M := by
  ext i j
  rw [shiftPart_apply]
  split
  · rfl
  · exact (h ‹_›).symm

theorem ShiftGE.of_part_zero [Zero R] (h : ShiftGE d e a M)
    (hz : shiftPart d e a M = 0) : ShiftGE d e (a+1) M := by
  intro i j hij
  rcases (Int.lt_add_one_iff.mp hij).eq_or_lt with eq|lt'
  · simpa only [shiftPart_apply, ite_eq_left eq, Matrix.zero_apply] using congr($hz i j)
  · exact h lt'

theorem ShiftGE.sub_part [AddGroup R] (h : ShiftGE d e a M) :
    ShiftGE d e (a+1) (M - shiftPart d e a M) :=
  (h.sub shiftHomog_shiftPart.ge).of_part_zero <| by
    ext i j
    simp only [shiftPart_apply, Matrix.sub_apply, Matrix.zero_apply]
    split <;> simp

theorem ShiftGE.part_zero [Zero R] (h : ShiftGE d e b M) (hab : a < b) :
    shiftPart d e a M = 0 := by
  ext i j
  rw [shiftPart_apply]
  split
  · exact h (by omega)
  · rfl

theorem ShiftGE.part_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f b N) :
    shiftPart d f (a+b) (M*N) = shiftPart d e a M * shiftPart e f b N := by
  ext i j
  rw [shiftPart_apply]
  split
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [shiftPart_apply, shiftPart_apply]
    rcases lt_trichotomy (d i - e k) a with hlt|heq|hgt
    · rw [ite_eq_right hlt.ne, h hlt, zero_mul, zero_mul]
    · rw [ite_eq_left heq, ite_eq_left (by omega)]
    · rw [ite_eq_right hgt.ne', h' (i := k) (j := j) (by omega), mul_zero, zero_mul]
  · exact ((shiftHomog_shiftPart.mul shiftHomog_shiftPart) ‹_›).symm

protected theorem ShiftHomog.diagonal [DecidableEq m] [Zero R] (d : m → ℤ) (v : m → R) :
    ShiftHomog d d 0 (diagonal v) :=
  fun i j hij => diagonal_apply_ne _ (by rintro rfl; simp at hij)

protected theorem ShiftHomog.one [DecidableEq m] [Zero R] [One R] :
    ShiftHomog d d 0 (1 : Matrix m m R) :=
  ShiftHomog.diagonal _ _

protected theorem ShiftGE.one [DecidableEq m] [Zero R] [One R] :
    ShiftGE d d 0 (1 : Matrix m m R) := ShiftHomog.one.ge

@[simp] 
theorem shiftPart_zero_one [DecidableEq m] [Zero R] [One R] :
    shiftPart d d 0 (1 : Matrix m m R) = 1 := ShiftHomog.one.part_eq

section

variable [DecidableEq m] [Fintype m] {A : Matrix m m R}

theorem ShiftGE.pow [Semiring R] (h : ShiftGE d d a A) (k : ℕ) :
    ShiftGE d d (k * a) (A ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact .one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

theorem ShiftGE.isNilpotent [Semiring R] (h : ShiftGE d d 1 A) :
    IsNilpotent A := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun ij : m × m => d ij.1 - d ij.2)).bddAbove
  refine ⟨b.toNat + 1, ?_⟩
  ext i j
  exact h.pow _ (lt_of_le_of_lt (hb (Set.mem_range_self (i,j))) (by simp <;> omega))

end

theorem shiftGE_zero_iff [Zero R] (A : Matrix m m R) :
    ShiftGE d d 0 A ↔ A.BlockTriangular (fun i => OrderDual.toDual (d i)) := by
  constructor
  · exact fun h i j hij => h (sub_neg.mpr hij)
  · exact fun h i j hij => h (show d i < d j from sub_neg.mp hij)

protected theorem ShiftGE.inv [DecidableEq m] [Fintype m] [CommRing R] {A : GL m R}
    (h : ShiftGE d d 0 A.val) : ShiftGE d d 0 (A⁻¹).val := by
  let := A.invertible
  rw [Matrix.GeneralLinearGroup.coe_inv, shiftGE_zero_iff]
  exact blockTriangular_inv_of_blockTriangular ((shiftGE_zero_iff _).mp h)

/-- Degree cocharacter on a ℤ-graded free module. -/
def gradeUnit [DecidableEq m] [Fintype m] [CommRing R]
    (d : m → ℤ) : Rˣ →* GL m R where
  toFun x :=
    { val := diagonal (fun i => (x ^ d i).val)
      inv := diagonal (fun i => ((x ^ d i)⁻¹).val)
      val_inv := by rw [diagonal_mul_diagonal]; simp
      inv_val := by rw [diagonal_mul_diagonal]; simp }
  map_one' := by
    apply Units.ext
    change diagonal _ = 1
    simp
  map_mul' x y := by
    apply Units.ext
    change diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]
    simp [mul_zpow]

theorem gradeUnit_val [DecidableEq m] [Fintype m] [CommRing R]
    (x : Rˣ) : (gradeUnit d x).val = diagonal (fun i => (x ^ d i).val) := rfl

/-- Degree-filtered with diagonal action x^degree. -/
def TriDeg [DecidableEq m] [Field R]
    (d : m → ℤ) (x : R) (A : Matrix m m R) : Prop :=
  ∀ i j, d i ≤ d j → A i j = if i = j then x ^ d i else 0

namespace TriDeg

variable [DecidableEq m] [Field R] {A B : Matrix m m R} {x y : R}

theorem ge (h : TriDeg d x A) : ShiftGE d d 0 A := by
  intro i j hij
  rw [h i j (by omega), ite_eq_right]
  rintro rfl
  omega

theorem part (h : TriDeg d x A) :
    shiftPart d d 0 A = diagonal (fun i => x ^ d i) := by
  ext i j
  rw [shiftPart_apply, diagonal_apply]
  split
  · exact h i j (by omega)
  · rw [ite_eq_right]; rintro rfl; omega

theorem mk (h : ShiftGE d d 0 A)
    (p : shiftPart d d 0 A = diagonal (fun i => x ^ d i)) : TriDeg d x A := by
  intro i j hij
  rcases hij.eq_or_lt with hij|hij
  · simpa only [shiftPart_apply, ite_eq_left (sub_eq_zero.mpr hij), diagonal_apply] using
      congr($p i j)
  · rw [ite_eq_right (ne_of_apply_ne _ hij.ne)]
    exact h (sub_neg.mpr hij)

theorem map [Field S] (h : TriDeg d x A) (σ : R →+* S) :
    TriDeg d (σ x) (A.map σ) := by
  intro i j hij
  rw [Matrix.map_apply, h i j hij, apply_ite σ, map_zero, map_zpow₀]

protected theorem one : TriDeg d 1 (1 : Matrix m m R) :=
  fun i j _ => by simp [Matrix.one_apply]

protected theorem diagonal : TriDeg d x (diagonal (fun i => x ^ d i)) :=
  fun _ _ _ => diagonal_apply ..

theorem sub_one (h : TriDeg d 1 A) : ShiftGE d d 1 (A - 1) := by
  simpa [h.part] using h.ge.sub_part

variable [Fintype m]

theorem grade (x : Rˣ) : TriDeg d x.val (gradeUnit d x).val := by
  rw [gradeUnit_val]
  simp_rw [Units.val_zpow_eq_zpow_val]
  exact .diagonal

theorem part_val {x : Rˣ} (h : TriDeg d x.val A) :
    shiftPart d d 0 A = (gradeUnit d x).val := by
  rw [h.part, gradeUnit_val]
  simp

theorem mul (h : TriDeg d x A) (h' : TriDeg d y B) : TriDeg d (x*y) (A*B) := by
  refine mk (h.ge.mul_zero h'.ge) ?_
  have hp := h.ge.part_mul h'.ge
  rw [add_zero] at hp
  rw [hp, h.part, h'.part, diagonal_mul_diagonal]
  simp [mul_zpow]

theorem isNilpotent_sub_one (h : TriDeg d 1 A) : IsNilpotent (A - 1) :=
  h.sub_one.isNilpotent

theorem isUnit (h : TriDeg d x A) (hx : x ≠ 0) : IsUnit A := by
  let u : Rˣ := Units.mk0 x hx
  change TriDeg d u.val A at h
  have hm := (grade u⁻¹).mul h
  rw [Units.inv_mul] at hm
  have hunit := hm.isNilpotent_sub_one.isUnit_one_add
  rw [add_sub_cancel] at hunit
  simpa using (gradeUnit d u⁻¹)⁻¹.isUnit.mul hunit

protected theorem inv {A : GL m R} (h : TriDeg d x A.val) (hx : x ≠ 0) :
    TriDeg d (x⁻¹) (A⁻¹).val := by
  refine mk h.ge.inv ?_
  let u : Rˣ := Units.mk0 x hx
  change TriDeg d u.val A.val at h
  have hp := h.ge.part_mul h.ge.inv
  rw [add_zero, Units.mul_inv, shiftPart_zero_one, h.part_val] at hp
  have he := congrArg ((gradeUnit d u)⁻¹.val * ·) hp
  rw [← mul_assoc, Units.inv_mul, one_mul, mul_one, ← map_inv] at he
  rw [← he, gradeUnit_val]
  simp [u]

end TriDeg

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Shared.TatePeriod
section

/-! # Notation for the Tate period -/

section
noncomputable section

open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence

/-- The Tate period (comparison direction Betti homology to de Rham homology). -/
def tatePeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I

@[simp] 
lemma tatePeriod_ne_zero : tatePeriod ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

def tatePeriodUnit : ℂˣ := Units.mk0 _ tatePeriod_ne_zero

@[simp] 
lemma val_tatePeriodUnit : (tatePeriodUnit : ℂ) = tatePeriod := rfl

@[simp] 
lemma conj_tatePeriod : conj tatePeriod = -tatePeriod := by
  simp [tatePeriod, map_ofNat]

@[simp] 
lemma exp_tatePeriod : Complex.exp tatePeriod = 1 := Complex.exp_two_pi_mul_I

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Defs
section

/-!
# Tate triangular comparison matrices

Degree convention: Tate ℚ(1) has degree 1. Weight = −2 degree.
No geometric or rationality hypothesis on a `TMatrix`; the *shape* of its matrix encodes
compatibility with the weight filtration and frames on gradeds. The de Rham basis
is understood Hodge-split. This gives an `HSys` (developed separately).
-/

section
noncomputable section

open Matrix
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate

/-- A Tate triangular matrix with prescribed Tate diagonal. -/

structure TMatrix (n : Type) [DecidableEq n] [Fintype n] where
  deg : n → ℤ
  P : GL n ℂ
  triangular : TriDeg deg tatePeriod P.val

lemma TMatrix.ext {n : Type} [DecidableEq n] [Fintype n] {u v : TMatrix n} (h0 : @u.deg = @v.deg) (h1 : @u.P = @v.P) : u = v := by
  cases u; cases v; congr

namespace TMatrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Construct without providing the inverse. -/
def ofMatrix (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) : TMatrix n :=
  ⟨d, (h.isUnit tatePeriod_ne_zero).unit, h⟩

@[simp] 
lemma ofMatrix_deg (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) :
    (ofMatrix d M h).deg = d := rfl

@[simp] 
lemma ofMatrix_val (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) :
    (ofMatrix d M h).P.val = M := rfl

variable (p : TMatrix n)

lemma triangular_inv : TriDeg p.deg (tatePeriod⁻¹) (p.P⁻¹).val :=
  p.triangular.inv tatePeriod_ne_zero

/-- Normalize rows. The entries are periods divided by powers of the Tate period. -/
def unip : Matrix n n ℂ := (gradeUnit p.deg tatePeriodUnit⁻¹).val * p.P.val

lemma triDeg_unip : TriDeg p.deg 1 p.unip := by
  simpa [unip] using (TriDeg.grade tatePeriodUnit⁻¹).mul p.triangular

lemma unip_apply (i j) : p.unip i j = p.P i j / tatePeriod ^ p.deg i := by
  rw [unip, gradeUnit_val, diagonal_mul]
  simp [div_eq_inv_mul]

/-- The single-valued period matrix, in de Rham coordinates. -/
def sv : Matrix n n ℂ :=
  p.P.val * (p.P⁻¹).val.map (starRingEnd ℂ) * (gradeUnit p.deg (-1)).val

lemma triDeg_sv : TriDeg p.deg 1 p.sv := by
  simpa [sv] using
    (p.triangular.mul (p.triangular_inv.map (starRingEnd ℂ))).mul (TriDeg.grade (-1))

lemma sv_nilpotent : IsNilpotent (p.sv - 1) :=
  p.triDeg_sv.isNilpotent_sub_one

/-- Tate twist by k: add k to all degrees. -/
def twist (k : ℤ) : TMatrix n :=
  ofMatrix (fun i => p.deg i + k) ((tatePeriod ^ k) • p.P.val) <| by
    intro i j hij
    rw [Matrix.smul_apply, p.triangular i j (by dsimp at hij; omega)]
    split
    · rw [smul_eq_mul, mul_comm, zpow_add₀ tatePeriod_ne_zero]
    · rw [smul_zero]

@[simp] 
lemma twist_deg (k : ℤ) (i : n) : (p.twist k).deg i = p.deg i + k := rfl

@[simp] 
lemma twist_val (k : ℤ) : (p.twist k).P.val = (tatePeriod ^ k) • p.P.val := rfl

@[simp] 
lemma twist_unip (k : ℤ) : (p.twist k).unip = p.unip := by
  ext i j
  rw [unip_apply, unip_apply, twist_val, Matrix.smul_apply, smul_eq_mul, twist_deg, add_comm, zpow_add₀ tatePeriod_ne_zero, mul_div_mul_left]
  exact zpow_ne_zero _ tatePeriod_ne_zero

lemma twist_val_inv (k : ℤ) :
    ((p.twist k).P⁻¹).val = (tatePeriod ^ k)⁻¹ • (p.P⁻¹).val := by
  rw [← one_mul ((p.twist k).P⁻¹).val]
  have h : ((tatePeriod ^ k)⁻¹ • (p.P⁻¹).val) * (p.twist k).P.val = 1 := by
    rw [twist_val, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀
      (zpow_ne_zero _ tatePeriod_ne_zero), one_smul, Units.inv_mul]
  rw [← h, mul_assoc, Units.mul_inv, mul_one]

@[simp] 
lemma twist_sv (k : ℤ) : (p.twist k).sv = p.sv := by
  have grade : (gradeUnit (p.twist k).deg (-1:ℂˣ)).val =
      ((-1 : ℂ) ^ k) • (gradeUnit p.deg (-1)).val := by
    rw [gradeUnit_val, gradeUnit_val, ← diagonal_smul]
    congr 1
    ext i
    simp [zpow_add₀ (neg_ne_zero.mpr one_ne_zero : (-1:ℂ) ≠ 0), mul_comm]
  rw [sv, sv, twist_val, twist_val_inv, grade,
    Matrix.map_smulₛₗ _ (starRingEnd ℂ) _ (fun _ => map_mul _ _ _),
    map_inv₀, map_zpow₀, conj_tatePeriod,
    mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    smul_smul, ← mul_zpow, neg_one_mul, smul_smul, mul_inv_cancel₀, one_smul]
  exact zpow_ne_zero _ (neg_ne_zero.mpr tatePeriod_ne_zero)

/-- Single-valued periods intertwine de Rham matrices of morphisms
preserving degree on de Rham and real on both Betti and de Rham. -/
lemma sv_intertwine (q : TMatrix m) (f fB : Matrix m n ℂ)
    (deg : ShiftHomog q.deg p.deg 0 f)
    (period : f * p.P.val = q.P.val * fB)
    (real : f.map (starRingEnd ℂ) = f)
    (realB : fB.map (starRingEnd ℂ) = fB) :
    f * p.sv = q.sv * f := by
  have hi : fB * (p.P⁻¹).val = (q.P⁻¹).val * f := by
    have := congrArg (fun x : Matrix m n ℂ => (q.P⁻¹).val * x * (p.P⁻¹).val) period.symm
    rw [← Matrix.mul_assoc _ _ fB, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at this
    exact this
  have hi' := congrArg (fun x : Matrix m n ℂ => x.map (starRingEnd ℂ)) hi
  rw [Matrix.map_mul, Matrix.map_mul, real, realB] at hi'
  have hg : f * (gradeUnit p.deg (-1:ℂˣ)).val = (gradeUnit q.deg (-1)).val * f := by
    ext i j
    rw [gradeUnit_val, gradeUnit_val, diagonal_mul, mul_diagonal]
    by_cases hij : q.deg i - p.deg j = 0
    · rw [sub_eq_zero.mp hij, mul_comm]
    · rw [deg hij, zero_mul, mul_zero]
  rw [sv, sv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, period, Matrix.mul_assoc _ fB, hi']
  simp_rw [Matrix.mul_assoc]
  rw [hg]

/-- Extension of ℚ(0) by ℚ(d+1), period z. Coordinate 0 is ℚ(d+1). -/
def step (d : ℕ) (z : ℂ) : TMatrix (Fin 2) :=
  ofMatrix ![(d:ℤ)+1, 0] !![tatePeriod ^ (d+1), z; 0, 1] <| by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cons_val_zero,
      cons_val_one] at hij
    · simp [zpow_add₀ tatePeriod_ne_zero, pow_succ]
    · omega
    · rfl
    · simp

lemma step_deg (d : ℕ) (z : ℂ) : (step d z).deg = ![(d:ℤ)+1, 0] := rfl

lemma step_P (d : ℕ) (z : ℂ) :
    (step d z).P.val = !![tatePeriod ^ (d+1), z; 0, 1] := rfl

end TMatrix
end OAI.NumberTheory.Transcendence.MixedTate

end
end
end

-- OAI.NumberTheory.Transcendence.Groups.Hodge.OpposedDefs
section

/-!
# Opposition of filtrations; Deligne subspaces

The linear definition underlying mixed Hodge structures. Three filtrations are opposed
if on each weight grading `n`, and for `p+q=n+1`, the images of `F^p` and `G^q` are
complementary. In `IsOpposed` this is written without taking quotients. We include
finiteness and monotonicity of the filtrations in the predicate.

`delignePiece` defines the canonical (asymmetric) Deligne splitting by the usual formula.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `W` (increasing), `F` and `G` (decreasing): three opposed filtrations. Includes the
condition that all three are finite (reach zero and the full space). -/
structure IsOpposed (W F G : ℤ → Submodule ℂ V) : Prop where
  monoW : Monotone W
  antiF : Antitone F
  antiG : Antitone G
  botW : ∃ n, W n = ⊥
  topW : ∃ n, W n = ⊤
  botF : ∃ p, F p = ⊥
  topF : ∃ p, F p = ⊤
  botG : ∃ q, G q = ⊥
  topG : ∃ q, G q = ⊤
  disjoint (n p q : ℤ) : p + q = n + 1 →
    (W (n-1) ⊔ (W n ⊓ F p)) ⊓ (W (n-1) ⊔ (W n ⊓ G q)) ≤ W (n-1)
  spanning (n p q : ℤ) : p + q = n + 1 →
    W n ≤ W (n-1) ⊔ (W n ⊓ F p) ⊔ (W n ⊓ G q)

variable (W F G : ℤ → Submodule ℂ V)

/-- Auxiliary sum in Deligne's formula. In weight ≤`n` this will complement `F^p`. -/
def deligneTail (W G : ℤ → Submodule ℂ V) (n p : ℤ) : Submodule ℂ V :=
  ⨆ j ≤ n, W j ⊓ G (j - p + 1)

/-- Deligne bigrading, defined even before checking opposition.
At `(p,q)` with `n=p+q`, intersect `W_n ∩ F^p` with
`(W_n ∩ G^q) + ∑_{j≤n} (W_j ∩ G^{j-p+1})`. -/
def delignePiece (i : ℤ × ℤ) : Submodule ℂ V :=
  let n := i.1 + i.2
  (W n ⊓ F i.1) ⊓ ((W n ⊓ G i.2) ⊔ deligneTail W G n i.1)

/-- Deligne splitting by Hodge index alone. -/
def deligneColumn (p : ℤ) : Submodule ℂ V :=
  ⨆ q : ℤ, delignePiece W F G (p,q)

lemma delignePiece_le_W (i : ℤ × ℤ) :
    delignePiece W F G i ≤ W (i.1 + i.2) :=
  le_trans inf_le_left inf_le_left

lemma delignePiece_le_F (i : ℤ × ℤ) :
    delignePiece W F G i ≤ F i.1 :=
  le_trans inf_le_left inf_le_right

lemma deligneColumn_le_F (p : ℤ) :
    deligneColumn W F G p ≤ F p :=
  iSup_le fun q => delignePiece_le_F W F G (p,q)

variable {W F G}

/-- Interchange the decreasing filtrations. -/
lemma IsOpposed.swap (h : IsOpposed W F G) : IsOpposed W G F where
  monoW := h.monoW
  antiF := h.antiG
  antiG := h.antiF
  botW := h.botW
  topW := h.topW
  botF := h.botG
  topF := h.topG
  botG := h.botF
  topG := h.topF
  disjoint n p q hpq := by
    rw [inf_comm]
    exact h.disjoint _ _ _ ((add_comm q p).trans hpq)
  spanning n p q hpq := by
    rw [sup_right_comm]
    exact h.spanning _ _ _ ((add_comm q p).trans hpq)

variable {V' : Type*} [AddCommGroup V'] [Module ℂ V']
variable {W' F' G' : ℤ → Submodule ℂ V'}
variable {σ : ℂ →+* ℂ} [RingHomSurjective σ]
variable (f : V →ₛₗ[σ] V')

lemma map_deligneTail_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hG : ∀ q, (G q).map f ≤ G' q) (n p : ℤ) :
    (deligneTail W G n p).map f ≤ deligneTail W' G' n p := by
  simp only [deligneTail, Submodule.map_iSup]
  exact iSup₂_mono fun _ _ =>
    (Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hG _))

/-- Deligne's formula respects (semi)linear maps of triple-filtered spaces. -/
lemma map_delignePiece_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hF : ∀ p, (F p).map f ≤ F' p)
    (hG : ∀ q, (G q).map f ≤ G' q) (i : ℤ × ℤ) :
    (delignePiece W F G i).map f ≤ delignePiece W' F' G' i := by
  simp only [delignePiece]
  refine (Submodule.map_inf_le f).trans (inf_le_inf
    ((Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hF _))) ?_)
  rw [Submodule.map_sup]
  exact sup_le_sup
    ((Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hG _)))
    (map_deligneTail_le f hW hG _ _)

lemma map_deligneColumn_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hF : ∀ p, (F p).map f ≤ F' p)
    (hG : ∀ q, (G q).map f ≤ G' q) (p : ℤ) :
    (deligneColumn W F G p).map f ≤ deligneColumn W' F' G' p := by
  simp only [deligneColumn, Submodule.map_iSup]
  exact iSup_mono fun _ => map_delignePiece_le f hW hF hG _

end OAI.NumberTheory.Transcendence.Groups

end
end

-- OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
section

/-!
# Mixed Hodge structures; compatibility with comparison systems

We work with rational mixed Hodge structures in coordinates. The rational vector space is
`n → ℚ` and its complexification is `n → ℂ` (column vectors). We specify the weight
filtration by complex subspaces defined over ℚ (equivalently, base-changed from ℚ; general
linear descent). For the abstract definition of opposition and Deligne pieces, see
`Groups.Hodge.OpposedDefs`.

We define the torus action via the Deligne splitting. Our sign convention is
`z₁^p z₂^q` on bidegree `(p,q)`; in particular `z₁⁻¹ z₂⁻¹` for Tate(1).
Using the negatives instead just precomposes the torus parameterization by inversion and
does not change the image. The Mumford–Tate group here is given by the smallest rational
algebraic subgroup containing this action. Its tensor characterization is separate.

`RSys.HasMHS` expresses compatibility: the operators in designated slots are the Hodge
torus, and the Hodge filtration in de Rham coordinates is defined over the coefficient
field. In particular, on the Betti side, this says that the data of a rational mixed Hodge
structure can be read off from the operators; in the API one need not keep the mixed Hodge
structure as separate data. Other conditions (e.g. that the weight filtration gives
subobjects) can be imposed separately.

This file gives definitions; see later files for theory (Deligne splitting, tensor
compatibility, strictness, etc.).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

/-- Complex points of the bigrading torus. -/
abbrev HT := ℂˣ × ℂˣ

/-- Standard character corresponding to a pair of indices. -/
def hodgeChar (i : ℤ × ℤ) : HT →* ℂ where
  toFun t := (t.1 : ℂ) ^ i.1 * (t.2 : ℂ) ^ i.2
  map_one' := by simp
  map_mul' t s := by
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, mul_zpow]
    exact mul_mul_mul_comm ..

lemma hodgeChar_apply (i : ℤ × ℤ) (t : HT) :
    hodgeChar i t = (t.1 : ℂ) ^ i.1 * (t.2 : ℂ) ^ i.2 := rfl

lemma hodgeChar_add (i j : ℤ × ℤ) (t : HT) :
    hodgeChar (i + j) t = hodgeChar i t * hodgeChar j t := by
  simp only [hodgeChar_apply, Prod.fst_add, Prod.snd_add, zpow_add₀ (Units.ne_zero _)]
  exact mul_mul_mul_comm ..

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]

/-- Conjugation of a subspace. -/
def conjSub : Submodule ℂ V ≃o Submodule ℂ V :=
  (Submodule.orderIsoMapComap (starLinearEquiv ℂ)).symm

@[simp] 
lemma mem_conjSub (S : Submodule ℂ V) (x : V) : x ∈ conjSub S ↔ star x ∈ S := Iff.rfl

@[simp] 
lemma conjSub_conjSub (S : Submodule ℂ V) : conjSub (conjSub S) = S := by
  ext
  simp

lemma map_star_eq (S : Submodule ℂ V) :
    S.map (starLinearEquiv ℂ).toLinearMap = conjSub S := by
  change conjSub.symm S = _
  rw [OrderIso.symm_apply_eq, conjSub_conjSub]

end

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Rational mixed Hodge structure in coordinates. -/

structure MHS (n : Type) [DecidableEq n] [Fintype n] where
  /-- (Complexified) weight filtration. -/
  W : ℤ → Submodule ℂ (n → ℂ)
  /-- Hodge filtration. -/
  F : ℤ → Submodule ℂ (n → ℂ)
  /-- Weight filtration defined over ℚ. -/
  defined_W (w : ℤ) : DefinedOver ℚ (SetLike.coe (W w))
  /-- Three opposed filtrations. -/
  opposed : IsOpposed W F (fun q => conjSub (F q))

lemma MHS.ext {n : Type} [DecidableEq n] [Fintype n] {u v : MHS n} (h0 : @u.W = @v.W) (h1 : @u.F = @v.F) : u = v := by
  cases u; cases v; congr

/-- Isomorphism of filtrations not required: a morphism just respects both. -/
structure MHS.IsHom (M : MHS n) (N : MHS m) (f : Matrix m n ℂ) : Prop where
  rat : IsRationalPoint ℚ f
  map_W (w : ℤ) : (M.W w).map f.mulVecLin ≤ N.W w
  map_F (p : ℤ) : (M.F p).map f.mulVecLin ≤ N.F p

/-- Sub mixed Hodge structure: a rational subspace such that the induced filtrations
are opposed. The induced weight filtration is then automatically defined over ℚ. -/
structure MHS.IsSub (M : MHS n) (S : Submodule ℂ (n → ℂ)) : Prop where
  defined : DefinedOver ℚ (SetLike.coe S)
  opposed : IsOpposed (fun w => (M.W w).comap S.subtype)
    (fun p => (M.F p).comap S.subtype) (fun q => (conjSub (M.F q)).comap S.subtype)

/-- Hodge vector. -/
def MHS.IsHodge (M : MHS n) (v : n → ℂ) : Prop :=
  IsRationalPoint ℚ v ∧ v ∈ M.W 0 ∧ v ∈ M.F 0

/-! ## The Hodge torus and Mumford–Tate group -/

/-- Character space at bidegree `i`, for any family of invertible operators indexed by
the torus. -/
def hodgeSpace (T : HT → GL n ℂ) (i : ℤ × ℤ) : Submodule ℂ (n → ℂ) :=
  ⨅ t, Module.End.eigenspace (T t).val.mulVecLin (hodgeChar i t)

lemma mem_hodgeSpace {T : HT → GL n ℂ} {i : ℤ × ℤ} {v : n → ℂ} :
    v ∈ hodgeSpace T i ↔ ∀ t, (T t).val *ᵥ v = hodgeChar i t • v :=
  (Submodule.mem_iInf _).trans (forall_congr' fun _ => Module.End.mem_eigenspace_iff)

/-- Raw definition, convenient even before checking opposition: torus action on Deligne
pieces by the prescribed characters (if it exists). -/
def hodgeAction (W F : ℤ → Submodule ℂ (n → ℂ)) : HT →* GL n ℂ :=
  Classical.epsilon fun T => ∀ i,
    delignePiece W F (fun q => conjSub (F q)) i ≤ hodgeSpace T i

namespace MHS

variable (M : MHS n)

/-- Deligne splitting. -/
def piece : ℤ × ℤ → Submodule ℂ (n → ℂ) :=
  delignePiece M.W M.F (fun q => conjSub (M.F q))

/-- Torus action on the Deligne splitting. -/
def action : HT →* GL n ℂ := hodgeAction M.W M.F

/-- Hodge cocharacter from the Deligne splitting, i.e. the first factor of the action. -/
def mu : ℂˣ →* GL n ℂ :=
  M.action.comp (MonoidHom.inl _ _)

lemma mu_apply (z : ℂˣ) : M.mu z = M.action (z,1) := rfl

/-- The Mumford–Tate group as rational algebraic subgroup closure. -/
def mt : Subgroup (GL n ℂ) :=
  zSubgroupClosureOver ℚ (Set.range M.action)

lemma action_mem_mt (t : HT) : M.action t ∈ M.mt :=
  subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self t)

lemma zClosed_mt : ZClosed (SetLike.coe M.mt) :=
  zClosed_zSubgroupClosureOver ..

lemma definedOver_mt : DefinedOver ℚ (SetLike.coe M.mt) :=
  definedOver_zSubgroupClosureOver ℚ _

lemma mt_minimal {G : Subgroup (GL n ℂ)} (hG : ZClosed (SetLike.coe G))
    (hQ : DefinedOver ℚ (SetLike.coe G)) (h : ∀ t, M.action t ∈ G) :
    M.mt ≤ G :=
  zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr h) hG hQ

/-- The system encoding a mixed Hodge structure by the action (the comparison part
is vacuous, as we work over the top field). -/

def sys : RSys ⊤ HT n where
  P := 1
  T := M.action

end MHS

/-! ## Systems and mixed Hodge structures -/

/-- Abbreviation for systems over qbar with operators indexed by the Hodge torus. We
don't include `IsMHS` in the type. -/
abbrev HSys (n : Type) [DecidableEq n] [Fintype n] :=
  RSys qbar HT n

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (X : RSys K I n) (h : HT → I)

/-- Compatibility of a system with a mixed Hodge structure: the torus action is part of
the data, and the Hodge filtration is defined over K on the de Rham side. -/
structure HasMHS (M : MHS n) : Prop where
  act (t : HT) : X.T (h t) = M.action t
  defined (p : ℤ) : DefinedOver K (SetLike.coe (X.dRSub (M.F p)))

/-- The system is compatible with a (necessarily unique) mixed Hodge structure. -/
def IsMHS : Prop := ∃ M, X.HasMHS h M

variable {X h} in
lemma HasMHS.isMHS {M : MHS n} (hM : X.HasMHS h M) : X.IsMHS h := ⟨M, hM⟩

/-- Bigrading read from the operators. -/
def hodgePiece : ℤ × ℤ → Submodule ℂ (n → ℂ) :=
  hodgeSpace (fun t => X.T (h t))

/-- Weight filtration read from the operators. -/
def W (w : ℤ) : Submodule ℂ (n → ℂ) :=
  ⨆ i : ℤ × ℤ, ⨆ _ : i.1 + i.2 ≤ w, X.hodgePiece h i

/-- Hodge filtration read from the operators. -/
def F (p : ℤ) : Submodule ℂ (n → ℂ) :=
  ⨆ i : ℤ × ℤ, ⨆ _ : p ≤ i.1, X.hodgePiece h i

/-- Hodge filtration in de Rham coordinates. -/
def FdR (p : ℤ) : Submodule ℂ (n → ℂ) :=
  X.dRSub (X.F h p)

/-- Mumford–Tate group read from the operators (no mixed Hodge hypothesis needed
to make this definition). -/
def mt : Subgroup (GL n ℂ) :=
  (X.restrict ⊤ h).group

variable {X h}

lemma mem_hodgePiece {i : ℤ × ℤ} {v : n → ℂ} :
    v ∈ X.hodgePiece h i ↔ ∀ t, (X.T (h t)).val *ᵥ v = hodgeChar i t • v :=
  mem_hodgeSpace

variable (X h)

lemma hodgePiece_le_W (i : ℤ × ℤ) :
    X.hodgePiece h i ≤ X.W h (i.1 + i.2) :=
  le_iSup₂_of_le i le_rfl le_rfl

lemma hodgePiece_le_F (i : ℤ × ℤ) :
    X.hodgePiece h i ≤ X.F h i.1 :=
  le_iSup₂_of_le i le_rfl le_rfl

lemma mono_W : Monotone (X.W h) :=
  fun _ _ hle => iSup₂_le fun i hi => le_iSup₂_of_le i (le_trans hi hle) le_rfl

lemma anti_F : Antitone (X.F h) :=
  fun _ _ hle => iSup₂_le fun i hi => le_iSup₂_of_le i (hle.trans hi) le_rfl

lemma anti_FdR : Antitone (X.FdR h) :=
  fun _ _ hle => Submodule.map_mono (X.anti_F h hle)

lemma T_mem_mt (t : HT) : X.T (h t) ∈ X.mt h :=
  (X.restrict ⊤ h).T_mem_group t

lemma zClosed_mt : ZClosed (SetLike.coe (X.mt h)) :=
  (X.restrict ⊤ h).zClosed_group

lemma definedOver_mt : DefinedOver ℚ (SetLike.coe (X.mt h)) :=
  (X.restrict ⊤ h).definedOver_group

lemma mt_minimal {G : Subgroup (GL n ℂ)} (hG : ZClosed (SetLike.coe G))
    (hQ : DefinedOver ℚ (SetLike.coe G)) (ha : ∀ t, X.T (h t) ∈ G) :
    X.mt h ≤ G := by
  refine (X.restrict ⊤ h).group_le hG hQ ha (fun σ hσ => ?_)
  have : σ = .refl _ := RingEquiv.ext fun z => hσ ⟨z, trivial⟩
  rw [jump, this, twist_refl, inv_mul_cancel]
  exact G.one_mem

lemma mt_le_group : X.mt h ≤ X.group :=
  X.mt_minimal h X.zClosed_group X.definedOver_group (fun _ => X.T_mem_group _)

variable {X h}

lemma HasMHS.mt_eq {M : MHS n} (hM : X.HasMHS h M) :
    X.mt h = M.mt := by
  apply le_antisymm
  · apply X.mt_minimal h M.zClosed_mt M.definedOver_mt
    intro t
    rw [hM.act]
    exact M.action_mem_mt t
  · apply M.mt_minimal (X.zClosed_mt h) (X.definedOver_mt h)
    intro t
    rw [← hM.act]
    exact X.T_mem_mt h t

variable {Y : RSys K I m} {f : Matrix m n ℂ}

lemma IsHom.map_hodgePiece_le (hf : X.IsHom Y f) (h : HT → I) (i : ℤ × ℤ) :
    (X.hodgePiece h i).map f.mulVecLin ≤ Y.hodgePiece h i := by
  rw [Submodule.map_le_iff_le_comap]
  intro v hv
  refine mem_hodgePiece.mpr fun t => ?_
  change _ *ᵥ (f *ᵥ v) = _ • (f *ᵥ v)
  rw [mulVec_mulVec, ← hf.comm, ← mulVec_mulVec, mem_hodgePiece.mp hv, mulVec_smul]

lemma IsHom.map_W_le (hf : X.IsHom Y f) (h : HT → I) (w : ℤ) :
    (X.W h w).map f.mulVecLin ≤ Y.W h w := by
  simp only [W, Submodule.map_iSup]
  exact iSup₂_mono fun i _ => hf.map_hodgePiece_le h i

lemma IsHom.map_F_le (hf : X.IsHom Y f) (h : HT → I) (p : ℤ) :
    (X.F h p).map f.mulVecLin ≤ Y.F h p := by
  simp only [F, Submodule.map_iSup]
  exact iSup₂_mono fun i _ => hf.map_hodgePiece_le h i

end RSys

end OAI.NumberTheory.Transcendence.Groups

end
end

-- OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
section

/-!
# Twists by lines

For a comparison system `X` and any system `t` on a line (index type `Unit`):

* `X.lineTwist t`: tensor product, indexed just like `X`.
* `t.linePow a`: integer tensor power.
* `X.tateTwist t a` = `X.lineTwist (t.linePow a)`; to use with Tate line.

Includes compatibility with morphisms, subobjects, subquotients and tensor operations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix hiding zpow_neg inv_zpow zpow_add zpow_mul

section matrix

variable {R n : Type*} [CommRing R] [DecidableEq n] [Fintype n]

/-- One-by-one invertible matrices are units. -/
def gl1 : GL Unit R ≃* Rˣ :=
  Units.mapEquiv Matrix.uniqueRingEquiv.toMulEquiv

lemma gl1_val (g : GL Unit R) : (gl1 g).val = g.val () () := rfl

lemma gl1_symm_val (a : Rˣ) : (gl1.symm a).val () () = a.val := rfl

lemma gl1_eq_det (g : GL Unit R) : gl1 g = g.det :=
  Units.ext (Matrix.det_unique g.val).symm

@[simp] lemma gl1_smul (a : Rˣ) (g : GL Unit R) :
    gl1 (a • g) = a * gl1 g := Units.ext rfl

@[simp] lemma gl1_scalar (a : Rˣ) : gl1 (GeneralLinearGroup.scalar Unit a) = a :=
  Units.ext (Matrix.diagonal_apply_eq (fun _ => a.val) ())

lemma gl1_symm_eq_scalar (a : Rˣ) : gl1.symm a = GeneralLinearGroup.scalar Unit a :=
  gl1.injective (by simp)

lemma gl1_smul_eq (g h : GL Unit R) : gl1 g • h = g * h :=
  gl1.injective (by simp)

lemma gl_unit_comm (g h : GL Unit R) : g * h = h * g :=
  gl1.injective (by simp [mul_comm])

lemma gl_smul_val (a : Rˣ) (g : GL n R) : (a • g).val = a.val • g.val := rfl

lemma gl_smul_inv_val (a : Rˣ) (g : GL n R) :
    ((a • g)⁻¹).val = (a⁻¹).val • (g⁻¹).val := rfl

lemma gl_smul_inv (a : Rˣ) (g : GL n R) : (a • g)⁻¹ = a⁻¹ • g⁻¹ := Units.ext rfl

lemma gl_smul_mul (a : Rˣ) (g h : GL n R) : a • g * h = a • (g * h) :=
  Units.ext (smul_mul_assoc a g.val h.val)

lemma gl_mul_smul (a : Rˣ) (g h : GL n R) : g * a • h = a • (g * h) :=
  Units.ext (mul_smul_comm a g.val h.val)

lemma gl_smul_mul_smul (a : Rˣ) (g : GL n R) (b : Rˣ) (h : GL n R) :
    a • g * b • h = (a * b) • (g * h) := by
  rw [gl_smul_mul, gl_mul_smul, mul_smul]

lemma gl_smul_eq_scalar (a : Rˣ) (g : GL n R) :
    a • g = GeneralLinearGroup.scalar n a * g :=
  Units.ext (Algebra.smul_def a.val g.val)

lemma gl_smul_zpow (a : Rˣ) (g : GL n R) (z : ℤ) :
    (a • g) ^ z = (a ^ z) • (g ^ z) := by
  rw [gl_smul_eq_scalar, gl_smul_eq_scalar, map_zpow,
    Commute.mul_zpow (GeneralLinearGroup.scalar_commute ..)]

lemma gl1_smul_eq_reindex (t : GL Unit R) (g : GL n R) :
    gl1 t • g = glReindex (Equiv.prodPUnit n) (glTens (g, t)) := by
  ext i j
  exact mul_comm (t.val () ()) (g.val i j)

lemma glDual_unit (g : GL Unit R) : glDual g = g⁻¹ := Units.ext rfl

lemma glDual_smul (a : Rˣ) (g : GL n R) : glDual (a • g) = a⁻¹ • glDual g := Units.ext rfl

variable {m : Type*} [DecidableEq m] [Fintype m]

lemma glSum_smul (a : Rˣ) (g : GL n R) (h : GL m R) :
    glSum (a • g, a • h) = a • glSum (g, h) := by
  rw [Units.ext_iff, glSum_val, gl_smul_val _ (glSum _), glSum_val, fromBlocks_smul,
    smul_zero, smul_zero]
  rfl

lemma glTens_smul_left (a : Rˣ) (g : GL n R) (h : GL m R) :
    glTens (a • g, h) = a • glTens (g, h) :=
  Units.ext (smul_kronecker a g.val h.val)

lemma glTens_smul_right (a : Rˣ) (g : GL n R) (h : GL m R) :
    glTens (g, a • h) = a • glTens (g, h) :=
  Units.ext (kronecker_smul a g.val h.val)

lemma glReindex_smul (e : n ≃ m) (a : Rˣ) (g : GL n R) :
    glReindex e (a • g) = a • glReindex e g := rfl

variable {S : Type*} [CommRing S]

lemma gl1_map (σ : R →+* S) (t : GL Unit R) :
    gl1 (GeneralLinearGroup.map σ t) = Units.map σ.toMonoidHom (gl1 t) := rfl

lemma gl_map_smul (σ : R →+* S) (a : Rˣ) (g : GL n R) :
    GeneralLinearGroup.map σ (a • g) = Units.map σ.toMonoidHom a • GeneralLinearGroup.map σ g := by
  rw [gl_smul_eq_scalar, map_mul, GeneralLinearGroup.map_scalar, ← gl_smul_eq_scalar]
  rfl

end matrix

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m) (t t' : RSys K I Unit)

/-- Tensor with a line (with unchanged indexing). -/

def lineTwist : RSys K I n where
  P := gl1 t.P • X.P
  T i := gl1 (t.T i) • X.T i

@[simp] lemma lineTwist_P : (lineTwist X t).P = gl1 t.P • X.P := rfl

@[simp] lemma lineTwist_T (i) : (lineTwist X t).T i = gl1 (t.T i) • X.T i := rfl

/-- Tensor power of a line. -/

def linePow (a : ℤ) : RSys K I Unit where
  P := t.P ^ a
  T i := t.T i ^ a

@[simp] lemma linePow_P (a : ℤ) : (linePow t a).P = t.P ^ a := rfl

@[simp] lemma linePow_T (a : ℤ) (i) : (linePow t a).T i = t.T i ^ a := rfl

/-- Tate twist X(a): tensor with the a-th power of a line t. -/
def tateTwist (a : ℤ) : RSys K I n := X.lineTwist (t.linePow a)

@[simp] lemma tateTwist_P (a : ℤ) : (X.tateTwist t a).P = (gl1 t.P ^ a) • X.P := by
  rw [tateTwist, lineTwist_P, linePow_P, map_zpow]

@[simp] lemma tateTwist_T (a : ℤ) (i : I) :
    (X.tateTwist t a).T i = (gl1 (t.T i) ^ a) • X.T i := by
  rw [tateTwist, lineTwist_T, linePow_T, map_zpow]

lemma lineTwist_eq_tens :
    X.lineTwist t = (X.tens t).reindex (Equiv.prodPUnit n) :=
  RSys.ext (gl1_smul_eq_reindex ..) (funext fun _ => gl1_smul_eq_reindex ..)

lemma lineTwist_comm : t.lineTwist t' = t'.lineTwist t := by
  simp only [RSys.ext_iff, funext_iff, lineTwist_P, lineTwist_T, gl1_smul_eq, gl_unit_comm,
    implies_true, and_self]

@[simp] lemma lineTwist_unit : X.lineTwist (unit K I) = X := by
  simp [RSys.ext_iff, funext_iff]

@[simp] lemma unit_lineTwist : (unit K I).lineTwist t = t := by
  rw [lineTwist_comm, lineTwist_unit]

lemma lineTwist_assoc :
    (X.lineTwist t).lineTwist t' = X.lineTwist (t.lineTwist t') := by
  simp [RSys.ext_iff, funext_iff, mul_smul]

@[simp] lemma lineTwist_dual_self : t.lineTwist t.dual = unit K I := by
  simp [RSys.ext_iff, funext_iff, gl1_smul_eq, glDual_unit, -map_inv]

@[simp] lemma lineTwist_lineTwist_dual : (X.lineTwist t).lineTwist t.dual = X := by
  rw [lineTwist_assoc, lineTwist_dual_self, lineTwist_unit]

@[simp] lemma linePow_zero : t.linePow 0 = unit K I := by simp [RSys.ext_iff, funext_iff]

@[simp] lemma linePow_one : t.linePow 1 = t := by simp [RSys.ext_iff, funext_iff]

lemma linePow_neg (a : ℤ) : t.linePow (-a) = (t.linePow a).dual := by
  simp [RSys.ext_iff, funext_iff, glDual_unit]

@[simp] lemma linePow_neg_one : t.linePow (-1) = t.dual := by rw [linePow_neg, linePow_one]

lemma linePow_add (a b : ℤ) : t.linePow (a + b) = (t.linePow a).lineTwist (t.linePow b) := by
  rw [lineTwist_comm]
  simp [RSys.ext_iff, funext_iff, zpow_add, gl1_smul_eq, -map_zpow]

lemma linePow_mul (a b : ℤ) : t.linePow (a * b) = (t.linePow a).linePow b := by
  simp [RSys.ext_iff, funext_iff, zpow_mul]

lemma tateTwist_add (a b : ℤ) :
    X.tateTwist t (a + b) = (X.tateTwist t a).tateTwist t b := by
  rw [tateTwist, linePow_add, ← lineTwist_assoc, tateTwist, tateTwist]

@[simp] lemma tateTwist_zero : X.tateTwist t 0 = X := by
  rw [tateTwist, linePow_zero, lineTwist_unit]

lemma tateTwist_one : X.tateTwist t 1 = X.lineTwist t := by rw [tateTwist, linePow_one]

@[simp] lemma unit_tateTwist (a : ℤ) : (unit K I).tateTwist t a = t.linePow a :=
  unit_lineTwist ..

lemma tateTwist_dual (a : ℤ) : X.tateTwist t.dual a = X.tateTwist t (-a) := by
  rw [tateTwist, tateTwist, ← linePow_neg_one, ← linePow_mul, neg_one_mul]

@[simp] lemma tateTwist_tateTwist_neg (a : ℤ) :
    (X.tateTwist t a).tateTwist t (-a) = X := by
  rw [← tateTwist_add, add_neg_cancel, tateTwist_zero]

@[simp] lemma tateTwist_neg_tateTwist (a : ℤ) :
    (X.tateTwist t (-a)).tateTwist t a = X := by
  rw [← tateTwist_add, neg_add_cancel, tateTwist_zero]

lemma dual_lineTwist : (X.lineTwist t).dual = X.dual.lineTwist t.dual := by
  simp [RSys.ext_iff, funext_iff, glDual_smul, glDual_unit]

lemma dual_tateTwist (a : ℤ) :
    (X.tateTwist t a).dual = X.dual.tateTwist t (-a) := by
  rw [tateTwist, dual_lineTwist, tateTwist, linePow_neg]

lemma sum_lineTwist : (X.lineTwist t).sum (Y.lineTwist t) = (X.sum Y).lineTwist t :=
  RSys.ext (glSum_smul ..) (funext fun _ => glSum_smul ..)

lemma tens_lineTwist_left : (X.lineTwist t).tens Y = (X.tens Y).lineTwist t :=
  RSys.ext (glTens_smul_left ..) (funext fun _ => glTens_smul_left ..)

lemma tens_lineTwist_right : X.tens (Y.lineTwist t) = (X.tens Y).lineTwist t :=
  RSys.ext (glTens_smul_right ..) (funext fun _ => glTens_smul_right ..)

lemma tens_lineTwist :
    (X.lineTwist t).tens (Y.lineTwist t') = (X.tens Y).lineTwist (t.lineTwist t') := by
  rw [tens_lineTwist_right, tens_lineTwist_left, lineTwist_assoc]

lemma sum_tateTwist (a : ℤ) :
    (X.tateTwist t a).sum (Y.tateTwist t a) = (X.sum Y).tateTwist t a :=
  sum_lineTwist ..

lemma tens_tateTwist_left (a : ℤ) :
    (X.tateTwist t a).tens Y = (X.tens Y).tateTwist t a :=
  tens_lineTwist_left ..

lemma tens_tateTwist_right (a : ℤ) :
    X.tens (Y.tateTwist t a) = (X.tens Y).tateTwist t a :=
  tens_lineTwist_right ..

lemma tens_tateTwist (a b : ℤ) :
    (X.tateTwist t a).tens (Y.tateTwist t b) = (X.tens Y).tateTwist t (a + b) := by
  rw [tens_tateTwist_right, tens_tateTwist_left, tateTwist_add]

/-! ## Morphisms, subquotients -/

@[simp] lemma lineTwist_dR (f : Matrix m n ℂ) :
    (X.lineTwist t).dR (Y.lineTwist t) f = X.dR Y f := by
  rw [dR, dR, lineTwist_P, lineTwist_P, Units.val_smul, gl_smul_inv, Units.val_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul]

@[simp] lemma tateTwist_dR (a : ℤ) (f : Matrix m n ℂ) :
    (X.tateTwist t a).dR (Y.tateTwist t a) f = X.dR Y f :=
  lineTwist_dR ..

section

variable {X Y}

lemma IsHom.lineTwist {f : Matrix m n ℂ} (h : X.IsHom Y f) :
    (X.lineTwist t).IsHom (Y.lineTwist t) f where
  rat := h.rat
  rat_dR := by rw [lineTwist_dR]; exact h.rat_dR
  comm i := by
    rw [lineTwist_T, lineTwist_T, gl_smul_val, gl_smul_val, Matrix.mul_smul, Matrix.smul_mul,
      h.comm]

lemma IsHom.tateTwist {f : Matrix m n ℂ} (h : X.IsHom Y f) (a : ℤ) :
    (X.tateTwist t a).IsHom (Y.tateTwist t a) f :=
  h.lineTwist _

lemma Subquotient.lineTwist (h : X.Subquotient Y) :
    (X.lineTwist t).Subquotient (Y.lineTwist t) := by
  obtain ⟨u, Z, i, p, him, hii, hpm, hps⟩ := h
  exact ⟨u, Z.lineTwist t, i, p, him.lineTwist t, hii, hpm.lineTwist t, hps⟩

lemma Subquotient.tateTwist (h : X.Subquotient Y) (a : ℤ) :
    (X.tateTwist t a).Subquotient (Y.tateTwist t a) :=
  h.lineTwist _

end

lemma lineTwist_isHom (f : Matrix m n ℂ) :
    (X.lineTwist t).IsHom (Y.lineTwist t) f ↔ X.IsHom Y f :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩

lemma tateTwist_isHom (a : ℤ) (f : Matrix m n ℂ) :
    (X.tateTwist t a).IsHom (Y.tateTwist t a) f ↔ X.IsHom Y f :=
  lineTwist_isHom ..

lemma lineTwist_subquotient :
    (X.lineTwist t).Subquotient (Y.lineTwist t) ↔ X.Subquotient Y :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩

lemma tateTwist_subquotient (a : ℤ) :
    (X.tateTwist t a).Subquotient (Y.tateTwist t a) ↔ X.Subquotient Y :=
  lineTwist_subquotient ..

@[simp] lemma lineTwist_dRSub (U : Submodule ℂ (n → ℂ)) :
    (X.lineTwist t).dRSub U = X.dRSub U := by
  rw [dRSub, dRSub, lineTwist_P, gl_smul_val]
  change Submodule.map (Matrix.toLin' _) U = _
  rw [map_smul]
  exact Submodule.map_smul _ _ _ (Units.ne_zero _)

@[simp] lemma tateTwist_dRSub (a : ℤ) (U : Submodule ℂ (n → ℂ)) :
    (X.tateTwist t a).dRSub U = X.dRSub U :=
  lineTwist_dRSub ..

variable {X} in
lemma IsSub.lineTwist {U : Submodule ℂ (n → ℂ)} (h : X.IsSub U) :
    (X.lineTwist t).IsSub U where
  defined := h.defined
  defined_dR := by rw [lineTwist_dRSub]; exact h.defined_dR
  stable i _ hv := by
    rw [lineTwist_T, gl_smul_val, smul_mulVec]
    exact U.smul_mem _ (h.stable i hv)

variable {X} in
lemma IsSub.tateTwist {U : Submodule ℂ (n → ℂ)} (h : X.IsSub U) (a : ℤ) :
    (X.tateTwist t a).IsSub U :=
  h.lineTwist _

lemma lineTwist_isSub (U : Submodule ℂ (n → ℂ)) :
    (X.lineTwist t).IsSub U ↔ X.IsSub U :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩

lemma tateTwist_isSub (a : ℤ) (U : Submodule ℂ (n → ℂ)) :
    (X.tateTwist t a).IsSub U ↔ X.IsSub U :=
  lineTwist_isSub ..

end RSys

end OAI.NumberTheory.Transcendence.Groups

end
end
end

-- OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs
section

/-!
# Weights and polarizations of systems

For compatible mixed Hodge structure, `PureWeight` records purity via
the action of the diagonal in the Hodge torus. The extra property that
the weight filtration is by subobjects is in `GoodWeights`. And `Mixed`
additionally records some property of all nonzero pure subquotients.

`Polarizable` expresses having a pairing to some line in the category
which becomes positive definite when modified by a specified operator.
For pure Hodge structures use the Weil operator, and a Tate line target.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix hiding zpow_neg inv_zpow zpow_add zpow_mul one_zpow
open scoped ComplexOrder

/-- Argument of the Hodge torus giving the Weil operator. -/
def weilParam : HT :=
  let i : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  (i, -i)

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (h : HT → I)

/-- Purity: diagonal acts with a single weight. -/
def PureWeight (w : ℤ) : Prop :=
  ∀ z : ℂˣ, X.T (h (z, z)) = (z ^ w) • 1

/-- The system has compatible MHS whose weights filter by subobjects. -/
structure GoodWeights : Prop where
  mhs : X.IsMHS h
  isSub_W (w : ℤ) : X.IsSub (X.W h w)

/-- Good weights and property `p w` on all **nonzero** pure
subquotients of weight w. (Zero systems are pure of any weight.) -/
structure Mixed (p : ℤ → Pred K I) : Prop extends X.GoodWeights h where
  prop {w : ℤ} {a : Type} [DecidableEq a] [Fintype a] [Nonempty a] {Y : RSys K I a}
    (hs : Y.Subquotient X) (hw : Y.PureWeight h w) : p w Y

/-- Condition on a pairing `xᵀ B y` with values in the target line:
system-compatible and `B` composed with operator `i` positive definite.
No additional sign or symmetry imposed here. -/
structure IsPolarization (i : I) (target : RSys K I Unit)
    (B : Matrix n n ℂ) : Prop where
  isHom : X.IsHom (X.dual.lineTwist target) B
  posDef : (B * (X.T i).val).PosDef

/-- Having a polarization with given operator and target line. -/
def Polarizable (i : I) (target : RSys K I Unit) : Prop :=
  ∃ B, X.IsPolarization i target B

/-- The Tate line condition on the action of the Hodge torus. -/
def TateAction (t : RSys K I Unit) (h : HT → I) : Prop :=
  ∀ z, gl1 (t.T (h z)) = (z.1 * z.2)⁻¹

variable {X h} {w w' : ℤ} {t : RSys K I Unit}
variable {Y : RSys K I m}

lemma IsPolarization.isUnit {i : I} {B} (hB : X.IsPolarization i t B) : IsUnit B := by
  simpa only [Units.mul_inv_cancel_right] using
    hB.posDef.isUnit.mul (X.T i)⁻¹.isUnit

lemma IsPolarization.pos {i : I} {B} (hB : X.IsPolarization i t B)
    {x : n → ℂ} (hx : x ≠ 0) : 0 < star x ⬝ᵥ (B *ᵥ ((X.T i).val *ᵥ x)) := by
  rw [mulVec_mulVec]
  exact hB.posDef.dotProduct_mulVec_pos hx

lemma TateAction.pureWeight (ht : t.TateAction h) : t.PureWeight h (-2) := by
  intro z
  apply gl1.injective
  rw [ht, gl1_smul, map_one, mul_one, zpow_neg, zpow_ofNat, sq]

lemma TateAction.weil (ht : t.TateAction h) : t.T (h weilParam) = 1 := by
  apply gl1.injective
  rw [map_one, ht, inv_eq_one]
  apply Units.ext
  change Complex.I * -Complex.I = 1
  rw [mul_neg, Complex.I_mul_I, neg_neg]

lemma pureWeight_iff_mulVec :
    X.PureWeight h w ↔
      ∀ z : ℂˣ, ∀ x, (X.T (h (z, z))).val *ᵥ x = ((z : ℂ) ^ w) • x := by
  refine forall_congr' fun z => ?_
  rw [Units.ext_iff, ext_iff_mulVec, gl_smul_val, Units.val_one, Units.val_zpow_eq_zpow_val]
  simp_rw [smul_mulVec, one_mulVec]

lemma PureWeight.of_mono (hy : Y.PureWeight h w) {f} (hf : X.IsHom Y f)
    (hi : Function.Injective f.mulVec) : X.PureWeight h w := by
  rw [pureWeight_iff_mulVec] at *
  intro z x
  apply hi
  rw [mulVec_mulVec, hf.comm, ← mulVec_mulVec, hy, mulVec_smul]

lemma PureWeight.of_epi (hx : X.PureWeight h w) {f} (hf : X.IsHom Y f)
    (hs : Function.Surjective f.mulVec) : Y.PureWeight h w := by
  rw [pureWeight_iff_mulVec] at *
  intro z y
  obtain ⟨x, rfl⟩ := hs y
  rw [mulVec_mulVec, ← hf.comm, ← mulVec_mulVec, hx, mulVec_smul]

lemma PureWeight.subquotient (hy : Y.PureWeight h w) (hs : X.Subquotient Y) :
    X.PureWeight h w := by
  obtain ⟨_, _, _, _, hf, hi, hg, hsurj⟩ := hs
  exact (hy.of_mono hf hi).of_epi hg hsurj

variable (K h) in
lemma unit_pureWeight : (unit K I).PureWeight h 0 := by
  intro z
  rw [zpow_zero, one_smul, unit_T]

lemma PureWeight.sum (hx : X.PureWeight h w) (hy : Y.PureWeight h w) :
    (X.sum Y).PureWeight h w := by
  intro z
  rw [sum_T, hx, hy, glSum_smul, Prod.mk_one_one, map_one]

lemma PureWeight.tens (hx : X.PureWeight h w) (hy : Y.PureWeight h w') :
    (X.tens Y).PureWeight h (w + w') := by
  intro z
  rw [tens_T, hx, hy, glTens_smul_left, glTens_smul_right, Prod.mk_one_one,
    map_one, zpow_add, mul_smul]

lemma PureWeight.dual (hx : X.PureWeight h w) : X.dual.PureWeight h (-w) := by
  intro z
  rw [dual_T, hx, glDual_smul, map_one, zpow_neg]

lemma PureWeight.reindex (hx : X.PureWeight h w) (e : n ≃ m) :
    (X.reindex e).PureWeight h w := by
  intro z
  rw [reindex_T, hx, glReindex_smul, map_one]

lemma PureWeight.lineTwist (hx : X.PureWeight h w) (ht : t.PureWeight h w') :
    (X.lineTwist t).PureWeight h (w + w') := by
  rw [lineTwist_eq_tens]
  exact (hx.tens ht).reindex _

lemma PureWeight.linePow (ht : t.PureWeight h w) (a : ℤ) :
    (t.linePow a).PureWeight h (w * a) := by
  intro z
  rw [linePow_T, ht, gl_smul_zpow, one_zpow, zpow_mul]

lemma PureWeight.tateTwist (hx : X.PureWeight h w) (ht : t.TateAction h)
    (a : ℤ) : (X.tateTwist t a).PureWeight h (w - 2 * a) := by
  rw [sub_eq_add_neg, ← neg_mul]
  exact hx.lineTwist (ht.pureWeight.linePow a)

lemma PureWeight.eq_of_act (hx : X.PureWeight h w) {x : n → ℂ} (hne : x ≠ 0)
    (ha : ∀ z : ℂˣ, (X.T (h (z, z))).val *ᵥ x = ((z : ℂ) ^ w') • x) : w = w' := by
  let z : ℂˣ := Units.mk0 2 (by norm_num)
  have he : (2 : ℂ) ^ w = 2 ^ w' :=
    smul_left_injective ℂ hne ((pureWeight_iff_mulVec.mp hx z x).symm.trans (ha z))
  exact (zpow_right_strictMono₀ one_lt_two).injective he

lemma PureWeight.unique [Nonempty n] (hx : X.PureWeight h w) (hx' : X.PureWeight h w') :
    w = w' :=
  hx.eq_of_act (one_ne_zero : (1 : n → ℂ) ≠ 0) (fun z => pureWeight_iff_mulVec.mp hx' z _)

lemma PureWeight.hodgePiece_eq_bot (hx : X.PureWeight h w) {i : ℤ × ℤ}
    (hne : w ≠ i.1 + i.2) : X.hodgePiece h i = ⊥ := by
  refine eq_bot_iff.mpr fun x hx' => ?_
  rw [Submodule.mem_bot]
  by_contra hxx
  refine hne (hx.eq_of_act hxx fun z => ?_)
  rw [mem_hodgePiece.mp hx', hodgeChar_apply, zpow_add₀ z.ne_zero]

lemma PureWeight.W_eq_bot (hx : X.PureWeight h w) (hlt : w' < w) :
    X.W h w' = ⊥ :=
  eq_bot_iff.mpr (iSup₂_le fun _ hi => (hx.hodgePiece_eq_bot (hi.trans_lt hlt).ne').le)

lemma PureWeight.W_eq_top_of_exhaustive (hx : X.PureWeight h w)
    (hw : ⨆ i, X.hodgePiece h i = ⊤) : X.W h w = ⊤ := by
  refine top_unique ?_
  rw [← hw]
  refine iSup_le fun i => ?_
  by_cases he : w = i.1 + i.2
  · rw [he]
    exact X.hodgePiece_le_W h i
  · rw [hx.hodgePiece_eq_bot he]
    exact bot_le

lemma pureWeight_of_W (hlo : X.W h (w - 1) = ⊥) (hhi : X.W h w = ⊤) : X.PureWeight h w := by
  rw [pureWeight_iff_mulVec]
  intro z
  suffices ⊤ ≤ Module.End.eigenspace (X.T (h (z, z))).val.mulVecLin ((z : ℂ) ^ w) from
    fun _ => Module.End.mem_eigenspace_iff.mp (this trivial)
  rw [← hhi]
  refine iSup₂_le fun i hi => ?_
  rcases hi.eq_or_lt with he | hlt
  · intro x hx
    rw [Module.End.mem_eigenspace_iff, ← he, zpow_add₀ z.ne_zero]
    exact mem_hodgePiece.mp hx (z, z)
  · exact le_trans (X.hodgePiece_le_W h i) <| le_trans
      (X.mono_W h (Int.le_sub_one_of_lt hlt))
      (hlo.trans_le bot_le)

end RSys
end OAI.NumberTheory.Transcendence.Groups

end
end
end

-- OAI.NumberTheory.Transcendence.Groups.Hodge.Tate
section

/-! The Tate line in Hodge comparison systems. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

/-- Tate system ℚ(1). -/
def hTate : HSys Unit where
  P := gl1.symm tatePeriodUnit
  T t := gl1.symm (t.1 * t.2)⁻¹

@[simp] 
lemma gl1_hTate_P : gl1 hTate.P = tatePeriodUnit := gl1.apply_symm_apply _

lemma hTate_P_apply : hTate.P () () = tatePeriod := rfl

@[simp] 
lemma gl1_hTate_T (t : HT) : gl1 (hTate.T t) = (t.1 * t.2)⁻¹ := gl1.apply_symm_apply _

lemma hTate_tateAction : hTate.TateAction id := gl1_hTate_T

end OAI.NumberTheory.Transcendence.Groups

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Sys
section

/-!
# Comparison system of a Tate triangular matrix

`TMatrix.toSys`, `kummer`. Direct sum and Tate twist. Criterion for morphisms:
rational and homogeneous in de Rham; the de Rham matrix is then automatically
rational and equals the associated graded matrix of the (automatically filtered)
Betti matrix.
-/

section
noncomputable section

open Matrix hiding zpow_neg inv_zpow zpow_add zpow_mul

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- The Tate torus action, transported from de Rham to Betti. -/
def TMatrix.toSys (p : TMatrix n) : HSys n where
  P := p.P
  T t := p.P⁻¹ * gradeUnit p.deg ((t.1 * t.2)⁻¹) * p.P

/-- Kummer system for a complex number z (of interest when z is a logarithm). -/
def kummer (z : ℂ) : HSys (Fin 2) := (TMatrix.step 0 z).toSys

lemma kummer_P (z : ℂ) :
    (kummer z).P.val = !![tatePeriod, z; 0, 1] := by
  change (TMatrix.step _ _).P.val = _
  rw [TMatrix.step_P, zero_add, pow_one]

namespace TMatrix

variable (p : TMatrix n) (q : TMatrix m)

@[simp] 
lemma toSys_P : p.toSys.P = p.P := rfl

lemma toSys_T (t : HT) :
    p.toSys.T t = p.P⁻¹ * gradeUnit p.deg ((t.1 * t.2)⁻¹) * p.P := rfl

lemma twist_toSys (k : ℤ) :
    (p.twist k).toSys = p.toSys.tateTwist hTate k := by
  have hp : (p.twist k).P = (tatePeriodUnit ^ k) • p.P := Units.ext (by
    rw [gl_smul_val, twist_val, Units.val_zpow_eq_zpow_val]; rfl)
  have hg (x : ℂˣ) :
      gradeUnit (p.twist k).deg x = (x ^ k) • gradeUnit p.deg x := Units.ext (by
    rw [gradeUnit_val, gl_smul_val, gradeUnit_val, ← diagonal_smul]
    congr 1
    ext i
    simp [zpow_add₀ (Units.ne_zero _), mul_comm])
  apply RSys.ext
  · rw [toSys_P, hp, RSys.tateTwist_P, gl1_hTate_P, toSys_P]
  · ext1 t
    rw [toSys_T, hp, hg, RSys.tateTwist_T, gl1_hTate_T, toSys_T,
      gl_smul_inv, gl_mul_smul, gl_smul_mul, gl_smul_mul,
      smul_inv_smul, gl_mul_smul, gl_smul_mul]

/-- Tate line ℚ(k). -/
def tate (k : ℤ) : TMatrix Unit where
  deg _ := k
  P := hTate.P ^ k
  triangular := by
    rintro ⟨⟩ ⟨⟩ _
    rw [ite_eq_left rfl, ← gl1_val, map_zpow, gl1_hTate_P]
    simp

@[simp] 
lemma tate_deg (k : ℤ) (i : Unit) : (tate k).deg i = k := rfl

lemma tate_P (k : ℤ) : (tate k).P = hTate.P ^ k := rfl

@[simp] 
lemma tate_P_apply (k : ℤ) : (tate k).P () () = tatePeriod ^ k :=
  ((tate k).triangular _ _ le_rfl).trans (ite_eq_left rfl)

lemma tate_toSys (k : ℤ) : (tate k).toSys = hTate.linePow k := by
  refine RSys.ext rfl ?_
  ext1 t
  rw [toSys_T, gl_unit_comm _ (gradeUnit _ _), mul_assoc, inv_mul_cancel, mul_one]
  apply gl1.injective
  rw [RSys.linePow_T, map_zpow, gl1_hTate_T]
  exact Units.ext (by rw [gl1_val, gradeUnit_val, diagonal_apply_eq, tate_deg])

@[simp] 
lemma tate_one_toSys : (tate 1).toSys = hTate := by rw [tate_toSys, RSys.linePow_one]

@[simp] 
lemma tate_zero_toSys : (tate 0).toSys = RSys.unit qbar HT := by
  rw [tate_toSys, RSys.linePow_zero]

/-- Direct sum. -/
def sum : TMatrix (n ⊕ m) where
  deg := Sum.elim p.deg q.deg
  P := glSum (p.P, q.P)
  triangular := by
    rintro (i|i) (j|j) hij
    · simpa [glSum_val] using p.triangular i j hij
    · simp [glSum_val]
    · simp [glSum_val]
    · simpa [glSum_val] using q.triangular i j hij

lemma sum_deg : (p.sum q).deg = Sum.elim p.deg q.deg := rfl

lemma sum_P : (p.sum q).P = glSum (p.P, q.P) := rfl

lemma grade_sum (x : ℂˣ) :
    gradeUnit (p.sum q).deg x = glSum (gradeUnit p.deg x, gradeUnit q.deg x) := by
  apply Units.ext
  rw [gradeUnit_val, glSum_val, gradeUnit_val, gradeUnit_val]
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp [diagonal_apply, sum_deg]

lemma sum_toSys : (p.sum q).toSys = p.toSys.sum q.toSys := by
  refine RSys.ext rfl ?_
  ext1 t
  rw [toSys_T, sum_P, grade_sum, ← map_inv, ← map_mul, ← map_mul]
  rfl

/-! ## Morphisms -/

abbrev dR (f : Matrix m n ℂ) : Matrix m n ℂ :=
  p.toSys.dR q.toSys f

lemma dR_eq (f : Matrix m n ℂ) :
    p.dR q f = q.P.val * f * (p.P⁻¹).val := rfl

lemma dR_eq_iff (f d : Matrix m n ℂ) :
    p.dR q f = d ↔ q.P.val * f = d * p.P.val := by
  rw [dR_eq]
  constructor
  · rintro rfl
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  · intro h
    rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

lemma of_dR (f : Matrix m n ℂ) :
    (q.P⁻¹).val * p.dR q f * p.P.val = f := by
  rw [Matrix.mul_assoc, ← (p.dR_eq_iff q f _).mp rfl, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]

lemma dR_injective : Function.Injective (p.dR q) := by
  intro f g h
  rw [← of_dR p q f, h, of_dR]

lemma dR_mul_T (f : Matrix m n ℂ) (t : HT) :
    p.dR q (f * (p.toSys.T t).val) = p.dR q f * (gradeUnit p.deg ((t.1 * t.2)⁻¹)).val := by
  rw [toSys_T, dR_eq, dR_eq, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

lemma dR_T_mul (f : Matrix m n ℂ) (t : HT) :
    p.dR q ((q.toSys.T t).val * f) = (gradeUnit q.deg ((t.1 * t.2)⁻¹)).val * p.dR q f := by
  rw [toSys_T, dR_eq, dR_eq, Units.val_mul, Units.val_mul]
  simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

open scoped ComplexOrder in
lemma comm_iff (f : Matrix m n ℂ) :
    (∀ t, f * (p.toSys.T t).val = (q.toSys.T t).val * f) ↔
      ShiftHomog q.deg p.deg 0 (p.dR q f) := by
  simp_rw [← (dR_injective p q).eq_iff
    (a := f * _) (b := _ * f), dR_mul_T, dR_T_mul, gradeUnit_val]
  constructor
  · intro h i j hij
    let u : ℂˣ := Units.mk0 2 (by norm_num)
    have e := congrFun (congrFun (h (u⁻¹, 1)) i) j
    simp only [mul_diagonal, diagonal_mul, mul_one, inv_inv, Units.val_zpow_eq_zpow_val] at e
    rw [mul_comm _ (p.dR q f i j)] at e
    by_contra hn
    have hmono := zpow_right_strictMono₀ (show (1 : ℂ) < u from one_lt_two)
    exact hij (sub_eq_zero.mpr (hmono.injective (mul_left_cancel₀ hn e)).symm)
  · intro h t
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hij : q.deg i - p.deg j = 0
    · rw [sub_eq_zero.mp hij, mul_comm]
    · rw [h hij, zero_mul, mul_zero]

variable {p q} {f : Matrix m n ℂ} {k : ℤ}

lemma dR_shiftGE_iff :
    ShiftGE q.deg p.deg k (p.dR q f) ↔ ShiftGE q.deg p.deg k f := by
  constructor
  · intro h
    rw [← of_dR p q f]
    exact (q.triangular_inv.ge.zero_mul h).mul_zero p.triangular.ge
  · intro h
    exact (q.triangular.ge.zero_mul h).mul_zero p.triangular_inv.ge

/-- Leading shift transported up to scalar. -/
lemma dR_part (h : ShiftGE q.deg p.deg k f) :
    shiftPart q.deg p.deg k (p.dR q f) =
      (tatePeriod ^ k) • shiftPart q.deg p.deg k f := by
  have he := (q.triangular.ge.zero_mul h).part_mul p.triangular_inv.ge
  have he' := q.triangular.ge.part_mul h
  rw [zero_add] at he'
  rw [add_zero, he', q.triangular.part, p.triangular_inv.part] at he
  rw [dR_eq, he]
  ext i j
  rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    mul_right_comm, shiftPart_apply]
  split
  · rw [← ‹_ = k›, zpow_sub₀ tatePeriod_ne_zero, inv_zpow, div_eq_mul_inv]
  · rw [mul_zero, mul_zero]

lemma dR_of_homog (h : ShiftHomog q.deg p.deg 0 (p.dR q f)) :
    p.dR q f = shiftPart q.deg p.deg 0 f := by
  simpa only [h.part_eq, zpow_zero, one_smul] using dR_part (dR_shiftGE_iff.mp h.ge)

lemma rat_dR_of_homog (hf : IsRationalPoint ℚ f)
    (h : ShiftHomog q.deg p.deg 0 (p.dR q f)) :
    IsRationalPoint ℚ (p.dR q f) := by
  rw [dR_of_homog h, isRationalPoint_matrix_iff]
  intro i j
  rw [shiftPart_apply]
  split
  · exact isRationalPoint_matrix_iff.mp hf i j
  · exact fun σ _ => map_zero σ

lemma isHom_iff :
    p.toSys.IsHom q.toSys f ↔
      IsRationalPoint ℚ f ∧ ShiftHomog q.deg p.deg 0 (p.dR q f) :=
  ⟨fun h => ⟨h.rat, (comm_iff p q f).mp h.comm⟩,
    fun ⟨hf,h⟩ => ⟨hf, (rat_dR_of_homog hf h).of_rat _, (comm_iff p q f).mpr h⟩⟩

lemma isHom_of_period (d : Matrix m n ℂ) (hf : IsRationalPoint ℚ f)
    (hd : ShiftHomog q.deg p.deg 0 d) (hp : q.P.val * f = d * p.P.val) :
    p.toSys.IsHom q.toSys f :=
  isHom_iff.mpr ⟨hf, ((dR_eq_iff ..).mpr hp).symm ▸ hd⟩

lemma shiftGE_of_isHom (h : p.toSys.IsHom q.toSys f) : ShiftGE q.deg p.deg 0 f :=
  dR_shiftGE_iff.mp (isHom_iff.mp h).2.ge

lemma dR_of_isHom (h : p.toSys.IsHom q.toSys f) :
    p.dR q f = shiftPart q.deg p.deg 0 f :=
  dR_of_homog (isHom_iff.mp h).2

lemma rat_dR_of_isHom (h : p.toSys.IsHom q.toSys f) : IsRationalPoint ℚ (p.dR q f) :=
  rat_dR_of_homog h.rat (isHom_iff.mp h).2

lemma dR_sv (h : p.toSys.IsHom q.toSys f) :
    p.dR q f * p.sv = q.sv * p.dR q f :=
  sv_intertwine p q _ f (isHom_iff.mp h).2 ((dR_eq_iff ..).mp rfl).symm
    (rat_dR_of_isHom h Complex.conjAe.toRingEquiv (.rat _))
    (h.rat Complex.conjAe.toRingEquiv (.rat _))

end TMatrix

end OAI.NumberTheory.Transcendence.MixedTate

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Reindex
section

/-! Reindexing a Tate triangular matrix. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.TMatrix

open Matrix Groups

variable {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    [DecidableEq k] [Fintype k]

variable (p : TMatrix n) (e : n ≃ m)

def reindex : TMatrix m where
  deg i := p.deg (e.symm i)
  P := glReindex e p.P
  triangular i j h := by simpa using p.triangular _ _ h

@[simp] theorem reindex_deg (i) : (p.reindex e).deg i = p.deg (e.symm i) := rfl
theorem reindex_P : (p.reindex e).P = glReindex e p.P := rfl
theorem reindex_apply (i j) :
    (p.reindex e).P i j = p.P (e.symm i) (e.symm j) := rfl

@[simp] theorem reindex_refl : p.reindex (.refl _) = p := rfl

theorem reindex_trans (f : m ≃ k) : p.reindex (e.trans f) = (p.reindex e).reindex f := rfl

@[simp] theorem reindex_symm : (p.reindex e).reindex e.symm = p := by
  rw [← reindex_trans, Equiv.self_trans_symm, reindex_refl]

theorem grade_reindex (x : ℂˣ) :
    gradeUnit (p.reindex e).deg x = glReindex e (gradeUnit p.deg x) := by
  apply Units.ext
  rw [glReindex_val, gradeUnit_val, gradeUnit_val]
  ext
  simp [diagonal_apply]

theorem reindex_toSys : (p.reindex e).toSys = p.toSys.reindex e := by
  refine RSys.ext rfl (funext fun t => ?_)
  rw [RSys.reindex_T, toSys_T, toSys_T, reindex_P, grade_reindex, map_mul, map_mul, map_inv _ p.P]

end OAI.NumberTheory.Transcendence.MixedTate.TMatrix

end
end
