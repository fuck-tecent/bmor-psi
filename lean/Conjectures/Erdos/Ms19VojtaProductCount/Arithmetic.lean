import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_Operations
import Conjectures.Erdos.Ms19VojtaProductCount.GrowthComparison

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Arithmetic

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C) (A : Fam C)

class SemiringLaws [∀ c, CommSemiring (A c)] : Prop where
  sumAssoc : ∀ x y z : M.ty A, x + y + z = x + (y + z)
  sumComm : ∀ x y : M.ty A, x + y = y + x
  sumZero : ∀ x : M.ty A, x + 0 = x
  zero_add : ∀ x : M.ty A, 0 + x = x
  mul_assoc : ∀ x y z : M.ty A, x * y * z = x * (y * z)
  mul_comm : ∀ x y : M.ty A, x * y = y * x
  mul_one : ∀ x : M.ty A, x * 1 = x
  one_mul : ∀ x : M.ty A, 1 * x = x
  mul_zero : ∀ x : M.ty A, x * 0 = 0
  zero_mul : ∀ x : M.ty A, 0 * x = 0
  mul_add : ∀ x y z : M.ty A, x * (y + z) = x * y + x * z
  sumMul : ∀ x y z : M.ty A, (x + y) * z = x * z + y * z
  pow_zero : ∀ x : M.ty A, M.pow x 0 = 1
  pow_succ : ∀ (x : M.ty A) n, M.pow x (n + 1) = M.pow x n * x
  zero_ne_one : (0 : M.ty A) ≠ 1
  ofNat_injective : Function.Injective (M.ofNat (A := A))
  ofNat_zero : (M.ofNat 0 : M.ty A) = 0
  ofNat_one : (M.ofNat 1 : M.ty A) = 1
  ofNat_add : ∀ x y, (M.ofNat (x + y) : M.ty A) = M.ofNat x + M.ofNat y
  ofNat_mul : ∀ x y, (M.ofNat (x * y) : M.ty A) = M.ofNat x * M.ofNat y

class RingLaws [∀ c, CommRing (A c)] : Prop extends M.SemiringLaws A where
  neg_add_cancel : ∀ x : M.ty A, -x + x = 0
  sub_eq : ∀ x y : M.ty A, x - y = x + -y
  ofInt_injective : Function.Injective (M.ofInt (A := A))
  ofInt_zero : (M.ofInt 0 : M.ty A) = 0
  ofInt_one : (M.ofInt 1 : M.ty A) = 1
  ofInt_add : ∀ x y, (M.ofInt (x + y) : M.ty A) = M.ofInt x + M.ofInt y
  ofInt_mul : ∀ x y, (M.ofInt (x * y) : M.ty A) = M.ofInt x * M.ofInt y
  ofInt_ofNat : ∀ x, (M.ofInt (M.ofNat x) : M.ty A) = M.ofNat x

class FieldLaws [∀ c, Field (A c)] : Prop extends M.RingLaws A where
  mul_inv : ∀ x : M.ty A, x ≠ 0 → x * x⁻¹ = 1
  div_eq : ∀ x y : M.ty A, x / y = x * y⁻¹
  inv_zero : (0 : M.ty A)⁻¹ = 0
  ofRat_zero : (M.ofRat 0 : M.ty A) = 0
  ofRat_one : (M.ofRat 1 : M.ty A) = 1
  ofRat_add : ∀ x y, (M.ofRat (x + y) : M.ty A) = M.ofRat x + M.ofRat y
  ofRat_mul : ∀ x y, (M.ofRat (x * y) : M.ty A) = M.ofRat x * M.ofRat y
  ofRat_ofNat : ∀ x, (M.ofRat (M.ofNat x) : M.ty A) = M.ofNat x
  ofRat_ofInt : ∀ x, (M.ofRat (M.ofInt x) : M.ty A) = M.ofInt x

class OrderLaws [∀ c, CommSemiring (A c)] [∀ c, LinearOrder (A c)] : Prop where
  refl : ∀ x : M.ty A, x ≤ x
  trans : ∀ x y z : M.ty A, x ≤ y → y ≤ z → x ≤ z
  antisymm : ∀ x y : M.ty A, x ≤ y → y ≤ x → x = y
  total : ∀ x y : M.ty A, x ≤ y ∨ y ≤ x
  lt : ∀ x y : M.ty A, x < y ↔ x ≤ y ∧ ¬y ≤ x
  min_yes : ∀ x y : M.ty A, x ≤ y → min x y = x
  min_no : ∀ x y : M.ty A, ¬x ≤ y → min x y = y
  max_yes : ∀ x y : M.ty A, x ≤ y → max x y = y
  max_no : ∀ x y : M.ty A, ¬x ≤ y → max x y = x
  zero_one : (0 : M.ty A) ≤ 1
  add : ∀ x y z : M.ty A, x ≤ y → x + z ≤ y + z
  sumCancel : ∀ x y z : M.ty A, x + y ≤ x + z → y ≤ z
  mul_left : ∀ x y z : M.ty A, 0 < x → y < z → x * y < x * z
  mul_right : ∀ x y z : M.ty A, x < y → 0 < z → x * z < y * z
  ofNat_le : ∀ {x y}, (M.ofNat x : M.ty A) ≤ M.ofNat y ↔ x ≤ y

class LogLaws : Prop where
  log_zero : M.log 0 = 0
  log_one : M.log 1 = 0
  exp_zero : M.exp 0 = 1
  exp_pos : ∀ x, 0 < M.exp x
  log_exp : ∀ x, M.log (M.exp x) = x
  exp_log : ∀ {x}, 0 < x → M.exp (M.log x) = x
  exp_add : ∀ x y, M.exp (x + y) = M.exp x * M.exp y
  exp_neg : ∀ x, M.exp (-x) = (M.exp x)⁻¹
  exp_le_exp : ∀ {x y}, M.exp x ≤ M.exp y ↔ x ≤ y
  log_mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → M.log (x * y) = M.log x + M.log y
  log_div : ∀ {x y}, x ≠ 0 → y ≠ 0 → M.log (x / y) = M.log x - M.log y
  log_inv : ∀ x, M.log (x⁻¹) = -M.log x
  log_neg_eq_log : ∀ x, M.log (-x) = M.log x
  log_pow' : ∀ x n, M.log (M.pow x n) = M.ofNat n * M.log x
  log_le_log : ∀ {x y}, 0 < x → x ≤ y → M.log x ≤ M.log y
  log_nonneg : ∀ {x}, 1 ≤ x → 0 ≤ M.log x
  log_pos : ∀ {x}, 1 < x → 0 < M.log x
  log_nonpos : ∀ {x}, 0 ≤ x → x ≤ 1 → M.log x ≤ 0
  log_le_sub_one_of_pos : ∀ {x}, 0 < x → M.log x ≤ x - 1
  exp_one_lt_three : M.exp 1 < 3

class Basic : Prop extends M.LogLaws where
  n_semiring : M.SemiringLaws .nat
  n_order : M.OrderLaws .nat
  z_ring : M.RingLaws .int
  z_order : M.OrderLaws .int
  q_field : M.FieldLaws .rat
  q_order : M.OrderLaws .rat
  r_field : M.FieldLaws .real
  r_order : M.OrderLaws .real
  succ_eq : ∀ x : M.N, M.succ x = x + 1
  n_nonneg : ∀ x : M.N, 0 ≤ x
  n_add : ∀ x y : M.N, x ≤ y → ∃ z, y = x + z
  n_sub : ∀ x y z : M.N, x - y ≤ z ↔ x ≤ z + y
  n_discrete : ∀ x y : M.N, x < y + 1 ↔ x ≤ y
  ofNat_self : ∀ x, (M.ofNat x : M.N) = x
  ofInt_self : ∀ x, (M.ofInt x : M.Z) = x
  ofRat_self : ∀ x, (M.ofRat x : M.Q) = x
  ofInt_le : ∀ {x y}, (M.ofInt x : M.R) ≤ M.ofInt y ↔ x ≤ y
  ofRat_le : ∀ {x y}, (M.ofRat x : M.R) ≤ M.ofRat y ↔ x ≤ y

instance projectArithmeticBasic_n_semiring : (fun {α : Sort _} (_ : α) => α) @Basic.n_semiring := @Basic.n_semiring
instance projectArithmeticBasic_z_ring : (fun {α : Sort _} (_ : α) => α) @Basic.z_ring := @Basic.z_ring
instance projectArithmeticBasic_q_field : (fun {α : Sort _} (_ : α) => α) @Basic.q_field := @Basic.q_field
instance projectArithmeticBasic_r_field : (fun {α : Sort _} (_ : α) => α) @Basic.r_field := @Basic.r_field
instance projectArithmeticBasic_n_order : (fun {α : Sort _} (_ : α) => α) @Basic.n_order := @Basic.n_order
instance projectArithmeticBasic_z_order : (fun {α : Sort _} (_ : α) => α) @Basic.z_order := @Basic.z_order
instance projectArithmeticBasic_q_order : (fun {α : Sort _} (_ : α) => α) @Basic.q_order := @Basic.q_order
instance projectArithmeticBasic_r_order : (fun {α : Sort _} (_ : α) => α) @Basic.r_order := @Basic.r_order

export SemiringLaws (ofNat_injective ofNat_zero ofNat_one ofNat_add ofNat_mul)
export RingLaws (ofInt_injective ofInt_zero ofInt_one ofInt_add ofInt_mul ofInt_ofNat)
export FieldLaws (ofRat_zero ofRat_one ofRat_add ofRat_mul ofRat_ofNat ofRat_ofInt)
export OrderLaws (ofNat_le)
export Basic (ofInt_le ofRat_le ofNat_self ofInt_self ofRat_self)
export LogLaws (log_zero log_one log_mul log_div log_inv log_neg_eq_log log_pow' log_le_log
  log_nonneg log_nonpos log_pos log_le_sub_one_of_pos log_exp exp_log exp_zero exp_pos
  exp_add exp_neg exp_le_exp exp_one_lt_three)

@[simp] theorem projectArithmeticofNat_zero : (fun {α : Sort _} (_ : α) => α) @ofNat_zero := @ofNat_zero
@[simp] theorem projectArithmeticofNat_one : (fun {α : Sort _} (_ : α) => α) @ofNat_one := @ofNat_one
@[simp] theorem projectArithmeticofNat_self : (fun {α : Sort _} (_ : α) => α) @ofNat_self := @ofNat_self
@[simp] theorem projectArithmeticofInt_zero : (fun {α : Sort _} (_ : α) => α) @ofInt_zero := @ofInt_zero
@[simp] theorem projectArithmeticofInt_one : (fun {α : Sort _} (_ : α) => α) @ofInt_one := @ofInt_one
@[simp] theorem projectArithmeticofInt_self : (fun {α : Sort _} (_ : α) => α) @ofInt_self := @ofInt_self
@[simp] theorem projectArithmeticofInt_ofNat : (fun {α : Sort _} (_ : α) => α) @ofInt_ofNat := @ofInt_ofNat
@[simp] theorem projectArithmeticofRat_zero : (fun {α : Sort _} (_ : α) => α) @ofRat_zero := @ofRat_zero
@[simp] theorem projectArithmeticofRat_one : (fun {α : Sort _} (_ : α) => α) @ofRat_one := @ofRat_one
@[simp] theorem projectArithmeticofRat_self : (fun {α : Sort _} (_ : α) => α) @ofRat_self := @ofRat_self
@[simp] theorem projectArithmeticofRat_ofNat : (fun {α : Sort _} (_ : α) => α) @ofRat_ofNat := @ofRat_ofNat
@[simp] theorem projectArithmeticofRat_ofInt : (fun {α : Sort _} (_ : α) => α) @ofRat_ofInt := @ofRat_ofInt
@[simp] theorem projectArithmeticlog_zero : (fun {α : Sort _} (_ : α) => α) @log_zero := @log_zero
@[simp] theorem projectArithmeticlog_one : (fun {α : Sort _} (_ : α) => α) @log_one := @log_one
@[simp] theorem projectArithmeticexp_zero : (fun {α : Sort _} (_ : α) => α) @exp_zero := @exp_zero
@[simp] theorem projectArithmeticlog_exp : (fun {α : Sort _} (_ : α) => α) @log_exp := @log_exp

variable [M.Basic]

@[simp] theorem raw_eq (n : ℕ) : M.raw n = n := (M.ofNat_self _).symm

theorem raw_add_one (n : ℕ) : M.raw (n + 1) = M.raw n + 1 :=
  Basic.succ_eq _

theorem n_cast_zero : ((0 : ℕ) : M.N) = 0 := (M.raw_eq _).symm

theorem n_cast_succ (n : ℕ) : ((n + 1 : ℕ) : M.N) = n + (1 : M.N) := by
  simpa only [raw_eq] using M.raw_add_one n

instance [∀ c, CommSemiring (A c)] [M.SemiringLaws A] : CommSemiring (M.ty A) := {
  zero_add := SemiringLaws.zero_add
  , add_assoc := SemiringLaws.sumAssoc
  , add_comm := SemiringLaws.sumComm
  , add_zero := SemiringLaws.sumZero
  nsmul := nsmulRec
  mul_assoc := SemiringLaws.mul_assoc
  mul_comm := SemiringLaws.mul_comm
  mul_one := SemiringLaws.mul_one
  one_mul := SemiringLaws.one_mul
  mul_zero := SemiringLaws.mul_zero
  zero_mul := SemiringLaws.zero_mul
  left_distrib := SemiringLaws.mul_add
  right_distrib := SemiringLaws.sumMul
  npow n x := M.pow x n
  npow_zero x := by
    change M.pow x ((0 : ℕ) : M.N) = _
    rw [n_cast_zero, SemiringLaws.pow_zero]
  npow_succ n x := by
    change M.pow x ((n + 1 : ℕ) : M.N) = M.pow x (n : M.N) * x
    rw [n_cast_succ, SemiringLaws.pow_succ]
  toNatCast := inferInstance
  natCast_zero := M.ofNat_zero
  natCast_succ n := by
    change M.ofNat (M.raw _) = M.ofNat (M.raw n) + 1
    rw [raw_add_one, ofNat_add, ofNat_one] }

instance [∀ c, CommRing (A c)] [M.RingLaws A] : CommRing (M.ty A) where
  __ := (inferInstance : CommSemiring (M.ty A))
  neg_add_cancel := RingLaws.neg_add_cancel
  toSub := inferInstance
  sub_eq_add_neg := RingLaws.sub_eq
  zsmul := zsmulRec

instance [∀ c, CommSemiring (A c)] [M.SemiringLaws A] : Nontrivial (M.ty A) where
  exists_pair_ne := ⟨0, 1, SemiringLaws.zero_ne_one⟩

instance [∀ c, Field (A c)] [M.FieldLaws A] : Field (M.ty A) where
  toDiv := inferInstance
  div_eq_mul_inv := FieldLaws.div_eq
  mul_inv_cancel := FieldLaws.mul_inv
  inv_zero := FieldLaws.inv_zero
  nnqsmul q x := NNRat.castRec q * x
  qsmul q x := Rat.castRec q * x

section
variable [∀ c, CommSemiring (A c)] [∀ c, LinearOrder (A c)] [M.OrderLaws A]

instance : LinearOrder (M.ty A) where
  le_refl := OrderLaws.refl
  le_trans := OrderLaws.trans
  le_antisymm := OrderLaws.antisymm
  toLT := inferInstance
  lt_iff_le_not_ge := OrderLaws.lt
  le_total := OrderLaws.total
  toDecidableLE _ _ := Classical.propDecidable _
  toMin := inferInstance
  toMax := inferInstance
  min_def x y := by
    split
    · exact OrderLaws.min_yes x y ‹_›
    · exact OrderLaws.min_no x y ‹_›
  max_def x y := by
    split
    · exact OrderLaws.max_yes x y ‹_›
    · exact OrderLaws.max_no x y ‹_›

instance [M.SemiringLaws A] : IsStrictOrderedRing (M.ty A) := {
  zero_le_one := OrderLaws.zero_one
  , add_le_add_left _ _ h _ := OrderLaws.add _ _ _ h
  le_of_add_le_add_left := OrderLaws.sumCancel
  mul_lt_mul_of_pos_left _ h _ _ h' := OrderLaws.mul_left _ _ _ h h'
  mul_lt_mul_of_pos_right _ h _ _ h' := OrderLaws.mul_right _ _ _ h' h }

end

instance : CommSemiring M.N := inferInstance
instance : LinearOrder M.N := inferInstance
instance : IsStrictOrderedRing M.N := inferInstance
instance : CommRing M.Z := inferInstance
instance : LinearOrder M.Z := inferInstance
instance : IsStrictOrderedRing M.Z := inferInstance
instance : Field M.Q := inferInstance
instance : LinearOrder M.Q := inferInstance
instance : IsStrictOrderedRing M.Q := inferInstance
instance : Field M.R := inferInstance
instance : LinearOrder M.R := inferInstance
instance : IsStrictOrderedRing M.R := inferInstance

instance : CanonicallyOrderedAdd M.N where
  exists_add_of_le := Basic.n_add _ _
  le_add_self _ y := le_add_of_nonneg_left (Basic.n_nonneg y)
  le_self_add _ y := le_add_of_nonneg_right (Basic.n_nonneg y)

instance : OrderedSub M.N where
  tsub_le_iff_right := Basic.n_sub

instance [∀ c, CommSemiring (A c)] [M.SemiringLaws A] : CharZero (M.ty A) where
  cast_injective := by
    intro n m h
    have h' : M.raw n = M.raw m := M.ofNat_injective (A := A) h
    rw [raw_eq, raw_eq] at h'
    exact Nat.cast_injective h'

abbrev oNat [∀ c, CommSemiring (A c)] [M.SemiringLaws A] : M.N →+* M.ty A where
  toFun := M.ofNat
  map_zero' := ofNat_zero
  map_one' := ofNat_one
  map_add' := ofNat_add
  map_mul' := ofNat_mul

abbrev oInt [∀ c, CommRing (A c)] [M.RingLaws A] : M.Z →+* M.ty A where
  toFun := M.ofInt
  map_zero' := ofInt_zero
  map_one' := ofInt_one
  map_add' := ofInt_add
  map_mul' := ofInt_mul

abbrev oRat [∀ c, Field (A c)] [M.FieldLaws A] : M.Q →+* M.ty A where
  toFun := M.ofRat
  map_zero' := ofRat_zero
  map_one' := ofRat_one
  map_add' := ofRat_add
  map_mul' := ofRat_mul

instance [∀ c, CommRing (A c)] [M.RingLaws A] : Algebra M.N (M.ty A) := (M.oNat A).toAlgebra
instance [∀ c, Field (A c)] [M.FieldLaws A] : Algebra M.Z (M.ty A) := (M.oInt A).toAlgebra
instance : Algebra M.Q M.R := (M.oRat _).toAlgebra

instance [∀ c, Field (A c)] [M.FieldLaws A] : IsScalarTower M.N M.Z (M.ty A) :=
  IsScalarTower.of_algebraMap_eq (fun x => (M.ofInt_ofNat (A := A) x).symm)

section
variable [∀ c, Field (A c)] [M.FieldLaws A]

theorem towerNQ : letI := (M.oRat A).toAlgebra; IsScalarTower M.N M.Q (M.ty A) :=
  letI := (M.oRat A).toAlgebra
  IsScalarTower.of_algebraMap_eq (fun x => (M.ofRat_ofNat (A := A) x).symm)

theorem towerZQ : letI := (M.oRat A).toAlgebra; IsScalarTower M.Z M.Q (M.ty A) :=
  letI := (M.oRat A).toAlgebra
  IsScalarTower.of_algebraMap_eq (fun x => (M.ofRat_ofInt (A := A) x).symm)

end

instance : IsScalarTower M.N M.Q M.R := M.towerNQ _
instance : IsScalarTower M.Z M.Q M.R := M.towerZQ _

variable {A}

@[simp] theorem ofNat_natCast [∀ c, NatCast (A c)] (n : ℕ) :
    M.ofNat (n : M.N) = (n : M.ty A) := by
  rw [← raw_eq]
  rfl

section
variable [∀ c, CommRing (A c)] [M.RingLaws A]

@[simp] theorem ofInt_intCast (n : ℤ) : M.ofInt (n : M.Z) = (n : M.ty A) :=
  map_intCast (M.oInt A) n

@[simp] theorem ofInt_natCast (n : ℕ) : M.ofInt (n : M.Z) = (n : M.ty A) :=
  map_natCast (M.oInt A) n

theorem ofInt_neg (x) : (M.ofInt (-x) : M.ty A) = -M.ofInt x := map_neg (M.oInt A) x
theorem ofInt_sub (x y) : (M.ofInt (x - y) : M.ty A) = M.ofInt x - M.ofInt y :=
  map_sub (M.oInt A) x y

end

section
variable [∀ c, Field (A c)] [M.FieldLaws A]

theorem ofRat_injective : Function.Injective (M.ofRat (A := A)) := (M.oRat A).injective

@[simp] theorem ofRat_ratCast (q : ℚ) : M.ofRat (q : M.Q) = (q : M.ty A) :=
  map_ratCast (M.oRat A) q

@[simp] theorem ofRat_intCast (n : ℤ) : M.ofRat (n : M.Q) = (n : M.ty A) :=
  map_intCast (M.oRat A) n

@[simp] theorem ofRat_natCast (n : ℕ) : M.ofRat (n : M.Q) = (n : M.ty A) :=
  map_natCast (M.oRat A) n

theorem ofRat_neg (x) : (M.ofRat (-x) : M.ty A) = -M.ofRat x := map_neg (M.oRat A) x
theorem ofRat_sub (x y) : (M.ofRat (x - y) : M.ty A) = M.ofRat x - M.ofRat y :=
  map_sub (M.oRat A) x y
theorem ofRat_inv (x) : (M.ofRat x⁻¹ : M.ty A) = (M.ofRat x)⁻¹ :=
  map_inv₀ (M.oRat A) x
theorem ofRat_div (x y) : (M.ofRat (x / y) : M.ty A) = M.ofRat x / M.ofRat y :=
  map_div₀ (M.oRat A) x y

end

@[simp] theorem ofNat_num [∀ c, NatCast (A c)] (n : ℕ) [n.AtLeastTwo] :
    M.ofNat ofNat(n) = (ofNat(n) : M.ty A) := M.ofNat_natCast n

@[simp] theorem ofInt_num [∀ c, CommRing (A c)] [M.RingLaws A] (n : ℕ) [n.AtLeastTwo] :
    M.ofInt ofNat(n) = (ofNat(n) : M.ty A) := M.ofInt_natCast n

@[simp] theorem ofRat_num [∀ c, Field (A c)] [M.FieldLaws A] (n : ℕ) [n.AtLeastTwo] :
    M.ofRat ofNat(n) = (ofNat(n) : M.ty A) := M.ofRat_natCast n

section
variable [∀ c, CommSemiring (A c)] [∀ c, LinearOrder (A c)] [M.OrderLaws A]

theorem ofNat_lt {x y} : (M.ofNat x : M.ty A) < M.ofNat y ↔ x < y := by
  rw [← not_le, M.ofNat_le, not_le]

variable [M.SemiringLaws A]

theorem ofNat_nonneg (x) : (0 : M.ty A) ≤ M.ofNat x := by
  rw [← M.ofNat_zero, M.ofNat_le]
  exact Basic.n_nonneg x

theorem ofNat_pos {x} : (0 : M.ty A) < M.ofNat x ↔ 0 < x := by
  rw [← M.ofNat_zero (A := A), M.ofNat_lt]

omit [M.SemiringLaws A] in
theorem ofNat_strictMono : StrictMono (M.ofNat (A := A)) :=
  fun _ _ h => M.ofNat_lt.mpr h

end

theorem ofInt_lt {x y} : (M.ofInt x : M.R) < M.ofInt y ↔ x < y := by
  rw [← not_le, M.ofInt_le, not_le]

theorem ofRat_lt {x y} : (M.ofRat x : M.R) < M.ofRat y ↔ x < y := by
  rw [← not_le, M.ofRat_le, not_le]

theorem ofInt_nonneg {x} : (0 : M.R) ≤ M.ofInt x ↔ 0 ≤ x := by
  rw [← M.ofInt_zero (A := .real), M.ofInt_le]

theorem ofRat_nonneg {x} : (0 : M.R) ≤ M.ofRat x ↔ 0 ≤ x := by
  rw [← M.ofRat_zero (A := .real), M.ofRat_le]

theorem exists_natCast_of_le {x : M.N} {n : ℕ} (h : x ≤ (n : M.N)) :
    ∃ k : ℕ, x = k := by
  induction n with
  | zero =>
    refine ⟨0, h.antisymm ?_⟩
    rw [Nat.cast_zero]
    exact Basic.n_nonneg x
  | succ n ih =>
    rcases h.eq_or_lt with he | he
    · exact ⟨_, he⟩
    · rw [Nat.cast_succ, Basic.n_discrete] at he
      exact ih he

theorem exists_natCast_or_unlimited (x : M.N) :
    (∃ k : ℕ, x = k) ∨ Unlimited x := by
  refine or_iff_not_imp_left.mpr fun h n => lt_of_not_ge ?_
  exact fun hx => h (M.exists_natCast_of_le hx)

theorem exists_natCast_of_limited {x : M.N} (h : Limited (M.ofNat x : M.R)) :
    ∃ k : ℕ, x = k := by
  obtain ⟨n, hn⟩ := h
  rw [abs_of_nonneg (M.ofNat_nonneg _), ← M.ofNat_natCast, M.ofNat_le] at hn
  exact M.exists_natCast_of_le hn

theorem log_pow (x : M.R) (n : ℕ) : M.log (x ^ n) = n * M.log x := by
  change M.log (M.pow x (n : M.N)) = _
  rw [M.log_pow', M.ofNat_natCast]

theorem exp_nat_mul (x : M.R) (n : ℕ) : M.exp (n * x) = (M.exp x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, M.exp_add, ih, pow_succ]

theorem log_abs (x : M.R) : M.log |x| = M.log x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, M.log_neg_eq_log]

theorem exp_lt_exp {x y} : M.exp x < M.exp y ↔ x < y := by
  rw [← not_le, M.exp_le_exp, not_le]

theorem log_le_log_iff {x y} (hx : 0 < x) (hy : 0 < y) :
    M.log x ≤ M.log y ↔ x ≤ y := by
  rw [← M.exp_le_exp, M.exp_log hx, M.exp_log hy]

theorem limited_exp_one : Limited (M.exp 1) :=
  (Limited.ofNat 3).of_le (M.exp_pos _).le M.exp_one_lt_three.le

variable {M}

end OAI.NumberTheory.EffectiveVojta.ManySortedModel

namespace OAI.NumberTheory.EffectiveVojta
open ManySortedModel
universe v
variable {C : Type v} {M : ManySortedModel C} [M.Basic]

lemma Unlimited.ofNat {x : M.N} (h : Unlimited x) :
    Unlimited (M.ofNat x : M.R) := fun n => by
  rw [← M.ofNat_natCast, M.ofNat_lt]
  exact h n

lemma Limited.exp {x : M.R} (h : Limited x) : Limited (M.exp x) := by
  obtain ⟨n, hn⟩ := h
  apply (M.limited_exp_one.pow n).of_le (M.exp_pos _).le
  rw [← M.exp_nat_mul, mul_one, M.exp_le_exp]
  exact (le_abs_self x).trans hn

lemma Limited.log {x : M.R} (h : Limited x) (hx : 1 ≤ x) :
    Limited (M.log x) :=
  (h.sub Limited.one).of_le (M.log_nonneg hx)
    (M.log_le_sub_one_of_pos (zero_lt_one.trans_le hx))

lemma Unlimited.log {x : M.R} (h : Unlimited x) : Unlimited (M.log x) := by
  rw [unlimited_iff (M.log_nonneg h.one_lt.le)]
  intro he
  have hex := he.exp
  rw [M.exp_log h.pos] at hex
  exact h.not_limited hex

end OAI.NumberTheory.EffectiveVojta
