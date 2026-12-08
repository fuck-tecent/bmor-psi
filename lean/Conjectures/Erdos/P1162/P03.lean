import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Faithful
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Data.BitVec
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Preorder.Finite
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M377
namespace Erdos1162

def digitVector (n m : ℕ) : Fin n → ZMod 2 :=
  fun i => if m.testBit i then 1 else 0

theorem digitVector_apply (n m : ℕ) (i : Fin n) :
    digitVector n m i = if m.testBit i then 1 else 0 :=
  rfl

theorem digitVector_injective (n : ℕ) :
    Function.Injective fun m : Fin (2 ^ n) => digitVector n m := by
  intro a b h
  refine Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < n
  · have h' := congrFun h ⟨i, hi⟩
    simp only [digitVector_apply] at h'
    cases ha : (a : ℕ).testBit i <;> cases hb : (b : ℕ).testBit i <;>
      simp_all
  · have hn : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt hn),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt hn)]

theorem digitVector_bijective (n : ℕ) :
    Function.Bijective fun m : Fin (2 ^ n) => digitVector n m := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨digitVector_injective n, by simp⟩

def linearMapOfCodes (n : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] Fin n → ZMod 2 :=
  (Matrix.of fun i j => digitVector n (c j) i).mulVecLin

theorem linearMapOfCodes_apply (n : ℕ) {k : ℕ} (c : Fin k → ℕ) (x : Fin k → ZMod 2) :
    linearMapOfCodes n c x = ∑ j, x j • digitVector n (c j) := by
  funext i
  simp [linearMapOfCodes, Matrix.mulVec, dotProduct, mul_comm]

theorem linearMapOfCodes_single (n : ℕ) {k : ℕ} (c : Fin k → ℕ) (j : Fin k) :
    linearMapOfCodes n c (Pi.single j 1) = digitVector n (c j) := by
  rw [linearMapOfCodes, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

theorem range_linearMapOfCodes (n : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    LinearMap.range (linearMapOfCodes n c) =
      Submodule.span (ZMod 2) (Set.range fun j => digitVector n (c j)) := by
  rw [linearMapOfCodes, Matrix.range_mulVecLin]
  rfl

theorem linearMapOfCodes_injective_iff (n : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    Function.Injective (linearMapOfCodes n c) ↔
      LinearIndependent (ZMod 2) fun j => digitVector n (c j) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  have h : ⇑(linearMapOfCodes n c) =
      ⇑(Fintype.linearCombination (ZMod 2) fun j => digitVector n (c j)) := by
    funext x
    rw [linearMapOfCodes_apply, Fintype.linearCombination_apply]
  rw [h]

theorem linearMapOfCodes_injective_of_apply_digitVector (n : ℕ) {k : ℕ} (c : Fin k → ℕ)
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] Fin k → ZMod 2)
    (hL : ∀ j, L (digitVector n (c j)) = Pi.single j 1) :
    Function.Injective (linearMapOfCodes n c) := by
  have hcomp : L.comp (linearMapOfCodes n c) = LinearMap.id :=
    (Pi.basisFun (ZMod 2) (Fin k)).ext fun j => by
      rw [Pi.basisFun_apply, LinearMap.comp_apply, linearMapOfCodes_single, hL, LinearMap.id_apply]
  intro x y h
  have hx := LinearMap.congr_fun hcomp x
  have hy := LinearMap.congr_fun hcomp y
  rw [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
  rw [← hx, ← hy, h]

end Erdos1162
end M377

section M381
open Module Submodule

namespace Erdos1162

variable {m : ℕ}

private theorem append_add_append (z z' s s' : Fin 8 → ZMod 2) :
    (Fin.append z s + Fin.append z' s' : Fin 16 → ZMod 2) = Fin.append (z + z') (s + s') := by
  apply (Fin.appendEquiv 8 8).symm.injective
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    dsimp only [Fin.appendEquiv, Equiv.symm, Equiv.coe_fn_mk] <;>
    simp only [Pi.add_apply, Fin.append_left, Fin.append_right]

private theorem smul_append (c : ZMod 2) (z s : Fin 8 → ZMod 2) :
    (c • Fin.append z s : Fin 16 → ZMod 2) = Fin.append (c • z) (c • s) := by
  apply (Fin.appendEquiv 8 8).symm.injective
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    dsimp only [Fin.appendEquiv, Equiv.symm, Equiv.coe_fn_mk] <;>
    simp only [Pi.smul_apply, Fin.append_left, Fin.append_right]

private theorem append_zero_zero :
    (Fin.append (0 : Fin 8 → ZMod 2) (0 : Fin 8 → ZMod 2) : Fin 16 → ZMod 2) = 0 := by
  apply (Fin.appendEquiv 8 8).symm.injective
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    dsimp only [Fin.appendEquiv, Equiv.symm, Equiv.coe_fn_mk] <;>
    simp only [Pi.zero_apply, Fin.append_left, Fin.append_right]

def parityGraph (s : Fin m → Fin 8 → ZMod 2) (φ : Fin m → ZMod 2) :
    Submodule (ZMod 2) (Fin 16 → ZMod 2) where
  carrier := {v | ∃ μ : Fin m → ZMod 2, ∃ z : Fin 8 → ZMod 2,
    ∑ i, z i = ∑ j, μ j * φ j ∧ Fin.append z (∑ j, μ j • s j) = v}
  toAddSubmonoid.add_mem' := by
    rintro _ _ ⟨μ, z, hz, rfl⟩ ⟨μ', z', hz', rfl⟩
    refine ⟨μ + μ', z + z', ?_, ?_⟩
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hz, hz']
    · simp only [append_add_append, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  zero_mem' := ⟨0, 0, by simp, by simpa using append_zero_zero⟩
  smul_mem' := by
    rintro c _ ⟨μ, z, hz, rfl⟩
    refine ⟨c • μ, c • z, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hz, mul_assoc]
    · simp only [smul_append, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem mem_parityGraph {s : Fin m → Fin 8 → ZMod 2} {φ : Fin m → ZMod 2}
    {v : Fin 16 → ZMod 2} :
    v ∈ parityGraph s φ ↔ ∃ μ : Fin m → ZMod 2, ∃ z : Fin 8 → ZMod 2,
      ∑ i, z i = ∑ j, μ j * φ j ∧ Fin.append z (∑ j, μ j • s j) = v :=
  Iff.rfl

def parityGraphColumn (s : Fin m → Fin 8 → ZMod 2) (φ : Fin m → ZMod 2) :
    Fin (m + 7) → Fin 16 → ZMod 2 :=
  Fin.append (fun j => Fin.append (φ j • Pi.single 0 1 : Fin 8 → ZMod 2) (s j))
    (fun t => Fin.append (Pi.single 0 1 + Pi.single t.rev.succ 1 : Fin 8 → ZMod 2)
      (0 : Fin 8 → ZMod 2))

theorem parityGraphColumn_castAdd (s : Fin m → Fin 8 → ZMod 2) (φ : Fin m → ZMod 2)
    (j : Fin m) :
    parityGraphColumn s φ (Fin.castAdd 7 j) =
      Fin.append (φ j • Pi.single 0 1 : Fin 8 → ZMod 2) (s j) :=
  Fin.append_left _ _ j

theorem parityGraphColumn_natAdd (s : Fin m → Fin 8 → ZMod 2) (φ : Fin m → ZMod 2)
    (t : Fin 7) :
    parityGraphColumn s φ (Fin.natAdd m t) =
      Fin.append (Pi.single 0 1 + Pi.single t.rev.succ 1 : Fin 8 → ZMod 2)
        (0 : Fin 8 → ZMod 2) :=
  Fin.append_right _ _ t

theorem parityGraphColumn_mem_parityGraph (s : Fin m → Fin 8 → ZMod 2) (φ : Fin m → ZMod 2)
    (b : Fin (m + 7)) : parityGraphColumn s φ b ∈ parityGraph s φ := by
  refine Fin.addCases (fun j => ?_) (fun t => ?_) b
  · rw [parityGraphColumn_castAdd]
    refine ⟨Pi.single j 1, φ j • Pi.single 0 1, ?_, ?_⟩
    · simp [Pi.single_apply]
    · simp [Pi.single_apply, ite_smul]
  · rw [parityGraphColumn_natAdd]
    refine ⟨0, Pi.single 0 1 + Pi.single t.rev.succ 1, ?_, ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ite_true, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      decide
    · simp

theorem span_range_parityGraphColumn (s : Fin m → Fin 8 → ZMod 2) (φ : Fin m → ZMod 2) :
    span (ZMod 2) (Set.range (parityGraphColumn s φ)) = parityGraph s φ := by
  refine le_antisymm (span_le.mpr ?_) ?_
  · rintro _ ⟨b, rfl⟩
    exact parityGraphColumn_mem_parityGraph s φ b
  rintro _ ⟨μ, z, hz, rfl⟩
  have hcomb : Fin.append z (∑ j, μ j • s j) =
      ∑ j, μ j • parityGraphColumn s φ (Fin.castAdd 7 j) +
        ∑ k : Fin 7, z k.succ • parityGraphColumn s φ (Fin.natAdd m k.rev) := by
    simp only [parityGraphColumn_castAdd, parityGraphColumn_natAdd, Fin.rev_rev]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.append_left]
      rw [Fin.sum_univ_succ] at hz
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Pi.single_eq_same, mul_one, Pi.single_apply,
          fun k : Fin 7 => (Fin.succ_ne_zero k).symm, ite_false, add_zero, ← hz]
        have h2 : ∀ x y : ZMod 2, x = x + y + y := by decide
        exact h2 _ _
      · simp only [Pi.single_apply, Fin.succ_ne_zero, ite_false, mul_zero, Finset.sum_const_zero,
          zero_add, Fin.succ_inj, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.append_right,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [hcomb]
  exact add_mem (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨_, rfl⟩))
    (sum_mem fun k _ => smul_mem _ _ (subset_span ⟨_, rfl⟩))

theorem linearIndependent_parityGraphColumn {s : Fin m → Fin 8 → ZMod 2}
    (hs : LinearIndependent (ZMod 2) s) (φ : Fin m → ZMod 2) :
    LinearIndependent (ZMod 2) (parityGraphColumn s φ) := by
  rw [Fintype.linearIndependent_iff] at hs ⊢
  intro g hg
  rw [Fin.sum_univ_add] at hg
  simp only [parityGraphColumn_castAdd, parityGraphColumn_natAdd] at hg
  have hupper : ∀ j, g (Fin.castAdd 7 j) = 0 := by
    refine hs (fun j => g (Fin.castAdd 7 j)) (funext fun i => ?_)
    have h := congrFun hg (Fin.natAdd 8 i)
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.append_right,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
  have hlower : ∀ t, g (Fin.natAdd m t) = 0 := by
    intro t
    have h := congrFun hg (Fin.castAdd 8 t.rev.succ)
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.append_left,
      hupper, Finset.sum_const_zero, zero_add, Pi.zero_apply, Pi.single_apply,
      Fin.succ_ne_zero, ite_false, Fin.succ_inj, Fin.rev_inj, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    exact h
  intro b
  exact Fin.addCases hupper hlower b

theorem finrank_parityGraph {s : Fin m → Fin 8 → ZMod 2} (hs : LinearIndependent (ZMod 2) s)
    (φ : Fin m → ZMod 2) : finrank (ZMod 2) (parityGraph s φ) = m + 7 := by
  rw [← span_range_parityGraphColumn,
    finrank_span_eq_card (linearIndependent_parityGraphColumn hs φ), Fintype.card_fin]

end Erdos1162
end M381

section M426
namespace Erdos1162.ElementarySixteenMoment

open scoped BigOperators

local instance : Fintype (BitVec 4) :=
  Fintype.ofEquiv (Fin (2 ^ 4)) BitVec.equivFin.toEquiv.symm

abbrev Vector := BitVec 4 → ZMod 2

def coord (a : BitVec 4) (i : Fin 4) : ZMod 2 := (a.getLsbD i.val).toNat

def delta (a : BitVec 4) (v : Vector) : Vector := fun x => v (a ^^^ x) + v x

def total (v : Vector) : ZMod 2 := ∑ x : BitVec 4, v x

def linear (v : Vector) (i : Fin 4) : ZMod 2 :=
  ∑ x : BitVec 4, coord x i * v x

def quadratic (v : Vector) (i j : Fin 4) : ZMod 2 :=
  ∑ x : BitVec 4, coord x i * coord x j * v x

theorem total_eq_fin (v : Vector) : total v = ∑ x : Fin 16, v (BitVec.ofFin x) :=
  (Equiv.sum_comp BitVec.equivFin.toEquiv.symm v).symm

theorem linear_eq_fin (v : Vector) (i : Fin 4) :
    linear v i = ∑ x : Fin 16, coord (BitVec.ofFin x) i * v (BitVec.ofFin x) :=
  (Equiv.sum_comp BitVec.equivFin.toEquiv.symm (fun x => coord x i * v x)).symm

theorem quadratic_eq_fin (v : Vector) (i j : Fin 4) :
    quadratic v i j = ∑ x : Fin 16, coord (BitVec.ofFin x) i * coord (BitVec.ofFin x) j * v (BitVec.ofFin x) :=
  (Equiv.sum_comp BitVec.equivFin.toEquiv.symm (fun x => coord x i * coord x j * v x)).symm

def weighted (w : Vector) : Vector →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ x : BitVec 4, w x * v x
  map_add' v u := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring

def second : Submodule (ZMod 2) Vector :=
  (weighted 1).ker ⊓ ⨅ i : Fin 4, (weighted fun x => coord x i).ker

def third : Submodule (ZMod 2) Vector :=
  second ⊓ ⨅ i : Fin 4, ⨅ j : Fin 4, (weighted fun x => coord x i * coord x j).ker

def augmentation (M : Submodule (ZMod 2) Vector) : Submodule (ZMod 2) Vector :=
  Submodule.span (ZMod 2) (Set.range fun p : BitVec 4 × M => delta p.1 p.2.val)

def Stable (M : Submodule (ZMod 2) Vector) : Prop :=
  ∀ a : BitVec 4, ∀ v ∈ M, (fun x => v (a ^^^ x)) ∈ M

theorem mem_second (v : Vector) : v ∈ second ↔ total v = 0 ∧ ∀ i, linear v i = 0 := by
  simp only [second, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    total, linear, weighted, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply, one_mul]

theorem mem_third (v : Vector) : v ∈ third ↔ v ∈ second ∧ ∀ i j, quadratic v i j = 0 := by
  simp only [third, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    quadratic, weighted, LinearMap.coe_mk, AddHom.coe_mk]

private theorem p426_add_self_eq_zero (x : ZMod 2) : x + x = 0 := by
  calc
    x + x = (1 + 1) * x := by ring
    _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 by decide, zero_mul]

theorem coord_xor (a x : BitVec 4) (i : Fin 4) :
    coord (a ^^^ x) i = coord a i + coord x i := by
  cases ha : a.getLsbD i.val <;> cases hx : x.getLsbD i.val <;>
    simp only [coord, BitVec.getLsbD_xor, ha, hx] <;> decide

private def p426_xorEquiv (a : BitVec 4) : BitVec 4 ≃ BitVec 4 where
  toFun x := a ^^^ x
  invFun x := a ^^^ x
  left_inv x := by simp [← BitVec.xor_assoc]
  right_inv x := by simp [← BitVec.xor_assoc]

set_option maxHeartbeats 1200000 in
private theorem p426_weighted_delta (a : BitVec 4) (v w : Vector) :
    (∑ x : BitVec 4, w x * delta a v x) =
      ∑ x : BitVec 4, (w (a ^^^ x) + w x) * v x := by
  have h := (Equiv.sum_comp (p426_xorEquiv a) (fun x : BitVec 4 => w x * v (a ^^^ x))).symm
  change (∑ x, w x * v (a ^^^ x)) = ∑ x, w (a ^^^ x) * v (a ^^^ (a ^^^ x)) at h
  simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h
  rw [show (∑ x : BitVec 4, w x * delta a v x) =
      (∑ x : BitVec 4, w x * v (a ^^^ x)) + ∑ x : BitVec 4, w x * v x by
      simp only [delta, mul_add, Finset.sum_add_distrib], h]
  simp only [add_mul, Finset.sum_add_distrib]

@[simp]
theorem total_delta (a : BitVec 4) (v : Vector) : total (delta a v) = 0 := by
  rw [total]
  simp only [delta, Finset.sum_add_distrib]
  rw [show (∑ x : BitVec 4, v (a ^^^ x)) = ∑ x : BitVec 4, v x from
    Equiv.sum_comp (p426_xorEquiv a) v]
  exact p426_add_self_eq_zero _

theorem linear_delta (a : BitVec 4) (v : Vector) (i : Fin 4) :
    linear (delta a v) i = coord a i * total v := by
  rw [linear, p426_weighted_delta, total, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [coord_xor, add_assoc, p426_add_self_eq_zero, add_zero]

theorem quadratic_delta (a : BitVec 4) (v : Vector) (i j : Fin 4) :
    quadratic (delta a v) i j =
      coord a i * linear v j + coord a j * linear v i +
        coord a i * coord a j * total v := by
  rw [quadratic, p426_weighted_delta]
  simp only [linear, total, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [coord_xor]
  have h := p426_add_self_eq_zero (coord x i * coord x j)
  calc
    _ = (coord a i * (coord x j * v x) + coord a j * (coord x i * v x) +
      coord a i * coord a j * v x) + (coord x i * coord x j + coord x i * coord x j) * v x := by
        ring
    _ = _ := by rw [h, zero_mul, add_zero]

theorem quadratic_add (v w : Vector) (i j : Fin 4) :
    quadratic (v + w) i j = quadratic v i j + quadratic w i j := by
  simp [quadratic, mul_add, Finset.sum_add_distrib]

theorem delta_mem_third_of_mem_second {v : Vector} (hv : v ∈ second) (a : BitVec 4) :
    delta a v ∈ third := by
  obtain ⟨ht, hl⟩ := (mem_second v).mp hv
  apply (mem_third _).mpr
  refine ⟨(mem_second _).mpr ⟨total_delta _ _, fun i => ?_⟩, fun i j => ?_⟩
  · rw [linear_delta, ht, mul_zero]
  · simp [quadratic_delta, ht, hl]

theorem augmentation_second_le_third : augmentation second ≤ third := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,v⟩,rfl⟩
  exact delta_mem_third_of_mem_second v.property a

def coordCode (m : Fin 4 → ZMod 2) : BitVec 4 :=
  BitVec.ofBoolListLE [decide (m 0 = 1), decide (m 1 = 1), decide (m 2 = 1), decide (m 3 = 1)]

theorem coord_coordCode : ∀ (m : Fin 4 → ZMod 2) (i : Fin 4), coord (coordCode m) i = m i := by
  decide +kernel

private theorem p426_coord_zero : ∀ i : Fin 4, coord 0 i = 0 := by decide +kernel

private theorem p426_exists_nonzero_coord : ∀ a : BitVec 4,
    a ≠ 0 → ∃ i : Fin 4, coord a i ≠ 0 := by decide +kernel

private theorem total_eq_zero_of_delta_mem_second {a : BitVec 4} (ha : a ≠ 0) {v : Vector}
    (hv : delta a v ∈ second) : total v = 0 := by
  obtain ⟨i, hi⟩ := p426_exists_nonzero_coord a ha
  have h := ((mem_second (delta a v)).mp hv).2 i
  rw [linear_delta] at h
  have hOne : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide +kernel
  simpa only [hOne _ hi, one_mul] using h

private def p426_wedge (a b : BitVec 4) (i j : Fin 4) : ZMod 2 :=
  coord a i * coord b j + coord a j * coord b i

private def p426_det (a b c : BitVec 4) (i j k : Fin 4) : ZMod 2 :=
  coord a i * p426_wedge b c j k + coord a j * p426_wedge b c i k + coord a k * p426_wedge b c i j

private theorem p426_det_repeated (a m : BitVec 4) (i j k : Fin 4) : p426_det a a m i j k = 0 := by
  unfold p426_det p426_wedge
  calc
    _ = (coord a i * coord a j * coord m k + coord a i * coord a j * coord m k) +
        (coord a i * coord a k * coord m j + coord a i * coord a k * coord m j) +
        (coord a j * coord a k * coord m i + coord a j * coord a k * coord m i) := by ring
    _ = _ := by simp only [p426_add_self_eq_zero, add_zero]

private theorem p426_det_of_wedge_pair (a b m n : BitVec 4)
    (h : ∀ i j, p426_wedge b m i j + p426_wedge a n i j = 0) (i j k : Fin 4) :
    p426_det a b m i j k = 0 := by
  have hm (i j : Fin 4) : p426_wedge b m i j = p426_wedge a n i j := by
    rw [← add_zero (p426_wedge b m i j), ← p426_add_self_eq_zero (p426_wedge a n i j), ← add_assoc, h, zero_add]
  simpa only [p426_det, hm] using p426_det_repeated a n i j k

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem p426_mem_plane_of_det_zero : ∀ a b m : BitVec 4,
    a ≠ 0 → b ≠ 0 → a ≠ b →
    p426_det a b m 0 1 2 = 0 → p426_det a b m 0 1 3 = 0 →
    p426_det a b m 0 2 3 = 0 → p426_det a b m 1 2 3 = 0 →
    m = 0 ∨ m = a ∨ m = b ∨ m = a ^^^ b := by decide +kernel

set_option maxRecDepth 12000 in
private theorem mem_line_of_wedge_zero : ∀ a m : BitVec 4,
    a ≠ 0 →
    p426_wedge a m 0 1 = 0 → p426_wedge a m 0 2 = 0 → p426_wedge a m 0 3 = 0 →
    p426_wedge a m 1 2 = 0 → p426_wedge a m 1 3 = 0 → p426_wedge a m 2 3 = 0 →
    m = 0 ∨ m = a := by decide +kernel

private theorem p426_wedge_zero (a : BitVec 4) (i j : Fin 4) : p426_wedge a 0 i j = 0 := by
  simp only [p426_wedge, p426_coord_zero, mul_zero, add_zero]

private theorem p426_wedge_self (a : BitVec 4) (i j : Fin 4) : p426_wedge a a i j = 0 := by
  unfold p426_wedge
  rw [mul_comm (coord a j), p426_add_self_eq_zero]

private theorem p426_wedge_of_pair_relations (a b c m n p : BitVec 4)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : a ^^^ b ≠ c)
    (h₁ : ∀ i j, p426_wedge b m i j + p426_wedge a n i j = 0)
    (h₂ : ∀ i j, p426_wedge c m i j + p426_wedge a p i j = 0) :
    ∀ i j, p426_wedge a m i j = 0 := by
  have hba : b ≠ a ^^^ c := fun h => habc (by
    simpa [← BitVec.xor_assoc] using congrArg (fun x => a ^^^ x) h)
  have hxor : a ^^^ b ≠ a ^^^ c := fun h => hbc ((BitVec.xor_right_inj a).mp h)
  have hmb := p426_mem_plane_of_det_zero a b m ha hb hab
    (p426_det_of_wedge_pair a b m n h₁ 0 1 2) (p426_det_of_wedge_pair a b m n h₁ 0 1 3)
    (p426_det_of_wedge_pair a b m n h₁ 0 2 3) (p426_det_of_wedge_pair a b m n h₁ 1 2 3)
  have hmc := p426_mem_plane_of_det_zero a c m ha hc hac
    (p426_det_of_wedge_pair a c m p h₂ 0 1 2) (p426_det_of_wedge_pair a c m p h₂ 0 1 3)
    (p426_det_of_wedge_pair a c m p h₂ 0 2 3) (p426_det_of_wedge_pair a c m p h₂ 1 2 3)
  have hm : m = 0 ∨ m = a := by
    rcases hmb with h | h | rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
    · rcases hmc with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hbc h).elim
      · exact (hba h).elim
    · rcases hmc with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (habc h).elim
      · exact (hxor h).elim
  rcases hm with rfl | rfl
  · exact p426_wedge_zero _
  · exact p426_wedge_self _

theorem mem_second_of_two_deltas_mem_third (a b : BitVec 4)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (v : Vector)
    (hv₁ : delta a v ∈ third) (hv₂ : delta b v ∈ third) : v ∈ second := by
  have ht := total_eq_zero_of_delta_mem_second ha ((mem_third _).mp hv₁).1
  have hw (d : BitVec 4) (hd : delta d v ∈ third) (i j : Fin 4) :
      p426_wedge d (coordCode (linear v)) i j = 0 := by
    simpa only [quadratic_delta, ht, mul_zero, add_zero, p426_wedge, coord_coordCode] using
      (mem_third _).mp hd |>.2 i j
  have h₁ := mem_line_of_wedge_zero a (coordCode (linear v)) ha
    (hw a hv₁ 0 1) (hw a hv₁ 0 2) (hw a hv₁ 0 3) (hw a hv₁ 1 2) (hw a hv₁ 1 3) (hw a hv₁ 2 3)
  have h₂ := mem_line_of_wedge_zero b (coordCode (linear v)) hb
    (hw b hv₂ 0 1) (hw b hv₂ 0 2) (hw b hv₂ 0 3) (hw b hv₂ 1 2) (hw b hv₂ 1 3) (hw b hv₂ 2 3)
  have hz : coordCode (linear v) = 0 := h₁.elim id fun h => h₂.resolve_right (fun h' => hab (h.symm.trans h'))
  refine (mem_second _).mpr ⟨ht, fun i => ?_⟩
  rw [← coord_coordCode (linear v) i, hz, p426_coord_zero]

theorem square_mem_third_of_mixed (a b c : BitVec 4)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : a ^^^ b ≠ c)
    (u v w : Vector) (hu : delta a u ∈ second) (hv : delta b v ∈ second) (hw : delta c w ∈ second)
    (h₁ : delta b u + delta a v ∈ third) (h₂ : delta c u + delta a w ∈ third) :
    delta a u ∈ third := by
  have htu := total_eq_zero_of_delta_mem_second ha hu
  have htv := total_eq_zero_of_delta_mem_second hb hv
  have htw := total_eq_zero_of_delta_mem_second hc hw
  have h := p426_wedge_of_pair_relations a b c (coordCode (linear u)) (coordCode (linear v))
    (coordCode (linear w)) ha hb hc hab hac hbc habc
  have h₁' : ∀ i j, p426_wedge b (coordCode (linear u)) i j + p426_wedge a (coordCode (linear v)) i j = 0 := by
    intro i j
    simpa only [p426_wedge, coord_coordCode, quadratic_add, quadratic_delta, htu, htv, mul_zero, add_zero] using
      (mem_third _).mp h₁ |>.2 i j
  have h₂' : ∀ i j, p426_wedge c (coordCode (linear u)) i j + p426_wedge a (coordCode (linear w)) i j = 0 := by
    intro i j
    simpa only [p426_wedge, coord_coordCode, quadratic_add, quadratic_delta, htu, htw, mul_zero, add_zero] using
      (mem_third _).mp h₂ |>.2 i j
  refine (mem_third _).mpr ⟨hu, fun i j => ?_⟩
  simpa only [p426_wedge, coord_coordCode, quadratic_delta, htu, mul_zero, add_zero] using h h₁' h₂' i j

end Erdos1162.ElementarySixteenMoment
end M426

section M432
open scoped BigOperators

namespace Erdos1162.ElementarySixteenCoordinates

abbrev Vector := BitVec 4 → ZMod 2

local instance : Fintype (BitVec 4) :=
  Fintype.ofEquiv (Fin (2 ^ 4)) BitVec.equivFin.toEquiv.symm

def mask (a : Fin 16) : BitVec 4 := ![15, 7, 11, 13, 14, 3, 5, 6, 9, 10, 12, 1, 2, 4, 8, 0] a

def maskIndex (b : BitVec 4) : Fin 16 :=
  ![15, 11, 12, 5, 13, 6, 7, 1, 14, 8, 9, 2, 10, 3, 4, 0] b.toFin

@[simp] theorem maskIndex_mask : ∀ a, maskIndex (mask a) = a := by decide +kernel

private theorem mask_maskIndex_check :
    ∀ b : Fin 16, mask (maskIndex (BitVec.ofFin b)) = BitVec.ofFin b := by decide +kernel

@[simp] theorem mask_maskIndex (b : BitVec 4) : mask (maskIndex b) = b :=
  mask_maskIndex_check b.toFin

def bitSupport (b : BitVec 4) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => b.getLsbD i.val = true)

def face (a : Fin 16) : Finset (Fin 4) := bitSupport (mask a)

def unitBit (i : Fin 4) : BitVec 4 := BitVec.ofNat 4 (2 ^ i.val)

def eraseBit (i : Fin 4) (a : Fin 16) : Fin 16 := maskIndex (mask a &&& ~~~unitBit i)

def insertBit (i : Fin 4) (a : Fin 16) : Fin 16 := maskIndex (mask a ||| unitBit i)

theorem face_eraseBit : ∀ (i : Fin 4) (a : Fin 16),
    face (eraseBit i a) = (face a).erase i := by decide +kernel

private theorem lt_of_face_ssubset : ∀ (a b : Fin 16), face a ⊆ face b → a ≠ b → b < a := by
  decide +kernel

def displacement (g : BitVec 4) : Vector →ₗ[ZMod 2] Vector where
  toFun v x := v (g ^^^ x) + v x
  map_add' v w := by
    funext x
    exact add_add_add_comm (v (g ^^^ x)) (w (g ^^^ x)) (v x) (w x)
  map_smul' r v := by
    funext x
    exact (mul_add r (v (g ^^^ x)) (v x)).symm

@[simp] theorem displacement_apply (g : BitVec 4) (v : Vector) (x : BitVec 4) :
    displacement g v x = v (g ^^^ x) + v x := rfl

def rowWeight (a : Fin 16) (x : BitVec 4) : ZMod 2 :=
  if face a ⊆ bitSupport x then 1 else 0

def C : Vector →ₗ[ZMod 2] (Fin 16 → ZMod 2) where
  toFun v a := ∑ x : BitVec 4, rowWeight a x * v x
  map_add' v w := by
    funext a
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    exact mul_left_comm ..

theorem C_apply (v : Vector) (a : Fin 16) :
    C v a = ∑ x : BitVec 4, if face a ⊆ bitSupport x then v x else 0 := by
  change (∑ x : BitVec 4, rowWeight a x * v x) = _
  apply Finset.sum_congr rfl
  intro x _
  simp only [rowWeight, ite_mul, zero_mul, one_mul]

theorem C_injective : Function.Injective C := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  classical
  by_contra hn
  let active := Finset.univ.filter (fun a : Fin 16 => v (mask a) ≠ 0)
  have hactive : active.Nonempty := by
    have hex : ∃ x : BitVec 4, v x ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    obtain ⟨x, hx⟩ := hex
    exact ⟨maskIndex x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩⟩
  let a := active.min' hactive
  have ha : v (mask a) ≠ 0 := (Finset.mem_filter.mp (active.min'_mem hactive)).2
  have hsum : C v a = v (mask a) := by
    rw [C_apply]
    calc
      _ = (if face a ⊆ bitSupport (mask a) then v (mask a) else 0) := by
        apply Fintype.sum_eq_single (mask a)
        intro x hx
        by_cases hs : face a ⊆ bitSupport x
        · simp only [ite_eq_left hs]
          by_contra hnonzero
          have hb : maskIndex x ∈ active :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hnonzero⟩
          have hle : a ≤ maskIndex x := active.min'_le (maskIndex x) hb
          have hne : a ≠ maskIndex x := by
            intro h
            apply hx
            simpa using (congrArg mask h).symm
          have hlt := lt_of_face_ssubset a (maskIndex x) (by simpa [face] using hs) hne
          exact (not_lt_of_ge hle) hlt
        · simp only [ite_eq_right hs]
      _ = v (mask a) := by simp [face]
  exact ha (hsum.symm.trans (congrFun hv a))

private theorem rowDisplacement_check : ∀ (i : Fin 4) (a b : Fin 16),
    rowWeight a (unitBit i ^^^ BitVec.ofFin b) + rowWeight a (BitVec.ofFin b) =
      if i ∈ face a then rowWeight (eraseBit i a) (BitVec.ofFin b) else 0 := by
  decide +kernel

private theorem rowDisplacement (i : Fin 4) (a : Fin 16) (x : BitVec 4) :
    rowWeight a (unitBit i ^^^ x) + rowWeight a x =
      if i ∈ face a then rowWeight (eraseBit i a) x else 0 :=
  rowDisplacement_check i a x.toFin

theorem C_displacement_unit (i : Fin 4) (v : Vector) (a : Fin 16) :
    C (displacement (unitBit i) v) a = if i ∈ face a then C v (eraseBit i a) else 0 := by
  let e : BitVec 4 ≃ BitVec 4 :=
    Function.Involutive.toPerm (fun x => unitBit i ^^^ x) (by
      intro x
      simp [← BitVec.xor_assoc])
  have hsum : (∑ x : BitVec 4, rowWeight a x * v (unitBit i ^^^ x)) =
      ∑ x : BitVec 4, rowWeight a (unitBit i ^^^ x) * v x := by
    apply (Fintype.sum_equiv e _ _ _)
    intro x
    change rowWeight a x * v (unitBit i ^^^ x) =
      rowWeight a (unitBit i ^^^ (unitBit i ^^^ x)) * v (unitBit i ^^^ x)
    simp [← BitVec.xor_assoc]
  change (∑ x : BitVec 4, rowWeight a x * displacement (unitBit i) v x) = _
  simp only [displacement_apply, mul_add, Finset.sum_add_distrib, hsum]
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_mul, rowDisplacement]
  by_cases h : i ∈ face a <;> simp [C, h]

end Erdos1162.ElementarySixteenCoordinates
end M432

section M437
open scoped commutatorElement

namespace Erdos1162

private theorem commutator_eq_top_commutator_of_index_two {G : Type*} [Group G]
    (L : Subgroup G) [L.Normal] (hidx : L.index = 2) :
    commutator G = ⁅(⊤ : Subgroup G), L⁆ := by
  let D : Subgroup G := ⁅(⊤ : Subgroup G), L⁆
  have hDL : D ≤ L := Subgroup.commutator_le_right _ _
  let q := QuotientGroup.mk' D
  let r := QuotientGroup.map D L (MonoidHom.id G) (by simpa only [Subgroup.comap_id] using hDL)
  have hcentral : r.ker ≤ Subgroup.center (G ⧸ D) := by
    rw [show r.ker = L.map q by simp only [r, q, QuotientGroup.ker_map, Subgroup.comap_id]]
    rintro _ ⟨l, hl, rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective D y
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hl)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic (G ⧸ L) := isCyclic_of_prime_card hidx
  let : IsMulCommutative (G ⧸ D) := r.isMulCommutative_of_isCyclic_of_ker_le_center hcentral
  apply le_antisymm _ (Subgroup.commutator_mono le_rfl le_top)
  change commutator G ≤ D
  simpa only [q, QuotientGroup.ker_mk'] using Group.Abelianization.commutator_le_ker q

theorem center_inf_ker_card_mul_commutator_eq_of_center_map_index_two
    {G H : Type*} [Group G] [Finite G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) [IsMulCommutative f.ker]
    (hidx : ((Subgroup.center G).map f).index = 2) :
    Nat.card (Subgroup.center G ⊓ f.ker : Subgroup G) * Nat.card (commutator G) =
      Nat.card f.ker := by
  let Z := Subgroup.center G
  let K := f.ker
  let L := (Z.map f).comap f
  let : (Z.map f).Normal := Subgroup.Normal.map inferInstance f hf
  let : L.Normal := Subgroup.Normal.comap inferInstance f
  have hLidx : L.index = 2 := (Subgroup.index_comap_of_surjective (Z.map f) hf).trans hidx
  obtain ⟨u, _, hu⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hLidx
  let x := u⁻¹
  have hcases (a : G) : a ∈ L ∨ ∃ b ∈ L, a = b * x := by
    rcases hu a with h | h
    · exact Or.inr ⟨a * u, h, (mul_inv_cancel_right a u).symm⟩
    · exact Or.inl h
  have hKL : K ≤ L := by
    intro k hk
    change f k ∈ Z.map f
    rw [show f k = 1 from hk]
    exact (Z.map f).one_mem
  have hfactor (a : G) (ha : a ∈ L) : ∃ z ∈ Z, ∃ k ∈ K, a = z * k := by
    obtain ⟨z, hz, he⟩ := ha
    refine ⟨z, hz, z⁻¹ * a, ?_, (mul_inv_cancel_left z a).symm⟩
    change f (z⁻¹ * a) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  have hKcomm {a b : G} (ha : a ∈ K) (hb : b ∈ K) : Commute a b :=
    congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : K) ⟨b, hb⟩)
  have hKLcomm {a b : G} (ha : a ∈ K) (hb : b ∈ L) : Commute a b := by
    obtain ⟨z, hz, k, hk, rfl⟩ := hfactor b hb
    exact (show Commute a z from Subgroup.mem_center_iff.mp hz a).mul_right (hKcomm ha hk)
  have hLLcomm {a b : G} (ha : a ∈ L) (hb : b ∈ L) : Commute a b := by
    obtain ⟨z, hz, k, hk, rfl⟩ := hfactor a ha
    exact (show Commute b z from Subgroup.mem_center_iff.mp hz b).symm.mul_left (hKLcomm hk hb)
  have hδK {a : G} (ha : a ∈ K) : ⁅x, a⁆ ∈ K := by
    change f ⁅x, a⁆ = 1
    rw [map_commutatorElement, show f a = 1 from ha, commutatorElement_one_right]
  let δ : K →* G := by
    refine { toFun := fun a => ⁅x, (a : G)⁆, map_one' := ?_, map_mul' := ?_ }
    · exact commutatorElement_one_right x
    · intro a b
      change ⁅x, (a : G) * (b : G)⁆ = ⁅x, (a : G)⁆ * ⁅x, (b : G)⁆
      calc
        _ = ⁅x, (a : G)⁆ * ((a : G) * ⁅x, (b : G)⁆ * (a : G)⁻¹) := by
          rw [commutatorElement_mul_right_eq_mul_conj]
          simp only [mul_assoc]
        _ = _ := by rw [(hKcomm a.property (hδK b.property)).eq, mul_inv_cancel_right]
  have hδL (a : G) (ha : a ∈ L) : ⁅x, a⁆ ∈ δ.range := by
    obtain ⟨z, hz, k, hk, rfl⟩ := hfactor a ha
    refine ⟨⟨k, hk⟩, ?_⟩
    change ⁅x, k⁆ = ⁅x, z * k⁆
    rw [commutatorElement_mul_right_eq_mul_conj,
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz x), one_mul,
      (Subgroup.mem_center_iff.mp hz ⁅x, k⁆).symm, mul_inv_cancel_right]
  have hD : δ.range = commutator G := by
    apply le_antisymm
    · rintro _ ⟨k, rfl⟩
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top k.val)
    · rw [commutator_eq_top_commutator_of_index_two L hLidx, Subgroup.commutator_le]
      intro g _ l hl
      rcases hcases g with hg | ⟨a, ha, rfl⟩
      · rw [commutatorElement_eq_one_iff_commute.mpr (hLLcomm hg hl)]
        exact δ.range.one_mem
      · have hc : ⁅x, l⁆ ∈ L := Subgroup.commutator_le_right _ _
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) hl)
        rw [commutatorElement_mul_left_eq_conj_mul,
          commutatorElement_eq_one_iff_commute.mpr (hLLcomm ha hl), mul_one,
          (hLLcomm ha hc).eq, mul_inv_cancel_right]
        exact hδL l hl
  have hker : δ.ker = (Z ⊓ K).subgroupOf K := by
    ext k
    change ⁅x, (k : G)⁆ = 1 ↔ (k : G) ∈ Z ⊓ K
    constructor
    · intro hk
      refine ⟨Subgroup.mem_center_iff.mpr (fun g => ?_), k.property⟩
      rcases hcases g with hg | ⟨a, ha, rfl⟩
      · exact (hKLcomm k.property hg).symm.eq
      · exact ((hKLcomm k.property ha).symm.mul_left
          (commutatorElement_eq_one_iff_commute.mp hk)).eq
    · intro hk
      exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hk.1 x)
  have hcard := Subgroup.card_ker_mul_card_range δ
  rw [hker, hD, Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv] at hcard
  exact hcard

end Erdos1162
end M437

section M471
namespace Erdos1162

variable {G : Type*} [Group G] [Finite G] {p b : ℕ}

def SubgroupGrowth (G : Type*) [Group G] (p : ℕ) : Prop :=
  ∀ ⦃A B : Subgroup G⦄, A < B → p * Nat.card A ≤ Nat.card B

private lemma many_choices (hp : 2 ≤ p) (hlo : p ^ b ≤ Nat.card G)
    (grow : SubgroupGrowth G p) (hb : 0 < b) (A : Subgroup G) :
    p ^ (b - 1) ≤ Nat.card {y : G // A = ⊤ ∨ y ∉ A} := by
  classical
  let := Fintype.ofFinite G
  by_cases hA : A = ⊤
  · have hc : Nat.card {y : G // A = ⊤ ∨ y ∉ A} = Nat.card G :=
      Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => Or.inl hA))
    rw [hc]
    exact (Nat.pow_le_pow_right (by omega : 0 < p) (Nat.sub_le b 1)).trans hlo
  · have hproper : A < ⊤ := lt_top_iff_ne_top.mpr hA
    have hsize : 2 * Nat.card A ≤ Nat.card G := by
      simpa only [Subgroup.card_top] using (Nat.mul_le_mul_right (Nat.card A) hp).trans (grow hproper)
    have htwice : 2 * p ^ (b - 1) ≤ Nat.card G := calc
      _ ≤ p * p ^ (b - 1) := Nat.mul_le_mul_right _ hp
      _ = p ^ b := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hb]
      _ ≤ _ := hlo
    have hadd : Nat.card {y : G // y ∉ A} + Nat.card A = Nat.card G := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
      exact Nat.sub_add_cancel (Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun x => x ∈ A)))
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => or_iff_right hA))]
    omega

private abbrev TupleGroup {k : ℕ} (f : Fin k → G) := Subgroup.closure (Set.range f)

private abbrev LargeTuple (G : Type*) [Group G] (p k : ℕ) :=
  {f : Fin k → G // p ^ k ≤ Nat.card (TupleGroup f)}

omit [Finite G] in
private lemma large_cons (hp : 2 ≤ p) (hlo : p ^ b ≤ Nat.card G) (grow : SubgroupGrowth G p)
    {k : ℕ} (hk : k < b)
    (f : LargeTuple G p k) {y : G} (hy : TupleGroup f.1 = ⊤ ∨ y ∉ TupleGroup f.1) :
    p ^ (k + 1) ≤ Nat.card (TupleGroup (Fin.cons y f.1)) := by
  let A := TupleGroup f.1
  let B := TupleGroup (Fin.cons y f.1)
  have hle : A ≤ B := by
    apply Subgroup.closure_mono
    rw [Fin.range_cons]
    exact Set.subset_insert _ _
  change p ^ (k + 1) ≤ Nat.card B
  rcases hy with h | h
  · have hB : B = ⊤ := top_unique (h ▸ hle)
    rw [hB, Subgroup.card_top]
    exact (Nat.pow_le_pow_right (by omega : 0 < p) hk).trans hlo
  · have hyB : y ∈ B := Subgroup.subset_closure ⟨0, Fin.cons_zero _ _⟩
    have hlt : A < B := lt_of_le_of_ne hle fun he => h (show y ∈ A from he.symm ▸ hyB)
    calc p ^ (k + 1) = p * p ^ k := by rw [pow_succ, mul_comm]
      _ ≤ p * Nat.card A := Nat.mul_le_mul_left _ f.2
      _ ≤ Nat.card B := grow hlt

private lemma large_count_step (hp : 2 ≤ p) (hlo : p ^ b ≤ Nat.card G) (grow : SubgroupGrowth G p)
    {k : ℕ} (hk : k < b) :
    Nat.card (LargeTuple G p k) * p ^ (b - 1) ≤ Nat.card (LargeTuple G p (k + 1)) := by
  classical
  let := Fintype.ofFinite (LargeTuple G p k)
  let choices := fun (f : LargeTuple G p k) => {y : G // TupleGroup f.1 = ⊤ ∨ y ∉ TupleGroup f.1}
  let append : (f : LargeTuple G p k) × choices f → LargeTuple G p (k + 1) :=
    fun ⟨f, y⟩ => ⟨Fin.cons y.1 f.1, large_cons hp hlo grow hk f y.2⟩
  have hinj : Function.Injective append := by
    rintro ⟨f, y⟩ ⟨f', y'⟩ he
    have he' := congrArg Subtype.val he
    have hff : f = f' := by
      apply Subtype.ext
      funext i
      exact congrFun he' i.succ
    subst f'
    have hyy : y = y' := Subtype.ext (congrFun he' 0)
    cases hyy
    rfl
  calc
    _ = ∑ _ : LargeTuple G p k, p ^ (b - 1) := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ f : LargeTuple G p k, Nat.card (choices f) := Finset.sum_le_sum fun f _ =>
      many_choices hp hlo grow (by omega) (TupleGroup f.1)
    _ = Nat.card ((f : LargeTuple G p k) × choices f) := Nat.card_sigma.symm
    _ ≤ _ := Nat.card_le_card_of_injective append hinj

theorem generatingTuples_card_lower_of_growth (hp : 2 ≤ p)
    (hlo : p ^ b ≤ Nat.card G) (hhi : Nat.card G < p ^ (b + 1))
    (grow : SubgroupGrowth G p) :
    p ^ (b * (b - 1)) ≤ Nat.card {f : Fin b → G // Subgroup.closure (Set.range f) = ⊤} := by
  have hcount (k : ℕ) (hk : k ≤ b) : (p ^ (b - 1)) ^ k ≤ Nat.card (LargeTuple G p k) := by
    induction k with
    | zero =>
      let f : Fin 0 → G := Fin.elim0
      have hf : p ^ 0 ≤ Nat.card (TupleGroup f) := by
        rw [pow_zero]
        have hpos := Nat.card_pos (α := TupleGroup f)
        omega
      let : Nonempty (LargeTuple G p 0) := ⟨f, hf⟩
      rw [pow_zero]
      have hpos := Nat.card_pos (α := LargeTuple G p 0)
      omega
    | succ k ih =>
      rw [pow_succ]
      exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (large_count_step hp hlo grow hk)
  have he : LargeTuple G p b ≃ {f : Fin b → G // Subgroup.closure (Set.range f) = ⊤} := by
    apply Equiv.subtypeEquivRight
    intro f
    constructor
    · intro h
      by_contra hproper
      have hg := grow (lt_top_iff_ne_top.mpr hproper)
      rw [Subgroup.card_top] at hg
      have hlarge := (Nat.mul_le_mul_left p h).trans hg
      rw [mul_comm, ← pow_succ] at hlarge
      omega
    · intro hf
      rw [show TupleGroup f = ⊤ from hf, Subgroup.card_top]
      exact hlo
  calc p ^ (b * (b - 1)) = (p ^ (b - 1)) ^ b := by rw [← pow_mul, Nat.mul_comm]
       _ ≤ Nat.card (LargeTuple G p b) := hcount b le_rfl
       _ = _ := Nat.card_congr he

end Erdos1162
end M471

section M476
namespace Erdos1162

open Subgroup

theorem exists_finset_two_pow_card_le_closure_image_eq_top {K ι : Type*} [Group K] [Finite K]
    (g : ι → K) (hg : Subgroup.closure (Set.range g) = ⊤) :
    ∃ Y : Finset ι, 2 ^ Y.card ≤ Nat.card K ∧ Subgroup.closure (g '' Y) = ⊤ := by
  classical

  suffices h : ∀ H : Subgroup K, ∃ Y : Finset ι,
      2 ^ Y.card * Nat.card H ≤ Nat.card K ∧ H ⊔ Subgroup.closure (g '' Y) = ⊤ by
    obtain ⟨Y, hY, hYt⟩ := h ⊥
    exact ⟨Y, by simpa using hY, by simpa using hYt⟩
  refine fun H => WellFoundedGT.induction (motive := fun H : Subgroup K => ∃ Y : Finset ι,
    2 ^ Y.card * Nat.card H ≤ Nat.card K ∧ H ⊔ Subgroup.closure (g '' Y) = ⊤) H fun H ih => ?_
  by_cases hH : H = ⊤
  · exact ⟨∅, by simp [hH], by simp [hH]⟩
  obtain ⟨i, hi⟩ : ∃ i, g i ∉ H := by
    by_contra! h
    exact hH (eq_top_iff.mpr (by rw [← hg]; exact (closure_le H).mpr (Set.range_subset_iff.mpr h)))
  have hlt : H < H ⊔ zpowers (g i) :=
    lt_of_le_of_ne le_sup_left fun h => hi (by rw [h]; exact mem_sup_right (mem_zpowers (g i)))
  obtain ⟨Y, hY, hYt⟩ := ih _ hlt

  have hr := relIndex_mul_relIndex ⊥ H (H ⊔ zpowers (g i)) bot_le hlt.le
  rw [relIndex_bot_left, relIndex_bot_left] at hr
  have h0 : H.relIndex (H ⊔ zpowers (g i)) ≠ 0 := (H.subgroupOf _).index_ne_zero_of_finite
  have h1 : H.relIndex (H ⊔ zpowers (g i)) ≠ 1 := fun h => hlt.not_ge (relIndex_eq_one.mp h)
  refine ⟨insert i Y, ?_, ?_⟩
  · calc 2 ^ (insert i Y).card * Nat.card H ≤ 2 ^ (Y.card + 1) * Nat.card H :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Finset.card_insert_le i Y))
      _ = 2 ^ Y.card * (2 * Nat.card H) := by ring
      _ ≤ 2 ^ Y.card * Nat.card ↥(H ⊔ zpowers (g i)) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [← hr, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ Nat.card K := hY
  · rw [eq_top_iff, ← hYt]
    refine sup_le (sup_le le_sup_left ?_) (le_sup_of_le_right (Subgroup.closure_mono ?_))
    · exact zpowers_le.mpr (mem_sup_right (subset_closure ⟨i, by simp, rfl⟩))
    · exact Set.image_mono (by simp)

theorem exists_fin_log_closure_range_comp_eq_top {K ι : Type*} [Group K] [Finite K] [Nonempty ι]
    (g : ι → K) (hg : Subgroup.closure (Set.range g) = ⊤) :
    ∃ u : Fin (Nat.log 2 (Nat.card K)) → ι, Subgroup.closure (Set.range (g ∘ u)) = ⊤ := by
  classical
  obtain ⟨Y, hY, hYt⟩ := exists_finset_two_pow_card_le_closure_image_eq_top g hg
  have hYl : Y.card ≤ Nat.log 2 (Nat.card K) := Nat.le_log_of_pow_le one_lt_two hY

  refine ⟨fun j => if h : (j : ℕ) < Y.card then (Y.equivFin.symm ⟨j, h⟩ : ι)
    else Classical.arbitrary ι, ?_⟩
  rw [eq_top_iff, ← hYt]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨i, hi, rfl⟩
  refine ⟨⟨Y.equivFin ⟨i, hi⟩, (Y.equivFin ⟨i, hi⟩).2.trans_le hYl⟩, ?_⟩
  simp

theorem exists_finset_closure_eq_top_subsingleton_coordinates {G I : Type*} [Group G] [Finite G]
    [Finite I] {P : I → Type*} [∀ i, Group (P i)] [∀ i, Finite (P i)]
    (π : G →* ((i : I) → P i)) (hπ : Function.Surjective π) :
    ∃ S : Finset G, S.card ≤ Nat.log 2 (Nat.card G) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
      ∀ x ∈ S, {i | π x i ≠ 1}.Subsingleton := by
  classical
  have := Fintype.ofFinite I

  obtain ⟨A, hA, hAt⟩ :=
    exists_finset_two_pow_card_le_closure_image_eq_top (fun x : π.ker => x) (by simp)

  choose B hB hBt using fun i =>
    exists_finset_two_pow_card_le_closure_image_eq_top (fun y : P i => y) (by simp)
  choose c hc using fun i (y : P i) => hπ (Pi.mulSingle i y)
  refine ⟨A.image (↑) ∪ Finset.univ.biUnion fun i => (B i).image (c i), ?_, ?_, ?_⟩
  · apply Nat.le_log_of_pow_le one_lt_two
    have hcard : Nat.card π.ker * ∏ i, Nat.card (P i) = Nat.card G := by
      rw [← Nat.card_pi, ← π.ker.card_mul_index, index_ker, MonoidHom.range_eq_top.mpr hπ,
        card_top]
    calc 2 ^ (A.image (↑) ∪ Finset.univ.biUnion fun i => (B i).image (c i)).card
        ≤ 2 ^ (A.card + ∑ i, (B i).card) := by
          refine Nat.pow_le_pow_right two_pos ((Finset.card_union_le _ _).trans ?_)
          refine Nat.add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans ?_)
          exact Finset.sum_le_sum fun i _ => Finset.card_image_le
      _ = 2 ^ A.card * ∏ i, 2 ^ (B i).card := by rw [pow_add, Finset.prod_pow_eq_pow_sum]
      _ ≤ Nat.card π.ker * ∏ i, Nat.card (P i) :=
          Nat.mul_le_mul hA (Finset.prod_le_prod fun i _ => hB i)
      _ = Nat.card G := hcard
  · set L := Subgroup.closure ((A.image (↑) ∪ Finset.univ.biUnion fun i => (B i).image (c i) :
      Finset G) : Set G)

    have hker : π.ker ≤ L := by
      intro z hz
      have hz' : (⟨z, hz⟩ : π.ker) ∈ Subgroup.closure ((fun x : π.ker => x) '' A) := hAt ▸ mem_top _
      have hzL := mem_map_of_mem π.ker.subtype hz'
      rw [MonoidHom.map_closure] at hzL
      refine Subgroup.closure_mono ?_ hzL
      rintro _ ⟨w, ⟨w', hw', rfl⟩, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw'))
    have hmap : L.map π = ⊤ := by
      rw [eq_top_iff]
      intro z _
      refine pi_mem_of_mulSingle_mem z fun i => ?_
      have hz : z i ∈ Subgroup.closure ((fun y : P i => y) '' B i) := hBt i ▸ mem_top _
      have hzL := mem_map_of_mem (MonoidHom.mulSingle P i) hz
      rw [MonoidHom.map_closure] at hzL
      refine (closure_le _).mpr ?_ hzL
      rintro _ ⟨w, ⟨w', hw', rfl⟩, rfl⟩
      refine mem_map.mpr ⟨c i w', subset_closure ?_, hc i w'⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hw'⟩))
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, hyx⟩ := mem_map.mp (hmap.symm ▸ mem_top (π x) : π x ∈ L.map π)
    have hyx' : y⁻¹ * x ∈ L := hker (by rw [MonoidHom.mem_ker, map_mul, map_inv, hyx,
      inv_mul_cancel])
    simpa using mul_mem hy hyx'
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
      have hw : π w = 1 := w.2
      simp [hw]
    · obtain ⟨i, -, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
      refine (Set.subsingleton_singleton (a := i)).anti fun j hj => ?_
      have hj' : π (c i y) j ≠ 1 := hj
      rw [hc i y] at hj'
      rw [Set.mem_singleton_iff]
      by_contra hji
      exact hj' (Pi.mulSingle_eq_of_ne hji y)

end Erdos1162
end M476

section M481
namespace Erdos1162

variable {Ω : Type*} [DecidableEq Ω]

inductive IsGreedyPeeling (ρ : Ω → Finset Ω → ℝ) : Finset Ω → List Ω → Prop

  | nil : IsGreedyPeeling ρ ∅ []

  | cons {T : Finset Ω} {a : Ω} {l : List Ω} (ha : a ∈ T) (hmax : ∀ b ∈ T, ρ b T ≤ ρ a T)
      (hl : IsGreedyPeeling ρ (T.erase a) l) : IsGreedyPeeling ρ T (a :: l)

namespace IsGreedyPeeling

variable {ρ : Ω → Finset Ω → ℝ} {T : Finset Ω} {l : List Ω}

theorem cons_iff {a : Ω} :
    IsGreedyPeeling ρ T (a :: l) ↔
      a ∈ T ∧ (∀ b ∈ T, ρ b T ≤ ρ a T) ∧ IsGreedyPeeling ρ (T.erase a) l := by
  constructor
  · rintro (_ | ⟨ha, hmax, hl⟩)
    exact ⟨ha, hmax, hl⟩
  · rintro ⟨ha, hmax, hl⟩
    exact cons ha hmax hl

theorem toFinset_eq (h : IsGreedyPeeling ρ T l) : l.toFinset = T := by
  induction h with
  | nil => rfl
  | cons ha _ _ ih => rw [List.toFinset_cons, ih, Finset.insert_erase ha]

theorem nodup (h : IsGreedyPeeling ρ T l) : l.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons T a l _ _ hl ih =>
    refine List.nodup_cons.mpr ⟨fun hal => Finset.notMem_erase a T ?_, ih⟩
    rw [← hl.toFinset_eq]
    exact List.mem_toFinset.mpr hal

theorem length_eq (h : IsGreedyPeeling ρ T l) : l.length = T.card := by
  rw [← h.toFinset_eq, List.toFinset_card_of_nodup h.nodup]

theorem drop (h : IsGreedyPeeling ρ T l) (k : ℕ) :
    IsGreedyPeeling ρ (l.drop k).toFinset (l.drop k) := by
  induction h generalizing k with
  | nil => simpa using nil
  | cons ha hmax hl ih =>
    cases k with
    | zero =>
      rw [List.drop_zero, (cons ha hmax hl).toFinset_eq]
      exact cons ha hmax hl
    | succ k => exact ih k

theorem score_le (h : IsGreedyPeeling ρ T l) {k : ℕ} (hk : k < l.length) {b : Ω}
    (hb : b ∈ (l.drop k).toFinset) :
    ρ b (l.drop k).toFinset ≤ ρ l[k] (l.drop k).toFinset := by
  have hd := h.drop k
  rw [List.drop_eq_getElem_cons hk] at hd hb ⊢
  exact (cons_iff.mp hd).2.1 b hb

theorem exists_perm_ofFn_eq_reverse {t : ℕ} {ρ : Fin t → Finset (Fin t) → ℝ}
    {l : List (Fin t)} (h : IsGreedyPeeling ρ Finset.univ l) :
    ∃ σ : Equiv.Perm (Fin t), List.ofFn σ = l.reverse := by
  have hlen : l.reverse.length = t := by
    rw [List.length_reverse, h.length_eq, Finset.card_univ, Fintype.card_fin]
  let f : Fin t → Fin t := fun k => l.reverse[(k : ℕ)]'(hlen.symm ▸ k.2)
  have hf : Function.Injective f := fun i j hij =>
    Fin.ext ((List.nodup_reverse.mpr h.nodup).getElem_inj_iff.mp hij)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i h₁ h₂ => ?_
  rw [List.getElem_ofFn]
  rfl

end IsGreedyPeeling

theorem exists_isGreedyPeeling (ρ : Ω → Finset Ω → ℝ) (T : Finset Ω) :
    ∃ l, IsGreedyPeeling ρ T l := by
  by_contra hT

  obtain ⟨M, hM, hmin⟩ :=
    wellFounded_lt.has_min {S : Finset Ω | ¬∃ l, IsGreedyPeeling ρ S l} ⟨T, hT⟩
  have hM' : ¬∃ l, IsGreedyPeeling ρ M l := hM

  have hne : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => hM' ⟨[], by rw [h]; exact .nil⟩
  obtain ⟨a, ha, hmax⟩ := M.exists_max_image (fun b => ρ b M) hne

  obtain ⟨l, hl⟩ : ∃ l, IsGreedyPeeling ρ (M.erase a) l := by
    by_contra hl
    exact hmin _ hl (Finset.erase_ssubset ha)
  exact hM' ⟨a :: l, .cons ha hmax hl⟩

end Erdos1162
end M481

section M486
namespace Erdos1162

open MulAction

variable {G Y : Type*} [Group G] [MulAction G Y]

theorem three_le_card_of_odd [Nontrivial G] [FaithfulSMul G Y] [IsPretransitive G Y]
    [Nonempty Y] (hG : Odd (Nat.card G)) : 3 ≤ Nat.card Y := by
  obtain ⟨y⟩ := ‹Nonempty Y›

  have hY : Odd (Nat.card Y) := by
    rw [← index_stabilizer_of_transitive G y]
    exact hG.of_dvd_nat (stabilizer G y).index_dvd_card

  have h1 : Nat.card Y ≠ 1 := by
    intro h
    have : Subsingleton Y := (Nat.card_eq_one_iff_unique.mp h).1
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact hg (eq_of_smul_eq_smul fun z : Y => Subsingleton.elim (g • z) ((1 : G) • z))
  obtain ⟨k, hk⟩ := hY
  omega

theorem card_dvd_three_of_odd [FaithfulSMul G Y] (hG : Odd (Nat.card G))
    (hY : Nat.card Y = 3) : Nat.card G ∣ 3 := by
  have : Finite Y := Nat.finite_of_card_ne_zero (by omega)

  have hinj : Function.Injective (toPermHom G Y) := by
    rw [coe_toPermHom]
    exact toPerm_injective
  have h6 := Subgroup.card_dvd_of_injective (toPermHom G Y) hinj
  rw [Nat.card_perm, hY, show (3 : ℕ).factorial = 2 * 3 from rfl] at h6
  exact hG.coprime_two_right.dvd_of_dvd_mul_left h6

theorem card_subgroup_eq_three_of_odd [FaithfulSMul G Y] (hG : Odd (Nat.card G))
    (hY : Nat.card Y = 3) {H : Subgroup G} (hH : H ≠ ⊥) : Nat.card H = 3 := by
  rcases (Nat.dvd_prime Nat.prime_three).mp
      ((Subgroup.card_subgroup_dvd_card H).trans (card_dvd_three_of_odd hG hY)) with h | h
  · exact absurd (Subgroup.card_eq_one.mp h) hH
  · exact h

end Erdos1162
end M486

section M509
namespace Erdos1162

abbrev OddSubdirectFamily {ι : Type*} (F : ι → Type*) [∀ i, Group (F i)] :=
  {S : Subgroup (∀ i, F i) //
    (∀ i, Function.Surjective (fun s : S => s.val i)) ∧ Group.IsNilpotent S}

end Erdos1162
end M509

section M519
namespace Erdos1162

variable {J : Type*} [Fintype J] [LinearOrder J]

def tableauEnergy (c n r : J → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (· < i), (c i - c j) * n j * r i

theorem sum_eq_sum_add_mul_tableauEnergy (C : ℝ) (c n r : J → ℝ) :
    ∑ i, (C * c i * n i + ∑ j ∈ Finset.univ.filter (· < i), (C * c i - C * c j) * n j) * r i =
      ∑ i, C * c i * n i * r i + C * tableauEnergy c n r := by
  rw [tableauEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, add_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_le_mul_add_of_tableauEnergy_le {C X Y : ℝ} {c n r : J → ℝ} (hC : 0 ≤ C)
    (hX : ∑ i, C * c i * n i * r i ≤ X) (hY : tableauEnergy c n r ≤ Y) :
    ∑ i, (C * c i * n i + ∑ j ∈ Finset.univ.filter (· < i), (C * c i - C * c j) * n j) * r i ≤
      C * Y + X := by
  rw [sum_eq_sum_add_mul_tableauEnergy]
  linarith [mul_le_mul_of_nonneg_left hY hC]

private theorem mul_le_sq_div_four (x y : ℝ) : x * y ≤ (x + y) ^ 2 / 4 := by
  nlinarith [sq_nonneg (x - y)]

omit [Fintype J] in

private theorem sum_sum_sub_mul_le_mul_sub {c n : J → ℝ} (hc0 : ∀ i, 0 ≤ c i)
    (hc1 : ∀ i, c i ≤ 1) (hn : ∀ i, 0 ≤ n i) (s : Finset J) :
    ∑ i ∈ s, ∑ j ∈ s.filter (· < i), (c i - c j) * n j * n i ≤
      (∑ i ∈ s, c i * n i) * (∑ i ∈ s, n i - ∑ i ∈ s, c i * n i) := by

  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)

    have hfa : (insert a s).filter (· < a) = s := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hj, hja⟩
        · exact absurd hja (lt_irrefl _)
        · exact hj
      · exact fun hj => ⟨Or.inr hj, ha j hj⟩
    have hrest : ∑ i ∈ s, ∑ j ∈ (insert a s).filter (· < i), (c i - c j) * n j * n i =
        ∑ i ∈ s, ∑ j ∈ s.filter (· < i), (c i - c j) * n j * n i :=
      Finset.sum_congr rfl fun i hi => by
        rw [Finset.filter_insert, ite_eq_right (not_lt.mpr (ha i hi).le)]

    have hnew : ∑ j ∈ s, (c a - c j) * n j * n a =
        n a * (c a * ∑ j ∈ s, n j - ∑ j ∈ s, c j * n j) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hX : 0 ≤ ∑ i ∈ s, c i * n i := Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) (hn i)
    rw [Finset.sum_insert has, Finset.sum_insert has, Finset.sum_insert has, hfa, hnew, hrest]
    nlinarith [mul_nonneg (mul_nonneg hX (hn a)) (sub_nonneg.2 (hc1 a)),
      mul_nonneg (mul_nonneg (hc0 a) (sub_nonneg.2 (hc1 a))) (mul_nonneg (hn a) (hn a))]

private theorem sum_sum_sub_mul_le {c n : J → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1)
    (hn : ∀ i, 0 ≤ n i) :
    ∑ i, ∑ j ∈ Finset.univ.filter (· < i), (c i - c j) * n j * n i ≤ (∑ i, n i) ^ 2 / 4 := by
  have h := sum_sum_sub_mul_le_mul_sub hc0 hc1 hn Finset.univ
  nlinarith [sq_nonneg (∑ i, n i - 2 * ∑ i, c i * n i)]

private theorem sum_sum_sub_mul_indicator_le (Z : Finset J) {h : ℝ} (hh : 0 ≤ h) {c n : J → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hn : ∀ i, 0 ≤ n i) (hcZ : ∀ i ∈ Z, c i = h) :
    ∑ i, ∑ j ∈ Finset.univ.filter (· < i), (c i - c j) * n j * (n i * if i ∈ Z then 1 else 0) ≤
      h * (∑ i, n i) ^ 2 / 4 := by
  have hz : ∀ i, 0 ≤ if i ∈ Z then n i else 0 := fun i => by
    split_ifs
    exacts [hn i, le_rfl]
  have hz' : ∀ i, 0 ≤ if i ∈ Z then 0 else n i := fun i => by
    split_ifs
    exacts [le_rfl, hn i]
  calc ∑ i, ∑ j ∈ Finset.univ.filter (· < i), (c i - c j) * n j * (n i * if i ∈ Z then 1 else 0)
      ≤ ∑ i, ∑ j, h * ((if i ∈ Z then n i else 0) * if j ∈ Z then 0 else n j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (Finset.sum_le_sum fun j _ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ => mul_nonneg hh (mul_nonneg (hz i) (hz' j)))

        by_cases hi : i ∈ Z
        · by_cases hj : j ∈ Z
          · simp [hi, hj, hcZ i hi, hcZ j hj]
          · simp only [hi, hj, ite_true, ite_false, mul_one, hcZ i hi]
            nlinarith [mul_nonneg (hc0 j) (mul_nonneg (hn j) (hn i))]
        · simp [hi]
    _ = h * ((∑ i, if i ∈ Z then n i else 0) * ∑ j, if j ∈ Z then 0 else n j) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ ≤ h * ((∑ i, (if i ∈ Z then n i else 0)) + ∑ j, if j ∈ Z then 0 else n j) ^ 2 / 4 := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_sq_div_four _ _) hh
    _ = h * (∑ i, n i) ^ 2 / 4 := by
        rw [← Finset.sum_add_distrib]
        congr 3
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

theorem tableauEnergy_le (Z : Finset J) {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h)
    {c n r : J → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hn : ∀ i, 0 ≤ n i)
    (hc : Monotone c) (hcZ : ∀ i ∈ Z, c i = h)
    (hr : ∀ i, r i ≤ a * n i + b * n i * if i ∈ Z then 1 else 0) :
    tableauEnergy c n r ≤ (a + h * b) / 4 * (∑ i, n i) ^ 2 := by
  have hQ := sum_sum_sub_mul_le hc0 hc1 hn
  have hQZ := sum_sum_sub_mul_indicator_le Z hh hc0 hn hcZ
  calc tableauEnergy c n r
      ≤ ∑ i, ∑ j ∈ Finset.univ.filter (· < i),
          (c i - c j) * n j * (a * n i + b * n i * if i ∈ Z then 1 else 0) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        have hji : j < i := (Finset.mem_filter.mp hj).2
        exact mul_le_mul_of_nonneg_left (hr i) (mul_nonneg (sub_nonneg.mpr (hc hji.le)) (hn j))
    _ = a * ∑ i, ∑ j ∈ Finset.univ.filter (· < i), (c i - c j) * n j * n i +
          b * ∑ i, ∑ j ∈ Finset.univ.filter (· < i),
            (c i - c j) * n j * (n i * if i ∈ Z then 1 else 0) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ a * ((∑ i, n i) ^ 2 / 4) + b * (h * (∑ i, n i) ^ 2 / 4) := add_le_add (mul_le_mul_of_nonneg_left hQ ha) (mul_le_mul_of_nonneg_left hQZ hb)
    _ = (a + h * b) / 4 * (∑ i, n i) ^ 2 := by ring

theorem tableauEnergy_le_sq_div_sixteen {c n r : J → ℝ} (hc0 : ∀ i, 0 ≤ c i)
    (hc1 : ∀ i, c i ≤ 1) (hn : ∀ i, 0 ≤ n i) (hc : Monotone c) (hr : ∀ i, r i ≤ n i / 4) :
    tableauEnergy c n r ≤ (∑ i, n i) ^ 2 / 16 := by
  have := tableauEnergy_le ∅ (a := 1 / 4) (b := 0) (h := 0) (by norm_num) le_rfl le_rfl hc0 hc1
    hn hc (by simp) fun i => (hr i).trans_eq (by simp; ring)
  linarith

theorem tableauEnergy_le_two_div_twentySeven_mul_sq (Z : Finset J) {c n r : J → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hn : ∀ i, 0 ≤ n i) (hc : Monotone c)
    (hcZ : ∀ i ∈ Z, c i = 2 / 3)
    (hr : ∀ i, r i ≤ 2 / 9 * n i + 1 / 9 * n i * if i ∈ Z then 1 else 0) :
    tableauEnergy c n r ≤ 2 / 27 * (∑ i, n i) ^ 2 := by
  have := tableauEnergy_le Z (by norm_num) (by norm_num) (by norm_num) hc0 hc1 hn hc hcZ hr
  linarith

end Erdos1162
end M519

section M565
namespace Erdos1162

abbrev ActiveOrbitCoordinates {I : Type} (F : I → Type) :=
  Σ i : {i : I // 1 < Nat.card (F i)}, F i.val

theorem card_activeOrbitCoordinates {I : Type} [Fintype I] (F : I → Type)
    [∀ i, Finite (F i)] :
    Nat.card (ActiveOrbitCoordinates F) =
      ∑ i, if 1 < Nat.card (F i) then Nat.card (F i) else 0 := by
  classical
  rw [Nat.card_sigma, ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter (fun i => 1 < Nat.card (F i)))
    (fun i => by simp) (fun i => Nat.card (F i))).symm

private theorem active_card_add_le_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (if 1 < a then a else 0) + (if 1 < b then b else 0) ≤ a * b := by
  by_cases hleft : 1 < a
  · by_cases hright : 1 < b
    · simpa only [ite_eq_left hleft, ite_eq_left hright] using add_le_mul hleft hright
    · have h : b = 1 := le_antisymm (Nat.le_of_not_lt hright) hb
      simp [h, hleft]
  · have h : a = 1 := le_antisymm (Nat.le_of_not_lt hleft) ha
    by_cases hright : 1 < b <;> simp [h, hright]

theorem activeOrbitCoordinates_degree_add_le {I : Type} [Fintype I] (L R : I → Type)
    [∀ i, Finite (L i)] [∀ i, Finite (R i)] [∀ i, Nonempty (L i)] [∀ i, Nonempty (R i)]
    {n : ℕ} (h : (∑ i, Nat.card (L i) * Nat.card (R i)) = n) :
    Nat.card (ActiveOrbitCoordinates L) + Nat.card (ActiveOrbitCoordinates R) ≤ n := by
  rw [card_activeOrbitCoordinates L, card_activeOrbitCoordinates R, ← Finset.sum_add_distrib, ← h]
  exact Finset.sum_le_sum (fun i _ => active_card_add_le_mul (Nat.card_pos (α := L i))
    (Nat.card_pos (α := R i)))

end Erdos1162
end M565

section M566
open Equiv
open scoped BigOperators

namespace Erdos1162

abbrev FactorLabels (b : ℕ) := Fin b → Fin (b+1) × Fin (b+1) × Fin (b+1)

def factorLabelEmbedding {a b : ℕ} (h : a ≤ b) : Fin a ↪ Fin (b+1) :=
  (Fin.castLEEmb h).trans (Fin.succEmb b)

theorem factorLabel_zero_fixed {a b : ℕ} (h : a ≤ b) (p : Perm (Fin a)) :
    p.viaEmbedding (factorLabelEmbedding h) 0 = 0 := by
  apply Perm.viaEmbedding_apply_of_notMem
  rintro ⟨x,hx⟩
  have hv := congrArg Fin.val hx
  change x.val+1 = 0 at hv
  omega

noncomputable def moveFactorLabel {b a d : ℕ} (h : a+d ≤ b)
    (p : Perm (Fin a)) (o : Perm (Fin d)) (z : Fin (b+1) × Fin (b+1) × Fin (b+1)) :
    Fin (b+1) × Fin (b+1) × Fin (b+1) :=
  (z.1,p.viaEmbedding (factorLabelEmbedding (by omega : a ≤ b)) z.2.1,
    o.viaEmbedding (factorLabelEmbedding (by omega : d ≤ b)) z.2.2)

structure FactorLabelChart {b a d : ℕ} (K : Subgroup (Perm (Fin b)))
    (B : Subgroup (Perm (Fin a))) (O : Subgroup (Perm (Fin d))) (h : a+d ≤ b) where
  labels : FactorLabels b
  labels_injective : Function.Injective labels
  pair : K →* B × O
  pair_surjective : Function.Surjective pair
  equivariant (g : K) (x : Fin b) :
    labels (g.val x) = moveFactorLabel h (pair g).1.val (pair g).2.val (labels x)

namespace FactorLabelChart

variable {b a d : ℕ} {K : Subgroup (Perm (Fin b))} {B : Subgroup (Perm (Fin a))}
    {O : Subgroup (Perm (Fin d))} {h : a+d ≤ b}

def ofSplit {P Q : Type*} [Group P] [Group Q] (split : K ≃* P × Q)
    (p : P →* B) (o : Q →* O) (hp : Function.Surjective p) (ho : Function.Surjective o)
    (labels : FactorLabels b) (hlabels : Function.Injective labels)
    (hequiv : ∀ g : K, ∀ x : Fin b, labels (g.val x) =
      moveFactorLabel h (p (split g).1).val (o (split g).2).val (labels x)) :
    FactorLabelChart K B O h where
  labels := labels
  labels_injective := hlabels
  pair := (p.prodMap o).comp split.toMonoidHom
  pair_surjective := (Function.Surjective.prodMap hp ho).comp split.surjective
  equivariant := hequiv

theorem mem_iff (C : FactorLabelChart K B O h) (f : Perm (Fin b)) : f ∈ K ↔
    ∃ (p : B) (o : O), ∀ x, C.labels (f x) = moveFactorLabel h p.val o.val (C.labels x) := by
  let labelAction (g : Perm (Fin b)) : FactorLabels b := C.labels ∘ ⇑g
  let factorAction (z : B × O) : FactorLabels b :=
    moveFactorLabel h z.1.val z.2.val ∘ C.labels
  have hequiv : labelAction ∘ (Subtype.val : K → Perm (Fin b)) = factorAction ∘ C.pair :=
    funext fun g => funext (C.equivariant g)
  have hrange : Set.range (labelAction ∘ (Subtype.val : K → Perm (Fin b))) =
      Set.range factorAction := by
    rw [hequiv,C.pair_surjective.range_comp]
  constructor
  · intro hf
    have hl : labelAction f ∈ Set.range (labelAction ∘ (Subtype.val : K → Perm (Fin b))) :=
      ⟨⟨f,hf⟩,rfl⟩
    rw [hrange] at hl
    obtain ⟨⟨p,o⟩,hp⟩ := hl
    exact ⟨p,o,congrFun hp.symm⟩
  · rintro ⟨p,o,hf⟩
    have hl : labelAction f ∈ Set.range factorAction := ⟨(p,o),(funext hf).symm⟩
    rw [← hrange] at hl
    obtain ⟨g,hg⟩ := hl
    have hi : Function.Injective labelAction :=
      C.labels_injective.comp_left.comp Equiv.coe_fn_injective
    exact hi hg ▸ g.property

theorem subgroup_eq {L : Subgroup (Perm (Fin b))} (C : FactorLabelChart K B O h)
    (D : FactorLabelChart L B O h) (he : C.labels = D.labels) : K = L := by
  ext f
  rw [C.mem_iff f,D.mem_iff f,he]

end FactorLabelChart

theorem factorLabels_card (b : ℕ) : Nat.card (FactorLabels b) = (b+1)^(3*b) := by
  let coordinates : (Fin (b+1) × Fin (b+1) × Fin (b+1)) ≃ (Fin 3 → Fin (b+1)) :=
    (Equiv.prodCongr (Equiv.refl _) (piFinTwoEquiv (fun _ => Fin (b+1))).symm).trans
      (Fin.consEquiv (fun _ => Fin (b+1)))
  let slots : FactorLabels b ≃ (Fin b × Fin 3 → Fin (b+1)) :=
    (Equiv.arrowCongr (Equiv.refl _) coordinates).trans (Equiv.curry _ _ _).symm
  rw [Nat.card_congr slots]
  simp only [Nat.card_fun,Nat.card_prod,Nat.card_fin,Nat.mul_comm b 3]

theorem subgroup_count_le_factor_labels (b : ℕ) (S : Subgroup (Perm (Fin b)) → Prop)
    (B O : (d : ℕ) → Subgroup (Perm (Fin d)) → Prop)
    (charts : ∀ K, S K → ∃ (a d : ℕ) (h : a+d ≤ b)
      (P : Subgroup (Perm (Fin a))) (Q : Subgroup (Perm (Fin d))),
      B a P ∧ O d Q ∧ Nonempty (FactorLabelChart K P Q h)) :
    Nat.card {K // S K} ≤ (b+1)^(3*b) *
      ∑ z ∈ (Finset.range (b+1) ×ˢ Finset.range (b+1)).filter (fun z => z.1+z.2 ≤ b),
        Nat.card {P // B z.1 P} * Nat.card {Q // O z.2 Q} := by
  classical
  let D := (Finset.range (b+1) ×ˢ Finset.range (b+1)).filter (fun z => z.1+z.2 ≤ b)
  let T := Σ z : D, {P // B z.val.1 P} × {Q // O z.val.2 Q}
  have budget (z : T) : z.1.val.1+z.1.val.2 ≤ b := (Finset.mem_filter.mp z.1.property).2
  have existsCode (K : {K // S K}) : ∃ z : T,
      Nonempty (FactorLabelChart K.val z.2.1.val z.2.2.val (budget z)) := by
    obtain ⟨a,d,h,P,Q,hP,hQ,C⟩ := charts K.val K.property
    have hd : (a,d) ∈ D := by
      simp only [D,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
      exact ⟨⟨by omega,by omega⟩,h⟩
    exact ⟨⟨⟨(a,d),hd⟩,⟨P,hP⟩,⟨Q,hQ⟩⟩,C⟩
  choose target chart using existsCode
  let code (K : {K // S K}) : T × FactorLabels b := (target K,(chart K).some.labels)
  have recover {K L : {K // S K}} {z w : T}
      (C : FactorLabelChart K.val z.2.1.val z.2.2.val (budget z))
      (C' : FactorLabelChart L.val w.2.1.val w.2.2.val (budget w))
      (he : (z,C.labels) = (w,C'.labels)) : K = L := by
    have hz : z = w := congrArg Prod.fst he
    subst w
    exact Subtype.ext (C.subgroup_eq C' (congrArg Prod.snd he))
  have hi : Function.Injective code := fun K L he => recover (chart K).some (chart L).some he
  have hc := Nat.card_le_card_of_injective code hi
  rw [Nat.card_prod,factorLabels_card,Nat.mul_comm] at hc
  apply hc.trans_eq
  congr 1
  change Nat.card T = ∑ z ∈ D, Nat.card {P // B z.1 P} * Nat.card {Q // O z.2 Q}
  rw [Nat.card_sigma,Finset.univ_eq_attach]
  simp_rw [Nat.card_prod]
  exact Finset.sum_attach D (fun z => Nat.card {P // B z.1 P} * Nat.card {Q // O z.2 Q})

end Erdos1162
end M566

section M569
open scoped BigOperators

namespace Erdos1162

theorem bounded_nilpotent_count_of_factor_counts {total binary odd : ℕ → ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hBinary : ∀ b, (binary b:ℝ) ≤ (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 (b+2)))
    (hOdd : ∀ b, (odd b:ℝ) ≤ (2:ℝ)^((b:ℝ)^2/16 + B*b*Real.logb 2 (b+2)))
    (hLabels : ∀ b, total b ≤ (b+1)^(3*b) *
      ∑ d ∈ (Finset.range (b+1) ×ˢ Finset.range (b+1)).filter (fun d => d.1+d.2 ≤ b),
        binary d.1 * odd d.2)
    (b : ℕ) :
    (total b:ℝ) ≤ (2:ℝ)^((b:ℝ)^2/16 + (A+B+5)*b*Real.logb 2 (b+2)) := by
  classical
  let D := (Finset.range (b+1) ×ˢ Finset.range (b+1)).filter (fun d => d.1+d.2 ≤ b)
  let L (j : ℕ) := Real.logb 2 ((j:ℝ)+2)
  let E := (b:ℝ)^2/16+(A+B)*b*L b
  have hL (j : ℕ) : 0 ≤ L j := by
    exact Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hmono {i j : ℕ} (h : i ≤ j) : L i ≤ L j := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast Nat.add_le_add_right h 2
  have hterm (a d : ℕ) (had : a+d ≤ b) : (binary a:ℝ)*odd d ≤ (2:ℝ)^E := by
    have ht : (a:ℝ)+(d:ℝ) ≤ b := by exact_mod_cast had
    have hquad : (a:ℝ)^2+(d:ℝ)^2 ≤ (b:ℝ)^2 := by
      nlinarith only [pow_le_pow_left₀ (by positivity) ht 2,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) d)]
    have hba : A*(a:ℝ)*L a ≤ (A+B)*(a:ℝ)*L b := by
      apply mul_le_mul _ (hmono (by omega)) (hL a) (by positivity)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity)
    have hbd : B*(d:ℝ)*L d ≤ (A+B)*(d:ℝ)*L b := by
      apply mul_le_mul _ (hmono (by omega)) (hL d) (by positivity)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity)
    have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (add_nonneg hA hB)) (hL b)
    apply (mul_le_mul (hBinary a) (hOdd d) (by positivity) (by positivity)).trans
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    change (a:ℝ)^2/16 + A*a*L a + ((d:ℝ)^2/16 + B*d*L d) ≤ E
    dsimp only [E]
    nlinarith only [hquad,hba,hbd,hs]
  have hcard : D.card ≤ (b+1)^2 := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    simp only [Finset.card_product,Finset.card_range,pow_two]
  have hsum : ∑ d ∈ D, (binary d.1:ℝ)*odd d.2 ≤ ((b:ℝ)+1)^2*(2:ℝ)^E := by
    calc
      _ ≤ ∑ _d ∈ D, (2:ℝ)^E :=
        Finset.sum_le_sum fun d hd => hterm d.1 d.2 (Finset.mem_filter.mp hd).2
      _ = (D.card:ℝ)*(2:ℝ)^E := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hcost : ((b:ℝ)+1)^(3*b+2) ≤ (2:ℝ)^(5*(b:ℝ)*L b) := by
    by_cases hb : b = 0
    · simp [hb]
    have hpow : 3*b+2 ≤ 5*b := by omega
    calc
      _ ≤ ((b:ℝ)+2)^(3*b+2) := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ ((b:ℝ)+2)^(5*b) :=
        pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) b]) hpow
      _ = _ := by
        rw [mul_comm (5*(b:ℝ)),Real.rpow_mul (by norm_num),
          show (2:ℝ)^L b = (b:ℝ)+2 from Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
          show 5*(b:ℝ) = ((5*b:ℕ):ℝ) by simp,Real.rpow_natCast]
  have h := hLabels b
  change total b ≤ (b+1)^(3*b)*∑ d ∈ D, binary d.1*odd d.2 at h
  calc
    _ ≤ ((b:ℝ)+1)^(3*b)*∑ d ∈ D, (binary d.1:ℝ)*odd d.2 := by exact_mod_cast h
    _ ≤ ((b:ℝ)+1)^(3*b)*(((b:ℝ)+1)^2*(2:ℝ)^E) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((b:ℝ)+1)^(3*b+2)*(2:ℝ)^E := by rw [pow_add,mul_assoc]
    _ ≤ (2:ℝ)^(5*(b:ℝ)*L b)*(2:ℝ)^E := mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 1
      dsimp [E,L]
      ring

end Erdos1162
end M569

section M577
namespace Erdos1162

open Subgroup

variable {G : Type*} [Group G]

private def coreClosures (cores : Set (Subgroup G)) (D : Subgroup G) (j : ℕ) :
    Set (Subgroup G) :=
  {H | ∃ K ∈ cores, K ≤ D ∧ ∃ S : Set G, S ⊆ D ∧ S.ncard ≤ j ∧ H = Subgroup.closure ((K : Set G) ∪ S)}

private lemma coreClosures_zero_subset [Finite G] (cores : Set (Subgroup G)) (D : Subgroup G) :
    coreClosures cores D 0 ⊆ cores := by
  rintro H ⟨K, hK, -, S, -, hS, rfl⟩
  rw [Nat.le_zero, Set.ncard_eq_zero] at hS
  rwa [hS, Set.union_empty, Subgroup.closure_eq]

private lemma coreClosures_succ_subset [Finite G] (cores : Set (Subgroup G)) (D : Subgroup G)
    (j : ℕ) :
    coreClosures cores D (j + 1) ⊆
      (fun x : Subgroup G × G => Subgroup.closure ((x.1 : Set G) ∪ {x.2})) ''
        (coreClosures cores D j ×ˢ (D : Set G)) := by
  rintro _ ⟨K, hK, hKD, S, hSD, hS, rfl⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · 
    refine ⟨(Subgroup.closure ((K : Set G) ∪ ∅), 1),
      ⟨⟨K, hK, hKD, ∅, Set.empty_subset _, by simp, rfl⟩, D.one_mem⟩, ?_⟩
    change Subgroup.closure (_ ∪ {1}) = _
    rw [Subgroup.closure_union, Subgroup.closure_eq, closure_singleton_one, sup_bot_eq]
  · 
    refine ⟨(Subgroup.closure ((K : Set G) ∪ (S \ {s})), s),
      ⟨⟨K, hK, hKD, S \ {s}, Set.sdiff_subset.trans hSD, ?_, rfl⟩, hSD hs⟩, ?_⟩
    · rw [Set.ncard_sdiff_singleton_of_mem hs]
      omega
    · change Subgroup.closure (_ ∪ {s}) = _
      rw [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.closure_union, Set.union_assoc, Set.sdiff_union_self,
        Set.union_singleton, Set.insert_eq_of_mem hs]

private lemma ncard_coreClosures_le [Finite G] (cores : Set (Subgroup G)) (D : Subgroup G)
    (j : ℕ) : (coreClosures cores D j).ncard ≤ cores.ncard * Nat.card D ^ j := by
  induction j with
  | zero => simpa using Set.ncard_le_ncard (coreClosures_zero_subset cores D)
  | succ j ih =>
    calc (coreClosures cores D (j + 1)).ncard
        ≤ ((fun x : Subgroup G × G => Subgroup.closure ((x.1 : Set G) ∪ {x.2})) ''
            (coreClosures cores D j ×ˢ (D : Set G))).ncard :=
          Set.ncard_le_ncard (coreClosures_succ_subset cores D j)
      _ ≤ (coreClosures cores D j ×ˢ (D : Set G)).ncard := Set.ncard_image_le
      _ = (coreClosures cores D j).ncard * Nat.card D := by
          rw [Set.ncard_prod, ← Nat.card_coe_set_eq (D : Set G)]
          rfl
      _ ≤ cores.ncard * Nat.card D ^ j * Nat.card D := Nat.mul_le_mul_right _ ih
      _ = cores.ncard * Nat.card D ^ (j + 1) := by rw [pow_succ, mul_assoc]

theorem card_le_card_mul_card_pow_of_eq_closure [Finite G] {ι : Type*} (D : Subgroup G)
    (cores : Set (Subgroup G)) (l : ℕ) {H : ι → Subgroup G} (hH : Function.Injective H)
    (hHD : ∀ i, H i ≤ D)
    (hgen : ∀ i, ∃ K ∈ cores, ∃ S : Set G, S.ncard ≤ l ∧ H i = Subgroup.closure ((K : Set G) ∪ S)) :
    Nat.card ι ≤ Nat.card cores * Nat.card D ^ l := by

  have hmem : ∀ i, H i ∈ coreClosures cores D l := by
    intro i
    obtain ⟨K, hK, S, hS, hHi⟩ := hgen i
    have hKS : (K : Set G) ∪ S ⊆ H i := by
      rw [hHi]
      exact subset_closure
    exact ⟨K, hK, fun x hx => hHD i (hKS (Or.inl hx)), S, fun x hx => hHD i (hKS (Or.inr hx)),
      hS, hHi⟩
  calc Nat.card ι
      ≤ Nat.card (coreClosures cores D l) := by
        refine Nat.card_le_card_of_injective (fun i => ⟨H i, hmem i⟩) fun i j h => ?_
        have h' := congrArg Subtype.val h
        exact hH h'
    _ = (coreClosures cores D l).ncard := Nat.card_coe_set_eq _
    _ ≤ cores.ncard * Nat.card D ^ l := ncard_coreClosures_le cores D l
    _ = Nat.card cores * Nat.card D ^ l := by rw [Nat.card_coe_set_eq]

end Erdos1162
end M577

section M580
namespace Erdos1162

variable {G H : Type*} [Group G] [Group H]

structure IsMinimalNormal (M : Subgroup G) : Prop where

  normal : M.Normal

  ne_bot : M ≠ ⊥

  eq_of_le : ∀ ⦃L : Subgroup G⦄, L.Normal → L ≠ ⊥ → L ≤ M → L = M

variable (G) in

def socle : Subgroup G :=
  sSup {M : Subgroup G | IsMinimalNormal M}

theorem IsMinimalNormal.le_socle {M : Subgroup G} (hM : IsMinimalNormal M) : M ≤ socle G :=
  le_sSup hM

theorem socle_le {X : Subgroup G} (h : ∀ M : Subgroup G, IsMinimalNormal M → M ≤ X) :
    socle G ≤ X :=
  sSup_le h

theorem IsMinimalNormal.map_eq_bot_or {M : Subgroup G} (hM : IsMinimalNormal M) {f : G →* H}
    (hf : Function.Surjective f) : M.map f = ⊥ ∨ IsMinimalNormal (M.map f) := by
  refine or_iff_not_imp_left.mpr fun hne => ⟨hM.normal.map f hf, hne, fun L hL hL₀ hLM => ?_⟩
  have hK : (L.comap f ⊓ M).Normal := by
    have := hM.normal
    have := hL.comap f
    infer_instance
  have hmap : (L.comap f ⊓ M).map f = L := by
    refine le_antisymm ((Subgroup.map_mono inf_le_left).trans (Subgroup.map_comap_le f L))
      fun l hl => ?_
    obtain ⟨m, hm, rfl⟩ := hLM hl
    exact ⟨m, ⟨hl, hm⟩, rfl⟩
  have hK₀ : L.comap f ⊓ M ≠ ⊥ := by
    rintro h
    rw [h, Subgroup.map_bot] at hmap
    exact hL₀ hmap.symm
  rw [← hmap, hM.eq_of_le hK hK₀ inf_le_right]

theorem IsMinimalNormal.map_mulEquiv {M : Subgroup G} (hM : IsMinimalNormal M) (e : G ≃* H) :
    IsMinimalNormal (M.map (e : G →* H)) :=
  (hM.map_eq_bot_or e.surjective).resolve_left fun h =>
    hM.ne_bot ((Subgroup.map_eq_bot_iff_of_injective M e.injective).mp h)

theorem map_socle_le_socle {f : G →* H} (hf : Function.Surjective f) :
    (socle G).map f ≤ socle H := by
  rw [Subgroup.map_le_iff_le_comap]
  refine socle_le fun M hM => Subgroup.map_le_iff_le_comap.mp ?_
  rcases hM.map_eq_bot_or hf with h | h
  · exact h.le.trans bot_le
  · exact h.le_socle

theorem map_socle_mulEquiv (e : G ≃* H) : (socle G).map (e : G →* H) = socle H := by
  refine le_antisymm (map_socle_le_socle e.surjective) ?_
  rw [Subgroup.map_equiv_eq_comap_symm, ← Subgroup.map_le_iff_le_comap]
  exact map_socle_le_socle e.symm.surjective

variable (G) in

instance characteristic_socle : (socle G).Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr fun e => map_socle_mulEquiv e

variable (G) in

instance normal_socle : (socle G).Normal :=
  inferInstance

instance normal_map_subtype_socle (N : Subgroup G) [N.Normal] :
    ((socle N).map N.subtype).Normal where
  conj_mem x hx g := by
    obtain ⟨s, hs, rfl⟩ := hx
    refine ⟨MulAut.conjNormal g s, ?_, MulAut.conjNormal_apply g s⟩
    rw [← map_socle_mulEquiv (MulAut.conjNormal g)]
    exact ⟨s, hs, rfl⟩

theorem exists_isMinimalNormal_le_of_ne_bot [Finite G] {N : Subgroup G} (hN : N.Normal)
    (hN₀ : N ≠ ⊥) : ∃ M : Subgroup G, IsMinimalNormal M ∧ M ≤ N := by

  suffices h : ∀ (c : ℕ) (N : Subgroup G), Nat.card N = c → N.Normal → N ≠ ⊥ →
      ∃ M : Subgroup G, IsMinimalNormal M ∧ M ≤ N from h _ N rfl hN hN₀
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro N hc hN hN₀
    by_cases hmin : IsMinimalNormal N
    · exact ⟨N, hmin, le_rfl⟩
    have hL : ∃ L : Subgroup G, L.Normal ∧ L ≠ ⊥ ∧ L < N := by
      by_contra hno
      exact hmin ⟨hN, hN₀, fun L hL hL₀ hLN =>
        by_contra fun hne => hno ⟨L, hL, hL₀, lt_of_le_of_ne hLN hne⟩⟩
    obtain ⟨L, hL, hL₀, hLN⟩ := hL
    obtain ⟨M, hM, hML⟩ := ih (Nat.card L) (hc ▸ Subgroup.card_lt_of_lt hLN) L rfl hL hL₀
    exact ⟨M, hM, hML.trans hLN.le⟩

theorem bot_lt_socle [Finite G] [Nontrivial G] : ⊥ < socle G := by
  obtain ⟨M, hM, -⟩ :=
    exists_isMinimalNormal_le_of_ne_bot (N := (⊤ : Subgroup G)) inferInstance top_ne_bot
  exact bot_lt_iff_ne_bot.mpr fun h => hM.ne_bot (le_bot_iff.mp (hM.le_socle.trans h.le))

end Erdos1162
end M580

section M589
namespace Erdos1162

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

noncomputable def isotypicMultiplicity (c : isotypicComponents R M) : ℕ :=
  (Module.length R (c : Submodule R M)).toNat

theorem isotypicMultiplicity_eq_of_linearEquiv (c : isotypicComponents R M) {S : Type*}
    [AddCommGroup S] [Module R S] [IsSimpleModule R S] {n : ℕ}
    (e : (c : Submodule R M) ≃ₗ[R] (Fin n → S)) : isotypicMultiplicity c = n := by
  simp [isotypicMultiplicity, e.length_eq]

theorem nonempty_linearEquiv_pi_isotypicMultiplicity [Finite M] [IsSemisimpleModule R M]
    (c : isotypicComponents R M) {S : Submodule R M} [IsSimpleModule R S]
    (hS : S ≤ c) : Nonempty ((c : Submodule R M) ≃ₗ[R] (Fin (isotypicMultiplicity c) → S)) := by
  have hiso : IsIsotypicOfType R (c : Submodule R M) S := by
    rw [eq_isotypicComponent_of_le c.2 hS]
    exact IsIsotypicOfType.isotypicComponent R M S
  obtain ⟨n, ⟨e⟩⟩ := hiso.linearEquiv_fun
  rw [isotypicMultiplicity_eq_of_linearEquiv c e]
  exact ⟨e⟩

theorem isotypicMultiplicity_pos [Finite M] [IsSemisimpleModule R M]
    (c : isotypicComponents R M) : 0 < isotypicMultiplicity c := by
  obtain ⟨S, hS, hc⟩ := c.2
  have hle : S ≤ c := by
    rw [hc]
    exact S.le_isotypicComponent
  obtain ⟨e⟩ := nonempty_linearEquiv_pi_isotypicMultiplicity c hle
  refine Nat.pos_of_ne_zero fun h => ?_
  have : IsEmpty (Fin (isotypicMultiplicity c)) := by
    rw [h]
    infer_instance
  exact not_subsingleton (c : Submodule R M) e.toEquiv.subsingleton

variable (R M) in

structure IsotypicConstituents where
  constituent : isotypicComponents R M → Submodule R M
  isSimpleModule_constituent (c : isotypicComponents R M) : IsSimpleModule R (constituent c)
  constituent_le (c : isotypicComponents R M) : constituent c ≤ c
  linearEquiv (c : isotypicComponents R M) :
    (c : Submodule R M) ≃ₗ[R] (Fin (isotypicMultiplicity c) → ↥(constituent c))

instance IsotypicConstituents.instIsSimpleModule {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (I : IsotypicConstituents R M) (c : isotypicComponents R M) : IsSimpleModule R (I.constituent c) := I.isSimpleModule_constituent c

variable (R M) in

theorem nonempty_isotypicConstituents [Finite M] [IsSemisimpleModule R M] :
    Nonempty (IsotypicConstituents R M) := by
  choose S hS hc using fun c : isotypicComponents R M =>
    (c.2 : ∃ S : Submodule R M, IsSimpleModule R S ∧ (c : Submodule R M) = isotypicComponent R M S)
  have hle (c : isotypicComponents R M) : S c ≤ c := by
    rw [hc c]
    exact (S c).le_isotypicComponent
  exact ⟨{
    constituent := S
    isSimpleModule_constituent := hS
    constituent_le := hle
    linearEquiv := fun c =>
      have := hS c
      (nonempty_linearEquiv_pi_isotypicMultiplicity c (hle c)).some }⟩

variable (R M) in

def smallMultiplicityComponents (t : ℕ) : Set (isotypicComponents R M) :=
  {c | isotypicMultiplicity c ≤ t}

variable (R M) in

def largeMultiplicityComponents (t : ℕ) : Set (isotypicComponents R M) :=
  {c | t < isotypicMultiplicity c}

variable (R M) in

def smallMultiplicityPart (t : ℕ) : Submodule R M :=
  ⨆ c ∈ smallMultiplicityComponents R M t, (c : Submodule R M)

variable (R M) in

def largeMultiplicityPart (t : ℕ) : Submodule R M :=
  ⨆ c ∈ largeMultiplicityComponents R M t, (c : Submodule R M)

theorem le_smallMultiplicityPart {t : ℕ} {c : isotypicComponents R M}
    (hc : c ∈ smallMultiplicityComponents R M t) :
    (c : Submodule R M) ≤ smallMultiplicityPart R M t :=
  le_iSup₂ (f := fun (c : isotypicComponents R M) (_ : c ∈ smallMultiplicityComponents R M t) =>
    (c : Submodule R M)) c hc

theorem le_largeMultiplicityPart {t : ℕ} {c : isotypicComponents R M}
    (hc : c ∈ largeMultiplicityComponents R M t) :
    (c : Submodule R M) ≤ largeMultiplicityPart R M t :=
  le_iSup₂ (f := fun (c : isotypicComponents R M) (_ : c ∈ largeMultiplicityComponents R M t) =>
    (c : Submodule R M)) c hc

variable (R M) in

theorem smallMultiplicityPart_sup_largeMultiplicityPart [IsSemisimpleModule R M] (t : ℕ) :
    smallMultiplicityPart R M t ⊔ largeMultiplicityPart R M t = ⊤ := by
  refine top_unique ((sSup_isotypicComponents R M).symm.trans_le (sSup_le fun m hm => ?_))
  by_cases h : isotypicMultiplicity (⟨m, hm⟩ : isotypicComponents R M) ≤ t
  · exact le_sup_of_le_left (le_smallMultiplicityPart (c := ⟨m, hm⟩) h)
  · exact le_sup_of_le_right (le_largeMultiplicityPart (c := ⟨m, hm⟩) (not_le.mp h))

theorem IsotypicConstituents.smul_eq_self_on_largeMultiplicityPart_iff
    (κ : IsotypicConstituents R M) (t : ℕ) (r : R) :
    (∀ x ∈ largeMultiplicityPart R M t, r • x = x) ↔
      ∀ c ∈ largeMultiplicityComponents R M t, ∀ s ∈ κ.constituent c, r • s = s := by
  constructor
  · intro h c hc s hs
    exact h s (le_largeMultiplicityPart hc (κ.constituent_le c hs))
  · intro h x hx
    have hcomp (c : isotypicComponents R M) (hc : c ∈ largeMultiplicityComponents R M t)
        (y : M) (hy : y ∈ (c : Submodule R M)) : r • y = y := by
      let e := κ.linearEquiv c
      have he : e (r • ⟨y, hy⟩) = e ⟨y, hy⟩ := by
        rw [map_smul]
        funext i
        exact Subtype.ext (h c hc _ (e ⟨y, hy⟩ i).2)
      exact congrArg Subtype.val (e.injective he)
    unfold largeMultiplicityPart at hx
    refine Submodule.iSup_induction _ (motive := fun x => r • x = x) hx (fun c y hy => ?_)
      (smul_zero r) (fun y z hy hz => by rw [smul_add, hy, hz])
    exact Submodule.iSup_induction _ (motive := fun x => r • x = x) hy
      (fun hc z hz => hcomp c hc z hz) (smul_zero r) (fun y z hy hz => by rw [smul_add, hy, hz])

end Erdos1162
end M589

section M599
namespace Erdos1162

private theorem p599_subgroup_eq_top_of_pairwise_full {ι : Type*} [Fintype ι]
    (S : ι → Type*) [∀ i, Group (S i)] [∀ i, Group.IsPerfect (S i)]
    (H : Subgroup (∀ i, S i))
    (hproj : ∀ i (x : S i), ∃ f ∈ H, f i = x)
    (hpair : ∀ i j, i ≠ j → ∀ x : S i, ∃ f ∈ H, f i = x ∧ f j = 1) :
    H = ⊤ := by
  classical
  let f (i : ι) : H →* S i := (Pi.evalMonoidHom S i).comp H.subtype
  have hnormal (s : Finset ι) : (s.inf fun j => (f j).ker).Normal := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty]
      infer_instance
    | insert j s _ ih =>
      rw [Finset.inf_insert]
      let : (s.inf fun j => (f j).ker).Normal := ih
      infer_instance
  have hfull (i : ι) (s : Finset ι) (hi : i ∉ s) :
      (s.inf fun j => (f j).ker).map (f i) = ⊤ := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty]
      apply Subgroup.map_top_of_surjective
      intro x
      obtain ⟨y,hy,he⟩ := hproj i x
      exact ⟨⟨y,hy⟩,he⟩
    | insert j s _ ih =>
      have hij : i ≠ j := fun h => hi (Finset.mem_insert.mpr (Or.inl h))
      have his : i ∉ s := fun h => hi (Finset.mem_insert.mpr (Or.inr h))
      have hj : (f j).ker.map (f i) = ⊤ := by
        apply top_unique
        intro x _
        obtain ⟨y,hy,hei,hej⟩ := hpair i j hij x
        exact ⟨⟨y,hy⟩,hej,hei⟩
      let K : Subgroup H := s.inf fun k => (f k).ker
      let : K.Normal := hnormal s
      have hK : K.map (f i) = ⊤ := ih his
      have hc : (⁅(f j).ker,K⁆ : Subgroup H).map (f i) = ⊤ := by
        rw [Subgroup.map_commutator,hj,hK,← commutator_def,Group.IsPerfect.commutator_eq_top]
      rw [Finset.inf_insert]
      apply top_unique
      rw [← hc]
      exact Subgroup.map_mono (Subgroup.commutator_le_inf _ _)
  apply top_unique
  intro x _
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  let A : Subgroup H := (Finset.univ.erase i).inf fun j => (f j).ker
  have hA : A.map (f i) = ⊤ := hfull i _ (Finset.notMem_erase i Finset.univ)
  have hx : x i ∈ A.map (f i) := hA ▸ Subgroup.mem_top _
  obtain ⟨y,hy,he⟩ := hx
  have hsingle : y.val = Pi.mulSingle i (x i) := by
    funext j
    by_cases hji : j = i
    · subst j
      rw [Pi.mulSingle_eq_same]
      exact he
    · rw [Pi.mulSingle_eq_of_ne hji]
      have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩
      exact (Finset.inf_le (f := fun k => (f k).ker) hj) hy
  rw [← hsingle]
  exact y.property

theorem bounded_perfect_product_rank_le {ι : Type*} [Finite ι] {B : ℕ} (S : ι → Type*)
    [∀ i, Group (S i)] [∀ i, Finite (S i)] [∀ i, Group.IsPerfect (S i)]
    (hB : ∀ i, Nat.card (S i) ≤ B) :
    Group.rank (∀ i, S i) ≤ 2*B*(Nat.log 2 (Nat.card ι+1)+1) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let (i : ι) : Fintype (S i) := Fintype.ofFinite _
  let k := Nat.log 2 (Nat.card ι+1)+1
  have hk : 0 < k := Nat.succ_pos _
  let code : ι ↪ (Fin k → Bool) := (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← Nat.card_eq_fintype_card]
    exact (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self (by decide) _).le)).some
  let index (i : ι) : S i ↪ Fin B := (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact hB i)).some
  let value (i : ι) (j : Fin B) : S i :=
    if h : ∃ x, index i x = j then h.choose else 1
  have hvalue (i : ι) (x : S i) : value i (index i x) = x := by
    dsimp only [value]
    split
    · rename_i h
      exact (index i).injective h.choose_spec
    · rename_i h
      exact False.elim (h ⟨x,rfl⟩)
  let t (l : (Fin k × Bool) × Fin B) (i : ι) : S i :=
    if code i l.1.1 = l.1.2 then value i l.2 else 1
  let A := Finset.univ.image t
  let H := Subgroup.closure (A : Set (∀ i, S i))
  have ht (l : (Fin k × Bool) × Fin B) : t l ∈ H :=
    Subgroup.subset_closure (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩)
  have hproj (i : ι) (x : S i) : ∃ f ∈ H, f i = x := by
    let b : Fin k := ⟨0,hk⟩
    refine ⟨t ((b,code i b),index i x),ht _,?_⟩
    simp [t,hvalue]
  have hpair (i j : ι) (hij : i ≠ j) (x : S i) :
      ∃ f ∈ H, f i = x ∧ f j = 1 := by
    have hex : ∃ b, code i b ≠ code j b := by
      by_contra! h
      exact hij (code.injective (funext h))
    obtain ⟨b,hb⟩ := hex
    refine ⟨t ((b,code i b),index i x),ht _,?_,?_⟩
    · simp [t,hvalue]
    · simp [t,Ne.symm hb]
  have hgen : H = ⊤ := p599_subgroup_eq_top_of_pairwise_full S H hproj hpair
  refine (Group.rank_le (S := A) hgen).trans (Finset.card_image_le.trans_eq ?_)
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  change k*2*B = 2*B*k
  ac_rfl

theorem bounded_perfect_layer_rank_le {G ι : Type*} [Group G] [Finite G] [Finite ι]
    (F : ι → Type*) [∀ i, Group (F i)] [∀ i, Finite (F i)] [∀ i, Group.IsPerfect (F i)]
    (e : G ≃* (∀ i, F i)) (B n : ℕ) (hcount : Nat.card ι ≤ B*n)
    (hsize : ∀ i, Nat.card (F i) ≤ B) :
    Group.rank G ≤ 2*B*(Nat.log 2 (B+1)+2)*(Nat.log 2 (n+2)+1) := by
  rw [Group.rank_congr e]
  have hx := bounded_perfect_product_rank_le F hsize
  apply hx.trans
  let a := Nat.log 2 (B+1)+1
  let l := Nat.log 2 (n+2)+1
  have ha : B+1 < 2^a := Nat.lt_pow_succ_log_self (by decide) _
  have hl : n+2 < 2^l := Nat.lt_pow_succ_log_self (by decide) _
  have hm : Nat.card ι+1 < 2^(a+l) := by
    rw [pow_add]
    calc
      _ ≤ (B+1)*(n+2) := by nlinarith only [hcount,Nat.zero_le B,Nat.zero_le n]
      _ < _ := Nat.mul_lt_mul'' ha hl
  have hk := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
    (show Nat.card ι+1 ≠ 0 by positivity)).mpr hm
  change 2*B*(Nat.log 2 (Nat.card ι+1)+1) ≤ 2*B*(a+1)*l
  rw [Nat.mul_assoc (2*B)]
  apply Nat.mul_le_mul_left
  have hl₁ : 1 ≤ l := Nat.succ_pos _
  nlinarith only [hk, Nat.mul_le_mul_left a hl₁]

end Erdos1162
end M599

section M602
namespace Erdos1162

theorem exists_frattini_kernel_supplement {G Q : Type*} [Group G] [Group Q] [Finite G]
    (q : G →* Q) (hq : Function.Surjective q) :
    ∃ E : Subgroup G, Function.Surjective (q.comp E.subtype) ∧
      (q.comp E.subtype).ker ≤ frattini E := by
  let S : Set (Subgroup G) := {K | K.map q = ⊤}
  obtain ⟨E, hE, hmin⟩ := S.toFinite.exists_minimal
    (show S.Nonempty from ⟨⊤, Subgroup.map_top_of_surjective q hq⟩)
  have hsur : Function.Surjective (q.comp E.subtype) := by
    refine MonoidHom.range_eq_top.mp ?_
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact hE
  refine ⟨E, hsur, ?_⟩
  simp only [frattini, Order.radical, le_iInf_iff]
  intro M hM
  have hproper : M ⊔ (q.comp E.subtype).ker ≠ ⊤ := by
    intro heq
    have hmap := congrArg (Subgroup.map (q.comp E.subtype)) heq
    have hk : (q.comp E.subtype).ker.map (q.comp E.subtype) = ⊥ :=
      (Subgroup.map_eq_bot_iff _).mpr le_rfl
    rw [Subgroup.map_sup, hk, sup_bot_eq,
      Subgroup.map_top_of_surjective _ hsur] at hmap
    have hEM : E ≤ M.map E.subtype := hmin
      (show M.map E.subtype ∈ S by change (M.map E.subtype).map q = ⊤; rwa [Subgroup.map_map])
      (Subgroup.map_subtype_le M)
    have hMT : M = ⊤ := by
      apply Subgroup.map_injective E.subtype_injective
      rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
      exact le_antisymm (Subgroup.map_subtype_le M) hEM
    exact hM.ne_top hMT
  exact le_sup_right.trans ((isCoatom_iff_ge_of_le.mp hM).2 _ hproper le_sup_left)

theorem exists_solvable_kernel_supplement {G Q : Type*} [Group G] [Group Q] [Finite G]
    (q : G →* Q) (hq : Function.Surjective q) :
    ∃ E : Subgroup G, Function.Surjective (q.comp E.subtype) ∧
      Group.IsSolvable (q.comp E.subtype).ker := by
  obtain ⟨E, hs, hk⟩ := exists_frattini_kernel_supplement q hq
  let : Group.IsNilpotent (frattini E) := frattini_nilpotent (G := E)
  exact ⟨E, hs, Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hk)⟩

variable {G Q : Type*} [Group G] [Group Q] [Finite G]

omit [Finite G] in
private theorem eq_top_of_map_eq_top_of_ker_le (π : G →* Q) {J : Subgroup G}
    (hmap : J.map π = ⊤) (hker : π.ker ≤ J) : J = ⊤ := by
  apply top_unique
  intro g _
  have hg : π g ∈ J.map π := by simp only [hmap,Subgroup.mem_top]
  obtain ⟨j,hj,he⟩ := Subgroup.mem_map.mp hg
  have h : j⁻¹*g ∈ π.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
  simpa only [mul_inv_cancel_left] using J.mul_mem hj (hker h)

theorem exists_soluble_lift (π : G →* Q) (hπ : Function.Surjective π)
    (S : Subgroup Q) [Group.IsSolvable S] : ∃ T : Subgroup G, Group.IsSolvable T ∧ T.map π = S := by
  let P := S.comap π
  let f : P →* S := (π.comp P.subtype).codRestrict S fun x => x.property
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨g,hg⟩ := hπ x.val
    refine ⟨⟨g,?_⟩,Subtype.ext hg⟩
    change π g ∈ S
    rw [hg]
    exact x.property
  obtain ⟨E,hE,hker⟩ := Erdos1162.exists_solvable_kernel_supplement f hf
  let : Group.IsSolvable (f.comp E.subtype).ker := hker
  let fE := f.comp E.subtype
  let : Group.IsSolvable E := Group.isSolvable_of_ker_le_range fE.ker.subtype fE (by rw [Subgroup.range_subtype])
  let T := E.map P.subtype
  have hT : Group.IsSolvable T :=
    Group.isSolvable_of_surjective
      (f := (E.equivMapOfInjective P.subtype Subtype.val_injective).toMonoidHom)
      (E.equivMapOfInjective P.subtype Subtype.val_injective).surjective
  refine ⟨T,hT,?_⟩
  ext x
  constructor
  · rintro ⟨g,⟨u,hu,rfl⟩,rfl⟩
    exact u.property
  · intro hx
    obtain ⟨u,hu⟩ := hE ⟨x,hx⟩
    exact ⟨u.val.val,⟨u.val,u.property,rfl⟩,congrArg Subtype.val hu⟩

theorem soluble_core_extension_of_kernel_rank (π : G →* Q) (hπ : Function.Surjective π)
    (S : Subgroup Q) [Group.IsSolvable S] (A : Finset Q)
    (hgen : Subgroup.closure ((A : Set Q) ∪ S) = ⊤) :
    ∃ (T : Subgroup G) (B : Finset G), Group.IsSolvable T ∧
      B.card ≤ A.card + Group.rank π.ker ∧ Subgroup.closure ((B : Set G) ∪ T) = ⊤ := by
  classical
  obtain ⟨T,hT,hmap⟩ := exists_soluble_lift π hπ S
  obtain ⟨M,hM,hMgen⟩ := Group.rank_spec (G := π.ker)
  let lift (x : Q) := (hπ x).choose
  let B := A.image lift ∪ M.image Subtype.val
  let J := Subgroup.closure ((B : Set G) ∪ T)
  refine ⟨T,B,hT,?_ ,?_⟩
  · calc
      B.card ≤ (A.image lift).card + (M.image Subtype.val).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans_eq hM)
  change J = ⊤
  apply eq_top_of_map_eq_top_of_ker_le π
  · apply top_unique
    rw [← hgen,Subgroup.closure_le]
    rintro x (hx | hx)
    · refine ⟨lift x,Subgroup.subset_closure (Or.inl ?_),(hπ x).choose_spec⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem lift hx)
    · rw [← hmap] at hx
      exact Subgroup.map_mono (fun g hg => Subgroup.subset_closure (Or.inr hg)) hx
  · have hJ : Subgroup.closure (M : Set π.ker) ≤ J.comap π.ker.subtype :=
      (Subgroup.closure_le (J.comap π.ker.subtype)).mpr fun x hx =>
        Subgroup.subset_closure (Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
    rw [hMgen] at hJ
    intro g hg
    exact hJ (Subgroup.mem_top ⟨g,hg⟩)

omit [Finite G] in
open scoped IsMulCommutative in

theorem soluble_core_extension_of_commutative_kernel (π : G →* Q) (hπ : Function.Surjective π)
    [IsMulCommutative π.ker] (S : Subgroup Q) [Group.IsSolvable S] (A : Finset Q)
    (hgen : Subgroup.closure ((A : Set Q) ∪ S) = ⊤) :
    ∃ (T : Subgroup G) (B : Finset G), Group.IsSolvable T ∧ B.card ≤ A.card ∧
      Subgroup.closure ((B : Set G) ∪ T) = ⊤ := by
  classical
  let T := S.comap π
  let f : T →* S := (π.comp T.subtype).codRestrict S fun x => x.property
  let e (g : f.ker) : π.ker :=
    ⟨g.val.val,congrArg Subtype.val g.property⟩
  let i : f.ker →* π.ker := ⟨⟨e,rfl⟩,fun _ _ => rfl⟩
  let : Group.IsSolvable f.ker := Group.isSolvable_of_isSolvable_injective (f := i)
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun u : π.ker => (u : G)) h)))
  let : Group.IsSolvable T := Group.isSolvable_of_ker_le_range f.ker.subtype f (by rw [Subgroup.range_subtype])
  let lift (x : Q) := (hπ x).choose
  let B := A.image lift
  let J := Subgroup.closure ((B : Set G) ∪ T)
  refine ⟨T,B,inferInstance,Finset.card_image_le,?_⟩
  change J = ⊤
  apply eq_top_of_map_eq_top_of_ker_le π
  · apply top_unique
    rw [← hgen,Subgroup.closure_le]
    rintro x (hx | hx)
    · exact ⟨lift x,Subgroup.subset_closure (Or.inl (Finset.mem_image_of_mem _ hx)),
        (hπ x).choose_spec⟩
    · have hT : lift x ∈ T := by
        change π ((hπ x).choose) ∈ S
        rwa [(hπ x).choose_spec]
      exact ⟨lift x,Subgroup.subset_closure (Or.inr hT),(hπ x).choose_spec⟩
  · intro g hg
    exact Subgroup.subset_closure (Or.inr (show π g ∈ S from hg.symm ▸ S.one_mem))

end Erdos1162
end M602

section M613
open scoped BigOperators

namespace Erdos1162

variable {G X C : Type*} [Group G] [MulAction G X] [Finite X]

theorem babai_crossing_count (R : X → X → Prop) (color : X → X → C)
    (hR : ∀ (g : G) x y, R x y → R (g • x) (g • y))
    (hcolor : ∀ (g : G) x y, color (g • x) (g • y) = color x y)
    (hclass : ∀ z x y, color x z = color y z → ∃ g : G, g • z = z ∧ g • x = y)
    (hconn : ∀ x y, Relation.ReflTransGen (fun u v => R u v ∨ R v u) x y) (z : X) :
    Nat.card X - 1 ≤ Nat.card {p : X × X // R p.1 p.2 ∧ color p.1 z ≠ color p.2 z} := by
  classical
  let H : SimpleGraph X := {
    Adj u v := (R u v ∨ R v u) ∧ color u z ≠ color v z
    symm := ⟨fun _ _ h => ⟨h.1.symm,Ne.symm h.2⟩⟩
    loopless := ⟨fun _ h => h.2 rfl⟩ }
  have hmap (g : G) (hg : g • z = z) (u v : X) (h : H.Adj u v) :
      H.Adj (g • u) (g • v) := by
    have hu : color (g • u) z = color u z := by simpa only [hg] using hcolor g u z
    have hv : color (g • v) z = color v z := by simpa only [hg] using hcolor g v z
    exact ⟨h.1.imp (hR g u v) (hR g v u),by rw [hu,hv]; exact h.2⟩
  have hreach (x : X) : Relation.ReflTransGen H.Adj z x := by
    induction hconn z x with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      by_cases he : color u z = color v z
      · obtain ⟨g,hgz,hgu⟩ := hclass z u v he
        simpa only [Function.onFun,hgz,hgu] using
          Relation.ReflTransGen.lift (fun t => g • t) (hmap g hgz) z u ih
      · exact ih.tail ⟨huv,he⟩
  have hH : H.Connected := (SimpleGraph.connected_iff_exists_forall_reachable (G := H)).mpr
    ⟨z,fun x => (H.reachable_iff_reflTransGen z x).mpr (hreach x)⟩
  let toEdge (p : {p : X × X // R p.1 p.2 ∧ color p.1 z ≠ color p.2 z}) : H.edgeSet :=
    ⟨s(p.val.1,p.val.2),(SimpleGraph.mem_edgeSet (G := H)).mpr ⟨Or.inl p.property.1,p.property.2⟩⟩
  have htoEdge : Function.Surjective toEdge := by
    rintro ⟨e,he⟩
    obtain ⟨⟨u,v⟩,rfl⟩ := Sym2.mk_surjective e
    have h : (R u v ∨ R v u) ∧ color u z ≠ color v z := (SimpleGraph.mem_edgeSet (G := H)).mp he
    rcases h with ⟨huv | hvu,hne⟩
    · exact ⟨⟨(u,v),huv,hne⟩,rfl⟩
    · exact ⟨⟨(v,u),hvu,Ne.symm hne⟩,Subtype.ext Sym2.eq_swap⟩
  have hcard := Nat.card_le_card_of_surjective toEdge htoEdge
  have hvertices := hH.card_vert_le_card_edgeSet_add_one
  omega

theorem babai_crossing_double_count [Nonempty X] (R : X → X → Prop) (color : X → X → C)
    (d D : ℕ) (hout : ∀ x, Nat.card {y : X // R x y} ≤ d)
    (hdis : ∀ {x y}, R x y → Nat.card {z : X // color x z ≠ color y z} ≤ D)
    (hcross : ∀ z, Nat.card X - 1 ≤
      Nat.card {p : X × X // R p.1 p.2 ∧ color p.1 z ≠ color p.2 z}) :
    Nat.card X - 1 ≤ d*D := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let Edge := {p : X × X // R p.1 p.2}
  let Disagreement (p : Edge) := {z : X // color p.val.1 z ≠ color p.val.2 z}
  let Crossing (z : X) := {p : X × X // R p.1 p.2 ∧ color p.1 z ≠ color p.2 z}
  let : Fintype Edge := Fintype.ofFinite Edge
  let orderEdges : Edge ≃ Σ x : X, {y : X // R x y} :=
    ⟨fun p => ⟨p.val.1,p.val.2,p.property⟩,fun p => ⟨(p.1,p.2.val),p.2.property⟩,
      by rintro ⟨⟨x,y⟩,h⟩; rfl,by rintro ⟨x,y,h⟩; rfl⟩
  let swapCount : (Σ p : Edge, Disagreement p) ≃ (Σ z : X, Crossing z) :=
    ⟨fun p => ⟨p.2.val,p.1.val,p.1.property,p.2.property⟩,
      fun p => ⟨⟨p.2.val,p.2.property.1⟩,p.1,p.2.property.2⟩,
      by rintro ⟨⟨⟨x,y⟩,h⟩,z,hz⟩; rfl,by rintro ⟨z,⟨x,y⟩,h,hz⟩; rfl⟩
  have hEdge : Nat.card Edge ≤ Nat.card X*d := by
    rw [Nat.card_congr orderEdges,Nat.card_sigma]
    calc
      _ ≤ ∑ _ : X, d := Finset.sum_le_sum fun x _ => hout x
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,nsmul_eq_mul,Nat.cast_id]
  have hLow : Nat.card X*(Nat.card X-1) ≤ Nat.card (Σ z : X, Crossing z) := by
    rw [Nat.card_sigma]
    calc
      _ = ∑ _ : X, (Nat.card X-1) := by
        simp only [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,nsmul_eq_mul,Nat.cast_id]
      _ ≤ _ := Finset.sum_le_sum fun z _ => hcross z
  have hHigh : Nat.card (Σ p : Edge, Disagreement p) ≤ (Nat.card X*d)*D := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : Edge, D := Finset.sum_le_sum fun p _ => hdis p.property
      _ = Nat.card Edge*D := by simp only [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,nsmul_eq_mul,Nat.cast_id]
      _ ≤ _ := Nat.mul_le_mul_right D hEdge
  have h := hLow.trans ((Nat.card_congr swapCount.symm).le.trans hHigh)
  exact Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc] using h) Nat.card_pos

theorem babai_orbital_disagreement_bound [Nonempty X] (R : X → X → Prop) (color : X → X → C)
    (hR : ∀ (g : G) x y, R x y → R (g • x) (g • y))
    (hcolor : ∀ (g : G) x y, color (g • x) (g • y) = color x y)
    (hclass : ∀ z x y, color x z = color y z → ∃ g : G, g • z = z ∧ g • x = y)
    (hconn : ∀ x y, Relation.ReflTransGen (fun u v => R u v ∨ R v u) x y)
    (d D : ℕ) (hout : ∀ x, Nat.card {y : X // R x y} ≤ d)
    (hdis : ∀ {x y}, R x y → Nat.card {z : X // color x z ≠ color y z} ≤ D) :
    Nat.card X - 1 ≤ d*D :=
  babai_crossing_double_count R color d D hout hdis (babai_crossing_count R color hR hcolor hclass hconn)

end Erdos1162
end M613

section M614
open scoped BigOperators

namespace Erdos1162.BabaiHitting

theorem hitting_set_union_bound {n d r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hd : d ≤ n) (hcover : n ≤ d*r) :
    n^2 * (n-d)^(r*(2*Nat.log 2 n+2)) < n^(r*(2*Nat.log 2 n+2)) := by
  let a := n-d
  let k := 2*Nat.log 2 n+2
  change n^2 * a^(r*k) < n^(r*k)
  rw [pow_mul a,pow_mul n]
  have ha : a ≤ r*d := (Nat.sub_le _ _).trans (by rwa [Nat.mul_comm])
  have hgap : 2 * a^r ≤ n^r := by
    have hb := pow_add_mul_le_add_pow (a := a) (b := d) (Nat.zero_le _) (Nat.zero_le _) r
    rw [show a+d=n from Nat.sub_add_cancel hd] at hb
    have hprod : a^r ≤ r*a^(r-1)*d := by
      calc
        a^r = a^(r-1)*a := by rw [← pow_succ,show r-1+1=r by omega]
        _ ≤ a^(r-1)*(r*d) := Nat.mul_le_mul_left _ ha
        _ = _ := by ac_rfl
    calc
      2*a^r = a^r+a^r := two_mul _
      _ ≤ a^r+r*a^(r-1)*d := Nat.add_le_add_left hprod _
      _ ≤ n^r := hb
  have hn2 : n^2 < 2^k := by
    calc
      n^2 < (2^(Nat.log 2 n+1))^2 :=
        Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) n) (by decide)
      _ = 2^k := by rw [← pow_mul]; congr 1; dsimp [k]; omega
  by_cases ha0 : a = 0
  · have hk : 0 < k := by dsimp [k]; omega
    simp [ha0,hr.ne',hk.ne',Nat.pow_pos hn]
  calc
    _ < 2^k * (a^r)^k :=
      (Nat.mul_lt_mul_right (Nat.pow_pos (Nat.pow_pos (Nat.pos_of_ne_zero ha0)))).2 hn2
    _ = (2*a^r)^k := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left hgap _

theorem exists_row_separating_tuple {X C : Type*} [Finite X] (f : X → X → C) (d t : ℕ)
    (hsep : ∀ x y : X, x ≠ y → d ≤ Nat.card {z : X // f x z ≠ f y z})
    (hsmall : (Nat.card X)^2 * (Nat.card X-d)^t < (Nat.card X)^t) :
    ∃ a : Fin t → X, ∀ x y : X, x ≠ y → ∃ i, f x (a i) ≠ f y (a i) := by
  classical
  let P := {p : X × X // p.1 ≠ p.2}
  let A (p : P) := {z : X // f p.val.1 z = f p.val.2 z}
  let : Fintype P := Fintype.ofFinite _
  let (p : P) : Fintype (Fin t → A p) := Fintype.ofFinite _
  have hA (p : P) : Nat.card (A p) ≤ Nat.card X-d := by
    let T : Set X := {z | f p.val.1 z = f p.val.2 z}
    have h := Set.ncard_add_ncard_compl T
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq] at h
    change Nat.card (A p) + Nat.card {z : X // f p.val.1 z ≠ f p.val.2 z} =
      Nat.card X at h
    have hd := hsep p.val.1 p.val.2 p.property
    omega
  by_contra! h
  have hbad (a : Fin t → X) : ∃ p : P, ∀ i, f p.val.1 (a i) = f p.val.2 (a i) := by
    obtain ⟨x,y,hxy,he⟩ := h a
    exact ⟨⟨(x,y),hxy⟩,he⟩
  let e (a : Fin t → X) : Σ p : P, Fin t → A p :=
    ⟨(hbad a).choose,fun i => ⟨a i,(hbad a).choose_spec i⟩⟩
  let forget (a : Σ p : P, Fin t → A p) : Fin t → X := fun i => (a.2 i).val
  have he : Function.Injective e := fun _ _ h => congrArg forget h
  have hP : Nat.card P ≤ (Nat.card X)^2 := by
    rw [pow_two,← Nat.card_prod]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hc : Nat.card (Σ p : P, Fin t → A p) ≤ (Nat.card X)^2 * (Nat.card X-d)^t := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : P, (Nat.card X-d)^t := Finset.sum_le_sum (fun p _ => by
        rw [Nat.card_fun,Nat.card_fin]
        exact Nat.pow_le_pow_left (hA p) t)
      _ = Nat.card P * (Nat.card X-d)^t := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card]
      _ ≤ _ := Nat.mul_le_mul_right _ hP
  have ht := Nat.card_le_card_of_injective e he
  rw [Nat.card_fun,Nat.card_fin] at ht
  exact (not_le_of_gt hsmall) (ht.trans hc)

theorem card_group_le_of_row_separating_tuple {G X C : Type*} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (f : X → X → C) (t : ℕ)
    (hf : ∀ (g : G) (x y : X), f (g • x) (g • y) = f x y)
    (a : Fin t → X) (ha : ∀ x y : X, x ≠ y → ∃ i, f x (a i) ≠ f y (a i)) :
    Nat.card G ≤ (Nat.card X)^t := by
  let e (g : G) : Fin t → X := fun i => g • a i
  have he : Function.Injective e := by
    intro g h heg
    apply inv_injective
    apply eq_of_smul_eq_smul (α := X)
    intro x
    by_contra hx
    obtain ⟨i,hi⟩ := ha (g⁻¹ • x) (h⁻¹ • x) hx
    have hgi : g • a i = h • a i := congrFun heg i
    apply hi
    calc
      _ = f x (g • a i) := by simpa only [smul_inv_smul] using (hf g (g⁻¹ • x) (a i)).symm
      _ = f x (h • a i) := congrArg (f x) hgi
      _ = _ := by simpa only [smul_inv_smul] using hf h (h⁻¹ • x) (a i)
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective e he

theorem card_group_le_of_row_separation {G X C : Type*} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (f : X → X → C) (d r : ℕ)
    (hn : 1 < Nat.card X) (hr : 0 < r) (hcover : Nat.card X ≤ d*r)
    (hf : ∀ (g : G) (x y : X), f (g • x) (g • y) = f x y)
    (hsep : ∀ x y : X, x ≠ y → d ≤ Nat.card {z : X // f x z ≠ f y z}) :
    Nat.card G ≤ (Nat.card X)^(r*(2*Nat.log 2 (Nat.card X)+2)) := by
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  have hd := (hsep x y hxy).trans
    (Nat.card_le_card_of_injective (Subtype.val : {z : X // f x z ≠ f y z} → X)
      Subtype.val_injective)
  obtain ⟨a,ha⟩ := exists_row_separating_tuple f d _
    hsep (hitting_set_union_bound (Nat.zero_lt_one.trans hn) hr hd hcover)
  exact card_group_le_of_row_separating_tuple f _ hf a ha

theorem card_group_le_of_sqrt_row_separation {G X C : Type*} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (f : X → X → C) (d : ℕ)
    (hn : 1 < Nat.card X) (hcover : Nat.card X ≤ (4*d)^2)
    (hf : ∀ (g : G) (x y : X), f (g • x) (g • y) = f x y)
    (hsep : ∀ x y : X, x ≠ y → d ≤ Nat.card {z : X // f x z ≠ f y z}) :
    Nat.card G ≤ (Nat.card X)^(8*(Nat.sqrt (Nat.card X-1)+1)*(Nat.log 2 (Nat.card X)+1)) := by
  let s := Nat.sqrt (Nat.card X-1)+1
  have hs : Nat.card X ≤ s^2 := by
    have h := Nat.lt_succ_sqrt' (Nat.card X-1)
    change Nat.card X-1 < s^2 at h
    omega
  have hs' : s ≤ 4*d := by
    have h := Nat.sqrt_lt'.2 (show Nat.card X-1 < (4*d)^2 by omega)
    exact h
  have hr : 0 < 4*s := Nat.mul_pos (by decide) (Nat.succ_pos _)
  have ht : Nat.card X ≤ d*(4*s) := calc
    _ ≤ s^2 := hs
    _ ≤ (4*d)*s := by rw [pow_two]; exact Nat.mul_le_mul_right _ hs'
    _ = _ := by ac_rfl
  have h := card_group_le_of_row_separation f d (4*s) hn hr ht hf hsep
  have he : (4*s)*(2*Nat.log 2 (Nat.card X)+2) = 8*s*(Nat.log 2 (Nat.card X)+1) := by
    calc
      _ = (4*s)*(2*(Nat.log 2 (Nat.card X)+1)) :=
        congrArg (fun k => (4*s)*k) (by omega)
      _ = (4*2)*s*(Nat.log 2 (Nat.card X)+1) := by ac_rfl
      _ = _ := rfl
  rwa [he] at h

end Erdos1162.BabaiHitting
end M614

section M615
open SimpleGraph

namespace Erdos1162

private theorem babai_three_edges_of_dist_ge_three {X : Type*} (G : SimpleGraph X)
    {x w : X} (hr : G.Reachable x w) (hfar : 3 ≤ G.dist x w) :
    ∃ y z t : X, G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.dist x t = 3 := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hp₃ : 3 ≤ p.length := hp.symm ▸ hfar
  refine ⟨p.getVert 1, p.getVert 2, p.getVert 3, ?_, ?_, ?_, ?_⟩
  · simpa only [p.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
  · exact p.adj_getVert_succ (i := 1) (by omega)
  · exact p.adj_getVert_succ (i := 2) (by omega)
  · have ht := G.length_eq_dist_of_subwalk hp (p.isSubwalk_take 3)
    exact ht.symm.trans (by simp [Walk.take_length, inf_eq_left.mpr hp₃])

def BabaiRowAdjacency {X K : Type*} (G : SimpleGraph X) (col : X → X → K) : Prop :=
  ∀ ⦃x y z : X⦄, col x z = col y z → G.Adj x z → G.Adj y z

theorem BabaiRowAdjacency.of_two_colours {X K : Type*} {G : SimpleGraph X} {col : X → X → K}
    (c c' : K) (h : ∀ x z, G.Adj x z ↔ col x z = c ∨ col x z = c') : BabaiRowAdjacency G col := by
  intro x y z he hx
  rw [h] at hx ⊢
  rwa [← he]

private theorem babai_three_edge_degree_bound {X K : Type*} [Fintype X] [DecidableEq K]
    (G : SimpleGraph X) [DecidableRel G.Adj] (col : X → X → K) (D : ℕ) (hcol : BabaiRowAdjacency G col)
    (hedge : ∀ ⦃u v : X⦄, G.Adj u v → hammingDist (col u) (col v) = D)
    {x y z w : X} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzw : G.Adj z w)
    (hcommon : ∀ u : X, G.Adj x u → G.Adj w u → False) :
    G.degree x + G.degree w ≤ 3 * D := by
  classical
  have hd : Disjoint (G.neighborFinset x) (G.neighborFinset w) := by
    apply Finset.disjoint_left.mpr
    intro u hx hw
    exact hcommon u ((G.mem_neighborFinset x u).mp hx) ((G.mem_neighborFinset w u).mp hw)
  have hincl : G.neighborFinset x ∪ G.neighborFinset w ⊆ Finset.univ.filter (fun u => col x u ≠ col w u) := by
    intro u hu
    rw [Finset.mem_union] at hu
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ u, ?_⟩
    intro h
    rcases hu with hx | hw
    · have ha := (G.mem_neighborFinset x u).mp hx
      exact hcommon u ha (hcol h ha)
    · have ha := (G.mem_neighborFinset w u).mp hw
      exact hcommon u (hcol h.symm ha) ha
  have hlower : G.degree x + G.degree w ≤ hammingDist (col x) (col w) := by
    simpa only [Finset.card_union_of_disjoint hd, card_neighborFinset_eq_degree, hammingDist] using
      Finset.card_le_card hincl
  apply hlower.trans
  calc
    _ ≤ hammingDist (col x) (col y) + hammingDist (col y) (col w) := hammingDist_triangle _ _ _
    _ ≤ hammingDist (col x) (col y) + (hammingDist (col y) (col z) + hammingDist (col z) (col w)) :=
      Nat.add_le_add le_rfl (hammingDist_triangle _ _ _)
    _ = 3 * D := by
      rw [hedge hxy, hedge hyz, hedge hzw]
      omega

theorem babai_large_diameter_of_dist {X K : Type*} [Fintype X] [DecidableEq K]
    (G : SimpleGraph X) [DecidableRel G.Adj] (col : X → X → K) (d D : ℕ)
    (hcol : BabaiRowAdjacency G col)
    (hdegree : ∀ u : X, d ≤ G.degree u)
    (hedge : ∀ ⦃u v : X⦄, G.Adj u v → hammingDist (col u) (col v) = D)
    {x w : X} (hr : G.Reachable x w) (hfar : 3 ≤ G.dist x w) : 2 * d ≤ 3 * D := by
  obtain ⟨y, z, t, hxy, hyz, hzt, ht⟩ := babai_three_edges_of_dist_ge_three G hr hfar
  have hcommon (u : X) (hxu : G.Adj x u) (htu : G.Adj t u) : False := by
    let p : G.Walk x t := .cons hxu (.cons htu.symm .nil)
    have h := G.dist_le p
    simp [p, ht] at h
  exact (by omega : 2 * d ≤ d + d).trans
    ((Nat.add_le_add (hdegree x) (hdegree t)).trans
      (babai_three_edge_degree_bound G col D hcol hedge hxy hyz hzt hcommon))

end Erdos1162
end M615

section M616
open MulAction
open scoped Pointwise

namespace Erdos1162.BabaiOrbitals

variable {G X : Type*} [Group G] [MulAction G X]

abbrev Color (G X : Type*) [Group G] [MulAction G X] :=
  MulAction.orbitRel.Quotient G (X × X)

def color (G : Type*) [Group G] [MulAction G X] (x y : X) : Color G X :=
  Quotient.mk'' (x,y)

theorem color_eq_iff {x y u v : X} :
    color G x y = color G u v ↔ ∃ g : G, g • x = u ∧ g • y = v := by
  rw [eq_comm]
  unfold color
  rw [Quotient.eq'']
  change (∃ g : G, g • (x,y) = (u,v)) ↔ _
  simp only [Prod.smul_mk, Prod.mk.injEq]

@[simp] theorem color_smul (g : G) (x y : X) :
    color G (g • x) (g • y) = color G x y :=
  (color_eq_iff (G := G)).mpr ⟨g⁻¹, inv_smul_smul .., inv_smul_smul ..⟩

theorem color_eq_diag_iff [IsPretransitive G X] (a x y : X) :
    color G x y = color G a a ↔ x = y := by
  constructor
  · rintro h
    obtain ⟨g,hx,hy⟩ := (color_eq_iff (G := G)).mp h
    exact (MulAction.injective g) (hx.trans hy.symm)
  · rintro rfl
    obtain ⟨g,hg⟩ := exists_smul_eq G x a
    exact (color_eq_iff (G := G)).mpr ⟨g,hg,hg⟩

theorem card_subtype_smul (g : G) {P Q : X → Prop} (h : ∀ x, P (g • x) ↔ Q x) :
    Nat.card {x // P x} = Nat.card {x // Q x} :=
  (Nat.card_congr ((MulAction.toPerm g).subtypeEquiv (fun x => (h x).symm))).symm

private theorem smul_reach {R : X → X → Prop}
    (hR : ∀ (g : G) x y, R (g • x) (g • y) ↔ R x y)
    (g : G) {x y : X} :
    Relation.ReflTransGen R (g • x) (g • y) ↔ Relation.ReflTransGen R x y := by
  constructor
  · intro h
    have hi := h.lift (fun t => g⁻¹ • t) (fun u v hv => (hR g⁻¹ u v).2 hv)
    simpa only [Function.onFun,inv_smul_smul] using hi
  · intro h
    exact h.lift (fun t => g • t) (fun u v hv => (hR g u v).2 hv)

theorem invariant_symmetric_connected [IsPreprimitive G X] {R : X → X → Prop}
    (hsymm : Std.Symm R)
    (hR : ∀ (g : G) x y, R (g • x) (g • y) ↔ R x y)
    {a b : X} (hab : R a b) (hne : a ≠ b) (x y : X) :
    Relation.ReflTransGen R x y := by
  let : Std.Symm R := hsymm
  let B : Set X := {z | Relation.ReflTransGen R a z}
  have translate (g : G) :
      g • B = {z | Relation.ReflTransGen R (g • a) z} := by
    ext z
    constructor
    · intro hz
      obtain ⟨u,hu,rfl⟩ := Set.mem_smul_set.mp hz
      exact (smul_reach hR g).2 hu
    · intro hz
      refine Set.mem_smul_set.mpr ⟨g⁻¹ • z, ?_, smul_inv_smul g z⟩
      apply (smul_reach hR g).1
      change Relation.ReflTransGen R (g • a) z at hz
      simpa only [smul_inv_smul] using hz
  have hB : IsBlock G B := by
    rw [isBlock_iff_smul_eq_smul_of_nonempty]
    intro g k h
    rw [translate g,translate k] at h ⊢
    obtain ⟨z,hgz,hkz⟩ := h
    have hgk := hgz.trans (symm hkz)
    ext t
    exact ⟨fun ht => (symm hgk).trans ht, hgk.trans⟩
  rcases hB.subsingleton_or_eq_univ with h | h
  · exact False.elim (hne (h (Relation.ReflTransGen.refl) (Relation.ReflTransGen.single hab)))
  · have hx : Relation.ReflTransGen R a x := by change x ∈ B; rw [h]; trivial
    have hy : Relation.ReflTransGen R a y := by change y ∈ B; rw [h]; trivial
    exact (symm hx).trans hy

end Erdos1162.BabaiOrbitals
end M616

section M618
open scoped BigOperators

namespace Erdos1162.BabaiDisparity

variable {X C : Type*} [Fintype X] [DecidableEq C]

theorem sum_disparity_eq_sum_column (f : X → X → C) (x : X) :
    ∑ y, hammingDist (f x) (f y) = ∑ z, (Finset.univ.filter (fun y => f x z ≠ f y z)).card := by
  calc
    _ = ∑ y : X, ∑ z : X, (if f x z ≠ f y z then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro y _
      exact (Finset.sum_boole (R := ℕ) (fun z => f x z ≠ f y z) Finset.univ).symm
    _ = ∑ z : X, ∑ y : X, (if f x z ≠ f y z then 1 else 0 : ℕ) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      exact Finset.sum_boole (R := ℕ) (fun y => f x z ≠ f y z) Finset.univ

theorem sum_disparity_ge (f : X → X → C) (ρ : ℕ)
    (hρ : ∀ z c, (Finset.univ.filter (fun y => f y z = c)).card ≤ ρ) (x : X) :
    Fintype.card X * (Fintype.card X - ρ) ≤ ∑ y, hammingDist (f x) (f y) := by
  rw [sum_disparity_eq_sum_column]
  calc
    _ = ∑ _ : X, (Fintype.card X - ρ) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      have hc := hρ z (f x z)
      have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
        (fun y => f y z = f x z)
      rw [Finset.card_univ] at hp
      simp only [ne_comm] at hp ⊢
      omega

theorem exists_disparity_ge (f : X → X → C) (ρ : ℕ)
    (hρ : ∀ z c, (Finset.univ.filter (fun y => f y z = c)).card ≤ ρ) (x : X) :
    ∃ y, Fintype.card X - ρ ≤ hammingDist (f x) (f y) := by
  by_contra! h
  have hs : (∑ y, hammingDist (f x) (f y)) < ∑ _ : X, (Fintype.card X - ρ) :=
    Finset.sum_lt_sum_of_nonempty ⟨x,Finset.mem_univ x⟩ (fun y _ => h y)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hs
  exact (not_lt_of_ge (sum_disparity_ge f ρ hρ x)) hs

theorem disparity_le_mul_walk_length (f : X → X → C) {G : SimpleGraph X}
    {x y : X} (p : G.Walk x y) (D : ℕ)
    (hD : ∀ a b, G.Adj a b → hammingDist (f a) (f b) ≤ D) :
    hammingDist (f x) (f y) ≤ p.length * D := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    calc
      _ ≤ _ := hammingDist_triangle _ _ _
      _ ≤ D + q.length * D := Nat.add_le_add (hD _ _ hab) ih
      _ = _ := by rw [SimpleGraph.Walk.length_cons,Nat.add_mul,one_mul,Nat.add_comm]

theorem deficit_le_of_short_walks (f : X → X → C) {G : SimpleGraph X}
    (ρ D d : ℕ) (hρ : ∀ z c, (Finset.univ.filter (fun y => f y z = c)).card ≤ ρ)
    (hD : ∀ a b, G.Adj a b → hammingDist (f a) (f b) ≤ D)
    (hp : ∀ a b, ∃ p : G.Walk a b, p.length ≤ d) (x : X) :
    Fintype.card X - ρ ≤ d * D := by
  obtain ⟨y,hy⟩ := exists_disparity_ge f ρ hρ x
  obtain ⟨p,hp⟩ := hp x y
  exact hy.trans ((disparity_le_mul_walk_length f p D hD).trans (Nat.mul_le_mul_right _ hp))

end Erdos1162.BabaiDisparity
end M618

section M621
open Equiv

namespace Erdos1162

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem perm_disagreement_mem_overlap_union_preimages (p q : Perm X) {x : X}
    (h : (p*q) x ≠ (q*p) x) :
    x ∈ (p.support ∩ q.support) ∪
      (p.support ∩ q.support).map p.symm.toEmbedding ∪
      (p.support ∩ q.support).map q.symm.toEmbedding := by
  rw [Perm.mul_apply,Perm.mul_apply] at h
  by_cases hp : x ∈ p.support <;> by_cases hq : x ∈ q.support
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp,hq⟩))
  · have hqx : q x = x := not_ne_iff.mp (mt Perm.mem_support.mpr hq)
    have hqpx : p x ∈ q.support := Perm.mem_support.mpr (by
      rw [hqx] at h
      exact Ne.symm h)
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_map.mpr ⟨p x,
      Finset.mem_inter.mpr ⟨Perm.apply_mem_support.mpr hp,hqpx⟩,p.symm_apply_apply x⟩
  · have hpx : p x = x := not_ne_iff.mp (mt Perm.mem_support.mpr hp)
    have hpqx : q x ∈ p.support := Perm.mem_support.mpr (by rwa [hpx] at h)
    apply Finset.mem_union_right
    exact Finset.mem_map.mpr ⟨q x,
      Finset.mem_inter.mpr ⟨hpqx,Perm.apply_mem_support.mpr hq⟩,q.symm_apply_apply x⟩
  · have hpx : p x = x := not_ne_iff.mp (mt Perm.mem_support.mpr hp)
    have hqx : q x = x := not_ne_iff.mp (mt Perm.mem_support.mpr hq)
    exact (h (by rw [hpx,hqx,hpx])).elim

theorem perm_commutator_support_card_le_three_inter (p q : Perm X) :
    (((p*q)*((q*p)⁻¹)).support).card ≤ 3*(p.support ∩ q.support).card := by
  let C := p.support ∩ q.support
  let S := ((p*q)*((q*p)⁻¹)).support
  let D := S.map (q*p).symm.toEmbedding
  have hsub : D ⊆ C ∪ C.map p.symm.toEmbedding ∪ C.map q.symm.toEmbedding := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    have hy' : ((p*q)*((q*p)⁻¹)) y ≠ y := Perm.mem_support.mp hy
    apply perm_disagreement_mem_overlap_union_preimages
    intro he
    apply hy'
    rw [Perm.mul_apply]
    exact he.trans ((q*p).apply_symm_apply y)
  calc
    S.card = D.card := by simp [D]
    _ ≤ (C ∪ C.map p.symm.toEmbedding ∪ C.map q.symm.toEmbedding).card :=
      Finset.card_le_card hsub
    _ ≤ (C ∪ C.map p.symm.toEmbedding).card + (C.map q.symm.toEmbedding).card :=
      Finset.card_union_le _ _
    _ ≤ C.card + (C.map p.symm.toEmbedding).card + (C.map q.symm.toEmbedding).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = 3*C.card := by simp only [Finset.card_map]; omega

theorem perm_mul_ne_mul_of_maps_support_outside (p q : Perm X) {x : X}
    (hx : x ∈ p.support) (hqx : q x ∉ p.support) : p*q ≠ q*p := by
  intro h
  have hfix : p (q x) = q x := not_ne_iff.mp (mt Perm.mem_support.mpr hqx)
  have he : p (q x) = q (p x) := congrArg (fun r : Perm X => r x) h
  exact (Perm.mem_support.mp hx) (q.injective (he.symm.trans hfix))

theorem perm_commutator_ne_one_of_maps_support_outside (p q : Perm X) {x : X}
    (hx : x ∈ p.support) (hqx : q x ∉ p.support) : (p*q)*((q*p)⁻¹) ≠ 1 :=
  fun h => perm_mul_ne_mul_of_maps_support_outside p q hx hqx (mul_inv_eq_one.mp h)

end Erdos1162
end M621

section M622
namespace Erdos1162

theorem bochert_degree_le_ten_mul {m n : ℕ} (hm : 4 ≤ m)
    (h : (m-3)*(n-m) ≤ 3*(m-1)^2) : n ≤ 10*m := by
  have hpoly : 3*(m-1)^2 ≤ (m-3)*(9*m) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 4+k-1=k+3 by omega,show 4+k-3=k+1 by omega]
    nlinarith [Nat.zero_le (k*k)]
  have hdiff : n-m ≤ 9*m := Nat.le_of_mul_le_mul_left (h.trans hpoly) (by omega)
  omega

theorem bochert_degree_le_ten_mul_of_coefficient {a m n : ℕ} (hm : 4 ≤ m)
    (hma : m ≤ 3*(a+1)) (han : a*(n-m) ≤ (m-1)^2) : n ≤ 10*m := by
  have hcoeff : m-3 ≤ 3*a := by omega
  apply bochert_degree_le_ten_mul hm
  calc
    _ ≤ (3*a)*(n-m) := Nat.mul_le_mul_right _ hcoeff
    _ = 3*(a*(n-m)) := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ han

end Erdos1162
end M622
