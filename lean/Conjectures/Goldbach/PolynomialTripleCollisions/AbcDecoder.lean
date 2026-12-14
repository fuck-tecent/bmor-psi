import Conjectures.Goldbach.PolynomialTripleCollisions.AbcObstruction
import Conjectures.Goldbach.PolynomialTripleCollisions.AbcPolar
import Conjectures.Goldbach.PolynomialTripleCollisions.AbcWitt
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationAffine
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationMatrix
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationPolynomial
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/- Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
SPDX-License-Identifier: Apache-2.0
Original paths and changes follow. See LICENSE for the full license. -/

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/Block.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

section

open Finsupp

variable {ι σ M N : Type*}

section
variable [Finite ι] [AddCommMonoid M]

def joinAddEquiv : (ι → σ →₀ M) ≃+ ((ι × σ) →₀ M) :=
  addEquivFunOnFinite.symm.trans curryAddEquiv.symm

@[simp] theorem joinAddEquiv_apply (f : ι → σ →₀ M) (x : ι × σ) :
    joinAddEquiv f x = f x.1 x.2 := rfl

@[simp] theorem curry_joinAddEquiv (f : ι → σ →₀ M) (i : ι) :
    (joinAddEquiv f).curry i = f i := by
  ext; rfl

@[simp] theorem joinAddEquiv_curry (f : (ι × σ) →₀ M) :
    joinAddEquiv f.curry = f := by
  ext; rfl
end

variable [Fintype ι]

theorem sum_mapDomain_mk [AddCommMonoid M] (f : ι → σ →₀ M) :
    ∑ i, mapDomain (Prod.mk i) (f i) = joinAddEquiv f := by
  ext ⟨i, j⟩
  rw [finsetSum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact mapDomain_apply_of_injective (Prod.mk_right_injective i) _ _
  · rintro k _ h
    apply mapDomain_of_notMem_range
    rintro ⟨_, he⟩
    exact h (congrArg Prod.fst he)

theorem weight_eq_sum_curry [Semiring M] [AddCommMonoid N] [Module M N]
    (w : ι × σ → N) (f : (ι × σ) →₀ M) :
    weight w f = ∑ i, weight (fun x => w (i, x)) (f.curry i) := by
  have h := f.sum_curry_index (fun i x c => c • w (i, x))
  rw [sum_fintype _ _ (by simp)] at h
  simpa only [Prod.mk.eta, weight_apply] using h.symm

theorem weight_joinAddEquiv [Semiring M] [AddCommMonoid N] [Module M N]
    (w : ι × σ → N) (f : ι → σ →₀ M) :
    weight w (joinAddEquiv f) = ∑ i, weight (fun x => w (i, x)) (f i) := by
  rw [weight_eq_sum_curry]
  simp

end

open MvPolynomial

variable {ι σ R : Type*} [CommSemiring R]

variable [Fintype ι]

theorem prod_rename_monomial (d : ι → σ →₀ ℕ) (a : ι → R) :
    ∏ i, rename (Prod.mk i) (monomial (d i) (a i)) =
      monomial (joinAddEquiv d) (∏ i, a i) := by
  simp only [rename_monomial, ← monomial_sum_prod, sum_mapDomain_mk]

theorem coeff_prod_rename (f : ι → MvPolynomial σ R) (d : ι → σ →₀ ℕ) :
    (∏ i, rename (Prod.mk i) (f i)).coeff (joinAddEquiv d) = ∏ i, (f i).coeff (d i) := by
  classical
  have expand (i : ι) : rename (Prod.mk i) (f i) =
      ∑ m ∈ (f i).support, rename (Prod.mk i) (monomial m ((f i).coeff m)) := by
    conv_lhs => rw [(f i).as_sum, map_sum]
  simp only [expand, Finset.prod_univ_sum, prod_rename_monomial, coeff_sum,
    coeff_monomial, EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Fintype.mem_piFinset, mem_support_iff, not_forall, not_not] at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) hi).symm

end OAI.NumberTheory.ABC.Decoder
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/Decode.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {k : Type*} [CommRing k]
  {n : ℕ} {L A R D B V M : Type*}
  [Fintype R] [DecidableEq D] [Fintype V]

def HasDecode (β : ℝ) (S : L → A → Matrix R D k) (first : A)
    (proj : Matrix B V k) (F : L → Fin n → M → Matrix V B k) : Prop :=
  ∀ (target : L) (mask : Fin n → M),
    ∃ dec : Matrix ((Fin n → B) × D) ((Fin n → V) × R) k,
      ∀ (i : L) (P : Fin n → Matrix V B k) (J : Finset (Fin n)),
        (J.card : ℝ) ≤ β * n →
        (∀ j ∉ J, P j = F i j (mask j)) →
        (∀ a, dec * (piKronecker P ⊗ₖ (S i first - S i a)) = 0) ∧
        (i = target → dec * (piKronecker P ⊗ₖ S i first)
          = piKronecker (fun j => proj * P j) ⊗ₖ (1 : Matrix D D k))

end OAI.NumberTheory.ABC.Decoder
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/GroupDefs.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.LinearAlgebra

variable {s : ℕ} {R : Type*} [CommRing R]

abbrev G (s : ℕ) (R : Type*) [CommRing R] := Unitriangular (s+1) R

structure Root (s : ℕ) where
  i : Fin (s+1)
  j : Fin (s+1)
  lt : i < j
  deriving DecidableEq

theorem Root.ext {x y : Root s} (h : x.i = y.i) (k : x.j = y.j) : x = y := by
  cases x
  cases y
  simp only at h k
  cases h
  cases k
  rfl

theorem Root.ext_iff {x y : Root s} : x = y ↔ x.i = y.i ∧ x.j = y.j :=
  ⟨fun e => ⟨congrArg Root.i e, congrArg Root.j e⟩,fun e => Root.ext e.1 e.2⟩

instance : Fintype (Root s) := Fintype.ofInjective
  (fun r => (r.i, r.j)) (fun _ _ h => Root.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

def Root.simple (i : Fin s) : Root s :=
  ⟨i.castSucc, i.succ, Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)⟩

def Root.top (s : ℕ) [NeZero s] : Root s :=
  ⟨0, Fin.last _, Fin.mk_lt_mk.mpr (NeZero.pos _)⟩

def Root.step (r : Root s) : ℕ := r.j.val - r.i.val

def entry (g : G s R) (r : Root s) : R :=
  g r.i r.j

def G.ofEntry (f : Root s → R) : G s R :=
  Unitriangular.ofUpper fun ij => f ⟨ij.val.1, ij.val.2, ij.property⟩

def Root.elem (r : Root s) (x : R) : G s R where
  toMatrix := Matrix.transvection r.i r.j x
  diag_one i := by
    have h : ¬ (r.i = i ∧ r.j = i) := fun h => r.lt.ne (h.1.trans h.2.symm)
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.single_apply, ite_eq_right h, add_zero]
  below_diag_zero {i j} l := by
    have h : ¬ (r.i = i ∧ r.j = j) := by
      rintro ⟨rfl, rfl⟩
      exact r.lt.not_gt l
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne l.ne',
      Matrix.single_apply, ite_eq_right h, add_zero]

def simple (i : Fin s) (x : R) : G s R := (Root.simple i).elem x

def central (s : ℕ) [NeZero s] (x : R) : G s R := (Root.top s).elem x

end OAI.NumberTheory.ABC.Decoder
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/Packet.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

namespace OAI.NumberTheory.ABC.Decoder

structure Packet (G : Type) (p : ℕ) [Fact p.Prime] where
  V : Type
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  π : Matrix B V (ZMod p)
  F : G → Matrix V B (ZMod p)
  left_inv (g : G) : π * F g = 1

instance Packet.finVInst {G : Type} {p : ℕ} [Fact p.Prime] (d : Packet G p) : Fintype d.V := d.finV
instance Packet.decVInst {G : Type} {p : ℕ} [Fact p.Prime] (d : Packet G p) : DecidableEq d.V := d.decV
instance Packet.inhVInst {G : Type} {p : ℕ} [Fact p.Prime] (d : Packet G p) : Nonempty d.V := d.inhV
instance Packet.finBInst {G : Type} {p : ℕ} [Fact p.Prime] (d : Packet G p) : Fintype d.B := d.finB
instance Packet.decBInst {G : Type} {p : ℕ} [Fact p.Prime] (d : Packet G p) : DecidableEq d.B := d.decB
instance Packet.inhBInst {G : Type} {p : ℕ} [Fact p.Prime] (d : Packet G p) : Nonempty d.B := d.inhB

abbrev PacketSys (G : Type) := ∀ (p : ℕ) [Fact p.Prime], Packet G p

end OAI.NumberTheory.ABC.Decoder
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/PacketCartier.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

namespace OAI.NumberTheory.ABC.Decoder.Cartier

noncomputable section

open Polynomial

section

variable {R : Type*} [CommSemiring R] {P : ℕ}

def top (P : ℕ) (f : R[X]) : R[X] := (contract P (X * f)).divX

theorem coeff_top (hP : 0 < P) (f : R[X]) (h : ℕ) :
    (top P f).coeff h = f.coeff (h * P + (P - 1)) := by
  rw [top, coeff_divX, coeff_contract hP.ne', Nat.add_mul, Nat.one_mul,
      show h * P + P = h * P + (P - 1) + 1 by omega, coeff_X_mul]

theorem top_add (hP : 0 < P) (f g : R[X]) : top P (f + g) = top P f + top P g := by
  ext
  simp only [coeff_top hP, coeff_add]

theorem top_mul_C (hP : 0 < P) (f : R[X]) (a : R) : top P (f * C a) = top P f * C a := by
  ext
  simp only [coeff_top hP, coeff_mul_C]

theorem top_mul_X_pow (hP : 0 < P) (f : R[X]) :
    top P (f * X ^ P) = top P f * X := by
  ext n
  cases n with
  | zero =>
    rw [coeff_top hP, coeff_mul_X_pow', Nat.zero_mul, Nat.zero_add,
      ite_eq_right (by omega : ¬ P ≤ P - 1)]
    simp
  | succ n =>
    rw [coeff_top hP, coeff_mul_X, coeff_top hP, Nat.succ_mul, Nat.add_right_comm,
      coeff_mul_X_pow]

theorem top_eq_C (hP : 0 < P) {f : R[X]} (hf : f.natDegree < P) :
    top P f = C (f.coeff (P - 1)) := by
  ext n
  rw [coeff_top hP]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_mul, coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private theorem top_taylor_small (hP : 0 < P) {f : R[X]} (hf : f.natDegree < P) (x y : R) :
    top P (taylor x f) = taylor y (top P f) := by
  rw [top_eq_C hP (show (taylor x f).natDegree < P by simpa),
    top_eq_C hP hf, taylor_C]
  rcases (show f.natDegree ≤ P - 1 by omega).eq_or_lt with he | he
  · rw [← he, coeff_taylor_natDegree, coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt he, coeff_eq_zero_of_natDegree_lt (by simpa)]

theorem top_taylor (hP : 0 < P) {x y : R}
    (hxy : (X + C x)^P = X^P + C y) (f : R[X]) :
    top P (taylor x f) = taylor y (top P f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, top_add hP, hf, hg, top_add hP, map_add]
  | monomial n a =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_or_ge n P with hn|hn
      · exact top_taylor_small hP ((natDegree_monomial_le a).trans_lt hn) x y
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [← C_mul_X_pow_eq_monomial, pow_add, ← mul_assoc,
        C_mul_X_pow_eq_monomial, taylor_mul, taylor_pow, taylor_X, hxy,
        mul_add, top_add hP, top_mul_X_pow hP, top_mul_C hP,
        ih m (by omega), top_mul_X_pow hP, taylor_mul, taylor_X, mul_add]

end

section

variable {R : Type*} [CommRing R] {P : ℕ}

def lower (P : ℕ) (t : R) (f : R[X]) : R[X] := top P ((X - C t)^(P - 1) * f)

theorem natDegree_lower_le (hP : 0 < P) (t : R) {f : R[X]} {d : ℕ}
    (hd : f.natDegree ≤ d * P) : (lower P t f).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [lower, coeff_top hP]
  apply coeff_eq_zero_of_natDegree_lt
  have h : ((X - C t)^(P-1)).natDegree ≤ P-1 :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (P-1) (natDegree_X_sub_C_le t))
  have := Nat.mul_lt_mul_of_pos_right hn hP
  exact lt_of_le_of_lt natDegree_mul_le (by omega)

variable (p : ℕ) [Fact p.Prime] [CharP R p]

theorem top_taylor_int (s : ℕ) (x : ℤ) (f : R[X]) :
    top (p^s) (taylor (x : R) f) = taylor (x : R) (top (p^s) f) := by
  apply top_taylor (pow_pos (Fact.out : p.Prime).pos _)
  rw [add_pow_char_pow, ← map_pow]
  have : (x : R)^(p^s) = (x : R) := by
    simpa only [iterateFrobenius_def] using map_intCast (iterateFrobenius R p s) x
  rw [this]

theorem eval_lower (s : ℕ) (t : ℤ) (f : R[X]) :
    (lower (p^s) (t : R) f).eval (t : R) = f.eval (t : R) := by
  rw [← taylor_coeff_zero, lower, ← top_taylor_int,
    coeff_top (pow_pos (Fact.out : p.Prime).pos _), taylor_mul, taylor_pow,
    map_sub, taylor_X, taylor_C, add_sub_cancel_right, Nat.zero_mul,
    mul_comm, coeff_mul_X_pow, taylor_coeff_zero]

theorem taylor_coeff_lower_mem {V : Type*} (s : ℕ) (t : R) (x : ℤ) (h : ℕ)
    (B : Submodule R (V → R)) (f : V → R[X])
    (hf : ∀ d < (h+1) * p^s, (fun v => (taylor (x : R) (f v)).coeff d) ∈ B) :
    (fun v => (taylor (x : R) (lower (p^s) t (f v))).coeff h) ∈ B := by
  have hP := pow_pos (Fact.out : p.Prime).pos s
  suffices (∑ ij ∈ Finset.antidiagonal (h * p^s + (p^s - 1)),
      (taylor (x : R) ((X - C t) ^ (p^s - 1))).coeff ij.1 •
        (fun v => (taylor (x : R) (f v)).coeff ij.2)) ∈ B by
    refine Set.mem_of_eq_of_mem ?_ this
    funext v
    simp only [lower, ← top_taylor_int, coeff_top hP, taylor_mul, coeff_mul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine B.sum_mem fun ij hij => B.smul_mem _ (hf _ ?_)
  rw [Finset.mem_antidiagonal] at hij
  rw [Nat.succ_mul]
  omega

end

end

end OAI.NumberTheory.ABC.Decoder.Cartier
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/PacketOption.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

namespace OAI.NumberTheory.ABC.Decoder

open MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-
The proof of `optionEquivRight_monomial` adapts `optionEquivLeft_monomial`
from Mathlib.Algebra.MvPolynomial.Equiv to the right-hand equivalence.
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Johan Commelin, Mario Carneiro, Elias Judin
-/
theorem optionEquivRight_monomial (m : Option σ →₀ ℕ) (a : R) :
    optionEquivRight R σ (monomial m a) =
      monomial m.some (Polynomial.monomial (m none) a) := by
  rw [optionEquivRight_apply, aeval_monomial, Finsupp.prod_option_index]
  · rw [monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Option.elim_none, Option.elim_some, MvPolynomial.algebraMap_apply, Polynomial.algebraMap_eq,
      map_mul, map_pow, mul_assoc]
  · simp
  · intros; rw [pow_add]

theorem optionEquivRight_coeff_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (n : ℕ) :
    ((optionEquivRight R σ f).coeff m).coeff n = f.coeff (Finsupp.optionElim n m) := by
  classical
  unfold MvPolynomial.coeff
  rw [← optionEquivLeft_coeff_coeff]
  induction f using MvPolynomial.induction_on' with
  | monomial j a =>
    rw [optionEquivRight_monomial, optionEquivLeft_monomial]
    by_cases h : j.some = m <;> by_cases h' : j none = n <;>
      simp [coeff_monomial, Polynomial.coeff_monomial, h, h']
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hf, hg]

theorem optionEquivRight_eval_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (x : R) :
    ((optionEquivRight R σ f).coeff m).eval x =
      (aeval (fun i => Option.elim i (C x) X) f).coeff m := by
  have e : (mapAlgHom (Polynomial.aeval x)).comp (optionEquivRight R σ).toAlgHom =
      aeval (fun i => Option.elim i (C x) X) := by
    apply MvPolynomial.algHom_ext
    rintro (_|i) <;> simp [mapAlgHom_apply]
  rw [← e, AlgHom.comp_apply, mapAlgHom_apply, MvPolynomial.coeff_map_apply]
  simp

theorem optionEquivRight_taylor_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (x : R) :
    Polynomial.taylor x ((optionEquivRight R σ f).coeff m) =
      (optionEquivRight R σ
        (aeval (fun i => Option.elim i (C x + X none) (fun j => X (some j))) f)).coeff m := by
  have e : (mapAlgHom (Polynomial.taylorAlgHom x)).comp (optionEquivRight R σ).toAlgHom =
      (optionEquivRight R σ).toAlgHom.comp
        (aeval (fun i => Option.elim i (C x + X none) (fun j => X (some j)))) := by
    apply MvPolynomial.algHom_ext
    rintro (_|i) <;> simp [mapAlgHom_apply, add_comm]
  apply_fun fun g => (g f).coeff m at e
  rw [AlgHom.comp_apply, mapAlgHom_apply, MvPolynomial.coeff_map_apply] at e
  exact e

end OAI.NumberTheory.ABC.Decoder
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/Inflate.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open Finsupp MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Matrix Kronecker

variable {ι V σ k : Type*} [CommRing k]

def inBlocks (f : ι → σ → MvPolynomial σ k) :
    MvPolynomial (ι × σ) k →ₐ[k] MvPolynomial (ι × σ) k :=
  aeval fun x => rename (Prod.mk x.1) (f x.1 x.2)

theorem inBlocks_rename (f : ι → σ → MvPolynomial σ k) (i : ι) (g : MvPolynomial σ k) :
    inBlocks f (rename (Prod.mk i) g) = rename (Prod.mk i) (aeval (f i) g) := by
  rw [inBlocks, aeval_rename, ← AlgHom.comp_apply, comp_aeval]
  rfl

def substMatrix (addr : V → σ →₀ ℕ) (f : σ → MvPolynomial σ k) : Matrix V V k :=
  Matrix.of fun v w => (aeval f (monomial (addr v) (1 : k))).coeff (addr w)

variable [Fintype ι]

def joint (addr : V → σ →₀ ℕ) (v : ι → V) : (ι × σ) →₀ ℕ :=
  joinAddEquiv (addr ∘ v)

theorem joint_injective {addr : V → σ →₀ ℕ} (ha : Function.Injective addr) :
    Function.Injective (joint (ι := ι) addr) :=
  joinAddEquiv.injective.comp (Function.Injective.comp_left ha)

theorem jointAction (addr : V → σ →₀ ℕ) (f : ι → σ → MvPolynomial σ k)
    (v w : ι → V) :
    (inBlocks f (monomial (joint addr v) 1)).coeff (joint addr w) =
      piKronecker (fun i => substMatrix addr (f i)) v w := by
  have h := prod_rename_monomial (addr ∘ v) (fun _ => (1:k))
  rw [Finset.prod_const_one] at h
  simp only [joint, ← h, map_prod, inBlocks_rename, coeff_prod_rename]
  rfl

def coeffRow (addr : V → σ →₀ ℕ) (g : MvPolynomial (ι × σ) k) (v : ι → V) : k :=
  g.coeff (joint addr v)

private theorem coeffRow_sub (addr : V → σ →₀ ℕ) (g h : MvPolynomial (ι × σ) k) :
    coeffRow addr (g - h) = coeffRow addr g - coeffRow addr h := by
  funext v
  simp [coeffRow]

variable [DecidableEq ι] [Fintype V]

private theorem sum_joint {addr : V → σ →₀ ℕ} (ha : Function.Injective addr)
    (g : MvPolynomial (ι × σ) k) (hg : ∀ m ∈ g.support, m ∈ Set.range (joint addr)) :
    g = ∑ v, C (coeffRow addr g v) * monomial (joint addr v) 1 := by
  classical
  conv_lhs => rw [g.as_sum]
  have sub : g.support ⊆ Finset.univ.image (joint addr) := by
    intro m hm
    obtain ⟨v, rfl⟩ := hg m hm
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  rw [Finset.sum_subset sub, Finset.sum_image (joint_injective ha).injOn]
  · simp only [coeffRow, C_mul_monomial, mul_one]
  · intro m _ hm
    simp [MvPolynomial.notMem_support_iff.mp hm]

theorem coeffRow_translate {addr : V → σ →₀ ℕ} (ha : Function.Injective addr)
    (f : ι → σ → MvPolynomial σ k)
    (g : MvPolynomial (ι × σ) k) (hg : ∀ m ∈ g.support, m ∈ Set.range (joint addr)) :
    coeffRow addr (inBlocks f g) =
      coeffRow addr g ᵥ* piKronecker (fun i => substMatrix addr (f i)) := by
  conv_lhs => rw [sum_joint ha g hg]
  funext w
  simp only [coeffRow, map_sum, map_mul, algHom_C, MvPolynomial.algebraMap_eq,
    coeff_sum, coeff_C_mul, jointAction]
  rfl

variable {B R D : Type*}

private theorem pairing_zero {addr : V → σ →₀ ℕ} (ha : Function.Injective addr)
    (f : ι → σ → MvPolynomial σ k) (P Q : ι → Matrix V B k)
    (hP : ∀ i, P i = substMatrix addr (f i) * Q i)
    (g : MvPolynomial (ι × σ) k) (hg : ∀ m ∈ g.support, m ∈ Set.range (joint addr))
    (hzero : ∀ v b, piKronecker Q v b ≠ 0 →
      (inBlocks f g).coeff (joint addr v) = 0) :
    coeffRow addr g ᵥ* piKronecker P = 0 := by
  rw [funext hP, piKronecker_mul, ← Matrix.vecMul_vecMul, ← coeffRow_translate ha f g hg]
  funext b
  refine Finset.sum_eq_zero fun v _ => ?_
  change AddMonoidAlgebra.coeff _ _ * piKronecker Q v b = 0
  by_cases h : piKronecker Q v b = 0
  · rw [h, mul_zero]
  · exact mul_eq_zero_of_left (hzero v b h) _

def testMonomial (addr : V → σ →₀ ℕ) (incl : B → V) (b : ι → B) :
    MvPolynomial (ι × σ) k :=
  monomial (joint addr (incl ∘ b)) 1

def inflate (addr : V → σ →₀ ℕ) (incl : B → V)
    (F : Matrix D R (MvPolynomial (ι × σ) k)) :
    Matrix ((ι → B) × D) ((ι → V) × R) k :=
  Matrix.of fun x y => coeffRow addr (testMonomial addr incl x.1 * F x.2 y.2) y.1

private theorem pairing_test [DecidableEq V] {addr : V → σ →₀ ℕ}
    (ha : Function.Injective addr) (incl : B → V) (proj : Matrix B V k)
    (hp : ∀ b v, proj b v = if incl b = v then 1 else 0)
    (P : ι → Matrix V B k) (b c : ι → B) (t : k) :
    (coeffRow addr (testMonomial addr incl b * C t) ᵥ* piKronecker P) c =
      piKronecker (fun i => proj * P i) b c * t := by
  classical
  rw [mul_comm _ (C t), testMonomial, C_mul_monomial, mul_one]
  simp [Matrix.vecMul, dotProduct, coeffRow, coeff_monomial, (joint_injective (ι := ι) ha).eq_iff,
    piKronecker_apply, Matrix.mul_apply, hp, mul_comm t]

variable [Fintype R]

private theorem pairing_product (addr : V → σ →₀ ℕ) (incl : B → V)
    (F : Matrix D R (MvPolynomial (ι × σ) k)) (S : Matrix R D k) (P : ι → Matrix V B k)
    (b c : ι → B) (d d' : D) :
    (coeffRow addr (testMonomial addr incl b * (F * S.map (C (σ := ι × σ))) d d')
      ᵥ* piKronecker P) c =
      (inflate addr incl F * (piKronecker P ⊗ₖ S)) (b, d) (c, d') := by
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum, Fintype.sum_prod_type,
    Matrix.vecMul, dotProduct, inflate, Matrix.of_apply, coeffRow, coeff_sum, Finset.sum_mul,
    Matrix.kronecker_apply]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_assoc, mul_comm _ (C (S r d')), coeff_C_mul]
  ac_rfl

theorem inflate_correct [DecidableEq V] {addr : V → σ →₀ ℕ}
    (ha : Function.Injective addr) (incl : B → V) (proj : Matrix B V k)
    (hp : ∀ b v, proj b v = if incl b = v then 1 else 0)
    (f : ι → σ → MvPolynomial σ k)
    (F : Matrix D R (MvPolynomial (ι × σ) k)) (S : Matrix R D k) (target : Matrix D D k)
    (P Q : ι → Matrix V B k)
    (hP : ∀ i, P i = substMatrix addr (f i) * Q i)
    (h : ∀ (b : ι → B) (d d' : D),
      let g := testMonomial addr incl b *
        ((F * S.map (C (σ := ι × σ))) d d' - C (target d d'))
      (∀ m ∈ g.support, m ∈ Set.range (joint addr)) ∧
      ∀ v c, piKronecker Q v c ≠ 0 → (inBlocks f g).coeff (joint addr v) = 0) :
    inflate addr incl F * (piKronecker P ⊗ₖ S) =
      piKronecker (fun i => proj * P i) ⊗ₖ target := by
  ext ⟨b, d⟩ ⟨c, d'⟩
  rw [← pairing_product, Matrix.kronecker_apply, ← pairing_test ha incl proj hp]
  obtain ⟨hs, hz⟩ := h b d d'
  have H := pairing_zero ha f P Q hP _ hs hz
  rw [mul_sub, coeffRow_sub, Matrix.sub_vecMul, sub_eq_zero] at H
  exact congrFun H c

end OAI.NumberTheory.ABC.Decoder
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/PacketStrong.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

namespace OAI.NumberTheory.ABC.Decoder

open Polynomial

structure Packet.Strong {s p : ℕ} [Fact p.Prime] (P : Packet (G s ℤ) p)
    (a : ℝ) (q : ℕ) : Prop where
  dim : (Fintype.card P.V : ℝ) ≤ (8 * (s : ℝ)^2 / a)^(s^3 : ℕ) * Fintype.card P.B
  pop : Fintype.card P.V ≤ (4 * s^2 * q * p^s + 1)^(s^3)
  line : ∀ (σ : ℝ), 0 < σ → σ ≤ a / (2 * (s : ℝ)^3) → (s : ℝ)^3 ≤ σ * q →
    ∃ B : G s ℤ → Submodule (ZMod p) (P.V → ZMod p),
      (∀ g, LinearMap.range (P.F g).mulVecLin ≤ B g) ∧
      (∀ g, (Module.finrank (ZMod p) (B g) : ℝ) ≤
        (1 + 4 * (s : ℝ)^3 * σ / a) * Fintype.card P.B) ∧
      ∀ (g : G s ℤ) (i : Fin s) (t : ℤ) (b : P.B),
        ∃ w : P.V → Polynomial (ZMod p),
          (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
          (∀ v, (w v).eval (t : ZMod p) = P.F (g * simple i t) v b) ∧
          ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
            (fun v => (taylor (x : ZMod p) (w v)).coeff h) ∈ B (g * simple i x)

def PacketSys.Strong {s : ℕ} (P : PacketSys (G s ℤ))
    (a : ℝ) (q : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], (P p).Strong a q

end OAI.NumberTheory.ABC.Decoder
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/Ratio.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open Finsupp

variable {ι X : Type*} [Fintype ι] {w : ι → ℝ} {f : X → ι →₀ ℕ} {a : ℝ}

private theorem subdivide
    (hw : ∀ i, 0 ≤ w i) (hf : Function.Injective f)
    {m n : ℕ} [NeZero m] [NeZero n]
    (h : ∀ x, (weight w (f x) + ∑ i, w i) * n ≤ a * m) :
    Nonempty ((X × (ι → Fin n)) ↪ ({t : ι →₀ ℕ // weight w t ≤ a} × (ι → Fin m))) := by

  let e : (ℕ × Fin n) ≃ (ℕ × Fin m) :=
    (Nat.divModEquiv n).symm.trans (Nat.divModEquiv m)
  let g (p : X × (ι → Fin n)) : ι →₀ ℕ :=
    equivFunOnFinite.symm fun i => (e (f p.1 i, p.2 i)).1
  have hval (p : X × (ι → Fin n)) (i) :
      g p i * m ≤ (f p.1 i + 1) * n := by
    exact (Nat.div_mul_le_self (f p.1 i * n + (p.2 i).val) m).trans (by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (p.2 i).isLt.le _)
  have hg (p : X × (ι → Fin n)) : weight w (g p) ≤ a := by
    refine le_of_mul_le_mul_right ?_ (show 0 < (m:ℝ) by exact_mod_cast NeZero.pos m)
    refine le_trans ?_ (h p.1)
    rw [weight_apply, weight_apply, sum_fintype _ _ (by simp), sum_fintype _ _ (by simp),
      ← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [nsmul_eq_mul, ← add_one_mul]
    rw [mul_right_comm, mul_right_comm _ (w i) (n:ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hval p i) (hw i)
  refine ⟨⟨fun p => (⟨g p, hg p⟩, fun i => (e (f p.1 i, p.2 i)).2), ?_⟩⟩
  intro p q hpq
  have hp (i) : (f p.1 i, p.2 i) = (f q.1 i, q.2 i) :=
    e.injective (Prod.ext
      (congrArg (fun t => t.1.val i) hpq)
      (congrArg (fun t => t.2 i) hpq))
  exact Prod.ext (hf (Finsupp.ext fun i => congrArg Prod.fst (hp i)))
    (funext fun i => congrArg Prod.snd (hp i))

open Filter in
theorem count_ratio [Fintype X] [Fintype {t : ι →₀ ℕ // weight w t ≤ a}]
    (hw : ∀ i, 0 ≤ w i) (hf : Function.Injective f)
    (ha : 0 ≤ a) {C : ℝ} (hC : 0 < C)
    (h : ∀ x, weight w (f x) + ∑ i, w i ≤ a * C) :
    (Fintype.card X : ℝ) ≤ C ^ Fintype.card ι * Fintype.card {t : ι →₀ ℕ // weight w t ≤ a} := by
  classical
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    ((((tendsto_nat_ceil_mul_div_atTop hC.le).comp tendsto_natCast_atTop_atTop).pow _).mul_const _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let m := ⌈C * (n:ℝ)⌉₊
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨(Nat.ceil_pos.mpr (by positivity)).ne'⟩
  obtain ⟨e⟩ := subdivide hw hf (a := a) (m := m) (n := n) fun x =>
    (mul_le_mul_of_nonneg_right (h x) (Nat.cast_nonneg n)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) ha)
  simp only [Function.comp_apply]
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm ((m:ℝ)^_)]
  norm_cast
  simpa using Fintype.card_le_of_embedding e

end OAI.NumberTheory.ABC.Decoder
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/Root.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

namespace Root

variable {s : ℕ}

@[simp] theorem simple_i (i : Fin s) : (simple i).i = i.castSucc := rfl

@[simp] theorem simple_j (i : Fin s) : (simple i).j = i.succ := rfl

@[simp] theorem step_simple (i : Fin s) : (simple i).step = 1 := by
  simp [step]

@[simp] theorem top_i [NeZero s] : (top s).i = 0 := rfl

@[simp] theorem top_j [NeZero s] : (top s).j = Fin.last s := rfl

@[simp] theorem step_top [NeZero s] : (top s).step = s := by
  simp [step]

theorem step_pos (r : Root s) : 0 < r.step := Nat.sub_pos_of_lt r.lt

theorem step_le (r : Root s) : r.step ≤ s :=
  (Nat.sub_le ..).trans (Nat.le_of_lt_succ r.j.isLt)

theorem card_le (s : ℕ) : Fintype.card (Root s) ≤ s^2 := by
  let f (r : Root s) : Fin s × Fin s :=
    (⟨r.i, by have := r.lt; omega⟩, ⟨r.j.val - 1, by have := r.lt; omega⟩)
  have hf : Function.Injective f := by
    intro r t h
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Root.ext (Fin.ext h.1) (Fin.ext (by have := r.lt; have := t.lt; omega))
  simpa [pow_two] using Fintype.card_le_of_injective _ hf

abbrev Mid (r : Root s) := {k // r.i < k ∧ k < r.j}

def left (r : Root s) (k : r.Mid) : Root s := ⟨r.i, k, k.property.1⟩

def right (r : Root s) (k : r.Mid) : Root s := ⟨k, r.j, k.property.2⟩

theorem card_mid_le (r : Root s) : Fintype.card r.Mid ≤ s + 1 := by
  simpa using Fintype.card_le_of_injective (fun k : r.Mid => k.val) Subtype.val_injective

@[simp] theorem left_i (r : Root s) (k : r.Mid) : (r.left k).i = r.i := rfl

@[simp] theorem left_j (r : Root s) (k : r.Mid) : (r.left k).j = k.val := rfl

@[simp] theorem right_i (r : Root s) (k : r.Mid) : (r.right k).i = k.val := rfl

@[simp] theorem right_j (r : Root s) (k : r.Mid) : (r.right k).j = r.j := rfl

theorem step_add (r : Root s) (k : r.Mid) :
    (r.left k).step + (r.right k).step = r.step := by
  simp only [step, left_i, left_j, right_i, right_j]
  have := k.property
  omega

theorem step_left_lt (r : Root s) (k : r.Mid) : (r.left k).step < r.step := by
  have := r.step_add k
  have := (r.right k).step_pos
  omega

theorem step_right_lt (r : Root s) (k : r.Mid) : (r.right k).step < r.step := by
  have := r.step_add k
  have := (r.left k).step_pos
  omega

end Root

end OAI.NumberTheory.ABC.Decoder
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/SlotDefs.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

variable {s : ℕ}

structure Slot (s : ℕ) where
  root : Root s
  idx : Fin s
  lt : idx.val < root.step
  deriving DecidableEq

theorem Slot.ext {x y : Slot s} (h : x.root = y.root) (k : x.idx = y.idx) : x = y := by
  cases x
  cases y
  simp only at h k
  cases h
  cases k
  rfl

theorem Slot.ext_iff {x y : Slot s} : x = y ↔ x.root = y.root ∧ x.idx = y.idx :=
  ⟨fun e => ⟨congrArg Slot.root e, congrArg Slot.idx e⟩,fun e => Slot.ext e.1 e.2⟩

instance : Fintype (Slot s) := Fintype.ofInjective
  (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

def Slot.central [NeZero s] (j : Fin s) : Slot s :=
  ⟨Root.top s, j, by simp [Root.step, Root.top]⟩

def smallWt (p : ℕ) (v : Slot s) : ℝ :=
  (p : ℝ)^v.idx.val

def carnot (p : ℕ) (v : Slot s) : ℝ :=
  v.root.step * smallWt p v

abbrev Ambient (p s q : ℕ) :=
  {m : Slot s →₀ ℕ // Finsupp.weight (carnot p) m ≤ 4 * (s:ℝ)^2 * q * (p:ℝ)^(s-1)}

abbrev Aperture (p s q : ℕ) (a : ℝ) :=
  {m : Slot s →₀ ℕ // Finsupp.weight (smallWt p) m ≤ a * q * (p:ℝ)^(s-1)}

end OAI.NumberTheory.ABC.Decoder
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/Group.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.LinearAlgebra

variable {s : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem entry_ext {g h : G s R} (hgh : ∀ r, entry g r = entry h r) : g = h :=
  Unitriangular.ext_lt fun i j hij => hgh ⟨i,j,hij⟩

@[simp] theorem entry_ofEntry (f : Root s → R) (r : Root s) :
    entry (G.ofEntry f) r = f r :=
  Unitriangular.ofUpper_apply _ r.lt

@[simp] theorem ofEntry_entry (g : G s R) : G.ofEntry (entry g) = g :=
  entry_ext fun _ => entry_ofEntry ..

@[simp] theorem entry_map (f : R →+* S) (g : G s R) (r : Root s) :
    entry (Unitriangular.map f g) r = f (entry g r) := rfl

@[simp] theorem entry_one (r : Root s) : entry (1 : G s R) r = 0 :=
  Unitriangular.one_apply_ne r.lt.ne

theorem entry_mul (g h : G s R) (r : Root s) :
    entry (g * h) r = entry g r + entry h r +
      ∑ k, entry g (r.left k) * entry h (r.right k) := by
  let f (k : Fin (s+1)) := g r.i k * h k r.j
  change ∑ k, f k = g r.i r.j + h r.i r.j + ∑ k : r.Mid, f k.val
  have heq (k) : f k =
      (if r.j = k then g r.i r.j else 0) + (if r.i = k then h r.i r.j else 0) +
      (if r.i < k ∧ k < r.j then f k else 0) := by
    by_cases hkj : r.j = k
    · subst k
      simp [f, r.lt.ne]
    by_cases hik : r.i = k
    · subst k
      simp [f, r.lt.ne']
    rw [ite_eq_right hkj, ite_eq_right hik, add_zero, zero_add]
    split
    · rfl
    · rcases lt_or_gt_of_ne hik with hi|hi
      · have hj : r.j < k := by omega
        simp only [f, h.below_diag_zero hj, mul_zero]
      · simp only [f, g.below_diag_zero hi, zero_mul]
  rw [Fintype.sum_congr _ _ heq, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

namespace Root

theorem mat_elem (r : Root s) (x : R) :
    (r.elem x).toMatrix = Matrix.transvection r.i r.j x := rfl

theorem entry_elem (r : Root s) (x : R) (t : Root s) :
    entry (r.elem x) t = if r = t then x else 0 := by
  rw [entry, mat_elem, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply_ne t.lt.ne, zero_add, Matrix.single_apply]
  simp only [Root.ext_iff]

@[simp] theorem elem_zero (r : Root s) : r.elem (0:R) = 1 := by
  apply Unitriangular.toMatrix_injective
  rw [mat_elem, Unitriangular.toMatrix_one, Matrix.transvection_zero]

theorem elem_add (r : Root s) (x y : R) : r.elem (x+y) = r.elem x * r.elem y :=
  Unitriangular.toMatrix_injective (Matrix.transvection_mul_transvection_same _ _ r.lt.ne x y).symm

@[simp] theorem elem_neg (r : Root s) (x : R) : r.elem (-x) = (r.elem x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← elem_add, neg_add_cancel, elem_zero]

@[simp] theorem map_elem (f : R →+* S) (r : Root s) (x : R) :
    Unitriangular.map f (r.elem x) = r.elem (f x) :=
  entry_ext fun t => by simp [entry_elem, apply_ite f]

end Root

theorem entry_simple (i : Fin s) (x : R) (r : Root s) :
    entry (simple i x) r = if Root.simple i = r then x else 0 :=
  Root.entry_elem ..

@[simp] theorem simple_zero (i : Fin s) : simple i (0:R) = 1 := Root.elem_zero ..

theorem simple_add (i : Fin s) (x y : R) :
    simple i (x+y) = simple i x * simple i y :=
  Root.elem_add ..

@[simp] theorem simple_neg (i : Fin s) (x : R) : simple i (-x) = (simple i x)⁻¹ :=
  Root.elem_neg ..

@[simp] theorem map_simple (f : R →+* S) (i : Fin s) (x : R) :
    Unitriangular.map f (simple i x) = simple i (f x) :=
  Root.map_elem ..

variable (s) [NeZero s]

theorem entry_central (x : R) (r : Root s) :
    entry (central s x) r = if Root.top s = r then x else 0 :=
  Root.entry_elem ..

@[simp] theorem central_zero : central s (0:R) = 1 := Root.elem_zero ..

theorem central_add (x y : R) : central s (x+y) = central s x * central s y :=
  Root.elem_add ..

@[simp] theorem central_neg (x : R) : central s (-x) = (central s x)⁻¹ := Root.elem_neg ..

@[simp] theorem map_central (f : R →+* S) (x : R) :
    Unitriangular.map f (central s x) = central s (f x) :=
  Root.map_elem ..

theorem entry_central_mul (x : R) (g : G s R) (r : Root s) :
    entry (central s x * g) r = (if Root.top s = r then x else 0) + entry g r := by
  rw [entry_mul, entry_central, add_eq_left]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : Root.top s ≠ r.left k := by
    have hlt : (r.left k).step < (Root.top s).step := by
      rw [Root.step_top]
      exact (r.step_left_lt k).trans_le r.step_le
    exact ne_of_apply_ne _ hlt.ne'
  rw [entry_central, ite_eq_right h, zero_mul]

theorem entry_mul_central (g : G s R) (x : R) (r : Root s) :
    entry (g * central s x) r = entry g r + if Root.top s = r then x else 0 := by
  rw [entry_mul, entry_central, add_eq_left]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : Root.top s ≠ r.right k := by
    have hlt : (r.right k).step < (Root.top s).step := by
      rw [Root.step_top]
      exact (r.step_right_lt k).trans_le r.step_le
    exact ne_of_apply_ne _ hlt.ne'
  rw [entry_central, ite_eq_right h, mul_zero]

theorem central_comm (x : R) (g : G s R) :
    central s x * g = g * central s x :=
  entry_ext fun r => by rw [entry_central_mul, entry_mul_central, add_comm]

end OAI.NumberTheory.ABC.Decoder
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/Orbit.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open MvPolynomial OAI.NumberTheory.ABC.Witt

def centerVar (p s : ℕ) [NeZero s] :
    W p s (MvPolynomial (Slot s) (ZMod p)) :=
  W.mk fun j => X (Slot.central j)

structure Orbit (p s : ℕ) [Fact p.Prime] [NeZero s] where

  point : G s ℤ → Slot s → MvPolynomial (Slot s) (ZMod p)
  deg g v : Deg (carnot p) (carnot p v) (point g v)

  tri g (n m : Slot s →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      coeff m (aeval (point g) (monomial n (1 : ZMod p))) = if n = m then 1 else 0

  center (g : G s ℤ) : ∃ θ : W p s (MvPolynomial (Slot s) (ZMod p)),
    WDeg (carnot p) s θ ∧ ∀ y : ℤ,
      W.map (aeval (point (g * central s y))) θ = y + centerVar p s

  line (g : G s ℤ) (i : Fin s) (t : ℤ) :
    ∃ path : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v) =
        point (g * simple i t) v) ∧
      ∀ x : ℤ, ∃ change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (x : ZMod p) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point (g * simple i x) v)

def OrbitStatement : Prop :=
  ∀ (p s : ℕ) [Fact p.Prime] [NeZero s], Nonempty (Orbit p s)

end OAI.NumberTheory.ABC.Decoder
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/Slot.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open Finsupp

variable {s : ℕ} (p : ℕ)

@[simp] theorem Slot.central_root [NeZero s] (i : Fin s) :
    (Slot.central i).root = Root.top s := rfl

@[simp] theorem Slot.central_idx [NeZero s] (i : Fin s) :
    (Slot.central i).idx = i := rfl

theorem Slot.card_le (s : ℕ) : Fintype.card (Slot s) ≤ s^3 := by
  calc
    _ ≤ Fintype.card (Root s × Fin s) := Fintype.card_le_of_injective
      (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    _ ≤ _ := by
      rw [Fintype.card_prod, Fintype.card_fin, pow_succ]
      exact Nat.mul_le_mul_right _ (Root.card_le s)

theorem smallWt_nonneg (v : Slot s) : 0 ≤ smallWt p v := by unfold smallWt; positivity

theorem smallWt_le_carnot (v : Slot s) : smallWt p v ≤ carnot p v :=
  le_mul_of_one_le_left (smallWt_nonneg ..) (by exact_mod_cast show 1 ≤ _ from v.root.step_pos)

theorem carnot_le (v : Slot s) : carnot p v ≤ s * smallWt p v :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast v.root.step_le) (smallWt_nonneg ..)

theorem weight_smallWt_le (m : Slot s →₀ ℕ) :
    weight (smallWt p) m ≤ weight (carnot p) m :=
  Witt.weight_mono (smallWt_le_carnot p) m

theorem weight_carnot_le (m : Slot s →₀ ℕ) :
    weight (carnot p) m ≤ s * weight (smallWt p) m := by
  rw [← Witt.weight_smul]
  exact Witt.weight_mono (fun v => carnot_le p v) m

variable {p} {q : ℕ} {a : ℝ}

theorem Aperture.carnot_le (ha : a ≤ 1) (m : Aperture p s q a) :
    weight (carnot p) m.val ≤ (s:ℝ)^2 * q * (p:ℝ)^(s-1) := by
  refine (weight_carnot_le ..).trans ?_
  refine (mul_le_mul_of_nonneg_left m.property (Nat.cast_nonneg s)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  have hs : (s:ℝ) ≤ s^2 := by exact_mod_cast show s ≤ s^2 by nlinarith
  gcongr
  exact (mul_le_of_le_one_right (by positivity) ha).trans hs

def Aperture.embed (ha : a ≤ 1) : Aperture p s q a ↪ Ambient p s q where
  toFun m := ⟨m.val, by
    refine (m.carnot_le ha).trans ?_
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by norm_num)⟩
  inj' _ _ h := Subtype.ext (congrArg (fun v : Ambient p s q => v.val) h)

@[simp] theorem Aperture.val_embed (ha : a ≤ 1) (m : Aperture p s q a) :
    (Aperture.embed ha m).val = m.val := rfl

instance : Nonempty (Ambient p s q) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩

theorem Aperture.nonempty (ha : 0 ≤ a) : Nonempty (Aperture p s q a) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩

variable (p) [Fact p.Prime]

theorem one_le_smallWt (v : Slot s) : 1 ≤ smallWt p v :=
  one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)

theorem smallWt_le (v : Slot s) : smallWt p v ≤ (p:ℝ)^(s-1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    (Nat.le_pred_of_lt v.idx.isLt)

theorem one_le_carnot (v : Slot s) : 1 ≤ carnot p v :=
  (one_le_smallWt ..).trans (smallWt_le_carnot ..)

noncomputable def degreeBox {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) (d : ℝ) :
    {m : ι →₀ ℕ // weight w m ≤ d} ↪ (ι → Fin (⌊d⌋₊ + 1)) where
  toFun m i := ⟨m.val i, by
    apply Nat.lt_succ_of_le
    refine (le_degree _ _).trans ?_
    apply Nat.le_floor
    rw [← Witt.weight_one]
    exact (Witt.weight_mono (v := w) hw m.val).trans m.property⟩
  inj' _ _ h := Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))

instance : Fintype (Ambient p s q) :=
  Fintype.ofInjective _ (degreeBox (one_le_carnot p) _).injective

instance : Fintype (Aperture p s q a) :=
  Fintype.ofInjective _ (degreeBox (one_le_smallWt p) _).injective

theorem Ambient.card_le :
    Fintype.card (Ambient p s q) ≤ (4 * s^2 * q * p^(s-1) + 1)^(s^3) := by
  refine le_trans (Fintype.card_le_of_injective _
    (degreeBox (one_le_carnot p) _).injective) ?_
  rw [Fintype.card_fun, Fintype.card_fin,
    ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_pow,
    ← Nat.cast_mul, Nat.floor_natCast]
  exact Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Slot.card_le s)

end OAI.NumberTheory.ABC.Decoder
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/Count.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open Finsupp

variable {s q : ℕ} (p : ℕ) [Fact p.Prime] {a : ℝ}

theorem Ambient.pop :
    Fintype.card (Ambient p s q) ≤ (4 * s^2 * q * p^s + 1)^(s^3) := by
  apply (Ambient.card_le _).trans
  have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  gcongr
  omega

private theorem ratio
    {I : Type*} [Fintype I]
    (ha : 0 < a) {C : ℝ} (hC : 1 ≤ C)
    {f : I → (Slot s →₀ ℕ)} (hf : Function.Injective f)
    {d : ℝ} (hd : ∀ i, weight (smallWt p) (f i) ≤ d * (p:ℝ)^(s-1))
    (hcost : d + (s:ℝ)^3 ≤ a * q * C) :
    (Fintype.card I : ℝ) ≤ C^(s^3 : ℕ) * Fintype.card (Aperture p s q a) := by
  apply le_trans (b := C^Fintype.card (Slot s) * Fintype.card (Aperture p s q a)) _ (by
    gcongr
    exact Slot.card_le s)
  refine count_ratio (smallWt_nonneg p) hf (by positivity) (zero_lt_one.trans_le hC) ?_
  intro i
  calc
    _ ≤ d * (p:ℝ)^(s-1) + Fintype.card (Slot s) * (p:ℝ)^(s-1) := add_le_add (hd i) (by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun (v : Slot s) _ => smallWt_le p v)
    _ ≤ (a * q * C) * (p:ℝ)^(s-1) := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ((add_le_add le_rfl ?_).trans hcost) (by positivity)
      exact_mod_cast Slot.card_le s
    _ = _ := mul_right_comm _ _ _

variable [NeZero s]

theorem Ambient.dim (ha : 0 < a) (ha' : a ≤ 1) (hq : s^3 ≤ q) :
    (Fintype.card (Ambient p s q) : ℝ) ≤
      (8 * (s:ℝ)^2 / a)^(s^3 : ℕ) * Fintype.card (Aperture p s q a) := by
  have h1 : 1 ≤ (s:ℝ)^2 := one_le_pow₀ (by exact_mod_cast NeZero.pos s)
  refine ratio p ha ((le_div_iff₀ ha).2 (by linarith))
    (f := Subtype.val) Subtype.val_injective (d := 4 * (s:ℝ)^2 * q)
    (fun m => (weight_smallWt_le ..).trans m.property) ?_
  calc
    _ ≤ 4 * (s:ℝ)^2 * q + 4 * s^2 * q := add_le_add le_rfl ((show (s:ℝ)^3 ≤ q by exact_mod_cast hq).trans
        (le_mul_of_one_le_left (by positivity) (by linarith)))
    _ = _ := by field_simp; ring

private theorem pow_small {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : n * x ≤ 1) :
    (1+x)^n ≤ 1 + 2 * (n * x) := by
  have h0 : 0 ≤ n * x := by positivity
  calc
    _ ≤ Real.exp x ^ n := pow_le_pow_left₀ (by positivity) (by
      rw [add_comm]
      exact Real.add_one_le_exp x) n
    _ = Real.exp (n * x) := (Real.exp_nat_mul ..).symm
    _ ≤ _ := (Real.exp_le_two_add_div_two_sub h0 (by linarith)).trans (by
      rw [div_le_iff₀ (by linarith)]
      nlinarith)

theorem Aperture.grow {σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hσ' : σ ≤ a / (2 * (s:ℝ)^3)) (hq : (s:ℝ)^3 ≤ σ * q) :
    (Fintype.card (Aperture p s q (a + σ)) : ℝ) ≤
      (1 + 4 * (s:ℝ)^3 * σ / a) * Fintype.card (Aperture p s q a) := by
  have hs : 0 < (s:ℝ) := by exact_mod_cast NeZero.pos s
  rw [le_div_iff₀ (by positivity)] at hσ'
  have h1 : 1 ≤ 1 + 2 * σ / a := le_add_of_nonneg_right (by positivity)
  have hcost : (a + σ) * q + (s:ℝ)^3 ≤ a * q * (1 + 2 * σ / a) := by
    exact (add_le_add le_rfl hq).trans_eq (by field_simp; ring)
  refine (ratio p ha h1 (f := Subtype.val) Subtype.val_injective
    (fun (m : Aperture p s q (a + σ)) => m.property) hcost).trans ?_
  refine mul_le_mul_of_nonneg_right ((pow_small (by positivity) ?_).trans_eq ?_) (by positivity)
  · push_cast
    rwa [← mul_div_assoc, div_le_one ha, ← mul_assoc,
      mul_comm _ σ, mul_comm _ 2]
  · push_cast
    ring

end OAI.NumberTheory.ABC.Decoder
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/OrbitNormal.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder.NormalForm

open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt

variable {p s : ℕ} [Fact p.Prime]
  {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]

variable {l h : G s (W p s R)}

section

def IsL (l : G s (W p s R)) : Prop :=
  ∀ (r : Root s) (j : Fin s), r.step ≤ j.val → (entry l r).slot j = 0

def IsH (h : G s (W p s R)) : Prop :=
  ∀ r : Root s, W.Starts r.step (entry h r)

theorem IsL.one : IsL (1 : G s (W p s R)) := by
  intro r j _
  rw [entry_one, W.slot_zero]

theorem IsH.one : IsH (1 : G s (W p s R)) := by
  intro r
  rw [entry_one]
  exact W.Starts.zero

theorem IsL.map (hl : IsL l) (f : F) : IsL (Unitriangular.map (W.map f) l) := by
  intro r j hj
  rw [entry_map, W.slot_map, hl r j hj, map_zero]

theorem IsH.map (hh : IsH h) (f : F) : IsH (Unitriangular.map (W.map f) h) := by
  intro r j hj
  rw [entry_map, W.slot_map, hh r j hj, map_zero]

theorem IsL.central_mul [NeZero s] (hl : IsL l) (y : W p s R) :
    IsL (central s y * l) := by
  intro r j hj
  have h : Root.top s ≠ r := by
    rintro rfl
    rw [Root.step_top] at hj
    exact j.isLt.not_ge hj
  rw [entry_central_mul, ite_eq_right h, zero_add, hl r j hj]

theorem isH_simple [NeZero s] (i : Fin s) {x : W p s R} (hx : W.base x = 0) :
    IsH (simple i x) := by
  intro r
  rw [entry_simple]
  split
  · next e => rw [← e, Root.step_simple, W.starts_one_iff, hx]
  · exact W.Starts.zero

theorem IsH.mul [CharP R p] {h₁ h₂ : G s (W p s R)}
    (hh₁ : IsH h₁) (hh₂ : IsH h₂) : IsH (h₁ * h₂) := by
  intro r
  rw [entry_mul]
  refine ((hh₁ r).add (hh₂ r)).add (W.Starts.sum fun k _ => ?_)
  rw [← r.step_add k]
  exact (hh₁ _).mul (hh₂ _)

def lo (n : ℕ) (x : W p s R) : W p s R :=
  W.mk fun j => if j.val < n then x.slot j else 0

def hi (n : ℕ) (x : W p s R) : W p s R :=
  W.mk fun j => if j.val < n then 0 else x.slot j

omit [Fact p.Prime] in
@[simp] theorem slot_lo (n : ℕ) (x : W p s R) (j : Fin s) :
    (lo n x).slot j = if j.val < n then x.slot j else 0 := rfl

omit [Fact p.Prime] in
@[simp] theorem slot_hi (n : ℕ) (x : W p s R) (j : Fin s) :
    (hi n x).slot j = if j.val < n then 0 else x.slot j := rfl

theorem lo_add_hi (n : ℕ) (x : W p s R) : lo n x + hi n x = x := by
  apply W.ext; intro j
  rw [W.slot_add_of_disjoint, slot_lo, slot_hi]
  · split
    · exact add_zero _
    · exact zero_add _
  · intro j
    rw [slot_lo, slot_hi]
    split
    · exact .inr rfl
    · exact .inl rfl

theorem lo_hi_add {n : ℕ} {x y : W p s R}
    (hx : ∀ j : Fin s, n ≤ j.val → x.slot j = 0)
    (hy : W.Starts n y) :
    lo n (x + y) = x ∧ hi n (x + y) = y := by
  have hd : ∀ j, x.slot j = 0 ∨ y.slot j = 0 := by
    intro j
    rcases lt_or_ge j.val n with h | h
    · exact .inr (hy j h)
    · exact .inl (hx j h)
  constructor
  · apply W.ext; intro j
    rw [slot_lo, W.slot_add_of_disjoint _ _ hd]
    split
    · next h => rw [hy j h, add_zero]
    · next h => rw [hx j (not_lt.mp h)]
  · apply W.ext; intro j
    rw [slot_hi, W.slot_add_of_disjoint _ _ hd]
    split
    · next h => rw [hy j h]
    · next h => rw [hx j (not_lt.mp h), zero_add]

end

def splice (g : G s (W p s R)) (r : Root s) : W p s R :=
  entry g r - ∑ k, lo (r.left k).step (splice g (r.left k)) *
    hi (r.right k).step (splice g (r.right k))
termination_by r.step
decreasing_by
  · exact r.step_left_lt k
  · exact r.step_right_lt k

theorem splice_eq (g : G s (W p s R)) (r : Root s) :
    splice g r = entry g r - ∑ k, lo (r.left k).step (splice g (r.left k)) *
      hi (r.right k).step (splice g (r.right k)) := by
  rw [splice]

def N (g : G s (W p s R)) : G s (W p s R) :=
  G.ofEntry fun r => lo r.step (splice g r)

def tail (g : G s (W p s R)) : G s (W p s R) :=
  G.ofEntry fun r => hi r.step (splice g r)

theorem entry_N (g : G s (W p s R)) (r : Root s) :
    entry (N g) r = lo r.step (splice g r) :=
  entry_ofEntry _ _

theorem entry_tail (g : G s (W p s R)) (r : Root s) :
    entry (tail g) r = hi r.step (splice g r) :=
  entry_ofEntry _ _

theorem isL_N (g : G s (W p s R)) : IsL (N g) := by
  intro r j hj
  rw [entry_N, slot_lo, ite_eq_right hj.not_gt]

theorem isH_tail (g : G s (W p s R)) : IsH (tail g) := by
  intro r j hj
  rw [entry_tail, slot_hi, ite_eq_left hj]

theorem factor (g : G s (W p s R)) : N g * tail g = g := by
  apply entry_ext
  intro r
  rw [entry_mul]
  simp only [entry_N, entry_tail]
  rw [lo_add_hi, splice_eq, sub_add_cancel]

theorem splice_mul (hl : IsL l) (hh : IsH h) (r : Root s) :
    splice (l * h) r = entry l r + entry h r := by
  induction r using (measure Root.step).wf.induction with
  | h r ih =>
    rw [splice_eq, entry_mul, add_sub_assoc, add_eq_left, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih _ (r.step_left_lt k), ih _ (r.step_right_lt k),
      (lo_hi_add (hl _) (hh _)).1, (lo_hi_add (hl _) (hh _)).2]

theorem N_unique (hl : IsL l) (hh : IsH h) : N (l * h) = l := by
  apply entry_ext
  intro r
  rw [entry_N, splice_mul hl hh, (lo_hi_add (hl _) (hh _)).1]

theorem tail_unique (hl : IsL l) (hh : IsH h) : tail (l * h) = h := by
  have hf := factor (l * h)
  rw [N_unique hl hh] at hf
  exact mul_left_cancel hf

theorem map_N (f : F) (g : G s (W p s R)) :
    Unitriangular.map (W.map f) (N g) = N (Unitriangular.map (W.map f) g) := by
  have hf := N_unique ((isL_N g).map f) ((isH_tail g).map f)
  rw [← map_mul, factor] at hf
  exact hf.symm

theorem IsL.N_eq_self (hl : IsL l) : N l = l := by
  simpa only [mul_one] using N_unique hl .one

@[simp] theorem N_one : N (1 : G s (W p s R)) = 1 :=
  IsL.one.N_eq_self

theorem isH_of_N_eq_one {g : G s (W p s R)} (h : N g = 1) : IsH g := by
  rw [← factor g, h, one_mul]
  exact isH_tail g

section
variable [CharP R p]

theorem N_mul_right (g : G s (W p s R)) (hh : IsH h) : N (g * h) = N g := by
  have hf := N_unique (isL_N g) ((isH_tail g).mul hh)
  rw [← mul_assoc, factor] at hf
  exact hf

@[simp] theorem N_mul_N (g g' : G s (W p s R)) : N (g * N g') = N (g * g') := by
  rw [← N_mul_right _ (isH_tail g'), mul_assoc, factor]

theorem IsH.inv (hh : IsH h) : IsH h⁻¹ := by
  apply isH_of_N_eq_one
  rw [← N_mul_right _ hh, inv_mul_cancel, N_one]

end

def coords (g : G s (W p s R)) (v : Slot s) : R :=
  (entry g v.root).slot v.idx

def cell (p : ℕ) [Fact p.Prime] (x : Slot s → R) : G s (W p s R) :=
  G.ofEntry fun r =>
    W.mk fun j => if h : j.val < r.step then x ⟨r, j, h⟩ else 0

theorem slot_cell (x : Slot s → R) (r : Root s) (j : Fin s) :
    (entry (cell p x) r).slot j = if h : j.val < r.step then x ⟨r, j, h⟩ else 0 := by
  rw [cell, entry_ofEntry]

theorem isL_cell (x : Slot s → R) : IsL (cell p x) := by
  intro r j hj
  rw [slot_cell, dite_eq_right hj.not_gt]

@[simp] theorem coords_cell (x : Slot s → R) : coords (cell p x) = x := by
  funext v
  rw [coords, slot_cell, dite_eq_left v.lt]

theorem IsL.cell_coords (hl : IsL l) : cell p (coords l) = l := by
  apply entry_ext
  intro r
  apply W.ext; intro j
  rw [slot_cell]
  split
  · rfl
  · next h => exact (hl _ _ (not_lt.mp h)).symm

@[simp] theorem N_cell (x : Slot s → R) : N (cell p x) = cell p x :=
  (isL_cell x).N_eq_self

@[simp] theorem cell_coords_N (g : G s (W p s R)) :
    cell p (coords (N g)) = N g :=
  (isL_N _).cell_coords

theorem map_coords (f : F) (g : G s (W p s R)) (v : Slot s) :
    f (coords g v) = coords (Unitriangular.map (W.map f) g) v := rfl

theorem map_cell (f : F) (x : Slot s → R) :
    Unitriangular.map (W.map f) (cell p x) = cell p (fun v => f (x v)) := by
  apply entry_ext
  intro r
  apply W.ext; intro j
  rw [entry_map, W.slot_map, slot_cell, slot_cell]
  split
  · rfl
  · rw [map_zero]

end OAI.NumberTheory.ABC.Decoder.NormalForm
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/PacketFrame.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section
namespace OAI.NumberTheory.ABC.Decoder

open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s]

def Orbit.pointMat (o : Orbit p s) (q : ℕ) (g : G s ℤ) :
    Matrix (Ambient p s q) (Ambient p s q) (ZMod p) :=
  .of fun u v => (aeval (o.point g) (monomial u.val (1 : ZMod p))).coeff v.val

def testProj (p s q : ℕ) (a : ℝ) :
    Matrix (Aperture p s q a) (Ambient p s q) (ZMod p) :=
  .of fun b v => if b.val = v.val then 1 else 0

omit [NeZero s] in
theorem testProj_apply {q : ℕ} {a : ℝ} (ha : a ≤ 1)
    (b : Aperture p s q a) (v : Ambient p s q) :
    testProj p s q a b v = if Aperture.embed ha b = v then 1 else 0 := by
  rw [testProj, Matrix.of_apply]
  exact if_congr (Subtype.coe_inj (a := Aperture.embed ha b)) rfl rfl

structure FrameData (o : Orbit p s) (q : ℕ) (a : ℝ) where
  nonempty : Nonempty (Aperture p s q a)
  frame : G s ℤ → Matrix (Ambient p s q) (Aperture p s q a) (ZMod p)
  left_inv (g : G s ℤ) : testProj p s q a * frame g = 1

  liftAmbient (g : G s ℤ)
      (P : Matrix (Ambient p s q) (Aperture p s q a) (ZMod p)) :
    ∃ Q, P = o.pointMat q g * Q ∧
      (P = frame g → ∀ v : Ambient p s q,
        a * q * (p : ℝ)^(s-1) < Finsupp.weight (smallWt p) v.val → ∀ b, Q v b = 0)

def FrameData.packet {o : Orbit p s} {q : ℕ} {a : ℝ}
    (d : FrameData o q a) : Packet (G s ℤ) p where
  V := Ambient p s q
  B := Aperture p s q a
  inhB := d.nonempty
  π := testProj p s q a
  F := d.frame
  left_inv := d.left_inv

def FrameStatement : Prop :=
  ∀ (p s : ℕ) [Fact p.Prime] [NeZero s] (o : Orbit p s)
    (q : ℕ) (a : ℝ), 2 ≤ s → s^3 ≤ q → 0 < a → a ≤ 1/4 →
    ∃ d : FrameData o q a, d.packet.Strong a q

end OAI.NumberTheory.ABC.Decoder
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/Spec.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.ABC.Witt Polar Filter

def Packet.Robust {s p : ℕ} [NeZero s] [Fact p.Prime]
    (P : Packet (G s ℤ) p) (a : ℝ) (q : ℕ) : Prop :=
  ∀ {n : ℕ} {σ L Alt Row Col : Type}
    [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ}
    {z : L → σ → ℤ} {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
    {D degree radius β : ℝ},
    Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)) →
    (∀ target, HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius) →
    0 ≤ D → degree ≤ D → 0 ≤ β →
    (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius →
    HasDecode β S first P.π
      (fun i j mask => P.F (mask * central s (∑ x, A j x * z i x)))

def Spec : Prop :=
  ∀ (s : ℕ) [NeZero s], 2 ≤ s →
    ∀ (a : ℝ), 0 < a → a ≤ 1/4 →
      ∀ q : ℕ, s^3 ≤ q → ∃ P : PacketSys (G s ℤ),
        P.Strong a q ∧ ∀ (p : ℕ) [Fact p.Prime], (P p).Robust a q

end OAI.NumberTheory.ABC.Decoder
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/JetDecode.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.ABC.Witt Finsupp MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {s p q n : ℕ} {a : ℝ}

def channelWt (p : ℕ) (i : Fin n) (x : Fin n × Slot s) : ℝ :=
  if x.1 = i then carnot p x.2 else 0

theorem weight_channelWt (i : Fin n) (m : (Fin n × Slot s) →₀ ℕ) :
    weight (channelWt p i) m = weight (carnot p) (m.curry i) := by
  rw [weight_eq_sum_curry, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [channelWt]
  · intro j _ hj
    simp [channelWt, hj, weight_apply]

private theorem test_deg (ha : a ≤ 1) (b : Fin n → Aperture p s q a) (i : Fin n) :
    Deg (channelWt p i) ((s : ℝ)^2 * q * (p : ℝ)^(s-1))
      (testMonomial (k := ZMod p) Subtype.val (Aperture.embed ha) b) := by
  apply Deg.monomial
  rw [weight_channelWt, joint, curry_joinAddEquiv]
  exact (b i).carnot_le ha

private theorem support_tested (ha : a ≤ 1) (b : Fin n → Aperture p s q a)
    {f : MvPolynomial (Fin n × Slot s) (ZMod p)}
    (hf : ∀ i, Deg (channelWt p i) ((s : ℝ)^2 * q * (p : ℝ)^(s-1)) f) :
    ∀ m ∈ (testMonomial Subtype.val (Aperture.embed ha) b * f).support,
      m ∈ Set.range (joint (Subtype.val : Ambient p s q → _)) := by
  intro m hm
  refine ⟨fun i => ⟨m.curry i, ?_⟩, joinAddEquiv_curry _⟩
  rw [← weight_channelWt i m]
  refine ((test_deg ha b i).mul (hf i) m hm).trans ?_
  rw [← two_mul, ← mul_assoc, ← mul_assoc]
  gcongr
  norm_num

private theorem joint_budget (ha : 0 ≤ a) {β : ℝ}
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (v : Fin n → Ambient p s q)
    (hv : ∀ j ∉ J, weight (smallWt p) (v j).val ≤ a * q * (p : ℝ)^(s-1)) :
    weight (fun x => smallWt p x.2) (joint Subtype.val v) ≤
      (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ)^(s-1) := by
  let aperture := a * q * (p : ℝ)^(s-1)
  let cutoff := 4 * (s : ℝ)^2 * q * (p : ℝ)^(s-1)
  have ha' : 0 ≤ aperture := by dsimp [aperture]; positivity
  rw [joint, weight_joinAddEquiv]
  calc
    _ ≤ ∑ j, (aperture + if j ∈ J then cutoff else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split
      · exact (weight_smallWt_le p (v j).val).trans
          ((v j).property.trans (le_add_of_nonneg_left ha'))
      · rw [add_zero]
        exact hv j ‹_›
    _ = n * aperture + J.card * cutoff := by
      simp [Finset.sum_add_distrib]
    _ ≤ n * aperture + β * n * cutoff := by
      have : 0 ≤ cutoff := by dsimp [cutoff]; positivity
      gcongr
    _ = _ := by dsimp [aperture, cutoff]; ring

variable [Fact p.Prime] [NeZero s] {o : Orbit p s}
variable {Row Col : Type*} [Fintype Row] {β radius : ℝ}

def Residual (q : ℕ) (o : Orbit p s) (g : Fin n → G s ℤ) (radius : ℝ)
    (f : MvPolynomial (Fin n × Slot s) (ZMod p)) : Prop :=
  (∀ i, Deg (channelWt p i) ((s : ℝ)^2 * q * (p : ℝ)^(s-1)) f) ∧
  High (fun x => smallWt p x.2) radius
    (inBlocks (fun j => o.point (g j)) f)

theorem readJets (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hr : (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ)^(s-1) ≤ radius)
    (g : Fin n → G s ℤ)
    (F : Matrix Col Row (MvPolynomial (Fin n × Slot s) (ZMod p)))
    (S : Matrix Row Col (ZMod p)) (target : Matrix Col Col (ZMod p))
    (P : Fin n → Matrix (Ambient p s q) (Aperture p s q a) (ZMod p))
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (hP : ∀ j ∉ J, P j = fr.frame (g j))
    (h : ∀ d d', Residual q o g radius
      ((F * S.map (C (σ := Fin n × Slot s))) d d' - C (target d d'))) :
    inflate Subtype.val (Aperture.embed (p := p) (s := s) (q := q) ha') F * (piKronecker P ⊗ₖ S) =
      piKronecker (fun j => testProj p s q a * P j) ⊗ₖ target := by
  choose Q hQ hgood using fun j => fr.liftAmbient (g j) (P j)
  refine inflate_correct Subtype.val_injective _ _ (testProj_apply ha')
    (fun j => o.point (g j)) F S target P Q ?_ ?_
  · exact hQ
  intro b d d'
  refine ⟨support_tested ha' b (h d d').1, ?_⟩
  intro v c nz
  rw [piKronecker_apply, Finset.prod_ne_zero_iff] at nz
  rw [map_mul]
  apply ((h d d').2.mul_left (fun x => smallWt_nonneg ..)).coeff_eq_zero
  refine (joint_budget ha J hJ v ?_).trans hr
  intro j hj
  exact le_of_not_gt fun hx =>
    nz j (Finset.mem_univ j) (hgood j (hP j hj) (v j) hx (c j))

end OAI.NumberTheory.ABC.Decoder
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/PacketConstruct.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.Orbit

open Matrix (BlockUnitriangular)

open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s] (o : Orbit p s)
  (q : ℕ) (a : ℝ) (g : G s ℤ)

def gen (m : Slot s →₀ ℕ) (v : Ambient p s q) : ZMod p :=
  (aeval (o.point g) (monomial v.val (1 : ZMod p))).coeff m

def packetSpan : Submodule (ZMod p) (Ambient p s q → ZMod p) :=
  Submodule.span _ (Set.range fun b : Aperture p s q a => o.gen q g b.val)

theorem finrank_packetSpan_le :
    Module.finrank (ZMod p) (o.packetSpan q a g) ≤ Fintype.card (Aperture p s q a) :=
  finrank_range_le_card (R := ZMod p) _

theorem gen_mem (m : Slot s →₀ ℕ)
    (hm : Finsupp.weight (smallWt p) m ≤ a * q * (p : ℝ)^(s-1)) :
    o.gen q g m ∈ o.packetSpan q a g :=
  Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩

theorem packetSpan_mono {a a' : ℝ} (ha : a ≤ a') :
    o.packetSpan q a g ≤ o.packetSpan q a' g := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, rfl⟩
  exact o.gen_mem _ _ _ _ (b.property.trans (by gcongr))

theorem frame_col_mem (d : FrameData o q a) (b : Aperture p s q a) :
    (d.frame g).col b ∈ o.packetSpan q a g := by
  obtain ⟨Q, hQ, hz⟩ := d.liftAmbient g (d.frame g)
  have : (d.frame g).col b = ∑ v, Q v b • o.gen q g v.val := by
    funext u
    rw [hQ, Matrix.col_apply, Matrix.mul_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun v _ => mul_comm ((o.pointMat q g) u v) _
  rw [this]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases h : Finsupp.weight (smallWt p) v.val ≤ a * q * (p : ℝ)^(s-1)
  · exact Submodule.smul_mem _ _ (o.gen_mem q a g v.val h)
  · rw [hz rfl v (lt_of_not_ge h) b, zero_smul]
    exact Submodule.zero_mem _

private theorem triangular :
    BlockUnitriangular (o.pointMat q g)
      (fun v => OrderDual.toDual (Finsupp.weight (carnot p) v.val)) := by
  intro u v h
  have huv : Finsupp.weight (carnot p) u.val ≤ Finsupp.weight (carnot p) v.val :=
    le_of_not_gt h
  rw [pointMat, Matrix.of_apply, o.tri g _ _ huv, Matrix.one_apply]
  exact if_congr Subtype.coe_inj rfl rfl

open Matrix

private theorem compressed_mul_inv (ha : a ≤ 1) :
    let C := testProj p s q a * o.pointMat q g * (testProj p s q a)ᵀ
    C * C⁻¹ = 1 := by
  intro C
  have e : C = (o.pointMat q g).submatrix (Aperture.embed ha) (Aperture.embed ha) := by
    ext
    simp [C, Matrix.mul_apply, testProj_apply ha]
  rw [e]
  exact ((triangular o q g).submatrix (Aperture.embed ha).injective).mul_inv

theorem exists_frameData (ha₀ : 0 ≤ a) (ha : a ≤ 1) : Nonempty (FrameData o q a) := by
  let M := o.pointMat q
  let S := testProj p s q a
  let C (g : G s ℤ) := S * M g * Sᵀ
  let L (g : G s ℤ) := Sᵀ * (C g)⁻¹
  refine ⟨{
    nonempty := Aperture.nonempty ha₀
    frame g := M g * L g
    left_inv := ?_
    liftAmbient := ?_
  }⟩
  · intro g
    rw [← Matrix.mul_assoc]
    unfold L
    rw [← Matrix.mul_assoc]
    exact compressed_mul_inv o q a g ha
  · intro g P
    by_cases h : P = M g * L g
    · refine ⟨L g, h, ?_⟩
      intro _ v hv b
      have z (i : Aperture p s q a) : Sᵀ v i = 0 := by
        have : i.val ≠ v.val := by
          intro e
          rw [← e] at hv
          exact hv.not_ge i.property
        simp only [S, transpose_apply, testProj, of_apply, ite_eq_right this]
      simp only [L, Matrix.mul_apply, z, zero_mul, Finset.sum_const_zero]
    · refine ⟨(o.pointMat q g)⁻¹ * P, ?_, fun he => (h he).elim⟩
      rw [← Matrix.mul_assoc, (triangular o q g).mul_inv, Matrix.one_mul]

end OAI.NumberTheory.ABC.Decoder.Orbit
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/Parameter.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ R : Type*} [CommSemiring R]

theorem weight_option (w : σ → ℝ) (m : σ →₀ ℕ) (n : ℕ) :
    Finsupp.weight (fun i => Option.elim i 1 w) (Finsupp.optionElim n m) =
      n + Finsupp.weight w m := by
  rw [Finsupp.weight_apply, Finsupp.sum_option_index, Finsupp.weight_apply]
  · simp
  · simp
  · intros; exact add_smul _ _ _

variable {w : σ → ℝ} {f : MvPolynomial (Option σ) R}

theorem option_degree_le {d : ℝ} (hf : Deg (fun i => Option.elim i 1 w) d f)
    {m : σ →₀ ℕ} {k : ℕ} (h : d ≤ k + Finsupp.weight w m) :
    ((optionEquivRight R σ f).coeff m).natDegree ≤ k := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [optionEquivRight_coeff_coeff]
  apply hf.coeff_eq_zero
  rw [weight_option]
  refine h.trans_lt ?_
  gcongr

theorem option_degree_coarse {d : ℕ} (hw : ∀ i, 0 ≤ w i)
    (hf : Deg (fun i => Option.elim i 1 w) (d : ℝ) f) (m : σ →₀ ℕ) :
    ((optionEquivRight R σ f).coeff m).natDegree ≤ d :=
  option_degree_le hf (le_add_of_nonneg_right (Witt.weight_nonneg hw m))

theorem option_leading {d : ℝ} (hf : Deg (fun i => Option.elim i 1 w) d f)
    {m : σ →₀ ℕ} (hm : d ≤ Finsupp.weight w m) (x y : R) :
    (aeval (fun i => Option.elim i (C x) X) f).coeff m =
      (aeval (fun i => Option.elim i (C y) X) f).coeff m := by
  have h := option_degree_le hf (k := 0) (m := m) (by simpa)
  rw [← optionEquivRight_eval_coeff, ← optionEquivRight_eval_coeff,
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),
    Polynomial.eval_C, Polynomial.eval_C]

theorem option_tri [DecidableEq σ]
    {y : σ → MvPolynomial σ R} (z : σ → MvPolynomial (Option σ) R)
    (hz : ∀ i, Deg (fun j => Option.elim j 1 w) (w i) (z i))
    (h0 : ∀ i, aeval (fun j => Option.elim j (0 : MvPolynomial σ R) X) (z i) = X i)
    (h1 : ∀ i, aeval (fun j => Option.elim j 1 X) (z i) = y i)
    (n m : σ →₀ ℕ) (h : Finsupp.weight w n ≤ Finsupp.weight w m) :
    (aeval y (monomial n (1 : R))).coeff m = if n = m then 1 else 0 := by
  have hf : Deg w (Finsupp.weight w n) (monomial n (1 : R)) := Deg.monomial le_rfl
  have he := option_leading (hf.aeval hz) h 1 0
  simpa only [map_one, map_zero, ← AlgHom.comp_apply, comp_aeval, h1, h0,
    aeval_X_left_apply, coeff_monomial] using he

end OAI.NumberTheory.ABC.Decoder
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/OrbitWeights.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder.NormalForm

open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ R : Type*} [CommRing R]
variable {p s : ℕ} [Fact p.Prime]

def HasDegree (w : σ → ℝ) (g : G s (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root s, WDeg w r.step (entry g r)

def IsSmall (w : σ → ℝ) (g : G s (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root s, WLow w 1 (entry g r)

variable {w : σ → ℝ} {g h : G s (W p s (MvPolynomial σ R))}

theorem degree_N {d : Root s → ℝ}
    (hg : ∀ r, WDeg w (d r) (entry g r))
    (hd : ∀ (r : Root s) k, d (r.left k) + d (r.right k) ≤ d r) :
    ∀ r, WDeg w (d r) (entry (N g) r) := by
  have hlo {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (lo n x) := by
    intro j; rw [slot_lo]
    split
    · exact hx j
    · exact Deg.zero
  have hhi {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (hi n x) := by
    intro j; rw [slot_hi]
    split
    · exact Deg.zero
    · exact hx j
  have bound (r) : WDeg w (d r) (splice g r) := by
    induction r using (measure Root.step).wf.induction with
    | h r ih =>
      rw [splice_eq]
      refine (hg r).sub (WDeg.sum fun k _ => ?_)
      exact ((hlo (ih _ (r.step_left_lt k)) _).mul
        (hhi (ih _ (r.step_right_lt k)) _)).mono (hd r k)
  intro r
  rw [entry_N]
  exact hlo (bound r) _

theorem HasDegree.normal (hg : HasDegree w g) : HasDegree w (N g) := by
  apply degree_N hg
  intro r k
  rw [← Nat.cast_add, r.step_add]

theorem IsSmall.normal (hg : IsSmall w g) : IsSmall w (N g) := by
  simp only [IsSmall, wlow_iff_wdeg_neg] at *
  apply degree_N hg
  intros
  norm_num

variable {x : Slot s → MvPolynomial σ R}

theorem HasDegree.mul (hg : HasDegree w g) (hh : HasDegree w h) :
    HasDegree w (g * h) := by
  intro r
  rw [entry_mul]
  refine ((hg r).add (hh r)).add (WDeg.sum fun k _ => ?_)
  rw [← r.step_add k, Nat.cast_add]
  exact (hg _).mul (hh _)

theorem HasDegree.onSlot (hg : HasDegree w g) (v : Slot s) :
    Deg w (carnot p v) (coords g v) :=
  hg v.root v.idx

theorem hasDegree_cell (hx : ∀ v, Deg w (carnot p v) (x v)) :
    HasDegree w (cell p x) := by
  intro r j
  rw [slot_cell]
  split
  next h => exact hx ⟨r, j, h⟩
  · exact Deg.zero

theorem hasDegree_simple (i : Fin s) {y : W p s (MvPolynomial σ R)}
    (hy : WDeg w 1 y) : HasDegree w (simple i y) := by
  intro r
  rw [entry_simple]
  split
  next e => rwa [← e, Root.step_simple, Nat.cast_one]
  · exact WDeg.zero

theorem IsSmall.mul (hg : IsSmall w g) (hh : IsSmall w h) :
    IsSmall w (g * h) := by
  intro r
  rw [entry_mul]
  refine ((hg r).add (hh r)).add (WLow.sum fun k _ => ?_)
  exact ((hg _).mul (hh _)).mono (by norm_num)

theorem IsSmall.onSlot (hg : IsSmall w g) (v : Slot s) :
    Low w (smallWt p v) (coords g v) := by
  simpa only [one_mul, smallWt, coords] using hg v.root v.idx

theorem isSmall_cell (hx : ∀ v, Low w (smallWt p v) (x v)) :
    IsSmall w (cell p x) := by
  intro r j
  rw [slot_cell, one_mul]
  split
  next h => exact hx ⟨r, j, h⟩
  · exact Low.zero

theorem isSmall_simple (i : Fin s) {y : W p s (MvPolynomial σ R)}
    (hy : WLow w 1 y) : IsSmall w (simple i y) := by
  intro r
  rw [entry_simple]
  split
  · exact hy
  · exact WLow.zero

theorem IsSmall.conj (hg : IsSmall w g) (hw : ∀ i, 0 ≤ w i)
    (h : G s (W p s (MvPolynomial σ R))) :
    IsSmall w (h * g * h⁻¹) := by
  let I : Ideal (W p s (MvPolynomial σ R)) := {
    carrier := {y | WLow w 1 y}, add_mem' := WLow.add
    zero_mem' := WLow.zero
    smul_mem' := by
      intro x y hy
      change WLow w 1 (x * y)
      rw [← zero_add (1 : ℝ)]
      exact (WLow.any hw).mul hy
  }
  have criterion (a) : IsSmall w a ↔ Unitriangular.map (Ideal.Quotient.mk I) a = 1 := by
    constructor
    · intro ha
      apply entry_ext
      intro r
      rw [entry_map, entry_one, Ideal.Quotient.eq_zero_iff_mem]
      exact ha r
    · intro ha r
      change entry a r ∈ I
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← entry_map, ha, entry_one]
  rw [criterion, map_mul, map_mul, map_inv, (criterion g).mp hg, mul_one, mul_inv_cancel]

end OAI.NumberTheory.ABC.Decoder.NormalForm
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/PacketLine.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.Orbit

open MvPolynomial OAI.NumberTheory.ABC.Witt

private theorem combine_mem {ι σ R : Type*} [Fintype ι] [CommSemiring R]
    (f : ι → MvPolynomial σ R) (ψ : MvPolynomial σ R →ₗ[R] R)
    (B : Submodule R (ι → R))
    (h : ∀ n, ψ (monomial n 1) ≠ 0 → (fun i => (f i).coeff n) ∈ B) :
    (fun i => ψ (f i)) ∈ B := by
  classical
  let S := Finset.univ.biUnion fun i => (f i).support
  have hf i : f i = ∑ n ∈ S, (f i).coeff n • monomial n (1 : R) := by
    simp only [← map_smul, smul_eq_mul, mul_one]
    refine (as_sum (f i)).trans (Finset.sum_subset ?_ ?_)
    · intro n hn
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hn⟩
    · intro n _ hn
      rw [notMem_support_iff.mp hn, map_zero]
  have he : (fun i => ψ (f i)) =
      ∑ n ∈ S, ψ (monomial n 1) • (fun i => (f i).coeff n) := by
    funext i
    calc
      _ = ψ (∑ n ∈ S, (f i).coeff n • monomial n 1) := congrArg ψ (hf i)
      _ = _ := by simp [Finset.sum_apply, mul_comm]
  rw [he]
  refine B.sum_mem fun n _ => ?_
  by_cases hz : ψ (monomial n 1) = 0
  · rw [hz, zero_smul]; exact B.zero_mem
  · exact B.smul_mem _ (h _ hz)

variable {p s : ℕ} [Fact p.Prime] [NeZero s] (o : Orbit p s)

private theorem change_mem (q : ℕ) (a : ℝ) (g : G s ℤ)
    (change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p))
    (hc : ∀ v, Low (fun i => Option.elim i 1 (smallWt p)) (smallWt p v) (change v))
    (m : Option (Slot s) →₀ ℕ)
    (hm : Finsupp.weight (fun i => Option.elim i 1 (smallWt p)) m ≤
      a * q * (p : ℝ)^(s-1)) :
    (fun v : Ambient p s q =>
      (aeval change (aeval (o.point g) (monomial v.val (1 : ZMod p)))).coeff m)
      ∈ o.packetSpan q a g := by
  refine combine_mem (fun v : Ambient p s q =>
    aeval (o.point g) (monomial v.val (1 : ZMod p)))
    ((lcoeff (ZMod p) m).comp (aeval change).toLinearMap) (o.packetSpan q a g) ?_
  intro n hn
  have low : Low (smallWt p) (Finsupp.weight (smallWt p) n)
      (monomial n (1 : ZMod p)) := Low.monomial le_rfl
  exact o.gen_mem q a g n (((low.aeval hc) m (mem_support_iff.mpr hn)).trans hm)

variable (q : ℕ) (a σ : ℝ) (g : G s ℤ) (i : Fin s) (t : ℤ)

private def Interpolates (z : Ambient p s q → ZMod p) : Prop :=
  ∃ w : Ambient p s q → Polynomial (ZMod p),
    (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
    (∀ v, (w v).eval (t : ZMod p) = z v) ∧
    ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
      (fun v => (Polynomial.taylor (x : ZMod p) (w v)).coeff h)
      ∈ o.packetSpan q (a + σ) (g * simple i x)

private theorem gen_interpolates (m : Aperture p s q a) :
    o.Interpolates q a σ g i t (o.gen q (g * simple i t) m.val) := by
  obtain ⟨path, hd, ht, hx⟩ := o.line g i t
  let M (v : Ambient p s q) := monomial v.val (1 : ZMod p)
  let f (v : Ambient p s q) : Polynomial (ZMod p) :=
    (optionEquivRight _ _ (aeval path (M v))).coeff m.val
  have hP : 0 < p^(s-1) := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨fun v => Cartier.lower (p^(s-1)) (t : ZMod p) (f v), ?_, ?_, ?_⟩
  · intro v
    apply Cartier.natDegree_lower_le hP
    have hMv : Deg (carnot p) ((4*s^2*q*p^(s-1) : ℕ) : ℝ) (M v) := by
      push_cast
      exact Deg.monomial v.property
    exact option_degree_coarse (fun i => zero_le_one.trans (one_le_carnot _ i)) (hMv.aeval hd) _
  · intro v
    rw [Cartier.eval_lower]
    unfold f
    rw [optionEquivRight_eval_coeff, ← AlgHom.comp_apply, comp_aeval,
      show (fun v => aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v)) = _
        from funext ht]
    rfl
  · intro x h hh
    apply Cartier.taylor_coeff_lower_mem
    intro d hd

    obtain ⟨change, hc, he⟩ := hx x
    simp only [f, optionEquivRight_taylor_coeff, optionEquivRight_coeff_coeff]
    have he' (u : MvPolynomial (Slot s) (ZMod p)) :
        aeval (fun j => Option.elim j (C (x : ZMod p) + X none) (fun v => X (some v)))
            (aeval path u) =
          aeval change (aeval (o.point (g * simple i x)) u) := by
      simp only [← AlgHom.comp_apply, comp_aeval, he]
    simp only [he']
    refine o.change_mem q _ _ change hc _ ?_
    rw [weight_option, add_mul, add_mul, add_comm (_ * _ * _)]
    apply add_le_add _ m.property
    calc
      (d : ℝ) ≤ ((h : ℝ) + 1) * (p : ℝ)^(s-1) := by exact_mod_cast hd.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)

theorem packetSpan_interpolate (z : Ambient p s q → ZMod p)
    (hz : z ∈ o.packetSpan q a (g * simple i t)) :
    ∃ w : Ambient p s q → Polynomial (ZMod p),
      (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
      (∀ v, (w v).eval (t : ZMod p) = z v) ∧
      ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
        (fun v => (Polynomial.taylor (x : ZMod p) (w v)).coeff h)
        ∈ o.packetSpan q (a + σ) (g * simple i x) := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    exact o.gen_interpolates q a σ g i t m
  | zero =>
    refine ⟨fun _ => 0, by simp, by simp, fun x h _ => ?_⟩
    simp only [map_zero, Polynomial.coeff_zero]
    exact Submodule.zero_mem _
  | add y y' _ _ ih ih' =>
    obtain ⟨w, hd, he, hw⟩ := ih
    obtain ⟨w', hd', he', hw'⟩ := ih'
    refine ⟨fun v => w v + w' v, fun v => ?_, by simp [he, he'], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (hd v) (hd' v))
    · simp only [map_add, Polynomial.coeff_add]
      exact Submodule.add_mem _ (hw x h hh) (hw' x h hh)
  | smul r y _ ih =>
    obtain ⟨w, hd, he, hw⟩ := ih
    refine ⟨fun v => r • w v, fun v => ?_, by simp [Polynomial.eval_smul, he], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_smul_le _ _).trans (hd v)
    · simp only [map_smul, Polynomial.coeff_smul]
      exact Submodule.smul_mem _ r (hw x h hh)

end OAI.NumberTheory.ABC.Decoder.Orbit
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/Transfer.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.ABC.Witt MvPolynomial Polar

variable {n p s q : ℕ} [Fact p.Prime]




private def combine (θ : Fin n → (W p s (MvPolynomial (Slot s) (ZMod p)))) (i : Fin n) : W p s (MvPolynomial (Fin n × Slot s) (ZMod p)) :=
  W.map (rename (Prod.mk i)) (θ i)

private theorem combine_deg (θ : Fin n → (W p s (MvPolynomial (Slot s) (ZMod p)))) (hθ : ∀ i, WDeg (carnot p) s (θ i))
    (f : WP (Fin n) s (ZMod p)) (i : Fin n) {d : ℝ}
    (hf : Deg (fun x => if x.1 = i then wt p x else 0) d f) :
    Deg (channelWt p i) (s * d) (waeval (combine θ) f) := by
  refine (hf.scaled (Nat.cast_nonneg s)).aeval ?_
  rintro ⟨j, r⟩
  simp only [combine, W.slot_map, Pi.smul_apply, smul_eq_mul]
  split
  next h =>
    subst i
    exact (hθ j r).rename (by simp [channelWt])
  next h =>
    have hx := (hθ j r).scaled (show (0 : ℝ) ≤ 0 from le_rfl)
    rw [zero_mul] at hx
    rw [mul_zero]
    exact hx.rename (by simp [channelWt, h])

private theorem combine_subst (θ : Fin n → (W p s (MvPolynomial (Slot s) (ZMod p))))
    (c : Fin n → Slot s → MvPolynomial (Slot s) (ZMod p)) (i : Fin n) :
    W.map (inBlocks c) (combine θ i) =
      combine (fun j => W.map (aeval (c j)) (θ j)) i := by
  apply W.ext; intro r
  simp only [combine, W.slot_map, inBlocks_rename]

variable [NeZero s]

private theorem combine_high (o : Orbit p s) (g : Fin n → G s ℤ)
    (θ : Fin n → (W p s (MvPolynomial (Slot s) (ZMod p)))) (y : Fin n → ℤ)
    (hθ : ∀ i, W.map (aeval (o.point (g i))) (θ i) = y i + centerVar p s)
    (f : WP (Fin n) s (ZMod p)) {r : ℝ}
    (hf : Jet (fun i => (y i : W p s (ZMod p))) r f 0) :
    High (fun x => smallWt p x.2) r
      (inBlocks (fun i => o.point (g i)) (waeval (combine θ) f)) := by
  let center := combine (fun _ : Fin n => centerVar p s)
  have eq : inBlocks (fun i => o.point (g i)) (waeval (combine θ) f) =
      waeval center (shift (fun i => (y i : W p s (ZMod p))) f) := by
    rw [algHom_waeval, waeval_shift]
    apply waeval_congr
    intro i
    rw [combine_subst]
    simp only [center, combine, hθ, map_add, map_intCast]
  rw [eq]
  rw [Jet, sub_zero] at hf
  refine hf.aeval ?_
  rintro ⟨i, j⟩
  simp only [center, combine, W.slot_map, centerVar, rename_X]
  exact Low.X le_rfl

variable {σ : Type} [Fintype σ] {D : ℝ}

theorem exists_transfer
    (o : Orbit p s) (mask : Fin n → G s ℤ)
    (A : Fin n → σ → ℤ) (pol : Polarization A p s D (s * q * (p : ℝ)^(s-1))) :
    ∃ T : WP σ s (ZMod p) →ₗ[ZMod p] (MvPolynomial (Fin n × Slot s) (ZMod p)), T 1 = 1 ∧
      ∀ (z : σ → ℤ) (r : ℝ) (f),
        Deg (wt p) D f →
        Jet (fun i => (z i : W p s (ZMod p))) r f 0 →
        Residual q o (fun i => mask i * central s (∑ x, A i x * z x)) r (T f) := by
  choose θ hdeg hcenter using fun i => o.center (mask i)
  refine ⟨(waeval (combine θ)).toLinearMap.comp pol.T, by simp [pol.one], ?_⟩
  intro z r f hD hf
  change Residual _ _ _ _ (waeval (combine θ) (pol.T f))
  constructor
  · intro i
    exact (combine_deg θ hdeg (pol.T f) i (pol.deg f i)).mono (le_of_eq (by ring))
  · refine combine_high _ _ θ (fun i => ∑ x, A i x * z x) (fun i => hcenter i _) _ ?_
    simpa using (pol.jet hD Deg.zero hf)

end OAI.NumberTheory.ABC.Decoder
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/OrbitProof.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
noncomputable section

namespace OAI.NumberTheory.ABC.Decoder
namespace NormalForm

open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt

variable (p : ℕ) {s : ℕ} [Fact p.Prime]

private def liftZ {R : Type*} [CommRing R] :
    G s ℤ →* G s (W p s R) :=
  Unitriangular.map (Int.castRingHom (W p s R))

section
variable {R S σ : Type*} [CommRing R] [CommRing S]

private theorem entry_liftZ (g : G s ℤ) (r : Root s) :
    (entry (liftZ p g) r : W p s R) = (entry g r : ℤ) := rfl

private theorem liftZ_simple (i : Fin s) (x : ℤ) :
    liftZ p (simple i x) = simple i (x : W p s R) :=
  map_simple (Int.castRingHom (W p s R)) i x

private theorem liftZ_central [NeZero s] (x : ℤ) :
    liftZ p (central s x) = central s (x : W p s R) :=
  map_central s (Int.castRingHom (W p s R)) x

private theorem map_liftZ (f : W p s R →+* W p s S) (g : G s ℤ) :
    Unitriangular.map f (liftZ p g) = liftZ p g := by
  apply entry_ext
  intro r
  rw [entry_map, entry_liftZ, entry_liftZ, map_intCast]

variable {w : σ → ℝ}

private theorem degree_int (z : ℤ) :
    WDeg w 0 (z : W p s (MvPolynomial σ R)) := by
  rw [← map_intCast (W.map (p := p) (s := s) (C (σ := σ) (R := R)))]
  exact WDeg.map_C

private theorem hasDegree_liftZ (g : G s ℤ) :
    HasDegree w (liftZ p g : G s (W p s (MvPolynomial σ R))) := by
  intro r
  rw [entry_liftZ]
  exact (degree_int p _).mono (Nat.cast_nonneg _)

private theorem hasDegree_scaled (g : G s ℤ)
    {z : W p s (MvPolynomial σ R)} (hz : WDeg w 1 z) :
    HasDegree w (Unitriangular.scale z (liftZ p g)) := by
  intro r
  change WDeg _ _ (z ^ r.step * entry (liftZ p g) r)
  rw [entry_liftZ]
  simpa only [mul_one, add_zero] using (hz.pow r.step).mul (degree_int p (entry g r))

end

private def translate (g : G s ℤ) : G s (W p s (MvPolynomial (Slot s) (ZMod p))) :=
  N (liftZ p g * cell p X)

private def point (g : G s ℤ) : Slot s → MvPolynomial (Slot s) (ZMod p) :=
  coords (translate p g)

private theorem hasDegree_translate (g : G s ℤ) :
    HasDegree (carnot p) (translate p g) :=
  ((hasDegree_liftZ p g).mul (hasDegree_cell (fun _ => Deg.X le_rfl))).normal

private theorem aeval_translate {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (g : G s ℤ) (x : Slot s → R) :
    Unitriangular.map (W.map (aeval (R := ZMod p) x)) (translate p g) =
      N (liftZ p g * cell p x) := by
  simp only [translate, map_N, map_mul, map_liftZ, map_cell, aeval_X]

private theorem center [NeZero s] (g : G s ℤ) :
    ∃ θ : W p s (MvPolynomial (Slot s) (ZMod p)),
      WDeg (carnot p) s θ ∧ ∀ y : ℤ,
        W.map (aeval (point p (g * central s y))) θ = y + centerVar p s := by
  refine ⟨entry (translate p g⁻¹) (Root.top s), ?_, ?_⟩
  · simpa only [Root.step_top] using hasDegree_translate p g⁻¹ (Root.top s)
  intro y
  rw [← entry_map, aeval_translate, point, translate, cell_coords_N, N_mul_N,
    map_inv, map_mul, liftZ_central, mul_assoc, inv_mul_cancel_left,
    ((isL_cell _).central_mul _).N_eq_self, entry_central_mul, ite_eq_left rfl]
  congr 1
  apply W.ext
  intro j
  have hj : j.val < (Root.top s).step := by rw [Root.step_top]; exact j.isLt
  rw [slot_cell, dite_eq_left hj]
  rfl

private theorem tri (g : G s ℤ) (n m : Slot s →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      (aeval (point p g) (monomial n (1 : ZMod p))).coeff m = if n = m then 1 else 0 := by
  apply option_tri (coords (N (Unitriangular.scale (W.teich (X none)) (liftZ p g) *
    cell p (fun v => X (some v)))))
  · apply HasDegree.onSlot
    apply HasDegree.normal
    apply HasDegree.mul
    · exact hasDegree_scaled p g (WDeg.teich (Deg.X le_rfl))
    · exact hasDegree_cell fun _ => Deg.X le_rfl
  · intro v
    simp only [map_coords, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
      Option.elim_none, map_zero, Unitriangular.scale_zero, one_mul,
      map_cell, Option.elim_some, N_cell, coords_cell]
  · intro v
    simp only [map_coords, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
      Option.elim_none, map_one, Unitriangular.scale_one, map_liftZ,
      map_cell, Option.elim_some, point, translate]

variable [NeZero s]

private theorem exists_change (g : G s ℤ) (i : Fin s) (x : ℤ)
    {σ : Type*} {w : σ → ℝ} (hw : ∀ j, 0 ≤ w j)
    {Δ : G s (W p s (MvPolynomial σ (ZMod p)))} (hΔ : IsSmall w Δ)
    {u z : W p s (MvPolynomial σ (ZMod p))}
    (hu : WLow w 1 u) (hz : W.base z = x + W.base u) :
    ∃ change : Slot s → MvPolynomial σ (ZMod p),
      (∀ v, Low w (smallWt p v) (change v)) ∧
      ∀ v, coords (N (liftZ p g * simple i z * Δ)) v =
        aeval change (point p (g * simple i x) v) := by
  let h := simple i (z - (x + u))
  have hh : IsH h := isH_simple i (by rw [map_sub, map_add, map_intCast, hz, sub_self])
  have hz' : simple i z = simple i (x : W p s _) * simple i u * h := by
    unfold h
    rw [← simple_add, ← simple_add, add_sub_cancel]
  let δ := simple i u * (h * Δ * h⁻¹)
  have hδ : IsSmall w δ := (isSmall_simple i hu).mul (hΔ.conj hw h)
  have he : liftZ p g * simple i z * Δ = liftZ p (g * simple i x) * δ * h := by
    rw [hz', map_mul, liftZ_simple]
    simp only [δ, ← mul_assoc, inv_mul_cancel_right]
  refine ⟨coords (N δ), hδ.normal.onSlot, ?_⟩
  intro v
  rw [he, N_mul_right _ hh, point, map_coords, aeval_translate, cell_coords_N, N_mul_N]

private theorem line (g : G s ℤ) (i : Fin s) (t : ℤ) :
    ∃ path : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v) =
        point p (g * simple i t) v) ∧
      ∀ x : ℤ, ∃ change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (x : ZMod p) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point p (g * simple i x) v) := by
  let z : W p s (MvPolynomial (Option (Slot s)) (ZMod p)) :=
    (t : W p s _) + W.teich (X none - C (t : ZMod p))
  refine ⟨coords (N (liftZ p g * simple i z *
    cell p (fun v => X (some v)))), ?_, ?_, ?_⟩
  · apply HasDegree.onSlot
    apply HasDegree.normal
    apply HasDegree.mul
    · refine (hasDegree_liftZ p g).mul (hasDegree_simple i ?_)
      exact ((degree_int p t).mono zero_le_one).add
        (WDeg.teich ((Deg.X le_rfl).sub (Deg.C zero_le_one)))
    · exact hasDegree_cell fun _ => Deg.X le_rfl
  · intro v
    simp only [z, map_coords, map_N, map_mul, map_liftZ, map_simple, map_add, map_intCast,
      W.map_teich, map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some,
      sub_self, map_zero, add_zero, point, translate, liftZ_simple]
  · intro x
    simp only [z, map_coords, map_N, map_mul, map_liftZ, map_simple, map_add, map_intCast,
      W.map_teich, map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some]
    refine exists_change p g i x (u := W.teich (X none)) ?_ ?_ ?_ ?_
    · rintro (_ | j)
      · exact zero_le_one
      · exact pow_nonneg (Nat.cast_nonneg p) _
    · exact isSmall_cell fun _ => Low.X le_rfl
    · exact WLow.teich (Low.X le_rfl)
    · rw [map_add, map_intCast, W.base_teich, add_sub_cancel, W.base_teich]

end NormalForm

theorem orbitStatement : OrbitStatement := by
  intro p s _ _
  exact ⟨{
    point := NormalForm.point p
    deg g := (NormalForm.hasDegree_translate p g).onSlot
    tri := NormalForm.tri p
    center := NormalForm.center p
    line := NormalForm.line p
  }⟩

end OAI.NumberTheory.ABC.Decoder
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/PacketRealize.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
namespace OAI.NumberTheory.ABC.Decoder

theorem frame_realize : FrameStatement := by
  intro p s _ _ o q a _ hq ha ha'
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  obtain ⟨d⟩ := o.exists_frameData q a ha.le ha1
  refine ⟨d, {
    dim := Ambient.dim p ha ha1 hq
    pop := Ambient.pop p
    line := ?_
  }⟩
  intro σ hσ hσ' hq'
  refine ⟨o.packetSpan q (a + σ), ?_, ?_, ?_⟩
  · intro g
    change LinearMap.range (d.frame g).mulVecLin ≤ _
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact o.packetSpan_mono q g (le_add_of_nonneg_right hσ.le)
      (o.frame_col_mem q a g d b)
  · intro g
    exact (Nat.cast_le.mpr (o.finrank_packetSpan_le q (a + σ) g)).trans
      (Aperture.grow p ha hσ hσ' hq')
  · intro g i t b
    exact o.packetSpan_interpolate q a σ g i t _ (o.frame_col_mem q a _ d b)

end OAI.NumberTheory.ABC.Decoder
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/Robust.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.ABC.Witt MvPolynomial Polar OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {Row Col : Type} [Fintype Row]

section
variable {α β k : Type} [CommRing k]
  {T : MvPolynomial α k →ₗ[k] MvPolynomial β k}

private theorem transfer_C (hT : T 1 = 1) (c : k) : T (C c) = C c := by
  have : C c = c • (1 : MvPolynomial α k) := by
    rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
  rw [this, map_smul, hT, Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]

private theorem transfer_mul_C (f : MvPolynomial α k) (c : k) :
    T (f * C c) = T f * C c := by
  simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_comm (C c)] using map_smul T c f

private theorem transfer_entry (hT : T 1 = 1)
    (F : Matrix Col Row (MvPolynomial α k)) (S : Matrix Row Col k) (d e : Col) (t : k) :
    T ((F * S.map (C (σ := α))) d e - C t) =
      (F.map T * S.map (C (σ := β))) d e - C t := by
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sub, transfer_C hT, map_sum, transfer_mul_C]

private theorem deg_entry {w : α → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (F : Matrix Col Row (MvPolynomial α k)) (hF : ∀ d r, Deg w D (F d r))
    (S : Matrix Row Col k) (d e : Col) (t : k) :
    Deg w D ((F * S.map (C (σ := α))) d e - C t) := by
  rw [Matrix.mul_apply]
  refine Deg.sub (Deg.sum fun r _ => ?_) (Deg.C hD)
  rw [Matrix.map_apply, mul_comm]
  exact (hF d r).C_mul _

private theorem sub_probe (F : Matrix Col Row (MvPolynomial α k)) (S S' : Matrix Row Col k) :
    F * (S - S').map (C (σ := α)) =
      F * S.map (C (σ := α)) - F * S'.map (C (σ := α)) := by
  rw [← Matrix.mul_sub]
  congr 1
  ext; simp
end

variable {s p n q : ℕ} [NeZero s] [Fact p.Prime]
variable {σ L Alt : Type} [Fintype σ] [DecidableEq Col]
variable {A : Fin n → σ → ℤ} {z : L → σ → ℤ}
  {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
  {D degree radius β a : ℝ}



private def Reads (q : ℕ) (o : Orbit p s) (g : Fin n → G s ℤ) (radius : ℝ)
    (F : Matrix Col Row (MvPolynomial (Fin n × Slot s) (ZMod p))) (U : Matrix Row Col (ZMod p)) (Y : Matrix Col Col (ZMod p)) : Prop :=
  ∀ d e, Residual q o g radius
    ((F * U.map (C (σ := Fin n × Slot s))) d e - C (Y d e))

private def centers (s : ℕ) [NeZero s] (A : Fin n → σ → ℤ) (z : L → σ → ℤ)
    (mask : Fin n → G s ℤ) (i : L) (j : Fin n) : G s ℤ :=
  mask j * central s (∑ x, A j x * z i x)

private theorem reads_certificate
    (pol : Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hD : 0 ≤ D) (hd : degree ≤ D) (target : L)
    (hcert : HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius)
    (o : Orbit p s) (mask : Fin n → G s ℤ) :
    ∃ F : Matrix Col Row (MvPolynomial (Fin n × Slot s) (ZMod p)),
      (∀ i alt, Reads q o (centers s A z mask i) radius F (S i first - S i alt) 0) ∧
      Reads q o (centers s A z mask target) radius F (S target first) 1 := by
  obtain ⟨T, hT, ht⟩ := exists_transfer o mask A pol
  obtain ⟨F, hdeg, hdiff, hid⟩ := hcert
  have hdeg' := fun d r => (hdeg d r).mono hd
  refine ⟨F.map T, ?_, ?_⟩
  · intro i alt d e
    rw [← transfer_entry hT]
    refine ht (z i) _ _ (deg_entry hD F hdeg' _ _ _ _) ?_
    rw [Matrix.zero_apply, map_zero, sub_zero, sub_probe, Matrix.sub_apply, Jet, sub_zero]
    exact hdiff i alt d e
  · intro d e
    rw [← transfer_entry hT]
    refine ht (z target) _ _ (deg_entry hD F hdeg' _ _ _ _) ?_
    simpa only [Jet, sub_zero, Matrix.one_apply, apply_ite C, map_zero, map_one] using hid d e

variable {o : Orbit p s}

private theorem hasDecode_frame
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (pol : Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hcert : ∀ target, HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius)
    (hD : 0 ≤ D) (hd : degree ≤ D)
    (hr : (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius) :
    HasDecode β S first (testProj p s q a)
      (fun i j mask => fr.frame (mask * central s (∑ x, A j x * z i x))) := by
  intro target mask
  obtain ⟨F, hdiff, hid⟩ := reads_certificate pol hD hd target (hcert target) o mask
  refine ⟨inflate Subtype.val (Aperture.embed ha') F, ?_⟩
  intro i P J hJ hP
  constructor
  · intro alt
    rw [readJets fr ha ha' hr (centers s A z mask i) F _ 0 P J hJ hP (hdiff i alt)]
    simp
  · rintro rfl
    exact readJets fr ha ha' hr _ F _ _ P J hJ hP hid

theorem FrameData.robust
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    fr.packet.Robust a q := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pol hcert hD hd _ hr
  exact hasDecode_frame fr ha ha' pol hcert hD hd hr

theorem spec_of_orbit_frame (ho : OrbitStatement) (hf : FrameStatement) : Spec := by
  intro s _ hs a ha ha' q hq
  have both (p : ℕ) [Fact p.Prime] :
      ∃ P : Packet (G s ℤ) p, P.Strong a q ∧ P.Robust a q := by
    obtain ⟨o⟩ := ho p s
    obtain ⟨fr, hfr⟩ := hf p s o q a hs hq ha ha'
    exact ⟨fr.packet, hfr, fr.robust ha.le (ha'.trans (by norm_num))⟩
  choose P hP hd using both
  exact ⟨P, hP, hd⟩

end OAI.NumberTheory.ABC.Decoder
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Decoder/Main.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
namespace OAI.NumberTheory.ABC.Decoder

theorem decoder : Spec :=
  spec_of_orbit_frame orbitStatement frame_realize

end OAI.NumberTheory.ABC.Decoder
end
