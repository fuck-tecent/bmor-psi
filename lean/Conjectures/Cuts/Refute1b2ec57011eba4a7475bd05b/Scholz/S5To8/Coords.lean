import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S5To8.FormalSpace

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

open Finset Matrix

namespace Scholz.S58

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def SRZ (val : σ → ℤ) (R : ℕ) : Set (ZV σ) := {x | (∀ o, |x o| ≤ R) ∧ evZ val x = 0}

theorem SRZ_finite (val : σ → ℤ) (R : ℕ) : (SRZ val R).Finite := by
  apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Option σ => Set.Icc (-(R:ℤ)) R)
    (fun _ => Set.finite_Icc _ _))
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  intro o
  exact abs_le.mp (hx.1 o)

theorem smallRel_eq (val : σ → ℤ) (R : ℕ) : smallRel val R = toQ '' SRZ val R := rfl

def cand : ZV σ ⊕ Option σ → QV σ := Sum.elim toQ (fun o => Pi.single o 1)

def candZ : ZV σ ⊕ Option σ → ZV σ := Sum.elim id (fun o => Pi.single o 1)

theorem cand_eq (i : ZV σ ⊕ Option σ) : cand i = toQ (candZ i) := by
  rcases i with x | o
  · rfl
  · funext r; simp [cand, candZ, toQ, Pi.single_apply]

structure Coords (val : σ → ℤ) (R : ℕ) where
   
  col : Option σ → ZV σ ⊕ Option σ
   
  Bs : Finset (Option σ)
  kidx : Option σ → Option σ
  col_kidx : ∀ o ∈ Bs, col (kidx o) = Sum.inr o
  col_mem : ∀ k, (∃ x ∈ SRZ val R, col k = Sum.inl x) ∨ (∃ o ∈ Bs, col k = Sum.inr o)
  col_inj : Function.Injective col
   
  det_ne : (Matrix.of fun r k => candZ (col k) r).det ≠ 0
   
  rel_span : ∀ w ∈ relSpace val R, ∃ c : Option σ → ℚ,
    (∀ k, (∃ o, col k = Sum.inr o) → c k = 0) ∧
    (Matrix.of fun r k => (candZ (col k) r : ℚ)) *ᵥ c = w

namespace Coords

variable {val : σ → ℤ} {R : ℕ} (C : Coords val R)

def MZ : Matrix (Option σ) (Option σ) ℤ := Matrix.of fun r k => candZ (C.col k) r

def MQ : Matrix (Option σ) (Option σ) ℚ := Matrix.of fun r k => (candZ (C.col k) r : ℚ)

theorem MQ_eq : C.MQ = C.MZ.map (Int.castRingHom ℚ) := by
  ext r k; simp [MQ, MZ]

theorem detQ : C.MQ.det = (C.MZ.det : ℚ) := by
  rw [MQ_eq]; exact (RingHom.map_det (Int.castRingHom ℚ) C.MZ).symm

theorem detQ_ne : C.MQ.det ≠ 0 := by
  rw [detQ]; exact_mod_cast C.det_ne

theorem MQ_unit : IsUnit C.MQ := by
  rw [Matrix.isUnit_iff_isUnit_det]; exact isUnit_iff_ne_zero.mpr C.detQ_ne

theorem MQ_inj : Function.Injective C.MQ.mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr C.MQ_unit

noncomputable def coord (x : QV σ) (o : Option σ) : ℚ :=
  (Matrix.cramer C.MQ x) (C.kidx o) / C.MQ.det

theorem coord_add (x y : QV σ) (o) : C.coord (x + y) o = C.coord x o + C.coord y o := by
  simp [coord, map_add, add_div]

theorem coord_smul (a : ℚ) (x : QV σ) (o) : C.coord (a • x) o = a * C.coord x o := by
  simp [coord, map_smul, mul_div_assoc]

theorem coord_rel {w : QV σ} (hw : w ∈ relSpace val R) {o : Option σ} (ho : o ∈ C.Bs) :
    C.coord w o = 0 := by
  obtain ⟨c, hc0, hc⟩ := C.rel_span w hw
  have h1 : C.MQ *ᵥ Matrix.cramer C.MQ w = C.MQ *ᵥ (C.MQ.det • c) := by
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul]
    congr 1
    exact hc.symm
  have h2 := C.MQ_inj h1
  unfold coord
  rw [h2]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hc0 (C.kidx o) ⟨o, C.col_kidx o ho⟩, mul_zero, zero_div]

theorem coord_unit {o o' : Option σ} (ho : o ∈ C.Bs) (ho' : o' ∈ C.Bs) :
    C.coord (Pi.single o 1) o' = if o = o' then 1 else 0 := by
  have hcol : C.MQ *ᵥ Pi.single (C.kidx o) 1 = Pi.single o 1 := by
    funext r
    simp only [MQ, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single (C.kidx o)]
    · simp [C.col_kidx o ho, candZ, Pi.single_apply]
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  have h1 : C.MQ *ᵥ Matrix.cramer C.MQ (Pi.single o 1) =
      C.MQ *ᵥ (C.MQ.det • Pi.single (C.kidx o) 1) := by
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hcol]
  have h2 := C.MQ_inj h1
  unfold coord
  rw [h2]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hk : C.kidx o' = C.kidx o ↔ o = o' := by
    constructor
    · intro h
      have := congrArg C.col h
      rw [C.col_kidx o' ho', C.col_kidx o ho] at this
      exact (Sum.inr_injective this).symm
    · rintro rfl; rfl
  by_cases hoo : o = o'
  · subst hoo; simp [C.detQ_ne]
  · have : C.kidx o' ≠ C.kidx o := fun h => hoo (hk.mp h)
    simp [Pi.single_apply, this, hoo]

theorem sub_coord_mem (x : QV σ) :
    x - ∑ o ∈ C.Bs, C.coord x o • (Pi.single o 1 : QV σ) ∈ relSpace val R := by
  classical
  have hdet := C.detQ_ne
  have hx : x = (C.MQ.det)⁻¹ • (C.MQ *ᵥ Matrix.cramer C.MQ x) := by
    rw [Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  
  have hsplit : C.MQ *ᵥ Matrix.cramer C.MQ x =
      ∑ k, Matrix.cramer C.MQ x k • (fun r => (candZ (C.col k) r : ℚ)) := by
    funext r
    simp only [MQ, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  set S := Finset.univ.filter (fun k => ∃ o ∈ C.Bs, C.col k = Sum.inr o) with hS
  have hunits : ∑ k ∈ S, Matrix.cramer C.MQ x k • (fun r => (candZ (C.col k) r : ℚ)) =
      C.MQ.det • ∑ o ∈ C.Bs, C.coord x o • (Pi.single o 1 : QV σ) := by
    rw [Finset.smul_sum]
    symm
    apply Finset.sum_nbij' (fun o => C.kidx o) (fun k => (C.col k).elim (fun _ => none) id)
    · intro o ho
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨o, ho, C.col_kidx o ho⟩
    · intro k hk
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      obtain ⟨o, ho, hko⟩ := hk
      simp [hko, ho]
    · intro o ho
      simp [C.col_kidx o ho]
    · intro k hk
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      obtain ⟨o, ho, hko⟩ := hk
      simp only [hko, Sum.elim_inr, id]
      apply C.col_inj
      rw [C.col_kidx o ho, hko]
    · intro o ho
      simp only [coord, smul_smul]
      rw [mul_div_cancel₀ _ hdet]
      congr 1
      funext r
      simp [C.col_kidx o ho, candZ, Pi.single_apply]
  have hrels : ∑ k ∈ Finset.univ.filter (fun k => ¬ ∃ o ∈ C.Bs, C.col k = Sum.inr o),
      Matrix.cramer C.MQ x k • (fun r => (candZ (C.col k) r : ℚ)) ∈ relSpace val R := by
    apply Submodule.sum_mem
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    apply Submodule.smul_mem
    rcases C.col_mem k with ⟨y, hy, hky⟩ | ⟨o, ho, hko⟩
    · apply Submodule.subset_span
      refine ⟨y, hy, ?_⟩
      funext r; simp [toQ, hky, candZ]
    · exact absurd ⟨o, ho, hko⟩ hk
  have := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k => ∃ o ∈ C.Bs, C.col k = Sum.inr o)
    (fun k => Matrix.cramer C.MQ x k • (fun r => (candZ (C.col k) r : ℚ)))
  rw [← hS, hunits] at this
  have hx2 : x = ∑ o ∈ C.Bs, C.coord x o • (Pi.single o 1 : QV σ) +
      (C.MQ.det)⁻¹ • ∑ k ∈ Finset.univ.filter (fun k => ¬ ∃ o ∈ C.Bs, C.col k = Sum.inr o),
        Matrix.cramer C.MQ x k • (fun r => (candZ (C.col k) r : ℚ)) := by
    calc x = (C.MQ.det)⁻¹ • (C.MQ *ᵥ Matrix.cramer C.MQ x) := hx
      _ = _ := by rw [hsplit, ← this, smul_add, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hmain : x - ∑ o ∈ C.Bs, C.coord x o • (Pi.single o 1 : QV σ) =
      (C.MQ.det)⁻¹ • ∑ k ∈ Finset.univ.filter (fun k => ¬ ∃ o ∈ C.Bs, C.col k = Sum.inr o),
        Matrix.cramer C.MQ x k • (fun r => (candZ (C.col k) r : ℚ)) := by
    rw [sub_eq_iff_eq_add']; exact hx2
  rw [hmain]
  exact Submodule.smul_mem _ _ hrels

noncomputable def assignLin (y : Option σ → ℝ) : QV σ →ₗ[ℚ] ℝ where
  toFun x := ∑ o ∈ C.Bs, (C.coord x o : ℝ) * y o
  map_add' x x' := by
    simp only [C.coord_add, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [C.coord_smul, Rat.cast_mul, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro o _
    rw [Rat.smul_def]; ring

theorem assignLin_apply (y : Option σ → ℝ) (x : QV σ) :
    C.assignLin y x = ∑ o ∈ C.Bs, (C.coord x o : ℝ) * y o := rfl

noncomputable def assign (hnone : none ∈ C.Bs) (y : Option σ → ℝ) (hy : y none = 1) :
    Assignment val R where
  φ := C.assignLin y
  kills x hx := by
    rw [assignLin_apply]
    apply Finset.sum_eq_zero
    intro o ho
    rw [C.coord_rel hx ho]; simp
  one := by
    rw [assignLin_apply]
    have : toQ (oneZ (σ := σ)) = Pi.single none 1 := by
      funext r; simp [toQ, oneZ, Pi.single_apply]
    rw [this, Finset.sum_eq_single none]
    · rw [C.coord_unit hnone hnone]; simp [hy]
    · intro o ho hne; rw [C.coord_unit hnone ho, if_neg (Ne.symm hne)]; simp
    · intro h; exact absurd hnone h

theorem assign_z (hnone : none ∈ C.Bs) (y : Option σ → ℝ) (hy : y none = 1) (x : ZV σ) :
    (C.assign hnone y hy).z x = ∑ o ∈ C.Bs, (C.coord (toQ x) o : ℝ) * y o := rfl

end Coords

end Scholz.S58
