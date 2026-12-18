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
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S5To8.Fractions
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S5To8.Independence

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

open Finset

namespace Scholz.S58

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

noncomputable def linS (S : Finset (Option σ)) (c : Option σ → ℚ) (y : Option σ → ℝ) : ℝ :=
  ∑ o ∈ S, (c o : ℝ) * y o

theorem linS_update (S : Finset (Option σ)) (c : Option σ → ℚ) (g : Option σ → ℝ)
    {o0 : Option σ} (ho0 : o0 ∈ S) (t : ℝ) :
    linS S c (Function.update g o0 t) = linS S c g + (c o0 : ℝ) * (t - g o0) := by
  unfold linS
  rw [← Finset.add_sum_erase S _ ho0, ← Finset.add_sum_erase S _ ho0]
  have : ∑ x ∈ S.erase o0, (c x : ℝ) * Function.update g o0 t x =
      ∑ x ∈ S.erase o0, (c x : ℝ) * g x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, Function.update_self]
  ring

noncomputable def basePt (Pos : Finset (Option σ)) (a : ℝ) : Option σ → ℝ := fun o =>
  if o = none then 1 else if o ∈ Pos then a else 0

theorem aff_free_zero (S Pos : Finset (Option σ)) (c : Option σ → ℚ) (L : ℝ)
    (h : ∀ y : Option σ → ℝ, y none = 1 → (∀ p ∈ Pos, 1 ≤ y p) → L ≤ linS S c y) :
    ∀ o ∈ S, o ∉ Pos → o ≠ none → c o = 0 := by
  intro o hoS hoP hon
  by_contra hc
  have hc' : (c o : ℝ) ≠ 0 := by exact_mod_cast hc
  set g := basePt Pos 1
  set K := linS S c g
  set t : ℝ := g o + (L - K - 1) / (c o : ℝ)
  have hy := h (Function.update g o t) (by rw [Function.update_of_ne (Ne.symm hon)]; simp [g, basePt])
    (by
      intro p hp
      have hpo : p ≠ o := fun h => hoP (h ▸ hp)
      rw [Function.update_of_ne hpo]
      simp only [g, basePt]
      split_ifs <;> simp_all)
  rw [linS_update S c g hoS t] at hy
  have : (c o : ℝ) * (t - g o) = L - K - 1 := by
    simp only [t, add_sub_cancel_left]
    field_simp
  linarith

theorem aff_pos_nonneg (S Pos : Finset (Option σ)) (c : Option σ → ℚ) (L : ℝ)
    (h : ∀ y : Option σ → ℝ, y none = 1 → (∀ p ∈ Pos, 1 ≤ y p) → L ≤ linS S c y)
    (hnone : none ∉ Pos) : ∀ p ∈ Pos, p ∈ S → 0 ≤ c p := by
  intro p hpP hpS
  by_contra hc
  push_neg at hc
  have hc' : (c p : ℝ) < 0 := by exact_mod_cast hc
  set g := basePt Pos 1
  set K := linS S c g
  set t : ℝ := max 1 (g p + (L - K - 1) / (c p : ℝ))
  have hpn : p ≠ none := fun h => hnone (h ▸ hpP)
  have hy := h (Function.update g p t) (by rw [Function.update_of_ne (Ne.symm hpn)]; simp [g, basePt])
    (by
      intro p' hp'
      by_cases hpp : p' = p
      · subst hpp; rw [Function.update_self]; exact le_max_left _ _
      · rw [Function.update_of_ne hpp]
        simp only [g, basePt]
        have : p' ≠ none := fun h => hnone (h ▸ hp')
        simp [this, hp'])
  rw [linS_update S c g hpS t] at hy
  have hgp : g p = 1 := by simp [g, basePt, hpn, hpP]
  have ht : g p + (L - K - 1) / (c p : ℝ) ≤ t := le_max_right _ _
  have : (c p : ℝ) * (t - g p) ≤ L - K - 1 := by
    have h1 : (L - K - 1) / (c p : ℝ) ≤ t - g p := by linarith
    have := mul_le_mul_of_nonpos_left h1 hc'.le
    rw [mul_div_cancel₀ _ hc'.ne] at this
    linarith
  linarith

theorem aff_const_nonneg (S Pos : Finset (Option σ)) (c : Option σ → ℚ) (hnoneS : none ∈ S)
    (hnone : none ∉ Pos)
    (h : ∀ y : Option σ → ℝ, y none = 1 → (∀ p ∈ Pos, 0 < y p) → 0 ≤ linS S c y)
    (hfree : ∀ o ∈ S, o ∉ Pos → o ≠ none → c o = 0) : 0 ≤ c none := by
  by_contra hc
  push_neg at hc
  have hc' : (c none : ℝ) < 0 := by exact_mod_cast hc
  set M : ℝ := ∑ o ∈ S, |(c o : ℝ)|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  set ε : ℝ := -(c none : ℝ) / (2 * (M + 1))
  have hε : 0 < ε := by
    apply div_pos (by linarith); linarith
  have hy := h (basePt Pos ε) (by simp [basePt]) (by
    intro p hp
    have : p ≠ none := fun h => hnone (h ▸ hp)
    simp [basePt, this, hp, hε])
  
  have heval : linS S c (basePt Pos ε) ≤ (c none : ℝ) + ε * M := by
    unfold linS
    rw [← Finset.add_sum_erase S _ hnoneS]
    simp only [basePt, if_true, mul_one]
    have : ∑ x ∈ S.erase none, (c x : ℝ) * (if x = none then 1 else if x ∈ Pos then ε else 0) ≤
        ε * M := by
      calc ∑ x ∈ S.erase none, (c x : ℝ) * (if x = none then 1 else if x ∈ Pos then ε else 0)
          ≤ ∑ x ∈ S.erase none, ε * |(c x : ℝ)| := by
            apply Finset.sum_le_sum
            intro x hx
            have hxn : x ≠ none := Finset.ne_of_mem_erase hx
            simp only [hxn, if_false]
            split_ifs with hxP
            · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
            · simp; positivity
        _ ≤ ∑ x ∈ S, ε * |(c x : ℝ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ => by positivity)
        _ = ε * M := by rw [Finset.mul_sum]
    linarith
  have hεM : ε * M ≤ -(c none : ℝ) / 2 := by
    simp only [ε]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  linarith

theorem two_rpow_le_one_iff {x : ℝ} : (2:ℝ) ^ x ≤ 1 ↔ x ≤ 0 := by
  rw [show (1:ℝ) = (2:ℝ) ^ (0:ℝ) by simp, Real.rpow_le_rpow_left_iff (by norm_num)]

theorem two_rpow_le_two_rpow_iff {x y : ℝ} : (2:ℝ) ^ x ≤ (2:ℝ) ^ y ↔ x ≤ y :=
  Real.rpow_le_rpow_left_iff (by norm_num)

theorem frac_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - (2:ℝ) ^ (-a)) / (1 - (2:ℝ) ^ (-b)) := by
  have h1 : (2:ℝ) ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2 : (2:ℝ) ^ (-b) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  apply div_pos <;> linarith

theorem frac_ge_half {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) :
    1 / 2 ≤ (1 - (2:ℝ) ^ (-a)) / (1 - (2:ℝ) ^ (-b)) := by
  have h1 : (2:ℝ) ^ (-a) ≤ 1 / 2 := by
    rw [show (1:ℝ) / 2 = (2:ℝ) ^ (-1:ℝ) by rw [Real.rpow_neg_one]; norm_num]
    exact (two_rpow_le_two_rpow_iff).mpr (by linarith)
  have h2 : 0 < (2:ℝ) ^ (-b) := Real.rpow_pos_of_pos (by norm_num) _
  have h3 : (2:ℝ) ^ (-b) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  rw [le_div_iff₀ (by linarith)]
  nlinarith

namespace Coords

variable {val : σ → ℤ} {R : ℕ} (C : Coords val R) (hnone : none ∈ C.Bs)

noncomputable def cz (x : ZV σ) : Option σ → ℚ := fun o => C.coord (toQ x) o

theorem assign_z_eq (y : Option σ → ℝ) (hy : y none = 1) (x : ZV σ) :
    (C.assign hnone y hy).z x = linS C.Bs (C.cz x) y := rfl

theorem step_positivity {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (D : FracId σ ι κ)
    (Pos : Finset (Option σ)) (hnoneP : none ∉ Pos)
    (hHolds : ∀ y (hy : y none = 1), (∀ p ∈ Pos, 0 < y p) → D.Holds (C.assign hnone y hy).z)
    (hNumPos : ∀ y (hy : y none = 1), (∀ p ∈ Pos, 0 < y p) →
      ∀ π ∈ D.P, ∀ j ∈ D.I π, 0 < (C.assign hnone y hy).z (D.Num j))
    (hNumGe : ∀ y (hy : y none = 1), (∀ p ∈ Pos, 1 ≤ y p) →
      ∀ π ∈ D.P, ∀ j ∈ D.I π, 1 ≤ (C.assign hnone y hy).z (D.Num j))
    (hDenPos : ∀ y (hy : y none = 1), (∀ p ∈ Pos, 0 < y p) →
      ∀ π ∈ D.P, ∀ j ∈ D.I π, 0 < (C.assign hnone y hy).z (D.Den j)) :
    ((∀ o ∈ C.Bs, o ∉ Pos → o ≠ none → C.cz D.F o = 0) ∧
      (∀ p ∈ Pos, p ∈ C.Bs → 0 ≤ C.cz D.F p) ∧ 0 ≤ C.cz D.F none) ∧
    ∀ π ∈ D.P, (∀ o ∈ C.Bs, o ∉ Pos → o ≠ none → C.cz (D.E π) o = 0) ∧
      (∀ p ∈ Pos, p ∈ C.Bs → 0 ≤ C.cz (D.E π) p) := by
  
  have hterm : ∀ y (hy : y none = 1), (∀ p ∈ Pos, 0 < y p) → ∀ π ∈ D.P,
      0 < (2:ℝ) ^ (-(C.assign hnone y hy).z (D.E π)) *
        ∏ j ∈ D.I π, (1 - (2:ℝ) ^ (-(C.assign hnone y hy).z (D.Num j))) /
          (1 - (2:ℝ) ^ (-(C.assign hnone y hy).z (D.Den j))) := by
    intro y hy hpos π hπ
    apply mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    apply Finset.prod_pos
    intro j hj
    exact frac_pos (hNumPos y hy hpos π hπ j hj) (hDenPos y hy hpos π hπ j hj)
  
  have hF : ∀ y (hy : y none = 1), (∀ p ∈ Pos, 0 < y p) → 0 ≤ linS C.Bs (C.cz D.F) y := by
    intro y hy hpos
    have hH := hHolds y hy hpos
    unfold FracId.Holds FracId.lhs FracId.rhs at hH
    have hl : 0 ≤ ∑ π ∈ D.P, (2:ℝ) ^ (-(C.assign hnone y hy).z (D.E π)) *
        ∏ j ∈ D.I π, (1 - (2:ℝ) ^ (-(C.assign hnone y hy).z (D.Num j))) /
          (1 - (2:ℝ) ^ (-(C.assign hnone y hy).z (D.Den j))) :=
      Finset.sum_nonneg (fun π hπ => (hterm y hy hpos π hπ).le)
    rw [hH] at hl
    have : (2:ℝ) ^ (-(C.assign hnone y hy).z D.F) ≤ 1 := by linarith
    rw [two_rpow_le_one_iff] at this
    rw [← C.assign_z_eq hnone y hy]
    linarith
  have hF1 : ∀ y : Option σ → ℝ, y none = 1 → (∀ p ∈ Pos, 1 ≤ y p) →
      (0:ℝ) ≤ linS C.Bs (C.cz D.F) y :=
    fun y hy h1 => hF y hy (fun p hp => lt_of_lt_of_le one_pos (h1 p hp))
  have hfreeF := aff_free_zero C.Bs Pos (C.cz D.F) 0 hF1
  refine ⟨⟨hfreeF, aff_pos_nonneg C.Bs Pos (C.cz D.F) 0 hF1 hnoneP,
    aff_const_nonneg C.Bs Pos (C.cz D.F) hnone hnoneP hF hfreeF⟩, ?_⟩
  
  intro π hπ
  have hE : ∀ y : Option σ → ℝ, y none = 1 → (∀ p ∈ Pos, 1 ≤ y p) →
      -((D.I π).card : ℝ) ≤ linS C.Bs (C.cz (D.E π)) y := by
    intro y hy h1
    have hpos : ∀ p ∈ Pos, 0 < y p := fun p hp => lt_of_lt_of_le one_pos (h1 p hp)
    have hH := hHolds y hy hpos
    unfold FracId.Holds FracId.lhs FracId.rhs at hH
    have hle : (2:ℝ) ^ (-(C.assign hnone y hy).z (D.E π)) *
        ∏ j ∈ D.I π, (1 - (2:ℝ) ^ (-(C.assign hnone y hy).z (D.Num j))) /
          (1 - (2:ℝ) ^ (-(C.assign hnone y hy).z (D.Den j))) ≤ 1 := by
      have h1 := Finset.single_le_sum (f := fun π => (2:ℝ) ^ (-(C.assign hnone y hy).z (D.E π)) *
        ∏ j ∈ D.I π, (1 - (2:ℝ) ^ (-(C.assign hnone y hy).z (D.Num j))) /
          (1 - (2:ℝ) ^ (-(C.assign hnone y hy).z (D.Den j))))
        (fun π hπ => (hterm y hy hpos π hπ).le) hπ
      rw [hH] at h1
      have : 0 < (2:ℝ) ^ (-(C.assign hnone y hy).z D.F) := Real.rpow_pos_of_pos (by norm_num) _
      linarith
    have hprod : ((1:ℝ) / 2) ^ (D.I π).card ≤
        ∏ j ∈ D.I π, (1 - (2:ℝ) ^ (-(C.assign hnone y hy).z (D.Num j))) /
          (1 - (2:ℝ) ^ (-(C.assign hnone y hy).z (D.Den j))) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by norm_num)
        (fun j hj => frac_ge_half (hNumGe y hy h1 π hπ j hj) (hDenPos y hy hpos π hπ j hj))
    have h2 : (2:ℝ) ^ (-(C.assign hnone y hy).z (D.E π)) * ((1:ℝ) / 2) ^ (D.I π).card ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hprod (Real.rpow_pos_of_pos (by norm_num) _).le) hle
    have h3 : ((1:ℝ) / 2) ^ (D.I π).card = (2:ℝ) ^ (-((D.I π).card : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    rw [h3, ← Real.rpow_add (by norm_num), two_rpow_le_one_iff] at h2
    rw [← C.assign_z_eq hnone y hy]
    linarith
  exact ⟨aff_free_zero C.Bs Pos _ _ hE, aff_pos_nonneg C.Bs Pos _ _ hE hnoneP⟩

end Coords

end Scholz.S58
