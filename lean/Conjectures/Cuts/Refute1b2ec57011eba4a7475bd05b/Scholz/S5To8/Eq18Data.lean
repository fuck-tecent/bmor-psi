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
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S5To8.Sec52b
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S5To8.Eq18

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

namespace Coords

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {val : σ → ℤ} {R : ℕ} (C : Coords val R)

theorem eval_coord (x : ZV σ) :
    (evZ val x : ℚ) = ∑ o ∈ C.Bs, C.cz x o * (valO val o : ℚ) := by
  have h := evQ_rel val R (C.sub_coord_mem (toQ x))
  rw [map_sub, map_sum, evQ_toQ] at h
  have h2 : ∀ o ∈ C.Bs, evQ val (C.coord (toQ x) o • (Pi.single o 1 : QV σ)) =
      C.cz x o * (valO val o : ℚ) := by
    intro o _
    rw [map_smul]
    simp only [evQ, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, cz]
    congr 1
    rw [Finset.sum_eq_single o]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  rw [Finset.sum_congr rfl h2] at h
  linarith

end Coords

namespace TruncData

variable {T : TruncData} {R : ℕ} {C : Coords T.val R}

theorem val_e (s : T.σ) : valO T.val (some s) = T.val s := rfl

theorem val_A_succ (hnone : none ∈ C.Bs) (hB : ∀ p, 1 ≤ p → p ≤ T.r → some (T.B p) ∈ C.Bs)
    (hBinj : ∀ p q, 1 ≤ p → p ≤ T.r → 1 ≤ q → q ≤ T.r → T.B p = T.B q → p = q)
    {i : ℕ} (hi : i ≤ T.r) (hG : T.Good C (i + 1)) :
    (T.val (T.A (i + 1)) : ℚ) = C.cz (T.e (T.A (i + 1))) none +
      ∑ p ∈ Icc 1 i, C.cz (T.e (T.A (i + 1))) (some (T.B p)) * (T.val (T.B p) : ℚ) := by
  classical
  have h := C.eval_coord (T.e (T.A (i + 1)))
  rw [T.evZ_e] at h
  rw [h]
  
  rw [← Finset.add_sum_erase _ _ hnone]
  simp only [valO, Option.elim_none, Int.cast_one, mul_one]
  congr 1
  set S := (Icc 1 i).image (fun p => some (T.B p)) with hS
  have hSsub : S ⊆ C.Bs.erase none := by
    intro o ho
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ho
    rw [Finset.mem_Icc] at hp
    exact Finset.mem_erase.mpr ⟨by simp, hB p hp.1 (by omega)⟩
  rw [← Finset.sum_subset hSsub]
  · rw [hS, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro p _
      rfl
    · intro p hp q hq hpq
      simp only [Finset.coe_Icc, Set.mem_Icc] at hp hq
      exact hBinj p q hp.1 (by omega) hq.1 (by omega) (Option.some_injective _ hpq)
  · intro o ho hoS
    have hon : o ≠ none := Finset.ne_of_mem_erase ho
    have hoP : o ∉ T.PosSet (i + 1) := by
      intro hP
      obtain ⟨p, hp1, hp2, rfl⟩ := T.mem_PosSet.mp hP
      exact hoS (Finset.mem_image.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp1, by omega⟩, rfl⟩)
    rw [hG.1 o (Finset.mem_of_mem_erase ho) hon hoP, zero_mul]

variable (T C)

noncomputable def expData : ExpData where
  L := T.L
  A1 := T.val (T.A 1)
  k i := if 1 ≤ i ∧ i ≤ T.r then C.cz (T.e (T.A (i + 1))) (some (T.B i)) else 1
  h p i := if p < i ∧ i ≤ T.r then
      (if p = 0 then C.cz (T.e (T.A (i + 1))) none else C.cz (T.e (T.A (i + 1))) (some (T.B p)))
    else 0

def Hc (R : ℕ) : ℤ := (Fintype.card (Option T.σ)).factorial * entBound R ^ Fintype.card (Option T.σ)

variable {T C}

theorem one_le_Hc : 1 ≤ T.Hc R := by
  unfold Hc
  have h1 : (1:ℤ) ≤ entBound R := le_max_right _ _
  have h2 : (1:ℤ) ≤ (Fintype.card (Option T.σ)).factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : (1:ℤ) ≤ entBound R ^ Fintype.card (Option T.σ) := one_le_pow₀ h1
  nlinarith

theorem cz_int (s : T.σ) (o : Option T.σ) :
    ∃ z : ℤ, ((|C.MZ.det| : ℤ) : ℚ) * C.cz (T.e s) o = z ∧ |z| ≤ T.Hc R := by
  have hdet : (C.MZ.det : ℚ) ≠ 0 := by exact_mod_cast C.det_ne
  have hc : C.cz (T.e s) o = (Matrix.cramer C.MZ (Pi.single (some s) 1) (C.kidx o) : ℚ) /
      (C.MZ.det : ℚ) := by
    unfold Coords.cz
    rw [show toQ (T.e s) = Pi.single (some s) 1 from Coords.toQ_single _]
    exact C.coord_unit_eq (some s) o
  rcases le_or_gt 0 C.MZ.det with hpos | hneg
  · refine ⟨Matrix.cramer C.MZ (Pi.single (some s) 1) (C.kidx o), ?_, C.cramer_unit_bound _ _⟩
    rw [hc, abs_of_nonneg hpos]; field_simp
  · refine ⟨-Matrix.cramer C.MZ (Pi.single (some s) 1) (C.kidx o), ?_, ?_⟩
    · rw [hc, abs_of_neg hneg, Int.cast_neg, Int.cast_neg]; field_simp
    · rw [abs_neg]; exact C.cramer_unit_bound _ _

theorem expData_k {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ T.r) :
    (T.expData C).k i = C.cz (T.e (T.A (i + 1))) (some (T.B i)) := by
  simp only [expData]; rw [if_pos ⟨h1, h2⟩]

theorem expData_h0 {i : ℕ} (h1 : 0 < i) (h2 : i ≤ T.r) :
    (T.expData C).h 0 i = C.cz (T.e (T.A (i + 1))) none := by
  simp only [expData]; rw [if_pos ⟨h1, h2⟩]; rfl

theorem expData_h {p i : ℕ} (h0 : 0 < p) (h1 : p < i) (h2 : i ≤ T.r) :
    (T.expData C).h p i = C.cz (T.e (T.A (i + 1))) (some (T.B p)) := by
  simp only [expData]; rw [if_pos ⟨h1, h2⟩, if_neg (by omega)]

theorem expData_rec (hnone : none ∈ C.Bs) (hB : ∀ p, 1 ≤ p → p ≤ T.r → some (T.B p) ∈ C.Bs)
    (hBinj : ∀ p q, 1 ≤ p → p ≤ T.r → 1 ≤ q → q ≤ T.r → T.B p = T.B q → p = q)
    (hgood : ∀ j, 1 ≤ j → j ≤ T.r + 1 → T.Good C j) :
    ∀ ℓ < T.r, (T.val (T.A (ℓ + 1 + 1)) : ℚ) =
      (T.expData C).k (ℓ + 1) * 2 ^ (T.expData C).L (ℓ + 1) * (T.val (T.A (ℓ + 1)) : ℚ) +
      (T.expData C).h 0 (ℓ + 1) +
      ∑ p ∈ range ℓ, (T.expData C).h (p + 1) (ℓ + 1) * 2 ^ (T.expData C).L (p + 1) *
        (T.val (T.A (p + 1)) : ℚ) := by
  intro ℓ hℓ
  have h := val_A_succ hnone hB hBinj (i := ℓ + 1) (by omega) (hgood (ℓ + 1 + 1) (by omega) (by omega))
  rw [h, expData_k (by omega) (by omega), expData_h0 (by omega) (by omega)]
  rw [Finset.sum_Icc_succ_top (by omega)]
  have hBL := T.hBL (ℓ + 1) (by omega) (by omega)
  rw [hBL]
  push_cast
  have hsum : ∑ p ∈ Icc 1 ℓ, C.cz (T.e (T.A (ℓ + 1 + 1))) (some (T.B p)) * ((T.val (T.B p) : ℤ) : ℚ) =
      ∑ p ∈ range ℓ, (T.expData C).h (p + 1) (ℓ + 1) * 2 ^ (T.expData C).L (p + 1) *
        (T.val (T.A (p + 1)) : ℚ) := by
    have hIcc : Icc 1 ℓ = Ico 1 (ℓ + 1) := by ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr (by simp)
    intro p hp
    rw [Finset.mem_range] at hp
    rw [expData_h (by omega) (by omega) (by omega)]
    rw [show 1 + p = p + 1 by ring, T.hBL (p + 1) (by omega) (by omega)]
    simp only [expData]
    push_cast; ring
  rw [hsum]
  have hL : ∀ j, (T.expData C).L j = T.L j := fun _ => rfl
  simp only [hL]
  ring

theorem cmpHyp (hnone : none ∈ C.Bs) (hB : ∀ p, 1 ≤ p → p ≤ T.r → some (T.B p) ∈ C.Bs)
    (hBinj : ∀ p q, 1 ≤ p → p ≤ T.r → 1 ≤ q → q ≤ T.r → T.B p = T.B q → p = q)
    (hgood : ∀ j, 1 ≤ j → j ≤ T.r + 1 → T.Good C j) (hA1 : 0 < T.val (T.A 1))
    {κ : Type*} (Inc : Finset κ) (ex : κ → ℕ) (n c : ℕ)
    (hAn : T.val (T.A (T.r + 1)) = n) (hn : n = 2 ^ c + ∑ x ∈ Inc, 2 ^ ex x)
    (G F3 g : ℕ) (hG : ∀ i, 1 ≤ i → i ≤ T.r → G ≤ T.L i)
    (hF3 : |((T.expData C).u T.r : ℤ) - c| ≤ F3) (hex : ∀ x ∈ Inc, 4 * ex x < c)
    (hg : 3 ^ T.r * |T.val (T.A 1)| * T.Hc R ^ T.r + T.Hc R ^ T.r * (1 + Inc.card) < 2 ^ g)
    (hGbig : F3 + (3 ^ T.r + Inc.card + 1) * g < G)
    (hcbig : 6 * F3 + 8 * ((3 ^ T.r + Inc.card + 1) * g) < c) :
    (T.expData C).CmpHyp T.r (fun ℓ => (T.val (T.A (ℓ + 1)) : ℚ)) Inc ex n c
      |C.MZ.det| (T.Hc R) |T.val (T.A 1)| G F3 g := by
  have hΔpos : 0 < |C.MZ.det| := abs_pos.mpr C.det_ne
  have hΔH : |C.MZ.det| ≤ T.Hc R := C.det_bound
  have hH := one_le_Hc (T := T) (R := R)
  refine ⟨?_, ?_, ?_, hΔpos, hH, hΔH, ?_, ?_, ?_, ?_, rfl, ?_, ?_, hn, hG, hF3, hex, ?_, hGbig, hcbig⟩
  · show (0:ℚ) < (T.val (T.A 1) : ℚ); exact_mod_cast hA1
  · intro i
    simp only [expData]
    split_ifs with h
    · have := (hgood (i + 1) (by omega) (by omega)).2.2.2 (by omega)
      simpa using this
    · exact le_refl _
  · intro p i
    simp only [expData]
    split_ifs with h h0
    · exact (hgood (i + 1) (by omega) (by omega)).2.1 none hnone
    · exact (hgood (i + 1) (by omega) (by omega)).2.1 _ (hB p (by omega) (by omega))
    · exact le_refl _
  · intro i
    simp only [expData]
    split_ifs with h
    · exact cz_int _ _
    · exact ⟨|C.MZ.det|, by simp, by rw [abs_abs]; exact hΔH⟩
  · intro p i
    simp only [expData]
    split_ifs with h h0
    · exact cz_int _ _
    · exact cz_int _ _
    · exact ⟨0, by simp, by simp; linarith⟩
  · exact ⟨T.val (T.A 1), rfl, le_refl _⟩
  · rw [abs_of_pos hA1]; omega
  · intro ℓ hℓ
    exact expData_rec hnone hB hBinj hgood ℓ hℓ
  · show (T.val (T.A (T.r + 1)) : ℚ) = n
    rw [hAn]; push_cast; rfl
  · have h1 : |C.MZ.det| ^ T.r ≤ T.Hc R ^ T.r := pow_le_pow_left₀ (abs_nonneg _) hΔH _
    have h2 : (0:ℤ) ≤ 1 + Inc.card := by positivity
    calc 3 ^ T.r * |T.val (T.A 1)| * T.Hc R ^ T.r + |C.MZ.det| ^ T.r * (1 + Inc.card)
        ≤ 3 ^ T.r * |T.val (T.A 1)| * T.Hc R ^ T.r + T.Hc R ^ T.r * (1 + Inc.card) := by
          gcongr
      _ < 2 ^ g := hg

end TruncData

end Scholz.S58
