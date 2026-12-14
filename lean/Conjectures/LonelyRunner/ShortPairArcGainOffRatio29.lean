import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
Adapted and sharpened from Conjectures.LonelyRunner.ShortRelationFreeClosedArcIntersection
(CGandGameEngineLearner/goldbach-proofs, Apache-2.0) to replace the box exclusion by the
Euclidean squared-norm exclusion h0^2 + h1^2 <= 362 and tighten the lower bound from
1/145 to 1/140 off the exceptional ratios +-29 and their inverses via exact modulo-10
residue stratification and Finset inclusion-exclusion on the p-grid.
-/

namespace Conjectures.LonelyRunner.ShortPairArcGainOffRatio29Aux

open Classical

private noncomputable def rho (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

private lemma rho_add_int (x : ℝ) (k : ℤ) : rho (x + (k : ℝ)) = rho x := by
  simp [rho, Int.fract_add_intCast]

private lemma rho_sub_int (x : ℝ) (k : ℤ) : rho (x - (k : ℝ)) = rho x := by
  simpa [sub_eq_add_neg, Int.cast_neg] using rho_add_int x (-k)

private lemma rho_neg (x : ℝ) : rho (-x) = rho x := by
  unfold rho
  by_cases h : Int.fract x = 0
  · have hneg : Int.fract (-x) = 0 := by
      rw [Int.fract_neg_eq_zero]
      exact h
    simp [h, hneg]
  · rw [Int.fract_neg h]
    ring_nf
    exact min_comm _ _

private lemma rho_le_of_mem_Icc {x : ℝ} {k : ℤ}
    (h1 : (k : ℝ) - 1 / 20 ≤ x) (h2 : x ≤ (k : ℝ) + 1 / 20) :
    rho x ≤ 1 / 20 := by
  unfold rho
  by_cases hx : (k : ℝ) ≤ x
  · have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hx, by linarith⟩
    have hf : Int.fract x = x - (k : ℝ) := by
      rw [Int.fract, hfl]
    exact min_le_of_left_le (by linarith)
  · push Not at hx
    have hfl : ⌊x⌋ = k - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hf : Int.fract x = x - ((k - 1 : ℤ) : ℝ) := by
      rw [Int.fract, hfl]
    push_cast at hf
    exact min_le_of_right_le (by linarith)

private lemma exists_int_of_rho_le {x : ℝ} (h : rho x ≤ 1 / 20) :
    ∃ k : ℤ, (k : ℝ) - 1 / 20 ≤ x ∧ x ≤ (k : ℝ) + 1 / 20 := by
  unfold rho at h
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  have hx : x = (⌊x⌋ : ℝ) + Int.fract x := by
    linarith [Int.fract_add_floor x]
  rcases min_le_iff.mp h with hL | hR
  · refine ⟨⌊x⌋, by linarith, by linarith⟩
  · refine ⟨⌊x⌋ + 1, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith

private lemma card_grid_rho_le (D : ℕ) (hD : 0 < D) (α : ℝ) :
    D / 10 ≤ ((Finset.range D).filter (fun j : ℕ =>
      rho (α + (j : ℝ) / (D : ℝ)) ≤ 1 / 20)).card := by
  set q : ℕ := D / 10
  have hqD : q ≤ D := Nat.div_le_self D 10
  have h10q : 10 * q ≤ D := Nat.mul_div_le D 10
  set x0 : ℝ := -(D : ℝ) * α - (D : ℝ) / 20
  let z : ℕ → ℤ := fun a => ⌈x0⌉ + (a : ℤ)
  let f : ℕ → ℕ := fun a => (z a % (D : ℤ)).toNat
  have hDpos_int : (0 : ℤ) < (D : ℤ) := Nat.cast_pos.mpr hD
  have hDpos_real : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hf_maps : Set.MapsTo f (Finset.range q : Set ℕ)
      ((Finset.range D).filter (fun j : ℕ => rho (α + (j : ℝ) / (D : ℝ)) ≤ 1 / 20) : Set ℕ) := by
    intro a ha
    have haq : a < q := Finset.mem_range.mp ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range]
    have hmod_nonneg : 0 ≤ z a % (D : ℤ) := Int.emod_nonneg (z a) (ne_of_gt hDpos_int)
    have hmod_lt : z a % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos (z a) hDpos_int
    have hfa_cast : (f a : ℤ) = z a % (D : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    refine ⟨by omega, ?_⟩
    have hdiv_eq : (z a : ℝ) = (D : ℝ) * ((z a / (D : ℤ) : ℤ) : ℝ) + (f a : ℝ) := by
      have h1 : z a = (D : ℤ) * (z a / (D : ℤ)) + z a % (D : ℤ) :=
        (Int.mul_ediv_add_emod (z a) (D : ℤ)).symm
      rw [← hfa_cast] at h1
      exact_mod_cast h1
    have hshift : α + (f a : ℝ) / (D : ℝ) =
        (α + (z a : ℝ) / (D : ℝ)) - ((z a / (D : ℤ) : ℤ) : ℝ) := by
      have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos_real
      field_simp [hDne]
      linarith [hdiv_eq]
    rw [hshift, rho_sub_int]
    apply rho_le_of_mem_Icc (k := 0)
    · have hceil : x0 ≤ (⌈x0⌉ : ℝ) := Int.le_ceil x0
      have hza : x0 ≤ (z a : ℝ) := by
        dsimp [z]
        push_cast
        have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        linarith
      have hmul : -(D : ℝ) / 20 ≤ (D : ℝ) * α + (z a : ℝ) := by
        dsimp [x0] at hza
        linarith
      have : (-(1 : ℝ) / 20) * (D : ℝ) ≤ (α + (z a : ℝ) / (D : ℝ)) * (D : ℝ) := by
        have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos_real
        calc (-(1 : ℝ) / 20) * (D : ℝ) = -(D : ℝ) / 20 := by ring
          _ ≤ (D : ℝ) * α + (z a : ℝ) := hmul
          _ = (α + (z a : ℝ) / (D : ℝ)) * (D : ℝ) := by field_simp [hDne]
      nlinarith
    · have hceil_lt : (⌈x0⌉ : ℝ) < x0 + 1 := Int.ceil_lt_add_one x0
      have ha1 : (a : ℝ) + 1 ≤ (q : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt haq
      have h10q_real : (10 : ℝ) * (q : ℝ) ≤ (D : ℝ) := by exact_mod_cast h10q
      have hza : (z a : ℝ) ≤ x0 + (D : ℝ) / 10 := by
        dsimp [z]
        push_cast
        linarith
      have hmul : (D : ℝ) * α + (z a : ℝ) ≤ (D : ℝ) / 20 := by
        dsimp [x0] at hza
        linarith
      have : (α + (z a : ℝ) / (D : ℝ)) * (D : ℝ) ≤ (1 / 20 : ℝ) * (D : ℝ) := by
        have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos_real
        calc (α + (z a : ℝ) / (D : ℝ)) * (D : ℝ)
            = (D : ℝ) * α + (z a : ℝ) := by field_simp [hDne]
          _ ≤ (D : ℝ) / 20 := hmul
          _ = (1 / 20 : ℝ) * (D : ℝ) := by ring
      nlinarith
  have hf_inj : Set.InjOn f (Finset.range q : Set ℕ) := by
    intro a ha b hb hab
    have haq : a < q := Finset.mem_range.mp ha
    have hbq : b < q := Finset.mem_range.mp hb
    have hmod_a : 0 ≤ z a % (D : ℤ) := Int.emod_nonneg (z a) (ne_of_gt hDpos_int)
    have hmod_b : 0 ≤ z b % (D : ℤ) := Int.emod_nonneg (z b) (ne_of_gt hDpos_int)
    have hmod_eq : z a % (D : ℤ) = z b % (D : ℤ) := by
      have : ((f a : ℕ) : ℤ) = ((f b : ℕ) : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) hab
      simpa [f, Int.toNat_of_nonneg hmod_a, Int.toNat_of_nonneg hmod_b] using this
    have hda : z a = (D : ℤ) * (z a / (D : ℤ)) + z a % (D : ℤ) :=
      (Int.mul_ediv_add_emod (z a) (D : ℤ)).symm
    have hdb : z b = (D : ℤ) * (z b / (D : ℤ)) + z b % (D : ℤ) :=
      (Int.mul_ediv_add_emod (z b) (D : ℤ)).symm
    have hsub : (a : ℤ) - (b : ℤ) = (D : ℤ) * (z a / (D : ℤ) - z b / (D : ℤ)) := by
      dsimp [z] at hda hdb
      linarith
    have hq0 : z a / (D : ℤ) - z b / (D : ℤ) = 0 := by nlinarith
    rw [hq0, mul_zero] at hsub
    omega
  have hcard := Finset.card_le_card_of_injOn f hf_maps hf_inj
  simpa using hcard

private lemma card_grid_rho_le_extra (D : ℕ) (hD : 0 < D) (hrem : 0 < D % 10) (α : ℝ)
    (hfrac : Int.fract ((D : ℝ) * α + (D : ℝ) / 20) ≤ ((D % 10 : ℕ) : ℝ) / 10) :
    D / 10 + 1 ≤ ((Finset.range D).filter (fun j : ℕ =>
      rho (α + (j : ℝ) / (D : ℝ)) ≤ 1 / 20)).card := by
  set q : ℕ := D / 10
  set rD : ℕ := D % 10
  have hdivmod : 10 * q + rD = D := by omega
  have hq1D : q + 1 ≤ D := by omega
  set t : ℝ := (D : ℝ) * α + (D : ℝ) / 20
  set x0 : ℝ := -t
  let z : ℕ → ℤ := fun a => ⌈x0⌉ + (a : ℤ)
  let f : ℕ → ℕ := fun a => (z a % (D : ℤ)).toNat
  have hDpos_int : (0 : ℤ) < (D : ℤ) := Nat.cast_pos.mpr hD
  have hDpos_real : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hceil_diff : (⌈x0⌉ : ℝ) - x0 = Int.fract t := by
    have hneg : ⌈x0⌉ = -⌊t⌋ := by
      dsimp [x0]
      exact Int.ceil_neg
    rw [hneg, Int.cast_neg]
    dsimp [x0]
    linarith [Int.fract_add_floor t]
  have hf_maps : Set.MapsTo f (Finset.range (q + 1) : Set ℕ)
      ((Finset.range D).filter (fun j : ℕ => rho (α + (j : ℝ) / (D : ℝ)) ≤ 1 / 20) : Set ℕ) := by
    intro a ha
    have haq : a < q + 1 := Finset.mem_range.mp ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range]
    have hmod_nonneg : 0 ≤ z a % (D : ℤ) := Int.emod_nonneg (z a) (ne_of_gt hDpos_int)
    have hmod_lt : z a % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos (z a) hDpos_int
    have hfa_cast : (f a : ℤ) = z a % (D : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    refine ⟨by omega, ?_⟩
    have hdiv_eq : (z a : ℝ) = (D : ℝ) * ((z a / (D : ℤ) : ℤ) : ℝ) + (f a : ℝ) := by
      have h1 : z a = (D : ℤ) * (z a / (D : ℤ)) + z a % (D : ℤ) :=
        (Int.mul_ediv_add_emod (z a) (D : ℤ)).symm
      rw [← hfa_cast] at h1
      exact_mod_cast h1
    have hshift : α + (f a : ℝ) / (D : ℝ) =
        (α + (z a : ℝ) / (D : ℝ)) - ((z a / (D : ℤ) : ℤ) : ℝ) := by
      have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos_real
      field_simp [hDne]
      linarith [hdiv_eq]
    rw [hshift, rho_sub_int]
    apply rho_le_of_mem_Icc (k := 0)
    · have hceil : x0 ≤ (⌈x0⌉ : ℝ) := Int.le_ceil x0
      have hza : x0 ≤ (z a : ℝ) := by
        dsimp [z]
        push_cast
        have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        linarith
      have hmul : -(D : ℝ) / 20 ≤ (D : ℝ) * α + (z a : ℝ) := by
        dsimp [x0, t] at hza
        linarith
      have : (-(1 : ℝ) / 20) * (D : ℝ) ≤ (α + (z a : ℝ) / (D : ℝ)) * (D : ℝ) := by
        have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos_real
        calc (-(1 : ℝ) / 20) * (D : ℝ) = -(D : ℝ) / 20 := by ring
          _ ≤ (D : ℝ) * α + (z a : ℝ) := hmul
          _ = (α + (z a : ℝ) / (D : ℝ)) * (D : ℝ) := by field_simp [hDne]
      nlinarith
    · have ha_le : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp haq
      have hdivmod_r : (10 : ℝ) * (q : ℝ) + (rD : ℝ) = (D : ℝ) := by exact_mod_cast hdivmod
      have hza : (z a : ℝ) ≤ x0 + (D : ℝ) / 10 := by
        dsimp [z]
        push_cast
        linarith [hceil_diff, hfrac, ha_le, hdivmod_r]
      have hmul : (D : ℝ) * α + (z a : ℝ) ≤ (D : ℝ) / 20 := by
        dsimp [x0, t] at hza
        linarith
      have : (α + (z a : ℝ) / (D : ℝ)) * (D : ℝ) ≤ (1 / 20 : ℝ) * (D : ℝ) := by
        have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos_real
        calc (α + (z a : ℝ) / (D : ℝ)) * (D : ℝ)
            = (D : ℝ) * α + (z a : ℝ) := by field_simp [hDne]
          _ ≤ (D : ℝ) / 20 := hmul
          _ = (1 / 20 : ℝ) * (D : ℝ) := by ring
      nlinarith
  have hf_inj : Set.InjOn f (Finset.range (q + 1) : Set ℕ) := by
    intro a ha b hb hab
    have haq : a < q + 1 := Finset.mem_range.mp ha
    have hbq : b < q + 1 := Finset.mem_range.mp hb
    have hmod_a : 0 ≤ z a % (D : ℤ) := Int.emod_nonneg (z a) (ne_of_gt hDpos_int)
    have hmod_b : 0 ≤ z b % (D : ℤ) := Int.emod_nonneg (z b) (ne_of_gt hDpos_int)
    have hmod_eq : z a % (D : ℤ) = z b % (D : ℤ) := by
      have : ((f a : ℕ) : ℤ) = ((f b : ℕ) : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) hab
      simpa [f, Int.toNat_of_nonneg hmod_a, Int.toNat_of_nonneg hmod_b] using this
    have hda : z a = (D : ℤ) * (z a / (D : ℤ)) + z a % (D : ℤ) :=
      (Int.mul_ediv_add_emod (z a) (D : ℤ)).symm
    have hdb : z b = (D : ℤ) * (z b / (D : ℤ)) + z b % (D : ℤ) :=
      (Int.mul_ediv_add_emod (z b) (D : ℤ)).symm
    have hsub : (a : ℤ) - (b : ℤ) = (D : ℤ) * (z a / (D : ℤ) - z b / (D : ℤ)) := by
      dsimp [z] at hda hdb
      linarith
    have hq0 : z a / (D : ℤ) - z b / (D : ℤ) = 0 := by nlinarith
    rw [hq0, mul_zero] at hsub
    omega
  have hcard := Finset.card_le_card_of_injOn f hf_maps hf_inj
  simpa using hcard

private lemma card_extra_grid_ge (D p : ℕ) (hD : 0 < D) (hp : 0 < p) (s : ℝ) :
    (p * (D % 10)) / 10 ≤
      ((Finset.range p).filter (fun r : ℕ =>
        D / 10 + 1 ≤ ((Finset.range D).filter (fun j : ℕ =>
          rho (s + ((j : ℝ) + (r : ℝ) / (p : ℝ)) / (D : ℝ)) ≤ 1 / 20)).card)).card := by
  set rD : ℕ := D % 10
  by_cases hrem : rD = 0
  · simp [hrem]
  have hrem_pos : 0 < rD := Nat.pos_of_ne_zero hrem
  have hrem_lt : rD < 10 := Nat.mod_lt D (by decide)
  set m : ℕ := (p * rD) / 10
  have h10m : 10 * m ≤ p * rD := Nat.mul_div_le (p * rD) 10
  have hm_le_p : m ≤ p := by
    have h1 : p * rD ≤ p * 10 := Nat.mul_le_mul_left p (by omega)
    omega
  set β : ℝ := (D : ℝ) * s + (D : ℝ) / 20
  set k0 : ℤ := ⌈-(p : ℝ) * β⌉
  let w : ℕ → ℤ := fun a => k0 + (a : ℤ)
  let g : ℕ → ℕ := fun a => (w a % (p : ℤ)).toNat
  have hp_int : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_real
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hD)
  have hg_maps : Set.MapsTo g (Finset.range m : Set ℕ)
      ((Finset.range p).filter (fun r : ℕ =>
        D / 10 + 1 ≤ ((Finset.range D).filter (fun j : ℕ =>
          rho (s + ((j : ℝ) + (r : ℝ) / (p : ℝ)) / (D : ℝ)) ≤ 1 / 20)).card) : Set ℕ) := by
    intro a ha
    have ham : a < m := Finset.mem_range.mp ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range]
    have hmod_nonneg : 0 ≤ w a % (p : ℤ) := Int.emod_nonneg (w a) (ne_of_gt hp_int)
    have hmod_lt : w a % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos (w a) hp_int
    have hga_cast : (g a : ℤ) = w a % (p : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    refine ⟨by omega, ?_⟩
    have hdiv_eq : (w a : ℝ) = (p : ℝ) * ((w a / (p : ℤ) : ℤ) : ℝ) + (g a : ℝ) := by
      have h1 : w a = (p : ℤ) * (w a / (p : ℤ)) + w a % (p : ℤ) :=
        (Int.mul_ediv_add_emod (w a) (p : ℤ)).symm
      rw [← hga_cast] at h1
      exact_mod_cast h1
    have hshift : β + (g a : ℝ) / (p : ℝ) =
        (β + (w a : ℝ) / (p : ℝ)) - ((w a / (p : ℤ) : ℤ) : ℝ) := by
      field_simp [hp_ne]
      linarith [hdiv_eq]
    have hu0 : 0 ≤ β + (w a : ℝ) / (p : ℝ) := by
      have hceil : -(p : ℝ) * β ≤ (k0 : ℝ) := Int.le_ceil _
      have hwa : -(p : ℝ) * β ≤ (w a : ℝ) := by
        dsimp [w]; push_cast
        have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        linarith
      have hmul : 0 ≤ (β + (w a : ℝ) / (p : ℝ)) * (p : ℝ) := by
        calc (0 : ℝ) ≤ (p : ℝ) * β + (w a : ℝ) := by linarith
          _ = (β + (w a : ℝ) / (p : ℝ)) * (p : ℝ) := by field_simp [hp_ne]
      nlinarith
    have hu_lt_rD : β + (w a : ℝ) / (p : ℝ) < (rD : ℝ) / 10 := by
      have hceil_lt : (k0 : ℝ) < -(p : ℝ) * β + 1 := Int.ceil_lt_add_one _
      have ha1 : (a : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ham
      have h10m_r : (10 : ℝ) * (m : ℝ) ≤ (p : ℝ) * (rD : ℝ) := by exact_mod_cast h10m
      have hwa : (p : ℝ) * β + (w a : ℝ) < (m : ℝ) := by
        dsimp [w]; push_cast; linarith
      have hmul : (β + (w a : ℝ) / (p : ℝ)) * (p : ℝ) < ((rD : ℝ) / 10) * (p : ℝ) := by
        calc (β + (w a : ℝ) / (p : ℝ)) * (p : ℝ)
            = (p : ℝ) * β + (w a : ℝ) := by field_simp [hp_ne]
          _ < (m : ℝ) := hwa
          _ ≤ ((rD : ℝ) / 10) * (p : ℝ) := by linarith
      nlinarith
    have hu1 : β + (w a : ℝ) / (p : ℝ) < 1 := by
      have hrD1 : (rD : ℝ) / 10 < 1 := by
        have : (rD : ℝ) < 10 := by exact_mod_cast hrem_lt
        linarith
      linarith
    have hfrac : Int.fract (β + (g a : ℝ) / (p : ℝ)) ≤ (rD : ℝ) / 10 := by
      rw [hshift, Int.fract_sub_intCast, Int.fract_eq_self.mpr ⟨hu0, hu1⟩]
      exact le_of_lt hu_lt_rD
    set α : ℝ := s + ((g a : ℝ) / (p : ℝ)) / (D : ℝ)
    have hα_eq : (D : ℝ) * α + (D : ℝ) / 20 = β + (g a : ℝ) / (p : ℝ) := by
      dsimp [α, β]
      field_simp [hD_ne, hp_ne]
      ring
    have hfilt_eq : (Finset.range D).filter (fun j : ℕ =>
        rho (s + ((j : ℝ) + (g a : ℝ) / (p : ℝ)) / (D : ℝ)) ≤ 1 / 20) =
      (Finset.range D).filter (fun j : ℕ => rho (α + (j : ℝ) / (D : ℝ)) ≤ 1 / 20) := by
      ext j
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have : s + ((j : ℝ) + (g a : ℝ) / (p : ℝ)) / (D : ℝ) = α + (j : ℝ) / (D : ℝ) := by
        dsimp [α]; ring
      rw [this]
    rw [hfilt_eq]
    exact card_grid_rho_le_extra D hD hrem_pos α (by rw [hα_eq]; exact hfrac)
  have hg_inj : Set.InjOn g (Finset.range m : Set ℕ) := by
    intro a ha b hb hab
    have ham : a < m := Finset.mem_range.mp ha
    have hbm : b < m := Finset.mem_range.mp hb
    have hmod_a : 0 ≤ w a % (p : ℤ) := Int.emod_nonneg (w a) (ne_of_gt hp_int)
    have hmod_b : 0 ≤ w b % (p : ℤ) := Int.emod_nonneg (w b) (ne_of_gt hp_int)
    have hmod_eq : w a % (p : ℤ) = w b % (p : ℤ) := by
      have : ((g a : ℕ) : ℤ) = ((g b : ℕ) : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) hab
      simpa [g, Int.toNat_of_nonneg hmod_a, Int.toNat_of_nonneg hmod_b] using this
    have hda : w a = (p : ℤ) * (w a / (p : ℤ)) + w a % (p : ℤ) :=
      (Int.mul_ediv_add_emod (w a) (p : ℤ)).symm
    have hdb : w b = (p : ℤ) * (w b / (p : ℤ)) + w b % (p : ℤ) :=
      (Int.mul_ediv_add_emod (w b) (p : ℤ)).symm
    have hsub : (a : ℤ) - (b : ℤ) = (p : ℤ) * (w a / (p : ℤ) - w b / (p : ℤ)) := by
      dsimp [w] at hda hdb
      linarith
    have hq0 : w a / (p : ℤ) - w b / (p : ℤ) = 0 := by nlinarith
    rw [hq0, mul_zero] at hsub
    omega
  have hcard := Finset.card_le_card_of_injOn g hg_maps hg_inj
  simpa using hcard

private lemma card_boundary_crossing_le (p c : ℕ) (hp : 0 < p) (hc : 0 < c)
    (s y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ((Finset.range p).filter (fun m : ℕ =>
      ¬ rho (s + (c : ℝ) * (m : ℝ) / (p : ℝ)) ≤ 1 / 20 ∧
      rho (s + (c : ℝ) * ((m : ℝ) + y) / (p : ℝ)) ≤ 1 / 20)).card ≤ c := by
  set B := (Finset.range p).filter (fun m : ℕ =>
    ¬ rho (s + (c : ℝ) * (m : ℝ) / (p : ℝ)) ≤ 1 / 20 ∧
    rho (s + (c : ℝ) * ((m : ℝ) + y) / (p : ℝ)) ≤ 1 / 20)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hspec : ∀ m ∈ B, ∃ k : ℤ,
      s + (c : ℝ) * (m : ℝ) / (p : ℝ) < (k : ℝ) - 1 / 20 ∧
      (k : ℝ) - 1 / 20 ≤ s + (c : ℝ) * ((m : ℝ) + y) / (p : ℝ) := by
    intro m hm
    obtain ⟨_, hnot, hy_le⟩ := Finset.mem_filter.mp hm
    obtain ⟨k, hk1, hk2⟩ := exists_int_of_rho_le hy_le
    refine ⟨k, ?_, hk1⟩
    by_contra hge
    push Not at hge
    have hle : s + (c : ℝ) * (m : ℝ) / (p : ℝ) ≤ s + (c : ℝ) * ((m : ℝ) + y) / (p : ℝ) := by
      have : (c : ℝ) * (m : ℝ) / (p : ℝ) ≤ (c : ℝ) * ((m : ℝ) + y) / (p : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hp_pos)
        nlinarith
      linarith
    exact hnot (rho_le_of_mem_Icc hge (le_trans hle hk2))
  classical
  let K : ℕ → ℤ := fun m => if hm : m ∈ B then (hspec m hm).choose else 0
  set lo : ℤ := ⌊s + 1 / 20⌋ + 1
  set hi : ℤ := ⌊s + 1 / 20⌋ + (c : ℤ)
  have hmaps : Set.MapsTo K (B : Set ℕ) (Finset.Icc lo hi : Set ℤ) := by
    intro m hm
    have hmB : m ∈ B := hm
    have hm_lt : m < p := (Finset.mem_range.mp (Finset.mem_filter.mp hmB).1)
    have hK : s + (c : ℝ) * (m : ℝ) / (p : ℝ) < (K m : ℝ) - 1 / 20 ∧
        (K m : ℝ) - 1 / 20 ≤ s + (c : ℝ) * ((m : ℝ) + y) / (p : ℝ) := by
      simpa [K, hmB] using (hspec m hmB).choose_spec
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have hnonneg : 0 ≤ (c : ℝ) * (m : ℝ) / (p : ℝ) := by positivity
    have hlt_c : (c : ℝ) * ((m : ℝ) + y) / (p : ℝ) < (c : ℝ) := by
      have hmy_lt : (m : ℝ) + y < (p : ℝ) := by
        have hm1 : (m : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm_lt
        linarith
      rw [div_lt_iff₀ hp_pos]
      nlinarith
    have h1 : s + 1 / 20 < (K m : ℝ) := by linarith [hK.1]
    have h2 : (K m : ℝ) < s + 1 / 20 + (c : ℝ) := by linarith [hK.2]
    have hfl_le : (⌊s + 1 / 20⌋ : ℝ) ≤ s + 1 / 20 := Int.floor_le (s + 1 / 20)
    have hfl_lt : s + 1 / 20 < (⌊s + 1 / 20⌋ : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 20)
    have hlo : lo ≤ K m := by
      have : (⌊s + 1 / 20⌋ : ℝ) < (K m : ℝ) := lt_of_le_of_lt hfl_le h1
      have : ⌊s + 1 / 20⌋ < K m := by exact_mod_cast this
      omega
    have hhi : K m ≤ hi := by
      have : (K m : ℝ) < ((⌊s + 1 / 20⌋ + 1 + (c : ℤ) : ℤ) : ℝ) := by
        push_cast
        linarith
      have : K m < ⌊s + 1 / 20⌋ + 1 + (c : ℤ) := by exact_mod_cast this
      omega
    exact ⟨hlo, hhi⟩
  have hinj : Set.InjOn K (B : Set ℕ) := by
    intro m1 hm1 m2 hm2 heq
    have hm1' : m1 ∈ B := hm1
    have hm2' : m2 ∈ B := hm2
    by_contra hne
    have hK1 : s + (c : ℝ) * (m1 : ℝ) / (p : ℝ) < (K m1 : ℝ) - 1 / 20 ∧
        (K m1 : ℝ) - 1 / 20 ≤ s + (c : ℝ) * ((m1 : ℝ) + y) / (p : ℝ) := by
      simpa [K, hm1'] using (hspec m1 hm1').choose_spec
    have hK2 : s + (c : ℝ) * (m2 : ℝ) / (p : ℝ) < (K m2 : ℝ) - 1 / 20 ∧
        (K m2 : ℝ) - 1 / 20 ≤ s + (c : ℝ) * ((m2 : ℝ) + y) / (p : ℝ) := by
      simpa [K, hm2'] using (hspec m2 hm2').choose_spec
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm12 : (m1 : ℝ) + 1 ≤ (m2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hstep : (c : ℝ) * ((m1 : ℝ) + y) / (p : ℝ) < (c : ℝ) * (m2 : ℝ) / (p : ℝ) := by
        apply div_lt_div_of_pos_right _ hp_pos
        nlinarith
      rw [heq] at hK1
      linarith [hK1.2, hK2.1, hstep]
    · have hm21 : (m2 : ℝ) + 1 ≤ (m1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hstep : (c : ℝ) * ((m2 : ℝ) + y) / (p : ℝ) < (c : ℝ) * (m1 : ℝ) / (p : ℝ) := by
        apply div_lt_div_of_pos_right _ hp_pos
        nlinarith
      rw [← heq] at hK2
      linarith [hK2.2, hK1.1, hstep]
  have hcard := Finset.card_le_card_of_injOn K hmaps hinj
  have hIcc : (Finset.Icc lo hi).card = c := by
    rw [Int.card_Icc]
    have : hi + 1 - lo = (c : ℤ) := by dsimp [lo, hi]; ring
    rw [this]
    exact Int.toNat_natCast c
  simpa [hIcc] using hcard

private lemma shift_card_le (p c d : ℕ) (hp : 0 < p) (hc : 0 < c) (hd : 0 < d)
    (s t y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ((Finset.range p).filter (fun m : ℕ =>
      rho (s + (c : ℝ) * ((m : ℝ) + y) / (p : ℝ)) ≤ 1 / 20 ∧
      rho (t + (d : ℝ) * ((m : ℝ) + y) / (p : ℝ)) ≤ 1 / 20)).card ≤
    ((Finset.range p).filter (fun m : ℕ =>
      rho (s + (c : ℝ) * (m : ℝ) / (p : ℝ)) ≤ 1 / 20 ∧
      rho (t + (d : ℝ) * (m : ℝ) / (p : ℝ)) ≤ 1 / 20)).card + c + d := by
  set Sy := (Finset.range p).filter (fun m : ℕ =>
    rho (s + (c : ℝ) * ((m : ℝ) + y) / (p : ℝ)) ≤ 1 / 20 ∧
    rho (t + (d : ℝ) * ((m : ℝ) + y) / (p : ℝ)) ≤ 1 / 20)
  set S0 := (Finset.range p).filter (fun m : ℕ =>
    rho (s + (c : ℝ) * (m : ℝ) / (p : ℝ)) ≤ 1 / 20 ∧
    rho (t + (d : ℝ) * (m : ℝ) / (p : ℝ)) ≤ 1 / 20)
  set B1 := (Finset.range p).filter (fun m : ℕ =>
    ¬ rho (s + (c : ℝ) * (m : ℝ) / (p : ℝ)) ≤ 1 / 20 ∧
    rho (s + (c : ℝ) * ((m : ℝ) + y) / (p : ℝ)) ≤ 1 / 20)
  set B2 := (Finset.range p).filter (fun m : ℕ =>
    ¬ rho (t + (d : ℝ) * (m : ℝ) / (p : ℝ)) ≤ 1 / 20 ∧
    rho (t + (d : ℝ) * ((m : ℝ) + y) / (p : ℝ)) ≤ 1 / 20)
  have hsub : Sy ⊆ (S0 ∪ B1) ∪ B2 := by
    intro m hm
    obtain ⟨hmr, hcy, hdy⟩ := Finset.mem_filter.mp hm
    by_cases h1 : rho (s + (c : ℝ) * (m : ℝ) / (p : ℝ)) ≤ 1 / 20
    · by_cases h2 : rho (t + (d : ℝ) * (m : ℝ) / (p : ℝ)) ≤ 1 / 20
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmr, h1, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmr, h2, hdy⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmr, h1, hcy⟩))
  have h1 := Finset.card_le_card hsub
  have h2 : ((S0 ∪ B1) ∪ B2).card ≤ S0.card + B1.card + B2.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hB1 : B1.card ≤ c := card_boundary_crossing_le p c hp hc s y hy0 hy1
  have hB2 : B2.card ≤ d := card_boundary_crossing_le p d hp hd t y hy0 hy1
  omega

private lemma sum_filter_range_mul (a b : ℕ) (P : ℕ → Prop) :
    ∑ j ∈ Finset.range b, ((Finset.range a).filter (fun m => P (b * m + j))).card =
    ((Finset.range (a * b)).filter P).card := by
  by_cases hb : b = 0
  · subst hb; simp
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ => b * x.2 + x.1) ?_ ?_ ?_
  · intro ⟨j, m⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hj, hm, hP⟩
    refine ⟨?_, hP⟩
    calc b * m + j < b * m + b := Nat.add_lt_add_left hj _
      _ = b * (m + 1) := by ring
      _ ≤ b * a := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hm)
      _ = a * b := Nat.mul_comm b a
  · intro ⟨j1, m1⟩ hx1 ⟨j2, m2⟩ hx2 heq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hx1 hx2
    have hdiv1 : (b * m1 + j1) / b = m1 := by
      rw [Nat.mul_add_div hb_pos, Nat.div_eq_of_lt hx1.1, add_zero]
    have hdiv2 : (b * m2 + j2) / b = m2 := by
      rw [Nat.mul_add_div hb_pos, Nat.div_eq_of_lt hx2.1, add_zero]
    have hmod1 : (b * m1 + j1) % b = j1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx1.1]
    have hmod2 : (b * m2 + j2) % b = j2 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx2.1]
    have hm : m1 = m2 := by rw [← hdiv1, ← hdiv2, heq]
    have hj : j1 = j2 := by rw [← hmod1, ← hmod2, heq]
    subst hm; subst hj; rfl
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    refine ⟨⟨n % b, n / b⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
      refine ⟨Nat.mod_lt n hb_pos, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hb_pos]
        exact hn.1
      · rw [Nat.div_add_mod]
        exact hn.2
    · exact Nat.div_add_mod n b

private lemma card_crt_filter (c d : ℕ) (hc : 0 < c) (hd : 0 < d) (hcop : Nat.Coprime c d)
    (P1 P2 : ℕ → Prop) :
    ((Finset.range (c * d)).filter (fun k => P1 (k % d) ∧ P2 (k % c))).card =
    ((Finset.range d).filter P1).card * ((Finset.range c).filter P2).card := by
  rw [← Finset.card_product]
  have hbij : ∀ k ∈ Finset.range (c * d), (k % d, k % c) ∈ Finset.range d ×ˢ Finset.range c := by
    intro k _
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k hd), Finset.mem_range.mpr (Nat.mod_lt k hc)⟩
  have hinj : Set.InjOn (fun k => (k % d, k % c)) (Finset.range (c * d) : Set ℕ) := by
    intro k1 hk1 k2 hk2 heq
    have hk1' : k1 < c * d := Finset.mem_range.mp hk1
    have hk2' : k2 < c * d := Finset.mem_range.mp hk2
    have hd_eq : k1 % d = k2 % d := congrArg Prod.fst heq
    have hc_eq : k1 % c = k2 % c := congrArg Prod.snd heq
    have hmod_cd : k1 ≡ k2 [MOD c * d] := by
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hc_eq, hd_eq⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hk1', Nat.mod_eq_of_lt hk2'] at hmod_cd
    exact hmod_cd
  have himg : ((Finset.range (c * d)).image (fun k => (k % d, k % c))) =
      Finset.range d ×ˢ Finset.range c := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      exact hbij k hk
    · rw [Finset.card_image_of_injOn hinj]
      simp [Nat.mul_comm]
  refine Finset.card_bij (fun k _ => (k % d, k % c)) ?_ ?_ ?_
  · intro k hk
    obtain ⟨hkr, h1, h2⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k hd), h1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k hc), h2⟩⟩
  · intro k1 hk1 k2 hk2 heq
    exact hinj (Finset.mem_filter.mp hk1).1 (Finset.mem_filter.mp hk2).1 heq
  · intro ⟨j, i⟩ hji
    obtain ⟨hj, hi⟩ := Finset.mem_product.mp hji
    obtain ⟨hjr, hjP⟩ := Finset.mem_filter.mp hj
    obtain ⟨hir, hiP⟩ := Finset.mem_filter.mp hi
    have hmem : (j, i) ∈ (Finset.range (c * d)).image (fun k => (k % d, k % c)) := by
      rw [himg]
      exact Finset.mem_product.mpr ⟨hjr, hir⟩
    rcases Finset.mem_image.mp hmem with ⟨k, hkr, hk_eq⟩
    rcases Prod.mk.inj hk_eq with ⟨h1, h2⟩
    refine ⟨k, Finset.mem_filter.mpr ⟨hkr, ?_, ?_⟩, hk_eq⟩
    · rw [h1]; exact hjP
    · rw [h2]; exact hiP

private lemma min_mod10_le_25_fin :
    ∀ rc rd : Fin 10, min (rc.val * rd.val) ((10 - rc.val) * (10 - rd.val)) ≤ 25 := by
  decide

private lemma min_mod10_le_25 (rc rd : ℕ) (hrc : rc < 10) (hrd : rd < 10) :
    min (rc * rd) ((10 - rc) * (10 - rd)) ≤ 25 :=
  min_mod10_le_25_fin ⟨rc, hrc⟩ ⟨rd, hrd⟩

private lemma pair_cutoff_small_ordered :
    ∀ c : Fin 5, ∀ d : Fin 44,
      2 ≤ c.val → c.val ≤ d.val → 362 < c.val ^ 2 + d.val ^ 2 →
      100 * c.val * d.val +
        140 * min ((c.val % 10) * (d.val % 10)) ((10 - c.val % 10) * (10 - d.val % 10)) ≤
      140 * (c.val * d.val) := by
  decide

private lemma pair_cutoff_arith_ordered (c d K : ℕ)
    (hc : 0 < c) (hcd : c ≤ d) (hsq : 362 < c ^ 2 + d ^ 2)
    (hK : K = 145 ∨ (K = 140 ∧ ¬ (c = 1 ∧ d = 29))) :
    100 * c * d + K * min ((c % 10) * (d % 10)) ((10 - c % 10) * (10 - d % 10)) ≤
      K * (c * d) := by
  have hm25 : min ((c % 10) * (d % 10)) ((10 - c % 10) * (10 - d % 10)) ≤ 25 :=
    min_mod10_le_25 (c % 10) (d % 10) (Nat.mod_lt c (by decide)) (Nat.mod_lt d (by decide))
  by_cases hbig : 88 ≤ c * d
  · rcases hK with rfl | ⟨rfl, _⟩ <;> nlinarith
  · by_cases hc1 : c = 1
    · subst hc1
      have hd20 : 20 ≤ d := by nlinarith
      have hmin : min ((1 % 10) * (d % 10)) ((10 - 1 % 10) * (10 - d % 10)) = d % 10 := by
        have hlt : d % 10 < 10 := Nat.mod_lt d (by decide)
        have h1 : 1 % 10 = 1 := by decide
        rw [h1, one_mul]
        exact min_eq_left (by omega)
      rw [hmin]
      rcases hK with rfl | ⟨rfl, hne⟩
      · omega
      · have hdne : d ≠ 29 := fun h => hne ⟨rfl, h⟩
        omega
    · have hc2 : 2 ≤ c := by omega
      have hc4 : c ≤ 4 := by
        by_contra h5
        have hc5 : 5 ≤ c := by omega
        have hd17 : d ≤ 17 := by nlinarith
        have hcd_le : c ≤ 9 := by nlinarith
        nlinarith
      have hd43 : d ≤ 43 := by nlinarith
      have h140 := pair_cutoff_small_ordered ⟨c, by omega⟩ ⟨d, by omega⟩ hc2 hcd hsq
      dsimp only at h140
      rcases hK with rfl | ⟨rfl, _⟩
      · have hle : min ((c % 10) * (d % 10)) ((10 - c % 10) * (10 - d % 10)) ≤ c * d := by
          refine le_trans (min_le_left _ _) ?_
          exact Nat.mul_le_mul (Nat.mod_le c 10) (Nat.mod_le d 10)
        nlinarith
      · exact h140

private lemma pair_cutoff_arith (c d K : ℕ)
    (hc : 0 < c) (hd : 0 < d) (hsq : 362 < c ^ 2 + d ^ 2)
    (hK : K = 145 ∨ (K = 140 ∧ ¬ ((c = 1 ∧ d = 29) ∨ (c = 29 ∧ d = 1)))) :
    100 * c * d + K * min ((c % 10) * (d % 10)) ((10 - c % 10) * (10 - d % 10)) ≤
      K * (c * d) := by
  by_cases hcd : c ≤ d
  · refine pair_cutoff_arith_ordered c d K hc hcd hsq ?_
    rcases hK with rfl | ⟨rfl, hne⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, fun h => hne (Or.inl h)⟩
  · have hdc : d ≤ c := by omega
    have hsq' : 362 < d ^ 2 + c ^ 2 := by linarith
    have h := pair_cutoff_arith_ordered d c K hd hdc hsq' (by
      rcases hK with rfl | ⟨rfl, hne⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, fun ⟨h1, h2⟩ => hne (Or.inr ⟨h2, h1⟩)⟩)
    simpa only [Nat.mul_comm c d, Nat.mul_comm (c % 10) (d % 10),
      Nat.mul_comm (10 - c % 10) (10 - d % 10), Nat.mul_assoc] using h

private lemma discrete_grid_lower_bound_gen (p c d K : ℕ)
    (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (hcop : Nat.Coprime c d)
    (hsq : 362 < c ^ 2 + d ^ 2)
    (hK : K = 145 ∨ (K = 140 ∧ ¬ ((c = 1 ∧ d = 29) ∨ (c = 29 ∧ d = 1))))
    (s t : ℝ) :
    p ≤ K * (((Finset.range p).filter (fun m : ℕ =>
      rho (s + (c : ℝ) * (m : ℝ) / (p : ℝ)) ≤ 1 / 20 ∧
      rho (t + (d : ℝ) * (m : ℝ) / (p : ℝ)) ≤ 1 / 20)).card + c + d + 1) := by
  set N0 : ℕ := ((Finset.range p).filter (fun m : ℕ =>
    rho (s + (c : ℝ) * (m : ℝ) / (p : ℝ)) ≤ 1 / 20 ∧
    rho (t + (d : ℝ) * (m : ℝ) / (p : ℝ)) ≤ 1 / 20)).card
  let P_all : ℕ → Prop := fun n =>
    rho (s + (c : ℝ) * ((n : ℝ) / ((c * d * p : ℕ) : ℝ))) ≤ 1 / 20 ∧
    rho (t + (d : ℝ) * ((n : ℝ) / ((c * d * p : ℕ) : ℝ))) ≤ 1 / 20
  have h_upper : ((Finset.range (c * d * p)).filter P_all).card ≤ c * d * (N0 + c + d) := by
    have hrange_eq : Finset.range (c * d * p) = Finset.range (p * (c * d)) :=
      congrArg Finset.range (by ring)
    have hsum1 : ∑ j ∈ Finset.range (c * d), ((Finset.range p).filter (fun m => P_all (c * d * m + j))).card =
        ((Finset.range (c * d * p)).filter P_all).card := by
      rw [hrange_eq]
      convert sum_filter_range_mul p (c * d) P_all
    rw [← hsum1]
    have hterm : ∀ j ∈ Finset.range (c * d),
        ((Finset.range p).filter (fun m => P_all (c * d * m + j))).card ≤ N0 + c + d := by
      intro j hj
      have hj_lt : j < c * d := Finset.mem_range.mp hj
      have hcd_pos : (0 : ℝ) < ((c * d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hc hd)
      set y : ℝ := (j : ℝ) / ((c * d : ℕ) : ℝ)
      have hy0 : 0 ≤ y := by positivity
      have hy1 : y < 1 := by
        dsimp [y]
        rw [div_lt_one hcd_pos]
        exact_mod_cast hj_lt
      have heq_filter : (Finset.range p).filter (fun m => P_all (c * d * m + j)) =
          (Finset.range p).filter (fun m : ℕ =>
            rho (s + (c : ℝ) * ((m : ℝ) + y) / (p : ℝ)) ≤ 1 / 20 ∧
            rho (t + (d : ℝ) * ((m : ℝ) + y) / (p : ℝ)) ≤ 1 / 20) := by
        ext m
        simp only [Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        have hcd_ne : ((c * d : ℕ) : ℝ) ≠ 0 := ne_of_gt hcd_pos
        have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hp)
        have hval : ((c * d * m + j : ℕ) : ℝ) / ((c * d * p : ℕ) : ℝ) = ((m : ℝ) + y) / (p : ℝ) := by
          dsimp [y]
          push_cast
          field_simp [hcd_ne, hp_ne]
        dsimp only [P_all]
        rw [hval, mul_div_assoc', mul_div_assoc']
      rw [heq_filter]
      exact shift_card_le p c d hp hc hd s t y hy0 hy1
    calc ∑ j ∈ Finset.range (c * d), ((Finset.range p).filter (fun m => P_all (c * d * m + j))).card
        ≤ ∑ _j ∈ Finset.range (c * d), (N0 + c + d) := Finset.sum_le_sum hterm
      _ = c * d * (N0 + c + d) := by simp
  let Fd : ℕ → ℕ := fun r =>
    ((Finset.range d).filter (fun j : ℕ => rho (s + ((j : ℝ) + (r : ℝ) / (p : ℝ)) / (d : ℝ)) ≤ 1 / 20)).card
  let Fc : ℕ → ℕ := fun r =>
    ((Finset.range c).filter (fun i : ℕ => rho (t + ((i : ℝ) + (r : ℝ) / (p : ℝ)) / (c : ℝ)) ≤ 1 / 20)).card
  have hsum_eq : ((Finset.range (c * d * p)).filter P_all).card =
      ∑ r ∈ Finset.range p, Fd r * Fc r := by
    have hsum2 : ∑ r ∈ Finset.range p, ((Finset.range (c * d)).filter (fun k => P_all (p * k + r))).card =
        ((Finset.range (c * d * p)).filter P_all).card := by
      convert sum_filter_range_mul (c * d) p P_all
    rw [← hsum2]
    refine Finset.sum_congr rfl ?_
    intro r _
    have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hc)
    have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hd)
    have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hp)
    have hpred : ∀ k : ℕ, P_all (p * k + r) ↔
        (rho (s + (((k % d : ℕ) : ℝ) + (r : ℝ) / (p : ℝ)) / (d : ℝ)) ≤ 1 / 20 ∧
         rho (t + (((k % c : ℕ) : ℝ) + (r : ℝ) / (p : ℝ)) / (c : ℝ)) ≤ 1 / 20) := by
      intro k
      have h1 : s + (c : ℝ) * (((p * k + r : ℕ) : ℝ) / ((c * d * p : ℕ) : ℝ)) =
          (s + (((k % d : ℕ) : ℝ) + (r : ℝ) / (p : ℝ)) / (d : ℝ)) + (((k / d : ℕ) : ℤ) : ℝ) := by
        have hkd : (k : ℝ) = (d : ℝ) * ((k / d : ℕ) : ℝ) + ((k % d : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod k d).symm
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Int.cast_natCast]
        field_simp [hc_ne, hd_ne, hp_ne]
        nlinarith [hkd]
      have h2 : t + (d : ℝ) * (((p * k + r : ℕ) : ℝ) / ((c * d * p : ℕ) : ℝ)) =
          (t + (((k % c : ℕ) : ℝ) + (r : ℝ) / (p : ℝ)) / (c : ℝ)) + (((k / c : ℕ) : ℤ) : ℝ) := by
        have hkc : (k : ℝ) = (c : ℝ) * ((k / c : ℕ) : ℝ) + ((k % c : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod k c).symm
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Int.cast_natCast]
        field_simp [hc_ne, hd_ne, hp_ne]
        nlinarith [hkc]
      dsimp only [P_all]
      rw [h1, h2, rho_add_int, rho_add_int]
    have hfilt : (Finset.range (c * d)).filter (fun k => P_all (p * k + r)) =
        (Finset.range (c * d)).filter (fun k =>
          rho (s + (((k % d : ℕ) : ℝ) + (r : ℝ) / (p : ℝ)) / (d : ℝ)) ≤ 1 / 20 ∧
          rho (t + (((k % c : ℕ) : ℝ) + (r : ℝ) / (p : ℝ)) / (c : ℝ)) ≤ 1 / 20) := by
      ext k; simp only [Finset.mem_filter]; exact and_congr_right fun _ => hpred k
    rw [hfilt]
    convert card_crt_filter c d hc hd hcop
      (fun j : ℕ => rho (s + ((j : ℝ) + (r : ℝ) / (p : ℝ)) / (d : ℝ)) ≤ 1 / 20)
      (fun i : ℕ => rho (t + ((i : ℝ) + (r : ℝ) / (p : ℝ)) / (c : ℝ)) ≤ 1 / 20)
  set qd : ℕ := d / 10
  set rd : ℕ := d % 10
  set qc : ℕ := c / 10
  set rc : ℕ := c % 10
  set A : Finset ℕ := (Finset.range p).filter (fun r => qd + 1 ≤ Fd r)
  set B : Finset ℕ := (Finset.range p).filter (fun r => qc + 1 ≤ Fc r)
  have hFd_ge : ∀ r ∈ Finset.range p, qd ≤ Fd r := by
    intro r _
    have hconv : (Finset.range d).filter (fun j : ℕ =>
          rho (s + ((j : ℝ) + (r : ℝ) / (p : ℝ)) / (d : ℝ)) ≤ 1 / 20) =
        (Finset.range d).filter (fun j : ℕ =>
          rho ((s + ((r : ℝ) / (p : ℝ)) / (d : ℝ)) + (j : ℝ) / (d : ℝ)) ≤ 1 / 20) := by
      ext j; simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have : s + ((j : ℝ) + (r : ℝ) / (p : ℝ)) / (d : ℝ) =
          (s + ((r : ℝ) / (p : ℝ)) / (d : ℝ)) + (j : ℝ) / (d : ℝ) := by ring
      rw [this]
    dsimp only [Fd]
    rw [hconv]
    exact card_grid_rho_le d hd (s + ((r : ℝ) / (p : ℝ)) / (d : ℝ))
  have hFc_ge : ∀ r ∈ Finset.range p, qc ≤ Fc r := by
    intro r _
    have hconv : (Finset.range c).filter (fun i : ℕ =>
          rho (t + ((i : ℝ) + (r : ℝ) / (p : ℝ)) / (c : ℝ)) ≤ 1 / 20) =
        (Finset.range c).filter (fun i : ℕ =>
          rho ((t + ((r : ℝ) / (p : ℝ)) / (c : ℝ)) + (i : ℝ) / (c : ℝ)) ≤ 1 / 20) := by
      ext i; simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have : t + ((i : ℝ) + (r : ℝ) / (p : ℝ)) / (c : ℝ) =
          (t + ((r : ℝ) / (p : ℝ)) / (c : ℝ)) + (i : ℝ) / (c : ℝ) := by ring
      rw [this]
    dsimp only [Fc]
    rw [hconv]
    exact card_grid_rho_le c hc (t + ((r : ℝ) / (p : ℝ)) / (c : ℝ))
  have hA_card : (p * rd) / 10 ≤ A.card := card_extra_grid_ge d p hd hp s
  have hB_card : (p * rc) / 10 ≤ B.card := card_extra_grid_ge c p hc hp t
  have hsum_lower : p * qd * qc + qd * B.card + qc * A.card + (A ∩ B).card ≤
      ∑ r ∈ Finset.range p, Fd r * Fc r := by
    have hpt : ∀ r ∈ Finset.range p,
        (qd + if r ∈ A then 1 else 0) * (qc + if r ∈ B then 1 else 0) ≤ Fd r * Fc r := by
      intro r hr
      refine Nat.mul_le_mul ?_ ?_
      · by_cases hA : r ∈ A
        · simp only [hA, ↓reduceIte]; exact (Finset.mem_filter.mp hA).2
        · simp only [hA, ↓reduceIte]; exact hFd_ge r hr
      · by_cases hB : r ∈ B
        · simp only [hB, ↓reduceIte]; exact (Finset.mem_filter.mp hB).2
        · simp only [hB, ↓reduceIte]; exact hFc_ge r hr
    have hexp : ∑ r ∈ Finset.range p,
        (qd + if r ∈ A then 1 else 0) * (qc + if r ∈ B then 1 else 0) =
        p * qd * qc + qd * B.card + qc * A.card + (A ∩ B).card := by
      have hterm : ∀ r ∈ Finset.range p,
          (qd + if r ∈ A then 1 else 0) * (qc + if r ∈ B then 1 else 0) =
          qd * qc + qd * (if r ∈ B then 1 else 0) + qc * (if r ∈ A then 1 else 0) +
          (if r ∈ A ∩ B then 1 else 0) := by
        intro r _
        by_cases hA : r ∈ A <;> by_cases hB : r ∈ B <;>
          simp [hA, hB, Finset.mem_inter] <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib]
      have h1 : ∑ _r ∈ Finset.range p, qd * qc = p * qd * qc := by
        simp [Nat.mul_assoc]
      have h2 : ∑ r ∈ Finset.range p, qd * (if r ∈ B then 1 else 0) = qd * B.card := by
        rw [← Finset.mul_sum, Finset.sum_boole]
        have hsub : B ⊆ Finset.range p := Finset.filter_subset _ _
        simp only [Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      have h3 : ∑ r ∈ Finset.range p, qc * (if r ∈ A then 1 else 0) = qc * A.card := by
        rw [← Finset.mul_sum, Finset.sum_boole]
        have hsub : A ⊆ Finset.range p := Finset.filter_subset _ _
        simp only [Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      have h4 : ∑ r ∈ Finset.range p, (if r ∈ A ∩ B then 1 else 0) = (A ∩ B).card := by
        rw [Finset.sum_boole]
        have hsub : A ∩ B ⊆ Finset.range p :=
          Finset.inter_subset_left.trans (Finset.filter_subset _ _)
        simp only [Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      rw [h1, h2, h3, h4]
    rw [← hexp]
    exact Finset.sum_le_sum hpt
  have hmain_nat : p * qd * qc + qd * B.card + qc * A.card + (A ∩ B).card ≤ c * d * (N0 + c + d) :=
    le_trans hsum_lower (hsum_eq ▸ h_upper)
  have hA10 : p * rd ≤ 10 * A.card + 9 := by omega
  have hB10 : p * rc ≤ 10 * B.card + 9 := by omega
  have hAB : A.card + B.card ≤ (A ∩ B).card + p := by
    have hu : (A ∪ B).card ≤ p := by
      have hsub : A ∪ B ⊆ Finset.range p :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      exact (Finset.card_le_card hsub).trans (by simp)
    have hie := Finset.card_union_add_card_inter A B
    omega
  have hd_eq : d = 10 * qd + rd := by omega
  have hc_eq : c = 10 * qc + rc := by omega
  have hcd_sum : 20 ≤ c + d := by nlinarith
  have hround : 90 * (qd + qc + 2) ≤ 100 * c * d := by nlinarith
  have hmain100 :
      100 * (p * qd * qc) + 100 * (qd * B.card) + 100 * (qc * A.card) + 100 * (A ∩ B).card ≤
      100 * c * d * (N0 + c + d) := by
    have h1 := Nat.mul_le_mul_left 100 hmain_nat
    linarith
  have h100_bound : p * (c * d) ≤
      100 * c * d * (N0 + c + d + 1) + p * min (rc * rd) ((10 - rc) * (10 - rd)) := by
    have hrc_lt : rc < 10 := Nat.mod_lt c (by decide)
    have hrd_lt : rd < 10 := Nat.mod_lt d (by decide)
    have hcd_expand : p * (c * d) =
        100 * (p * qd * qc) + 10 * qd * (p * rc) + 10 * qc * (p * rd) + p * (rc * rd) := by
      rw [hc_eq, hd_eq]; ring
    have hB_mul : 10 * qd * (p * rc) ≤ 100 * (qd * B.card) + 90 * qd := by
      have h1 := Nat.mul_le_mul_left (10 * qd) hB10
      linarith
    have hA_mul : 10 * qc * (p * rd) ≤ 100 * (qc * A.card) + 90 * qc := by
      have h1 := Nat.mul_le_mul_left (10 * qc) hA10
      linarith
    have hRHS_eq : 100 * c * d * (N0 + c + d + 1) = 100 * c * d * (N0 + c + d) + 100 * c * d := by
      ring
    by_cases hrcd : rc + rd ≤ 10
    · have hmin_eq : min (rc * rd) ((10 - rc) * (10 - rd)) = rc * rd := by
        apply min_eq_left
        have h1 : (10 - rc) * (10 - rd) = 100 + rc * rd - 10 * (rc + rd) := by
          zify [show rc ≤ 10 by omega, show rd ≤ 10 by omega]
          have : 10 * (rc + rd) ≤ 100 + rc * rd := by omega
          zify [this]
          ring
        omega
      rw [hmin_eq, hcd_expand, hRHS_eq]
      linarith [hmain100, hB_mul, hA_mul, hround]
    · have hmin_eq : min (rc * rd) ((10 - rc) * (10 - rd)) = (10 - rc) * (10 - rd) := by
        apply min_eq_right
        have h1 : (10 - rc) * (10 - rd) + 10 * (rc + rd) = 100 + rc * rd := by
          zify [show rc ≤ 10 by omega, show rd ≤ 10 by omega]
          ring
        omega
      rw [hmin_eq, hRHS_eq]
      have h10_ident : (10 - rc) * (10 - rd) + 10 * rc + 10 * rd = 100 + rc * rd := by
        zify [show rc ≤ 10 by omega, show rd ≤ 10 by omega]
        ring
      have hcd_expand2 : p * (c * d) + 100 * p =
          100 * (p * qd * qc) + 10 * qd * (p * rc) + 10 * qc * (p * rd) +
          10 * (p * rc) + 10 * (p * rd) + p * ((10 - rc) * (10 - rd)) := by
        have hp_ident := congrArg (fun x => p * x) h10_ident
        linarith [hcd_expand, hp_ident]
      have hB10_10 : 10 * (p * rc) ≤ 100 * B.card + 90 := by omega
      have hA10_10 : 10 * (p * rd) ≤ 100 * A.card + 90 := by omega
      have hAB100 : 100 * A.card + 100 * B.card ≤ 100 * (A ∩ B).card + 100 * p := by omega
      linarith [hcd_expand2, hmain100, hB_mul, hA_mul, hB10_10, hA10_10, hAB100, hround]
  have harith : 100 * c * d + K * min (rc * rd) ((10 - rc) * (10 - rd)) ≤ K * (c * d) :=
    pair_cutoff_arith c d K hc hd hsq hK
  set m := min (rc * rd) ((10 - rc) * (10 - rd))
  have hmul1 : (100 * c * d + K * m) * p ≤ (K * (c * d)) * p := Nat.mul_le_mul_right p harith
  have hmul2 : K * (p * (c * d)) ≤ K * (100 * c * d * (N0 + c + d + 1) + p * m) :=
    Nat.mul_le_mul_left K h100_bound
  have hmul_cd : (100 * c * d) * p ≤ (100 * c * d) * (K * (N0 + c + d + 1)) := by
    have heq1 : (100 * c * d + K * m) * p = (100 * c * d) * p + K * (p * m) := by ring
    have heq2 : (K * (c * d)) * p = K * (p * (c * d)) := by ring
    have heq3 : K * (100 * c * d * (N0 + c + d + 1) + p * m) =
        (100 * c * d) * (K * (N0 + c + d + 1)) + K * (p * m) := by ring
    linarith
  exact Nat.le_of_mul_le_mul_left hmul_cd (by positivity)

private lemma int_cast_zmod_eq_zero_iff_dvd {p : ℕ} (a : ℤ) :
    (a : ZMod p) = 0 → p ∣ a.natAbs := by
  intro h0
  have hnat : ((a.natAbs : ℕ) : ZMod p) = 0 := by
    rcases Int.natAbs_eq a with hpos | hneg
    · have : (a : ZMod p) = ((a.natAbs : ℕ) : ZMod p) := by
        conv_lhs => rw [hpos]
        exact Int.cast_natCast a.natAbs
      rwa [← this]
    · have : (a : ZMod p) = -((a.natAbs : ℕ) : ZMod p) := by
        conv_lhs => rw [hneg]
        rw [Int.cast_neg, Int.cast_natCast]
      rw [this, neg_eq_zero] at h0
      exact h0
  exact (ZMod.natCast_eq_zero_iff a.natAbs p).mp hnat

private lemma rho_zmod_int_mul {p : ℕ} [NeZero p] (x : ℝ) (a : ℤ) (m : ZMod p) :
    rho (x + (((m * (a : ZMod p)).val : ℝ) / (p : ℝ))) =
    rho ((if 0 ≤ a then x else -x) + (a.natAbs : ℝ) * (m.val : ℝ) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  by_cases ha : 0 ≤ a
  · simp only [ha, ↓reduceIte]
    have ha_eq : (a : ZMod p) = ((a.natAbs : ℕ) : ZMod p) := by
      have : a = (a.natAbs : ℤ) := (Int.natAbs_of_nonneg ha).symm
      conv_lhs => rw [this]
      exact Int.cast_natCast a.natAbs
    rw [ha_eq]
    have hval : ((m * ((a.natAbs : ℕ) : ZMod p)).val : ℕ) = (m.val * a.natAbs) % p := by
      rw [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod]
    rw [hval]
    set q : ℕ := (m.val * a.natAbs) / p
    have hdiv : ((m.val : ℝ) * (a.natAbs : ℝ)) =
        (p : ℝ) * (q : ℝ) + (((m.val * a.natAbs) % p : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (m.val * a.natAbs) p).symm
    have hshift : x + (((m.val * a.natAbs) % p : ℕ) : ℝ) / (p : ℝ) =
        (x + (a.natAbs : ℝ) * (m.val : ℝ) / (p : ℝ)) - ((q : ℤ) : ℝ) := by
      rw [Int.cast_natCast]
      field_simp [hp_ne]
      linarith [hdiv]
    rw [hshift, rho_sub_int]
  · simp only [ha, ↓reduceIte]
    have ha_neg : a = -((a.natAbs : ℤ)) := by omega
    have ha_eq : (a : ZMod p) = -((a.natAbs : ℕ) : ZMod p) := by
      conv_lhs => rw [ha_neg]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [ha_eq, mul_neg]
    set z : ZMod p := m * ((a.natAbs : ℕ) : ZMod p)
    have hsum_zero : ((-z).val + m.val * a.natAbs) % p = 0 := by
      have hz : ((m.val * a.natAbs : ℕ) : ZMod p) = z := by
        simp [z, Nat.cast_mul]
      have h1 : ((-z : ZMod p) + ((m.val * a.natAbs : ℕ) : ZMod p)) = 0 := by
        rw [hz, neg_add_cancel]
      have h2 : ((((-z).val + m.val * a.natAbs : ℕ) : ZMod p)) = 0 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
        exact h1
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h2)
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum_zero
    have hshift : x + (((-z).val : ℝ) / (p : ℝ)) =
        -(-x + (a.natAbs : ℝ) * (m.val : ℝ) / (p : ℝ)) + ((k : ℤ) : ℝ) := by
      have hk_real : (((-z).val : ℝ) + (m.val : ℝ) * (a.natAbs : ℝ)) = (p : ℝ) * (k : ℝ) := by
        exact_mod_cast hk
      rw [Int.cast_natCast]
      field_simp [hp_ne]
      linarith [hk_real]
    rw [hshift, rho_add_int, rho_neg]

private lemma exists_coprime_relation {p : ℕ} (hprime : p.Prime) (hp12 : 10 ^ 12 ≤ p)
    (u v : ZMod p) (hu : u ≠ 0) (hv : v ≠ 0) :
    letI : NeZero p := ⟨hprime.ne_zero⟩
    ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ a.natAbs ≤ Nat.sqrt p ∧ b.natAbs ≤ Nat.sqrt p ∧
      Nat.Coprime a.natAbs b.natAbs ∧ (a : ZMod p) * u + (b : ZMod p) * v = 0 := by
  let _ : NeZero p := ⟨hprime.ne_zero⟩
  let _ : Fact p.Prime := ⟨hprime⟩
  set M : ℕ := Nat.sqrt p
  have hM_lt : p < (M + 1) * (M + 1) := Nat.lt_succ_sqrt p
  have hM_le : M * M ≤ p := Nat.sqrt_le p
  have hM_lt_p : M < p := by nlinarith
  let φ : Fin (M + 1) × Fin (M + 1) → ZMod p :=
    fun x => (x.1.val : ZMod p) * u + (x.2.val : ZMod p) * v
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (M + 1) × Fin (M + 1)) := by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact hM_lt
  obtain ⟨⟨i1, j1⟩, ⟨i2, j2⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  set a0 : ℤ := (i1.val : ℤ) - (i2.val : ℤ)
  set b0 : ℤ := (j1.val : ℤ) - (j2.val : ℤ)
  have hab0_ne : a0 ≠ 0 ∨ b0 ≠ 0 := by
    by_contra hboth
    have ha0 : a0 = 0 := by tauto
    have hb0 : b0 = 0 := by tauto
    have hi : i1 = i2 := Fin.ext (by omega)
    have hj : j1 = j2 := Fin.ext (by omega)
    exact hne (Prod.ext hi hj)
  have ha0_le : a0.natAbs ≤ M := by
    have := i1.isLt; have := i2.isLt; omega
  have hb0_le : b0.natAbs ≤ M := by
    have := j1.isLt; have := j2.isLt; omega
  have hrel0 : (a0 : ZMod p) * u + (b0 : ZMod p) * v = 0 := by
    have h1 : (i1.val : ZMod p) * u + (j1.val : ZMod p) * v =
        (i2.val : ZMod p) * u + (j2.val : ZMod p) * v := heq
    have h2 : (((i1.val : ℤ) - (i2.val : ℤ) : ℤ) : ZMod p) * u +
        (((j1.val : ℤ) - (j2.val : ℤ) : ℤ) : ZMod p) * v = 0 := by
      push_cast
      linear_combination h1
    exact h2
  set g : ℕ := Nat.gcd a0.natAbs b0.natAbs
  have hg_pos : 0 < g := by
    rcases hab0_ne with ha | hb
    · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ha)
    · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hb)
  have hg_le : g ≤ M := by
    rcases hab0_ne with ha | hb
    · exact le_trans (Nat.gcd_le_left _ (Int.natAbs_pos.mpr ha)) ha0_le
    · exact le_trans (Nat.gcd_le_right _ (Int.natAbs_pos.mpr hb)) hb0_le
  have hg_lt_p : g < p := lt_of_le_of_lt hg_le hM_lt_p
  have hga : (g : ℤ) ∣ a0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hgb : (g : ℤ) ∣ b0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  obtain ⟨a, ha_eq⟩ := hga
  obtain ⟨b, hb_eq⟩ := hgb
  have hrel : (a : ZMod p) * u + (b : ZMod p) * v = 0 := by
    have hgz : (g : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ g := (ZMod.natCast_eq_zero_iff g p).mp h0
      exact absurd (Nat.le_of_dvd hg_pos hdvd) (not_le_of_gt hg_lt_p)
    have hmul : (g : ZMod p) * ((a : ZMod p) * u + (b : ZMod p) * v) = 0 := by
      have ha0' : (a0 : ZMod p) = (g : ZMod p) * (a : ZMod p) := by
        rw [ha_eq, Int.cast_mul, Int.cast_natCast]
      have hb0' : (b0 : ZMod p) = (g : ZMod p) * (b : ZMod p) := by
        rw [hb_eq, Int.cast_mul, Int.cast_natCast]
      calc (g : ZMod p) * ((a : ZMod p) * u + (b : ZMod p) * v)
          = ((g : ZMod p) * (a : ZMod p)) * u + ((g : ZMod p) * (b : ZMod p)) * v := by ring
        _ = (a0 : ZMod p) * u + (b0 : ZMod p) * v := by rw [← ha0', ← hb0']
        _ = 0 := hrel0
    exact (mul_eq_zero.mp hmul).resolve_left hgz
  have ha_le : a.natAbs ≤ M := by
    have : a0.natAbs = g * a.natAbs := by rw [ha_eq, Int.natAbs_mul, Int.natAbs_natCast]
    exact le_trans (Nat.le_mul_of_pos_left _ hg_pos) (this ▸ ha0_le)
  have hb_le : b.natAbs ≤ M := by
    have : b0.natAbs = g * b.natAbs := by rw [hb_eq, Int.natAbs_mul, Int.natAbs_natCast]
    exact le_trans (Nat.le_mul_of_pos_left _ hg_pos) (this ▸ hb0_le)
  have hcop : Nat.Coprime a.natAbs b.natAbs := by
    have h1 : a0.natAbs = g * a.natAbs := by rw [ha_eq, Int.natAbs_mul, Int.natAbs_natCast]
    have h2 : b0.natAbs = g * b.natAbs := by rw [hb_eq, Int.natAbs_mul, Int.natAbs_natCast]
    have hgcd : g = g * Nat.gcd a.natAbs b.natAbs := by
      calc g = Nat.gcd a0.natAbs b0.natAbs := rfl
        _ = Nat.gcd (g * a.natAbs) (g * b.natAbs) := by rw [h1, h2]
        _ = g * Nat.gcd a.natAbs b.natAbs := Nat.gcd_mul_left g a.natAbs b.natAbs
    have : Nat.gcd a.natAbs b.natAbs = 1 := by nlinarith
    exact this
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hbv : (b : ZMod p) * v = 0 := by simpa [ha0] using hrel
    have hbz : (b : ZMod p) = 0 := (mul_eq_zero.mp hbv).resolve_right hv
    have hpdvd : p ∣ b.natAbs := int_cast_zmod_eq_zero_iff_dvd b hbz
    have hb_pos : 0 < b.natAbs := by
      by_contra hb0
      have hb0' : b = 0 := Int.natAbs_eq_zero.mp (by omega)
      have ha0' : a0 = 0 := by simp [ha_eq, ha0]
      have hb0'' : b0 = 0 := by simp [hb_eq, hb0']
      rcases hab0_ne with h | h <;> contradiction
    exact absurd (Nat.le_of_dvd hb_pos hpdvd) (not_le_of_gt (lt_of_le_of_lt hb_le hM_lt_p))
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hau : (a : ZMod p) * u = 0 := by simpa [hb0] using hrel
    have haz : (a : ZMod p) = 0 := (mul_eq_zero.mp hau).resolve_right hu
    have hpdvd : p ∣ a.natAbs := int_cast_zmod_eq_zero_iff_dvd a haz
    have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha_ne
    exact absurd (Nat.le_of_dvd ha_pos hpdvd) (not_le_of_gt (lt_of_le_of_lt ha_le hM_lt_p))
  exact ⟨a, b, ha_ne, hb_ne, ha_le, hb_le, hcop, hrel⟩

private lemma exceptional_of_ratio29 {p : ℕ} (a b : ℤ) (u v : ZMod p)
    (hrel : (a : ZMod p) * u + (b : ZMod p) * v = 0)
    (h29 : (b.natAbs = 1 ∧ a.natAbs = 29) ∨ (b.natAbs = 29 ∧ a.natAbs = 1)) :
    u = 29 * v ∨ u = -(29 * v) ∨ v = 29 * u ∨ v = -(29 * u) := by
  rcases h29 with ⟨hb1, ha29⟩ | ⟨hb29, ha1⟩
  · have hb : b = 1 ∨ b = -1 := by omega
    have ha : a = 29 ∨ a = -29 := by omega
    rcases hb with rfl | rfl <;> rcases ha with rfl | rfl
    · right; right; right
      push_cast at hrel; linear_combination hrel
    · right; right; left
      push_cast at hrel; linear_combination hrel
    · right; right; left
      push_cast at hrel; linear_combination -hrel
    · right; right; right
      push_cast at hrel; linear_combination -hrel
  · have hb : b = 29 ∨ b = -29 := by omega
    have ha : a = 1 ∨ a = -1 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · right; left
      push_cast at hrel; linear_combination hrel
    · left
      push_cast at hrel; linear_combination hrel
    · left
      push_cast at hrel; linear_combination -hrel
    · right; left
      push_cast at hrel; linear_combination -hrel

end Conjectures.LonelyRunner.ShortPairArcGainOffRatio29Aux

open Conjectures.LonelyRunner.ShortPairArcGainOffRatio29Aux in
theorem Conjectures.LonelyRunner.ShortPairArcGainOffRatio29 : (by
  classical
  exact
    ∀ (p : ℕ) (hp : p.Prime), 2390413893210433 ≤ p →
      letI : NeZero p := ⟨hp.ne_zero⟩
      ∀ (u : Fin 2 → ZMod p), (∀ i, u i ≠ 0) →
        (∀ h : Fin 2 → ℤ, (∑ i, h i ^ 2) ≤ (362 : ℤ) →
          (∑ i, (h i : ZMod p) * u i) = 0 → ∀ i, h i = 0) →
        ∀ z : Fin 2 → ℝ,
          let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
          let exceptional : ZMod p → ZMod p → Prop := fun x y =>
        x = 29 * y ∨ x = -(29 * y) ∨ y = 29 * x ∨ y = -(29 * x)
          let mass : ℝ := ((Finset.univ.filter (fun l : ZMod p =>
            ∀ i, ρ (z i + ((l * u i).val : ℝ) / (p : ℝ)) ≤ 1 / 20)).card : ℝ) / (p : ℝ)
          1 / 145 - 4 / Real.sqrt (p : ℝ) ≤ mass ∧
            (¬ exceptional (u 0) (u 1) → 1 / 140 - 4 / Real.sqrt (p : ℝ) ≤ mass)) := by
  classical
  intro p hprime hpbig u hu hno z ρ exceptional mass
  let _ : NeZero p := ⟨hprime.ne_zero⟩
  let _ : Fact p.Prime := ⟨hprime⟩
  have hp12 : 10 ^ 12 ≤ p := by omega
  obtain ⟨a, b, ha_ne, hb_ne, ha_le, hb_le, hcop, hrel⟩ :=
    exists_coprime_relation hprime hp12 (u 0) (u 1) (hu 0) (hu 1)
  have hp_pos : 0 < p := hprime.pos
  have hM_le : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
  have hM_lt_p : Nat.sqrt p < p := by nlinarith
  have hbz : (b : ZMod p) ≠ 0 := by
    intro h0
    have hpdvd : p ∣ b.natAbs := int_cast_zmod_eq_zero_iff_dvd b h0
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hb_ne) hpdvd)
      (not_le_of_gt (lt_of_le_of_lt hb_le hM_lt_p))
  set U : ZMod p := u 0 * (b : ZMod p)⁻¹
  have hU_ne : U ≠ 0 := mul_ne_zero (hu 0) (inv_ne_zero hbz)
  have hu0_eq : u 0 = (b : ZMod p) * U := by
    dsimp [U]; field_simp [hbz]
  have hu1_eq : u 1 = (-a : ZMod p) * U := by
    have hbv : (b : ZMod p) * u 1 = (-a : ZMod p) * u 0 := by
      linear_combination hrel
    dsimp [U]
    calc u 1 = (b : ZMod p)⁻¹ * ((b : ZMod p) * u 1) := by field_simp [hbz]
      _ = (b : ZMod p)⁻¹ * ((-a : ZMod p) * u 0) := by rw [hbv]
      _ = (-a : ZMod p) * (u 0 * (b : ZMod p)⁻¹) := by ring
  set c : ℕ := b.natAbs
  set d : ℕ := a.natAbs
  set s' : ℝ := if 0 ≤ b then z 0 else -z 0
  set t' : ℝ := if 0 ≤ -a then z 1 else -z 1
  set both : Finset (ZMod p) := Finset.univ.filter (fun l : ZMod p =>
    ∀ i, ρ (z i + ((l * u i).val : ℝ) / (p : ℝ)) ≤ 1 / 20)
  have hcard_eq : both.card = ((Finset.range p).filter (fun m : ℕ =>
      rho (s' + (c : ℝ) * (m : ℝ) / (p : ℝ)) ≤ 1 / 20 ∧
      rho (t' + (d : ℝ) * (m : ℝ) / (p : ℝ)) ≤ 1 / 20)).card := by
    refine Finset.card_bij (fun l _ => (l * U).val) ?_ ?_ ?_
    · intro l hl
      obtain ⟨_, hall⟩ := Finset.mem_filter.mp hl
      have h1 := hall 0
      have h2 := hall 1
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_, ?_⟩
      · have hlu : l * u 0 = (l * U) * (b : ZMod p) := by rw [hu0_eq]; ring
        have hr1 : rho (z 0 + ((l * u 0).val : ℝ) / (p : ℝ)) ≤ 1 / 20 := h1
        rw [hlu, rho_zmod_int_mul] at hr1
        exact hr1
      · have hlv : l * u 1 = (l * U) * ((-a : ℤ) : ZMod p) := by rw [hu1_eq]; push_cast; ring
        have hr2 : rho (z 1 + ((l * u 1).val : ℝ) / (p : ℝ)) ≤ 1 / 20 := h2
        rw [hlv, rho_zmod_int_mul] at hr2
        simpa [d, t', Int.natAbs_neg] using hr2
    · intro l1 _ l2 _ heq
      have h1 : l1 * U = l2 * U := ZMod.val_injective p heq
      exact mul_right_cancel₀ hU_ne h1
    · intro m hm
      obtain ⟨hmr, h1, h2⟩ := Finset.mem_filter.mp hm
      set l : ZMod p := (m : ZMod p) * U⁻¹
      have hlU : l * U = (m : ZMod p) := by dsimp [l]; field_simp [hU_ne]
      have hlU_val : (l * U).val = m := by
        rw [hlU, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hmr)]
      refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩, hlU_val⟩
      intro i
      fin_cases i
      · have hlu : l * u 0 = (l * U) * (b : ZMod p) := by rw [hu0_eq]; ring
        change rho (z 0 + ((l * u 0).val : ℝ) / (p : ℝ)) ≤ 1 / 20
        rw [hlu, rho_zmod_int_mul, hlU_val]
        exact h1
      · have hlv : l * u 1 = (l * U) * ((-a : ℤ) : ZMod p) := by rw [hu1_eq]; push_cast; ring
        change rho (z 1 + ((l * u 1).val : ℝ) / (p : ℝ)) ≤ 1 / 20
        rw [hlv, rho_zmod_int_mul, hlU_val]
        simpa [d, t', Int.natAbs_neg] using h2
  have hsq : 362 < c ^ 2 + d ^ 2 := by
    by_contra hle
    have hle_z : (∑ i : Fin 2, (![a, b] i) ^ 2) ≤ (362 : ℤ) := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have ha2 : a ^ 2 = ((d : ℤ) ^ 2) := by
        dsimp [d]; rw [← Int.natAbs_sq]
      have hb2 : b ^ 2 = ((c : ℤ) ^ 2) := by
        dsimp [c]; rw [← Int.natAbs_sq]
      rw [ha2, hb2]
      have : c ^ 2 + d ^ 2 ≤ 362 := by omega
      have : ((c ^ 2 + d ^ 2 : ℕ) : ℤ) ≤ 362 := by exact_mod_cast this
      push_cast at this
      linarith
    have hdot : (∑ i : Fin 2, ((![a, b] i : ℤ) : ZMod p) * u i) = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hrel
    exact ha_ne (hno ![a, b] hle_z hdot 0)
  have hc_pos : 0 < c := Int.natAbs_pos.mpr hb_ne
  have hd_pos : 0 < d := Int.natAbs_pos.mpr ha_ne
  have hsqrt_ge : (Nat.sqrt p : ℝ) ≤ Real.sqrt (p : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have : (Nat.sqrt p : ℝ) ^ 2 = ((Nat.sqrt p * Nat.sqrt p : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    exact_mod_cast hM_le
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp_pos)
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast (by omega : 1 ≤ p)
  have hc_real : (c : ℝ) ≤ Real.sqrt (p : ℝ) := le_trans (by exact_mod_cast hb_le) hsqrt_ge
  have hd_real : (d : ℝ) ≤ Real.sqrt (p : ℝ) := le_trans (by exact_mod_cast ha_le) hsqrt_ge
  have hp_pos_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hsq_sqrt : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hp_pos_real)
  have herr : ((c : ℝ) + (d : ℝ) + 1) / (p : ℝ) ≤ 4 / Real.sqrt (p : ℝ) := by
    rw [div_le_div_iff₀ hp_pos_real hsqrt_pos]
    nlinarith [hsq_sqrt, hc_real, hd_real, h1_le_sqrt, hsqrt_pos]
  have hfinish : ∀ K : ℕ, 0 < K → p ≤ K * (both.card + c + d + 1) →
      (1 : ℝ) / (K : ℝ) - 4 / Real.sqrt (p : ℝ) ≤ mass := by
    intro K hKpos hp_bound
    have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
    have hp_real_bound : (p : ℝ) ≤ (K : ℝ) * ((both.card : ℝ) + (c : ℝ) + (d : ℝ) + 1) := by
      exact_mod_cast hp_bound
    have hmain : (1 : ℝ) / (K : ℝ) ≤
        (both.card : ℝ) / (p : ℝ) + ((c : ℝ) + (d : ℝ) + 1) / (p : ℝ) := by
      have h1 : (1 : ℝ) / (K : ℝ) * (p : ℝ) ≤ (both.card : ℝ) + ((c : ℝ) + (d : ℝ) + 1) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hKr]
        linarith
      rw [← add_div, le_div_iff₀ hp_pos_real]
      exact h1
    change (1 : ℝ) / (K : ℝ) - 4 / Real.sqrt (p : ℝ) ≤ (both.card : ℝ) / (p : ℝ)
    linarith
  constructor
  · have hb145 : p ≤ 145 * (both.card + c + d + 1) := by
      rw [hcard_eq]
      exact discrete_grid_lower_bound_gen p c d 145 hp_pos hc_pos hd_pos hcop.symm hsq
        (Or.inl rfl) s' t'
    simpa using hfinish 145 (by decide) hb145
  · intro hnotexc
    have hne29 : ¬ ((c = 1 ∧ d = 29) ∨ (c = 29 ∧ d = 1)) := by
      intro h29
      exact hnotexc (exceptional_of_ratio29 a b (u 0) (u 1) hrel h29)
    have hb140 : p ≤ 140 * (both.card + c + d + 1) := by
      rw [hcard_eq]
      exact discrete_grid_lower_bound_gen p c d 140 hp_pos hc_pos hd_pos hcop.symm hsq
        (Or.inr ⟨rfl, hne29⟩) s' t'
    simpa using hfinish 140 (by decide) hb140
