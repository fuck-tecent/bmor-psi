import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Rosser.PackedMS
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.ChenRay.Rosser.GroupBound

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Rosser.PackedMSData (e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Rosser.Packed

open ChenRay.Pack ChenRay.Support Finset Real

def msingleOk (n s : ℕ) (d : StepData) (mn md cn cd : ℕ) : Bool :=
  decide (0 < md) && decide (0 < cd) && decide (2 ≤ d.N) && decide (n ≤ thr d.j true d.N) &&
  decide (n ≤ thr d.j false d.N) && decide (2 ^ s * cn ≤ d.IP * cd) &&
  decide (2 ^ s ≤ Eg d 0) && decide (2 ^ s * mn ≤ Eg d 1 * md)

theorem msdom_single (n s : ℕ) (d : StepData) (mn md cn cd : ℕ) (α : ℝ)
    (hd : msingleOk n s d mn md cn cd = true) (u : ℝ) (hu : 0 ≤ u)
    (hm : u * exp (-α * d.j) ≤ (mn : ℝ) / md) (hc : u ≤ (cn : ℝ) / cd) :
    MSDom n s d (MstepsDetS α d.j [u]) := by
  unfold msingleOk at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨hmd, hcd⟩, hN⟩, hnt⟩, hnf⟩, hIP⟩, hE0⟩, hE1⟩ := hd
  have hmdR : (0 : ℝ) < md := by exact_mod_cast hmd
  have hcdR : (0 : ℝ) < cd := by exact_mod_cast hcd
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have hus : ∀ v ∈ [u], 0 ≤ v := by simpa using hu
  refine ⟨fun T hT => ?_, ?_⟩
  · simp only [MstepsDetS]; exact mstepS_nonneg hu hT
  intro T hT ε k hk
  have hpass : pass d.j ε d.N k = false := by
    have hthr : ¬ thr d.j ε d.N ≤ k := by cases ε <;> omega
    by_contra h
    exact hthr ((pass_iff d.j d.N ε k).1 (Bool.eq_true_of_not_eq_false h))
  refine msteps_scaled_le d.j d.N hN [u] _ _ T hus hT (fun r _ => ?_) ?_ ε k hpass
  · simp only [List.map_cons, List.map_nil]
    refine (esym_single _ r).trans ?_
    have hEr : (0 : ℝ) ≤ (Eg d r : ℝ) / 2 ^ s := by positivity
    split_ifs with h0 h1
    · subst h0
      rw [le_div_iff₀ hs, one_mul]; exact_mod_cast hE0
    · subst h1
      have hR : ((2 ^ s * mn : ℕ) : ℝ) ≤ ((Eg d 1 * md : ℕ) : ℝ) := by exact_mod_cast hE1
      push_cast at hR
      refine hm.trans ?_
      rw [div_le_div_iff₀ hmdR hs]; linarith
    · exact hEr
  · have hR : ((2 ^ s * cn : ℕ) : ℝ) ≤ ((d.IP * cd : ℕ) : ℝ) := by exact_mod_cast hIP
    push_cast at hR
    simp only [lsum, add_zero]
    refine hc.trans ?_
    rw [div_le_div_iff₀ hcdR hs]; linarith

def initOk (n s qn qd : ℕ) (y : ℕ → ℕ) : Bool :=
  decide (2 ^ s ≤ y 0) && (List.range n).all fun k => decide (y k * qn ≤ y (k + 1) * qd)

theorem init_scaled (n s qn qd : ℕ) (y : ℕ → ℕ) (α : ℝ) (hd : initOk n s qn qd y = true)
    (hq : exp (-α) ≤ (qn : ℝ) / qd) (hqd : 0 < qd) :
    ∀ k ≤ n, exp (-α * k) ≤ (y k : ℝ) / 2 ^ s := by
  unfold initOk at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hd
  obtain ⟨h0, hk⟩ := hd
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have hqdR : (0 : ℝ) < qd := by exact_mod_cast hqd
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.cast_zero, mul_zero, exp_zero]
    rw [le_div_iff₀ hs, one_mul]; exact_mod_cast h0
  | succ k ih =>
    intro hkn
    have ih := ih (by omega)
    have hR : ((y k * qn : ℕ) : ℝ) ≤ ((y (k + 1) * qd : ℕ) : ℝ) := by exact_mod_cast hk k (by omega)
    push_cast at hR
    have e : exp (-α * ((k + 1 : ℕ) : ℝ)) = exp (-α * k) * exp (-α) := by
      rw [← exp_add]; push_cast; ring_nf
    rw [e]
    have hy0 : (0 : ℝ) ≤ y k := Nat.cast_nonneg _
    calc exp (-α * k) * exp (-α) ≤ ((y k : ℝ) / 2 ^ s) * ((qn : ℝ) / qd) :=
          mul_le_mul ih hq (exp_pos _).le (by positivity)
      _ = (y k * qn : ℝ) / (2 ^ s * qd) := by field_simp
      _ ≤ (y (k + 1) * qd : ℝ) / (2 ^ s * qd) := div_le_div_of_nonneg_right hR (by positivity)
      _ = (y (k + 1) : ℝ) / 2 ^ s := by field_simp

end ChenRay.Rosser.Packed
