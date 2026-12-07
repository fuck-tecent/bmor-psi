import Conjectures.Erdos.P776.Base

/-
Erdos Problem 776 (Threshold for r-fold antichains with n-3 distinct set sizes)
Adapted from lefttosolve2/open-math-agents (commit 7971efbe87a31156644158706d42d8b286ac02ff,
file proofs/erdos-776.lean), Copyright 2026 The Left to Solve Contributors,
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Split into modular files and adapted for v4.36.0 and Conjectures.Erdos.P776.
-/

/-!
# The symbolic diagonal-shell obstruction

This file formalizes the non-computational transfer argument from Section 16
of `UNIFORM_THEOREM.md`.  It first extracts a ground-independent consequence
of L4 and then transports the upper part of the long constant-profile
recurrence through a diagonal binomial shell.
-/

namespace Erdos776.Uniform

open Erdos776.KruskalKatona
open Erdos776.L4

/-- The ground-independent version of the canonical L4 recurrence. -/
def canonicalL4Chain (r : ℕ) : ℕ → ℕ :=
  l4ProfileChain canonicalShadow r

/-- The finite L4 recurrence is pointwise bounded by the canonical recurrence. -/
theorem l4ProfileChain_le_canonicalL4Chain (r : ℕ) :
    ∀ i, 2 ≤ i → i ≤ r + 1 →
      l4ProfileChain (l4Shadow r) r i ≤ canonicalL4Chain r i := by
  intro i hi hir
  let d := l4ProfileChain (l4Shadow r) r
  let c := canonicalL4Chain r
  have hd : IsL4Chain (l4Shadow r) r d :=
    isL4Chain_l4ProfileChain (l4Shadow r) r
  have hc : IsL4Chain canonicalShadow r c :=
    isL4Chain_l4ProfileChain canonicalShadow r
  change d i ≤ c i
  apply Erdos776.decreasingInduction'
      (P := fun k => d k ≤ c k) (m := i) (n := r + 1) ?_ hir
  · rw [hd.1, hc.1]
  · intro k hkr hik ih
    have hk2 : 2 ≤ k := hi.trans hik
    have hkle : k ≤ r := by omega
    rw [hd.2 k hk2 hkle, hc.2 k hk2 hkle]
    apply Nat.add_le_add_left
    exact (kkShadow_le_canonicalShadow (r + 4) (k + 1)
      (d (k + 1)) (by omega)).trans
        (canonicalShadow_mono (k + 1) (by omega) ih)

/-- L4 forces the bottom of its canonical numerical recurrence over capacity. -/
theorem canonicalL4Chain_bottom_gt (r : ℕ) (hr : 29 ≤ r) :
    (r + 4).choose 2 < canonicalL4Chain r 2 := by
  by_contra h
  have hcap : canonicalL4Chain r 2 ≤ (r + 4).choose 2 := by omega
  apply l4_no_recurrence r hr
  refine ⟨l4ProfileChain (l4Shadow r) r,
    isL4Chain_l4ProfileChain (l4Shadow r) r, ?_⟩
  exact (l4ProfileChain_le_canonicalL4Chain r 2 le_rfl (by omega)).trans hcap

/-- The upper residual recurrence after removing the diagonal shell. -/
def IsUpperCoreRecurrence (r : ℕ) (x : ℕ → ℕ) : Prop :=
  x (r + 3) = 0 ∧
    (∀ b, 3 ≤ b → b ≤ r + 2 →
      x b = r + canonicalShadow (b + 1) (x (b + 1))) ∧
    ∀ b, 4 ≤ b → b ≤ r + 2 → x b < (r + 4).choose b

/-- The canonical recurrence for the upper core on levels `3,...,r+2`. -/
def upperCoreChain (r : ℕ) : ℕ → ℕ :=
  profileChain (fun _ => r) (r + 2)

@[simp] theorem upperCoreChain_above_top (r : ℕ) :
    upperCoreChain r (r + 3) = 0 := by
  exact profileChain_top (fun _ => r) (r + 2)

theorem upperCoreChain_step (r b : ℕ) (hb : b ≤ r + 2) :
    upperCoreChain r b =
      r + canonicalShadow (b + 1) (upperCoreChain r (b + 1)) := by
  exact profileChain_step (fun _ => r) hb

/-- The computational upper-core input only needs to provide strict fit. -/
theorem upperCoreChain_isUpperCoreRecurrence (r : ℕ)
    (hstrict : ∀ b, 4 ≤ b → b ≤ r + 2 →
      upperCoreChain r b < (r + 4).choose b) :
    IsUpperCoreRecurrence r (upperCoreChain r) := by
  exact ⟨upperCoreChain_above_top r,
    (fun b _ hb => upperCoreChain_step r b hb), hstrict⟩

/--
Non-strict upper-core capacity, together with a carry smaller than the
positive prescribed load, implies the strict no-carry inequalities (16.0).
-/
theorem upperCoreChain_strict_of_fit
    (r : ℕ) (hr : 2 ≤ r) {e : ℕ}
    (hfit : ∀ b, 4 ≤ b → b ≤ r + 2 →
      upperCoreChain r b ≤ (r + 4).choose b)
    (hexcess : upperCoreChain r 3 = (r + 4).choose 3 + e)
    (her : e < r) :
    ∀ b, 4 ≤ b → b ≤ r + 2 →
      upperCoreChain r b < (r + 4).choose b := by
  intro b hb4 hbr
  have hle := hfit b hb4 hbr
  apply lt_of_le_of_ne hle
  intro heq'
  have heq : upperCoreChain r b = (r + 4).choose b :=
    heq'
  have hshadow : canonicalShadow b ((r + 4).choose b) =
      (r + 4).choose (b - 1) :=
    canonicalShadow_choose (by omega) (by omega)
  by_cases hb : b = 4
  · subst b
    have hstep := upperCoreChain_step r 3 (by omega)
    rw [heq, hshadow] at hstep
    simp only [show 4 - 1 = 3 by omega] at hstep
    omega
  · have hb5 : 5 ≤ b := by omega
    have hstep := upperCoreChain_step r (b - 1) (by omega)
    rw [show b - 1 + 1 = b by omega, heq, hshadow] at hstep
    have hfitLower := hfit (b - 1) (by omega) (by omega)
    omega

/-- The full constant-profile recurrence, with `r` sets on each occupied level. -/
def fullProfileChain (r : ℕ) : ℕ → ℕ :=
  profileChain (fun _ => r) (2 * r + 3)

@[simp] theorem fullProfileChain_above_top (r : ℕ) :
    fullProfileChain r (2 * r + 4) = 0 := by
  simp [fullProfileChain, show 2 * r + 4 = (2 * r + 3) + 1 by omega]

@[simp] theorem fullProfileChain_top (r : ℕ) :
    fullProfileChain r (2 * r + 3) = r := by
  rw [fullProfileChain, profileChain_step (fun _ => r) (by omega)]
  simp

theorem fullProfileChain_step (r i : ℕ) (hi : i ≤ 2 * r + 3) :
    fullProfileChain r i =
      r + canonicalShadow (i + 1) (fullProfileChain r (i + 1)) := by
  exact profileChain_step (fun _ => r) hi

/--
The upper-shell formula (16.2a): while the residual remains strictly below
the next shell, the full recurrence is the diagonal shell plus that residual.
-/
theorem fullProfileChain_diagonal_transfer
    {r : ℕ} {x : ℕ → ℕ} (hx : IsUpperCoreRecurrence r x) :
    ∀ b, 3 ≤ b → b ≤ r + 3 →
      fullProfileChain r (b + r) =
        (2 * r + 4).choose (b + r) - (r + 4).choose b + x b := by
  intro b hb hbr
  apply Erdos776.decreasingInduction'
      (P := fun k => fullProfileChain r (k + r) =
        (2 * r + 4).choose (k + r) - (r + 4).choose k + x k)
      (m := b) (n := r + 3) ?_ hbr
  · rw [show r + 3 + r = 2 * r + 3 by omega,
      fullProfileChain_top, hx.1]
    have hB : (2 * r + 4).choose (2 * r + 3) = 2 * r + 4 := by
      simpa only [show 2 * r + 4 = (2 * r + 3) + 1 by omega] using
        Nat.choose_succ_self_right (2 * r + 3)
    have hA : (r + 4).choose (r + 3) = r + 4 := by
      simpa only [show r + 4 = (r + 3) + 1 by omega] using
        Nat.choose_succ_self_right (r + 3)
    rw [hB, hA]
    omega
  · intro k hkr hbk ih
    have hk3 : 3 ≤ k := hb.trans hbk
    have hkupper : k ≤ r + 2 := by omega
    have hres : x (k + 1) < (r + 4).choose (k + 1) := by
      by_cases htop : k + 1 = r + 3
      · rw [htop, hx.1]
        have : 0 < (r + 4).choose (r + 3) := by
          rw [show r + 4 = (r + 3) + 1 by omega,
            Nat.choose_succ_self_right]
          omega
        exact this
      · exact hx.2.2 (k + 1) (by omega) (by omega)
    have htransfer := canonicalShadow_diagonal_transfer
      (A := r + 4) (b := k + 1) (t := r) (x := x (k + 1))
      (by omega) (by omega) hres
    have htransfer' :
        canonicalShadow (k + r + 1)
            ((2 * r + 4).choose (k + r + 1) -
              (r + 4).choose (k + 1) + x (k + 1)) =
          (2 * r + 4).choose (k + r) - (r + 4).choose k +
            canonicalShadow (k + 1) (x (k + 1)) := by
      simpa only [show k + 1 + r = k + r + 1 by omega,
        show r + 4 + r = 2 * r + 4 by omega,
        show k + 1 + r - 1 = k + r by omega,
        show k + r + 1 - 1 = k + r by omega,
        show k + 1 - 1 = k by omega] using htransfer
    have ih' : fullProfileChain r (k + r + 1) =
        (2 * r + 4).choose (k + r + 1) -
          (r + 4).choose (k + 1) + x (k + 1) := by
      simpa only [show k + 1 + r = k + r + 1 by omega] using ih
    rw [fullProfileChain_step r (k + r) (by omega), ih', htransfer']
    rw [hx.2.1 k hk3 hkupper]
    omega

/-- A positive core excess at level three becomes a residual above the shell. -/
theorem fullProfileChain_level_r_add_three
    {r e : ℕ} {x : ℕ → ℕ} (hx : IsUpperCoreRecurrence r x)
    (hx3 : x 3 = (r + 4).choose 3 + e) :
    fullProfileChain r (r + 3) =
      (2 * r + 4).choose (r + 3) + e := by
  have hformula := fullProfileChain_diagonal_transfer hx 3 (by omega) (by omega)
  have hmono : (r + 4).choose 3 ≤
      (2 * r + 4).choose (r + 3) := by
    simpa only [show r + 4 + r = 2 * r + 4 by omega,
      show 3 + r = r + 3 by omega] using
        choose_diagonal_mono (r + 4) 3 r
  rw [show 3 + r = r + 3 by omega, hx3] at hformula
  omega

/-- The residual recurrence (16.3), indexed by distance below its top. -/
def residualDescending (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 =>
      r + canonicalShadow (r + 2 - d) (residualDescending r d)

/-- The same residual recurrence indexed by set-size level. -/
def residualChain (r i : ℕ) : ℕ :=
  residualDescending r (r + 3 - i)

@[simp] theorem residualChain_top (r : ℕ) :
    residualChain r (r + 3) = 1 := by
  simp [residualChain, residualDescending]

theorem residualChain_step (r i : ℕ) (hi : 3 ≤ i) (hir : i ≤ r + 2) :
    residualChain r i =
      r + canonicalShadow i (residualChain r (i + 1)) := by
  have hdist : r + 3 - i = (r + 2 - i) + 1 := by omega
  have hlevel : r + 2 - (r + 2 - i) = i := by omega
  have hnext : r + 3 - (i + 1) = r + 2 - i := by omega
  rw [residualChain, hdist, residualDescending, hlevel]
  rw [residualChain, hnext]

theorem residualChain_next_to_top (r : ℕ) (hr : 1 ≤ r) :
    residualChain r (r + 2) = 2 * r + 2 := by
  rw [residualChain_step r (r + 2) (by omega) (by omega),
    residualChain_top, canonicalShadow_one (r + 2) (by omega)]
  omega

/-- The residual recurrence dominates the canonical L4 recurrence one level over. -/
theorem canonicalL4Chain_le_residualChain (r : ℕ) (hr : 1 ≤ r) :
    ∀ i, 2 ≤ i → i ≤ r + 1 →
      canonicalL4Chain r i ≤ residualChain r (i + 1) := by
  intro i hi hir
  have hc : IsL4Chain canonicalShadow r (canonicalL4Chain r) :=
    isL4Chain_l4ProfileChain canonicalShadow r
  apply Erdos776.decreasingInduction'
      (P := fun k => canonicalL4Chain r k ≤ residualChain r (k + 1))
      (m := i) (n := r + 1) ?_ hir
  · rw [hc.1, residualChain_next_to_top r hr]
    omega
  · intro k hkr hik ih
    have hk2 : 2 ≤ k := hi.trans hik
    have hkle : k ≤ r := by omega
    rw [hc.2 k hk2 hkle,
      residualChain_step r (k + 1) (by omega) (by omega)]
    exact Nat.add_le_add_left
      (canonicalShadow_mono (k + 1) (by omega) ih) r

/-- The bottom residual exceeds the two-level capacity inherited from L4. -/
theorem residualChain_three_gt (r : ℕ) (hr : 29 ≤ r) :
    (r + 4).choose 2 < residualChain r 3 := by
  exact (canonicalL4Chain_bottom_gt r hr).trans_le
    (canonicalL4Chain_le_residualChain r (by omega) 2 le_rfl (by omega))

/--
The full constant-profile recurrence exceeds a level of `Fin (2*r+5)`.
The hypotheses on `x` are precisely the non-computational interface to the
upper-core calculation: strict fit above level three and a positive excess at
level three.
-/
theorem fullProfileChain_overflows
    (r : ℕ) (hr : 29 ≤ r) {x : ℕ → ℕ} {e : ℕ}
    (hx : IsUpperCoreRecurrence r x)
    (hx3 : x 3 = (r + 4).choose 3 + e) (he : 1 ≤ e) :
    ∃ i, 2 ≤ i ∧ i ≤ 2 * r + 3 ∧
      (2 * r + 5).choose i < fullProfileChain r i := by
  by_contra hnot
  have hcap : ∀ i, 2 ≤ i → i ≤ 2 * r + 3 →
      fullProfileChain r i ≤ (2 * r + 5).choose i := by
    intro i hi hii
    by_contra hfail
    apply hnot
    exact ⟨i, hi, hii, by omega⟩
  have hstart : (2 * r + 4).choose (r + 3) + residualChain r (r + 3) ≤
      fullProfileChain r (r + 3) := by
    rw [residualChain_top,
      fullProfileChain_level_r_add_three hx hx3]
    omega
  have noCarry : ∀ k, 3 ≤ k → k ≤ r + 3 →
      (2 * r + 4).choose k + residualChain r k ≤ fullProfileChain r k →
      residualChain r k < (2 * r + 4).choose (k - 1) := by
    intro k hk3 hkr hlower
    by_contra hnotlt
    have hreslarge : (2 * r + 4).choose (k - 1) ≤
        residualChain r k := by omega
    have hp : (2 * r + 5).choose k =
        (2 * r + 4).choose (k - 1) + (2 * r + 4).choose k := by
      simpa only [Nat.succ_eq_add_one,
        show 2 * r + 4 + 1 = 2 * r + 5 by omega,
        show k - 1 + 1 = k by omega] using
          Nat.choose_succ_succ (2 * r + 4) (k - 1)
    have hfull : (2 * r + 5).choose k ≤ fullProfileChain r k := by
      rw [hp]
      omega
    have heq : fullProfileChain r k = (2 * r + 5).choose k := by
      exact Nat.le_antisymm (hcap k (by omega) (by omega)) hfull
    have hstep := fullProfileChain_step r (k - 1) (by omega)
    have hshadow : canonicalShadow k ((2 * r + 5).choose k) =
        (2 * r + 5).choose (k - 1) := by
      exact canonicalShadow_choose (by omega) (by omega)
    rw [show k - 1 + 1 = k by omega, heq, hshadow] at hstep
    have hcapLower := hcap (k - 1) (by omega) (by omega)
    omega
  have hlower3 : (2 * r + 4).choose 3 + residualChain r 3 ≤
      fullProfileChain r 3 := by
    refine Erdos776.decreasingInduction'
        (P := fun k => (2 * r + 4).choose k + residualChain r k ≤
          fullProfileChain r k)
        (m := 3) (n := r + 3) ?_ (by omega) hstart
    intro k hkr hk3 ih
    have hkupper : k ≤ r + 2 := by omega
    have hnc := noCarry (k + 1) (by omega) (by omega) ih
    have hmono := canonicalShadow_mono (k + 1) (by omega) ih
    have hshell := canonicalShadow_add_shell
      (B := 2 * r + 4) (k := k + 1) (x := residualChain r (k + 1))
      (by omega) (by omega) hnc
    have hstep := fullProfileChain_step r k (by omega)
    have hresstep := residualChain_step r k hk3 hkupper
    rw [hstep]
    calc
      (2 * r + 4).choose k + residualChain r k =
          r + ((2 * r + 4).choose k +
            canonicalShadow k (residualChain r (k + 1))) := by
              rw [hresstep]
              omega
      _ = r + canonicalShadow (k + 1)
          ((2 * r + 4).choose (k + 1) + residualChain r (k + 1)) := by
            rw [hshell]
            simp only [show k + 1 - 1 = k by omega]
      _ ≤ r + canonicalShadow (k + 1) (fullProfileChain r (k + 1)) :=
        Nat.add_le_add_left hmono r
  have hnc3 := noCarry 3 (by omega) (by omega) hlower3
  have hmono3 := canonicalShadow_mono 3 (by omega) hlower3
  have hshell3 := canonicalShadow_add_shell
    (B := 2 * r + 4) (k := 3) (x := residualChain r 3)
    (by omega) (by omega) hnc3
  have hspecial : canonicalShadow 2 ((r + 4).choose 2 + 1) = r + 5 := by
    have hs := canonicalShadow_add_shell
      (B := r + 4) (k := 2) (x := 1) (by omega) (by omega)
        (by simp [Nat.choose_one_right])
    simpa [Nat.choose_one_right, canonicalShadow_one] using hs
  have hresLower : (r + 4).choose 2 + 1 ≤ residualChain r 3 := by
    have := residualChain_three_gt r hr
    omega
  have hshadowLower : r + 5 ≤ canonicalShadow 2 (residualChain r 3) := by
    have hm := canonicalShadow_mono 2 (by omega) hresLower
    rw [hspecial] at hm
    exact hm
  have hM2 : r + (2 * r + 4).choose 2 + (r + 5) ≤
      fullProfileChain r 2 := by
    rw [fullProfileChain_step r 2 (by omega)]
    calc
      r + (2 * r + 4).choose 2 + (r + 5) ≤
          r + ((2 * r + 4).choose 2 +
            canonicalShadow 2 (residualChain r 3)) := by omega
      _ = r + canonicalShadow 3
          ((2 * r + 4).choose 3 + residualChain r 3) := by
            rw [hshell3]
      _ ≤ r + canonicalShadow 3 (fullProfileChain r 3) :=
        Nat.add_le_add_left hmono3 r
  have hp2 : (2 * r + 5).choose 2 =
      (2 * r + 4).choose 1 + (2 * r + 4).choose 2 := by
    simpa only [Nat.succ_eq_add_one,
      show 2 * r + 4 + 1 = 2 * r + 5 by omega] using
        Nat.choose_succ_succ (2 * r + 4) 1
  have hcap2 := hcap 2 le_rfl (by omega)
  rw [hp2, Nat.choose_one_right] at hcap2
  omega

/--
Semantic endpoint: under the upper-core interface, no antichain on
`2*r+5` points can carry `r` members on every level `2,...,2*r+3`.
-/
theorem full_multiplicity_profile_infeasible
    (r : ℕ) (hr : 29 ≤ r) {x : ℕ → ℕ} {e : ℕ}
    (hx : IsUpperCoreRecurrence r x)
    (hx3 : x 3 = (r + 4).choose 3 + e) (he : 1 ≤ e) :
    ¬ ∃ F : Erdos776.Antichain.Family (Fin (2 * r + 5)),
      Erdos776.Antichain.IsSperner F ∧
        ∀ i, 2 ≤ i → i ≤ 2 * r + 3 →
          r ≤ (Erdos776.Antichain.level F i).card := by
  rintro ⟨F, hanti, hprofile⟩
  have hrec := profileChain_isProfileRecurrence_of_antichain
    (n := 2 * r + 5) (lo := 2) (hi := 2 * r + 3)
    (f := fun _ => r) (F := F) hanti hprofile
  obtain ⟨i, hi2, hii, hover⟩ :=
    fullProfileChain_overflows r hr hx hx3 he
  have hcap := hrec.2.2 i hi2 (by omega)
  change fullProfileChain r i ≤ (2 * r + 5).choose i at hcap
  omega

/--
The same semantic endpoint stated directly with the two facts supplied by the
upper-core computation in the research package.
-/
theorem upperCore_full_multiplicity_profile_infeasible
    (r : ℕ) (hr : 29 ≤ r) {e : ℕ}
    (hstrict : ∀ b, 4 ≤ b → b ≤ r + 2 →
      upperCoreChain r b < (r + 4).choose b)
    (hexcess : upperCoreChain r 3 = (r + 4).choose 3 + e)
    (he : 1 ≤ e) :
    ¬ ∃ F : Erdos776.Antichain.Family (Fin (2 * r + 5)),
      Erdos776.Antichain.IsSperner F ∧
        ∀ i, 2 ≤ i → i ≤ 2 * r + 3 →
          r ≤ (Erdos776.Antichain.level F i).card := by
  exact full_multiplicity_profile_infeasible r hr
    (upperCoreChain_isUpperCoreRecurrence r hstrict) hexcess he

/--
Certificate-facing form: ordinary upper-core feasibility and the manuscript's
bound `1 ≤ e ≤ 6` supply every hypothesis of the symbolic obstruction.
-/
theorem upperCore_fit_full_multiplicity_profile_infeasible
    (r : ℕ) (hr : 29 ≤ r) {e : ℕ}
    (hfit : ∀ b, 4 ≤ b → b ≤ r + 2 →
      upperCoreChain r b ≤ (r + 4).choose b)
    (hexcess : upperCoreChain r 3 = (r + 4).choose 3 + e)
    (heLower : 1 ≤ e) (heUpper : e ≤ 6) :
    ¬ ∃ F : Erdos776.Antichain.Family (Fin (2 * r + 5)),
      Erdos776.Antichain.IsSperner F ∧
        ∀ i, 2 ≤ i → i ≤ 2 * r + 3 →
          r ≤ (Erdos776.Antichain.level F i).card := by
  apply upperCore_full_multiplicity_profile_infeasible r hr
      (e := e) ?_ hexcess heLower
  exact upperCoreChain_strict_of_fit r (by omega) hfit hexcess (by omega)

end Erdos776.Uniform


/-!
# Conditional assembly of the uniform threshold profile

This file connects the symbolic obstruction and construction layers.  The
remaining mathematical inputs are represented as ordinary propositions, not
axioms: upper-core recurrence data for the obstruction and one suitable free
core for the construction.
-/

namespace Erdos776.Uniform

open Erdos776.Antichain
open Erdos776.KruskalKatona

/-- An antichain with multiplicity at least `r` on every middle level. -/
def FullMiddleProfileExists (n r : ℕ) : Prop :=
  ∃ F : Family (Fin n),
    IsSperner F ∧ HasMultiplicities F r 2 (n - 2)

/--
The exact core interface needed by persistent padding and `coreToFull`.
The core lives on `r+5` points, reaches level `r+2`, and carries at least `r`
free sets of size `r+1`.
-/
def HasSuitableFreeCore (r : ℕ) : Prop :=
  ∃ C D : Family (Fin (r + 5)),
    IsSperner C ∧
      HasMultiplicities C r 2 (r + 2) ∧
      (D : Set (Finset (Fin (r + 5)))).Sized (r + 1) ∧
      r ≤ D.card ∧
      IsFreeFamily C D

/-- The two upper-core facts supplied by Sections 13--14. -/
def HasUpperCoreData (r : ℕ) : Prop :=
  ∃ e : ℕ,
    (∀ b, 4 ≤ b → b ≤ r + 2 →
      upperCoreChain r b ≤ (r + 4).choose b) ∧
    upperCoreChain r 3 = (r + 4).choose 3 + e ∧
    1 ≤ e ∧ e ≤ 6

/-- The obstruction/construction threshold statement for full middle profiles. -/
def FullMiddleProfileThreshold (r : ℕ) : Prop :=
  (¬ FullMiddleProfileExists (2 * r + 5) r) ∧
    ∀ n, 2 * r + 6 ≤ n → FullMiddleProfileExists n r

/-- Generic full-profile threshold event, with an arbitrary last failing size. -/
def FullMiddleProfileThresholdAt (r N : ℕ) : Prop :=
  (¬ FullMiddleProfileExists N r) ∧
    ∀ n, N < n → FullMiddleProfileExists n r

theorem fullMiddleProfileThreshold_iff_at (r : ℕ) :
    FullMiddleProfileThreshold r ↔
      FullMiddleProfileThresholdAt r (2 * r + 5) := by
  simp only [FullMiddleProfileThreshold, FullMiddleProfileThresholdAt]
  constructor <;> rintro ⟨hfail, hsuccess⟩ <;>
    exact ⟨hfail, fun n hn => hsuccess n (by omega)⟩

/-- Any exact overflow of the prescribed-profile recurrence is an obstruction. -/
theorem not_fullMiddleProfileExists_of_chain_overflow
    {n r i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n - 2)
    (hoverflow : n.choose i < profileChain (fun _ => r) (n - 2) i) :
    ¬ FullMiddleProfileExists n r := by
  rintro ⟨F, hanti, hprofile⟩
  have hrec := profileChain_isProfileRecurrence_of_antichain
    (n := n) (lo := 2) (hi := n - 2) (f := fun _ => r)
    (F := F) hanti hprofile
  have hcap := hrec.2.2 i hi2 (by omega)
  exact (Nat.not_lt_of_ge hcap) hoverflow

/-- Every natural offset is an even number plus a zero-or-one remainder. -/
theorem exists_two_step_decomposition {base n : ℕ} (hbase : base ≤ n) :
    ∃ t ε : ℕ, ε < 2 ∧ n = base + 2 * t + ε :=
  ⟨(n - base) / 2, (n - base) - 2 * ((n - base) / 2), by omega, by omega⟩

/-- A suitable free core produces the full middle profile at every later size. -/
theorem fullMiddleProfileExists_of_suitableFreeCore
    {r n : ℕ} (hcore : HasSuitableFreeCore r)
    (hn : 2 * r + 6 ≤ n) :
    FullMiddleProfileExists n r := by
  obtain ⟨C, D, hC, hlevels, hDsize, hDcard, hfree⟩ := hcore
  obtain ⟨t, ε, hε, hnform⟩ :=
    exists_two_step_decomposition (base := 2 * r + 6) hn
  have hspec := iteratedPaddingState_spec
    (r := r) (s := r + 2) (by omega) hC hlevels
    (by simpa only [show r + 2 - 1 = r + 1 by omega] using hDsize)
    hDcard hfree t
  let state := iteratedPaddingState C D t
  have hstateAnti : IsSperner state.family := by
    exact hspec.1
  have hstateLevels :
      HasMultiplicities state.family r 2 (r + 2 + t) := by
    exact hspec.2.1
  let G := CoreGround (IteratedGround (Fin (r + 5)) t) r (Fin ε)
  have hcard : Fintype.card G = n := by
    dsimp [G, CoreGround]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
      card_iteratedGround]
    omega
  have hneeded : HasMultiplicities state.family r 2
      (Fintype.card G / 2 - 1) := by
    intro i hi2 hii
    apply hstateLevels i hi2
    rw [hcard] at hii
    have hhalf : n / 2 - 1 ≤ r + 2 + t := by
      omega
    exact hii.trans hhalf
  have hfull := coreToFull_fin
    (α := IteratedGround (Fin (r + 5)) t) (γ := Fin ε) (r := r)
    (C := state.family) (by rw [hcard]; omega) hstateAnti hneeded
  have hcard' : Fintype.card
      (CoreGround (IteratedGround (Fin (r + 5)) t) r (Fin ε)) = n :=
    hcard
  let eFin : Fin (Fintype.card
      (CoreGround (IteratedGround (Fin (r + 5)) t) r (Fin ε))) ↪ Fin n :=
    Fin.castLEEmb hcard'.le
  let F : Family (Fin n) := mapFamily eFin (coreToFullFinFamily
      (α := IteratedGround (Fin (r + 5)) t) (γ := Fin ε) (r := r)
      state.family)
  refine ⟨F, isSperner_mapFamily hfull.1, ?_⟩
  intro i hi2 hin
  unfold HasMultiplicityAt
  simp only [F, card_level_mapFamily]
  exact hfull.2 i hi2 (by simpa only [hcard'] using hin)

/-- The Section 16 theorem expressed through `FullMiddleProfileExists`. -/
theorem not_fullMiddleProfileExists_of_upperCoreData
    (r : ℕ) (hr : 29 ≤ r) (hupper : HasUpperCoreData r) :
    ¬ FullMiddleProfileExists (2 * r + 5) r := by
  obtain ⟨e, hfit, hexcess, heLower, heUpper⟩ := hupper
  intro hfull
  apply upperCore_fit_full_multiplicity_profile_infeasible
    r hr hfit hexcess heLower heUpper
  obtain ⟨F, hanti, hlevels⟩ := hfull
  refine ⟨F, hanti, ?_⟩
  intro i hi2 hii
  exact hlevels i hi2 (by omega)

/--
Pure assembly: once obstruction and a suitable free core are available, all
indices, parity cases, padding stages, and ground-set transports compose.
-/
theorem fullMiddleProfileThreshold_of_components
    {r : ℕ}
    (hobstruction : ¬ FullMiddleProfileExists (2 * r + 5) r)
    (hcore : HasSuitableFreeCore r) :
    FullMiddleProfileThreshold r := by
  exact ⟨hobstruction,
    fun n hn => fullMiddleProfileExists_of_suitableFreeCore hcore hn⟩

/--
Conditional uniform assembly with exactly the two remaining major inputs:
upper-core data and a suitable free core.
-/
theorem uniform_profile_threshold_from_components
    (r : ℕ) (hr : 29 ≤ r)
    (hupper : HasUpperCoreData r)
    (hcore : HasSuitableFreeCore r) :
    FullMiddleProfileThreshold r := by
  exact fullMiddleProfileThreshold_of_components
    (not_fullMiddleProfileExists_of_upperCoreData r hr hupper) hcore

end Erdos776.Uniform


/-!
# The explicit free core from Section 15

The upper-core data first makes the complete constant core profile feasible
on `r+5` points.  We then identify its first `r` top-level colex members and
use them to certify an explicit family of `r` free `(r+1)`-sets.
-/

namespace Erdos776.Uniform

open Finset
open Erdos776.Antichain
open Erdos776.KruskalKatona

/-- The upper-core data makes the complete core recurrence fit on `r+5` points. -/
theorem upperCoreChain_is_core_recurrence
    (r : ℕ) (hr : 1 ≤ r) (hupper : HasUpperCoreData r) :
    IsProfileRecurrence (r + 5) 2 (r + 2) (fun _ => r)
      (upperCoreChain r) := by
  obtain ⟨e, hfit, hexcess, heLower, heUpper⟩ := hupper
  refine ⟨upperCoreChain_above_top r,
    (fun i _ hi => upperCoreChain_step r i hi), ?_⟩
  intro i hi2 hii
  by_cases htop : i = r + 3
  · subst i
    simp
  have hiCore : i ≤ r + 2 := by omega
  by_cases hi2eq : i = 2
  · subst i
    have hten : 10 ≤ (r + 4).choose 2 := by
      have hmono := Nat.choose_le_choose 2 (by omega : 5 ≤ r + 4)
      norm_num at hmono
      exact hmono
    have heLt : e < (r + 4).choose 2 := by omega
    have hshell := canonicalShadow_add_shell
      (B := r + 4) (k := 3) (x := e)
      (by omega) (by omega) heLt
    have hshell' : canonicalShadow 3 ((r + 4).choose 3 + e) =
        (r + 4).choose 2 + canonicalShadow 2 e := by
      simpa only [show 3 - 1 = 2 by omega] using hshell
    have hsix : canonicalShadow 2 6 = 4 := by
      rw [show 6 = (4 : ℕ).choose 2 by norm_num [Nat.choose],
        canonicalShadow_choose (by omega) (by omega)]
      norm_num [Nat.choose]
    have hshadowE : canonicalShadow 2 e ≤ 4 := by
      have hm := canonicalShadow_mono 2 (by omega) heUpper
      rw [hsix] at hm
      exact hm
    have hstep : upperCoreChain r 2 =
        r + ((r + 4).choose 2 + canonicalShadow 2 e) := by
      rw [upperCoreChain_step r 2 (by omega), hexcess, hshell']
    have hp : (r + 5).choose 2 =
        (r + 4).choose 1 + (r + 4).choose 2 := by
      simpa only [show r + 5 = r + 4 + 1 by omega] using
        Nat.choose_succ_succ (r + 4) 1
    calc
      upperCoreChain r 2 =
          r + ((r + 4).choose 2 + canonicalShadow 2 e) := hstep
      _ ≤ r + ((r + 4).choose 2 + 4) := by omega
      _ = (r + 5).choose 2 := by
        rw [hp, Nat.choose_one_right]
        omega
  by_cases hi3eq : i = 3
  · subst i
    have hsix : 6 ≤ (r + 4).choose 2 := by
      have hmono := Nat.choose_le_choose 2 (by omega : 4 ≤ r + 4)
      norm_num at hmono
      exact hmono
    have hp : (r + 5).choose 3 =
        (r + 4).choose 2 + (r + 4).choose 3 := by
      simpa only [show r + 5 = r + 4 + 1 by omega] using
        Nat.choose_succ_succ (r + 4) 2
    rw [hexcess, hp]
    omega
  exact (hfit i (by omega) hiCore).trans
    (Nat.choose_le_choose i (by omega : r + 4 ≤ r + 5))

/-- The natural-number representative of the `j`th top core member. -/
def coreTopNatural (r : ℕ) (j : Fin r) : Finset ℕ :=
  (range (r + 3)).erase (j.val + 3)

/-- The `j`th top core member `X \ {j+3}` on `Fin (r+5)`. -/
noncomputable def coreTopSet (r : ℕ) (j : Fin r) :
    Finset (Fin (r + 5)) :=
  finify (r + 5) (coreTopNatural r j)

/-- The proposed free set is obtained by deleting point zero once more. -/
noncomputable def explicitFreeSet (r : ℕ) (j : Fin r) :
    Finset (Fin (r + 5)) :=
  (coreTopSet r j).erase 0

/-- The family of all `r` explicit free sets. -/
noncomputable def explicitFreeFamily (r : ℕ) :
    Family (Fin (r + 5)) :=
  Finset.univ.image (explicitFreeSet r)

theorem coreTopNatural_bounded {r : ℕ} {j : Fin r} :
    ∀ x ∈ coreTopNatural r j, x < r + 5 := by
  intro x hx
  exact (mem_range.mp (mem_of_mem_erase hx)).trans (by omega)

@[simp] theorem card_coreTopSet (r : ℕ) (j : Fin r) :
    (coreTopSet r j).card = r + 2 := by
  rw [coreTopSet, card_finify coreTopNatural_bounded,
    coreTopNatural, card_erase_of_mem (mem_range.mpr (by omega)), card_range]
  omega

@[simp] theorem zero_mem_coreTopSet (r : ℕ) (j : Fin r) :
    (0 : Fin (r + 5)) ∈ coreTopSet r j := by
  simp [coreTopSet, coreTopNatural]

@[simp] theorem card_explicitFreeSet (r : ℕ) (j : Fin r) :
    (explicitFreeSet r j).card = r + 1 := by
  rw [explicitFreeSet, card_erase_of_mem (zero_mem_coreTopSet r j),
    card_coreTopSet]
  omega

theorem explicitFreeSet_subset_coreTopSet (r : ℕ) (j : Fin r) :
    explicitFreeSet r j ⊆ coreTopSet r j := by
  exact erase_subset _ _

theorem coreTopSet_not_subset_explicitFreeSet (r : ℕ) (j : Fin r) :
    ¬ coreTopSet r j ⊆ explicitFreeSet r j := by
  intro hsub
  exact (notMem_erase 0 (coreTopSet r j))
    (hsub (zero_mem_coreTopSet r j))

theorem explicitFreeSet_injective (r : ℕ) :
    Function.Injective (explicitFreeSet r) := by
  intro i j hij
  apply Fin.ext
  by_contra hval
  let p : Fin (r + 5) := ⟨i.val + 3, by omega⟩
  have hpi : p ∉ explicitFreeSet r i := by
    simp [p, explicitFreeSet, coreTopSet, coreTopNatural]
  have hpj : p ∈ explicitFreeSet r j := by
    simp [p, explicitFreeSet, coreTopSet, coreTopNatural]
    exact hval
  rw [hij] at hpi
  exact hpi hpj

@[simp] theorem card_explicitFreeFamily (r : ℕ) :
    (explicitFreeFamily r).card = r := by
  rw [explicitFreeFamily, card_image_of_injective _
    (explicitFreeSet_injective r)]
  simp

theorem explicitFreeFamily_sized (r : ℕ) :
    (explicitFreeFamily r : Set (Finset (Fin (r + 5)))).Sized (r + 1) := by
  intro d hd
  obtain ⟨j, -, rfl⟩ := mem_image.mp hd
  exact card_explicitFreeSet r j

/-- The top state of the complete core recurrence is exactly `r`. -/
@[simp] theorem upperCoreChain_at_top (r : ℕ) :
    upperCoreChain r (r + 2) = r := by
  rw [upperCoreChain_step r (r + 2) (by omega),
    upperCoreChain_above_top, canonicalShadow_zero]
  omega

theorem coreTopSet_mem_canonicalFamily (r : ℕ) (j : Fin r) :
    coreTopSet r j ∈ canonicalFamily (r + 5) (r + 2) r := by
  have hcanon : IsCanonical (r + 2) (diagonalDigits (r + 2) r) :=
    isCanonical_diagonalDigits (by omega)
  have hvalue : cascadeValue (r + 2) (diagonalDigits (r + 2) r) = r :=
    cascadeValue_diagonalDigits (by omega)
  have hdigits : canonicalDigits (r + 2) r = diagonalDigits (r + 2) r :=
    (canonicalDigits_unique hcanon hvalue).symm
  have hmem : coreTopNatural r j ∈
      cascadeFamily (r + 2) (diagonalDigits (r + 2) r) := by
    exact erase_range_mem_cascadeFamily_diagonalDigits
      (by omega) (by omega) (by omega)
  rw [canonicalFamily, hdigits, finifyFamily]
  exact mem_image.mpr ⟨coreTopNatural r j, hmem, rfl⟩

/-- The canonical constant-profile core used in Section 15. -/
noncomputable def canonicalCore (r : ℕ) : Family (Fin (r + 5)) :=
  profileFamily (r + 5) 2 (r + 2) (upperCoreChain r)

theorem coreTopSet_mem_canonicalCore (r : ℕ) (j : Fin r) :
    coreTopSet r j ∈ canonicalCore r := by
  apply mem_profileFamily.mpr
  refine ⟨r + 2, mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
  have htop := coreTopSet_mem_canonicalFamily r j
  have hempty : canonicalFamily (r + 5) (r + 3) 0 = ∅ := by
    apply card_eq_zero.mp
    exact card_canonicalFamily
      (n := r + 5) (k := r + 3) (m := 0)
      (by omega) (Nat.zero_le _)
  rw [selectedLayer, upperCoreChain_at_top,
    upperCoreChain_above_top, hempty]
  simpa using htop

/-- Any capacity proof for the core recurrence gives the required core profile. -/
theorem canonicalCore_spec_of_recurrence
    (r : ℕ)
    (hrec : IsProfileRecurrence (r + 5) 2 (r + 2) (fun _ => r)
      (upperCoreChain r)) :
    IsSperner (canonicalCore r) ∧
      HasMultiplicities (canonicalCore r) r 2 (r + 2) := by
  constructor
  · exact isSperner_profileFamily (by omega) hrec
  · intro i hi2 hir
    unfold HasMultiplicityAt
    rw [canonicalCore, level_profileFamily (by omega) hrec hi2 hir,
      card_selectedLayer (by omega) hrec hi2 hir]

/-- The canonical core is an antichain with exactly `r` members per level. -/
theorem canonicalCore_spec
    (r : ℕ) (hr : 1 ≤ r) (hupper : HasUpperCoreData r) :
    IsSperner (canonicalCore r) ∧
      HasMultiplicities (canonicalCore r) r 2 (r + 2) := by
  exact canonicalCore_spec_of_recurrence r
    (upperCoreChain_is_core_recurrence r hr hupper)

/-- Antichainness alone makes every displayed `D_j` free for the core. -/
theorem explicitFreeFamily_isFree_of_isSperner
    (r : ℕ) (hanti : IsSperner (canonicalCore r)) :
    IsFreeFamily (canonicalCore r) (explicitFreeFamily r) := by
  intro d hd
  obtain ⟨j, -, rfl⟩ := mem_image.mp hd
  intro c hc hcd
  have htop : coreTopSet r j ∈ canonicalCore r :=
    coreTopSet_mem_canonicalCore r j
  have hctop : c ⊆ coreTopSet r j :=
    hcd.trans (explicitFreeSet_subset_coreTopSet r j)
  have heq : c = coreTopSet r j := hanti.eq hc htop hctop
  apply coreTopSet_not_subset_explicitFreeSet r j
  simpa [heq] using hcd

/-- Every displayed set `D_j` is free for the entire canonical core. -/
theorem explicitFreeFamily_isFree
    (r : ℕ) (hr : 1 ≤ r) (hupper : HasUpperCoreData r) :
    IsFreeFamily (canonicalCore r) (explicitFreeFamily r) := by
  exact explicitFreeFamily_isFree_of_isSperner r
    (canonicalCore_spec r hr hupper).1

/-- Any feasible canonical core recurrence carries the explicit free family. -/
theorem hasSuitableFreeCore_of_recurrence
    (r : ℕ)
    (hrec : IsProfileRecurrence (r + 5) 2 (r + 2) (fun _ => r)
      (upperCoreChain r)) :
    HasSuitableFreeCore r := by
  have hspec := canonicalCore_spec_of_recurrence r hrec
  refine ⟨canonicalCore r, explicitFreeFamily r,
    hspec.1, hspec.2, explicitFreeFamily_sized r, ?_,
    explicitFreeFamily_isFree_of_isSperner r hspec.1⟩
  rw [card_explicitFreeFamily]

/-- Section 15 supplies the suitable free core required by the assembly. -/
theorem hasSuitableFreeCore_of_upperCoreData
    (r : ℕ) (hr : 1 ≤ r) (hupper : HasUpperCoreData r) :
    HasSuitableFreeCore r := by
  have hspec := canonicalCore_spec r hr hupper
  refine ⟨canonicalCore r, explicitFreeFamily r,
    hspec.1, hspec.2, explicitFreeFamily_sized r, ?_,
    explicitFreeFamily_isFree r hr hupper⟩
  rw [card_explicitFreeFamily]

/--
After formalizing the free core, upper-core data is the sole remaining input
to the full middle-profile threshold for the symbolic range.
-/
theorem fullMiddleProfileThreshold_of_upperCoreData
    (r : ℕ) (hr : 29 ≤ r) (hupper : HasUpperCoreData r) :
    FullMiddleProfileThreshold r := by
  exact uniform_profile_threshold_from_components r hr hupper
    (hasSuitableFreeCore_of_upperCoreData r (by omega) hupper)

end Erdos776.Uniform


/-!
# Reflection and the core carry

This file formalizes Sections 13--14.  The lower-window theorem is exposed as
one semantic feasibility proposition.  Complementing its witness produces the
reflected upper profile; comparison of the two canonical recurrences gives the
upper-core fit and the bound `e ≤ 6`, while semantic L4 forces `e ≥ 1`.
-/

namespace Erdos776.Uniform

open Finset
open Erdos776.Antichain
open Erdos776.KruskalKatona
open Erdos776.L4

/-- The lower-window profile defining the lower bound on `alpha_r`. -/
def lowerWindowProfile (r i : ℕ) : ℕ :=
  if i = r + 1 then r - 6 else r

/-- Semantic form of the sole remaining lower-window input. -/
def LowerWindowFeasible (r : ℕ) : Prop :=
  ∃ F : Family (Fin (r + 4)),
    IsSperner F ∧
      ∀ i, 2 ≤ i → i ≤ r + 1 →
        (level F i).card = lowerWindowProfile r i

/-- The canonical lower-window recurrence used by the finite checker and supersolution. -/
def lowerWindowChain (r : ℕ) : ℕ → ℕ :=
  profileChain (lowerWindowProfile r) (r + 1)

/-- Certificate-facing form of the lower-window theorem: every state fits. -/
def LowerWindowFits (r : ℕ) : Prop :=
  ∀ i, 2 ≤ i → i ≤ r + 2 →
    lowerWindowChain r i ≤ (r + 4).choose i

@[simp] theorem lowerWindowChain_above_top (r : ℕ) :
    lowerWindowChain r (r + 2) = 0 := by
  exact profileChain_top (lowerWindowProfile r) (r + 1)

theorem lowerWindowChain_step (r i : ℕ) (hi : i ≤ r + 1) :
    lowerWindowChain r i = lowerWindowProfile r i +
      canonicalShadow (i + 1) (lowerWindowChain r (i + 1)) := by
  exact profileChain_step (lowerWindowProfile r) hi

/-- Fitting numerical states construct an actual lower-window antichain. -/
theorem lowerWindowFeasible_of_fits
    (r : ℕ) (hfit : LowerWindowFits r) :
    LowerWindowFeasible r := by
  have hrec : IsProfileRecurrence (r + 4) 2 (r + 1)
      (lowerWindowProfile r) (lowerWindowChain r) :=
    ⟨lowerWindowChain_above_top r,
      (fun i _ hi => lowerWindowChain_step r i hi), hfit⟩
  obtain ⟨F, hanti, hprofile, -⟩ :=
    profile_sufficiency (n := r + 4) (lo := 2) (hi := r + 1)
      (f := lowerWindowProfile r) (m := lowerWindowChain r)
      (by omega) hrec
  exact ⟨F, hanti, hprofile⟩

/-- The complemented lower-window profile, supported on levels `3,...,r+2`. -/
def reflectedWindowProfile (r i : ℕ) : ℕ :=
  if i = 3 then r - 6 else r

/-- Its canonical top-down recurrence. -/
def reflectedWindowChain (r : ℕ) : ℕ → ℕ :=
  profileChain (reflectedWindowProfile r) (r + 2)

@[simp] theorem reflectedWindowChain_above_top (r : ℕ) :
    reflectedWindowChain r (r + 3) = 0 := by
  exact profileChain_top (reflectedWindowProfile r) (r + 2)

theorem reflectedWindowChain_step (r i : ℕ) (hi : i ≤ r + 2) :
    reflectedWindowChain r i = reflectedWindowProfile r i +
      canonicalShadow (i + 1) (reflectedWindowChain r (i + 1)) := by
  exact profileChain_step (reflectedWindowProfile r) hi

/-- Above level three, reflection has exactly the upper-core recurrence. -/
theorem reflectedWindowChain_eq_upperCoreChain (r : ℕ) :
    ∀ i, 4 ≤ i → i ≤ r + 3 →
      reflectedWindowChain r i = upperCoreChain r i := by
  intro i hi4 hir
  apply Erdos776.decreasingInduction'
      (P := fun k => reflectedWindowChain r k = upperCoreChain r k)
      (m := i) (n := r + 3) ?_ hir
  · rw [reflectedWindowChain_above_top, upperCoreChain_above_top]
  · intro k hkr hik ih
    have hk4 : 4 ≤ k := hi4.trans hik
    have hkupper : k ≤ r + 2 := by omega
    rw [reflectedWindowChain_step r k hkupper,
      upperCoreChain_step r k hkupper, ih, reflectedWindowProfile]
    simp [show k ≠ 3 by omega]

/-- The reflected level-three state differs from the core state only in load. -/
theorem reflectedWindowChain_three (r : ℕ) (hr : 2 ≤ r) :
    reflectedWindowChain r 3 =
      (r - 6) + canonicalShadow 4 (upperCoreChain r 4) := by
  rw [reflectedWindowChain_step r 3 (by omega), reflectedWindowProfile,
    if_pos rfl, reflectedWindowChain_eq_upperCoreChain r 4 (by omega) (by omega)]

/-- Complementing a lower-window witness realizes the reflected recurrence. -/
theorem reflectedWindowChain_isProfileRecurrence_of_lowerWindow
    (r : ℕ) (hr : 6 ≤ r) (hwindow : LowerWindowFeasible r) :
    IsProfileRecurrence (r + 4) 3 (r + 2)
      (reflectedWindowProfile r) (reflectedWindowChain r) := by
  obtain ⟨F, hanti, hprofile⟩ := hwindow
  let G : Family (Fin (r + 4)) := Finset.compls F
  have hantiG : IsSperner G := by
    exact isSperner_compls hanti
  apply profileChain_isProfileRecurrence_of_antichain hantiG
  intro i hi3 hir
  have hj2 : 2 ≤ r + 4 - i := by omega
  have hjtop : r + 4 - i ≤ r + 1 := by omega
  have hlevels := hprofile (r + 4 - i) hj2 hjtop
  have hprofiles : reflectedWindowProfile r i =
      lowerWindowProfile r (r + 4 - i) := by
    simp only [reflectedWindowProfile, lowerWindowProfile]
    split_ifs <;> omega
  have hiCard : i ≤ Fintype.card (Fin (r + 4)) := by
    simp
    omega
  have hcompl := card_level_compls (i := i) F hiCard
  have hcompl' : (level G i).card = (level F (r + 4 - i)).card := by
    simpa [G] using hcompl
  rw [hprofiles, ← hlevels, ← hcompl']

/-- Lower-window feasibility supplies every upper-core capacity above level three. -/
theorem upperCoreChain_fit_of_lowerWindow
    (r : ℕ) (hr : 6 ≤ r) (hwindow : LowerWindowFeasible r) :
    ∀ b, 4 ≤ b → b ≤ r + 2 →
      upperCoreChain r b ≤ (r + 4).choose b := by
  have hrec := reflectedWindowChain_isProfileRecurrence_of_lowerWindow
    r hr hwindow
  intro b hb4 hbr
  rw [← reflectedWindowChain_eq_upperCoreChain r b hb4 (by omega)]
  exact hrec.2.2 b (by omega) (by omega)

/-- The reflected level-three capacity says that the core carry is at most six. -/
theorem upperCoreChain_three_le_of_lowerWindow
    (r : ℕ) (hr : 6 ≤ r) (hwindow : LowerWindowFeasible r) :
    upperCoreChain r 3 ≤ (r + 4).choose 3 + 6 := by
  have hrec := reflectedWindowChain_isProfileRecurrence_of_lowerWindow
    r hr hwindow
  have hcap := hrec.2.2 3 le_rfl (by omega)
  rw [reflectedWindowChain_three r (by omega)] at hcap
  have hstep := upperCoreChain_step r 3 (by omega)
  simp only [show 3 + 1 = 4 by omega] at hstep
  omega

/-- If level three also fitted, complementation would produce the forbidden L4 profile. -/
theorem upperCoreChain_three_gt_of_fit
    (r : ℕ) (hr : 29 ≤ r)
    (hfit : ∀ b, 4 ≤ b → b ≤ r + 2 →
      upperCoreChain r b ≤ (r + 4).choose b) :
    (r + 4).choose 3 < upperCoreChain r 3 := by
  by_contra hnot
  have hthree : upperCoreChain r 3 ≤ (r + 4).choose 3 := by omega
  have hrec : IsProfileRecurrence (r + 4) 3 (r + 2)
      (fun _ => r) (upperCoreChain r) := by
    refine ⟨upperCoreChain_above_top r,
      (fun i _ hi => upperCoreChain_step r i hi), ?_⟩
    intro i hi3 hii
    by_cases htop : i = r + 3
    · subst i
      simp
    have hiCore : i ≤ r + 2 := by omega
    by_cases hi : i = 3
    · simpa [hi] using hthree
    · exact hfit i (by omega) hiCore
  obtain ⟨G, hantiG, hprofileG, -⟩ :=
    profile_sufficiency (n := r + 4) (lo := 3) (hi := r + 2)
      (f := fun _ => r) (m := upperCoreChain r) (by omega) hrec
  apply l4_multiplicity_profile_infeasible r hr
  refine ⟨Finset.compls G, ?_⟩
  constructor
  · exact isSperner_compls hantiG
  · intro i hi2 hir
    have hj3 : 3 ≤ r + 4 - i := by omega
    have hjtop : r + 4 - i ≤ r + 2 := by omega
    have hiCard : i ≤ Fintype.card (Fin (r + 4)) := by
      simp
      omega
    have hcompl := card_level_compls (i := i) G hiCard
    have hcompl' : (level (Finset.compls G) i).card =
        (level G (r + 4 - i)).card := by
      simpa using hcompl
    rw [levelFamily_eq_level, hcompl',
      hprofileG (r + 4 - i) hj3 hjtop]

/-- Lower-window feasibility implies the complete upper-core data package. -/
theorem hasUpperCoreData_of_lowerWindowFeasible
    (r : ℕ) (hr : 29 ≤ r) (hwindow : LowerWindowFeasible r) :
    HasUpperCoreData r := by
  have hfit := upperCoreChain_fit_of_lowerWindow r (by omega) hwindow
  have hlower := upperCoreChain_three_gt_of_fit r hr hfit
  have hupper := upperCoreChain_three_le_of_lowerWindow r (by omega) hwindow
  let e := upperCoreChain r 3 - (r + 4).choose 3
  refine ⟨e, hfit, ?_, ?_, ?_⟩
  · dsimp [e]
    omega
  · dsimp [e]
    omega
  · dsimp [e]
    omega

/-- The entire symbolic middle-profile threshold now follows from the lower window. -/
theorem fullMiddleProfileThreshold_of_lowerWindowFeasible
    (r : ℕ) (hr : 29 ≤ r) (hwindow : LowerWindowFeasible r) :
    FullMiddleProfileThreshold r := by
  exact fullMiddleProfileThreshold_of_upperCoreData r hr
    (hasUpperCoreData_of_lowerWindowFeasible r hr hwindow)

/-- Certificate-facing final endpoint: only the lower-window capacities remain. -/
theorem fullMiddleProfileThreshold_of_lowerWindowFits
    (r : ℕ) (hr : 29 ≤ r) (hfit : LowerWindowFits r) :
    FullMiddleProfileThreshold r := by
  exact fullMiddleProfileThreshold_of_lowerWindowFeasible r hr
    (lowerWindowFeasible_of_fits r hfit)

end Erdos776.Uniform


/-!
# Occupied levels and the global threshold formulation

This file formalizes the elementary reduction in Section 17: for `r ≥ 4`, an
`r`-multiplicity antichain with `n-3` occupied levels must occupy exactly the
middle levels `2,...,n-2`.
-/

namespace Erdos776.Uniform

open Finset
open Erdos776.Antichain

/-- The set sizes represented by a family on `Fin n`. -/
def occupiedLevels {n : ℕ} (F : Family (Fin n)) : Finset ℕ :=
  (range (n + 1)).filter fun i => (level F i).Nonempty

@[simp] theorem mem_occupiedLevels {n : ℕ} {F : Family (Fin n)} {i : ℕ} :
    i ∈ occupiedLevels F ↔ i ≤ n ∧ (level F i).Nonempty := by
  simp [occupiedLevels]

/-- An antichain with at least `r` members on each level that it occupies. -/
def IsMultiplicityAntichain {n : ℕ} (F : Family (Fin n)) (r : ℕ) : Prop :=
  IsSperner F ∧
    ∀ i ∈ occupiedLevels F, r ≤ (level F i).card

theorem card_level_le_choose {n i : ℕ} (F : Family (Fin n)) :
    (level F i).card ≤ n.choose i := by
  have hsub : level F i ⊆ (Finset.univ : Finset (Fin n)).powersetCard i := by
    intro s hs
    exact mem_powersetCard.mpr
      ⟨subset_univ s, (mem_level.mp hs).2⟩
  simpa using card_le_card hsub

theorem zero_not_mem_occupiedLevels
    {n r : ℕ} {F : Family (Fin n)}
    (hr : 2 ≤ r) (hF : IsMultiplicityAntichain F r) :
    0 ∉ occupiedLevels F := by
  intro hzero
  have hmult := hF.2 0 hzero
  have hcap := card_level_le_choose (i := 0) F
  simp at hcap
  omega

theorem top_not_mem_occupiedLevels
    {n r : ℕ} {F : Family (Fin n)}
    (hr : 2 ≤ r) (hF : IsMultiplicityAntichain F r) :
    n ∉ occupiedLevels F := by
  intro htop
  have hmult := hF.2 n htop
  have hcap := card_level_le_choose (i := n) F
  rw [Nat.choose_self] at hcap
  omega

/-- Points whose singleton belongs to the family. -/
def singletonPoints {n : ℕ} (F : Family (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x => ({x} : Finset (Fin n)) ∈ F

def singletonSetEmbedding (n : ℕ) : Fin n ↪ Finset (Fin n) where
  toFun x := {x}
  inj' := by
    intro x y h
    simpa using h

theorem level_one_eq_singletonPoints_map {n : ℕ} (F : Family (Fin n)) :
    level F 1 = (singletonPoints F).map (singletonSetEmbedding n) := by
  ext s
  constructor
  · intro hs
    have hcard := (mem_level.mp hs).2
    rw [card_eq_one] at hcard
    obtain ⟨x, rfl⟩ := hcard
    apply mem_map.mpr
    exact ⟨x, by simpa [singletonPoints] using (mem_level.mp hs).1, rfl⟩
  · intro hs
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hs
    have hxF : ({x} : Finset (Fin n)) ∈ F := (mem_filter.mp hx).2
    exact mem_level.mpr ⟨hxF, card_singleton x⟩

@[simp] theorem card_singletonPoints {n : ℕ} (F : Family (Fin n)) :
    (singletonPoints F).card = (level F 1).card := by
  rw [level_one_eq_singletonPoints_map, card_map]

theorem disjoint_singletonPoints_of_card_ne_one
    {n : ℕ} {F : Family (Fin n)} (hanti : IsSperner F)
    {s : Finset (Fin n)} (hs : s ∈ F) (hcard : s.card ≠ 1) :
    Disjoint s (singletonPoints F) := by
  rw [disjoint_left]
  intro x hxs hxsingle
  have hxF : ({x} : Finset (Fin n)) ∈ F := by
    simpa [singletonPoints] using hxsingle
  have heq : ({x} : Finset (Fin n)) = s :=
    hanti.eq hxF hs (singleton_subset_iff.mpr hxs)
  apply hcard
  rw [← heq]
  simp

theorem card_le_ground_sub_singletons
    {n r : ℕ} {F : Family (Fin n)}
    (hanti : IsSperner F) (hsingle : r ≤ (singletonPoints F).card)
    {s : Finset (Fin n)} (hs : s ∈ F) (hcard : s.card ≠ 1) :
    s.card ≤ n - r := by
  have hdisj := disjoint_singletonPoints_of_card_ne_one hanti hs hcard
  have hunion : (s ∪ singletonPoints F).card =
      s.card + (singletonPoints F).card := card_union_of_disjoint hdisj
  have hground : (s ∪ singletonPoints F).card ≤ n := by
    simpa using card_le_card (subset_univ (s ∪ singletonPoints F))
  omega

/-- If level one occurs, all occupied levels lie in `1,...,n-r`. -/
theorem occupiedLevels_subset_Icc_of_one
    {n r : ℕ} {F : Family (Fin n)}
    (hr : 2 ≤ r) (hnr : r + 1 ≤ n) (hF : IsMultiplicityAntichain F r)
    (hone : 1 ∈ occupiedLevels F) :
    occupiedLevels F ⊆ Finset.Icc 1 (n - r) := by
  have hsingle : r ≤ (singletonPoints F).card := by
    rw [card_singletonPoints]
    exact hF.2 1 hone
  intro i hi
  have hiPos : 1 ≤ i := by
    have hi0 := (mem_occupiedLevels.mp hi).1
    by_contra
    have : i = 0 := by omega
    subst i
    exact zero_not_mem_occupiedLevels hr hF hi
  apply mem_Icc.mpr
  refine ⟨hiPos, ?_⟩
  by_cases hi1 : i = 1
  · omega
  · obtain ⟨s, hslevel⟩ := (mem_occupiedLevels.mp hi).2
    have hsF := (mem_level.mp hslevel).1
    have hscard := (mem_level.mp hslevel).2
    have hle := card_le_ground_sub_singletons hF.1 hsingle hsF (by omega)
    omega

theorem card_occupiedLevels_le_of_one
    {n r : ℕ} {F : Family (Fin n)}
    (hr : 2 ≤ r) (hnr : r + 1 ≤ n) (hF : IsMultiplicityAntichain F r)
    (hone : 1 ∈ occupiedLevels F) :
    (occupiedLevels F).card ≤ n - r := by
  have hcard := card_le_card (occupiedLevels_subset_Icc_of_one hr hnr hF hone)
  simpa [hnr] using hcard

/-! ### The complementary top-level reduction -/

/-- Complementing every member reverses the set of occupied levels. -/
theorem occupiedLevels_compls {n : ℕ} (F : Family (Fin n)) :
    occupiedLevels (Finset.compls F) =
      (occupiedLevels F).image (fun i => n - i) := by
  ext i
  constructor
  · intro hi
    have hi' := mem_occupiedLevels.mp hi
    have hlevel := hi'.2
    rw [level_compls F (by simpa using hi'.1), Finset.compls_nonempty] at hlevel
    apply mem_image.mpr
    refine ⟨n - i, ?_, by omega⟩
    apply mem_occupiedLevels.mpr
    refine ⟨by omega, ?_⟩
    simpa [show n - (n - i) = i by omega] using hlevel
  · intro hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    have hj' := mem_occupiedLevels.mp hj
    apply mem_occupiedLevels.mpr
    refine ⟨by omega, ?_⟩
    rw [level_compls F (by simp), Finset.compls_nonempty]
    simpa [show n - (n - j) = j by omega] using hj'.2

@[simp] theorem card_occupiedLevels_compls {n : ℕ} (F : Family (Fin n)) :
    (occupiedLevels (Finset.compls F)).card = (occupiedLevels F).card := by
  rw [occupiedLevels_compls]
  apply card_image_of_injOn
  intro i hi j hj hij
  have hi' := (mem_occupiedLevels.mp hi).1
  have hj' := (mem_occupiedLevels.mp hj).1
  change n - i = n - j at hij
  omega

theorem isMultiplicityAntichain_compls
    {n r : ℕ} {F : Family (Fin n)}
    (hF : IsMultiplicityAntichain F r) :
    IsMultiplicityAntichain (Finset.compls F) r := by
  refine ⟨isSperner_compls hF.1, ?_⟩
  intro i hi
  have hiLe := (mem_occupiedLevels.mp hi).1
  have hrev : n - i ∈ occupiedLevels F := by
    rw [occupiedLevels_compls] at hi
    obtain ⟨j, hj, hji⟩ := mem_image.mp hi
    have hjLe := (mem_occupiedLevels.mp hj).1
    have : j = n - i := by omega
    simpa [this] using hj
  rw [card_level_compls F (by simpa using hiLe)]
  simpa using hF.2 (n - i) hrev

theorem card_occupiedLevels_le_of_penultimate
    {n r : ℕ} {F : Family (Fin n)}
    (hr : 2 ≤ r) (hnr : r + 1 ≤ n) (hF : IsMultiplicityAntichain F r)
    (htop : n - 1 ∈ occupiedLevels F) :
    (occupiedLevels F).card ≤ n - r := by
  let G : Family (Fin n) := Finset.compls F
  have hG : IsMultiplicityAntichain G r :=
    isMultiplicityAntichain_compls hF
  have hone : 1 ∈ occupiedLevels G := by
    rw [show occupiedLevels G =
      (occupiedLevels F).image (fun i => n - i) by
        simpa [G] using occupiedLevels_compls F]
    apply mem_image.mpr
    exact ⟨n - 1, htop, by omega⟩
  have hbound := card_occupiedLevels_le_of_one hr hnr hG hone
  simpa [G] using hbound

/-! ### Forcing all middle levels -/

theorem occupiedLevels_subset_middle_of_boundary_free
    {n r : ℕ} {F : Family (Fin n)}
    (hr : 2 ≤ r) (hF : IsMultiplicityAntichain F r)
    (hone : 1 ∉ occupiedLevels F) (hpen : n - 1 ∉ occupiedLevels F) :
    occupiedLevels F ⊆ Finset.Icc 2 (n - 2) := by
  intro i hi
  have hiLe := (mem_occupiedLevels.mp hi).1
  have hi0 : i ≠ 0 := fun h =>
    zero_not_mem_occupiedLevels hr hF (h ▸ hi)
  have hiTop : i ≠ n := fun h =>
    top_not_mem_occupiedLevels hr hF (h ▸ hi)
  have hi1 : i ≠ 1 := fun h => hone (h ▸ hi)
  have hiPen : i ≠ n - 1 := fun h => hpen (h ▸ hi)
  exact mem_Icc.mpr ⟨by omega, by omega⟩

theorem card_occupiedLevels_le_of_boundary_free
    {n r : ℕ} {F : Family (Fin n)}
    (hr : 2 ≤ r) (hF : IsMultiplicityAntichain F r)
    (hone : 1 ∉ occupiedLevels F) (hpen : n - 1 ∉ occupiedLevels F) :
    (occupiedLevels F).card ≤ n - 3 := by
  have hcard := card_le_card
    (occupiedLevels_subset_middle_of_boundary_free hr hF hone hpen)
  simpa [Nat.card_Icc, show n - 2 - 1 = n - 3 by omega] using hcard

/-- Section 17 upper bound: at most the `n-3` middle levels can occur. -/
theorem card_occupiedLevels_le_middle
    {n r : ℕ} {F : Family (Fin n)}
    (hr : 4 ≤ r) (hnr : r + 1 ≤ n)
    (hF : IsMultiplicityAntichain F r) :
    (occupiedLevels F).card ≤ n - 3 := by
  by_cases hone : 1 ∈ occupiedLevels F
  · have hbound := card_occupiedLevels_le_of_one (by omega) hnr hF hone
    omega
  by_cases hpen : n - 1 ∈ occupiedLevels F
  · have hbound := card_occupiedLevels_le_of_penultimate (by omega) hnr hF hpen
    omega
  exact card_occupiedLevels_le_of_boundary_free
    (by omega) hF hone hpen

/-- Equality in the occupied-level bound forces exactly levels `2,...,n-2`. -/
theorem occupiedLevels_eq_middle_of_card
    {n r : ℕ} {F : Family (Fin n)}
    (hr : 4 ≤ r) (hnr : r + 1 ≤ n)
    (hF : IsMultiplicityAntichain F r)
    (hcard : (occupiedLevels F).card = n - 3) :
    occupiedLevels F = Finset.Icc 2 (n - 2) := by
  have hone : 1 ∉ occupiedLevels F := by
    intro hone
    have hbound := card_occupiedLevels_le_of_one (by omega) hnr hF hone
    omega
  have hpen : n - 1 ∉ occupiedLevels F := by
    intro hpen
    have hbound := card_occupiedLevels_le_of_penultimate (by omega) hnr hF hpen
    omega
  apply eq_of_subset_of_card_le
    (occupiedLevels_subset_middle_of_boundary_free (by omega) hF hone hpen)
  rw [hcard, Nat.card_Icc]
  omega

/-! ### Equivalence with the full-middle profile -/

/-- Discard every member outside the middle levels. -/
def middlePart {n : ℕ} (F : Family (Fin n)) : Family (Fin n) :=
  F.filter fun s => 2 ≤ s.card ∧ s.card ≤ n - 2

theorem level_middlePart_eq
    {n i : ℕ} (F : Family (Fin n)) (hi2 : 2 ≤ i) (hin : i ≤ n - 2) :
    level (middlePart F) i = level F i := by
  ext s
  constructor
  · intro hs
    exact mem_level.mpr ⟨(mem_filter.mp (mem_level.mp hs).1).1,
      (mem_level.mp hs).2⟩
  · intro hs
    have hs' := mem_level.mp hs
    apply mem_level.mpr
    refine ⟨mem_filter.mpr ⟨hs'.1, ?_⟩, hs'.2⟩
    omega

theorem isSperner_middlePart
    {n : ℕ} {F : Family (Fin n)} (hF : IsSperner F) :
    IsSperner (middlePart F) := by
  intro s hs t ht hst hsub
  apply hst
  exact hF.eq (mem_filter.mp hs).1 (mem_filter.mp ht).1 hsub

theorem occupiedLevels_middlePart_eq
    {n r : ℕ} {F : Family (Fin n)}
    (hr : 1 ≤ r) (hlevels : HasMultiplicities F r 2 (n - 2)) :
    occupiedLevels (middlePart F) = Finset.Icc 2 (n - 2) := by
  ext i
  constructor
  · intro hi
    obtain ⟨s, hs⟩ := (mem_occupiedLevels.mp hi).2
    have hsfilter := (mem_filter.mp (mem_level.mp hs).1).2
    have hscard := (mem_level.mp hs).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro hi
    have hi' := mem_Icc.mp hi
    apply mem_occupiedLevels.mpr
    refine ⟨by omega, ?_⟩
    rw [level_middlePart_eq F hi'.1 hi'.2]
    apply card_pos.mp
    have hmult := hlevels i hi'.1 hi'.2
    unfold HasMultiplicityAt at hmult
    omega

theorem isMultiplicityAntichain_middlePart
    {n r : ℕ} {F : Family (Fin n)}
    (hr : 1 ≤ r) (hanti : IsSperner F)
    (hlevels : HasMultiplicities F r 2 (n - 2)) :
    IsMultiplicityAntichain (middlePart F) r := by
  refine ⟨isSperner_middlePart hanti, ?_⟩
  intro i hi
  have hi' : i ∈ Finset.Icc 2 (n - 2) := by
    rw [← occupiedLevels_middlePart_eq hr hlevels]
    exact hi
  rw [level_middlePart_eq F (mem_Icc.mp hi').1 (mem_Icc.mp hi').2]
  exact hlevels i (mem_Icc.mp hi').1 (mem_Icc.mp hi').2

/-- The original extremal event: an `r`-multiplicity antichain attaining `n-3` levels. -/
def OccupiedMiddleProfileExists (n r : ℕ) : Prop :=
  ∃ F : Family (Fin n),
    IsMultiplicityAntichain F r ∧ (occupiedLevels F).card = n - 3

/-- For `r ≥ 4`, attaining `n-3` occupied levels is exactly the full-middle profile. -/
theorem occupiedMiddleProfileExists_iff_fullMiddleProfileExists
    {n r : ℕ} (hr : 4 ≤ r) (hnr : r + 1 ≤ n) :
    OccupiedMiddleProfileExists n r ↔ FullMiddleProfileExists n r := by
  constructor
  · rintro ⟨F, hF, hcard⟩
    have hoccupied := occupiedLevels_eq_middle_of_card hr hnr hF hcard
    refine ⟨F, hF.1, ?_⟩
    intro i hi2 hin
    exact hF.2 i (by rw [hoccupied]; exact mem_Icc.mpr ⟨hi2, hin⟩)
  · rintro ⟨F, hanti, hlevels⟩
    let M := middlePart F
    have hM : IsMultiplicityAntichain M r :=
      isMultiplicityAntichain_middlePart (by omega) hanti hlevels
    refine ⟨M, hM, ?_⟩
    rw [show occupiedLevels M = Finset.Icc 2 (n - 2) by
      simpa [M] using occupiedLevels_middlePart_eq (by omega) hlevels,
      Nat.card_Icc]
    omega

end Erdos776.Uniform


/-!
# The global extremal function and threshold

This file packages the semantic occupied-level reduction as the extremal
function `g(n,r)` from the problem statement and proves that the existing
full-middle-profile threshold really is the least global threshold.
-/

namespace Erdos776.Uniform

open Finset
open Erdos776.Antichain

/-- The maximum number of occupied levels in an `r`-multiplicity antichain. -/
noncomputable def extremalOccupiedLevels (n r : ℕ) : ℕ :=
  by
    classical
    exact (Finset.univ : Finset (Family (Fin n))).sup fun F =>
      if IsMultiplicityAntichain F r then (occupiedLevels F).card else 0

/-- Every admissible family gives a lower bound for `extremalOccupiedLevels`. -/
theorem card_occupiedLevels_le_extremal
    {n r : ℕ} {F : Family (Fin n)} (hF : IsMultiplicityAntichain F r) :
    (occupiedLevels F).card ≤ extremalOccupiedLevels n r := by
  classical
  unfold extremalOccupiedLevels
  have hle := Finset.le_sup
    (s := (Finset.univ : Finset (Family (Fin n))))
    (f := fun G => if IsMultiplicityAntichain G r then
      (occupiedLevels G).card else 0) (mem_univ F)
  simpa [hF] using hle

/-- For `r ≥ 4`, the elementary reduction gives the global upper bound. -/
theorem extremalOccupiedLevels_le_middle
    {n r : ℕ} (hr : 4 ≤ r) (hnr : r + 1 ≤ n) :
    extremalOccupiedLevels n r ≤ n - 3 := by
  classical
  unfold extremalOccupiedLevels
  apply Finset.sup_le
  intro F hFmem
  by_cases hF : IsMultiplicityAntichain F r
  · simpa [hF] using card_occupiedLevels_le_middle hr hnr hF
  · simp [hF]

theorem extremalOccupiedLevels_eq_middle_iff
    {n r : ℕ} (hr : 4 ≤ r) (hnr : r + 1 ≤ n) :
    extremalOccupiedLevels n r = n - 3 ↔ OccupiedMiddleProfileExists n r := by
  classical
  constructor
  · intro hg
    have hpos : 0 < n - 3 := by omega
    have hle : n - 3 ≤
        (Finset.univ : Finset (Family (Fin n))).sup (fun F =>
          if IsMultiplicityAntichain F r then
            (occupiedLevels F).card else 0) := by
      have hle' : n - 3 ≤ extremalOccupiedLevels n r := hg.ge
      simpa only [extremalOccupiedLevels] using hle'
    rw [Finset.le_sup_iff hpos] at hle
    obtain ⟨F, hFuniv, hFcard⟩ := hle
    by_cases hF : IsMultiplicityAntichain F r
    · have hupper := card_occupiedLevels_le_middle hr hnr hF
      simp only [if_pos hF] at hFcard
      refine ⟨F, hF, ?_⟩
      exact Nat.le_antisymm hupper hFcard
    · simp only [if_neg hF] at hFcard
      omega
  · rintro ⟨F, hF, hcard⟩
    apply Nat.le_antisymm (extremalOccupiedLevels_le_middle hr hnr)
    rw [← hcard]
    exact card_occupiedLevels_le_extremal hF

/-- The numerical equality `g(n,r)=n-3` is the full-middle profile event. -/
theorem extremalOccupiedLevels_eq_middle_iff_fullMiddleProfileExists
    {n r : ℕ} (hr : 4 ≤ r) (hnr : r + 1 ≤ n) :
    extremalOccupiedLevels n r = n - 3 ↔ FullMiddleProfileExists n r := by
  rw [extremalOccupiedLevels_eq_middle_iff hr hnr,
    occupiedMiddleProfileExists_iff_fullMiddleProfileExists hr hnr]

/-- `N` is the least integer after which `g(n,r)=n-3` always holds. -/
def IsErdosThreshold (r N : ℕ) : Prop :=
  (∀ n, N < n → extremalOccupiedLevels n r = n - 3) ∧
    ∀ M, (∀ n, M < n → extremalOccupiedLevels n r = n - 3) → N ≤ M

/-- The full-middle threshold assembled earlier is the actual global threshold. -/
theorem isErdosThreshold_of_fullMiddleProfileThresholdAt
    {r N : ℕ} (hr : 4 ≤ r) (hrN : r + 1 ≤ N)
    (hthreshold : FullMiddleProfileThresholdAt r N) :
    IsErdosThreshold r N := by
  have hsuccess : ∀ n, N < n →
      extremalOccupiedLevels n r = n - 3 := by
    intro n hn
    apply (extremalOccupiedLevels_eq_middle_iff_fullMiddleProfileExists
      hr (by omega)).2
    exact hthreshold.2 n hn
  refine ⟨hsuccess, ?_⟩
  intro M hM
  by_contra hMN
  have hg := hM N (by omega)
  have hfull := (extremalOccupiedLevels_eq_middle_iff_fullMiddleProfileExists
    (n := N) hr hrN).1 hg
  exact hthreshold.1 hfull

/-- The standard uniform full-middle threshold is the actual global threshold. -/
theorem isErdosThreshold_of_fullMiddleProfileThreshold
    {r : ℕ} (hr : 4 ≤ r) (hthreshold : FullMiddleProfileThreshold r) :
    IsErdosThreshold r (2 * r + 5) := by
  apply isErdosThreshold_of_fullMiddleProfileThresholdAt hr (by omega)
  exact (fullMiddleProfileThreshold_iff_at r).mp hthreshold

/-- The single remaining lower-window input implies the global threshold. -/
theorem isErdosThreshold_of_lowerWindowFits
    (r : ℕ) (hr : 29 ≤ r) (hfit : LowerWindowFits r) :
    IsErdosThreshold r (2 * r + 5) := by
  exact isErdosThreshold_of_fullMiddleProfileThreshold (by omega)
    (fullMiddleProfileThreshold_of_lowerWindowFits r hr hfit)

end Erdos776.Uniform


/-!
# Supersolutions for the lower-window recurrence

This is the formal comparison principle used throughout Sections 3--11 of
the uniform proof.  Once a numerical sequence pays each incoming load after
shadowing, monotonicity of the canonical Kruskal--Katona shadow keeps the
exact lower-window recurrence below it.
-/

namespace Erdos776.Uniform

open Erdos776.KruskalKatona

/-- A supersolution for the constant-load part of the lower-window recurrence. -/
def IsLowerWindowSupersolution (r : ℕ) (V : ℕ → ℕ) : Prop :=
  r - 6 ≤ V (r + 1) ∧
    ∀ i, 2 ≤ i → i ≤ r →
      r + canonicalShadow (i + 1) (V (i + 1)) ≤ V i

theorem lowerWindowProfile_eq_of_le
    {r i : ℕ} (hi : i ≤ r) : lowerWindowProfile r i = r := by
  simp [lowerWindowProfile]
  omega

@[simp] theorem lowerWindowChain_top_value (r : ℕ) :
    lowerWindowChain r (r + 1) = r - 6 := by
  rw [lowerWindowChain_step r (r + 1) le_rfl,
    lowerWindowProfile, if_pos rfl, lowerWindowChain_above_top,
    canonicalShadow_zero, Nat.add_zero]

/-- The exact recurrence stays below every supersolution. -/
theorem lowerWindowChain_le_supersolution
    {r : ℕ} {V : ℕ → ℕ} (hV : IsLowerWindowSupersolution r V) :
    ∀ i, 2 ≤ i → i ≤ r + 1 → lowerWindowChain r i ≤ V i := by
  intro i hi2 hir
  apply Erdos776.decreasingInduction'
      (P := fun k => lowerWindowChain r k ≤ V k)
      (m := i) (n := r + 1) ?_ hir
  · rw [lowerWindowChain_top_value]
    exact hV.1
  · intro k hkr hik ih
    have hk2 : 2 ≤ k := hi2.trans hik
    have hkle : k ≤ r := by omega
    rw [lowerWindowChain_step r k (by omega), lowerWindowProfile_eq_of_le hkle]
    have hshadow := canonicalShadow_mono (k + 1) (by omega) ih
    exact (Nat.add_le_add_left hshadow r).trans (hV.2 k hk2 hkle)

/-- A capacity-bounded supersolution proves the exact lower-window predicate. -/
theorem lowerWindowFits_of_supersolution
    {r : ℕ} {V : ℕ → ℕ}
    (hV : IsLowerWindowSupersolution r V)
    (hcap : ∀ i, 2 ≤ i → i ≤ r + 1 → V i ≤ (r + 4).choose i) :
    LowerWindowFits r := by
  intro i hi2 hir
  by_cases htop : i = r + 2
  · subst i
    simp
  · have hir' : i ≤ r + 1 := by omega
    exact (lowerWindowChain_le_supersolution hV i hi2 hir').trans
      (hcap i hi2 hir')

/-- It is enough to give supersolution steps as equalities. -/
theorem isLowerWindowSupersolution_of_eq
    {r : ℕ} {V : ℕ → ℕ}
    (htop : r - 6 ≤ V (r + 1))
    (hstep : ∀ i, 2 ≤ i → i ≤ r →
      V i = r + canonicalShadow (i + 1) (V (i + 1))) :
    IsLowerWindowSupersolution r V := by
  refine ⟨htop, ?_⟩
  intro i hi2 hir
  exact (hstep i hi2 hir).ge

end Erdos776.Uniform


/-!
# Parameters of the lower-window anchor ladder

This file formalizes the threshold sequence and the maximal anchor index from
Sections 3--5.  These are pure arithmetic facts, independent of the later
cascade manipulations.
-/

namespace Erdos776.Uniform

/-- `T_q` from (3.1). -/
def anchorThreshold : ℕ → ℕ
  | 0 => 28
  | q + 1 => (anchorThreshold q - 2 * q).choose 2

/-- `B_q = T_q - 2q`. -/
def anchorBase (q : ℕ) : ℕ := anchorThreshold q - 2 * q

@[simp] theorem anchorThreshold_zero : anchorThreshold 0 = 28 := rfl

@[simp] theorem anchorThreshold_succ (q : ℕ) :
    anchorThreshold (q + 1) = (anchorThreshold q - 2 * q).choose 2 := rfl

@[simp] theorem anchorThreshold_one : anchorThreshold 1 = 378 := by
  norm_num [anchorThreshold, Nat.choose_two_right]

@[simp] theorem anchorThreshold_two : anchorThreshold 2 = 70500 := by
  norm_num [anchorThreshold, Nat.choose_two_right]

@[simp] theorem anchorThreshold_three : anchorThreshold 3 = 2484807760 := by
  norm_num [anchorThreshold, Nat.choose_two_right]

/-- A coarse estimate used to prove that the anchor ladder is unbounded. -/
theorem two_mul_le_choose_two :
    ∀ x : ℕ, 5 ≤ x → 2 * x ≤ x.choose 2 := by
  intro x hx
  induction x with
  | zero => omega
  | succ x ih =>
      by_cases hx5 : 5 ≤ x
      · have hprev := ih hx5
        rw [show (x + 1).choose 2 = x.choose 1 + x.choose 2 by
          simpa using Nat.choose_succ_succ x 1]
        simp only [Nat.choose_one_right]
        omega
      · have hx4 : x = 4 := by omega
        subst x
        norm_num [Nat.choose_two_right]

/-- The elementary growth estimate (3.5). -/
theorem anchorThreshold_lower (t : ℕ) (ht : 1 ≤ t) :
    128 * t + 250 ≤ anchorThreshold t := by
  induction t with
  | zero => omega
  | succ t ih =>
      by_cases ht0 : t = 0
      · subst t
        norm_num [Nat.choose_two_right]
      · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
        have hprev := ih ht1
        let x := anchorThreshold t - 2 * t
        have hx : 126 * t + 250 ≤ x := by
          dsimp [x]
          omega
        have hx5 : 5 ≤ x := by omega
        have hchoose := two_mul_le_choose_two x hx5
        rw [anchorThreshold_succ]
        change (128 * (t + 1) + 250 ≤ x.choose 2)
        exact (show 128 * (t + 1) + 250 ≤ 2 * x by omega).trans hchoose

theorem anchorThreshold_mono (q : ℕ) :
    anchorThreshold q ≤ anchorThreshold (q + 1) := by
  by_cases hq0 : q = 0
  · subst q
    norm_num [Nat.choose_two_right]
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    have hlower := anchorThreshold_lower q hq1
    let x := anchorThreshold q - 2 * q
    have hx : 5 ≤ x := by
      dsimp [x]
      omega
    have hchoose := two_mul_le_choose_two x hx
    rw [anchorThreshold_succ]
    change anchorThreshold q ≤ x.choose 2
    exact (show anchorThreshold q ≤ 2 * x by
      dsimp [x]
      omega).trans hchoose

theorem monotone_anchorThreshold : Monotone anchorThreshold :=
  monotone_nat_of_le_succ anchorThreshold_mono

theorem anchorThreshold_eventually_gt (r : ℕ) :
    ∃ q, r < anchorThreshold q := by
  refine ⟨r + 1, ?_⟩
  have hlower := anchorThreshold_lower (r + 1) (by omega)
  omega

/-- The first anchor threshold strictly above `r`. -/
noncomputable def firstExceedingAnchor (r : ℕ) : ℕ :=
  Nat.find (anchorThreshold_eventually_gt r)

/-- The maximal `t` satisfying `T_t ≤ r`. -/
noncomputable def maximalAnchorIndex (r : ℕ) : ℕ :=
  firstExceedingAnchor r - 1

/-- The three properties in (3.3), including positivity. -/
def IsMaximalAnchorIndex (r t : ℕ) : Prop :=
  1 ≤ t ∧ anchorThreshold t ≤ r ∧ r < anchorThreshold (t + 1)

theorem firstExceedingAnchor_spec (r : ℕ) :
    r < anchorThreshold (firstExceedingAnchor r) := by
  exact Nat.find_spec (anchorThreshold_eventually_gt r)

theorem maximalAnchorIndex_spec (r : ℕ) (hr : 378 ≤ r) :
    IsMaximalAnchorIndex r (maximalAnchorIndex r) := by
  let q := firstExceedingAnchor r
  have hqspec : r < anchorThreshold q := firstExceedingAnchor_spec r
  have hq2 : 2 ≤ q := by
    by_contra hnot
    have hcases : q = 0 ∨ q = 1 := by omega
    rcases hcases with hq0 | hq1
    · rw [hq0, anchorThreshold_zero] at hqspec
      omega
    · rw [hq1, anchorThreshold_one] at hqspec
      omega
  have hpredlt : q - 1 < q := by omega
  have hpredNot : ¬ r < anchorThreshold (q - 1) := by
    exact Nat.find_min (anchorThreshold_eventually_gt r) hpredlt
  have hsucc : q - 1 + 1 = q := by omega
  dsimp [maximalAnchorIndex, firstExceedingAnchor]
  change IsMaximalAnchorIndex r (q - 1)
  exact ⟨by omega, by omega, by simpa [hsucc] using hqspec⟩

/-- `N = r-2t` from (3.4). -/
def anchorN (r t : ℕ) : ℕ := r - 2 * t

/-- `c = 2t+3` from (3.4). -/
def phaseWidth (t : ℕ) : ℕ := 2 * t + 3

/-- `h = t+2` from (3.4). -/
def phaseSlot (t : ℕ) : ℕ := t + 2

/-- `s_j` from (4.4), with the formula extended harmlessly to `j=0`. -/
def towerStone (r t j : ℕ) : ℕ :=
  r + 1 - phaseWidth t * 2 ^ (j - 1)

/-- The consequence `r ≥ 64c` recorded as (3.6). -/
theorem sixtyFour_mul_phaseWidth_le
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    64 * phaseWidth t ≤ r := by
  have hlower := anchorThreshold_lower t ht.1
  have hTr := ht.2.1
  simp only [phaseWidth]
  omega

theorem first_towerStone_eq (r t : ℕ) :
    towerStone r t 1 = anchorN r t - 2 := by
  simp [towerStone, phaseWidth, anchorN]
  omega

theorem towerStone_succ
    {r t j : ℕ} (hj : 1 ≤ j)
    (hpow : phaseWidth t * 2 ^ j ≤ r + 1) :
    towerStone r t (j + 1) = 2 * towerStone r t j - r - 1 := by
  have hpowEq : 2 ^ j = 2 * 2 ^ (j - 1) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    omega
  let a := phaseWidth t * 2 ^ (j - 1)
  have hmul : phaseWidth t * 2 ^ j = 2 * a := by
    dsimp [a]
    rw [hpowEq]
    simp [Nat.mul_assoc, Nat.mul_comm]
  have htwoa : 2 * a ≤ r + 1 := by
    rw [← hmul]
    exact hpow
  simp only [towerStone, show j + 1 - 1 = j by omega, hmul]
  change r + 1 - 2 * a = 2 * (r + 1 - a) - r - 1
  omega

end Erdos776.Uniform


/-!
# Exact lower-window anchors

The lists below are the canonical cascades in (3.2): a finite ladder of
two-spaced anchor digits followed by the remaining diagonal (unary) block.
-/

namespace Erdos776.Uniform

open Erdos776.KruskalKatona

/-- The digits `r+2, r, ..., r+2-2q` in the anchor part of (3.2). -/
def anchorHeadDigits (r : ℕ) : ℕ → List ℕ
  | 0 => [r + 2]
  | q + 1 => anchorHeadDigits r q ++ [r - 2 * q]

@[simp] theorem length_anchorHeadDigits (r q : ℕ) :
    (anchorHeadDigits r q).length = q + 1 := by
  induction q with
  | zero => rfl
  | succ q ih => simp [anchorHeadDigits, ih]

theorem mem_anchorHeadDigits
    {r q d : ℕ} (hrq : 2 * q ≤ r) (hd : d ∈ anchorHeadDigits r q) :
    ∃ j ≤ q, d = r + 2 - 2 * j := by
  induction q with
  | zero =>
      simp [anchorHeadDigits] at hd
      exact ⟨0, le_rfl, by omega⟩
  | succ q ih =>
      simp only [anchorHeadDigits, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · obtain ⟨j, hj, rfl⟩ := ih (by omega) hd
        exact ⟨j, by omega, rfl⟩
      · exact ⟨q + 1, le_rfl, by omega⟩

theorem isCanonical_anchorHeadDigits
    {r q : ℕ} (hrq : 2 * q + 2 ≤ r) :
    IsCanonical (r - q) (anchorHeadDigits r q) := by
  induction q with
  | zero =>
      exact isCanonical_singleton (by omega) (by omega)
  | succ q ih =>
      have hprev : IsCanonical (r - q) (anchorHeadDigits r q) :=
        ih (by omega)
      have hlen : (anchorHeadDigits r q).length ≤ r - (q + 1) := by
        rw [length_anchorHeadDigits]
        omega
      have hlower : IsCanonical (r - (q + 1)) (anchorHeadDigits r q) :=
        hprev.lowerIndex (by omega) hlen
      have htail : IsCanonical
          (r - (q + 1) - (anchorHeadDigits r q).length) [r - 2 * q] := by
        rw [length_anchorHeadDigits]
        have hindex : r - (q + 1) - (q + 1) = r - 2 * q - 2 := by omega
        rw [hindex]
        exact isCanonical_singleton (by omega) (by omega)
      rw [anchorHeadDigits]
      apply isCanonical_append hlower htail
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst b
      obtain ⟨j, hj, rfl⟩ :=
        mem_anchorHeadDigits (q := q) (by omega) ha
      omega

theorem anchorThreshold_position_bound (q : ℕ) :
    2 * q + 2 ≤ anchorThreshold q := by
  by_cases hq0 : q = 0
  · subst q
    norm_num
  · have hlower := anchorThreshold_lower q
      (Nat.one_le_iff_ne_zero.mpr hq0)
    omega

/-- The full canonical digit list in (3.2). -/
def anchorDigits (r q : ℕ) : List ℕ :=
  anchorHeadDigits r q ++
    diagonalDigits (r - 2 * q - 1) (r - anchorThreshold q)

/-- Numerical value of the exact `q`-th anchor. -/
def anchorValue (r q : ℕ) : ℕ :=
  cascadeValue (r - q) (anchorDigits r q)

theorem isCanonical_anchorDigits
    {r q : ℕ} (hT : anchorThreshold q ≤ r) :
    IsCanonical (r - q) (anchorDigits r q) := by
  have hpos := anchorThreshold_position_bound q
  have hhead := isCanonical_anchorHeadDigits
    (r := r) (q := q) (by omega)
  have htailLen : r - anchorThreshold q ≤ r - 2 * q - 1 := by omega
  have htail : IsCanonical (r - 2 * q - 1)
      (diagonalDigits (r - 2 * q - 1) (r - anchorThreshold q)) :=
    isCanonical_diagonalDigits htailLen
  unfold anchorDigits
  apply isCanonical_append hhead
  · convert htail using 1
    rw [length_anchorHeadDigits]
    omega
  · intro a ha b hb
    have hbLe := mem_diagonalDigits_le hb
    obtain ⟨j, hj, rfl⟩ :=
      mem_anchorHeadDigits (q := q) (by omega) ha
    omega

/-- The top state is the first exact anchor (`q=0`). -/
theorem lowerWindowChain_eq_anchorValue_zero
    {r : ℕ} (hr : 28 ≤ r) :
    lowerWindowChain r r = anchorValue r 0 := by
  rw [lowerWindowChain_step r r (by omega),
    lowerWindowProfile_eq_of_le le_rfl,
    lowerWindowChain_top_value,
    canonicalShadow_diagonal (show r - 6 ≤ r + 1 by omega)]
  have hidx : r + 1 + 1 - (r - 6) = 8 := by omega
  rw [hidx, show Nat.choose 8 2 = 28 by norm_num [Nat.choose_two_right]]
  unfold anchorValue anchorDigits
  simp only [anchorHeadDigits]
  rw [cascadeValue_append]
  simp only [cascadeValue_cons, cascadeValue_nil, Nat.add_zero,
    List.length_singleton, Nat.sub_zero]
  simp only [anchorThreshold_zero, Nat.mul_zero, Nat.sub_zero]
  rw [cascadeValue_diagonalDigits (show r - 28 ≤ r - 1 by omega)]
  have hsymm : (r + 2).choose r = (r + 2).choose 2 := by
    exact Nat.choose_symm_of_eq_add (by omega)
  rw [hsymm, show r + 1 + 1 = r + 2 by omega]
  have hchoose : 28 ≤ (r + 2).choose 2 := by
    have := Nat.choose_le_choose 2 (show 8 ≤ r + 2 by omega)
    norm_num [Nat.choose_two_right] at this ⊢
    exact this
  omega

/-- Shadowing the diagonal remainder produces the residual in Lemma 3.1. -/
theorem anchorTail_shadow
    {r q : ℕ} (hcurrent : anchorThreshold q ≤ r) :
    cascadeValue (r - q - 1 - (anchorHeadDigits r q).length)
        (diagonalDigits (r - 2 * q - 1) (r - anchorThreshold q)) =
      (r - 2 * q).choose 2 - anchorThreshold (q + 1) := by
  have hpos := anchorThreshold_position_bound q
  have hlen : r - anchorThreshold q ≤ r - 2 * q - 1 := by omega
  rw [length_anchorHeadDigits]
  have hindex : r - q - 1 - (q + 1) = (r - 2 * q - 1) - 1 := by omega
  rw [hindex]
  change cascadeShadowValue (r - 2 * q - 1)
      (diagonalDigits (r - 2 * q - 1) (r - anchorThreshold q)) = _
  rw [cascadeShadowValue_diagonalDigits hlen]
  have htop : r - 2 * q - 1 + 1 = r - 2 * q := by omega
  have hbottom : r - 2 * q - (r - anchorThreshold q) =
      anchorThreshold q - 2 * q := by omega
  rw [htop, hbottom, anchorThreshold_succ]

/-- Appending the next completed anchor contributes `choose (r-2q) 2`. -/
theorem anchorHeadDigits_succ_value
    {r q : ℕ} (hrq : 2 * q + 4 ≤ r) :
    cascadeValue (r - (q + 1)) (anchorHeadDigits r (q + 1)) =
      cascadeValue (r - q - 1) (anchorHeadDigits r q) +
        (r - 2 * q).choose 2 := by
  rw [anchorHeadDigits, cascadeValue_append, length_anchorHeadDigits]
  have hindex : r - (q + 1) - (q + 1) = r - 2 * q - 2 := by omega
  rw [hindex]
  simp only [cascadeValue_cons, cascadeValue_nil, Nat.add_zero]
  have hsymm : (r - 2 * q).choose (r - 2 * q - 2) =
      (r - 2 * q).choose 2 := by
    exact Nat.choose_symm (by omega)
  rw [hsymm]
  congr 1

/-- The new diagonal remainder represents `r-T_(q+1)` exactly. -/
theorem anchorTail_succ_value
    {r q : ℕ} (hnext : anchorThreshold (q + 1) ≤ r) :
    cascadeValue (r - (q + 1) - (anchorHeadDigits r (q + 1)).length)
        (diagonalDigits (r - 2 * (q + 1) - 1)
          (r - anchorThreshold (q + 1))) =
      r - anchorThreshold (q + 1) := by
  have hpos := anchorThreshold_position_bound (q + 1)
  rw [length_anchorHeadDigits]
  have hindex : r - (q + 1) - (q + 1 + 1) =
      r - 2 * (q + 1) - 1 := by omega
  rw [hindex]
  exact cascadeValue_diagonalDigits (by omega)

/-- One exact anchor shadows to the next exact anchor. -/
theorem anchorValue_step
    {r q : ℕ} (hnext : anchorThreshold (q + 1) ≤ r) :
    r + canonicalShadow (r - q) (anchorValue r q) =
      anchorValue r (q + 1) := by
  have hcurrent : anchorThreshold q ≤ r :=
    (anchorThreshold_mono q).trans hnext
  have hcanon := isCanonical_anchorDigits hcurrent
  change r + canonicalShadow (r - q)
      (cascadeValue (r - q) (anchorDigits r q)) = anchorValue r (q + 1)
  rw [canonicalShadow_eq_cascadeShadowValue hcanon rfl]
  unfold anchorValue anchorDigits
  rw [cascadeShadowValue_append, cascadeValue_append]
  rw [anchorHeadDigits_succ_value (show 2 * q + 4 ≤ r by
      have := anchorThreshold_position_bound (q + 1)
      omega)]
  rw [anchorTail_shadow hcurrent, anchorTail_succ_value hnext]
  have hhead : cascadeShadowValue (r - q) (anchorHeadDigits r q) =
      cascadeValue (r - q - 1) (anchorHeadDigits r q) := by
    rfl
  rw [hhead]
  have hbase : anchorThreshold q - 2 * q ≤ r - 2 * q := by omega
  have hchoose : anchorThreshold (q + 1) ≤ (r - 2 * q).choose 2 := by
    rw [anchorThreshold_succ]
    exact Nat.choose_le_choose 2 hbase
  have hchooseSub : (r - 2 * q).choose 2 - anchorThreshold (q + 1) +
      anchorThreshold (q + 1) = (r - 2 * q).choose 2 :=
    Nat.sub_add_cancel hchoose
  have hrSub : r - anchorThreshold (q + 1) + anchorThreshold (q + 1) = r :=
    Nat.sub_add_cancel hnext
  omega

/-- Lemma 3.1: all anchor states are exact states of the recurrence. -/
theorem lowerWindowChain_eq_anchorValue
    {r q : ℕ} (hT : anchorThreshold q ≤ r) :
    lowerWindowChain r (r - q) = anchorValue r q := by
  induction q with
  | zero =>
      simpa using lowerWindowChain_eq_anchorValue_zero
        (show 28 ≤ r by simpa using hT)
  | succ q ih =>
      have hcurrent : anchorThreshold q ≤ r :=
        (anchorThreshold_mono q).trans hT
      have hi := ih hcurrent
      have hqr : q + 1 ≤ r := by
        have := anchorThreshold_position_bound (q + 1)
        omega
      rw [show r - (q + 1) = (r - q) - 1 by omega,
        lowerWindowChain_step r ((r - q) - 1) (by omega),
        lowerWindowProfile_eq_of_le (by omega),
        show (r - q - 1) + 1 = r - q by omega,
        hi]
      exact anchorValue_step hT

/-! ### Capacity on the exact anchor segment -/

theorem anchorDigits_all_lt
    {r q : ℕ} (hT : anchorThreshold q ≤ r) :
    ∀ d ∈ anchorDigits r q, d < r + 3 := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨j, hj, rfl⟩ := mem_anchorHeadDigits
      (q := q) (by
        have := anchorThreshold_position_bound q
        omega) hd
    omega
  · have hdLe := mem_diagonalDigits_le hd
    omega

theorem anchorValue_lt_choose_r3
    {r q : ℕ} (hT : anchorThreshold q ≤ r) :
    anchorValue r q < (r + 3).choose (r - q) := by
  unfold anchorValue
  exact cascadeValue_lt_choose_of_all_lt
    (by omega) (isCanonical_anchorDigits hT) (anchorDigits_all_lt hT)

theorem anchorValue_lt_capacity
    {r q : ℕ} (hT : anchorThreshold q ≤ r) :
    anchorValue r q < (r + 4).choose (r - q) := by
  have hsmall := anchorValue_lt_choose_r3 hT
  have hposBound := anchorThreshold_position_bound q
  have hkpos : 1 ≤ r - q := by omega
  have hterm : 0 < (r + 3).choose (r - q - 1) :=
    Nat.choose_pos (by omega)
  have hp := Nat.choose_succ_succ (r + 3) (r - q - 1)
  have hindex : r - q - 1 + 1 = r - q := by omega
  simp only [Nat.succ_eq_add_one] at hp
  rw [hindex] at hp
  rw [show r + 3 + 1 = r + 4 by omega] at hp
  omega

/-- Every exact state from the top through the maximal anchor fits. -/
theorem lowerWindowChain_fit_anchor_segment
    {r t i : ℕ} (hT : anchorThreshold t ≤ r)
    (hiLower : r - t ≤ i) (hiUpper : i ≤ r + 1) :
    lowerWindowChain r i ≤ (r + 4).choose i := by
  by_cases hitop : i = r + 1
  · subst i
    rw [lowerWindowChain_top_value]
    have hbase : (r + 2).choose (r + 1) ≤ (r + 4).choose (r + 1) :=
      Nat.choose_le_choose (r + 1) (by omega)
    rw [show (r + 2).choose (r + 1) = r + 2 by
      exact Nat.choose_succ_self_right (r + 1)] at hbase
    omega
  · have hir : i ≤ r := by omega
    let q := r - i
    have hq : q ≤ t := by
      dsimp [q]
      omega
    have hTq : anchorThreshold q ≤ r :=
      (monotone_anchorThreshold hq).trans hT
    have hiq : r - q = i := by
      dsimp [q]
      omega
    rw [← hiq, lowerWindowChain_eq_anchorValue hTq]
    exact (anchorValue_lt_capacity hTq).le

/-! ### The additional completed anchor from Section 4 -/

/-- The rounded state (4.1), with the final old remainder completed. -/
def completedAnchorValue (r t : ℕ) : ℕ :=
  cascadeValue (r - t - 1) (anchorHeadDigits r (t + 1))

/-- Descending once past the maximal exact anchor is bounded by (4.1). -/
theorem lowerWindowChain_le_completedAnchor
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    lowerWindowChain r (r - t - 1) ≤ completedAnchorValue r t := by
  have hT := ht.2.1
  have hpos := anchorThreshold_position_bound t
  rw [lowerWindowChain_step r (r - t - 1) (by omega),
    lowerWindowProfile_eq_of_le (by omega),
    show r - t - 1 + 1 = r - t by omega,
    lowerWindowChain_eq_anchorValue hT]
  have hcanon := isCanonical_anchorDigits hT
  change r + canonicalShadow (r - t)
      (cascadeValue (r - t) (anchorDigits r t)) ≤ completedAnchorValue r t
  rw [canonicalShadow_eq_cascadeShadowValue hcanon rfl]
  unfold anchorDigits completedAnchorValue
  rw [cascadeShadowValue_append, anchorTail_shadow hT]
  have hheadSucc := anchorHeadDigits_succ_value
    (r := r) (q := t) (show 2 * t + 4 ≤ r by
      have hlower := anchorThreshold_lower t ht.1
      omega)
  rw [show r - (t + 1) = r - t - 1 by omega] at hheadSucc
  rw [hheadSucc]
  have hhead : cascadeShadowValue (r - t) (anchorHeadDigits r t) =
      cascadeValue (r - t - 1) (anchorHeadDigits r t) := by rfl
  rw [hhead]
  have hbase : anchorThreshold t - 2 * t ≤ r - 2 * t := by omega
  have hnextCap : anchorThreshold (t + 1) ≤ (r - 2 * t).choose 2 := by
    rw [anchorThreshold_succ]
    exact Nat.choose_le_choose 2 hbase
  have hsub : (r - 2 * t).choose 2 - anchorThreshold (t + 1) +
      anchorThreshold (t + 1) = (r - 2 * t).choose 2 :=
    Nat.sub_add_cancel hnextCap
  have hrt : 2 * t ≤ r := by omega
  have hrDecomp : r - 2 * t + 2 * t = r := Nat.sub_add_cancel hrt
  have hrNext : r < anchorThreshold (t + 1) := ht.2.2
  omega

theorem completedAnchorValue_lt_capacity
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    completedAnchorValue r t < (r + 4).choose (r - t - 1) := by
  have hlower := anchorThreshold_lower t ht.1
  have hTr := ht.2.1
  have hcanon0 := isCanonical_anchorHeadDigits
    (r := r) (q := t + 1) (show 2 * (t + 1) + 2 ≤ r by omega)
  have hcanon : IsCanonical (r - t - 1) (anchorHeadDigits r (t + 1)) := by
    simpa only [show r - (t + 1) = r - t - 1 by omega] using hcanon0
  have hall : ∀ d ∈ anchorHeadDigits r (t + 1), d < r + 3 := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := mem_anchorHeadDigits
      (q := t + 1) (by omega) hd
    omega
  have hsmall : completedAnchorValue r t <
      (r + 3).choose (r - t - 1) := by
    unfold completedAnchorValue
    exact cascadeValue_lt_choose_of_all_lt (by omega) hcanon hall
  have hkpos : 1 ≤ r - t - 1 := by omega
  have hterm : 0 < (r + 3).choose (r - t - 2) :=
    Nat.choose_pos (by omega)
  have hp := Nat.choose_succ_succ (r + 3) (r - t - 2)
  simp only [Nat.succ_eq_add_one] at hp
  rw [show r - t - 2 + 1 = r - t - 1 by omega,
    show r + 3 + 1 = r + 4 by omega] at hp
  omega

end Erdos776.Uniform


/-!
# Finite supersolution segments

This module packages a bounded interval of the lower-window supersolution.
It lets the mathematical blocks of the construction be proved in their
natural parameters and then stitched at a common endpoint.
-/

namespace Erdos776.Uniform

open Erdos776.KruskalKatona

def HasEnvelopeSegment
    (r lo hi bottom top : ℕ) : Prop :=
  ∃ V : ℕ → ℕ,
    V lo = bottom ∧
    V hi = top ∧
    (∀ i, lo ≤ i → i < hi →
      r + canonicalShadow (i + 1) (V (i + 1)) ≤ V i) ∧
    ∀ i, lo ≤ i → i ≤ hi → V i ≤ (r + 4).choose i

/-- Reparameterize a segment by its distance below the top level. -/
theorem hasEnvelopeSegment_of_descent
    {r hi len : ℕ} {f : ℕ → ℕ}
    (hlen : len ≤ hi)
    (hstep : ∀ L, L < len →
      r + canonicalShadow (hi - L) (f L) ≤ f (L + 1))
    (hcap : ∀ L, L ≤ len → f L ≤ (r + 4).choose (hi - L)) :
    HasEnvelopeSegment r (hi - len) hi (f len) (f 0) := by
  let V : ℕ → ℕ := fun i => f (hi - i)
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · dsimp [V]
    rw [Nat.sub_sub_self hlen]
  · simp [V]
  · intro i hlo hhi
    let L := hi - (i + 1)
    have hLlt : L < len := by
      dsimp [L]
      omega
    have hiL : hi - L = i + 1 := by
      dsimp [L]
      omega
    have hiPred : hi - i = L + 1 := by
      dsimp [L]
      omega
    have hLdef : hi - (i + 1) = L := rfl
    dsimp [V]
    rw [hLdef, hiPred]
    rw [← hiL]
    exact hstep L hLlt
  · intro i hlo hhi
    let L := hi - i
    have hL : L ≤ len := by
      dsimp [L]
      omega
    have hiL : hi - L = i := by
      dsimp [L]
      omega
    dsimp [V]
    change f L ≤ (r + 4).choose i
    rw [← hiL]
    exact hcap L hL

/-- Stitch a lower segment to a higher one at their common state. -/
theorem HasEnvelopeSegment.stitch
    {r lo mid hi bottom seam top : ℕ}
    (hlow : HasEnvelopeSegment r lo mid bottom seam)
    (hhigh : HasEnvelopeSegment r mid hi seam top)
    (hlomid : lo ≤ mid) (hmidhi : mid < hi) :
    HasEnvelopeSegment r lo hi bottom top := by
  let Vlow := hlow.choose
  let Vhigh := hhigh.choose
  let V : ℕ → ℕ := fun i => if i ≤ mid then Vlow i else Vhigh i
  have hlowSpec := hlow.choose_spec
  have hhighSpec := hhigh.choose_spec
  have hlowBottom : Vlow lo = bottom := hlowSpec.1
  have hlowSeam : Vlow mid = seam := hlowSpec.2.1
  have hhighSeam : Vhigh mid = seam := hhighSpec.1
  have hhighTop : Vhigh hi = top := hhighSpec.2.1
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · simp [V, hlomid, hlowBottom]
  · have hnot : ¬hi ≤ mid := by omega
    simp [V, hnot, hhighTop]
  · intro i hlo hhi
    by_cases hilow : i < mid
    · have hiMid : i ≤ mid := by omega
      have hisMid : i + 1 ≤ mid := by omega
      simpa [V, hiMid, hisMid] using hlowSpec.2.2.1 i hlo hilow
    · by_cases hieq : i = mid
      · subst i
        have hstep := hhighSpec.2.2.1 mid le_rfl hmidhi
        have hstep' : r + canonicalShadow (mid + 1) (Vhigh (mid + 1)) ≤
            Vhigh mid := hstep
        have hnext : ¬mid + 1 ≤ mid := by omega
        simp only [V, if_pos le_rfl, if_neg hnext]
        rw [hlowSeam]
        rw [hhighSeam] at hstep'
        exact hstep'
      · have hmidlt : mid < i := by omega
        have hiNot : ¬i ≤ mid := by omega
        have hisNot : ¬i + 1 ≤ mid := by omega
        simpa [V, hiNot, hisNot] using
          hhighSpec.2.2.1 i (by omega) hhi
  · intro i hlo hhi
    by_cases hiMid : i ≤ mid
    · simp only [V, if_pos hiMid]
      exact hlowSpec.2.2.2 i hlo hiMid
    · simp only [V, if_neg hiMid]
      exact hhighSpec.2.2.2 i (by omega) hhi

end Erdos776.Uniform


/-!
# The scalar bottom collapse

This file isolates Section 10.  It proves the small residual recurrence and
its terminal value independently of the phase construction that feeds it.
-/

namespace Erdos776.Uniform

open Erdos776.KruskalKatona

theorem choose_two_mul_gt_sq {q : ℕ} (hq : 2 ≤ q) :
    q ^ 2 < (2 * q).choose 2 := by
  have hchoose : (2 * q).choose 2 = q * (2 * q - 1) := by
    rw [Nat.choose_two_right]
    calc
      2 * q * (2 * q - 1) / 2 =
          2 * (q * (2 * q - 1)) / 2 := by
            apply congrArg (fun n : ℕ => n / 2)
            simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = q * (2 * q - 1) := Nat.mul_div_cancel_left _ (by omega)
  rw [hchoose, pow_two]
  have hsplit : 2 * q - 1 = q + (q - 1) := by omega
  rw [hsplit, Nat.mul_add]
  have hpositive : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
  omega

theorem cascadeShadowValue_two_le
    {q : ℕ} {digits : List ℕ}
    (hlen : digits.length ≤ 2)
    (hall : ∀ d ∈ digits, d < 2 * q) :
    cascadeShadowValue 2 digits ≤ 2 * q := by
  cases digits with
  | nil => simp
  | cons a tail =>
      cases tail with
      | nil =>
          have ha := hall a List.mem_cons_self
          simp [cascadeShadowValue, cascadeValue, Nat.choose_one_right]
          omega
      | cons b tail =>
          cases tail with
          | nil =>
              have ha := hall a List.mem_cons_self
              simp [cascadeShadowValue, cascadeValue, Nat.choose_one_right]
              omega
          | cons c tail => simp at hlen

/-- The estimate on `∂₂` used in the invariant `z_q ≤ q²`. -/
theorem canonicalShadow_two_le_two_mul
    {q m : ℕ} (hq : 2 ≤ q) (hm : m ≤ q ^ 2) :
    canonicalShadow 2 m ≤ 2 * q := by
  have hmLt : m < (2 * q).choose 2 :=
    hm.trans_lt (choose_two_mul_gt_sq hq)
  unfold canonicalShadow
  apply cascadeShadowValue_two_le
  · exact (isCanonical_canonicalDigits (k := 2) (m := m) (by omega)).length_le
  · exact canonicalDigits_all_lt (k := 2) (m := m) (A := 2 * q)
      (by omega) hmLt

/-! Fixed two-shadow values used at the bottom of the induction. -/

theorem canonicalShadow_two_five : canonicalShadow 2 5 = 4 := by
  rw [canonicalShadow_eq_cascadeShadowValue
    (digits := [3, 2]) (by norm_num [IsCanonical])
    (by norm_num [cascadeValue, Nat.choose])]
  norm_num [cascadeShadowValue, cascadeValue, Nat.choose]

theorem canonicalShadow_two_three : canonicalShadow 2 3 = 3 := by
  rw [show 3 = (3 : ℕ).choose 2 by norm_num [Nat.choose],
    canonicalShadow_choose (by omega) (by omega)]
  norm_num

theorem canonicalShadow_two_four : canonicalShadow 2 4 = 4 := by
  rw [canonicalShadow_eq_cascadeShadowValue
    (digits := [3, 1]) (by norm_num [IsCanonical])
    (by norm_num [cascadeValue, Nat.choose])]
  norm_num [cascadeShadowValue, cascadeValue, Nat.choose]

theorem canonicalShadow_two_six : canonicalShadow 2 6 = 4 := by
  rw [show 6 = (4 : ℕ).choose 2 by norm_num [Nat.choose],
    canonicalShadow_choose (by omega) (by omega)]
  norm_num

theorem canonicalShadow_two_seven : canonicalShadow 2 7 = 5 := by
  rw [canonicalShadow_eq_cascadeShadowValue
    (digits := [4, 1]) (by norm_num [IsCanonical])
    (by norm_num [cascadeValue, Nat.choose])]
  norm_num [cascadeShadowValue, cascadeValue, Nat.choose]

theorem canonicalShadow_two_eight : canonicalShadow 2 8 = 5 := by
  rw [canonicalShadow_eq_cascadeShadowValue
    (digits := [4, 2]) (by norm_num [IsCanonical])
    (by norm_num [cascadeValue, Nat.choose])]
  norm_num [cascadeShadowValue, cascadeValue, Nat.choose]

theorem canonicalShadow_two_nine : canonicalShadow 2 9 = 5 := by
  rw [canonicalShadow_eq_cascadeShadowValue
    (digits := [4, 3]) (by norm_num [IsCanonical])
    (by norm_num [cascadeValue, Nat.choose])]
  norm_num [cascadeShadowValue, cascadeValue, Nat.choose]

theorem canonicalShadow_two_eleven : canonicalShadow 2 11 = 6 := by
  rw [canonicalShadow_eq_cascadeShadowValue
    (digits := [5, 1]) (by norm_num [IsCanonical])
    (by norm_num [cascadeValue, Nat.choose])]
  norm_num [cascadeShadowValue, cascadeValue, Nat.choose]

theorem canonicalShadow_two_twelve : canonicalShadow 2 12 = 6 := by
  rw [canonicalShadow_eq_cascadeShadowValue
    (digits := [5, 2]) (by norm_num [IsCanonical])
    (by norm_num [cascadeValue, Nat.choose])]
  norm_num [cascadeShadowValue, cascadeValue, Nat.choose]

theorem canonicalShadow_two_fourteen : canonicalShadow 2 14 = 6 := by
  rw [canonicalShadow_eq_cascadeShadowValue
    (digits := [5, 4]) (by norm_num [IsCanonical])
    (by norm_num [cascadeValue, Nat.choose])]
  norm_num [cascadeShadowValue, cascadeValue, Nat.choose]

theorem canonicalShadow_two_sixteen : canonicalShadow 2 16 = 7 := by
  rw [canonicalShadow_eq_cascadeShadowValue
    (digits := [6, 1]) (by norm_num [IsCanonical])
    (by norm_num [cascadeValue, Nat.choose])]
  norm_num [cascadeShadowValue, cascadeValue, Nat.choose]

theorem canonicalShadow_two_twenty : canonicalShadow 2 20 = 7 := by
  rw [canonicalShadow_eq_cascadeShadowValue
    (digits := [6, 5]) (by norm_num [IsCanonical])
    (by norm_num [cascadeValue, Nat.choose])]
  norm_num [cascadeShadowValue, cascadeValue, Nat.choose]

theorem canonicalShadow_two_thirtySix : canonicalShadow 2 36 = 9 := by
  rw [show 36 = (9 : ℕ).choose 2 by norm_num [Nat.choose],
    canonicalShadow_choose (by omega) (by omega)]
  norm_num

/-- Run the recurrence downward for a prescribed number of steps. -/
def scalarDescent (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 =>
      let q := t - d
      2 * q - 1 + canonicalShadow 2 (scalarDescent t d)

/-- `z_q`, with `z_t=0`. -/
def scalarResidual (t q : ℕ) : ℕ := scalarDescent t (t - q)

@[simp] theorem scalarResidual_top (t : ℕ) : scalarResidual t t = 0 := by
  simp [scalarResidual, scalarDescent]

theorem scalarResidual_step
    {t q : ℕ} (hq : 1 ≤ q) (hqt : q ≤ t) :
    scalarResidual t (q - 1) =
      2 * q - 1 + canonicalShadow 2 (scalarResidual t q) := by
  unfold scalarResidual
  rw [show t - (q - 1) = (t - q) + 1 by omega]
  simp only [scalarDescent]
  rw [show t - (t - q) = q by omega]

/-- The quadratic invariant from Lemma 10.2. -/
theorem scalarResidual_le_sq
    {t q : ℕ} (hq : 6 ≤ q) (hqt : q ≤ t) :
    scalarResidual t q ≤ q ^ 2 := by
  apply Erdos776.decreasingInduction'
      (P := fun k => scalarResidual t k ≤ k ^ 2)
      (m := q) (n := t) ?_ hqt
  · simp
  · intro k hkt hqk ih
    have hk6 : 6 ≤ k := hq.trans hqk
    have hk1t : k + 1 ≤ t := by omega
    rw [show k = (k + 1) - 1 by omega,
      scalarResidual_step (show 1 ≤ k + 1 by omega) hk1t]
    have hshadow := canonicalShadow_two_le_two_mul
      (q := k + 1) (m := scalarResidual t (k + 1)) (by omega) ih
    have hmul : 6 * k ≤ k ^ 2 := by
      rw [pow_two]
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left k hk6
    have hsquare : 2 * (k + 1) - 1 + 2 * (k + 1) ≤ k ^ 2 := by
      omega
    exact (Nat.add_le_add_left hshadow (2 * (k + 1) - 1)).trans hsquare

theorem scalarResidual_two_bounds
    {t : ℕ} (ht : 3 ≤ t) :
    5 ≤ scalarResidual t 2 ∧ scalarResidual t 2 ≤ 11 := by
  constructor
  · rw [show 2 = 3 - 1 by omega, scalarResidual_step (q := 3) (by omega) ht]
    omega
  · by_cases ht3 : t = 3
    · subst t
      norm_num [scalarResidual, scalarDescent, canonicalShadow_two_five,
        canonicalShadow_two_three]
    by_cases ht4 : t = 4
    · subst t
      norm_num [scalarResidual, scalarDescent, canonicalShadow_two_seven,
        canonicalShadow_two_three]
    by_cases ht5 : t = 5
    · subst t
      norm_num [scalarResidual, scalarDescent, canonicalShadow_two_nine,
        canonicalShadow_two_twelve, canonicalShadow_two_five,
        canonicalShadow_two_three]
    have ht6 : 6 ≤ t := by omega
    have hz6 := scalarResidual_le_sq (t := t) (q := 6) (by omega) ht6
    have hs6 := canonicalShadow_mono 2 (by omega) hz6
    rw [show (6 : ℕ) ^ 2 = 36 by norm_num,
      canonicalShadow_two_thirtySix] at hs6
    have hz5 : scalarResidual t 5 ≤ 20 := by
      rw [show 5 = 6 - 1 by omega,
        scalarResidual_step (q := 6) (by omega) ht6]
      omega
    have hs5 := canonicalShadow_mono 2 (by omega) hz5
    rw [canonicalShadow_two_twenty] at hs5
    have hz4 : scalarResidual t 4 ≤ 16 := by
      rw [show 4 = 5 - 1 by omega,
        scalarResidual_step (q := 5) (by omega) (by omega)]
      omega
    have hs4 := canonicalShadow_mono 2 (by omega) hz4
    rw [canonicalShadow_two_sixteen] at hs4
    have hz3 : scalarResidual t 3 ≤ 14 := by
      rw [show 3 = 4 - 1 by omega,
        scalarResidual_step (q := 4) (by omega) (by omega)]
      omega
    have hs3 := canonicalShadow_mono 2 (by omega) hz3
    rw [canonicalShadow_two_fourteen] at hs3
    rw [show 2 = 3 - 1 by omega,
      scalarResidual_step (q := 3) (by omega) (by omega)]
    omega

theorem canonicalShadow_two_eq_five_of_range
    {m : ℕ} (hlower : 7 ≤ m) (hupper : m ≤ 9) :
    canonicalShadow 2 m = 5 := by
  have hm : m = 7 ∨ m = 8 ∨ m = 9 := by omega
  rcases hm with rfl | rfl | rfl
  · exact canonicalShadow_two_seven
  · exact canonicalShadow_two_eight
  · exact canonicalShadow_two_nine

/-- Lemma 10.2, including the exceptional first two anchor indices. -/
theorem scalarResidual_zero (t : ℕ) (ht : 1 ≤ t) :
    scalarResidual t 0 = if t = 1 then 1 else if t = 2 then 4 else 6 := by
  by_cases ht1 : t = 1
  · subst t
    simp [scalarResidual, scalarDescent]
  by_cases ht2 : t = 2
  · subst t
    simp [scalarResidual, scalarDescent, canonicalShadow_two_three]
  have ht3 : 3 ≤ t := by omega
  have hz2 := scalarResidual_two_bounds ht3
  have hshadowLower := canonicalShadow_mono 2 (by omega) hz2.1
  have hshadowUpper := canonicalShadow_mono 2 (by omega) hz2.2
  rw [canonicalShadow_two_five] at hshadowLower
  rw [canonicalShadow_two_eleven] at hshadowUpper
  have hz1 : 7 ≤ scalarResidual t 1 ∧ scalarResidual t 1 ≤ 9 := by
    rw [show 1 = 2 - 1 by omega,
      scalarResidual_step (q := 2) (by omega) (by omega)]
    exact ⟨by omega, by omega⟩
  have hs1 := canonicalShadow_two_eq_five_of_range hz1.1 hz1.2
  rw [show 0 = 1 - 1 by omega,
    scalarResidual_step (q := 1) (by omega) (by omega), hs1]
  simp [ht1, ht2]

end Erdos776.Uniform


/-!
# The final two lower-window levels

This is Section 11.  It turns the three possible terminal scalar residuals
into the exact level-three and level-two supersolution states.
-/

namespace Erdos776.Uniform

open Erdos776.KruskalKatona

/-- `F₀(z)` at level four. -/
def finalFourState (r z : ℕ) : ℕ :=
  (r + 2).choose 4 + (r + 1).choose 3 + z

/-- The general level-four to level-three identity (11.1). -/
theorem finalFourState_step
    {r z : ℕ} (hr : 6 ≤ r) (hz : z ≤ 6) (hzpos : 1 ≤ z) :
    r + canonicalShadow 4 (finalFourState r z) =
      (r + 3).choose 3 + (canonicalShadow 2 z - 1) := by
  have hzCap : z < (r + 1).choose 2 := by
    have hcap : 10 ≤ (r + 1).choose 2 := by
      have hmono := Nat.choose_le_choose 2 (show 5 ≤ r + 1 by omega)
      norm_num at hmono
      exact hmono
    omega
  have hinnerCap : (r + 1).choose 3 + z < (r + 2).choose 3 := by
    have hp := Nat.choose_succ_succ (r + 1) 2
    simpa only [Nat.succ_eq_add_one, ← hp] using (show
      (r + 1).choose 3 + z <
        (r + 1).choose 2 + (r + 1).choose 3 by omega)
  have hshell4 := canonicalShadow_add_shell
    (B := r + 2) (k := 4) (x := (r + 1).choose 3 + z)
    (by omega) (by omega) hinnerCap
  have hshell3 := canonicalShadow_add_shell
    (B := r + 1) (k := 3) (x := z)
    (by omega) (by omega) hzCap
  have hshell4' : canonicalShadow 4
      ((r + 2).choose 4 + ((r + 1).choose 3 + z)) =
      (r + 2).choose 3 + canonicalShadow 3 ((r + 1).choose 3 + z) := by
    simpa using hshell4
  have hshell3' : canonicalShadow 3 ((r + 1).choose 3 + z) =
      (r + 1).choose 2 + canonicalShadow 2 z := by
    simpa using hshell3
  unfold finalFourState
  rw [show (r + 2).choose 4 + (r + 1).choose 3 + z =
      (r + 2).choose 4 + ((r + 1).choose 3 + z) by omega,
    hshell4', hshell3']
  have hp1 : (r + 2).choose 2 = r + 1 + (r + 1).choose 2 := by
    simpa only [Nat.succ_eq_add_one, Nat.choose_one_right,
      show r + 1 + 1 = r + 2 by omega] using
        Nat.choose_succ_succ (r + 1) 1
  have hp2 : (r + 3).choose 3 =
      (r + 2).choose 2 + (r + 2).choose 3 := by
    simpa only [Nat.succ_eq_add_one,
      show r + 2 + 1 = r + 3 by omega] using
        Nat.choose_succ_succ (r + 2) 2
  have hshadowPos := canonicalShadow_pos (k := 2) (m := z) (by omega) hzpos
  have hshadowSub : canonicalShadow 2 z - 1 + 1 = canonicalShadow 2 z :=
    Nat.sub_add_cancel hshadowPos
  omega

theorem finalFourState_scalar_step
    {r t : ℕ} (hr : 6 ≤ r) (ht : 1 ≤ t) :
    r + canonicalShadow 4 (finalFourState r (scalarResidual t 0)) =
      if t = 1 then (r + 3).choose 3 + 1
      else (r + 3).choose 3 + 3 := by
  have hz := scalarResidual_zero t ht
  by_cases ht1 : t = 1
  · subst t
    have hz1 : scalarResidual 1 0 = 1 := by simpa using hz
    rw [hz1, finalFourState_step hr (by omega) (by omega)]
    simp [canonicalShadow_one]
  · simp only [if_neg ht1] at hz ⊢
    by_cases ht2 : t = 2
    · subst t
      have hz2 : scalarResidual 2 0 = 4 := by simpa using hz
      rw [hz2, finalFourState_step hr (by omega) (by omega),
        canonicalShadow_two_four]
    · have hz6 : scalarResidual t 0 = 6 := by simpa [ht2] using hz
      rw [hz6, finalFourState_step hr (by omega) (by omega),
        canonicalShadow_two_six]

/-- The last shadow is one below capacity for `t=1`, and tight thereafter. -/
theorem finalThreeState_step
    {r d : ℕ} (hr : 6 ≤ r) (hd : d = 1 ∨ d = 3) :
    r + canonicalShadow 3 ((r + 3).choose 3 + d) =
      if d = 1 then (r + 4).choose 2 - 1 else (r + 4).choose 2 := by
  have hdCap : d < (r + 3).choose 2 := by
    have hcap : 6 ≤ (r + 3).choose 2 := by
      have hmono := Nat.choose_le_choose 2 (show 4 ≤ r + 3 by omega)
      norm_num at hmono
      exact hmono
    rcases hd with rfl | rfl <;> omega
  have hp : (r + 4).choose 2 = r + 3 + (r + 3).choose 2 := by
    simpa only [Nat.succ_eq_add_one, Nat.choose_one_right,
      show r + 3 + 1 = r + 4 by omega] using
        Nat.choose_succ_succ (r + 3) 1
  rcases hd with rfl | rfl
  · change r + canonicalShadow 3 ((r + 3).choose 3 + 1) =
      (r + 4).choose 2 - 1
    have hshell := canonicalShadow_add_shell
      (B := r + 3) (k := 3) (x := 1)
      (by omega) (by omega) hdCap
    have hshell' : canonicalShadow 3 ((r + 3).choose 3 + 1) =
        (r + 3).choose 2 + canonicalShadow 2 1 := by
      simpa using hshell
    rw [hshell', canonicalShadow_one 2 (by omega)]
    have hpSub : (r + 4).choose 2 - 1 =
        r + 2 + (r + 3).choose 2 := by omega
    rw [hpSub]
    omega
  · change r + canonicalShadow 3 ((r + 3).choose 3 + 3) =
      (r + 4).choose 2
    have hshell := canonicalShadow_add_shell
      (B := r + 3) (k := 3) (x := 3)
      (by omega) (by omega) hdCap
    have hshell' : canonicalShadow 3 ((r + 3).choose 3 + 3) =
        (r + 3).choose 2 + canonicalShadow 2 3 := by
      simpa using hshell
    rw [hshell', canonicalShadow_two_three]
    rw [hp]
    omega

theorem finalScalar_bottom
    {r t : ℕ} (hr : 6 ≤ r) (_ht : 1 ≤ t) :
    let E3 := if t = 1 then (r + 3).choose 3 + 1
      else (r + 3).choose 3 + 3
    r + canonicalShadow 3 E3 =
      if t = 1 then (r + 4).choose 2 - 1 else (r + 4).choose 2 := by
  dsimp only
  by_cases ht1 : t = 1
  · simp only [ht1, if_pos]
    exact finalThreeState_step hr (Or.inl rfl)
  · simp only [ht1, if_false]
    exact finalThreeState_step hr (Or.inr rfl)

end Erdos776.Uniform


/-!
# Parameters of the doubling-phase segment

This file formalizes the integer `K` selected in Section 5 and the resulting
lower bounds on the tower stones.  In particular, `phaseCount` is selected by
least-number search; it is not a separately computed parameter.
-/

namespace Erdos776.Uniform

/-- The elementary exponential estimate used to show that a phase count exists. -/
theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      omega

/-- Some power of two, after scaling by the positive phase width, exceeds `r/4`. -/
theorem exists_phaseCount_exponent (r t : ℕ) :
    ∃ K, r / 4 < phaseWidth t * 2 ^ K := by
  let x := r / 4
  refine ⟨x + 1, ?_⟩
  have hpow := succ_le_two_pow (x + 1)
  have hwidth : 1 ≤ phaseWidth t := by simp [phaseWidth]
  have hmul := Nat.mul_le_mul_right (2 ^ (x + 1)) hwidth
  dsimp [x] at hpow ⊢
  have hscaled : 2 ^ (r / 4 + 1) ≤
      phaseWidth t * 2 ^ (r / 4 + 1) := by
    simpa [Nat.mul_comm] using hmul
  omega

/-- The least `K` for which `r/4 < c 2^K`. -/
noncomputable def phaseCount (r t : ℕ) : ℕ :=
  Nat.find (exists_phaseCount_exponent r t)

theorem phaseCount_upper (r t : ℕ) :
    r / 4 < phaseWidth t * 2 ^ phaseCount r t := by
  exact Nat.find_spec (exists_phaseCount_exponent r t)

/-- The two inequalities selecting `K` in (5.1), together with positivity. -/
def IsPhaseCount (r t K : ℕ) : Prop :=
  1 ≤ K ∧
    phaseWidth t * 2 ^ (K - 1) ≤ r / 4 ∧
    r / 4 < phaseWidth t * 2 ^ K

theorem phaseCount_spec_of_width_le
    {r t : ℕ} (hwidth : phaseWidth t ≤ r / 4) :
    IsPhaseCount r t (phaseCount r t) := by
  have hupper := phaseCount_upper r t
  have hpos : 1 ≤ phaseCount r t := by
    by_contra hnot
    have hzero : phaseCount r t = 0 := by omega
    rw [hzero] at hupper
    simp only [pow_zero, Nat.mul_one] at hupper
    omega
  have hminimal : ¬ r / 4 <
      phaseWidth t * 2 ^ (phaseCount r t - 1) := by
    have hlt : phaseCount r t - 1 < phaseCount r t := by omega
    simpa only [phaseCount] using
      (Nat.find_min (exists_phaseCount_exponent r t) hlt)
  exact ⟨hpos, Nat.le_of_not_gt hminimal, hupper⟩

theorem phaseWidth_le_quarter
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    phaseWidth t ≤ r / 4 := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 4)).2
  have h64 := sixtyFour_mul_phaseWidth_le ht
  omega

/-- Under the maximal-anchor hypotheses, the least exponent satisfies `K ≥ 5`. -/
theorem five_le_phaseCount
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    5 ≤ phaseCount r t := by
  have hspec := phaseCount_spec_of_width_le (phaseWidth_le_quarter ht)
  by_contra hnot
  have hK4 : phaseCount r t ≤ 4 := by omega
  have hpow : 2 ^ phaseCount r t ≤ 2 ^ 4 :=
    pow_le_pow_right' (by omega) hK4
  have hscaled : phaseWidth t * 2 ^ phaseCount r t ≤
      phaseWidth t * 2 ^ 4 := Nat.mul_le_mul_left _ hpow
  have hquarter : 16 * phaseWidth t ≤ r / 4 := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 4)).2
    have h64 := sixtyFour_mul_phaseWidth_le ht
    omega
  have hscaled' : phaseWidth t * 2 ^ phaseCount r t ≤
      16 * phaseWidth t := by
    norm_num at hscaled ⊢
    simpa [Nat.mul_comm] using hscaled
  have := hscaled'.trans hquarter
  have hupper := hspec.2.2
  omega

theorem phaseCount_spec
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    IsPhaseCount r t (phaseCount r t) :=
  phaseCount_spec_of_width_le (phaseWidth_le_quarter ht)

/-- For every ordinary phase, the tower stone remains above `3r/4`. -/
theorem towerStone_phase_lower
    {r t j : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t) :
    3 * r / 4 + 1 ≤ towerStone r t j := by
  have hspec := phaseCount_spec ht
  have hexp : j - 1 ≤ phaseCount r t - 1 := by omega
  have hpow : 2 ^ (j - 1) ≤ 2 ^ (phaseCount r t - 1) :=
    pow_le_pow_right' (by omega) hexp
  have hdist : phaseWidth t * 2 ^ (j - 1) ≤ r / 4 :=
    (Nat.mul_le_mul_left _ hpow).trans hspec.2.1
  unfold towerStone
  omega

/-- The first stone after the ordinary phases is still above `r/2`. -/
theorem towerStone_after_phases_lower
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    r / 2 + 1 ≤ towerStone r t (phaseCount r t + 1) := by
  have hspec := phaseCount_spec ht
  have hK : 1 ≤ phaseCount r t := hspec.1
  have hpow : 2 ^ phaseCount r t =
      2 * 2 ^ (phaseCount r t - 1) := by
    conv_lhs => rw [show phaseCount r t = phaseCount r t - 1 + 1 by omega,
      pow_succ]
    omega
  have hdist : phaseWidth t * 2 ^ phaseCount r t ≤ r / 2 := by
    have hlower := hspec.2.1
    calc
      phaseWidth t * 2 ^ phaseCount r t =
          2 * (phaseWidth t * 2 ^ (phaseCount r t - 1)) := by
        rw [hpow]
        ac_rfl
      _ ≤ 2 * (r / 4) := Nat.mul_le_mul_left 2 hlower
      _ ≤ r / 2 := by omega
  simp only [towerStone, show phaseCount r t + 1 - 1 = phaseCount r t by omega]
  omega

end Erdos776.Uniform


/-!
# Positions and birth levels of the ordinary phases

This file formalizes (5.4)--(5.8).  Phase numbers are one-based.  The value
at index zero is defined to agree with phase one only so that the recursive
definition is total; all mathematical statements below use `1 ≤ j`.
-/

namespace Erdos776.Uniform

/-- The active top position `u_j`. -/
def phaseTop (r t : ℕ) : ℕ → ℕ
  | 0 => anchorN r t - 4
  | 1 => anchorN r t - 4
  | 2 =>
      let u := anchorN r t - 4
      u - (u - 5) / 2 - 2
  | j + 3 => (phaseTop r t (j + 2) + 1) / 2

@[simp] theorem phaseTop_zero (r t : ℕ) :
    phaseTop r t 0 = anchorN r t - 4 := rfl

@[simp] theorem phaseTop_one (r t : ℕ) :
    phaseTop r t 1 = anchorN r t - 4 := rfl

@[simp] theorem phaseTop_two (r t : ℕ) :
    phaseTop r t 2 =
      (anchorN r t - 4) - ((anchorN r t - 4) - 5) / 2 - 2 := rfl

/-- The number `ell_j` of in-phase extensions. -/
def phaseExtensionCount (r t j : ℕ) : ℕ :=
  if j = 1 then (phaseTop r t j - 5) / 2
  else (phaseTop r t j - 4) / 2

theorem phaseTop_one_eq_width
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    phaseTop r t 1 = r - phaseWidth t - 1 := by
  have h64 := sixtyFour_mul_phaseWidth_le ht
  simp [phaseTop, anchorN, phaseWidth] at h64 ⊢
  omega

theorem five_le_phaseTop_one
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    5 ≤ phaseTop r t 1 := by
  rw [phaseTop_one_eq_width ht]
  have h64 := sixtyFour_mul_phaseWidth_le ht
  have hc : 3 ≤ phaseWidth t := by simp [phaseWidth]
  omega

/-- Apart from the exceptional first transition, `u_{j+1}=ceil(u_j/2)`. -/
theorem phaseTop_succ_eq_ceil
    {r t j : ℕ} (hj : 2 ≤ j) :
    phaseTop r t (j + 1) = (phaseTop r t j + 1) / 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 2 + j + 1 = j + 3 by omega,
    show 2 + j = j + 2 by omega]
  rfl

/-- The recurrence in (5.6), including the exceptional definition of `ell_1`. -/
theorem phaseTop_succ_eq_sub
    {r t j : ℕ} (hj : 1 ≤ j) (hu : 4 ≤ phaseTop r t j) :
    phaseTop r t (j + 1) =
      phaseTop r t j - phaseExtensionCount r t j - 2 := by
  by_cases hj1 : j = 1
  · subst j
    rw [show 1 + 1 = 2 by omega, phaseTop_two, phaseTop_one]
    simp [phaseExtensionCount]
  · have hj2 : 2 ≤ j := by omega
    rw [phaseTop_succ_eq_ceil hj2]
    simp only [phaseExtensionCount, if_neg hj1]
    omega

/-- Every phase transition is at least a halving. -/
theorem phaseTop_le_two_mul_succ
    {r t j : ℕ} (ht : IsMaximalAnchorIndex r t) (hj : 1 ≤ j) :
    phaseTop r t j ≤ 2 * phaseTop r t (j + 1) := by
  by_cases hj1 : j = 1
  · subst j
    have hu := five_le_phaseTop_one ht
    rw [show 1 + 1 = 2 by omega, phaseTop_two, phaseTop_one]
    rw [phaseTop_one] at hu
    omega
  · have hj2 : 2 ≤ j := by omega
    rw [phaseTop_succ_eq_ceil hj2]
    omega

/-- The rounding error in a phase transition is at most two. -/
theorem two_mul_phaseTop_succ_le
    {r t j : ℕ} (ht : IsMaximalAnchorIndex r t) (hj : 1 ≤ j) :
    2 * phaseTop r t (j + 1) ≤ phaseTop r t j + 2 := by
  by_cases hj1 : j = 1
  · subst j
    have hu := five_le_phaseTop_one ht
    rw [show 1 + 1 = 2 by omega, phaseTop_two, phaseTop_one]
    rw [phaseTop_one] at hu
    omega
  · have hj2 : 2 ≤ j := by omega
    rw [phaseTop_succ_eq_ceil hj2]
    omega

theorem phaseTop_succ_le (r t j : ℕ) :
    phaseTop r t (j + 1) ≤ phaseTop r t j := by
  by_cases hj0 : j = 0
  · subst j
    simp
  by_cases hj1 : j = 1
  · subst j
    rw [show 1 + 1 = 2 by omega, phaseTop_two, phaseTop_one]
    omega
  · rw [phaseTop_succ_eq_ceil (j := j) (by omega)]
    omega

theorem antitone_phaseTop (r t : ℕ) : Antitone (phaseTop r t) :=
  antitone_nat_of_succ_le (phaseTop_succ_le r t)

/-- Multiplicative form of the lower half of (5.7). -/
theorem phaseTop_scaled_lower
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) (n : ℕ) :
    phaseTop r t 1 ≤ 2 ^ n * phaseTop r t (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hhalf := phaseTop_le_two_mul_succ ht
        (j := n + 1) (by omega)
      have hhalf' : phaseTop r t (n + 1) ≤
          2 * phaseTop r t (n + 2) := by
        simpa only [show n + 1 + 1 = n + 2 by omega] using hhalf
      calc
        phaseTop r t 1 ≤ 2 ^ n * phaseTop r t (n + 1) := ih
        _ ≤ 2 ^ n * (2 * phaseTop r t (n + 2)) :=
          Nat.mul_le_mul_left _ hhalf'
        _ = 2 ^ (n + 1) * phaseTop r t (n + 1 + 1) := by
          simp only [pow_succ, show n + 1 + 1 = n + 2 by omega,
            Nat.mul_assoc]

/-- Multiplicative form of the upper half of (5.7). -/
theorem phaseTop_scaled_upper
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) (n : ℕ) :
    2 ^ n * phaseTop r t (n + 1) ≤
      phaseTop r t 1 + 2 * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hround := two_mul_phaseTop_succ_le ht
        (j := n + 1) (by omega)
      have hround' : 2 * phaseTop r t (n + 2) ≤
          phaseTop r t (n + 1) + 2 := by
        simpa only [show n + 1 + 1 = n + 2 by omega] using hround
      calc
        2 ^ (n + 1) * phaseTop r t (n + 1 + 1) =
            2 ^ n * (2 * phaseTop r t (n + 2)) := by
          simp only [pow_succ, show n + 1 + 1 = n + 2 by omega,
            Nat.mul_assoc]
        _ ≤ 2 ^ n * (phaseTop r t (n + 1) + 2) :=
          Nat.mul_le_mul_left _ hround'
        _ = 2 ^ n * phaseTop r t (n + 1) + 2 * 2 ^ n := by
          simp [Nat.mul_add, Nat.mul_comm]
        _ ≤ (phaseTop r t 1 + 2 * 2 ^ n) + 2 * 2 ^ n :=
          Nat.add_le_add_right ih _
        _ = phaseTop r t 1 + 2 * 2 ^ (n + 1) := by
          rw [pow_succ]
          omega

/-- The lower quantitative endpoint in (5.8). -/
theorem three_mul_phaseWidth_le_finalTop
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    3 * phaseWidth t ≤ phaseTop r t (phaseCount r t) := by
  let K := phaseCount r t
  let p := 2 ^ (K - 1)
  have hK : 1 ≤ K := (phaseCount_spec ht).1
  have hscaled : phaseTop r t 1 ≤ p * phaseTop r t K := by
    have h := phaseTop_scaled_lower ht (K - 1)
    simpa [K, p, show K - 1 + 1 = K by omega] using h
  have hphase : phaseWidth t * p ≤ r / 4 := by
    simpa [K, p] using (phaseCount_spec ht).2.1
  have hleft : (3 * phaseWidth t) * p ≤ 3 * (r / 4) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 3 hphase
  have hquarter : 3 * (r / 4) ≤ phaseTop r t 1 := by
    rw [phaseTop_one_eq_width ht]
    have h64 := sixtyFour_mul_phaseWidth_le ht
    have hc : 3 ≤ phaseWidth t := by simp [phaseWidth]
    omega
  have hprod : p * (3 * phaseWidth t) ≤
      p * phaseTop r t K := by
    rw [Nat.mul_comm p (3 * phaseWidth t)]
    exact hleft.trans (hquarter.trans hscaled)
  simpa only [K] using Nat.le_of_mul_le_mul_left hprod (by simp [p])

/-- The upper quantitative endpoint in (5.8). -/
theorem finalTop_le_eight_mul_phaseWidth_add_two
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    phaseTop r t (phaseCount r t) ≤ 8 * phaseWidth t + 2 := by
  let K := phaseCount r t
  let p := 2 ^ (K - 1)
  have hK : 1 ≤ K := (phaseCount_spec ht).1
  have hscaled : p * phaseTop r t K ≤ phaseTop r t 1 + 2 * p := by
    have h := phaseTop_scaled_upper ht (K - 1)
    simpa [K, p, show K - 1 + 1 = K by omega] using h
  have hpow : 2 ^ K = 2 * p := by
    dsimp [p]
    conv_lhs => rw [show K = K - 1 + 1 by omega, pow_succ]
    omega
  have hupper : r / 4 < 2 * (phaseWidth t * p) := by
    have h := (phaseCount_spec ht).2.2
    rw [hpow] at h
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  have hr : r < 8 * (phaseWidth t * p) := by omega
  have hu1 : phaseTop r t 1 ≤ r := by
    rw [phaseTop_one]
    exact (Nat.sub_le (anchorN r t) 4).trans (Nat.sub_le r (2 * t))
  have hprod : p * phaseTop r t K < p * (8 * phaseWidth t + 2) := by
    calc
      p * phaseTop r t K ≤ phaseTop r t 1 + 2 * p := hscaled
      _ ≤ r + 2 * p := Nat.add_le_add_right hu1 _
      _ < 8 * (phaseWidth t * p) + 2 * p := Nat.add_lt_add_right hr _
      _ = p * (8 * phaseWidth t + 2) := by
        simp [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
  simpa only [K] using (Nat.lt_of_mul_lt_mul_left hprod).le

theorem phaseTop_between_at_phase
    {r t j : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t) :
    3 * phaseWidth t ≤ phaseTop r t j ∧
      phaseTop r t j ≤ phaseTop r t 1 := by
  constructor
  · exact (three_mul_phaseWidth_le_finalTop ht).trans
      (antitone_phaseTop r t hjK)
  · exact antitone_phaseTop r t hj

theorem phaseTop_two_le_half_add_one
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    phaseTop r t 2 ≤ r / 2 + 1 := by
  have hround := two_mul_phaseTop_succ_le ht (j := 1) (by omega)
  have hu1 : phaseTop r t 1 ≤ r := by
    rw [phaseTop_one]
    exact (Nat.sub_le (anchorN r t) 4).trans (Nat.sub_le r (2 * t))
  have hround' : 2 * phaseTop r t 2 ≤ phaseTop r t 1 + 2 := by
    simpa only [show 1 + 1 = 2 by omega] using hround
  omega

theorem phaseTop_le_half_add_one_of_two_le
    {r t j : ℕ} (ht : IsMaximalAnchorIndex r t) (hj : 2 ≤ j) :
    phaseTop r t j ≤ r / 2 + 1 :=
  (antitone_phaseTop r t hj).trans (phaseTop_two_le_half_add_one ht)

theorem four_le_phaseTop_at_phase
    {r t j : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t) :
    4 ≤ phaseTop r t j := by
  have h := (phaseTop_between_at_phase ht hj hjK).1
  simp only [phaseWidth] at h
  omega

/-- `b_j`, defined so that the slot identity (5.6b) is visible by construction. -/
def phaseBirth (r t j : ℕ) : ℕ :=
  phaseTop r t j + t + j + 1

theorem phaseBirth_sub_phaseTop (r t j : ℕ) :
    phaseBirth r t j - phaseTop r t j = t + j + 1 := by
  unfold phaseBirth
  omega

theorem phaseBirth_one
    {r t : ℕ} (ht : IsMaximalAnchorIndex r t) :
    phaseBirth r t 1 = r - t - 2 := by
  unfold phaseBirth
  rw [phaseTop_one_eq_width ht]
  have h64 := sixtyFour_mul_phaseWidth_le ht
  simp only [phaseWidth] at h64 ⊢
  omega

/-- A harvest lands exactly one level above the next phase birth. -/
theorem phaseBirth_succ
    {r t j : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t) :
    phaseBirth r t (j + 1) =
      phaseBirth r t j - phaseExtensionCount r t j - 1 := by
  have hu := four_le_phaseTop_at_phase ht hj hjK
  unfold phaseBirth
  rw [phaseTop_succ_eq_sub hj hu]
  have hell : phaseExtensionCount r t j + 2 ≤ phaseTop r t j := by
    by_cases hj1 : j = 1
    · subst j
      have hu5 := five_le_phaseTop_one ht
      simp only [phaseExtensionCount, if_pos]
      omega
    · simp only [phaseExtensionCount, if_neg hj1]
      omega
  omega

theorem phaseBirth_succ_add_one
    {r t j : ℕ} (ht : IsMaximalAnchorIndex r t)
    (hj : 1 ≤ j) (hjK : j ≤ phaseCount r t) :
    phaseBirth r t (j + 1) + 1 =
      phaseBirth r t j - phaseExtensionCount r t j := by
  rw [phaseBirth_succ ht hj hjK]
  have hu := four_le_phaseTop_at_phase ht hj hjK
  have hell : phaseExtensionCount r t j + 1 ≤ phaseBirth r t j := by
    unfold phaseBirth
    by_cases hj1 : j = 1
    · subst j
      have hu5 := five_le_phaseTop_one ht
      simp only [phaseExtensionCount, if_pos]
      omega
    · simp only [phaseExtensionCount, if_neg hj1]
      omega
  omega

end Erdos776.Uniform
