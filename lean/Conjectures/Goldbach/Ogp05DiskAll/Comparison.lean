import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Sample
import Conjectures.Goldbach.Ogp00ElliottAll.Trace27

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] [Nonempty α]

section MBoundsEventualResidueComparison

open Finset Filter

theorem CircuitBound.eventually_residue_comparison (hBr : CircuitBound) :
    ∃ A : ℕ, 1000 ≤ A ∧ A ≤ 160000 ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (n : ℕ) (coord : Fin n → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n),
      c.depth ≤ 20 → (c.size : ℝ) ≤ Real.exp (L ^ 6) →
      ∀ {α : Type} [Fintype α] [Nonempty α] (a : α → ∀ i, ZMod (s i)) (N : ℕ), WellSpread s a N → Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |uniformAverage (fun x : α =>
          eventIndicator (residueCircuitEvent s coord test c)
            (a x)) -
        uniformAverage (eventIndicator (residueCircuitEvent s coord test c))| ≤
          Real.exp (-(L ^ 10)) := by
  obtain ⟨K, C, hK, hC, hC9, hcompare⟩ := hBr.finite_residue_comparison
  let T := 17 * C + 1
  let A := T + 1002
  refine ⟨A, by omega, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_encoded_size_bound,
    eventually_bit_count_bound, eventually_braverman_budget K C,
    eventually_fourier_budget T A (by omega) (by omega),
    eventually_total_comparison_error] with L hL hsize hbits hbr hfourier herr
  intro m s _ hm hmexp hs n coord test c hc hcsize α _ _ a N hspread hN
  let B := ⌈L ^ 15⌉₊
  let t := ⌈L ^ T⌉₊
  have hLone : 1 ≤ L := by linarith
  have hLp : 0 ≤ L := by linarith
  have hBone : 0 < B := by
    have hBbound := (ceil_pow_bounds hLone 15).1
    have hone : (1 : ℝ) ≤ L ^ 15 := one_le_pow₀ hLone
    have hBp : (0 : ℝ) < B := by dsimp only [B]; linarith
    exact_mod_cast hBp
  have hBsize0 : ((encodeResidueCircuit s B coord test c).size : ℝ) ≤
      (1 + (2 : ℝ) ^ B * (1 + B)) * c.size := by
    exact_mod_cast encodeResidueCircuit_size (B := B) s coord test c
  have hBsize : ((encodeResidueCircuit s B coord test c).size : ℝ) ≤ Real.exp (L ^ 17) :=
    hBsize0.trans (hsize B rfl c.size hcsize)
  have hBsizeone : (1 : ℝ) ≤ (encodeResidueCircuit s B coord test c).size := by
    exact_mod_cast (encodeResidueCircuit s B coord test c).size_pos
  have ht := hbr (encodeResidueCircuit s B coord test c).size hBsizeone hBsize
  have hnbits := hbits m B hmexp rfl
  have hfour := hfourier t (m * B) N rfl hnbits hN
  have hNpos : 0 < N := by
    have hNp : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
    exact_mod_cast hNp
  have heps : Real.exp (-(L ^ 11)) ≤ 1 / 2 := by
    have hone : (1 : ℝ) ≤ L ^ 11 := one_le_pow₀ hLone
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2)
      (he.trans (Real.exp_le_exp.mpr hone))).trans_eq (by norm_num)
  have hb := hcompare m B (Nat.mul_pos hm hBone) s n coord test c hc
    (Real.exp (-(L ^ 11))) (Real.exp_pos _) heps t ht a N hspread hNpos (Real.exp L)
    (Real.exp (-(L ^ 11))) (Real.one_le_exp hLp) hs hfour
  have hsum : (∑ i : Fin m, (s i : ℝ)) ≤ Real.exp (3 * L) := by
    have hbound : (∑ i : Fin m, (s i : ℝ)) ≤ m * Real.exp L := by
      calc
        _ ≤ ∑ _i : Fin m, Real.exp L := sum_le_sum (fun i _ => hs i)
        _ = _ := by simp
    have hE : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp hLp
    have hE2 : (2 : ℝ) ≤ Real.exp L := by
      linarith [Real.add_one_le_exp L]
    calc
      _ ≤ (Real.exp L + 1) * Real.exp L :=
        hbound.trans (mul_le_mul_of_nonneg_right hmexp (Real.exp_pos _).le)
      _ ≤ Real.exp L * Real.exp L * Real.exp L := by nlinarith
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  apply hb.trans
  simpa only [← sum_div, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc] using herr B rfl _ hsum

theorem CircuitBound.eventually_scalar_residue_comparison
    (hBr : CircuitBound) (C : ℝ) (hC : 0 ≤ C) :
    ∃ A : ℕ, 1000 ≤ A ∧ A ≤ 160000 ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (ι : Type) [Fintype ι] (n : ℕ) (coord : Fin n → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool)
        (c : ι → AC0Circuit n) (coeff : ι → ℝ),
      (∀ i, (c i).depth ≤ 20) → (∀ i, ((c i).size : ℝ) ≤ Real.exp (L ^ 6)) →
      (∑ i, |coeff i|) ≤ Real.exp (C * L ^ 5) →
      ∀ {α : Type} [Fintype α] [Nonempty α] (a : α → ∀ i, ZMod (s i)) (N : ℕ), WellSpread s a N → Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |uniformAverage (fun x : α => ∑ i, coeff i *
          eventIndicator (residueCircuitEvent s coord test (c i))
            (a x)) -
        uniformAverage (fun r => ∑ i, coeff i *
          eventIndicator (residueCircuitEvent s coord test (c i)) r)| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hAmax, hevent⟩ := hBr.eventually_residue_comparison
  refine ⟨A, hA, hAmax, ?_⟩
  filter_upwards [hevent, eventually_scalar_error C hC] with L hevent herror
  intro m s _ hm hmexp hs ι _ n coord test c coeff hc hsize hcoeff α _ _ a N hspread hN
  have hb := scalar_average_comparison_uniform
    (fun i (x : α) => eventIndicator (residueCircuitEvent s coord test (c i))
      (a x))
    (fun i r => eventIndicator (residueCircuitEvent s coord test (c i)) r)
    coeff (Real.exp (-(L ^ 10)))
    (fun i => hevent m s hm hmexp hs n coord test (c i) (hc i) (hsize i) a N hspread hN)
  exact hb.trans ((mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le).trans herror)

end MBoundsEventualResidueComparison
section MWalksWeightedWordComparison

open Finset Filter

theorem CircuitBound.eventually_weighted_word_comparison
    (hBr : CircuitBound) :
    ∃ A : ℕ, 1000 ≤ A ∧ A ≤ 160000 ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (R n t Ninput M : ℕ), (n : ℝ) ≤ Real.exp L →
      (M : ℝ) ≤ 400 * Real.log L → (R : ℝ) ≤ 4 * L → (t : ℝ) ≤ L ^ 2 →
      ∀ (coord : Fin Ninput → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool)
        (qindex : Fin R → Fin n → Fin Ninput) (pindex : Fin t → Fin Ninput)
        (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ) (c : AC0Circuit Ninput),
      (∀ b : (Fin R → boundedActiveStates n M) × BooleanCube t,
        |f (fun r => (b.1 r).val) b.2| ≤ Real.exp (L ^ 4)) →
      c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ {α : Type} [Fintype α] [Nonempty α] (a : α → ∀ i, ZMod (s i)) (N : ℕ), WellSpread s a N → Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun z : ∀ j, ZMod (s j) =>
        let bits := residueCircuitInputs s coord test z
        if (∀ r, (activeState (fun i => bits (qindex r i))).card ≤ M) ∧ c.eval bits = true
        then f (fun r => activeState (fun i => bits (qindex r i))) (fun i => bits (pindex i))
        else 0
      |uniformAverage (fun x : α => F (a x)) -
        uniformAverage F| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hAmax, hscalar⟩ := hBr.eventually_scalar_residue_comparison 1 (by norm_num)
  refine ⟨A, hA, hAmax, ?_⟩
  filter_upwards [hscalar, eventually_ge_atTop (4800 : ℝ)] with L hscalar hL
  intro m s _ hm hmexp hs R n t Ninput M hn hM hR ht coord test qindex pindex f c hf hc hsize α _ _ a N hspread hN
  let circuits := fun b : (Fin R → boundedActiveStates n M) × BooleanCube t =>
    weightedStateCircuit qindex pindex (fun r => (b.1 r).val) b.2 c
  let coeff := fun b : (Fin R → boundedActiveStates n M) × BooleanCube t =>
    f (fun r => (b.1 r).val) b.2
  have hb := hscalar m s hm hmexp hs _ Ninput coord test circuits coeff
    (fun b => weightedStateCircuit_depth qindex pindex _ _ c hc)
    (fun b => weightedStateCircuit_size_budget L qindex pindex _ _ c (by linarith) hn hR ht hsize)
    (by simpa only [one_mul] using weightedWord_coefficient_budget L f hL hn hM hR ht hf)
    a N hspread hN
  have hexpand (z : ∀ j, ZMod (s j)) :
      (if (∀ r, (activeState (fun i => residueCircuitInputs s coord test z (qindex r i))).card ≤ M) ∧
          c.eval (residueCircuitInputs s coord test z) = true
        then f (fun r => activeState (fun i => residueCircuitInputs s coord test z (qindex r i)))
          (fun i => residueCircuitInputs s coord test z (pindex i)) else 0) =
      ∑ b : (Fin R → boundedActiveStates n M) × BooleanCube t, coeff b *
        eventIndicator (residueCircuitEvent s coord test (circuits b)) z :=
    weightedWord_scalar_expansion M qindex pindex f c (residueCircuitInputs s coord test z)
  dsimp only
  simpa only [← hexpand] using hb

end MWalksWeightedWordComparison
