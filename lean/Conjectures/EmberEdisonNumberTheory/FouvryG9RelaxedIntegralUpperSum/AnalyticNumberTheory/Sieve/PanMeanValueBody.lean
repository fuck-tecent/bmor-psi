import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.AnalyticNumberTheory.Sieve.WeightedPan
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.AnalyticNumberTheory.Sieve.VaughanIdentity
import Mathlib.Data.ZMod.Basic
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.AnalyticNumberTheory.LargeSieve.CharacterIndicators
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.GroupTheory.Exponent
import Mathlib.Data.ZMod.Units

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source AnalyticNumberTheory.Sieve.PanMeanValueBody (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.Sieve

open Finset Real

open scoped Classical
open scoped ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.omega

noncomputable def natInvMod (q a : ℕ) : ℕ :=
  if _h : a.Coprime q then (a⁻¹ : ZMod q).val else 0

theorem natInvMod_spec {q a : ℕ} (hcop : a.Coprime q) :
    a * natInvMod q a % q = 1 % q := by
  unfold natInvMod
  rw [dif_pos hcop]
  have hz : ((a * (a⁻¹ : ZMod q).val : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    rw [Nat.cast_mul]
    simpa using (ZMod.mul_val_inv hcop)
  exact (ZMod.natCast_eq_natCast_iff (a := a * (a⁻¹ : ZMod q).val) (b := 1) (c := q)).mp hz

theorem natInvMod_congr {q a : ℕ} (hcop : a.Coprime q) :
    a * natInvMod q a ≡ 1 [MOD q] := by
  rw [Nat.ModEq]
  exact natInvMod_spec hcop

theorem modEq_mul_left_inv_iff {q a p l b : ℕ} (hb : a * b ≡ 1 [MOD q]) :
    (a * p ≡ l [MOD q]) ↔ (p ≡ b * l [MOD q]) := by
  constructor
  · intro hcong
    have h1 : b * (a * p) ≡ b * l [MOD q] := hcong.mul_left b
    have hba : b * a ≡ 1 [MOD q] := by simpa [Nat.mul_comm] using hb
    have hp : (b * a) * p ≡ 1 * p [MOD q] := hba.mul_right p
    have h2 : b * (a * p) ≡ p [MOD q] := by
      simpa [Nat.mul_assoc, one_mul] using hp
    exact h2.symm.trans h1
  · intro hcong
    have h1 : a * p ≡ a * (b * l) [MOD q] := hcong.mul_left a
    have h2 : a * (b * l) ≡ l [MOD q] := by
      simpa [Nat.mul_assoc, one_mul] using hb.mul_right l
    exact h1.trans h2

theorem primesInAPBelow_eq_primesInAP_inv (y a q l : ℕ) (ha : 0 < a)
    (hcop : a.Coprime q) :
    primesInAPBelow y a q l = primesInAP (y / a) q (natInvMod q a * l % q) := by
  unfold primesInAPBelow primesInAP
  have hcongr := natInvMod_congr (q := q) (a := a) hcop
  have hiff : (fun p : ℕ => a * p ≡ l [MOD q]) =
      (fun p : ℕ => p ≡ natInvMod q a * l % q [MOD q]) := by
    funext p
    have h1 : (a * p ≡ l [MOD q]) ↔ (p ≡ natInvMod q a * l [MOD q]) :=
      modEq_mul_left_inv_iff hcongr
    have hmod : (p ≡ natInvMod q a * l % q [MOD q]) ↔
        (p ≡ natInvMod q a * l [MOD q]) := by
      have hmm : natInvMod q a * l % q ≡ natInvMod q a * l [MOD q] :=
        (Nat.mod_modEq (a := natInvMod q a * l) (n := q))
      constructor
      · intro hp
        exact hp.trans hmm
      · intro hp
        exact hp.trans hmm.symm
    exact propext (h1.trans hmod.symm)
  have hfilt : (Finset.range (y + 1)).filter
        (fun p => p.Prime ∧ a * p ≤ y ∧ a * p ≡ l [MOD q]) =
      (Finset.range (y / a + 1)).filter
        (fun p => p.Prime ∧ p ≡ natInvMod q a * l % q [MOD q]) := by
    ext p
    constructor
    · intro hp
      rw [Finset.mem_filter] at hp ⊢
      rcases hp with ⟨hpR, hpp, hle, hcong⟩
      constructor
      · rw [Finset.mem_range]
        have hle' : p ≤ y / a :=
          (Nat.le_div_iff_mul_le ha).2 (by simpa [Nat.mul_comm] using hle)
        exact Nat.lt_succ_of_le hle'
      · exact ⟨hpp, (congrFun hiff p).mp hcong⟩
    · intro hp
      rw [Finset.mem_filter] at hp ⊢
      rcases hp with ⟨hpR, hpp, hcong⟩
      have hp_le : p ≤ y / a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpR)
      have hle : a * p ≤ y := by
        have hle' : p * a ≤ y := (Nat.le_div_iff_mul_le ha).1 hp_le
        simpa [Nat.mul_comm] using hle'
      constructor
      · rw [Finset.mem_range]
        have hp_le_y : p ≤ y := le_trans (Nat.le_mul_of_pos_left p ha) hle
        exact Nat.lt_succ_of_le hp_le_y
      · exact ⟨hpp, ⟨hle, (congrFun hiff p).mpr hcong⟩⟩
  exact congrArg Finset.card hfilt

noncomputable section

noncomputable def panTypeIV1CharSum (q y u : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.range (y + 1), (vaughanFirst n u : ℂ) * χ (n : ZMod q)

lemma isUnit_natInvMod_mul_residue {q a l : ℕ} (hq : 0 < q) (hcop_a : a.Coprime q)
    (hl : l.Coprime q) : IsUnit (((natInvMod q a * l % q) : ℕ) : ZMod q) := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hval : (((natInvMod q a * l % q : ℕ) : ZMod q)) =
      (((natInvMod q a * l : ℕ) : ZMod q)) := by
    have hz := ZMod.natCast_zmod_val (((natInvMod q a * l : ℕ) : ZMod q))
    simp
  rw [hval, Nat.cast_mul]
  have hni : (natInvMod q a : ZMod q) = (a⁻¹ : ZMod q) := by
    unfold natInvMod
    rw [dif_pos hcop_a]
    exact ZMod.natCast_zmod_val (a⁻¹ : ZMod q)
  have hui : IsUnit (a⁻¹ : ZMod q) := by
    refine ⟨⟨(a⁻¹ : ZMod q), (a : ZMod q), ?_, ?_⟩, rfl⟩
    · rw [mul_comm]
      exact ZMod.coe_mul_inv_eq_one a hcop_a
    · exact ZMod.coe_mul_inv_eq_one a hcop_a
  have hni_unit : IsUnit (natInvMod q a : ZMod q) := by
    rw [hni]
    exact hui
  have hl' : IsUnit (l : ZMod q) := (ZMod.isUnit_iff_coprime l q).mpr hl
  refine ⟨hni_unit.unit * hl'.unit, ?_⟩
  simp [Units.val_mul]

noncomputable def panTypeIDistributionSum (y X q : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 X,
    |f a| / |Real.log ((y / a : ℕ) : ℝ)| *
      ∑ χ : DirichletCharacter ℂ q, ‖panTypeIV1CharSum q (y / a) u χ‖

noncomputable def panTypeIIV3CharSum (q y u v : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.range (y + 1), (vaughanThird n u v : ℂ) * χ (n : ZMod q)

noncomputable def panTypeIICharSqSum (q m u v : ℕ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ q, ‖panTypeIIV3CharSum q m u v χ‖ ^ 2

end

end AnalyticNumberTheory.Sieve
