import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuGoldbachPi10Sifted

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LiLiuGoldbachB10Congruence (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

open Finset

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine
open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

noncomputable def goldbachC10ProductFiber (N : ℕ) (b c : ℝ) (m : ℕ) : Finset (ℕ × ℕ) :=
  (goldbachC10Pairs N b c).filter fun rs => goldbachC10Prod rs = m

noncomputable def goldbachC10Coeff (N : ℕ) (b c : ℝ) (m : ℕ) : ℕ :=
  (goldbachC10ProductFiber N b c m).card

theorem mem_goldbachC10ProductFiber_iff
    {N : ℕ} {b c : ℝ} {m : ℕ} {rs : ℕ × ℕ} :
    rs ∈ goldbachC10ProductFiber N b c m ↔
      rs ∈ goldbachC10Pairs N b c ∧ goldbachC10Prod rs = m := by
  simp [goldbachC10ProductFiber]

private theorem B10Congruence_pair_order
    {N : ℕ} {b c : ℝ} {rs : ℕ × ℕ}
    (hrs : rs ∈ goldbachC10Pairs N b c) :
    rs.1 ≤ rs.2 := by
  have hrsData := mem_goldbachC10Pairs_iff.mp hrs
  exact_mod_cast le_trans hrsData.2.2.2.2.1 hrsData.2.2.2.2.2.1

theorem goldbachC10Prod_injOn
    {N : ℕ} {b c : ℝ} :
    Set.InjOn goldbachC10Prod (goldbachC10Pairs N b c) := by
  intro rs hrs tu htu hprod
  rcases rs with ⟨r, s⟩
  rcases tu with ⟨t, u⟩
  have hrsData := mem_goldbachC10Pairs_iff.mp hrs
  have htuData := mem_goldbachC10Pairs_iff.mp htu
  have hrsLe : r ≤ s := B10Congruence_pair_order hrs
  have htuLe : t ≤ u := B10Congruence_pair_order htu
  dsimp [goldbachC10Prod] at hprod ⊢
  have hrdvd : r ∣ t * u := by
    rw [← hprod]
    exact dvd_mul_right r s
  have hrEq : r = t ∨ r = u := by
    rcases hrsData.1.dvd_mul.mp hrdvd with hrt | hru
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hrsData.1 htuData.1).mp hrt)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hrsData.1 htuData.2.1).mp hru)
  rcases hrEq with rfl | hru
  · have hrpos : 0 < r := hrsData.1.pos
    have : s = u := Nat.mul_left_cancel hrpos hprod
    simp [this]
  · have hrpos : 0 < r := hrsData.1.pos
    rw [← hru, mul_comm r s] at hprod
    have hsEq : s = t := Nat.mul_right_cancel hrpos hprod
    have hsr : s ≤ r := by
      simpa [hsEq, hru] using htuLe
    have hrst : r = s := le_antisymm hrsLe hsr
    have hut : u = t := by
      calc
        u = r := hru.symm
        _ = s := hrst
        _ = t := hsEq
    have hrt : r = t := by
      calc
        r = s := hrst
        _ = t := hsEq
    simp [hrt, hsEq, hut]

theorem goldbachC10Coeff_le_one
    {N : ℕ} {b c : ℝ} {m : ℕ} :
    goldbachC10Coeff N b c m ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro rs hrs tu htu
  obtain ⟨hrs, hrsEq⟩ := mem_goldbachC10ProductFiber_iff.mp hrs
  obtain ⟨htu, htuEq⟩ := mem_goldbachC10ProductFiber_iff.mp htu
  exact goldbachC10Prod_injOn hrs htu (hrsEq.trans htuEq.symm)

theorem goldbachB10Atom_output_eq_sub
    (N : ℕ) (x : Σ _rs : ℕ × ℕ, ℕ) :
    goldbachPi10Output N x = N - goldbachC10Prod x.1 * x.2 := by
  rfl

theorem goldbachB10Atom_prod_add_output
    {N : ℕ} {ε b c : ℝ} {x : Σ _rs : ℕ × ℕ, ℕ}
    (hx : x ∈ goldbachB10Atoms N ε b c) :
    goldbachC10Prod x.1 * x.2 + goldbachPi10Output N x = N := by
  have hlt : goldbachC10Prod x.1 * x.2 < N := goldbachB10Atom_prod_lt hx
  rw [goldbachB10Atom_output_eq_sub]
  omega

theorem goldbachB10Atom_output_dvd_iff_modEq
    {N d : ℕ} {ε b c : ℝ} {x : Σ _rs : ℕ × ℕ, ℕ}
    (_hd : 1 ≤ d)
    (hx : x ∈ goldbachB10Atoms N ε b c) :
    d ∣ goldbachPi10Output N x ↔ Nat.ModEq d (goldbachC10Prod x.1 * x.2) N := by
  have hle : goldbachC10Prod x.1 * x.2 ≤ N := (goldbachB10Atom_prod_lt hx).le
  rw [goldbachB10Atom_output_eq_sub, Nat.modEq_iff_dvd' hle]

theorem goldbachB10Atom_prod_coprime_of_coprime_modulus
    {N d : ℕ} {ε b c : ℝ} {x : Σ _rs : ℕ × ℕ, ℕ}
    (_hd : 1 ≤ d)
    (hdN : Nat.Coprime d N)
    (hx : x ∈ goldbachB10Atoms N ε b c)
    (hdp : d ∣ goldbachPi10Output N x) :
    Nat.Coprime (goldbachC10Prod x.1) d := by
  apply Nat.coprime_of_dvd'
  intro p hpPrime hpm hpd
  have hpp : p ∣ goldbachPi10Output N x := dvd_trans hpd hdp
  have hmq : p ∣ goldbachC10Prod x.1 * x.2 := dvd_mul_of_dvd_left hpm x.2
  have hN : p ∣ N := by
    simpa [goldbachB10Atom_prod_add_output hx] using Nat.dvd_add hmq hpp
  exact (prime_not_dvd_of_coprime hdN hpPrime hpd hN).elim

def goldbachB10DivisorResidueCondition
    (N d : ℕ) (x : Σ _rs : ℕ × ℕ, ℕ) : Prop :=
  Nat.Coprime (goldbachC10Prod x.1) d ∧
    ((x.2 : ZMod d) = (N : ZMod d) * (goldbachC10Prod x.1 : ZMod d)⁻¹)

theorem goldbachB10Atom_output_dvd_iff_residueCondition
    {N d : ℕ} {ε b c : ℝ} {x : Σ _rs : ℕ × ℕ, ℕ}
    (hd : 1 ≤ d)
    (hdN : Nat.Coprime d N)
    (hx : x ∈ goldbachB10Atoms N ε b c) :
    d ∣ goldbachPi10Output N x ↔ goldbachB10DivisorResidueCondition N d x := by
  constructor
  · intro hdp
    have hcopr :
        Nat.Coprime (goldbachC10Prod x.1) d :=
      goldbachB10Atom_prod_coprime_of_coprime_modulus hd hdN hx hdp
    have hmod : Nat.ModEq d (goldbachC10Prod x.1 * x.2) N :=
      (goldbachB10Atom_output_dvd_iff_modEq hd hx).mp hdp
    have hzprod :
        (((goldbachC10Prod x.1 * x.2 : ℕ) : ZMod d)) = (N : ZMod d) :=
      (ZMod.natCast_eq_natCast_iff (goldbachC10Prod x.1 * x.2) N d).2 hmod
    have hzmul :
        ((goldbachC10Prod x.1 : ZMod d) * (x.2 : ZMod d)) = (N : ZMod d) := by
      simpa using hzprod
    refine ⟨hcopr, ?_⟩
    calc
      (x.2 : ZMod d) = (1 : ZMod d) * (x.2 : ZMod d) := by simp
      _ = (((goldbachC10Prod x.1 : ZMod d) * (goldbachC10Prod x.1 : ZMod d)⁻¹) *
            (x.2 : ZMod d)) := by
              rw [← ZMod.coe_mul_inv_eq_one (goldbachC10Prod x.1) hcopr]
      _ = (goldbachC10Prod x.1 : ZMod d)⁻¹ *
            ((goldbachC10Prod x.1 : ZMod d) * (x.2 : ZMod d)) := by
              ac_rfl
      _ = (goldbachC10Prod x.1 : ZMod d)⁻¹ * (N : ZMod d) := by rw [hzmul]
      _ = (N : ZMod d) * (goldbachC10Prod x.1 : ZMod d)⁻¹ := by
            simp [mul_comm]
  · rintro ⟨hcopr, hqeq⟩
    have hzmul :
        ((goldbachC10Prod x.1 : ZMod d) * (x.2 : ZMod d)) = (N : ZMod d) := by
      calc
        (goldbachC10Prod x.1 : ZMod d) * (x.2 : ZMod d)
            = (goldbachC10Prod x.1 : ZMod d) *
                ((N : ZMod d) * (goldbachC10Prod x.1 : ZMod d)⁻¹) := by
                  rw [hqeq]
        _ = (N : ZMod d) *
              ((goldbachC10Prod x.1 : ZMod d) * (goldbachC10Prod x.1 : ZMod d)⁻¹) := by
                ac_rfl
        _ = (N : ZMod d) * 1 := by
              rw [ZMod.coe_mul_inv_eq_one (goldbachC10Prod x.1) hcopr]
        _ = (N : ZMod d) := by simp
    have hzprod :
        (((goldbachC10Prod x.1 * x.2 : ℕ) : ZMod d)) = (N : ZMod d) := by
      simpa using hzmul
    have hmod : Nat.ModEq d (goldbachC10Prod x.1 * x.2) N :=
      (ZMod.natCast_eq_natCast_iff (goldbachC10Prod x.1 * x.2) N d).1 hzprod
    exact (goldbachB10Atom_output_dvd_iff_modEq hd hx).mpr hmod

noncomputable def goldbachB10DivisorAtoms
    (N d : ℕ) (ε b c : ℝ) : Finset (Σ _rs : ℕ × ℕ, ℕ) :=
  (goldbachB10Atoms N ε b c).filter fun x => d ∣ goldbachPi10Output N x

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig
