import Conjectures.Goldbach.F2tExp2CorrChar2Chowla.Part27b1MultiFibreVdCFq
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- Copyright (c) 2026 CappuChira. MIT License.
-- Ported from Char2Chowla.Part29aTDualLocalAndVdCFq at b4f8c270fa163ae518dabe01a7c7b3b7aed1f0e8.

namespace GoldbachF2tExp2CorrAux.Part29a

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1
open GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B
open GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27a3B
open GoldbachF2tExp2CorrAux.Part27b1A
open GoldbachF2tExp2CorrAux.Part27b1
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def tdualLinearK (γ : K) (isTdiv : Bool) (δ : K[X] × K[X]) : K[X] × K[X] :=
  if isTdiv then (Polynomial.C γ * Polynomial.X * δ.2, Polynomial.C γ * δ.1)
  else (Polynomial.C γ * Polynomial.X * δ.1, Polynomial.C γ * Polynomial.X * δ.2)

noncomputable def tdualAffineK (γ : K) (isTdiv : Bool) (c_aff : K[X] × K[X]) (x : K[X] × K[X]) : K[X] × K[X] :=
  tdualLinearK γ isTdiv x + c_aff

noncomputable def tdualNormScaleK (γ : K) (isTdiv : Bool) : K[X] :=
  if isTdiv then Polynomial.C (γ ^ 2) * Polynomial.X
  else Polynomial.C (γ ^ 2) * Polynomial.X ^ 2

omit [Fintype K] [CharP K 2] in
@[simp] theorem tdualLinearK_false (γ : K) (δ : K[X] × K[X]) :
    tdualLinearK γ false δ = (Polynomial.C γ * Polynomial.X * δ.1, Polynomial.C γ * Polynomial.X * δ.2) :=
  rfl

omit [Fintype K] [CharP K 2] in
@[simp] theorem tdualLinearK_true (γ : K) (δ : K[X] × K[X]) :
    tdualLinearK γ true δ = (Polynomial.C γ * Polynomial.X * δ.2, Polynomial.C γ * δ.1) :=
  rfl

omit [Fintype K] [CharP K 2] in
@[simp] theorem tdualLinearK_zero (γ : K) (isTdiv : Bool) :
    tdualLinearK γ isTdiv 0 = 0 := by
  cases isTdiv <;> apply Prod.ext <;> simp [tdualLinearK]

omit [Fintype K] [CharP K 2] in
theorem tdualLinearK_add (γ : K) (isTdiv : Bool) (δ₁ δ₂ : K[X] × K[X]) :
    tdualLinearK γ isTdiv (δ₁ + δ₂) = tdualLinearK γ isTdiv δ₁ + tdualLinearK γ isTdiv δ₂ := by
  cases isTdiv <;> apply Prod.ext <;> simp only [tdualLinearK_false, tdualLinearK_true,
    Prod.fst_add, Prod.snd_add] <;> ring

omit [Fintype K] [CharP K 2] in
theorem tdualLinearK_smul (γ : K) (isTdiv : Bool) (R : K[X]) (δ : K[X] × K[X]) :
    tdualLinearK γ isTdiv (R * δ.1, R * δ.2) =
      (R * (tdualLinearK γ isTdiv δ).1, R * (tdualLinearK γ isTdiv δ).2) := by
  cases isTdiv <;> apply Prod.ext <;> simp only [tdualLinearK_false, tdualLinearK_true] <;> ring

omit [Fintype K] [CharP K 2] in
theorem tdualAffineK_add (γ : K) (isTdiv : Bool) (c_aff x δ : K[X] × K[X]) :
    tdualAffineK γ isTdiv c_aff (x + δ) = tdualAffineK γ isTdiv c_aff x + tdualLinearK γ isTdiv δ := by
  unfold tdualAffineK
  rw [tdualLinearK_add]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

omit [Fintype K] [CharP K 2] in
theorem tdualAffineK_add_smul (γ : K) (isTdiv : Bool) (c_aff x : K[X] × K[X]) (R t₁ t₂ : K[X]) :
    tdualAffineK γ isTdiv c_aff (x.1 + R * t₁, x.2 + R * t₂) =
      ((tdualAffineK γ isTdiv c_aff x).1 + R * (tdualLinearK γ isTdiv (t₁, t₂)).1,
       (tdualAffineK γ isTdiv c_aff x).2 + R * (tdualLinearK γ isTdiv (t₁, t₂)).2) := by
  have h1 : (x.1 + R * t₁, x.2 + R * t₂) = x + (R * t₁, R * t₂) := rfl
  rw [h1, tdualAffineK_add, tdualLinearK_smul (δ := (t₁, t₂))]
  rfl

omit [Fintype K] [CharP K 2] in

theorem frobNormMapK_tdualLinearK_false (γ : K) (δ : K[X] × K[X]) :
    frobNormMapK (tdualLinearK γ false δ) =
      Polynomial.C (γ ^ 2) * Polynomial.X ^ 2 * frobNormMapK δ := by
  simp only [frobNormMapK, tdualLinearK_false, map_pow]
  ring

omit [Fintype K] [CharP K 2] in

theorem frobNormMapK_tdualLinearK_true (γ : K) (δ : K[X] × K[X]) :
    frobNormMapK (tdualLinearK γ true δ) =
      Polynomial.C (γ ^ 2) * Polynomial.X * frobNormMapK δ := by
  simp only [frobNormMapK, tdualLinearK_true, map_pow]
  ring

omit [Fintype K] [CharP K 2] in

theorem frobNormMapK_tdualLinearK (γ : K) (isTdiv : Bool) (δ : K[X] × K[X]) :
    frobNormMapK (tdualLinearK γ isTdiv δ) = tdualNormScaleK γ isTdiv * frobNormMapK δ := by
  cases isTdiv
  · simpa [tdualNormScaleK] using frobNormMapK_tdualLinearK_false γ δ
  · simpa [tdualNormScaleK] using frobNormMapK_tdualLinearK_true γ δ

omit [Fintype K] in
theorem frobNormMapK_tdualAffineK (γ : K) (isTdiv : Bool) (c_aff x : K[X] × K[X]) :
    frobNormMapK (tdualAffineK γ isTdiv c_aff x) =
      tdualNormScaleK γ isTdiv * frobNormMapK x + frobNormMapK c_aff := by
  unfold tdualAffineK
  rw [frobNormMapK_add, frobNormMapK_tdualLinearK]

omit [Fintype K] [CharP K 2] in
theorem not_dvd_X_of_monic_irred_ne_X {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) : ¬ (P ∣ Polynomial.X) := by
  intro hdvd
  have hPrP : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  have hPrX : Prime (Polynomial.X : K[X]) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X
  exact hPX (monic_prime_dvd_prime_eq hPm Polynomial.monic_X hPrP hPrX hdvd)

omit [Fintype K] [CharP K 2] in
theorem isCoprime_X_of_monic_irred_ne_X {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) : IsCoprime (Polynomial.X : K[X]) P :=
  (hIrr.coprime_iff_not_dvd.mpr (not_dvd_X_of_monic_irred_ne_X hPm hIrr hPX)).symm

omit [Fintype K] [CharP K 2] in
theorem isCoprime_C_of_ne_zero {P : K[X]} {a : K} (ha : a ≠ 0) :
    IsCoprime (Polynomial.C a) P :=
  ⟨Polynomial.C a⁻¹, 0, by rw [← map_mul, inv_mul_cancel₀ ha, map_one, zero_mul, add_zero]⟩

omit [Fintype K] [CharP K 2] in
theorem isCoprime_tdualNormScaleK {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) :
    IsCoprime (tdualNormScaleK γ isTdiv) P := by
  have hC : IsCoprime (Polynomial.C (γ ^ 2)) P := isCoprime_C_of_ne_zero (pow_ne_zero 2 hγ)
  have hX : IsCoprime (Polynomial.X : K[X]) P := isCoprime_X_of_monic_irred_ne_X hPm hIrr hPX
  cases isTdiv
  · exact hC.mul_left (hX.pow_left (m := 2))
  · exact hC.mul_left hX

omit [Fintype K] [CharP K 2] in

theorem dvd_frobNormMapK_tdualLinearK_iff {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) (δ : K[X] × K[X]) :
    P ∣ frobNormMapK (tdualLinearK γ isTdiv δ) ↔ P ∣ frobNormMapK δ := by
  rw [frobNormMapK_tdualLinearK]
  have hcop := isCoprime_tdualNormScaleK hPm hIrr hPX hγ isTdiv
  exact ⟨fun h => hcop.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩

omit [Fintype K] [CharP K 2] in

theorem dvd_fst_iff_dvd_snd_of_dvd_frobNormMapK {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) {δ : K[X] × K[X]} (hFN : P ∣ frobNormMapK δ) :
    P ∣ δ.1 ↔ P ∣ δ.2 := by
  have hPr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  have hnPX : ¬ (P ∣ Polynomial.X) := not_dvd_X_of_monic_irred_ne_X hPm hIrr hPX
  constructor
  · intro h1
    have h1sq : P ∣ δ.1 ^ 2 := dvd_pow h1 (by decide)
    have hX2 : P ∣ Polynomial.X * δ.2 ^ 2 := by
      have heq : Polynomial.X * δ.2 ^ 2 = frobNormMapK δ - δ.1 ^ 2 := by unfold frobNormMapK; ring
      rw [heq]; exact dvd_sub hFN h1sq
    exact hPr.dvd_of_dvd_pow ((hPr.dvd_or_dvd hX2).resolve_left hnPX)
  · intro h2
    have hX2 : P ∣ Polynomial.X * δ.2 ^ 2 := dvd_mul_of_dvd_right (dvd_pow h2 (by decide)) _
    have h1sq : P ∣ δ.1 ^ 2 := by
      have heq : δ.1 ^ 2 = frobNormMapK δ - Polynomial.X * δ.2 ^ 2 := by unfold frobNormMapK; ring
      rw [heq]; exact dvd_sub hFN hX2
    exact hPr.dvd_of_dvd_pow h1sq

omit [Fintype K] [CharP K 2] in

theorem dvd_snd_tdualLinearK_iff {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) {δ : K[X] × K[X]}
    (hFN : P ∣ frobNormMapK δ) :
    P ∣ (tdualLinearK γ isTdiv δ).2 ↔ P ∣ δ.2 := by
  have hC : IsCoprime (Polynomial.C γ) P := isCoprime_C_of_ne_zero hγ
  have hX : IsCoprime (Polynomial.X : K[X]) P := isCoprime_X_of_monic_irred_ne_X hPm hIrr hPX
  cases isTdiv
  · simp only [tdualLinearK_false]
    have hCX : IsCoprime (Polynomial.C γ * Polynomial.X) P := hC.mul_left hX
    exact ⟨fun h => hCX.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
  · simp only [tdualLinearK_true]
    rw [← dvd_fst_iff_dvd_snd_of_dvd_frobNormMapK hPm hIrr hPX hFN]
    exact ⟨fun h => hC.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩

omit [Fintype K] [CharP K 2] in

theorem ne_X_of_mem_irredSuppK_of_X_dvd_coprime {R Q P : K[X]}
    (hXR : Polynomial.X ∣ R) (hcop : IsCoprime R Q) (hQm : Q.Monic)
    (hP : P ∈ irredSuppK Q) : P ≠ Polynomial.X := by
  intro hPX
  have hPQ : P ∣ Q := ((mem_irredSuppK_iff hQm.ne_zero).mp hP).2.2
  rw [hPX] at hPQ
  exact Polynomial.irreducible_X.not_isUnit (hcop.isUnit_of_dvd' hXR hPQ)

omit [Fintype K] [CharP K 2] in

theorem deltaList_comp_tdualAffineK (γ : K) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (ds : List (K[X] × K[X])) (f : (K[X] × K[X]) → ℤ) (x : K[X] × K[X]) :
    deltaList ds (fun y => f (tdualAffineK γ isTdiv c_aff y)) x =
      deltaList (ds.map (tdualLinearK γ isTdiv)) f (tdualAffineK γ isTdiv c_aff x) := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, deltaList_cons]
    have hstep : deltaOne d (fun y => f (tdualAffineK γ isTdiv c_aff y)) =
        fun y => deltaOne (tdualLinearK γ isTdiv d) f (tdualAffineK γ isTdiv c_aff y) := by
      ext y; unfold deltaOne; dsimp only; rw [tdualAffineK_add]
    rw [hstep]
    exact ih (deltaOne (tdualLinearK γ isTdiv d) f)

noncomputable def chiMultiPK_tdual (γ : K) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (M : K[X]) (U : Finset K[X]) (P : K[X]) (x : K[X] × K[X]) : ℤ :=
  chiMultiPK M U P (tdualAffineK γ isTdiv c_aff x)

noncomputable def chiProdK_tdual (compγ : K[X] → K) (compIsTdiv : K[X] → Bool)
    (compCaff : K[X] → K[X] × K[X]) (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    (B : K[X]) (x : K[X] × K[X]) : ℤ :=
  ∏ P ∈ irredSuppK B,
    chiMultiPK_tdual (compγ P) (compIsTdiv P) (compCaff P) (compM P) (compU P) P x

theorem abs_chiMultiPK_tdual_le_one (γ : K) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (M : K[X]) (U : Finset K[X]) (P : K[X]) (x : K[X] × K[X]) :
    |chiMultiPK_tdual γ isTdiv c_aff M U P x| ≤ 1 :=
  abs_chiMultiPK_le_one M U P (tdualAffineK γ isTdiv c_aff x)

theorem abs_chiProdK_tdual_le_one (compγ : K[X] → K) (compIsTdiv : K[X] → Bool)
    (compCaff : K[X] → K[X] × K[X]) (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    (B : K[X]) (x : K[X] × K[X]) :
    |chiProdK_tdual compγ compIsTdiv compCaff compM compU B x| ≤ 1 := by
  unfold chiProdK_tdual
  rw [Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun P _ => abs_chiMultiPK_tdual_le_one _ _ _ _ _ _ _)).trans_eq Finset.prod_const_one

omit [Fintype K] [CharP K 2] in
private theorem modByMonic_eq_of_dvd_sub_K {P a b : K[X]} (hPm : P.Monic) (h : P ∣ a - b) :
    a %ₘ P = b %ₘ P := by
  rw [← sub_eq_zero, ← Polynomial.sub_modByMonic, Polynomial.modByMonic_eq_zero_iff_dvd hPm]
  exact h

omit [Fintype K] [CharP K 2] in
theorem tdualAffineK_modByMonic {P : K[X]} (hPm : P.Monic) (γ : K) (isTdiv : Bool)
    (c_aff x : K[X] × K[X]) :
    ((tdualAffineK γ isTdiv c_aff x).1 %ₘ P, (tdualAffineK γ isTdiv c_aff x).2 %ₘ P) =
      ((tdualAffineK γ isTdiv c_aff (x.1 %ₘ P, x.2 %ₘ P)).1 %ₘ P,
       (tdualAffineK γ isTdiv c_aff (x.1 %ₘ P, x.2 %ₘ P)).2 %ₘ P) := by
  have hx1 : P ∣ x.1 - x.1 %ₘ P := ⟨x.1 /ₘ P, by linear_combination (Polynomial.modByMonic_add_div x.1 P).symm⟩
  have hx2 : P ∣ x.2 - x.2 %ₘ P := ⟨x.2 /ₘ P, by linear_combination (Polynomial.modByMonic_add_div x.2 P).symm⟩
  cases isTdiv
  · refine Prod.ext (modByMonic_eq_of_dvd_sub_K hPm ?_) (modByMonic_eq_of_dvd_sub_K hPm ?_)
    · simp only [tdualAffineK, tdualLinearK_false, Prod.fst_add]
      rw [show Polynomial.C γ * Polynomial.X * x.1 + c_aff.1 -
          (Polynomial.C γ * Polynomial.X * (x.1 %ₘ P) + c_aff.1) =
          Polynomial.C γ * Polynomial.X * (x.1 - x.1 %ₘ P) by ring]
      exact dvd_mul_of_dvd_right hx1 _
    · simp only [tdualAffineK, tdualLinearK_false, Prod.snd_add]
      rw [show Polynomial.C γ * Polynomial.X * x.2 + c_aff.2 -
          (Polynomial.C γ * Polynomial.X * (x.2 %ₘ P) + c_aff.2) =
          Polynomial.C γ * Polynomial.X * (x.2 - x.2 %ₘ P) by ring]
      exact dvd_mul_of_dvd_right hx2 _
  · refine Prod.ext (modByMonic_eq_of_dvd_sub_K hPm ?_) (modByMonic_eq_of_dvd_sub_K hPm ?_)
    · simp only [tdualAffineK, tdualLinearK_true, Prod.fst_add]
      rw [show Polynomial.C γ * Polynomial.X * x.2 + c_aff.1 -
          (Polynomial.C γ * Polynomial.X * (x.2 %ₘ P) + c_aff.1) =
          Polynomial.C γ * Polynomial.X * (x.2 - x.2 %ₘ P) by ring]
      exact dvd_mul_of_dvd_right hx2 _
    · simp only [tdualAffineK, tdualLinearK_true, Prod.snd_add]
      rw [show Polynomial.C γ * x.1 + c_aff.2 - (Polynomial.C γ * (x.1 %ₘ P) + c_aff.2) =
          Polynomial.C γ * (x.1 - x.1 %ₘ P) by ring]
      exact dvd_mul_of_dvd_right hx1 _

theorem chiMultiPK_tdual_modByMonic (γ : K) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (M : K[X]) (U : Finset K[X]) {P : K[X]} (hPm : P.Monic) (x : K[X] × K[X]) :
    chiMultiPK_tdual γ isTdiv c_aff M U P x =
      chiMultiPK_tdual γ isTdiv c_aff M U P (x.1 %ₘ P, x.2 %ₘ P) := by
  unfold chiMultiPK_tdual
  rw [chiMultiPK_modByMonic M U hPm, tdualAffineK_modByMonic hPm,
    ← chiMultiPK_modByMonic M U hPm]

theorem lem_3step_cubic_annihilation_tdual_local_Fq {P M : K[X]} {U : Finset K[X]}
    (hPm : P.Monic) (hIrr : Irreducible P) (hPX : P ≠ Polynomial.X)
    {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) (c_aff : K[X] × K[X])
    {δ₁ δ₂ δ₃ : K[X] × K[X]}
    (h1 : P ∣ frobNormMapK δ₁) (h2 : P ∣ frobNormMapK δ₂) (h3 : P ∣ frobNormMapK δ₃)
    (x : K[X] × K[X]) :
    deltaList [δ₁, δ₂, δ₃] (chiMultiPK_tdual γ isTdiv c_aff M U P) x =
      if ∀ u ∈ U, ¬ (P ∣ frobNormMapK (tdualAffineK γ isTdiv c_aff x) + u) then 1 else 0 := by
  unfold chiMultiPK_tdual
  rw [deltaList_comp_tdualAffineK]
  simp only [List.map_cons, List.map_nil]
  exact lem_3step_cubic_annihilation_local_plain_Fq hIrr
    ((dvd_frobNormMapK_tdualLinearK_iff hPm hIrr hPX hγ isTdiv δ₁).mpr h1)
    ((dvd_frobNormMapK_tdualLinearK_iff hPm hIrr hPX hγ isTdiv δ₂).mpr h2)
    ((dvd_frobNormMapK_tdualLinearK_iff hPm hIrr hPX hγ isTdiv δ₃).mpr h3)
    (tdualAffineK γ isTdiv c_aff x)

theorem card_subBoxK_filter_tdual_dvd {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : K[X] × K[X]) {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P) (hPX : P ≠ Polynomial.X)
    (hPd : P.natDegree ≤ α + β) {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (r : K[X]) :
    ((subBoxK α β x₀).filter
        (fun x => P ∣ frobNormMapK (tdualAffineK γ isTdiv c_aff x) + r)).card =
      qK K ^ (α + β - P.natDegree) := by
  set S := tdualNormScaleK γ isTdiv
  have hcop : IsCoprime S P := isCoprime_tdualNormScaleK hPm hIrr hPX hγ isTdiv
  obtain ⟨s_inv, v, hbez⟩ := hcop
  have hSinv : P ∣ S * s_inv - 1 := ⟨-v, by linear_combination hbez⟩
  have hiff : ∀ x : K[X] × K[X],
      (P ∣ frobNormMapK (tdualAffineK γ isTdiv c_aff x) + r) ↔
        (P ∣ frobNormMapK x + s_inv * (frobNormMapK c_aff + r)) := by
    intro x
    rw [frobNormMapK_tdualAffineK, add_assoc]
    set w := frobNormMapK c_aff + r
    constructor
    · intro hd
      have heq : frobNormMapK x + s_inv * w =
          s_inv * (S * frobNormMapK x + w) - (S * s_inv - 1) * frobNormMapK x := by ring
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hd s_inv) (dvd_mul_of_dvd_left hSinv _)
    · intro hd
      have heq : S * frobNormMapK x + w =
          S * (frobNormMapK x + s_inv * w) - (S * s_inv - 1) * w := by ring
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hd S) (dvd_mul_of_dvd_left hSinv _)
  simp_rw [hiff]
  exact card_subBoxK_filter_dvd hbal x₀ hPm hPd (s_inv * (frobNormMapK c_aff + r))

private theorem lem_3step_pointwise_bound_tdual_Fq
    (compγ : K[X] → K) (compIsTdiv : K[X] → Bool) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {B : K[X]} (hBm : B.Monic)
    (hB_ok : ∀ P ∈ irredSuppK B, P ≠ Polynomial.X ∧ compγ P ≠ 0)
    (ds_other : List (K[X] × K[X])) {δ₁ δ₂ δ₃ : K[X] × K[X]}
    (hd1 : B ∣ frobNormMapK δ₁) (hd2 : B ∣ frobNormMapK δ₂) (hd3 : B ∣ frobNormMapK δ₃)
    (x : K[X] × K[X]) :
    |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃])
        (chiProdK_tdual compγ compIsTdiv compCaff compM compU B) x : ℝ)| ≤
      ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
        if P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
            (x + bitShiftSum ds_other ε)) + u then (1 : ℝ) else 0 := by
  have hcomm_list : ∀ f : (K[X] × K[X]) → ℤ,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃]) f = deltaList ds_other (deltaList [δ₁, δ₂, δ₃] f) := by
    intro f; rw [deltaList_append]
    have hstep : ∀ (δ : K[X] × K[X]) (g : _ → ℤ),
        deltaOne δ (deltaList ds_other g) = deltaList ds_other (deltaOne δ g) := fun δ g => by
      have h1' := deltaList_comm_head δ ds_other g
      rw [deltaList_append, deltaList_cons] at h1'; simpa [deltaList] using h1'
    simp only [deltaList_cons, deltaList_nil]; rw [hstep δ₁, hstep δ₂, hstep δ₃]
  have hP_ind : ∀ P ∈ irredSuppK B, ∀ y,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃])
          (chiMultiPK_tdual (compγ P) (compIsTdiv P) (compCaff P) (compM P) (compU P) P) y =
        if ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
            ¬ (P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
              (y + bitShiftSum ds_other ε)) + u) then 1 else 0 := by
    intro P hP y
    have hIrr : Irreducible P := irreducible_of_mem_irredSuppK hP
    have hPm : P.Monic := monic_of_mem_irredSuppK hP
    have hPr : Prime P := prime_of_mem_irredSuppK hP
    have hPB : P ∣ B := (dvd_iff_multK_pos hPm hPr hBm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)
    obtain ⟨hPX, hγ⟩ := hB_ok P hP
    rw [hcomm_list, deltaList_eq_prod_bits]
    have h3s : ∀ z, deltaList [δ₁, δ₂, δ₃]
        (chiMultiPK_tdual (compγ P) (compIsTdiv P) (compCaff P) (compM P) (compU P) P) z =
        if ∀ u ∈ compU P, ¬ (P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P) z) + u)
        then 1 else 0 := fun z =>
      lem_3step_cubic_annihilation_tdual_local_Fq hPm hIrr hPX hγ (compIsTdiv P) (compCaff P)
        (dvd_trans hPB hd1) (dvd_trans hPB hd2) (dvd_trans hPB hd3) z
    simp_rw [h3s]
    by_cases hall : ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
        ¬ (P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
          (y + bitShiftSum ds_other ε)) + u)
    · rw [ite_eq_left hall]; exact Finset.prod_eq_one (fun ε _ => ite_eq_left (hall ε))
    · rw [ite_eq_right hall]; push Not at hall
      obtain ⟨ε, u, hu, hd⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ ε) ?_
      rw [ite_eq_right]; push Not; exact ⟨u, hu, hd⟩
  unfold chiProdK_tdual; rw [deltaList_finset_prod]
  have hprod_eq : (∏ P ∈ irredSuppK B,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃])
        (chiMultiPK_tdual (compγ P) (compIsTdiv P) (compCaff P) (compM P) (compU P) P) x) =
      if ∀ P ∈ irredSuppK B, ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
          ¬ (P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
            (x + bitShiftSum ds_other ε)) + u) then 1 else 0 := by
    by_cases hall : ∀ P ∈ irredSuppK B, ∀ ε : Fin ds_other.length → Bool,
        ∀ u ∈ compU P, ¬ (P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
          (x + bitShiftSum ds_other ε)) + u)
    · rw [ite_eq_left hall]
      exact Finset.prod_eq_one (fun P hP => by rw [hP_ind P hP x, ite_eq_left (hall P hP)])
    · rw [ite_eq_right hall]; push Not at hall
      obtain ⟨P, hP, ε, u, hu, hd⟩ := hall
      refine Finset.prod_eq_zero hP ?_
      rw [hP_ind P hP x, ite_eq_right]; push Not; exact ⟨ε, u, hu, hd⟩
  rw [hprod_eq]
  by_cases hall : ∀ P ∈ irredSuppK B, ∀ ε : Fin ds_other.length → Bool,
      ∀ u ∈ compU P, ¬ (P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
        (x + bitShiftSum ds_other ε)) + u)
  · rw [ite_eq_left hall, Int.cast_one, sub_self, abs_zero]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
  · rw [ite_eq_right hall, Int.cast_zero, sub_zero, abs_one]
    push Not at hall; obtain ⟨P, hP, ε, u, hu, hd⟩ := hall
    have hnonneg : ∀ Q ∈ irredSuppK B, (0 : ℝ) ≤ ∑ e : Fin ds_other.length → Bool,
        ∑ v ∈ compU Q, if Q ∣ frobNormMapK (tdualAffineK (compγ Q) (compIsTdiv Q) (compCaff Q)
          (x + bitShiftSum ds_other e)) + v then (1 : ℝ) else 0 :=
      fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
    have h1' : (1 : ℝ) ≤ ∑ v ∈ compU P,
        if P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
          (x + bitShiftSum ds_other ε)) + v then (1 : ℝ) else 0 := by
      have hle := Finset.single_le_sum
        (f := fun v => if P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
          (x + bitShiftSum ds_other ε)) + v then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hu
      simpa [hd] using hle
    have h2' : (1 : ℝ) ≤ ∑ e : Fin ds_other.length → Bool, ∑ v ∈ compU P,
        if P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
          (x + bitShiftSum ds_other e)) + v then (1 : ℝ) else 0 :=
      h1'.trans (Finset.single_le_sum
        (f := fun e => ∑ v ∈ compU P,
          if P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
            (x + bitShiftSum ds_other e)) + v then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (Finset.mem_univ ε))
    exact h2'.trans (Finset.single_le_sum hnonneg hP)

theorem lem_3step_cubic_annihilation_tdual_l1_Fq {α β L : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : K[X] × K[X])
    (compγ : K[X] → K) (compIsTdiv : K[X] → Bool) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {B : K[X]} (hBm : B.Monic) (hBd : B.natDegree ≤ α + β)
    (hB_ok : ∀ P ∈ irredSuppK B, P ≠ Polynomial.X ∧ compγ P ≠ 0)
    (hU : ∀ P ∈ irredSuppK B, (compU P).card ≤ L)
    (ds_other : List (K[X] × K[X])) {δ₁ δ₂ δ₃ : K[X] × K[X]}
    (h1 : δ₁ ∈ frobNormSubspaceK α β B) (h2 : δ₂ ∈ frobNormSubspaceK α β B)
    (h3 : δ₃ ∈ frobNormSubspaceK α β B) :
    (1 / (qK K : ℝ) ^ (α + β)) *
      ∑ x ∈ subBoxK α β x₀,
        |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃])
          (chiProdK_tdual compγ compIsTdiv compCaff compM compU B) x : ℝ)| ≤
        (2 : ℝ) ^ ds_other.length * (L : ℝ) *
          ∑ P ∈ irredSuppK B, (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
  have hd1 : B ∣ frobNormMapK δ₁ := ((mem_frobNormSubspaceK_iff hbal hBm hBd _).mp h1).2
  have hd2 : B ∣ frobNormMapK δ₂ := ((mem_frobNormSubspaceK_iff hbal hBm hBd _).mp h2).2
  have hd3 : B ∣ frobNormMapK δ₃ := ((mem_frobNormSubspaceK_iff hbal hBm hBd _).mp h3).2
  have hpt := fun x =>
    lem_3step_pointwise_bound_tdual_Fq compγ compIsTdiv compCaff compM compU hBm hB_ok
      ds_other hd1 hd2 hd3 x
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hsum_le : (∑ x ∈ subBoxK α β x₀,
      |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃])
        (chiProdK_tdual compγ compIsTdiv compCaff compM compU B) x : ℝ)|) ≤
      ∑ P ∈ irredSuppK B, (2 : ℝ) ^ ds_other.length * (L : ℝ) * (qK K : ℝ) ^ (α + β - P.natDegree) := by
    calc _ ≤ ∑ x ∈ subBoxK α β x₀, ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool,
            ∑ u ∈ compU P, if P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
              (x + bitShiftSum ds_other ε)) + u then (1 : ℝ) else 0 :=
          Finset.sum_le_sum (fun x _ => hpt x)
      _ = ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
            ∑ x ∈ subBoxK α β x₀, if P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
              (x + bitShiftSum ds_other ε)) + u then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun P _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun ε _ => Finset.sum_comm)
      _ ≤ ∑ P ∈ irredSuppK B, (2 : ℝ) ^ ds_other.length * (L : ℝ) * (qK K : ℝ) ^ (α + β - P.natDegree) := by
          refine Finset.sum_le_sum (fun P hP => ?_)
          have hPr : Prime P := prime_of_mem_irredSuppK hP
          have hPm : P.Monic := monic_of_mem_irredSuppK hP
          have hIrr : Irreducible P := irreducible_of_mem_irredSuppK hP
          obtain ⟨hPX, hγ⟩ := hB_ok P hP
          have hPB : P ∣ B := (dvd_iff_multK_pos hPm hPr hBm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)
          have hPd : P.natDegree ≤ α + β := le_trans (Polynomial.natDegree_le_of_dvd hPB hBm.ne_zero) hBd
          have hinner : ∀ (ε : Fin ds_other.length → Bool) (u : K[X]),
              (∑ x ∈ subBoxK α β x₀,
                if P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
                  (x + bitShiftSum ds_other ε)) + u then (1 : ℝ) else 0) =
              (qK K : ℝ) ^ (α + β - P.natDegree) := fun ε u => by
            have hrew : ∀ x,
                (P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
                  (x + bitShiftSum ds_other ε)) + u) ↔
                (P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P) x) +
                  (frobNormMapK (tdualLinearK (compγ P) (compIsTdiv P) (bitShiftSum ds_other ε)) + u)) :=
              fun x => by rw [tdualAffineK_add, frobNormMapK_add, add_assoc]
            simp_rw [hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul, mul_one]
            exact_mod_cast card_subBoxK_filter_tdual_dvd hbal x₀ hPm hIrr hPX hPd hγ
              (compIsTdiv P) (compCaff P) _
          simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_bool]
          push_cast
          have hUL : ((compU P).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hU P hP
          calc (2 : ℝ) ^ ds_other.length * (((compU P).card : ℝ) * (qK K : ℝ) ^ (α + β - P.natDegree))
              ≤ (2 : ℝ) ^ ds_other.length * ((L : ℝ) * (qK K : ℝ) ^ (α + β - P.natDegree)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hUL (by positivity)) (by positivity)
            _ = _ := by ring
  calc (1 / (qK K : ℝ) ^ (α + β)) *
        ∑ x ∈ subBoxK α β x₀,
          |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃])
            (chiProdK_tdual compγ compIsTdiv compCaff compM compU B) x : ℝ)|
      ≤ (1 / (qK K : ℝ) ^ (α + β)) *
        ∑ P ∈ irredSuppK B, (2 : ℝ) ^ ds_other.length * (L : ℝ) * (qK K : ℝ) ^ (α + β - P.natDegree) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 : ℝ) ^ ds_other.length * (L : ℝ) *
        ∑ P ∈ irredSuppK B, (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun P hP => ?_)
        have hPr : Prime P := prime_of_mem_irredSuppK hP
        have hPB : P ∣ B := (dvd_iff_multK_pos (monic_of_mem_irredSuppK hP) hPr hBm.ne_zero).mpr
          (multK_pos_of_mem_irredSuppK hP)
        have hPd : P.natDegree ≤ α + β := le_trans (Polynomial.natDegree_le_of_dvd hPB hBm.ne_zero) hBd
        have hpow : (qK K : ℝ) ^ (α + β - P.natDegree) / (qK K : ℝ) ^ (α + β) =
            (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
          rw [zpow_neg, zpow_natCast]
          have hadd : (qK K : ℝ) ^ (α + β) =
              (qK K : ℝ) ^ (α + β - P.natDegree) * (qK K : ℝ) ^ P.natDegree := by
            rw [← pow_add, Nat.sub_add_cancel hPd]
          rw [hadd]; field_simp [hqpos.ne']
        rw [← hpow]; ring

theorem lem_3step_cubic_annihilation_tdual_l1_multi_Fq {α β L t : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : K[X] × K[X])
    (compγ : K[X] → K) (compIsTdiv : K[X] → Bool) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    (B : Fin t → K[X]) (hBm : ∀ r, (B r).Monic) (hBd : ∀ r, (B r).natDegree ≤ α + β)
    (hB_ok : ∀ r, ∀ P ∈ irredSuppK (B r), P ≠ Polynomial.X ∧ compγ P ≠ 0)
    (hU : ∀ r, ∀ P ∈ irredSuppK (B r), (compU P).card ≤ L)
    (ds : List (K[X] × K[X]))
    (h3 : ∀ r : Fin t, ∃ (ds_other : List (K[X] × K[X])) (δ₁ δ₂ δ₃ : K[X] × K[X]),
      ds.Perm (ds_other ++ [δ₁, δ₂, δ₃]) ∧
      δ₁ ∈ frobNormSubspaceK α β (B r) ∧
      δ₂ ∈ frobNormSubspaceK α β (B r) ∧
      δ₃ ∈ frobNormSubspaceK α β (B r)) :
    (1 / (qK K : ℝ) ^ (α + β)) *
      ∑ x ∈ subBoxK α β x₀,
        |(1 : ℝ) - ∏ r : Fin t,
          (deltaList ds (chiProdK_tdual compγ compIsTdiv compCaff compM compU (B r)) x : ℝ)| ≤
        (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ r : Fin t, ∑ P ∈ irredSuppK (B r), (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
  have habs : ∀ r : Fin t, ∀ x,
      |(deltaList ds (chiProdK_tdual compγ compIsTdiv compCaff compM compU (B r)) x : ℝ)| ≤ 1 := by
    intro r x
    exact_mod_cast deltaList_abs_le_one ds
      (abs_chiProdK_tdual_le_one compγ compIsTdiv compCaff compM compU (B r)) x
  calc (1 / (qK K : ℝ) ^ (α + β)) *
        ∑ x ∈ subBoxK α β x₀,
          |(1 : ℝ) - ∏ r : Fin t,
            (deltaList ds (chiProdK_tdual compγ compIsTdiv compCaff compM compU (B r)) x : ℝ)|
      ≤ (1 / (qK K : ℝ) ^ (α + β)) *
        ∑ x ∈ subBoxK α β x₀,
          ∑ r : Fin t,
            |(1 : ℝ) - (deltaList ds (chiProdK_tdual compγ compIsTdiv compCaff compM compU (B r)) x : ℝ)| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => ?_)) (by positivity)
        exact abs_one_sub_finset_prod_le Finset.univ _ (fun r _ => habs r x)
    _ = ∑ r : Fin t, (1 / (qK K : ℝ) ^ (α + β)) *
          ∑ x ∈ subBoxK α β x₀,
            |(1 : ℝ) - (deltaList ds (chiProdK_tdual compγ compIsTdiv compCaff compM compU (B r)) x : ℝ)| := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ r : Fin t, (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ P ∈ irredSuppK (B r), (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        obtain ⟨ds_other, δ₁, δ₂, δ₃, hperm, h1, h2, h3'⟩ := h3 r
        have hlen : ds_other.length = ds.length - 3 := by
          have := hperm.length_eq
          simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
        have hdl : ∀ x, deltaList ds (chiProdK_tdual compγ compIsTdiv compCaff compM compU (B r)) x =
            deltaList (ds_other ++ [δ₁, δ₂, δ₃])
              (chiProdK_tdual compγ compIsTdiv compCaff compM compU (B r)) x := fun x =>
          congrFun (deltaList_perm hperm _) x
        simp_rw [hdl]; rw [← hlen]
        exact lem_3step_cubic_annihilation_tdual_l1_Fq hbal x₀ compγ compIsTdiv compCaff compM compU
          (hBm r) (hBd r) (hB_ok r) (hU r) ds_other h1 h2 h3'
    _ = (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ r : Fin t, ∑ P ∈ irredSuppK (B r), (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
        rw [Finset.mul_sum]

noncomputable def tdualAffineEquivAdjoinRootK {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) (c_aff : K[X] × K[X])
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] :
    (AdjoinRoot P × AdjoinRoot P) ≃ (AdjoinRoot P × AdjoinRoot P) :=
  let g : AdjoinRoot P := AdjoinRoot.mk P (Polynomial.C γ)
  let t : AdjoinRoot P := AdjoinRoot.mk P Polynomial.X
  let c₁ : AdjoinRoot P := AdjoinRoot.mk P c_aff.1
  let c₂ : AdjoinRoot P := AdjoinRoot.mk P c_aff.2
  have hg : g ≠ 0 := fun h0 => by
    have hd : P ∣ Polynomial.C γ := AdjoinRoot.mk_eq_zero.mp h0
    exact hIrr.not_isUnit (isUnit_of_dvd_unit hd (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hγ)))
  have ht : t ≠ 0 := fun h0 => not_dvd_X_of_monic_irred_ne_X hPm hIrr hPX (AdjoinRoot.mk_eq_zero.mp h0)
  if isTdiv then
    { toFun := fun p => (g * t * p.2 + c₁, g * p.1 + c₂)
      invFun := fun q => (g⁻¹ * (q.2 + c₂), (g * t)⁻¹ * (q.1 + c₁))
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (by dsimp only; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, ← mul_assoc, inv_mul_cancel₀ hg, one_mul])
        (by dsimp only; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, ← mul_assoc,
              inv_mul_cancel₀ (mul_ne_zero hg ht), one_mul])
      right_inv := fun ⟨a, b⟩ => Prod.ext
        (by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hg ht), one_mul, add_assoc,
              CharTwo.add_self_eq_zero, add_zero])
        (by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hg, one_mul, add_assoc,
              CharTwo.add_self_eq_zero, add_zero]) }
  else
    { toFun := fun p => (g * t * p.1 + c₁, g * t * p.2 + c₂)
      invFun := fun q => ((g * t)⁻¹ * (q.1 + c₁), (g * t)⁻¹ * (q.2 + c₂))
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (by dsimp only; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, ← mul_assoc,
              inv_mul_cancel₀ (mul_ne_zero hg ht), one_mul])
        (by dsimp only; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, ← mul_assoc,
              inv_mul_cancel₀ (mul_ne_zero hg ht), one_mul])
      right_inv := fun ⟨a, b⟩ => Prod.ext
        (by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hg ht), one_mul, add_assoc,
              CharTwo.add_self_eq_zero, add_zero])
        (by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hg ht), one_mul, add_assoc,
              CharTwo.add_self_eq_zero, add_zero]) }

noncomputable def tdualLinearInvK (γ : K) (isTdiv : Bool) (T_inv : K[X]) (y : K[X] × K[X]) : K[X] × K[X] :=
  if isTdiv then (Polynomial.C γ⁻¹ * y.2, Polynomial.C γ⁻¹ * T_inv * y.1)
  else (Polynomial.C γ⁻¹ * T_inv * y.1, Polynomial.C γ⁻¹ * T_inv * y.2)

noncomputable def tdualAffineEquivDegreeLTK {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (_hPX : P ≠ Polynomial.X) {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) (c_aff : K[X] × K[X])
    {T_inv : K[X]} (hTinv : P ∣ Polynomial.X * T_inv - 1) :
    (Polynomial.degreeLT K P.natDegree × Polynomial.degreeLT K P.natDegree) ≃
      (Polynomial.degreeLT K P.natDegree × Polynomial.degreeLT K P.natDegree) :=
  have hP1 : P ≠ 1 := fun h1 => hIrr.not_isUnit (h1 ▸ isUnit_one)
  have hmem : ∀ p : K[X], p %ₘ P ∈ Polynomial.degreeLT K P.natDegree := fun p => by
    rw [Polynomial.mem_degreeLT]
    by_cases h0 : p %ₘ P = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0]
      exact WithBot.coe_lt_coe.mpr (Polynomial.natDegree_modByMonic_lt p hPm hP1)
  have hmod_self : ∀ a : Polynomial.degreeLT K P.natDegree, a.1 %ₘ P = a.1 := fun a =>
    (Polynomial.modByMonic_eq_self_iff hPm).mpr (by
      rw [Polynomial.degree_eq_natDegree hPm.ne_zero]; exact Polynomial.mem_degreeLT.mp a.2)
  have hCg : Polynomial.C γ⁻¹ * Polynomial.C γ = (1 : K[X]) := by
    rw [← map_mul, inv_mul_cancel₀ hγ, map_one]
  have hCg' : Polynomial.C γ * Polynomial.C γ⁻¹ = (1 : K[X]) := by
    rw [← map_mul, mul_inv_cancel₀ hγ, map_one]
  { toFun := fun p =>
      (⟨(tdualAffineK γ isTdiv c_aff (p.1.1, p.2.1)).1 %ₘ P, hmem _⟩,
       ⟨(tdualAffineK γ isTdiv c_aff (p.1.1, p.2.1)).2 %ₘ P, hmem _⟩)
    invFun := fun q =>
      (⟨(tdualLinearInvK γ isTdiv T_inv ((q.1.1, q.2.1) + c_aff)).1 %ₘ P, hmem _⟩,
       ⟨(tdualLinearInvK γ isTdiv T_inv ((q.1.1, q.2.1) + c_aff)).2 %ₘ P, hmem _⟩)
    left_inv := fun ⟨a, b⟩ => by
      have hd1 : P ∣ (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 %ₘ P -
          (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 :=
        ⟨-((tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 /ₘ P), by
          linear_combination Polynomial.modByMonic_add_div (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 P⟩
      have hd2 : P ∣ (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 %ₘ P -
          (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 :=
        ⟨-((tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 /ₘ P), by
          linear_combination Polynomial.modByMonic_add_div (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 P⟩
      apply Prod.ext <;> apply Subtype.ext <;> dsimp only
      · conv_rhs => rw [← hmod_self a]
        apply modByMonic_eq_of_dvd_sub_K hPm
        cases isTdiv
        · simp only [tdualLinearInvK, Bool.false_eq_true, ↓reduceIte, Prod.fst_add]
          have hsub : Polynomial.C γ⁻¹ * T_inv * ((tdualAffineK γ false c_aff (a.1, b.1)).1 %ₘ P + c_aff.1) - a.1 =
              Polynomial.C γ⁻¹ * T_inv * ((tdualAffineK γ false c_aff (a.1, b.1)).1 %ₘ P -
                (tdualAffineK γ false c_aff (a.1, b.1)).1) +
              (Polynomial.X * T_inv - 1) * a.1 := by
            simp only [tdualAffineK, tdualLinearK_false, Prod.fst_add]
            have hcc : c_aff.1 + c_aff.1 = 0 := add_self_polyK _
            linear_combination (Polynomial.C γ⁻¹ * T_inv) * hcc + (T_inv * Polynomial.X * a.1) * hCg
          rw [hsub]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_left hTinv _)
        · simp only [tdualLinearInvK, ↓reduceIte, Prod.snd_add]
          have hsub : Polynomial.C γ⁻¹ * ((tdualAffineK γ true c_aff (a.1, b.1)).2 %ₘ P + c_aff.2) - a.1 =
              Polynomial.C γ⁻¹ * ((tdualAffineK γ true c_aff (a.1, b.1)).2 %ₘ P -
                (tdualAffineK γ true c_aff (a.1, b.1)).2) := by
            simp only [tdualAffineK, tdualLinearK_true, Prod.snd_add]
            have hcc : c_aff.2 + c_aff.2 = 0 := add_self_polyK _
            linear_combination Polynomial.C γ⁻¹ * hcc + a.1 * hCg
          rw [hsub]; exact dvd_mul_of_dvd_right hd2 _
      · conv_rhs => rw [← hmod_self b]
        apply modByMonic_eq_of_dvd_sub_K hPm
        cases isTdiv
        · simp only [tdualLinearInvK, Bool.false_eq_true, ↓reduceIte, Prod.snd_add]
          have hsub : Polynomial.C γ⁻¹ * T_inv * ((tdualAffineK γ false c_aff (a.1, b.1)).2 %ₘ P + c_aff.2) - b.1 =
              Polynomial.C γ⁻¹ * T_inv * ((tdualAffineK γ false c_aff (a.1, b.1)).2 %ₘ P -
                (tdualAffineK γ false c_aff (a.1, b.1)).2) +
              (Polynomial.X * T_inv - 1) * b.1 := by
            simp only [tdualAffineK, tdualLinearK_false, Prod.snd_add]
            have hcc : c_aff.2 + c_aff.2 = 0 := add_self_polyK _
            linear_combination (Polynomial.C γ⁻¹ * T_inv) * hcc + (T_inv * Polynomial.X * b.1) * hCg
          rw [hsub]; exact dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_left hTinv _)
        · simp only [tdualLinearInvK, ↓reduceIte, Prod.fst_add]
          have hsub : Polynomial.C γ⁻¹ * T_inv * ((tdualAffineK γ true c_aff (a.1, b.1)).1 %ₘ P + c_aff.1) - b.1 =
              Polynomial.C γ⁻¹ * T_inv * ((tdualAffineK γ true c_aff (a.1, b.1)).1 %ₘ P -
                (tdualAffineK γ true c_aff (a.1, b.1)).1) +
              (Polynomial.X * T_inv - 1) * b.1 := by
            simp only [tdualAffineK, tdualLinearK_true, Prod.fst_add]
            have hcc : c_aff.1 + c_aff.1 = 0 := add_self_polyK _
            linear_combination (Polynomial.C γ⁻¹ * T_inv) * hcc + (T_inv * Polynomial.X * b.1) * hCg
          rw [hsub]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_left hTinv _)
    right_inv := fun ⟨a, b⟩ => by
      set y := tdualLinearInvK γ isTdiv T_inv ((a.1, b.1) + c_aff)
      have hd1 : P ∣ y.1 %ₘ P - y.1 :=
        ⟨-(y.1 /ₘ P), by linear_combination Polynomial.modByMonic_add_div y.1 P⟩
      have hd2 : P ∣ y.2 %ₘ P - y.2 :=
        ⟨-(y.2 /ₘ P), by linear_combination Polynomial.modByMonic_add_div y.2 P⟩
      apply Prod.ext <;> apply Subtype.ext <;> dsimp only
      · conv_rhs => rw [← hmod_self a]
        apply modByMonic_eq_of_dvd_sub_K hPm
        cases isTdiv
        · simp only [tdualAffineK, tdualLinearK_false, Prod.fst_add]
          have hsub : Polynomial.C γ * Polynomial.X * (y.1 %ₘ P) + c_aff.1 - a.1 =
              Polynomial.C γ * Polynomial.X * (y.1 %ₘ P - y.1) +
              (Polynomial.X * T_inv - 1) * (a.1 + c_aff.1) := by
            dsimp only [y, tdualLinearInvK]; simp only [Bool.false_eq_true, ↓reduceIte, Prod.fst_add]
            have hcc : c_aff.1 + c_aff.1 = 0 := add_self_polyK _
            linear_combination hcc + (Polynomial.X * T_inv * (a.1 + c_aff.1)) * hCg'
          rw [hsub]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_left hTinv _)
        · simp only [tdualAffineK, tdualLinearK_true, Prod.fst_add]
          have hsub : Polynomial.C γ * Polynomial.X * (y.2 %ₘ P) + c_aff.1 - a.1 =
              Polynomial.C γ * Polynomial.X * (y.2 %ₘ P - y.2) +
              (Polynomial.X * T_inv - 1) * (a.1 + c_aff.1) := by
            dsimp only [y, tdualLinearInvK]; simp only [↓reduceIte, Prod.fst_add]
            have hcc : c_aff.1 + c_aff.1 = 0 := add_self_polyK _
            linear_combination hcc + (Polynomial.X * T_inv * (a.1 + c_aff.1)) * hCg'
          rw [hsub]; exact dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_left hTinv _)
      · conv_rhs => rw [← hmod_self b]
        apply modByMonic_eq_of_dvd_sub_K hPm
        cases isTdiv
        · simp only [tdualAffineK, tdualLinearK_false, Prod.snd_add]
          have hsub : Polynomial.C γ * Polynomial.X * (y.2 %ₘ P) + c_aff.2 - b.1 =
              Polynomial.C γ * Polynomial.X * (y.2 %ₘ P - y.2) +
              (Polynomial.X * T_inv - 1) * (b.1 + c_aff.2) := by
            dsimp only [y, tdualLinearInvK]; simp only [Bool.false_eq_true, ↓reduceIte, Prod.snd_add]
            have hcc : c_aff.2 + c_aff.2 = 0 := add_self_polyK _
            linear_combination hcc + (Polynomial.X * T_inv * (b.1 + c_aff.2)) * hCg'
          rw [hsub]; exact dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_left hTinv _)
        · simp only [tdualAffineK, tdualLinearK_true, Prod.snd_add]
          have hsub : Polynomial.C γ * (y.1 %ₘ P) + c_aff.2 - b.1 =
              Polynomial.C γ * (y.1 %ₘ P - y.1) := by
            dsimp only [y, tdualLinearInvK]; simp only [↓reduceIte, Prod.snd_add]
            have hcc : c_aff.2 + c_aff.2 = 0 := add_self_polyK _
            linear_combination hcc + (b.1 + c_aff.2) * hCg'
          rw [hsub]; exact dvd_mul_of_dvd_right hd1 _ }

theorem localWalshK_comp_tdualAffineK {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (g : (K[X] × K[X]) → ℤ) (hg : ∀ x, g x = g (x.1 %ₘ P, x.2 %ₘ P)) (u v : K[X]) :
    ∃ c u' v' : K[X],
      localWalshK P (fun x => g (tdualAffineK γ isTdiv c_aff x)) u v =
        resCharK P c * localWalshK P g u' v' := by
  obtain ⟨T_inv, Q_inv, hbez⟩ := isCoprime_X_of_monic_irred_ne_X hPm hIrr hPX
  have hTinv : P ∣ Polynomial.X * T_inv - 1 := ⟨-Q_inv, by linear_combination hbez⟩
  have hCg : Polynomial.C γ⁻¹ * Polynomial.C γ = (1 : K[X]) := by
    rw [← map_mul, inv_mul_cancel₀ hγ, map_one]
  set u' : K[X] := if isTdiv then v * Polynomial.C γ⁻¹ * T_inv else u * Polynomial.C γ⁻¹ * T_inv
  set v' : K[X] := if isTdiv then u * Polynomial.C γ⁻¹ else v * Polynomial.C γ⁻¹ * T_inv
  set c_phase : K[X] := u' * c_aff.1 + v' * c_aff.2
  refine ⟨c_phase, u', v', ?_⟩
  let : Fintype (Polynomial.degreeLT K P.natDegree) := fintypeDegreeLTK K P.natDegree
  let e := tdualAffineEquivDegreeLTK hPm hIrr hPX hγ isTdiv c_aff hTinv
  unfold localWalshK
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', Finset.mul_sum]
  refine Fintype.sum_equiv e _ _ (fun ⟨a, b⟩ => ?_)
  dsimp only
  have he1 : (e (a, b)).1.1 = (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 %ₘ P := rfl
  have he2 : (e (a, b)).2.1 = (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 %ₘ P := rfl
  rw [he1, he2, hg (tdualAffineK γ isTdiv c_aff (a.1, b.1))]
  have hchar : resCharK P (u * a.1 + v * b.1) =
      resCharK P c_phase *
        resCharK P (u' * ((tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 %ₘ P) +
          v' * ((tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 %ₘ P)) := by
    rw [← resCharK_add]
    refine resCharK_eq_of_dvd_sub ?_
    have hd1 : P ∣ (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 -
        (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 %ₘ P :=
      ⟨(tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 /ₘ P, by
        linear_combination (Polynomial.modByMonic_add_div (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 P).symm⟩
    have hd2 : P ∣ (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 -
        (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 %ₘ P :=
      ⟨(tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 /ₘ P, by
        linear_combination (Polynomial.modByMonic_add_div (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 P).symm⟩
    have hmain : P ∣ (u * a.1 + v * b.1) -
        (c_phase + (u' * (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 +
          v' * (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2)) := by
      cases isTdiv
      · have hcc1 : u' * c_aff.1 + u' * c_aff.1 = 0 := add_self_polyK _
        have hcc2 : v' * c_aff.2 + v' * c_aff.2 = 0 := add_self_polyK _
        have heq : (u * a.1 + v * b.1) -
            (c_phase + (u' * (tdualAffineK γ false c_aff (a.1, b.1)).1 +
              v' * (tdualAffineK γ false c_aff (a.1, b.1)).2)) =
            -(Polynomial.X * T_inv - 1) * (u * a.1 + v * b.1) := by
          dsimp only [c_phase, u', v', tdualAffineK, tdualLinearK_false]
          simp only [Bool.false_eq_true, ↓reduceIte, Prod.fst_add, Prod.snd_add]
          have h1 : (u * Polynomial.C γ⁻¹ * T_inv) * c_aff.1 + (u * Polynomial.C γ⁻¹ * T_inv) * c_aff.1 = 0 := by
            exact add_self_polyK _
          have h2 : (v * Polynomial.C γ⁻¹ * T_inv) * c_aff.2 + (v * Polynomial.C γ⁻¹ * T_inv) * c_aff.2 = 0 := by
            exact add_self_polyK _
          linear_combination -h1 - h2 - (u * T_inv * Polynomial.X * a.1 + v * T_inv * Polynomial.X * b.1) * hCg
        rw [heq]; exact dvd_mul_of_dvd_left (dvd_neg.mpr hTinv) _
      · have heq : (u * a.1 + v * b.1) -
            (c_phase + (u' * (tdualAffineK γ true c_aff (a.1, b.1)).1 +
              v' * (tdualAffineK γ true c_aff (a.1, b.1)).2)) =
            -(Polynomial.X * T_inv - 1) * (v * b.1) := by
          dsimp only [c_phase, u', v', tdualAffineK, tdualLinearK_true]
          simp only [↓reduceIte, Prod.fst_add, Prod.snd_add]
          have h1 : (v * Polynomial.C γ⁻¹ * T_inv) * c_aff.1 + (v * Polynomial.C γ⁻¹ * T_inv) * c_aff.1 = 0 := by
            exact add_self_polyK _
          have h2 : (u * Polynomial.C γ⁻¹) * c_aff.2 + (u * Polynomial.C γ⁻¹) * c_aff.2 = 0 := by
            exact add_self_polyK _
          linear_combination -h1 - h2 - (v * T_inv * Polynomial.X * b.1 + u * a.1) * hCg
        rw [heq]; exact dvd_mul_of_dvd_left (dvd_neg.mpr hTinv) _
    have hsplit : (u * a.1 + v * b.1) -
        (c_phase + (u' * ((tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 %ₘ P) +
          v' * ((tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 %ₘ P))) =
        ((u * a.1 + v * b.1) -
          (c_phase + (u' * (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 +
            v' * (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2))) +
        u' * ((tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 -
          (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 %ₘ P) +
        v' * ((tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 -
          (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 %ₘ P) := by ring
    rw [hsplit]
    exact dvd_add (dvd_add hmain (dvd_mul_of_dvd_right hd1 _)) (dvd_mul_of_dvd_right hd2 _)
  rw [hchar]; ring

theorem abs_localWalshK_comp_tdualAffineK {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (g : (K[X] × K[X]) → ℤ) (hg : ∀ x, g x = g (x.1 %ₘ P, x.2 %ₘ P)) (u v : K[X]) :
    ∃ u' v' : K[X],
      |localWalshK P (fun x => g (tdualAffineK γ isTdiv c_aff x)) u v| =
        |localWalshK P g u' v'| := by
  obtain ⟨c, u', v', h⟩ := localWalshK_comp_tdualAffineK hPm hIrr hPX hγ isTdiv c_aff g hg u v
  exact ⟨u', v', by rw [h, abs_mul, abs_resCharK, one_mul]⟩

noncomputable def tdualPoleScaleK (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (γ : K) (isTdiv : Bool) : AdjoinRoot P :=
  if isTdiv then AdjoinRoot.mk P (Polynomial.C γ) * (sigmaRootK P) ^ 2
  else AdjoinRoot.mk P (Polynomial.C γ) * AdjoinRoot.mk P Polynomial.X

noncomputable def tdualPoleCoordK (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (γ : K) (isTdiv : Bool)
    (δ : K[X] × K[X]) : AdjoinRoot P :=
  poleCoordK P (tdualLinearK γ isTdiv δ)

omit [Fintype K] [CharP K 2] in

theorem poleCoordK_tdualLinearK (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (γ : K) (isTdiv : Bool)
    (δ : K[X] × K[X]) :
    poleCoordK P (tdualLinearK γ isTdiv δ) = tdualPoleScaleK P γ isTdiv * poleCoordK P δ := by
  cases isTdiv
  · unfold poleCoordK tdualPoleScaleK
    simp only [tdualLinearK_false, Bool.false_eq_true, ↓reduceIte, map_mul]
    ring
  · unfold poleCoordK tdualPoleScaleK
    simp only [tdualLinearK_true, ↓reduceIte, map_mul, AdjoinRoot.mk_X, ← sigmaRootK_pow_four P]
    ring

omit [Fintype K] [CharP K 2] in
theorem tdualPoleCoordK_eq_mul (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (γ : K) (isTdiv : Bool)
    (δ : K[X] × K[X]) :
    tdualPoleCoordK P γ isTdiv δ = tdualPoleScaleK P γ isTdiv * poleCoordK P δ :=
  poleCoordK_tdualLinearK P γ isTdiv δ

omit [Fintype K] [CharP K 2] in
theorem tdualPoleScaleK_ne_zero {P : K[X]} (hPm : P.Monic) (hPX : P ≠ Polynomial.X)
    {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    tdualPoleScaleK P γ isTdiv ≠ 0 := by
  have hIrr : Irreducible P := Fact.out
  have hC : AdjoinRoot.mk P (Polynomial.C γ) ≠ 0 := fun h0 => by
    have hd : P ∣ Polynomial.C γ := AdjoinRoot.mk_eq_zero.mp h0
    exact hIrr.not_isUnit (isUnit_of_dvd_unit hd (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hγ)))
  have hX : AdjoinRoot.mk P Polynomial.X ≠ 0 := fun h0 =>
    not_dvd_X_of_monic_irred_ne_X hPm hIrr hPX (AdjoinRoot.mk_eq_zero.mp h0)
  have hsig2 : (sigmaRootK P) ^ 2 ≠ 0 := fun h0 => by
    have h4 : (sigmaRootK P) ^ 4 = 0 := by rw [show (sigmaRootK P) ^ 4 = ((sigmaRootK P) ^ 2) ^ 2 by ring, h0]; simp
    rw [sigmaRootK_pow_four P, ← AdjoinRoot.mk_X] at h4
    exact hX h4
  cases isTdiv
  · simpa [tdualPoleScaleK] using mul_ne_zero hC hX
  · simpa [tdualPoleScaleK] using mul_ne_zero hC hsig2

theorem abs_localWalshK_deltaList_chiMultiPK_tdual_le {P M : K[X]} {U : Finset K[X]}
    (hP : P.Monic) (hIrr : Irreducible P) (hPX : P ≠ Polynomial.X)
    {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (hP1 : P ∣ M) (hP2 : ¬ P ^ 2 ∣ M)
    (hUinj : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂))
    (ds : List (K[X] × K[X])) (δk : K[X] × K[X])
    (hku : P ∣ frobNormMapK δk) (hks : ¬ P ∣ δk.2)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hne : (iterSymmDiff (ds.map (tdualPoleCoordK P γ isTdiv)) (poleSetK P U)).Nonempty)
    (u v : K[X]) :
    |localWalshK P (deltaList (ds ++ [δk]) (chiMultiPK_tdual γ isTdiv c_aff M U P)) u v| ≤
      2 ^ (ds.length + 1) * (U.card : ℤ) * (qK K : ℤ) ^ P.natDegree := by
  let g : (K[X] × K[X]) → ℤ :=
    deltaList (ds.map (tdualLinearK γ isTdiv) ++ [tdualLinearK γ isTdiv δk]) (chiMultiPK M U P)
  have hpull : deltaList (ds ++ [δk]) (chiMultiPK_tdual γ isTdiv c_aff M U P) =
      fun x => g (tdualAffineK γ isTdiv c_aff x) := by
    ext x; unfold chiMultiPK_tdual
    rw [deltaList_comp_tdualAffineK]; simp [g]
  have hg_per : ∀ x : K[X] × K[X], g x = g (x.1 %ₘ P, x.2 %ₘ P) := by
    intro x; dsimp only [g]
    rw [deltaList_eq_prod_bits, deltaList_eq_prod_bits]
    refine Finset.prod_congr rfl (fun ε _ => ?_)
    rw [chiMultiPK_modByMonic _ _ hP, chiMultiPK_modByMonic _ _ hP ((x.1 %ₘ P, x.2 %ₘ P) + _)]
    congr 1; apply Prod.ext
    · apply modByMonic_eq_of_dvd_sub_K hP
      have hsp := Polynomial.modByMonic_add_div x.1 P
      exact ⟨x.1 /ₘ P, by
        change (x.1 + (bitShiftSum _ ε).1) - (x.1 %ₘ P + (bitShiftSum _ ε).1) = _
        linear_combination hsp.symm⟩
    · apply modByMonic_eq_of_dvd_sub_K hP
      have hsp := Polynomial.modByMonic_add_div x.2 P
      exact ⟨x.2 /ₘ P, by
        change (x.2 + (bitShiftSum _ ε).2) - (x.2 %ₘ P + (bitShiftSum _ ε).2) = _
        linear_combination hsp.symm⟩
  rw [hpull]
  obtain ⟨u', v', hweq⟩ := abs_localWalshK_comp_tdualAffineK hP hIrr hPX hγ isTdiv c_aff g hg_per u v
  rw [hweq]
  have hku' : P ∣ frobNormMapK (tdualLinearK γ isTdiv δk) :=
    (dvd_frobNormMapK_tdualLinearK_iff hP hIrr hPX hγ isTdiv δk).mpr hku
  have hks' : ¬ P ∣ (tdualLinearK γ isTdiv δk).2 := fun h =>
    hks ((dvd_snd_tdualLinearK_iff hP hIrr hPX hγ isTdiv hku).mp h)
  have hne' : (iterSymmDiff ((ds.map (tdualLinearK γ isTdiv)).map (poleCoordK P)) (poleSetK P U)).Nonempty := by
    rwa [List.map_map]
  have hb := abs_localWalshK_deltaList_chiMultiPK_le hP hIrr hP1 hP2 hUinj
    (ds.map (tdualLinearK γ isTdiv)) (tdualLinearK γ isTdiv δk) hku' hks' hne' u' v'
  simpa [g] using hb

theorem abs_subBoxK_delta_chiProdK_tdual_le {α β L : ℕ} (x₀ : K[X] × K[X])
    (compγ : K[X] → K) (compIsTdiv : K[X] → Bool) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {Qstar : K[X]} (hQmon : Qstar.Monic) (hQsqf : Squarefree Qstar)
    (hQA : α ≤ Qstar.natDegree) (hQB : β ≤ Qstar.natDegree)
    (ds : List (K[X] × K[X])) (δk : K[X] × K[X]) (hku : Qstar ∣ frobNormMapK δk)
    (hgood : ∀ P ∈ irredSuppK Qstar,
      P ≠ Polynomial.X ∧ compγ P ≠ 0 ∧
      P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ (compU P).card ≤ L ∧
      (∀ u₁ ∈ compU P, ∀ u₂ ∈ compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) ∧
      ¬ (P ∣ δk.2) ∧
      ∀ (hIrr : Irreducible P),
        let _ : Fact (Irreducible P) := ⟨hIrr⟩
        let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
        let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
        (iterSymmDiff (ds.map (tdualPoleCoordK P (compγ P) (compIsTdiv P)))
          (poleSetK P (compU P))).Nonempty) :
    |(∑ x ∈ subBoxK α β x₀,
        (deltaList (ds ++ [δk]) (chiProdK_tdual compγ compIsTdiv compCaff compM compU Qstar) x : ℝ))| ≤
      ((2 : ℝ) ^ (ds.length + 1) * (L : ℝ)) ^ (irredSuppK Qstar).card * (qK K : ℝ) ^ Qstar.natDegree := by
  set S := irredSuppK Qstar
  have hS_mon : ∀ P ∈ S, P.Monic := fun _ hP => monic_of_mem_irredSuppK hP
  have hS_cop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → IsCoprime P Q := fun P hP Q hQ hne =>
    (irreducible_of_mem_irredSuppK hP).coprime_iff_not_dvd.mpr (fun hd =>
      hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hQ)
        (prime_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hQ) hd))
  have hQeq : Qstar = ∏ P ∈ S, P := eq_prod_irredSuppK_of_monic_sqf hQmon hQsqf
  have hQdeg_sum : Qstar.natDegree = ∑ P ∈ S, P.natDegree := by
    conv_lhs => rw [hQeq]; exact Polynomial.natDegree_prod_of_monic S _ hS_mon
  let χ : K[X] → (K[X] × K[X]) → ℤ := fun P x =>
    deltaList (ds ++ [δk])
      (chiMultiPK_tdual (compγ P) (compIsTdiv P) (compCaff P) (compM P) (compU P) P) x
  have hχ_per : ∀ P ∈ S, ∀ x : K[X] × K[X], χ P x = χ P (x.1 %ₘ P, x.2 %ₘ P) := by
    intro P hP x; dsimp only [χ]; rw [deltaList_eq_prod_bits, deltaList_eq_prod_bits]
    refine Finset.prod_congr rfl (fun ε _ => ?_)
    have hPm := hS_mon P hP
    rw [chiMultiPK_tdual_modByMonic _ _ _ _ _ hPm,
      chiMultiPK_tdual_modByMonic _ _ _ _ _ hPm ((x.1 %ₘ P, x.2 %ₘ P) + _)]
    congr 1; apply Prod.ext
    · apply modByMonic_eq_of_dvd_sub_K hPm
      have hsp := Polynomial.modByMonic_add_div x.1 P
      exact ⟨x.1 /ₘ P, by
        change (x.1 + (bitShiftSum (ds ++ [δk]) ε).1) - (x.1 %ₘ P + (bitShiftSum (ds ++ [δk]) ε).1) = _
        linear_combination hsp.symm⟩
    · apply modByMonic_eq_of_dvd_sub_K hPm
      have hsp := Polynomial.modByMonic_add_div x.2 P
      exact ⟨x.2 /ₘ P, by
        change (x.2 + (bitShiftSum (ds ++ [δk]) ε).2) - (x.2 %ₘ P + (bitShiftSum (ds ++ [δk]) ε).2) = _
        linear_combination hsp.symm⟩
  have hprod_eq : deltaList (ds ++ [δk])
      (chiProdK_tdual compγ compIsTdiv compCaff compM compU Qstar) = fun x => ∏ P ∈ S, χ P x :=
    funext (fun x => deltaList_finset_prod (ds ++ [δk]) S _ x)
  have hprod_per : ∀ x : K[X] × K[X],
      deltaList (ds ++ [δk]) (chiProdK_tdual compγ compIsTdiv compCaff compM compU Qstar) x =
        deltaList (ds ++ [δk]) (chiProdK_tdual compγ compIsTdiv compCaff compM compU Qstar)
          (x.1 %ₘ Qstar, x.2 %ₘ Qstar) := by
    intro x; rw [hprod_eq]; refine Finset.prod_congr rfl (fun P hP => ?_)
    have hPm := hS_mon P hP
    have hPQ : P ∣ Qstar := by rw [hQeq]; exact Finset.dvd_prod_of_mem id hP
    have hmod : ∀ p : K[X], (p %ₘ Qstar) %ₘ P = p %ₘ P := fun p =>
      modByMonic_eq_of_dvd_sub_K hPm (dvd_trans hPQ ⟨-(p /ₘ Qstar), by
        linear_combination Polynomial.modByMonic_add_div p Qstar⟩)
    calc χ P x = χ P (x.1 %ₘ P, x.2 %ₘ P) := hχ_per P hP x
      _ = χ P ((x.1 %ₘ Qstar) %ₘ P, (x.2 %ₘ Qstar) %ₘ P) := by rw [hmod, hmod]
      _ = χ P (x.1 %ₘ Qstar, x.2 %ₘ Qstar) := (hχ_per P hP (x.1 %ₘ Qstar, x.2 %ₘ Qstar)).symm
  refine subBox_fourier_completion_K hQmon hQA hQB x₀ _ hprod_per _ (fun u v => ?_)
  rw [hprod_eq]
  have hW_crt : |(localWalshK (∏ P ∈ S, P) (fun x => ∏ P ∈ S, χ P x) u v : ℝ)| ≤
      ∏ P ∈ S, ((2 : ℝ) ^ (ds.length + 1) * (L : ℝ) * (qK K : ℝ) ^ P.natDegree) := by
    refine abs_localWalshK_finset_prod_le S id χ
      (fun P => (2 : ℝ) ^ (ds.length + 1) * (L : ℝ) * (qK K : ℝ) ^ P.natDegree)
      hS_mon hS_cop hχ_per (fun P hP u' v' => ?_) u v
    obtain ⟨hPX, hγ, hP1, hP2, hUL, hUinj, hnd2, hne⟩ := hgood P hP
    have hIrr := irreducible_of_mem_irredSuppK hP
    have hPQ : P ∣ Qstar := by rw [hQeq]; exact Finset.dvd_prod_of_mem id hP
    let : Fact (Irreducible P) := ⟨hIrr⟩
    let : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    have hb := abs_localWalshK_deltaList_chiMultiPK_tdual_le (hS_mon P hP) hIrr hPX hγ
      (compIsTdiv P) (compCaff P) hP1 hP2 hUinj ds δk (dvd_trans hPQ hku) hnd2 (hne hIrr) u' v'
    have hbR : |(localWalshK P (χ P) u' v' : ℝ)| ≤
        (2 : ℝ) ^ (ds.length + 1) * ((compU P).card : ℝ) * (qK K : ℝ) ^ P.natDegree := by
      exact_mod_cast hb
    exact hbR.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hUL) (by positivity)) (by positivity))
  rw [← hQeq] at hW_crt
  refine hW_crt.trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← hQdeg_sum]

noncomputable def tdualF1PolyK (a₀ : K) (x : K[X] × K[X]) : K[X] :=
  (Polynomial.C a₀ + Polynomial.X * x.2) ^ 2 + Polynomial.X * x.1 ^ 2

omit [Fintype K] in
theorem tdualF1PolyK_eq (a₀ : K) (x : K[X] × K[X]) :
    tdualF1PolyK a₀ x = Polynomial.C (a₀ ^ 2) + Polynomial.X * frobNormMapK x := by
  unfold tdualF1PolyK frobNormMapK
  rw [CharTwo.add_sq, map_pow]
  ring

omit [Fintype K] [CharP K 2] in

theorem eval_zero_tdualF1_add_smul (a₀ : K) (x : K[X] × K[X]) (R t₁ t₂ : K[X]) :
    (Polynomial.C a₀ + Polynomial.X * (x.2 + R * t₂)).eval 0 = a₀ ∧
    (tdualF1PolyK a₀ (x.1 + R * t₁, x.2 + R * t₂)).eval 0 = a₀ ^ 2 ∧
    ∀ w : K[X], (Polynomial.X ∣ tdualF1PolyK a₀ (x.1 + R * t₁, x.2 + R * t₂) + w) ↔
      (Polynomial.X ∣ tdualF1PolyK a₀ x + w) := by
  have hA : (Polynomial.C a₀ + Polynomial.X * (x.2 + R * t₂)).eval 0 = a₀ := by simp
  have hF : (tdualF1PolyK a₀ (x.1 + R * t₁, x.2 + R * t₂)).eval 0 = a₀ ^ 2 := by
    simp [tdualF1PolyK]
  have hF0 : (tdualF1PolyK a₀ x).eval 0 = a₀ ^ 2 := by simp [tdualF1PolyK]
  refine ⟨hA, hF, fun w => ?_⟩
  rw [Polynomial.X_dvd_iff, Polynomial.X_dvd_iff,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_add, Polynomial.eval_add, hF, hF0]

omit [Fintype K] [CharP K 2] in

theorem tdualAffineK_modByMonic_add_smul {R D : K[X]} (hDm : D.Monic) (hDR : D ∣ R)
    (γ : K) (isTdiv : Bool) (c_aff x : K[X] × K[X]) (t₁ t₂ : K[X]) :
    ((tdualAffineK γ isTdiv c_aff (x.1 + R * t₁, x.2 + R * t₂)).1 %ₘ D,
     (tdualAffineK γ isTdiv c_aff (x.1 + R * t₁, x.2 + R * t₂)).2 %ₘ D) =
      ((tdualAffineK γ isTdiv c_aff x).1 %ₘ D, (tdualAffineK γ isTdiv c_aff x).2 %ₘ D) := by
  rw [tdualAffineK_add_smul]
  refine Prod.ext (modByMonic_eq_of_dvd_sub_K hDm ?_) (modByMonic_eq_of_dvd_sub_K hDm ?_)
  · simp only [add_sub_cancel_left]; exact dvd_mul_of_dvd_left hDR _
  · simp only [add_sub_cancel_left]; exact dvd_mul_of_dvd_left hDR _

omit [Fintype K] [CharP K 2] in

theorem comp_tdualAffineK_inv_of_periodic_of_dvd {R D : K[X]} (hDm : D.Monic) (hDR : D ∣ R)
    (γ : K) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (f : (K[X] × K[X]) → ℤ) (hf : ∀ y, f y = f (y.1 %ₘ D, y.2 %ₘ D))
    (x : K[X] × K[X]) (t₁ t₂ : K[X]) :
    f (tdualAffineK γ isTdiv c_aff (x.1 + R * t₁, x.2 + R * t₂)) =
      f (tdualAffineK γ isTdiv c_aff x) := by
  rw [hf, tdualAffineK_modByMonic_add_smul hDm hDR, ← hf]

end GoldbachF2tExp2CorrAux.Part29a
