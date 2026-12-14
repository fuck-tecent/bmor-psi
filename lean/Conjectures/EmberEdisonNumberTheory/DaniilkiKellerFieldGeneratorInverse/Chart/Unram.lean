import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Chart.DVRCore
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Algebraic.Integral
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Chart/Unram.lean
-/

open Polynomial

namespace RationalFibre.Chart

 

section Over

variable {L Ω : Type*} [Field L] [Field Ω]

 
theorem exists_comap_eq (f : L →+* Ω) (V : ValuationSubring L) :
    ∃ 𝒱 : ValuationSubring Ω, ∀ a : L, f a ∈ 𝒱 ↔ a ∈ V := by
  obtain ⟨𝒱, hle, hloc⟩ := (LocalSubring.map f V.toLocalSubring).exists_le_valuationSubring
  refine ⟨𝒱, fun a => ⟨fun h => ?_, fun h => hle (Subring.mem_map.mpr ⟨a, h, rfl⟩)⟩⟩
  by_contra ha
  have ha0 : a ≠ 0 := by rintro rfl; exact ha V.zero_mem
  have hinv : a⁻¹ ∈ V := (V.mem_or_inv_mem a).resolve_left ha
  have hb : f a⁻¹ ∈ (LocalSubring.map f V.toLocalSubring).toSubring :=
    Subring.mem_map.mpr ⟨a⁻¹, hinv, rfl⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f a⁻¹, hb⟩) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨f a, h⟩, ?_⟩
    apply Subtype.ext
    change f a⁻¹ * f a = 1
    rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
  have hu2 : IsUnit (⟨f a⁻¹, hb⟩ : (LocalSubring.map f V.toLocalSubring).toSubring) :=
    hloc.map_nonunit _ hu
  obtain ⟨c, hc⟩ := hu2.exists_right_inv
  obtain ⟨d, hd, hdc⟩ := Subring.mem_map.mp c.2
  have h1 : f (a⁻¹ * d) = f 1 := by
    rw [map_mul, hdc, map_one]
    exact congrArg Subtype.val hc
  have h2 : a⁻¹ * d = 1 := f.injective h1
  have h3 : d = a := by
    have := congrArg (a * ·) h2
    simp only [mul_one, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul] at this
    exact this
  exact ha (h3 ▸ hd)

 
theorem valuation_lt_one_iff' (A : ValuationSubring L) (x : L) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]

 
theorem lt_one_comap_iff (f : L →+* Ω) {V : ValuationSubring L} {𝒱 : ValuationSubring Ω}
    (h𝒱 : ∀ a : L, f a ∈ 𝒱 ↔ a ∈ V) (a : L) : 𝒱.valuation (f a) < 1 ↔ V.valuation a < 1 := by
  rw [valuation_lt_one_iff', valuation_lt_one_iff', ← map_inv₀, h𝒱, map_eq_zero]

end Over

 

section Unif

variable {E : Type*} [Field E] {V : ValuationSubring E} {π : E}

 
theorem IsUniformizer.dvd_of_lt_one (hπ : IsUniformizer V π) (c : V) (hc : V.valuation (c : E) < 1) :
    (⟨π, hπ.mem⟩ : V) ∣ c := by
  by_cases hc0 : (c : E) = 0
  · exact ⟨0, Subtype.ext (by rw [hc0]; exact (mul_zero π).symm)⟩
  have hord := (hπ.val_lt_one_iff hc0).mp hc
  have hπi : π⁻¹ ≠ 0 := inv_ne_zero hπ.ne_zero
  have hd : π⁻¹ * (c : E) ∈ V := by
    rw [hπ.mem_iff (mul_ne_zero hπi hc0), hπ.ord_mul hπi hc0, hπ.ord_inv hπ.ne_zero, hπ.ord_self]
    omega
  refine ⟨⟨_, hd⟩, Subtype.ext ?_⟩
  show (c : E) = π * (π⁻¹ * c)
  rw [← mul_assoc, mul_inv_cancel₀ hπ.ne_zero, one_mul]

 
theorem IsUniformizer.of_val_eq (hπ : IsUniformizer V π) {τ : E} (h : V.valuation τ = V.valuation π) :
    IsUniformizer V τ where
  ne_zero := by
    intro h0
    rw [h0, map_zero] at h
    exact hπ.val_pos.ne h
  lt_one := h ▸ hπ.lt_one
  zpow := fun a ha => by rw [h]; exact hπ.zpow a ha

end Unif

 
theorem pow_sub_eq_zpow_of_mul_eq {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {γ w : Γ}
    (hγ : γ ≠ 0) (hw : w ≠ 0) {a b : ℤ} {i j : ℕ} (hij : i < j)
    (h : γ ^ a * w ^ i = γ ^ b * w ^ j) : w ^ (j - i) = γ ^ (a - b) := by
  have hj : w ^ j = w ^ i * w ^ (j - i) := by rw [← pow_add]; congr 1; omega
  rw [hj] at h
  rw [zpow_sub₀ hγ, eq_div_iff (zpow_ne_zero _ hγ)]
  apply mul_left_cancel₀ (pow_ne_zero i hw)
  calc w ^ i * (w ^ (j - i) * γ ^ b) = γ ^ b * (w ^ i * w ^ (j - i)) := by
        rw [mul_comm (γ ^ b) _, mul_assoc]
    _ = γ ^ a * w ^ i := h.symm
    _ = w ^ i * γ ^ a := mul_comm _ _

 
theorem exists_den {E : Type*} [Field E] (V : ValuationSubring E) (q : E[X]) : ∃ d : E, d ≠ 0 ∧ ∀ i, d * q.coeff i ∈ V := by
  classical
  refine ⟨∏ i ∈ q.support, (if q.coeff i ∈ V then 1 else (q.coeff i)⁻¹), ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro i hi
    split_ifs with h
    · exact one_ne_zero
    · exact inv_ne_zero (mem_support_iff.mp hi)
  · intro i
    by_cases hi : i ∈ q.support
    · rw [← Finset.mul_prod_erase _ _ hi, mul_right_comm]
      refine mul_mem ?_ (prod_mem fun j _ => ?_)
      swap
      · split_ifs with h
        · exact V.one_mem
        · exact (V.mem_or_inv_mem _).resolve_left h
      · split_ifs with h
        · rw [one_mul]; exact h
        · rw [inv_mul_cancel₀ (mem_support_iff.mp hi)]; exact V.one_mem
    · rw [notMem_support_iff.mp hi, mul_zero]
      exact V.zero_mem

 

section LemmaU

variable {E E' : Type*} [Field E] [Field E'] [Algebra E E']
  {V : ValuationSubring E} {V' : ValuationSubring E'}
  (hover : ∀ a : E, algebraMap E E' a ∈ V' ↔ a ∈ V)

include hover

 
theorem val'_eq_one {a : E} (ha : V.valuation a = 1) : V'.valuation (algebraMap E E' a) = 1 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact zero_ne_one ha
  have h1 : a ∈ V := (V.valuation_le_one_iff a).mp ha.le
  have h2 : a⁻¹ ∈ V := (V.valuation_le_one_iff _).mp (by rw [map_inv₀, ha, inv_one])
  apply val_eq_one_of_mem_of_inv_mem V' ((RationalFibre.hom_apply_ne_zero _).mpr ha0) ((hover a).2 h1)
  rw [← map_inv₀]
  exact (hover _).2 h2

theorem val'_lt_one_iff (a : E) : V'.valuation (algebraMap E E' a) < 1 ↔ V.valuation a < 1 :=
  lt_one_comap_iff (algebraMap E E') hover a

 
theorem val'_eq_zpow {π : E} (hπ : IsUniformizer V π) {a : E} (ha : a ≠ 0) :
    V'.valuation (algebraMap E E' a) = V'.valuation (algebraMap E E' π) ^ hπ.ord a := by
  obtain ⟨e, -, -, he1, hae⟩ := hπ.exists_unit_mul ha
  have h := congrArg (fun t => V'.valuation (algebraMap E E' t)) hae
  simp only [map_mul, map_zpow₀] at h
  rw [h, val'_eq_one hover he1, mul_one]

 
theorem exists_pow_eq_zpow {π : E} (hπ : IsUniformizer V π) [Algebra.IsAlgebraic E E'] {z : E'}
    (hz : z ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ a : ℤ, V'.valuation z ^ N = V'.valuation (algebraMap E E' π) ^ a := by
  classical
  set γ := V'.valuation (algebraMap E E' π)
  have hγ : γ ≠ 0 := (Valuation.ne_zero_iff _).mpr ((RationalFibre.hom_apply_ne_zero _).mpr hπ.ne_zero)
  have hvz : V'.valuation z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
  obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := E) z
  by_contra H
  push Not at H
  rw [aeval_eq_sum_range] at hp
  set f : ℕ → E' := fun i => p.coeff i • z ^ i
  have hd : ∀ i ∈ Finset.range (p.natDegree + 1), ∀ j ∈ Finset.range (p.natDegree + 1),
      f i ≠ 0 → V'.valuation (f i) = V'.valuation (f j) → i = j := by
    intro i _ j _ hne heq
    by_contra hij
    have hi0 : p.coeff i ≠ 0 := by
      intro h; apply hne; simp only [f, h, zero_smul]
    have hne' : f j ≠ 0 := by
      intro h; rw [h, map_zero] at heq; exact hne ((Valuation.zero_iff _).mp heq)
    have hj0 : p.coeff j ≠ 0 := by
      intro h; apply hne'; simp only [f, h, zero_smul]
    simp only [f, Algebra.smul_def, map_mul, map_pow, val'_eq_zpow hover hπ hi0,
      val'_eq_zpow hover hπ hj0] at heq
    rcases lt_or_gt_of_ne hij with h | h
    · exact H (j - i) (by omega) _ (pow_sub_eq_zpow_of_mul_eq hγ hvz h heq)
    · exact H (i - j) (by omega) _ (pow_sub_eq_zpow_of_mul_eq hγ hvz h heq.symm)
  have h0 := sum_eq_zero_of_distinct V'.valuation _ f hd hp p.natDegree
    (Finset.mem_range.mpr (Nat.lt_succ_self _))
  simp only [f, Algebra.smul_def] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · rw [map_eq_zero, coeff_natDegree, leadingCoeff_eq_zero] at h
    exact hp0 h
  · exact pow_ne_zero _ hz h

 
noncomputable def inclV : V →+* V' :=
  ((algebraMap E E').comp V.subtype).codRestrict V' (fun a => (hover a).2 a.2)

 
noncomputable def evW {η : E'} (hηV : η ∈ V') : V[X] →+* V' :=
  Polynomial.eval₂RingHom (inclV hover) ⟨η, hηV⟩

theorem coe_evW {η : E'} (hηV : η ∈ V') (q : V[X]) :
    ((evW hover hηV q : V') : E') = q.eval₂ ((algebraMap E E').comp V.subtype) η := by
  have h := Polynomial.hom_eval₂ q (inclV hover) V'.subtype ⟨η, hηV⟩
  exact h

 
theorem exists_multiplier {π : E} (hπ : IsUniformizer V π) {n : ℕ} (hn : V.valuation (n : E) = 1)
    {ε : E} (hε : V.valuation ε = 1) {η : E'} (hη : η ^ n = algebraMap E E' ε) (hηV : η ∈ V') :
    ∃ s : V[X], V'.valuation (evW hover hηV s : E') = 1 ∧
      ∀ q : V[X], V'.valuation (evW hover hηV q : E') < 1 →
        ∃ u : V[X], (evW hover hηV s : E') * evW hover hηV q =
          algebraMap E E' π * evW hover hηV u := by
  classical
  set ev := evW hover hηV
  set ρ : V[X] →+* IsLocalRing.ResidueField V' := (IsLocalRing.residue V').comp ev
  set P := RingHom.ker ρ
  haveI : P.IsPrime := RingHom.ker_isPrime ρ
  set red : V[X] →+* (IsLocalRing.ResidueField V)[X] := Polynomial.mapRingHom (IsLocalRing.residue V)
  have hred : Function.Surjective red := Polynomial.map_surjective _ IsLocalRing.residue_surjective
  set πV : V := ⟨π, hπ.mem⟩
  
  have hker : ∀ q : V[X], red q = 0 → ∃ u : V[X], q = C πV * u := by
    intro q hq
    have hmem : q ∈ Ideal.map (C : V →+* V[X]) (Ideal.span {πV}) := by
      rw [Ideal.mem_map_C_iff]
      intro i
      rw [Ideal.mem_span_singleton]
      have hc : IsLocalRing.residue V (q.coeff i) = 0 := by
        have := congrArg (fun r : (IsLocalRing.ResidueField V)[X] => r.coeff i) hq
        simpa [red, Polynomial.coeff_map] using this
      rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at hc
      exact hπ.dvd_of_lt_one _ hc
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hmem
    exact hmem
  have hπV' : ρ (C πV) = 0 := by
    simp only [ρ, RingHom.comp_apply, ev, evW, Polynomial.coe_eval₂RingHom, eval₂_C]
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    exact (val'_lt_one_iff hover π).mpr hπ.lt_one
  have hkerle : RingHom.ker red ≤ P := by
    intro q hq
    obtain ⟨u, rfl⟩ := hker q hq
    rw [RingHom.mem_ker, map_mul, hπV', zero_mul]
  haveI hPbar : (P.map red).IsPrime := Ideal.map_isPrime_of_surjective hred hkerle
  set g := Submodule.IsPrincipal.generator (P.map red)
  have hg : ∀ r, r ∈ P.map red ↔ g ∣ r := fun r => Submodule.IsPrincipal.mem_iff_generator_dvd _
  have hgu : ¬ IsUnit g := by
    intro hu
    apply hPbar.ne_top
    rw [Ideal.eq_top_iff_one, hg]
    exact hu.dvd
  
  have hεV : ε ∈ V := (V.valuation_le_one_iff ε).mp hε.le
  set εV : V := ⟨ε, hεV⟩
  set f0 : V[X] := X ^ n - C εV
  have hev0 : ev f0 = 0 := by
    apply Subtype.ext
    simp only [f0, ev, evW, Polynomial.coe_eval₂RingHom, eval₂_sub, eval₂_X_pow, eval₂_C]
    show η ^ n - algebraMap E E' ε = 0
    rw [hη, sub_self]
  have hf0 : f0 ∈ P := by
    rw [RingHom.mem_ker]
    simp only [ρ, RingHom.comp_apply, hev0, map_zero]
  have hredf0 : red f0 = X ^ n - C (IsLocalRing.residue V εV) := by
    simp [red, f0]
  have hsep : Squarefree (red f0) := by
    rw [hredf0]
    apply Polynomial.Separable.squarefree
    apply separable_X_pow_sub_C
    · rw [← map_natCast (IsLocalRing.residue V) n, IsLocalRing.residue_ne_zero_iff_isUnit,
        ValuationSubring.valuation_eq_one_iff]
      simpa using hn
    · rw [IsLocalRing.residue_ne_zero_iff_isUnit, ValuationSubring.valuation_eq_one_iff]
      exact hε
  obtain ⟨hbar, hgh⟩ : g ∣ red f0 := (hg _).mp (Ideal.mem_map_of_mem _ hf0)
  have hndvd : ¬ g ∣ hbar := by
    rintro ⟨r, hr⟩
    apply hgu
    apply hsep g
    exact ⟨r, by rw [hgh, hr, mul_assoc]⟩
  obtain ⟨s, hs⟩ := hred hbar
  refine ⟨s, ?_, ?_⟩
  · have hsP : s ∉ P := by
      intro hsP
      apply hndvd
      rw [← hs]
      exact (hg _).mp (Ideal.mem_map_of_mem _ hsP)
    rw [RingHom.mem_ker] at hsP
    have hu := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hsP
    exact (V'.valuation_eq_one_iff _).mp hu
  · intro q hq
    have hqP : q ∈ P := by
      rw [RingHom.mem_ker]
      simp only [ρ, RingHom.comp_apply]
      rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      exact hq
    obtain ⟨r, hr⟩ := (hg _).mp (Ideal.mem_map_of_mem red hqP)
    obtain ⟨r', hr'⟩ := hred r
    have h0 : red (s * q - f0 * r') = 0 := by
      rw [map_sub, map_mul, map_mul, hs, hr', hr, hgh]
      ring
    obtain ⟨u, hu⟩ := hker _ h0
    refine ⟨u, ?_⟩
    have h1 := congrArg (fun t => ((ev t : V') : E')) hu
    simp only [map_sub, map_mul, hev0, zero_mul, sub_zero] at h1
    have hC : ((ev (C πV) : V') : E') = algebraMap E E' π := by
      simp only [ev, evW, Polynomial.coe_eval₂RingHom, eval₂_C]
      rfl
    rw [← hC]
    exact_mod_cast h1

 
theorem val_eta_eq_one {n : ℕ} (hn : V.valuation (n : E) = 1) {ε : E} (hε : V.valuation ε = 1)
    {η : E'} (hη : η ^ n = algebraMap E E' ε) : V'.valuation η = 1 := by
  have h1 : V'.valuation η ^ n = 1 := by rw [← map_pow, hη, val'_eq_one hover hε]
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, map_zero] at hn
    exact zero_ne_one hn
  exact (pow_eq_one_iff_of_nonneg zero_le hn0).mp h1



 
theorem lemmaU {π : E} (hπ : IsUniformizer V π) {n : ℕ} (hn : V.valuation (n : E) = 1)
    {ε : E} (hε : V.valuation ε = 1) {η : E'} (hη : η ^ n = algebraMap E E' ε)
    (hgen : ∀ z : E', ∃ q : E[X], aeval η q = z) [Algebra.IsAlgebraic E E'] :
    IsUniformizer V' (algebraMap E E' π) := by
  classical
  set γ := V'.valuation (algebraMap E E' π)
  have hπ0' : algebraMap E E' π ≠ 0 := (RationalFibre.hom_apply_ne_zero _).mpr hπ.ne_zero
  have hγ0 : 0 < γ := lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).mpr hπ0'))
  have hγ1 : γ < 1 := (val'_lt_one_iff hover π).mpr hπ.lt_one
  have anti := zpow_right_strictAnti₀ hγ0 hγ1
  have hηV : η ∈ V' := (V'.valuation_le_one_iff η).mp (val_eta_eq_one hover hn hε hη).le
  obtain ⟨s, hs1, hs⟩ := exists_multiplier hover hπ hn hε hη hηV
  set ev := evW hover hηV
  
  have hW : ∀ q : V[X], (ev q : E') ≠ 0 → ∃ j : ℤ, V'.valuation (ev q : E') = γ ^ j := by
    intro q hq
    obtain ⟨N, hN, a, ha⟩ := exists_pow_eq_zpow hover hπ hq
    have key : ∀ b : ℕ, ∀ q : V[X], (ev q : E') ≠ 0 → V'.valuation (ev q : E') ^ N = γ ^ (b : ℤ) →
        ∃ j : ℤ, V'.valuation (ev q : E') = γ ^ j := by
      intro b
      induction b using Nat.strong_induction_on with
      | _ b ih =>
        intro q hq hqb
        have hle : V'.valuation (ev q : E') ≤ 1 := (V'.valuation_le_one_iff _).mpr (ev q).2
        rcases lt_or_eq_of_le hle with hlt | heq
        · obtain ⟨u, hu⟩ := hs q hlt
          have hu0 : (ev u : E') ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hu
            rcases mul_eq_zero.mp hu with h | h
            · rw [h, map_zero] at hs1; exact zero_ne_one hs1
            · exact hq h
          have hvu : V'.valuation (ev u : E') * γ = V'.valuation (ev q : E') := by
            have := congrArg V'.valuation hu
            rw [map_mul, map_mul, hs1, one_mul] at this
            rw [this, mul_comm]
          have hun : V'.valuation (ev u : E') ^ N = γ ^ ((b : ℤ) - N) := by
            rw [zpow_sub₀ hγ0.ne', ← hqb, ← hvu, mul_pow, zpow_natCast,
              mul_div_cancel_right₀ _ (pow_ne_zero _ hγ0.ne')]
          have hbN : (N : ℤ) ≤ b := by
            have hle' : V'.valuation (ev u : E') ^ N ≤ 1 :=
              pow_le_one₀ zero_le ((V'.valuation_le_one_iff _).mpr (ev u).2)
            rw [hun, ← zpow_zero γ] at hle'
            have := anti.le_iff_ge.mp hle'
            omega
          obtain ⟨j, hj⟩ := ih (b - N) (by omega) u hu0 (by rw [hun]; congr 1; omega)
          exact ⟨j + 1, by rw [← hvu, hj, zpow_add_one₀ hγ0.ne']⟩
        · exact ⟨0, by rw [heq, zpow_zero]⟩
    have ha0 : 0 ≤ a := by
      have hle' : V'.valuation (ev q : E') ^ N ≤ 1 :=
        pow_le_one₀ zero_le ((V'.valuation_le_one_iff _).mpr (ev q).2)
      rw [ha, ← zpow_zero γ] at hle'
      exact anti.le_iff_ge.mp hle'
    exact key a.toNat q hq (by rw [ha, Int.toNat_of_nonneg ha0])
  refine ⟨hπ0', hγ1, fun z hz => ?_⟩
  obtain ⟨q, rfl⟩ := hgen z
  obtain ⟨d, hd0, hd⟩ := exists_den V q
  have hlift : C d * q ∈ Polynomial.lifts V.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [coeff_C_mul]
    exact ⟨⟨_, hd i⟩, rfl⟩
  obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts _).mp hlift
  have hev : (ev q' : E') = algebraMap E E' d * aeval η q := by
    rw [coe_evW, ← Polynomial.eval₂_map, hq', ← aeval_def, map_mul, aeval_C]
  have hne : (ev q' : E') ≠ 0 := by
    rw [hev]; exact mul_ne_zero ((RationalFibre.hom_apply_ne_zero _).mpr hd0) hz
  obtain ⟨j, hj⟩ := hW q' hne
  refine ⟨j - hπ.ord d, ?_⟩
  have h2 := congrArg V'.valuation hev
  rw [map_mul, val'_eq_zpow hover hπ hd0, hj] at h2
  rw [zpow_sub₀ hγ0.ne', h2, mul_div_cancel_left₀ _ (zpow_ne_zero _ hγ0.ne')]

end LemmaU

end RationalFibre.Chart
