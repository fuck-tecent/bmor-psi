import Conjectures.Erdos.P269.Part06
noncomputable section
/- Inlined local module QuantLogMultiplicityDegree. -/
section


/-! Numerical comparisons that retain the degree in the multiplicity obstruction. -/

namespace Erdos269Proof

/-- The degree comparisons of the stabilizer construction imply a bound
that retains the full subgroup degree. -/
theorem multiplicity_preserve_stabilizer_degree {T c D F R : ℕ} {degH degJ degA degG : ℤ}
    (hc : c ≤ D) (hFR : F ≤ R) (hH : 0 ≤ degH)
    (h1 : (((T / c + 1) ^ c : ℕ) : ℤ) * degJ ≤ degA)
    (h2 : (R : ℤ) * degH ≤ degJ) (h3 : degA ≤ degG) :
    (((T ^ c * F : ℕ) : ℤ) * degH) ≤ (((D ^ D : ℕ) : ℤ) * degG) := by
  have hp : T ^ c ≤ c ^ c * (T / c + 1) ^ c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp
    · rw [← mul_pow]
      exact Nat.pow_le_pow_left (Nat.lt_mul_div_succ T h).le c
  have hcD : c ^ c ≤ D ^ D := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · rcases Nat.eq_zero_or_pos D with rfl | hD
      · simp
      · simpa only [pow_zero] using Nat.one_le_pow _ _ hD
    · exact (Nat.pow_le_pow_left hc c).trans (Nat.pow_le_pow_right (h.trans_le hc) hc)
  have hJ : 0 ≤ degJ := (mul_nonneg (by positivity) hH).trans h2
  have hG : 0 ≤ degG := ((mul_nonneg (by positivity) hJ).trans h1).trans h3
  let P : ℤ := ((T / c + 1) ^ c : ℕ)
  let C : ℤ := (c ^ c : ℕ)
  have hfirst : ((T ^ c * F : ℕ) : ℤ) ≤ C * P * R := by
    dsimp [C, P]
    exact_mod_cast Nat.mul_le_mul hp hFR
  calc
    ((T ^ c * F : ℕ) : ℤ) * degH ≤ (C * P * R) * degH :=
      mul_le_mul_of_nonneg_right hfirst hH
    _ = C * (P * ((R : ℤ) * degH)) := by ring
    _ ≤ C * (P * degJ) := by gcongr
    _ ≤ C * degA := by gcongr
    _ ≤ C * degG := by gcongr
    _ ≤ ((D ^ D : ℕ) : ℤ) * degG := by
      apply mul_le_mul_of_nonneg_right _ hG
      exact Int.ofNat_le.mpr hcD

/-- The grid size lower bound can enter a Hilbert polynomial comparison
without floor functions in the test polynomial. -/
theorem character_grid_polynomial_growth {d C m : ℕ} (hd : 0 < d) (H : ℕ → ℕ)
    (hgrid : ∀ L t : ℕ, C + d * L ≤ t → m * (L + 1) ^ d ≤ H t) :
    ∀ᶠ t : ℕ in Filter.atTop, m * t ^ d ≤ (2 * d) ^ d * H t := by
  filter_upwards [Filter.eventually_ge_atTop (2 * C)] with t ht
  let L := t / (2 * d)
  have hL : 2 * d * L ≤ t := by
    simpa only [Nat.mul_comm (2 * d)] using Nat.div_mul_le_self t (2 * d)
  have hfit : C + d * L ≤ t := by
    rw [mul_assoc] at hL
    omega
  have hmajor : t ≤ (2 * d) * (L + 1) := (Nat.lt_mul_div_succ t (by omega : 0 < 2 * d)).le
  calc
    m * t ^ d ≤ m * ((2 * d) * (L + 1)) ^ d :=
      Nat.mul_le_mul_left m (Nat.pow_le_pow_left hmajor d)
    _ = (2 * d) ^ d * (m * (L + 1) ^ d) := by rw [mul_pow]; ring
    _ ≤ (2 * d) ^ d * H t := Nat.mul_le_mul_left _ (hgrid L t hfit)

end Erdos269Proof

end

/- Inlined local module QuantLogUpstreamMultiplicity. -/
section





/- Public source module StrongSix.CM.Compat -/
section
/-
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan, Yongle Hu
-/
-- Compatibility layer for the port of Guan–Hu's Cohen–Macaulay files
-- (github.com/Thmoas-Guan/mathlib4_fork, branch ABS-Criterion-Project-new, commit 0ff6e01f, Apache-2.0).
-- Part A: the fork's names for depth lemmas that Mathlib upstreamed under new names.
-- Part B: fork lemmas not (yet) in Mathlib, copied from `Regular/Depth.lean` (l. 742–1036) and
-- `KrullDimension/Polynomial.lean` (l. 40–221). Fixes are marked `PORT`.

universe w v u

open IsLocalRing LinearMap
open RingTheory.Sequence Ideal CategoryTheory Abelian Limits

variable {R : Type u} [CommRing R] [Small.{v} R]

open Pointwise ModuleCat IsSMulRegular

/-! ### Part A: renames -/

/-- Fork name for `ModuleCat.depth` (a abbreviation, so that `rw` with either name works). -/


lemma ext_subsingleton_of_lt_moduleDepth {N M : ModuleCat.{v} R} {i : ℕ}
    (lt : i < ModuleCat.depth N M) : Subsingleton (Ext N M i) :=
  ModuleCat.subsingleton_ext_of_lt_depth lt

lemma moduleDepth_eq_depth_of_supp_eq [IsNoetherianRing R] (I : Ideal R)
    (N M : ModuleCat.{v} R) [Module.Finite R M] [Module.Finite R N]
    [Nontrivial M] [Nontrivial N] (smul_lt : I • (⊤ : Submodule R M) < ⊤)
    (hsupp : Module.support R N = PrimeSpectrum.zeroLocus I) :
    ModuleCat.depth N M = I.depth M :=
  ModuleCat.depth_eq_depth_of_support_eq I N M smul_lt hsupp

lemma moduleDepth_eq_of_iso_fst (M : ModuleCat.{v} R) {N N' : ModuleCat.{v} R} (e : N ≅ N') :
    ModuleCat.depth N M = ModuleCat.depth N' M := ModuleCat.depth_eq_of_iso_left M e

lemma moduleDepth_eq_of_iso_snd (N : ModuleCat.{v} R) {M M' : ModuleCat.{v} R} (e : M ≅ M') :
    ModuleCat.depth N M = ModuleCat.depth N M' := ModuleCat.depth_eq_of_iso_right N e

lemma moduleDepth_eq_zero_of_hom_nontrivial (N M : ModuleCat.{v} R) :
    ModuleCat.depth N M = 0 ↔ Nontrivial (N →ₗ[R] M) := ModuleCat.depth_eq_zero_iff_nontrivial_linearMap N M

lemma moduleDepth_ge_min_of_shortExact_snd_fst
    (S : ShortComplex (ModuleCat.{v} R)) (hS : S.ShortExact)
    (N : ModuleCat.{v} R) : ModuleCat.depth S.X₂ N ≥ ModuleCat.depth S.X₁ N ⊓ ModuleCat.depth S.X₃ N :=
  ModuleCat.depth_min_fst_trd_le_snd_left S hS N

lemma moduleDepth_eq_sSup_length_regular [IsNoetherianRing R] (I : Ideal R)
    (N M : ModuleCat.{v} R) [Module.Finite R M] [Module.Finite R N]
    [Nontrivial M] [Nontrivial N] (smul_lt : I • (⊤ : Submodule R M) < ⊤)
    (hsupp : Module.support R N = PrimeSpectrum.zeroLocus I) :
    ModuleCat.depth N M = sSup {(List.length rs : ℕ∞) | (rs : List R)
    (_ : RingTheory.Sequence.IsRegular M rs) (_ : ∀ r ∈ rs, r ∈ I) } :=
  ModuleCat.depth_eq_sSup_length_isRegular I N M smul_lt hsupp

lemma IsLocalRing.depth_eq_sSup_length_regular [IsLocalRing R] [IsNoetherianRing R]
    (M : ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M] :
    IsLocalRing.depth M = sSup {(List.length rs : ℕ∞) | (rs : List R)
    (_ : RingTheory.Sequence.IsRegular M rs) (_ : ∀ r ∈ rs, r ∈ maximalIdeal R) } :=
  IsLocalRing.depth_eq_sSup_length_isRegular M

lemma IsLocalRing.ideal_depth_eq_sSup_length_regular [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (netop : I ≠ ⊤) (M : ModuleCat.{v} R) [Module.Finite R M]
    [Nontrivial M] : I.depth M = sSup {(List.length rs : ℕ∞) | (rs : List R)
    (_ : RingTheory.Sequence.IsRegular M rs) (_ : ∀ r ∈ rs, r ∈ I) } :=
  IsLocalRing.ideal_depth_eq_sSup_length_isRegular I netop M

/-! ### Part B: fork lemmas missing from Mathlib -/

section depth

lemma moduleDepth_quotSMulTop_succ_eq_moduleDepth (N M : ModuleCat.{v} R) (x : R)
    (reg : IsSMulRegular M x) (mem : x ∈ Module.annihilator R N) :
    ModuleCat.depth N (ModuleCat.of R (QuotSMulTop x M)) + 1 = ModuleCat.depth N M := by
  simp only [ModuleCat.depth, add_comm]  -- PORT: unfold `ModuleCat.depth`
  have iff (i : ℕ) : Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop x M)) i) ↔
    (Subsingleton (Ext N M i) ∧ Subsingleton (Ext N M (i + 1))) := by
    refine ⟨fun h ↦ ?_, fun ⟨h1, h3⟩ ↦ ?_⟩
    · constructor
      · exact @Function.Injective.subsingleton _ _ _ ((AddCommGrpCat.mono_iff_injective _).mp
          (ShortComplex.Exact.mono_g
          (Ext.covariant_sequence_exact₂' N reg.smulShortComplex_shortExact i)
          (Ext.postcomp_smul_id_eq_zero_of_mem_annihilator mem i))) h
      · exact @Function.Surjective.subsingleton _ _ _ h ((AddCommGrpCat.epi_iff_surjective _).mp
          (ShortComplex.Exact.epi_f
          (Ext.covariant_sequence_exact₁' N reg.smulShortComplex_shortExact i (i + 1) rfl)
          (Ext.postcomp_smul_id_eq_zero_of_mem_annihilator mem (i + 1))))
    · exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
        (Ext.covariant_sequence_exact₃' N reg.smulShortComplex_shortExact i (i + 1) rfl)
        ((@AddCommGrpCat.isZero_of_subsingleton _ h1).eq_zero_of_src _)
        ((@AddCommGrpCat.isZero_of_subsingleton _ h3).eq_zero_of_tgt _)
  apply le_antisymm
  · rw [ENat.add_sSup ⟨0, by simp⟩]
    apply iSup_le (fun n ↦ iSup_le (fun hn ↦ ?_))
    apply le_sSup
    intro i hi
    by_cases eq0 : i = 0
    · rw [eq0, Ext.addEquiv₀.subsingleton_congr, ModuleCat.homAddEquiv.subsingleton_congr]
      exact linearMap_subsingleton_of_mem_annihilator reg mem
    · have eq : i - 1 + 1 = i := Nat.sub_one_add_one eq0
      have : i - 1 < n := by
        enat_to_nat
        omega
      have := ((iff (i - 1)).mp (hn (i - 1) this)).2
      simpa only [eq] using this
  · apply sSup_le (fun n hn ↦ ?_)
    by_cases eq0 : n = 0
    · simp [eq0]
    · have : n - 1 + 1 = n := by
        enat_to_nat
        omega
      rw [add_comm, ← this]
      apply add_le_add_left
      apply le_sSup
      intro i hi
      have lt2 : i + 1 < n := by
        enat_to_nat
        omega
      have lt1 : i < n := lt_of_le_of_lt (self_le_add_right _ _) lt2
      exact (iff i).mpr ⟨hn i lt1, hn (i + 1) lt2⟩

lemma Ideal.depth_quotSMulTop_succ_eq_moduleDepth (I : Ideal R) (M : ModuleCat.{v} R) (x : R)
    (reg : IsSMulRegular M x) (mem : x ∈ I) :
    I.depth (ModuleCat.of R (QuotSMulTop x M)) + 1 = I.depth M := by
  apply moduleDepth_quotSMulTop_succ_eq_moduleDepth _ M x reg
  simpa [LinearEquiv.annihilator_eq (Shrink.linearEquiv R (R ⧸ I)), Ideal.annihilator_quotient]

lemma IsLocalRing.depth_quotSMulTop_succ_eq_moduleDepth [IsLocalRing R] (M : ModuleCat.{v} R)
    (x : R) (reg : IsSMulRegular M x) (mem : x ∈ maximalIdeal R) :
    IsLocalRing.depth (ModuleCat.of R (QuotSMulTop x M)) + 1 = IsLocalRing.depth M :=
  (maximalIdeal R).depth_quotSMulTop_succ_eq_moduleDepth M x reg mem

lemma moduleDepth_quotient_regular_sequence_add_length_eq_moduleDepth (N M : ModuleCat.{v} R)
    (rs : List R) (reg : IsWeaklyRegular M rs) (h : ∀ r ∈ rs, r ∈ Module.annihilator R N) :
    ModuleCat.depth N (ModuleCat.of R (M ⧸ (Ideal.ofList rs) • (⊤ : Submodule R M))) + rs.length =
    ModuleCat.depth N M := by
  generalize len : rs.length = n
  induction n generalizing M rs
  · rw [List.length_eq_zero_iff.mp len, Ideal.ofList_nil, Submodule.bot_smul]
    simpa using moduleDepth_eq_of_iso_snd N (Submodule.quotEquivOfEqBot ⊥ rfl).toModuleIso
  · rename_i n hn
    match rs with
    | [] => simp at len
    | x :: rs' =>
      simp only [Nat.cast_add, Nat.cast_one]
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      have : IsSMulRegular M x := ((isWeaklyRegular_cons_iff M _ _).mp reg).1
      rw [moduleDepth_eq_of_iso_snd N
        (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x rs').toModuleIso,
        ← moduleDepth_quotSMulTop_succ_eq_moduleDepth N M x this (h x List.mem_cons_self),
        ← hn (ModuleCat.of R (QuotSMulTop x M)) rs' ((isWeaklyRegular_cons_iff M _ _).mp reg).2
        (fun r hr ↦ h r (List.mem_cons_of_mem x hr)) len, add_assoc]

lemma ideal_depth_quotient_regular_sequence_add_length_eq_ideal_depth (I : Ideal R)
    (M : ModuleCat.{v} R) (rs : List R) (reg : IsWeaklyRegular M rs)
    (h : ∀ r ∈ rs, r ∈ I) :
    I.depth (ModuleCat.of R (M ⧸ (Ideal.ofList rs) • (⊤ : Submodule R M))) + rs.length =
    I.depth M := by
  apply moduleDepth_quotient_regular_sequence_add_length_eq_moduleDepth _ M rs reg
  convert h
  rw [LinearEquiv.annihilator_eq (Shrink.linearEquiv R (R ⧸ I)), Ideal.annihilator_quotient]

lemma depth_quotient_regular_sequence_add_length_eq_depth [IsLocalRing R]
    (M : ModuleCat.{v} R) (rs : List R)
    (reg : IsRegular M rs) :
    IsLocalRing.depth (ModuleCat.of R (M ⧸ (Ideal.ofList rs) • (⊤ : Submodule R M))) + rs.length =
    IsLocalRing.depth M := by
  apply ideal_depth_quotient_regular_sequence_add_length_eq_ideal_depth _ M rs reg.toIsWeaklyRegular
  intro r hr
  simp only [mem_maximalIdeal, mem_nonunits_iff]
  by_contra isu
  absurd reg.2
  simp [eq_top_of_isUnit_mem (ofList rs) (Ideal.subset_span hr) isu]

section ring

lemma IsLocalRing.depth_eq_of_ringEquiv {R R' : Type*} [CommRing R] [CommRing R']
    [IsLocalRing R] [IsNoetherianRing R] [IsLocalRing R'] [IsNoetherianRing R'] (e : R ≃+* R') :
    IsLocalRing.depth (ModuleCat.of R R) = IsLocalRing.depth (ModuleCat.of R' R') := by
  let _ : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  let _ : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.symm _ _
  let e' : R ≃ₛₗ[e.toRingHom] R' := {
    __ := e
    map_smul' a b := by simp }
  simp only [depth_eq_sSup_length_regular]
  congr!
  rename_i n
  refine ⟨fun ⟨rs, reg, mem, len⟩ ↦ ?_, fun ⟨rs, reg, mem, len⟩ ↦ ?_⟩
  · use List.map e.toRingHom rs, (LinearEquiv.isRegular_congr' e' rs).mp reg
    simpa [len]
  · use List.map e.symm.toRingHom rs, (LinearEquiv.isRegular_congr' e'.symm rs).mp reg
    simpa [len]

lemma IsLocalRing.depth_eq_of_algebraMap_surjective [IsLocalRing R] [IsNoetherianRing R]
    {S : Type u} [CommRing S] [IsLocalRing S] [Algebra R S] [Small.{v} S] [IsNoetherianRing S]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module S M]
    [IsScalarTower R S M] [Nontrivial M] (surj : Function.Surjective (algebraMap R S)) :
    IsLocalRing.depth (ModuleCat.of R M) = IsLocalRing.depth (ModuleCat.of S M) := by
  have : Module.Finite S M := Module.Finite.of_restrictScalars_finite R S M
  have loc_hom : IsLocalHom (algebraMap R S) :=
    Function.Surjective.isLocalHom (algebraMap R S) surj
  simp only [depth_eq_sSup_length_regular]
  congr!
  rename_i n
  refine ⟨fun ⟨rs, reg, mem, len⟩ ↦ ?_, fun ⟨rs, reg, mem, len⟩ ↦ ?_⟩
  · have mem' : ∀ r ∈ rs.map (algebraMap R S), r ∈ maximalIdeal S := by
      intro r hr
      simp only [List.mem_map] at hr
      rcases hr with ⟨r', hr', eq⟩
      simpa [← eq] using mem r' hr'
    have reg' : RingTheory.Sequence.IsRegular M (rs.map (algebraMap R S)) := by
      refine ⟨(RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff S M rs).mpr reg.1, ?_⟩
      apply (ne_top_of_le_ne_top (Ne.symm _) (Submodule.smul_mono_left (show Ideal.ofList (rs.map (algebraMap R S)) ≤ maximalIdeal S from Ideal.span_le.mpr mem'))).symm
      apply Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      exact IsLocalRing.maximalIdeal_le_jacobson _
    use rs.map (algebraMap R S), reg', mem'
    simpa
  · rcases List.map_surjective_iff.mpr surj rs with ⟨rs', hrs'⟩
    have mem' : ∀ r ∈ rs', r ∈ maximalIdeal R := by
      intro r hr
      have : algebraMap R S r ∈ maximalIdeal S := by
        apply mem
        simp only [← hrs', List.mem_map]
        use r
      simpa using this
    have reg' : RingTheory.Sequence.IsRegular M rs' := by
      refine ⟨(RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff S M rs').mp
        (by simpa [hrs'] using reg.1), ?_⟩
      apply (ne_top_of_le_ne_top (Ne.symm _) (Submodule.smul_mono_left (show Ideal.ofList rs' ≤ maximalIdeal R from Ideal.span_le.mpr mem'))).symm
      apply Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      exact IsLocalRing.maximalIdeal_le_jacobson _
    use rs', reg', mem'
    simpa [← hrs'] using len

omit [Small.{v, u} R] in
lemma IsLocalRing.depth_quotient_regular_succ_eq_depth [IsLocalRing R] [IsNoetherianRing R] (x : R)
    (reg : IsSMulRegular R x) (mem : x ∈ maximalIdeal R) :
    letI : IsLocalRing (R ⧸ x • (⊤ : Ideal R)) :=
      have : Nontrivial (R ⧸ x • (⊤ : Ideal R)) :=
        Quotient.nontrivial_iff.mpr (by simpa [← Submodule.ideal_span_singleton_smul])
      have : IsLocalHom (Ideal.Quotient.mk (x • (⊤ : Ideal R))) :=
        IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
      IsLocalRing.of_surjective (Ideal.Quotient.mk (x • (⊤ : Ideal R))) Ideal.Quotient.mk_surjective
    IsLocalRing.depth (ModuleCat.of (R ⧸ x • (⊤ : Ideal R)) (R ⧸ x • (⊤ : Ideal R))) + 1 =
    IsLocalRing.depth (ModuleCat.of R R) := by
  have : Nontrivial (R ⧸ x • (⊤ : Ideal R)) :=
        Quotient.nontrivial_iff.mpr (by simpa [← Submodule.ideal_span_singleton_smul])
  have loc_hom : IsLocalHom (Ideal.Quotient.mk (x • (⊤ : Ideal R))) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalRing (R ⧸ x • (⊤ : Ideal R)) :=
    IsLocalRing.of_surjective (Ideal.Quotient.mk (x • (⊤ : Ideal R))) Ideal.Quotient.mk_surjective
  rw [← IsLocalRing.depth_quotSMulTop_succ_eq_moduleDepth (ModuleCat.of R R) x reg mem, eq_comm]
  congr 1
  apply depth_eq_of_algebraMap_surjective _
  simpa only [Quotient.algebraMap_eq] using Ideal.Quotient.mk_surjective

omit [Small.{v, u} R] in
lemma IsLocalRing.depth_quotient_span_regular_succ_eq_depth [IsLocalRing R] [IsNoetherianRing R]
    (x : R) (reg : IsSMulRegular R x) (mem : x ∈ maximalIdeal R) :
    letI : IsLocalRing (R ⧸ Ideal.span {x}) :=
      have : Nontrivial (R ⧸ Ideal.span {x}) :=
        Quotient.nontrivial_iff.mpr (by simpa [← Submodule.ideal_span_singleton_smul])
      have : IsLocalHom (Ideal.Quotient.mk (Ideal.span {x})) :=
        IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
      IsLocalRing.of_surjective (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
    IsLocalRing.depth (ModuleCat.of (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x})) + 1 =
    IsLocalRing.depth (ModuleCat.of R R) := by
  let _ : IsLocalRing (R ⧸ Ideal.span {x}) :=
    have : Nontrivial (R ⧸ Ideal.span {x}) :=
      Quotient.nontrivial_iff.mpr (by simpa [← Submodule.ideal_span_singleton_smul])
    have : IsLocalHom (Ideal.Quotient.mk (Ideal.span {x})) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    IsLocalRing.of_surjective (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
  letI : IsLocalRing (R ⧸ x • (⊤ : Ideal R)) :=
    have : Nontrivial (R ⧸ x • (⊤ : Ideal R)) :=
      Quotient.nontrivial_iff.mpr (by simpa [← Submodule.ideal_span_singleton_smul])
    have : IsLocalHom (Ideal.Quotient.mk (x • (⊤ : Ideal R))) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    IsLocalRing.of_surjective (Ideal.Quotient.mk (x • (⊤ : Ideal R))) Ideal.Quotient.mk_surjective
  have := Submodule.ideal_span_singleton_smul x (⊤ :Ideal R)
  simp only [smul_eq_mul, mul_top] at this
  rw [IsLocalRing.depth_eq_of_ringEquiv (Ideal.quotientEquivAlgOfEq R this).toRingEquiv,
    IsLocalRing.depth_quotient_regular_succ_eq_depth x reg mem]

omit [Small.{v, u} R] in
lemma IsLocalRing.depth_quotient_regular_sequence_add_length_eq_depth [IsLocalRing R]
    [IsNoetherianRing R] (rs : List R) (reg : RingTheory.Sequence.IsWeaklyRegular R rs)
    (mem : ∀ r ∈ rs, r ∈ maximalIdeal R) :
    letI : IsLocalRing (R ⧸ Ideal.ofList rs) :=
      have : Nontrivial (R ⧸ Ideal.ofList rs) := Submodule.Quotient.nontrivial_iff.mpr
        (ne_top_of_le_ne_top IsPrime.ne_top' (span_le.mpr mem))
      have : IsLocalHom (Ideal.Quotient.mk (Ideal.ofList rs)) :=
        IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
      IsLocalRing.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    IsLocalRing.depth (ModuleCat.of (R ⧸ Ideal.ofList rs)
      (R ⧸ Ideal.ofList rs)) + rs.length =
    IsLocalRing.depth (ModuleCat.of R R) := by
  generalize len : rs.length = n
  induction n generalizing R rs
  · let e : R ⧸ ofList rs ≃+* R :=
      (RingEquiv.ofBijective _ ((Ideal.Quotient.mk_bijective_iff_eq_bot (Ideal.ofList rs)).mpr
        (by simp [List.length_eq_zero_iff.mp len]))).symm
    have : IsLocalRing (R ⧸ ofList rs) := RingEquiv.isLocalRing e.symm
    have : IsNoetherianRing (R ⧸ ofList rs) := isNoetherianRing_of_ringEquiv R e.symm
    simpa using IsLocalRing.depth_eq_of_ringEquiv e
  · rename_i n hn _ _ _
    match rs with
    | [] => simp at len
    | x :: rs' =>
      let _ : IsLocalRing (R ⧸ Ideal.ofList (x :: rs')) :=
        have : Nontrivial (R ⧸ Ideal.ofList (x :: rs')) :=
          Submodule.Quotient.nontrivial_iff.mpr
          (ne_top_of_le_ne_top IsPrime.ne_top' (span_le.mpr mem))
        have : IsLocalHom (Ideal.Quotient.mk (Ideal.ofList (x :: rs'))) :=
          IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
        IsLocalRing.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      simp only [List.mem_cons, forall_eq_or_imp] at mem
      simp only [Nat.cast_add, Nat.cast_one, ← add_assoc,
       ← depth_quotient_regular_succ_eq_depth x ((isWeaklyRegular_cons_iff _ x rs').mp reg).1 mem.1]
      have : Nontrivial (R ⧸ x • (⊤ : Ideal R)) :=
        Quotient.nontrivial_iff.mpr (by simpa [← Submodule.ideal_span_singleton_smul] using mem.1)
      have loc_hom : IsLocalHom (Ideal.Quotient.mk (x • (⊤ : Ideal R))) :=
        IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
      have : IsLocalRing (R ⧸ x • (⊤ : Ideal R)) :=
        IsLocalRing.of_surjective (Ideal.Quotient.mk (x • (⊤ : Ideal R)))
          Ideal.Quotient.mk_surjective
      have mem' : ∀ r ∈ List.map (Ideal.Quotient.mk (x • (⊤ : Ideal R))) rs',
        r ∈ maximalIdeal (R ⧸ x • (⊤ : Ideal R)) := by
        intro r hr
        rcases List.mem_map.mp hr with ⟨r', hr', eq⟩
        simpa [← eq] using mem.2 r' hr'
      simp [← hn (rs'.map (Ideal.Quotient.mk (x • (⊤ : Ideal R))))
        ((RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (R ⧸ x • (⊤ : Ideal R))
          (R ⧸ x • (⊤ : Ideal R)) rs').mpr ((isWeaklyRegular_cons_iff _ x rs').mp reg).2) mem'
          (by simpa using len)]
      -- PORT: `congr 2` dropped; the goal is already the ring-equivalence statement
      let f := (Ideal.Quotient.mk (ofList (rs'.map (Ideal.Quotient.mk (x • (⊤ : Ideal R)))))).comp
        (Ideal.Quotient.mk (x • (⊤ : Ideal R)))
      have surj : Function.Surjective f := by
        simp only [RingHom.coe_comp, f]
        exact Function.Surjective.comp Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective
      have eq : RingHom.ker f = ofList (x :: rs') := by
        have := Submodule.ideal_span_singleton_smul x (⊤ : Ideal R)
        simp only [smul_eq_mul, mul_top] at this
        simp only [← RingHom.comap_ker, mk_ker, ofList_cons, this, f, sup_comm]
        convert Ideal.comap_map_of_surjective' (Ideal.Quotient.mk (x • (⊤ : Ideal R)))
          Ideal.Quotient.mk_surjective (Ideal.span {r | r ∈ rs'})
        · simp
        · exact mk_ker.symm
      let e : R ⧸ ofList (x :: rs') ≃+* ((R ⧸ x • (⊤ : Ideal R)) ⧸
        ofList (rs'.map (Ideal.Quotient.mk (x • (⊤ : Ideal R))))) :=
        (Ideal.quotientEquivAlgOfEq R eq).symm.toRingEquiv.trans
        (RingHom.quotientKerEquivOfSurjective surj)
      let _ := RingEquiv.isLocalRing e
      let _ := isNoetherianRing_of_ringEquiv _ e
      exact IsLocalRing.depth_eq_of_ringEquiv e

end ring

end depth

section PolyHeight

open Polynomial

variable (R : Type*) [CommRing R]

open IsLocalRing

lemma eq_radical_of_maximalIdeal_mem_minimalPrimes [IsLocalRing R] (I : Ideal R)
    (mem : maximalIdeal R ∈ I.minimalPrimes) : maximalIdeal R = I.radical := by
  have eq : I.minimalPrimes = {maximalIdeal R} := by
    ext p
    refine ⟨fun h ↦ Set.mem_singleton_iff.mpr ?_, fun h ↦ by simpa [Set.mem_singleton_iff.mp h]⟩
    let _ : p.IsPrime := h.1.1
    exact Minimal.eq_of_le mem.out h.1 (le_maximalIdeal_of_isPrime p)
  simpa [eq] using Ideal.sInf_minimalPrimes (I := I)

namespace Polynomial

variable [IsNoetherianRing R]

lemma height_map_maximalIdeal [IsLocalRing R] :
    ((maximalIdeal R).map C).height = (maximalIdeal R).height := by
  let : (Ideal.map C (maximalIdeal R)).IsPrime := inferInstance  -- PORT: now an instance
  apply le_antisymm
  · rcases (maximalIdeal R).exists_finset_card_eq_height_of_isNoetherianRing with ⟨s, min, card⟩
    have eq := eq_radical_of_maximalIdeal_mem_minimalPrimes R _ min
    have eqrad : Ideal.map C (maximalIdeal R) = ((Ideal.span s).map C).radical := by
      apply le_antisymm _ ((Ideal.IsPrime.radical_le_iff ‹_›).mpr (Ideal.map_mono min.1.2))
      simpa [eq_radical_of_maximalIdeal_mem_minimalPrimes R _ min] using Ideal.map_radical_le _
    let _ : ((Ideal.span (s : Set R)).map C).radical.IsPrime := by simpa [← eqrad]
    have : Ideal.map C (maximalIdeal R) ∈ ((Ideal.span s).map C).minimalPrimes := by
      rw [eqrad]
      refine ⟨?_, fun p ⟨prime, Ile⟩ _ ↦ (Ideal.IsPrime.radical_le_iff prime).mpr Ile⟩
      simpa [Ideal.radical_le_radical_iff.mp (le_refl _)]
    apply le_trans (Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes _ _ this)
    have fg : (Ideal.map C (Ideal.span (s : Set R))).FG :=
      (isNoetherianRing_iff_ideal_fg R[X]).mp inferInstance _
    simp only [Submodule.fg_iff_spanRank_eq_spanFinrank.mpr fg, map_natCast, ← card, Nat.cast_le]
    rw [Ideal.map_span, ← Set.ncard_coe_finset s]
    apply le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _))
      (Set.ncard_image_le s.finite_toSet)
  · -- PORT: `Ideal.primeHeight` is private now; go through `PrimeSpectrum.height_eq_orderHeight`
    let map' : PrimeSpectrum R → PrimeSpectrum R[X] := fun p ↦
      ⟨p.1.map C, (have := p.2; inferInstance)⟩
    have hmono : StrictMono map' := by
      intro p q lt
      simp only [← PrimeSpectrum.asIdeal_lt_asIdeal, map']
      apply (Set.ssubset_iff_of_subset (Ideal.map_mono (le_of_lt lt))).mpr
      rcases (Set.ssubset_iff_of_subset (le_of_lt lt)).mp lt with ⟨x, hx⟩
      use C x
      simp only [SetLike.mem_coe, Ideal.mem_map_of_mem _ hx.1, Ideal.mem_map_C_iff, not_forall,
        true_and]
      use 0
      simpa using hx.2
    have h := Order.height_le_height_apply_of_strictMono map' hmono
      (⟨maximalIdeal R, inferInstance⟩ : PrimeSpectrum R)
    rw [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at h
    exact h

lemma height_of_comap_eq_maximalIdeal [IsLocalRing R] (m : Ideal R[X]) [h : m.IsPrime]
    (eqm : m.comap C = maximalIdeal R) : m.height ≤ (maximalIdeal R).height + 1 := by
  let : (Ideal.map C (maximalIdeal R)).IsPrime := inferInstance  -- PORT: now an instance
  have maple : (maximalIdeal R).map C ≤ m := by simp [Ideal.map_le_iff_le_comap, eqm]
  let _ : IsPrincipalIdealRing (IsLocalRing.ResidueField R)[X] := inferInstance
  rcases IsPrincipalIdealRing.principal (Ideal.map (mapRingHom (residue R)) m) with ⟨x, hx⟩
  rcases map_surjective (residue R) residue_surjective x with ⟨y, hy⟩
  have eqsup : m = (maximalIdeal R).map C ⊔ Ideal.span {y} := by
    calc
      m = m ⊔ RingHom.ker (mapRingHom (residue R)) := by
        simpa only [ker_mapRingHom, left_eq_sup, ker_residue] using maple
      _ = ((Ideal.span {y}).map (mapRingHom (residue R))).comap (mapRingHom (residue R)) := by
        simp [← Ideal.comap_map_of_surjective' (mapRingHom (residue R))
          (map_surjective (residue R) residue_surjective), hx, Ideal.map_span, hy]
      _ = _ := by
        simp only [Ideal.comap_map_of_surjective' (mapRingHom (residue R))
          (map_surjective (residue R) residue_surjective), sup_comm, ker_mapRingHom, ker_residue]
  rcases (maximalIdeal R).exists_finset_card_eq_height_of_isNoetherianRing with ⟨s, min, card⟩
  have eq := eq_radical_of_maximalIdeal_mem_minimalPrimes R _ min
  have eqrad : Ideal.map C (maximalIdeal R) = ((Ideal.span s).map C).radical := by
    apply le_antisymm _ ((Ideal.IsPrime.radical_le_iff ‹_›).mpr (Ideal.map_mono min.1.2))
    simpa [eq_radical_of_maximalIdeal_mem_minimalPrimes R _ min] using Ideal.map_radical_le _
  have : m ∈ (((Ideal.span s).map C) ⊔ Ideal.span {y}).minimalPrimes := by
    refine ⟨?_, fun p ⟨prime, le⟩ _ ↦ by
      simpa [eqsup, eqrad, Ideal.IsPrime.radical_le_iff prime] using le⟩
    simp only [h, sup_le_iff, true_and]
    simpa only [eqsup, le_sup_right, and_true] using le_sup_of_le_left (Ideal.map_mono min.1.2)
  rw [Ideal.map_span, ← Ideal.span_union] at this
  apply le_trans (Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes _ _ this)
  have fg : (Ideal.span (⇑C '' ↑s ∪ {y})).FG :=
    (isNoetherianRing_iff_ideal_fg R[X]).mp inferInstance _
  simp only [Submodule.fg_iff_spanRank_eq_spanFinrank.mpr fg, map_natCast, ← card]
  rw [← ENat.natCast_one, ← ENat.natCast_add, ENat.natCast_le_natCast, ← Set.ncard_coe_finset s]
  apply le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _))
  apply le_trans (Set.ncard_union_le _ _)
  simpa only [Set.ncard_singleton, add_le_add_iff_right] using (Set.ncard_image_le s.finite_toSet)

end Polynomial

end PolyHeight

/-! ### Part C: `Ideal.primeHeight` (now private in Mathlib) -/

section PrimeHeight

variable {R : Type*} [CommRing R]

/-- The fork's `Ideal.primeHeight`: the order height of `I` in the prime spectrum. -/
noncomputable def Ideal.primeHeight (I : Ideal R) [hI : I.IsPrime] : ℕ∞ :=
  Order.height (⟨I, hI⟩ : PrimeSpectrum R)

lemma Ideal.height_eq_primeHeight (I : Ideal R) [I.IsPrime] : I.height = I.primeHeight :=
  PrimeSpectrum.height_eq_orderHeight ⟨I, inferInstance⟩

lemma Ideal.primeHeight_add_one_le_of_lt {I J : Ideal R} [I.IsPrime] [J.IsPrime] (h : I < J) :
    I.primeHeight + 1 ≤ J.primeHeight := by
  rw [← I.height_eq_primeHeight, ← J.height_eq_primeHeight]
  exact Ideal.height_add_one_le_of_lt_of_isPrime h

end PrimeHeight

end


/- Public source module StrongSix.CM.Ischebeck -/
section
/-
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
-- Ported from Guan–Hu, github.com/Thmoas-Guan/mathlib4_fork (branch ABS-Criterion-Project-new,
-- commit 0ff6e01f, Apache-2.0; arXiv:2510.24818). Changes: module format only, plus fixes marked `PORT`.


/-!

# The Ischebeck theorem and its corollary

-/

open IsLocalRing LinearMap ModuleCat Pointwise
open RingTheory.Sequence Ideal CategoryTheory Abelian Limits

universe u v

variable {R : Type u} [CommRing R]

lemma quotSMulTop_nontrivial [IsLocalRing R] {x : R} (mem : x ∈ maximalIdeal R)
    (L : Type*) [AddCommGroup L] [Module R L] [Module.Finite R L] [Nontrivial L] :
    Nontrivial (QuotSMulTop x L) := by
  apply Submodule.Quotient.nontrivial_iff.mpr (Ne.symm _)
  apply Submodule.top_ne_pointwise_smul_of_mem_jacobson_annihilator
  exact IsLocalRing.maximalIdeal_le_jacobson _ mem

theorem moduleDepth_ge_depth_sub_dim [IsNoetherianRing R] [IsLocalRing R] (M N : ModuleCat.{v} R)
    [Module.Finite R M] [Nfin : Module.Finite R N] [Nontrivial M] [Nntr : Nontrivial N]
    [Small.{v} R] : ModuleCat.depth N M ≥ IsLocalRing.depth M -
    (Module.supportDim R N).unbot (Module.supportDim_ne_bot_of_nontrivial R N) := by
  generalize dim :
    ((Module.supportDim R N).unbot (Module.supportDim_ne_bot_of_nontrivial R N)).toNat = r
  induction r using Nat.strong_induction_on generalizing N
  rename_i r ihr
  by_cases eq0 : r = 0
  · by_cases eqtop : (Module.supportDim R N).unbot (Module.supportDim_ne_bot_of_nontrivial R N) = ⊤
    · simp [eqtop]
    · rw [← ENat.coe_toNat eqtop, dim]
      show ModuleCat.depth N M ≥ IsLocalRing.depth M - r
      simp only [eq0, ENat.toNat_eq_zero, WithBot.unbot_eq_iff, WithBot.coe_zero, eqtop,
        or_false] at dim
      have smul_lt : (maximalIdeal R) • (⊤ : Submodule R M) < (⊤ : Submodule R M) :=
        Ne.lt_top' (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
          (IsLocalRing.maximalIdeal_le_jacobson (Module.annihilator R M)))
      simp [eq0, IsLocalRing.depth, moduleDepth_eq_depth_of_supp_eq (maximalIdeal R) N M smul_lt
        <| support_of_supportDim_eq_zero R N dim]
  · have eqr (n : ℕ∞) : n.toNat = r → n = r := by
      let _ : NeZero r := ⟨eq0⟩
      simp
    refine (IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime
      (motive := fun L ↦ (∀ (Lntr : Nontrivial L),
        (((Module.supportDim R L).unbot (Module.supportDim_ne_bot_of_nontrivial R L))).toNat = r →
        (ModuleCat.depth (ModuleCat.of R L) M ≥ IsLocalRing.depth M -
        (Module.supportDim R L).unbot (Module.supportDim_ne_bot_of_nontrivial R L)))) R Nfin)
        ?_ ?_ ?_ Nntr dim
    · intro L _ _ _ Ltr Lntr
      absurd Ltr
      exact (not_subsingleton_iff_nontrivial.mpr Lntr)
    · intro L _ _ _ p e Lntr dim_eq
      rw [eqr _ dim_eq]
      obtain ⟨x, hx⟩ : ((maximalIdeal R : Set R) \ (p.asIdeal: Set R)).Nonempty  := by
        rw [Set.diff_nonempty]
        by_contra sub
        have := Ideal.IsMaximal.eq_of_le (maximalIdeal.isMaximal R) IsPrime.ne_top' sub
        have : Module.supportDim R (R ⧸ p.asIdeal) = 0 := by
          let _ : Field (R ⧸ maximalIdeal R) := Quotient.field (maximalIdeal R)
          rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator, ← this,
            Ideal.annihilator_quotient, ringKrullDim_eq_zero_of_field]
        absurd eqr _ dim_eq
        simpa only [Module.supportDim_eq_of_equiv e, this, ← WithBot.coe_zero, WithBot.unbot_coe,
          ← ENat.coe_zero, ENat.coe_inj, eq_comm] using eq0
      let S := (ModuleCat.of R L).smulShortComplex x
      have reg' : Function.Injective (x • (LinearMap.id (R := R) (M := L))) := by
        rw [← LinearMap.ker_eq_bot]
        ext l
        simp only [mem_ker, LinearMap.smul_apply, id_coe, id_eq, Submodule.mem_bot]
        refine ⟨fun h ↦ ?_, fun h ↦ smul_eq_zero_of_right x h⟩
        apply e.injective
        have : (Ideal.Quotient.mk p.asIdeal x) * e l = 0 := by
          have : (Ideal.Quotient.mk p.asIdeal x) * e l = x • e l := rfl
          rw [this, ← map_smul, h, map_zero]
        rcases mul_eq_zero.mp this with xzero|zero
        · absurd xzero
          exact Ideal.Quotient.eq_zero_iff_mem.not.mpr (Set.notMem_of_mem_diff hx)
        · rw [zero, map_zero]
      have reg : IsSMulRegular (ModuleCat.of R L) x := reg'
      have hS := reg.smulShortComplex_shortExact
      apply le_sSup
      intro i hi
      have : Subsingleton (Ext (ModuleCat.of R (QuotSMulTop x L)) M (i + 1)) := by
        have ntr : Nontrivial (QuotSMulTop x L) := quotSMulTop_nontrivial (Set.mem_of_mem_diff hx) L
        have dimlt' : (Module.supportDim R (QuotSMulTop x L)).unbot
          (Module.supportDim_ne_bot_of_nontrivial R (QuotSMulTop x L)) < r := by
          have : (Module.supportDim R (QuotSMulTop x L)) + 1 ≤ Module.supportDim R L := by
            simp only [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
            rw [LinearEquiv.annihilator_eq e, Ideal.annihilator_quotient]
            have ple : p.asIdeal ≤ Module.annihilator R (QuotSMulTop x L) := by
              -- PORT: `Submodule.annihilator_quotient` changed shape; argue via `mkQ` instead
              rw [← Ideal.annihilator_quotient (I := p.asIdeal), ← LinearEquiv.annihilator_eq e]
              exact LinearMap.annihilator_le_of_surjective (R := R) _ (Submodule.mkQ_surjective _)
            let f := Quotient.factor ple
            have mem_ann : x ∈ Module.annihilator R (QuotSMulTop x L) := by
              apply Module.mem_annihilator.mpr (fun l ↦ ?_)
              induction l using Submodule.Quotient.induction_on
              rename_i l
              simpa [← Submodule.Quotient.mk_smul] using
                Submodule.smul_mem_pointwise_smul l x ⊤ trivial
            have : Ideal.Quotient.mk p.asIdeal x ∈ nonZeroDivisors (R ⧸ p.asIdeal) := by
              simpa [Ideal.Quotient.eq_zero_iff_mem] using Set.notMem_of_mem_diff hx
            exact ringKrullDim_succ_le_of_surjective (Quotient.factor ple)
              (Quotient.factor_surjective ple) this
              (by simpa [Quotient.eq_zero_iff_mem] using mem_ann)
          have succle : (Module.supportDim R (QuotSMulTop x L)).unbot
            (Module.supportDim_ne_bot_of_nontrivial R (QuotSMulTop x L)) + 1 ≤ r := by
            simpa [← eqr _ dim_eq, WithBot.le_unbot_iff] using this
          have : (Module.supportDim R (QuotSMulTop x L)).unbot
            (Module.supportDim_ne_bot_of_nontrivial R (QuotSMulTop x L)) ≠ ⊤ := by
            by_contra h
            simp [h] at succle
          exact (ENat.add_one_le_iff this).mp succle
        have dimlt : ((Module.supportDim R (QuotSMulTop x L)).unbot
          (Module.supportDim_ne_bot_of_nontrivial R (QuotSMulTop x L))).toNat < r := by
          rw [← ENat.coe_lt_coe, ENat.coe_toNat (ne_top_of_lt dimlt')]
          exact dimlt'
        apply ext_subsingleton_of_lt_moduleDepth
        refine lt_of_lt_of_le ?_ (ihr _ dimlt (ModuleCat.of R (QuotSMulTop x L)) rfl)
        rcases ENat.ne_top_iff_exists.mp (ne_top_of_lt dimlt') with ⟨m, hm⟩
        by_cases eqtop : IsLocalRing.depth M = ⊤
        · simp only [Nat.cast_add, eqtop, ← hm, ENat.top_sub_coe, ENat.add_lt_top,
            ENat.coe_lt_top, true_and]
        · rcases ENat.ne_top_iff_exists.mp eqtop with ⟨k, hk⟩
          have : (i + 1 : ℕ) ≤ IsLocalRing.depth M - r := by
            simpa [ENat.add_one_le_iff (ENat.coe_ne_top i)] using hi
          apply lt_of_le_of_lt this
          have le : r ≤ k := by
            simp only [← hk, ← ENat.coe_sub, Nat.cast_lt] at hi
            omega
          simp only [← hk, ← ENat.coe_sub, ← hm, Nat.cast_lt]
          simp only [← hm, Nat.cast_lt] at dimlt'
          omega
      have zero : IsZero
        (AddCommGrpCat.of (Ext (ModuleCat.of R (QuotSMulTop x L)) M (i + 1))) :=
        @AddCommGrpCat.isZero_of_subsingleton _ this
      have epi' : Function.Surjective
        ⇑(x • LinearMap.id (R := R) (M := (Ext (of R L) M i))) := by
        convert (AddCommGrpCat.epi_iff_surjective _).mp <| ShortComplex.Exact.epi_f
          (Ext.contravariant_sequence_exact₁' hS M i (i + 1) (Nat.add_comm 1 i))
          (zero.eq_zero_of_tgt _)

        all_goals try rfl

        ext a
        simp only [LinearMap.smul_apply, id_coe, id_eq, smulShortComplex_f_eq_smul_id,
          AddCommGrpCat.hom_ofHom, Ext.bilinearComp_apply_apply]
        nth_rw 1 [← Ext.mk₀_id_comp a, ← Ext.smul_comp, ← Ext.mk₀_smul]

      have range : LinearMap.range (x • LinearMap.id) =
        x • (⊤ : Submodule R (Ext (of R L) M i)) := by
        ext y
        simp only [mem_range, LinearMap.smul_apply, id_coe, id_eq, Submodule.mem_smul_pointwise_iff_exists,
          Submodule.mem_top, true_and]
      by_contra ntr
      rw [not_subsingleton_iff_nontrivial] at ntr
      have mem : x ∈ (Module.annihilator R (Ext (of R L) M i)).jacobson :=
        IsLocalRing.maximalIdeal_le_jacobson _ (Set.mem_of_mem_diff hx)
      absurd Submodule.top_ne_pointwise_smul_of_mem_jacobson_annihilator mem
      nth_rw 1 [← LinearMap.range_eq_top_of_surjective _ epi', ← range]
    · intro L1 _ _ _ L2 _ _ _ L3 _ _ _ f g inj surj exac ih1' ih3' L2ntr dim_eq
      rw [eqr _ dim_eq]
      by_cases ntr : Nontrivial L1 ∧ Nontrivial L3
      · let _ := ntr.1
        let _ := ntr.2
        have dimle1' : ((Module.supportDim R L1).unbot
          (Module.supportDim_ne_bot_of_nontrivial R L1)) ≤ r := by
          rw [← (eqr _ dim_eq), ← WithBot.coe_le_coe, WithBot.coe_unbot, WithBot.coe_unbot]
          exact Module.supportDim_le_of_injective f inj
        have dimle3' : ((Module.supportDim R L3).unbot
          (Module.supportDim_ne_bot_of_nontrivial R L3)) ≤ r := by
          rw [← (eqr _ dim_eq), ← WithBot.coe_le_coe, WithBot.coe_unbot, WithBot.coe_unbot]
          exact Module.supportDim_le_of_surjective g surj
        have ge1 : ModuleCat.depth (of R L1) M ≥ IsLocalRing.depth M - ((Module.supportDim R L1).unbot
          (Module.supportDim_ne_bot_of_nontrivial R L1)) := by
          rcases lt_or_eq_of_le (ENat.toNat_le_of_le_coe dimle1') with lt|eq
          · exact ihr _ lt (ModuleCat.of.{v} R L1) rfl
          · exact ih1' ntr.1 eq
        have ge3 : ModuleCat.depth (of R L3) M ≥ IsLocalRing.depth M - ((Module.supportDim R L3).unbot
          (Module.supportDim_ne_bot_of_nontrivial R L3)) := by
          rcases lt_or_eq_of_le (ENat.toNat_le_of_le_coe dimle3') with lt|eq
          · exact ihr _ lt (ModuleCat.of.{v} R L3) rfl
          · exact ih3' ntr.2 eq
        let S : ShortComplex (ModuleCat.{v} R) := {
          X₁ := ModuleCat.of R L1
          X₂ := ModuleCat.of R L2
          X₃ := ModuleCat.of R L3
          f := ModuleCat.ofHom f
          g := ModuleCat.ofHom g
          zero := by
            ext
            simp [Function.Exact.apply_apply_eq_zero exac] }
        have hS : S.ShortExact := {
          exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr exac
          mono_f := (ModuleCat.mono_iff_injective S.f).mpr inj
          epi_g := (ModuleCat.epi_iff_surjective S.g).mpr surj }
        exact ge_trans (moduleDepth_ge_min_of_shortExact_snd_fst S hS M) (le_inf_iff.mpr
          ⟨le_trans (tsub_le_tsub_left dimle1' _) ge1, le_trans (tsub_le_tsub_left dimle3' _) ge3⟩)
      · have : Subsingleton L1 ∨ Subsingleton L3 := by
          simpa [← not_nontrivial_iff_subsingleton] using Classical.not_and_iff_not_or_not.mp ntr
        rcases this with sub1|sub3
        · have : Function.Injective g := by
            rw [← ker_eq_bot, exact_iff.mp exac, range_eq_bot, Subsingleton.eq_zero f]
          let eg : L2 ≃ₗ[R] L3 := LinearEquiv.ofBijective g ⟨this, surj⟩
          let L3ntr : Nontrivial L3 := Function.Injective.nontrivial this
          have dimeq3 : (((Module.supportDim R L3).unbot
            (Module.supportDim_ne_bot_of_nontrivial R L3))).toNat = r := by
            rw [← dim_eq]
            congr 2
            exact (Module.supportDim_eq_of_equiv eg).symm
          rw [moduleDepth_eq_of_iso_fst M eg.toModuleIso, ← eqr _ dimeq3]
          exact ih3' L3ntr dimeq3
        · have : Function.Surjective f := by
            rw [← range_eq_top, ← exact_iff.mp exac, ker_eq_top, Subsingleton.eq_zero g]
          let ef : L1 ≃ₗ[R] L2 := LinearEquiv.ofBijective f ⟨inj, this⟩
          let L1ntr : Nontrivial L1 := Function.Surjective.nontrivial this
          have dimeq1 : (((Module.supportDim R L1).unbot
            (Module.supportDim_ne_bot_of_nontrivial R L1))).toNat = r := by
            rw [← dim_eq]
            congr 2
            exact Module.supportDim_eq_of_equiv ef
          rw [← moduleDepth_eq_of_iso_fst M ef.toModuleIso, ← eqr _ dimeq1]
          exact ih1' L1ntr dimeq1

lemma quotient_prime_ringKrullDim_ne_bot {P : Ideal R} (prime : P.IsPrime) :
    ringKrullDim (R ⧸ P) ≠ ⊥ :=
  ne_bot_of_le_ne_bot WithBot.zero_ne_bot
    (@ringKrullDim_nonneg_of_nontrivial _ _ (Quotient.nontrivial_iff.mpr prime.ne_top'))

theorem depth_le_ringKrullDim_associatedPrime [IsNoetherianRing R] [IsLocalRing R]
    [Small.{v} R] (M : ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M] (P : Ideal R)
    (ass : P ∈ associatedPrimes R M) : IsLocalRing.depth M ≤ (ringKrullDim (R ⧸ P)).unbot
      (quotient_prime_ringKrullDim_ne_bot ass.1) := by
  let _ := Quotient.nontrivial_iff.mpr ass.1.ne_top'
  let _ : Module.Finite R (Shrink.{v} (R ⧸ P)) :=
    Module.Finite.equiv (Shrink.linearEquiv R (R ⧸ P)).symm
  let _ : Nontrivial (Shrink.{v} (R ⧸ P)) :=
    (Shrink.linearEquiv R (R ⧸ P)).nontrivial
  have dep0 : ModuleCat.depth (of R (Shrink.{v} (R ⧸ P))) M = 0 := by
    rw [moduleDepth_eq_zero_of_hom_nontrivial,
      (LinearEquiv.congrLeft M R (Shrink.linearEquiv R (R ⧸ P))).nontrivial_congr]
    rcases ((isAssociatedPrime_iff_exists_injective_linearMap P M).mp
      (AssociatedPrimes.mem_iff.mp ass)).2 with ⟨f, hf⟩
    exact nontrivial_of_ne f 0 (ne_zero_of_injective hf)
  have := moduleDepth_ge_depth_sub_dim M (ModuleCat.of R (Shrink.{v} (R ⧸ P)))
  simp only [dep0, ge_iff_le, nonpos_iff_eq_zero, tsub_eq_zero_iff_le] at this
  convert this
  rw [← Module.supportDim_quotient_eq_ringKrullDim,
    Module.supportDim_eq_of_equiv (Shrink.linearEquiv R (R ⧸ P))]

theorem depth_le_supportDim [IsNoetherianRing R] [IsLocalRing R] [Small.{v, u} R]
    (M : ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M] :
    IsLocalRing.depth M ≤ Module.supportDim R M := by
  rcases associatedPrimes.nonempty R M with ⟨p, hp⟩
  have := depth_le_ringKrullDim_associatedPrime M p hp
  rw [← WithBot.coe_le_coe, WithBot.coe_unbot] at this
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
  exact this.trans (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective
    (le_of_eq_of_le Submodule.annihilator_top.symm hp.annihilator_le)))

theorem depth_le_ringKrullDim [IsNoetherianRing R] [IsLocalRing R] [Small.{v, u} R]
    (M : ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M] :
    IsLocalRing.depth M ≤ ringKrullDim R :=
  (depth_le_supportDim M).trans (Module.supportDim_le_ringKrullDim R M)

theorem depth_ne_top [IsNoetherianRing R] [IsLocalRing R] [Small.{v, u} R]
    (M : ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M] :
    IsLocalRing.depth M ≠ ⊤ := by
  have := lt_of_le_of_lt (depth_le_ringKrullDim M) ringKrullDim_lt_top
  simp only [← WithBot.coe_top, WithBot.coe_lt_coe] at this
  exact this.ne_top

end


/- Public source module StrongSix.CM.Basic -/
section
/-
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan, Yongle Hu
-/
-- Ported from Guan–Hu, github.com/Thmoas-Guan/mathlib4_fork (branch ABS-Criterion-Project-new,
-- commit 0ff6e01f, Apache-2.0; arXiv:2510.24818). Changes: module format only, plus fixes marked `PORT`.


/-!

# Definition of Cohen-Macaulay Ring

In this file, we define a `R`-module `M` is Cohen Macaulay module if it is zero or
`Module.supportDim R M = IsLocalRing.depth M`. We also define a local ring `R`
`IsCohenMacaulayLocalRing` if `ringKrullDim R = IsLocalRing.depth (ModuleCat.of R R)`,
a commutative ring is Cohen Macaulay if its localization at every prime `IsCohenMacaulayLocalRing`.

# Main definition and results

* `ModuleCat.IsCohenMacaulay` : A `R`-module `M` is Cohen Macaulay if it is zero or
  `Module.supportDim R M = IsLocalRing.depth M`.

* `isLocalize_at_prime_dim_eq_prime_depth_of_isCohenMacaulay` : For any prime ideal `p` and
  finitely generated `R`-module `M`, `Module.supportDim Rₚ Mₚ = p.depth M`

* `isLocalize_at_prime_isCohenMacaulay_of_isCohenMacaulay` : For any prime ideal `p` and
  finitely generated `R`-module `M`, `Mₚ` is Cohen Macaulay as `Rₚ` module.

* `IsCohenMacaulayLocalRing` : A local ring is Cohen Macaulay if
  `ringKrullDim R = IsLocalRing.depth (ModuleCat.of R R)`.

* `IsCohenMacaulayRing` : A commutative ring is Cohen Macaulay if its localization at every prime
  `IsCohenMacaulayLocalRing`

* `isCohenMacaulayRing_iff` : A commutative ring is Cohen Macaulay iff its localization at
  every maximal ideal `IsCohenMacaulayLocalRing`

-/

universe v' v u' u

variable {R : Type u} [CommRing R]

open RingTheory.Sequence IsLocalRing ModuleCat

/-- A `R`-module `M` is Cohen Macaulay if it is zero or
`Module.supportDim R M = IsLocalRing.depth M`. -/
class ModuleCat.IsCohenMacaulay [IsLocalRing R] [Small.{v} R] (M : ModuleCat.{v} R) : Prop where
  depth_eq_dim : Subsingleton M ∨ Module.supportDim R M = IsLocalRing.depth M

lemma ModuleCat.isCohenMacaulay_iff [IsLocalRing R] [Small.{v} R] (M : ModuleCat.{v} R) :
    M.IsCohenMacaulay ↔ Subsingleton M ∨ Module.supportDim R M = IsLocalRing.depth M :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

lemma ModuleCat.depth_eq_supportDim_of_cohenMacaulay [IsLocalRing R] [Small.{v} R]
    (M : ModuleCat.{v} R) [cm : M.IsCohenMacaulay] [ntr : Nontrivial M] :
    Module.supportDim R M = IsLocalRing.depth M := by
  have : ¬ Subsingleton M := not_subsingleton_iff_nontrivial.mpr ntr
  have := M.isCohenMacaulay_iff.mp cm
  tauto

lemma ModuleCat.depth_eq_supportDim_unbot_of_cohenMacaulay [IsLocalRing R] [Small.{v} R]
    (M : ModuleCat.{v} R) [cm : M.IsCohenMacaulay] [ntr : Nontrivial M] :
    (Module.supportDim R M).unbot
    (Module.supportDim_ne_bot_of_nontrivial R M) = IsLocalRing.depth M := by
  simp [M.depth_eq_supportDim_of_cohenMacaulay]

lemma ModuleCat.IsCohenMacaulay_of_iso [IsLocalRing R] [Small.{v} R] {M M' : ModuleCat.{v} R}
    (e : M ≅ M') [M.IsCohenMacaulay] : M'.IsCohenMacaulay := by
  rw [M'.isCohenMacaulay_iff]
  by_cases ntr : Nontrivial M
  · right
    rw [← IsLocalRing.depth_eq_of_iso e,
      ← Module.supportDim_eq_of_equiv e.toLinearEquiv, M.depth_eq_supportDim_of_cohenMacaulay]
  · simp [← e.toLinearEquiv.subsingleton_congr, not_nontrivial_iff_subsingleton.mp ntr]

section IsLocalization

variable [IsLocalRing R] [IsNoetherianRing R] (p : Ideal R) [Small.{v} R]

lemma depth_eq_dim_quotient_associated_prime_of_isCohenMacaulay (M : ModuleCat.{v} R)
    [M.IsCohenMacaulay] [Module.Finite R M] [Nontrivial M]
    (mem : p ∈ associatedPrimes R M) :
    IsLocalRing.depth M = (ringKrullDim (R ⧸ p)).unbot
    (quotient_prime_ringKrullDim_ne_bot mem.1) := by
  apply le_antisymm (depth_le_ringKrullDim_associatedPrime M p mem)
  rw [← M.depth_eq_supportDim_unbot_of_cohenMacaulay]
  rw [← WithBot.coe_le_coe, WithBot.coe_unbot, WithBot.coe_unbot,
    Module.supportDim_eq_ringKrullDim_quotient_annihilator]
  exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective
    (le_of_eq_of_le Submodule.annihilator_top.symm (AssociatedPrimes.mem_iff.mp mem).annihilator_le))

lemma associated_prime_minimal_of_isCohenMacaulay (M : ModuleCat.{v} R)
    [M.IsCohenMacaulay] [Module.Finite R M] [Nontrivial M]
    (mem : p ∈ associatedPrimes R M) : p ∈ (Module.annihilator R M).minimalPrimes := by
  have eq := Eq.trans M.depth_eq_supportDim_unbot_of_cohenMacaulay
    (depth_eq_dim_quotient_associated_prime_of_isCohenMacaulay p M mem)
  rw [← WithBot.coe_inj, WithBot.coe_unbot, WithBot.coe_unbot, ringKrullDim_quotient,
    Module.supportDim_eq_ringKrullDim_quotient_annihilator, ringKrullDim_quotient] at eq
  have : p.IsPrime := mem.1
  have ann_le : Module.annihilator R M ≤ p := (le_of_eq_of_le Submodule.annihilator_top.symm
    (AssociatedPrimes.mem_iff.mp mem).annihilator_le)
  rcases Ideal.exists_minimalPrimes_le ann_le with ⟨p', hp', le⟩
  rcases lt_or_eq_of_le le with lt|eq
  · classical
    let f : WithBot (PrimeSpectrum.zeroLocus (p : Set R)) →
        (PrimeSpectrum.zeroLocus ((Module.annihilator R M) : Set R)) := fun I ↦ by
        by_cases eqbot : I = ⊥
        · exact ⟨⟨p', hp'.1.1⟩, hp'.1.2⟩  -- PORT
        · exact ⟨(I.unbot eqbot).1, PrimeSpectrum.zeroLocus_anti_mono ann_le (I.unbot eqbot).2⟩
    have f_mono : StrictMono f := by
      intro a b alt
      by_cases eqbot : a = ⊥
      · simp only [eqbot, ↓reduceDIte, alt.ne_bot, Subtype.mk_lt_mk, f]
        apply lt_of_lt_of_le lt (b.unbot alt.ne_bot).2
      · simp only [eqbot, ↓reduceDIte, alt.ne_bot, Subtype.mk_lt_mk, Subtype.coe_lt_coe, f]
        rw [← WithBot.coe_lt_coe, WithBot.coe_unbot, WithBot.coe_unbot]
        exact alt
    have dim_le := Order.krullDim_le_of_strictMono f f_mono
    have : Nonempty (PrimeSpectrum.zeroLocus (p : Set R)) := Nonempty.intro ⟨⟨p, mem.1⟩, le_refl p⟩
    rw [Order.krullDim_withBot, eq, ← ringKrullDim_quotient] at dim_le
    have nebot : ringKrullDim (R ⧸ p) ≠ ⊥ := quotient_prime_ringKrullDim_ne_bot mem.1
    have netop : (ringKrullDim (R ⧸ p)).unbot nebot ≠ ⊤ := by
      have : FiniteRingKrullDim R := inferInstance  -- PORT
      have : ringKrullDim (R ⧸ p) ≠ ⊤ :=
        ne_top_of_le_ne_top ringKrullDim_ne_top
         (ringKrullDim_le_of_surjective (Ideal.Quotient.mk p) (Ideal.Quotient.mk_surjective))
      simpa [← WithBot.coe_inj.not]
    rcases ENat.ne_top_iff_exists.mp netop with ⟨m, hm⟩
    have : (ringKrullDim (R ⧸ p)).unbot nebot + 1 ≤ (ringKrullDim (R ⧸ p)).unbot nebot := by
      rw [← WithBot.coe_le_coe]
      simpa using dim_le
    absurd this
    rw [← hm, not_le, ← ENat.coe_one, ← ENat.coe_add, ENat.coe_lt_coe]
    exact lt_add_one m
  · simpa [← eq] using hp'

lemma associated_prime_eq_minimalPrimes_isCohenMacaulay (M : ModuleCat.{v} R)
    [M.IsCohenMacaulay] [Module.Finite R M] [Nontrivial M] :
    associatedPrimes R M = (Module.annihilator R M).minimalPrimes :=
  le_antisymm (fun p hp ↦ associated_prime_minimal_of_isCohenMacaulay p M hp)
    (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R M)

lemma quotSMulTop_isCohenMacaulay_iff_isCohenMacaulay (M : ModuleCat.{v} R) [Module.Finite R M]
    (r : R) (reg : IsSMulRegular M r) (mem : r ∈ maximalIdeal R) :
     M.IsCohenMacaulay ↔ (ModuleCat.of R (QuotSMulTop r M)).IsCohenMacaulay := by
  simp only [ModuleCat.isCohenMacaulay_iff]
  by_cases ntr : Subsingleton M
  · have : Subsingleton (QuotSMulTop r M) := Function.Surjective.subsingleton
      (Submodule.mkQ_surjective _)
    simp [ntr, this]
  · have ntr1 : Nontrivial M := not_subsingleton_iff_nontrivial.mp ntr
    have ntr2 : Nontrivial (QuotSMulTop r M) := quotSMulTop_nontrivial mem M
    simp only [not_subsingleton_iff_nontrivial.mpr ntr2, false_or, ntr]
    rw [← Module.supportDim_quotSMulTop_succ_eq_supportDim reg mem,
      ← IsLocalRing.depth_quotSMulTop_succ_eq_moduleDepth M r reg mem, WithBot.coe_add]
    exact ENat.WithBot.add_natCast_cancel (c := 1)

lemma quotient_regular_isCohenMacaulay_iff_isCohenMacaulay
    (M : ModuleCat.{v} R) [Module.Finite R M] (rs : List R) (reg : IsRegular M rs) :
    M.IsCohenMacaulay ↔
    (ModuleCat.of R (M ⧸ Ideal.ofList rs • (⊤ : Submodule R M))).IsCohenMacaulay := by
  have ntr2 : Nontrivial (M ⧸ Ideal.ofList rs • (⊤ : Submodule R M)) :=
    (IsRegular.quot_ofList_smul_nontrivial reg ⊤)
  have ntr1 : Nontrivial M := Function.Surjective.nontrivial (Submodule.mkQ_surjective
    (Ideal.ofList rs • (⊤ : Submodule R M)))
  simp only [isCohenMacaulay_iff, ← not_nontrivial_iff_subsingleton, ntr1, not_true_eq_false,
    false_or, ntr2]
  rw [← Module.supportDim_add_length_eq_supportDim_of_isRegular rs reg,
    ← depth_quotient_regular_sequence_add_length_eq_depth M rs reg, WithBot.coe_add]
  exact ENat.WithBot.add_natCast_cancel (c := rs.length)

variable [p.IsPrime] {Rₚ : Type u'} [CommRing Rₚ] [Algebra R Rₚ] [IsLocalization.AtPrime Rₚ p]

/-- Turn a `R`-linear map into `algebraMap R A`-semilinear map if its target is an `A`-module. -/
abbrev SemiLinearMapAlgebraMapOfLinearMap {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] [Module A N]
    [IsScalarTower R A N] (f : M →ₗ[R] N) : M →ₛₗ[algebraMap R A] N where
  __ := f
  map_smul' m r := by simp

/-- Turn a `algebraMap R A`-semilinear map into a `R`-linear map. -/
abbrev LinearMapOfSemiLinearMapAlgebraMap {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] [Module A N]
    [IsScalarTower R A N] (f : M →ₛₗ[algebraMap R A] N) : M →ₗ[R] N where
  __ := f
  map_smul' m r := by simp

variable (Rₚ) in
/-- Given `R`-algebra `Rₚ`, `R`-module `M` and `Rₚ`-module `Mₚ` and `f : M →ₗ[R] Mₚ`,
The linear map `QuotSMulTop x M →ₗ[R] QuotSMulTop ((algebraMap R Rₚ) x) Mₚ` lifted from `f`. -/
abbrev quotSMulTop_isLocalizedModule_map (x : R) (M : Type*) [AddCommGroup M] [Module R M]
    (Mₚ : Type*) [AddCommGroup Mₚ] [Module R Mₚ] [Module Rₚ Mₚ] [IsScalarTower R Rₚ Mₚ]
    (f : M →ₗ[R] Mₚ) :
    QuotSMulTop x M →ₗ[R] QuotSMulTop ((algebraMap R Rₚ) x) Mₚ :=
  LinearMapOfSemiLinearMapAlgebraMap (Submodule.mapQ _ _
    (SemiLinearMapAlgebraMapOfLinearMap f)
    (fun m hm ↦ by
      rw [← Submodule.ideal_span_singleton_smul] at hm
      simp only [Submodule.mem_comap, LinearMap.coe_mk, LinearMap.coe_toAddHom]
      refine Submodule.smul_induction_on hm (fun r hr m hm ↦ ?_)
        (fun m1 m2 hm1 hm2 ↦ by simpa using Submodule.add_mem _ hm1 hm2)
      rcases Ideal.mem_span_singleton'.mp hr with ⟨r', hr'⟩
      simpa only [← hr', map_smul, mul_comm r' x, ← smul_smul,
        algebra_compatible_smul Rₚ x (r' • f m)]
        using Submodule.smul_mem_pointwise_smul (r' • f m) ((algebraMap R Rₚ) x) ⊤ hm))

variable (Rₚ) in
omit [IsLocalRing R] [IsNoetherianRing R] [Small.{v, u} R] in
lemma isLocalizedModule_quotSMulTop_isLocalizedModule_map (x : R)
    (M : Type*) [AddCommGroup M] [Module R M] (Mₚ : Type*) [AddCommGroup Mₚ] [Module R Mₚ]
    [Module Rₚ Mₚ] [IsScalarTower R Rₚ Mₚ] (f : M →ₗ[R] Mₚ) [IsLocalizedModule.AtPrime p f] :
    IsLocalizedModule.AtPrime p (quotSMulTop_isLocalizedModule_map Rₚ x M Mₚ f) where
  map_units r := by
    let alg := (Algebra.algHom R Rₚ (Module.End Rₚ (QuotSMulTop ((algebraMap R Rₚ) x) Mₚ)))
    rcases isUnit_iff_exists.mp (IsUnit.algebraMap_of_algebraMap (r := r.1) alg.toLinearMap
      (map_one alg) (IsLocalization.map_units Rₚ r)) with ⟨s, hs1, hs2⟩
    exact isUnit_iff_exists.mpr ⟨LinearMap.restrictScalars R s,
      ⟨LinearMap.ext (fun x ↦ by simpa using DFunLike.congr hs1 (Eq.refl x)),
        LinearMap.ext (fun x ↦ by simpa using DFunLike.congr hs2 (Eq.refl x))⟩⟩
  surj y := by
    induction y using Submodule.Quotient.induction_on
    rename_i y
    rcases IsLocalizedModule.surj (S := p.primeCompl) (f := f) y with ⟨z, hz⟩
    use (Submodule.Quotient.mk z.1, z.2)
    simp [← hz]
  exists_of_eq {y1 y2} h := by
    induction y1 using Submodule.Quotient.induction_on
    induction y2 using Submodule.Quotient.induction_on
    rename_i y1 y2
    simp only [LinearMap.coe_mk, LinearMap.coe_toAddHom, Submodule.mapQ_apply] at h
    have h := (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero_of_eq h)
    rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h with ⟨m, _, hm⟩
    rcases IsLocalizedModule.surj p.primeCompl f m with ⟨⟨z, s⟩, hz⟩
    have eq : f (s • (y1 - y2)) = f (x • z) := by simp [← hm, ← hz, smul_comm s x m]
    rcases IsLocalizedModule.exists_of_eq (S := p.primeCompl) eq with ⟨c, hc⟩
    use c * s
    apply sub_eq_zero.mp
    -- PORT: `M ⧸ x • ⊤` and `QuotSMulTop x M` no longer unify under `simpa`
    have hxz : (Submodule.Quotient.mk (x • z) : QuotSMulTop x M) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_pointwise_smul z x ⊤ Submodule.mem_top)
    have h : (0 : QuotSMulTop x M) = Submodule.Quotient.mk (c • s • (y1 - y2)) := by
      rw [hc, Submodule.Quotient.mk_smul, hxz, smul_zero]
    simp [h, smul_sub, mul_smul]

variable [Small.{v'} Rₚ] [IsNoetherianRing Rₚ]
  (M : ModuleCat.{v} R) (Mₚ : ModuleCat.{v'} Rₚ) [Module R Mₚ] [IsScalarTower R Rₚ Mₚ]
  (f : M →ₗ[R] Mₚ) [IsLocalizedModule.AtPrime p f]

include p f

lemma isLocalization_at_prime_prime_depth_le_depth [IsLocalRing Rₚ] [Module.Finite R M]
    [ntr : Nontrivial Mₚ] : p.depth M ≤ IsLocalRing.depth Mₚ := by
  have : Module.Finite Rₚ Mₚ := Module.Finite.of_isLocalizedModule p.primeCompl f
  have : Nontrivial M := by
    by_contra h
    absurd not_subsingleton_iff_nontrivial.mpr ntr
    rw [IsLocalizedModule.subsingleton_iff_ker_eq_top p.primeCompl f]
    have := (Submodule.subsingleton_iff R).mpr (not_nontrivial_iff_subsingleton.mp h)
    apply Subsingleton.elim
  simp only [IsLocalRing.depth_eq_sSup_length_regular, Ideal.depth]
  have : Module.Finite R (Shrink.{v, u} (R ⧸ p)) :=
    Module.Finite.equiv (Shrink.linearEquiv R (R ⧸ p)).symm
  have smul_lt : p • (⊤ : Submodule R M) < ⊤ :=
    Ne.lt_top' (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      ((IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top')).trans
      (IsLocalRing.maximalIdeal_le_jacobson _)))
  have h_supp : Module.support R (of R (Shrink.{v, u} (R ⧸ p))) = PrimeSpectrum.zeroLocus p := by
    rw [(Shrink.linearEquiv R (R ⧸ p)).support_eq, Module.support_eq_zeroLocus,
      Ideal.annihilator_quotient]
  rw [moduleDepth_eq_sSup_length_regular p _ _ smul_lt h_supp]
  apply sSup_le (fun n hn ↦ le_sSup ?_)
  rcases hn with ⟨rs, reg, mem, len⟩
  refine ⟨rs.map (algebraMap R Rₚ), reg.isRegular_of_isLocalizedModule_of_mem Rₚ p f mem,
    fun _ hr ↦ ?_, by simpa using len⟩
  rcases List.mem_map.mp hr with ⟨r, hr, eq⟩
  simpa only [← eq, IsLocalization.AtPrime.to_map_mem_maximal_iff Rₚ p] using mem r hr

omit [Small.{v', u'} Rₚ] in
lemma isLocalize_at_prime_dim_eq_prime_depth_of_isCohenMacaulay
    [Module.Finite R M] [M.IsCohenMacaulay] [ntr : Nontrivial Mₚ] :
    Module.supportDim Rₚ Mₚ = p.depth M := by
  have : IsLocalRing Rₚ := IsLocalization.AtPrime.isLocalRing Rₚ p
  have : Module.Finite Rₚ Mₚ := Module.Finite.of_isLocalizedModule p.primeCompl f
  have : Nontrivial M := by
    by_contra h
    absurd not_subsingleton_iff_nontrivial.mpr ntr
    rw [IsLocalizedModule.subsingleton_iff_ker_eq_top p.primeCompl f]
    have := (Submodule.subsingleton_iff R).mpr (not_nontrivial_iff_subsingleton.mp h)
    apply Subsingleton.elim
  have : p.depth M ≠ ⊤ :=
    ne_top_of_le_ne_top (depth_ne_top M) (ideal_depth_le_depth p Ideal.IsPrime.ne_top' M)
  rcases ENat.ne_top_iff_exists.mp this with ⟨n, hn⟩
  induction n generalizing M Mₚ
  · simp only [← hn, CharP.cast_eq_zero, WithBot.coe_zero]
    have min : p ∈ (Module.annihilator R M).minimalPrimes := by
      simp only [CharP.cast_eq_zero, Ideal.depth] at hn
      rw [Eq.comm, moduleDepth_eq_zero_of_hom_nontrivial,
        ((Shrink.linearEquiv R (R ⧸ p)).congrLeft M R).nontrivial_congr] at hn
      obtain ⟨g, hg⟩ : ∃ g : R ⧸ p →ₗ[R] M, g ≠ 0 := exists_ne 0
      have : g 1 ≠ 0 := by
        by_contra eq0
        absurd hg
        apply LinearMap.ext (fun r ↦ ?_)
        induction r using Submodule.Quotient.induction_on
        rename_i r
        nth_rw 1 [← mul_one r, ← smul_eq_mul, Submodule.Quotient.mk_smul, map_smul]
        simp [eq0]
      have le : p ≤ LinearMap.ker (LinearMap.toSpanSingleton R M (g 1)) := by
        intro r hr
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← map_smul,
          ← map_one (Ideal.Quotient.mk p), ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul]
        simp [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
      rcases exists_le_isAssociatedPrime_of_isNoetherianRing R (g 1) this with ⟨p', ass, hp'⟩
      let P : PrimeSpectrum R := ⟨p, ‹_›⟩
      have ntr : Nontrivial (LocalizedModule P.asIdeal.primeCompl M) :=
        (IsLocalizedModule.linearEquiv p.primeCompl
          (LocalizedModule.mkLinearMap p.primeCompl M) f).nontrivial
      have mem_supp := Module.mem_support_iff.mpr ntr
      simp only [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus,
        SetLike.coe_subset_coe, P] at mem_supp
      have min := associated_prime_minimal_of_isCohenMacaulay p' M ass
      convert min
      simp only [Ideal.minimalPrimes, Set.mem_setOf_eq] at min
      -- PORT: the associated-prime lemma now gives `⊥.colon {g 1} ≤ p'`
      have hk : LinearMap.ker (LinearMap.toSpanSingleton R M (g 1)) ≤ (⊥ : Submodule R M).colon {g 1} :=
        fun r hr => Submodule.mem_colon.mpr fun y hy => by
          rw [Set.mem_singleton_iff.mp hy]; exact hr
      exact min.eq_of_le ⟨‹_›, mem_supp⟩ (le.trans (hk.trans hp'))
    have : Module.support Rₚ Mₚ = {closedPoint Rₚ} := by
      apply le_antisymm
      · intro I hI
        simp only [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus,
          SetLike.coe_subset_coe] at hI
        have le : (Module.annihilator R M).map (algebraMap R Rₚ) ≤ Module.annihilator Rₚ Mₚ := by
          apply Ideal.map_le_iff_le_comap.mpr (fun r hr ↦ ?_)
          simp only [Ideal.mem_comap, Module.mem_annihilator, algebraMap_smul]
          intro m
          rcases (IsLocalizedModule.mk'_surjective p.primeCompl f) m with ⟨⟨l, s⟩, h⟩
          simp [← h, Function.uncurry_apply_pair, ← IsLocalizedModule.mk'_smul,
            Module.mem_annihilator.mp hr l]
        have : maximalIdeal Rₚ ∈
          ((Module.annihilator R M).map (algebraMap R Rₚ)).minimalPrimes := by
          simpa [IsLocalization.minimalPrimes_map p.primeCompl,
            IsLocalization.AtPrime.under_maximalIdeal Rₚ p] using min
        simp only [Ideal.minimalPrimes, Set.mem_setOf_eq] at this
        exact PrimeSpectrum.ext (this.eq_of_le ⟨I.2, le.trans hI⟩ (le_maximalIdeal_of_isPrime I.1))
      · simpa using IsLocalRing.closedPoint_mem_support Rₚ Mₚ
    have : Unique (Module.support Rₚ Mₚ) := by simpa [this] using Set.uniqueSingleton _
    exact Order.krullDim_eq_zero_of_unique
  · rename_i n ih _ _ _ _ _ _ _
    have : Subsingleton ((ModuleCat.of R (Shrink.{v} (R ⧸ p))) →ₗ[R] M) := by
      by_contra ntr
      rw [not_subsingleton_iff_nontrivial, ← moduleDepth_eq_zero_of_hom_nontrivial] at ntr
      simp [Ideal.depth, ntr] at hn
    rcases IsSMulRegular.subsingleton_linearMap_iff.mp
      (((Shrink.linearEquiv R (R ⧸ p)).congrLeft M R).symm.subsingleton) with ⟨a, mem, reg⟩
    rw [Ideal.annihilator_quotient] at mem
    let M' := ModuleCat.of R (QuotSMulTop a M)
    have : Nontrivial M' := quotSMulTop_nontrivial (le_maximalIdeal_of_isPrime p mem) M
    have : M'.IsCohenMacaulay := (quotSMulTop_isCohenMacaulay_iff_isCohenMacaulay M a reg
      (le_maximalIdeal_of_isPrime p mem)).mp ‹_›
    have netop' : p.depth M' ≠ ⊤ :=
      ne_top_of_le_ne_top (depth_ne_top M') (ideal_depth_le_depth p Ideal.IsPrime.ne_top' M')
    have depth_eq : p.depth M'= n := by
      simp only [Nat.cast_add, ← p.depth_quotSMulTop_succ_eq_moduleDepth M a reg mem] at hn
      exact (WithTop.add_right_inj (ENat.coe_ne_top 1)).mp hn.symm
    let M'ₚ := ModuleCat.of Rₚ (QuotSMulTop ((algebraMap R Rₚ) a) Mₚ)
    have map_mem : (algebraMap R Rₚ) a ∈ maximalIdeal Rₚ :=
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff Rₚ p a _).mpr mem)
    have : Nontrivial M'ₚ := quotSMulTop_nontrivial map_mem Mₚ
    have eq_succ : Module.supportDim Rₚ M'ₚ + 1 = Module.supportDim Rₚ Mₚ :=
      Module.supportDim_quotSMulTop_succ_eq_supportDim
        (reg.of_isLocalizedModule Rₚ p.primeCompl f) map_mem
    have := isLocalizedModule_quotSMulTop_isLocalizedModule_map p Rₚ a M Mₚ f
    simp [← eq_succ, ← hn, depth_eq, ih M' M'ₚ (quotSMulTop_isLocalizedModule_map Rₚ a M Mₚ f)
      inferInstance ‹_› netop' depth_eq.symm]

lemma isLocalize_at_prime_isCohenMacaulay_of_isCohenMacaulay [IsLocalRing Rₚ] [Module.Finite R M]
    [M.IsCohenMacaulay] : Mₚ.IsCohenMacaulay := by
  have : Module.Finite Rₚ Mₚ := Module.Finite.of_isLocalizedModule p.primeCompl f
  simp only [ModuleCat.isCohenMacaulay_iff]
  by_cases ntr : Subsingleton Mₚ
  · simp [ntr]
  · simp only [ntr, false_or]
    have ntr2 : Nontrivial Mₚ := not_subsingleton_iff_nontrivial.mp ntr
    apply le_antisymm _ (depth_le_supportDim Mₚ)
    rw [isLocalize_at_prime_dim_eq_prime_depth_of_isCohenMacaulay p M Mₚ f]
    exact WithBot.coe_le_coe.mpr (isLocalization_at_prime_prime_depth_le_depth p M Mₚ f)

lemma isLocalize_at_prime_depth_eq_of_isCohenMacaulay [IsLocalRing Rₚ] [Module.Finite R M]
    [Nontrivial Mₚ] [M.IsCohenMacaulay] :
    p.depth M = IsLocalRing.depth Mₚ := by
  have : Module.Finite Rₚ Mₚ := Module.Finite.of_isLocalizedModule p.primeCompl f
  apply le_antisymm (isLocalization_at_prime_prime_depth_le_depth p M Mₚ f)
  rw [← WithBot.coe_le_coe, ← isLocalize_at_prime_dim_eq_prime_depth_of_isCohenMacaulay p M Mₚ f]
  exact (depth_le_supportDim Mₚ)

end IsLocalization

-- have some universe problem may have better statement using `IsLocalizedModule`
lemma localize_at_prime_isCohenMacaulay_of_isCohenMacaulay [IsLocalRing R] [IsNoetherianRing R]
    (p : Ideal R) [p.IsPrime] [Small.{v} R]
    (M : ModuleCat.{v} R) [Module.Finite R M] [M.IsCohenMacaulay] :
    (ModuleCat.of (Localization.AtPrime p) (LocalizedModule.AtPrime p M)).IsCohenMacaulay :=
  isLocalize_at_prime_isCohenMacaulay_of_isCohenMacaulay p M _
    (LocalizedModule.mkLinearMap p.primeCompl M)

-- have some universe problem may have better statement using `IsLocalizedModule`
lemma localize_at_prime_depth_eq_of_isCohenMacaulay [IsLocalRing R] [IsNoetherianRing R]
    (p : Ideal R) [p.IsPrime] [Small.{v} R] (M : ModuleCat.{v} R) [Module.Finite R M]
    [M.IsCohenMacaulay] [Nontrivial (LocalizedModule.AtPrime p M)] : p.depth M =
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule.AtPrime p M)) :=
  isLocalize_at_prime_depth_eq_of_isCohenMacaulay p M _
    (LocalizedModule.mkLinearMap p.primeCompl M)

variable (R)

/-- A local ring is Cohen Macaulay if `ringKrullDim R = IsLocalRing.depth (ModuleCat.of R R)`. -/
class IsCohenMacaulayLocalRing : Prop extends IsLocalRing R where
  depth_eq_dim : ringKrullDim R = IsLocalRing.depth (ModuleCat.of R R)

lemma isCohenMacaulayLocalRing_def [IsLocalRing R] : IsCohenMacaulayLocalRing R ↔
    ringKrullDim R = IsLocalRing.depth (ModuleCat.of R R) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

lemma isCohenMacaulayLocalRing_of_ringKrullDim_le_depth [IsLocalRing R] [IsNoetherianRing R]
    (le : ringKrullDim R ≤ IsLocalRing.depth (ModuleCat.of R R)) : IsCohenMacaulayLocalRing R :=
  (isCohenMacaulayLocalRing_def _).mpr (le_antisymm le (depth_le_ringKrullDim _))

--may be able to remove noetherian condition here by modify `IsLocalRing.depth_eq_of_ringEquiv`
lemma isCohenMacaulayLocalRing_of_ringEquiv {R R' : Type*} [CommRing R] [CommRing R']
    [IsNoetherianRing R] (e : R ≃+* R') [CM : IsCohenMacaulayLocalRing R] :
    IsCohenMacaulayLocalRing R' := by
  have := e.isLocalRing
  have : IsNoetherianRing R' := isNoetherianRing_of_ringEquiv R e
  simp only [isCohenMacaulayLocalRing_def] at CM ⊢
  rw [← ringKrullDim_eq_of_ringEquiv e, ← IsLocalRing.depth_eq_of_ringEquiv e, CM]

lemma isCohenMacaulayLocalRing_iff [IsLocalRing R] :
    IsCohenMacaulayLocalRing R ↔ (ModuleCat.of R R).IsCohenMacaulay := by
  simp [isCohenMacaulayLocalRing_def, isCohenMacaulay_iff,
    not_subsingleton_iff_nontrivial.mpr inferInstance, Module.supportDim_self_eq_ringKrullDim]

theorem isCohenMacaulay_self_of_localRing [IsCohenMacaulayLocalRing R] : (ModuleCat.of R R).IsCohenMacaulay :=
  (isCohenMacaulayLocalRing_iff R).mp ‹_›

lemma isCohenMacaulayLocalRing_localization_atPrime [IsCohenMacaulayLocalRing R]
    [IsNoetherianRing R] (p : Ideal R) [p.IsPrime]
    (Rₚ : Type*) [CommRing Rₚ] [Algebra R Rₚ] [IsLocalization.AtPrime Rₚ p] :
    IsCohenMacaulayLocalRing Rₚ := by
  letI := isCohenMacaulay_self_of_localRing R
  have := IsLocalization.AtPrime.isLocalRing Rₚ p
  have := IsLocalization.isNoetherianRing p.primeCompl Rₚ ‹_›
  rw [isCohenMacaulayLocalRing_iff]
  exact isLocalize_at_prime_isCohenMacaulay_of_isCohenMacaulay p (ModuleCat.of R R)
    (ModuleCat.of Rₚ Rₚ) (Algebra.linearMap R Rₚ)

lemma associatedPrimes_self_eq_minimalPrimes [IsCohenMacaulayLocalRing R] [IsNoetherianRing R] :
    associatedPrimes R R = minimalPrimes R := by
  letI := isCohenMacaulay_self_of_localRing R
  have : Module.annihilator R R = ⊥ := Module.annihilator_eq_bot.mpr inferInstance
  simp [associated_prime_eq_minimalPrimes_isCohenMacaulay (ModuleCat.of R R), this, minimalPrimes]

/-- A commutative ring is Cohen Macaulay if its localization at every prime
`IsCohenMacaulayLocalRing`. -/
class IsCohenMacaulayRing : Prop where
  CM_localize : ∀ p : Ideal R, ∀ (_ : p.IsPrime), IsCohenMacaulayLocalRing (Localization.AtPrime p)

lemma isCohenMacaulayRing_def : IsCohenMacaulayRing R ↔
    ∀ p : Ideal R, ∀ (_ : p.IsPrime), IsCohenMacaulayLocalRing (Localization.AtPrime p) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

lemma isCohenMacaulayRing_def' : IsCohenMacaulayRing R ↔
  ∀ p : PrimeSpectrum R, IsCohenMacaulayLocalRing (Localization.AtPrime p.1) :=
  ⟨fun ⟨h⟩ ↦ fun p ↦ h p.1 p.2, fun h ↦ ⟨fun p hp ↦ h ⟨p, hp⟩⟩⟩

lemma isCohenMacaulayRing_iff [IsNoetherianRing R] : IsCohenMacaulayRing R ↔
    ∀ m : Ideal R, ∀ (_ : m.IsMaximal), IsCohenMacaulayLocalRing (Localization.AtPrime m) := by
  refine ⟨fun ⟨h⟩ ↦ fun m hm ↦ h m (Ideal.IsMaximal.isPrime hm), fun h ↦ ⟨fun p hp ↦  ?_⟩⟩
  rcases Ideal.exists_le_maximal p (Ideal.IsPrime.ne_top hp) with ⟨m, hm, le⟩
  have := (isCohenMacaulayLocalRing_iff _).mp (h m hm)
  let Rₘ := Localization.AtPrime m
  let Rₚ := Localization.AtPrime p
  have disj := (Set.disjoint_compl_left_iff_subset.mpr le)
  have : (p.map (algebraMap R Rₘ)).IsPrime :=  -- PORT
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl Rₘ p hp disj
  have le' : m.primeCompl ≤ p.primeCompl := by simpa [Ideal.primeCompl] using le
  let : Algebra Rₘ Rₚ := IsLocalization.localizationAlgebraOfSubmonoidLe Rₘ Rₚ _ _ le'
  have := IsLocalization.localization_isScalarTower_of_submonoid_le Rₘ Rₚ _ _ le'
  have : IsLocalization.AtPrime (Localization.AtPrime (Ideal.map (algebraMap R Rₘ) p)) p := by
    convert IsLocalization.isLocalization_atPrime_localization_atPrime m.primeCompl
      (p.map (algebraMap R Rₘ))
    exact (IsLocalization.under_map_of_isPrime_disjoint m.primeCompl Rₘ hp disj).symm  -- PORT
  let e' := (IsLocalization.algEquiv p.primeCompl Rₚ
      (Localization.AtPrime (Ideal.map (algebraMap R Rₘ) p)))
  let e : Rₚ ≃ₐ[Rₘ] Localization.AtPrime (Ideal.map (algebraMap R Rₘ) p) :=
    AlgEquiv.ofLinearEquiv (LinearEquiv.extendScalarsOfIsLocalization m.primeCompl Rₘ e')
      (map_one e') (map_mul e')
  have : IsLocalization.AtPrime Rₚ (Ideal.map (algebraMap R Rₘ) p) :=
    IsLocalization.isLocalization_of_algEquiv (Ideal.map (algebraMap R Rₘ) p).primeCompl e.symm
  exact (isCohenMacaulayLocalRing_iff _).mpr
    (isLocalize_at_prime_isCohenMacaulay_of_isCohenMacaulay (p.map (algebraMap R Rₘ))
    (ModuleCat.of Rₘ Rₘ) (ModuleCat.of Rₚ Rₚ) (Algebra.linearMap Rₘ Rₚ))

lemma isCohenMacaulayRing_of_ringEquiv {R R' : Type*} [CommRing R] [CommRing R']
    [IsNoetherianRing R] (e : R ≃+* R') [CM : IsCohenMacaulayRing R] :
    IsCohenMacaulayRing R' := by
  apply (isCohenMacaulayRing_def R').mpr (fun p' hp' ↦ ?_)
  let p := p'.comap e
  have : Submonoid.map e.toMonoidHom p.primeCompl = p'.primeCompl := by
    ext x
    have : (∃ y, e y ∉ p' ∧ e y = x) ↔ x ∉ p' := ⟨fun ⟨y, hy, eq⟩ ↦ by simpa [← eq],
      fun h ↦ ⟨e.symm x, by simpa, RingEquiv.apply_symm_apply e x⟩⟩
    simpa only [Ideal.primeCompl, p]
  let _ := (isCohenMacaulayRing_def R).mp ‹_› p (Ideal.comap_isPrime e p')
  exact isCohenMacaulayLocalRing_of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime p) (Localization.AtPrime p') e this)

lemma IsCohenMacaulayRing.of_isCohenMacaulayLocalRing [IsCohenMacaulayLocalRing R]
    [IsNoetherianRing R] : IsCohenMacaulayRing R := by
  apply (isCohenMacaulayRing_iff R).mpr (fun m hm ↦ ?_)
  let _ := IsLocalization.of_le_isUnit (S := m.primeCompl) (fun x hx ↦ by simpa [eq_maximalIdeal hm, IsUnit.mem_submonoid_iff] using hx)
  let e := (IsLocalization.algEquiv m.primeCompl R (Localization.AtPrime m)).toRingEquiv
  exact isCohenMacaulayLocalRing_of_ringEquiv e

lemma IsCohenMacaulayLocalRing.of_isLocalRing_of_isCohenMacaulayRing [IsLocalRing R]
    [IsNoetherianRing R] [IsCohenMacaulayRing R] : IsCohenMacaulayLocalRing R := by
  let _ := IsLocalization.of_le_isUnit (S := (maximalIdeal R).primeCompl) (fun x hx ↦ by simpa [IsUnit.mem_submonoid_iff] using hx)
  let _ := (isCohenMacaulayRing_def R).mp ‹_› (maximalIdeal R) inferInstance
  let e := (IsLocalization.algEquiv (maximalIdeal R).primeCompl R
    (Localization.AtPrime (maximalIdeal R))).toRingEquiv
  exact isCohenMacaulayLocalRing_of_ringEquiv e.symm

open Ideal

open Pointwise in
lemma quotient_regular_smul_top_isCohenMacaulay_iff_isCohenMacaulay [IsLocalRing R]
    [IsNoetherianRing R] (x : R) (reg : IsSMulRegular R x) (mem : x ∈ maximalIdeal R) :
    IsCohenMacaulayLocalRing R ↔ IsCohenMacaulayLocalRing (R ⧸ x • (⊤ : Ideal R)) := by
  have : IsLocalRing (R ⧸ x • (⊤ : Ideal R)) :=
    have : Nontrivial (R ⧸ x • (⊤ : Ideal R)) :=
      Quotient.nontrivial_iff.mpr (by simpa [← Submodule.ideal_span_singleton_smul])
    have : IsLocalHom (Ideal.Quotient.mk (x • (⊤ : Ideal R))) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    IsLocalRing.of_surjective (Ideal.Quotient.mk (x • (⊤ : Ideal R))) Ideal.Quotient.mk_surjective
  have : ringKrullDim R = ringKrullDim (R ⧸ x • (⊤ : Ideal R)) + 1 := by
    rw [← Module.supportDim_quotient_eq_ringKrullDim, ← Module.supportDim_self_eq_ringKrullDim]
    exact (Module.supportDim_quotSMulTop_succ_eq_supportDim reg mem).symm
  simp only [isCohenMacaulayLocalRing_def, this, ← depth_quotient_regular_succ_eq_depth x reg mem,
    WithBot.coe_add, WithBot.coe_one]
  exact ENat.WithBot.add_natCast_cancel (c := 1)

lemma quotient_span_regular_isCohenMacaulay_iff_isCohenMacaulay [IsLocalRing R] [IsNoetherianRing R]
    (x : R) (reg : IsSMulRegular R x) (mem : x ∈ maximalIdeal R) :
    IsCohenMacaulayLocalRing R ↔ IsCohenMacaulayLocalRing (R ⧸ Ideal.span {x}) := by
  have : IsLocalRing (R ⧸ Ideal.span {x}) :=
    have : Nontrivial (R ⧸ Ideal.span {x}) :=
      Quotient.nontrivial_iff.mpr (by simpa [← Submodule.ideal_span_singleton_smul])
    have : IsLocalHom (Ideal.Quotient.mk (Ideal.span {x})) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    IsLocalRing.of_surjective (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
  simp only [isCohenMacaulayLocalRing_def,
    ← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim reg mem,
    ← depth_quotient_span_regular_succ_eq_depth x reg mem, WithBot.coe_add, WithBot.coe_one]
  exact ENat.WithBot.add_natCast_cancel (c := 1)

lemma quotient_regular_sequence_isCohenMacaulay_iff_isCohenMacaulay [IsLocalRing R]
    [IsNoetherianRing R] (rs : List R) (reg : IsWeaklyRegular R rs)
    (mem : ∀ r ∈ rs, r ∈ maximalIdeal R) : IsCohenMacaulayLocalRing R ↔
    IsCohenMacaulayLocalRing (R ⧸ Ideal.ofList rs) := by
  have : IsLocalRing (R ⧸ Ideal.ofList rs) :=
    have : Nontrivial (R ⧸ Ideal.ofList rs) := Submodule.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top IsPrime.ne_top' (span_le.mpr mem))
    have : IsLocalHom (Ideal.Quotient.mk (Ideal.ofList rs)) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    IsLocalRing.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have reg' : IsRegular R rs :=
    ⟨reg, by simpa using (show (⊤ : Ideal R) ≠ Ideal.ofList rs from
      ((show Ideal.ofList rs ≤ maximalIdeal R from Ideal.span_le.mpr mem).trans_lt IsPrime.ne_top'.lt_top).ne_top.symm)⟩
  simp only [isCohenMacaulayLocalRing_def,
    ← ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs reg',
    ← depth_quotient_regular_sequence_add_length_eq_depth rs reg mem, WithBot.coe_add]
  exact ENat.WithBot.add_natCast_cancel (c := rs.length)

end


/- Public source module StrongSix.CM.Catenary -/
section
/-
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
-- Ported from Guan–Hu, github.com/Thmoas-Guan/mathlib4_fork (branch ABS-Criterion-Project-new,
-- commit 0ff6e01f, Apache-2.0; arXiv:2510.24818). Changes: module format only, plus fixes marked `PORT`.


/-!

# CM Local Ring is Catenary

-/

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

open RingTheory.Sequence IsLocalRing Ideal

omit [IsNoetherianRing R] in
lemma Ideal.ofList_spanFinrank_le_length (rs : List R) :
  Submodule.spanFinrank (ofList rs) ≤ rs.length := by
  classical
  simp only [Ideal.ofList, ← List.coe_toFinset]
  apply le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet rs.toFinset))
  rw [Set.ncard_coe_finset]
  apply List.toFinset_card_le

lemma Ideal.ofList_height_le_length (rs : List R) (h : Ideal.ofList rs ≠ ⊤) :
    (Ideal.ofList rs).height ≤ rs.length := by
  apply le_trans (Ideal.height_le_spanFinrank _ h)
  exact (Nat.cast_le.mpr (ofList_spanFinrank_le_length rs))

lemma IsLocalRing.Ideal.ofList_height_le_length' [IsLocalRing R] (rs : List R)
    (mem : ∀ r ∈ rs, r ∈ maximalIdeal R) : (Ideal.ofList rs).height ≤ rs.length :=
  Ideal.ofList_height_le_length rs (lt_of_le_of_lt (show Ideal.ofList rs ≤ maximalIdeal R from Ideal.span_le.mpr mem) IsPrime.ne_top'.lt_top).ne_top

lemma Ideal.ofList_height_eq_length_of_isWeaklyRegular (rs : List R) (reg : IsWeaklyRegular R rs)
    (h : Ideal.ofList rs ≠ ⊤) : (Ideal.ofList rs).height = rs.length := by
  apply le_antisymm (Ideal.ofList_height_le_length rs h)
  generalize len : rs.length = n
  induction n generalizing rs
  · simp
  · rename_i n hn
    simp only [Nat.cast_add, Nat.cast_one, height, le_iInf_iff]
    intro p hp
    let _ := hp.1.1
    have : Ideal.ofList (rs.take n) ≤ p :=
      le_trans (Ideal.span_mono (fun r hr ↦ List.mem_of_mem_take hr)) hp.1.2
    rcases Ideal.exists_minimalPrimes_le this with ⟨q, hq, lep⟩
    have len' : (List.take n rs).length = n := by simp [len]
    have reg' : IsWeaklyRegular R (List.take n rs) := by
      apply (isWeaklyRegular_iff R (List.take n rs)).mpr fun i hi ↦ ?_
      have : (rs.take n).take i  = rs.take i := by
        rw [len'] at hi
        simp [List.take_take, le_of_lt hi]
      rw [List.getElem_take, this]
      exact reg.1 i (lt_of_lt_of_le hi (rs.length_take_le' n))
    let _ := hq.1.1
    have le := le_trans (hn (rs.take n) reg' (ne_top_of_le_ne_top h (Ideal.span_mono
      (fun r hr ↦ List.mem_of_mem_take hr))) len') (Ideal.height_mono hq.1.2)
    rw [Ideal.height_eq_primeHeight] at le
    apply le_trans (add_le_add_left le 1) (Ideal.primeHeight_add_one_le_of_lt (lep.lt_of_ne _))
    by_contra eq
    have p_min : p ∈ (Module.annihilator R
      (R ⧸ Ideal.ofList (rs.take n) • (⊤ : Ideal R))).minimalPrimes := by
      simpa [← eq, Ideal.annihilator_quotient] using hq
    absurd IsSMulRegular.notMem_of_mem_minimalPrimes (reg.1 n (by simp [len])) p_min
    apply hp.1.2 (Ideal.subset_span _)
    simp

lemma Ideal.ofList_height_eq_length_of_isWeaklyRegular' [IsLocalRing R] (rs : List R)
    (reg : IsWeaklyRegular R rs) (mem : ∀ r ∈ rs, r ∈ maximalIdeal R) :
    (Ideal.ofList rs).height = rs.length :=
  Ideal.ofList_height_eq_length_of_isWeaklyRegular rs reg
    (lt_of_le_of_lt (show Ideal.ofList rs ≤ maximalIdeal R from Ideal.span_le.mpr mem) IsPrime.ne_top'.lt_top).ne_top

omit [IsNoetherianRing R] in
lemma IsLocalRing.height_eq_height_maximalIdeal_of_maximalIdeal_mem_minimalPrimes [IsLocalRing R]
    (I : Ideal R) (mem : maximalIdeal R ∈ I.minimalPrimes) :
    I.height = (maximalIdeal R).height := by
  have : I.minimalPrimes = {maximalIdeal R} := by
    ext J
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp [Minimal.eq_of_le mem.out ⟨h.1.1, h.1.2⟩ (IsLocalRing.le_maximalIdeal h.1.1.ne_top)]
    · simpa [Set.mem_singleton_iff.mp h] using mem
  rw [Ideal.height_eq_inf_minimalPrimes, this]  -- PORT
  simp

lemma maximalIdeal_mem_ofList_append_minimalPrimes_of_ofList_height_eq_length [IsLocalRing R]
    (rs : List R) (mem : ∀ r ∈ rs, r ∈ maximalIdeal R) (ht : (Ideal.ofList rs).height = rs.length) :
    ∃ rs' : List R, maximalIdeal R ∈ (Ideal.ofList (rs ++ rs')).minimalPrimes ∧
    rs.length + rs'.length = ringKrullDim R := by
  have ne : ringKrullDim R ≠ ⊥ ∧ ringKrullDim R ≠ ⊤ :=
    finiteRingKrullDim_iff_ne_bot_and_top.mp inferInstance
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim R = d := by
    have : (ringKrullDim R).unbot ne.1 ≠ ⊤ := by
      rw [ne_eq, ← WithBot.coe_inj]
      simpa using ne.2
    rcases ENat.ne_top_iff_exists.mp this with ⟨d, hd⟩
    use d
    rw [← WithBot.coe_inj, WithBot.coe_unbot] at hd
    exact hd.symm
  generalize len : d - rs.length = k
  induction k generalizing rs
  · have : Ideal.ofList rs ≤ maximalIdeal R := (span_le.mpr mem)
    have netop : Ideal.ofList rs ≠ ⊤ := (lt_of_le_of_lt this IsPrime.ne_top'.lt_top).ne_top
    have coe_eq : (d : WithBot ℕ∞) = (d : ℕ∞) := rfl
    have le : rs.length ≤ d := by  -- PORT: `coe_eq` loops in `simp` now
      have h := Ideal.height_le_ringKrullDim_of_ne_top netop
      rw [ht, hd] at h
      exact_mod_cast h
    rw [Nat.sub_eq_zero_iff_le] at len
    use []
    simp only [List.append_nil, le_antisymm le len, List.length_nil, CharP.cast_eq_zero, add_zero,
      hd, and_true]
    apply Ideal.mem_minimalPrimes_of_height_eq this
    rw [ht, le_antisymm le len, ← WithBot.coe_le_coe]
    rw [← coe_eq, ← hd]  -- PORT
    exact Ideal.height_le_ringKrullDim_of_ne_top IsPrime.ne_top'
  · rename_i k hk
    classical
    have : Ideal.ofList rs ≤ maximalIdeal R := (span_le.mpr mem)
    have netop : Ideal.ofList rs ≠ ⊤ := (lt_of_le_of_lt this IsPrime.ne_top'.lt_top).ne_top
    have coe_eq : (d : WithBot ℕ∞) = (d : ℕ∞) := rfl
    have le : rs.length ≤ d := by  -- PORT: `coe_eq` loops in `simp` now
      have h := Ideal.height_le_ringKrullDim_of_ne_top netop
      rw [ht, hd] at h
      exact_mod_cast h
    obtain ⟨x, hx, nmem⟩ : ∃ x ∈ maximalIdeal R, ∀ p ∈ (Ideal.ofList rs).minimalPrimes, x ∉ p := by
      have : ¬ (maximalIdeal R : Set R) ⊆ ⋃ p ∈ (Ideal.ofList rs).minimalPrimes, p := by
        by_contra subset
        rcases (Ideal.subset_union_prime_finite
          (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.ofList rs)) ⊤ ⊤
          (fun p mem _ _ ↦ mem.1.1)).mp subset with ⟨p, hp, le⟩
        let _ := hp.1.1
        have eq := Ideal.IsMaximal.eq_of_le inferInstance IsPrime.ne_top' le
        rw [← eq] at hp
        rw [IsLocalRing.height_eq_height_maximalIdeal_of_maximalIdeal_mem_minimalPrimes _ hp,
          ← WithBot.coe_inj, IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hd] at ht
        simp only [coe_eq, WithBot.coe_inj, Nat.cast_inj] at ht
        simp [ht] at len
      rcases Set.not_subset.mp this with ⟨x, hx1, hx2⟩
      simp at hx2
      use x
      tauto
    have mem' : ∀ r ∈ rs ++ [x], r ∈ maximalIdeal R := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      intro r hr
      rcases hr with mem_rs|eqx
      · exact mem r mem_rs
      · simpa [eqx] using hx
    have ht' : (ofList (rs ++ [x])).height = (rs ++ [x]).length := by
      apply le_antisymm (Ideal.ofList_height_le_length' _ mem')
      simp only [List.length_append, List.length_cons, List.length_nil, zero_add, Nat.cast_add,
        Nat.cast_one, height, ofList_append, ofList_cons, ofList_nil, bot_le, sup_of_le_left,
        le_iInf_iff]
      intro p hp
      let _ := hp.1.1
      rcases Ideal.exists_minimalPrimes_le (sup_le_iff.mp hp.1.2).1 with ⟨q, hq, qle⟩
      let _ := hq.1.1
      have lt : q < p := lt_of_le_of_ne qle (ne_of_mem_of_not_mem'
          ((sup_le_iff.mp hp.1.2).2 (mem_span_singleton_self x)) (nmem q hq)).symm
      apply le_trans _ (Ideal.primeHeight_add_one_le_of_lt lt)
      simpa only [← ht, ← height_eq_primeHeight] using add_le_add_left (Ideal.height_mono hq.1.2) 1
    have len' : d - (rs ++ [x]).length = k := by
      simp only [List.length_append, List.length_cons, List.length_nil, zero_add]
      omega
    rcases hk (rs ++ [x]) mem' ht' len' with ⟨rs', hrs', hlen⟩
    use x :: rs'
    rw [List.append_cons]
    refine ⟨hrs', ?_⟩
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, ← hlen, List.length_append,
      List.length_nil, zero_add]
    abel

lemma maximalIdeal_mem_minimalPrimes_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) (h : Function.Surjective f) {I : Ideal R}
    {J : Ideal S} (le : I ≤ J.comap f) (min : maximalIdeal R ∈ I.minimalPrimes) (ne : J ≠ ⊤) :
    maximalIdeal S ∈ J.minimalPrimes := by
  refine ⟨⟨Ideal.IsMaximal.isPrime' _, le_maximalIdeal ne⟩, fun q ⟨hq, Jle⟩ _ ↦ ?_⟩
  have eq_map : maximalIdeal S = Ideal.map f (maximalIdeal R) := by
    have := ((local_hom_TFAE f).out 1 5).mp (Function.Surjective.isLocalHom f h)
    rw [← Ideal.map_comap_of_surjective f h (maximalIdeal S), this]
  rw [eq_map, Ideal.map_le_iff_le_comap]
  exact min.2 ⟨q.comap_isPrime f, le_trans le (Ideal.comap_mono Jle)⟩
    (le_maximalIdeal_of_isPrime (q.comap f))

open Pointwise in
lemma isRegular_of_maximalIdeal_mem_ofList_minimalPrimes
    [IsCohenMacaulayLocalRing R] (rs : List R)
    (mem : maximalIdeal R ∈ (Ideal.ofList rs).minimalPrimes)
    (dim : rs.length = ringKrullDim R) : IsRegular R rs := by
  refine ⟨?_, by simpa using (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' mem.1.2).symm⟩
  generalize len : rs.length = n
  induction n generalizing R rs
  · simp [List.length_eq_zero_iff.mp len]
  · rename_i n hn _ _ _
    match rs with
    | [] => simp at len
    | x :: rs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      have xmem : x ∈ maximalIdeal R := mem.1.2 (Ideal.subset_span (by simp))
      let R' := R ⧸ x • (⊤ : Ideal R)
      have : Nontrivial R' :=
        Ideal.Quotient.nontrivial_iff.mpr (by simpa [← Submodule.ideal_span_singleton_smul])
      have : IsLocalHom (Ideal.Quotient.mk (x • (⊤ : Ideal R))) :=
        IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
      let _ : IsLocalRing R' := IsLocalRing.of_surjective _ Ideal.Quotient.mk_surjective
      have xreg : IsSMulRegular R x := by
        by_contra nreg
        have mem_ass : x ∈ {r : R | IsSMulRegular R r}ᶜ := nreg
        simp only [← biUnion_associatedPrimes_eq_compl_regular, Set.mem_iUnion, SetLike.mem_coe,
          exists_prop] at mem_ass
        rcases mem_ass with ⟨p, ass, xmem⟩
        let _ := (isCohenMacaulayLocalRing_iff R).mp (by assumption)
        have eq := ModuleCat.depth_eq_supportDim_of_cohenMacaulay (ModuleCat.of R R)
        rw [depth_eq_dim_quotient_associated_prime_of_isCohenMacaulay p (ModuleCat.of R R) ass,
          Module.supportDim_self_eq_ringKrullDim, WithBot.coe_unbot] at eq
        have : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top ass.1)
        have : IsLocalHom (Ideal.Quotient.mk p) :=
          IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
        let _ : IsLocalRing (R ⧸ p) :=
          IsLocalRing.of_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
        have mem_max : ∀ r ∈ rs'.map (algebraMap R (R ⧸ p)), r ∈ maximalIdeal (R ⧸ p) := by
          simp only [Ideal.Quotient.algebraMap_eq, List.mem_map,
            forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
          intro r hr
          exact map_nonunit (Ideal.Quotient.mk p) r (mem.1.2 (Ideal.subset_span (by simp [hr])))
        have netop : Ideal.ofList (rs'.map (algebraMap R (R ⧸ p))) ≠ ⊤ :=
          ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.span_le.mpr mem_max)
        have le : Ideal.ofList (x :: rs') ≤
          (Ideal.ofList (rs'.map (algebraMap R (R ⧸ p)))).comap (Ideal.Quotient.mk p) := by
          rw [Ideal.span_le]
          intro r hr
          rcases List.mem_cons.mp hr with eqx|mem_rs'
          · apply Ideal.ker_le_comap
            simpa [eqx] using xmem
          · apply Ideal.subset_span
            simp only [Ideal.Quotient.algebraMap_eq, List.mem_map, Set.mem_setOf_eq]
            use r
        have max_mem := maximalIdeal_mem_minimalPrimes_of_surjective (Ideal.Quotient.mk p)
          Ideal.Quotient.mk_surjective le mem netop
        have := Ideal.ofList_height_le_length' (rs'.map (algebraMap R (R ⧸ p))) mem_max
        have coe_eq : ((rs'.length + 1 : ℕ) : WithBot ℕ∞) = ((rs'.length + 1 : ℕ) : ℕ∞) := rfl
        rw [height_eq_height_maximalIdeal_of_maximalIdeal_mem_minimalPrimes _ max_mem,
          ← WithBot.coe_le_coe, List.length_map, maximalIdeal_height_eq_ringKrullDim,
          ← eq, ← dim, List.length_cons, coe_eq, WithBot.coe_le_coe, ENat.coe_le_coe] at this
        simp at this
      simp only [isWeaklyRegular_cons_iff, xreg, true_and]
      have min : maximalIdeal R' ∈ (Ideal.ofList (rs'.map (algebraMap R R'))).minimalPrimes := by
        have le : Ideal.ofList (x :: rs') ≤
          (Ideal.ofList (rs'.map (algebraMap R R'))).comap (algebraMap R R') := by
          rw [Ideal.span_le]
          intro r hr
          rcases List.mem_cons.mp hr with eqx|mem_rs'
          · apply Ideal.ker_le_comap
            simpa [R', eqx, ← Submodule.ideal_span_singleton_smul x] using
              Ideal.mem_span_singleton_self x
          · apply Ideal.subset_span
            simp only [List.mem_map, Set.mem_setOf_eq]
            use r
        apply maximalIdeal_mem_minimalPrimes_of_surjective (algebraMap R R')
          Ideal.Quotient.mk_surjective le mem
        have mem_max : ∀ r ∈ rs'.map (algebraMap R R'), r ∈ maximalIdeal R' := by
          intro r hr  -- PORT: `algebraMap R R'` vs `Ideal.Quotient.mk` no longer unify in `simpa`
          rcases List.mem_map.mp hr with ⟨r', hr', rfl⟩
          exact map_nonunit (Ideal.Quotient.mk (x • (⊤ : Ideal R))) r'
            (mem.1.2 (Ideal.subset_span (by simp [hr'])))
        exact ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.span_le.mpr mem_max)
      let _ := (quotient_regular_smul_top_isCohenMacaulay_iff_isCohenMacaulay R x xreg xmem).mp
          (by assumption)
      rw [← RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff R' R' rs']
      apply hn (rs'.map (algebraMap R R')) min _ (by simpa using len)
      have : ringKrullDim (QuotSMulTop x R) + 1 = ringKrullDim R := by
        rw [← Module.supportDim_quotient_eq_ringKrullDim, ← Module.supportDim_self_eq_ringKrullDim]
        exact Module.supportDim_quotSMulTop_succ_eq_supportDim xreg xmem
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, ← this] at dim
      simpa [List.length_map] using (ENat.WithBot.add_natCast_cancel (c := 1)).mp dim

lemma isRegular_of_ofList_height_eq_length_of_isCohenMacaulayLocalRing [IsCohenMacaulayLocalRing R]
    (rs : List R) (mem : ∀ r ∈ rs, r ∈ maximalIdeal R) (ht : (Ideal.ofList rs).height = rs.length) :
    IsRegular R rs := by
  refine ⟨⟨fun i hi ↦ ?_⟩, ?_⟩
  · rcases maximalIdeal_mem_ofList_append_minimalPrimes_of_ofList_height_eq_length rs mem ht with
      ⟨rs', min, len⟩
    rw [← Nat.cast_add, ← List.length_append] at len
    have := (isRegular_of_maximalIdeal_mem_ofList_minimalPrimes _ min len).1.1 i
      (lt_of_lt_of_eq (Nat.lt_add_right rs'.length hi) List.length_append.symm)
    rw [List.take_append_of_le_length (le_of_lt hi)] at this
    simpa [List.getElem_append_left' hi rs'] using this
  · simpa using (show (⊤ : Ideal R) ≠ Ideal.ofList rs from  -- PORT
      (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (show Ideal.ofList rs ≤ maximalIdeal R from Ideal.span_le.mpr mem)).symm)

lemma Ideal.depth_le_height [IsLocalRing R] (I : Ideal R) (netop : I ≠ ⊤) :
    I.depth (ModuleCat.of R R) ≤ I.height := by
  simp only [IsLocalRing.ideal_depth_eq_sSup_length_regular I netop (ModuleCat.of R R), exists_prop,
    sSup_le_iff, Set.mem_setOf_eq, forall_exists_index, and_imp]
  intro n rs reg mem len
  rw [← len, ← ofList_height_eq_length_of_isWeaklyRegular' rs reg.1
    (fun r hr ↦ le_maximalIdeal netop (mem r hr))]
  exact Ideal.height_mono (span_le.mpr mem)

lemma Ideal.exist_regular_sequence_length_eq_height [IsCohenMacaulayLocalRing R]
    (I : Ideal R) (netop : I ≠ ⊤) :
    ∃ rs : List R, IsRegular R rs ∧ (∀ r ∈ rs, r ∈ I) ∧ rs.length = I.height := by
  rcases Ideal.exists_spanRank_eq_and_height_eq I netop with ⟨J, le, rank, ht⟩
  simp only [Submodule.fg_iff_spanRank_eq_spanFinrank.mpr
      ((isNoetherianRing_iff_ideal_fg R).mp (by assumption) J), Cardinal.nat_eq_ofENat] at rank
  obtain ⟨⟨s, span⟩, hs⟩ : ∃ s : { s : Finset R // Submodule.span R s = J}, s.1.card =
    Submodule.spanFinrank J := by
    have : {x | ∃ s : { s : Finset R // Submodule.span R s = J}, s.1.card = x}.Nonempty := by
      rcases (isNoetherianRing_iff_ideal_fg R).mp (by assumption) J with ⟨s, hs⟩
      use s.card, ⟨s, hs⟩
    simpa only [Submodule.spanFinrank_eq_iInf J, iInf, Set.range, Set.mem_ofPred_eq] using Nat.sInf_mem this
  simp only [← hs] at rank
  use s.toList
  simp only [Finset.mem_toList, Finset.length_toList, rank, and_true]
  refine ⟨?_, fun r hr ↦ le (le_of_eq span (Submodule.subset_span hr))⟩
  exact isRegular_of_ofList_height_eq_length_of_isCohenMacaulayLocalRing s.toList (fun r hr ↦
    le_maximalIdeal netop (le (le_of_eq span (Submodule.subset_span (Finset.mem_toList.mp hr)))))
    (by simp [Ideal.ofList, span, ← Ideal.submodule_span_eq, rank, ht])

lemma Ideal.depth_eq_height [IsCohenMacaulayLocalRing R] (I : Ideal R) (netop : I ≠ ⊤) :
    I.depth (ModuleCat.of R R) = I.height := by
  apply le_antisymm (I.depth_le_height netop)
  rw [IsLocalRing.ideal_depth_eq_sSup_length_regular I netop]
  apply le_sSup
  rcases Ideal.exist_regular_sequence_length_eq_height I netop with ⟨rs, reg, mem, len⟩
  use rs

omit [IsNoetherianRing R] in
lemma Ideal.primeHeight_eq_ringKrullDim_localization (p : Ideal R) [p.IsPrime]
    (R' : Type*) [CommRing R'] [Algebra R R'] [IsLocalization.AtPrime R' p] :
    p.primeHeight = ringKrullDim R' := by
  simp [Ideal.primeHeight, ringKrullDim, Order.krullDim_eq_of_orderIso
    (IsLocalization.AtPrime.primeSpectrumOrderIso R' p), ← Order.height_eq_krullDim_Iic]

lemma Ideal.primeHeight_add_ringKrullDim_quotient_eq_ringKrullDim [IsCohenMacaulayLocalRing R]
    (p : Ideal R) [p.IsPrime] : p.primeHeight + ringKrullDim (R ⧸ p) = ringKrullDim R := by
  rcases Ideal.exist_regular_sequence_length_eq_height p IsPrime.ne_top' with ⟨rs, reg, mem, len⟩
  have mem' := (fun r hr ↦ le_maximalIdeal_of_isPrime p (mem r hr))
  have CM := (quotient_regular_isCohenMacaulay_iff_isCohenMacaulay (ModuleCat.of R R) rs reg).mp
    ((isCohenMacaulayLocalRing_iff R).mp (by assumption))
  have ht_eq := Ideal.ofList_height_eq_length_of_isWeaklyRegular' rs reg.1 mem'
  rw [← Ideal.height_eq_primeHeight, ← len]
  rw [(isCohenMacaulayLocalRing_def R).mp (by assumption),
    ← depth_quotient_regular_sequence_add_length_eq_depth (ModuleCat.of R R) rs reg]
  have ass : p ∈ associatedPrimes R (R ⧸ ofList rs • (⊤ : Ideal R)) := by
    apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
    simp only [smul_eq_mul, annihilator_quotient, mul_top]
    apply Ideal.mem_minimalPrimes_of_height_eq
    · exact (span_le.mpr mem)
    · simp [← len, ← ht_eq]
  let _ : Nontrivial (R ⧸ ofList rs • (⊤ : Ideal R)) := IsRegular.quot_ofList_smul_nontrivial reg ⊤
  rw [depth_eq_dim_quotient_associated_prime_of_isCohenMacaulay p
    (ModuleCat.of R (R ⧸ ofList rs • (⊤ : Ideal R))) ass]
  simp [add_comm]

omit [IsNoetherianRing R] in
lemma ringKrullDim_quotient_eq_iSup_quotient_minimalPrimes (I : Ideal R) :
    ringKrullDim (R ⧸ I) = ⨆ p ∈ I.minimalPrimes, ringKrullDim (R ⧸ p) := by
  apply le_antisymm
  · simp only [ringKrullDim_quotient, Order.krullDim, iSup_le_iff]
    intro sp
    let _ := sp.head.1.2
    rcases Ideal.exists_minimalPrimes_le ((PrimeSpectrum.mem_zeroLocus _ _).mp sp.head.2) with
      ⟨p, min, le⟩
    apply le_trans _ (le_biSup _ min)
    let sp' : LTSeries (PrimeSpectrum.zeroLocus (p : Set R)) := {
      length := sp.length
      toFun i := ⟨(sp.toFun i).1, le_trans le (Subtype.coe_le_coe.mpr (LTSeries.head_le sp i))⟩
      step i := sp.step i }
    convert le_iSup _ sp'
    rfl
  · simp only [iSup_le_iff]
    intro p hp
    exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hp.1.2)

lemma Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim [IsCohenMacaulayLocalRing R]
    (I : Ideal R) (netop : I ≠ ⊤) : I.height + ringKrullDim (R ⧸ I) = ringKrullDim R := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr netop
  rw [Ideal.height_eq_inf_minimalPrimes, ringKrullDim_quotient_eq_iSup_quotient_minimalPrimes,
    iSup_subtype', iInf_subtype']  -- PORT
  let min := (Subtype (Membership.mem I.minimalPrimes))
  have fin : Finite min := finite_minimalPrimes_of_isNoetherianRing R I
  have non : Nonempty min :=  Ideal.nonempty_minimalPrimes netop
  apply le_antisymm
  · let f : min → WithBot ℕ∞ := fun x ↦ ringKrullDim (R ⧸ x.1)
    rcases exists_eq_ciSup_of_finite (f := f) with ⟨p, hp⟩
    let _ := p.2.1.1
    rw [← hp, ← Ideal.primeHeight_add_ringKrullDim_quotient_eq_ringKrullDim p.1,
      ← Ideal.height_eq_primeHeight]  -- PORT
    apply add_le_add_left (WithBot.coe_le_coe.mpr (iInf_le_iff.mpr fun b a ↦ a p))
  · let g : min → ℕ∞ := fun x ↦ x.1.height  -- PORT
    rcases exists_eq_ciInf_of_finite (f := g) with ⟨p, hp⟩
    let _ := p.2.1.1
    rw [← hp, show g p = p.1.primeHeight from p.1.height_eq_primeHeight,
      ← Ideal.primeHeight_add_ringKrullDim_quotient_eq_ringKrullDim p.1]
    apply add_le_add_right (le_iSup_iff.mpr fun b a ↦ a p)

end

end
