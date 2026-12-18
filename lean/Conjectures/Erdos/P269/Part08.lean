import Conjectures.Erdos.P269.Part07
noncomputable section
/- Inlined local module continuation. -/
section
/- Public source module StrongSix.CM.Unmixed -/
section
/-
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
-- Ported from Guan–Hu, github.com/Thmoas-Guan/mathlib4_fork (branch ABS-Criterion-Project-new,
-- commit 0ff6e01f, Apache-2.0; arXiv:2510.24818). Changes: module format only, plus fixes marked `PORT`.


/-!

# A Noetherian Ring is CM iff the Unmixed Theorem holds

-/

universe u

variable {R : Type u} [CommRing R]

open RingTheory.Sequence IsLocalRing Module.associatedPrimes

/-- An ideal `I` is unmixed if every associated prime of `I` has height equal to `I.height`. -/
class Ideal.IsUnmixed (I : Ideal R) : Prop where
  height_eq : ∀ {p : Ideal R}, p ∈ associatedPrimes R (R ⧸ I) → p.height = I.height

lemma associatedPrimes_eq_minimalPrimes_of_isUnmixed [IsNoetherianRing R] {I : Ideal R}
    (unmix : I.IsUnmixed) : associatedPrimes R (R ⧸ I) = I.minimalPrimes := by
  apply le_antisymm
  · intro p hp
    have := IsAssociatedPrime.isPrime hp
    apply Ideal.mem_minimalPrimes_of_height_eq _ (le_of_eq (unmix.1 hp))
    rw [← Ideal.annihilator_quotient (I := I), ← Submodule.annihilator_top]
    exact IsAssociatedPrime.annihilator_le hp
  · convert minimalPrimes_annihilator_subset_associatedPrimes R (R ⧸ I)
    exact Ideal.annihilator_quotient.symm

lemma Ideal.ofList_isUnmixed_of_associatedPrimes_eq_minimalPrimes [IsNoetherianRing R] (l : List R)
    (h : (Ideal.ofList l).height = l.length)
    (ass : associatedPrimes R (R ⧸ Ideal.ofList l) ⊆ (Ideal.ofList l).minimalPrimes) :
    (Ideal.ofList l).IsUnmixed := by
  refine ⟨fun {p} hp ↦ le_antisymm ?_ (Ideal.height_mono (ass hp).1.2)⟩
  let _ := hp.1
  rw [h, Ideal.height_le_iff_exists_minimalPrimes]
  use Ideal.ofList l
  have fg : (ofList l).FG := by
    classical
    simp only [ofList, ← List.coe_toFinset]
    use l.toFinset
  refine ⟨ass hp, ?_⟩
  simpa [Submodule.fg_iff_spanRank_eq_spanFinrank.mpr fg] using Ideal.ofList_spanFinrank_le_length l

variable [IsNoetherianRing R]

lemma isCohenMacaulayRing_of_unmixed
    (unmix : ∀ (l : List R), (Ideal.ofList l).height = l.length → (Ideal.ofList l).IsUnmixed) :
    IsCohenMacaulayRing R := by
  apply (isCohenMacaulayRing_def R).mpr (fun p hp ↦ (isCohenMacaulayLocalRing_def _).mpr ?_)
  have netop : p.height ≠ ⊤ := by
    have := p.finiteHeight_of_isNoetherianRing.1
    have := Ideal.IsPrime.ne_top hp
    tauto
  have {i : ℕ} : i ≤ p.height → ∃ rs : List R, (∀ r ∈ rs, r ∈ p) ∧ IsWeaklyRegular R rs ∧
    rs.length = i := by
    induction i
    · intro _
      use []
      simp
    · rename_i i hi
      intro le
      have lt : i < p.height := lt_of_lt_of_le (ENat.coe_lt_coe.mpr (lt_add_one i)) le
      rcases hi (le_of_lt lt) with ⟨rs, mem, reg, len⟩
      have netop : Ideal.ofList rs ≠ ⊤ := ne_top_of_le_ne_top (Ideal.IsPrime.ne_top hp)
        (Ideal.span_le.mpr mem)
      have ht := (Ideal.ofList_height_eq_length_of_isWeaklyRegular rs reg netop)
      let _ := Ideal.Quotient.nontrivial_iff.mpr netop
      obtain ⟨r, rmem, hr⟩ : ∃ r ∈ p, IsSMulRegular (R ⧸ Ideal.ofList rs) r := by
        by_contra! h
        obtain ⟨q, qass, le⟩ : ∃ q ∈ associatedPrimes R (R ⧸ Ideal.ofList rs), p ≤ q := by
          rcases associatedPrimes.nonempty R (R ⧸ Ideal.ofList rs) with ⟨Ia, hIa⟩
          apply (Ideal.subset_union_prime_finite (associatedPrimes.finite R _) Ia Ia _).mp
          · rw [biUnion_associatedPrimes_eq_compl_regular R (R ⧸ Ideal.ofList rs)]
            exact fun r hr ↦ h r hr
          · exact fun I hin _ _ ↦ IsAssociatedPrime.isPrime hin
        have := Ideal.height_mono le
        rw [(unmix rs ht).1 qass, ht, len] at this
        exact this.not_gt lt
      use rs.concat r
      simp only [List.concat_eq_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.length_append, len, List.length_cons, List.length_nil, zero_add, and_true]
      refine ⟨fun s ↦ or_imp.mpr ⟨fun h ↦ mem s h, fun eq ↦ by simpa [eq]⟩, ⟨fun i hi ↦ ?_⟩⟩
      simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
        Nat.lt_succ_iff] at hi
      rw [List.take_append_of_le_length hi]
      rcases lt_or_eq_of_le hi with lt|eq
      · simpa [← List.getElem_append_left' lt [r]] using reg.1 i lt
      · rw [List.getElem_concat_length eq, Ideal.smul_eq_mul, Ideal.mul_top,
          List.take_of_length_le (ge_of_eq eq)]
        exact hr
  apply le_antisymm _ (depth_le_ringKrullDim _)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, IsLocalRing.depth_eq_sSup_length_regular,
    WithBot.coe_le_coe]
  apply le_sSup
  rcases this p.height.coe_toNat_le_self with ⟨rs, mem, reg, len⟩
  use List.map (algebraMap R (Localization.AtPrime p)) rs
  simp only [List.length_map, len, ENat.coe_toNat_eq_self, ne_eq, netop, not_false_eq_true,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, exists_prop, and_true]
  have : ∀ a ∈ rs, (algebraMap R (Localization.AtPrime p)) a ∈
    IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
    intro a ha
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p a).mpr (mem a ha)
  refine ⟨⟨IsWeaklyRegular.of_flat reg, ?_⟩, this⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top, ne_comm]
  apply ne_top_of_le_ne_top (b := maximalIdeal (Localization.AtPrime p)) Ideal.IsPrime.ne_top'
  apply Ideal.span_le.mpr  -- PORT
  intro b hb
  rcases List.mem_map.mp hb with ⟨a, mem, rfl⟩
  exact this a mem

omit [IsNoetherianRing R] in
lemma IsLocalization.height_le_height_map (S : Submonoid R) {A : Type*} [CommRing A] [Algebra R A]
    [IsLocalization S A] (J : Ideal R) : J.height ≤ (Ideal.map (algebraMap R A) J).height := by
  rw [Ideal.height_eq_inf_minimalPrimes (Ideal.map (algebraMap R A) J)]  -- PORT
  apply le_iInf_iff.mpr (fun p ↦ (le_iInf_iff.mpr fun hp ↦ ?_))
  let _ := hp.1.1
  rw [← IsLocalization.height_under S p]
  exact Ideal.height_mono (Ideal.le_comap_of_map_le hp.1.2)

theorem isCohenMacaulayRing_iff_unmixed : IsCohenMacaulayRing R ↔
    ∀ (l : List R), (Ideal.ofList l).height = l.length → (Ideal.ofList l).IsUnmixed := by
  refine ⟨fun ⟨cm⟩ l ht ↦ ⟨fun {p} hp ↦ ?_⟩, fun h ↦ isCohenMacaulayRing_of_unmixed h⟩
  have netop : Ideal.ofList l ≠ ⊤ := by
    by_contra eq
    simp [eq] at ht
  let _ := hp.1
  have le : Ideal.ofList l ≤ p := by
    convert IsAssociatedPrime.annihilator_le hp
    rw [Submodule.annihilator_top, Ideal.annihilator_quotient]
  have ht_eq : (maximalIdeal (Localization.AtPrime p)).height = p.height := by
    rw [← IsLocalization.height_under p.primeCompl, Localization.AtPrime.under_maximalIdeal]
  have mem : ∀ r ∈ List.map (algebraMap R (Localization.AtPrime p)) l,
    r ∈ maximalIdeal (Localization.AtPrime p) := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p]
    intro a ha
    apply le (Ideal.subset_span ha)
  have ht_eq_len : (Ideal.ofList (l.map (algebraMap R (Localization.AtPrime p)))).height =
    (List.map (⇑(algebraMap R (Localization.AtPrime p))) l).length := by
    apply le_antisymm (Ideal.ofList_height_le_length' _ mem)
    simpa only [List.length_map, ← ht, ← Ideal.map_ofList]
      using IsLocalization.height_le_height_map p.primeCompl _
  let _ := cm p hp.1
  have reg :=
    isRegular_of_ofList_height_eq_length_of_isCohenMacaulayLocalRing _ mem ht_eq_len
  have CM := (quotient_regular_isCohenMacaulay_iff_isCohenMacaulay
    (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p))
    (l.map (algebraMap R (Localization.AtPrime p))) reg).mp
    ((isCohenMacaulayLocalRing_iff _).mp (cm p hp.1))
  let _ := IsRegular.quot_ofList_smul_nontrivial reg ⊤
  let S := ((Localization.AtPrime p) ⧸ Ideal.ofList
    (l.map (algebraMap R (Localization.AtPrime p))) • (⊤ : Ideal (Localization.AtPrime p)))
  have ann : Module.annihilator (Localization.AtPrime p) S =
    Ideal.ofList (l.map (algebraMap R (Localization.AtPrime p))) := by
    simp [S, Ideal.annihilator_quotient]
  have eqmin : associatedPrimes (Localization.AtPrime p) S =
    (Module.annihilator (Localization.AtPrime p) S).minimalPrimes :=
    associated_prime_eq_minimalPrimes_isCohenMacaulay (ModuleCat.of (Localization.AtPrime p) S)
  have : maximalIdeal (Localization.AtPrime p) ∈ associatedPrimes (Localization.AtPrime p) S := by
    have := mem_associatedPrimes_atPrime_of_mem_associatedPrimes hp
    -- PORT: rewriting the ideal inside the quotient type hits a motive error; transport instead
    have hI : Ideal.ofList (l.map (algebraMap R (Localization.AtPrime p))) •
        (⊤ : Ideal (Localization.AtPrime p)) =
        Ideal.map (algebraMap R (Localization.AtPrime p)) (Ideal.ofList l) := by
      rw [smul_eq_mul, Ideal.mul_top, Ideal.map_ofList]
    show _ ∈ associatedPrimes (Localization.AtPrime p) (Localization.AtPrime p ⧸ _)
    rw [LinearEquiv.AssociatedPrimes.eq (Submodule.quotEquivOfEq _ _ hI)]
    convert this using 2
    rw [← Ideal.localized'_eq_map (Localization.AtPrime p) p.primeCompl]
    let f := Submodule.toLocalizedQuotient' (Localization.AtPrime p) p.primeCompl
      (Algebra.linearMap R (Localization.AtPrime p)) (Ideal.ofList l)
    exact LinearEquiv.AssociatedPrimes.eq (IsLocalizedModule.mapEquiv p.primeCompl f
      (LocalizedModule.mkLinearMap p.primeCompl (R ⧸ Ideal.ofList l)) (Localization.AtPrime p)
      (LinearEquiv.refl R _))
  rw [eqmin, ann] at this
  simp [← ht_eq, ← height_eq_height_maximalIdeal_of_maximalIdeal_mem_minimalPrimes _ this, ht,
    ht_eq_len]

end


/- Public source module StrongSix.CM.Polynomial -/
section
/-
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan, Yongle Hu
-/
-- Ported from Guan–Hu, github.com/Thmoas-Guan/mathlib4_fork (branch ABS-Criterion-Project-new,
-- commit 0ff6e01f, Apache-2.0; arXiv:2510.24818). Changes: module format only, plus fixes marked `PORT`.


/-!

# Polynomial Ring Over CM ring is CM

-/

universe u

variable (R : Type u) [CommRing R]

section Polynomial

open RingTheory.Sequence IsLocalRing Polynomial Ideal

lemma Polynomial.exist_monic_mem {F : Type u} [Field F] {I : Ideal F[X]} (ne : I ≠ ⊥) :
    ∃ f ∈ I, f.Monic := by
  obtain ⟨g, gmem, gne⟩ : ∃ g ∈ I, g ≠ 0 := by
    by_contra!
    exact ne ((Submodule.eq_bot_iff I).mpr this)
  use C g.leadingCoeff⁻¹ * g
  refine ⟨mul_mem_left I (C g.leadingCoeff⁻¹) gmem, ?_⟩
  simpa [Monic] using inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr gne)

lemma Polynomial.localization_at_comap_maximal_isCM_isCM [IsNoetherianRing R]
    [IsCohenMacaulayLocalRing R] (p : Ideal R[X]) [p.IsPrime] (max : p.comap C = maximalIdeal R) :
    IsCohenMacaulayLocalRing (Localization.AtPrime p) := by
  apply isCohenMacaulayLocalRing_of_ringKrullDim_le_depth
  let q := (maximalIdeal R).map C
  have qle : q ≤ p := by simpa [q, ← max] using map_comap_le
  have ker : RingHom.ker (Polynomial.mapRingHom (IsLocalRing.residue R)) = q := by
    rw [Polynomial.ker_mapRingHom, IsLocalRing.ker_residue]  -- PORT
  have cm := (isCohenMacaulayLocalRing_def R).mp ‹_›
  have ne := (depth_ne_top (ModuleCat.of R R)).lt_top
  rw [depth_eq_sSup_length_regular] at cm ne ⊢
  rcases @ENat.sSup_mem_of_nonempty_of_lt_top _ (by
    use 0, []
    simpa using IsRegular.nil _ _ ) ne with ⟨rs, reg, mem, len⟩
  rw [← len] at cm
  simp only [← maximalIdeal_height_eq_ringKrullDim, WithBot.coe_inj] at cm
  have mem' : ∀ a ∈ (rs.map (algebraMap R (Localization.AtPrime p))),
    a ∈ maximalIdeal (Localization.AtPrime p) := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro r hr
    rw [IsScalarTower.algebraMap_eq R R[X], RingHom.comp_apply]
    apply Ideal.mem_comap.mp
    rw [show comap (algebraMap R[X] (Localization.AtPrime p)) (maximalIdeal (Localization.AtPrime p))
        = p from IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime p) p,  -- PORT
      ← Ideal.mem_comap, Polynomial.algebraMap_eq, max]
    exact mem r hr
  let _ : Module.Free R R[X] := inferInstance  -- PORT
  let _ : Module.Flat R (Localization.AtPrime p) := Module.Flat.trans R R[X] _
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, WithBot.coe_le_coe]
  by_cases eq0 : p.map (Polynomial.mapRingHom (IsLocalRing.residue R)) = ⊥
  · have reg : IsRegular (Localization.AtPrime p)
      (rs.map (algebraMap R (Localization.AtPrime p))) := by
      refine ⟨IsWeaklyRegular.of_flat reg.1, ?_⟩
      simp only [smul_eq_mul, mul_top]
      apply (ne_top_of_le_ne_top (b := maximalIdeal _) IsPrime.ne_top' _).symm
      exact Ideal.span_le.mpr fun a ha => mem' a ha  -- PORT
    have eq : p = q := le_antisymm (by simpa [← ker, ← Ideal.map_eq_bot_iff_le_ker]) qle
    have ht1 : p.height ≤ (maximalIdeal R).height := by
      simpa [eq] using le_of_eq (height_map_maximalIdeal R)
    apply le_trans ht1 (le_sSup _)
    use (rs.map (algebraMap R (Localization.AtPrime p))), reg
    simpa [cm] using mem'
  · rcases exist_monic_mem eq0 with ⟨g, gmem, mong⟩
    have : g ∈ lifts (IsLocalRing.residue R) := map_surjective _ IsLocalRing.residue_surjective _
    rcases Polynomial.lifts_and_natDegree_eq_and_monic this mong with ⟨f, hf, deg, monf⟩
    have fmem : f ∈ p := by
      simp only [← hf, ← coe_mapRingHom, ← mem_comap] at gmem
      rw [comap_map_of_surjective' _ (map_surjective _ IsLocalRing.residue_surjective),
        sup_of_le_left (by simpa [ker_mapRingHom, ker_residue] using qle)] at gmem
      exact gmem
    have reg'' : IsWeaklyRegular R[X] (rs.map (algebraMap R R[X])) := IsWeaklyRegular.of_flat reg.1
    have reg' : IsWeaklyRegular R[X] ((rs.map (algebraMap R R[X])) ++ [f]) := by
      refine ⟨fun i hi ↦ ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
        Nat.lt_succ_iff] at hi
      rw [List.take_append_of_le_length hi]
      rcases lt_or_eq_of_le hi with lt|eq
      · simpa only [← List.getElem_append_left' lt [f]] using reg''.1 i lt
      · rw [List.getElem_concat_length eq, List.take_of_length_le (ge_of_eq eq), smul_eq_mul,
          mul_top, ← map_ofList, algebraMap_eq]
        let _ : Algebra R[X] (R ⧸ ofList rs)[X] := RingHom.toAlgebra
          (Polynomial.mapRingHom (Ideal.Quotient.mk _))
        apply (Equiv.isSMulRegular_congr (r := f) (s := f)
          (e := (Ideal.polynomialQuotientEquivQuotientPolynomial (ofList rs)).toEquiv)
          (fun x ↦ by  -- PORT: the `smul` is no longer `Algebra.smul_def`-syntactic
            simp [Algebra.smul_def]
            -- (`simp` closes the goal under `lake build` but not under `lake env lean`)
            all_goals
              induction (ofList rs).polynomialQuotientEquivQuotientPolynomial x using
                Submodule.Quotient.induction_on with
              | H z => rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Ideal.Quotient.mk_eq_mk,
                  Ideal.Quotient.mk_eq_mk, map_mul])).mp
        apply IsSMulRegular.of_right_eq_zero_of_smul
        simpa [Algebra.smul_def, algebraMap_def, Quotient.algebraMap_eq, coe_mapRingHom]
          using (mem_nonZeroDivisors_iff.mp
            (monf.map (Ideal.Quotient.mk (ofList rs))).mem_nonZeroDivisors).1
    have mem'' : ∀ r ∈ (((rs.map (algebraMap R R[X])) ++ [f]).map
      (algebraMap R[X] (Localization.AtPrime p))), r ∈ maximalIdeal (Localization.AtPrime p) := by
      intro r hr
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.mem_append,
        List.mem_map, Function.comp_apply, List.mem_cons, List.not_mem_nil, or_false,
        ← RingHom.comp_apply, ← IsScalarTower.algebraMap_eq] at hr
      rcases hr with isrs|isf
      · exact mem' _ (List.mem_map.mpr isrs)
      · simpa only [isf, IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p]
    have reg : IsRegular (Localization.AtPrime p)
      (((rs.map (algebraMap R R[X])) ++ [f]).map (algebraMap R[X] (Localization.AtPrime p))) := by
      refine ⟨IsWeaklyRegular.of_flat reg', ?_⟩
      simp only [smul_eq_mul, mul_top]
      apply (ne_top_of_le_ne_top (b := maximalIdeal _) IsPrime.ne_top' _).symm
      exact Ideal.span_le.mpr fun a ha => mem'' a ha  -- PORT
    have ht2 : p.height ≤ (maximalIdeal R).height + 1 := height_of_comap_eq_maximalIdeal R p max
    apply le_trans ht2 (le_sSup _)
    use ((rs.map (algebraMap R R[X])) ++ [f]).map (algebraMap R[X] (Localization.AtPrime p)), reg
    simpa [cm] using mem''

theorem Polynomial.isCM_of_isCM [IsNoetherianRing R] [IsCohenMacaulayRing R] :
    IsCohenMacaulayRing R[X] := by
  apply (isCohenMacaulayRing_def _).mpr (fun p hp ↦ ?_)
  let q := p.comap C
  let S := (Localization.AtPrime q)[X]
  let pc := Submonoid.map Polynomial.C.toMonoidHom q.primeCompl
  let _ : Algebra R[X] S := algebra R (Localization.AtPrime q)
  have _ : IsLocalization pc S := {
    map_units x := by
      rcases x.2 with ⟨y, mem, eq⟩
      apply IsUnit.of_mul_eq_one (C (Localization.mk 1 ⟨y, mem⟩))
      simp [← eq, S, ← map_mul, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
    surj z := by
      induction z using Polynomial.induction_on'
      · rename_i f g hf hg
        rcases hf with ⟨⟨x1, y1⟩, h1⟩
        rcases hg with ⟨⟨x2, y2⟩, h2⟩
        use (x2 * y1.1 + x1 * y2.1, y1 * y2)
        simp only [Submonoid.coe_mul, map_mul, add_mul, map_add]
        nth_rw 4 [mul_comm]
        simp [← mul_assoc, h1, h2, add_comm]
      · rename_i n a
        rcases Localization.mkHom_surjective a with ⟨⟨x, y⟩, h⟩
        have : y.1 ∉ q := y.2
        use ((monomial n) x, ⟨C y.1, by simpa [pc]⟩)
        simp only [← h, Localization.mkHom_apply, algebraMap_def, coe_mapRingHom, map_C, ←
          Localization.mk_one_eq_algebraMap, monomial_mul_C, map_monomial, S, Localization.mk_mul]
        congr 1
        apply Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
        simp [mul_comm]
    exists_of_eq {x y} eq := by
      have eq' (n : ℕ) : (algebraMap R (Localization.AtPrime q)) (x.coeff n) =
        (algebraMap R (Localization.AtPrime q)) (y.coeff n) := by
        simp only [algebraMap_def, coe_mapRingHom, S] at eq
        rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, eq]
        --simp `failed to synthesize FaithfulSMul R (Localization.AtPrime q)`
      let g : ℕ → q.primeCompl := fun n ↦ Classical.choose (IsLocalization.exists_of_eq (eq' n))
      have g_spec (n : ℕ) := Classical.choose_spec
        (IsLocalization.exists_of_eq (M := q.primeCompl) (eq' n))
      let s := ∏ n ∈ x.support ∪ y.support, g n  -- PORT
      have : s.1 ∉ q := s.2
      use ⟨C s.1, by simpa [pc]⟩
      ext n
      simp only [coeff_C_mul, s]
      by_cases mem : n ∈ x.support ∪ y.support
      · rcases Finset.dvd_prod_of_mem g mem with ⟨t, ht⟩
        simp only [ht, Submonoid.coe_mul, mul_comm _ t.1, mul_assoc]
        rw [g_spec n]
      · simp only [Finset.mem_union, Polynomial.mem_support_iff, ne_eq, not_or, not_not] at mem
        simp [mem] }
  let pS := p.map (algebraMap R[X] S)
  have disj : Disjoint (pc : Set R[X]) (p : Set R[X]) := by  -- PORT
    rw [Set.disjoint_left]
    rintro a ⟨b, hb, rfl⟩ hap
    exact hb hap
  have : pS.IsPrime :=  IsLocalization.isPrime_of_isPrime_disjoint pc _ _ ‹_› disj
  have : IsLocalization.AtPrime (Localization.AtPrime pS) p := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization pc
      (Localization.AtPrime pS) pS
    exact (IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj).symm
  let _ := (isCohenMacaulayRing_def R).mp ‹_› q (comap_isPrime C p)
  have : comap C pS = maximalIdeal (Localization.AtPrime q) := by
    apply Function.LeftInverse.injective (IsLocalization.map_under q.primeCompl (Localization.AtPrime q))
    rw [IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime q) q, Ideal.under_def]
    simp only [comap_comap, S, pS]
    rw [← Polynomial.algebraMap_eq (R := Localization.AtPrime q),
      ← IsScalarTower.algebraMap_eq R (Localization.AtPrime q) (Localization.AtPrime q)[X],
      IsScalarTower.algebraMap_eq R R[X] (Localization.AtPrime q)[X], ← comap_comap,
      show comap (algebraMap R[X] S) (Ideal.map (algebraMap R[X] S) p) = p from
        IsLocalization.under_map_of_isPrime_disjoint pc S ‹_› disj] <;> rfl
  let _ := localization_at_comap_maximal_isCM_isCM (Localization.AtPrime q) pS this
  exact isCohenMacaulayLocalRing_of_ringEquiv (R := Localization.AtPrime pS)  -- PORT
    (IsLocalization.algEquiv p.primeCompl
    (Localization.AtPrime pS) (Localization.AtPrime p)).toRingEquiv

theorem MvPolynomial.isCM_of_isCM [IsNoetherianRing R] [IsCohenMacaulayRing R] (n : ℕ) :
    IsCohenMacaulayRing (MvPolynomial (Fin n) R) := by
  induction n
  · exact isCohenMacaulayRing_of_ringEquiv (isEmptyRingEquiv R (Fin 0)).symm
  · rename_i n ih
    let _ := Polynomial.isCM_of_isCM (MvPolynomial (Fin n) R)
    exact isCohenMacaulayRing_of_ringEquiv (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm

end Polynomial

end


/- Public source module StrongSix.CM.Unmixedness -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Macaulay's unmixedness theorem for polynomial rings over a field

This is the one deep input to Roy's proof of the multiplicity estimate (DALAG Ch. 8, Lemma 8.5 and
Thm 8.4). It is assembled from the ported Guan–Hu Cohen–Macaulay library (`StrongSix/CM/*`):
* a field is a Cohen–Macaulay ring (its Krull dimension is `0`);
* `MvPolynomial.isCM_of_isCM`: polynomial rings over a CM ring are CM;
* `isCohenMacaulayRing_iff_unmixed`: in a CM ring, an ideal generated by `r` elements of height `r` is
  unmixed.
-/

open IsLocalRing

/-- A field is a Cohen–Macaulay local ring. -/
theorem isCohenMacaulayLocalRing_of_field (K : Type*) [Field K] : IsCohenMacaulayLocalRing K :=
  isCohenMacaulayLocalRing_of_ringKrullDim_le_depth K (by
    rw [ringKrullDim_eq_zero_of_field]
    exact WithBot.coe_le_coe.mpr bot_le)

/-- A field is a Cohen–Macaulay ring. -/
theorem isCohenMacaulayRing_of_field (K : Type*) [Field K] : IsCohenMacaulayRing K := by
  letI := isCohenMacaulayLocalRing_of_field K
  exact IsCohenMacaulayRing.of_isCohenMacaulayLocalRing K

/-- **Macaulay's unmixedness theorem** for `K[X₁, …, Xₙ]`: if the ideal generated by a list of `r`
polynomials has height `r`, then every associated prime of it has height `r`. -/
theorem MvPolynomial.ofList_isUnmixed (K : Type*) [Field K] (n : ℕ)
    (l : List (MvPolynomial (Fin n) K)) (h : (Ideal.ofList l).height = l.length) :
    (Ideal.ofList l).IsUnmixed := by
  letI := isCohenMacaulayRing_of_field K
  exact (isCohenMacaulayRing_iff_unmixed.mp (MvPolynomial.isCM_of_isCM K n)) l h

end


/- Public source module StrongSix.M2.Bridge -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Hilbert dimension versus height, upper bound

In `A = K[σ]` (a Cohen–Macaulay ring), every proper ideal `L` contains a sequence
`f₁, …, f_h`, `h = ht L`, such that each `f_{j+1}` is a non-zero-divisor modulo `(f₁, …, f_j)` and
`(f₁, …, f_j)` has height `j`. This uses Macaulay's unmixedness theorem and prime avoidance. Each
`f_j` strictly lowers the Hilbert dimension (`hdim_section_lt`), so

  `hdim L + ht L ≤ hdim (0) ≤ card σ`   (`hdim_add_height_le`).
-/

open MvPolynomial Module Submodule

namespace StrongSix.M2

variable {σ : Type*} [Fintype σ] [DecidableEq σ] (K : Type*) [Field K]



theorem isCohenMacaulayRing_mvPolynomial : IsCohenMacaulayRing (MvPolynomial σ K) := by
  letI := isCohenMacaulayRing_of_field K
  letI := MvPolynomial.isCM_of_isCM K (Fintype.card σ)
  exact isCohenMacaulayRing_of_ringEquiv
    (MvPolynomial.renameEquiv K (Fintype.equivFin σ)).symm.toRingEquiv

theorem ofList_isUnmixed {l : List (MvPolynomial σ K)} (h : (Ideal.ofList l).height = l.length) :
    (Ideal.ofList l).IsUnmixed :=
  (isCohenMacaulayRing_iff_unmixed.mp (isCohenMacaulayRing_mvPolynomial (σ := σ) K)) l h

variable {K}

/-- An element outside every associated prime of `I` is a non-zero-divisor modulo `I`. -/
theorem nzd_of_not_mem_ass {I : Ideal (MvPolynomial σ K)} {f : (MvPolynomial σ K)}
    (hf : ∀ q ∈ associatedPrimes (MvPolynomial σ K) ((MvPolynomial σ K) ⧸ I), f ∉ q) : ∀ Q, f * Q ∈ I → Q ∈ I := by
  intro Q hQ
  by_contra hQI
  have hmem : f ∈ ⋃ p ∈ associatedPrimes (MvPolynomial σ K) ((MvPolynomial σ K) ⧸ I), (p : Set (MvPolynomial σ K)) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    refine ⟨Ideal.Quotient.mk I Q, fun h => hQI (Ideal.Quotient.eq_zero_iff_mem.mp h), ?_⟩
    change Ideal.Quotient.mk I (f * Q) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hQ
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hmem
  obtain ⟨q, hq, hfq⟩ := hmem
  exact hf q hq hfq

/-- **Prime avoidance** for the associated primes of `I`. -/
theorem exists_avoid {I L : Ideal (MvPolynomial σ K)} (h : ∀ q ∈ associatedPrimes (MvPolynomial σ K) ((MvPolynomial σ K) ⧸ I), ¬ L ≤ q) :
    ∃ f ∈ L, ∀ q ∈ associatedPrimes (MvPolynomial σ K) ((MvPolynomial σ K) ⧸ I), f ∉ q := by
  by_contra hcon
  push Not at hcon
  have hsub : (L : Set (MvPolynomial σ K)) ⊆ ⋃ q ∈ associatedPrimes (MvPolynomial σ K) ((MvPolynomial σ K) ⧸ I), ((id q : Ideal (MvPolynomial σ K)) : Set (MvPolynomial σ K)) := by
    intro f hf
    obtain ⟨q, hq, hfq⟩ := hcon f hf
    exact Set.mem_iUnion₂.mpr ⟨q, hq, hfq⟩
  obtain ⟨q, hq, hLq⟩ := (Ideal.subset_union_prime_finite (f := id)
    (associatedPrimes.finite (MvPolynomial σ K) ((MvPolynomial σ K) ⧸ I)) ⊥ ⊥
    (fun q hq _ _ => (AssociatedPrimes.mem_iff.mp hq).isPrime)).mp hsub
  exact h q hq hLq

/-- Adding an element outside every minimal prime raises the height of a complete intersection by
one. -/
theorem height_append {rs : List (MvPolynomial σ K)} (ht : (Ideal.ofList rs).height = rs.length) {f : (MvPolynomial σ K)}
    (hf : ∀ q ∈ (Ideal.ofList rs).minimalPrimes, f ∉ q) (hne : Ideal.ofList (rs ++ [f]) ≠ ⊤) :
    (Ideal.ofList (rs ++ [f])).height = (rs ++ [f]).length := by
  apply le_antisymm (Ideal.ofList_height_le_length _ hne)
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun p hp => ?_
  have : p.IsPrime := hp.1.1
  have hIp : Ideal.ofList rs ≤ p :=
    le_trans (by rw [Ideal.ofList_append]; exact le_sup_left) hp.1.2
  have hfmem : f ∈ Ideal.ofList (rs ++ [f]) := by
    rw [Ideal.ofList_append, Ideal.ofList_singleton]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)
  have hfp : f ∈ p := hp.1.2 hfmem
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hIp
  have : q.IsPrime := hq.1.1
  have hlt : q < p := lt_of_le_of_ne hqp fun h => hf q hq (h ▸ hfp)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h2 : (Ideal.ofList rs).height ≤ q.height := Ideal.height_mono hq.1.2
  rw [ht] at h2
  simp only [List.length_append, List.length_cons, List.length_nil, zero_add, Nat.cast_add,
    Nat.cast_one]
  calc (rs.length : ℕ∞) + 1 ≤ q.height + 1 := by gcongr
    _ ≤ p.height := h1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (β : σ → ι) (D : ι → ℕ)

/-- **Regular chains inside `L`.** -/
theorem exists_regular_chain (hD : ∀ i, 1 ≤ D i) {L : Ideal (MvPolynomial σ K)} (hL : L ≠ ⊤) :
    ∀ j : ℕ, (j : ℕ∞) ≤ L.height → ∃ rs : List (MvPolynomial σ K), (∀ r ∈ rs, r ∈ L) ∧ rs.length = j ∧
      (Ideal.ofList rs).height = j ∧
      (hdata β D K (Ideal.ofList rs)).1 + j ≤ (hdata β D K (⊥ : Ideal (MvPolynomial σ K))).1 := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨[], by simp, rfl, ?_, by simp⟩
    refine le_antisymm ?_ bot_le
    simpa using Ideal.ofList_height_le_length ([] : List (MvPolynomial σ K)) (by simp)
  | succ j ih =>
    intro hj
    obtain ⟨rs, hrsL, hlen, hht, hdim⟩ := ih (le_trans (by exact_mod_cast Nat.le_succ j) hj)
    set I := Ideal.ofList rs
    have hIL : I ≤ L := Ideal.span_le.mpr fun r hr => hrsL r hr
    have hunmix := ofList_isUnmixed K (l := rs) (by rw [hht, hlen])
    have hht' : (Ideal.ofList rs).height = rs.length := by rw [hht, hlen]
    have hass : ∀ q ∈ associatedPrimes (MvPolynomial σ K) ((MvPolynomial σ K) ⧸ I), ¬ L ≤ q := by
      intro q hq hLq
      have h1 : q.height = I.height := hunmix.height_eq hq
      have h2 := Ideal.height_mono hLq
      rw [h1, hht] at h2
      have := hj.trans h2
      norm_cast at this
      omega
    obtain ⟨f, hfL, hfass⟩ := exists_avoid hass
    have hnzd := nzd_of_not_mem_ass hfass
    have hmin : ∀ q ∈ I.minimalPrimes, f ∉ q := fun q hq => by
      rw [← associatedPrimes_eq_minimalPrimes_of_isUnmixed hunmix] at hq
      exact hfass q hq
    have hsubL : Ideal.ofList (rs ++ [f]) ≤ L := by
      rw [Ideal.ofList_append, Ideal.ofList_singleton]
      exact sup_le hIL (Ideal.span_le.mpr (by simpa using hfL))
    have hne : Ideal.ofList (rs ++ [f]) ≠ ⊤ := ne_top_of_le_ne_top hL hsubL
    refine ⟨rs ++ [f], fun r hr => ?_, by simp [hlen], ?_, ?_⟩
    · rcases List.mem_append.mp hr with h | h
      · exact hrsL r h
      · rw [List.mem_singleton.mp h]; exact hfL
    · rw [height_append hht' hmin hne]; simp [hlen]
    · have hlt := hdim_section_lt β D K hD (J := I) (P := f) hnzd
        (by rw [Ideal.ofList_append, Ideal.ofList_singleton]) hne
      omega

/-- **Upper bound:** `hdim L + ht L ≤ card σ`. -/
theorem hdim_add_height_le (hD : ∀ i, 1 ≤ D i) {L : Ideal (MvPolynomial σ K)} (hL : L ≠ ⊤) :
    ((hdata β D K L).1 : ℕ∞) + L.height ≤ Fintype.card σ := by
  have hfin : L.height ≠ ⊤ := Ideal.height_ne_top hL
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp hfin
  obtain ⟨rs, hrsL, hlen, hht, hdim⟩ := exists_regular_chain β D hD hL j (le_of_eq hj)
  have hIL : Ideal.ofList rs ≤ L := Ideal.span_le.mpr fun r hr => hrsL r hr
  have hcmp := hdata_le_of_le β D K hIL hL
  have hbot := hdim_bot_le β D K (σ := σ)
  rw [← hj]
  have : (hdata β D K L).1 + j ≤ Fintype.card σ := by
    rcases hcmp with h | ⟨h, -⟩ <;> omega
  exact_mod_cast this

end StrongSix.M2

end


/- Public source module StrongSix.M2.BridgeLow -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Hilbert dimension versus height, lower bound and the bridge

* `height_isMaximal`: every maximal ideal of `K[σ]` has height `card σ`. The proof is by induction on
  the number of variables, using `Polynomial.height_eq_height_add_one` and the Jacobson property.
* `card_le_hdim_add_height`: for a prime `p`, `card σ ≤ hdim p + ht p`. In the Cohen–Macaulay local ring
  `A_m` (`m ⊇ p` maximal), `ht p + dim (A_m / p A_m) = dim A_m = card σ`. Every chain of primes of
  `A_m / p A_m` gives a strictly decreasing sequence of Hilbert dimensions below `hdim p`.
* **`hdim_add_height_eq`**: for every proper ideal `L`, `hdim L + ht L = card σ`.
-/

open MvPolynomial Module Submodule IsLocalRing

namespace StrongSix.M2

/-- Maximal ideals of `K[X₁, …, Xₙ]` have height `n`. -/
theorem height_isMaximal_fin (K : Type*) [Field K] :
    ∀ (n : ℕ) (m : Ideal (MvPolynomial (Fin n) K)), m.IsMaximal → m.height = n
  | 0, m, hm => by
    apply le_antisymm _ bot_le
    have h1 := Ideal.height_le_ringKrullDim_of_ne_top hm.ne_top
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      at h1
    simpa using h1
  | n + 1, m, hm => by
    let e := (MvPolynomial.finSuccEquiv K n).toRingEquiv
    let M := m.map e
    have hM : M.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := M.comap (Polynomial.C : MvPolynomial (Fin n) K →+* Polynomial (MvPolynomial (Fin n) K))
    have hp : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing (P := M)
    haveI : M.LiesOver p := ⟨rfl⟩
    rw [← RingEquiv.height_map e m, Polynomial.height_eq_height_add_one p M,
      height_isMaximal_fin K n p hp]
    push_cast
    rfl

/-- Maximal ideals of `K[σ]` have height `card σ`. -/
theorem height_isMaximal {σ : Type*} [Fintype σ] (K : Type*) [Field K]
    (m : Ideal (MvPolynomial σ K)) [hm : m.IsMaximal] : m.height = Fintype.card σ := by
  let e := (renameEquiv K (Fintype.equivFin σ)).toRingEquiv
  rw [← RingEquiv.height_map e m]
  exact height_isMaximal_fin K _ _ (Ideal.map_isMaximal_of_equiv e)

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (β : σ → ι) (D : ι → ℕ)



/-- **Lower bound** for primes. -/
theorem card_le_hdim_add_height (hD : ∀ i, 1 ≤ D i) (p : Ideal (MvPolynomial σ K)) [hp : p.IsPrime] :
    (Fintype.card σ : ℕ∞) ≤ (hdata β D K p).1 + p.height := by
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
  let Rm := Localization.AtPrime m
  haveI : IsCohenMacaulayLocalRing Rm :=
    (isCohenMacaulayRing_def (MvPolynomial σ K)).mp
      (isCohenMacaulayRing_mvPolynomial (σ := σ) K) m hm.isPrime
  have disj : Disjoint (m.primeCompl : Set (MvPolynomial σ K)) (p : Set (MvPolynomial σ K)) :=
    Set.disjoint_left.mpr fun a ha hap => ha (hpm hap)
  let P := p.map (algebraMap (MvPolynomial σ K) Rm)
  haveI : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl Rm p hp disj
  have hform := Ideal.primeHeight_add_ringKrullDim_quotient_eq_ringKrullDim P
  rw [← Ideal.height_eq_primeHeight, IsLocalization.height_map_of_disjoint m.primeCompl p disj,
    IsLocalization.AtPrime.ringKrullDim_eq_height m Rm, height_isMaximal K m] at hform
  -- `dim (A_m / P) ≤ hdim p`
  let φ : (MvPolynomial σ K) →+* Rm ⧸ P := (Ideal.Quotient.mk P).comp (algebraMap (MvPolynomial σ K) Rm)
  have hφinj : ∀ Q : Ideal (Rm ⧸ P), Ideal.map φ (Ideal.comap φ Q) = Q := by
    intro Q
    have h1 : Ideal.comap φ Q = (Ideal.comap (Ideal.Quotient.mk P) Q).under (MvPolynomial σ K) :=
      by rw [Ideal.under_def, Ideal.comap_comap]
    rw [h1, ← Ideal.map_map, IsLocalization.map_under m.primeCompl Rm,
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have hple : ∀ Q : Ideal (Rm ⧸ P), p ≤ Ideal.comap φ Q := by
    intro Q x hx
    have : algebraMap (MvPolynomial σ K) Rm x ∈ P := Ideal.mem_map_of_mem _ hx
    simp only [Ideal.mem_comap, φ, RingHom.coe_comp, Function.comp_apply]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr this]
    exact Q.zero_mem
  let g : PrimeSpectrum (Rm ⧸ P) → ℕ := fun Q => (hdata β D K (Ideal.comap φ Q.asIdeal)).1
  have hg : StrictAnti g := by
    intro Q Q' hlt
    have hle : Ideal.comap φ Q.asIdeal ≤ Ideal.comap φ Q'.asIdeal := Ideal.comap_mono hlt.le
    have hne : Ideal.comap φ Q.asIdeal ≠ Ideal.comap φ Q'.asIdeal := fun h => by
      apply hlt.ne
      ext1
      rw [← hφinj Q.asIdeal, ← hφinj Q'.asIdeal, h]
    haveI : (Ideal.comap φ Q.asIdeal).IsPrime := Ideal.comap_isPrime φ Q.asIdeal
    exact hdim_lt_of_lt β D K hD (Ideal.comap_isPrime φ Q'.asIdeal).ne_top (lt_of_le_of_ne hle hne)
  have hgle : ∀ Q, g Q ≤ (hdata β D K p).1 := by
    intro Q
    rcases hdata_le_of_le β D K (hple Q.asIdeal) (Ideal.comap_isPrime φ Q.asIdeal).ne_top with
      h | ⟨h, -⟩ <;> simp only [g] <;> omega
  have hdimle : ringKrullDim (Rm ⧸ P) ≤ ((hdata β D K p).1 : ℕ∞) := by
    unfold ringKrullDim Order.krullDim
    refine iSup_le fun s => ?_
    have key : ∀ i : ℕ, ∀ hi : i < s.length + 1, g (s ⟨i, hi⟩) + i ≤ g (s 0) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 : g (s ⟨i + 1, hi⟩) < g (s ⟨i, by omega⟩) :=
          hg (s.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))
        omega
    have h1 := key s.length (Nat.lt_succ_self _)
    have h3 := hgle (s 0)
    have : s.length ≤ (hdata β D K p).1 := by omega
    exact_mod_cast this
  -- combine
  have key : ((Fintype.card σ : ℕ∞) : WithBot ℕ∞) ≤
      ((p.height + (hdata β D K p).1 : ℕ∞) : WithBot ℕ∞) := by
    rw [← hform, WithBot.coe_add]
    gcongr
  rw [add_comm]
  exact_mod_cast key

/-- **The bridge:** `hdim L + ht L = card σ` for every proper ideal `L`. -/
theorem hdim_add_height_eq (hD : ∀ i, 1 ≤ D i) {L : Ideal (MvPolynomial σ K)} (hL : L ≠ ⊤) :
    ((hdata β D K L).1 : ℕ∞) + L.height = Fintype.card σ := by
  apply le_antisymm (hdim_add_height_le β D hD hL)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hL)
  obtain ⟨p, hp, hLp, hpn⟩ := Ideal.exists_isPrime_height_eq hn.symm
  have h1 := card_le_hdim_add_height β D hD p
  have h2 : (hdata β D K p).1 ≤ (hdata β D K L).1 := by
    rcases hdata_le_of_le β D K hLp hp.ne_top with h | ⟨h, -⟩ <;> omega
  rw [hpn] at h1
  rw [← hn]
  calc (Fintype.card σ : ℕ∞) ≤ (hdata β D K p).1 + n := h1
    _ ≤ (hdata β D K L).1 + n := by gcongr

end StrongSix.M2

end


/- Public source module StrongSix.M2.DimsData -/
section
open MvPolynomial Module Submodule StrongSix.Thm1
namespace StrongSix.M2
variable {K : Type*} [Field K] [CharZero K] {d0 d1 : ℕ}

/-- `I_G ⊆ I(G)`. -/
theorem IG_le_vanish : (IG : Ideal (MvPolynomial (V3 d0 d1) K)) ≤ vanish Set.univ := by
  rw [IG, Ideal.ofList, Ideal.span_le]
  intro P hP g _
  simp only [lG, List.mem_ofFn, Set.mem_setOf_eq] at hP
  obtain ⟨j, rfl⟩ := hP
  simp [pt]

theorem prodSet_top_bot :
    prodSet (⊤ : Submodule K (Fin d0 → K)) (lsat (⊥ : Submodule ℚ (Fin d1 → ℚ))) = Set.univ := by
  ext g
  simp only [prodSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  refine ⟨Submodule.mem_top, fun l hl => ?_⟩
  have : (fun j => (l j : ℚ)) = 0 := hl
  have hl0 : l = 0 := by funext j; have := congrFun this j; simpa using this
  simp [hl0, chr]

/-- **Dimension and degree of `I_G`.** -/
theorem hdata_IG {D0 D1 : ℕ} (hD0 : 1 ≤ D0) (hD1 : 1 ≤ D1) :
    IG (K := K) (d0 := d0) (d1 := d1) ≠ ⊤ ∧
    (hdata blk ![D0, D1] K (IG (K := K) (d0 := d0) (d1 := d1))).1 = d0 + d1 ∧
    (hdata blk ![D0, D1] K (IG (K := K) (d0 := d0) (d1 := d1))).2 ≤
      ((d0 + d1).factorial * D0 ^ d0 * (2 * D1) ^ d1 : ℕ) := by
  have hGne : vanish (Set.univ : Set (GPt K d0 d1)) ≠ ⊤ :=
    one_notMem_vanish ⟨GPt.zero, Set.mem_univ _⟩
  have hne : IG (K := K) (d0 := d0) (d1 := d1) ≠ ⊤ := ne_top_of_le_ne_top hGne IG_le_vanish
  refine ⟨hne, ?_⟩
  have hspec := hdata_spec blk ![D0, D1] K hne
  -- lower bound on the dimension, from `I(G)`
  have hG := hdata_prodSet (K := K) (⊤ : Submodule K (Fin d0 → K)) (⊥ : Submodule ℚ (Fin d1 → ℚ))
    hD0 hD1
  rw [prodSet_top_bot, finrank_top, finrank_bot, Module.finrank_fin_fun, Nat.sub_zero] at hG
  have hlow := hdata_le_of_le blk ![D0, D1] K IG_le_vanish hGne
  -- upper bound
  have h2D1 : 1 ≤ 2 * D1 := by omega
  obtain ⟨hdeg, hlc⟩ := linProd_data hD0 h2D1 d0 d1
  have hg := hasData_poly (linProd_ne_zero hD0 h2D1 d0 d1)
  rw [hdeg, hlc] at hg
  have hcmp := hspec.compare hg (Filter.Eventually.of_forall fun t => by
      rw [linProd_eval]
      have := hfun_IG_le (K := K) (d0 := d0) (d1 := d1) D0 D1 t
      have e : (t * D0 + 1) ^ d0 * (2 * (t * D1) + 1) ^ d1 =
          (D0 * t + 1) ^ d0 * (2 * D1 * t + 1) ^ d1 := by ring
      rw [e] at this
      exact_mod_cast this)
    (Filter.Eventually.of_forall fun _ => by positivity)
  rcases hcmp with hlt | ⟨heq, hle⟩
  · omega
  · refine ⟨heq, ?_⟩
    push_cast
    calc (hdata blk ![D0, D1] K IG).2 ≤ (D0 : ℤ) ^ d0 * (2 * D1 : ℕ) ^ d1 * (d0 + d1).factorial := hle
      _ = _ := by push_cast; ring

/-- **`I_G` is a complete intersection**: its height is `d₁`. -/
theorem height_IG : (IG (K := K) (d0 := d0) (d1 := d1)).height = d1 := by
  obtain ⟨hne, hdim, -⟩ := hdata_IG (K := K) (d0 := d0) (d1 := d1) (le_refl 1) (le_refl 1)
  have hb := hdim_add_height_eq blk ![1, 1] (K := K) (σ := V3 d0 d1)
    (fun i => by fin_cases i <;> simp) hne
  rw [hdim] at hb
  have hcard : Fintype.card (V3 d0 d1) = d0 + d1 + d1 := by simp [V3]; ring
  rw [hcard] at hb
  have hfin := Ideal.height_ne_top hne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hn] at hb ⊢
  have : (d0 + d1 : ℕ) + n = d0 + d1 + d1 := by exact_mod_cast hb
  norm_cast
  omega

end StrongSix.M2

end


/- Public source module StrongSix.M2.Index -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The connected component of `V × T_Λ` has finite index

* `qspan Λ`: the `ℚ`-span of a lattice `Λ ⊆ ℤ^{d₁}`. `G⁰ = V × T_{lsat (qspan Λ)}` is the connected
  component of `G′ = V × T_Λ`, and it is contained in `G′` (`prodSet_sat_subset`).
* `exists_nsmul_mem`: every element of `lsat (qspan Λ)` has a positive multiple in `Λ`.
* **`finite_cosets`**: `G′` is covered by finitely many cosets `a·G⁰` with `a ∈ G′`. Generators of
  `lsat (qspan Λ)` have a common multiple `N` landing in `Λ`, so the characters take values in the finite
  set of `N`-th roots of unity.
-/

open MvPolynomial Module Submodule StrongSix.Thm1

namespace StrongSix.M2

variable {K : Type*} [Field K] [CharZero K] {d0 d1 : ℕ}

/-- The `ℚ`-span of a lattice. -/
def qspan (Λ : AddSubgroup (Fin d1 → ℤ)) : Submodule ℚ (Fin d1 → ℚ) :=
  Submodule.span ℚ ((fun m : Fin d1 → ℤ => fun j => (m j : ℚ)) '' (Λ : Set (Fin d1 → ℤ)))

theorem le_lsat_qspan (Λ : AddSubgroup (Fin d1 → ℤ)) : Λ ≤ lsat (qspan Λ) :=
  fun l hl => Submodule.subset_span ⟨l, hl, rfl⟩

theorem prodSet_antitone (V : Submodule K (Fin d0 → K)) {Λ Λ' : AddSubgroup (Fin d1 → ℤ)}
    (h : Λ ≤ Λ') : prodSet V Λ' ⊆ prodSet V Λ :=
  fun g hg => ⟨hg.1, fun l hl => hg.2 l (h hl)⟩

theorem prodSet_sat_subset (V : Submodule K (Fin d0 → K)) (Λ : AddSubgroup (Fin d1 → ℤ)) :
    prodSet V (lsat (qspan Λ)) ⊆ prodSet V Λ := prodSet_antitone V (le_lsat_qspan Λ)

theorem chr_zsmul (y : Fin d1 → Kˣ) (c : ℤ) (l : Fin d1 → ℤ) : chr y (c • l) = chr y l ^ c := by
  simp only [chr, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_comm, zpow_mul]

theorem chr_inv (y : Fin d1 → Kˣ) (l : Fin d1 → ℤ) : chr y⁻¹ l = (chr y l)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← chr_mul, inv_mul_cancel]
  simp [chr]

theorem exists_nsmul_mem {Λ : AddSubgroup (Fin d1 → ℤ)} {l : Fin d1 → ℤ}
    (hl : l ∈ lsat (qspan Λ)) : ∃ N : ℕ, 0 < N ∧ (N : ℤ) • l ∈ Λ := by
  classical
  have hl' : (fun j => (l j : ℚ)) ∈ Submodule.span ℚ
      ((fun m : Fin d1 → ℤ => fun j => (m j : ℚ)) '' (Λ : Set (Fin d1 → ℤ))) := hl
  rw [Finsupp.mem_span_image_iff_linearCombination] at hl'
  obtain ⟨f, hfs, hf⟩ := hl'
  let N : ℕ := ∏ μ ∈ f.support, (f μ).den
  have hden : ∀ μ, (f μ).den ∣ N ∨ μ ∉ f.support := fun μ => by
    by_cases h : μ ∈ f.support
    · exact Or.inl (Finset.dvd_prod_of_mem _ h)
    · exact Or.inr h
  refine ⟨N, Finset.prod_pos fun μ _ => (f μ).den_pos, ?_⟩
  let c : (Fin d1 → ℤ) → ℤ := fun μ => (f μ).num * ((N / (f μ).den : ℕ) : ℤ)
  have hc : ∀ μ ∈ f.support, (c μ : ℚ) = N * f μ := by
    intro μ hμ
    have hd : (f μ).den ∣ N := Finset.dvd_prod_of_mem _ hμ
    simp only [c, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div hd (by exact_mod_cast (f μ).den_nz)]
    nth_rewrite 3 [← Rat.num_div_den (f μ)]
    field_simp
  have heq : (N : ℤ) • l = ∑ μ ∈ f.support, c μ • μ := by
    funext j
    have := congrFun hf j
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at this
    apply Int.cast_injective (α := ℚ)
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Finset.sum_apply,
      Int.cast_sum]
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [hc μ hμ]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact AddSubgroup.sum_mem _ fun μ hμ =>
    AddSubgroup.zsmul_mem _ ((Finsupp.mem_supported ℚ f).mp hfs hμ) _

/-- **`G′` is a finite union of cosets of its connected component.** -/
theorem finite_cosets (V : Submodule K (Fin d0 → K)) (Λ : AddSubgroup (Fin d1 → ℤ)) :
    ∃ R : Finset (GPt K d0 d1), (∀ a ∈ R, a ∈ prodSet V Λ) ∧
      prodSet V Λ ⊆ ⋃ a ∈ R, gtransl a (prodSet V (lsat (qspan Λ))) := by
  classical
  -- generators of the saturated lattice
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (lsat (qspan Λ)).toIntSubmodule)
  have hsmem : ∀ μ ∈ s, μ ∈ lsat (qspan Λ) := fun μ hμ => by
    have : μ ∈ (lsat (qspan Λ)).toIntSubmodule := hs ▸ Submodule.subset_span hμ
    exact this
  choose! Nμ hNpos hNmem using fun μ hμ => exists_nsmul_mem (hsmem μ hμ)
  let N : ℕ := ∏ μ ∈ s, Nμ μ
  have hNpos' : 0 < N := Finset.prod_pos fun μ hμ => hNpos μ hμ
  -- the characters on generators are `N`-th roots of unity
  have hroot : ∀ g ∈ prodSet V Λ, ∀ μ ∈ s, chr g.2 μ ^ N = 1 := by
    intro g hg μ hμ
    have hdvd : Nμ μ ∣ N := Finset.dvd_prod_of_mem _ hμ
    obtain ⟨k, hk⟩ := hdvd
    rw [← zpow_natCast, ← chr_zsmul, hk, Nat.cast_mul, mul_comm, mul_smul]
    exact hg.2 _ (AddSubgroup.zsmul_mem _ (hNmem μ hμ) _)
  let ψ : GPt K d0 d1 → (s → K) := fun g μ => chr g.2 μ.1
  have hfin : (ψ '' prodSet V Λ).Finite := by
    apply Set.Finite.subset (Set.Finite.pi (t := fun _ : s => ((Polynomial.nthRootsFinset N (1 : K)) : Set K))
      fun _ => Finset.finite_toSet _)
    rintro _ ⟨g, hg, rfl⟩ μ _
    simp only [Finset.mem_coe, Polynomial.mem_nthRootsFinset hNpos', ψ]
    exact hroot g hg μ.1 μ.2
  have hrep : ∀ v ∈ ψ '' prodSet V Λ, ∃ a ∈ prodSet V Λ, ψ a = v := fun v hv => hv
  choose! rep hrepG hrepψ using hrep
  refine ⟨hfin.toFinset.image rep, fun a ha => ?_, fun g hg => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    exact hrepG v ((Set.Finite.mem_toFinset _).mp hv)
  · have hv : ψ g ∈ ψ '' prodSet V Λ := ⟨g, hg, rfl⟩
    set a := rep (ψ g)
    have ha : a ∈ prodSet V Λ := hrepG _ hv
    have haψ : ψ a = ψ g := hrepψ _ hv
    simp only [Set.mem_iUnion]
    refine ⟨a, Finset.mem_image.mpr ⟨ψ g, (Set.Finite.mem_toFinset _).mpr hv, rfl⟩,
      gmul (ginv a) g, ⟨?_, ?_⟩, ?_⟩
    · simp only [gmul, ginv]
      exact V.add_mem (V.neg_mem ha.1) hg.1
    · intro l hl
      have hl' : l ∈ (lsat (qspan Λ)).toIntSubmodule := hl
      rw [← hs] at hl'
      clear hl
      simp only [gmul, ginv]
      induction hl' using Submodule.span_induction with
      | mem x hx =>
        rw [chr_mul, chr_inv]
        have := congrFun haψ ⟨x, hx⟩
        simp only [ψ] at this
        rw [this, inv_mul_cancel₀ (chr_ne_zero _ _)]
      | zero => simp [chr]
      | add x y _ _ hx hy => rw [chr_add, hx, hy, one_mul]
      | smul c x _ hx => rw [chr_zsmul, hx, one_zpow]
    · rw [← gmul_assoc, gmul_ginv', gzero_gmul]

end StrongSix.M2

end


/- Public source module StrongSix.M2.Deriv -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Invariant derivations on `B = K[X, Y, Z]` (Roy §8.3.2)

For `w = (ξ, η) ∈ K^{d₀} × K^{d₁}`:

  `D_w = Σ ξ_k ∂/∂X_k + Σ η_j (Y_j ∂/∂Y_j − Z_j ∂/∂Z_j)`.

* `Dw_X`, `Dw_Y`, `Dw_Z`: the values on the variables.
* `Dw_comm`: the `D_w` commute. Their commutator is a derivation vanishing on the variables.
* `Dw_mem_FLE`: `D_w` preserves block degrees.
* `Dw_transl`: `D_w` commutes with translations.
* `Dw_IG`: `D_w` maps `I_G` into itself.
* `Dw_liftP`: on `K[X, Y]`, `D_w` is `StrongSix.Thm1.invDer w`.
-/

open MvPolynomial Module Submodule StrongSix.Thm1

namespace StrongSix.M2

variable {K : Type*} [Field K] [CharZero K] {d0 d1 : ℕ}



/-- The invariant derivation `D_w`. -/
noncomputable def Dw (w : LieG K d0 d1) : Derivation K (MvPolynomial (V3 d0 d1) K) (MvPolynomial (V3 d0 d1) K) :=
  ∑ k, w.1 k • pderiv (Sum.inl k) +
    ∑ j, w.2 j • ((X (Sum.inr (Sum.inl j)) : (MvPolynomial (V3 d0 d1) K)) • pderiv (Sum.inr (Sum.inl j)) -
      (X (Sum.inr (Sum.inr j)) : (MvPolynomial (V3 d0 d1) K)) • pderiv (Sum.inr (Sum.inr j)))

theorem Dw_apply (w : LieG K d0 d1) (P : (MvPolynomial (V3 d0 d1) K)) :
    Dw w P = ∑ k, w.1 k • pderiv (Sum.inl k) P +
      ∑ j, w.2 j • (X (Sum.inr (Sum.inl j)) * pderiv (Sum.inr (Sum.inl j)) P -
        X (Sum.inr (Sum.inr j)) * pderiv (Sum.inr (Sum.inr j)) P) := by
  simp [Dw, Derivation.coe_add, Derivation.coe_sub, Finset.sum_apply]

theorem Dw_X (w : LieG K d0 d1) (k : Fin d0) : Dw w (X (Sum.inl k)) = C (w.1 k) := by
  classical
  rw [Dw_apply]
  simp only [pderiv_X, Pi.single_apply, Sum.inl.injEq]
  simp [Finset.sum_ite_eq', smul_eq_C_mul]

theorem Dw_Y (w : LieG K d0 d1) (j : Fin d1) :
    Dw w (X (Sum.inr (Sum.inl j))) = w.2 j • X (Sum.inr (Sum.inl j)) := by
  classical
  rw [Dw_apply]
  simp only [pderiv_X, Pi.single_apply]
  simp [Finset.sum_ite_eq']

theorem Dw_Z (w : LieG K d0 d1) (j : Fin d1) :
    Dw w (X (Sum.inr (Sum.inr j))) = -(w.2 j • X (Sum.inr (Sum.inr j))) := by
  classical
  rw [Dw_apply]
  simp only [pderiv_X, Pi.single_apply]
  simp [Finset.sum_ite_eq']

theorem Dw_C (w : LieG K d0 d1) (c : K) : Dw w (C c) = 0 := by
  rw [Dw_apply]; simp [pderiv_C]

/-- **The `D_w` commute.** -/
theorem Dw_comm (w w' : LieG K d0 d1) (P : (MvPolynomial (V3 d0 d1) K)) : Dw w (Dw w' P) = Dw w' (Dw w P) := by
  have h : ⁅Dw w, Dw w'⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro v
    rw [Derivation.commutator_apply, Derivation.zero_apply]
    rcases v with k | j | j
    · rw [Dw_X, Dw_X, Dw_C, Dw_C, sub_self]
    · rw [Dw_Y, Dw_Y, Derivation.map_smul, Derivation.map_smul, Dw_Y, Dw_Y, smul_smul, smul_smul,
        mul_comm, sub_self]
    · rw [Dw_Z, Dw_Z, Derivation.map_neg, Derivation.map_neg, Derivation.map_smul,
        Derivation.map_smul, Dw_Z, Dw_Z, smul_neg, smul_neg, smul_smul, smul_smul, mul_comm, sub_self]
  have := congrArg (fun D : Derivation K (MvPolynomial (V3 d0 d1) K) (MvPolynomial (V3 d0 d1) K) => D P) h
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at this
  exact sub_eq_zero.mp this

/-! ### Block degrees -/

theorem bdeg_tsub_le (β : V3 d0 d1 → Fin 2) (m n : V3 d0 d1 →₀ ℕ) (i : Fin 2) :
    bdeg β (m - n) i ≤ bdeg β m i := by
  unfold bdeg
  exact Finset.sum_le_sum fun v _ => by split_ifs <;> simp

theorem Dw_monomial_mem (w : LieG K d0 d1) {D : Fin 2 → ℕ} {e : V3 d0 d1 →₀ ℕ} (he : e ∈ S blk D)
    (c : K) : Dw w (monomial e c) ∈ FLE K blk D := by
  classical
  have hm : ∀ v, (monomial (e - Finsupp.single v 1) (c * e v) : (MvPolynomial (V3 d0 d1) K)) ∈ FLE K blk D := fun v =>
    (monomial_mem_restrictSupport (R := K)).mpr
      (Or.inl fun i => (bdeg_tsub_le blk e _ i).trans (he i))
  have he' : (monomial e c : (MvPolynomial (V3 d0 d1) K)) ∈ FLE K blk D :=
    (monomial_mem_restrictSupport (R := K)).mpr (Or.inl he)
  have h1 : ∀ k : Fin d0, w.1 k • pderiv (Sum.inl k) (monomial e c : (MvPolynomial (V3 d0 d1) K)) ∈ FLE K blk D := by
    intro k
    rw [pderiv_monomial]
    exact Submodule.smul_mem _ _ (hm _)
  have h2 : ∀ v : V3 d0 d1, (X v * pderiv v (monomial e c) : (MvPolynomial (V3 d0 d1) K)) ∈ FLE K blk D := by
    intro v
    rw [X_mul_pderiv_monomial]
    exact nsmul_mem he' _
  rw [Dw_apply]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => h1 k)
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.sub_mem _ (h2 _) (h2 _)))

/-- **`D_w` preserves block degrees.** -/
theorem Dw_mem_FLE (w : LieG K d0 d1) {D : Fin 2 → ℕ} {P : (MvPolynomial (V3 d0 d1) K)} (hP : P ∈ FLE K blk D) :
    Dw w P ∈ FLE K blk D := by
  have hsum : Dw w P = ∑ e ∈ P.support, Dw w (monomial e (P.coeff e)) := by
    conv_lhs => rw [P.as_sum]
    exact map_sum (Dw w).toLinearMap _ _
  rw [hsum]
  have hP' : ∀ e ∈ P.support, e ∈ S blk D := fun e he => (mem_restrictSupport_iff (R := K)).mp hP he
  exact Submodule.sum_mem _ fun e he => Dw_monomial_mem w (hP' e he) _

/-! ### Translations, `I_G`, and `K[X, Y]` -/

theorem Dw_translVar (w : LieG K d0 d1) (g : GPt K d0 d1) (v : V3 d0 d1) :
    Dw w (translVar g v) = transl g (Dw w (X v)) := by
  rcases v with k | j | j
  · simp only [translVar, Sum.elim_inl, map_add, Dw_X, Dw_C, add_zero, transl, aeval_C,
      algebraMap_eq]
  · simp only [translVar, Sum.elim_inr, Sum.elim_inl, Derivation.leibniz, Dw_C, Dw_Y, smul_zero,
      (add_zero), transl, map_smul, aeval_X, smul_eq_mul]
    rw [smul_eq_C_mul, smul_eq_C_mul]; ring
  · simp only [translVar, Sum.elim_inr, Derivation.leibniz, Dw_C, Dw_Z, smul_zero, add_zero,
      transl, map_neg, map_smul, aeval_X, smul_eq_mul, smul_neg]
    rw [smul_eq_C_mul, smul_eq_C_mul]; ring

/-- **`D_w` commutes with translations.** -/
theorem Dw_transl (w : LieG K d0 d1) (g : GPt K d0 d1) (P : (MvPolynomial (V3 d0 d1) K)) :
    Dw w (transl g P) = transl g (Dw w P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [Dw_C, map_zero, transl, aeval_C, algebraMap_eq, Dw_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    have h1 : Dw w (p * X v) = p * Dw w (X v) + X v * Dw w p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h2 : Dw w (transl g (p * X v)) =
        transl g p * Dw w (transl g (X v)) + transl g (X v) * Dw w (transl g p) := by
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h2, h1, map_add, map_mul, map_mul, hp,
      show transl g (X v) = translVar g v from aeval_X _ _, Dw_translVar]

theorem Dw_lG (w : LieG K d0 d1) (j : Fin d1) :
    Dw w (X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j)) - 1 : (MvPolynomial (V3 d0 d1) K)) = 0 := by
  rw [map_sub, Derivation.leibniz, Dw_Y, Dw_Z, Derivation.map_one_eq_zero]
  simp only [smul_eq_mul, smul_neg, mul_neg]
  rw [smul_eq_C_mul, smul_eq_C_mul]; ring

/-- **`D_w` preserves `I_G`.** -/
theorem Dw_IG (w : LieG K d0 d1) {P : (MvPolynomial (V3 d0 d1) K)} (hP : P ∈ (IG : Ideal (MvPolynomial (V3 d0 d1) K))) : Dw w P ∈ (IG : Ideal (MvPolynomial (V3 d0 d1) K)) := by
  rw [IG, Ideal.ofList] at hP ⊢
  induction hP using Submodule.span_induction with
  | mem x hx =>
    simp only [lG, List.mem_ofFn, Set.mem_setOf_eq] at hx
    obtain ⟨j, rfl⟩ := hx
    rw [Dw_lG]; exact Ideal.zero_mem _
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul a x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ (Ideal.span_le.mpr
      (fun _ h => Ideal.subset_span h) hx'))

/-- `StrongSix.Thm1.invDer` as a derivation. -/
noncomputable def invDerD (w : LieG K d0 d1) :
    Derivation K (MvPolynomial (Var d0 d1) K) (MvPolynomial (Var d0 d1) K) :=
  ∑ i, w.1 i • pderiv (Sum.inl i) + ∑ j, w.2 j • ((X (Sum.inr j) : MvPolynomial (Var d0 d1) K) •
    pderiv (Sum.inr j))

theorem invDerD_apply (w : LieG K d0 d1) (P : MvPolynomial (Var d0 d1) K) :
    invDerD w P = invDer w P := by
  simp [invDerD, invDer, Finset.sum_apply]

theorem invDerD_X (w : LieG K d0 d1) (v : Var d0 d1) :
    liftP (invDerD w (X v)) = Dw w (liftP (X v)) := by
  classical
  rw [invDerD_apply]
  rcases v with k | j
  · simp only [invDer, pderiv_X, Pi.single_apply, Sum.inl.injEq, mul_ite, mul_one, mul_zero,
      reduceCtorEq, if_false, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const_zero, add_zero]
    simp [liftP, Dw_X, smul_eq_C_mul]
  · simp only [invDer, pderiv_X, Pi.single_apply, Sum.inr.injEq, mul_ite, mul_one, mul_zero,
      reduceCtorEq, if_false, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const_zero, zero_add]
    simp [liftP, Dw_Y]

/-- **On `K[X, Y]`, `D_w` is `invDer w`.** -/
theorem Dw_liftP (w : LieG K d0 d1) (P : MvPolynomial (Var d0 d1) K) :
    Dw w (liftP P) = liftP (invDer w P) := by
  rw [← invDerD_apply]
  induction P using MvPolynomial.induction_on with
  | C c => simp [liftP, Dw_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp, invDerD_X]

end StrongSix.M2

end


/- Public source module StrongSix.M2.Wustholz -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Wüstholz's lemma, linear-algebra part (Roy Lemma 8.16, Thm 8.18)

Setting: an ideal `J` of a commutative `K`-algebra `R`, derivations `D₁, …, D_ℓ`, and `Q₁, …, Q_ℓ ∈ J`
with `Dᵢ Qⱼ ≡ δᵢⱼ (mod J)`.

* `DL Dv l`: the derivations along a word `l`, the first letter applied first.
* `qprod Q m = ∏_{i ∈ m} Qᵢ` for a multiset `m` of indices.
* `DL_qprod_off`, `DL_qprod_diag` (**Roy Lemma 8.16**): for `|l| ≤ |m|`,
  `D_l (P · Q^m) ≡ 0 (mod J)` unless `l` is a word for `m`, and `D_l (P · Q^l) ≡ c P` with `c ≠ 0`.
  We iterate along words instead of using `D^α`, so commutativity of the `Dᵢ` is never needed.
* `indep_mod`: products `Pₐ Q^{mₐ}` (distinct `mₐ`, `|mₐ| ≤ S₀`, `Pₐ` in a complement of `J`) are
  linearly independent modulo any ideal `A` whose elements vanish to order `> S₀` (`D_l A ⊆ J`).
* **`wustholz`** (Roy Thm 8.18, filtered form): `(k+1)^ℓ · H(J; t) ≤ H(A; t + S₀ c₀)` when `ℓ k ≤ S₀`.
-/

open MvPolynomial Module Submodule

namespace StrongSix.M2

section Generic

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R] {ι : Type*}

theorem derivation_pow_succ_mem (D : Derivation K R R) (J : Ideal R) :
    ∀ (n : ℕ) {x : R}, x ∈ J ^ (n + 1) → D x ∈ J ^ n := by
  intro n
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hb (ih ha)
    · rw [map_add]; exact Ideal.add_mem _ hx hy

/-- The derivations along the word `l`; the first letter is applied first. -/
noncomputable def DL (Dv : ι → Derivation K R R) (l : List ι) : R →ₗ[K] R :=
  l.foldr (fun i f => f ∘ₗ (Dv i).toLinearMap) LinearMap.id

variable (Dv : ι → Derivation K R R)

theorem DL_nil (x : R) : DL Dv [] x = x := rfl

theorem DL_cons (i : ι) (l : List ι) (x : R) : DL Dv (i :: l) x = DL Dv l (Dv i x) := rfl

theorem DL_pow_mem (J : Ideal R) (l : List ι) :
    ∀ (m : ℕ) {x : R}, x ∈ J ^ (m + l.length) → DL Dv l x ∈ J ^ m := by
  induction l with
  | nil => intro m x hx; simpa [DL_nil] using hx
  | cons i l ih =>
    intro m x hx
    rw [DL_cons]
    apply ih
    apply derivation_pow_succ_mem
    simpa [List.length_cons, add_assoc] using hx

/-- `Q^m = ∏_{i ∈ m} Qᵢ`. -/
def qprod (Q : ι → R) (m : Multiset ι) : R := (m.map Q).prod

theorem qprod_zero (Q : ι → R) : qprod Q 0 = 1 := by simp [qprod]

theorem qprod_cons (Q : ι → R) (a : ι) (m : Multiset ι) : qprod Q (a ::ₘ m) = Q a * qprod Q m := by
  simp [qprod]

theorem qprod_mem (J : Ideal R) {Q : ι → R} (hQ : ∀ i, Q i ∈ J) (m : Multiset ι) :
    qprod Q m ∈ J ^ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp [qprod_zero]
  | cons a m ih =>
    rw [qprod_cons, Multiset.card_cons, pow_succ']
    exact Ideal.mul_mem_mul (hQ a) ih

variable [DecidableEq ι] {J : Ideal R} {Q : ι → R}

/-- `Dᵢ Q^m ≡ (mult. of i in m) · Q^{m − i} (mod J^{|m|})`. -/
theorem Dv_qprod (hQ : ∀ i, Q i ∈ J) (hδ : ∀ i j, Dv i (Q j) - (if i = j then 1 else 0) ∈ J)
    (i : ι) (m : Multiset ι) :
    Dv i (qprod Q m) - (m.count i : R) * qprod Q (m.erase i) ∈ J ^ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp [qprod_zero]
  | cons a m ih =>
    have hsplit : Dv i (qprod Q (a ::ₘ m)) - ((a ::ₘ m).count i : R) * qprod Q ((a ::ₘ m).erase i) =
        Q a * (Dv i (qprod Q m) - (m.count i : R) * qprod Q (m.erase i)) +
          qprod Q m * (Dv i (Q a) - if i = a then 1 else 0) := by
      rw [qprod_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      by_cases h : i = a
      · subst h
        rw [Multiset.count_cons_self, Multiset.erase_cons_head, if_pos rfl]
        by_cases hc : m.count i = 0
        · rw [hc]; push_cast; ring
        · have : qprod Q m = Q i * qprod Q (m.erase i) := by
            conv_lhs => rw [← Multiset.cons_erase (Multiset.count_ne_zero.mp hc)]
            exact qprod_cons Q i _
          rw [this]; push_cast; ring
      · rw [Multiset.count_cons_of_ne h, Multiset.erase_cons_tail m (Ne.symm h), qprod_cons, if_neg h]
        ring
    rw [hsplit, Multiset.card_cons]
    refine Ideal.add_mem _ ?_ ?_
    · rw [pow_succ']; exact Ideal.mul_mem_mul (hQ a) ih
    · rw [pow_succ]; exact Ideal.mul_mem_mul (qprod_mem J hQ m) (hδ i a)

theorem Dv_mul_qprod (hQ : ∀ i, Q i ∈ J) (hδ : ∀ i j, Dv i (Q j) - (if i = j then 1 else 0) ∈ J)
    (i : ι) (m : Multiset ι) (P : R) :
    Dv i (P * qprod Q m) - ((m.count i : R) * P) * qprod Q (m.erase i) ∈ J ^ Multiset.card m := by
  have e : Dv i (P * qprod Q m) - ((m.count i : R) * P) * qprod Q (m.erase i) =
      P * (Dv i (qprod Q m) - (m.count i : R) * qprod Q (m.erase i)) + qprod Q m * Dv i P := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Dv_qprod Dv hQ hδ i m))
    (Ideal.mul_mem_right _ _ (qprod_mem J hQ m))

theorem pow_le_of_ne {n : ℕ} (hn : n ≠ 0) {x : R} (hx : x ∈ J ^ n) : x ∈ J :=
  Ideal.pow_le_self hn hx

/-- **Roy Lemma 8.16, off-diagonal.** -/
theorem DL_qprod_off (hQ : ∀ i, Q i ∈ J) (hδ : ∀ i j, Dv i (Q j) - (if i = j then 1 else 0) ∈ J)
    (l : List ι) : ∀ (m : Multiset ι) (P : R), l.length ≤ Multiset.card m → (l : Multiset ι) ≠ m →
      DL Dv l (P * qprod Q m) ∈ J := by
  induction l with
  | nil =>
    intro m P _ hne
    have hm : Multiset.card m ≠ 0 := fun h => hne (Multiset.card_eq_zero.mp h ▸ rfl)
    exact Ideal.mul_mem_left _ _ (pow_le_of_ne hm (qprod_mem J hQ m))
  | cons i l ih =>
    intro m P hlen hne
    rw [List.length_cons] at hlen
    rw [DL_cons]
    have hs := Dv_mul_qprod Dv hQ hδ i m P
    have hs' : DL Dv l (Dv i (P * qprod Q m) - ((m.count i : R) * P) * qprod Q (m.erase i)) ∈ J := by
      have := DL_pow_mem Dv J l (Multiset.card m - l.length)
        (x := Dv i (P * qprod Q m) - ((m.count i : R) * P) * qprod Q (m.erase i))
        (by rwa [Nat.sub_add_cancel (by omega)])
      exact pow_le_of_ne (by omega) this
    have hmain : DL Dv l (((m.count i : R) * P) * qprod Q (m.erase i)) ∈ J := by
      by_cases hc : m.count i = 0
      · rw [hc]; simp
      · have him : i ∈ m := Multiset.count_ne_zero.mp hc
        refine ih _ _ ?_ ?_
        · rw [Multiset.card_erase_of_mem him, Nat.pred_eq_sub_one]; omega
        · intro h
          apply hne
          rw [← Multiset.cons_coe, h, Multiset.cons_erase him]
    have := Ideal.add_mem _ hmain hs'
    rwa [map_sub, add_sub_cancel] at this

/-- **Roy Lemma 8.16, diagonal.** -/
theorem DL_qprod_diag (hQ : ∀ i, Q i ∈ J) (hδ : ∀ i j, Dv i (Q j) - (if i = j then 1 else 0) ∈ J)
    (l : List ι) : ∃ c : ℕ, c ≠ 0 ∧ ∀ P : R, DL Dv l (P * qprod Q l) - (c : R) * P ∈ J := by
  induction l with
  | nil => exact ⟨1, one_ne_zero, fun P => by simp [DL_nil, qprod_zero]⟩
  | cons i l ih =>
    obtain ⟨c, hc, hcP⟩ := ih
    refine ⟨c * ((l : Multiset ι).count i + 1), Nat.mul_ne_zero hc (Nat.succ_ne_zero _), fun P => ?_⟩
    rw [DL_cons]
    have hs := Dv_mul_qprod Dv hQ hδ i (i :: l : Multiset ι) P
    rw [← Multiset.cons_coe, Multiset.count_cons_self, Multiset.erase_cons_head,
      Multiset.card_cons] at hs
    have hs' := DL_pow_mem Dv J l 1 (by rw [add_comm]; exact hs)
    rw [pow_one] at hs'
    have h1 := hcP ((((l : Multiset ι).count i + 1 : ℕ) : R) * P)
    rw [← Multiset.cons_coe]
    have := Ideal.add_mem _ h1 hs'
    rw [map_sub] at this
    convert this using 1
    push_cast
    ring


theorem mem_of_natCast_mul_mem [CharZero K] {c : ℕ} (hc : c ≠ 0) {x : R} (hx : (c : R) * x ∈ J) :
    x ∈ J := by
  have e : x = algebraMap K R (c : K)⁻¹ * ((c : R) * x) := by
    rw [← mul_assoc, ← map_natCast (algebraMap K R) c, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hc), map_one, one_mul]
  rw [e]; exact Ideal.mul_mem_left _ _ hx

/-- **Independence modulo `A`** (the heart of Roy Thm 8.18). -/
theorem indep_mod [CharZero K] (hQ : ∀ i, Q i ∈ J)
    (hδ : ∀ i j, Dv i (Q j) - (if i = j then 1 else 0) ∈ J) {A : Ideal R} {S0 : ℕ}
    (hA : ∀ x ∈ A, ∀ l : List ι, l.length ≤ S0 → DL Dv l x ∈ J)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (idx : κ → Multiset ι) (hidx : Function.Injective idx)
    (hcard : ∀ a, Multiset.card (idx a) ≤ S0) (f : κ → R) (hfJ : ∀ a, f a ∈ J → f a = 0)
    (hsum : ∑ a, f a * qprod Q (idx a) ∈ A) : ∀ a, f a = 0 := by
  classical
  by_contra hne
  push Not at hne
  have hnon : (Finset.univ.filter fun a => f a ≠ 0).Nonempty := by
    obtain ⟨a, ha⟩ := hne; exact ⟨a, by simpa using ha⟩
  obtain ⟨a0, ha0, hmin⟩ := Finset.exists_min_image _ (fun a => Multiset.card (idx a)) hnon
  have ha0' : f a0 ≠ 0 := (Finset.mem_filter.mp ha0).2
  set l := (idx a0).toList with hl
  have hlc : (l : Multiset ι) = idx a0 := Multiset.coe_toList _
  have hll : l.length = Multiset.card (idx a0) := Multiset.length_toList _
  have htot := hA _ hsum l (hll ▸ hcard a0)
  rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a0)] at htot
  have hrest : ∑ a ∈ Finset.univ.erase a0, DL Dv l (f a * qprod Q (idx a)) ∈ J := by
    refine Ideal.sum_mem _ fun a ha => ?_
    by_cases hfa : f a = 0
    · rw [hfa, zero_mul, map_zero]; exact J.zero_mem
    · refine DL_qprod_off Dv hQ hδ l _ _ ?_ ?_
      · rw [hll]; exact hmin a (by simpa using hfa)
      · rw [hlc]; exact fun h => (Finset.mem_erase.mp ha).1 (hidx h).symm
  have h0 : DL Dv l (f a0 * qprod Q (idx a0)) ∈ J := by
    have := J.sub_mem htot hrest
    rwa [add_sub_cancel_right] at this
  obtain ⟨c, hc, hcP⟩ := DL_qprod_diag Dv hQ hδ l
  have := J.sub_mem h0 (hcP (f a0))
  rw [hlc, sub_sub_cancel] at this
  exact ha0' (hfJ a0 (mem_of_natCast_mul_mem (K := K) hc this))

end Generic

/-! ### The count in `B = K[X, Y, Z]` -/

variable {K : Type*} [Field K] [CharZero K] {d0 d1 : ℕ}



omit [CharZero K] in
theorem qprod_mem_FLE {ι : Type*} {D : Fin 2 → ℕ} {Q : ι → (MvPolynomial (V3 d0 d1) K)} {c0 : ℕ}
    (hQ : ∀ j, Q j ∈ FLE K blk (c0 • D)) (m : Multiset ι) :
    qprod Q m ∈ FLE K blk ((Multiset.card m * c0) • D) := by
  induction m using Multiset.induction_on with
  | empty => rw [qprod_zero]; exact one_mem_FLE _
  | cons a m ih =>
    rw [qprod_cons, Multiset.card_cons, add_mul, one_mul, add_smul, add_comm]
    exact mul_mem_FLE K (hQ a) ih

/-- **Wüstholz's lemma, counting form.** -/
theorem wustholz_count {D : Fin 2 → ℕ} {ι : Type*} [DecidableEq ι] (Dv : ι → Derivation K (MvPolynomial (V3 d0 d1) K) (MvPolynomial (V3 d0 d1) K))
    {A J : Ideal (MvPolynomial (V3 d0 d1) K)} {Q : ι → (MvPolynomial (V3 d0 d1) K)} (hQ : ∀ i, Q i ∈ J)
    (hδ : ∀ i j, Dv i (Q j) - (if i = j then 1 else 0) ∈ J) {c0 : ℕ}
    (hQdeg : ∀ j, Q j ∈ FLE K blk (c0 • D)) {S0 : ℕ}
    (hA : ∀ x ∈ A, ∀ l : List ι, l.length ≤ S0 → DL Dv l x ∈ J)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (idx : κ → Multiset ι) (hidx : Function.Injective idx)
    (hcard : ∀ a, Multiset.card (idx a) ≤ S0) (t : ℕ) :
    Fintype.card κ * hfun blk D K J t ≤ hfun blk D K A (t + S0 * c0) := by
  classical
  set F := FLE K (blk (d0 := d0) (d1 := d1)) (t • D) with hF
  set F' := FLE K (blk (d0 := d0) (d1 := d1)) ((t + S0 * c0) • D) with hF'
  letI : FiniteDimensional K F := finiteDimensional_FLE K blk (t • D)
  letI : FiniteDimensional K F' := finiteDimensional_FLE K blk ((t + S0 * c0) • D)
  set p := J.restrictScalars K ⊓ F with hp
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl p
  set E := q ⊓ F with hE
  have : FiniteDimensional K p := Submodule.finiteDimensional_of_le inf_le_right
  have : FiniteDimensional K E := Submodule.finiteDimensional_of_le inf_le_right
  -- `finrank E = hfun J t`
  have hpE : p ⊓ E = ⊥ := eq_bot_iff.mpr fun x hx =>
    hq.disjoint.le_bot ⟨hx.1, hx.2.1⟩
  have hpE' : p ⊔ E = F := by
    rw [hE, ← sup_inf_assoc_of_le q (inf_le_right : p ≤ F), hq.sup_eq_top, top_inf_eq]
  have hdimE : finrank K E = hfun blk D K J t := by
    have := Submodule.finrank_sup_add_finrank_inf_eq p E
    rw [hpE, hpE', finrank_bot] at this
    show _ = finrank K F - finrank K p
    omega
  -- the products
  let Ψ : (κ → E) →ₗ[K] (MvPolynomial (V3 d0 d1) K) := ∑ a, (LinearMap.mulRight K (qprod Q (idx a))) ∘ₗ E.subtype ∘ₗ
    LinearMap.proj a
  have hΨ : ∀ f, Ψ f = ∑ a, (f a : (MvPolynomial (V3 d0 d1) K)) * qprod Q (idx a) := fun f => by
    simp [Ψ, LinearMap.sum_apply]
  have hEJ : ∀ x : E, (x : (MvPolynomial (V3 d0 d1) K)) ∈ J → (x : (MvPolynomial (V3 d0 d1) K)) = 0 := fun x hx =>
    (Submodule.mem_bot K).mp (hpE ▸ ⟨⟨hx, x.2.2⟩, x.2⟩)
  have hzero : ∀ f, Ψ f ∈ A → f = 0 := fun f hf => by
    have := indep_mod Dv hQ hδ hA idx hidx hcard (fun a => (f a : (MvPolynomial (V3 d0 d1) K))) (fun a => hEJ (f a))
      (hΨ f ▸ hf)
    funext a; exact Subtype.ext (this a)
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro f hf
    exact (Submodule.mem_bot K).mpr (hzero f (by rw [LinearMap.mem_ker.mp hf]; exact A.zero_mem))
  set U := LinearMap.range Ψ
  have hUF' : U ≤ F' := by
    rintro _ ⟨f, rfl⟩
    rw [hΨ]
    refine Submodule.sum_mem _ fun a _ => ?_
    have h1 : (f a : (MvPolynomial (V3 d0 d1) K)) ∈ F := (f a).2.2
    have h2 := qprod_mem_FLE hQdeg (idx a)
    have h3 := mul_mem_FLE K h1 h2
    rw [← add_smul] at h3
    exact FLE_mono K blk (fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by have := hcard a; nlinarith)) h3
  have : FiniteDimensional K U := Submodule.finiteDimensional_of_le hUF'
  set X := A.restrictScalars K ⊓ F'
  have : FiniteDimensional K X := Submodule.finiteDimensional_of_le inf_le_right
  have hUX : U ⊓ X = ⊥ := eq_bot_iff.mpr fun x ⟨⟨f, hf⟩, hxA, _⟩ => by
    subst hf; rw [hzero f hxA, map_zero]; exact Submodule.zero_mem _
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U X
  rw [hUX, finrank_bot, add_zero] at hsum
  have hle : finrank K ↥(U ⊔ X) ≤ finrank K F' :=
    Submodule.finrank_mono (sup_le hUF' inf_le_right)
  have hU : finrank K U = Fintype.card κ * finrank K E := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  have hA' : hfun blk D K A (t + S0 * c0) = finrank K F' - finrank K X := rfl
  rw [hA', ← hdimE]
  omega

/-- **Wüstholz's lemma** (Roy Thm 8.18) with the box of exponents `{0..k}^ℓ`. -/
theorem wustholz {D : Fin 2 → ℕ} {ℓ : ℕ} (Dv : Fin ℓ → Derivation K (MvPolynomial (V3 d0 d1) K) (MvPolynomial (V3 d0 d1) K))
    {A J : Ideal (MvPolynomial (V3 d0 d1) K)} {Q : Fin ℓ → (MvPolynomial (V3 d0 d1) K)} (hQ : ∀ i, Q i ∈ J)
    (hδ : ∀ i j, Dv i (Q j) - (if i = j then 1 else 0) ∈ J) {c0 : ℕ}
    (hQdeg : ∀ j, Q j ∈ FLE K blk (c0 • D)) {S0 k : ℕ} (hk : ℓ * k ≤ S0)
    (hA : ∀ x ∈ A, ∀ l : List (Fin ℓ), l.length ≤ S0 → DL Dv l x ∈ J) (t : ℕ) :
    (k + 1) ^ ℓ * hfun blk D K J t ≤ hfun blk D K A (t + S0 * c0) := by
  classical
  let idx : (Fin ℓ → Fin (k + 1)) → Multiset (Fin ℓ) := fun a => ∑ i, (a i : ℕ) • {i}
  have hcount : ∀ a j, (idx a).count j = a j := by
    intro a j
    simp only [idx, Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]
    simp
  have hidx : Function.Injective idx := fun a b h => funext fun j => Fin.ext (by
    rw [← hcount a j, ← hcount b j, h])
  have hcard : ∀ a, Multiset.card (idx a) ≤ S0 := by
    intro a
    have : Multiset.card (idx a) = ∑ i, (a i : ℕ) := by
      simp only [idx, Multiset.card_sum, Multiset.card_nsmul, Multiset.card_singleton, mul_one]
    rw [this]
    calc ∑ i, (a i : ℕ) ≤ ∑ _i : Fin ℓ, k := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (a i).2
      _ = ℓ * k := by simp
      _ ≤ S0 := hk
  have := wustholz_count Dv hQ hδ hQdeg hA idx hidx hcard t
  simpa using this

end StrongSix.M2

end


/- Public source module StrongSix.M2.Pairing -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Dual families of derivations and equations (Roy Lemmas 8.13–8.15)

For `G′ = V × T_Λ`, write `Te = V × Λ^⊥` (`Λ^⊥ = torusLie K (qspan Λ)`), and `ℓ = dim W − dim (W ∩ Te)`.

* `gensN V Λ`: the span of the linear forms vanishing on `V` and of the `Y^λ − 1`, `λ ∈ Λ`. Every
  `D_w P` with `P ∈ gensN` is constant on `G′` (`gensN_const`).
* `exists_biorth`: Gram–Schmidt for a bilinear pairing `φ`, giving `ℓ_φ = dim W − dim (W ∩ ker φ)`
  pairs with `φ(wᵢ, cⱼ) = δᵢⱼ`.
* **`lemma814`** (Roy 8.14): `w₁..w_ℓ ∈ W`, `P₁..P_ℓ ∈ I(G′)` with `D_{wᵢ} Pⱼ ≡ δᵢⱼ` on `G′`.
* **`lemma815`** (Roy 8.15): the same modulo `I(E)` for a finite union `E` of distinct cosets of `G′`.
-/

open MvPolynomial Module Submodule StrongSix.Thm1

namespace StrongSix.M2

/-! ### Gram–Schmidt for a pairing -/

section Biorth

variable {K : Type*} [Field K] {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N]

theorem exists_biorth (φ : M →ₗ[K] N →ₗ[K] K) (W : Submodule K M) [FiniteDimensional K W] :
    ∀ n ≤ finrank K W - finrank K ↥(W ⊓ LinearMap.ker φ), ∃ (w : Fin n → M) (c : Fin n → N),
      (∀ i, w i ∈ W) ∧ ∀ i j, φ (w i) (c j) = if i = j then 1 else 0 := by
  intro n
  induction n with
  | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro hn
    obtain ⟨w, c, hwW, hwc⟩ := ih (by omega)
    have hex : ∃ w' ∈ W, φ w' ∉ Submodule.span K (Set.range (φ ∘ w)) := by
      by_contra hcon
      push Not at hcon
      have h1 : W.map φ ≤ Submodule.span K (Set.range (φ ∘ w)) := by
        rintro _ ⟨x, hx, rfl⟩; exact hcon x hx
      have h2 : finrank K (W.map φ) ≤ n := by
        haveI : FiniteDimensional K (Submodule.span K (Set.range (φ ∘ w))) :=
          FiniteDimensional.span_of_finite K (Set.finite_range _)
        calc finrank K (W.map φ) ≤ finrank K (Submodule.span K (Set.range (φ ∘ w))) :=
              Submodule.finrank_mono h1
          _ ≤ Fintype.card (Fin n) := finrank_range_le_card _
          _ = n := Fintype.card_fin n
      have h3 := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict W)
      rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, finrank_comap_subtype] at h3
      omega
    obtain ⟨w', hw'W, hw'⟩ := hex
    let w'' := w' - ∑ i, φ w' (c i) • w i
    have hw''W : w'' ∈ W := W.sub_mem hw'W (W.sum_mem fun i _ => W.smul_mem _ (hwW i))
    have hw''c : ∀ j, φ w'' (c j) = 0 := by
      intro j
      simp only [w'', map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, hwc, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
    have hw''ne : φ w'' ≠ 0 := by
      intro h
      apply hw'
      have : φ w' = ∑ i, φ w' (c i) • φ (w i) := by
        have : φ w'' = φ w' - ∑ i, φ w' (c i) • φ (w i) := by
          simp only [w'', map_sub, map_sum, map_smul]
        rw [h] at this
        exact (sub_eq_zero.mp this.symm)
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨c', hc'⟩ : ∃ c', φ w'' c' ≠ 0 := by
      by_contra h; push Not at h; exact hw''ne (LinearMap.ext h)
    let c1 := (φ w'' c')⁻¹ • c'
    have hc1 : φ w'' c1 = 1 := by simp only [c1, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hc'
    let c'' := c1 - ∑ j, φ (w j) c1 • c j
    have hlast : φ w'' c'' = 1 := by
      simp only [c'', map_sub, map_sum, map_smul, hc1, hw''c, smul_zero, Finset.sum_const_zero,
        sub_zero]
    have hlast' : ∀ i, φ (w i) c'' = 0 := by
      intro i
      simp only [c'', map_sub, map_sum, map_smul, hwc, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]
    refine ⟨Fin.snoc w w'', Fin.snoc c c'', fun i => ?_, fun i j => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hw''W
      · simpa using hwW i
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using hlast
      · simp [hw''c, (Fin.castSucc_lt_last j).ne']
      · simp [hlast' i, (Fin.castSucc_lt_last i).ne]
      · simp [hwc, Fin.castSucc_inj]

end Biorth

variable {K : Type*} [Field K] [CharZero K] {d0 d1 : ℕ}



/-! ### `D_w` is linear in `w` -/

theorem Dw_add_apply (w w' : LieG K d0 d1) (P : (MvPolynomial (V3 d0 d1) K)) : Dw (w + w') P = Dw w P + Dw w' P := by
  simp only [Dw_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

theorem Dw_smul_apply (c : K) (w : LieG K d0 d1) (P : (MvPolynomial (V3 d0 d1) K)) : Dw (c • w) P = c • Dw w P := by
  simp only [Dw_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
    smul_add, Finset.smul_sum]

/-! ### Derivatives of characters and linear forms -/

theorem derivation_pow_of_eigen {R : Type*} [CommRing R] [Algebra K R] (D : Derivation K R R)
    {x : R} {c : K} (hx : D x = c • x) (n : ℕ) : D (x ^ n) = ((n : K) * c) • x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih, hx, smul_eq_mul, smul_eq_mul, Nat.cast_succ]
    simp only [smul_eq_mul, Algebra.smul_def, map_mul, map_add, map_one]
    ring

theorem derivation_prod_of_eigen {R : Type*} [CommRing R] [Algebra K R] (D : Derivation K R R)
    {ι : Type*} (s : Finset ι) (f : ι → R) (c : ι → K) (hf : ∀ i ∈ s, D (f i) = c i • f i) :
    D (∏ i ∈ s, f i) = (∑ i ∈ s, c i) • ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), hf a (Finset.mem_insert_self _ _)]
    simp only [smul_eq_mul, Algebra.smul_def, map_add]
    ring

/-- `D_w(Y^λ) = ⟨λ, η⟩ Y^λ`. -/
theorem Dw_monoChr (w : LieG K d0 d1) (l : Fin d1 → ℤ) :
    Dw w (monoChr l) = (∑ j, (l j : K) * w.2 j) • monoChr l := by
  rw [monoChr]
  apply derivation_prod_of_eigen
  intro j _
  split_ifs with h
  · rw [derivation_pow_of_eigen _ (Dw_Y w j)]
    congr 2
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
  · rw [derivation_pow_of_eigen _ (c := -w.2 j) (by rw [Dw_Z, neg_smul])]
    congr 1
    rw [mul_neg, ← neg_mul, ← Int.cast_natCast, ← Int.cast_neg, Int.toNat_of_nonneg (by omega),
      neg_neg]

/-- The linear form `μ(X)`. -/
noncomputable def linF (μ : Module.Dual K (Fin d0 → K)) : (MvPolynomial (V3 d0 d1) K) :=
  ∑ k, C (μ (Pi.single k 1)) * X (Sum.inl k)

theorem eval_linF (μ : Module.Dual K (Fin d0 → K)) (h : GPt K d0 d1) :
    eval (pt h) (linF μ) = μ h.1 := by
  simp only [linF, map_sum, map_mul, eval_C, eval_X, pt, Sum.elim_inl]
  rw [LinearMap.pi_apply_eq_sum_univ μ h.1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 2
  funext i; simp [Pi.single_apply, eq_comm]

theorem Dw_linF (w : LieG K d0 d1) (μ : Module.Dual K (Fin d0 → K)) :
    Dw w (linF μ) = C (μ w.1) := by
  rw [linF, map_sum]
  simp only [Derivation.leibniz, Dw_X, Dw_C, smul_eq_mul, mul_zero, add_zero]
  rw [LinearMap.pi_apply_eq_sum_univ μ w.1, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, mul_comm, map_mul]
  congr 3
  funext i; simp [Pi.single_apply, eq_comm]

/-! ### The generating space `E` of `I(G′)` -/

/-- Roy's space `E = ⟨L₁..L_r, Y^{λ₁} − 1, …⟩`. -/
noncomputable def gensN (V : Submodule K (Fin d0 → K)) (Λ : AddSubgroup (Fin d1 → ℤ)) :
    Submodule K (MvPolynomial (V3 d0 d1) K) :=
  Submodule.span K ({P | ∃ μ : Module.Dual K (Fin d0 → K), (∀ v ∈ V, μ v = 0) ∧ P = linF μ} ∪
    {P | ∃ l ∈ Λ, P = monoChr l - 1})

theorem gensN_le (V : Submodule K (Fin d0 → K)) (Λ : AddSubgroup (Fin d1 → ℤ)) :
    gensN V Λ ≤ (vanish (prodSet V Λ)).restrictScalars K := by
  rw [gensN, Submodule.span_le]
  rintro P (⟨μ, hμ, rfl⟩ | ⟨l, hl, rfl⟩) g hg
  · rw [eval_linF]; exact hμ _ hg.1
  · simp [eval_monoChr, hg.2 l hl]

/-- `D_w P` is constant on `G′` for `P ∈ E`. -/
theorem gensN_const (V : Submodule K (Fin d0 → K)) (Λ : AddSubgroup (Fin d1 → ℤ))
    (w : LieG K d0 d1) {P : (MvPolynomial (V3 d0 d1) K)} (hP : P ∈ gensN V Λ) {g : GPt K d0 d1} (hg : g ∈ prodSet V Λ) :
    eval (pt g) (Dw w P) = eval (pt GPt.zero) (Dw w P) := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨μ, _, rfl⟩ | ⟨l, hl, rfl⟩
    · simp [Dw_linF]
    · rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Dw_monoChr]
      simp only [smul_eq_C_mul, map_mul, eval_C, eval_monoChr, hg.2 l hl]
      simp [GPt.zero, chr]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => rw [Derivation.map_smul, smul_eq_C_mul, map_mul, map_mul, hx, eval_C, eval_C]

/-- The pairing `b(w, P) = (D_w P)(e)` on `K^d × E`. -/
noncomputable def pairing (V : Submodule K (Fin d0 → K)) (Λ : AddSubgroup (Fin d1 → ℤ)) :
    LieG K d0 d1 →ₗ[K] gensN V Λ →ₗ[K] K :=
  LinearMap.mk₂ K (fun w P => eval (pt GPt.zero) (Dw w (P : (MvPolynomial (V3 d0 d1) K))))
    (fun w w' P => by simp [Dw_add_apply])
    (fun c w P => by simp [Dw_smul_apply])
    (fun w P P' => by simp)
    (fun c w P => by simp)

theorem mem_torusLie_qspan {Λ : AddSubgroup (Fin d1 → ℤ)} {η : Fin d1 → K}
    (h : ∀ l ∈ Λ, ∑ j, (l j : K) * η j = 0) : η ∈ torusLie K (qspan Λ) := by
  intro φ hφ
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    simpa using h l hl
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul a x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]

/-- The left kernel of the pairing lies in `Te = V × Λ^⊥` (Roy Lemma 8.13). -/
theorem ker_pairing_le (V : Submodule K (Fin d0 → K)) (Λ : AddSubgroup (Fin d1 → ℤ)) :
    LinearMap.ker (pairing V Λ) ≤ V.prod (torusLie K (qspan Λ)) := by
  intro w hw
  have hw' : ∀ P (hP : P ∈ gensN V Λ), eval (pt GPt.zero) (Dw w P) = 0 := fun P hP =>
    LinearMap.congr_fun (LinearMap.mem_ker.mp hw) ⟨P, hP⟩
  refine ⟨?_, ?_⟩
  · by_contra hx
    obtain ⟨μ, hμ, hVμ⟩ := Submodule.exists_le_ker_of_notMem hx
    have := hw' (linF μ) (Submodule.subset_span (Or.inl ⟨μ, fun v hv => hVμ hv, rfl⟩))
    rw [Dw_linF, eval_C] at this
    exact hμ this
  · apply mem_torusLie_qspan
    intro l hl
    have := hw' (monoChr l - 1) (Submodule.subset_span (Or.inr ⟨l, hl, rfl⟩))
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Dw_monoChr, smul_eq_C_mul, map_mul, eval_C,
      eval_monoChr] at this
    simpa [GPt.zero, chr] using this

/-- **Roy Lemma 8.14.** -/
theorem lemma814 (V : Submodule K (Fin d0 → K)) (Λ : AddSubgroup (Fin d1 → ℤ))
    (W : Submodule K (LieG K d0 d1)) :
    ∃ (w : Fin (finrank K W - finrank K ↥(W ⊓ V.prod (torusLie K (qspan Λ)))) → LieG K d0 d1)
      (P : Fin (finrank K W - finrank K ↥(W ⊓ V.prod (torusLie K (qspan Λ)))) → (MvPolynomial (V3 d0 d1) K)),
      (∀ i, w i ∈ W) ∧ (∀ j, P j ∈ gensN V Λ) ∧
      ∀ i j, eval (pt GPt.zero) (Dw (w i) (P j)) = if i = j then 1 else 0 := by
  have hle : finrank K W - finrank K ↥(W ⊓ V.prod (torusLie K (qspan Λ))) ≤
      finrank K W - finrank K ↥(W ⊓ LinearMap.ker (pairing V Λ)) := by
    have : finrank K ↥(W ⊓ LinearMap.ker (pairing V Λ)) ≤
        finrank K ↥(W ⊓ V.prod (torusLie K (qspan Λ))) :=
      Submodule.finrank_mono (inf_le_inf_left _ (ker_pairing_le V Λ))
    omega
  obtain ⟨w, c, hwW, hwc⟩ := exists_biorth (pairing V Λ) W _ hle
  exact ⟨w, fun j => c j, hwW, fun j => (c j).2, hwc⟩

/-! ### Finite unions of cosets (Roy Lemma 8.15) -/

/-- **Roy Lemma 8.15.** -/
theorem lemma815 (V : Submodule K (Fin d0 → K)) (Λ : AddSubgroup (Fin d1 → ℤ))
    (W : Submodule K (LieG K d0 d1)) (R : Finset (GPt K d0 d1))
    (hdist : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → gmul (ginv b) a ∉ prodSet V Λ) :
    ∃ (w : Fin (finrank K W - finrank K ↥(W ⊓ V.prod (torusLie K (qspan Λ)))) → LieG K d0 d1)
      (Q : Fin (finrank K W - finrank K ↥(W ⊓ V.prod (torusLie K (qspan Λ)))) → (MvPolynomial (V3 d0 d1) K)),
      (∀ i, w i ∈ W) ∧ (∀ j, Q j ∈ vanish (⋃ a ∈ R, gtransl a (prodSet V Λ))) ∧
      ∀ i j, Dw (w i) (Q j) - (if i = j then 1 else 0) ∈
        vanish (⋃ a ∈ R, gtransl a (prodSet V Λ)) := by
  classical
  obtain ⟨w, P, hwW, hPN, hwP⟩ := lemma814 V Λ W
  set G' := prodSet V Λ
  -- separating polynomials
  have hsep : ∀ a b : GPt K d0 d1, ∃ A : (MvPolynomial (V3 d0 d1) K), a ∈ R → b ∈ R → a ≠ b →
      A ∈ vanish G' ∧ ∀ g ∈ G', eval (pt (gmul (gmul (ginv b) a) g)) A = 1 := by
    intro a b
    by_cases h : a ∈ R ∧ b ∈ R ∧ a ≠ b
    · obtain ⟨A, hA1, hA2⟩ := exists_sep V Λ _ (hdist a h.1 b h.2.1 h.2.2)
      exact ⟨A, fun _ _ _ => ⟨hA1, hA2⟩⟩
    · exact ⟨0, fun ha hb hab => absurd ⟨ha, hb, hab⟩ h⟩
  choose Asep hAsep using hsep
  let Bk : GPt K d0 d1 → (MvPolynomial (V3 d0 d1) K) := fun k => ∏ b ∈ R.erase k, transl (ginv b) (Asep k b)
  -- values of `Bk` on the cosets
  have hB1 : ∀ k ∈ R, ∀ g ∈ G', eval (pt (gmul k g)) (Bk k) = 1 := by
    intro k hk g hg
    simp only [Bk, map_prod, eval_transl]
    refine Finset.prod_eq_one fun b hb => ?_
    have hbR := Finset.mem_of_mem_erase hb
    have hbk := Finset.ne_of_mem_erase hb
    rw [← gmul_assoc]
    exact (hAsep k b hk hbR (Ne.symm hbk)).2 g hg
  have hB0 : ∀ k ∈ R, ∀ m ∈ R, k ≠ m → ∀ g ∈ G', eval (pt (gmul m g)) (Bk k) = 0 := by
    intro k hk m hm hkm g hg
    simp only [Bk, map_prod, eval_transl]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hkm, hm⟩) ?_
    rw [← gmul_assoc, gmul_ginv, gzero_gmul]
    exact (hAsep k m hk hm hkm).1 g hg
  let Q : Fin (finrank K W - finrank K ↥(W ⊓ V.prod (torusLie K (qspan Λ)))) → (MvPolynomial (V3 d0 d1) K) :=
    fun j => ∑ k ∈ R, Bk k * (Bk k * transl (ginv k) (P j))
  have hPG : ∀ j, ∀ g ∈ G', eval (pt g) (P j) = 0 := fun j g hg => gensN_le V Λ (hPN j) g hg
  have hinv : ∀ m g : GPt K d0 d1, gmul (ginv m) (gmul m g) = g := fun m g => by
    rw [← gmul_assoc, gmul_ginv, gzero_gmul]
  -- points of `E`
  have hE : ∀ h ∈ ⋃ a ∈ R, gtransl a G', ∃ m ∈ R, ∃ g ∈ G', h = gmul m g := by
    intro h hh
    simp only [Set.mem_iUnion] at hh
    obtain ⟨m, hm, g, hg, rfl⟩ := hh
    exact ⟨m, hm, g, hg, rfl⟩
  refine ⟨w, Q, hwW, fun j h hh => ?_, fun i j h hh => ?_⟩
  · obtain ⟨m, hm, g, hg, rfl⟩ := hE h hh
    simp only [Q, map_sum, map_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    by_cases hkm : k = m
    · subst hkm; rw [eval_transl, hinv, hPG j g hg, mul_zero, mul_zero]
    · rw [hB0 k hk m hm hkm g hg, zero_mul]
  · obtain ⟨m, hm, g, hg, rfl⟩ := hE h hh
    simp only [Q, map_sum, Derivation.leibniz, smul_eq_mul, map_sub, map_add, map_mul]
    rw [Finset.sum_eq_single m]
    · rw [hB1 m hm g hg, Dw_transl, eval_transl, eval_transl, hinv, hPG j g hg,
        gensN_const V Λ (w i) (hPN j) hg, hwP i j]
      split_ifs <;> simp
    · intro k hk hkm
      rw [hB0 k hk m hm hkm g hg]
      ring
    · intro hm'; exact absurd hm hm'

omit [CharZero K] in
/-- Every polynomial has some block degree `≤ c • D`. -/
theorem exists_c0 {D : Fin 2 → ℕ} (hD : ∀ i, 1 ≤ D i) {ℓ : ℕ} (Q : Fin ℓ → (MvPolynomial (V3 d0 d1) K)) :
    ∃ c0 : ℕ, ∀ j, Q j ∈ FLE K blk (c0 • D) := by
  refine ⟨∑ j, (Q j).totalDegree, fun j => ?_⟩
  refine FLE_mono K blk ?_ (mem_FLE_totalDegree blk D K hD (Q j))
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Nat.mul_le_mul_right _
    (Finset.single_le_sum (f := fun j => (Q j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j))

end StrongSix.M2

end

end
