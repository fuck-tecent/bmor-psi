import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightSRegulator
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.SIntegerLocalization
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.RingTheory.Localization.Integer

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.SAdicHeight
section

open Height IsDedekindDomain
open scoped nonZeroDivisors

namespace NumberField
end NumberField
section Scope5
open NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]

theorem NumberField.FinitePlace.hasFiniteMulSupport_iSup {x : ι → K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ ⨆ i, v (x i) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  refine Set.Finite.subset (Set.Finite.biUnion (s := {i | x i ≠ 0}) (Set.toFinite _)
    (fun i hi ↦ FinitePlace.hasFiniteMulSupport (K := K) hi)) ?_
  intro v hv
  by_contra hcon
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hcon
  refine hv (le_antisymm (Real.iSup_le (fun i ↦ ?_) zero_le_one) ?_)
  · rcases eq_or_ne (x i) 0 with h | h
    · simp [h]
    · exact le_of_eq (hcon i h)
  · exact Finite.le_ciSup_of_le i₀ (le_of_eq (hcon i₀ hi₀).symm)

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

omit [Finite ι] in

theorem NumberField.finprod_iSup_eq {x : ι → K} :
    ∏ᶠ v : FinitePlace K, (⨆ i, v (x i))
      = ∏ᶠ v : HeightOneSpectrum (𝓞 K), ⨆ i, FinitePlace.mk v (x i) := by
  rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply]

theorem NumberField.hasFiniteMulSupport_iSup_mk {x : ι → K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport
      fun v : HeightOneSpectrum (𝓞 K) ↦ ⨆ i, FinitePlace.mk v (x i) := by
  have h := FinitePlace.hasFiniteMulSupport_iSup (K := K) hx
  refine Set.Finite.subset (h.preimage
    (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective.injOn) fun v hv ↦ ?_
  simp only [Set.mem_preimage, Function.mem_mulSupport] at hv ⊢
  simpa only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply] using hv

omit [Finite ι] in

theorem NumberField.iSup_mk_le_one {x : ι → K} (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    (⨆ i, FinitePlace.mk v (x i)) ≤ 1 :=
  Real.iSup_le (fun i ↦ (FinitePlace.mk_apply_le_one_iff v (x i)).mpr (hxS i v (by simpa using hv)))
    zero_le_one

theorem NumberField.finprod_iSup_le_prod {x : ι → K} (hx : x ≠ 0)
    (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    ∏ᶠ v : FinitePlace K, (⨆ i, v (x i)) ≤ ∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i) := by
  classical
  rw [finprod_iSup_eq]
  set F : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ ⨆ i, FinitePlace.mk v (x i) with hF
  set G : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ if v ∈ S then F v else 1 with hG
  have hF0 : ∀ v, 0 ≤ F v := fun v ↦ Real.iSup_nonneg fun i ↦ AbsoluteValue.nonneg _ _
  have hGv : ∀ v, G v = if v ∈ S then F v else 1 := fun _ ↦ rfl
  have hGsupp : Function.mulSupport G ⊆ (S : Set (HeightOneSpectrum (𝓞 K))) := by
    intro v hv
    by_contra hvS
    have hvS' : v ∉ S := by simpa using hvS
    exact hv (by rw [hGv]; simp [hvS'])
  have hGfin : Function.HasFiniteMulSupport G := (S.finite_toSet).subset hGsupp
  have hFG : F ≤ G := fun v ↦ by
    rw [hGv]
    split_ifs with hv
    · exact le_rfl
    · exact iSup_mk_le_one S hxS hv
  calc ∏ᶠ v, F v ≤ ∏ᶠ v, G v :=
        finprod_le_finprod₀ (hasFiniteMulSupport_iSup_mk hx) hF0 hGfin hFG
    _ = ∏ v ∈ S, G v := finprod_eq_finsetProd_of_mulSupport_subset G (by simpa using hGsupp)
    _ = ∏ v ∈ S, F v := Finset.prod_congr rfl fun v hv ↦ by rw [hGv]; simp [hv]

theorem NumberField.mulHeight_le_prod_of_forall_mem_integer {x : ι → K} (hx : x ≠ 0)
    (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    mulHeight x ≤ (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
      * ∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i) := by
  rw [NumberField.mulHeight_eq hx]
  refine mul_le_mul_of_nonneg_left (finprod_iSup_le_prod S hx hxS) ?_
  exact Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _

omit [Finite ι] in

def Set.IsPrimitive (S : Set (HeightOneSpectrum (𝓞 K))) (x : ι → K) : Prop :=
  (∀ i, x i ∈ S.integer K) ∧ (1 : K) ∈ Submodule.span ↥(S.integer K) (Set.range x)

omit [Finite ι] in

theorem Set.isPrimitive_iff [Fintype ι] (S : Set (HeightOneSpectrum (𝓞 K))) (x : ι → K) :
    S.IsPrimitive x ↔ (∀ i, x i ∈ S.integer K) ∧
      ∃ c : ι → K, (∀ i, c i ∈ S.integer K) ∧ ∑ i, c i * x i = 1 := by
  refine and_congr_right fun _ ↦ ?_
  rw [Submodule.mem_span_range_iff_exists_fun ↥(S.integer K)]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i ↦ (c i : K), fun i ↦ (c i).2, by simpa [Algebra.smul_def] using hc⟩
  · rintro ⟨c, hcmem, hc⟩
    exact ⟨fun i ↦ ⟨c i, hcmem i⟩, by simpa [Algebra.smul_def] using hc⟩

omit [Finite ι] in
theorem Set.IsPrimitive.ne_zero {S : Set (HeightOneSpectrum (𝓞 K))} {x : ι → K}
    (h : S.IsPrimitive x) : x ≠ 0 := by
  rintro rfl
  have hle : Submodule.span ↥(S.integer K) (Set.range (0 : ι → K)) ≤ ⊥ :=
    Submodule.span_le.mpr (by rintro y ⟨i, rfl⟩; simp)
  simpa using hle h.2

theorem NumberField.iSup_mk_eq_one_of_isPrimitive {x : ι → K}
    (hprim : (S : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive x)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    (⨆ i, FinitePlace.mk v (x i)) = 1 := by
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨hxS, c, hcS, hc⟩ := (Set.isPrimitive_iff _ x).mp hprim
  have hι : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    simp at hc
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  refine le_antisymm (iSup_mk_le_one S hxS hv) ?_
  have hna : IsNonarchimedean (FinitePlace.mk v : K → ℝ) := map_add_le_max _
  have h1 : (1 : ℝ) = FinitePlace.mk v (∑ i, c i * x i) := by rw [hc, map_one]
  obtain ⟨i, -, hi⟩ := hna.finset_image_add_of_nonempty (g := fun i ↦ c i * x i) hne
  rw [← h1] at hi
  refine hi.trans ?_
  rw [map_mul]
  refine le_trans (mul_le_of_le_one_left (apply_nonneg _ _)
    ((FinitePlace.mk_apply_le_one_iff v (c i)).mpr (hcS i v (by simpa using hv)))) ?_
  exact Finite.le_ciSup_of_le i le_rfl

theorem NumberField.mulHeight_eq_prod_of_isPrimitive {x : ι → K}
    (hprim : (S : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive x) :
    mulHeight x = (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
      * ∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i) := by
  classical
  rw [NumberField.mulHeight_eq hprim.ne_zero, finprod_iSup_eq]
  congr 1
  refine finprod_eq_finsetProd_of_mulSupport_subset _ fun v hv ↦ ?_
  by_contra hvS
  exact hv (iSup_mk_eq_one_of_isPrimitive S hprim (by simpa using hvS))

theorem NumberField.exists_isPrimitive_mul (S : Set (HeightOneSpectrum (𝓞 K)))
    [IsPrincipalIdealRing ↥(S.integer K)] {x : ι → K} (hx : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ S.IsPrimitive fun i ↦ c * x i := by
  classical
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ (Finset.univ : Finset ι) x
  set d : K := algebraMap (𝓞 K) K (b : 𝓞 K) with hd
  have hd0 : d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr
      (nonZeroDivisors.ne_zero b.2)
  have hy : ∀ i, d * x i ∈ S.integer K := fun i ↦ by
    obtain ⟨a, ha⟩ := hb i (Finset.mem_univ i)
    have hdx : d * x i = algebraMap (𝓞 K) K a := by rw [ha, hd, Algebra.smul_def]
    rw [hdx]
    exact Subalgebra.algebraMap_mem _ a
  set Y : ι → ↥(S.integer K) := fun i ↦ ⟨d * x i, hy i⟩ with hY
  obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal (Ideal.span (Set.range Y))
  have hY0 : Y i₀ ≠ 0 := fun h ↦
    mul_ne_zero hd0 hi₀ (by simpa [hY] using congrArg (fun t : ↥(S.integer K) ↦ (t : K)) h)
  have hgmem : Y i₀ ∈ Ideal.span (Set.range Y) := Submodule.subset_span ⟨i₀, rfl⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hg, Submodule.span_singleton_eq_bot.mpr rfl] at hgmem
    exact hY0 hgmem
  have hgK : (g : K) ≠ 0 := fun h ↦ hg0 (Subtype.ext h)
  refine ⟨(g : K)⁻¹ * d, mul_ne_zero (inv_ne_zero hgK) hd0, (Set.isPrimitive_iff _ _).mpr ⟨?_, ?_⟩⟩
  · intro i
    have hmem : Y i ∈ (↥(S.integer K) ∙ g) := by
      rw [← hg]; exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have haK : (g : K) * (a : K) = d * x i := by
      simpa [hY, Algebra.smul_def, mul_comm] using congrArg (fun t : ↥(S.integer K) ↦ (t : K)) ha
    have hval : (g : K)⁻¹ * d * x i = (a : K) := by
      have hassoc : (g : K)⁻¹ * d * x i = (g : K)⁻¹ * (d * x i) := by ring
      rw [hassoc, ← haK, ← mul_assoc, inv_mul_cancel₀ hgK, one_mul]
    rw [hval]
    exact a.2
  · have hgspan : g ∈ Ideal.span (Set.range Y) := by
      rw [hg]; exact Submodule.mem_span_singleton_self g
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ↥(S.integer K)).mp hgspan
    refine ⟨fun i ↦ (c i : K), fun i ↦ (c i).2, ?_⟩
    have hcK : ∑ i, (c i : K) * (d * x i) = (g : K) := by
      have := congrArg (fun t : ↥(S.integer K) ↦ (t : K)) hc
      simpa [hY, Algebra.smul_def] using this
    calc ∑ i, (c i : K) * ((g : K)⁻¹ * d * x i)
        = (g : K)⁻¹ * ∑ i, (c i : K) * (d * x i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 1 := by rw [hcK, inv_mul_cancel₀ hgK]

theorem NumberField.exists_finset_superset_forall_exists_mulHeight_eq
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ S' : Finset (HeightOneSpectrum (𝓞 K)), S ⊆ S' ∧
      ∀ x : ι → K, x ≠ 0 → ∃ c : K, c ≠ 0 ∧
        mulHeight x = (∏ v : InfinitePlace K, (⨆ i, v (c * x i)) ^ v.mult)
          * ∏ v ∈ S', ⨆ i, FinitePlace.mk v (c * x i) := by
  classical
  obtain ⟨T, hST, hTfin, hTprin⟩ :=
    exists_finite_superset_isPrincipalIdealRing (S : Set (HeightOneSpectrum (𝓞 K)))
      S.finite_toSet
  have hcoe : (hTfin.toFinset : Set (HeightOneSpectrum (𝓞 K))) = T := hTfin.coe_toFinset
  refine ⟨hTfin.toFinset, fun v hv ↦ by simpa [hTfin.mem_toFinset] using hST hv, fun x hx ↦ ?_⟩
  have : IsPrincipalIdealRing ↥(T.integer K) := hTprin
  obtain ⟨c, hc0, hprim⟩ := exists_isPrimitive_mul T hx
  refine ⟨c, hc0, ?_⟩
  have hsmul : mulHeight (fun i ↦ c * x i) = mulHeight x := by
    have h := Height.mulHeight_smul_eq_mulHeight (K := K) x hc0
    have he : (c • x) = fun i ↦ c * x i := by funext i; simp
    rwa [he] at h
  rw [← hsmul]
  exact mulHeight_eq_prod_of_isPrimitive hTfin.toFinset (by rwa [hcoe])

theorem NumberField.prod_apply_eq_one_of_mem_unit (S : Finset (HeightOneSpectrum (𝓞 K))) {u : Kˣ}
    (hu : u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    ((∏ v : InfinitePlace K, v (u : K) ^ v.mult) * ∏ v ∈ S, FinitePlace.mk v (u : K)) = 1 := by
  have h := NumberField.prod_abs_eq_one (K := K) (x := (u : K)) (Units.ne_zero u)
  rwa [NumberField.SUnit.finprod_apply_eq_prod (S := S) ⟨u, hu⟩] at h

example (S : Set (HeightOneSpectrum (𝓞 K))) {x : ι → K}
    (hx : ∀ i, x i ∈ S.integer K) {i₀ : ι} (h : x i₀ = 1) : S.IsPrimitive x :=
  ⟨hx, h ▸ Submodule.subset_span ⟨i₀, rfl⟩⟩

example (S : Set (HeightOneSpectrum (𝓞 K))) {u : Kˣ} (hu : u ∈ S.unit K) :
    S.IsPrimitive ![(1 : K), (u : K)] :=
  ⟨fun i ↦ by fin_cases i <;> simp [Set.mem_integer_of_mem_unit hu, one_mem],
    Submodule.subset_span ⟨0, rfl⟩⟩

example [Nonempty ι] :
    mulHeight (fun _ : ι ↦ ((2 : ℚ) : K))
      ≠ (∏ v : InfinitePlace K, (⨆ _ : ι, v ((2 : ℚ) : K)) ^ v.mult)
        * ∏ v ∈ (∅ : Finset (HeightOneSpectrum (𝓞 K))),
            ⨆ _ : ι, FinitePlace.mk v ((2 : ℚ) : K) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have h2 : ((2 : ℚ) : K) ≠ 0 := by simp
  have hlhs : mulHeight (fun _ : ι ↦ ((2 : ℚ) : K)) = 1 := by
    have he : (fun _ : ι ↦ ((2 : ℚ) : K)) = ((2 : ℚ) : K) • (1 : ι → K) := by funext i; simp
    rw [he, Height.mulHeight_smul_eq_mulHeight _ h2, Height.mulHeight_one]
  have htwo : ∀ w : InfinitePlace K, w (((2 : ℚ) : K)) = 2 := fun w ↦ by
    rw [InfinitePlace.map_ratCast, ← Rat.norm_cast_real]
    push_cast
    rw [Real.norm_eq_abs]
    norm_num
  have hrhs : ((∏ v : InfinitePlace K, (⨆ _ : ι, v ((2 : ℚ) : K)) ^ v.mult)
      * ∏ v ∈ (∅ : Finset (HeightOneSpectrum (𝓞 K))), ⨆ _ : ι, FinitePlace.mk v ((2 : ℚ) : K))
      = 2 ^ Module.finrank ℚ K := by
    rw [Finset.prod_empty, mul_one]
    calc (∏ v : InfinitePlace K, (⨆ _ : ι, v ((2 : ℚ) : K)) ^ v.mult)
        = ∏ v : InfinitePlace K, (2 : ℝ) ^ v.mult :=
          Finset.prod_congr rfl fun v _ ↦ by rw [ciSup_const, htwo v]
      _ = 2 ^ ∑ v : InfinitePlace K, v.mult := Finset.prod_pow_eq_pow_sum _ _ _
      _ = 2 ^ Module.finrank ℚ K := by rw [← totalWeight_eq_sum_mult, totalWeight_eq_finrank]
  rw [hlhs, hrhs]
  exact (one_lt_pow₀ (one_lt_two (α := ℝ)) hd.ne').ne

end Scope5
