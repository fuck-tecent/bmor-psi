import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Basic

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Units (Apache-2.0). -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone

/-- Only finitely many units lie in a fixed archimedean ball. -/
theorem finite_bounded_units (K : Type) [Field K] [NumberField K] (B : ℝ) :
    Set.Finite {u : (𝓞 K)ˣ | ∀ v, ‖emb (u : 𝓞 K) v‖ ≤ B} := by
  refine Set.Finite.of_finite_image ?_ (NumberField.Units.coe_injective K).injOn
  refine (Embeddings.finite_of_norm_le K ℂ B).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨u.val.prop, (InfinitePlace.le_iff_le _ _).mp ?_⟩
  intro v
  simpa only [emb, InfinitePlace.norm_embedding_eq] using hu v

private theorem norm_mixed_int (x : 𝓞 K) :
    mixedEmbedding.norm (mixedEmbedding K (x : K)) = (nrm x : ℝ) := by
  rw [nrm, Nat.cast_natAbs, ← Rat.cast_intCast, Int.cast_abs, Algebra.coe_norm_int,
    mixedEmbedding.norm_eq_norm]

section PID

variable [IsPrincipalIdealRing (𝓞 K)]

private theorem exists_cone_generator (I : Ideal (𝓞 K)) :
    ∃ x : 𝓞 K, spanI x = I ∧
      (x ≠ 0 → mixedEmbedding K (x : K) ∈ fundamentalCone K) := by
  let y := Submodule.IsPrincipal.generator I
  have hy : spanI y = I := Submodule.IsPrincipal.span_singleton_generator I
  by_cases h : y = 0
  · exact ⟨y, hy, fun hn => (hn h).elim⟩
  have hn : mixedEmbedding.norm (mixedEmbedding K (y : K)) ≠ 0 := by
    rw [norm_mixed_int, Nat.cast_ne_zero]
    exact mt nrm_eq_zero.mp h
  obtain ⟨u, hu⟩ := exists_unit_smul_mem hn
  refine ⟨y * (u : 𝓞 K), ?_, fun _ => ?_⟩
  · exact (Ideal.span_singleton_eq_span_singleton.mpr (show Associated y (y * (u : 𝓞 K))
      from ⟨u, rfl⟩)).symm.trans hy
  · have he : u • mixedEmbedding K (y : K) = mixedEmbedding K ((y * (u : 𝓞 K) : 𝓞 K) : K) :=
      unit_smul_eq_iff_mul_eq.mpr (mul_comm _ _)
    exact he ▸ hu

/-- Fix a generator in the fundamental cone, with zero for the zero ideal. -/
def gen (I : Ideal (𝓞 K)) : 𝓞 K := Classical.choose (exists_cone_generator I)

theorem spanI_gen (I : Ideal (𝓞 K)) : spanI (gen I) = I :=
  (Classical.choose_spec (exists_cone_generator I)).1

theorem gen_injective : Function.Injective (gen (K := K)) :=
  Function.LeftInverse.injective spanI_gen

theorem nrm_gen (I : Ideal (𝓞 K)) : nrm (gen I) = Ideal.absNorm I := by
  rw [← absNorm_spanI, spanI_gen]

theorem gen_eq_zero {I : Ideal (𝓞 K)} : gen I = 0 ↔ I = 0 := by
  rw [← spanI_eq_zero, spanI_gen]

theorem gen_ne_zero {I : Ideal (𝓞 K)} (h : I ≠ 0) : gen I ≠ 0 :=
  mt gen_eq_zero.mp h

theorem gen_span (x : 𝓞 K) : Associated (gen (spanI x)) x :=
  Ideal.span_singleton_eq_span_singleton.mp (spanI_gen _)

theorem spanI_eq_iff_exists_unit {x : 𝓞 K} {I : Ideal (𝓞 K)} :
    spanI x = I ↔ ∃ u : (𝓞 K)ˣ, x = gen I * (u : 𝓞 K) := by
  constructor
  · rintro rfl
    obtain ⟨u, hu⟩ := gen_span x
    exact ⟨u, hu.symm⟩
  · rintro ⟨u, rfl⟩
    exact (Ideal.span_singleton_eq_span_singleton.mpr (show Associated (gen I) (gen I * (u : 𝓞 K))
      from ⟨u, rfl⟩)).symm.trans (spanI_gen I)

end PID

/-- On the compact norm one slice, each individual absolute value stays
bounded and bounded away from zero. -/
private theorem slice_bound (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ fundamentalCone K, mixedEmbedding.norm x = 1 →
      ∀ v, normAtPlace v x ≤ C ∧ (normAtPlace v x)⁻¹ ≤ C := by
  let S := closure (normLeOne K) ∩ {x : mixedSpace K | mixedEmbedding.norm x = 1}
  have hS : IsCompact S := (isBounded_normLeOne K).isCompact_closure.inter_right
    (isClosed_eq (mixedEmbedding.continuous_norm K) continuous_const)
  have hbound (v : InfinitePlace K) : ∃ B : ℝ, ∀ x ∈ S,
      normAtPlace v x ≤ B ∧ (normAtPlace v x)⁻¹ ≤ B := by
    have hn : ∀ x ∈ S, normAtPlace v x ≠ 0 := by
      intro x hx
      have he : mixedEmbedding.norm x = 1 := hx.2
      exact mixedEmbedding.norm_ne_zero_iff.mp (ne_zero_of_eq_one he) v
    have hc : ContinuousOn (normAtPlace v) S := (continuous_normAtPlace v).continuousOn
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hc
    obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn (hc.inv₀ hn)
    refine ⟨max B D, fun x hx => ?_⟩
    exact ⟨((le_abs_self _).trans (hB x hx)).trans (le_max_left _ _),
      ((le_abs_self _).trans (hD x hx)).trans (le_max_right _ _)⟩
  choose C hC using hbound
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 1 B, le_max_left _ _, fun x hx he v => ?_⟩
  have hxS : x ∈ S := ⟨subset_closure (mem_normLeOne.mpr ⟨hx, he.le⟩), he⟩
  have hv : C v ≤ max 1 B := (hB (Set.mem_range_self v)).trans (le_max_right _ _)
  exact ⟨(hC v x hxS).1.trans hv, (hC v x hxS).2.trans hv⟩

private theorem cone_bound (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ fundamentalCone K, ∀ v,
      (mixedEmbedding.norm x) ^ (1 / (deg K : ℝ)) / C ≤ normAtPlace v x ∧
      normAtPlace v x ≤ C * (mixedEmbedding.norm x) ^ (1 / (deg K : ℝ)) := by
  obtain ⟨C, hC, hslice⟩ := slice_bound K
  refine ⟨C, hC, fun x hx v => ?_⟩
  let t := (mixedEmbedding.norm x) ^ (1 / (deg K : ℝ))
  have hp := norm_pos_of_mem hx
  have ht : 0 < t := Real.rpow_pos_of_pos hp _
  have ht' : t ^ deg K = mixedEmbedding.norm x := by
    rw [show t = (mixedEmbedding.norm x) ^ (deg K : ℝ)⁻¹ by rw [← one_div]]
    exact Real.rpow_inv_natCast_pow hp.le (deg_pos K).ne'
  have hy := smul_mem_of_mem hx (inv_ne_zero ht.ne')
  have he : mixedEmbedding.norm (t⁻¹ • x) = 1 := by
    rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr ht), ← deg_eq, inv_pow, ht',
      inv_mul_cancel₀ hp.ne']
  obtain ⟨hu, hl⟩ := hslice _ hy he v
  have hlow := (inv_le_iff_one_le_mul₀ (normAtPlace_pos_of_mem hy v)).mp hl
  rw [normAtPlace_smul, abs_of_pos (inv_pos.mpr ht)] at hu hlow
  constructor
  · apply (div_le_iff₀ (zero_lt_one.trans_le hC)).mpr
    calc
      t = t * 1 := (mul_one _).symm
      _ ≤ t * (C * (t⁻¹ * normAtPlace v x)) := mul_le_mul_of_nonneg_left hlow ht.le
      _ = normAtPlace v x * C := by field_simp
  · rw [mul_comm C]
    exact (inv_mul_le_iff₀ ht).mp hu

/-- The chosen generators are simultaneously comparable at every place to
the positive degree root of the ideal norm. -/
theorem gen_emb_bounds (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : Ideal (𝓞 K)) (v : InfinitePlace K),
      (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) / C ≤ ‖emb (gen I) v‖ ∧
      ‖emb (gen I) v‖ ≤ C * (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) := by
  obtain ⟨C, hC, hf⟩ := cone_bound K
  refine ⟨C, hC, fun I v => ?_⟩
  by_cases h : gen I = 0
  · have hn : Ideal.absNorm I = 0 := by rw [← nrm_gen, nrm_eq_zero]; exact h
    simp [h, hn, emb]
  · have hx := (Classical.choose_spec (exists_cone_generator I)).2 h
    have hv := hf _ hx v
    change (mixedEmbedding.norm (mixedEmbedding K (gen I : K))) ^ (1 / (deg K : ℝ)) / C ≤
      normAtPlace v (mixedEmbedding K (gen I : K)) ∧
      normAtPlace v (mixedEmbedding K (gen I : K)) ≤
        C * (mixedEmbedding.norm (mixedEmbedding K (gen I : K))) ^ (1 / (deg K : ℝ)) at hv
    rw [norm_mixed_int, nrm_gen, normAtPlace_apply] at hv
    simpa only [emb, InfinitePlace.norm_embedding_eq] using hv

/-- Act by a single unit to balance all nonzero components of an
archimedean vector. Only their absolute values enter this assertion. -/
theorem balance_arch (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : Arch K, (∀ v, x v ≠ 0) →
      ∃ ε : (𝓞 K)ˣ, ∀ i j,
        ‖emb (ε : 𝓞 K) i * x i‖ ≤ C * ‖emb (ε : 𝓞 K) j * x j‖ := by
  obtain ⟨C, hC, hf⟩ := cone_bound K
  refine ⟨C * C, one_le_mul_of_one_le_of_one_le hC hC, fun x hx => ?_⟩
  let y : mixedSpace K := mixedSpaceOfRealSpace fun v => ‖x v‖
  have hy (v : InfinitePlace K) : normAtPlace v y = ‖x v‖ :=
    normAtPlace_mixedSpaceOfRealSpace (x := fun w => ‖x w‖) (norm_nonneg _)
  have hn : mixedEmbedding.norm y ≠ 0 := by
    rw [mixedEmbedding.norm_ne_zero_iff]
    intro v
    rw [hy]
    exact norm_ne_zero_iff.mpr (hx v)
  obtain ⟨ε, hε⟩ := exists_unit_smul_mem hn
  have he (v : InfinitePlace K) :
      ‖emb (ε : 𝓞 K) v * x v‖ = normAtPlace v (ε • y) := by
    rw [unitSMul_smul, map_mul, hy, normAtPlace_apply, norm_mul, emb,
      InfinitePlace.norm_embedding_eq]
  refine ⟨ε, fun i j => ?_⟩
  rw [he, he, mul_assoc]
  have hCp := zero_lt_one.trans_le hC
  refine (hf _ hε i).2.trans (mul_le_mul_of_nonneg_left ?_ hCp.le)
  rw [mul_comm]
  exact (div_le_iff₀ hCp).mp (hf _ hε j).1

end CMGold
end
