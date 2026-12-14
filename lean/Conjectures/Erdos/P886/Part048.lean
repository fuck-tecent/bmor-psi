import Conjectures.Erdos.P886.Part047

-- Arithmetic work from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Adapted to 4.36.0, using parts of the port at goldbach-proofs 4c30c74f242f249bc362662202547678ec81e5d3.
-- Short intervals application by Peilin Liu with OpenAI Codex.
-- Apache License, Version 2.0. Full sources and credits appear in P886.

-- OAI.NumberTheory.Transcendence.Arith.Local.Unramified
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Topology
variable {p : ℕ} [Fact p.Prime]
namespace IsGeoFrob
variable {g : GQp p} {q : ℕ}
theorem inv_apply (hg : IsGeoFrob g q) (x : Qpbar p) (hx : ‖x‖ ≤ 1) :
    ‖g⁻¹ x - x ^ q‖ < 1 := by
  rw [norm_sub_rev]
  simpa using hg (g⁻¹ x) (by simpa)
theorem root (hg : IsGeoFrob g q) {x : Qpbar p} {n : ℕ}
    (hn : ¬ p ∣ n) (hx : x ^ n = 1) : g⁻¹ x = x ^ q :=
  eq_of_pow_eq_one hn (by rw [← map_pow, hx, map_one])
    (by rw [pow_right_comm, hx, one_pow])
    (hg.inv_apply x (norm_one_of_pow_one hx (fun h => hn (h.symm ▸ dvd_zero p))).le)
theorem cp (hg : IsGeoFrob g q) (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖(g • x) ^ q - x‖ < 1 := by
  let ι := algebraMap (Qpbar p) ℂ_[p]
  have hd : DenseRange (algebraMap (integers (Qpbar p)) (integers ℂ_[p])) :=
    denseRange_algebraMap_int UniformSpace.Completion.denseRange_coe
  refine hd.induction_on (p := fun y => ‖(g • (y : ℂ_[p])) ^ q - y‖ < 1)
    ⟨x, hx⟩ ?_ ?_
  · simp only [← dist_zero_right]
    change IsClosed ((fun y : integers ℂ_[p] => (g • (y : ℂ_[p])) ^ q - y) ⁻¹' Metric.ball 0 1)
    exact (IsUltrametricDist.isClosed_ball ..).preimage (((continuous_subtype_val.const_smul g).pow q).sub continuous_subtype_val)
  · intro y
    change ‖(g • ι y) ^ q - ι y‖ < _
    rw [← algebraMap_gqp_apply, ← map_pow, ← map_sub, norm_algebraMap']
    exact hg _ y.prop
theorem cp_inv (hg : IsGeoFrob g q) (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖g⁻¹ • x - x ^ q‖ < 1 := by
  rw [norm_sub_rev]
  simpa using hg.cp (g⁻¹ • x) (by simpa)
theorem root_cp (hg : IsGeoFrob g q) {x : ℂ_[p]} {n : ℕ}
    (hn : ¬ p ∣ n) (hx : x ^ n = 1) : g⁻¹ • x = x ^ q :=
  eq_of_pow_eq_one hn (by rw [← smul_pow', hx, smul_one])
    (by rw [pow_right_comm, hx, one_pow])
    (hg.cp_inv x (norm_one_of_pow_one hx (fun h => hn (h.symm ▸ dvd_zero p))).le)
end IsGeoFrob
theorem root_mem_unram {x : Qpbar p} {n : ℕ} (hn : ¬ p ∣ n) (hx : x ^ n = 1) :
    x ∈ unram p :=
  (mem_unram p).mpr fun g hg => by
    simpa using (isGeoFrob_one.mpr ((inertia p).inv_mem hg)).root hn hx
section Norm
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
theorem UnramNorm.dvd_of_lt_one (h : UnramNorm p K) {x : integers K} (hx : ‖x‖ < 1) :
    (p : integers K) ∣ x := by
  rwa [← Ideal.mem_span_singleton, ← h.maximalIdeal_eq, mem_maximalIdeal_iff_norm]
variable [FiniteDimensional ℚ_[p] K]
theorem UnramNorm.exists_generator (h : UnramNorm p K) :
    ∃ (n : ℕ) (z : integers K),
      ¬p ∣ n ∧ z ^ n = 1 ∧ Algebra.adjoin ℤ_[p] {z} = ⊤ := by
  have := FiniteDimensional.proper ℚ_[p] K
  have : Finite (res K) := Module.finite_of_finite (res ℚ_[p])
  obtain ⟨a, ha⟩ := IsCyclic.exists_monoid_generator (α := (res K)ˣ)
  obtain ⟨n, z, hn, hz, he⟩ := exists_teich_res p a.ne_zero
  let S := Algebra.adjoin ℤ_[p] {z}
  refine ⟨n, z, hn, hz, top_unique ?_⟩
  change ⊤ ≤ S.toSubmodule
  refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (maximalIdeal_le_jacobson _) ?_
  intro x _
  obtain ⟨y, hy, he⟩ : ∃ y ∈ S, residue _ y = residue _ x := by
    by_cases hx : residue _ x = 0
    · exact ⟨0, S.zero_mem, by rw [hx, map_zero]⟩
    obtain ⟨k, hk⟩ := ha (Units.mk0 _ hx)
    refine ⟨z ^ k, S.pow_mem (Algebra.self_mem_adjoin_singleton ℤ_[p] _) _, ?_⟩
    rw [map_pow, he]
    exact congrArg Units.val hk
  refine Submodule.mem_sup.mpr ⟨y, hy, x - y, ?_, add_sub_cancel ..⟩
  obtain ⟨b, hb⟩ := h.dvd_of_lt_one (residue_eq_iff_norm.mp he.symm)
  rw [hb, ← map_natCast (algebraMap ℤ_[p] (integers K)), ← Algebra.smul_def]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _
end Norm
section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
  [Algebra.IsAlgebraic ℚ_[p] K]
variable (p) in
theorem exists_finite_int_cover
    (S : Set (integers K)) (hS : S.Finite) :
    ∃ F : IntermediateField ℚ_[p] K, FiniteDimensional ℚ_[p] F ∧
      S ⊆ Set.range (algebraMap (integers F) (integers K)) := by
  let T := Subtype.val '' S
  let F := adjoin ℚ_[p] T
  have : Finite T := hS.image _
  refine ⟨F, finiteDimensional_adjoin (fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral), ?_⟩
  intro x hx
  exact ⟨⟨⟨x, subset_adjoin ℚ_[p] T ⟨x, hx, rfl⟩⟩, x.prop⟩, rfl⟩
theorem UnramNorm.exists_adjoin_cover (h : UnramNorm p K)
    (S : Set (integers K)) (hS : S.Finite) :
    ∃ (n : ℕ) (z : integers K),
      ¬p ∣ n ∧ z ^ n = 1 ∧ S ⊆ Algebra.adjoin ℤ_[p] {z} := by
  obtain ⟨F, hF, hs⟩ := exists_finite_int_cover p S hS
  obtain ⟨n, z, hn, hz, he⟩ := (h.of_extension (K := F)).exists_generator
  let f := IsScalarTower.toAlgHom ℤ_[p] (integers F) (integers K)
  refine ⟨n, f z, hn, by rw [← map_pow, hz, map_one], ?_⟩
  intro x hx
  obtain ⟨y, rfl⟩ := hs hx
  have hl : ⊤ ≤ (Algebra.adjoin ℤ_[p] {f z}).comap f := by
    rw [← he]
    exact Algebra.adjoin_le <| Set.singleton_subset_iff.mpr
      (Algebra.self_mem_adjoin_singleton ℤ_[p] (f z))
  exact hl (show y ∈ (⊤ : Subalgebra ℤ_[p] (integers F)) by trivial)
end
variable {F : IntermediateField ℚ_[p] (Qpbar p)}
theorem UnramNorm.le_unram (h : UnramNorm p F) : F ≤ unram p := by
  let i := IsScalarTower.toAlgHom ℤ_[p] (integers F) (Qpbar p)
  let U := ((unram p).toSubalgebra.restrictScalars ℤ_[p]).comap i
  have hu (x : integers F) : i x ∈ unram p := by
    obtain ⟨n, z, hn, hz, hs⟩ := h.exists_adjoin_cover {x} (Set.finite_singleton x)
    have le : Algebra.adjoin ℤ_[p] {z} ≤ U := by
      refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
      change i z ∈ unram p
      exact root_mem_unram hn (by rw [← map_pow, hz, map_one])
    exact le (hs rfl)
  intro x hx
  obtain ⟨a, b, _, he⟩ := IsFractionRing.div_surjective (integers F) (⟨x, hx⟩ : F)
  have he' : i a / i b = x := congrArg Subtype.val he
  rw [← he']
  exact (unram p).div_mem (hu a) (hu b)
theorem le_unram_iff :
    F ≤ unram p ↔ inertia p ≤ F.fixingSubgroup :=
  IntermediateField.le_iff_le ..
theorem le_unram_iff_finrank_res [FiniteDimensional ℚ_[p] F] :
    F ≤ unram p ↔ Module.finrank (res ℚ_[p]) (res F) = Module.finrank ℚ_[p] F := by
  rw [le_unram_iff, ← Subgroup.relIndex_eq_one, ← relIndex_inertia_mul_finrank,
    eq_comm (b := _ * _), mul_eq_right₀ Module.finrank_pos.ne']
variable (p) in
theorem unramNorm_unram : UnramNorm p (unram p) := by
  intro x hx
  let F := ℚ_[p]⟮(x : Qpbar p)⟯
  have le : F ≤ unram p := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.prop)
  have : FiniteDimensional ℚ_[p] F :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  have h := unramNorm_of_finrank_res (le_unram_iff_finrank_res.mp le)
  let y : F := ⟨x, mem_adjoin_simple_self ℚ_[p] (x : Qpbar p)⟩
  change ∃ n : ℤ, ‖y‖ = _
  exact h y (fun he => hx (Subtype.ext (congrArg (fun z : F => z.val) he)))
theorem unramNorm_iff : UnramNorm p F ↔ F ≤ unram p := by
  refine ⟨UnramNorm.le_unram, fun h => ?_⟩
  let := inclusionAlgebra h
  exact (unramNorm_unram p).of_extension
theorem localField_le_unram (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p) :
    localField K ι ≤ unram p ↔ inertia p ≤ localGal K ι := by
  rw [le_unram_iff, fixingSubgroup_localField]
theorem eventually_localField_le_unram (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, localField K ι ≤ unram p :=
  (eventually_inertia_le K).mono fun _ h ι => (localField_le_unram ..).mpr (h ι)
theorem eventually_mem_unram (x : qbar) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, ι x ∈ unram p := by
  let K := ℚ⟮(x : ℂ)⟯
  have : FiniteDimensional ℚ K :=
    adjoin.finiteDimensional (mem_algebraicClosure_iff.mp x.prop).isIntegral
  have : NumberField K := NumberField.of_module_finite ℚ _
  exact (eventually_localField_le_unram K).mono fun _ h ι =>
    h ι (emb_mem_localField K ι x (mem_adjoin_simple_self ℚ (x : ℂ)))
omit [Fact p.Prime] in
theorem UnramNorm.le_zpow {K : Type*} [NormedField K] (h : UnramNorm p K)
    (hp : 1 < p) {x : K} (n : ℤ) (hx : ‖x‖ < (p : ℝ) ^ (n + 1)) :
    ‖x‖ ≤ (p : ℝ) ^ n := by
  obtain rfl | h0 := eq_or_ne x 0
  · rw [norm_zero]
    positivity
  obtain ⟨m, hm⟩ := h x h0
  have hp : 1 < (p : ℝ) := by exact_mod_cast hp
  rw [hm, zpow_lt_zpow_iff_right₀ hp] at hx
  rw [hm, zpow_le_zpow_iff_right₀ hp]
  omega
theorem norm_le_zpow_of_mem_unram {x : Qpbar p} (h : x ∈ unram p)
    (n : ℤ) (hx : ‖x‖ < (p : ℝ) ^ (n + 1)) :
    ‖x‖ ≤ (p : ℝ) ^ n :=
  (unramNorm_unram p).le_zpow (Fact.out : p.Prime).one_lt (x := ⟨x, h⟩) n hx
theorem residueAction_comm (g h : GQp p) :
    residueAction p g * residueAction p h = residueAction p h * residueAction p g := by
  obtain ⟨f, hf⟩ := exists_geoFrob p
  let ρ := residueAction p
  have hcomm : Commute (ρ f) (ρ h) := by
    have hh := hf.inv_mul_mem_inertia (hf.conj h)
    rw [← ker_residueAction, MonoidHom.mem_ker] at hh
    change ρ _ = 1 at hh
    rwa [map_mul, map_mul, map_mul, map_inv, map_inv,
      inv_mul_eq_one, eq_mul_inv_iff_mul_eq] at hh
  refine closure_minimal ?_ (isClosed_eq
    ((continuous_residueAction p).mul continuous_const)
    (continuous_const.mul (continuous_residueAction p))) (unram_factor_dense hf g)
  rintro _ ⟨n, i, hi, rfl⟩
  rw [← ker_residueAction, MonoidHom.mem_ker] at hi
  change residueAction p (_ * _) * _ = _ * residueAction p (_ * _)
  rw [map_mul, map_pow, hi, mul_one]
  exact hcomm.pow_left n
theorem isGalois_of_le_unram (h : F ≤ unram p) : IsGalois ℚ_[p] F := by
  refine (InfiniteGalois.normal_iff_isGalois _).mp ⟨fun g hg σ => ?_⟩
  have hm : g⁻¹ * (σ * g * σ⁻¹) ∈ inertia p := by
    rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv,
      map_inv, residueAction_comm σ g, mul_inv_cancel_right, inv_mul_cancel]
  rw [← mul_inv_cancel_left g (σ * _ * _)]
  exact mul_mem hg (le_unram_iff.mp h hm)
variable (p)
theorem surjective_res_unram :
    Function.Surjective (algebraMap (res (unram p)) (res (Qpbar p))) := by
  intro x
  apply (mem_residueImage _).mp
  rw [residueImage_eq_fixedField, fixingSubgroup_unram, mem_fixedField_iff]
  rintro _ ⟨g, hg, rfl⟩
  exact mem_inertia.mp hg x
instance : IsAlgClosed (res (unram p)) :=
  IsAlgClosed.of_ringEquiv _ _
    (RingEquiv.ofBijective _ ⟨(algebraMap _ _).injective, surjective_res_unram p⟩).symm
instance : IsAlgClosed (res (completedUnram p)) :=
  IsAlgClosed.of_ringEquiv _ _
    (RingEquiv.ofBijective (algebraMap (res (unram p)) (res (completedUnram p)))
      ⟨(algebraMap (res (unram p)) (res (completedUnram p))).injective,
      surjective_algebraMap_res (denseRange_completed (unram p))⟩)
theorem surjective_res_unram_cp :
    Function.Surjective (algebraMap (res (unram p)) (res ℂ_[p])) := by
  rw [IsScalarTower.algebraMap_eq _ (res (Qpbar p)), RingHom.coe_comp]
  exact Function.Surjective.comp
    (surjective_algebraMap_res (K := Qpbar p) (L := ℂ_[p])
      UniformSpace.Completion.denseRange_coe)
    (surjective_res_unram p)
theorem surjective_res_completedUnram :
    Function.Surjective (algebraMap (res (completedUnram p)) (res ℂ_[p])) := by
  intro x
  obtain ⟨y, rfl⟩ := surjective_res_unram_cp p x
  exact ⟨_, (IsScalarTower.algebraMap_apply _ (res (completedUnram p)) _ y).symm⟩
instance : IsDiscreteValuationRing (integers (unram p)) :=
  (unramNorm_unram p).dvr
theorem unramNorm_completedUnram : UnramNorm p (completedUnram p) :=
  (unramNorm_unram p).of_dense (denseRange_completed _)
instance : IsDiscreteValuationRing (integers (completedUnram p)) :=
  (unramNorm_completedUnram p).dvr
variable {p} {q : ℕ} {g : GQp p}
theorem IsGeoFrob.dvd_unram (hg : IsGeoFrob g q) (x : integers (unram p)) :
    (p : integers (unram p)) ∣ g⁻¹ • x - x ^ q :=
  (unramNorm_unram p).dvd_of_lt_one (hg.inv_apply x x.prop)
theorem IsGeoFrob.dvd_completedUnram (hg : IsGeoFrob g q) (x : integers (completedUnram p)) :
    (p : integers (completedUnram p)) ∣ g⁻¹ • x - x ^ q :=
  (unramNorm_completedUnram p).dvd_of_lt_one (hg.cp_inv x x.prop)
theorem smul_unram_of_mem_inertia (hg : g ∈ inertia p) (x : unram p) :
    g • x = x := Subtype.ext ((mem_unram p).mp x.prop g hg)
theorem smul_completedUnram_of_mem_inertia (hg : g ∈ inertia p)
    (x : completedUnram p) : g • x = x := by
  refine (denseRange_completed (unram p)).induction_on x
    (isClosed_eq (continuous_const_smul g) continuous_id) fun y => ?_
  rw [← algebraMap_completed_smul, smul_unram_of_mem_inertia hg]
theorem smul_unram_int_of_mem_inertia (hg : g ∈ inertia p)
    (x : integers (unram p)) : g • x = x :=
  Subtype.ext (smul_unram_of_mem_inertia hg x)
theorem smul_completedUnram_int_of_mem_inertia (hg : g ∈ inertia p)
    (x : integers (completedUnram p)) : g • x = x :=
  Subtype.ext (smul_completedUnram_of_mem_inertia hg x)
end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

-- OAI.NumberTheory.Transcendence.Arith.Geometry.HermiteProof
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real
open Module (Basis finrank)
open scoped Classical
namespace Hermite
open NumberField Local Polynomial Filter
open scoped IntermediateField
variable {K : Type} [Field K] [NumberField K]
private abbrev dual (K : Type) [Field K] [NumberField K] : FracIdeal K :=
  FractionalIdeal.dual ℤ ℚ 1
private lemma dual_trace_le {x : K} (hx : x ∈ dual K) (p : ℕ) [Fact p.Prime] :
    ‖∑ σ : K →ₐ[ℚ] Qpbar p, σ x‖ ≤ 1 := by
  have h := (FractionalIdeal.mem_dual (by exact one_ne_zero)).mp hx 1 (by simp)
  rw [Algebra.traceForm_apply, mul_one] at h
  obtain ⟨z, hz⟩ := h
  rw [← trace_eq_sum_embeddings, ← hz, ← IsScalarTower.algebraMap_apply,
    eq_intCast]
  exact IsUltrametricDist.norm_intCast_le_one _ _
lemma dual_small {w : K} (hw : w ∈ FractionalIdeal.dual ℤ ℚ (1 : FracIdeal K))
    (p k : ℕ) [Fact p.Prime] (τ : K →ₐ[ℚ] Qpbar p)
    (h : finrank ℚ K < p^k) :
    ‖τ w‖ < (p : ℝ)^k := by
  by_contra! hlarge
  let v (σ : K →ₐ[ℚ] Qpbar p) := (PPlace.ofHom p σ.toRingHom).val
  let z (u : FinPlace K) : K := if u = v τ then ((p : K)^k)⁻¹ else 0
  have hz (u : FinPlace K) :
      ‖algebraMap K u.place.Completion (z u)‖ ≤ u.radius (dual K) := by
    unfold z
    split
    · subst u
      rw [Place.norm_algebraMap]
      refine le_trans ?_ ((v τ).abv_le_radius hw)
      simp [v, norm_p, inv_pow]
      exact hlarge
    · simpa using u.radius_nonneg (dual K)
  obtain ⟨x, hx, hx'⟩ := FinPlace.approx_fracIdeal
    (by exact FractionalIdeal.dual_ne_zero _ _ one_ne_zero) _ hz
    (Set.finite_range v) (fun _ _ ↦ zero_lt_one)
  have H : ‖∑ σ : K →ₐ[ℚ] Qpbar p, σ (z (v σ))‖ ≤ 1 := by
    rw [← sub_add_cancel (∑ σ : K →ₐ[ℚ] Qpbar p, σ (z (v σ))) (∑ σ : K →ₐ[ℚ] Qpbar p, σ x)]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ (dual_trace_le hx p))
    rw [norm_sub_rev, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun σ _ ↦ ?_)
    rw [← map_sub]
    have ht := (hx' (v σ) (Set.mem_range_self σ)).le
    rw [← map_sub, Place.norm_algebraMap] at ht
    simpa [v] using ht
  let m := Finset.card {σ | v σ = v τ}
  simp only [z, apply_ite, map_inv₀, map_pow, map_natCast, map_zero,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at H
  have hm : 0 < m := Finset.card_pos.mpr ⟨τ, by simp⟩
  have hm' : m ≤ finrank ℚ K := (Finset.card_le_univ _).trans (AlgHom.card ..).le
  have hp := Fact.out (p := p.Prime)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  apply (hm'.trans_lt h).not_ge
  apply Nat.le_of_dvd hm
  rw [← Int.natCast_dvd_natCast, Nat.cast_pow,
    ← Padic.norm_int_le_pow_iff_dvd, ← norm_algebraMap' (Qpbar p),
    Int.cast_natCast, map_natCast, zpow_neg, zpow_natCast]
  rw [← div_eq_mul_inv, norm_div, norm_pow, norm_p p, inv_pow,
    div_le_one (by positivity)] at H
  exact H
variable {b d : ℕ}
private def Clean (b : ℕ) (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (p : Nat.Primes), b < p.val → ∀ (τ : K →ₐ[ℚ] Qpbar p) (x), τ x ∈ unram p
private lemma integral_multiple (h : Clean b K) (hK : finrank ℚ K ≤ d)
    {w} (hw : w ∈ dual K) :
    IsIntegral ℤ (↑((b + d + 4).factorial ^ d) * w : K) := by
  rw [FinPlace.isIntegral_iff]
  intro v
  let p := v.resPrime
  let a : PPlace K p.val := ⟨v, rfl⟩
  let τ : K →ₐ[ℚ] Qpbar p := a.embedding.toRatAlgHom
  rw [show v = a.val from rfl, ← a.norm_embedding, map_mul, map_natCast, norm_mul]
  by_cases he : p.val ≤ b + d + 4
  · have hp := p.property
    have hp' : 0 < (p.val : ℝ) := by exact_mod_cast hp.pos
    have hd : finrank ℚ K < p.val^d :=
      hK.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _))
    obtain ⟨z, hz⟩ := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos he) d
    rw [hz, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_p p.val, inv_pow]
    calc
      _ ≤ ((p.val : ℝ)^d)⁻¹ * 1 * (p.val : ℝ)^d := by
        gcongr
        · exact IsUltrametricDist.norm_natCast_le_one _ _
        · exact (dual_small hw _ _ τ hd).le
      _ = 1 := by field_simp
  · refine (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans ?_
    have hs := dual_small hw _ 1 τ (by rw [pow_one]; omega)
    have hl := norm_le_zpow_of_mem_unram (h p (by omega) τ w) 0 (by simpa using hs)
    exact hl.trans (zpow_zero _).le
private lemma discr_le (h : Clean b K) (hK : finrank ℚ K ≤ d) :
    (discr K).natAbs ≤ (b + d + 4).factorial ^ (d * d) := by
  let N := (b + d + 4).factorial ^ d
  have hmem : (N : K) ∈ (differentIdeal ℤ (𝓞 K) : FracIdeal K) := by
    rw [coeIdeal_differentIdeal ℤ ℚ,
      FractionalIdeal.mem_inv_iff (FractionalIdeal.dual_ne_zero ℤ ℚ
        (show (1 : FracIdeal K) ≠ 0 from one_ne_zero))]
    intro w hw
    rw [FractionalIdeal.mem_one_iff]
    exact ⟨⟨_, integral_multiple h hK hw⟩, rfl⟩
  obtain ⟨z, hz, he⟩ := (FractionalIdeal.mem_coeIdeal _).mp hmem
  replace he : z = (N : 𝓞 K) := Subtype.ext (he.trans (map_natCast (algebraMap (𝓞 K) K) N).symm)
  subst z
  have hd := Ideal.absNorm_dvd_norm_of_mem hz
  rw [absNorm_differentIdeal K, Algebra.norm_natCast, NumberField.RingOfIntegers.rank,
    ← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
  rw [pow_mul]
  have hN : 0 < N := pow_pos (Nat.factorial_pos _) _
  exact (Nat.le_of_dvd (pow_pos hN _) hd).trans (Nat.pow_le_pow_right hN hK)
open mixedEmbedding InfinitePlace
open scoped NNReal ENNReal
private lemma minkowski_upper {N : ℕ} (hK : finrank ℚ K ≤ d)
    (hdisc : (discr K).natAbs ≤ N) :
    minkowskiBound K 1 ≤ N * (2 : ℝ≥0∞)^d := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
    mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis]
  refine mul_le_mul' ((mul_le_of_le_one_left' ?_).trans ?_) (by gcongr; norm_num)
  · exact pow_le_one₀ (by positivity) (by simp)
  rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, NNReal.sqrt_le_iff_le_sq]
  have he : ‖discr K‖₊ = ((discr K).natAbs : ℝ≥0) := by
    ext; simp [Int.norm_eq_abs]
  rw [he, ← Nat.cast_pow, Nat.cast_le]
  exact hdisc.trans (Nat.le_self_pow (by decide) _)
private lemma primitive_of_minkowski_lt {B : ℝ≥0}
    (h : minkowskiBound K 1 < (B : ℝ≥0∞)) :
    ∃ a : 𝓞 K, ℚ⟮(a : K)⟯ = ⊤ ∧ ∀ w : InfinitePlace K, w a ≤ (B : ℝ) + 1 := by
  obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
  by_cases hv : v.IsReal
  · obtain ⟨a, ha, ha'⟩ := exists_primitive_element_lt_of_isReal K hv
      (h.trans_le (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLTFactor K)))
    exact ⟨a, ha, fun w ↦ (ha' w).le.trans (by simp)⟩
  · obtain ⟨a, ha, ha'⟩ := exists_primitive_element_lt_of_isComplex K
      (not_isReal_iff_isComplex.mp hv)
      (h.trans_le (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLT'Factor K)))
    exact ⟨a, ha, fun w ↦ (ha' w).le.trans (Real.sqrt_le_iff.mpr
      ⟨by positivity, by linarith [B.coe_nonneg]⟩)⟩
private lemma primitive (h : Clean b K) (hK : finrank ℚ K ≤ d) :
    ∃ x : K, ℚ⟮x⟯ = ⊤ ∧ ∃ f : Polynomial ℤ,
      f.Monic ∧ f.natDegree ≤ d ∧ (∀ i, (f.coeff i).natAbs ≤ hermiteBound b d) ∧
      aeval x f = 0 := by
  let r := (b + d + 4).factorial
  have hr : 2 ≤ r := (Nat.self_le_factorial _).trans' (by omega)
  have hr1 : 1 ≤ r := by omega
  have hm : minkowskiBound K 1 ≤ ((r^(d*d+d) : ℕ) : ℝ≥0∞) := by
    apply (minkowski_upper hK (discr_le h hK)).trans
    rw [pow_add, Nat.cast_mul, Nat.cast_pow r d]
    gcongr
    exact_mod_cast hr
  obtain ⟨a, ha, ha'⟩ := primitive_of_minkowski_lt
    (B := ((r^(d*d+d+1) : ℕ) : ℝ≥0))
    (hm.trans_lt (by rw [ENNReal.coe_natCast, Nat.cast_lt]
                     exact Nat.pow_lt_pow_right (by omega) (by omega)))
  have hi := a.isIntegral_coe
  let B := r^(d*d+d+2)
  have hb : ∀ w : InfinitePlace K, w a ≤ (B : ℝ) := fun w ↦
    (ha' w).trans (by
      rw [NNReal.coe_natCast, ← Nat.cast_add_one, Nat.cast_le]
      exact Nat.succ_le_of_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
  have hpoly := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  refine ⟨a, ha, minpoly ℤ (a : K), minpoly.monic hi, ?_, ?_, minpoly.aeval ..⟩
  · rw [Field.primitive_element_iff_minpoly_natDegree_eq,
      hpoly, (minpoly.monic hi).natDegree_map] at ha
    exact ha.trans_le hK
  · intro i
    have hc := Embeddings.coeff_bdd_of_norm_le ((le_iff_le _ _).mp hb) i
    have hB : 1 ≤ B := one_le_pow₀ hr1
    rw [hpoly, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs,
      ← Int.cast_abs, ← Nat.cast_natAbs, max_eq_left (show (1 : ℝ) ≤ B by exact_mod_cast hB),
      ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le] at hc
    apply hc.trans
    calc
      _ ≤ B^d * r^d := by
        gcongr
        exact (Nat.choose_le_two_pow ..).trans (by gcongr)
      _ ≤ r ^ ((d+4)^4) := by
        unfold B
        rw [← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right hr1
        ring_nf
        omega
open IntermediateField
private def GoodSubgroup (b d : ℕ) (H : Subgroup GQ) : Prop :=
  IsOpen (H : Set GQ) ∧ H.index ≤ d ∧
    ∀ (p : Nat.Primes), b < p.val → ∀ (ι : qbar →+* Qpbar p),
      ∀ g ∈ inertia p, resQ ι g ∈ H
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
private lemma bounded' (H : Subgroup GQ) (h : GoodSubgroup b d H) :
    ∃ (f : Polynomial ℤ) (x : qbar), f.Monic ∧ f.natDegree ≤ d ∧
      (∀ i, (f.coeff i).natAbs ≤ hermiteBound b d) ∧ aeval x f = 0 ∧
      ∀ σ : GQ, σ x = x ↔ σ ∈ H := by
  let L := fixedField H
  have he : L.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen h.1⟩
  have : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h.1)
  have : NumberField L := .mk
  have hd : finrank ℚ L ≤ d :=
    (finrank_eq_fixingSubgroup_index (E' := qbar) L).trans_le (by rw [he]; exact h.2.1)
  have hc : Clean b L := by
    intro p hp τ x
    let := τ.toRingHom.toAlgebra
    let i : qbar →ₐ[L] Qpbar p := IsAlgClosed.lift
    have hx : i.toRingHom x.val = τ x := i.commutes x
    rw [mem_unram, ← hx]
    intro g hg
    rw [← resQ_apply, (mem_fixedField_iff ..).mp x.prop _ (h.2.2 p hp _ g hg)]
  obtain ⟨x, hgen, f, hm, hd', hb, hx⟩ := primitive hc hd
  refine ⟨f, x.val, hm, hd', hb, (aeval_algebraMap_eq_zero_iff qbar x f).mpr hx, fun σ ↦ ?_⟩
  refine ⟨fun hσ ↦ ?_, (mem_fixedField_iff ..).mp x.prop σ⟩
  rw [← he, L.mem_fixingSubgroup_iff]
  intro y hy
  have hy' : (⟨y, hy⟩ : L) ∈ ℚ⟮x⟯ := by rw [hgen]; trivial
  let i := L.val.comp ℚ⟮x⟯.val
  have hi : σ.toAlgHom.comp i = i := adjoin_algHom_ext ℚ (by rintro _ rfl; exact hσ)
  exact DFunLike.congr_fun hi ⟨_, hy'⟩
private lemma finite_good (b d : ℕ) : {H | GoodSubgroup b d H}.Finite := by
  let B := (hermiteBound b d : ℤ)
  refine ((bUnion_roots_finite (algebraMap ℤ qbar) d (Set.finite_Icc (-B) B)).image
    (MulAction.stabilizer GQ)).subset ?_
  intro H h
  obtain ⟨f, x, hm, hd, hb, hx, he⟩ := bounded' H h
  refine ⟨x, Set.mem_iUnion₂.mpr ⟨f, ⟨hd, fun i ↦ ?_⟩, ?_⟩,
    Subgroup.ext (fun σ ↦ he σ)⟩
  · rw [Set.mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (hb i)
  · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (hm.map _).ne_zero,
      IsRoot, eval_map, ← aeval_def]
    exact hx
theorem assemblyStep : Hermite where
  bounded _ _ H hH hi hun := bounded' H ⟨hH, hi, hun⟩
  finite K _ b d := by
    obtain ⟨B, hB⟩ := (((eventually_cofinite.mp (eventually_inertia_le K)).image
      (fun p : Nat.Primes ↦ p.val)).bddAbove)
    let U := GK K
    refine ((finite_good (max B b) (d * U.index)).image
      (fun H ↦ H.subgroupOf U)).subset ?_
    rintro H ⟨hH, hi, hun⟩
    refine ⟨H.map U.subtype, ⟨?_, ?_, ?_⟩,
      Subgroup.comap_map_eq_self_of_injective U.subtype_injective H⟩
    · exact (isOpen_GK K).isOpenMap_subtype_val _ hH
    · rw [Subgroup.index_map_subtype]
      exact Nat.mul_le_mul_right _ hi
    · intro p hp ι g hg
      have he : ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
        by_contra hc
        have : p.val ≤ B := hB ⟨p, hc, rfl⟩
        omega
      exact ⟨_, hun p (by omega) ι ⟨g, he ι hg⟩ hg, rfl⟩
end Hermite
end OAI.NumberTheory.Transcendence.Arith
end
end

-- OAI.NumberTheory.Transcendence.Exponential.RR.FieldSpanningCost
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.RR.K
open Arith GoN Metric MeasureTheory Real Module
namespace SpanCost
lemma prodMin_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {n} (hn : finrank ℝ E = n)
    (hμ : ∀ r : ℝ, 0 < r → r ^ n ≤ μ.real (closedBall 0 r)) :
    prodMin L n ≤ 8 ^ n * ZLattice.covolume L μ := by
  subst n
  let r := GoN.radius L (finrank ℝ E) + 1
  have hr : GoN.radius L (finrank ℝ E) < r := lt_add_one _
  have hp : 0 < profile L r := Finset.prod_pos (fun _ _ => by positivity)
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [profile_mul L rfl hr.le, ← mul_assoc, mul_comm _ (8 ^ _)]
  refine (hμ r ((radius_nonneg ..).trans_lt hr)).trans ?_
  refine (measure_compare L μ rfl (s := closedBall 0 r) (t := closedBall 0 (2*r))
    isBounded_closedBall (fun x hx y hy => (dist_triangle y x 0).trans (by
      rw [mem_closedBall] at hx hy; linarith))).1.trans
        (mul_le_mul_of_nonneg_right ?_ (ZLattice.covolume_pos L μ).le)
  refine (card_le L (2*r)).trans (le_trans ?_ (profile_scale L (by norm_num) le_rfl r))
  simp_rw [← mul_div_assoc, ← mul_assoc, show (2 : ℝ) * 2 * 2 = 8 by norm_num]
  exact le_rfl
open NumberField
open mixedEmbedding
open scoped NNReal Classical
variable (K : Type*) [Field K] [NumberField K]
lemma body_eq (r : ℝ≥0) (hr : 0 < (r : ℝ)) :
    convexBodyLT K (fun _ => r) = ball 0 (r : ℝ) := by
  rw [Prod.mk_zero_zero.symm, ← ball_prod_same, ball_pi _ hr, ball_pi _ hr]
  rfl
lemma vol (r : ℝ) (hr : 0 < r) :
    r ^ (Module.finrank ℚ K) ≤ volume.real (closedBall (0 : mixedSpace K) r) := by
  refine le_trans ?_ (measureReal_mono ball_subset_closedBall
    (isCompact_closedBall _ _).measure_lt_top.ne)
  have hb : convexBodyLT K (fun _ => ⟨r,hr.le⟩) = ball 0 r := body_eq K _ hr
  erw [measureReal_def, ← hb, convexBodyLT_volume,
    Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_pow]
  exact le_mul_of_one_le_left (by positivity) (one_le_convexBodyLTFactor K)
lemma touch (b : Basis (Fin (Module.finrank ℚ K)) ℚ K) (f : Dual ℚ K) (hf : f ≠ 0) :
    ∃ σ : Equiv.Perm (Fin (Module.finrank ℚ K)), ∀ i, f (b i * b (σ i)) ≠ 0 := by
  let M := Matrix.of fun j i => f (b i * b j)
  have det : M.det ≠ 0 := by
    intro h
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    let x := ∑ i, v i • b i
    have hx : x ≠ 0 := fun h => hv (funext (Fintype.linearIndependent_iff.mp b.linearIndependent v h))
    have vanish : f.comp (LinearMap.mulLeft ℚ x) = 0 := by
      refine b.ext fun j => ?_
      change f (x * b j) = 0
      dsimp only [x]
      rw [Finset.sum_mul, map_sum]
      refine Eq.trans ?_ (show M.mulVec v j = 0 from congrFun he j)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
      rfl
    apply hf
    ext y
    simpa [hx] using DFunLike.congr_fun vanish (x⁻¹ * y)
  rw [Matrix.det_apply'] at det
  obtain ⟨σ,-,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero det
  exact ⟨σ, fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (Finset.mem_univ _)⟩
lemma basis :
    ∃ b : Basis (Fin (Module.finrank ℚ K)) ℚ K, (∀ i, IsIntegral ℤ (b i)) ∧
      (∀ i : Fin (Module.finrank ℚ K), ∀ w : InfinitePlace K, w (b i) ≤ latticeMin (mixedEmbedding.integerLattice K) i) := by
  have : NeZero (Module.finrank ℚ K) := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨B,hB,h⟩ := (discreteCost_lattice (mixedEmbedding.integerLattice K)).exists_basis (mixedEmbedding.finrank K)
  have hl i : ∃ x : 𝓞 K, mixedEmbedding K x = B i := hB i
  choose x hx using hl
  let b := fun i => (x i : K)
  have hi : LinearIndependent ℚ b := by
    apply LinearIndependent.of_comp (mixedEmbedding K).toRatAlgHom.toLinearMap
    simpa only [← show ((mixedEmbedding K).toRatAlgHom.toLinearMap ∘ b) = B from funext hx]
      using B.linearIndependent.restrict_scalars' ℚ
  refine ⟨Basis.mk hi (hi.span_eq_top_of_card_eq_finrank (Fintype.card_fin _)).ge,
    fun i => ?_, fun i w => ?_⟩
  · rw [Basis.mk_apply]
    exact (x i).property
  · rw [Basis.mk_apply, latticeMin, ← h i]
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr
    refine ((convexBodyLT_mem K (fun _ => ⟨r,hr0.le⟩)).mp ?_ w).le
    rw [body_eq _ ⟨r,_⟩ hr0, mem_ball_zero_iff, show mixedEmbedding K (b i) = _ from hx i]
    exact hr
lemma root_one_le : 1 ≤ rootDiscr K := by
  rw [rootDiscr_def]
  exact one_le_rpow (by exact_mod_cast Int.one_le_abs (discr_ne_zero K)) (by positivity)
lemma match_small (σ : Equiv.Perm (Fin (Module.finrank ℚ K))) :
    ∃ i, latticeMin (mixedEmbedding.integerLattice K) (i : Fin (Module.finrank ℚ K)) * latticeMin (mixedEmbedding.integerLattice K) (σ i) ≤ 64 * rootDiscr K := by
  have : NeZero (Module.finrank ℚ K) := ⟨Module.finrank_pos.ne'⟩
  let m : Fin (Module.finrank ℚ K) → ℝ := fun i => latticeMin (mixedEmbedding.integerLattice K) i
  have bound : (∏ i, m i) ≤ 8 ^ (Module.finrank ℚ K) * √|discr K| := by
    unfold m
    rw [Fin.prod_univ_eq_prod_range]
    refine (prodMin_bound (mixedEmbedding.integerLattice K) volume (mixedEmbedding.finrank K) (vol K)).trans ?_
    rw [mixedEmbedding.covolume_integerLattice]
    gcongr
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  by_contra! h
  have lt : (∏ _ : Fin (Module.finrank ℚ K), 64 * rootDiscr K) < ∏ i, m i * m (σ i) :=
    Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => by have := root_one_le K; positivity)
      (fun i _ => h i) Finset.univ_nonempty
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, rootDiscr_def,
    Int.cast_abs, rpow_inv_natCast_pow (abs_nonneg _) (NeZero.ne _), Finset.prod_mul_distrib,
    Equiv.prod_comp σ m, ← sq] at lt
  have hm i : 0 < m i := latticeMin_pos (mixedEmbedding.integerLattice K) (by rw [mixedEmbedding.finrank]; exact i.isLt)
  refine lt.not_ge ((pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => (hm i).le)) bound 2).trans ?_)
  rw [mul_pow, sq_sqrt (abs_nonneg _), pow_right_comm]
  norm_num
lemma small_basis :
    ∃ b : Basis (Fin (Module.finrank ℚ K)) ℚ K, ∀ i, IsIntegral ℤ (b i) ∧
      ∀ w : InfinitePlace K, w (b i) ≤ 64 * rootDiscr K := by
  obtain ⟨b,hb,h⟩ := basis K
  let S := {x : K | IsIntegral ℤ x ∧ ∀ w : InfinitePlace K, w x ≤ 64 * rootDiscr K}
  have hs : ⊤ ≤ Submodule.span ℚ S := by
    refine (Submodule.dualAnnihilator_eq_bot_iff.mp (eq_bot_iff.mpr ?_)).ge
    intro f hf
    rw [Submodule.mem_bot]
    by_contra hne
    obtain ⟨σ,hσ⟩ := touch K b f hne
    obtain ⟨i,hi⟩ := match_small K σ
    refine hσ i ((Submodule.mem_dualAnnihilator _).mp hf _ (Submodule.subset_span
      ⟨(hb i).mul (hb (σ i)), fun w => ?_⟩))
    rw [map_mul]
    refine (mul_le_mul (h i w) (h _ w) (w.val.nonneg _) ((w.val.nonneg _).trans (h i w))).trans hi
  let B := Basis.ofSpan hs
  refine ⟨B.reindex (B.indexEquiv b), fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact Basis.ofSpan_subset hs (Set.mem_range_self _)
lemma spanLoss_le :
    Gauge.spanLoss K ≤ log (Module.finrank ℚ K) + log 64 + log (rootDiscr K) := by
  have hn : 1 ≤ ((Module.finrank ℚ K) : ℝ) := by exact_mod_cast Module.finrank_pos
  have hr := root_one_le K
  have hp : 0 ≤ log (Module.finrank ℚ K) + log 64 + log (rootDiscr K) :=
    (add_nonneg) (add_nonneg (log_nonneg hn) (by positivity)) (log_nonneg hr)
  obtain ⟨b,h⟩ := small_basis K
  refine max_le hp (csInf_le ⟨0,fun _ hx => hx.1⟩ ⟨hp,b,fun i => (h i).1,fun w => ?_⟩)
  rw [exp_add, exp_add, exp_log (by positivity), exp_log (by positivity),
    exp_log (by positivity), mul_assoc]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).2 w
lemma log_rootDiscr :
    log (rootDiscr K) = log (discr K) / (Module.finrank ℚ K) := by
  have hd := discr_ne_zero K
  rw [rootDiscr_def, Int.cast_abs, log_rpow (abs_pos.mpr (by exact_mod_cast hd)),
    log_abs, div_eq_inv_mul]
lemma fieldLoss_le :
    Gauge.fieldLoss K ≤ 164 + log (Module.finrank ℚ K) + 2 * log (rootDiscr K) := by
  have hD : 0 ≤ log (discr K) := by
    rw [← log_abs]
    exact log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  rw [Gauge.fieldLoss, abs_of_nonneg hD, ← log_rootDiscr]
  linarith only [spanLoss_le K, log_le_sub_one_of_pos (show (0 : ℝ) < 64 by norm_num)]
end SpanCost
open NumberField Local
variable {K : Type} [Field K] [NumberField K]
private abbrev codiff (K : Type) [Field K] [NumberField K] : FracIdeal K :=
  FractionalIdeal.dual ℤ ℚ 1
private lemma mem_diff (z : 𝓞 K) :
    z ∈ differentIdeal ℤ (𝓞 K) ↔
    ∀ w ∈ codiff K, IsIntegral ℤ ((z : K) * w) := by
  have h : z ∈ differentIdeal ℤ (𝓞 K) ↔
      (z : K) ∈ (differentIdeal ℤ (𝓞 K) : FracIdeal K) := by
    rw [FractionalIdeal.mem_coeIdeal]
    exact ⟨fun hz => ⟨z,hz,rfl⟩, fun ⟨z',hz,he⟩ => (show z' = z from Subtype.ext he) ▸ hz⟩
  rw [h, coeIdeal_differentIdeal ℤ ℚ,
    FractionalIdeal.mem_inv_iff (FractionalIdeal.dual_ne_zero ℤ ℚ
      (show (1 : FracIdeal K) ≠ 0 from one_ne_zero))]
  refine forall_congr' fun w => imp_congr_right fun _ => ?_
  rw [FractionalIdeal.mem_one_iff]
  exact ⟨fun ⟨y,h⟩ => h ▸ y.property, fun h => ⟨⟨_,h⟩,rfl⟩⟩
private lemma pow_mem_diff (M k : ℕ) (hk : finrank ℚ K < 2 ^ k)
    (hM : ∀ p : Nat.Primes, (p.val : ℤ) ∣ discr K → p.val ∣ M) :
    ((M ^ k : ℕ) : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K) := by
  rw [mem_diff]
  intro w hw
  rw [FinPlace.isIntegral_iff]
  intro v
  let p := v.resPrime
  rw [map_mul]
  by_cases he : (p.val : ℤ) ∣ discr K
  · let a : PPlace K p.val := ⟨v, rfl⟩
    rw [show v = a.val from rfl, ← a.norm_embedding, ← a.norm_embedding,
      show (((M ^ k : ℕ) : 𝓞 K) : K) = ((M ^ k : ℕ) : K)
        from map_natCast (algebraMap (𝓞 K) K) _, map_natCast]
    have hd := hk.trans_le (Nat.pow_le_pow_left p.property.two_le k)
    obtain ⟨z, hz⟩ := pow_dvd_pow_of_dvd (hM p he) k
    rw [hz, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_p p.val, inv_pow]
    have hp' : 0 < (p.val : ℝ)^k := by have := p.property.pos; positivity
    calc
      _ ≤ ((p.val : ℝ)^k)⁻¹ * 1 * (p.val : ℝ)^k := by
        gcongr
        · exact IsUltrametricDist.norm_natCast_le_one _ _
        · exact (Hermite.dual_small hw _ k a.embedding.toRatAlgHom hd).le
      _ = 1 := by rw [mul_one, inv_mul_cancel₀ hp'.ne']
  · have h := (mem_diff _).mp (discr_mem_differentIdeal K (𝓞 K)) w hw
    have h' := (FinPlace.isIntegral_iff _).mp h v
    have e := (v.abv_eq_one_iff _).mpr (mt (v.intCast_mem _).mp he)
    rw [map_mul, e, one_mul] at h'
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_le_one _)).trans h'
lemma log_two_half : (1 : ℝ) / 2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by positivity)
  rw [log_inv] at h
  linarith
lemma natLog_two {n : ℕ} (hn : 0 < n) : (Nat.log 2 n : ℝ) ≤ 2 * log n := by
  have h : (2:ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have h' := log_le_log (by positivity) h
  rw [log_pow] at h'
  linarith [mul_le_mul_of_nonneg_left log_two_half (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]
theorem root_bound {M : ℕ} (pos : 0 < M)
    (hM : ∀ p : Nat.Primes, (p.val : ℤ) ∣ discr K → p.val ∣ M) :
    log (rootDiscr K) ≤ (2 * log (finrank ℚ K) + 1) * log M := by
  have hd := Ideal.absNorm_dvd_norm_of_mem
    (pow_mem_diff M _ (Nat.lt_pow_succ_log_self (by decide) _) hM)
  rw [absNorm_differentIdeal K, Algebra.norm_natCast, NumberField.RingOfIntegers.rank,
    ← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
  have h := Nat.le_of_dvd (by positivity) hd
  have l := log_le_log (by have := Int.natAbs_pos.mpr (discr_ne_zero K); positivity)
    (Nat.cast_le (α := ℝ) |>.mpr h)
  rw [Nat.cast_natAbs, Int.cast_abs, log_abs, Nat.cast_pow, Nat.cast_pow, log_pow,
    log_pow, Nat.cast_succ] at l
  rw [SpanCost.log_rootDiscr, div_le_iff₀' (by exact_mod_cast Module.finrank_pos)]
  refine l.trans ?_
  gcongr
  exact natLog_two Module.finrank_pos
end OAI.NumberTheory.Transcendence.Exponential.RR.K
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Transfer.NegligibleFieldCost
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Exponential.RR.K Real Module
namespace OAI.NumberTheory.Vojta.Unbounded
theorem fieldLoss_le_cost (F : Type) [Field F] [NumberField F]
    {r : ℝ} (hr : 0 < r) :
    Gauge.fieldLoss F ≤ (164 + r⁻¹) * cost r F := by
  apply (SpanCost.fieldLoss_le F).trans
  rw [cost, normalizedLogDiscriminant, log_abs, ← SpanCost.log_rootDiscr]
  have h := log_nonneg (SpanCost.root_one_le F)
  have d : 1 ≤ (finrank ℚ F : ℝ) := by exact_mod_cast finrank_pos
  have p := one_le_rpow d hr.le
  have ri := inv_nonneg.mpr hr.le
  have dp := log_le_rpow_div (Nat.cast_nonneg (α := ℝ) (finrank ℚ F)) hr
  rw [div_eq_mul_inv] at dp
  nlinarith [mul_nonneg ri (mul_nonneg (zero_le_one.trans p) h)]
theorem NegligibleFieldCost.fieldLoss {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ} {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] (hc : NegligibleFieldCost u H F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in u, Gauge.fieldLoss (F i) ≤ ε * H i := by
  obtain ⟨r, hr, h⟩ := hc
  filter_upwards [h (fun r => (164 + r⁻¹) / ε)] with i hi
  refine (fieldLoss_le_cost (F i) (hr i)).trans ?_
  rw [← div_le_iff₀' hε, mul_div_right_comm]
  exact hi
end OAI.NumberTheory.Vojta.Unbounded
end

-- OAI.NumberTheory.Vojta.Unbounded.LocalRadical
noncomputable section
section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith Classical in
def OAI.NumberTheory.Vojta.Unbounded.localRad {ι E : Type} [Field E] [NumberField E]
    (a : ι → E) (v : Place E) : ℝ :=
  if ∀ i j, v.abv (a i) = v.abv (a j) then 0 else OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded
open Filter Function OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian OAI.NumberTheory.Transcendence.Arith
variable {ι E : Type} [Field E] [NumberField E]
section
lemma tupleHeight_eq [Finite ι] (a : ι → E) : tupleHeight a = projectiveHeight a :=
  (projectiveHeight_eq (Set.finite_range a)).symm
lemma tupleHeight_nonneg [Finite ι] (a : ι → E) : 0 ≤ tupleHeight a := by
  rw [tupleHeight_eq]
  exact projectiveHeight_nonneg _
lemma tupleHeight_map {L : Type} [Field L] [NumberField L] [Finite ι]
    (j : E →+* L) (a : ι → E) : tupleHeight (fun i => j (a i)) = tupleHeight a := by
  rw [tupleHeight_eq, tupleHeight_eq, projectiveHeight_map]
lemma tupleHeight_smul [Finite ι] (a : ι → E) {t : E} (ht : t ≠ 0) :
    tupleHeight (t • a) = tupleHeight a := by
  simp only [tupleHeight, Height.logHeight_smul_eq_logHeight _ ht]
lemma localRad_nonneg (a : ι → E) (v : Place E) : 0 ≤ localRad a v := by
  unfold localRad
  split
  · exact le_rfl
  · exact step_nonneg _
lemma localRad_le (a : ι → E) (v : Place E) : localRad a v ≤ step v := by
  unfold localRad
  split
  · exact step_nonneg _
  · exact le_rfl
lemma localRad_inf (a : ι → E) (v : NumberField.InfinitePlace E) :
    localRad a (.inf v) = 0 := by
  unfold localRad
  split <;> rfl
lemma localRad_eq_zero {a : ι → E} {v : Place E} (h : ∀ i j, v.abv (a i) = v.abv (a j)) :
    localRad a v = 0 := ite_eq_left h
lemma localRad_eq_step {a : ι → E} {v : Place E} (h : ¬ ∀ i j, v.abv (a i) = v.abv (a j)) :
    localRad a v = step v := ite_eq_right h
lemma localRad_fin [Finite ι] {a : ι → E} (ha : ∀ i, a i ≠ 0) :
    HasFiniteSupport (localRad a) := by
  have h : ∀ᶠ v : Place E in cofinite, ∀ i, v.abv (a i) = 1 :=
    eventually_all.mpr fun i => Place.eventually_one (ha i)
  exact eventually_cofinite.mp <| h.mono fun _ hv =>
    localRad_eq_zero fun i j => (hv i).trans (hv j).symm
end
private lemma abv_eq_iff (v : FinPlace E) (x y : E) :
    (Place.fin v).abv x = (Place.fin v).abv y ↔ v.valuation E x = v.valuation E y := by
  rw [Place.abv_fin, le_antisymm_iff, v.abv_le_iff, v.abv_le_iff, ← le_antisymm_iff]
section
lemma finite_radical_places [Finite ι] {a : ι → E} (ha : ∀ i, a i ≠ 0) :
    {v : FinPlace E | ¬ ∀ i j, v.valuation E (a i) = v.valuation E (a j)}.Finite := by
  have hi : Injective (Place.fin : FinPlace E → Place E) := fun _ _ h => Place.fin.inj h
  refine ((localRad_fin ha).preimage hi.injOn).subset ?_
  intro v h
  change localRad a (.fin v) ≠ 0
  rw [localRad_eq_step (fun h' => h fun i j => (abv_eq_iff v _ _).mp (h' i j))]
  exact (step_fin_pos v).ne'
lemma radical_eq_mean (a : ι → E) : radical a = Gauge.mean (localRad a) := by
  let f (v : Place E) := v.weight * localRad a v
  change _ = ∑ᶠ v, f v
  symm
  calc
    ∑ᶠ v, f v = ∑ᶠ v ∈ Set.range Place.fin, f v := by
      rw [finsum_mem_def]
      refine finsum_congr fun v => ?_
      cases v with
      | fin w => rw [Set.indicator_of_mem (Set.mem_range_self _)]
      | inf w => simp [Set.indicator, f, localRad_inf]
    _ = ∑ᶠ w, f (.fin w) := finsum_mem_range (fun _ _ h => Place.fin.inj h)
    _ = radical a := by
      unfold radical
      refine finsum_congr fun w => ?_
      dsimp only [f]
      split
      · rename_i h
        rw [localRad_eq_zero (fun i j => (abv_eq_iff w _ _).mpr (h i j)), mul_zero]
      · rename_i h
        rw [localRad_eq_step (fun hh => h fun i j => (abv_eq_iff w _ _).mp (hh i j))]
        exact weight_mul_step w
lemma radical_nonneg (a : ι → E) : 0 ≤ radical a := by
  rw [radical_eq_mean, Gauge.mean_place]
  exact finsum_nonneg fun v => mul_nonneg v.weight_pos.le (localRad_nonneg a v)
lemma localRad_smul (a : ι → E) {t : E} (ht : t ≠ 0) (v : Place E) :
    localRad (t • a) v = localRad a v := by
  classical
  unfold localRad
  refine if_congr ?_ rfl rfl
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
    mul_right_inj' (v.abv.pos ht).ne']
lemma radical_smul (a : ι → E) {t : E} (ht : t ≠ 0) :
    radical (t • a) = radical a := by
  rw [radical_eq_mean, radical_eq_mean, funext (localRad_smul a ht)]
end
end OAI.NumberTheory.Vojta.Unbounded
end

-- OAI.NumberTheory.ABC.Curve.HomogeneousEvaluation
noncomputable section
section
namespace OAI.NumberTheory.ABC.Curve
open MvPolynomial
variable {σ k : Type*} [Field k]
variable {f : MvPolynomial σ k} {d : ℕ}
lemma eval_smul (hf : f.IsHomogeneous d) (c : k) (P : σ → k) :
    eval (c • P) f = c ^ d * eval P f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hm', Finsupp.degree_apply]
  exact mul_left_comm ..
variable {σ K L : Type*} [CommSemiring K] [Field L] [Algebra K L]
variable {f : MvPolynomial σ K} {d : ℕ}
lemma aeval_smul (hf : f.IsHomogeneous d) (c : L) (P : σ → L) :
    aeval (c • P) f = c ^ d * aeval P f := by
  simpa only [eval_map, aeval_def] using eval_smul (hf.map (algebraMap K L)) c P
end OAI.NumberTheory.ABC.Curve
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBoundOfObstruction
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Filter NumberField MvPolynomial
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.Transcendence.Arith
open Fintype (card)
open scoped Matrix
namespace Assembly
variable {α β γ τ σ : Type} {idx : β → α → γ}
variable [Fintype α] [DecidableEq α] {E k s T₀ : ℕ} {ρ u : ℝ}
variable {base : β} {M : β → (Matrix α α ℤ)ˣ} {Q : MvPolynomial α ℚ}
private def Available (b E s : ℕ) [NeZero s] (ρ u : ℝ) (k : ℕ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] [Nonempty σ] (ratio : ℝ),
    ∃ c : OAI.NumberTheory.ABC.Scale, b ≤ c.S ∧ (s : ℝ) + 3 ≤ c.Cstar ∧ c.rho ≤ ρ ∧
      c.zeta ≤ 1 / E ∧ ratio ≤ c.n ∧ FiniteObstruction.NoList c s u k σ
private theorem scales (fo : FiniteObstruction.ListObstruction) (b : ℕ) [NeZero s]
    (hs : 10 ^ 6 ≤ s) (hE : 0 < E) (hρ : 0 < ρ) (hu : 0 < u) :
    ∀ᶠ k : ℕ in atTop, Available b E s ρ u k := by
  have h : ∀ᶠ S : ℝ in atTop, b ≤ S ∧ (s : ℝ) + 3 ≤ S ^ 2 ∧
      1 / S ^ 3 ≤ ρ ∧ 1 / S ≤ 1 / E := by
    simp only [eventually_and, one_div]
    exact ⟨eventually_ge_atTop _,
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually (eventually_ge_atTop _),
      (tendsto_pow_atTop (by decide : 3 ≠ 0)).inv_tendsto_atTop.eventually (ge_mem_nhds hρ),
      tendsto_inv_atTop_zero.eventually (ge_mem_nhds (by positivity))⟩
  obtain ⟨S, hk, hb, hs', hr, hz⟩ := ((fo s hs u hu).and h).exists
  refine hk.mono fun k hk σ _ _ _ ratio => ?_
  obtain ⟨c, rfl, hn, hc⟩ := hk σ ⌈ratio⌉₊
  exact ⟨c, hb, hs', hr, hz, Nat.ceil_le.mp hn, hc⟩
private def frame (R : Type) [CommRing R] (m : (Matrix α α ℤ)ˣ) : (Matrix α α R)ˣ :=
  Units.map (Int.castRingHom R).mapMatrix.toMonoidHom m
private theorem frame_map {R R' : Type} [CommRing R] [CommRing R']
    (f : R →+* R') (m : (Matrix α α ℤ)ˣ) (x : α → R) (i : α) :
    f (((frame R m).val *ᵥ x) i) = ((frame R' m).val *ᵥ (f ∘ x)) i := by
  have h : (frame R m).val.map f = (frame R' m).val := by
    ext i j
    exact map_intCast f (m.val i j)
  rw [f.map_mulVec, h]
private def good (M : β → (Matrix α α ℤ)ˣ)
    (E s T₀ : ℕ) [NeZero s] (ρ : ℝ) (p : ℕ) [Fact p.Prime]
    (P : MvPolynomial α (ZMod p)) : Prop :=
  JetCount.Avoids E T₀ (frame (W p s (ZMod p)) ∘ M) ρ P
section
variable [Nonempty α] [Fintype β] [DecidableEq β] [Nontrivial β]
variable [Fintype τ] [Fintype σ] [DecidableEq σ] [Nonempty σ]
variable [NeZero s]
private def Label (F : ProbePlan idx τ σ E k)
    (base : β) (M : β → (Matrix α α ℤ)ˣ) (Q : MvPolynomial α ℚ)
    (ρ u C H : ℝ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (y : σ → 𝓞 L),
    C * cost u L ≤ H ∧
    ProbePlan.Modest k H y ∧
    (∀ᶠ T : ℕ in atTop, F.HasSavings T ⌊ρ * T⌋₊ H y) ∧
    (∀ b, (frame _ (M b)).val *ᵥ (F.val y ∘ idx b) = F.val y ∘ idx base) ∧
    aeval (fun j => (F.val y (idx base j)).val) Q ≠ 0
private theorem separate {P : ℝ → ℝ → Prop}
    (h : ∃ᶠ C in atTop, ∃ H, C ≤ H ∧ P C H)
    (c b : ℝ) (n : ℕ) :
    ∃ H : Fin n → ℝ, (∀ i j, i < j → b * H i ≤ H j) ∧
      (∀ i, 0 < H i) ∧ (∀ i, ∃ C, c ≤ C ∧ P C (H i)) := by
  let Q x := 0 < x ∧ ∃ C, c ≤ C ∧ P C x
  have hs (s : Finset ℝ) : ∃ x, Q x ∧ ∀ y ∈ s, b * y ≤ x := by
    obtain ⟨d, hd⟩ := Finite.exists_le (fun y : s => b * y)
    obtain ⟨C, ⟨x, hx, hp⟩, hpos, hc, hge⟩ :=
      (h.and_eventually ((eventually_gt_atTop 0).and
        ((eventually_ge_atTop c).and (eventually_ge_atTop d)))).exists
    exact ⟨x, ⟨hpos.trans_le hx, C, hc, hp⟩, fun y hy => (hd ⟨y, hy⟩).trans (hge.trans hx)⟩
  obtain ⟨H, hH, sep⟩ := exists_seq_of_forall_finset_exists Q
    (fun x y => b * x ≤ y) (fun s _ => hs s)
  exact ⟨fun i => H i, fun i j hij => sep i j hij, fun i => (hH i).1, fun i => (hH i).2⟩
private theorem bound (hT₀ : 0 < T₀) (hρ : 0 < ρ) (hle : ρ ≤ 1)
    (works : Descent.Works (good M E s T₀ ρ) s Q)
    (av : Available (card β) E s ρ u k) (F : ProbePlan idx τ σ E k) :
    ∀ᶠ C in atTop, ¬ ∃ H, C ≤ H ∧ Label F base M Q ρ u C H := by
  obtain ⟨growth, ratio, dims⟩ := F.dimensions hρ hle
  obtain ⟨c, halt, hd, hr, hz, hn, A, no⟩ := av σ ratio
  apply not_frequently.mp
  intro freq
  obtain ⟨H, sep, pos, h⟩ := separate freq A c.separation c.N
  choose C hC hL using h
  unfold Label at hL
  choose L field nf y hH modest cheap rel ne using hL
  obtain ⟨K, _, _, f, hp⟩ := works _ L (fun i => F.val (y i) ∘ idx base) ne
  let g i := RingOfIntegers.mapRingHom (f i)
  let z i := g i ∘ y i
  refine no K z H sep (fun i => ?_) ?_
  · exact ⟨L i, inferInstance, inferInstance, g i, y i, fun _ => rfl, modest i,
      (mul_le_mul_of_nonneg_right (hC i) (cost_pos _ _).le).trans (hH i)⟩
  have freqT : ∃ᶠ T : ℕ in atTop, T₀ ∣ T :=
    frequently_atTop.mpr fun m => ⟨T₀ * m, Nat.le_mul_of_pos_left _ hT₀, dvd_mul_right ..⟩
  refine ⟨growth, (freqT.and_eventually (dims.and ((eventually_all.mpr cheap).and
    (eventually_ge_atTop (card σ))))).mono ?_⟩
  rintro T ⟨dvd, dim, low, hT⟩
  let J := ⌊ρ * T⌋₊
  have hzlow i : F.HasSavings T J (H i) (z i) := (low i).map (f i)
  have Th i : 0 < T * H i :=
    mul_pos (Nat.cast_pos.mpr (Fintype.card_pos.trans_le hT)) (pos i)
  let d : ProbeData K c := {
    Row := F.Row T J
    rowNe := ⟨⟨base, 0⟩⟩
    Col := Mon σ J
    Alt := β
    first := base
    another := exists_ne _
    halt := halt
    h i := T * H i
    h_pos := Th
    h_sep i j hij := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (sep i j hij) (Nat.cast_nonneg _)
    probe i := F.S T J (z i)
    upper i := (hzlow i).upper
    saving i := by
      obtain ⟨v, l, m, a⟩ := (hzlow i).saving
      exact ⟨v, l, m.trans (mul_le_mul_of_nonneg_right (neg_le_neg hz) (Th i).le), a⟩
    disjoint i b hb row col nz col' := by
      have h : row.1 = base := by
        by_contra h
        exact nz (by rw [F.S_apply, ite_eq_right h])
      simp only [F.S_apply, h, ite_eq_right hb.symm]
    aspect := dim.aspect.trans (add_le_add_left hn _)
  }
  refine ⟨d, fun i => rfl, dim.row, dim.col, hp.mono ?_⟩
  rintro p ⟨hp', red, P, hP, hx⟩
  let r i := red.comp (g i)
  refine ⟨hp', red, fun target => ?_⟩
  rw [mul_assoc, mul_assoc]
  refine F.certificate (x := fun i => r i ∘ F.val (y i) ∘ idx base)
    hT hle dvd hP ?_ (hx target)
    (mul_le_mul_of_nonneg_right hd (by positivity))
    (mul_le_mul_of_nonneg_right hr (by positivity))
  intro i b
  have e : (fun j => red (F.val (z i) (idx b j))) = r i ∘ F.val (y i) ∘ idx b := by
    funext j
    rw [F.val_map (g i) (y i)]
    rfl
  rw [e]
  funext j
  refine (frame_map (r i) (M b) (F.val (y i) ∘ idx b) j).symm.trans ?_
  rw [rel]
  rfl
end
private theorem threshold (hu : 0 < u) (C₀ : ℝ) :
    ∀ᶠ C : ℝ in atTop, ∀ (K : Type) [Field K] [NumberField K],
      C₀ * Gauge.fieldLoss K ≤ C * cost u K := by
  refine (eventually_ge_atTop (|C₀| * (164 + u⁻¹))).mono fun C h K _ _ => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right h (cost_pos _ _).le)
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) (fieldLoss_le_cost K hu)
    (le_trans (by norm_num) (Gauge.fieldLoss_ge K)) (abs_nonneg _)
end Assembly
open Assembly
theorem uniformFormsBound_of_listObstruction {deg}
    (jet : JetCount.WittPolynomialBound deg) (plan : ProbePlan.SavingsBound)
    (fo : FiniteObstruction.ListObstruction) : UniformFormsBound deg := by
  intro α β _ _ _ _ _ _ d
  obtain ⟨comp, h⟩ := jet α β
  refine ⟨comp, ?_⟩
  intro γ _ _ _ idx base M E hE
  obtain ⟨s, T₀, ρ, hs, hT₀, hρ, hρ', h⟩ := h E hE
  have : NeZero s := ⟨(lt_of_lt_of_le (by norm_num) hs).ne'⟩
  obtain ⟨Q, hQ, hom, works⟩ :=
    Descent.descend (good M E s T₀ ρ) (d E) s (h.mono fun _ hp _ => hp _)
  refine ⟨Q, hQ, hom, fun u hu => ?_⟩
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hE
  have hle : ρ ≤ 1 := hρ'.trans <| div_le_self zero_le_one <|
    one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast hE0)
  obtain ⟨k, av, τ, σ, _, _, _, _, _, plans, fin, C₀, get⟩ :=
    ((scales fo (card β) hs hE0 hρ hu).and (plan α β γ idx E ρ hE hρ hρ')).exists
  have := fin.to_subtype
  have he := eventually_all.mpr fun F : plans => bound (base := base) hT₀ hρ hle works av F.val
  obtain ⟨C, no, th, hC⟩ :=
    (he.and ((threshold hu C₀).and (eventually_ge_atTop 0))).exists
  refine ⟨card α * card γ * C, ?_⟩
  intro K _ _ a ne ha rel sel
  rcases le_total (projectiveHeight a) (C * cost u K) with lo|hi
  · have hn : 0 ≤ factor α γ E * projectiveHeight a + radical a :=
      (add_nonneg) (mul_nonneg (by unfold factor; positivity)
        (projectiveHeight_nonneg _)) (radical_nonneg _)
    rw [mul_assoc ((card α : ℝ) * card γ)]
    exact (mean_sum_lam_le ha _).trans <| (mul_le_mul_of_nonneg_left lo
      (by positivity)).trans (le_add_of_nonneg_left hn)
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (cost_pos _ _).le)
  by_contra! win
  obtain ⟨F, mem, y, ⟨c, hc, hy⟩, modest, cheap⟩ :=
    get K a ((th K).trans hi) ha ⟨sel, win⟩
  have tall := (le_mul_of_one_le_right hC (one_le_cost K hu.le)).trans hi
  have e b : algebraMap (𝓞 K) K ∘ F.val y ∘ idx b = c • (a ∘ idx b) :=
    funext fun _ => hy _
  refine no ⟨F, mem⟩ ⟨_, tall, K, inferInstance, inferInstance, y,
    hi, modest, cheap, ?_, ?_⟩
  · intro b
    have hr : (frame K (M b)).val *ᵥ (a ∘ idx b) = a ∘ idx base := rel b
    funext i
    apply RingOfIntegers.coe_injective
    rw [frame_map, e, Matrix.mulVec_smul, hr]
    exact congrFun (e base).symm i
  · change aeval (algebraMap (𝓞 K) K ∘ F.val y ∘ idx base) Q ≠ 0
    rw [e, Curve.aeval_smul hom]
    exact mul_ne_zero (pow_ne_zero _ hc) ne
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.TypicalMonomials
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open MvPolynomial
variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
def cost (S : Finset R) (t : ℝ) : Submodule k R :=
  if 0 ≤ t then (Submodule.span k (insert 1 (S : Set R))) ^ ⌊t⌋₊ else ⊥
abbrev Exps (I : Type) (m : ℕ) := I × Fin m →₀ ℕ
variable {I : Type} {m : ℕ}
open Classical in
def rowWt (p : ℕ) (i : I) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => if s.1 = i then (p : ℝ) ^ (s.2.val + 1) else 0
def shiftEn (p : ℕ) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => (2 * (s.2.val : ℝ) + 1) * (p : ℝ) ^ (s.2.val + 1)
variable [Fintype I]
def dev (p : ℕ) (D : ℝ) (e : Exps I m) : ℝ :=
  ∑ i : I, |rowWt p i e - D|
structure Move (S : Finset R) (p : ℕ) (D H : ℝ)
    (t : Module.End R (MvPolynomial (I × Fin m) R)) : Prop where
  inj : Function.Injective t
  energy (e f : Exps I m) (hf : f ∈ (t (monomial e 1)).support) :
    shiftEn p f ≤ shiftEn p e
  coeff_mem (e f : Exps I m) :
    (t (monomial e 1)).coeff f ∈ cost k S
      (H * (dev p D e + dev p D f + (shiftEn p e - shiftEn p f)))
structure Typical (S : Finset R) (p : ℕ) (D δ : ℝ)
    (g : MvPolynomial (I × Fin m) R) : Prop where
  wt (e : Exps I m) (he : e ∈ g.support) (i : I) : |rowWt p i e - D| ≤ δ * D
  coeff_mem (e : Exps I m) : g.coeff e ∈ cost k S (δ * D)
def AtScale (I : Type) [Fintype I] (m p : ℕ) (D : ℝ) (L : ℕ) (H δ : ℝ) : Prop :=
  ∀ (k : Type) [Field k] {R : Type} [CommRing R] [Nontrivial R] [Algebra k R]
    (S : Finset R) (_ : S.card ≤ L) {A : Type} [Fintype A] (_ : Fintype.card A ≤ L)
    (path : A → List (Module.End R (MvPolynomial (I × Fin m) R)))
    (_ : ∀ a, (path a).length ≤ L)
    (_ : ∀ a t, t ∈ path a → Move k S p D H t),
    ∃ f : MvPolynomial (I × Fin m) R, f ≠ 0 ∧ Typical k S p D δ f ∧
      ∀ a, ∃ g, Typical k S p D δ g ∧ (path a).prod g = f
def LongJets : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℕ) (H : ℝ) (_ : 0 ≤ H) (δ : ℝ) (_ : 0 < δ),
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        AtScale I m p (T * (p : ℝ)^m) L H δ
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.Deviation
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
variable {I : Type} [Fintype I] {m : ℕ}
def err (p : ℕ) (D E : ℝ) (e : Exps I m) : ℝ :=
  dev p D e + (E - shiftEn p e)
def good (g : Finset (Exps I m)) (p : ℕ) (D E τ : ℝ) : Finset (Exps I m) :=
  g.filter fun e => err p D E e ≤ τ * D
def Concentrated (I : Type) [Fintype I] (m p : ℕ) (D b τ a c : ℝ) : Prop :=
  ∃ E : ℝ, ∃ g : Finset (Exps I m), (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
    a * ∑ e ∈ g, Real.exp (b * (err p D E e / D)) < c * (good g p D E τ).card
def Concentration : Prop :=
  ∀ (I : Type) [Fintype I] (b τ a c : ℝ), 0 ≤ b → 0 < τ → 0 ≤ a → a < c →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        Concentrated I m p (T * (p : ℝ)^m) b τ a c
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.ExponentialMoment
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real
lemma hasSum_pair {ι κ : Type} {f : ι → ℝ} {g : κ → ℝ} {u v : ℝ}
    (hf : HasSum f u) (hg : HasSum g v) :
    HasSum (fun x : ι × κ => f x.1 * g x.2) (u * v) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.abs hg.summable.abs)
lemma hasSum_table {ι κ : Type} [Fintype ι] {f : ι → κ → ℝ} {a : ι → ℝ}
    (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun x : ι → κ => ∏ i, f i (x i)) (∏ i, a i) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | ind n ih =>
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
    · simp
    simp_rw [Fintype.prod_eq_mul_prod_subtype_ne (α := ι) _ i]
    have z := ih _ (hn ▸ Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
      (fun j : {j // j ≠ i} => h j) rfl
    have hh := (Equiv.piSplitAt i (fun _ => κ)).hasSum_iff.mpr (hasSum_pair (h i) z)
    exact hh
def Tilt {α : Type} (f g : α → ℝ) (c : ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ HasSum (fun a => exp (f a)) x ∧
    HasSum (fun a => exp (f a + g a)) y ∧ y ≤ c * x
namespace Tilt
variable {α β : Type} {f g : α → ℝ} {c : ℝ}
lemma mono {d : ℝ} (h : Tilt f g c) (hle : c ≤ d) : Tilt f g d := by
  obtain ⟨_, _, hx, hx', hy', h⟩ := h
  exact ⟨_, _, hx, hx', hy', h.trans (by gcongr)⟩
lemma pair {f' g' : β → ℝ} {c' : ℝ} (h : Tilt f g c) (h' : Tilt f' g' c') :
    Tilt (fun a : α × β => f a.1 + f' a.2) (fun a => g a.1 + g' a.2) (c * c') := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨u, v, hu, hu', hv', h'⟩ := h'
  refine ⟨_, _, mul_pos hx hu, ?_, (hasSum_pair hy' hv').congr_fun ?_, ?_⟩
  · simp_rw [exp_add]
    exact (hasSum_pair hx' hu' :)
  · intro a
    rw [add_add_add_comm, exp_add]
  · rw [mul_mul_mul_comm]
    exact mul_le_mul h h' (hv'.nonneg fun _ => (exp_pos _).le)
      ((hy'.nonneg fun _ => (exp_pos _).le).trans h)
lemma table {ι : Type} [Fintype ι] {f g : ι → α → ℝ} {c : ι → ℝ}
    (h : ∀ i, Tilt (f i) (g i) (c i)) :
    Tilt (fun x : ι → α => ∑ i, f i (x i)) (fun x => ∑ i, g i (x i)) (∏ i, c i) := by
  choose x y hx hx' hy' h using h
  refine ⟨∏ i, x i, ∏ i, y i, Finset.prod_pos fun i _ => hx i, ?_, ?_, ?_⟩
  · simp_rw [exp_sum]
    exact (hasSum_table hx' :)
  · simp_rw [← Finset.sum_add_distrib, exp_sum]
    exact (hasSum_table hy' :)
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => (hy' i).nonneg fun _ => (exp_pos _).le)
      fun i _ => h i
lemma equiv (e : β ≃ α) {f' g' : β → ℝ} (h : Tilt f g c)
    (hf : ∀ b, f' b = f (e b)) (hg : ∀ b, g' b = g (e b)) : Tilt f' g' c := by
  obtain ⟨_, _, hx, hx', hy', h⟩ := h
  refine ⟨_, _, hx, ?_, ?_, h⟩
  · simp_rw [hf]
    exact (e.hasSum_iff.mpr hx' :)
  · simp_rw [hf, hg]
    exact (e.hasSum_iff.mpr hy' :)
lemma either {g₁ g₂ : α → ℝ} (h₁ : Tilt f g₁ c) (h₂ : Tilt f g₂ c)
    (hg : ∀ a, g a = g₁ a ∨ g a = g₂ a) : Tilt f g (2 * c) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h₁
  obtain ⟨u, v, _, hu', hv', h'⟩ := h₂
  obtain rfl := hx'.unique hu'
  have he : ∀ a, exp (f a + g a) ≤ exp (f a + g₁ a) + exp (f a + g₂ a) := by
    intro a
    rcases hg a with he|he
    · rw [he]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [he]; exact le_add_of_nonneg_left (exp_pos _).le
  have hs := hy'.add hv'
  have ht := Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) he hs.summable
  refine ⟨_, _, hx, hx', ht.hasSum, (ht.tsum_le_tsum he hs.summable).trans ?_⟩
  rw [hs.tsum_eq, mul_assoc, two_mul]
  exact add_le_add h h'
end Tilt
def Z (a : ℝ) : ℝ := (1 - exp (-a))⁻¹
lemma base_pos {a : ℝ} (ha : 0 < a) : 0 < 1 - exp (-a) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
lemma Z_pos {a : ℝ} (ha : 0 < a) : 0 < Z a := inv_pos.mpr (base_pos ha)
lemma hasSum_Z {a : ℝ} (ha : 0 < a) : HasSum (fun n : ℕ => exp (-(n * a))) (Z a) := by
  simp_rw [← mul_neg, exp_nat_mul]
  exact hasSum_geometric_of_lt_one (exp_pos _).le (sub_pos.mp (base_pos ha))
lemma Z_lo {a : ℝ} (ha : 0 < a) : 1/a ≤ Z a := by
  simpa only [Z, one_div] using one_div_le_one_div_of_le (base_pos ha)
    (show 1 - exp (-a) ≤ a by linarith [add_one_le_exp (-a)])
lemma Z_hi {a : ℝ} (ha : 0 < a) : Z a ≤ exp a / a := by
  rw [Z, inv_eq_one_div, div_le_div_iff₀ (base_pos ha) ha, one_mul,
    mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero]
  exact le_sub_iff_add_le.mpr (add_one_le_exp a)
lemma tilt_correction (t : ℝ) (ht : t ≤ 1/2) :
    1 / (1 - t) ≤ exp (t + 2*t^2) := by
  apply le_trans _ (add_one_le_exp _)
  rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
  have : 0 ≤ t^2 * (1 - 2*t) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith
lemma tilt_slot {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ 1/2) :
    Tilt (fun n : ℕ => -(n*a)) (fun n => t*(n*a-1)) (exp (2*t^2 + 2*a)) := by
  rw [abs_le] at ht
  have ht' : 0 < 1 - t := by linarith
  have ha' := mul_pos ha ht'
  refine ⟨_, _, Z_pos ha, hasSum_Z ha, ((hasSum_Z ha').mul_left (exp (-t))).congr_fun ?_, ?_⟩
  · intro n
    rw [← exp_add]
    congr 1
    ring
  calc
    _ ≤ exp (-t) * (exp (a*(1-t)) / (a*(1-t))) := by gcongr; exact Z_hi ha'
    _ = exp (-t) * (exp (a*(1-t)) * (1/a) * (1/(1-t))) := by
      rw [div_mul_eq_div_div, mul_one_div, mul_one_div]
    _ ≤ exp (-t) * (exp (a*2) * Z a * exp (t + 2*t^2)) := by
      have := Z_pos ha
      gcongr
      · linarith
      · exact Z_lo ha
      · exact tilt_correction t ht.2
    _ = exp (2*t^2 + 2*a) * Z a := by
      rw [show 2*t^2 + 2*a = -t + (a*2 + (t + 2*t^2)) by ring, exp_add (-t), exp_add (a*2)]
      ring
lemma Z_half {a : ℝ} (ha : 0 < a) : Z (a/2) ≤ 2 * Z a := by
  rw [Z, Z, inv_eq_one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (base_pos (by positivity)) (base_pos ha)]
  rw [show -a = -(a/2) + -(a/2) by ring, exp_add]
  linarith [sq_nonneg (1 - exp (-(a/2)))]
lemma tilt_slack {a : ℝ} (ha : 0 < a) :
    Tilt (fun n : ℕ => -(n*a)) (fun n => n*a/2) 2 := by
  refine ⟨_, _, Z_pos ha, hasSum_Z ha, (hasSum_Z (half_pos ha)).congr_fun ?_, Z_half ha⟩
  intro n; congr 1; ring
variable {I : Type} [Fintype I] {m : ℕ}
def oddH (m : ℕ) : ℝ := ∑ j : Fin m, 1 / (2*(j.val : ℝ) + 1)
def signRate (s : ℝ) (j : Fin m) : ℝ := s / (2*(j.val : ℝ) + 1)
def factor (q : ℝ) (p : ℕ) (j : Fin m) : ℝ :=
  q * (2*(j.val : ℝ) + 1) * (p : ℝ)^(j.val+1)
lemma signRate_le {s : ℝ} (hs : |s| ≤ 1/2) (j : Fin m) : |signRate s j| ≤ 1/2 := by
  rw [signRate, abs_div]
  apply le_trans _ hs
  exact div_le_self (abs_nonneg _) ((le_add_of_nonneg_left (by positivity)).trans (le_abs_self _))
lemma signRate_sq {s : ℝ} (hs : |s| ≤ 1/2) (j : Fin m) :
    2 * signRate s j ^ 2 ≤ 1 / (j.val + 1 : ℝ) - 1 / (j.val + 2 : ℝ) := by
  rw [signRate, div_pow, ← mul_div_assoc]
  have hs' : 2 * s^2 ≤ 1/2 := by nlinarith [sq_abs s, abs_nonneg s]
  apply le_trans (div_le_div_of_nonneg_right hs' (sq_nonneg _))
  field_simp
  have : 0 ≤ (j.val : ℝ) := by positivity
  nlinarith
lemma signRate_sum {s : ℝ} (hs : |s| ≤ 1/2) :
    ∑ j : Fin m, 2 * signRate s j ^ 2 ≤ 1 := by
  let f : ℕ → ℝ := fun j => 1 / (j + 1 : ℝ)
  calc
    _ ≤ ∑ j : Fin m, (f j.val - f (j.val+1)) := Finset.sum_le_sum fun j _ => by
          simpa [f, add_assoc, one_add_one_eq_two] using signRate_sq hs j
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1)), Finset.sum_range_sub']
      exact (sub_le_self _ (by unfold f; positivity)).trans (by simp [f])
variable {p : ℕ} {q : ℝ}
lemma factor_pos (hp : 0 < p) (hq : 0 < q) (j : Fin m) : 0 < factor q p j := by
  unfold factor; positivity
lemma factor_sum (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) : ∑ j : Fin m, 2 * factor q p j ≤ 4 := by
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  calc
    _ ≤ ∑ _j : Fin m, 2 * (q * (2*m) * (p : ℝ)^m) := Finset.sum_le_sum fun j _ => by
      have : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
      unfold factor
      gcongr
      · linarith
      · exact j.isLt
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
def rowBase (q : ℝ) (p : ℕ) (x : Fin m → ℕ) : ℝ := ∑ j, -(x j * factor q p j)
def rowVal (p : ℕ) (x : Fin m → ℕ) : ℝ := ∑ j, x j * (p : ℝ)^(j.val+1)
lemma tilt_signed {D s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) (hs : |s| ≤ 1/2) :
    Tilt (rowBase (m := m) q p) (fun x => s * (q * (rowVal p x - D))) (exp 5) := by
  have h := Tilt.table fun j : Fin m => tilt_slot (factor_pos hp hq j) (signRate_le hs j)
  refine (Tilt.equiv (Equiv.refl _) h (fun _ => rfl) ?_).mono ?_
  · intro x
    rw [Equiv.refl_apply, mul_sub q, hD, rowVal, oddH, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold factor signRate
    field_simp
  · rw [← exp_sum, Finset.sum_add_distrib]
    exact exp_le_exp.mpr
      ((add_le_add (signRate_sum hs) (factor_sum hp hq small)).trans (by norm_num))
lemma tilt_row {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (rowBase (m := m) q p) (fun x => q/2 * |rowVal p x - D|) (2 * exp 5) := by
  refine Tilt.either
    (tilt_signed hp hq small hD (s := 1/2) (by norm_num))
    (tilt_signed hp hq small hD (s := -1/2) (by norm_num)) ?_
  intro x
  rcases abs_choice (rowVal p x - D) with h|h
  · left; rw [h]; ring
  · right; rw [h]; ring
def tableEquiv : Exps I m ≃ (I → Fin m → ℕ) :=
  Finsupp.equivFunOnFinite.trans (Equiv.curry _ _ _)
lemma row_as_val (i : I) (e : Exps I m) : rowWt p i e = rowVal p (tableEquiv e i) := by
  classical
  rw [rowWt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [ite_eq_left, nsmul_eq_mul]
    rfl
  · intro i' _ hi; simp [hi]
  · simp
lemma tilt_exps {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (fun e : Exps I m => -q * shiftEn p e) (fun e => q/2 * dev p D e)
      ((2 * exp 5)^Fintype.card I) := by
  have h := Tilt.table fun _ : I => tilt_row hp hq small hD
  rw [Finset.prod_const, Finset.card_univ] at h
  apply Tilt.equiv tableEquiv h
  · intro e
    rw [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rowBase, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show tableEquiv e i j = e (i, j) from rfl, nsmul_eq_mul, factor]
    ring
  · intro e
    simp only [dev, Finset.mul_sum, row_as_val]
def natEnergy (p : ℕ) (e : Exps I m) : ℕ :=
  ∑ s, e s * ((2 * s.2.val + 1) * p^(s.2.val+1))
lemma cast_natEnergy (p : ℕ) (e : Exps I m) : (natEnergy p e : ℝ) = shiftEn p e := by
  rw [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [natEnergy]
def total (p : ℕ) (x : Exps I m × ℕ) : ℕ := natEnergy p x.1 + x.2
def bound (I : Type) [Fintype I] : ℝ := (2 * exp 5)^Fintype.card I * 2
lemma tilt_total {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (fun x : Exps I m × ℕ => -q * total p x)
      (fun x => q/2 * err p D (total p x) x.1) (bound I) := by
  have h := Tilt.pair (tilt_exps (I := I) hp hq small hD) (tilt_slack hq)
  apply Tilt.equiv (Equiv.refl _) h
  · intro x; rw [Equiv.refl_apply, total, Nat.cast_add, cast_natEnergy]; ring
  · intro x; rw [Equiv.refl_apply, total, Nat.cast_add, cast_natEnergy, err]; ring
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.SimplexConcentration
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real
lemma positive_fiber {α β : Type} (g : α → β) {f : α → ℝ} {x : ℝ}
    (h : HasSum f x) (hx : 0 < x) :
    ∃ b, 0 < ∑' a : {a // g a = b}, f a := by
  by_contra! hn
  exact hx.not_ge ((h.tsum_fiberwise g).nonpos hn)
lemma condition {α β : Type} (w : α → β) (f : β → ℝ) (g : α → ℝ) {c : ℝ}
    (h : Tilt (fun a => f (w a)) g c) :
    ∃ b, ∃ _ : Fintype {a // w a = b},
      0 < ∑ a : {a // w a = b}, (c + 1 - exp (g a)) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨b, hb⟩ := positive_fiber w ((hx'.mul_left (c+1)).sub hy') (by linarith)
  have : Finite {a // w a = b} := by
    by_contra! hinf
    apply exp_ne_zero (f b)
    rw [← summable_const_iff (β := {a // w a = b})]
    refine (hx'.summable.subtype (fun a => w a = b)).congr fun a => ?_
    exact congrArg (fun y => exp (f y)) a.property
  let := Fintype.ofFinite {a // w a = b}
  refine ⟨b, inferInstance, (mul_pos_iff_of_pos_left (exp_pos (f b))).mp ?_⟩
  rw [Finset.mul_sum]
  rw [tsum_fintype] at hb
  apply lt_of_lt_of_eq hb
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [a.property, exp_add]
  ring
variable {I : Type} [Fintype I] {m p : ℕ} {D q : ℝ}
def proj (t : ℕ) : {x : Exps I m × ℕ // total p x = t} ↪ Exps I m where
  toFun x := x.val.1
  inj' := by
    rintro ⟨⟨e, n⟩, hn⟩ ⟨⟨f, l⟩, hl⟩ (hef : e = f)
    subst f
    have : n = l := Nat.add_left_cancel (hn.trans hl.symm)
    subst l
    rfl
lemma moment_grid (I : Type) [Fintype I] (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    ∃ E : ℝ, ∃ g : Finset (Exps I m),
      (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
      0 < ∑ e ∈ g, (bound I + 1 - exp (q/2 * err p D E e)) := by
  obtain ⟨t, inst, h⟩ := condition (total p) (fun t => -q * t) _
    (tilt_total (I := I) hp hq small hD)
  refine ⟨t, Finset.univ.map (proj (p := p) t), ?_, ?_⟩
  · intro e
    rw [Finset.mem_map, ← cast_natEnergy, Nat.cast_le]
    constructor
    · rintro ⟨⟨⟨e, n⟩, h⟩, _, rfl⟩
      exact (Nat.le_add_right _ n).trans h.le
    · rintro h
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
      exact ⟨⟨(e, n), hn.symm⟩, Finset.mem_univ _, rfl⟩
  · rw [Finset.sum_map]
    apply lt_of_lt_of_eq h
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [x.property]
    rfl
variable {a b c τ θ B : ℝ}
lemma charge {x z : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hx : x ≤ θ * z) (y : ℝ) (hy : 1 ≤ y + θ * exp z) :
    (a+c) * θ * (B - exp z) ≤ c * y - a * exp x := by
  have hexp : exp x ≤ 1 + θ * exp z := by
    apply (exp_le_exp.mpr hx).trans
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ z)
      (sub_nonneg.mpr hθ') hθ.le (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
    exact h.trans (add_le_add_left (sub_le_self _ hθ.le) _)
  have h₁ := mul_le_mul_of_nonneg_left hy hc.le
  have h₂ := mul_le_mul_of_nonneg_left hexp ha
  linarith
lemma charge_err {r : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hq : 0 < q) (hD : 0 < D)
    (hb : b ≤ θ * (q*D) / 2) (hτ : 1 ≤ θ * (q*D) / 2 * τ) (hr : 0 ≤ r) :
    (a+c) * θ * (B - exp (q/2 * r)) ≤
      c * (if r ≤ τ*D then 1 else 0) - a * exp (b * (r / D)) := by
  apply charge ha hc hθ hθ' hcost
  · calc
      _ ≤ θ * (q*D) / 2 * (r / D) := by gcongr
      _ = _ := by field_simp
  · split
    · exact le_add_of_nonneg_right (by positivity)
    · next hr =>
      rw [zero_add]
      calc
        _ ≤ θ * (q/2 * (τ*D)) := hτ.trans_eq (by ring)
        _ ≤ θ * (q/2 * r) := by gcongr; exact le_of_not_ge hr
        _ ≤ _ := by
          gcongr
          exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
lemma concentrated_of_rate (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * (bound I + 1) ≤ c - a)
    (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (rate : q * D = oddH m)
    (hb : b ≤ θ * oddH m / 2) (hτ : 1 ≤ θ * oddH m / 2 * τ) :
    Concentrated I m p D b τ a c := by
  obtain ⟨E, g, hg, hpos⟩ := moment_grid I hp hq small rate
  refine ⟨E, g, hg, ?_⟩
  have count : ((good g p D E τ).card : ℝ) =
      ∑ e ∈ g, if err p D E e ≤ τ * D then (1 : ℝ) else 0 := by
    rw [good, ← Finset.sum_filter]
    simp
  rw [count, ← sub_pos, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply lt_of_lt_of_le (mul_pos (show 0 < (a+c)*θ by positivity) hpos)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← rate] at hb hτ
  apply charge_err ha hc hθ hθ' hcost hq hD hb hτ
  exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sub_nonneg.mpr ((hg e).mp he))
open Filter
lemma grows : Tendsto oddH atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (show (0 : ℝ) < 1/2 by norm_num))
  intro n
  rw [Finset.mul_sum, oddH, Fin.sum_univ_eq_sum_range (fun j => 1 / (2*(j : ℝ)+1))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_mul_div_comm, one_mul]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)
lemma exists_theta (ha : 0 ≤ a) (hac : a < c) (hB : 0 < B) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ (a+c) * θ * B ≤ c - a := by
  have : 0 < a+c := by linarith
  have : 0 < c-a := by linarith
  refine ⟨min 1 ((c - a) / ((a+c)*B)), by positivity, min_le_left _ _, ?_⟩
  rw [mul_comm (a+c), mul_assoc, ← le_div_iff₀ (by positivity)]
  exact min_le_right _ _
theorem concentration : Concentration := by
  intro I _ b τ a c _ hτ ha hac
  obtain ⟨θ, hθ, hθ', hcost⟩ :=
    exists_theta ha hac (show 0 < bound I + 1 by unfold bound; positivity)
  have hb : Tendsto (fun m => θ * oddH m / 2) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact (grows.const_mul_atTop hθ).atTop_mul_const (by positivity)
  apply eventually_atTop.mp
  filter_upwards [grows.eventually (eventually_gt_atTop 0),
    hb.eventually (eventually_ge_atTop b),
    (hb.atTop_mul_const hτ).eventually (eventually_ge_atTop 1)] with m hm hm₁ hm₂
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (oddH m * m^2)
  refine ⟨T₀, fun T p hT hp => ?_⟩
  have hT' := hT₀.trans_le (Nat.cast_le.mpr hT)
  have : 0 < (T : ℝ) := lt_of_le_of_lt (by positivity) hT'
  have hD : 0 < T * (p : ℝ)^m := by positivity
  refine concentrated_of_rate ha (ha.trans_lt hac) hθ hθ' hcost hp (div_pos hm hD) hD
    ?_ (div_mul_cancel₀ _ hD.ne') hm₁ hm₂
  field_simp
  exact hT'.le
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Concentration
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
lemma slots_ge (n k Q : ℕ) : 10 ^ 6 ≤ slots n k Q := by
  unfold slots
  apply le_trans (show 10^6 ≤ 3^20 from by norm_num)
  gcongr
  · norm_num
variable {α : Type} [Fintype α] {m p k B Q : ℕ}
lemma exp_le_three : Real.exp 1 ≤ 3 :=
  Real.exp_one_lt_d9.le.trans (by norm_num)
lemma bound_le : bound α + 1 ≤ coarse (Fintype.card α) := by
  have h := Real.exp_nat_mul 1 5
  rw [mul_one, Nat.cast_ofNat] at h
  unfold bound coarse
  rw [h]
  push_cast
  gcongr
  calc
    _ ≤ 2 * (3 : ℝ)^5 := by gcongr; exact exp_le_three
    _ ≤ _ := by norm_num
lemma le_oddH (n : ℕ) : 1/2 * n ≤ oddH (3 ^ n) := by
  have h : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact exp_le_three
  calc
    _ ≤ 1/2 * Real.log ↑(3 ^ n : ℕ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      gcongr
      exact le_mul_of_one_le_right (by positivity) h
    _ ≤ 1/2 * harmonic (3 ^ n) := by
      gcongr
      simpa only [Nat.floor_natCast] using log_le_harmonic_floor ↑(3 ^ n : ℕ) (by positivity)
    _ ≤ _ := by
      unfold harmonic
      push_cast
      rw [Finset.mul_sum, oddH, Fin.sum_univ_eq_sum_range (fun j => 1 / (2*(j : ℝ)+1))]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← one_div, div_mul_div_comm, one_mul]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
lemma oddH_le : oddH m ≤ m := by
  calc
    _ ≤ ∑ _ : Fin m, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
    _ = _ := by simp
lemma concentrate_aux (hp : 0 < p) (hk : 0 < k) {R : ℝ} (hR : 1 ≤ R)
    (hc : (2*Q+1) * (bound α + 1) ≤ R)
    (hm : (2 : ℝ) * k * R ≤ oddH m)
    (hB : (m : ℝ) ^ 3 * (p : ℝ) ^ m ≤ B) :
    Concentrated α m p (k * (B : ℝ)) 0 (1 / k) Q (Q + 1) := by
  have : 0 < R := zero_lt_one.trans_le hR
  have hH : 0 < oddH m := lt_of_lt_of_le (by positivity) hm
  have : (0 : ℝ) < m := hH.trans_le oddH_le
  have : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB
  have hD : 0 < k * (B : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine concentrated_of_rate (θ := 1/R) (by positivity) (by positivity) (by positivity)
    ((div_le_one (by positivity)).mpr hR) ?_ hp (div_pos hH hD) hD ?_
    (div_mul_cancel₀ _ hD.ne') (by positivity) ?_
  · field_simp
    linarith
  · field_simp
    calc
      _ ≤ (m : ℝ) * m^2 * (p : ℝ)^m := by gcongr; exact oddH_le
      _ = (m : ℝ)^3 * (p : ℝ)^m := by ring
      _ ≤ _ := hB.trans (le_mul_of_one_le_left (by positivity) hk1)
  · field_simp
    linarith
lemma concentrate (hp : 0 < p) (hk : 0 < k) (hm : m = slots (Fintype.card α) k Q)
    (hB : m ^ 3 * p ^ m ≤ B) :
    Concentrated α m p (k * (B : ℝ)) 0 (1 / k) Q (Q + 1) := by
  refine concentrate_aux hp hk (R := (2*(Q : ℝ)+1) * coarse (Fintype.card α)) ?_ ?_ ?_
    (by exact_mod_cast hB)
  · unfold coarse
    push_cast
    apply one_le_mul_of_one_le_of_one_le
    all_goals exact le_add_of_nonneg_left (by positivity)
  · exact mul_le_mul_of_nonneg_left bound_le (by positivity)
  · rw [hm, slots]
    refine le_trans ?_ (le_oddH _)
    push_cast
    linarith
lemma grid (hp : 0 < p) (hk : 0 < k) (hm : m = slots (Fintype.card α) k Q)
    (hB : m ^ 3 * p ^ m ≤ B) :
    ∃ cut : ℝ, ∃ ok bad : Finset (Exps α m),
      Q * bad.card < ok.card ∧
      (∀ e, shiftEn p e ≤ cut ↔ e ∈ ok ∨ e ∈ bad) ∧
      ∀ e ∈ ok, ∀ i : α, |rowWt p i e - k * B| ≤ B := by
  classical
  obtain ⟨cut, g, hg, hc⟩ := concentrate hp hk hm hB
  let ok := good g p (k * (B : ℝ)) cut (1 / k)
  have sub : ok ⊆ g := Finset.filter_subset _ _
  refine ⟨cut, ok, g \ ok, ?_, ?_, ?_⟩
  · have : Q * g.card < (Q + 1) * ok.card := by
      simp only [zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
      rwa [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rwa [← Finset.card_sdiff_add_card_eq_card sub, mul_add, add_mul, one_mul,
      (add_comm) (Q * ok.card), Nat.add_lt_add_iff_right] at this
  · intro e
    rw [← hg, ← Finset.mem_union, Finset.union_sdiff_of_subset sub]
  · intro e he i
    obtain ⟨heg, he⟩ := Finset.mem_filter.mp he
    rw [err, one_div, inv_mul_cancel_left₀ (by positivity : (k:ℝ) ≠ 0)] at he
    apply le_trans _ ((le_add_of_nonneg_right (sub_nonneg.mpr ((hg e).mp heg))).trans he)
    unfold dev
    apply Finset.single_le_sum (f := fun j => |rowWt p j e - k * B|) (fun _ _ => abs_nonneg _)
    exact Finset.mem_univ i
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Exponents
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)
variable {α : Type} [Fintype α] {p m B : ℕ}
def above (e : Exps α (m+1)) : Exps α m :=
  Finsupp.equivFunOnFinite.symm (fun a => e (a.1,a.2.succ))
def plug (x : Exps α m × (α → Fin B)) : Exps α (m+1) :=
  Finsupp.equivFunOnFinite.symm fun a =>
    Fin.cases (x.2 a.1).val (fun j => x.1 (a.1,j)) a.2
lemma above_plug (x : Exps α m × (α → Fin B)) : above (plug x) = x.1 := by
  ext ⟨i,j⟩
  simp [plug, above]
lemma base_plug (x : Exps α m × (α → Fin B)) (i : α) :
    plug x (i,0) = (x.2 i).val := by
  simp [plug]
lemma plug_inj : Function.Injective (plug (α:=α) (m:=m) (B:=B)) := by
  intro x y h
  refine Prod.ext ?_ (funext fun i => Fin.ext ?_)
  · rw [← above_plug, ← above_plug y, h]
  · rw [← base_plug, ← base_plug, h]
section
lemma box (s : Finset (Exps α m)) (B : ℕ) :
    ∃ t : Finset (Exps α (m+1)), t.card = s.card * B ^ Fintype.card α ∧
      ∀ e, e ∈ t ↔ above e ∈ s ∧ ∀ i, e (i,0) < B := by
  classical
  refine ⟨(s ×ˢ Finset.univ).image (plug (B:=B)), ?_, fun e => ?_⟩
  · rw [Finset.card_image_of_injective _ plug_inj, Finset.card_product, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [above_plug]
    refine ⟨(Finset.mem_product.mp hx).1, fun i => ?_⟩
    rw [base_plug]
    exact (x.2 i).isLt
  · rintro ⟨he, hb⟩
    refine ⟨(above e, fun i => ⟨_, hb i⟩),
      Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩, ?_⟩
    ext ⟨i,j⟩
    cases j using Fin.cases <;> simp [plug, above]
def en {s : ℕ} (p : ℕ) (a : α × Fin s) : ℝ :=
  ↑(2 * a.2.val - 1 : ℕ) * wt p a
lemma en_above (e : Exps α (m+1)) :
    weight (en p) e = shiftEn p (above e) := by
  have h (j : ℕ) : 2 * (j + 1) - 1 = 2*j+1 := by omega
  simp [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type,
    Fin.sum_univ_succ, en, wt, above, h]
lemma scaledWt_above (v : α → ℝ) (e : Exps α (m+1)) :
    weight (scaledWt p v) e =
      ∑ i, v i * (e (i,0) + rowWt p i (above e)) := by
  classical
  simp [rowWt, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type,
    Fin.sum_univ_succ, scaledWt, wt, above]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm _ (v i), mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
lemma wt_above (e : Exps α (m+1)) :
    weight (wt p) e = ∑ i, (e (i,0) + rowWt p i (above e)) := by
  have : scaledWt (s:=m+1) p (fun _ : α => 1) = wt p := by
    funext a
    rw [scaledWt, one_mul]
  rw [← this, scaledWt_above]
  simp only [one_mul]
end
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.SimultaneousTests
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
variable {α K : Type} [Fintype α] [Field K] {m p k B L : ℕ}
def RegularRows (p : ℕ) (center tol : ℝ) (f : WP α (m+1) K) : Prop :=
  OnSupp (fun e => ∀ i, |rowWt p i (above e) - center| ≤ tol) f
theorem count {ι : Type} [Fintype ι] {D D' : ℝ} (hp : 0 < p) (hk : 0 < k)
    (hm : m = slots (Fintype.card α) k (Fintype.card ι * L ^ Fintype.card α))
    (hB0 : 0 < B) (hB : m ^ 3 * p ^ m ≤ B)
    (hD : (Fintype.card α : ℝ) * (k + 2) * B ≤ D) (hD' : D' < L * B)
    (test : ι → WP α (m+1) K →ₐ[K] WP α (m+1) K)
    (hwt : ∀ i {f}, Deg (wt p) D f → Deg (wt p) D' (test i f))
    (hen : ∀ i {d f}, Deg (en p) d f → Deg (en p) d (test i f)) :
    ∃ f, f ≠ 0 ∧ Deg (wt p) D f ∧ ∀ i, RegularRows p (k * B) B (test i f) := by
  obtain ⟨cut, ok, bad, hc, hcut, hok⟩ := grid hp hk hm hB
  obtain ⟨U, hcu, hu⟩ := box ok B
  obtain ⟨V, hcv, hv⟩ := box bad (L * B)
  have hcard : Fintype.card (ι × V) < U.card := by
    rw [Fintype.card_prod, Fintype.card_coe, hcv, hcu, mul_pow,
      ← mul_assoc bad.card, ← mul_assoc, mul_comm bad.card, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hc (by positivity)
  let ℓ : ι × V → WP α (m+1) K →ₗ[K] K := fun (i, e) =>
    (lcoeff K e.val).comp (test i).toLinearMap
  obtain ⟨f, hf, hsupp, hkill⟩ := OAI.NumberTheory.ABC.Count.solve hcard ℓ
  have hfwt : Deg (wt p) D f := by
    intro e he
    obtain ⟨he', hb⟩ := (hu e).mp (hsupp he)
    rw [wt_above]
    calc
      _ ≤ ∑ _ : α, ((k:ℝ) + 2) * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h : (e (i,0) : ℝ) < B := Nat.cast_lt.mpr (hb i)
        linarith only [h, (abs_le.mp (hok _ he' i)).2]
      _ ≤ D := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        exact hD
  have hfen : Deg (en p) cut f := by
    intro e he
    rw [en_above, hcut]
    exact Or.inl ((hu e).mp (hsupp he)).1
  refine ⟨f, hf, hfwt, fun i e he => ?_⟩
  have he' : Finsupp.weight (en p) e ≤ cut := hen i hfen e he
  rw [en_above, hcut] at he'
  rcases he' with h|h
  · exact hok _ h
  · have hev : e ∈ V := by
      refine (hv e).mpr ⟨h, fun j => ?_⟩
      have h' := ((nsmul_le_weight (wt_nonneg p) e (j,0)).trans
        (hwt i hfwt e he)).trans_lt hD'
      rw [wt, Fin.val_zero, pow_zero, nsmul_eq_mul, mul_one] at h'
      exact_mod_cast h'
    exact (mem_support_iff.mp he (hkill (i,⟨e,hev⟩))).elim
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Divisibility
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime] [NeZero s] {α σ R : Type} [CommRing R]
variable [DecidableEq α]
variable (p) in
def share (i : α) (r : α → ℕ) : WP α s R →ₐ[R] WP α s R :=
  waeval (p := p) fun j => wx i ^ r j * (if j = i then 1 else wx j)
def baseWt (i : α) (a : α × Fin s) : ℝ :=
  if a = (i, 0) then 1 else 0
variable {w : σ → ℝ} {i : α} {r : α → ℕ}
  {f : WP α s R} {d : ℝ}
lemma low_of_share (hf : Low (baseWt i) d (share p i r f)) (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G))
    (x : α → W p s (MvPolynomial σ R))
    (hi : x i = G ^ r i) (hdiv : ∀ j, G ^ r j ∣ x j) :
    Low w d (waeval x f) := by
  choose Y hY using hdiv
  let z := fun j => if j = i then G else Y j
  rw [show waeval x f = waeval z (share p i r f) by
    rw [share, algHom_waeval]
    refine waeval_congr (fun j => ?_) f
    rw [map_mul, map_pow, map_waeval_wx]
    by_cases hj : j = i
    · subst j; simpa [z] using hi
    · simpa [hj, z] using hY j]
  refine hf.waeval fun j a => ?_
  unfold baseWt
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simpa only [z, ↓reduceIte, W.base_apply] using hG
  · exact Low.any hw
inductive Var (α : Type)
  | g
  | y (j : α)
  | δ (j : α)
open Var
def pack {A : Type} (G : A) (Y Δ : α → A) : Var α → A
  | g => G
  | y j => Y j
  | δ j => Δ j
def charge (p k : ℕ) : Var α × Fin s → ℝ
  | (g, a) => if a = 0 then 1 else 0
  | (y _, _) => 0
  | (δ _, a) => k * (p : ℝ) ^ a.val
variable {k : ℕ}
omit [Fact p.Prime] [DecidableEq α] in
lemma charge_nonneg (v : Var α × Fin s) : 0 ≤ charge p k v := by
  unfold charge; split
  · split <;> positivity
  · exact le_rfl
  · positivity
omit [DecidableEq α] in
lemma low_g :
    Low (charge p k) 1 (W.base (wx (p := p) (s := s) (R := R) (g (α := α)))) := by
  rw [base_wx]; exact Low.X (by simp [charge])
omit [DecidableEq α] in
lemma low_specialize {q : WP (Var α) s R} (hq : Low (charge p k) d q)
    (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (Y Δ : α → W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G)) (hΔ : ∀ j, WLow w k (Δ j)) :
    Low w d (waeval (pack G Y Δ) q) := by
  refine hq.waeval ?_
  rintro (_ | j | j) a
  · change Low w (if a = 0 then 1 else 0) (G.slot a)
    split
    · subst a; exact hG
    · exact Low.any hw
  · exact Low.any hw
  · exact hΔ _ _
open OAI.NumberTheory.ABC.Vanishing
def slide (p : ℕ) (i : α) (r : α → ℕ) : Var α × Fin s → ℕ
  | (y j, a) => if j = i ∧ a = 0 then r j - 1 else r j * p ^ a.val
  | _ => 0
variable [CharP R p]
lemma slide_root (hi : ¬ p ∣ r i) :
    let Y' : α → W p s (WP (Var α) s R) :=
      fun j => W.map (Shear.send (y i, 0) (slide p i r)) (wx (y j))
    ∃ v, Y' i = v ^ r i ∧ ∀ j, v ^ r j ∣ Y' j := by
  intro Y'
  let U : W p s (WP (Var α) s R) :=
    W.mk fun a => if a = 0 then 1 else X (y i, a)
  have hU : W.base U = 1 := by simp [W.base_apply, U]
  obtain ⟨u, hu⟩ := Stability.root hi U hU
  have hri : 0 < r i := Nat.pos_of_ne_zero (fun h => hi (h ▸ dvd_zero p))
  have hu' : IsUnit u := by
    have : IsUnit (u ^ r i) := by rw [hu, W.isUnit_iff, hU]; exact isUnit_one
    exact isUnit_of_dvd_unit (dvd_pow_self u hri.ne') this
  let x : W p s (WP (Var α) s R) := W.teich (X (y i, 0))
  have he : Y' i = (x * u) ^ r i := by
    rw [mul_pow, hu]
    refine W.ext fun a => ?_
    rw [show x ^ r i = W.teich ((X (y i, 0)) ^ r i) from (map_pow _ _ _).symm,
      W.slot_teich_mul]
    by_cases ha : a = 0
    · subst a; simp [Y', slide, U, ← pow_succ, Nat.sub_add_cancel hri]
    · simp [Y', slide, U, ha, pow_mul]
  refine ⟨_, he, fun j => ?_⟩
  by_cases hj : j = i
  · subst j; exact he.symm.dvd
  rw [mul_pow]
  have ey : Y' j = x ^ r j * wx (y j) := by
    refine W.ext fun a => ?_
    rw [show x ^ r j = W.teich ((X (y i, 0)) ^ r j) from (map_pow _ _ _).symm,
      W.slot_teich_mul]
    simp [Y', slide, hj, pow_mul]
  rw [ey]
  exact mul_dvd_mul_left _ ((hu'.pow _).dvd)
lemma low_free_formal (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f)) :
    Low (charge p 0) d
      (waeval (fun j => wx (p := p) (R := R) g ^ r j * wx (y j)) f) := by
  apply Stability.low_of_shear (r := slide p i r) (b := (y i, 0)) (v := charge p 0)
  · intro z; rw [show charge p 0 (y i, (0 : Fin s)) = 0 from rfl, mul_zero, add_zero]
  obtain ⟨v, hv, hd⟩ := slide_root (s := s) (R := R) hi
  rw [algHom_waeval]
  simp only [map_mul, map_pow,
    Stability.map_wx_same (r := slide p i r) _ g (fun _ => rfl)]
  refine low_of_share hf charge_nonneg (wx g * v) ?_ _ ?_ ?_
  · rw [map_mul]
    exact low_g.mul_right charge_nonneg
  · rw [mul_pow, ← hv]
  · intro j
    rw [mul_pow]
    exact mul_dvd_mul_left _ (hd j)
lemma low_free (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G))
    (x : α → W p s (MvPolynomial σ R)) (hdiv : ∀ j, G ^ r j ∣ x j) :
    Low w d (waeval x f) := by
  choose Y hY using hdiv
  have h := low_specialize (low_free_formal hi hf) hw G Y 0 hG (fun _ => WLow.zero)
  rw [funext hY]
  simpa only [algHom_waeval, map_mul, map_pow, map_waeval_wx, pack] using h
def shrink (p k : ℕ) : Var α × Fin s → ℕ
  | (δ _, a) => k * p ^ a.val
  | _ => 0
lemma low_translated_formal (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hk : ∀ j, s + r j ≤ k + 1) :
    Low (charge p k) d
      (waeval (fun j => wx (p := p) (R := R) g ^ r j * wx (y j) + wx (δ j)) f) := by
  apply Stability.low_of_shear (r := shrink p k) (b := (g, 0)) (v := charge p 0)
  · rintro ⟨(_ | j | j), a⟩ <;> simp [shrink, charge]
  rw [algHom_waeval]
  refine low_free hi hf charge_nonneg _ low_g _ fun j => ?_
  rw [map_add, map_mul, map_pow, Stability.map_wx_same _ g (fun _ => rfl)]
  refine dvd_add (dvd_mul_right _ _) ?_
  let G := wx (p := p) (s := s) (R := R) (g (α := α))
  calc
    _ ∣ W.teich (W.base G) ^ k := Stability.dvd_teich_power _ (hk j)
    _ ∣ _ := by
      refine ⟨wx (δ j), W.ext fun a => ?_⟩
      rw [← map_pow, W.slot_teich_mul]
      simp [shrink, G, pow_mul]
theorem stability (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hk : ∀ j, s + r j ≤ k + 1) (hw : ∀ a, 0 ≤ w a)
    {G : W p s (MvPolynomial σ R)} {Y Δ : α → W p s (MvPolynomial σ R)}
    (hG : Low w 1 (W.base G)) (hΔ : ∀ j, WLow w k (Δ j)) :
    Low w d (waeval (fun j => G ^ r j * Y j + Δ j) f) := by
  have h := low_specialize (low_translated_formal hi hf hk) hw G Y Δ hG hΔ
  simpa only [algHom_waeval, map_add, map_mul, map_pow, map_waeval_wx, pack] using h
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- OAI.NumberTheory.Vojta.Geometry.WittDifferential
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.WittDifferential
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R A : Type*} [CommRing R] [CommRing A] {σ : Type*}
omit [NeZero s] in
theorem witt_mem (S : Subring R) (x : W p s R) :
    x ∈ (W.map S.subtype).range ↔ ∀ j, x.slot j ∈ S := by
  constructor
  · rintro ⟨y, rfl⟩ j; exact (y.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨x.slot j, h j⟩, rfl⟩
section
variable [CharP R p]
private theorem slot_mul_starts {j : Fin s} (x y : W p s R) (hx : x.Starts j.val) :
    (x*y).slot j = W.base y ^ (p ^ j.val) * x.slot j := by
  have hy : W.Starts 1 (y - W.teich (W.base y)) := W.starts_one_iff.mpr (by simp)
  have hs := hx.mul hy
  rw [← W.slot_teich_mul,
    show x*y = W.teich (W.base y) * x + x*(y-W.teich (W.base y)) by ring,
    W.slot_add_of_starts _ _ (hs.mono (Nat.le_succ _)), hs _ (Nat.lt_succ_self _), add_zero]
private theorem symbol_aux [Fintype σ] (φ : A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x y : σ → W p s R) (h : ∀ i, (x i - y i).Starts j.val) (f : MvPolynomial σ A) :
    (eval₂Hom φ x f - eval₂Hom φ y f).Starts j.val ∧
      (eval₂Hom φ x f - eval₂Hom φ y f).slot j =
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) *
        (x i - y i).slot j := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [W.Starts.zero]
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [W.slot_add_of_starts _ _ hg.1, hf.2, hg.2]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X f k hf =>
    have hxy : W.base (x k) = W.base (y k) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact h k 0 hj)
    rw [map_mul, map_mul, eval₂Hom_X', eval₂Hom_X',
      show eval₂Hom φ x f * x k - eval₂Hom φ y f * y k =
        (eval₂Hom φ x f - eval₂Hom φ y f) * y k + (x k-y k) * eval₂Hom φ x f by ring]
    refine ⟨(hf.1.mul_right _).add ((h k).mul_right _), ?_⟩
    rw [W.slot_add_of_starts _ _ ((h k).mul_right _), slot_mul_starts _ _ hf.1,
      slot_mul_starts _ _ (h k), hf.2, Finset.mul_sum]
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval₂Hom_X', add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [← hxy]
      exact Finset.sum_congr rfl fun _ _ => by rw [← iterateFrobenius_def]; ring
    · rw [Finset.sum_eq_single k]
      · simp [iterateFrobenius_def]
      · intro i _ ne; simp [Ne.symm ne]
      · simp
def cut (j : Fin s) (x : W p s R) : W p s R :=
  W.mk (fun k => if k.val < j.val then x.slot k else 0)
theorem symbol_cut [Fintype σ] (φ : A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x : σ → W p s R) (f : MvPolynomial σ A) :
    (eval₂Hom φ (fun i => cut j (x i)) f).slot j =
    (eval₂Hom φ x f).slot j -
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) * (x i).slot j := by
  have hsplit (i : σ) : x i - cut j (x i) =
      W.mk (fun k => if k.val < j.val then 0 else (x i).slot k) := by
    rw [sub_eq_iff_eq_add]
    apply W.ext
    intro k
    rw [W.slot_add_of_disjoint]
    · by_cases h : k < j <;> simp [cut, h]
    · intro l
      by_cases h : l < j <;> simp [cut, h]
  have hs := symbol_aux φ j hj x (fun i => cut j (x i)) (fun i => by
    rw [hsplit]
    exact fun k hk => ite_eq_left hk) f
  rw [eq_sub_iff_add_eq]
  calc
    _ = (eval₂Hom φ (fun i => cut j (x i)) f).slot j +
        (eval₂Hom φ x f - eval₂Hom φ (fun i => cut j (x i)) f).slot j := by
      simp only [hs.2, hsplit, lt_self_iff_false, ↓reduceIte]
    _ = _ := by rw [← W.slot_add_of_starts _ _ hs.1, add_sub_cancel]
end
end OAI.NumberTheory.Vojta.Geometry.WittDifferential
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.WittTransition.Filtration
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt
structure EnergyFiltration (R : Type*) [CommRing R] where
  has : ℝ → R → Prop
  zero {d} : has d 0
  weaken {d e x} : has d x → d ≤ e → has e x
  add {d x y} : has d x → has d y → has d (x + y)
  neg {d x} : has d x → has d (-x)
  one : has 0 1
  mul {d e x y} : has d x → has e y → has (d + e) (x * y)
namespace EnergyFiltration
variable {R A σ ι : Type*} [CommRing R] [CommRing A] (F : EnergyFiltration R) {d e : ℝ}
lemma sub {x y} (hx : F.has d x) (hy : F.has d y) : F.has d (x - y) :=
  sub_eq_add_neg x y ▸ F.add hx (F.neg hy)
lemma pow {x} (hx : F.has d x) (n : ℕ) : F.has (n * d) (x ^ n) := by
  induction n with
  | zero => simpa using F.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact F.mul ih hx
lemma sum {x : ι → R} {s : Finset ι} (h : ∀ i ∈ s, F.has d (x i)) :
    F.has d (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => F.add) F.zero h
lemma prod {x : ι → R} {d : ι → ℝ} {s : Finset ι} (h : ∀ i ∈ s, F.has (d i) (x i)) :
    F.has (∑ i ∈ s, d i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact F.mul h.1 (ih h.2)
lemma powerProduct {x : σ → R} {w : σ → ℝ}
    (h : ∀ i, F.has (w i) (x i)) (m : σ →₀ ℕ) :
    F.has (Finsupp.weight w m) (∏ i ∈ m.support, x i ^ m i) := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact F.prod (fun i _ => by rw [nsmul_eq_mul]; exact F.pow (h i) _)
lemma eval₂_of_degree (φ : A →+* R) (hc : ∀ a, F.has 0 (φ a)) {x : σ → R}
    (hd : 0 ≤ d) (hx : ∀ i, F.has d (x i)) {f : MvPolynomial σ A} (he : f.totalDegree ≤ e) :
    F.has (e * d) (eval₂Hom φ x f) := by
  change F.has _ (eval₂ ..)
  rw [eval₂_eq]
  refine F.sum fun m hm => F.weaken (F.mul (hc _) (F.powerProduct hx m)) ?_
  simpa [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_mul] using
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (le_totalDegree hm)).trans he) hd
def poly (w : σ → ℝ) : EnergyFiltration (MvPolynomial σ R) where
  has d f := ∀ m, F.has (d - Finsupp.weight w m) (AddMonoidAlgebra.coeff f m)
  zero _ := by rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact F.zero
  weaken h le m := F.weaken (h m) (by gcongr)
  add h g m := by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact F.add (h m) (g m)
  neg h m := by rw [coeff_neg]; exact F.neg (h m)
  one m := by
    classical
    rw [coeff_one]
    split
    · subst m; simpa using F.one
    · exact F.zero
  mul h g m := by
    classical
    rw [coeff_mul]
    refine F.sum ?_
    rintro ⟨a, b⟩ hab
    obtain rfl : a+b = m := Finset.mem_antidiagonal.mp hab
    exact F.weaken (F.mul (h a) (g b)) (by rw [map_add]; linarith)
lemma poly_C (w : σ → ℝ) {x} (h : F.has d x) : (F.poly w).has d (C x) := by
  classical
  intro m
  rw [coeff_C]
  split
  · subst m; simpa using h
  · exact F.zero
lemma poly_X (w : σ → ℝ) (i : σ) : (F.poly w).has (w i) (X i) := by
  classical
  intro m
  rw [coeff_X]
  split
  · subst m; simpa [Finsupp.weight_apply] using F.one
  · exact F.zero
section
open AddMonoidAlgebra
private lemma single_rees (x : R) :
    (∀ a, F.has a ((single d x).coeff a)) ↔ F.has d x := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact F.zero
private def rees : Subring (AddMonoidAlgebra R ℝ) := {
  carrier := {x | ∀ a, F.has a (x.coeff a)}
  zero_mem' := fun _ => F.zero
  one_mem' := (F.single_rees (d := 0) 1).mpr F.one, add_mem' hx hy a := F.add (hx a) (hy a)
  neg_mem' hx a := F.neg (hx a)
  mul_mem' hx hy a := by
    rw [coeff_mul_apply_left]
    unfold Finsupp.sum
    refine F.sum fun b _ => ?_
    simpa using F.mul (hx b) (hy (-b+a))
}
variable {p s : ℕ} [Fact p.Prime]
private theorem witt_rees {x : W p s R} :
    (∀ j : Fin s, F.has (d * p ^ j.val) (x.slot j)) ↔
    W.teich (single d (1 : R)) * W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map F.rees.subtype).range := by
  rw [WittDifferential.witt_mem]
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul, single_pow, one_pow, W.slot_map]
  change _ ↔ single _ 1 * single 0 _ ∈ _
  rw [single_mul_single, add_zero, one_mul, nsmul_eq_mul, Nat.cast_pow, mul_comm _ d]
  exact (F.single_rees _).symm
end
structure Allowance where
  val : ℕ → ℝ
  nn : 0 ≤ val 0
  mono : Monotone val
  supadd : ∀ i j, val i + val j ≤ val (i+j)
lemma Allowance.nonneg (a : Allowance) (i : ℕ) :
    0 ≤ a.val i := a.nn.trans (a.mono i.zero_le)
variable {p s : ℕ} [Fact p.Prime]
open AddMonoidAlgebra in
private theorem witt_allowance {x : W p s R} (a : Allowance) :
    (∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)) ↔
    ∀ i : Fin s, W.teich (single (d + a.val i.val) (1 : R)) *
      W.map (singleZeroRingHom (M := ℝ)) (W.trunc (t := i.val + 1) i.isLt x) ∈
        (W.map F.rees.subtype).range := by
  simp only [← witt_rees, W.slot_trunc]
  constructor
  · intro h i j
    refine F.weaken (h _) ?_
    rw [Fin.val_castLE]
    have : a.val j.val ≤ a.val i.val := a.mono (Nat.le_of_lt_succ j.isLt)
    gcongr
  · intro h j; exact h j (Fin.last _)
private theorem witt_sum {a : Allowance} {x : ι → W p s R} {u : Finset ι}
    (h : ∀ b ∈ u, ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((x b).slot j)) :
    ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((∑ b ∈ u, x b).slot j) := by
  simp only [witt_allowance] at h ⊢
  intro i
  rw [map_sum, map_sum, Finset.mul_sum]
  exact sum_mem fun b hb => h b hb i
variable [CharP R p]
def witt (a : Allowance) : EnergyFiltration (W p s R) where
  has d x := ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)
  zero j := by rw [W.slot_zero]; exact F.zero
  weaken h le j := F.weaken (h j) (by gcongr)
  add hx hy := by
    simp only [witt_allowance] at hx hy ⊢
    intro i; rw [map_add, map_add, mul_add]; exact add_mem (hx i) (hy i)
  neg hx := by
    simp only [witt_allowance] at hx ⊢
    intro i; rw [map_neg, map_neg, mul_neg]; exact neg_mem (hx i)
  one j := by
    rw [← map_one W.teich, W.slot_teich]
    split
    · exact F.weaken F.one (by have := a.nonneg j.val; positivity)
    · exact F.zero
  mul {d e x y} hx hy := by
    rw [← W.sum_single x, ← W.sum_single y, Finset.sum_mul]
    refine F.witt_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine F.witt_sum fun j _ k => ?_
    rw [W.single_mul_single, W.slot_single]
    split
    · rename_i hk
      refine F.weaken (F.mul (F.pow (hx i) (p ^ j.val)) (F.pow (hy j) (p ^ i.val))) ?_
      rw [hk, pow_add]
      push_cast
      linarith only [mul_nonneg (sub_nonneg.mpr (a.supadd i.val j.val))
        (show 0 ≤ (p : ℝ)^i.val * p^j.val by positivity)]
    · exact F.zero
end EnergyFiltration
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Substitution
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.Vojta.Geometry.Jacobian
variable {α R : Type} {s p E : ℕ} [Fact p.Prime] [CommRing R]
  {d : ℝ} {f : WP α s R}
section
variable [CharP R p]
def degFil (w : α → ℝ) : EnergyFiltration (MvPolynomial α R) where
  has := Deg w
  zero := Deg.zero
  weaken := Deg.mono
  add := Deg.add
  neg := Deg.neg
  one := Deg.one le_rfl
  mul := Deg.mul
def allowance : EnergyFiltration.Allowance where
  val j := ↑(2 * j - 1 : ℕ)
  nn := by norm_num
  mono := by intro i j h; rw [Nat.cast_le]; omega
  supadd := by intro i j; rw [← Nat.cast_add, Nat.cast_le]; omega
def F : EnergyFiltration (W p s (WP α s R)) :=
  (degFil (en p)).witt allowance
lemma F_wx (i : α) : (F (R:=R) (p:=p) (s:=s)).has 0 (wx i) := by
  intro j
  rw [slot_wx, zero_add]
  exact Deg.X le_rfl
lemma F_waeval (hf : Deg (en p) d f)
    {x : α → W p s (WP α s R)} (hx : ∀ i, F.has 0 (x i)) :
    Deg (en p) d (waeval x f) := by
  refine hf.waeval fun i j => ?_
  have h := hx i j
  rw [zero_add] at h
  exact h
lemma en_pull [Fintype α] (m : Matrix α α (W p s R))
    (hf : Deg (en p) d f) : Deg (en p) d (pull m f) := by
  refine F_waeval hf fun i => F.sum fun j _ => ?_
  dsimp only
  rw [← zero_add (0 : ℝ), Matrix.map_apply]
  refine F.mul ?_ (F_wx j)
  intro h
  rw [W.slot_map, zero_add]
  exact Deg.C (mul_nonneg (allowance.nonneg _) (by positivity))
lemma en_share [DecidableEq α] (i : α) (r : α → ℕ)
    (hf : Deg (en p) d f) : Deg (en p) d (share p i r f) := by
  refine F_waeval hf fun j => ?_
  rw [← zero_add (0 : ℝ)]
  apply F.mul
  · simpa only [mul_zero] using F.pow (F_wx (p:=p) (s:=s) (R:=R) i) (r j)
  · split
    · exact F.one
    · exact F_wx j
end
variable [DecidableEq α]
lemma wt_share (i : α) {r : α → ℕ} (hr : ∀ j, r j ≤ E)
    (hf : Deg (wt p) d f) : Deg (wt p) ((E + 1)*d) (share p i r f) := by
  have h : Deg (scaledWt p (fun _ => E + 1)) ((E + 1)*d) f :=
    hf.scaled (by positivity)
  refine h.waeval_scaled fun j => WDeg.mul ((WDeg.wx.pow _).mono ?_) ?_
  · rw [mul_one]
    exact Nat.cast_le.mpr (hr j)
  · split
    · exact WDeg.one.mono zero_le_one
    · exact WDeg.wx
lemma low_share (i : α) {r : α → ℕ}
    (hf : Low (scaledWt p (fun j => r j)) d f) :
    Low (scaledWt p (fun j => if j = i then 1 else 0)) d (share p i r f) := by
  let v : α → ℝ := fun j => if j = i then 1 else 0
  refine hf.waeval_scaled fun j => ?_
  rw [← add_zero ((r j : ℕ) : ℝ)]
  apply WLow.mul
  · have : (r j : ℝ) = r j * v i := by simp [v]
    rw [this]
    exact WLow.wx_scaled.pow _
  · split
    · exact WLow.one
    · rename_i hj
      have : v j = 0 := ite_eq_right hj
      change WLow (scaledWt p v) 0 (wx (R:=R) (s:=s) (p:=p) j)
      rw [← this]
      exact WLow.wx_scaled
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.InitialPolynomial
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
variable {α β K : Type} [Fintype α] [Field K] {m p E : ℕ}
  {c tol : ℝ} {f : WP α (m+1) K}
lemma regular_low (hf : RegularRows p c tol f) (r : α → ℕ) :
    Low (scaledWt p (fun j => r j)) (↑(∑ j, r j) * (c - tol)) f := by
  intro e he
  rw [scaledWt_above, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith only [(abs_le.mp (hf e he j)).1, (Nat.cast_nonneg (e (j,0)) : (0:ℝ) ≤ _)]
variable [DecidableEq α] [Fact p.Prime]
lemma regular_share (hf : RegularRows p c tol f)
    {i : α} {r : α → ℕ} (h : RegularRows p c tol (share p i r f)) :
    Low (baseWt i) (↑(∑ j, r j) * (c - tol) - (c + tol)) (share p i r f) := by
  intro e he
  have h' := low_share i (regular_low hf r) e he
  simp only [scaledWt_above, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h'
  simp [baseWt, Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [Nat.cast_sum] at h'
  linarith only [h', (abs_le.mp (h e he i)).2]
def Margin (n s E ρ D c tol : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ((t - 1) / n - t / E + (E + s) * ρ) * D ≤ t * (c - tol) - (c + tol)
variable (M : β → (Matrix α α (W p (m+1) K))ˣ)
  {ρ D : ℝ}
lemma target_regular [CharP K p] (hp : E < p)
    (margin : Margin (Fintype.card α) ↑(m+1) E ρ D c tol) (hc : 0 ≤ c + tol)
    (hw : Deg (wt p) D f)
    (hf : ∀ b, RegularRows p c tol (pull (M b).val f))
    (hs : ∀ b i (r : α → ℕ), (∀ j, r j ≤ E) →
      RegularRows p c tol (share p i r (pull (M b).val f))) :
    IsTarget E M ρ D f := by
  refine ⟨hw, ?_⟩
  intro b r hr σ w hw G Y Δ hG hΔ
  refine Low.mono ?_ (margin _ (Nat.cast_nonneg _))
  by_cases h : ∀ i, r i = 0
  · refine (Low.any hw).mono ?_
    simp [h]
    linarith only [hc]
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hi' : ¬ p ∣ r i := fun hd =>
    hp.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hd).trans (hr i))
  refine stability (k:=E+(m+1)) hi' (regular_share (hf b) (hs b i r hr)) ?_ hw hG ?_
  · intro j; have := hr j; omega
  · rw [Nat.cast_add]
    exact hΔ
def test : β × Option (α × (α → Fin (E+1))) →
    WP α (m+1) K →ₐ[K] WP α (m+1) K
  | (b, none) => pull (M b).val
  | (b, some (i,r)) => (share p i (fun j => r j)).comp (pull (M b).val)
theorem initial [Fintype β] [CharP K p] {k B L : ℕ} (hp : E < p) (hk : 0 < k)
    (hm : m = slots (Fintype.card α) k
      (tests (Fintype.card α) (Fintype.card β) E * L ^ Fintype.card α))
    (hB0 : 0 < B) (hB : m ^ 3 * p ^ m ≤ B)
    (hD : (Fintype.card α : ℝ) * (k + 2) * B ≤ D) (hL : (E + 1)*D < L * B)
    (margin : Margin (Fintype.card α) ↑(m+1) E ρ D (k * B) B) :
    ∃ f, f ≠ 0 ∧ IsTarget E M ρ D f := by
  refine Exists.elim (count (Nat.zero_le E |>.trans_lt hp) hk ?_ hB0 hB hD hL
    (test (E:=E) M) ?_ ?_) ?_
  · rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin]
    exact hm
  · rintro ⟨b, _|⟨i,r⟩⟩ f h
    · apply (deg_pull (M b).val h).mono
      exact le_mul_of_one_le_left (le_trans (by positivity) hD) (by simp)
    · rw [test, AlgHom.comp_apply]
      exact wt_share i (fun j => Nat.le_of_lt_succ (r j).isLt) (deg_pull (M b).val h)
  · rintro ⟨b, _|⟨i,r⟩⟩ d f h
    · exact en_pull (M b).val h
    · rw [test, AlgHom.comp_apply]
      exact en_share i (fun j => r j) (en_pull (M b).val h)
  · rintro f ⟨hf, hfwt, ht⟩
    refine ⟨f, hf, target_regular M hp margin (by positivity) hfwt
      (fun b => ht (b, none)) (fun b i r hr => ?_)⟩
    simpa only [test, AlgHom.comp_apply] using
      ht (b, some (i, fun j => ⟨r j, Nat.lt_succ_of_le (hr j)⟩))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Extraction
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Vanishing
variable {p s : ℕ} [Fact p.Prime] {α β R : Type} [Fintype α] [CommRing R]
variable {f : WP α s R}
lemma pull_extract {σ : Type} (c : Matrix α α (W p s R)) (u : W p s (MvPolynomial σ R))
    {δ η : α → W p s (MvPolynomial σ R)} (h : (c.map (W.map C)).mulVec η = δ)
    (m : σ →₀ ℕ) (f : WP α s R) :
    pull c (extract u δ m f) = extract u η m (pull c f) := by
  conv_lhs => rw [pull, waeval_extract_poly]
  rw [extract, waeval_pull, ← h]
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm, ← mul_add]
variable [DecidableEq α] [NeZero s]
  {E : ℕ} {M : β → (Matrix α α (W p s R))ˣ} {ρ D : ℝ}
lemma extract_target (hf : IsTarget E M (2 * ρ) D f)
    (u : W p s (WP α s R))
    {m : α × Fin s →₀ ℕ} (hm : Finsupp.weight (wt p) m ≤ ρ * D) :
    IsTarget E M ρ D (extract u wx m f) := by
  refine ⟨deg_extract hf.deg u wx m, ?_⟩
  intro b r hr σ w hw G Y Δ hG hΔ t
  let η : α → W p s (WP α s R) :=
    ((M b)⁻¹.val.map (W.map C)).mulVec wx
  have hη : ((M b).val.map (W.map C)).mulVec η = wx := by
    unfold η
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  let v : α × Fin s → ℝ := (E + (s : ℝ)) • wt p
  have ηlow (i) : WLow v (E + s) (η i) := by
    rw [← zero_add (E + (s : ℝ))]
    refine WLow.sum fun j _ => WLow.map_C.mul ?_
    exact fun _ => Low.X le_rfl
  have nn : ∀ i, 0 ≤ Sum.elim v w i := by
    rintro (i | i)
    · exact mul_nonneg (by positivity : 0 ≤ E + (s : ℝ)) (wt_nonneg p i)
    · exact hw i
  let L := W.map (p := p) (s := s) (rename (R := R) (Sum.inl (α := α × Fin s) (β := σ)))
  let N := W.map (p := p) (s := s) (rename (R := R) (Sum.inr (α := α × Fin s) (β := σ)))
  have hNG : Low (Sum.elim v w) 1 (W.base (N G)) :=
    hG.rename fun _ => le_rfl
  have hpert (i) :
      WLow (Sum.elim v w) (E + s) (L u * N (Δ i) + L (η i)) := by
    refine WLow.add ?_ (fun j => (ηlow i j).rename fun _ => le_rfl)
    rw [← zero_add (E + (s : ℝ))]
    exact (WLow.any nn).mul (fun j => (hΔ i j).rename fun _ => le_rfl)
  have hstep := hf.order b r hr nn (N G) (fun i => L u * N (Y i)) _ hNG hpert
  rw [pull_extract _ u hη, waeval_extract_poly,
    show (fun i => L u * N (G ^ r i * Y i + Δ i) + L (η i)) =
      (fun i => N G ^ r i * (L u * N (Y i)) + (L u * N (Δ i) + L (η i))) by
        funext i; rw [map_add, map_mul, map_pow, mul_add, add_assoc, mul_left_comm]]
  refine (hstep.coeffL m).mono ?_
  rw [weight_smul]
  linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ E + (s : ℝ))]
lemma IsTarget.extract (hf : IsTarget E M (2 * ρ) D f)
    {x : α → W p s R} (u : W p s R)
    (hx : ¬ Low (wt p) (ρ * D) (shift (fun i => u * x i) f)) :
    ∃ g, IsTarget E M ρ D g ∧ waeval x g ≠ 0 := by
  unfold Low OnSupp at hx
  push Not at hx
  obtain ⟨m, hm, hwt⟩ := hx
  refine ⟨_, extract_target hf (W.map C u) hwt.le, ?_⟩
  simpa only [waeval_extract, shift, map_mul] using mem_support_iff.mp hm
lemma IsTarget.pow (hf : IsTarget E M ρ D f) (k : ℕ) :
    IsTarget E M ρ (k * D) (f ^ k) := by
  refine ⟨hf.deg.pow _, ?_⟩
  intro b r hr σ w hw G Y Δ hG hΔ t
  rw [map_pow, map_pow, mul_left_comm]
  exact (hf.order b r hr hw G Y Δ hG hΔ).pow _
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

