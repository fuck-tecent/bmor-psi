import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior026
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior028
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior002
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior013
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior030
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior031
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior101
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior102
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior103

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Transcendence.Arith.Local.Unramified
section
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
  simpa using hg.cp (g⁻¹ • x) (by rwa [norm_smul_cp])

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

-- OpenAI math · OAI.NumberTheory.Transcendence.Arith.Geometry.HermiteProof
section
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

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 700000 in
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

-- OpenAI math · OAI.NumberTheory.Transcendence.Exponential.RR.FieldSpanningCost
section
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
  have hp : 0 ≤ log (Module.finrank ℚ K) + log 64 + log (rootDiscr K) := add_nonneg (add_nonneg (log_nonneg hn) (by positivity)) (log_nonneg hr)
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

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.Transfer.NegligibleFieldCost
section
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

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LocalRadical
section
section
noncomputable section

open OAI.NumberTheory.Transcendence.Arith Classical in
def OAI.NumberTheory.Vojta.Unbounded.localRad {ι E : Type} [Field E] [NumberField E]
    (a : ι → E) (v : Place E) : ℝ :=
  if ∀ i j, v.abv (a i) = v.abv (a j) then 0 else OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
section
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

-- OpenAI math · OAI.NumberTheory.ABC.Curve.HomogeneousEvaluation
section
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

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBoundOfObstruction
section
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

set_option maxRecDepth 5200 in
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
  · have hn : 0 ≤ factor α γ E * projectiveHeight a + radical a := add_nonneg (mul_nonneg (by unfold factor; positivity)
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
