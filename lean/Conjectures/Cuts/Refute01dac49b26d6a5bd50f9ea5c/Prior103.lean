import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior028
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior013
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior102

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Transcendence.Arith.Local.Adic
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open Filter IsLocalRing
open scoped Topology

section Adic

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

variable {I : Ideal (integers K)} {x : integers K}

theorem coe_span_eq_closedBall (x : integers K) :
    (Ideal.span {x} : Set (integers K)) = Metric.closedBall 0 ‖x‖ := by
  ext y
  rw [SetLike.mem_coe, mem_span_iff_norm_le, Metric.mem_closedBall, dist_zero_right]

theorem isOpen_ideal (hI : I ≠ ⊥) : IsOpen (I : Set (integers K)) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine I.toAddSubgroup.isOpen_of_mem_nhds
    (mem_of_superset (Metric.closedBall_mem_nhds 0 (norm_pos_iff.mpr hx0)) ?_)
  rw [← coe_span_eq_closedBall]
  exact (Ideal.span_singleton_le_iff_mem ..).mpr hx

theorem isClosed_ideal (I : Ideal (integers K)) : IsClosed (I : Set (integers K)) := by
  obtain rfl | h := eq_or_ne I ⊥
  · exact isClosed_singleton
  · exact I.toAddSubgroup.isClosed_of_isOpen (isOpen_ideal h)

theorem isAdic_of_le_span (hI : I ≠ ⊥) (hx : ‖x‖ < 1) (h : I ≤ Ideal.span {x}) :
    IsAdic I := by
  refine isAdic_iff.mpr ⟨fun n => isOpen_ideal (pow_ne_zero n hI), fun s hs => ?_⟩
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hx
  refine ⟨n, Set.Subset.trans (Ideal.pow_right_mono h n) ?_⟩
  rw [Ideal.span_singleton_pow, coe_span_eq_closedBall, norm_pow]
  exact (Metric.closedBall_subset_closedBall hn.le).trans hs

theorem isAdic_span (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    IsAdic (Ideal.span {x}) :=
  isAdic_of_le_span (by simpa using hx0) hx le_rfl

theorem isAdic_maximalIdeal [IsDiscreteValuationRing (integers K)] :
    IsAdic (maximalIdeal (integers K)) := by
  obtain ⟨x, hx⟩ := (inferInstance : (maximalIdeal (integers K)).IsPrincipal).principal
  exact isAdic_of_le_span (IsDiscreteValuationRing.not_a_field _)
    (mem_maximalIdeal_iff_norm.mp ((Ideal.span_singleton_le_iff_mem ..).mp hx.ge)) hx.le

variable [CompleteSpace K]

theorem isAdicComplete_of_le_span (hx : ‖x‖ < 1) (h : I ≤ Ideal.span {x}) :
    IsAdicComplete I (integers K) := by
  obtain rfl | hI := eq_or_ne I ⊥
  · infer_instance
  · exact (isAdic_of_le_span hI hx h).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩

theorem isAdicComplete_span (hx : ‖x‖ < 1) :
    IsAdicComplete (Ideal.span {x}) (integers K) :=
  isAdicComplete_of_le_span hx le_rfl

instance [IsDiscreteValuationRing (integers K)] :
    IsAdicComplete (maximalIdeal (integers K)) (integers K) :=
  isAdic_maximalIdeal.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩

theorem henselianRing (hI : I ≠ ⊤) : HenselianRing (integers K) I := by
  have him := le_maximalIdeal hI
  have hj : I ≤ Ideal.jacobson ⊥ := him.trans (jacobson_eq_maximalIdeal _ bot_ne_top).ge
  refine ⟨by simpa only [Ideal.jacobson_bot] using hj, fun f hf a ha hu => ?_⟩
  have : IsAdicComplete (Ideal.span {f.eval a}) (integers K) :=
    isAdicComplete_span (mem_maximalIdeal_iff_norm.mp (him ha))
  have hl := isLocalHom_of_le_jacobson_bot I hj
  obtain ⟨x, hx, hx'⟩ := HenselianRing.is_henselian f hf a
    (Ideal.mem_span_singleton_self _) ((IsUnit.of_map (Ideal.Quotient.mk I) _ hu).map _)
  exact ⟨x, hx, ((Ideal.span_singleton_le_iff_mem ..).mpr ha) hx'⟩

instance : HenselianLocalRing (integers K) where
  is_henselian f hf a ha hu :=
    have := henselianRing (I := maximalIdeal (integers K)) (maximalIdeal.isMaximal _).ne_top
    HenselianRing.is_henselian f hf a ha (hu.map _)

end Adic

variable (p : ℕ) [Fact p.Prime]

section Padic

variable (K : Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

theorem isAdic_p :
    IsAdic (Ideal.span {(p : integers K)}) :=
  have hp := (Fact.out : p.Prime).pos
  isAdic_span (norm_ne_zero_iff.mp (by rw [norm_p_integers]; positivity))
    (norm_p_integers_lt_one p K)

instance : IsHausdorff (Ideal.span {(p : integers K)}) (integers K) :=
  (isAdic_p p K).isHausdorff_iff.mpr inferInstance

instance : IsHausdorff (maximalIdeal ℤ_[p]) (integers K) := by
  rw [← IsHausdorff.map_algebraMap_iff (S := integers K),
    PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  infer_instance

variable [CompleteSpace K]

instance : IsAdicComplete (Ideal.span {(p : integers K)}) (integers K) :=
  isAdicComplete_span (norm_p_integers_lt_one p K)

instance : IsAdicComplete (maximalIdeal ℤ_[p]) (integers K) := by
  rw [← IsAdicComplete.map_algebraMap_iff (S := integers K),
    PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  infer_instance

instance : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) (integers K) := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  infer_instance

end Padic

section Integral

variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]

open Polynomial

theorem isIntegral_iff_norm_le {x : L} (hx : IsAlgebraic K x) :
    IsIntegral (integers K) x ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h => valuation_integers.mem_of_integral (h.tower_top), fun h => ?_⟩
  have hm := minpoly.monic hx.isIntegral
  rw [norm_eq_spectralNorm hx, spectralNorm, spectralValue_le_one_iff hm] at h
  have hl : minpoly K x ∈ lifts (algebraMap (integers K) K) := by
    rw [lifts_iff_coeff_lifts]
    exact fun i => ⟨⟨_, h i⟩, rfl⟩
  obtain ⟨f, hf, -, hfm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  exact ⟨f, hfm, by rw [← aeval_def, ← aeval_map_algebraMap K, hf, minpoly.aeval]⟩

instance [Algebra.IsAlgebraic K L] :
    IsIntegralClosure (integers L) (integers K) L where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    rw [isIntegral_iff_norm_le (Algebra.IsAlgebraic.isAlgebraic x)]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.prop⟩

scoped instance [Algebra.IsAlgebraic K L] :
    Algebra.IsIntegral (integers K) (integers L) :=
  IsIntegralClosure.isIntegral_algebra _ L

scoped instance [IsNoetherianRing (integers K)] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] :
    Module.Finite (integers K) (integers L) :=
  IsIntegralClosure.finite _ K L _

end Integral

section Padic

variable (K : Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

scoped instance [Algebra.IsAlgebraic ℚ_[p] K] :
    Algebra.IsIntegral ℤ_[p] (integers K) :=
  (inferInstance : Algebra.IsIntegral (integers ℚ_[p]) (integers K))

scoped instance [FiniteDimensional ℚ_[p] K] :
    Module.Finite ℤ_[p] (integers K) :=
  (inferInstance : Module.Finite (integers ℚ_[p]) (integers K))

variable [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]

theorem isIntegral_zp_iff {x : K} (hx : IsAlgebraic ℚ_[p] x) :
    IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1 := by
  rw [← isIntegral_iff_norm_le hx]
  unfold IsIntegral
  rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] K]
  rfl

instance [Algebra.IsAlgebraic ℚ_[p] K] :
    IsIntegralClosure (integers K) ℤ_[p] K where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    rw [isIntegral_zp_iff _ _ (Algebra.IsAlgebraic.isAlgebraic x)]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.prop⟩

end Padic

section Orthogonal

variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
  {ι : Type*} {x : ι → integers L}
  (hx : LinearIndependent (res K) (fun i => residue _ (x i)))

include hx

theorem le_norm_sum_of_res (s : Finset ι) (a : ι → K) (i : ι) (hi : i ∈ s) :
    ‖a i‖ ≤ ‖∑ j ∈ s, a j • (x j : L)‖ := by
  classical
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun j => ‖a j‖) ⟨i, hi⟩
  apply (hmax i hi).trans
  by_contra! h
  have hpos := (norm_nonneg _).trans_lt h
  let b (j : ι) : integers K :=
    if h : j ∈ s then ⟨(a k)⁻¹ * a j, by
      rw [mem_integers, norm_mul, norm_inv, inv_mul_le_iff₀ hpos, mul_one]
      exact hmax _ h⟩ else 0
  have hb j (hj : j ∈ s) : (b j : K) = (a k)⁻¹ * a j := by simp [b, hj]
  have hz : residue _ (∑ j ∈ s, b j • x j) = 0 := by
    have eq : algebraMap (integers L) L (∑ j ∈ s, b j • x j) =
        (a k)⁻¹ • (∑ j ∈ s, a j • (x j : L)) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_smul, ← hb j hj]; rfl
    apply residue_eq_zero_iff_norm.mpr
    change ‖algebraMap (integers L) L _‖ < 1
    rwa [eq, norm_smul, norm_inv, inv_mul_lt_iff₀ hpos, mul_one]
  have hz' : (∑ j ∈ s, residue _ (b j) • residue _ (x j)) = 0 := by
    simp only [Algebra.smul_def, ResidueField.algebraMap_residue, ← map_mul, ← map_sum]
    simpa only [Algebra.smul_def] using hz
  have hb1 : b k = 1 := Subtype.ext <| (hb k hk).trans <| inv_mul_cancel₀ (norm_pos_iff.mp hpos)
  have := linearIndependent_iff'.mp hx s (fun j => residue _ (b j)) hz' k hk
  rw [hb1, map_one] at this
  exact one_ne_zero this

theorem linearIndependent_of_res :
    LinearIndependent K (fun i => (x i : L)) := by
  refine linearIndependent_iff'.mpr fun s a h i hi => ?_
  have := le_norm_sum_of_res hx s a i hi
  simpa [h] using this

variable [FiniteDimensional K L]

theorem exists_sum_int_of_res [Fintype ι] (he : Fintype.card ι = Module.finrank K L)
    (y : integers L) :
    ∃ c : ι → integers K, ∑ i, c i • x i = y ∧ ∀ i, ‖c i‖ ≤ ‖y‖ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (he.symm ▸ Module.finrank_pos)
  obtain ⟨a, ha⟩ : ∃ a : ι → K, ∑ i, a i • (x i : L) = (y : L) := by
    rw [← Submodule.mem_span_range_iff_exists_fun,
      (linearIndependent_of_res hx).span_eq_top_of_card_eq_finrank he]
    trivial
  have hn i : ‖a i‖ ≤ ‖y‖ :=
    (le_norm_sum_of_res hx _ a i (Finset.mem_univ i)).trans (by rw [ha]; exact le_rfl)
  refine ⟨fun i => ⟨a i, (hn i).trans (norm_le_one y)⟩, ?_, hn⟩
  apply Subtype.ext
  change algebraMap (integers L) L _ = _
  rw [map_sum]
  exact ha

omit hx
variable (K L)

omit [FiniteDimensional K L] in
private theorem exists_lifted_basis :
    ∃ x : Module.Free.ChooseBasisIndex (res K) (res L) → integers L,
      LinearIndependent (res K) (fun i => residue _ (x i)) := by
  choose x hx using fun i => residue_surjective (Module.Free.chooseBasis (res K) (res L) i)
  exact ⟨x, by simpa only [hx] using (Module.Free.chooseBasis (res K) (res L)).linearIndependent⟩

scoped instance : FiniteDimensional (res K) (res L) := by
  obtain ⟨x, hx⟩ := exists_lifted_basis K L
  have := (linearIndependent_of_res hx).finite
  exact Module.Finite.of_basis (Module.Free.chooseBasis (res K) (res L))

theorem finrank_res_le : Module.finrank (res K) (res L) ≤ Module.finrank K L := by
  obtain ⟨x, hx⟩ := exists_lifted_basis K L
  rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis (res K) (res L))]
  exact (linearIndependent_of_res hx).fintype_card_le_finrank

theorem map_maximalIdeal_of_finrank_res_eq
    (he : Module.finrank (res K) (res L) = Module.finrank K L) :
    (maximalIdeal (integers K)).map (algebraMap (integers K) (integers L)) =
      maximalIdeal (integers L) := by
  apply le_antisymm
  · exact map_maximalIdeal_le _
  · obtain ⟨x, hx⟩ := exists_lifted_basis K L
    rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis (res K) (res L))] at he
    intro y hy
    obtain ⟨c, hc, hn⟩ := exists_sum_int_of_res hx he y
    rw [← hc]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (mem_maximalIdeal_iff_norm.mpr
      ((hn i).trans_lt (mem_maximalIdeal_iff_norm.mp hy))))

end Orthogonal

section Residue

variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L]

open IntermediateField

set_option maxHeartbeats 850000 in
scoped instance (priority := 100) [NormedAlgebra K L] [Algebra.IsAlgebraic K L] :
    Algebra.IsAlgebraic (res K) (res L) := by
  constructor
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  let E := adjoin K {(x : L)}
  have : FiniteDimensional K E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (x : L)).isIntegral
  let y : integers E := ⟨⟨x, mem_adjoin_simple_self K (x : L)⟩, x.prop⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := res K) (residue _ y)).algHom
    (IsScalarTower.toAlgHom _ _ (res L))

open Polynomial

theorem splits_of_monic [IsAlgClosed K] {f : Polynomial (integers K)} (hf : f.Monic) :
    f.Splits := by
  let σ := algebraMap (integers K) K
  refine Splits.of_splits_map_of_injective (i := σ) Subtype.val_injective
    (IsAlgClosed.splits _) (fun x hx => ?_)
  have hx' : IsIntegral (integers K) x :=
    ⟨f, hf, (eval_map _ _).symm.trans ((mem_roots (hf.map σ).ne_zero).mp hx)⟩
  exact ⟨⟨x, valuation_integers.mem_of_integral hx'⟩, rfl⟩

instance [IsAlgClosed K] : IsAlgClosed (res K) := by
  refine IsAlgClosed.of_exists_root _ fun f hf hi => ?_
  have hs : f.Splits := by
    obtain ⟨g, rfl, -, hg⟩ := lifts_and_natDegree_eq_and_monic
      (map_surjective _ residue_surjective f) hf
    exact (splits_of_monic hg).map _
  exact hs.exists_eval_eq_zero hi.degree_pos.ne'

theorem exists_lift_of_monic [IsAlgClosed K] {f : Polynomial (integers K)}
    (hf : f.Monic) (x : integers K) (hx : f.eval x ∈ maximalIdeal _) :
    ∃ y, f.eval y = 0 ∧ y - x ∈ maximalIdeal _ := by
  have hr : residue _ x ∈ (f.map (residue _)).roots := by
    rwa [mem_roots (hf.map _).ne_zero, Polynomial.IsRoot, eval_map_apply,
      IsLocalRing.residue_eq_zero_iff]
  rw [(splits_of_monic hf).roots_map_of_ne_zero (hf.map _).ne_zero,
    Multiset.mem_map] at hr
  obtain ⟨y, hy, e⟩ := hr
  exact ⟨y, (mem_roots hf.ne_zero).mp hy,
    (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, e, sub_self])⟩

instance (priority := 100) [IsAlgClosed K] : HenselianLocalRing (integers K) where
  is_henselian _ hf x hx _ := exists_lift_of_monic hf x hx

lemma approximation {f : K →+* L} (hf : Isometry f) (hd : DenseRange f)
    (x : integers L) {ε : ℝ} (hε : 0 < ε) : ∃ y, ‖x - mapInt f hf y‖ < ε := by
  obtain ⟨y, hy⟩ := hd.exists_dist_lt (x : L) (lt_min hε zero_lt_one)
  have hy' : y ∈ integers K := by
    rw [mem_integers, ← hf.norm_map_of_map_zero (map_zero f)]
    rw [← dist_zero_left]
    apply (IsUltrametricDist.dist_triangle_max _ (x : L) _).trans
    rw [dist_zero_left]
    exact max_le x.prop (lt_min_iff.mp hy).2.le
  exact ⟨⟨y, hy'⟩, (by rw [← dist_eq_norm]; exact (lt_min_iff.mp hy).1)⟩

lemma denseRange_mapInt {f : K →+* L} (hf : Isometry f) (hd : DenseRange f) :
    DenseRange (mapInt f hf) := by
  simpa only [Metric.denseRange_iff, dist_eq_norm] using approximation hf hd

lemma surjective_mapRes {f : K →+* L} (hf : Isometry f) (hd : DenseRange f) :
    Function.Surjective (mapRes f hf) := by
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  obtain ⟨y, hy⟩ := approximation hf hd x zero_lt_one
  exact ⟨residue _ y, (residue_eq_iff_norm.mpr hy).symm⟩

variable [NormedAlgebra K L]

lemma surjective_algebraMap_res (hd : DenseRange (algebraMap K L)) :
    Function.Surjective (algebraMap (res K) (res L)) := by
  rw [← mapRes_algebraMap]
  exact surjective_mapRes _ hd

lemma denseRange_algebraMap_int (hd : DenseRange (algebraMap K L)) :
    DenseRange (algebraMap (integers K) (integers L)) :=
  denseRange_mapInt (algebraMap_isometry K L) hd

omit [IsUltrametricDist K] in
lemma exists_norm_eq (hd : DenseRange (algebraMap K L)) (x : L) :
    ∃ y : K, ‖y‖ = ‖x‖ := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  obtain ⟨y, hy⟩ := hd.exists_dist_lt x (norm_pos_iff.mpr hx)
  exact ⟨y, by
    rw [← dist_zero_left x] at hy ⊢
    rw [← norm_algebraMap' L, ← dist_zero_left,
      IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ hy.ne', max_eq_left hy.le]⟩

end Residue

section Discrete

open IsDiscreteValuationRing

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem dvr_of_maximalIdeal {π : integers K}
    (hπ : π ≠ 0) (hm : maximalIdeal (integers K) = Ideal.span {π}) :
    IsDiscreteValuationRing (integers K) := by
  refine ofHasUnitMulPowIrreducibleFactorization
    ⟨π, irreducible_of_span_eq_maximalIdeal _ hπ hm, fun {x} hx => ?_⟩
  have hlt : ‖π‖ < 1 := mem_maximalIdeal_iff_norm.mp (hm.symm ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx) hlt
  have hf : FiniteMultiplicity π x := by
    refine ⟨n, fun h => ?_⟩
    have hd := dvd_trans (pow_dvd_pow π (Nat.le_succ n)) h
    rw [dvd_iff_norm_le, norm_pow] at hd
    exact hn.not_ge hd
  obtain ⟨c, hc, hnd⟩ := hf.exists_eq_pow_mul_and_not_dvd
  have hu : IsUnit c := by
    rwa [← notMem_maximalIdeal, hm, Ideal.mem_span_singleton]
  exact ⟨_, hu.unit, hc.symm⟩

theorem exists_norm_zpow [IsDiscreteValuationRing (integers K)] {π : integers K}
    (hπ : Irreducible π) {x : K} (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n := by
  obtain ⟨n, u, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hπ hx
  refine ⟨n, ?_⟩
  change ‖(↑(u : integers K) : K) * (π : K) ^ n‖ = _
  rw [norm_mul, norm_coe_unit, one_mul, norm_zpow]
  rfl

end Discrete

def UnramNorm (p : ℕ) (K : Type*) [NormedField K] : Prop :=
  ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = (p : ℝ) ^ n

section UnramNorm

variable {p} {K L : Type*} [NormedField K] [NormedField L]

omit [Fact p.Prime] in
theorem UnramNorm.of_extension [NormedAlgebra K L] (h : UnramNorm p L) :
    UnramNorm p K := by
  intro x hx
  rw [← norm_algebraMap' L]
  exact h _ ((map_ne_zero _).mpr hx)

omit [Fact p.Prime] in
theorem UnramNorm.of_dense [NormedAlgebra K L] [IsUltrametricDist L]
    (h : UnramNorm p K) (hd : DenseRange (algebraMap K L)) :
    UnramNorm p L := by
  intro x hx
  obtain ⟨y, hy⟩ := exists_norm_eq hd x
  rw [← hy]
  exact h y (norm_ne_zero_iff.mp (hy.trans_ne (norm_ne_zero_iff.mpr hx)))

variable [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

variable (p K) in
theorem p_int_ne_zero : (p : integers K) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_p_integers]
  have := (Fact.out : p.Prime).pos
  positivity

theorem unramNorm_iff_maximalIdeal :
    UnramNorm p K ↔ maximalIdeal (integers K) = Ideal.span {(p : integers K)} := by
  constructor
  · intro h
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem ..).mpr (p_mem_maximalIdeal p K))
    intro x hx
    rw [mem_span_iff_norm_le, norm_p_integers]
    by_cases hx' : (x : K) = 0
    · change ‖(x : K)‖ ≤ _
      rw [hx', norm_zero]
      positivity
    obtain ⟨n, hn : ‖x‖ = _⟩ := h x hx'
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [mem_maximalIdeal_iff_norm, hn, ← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp] at hx
    rw [hn, ← zpow_neg_one, zpow_le_zpow_iff_right₀ hp]
    omega
  · intro hm x hx
    have := dvr_of_maximalIdeal (p_int_ne_zero p K) hm
    obtain ⟨n, hn⟩ := exists_norm_zpow
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer ..).mpr hm) hx
    exact ⟨-n, by rw [hn, norm_p_integers, zpow_neg, inv_zpow]⟩

theorem UnramNorm.maximalIdeal_eq (h : UnramNorm p K) :
    maximalIdeal (integers K) = Ideal.span {(p : integers K)} :=
  unramNorm_iff_maximalIdeal.mp h

theorem UnramNorm.dvr (h : UnramNorm p K) :
    IsDiscreteValuationRing (integers K) :=
  dvr_of_maximalIdeal (p_int_ne_zero p K) h.maximalIdeal_eq

variable (p) in
theorem unramNorm_qp : UnramNorm p ℚ_[p] :=
  unramNorm_iff_maximalIdeal.mpr (PadicInt.maximalIdeal_eq_span_p ..)

theorem unramNorm_of_finrank_res [FiniteDimensional ℚ_[p] K]
    (he : Module.finrank (res ℚ_[p]) (res K) = Module.finrank ℚ_[p] K) :
    UnramNorm p K := by
  rw [unramNorm_iff_maximalIdeal, ← map_maximalIdeal_of_finrank_res_eq _ _ he,
    (unramNorm_qp p).maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast]

end UnramNorm

section Hensel

variable {R : Type*} [CommRing R] [IsLocalRing R]

open Polynomial

lemma eq_of_simple {f : R[X]} {x y : R} (hx : f.eval x = 0) (hy : f.eval y = 0)
    (he : residue _ x = residue _ y) (hu : IsUnit (f.derivative.eval x)) : x = y :=
  eq_of_eval_eq_zero_of_not_isUnit_sub hx hy
    ((IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, he, sub_self])) hu

lemma root_of_unity_ext {n : ℕ} (hn : IsUnit (n : R)) {x y : R}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (he : residue _ x = residue _ y) : x = y := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn0
  exact eq_of_simple (f := X ^ n - 1) (by simp [hx]) (by simp [hy]) he (by
    simpa [derivative_X_pow] using hn.mul (hu.pow (n - 1)))

end Hensel

section Lift

variable {R : Type*} [CommRing R] [HenselianLocalRing R]

open Polynomial

lemma exists_simple_lift {f : R[X]} (hf : f.Monic) (x : ResidueField R)
    (hx : aeval x f = 0) (hu : aeval x f.derivative ≠ 0) :
    ∃ y : R, f.eval y = 0 ∧ residue _ y = x :=
  ((HenselianLocalRing.TFAE R).out 1 2 rfl rfl).mp
    (inferInstance : HenselianLocalRing R) f hf x hx hu

lemma exists_root_of_unity_lift {n : ℕ} (hn : IsUnit (n : R)) (x : ResidueField R)
    (hx : x ^ n = 1) :
    ∃ y : R, y ^ n = 1 ∧ residue _ y = x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn0
  have h := exists_simple_lift (R := R) (monic_X_pow_sub_C 1 hn0) x (by simp [hx])
    (by simpa [derivative_X_pow] using
      ((hn.map (residue R)).mul (hu.pow (n - 1))).ne_zero)
  simpa [sub_eq_zero] using h

end Lift

section Padic

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

variable (K) in
lemma isUnit_natCast (n : ℕ) : IsUnit (n : integers K) ↔ ¬ p ∣ n := by
  have := charP_res p K
  rw [← notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero_iff _ p]

variable {p}

omit [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] in
lemma norm_one_of_pow_one {x : K} {n : ℕ} (hx : x ^ n = 1) (hn : n ≠ 0) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn).mp (by rw [← norm_pow, hx, norm_one])

lemma eq_of_pow_eq_one {n : ℕ} (hn : ¬ p ∣ n) {x y : K}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (h : ‖x - y‖ < 1) : x = y := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  let a : integers K := ⟨x, (norm_one_of_pow_one hx n0).le⟩
  let b : integers K := ⟨y, (norm_one_of_pow_one hy n0).le⟩
  have : a = b := root_of_unity_ext ((isUnit_natCast p K n).mpr hn)
    (Subtype.ext hx) (Subtype.ext hy) (residue_eq_iff_norm.mpr h)
  exact congrArg Subtype.val this

variable (p)

lemma exists_pow_eq_one_res [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] {x : res K}
    (hx : x ≠ 0) :
    ∃ n : ℕ, ¬ p ∣ n ∧ x ^ n = 1 := by
  let E := IntermediateField.adjoin (res ℚ_[p]) {x}
  have : FiniteDimensional (res ℚ_[p]) E :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : Finite E := Module.finite_of_finite (res ℚ_[p])
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have hp : p ∣ Nat.card E := by
    rw [Module.natCard_eq_pow_finrank (K := res ℚ_[p]), card_res_qp]
    exact dvd_pow_self _ Module.finrank_pos.ne'
  refine ⟨Nat.card E - 1, fun hd => ?_, ?_⟩
  · have := Nat.dvd_sub hp hd
    rw [Nat.sub_sub_self Nat.card_pos] at this
    exact (Fact.out : p.Prime).not_dvd_one this
  · let := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card]
    exact congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one y hy)

lemma exists_teich_res [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] [HenselianLocalRing (integers K)]
    {x : res K} (hx : x ≠ 0) :
    ∃ (n : ℕ) (y : integers K), ¬ p ∣ n ∧ y ^ n = 1 ∧ residue _ y = x := by
  obtain ⟨n, hn, he⟩ := exists_pow_eq_one_res p hx
  obtain ⟨y, hy⟩ := exists_root_of_unity_lift ((isUnit_natCast p K n).mpr hn) x he
  exact ⟨n, y, hn, hy⟩

instance : Algebra.IsAlgebraic (res ℚ_[p]) (res ℂ_[p]) := by
  constructor
  intro x
  obtain ⟨y, rfl⟩ := surjective_algebraMap_res (K := Qpbar p) (L := ℂ_[p])
    UniformSpace.Completion.denseRange_coe x
  exact (Algebra.IsAlgebraic.isAlgebraic y).algHom
    (IsScalarTower.toAlgHom (res ℚ_[p]) (res (Qpbar p)) (res ℂ_[p]))

end Padic

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Arith.Place.Residue
section
section
noncomputable section

open NumberField IsLocalRing

namespace OAI.NumberTheory.Transcendence.Arith
open Local

variable {K : Type*} [Field K] [NumberField K]

namespace FinPlace

variable (v : FinPlace K)

def intHom : 𝓞 K →+* integers v.place.Completion :=
  ((algebraMap K v.place.Completion).comp (algebraMap (𝓞 K) K)).codRestrict _
    (fun x => mem_integers.mpr (by
      rw [RingHom.comp_apply, Place.norm_algebraMap]; exact abv_le_one v x))

@[simp] lemma coe_intHom (x : 𝓞 K) :
    (v.intHom x : v.place.Completion) = algebraMap K _ (x:K) := rfl

lemma norm_intHom (x : 𝓞 K) : ‖v.intHom x‖ = v.abv (x:K) :=
  v.place.norm_algebraMap x

lemma denseRange_intHom : DenseRange v.intHom :=
  fun y => Metric.mem_closure_iff.mpr fun _ h => by
    obtain ⟨x,hx⟩ := v.approx_integer y y.prop h
    exact ⟨_, ⟨x,rfl⟩, by rw [dist_comm, dist_eq_norm_sub]; exact hx⟩

def red : 𝓞 K →+* res v.place.Completion :=
  (residue _).comp v.intHom

lemma red_surjective : Function.Surjective v.red := by
  intro y
  obtain ⟨x,rfl⟩ := residue_surjective y
  obtain ⟨z,hz⟩ := v.approx_integer x x.prop zero_lt_one
  exact ⟨z,residue_eq_iff_norm.mpr hz⟩

@[simp] lemma red_eq_zero (x : 𝓞 K) : v.red x = 0 ↔ x ∈ v.asIdeal := by
  rw [red, RingHom.comp_apply, residue_eq_zero_iff_norm, norm_intHom, abv_lt_one_iff]

lemma ker_red : RingHom.ker v.red = v.asIdeal :=
  Ideal.ext fun _ => red_eq_zero ..

def residueEquiv : 𝓞 K ⧸ v.asIdeal ≃+* res v.place.Completion :=
  (Ideal.quotEquivOfEq v.ker_red.symm).trans
    (RingHom.quotientKerEquivOfSurjective v.red_surjective)

@[simp] lemma residueEquiv_mk (x : 𝓞 K) :
    v.residueEquiv (Ideal.Quotient.mk _ x) = v.red x := by
  rw [residueEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

lemma card_res : Nat.card (res v.place.Completion) = v.asIdeal.absNorm :=
  by simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using Nat.card_congr v.residueEquiv.toEquiv.symm

end FinPlace

lemma PPlace.card_res {p : ℕ} (v : PPlace K p) :
    Nat.card (res v.place.Completion) = v.val.asIdeal.absNorm :=
  v.val.card_res

end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Arith.Local.Place
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField

variable (K L : IntermediateField ℚ ℂ) {p : ℕ} [Fact p.Prime]

section
variable [NumberField K] (ι ι' : qbar →+* Qpbar p)

def pPlace : PPlace K p := PPlace.ofEmb (emb K ι)

def finPlace : FinPlace K := (pPlace K ι).val

@[simp]
theorem val_pPlace : (pPlace K ι).val = finPlace K ι := rfl

@[simp]
theorem resPrime_finPlace : ((finPlace K ι).resPrime : ℕ) = p :=
  (pPlace K ι).prop

@[simp]
theorem abv_finPlace (x : K) : (finPlace K ι).abv x = ‖emb K ι x‖ :=
  PPlace.abv_ofHom p (emb K ι) x

variable (p) in
theorem pPlace_surjective : Function.Surjective (pPlace K (p := p)) := by
  intro v
  obtain ⟨ι, h⟩ := emb_surjective _ _ v.embedding
  exact ⟨ι, by rw [pPlace, h, v.ofEmb_embedding]⟩

theorem exists_finPlace (v : FinPlace K) :
    ∃ ι : qbar →+* Qpbar v.resPrime, finPlace K ι = v := by
  obtain ⟨ι, h⟩ := pPlace_surjective K v.resPrime ⟨v, rfl⟩
  exact ⟨ι, congrArg Subtype.val h⟩

theorem pPlace_eq_iff : pPlace K ι = pPlace K ι' ↔ SamePlace K ι ι' := by
  simp only [pPlace, PPlace.ofEmb, PPlace.ofHom_eq_iff, PPlace.abv_ofHom, samePlace_iff]

theorem finPlace_eq_iff : finPlace K ι = finPlace K ι' ↔ SamePlace K ι ι' := by
  rw [← pPlace_eq_iff, Subtype.ext_iff]
  rfl

variable {K L} in
theorem comap_pPlace [NumberField L] (h : K ≤ L) :
    (pPlace L ι).comap (inclusion h).toRingHom = pPlace K ι :=
  PPlace.comap_ofHom _ _

variable {K L} in
theorem comap_finPlace [NumberField L] (h : K ≤ L) :
    (finPlace L ι).comap (inclusion h).toRingHom = finPlace K ι :=
  congrArg Subtype.val (comap_pPlace ι h)

theorem ofHom_toLocal : PPlace.ofHom p (toLocal K ι) = pPlace K ι :=
  (PPlace.ofHom_eq_iff ..).mpr fun x => (abv_finPlace K ι x).symm

def completionEquiv : (pPlace K ι).place.Completion ≃ₐ[ℚ_[p]] localField K ι :=
  let f := (pPlace K ι).extension _ (ofHom_toLocal K ι)
  AlgEquiv.ofBijective f ⟨f.injective, fun x =>
    (denseRange_toLocal K ι).induction_on x
      (isometry_algHom f).isClosedEmbedding.isClosed_range
      fun _ => ⟨_, PPlace.extension_apply ..⟩⟩

@[simp]
theorem completionEquiv_apply (x : K) :
    completionEquiv K ι (algebraMap K _ x) = toLocal K ι x :=
  PPlace.extension_apply ..

theorem isometry_completionEquiv : Isometry (completionEquiv K ι) :=
  isometry_algHom (completionEquiv K ι).toAlgHom

@[simp]
theorem norm_completionEquiv (x) : ‖completionEquiv K ι x‖ = ‖x‖ :=
  (isometry_completionEquiv K ι).norm_map_of_map_zero (map_zero _) x

theorem finrank_localField : Module.finrank ℚ_[p] (localField K ι) = (finPlace K ι).deg := by
  rw [← (completionEquiv K ι).toLinearEquiv.finrank_eq, PPlace.finrank, val_pPlace]

theorem resCard_eq_absNorm : resCard K ι = (finPlace K ι).asIdeal.absNorm :=
  (card_res_congr (completionEquiv K ι).toRingEquiv (isometry_completionEquiv K ι)).symm.trans
    (pPlace K ι).card_res

theorem resDeg_eq_f : resDeg K ι = (finPlace K ι).f := by
  rw [resDeg, resCard_eq_absNorm, FinPlace.absNorm_eq,
    resPrime_finPlace, Nat.log_pow (Fact.out : p.Prime).one_lt]

theorem finrank_localField_eq : Module.finrank ℚ_[p] (localField K ι) =
    (finPlace K ι).e * resDeg K ι := by
  rw [finrank_localField, resDeg_eq_f]
  rfl

theorem resDeg_le_finrank_localField :
    resDeg K ι ≤ Module.finrank ℚ_[p] (localField K ι) := by
  rw [finrank_localField_eq]
  exact Nat.le_mul_of_pos_left _ (finPlace K ι).e_pos

theorem resDeg_le_finrank : resDeg K ι ≤ Module.finrank ℚ K :=
  (resDeg_le_finrank_localField ..).trans (finrank_localField_le ..)

theorem localField_eq_bot_iff : localField K ι = ⊥ ↔ (finPlace K ι).deg = 1 := by
  rw [← finrank_localField, IntermediateField.finrank_eq_one_iff]

theorem samePlace_iff_orbit_emb :
    SamePlace K ι ι' ↔ ∃ g : GQp p, ∀ x, g (emb K ι x) = emb K ι' x :=
  (pPlace_eq_iff ..).symm.trans (PPlace.ofHom_eq_iff_exists_aut ..)

end

variable {K} {ι ι' : qbar →+* Qpbar p}

theorem SamePlace.exists_post_eq (h : SamePlace K ι ι') :
    ∃ g : GQp p, ∀ x : qbar, (x : ℂ) ∈ K → g (ι x) = ι' x := by
  suffices (Set.univ ∩ ⋂ x : qPart K, {g : GQp p | g (ι x) = ι' x}).Nonempty by
    obtain ⟨g, _, hg⟩ := this
    exact ⟨g, fun x hx => Set.mem_iInter.mp hg ⟨x, hx⟩⟩
  apply isCompact_univ.inter_iInter_nonempty
  · intro x; exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  · intro s
    let S := (fun x : qPart K => ((x : qbar) : ℂ)) '' (s : Set (qPart K))
    have hS : S.Finite := s.finite_toSet.image _
    let L := adjoin ℚ S
    have le : L ≤ K := adjoin_le_iff.mpr <| by rintro _ ⟨x, -, rfl⟩; exact x.prop
    have : Finite S := hS
    have : FiniteDimensional ℚ L := finiteDimensional_adjoin <| by
      rintro _ ⟨x, -, rfl⟩
      exact (mem_algebraicClosure_iff.mp (x : qbar).prop).isIntegral
    have : NumberField L := NumberField.of_module_finite ℚ _
    obtain ⟨g, hg⟩ := (samePlace_iff_orbit_emb L ..).mp (h.of_le le)
    exact ⟨g, trivial, Set.mem_iInter₂.mpr fun x hx =>
      hg ⟨_, subset_adjoin ℚ S ⟨x, hx, rfl⟩⟩⟩

theorem samePlace_pre (ι : qbar →+* Qpbar p) (σ : GK K) :
    SamePlace K ι (ι.comp (σ : GQ).toRingHom) := by
  intro x hx
  change ‖ι x‖ = ‖ι ((σ : GQ) x)‖
  rw [(mem_GK K).mp σ.prop x hx]

theorem samePlace_post (K) (ι : qbar →+* Qpbar p) (g : GQp p) :
    SamePlace K ι (g.toRingHom.comp ι) :=
  fun x _ => (norm_gqp_apply g (ι x)).symm

theorem samePlace_iff_orbit :
    SamePlace K ι ι' ↔ ∃ g : GQp p, ∃ σ : GK K,
      g.toRingHom.comp (ι.comp (σ : GQ).toRingHom) = ι' := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_post_eq
    obtain ⟨σ, hσ⟩ := exists_gq_comp (g.toRingHom.comp ι) ι'
    refine ⟨g, ⟨σ, (mem_GK K).mpr fun x hx => ι.injective (g.injective ?_)⟩, hσ⟩
    exact (DFunLike.congr_fun hσ x).trans (hg x hx).symm
  · rintro ⟨g, σ, rfl⟩
    exact (samePlace_pre ι σ).trans (samePlace_post K _ g)

variable (K) (ι : qbar →+* Qpbar p)

theorem mem_range_resQ (σ : GQ) :
    σ ∈ (resQ ι).range ↔ ∀ x : qbar, ‖ι (σ x)‖ = ‖ι x‖ := by
  constructor
  · rintro ⟨g, rfl⟩ x
    rw [resQ_apply, norm_gqp_apply]
  · intro h
    have : SamePlace ⊤ ι (ι.comp σ.toRingHom) := fun x _ => (h x).symm
    obtain ⟨g, hg⟩ := this.exists_post_eq
    exact ⟨g, AlgEquiv.ext fun x => ι.injective ((resQ_apply ..).trans (hg x mem_top))⟩

theorem mem_range_resK (σ : GK K) :
    σ ∈ (resK K ι).range ↔ ∀ x : qbar, ‖ι ((σ : GQ) x)‖ = ‖ι x‖ := by
  rw [← mem_range_resQ]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨g, (mem_localGal K ι).mpr (hg.symm ▸ σ.prop)⟩, Subtype.ext hg⟩

theorem localField_pre (σ : GK K) :
    localField K (ι.comp (σ : GQ).toRingHom) = localField K ι := by
  apply eq_of_forall_ge_iff
  intro F
  simp only [localField_le]
  apply forall₂_congr
  intro x hx
  change ι ((σ : GQ) x) ∈ F ↔ _
  rw [(mem_GK K).mp σ.prop x hx]

theorem localField_post (g : GQp p) :
    localField K (g.toRingHom.comp ι) = (localField K ι).map g.toAlgHom := by
  refine eq_of_forall_ge_iff fun F => ?_
  rw [map_le_iff_le_comap, localField_le, localField_le]
  rfl

theorem localGal_pre (σ : GK K) :
    localGal K (ι.comp (σ : GQ).toRingHom) = localGal K ι := by
  rw [← fixingSubgroup_localField, localField_pre, fixingSubgroup_localField]

theorem localInertia_pre (σ : GK K) :
    localInertia K (ι.comp (σ : GQ).toRingHom) = localInertia K ι := by
  simp only [localInertia, localGal_pre]

theorem mem_localGal_post (g h : GQp p) :
    h ∈ localGal K (g.toRingHom.comp ι) ↔ g⁻¹ * h * g ∈ localGal K ι := by
  simp only [mem_localGal, resQ_post]

theorem mem_localInertia_post (g h : GQp p) :
    h ∈ localInertia K (g.toRingHom.comp ι) ↔ g⁻¹ * h * g ∈ localInertia K ι := by
  rw [mem_localInertia, mem_localInertia, mem_localGal_post]
  exact and_congr (Subgroup.mem_normalizer_iff''.mp (by rw [Subgroup.normalizer_eq_top]; trivial) h) Iff.rfl

theorem resCard_pre (σ : GK K) :
    resCard K (ι.comp (σ : GQ).toRingHom) = resCard K ι := by
  simp only [resCard, localField_pre]

theorem resCard_post (g : GQp p) : resCard K (g.toRingHom.comp ι) = resCard K ι := by
  simp only [resCard, localField_post]
  let e := (localField K ι).equivMap g.toAlgHom
  exact (card_res_congr e.toRingEquiv (isometry_algHom e.toAlgHom)).symm

theorem isGeoFrobAt_pre (σ : GK K) (g : GQp p) :
    IsGeoFrobAt K (ι.comp (σ : GQ).toRingHom) g ↔ IsGeoFrobAt K ι g := by
  simp only [IsGeoFrobAt, localGal_pre, resCard_pre]

theorem isGeoFrobAt_post (g h : GQp p) :
    IsGeoFrobAt K (g.toRingHom.comp ι) h ↔ IsGeoFrobAt K ι (g⁻¹ * h * g) := by
  simp only [IsGeoFrobAt, mem_localGal_post, resCard_post]
  refine and_congr Iff.rfl ⟨fun hh => ?_, fun hh => ?_⟩
  · simpa only [inv_inv] using hh.conj g⁻¹
  · simpa [← mul_assoc] using hh.conj g

theorem isGeoFrobK_pre (σ τ : GK K) :
    IsGeoFrobK K (ι.comp (σ : GQ).toRingHom) τ ↔
    IsGeoFrobK K ι (σ * τ * σ⁻¹) := by
  simp only [IsGeoFrobK, isGeoFrobAt_pre, resQ_pre]
  refine exists_congr fun g => and_congr Iff.rfl ?_
  rw [← eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul, ← mul_assoc]
  rfl

theorem isGeoFrobK_post (g : GQp p) (σ : GK K) :
    IsGeoFrobK K (g.toRingHom.comp ι) σ ↔ IsGeoFrobK K ι σ := by
  simp only [IsGeoFrobK, isGeoFrobAt_post, resQ_post]
  constructor
  · rintro ⟨h, hh⟩; exact ⟨_, hh⟩
  · rintro ⟨h, hh⟩; exact ⟨g * h * g⁻¹, by simpa [← mul_assoc]⟩

variable {K ι}

theorem SamePlace.resCard_eq (h : SamePlace K ι ι') : resCard K ι = resCard K ι' := by
  obtain ⟨_, _, rfl⟩ := samePlace_iff_orbit.mp h
  rw [resCard_post, resCard_pre]

theorem SamePlace.isGeoFrobK (h : SamePlace K ι ι') :
    ∃ σ : GK K, ∀ τ, IsGeoFrobK K ι' τ ↔ IsGeoFrobK K ι (σ * τ * σ⁻¹) := by
  obtain ⟨_, σ, rfl⟩ := samePlace_iff_orbit.mp h
  exact ⟨σ, fun τ => (isGeoFrobK_post ..).trans (isGeoFrobK_pre ..)⟩

theorem denseRange_qbar_cp (f : qbar →+* ℂ_[p]) : DenseRange f := by
  let S := f.fieldRange
  have ha (x : ℚ_[p]) : algebraMap ℚ_[p] ℂ_[p] x ∈ S.topologicalClosure := by
    refine (Padic.denseRange_ratCast p).induction_on x
      (S.isClosed_topologicalClosure.preimage (continuous_algebraMap ..)) fun r => ?_
    rw [map_ratCast]
    exact S.le_topologicalClosure ⟨r, map_ratCast f r⟩
  let F : IntermediateField ℚ_[p] ℂ_[p] :=
    { S.topologicalClosure with
      algebraMap_mem' := ha
      inv_mem' := fun _ hx => S.topologicalClosure.inv_mem hx }
  have hc : IsClosed (F : Set ℂ_[p]) := S.isClosed_topologicalClosure
  let := (f.codRestrict F (fun x => S.le_topologicalClosure ⟨x, rfl⟩)).toAlgebra
  have : CompleteSpace F := hc.completeSpace_coe
  have : IsAlgClosed F := IsAlgClosed.of_denseRange (K := qbar) (L := F) <| by
    intro x
    rw [closure_subtype, ← Set.range_comp]
    exact x.prop
  intro x
  change x ∈ F
  refine UniformSpace.Completion.denseRange_coe.induction_on x hc fun y => ?_
  let g := IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) ℂ_[p]
  change g y ∈ F
  have h : g y ∈ algebraicClosure F ℂ_[p] :=
    mem_algebraicClosure_iff.mpr
      (((Algebra.IsAlgebraic.isAlgebraic y).algHom g).tower_top _)
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F ℂ_[p]), mem_bot] at h
  obtain ⟨z, hz⟩ := h
  exact hz ▸ z.prop

variable (K ι)

theorem denseRange_qbar : DenseRange ι := by
  intro x
  rw [UniformSpace.Completion.isDenseInducing_coe.isInducing.closure_eq_preimage_closure_image,
    ← Set.range_comp]
  exact denseRange_qbar_cp ((algebraMap (Qpbar p) ℂ_[p]).comp ι) _

theorem resQ_injective : Function.Injective (resQ ι) := by
  intro g h e
  refine AlgEquiv.ext fun x => (denseRange_qbar ι).induction_on x
    (isClosed_eq (continuous_const_smul g) (continuous_const_smul h)) ?_
  show ∀ x : qbar, g (ι x) = h (ι x)
  intro x; rw [← resQ_apply, ← resQ_apply, e]

theorem resK_injective : Function.Injective (resK K ι) :=
  fun _ _ h => Subtype.ext (resQ_injective ι (congrArg Subtype.val h))

theorem isClosedEmbedding_resQ : Topology.IsClosedEmbedding (resQ ι) :=
  (continuous_resQ ι).isClosedEmbedding (resQ_injective ι)

theorem isClosedEmbedding_resK : Topology.IsClosedEmbedding (resK K ι) :=
  (continuous_resK K ι).isClosedEmbedding (resK_injective K ι)

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Arith.Local.Frob
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField IsLocalRing Filter
open scoped Topology

variable (p : ℕ) [Fact p.Prime]

theorem smul_res_algebraMap {F : Type*} [NormedField F]
    [IsUltrametricDist F] [NormedAlgebra F (Qpbar p)] (g : GQp p)
    (h : ∀ x : F, g (algebraMap F (Qpbar p) x) = algebraMap F (Qpbar p) x)
    (x : res F) :
    g • algebraMap (res F) (res (Qpbar p)) x =
      algebraMap (res F) (res (Qpbar p)) x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [ResidueField.algebraMap_residue, ← ResidueField.residue_smul]
  exact congrArg (residue _) (Subtype.ext (h x))

abbrev ResidueGal := Gal((res (Qpbar p))/(res ℚ_[p]))

def residueAction : GQp p →* ResidueGal p where
  toFun g :=
    { MulSemiringAction.toRingEquiv _ _ g with
      commutes' := smul_res_algebraMap p g (g.commutes) }
  map_one' := AlgEquiv.ext (fun x => one_smul (GQp p) x)
  map_mul' g h := AlgEquiv.ext (mul_smul g h)

theorem continuous_residueAction : Continuous (residueAction p) :=
  continuous_krull_iff.mpr fun x _ g => eventually_smul_res g x

theorem ker_residueAction : (residueAction p).ker = inertia p := by
  ext g
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff, mem_inertia]
  rfl

scoped instance : T2Space (ResidueGal p) := krullTopology_t2

scoped instance : IsAlgClosure (res ℚ_[p]) (res (Qpbar p)) :=
  ⟨inferInstance, inferInstance⟩

scoped instance : IsGalois (res ℚ_[p]) (res (Qpbar p)) := ⟨⟩

variable {p}

theorem residueAction_apply (g : GQp p) (x : res (Qpbar p)) :
    residueAction p g x = g • x := rfl

variable (F : IntermediateField ℚ_[p] (Qpbar p))

def residueImage : IntermediateField (res ℚ_[p]) (res (Qpbar p)) :=
  (IsScalarTower.toAlgHom (res ℚ_[p]) (res F) (res (Qpbar p))).fieldRange

theorem mem_residueImage {x : res (Qpbar p)} :
    x ∈ residueImage F ↔ ∃ y, algebraMap (res F) (res (Qpbar p)) y = x :=
  Iff.rfl

def residueImageEquiv : res F ≃ₐ[res ℚ_[p]] residueImage F :=
  AlgHom.equivFieldRange _

theorem residueImage_eq_fixedField :
    residueImage F = fixedField (F.fixingSubgroup.map (residueAction p)) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    refine (mem_fixedField_iff ..).mpr ?_
    rintro _ ⟨g, hg, rfl⟩
    exact smul_res_algebraMap p g
      (fun z : F => (F.mem_fixingSubgroup_iff g).mp hg z z.prop) y
  · intro x hx
    obtain rfl | h0 := eq_or_ne x 0
    · exact zero_mem _
    obtain ⟨n, y, hn, hy, rfl⟩ := exists_teich_res p h0
    have hF : (y : Qpbar p) ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, mem_fixedField_iff]
      intro g hg
      suffices g • y = y from congrArg Subtype.val this
      apply root_of_unity_ext ((isUnit_natCast p _ n).mpr hn) _ hy
      · rw [ResidueField.residue_smul]
        exact (mem_fixedField_iff ..).mp hx _ ⟨g, hg, rfl⟩
      · rw [← smul_pow', hy, smul_one]
    let z : integers F := ⟨⟨y, hF⟩, y.prop⟩
    exact (mem_residueImage _).mpr ⟨residue _ z, ResidueField.algebraMap_residue ..⟩

theorem map_fixingSubgroup_residueAction :
    F.fixingSubgroup.map (residueAction p) = (residueImage F).fixingSubgroup := by
  rw [residueImage_eq_fixedField]
  exact (InfiniteGalois.fixingSubgroup_fixedField
    ⟨_, ((InfiniteGalois.fixingSubgroup_isClosed F).isCompact.image (continuous_residueAction p)).isClosed⟩).symm

theorem finrank_residueImage :
    Module.finrank (res ℚ_[p]) (residueImage F) =
      Module.finrank (res ℚ_[p]) (res F) :=
  (residueImageEquiv F).symm.toLinearEquiv.finrank_eq

variable (p) in
@[simp]
theorem residueImage_bot :
    residueImage (⊥ : IntermediateField ℚ_[p] (Qpbar p)) = ⊥ := by
  rw [← IntermediateField.finrank_eq_one_iff, finrank_residueImage]
  exact le_antisymm
    ((finrank_res_le ..).trans (IntermediateField.finrank_eq_one_iff.mpr rfl).le)
    Module.finrank_pos

variable (p) in
theorem residueAction_surjective : Function.Surjective (residueAction p) := by
  intro σ
  obtain ⟨g, -, hg⟩ : σ ∈ (⊤ : Subgroup (GQp p)).map (residueAction p) := by
    rw [← fixingSubgroup_bot, map_fixingSubgroup_residueAction, residueImage_bot, fixingSubgroup_bot]
    trivial
  exact ⟨g, hg⟩

theorem index_fixingSubgroup_sup_inertia :
    (F.fixingSubgroup ⊔ inertia p).index = Module.finrank (res ℚ_[p]) (res F) := by
  rw [← ker_residueAction, ← Subgroup.comap_map_eq,
    Subgroup.index_comap_of_surjective _ (residueAction_surjective p),
    map_fixingSubgroup_residueAction, ← finrank_eq_fixingSubgroup_index, finrank_residueImage]

theorem exists_geoFrob_mem_fixingSubgroup [Finite (res F)] :
    ∃ g ∈ F.fixingSubgroup, IsGeoFrob g (localResCard F) := by
  let := Fintype.ofFinite (res F)
  have : Algebra.IsAlgebraic (res F) (res (Qpbar p)) :=
    Algebra.IsAlgebraic.tower_top (K := res ℚ_[p]) _
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (res F) (res (Qpbar p))
  obtain ⟨g, hg, hφ⟩ : φ.symm.restrictScalars (res ℚ_[p]) ∈
      F.fixingSubgroup.map (residueAction p) := by
    rw [map_fixingSubgroup_residueAction, IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨y, rfl⟩
    exact φ.symm.commutes y
  refine ⟨g, hg, isGeoFrob_iff_res.mpr fun x => ?_⟩
  rw [← residueAction_apply, hφ, localResCard, Nat.card_eq_fintype_card]
  exact φ.apply_symm_apply x

variable (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)

theorem exists_geoFrobAt [NumberField K] : ∃ g, IsGeoFrobAt K ι g := by
  simpa only [IsGeoFrobAt, resCard, fixingSubgroup_localField] using exists_geoFrob_mem_fixingSubgroup (localField K ι)

theorem exists_geoFrobK [NumberField K] : ∃ σ, IsGeoFrobK K ι σ :=
  let ⟨g, hg⟩ := exists_geoFrobAt K ι
  ⟨resK K ι ⟨g, hg.1⟩, g, hg, rfl⟩

variable (p) in
theorem exists_geoFrob : ∃ g : GQp p, IsGeoFrob g p := by
  simpa only [isGeoFrobAt_bot] using exists_geoFrobAt ⊥ (p := p) (Classical.arbitrary _)

open Polynomial in
theorem pow_card_eq_iff {k L : Type*} [Field k] [Field L] [Finite k]
    (f : k →+* L) (x : L) : x ^ Nat.card k = x ↔ ∃ y, f y = x := by
  constructor
  · intro h
    exact splits_X_pow_nat_card_sub_X.mem_range_of_isRoot
      (Polynomial.X_pow_sub_X_ne_zero Finite.one_lt_card)
      (i := f) (by simp [IsRoot, h])
  · rintro ⟨y, rfl⟩
    let := Fintype.ofFinite k
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem pow_card_eq_iff_mem_residueImage [Finite (res F)] (x : res (Qpbar p)) :
    x ^ localResCard F = x ↔ x ∈ residueImage F :=
  pow_card_eq_iff (algebraMap (res F) (res (Qpbar p))) x

variable {K ι}

theorem fixingSubgroup_le_of_geoFrob [Finite (res F)]
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : inertia p ⊓ F.fixingSubgroup ≤ H) {g : GQp p}
    (hg : IsGeoFrob g (localResCard F)) (hF : g ∈ F.fixingSubgroup) (h : g ∈ H) :
    F.fixingSubgroup ≤ H := by
  let J := (H ⊓ F.fixingSubgroup).map (residueAction p)
  have hJ : IsClosed (J : Set (ResidueGal p)) :=
    ((hH.inter (InfiniteGalois.fixingSubgroup_isClosed F)).isCompact.image
      (continuous_residueAction p)).isClosed
  have le : fixedField J ≤ residueImage F := by
    intro x hx
    have hx' : g • x = x :=
      (mem_fixedField_iff ..).mp hx _ ⟨g, ⟨h, hF⟩, rfl⟩
    apply (pow_card_eq_iff_mem_residueImage F _).mp
    simpa only [hx'] using hg.res_eq x
  have le' : F.fixingSubgroup.map (residueAction p) ≤ J := by
    rw [map_fixingSubgroup_residueAction]
    exact (fixingSubgroup_antitone le).trans
      (InfiniteGalois.fixingSubgroup_fixedField ⟨_, hJ⟩).le
  intro x hx
  obtain ⟨y, ⟨hy, hyF⟩, he⟩ := le' (Subgroup.mem_map_of_mem _ hx)
  rw [← mul_inv_cancel_left y x]
  refine H.mul_mem hy (hi ⟨?_, F.fixingSubgroup.mul_mem (F.fixingSubgroup.inv_mem hyF) hx⟩)
  change y⁻¹ * x ∈ inertia p
  rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]

theorem IsGeoFrobAt.localGal_le [NumberField K] {g : GQp p}
    (hg : IsGeoFrobAt K ι g)
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : localInertia K ι ≤ H) (h : g ∈ H) :
    localGal K ι ≤ H := by
  rw [← fixingSubgroup_localField]
  exact fixingSubgroup_le_of_geoFrob _ H hH (by rwa [fixingSubgroup_localField]) hg.2
    (by rw [fixingSubgroup_localField]; exact hg.1) h

theorem IsGeoFrobAt.factor [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    ∃ y ∈ closure (Set.range fun n : ℕ => g ^ n),
      ∃ i ∈ localInertia K ι, y * i = x := by
  let Z := (Subgroup.zpowers g).topologicalClosure
  let ρ := residueAction p
  have hZ : IsClosed (Z : Set (GQp p)) := Subgroup.isClosed_topologicalClosure _
  have le : localGal K ι ≤ (Z.map ρ).comap ρ := by
    refine hg.localGal_le _ ?_ ?_ ?_
    · exact (hZ.isCompact.image (continuous_residueAction p)).isClosed.preimage
        (continuous_residueAction p)
    · rw [Subgroup.comap_map_eq]
      simp only [ρ, ker_residueAction]
      exact inf_le_left.trans le_sup_right
    · rw [Subgroup.comap_map_eq]
      exact (show Z ≤ Z ⊔ ρ.ker from le_sup_left)
        ((Subgroup.le_topologicalClosure _) (Subgroup.mem_zpowers g))
  obtain ⟨y, hy, he⟩ := le hx
  have leZ : Z ≤ localGal K ι := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr hg.1) (isClosed_localGal K ι)
  refine ⟨y, ?_, y⁻¹ * x, (mem_localInertia K ι).mpr ⟨?_, mul_mem (inv_mem (leZ hy)) hx⟩, by simp⟩
  · rw [← closure_range_zpow_eq_pow, ← Subgroup.coe_zpowers, ← Subgroup.topologicalClosure_coe]
    exact hy
  · rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]

theorem IsGeoFrobAt.mem_closure [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    x ∈ closure {h | ∃ n : ℕ, ∃ i ∈ localInertia K ι, g ^ n * i = h} := by
  obtain ⟨_, hy, i, hi, rfl⟩ := hg.factor hx
  refine Set.MapsTo.closure (f := (· * i)) ?_ (by fun_prop) hy
  rintro _ ⟨n, rfl⟩; exact ⟨n, i, hi, rfl⟩

theorem unram_factor_dense {g : GQp p} (hg : IsGeoFrob g p) :
    Dense {h | ∃ n : ℕ, ∃ i ∈ inertia p, g ^ n * i = h} := by
  intro x
  let ι : qbar →+* Qpbar p := Classical.arbitrary _
  have : IsGeoFrobAt ⊥ ι g := by simpa
  simpa only [localInertia, localGal_bot, inf_top_eq] using
    this.mem_closure (x := x) (by simp)

theorem dense_localGal {g : localGal K ι} [NumberField K]
    (hg : IsGeoFrob (g : GQp p) (resCard K ι)) :
    Dense {h : localGal K ι | ∃ n : ℕ, ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ g ^ n * i = h} := by
  intro x
  rw [closure_subtype]
  have hg' : IsGeoFrobAt K ι g := ⟨g.prop, hg⟩
  refine closure_mono ?_ (hg'.mem_closure x.prop)
  rintro _ ⟨n, i, hi, rfl⟩
  exact ⟨_, ⟨n, ⟨i, hi.2⟩, hi.1, rfl⟩, rfl⟩

theorem IsGeoFrobK.range_le [NumberField K] {σ : GK K}
    (hσ : IsGeoFrobK K ι σ)
    (H : Subgroup (GK K)) (hH : IsClosed (H : Set (GK K)))
    (hi : ∀ i : localGal K ι, (i : GQp p) ∈ inertia p → resK K ι i ∈ H) (h : σ ∈ H) :
    (resK K ι).range ≤ H := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rintro _ ⟨x, rfl⟩
  refine closure_minimal ?_ (hH.preimage (continuous_resK K ι)) (dense_localGal hg x)
  rintro _ ⟨n, i, hi', rfl⟩
  change resK K ι (_ * _) ∈ H
  rw [map_mul, map_pow]
  exact H.mul_mem (H.pow_mem h _) (hi i hi')

theorem IsGeoFrobAt.iff {g h : GQp p} (hg : IsGeoFrobAt K ι g) :
    IsGeoFrobAt K ι h ↔ g⁻¹ * h ∈ localInertia K ι := by
  rw [mem_localInertia]
  constructor
  · intro hh
    exact ⟨hg.2.inv_mul_mem_inertia hh.2, mul_mem (inv_mem hg.1) hh.1⟩
  · rintro ⟨hi, hh⟩
    rw [← mul_inv_cancel_left g h]
    exact ⟨mul_mem hg.1 hh, hg.2.mul_inertia hi⟩

theorem IsGeoFrobK.iff {σ τ : GK K} (hσ : IsGeoFrobK K ι σ) :
    IsGeoFrobK K ι τ ↔
      ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ σ * resK K ι i = τ := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rw [isGeoFrobK_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨g⁻¹ * h, hg.inv_mul_mem_inertia hh, by rw [← map_mul, mul_inv_cancel_left]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨g * i, hg.mul_inertia hi, map_mul ..⟩

variable {ι' : qbar →+* Qpbar p}

theorem samePlace_qbar_iff_post :
    SamePlace qbar ι ι' ↔ ∃ g : GQp p, g.toRingHom.comp ι = ι' := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_post_eq
    exact ⟨g, RingHom.ext fun x => hg x x.prop⟩
  · rintro ⟨g, rfl⟩; exact samePlace_post qbar ι g

theorem isGeoFrobK_iff_of_samePlace (h : SamePlace qbar ι ι') (σ : GK K) :
    IsGeoFrobK K ι σ ↔ IsGeoFrobK K ι' σ := by
  obtain ⟨_, rfl⟩ := samePlace_qbar_iff_post.mp h
  exact (isGeoFrobK_post ..).symm

theorem IsGeoFrob.dvd [Finite (res F)] {n : ℕ} {g : GQp p}
    (hg : IsGeoFrob g (p ^ n)) (h : g ∈ F.fixingSubgroup) :
    Module.finrank (res ℚ_[p]) (res F) ∣ n := by
  let := Fintype.ofFinite (res ℚ_[p])
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    orderOf_dvd_iff_pow_eq_one]
  refine AlgEquiv.ext fun x => ?_
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ← Nat.card_eq_fintype_card, card_res_qp]
  apply (algebraMap (res F) (res (Qpbar p))).injective
  rw [map_pow]
  have hx := smul_res_algebraMap p g
    (fun z : F => (F.mem_fixingSubgroup_iff g).mp h z z.prop) x
  simpa only [AlgEquiv.one_apply, hx] using hg.res_eq (algebraMap (res F) (res (Qpbar p)) x)

section BaseChange

variable {L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {g : GQp p} {σ : GK K}

theorem IsGeoFrob.resDeg_dvd {n : ℕ} (hg : IsGeoFrob g (p ^ n))
    (h : g ∈ localGal K ι) :
    resDeg K ι ∣ n := by
  rw [resDeg_eq_finrank]; exact hg.dvd _ (by simpa)

theorem IsGeoFrobAt.resDeg_eq (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hL : g ∈ localGal L ι) :
    resDeg L ι = resDeg K ι :=
  Nat.dvd_antisymm
    (IsGeoFrob.resDeg_dvd (by rw [← resCard_eq_pow]; exact hg.2) hL)
    (resDeg_dvd ι h)

theorem IsGeoFrobAt.baseChange (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hL : g ∈ localGal L ι) :
    IsGeoFrobAt L ι g :=
  ⟨hL, by rw [resCard_eq_pow, hg.resDeg_eq h hL, ← resCard_eq_pow]; exact hg.2⟩

theorem IsGeoFrobK.resDeg_eq (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    resDeg L ι = resDeg K ι := by
  obtain ⟨g, hg, he⟩ := hσ
  exact hg.resDeg_eq h (by rw [mem_localGal, he]; exact hL)

theorem IsGeoFrobK.resCard_eq (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    resCard L ι = resCard K ι := by
  rw [resCard_eq_pow, hσ.resDeg_eq h hL, ← resCard_eq_pow]

theorem IsGeoFrobK.baseChange (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    IsGeoFrobK L ι ⟨σ, hL⟩ := by
  obtain ⟨g, hg, he⟩ := hσ
  exact ⟨g, hg.baseChange h (by rw [mem_localGal, he]; exact hL), he⟩

theorem IsGeoFrobAt.pow_baseChange (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hu : localInertia K ι ≤ localGal L ι) :
    IsGeoFrobAt L ι (g ^ (resDeg L ι / resDeg K ι)) := by
  have he : IsGeoFrob (g ^ (resDeg L ι / resDeg K ι)) (resCard L ι) := by
    rw [resCard_eq_pow_div ι h]
    exact hg.2.pow _
  obtain ⟨f, hf⟩ := exists_geoFrobAt L ι
  refine hf.iff.mpr ?_
  rw [mem_localInertia]
  have hi := hf.2.inv_mul_mem_inertia he
  exact ⟨hi, hu ((mem_localInertia ..).mpr ⟨hi, mul_mem
    (inv_mem (localGal_antitone ι h hf.1)) (pow_mem hg.1 _)⟩)⟩

theorem IsGeoFrobK.pow_baseChange (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hu : localInertia K ι ≤ localGal L ι) :
    ∃ τ, IsGeoFrobK L ι τ ∧
      (τ : GQ) = (σ : GQ) ^ (resDeg L ι / resDeg K ι) := by
  obtain ⟨g, hg, he⟩ := hσ
  have hg' := hg.pow_baseChange h hu
  exact ⟨⟨_, (mem_localGal ..).mp hg'.1⟩, ⟨_, hg', rfl⟩,
    by change resQ ι _ = _; rw [map_pow, he]⟩

theorem IsGeoFrob.pow_resDeg (hg : IsGeoFrob g p)
    (hu : inertia p ≤ localGal K ι) :
    IsGeoFrobAt K ι (g ^ resDeg K ι) := by
  have : IsGeoFrobAt ⊥ ι g := by simpa
  simpa only [resDeg_bot, Nat.div_one] using this.pow_baseChange bot_le (inf_le_left.trans hu)

theorem IsGeoFrob.pow_mem_iff (hg : IsGeoFrob g p)
    (hu : inertia p ≤ localGal K ι) (n : ℕ) :
    g ^ n ∈ localGal K ι ↔ resDeg K ι ∣ n := by
  refine ⟨(hg.pow n).resDeg_dvd, ?_⟩
  rintro ⟨_, rfl⟩
  rw [pow_mul]
  exact pow_mem (hg.pow_resDeg hu).1 _

end BaseChange

theorem relIndex_sup {G : Type*} [Group G] (H N : Subgroup G) [N.Normal] :
    H.relIndex N = H.relIndex (H ⊔ N) := by
  rw [sup_comm]
  let f := Subgroup.quotientSubgroupOfEmbeddingOfLE H (show N ≤ N ⊔ H from le_sup_left)
  refine Nat.card_eq_of_bijective f ⟨f.injective, ?_⟩
  rintro ⟨⟨x, hx⟩⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  refine ⟨QuotientGroup.mk (⟨y, hy⟩ : N), ?_⟩
  apply QuotientGroup.eq.mpr
  change y⁻¹ * (y * z) ∈ H
  simpa using hz

theorem relIndex_inertia_mul_finrank :
    F.fixingSubgroup.relIndex (inertia p) * Module.finrank (res ℚ_[p]) (res F) =
      Module.finrank ℚ_[p] F := by
  rw [relIndex_sup, ← index_fixingSubgroup_sup_inertia,
    Subgroup.relIndex_mul_index le_sup_left, finrank_eq_fixingSubgroup_index]

section
variable (K) [NumberField K] (ι)

theorem relIndex_localGal_inertia :
    (localGal K ι).relIndex (inertia p) = (finPlace K ι).e := by
  refine Nat.eq_of_mul_eq_mul_right (resDeg_pos K ι) ?_
  rw [← finrank_localField_eq, ← fixingSubgroup_localField,
    resDeg_eq_finrank, relIndex_inertia_mul_finrank]

theorem relIndex_localInertia :
    (localInertia K ι).relIndex (inertia p) = (finPlace K ι).e := by
  rw [localInertia, Subgroup.inf_relIndex_left, relIndex_localGal_inertia]

theorem inertia_le_localGal_iff :
    inertia p ≤ localGal K ι ↔ (finPlace K ι).e = 1 := by
  rw [← relIndex_localGal_inertia, Subgroup.relIndex_eq_one]

theorem index_localGal_sup_inertia :
    (localGal K ι ⊔ inertia p).index = resDeg K ι := by
  rw [← fixingSubgroup_localField, index_fixingSubgroup_sup_inertia, resDeg_eq_finrank]

variable {K} {L : IntermediateField ℚ ℂ} [NumberField L]

theorem relIndex_localInertia_of_le (h : K ≤ L) :
    (localInertia L ι).relIndex (localInertia K ι) * (finPlace K ι).e = (finPlace L ι).e := by
  rw [← relIndex_localInertia, Subgroup.relIndex_mul_relIndex _ _ _ (localInertia_antitone ι h)
    inf_le_left, relIndex_localInertia]

theorem localInertia_le_localGal_iff (h : K ≤ L) :
    localInertia K ι ≤ localGal L ι ↔ (finPlace L ι).e = (finPlace K ι).e := by
  rw [← relIndex_localInertia_of_le ι h, mul_eq_right₀ (finPlace K ι).e_pos.ne',
    Subgroup.relIndex_eq_one]
  exact ⟨fun h => le_inf inf_le_left h, fun h => h.trans inf_le_right⟩

end

open NumberField

variable (p K) [NumberField K]

theorem not_dvd_discr_iff :
    ¬(p : ℤ) ∣ discr K ↔ ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
  have hp := (Fact.out : p.Prime)
  rw [not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp hp),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  simp only [inertia_le_localGal_iff]
  constructor
  · intro h ι
    apply h
    exact ⟨by rw [FinPlace.under_int, resPrime_finPlace]⟩
  · intro h P hP hlo
    have pne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
      simp [hp.ne_zero]
    let v : FinPlace K := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot pne P⟩
    have hv : v.resPrime.val = p := by
      change Ideal.absNorm (P.under ℤ) = p
      rw [← hlo.over, Ideal.absNorm_span_natCast]
      simp
    obtain ⟨ι, hi⟩ := pPlace_surjective K p ⟨v, hv⟩
    have he : finPlace K ι = v := congrArg Subtype.val hi
    change v.e = 1
    rw [← he, h]

theorem eventually_inertia_le :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
  rw [eventually_cofinite]
  have h := (Set.finite_Iic (discr K).natAbs).preimage
    (f := fun p : Nat.Primes => p.val) (Subtype.val_injective.injOn)
  refine h.subset fun p hp => Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero _)) ?_
  rw [← Int.natCast_dvd]
  exact not_not.mp (mt (not_dvd_discr_iff p K).mp hp)

theorem eventually_localInertia_eq :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, localInertia K ι = inertia p :=
  (eventually_inertia_le K).mono fun _ h ι => inf_eq_left.mpr (h ι)

theorem eventually_resQ_mem {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p), ∀ g ∈ inertia p, resQ ι g ∈ s := by
  obtain ⟨L, hL, _, _, h⟩ := exists_galois_GK_subset ⊥ hs
  exact (eventually_inertia_le L).mono fun _ hu ι _ hg => h (hu ι hg)

omit [NumberField K] in
theorem eventually_resK_mem {s : Set (GK K)} (hs : s ∈ 𝓝 1) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : localGal K ι),
      (g : GQp p) ∈ inertia p → resK K ι g ∈ s := by
  rw [nhds_subtype] at hs
  obtain ⟨t, ht, h⟩ := hs
  exact (eventually_resQ_mem ht).mono fun _ hu ι _ hg => h (hu ι _ hg)

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end
