import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Bases

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.SuccMinima -/
section
open MeasureTheory Module Set
open scoped Pointwise

namespace Matveev.SuccMinima

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def Packing (Γ : AddSubgroup E) (S : Set E) : Prop := ∀ x ∈ S, ∀ y ∈ S, x - y ∈ Γ → x = y

noncomputable def shear {V W : Submodule ℝ E} (h : IsCompl V W) (d : ℝ) : E →ₗ[ℝ] E :=
  LinearMap.id + (d - 1) • W.projection V h.symm

lemma det_shear {V W : Submodule ℝ E} (h : IsCompl V W) (d : ℝ) :
    LinearMap.det (shear h d) = d ^ finrank ℝ W := by
  set e := Submodule.prodEquivOfIsCompl V W h with he
  have key : shear h d = (e : (V × W) →ₗ[ℝ] E) ∘ₗ
      (LinearMap.prodMap LinearMap.id (d • LinearMap.id)) ∘ₗ (e.symm : E →ₗ[ℝ] (V × W)) := by
    ext x
    obtain ⟨⟨v, w⟩, rfl⟩ := e.surjective x
    have h1 : W.projection V h.symm (e (v, w)) = w := by
      rw [he, Submodule.coe_prodEquivOfIsCompl', map_add,
        Submodule.projection_apply_of_mem_right h.symm v.2, zero_add,
        Submodule.projection_apply_left h.symm w]
    simp only [shear, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, h1,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply]
    rw [he, Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl']
    simp only [Submodule.coe_smul]
    module
  rw [key, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul,
    LinearMap.det_id, mul_one]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem shear_step {B : Set E} (hBo : IsOpen B) (hBc : Convex ℝ B) (Γ : AddSubgroup E) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (V : Submodule ℝ E)
    (hV : ∀ x ∈ t • B, ∀ y ∈ t • B, x - y ∈ Γ → x - y ∈ V) {S : Set E} (hS : MeasurableSet S)
    (hSB : S ⊆ s • B) (hpack : Packing Γ S) :
    ∃ S' : Set E, MeasurableSet S' ∧ S' ⊆ t • B ∧ Packing Γ S' ∧
      ENNReal.ofReal ((t / s) ^ (finrank ℝ E - finrank ℝ V)) * μ S ≤ μ S' := by
  obtain ⟨W, hVW⟩ := V.exists_isCompl
  have hdim : finrank ℝ W = finrank ℝ E - finrank ℝ V := by
    have := Submodule.finrank_add_eq_of_isCompl hVW
    omega
  set c := t / s with hc
  have hc1 : 1 ≤ c := by rw [hc, one_le_div hs]; exact hst
  have hc0 : 0 < c := by linarith
  set P := W.projection V hVW.symm with hP
  have hPc : Continuous P := P.continuous_of_finiteDimensional
  set L := shear hVW c⁻¹ with hL
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hLa : ∀ x, L x = x + (c⁻¹ - 1) • P x := fun x ↦ rfl
  have hPV : ∀ v ∈ V, P v = 0 := fun v hv ↦ Submodule.projection_apply_of_mem_right hVW.symm hv
  have hPP : ∀ x, P (P x) = P x := fun x ↦
    Submodule.projection_apply_of_mem_left hVW.symm (Submodule.projection_apply_mem hVW.symm x)
  have hPx : ∀ x, x - P x ∈ V := fun x ↦ by
    rw [← Submodule.projection_apply_eq_zero_iff hVW.symm, map_sub]
    change P x - P (P x) = 0
    rw [hPP, sub_self]
  have hsB : IsOpen (s • B) := hBo.smul₀ hs.ne'
  set v : ℕ → V := TopologicalSpace.denseSeq V with hv
  have hvd : DenseRange v := TopologicalSpace.denseRange_denseSeq V
  set a : ℕ → Set E := fun m ↦ {w | w + (v m : E) ∈ s • B} with ha
  have haM : ∀ m, MeasurableSet (a m) := fun m ↦
    (hsB.preimage (continuous_id.add continuous_const)).measurableSet
  set T : ℕ → Set E := fun m ↦ P ⁻¹' (disjointed a m) with hT
  have hTM : ∀ m, MeasurableSet (T m) := fun m ↦
    hPc.measurable (MeasurableSet.disjointed haM m)
  have hTdis : ∀ m m' x, x ∈ disjointed a m → x ∈ disjointed a m' → m = m' := by
    intro m m' x hx hx'
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_disjointed a hne) hx hx'
  have hTcov : s • B ⊆ ⋃ m, T m := by
    intro x hx
    have h1 : ∃ m, P x + (v m : E) ∈ s • B := by
      have hO : IsOpen {u : V | P x + (u : E) ∈ s • B} :=
        hsB.preimage (continuous_const.add continuous_subtype_val)
      have hne : ({u : V | P x + (u : E) ∈ s • B}).Nonempty :=
        ⟨⟨x - P x, hPx x⟩, by simpa using hx⟩
      obtain ⟨m, hm⟩ := hvd.exists_mem_open hO hne
      exact ⟨m, hm⟩
    obtain ⟨m, hm⟩ := h1
    have h2 : P x ∈ ⋃ m, disjointed a m := by
      rw [iUnion_disjointed]
      exact mem_iUnion.mpr ⟨m, hm⟩
    obtain ⟨m', hm'⟩ := mem_iUnion.mp h2
    exact mem_iUnion.mpr ⟨m', hm'⟩
  
  set Ψ : ℕ → E → E := fun m y ↦ L (y + -((c - 1) • (v m : E))) with hΨ
  have hPΨ : ∀ m y, P (Ψ m y) = c⁻¹ • P y := by
    intro m y
    have h1 : P (y + -((c - 1) • (v m : E))) = P y := by
      rw [map_add, map_neg, map_smul, hPV _ (v m).2, smul_zero, neg_zero, add_zero]
    simp only [hΨ, hLa, map_add P, map_smul P, hPP]
    rw [map_neg, map_smul, hPV _ (v m).2]
    module
  have hΨeq : ∀ m y, y = Ψ m y + (c - 1) • (P (Ψ m y) + (v m : E)) := by
    intro m y
    rw [hPΨ]
    have h1 : P (y + -((c - 1) • (v m : E))) = P y := by
      rw [map_add, map_neg, map_smul, hPV _ (v m).2, smul_zero, neg_zero, add_zero]
    simp only [hΨ, hLa, h1]
    have h2 : (c - 1) • c⁻¹ • P y = (1 - c⁻¹) • P y := by
      rw [smul_smul]
      congr 1
      field_simp
    rw [smul_add, h2]
    module
  set S' : Set E := ⋃ m, Ψ m ⁻¹' (S ∩ T m) with hS'
  have hΨm : ∀ m, Measurable (Ψ m) := fun m ↦
    (hLc.comp (continuous_id.add continuous_const)).measurable
  have hS'm : ∀ m, MeasurableSet (Ψ m ⁻¹' (S ∩ T m)) := fun m ↦ hΨm m (hS.inter (hTM m))
  have hS't : S' ⊆ t • B := by
    intro y hy
    obtain ⟨m, hy1, hy2⟩ := mem_iUnion.mp hy
    obtain ⟨b1, hb1, e1⟩ := hSB hy1
    have h2 : P (Ψ m y) + (v m : E) ∈ s • B := disjointed_subset a m hy2
    obtain ⟨b2, hb2, e2⟩ := h2
    have hb : c⁻¹ • b1 + (1 - c⁻¹) • b2 ∈ B :=
      hBc hb1 hb2 (by positivity) (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hc1) (by ring)
    refine ⟨_, hb, ?_⟩
    simp only at e1 e2
    rw [hΨeq m y, ← e2, ← e1]
    have ht : t = c * s := by rw [hc]; field_simp
    have h3 : c * s * c⁻¹ = s := by field_simp
    have h4 : c * s * (1 - c⁻¹) = (c - 1) * s := by field_simp
    show t • (c⁻¹ • b1 + (1 - c⁻¹) • b2) = s • b1 + (c - 1) • (s • b2)
    rw [ht, smul_add, smul_smul, smul_smul, smul_smul, h3, h4]
  refine ⟨S', MeasurableSet.iUnion hS'm, hS't, ?_, ?_⟩
  · intro y hy y' hy' hyy
    have hyV := hV y (hS't hy) y' (hS't hy') hyy
    obtain ⟨m, hy1, hy2⟩ := mem_iUnion.mp hy
    obtain ⟨m', hy1', hy2'⟩ := mem_iUnion.mp hy'
    have hPy : P y = P y' := by
      have := hPV _ hyV
      rw [map_sub] at this
      exact sub_eq_zero.mp this
    have hPe : P (Ψ m y) = P (Ψ m' y') := by rw [hPΨ, hPΨ, hPy]
    have hmm : m = m' := by
      refine hTdis m m' (P (Ψ m y)) hy2 ?_
      rw [hPe]
      exact hy2'
    subst hmm
    have hd : Ψ m y - Ψ m y' = y - y' := by
      have h1 := hΨeq m y
      have h2 := hΨeq m y'
      rw [hPe] at h1
      calc Ψ m y - Ψ m y' = (Ψ m y + (c - 1) • (P (Ψ m y') + (v m : E))) -
            (Ψ m y' + (c - 1) • (P (Ψ m y') + (v m : E))) := by abel
        _ = y - y' := by rw [← h1, ← h2]
    have := hpack _ hy1 _ hy1' (by rw [hd]; exact hyy)
    rw [hΨeq m y, hΨeq m y', this]
  · have hdisj : Pairwise (Function.onFun Disjoint fun m ↦ Ψ m ⁻¹' (S ∩ T m)) := by
      intro m m' hne
      refine Set.disjoint_left.mpr fun y hy hy' ↦ hne ?_
      refine hTdis m m' (c⁻¹ • P y) ?_ ?_
      · rw [← hPΨ m y]; exact hy.2
      · rw [← hPΨ m' y]; exact hy'.2
    have hdet : LinearMap.det L ≠ 0 := by
      rw [hL, det_shear]
      positivity
    have hvol : ∀ m, μ (Ψ m ⁻¹' (S ∩ T m)) =
        ENNReal.ofReal (c ^ (finrank ℝ E - finrank ℝ V)) * μ (S ∩ T m) := by
      intro m
      have e1 : Ψ m ⁻¹' (S ∩ T m) =
          (fun y ↦ y + -((c - 1) • (v m : E))) ⁻¹' (L ⁻¹' (S ∩ T m)) := rfl
      rw [e1, measure_preimage_add_right, Measure.addHaar_preimage_linearMap μ hdet, hL, det_shear, hdim,
        inv_pow, inv_inv, abs_of_pos (by positivity)]
    rw [hS', measure_iUnion hdisj hS'm]
    simp only [hvol]
    rw [ENNReal.tsum_mul_left]
    gcongr
    calc μ S ≤ μ (⋃ m, S ∩ T m) := by
          refine measure_mono fun x hx ↦ ?_
          obtain ⟨m, hm⟩ := mem_iUnion.mp (hTcov (hSB hx))
          exact mem_iUnion.mpr ⟨m, hx, hm⟩
      _ ≤ ∑' m, μ (S ∩ T m) := measure_iUnion_le _

theorem exists_minima {B : Set E} (hBo : IsOpen B) (hBc : Convex ℝ B) (Γ : AddSubgroup E) (g : E → ℝ)
    (hg : ∀ t : ℝ, 0 < t → ∀ x ∈ t • B, ∀ y ∈ t • B, x - y ∈ Γ → g (x - y) < t)
    (hgpos : ∀ γ ∈ Γ, γ ≠ 0 → 0 < g γ) (hgfin : ∀ R : ℝ, {γ | γ ∈ Γ ∧ g γ ≤ R}.Finite)
    {k : ℕ} (hk : finrank ℝ (Submodule.span ℝ (Γ : Set E)) = k) :
    ∃ m : Fin k → E, LinearIndependent ℝ m ∧ (∀ i, m i ∈ Γ) ∧ ∃ t₀ : ℝ, ∀ t ≥ t₀,
      ∃ S : Set E, MeasurableSet S ∧ S ⊆ t • B ∧ Packing Γ S ∧
        ENNReal.ofReal ((∏ i, g (m i)) * t ^ (finrank ℝ E - k)) * μ B ≤ μ S := by
  have hkn : k ≤ finrank ℝ E := by rw [← hk]; exact Submodule.finrank_le _
  
  have hmin : ∀ U : Submodule ℝ E, (∃ γ ∈ Γ, γ ∉ U) →
      ∃ γ ∈ Γ, γ ∉ U ∧ ∀ γ' ∈ Γ, γ' ∉ U → g γ ≤ g γ' := by
    rintro U ⟨γ₀, hγ₀, hU₀⟩
    have hfin : {γ | (γ ∈ Γ ∧ g γ ≤ g γ₀) ∧ γ ∉ U}.Finite := (hgfin (g γ₀)).subset fun γ h ↦ h.1
    obtain ⟨γ, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hfin.exists_minimalFor g _ ⟨γ₀, ⟨⟨hγ₀, le_rfl⟩, hU₀⟩⟩
    refine ⟨γ, h1, h3, fun γ' h1' h3' ↦ ?_⟩
    rcases le_total (g γ) (g γ') with h | h
    · exact h
    · exact h4 ⟨⟨h1', h.trans h2⟩, h3'⟩ h
  have main : ∀ j ≤ k, ∃ m : Fin j → E, LinearIndependent ℝ m ∧ (∀ i, m i ∈ Γ) ∧ ∃ s : ℝ, 0 < s ∧
      (∀ γ ∈ Γ, γ ∉ Submodule.span ℝ (range m) → s ≤ g γ) ∧
      ∃ S : Set E, MeasurableSet S ∧ S ⊆ s • B ∧ Packing Γ S ∧
        ENNReal.ofReal ((∏ i, g (m i)) * s ^ (finrank ℝ E - j)) * μ B ≤ μ S := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨s, hs, hsg⟩ : ∃ s : ℝ, 0 < s ∧ ∀ γ ∈ Γ, γ ≠ 0 → s ≤ g γ := by
        by_cases h : ∃ γ ∈ Γ, γ ∉ (⊥ : Submodule ℝ E)
        · obtain ⟨γ, h1, h2, h3⟩ := hmin ⊥ h
          refine ⟨g γ, hgpos γ h1 fun h0 ↦ h2 (by rw [h0]; exact zero_mem _), fun γ' h4 h5 ↦ ?_⟩
          exact h3 γ' h4 fun h6 ↦ h5 ((Submodule.mem_bot ℝ).mp h6)
        · push Not at h
          refine ⟨1, one_pos, fun γ h1 h2 ↦ absurd ((Submodule.mem_bot ℝ).mp (h γ h1)) h2⟩
      refine ⟨Fin.elim0, linearIndependent_empty_type, fun i ↦ i.elim0, s, hs, ?_, s • B,
        (hBo.smul₀ hs.ne').measurableSet, Subset.rfl, ?_, ?_⟩
      · intro γ h1 h2
        refine hsg γ h1 fun h0 ↦ h2 (by rw [h0]; exact zero_mem _)
      · intro x hx y hy hxy
        by_contra hne
        exact absurd (hg s hs x hx y hy hxy) (not_lt.mpr (hsg _ hxy (sub_ne_zero.mpr hne)))
      · rw [Measure.addHaar_smul, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Nat.sub_zero,
          abs_of_pos (pow_pos hs _)]
    | succ j ih =>
      intro hj
      obtain ⟨m, hm, hmΓ, s, hs, hsg, S, hSm, hSB, hSp, hSv⟩ := ih (by omega)
      have hrank : finrank ℝ (Submodule.span ℝ (range m)) = j := by
        rw [finrank_span_eq_card hm, Fintype.card_fin]
      have hex : ∃ γ ∈ Γ, γ ∉ Submodule.span ℝ (range m) := by
        by_contra! hcon
        have : Submodule.span ℝ (Γ : Set E) ≤ Submodule.span ℝ (range m) :=
          Submodule.span_le.mpr hcon
        have := Submodule.finrank_mono this
        omega
      obtain ⟨γ, hγΓ, hγU, hγmin⟩ := hmin _ hex
      have hst : s ≤ g γ := hsg γ hγΓ hγU
      have ht : 0 < g γ := hs.trans_le hst
      obtain ⟨S', hS'm, hS'B, hS'p, hS'v⟩ := shear_step μ hBo hBc Γ hs hst
        (Submodule.span ℝ (range m)) (fun x hx y hy hxy ↦ by
          by_contra hU
          exact absurd (hg _ ht x hx y hy hxy) (not_lt.mpr (hγmin _ hxy hU))) hSm hSB hSp
      refine ⟨Fin.snoc m γ, linearIndependent_finSnoc.mpr ⟨hm, hγU⟩, ?_, g γ, ht, ?_, S', hS'm, hS'B,
        hS'p, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · rw [Fin.snoc_last]; exact hγΓ
        · rw [Fin.snoc_castSucc]; exact hmΓ i
      · intro γ' h1 h2
        refine hγmin γ' h1 fun h3 ↦ h2 (Submodule.span_mono ?_ h3)
        rintro _ ⟨i, rfl⟩
        exact ⟨i.castSucc, by rw [Fin.snoc_castSucc]⟩
      · refine le_trans ?_ hS'v
        refine le_trans (le_of_eq ?_) (mul_le_mul_right hSv _)
        rw [hrank, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        congr 2
        have e1 : finrank ℝ E - j = (finrank ℝ E - (j + 1)) + 1 := by omega
        rw [e1, div_pow, pow_succ (g γ)]
        field_simp
  obtain ⟨m, hm, hmΓ, s, hs, hsg, S, hSm, hSB, hSp, hSv⟩ := main k le_rfl
  refine ⟨m, hm, hmΓ, s, fun t hst ↦ ?_⟩
  have hrank : finrank ℝ (Submodule.span ℝ (range m)) = k := by
    rw [finrank_span_eq_card hm, Fintype.card_fin]
  have hspan : Submodule.span ℝ (range m) = Submodule.span ℝ (Γ : Set E) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono ?_) (by rw [hrank, hk])
    rintro _ ⟨i, rfl⟩
    exact hmΓ i
  obtain ⟨S', hS'm, hS'B, hS'p, hS'v⟩ := shear_step μ hBo hBc Γ hs hst
    (Submodule.span ℝ (range m)) (fun x _ y _ hxy ↦ by
      rw [hspan]
      exact Submodule.subset_span hxy) hSm hSB hSp
  refine ⟨S', hS'm, hS'B, hS'p, le_trans ?_ hS'v⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hSv _)
  rw [hrank, ← mul_assoc, ← ENNReal.ofReal_mul (by have := hs.trans_le hst; positivity)]
  congr 2
  rw [div_pow]
  field_simp

end Matveev.SuccMinima
end

/- Matveev.WeightedLength -/
section
open Height AdmissibleAbsValues Real Finset Function

namespace Matveev

variable {K : Type*} [Field K] {J : Type*} [Fintype J]

noncomputable def wArch (w : J → ℝ) (v : AbsoluteValue K ℝ) (a : J → K) : ℝ :=
  √(∑ j, (v (a j) * w j) ^ 2)

lemma wArch_nonneg (w : J → ℝ) (v : AbsoluteValue K ℝ) (a : J → K) : 0 ≤ wArch w v a :=
  sqrt_nonneg _

lemma wArch_zero (w : J → ℝ) (v : AbsoluteValue K ℝ) : wArch w v (0 : J → K) = 0 := by
  simp [wArch]

lemma wArch_mul_le (w : J → ℝ) (v : AbsoluteValue K ℝ) (δ ε : J → K) :
    wArch w v (δ * ε) ≤ (⨆ j, v (δ j)) * wArch w v ε := by
  unfold wArch
  have hM : 0 ≤ ⨆ j, v (δ j) := Real.iSup_nonneg_of_nonnegHomClass v _
  rw [← sqrt_sq hM, ← sqrt_mul (sq_nonneg _), mul_sum]
  refine sqrt_le_sqrt (sum_le_sum fun j _ ↦ ?_)
  have hj : v (δ j) ≤ ⨆ j, v (δ j) := Finite.le_ciSup_of_le j le_rfl
  rw [Pi.mul_apply, map_mul, mul_assoc, mul_pow, ← sq_abs (v (δ j))]
  have h0 : 0 ≤ v (δ j) := v.nonneg _
  have : |v (δ j)| ^ 2 ≤ (⨆ j, v (δ j)) ^ 2 := by
    rw [abs_of_nonneg h0]; exact pow_le_pow_left₀ h0 hj 2
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

lemma abv_dot_le_wArch (w : J → ℝ) (hw : ∀ j, 0 < w j) (v : AbsoluteValue K ℝ) (a p : J → K) :
    v (∑ j, a j * p j) ≤ wArch w v a * wArch (fun j ↦ (w j)⁻¹) v p := by
  calc v (∑ j, a j * p j) ≤ ∑ j, v (a j * p j) := v.sum_le _ _
    _ = ∑ j, (v (a j) * w j) * (v (p j) * (w j)⁻¹) := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [map_mul]; field_simp [(hw j).ne']
    _ ≤ _ := sum_mul_le_sqrt_mul_sqrt _ _ _

lemma abv_dot_le_iSup {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (a p : J → K) :
    v (∑ j, a j * p j) ≤ (⨆ j, v (a j)) * ⨆ j, v (p j) := by
  have h := IsNonarchimedean.apply_sum_le (l := fun j ↦ a j * p j) hv (s := univ)
  refine h.trans ?_
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simp
  have : Nonempty (univ : Finset J) := ⟨⟨hJ.some, mem_univ _⟩⟩
  refine ciSup_le fun i ↦ ?_
  rw [map_mul]
  exact mul_le_mul (Finite.le_ciSup_of_le i.1 le_rfl) (Finite.le_ciSup_of_le i.1 le_rfl)
    (v.nonneg _) (Real.iSup_nonneg_of_nonnegHomClass v _)

variable [AdmissibleAbsValues K]

noncomputable def wLen (w : J → ℝ) (a : J → K) : ℝ :=
  (archAbsVal.map fun v ↦ wArch w v a).prod * ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (a j)

lemma wLen_nonneg (w : J → ℝ) (a : J → K) : 0 ≤ wLen w a := by
  unfold wLen
  refine mul_nonneg (Multiset.prod_map_nonneg fun v _ ↦ wArch_nonneg w v a)
    (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)

omit [Fintype J] in
lemma hasFiniteMulSupport_iSup [Finite J] {x : J → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| ne_iff.mp hx
  suffices (fun v : nonarchAbsVal ↦ ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert! this with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty J := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  fun_prop (disch := grind)

lemma wLen_zero (w : J → ℝ) (h : archAbsVal (K := K) ≠ 0) : wLen w (0 : J → K) = 0 := by
  unfold wLen
  obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero h
  rw [Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨v, hv, wArch_zero w v⟩), zero_mul]

theorem wLen_mul_le (w : J → ℝ) (h : archAbsVal (K := K) ≠ 0) (δ ε : J → K) :
    wLen w (δ * ε) ≤ mulHeight δ * wLen w ε := by
  rcases eq_or_ne (δ * ε) 0 with h0 | h0
  · rw [h0, wLen_zero w h]
    exact mul_nonneg (mulHeight_pos δ).le (wLen_nonneg w ε)
  have hδ : δ ≠ 0 := by rintro rfl; simp at h0
  have hε : ε ≠ 0 := by rintro rfl; simp at h0
  have : Nonempty J := .intro (ne_iff.mp hδ).choose
  rw [mulHeight_eq hδ]
  unfold wLen
  have hA : (archAbsVal.map fun v ↦ wArch w v (δ * ε)).prod ≤
      (archAbsVal.map fun v ↦ ⨆ j, v (δ j)).prod * (archAbsVal.map fun v ↦ wArch w v ε).prod := by
    rw [← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ wArch_nonneg w v _)
      fun v _ ↦ wArch_mul_le w v δ ε
  have hF : ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val ((δ * ε) j) ≤
      (∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (δ j)) * ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (ε j) := by
    rw [← finprod_mul_distrib (hasFiniteMulSupport_iSup hδ) (hasFiniteMulSupport_iSup hε)]
    refine finprod_le_finprod₀ (hasFiniteMulSupport_iSup h0)
      (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
      ((hasFiniteMulSupport_iSup hδ).mul (hasFiniteMulSupport_iSup hε)) fun v ↦ ?_
    refine ciSup_le fun j ↦ ?_
    rw [Pi.mul_apply, map_mul]
    exact mul_le_mul (Finite.le_ciSup_of_le j le_rfl) (Finite.le_ciSup_of_le j le_rfl)
      (v.val.nonneg _) (Real.iSup_nonneg_of_nonnegHomClass v.val _)
  have hF0 : 0 ≤ ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val ((δ * ε) j) :=
    finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _
  have hA0 : 0 ≤ (archAbsVal.map fun v ↦ ⨆ j, v (δ j)).prod *
      (archAbsVal.map fun v ↦ wArch w v ε).prod :=
    mul_nonneg (Multiset.prod_map_nonneg fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
      (Multiset.prod_map_nonneg fun v _ ↦ wArch_nonneg w v _)
  calc (archAbsVal.map fun v ↦ wArch w v (δ * ε)).prod *
        ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val ((δ * ε) j)
      ≤ ((archAbsVal.map fun v ↦ ⨆ j, v (δ j)).prod * (archAbsVal.map fun v ↦ wArch w v ε).prod) *
        ((∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (δ j)) * ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (ε j)) :=
        mul_le_mul hA hF hF0 hA0
    _ = _ := by ring

end Matveev

namespace Matveev

lemma archAbsVal_ne_zero (K : Type*) [Field K] [NumberField K] : archAbsVal (K := K) ≠ 0 := by
  intro h
  have := NumberField.totalWeight_pos K
  simp [totalWeight, h] at this

end Matveev
end

/- Matveev.ZeroPoints -/
section
open MvPolynomial
open scoped Pointwise

namespace Matveev.Zero

variable {ι : Type*}

abbrev G (ι : Type*) := Multiplicative ℂ × (ι → ℂˣ)

abbrev R (ι : Type*) := MvPolynomial (Option ι) ℂ

def pt (g : G ι) : Option ι → ℂ
  | none => Multiplicative.toAdd g.1
  | some j => (g.2 j : ℂ)

@[simp] lemma pt_none (g : G ι) : pt g none = Multiplicative.toAdd g.1 := rfl
@[simp] lemma pt_some (g : G ι) (j : ι) : pt g (some j) = (g.2 j : ℂ) := rfl

noncomputable def ev (g : G ι) : R ι →+* ℂ := MvPolynomial.eval (pt g)

@[simp] lemma ev_C (g : G ι) (c : ℂ) : ev g (C c) = c := by simp [ev]
@[simp] lemma ev_X_none (g : G ι) : ev g (X none) = Multiplicative.toAdd g.1 := by simp [ev]
@[simp] lemma ev_X_some (g : G ι) (j : ι) : ev g (X (some j)) = (g.2 j : ℂ) := by simp [ev]

lemma ev_smul (g : G ι) (c : ℂ) (f : R ι) : ev g (c • f) = c * ev g f := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, ev_C]

noncomputable def trX (g : G ι) : Option ι → R ι
  | none => X none + C (Multiplicative.toAdd g.1)
  | some j => C (g.2 j : ℂ) * X (some j)

noncomputable def tr (g : G ι) : R ι →ₐ[ℂ] R ι := aeval (trX g)

lemma ev_tr (g h : G ι) (f : R ι) : ev h (tr g f) = ev (g * h) f := by
  have : (ev h).comp (tr g : R ι →+* R ι) = ev (g * h) := by
    refine MvPolynomial.ringHom_ext (fun c ↦ by simp [tr]) fun i ↦ ?_
    cases i with
    | none => simp [tr, trX, add_comm]
    | some j => simp [tr, trX]
  exact RingHom.congr_fun this f

lemma tr_tr (g h : G ι) (f : R ι) : tr g (tr h f) = tr (g * h) f := by
  have : (tr g).comp (tr h) = tr (g * h) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    cases i with
    | none => simp [tr, trX, add_assoc]
    | some j => simp [tr, trX]; ring
  exact AlgHom.congr_fun this f

lemma tr_one (f : R ι) : tr (1 : G ι) f = f := by
  have : tr (1 : G ι) = AlgHom.id ℂ (R ι) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    cases i with
    | none => simp [tr, trX]
    | some j => simp [tr, trX]
  rw [this, AlgHom.id_apply]

noncomputable def trEquiv (g : G ι) : R ι ≃+* R ι where
  toFun := tr g
  invFun := tr g⁻¹
  left_inv f := by rw [tr_tr, inv_mul_cancel, tr_one]
  right_inv f := by rw [tr_tr, mul_inv_cancel, tr_one]
  map_mul' := map_mul _
  map_add' := map_add _

@[simp] lemma trEquiv_apply (g : G ι) (f : R ι) : trEquiv g f = tr g f := rfl

noncomputable def I (A : Set (G ι)) : Ideal (R ι) :=
  { add_mem' := fun hf hh g hg ↦ by rw [map_add, hf g hg, hh g hg, add_zero]
    carrier := {f | ∀ g ∈ A, ev g f = 0}
    zero_mem' := fun g _ ↦ map_zero _
    smul_mem' := fun c f hf g hg ↦ by rw [smul_eq_mul, map_mul, hf g hg, mul_zero] }

lemma mem_I {A : Set (G ι)} {f : R ι} : f ∈ I A ↔ ∀ g ∈ A, ev g f = 0 := Iff.rfl

def V (S : Set (R ι)) : Set (G ι) := {g | ∀ f ∈ S, ev g f = 0}

lemma mem_V {S : Set (R ι)} {g : G ι} : g ∈ V S ↔ ∀ f ∈ S, ev g f = 0 := Iff.rfl

lemma I_anti {A B : Set (G ι)} (h : A ⊆ B) : I B ≤ I A := fun _ hf g hg ↦ hf g (h hg)

lemma V_anti {S T : Set (R ι)} (h : S ⊆ T) : V T ⊆ V S := fun _ hg f hf ↦ hg f (h hf)

lemma subset_V_I (A : Set (G ι)) : A ⊆ V (I A : Set (R ι)) := fun g hg _ hf ↦ hf g hg

lemma mem_I_singleton {g : G ι} {f : R ι} : f ∈ I {g} ↔ ev g f = 0 := by
  rw [mem_I]
  exact ⟨fun h ↦ h g rfl, fun h g' hg' ↦ by rw [hg']; exact h⟩

instance (g : G ι) : (I {g} : Ideal (R ι)).IsPrime := by
  have : I {g} = RingHom.ker (ev g) := by
    ext f
    rw [mem_I_singleton, RingHom.mem_ker]
  rw [this]
  exact RingHom.ker_isPrime _

lemma mem_V_iff_le {J : Ideal (R ι)} {g : G ι} : g ∈ V (J : Set (R ι)) ↔ J ≤ I {g} :=
  ⟨fun h f hf ↦ mem_I_singleton.mpr (h f hf), fun h _ hf ↦ mem_I_singleton.mp (h hf)⟩

theorem I_V [Finite ι] {q : Ideal (R ι)} (hq : q.IsPrime) {g : G ι} (hg : q ≤ I {g}) :
    I (V (q : Set (R ι))) = q := by
  classical
  have := Fintype.ofFinite ι
  refine le_antisymm (fun f hf ↦ ?_) fun f hf g hg ↦ hg f hf
  
  set Y : R ι := ∏ j, X (some j) with hY
  have hYq : Y ∉ q := fun h ↦ by
    have h1 := mem_I_singleton.mp (hg h)
    rw [hY, map_prod, Finset.prod_eq_zero_iff] at h1
    obtain ⟨j, -, hj⟩ := h1
    rw [ev_X_some] at hj
    exact (g.2 j).ne_zero hj
  have h2 : f * Y ∈ vanishingIdeal ℂ (zeroLocus ℂ q) := by
    intro x hx
    rw [map_mul]
    by_cases hall : ∀ j, x (some j) ≠ 0
    · set g' : G ι := (Multiplicative.ofAdd (x none), fun j ↦ Units.mk0 (x (some j)) (hall j)) with hg'
      have hpt : pt g' = x := by
        funext i
        cases i <;> simp [g']
      have hev : ∀ p : R ι, aeval x p = ev g' p := fun p ↦ by
        rw [ev, hpt, MvPolynomial.aeval_eq_eval]
      have h3 : g' ∈ V (q : Set (R ι)) := fun p hp ↦ by
        rw [← hev]
        exact hx p hp
      rw [hev f, hf g' h3, zero_mul]
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have : aeval x Y = 0 := by
        rw [hY, map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [aeval_X]; exact hj)
      rw [this, mul_zero]
  rw [IsPrime.vanishingIdeal_zeroLocus q] at h2
  exact (hq.mem_or_mem h2).resolve_right hYq

lemma mem_I_smul {g : G ι} {A : Set (G ι)} {f : R ι} : f ∈ I (g • A) ↔ tr g f ∈ I A := by
  rw [mem_I, mem_I]
  constructor
  · intro h a ha
    rw [ev_tr]
    exact h _ (Set.smul_mem_smul_set ha)
  · rintro h _ ⟨a, ha, rfl⟩
    have := h a ha
    rw [ev_tr] at this
    exact this

lemma I_smul (g : G ι) (A : Set (G ι)) : I (g • A) = (I A).comap (trEquiv g) := by
  ext f
  rw [mem_I_smul, Ideal.mem_comap, trEquiv_apply]

lemma height_I_smul (g : G ι) (A : Set (G ι)) : (I (g • A)).height = (I A).height := by
  rw [I_smul]
  exact RingEquiv.height_comap (trEquiv g) (I A)

lemma isPrime_I_smul (g : G ι) {A : Set (G ι)} (h : (I A).IsPrime) : (I (g • A)).IsPrime := by
  rw [I_smul]
  exact Ideal.comap_isPrime _ _

lemma height_le [Fintype ι] (g : G ι) : (I {g} : Ideal (R ι)).height ≤ (Fintype.card ι + 1 : ℕ) := by
  have h := Ideal.height_le_ringKrullDim_of_ne_top (I := (I {g} : Ideal (R ι)))
    (Ideal.IsPrime.ne_top inferInstance)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_isField (Field.toIsField ℂ), zero_add,
    Nat.card_eq_fintype_card, Fintype.card_option] at h
  exact_mod_cast h

lemma eq_of_le_of_height [Finite ι] {p q : Ideal (R ι)} (hp : p.IsPrime) (hq : q.IsPrime) (h : p ≤ q)
    (hh : q.height ≤ p.height) : p = q := by
  by_contra hne
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne h hne)
  have h2 : p.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
  have h3 : p.height + 1 ≤ p.height := h1.trans hh
  exact absurd h3 (not_le.mpr ((ENat.lt_add_one_iff h2).mpr le_rfl))

end Matveev.Zero
end

/- Matveev.ZeroStatement -/
section
open Finset

namespace Matveev

noncomputable def C192 (n ν : ℕ) : ℝ :=
  2 ^ ν * (2 * n / Real.pi) ^ ((ν : ℝ) / 2) * Real.Gamma ((ν : ℝ) / 2 + 1) * ν.factorial *
    Real.sqrt (n.choose ν)

noncomputable def expBox {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Option ι → ℕ) :
    Finset (Option ι → ℕ) :=
  Fintype.piFinset fun i ↦ range (L i + 1)

noncomputable def zeroVal {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℤ) (j₀ : ι)
    (ϑ : ι → ℂ) (L : Option ι → ℕ) (c : (Option ι → ℕ) → ℂ) (μ₀ : ℕ) (μ : ι → ℕ) (x : ℕ) : ℂ :=
  ∑ k ∈ expBox L, c k * ((k none).descFactorial μ₀ : ℂ) * (x : ℂ) ^ (k none - μ₀) *
    (∏ j ∈ univ.erase j₀, (((b j₀ * k (some j) - b j * k (some j₀) : ℤ)) : ℂ) ^ μ j) *
    ∏ j, ϑ j ^ (x * k (some j))

end Matveev
end
