import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.Topology.Algebra.Group.Units
import Conjectures.QuantumProblems.SicAllDimensions.P005
import Conjectures.QuantumProblems.SicAllDimensions.P052

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open IsDedekindDomain NumberField
namespace SIC
private theorem denseRange_normedExtensions {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (v : ι → AbsoluteValue K ℝ) (L : ι → Type*) [∀ i, NormedRing (L i)]
    [∀ i, Algebra K (L i)] (hnontrivial : ∀ i, (v i).IsNontrivial)
    (hpair : Pairwise fun i j ↦ ¬(v i).IsEquiv (v j))
    (hnorm : ∀ i x, ‖algebraMap K (L i) x‖ = v i x)
    (hdense : ∀ i, DenseRange (algebraMap K (L i))) :
    DenseRange (algebraMap K (∀ i, L i)) := by
  have hdense' (i : ι) : DenseRange (algebraMap (WithAbs (v i)) (L i)) := by
    refine DenseRange.of_comp (g := algebraMap K (WithAbs (v i))) ?_
    simpa [Function.comp_def, WithAbs.algebraMap_left_apply,
      WithAbs.algebraMap_right_apply] using hdense i
  have hcontinuous (i : ι) : Continuous (algebraMap (WithAbs (v i)) (L i)) := by
    apply Isometry.continuous
    apply (AddMonoidHomClass.isometry_iff_norm _).2
    intro x
    simpa only [WithAbs.algebraMap_left_apply, WithAbs.norm_eq_apply_ofAbs] using
      hnorm i x.ofAbs
  have h := (DenseRange.piMap hdense').comp
    (AbsoluteValue.denseRange_algebraMap_pi hnontrivial hpair)
    (Continuous.piMap hcontinuous)
  convert h using 1
  ext x i
  rfl
private theorem denseRange_unitsMap {G M : Type*} [GroupWithZero G] [MonoidWithZero M]
    [Nontrivial M] [TopologicalSpace M] (f : G →*₀ M) (hf : DenseRange f)
    (ho : IsOpenMap (Units.val : Mˣ → M)) : DenseRange (Units.map f.toMonoidHom) := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x, y, hy, hxy⟩ := hf.exists_mem_open (ho U hU) (hne.image Units.val)
  have hx : x ≠ 0 := by
    intro hx
    exact y.ne_zero (hxy.trans (by simp [hx]))
  exact ⟨y, hy, Units.mk0 x hx, Units.ext hxy.symm⟩
namespace FinitePlace
variable {K : Type*} [Field K] [NumberField K]
lemma adicAbv_isNontrivial (v : HeightOneSpectrum (𝓞 K)) :
    (HeightOneSpectrum.adicAbv K v).IsNontrivial := by
  have hne : ¬v.asIdeal ≤ (⊥ : Ideal (𝓞 K)) := by
    intro h
    exact v.ne_bot (le_antisymm h bot_le)
  obtain ⟨x, hx, hx0⟩ := SetLike.not_le_iff_exists.mp hne
  refine ⟨algebraMap (𝓞 K) K x, ?_, ?_⟩
  · exact (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).not.mpr (by simpa using hx0)
  · have hlt : HeightOneSpectrum.adicAbv K v (algebraMap (𝓞 K) K x) < 1 := by
      rw [← NumberField.FinitePlace.norm_embedding]
      exact (FinitePlace.norm_lt_one_iff_mem K v x).2 hx
    exact ne_of_lt hlt
lemma adicAbv_not_isEquiv {v₁ v₂ : HeightOneSpectrum (𝓞 K)} (h : v₁ ≠ v₂) :
    ¬(HeightOneSpectrum.adicAbv K v₁).IsEquiv (HeightOneSpectrum.adicAbv K v₂) := by
  have hne : ¬v₁.asIdeal ≤ v₂.asIdeal := by
    intro hle
    exact h (HeightOneSpectrum.ext (v₁.isMaximal.eq_of_le v₂.isMaximal.ne_top hle))
  obtain ⟨x, hx₁, hx₂⟩ := SetLike.not_le_iff_exists.mp hne
  have hlt : HeightOneSpectrum.adicAbv K v₁ (algebraMap (𝓞 K) K x) < 1 := by
    rw [← NumberField.FinitePlace.norm_embedding]
    exact (FinitePlace.norm_lt_one_iff_mem K v₁ x).2 hx₁
  have heq : HeightOneSpectrum.adicAbv K v₂ (algebraMap (𝓞 K) K x) = 1 := by
    rw [← NumberField.FinitePlace.norm_embedding]
    exact (FinitePlace.norm_eq_one_iff_notMem K v₂ x).2 hx₂
  exact fun hequiv => (heq ▸ (hequiv.lt_one_iff.mp hlt)).false
theorem denseRange_algebraMap_pi {ι : Type*} [Finite ι]
    (v : ι → HeightOneSpectrum (𝓞 K)) (hv : Function.Injective v) :
    DenseRange (algebraMap K (∀ i, (v i).adicCompletion K)) := by
  exact denseRange_normedExtensions (fun i => HeightOneSpectrum.adicAbv K (v i))
    (fun i => (v i).adicCompletion K) (fun i => adicAbv_isNontrivial (v i))
    (fun _ _ hij => adicAbv_not_isEquiv (hv.ne hij))
    (fun i x => NumberField.FinitePlace.norm_embedding (v i) x)
    (fun i => HeightOneSpectrum.denseRange_algebraMap (K := K) (v := v i))
end FinitePlace
private lemma finite_not_isEquiv_infinite {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (w : InfinitePlace K) :
    ¬(HeightOneSpectrum.adicAbv K v).IsEquiv w.1 := by
  intro h
  have hle := h.le_one_iff.mp
    (NumberField.HeightOneSpectrum.adicAbv_natCast_le_one K v 2)
  change w (2 : K) ≤ 1 at hle
  have hw : w (2 : K) = 2 := by simpa using w.map_natCast 2
  norm_num [hw] at hle
theorem denseRange_mixedCompletions {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    DenseRange (fun x : K =>
      ((fun v : InfinitePlace K => algebraMap K v.Completion x),
        fun v : S => algebraMap K (v.1.adicCompletion K) x)) := by
  let v : InfinitePlace K ⊕ S → AbsoluteValue K ℝ :=
    Sum.elim (fun w => w.1) (fun w => HeightOneSpectrum.adicAbv K w.1)
  let L : InfinitePlace K ⊕ S → Type _ :=
    Sum.elim (fun w => w.Completion) (fun w => w.1.adicCompletion K)
  let : ∀ i, NormedField (L i) := fun i => by cases i <;> dsimp [L] <;> infer_instance
  let : ∀ i, Algebra K (L i) := fun i => by cases i <;> dsimp [L] <;> infer_instance
  have hnontrivial (i) : (v i).IsNontrivial := by
    cases i with
    | inl w => exact w.isNontrivial
    | inr w => exact FinitePlace.adicAbv_isNontrivial w.1
  have hpair : Pairwise fun i j ↦ ¬(v i).IsEquiv (v j) := by
    rintro (w | w) (u | u) h
    · exact InfinitePlace.eq_iff_isEquiv.not.mp (fun hwu => h (congrArg Sum.inl hwu))
    · exact fun he => finite_not_isEquiv_infinite u.1 w he.symm
    · exact finite_not_isEquiv_infinite w.1 u
    · exact FinitePlace.adicAbv_not_isEquiv
        (fun hwu => h (congrArg Sum.inr (Subtype.ext hwu)))
  have hnorm (i) (x : K) : ‖algebraMap K (L i) x‖ = v i x := by
    cases i with
    | inl w => exact InfinitePlace.Completion.norm_coe w (WithAbs.toAbs w.1 x)
    | inr w => exact NumberField.FinitePlace.norm_embedding w.1 x
  have hdense (i) : DenseRange (algebraMap K (L i)) := by
    cases i with
    | inl w =>
      exact (InfinitePlace.Completion.denseRange_coe w).comp
        (WithAbs.equiv w.1).symm.surjective.denseRange
        (InfinitePlace.Completion.continuous_coe w)
    | inr w => exact HeightOneSpectrum.denseRange_algebraMap K w.1
  let e := Homeomorph.sumPiEquivProdPi (InfinitePlace K) S L
  exact e.surjective.denseRange.comp
    (denseRange_normedExtensions v L hnontrivial hpair hnorm hdense) e.continuous
theorem denseRange_mixedCompletionUnits {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    DenseRange (fun x : Kˣ =>
      ((fun v : InfinitePlace K => Units.map (algebraMap K v.Completion).toMonoidHom x),
        fun v : S => Units.map (algebraMap K (v.1.adicCompletion K)).toMonoidHom x)) := by
  let : Inhabited (InfinitePlace K) := Classical.inhabited_of_nonempty inferInstance
  let f := (RingHom.pi (fun v : InfinitePlace K => algebraMap K v.Completion)).prod
    (RingHom.pi (fun v : S => algebraMap K (v.1.adicCompletion K)))
  let e := Homeomorph.prodUnits.trans
    (Homeomorph.prodCongr
      (ContinuousMulEquiv.piUnits (M := fun v : InfinitePlace K => v.Completion)).toHomeomorph
      (ContinuousMulEquiv.piUnits (M := fun v : S => v.1.adicCompletion K)).toHomeomorph)
  exact e.surjective.denseRange.comp
    (denseRange_unitsMap f.toMonoidWithZeroHom (denseRange_mixedCompletions S)
      Units.isOpenEmbedding_val.isOpenMap) e.continuous
theorem exists_units_map_mem_of_isOpen {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {UI : ∀ w : NumberField.InfinitePlace K, Set w.Completionˣ}
    {UF : ∀ v : S, Set (v.1.adicCompletion K)ˣ}
    (hUI : ∀ w, IsOpen (UI w)) (hUF : ∀ v, IsOpen (UF v))
    (hneI : ∀ w, (UI w).Nonempty) (hneF : ∀ v, (UF v).Nonempty) :
    ∃ a : Kˣ, (∀ w, Units.map (algebraMap K w.Completion : K →* w.Completion) a ∈ UI w) ∧
      ∀ v : S, Units.map (algebraMap K (v.1.adicCompletion K) : K →* v.1.adicCompletion K) a ∈
        UF v := by
  have hopen : IsOpen (Set.univ.pi UI ×ˢ Set.univ.pi UF) :=
    (isOpen_set_pi Set.finite_univ (fun w _ ↦ hUI w)).prod
      (isOpen_set_pi Set.finite_univ (fun v _ ↦ hUF v))
  have hne : (Set.univ.pi UI ×ˢ Set.univ.pi UF).Nonempty := by
    have hi : (Set.univ.pi UI).Nonempty := Set.univ_pi_nonempty_iff.mpr hneI
    have hf : (Set.univ.pi UF).Nonempty := Set.univ_pi_nonempty_iff.mpr hneF
    exact hi.prod hf
  obtain ⟨a, ha⟩ := (denseRange_mixedCompletionUnits S).exists_mem_open hopen hne
  exact ⟨a, fun w ↦ ha.1 w (Set.mem_univ _), fun v ↦ ha.2 v (Set.mem_univ _)⟩
end SIC
end
end

section
noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField
namespace SIC
universe u
namespace IdeleGroup
variable {K : Type*} [Field K] [NumberField K]
def selectedComponents (S : Finset (HeightOneSpectrum (𝓞 K))) :
    NumberField.IdeleGroup (𝓞 K) K →*
      InfiniteLocalIdele K × (∀ v : S, (v.1.adicCompletion K)ˣ) :=
  (MonoidHom.pi (infiniteComponent K)).prod
    (MonoidHom.pi (fun v : S => finiteComponent K v.1))
@[simp]
theorem selectedComponents_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    selectedComponents S x =
      ((fun v => infiniteComponent K v x), fun v : S => finiteComponent K v.1 x) := rfl
private theorem continuous_selectedComponents (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Continuous (selectedComponents S) := by
  exact (componentsContinuousEquiv K).continuous.fst.prodMk
    (continuous_pi fun v : S => (RestrictedProduct.continuous_eval v.1).comp
      (componentsContinuousEquiv K).continuous.snd)
def selectedSection (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : InfiniteLocalIdele K × (∀ v : S, (v.1.adicCompletion K)ˣ)) :
    NumberField.IdeleGroup (𝓞 K) K := by
  classical
  exact (componentsContinuousEquiv K).symm
    (x.1, ∏ v : S, RestrictedProduct.mulSingle
      (fun w : HeightOneSpectrum (𝓞 K) =>
        FinitePlace.unitGroup w) v.1 (x.2 v))
private theorem continuous_selectedSection (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Continuous (selectedSection S) := by
  classical
  apply (componentsContinuousEquiv K).symm.continuous.comp
  apply continuous_fst.prodMk
  apply continuous_finsetProd
  intro v _
  exact (SIC.RestrictedProduct.continuous_mulSingle _ v.1).comp
    ((continuous_apply v).comp continuous_snd)
theorem selectedComponents_section (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.RightInverse (selectedSection S) (selectedComponents S) := by
  classical
  intro x
  change ((componentsContinuousEquiv K ((componentsContinuousEquiv K).symm _)).1,
    fun v : S => (componentsContinuousEquiv K ((componentsContinuousEquiv K).symm _)).2 v.1) = x
  rw [ContinuousMulEquiv.apply_symm_apply]
  apply Prod.ext
  · rfl
  · funext v
    change (RestrictedProduct.evalMonoidHom _ v.1)
      (∏ w : S, RestrictedProduct.mulSingle
        (fun q : HeightOneSpectrum (𝓞 K) =>
          FinitePlace.unitGroup q) w.1 (x.2 w)) = x.2 v
    rw [map_prod]
    simp only [RestrictedProduct.evalMonoidHom_apply]
    rw [Finset.prod_eq_single v]
    · exact RestrictedProduct.mulSingle_eq_same _ _ _
    · intro w _ hw
      exact RestrictedProduct.mulSingle_eq_of_ne _ _
        (fun h => hw (Subtype.ext h.symm))
    · simp
@[simp] theorem finiteComponent_selectedSection_of_notMem
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : InfiniteLocalIdele K × (∀ v : S, (v.1.adicCompletion K)ˣ))
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
    finiteComponent K v (selectedSection S x) = 1 := by
  classical
  change (componentsContinuousEquiv K ((componentsContinuousEquiv K).symm _)).2 v = 1
  rw [ContinuousMulEquiv.apply_symm_apply]
  change (RestrictedProduct.evalMonoidHom _ v)
    (∏ w : S, RestrictedProduct.mulSingle
      (fun q : HeightOneSpectrum (𝓞 K) =>
        FinitePlace.unitGroup q) w.1 (x.2 w)) = 1
  rw [map_prod]
  simp only [RestrictedProduct.evalMonoidHom_apply]
  apply Finset.prod_eq_one
  intro w _
  exact RestrictedProduct.mulSingle_eq_of_ne _ _
    (fun h => hv (h.symm ▸ w.2))
theorem isOpenQuotientMap_selectedComponents (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsOpenQuotientMap (selectedComponents S) := by
  apply MonoidHom.isOpenQuotientMap_of_isQuotientMap
  apply Topology.IsQuotientMap.of_comp (continuous_selectedSection S)
    (continuous_selectedComponents S)
  convert (Topology.IsQuotientMap.id : Topology.IsQuotientMap
    (id : (InfiniteLocalIdele K × (∀ v : S, (v.1.adicCompletion K)ˣ)) → _)) using 1
  funext x
  exact selectedComponents_section S x
def awaySubgroup (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (NumberField.IdeleGroup (𝓞 K) K) :=
  (selectedComponents S).ker
theorem mem_awaySubgroup (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    x ∈ awaySubgroup S ↔
      (∀ v, infiniteComponent K v x = 1) ∧ (∀ v ∈ S, finiteComponent K v x = 1) := by
  simp only [awaySubgroup, MonoidHom.mem_ker, selectedComponents_apply, Prod.ext_iff,
    funext_iff, Subtype.forall]
  rfl
@[simp]
theorem ker_selectedComponents (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (selectedComponents S).ker = awaySubgroup S := rfl
theorem dense_principal_sup_awaySubgroup (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Dense (↑(NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔ awaySubgroup S) :
      Set (NumberField.IdeleGroup (𝓞 K) K)) := by
  let f := selectedComponents S
  have hdense : Dense (↑((NumberField.IdeleGroup.principalSubgroup (𝓞 K) K).map f) :
      Set (InfiniteLocalIdele K × (∀ v : S, (v.1.adicCompletion K)ˣ))) := by
    rw [← MonoidHom.range_comp, MonoidHom.coe_range]
    exact denseRange_mixedCompletionUnits S
  have hpre := hdense.preimage (isOpenQuotientMap_selectedComponents S).isOpenMap
  rw [← Subgroup.coe_comap, Subgroup.comap_map_eq, ker_selectedComponents] at hpre
  exact hpre
end IdeleGroup
end SIC
end
end

section
noncomputable section
namespace SIC
open IsDedekindDomain NumberField
namespace FinitePlace
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [NumberField K] [NumberField L]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]
def localNorm : (w.adicCompletion L)ˣ →* (v.adicCompletion K)ˣ := by
  exact Units.map (Algebra.norm (v.adicCompletion K))
@[simp]
theorem localNorm_val (x : (w.adicCompletion L)ˣ) :
    ((localNorm v w x : (v.adicCompletion K)ˣ) : v.adicCompletion K) =
      Algebra.norm (v.adicCompletion K) (x : w.adicCompletion L) := by
  rfl
theorem continuous_localNorm : Continuous (localNorm v w) := by
  apply Continuous.units_map
  exact continuous_algebraNorm_of_continuousSMul
    (k := v.adicCompletion K) (E := w.adicCompletion L)
private theorem norm_algebraNorm_lt_one_of_norm_lt_one
    {x : w.adicCompletion L} (hx : ‖x‖ < 1) :
    ‖Algebra.norm (v.adicCompletion K) x‖ < 1 := by
  apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
  simpa only [Function.comp_def, map_pow, Algebra.norm_zero] using
    ((continuous_algebraNorm_of_continuousSMul
      (k := v.adicCompletion K) (E := w.adicCompletion L)).tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx)
private theorem norm_algebraNorm_le_one_of_norm_eq_one
    {x : w.adicCompletion L} (hx : ‖x‖ = 1) :
    ‖Algebra.norm (v.adicCompletion K) x‖ ≤ 1 := by
  let e := w.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) *
    w.asIdeal.inertiaDeg (NumberField.RingOfIntegers K)
  let d := Module.finrank (v.adicCompletion K) (w.adicCompletion L)
  have he : 0 < e :=
    mul_pos (w.asIdeal.ramificationIdx_pos _) (w.asIdeal.inertiaDeg_pos _)
  obtain ⟨c : v.adicCompletion K, hc0, hc1⟩ :=
    NormedField.exists_norm_lt (v.adicCompletion K) zero_lt_one
  have hsmall (n : ℕ) : ‖c • x ^ n‖ < 1 := by
    rw [Algebra.smul_def, norm_mul, norm_pow, hx, one_pow, mul_one]
    change ‖completionMap v w c‖ < 1
    rw [completionMap_norm]
    exact pow_lt_one₀ hc0.le hc1 he.ne'
  have hbound (n : ℕ) :
      ‖c‖ ^ d * ‖Algebra.norm (v.adicCompletion K) x‖ ^ n < 1 := by
    have h := norm_algebraNorm_lt_one_of_norm_lt_one v w (hsmall n)
    rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap, map_pow,
      norm_mul, norm_pow, norm_pow] at h
    exact h
  by_contra hle
  have hNx : 1 < ‖Algebra.norm (v.adicCompletion K) x‖ := lt_of_not_ge hle
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((‖c‖ ^ d)⁻¹) hNx
  have hcpow : 0 < ‖c‖ ^ d := pow_pos hc0 _
  have hone : 1 < ‖c‖ ^ d * ‖Algebra.norm (v.adicCompletion K) x‖ ^ n := by
    have hmul := mul_lt_mul_of_pos_left hn hcpow
    simpa [hcpow.ne'] using hmul
  exact (not_lt_of_ge hone.le) (hbound n)
theorem localNorm_mem_integral_units_iff {x : (w.adicCompletion L)ˣ} :
    localNorm v w x ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units ↔
      x ∈ (Submonoid.ofClass (w.adicCompletionIntegers L)).units := by
  constructor
  · intro hx
    have hnorm :
        ‖((localNorm v w x : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ = 1 :=
      Valued.toNormedField.norm_eq_one_iff.mpr
        (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp hx)
    rw [localNorm_val] at hnorm
    apply HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr
    apply Valued.toNormedField.norm_eq_one_iff.mp
    rcases lt_trichotomy ‖(x : w.adicCompletion L)‖ 1 with hlt | heq | hgt
    · exact ((norm_algebraNorm_lt_one_of_norm_lt_one v w hlt).ne hnorm).elim
    · exact heq
    · have hinv := norm_algebraNorm_lt_one_of_norm_lt_one v w
        (x := ((x⁻¹ : (w.adicCompletion L)ˣ) : w.adicCompletion L))
        (by simpa using inv_lt_one_of_one_lt₀ hgt)
      change ‖((localNorm v w x⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ < 1 at hinv
      rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, localNorm_val, hnorm, inv_one] at hinv
      exact (lt_irrefl _ hinv).elim
  · intro hx
    have hx' : ‖(x : w.adicCompletion L)‖ = 1 :=
      Valued.toNormedField.norm_eq_one_iff.mpr
        (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp hx)
    have hnorm :
        ‖((localNorm v w x : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ = 1 := by
      apply le_antisymm
      · simpa only [localNorm_val] using norm_algebraNorm_le_one_of_norm_eq_one v w hx'
      · have hinv := norm_algebraNorm_le_one_of_norm_eq_one v w
          (x := (x⁻¹ : (w.adicCompletion L)ˣ)) (by
            simp only [Units.val_inv_eq_inv_val, norm_inv, hx', inv_one])
        rw [← localNorm_val, map_inv, Units.val_inv_eq_inv_val, norm_inv] at hinv
        exact ((inv_le_one_iff₀).mp hinv).resolve_left
          (not_le_of_gt (norm_pos_iff.mpr (Units.ne_zero _)))
    exact HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr
      (Valued.toNormedField.norm_eq_one_iff.mp hnorm)
theorem localNorm_mem_integral_units
    {x : (w.adicCompletion L)ˣ}
    (hx : x ∈ (Submonoid.ofClass (w.adicCompletionIntegers L)).units) :
    localNorm v w x ∈
      (Submonoid.ofClass (v.adicCompletionIntegers K)).units :=
  (localNorm_mem_integral_units_iff v w).mpr hx
@[simp]
theorem localNorm_principal (x : (v.adicCompletion K)ˣ) :
    localNorm v w (Units.map (completionMap v w) x) =
      x ^ Module.finrank (v.adicCompletion K) (w.adicCompletion L) :=
  unitsMap_norm_algebraMap x
theorem pow_mem_range_localNorm {n : ℕ}
    (hd : Module.finrank (v.adicCompletion K) (w.adicCompletion L) ∣ n)
    (x : (v.adicCompletion K)ˣ) : x ^ n ∈ (localNorm v w).range :=
  pow_mem_range_unitsMap_norm hd x
theorem localNorm_surjective_of_finrank_eq_one
    (h : Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 1) :
    Function.Surjective (localNorm v w) :=
  unitsMap_norm_surjective_of_finrank_eq_one h
variable {M : Type*} [Field M] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  [NumberField M]
  (u : HeightOneSpectrum (𝓞 M)) [u.asIdeal.LiesOver w.asIdeal]
@[simp]
theorem localNorm_trans (x : (u.adicCompletion M)ˣ) :
    letI : u.asIdeal.LiesOver v.asIdeal :=
      Ideal.LiesOver.trans u.asIdeal w.asIdeal v.asIdeal
    localNorm v w (localNorm w u x) = localNorm v u x := by
  let _ : u.asIdeal.LiesOver v.asIdeal :=
    Ideal.LiesOver.trans u.asIdeal w.asIdeal v.asIdeal
  apply Units.ext
  change Algebra.norm (v.adicCompletion K)
      (Algebra.norm (w.adicCompletion L) (x : u.adicCompletion M)) =
    Algebra.norm (v.adicCompletion K) (x : u.adicCompletion M)
  exact Algebra.norm_norm
theorem finrank_mul_finrank :
    letI : u.asIdeal.LiesOver v.asIdeal :=
      Ideal.LiesOver.trans u.asIdeal w.asIdeal v.asIdeal
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) *
        Module.finrank (w.adicCompletion L) (u.adicCompletion M) =
      Module.finrank (v.adicCompletion K) (u.adicCompletion M) := by
  let _ : u.asIdeal.LiesOver v.asIdeal :=
    Ideal.LiesOver.trans u.asIdeal w.asIdeal v.asIdeal
  exact Module.finrank_mul_finrank _ _ _
end FinitePlace
namespace InfinitePlace
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped SIC.LiesOverCompat
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [NumberField K] [NumberField L]
  (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace L) [w.LiesOver v]
def localNorm : w.Completionˣ →* v.Completionˣ := by
  exact Units.map (Algebra.norm v.Completion)
omit [NumberField K] [NumberField L] in
@[simp]
theorem localNorm_val (x : w.Completionˣ) :
    ((localNorm v w x : v.Completionˣ) : v.Completion) =
      Algebra.norm v.Completion (x : w.Completion) := by
  rfl
omit [NumberField K] [NumberField L] in
theorem continuous_localNorm : Continuous (localNorm v w) := by
  apply Continuous.units_map
  exact continuous_algebraNorm_of_continuousSMul
    (k := v.Completion) (E := w.Completion)
omit [NumberField K] [NumberField L] in
@[simp]
theorem localNorm_principal (x : v.Completionˣ) :
    localNorm v w
        (Units.map (SIC.LiesOverCompat.completionMap (v := v) (w := w)) x) =
      x ^ Module.finrank v.Completion w.Completion :=
  unitsMap_norm_algebraMap x
omit [NumberField K] [NumberField L] in
theorem pow_mem_range_localNorm {n : ℕ} (hd : Module.finrank v.Completion w.Completion ∣ n)
    (x : v.Completionˣ) : x ^ n ∈ (localNorm v w).range :=
  pow_mem_range_unitsMap_norm hd x
omit [NumberField K] [NumberField L] in
theorem localNorm_surjective_of_finrank_eq_one (h : Module.finrank v.Completion w.Completion = 1) :
    Function.Surjective (localNorm v w) :=
  unitsMap_norm_surjective_of_finrank_eq_one h
variable {M : Type*} [Field M] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  [NumberField M] (u : NumberField.InfinitePlace M) [u.LiesOver w] [u.LiesOver v]
omit [NumberField K] [NumberField L] [NumberField M] in
@[simp]
theorem localNorm_trans (x : u.Completionˣ) :
    localNorm v w (localNorm w u x) = localNorm v u x := by
  apply Units.ext
  change Algebra.norm v.Completion
      (Algebra.norm w.Completion (x : u.Completion)) =
    Algebra.norm v.Completion (x : u.Completion)
  exact Algebra.norm_norm
end InfinitePlace
end SIC
end
end

section
namespace SIC
section CoprimeModulus
variable {R : Type*} [CommRing R] {m : Ideal R}
theorem isCoprime_top_left : IsCoprime (⊤ : Ideal R) m := by
  simpa only [← Ideal.one_eq_top] using (isCoprime_one_left : IsCoprime (1 : Ideal R) m)
theorem isCoprime_span_singleton_one : IsCoprime (Ideal.span {(1 : R)}) m := by
  rw [Ideal.span_singleton_one]
  exact isCoprime_top_left
lemma isCoprime_span_singleton_of_sub_mem {γ₀ γ : R}
    (hcop : IsCoprime (Ideal.span {γ₀}) m) (hγ : γ - γ₀ ∈ m) :
    IsCoprime (Ideal.span {γ}) m := by
  rw [Ideal.isCoprime_iff_exists] at hcop ⊢
  obtain ⟨x, hx, y, hy, hxy⟩ := hcop
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
  refine ⟨γ * c, Ideal.mem_span_singleton.mpr ⟨c, rfl⟩,
    y - c * (γ - γ₀), m.sub_mem hy (m.mul_mem_left c hγ), ?_⟩
  calc
    γ * c + (y - c * (γ - γ₀)) = γ₀ * c + y := by ring
    _ = 1 := hxy
lemma exists_mul_sub_one_mem_of_isCoprime_span_singleton {a : R}
    (hcop : IsCoprime (Ideal.span {a}) m) :
    ∃ c : R, a * c - 1 ∈ m := by
  rw [Ideal.isCoprime_iff_exists] at hcop
  obtain ⟨i, hi, j, hj, hij⟩ := hcop
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hi
  refine ⟨c, ?_⟩
  have heq : a * c - 1 = -j := by
    rw [← hij]
    ring
  rw [heq]
  exact m.neg_mem hj
end CoprimeModulus
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
open IsDedekindDomain
theorem finite_primes_containing {c : R} (hc : c ≠ 0) :
    {P : HeightOneSpectrum R | c ∈ P.asIdeal}.Finite := by
  have hspan : Ideal.span {c} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hc
  convert Ideal.finite_factors hspan using 1
  ext P
  simp only [Set.mem_ofPred_eq, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
theorem exists_mem_span_singleton_eq_mul_isCoprime {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    ∃ y ∈ I, y ≠ 0 ∧ ∃ C : Ideal R, C ≠ ⊥ ∧ Ideal.span {y} = I * C ∧ IsCoprime C J := by
  by_cases hJtop : J = ⊤
  · subst J
    obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨C, hC⟩ := Ideal.dvd_span_singleton.mpr hyI
    have hC0 : C ≠ ⊥ := by
      intro hC0
      exact hy0 (Ideal.span_singleton_eq_bot.mp (by simpa [hC0] using hC))
    exact ⟨y, hyI, hy0, C, hC0, hC, Ideal.isCoprime_iff_sup_eq.mpr (by simp)⟩
  have hIJ : I * J ≤ I := Ideal.mul_le_left
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_sup_span_eq hIJ (mul_ne_zero hI hJ)
  have hyI : y ∈ I := (Ideal.span_singleton_le_iff_mem I).mp (le_sup_right.trans_eq hy)
  obtain ⟨C, hC⟩ := Ideal.dvd_span_singleton.mpr hyI
  have hy0 : y ≠ 0 := by
    intro hy0
    have : I * J = I := by simpa [hy0] using hy
    exact hJtop (mul_left_cancel₀ hI (by simpa using this))
  have hC0 : C ≠ ⊥ := by
    intro hC0
    exact hy0 (Ideal.span_singleton_eq_bot.mp (by simpa [hC0] using hC))
  refine ⟨y, hyI, hy0, C, hC0, hC, Ideal.isCoprime_iff_sup_eq.mpr ?_⟩
  apply mul_left_cancel₀ hI
  calc
    I * (C ⊔ J) = I * C ⊔ I * J := Ideal.mul_sup I C J
    _ = Ideal.span {y} ⊔ I * J := by rw [← hC]
    _ = I := by rw [sup_comm, hy]
    _ = I * ⊤ := (Ideal.mul_top I).symm
theorem exists_isCoprime_generators_mul_eq_of_class_eq {I J M : Ideal R}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hIM : IsCoprime I M) (hJM : IsCoprime J M)
    (hclass :
      ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ =
        ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩) :
    ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧
      IsCoprime (Ideal.span {a}) M ∧ IsCoprime (Ideal.span {b}) M ∧
        Ideal.span {a} * I = Ideal.span {b} * J := by
  by_cases hM : M = ⊥
  · subst M
    have hItop : I = ⊤ := by
      simpa using Ideal.isCoprime_iff_sup_eq.mp hIM
    have hJtop : J = ⊤ := by
      simpa using Ideal.isCoprime_iff_sup_eq.mp hJM
    subst I
    subst J
    exact ⟨1, 1, one_ne_zero, one_ne_zero,
      by simpa only [Ideal.span_singleton_one] using hIM,
      by simpa only [Ideal.span_singleton_one] using hJM, by simp⟩
  obtain ⟨y, _, hy0, C, hC0, hy, hCM⟩ :=
    exists_mem_span_singleton_eq_mul_isCoprime hI hM
  have hIC0 : I * C ≠ ⊥ := mul_ne_zero hI hC0
  have hJC0 : J * C ≠ ⊥ := mul_ne_zero hJ hC0
  have hmulclass :
      ClassGroup.mk0 ⟨I * C, mem_nonZeroDivisors_of_ne_zero hIC0⟩ =
        ClassGroup.mk0 ⟨J * C, mem_nonZeroDivisors_of_ne_zero hJC0⟩ := by
    change
      ClassGroup.mk0 (⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ *
        ⟨C, mem_nonZeroDivisors_of_ne_zero hC0⟩) =
      ClassGroup.mk0 (⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩ *
        ⟨C, mem_nonZeroDivisors_of_ne_zero hC0⟩)
    rw [map_mul, map_mul, hclass]
  have hJCPrincipal : (J * C).IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_of_ne_zero hJC0)).mp
    rw [← hmulclass]
    apply (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_of_ne_zero hIC0)).mpr
    rw [← hy]
    infer_instance
  obtain ⟨a, ha⟩ := @Submodule.IsPrincipal.principal _ _ _ _ _ _ hJCPrincipal
  have ha' : Ideal.span {a} = J * C := ha.symm
  have ha0 : a ≠ 0 := by
    intro ha0
    exact hJC0 (ha'.symm.trans (Ideal.span_singleton_eq_bot.mpr ha0))
  refine ⟨a, y, ha0, hy0, ?_, ?_, ?_⟩
  · rw [ha']
    exact hJM.mul_left hCM
  · rw [hy]
    exact hIM.mul_left hCM
  · rw [ha', hy]
    ac_rfl
theorem induction_on_prime_coprime {R : Type*} [CommRing R] [IsDedekindDomain R]
    (m : Ideal R) (P : Ideal R → Prop) (hunit : P ⊤)
    (hprime : ∀ (J Q : Ideal R), Q ≠ ⊥ → Q.IsPrime → IsCoprime Q m →
      J ≠ ⊥ → IsCoprime J m → P J → P (Q * J))
    (I : Ideal R) (hI0 : I ≠ ⊥) (hIm : IsCoprime I m) : P I := by
  let P' : Ideal R → Prop := fun J => J ≠ ⊥ → IsCoprime J m → P J
  suffices h : P' I from h hI0 hIm
  refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
  · intro hzero _
    exact (hzero rfl).elim
  · intro J hJ hJ0 _
    obtain rfl := Ideal.isUnit_iff.mp hJ
    exact hunit
  · intro J Q hJ0 hQ ih _hQJ0 hQJcop
    exact hprime J Q hQ.ne_zero (Ideal.isPrime_of_prime hQ)
      hQJcop.of_mul_left_left
      hJ0 hQJcop.of_mul_left_right (ih hJ0 hQJcop.of_mul_left_right)
open NumberField
variable {K : Type*} [Field K] [NumberField K]
open IsDedekindDomain
theorem absNorm_coprime_iff_natCast_notMem
    (v : HeightOneSpectrum (𝓞 K)) {n : ℕ} :
    (Ideal.absNorm v.asIdeal).Coprime n ↔ (n : 𝓞 K) ∉ v.asIdeal := by
  constructor
  · intro hcop hn
    exact Ideal.IsPrime.notMem_of_isCoprime_of_mem (Nat.Coprime.cast hcop)
      (Ideal.absNorm_mem v.asIdeal) hn
  · intro hn
    have : v.asIdeal.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot v.asIdeal v.ne_bot
    obtain ⟨p, k, _, hpv, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    rw [hnorm]
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hpn
    apply hn
    obtain ⟨q, rfl⟩ := hpn
    simpa only [Nat.cast_mul] using v.asIdeal.mul_mem_right (q : 𝓞 K) hpv
theorem isCoprime_span_singleton_of_notMem {R : Type*} [CommRing R]
    (P : Ideal R) [P.IsMaximal] {c : R} (hc : c ∉ P) :
    IsCoprime P (Ideal.span {c}) := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra hne
  have hmax : P.IsMaximal := inferInstance
  have heq : P = P ⊔ Ideal.span {c} := hmax.eq_of_le hne le_sup_left
  exact hc ((Ideal.span_singleton_le_iff_mem _).mp (by rw [heq]; exact le_sup_right))
private theorem denominatorIdeal_properties (a : K) :
    let D : Ideal (𝓞 K) := (1 : Submodule (𝓞 K) K).comap
      (LinearMap.toSpanSingleton (𝓞 K) K a)
    D ≠ ⊥ ∧ ∀ v : HeightOneSpectrum (𝓞 K),
      v.valuation K a ≤ 1 → ¬ D ≤ v.asIdeal := by
  let D : Ideal (𝓞 K) := (1 : Submodule (𝓞 K) K).comap
    (LinearMap.toSpanSingleton (𝓞 K) K a)
  have hD0 : D ≠ ⊥ := by
    obtain ⟨α, β, hβ0, hab⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
    have hβ0' : β ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hβ0
    have hβK : (β : K) ≠ 0 := (map_ne_zero_iff _
      (IsFractionRing.injective (𝓞 K) K)).mpr hβ0'
    have hβD : β ∈ D := by
      simp only [D, Submodule.mem_comap, LinearMap.toSpanSingleton_apply,
        Algebra.smul_def, Submodule.mem_one]
      refine ⟨α, ?_⟩
      rw [mul_comm, ← hab]
      exact (div_mul_cancel₀ (α : K) hβK).symm
    intro hDbot
    have : β = 0 := by
      simpa only [hDbot, Ideal.mem_bot] using hβD
    exact hβ0' this
  have hDlocal (v : HeightOneSpectrum (𝓞 K))
      (hv : v.valuation K (a : K) ≤ 1) : ¬ D ≤ v.asIdeal := by
    obtain ⟨α, β, hab⟩ := v.exists_primeCompl_mul_eq_of_integer (a : K) hv
    have hβD : (β : 𝓞 K) ∈ D := by
      simp only [D, Submodule.mem_comap, LinearMap.toSpanSingleton_apply,
        Algebra.smul_def, Submodule.mem_one]
      exact ⟨α, by simpa only [mul_comm] using hab.symm⟩
    intro hDle
    exact β.property (hDle hβD)
  exact ⟨hD0, hDlocal⟩
theorem exists_integral_ratio_coprime_modulus (m : Ideal (𝓞 K)) (hm0 : m ≠ ⊥)
    (a : Kˣ) (ha : ∀ v : HeightOneSpectrum (𝓞 K),
      m ≤ v.asIdeal → v.valuation K (a : K) ≤ 1) :
    ∃ α β : 𝓞 K, β ≠ 0 ∧ (a : K) * (β : K) = (α : K) ∧
      IsCoprime (Ideal.span {β}) m := by
  let D : Ideal (𝓞 K) := (1 : Submodule (𝓞 K) K).comap
    (LinearMap.toSpanSingleton (𝓞 K) K (a : K))
  obtain ⟨hD0, hDlocal⟩ := denominatorIdeal_properties (a : K)
  have hDcop : IsCoprime D m := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    by_contra htop
    obtain ⟨P, hPmax, hP⟩ := Ideal.exists_le_maximal (D ⊔ m) htop
    have hP0 : P ≠ ⊥ := by
      intro h
      exact hm0 (le_bot_iff.mp ((le_sup_right : m ≤ D ⊔ m).trans (hP.trans_eq h)))
    let v : HeightOneSpectrum (𝓞 K) := ⟨P, hPmax.isPrime, hP0⟩
    have hv : m ≤ v.asIdeal := (le_sup_right : m ≤ D ⊔ m).trans hP
    exact hDlocal v (ha v hv) (le_sup_left.trans hP)
  obtain ⟨β, hβD, hβ0, C, _, hspan, hCcop⟩ :=
    exists_mem_span_singleton_eq_mul_isCoprime hD0 hm0
  have hbInt : (LinearMap.toSpanSingleton (𝓞 K) K (a : K)) β ∈
      (1 : Submodule (𝓞 K) K) := hβD
  obtain ⟨α, hα⟩ := Submodule.mem_one.mp hbInt
  refine ⟨α, β, hβ0, ?_, ?_⟩
  · simpa only [LinearMap.toSpanSingleton_apply, Algebra.smul_def, mul_comm] using hα.symm
  rw [hspan]
  exact hDcop.mul_left hCcop
end SIC
end

section
noncomputable section
open IsDedekindDomain NumberField
namespace SIC
namespace FinitePlace
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [NumberField K] [NumberField L]
abbrev PrimeAbove (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :=
  v.asIdeal.primesOver (NumberField.RingOfIntegers L)
def PrimeAbove.place (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (w : PrimeAbove (L := L) v) :
    HeightOneSpectrum (NumberField.RingOfIntegers L) where
  asIdeal := w.1
  isPrime := w.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver v.ne_bot w.2
instance PrimeAbove.place_liesOver
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (w : PrimeAbove (L := L) v) :
    (PrimeAbove.place v w).asIdeal.LiesOver v.asIdeal :=
  w.2.2
omit [NumberField K] [NumberField L] in
theorem PrimeAbove.place_injective (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Function.Injective (PrimeAbove.place (L := L) v) := by
  intro w₁ w₂ h
  apply Subtype.ext
  exact congrArg HeightOneSpectrum.asIdeal h
def PrimeAbove.mk (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (w : HeightOneSpectrum (NumberField.RingOfIntegers L)) [w.asIdeal.LiesOver v.asIdeal] :
    PrimeAbove (L := L) v :=
  ⟨w.asIdeal, w.isPrime, inferInstance⟩
omit [NumberField K] [NumberField L] in
@[simp]
theorem PrimeAbove.place_mk (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (w : HeightOneSpectrum (NumberField.RingOfIntegers L)) [w.asIdeal.LiesOver v.asIdeal] :
    PrimeAbove.place v (PrimeAbove.mk v w) = w :=
  rfl
def below (w : HeightOneSpectrum (NumberField.RingOfIntegers L)) :
    HeightOneSpectrum (NumberField.RingOfIntegers K) :=
  w.under (NumberField.RingOfIntegers K)
omit [NumberField K] in
theorem finite_below_primes_containing {c : 𝓞 L} (hc : c ≠ 0) :
    (Set.image (below (K := K)) {w : HeightOneSpectrum (𝓞 L) | c ∈ w.asIdeal}).Finite :=
  (finite_primes_containing hc).image (below (K := K))
omit [NumberField K] in
@[simp] theorem below_self (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    below (K := K) v = v := by
  apply HeightOneSpectrum.ext
  change v.asIdeal.comap (algebraMap (𝓞 K) (𝓞 K)) = v.asIdeal
  rw [Algebra.algebraMap_self, Ideal.comap_id]
instance liesOver_below (w : HeightOneSpectrum (NumberField.RingOfIntegers L)) :
    w.asIdeal.LiesOver (below (K := K) w).asIdeal :=
  ⟨rfl⟩
theorem absNorm_below_eq_of_prime (w : HeightOneSpectrum (𝓞 L))
    (hw : (Ideal.absNorm w.asIdeal).Prime) :
    Ideal.absNorm (below (K := K) w).asIdeal = Ideal.absNorm w.asIdeal := by
  have hnorm := Ideal.absNorm_pow_inertiaDeg (below (K := K) w).asIdeal w.asIdeal
  have hf : w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    apply Nat.Prime.eq_one_of_pow
    rw [hnorm]
    exact hw
  simpa only [hf, pow_one] using hnorm
omit [NumberField K] [NumberField L] in
theorem below_eq_of_liesOver (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (w : HeightOneSpectrum (NumberField.RingOfIntegers L)) [w.asIdeal.LiesOver v.asIdeal] :
    below (K := K) w = v := by
  apply HeightOneSpectrum.ext
  exact (Ideal.LiesOver.over (P := w.asIdeal) (p := v.asIdeal)).symm
omit [NumberField K] [NumberField L] in
@[simp]
theorem PrimeAbove.below_place
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (w : PrimeAbove (L := L) v) :
    below (K := K) (L := L) (PrimeAbove.place v w) = v := by
  exact below_eq_of_liesOver v (PrimeAbove.place v w)
def PrimeAbove.equivFiber (v : HeightOneSpectrum (𝓞 K)) :
    PrimeAbove (L := L) v ≃
      {w : HeightOneSpectrum (𝓞 L) | below (K := K) w = v} where
  toFun w := ⟨PrimeAbove.place v w, PrimeAbove.below_place v w⟩
  invFun w := by
    haveI : w.1.asIdeal.LiesOver v.asIdeal :=
      ⟨(congrArg HeightOneSpectrum.asIdeal w.2).symm⟩
    exact PrimeAbove.mk v w.1
  left_inv w := by
    apply Subtype.ext
    rfl
  right_inv w := by
    apply Subtype.ext
    rfl
theorem tendsto_below_cofinite :
    Filter.Tendsto (below (K := K) (L := L)) Filter.cofinite Filter.cofinite := by
  apply Filter.Tendsto.cofinite_of_finite_preimage_singleton
  intro v
  let f : ((below (K := K) (L := L)) ⁻¹' {v}) → PrimeAbove (L := L) v :=
    (PrimeAbove.equivFiber (L := L) v).symm
  exact Finite.of_injective f (PrimeAbove.equivFiber (L := L) v).symm.injective
def placesAbove (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset (HeightOneSpectrum (𝓞 L)) := by
  classical
  letI : Filter.TendstoCofinite (below (K := K) (L := L)) :=
    ⟨tendsto_below_cofinite⟩
  exact (Filter.TendstoCofinite.finite_preimage
    (below (K := K) (L := L)) S.finite_toSet).toFinset
@[simp]
theorem mem_placesAbove (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : HeightOneSpectrum (𝓞 L)) :
    w ∈ placesAbove (L := L) S ↔ below (K := K) w ∈ S := by
  classical
  simp [placesAbove]
@[simp] theorem placesAbove_self (S : Finset (HeightOneSpectrum (𝓞 K))) :
    placesAbove (L := K) S = S := by
  ext v
  simp
theorem finite_ramified :
    {w : HeightOneSpectrum (NumberField.RingOfIntegers L) |
      w.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) ≠ 1}.Finite := by
  apply (Ideal.finite_factors
    (differentIdeal_ne_bot : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥)).subset
  intro w hw
  by_contra hd
  have hu : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    (not_dvd_differentIdeal_iff).mp hd
  exact hw (@Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
    (𝓞 K) (𝓞 L) _ _ _ w.asIdeal w.isPrime hu _)
variable (K L) in
noncomputable def ramifiedSet : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K)) := by
  classical
  exact ((finite_ramified (K := K) (L := L)).image (below (K := K) (L := L))).toFinset
theorem mem_ramifiedSet {v : HeightOneSpectrum (NumberField.RingOfIntegers K)} :
    v ∈ ramifiedSet K L ↔ ∃ w : HeightOneSpectrum (NumberField.RingOfIntegers L),
      below (K := K) w = v ∧ w.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) ≠ 1 := by
  classical
  simp only [ramifiedSet, Set.Finite.mem_toFinset, Set.mem_image, Set.mem_ofPred_eq]
  exact exists_congr fun _ ↦ and_comm
theorem ramificationIdx_eq_one_of_notMem_ramifiedSet
    (w : HeightOneSpectrum (NumberField.RingOfIntegers L))
    (hw : below (K := K) w ∉ ramifiedSet K L) :
    w.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) = 1 := by
  by_contra h
  exact hw (mem_ramifiedSet.mpr ⟨w, rfl, h⟩)
theorem ramifiedSet_subset_iff (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ramifiedSet K L ⊆ S ↔
      ∀ w : HeightOneSpectrum (𝓞 L), below (K := K) w ∉ S →
        w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  constructor
  · intro hS w hw
    exact ramificationIdx_eq_one_of_notMem_ramifiedSet w (fun h ↦ hw (hS h))
  · intro hS v hv
    obtain ⟨w, rfl, hram⟩ := mem_ramifiedSet.mp hv
    by_contra hw
    exact hram (hS w hw)
theorem ramificationIdx_eq_one_of_ramifiedSet_subset
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : ramifiedSet K L ⊆ S)
    (w : HeightOneSpectrum (𝓞 L)) (hw : below (K := K) w ∉ S) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 :=
  (ramifiedSet_subset_iff S).mp hS w hw
section Tower
variable {M : Type*} [Field M] [NumberField M] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M]
omit [NumberField K] [NumberField L] [NumberField M] in
theorem below_below (u : HeightOneSpectrum (NumberField.RingOfIntegers M)) :
    below (K := K) (below (K := L) u) = below (K := K) u := by
  apply HeightOneSpectrum.ext
  exact Ideal.under_under u.asIdeal
omit [NumberField K] [NumberField L] [NumberField M] in
theorem liesOver_below_of_liesOver
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (u : HeightOneSpectrum (NumberField.RingOfIntegers M))
    [u.asIdeal.LiesOver v.asIdeal] :
    (below (K := L) u).asIdeal.LiesOver v.asIdeal :=
  Ideal.under_liesOver_of_liesOver (𝓞 L) u.asIdeal v.asIdeal
def PrimeAbove.sigmaEquiv (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (Σ w : PrimeAbove (L := L) v,
        PrimeAbove (K := L) (L := M) (PrimeAbove.place v w)) ≃
      PrimeAbove (L := M) v where
  toFun p := ⟨p.2.1, p.2.2.1, by
    let _ : p.2.1.LiesOver p.1.1 := p.2.2.2
    let _ : p.1.1.LiesOver v.asIdeal := p.1.2.2
    exact Ideal.LiesOver.trans p.2.1 p.1.1 v.asIdeal⟩
  invFun u := ⟨⟨u.1.under (NumberField.RingOfIntegers L), by
      let _ : u.1.IsPrime := u.2.1
      refine ⟨Ideal.IsPrime.under _ u.1, ?_⟩
      constructor
      rw [Ideal.under_under]
      exact u.2.2.over⟩,
    ⟨u.1, u.2.1, by
      exact ⟨rfl⟩⟩⟩
  left_inv p := by
    apply Sigma.subtype_ext
    · apply Subtype.ext
      exact p.2.2.2.over.symm
    · rfl
  right_inv u := by
    apply Subtype.ext
    rfl
theorem ramificationIdx_above_eq_one_of_notMem
    (S : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (hS : ramifiedSet K M ⊆ S)
    (u : HeightOneSpectrum (NumberField.RingOfIntegers M))
    (hu : below (K := L) u ∉ placesAbove (K := K) (L := L) S) :
    u.asIdeal.ramificationIdx (NumberField.RingOfIntegers L) = 1 := by
  have hout : below (K := K) u ∉ S := by
    simpa only [mem_placesAbove, below_below] using hu
  exact Nat.eq_one_of_dvd_one
    ((ramificationIdx_eq_one_of_ramifiedSet_subset hS u hout) ▸
    Ideal.ramificationIdx_above_dvd (below (K := L) u).asIdeal u.asIdeal)
theorem ramificationIdx_below_eq_one_of_notMem
    (S : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (hS : ramifiedSet K M ⊆ S)
    (w : HeightOneSpectrum (NumberField.RingOfIntegers L)) (hw : below (K := K) w ∉ S) :
    w.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) = 1 := by
  let u := PrimeAbove.place (L := M) w (Classical.arbitrary _)
  have hu : below (K := L) u = w := PrimeAbove.below_place w (Classical.arbitrary _)
  have hout : below (K := K) u ∉ S := by
    rwa [← below_below (K := K) (L := L) u, hu]
  exact Nat.eq_one_of_dvd_one
    ((ramificationIdx_eq_one_of_ramifiedSet_subset hS u hout) ▸
      Ideal.ramificationIdx_below_dvd w.asIdeal u.asIdeal)
variable (K L M) in
theorem ramifiedSet_subset_ramifiedSet : ramifiedSet K L ⊆ ramifiedSet K M := by
  intro v hv
  obtain ⟨w, hw, hram⟩ := mem_ramifiedSet.mp hv
  by_contra hn
  apply hram
  apply ramificationIdx_below_eq_one_of_notMem (ramifiedSet K M) (subset_rfl) w
  exact hw ▸ hn
theorem ramificationIdx_above_eq_one (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ramifiedSet K M ⊆ S) :
    ramifiedSet L M ⊆ placesAbove (K := K) (L := L) S := by
  apply (ramifiedSet_subset_iff _).mpr
  exact ramificationIdx_above_eq_one_of_notMem S hS
theorem ramificationIdx_below_eq_one (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ramifiedSet K M ⊆ S) : ramifiedSet K L ⊆ S := by
  exact (ramifiedSet_subset_ramifiedSet K L M).trans hS
end Tower
end FinitePlace
namespace InfinitePlace
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [NumberField K] [NumberField L]
abbrev PlaceAbove (v : NumberField.InfinitePlace K) :=
  ↥(v.placesOver L)
instance PlaceAbove.liesOver (v : NumberField.InfinitePlace K)
    (w : PlaceAbove (L := L) v) : w.1.LiesOver v := by
  exact w.2
noncomputable instance PlaceAbove.fintype (v : NumberField.InfinitePlace K) :
    Fintype (PlaceAbove (L := L) v) := by
  classical
  exact Subtype.fintype _
instance PlaceAbove.nonempty (v : NumberField.InfinitePlace K) :
    Nonempty (PlaceAbove (L := L) v) := by
  obtain ⟨w, hw⟩ := NumberField.InfinitePlace.comap_surjective (K := L) v
  exact ⟨⟨w, by
    rw [← hw]
    constructor
    ext x
    rfl⟩⟩
def below (w : NumberField.InfinitePlace L) : NumberField.InfinitePlace K :=
  w.comap (algebraMap K L)
omit [NumberField K] [NumberField L] in
instance liesOver_below (w : NumberField.InfinitePlace L) :
    w.LiesOver (below (K := K) w) := by
  constructor
  ext x
  rfl
omit [NumberField K] [NumberField L] in
theorem below_eq_of_liesOver (v : NumberField.InfinitePlace K)
    (w : NumberField.InfinitePlace L) [w.LiesOver v] :
    below (K := K) w = v := by
  exact NumberField.InfinitePlace.LiesOver.comap_eq w v
section Tower
variable {M : Type*} [Field M] [NumberField M] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M]
omit [NumberField K] [NumberField L] [NumberField M] in
theorem below_below (u : NumberField.InfinitePlace M) :
    below (K := K) (below (K := L) u) = below (K := K) u := by
  change (u.comap (algebraMap L M)).comap (algebraMap K L) =
    u.comap (algebraMap K M)
  rw [← NumberField.InfinitePlace.comap_comp, ← IsScalarTower.algebraMap_eq]
omit [NumberField K] [NumberField L] [NumberField M] in
theorem liesOver_below_of_liesOver (v : NumberField.InfinitePlace K)
    (u : NumberField.InfinitePlace M) [u.LiesOver v] :
    (below (K := L) u).LiesOver v := by
  rw [← below_eq_of_liesOver v u, ← below_below (K := K) (L := L) u]
  infer_instance
omit [NumberField K] [NumberField L] [NumberField M] in
theorem liesOver_trans (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace L)
    (u : NumberField.InfinitePlace M) [w.LiesOver v] [u.LiesOver w] : u.LiesOver v := by
  have h : below (K := K) u = v := by
    calc
      below (K := K) u = below (K := K) (below (K := L) u) :=
        (below_below u).symm
      _ = v := by rw [below_eq_of_liesOver w u, below_eq_of_liesOver v w]
  rw [← h]
  infer_instance
def PlaceAbove.sigmaEquiv (v : NumberField.InfinitePlace K) :
    (Σ w : PlaceAbove (L := L) v, PlaceAbove (K := L) (L := M) w.1) ≃
      PlaceAbove (L := M) v where
  toFun p := ⟨p.2.1, liesOver_trans v p.1.1 p.2.1⟩
  invFun u := ⟨⟨below (K := L) u.1, by
      let _ : u.1.LiesOver v := u.2
      have h : below (K := K) (below (K := L) u.1) = v := by
        calc
          below (K := K) (below (K := L) u.1) = below (K := K) u.1 :=
            below_below u.1
          _ = v := below_eq_of_liesOver v u.1
      exact ⟨congrArg Subtype.val h⟩⟩,
    ⟨u.1, liesOver_below u.1⟩⟩
  left_inv p := by
    apply Sigma.subtype_ext
    · apply Subtype.ext
      exact below_eq_of_liesOver p.1.1 p.2.1
    · rfl
  right_inv u := by
    apply Subtype.ext
    rfl
end Tower
end InfinitePlace
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct SIC.FinitePlace
namespace SIC
namespace FinitePlace
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
  (v : HeightOneSpectrum (𝓞 K))
def baseChangeAlgHom :
    v.adicCompletion K ⊗[K] L →ₐ[v.adicCompletion K]
      ∀ w : PrimeAbove (L := L) v, (PrimeAbove.place v w).adicCompletion L :=
  baseChangePi fun w ↦ IsScalarTower.toAlgHom K L ((PrimeAbove.place v w).adicCompletion L)
@[simp]
theorem baseChangeAlgHom_tmul (a : v.adicCompletion K) (x : L) (w : PrimeAbove (L := L) v) :
    baseChangeAlgHom v (a ⊗ₜ x) w =
      algebraMap (v.adicCompletion K) ((PrimeAbove.place v w).adicCompletion L) a *
        algebraMap L ((PrimeAbove.place v w).adicCompletion L) x := by
  exact baseChangePi_tmul _ a x w
theorem baseChangeAlgHom_surjective : Function.Surjective (baseChangeAlgHom (L := L) v) := by
  apply surjective_of_denseRange_tmul (baseChangeAlgHom (L := L) v).toLinearMap
  convert denseRange_algebraMap_pi (PrimeAbove.place (L := L) v)
    (PrimeAbove.place_injective v) using 1
  ext x w
  simp
private theorem mem_pow_of_norm {L : Type*} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (y : 𝓞 L) (n : ℕ)
    (h : ‖NumberField.FinitePlace.embedding w (algebraMap (𝓞 L) L y)‖ ≤
      (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w)
        (WithZero.exp (-(n : ℤ))) : ℝ)) : y ∈ w.asIdeal ^ n := by
  rw [NumberField.FinitePlace.norm_embedding_int] at h
  apply (w.intValuation_le_pow_iff_mem y n).mp
  apply (WithZeroMulInt.toNNReal_strictMono
    (HeightOneSpectrum.one_lt_absNorm_nnreal w)).le_iff_le.mp
  exact_mod_cast h
private theorem mem_map_of_norm (v : HeightOneSpectrum (𝓞 K)) (y : 𝓞 L)
    (h : ∀ w : SIC.FinitePlace.PrimeAbove (L := L) v,
      ‖NumberField.FinitePlace.embedding (SIC.FinitePlace.PrimeAbove.place v w)
        (algebraMap (𝓞 L) L y)‖ ≤
      (WithZeroMulInt.toNNReal
        (HeightOneSpectrum.absNorm_ne_zero (SIC.FinitePlace.PrimeAbove.place v w))
        (WithZero.exp (-(w.1.ramificationIdx (𝓞 K) : ℤ))) : ℝ)) :
    y ∈ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal := by
  have hfactor : Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal =
      ∏ w : SIC.FinitePlace.PrimeAbove (L := L) v,
        w.1 ^ w.1.ramificationIdx (𝓞 K) := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow v.ne_bot]
    exact (Finset.prod_set_coe (v.asIdeal.primesOver (𝓞 L))).symm
  rw [hfactor]
  have hprod := IsDedekindDomain.HeightOneSpectrum.inf_pow_eq_prod
    (s := Finset.univ)
    (f := SIC.FinitePlace.PrimeAbove.place (L := L) v)
    (e := fun w : SIC.FinitePlace.PrimeAbove (L := L) v => w.1.ramificationIdx (𝓞 K))
    (by intro i hi j hj hij; exact (SIC.FinitePlace.PrimeAbove.place_injective v).ne hij)
  change (Finset.univ.inf fun i : SIC.FinitePlace.PrimeAbove (L := L) v =>
    i.1 ^ i.1.ramificationIdx (𝓞 K)) =
    ∏ i : SIC.FinitePlace.PrimeAbove (L := L) v,
      i.1 ^ i.1.ramificationIdx (𝓞 K) at hprod
  rw [← hprod]
  simp only [Finset.inf_eq_iInf, Finset.mem_univ, iInf_true]
  rw [Submodule.mem_iInf]
  intro w
  exact mem_pow_of_norm (SIC.FinitePlace.PrimeAbove.place v w) y _ (h w)
private theorem threshold_eq (v : HeightOneSpectrum (𝓞 K))
    (w : SIC.FinitePlace.PrimeAbove (L := L) v) :
    ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^
      (w.1.ramificationIdx (𝓞 K) * w.1.inertiaDeg (𝓞 K)) =
    (WithZeroMulInt.toNNReal
      (HeightOneSpectrum.absNorm_ne_zero (SIC.FinitePlace.PrimeAbove.place v w))
      (WithZero.exp (-(w.1.ramificationIdx (𝓞 K) : ℤ))) : ℝ) := by
  rw [WithZeroMulInt.toNNReal_neg_apply
    (HeightOneSpectrum.absNorm_ne_zero (SIC.FinitePlace.PrimeAbove.place v w))
    WithZero.exp_ne_zero]
  change _ = ((Ideal.absNorm w.1 : ℝ) ^
    (-(w.1.ramificationIdx (𝓞 K) : ℤ)))
  rw [zpow_neg, zpow_natCast]
  rw [← inv_pow, mul_comm, pow_mul]
  congr 1
  rw [inv_pow, ← Nat.cast_pow, Ideal.absNorm_pow_inertiaDeg v.asIdeal w.1]
noncomputable local instance {R : Type*} [CommRing R] (I : Ideal R) [I.IsMaximal] : Field (R ⧸ I) := Ideal.Quotient.field I
private abbrev ResidueIndex (v : HeightOneSpectrum (𝓞 K)) :=
  Module.Free.ChooseBasisIndex (𝓞 K ⧸ v.asIdeal)
    (𝓞 L ⧸ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal)
private noncomputable def residueBasis (v : HeightOneSpectrum (𝓞 K)) :
    Module.Basis (ResidueIndex (L := L) v) (𝓞 K ⧸ v.asIdeal)
      (𝓞 L ⧸ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal) :=
  Module.Free.chooseBasis _ _
private noncomputable def residueLift (v : HeightOneSpectrum (𝓞 K))
    (i : ResidueIndex (L := L) v) : 𝓞 L :=
  (Ideal.Quotient.mk_surjective (residueBasis v i)).choose
private theorem residueLift_mk (v : HeightOneSpectrum (𝓞 K))
    (i : ResidueIndex (L := L) v) :
    Ideal.Quotient.mk (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal)
      (residueLift v i) = residueBasis v i :=
  (Ideal.Quotient.mk_surjective (residueBasis v i)).choose_spec
private theorem finrank_residueQuotient
    (v : HeightOneSpectrum (𝓞 K)) :
    Module.finrank (𝓞 K ⧸ v.asIdeal)
      (𝓞 L ⧸ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal) =
    Module.finrank K L := by
  let p := v.asIdeal
  let q := Ideal.map (algebraMap (𝓞 K) (𝓞 L)) p
  let eκ : (𝓞 K ⧸ p) ≃ₐ[𝓞 K] p.ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom (𝓞 K) (𝓞 K ⧸ p) p.ResidueField)
      p.bijective_algebraMap_quotient_residueField
  let e : (𝓞 L ⧸ q) ≃+* p.Fiber (𝓞 L) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (𝓞 L) p).toRingEquiv.trans
      (((Algebra.TensorProduct.congr (AlgEquiv.refl : 𝓞 L ≃ₐ[𝓞 K] 𝓞 L) eκ).trans
        (Algebra.TensorProduct.comm (𝓞 K) (𝓞 L) p.ResidueField)).toRingEquiv)
  have he_mk (x : 𝓞 L) : e (Ideal.Quotient.mk q x) =
      (1 : p.ResidueField) ⊗ₜ[𝓞 K] x := by
    change (Algebra.TensorProduct.comm (𝓞 K) (𝓞 L) p.ResidueField)
      ((Algebra.TensorProduct.map (AlgHom.id (𝓞 K) (𝓞 L)) (eκ : (𝓞 K ⧸ p) →ₐ[𝓞 K] p.ResidueField))
        ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot (𝓞 L) p)
          (Ideal.Quotient.mk q x))) = _
    rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
      Algebra.TensorProduct.comm_tmul]
  have heq : Module.finrank (𝓞 K ⧸ p) (𝓞 L ⧸ q) =
      Module.finrank p.ResidueField (p.Fiber (𝓞 L)) := by
    apply Algebra.finrank_eq_of_equiv_equiv eκ.toRingEquiv e
    apply RingHom.ext
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hquot : (algebraMap (𝓞 K ⧸ p) (𝓞 L ⧸ q)) (Ideal.Quotient.mk p r) =
        Ideal.Quotient.mk q ((algebraMap (𝓞 K) (𝓞 L)) r) := rfl
    simp only [RingHom.comp_apply]
    rw [hquot]
    change (algebraMap p.ResidueField (p.Fiber (𝓞 L)))
      (eκ (Ideal.Quotient.mk p r)) = e (Ideal.Quotient.mk q ((algebraMap (𝓞 K) (𝓞 L)) r))
    rw [he_mk]
    change eκ (Ideal.Quotient.mk p r) ⊗ₜ[𝓞 K] (1 : 𝓞 L) =
      (1 : p.ResidueField) ⊗ₜ[𝓞 K] ((algebraMap (𝓞 K) (𝓞 L)) r)
    rw [show eκ (Ideal.Quotient.mk p r) = algebraMap (𝓞 K) p.ResidueField r from rfl]
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul r
  rw [heq, Ideal.finrank_fiber_eq_finrank]
  exact (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm
private theorem lifted_sum_at_place (v : HeightOneSpectrum (𝓞 K))
    (a : ResidueIndex (L := L) v → v.adicCompletion K)
    (c : ResidueIndex (L := L) v → 𝓞 K)
    (hrel : ∀ w : PrimeAbove (L := L) v,
      ∑ i, algebraMap (v.adicCompletion K) ((PrimeAbove.place v w).adicCompletion L) (a i) *
        algebraMap L ((PrimeAbove.place v w).adicCompletion L)
          (algebraMap (𝓞 L) L (residueLift v i)) = 0)
    (w : PrimeAbove (L := L) v) :
    algebraMap L ((PrimeAbove.place v w).adicCompletion L)
      (algebraMap (𝓞 L) L (∑ i, c i • residueLift v i)) =
    ∑ i, algebraMap (v.adicCompletion K) ((PrimeAbove.place v w).adicCompletion L)
        (algebraMap (𝓞 K) (v.adicCompletion K) (c i) - a i) *
      algebraMap L ((PrimeAbove.place v w).adicCompletion L)
        (algebraMap (𝓞 L) L (residueLift v i)) := by
  have hbase : algebraMap L ((PrimeAbove.place v w).adicCompletion L)
      (algebraMap (𝓞 L) L (∑ i, c i • residueLift v i)) =
    ∑ i, algebraMap (v.adicCompletion K) ((PrimeAbove.place v w).adicCompletion L)
        (algebraMap (𝓞 K) (v.adicCompletion K) (c i)) *
      algebraMap L ((PrimeAbove.place v w).adicCompletion L)
        (algebraMap (𝓞 L) L (residueLift v i)) := by
    simp only [map_sum, Algebra.smul_def, map_mul]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 K) K L,
      ← IsScalarTower.algebraMap_apply K L ((PrimeAbove.place v w).adicCompletion L),
      IsScalarTower.algebraMap_apply K (v.adicCompletion K)
        ((PrimeAbove.place v w).adicCompletion L),
      ← IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K)]
  rw [hbase]
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib, hrel w, sub_zero]
private theorem lifted_sum_mem_map
    (v : HeightOneSpectrum (𝓞 K))
    (a : ResidueIndex (L := L) v → v.adicCompletion K)
    (c : ResidueIndex (L := L) v → 𝓞 K)
    (hc : ∀ i, ‖a i - algebraMap (𝓞 K) (v.adicCompletion K) (c i)‖ <
      (Ideal.absNorm v.asIdeal : ℝ)⁻¹)
    (hrel : ∀ w : PrimeAbove (L := L) v,
      ∑ i, algebraMap (v.adicCompletion K) ((PrimeAbove.place v w).adicCompletion L) (a i) *
        algebraMap L ((PrimeAbove.place v w).adicCompletion L)
          (algebraMap (𝓞 L) L (residueLift v i)) = 0) :
    (∑ i, c i • residueLift v i) ∈
      Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal := by
  apply mem_map_of_norm v (∑ i, c i • residueLift v i)
  intro w
  let E := (SIC.FinitePlace.PrimeAbove.place v w).adicCompletion L
  let e := w.1.ramificationIdx (𝓞 K)
  let f := w.1.inertiaDeg (𝓞 K)
  let t : ℝ := (Ideal.absNorm v.asIdeal : ℝ)⁻¹
  change ‖algebraMap L E (algebraMap (𝓞 L) L (∑ i, c i • residueLift v i))‖ ≤ _
  rw [lifted_sum_at_place v a c hrel w]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (by positivity)
  intro i hi
  have hdiff : ‖algebraMap (𝓞 K) (v.adicCompletion K) (c i) - a i‖ < t := by
    simpa only [norm_sub_rev] using hc i
  have hmap :
      ‖algebraMap (v.adicCompletion K) E
          (algebraMap (𝓞 K) (v.adicCompletion K) (c i) - a i)‖ ≤ t ^ (e * f) := by
    change ‖SIC.FinitePlace.completionMap v
      (SIC.FinitePlace.PrimeAbove.place v w) _‖ ≤ _
    rw [SIC.FinitePlace.completionMap_norm]
    change ‖algebraMap (𝓞 K) (v.adicCompletion K) (c i) - a i‖ ^ (e * f) ≤
      t ^ (e * f)
    exact pow_le_pow_left₀ (norm_nonneg _) hdiff.le _
  have hb : ‖algebraMap L E
      (algebraMap (𝓞 L) L (residueLift v i))‖ ≤ 1 :=
    NumberField.FinitePlace.norm_le_one L (SIC.FinitePlace.PrimeAbove.place v w)
      (residueLift v i)
  calc
    ‖algebraMap (v.adicCompletion K) E
        (algebraMap (𝓞 K) (v.adicCompletion K) (c i) - a i) *
      algebraMap L E (algebraMap (𝓞 L) L (residueLift v i))‖ =
        ‖algebraMap (v.adicCompletion K) E
          (algebraMap (𝓞 K) (v.adicCompletion K) (c i) - a i)‖ *
        ‖algebraMap L E (algebraMap (𝓞 L) L (residueLift v i))‖ := norm_mul _ _
    _ ≤ t ^ (e * f) * 1 := by gcongr
    _ = _ := by simpa only [mul_one] using threshold_eq v w
private theorem no_integral_relation
    (v : HeightOneSpectrum (𝓞 K))
    (a : ResidueIndex (L := L) v → v.adicCompletion K)
    (ha : ∀ i, ‖a i‖ ≤ 1) (j : ResidueIndex (L := L) v) (haj : a j = 1)
    (hrel : ∀ w : SIC.FinitePlace.PrimeAbove (L := L) v,
      ∑ i, algebraMap (v.adicCompletion K)
        ((SIC.FinitePlace.PrimeAbove.place v w).adicCompletion L) (a i) *
        algebraMap L ((SIC.FinitePlace.PrimeAbove.place v w).adicCompletion L)
          (algebraMap (𝓞 L) L (residueLift v i)) = 0) : False := by
  classical
  choose c hc using fun i => exists_integral_approx v (ha i)
  let y : 𝓞 L := ∑ i, c i • residueLift v i
  have hyP : y ∈ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal := by
    simpa only [y] using lifted_sum_mem_map v a c hc hrel
  let q := Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal
  have hy0 : Ideal.Quotient.mk q y = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hyP
  have hres : (∑ i, (Ideal.Quotient.mk v.asIdeal (c i)) • residueBasis v i) = 0 := by
    calc
      (∑ i, (Ideal.Quotient.mk v.asIdeal (c i)) • residueBasis v i) =
        Ideal.Quotient.mk q y := by
          simp only [y, map_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [← residueLift_mk v i]
          change (Ideal.Quotient.mk v.asIdeal (c i)) •
            (Ideal.Quotient.mk q (residueLift v i)) =
            Ideal.Quotient.mk q ((algebraMap (𝓞 K) (𝓞 L)) (c i) * residueLift v i)
          exact Ideal.Quotient.mk_smul_mk_quotient_map_quotient (c i) (residueLift v i)
      _ = 0 := hy0
  have hc0 : Ideal.Quotient.mk v.asIdeal (c j) = 0 :=
    (Fintype.linearIndependent_iff.mp (residueBasis v).linearIndependent) _ hres j
  have hcP : c j ∈ v.asIdeal := (Ideal.Quotient.eq_zero_iff_mem).mp hc0
  have hcn : ‖algebraMap (𝓞 K) (v.adicCompletion K) (c j)‖ < 1 :=
    (NumberField.FinitePlace.norm_lt_one_iff_mem K v (c j)).mpr hcP
  have happroxj : ‖(1 : v.adicCompletion K) -
      algebraMap (𝓞 K) (v.adicCompletion K) (c j)‖ <
      (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by simpa only [haj] using hc j
  have ht1 : (Ideal.absNorm v.asIdeal : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  have hcontra := IsUltrametricDist.norm_add_le_max
    ((1 : v.adicCompletion K) - algebraMap (𝓞 K) (v.adicCompletion K) (c j))
    (algebraMap (𝓞 K) (v.adicCompletion K) (c j))
  have hlt : max
      ‖(1 : v.adicCompletion K) - algebraMap (𝓞 K) (v.adicCompletion K) (c j)‖
      ‖algebraMap (𝓞 K) (v.adicCompletion K) (c j)‖ < 1 :=
    max_lt (happroxj.trans ht1) hcn
  simp only [sub_add_cancel, norm_one] at hcontra
  exact (not_lt_of_ge hcontra) hlt
private theorem localLI
    (v : HeightOneSpectrum (𝓞 K)) :
    LinearIndependent (v.adicCompletion K)
      (fun i : ResidueIndex (L := L) v =>
        SIC.FinitePlace.baseChangeAlgHom v
          ((1 : v.adicCompletion K) ⊗ₜ[K] (algebraMap (𝓞 L) L (residueLift v i)))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hsum i
  by_contra hgi
  let s : Finset (ResidueIndex (L := L) v) := Finset.univ.filter (fun j => g j ≠ 0)
  have hs : s.Nonempty := ⟨i, by simp [s, hgi]⟩
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun k => ‖g k‖) hs
  have hgj : g j ≠ 0 := (Finset.mem_filter.mp hj).2
  let a k := g k / g j
  have ha k : ‖a k‖ ≤ 1 := by
    by_cases hgk : g k = 0
    · simp [a, hgk]
    · have hk : k ∈ s := by simp [s, hgk]
      have hle := hmax k hk
      dsimp [a]
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hgj)).mpr hle
  have haj : a j = 1 := div_self hgj
  have hsum' : ∑ k, a k • SIC.FinitePlace.baseChangeAlgHom v
          ((1 : v.adicCompletion K) ⊗ₜ[K] (algebraMap (𝓞 L) L (residueLift v k))) = 0 := by
    have h := congrArg (fun z => (g j)⁻¹ • z) hsum
    simpa only [Finset.smul_sum, smul_smul, inv_mul_eq_div, inv_smul_smul, smul_zero, a]
      using h
  have hrel (w : SIC.FinitePlace.PrimeAbove (L := L) v) :
      ∑ k, algebraMap (v.adicCompletion K)
          ((SIC.FinitePlace.PrimeAbove.place v w).adicCompletion L) (a k) *
        algebraMap L ((SIC.FinitePlace.PrimeAbove.place v w).adicCompletion L)
          (algebraMap (𝓞 L) L (residueLift v k)) = 0 := by
    have hw := congrArg (fun z => z w) hsum'
    simpa [SIC.FinitePlace.baseChangeAlgHom_tmul, Pi.mul_apply, Algebra.smul_def] using hw
  exact (no_integral_relation v a ha j haj hrel).elim
private theorem residueLift_linearIndependent
    (v : HeightOneSpectrum (𝓞 K)) :
    LinearIndependent K (fun i : ResidueIndex (L := L) v =>
      algebraMap (𝓞 L) L (residueLift v i)) := by
  let f : L →ₗ[K] (∀ w : PrimeAbove (L := L) v,
      (PrimeAbove.place v w).adicCompletion L) :=
    ((baseChangeAlgHom v).restrictScalars K).toLinearMap.comp
      Algebra.TensorProduct.includeRight.toLinearMap
  apply LinearIndependent.of_comp f
  convert (localLI (L := L) v).restrict_scalars' K using 1
  funext i
  rfl
private theorem residueIndex_card
    (v : HeightOneSpectrum (𝓞 K)) :
    Fintype.card (ResidueIndex (L := L) v) = Module.finrank K L := by
  rw [← Module.finrank_eq_card_basis (residueBasis v)]
  exact finrank_residueQuotient v
private noncomputable def liftedBasis
    (v : HeightOneSpectrum (𝓞 K)) : Module.Basis (ResidueIndex (L := L) v) K L := by
  letI : Fintype (ResidueIndex (L := L) v) := Fintype.ofFinite _
  exact basisOfLinearIndependentOfCardEqFinrank'
    (fun i => algebraMap (𝓞 L) L (residueLift v i))
    (residueLift_linearIndependent v) (residueIndex_card v)
theorem baseChangeAlgHom_injective : Function.Injective (baseChangeAlgHom (L := L) v) := by
  let b := liftedBasis (L := L) v
  let bt := Algebra.TensorProduct.basis (v.adicCompletion K) b
  apply LinearMap.injective_of_linearIndependent (f := (baseChangeAlgHom (L := L) v).toLinearMap)
    bt.span_eq
  convert localLI (L := L) v using 1
  funext i
  change baseChangeAlgHom v (bt i) = _
  rw [Algebra.TensorProduct.basis_apply]
  simp [b, liftedBasis]
def baseChangeEquiv :
    v.adicCompletion K ⊗[K] L ≃ₐ[v.adicCompletion K]
      ∀ w : PrimeAbove (L := L) v, (PrimeAbove.place v w).adicCompletion L :=
  AlgEquiv.ofBijective (baseChangeAlgHom v)
    ⟨baseChangeAlgHom_injective v, baseChangeAlgHom_surjective v⟩
@[simp]
theorem baseChangeEquiv_one_tmul (x : L) (w : PrimeAbove (L := L) v) :
    baseChangeEquiv v ((1 : v.adicCompletion K) ⊗ₜ x) w =
      algebraMap L ((PrimeAbove.place v w).adicCompletion L) x := by
  change baseChangeAlgHom v ((1 : v.adicCompletion K) ⊗ₜ x) w = _
  simp
theorem sum_finrank_primeAbove :
    ∑ w : PrimeAbove (L := L) v,
        Module.finrank (v.adicCompletion K) ((PrimeAbove.place v w).adicCompletion L) =
      Module.finrank K L := by
  exact (finrank_eq_sum_of_algEquiv (baseChangeEquiv v)).symm
theorem algebraMap_norm_eq_prod (x : L) :
    algebraMap K (v.adicCompletion K) (Algebra.norm K x) =
      ∏ w : PrimeAbove (L := L) v, Algebra.norm (v.adicCompletion K)
        (algebraMap L ((PrimeAbove.place v w).adicCompletion L) x) := by
  simpa only [baseChangeEquiv_one_tmul] using
    algebraMap_norm_eq_prod_of_algEquiv (baseChangeEquiv v) x
end FinitePlace
end SIC
end
end

section
noncomputable section
open NumberField
open scoped TensorProduct SIC.LiesOverCompat SIC.InfinitePlace
namespace SIC
namespace InfinitePlace
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
  (v : NumberField.InfinitePlace K)
def baseChangeAlgHom :
    v.Completion ⊗[K] L →ₐ[v.Completion] ∀ w : PlaceAbove (L := L) v, w.1.Completion :=
  baseChangePi fun w ↦ IsScalarTower.toAlgHom K L w.1.Completion
omit [NumberField K] [NumberField L] in
@[simp]
theorem baseChangeAlgHom_tmul (a : v.Completion) (x : L) (w : PlaceAbove (L := L) v) :
    baseChangeAlgHom v (a ⊗ₜ x) w =
      algebraMap v.Completion w.1.Completion a * algebraMap L w.1.Completion x := by
  exact baseChangePi_tmul _ a x w
theorem sum_finrank_placeAbove :
    ∑ w : PlaceAbove (L := L) v, Module.finrank v.Completion w.1.Completion =
      Module.finrank K L := by
  classical
  calc
    _ = ∑ w : PlaceAbove (L := L) v, v.inertiaDeg w.1 := by
      apply Finset.sum_congr rfl
      intro w _
      exact (NumberField.InfinitePlace.inertiaDeg_eq_finrank v w.1).symm
    _ = Module.finrank K L := by
      change (∑ w : ↥(v.placesOver L), v.inertiaDeg w.1) = _
      rw [Finset.sum_set_coe]
      exact NumberField.InfinitePlace.sum_inertiaDeg_eq_finrank K L v
theorem baseChangeAlgHom_surjective : Function.Surjective (baseChangeAlgHom (L := L) v) := by
  classical
  let proj : ((w : NumberField.InfinitePlace L) → w.Completion) →
      (w : PlaceAbove (L := L) v) → w.1.Completion := fun f w ↦ f w.1
  have hproj_cont : Continuous proj := continuous_pi fun w ↦ continuous_apply w.1
  have hproj_surj : Function.Surjective proj := by
    intro y
    refine ⟨fun w ↦ if h : w.LiesOver v then y ⟨w, h⟩ else 0, ?_⟩
    funext ⟨w, hw⟩
    change w.LiesOver v at hw
    simp [proj, hw]
  have hdense_global : DenseRange
      (algebraMap L (NumberField.InfiniteAdeleRing L)) :=
    NumberField.InfiniteAdeleRing.denseRange_algebraMap L
  have hdense : DenseRange (fun x : L ↦
      fun w : PlaceAbove (L := L) v ↦ algebraMap L w.1.Completion x) := by
    convert hproj_surj.denseRange.comp hdense_global hproj_cont using 1
    funext x w
    change (algebraMap L w.1.Completion) x =
      (algebraMap L (NumberField.InfiniteAdeleRing L)) x w.1
    rfl
  change Function.Surjective (baseChangeAlgHom v).toLinearMap
  refine surjective_of_denseRange_tmul (K := K) (A := v.Completion) (L := L)
    (B := ∀ w : PlaceAbove (L := L) v, w.1.Completion)
    (baseChangeAlgHom v).toLinearMap ?_
  convert hdense using 1
  funext x w
  simp
theorem baseChangeAlgHom_injective : Function.Injective (baseChangeAlgHom (L := L) v) := by
  have hdim : Module.finrank v.Completion (v.Completion ⊗[K] L) =
      Module.finrank v.Completion (∀ w : PlaceAbove (L := L) v, w.1.Completion) := by
    calc
      Module.finrank v.Completion (v.Completion ⊗[K] L) = Module.finrank K L :=
        Module.finrank_baseChange
      _ = ∑ w : PlaceAbove (L := L) v, Module.finrank v.Completion w.1.Completion :=
        (sum_finrank_placeAbove v).symm
      _ = Module.finrank v.Completion (∀ w : PlaceAbove (L := L) v, w.1.Completion) :=
        (Module.finrank_pi_fintype v.Completion).symm
  change Function.Injective (baseChangeAlgHom v).toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2
    (baseChangeAlgHom_surjective v)
def baseChangeEquiv :
    v.Completion ⊗[K] L ≃ₐ[v.Completion] ∀ w : PlaceAbove (L := L) v, w.1.Completion :=
  AlgEquiv.ofBijective (baseChangeAlgHom v)
    ⟨baseChangeAlgHom_injective v, baseChangeAlgHom_surjective v⟩
@[simp]
theorem baseChangeEquiv_one_tmul (x : L) (w : PlaceAbove (L := L) v) :
    baseChangeEquiv v ((1 : v.Completion) ⊗ₜ x) w = algebraMap L w.1.Completion x := by
  change baseChangeAlgHom v ((1 : v.Completion) ⊗ₜ x) w = _
  simp
theorem algebraMap_norm_eq_prod (x : L) :
    algebraMap K v.Completion (Algebra.norm K x) =
      ∏ w : PlaceAbove (L := L) v,
        Algebra.norm v.Completion (algebraMap L w.1.Completion x) := by
  simpa only [baseChangeEquiv_one_tmul] using
    algebraMap_norm_eq_prod_of_algEquiv (baseChangeEquiv v) x
end InfinitePlace
end SIC
end
end
