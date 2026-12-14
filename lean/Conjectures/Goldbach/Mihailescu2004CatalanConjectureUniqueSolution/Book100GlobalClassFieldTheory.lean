import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book094GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book095GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book096LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book097GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdelePowerLocalUnitNormContainment
section
open scoped NumberField Classical NNReal IsMulCommutative
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open HilbertRamification
open KummerTheory
open LocalFieldTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type*} [Field K] [NumberField K]

def finitePlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (IdeleGroup K) :=
  ⨅ v : ↥S,
    (chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v.1).comap
        (IdeleGroup.finiteComponent v.1)

theorem mem_finitePlaceLocalNormCondition_iff
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : IdeleGroup K) :
    a ∈ finitePlaceLocalNormCondition
        (K := K) (L := L) S ↔
      ∀ v : ↥S,
        IdeleGroup.finiteComponent v.1 a ∈
          chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v.1 := by
  simp [finitePlaceLocalNormCondition]

theorem idelePowerLocalUnitSubgroup_le_finitePlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (r : ℕ)
    (eG :
      (L ≃ₐ[K] L) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    idelePowerLocalUnitSubgroup (K := K) n S T ≤
      finitePlaceLocalNormCondition
        (K := K) (L := L) S := by
  intro a ha
  rw [mem_finitePlaceLocalNormCondition_iff]
  intro v
  apply
    nthPowerSubgroup_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) n r eG v.1
  exact
    ((mem_idelePowerLocalUnitSubgroup_iff
      (K := K) n S T a).mp ha).2.1 v.1 v.2

theorem idelePowerLocalUnitSubgroup_le_unionLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (r : ℕ)
    (eG :
      (L ≃ₐ[K] L) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT :
      ∀ v, v ∈ T →
        FinitePlaceSplitsCompletely
          (K := K) (L := L) v) :
    idelePowerLocalUnitSubgroup (K := K) n S T ≤
      finitePlaceLocalNormCondition
        (K := K) (L := L) (S ∪ T) := by
  intro a ha
  rw [mem_finitePlaceLocalNormCondition_iff]
  intro v
  rcases Finset.mem_union.mp v.2 with hvS | hvT
  · apply
      nthPowerSubgroup_le_chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) n r eG v.1
    exact
      ((mem_idelePowerLocalUnitSubgroup_iff
        (K := K) n S T a).mp ha).2.1 v.1 hvS
  · rw [
      chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
        (K := K) (L := L) v.1 (hT v.1 hvT)]
    exact Subgroup.mem_top _

def allFinitePlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Subgroup (IdeleGroup K) :=
  ⨅ v : HeightOneSpectrum (𝓞 K),
    (chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v).comap
        (IdeleGroup.finiteComponent v)

theorem idelePowerLocalUnitSubgroup_le_allFinitePlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (r : ℕ)
    (eG :
      (L ≃ₐ[K] L) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT :
      ∀ v, v ∈ T →
        FinitePlaceSplitsCompletely
          (K := K) (L := L) v)
    (hAway :
      ∀ v, v ∉ S ∪ T →
        ChosenFinitePlaceIsUnramified
          (K := K) (L := L) v) :
    idelePowerLocalUnitSubgroup (K := K) n S T ≤
      allFinitePlaceLocalNormCondition
        (K := K) (L := L) := by
  intro a ha
  rw [allFinitePlaceLocalNormCondition]
  apply Subgroup.mem_iInf.mpr
  intro v
  by_cases hv : v ∈ S ∪ T
  · rcases Finset.mem_union.mp hv with hvS | hvT
    · apply
        nthPowerSubgroup_le_chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) n r eG v
      exact
        ((mem_idelePowerLocalUnitSubgroup_iff
          (K := K) n S T a).mp ha).2.1 v hvS
    · rw [
        chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
          (K := K) (L := L) v (hT v hvT)]
      exact Subgroup.mem_top _
  · apply
      adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v (hAway v hv)
    exact
      ((mem_idelePowerLocalUnitSubgroup_iff
        (K := K) n S T a).mp ha).2.2 v hv

theorem relativeIdeleNorm_range_le_allFinitePlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    (RelativeIdeleGroup.norm K L).range ≤
      allFinitePlaceLocalNormCondition
        (K := K) (L := L) := by
  rintro a ⟨b, rfl⟩
  rw [allFinitePlaceLocalNormCondition]
  apply Subgroup.mem_iInf.mpr
  intro v
  exact
    relativeIdeleNorm_finiteComponent_mem_chosenLocalNormSubgroup
      (K := K) (L := L) v b

theorem
    principalIdelePowerLocalUnitSubgroup_eq_sUnitNthPowersInField_sUnitKummerPrimeSet
    {K : Type} [Field K] [NumberField K]
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    let hnK : ((n : ℕ) : K) ≠ 0 := by
      exact_mod_cast n.ne_zero
    let nUnit : Kˣ :=
      Units.mk0 ((n : ℕ) : K) hnK
    let S₀ :=
      (S ∪ IdeleGroup.sufficientlyLargeFiniteSet (K := K)) ∪
        chosenUnitFiniteSupport (K := K) nUnit
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S₀
    let T :=
      sUnitKummerPrimeSet
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S₀
    principalIdelePowerLocalUnitSubgroup (K := K) n S' T =
      sUnitNthPowersInField (K := K) n (S' ∪ T) := by
  classical
  dsimp only
  let hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let nUnit : Kˣ :=
    Units.mk0 ((n : ℕ) : K) hnK
  let S₀ :=
    (S ∪ IdeleGroup.sufficientlyLargeFiniteSet (K := K)) ∪
      chosenUnitFiniteSupport (K := K) nUnit
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S₀
  let T :=
    sUnitKummerPrimeSet
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S₀
  let hST : Disjoint S' T :=
    (sUnitKummerPrimeSet_disjoint_enlargeByFiniteKummerRadicalSupport
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S₀).symm
  change
    principalIdelePowerLocalUnitSubgroup (K := K) n S' T =
      sUnitNthPowersInField (K := K) n (S' ∪ T)
  have hSurj :
      Function.Surjective
        (sUnitLocalUnitPowerMap (K := K) n S' T hST) := by
    simpa only [S', T, hST] using
      sUnitLocalUnitPowerMap_sUnitKummerPrimeSet_surjective
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S₀
  have hCanonical :
      (IdeleGroup.sufficientlyLargeFiniteSet (K := K) :
          Set (HeightOneSpectrum (𝓞 K))) ⊆
        (S₀ : Set (HeightOneSpectrum (𝓞 K))) := by
    intro w hw
    exact
      Finset.mem_union_left _
        (Finset.mem_union_right _ hw)
  have hS₀ :
      IdeleGroup.supportedAt
            (K := K) (S₀ : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤ := by
    apply top_unique
    rw [
      ← IdeleGroup.supportedAt_sup_principalSubgroup_eq_top
        (K := K)]
    exact
      sup_le_sup
        (IdeleGroup.supportedAt_mono
          (K := K) hCanonical)
        le_rfl
  have hLarge :
      IdeleGroup.supportedAt
            (K := K) (S' : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤ := by
    simpa only [S'] using
      supportedAt_sup_principalSubgroup_eq_top_of_enlargeByRadicalSupport
        (K := K) (L := E) n hmu S₀ hS₀
  apply le_antisymm
  · intro b hb
    have hbData :=
      (mem_idelePowerLocalUnitSubgroup_iff
        (K := K) n S' T
        (IdeleGroup.principalIdele K b)).mp hb
    have hbSUnit :
        b ∈ SUnitGroup (K := K) (S' ∪ T) :=
      principalIdelePowerLocalUnitSubgroup_le_sUnitGroup
        (K := K) n S' T hb
    let M :=
      KummerTheory.chosenSimpleKummerExtension K n hnK b
    let : FiniteDimensional K M :=
      KummerTheory.chosenSimpleKummerExtension_finiteDimensional
        K n hnK b
    let : IsAbelianGalois K M :=
      KummerTheory.chosenSimpleKummerExtension_isAbelianGalois
        K n hnK hmu b
    let : NumberField M :=
      NumberField.of_module_finite K M
    let : (RelativeIdeleGroup.principalSubgroup K M).Normal :=
      ⟨fun n hn g => by
        have hconj : g * n * g⁻¹ = n := by
          rw [mul_comm g n, mul_assoc, mul_inv_cancel, mul_one]
        rwa [hconj]⟩
    have hSplitS :
        ∀ w : HeightOneSpectrum (𝓞 K), w ∈ S' →
          FinitePlaceSplitsCompletely
            (K := K) (L := M) w := by
      intro w hw
      have hbLocal := hbData.2.1 w hw
      have hprincipal :
          IdeleGroup.finiteComponent w
              (IdeleGroup.principalIdele K b) =
            Units.map
              (algebraMap K (w.adicCompletion K)).toMonoidHom b := by
        apply Units.ext
        rfl
      rw [hprincipal] at hbLocal
      simpa only [M] using
        KummerTheory.chosenSimpleKummerExtension_finitePlaceSplitsCompletely_of_mem_nthPowerSubgroup
          (K := K) n hnK hmu b w hbLocal
    have hInfiniteTop :
        ∀ w : InfinitePlace K,
          infiniteTensorNormSubgroup
            (K := K) (L := M) w = ⊤ := by
      intro w
      have hbLocal := hbData.1 w
      have hprincipal :
          IdeleGroup.infiniteComponent w
              (IdeleGroup.principalIdele K b) =
            Units.map
              (algebraMap K w.Completion).toMonoidHom b := by
        apply Units.ext
        rfl
      rw [hprincipal] at hbLocal
      simpa only [M] using
        KummerTheory.chosenSimpleKummerExtension_infiniteTensorNormSubgroup_eq_top_of_mem_nthPowerSubgroup
          (K := K) n hnK hmu b w hbLocal
    have hAway :
        ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S' ∪ T →
          ChosenFinitePlaceIsUnramified
            (K := K) (L := M) w := by
      intro w hw
      have hbVal :
          w.valuation K (b : K) = 1 :=
        (mem_SUnitGroup_iff
          (K := K) (S' ∪ T) b).mp hbSUnit w hw
      have hwS' : w ∉ S' := by
        intro hwS'
        exact hw (Finset.mem_union_left T hwS')
      have hwSupport :
          w ∉ chosenUnitFiniteSupport (K := K) nUnit := by
        intro hwSupport
        apply hwS'
        exact
          subset_enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S₀
            (Finset.mem_union_right _ hwSupport)
      have hnUnitVal :
          w.valuation K (nUnit : K) = 1 :=
        (mem_SUnitGroup_iff
          (K := K)
          (chosenUnitFiniteSupport (K := K) nUnit) nUnit).mp
            (mem_sUnitGroup_chosenUnitFiniteSupport
              (K := K) nUnit)
            w hwSupport
      have hnVal :
          w.valuation K ((n : ℕ) : K) = 1 := by
        change w.valuation K ((n : ℕ) : K) = 1 at hnUnitVal
        exact hnUnitVal
      simpa only [M] using
        KummerTheory.chosenSimpleKummerExtension_chosenFinitePlaceIsUnramified_of_valuation_eq_one
          (K := K) n hnK hmu b w hbVal hnVal
    have hNormTop :
        (RelativeIdeleGroup.Cohomology.ideleClassNorm K M).range = ⊤ := by
      apply top_unique
      intro c _
      obtain ⟨a, rfl⟩ :=
        QuotientGroup.mk'_surjective
          (IdeleGroup.principalSubgroup K) c
      have ha :
          a ∈
            IdeleGroup.supportedAt
                (K := K)
                (S' : Set (HeightOneSpectrum (𝓞 K))) ⊔
              IdeleGroup.principalSubgroup K := by
        rw [hLarge]
        exact Subgroup.mem_top a
      rcases Subgroup.mem_sup.mp ha with
        ⟨u, hu, q, hq, huq⟩
      have hT_not_mem_S (w : T) : w.1 ∉ S' := by
        intro hwS
        exact (Finset.disjoint_left.mp hST) hwS w.2
      let uLocalUnit (w : T) :
          (w.1.adicCompletionIntegers K)ˣ :=
        (w.1.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType
          ⟨IdeleGroup.finiteComponent w.1 u,
            (IdeleGroup.mem_supportedAt_iff
              (K := K)
              (S' : Set (HeightOneSpectrum (𝓞 K))) u).mp
                hu w.1 (by simpa using hT_not_mem_S w)⟩
      let target :
          ∀ w : T,
            (w.1.adicCompletionIntegers K)ˣ ⧸
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletionIntegers K)ˣ →*
                  (w.1.adicCompletionIntegers K)ˣ).range :=
        fun w =>
          QuotientGroup.mk'
            (powMonoidHom (n : ℕ) :
              (w.1.adicCompletionIntegers K)ˣ →*
                (w.1.adicCompletionIntegers K)ˣ).range
            (uLocalUnit w)
      obtain ⟨s, hs⟩ := hSurj target
      have hsSupported :
          IdeleGroup.principalIdele K (s : Kˣ) ∈
            IdeleGroup.supportedAt
              (K := K)
              (S' : Set (HeightOneSpectrum (𝓞 K))) :=
        (principalIdele_mem_supportedAt_iff_sUnit
          (L := K) S' (s : Kˣ)).2 s.2
      let sLocalUnit (w : T) :
          (w.1.adicCompletionIntegers K)ˣ :=
        (w.1.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType
          ⟨IdeleGroup.finiteComponent w.1
              (IdeleGroup.principalIdele K (s : Kˣ)),
            (IdeleGroup.mem_supportedAt_iff
              (K := K)
              (S' : Set (HeightOneSpectrum (𝓞 K)))
              (IdeleGroup.principalIdele K (s : Kˣ))).mp
                hsSupported w.1 (by simpa using hT_not_mem_S w)⟩
      let d : IdeleGroup K :=
        u * (IdeleGroup.principalIdele K (s : Kˣ))⁻¹
      have hdSupported :
          d ∈
            IdeleGroup.supportedAt
              (K := K)
              (S' : Set (HeightOneSpectrum (𝓞 K))) := by
        dsimp only [d]
        exact
          (IdeleGroup.supportedAt
            (K := K)
            (S' : Set (HeightOneSpectrum (𝓞 K)))).mul_mem
              hu
              ((IdeleGroup.supportedAt
                (K := K)
                (S' : Set (HeightOneSpectrum (𝓞 K)))).inv_mem
                  hsSupported)
      have hTpower (w : T) :
          IdeleGroup.finiteComponent w.1 d ∈
            (powMonoidHom (n : ℕ) :
              (w.1.adicCompletion K)ˣ →*
                (w.1.adicCompletion K)ˣ).range := by
        have hw := congrFun hs w
        change
          QuotientGroup.mk'
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletionIntegers K)ˣ →*
                  (w.1.adicCompletionIntegers K)ˣ).range
              (sLocalUnit w) =
            QuotientGroup.mk'
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletionIntegers K)ˣ →*
                  (w.1.adicCompletionIntegers K)ˣ).range
              (uLocalUnit w) at hw
        have hIntegerPower :
            uLocalUnit w / sLocalUnit w ∈
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletionIntegers K)ˣ →*
                  (w.1.adicCompletionIntegers K)ˣ).range :=
          (QuotientGroup.eq_iff_div_mem).mp hw.symm
        let toField :
            (w.1.adicCompletionIntegers K)ˣ →*
              (w.1.adicCompletion K)ˣ :=
          Units.map
            (w.1.adicCompletionIntegers K).subtype.toMonoidHom
        obtain ⟨z, hz⟩ := hIntegerPower
        have hFieldPower :
            toField (uLocalUnit w / sLocalUnit w) ∈
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletion K)ˣ →*
                  (w.1.adicCompletion K)ˣ).range := by
          refine ⟨toField z, ?_⟩
          change
            (toField z) ^ (n : ℕ) =
              toField (uLocalUnit w / sLocalUnit w)
          simpa only [powMonoidHom_apply, map_pow] using
            congrArg toField hz
        have huToField :
            toField (uLocalUnit w) =
              IdeleGroup.finiteComponent w.1 u := by
          apply Units.ext
          rfl
        have hsToField :
            toField (sLocalUnit w) =
              IdeleGroup.finiteComponent w.1
                (IdeleGroup.principalIdele K (s : Kˣ)) := by
          apply Units.ext
          rfl
        simpa only [d, div_eq_mul_inv, map_mul, map_inv,
          huToField, hsToField] using hFieldPower
      have hInfinite :
          ∀ w : InfinitePlace K,
            IdeleGroup.infiniteComponent w d ∈
              infiniteTensorNormSubgroup
                (K := K) (L := M) w := by
        intro w
        rw [hInfiniteTop w]
        exact Subgroup.mem_top _
      have hFinite :
          ∀ w : HeightOneSpectrum (𝓞 K),
            IdeleGroup.finiteComponent w d ∈
              (localTensorNorm
                (K := K) (L := M) w).range := by
        intro w
        rw [
          finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
            (K := K) (L := M) w]
        by_cases hwS : w ∈ S'
        · rw [
            chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
              (K := K) (L := M) w (hSplitS w hwS)]
          exact Subgroup.mem_top _
        · by_cases hwT : w ∈ T
          · have hle :
                (powMonoidHom (n : ℕ) :
                    (w.adicCompletion K)ˣ →*
                      (w.adicCompletion K)ˣ).range ≤
                  chosenFinitePlaceLocalNormSubgroup
                    (K := K) (L := M) w := by
              simpa only [M] using
                chosenSimpleKummerNthPowerSubgroup_le_chosenFinitePlaceLocalNormSubgroup
                  (K := K) n hnK hmu b w
            exact hle (hTpower ⟨w, hwT⟩)
          · have hwAway : w ∉ S' ∪ T := by
              intro hw
              rcases Finset.mem_union.mp hw with hw | hw
              · exact hwS hw
              · exact hwT hw
            apply
              adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
                (K := K) (L := M) w (hAway w hwAway)
            exact
              (IdeleGroup.mem_supportedAt_iff
                (K := K)
                (S' : Set (HeightOneSpectrum (𝓞 K))) d).mp
                  hdSupported w (by simpa using hwS)
      have hdNorm :
          d ∈ (RelativeIdeleGroup.norm K M).range :=
        (mem_relativeIdeleNorm_range_iff_localTensorNorms
          (K := K) (L := M) d).2
            ⟨hInfinite, hFinite⟩
      obtain ⟨z, hz⟩ := hdNorm
      refine
        ⟨QuotientGroup.mk'
            (RelativeIdeleGroup.principalSubgroup K M) z, ?_⟩
      rw [RelativeIdeleGroup.Cohomology.ideleClassNorm_mk, hz]
      change
        QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) d =
          QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a
      have hqOne :
          QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K) q = 1 :=
        (QuotientGroup.eq_one_iff q).mpr hq
      have hsOne :
          QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K)
              (IdeleGroup.principalIdele K (s : Kˣ)) =
            1 :=
        (QuotientGroup.eq_one_iff
          (IdeleGroup.principalIdele K (s : Kˣ))).mpr
            ⟨(s : Kˣ), rfl⟩
      change
        QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (u * (IdeleGroup.principalIdele K (s : Kˣ))⁻¹) =
          QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a
      rw [← huq, map_mul, map_inv, hsOne, map_mul, hqOne]
      simp
    let : IsCyclic (M ≃ₐ[K] M) := by
      simpa only [M] using
        KummerTheory.chosenSimpleKummerExtension_isCyclic
          K n hnK hmu b
    obtain ⟨sigma, hsigma⟩ :=
      IsCyclic.exists_generator (α := M ≃ₐ[K] M)
    have hLower :
        Module.finrank K M ≤
          (RelativeIdeleGroup.Cohomology.ideleClassNorm K M).range.index :=
      Cohomology.finrank_le_ideleClassNorm_index
        (K := K) (L := M) sigma hsigma
    have hDegreeLe :
        Module.finrank K M ≤ 1 := by
      simpa only [hNormTop, Subgroup.index_top] using hLower
    have hDegree :
        Module.finrank K M = 1 :=
      le_antisymm hDegreeLe Module.finrank_pos
    have hAlgMap :
        Function.Bijective (algebraMap K M) :=
      (Algebra.finrank_eq_one_iff_bijective_algebraMap).mp
        hDegree
    let beta : Mˣ :=
      KummerTheory.chosenSimpleKummerRootUnit K n hnK b
    have hbeta :
        beta ^ (n : ℕ) =
          Units.map (algebraMap K M).toMonoidHom b := by
      simpa only [M, beta] using
        KummerTheory.chosenSimpleKummerRootUnit_pow K n hnK b
    obtain ⟨x, hx⟩ :=
      hAlgMap.2 (beta : M)
    have hx_ne : x ≠ 0 := by
      intro hx_zero
      apply beta.ne_zero
      calc
        (beta : M) = algebraMap K M x := hx.symm
        _ = 0 := by rw [hx_zero, map_zero]
    let xUnit : Kˣ :=
      Units.mk0 x hx_ne
    have hbPower :
        b ∈ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
      apply
        (MonoidHom.mem_range
          (G := Kˣ)).mpr
      refine ⟨xUnit, ?_⟩
      rw [powMonoidHom_apply]
      apply Units.ext
      apply (algebraMap K M).injective
      change
        algebraMap K M (x ^ (n : ℕ)) =
          algebraMap K M (b : K)
      calc
        algebraMap K M (x ^ (n : ℕ)) =
            (beta : M) ^ (n : ℕ) := by
          rw [map_pow, hx]
        _ = algebraMap K M (b : K) := by
          simpa using congrArg Units.val hbeta
    exact
      (mem_sUnitNthPowersInField_iff
        (K := K) n (S' ∪ T) b).2
          ⟨hbSUnit, hbPower⟩
  · exact
      sUnitNthPowersInField_le_principalIdelePowerLocalUnitSubgroup
        (K := K) n S' T

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.SupportedIdeleIndex
section
open scoped NumberField Classical NNReal ValuativeRel TensorProduct
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open KummerTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

theorem card_supportedIdeleQuotient_eq_localPowerIndexProduct
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Nat.card
        (IdeleGroup.supportedAt
              (K := K) (S ∪ T :
                Set (HeightOneSpectrum (𝓞 K))) ⧸
          supportedIdelePowerLocalUnitSubgroup (K := K) n S T) =
      (∏ w : InfinitePlace K,
          if w.IsReal ∧ Even (n : ℕ) then 2 else 1) *
        ∏ v : ↥S,
          (n : ℕ) *
            ((n : ℕ) *
              finitePlaceNthPowerDefect (K := K) n v.1) := by
  classical
  rw [
    card_supportedIdeleQuotient_eq_localPowerClasses
      (K := K) n S T,
    Nat.card_prod,
    Nat.card_pi,
    Nat.card_pi]
  congr 1
  · apply Finset.prod_congr rfl
    intro w _
    exact card_infinitePlace_nthPowerQuotient (K := K) n w
  · apply Finset.prod_congr rfl
    intro v _
    exact
      card_finitePlace_nthPowerQuotient_eq_defect
        (K := K) n hmu v.1

theorem prod_absNorm_maxPowDividing_natCast
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS :
      ∀ v : HeightOneSpectrum (𝓞 K),
        v.asIdeal ∣ Ideal.span {((n : ℕ) : 𝓞 K)} →
          v ∈ S) :
    (∏ v : ↥S,
        Ideal.absNorm
          (v.1.maxPowDividing
            (Ideal.span {((n : ℕ) : 𝓞 K)}))) =
      (n : ℕ) ^ Module.finrank ℚ K := by
  classical
  let I : Ideal (𝓞 K) :=
    Ideal.span {((n : ℕ) : 𝓞 K)}
  have hI : I ≠ 0 := by
    simp [I, n.ne_zero]
  let f : HeightOneSpectrum (𝓞 K) → ℕ :=
    fun v => Ideal.absNorm (v.maxPowDividing I)
  have hsupport : Function.mulSupport f ⊆ (S : Set _) := by
    intro v hv
    apply hS v
    have hcount :
        (Associates.mk v.asIdeal).count
            (Associates.mk I).factors ≠ 0 := by
      intro hzero
      apply hv
      simp [f, IsDedekindDomain.HeightOneSpectrum.maxPowDividing,
        hzero]
    exact
      (Associates.count_ne_zero_iff_dvd
        hI v.irreducible).mp hcount
  have hmap :
      Ideal.absNorm
          (∏ᶠ v : HeightOneSpectrum (𝓞 K),
            v.maxPowDividing I) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          Ideal.absNorm (v.maxPowDividing I) :=
    Ideal.absNorm.map_finprod
      (Ideal.hasFiniteMulSupport hI)
  calc
    (∏ v : ↥S,
        Ideal.absNorm
          (v.1.maxPowDividing
            (Ideal.span {((n : ℕ) : 𝓞 K)}))) =
        ∏ v ∈ S, f v := by
      simpa [f, I] using Finset.prod_coe_sort S f
    _ = ∏ᶠ v : HeightOneSpectrum (𝓞 K), f v :=
      (finprod_eq_prod_of_mulSupport_subset f hsupport).symm
    _ =
        Ideal.absNorm
          (∏ᶠ v : HeightOneSpectrum (𝓞 K),
            v.maxPowDividing I) := hmap.symm
    _ = Ideal.absNorm I := by
      rw [Ideal.finprod_heightOneSpectrum_factorization hI]
    _ = (n : ℕ) ^ Module.finrank ℚ K := by
      change
        Ideal.absNorm
            (Ideal.span {(((n : ℕ) : ℕ) : 𝓞 K)}) =
          (n : ℕ) ^ Module.finrank ℚ K
      rw [Ideal.absNorm_span_natCast,
        NumberField.RingOfIntegers.rank]

theorem prod_finitePlaceNthPowerDefect
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS :
      ∀ v : HeightOneSpectrum (𝓞 K),
        v.asIdeal ∣
            Ideal.span {((n : ℕ) : 𝓞 K)} →
          v ∈ S) :
    (∏ v : ↥S,
        finitePlaceNthPowerDefect
          (K := K) n v.1) =
      (n : ℕ) ^ Module.finrank ℚ K := by
  calc
    (∏ v : ↥S,
        finitePlaceNthPowerDefect
          (K := K) n v.1) =
        ∏ v : ↥S,
          Ideal.absNorm
            (v.1.maxPowDividing
              (Ideal.span
                {((n : ℕ) : 𝓞 K)})) := by
      apply Finset.prod_congr rfl
      intro v _
      exact
        finitePlaceNthPowerDefect_eq_absNorm_maxPowDividing
          (K := K) n v.1
    _ = _ :=
      prod_absNorm_maxPowDividing_natCast
        (K := K) n S hS

theorem prod_infinitePlace_nthPowerIndex
    (n : ℕ+) :
    (∏ w : InfinitePlace K,
        if w.IsReal ∧ Even (n : ℕ) then 2 else 1) =
      if Even (n : ℕ) then
        2 ^ InfinitePlace.nrRealPlaces K
      else 1 := by
  classical
  by_cases hn : Even (n : ℕ)
  · rw [ite_eq_left hn]
    rw [InfinitePlace.prod_eq_prod_mul_prod]
    simp only [hn, and_true]
    have hr :
        (∏ w : {w : InfinitePlace K // w.IsReal},
            if w.1.IsReal then 2 else 1) =
          ∏ _w : {w : InfinitePlace K // w.IsReal}, 2 := by
      apply Finset.prod_congr rfl
      intro w _
      rw [ite_eq_left w.2]
    have hc :
        (∏ w : {w : InfinitePlace K // w.IsComplex},
            if w.1.IsReal then 2 else 1) =
          ∏ _w : {w : InfinitePlace K // w.IsComplex}, 1 := by
      apply Finset.prod_congr rfl
      intro w _
      rw [ite_eq_right
        (InfinitePlace.not_isReal_iff_isComplex.mpr w.2)]
    rw [hr, hc]
    simp [InfinitePlace.nrRealPlaces]
  · simp [hn]

theorem prod_infinitePlace_nthPowerIndex_mul_natDegree
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    (∏ w : InfinitePlace K,
        if w.IsReal ∧ Even (n : ℕ) then 2 else 1) *
        (n : ℕ) ^ Module.finrank ℚ K =
      (n : ℕ) ^
        (2 * Fintype.card (InfinitePlace K)) := by
  classical
  have harch :=
    prod_infinitePlace_nthPowerIndex (K := K) n
  obtain ⟨ζ, hζ⟩ := hmu
  have hζprim : IsPrimitiveRoot ζ (n : ℕ) :=
    (mem_primitiveRoots n.pos).mp hζ
  have hsignature :=
    InfinitePlace.card_add_two_mul_card_eq_rank K
  have hplaces :=
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  by_cases hlarge : 2 < (n : ℕ)
  · have hreal :
        InfinitePlace.nrRealPlaces K = 0 :=
      InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
        hlarge hζprim
    rw [hreal, zero_add] at hsignature hplaces
    have hdegree :
        Module.finrank ℚ K =
          2 * Fintype.card (InfinitePlace K) := by
      omega
    rw [harch, hreal, hdegree]
    simp
  · have hnle : (n : ℕ) ≤ 2 :=
      Nat.le_of_not_gt hlarge
    have hnpos : 0 < (n : ℕ) := n.pos
    have hone_or_two :
        (n : ℕ) = 1 ∨ (n : ℕ) = 2 := by
      omega
    rcases hone_or_two with hone | htwo
    · have hn : n = (1 : ℕ+) := Subtype.ext hone
      subst n
      rw [harch]
      simp
    · have hn : n = (2 : ℕ+) := Subtype.ext htwo
      subst n
      rw [harch]
      rw [ite_eq_left (by decide :
        Even (((2 : ℕ+) : ℕ)))]
      change
        2 ^ InfinitePlace.nrRealPlaces K *
            2 ^ Module.finrank ℚ K =
          2 ^ (2 * Fintype.card (InfinitePlace K))
      rw [← pow_add]
      congr 1
      omega

theorem card_supportedIdeleQuotient_eq_power_two_totalPlaceCard
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hS :
      ∀ v : HeightOneSpectrum (𝓞 K),
        v.asIdeal ∣
            Ideal.span {((n : ℕ) : 𝓞 K)} →
          v ∈ S) :
    Nat.card
        (IdeleGroup.supportedAt
              (K := K)
              (S ∪ T :
                Set (HeightOneSpectrum (𝓞 K))) ⧸
          supportedIdelePowerLocalUnitSubgroup
            (K := K) n S T) =
      (n : ℕ) ^
        (2 * totalPlaceCard (K := K) S) := by
  have hfinite :
      (∏ v : ↥S,
          (n : ℕ) *
            ((n : ℕ) *
              finitePlaceNthPowerDefect
                (K := K) n v.1)) =
        (n : ℕ) ^ (2 * S.card) *
          (n : ℕ) ^ Module.finrank ℚ K := by
    calc
      (∏ v : ↥S,
          (n : ℕ) *
            ((n : ℕ) *
              finitePlaceNthPowerDefect
                (K := K) n v.1)) =
          ∏ v : ↥S,
            (n : ℕ) ^ 2 *
              finitePlaceNthPowerDefect
                (K := K) n v.1 := by
        apply Finset.prod_congr rfl
        intro v _
        ring
      _ =
          (∏ _v : ↥S, (n : ℕ) ^ 2) *
            ∏ v : ↥S,
              finitePlaceNthPowerDefect
                (K := K) n v.1 := by
        rw [Finset.prod_mul_distrib]
      _ = _ := by
        rw [
          prod_finitePlaceNthPowerDefect
            (K := K) n S hS]
        simp [pow_mul]
  rw [
    card_supportedIdeleQuotient_eq_localPowerIndexProduct
      (K := K) n hmu S T,
    hfinite]
  calc
    ((∏ w : InfinitePlace K,
        if w.IsReal ∧ Even (n : ℕ) then 2 else 1) *
          ((n : ℕ) ^ (2 * S.card) *
            (n : ℕ) ^ Module.finrank ℚ K)) =
        ((∏ w : InfinitePlace K,
            if w.IsReal ∧ Even (n : ℕ) then 2 else 1) *
          (n : ℕ) ^ Module.finrank ℚ K) *
            (n : ℕ) ^ (2 * S.card) := by
      ac_rfl
    _ =
        (n : ℕ) ^
            (2 * Fintype.card (InfinitePlace K)) *
          (n : ℕ) ^ (2 * S.card) := by
      rw [
        prod_infinitePlace_nthPowerIndex_mul_natDegree
          (K := K) n hmu]
    _ =
        (n : ℕ) ^
          (2 * totalPlaceCard (K := K) S) := by
      rw [← pow_add]
      congr 1
      unfold totalPlaceCard
      omega

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.NormContainment
section
open scoped NumberField Classical NNReal ValuativeRel TensorProduct
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open KummerTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

theorem idelePowerLocalUnitSubgroup_le_relativeIdeleNorm_range
    (n : ℕ+) (r : ℕ)
    (eG :
      (L ≃ₐ[K] L) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (harch :
      Even (n : ℕ) ∨
        ∀ w : InfinitePlace K, ¬ w.IsReal)
    (hT :
      ∀ v, v ∈ T →
        FinitePlaceSplitsCompletely
          (K := K) (L := L) v)
    (hAway :
      ∀ v, v ∉ S ∪ T →
        ChosenFinitePlaceIsUnramified
          (K := K) (L := L) v) :
    idelePowerLocalUnitSubgroup (K := K) n S T ≤
      (RelativeIdeleGroup.norm K L).range := by
  intro a ha
  rw [mem_relativeIdeleNorm_range_iff_localTensorNorms]
  constructor
  · intro w
    apply
      infinitePositiveSubgroup_le_infiniteTensorNormSubgroup
        (K := K) (L := L) w
    apply
      nthPowerSubgroup_le_infinitePositiveSubgroup
        (K := K) n w
    · exact harch.imp_right (fun h => h w)
    · exact
        ((mem_idelePowerLocalUnitSubgroup_iff
          (K := K) n S T a).mp ha).1 w
  · intro v
    rw [
      finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup]
    have hall :=
      idelePowerLocalUnitSubgroup_le_allFinitePlaceLocalNormCondition
        (K := K) (L := L) n r eG S T hT hAway ha
    exact Subgroup.mem_iInf.mp hall v

theorem ideleClassPowerLocalUnitSubgroup_le_ideleClassNorm_range
    (n : ℕ+) (r : ℕ)
    (eG :
      (L ≃ₐ[K] L) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (harch :
      Even (n : ℕ) ∨
        ∀ w : InfinitePlace K, ¬ w.IsReal)
    (hT :
      ∀ v, v ∈ T →
        FinitePlaceSplitsCompletely
          (K := K) (L := L) v)
    (hAway :
      ∀ v, v ∉ S ∪ T →
        ChosenFinitePlaceIsUnramified
          (K := K) (L := L) v) :
    ideleClassPowerLocalUnitSubgroup (K := K) n S T ≤
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range := by
  rintro c ⟨a, ha, rfl⟩
  obtain ⟨b, hb⟩ :=
    idelePowerLocalUnitSubgroup_le_relativeIdeleNorm_range
      (K := K) (L := L) n r eG S T harch hT hAway ha
  refine
    ⟨QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K L) b, ?_⟩
  rw [RelativeIdeleGroup.Cohomology.ideleClassNorm_mk, hb]

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.MaximalUnramifiedSymbol
section
noncomputable section

namespace ClassFormation

open ClassFormation CyclicCohomology KummerTheory

universe u

section DegreeOnly

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

def maximalUnramifiedExtensionRestriction
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : GaloisSubextension K.field)
    (hUnramified : L.IsUnramified D) :
    (K.field.toSubgroup ⧸ D.fieldInertiaWithin K.field) →*
      L.extensionQuotient :=
  L.extensionQuotientMulEquiv.symm.toMonoidHom.comp
    (QuotientGroup.map (D.fieldInertiaWithin K.field)
      (extensionSubgroup K.field L.field L.below)
      (MonoidHom.id K.field.toSubgroup) (by
        intro k hk
        apply (mem_extensionSubgroup_iff K.field L.field L.below k).2
        exact (L.isUnramified_iff_inertia_le D).1 hUnramified ⟨k.2, hk⟩))

@[simp]
theorem maximalUnramifiedExtensionRestriction_mk
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : GaloisSubextension K.field)
    (hUnramified : L.IsUnramified D)
    (k : K.field.toSubgroup) :
    maximalUnramifiedExtensionRestriction D K L hUnramified
        (QuotientGroup.mk k) =
      L.extensionQuotientMk k := by
  exact
    L.extensionQuotientMulEquiv.symm_apply_eq.mpr
      (L.extensionQuotientMk_apply k).symm

@[simp]
theorem maximalUnramifiedRestriction_frobenius
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : GaloisSubextension K.field)
    (hUnramified : L.IsUnramified D) :
    maximalUnramifiedExtensionRestriction D K L hUnramified
        (D.frobenius K) =
      L.extensionQuotientMulEquiv.symm
        (D.unramifiedFrobenius K L.field L.below) := by
  let φ : K.field.toSubgroup := Classical.choose
    (D.normalizedDegree_surjective K
      (Multiplicative.ofAdd (1 : ZHat)))
  have hφ : D.normalizedDegree K φ =
      Multiplicative.ofAdd (1 : ZHat) :=
    Classical.choose_spec
      (D.normalizedDegree_surjective K
        (Multiplicative.ofAdd (1 : ZHat)))
  have hmk : (QuotientGroup.mk φ :
      K.field.toSubgroup ⧸ D.fieldInertiaWithin K.field) = D.frobenius K := by
    apply (D.maximalUnramifiedDegreeEquiv K).injective
    rw [D.maximalUnramifiedDegreeEquiv_mk, hφ,
      D.maximalUnramifiedDegreeEquiv_frobenius]
  rw [← hmk, maximalUnramifiedExtensionRestriction_mk D]
  symm
  exact
    L.extensionQuotientMulEquiv.symm_apply_eq.mpr
      (L.extensionQuotientMk_apply φ).symm

def finiteUnramifiedRestriction
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : FiniteGaloisSubextension K.field)
    (hUnramified : L.IsUnramified D) :
    (K.field.toSubgroup ⧸ D.fieldInertiaWithin K.field) →*
      L.extensionQuotient :=
  L.toGaloisExtensionQuotientMulEquiv.symm.toMonoidHom.comp
    (D.maximalUnramifiedExtensionRestriction K L.toGaloisSubextension
      (L.isUnramified_toGaloisSubextension D hUnramified))

@[simp]
theorem finiteUnramifiedRestriction_mk
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : FiniteGaloisSubextension K.field)
    (hUnramified : L.IsUnramified D) (k : K.field.toSubgroup) :
    finiteUnramifiedRestriction D K L hUnramified (QuotientGroup.mk k) =
      L.extensionQuotientMk k := by
  apply L.extensionQuotientMulEquiv.injective
  simp [finiteUnramifiedRestriction,
    maximalUnramifiedExtensionRestriction_mk,
    FiniteGaloisSubextension.toGaloisExtensionQuotientMulEquiv]
  exact L.toGaloisSubextension.extensionQuotientMk_apply k

@[simp]
theorem finiteUnramifiedRestriction_frobenius
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : FiniteGaloisSubextension K.field)
    (hUnramified : L.IsUnramified D) :
    finiteUnramifiedRestriction D K L hUnramified (D.frobenius K) =
      L.extensionQuotientMulEquiv.symm
        (D.unramifiedFrobenius K L.field L.below) := by
  rw [finiteUnramifiedRestriction, MonoidHom.comp_apply,
    maximalUnramifiedRestriction_frobenius]
  apply L.extensionQuotientMulEquiv.injective
  simp [FiniteGaloisSubextension.toGaloisExtensionQuotientMulEquiv]
  exact
    L.toGaloisSubextension.extensionQuotientMulEquiv.apply_symm_apply
      (D.unramifiedFrobenius K L.field L.below)

theorem finiteUnramifiedDegreeHom_killsExtension
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : FiniteGaloisSubextension K.field)
    (hUnramified : L.IsUnramified D) :
    extensionSubgroup K.field L.field L.below ≤
      (((zHatReductionMul
        (L.toFiniteAbstractExtension.degree : ℕ)
        L.toFiniteAbstractExtension.degree.property).comp
        (D.normalizedDegree K)).toMonoidHom).ker := by
  let : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) :=
    L.finite
  intro k hk
  let E := L.toFiniteAbstractExtension
  let ER : FiniteResidueAbstractExtension D :=
    FiniteResidueAbstractExtension.ofInclusion D L.field K L.below
  let n := (E.degree : ℕ)
  let hn : 0 < n := E.degree.property
  have hkL : k.1 ∈ L.field.toSubgroup :=
    (mem_extensionSubgroup_iff K.field L.field L.below k).1 hk
  let l : ER.field.field.toSubgroup :=
    ⟨k.1, by
      simpa [ER, FiniteResidueAbstractExtension.ofInclusion] using hkL⟩
  have hkl : Subgroup.inclusion ER.below l = k := Subtype.ext rfl
  have hd := D.frobeniusRestrictionNaturality_normalizedDegree ER l
  have hERUnramified : ER.toFiniteAbstractExtension.IsUnramified D := by
    simpa [ER, FiniteResidueAbstractExtension.ofInclusion,
      FiniteResidueAbstractExtension.toFiniteAbstractExtension,
      FiniteGaloisSubextension.IsUnramified,
      FiniteGaloisSubextension.toFiniteAbstractExtension] using hUnramified
  have hdegree :
      (ER.toFiniteAbstractExtension.degree : ℕ) = n := by
    change Nat.card ER.toFiniteAbstractExtension.quotient =
      Nat.card E.quotient
    apply Nat.card_congr
    change
      (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) ≃
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below)
    exact Equiv.refl _
  have hresidueDegree : (ER.residueDegree : ℕ) = n := by
    exact
      (ER.toFiniteAbstractExtension.residueDegree_eq_degree_of_isUnramified
        D hERUnramified).trans hdegree
  rw [hresidueDegree] at hd
  have hd' :
      (D.normalizedDegree K (Subgroup.inclusion ER.below l)).toAdd =
        n • (D.normalizedDegree ER.field l).toAdd := by
    change
      (D.normalizedDegree ER.base
        (Subgroup.inclusion ER.below l)).toAdd =
        n • (D.normalizedDegree ER.field l).toAdd
    exact hd
  change zHatReductionMul n hn (D.normalizedDegree K k) = 1
  apply Multiplicative.ext
  change zHatReduction n hn (D.normalizedDegree K k).toAdd = 0
  rw [← hkl, hd', map_nsmul]
  exact ZModModule.char_nsmul_eq_zero n _

def finiteUnramifiedDegreeHom
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : FiniteGaloisSubextension K.field)
    (hUnramified : L.IsUnramified D) :
    L.extensionQuotient →*
      Multiplicative
        (ZMod (L.toFiniteAbstractExtension.degree : ℕ)) :=
  (QuotientGroup.lift (extensionSubgroup K.field L.field L.below)
      (((zHatReductionMul
        (L.toFiniteAbstractExtension.degree : ℕ)
        L.toFiniteAbstractExtension.degree.property).comp
        (D.normalizedDegree K)).toMonoidHom)
      (finiteUnramifiedDegreeHom_killsExtension D K L hUnramified)).comp
    L.extensionQuotientMulEquiv.toMonoidHom

@[simp]
theorem finiteUnramifiedDegreeHom_mk
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : FiniteGaloisSubextension K.field)
    (hUnramified : L.IsUnramified D)
    (k : K.field.toSubgroup) :
    finiteUnramifiedDegreeHom D K L hUnramified
        (L.extensionQuotientMk k) =
      zHatReductionMul
        (L.toFiniteAbstractExtension.degree : ℕ)
        L.toFiniteAbstractExtension.degree.property
        (D.normalizedDegree K k) := by
  exact QuotientGroup.lift_mk' (extensionSubgroup K.field L.field L.below)
    (finiteUnramifiedDegreeHom_killsExtension D K L hUnramified) k

theorem finiteUnramifiedDegreeHom_surjective
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : FiniteGaloisSubextension K.field)
    (hUnramified : L.IsUnramified D) :
    Function.Surjective
      (finiteUnramifiedDegreeHom D K L hUnramified) := by
  intro z
  let E := L.toFiniteAbstractExtension
  let n := (E.degree : ℕ)
  let hn : 0 < n := E.degree.property
  obtain ⟨w, hw⟩ := zHatReduction_surjective n hn z.toAdd
  obtain ⟨k, hk⟩ :=
    D.normalizedDegree_surjective K (Multiplicative.ofAdd w)
  refine ⟨L.extensionQuotientMk k, ?_⟩
  rw [finiteUnramifiedDegreeHom_mk D]
  apply Multiplicative.ext
  change zHatReduction n hn (D.normalizedDegree K k).toAdd = z.toAdd
  rw [hk]
  exact hw

def finiteUnramifiedDegreeEquiv
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : FiniteGaloisSubextension K.field)
    (hUnramified : L.IsUnramified D) :
    L.extensionQuotient ≃*
      Multiplicative (ZMod (L.toFiniteAbstractExtension.degree : ℕ)) := by
  let E := L.toFiniteAbstractExtension
  let n := (E.degree : ℕ)
  let hn : 0 < n := E.degree.property
  letI : NeZero n := ⟨hn.ne'⟩
  letI : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) :=
    L.finite
  apply MulEquiv.ofBijective
    (finiteUnramifiedDegreeHom D K L hUnramified)
  apply (Nat.bijective_iff_surjective_and_card _).2
  refine ⟨finiteUnramifiedDegreeHom_surjective D
    K L hUnramified, ?_⟩
  calc
    Nat.card L.extensionQuotient =
        Nat.card
          (K.field.toSubgroup ⧸
            extensionSubgroup K.field L.field L.below) :=
      Nat.card_congr L.extensionQuotientMulEquiv.toEquiv
    _ =
        (extensionSubgroup K.field L.field L.below).index :=
      (Subgroup.index_eq_card _).symm
    _ = n := by
      change
        (extensionSubgroup E.base E.field E.below).index =
          (E.degree : ℕ)
      exact E.extensionSubgroup_index_eq_degree
    _ = Nat.card (ZMod n) := (Nat.card_zmod n).symm
    _ = Nat.card (Multiplicative (ZMod n)) :=
      (Nat.card_congr Multiplicative.toAdd).symm

theorem finiteUnramifiedDegreeEquiv_restriction
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : FiniteGaloisSubextension K.field)
    (hUnramified : L.IsUnramified D)
    (x : K.field.toSubgroup ⧸ D.fieldInertiaWithin K.field) :
    finiteUnramifiedDegreeEquiv D K L hUnramified
        (finiteUnramifiedRestriction D K L hUnramified x) =
      zHatReductionMul
        (L.toFiniteAbstractExtension.degree : ℕ)
        L.toFiniteAbstractExtension.degree.property
        (D.maximalUnramifiedDegreeEquiv K x) := by
  refine Quotient.inductionOn' x ?_
  intro k
  change finiteUnramifiedDegreeHom D K L hUnramified
      (L.extensionQuotientMk k) = _
  rw [finiteUnramifiedDegreeHom_mk D,
    D.maximalUnramifiedDegreeEquiv_mk]

@[simp]
theorem finiteUnramifiedDegreeEquiv_unramifiedFrobenius
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : FiniteGaloisSubextension K.field)
    (hUnramified : L.IsUnramified D) :
    finiteUnramifiedDegreeEquiv D K L hUnramified
        (L.extensionQuotientMulEquiv.symm
          (D.unramifiedFrobenius K L.field L.below)) =
      Multiplicative.ofAdd
        (1 : ZMod (L.toFiniteAbstractExtension.degree : ℕ)) := by
  rw [← finiteUnramifiedRestriction_frobenius D K L hUnramified,
    finiteUnramifiedDegreeEquiv_restriction D]
  rw [D.maximalUnramifiedDegreeEquiv_frobenius]
  apply Multiplicative.ext
  rfl

def maximalUnramifiedFrobeniusPower
    (D : DegreeData G) (K : FiniteResidueAbstractField D) (z : ZHat) :
    Additive (K.field.toSubgroup ⧸ D.fieldInertiaWithin K.field) :=
  (D.maximalUnramifiedDegreeEquiv K).toAdditive.symm z

@[simp]
theorem maximalUnramifiedFrobeniusPower_one
    (D : DegreeData G) (K : FiniteResidueAbstractField D) :
    maximalUnramifiedFrobeniusPower D K 1 =
      Additive.ofMul (D.frobenius K) := by
  rfl

end DegreeData

end DegreeOnly

section Representation

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
variable {D : DegreeData G} {A : Rep ℤ G}

open DegreeData

namespace ValuationData

theorem canonicalUnramifiedReciprocity_degree_of_generator
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field) :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    ∀ (hUnramified : L.IsUnramified D)
      (r : Additive L.extensionQuotient →+
        FiniteNormQuotient A K.field L.field L.below)
      (_hr : r (Additive.ofMul (D.unramifiedFrobenius
          (K.toFiniteResidueAbstractField D) L.field L.below)) =
        finiteNormClass A K.field L.field L.below (v.chosenPrimeElement K))
      (q : Additive L.extensionQuotient),
    v.canonicalUnramifiedNormQuotientValuation
        L.toFiniteAbstractFieldExtension hUnramified
        (r q) =
      (finiteUnramifiedDegreeEquiv D (K.toFiniteResidueAbstractField D)
        L hUnramified
        q.toMul).toAdd := by
  let : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
  intro hUnramified r hr q
  let KR := K.toFiniteResidueAbstractField D
  let g : Additive L.extensionQuotient :=
    Additive.ofMul (D.unramifiedFrobenius KR L.field L.below)
  let lhs : Additive L.extensionQuotient →+
      ZMod (L.toFiniteAbstractFieldExtension.degree : ℕ) :=
    (v.canonicalUnramifiedNormQuotientValuation
      L.toFiniteAbstractFieldExtension hUnramified).comp r
  let rhs : Additive L.extensionQuotient →+
      ZMod (L.toFiniteAbstractFieldExtension.degree : ℕ) :=
    (finiteUnramifiedDegreeEquiv D
      KR L hUnramified).toAdditive.toAddMonoidHom
  change lhs q = rhs q
  have hgen : lhs g = rhs g := by
    change v.canonicalUnramifiedNormQuotientValuation
        L.toFiniteAbstractFieldExtension hUnramified
        (r g) =
      (finiteUnramifiedDegreeEquiv D KR L hUnramified
        g.toMul).toAdd
    rw [show r g = finiteNormClass A K.field L.field L.below
        (v.chosenPrimeElement K) from hr]
    change v.canonicalUnramifiedValuationHom
      L.toFiniteAbstractFieldExtension
      (v.chosenPrimeElement K) = _
    change v.canonicalValueReduction
        (L.toFiniteAbstractFieldExtension.degree : ℕ)
        _ (v.valuationAt K (v.chosenPrimeElement K)) = _
    exact (congrArg
      (v.canonicalValueReduction (L.toFiniteAbstractFieldExtension.degree : ℕ)
        L.toFiniteAbstractFieldExtension.degree.property)
      (v.valuationAt_chosenPrimeElement K)).trans <|
      (v.canonicalValueReduction_one (L.toFiniteAbstractFieldExtension.degree : ℕ)
        L.toFiniteAbstractFieldExtension.degree.property).trans <|
        congrArg Multiplicative.toAdd
          (finiteUnramifiedDegreeEquiv_unramifiedFrobenius D
            KR L hUnramified).symm
  have hqmem : q ∈ AddSubgroup.zmultiples g := by
    rw [show AddSubgroup.zmultiples g = ⊤ from
      D.unramifiedFrobenius_zmultiples_eq_top
        KR L.field L.below hUnramified]
    trivial
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hqmem
  rw [← hm, map_zsmul, map_zsmul, hgen]

def maximalUnramifiedNormResidueSymbol
    (v : ValuationData D A)
    (K : FiniteAbstractField G) :
    ambientFixedAddSubgroup A K.field →+
      Additive (K.field.toSubgroup ⧸ D.fieldInertiaWithin K.field) :=
  (D.maximalUnramifiedDegreeEquiv
    (K.toFiniteResidueAbstractField D)).toAdditive.symm.toAddMonoidHom.comp
    ((v.valueGroup).subtype.comp (v.valuationAt K))

@[simp]
theorem maximalUnramifiedNormResidue_degree
    (v : ValuationData D A)
    (K : FiniteAbstractField G)
    (a : ambientFixedAddSubgroup A K.field) :
    ((D.maximalUnramifiedDegreeEquiv (K.toFiniteResidueAbstractField D)
      (maximalUnramifiedNormResidueSymbol v K a).toMul).toAdd : ZHat) =
        (v.valuationAt K a : ZHat) := by
  change (D.maximalUnramifiedDegreeEquiv
      (K.toFiniteResidueAbstractField D)).toAdditive
      ((D.maximalUnramifiedDegreeEquiv
        (K.toFiniteResidueAbstractField D)).toAdditive.symm
        ((v.valueGroup).subtype (v.valuationAt K a))) =
    (v.valuationAt K a : ZHat)
  exact (D.maximalUnramifiedDegreeEquiv
    (K.toFiniteResidueAbstractField D)).toAdditive.apply_symm_apply
      ((v.valueGroup).subtype (v.valuationAt K a))

theorem maximalUnramifiedNormResidue_eq_frobeniusPower
    (v : ValuationData D A)
    (K : FiniteAbstractField G)
    (a : ambientFixedAddSubgroup A K.field) :
    maximalUnramifiedNormResidueSymbol v K a =
      maximalUnramifiedFrobeniusPower D (K.toFiniteResidueAbstractField D)
        (v.valuationAt K a : ZHat) := by
  rfl

theorem maximalUnramifiedNormResidueSymbol_finiteDegree
    (v : ValuationData D A)
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field)
    (hUnramified : L.IsUnramified D)
    (a : ambientFixedAddSubgroup A K.field) :
    (finiteUnramifiedDegreeEquiv D (K.toFiniteResidueAbstractField D)
      L hUnramified
      (finiteUnramifiedRestriction D
        (K.toFiniteResidueAbstractField D) L hUnramified
        (maximalUnramifiedNormResidueSymbol v K a).toMul)).toAdd =
      zHatReduction
        (L.toFiniteAbstractFieldExtension.degree : ℕ)
        L.toFiniteAbstractFieldExtension.degree.property
        (v.valuationAt K a : ZHat) := by
  let KR := K.toFiniteResidueAbstractField D
  have h := finiteUnramifiedDegreeEquiv_restriction D
    KR L hUnramified
      (maximalUnramifiedNormResidueSymbol v K a).toMul
  have hv := maximalUnramifiedNormResidue_degree v K a
  exact congrArg Multiplicative.toAdd h |>.trans (by
    change zHatReduction
        (L.toFiniteAbstractFieldExtension.degree : ℕ)
        L.toFiniteAbstractFieldExtension.degree.property
        ((D.maximalUnramifiedDegreeEquiv KR
          (maximalUnramifiedNormResidueSymbol v K a).toMul).toAdd) = _
    rw [hv])

theorem maximalUnramifiedNormResidueSymbol_finiteReciprocity_of_generator
    (v : ValuationData D A) (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field) :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    ∀ (hUnramified : L.IsUnramified D)
      (r : Additive L.extensionQuotient →+
        FiniteNormQuotient A K.field L.field L.below)
      (_hr : r (Additive.ofMul (D.unramifiedFrobenius
          (K.toFiniteResidueAbstractField D) L.field L.below)) =
        finiteNormClass A K.field L.field L.below (v.chosenPrimeElement K))
      (a : ambientFixedAddSubgroup A K.field),
    r (Additive.ofMul
        (finiteUnramifiedRestriction D
          (K.toFiniteResidueAbstractField D) L hUnramified
          (maximalUnramifiedNormResidueSymbol v K a).toMul)) =
      finiteNormClass A K.field L.field L.below a := by
  let : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
  intro hUnramified r hr a
  apply v.canonicalUnramifiedNormQuotientValuation_injective
    hAxiom L.toFiniteAbstractFieldExtension L.normal hUnramified
  rw [canonicalUnramifiedReciprocity_degree_of_generator v
    K L hUnramified r hr]
  change _ = v.canonicalUnramifiedValuationHom
    L.toFiniteAbstractFieldExtension a
  exact maximalUnramifiedNormResidueSymbol_finiteDegree v
    K L hUnramified a

theorem maximalUnramifiedNormResidueSymbol_finiteRestriction_of_generator
    (v : ValuationData D A) (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field) :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    ∀ (hUnramified : L.IsUnramified D)
      (r : Additive L.extensionQuotient →+
        FiniteNormQuotient A K.field L.field L.below)
      (hr : r (Additive.ofMul (D.unramifiedFrobenius
          (K.toFiniteResidueAbstractField D) L.field L.below)) =
        finiteNormClass A K.field L.field L.below (v.chosenPrimeElement K))
      (a : ambientFixedAddSubgroup A K.field),
    (v.unramifiedReciprocity_equiv_of_generator hAxiom K L.field L.below
        hUnramified r hr).symm
        (finiteNormClass A K.field L.field L.below a) =
      Additive.ofMul
        (finiteUnramifiedRestriction D
          (K.toFiniteResidueAbstractField D) L hUnramified
          (maximalUnramifiedNormResidueSymbol v K a).toMul) := by
  let : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
  intro hUnramified r hr a
  apply (v.unramifiedReciprocity_equiv_of_generator hAxiom K L.field L.below
    hUnramified r hr).injective
  rw [AddEquiv.apply_symm_apply]
  exact (maximalUnramifiedNormResidueSymbol_finiteReciprocity_of_generator v hAxiom
    K L hUnramified r hr a).symm

end ValuationData

end Representation

end ClassFormation
end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.CompositumUnramified
section
noncomputable section

namespace HilbertRamification.Dedekind

open NumberField
open scoped NumberField

noncomputable local instance instanceCompositumUnramified1Field :
    CatalanProofSupport.instanceType (@Ideal.Quotient.field) := @Ideal.Quotient.field


theorem inertiaGroup_eq_bot_of_restrictNormal_of_sup_eq_top
    {K M : Type*}
    [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (A B : IntermediateField K M) [Normal K A] [Normal K B]
    (Q : Ideal (𝓞 M))
    (hsup : A ⊔ B = ⊤)
    (hIA :
      inertiaGroup (Q.under (𝓞 A)) Gal(A/K) = ⊥)
    (hIB :
      inertiaGroup (Q.under (𝓞 B)) Gal(B/K) = ⊥) :
    inertiaGroup Q Gal(M/K) = ⊥ := by
  let rA : Gal(M/K) →* Gal(A/K) :=
    AlgEquiv.restrictNormalHom A
  let rB : Gal(M/K) →* Gal(B/K) :=
    AlgEquiv.restrictNormalHom B
  apply le_antisymm
  · intro σ hσ
    have hσA :
        rA σ ∈ inertiaGroup (Q.under (𝓞 A)) Gal(A/K) := by
      rw [mem_inertiaGroup_iff]
      intro x
      change algebraMap (𝓞 A) (𝓞 M) (rA σ • x - x) ∈ Q
      rw [map_sub]
      have hcompat :
          algebraMap (𝓞 A) (𝓞 M) (rA σ • x) =
            σ • algebraMap (𝓞 A) (𝓞 M) x := by
        apply RingOfIntegers.coe_injective
        change algebraMap A M (σ.restrictNormal A x.1) =
          σ (algebraMap A M x.1)
        exact AlgEquiv.restrictNormal_commutes σ A x.1
      rw [hcompat]
      exact (mem_inertiaGroup_iff.mp hσ)
        (algebraMap (𝓞 A) (𝓞 M) x)
    have hσB :
        rB σ ∈ inertiaGroup (Q.under (𝓞 B)) Gal(B/K) := by
      rw [mem_inertiaGroup_iff]
      intro x
      change algebraMap (𝓞 B) (𝓞 M) (rB σ • x - x) ∈ Q
      rw [map_sub]
      have hcompat :
          algebraMap (𝓞 B) (𝓞 M) (rB σ • x) =
            σ • algebraMap (𝓞 B) (𝓞 M) x := by
        apply RingOfIntegers.coe_injective
        change algebraMap B M (σ.restrictNormal B x.1) =
          σ (algebraMap B M x.1)
        exact AlgEquiv.restrictNormal_commutes σ B x.1
      rw [hcompat]
      exact (mem_inertiaGroup_iff.mp hσ)
        (algebraMap (𝓞 B) (𝓞 M) x)
    have hAone : rA σ = 1 := by
      rw [← Subgroup.mem_bot, ← hIA]
      exact hσA
    have hBone : rB σ = 1 := by
      rw [← Subgroup.mem_bot, ← hIB]
      exact hσB
    have hmemA : σ ∈ A.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      calc
        σ x = algebraMap A M ((rA σ) ⟨x, hx⟩) := by
          change σ x =
            algebraMap A M ((σ.restrictNormal A) ⟨x, hx⟩)
          exact (AlgEquiv.restrictNormal_commutes σ A ⟨x, hx⟩).symm
        _ = algebraMap A M ((1 : Gal(A/K)) ⟨x, hx⟩) :=
          congrArg (fun τ : Gal(A/K) ↦ algebraMap A M (τ ⟨x, hx⟩)) hAone
        _ = x := rfl
    have hmemB : σ ∈ B.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      calc
        σ x = algebraMap B M ((rB σ) ⟨x, hx⟩) := by
          change σ x =
            algebraMap B M ((σ.restrictNormal B) ⟨x, hx⟩)
          exact (AlgEquiv.restrictNormal_commutes σ B ⟨x, hx⟩).symm
        _ = algebraMap B M ((1 : Gal(B/K)) ⟨x, hx⟩) :=
          congrArg (fun τ : Gal(B/K) ↦ algebraMap B M (τ ⟨x, hx⟩)) hBone
        _ = x := rfl
    have hmem : σ ∈ (A ⊔ B).fixingSubgroup := by
      rw [IntermediateField.fixingSubgroup_sup]
      exact ⟨hmemA, hmemB⟩
    simpa [hsup] using hmem
  · exact bot_le

theorem inertiaGroup_eq_bot_of_finset_adjoin_eq_top
    {K M : Type*}
    [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (T : Finset M)
    (Q : Ideal (𝓞 M))
    (hnormal :
      ∀ x : M, x ∈ T →
        Normal K (IntermediateField.adjoin K {x}))
    (hI :
      ∀ (x : M) (_ : x ∈ T),
        inertiaGroup
            (Q.under
              (𝓞 (IntermediateField.adjoin K {x})))
            Gal((IntermediateField.adjoin K {x})/K) =
          ⊥)
    (hadjoin :
      IntermediateField.adjoin K (T : Set M) = ⊤) :
    inertiaGroup Q Gal(M/K) = ⊥ := by
  apply le_antisymm
  · intro sigma hsigma
    have hfix :
        ∀ x : M, x ∈ T → sigma x = x := by
      intro x hx
      let B : IntermediateField K M :=
        IntermediateField.adjoin K {x}
      let : Normal K B := hnormal x hx
      let rB : Gal(M/K) →* Gal(B/K) :=
        AlgEquiv.restrictNormalHom B
      have hsigmaB :
          rB sigma ∈
            inertiaGroup (Q.under (𝓞 B)) Gal(B/K) := by
        rw [mem_inertiaGroup_iff]
        intro y
        change
          algebraMap (𝓞 B) (𝓞 M)
              (rB sigma • y - y) ∈ Q
        rw [map_sub]
        have hcompat :
            algebraMap (𝓞 B) (𝓞 M) (rB sigma • y) =
              sigma • algebraMap (𝓞 B) (𝓞 M) y := by
          apply RingOfIntegers.coe_injective
          change
            algebraMap B M
                (sigma.restrictNormal B y.1) =
              sigma (algebraMap B M y.1)
          exact
            AlgEquiv.restrictNormal_commutes sigma B y.1
        rw [hcompat]
        exact
          (mem_inertiaGroup_iff.mp hsigma)
            (algebraMap (𝓞 B) (𝓞 M) y)
      have hsigmaBone : rB sigma = 1 := by
        rw [← Subgroup.mem_bot, ← hI x hx]
        exact hsigmaB
      have hxB : x ∈ B :=
        IntermediateField.subset_adjoin K {x}
          (Set.mem_singleton x)
      calc
        sigma x =
            algebraMap B M
              ((rB sigma) ⟨x, hxB⟩) := by
          change
            sigma x =
              algebraMap B M
                (sigma.restrictNormal B ⟨x, hxB⟩)
          exact
            (AlgEquiv.restrictNormal_commutes
              sigma B ⟨x, hxB⟩).symm
        _ =
            algebraMap B M
              ((1 : Gal(B/K)) ⟨x, hxB⟩) :=
          congrArg
            (fun tau : Gal(B/K) =>
              algebraMap B M (tau ⟨x, hxB⟩))
            hsigmaBone
        _ = x := rfl
    have hmem :
        sigma ∈
          (IntermediateField.adjoin K
            (T : Set M)).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
          exact hfix x hx
      | algebraMap a =>
          exact sigma.commutes a
      | add x y hx hy ihx ihy =>
          rw [map_add, ihx, ihy]
      | inv x hx ihx =>
          rw [map_inv₀, ihx]
      | mul x y hx hy ihx ihy =>
          rw [map_mul, ihx, ihy]
    simpa [hadjoin] using hmem
  · exact bot_le

theorem inertiaGroup_eq_bot_of_ramificationIdx_eq_one
    {K M : Type*}
    [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (p : Ideal (𝓞 K)) (P : Ideal (𝓞 M))
    [p.IsPrime] [P.IsPrime] [P.IsMaximal] [P.LiesOver p]
    (hp0 : p ≠ ⊥)
    (he : P.ramificationIdx (𝓞 K) = 1) :
    inertiaGroup P Gal(M/K) = ⊥ := by
  let : p.IsMaximal :=
    (inferInstance : p.IsPrime).isMaximal hp0
  let : Finite ((𝓞 K) ⧸ p) :=
    Ideal.finiteQuotientOfFreeOfNeBot p hp0
  let : PerfectField ((𝓞 K) ⧸ p) :=
    PerfectField.ofFinite
  let : Algebra.IsSeparable
      ((𝓞 K) ⧸ p) ((𝓞 M) ⧸ P) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  rw [← Subgroup.card_eq_one,
    inertia_card_eq_ramificationIdx
      (A := 𝓞 K) (B := 𝓞 M) p P Gal(M/K) hp0]
  exact he

theorem inertiaGroup_eq_bot_of_isUnramifiedAt
    {K M : Type*}
    [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (P : Ideal (𝓞 M)) [P.IsPrime] [P.IsMaximal]
    (hunram : Algebra.IsUnramifiedAt (𝓞 K) P) :
    inertiaGroup P Gal(M/K) = ⊥ := by
  let p : Ideal (𝓞 K) := P.under (𝓞 K)
  let : p.IsPrime := inferInstance
  let : P.LiesOver p := ⟨rfl⟩
  have hP0 : P ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField
      (M := P) inferInstance (RingOfIntegers.not_isField M)
  have hp0 : p ≠ ⊥ :=
    Ideal.under_ne_bot (𝓞 K) hP0
  let : Algebra.IsUnramifiedAt (𝓞 K) P := hunram
  apply inertiaGroup_eq_bot_of_ramificationIdx_eq_one
    (K := K) (M := M) p P hp0
  exact Ideal.ramificationIdx_eq_one P (𝓞 K)

theorem isUnramifiedAt_of_inertiaGroup_eq_bot
    {K M : Type*}
    [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (P : Ideal (𝓞 M)) [P.IsPrime] [P.IsMaximal]
    (hI : inertiaGroup P Gal(M/K) = ⊥) :
    Algebra.IsUnramifiedAt (𝓞 K) P := by
  let p : Ideal (𝓞 K) := P.under (𝓞 K)
  let : p.IsPrime := inferInstance
  let : P.LiesOver p := ⟨rfl⟩
  have hP0 : P ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField
      (M := P) inferInstance (RingOfIntegers.not_isField M)
  have hp0 : p ≠ ⊥ :=
    Ideal.under_ne_bot (𝓞 K) hP0
  let : p.IsMaximal :=
    (inferInstance : p.IsPrime).isMaximal hp0
  let : Finite ((𝓞 K) ⧸ p) :=
    Ideal.finiteQuotientOfFreeOfNeBot p hp0
  let : PerfectField ((𝓞 K) ⧸ p) :=
    PerfectField.ofFinite
  let : Algebra.IsSeparable
      ((𝓞 K) ⧸ p) ((𝓞 M) ⧸ P) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have he :
      P.ramificationIdx (𝓞 K) = 1 := by
    rw [← inertia_card_eq_ramificationIdx
      (A := 𝓞 K) (B := 𝓞 M)
      p P Gal(M/K) hp0, hI]
    simp
  exact Ideal.ramificationIdx_eq_one_iff.mp he

theorem inertiaGroup_eq_bot_of_ramificationIdx_eq_one_int
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (p : Ideal ℤ) (P : Ideal (𝓞 K))
    [p.IsPrime] [P.IsPrime] [P.IsMaximal] [P.LiesOver p]
    (hp0 : p ≠ ⊥)
    (he : P.ramificationIdx ℤ = 1) :
    inertiaGroup P Gal(K/ℚ) = ⊥ := by
  let : p.IsMaximal :=
    (inferInstance : p.IsPrime).isMaximal hp0
  let : Finite (ℤ ⧸ p) :=
    Ideal.finiteQuotientOfFreeOfNeBot p hp0
  let : PerfectField (ℤ ⧸ p) := PerfectField.ofFinite
  let : Algebra.IsSeparable (ℤ ⧸ p) ((𝓞 K) ⧸ P) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  rw [← Subgroup.card_eq_one,
    inertia_card_eq_ramificationIdx
      (A := ℤ) (B := 𝓞 K) p P Gal(K/ℚ) hp0]
  exact he

theorem isUnramifiedAt_int_of_inertiaGroup_eq_bot
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.IsMaximal]
    (hI : inertiaGroup P Gal(K/ℚ) = ⊥) :
    Algebra.IsUnramifiedAt ℤ P := by
  let p : Ideal ℤ := P.under ℤ
  let : p.IsPrime := inferInstance
  let : P.LiesOver p := ⟨rfl⟩
  have hP0 : P ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField
      (M := P) inferInstance (RingOfIntegers.not_isField K)
  have hp0 : p ≠ ⊥ := Ideal.under_ne_bot ℤ hP0
  let : p.IsMaximal :=
    (inferInstance : p.IsPrime).isMaximal hp0
  let : Finite (ℤ ⧸ p) :=
    Ideal.finiteQuotientOfFreeOfNeBot p hp0
  let : PerfectField (ℤ ⧸ p) := PerfectField.ofFinite
  let : Algebra.IsSeparable (ℤ ⧸ p) ((𝓞 K) ⧸ P) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have he :
      P.ramificationIdx ℤ = 1 := by
    rw [← inertia_card_eq_ramificationIdx
      (A := ℤ) (B := 𝓞 K) p P Gal(K/ℚ) hp0, hI]
    simp
  exact Ideal.ramificationIdx_eq_one_iff.mp he

end HilbertRamification.Dedekind
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.OnePlaceNormKernel
section
open scoped NumberField TensorProduct
open NumberField IsDedekindDomain
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

def ideleNormSubgroup :
    Subgroup (IdeleGroup K) :=
  (RelativeIdeleGroup.norm K L).range

abbrev IdeleNormQuotient :=
  IdeleGroup K ⧸ ideleNormSubgroup (K := K) (L := L)

def ideleNormClass :
    IdeleGroup K →* IdeleNormQuotient (K := K) (L := L) :=
  QuotientGroup.mk' (ideleNormSubgroup (K := K) (L := L))

omit [NumberField L] [IsGalois K L] in

theorem norm_relativeInfinitePlaceIdele
    (v : InfinitePlace K)
    (z : (v.Completion ⊗[K] L)ˣ) :
    RelativeIdeleGroup.norm K L
        (relativeInfinitePlaceIdele
          (K := K) (L := L) v z) =
      infinitePlaceIdele v
        (infiniteTensorDetNorm
          (K := K) (L := L) v z) := by
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext w
    change
      IdeleGroup.infiniteComponent w
          (RelativeIdeleGroup.norm K L
            (relativeInfinitePlaceIdele
              (K := K) (L := L) v z)) =
        IdeleGroup.infiniteComponent w
          (infinitePlaceIdele v
            (infiniteTensorDetNorm
              (K := K) (L := L) v z))
    by_cases hw : w = v
    · subst w
      rw [RelativeIdeleGroup.infiniteComponent_norm,
        relativeInfinitePlaceIdele_infiniteComponent_same,
        infinitePlaceIdele_infiniteComponent_same]
      rfl
    · rw [RelativeIdeleGroup.infiniteComponent_norm,
        relativeInfinitePlaceIdele_infiniteComponent_of_ne
          v w z hw,
        map_one,
        infinitePlaceIdele_infiniteComponent_of_ne
          v w
          (infiniteTensorDetNorm
            (K := K) (L := L) v z) hw]
  · apply RestrictedProduct.ext
    intro w
    change
      IdeleGroup.finiteComponent w
          (RelativeIdeleGroup.norm K L
            (relativeInfinitePlaceIdele
              (K := K) (L := L) v z)) =
        IdeleGroup.finiteComponent w
          (infinitePlaceIdele v
            (infiniteTensorDetNorm
              (K := K) (L := L) v z))
    rw [RelativeIdeleGroup.finiteComponent_norm,
      relativeInfinitePlaceIdele_finiteComponent,
      map_one,
      infinitePlaceIdele_finiteComponent]

omit [NumberField L] [IsGalois K L] in

theorem infinitePlaceIdele_mem_ideleNormSubgroup_iff
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    infinitePlaceIdele v x ∈
        ideleNormSubgroup (K := K) (L := L) ↔
      x ∈ infiniteTensorNormSubgroup
        (K := K) (L := L) v := by
  constructor
  · rintro ⟨a, ha⟩
    refine
      ⟨RelativeIdeleGroup.infiniteComponent
          (K := K) (L := L) v a, ?_⟩
    have hcomponent :=
      congrArg (IdeleGroup.infiniteComponent v) ha
    rw [RelativeIdeleGroup.infiniteComponent_norm,
      infinitePlaceIdele_infiniteComponent_same] at hcomponent
    exact hcomponent
  · rintro ⟨z, rfl⟩
    exact
      ⟨relativeInfinitePlaceIdele
          (K := K) (L := L) v z,
        norm_relativeInfinitePlaceIdele
          (K := K) (L := L) v z⟩

omit [NumberField L] [IsGalois K L] in

theorem ideleNormClass_comp_infinitePlaceIdele_ker
    (v : InfinitePlace K) :
    ((ideleNormClass (K := K) (L := L)).comp
        (infinitePlaceIdele v)).ker =
      infiniteTensorNormSubgroup
        (K := K) (L := L) v := by
  ext x
  change
    QuotientGroup.mk'
        (ideleNormSubgroup (K := K) (L := L))
        (infinitePlaceIdele v x) = 1 ↔
      x ∈ infiniteTensorNormSubgroup
        (K := K) (L := L) v
  exact
    (QuotientGroup.eq_one_iff
      (infinitePlaceIdele v x)).trans
      (infinitePlaceIdele_mem_ideleNormSubgroup_iff
        (K := K) (L := L) v x)

omit [NumberField L] [IsGalois K L] in

theorem norm_relativeFinitePlaceIdele
    (v : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K ⊗[K] L)ˣ) :
    RelativeIdeleGroup.norm K L
        (relativeFinitePlaceIdele (K := K) (L := L) v z) =
      finitePlaceIdele v
        (localTensorNorm (K := K) (L := L) v z) := by
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext w
    change
      IdeleGroup.infiniteComponent w
          (RelativeIdeleGroup.norm K L
            (relativeFinitePlaceIdele
              (K := K) (L := L) v z)) =
        IdeleGroup.infiniteComponent w
          (finitePlaceIdele v
            (localTensorNorm (K := K) (L := L) v z))
    rw [RelativeIdeleGroup.infiniteComponent_norm,
      relativeFinitePlaceIdele_infiniteComponent,
      map_one, finitePlaceIdele_infiniteComponent]
  · apply RestrictedProduct.ext
    intro w
    change
      IdeleGroup.finiteComponent w
          (RelativeIdeleGroup.norm K L
            (relativeFinitePlaceIdele
              (K := K) (L := L) v z)) =
        IdeleGroup.finiteComponent w
          (finitePlaceIdele v
            (localTensorNorm (K := K) (L := L) v z))
    by_cases hw : w = v
    · subst w
      rw [RelativeIdeleGroup.finiteComponent_norm,
        relativeFinitePlaceIdele_finiteComponent_same,
        finitePlaceIdele_finiteComponent_same]
    · rw [RelativeIdeleGroup.finiteComponent_norm,
        relativeFinitePlaceIdele_finiteComponent_of_ne v w z hw,
        map_one,
        finitePlaceIdele_finiteComponent_of_ne v w
          (localTensorNorm (K := K) (L := L) v z) hw]

omit [NumberField L] [IsGalois K L] in

theorem finitePlaceIdele_mem_ideleNormSubgroup_iff
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    finitePlaceIdele v x ∈
        ideleNormSubgroup (K := K) (L := L) ↔
      x ∈ (localTensorNorm (K := K) (L := L) v).range := by
  constructor
  · rintro ⟨a, ha⟩
    refine
      ⟨RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) v a, ?_⟩
    have hcomponent :=
      congrArg (IdeleGroup.finiteComponent v) ha
    rw [RelativeIdeleGroup.finiteComponent_norm,
      finitePlaceIdele_finiteComponent_same] at hcomponent
    exact hcomponent
  · rintro ⟨z, rfl⟩
    exact
      ⟨relativeFinitePlaceIdele
          (K := K) (L := L) v z,
        norm_relativeFinitePlaceIdele
          (K := K) (L := L) v z⟩

omit [NumberField L] in

theorem finitePlaceIdele_mem_ideleNormSubgroup_iff_chosenLocalNorm
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    finitePlaceIdele v x ∈
        ideleNormSubgroup (K := K) (L := L) ↔
      x ∈ chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v := by
  rw [finitePlaceIdele_mem_ideleNormSubgroup_iff
    (K := K) (L := L)]
  exact SetLike.ext_iff.mp
    (finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
      (K := K) (L := L) v) x

theorem finitePlaceIdeleClass_mem_ideleClassNorm_range_of_mem_chosenLocalNorm
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ)
    (hx :
      x ∈ chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v) :
    IdeleGroup.finitePlaceIdeleClass v x ∈
      (OrdinaryIdeleClass.normToBase K L).range := by
  have hnorm :
      IdeleGroup.finitePlaceIdele v x ∈
        ideleNormSubgroup (K := K) (L := L) :=
    (finitePlaceIdele_mem_ideleNormSubgroup_iff_chosenLocalNorm
      (K := K) (L := L) v x).2 hx
  obtain ⟨z, hz⟩ := hnorm
  refine
    ⟨QuotientGroup.mk'
        (IdeleGroup.principalSubgroup L)
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z), ?_⟩
  change
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (IdeleGroup.norm K L
          (relativeIdeleBaseChangeMulEquiv
            (K := K) (L := L) z)) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (IdeleGroup.finitePlaceIdele v x)
  rw [IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv, hz]

omit [NumberField L] in

theorem ideleNormClass_comp_finitePlaceIdele_ker
    (v : HeightOneSpectrum (𝓞 K)) :
    ((ideleNormClass (K := K) (L := L)).comp
        (finitePlaceIdele v)).ker =
      chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v := by
  ext x
  change
    ideleNormClass (K := K) (L := L)
        (finitePlaceIdele v x) = 1 ↔
      x ∈ chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v
  change
    QuotientGroup.mk'
        (ideleNormSubgroup (K := K) (L := L))
        (finitePlaceIdele v x) = 1 ↔
      x ∈ chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v
  constructor
  · intro hx
    have hmem :
        finitePlaceIdele v x ∈
          ideleNormSubgroup (K := K) (L := L) :=
      (QuotientGroup.eq_one_iff
        (N := ideleNormSubgroup (K := K) (L := L))
        (x := finitePlaceIdele v x)).mp hx
    exact
      (finitePlaceIdele_mem_ideleNormSubgroup_iff_chosenLocalNorm
        (K := K) (L := L) v x).mp hmem
  · intro hx
    apply
      (QuotientGroup.eq_one_iff
        (N := ideleNormSubgroup (K := K) (L := L))
        (x := finitePlaceIdele v x)).mpr
    exact
      (finitePlaceIdele_mem_ideleNormSubgroup_iff_chosenLocalNorm
        (K := K) (L := L) v x).mpr hx

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.LubinTate.FiniteLevel.StandardLocalField
section
noncomputable section

open scoped ValuativeRel

namespace LubinTate

open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open LocalFieldTheory.IsNonarchimedeanLocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

noncomputable def standardLocalField : LocalField K where
  toCompleteDVF := LocalFieldTheory.localCompleteDVF K
  residueFinite := by
    change Finite 𝓀[K]
    infer_instance

@[simp]
theorem standardLocalField_toCompleteDVF :
    (standardLocalField K).toCompleteDVF =
      LocalFieldTheory.localCompleteDVF K :=
  rfl

theorem standardLocalField_valuation_eq :
    (standardLocalField K).valuation =
      ValuativeRel.valuation K := by
  unfold standardLocalField
  unfold LocalFieldTheory.localCompleteDVF
  unfold ValuationTheory.Valuations.completeDVFOfCompleteValuedField
  rfl

@[simp]
theorem standardLocalField_residueField_natCard :
    Nat.card (standardLocalField K).residueField =
      Nat.card 𝓀[K] :=
  rfl

noncomputable def standardLocalFieldIntegerEquiv :
    𝒪[K] ≃+* (standardLocalField K).valuationSubring where
  toFun x := ⟨x, by
    change (standardLocalField K).valuation (x : K) ≤ 1
    rw [standardLocalField_valuation_eq]
    exact x.property⟩
  invFun x := ⟨x, by
    change ValuativeRel.valuation K (x : K) ≤ 1
    rw [← standardLocalField_valuation_eq]
    exact x.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl

@[simp]
theorem standardLocalFieldIntegerEquiv_apply_coe (x : 𝒪[K]) :
    (((standardLocalFieldIntegerEquiv K x :
      (standardLocalField K).valuationSubring)) : K) =
      (x : K) :=
  rfl

@[simp]
theorem standardLocalFieldIntegerEquiv_symm_apply_coe
    (x : (standardLocalField K).valuationSubring) :
    ((((standardLocalFieldIntegerEquiv K).symm x : 𝒪[K])) : K) =
      (x : K) :=
  rfl

theorem standardLocalFieldIntegerEquiv_map_maximalIdeal :
    Ideal.map (standardLocalFieldIntegerEquiv K).toRingHom
        (𝓂[K] : Ideal 𝒪[K]) =
      (standardLocalField K).maximalIdeal := by
  let e := standardLocalFieldIntegerEquiv K
  change
    Ideal.map e.toRingHom (IsLocalRing.maximalIdeal 𝒪[K]) =
      IsLocalRing.maximalIdeal (standardLocalField K).valuationSubring
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change e x ∈
      IsLocalRing.maximalIdeal (standardLocalField K).valuationSubring
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    intro h
    have h' := h.map e.symm.toRingHom
    exact hx (by simpa using h')
  · intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    apply Ideal.mem_map_of_mem
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
    intro h
    exact hy (h.map e.toRingHom)

theorem standardLocalFieldIntegerEquiv_map_maximalIdeal_pow (n : ℕ) :
    Ideal.map (standardLocalFieldIntegerEquiv K).toRingHom
        ((𝓂[K] : Ideal 𝒪[K]) ^ n) =
      (standardLocalField K).maximalIdeal ^ n := by
  rw [Ideal.map_pow,
    standardLocalFieldIntegerEquiv_map_maximalIdeal]

theorem standardLocalFieldIntegerEquiv_mem_maximalIdeal_pow_iff
    (n : ℕ) (x : 𝒪[K]) :
    standardLocalFieldIntegerEquiv K x ∈
        (standardLocalField K).maximalIdeal ^ n ↔
      x ∈ (𝓂[K] : Ideal 𝒪[K]) ^ n := by
  rw [← standardLocalFieldIntegerEquiv_map_maximalIdeal_pow K n]
  constructor
  · intro hx
    rcases
        (Ideal.mem_map_iff_of_surjective
          (standardLocalFieldIntegerEquiv K).toRingHom
          (standardLocalFieldIntegerEquiv K).surjective).1 hx with
      ⟨y, hy, hey⟩
    exact (standardLocalFieldIntegerEquiv K).injective hey ▸ hy
  · exact
      Ideal.mem_map_of_mem
        (standardLocalFieldIntegerEquiv K).toRingHom

noncomputable def standardLocalFieldIntegerUnitsEquiv :
    𝒪[K]ˣ ≃*
      (standardLocalField K).valuationSubringˣ :=
  Units.mapEquiv
    (standardLocalFieldIntegerEquiv K).toMulEquiv

@[simp]
theorem standardLocalFieldIntegerUnitsEquiv_apply_coe (u : 𝒪[K]ˣ) :
    ((((standardLocalFieldIntegerUnitsEquiv K u :
      (standardLocalField K).valuationSubringˣ) :
        (standardLocalField K).valuationSubring)) : K) =
      (((u : 𝒪[K]ˣ) : 𝒪[K]) : K) :=
  rfl

theorem
    standardLocalFieldIntegerUnitsEquiv_mem_higherPrincipalUnitGroup_iff
    (n : ℕ) (u : 𝒪[K]ˣ) :
    standardLocalFieldIntegerUnitsEquiv K u ∈
        higherPrincipalUnitGroup
          (standardLocalField K).toCompleteDVF n ↔
      u ∈ principalUnits K n := by
  let F := standardLocalField K
  let e := standardLocalFieldIntegerEquiv K
  rw [higherPrincipalUnitGroup.mem_iff,
    mem_principalUnits_iff]
  change
    e (u : 𝒪[K]) - 1 ∈ F.maximalIdeal ^ n ↔
      (u : 𝒪[K]) - 1 ∈ (𝓂[K] : Ideal 𝒪[K]) ^ n
  have h :=
    standardLocalFieldIntegerEquiv_mem_maximalIdeal_pow_iff
      K n ((u : 𝒪[K]) - 1)
  simpa only [e, map_sub, map_one] using h

theorem standardLocalFieldHigherPrincipalUnitGroup_map_eq_principalUnits
    (n : ℕ) :
    (higherPrincipalUnitGroup
        (standardLocalField K).toCompleteDVF n).map
        (standardLocalFieldIntegerUnitsEquiv K).symm.toMonoidHom =
      principalUnits K n := by
  let e := standardLocalFieldIntegerUnitsEquiv K
  ext u
  constructor
  · rintro ⟨a, ha, rfl⟩
    change a ∈
      higherPrincipalUnitGroup
        (standardLocalField K).toCompleteDVF n at ha
    exact
      (standardLocalFieldIntegerUnitsEquiv_mem_higherPrincipalUnitGroup_iff
        K n (e.symm a)).1
        (by simpa only [e, MulEquiv.apply_symm_apply] using ha)
  · intro hu
    have heu :
        e u ∈ higherPrincipalUnitGroup
          (standardLocalField K).toCompleteDVF n :=
      (standardLocalFieldIntegerUnitsEquiv_mem_higherPrincipalUnitGroup_iff
        K n u).2 hu
    exact ⟨e u, heu, e.symm_apply_apply u⟩

noncomputable def standardLocalFieldValuationUnitsToFieldUnits :
    (standardLocalField K).valuationSubringˣ →* Kˣ :=
  (integerUnitsToFieldUnits K).comp
    (standardLocalFieldIntegerUnitsEquiv K).symm.toMonoidHom

@[simp]
theorem standardLocalFieldValuationUnitsToFieldUnits_apply_coe
    (u : (standardLocalField K).valuationSubringˣ) :
    ((standardLocalFieldValuationUnitsToFieldUnits K u : Kˣ) : K) =
      (((u : (standardLocalField K).valuationSubringˣ) :
        (standardLocalField K).valuationSubring) : K) :=
  rfl

theorem standardLocalFieldHigherPrincipalUnitGroup_map_eq_fieldPrincipalUnits
    (n : ℕ) :
    (higherPrincipalUnitGroup
        (standardLocalField K).toCompleteDVF n).map
        (standardLocalFieldValuationUnitsToFieldUnits K) =
      LocalFieldTheory.fieldPrincipalUnits K n := by
  change
    (higherPrincipalUnitGroup
        (standardLocalField K).toCompleteDVF n).map
        ((integerUnitsToFieldUnits K).comp
          (standardLocalFieldIntegerUnitsEquiv K).symm.toMonoidHom) =
      (principalUnits K n).map (integerUnitsToFieldUnits K)
  rw [← Subgroup.map_map,
    standardLocalFieldHigherPrincipalUnitGroup_map_eq_principalUnits]

theorem
    standardLocalFieldValuationUnit_mem_fieldPrincipalUnits_iff_mem_higher
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    standardLocalFieldValuationUnitsToFieldUnits K u ∈
        LocalFieldTheory.fieldPrincipalUnits K n ↔
      u ∈ higherPrincipalUnitGroup
        (standardLocalField K).toCompleteDVF n := by
  let e := standardLocalFieldIntegerUnitsEquiv K
  change
    integerUnitsToFieldUnits K (e.symm u) ∈
        (principalUnits K n).map (integerUnitsToFieldUnits K) ↔
      u ∈ higherPrincipalUnitGroup
        (standardLocalField K).toCompleteDVF n
  rw [Subgroup.mem_map_iff_mem
    (integerUnitsToFieldUnits_injective K)]
  simpa only [e, MulEquiv.apply_symm_apply] using
    (standardLocalFieldIntegerUnitsEquiv_mem_higherPrincipalUnitGroup_iff
      K n (e.symm u)).symm

noncomputable def standardLocalFieldUniformizer :
    (standardLocalField K).valuationSubring :=
  standardLocalFieldIntegerEquiv K
    (chosenIntegerRingUniformizer K)

@[simp]
theorem standardLocalFieldUniformizer_coe :
    ((standardLocalFieldUniformizer K :
      (standardLocalField K).valuationSubring) : K) =
      ((chosenIntegerRingUniformizer K : 𝒪[K]) : K) :=
  rfl

theorem standardLocalFieldUniformizer_isUniformizer :
    (standardLocalField K).valuation.IsUniformizer
      (standardLocalFieldUniformizer K : K) := by
  have hirr :
      Irreducible (standardLocalFieldUniformizer K) :=
    (chosenIntegerRingUniformizer_irreducible K).map
      (standardLocalFieldIntegerEquiv K)
  exact
    Valuation.isUniformizer_of_maximalIdeal_eq_span
      (v := (standardLocalField K).valuation)
      hirr.maximalIdeal_eq

end LubinTate

end
end


-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.MaximalUnramifiedReciprocity
section
noncomputable section

namespace ClassFormation

open ClassFormation CyclicCohomology KummerTheory

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
variable {D : DegreeData G} {A : Rep ℤ G}

namespace ValuationData

theorem maximalUnramifiedNormResidueSymbol_finiteRestriction
    (v : ValuationData D A) (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field)
    (hUnramified : L.IsUnramified D) :
    letI : Finite (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
    ∀ a : ambientFixedAddSubgroup A K.field,
    Additive.ofMul
        (DegreeData.finiteUnramifiedRestriction D
          (K.toFiniteResidueAbstractField D) L hUnramified
          (maximalUnramifiedNormResidueSymbol v K a).toMul) =
      (v.unramifiedReciprocityEquiv hAxiom
        K L.field L.below hUnramified).symm
        (finiteNormClass A K.field L.field L.below a) := by
  let : Finite (K.field.toSubgroup ⧸
      extensionSubgroup K.field L.field L.below) := L.finite
  intro a
  exact (maximalUnramifiedNormResidueSymbol_finiteRestriction_of_generator v hAxiom
    K L hUnramified
      (D.finiteReciprocityHom A v hAxiom K L.field L.below)
      (v.unramifiedReciprocity_frobenius_image hAxiom
        K L.field L.below hUnramified) a).symm

theorem normResidueSymbol_finiteNormClass_eq_maximalUnramifiedRestriction
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field)
    (hUnramified : L.IsUnramified D)
    (a : ambientFixedAddSubgroup A K.field) :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    D.normResidueSymbol A v hcf K L
        (finiteNormClass A K.field L.field L.below a) =
      Additive.ofMul
        (Group.Abelianization.of
          (DegreeData.finiteUnramifiedRestriction D
            (K.toFiniteResidueAbstractField D) L hUnramified
            (maximalUnramifiedNormResidueSymbol v K a).toMul)) := by
  let : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
  let hAxiom :=
    v.classFieldAxiom_implies_unramifiedUnitCohomology hcf
  let q :=
    DegreeData.finiteUnramifiedRestriction D
      (K.toFiniteResidueAbstractField D) L hUnramified
      (maximalUnramifiedNormResidueSymbol v K a).toMul
  have hrestriction :=
    maximalUnramifiedNormResidueSymbol_finiteRestriction
      v hAxiom K L hUnramified a
  have hreciprocity :
      v.unramifiedReciprocityEquiv hAxiom
          K L.field L.below hUnramified
          (Additive.ofMul q) =
        finiteNormClass A K.field L.field L.below a := by
    calc
      _ =
          v.unramifiedReciprocityEquiv hAxiom
            K L.field L.below hUnramified
            ((v.unramifiedReciprocityEquiv hAxiom
              K L.field L.below hUnramified).symm
              (finiteNormClass A K.field L.field L.below a)) :=
        congrArg
          (v.unramifiedReciprocityEquiv hAxiom
            K L.field L.below hUnramified)
          hrestriction
      _ = _ :=
        (v.unramifiedReciprocityEquiv hAxiom
          K L.field L.below hUnramified).apply_symm_apply _
  have hfinite : D.finiteReciprocityHom A v hAxiom K L.field L.below
        (Additive.ofMul q) = finiteNormClass A K.field L.field L.below a :=
    (v.unramifiedReciprocityEquiv_apply hAxiom K L.field L.below hUnramified
      (Additive.ofMul q)).symm.trans hreciprocity
  exact (congrArg (D.normResidueSymbol A v hcf K L) hfinite.symm).trans
    (D.normResidueSymbol_finiteReciprocityHom A v hcf K L q)

end ValuationData

end ClassFormation
end
end


-- ClassFieldTheory.KummerTheory.Concrete.SUnitKummerUnramified
section
open scoped NumberField Classical
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open HilbertRamification
open HilbertRamification.Dedekind

noncomputable section

namespace KummerTheory

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in

noncomputable def adjoinSubtypeEquivAmbientAdjoin
    {Omega : Type} [Field Omega] [Algebra K Omega]
    (E : IntermediateField K Omega) (x : E) :
    IntermediateField.adjoin K {x} ≃ₐ[K]
      IntermediateField.adjoin K {(x : Omega)} := by
  exact
    (IntermediateField.equivMap
        (IntermediateField.adjoin K {x}) E.val).trans
      (IntermediateField.equivOfEq
        (by
          rw [IntermediateField.adjoin_map,
            Set.image_singleton]
          rfl))

omit [NumberField K] in

theorem adjoin_subtype_eq_of_adjoin_ambient_eq
    {Omega : Type} [Field Omega] [Algebra K Omega]
    (E : IntermediateField K Omega) (x y : E)
    (h :
      IntermediateField.adjoin K {(x : Omega)} =
        IntermediateField.adjoin K {(y : Omega)}) :
    IntermediateField.adjoin K {x} =
      IntermediateField.adjoin K {y} := by
  apply IntermediateField.map_injective E.val
  calc
    (IntermediateField.adjoin K {x}).map E.val =
        IntermediateField.adjoin K {E.val x} := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
    _ = IntermediateField.adjoin K {E.val y} := h
    _ = (IntermediateField.adjoin K {y}).map E.val := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]

omit [NumberField K] in

theorem adjoin_rootUnit_eq_chosenSimpleKummerExtension
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (b : Kˣ) (alpha : (SeparableClosure K)ˣ)
    (halpha :
      alpha ^ (n : ℕ) =
        Units.map
          (algebraMap K (SeparableClosure K)).toMonoidHom b) :
    IntermediateField.adjoin K
        {(alpha : SeparableClosure K)} =
      chosenSimpleKummerExtension K n hn b := by
  let E := chosenSimpleKummerExtension K n hn b
  have hbE :
      b ∈
        finiteKummerRadicalSubgroup
          (K := K) (L := E) n := by
    exact
      ⟨chosenSimpleKummerRootUnit K n hn b,
        chosenSimpleKummerRootUnit_pow K n hn b⟩
  have halphaRoot :
      (alpha : SeparableClosure K) ∈
        kummerRootSet
          (K := K) (Omega := SeparableClosure K) n
          (finiteKummerRadicalSubgroup
            (K := K) (L := E) n) := by
    refine ⟨⟨b, hbE⟩, ?_⟩
    simpa using congrArg Units.val halpha
  have halphaE : (alpha : SeparableClosure K) ∈ E :=
    kummerRootSet_finiteKummerRadicalSubgroup_le
      E n hmu halphaRoot
  let R :=
    IntermediateField.adjoin K
      {(alpha : SeparableClosure K)}
  let alphaR : Rˣ :=
    Units.mk0
      ⟨(alpha : SeparableClosure K),
        IntermediateField.subset_adjoin K
          {(alpha : SeparableClosure K)}
          (Set.mem_singleton (alpha : SeparableClosure K))⟩
      (by
        intro hzero
        apply alpha.ne_zero
        exact congrArg Subtype.val hzero)
  have hbR :
      b ∈
        finiteKummerRadicalSubgroup
          (K := K) (L := R) n := by
    refine ⟨alphaR, ?_⟩
    apply Units.ext
    apply Subtype.ext
    simpa [alphaR] using congrArg Units.val halpha
  have hchosenRoot :
      chosenSimpleKummerRoot K n hn b ∈
        kummerRootSet
          (K := K) (Omega := SeparableClosure K) n
          (finiteKummerRadicalSubgroup
            (K := K) (L := R) n) := by
    exact
      ⟨⟨b, hbR⟩,
        chosenSimpleKummerRoot_pow K n hn b⟩
  have hchosenRootR :
      chosenSimpleKummerRoot K n hn b ∈ R :=
    kummerRootSet_finiteKummerRadicalSubgroup_le
      R n hmu hchosenRoot
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact halphaE
  · change
      IntermediateField.adjoin K
          {chosenSimpleKummerRoot K n hn b} ≤ R
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact hchosenRootR

theorem exists_sUnit_chosenSimpleKummerExtension_eq_adjoin_of_mem_fullRootSet
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {beta : SeparableClosure K}
    (hbeta :
      beta ∈
        kummerRootSet
          (K := K) (Omega := SeparableClosure K) n
          (fullSUnitKummerSubgroup (K := K) n S).1) :
    ∃ u : SUnitGroup (K := K) S,
      IntermediateField.adjoin K {beta} =
        chosenSimpleKummerExtension K n hn u.1 := by
  obtain ⟨u, alpha, halpha, hadjoin⟩ :=
    exists_sUnitRoot_adjoin_eq_of_mem_fullSUnitKummerRootSet
      (K := K) n S hbeta
  refine ⟨u, ?_⟩
  calc
    IntermediateField.adjoin K {beta} =
        IntermediateField.adjoin K
          {(alpha : SeparableClosure K)} :=
      hadjoin.symm
    _ = chosenSimpleKummerExtension K n hn u.1 :=
      adjoin_rootUnit_eq_chosenSimpleKummerExtension
        n hn hmu u.1 alpha halpha

theorem exists_sUnitRootUnit_generating_internalAdjoin
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (beta : E)
    (hbeta :
      (beta : Omega) ∈
        kummerRootSet
          (K := K) (Omega := Omega) n
          (fullSUnitKummerSubgroup (K := K) n S).1) :
    let B := IntermediateField.adjoin K {beta}
    ∃ (u : SUnitGroup (K := K) S) (alpha : Bˣ)
        (_ : B ≃ₐ[K] chosenSimpleKummerExtension K n hn u.1),
      alpha ^ (n : ℕ) =
          Units.map (algebraMap K B).toMonoidHom u.1 ∧
        IntermediateField.adjoin K {alpha.val} = ⊤ := by
  classical
  dsimp only
  let B := IntermediateField.adjoin K {beta}
  obtain ⟨u, alphaOmega, halphaOmega, hadjoinOmega⟩ :=
    exists_sUnitRoot_adjoin_eq_of_mem_fullSUnitKummerRootSet
      (K := K) n S hbeta
  have hbetaAdjoinE :
      IntermediateField.adjoin K {(beta : Omega)} ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact beta.property
  have halphaOmegaMem :
      (alphaOmega : Omega) ∈
        IntermediateField.adjoin K {(beta : Omega)} := by
    rw [← hadjoinOmega]
    exact
      IntermediateField.subset_adjoin K
        {(alphaOmega : Omega)}
        (Set.mem_singleton (alphaOmega : Omega))
  let alphaE : Eˣ :=
    Units.mk0
      ⟨(alphaOmega : Omega),
        hbetaAdjoinE halphaOmegaMem⟩
      (by
        intro hzero
        apply alphaOmega.ne_zero
        exact congrArg Subtype.val hzero)
  have hadjoinE :
      IntermediateField.adjoin K {(alphaE : E)} = B := by
    exact
      adjoin_subtype_eq_of_adjoin_ambient_eq
        E (alphaE : E) beta hadjoinOmega
  let alphaB : Bˣ :=
    Units.mk0
      ⟨(alphaE : E), by
        rw [← hadjoinE]
        exact
          IntermediateField.subset_adjoin K
            {(alphaE : E)}
            (Set.mem_singleton (alphaE : E))⟩
      (by
        intro hzero
        apply alphaE.ne_zero
        exact congrArg Subtype.val hzero)
  have halphaOmegaVal :=
    congrArg Units.val halphaOmega
  simp only [Units.val_pow_eq_pow_val,
    Units.coe_map] at halphaOmegaVal
  have halphaB :
      alphaB ^ (n : ℕ) =
        Units.map (algebraMap K B).toMonoidHom u.1 := by
    apply Units.ext
    apply Subtype.ext
    apply Subtype.ext
    simpa [alphaB, alphaE] using halphaOmegaVal
  have hgenerate :
      IntermediateField.adjoin K {alphaB.val} = ⊤ := by
    apply IntermediateField.map_injective B.val
    calc
      (IntermediateField.adjoin K {alphaB.val}).map B.val =
          IntermediateField.adjoin K
            {B.val alphaB.val} := by
        rw [IntermediateField.adjoin_map,
          Set.image_singleton]
      _ = IntermediateField.adjoin K {(alphaE : E)} := by
        rfl
      _ = B := hadjoinE
      _ = B.val.fieldRange :=
        (IntermediateField.fieldRange_val B).symm
      _ = (⊤ : IntermediateField K B).map B.val :=
        (AlgHom.fieldRange_eq_map B.val)
  let eOmega : Omega ≃ₐ[K] SeparableClosure K :=
    IsSepClosure.equiv K Omega (SeparableClosure K)
  let alphaSep : (SeparableClosure K)ˣ :=
    Units.map eOmega.toMonoidHom alphaOmega
  have halphaSep :
      alphaSep ^ (n : ℕ) =
        Units.map
          (algebraMap K (SeparableClosure K)).toMonoidHom u.1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val,
      alphaSep, Units.coe_map]
    rw [← map_pow, halphaOmegaVal]
    exact eOmega.commutes (u.1 : K)
  have hmap :
      (IntermediateField.adjoin K
          {(alphaOmega : Omega)}).map eOmega.toAlgHom =
        IntermediateField.adjoin K
          {(alphaSep : SeparableClosure K)} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have hsimple :
      IntermediateField.adjoin K
          {(alphaSep : SeparableClosure K)} =
        chosenSimpleKummerExtension K n hn u.1 :=
    adjoin_rootUnit_eq_chosenSimpleKummerExtension
      n hn hmu u.1 alphaSep halphaSep
  let eAmbient :
      B ≃ₐ[K]
        IntermediateField.adjoin K {(beta : Omega)} :=
    adjoinSubtypeEquivAmbientAdjoin E beta
  let eSimple : B ≃ₐ[K] chosenSimpleKummerExtension K n hn u.1 :=
    eAmbient.trans
      ((IntermediateField.equivOfEq hadjoinOmega.symm).trans
        ((IntermediateField.equivMap
            (IntermediateField.adjoin K {(alphaOmega : Omega)})
            eOmega.toAlgHom).trans
          ((IntermediateField.equivOfEq hmap).trans
            (IntermediateField.equivOfEq hsimple))))
  exact ⟨u, alphaB, eSimple, halphaB, hgenerate⟩

theorem fullSUnitKummerRoot_internalAdjoin_isGalois
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (beta : E)
    (hbeta :
      (beta : Omega) ∈
        kummerRootSet
          (K := K) (Omega := Omega) n
          (fullSUnitKummerSubgroup (K := K) n S).1) :
    IsGalois K (IntermediateField.adjoin K {beta}) := by
  obtain ⟨u, _, eSimple, _, _⟩ :=
    exists_sUnitRootUnit_generating_internalAdjoin
      (K := K) E n hn hmu S beta hbeta
  let L := chosenSimpleKummerExtension K n hn u.1
  let : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hn u.1
  let : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hn hmu u.1
  exact IsGalois.of_algEquiv eSimple.symm

theorem
    fullSUnitKummerExtension_chosenFinitePlaceIsUnramified_of_not_mem
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (v : HeightOneSpectrum (𝓞 K))
    (hvS : v ∉ S)
    (hnv : v.valuation K ((n : ℕ) : K) = 1) :
    let E :=
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S
    letI : FiniteDimensional K E :=
      fullSUnitKummerExtension_finiteDimensional
        (K := K) (Omega := Omega) n hn hmu S
    letI : IsGalois K E :=
      fullSUnitKummerExtension_isGalois
        (K := K) (Omega := Omega) n S
    letI : NumberField E :=
      NumberField.of_module_finite K E
    ChosenFinitePlaceIsUnramified
      (K := K) (L := E) v := by
  classical
  dsimp only
  let E :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S
  let : FiniteDimensional K E :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hn hmu S
  let : IsGalois K E :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S
  let : NumberField E :=
    NumberField.of_module_finite K E
  let w := chosenFinitePlaceExtension (L := E) v
  let Q :=
    finitePlaceExtensionCentre
      (K := K) (L := E) v w
  obtain ⟨T, hTroot, hTgenerate⟩ :=
    exists_finset_fullSUnitKummerExtensionRoots_adjoin_eq_top
      (K := K) (Omega := Omega) n hn hmu S
  have hnormal :
      ∀ x : E, x ∈ T →
        Normal K (IntermediateField.adjoin K {x}) := by
    intro x hx
    let B := IntermediateField.adjoin K {x}
    let : IsGalois K B :=
      fullSUnitKummerRoot_internalAdjoin_isGalois
        (K := K) E n hn hmu S x (hTroot x hx)
    exact inferInstance
  have hsimpleInertia :
      ∀ (x : E) (hx : x ∈ T),
        inertiaGroup
            (Q.asIdeal.under
              (𝓞 (IntermediateField.adjoin K {x})))
            Gal((IntermediateField.adjoin K {x})/K) =
          ⊥ := by
    intro x hx
    let B := IntermediateField.adjoin K {x}
    let : IsGalois K B :=
      fullSUnitKummerRoot_internalAdjoin_isGalois
        (K := K) E n hn hmu S x (hTroot x hx)
    let : NumberField B :=
      NumberField.of_module_finite K B
    obtain ⟨u, alpha, _, halpha, hgenerate⟩ :=
      exists_sUnitRootUnit_generating_internalAdjoin
        (K := K) E n hn hmu S x (hTroot x hx)
    have huvaluation :
        v.valuation K (u.1 : K) = 1 :=
      (mem_SUnitGroup_iff (K := K) S u.1).mp
        u.2 v hvS
    have hunramifiedB :
        ChosenFinitePlaceIsUnramified
          (K := K) (L := B) v :=
      kummerGeneratedExtension_chosenFinitePlaceIsUnramified_of_valuation_eq_one
        (K := K) n u.1 alpha halpha hgenerate
        v huvaluation hnv
    let P : HeightOneSpectrum (𝓞 B) :=
      finitePlaceBelow (K := B) Q
    have hPbelow :
        finitePlaceBelow (K := K) P = v := by
      calc
        finitePlaceBelow (K := K) P =
            finitePlaceBelow (K := K) Q := by
          exact
            finitePlaceBelow_finitePlaceBelow
              (K := K) (M := B) (L := E) Q
        _ = v :=
          finitePlaceBelow_finitePlaceExtensionCentre
            (K := K) (L := E) v w
    have hunramifiedP :
        Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal :=
      isUnramifiedAt_at_finitePlaceAbove_of_chosenFinitePlaceIsUnramified
        (K := K) (L := B) v P hPbelow hunramifiedB
    have hIP :
        inertiaGroup P.asIdeal Gal(B/K) = ⊥ :=
      inertiaGroup_eq_bot_of_isUnramifiedAt
        (K := K) (M := B) P.asIdeal hunramifiedP
    simpa only [P, finitePlaceBelow_asIdeal] using hIP
  have hIQ :
      inertiaGroup Q.asIdeal Gal(E/K) = ⊥ :=
    inertiaGroup_eq_bot_of_finset_adjoin_eq_top
      (K := K) (M := E) T Q.asIdeal
      hnormal hsimpleInertia hTgenerate
  have hunramifiedQ :
      Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal :=
    isUnramifiedAt_of_inertiaGroup_eq_bot
      (K := K) (M := E) Q.asIdeal hIQ
  exact
    chosenFinitePlaceIsUnramified_of_isUnramifiedAt
      (K := K) (L := E) v
      (by simpa only [Q] using hunramifiedQ)

theorem
    fullSUnitKummerExtension_isUnramifiedAt_of_below_not_mem
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    let E :=
      fullSUnitKummerExtension
        (K := K) (Omega := Omega) n S
    letI : FiniteDimensional K E :=
      fullSUnitKummerExtension_finiteDimensional
        (K := K) (Omega := Omega) n hn hmu S
    letI : IsGalois K E :=
      fullSUnitKummerExtension_isGalois
        (K := K) (Omega := Omega) n S
    letI : NumberField E :=
      NumberField.of_module_finite K E
    ∀ P : HeightOneSpectrum (𝓞 E),
      finitePlaceBelow (K := K) P ∉ S →
        (finitePlaceBelow (K := K) P).valuation K
            ((n : ℕ) : K) =
          1 →
        Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal := by
  dsimp only
  let E :=
    fullSUnitKummerExtension
      (K := K) (Omega := Omega) n S
  let _ : FiniteDimensional K E :=
    fullSUnitKummerExtension_finiteDimensional
      (K := K) (Omega := Omega) n hn hmu S
  let _ : IsGalois K E :=
    fullSUnitKummerExtension_isGalois
      (K := K) (Omega := Omega) n S
  let _ : NumberField E :=
    NumberField.of_module_finite K E
  intro P hPS hnP
  let v := finitePlaceBelow (K := K) P
  have hunramified :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := E) v := by
    simpa only [E, v] using
      fullSUnitKummerExtension_chosenFinitePlaceIsUnramified_of_not_mem
        (K := K) (Omega := Omega) n hn hmu S v hPS hnP
  exact
    isUnramifiedAt_at_finitePlaceAbove_of_chosenFinitePlaceIsUnramified
      (K := K) (L := E) v P rfl hunramified

end KummerTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.StandardSubgroupIndex
section
noncomputable section

open scoped ValuativeRel

namespace LubinTate

open LocalFieldTheory
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open LocalFieldTheory.IsNonarchimedeanLocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

@[simp]
theorem standardLubinTateCanonicalBaseUniformizerUnit_eq_integerRingUniformizerFieldUnit :
    standardLubinTateBaseUniformizerUnit
        (standardLocalFieldUniformizer_isUniformizer K) =
      integerRingUniformizerFieldUnit K := by
  apply Units.ext
  rfl

theorem standardLubinTateCanonicalBaseUniformizerUnit_inv_valuationMap :
    valuationMap K
        (Additive.ofMul
          (standardLubinTateBaseUniformizerUnit
            (standardLocalFieldUniformizer_isUniformizer K))⁻¹) =
      1 := by
  rw [valuationMap_apply,
    standardLubinTateCanonicalBaseUniformizerUnit_eq_integerRingUniformizerFieldUnit]
  exact v_inverseIntegerRingUniformizerFieldUnit K

noncomputable def
    standardLubinTateUnitParameterEquivIntegerUnitsPrincipalQuotient
    (n : ℕ) :
    standardLubinTateUnitParameter (standardLocalField K) n ≃*
      IntegerUnitsPrincipalQuot K (n + 1) :=
  QuotientGroup.congr _ _
    (standardLocalFieldIntegerUnitsEquiv K).symm
    (standardLocalFieldHigherPrincipalUnitGroup_map_eq_principalUnits
      K (n + 1))

theorem standardLubinTateCanonicalUniformizerPrincipalSubgroup_index
    (n : ℕ) :
    (LocalFieldTheory.uniformizerPrincipalSubgroup K
        (standardLubinTateBaseUniformizerUnit
          (standardLocalFieldUniformizer_isUniformizer K))
        1 (n + 1)).index =
      (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n := by
  let pi : Kˣ :=
    standardLubinTateBaseUniformizerUnit
      (standardLocalFieldUniformizer_isUniformizer K)
  change
    (LocalFieldTheory.uniformizerPrincipalSubgroup K pi 1 (n + 1)).index =
      (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n
  have hpi : valuationMap K (Additive.ofMul pi⁻¹) = 1 := by
    simpa only [pi] using
      standardLubinTateCanonicalBaseUniformizerUnit_inv_valuationMap K
  have hinv :
      LocalFieldTheory.uniformizerPrincipalSubgroup K pi 1 (n + 1) =
        LocalFieldTheory.uniformizerPrincipalSubgroup K pi⁻¹ 1 (n + 1) := by
    simp [LocalFieldTheory.uniformizerPrincipalSubgroup, Subgroup.zpowers_inv]
  rw [hinv, Subgroup.index_eq_card]
  calc
    Nat.card
        (Kˣ ⧸ LocalFieldTheory.uniformizerPrincipalSubgroup K pi⁻¹ 1 (n + 1)) =
        Nat.card (IntegerUnitsPrincipalQuot K (n + 1)) :=
      Nat.card_congr
        (LocalFieldTheory.uniformizerPrincipalQuotientEquivIntegerUnitsPrincipalQuotient
          K pi⁻¹ hpi (n + 1)).toEquiv
    _ =
        Nat.card
          (standardLubinTateUnitParameter (standardLocalField K) n) :=
      Nat.card_congr
        (standardLubinTateUnitParameterEquivIntegerUnitsPrincipalQuotient
          K n).symm.toEquiv
    _ = (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n := by
      simpa only [standardLocalField_residueField_natCard] using
        standardLubinTateUnitParameter_natCard
          (standardLocalField K) n

theorem subgroup_eq_of_le_of_index_eq_of_ne_zero
    {G : Type*} [Group G] {H N : Subgroup G}
    (hHN : H ≤ N) (hindex : H.index = N.index)
    (hindex_ne : H.index ≠ 0) :
    H = N := by
  let _ : H.FiniteIndex := ⟨hindex_ne⟩
  apply le_antisymm hHN
  by_contra hNH
  have hne : H ≠ N := by
    intro heq
    apply hNH
    rw [heq]
  have hstrict : H < N := lt_of_le_of_ne hHN hne
  have hi := Subgroup.index_strictAnti hstrict
  rw [hindex] at hi
  exact Nat.lt_irrefl _ hi

end LubinTate

end
end


-- Catalan.Density.SelectorLift
section
noncomputable section
namespace Catalan.A3

lemma selector_of_T_lift (p q : ℕ) [Fact q.Prime] (hp : 0 < p)
    (tauM : Msub p q ≃ₐ[Bsub p q] Msub p q) (hne : tauM ≠ 1)
    (hcentral : ∀ rho : Msub p q ≃ₐ[ℚ] Msub p q,
      rho * tauM.restrictScalars ℚ = tauM.restrictScalars ℚ * rho →
        ∀ b : Bsub p q, rho (algebraMap (Bsub p q) (Msub p q) b) =
          algebraMap (Bsub p q) (Msub p q) b)
    (sigmaB : T p q ≃ₐ[Bsub p q] T p q)
    (hlift : ∀ x : Msub p q,
      sigmaB (algebraMap (Msub p q) (T p q) x) =
        algebraMap (Msub p q) (T p q) (tauM x)) :
    Selector p q (sigmaB.restrictScalars ℚ) := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have instGaloisM : IsGalois ℚ (Msub p q) := isGalois_Msub_rat p q hp hq
  let σ : T p q ≃ₐ[ℚ] T p q := sigmaB.restrictScalars ℚ
  let r : (T p q ≃ₐ[ℚ] T p q) →* (Msub p q ≃ₐ[ℚ] Msub p q) :=
    AlgEquiv.restrictNormalHom (Msub p q)
  have hrestrict : r σ = tauM.restrictScalars ℚ := by
    apply AlgEquiv.ext
    intro x
    apply (algebraMap (Msub p q) (T p q)).injective
    change algebraMap (Msub p q) (T p q) (σ.restrictNormal (Msub p q) x) =
      algebraMap (Msub p q) (T p q) (tauM x)
    rw [σ.restrictNormal_commutes]
    exact hlift x
  have hrestrict' : r (sigmaB.restrictScalars ℚ) = tauM.restrictScalars ℚ := by
    simpa [σ] using hrestrict
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    let b : Bsub p q := ⟨(x : Omega), hx⟩
    have hb : algebraMap (Bsub p q) (T p q) b = x := by
      apply Subtype.ext
      exact algebraMap_Bsub_T_coe p q b
    rw [← hb]
    exact sigmaB.commutes b
  · intro hσ
    apply hne
    apply AlgEquiv.restrictScalars_injective ℚ
    change tauM.restrictScalars ℚ = 1
    rw [← hrestrict', hσ, map_one]
  · have h := congrArg (AlgEquiv.restrictScalarsHom ℚ) (T_gal_pow_eq_one p q sigmaB)
    simpa only [map_pow, map_one, AlgEquiv.restrictScalarsHom_apply] using h
  · intro γ hcomm
    have hcommM : r γ * tauM.restrictScalars ℚ = tauM.restrictScalars ℚ * r γ := by
      have h := congrArg r hcomm
      simpa only [map_mul, hrestrict'] using h
    have hfixB := hcentral (r γ) hcommM
    have hγB (b : Bsub p q) : γ (algebraMap (Bsub p q) (T p q) b) =
        algebraMap (Bsub p q) (T p q) b := by
      calc
        γ (algebraMap (Bsub p q) (T p q) b) =
            γ (algebraMap (Msub p q) (T p q) (algebraMap (Bsub p q) (Msub p q) b)) :=
          congrArg γ (IsScalarTower.algebraMap_apply (Bsub p q) (Msub p q) (T p q) b)
        _ = algebraMap (Msub p q) (T p q) (r γ (algebraMap (Bsub p q) (Msub p q) b)) :=
          (γ.restrictNormal_commutes (Msub p q) _).symm
        _ = algebraMap (Msub p q) (T p q) (algebraMap (Bsub p q) (Msub p q) b) :=
          congrArg (algebraMap (Msub p q) (T p q)) (hfixB b)
        _ = algebraMap (Bsub p q) (T p q) b :=
          (IsScalarTower.algebraMap_apply (Bsub p q) (Msub p q) (T p q) b).symm
    let γB : T p q ≃ₐ[Bsub p q] T p q :=
      { toRingEquiv := γ.toRingEquiv
        commutes' := hγB }
    have hγ : γB.restrictScalars ℚ = γ := by
      ext x
      rfl
    have h := congrArg (AlgEquiv.restrictScalarsHom ℚ) (T_gal_pow_eq_one p q γB)
    simpa only [map_pow, map_one, AlgEquiv.restrictScalarsHom_apply, hγ] using h

end Catalan.A3
end
end


-- Catalan.Density.KummerConjugateSpan
section
open NumberField
noncomputable section
namespace Catalan.A3
variable (p q : ℕ) [Fact q.Prime]
local instance conjugateSpanKummerComm : CommGroup (Msub p q ≃ₐ[Bsub p q] Msub p q) :=
  kummerGalCommGroup p q
local instance conjugateSpanKummerModule :
    Module (ZMod q) (Additive (Msub p q ≃ₐ[Bsub p q] Msub p q)) :=
  kummerGalModule p q

lemma kummer_conjugates_span (hp : 0 < p) (gamma : G p (F p))
    (tau : Msub p q ≃ₐ[Bsub p q] Msub p q)
    (hcyc : Function.Surjective
      (LinearMap.toSpanSingleton (Polynomial (ZMod q))
        (Module.AEval' ((UnitModule.unitRepresentation p (F p) q).dual gamma))
        (Module.AEval'.of ((UnitModule.unitRepresentation p (F p) q).dual gamma)
          (kummerFunctional p q tau)))) :
    Submodule.span (ZMod q)
      (Set.range (fun sigma : Msub p q ≃ₐ[ℚ] Msub p q =>
        Additive.ofMul (conjugateKummer p q hp sigma tau))) = ⊤ := by
  let conjugateSpanAbsoluteGalois : IsGalois ℚ (Msub p q) :=
    isGalois_Msub_rat p q hp (Fact.out : q.Prime).pos
  let conjugateSpanBaseAbelian : IsAbelianGalois ℚ (F p) := isAbelianGalois_F p hp
  let E := kummerDualEquiv p q
  let T := (UnitModule.unitRepresentation p (F p) q).dual gamma
  let v := kummerFunctional p q tau
  let W := Submodule.span (ZMod q)
    (Set.range (fun sigma : Msub p q ≃ₐ[ℚ] Msub p q =>
      Additive.ofMul (conjugateKummer p q hp sigma tau)))
  have hpowers (n : ℕ) : E.symm ((T ^ n) v) ∈ W := by
    obtain ⟨sigma, hsigma⟩ := AlgEquiv.restrictNormalHom_surjective
      (F := ℚ) (E := Msub p q) (K₁ := F p) (gamma ^ n)
    have hrestrict : restrictToF p q hp sigma = gamma ^ n := hsigma
    have hcov : E (Additive.ofMul (conjugateKummer p q hp sigma tau)) =
        cyclotomicScalar p q sigma • ((T ^ n) v) := by
      change kummerFunctional p q (conjugateKummer p q hp sigma tau) = _
      rw [kummerFunctional_conjugate, hrestrict, map_pow]
    have hmem : E.symm (cyclotomicScalar p q sigma • ((T ^ n) v)) ∈ W := by
      rw [← hcov, E.symm_apply_apply]
      exact Submodule.subset_span (Set.mem_range_self sigma)
    have hscaled := W.smul_mem (cyclotomicScalar p q sigma)⁻¹ hmem
    simpa only [map_smul, smul_smul,
      inv_mul_cancel₀ (cyclotomicScalar_ne_zero p q sigma), one_smul] using hscaled
  have hpoly (P : Polynomial (ZMod q)) : E.symm ((Polynomial.aeval T P) v) ∈ W := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      simpa only [map_add, LinearMap.add_apply] using W.add_mem hP hQ
    | monomial n a =>
      simpa only [Polynomial.aeval_monomial, Module.End.mul_apply,
        Module.algebraMap_end_apply, map_smul] using W.smul_mem a (hpowers n)
  apply top_unique
  intro z _
  change z ∈ W
  obtain ⟨P, hP⟩ := hcyc (Module.AEval'.of T (E z))
  rw [LinearMap.toSpanSingleton_apply] at hP
  have hback := congrArg (Module.AEval'.of T).symm hP
  have heval : (Polynomial.aeval T P) v = E z := by
    simpa only [T, v, Module.AEval.of_symm_smul, LinearEquiv.symm_apply_apply,
      Module.End.smul_def] using hback
  have hmem := hpoly P
  rw [heval, E.symm_apply_apply] at hmem
  exact hmem

end Catalan.A3
end
end


-- Catalan.Density.FixedResidue
section
open NumberField
noncomputable section
namespace Catalan.A3

lemma card_quotient_under_of_arithmeticFrob_fixes
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (ell : ℕ) (hell : ell.Prime) (P : Ideal (𝓞 L))
    (sigma : L ≃ₐ[ℚ] L) (hfrob : IsArithmeticFrob ell P sigma)
    (hfix : ∀ x : K, sigma (algebraMap K L x) = algebraMap K L x) :
    Nat.card (𝓞 K ⧸ P.under (𝓞 K)) = ell := by
  rcases hfrob with ⟨hPmax, _, hellP, _, _, _, hcong⟩
  let fixedResiduePMaximal : P.IsMaximal := hPmax
  let I : Ideal (𝓞 K) := P.under (𝓞 K)
  let fixedResidueUnderMaximal : I.IsMaximal := inferInstance
  let F := 𝓞 K ⧸ I
  let fixedResidueField : Field F := Ideal.Quotient.field I
  let fixedResiduePrime : Fact ell.Prime := ⟨hell⟩
  have hellI : (ell : 𝓞 K) ∈ I := by
    change algebraMap (𝓞 K) (𝓞 L) (ell : 𝓞 K) ∈ P
    simpa only [map_natCast] using hellP
  have hellZero : (ell : F) = 0 := by
    change (ell : 𝓞 K ⧸ I) = 0
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact hellI
  let fixedResidueCharP : CharP F ell := (CharP.charP_iff_prime_eq_zero hell).mpr hellZero
  have hfixed (x : 𝓞 K) :
      integralAut sigma (algebraMap (𝓞 K) (𝓞 L) x) = algebraMap (𝓞 K) (𝓞 L) x := by
    apply RingOfIntegers.coe_injective
    change sigma (algebraMap K L (x : K)) = algebraMap K L (x : K)
    exact hfix (x : K)
  have hdiff (x : 𝓞 K) : x - x ^ ell ∈ I := by
    change algebraMap (𝓞 K) (𝓞 L) (x - x ^ ell) ∈ P
    rw [map_sub, map_pow]
    simpa only [hfixed] using hcong (algebraMap (𝓞 K) (𝓞 L) x)
  have hpower (z : F) : z ^ ell = z := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hquot := (Ideal.Quotient.eq (I := I)).mpr (hdiff x)
    simpa only [map_pow] using hquot.symm
  have hbot : (⊥ : Subfield F) = ⊤ := by
    apply top_unique
    intro z _
    exact (Subfield.mem_bot_iff_pow_eq_self F ell).mpr (hpower z)
  change Nat.card F = ell
  calc
    Nat.card F = Nat.card (⊤ : Subfield F) :=
      (Nat.card_congr (Subfield.topEquiv (K := F)).toEquiv).symm
    _ = Nat.card (⊥ : Subfield F) := by rw [hbot]
    _ = ell := Subfield.card_bot F ell

end Catalan.A3
end
end


-- Catalan.Density.ResidueRoot
section
open NumberField
noncomputable section
namespace Catalan.Kummer

private lemma root_eq_one_of_reduction_eq_one
    (R E : Type*) [CommRing R] [IsDomain R] [Field E]
    (f : R →+* E) (q : ℕ) (hq : (q : E) ≠ 0)
    (x : R) (hpow : x ^ q = 1) (hred : f x = 1) : x = 1 := by
  by_contra hne
  have hsum : (Finset.range q).sum (fun i => x ^ i) = 0 := by
    have h := geom_sum_mul x q
    rw [hpow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have h := congrArg f hsum
  have hqzero : (q : E) = 0 := by
    simpa only [map_sum, map_pow, hred, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, map_zero] using h
  exact hq hqzero

lemma integral_root_fixed_of_residue_power
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (q ell : ℕ) (hq : q.Prime) (hell : ell.Prime) (hqell : q ≠ ell)
    (P : Ideal (𝓞 L)) (hPmax : P.IsMaximal) (hellP : (ell : 𝓞 L) ∈ P)
    (hcard : Nat.card (𝓞 K ⧸ P.under (𝓞 K)) = ell)
    (sigma : L ≃ₐ[K] L)
    (hfrob : ∀ x : 𝓞 L, Catalan.A3.integralAut sigma x - x ^ ell ∈ P)
    (zeta : (𝓞 K)ˣ) (hzeta : IsPrimitiveRoot (zeta : 𝓞 K) q)
    (u : (𝓞 K)ˣ) (r : (𝓞 L)ˣ)
    (hr : r ^ q = Units.map (algebraMap (𝓞 K) (𝓞 L)).toMonoidHom u)
    (hres : ∃ v : (𝓞 K ⧸ P.under (𝓞 K))ˣ,
      v ^ q = Units.map (Ideal.Quotient.mk (P.under (𝓞 K))).toMonoidHom u) :
    Catalan.A3.integralAut sigma (r : 𝓞 L) = (r : 𝓞 L) := by
  classical
  let residueRootPMaximal : P.IsMaximal := hPmax
  let I : Ideal (𝓞 K) := P.under (𝓞 K)
  let residueRootIMaximal : I.IsMaximal := inferInstance
  let F := 𝓞 K ⧸ I
  let E := 𝓞 L ⧸ P
  let residueRootBaseField : Field F := Ideal.Quotient.field I
  let residueRootTopField : Field E := Ideal.Quotient.field P
  let residueRootLiesOver : P.LiesOver I := inferInstance
  let residueRootAlgebra : Algebra F E := inferInstance
  let red : 𝓞 L →+* E := Ideal.Quotient.mk P
  have hellZero : (ell : E) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact hellP
  let residueRootCharP : CharP E ell := (CharP.charP_iff_prime_eq_zero hell).mpr hellZero
  have hqE : (q : E) ≠ 0 := CharP.cast_ne_zero_of_ne_of_prime E hq hqell.symm
  let residueRootQNeZero : NeZero q := ⟨hq.ne_zero⟩
  let residueRootFiniteBase : Finite F := Nat.finite_of_card_ne_zero (hcard ▸ hell.ne_zero)
  let residueRootFintypeBase : Fintype F := Fintype.ofFinite F
  have hbase (x : 𝓞 K) :
      Catalan.A3.integralAut sigma (algebraMap (𝓞 K) (𝓞 L) x) =
        algebraMap (𝓞 K) (𝓞 L) x := by
    apply RingOfIntegers.coe_injective
    change sigma (algebraMap K L (x : K)) = algebraMap K L (x : K)
    exact sigma.commutes (x : K)
  have hredFrob (x : 𝓞 L) :
      red (Catalan.A3.integralAut sigma x) = (red x) ^ ell := by
    rw [← map_pow]
    exact (Ideal.Quotient.eq (I := P)).mpr (hfrob x)
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) := by
    intro a b hab
    apply RingOfIntegers.coe_injective
    apply (algebraMap K L).injective
    exact congrArg (fun x : 𝓞 L => (x : L)) hab
  let z : 𝓞 L := algebraMap (𝓞 K) (𝓞 L) (zeta : 𝓞 K)
  have hzpow : z ^ q = 1 := by
    dsimp only [z]
    rw [← map_pow, hzeta.pow_eq_one, map_one]
  have hzbarne : red z ≠ 1 := by
    intro hzred
    have hz1 := root_eq_one_of_reduction_eq_one (𝓞 L) E red q hqE z hzpow hzred
    apply hzeta.ne_one hq.one_lt
    apply hinj
    simpa only [z, map_one] using hz1
  have hzbarpow : (red z) ^ q = 1 := by rw [← map_pow, hzpow, map_one]
  have hzbar : IsPrimitiveRoot (red z) q :=
    isPrimitiveRoot_of_mem_nthRootsFinset hq
      ((Polynomial.mem_nthRootsFinset hq.pos (1 : E)).mpr hzbarpow) hzbarne
  have hzbarEll : (red z) ^ ell = red z := by
    have hh := hredFrob z
    have hzfix : Catalan.A3.integralAut sigma z = z := hbase (zeta : 𝓞 K)
    rw [hzfix] at hh
    exact hh.symm
  obtain ⟨v, hv⟩ := hres
  let vb : E := algebraMap F E (v : F)
  let rb : E := red (r : 𝓞 L)
  have hv0 : vb ≠ 0 := (Units.map (algebraMap F E).toMonoidHom v).ne_zero
  have hr0 : rb ≠ 0 := (Units.map red.toMonoidHom r).ne_zero
  have hrval : (r : 𝓞 L) ^ q = algebraMap (𝓞 K) (𝓞 L) (u : 𝓞 K) :=
    congrArg (fun a : (𝓞 L)ˣ => (a : 𝓞 L)) hr
  have hvval : (v : F) ^ q = Ideal.Quotient.mk I (u : 𝓞 K) :=
    congrArg (fun a : Fˣ => (a : F)) hv
  have hrbpow : rb ^ q = red (algebraMap (𝓞 K) (𝓞 L) (u : 𝓞 K)) := by
    dsimp only [rb]
    rw [← map_pow, hrval]
  have hvbpow : vb ^ q = red (algebraMap (𝓞 K) (𝓞 L) (u : 𝓞 K)) := by
    dsimp only [vb]
    rw [← map_pow, hvval]
    exact Ideal.Quotient.algebraMap_mk_of_liesOver P I (u : 𝓞 K)
  have hratio : (rb / vb) ^ q = 1 := by
    rw [div_pow, hrbpow, ← hvbpow, div_self (pow_ne_zero q hv0)]
  obtain ⟨j, _, hj⟩ := hzbar.eq_pow_of_pow_eq_one hratio
  have hrdecomp : rb = red z ^ j * vb := (div_eq_iff hv0).mp hj.symm
  have hvEll : (v : F) ^ ell = (v : F) := by
    rw [← hcard, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card (v : F)
  have hvbEll : vb ^ ell = vb := by
    simpa only [map_pow, vb] using congrArg (algebraMap F E) hvEll
  have hrbEll : rb ^ ell = rb := by
    rw [hrdecomp, mul_pow, pow_right_comm, hzbarEll, hvbEll]
  have hredfixed : red (Catalan.A3.integralAut sigma (r : 𝓞 L)) = red (r : 𝓞 L) :=
    (hredFrob (r : 𝓞 L)).trans hrbEll
  let t : (𝓞 L)ˣ := Units.map (Catalan.A3.integralAut sigma).toMonoidHom r / r
  have hsigmapow : (Units.map (Catalan.A3.integralAut sigma).toMonoidHom r) ^ q = r ^ q := by
    rw [← map_pow, hr]
    apply Units.ext
    exact hbase (u : 𝓞 K)
  have htunit : t ^ q = 1 := by
    dsimp only [t]
    rw [div_pow, hsigmapow, div_self']
  have htval : (t : 𝓞 L) ^ q = 1 := congrArg (fun a : (𝓞 L)ˣ => (a : 𝓞 L)) htunit
  have htred : red (t : 𝓞 L) = 1 := by
    change ((Units.map red.toMonoidHom t : Eˣ) : E) = 1
    simp only [t, map_div, Units.val_div_eq_div_val, Units.coe_map]
    change red (Catalan.A3.integralAut sigma (r : 𝓞 L)) / red (r : 𝓞 L) = 1
    rw [hredfixed, div_self hr0]
  have htone : t = 1 := Units.ext
    (root_eq_one_of_reduction_eq_one (𝓞 L) E red q hqE (t : 𝓞 L) htval htred)
  have heq : Units.map (Catalan.A3.integralAut sigma).toMonoidHom r = r := div_eq_one.mp htone
  exact congrArg (fun a : (𝓞 L)ˣ => (a : 𝓞 L)) heq

end Catalan.Kummer
end
end


-- Catalan.Density.RootResidueCard
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.Kummer

lemma prime_dvd_residue_card_sub_one
    (K : Type*) [Field K] [NumberField K] (q ell : ℕ)
    (hq : q.Prime) (hell : ell.Prime) (hqell : q ≠ ell)
    (P : HeightOneSpectrum (𝓞 K)) (hcard : Nat.card (𝓞 K ⧸ P.asIdeal) = ell)
    (zeta : (𝓞 K)ˣ) (hzeta : IsPrimitiveRoot (zeta : 𝓞 K) q) :
    q ∣ ell - 1 := by
  classical
  let F := 𝓞 K ⧸ P.asIdeal
  let rootCardQuotientField : Field F := Ideal.Quotient.field P.asIdeal
  let rootCardQuotientFinite : Finite F := Nat.finite_of_card_ne_zero (hcard ▸ hell.ne_zero)
  let rootCardQuotientFintype : Fintype F := Fintype.ofFinite F
  have hcard' : Fintype.card F = ell := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  have hellZero : (ell : F) = 0 := by
    simpa only [hcard'] using Nat.cast_card_eq_zero F
  let rootCardCharP : CharP F ell := (CharP.charP_iff_prime_eq_zero hell).mpr hellZero
  have hqF : (q : F) ≠ 0 := CharP.cast_ne_zero_of_ne_of_prime F hq hqell.symm
  let red : 𝓞 K →+* F := Ideal.Quotient.mk P.asIdeal
  have hzbarne : red (zeta : 𝓞 K) ≠ 1 := by
    intro hzred
    have hsum : (Finset.range q).sum (fun i => (zeta : 𝓞 K) ^ i) = 0 := by
      have h := geom_sum_mul (zeta : 𝓞 K) q
      rw [hzeta.pow_eq_one, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right
        (sub_ne_zero.mpr (hzeta.ne_one hq.one_lt))
    have h := congrArg red hsum
    have hqzero : (q : F) = 0 := by
      simpa only [map_sum, map_pow, hzred, one_pow, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, map_zero] using h
    exact hqF hqzero
  have hzbarpow : (red (zeta : 𝓞 K)) ^ q = 1 := by
    rw [← map_pow, hzeta.pow_eq_one, map_one]
  have hzbar : IsPrimitiveRoot (red (zeta : 𝓞 K)) q :=
    isPrimitiveRoot_of_mem_nthRootsFinset hq
      ((Polynomial.mem_nthRootsFinset hq.pos (1 : F)).mpr hzbarpow) hzbarne
  have hz0 : red (zeta : 𝓞 K) ≠ 0 := (Units.map red.toMonoidHom zeta).ne_zero
  apply hzbar.dvd_of_pow_eq_one (ell - 1)
  simpa only [hcard'] using FiniteField.pow_card_sub_one_eq_one (red (zeta : 𝓞 K)) hz0

end Catalan.Kummer
end
end

