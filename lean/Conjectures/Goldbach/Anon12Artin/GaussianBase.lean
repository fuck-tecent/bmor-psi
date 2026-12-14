import Conjectures.Goldbach.Anon12Artin.NormalRay
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianCharacters

namespace Conjectures.Goldbach.Anon12Artin_aux.Ray

open NumberField Module GaussianChen OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local

variable {K : IntermediateField ℚ ℂ}

lemma gaussian_equiv (K : IntermediateField ℚ ℂ) [NumberField K] [IsCyclotomicExtension {4} ℚ K] :
    Nonempty (GaussianInt ≃+* 𝓞 K) := by
  have hz := IsCyclotomicExtension.zeta_spec 4 ℚ K
  let ζ := hz.toInteger
  have he : ζ * ζ = ((-1 : ℤ) : 𝓞 K) := by
    rw [Int.cast_neg,Int.cast_one,← sq]
    apply RingOfIntegers.ext
    change algebraMap (𝓞 K) K (ζ ^ 2) = algebraMap (𝓞 K) K (-1)
    rw [map_pow,map_neg,map_one]
    exact (hz.pow (by decide) (by decide : 4 = 2 * 2)).eq_neg_one_of_two_right
  let root := (⟨ζ,he⟩ : {r : 𝓞 K // r * r = ↑(-1 : ℤ)})
  let f : GaussianInt →+* 𝓞 K := Zsqrtd.lift root
  have htop : Algebra.adjoin ℤ ({ζ} : Set (𝓞 K)) ≤ f.toIntAlgHom.range := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    refine ⟨⟨0,1⟩,?_⟩
    change Zsqrtd.lift root ⟨0,1⟩ = ζ
    rw [Zsqrtd.lift_apply_apply]
    simp [root]
  rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hz] at htop
  exact ⟨RingEquiv.ofBijective f ⟨Zsqrtd.lift_injective root (by intro n; nlinarith [sq_nonneg n]),
    fun z => htop Algebra.mem_top⟩⟩

lemma gaussian_base : ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (_ : IsGalois ℚ K)
    (_ : GaussianInt ≃+* 𝓞 K), finrank ℚ K = 2 ∧ GK K = (modCyc 4).ker := by
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (↥qbar) 4
  let K := (IntermediateField.adjoin ℚ {z}).map qbar.val
  have : IsCyclotomicExtension {4} ℚ K := by
    unfold K
    rw [IntermediateField.adjoin_map,Set.image_singleton]
    exact (hz.map_of_injective qbar.val.injective).intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {4} ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {4} ℚ K
  obtain ⟨e⟩ := gaussian_equiv K
  refine ⟨K,inferInstance,inferInstance,e,?_,?_⟩
  · rw [IsCyclotomicExtension.Rat.finrank 4 K]; decide
  · unfold K
    rw [GK_map]
    ext σ
    rw [stabilizer_simple,MonoidHom.mem_ker,modCyc_eq_iff hz]
    rw [Units.val_one,show (1 : ZMod 4).val = 1 by decide,pow_one]

variable [NumberField K] {p : ℕ} [Fact p.Prime]

lemma norm_gaussian (e : GaussianInt ≃+* 𝓞 K) (z : 𝓞 K) :
    (Ideal.span {z}).absNorm = gnorm (e.symm z) := by
  obtain ⟨w,rfl⟩ := e.surjective z
  rw [RingEquiv.symm_apply_apply]
  by_cases hw : w = 0
  · simp [hw,gnorm_zero]
  let := fintypeGMod hw
  let f : GMod w ≃+* (𝓞 K ⧸ Ideal.span {e w}) :=
    Ideal.quotientEquiv _ _ e (by rw [Ideal.map_span,Set.image_singleton]; rfl)
  rw [Ideal.absNorm_apply]
  change Nat.card (𝓞 K ⧸ Ideal.span {e w}) = _
  rw [← Nat.card_congr f.toEquiv,Nat.card_eq_fintype_card,card_gMod hw]

lemma base_unramified (he : GK K = (modCyc 4).ker) (hp : ¬ p ∣ 4) : ¬ (p : ℤ) ∣ discr K := by
  rw [not_dvd_discr_iff]
  intro ι g hg
  rw [mem_localGal,he,MonoidHom.mem_ker]
  exact modCyc_inertia ι hg hp

lemma base_split (he : GK K = (modCyc 4).ker) (hp : ¬ p ∣ 4) (hc : (p : ZMod 4) = 1) :
    SplitsCompletely K p := by
  rw [splitsCompletely_iff_localField]
  intro ι
  rw [Local.localField_eq_bot,eq_top_iff]
  obtain ⟨g,hg⟩ := exists_geoFrob p
  have hmem : g ∈ localGal K ι := by
    rw [mem_localGal,he,MonoidHom.mem_ker,Units.ext_iff]
    simpa [hc] using hg.modCyc_mul ι hp
  intro s _
  refine closure_minimal ?_ (isClosed_localGal K ι) (unram_factor_dense hg s)
  rintro _ ⟨k,i,hi,rfl⟩
  apply (localGal K ι).mul_mem (pow_mem hmem _)
  rw [mem_localGal,he,MonoidHom.mem_ker]
  exact modCyc_inertia ι hi hp

lemma generator_norm (e : GaussianInt ≃+* 𝓞 K) (hs : SplitsCompletely K p)
    (ι : qbar →+* Qpbar p) (z : 𝓞 K) (hz : Ideal.span {z} = (finPlace K ι).asIdeal) :
    gnorm (e.symm z) = p := by
  have hf : (finPlace K ι).f = 1 :=
    (hs.2 _ (finPlace K ι).isPrime ((finPlace K ι).prime_mem_iff p (Fact.out : p.Prime) |>.mpr
      (resPrime_finPlace K ι))).2
  rw [← norm_gaussian,hz, FinPlace.absNorm_eq,hf,pow_one,resPrime_finPlace]

end Conjectures.Goldbach.Anon12Artin_aux.Ray
