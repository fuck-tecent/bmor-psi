import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLFunctions

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open scoped Classical Topology
open NumberField GaussianChen Finset Filter
noncomputable section

/-- The form of finite-order Hecke nonvanishing used below. -/
def SsHecke : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)],
  ∀ (M : Ideal (𝓞 K)), M ≠ ⊥ → ∀ (χ : MulChar (𝓞 K ⧸ M) ℂ),
  (∀ u : (𝓞 K)ˣ, χ (Ideal.Quotient.mk M (u : 𝓞 K)) = 1) →
  ∃ (a : Ideal (𝓞 K) →*₀ ℂ) (L : ℂ → ℂ),
    (∀ z : 𝓞 K, z ≠ 0 → a (Ideal.span {z}) = χ (Ideal.Quotient.mk M z)) ∧
    MeromorphicNFOn L Set.univ ∧
    (∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal (𝓞 K) => a I * (I.absNorm : ℂ) ^ (-s)) (L s)) ∧
    ∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ L s → L s ≠ 0

-- Adapted from GaussianFive.quartic_compatible in
-- Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.SectorWeights.
lemma ss_quartic (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K] :
    Nonempty (GaussianInt ≃+* 𝓞 K) := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  let ζ := hζ.toInteger
  have hsq : ζ ^ 2 = -1 := by
    apply RingOfIntegers.ext
    change algebraMap (𝓞 K) K (ζ ^ 2) = algebraMap (𝓞 K) K (-1)
    rw [map_pow, map_neg, map_one]
    exact (hζ.pow (by decide) (by decide : 4 = 2 * 2)).eq_neg_one_of_two_right
  let r : {r : 𝓞 K // r * r = ↑(-1 : ℤ)} := ⟨ζ, by simp [← sq, hsq]⟩
  let f : GaussianInt →+* 𝓞 K := Zsqrtd.lift r
  have hfinj : Function.Injective f :=
    Zsqrtd.lift_injective r (by intro n; nlinarith [mul_self_nonneg n])
  have hfsurj : Function.Surjective f := by
    have hle : Algebra.adjoin ℤ ({ζ} : Set (𝓞 K)) ≤ f.toIntAlgHom.range := by
      apply Algebra.adjoin_le
      rw [Set.singleton_subset_iff]
      refine ⟨⟨0, 1⟩, ?_⟩
      change Zsqrtd.lift r ⟨0, 1⟩ = ζ
      rw [Zsqrtd.lift_apply_apply]
      simp [r]
    rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ] at hle
    exact fun x => hle (Algebra.mem_top)
  exact ⟨RingEquiv.ofBijective f ⟨hfinj, hfsurj⟩⟩

variable {K : Type} [Field K] [NumberField K] (e : GaussianInt ≃+* 𝓞 K)

def ss_modEq (d : GaussianInt) :
    GMod d ≃+* (𝓞 K ⧸ Ideal.span {e d}) :=
  Ideal.quotientEquiv _ _ e (by rw [Ideal.map_span]; simp)

theorem ss_absNorm {d : GaussianInt} (hd : d ≠ 0) :
    (Ideal.span {e d}).absNorm = gnorm d := by
  let := fintypeGMod hd
  rw [Ideal.absNorm_eq_natCard, ← Nat.card_congr (ss_modEq e d).toEquiv, Nat.card_eq_fintype_card,
    card_gMod hd]

def ss_transport {d : GaussianInt} (χ : GaussianChar d) :
    MulChar (𝓞 K ⧸ Ideal.span {e d}) ℂ where
  toMonoidHom := χ.toMonoidHom.comp (ss_modEq e d).symm.toMonoidHom
  map_nonunit' x hx := χ.map_nonunit' _ fun hu =>
    hx (by simpa using hu.map (ss_modEq e d))

omit [NumberField K] in
lemma ss_transport_apply {d : GaussianInt} (χ : GaussianChar d) (x : 𝓞 K) :
    ss_transport e χ (Ideal.Quotient.mk _ x) = gCharEval χ (e.symm x) := rfl

theorem ss_LSeries {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d)
    (a : Ideal (𝓞 K) →*₀ ℂ) (ha : ∀ z, z ≠ 0 →
      a (Ideal.span {z}) = ss_transport e χ (Ideal.Quotient.mk _ z))
    {s L : ℂ} (hs : 1 < s.re)
    (hsum : HasSum (fun I : Ideal (𝓞 K) => a I * (I.absNorm : ℂ) ^ (-s)) L) :
    gLFunction χ s = L := by
  let := IsPrincipalIdealRing.of_surjective e e.surjective
  let P : GaussianInt → Ideal (𝓞 K) := fun z => Ideal.span {e z}
  let T := fun X : ℕ => insert 0 ((gPrimaryBall X).image P)
  have hnz {z : GaussianInt} (hz : z ≠ 0) : P z ≠ 0 := by
    simp [P, hz]
  have hinj {z w : GaussianInt} (hz : IsPrimary z) (hw : IsPrimary w)
      (he : P z = P w) : z = w := by
    apply primary_unique hz hw
    have ha' := Ideal.span_singleton_eq_span_singleton.mp he
    simpa using ha'.map e.symm.toMonoidHom
  have ht : Tendsto T atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro X Y hXY
      apply Finset.insert_subset_insert
      apply Finset.image_mono
      intro z hz
      rw [mem_gPrimaryBall] at hz ⊢
      exact ⟨hz.1, hz.2.trans hXY⟩
    intro I
    by_cases hI : I = 0
    · exact ⟨0, mem_insert.mpr (.inl hI)⟩
    let z := e.symm (Submodule.IsPrincipal.generator I)
    have hP : P z = I := by simp [P, z, Ideal.span_singleton_generator]
    have hz : z ≠ 0 := by
      intro h
      apply hI
      rw [← hP, h]
      simp [P]
    refine ⟨gnorm z, mem_insert.mpr (.inr (mem_image.mpr ⟨primary z,
      mem_gPrimaryBall.mpr ⟨isPrimary_primary hz, (gnorm_primary z).le⟩, ?_⟩))⟩
    exact (Ideal.span_singleton_eq_span_singleton.mpr
      ((primary_associated z).map e.toMonoidHom)).trans hP
  have ht' : Tendsto (fun X : ℕ => insert 0 (Icc 1 X)) atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro X Y hXY
      exact Finset.insert_subset_insert 0 (Icc_subset_Icc le_rfl hXY)
    intro n
    exact ⟨n,by simp; omega⟩
  rw [gLFunction_eq_LSeries hd hs]
  have hs' := (LSeriesSummable_gDirCoeff hd χ hs).hasSum
  refine tendsto_nhds_unique (hs'.comp ht') ((hsum.comp ht).congr ?_)
  intro X
  simp only [Function.comp_apply, T]
  rw [sum_insert (by
    intro h
    obtain ⟨z, hz, he⟩ := mem_image.mp h
    exact hnz (isPrimary_ne_zero (mem_gPrimaryBall.mp hz).1) he),
    sum_insert (by simp), map_zero, zero_mul, zero_add,
    show LSeries.term (gDirCoeff χ) s 0 = 0 by simp [LSeries.term], zero_add]
  rw [sum_image (by
    intro z hz w hw he
    exact hinj (mem_gPrimaryBall.mp hz).1 (mem_gPrimaryBall.mp hw).1 he)]
  rw [sum_gPrimaryBall_eq_sum_norm]
  refine sum_congr rfl fun n hn => ?_
  have hnz' : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
  simp only [LSeries.term, hnz', ↓reduceIte, gDirCoeff, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨hp, he⟩ := mem_gPrimaryNormSet.mp hz
  have hz' := isPrimary_ne_zero hp
  dsimp only [P]
  rw [ss_absNorm e hz', he, ha _ (by simpa using hz'), ss_transport_apply,
    e.symm_apply_apply, Complex.cpow_neg, div_eq_mul_inv]

-- Meromorphic uniqueness as in ArithThesis.mero_eq_on.
lemma ss_mero {F L : ℂ → ℂ} (hF : ∀ s : ℂ, 1/2 < s.re → AnalyticAt ℂ F s)
    (hL : MeromorphicNFOn L Set.univ) (he : ∀ s : ℂ, 1 < s.re → F s = L s)
    {s : ℂ} (hs : 1/2 < s.re) : F =ᶠ[𝓝 s] L := by
  let U := {s : ℂ | (1/2:ℝ) < s.re}
  have hc : IsPreconnected U := by
    exact (convex_halfSpace_gt Complex.reLm.isLinear (1/2:ℝ)).isPreconnected
  have hm : MeromorphicOn (F-L) U :=
    (show MeromorphicOn F U from fun z hz => (hF z hz).meromorphicAt).sub
      (fun z _ => hL.meromorphicOn z (Set.mem_univ z))
  have h2 : meromorphicOrderAt (F-L) 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have hr : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hr.filter_mono nhdsWithin_le_nhds] with z hz
    exact sub_eq_zero.mpr (he z hz)
  have hr := hm.meromorphicOrderAt_eq_top_of_isPreconnected hc
    (show (2:ℂ) ∈ U by simp [U]; norm_num) hs h2
  apply ((hF s hs).meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hL (Set.mem_univ s))).mp
  simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using meromorphicOrderAt_eq_top_iff.mp hr

def SsZeroFree : Prop :=
  ∀ {d : GaussianInt}, d ≠ 0 → ∀ χ : GaussianChar d, IsEvenChar χ → χ ≠ 1 →
  ∀ s : ℂ, 1/2 < s.re → gLFunction χ s ≠ 0

theorem ss_zeroFree_of_hecke (h : SsHecke) : SsZeroFree := by
  let K := CyclotomicField 4 ℚ
  let : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  obtain ⟨e⟩ := ss_quartic K
  let := IsPrincipalIdealRing.of_surjective e e.surjective
  intro d hd χ he hχ s hs
  have hm : Ideal.span {e d} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hd
  have hu : ∀ u : (𝓞 K)ˣ, ss_transport e χ (Ideal.Quotient.mk _ u.val) = 1 := by
    intro u
    rw [ss_transport_apply]
    exact isEvenChar_unit he (u.isUnit.map e.symm)
  obtain ⟨a,L,ha,hL,hl,hz⟩ := h K _ hm _ hu
  have han : ∀ s : ℂ, 1/2 < s.re → AnalyticAt ℂ (gLFunction χ) s :=
    fun _ hs => gLFunction_analyticAt hd he hχ hs
  have hs' := ss_mero han hL (fun t ht => ss_LSeries e hd χ a ha ht (hl t ht)) hs
  rw [hs'.eq_of_nhds]
  exact hz s hs ((analyticAt_congr hs').mp (han s hs))

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
