import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantKernelOperator
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofErgodicEigenlines
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofModuleOrbits
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofKernelEquivariance

section

namespace OddLogChowla

open MeasureTheory Filter Function ContinuousLinearMap

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- For an ergodic system, a complex isometry that multiplies every
eigenvector by a phase commutes with every invariant product kernel.
On the continuous part the kernel vanishes on both sides. -/
theorem productKernel_commutes_phase_isometry (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (J : UnitObservation (X × X)) (hJ : J.val ∘ T.diagonal.shift 1 =ᵐ[μ.prod μ] J.val)
    (L : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hL : ∀ c : ℂ, ∀ v : Lp ℂ 2 μ, pullComplex (T.preserves 1) v = c • v →
      ∃ a : Circle, L v = (a:ℂ) • v) :
    L.toContinuousLinearMap.comp (productKernel μ J) = (productKernel μ J).comp L.toContinuousLinearMap := by
  let U := pullComplex (T.preserves 1)
  let A := productKernel μ J
  let M := lpMeas ℂ ℂ (cornerFactor 2 T) 2 μ
  let : Fact (cornerFactor 2 T ≤ mX) := ⟨cornerFactor_le 2 T⟩
  have hM : M = koopmanEigenSpan T := kronecker_corner_eq_eigenSpan T hE
  let F := L.toContinuousLinearMap.comp A
  let B := A.comp L.toContinuousLinearMap
  let Q := F.eqLocus B
  have hQ : M ≤ Q := by
    rw [hM]
    apply Submodule.topologicalClosure_minimal _ _ (F.isClosed_eqLocus B)
    apply iSup_le
    intro c v hv
    have h₁ : U v = c • v := Module.End.mem_eigenspace_iff.mp hv
    by_cases hz : v = 0
    · rw [hz]
      exact Q.zero_mem
    have hT := productKernel_time T J 1 hJ
    have h₂ : U (A v) = c • A v := (DFunLike.congr_fun hT v).trans ((congrArg A h₁).trans (A.map_smul c v))
    obtain ⟨b,hb⟩ := ergodic_eigenline T hE hz h₁ h₂
    obtain ⟨a,ha⟩ := hL c v h₁
    change L (A v) = A (L v)
    calc
      _ = b • ((a:ℂ) • v) := by rw [hb,L.map_smul,ha]
      _ = (a:ℂ) • (b • v) := smul_comm b (a:ℂ) v
      _ = _ := by rw [ha,A.map_smul,hb]
  have horth (w : Lp ℂ 2 μ) (hw : w ∈ Mᗮ) : L w ∈ Mᗮ := by
    let l := innerSL ℂ (L w)
    have hk : M ≤ l.ker := by
      rw [hM]
      apply Submodule.topologicalClosure_minimal _ _ l.isClosed_ker
      apply iSup_le
      intro c v hv
      have hvM : v ∈ M := by
        rw [hM]
        exact Submodule.le_topologicalClosure _ (le_iSup (fun z : ℂ => Module.End.eigenspace U.toLinearMap z) c hv)
      obtain ⟨a,ha⟩ := hL c v (Module.End.mem_eigenspace_iff.mp hv)
      have h : inner ℂ (L w) (L v) = 0 := (L.inner_map_map ..).trans ((M.mem_orthogonal' _).mp hw v hvM)
      rw [ha,inner_smul_right] at h
      exact (mul_eq_zero.mp h).resolve_left (Circle.coe_ne_zero a)
    exact (M.mem_orthogonal' _).mpr fun v hv => hk hv
  have hz (w : Lp ℂ 2 μ) (hw : w ∈ Mᗮ) : A w = 0 := by
    have hp : kroneckerProjection T w = 0 := (M.starProjection_apply_eq_zero_iff).mpr hw
    have h := DFunLike.congr_fun (productKernel_kronecker T hE J hJ) w
    change A w = kroneckerProjection T (A (kroneckerProjection T w)) at h
    simpa only [hp,map_zero] using h
  ext v : 1
  change v ∈ Q
  let w := M.starProjection v
  have hw : w ∈ M := M.starProjection_apply_mem v
  have hv : v-w ∈ Mᗮ := M.sub_starProjection_mem_orthogonal v
  have hrest : v-w ∈ Q := by
    change L (A (v-w)) = A (L (v-w))
    rw [hz _ hv,hz _ (horth _ hv),map_zero]
  exact sub_add_cancel v w ▸ Q.add_mem hrest (hQ hw)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Function

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Equality of bounded densities follows from equality on separated tests,
also for non-product joinings. -/
theorem observations_ae_eq_of_tensor_pairings (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (J K : UnitObservation (X × Y)) (ht : ∀ a : UnitObservation X, ∀ b : UnitObservation Y,
      observationPairing ρ (a.tensor b) J = observationPairing ρ (a.tensor b) K) : J.val =ᵐ[ρ] K.val := by
  let r := J.halfDiff K
  have hz : r.val =ᵐ[ρ] 0 := by
    apply ae_zero_of_rectangle_tests
    intro a b
    let f := (a.tensor b).mul J
    let k := (a.tensor b).mul K
    have he : (∫ z, f z ∂ρ) = ∫ z, k z ∂ρ := ht a b
    calc
      _ = ∫ z, (2:ℝ)⁻¹ * (f z-k z) ∂ρ := integral_congr_ae (ae_of_all _ fun z => by
        change (J z-K z)/2 * a z.1 * b z.2 = _ * (a z.1*b z.2*J z-a z.1*b z.2*K z)
        ring)
      _ = 0 := by rw [integral_const_mul,integral_sub f.integrable k.integrable,he,sub_self,mul_zero]
  filter_upwards [hz] with z hz
  change (J z-K z)/2 = 0 at hz
  linarith

variable {μ : Measure X} [IsProbabilityMeasure μ]

/-- If the inverse change of coordinates commutes with the product-kernel
operator, its diagonal action fixes the kernel itself almost surely. -/
theorem productKernel_invariant_of_commutes (J : UnitObservation (X × X)) {p q : X → X}
    (hp : MeasurePreserving p μ μ) (hq : MeasurePreserving q μ μ) (hi : LeftInverse q p)
    (hc : (pullComplex hq).comp (productKernel μ J) = (productKernel μ J).comp (pullComplex hq)) :
    J.val ∘ Prod.map p p =ᵐ[μ.prod μ] J.val := by
  let J' := J.pullback (Prod.map p p) (hp.measurable.prodMap hp.measurable)
  apply observations_ae_eq_of_tensor_pairings (μ.prod μ) J' J
  intro a b
  let f := a.pullback q hq.measurable
  let g := b.pullback q hq.measurable
  have hab : ((f.tensor g).pullback (Prod.map p p) (hp.measurable.prodMap hp.measurable)) = a.tensor b := by
    apply UnitObservation.ext
    intro z
    change a (q (p z.1)) * b (q (p z.2)) = a z.1 * b z.2
    rw [hi,hi]
  have hpair := observationPairing_pullback (hp.prod hp) (f.tensor g) J
  rw [hab] at hpair
  apply hpair.trans
  apply Complex.ofReal_injective
  rw [←productKernel_test,←productKernel_test]
  have hf : f.toComplexL2 μ = pullComplex hq (a.toComplexL2 μ) := (pullComplex_observation hq a).symm
  have hg : g.toComplexL2 μ = pullComplex hq (b.toComplexL2 μ) := (pullComplex_observation hq b).symm
  have h := DFunLike.congr_fun hc (b.toComplexL2 μ)
  change pullComplex hq (productKernel μ J (b.toComplexL2 μ)) = productKernel μ J (pullComplex hq (b.toComplexL2 μ)) at h
  rw [hf,hg,←h]
  exact (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) q hq).inner_map_map ..

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [StandardBorelSpace Y] {η : Measure Y} [IsProbabilityMeasure η]

/-- In the ordinary square of an ergodic compact-group extension, diagonal
left translation fixes every invariant observable. Left translation need
not commute with the skew transformation on the whole space. -/
theorem invariant_square_diagonal_fiberLeft (S : StationaryIntAction Y η)
    (C : StrictFactorCocycle S (inferInstance : MeasurableSpace Y) G)
    (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (J : UnitObservation ((Y × G) × Y × G))
    (hJ : J.val ∘ (C.groupLift (compactHaarProbability G)).diagonal.shift 1
      =ᵐ[(η.prod (compactHaarProbability G)).prod (η.prod (compactHaarProbability G))] J.val) (g : G) :
    J.val ∘ Prod.map (fiberLeft g) (fiberLeft g)
      =ᵐ[(η.prod (compactHaarProbability G)).prod (η.prod (compactHaarProbability G))] J.val := by
  let E := C.groupLift (compactHaarProbability G)
  let hp := measurePreserving_fiberLeft (η := η) g
  let hq := measurePreserving_fiberLeft (η := η) g⁻¹
  let L := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) (fiberLeft g⁻¹) hq
  have hi : LeftInverse (fiberLeft (Y := Y) g⁻¹) (fiberLeft g) := fun z => Prod.ext rfl (inv_mul_cancel_left g z.2)
  exact productKernel_invariant_of_commutes J hp hq hi
    (productKernel_commutes_phase_isometry E hE J hJ L (fiberLeft_on_eigenvector S C hE g⁻¹))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] {m : MeasurableSpace Y} [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- A factor map sends ergodicity through an almost-everywhere commuting square. -/
theorem ergodic_ae_factor {p : X → Y} {U : X → X} {S : Y → Y} (hp : MeasurePreserving p μ ν)
    (hU : Ergodic U μ) (hS : Measurable S) (h : p ∘ U =ᵐ[μ] S ∘ p) : Ergodic S ν := by
  refine ⟨⟨hS,?_⟩,⟨fun s hs hi => ?_⟩⟩
  · calc
      ν.map S = (μ.map p).map S := by rw [hp.map_eq]
      _ = μ.map (S ∘ p) := Measure.map_map hS hp.measurable
      _ = μ.map (p ∘ U) := Measure.map_congr h.symm
      _ = (μ.map U).map p := (Measure.map_map hp.measurable hU.toMeasurePreserving.measurable).symm
      _ = ν := by rw [hU.toMeasurePreserving.map_eq,hp.map_eq]
  · rw [←hp.aeconst_preimage hs]
    apply hU.toPreErgodic.aeconst_set (hs.preimage hp.quasiMeasurePreserving)
    exact (h.preimage s).trans (hp.quasiMeasurePreserving.preimage_ae_eq hi)

/-- An injective representation with a measurable left inverse transports
ergodicity back from its pushforward, even with a.e. intertwining. -/
theorem ergodic_of_ae_factor_retract [MeasurableEq X] {p : X → Y} {r : Y → X} {U : X → X} {S : Y → Y}
    (hp : MeasurePreserving p μ ν) (hr : Measurable r) (hleft : LeftInverse r p)
    (hS : Ergodic S ν) (hU : Measurable U) (h : p ∘ U =ᵐ[μ] S ∘ p) : Ergodic U μ := by
  have hrmp : MeasurePreserving r ν μ := ⟨hr,by
    rw [←hp.map_eq,Measure.map_map hr hp.measurable,hleft.comp_eq_id,Measure.map_id]⟩
  apply ergodic_ae_factor hrmp hS hU
  rw [←hp.map_eq]
  apply (ae_map_iff hp.measurable.aemeasurable (measurableSet_eq_fun
    (hr.comp hS.toMeasurePreserving.measurable) (hU.comp hr))).mpr
  filter_upwards [h] with x hx
  change r (S (p x)) = U (r (p x))
  change p (U x) = S (p x) at hx
  rw [←hx,hleft,hleft]

/-- The same invertible integer action on a probability component which is
invariant under its generator. -/
def StationaryIntAction.withInvariantMeasure (T : StationaryIntAction X μ) (ρ : Measure X)
    (h : MeasurePreserving (T.shift 1) ρ ρ) : StationaryIntAction X ρ where
  shift := T.shift
  shift_zero := T.shift_zero
  shift_add := T.shift_add
  preserves k := by
    have hn (n : ℕ) : MeasurePreserving (T.shift n) ρ ρ := T.iterate_one n ▸ h.iterate n
    cases k with
    | ofNat n => exact hn n
    | negSucc n => exact (hn (n+1)).symm (T.shiftMeasurableEquiv ((n+1 : ℕ) : ℤ))

variable {G : Type*} [Group G] [MeasurableSpace G]
  {η : Measure Y}

theorem StrictFactorCocycle.exists_subgroup_model (S : StationaryIntAction Y η)
    (hS : ∀ k, @Measurable Y Y m m (S.shift k)) (C : StrictFactorCocycle S m G)
    (H : Subgroup G) [MeasurableMul₂ H] [MeasurableEq H] (hH : MeasurableSet (H : Set G)) (hc : ∀ k, ∀ᵐ y ∂η, C.val k y ∈ H) :
    ∃ D : StrictFactorCocycle S m H, ∀ k, ∀ᵐ y ∂η, ↑(D.val k y) = C.val k y := by
  obtain ⟨r,hr,hid⟩ := hH.exists_measurable_proj ⟨1,H.one_mem⟩
  let a (k : ℤ) (y : Y) := r (C.val k y)
  have ha (k : ℤ) : Measurable[m] (a k) := hr.comp (C.measurable k)
  have hv (k : ℤ) : ∀ᵐ y ∂η, (a k y : G) = C.val k y := (hc k).mono fun y hy =>
    congrArg Subtype.val (hid ⟨_,hy⟩)
  obtain ⟨D,hD⟩ := exists_strict_factorCocycle S hS a ha (by
    intro k l
    filter_upwards [hv (k+l),hv k,(S.preserves k).quasiMeasurePreserving.ae (hv l)] with y hkl hk hl
    apply Subtype.ext
    change (a (k+l) y : G) = ↑(a l (S.shift k y)) * ↑(a k y)
    rw [hkl,hk,hl,C.add])
  exact ⟨D,fun k => ((hD k).fun_comp Subtype.val).trans (hv k)⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- A measurable left inverse modulo the source measure preserves the
pushforward in the reverse direction. -/
theorem measurePreserving_ae_inverse {p : X → Y} {r : Y → X} (hp : MeasurePreserving p μ ν)
    (hr : Measurable r) (hl : r ∘ p =ᵐ[μ] id) : MeasurePreserving r ν μ := by
  refine ⟨hr,?_⟩
  rw [←hp.map_eq,Measure.map_map hr hp.measurable,Measure.map_congr hl,Measure.map_id]

/-- The opposite inverse identity holds almost surely on the pushforward. -/
theorem ae_right_inverse_of_ae_left [MeasurableEq Y] {p : X → Y} {r : Y → X} (hp : MeasurePreserving p μ ν)
    (hr : Measurable r) (hl : r ∘ p =ᵐ[μ] id) : p ∘ r =ᵐ[ν] id := by
  rw [←hp.map_eq]
  apply (ae_map_iff hp.measurable.aemeasurable (measurableSet_eq_fun (hp.measurable.comp hr) measurable_id)).mpr
  exact hl.fun_comp p

/-- Pull a cocycle through an a.e. factor between standard probability
models and recover an everywhere strict version for the new base. -/
theorem StrictFactorCocycle.exists_ae_pullback {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableEq G] [MeasurableMul₂ G] (S : StationaryIntAction Y ν) (T : StationaryIntAction X μ)
    (C : StrictFactorCocycle S (inferInstance : MeasurableSpace Y) G)
    {p : X → Y} (hp : Measurable p)
    (ht : ∀ k, p ∘ T.shift k =ᵐ[μ] S.shift k ∘ p) :
    ∃ D : StrictFactorCocycle T (inferInstance : MeasurableSpace X) G,
      ∀ k, D.val k =ᵐ[μ] C.val k ∘ p := by
  apply exists_strict_factorCocycle T (fun k => (T.preserves k).measurable) (fun k => C.val k ∘ p)
    (fun k => (C.measurable k).comp hp)
  intro k l
  filter_upwards [ht k] with x hx
  change p (T.shift k x) = S.shift k (p x) at hx
  simp only [comp_apply,hx,C.add]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
  {σ : Measure A} {μ : Measure X} {η : Measure Y}

/-- Almost-sure intertwining of two dynamics also holds for the inverse
of a measure-space isomorphism. -/
theorem inverse_ae_intertwines [MeasurableEq A] {q : A → X} {r : X → A} (hq : MeasurePreserving q σ μ)
    (hr : Measurable r) (hi : r ∘ q =ᵐ[σ] id)
    {U : A → A} {T : X → X} (hU : MeasurePreserving U σ σ) (hT : Measurable T)
    (ht : q ∘ U =ᵐ[σ] T ∘ q) : r ∘ T =ᵐ[μ] U ∘ r := by
  rw [←hq.map_eq]
  apply (ae_map_iff hq.measurable.aemeasurable (measurableSet_eq_fun (hr.comp hT) (hU.measurable.comp hr))).mpr
  filter_upwards [hi,hU.quasiMeasurePreserving.ae hi,ht] with x hx hux h
  change r (T (q x)) = U (r (q x))
  change r (q x) = x at hx
  change r (q (U x)) = U x at hux
  change q (U x) = T (q x) at h
  rw [←h,hx,hux]

/-- Transport descent of *every* invariant function across an almost-sure
isomorphism over the given factor. The factor system is unchanged. -/
theorem invariant_descent_ae_isomorphism [MeasurableEq A] (U : StationaryIntAction A σ)
    (T : StationaryIntAction X μ) (S : StationaryIntAction Y η)
    {q : A → X} {r : X → A} (hq : MeasurePreserving q σ μ) (hr : MeasurePreserving r μ σ)
    (hi : r ∘ q =ᵐ[σ] id) (ht : q ∘ U.shift 1 =ᵐ[σ] T.shift 1 ∘ q)
    {p : X → Y} {b : A → Y} (hb : p ∘ q =ᵐ[σ] b)
    (hd : ∀ F : UnitObservation X, F.val ∘ T.shift 1 =ᵐ[μ] F.val →
      ∃ K : UnitObservation Y, F.val =ᵐ[μ] K.val ∘ p ∧ K.val ∘ S.shift 1 =ᵐ[η] K.val)
    (J : UnitObservation A) (hJ : J.val ∘ U.shift 1 =ᵐ[σ] J.val) :
    ∃ K : UnitObservation Y, J.val =ᵐ[σ] K.val ∘ b ∧ K.val ∘ S.shift 1 =ᵐ[η] K.val := by
  let F := J.pullback r hr.measurable
  have ht' := inverse_ae_intertwines hq hr.measurable hi (U.preserves 1) (T.preserves 1).measurable ht
  have hF : F.val ∘ T.shift 1 =ᵐ[μ] F.val :=
    (ht'.fun_comp J.val).trans (hr.quasiMeasurePreserving.ae_eq_comp hJ)
  obtain ⟨K,hK,hinv⟩ := hd F hF
  refine ⟨K,?_,hinv⟩
  filter_upwards [hi,hb,hq.quasiMeasurePreserving.ae hK] with x hx hbase hval
  change J (r (q x)) = K (p (q x)) at hval
  change r (q x) = x at hx
  change p (q x) = b x at hbase
  rwa [hx,hbase] at hval

/-- Interchange the middle coordinates of four independent variables. -/
def interchangePairs {B C D F : Type*} (z : (B × C) × D × F) : (B × D) × C × F :=
  ((z.1.1,z.2.1),z.1.2,z.2.2)

theorem measurePreserving_interchangePairs {B C D F : Type*}
    [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace F]
    (β : Measure B) (γ : Measure C) (δ : Measure D) (ξ : Measure F) [SFinite β] [SFinite γ] [SFinite δ] [SFinite ξ] :
    MeasurePreserving interchangePairs ((β.prod γ).prod (δ.prod ξ)) ((β.prod δ).prod (γ.prod ξ)) := by
  have h₁ := measurePreserving_prodAssoc β γ (δ.prod ξ)
  have h₂ := (MeasurePreserving.id β).prod ((measurePreserving_prodAssoc γ δ ξ).symm MeasurableEquiv.prodAssoc)
  have h₃ := (MeasurePreserving.id β).prod ((Measure.measurePreserving_swap (μ := γ) (ν := δ)).prod (MeasurePreserving.id ξ))
  have h₄ := (MeasurePreserving.id β).prod (measurePreserving_prodAssoc δ γ ξ)
  have h₅ := (measurePreserving_prodAssoc β δ (γ.prod ξ)).symm MeasurableEquiv.prodAssoc
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter Set Function

noncomputable section

theorem observationPairing_project_invariant {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (T : StationaryIntAction X μ) (f J : UnitObservation X)
    (hJ : J.val ∘ T.shift 1 =ᵐ[μ] J.val) :
    observationPairing μ f J = observationPairing μ (f.conditioned μ (MeasurableSpace.invariants_le (T.shift 1))) J := by
  let hm := MeasurableSpace.invariants_le (T.shift 1)
  let K := J.conditioned μ hm
  have hK : Measurable[MeasurableSpace.invariants (T.shift 1)] K.val :=
    J.measurable.stronglyMeasurable.integral_condExpKernel.measurable
  have he : J.val =ᵐ[μ] K.val := (condExp_of_aestronglyMeasurable' hm (measurable_invariant_version T J.measurable hJ)
    J.integrable).symm.trans (condExp_ae_eq_integral_condExpKernel hm J.integrable)
  exact (observationPairing_congr EventuallyEq.rfl he).trans
    ((observationPairing_conditioned hm f K hK).trans (observationPairing_congr EventuallyEq.rfl he.symm))

variable {Y G : Type*} [MeasurableSpace Y] [MeasurableSpace G] {η : Measure Y} [IsProbabilityMeasure η]

/-- Average a bounded function over an independent probability coordinate. -/
def UnitObservation.fiberMean (ξ : Measure G) [IsProbabilityMeasure ξ] (f : UnitObservation (Y × G)) :
    UnitObservation Y where
  val y := ∫ g, f (y,g) ∂ξ
  measurable := f.measurable.stronglyMeasurable.integral_prod_right'.measurable
  unit y := by
    have h := norm_integral_le_of_norm_le_const (μ := ξ) (f := fun g => f (y,g))
      (ae_of_all _ fun g => (Real.norm_eq_abs _).trans_le (f.unit _))
    simpa only [Real.norm_eq_abs,show ξ.real univ = 1 by simp [Measure.real],mul_one] using h

theorem pairing_fiberMean (ξ : Measure G) [IsProbabilityMeasure ξ] (f : UnitObservation (Y × G)) (b : UnitObservation Y) :
    observationPairing (η.prod ξ) f (b.pullback Prod.fst measurable_fst) = observationPairing η (f.fiberMean ξ) b := by
  let w := f.mul (b.pullback Prod.fst measurable_fst)
  have h := integral_prod w.val (w.integrable (μ := η.prod ξ))
  refine h.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
  change (∫ g, f (y,g) * b y ∂ξ) = (∫ g, f (y,g) ∂ξ) * b y
  rw [integral_mul_const]

variable [StandardBorelSpace Y] [StandardBorelSpace G] {ξ : Measure G} [IsProbabilityMeasure ξ]

/-- If every invariant observable on a skew system descends to its base,
its invariant projection is obtained by integrating out the independent
fiber and then projecting onto the base invariants. -/
theorem invariant_projection_fiberMean (E : StationaryIntAction (Y × G) (η.prod ξ)) (S : StationaryIntAction Y η)
    (ht : ∀ z, (E.shift 1 z).1 = S.shift 1 z.1)
    (hd : ∀ J : UnitObservation (Y × G), J.val ∘ E.shift 1 =ᵐ[η.prod ξ] J.val →
      ∃ K : UnitObservation Y, J.val =ᵐ[η.prod ξ] K.val ∘ Prod.fst ∧ K.val ∘ S.shift 1 =ᵐ[η] K.val)
    (f : UnitObservation (Y × G)) :
    (f.conditioned (η.prod ξ) (MeasurableSpace.invariants_le (E.shift 1))).val =ᵐ[η.prod ξ]
      ((f.fiberMean ξ).conditioned η (MeasurableSpace.invariants_le (S.shift 1))).val ∘ Prod.fst := by
  let μ := η.prod ξ
  let U := f.conditioned μ (MeasurableSpace.invariants_le (E.shift 1))
  let F := f.fiberMean ξ
  let V := F.conditioned η (MeasurableSpace.invariants_le (S.shift 1))
  let L : UnitObservation (Y × G) := V.pullback Prod.fst measurable_fst
  have hf : MeasurePreserving Prod.fst μ η := measurePreserving_fst
  have hU : U.val ∘ E.shift 1 =ᵐ[μ] U.val := ae_of_all _ (f.conditioned_invariant E 1)
  have hL : L.val ∘ E.shift 1 =ᵐ[μ] L.val := ae_of_all _ fun z =>
    (congrArg V.val (ht z)).trans (F.conditioned_invariant S 1 z.1)
  have h (J : UnitObservation (Y × G)) (hJ : J.val ∘ E.shift 1 =ᵐ[μ] J.val) :
      observationPairing μ U J = observationPairing μ L J := by
    obtain ⟨K,hK,hi⟩ := hd J hJ
    let B : UnitObservation (Y × G) := K.pullback Prod.fst measurable_fst
    have hB : J.val =ᵐ[μ] B.val := hK
    calc
      _ = observationPairing μ f J := (observationPairing_project_invariant E f J hJ).symm
      _ = observationPairing μ f B := observationPairing_congr EventuallyEq.rfl hB
      _ = observationPairing η F K := pairing_fiberMean ξ f K
      _ = observationPairing η V K := observationPairing_project_invariant S F K hi
      _ = observationPairing μ L B := (observationPairing_pullback hf V K).symm
      _ = _ := observationPairing_congr EventuallyEq.rfl hB.symm
  exact observations_ae_eq_of_pairings μ U L ((h U hU).trans (observationPairing_comm μ L U)) (h L hL).symm

/-- The disintegration itself: almost every component has the original
fiber probability, independent of the corresponding base component. -/
theorem ergodicComponents_product_fiber (E : StationaryIntAction (Y × G) (η.prod ξ)) (S : StationaryIntAction Y η)
    (ht : ∀ z, (E.shift 1 z).1 = S.shift 1 z.1)
    (hd : ∀ J : UnitObservation (Y × G), J.val ∘ E.shift 1 =ᵐ[η.prod ξ] J.val →
      ∃ K : UnitObservation Y, J.val =ᵐ[η.prod ξ] K.val ∘ Prod.fst ∧ K.val ∘ S.shift 1 =ᵐ[η] K.val) :
    ∀ᵐ z ∂η.prod ξ, ergodicComponentKernel (η.prod ξ) (E.shift 1) z =
      (ergodicComponentKernel η (S.shift 1) z.1).prod ξ := by
  let μ := η.prod ξ
  let B (z : Y × G) := ergodicComponentKernel η (S.shift 1) z.1
  let A (z : Y × G) := ergodicComponentKernel μ (E.shift 1) z
  let (z : Y × G) : IsProbabilityMeasure (A z) := inferInstanceAs (IsProbabilityMeasure (ergodicComponentKernel μ (E.shift 1) z))
  let (z : Y × G) : IsProbabilityMeasure (B z) := inferInstanceAs (IsProbabilityMeasure (ergodicComponentKernel η (S.shift 1) z.1))
  apply ae_eq_probability_laws A (fun z => (B z).prod ξ)
  intro s hs
  let f := UnitObservation.indicatorOne s hs
  filter_upwards [invariant_projection_fiberMean E S ht hd f] with z hz
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  have hA : (∫ w, f w ∂A z) = (A z).real s := integral_indicator_one hs
  have hB : (∫ w, f w ∂(B z).prod ξ) = ((B z).prod ξ).real s := integral_indicator_one hs
  change (∫ w, f w ∂A z) = ∫ y, (∫ g, f (y,g) ∂ξ) ∂B z at hz
  exact hA.symm.trans (hz.trans ((integral_prod f.val (f.integrable (μ := (B z).prod ξ))).symm.trans hB))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Function Filter

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] [Group G] [MeasurableSpace G] {η : Measure Y} [IsProbabilityMeasure η]

/-- The grouped square of a group skew product has fiber group G × G. -/
def StrictFactorCocycle.onSquare {S : StationaryIntAction Y η} (D : StrictFactorCocycle S mY G) :
    StrictFactorCocycle S.diagonal (mY.prod mY) (G × G) where
  val k y := (D.val k y.1,D.val k y.2)
  measurable k := (D.measurable k).prodMap (D.measurable k)
  add k l y := Prod.ext (D.add k l y.1) (D.add k l y.2)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [StandardBorelSpace Y] [StandardBorelSpace G] [MeasurableMul₂ G] {ξ : Measure G} [IsProbabilityMeasure ξ]
  [Measure.IsMulLeftInvariant ξ]

local instance : MeasurableMul₂ (G × G) where
  measurable_mul := ((measurable_fst.comp measurable_fst).mul (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).mul (measurable_snd.comp measurable_snd))

/-- For a Haar group model over a base which carries the invariant field
of the original square, the square components have two independent Haar
coordinates. The lifted group system on almost every base component is ergodic. -/
theorem square_group_model_components (T : StationaryIntAction X μ) (S : StationaryIntAction Y η)
    (D : StrictFactorCocycle S mY G) {q : Y × G → X} {r : X → Y × G} {p : X → Y}
    (hq : MeasurePreserving q (η.prod ξ) μ) (hr : MeasurePreserving r μ (η.prod ξ))
    (hi : r ∘ q =ᵐ[η.prod ξ] id) (ht : q ∘ (D.groupLift ξ).shift 1 =ᵐ[η.prod ξ] T.shift 1 ∘ q)
    (hb : p ∘ q =ᵐ[η.prod ξ] Prod.fst)
    (hd : ∀ J : UnitObservation (X × X), J.val ∘ T.diagonal.shift 1 =ᵐ[μ.prod μ] J.val →
      ∃ K : UnitObservation (Y × Y), J.val =ᵐ[μ.prod μ] K.val ∘ Prod.map p p ∧ K.val ∘ S.diagonal.shift 1 =ᵐ[η.prod η] K.val) :
    let H := ξ.prod ξ
    let U := D.onSquare.groupLift H
    let σ := η.prod η
    (∀ᵐ z ∂σ.prod H, ergodicComponentKernel (σ.prod H) (U.shift 1) z =
      (ergodicComponentKernel σ (S.diagonal.shift 1) z.1).prod H) ∧
    ∀ᵐ y ∂σ, Ergodic (U.shift 1) ((ergodicComponentKernel σ (S.diagonal.shift 1) y).prod H) := by
  let H := ξ.prod ξ
  let σ := η.prod η
  let γ := η.prod ξ
  let U := D.onSquare.groupLift H
  let e : (Y × Y) × G × G → (Y × G) × Y × G := interchangePairs
  let d : (Y × G) × Y × G → (Y × Y) × G × G := interchangePairs
  have he : MeasurePreserving e (σ.prod H) (γ.prod γ) := measurePreserving_interchangePairs η η ξ ξ
  have hd' : MeasurePreserving d (γ.prod γ) (σ.prod H) := measurePreserving_interchangePairs η ξ η ξ
  let Q := Prod.map q q ∘ e
  let R := d ∘ Prod.map r r
  have hQ : MeasurePreserving Q (σ.prod H) (μ.prod μ) := (hq.prod hq).comp he
  have hR : MeasurePreserving R (μ.prod μ) (σ.prod H) := hd'.comp (hr.prod hr)
  have hl : MeasurePreserving (Prod.fst ∘ e) (σ.prod H) γ := measurePreserving_fst.comp he
  have hk : MeasurePreserving (Prod.snd ∘ e) (σ.prod H) γ := measurePreserving_snd.comp he
  have hinv : R ∘ Q =ᵐ[σ.prod H] id := by
    filter_upwards [hl.quasiMeasurePreserving.ae hi,hk.quasiMeasurePreserving.ae hi] with z h₁ h₂
    change r (q (e z).1) = (e z).1 at h₁
    change r (q (e z).2) = (e z).2 at h₂
    exact congrArg d (show (r (q (e z).1),r (q (e z).2)) = e z from Prod.ext h₁ h₂)
  have heq : Q ∘ U.shift 1 =ᵐ[σ.prod H] T.diagonal.shift 1 ∘ Q := by
    filter_upwards [hl.quasiMeasurePreserving.ae ht,hk.quasiMeasurePreserving.ae ht] with z h₁ h₂
    exact Prod.ext h₁ h₂
  have hbase : (Prod.map p p) ∘ Q =ᵐ[σ.prod H] Prod.fst := by
    filter_upwards [hl.quasiMeasurePreserving.ae hb,hk.quasiMeasurePreserving.ae hb] with z h₁ h₂
    exact Prod.ext h₁ h₂
  have hdesc := invariant_descent_ae_isomorphism U T.diagonal S.diagonal hQ hR hinv heq hbase hd
  have hcomp := ergodicComponents_product_fiber U S.diagonal (fun _ => rfl) hdesc
  refine ⟨hcomp,?_⟩
  have h := (ae_ergodic_ergodicComponentKernel (U.preserves 1)).and hcomp
  have hflat : ∀ᵐ z ∂σ.prod H, Ergodic (U.shift 1) ((ergodicComponentKernel σ (S.diagonal.shift 1) z.1).prod H) :=
    h.mono fun _ hx => hx.2 ▸ hx.1
  filter_upwards [Measure.ae_ae_of_ae_prod hflat] with y hy
  exact hy.exists.choose_spec

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Set

noncomputable section

variable {X Y : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  [mY : MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : Measure Y} [IsProbabilityMeasure ν] {T : StationaryIntAction X μ} {S : StationaryIntAction Y ν}
  {p : X → Y} {hp : MeasurePreserving p μ ν}

/-- The coordinatewise map of two cubes, including the map on all punctured
coordinates. Its whole-tensor identity transports cube moments. -/
structure AECubeCoordinateFactor (P : CubeCoordinates T) (Q : CubeCoordinates S)
    (hp : MeasurePreserving p μ ν) where
  full : P.cube.Space → Q.cube.Space
  other : P.Other → Q.Other
  preserves : MeasurePreserving full P.cube.measure Q.cube.measure
  measurable : Measurable other
  time_ae : ∀ k, ∀ᵐ z ∂P.cube.measure, full (P.cube.diagonal.shift k z) = Q.cube.diagonal.shift k (full z)
  origin : ∀ z, p (P.cube.origin z) = Q.cube.origin (full z)
  punctured : ∀ z, other (P.puncture z) = Q.puncture (full z)
  tensor : ∀ (f : UnitObservation Y) z, P.whole (f.pullback p hp.measurable) z = Q.whole f (full z)

def AECubeCoordinateFactor.step {P : CubeCoordinates T} {Q : CubeCoordinates S} (F : AECubeCoordinateFactor P Q hp) :
    AECubeCoordinateFactor P.step Q.step hp where
  full := Prod.map F.full F.full
  other := Prod.map F.other F.full
  preserves := relativeSquare_map_ae_factor P.cube.diagonal Q.cube.diagonal F.full F.preserves (fun n => F.time_ae n)
  measurable := F.measurable.prodMap F.preserves.measurable
  time_ae k := by
    have hf : MeasurePreserving Prod.fst P.step.cube.measure P.cube.measure :=
      ⟨measurable_fst,relativeSquare_map_fst P.cube.measure _⟩
    have hs : MeasurePreserving Prod.snd P.step.cube.measure P.cube.measure :=
      ⟨measurable_snd,relativeSquare_map_snd P.cube.measure _⟩
    filter_upwards [hf.quasiMeasurePreserving.ae (F.time_ae k),hs.quasiMeasurePreserving.ae (F.time_ae k)] with z h₁ h₂
    exact Prod.ext h₁ h₂
  origin z := F.origin z.1
  punctured z := Prod.ext (F.punctured z.1) rfl
  tensor f z := congrArg₂ (· * ·) (F.tensor f z.1) (F.tensor f z.2)

structure CubeCoordinateFactor (P : CubeCoordinates T) (Q : CubeCoordinates S)
    (hp : MeasurePreserving p μ ν) extends AECubeCoordinateFactor P Q hp where
  time : ∀ k z, full (P.cube.diagonal.shift k z) = Q.cube.diagonal.shift k (full z)

def CubeCoordinateFactor.step {P : CubeCoordinates T} {Q : CubeCoordinates S} (F : CubeCoordinateFactor P Q hp) :
    CubeCoordinateFactor P.step Q.step hp where
  toAECubeCoordinateFactor := F.toAECubeCoordinateFactor.step
  time k z := Prod.ext (F.time k z.1) (F.time k z.2)

def fullCubeCoordinateFactorAE (h : ∀ k, ∀ᵐ x ∂μ, p (T.shift k x) = S.shift k (p x)) (d : ℕ) :
    AECubeCoordinateFactor (fullCubeCoordinates d T) (fullCubeCoordinates d S) hp := by
  induction d with
  | zero =>
    exact { full := p, other := fun _ => PUnit.unit, preserves := hp, measurable := measurable_const,
            time_ae := h, origin := fun _ => rfl, punctured := fun _ => rfl, tensor := fun _ _ => rfl }
  | succ _ ih => exact ih.step

def fullCubeCoordinateFactor (h : ∀ k x, p (T.shift k x) = S.shift k (p x)) (d : ℕ) :
    CubeCoordinateFactor (fullCubeCoordinates d T) (fullCubeCoordinates d S) hp := by
  induction d with
  | zero =>
    exact { full := p, other := fun _ => PUnit.unit, preserves := hp, measurable := measurable_const,
            time := h, time_ae := fun k => ae_of_all _ (h k), origin := fun _ => rfl,
            punctured := fun _ => rfl, tensor := fun _ _ => rfl }
  | succ _ h => exact h.step

/-- Pullback along a factor intertwines the genuine cube measures in all orders. -/
theorem cubeMoment_pullback_ae_factor (h : ∀ k, ∀ᵐ x ∂μ, p (T.shift k x) = S.shift k (p x)) (d : ℕ)
    (f : UnitObservation Y) : cubeMoment d T (f.pullback p hp.measurable) = cubeMoment d S f := by
  let F := fullCubeCoordinateFactorAE (hp := hp) h d
  let Q := fullCubeCoordinates d S
  rw [cubeMoment_eq_full_coordinates,cubeMoment_eq_full_coordinates]
  have hint := integral_map (μ := (fullCubeCoordinates d T).cube.measure) (φ := F.full) F.preserves.measurable.aemeasurable (Q.whole f).measurable.aestronglyMeasurable
  rw [F.preserves.map_eq] at hint
  exact (integral_congr_ae (ae_of_all _ (F.tensor f))).trans hint.symm

theorem cubeMoment_pullback_factor (h : ∀ k x, p (T.shift k x) = S.shift k (p x)) (d : ℕ)
    (f : UnitObservation Y) : cubeMoment d T (f.pullback p hp.measurable) = cubeMoment d S f :=
  cubeMoment_pullback_ae_factor (hp := hp) (fun k => ae_of_all _ (h k)) d f

/-- The pullback of a recoverable event is recoverable on the extension. -/
theorem measurable_cornerFactor_map_ae (hp : MeasurePreserving p μ ν) (h : ∀ k, ∀ᵐ x ∂μ, p (T.shift k x) = S.shift k (p x)) (d : ℕ) :
    @Measurable X Y (cornerFactor d T) (cornerFactor d S) p := by
  let P := fullCubeCoordinates d T
  let Q := fullCubeCoordinates d S
  let F := fullCubeCoordinateFactorAE (hp := hp) h d
  intro s hs
  obtain ⟨hs,t,ht,he⟩ := hs
  refine ⟨hp.measurable hs,F.other ⁻¹' t,F.measurable ht,?_⟩
  filter_upwards [F.preserves.quasiMeasurePreserving.preimage_ae_eq he] with z hz
  change p (P.cube.origin z) ∈ s ↔ F.other (P.puncture z) ∈ t
  rw [F.origin,F.punctured]
  exact hz

theorem measurable_cornerFactor_map (hp : MeasurePreserving p μ ν) (h : ∀ k x, p (T.shift k x) = S.shift k (p x)) (d : ℕ) :
    @Measurable X Y (cornerFactor d T) (cornerFactor d S) p :=
  measurable_cornerFactor_map_ae hp (fun k => ae_of_all _ (h k)) d

end

end OddLogChowla

end
