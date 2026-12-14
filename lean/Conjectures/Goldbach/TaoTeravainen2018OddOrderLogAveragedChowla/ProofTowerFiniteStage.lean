import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSmallCentralSection
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofFiniteCharacterQuotient
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantFiberPhaseDescent
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofWeakDualOrbitModel
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPoweredPairLawInvariance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSquareTypeRootInduction
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCircleMotionOperator
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofBirkhoffLp
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPairLimitCentralSymmetry
import Mathlib.Probability.Martingale.Convergence

section

namespace OddLogChowla

open Function Set Filter
open scoped Topology Pointwise Real

noncomputable section

variable {G H : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- On the common kernel of finitely many characters, a local scalar
extension splits by a continuous homomorphism into any prescribed identity
neighborhood. The target projection may have open proper image. -/
theorem finite_kernel_scalar_section (p : H →* G) (j : ContinuousMonoidHom Circle H) (hj : Injective j)
    (hj0 : ∀ c, p (j c) = 1) (hcentral : ∀ c h, Commute (j c) h)
    (M : H → ℂ) (hM : Continuous M) (h₁ : M 1 = 1)
    (hkernel : ∀ h, p h = 1 → M h ≠ 0 → h = j (meanDirection (M h)))
    (hlocal : ∃ (θ : G → H) (V : Set G), IsOpen V ∧ 1 ∈ V ∧ θ 1 = 1 ∧
      ∀ s ∈ V, ContinuousAt θ s ∧ p (θ s) = s)
    {O : Set H} (hO : O ∈ 𝓝 1) :
    ∃ (F : Finset (ContinuousMonoidHom G Circle)) (φ : ContinuousMonoidHom (finiteCharacterMap F).ker H),
      ∀ u, p (φ u) = u.val ∧ φ u ∈ O := by
  classical
  obtain ⟨B,hB,_,_,hBB⟩ := exists_closed_nhds_one_inv_eq_mul_subset hO
  let C (t : ℝ) := j (Circle.exp (-t))
  have hC : Continuous C := j.continuous.comp (Circle.exp.continuous.comp continuous_neg)
  have hC0 : C 0 = 1 := by simp [C]
  obtain ⟨e,he,heB⟩ := Metric.mem_nhds_iff.mp (hC.continuousAt.preimage_mem_nhds (hC0.symm ▸ hB))
  let r := min (π/4) (e/2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrπ : r ≤ π/4 := min_le_left _ _
  have hsmall (t : ℝ) (ht : |t| ≤ r) : C t ∈ B := by
    apply heB
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (ht.trans (min_le_right _ _)).trans_lt (by linarith)
  obtain ⟨θ,V,hV,hV1,hθ1,hθ⟩ := hlocal
  let d (z : G × G) := θ z.1*θ z.2/θ (z.1*z.2)
  let m (z : G × G) := M (d z)
  let β (z : G × G) := meanDirection (m z)
  have hθc := (hθ 1 hV1).1
  have hdc : ContinuousAt d (1,1) := by
    have h₁ : ContinuousAt (θ ∘ Prod.fst) ((1,1) : G × G) := ContinuousAt.comp (f := Prod.fst) (x := (1,1)) hθc continuous_fst.continuousAt
    have h₂ : ContinuousAt (θ ∘ Prod.snd) ((1,1) : G × G) := ContinuousAt.comp (f := Prod.snd) (x := (1,1)) hθc continuous_snd.continuousAt
    have h₃ : ContinuousAt θ ((1:G)*1) := by simpa only [one_mul] using hθc
    exact (h₁.mul h₂).div' (ContinuousAt.comp (f := fun z : G × G => z.1*z.2) (x := (1,1)) h₃ (continuous_fst.mul continuous_snd).continuousAt)
  have hm : ContinuousAt m (1,1) := hM.continuousAt.comp hdc
  have hm1 : m (1,1) = 1 := by simp [m,d,hθ1,h₁]
  have hsl : m (1,1) ∈ Complex.slitPlane := hm1.symm ▸ Complex.one_mem_slitPlane
  have ha : β (1,1) ∈ Circle.centeredArc r := by
    change meanDirection (m (1,1)) ∈ _
    rw [hm1,meanDirection_one]
    exact ⟨0,by simpa using hr,Circle.exp_zero⟩
  have hb : ContinuousAt β (1,1) := (continuousAt_meanDirection hsl).comp hm
  obtain ⟨U,hU,W,hW,hprod⟩ := mem_nhds_prod_iff.mp
    (inter_mem (hm.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hsl))
      (hb.preimage_mem_nhds ((Circle.isOpen_centeredArc r).mem_nhds ha)))
  have hBθ : θ ⁻¹' B ∈ 𝓝 1 := hθc.preimage_mem_nhds (hθ1.symm ▸ hB)
  obtain ⟨F,hF⟩ := finite_character_kernel_mem_nhds
    (inter_mem (inter_mem (hV.mem_nhds hV1) hBθ) (inter_mem hU hW))
  let K := (finiteCharacterMap F).ker
  have hK : IsClosed (K : Set G) := isClosed_singleton.preimage (finiteCharacterMap_continuous F)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have hv (u : K) := hF u.val ((finiteCharacterMap_ker F).mp u.property)
  have hpair (u v : K) : m (u.val,v.val) ∈ Complex.slitPlane ∧ β (u.val,v.val) ∈ Circle.centeredArc r :=
    hprod ⟨(hv u).2.1,(hv v).2.2⟩
  let Θ : C(K,H) := ⟨fun u => θ u.val,continuous_iff_continuousAt.mpr
    (fun u => ((hθ u.val (hv u).1.1).1).comp continuous_subtype_val.continuousAt)⟩
  let δ (u v : K) := β (u.val,v.val)
  have hδ : Continuous (uncurry δ) := by
    let k (z : K × K) := Θ z.1*Θ z.2/Θ (z.1*z.2)
    have hk : Continuous k := ((Θ.continuous.comp continuous_fst).mul (Θ.continuous.comp continuous_snd)).div'
      (Θ.continuous.comp (continuous_fst.mul continuous_snd))
    exact continuous_iff_continuousAt.mpr (fun z => ContinuousAt.comp (f := M ∘ k) (x := z)
      (continuousAt_meanDirection (hpair z.1 z.2).1) (hM.comp hk).continuousAt)
  have hd (u v : K) : Θ u * Θ v = j (δ u v) * Θ (u*v) := by
    apply (div_eq_iff_eq_mul).mp
    apply hkernel
    · change p (θ u.val * θ v.val / θ (u*v).val) = 1
      rw [map_div,map_mul,(hθ u.val (hv u).1.1).2,(hθ v.val (hv v).1.1).2,(hθ (u*v).val (hv (u*v)).1.1).2]
      exact div_self' _
    · exact Complex.slitPlane_ne_zero (hpair u v).1
  obtain ⟨b,φ,hbr,hφ⟩ := split_small_central_section j hj Θ δ hδ
    (fun c u => hcentral c (Θ u)) hd hrπ (fun u v => (hpair u v).2)
  refine ⟨F,φ,fun u => ⟨?_,?_⟩⟩
  · rw [hφ,map_mul]
    rw [hj0,one_mul]
    exact (hθ u.val (hv u).1.1).2
  · rw [hφ]
    exact hBB (mul_mem_mul (hsmall _ (hbr u)) (hv u).1.2)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped Topology Real

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {S : StationaryIntAction Y η} (C : StrictFactorCocycle S mY G)

theorem quasiFiberLift_closed (q : FiberPhase η G) : IsClosed (quasiFiberLift C q : Set (FiberMotion η G × Circle)) := by
  let γ := η.prod (compactHaarProbability G)
  let E := C.groupLift (compactHaarProbability G)
  have he : (quasiFiberLift C q : Set (FiberMotion η G × Circle)) = {h | h.1.left*fiberPhasePull h.1.right q =
      q*(AEEqFun.const (Y × G) h.2*phasePull (E.preserves 1) h.1.left)} := Set.ext fun x => quasiFiberLift_mem_iff C q x.1 x.2
  rw [he]
  let L := continuous_fiberMotion_left (η := η) (G := G) |>.comp (continuous_fst (Y := Circle))
  let R := continuous_fiberMotion_right (η := η) (G := G) |>.comp (continuous_fst (Y := Circle))
  exact isClosed_eq (L.mul (continuous_fiberPhaseAction.comp (R.prodMk continuous_const))) (continuous_const.mul
    (((continuous_circlePhaseConst γ).comp continuous_snd).mul ((continuous_phasePull _).comp L)))

omit [StandardBorelSpace Y] in
theorem continuous_quasiFiberLiftScalar (q : FiberPhase η G) : Continuous (quasiFiberLiftScalar C q) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk _ continuous_const
  apply fiberMotion_isometry.isEmbedding.isInducing.continuous_iff.mpr
  exact (continuous_circlePhaseConst (η.prod (compactHaarProbability G))).prodMk continuous_const

omit [StandardBorelSpace Y] in
theorem quasiFiberLift_kernel_scalar (q : FiberPhase η G)
    (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (h : quasiFiberLift C q) (hp : quasiFiberLiftBase C q h = 1)
    (hm : circlePhaseMean (η.prod (compactHaarProbability G)) h.val.1.left ≠ 0) :
    ∃ c, h = quasiFiberLiftScalar C q c := by
  let γ := η.prod (compactHaarProbability G)
  let E := C.groupLift (compactHaarProbability G)
  let b := h.val.1.left
  let c := h.val.2
  have hu : h.val.1.right = 1 := hp
  have he := (quasiFiberLift_mem_iff C q h.val.1 c).mp h.property
  rw [hu,fiberPhasePull_one,mul_comm h.val.1.left] at he
  have he' : b = AEEqFun.const (Y × G) c * phasePull (E.preserves 1) b := mul_left_cancel he
  have em : circlePhaseMean γ (phasePull (E.preserves 1) b) = circlePhaseMean γ b := by
    simp only [circlePhaseMean_integral]
    exact (integral_congr_ae ((AEEqFun.coeFn_compMeasurePreserving b (E.preserves 1)).fun_comp
      (fun v : Circle => (v:ℂ)))).trans ((E.preserves 1).integral_comp (E.shiftMeasurableEquiv 1).measurableEmbedding
        (fun x => (b x:ℂ)))
  have mean := congrArg (circlePhaseMean γ) he'
  rw [circlePhaseMean_const_mul,em] at mean
  have hc : c = 1 := Circle.ext (mul_right_cancel₀ hm (mean.symm.trans (one_mul _).symm))
  rw [hc] at he'
  have ht : b = phasePull (E.preserves 1) b := by simpa only [show (AEEqFun.const (Y × G) 1 : FiberPhase η G) = 1 from rfl,one_mul] using he'
  have hInv : (fun x => b (E.shift 1 x)) =ᵐ[γ] b := (AEEqFun.coeFn_compMeasurePreserving b (E.preserves 1)).symm.trans
    (ae_of_all _ fun x => congrArg (fun g : FiberPhase η G => g x) ht.symm)
  obtain ⟨d,hd⟩ := hE.ae_eq_const_of_ae_eq_comp₀ b.measurable.nullMeasurable hInv
  exact ⟨d,Subtype.ext (Prod.ext (SemidirectProduct.ext (AEEqFun.ext (hd.trans (AEEqFun.coeFn_const _ d).symm)) hu) hc)⟩

set_option maxHeartbeats 600000 in
/-- Every finite-type circle coordinate on a Haar extension has, on the
common kernel of finitely many characters, a homomorphic family of lifts
with trivial time scalar. -/
theorem finite_kernel_pure_quasiFiber_lift
    (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (q : Y × G → Circle) (hq : Measurable q) (k : ℕ)
    (ht : HasCubePhase (C.groupLift (compactHaarProbability G)) (k+2) q) :
    let Q : FiberPhase η G := AEEqFun.mk q hq.aestronglyMeasurable
    ∃ (F : Finset (ContinuousMonoidHom G Circle)) (φ : ContinuousMonoidHom (finiteCharacterMap F).ker (quasiFiberLift C Q)),
      ∀ u, (φ u).val.1.right = u.val ∧ (φ u).val.2 = 1 := by
  let γ := η.prod (compactHaarProbability G)
  let Q : FiberPhase η G := AEEqFun.mk q hq.aestronglyMeasurable
  let H : Type _ := quasiFiberLift C Q
  let : PolishSpace H := (quasiFiberLift_closed C Q).polishSpace
  let p := quasiFiberLiftBase C Q
  let j : ContinuousMonoidHom Circle H := ⟨quasiFiberLiftScalar C Q,continuous_quasiFiberLiftScalar C Q⟩
  let M (h : H) := circlePhaseMean γ h.val.1.left
  let c : H →* Circle := (MonoidHom.snd (FiberMotion η G) Circle).comp (quasiFiberLift C Q).subtype
  have hc : Continuous c := continuous_snd.comp continuous_subtype_val
  have hp : Continuous p := continuous_fiberMotion_right.comp (continuous_fst.comp continuous_subtype_val)
  have hM : Continuous M := (continuous_circlePhaseMean γ).comp (continuous_fiberMotion_left.comp (continuous_fst.comp continuous_subtype_val))
  have h₁ : M 1 = 1 := circlePhaseMean_one γ
  have hscale (d : Circle) (h : H) : M (j d*h) = (d:ℂ)*M h := by
    change circlePhaseMean γ (AEEqFun.const _ d*fiberPhasePull 1 h.val.1.left) = _
    rw [fiberPhasePull_one,circlePhaseMean_const_mul]
  have hker := quasiFiberLift_kernel_scalar C Q hE
  have hopen : IsOpen (p.range : Set G) := quasiFiberLift_range_open C hE q hq k ht
  let : CompactSpace p.range := isCompact_iff_compactSpace.mp (p.range.isClosed_of_isOpen hopen).isCompact
  have hr : IsOpenMap p.rangeRestrict := scalar_lift_projection_open p.rangeRestrict (hp.subtype_mk _)
    p.rangeRestrict_surjective j.toMonoidHom j.continuous (fun _ => Subtype.ext rfl) M hM h₁ hscale
    (fun h he hn => hker h (congrArg Subtype.val he) hn)
  have ho : IsOpenMap p := hopen.isOpenEmbedding_subtypeVal.isOpenMap.comp hr
  have localS := scalar_local_section p hp ho j.toMonoidHom j.continuous (fun _ => rfl) M hM h₁ hscale hker
  have det (h : H) (he : p h = 1) (hn : M h ≠ 0) : h = j (meanDirection (M h)) := by
    obtain ⟨d,hd⟩ := hker h he hn
    change h = j d at hd
    rw [hd]
    have hmd := hscale d 1
    rw [mul_one,h₁,mul_one] at hmd
    rw [hmd,meanDirection_coe]
  have hO : c ⁻¹' Circle.centeredArc (π/4) ∈ 𝓝 1 := hc.continuousAt.preimage_mem_nhds
    ((Circle.isOpen_centeredArc _).mem_nhds (by
      rw [map_one]; exact ⟨0,by change |(0:ℝ)| < π/4; rw [abs_zero]; positivity,Circle.exp_zero⟩))
  obtain ⟨F,φ,hφ⟩ := finite_kernel_scalar_section p j (quasiFiberLiftScalar_injective C Q) (fun _ => rfl)
    (quasiFiberLiftScalar_commute C Q) M hM h₁ det localS hO
  have hc₀ := circle_hom_trivial_of_small_arc (c.comp φ.toMonoidHom) (fun u => (hφ u).2)
  exact ⟨F,φ,fun u => ⟨(hφ u).1,DFunLike.congr_fun hc₀ u⟩⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

variable {Y G : Type*} [MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [MeasurableSpace G] [BorelSpace G] in
instance finiteCharacterKernel_compact (F : Finset (ContinuousMonoidHom G Circle)) : CompactSpace (finiteCharacterMap F).ker :=
  isCompact_iff_compactSpace.mp (isClosed_singleton.preimage (finiteCharacterMap_continuous F)).isCompact

/-- In finite-character coordinates the remaining kernel has exactly Haar
law, independent of the joint base. Its full right action is intertwined
pointwise by this measurable equivalence. -/
theorem finite_character_kernel_coordinates (F : Finset (ContinuousMonoidHom G Circle)) :
    ∃ e : (Y × G) ≃ᵐ ((Y × FiniteCharacterImage F) × (finiteCharacterMap F).ker),
      MeasurePreserving e (η.prod (compactHaarProbability G))
        ((η.prod (compactHaarProbability (FiniteCharacterImage F))).prod (compactHaarProbability (finiteCharacterMap F).ker)) ∧
      (∀ z, (e z).1 = (z.1,finiteCharacterProjection F z.2)) ∧
      ∀ (u : (finiteCharacterMap F).ker) z, e (fiberRight u.val z) = fiberRight u (e z) := by
  let K := (finiteCharacterMap F).ker
  let π := finiteCharacterProjection F
  have hπ := finiteCharacterProjection_haar F
  obtain ⟨s,hs,hsπ⟩ := exists_borel_section_of_compact (finiteCharacterProjection_continuous F)
    (finiteCharacterMap F).rangeRestrict_surjective
  let κ (g : G) : K := ⟨(s (π g))⁻¹*g,by
    change finiteCharacterMap F ((s (π g))⁻¹*g) = 1
    rw [map_mul,map_inv,show finiteCharacterMap F (s (π g)) = finiteCharacterMap F g from congrArg Subtype.val (hsπ (π g)),inv_mul_cancel]⟩
  have hκ : Measurable κ := ((hs.comp hπ.measurable).inv.mul measurable_id).subtype_mk
  have hπK (u : K) : π u.val = 1 := Subtype.ext u.property
  have hπr (g : G) (u : K) : π (g*u.val) = π g := by rw [map_mul,hπK,mul_one]
  have hκr (g : G) (u : K) : κ (g*u.val) = κ g*u := by
    apply Subtype.ext
    change (s (π (g*u.val)))⁻¹*(g*u.val) = (s (π g))⁻¹*g*u.val
    rw [hπr,mul_assoc]
  let e : (Y × G) ≃ᵐ ((Y × FiniteCharacterImage F) × K) := {
    toFun z := ((z.1,π z.2),κ z.2)
    invFun z := (z.1.1,s z.1.2*z.2.val)
    left_inv z := Prod.ext rfl (mul_inv_cancel_left _ _)
    right_inv := by
      rintro ⟨⟨y,g⟩,u⟩
      have he : π (s g*u.val) = g := (hπr _ u).trans (hsπ g)
      refine Prod.ext (Prod.ext rfl he) (Subtype.ext ?_)
      change (s (π (s g*u.val)))⁻¹*(s g*u.val) = u.val
      rw [he,inv_mul_cancel_left]
    measurable_toFun := (measurable_fst.prodMk (hπ.measurable.comp measurable_snd)).prodMk (hκ.comp measurable_snd)
    measurable_invFun := (measurable_fst.comp measurable_fst).prodMk
      ((hs.comp (measurable_snd.comp measurable_fst)).mul (measurable_subtype_coe.comp measurable_snd)) }
  refine ⟨e,?_,fun _ => rfl,fun u z => Prod.ext (Prod.ext rfl (hπr z.2 u)) (hκr z.2 u)⟩
  apply joint_law_of_vertical_right_shifts (compactHaarProbability K) (Prod.map (id : Y → Y) π)
    ((MeasurePreserving.id η).prod hπ) (fun z => κ z.2) (hκ.comp measurable_snd)
  intro u
  exact ⟨fiberRight u.val,measurePreserving_fiberRight u.val,fun z => ⟨Prod.ext rfl (hπr z.2 u),hκr z.2 u⟩⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {S : StationaryIntAction Y η} (C : StrictFactorCocycle S mY G)

/-- A finite-type circle cocycle on an ergodic compact abelian Haar
extension is cohomologous to a Borel cocycle on the image of finitely
many vertical characters. This is the free skew-product case of HK 9.7. -/
theorem finite_character_type_descent
    (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (q : Y × G → Circle) (hq : Measurable q) (k : ℕ)
    (ht : HasCubePhase (C.groupLift (compactHaarProbability G)) (k+2) q) :
    let E := C.groupLift (compactHaarProbability G)
    ∃ (F : Finset (ContinuousMonoidHom G Circle)) (τ : Y × FiniteCharacterImage F → Circle) (b : Y × G → Circle),
      Measurable τ ∧ Measurable b ∧ ∀ᵐ z ∂η.prod (compactHaarProbability G),
        q z = τ (z.1,finiteCharacterProjection F z.2)*(b (E.shift 1 z)/b z) := by
  let γ := η.prod (compactHaarProbability G)
  let E := C.groupLift (compactHaarProbability G)
  let Q : FiberPhase η G := AEEqFun.mk q hq.aestronglyMeasurable
  obtain ⟨F,φ,hφ⟩ := finite_kernel_pure_quasiFiber_lift C hE q hq k ht
  let K := (finiteCharacterMap F).ker
  let H := compactHaarProbability K
  let W := Y × FiniteCharacterImage F
  let σ := η.prod (compactHaarProbability (FiniteCharacterImage F))
  obtain ⟨e,he,heπ,het⟩ := finite_character_kernel_coordinates (η := η) F
  have he's (u : K) (w : W × K) : e.symm (fiberRight u w) = fiberRight u.val (e.symm w) := by
    apply e.injective
    rw [e.apply_symm_apply,het,e.apply_symm_apply]
  let P (u : K) := (φ u).val.1.left
  have hP : Continuous P := continuous_fiberMotion_left.comp (continuous_fst.comp (continuous_subtype_val.comp φ.continuous))
  borelize (FiberPhase η G)
  obtain ⟨J,hJ,hrep⟩ := joint_circle_phase_representative γ P hP.measurable
  let A (u : K) : FiberPhase η G := AEEqFun.mk (fun z => J (u,z)) (hJ.comp measurable_prodMk_left).aestronglyMeasurable
  have ha (u : K) : A u = P u := AEEqFun.ext ((AEEqFun.coeFn_mk _ _).trans (hrep u))
  have hJc (u v : K) : ∀ᵐ z ∂γ, J (u*v,z) = J (u,z)*J (v,fiberRight u.val z) := by
    apply AEEqFun.mk_eq_mk.mp (show A (u*v) = A u*fiberPhasePull u.val (A v) from ?_)
    simp only [ha]
    have hh := congrArg (fun x : quasiFiberLift C Q => x.val.1.left) (map_mul φ u v)
    change P (u*v) = P u*fiberPhasePull (φ u).val.1.right (P v) at hh
    rwa [(hφ u).1] at hh
  have cov (u : K) : ∀ᵐ z ∂γ, J (u,z)*q (fiberRight u.val z) = q z*J (u,E.shift 1 z) := by
    apply AEEqFun.mk_eq_mk.mp (show A u*fiberPhasePull u.val Q = Q*phasePull (E.preserves 1) (A u) from ?_)
    rw [ha]
    have hh := (quasiFiberLift_mem_iff C Q (φ u).val.1 (φ u).val.2).mp (φ u).property
    rw [(hφ u).1,(hφ u).2] at hh
    simpa only [show (AEEqFun.const (Y × G) 1 : FiberPhase η G) = 1 from rfl,one_mul] using hh
  let B (p : K × (W × K)) := J (p.1,e.symm p.2)
  have hB : Measurable B := hJ.comp (measurable_fst.prodMk (e.symm.measurable.comp measurable_snd))
  obtain ⟨b',hb',hg⟩ := exists_free_vertical_gauge (η := σ) B hB (fun u v => by
    filter_upwards [(he.symm e).quasiMeasurePreserving.ae (hJc u v)] with z hz
    change J (u*v,e.symm z) = J (u,e.symm z)*J (v,e.symm (fiberRight u z))
    rwa [he's])
  let b := b' ∘ e
  have hb := hb'.comp e.measurable
  have hgb (u : K) : ∀ᵐ z ∂γ, b (fiberRight u.val z) = J (u,z)*b z := by
    filter_upwards [he.quasiMeasurePreserving.ae (hg u)] with z hz
    change b' (fiberRight u (e z)) = J (u,e.symm (e z))*b' (e z) at hz
    simpa only [b,comp_apply,het,e.symm_apply_apply] using hz
  let r (z : Y × G) := q z/(b (E.shift 1 z)/b z)
  have hm : Measurable r := hq.div ((hb.comp (E.preserves 1).measurable).div hb)
  have hinv (u : K) : ∀ᵐ z ∂γ, r (fiberRight u.val z) = r z := by
    filter_upwards [cov u,hgb u,(E.preserves 1).quasiMeasurePreserving.ae (hgb u)] with z hz hzB hzT
    have co : fiberRight u.val (E.shift 1 z) = E.shift 1 (fiberRight u.val z) := Prod.ext rfl (mul_assoc _ _ _)
    have hrq : q (fiberRight u.val z) = (J (u,E.shift 1 z)/J (u,z))*q z := by
      apply mul_left_cancel (a := J (u,z))
      rw [hz]
      calc
        _ = (J (u,E.shift 1 z)/J (u,z)*J (u,z))*q z := by rw [div_mul_cancel,mul_comm]
        _ = _ := by ac_rfl
    change q (fiberRight u.val z) / (b (E.shift 1 (fiberRight u.val z))/b (fiberRight u.val z)) = _
    rw [←co,hzT,hzB,hrq,mul_div_mul_comm,mul_div_mul_left_eq_div]
  obtain ⟨τ,hτ,hr⟩ := exists_base_of_right_invariant (η := σ) (r ∘ e.symm) (hm.comp e.symm.measurable) (fun u => by
    filter_upwards [(he.symm e).quasiMeasurePreserving.ae (hinv u)] with z hz
    simpa only [comp_apply,he's] using hz)
  refine ⟨F,τ,b,hτ,hb,?_⟩
  filter_upwards [he.quasiMeasurePreserving.ae hr] with z hz
  have hh : r z = τ (z.1,finiteCharacterProjection F z.2) := by
    simpa only [comp_apply,e.symm_apply_apply,heπ] using hz
  exact div_eq_iff_eq_mul.mp hh

/-- A finite list of circle coordinates uses one common finite-character
factor and one torus-valued transfer. -/
theorem finite_torus_type_descent {ι : Type*} [Fintype ι]
    (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (q : Y × G → ι → Circle) (hq : Measurable q) (k : ℕ)
    (ht : ∀ i, HasCubePhase (C.groupLift (compactHaarProbability G)) (k+2) (fun z => q z i)) :
    let E := C.groupLift (compactHaarProbability G)
    ∃ (F : Finset (ContinuousMonoidHom G Circle))
      (τ : Y × FiniteCharacterImage F → ι → Circle) (b : Y × G → ι → Circle),
      Measurable τ ∧ Measurable b ∧ ∀ᵐ z ∂η.prod (compactHaarProbability G),
        q z = τ (z.1,finiteCharacterProjection F z.2)*(b (E.shift 1 z)/b z) := by
  classical
  choose L D B hD hB he using fun i => finite_character_type_descent C hE (fun z => q z i)
    ((measurable_pi_apply i).comp hq) k (ht i)
  let F := Finset.univ.biUnion L
  have hL (i : ι) : L i ⊆ F := Finset.subset_biUnion_of_mem L (Finset.mem_univ i)
  let τ (z : Y × FiniteCharacterImage F) (i : ι) := D i (z.1,finiteCharacterRestriction (hL i) z.2)
  let b (z : Y × G) (i : ι) := B i z
  refine ⟨F,τ,b,Measurable.of_eval (fun i => (hD i).comp (measurable_fst.prodMk
    ((finiteCharacterRestriction_continuous (hL i)).measurable.comp measurable_snd))),Measurable.of_eval hB,?_⟩
  filter_upwards [ae_all_iff.mpr he] with z hz
  exact funext fun i => by simpa only [τ,b,Pi.mul_apply,Pi.div_apply,finiteCharacterRestriction_projection] using hz i

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function
open scoped MeasureTheory Topology

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A relative eigenphase with measurable multiplier is recovered as soon
as its conditional projection is nonzero. The ratio of its projection
to the original phase is invariant, hence constant by ergodicity. -/
theorem relative_eigenphase_capture (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ)
    (hm : m ≤ mX) (hT : ∀ n, @Measurable X X m m (T.shift n))
    (f a : X → Circle) (hf : Measurable f) (ha : Measurable[m] a)
    (he : ∀ᵐ x ∂μ, f (T.shift 1 x) = a x*f x)
    (hn : ¬ μ[fun x => (f x:ℂ) | m] =ᵐ[μ] 0) :
    ∃ b : X → Circle, Measurable[m] b ∧ f =ᵐ[μ] b := by
  let F (x : X) := (f x:ℂ)
  let A (x : X) := (a x:ℂ)
  let g := μ[F | m]
  have hF : Measurable F := measurable_subtype_coe.comp hf
  have hA : Measurable[m] A := measurable_subtype_coe.comp ha
  have hi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ fun x => (Circle.norm_coe _).le)
  have hAF : Integrable (fun x => A x*F x) μ := Integrable.of_bound
    ((hA.mono hm le_rfl).mul hF).aestronglyMeasurable 1 (ae_of_all _ fun x => by simp [A,F])
  have eq : F ∘ T.shift 1 =ᵐ[μ] (fun x => A x*F x) :=
    he.mono fun x hx => by change (f (T.shift 1 x):ℂ) = _; rw [hx,Circle.coe_mul]
  have hgt : g ∘ T.shift 1 =ᵐ[μ] (fun x => A x*g x) := (T.condExp_shift hm hT 1 hi).symm.trans
    ((condExp_congr_ae eq).trans (condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
      hA.stronglyMeasurable hAF hi))
  have hgm : Measurable[m] g := stronglyMeasurable_condExp.measurable
  let v (x : X) := g x/F x
  have hv : Measurable v := (hgm.mono hm le_rfl).div hF
  have hvt : v ∘ T.shift 1 =ᵐ[μ] v := by
    filter_upwards [eq,hgt] with x hx hg
    change g (T.shift 1 x)/F (T.shift 1 x) = g x/F x
    change F (T.shift 1 x) = A x*F x at hx
    change g (T.shift 1 x) = A x*g x at hg
    rw [hx,hg,mul_div_mul_left _ _ (Circle.coe_ne_zero _)]
  obtain ⟨c,hc⟩ := hE.ae_eq_const_of_ae_eq_comp₀ hv.nullMeasurable hvt
  have hgc : ∀ᵐ x ∂μ, g x = c*F x := hc.mono fun x hx =>
    (div_eq_iff (Circle.coe_ne_zero (f x))).mp hx
  have hc₀ : c ≠ 0 := by
    rintro rfl
    exact hn (hgc.mono fun x hx => by change g x = 0; simpa only [zero_mul] using hx)
  refine ⟨fun x => meanDirection (g x/c),Circle.exp.continuous.measurable.comp
    (Complex.measurable_arg.comp (hgm.div measurable_const)),?_⟩
  filter_upwards [hgc] with x hx
  rw [hx,mul_div_cancel_left₀ _ hc₀]
  exact (meanDirection_coe _).symm

/-- A circle observation measurable modulo null sets at the limit of a
filtration has nonzero complex conditional projection at some finite stage. -/
theorem exists_nonzero_filtration_phase (ℱ : Filtration ℕ mX) (f : X → Circle) (hf : Measurable f)
    (hlim : AEStronglyMeasurable[⨆ n, ℱ n] (fun x => (f x:ℂ)) μ) :
    ∃ n, ¬ μ[fun x => (f x:ℂ) | ℱ n] =ᵐ[μ] 0 := by
  let F (x : X) := (f x:ℂ)
  have hi : Integrable F μ := Integrable.of_bound (measurable_subtype_coe.comp hf).aestronglyMeasurable 1
    (ae_of_all _ fun x => (Circle.norm_coe _).le)
  by_contra! hn
  have test (L : ℂ →L[ℝ] ℝ) : L ∘ F =ᵐ[μ] 0 := by
    have hfinal := condExp_of_aestronglyMeasurable' (iSup_le ℱ.le)
      (L.continuous.comp_aestronglyMeasurable hlim) (L.integrable_comp hi)
    have h₀ (n : ℕ) : μ[L ∘ F | ℱ n] =ᵐ[μ] 0 := (L.comp_condExp_comm hi).symm.trans
      ((hn n).fun_comp L |>.mono fun x hx => by simpa only [comp_apply,Pi.zero_apply,map_zero] using hx)
    filter_upwards [tendsto_ae_condExp (ℱ := ℱ) (μ := μ) (L ∘ F),hfinal,ae_all_iff.mpr h₀] with x hx he hz
    have hx₀ : Tendsto (fun n => (μ[L ∘ F | ℱ n]) x) atTop (𝓝 0) := by
      simpa only [hz,Pi.zero_apply] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
    exact he.symm.trans (tendsto_nhds_unique hx hx₀)
  obtain ⟨x,hr,hi'⟩ := ((test Complex.reCLM).and (test Complex.imCLM)).exists
  exact Circle.coe_ne_zero (f x) (Complex.ext hr hi')

/-- A finite family of relative eigenphases is recovered simultaneously at
one finite stage of a generating filtration containing their multipliers. -/
theorem finite_relative_eigenphases_captured {ι : Type*} [Fintype ι] (T : StationaryIntAction X μ)
    (hE : Ergodic (T.shift 1) μ) (ℱ : Filtration ℕ mX)
    (hT : ∀ n k, @Measurable X X (ℱ n) (ℱ n) (T.shift k))
    (f a : ι → X → Circle) (hf : ∀ i, Measurable (f i)) (ha : ∀ i n, Measurable[ℱ n] (a i))
    (he : ∀ i, ∀ᵐ x ∂μ, f i (T.shift 1 x) = a i x*f i x)
    (hlim : ∀ i, AEStronglyMeasurable[⨆ n, ℱ n] (fun x => (f i x:ℂ)) μ) :
    ∃ (n : ℕ) (b : X → ι → Circle), Measurable[ℱ n] b ∧
      ∀ᵐ x ∂μ, ∀ i, b x i = f i x := by
  classical
  have hex (i : ι) : ∃ (n : ℕ) (v : X → Circle), Measurable[ℱ n] v ∧ f i =ᵐ[μ] v := by
    obtain ⟨n,hn⟩ := exists_nonzero_filtration_phase ℱ (f i) (hf i) (hlim i)
    obtain ⟨v,hv,ht⟩ := relative_eigenphase_capture T hE (ℱ.le n) (hT n) (f i) (a i) (hf i) (ha i n) (he i) hn
    exact ⟨n,v,hv,ht⟩
  choose lev b hb heq using hex
  let N := Finset.univ.sup lev
  have hle (i : ι) : lev i ≤ N := Finset.le_sup (Finset.mem_univ i)
  refine ⟨N,fun x i => b i x,?_,ae_all_iff.mpr (fun i => (heq i).symm)⟩
  let : MeasurableSpace X := ℱ N
  exact Measurable.of_eval (fun i => (hb i).mono (ℱ.mono (hle i)) le_rfl)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {X W G : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  [mW : MeasurableSpace W] [StandardBorelSpace W]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure W} [IsProbabilityMeasure η]

/-- One descent step of HK 10.4 on the actual joined factor. If a torus
cocycle is read from a base and a compact skew coordinate, its class is
already read at a finite stage of any generating filtration containing
that base. The gauge and all equalities are on the original system. -/
theorem finite_stage_of_skew_coordinate {ι : Type*} [Fintype ι]
    (T : StationaryIntAction X μ) (S : StationaryIntAction W η)
    (hT : Ergodic (T.shift 1) μ) (k : ℕ) (ho : cornerFactor (k+3) T = mX)
    (p : X → W) (hp : MeasurePreserving p μ η) (hpt : ∀ n, p ∘ T.shift n =ᵐ[μ] S.shift n ∘ p)
    (C : StrictFactorCocycle S mW G) (v : X → G) (hv : Measurable v)
    (hvt : ∀ n, ∀ᵐ x ∂μ, v (T.shift n x) = C.val n (p x)*v x)
    (r : W × G → ι → Circle) (hr : Measurable r)
    (ht : ∀ i, HasCubePhase T (k+2) (fun x => r (p x,v x) i))
    (ℱ : Filtration ℕ mX) (hℱ : ∀ n l, @Measurable X X (ℱ n) (ℱ n) (T.shift l))
    (hW : ∀ n, Measurable[ℱ n] p)
    (hgen : ∀ f : X → Circle, Measurable f → AEStronglyMeasurable[⨆ n, ℱ n] (fun x => (f x:ℂ)) μ) :
    ∃ (n : ℕ) (s b : X → ι → Circle), Measurable[ℱ n] s ∧ Measurable b ∧
      ∀ᵐ x ∂μ, r (p x,v x) = s x*(b (T.shift 1 x)/b x) := by
  obtain ⟨K,hK,D,a,B,t,ha,hB,hz,hzt,hvB⟩ := joined_skew_haar_coordinate T S hT p hp hpt C v hv hvt
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let H := compactHaarProbability K
  let E := D.groupLift H
  let z (x : X) := (p x,a x)
  have hze (l : ℤ) : z ∘ T.shift l =ᵐ[μ] E.shift l ∘ z := ((hpt l).and (hzt l)).mono fun _ h => Prod.ext h.1 h.2
  have he := ergodic_ae_factor hz hT (E.preserves 1).measurable (hze 1)
  let q (y : W × K) := r (y.1,B y.1*(y.2:G)*t)
  have hq : Measurable q := hr.comp (measurable_fst.prodMk
    (((hB.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)).mul measurable_const))
  have heq : (fun x => r (p x,v x)) =ᵐ[μ] q ∘ z := hvB.mono fun x h => congrArg (fun u => r (p x,u)) h
  have hqt (i : ι) : HasCubePhase E (k+2) (fun y => q y i) :=
    hasCubePhase_of_pure_pullback T E (k+2) hz hze he ho _ ((measurable_pi_apply i).comp hq)
      ((hasCubePhase_congr T (k+2) (heq.fun_comp (fun u => u i))).mp (ht i))
  obtain ⟨F,τ,b,hτ,hb,hD⟩ := finite_torus_type_descent D he q hq k hqt
  let f (χ : F) (x : X) := χ.val (a x)
  let m (χ : F) (x : X) := χ.val (D.val 1 (p x))
  have hf (χ : F) : Measurable (f χ) := χ.val.continuous.measurable.comp ha
  have hm (χ : F) (n : ℕ) : Measurable[ℱ n] (m χ) := χ.val.continuous.measurable.comp ((D.measurable 1).comp (hW n))
  have htχ (χ : F) : ∀ᵐ x ∂μ, f χ (T.shift 1 x) = m χ x*f χ x := (hzt 1).mono
    fun x h => (congrArg χ.val h).trans (map_mul χ.val _ _)
  obtain ⟨n,u,hu,heu⟩ := finite_relative_eigenphases_captured T hT ℱ hℱ f m hf hm htχ (fun χ => hgen _ (hf χ))
  obtain ⟨e,he',he₁⟩ := (finiteCharacterImage_closed F).measurableSet.exists_measurable_proj
    ⟨1,(finiteCharacterMap F).range.one_mem⟩
  let s (x : X) := τ (p x,e (u x))
  have hs : Measurable[ℱ n] s := hτ.comp ((hW n).prodMk (he'.comp hu))
  refine ⟨n,s,b ∘ z,hs,hb.comp hz.measurable,?_⟩
  filter_upwards [heq,hz.quasiMeasurePreserving.ae hD,hze 1,heu] with x hx hd hxT hu'
  have hux : u x = (finiteCharacterProjection F (a x)).val := funext (hu' ·)
  have heu' : e (u x) = finiteCharacterProjection F (a x) := hux ▸ he₁ _
  change q (z x) = τ (p x,finiteCharacterProjection F (a x))*(b (E.shift 1 (z x))/b (z x)) at hd
  simpa only [comp_apply,s,heu',show z (T.shift 1 x) = E.shift 1 (z x) from hxT] using hx.trans hd

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory MeasurableSpace Function Filter Set

noncomputable section

variable {X W G : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [mW : MeasurableSpace W]
  [StandardBorelSpace W] [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [mG : MeasurableSpace G] [BorelSpace G] {μ : Measure X} [IsProbabilityMeasure μ]
  {η : Measure W} [IsProbabilityMeasure η]

/-- Given a cocycle on the join of a compact layer and a finite stage,
one can remove the layer and enlarge the stage. Both joins are on the
original space. The stage functions may be correlated with the layer. -/
theorem strip_compact_layer_from_join {ι : Type*} [Fintype ι]
    (T : StationaryIntAction X μ) (S : StationaryIntAction W η)
    (hT : Ergodic (T.shift 1) μ) (k : ℕ) (ho : cornerFactor (k+3) T = mX)
    (p : X → W) (hp : MeasurePreserving p μ η) (hpt : ∀ n x, p (T.shift n x) = S.shift n (p x))
    (C : StrictFactorCocycle S mW G) (v : X → G) (hv : Measurable v)
    (hvt : ∀ n, ∀ᵐ x ∂μ, v (T.shift n x) = C.val n (p x)*v x)
    (ℱ : Filtration ℕ mX) (hℱ : ∀ n l, @Measurable X X (ℱ n) (ℱ n) (T.shift l))
    (hgen : ∀ f : X → Circle, Measurable f → AEStronglyMeasurable[⨆ n, ℱ n] (fun x => (f x:ℂ)) μ)
    (i : ℕ) (q : X → ι → Circle) (hq : Measurable[(mW.comap p ⊔ mG.comap v) ⊔ ℱ i] q)
    (ht : ∀ j, HasCubePhase T (k+2) (fun x => q x j)) :
    ∃ (N : ℕ) (s b : X → ι → Circle), i ≤ N ∧ Measurable[mW.comap p ⊔ ℱ N] s ∧ Measurable b ∧
      ∀ᵐ x ∂μ, q x = s x*(b (T.shift 1 x)/b x) := by
  let m := mW.comap p
  let : MeasurableSpace X := mX
  have hm : m ≤ mX := hp.measurable.comap_le
  have hminv (l : ℤ) : @Measurable X X m m (T.shift l) := by
    apply Measurable.of_comap_le
    change (mW.comap p).comap (T.shift l) ≤ mW.comap p
    rw [MeasurableSpace.comap_comp,show p ∘ T.shift l = S.shift l ∘ p from funext (hpt l),←MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (S.preserves l).measurable.comap_le
  let L := m ⊔ ℱ i
  let : MeasurableSpace X := mX
  let ℋ : Filtration ℕ mX := ⟨fun n => m ⊔ ℱ (i+n),
    fun a b h => sup_le_sup_left (ℱ.mono (Nat.add_le_add_left h i)) m,
    fun n => sup_le hm (ℱ.le _)⟩
  have hLi : L ≤ mX := sup_le hm (ℱ.le _)
  have hInv (l : ℤ) (j : ℕ) : @Measurable X X (m ⊔ ℱ j) (m ⊔ ℱ j) (T.shift l) := by
    apply Measurable.of_comap_le
    rw [MeasurableSpace.comap_sup]
    exact sup_le_sup (hminv l).comap_le (hℱ j l).comap_le
  let z := T.factorCode L
  let R := T.codedBase hLi (fun l => hInv l i)
  have hmz : Measurable[L] z := T.measurable_factorCode (fun l => hInv l i)
  have hz : MeasurePreserving z μ (μ.map z) := ⟨hmz.mono hLi le_rfl,rfl⟩
  let : IsProbabilityMeasure (μ.map z) := (Measure.isProbabilityMeasure_map_iff hz.measurable.aemeasurable).mpr inferInstance
  have hzt (l : ℤ) : z ∘ T.shift l =ᵐ[μ] R.shift l ∘ z := ae_of_all _ (T.factorCode_shift l)
  let : Nonempty W := nonempty_of_isProbabilityMeasure η
  have hpm : Measurable[L] p := Measurable.of_comap_le le_sup_left
  obtain ⟨w,hw,hpw⟩ := T.exists_factorCode_version hLi hpm
  obtain ⟨_,hwt⟩ := descend_factor_through T R S hz hzt hp (fun l => ae_of_all _ (hpt l)) hw hpw
  obtain ⟨D,hD⟩ := StrictFactorCocycle.exists_ae_pullback S R C hw hwt
  have hDv (l : ℤ) : ∀ᵐ x ∂μ, v (T.shift l x) = D.val l (z x)*v x := by
    filter_upwards [hvt l,hpw,hz.quasiMeasurePreserving.ae (hD l)] with x h h₁ h₂
    exact h.trans (congrArg (· * v x) ((congrArg (C.val l) h₁).trans h₂.symm))
  have heL : (mW.comap p ⊔ mG.comap v) ⊔ ℱ i = mG.comap v ⊔ L := by dsimp [L,m]; ac_rfl
  have hqL : Measurable[mG.comap v ⊔ L] q := hq.mono heL.le le_rfl
  obtain ⟨u,hu,hqu⟩ := joined_factorCode_version T hLi v q hqL
  let r (a : LawSignal × G) := u (a.2,a.1)
  have hrt (j : ι) : HasCubePhase T (k+2) (fun x => r (z x,v x) j) :=
    (hasCubePhase_congr T _ (hqu.fun_comp (fun y => y j))).mp (ht j)
  have hzℋ (n : ℕ) : Measurable[ℋ n] z := hmz.mono (sup_le_sup_left (ℱ.mono (Nat.le_add_right i n)) m) le_rfl
  have hle : (⨆ n, ℱ n) ≤ ⨆ n, ℋ n := iSup_le fun n =>
    ((ℱ.mono (Nat.le_add_left n i)).trans (show ℱ (i+n) ≤ ℋ n from le_sup_right)).trans (le_iSup ℋ n)
  obtain ⟨n,s,b,hs,hb,he⟩ := finite_stage_of_skew_coordinate T R hT k ho z hz hzt D v hv hDv r
    (hu.comp measurable_swap) hrt ℋ (fun n l => hInv l (i+n)) hzℋ (fun f hf => by
      obtain ⟨g,hg,hgf⟩ := hgen f hf
      exact ⟨g,hg.mono hle,hgf⟩)
  exact ⟨i+n,s,b,Nat.le_add_right i n,hs,hb,hqu.trans he⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory MeasurableSpace Function Filter Set

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {ι : Type*} [Fintype ι]

/-- Repeated HK 10.4 descent. A finite-dimensional cocycle on a join
with an arbitrary fixed Haar tower can discard the whole tower after
changing gauge and increasing the finite stage. -/
theorem finite_stage_of_tower_join (T : StationaryIntAction X μ)
    (hT : Ergodic (T.shift 1) μ) (k : ℕ) (ho : cornerFactor (k+3) T = mX)
    (ℱ : Filtration ℕ mX) (hℱ : ∀ n l, @Measurable X X (ℱ n) (ℱ n) (T.shift l))
    (hgen : ∀ f : X → Circle, Measurable f → AEStronglyMeasurable[⨆ n, ℱ n] (fun x => (f x:ℂ)) μ)
    {d : ℕ} {B : BorelStationarySystem} (h : CanonicalHaarTower d B) :
    ∀ (p : X → B.Space), MeasurePreserving p μ B.law →
      (∀ n x, p (T.shift n x) = B.action.shift n (p x)) →
      ∀ (i : ℕ) (q : X → ι → Circle), Measurable[B.measurable.comap p ⊔ ℱ i] q →
        (∀ j, HasCubePhase T (k+2) (fun x => q x j)) →
        ∃ (N : ℕ) (s b : X → ι → Circle), i ≤ N ∧ Measurable[ℱ N] s ∧ Measurable b ∧
          ∀ᵐ x ∂μ, q x = s x*(b (T.shift 1 x)/b x) := by
  induction h with
  | @rotation G _ _ _ _ mG _ t =>
    intro v hv hvt i q hq ht
    change X → G at v
    let o (_ : X) : Unit := ()
    let η := μ.map o
    have hp : MeasurePreserving o μ η := ⟨measurable_const,rfl⟩
    let : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr inferInstance
    let R : StationaryIntAction Unit η :=
      { shift := fun _ => id, shift_zero := fun _ => rfl, shift_add := fun _ _ _ => rfl, preserves := fun _ => MeasurePreserving.id _ }
    let C := rotationPowerCocycle R t
    have hv' (n : ℤ) : ∀ᵐ x ∂μ, v (T.shift n x) = C.val n (o x)*v x := ae_of_all _ (hvt n)
    have hbot : (inferInstance : MeasurableSpace Unit).comap o = ⊥ := MeasurableSpace.comap_const _
    have hq' : Measurable[((inferInstance : MeasurableSpace Unit).comap o ⊔ mG.comap v) ⊔ ℱ i] q := by
      rw [hbot,bot_sup_eq]; exact hq
    obtain ⟨N,s,b,hi,hs,hb,he⟩ := strip_compact_layer_from_join T R hT k ho o hp (fun _ _ => rfl)
      C v hv.measurable hv' ℱ hℱ hgen i q hq' ht
    rw [hbot,bot_sup_eq] at hs
    exact ⟨N,s,b,hi,hs,hb,he⟩
  | @extend d B R hB A ih =>
    intro p hp hpt i q hq ht
    let w (x : X) : B.Space := (p x).1
    let v (x : X) : A.Fiber := (p x).2
    have hw : MeasurePreserving w μ B.law := measurePreserving_fst.comp hp
    have hwt (n : ℤ) (x : X) : w (T.shift n x) = B.action.shift n (w x) := congrArg Prod.fst (hpt n x)
    have hvt (n : ℤ) : ∀ᵐ x ∂μ, v (T.shift n x) = A.cocycle.val n (w x)*v x :=
      ae_of_all _ fun x => congrArg Prod.snd (hpt n x)
    have hq' : Measurable[(B.measurable.comap w ⊔ A.measurableFiber.comap v) ⊔ ℱ i] q := by
      rw [←MeasurableSpace.comap_prodMk]; exact hq
    obtain ⟨N,s,b,hi,hs,hb,he⟩ := strip_compact_layer_from_join T B.action hT k ho w hw hwt
      A.cocycle v (measurable_snd.comp hp.measurable) hvt ℱ hℱ hgen i q hq' ht
    have hst (j : ι) : HasCubePhase T (k+2) (fun x => s x j) :=
      (hasCubePhase_iff_of_ae_gauge T _ _ _ (fun x => b x j) ((measurable_pi_apply j).comp hb)
        (he.mono fun x hh => congrFun hh j)).mpr (ht j)
    obtain ⟨M,u,c,hN,hu,hc,hce⟩ := ih w hw hwt N s hs hst
    refine ⟨M,u,fun x => c x*b x,hi.trans hN,hu,hc.mul hb,?_⟩
    filter_upwards [he,hce] with x hx hy
    rw [hx,hy,mul_div_mul_comm,mul_assoc]

/-- On a fixed canonical tower of order at most k+2, every type-(k+2)
torus cocycle descends up to measurable cohomology to one finite stage
of any generating invariant filtration. -/
theorem tower_torus_finite_stage {d : ℕ} (B : BorelStationarySystem) (H : CanonicalHaarTower d B)
    (he : Ergodic (B.action.shift 1) B.law) (k : ℕ) (ho : cornerFactor (k+3) B.action = B.measurable)
    (ℱ : Filtration ℕ B.measurable) (hℱ : ∀ n l, @Measurable B.Space B.Space (ℱ n) (ℱ n) (B.action.shift l))
    (hgen : ∀ f : B.Space → Circle, Measurable f → AEStronglyMeasurable[⨆ n, ℱ n] (fun x => (f x:ℂ)) B.law)
    (q : B.Space → ι → Circle) (hq : Measurable q)
    (ht : ∀ i, HasCubePhase B.action (k+2) (fun x => q x i)) :
    ∃ (N : ℕ) (s b : B.Space → ι → Circle), Measurable[ℱ N] s ∧ Measurable b ∧
      ∀ᵐ x ∂B.law, q x = s x*(b (B.action.shift 1 x)/b x) := by
  have hq' : Measurable[B.measurable.comap id ⊔ ℱ 0] q := by
    rw [MeasurableSpace.comap_id,sup_eq_left.mpr (ℱ.le 0)]; exact hq
  obtain ⟨N,s,b,_,hs,hb,h⟩ := finite_stage_of_tower_join B.action he k ho ℱ hℱ hgen H id
    (MeasurePreserving.id _) (fun _ _ => rfl) 0 q hq' ht
  exact ⟨N,s,b,hs,hb,h⟩

end

end OddLogChowla

end
