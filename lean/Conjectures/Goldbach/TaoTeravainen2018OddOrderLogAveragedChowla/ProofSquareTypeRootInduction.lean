import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofJointL2Representative
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantFiberPhaseDescent
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofErgodicEigenlines
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofVerticalPhaseSubgroups
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMeasuredPhaseMotionTopology
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofStrictFactorCocycles
import Mathlib.GroupTheory.SemidirectProduct
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSquareCharacterModes
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCornerFactorMaps

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X S : Type*} [MeasurableSpace X] [MeasurableSpace S] (μ : Measure X) [IsProbabilityMeasure μ] [IsSeparable μ]

/-- A measurable family in the L² metric of circle phases has one
jointly measurable representative. For each parameter separately its
section agrees almost everywhere with the specified phase. -/
theorem joint_circle_phase_representative (b : S → (X →ₘ[μ] Circle))
    (hb : @Measurable S (X →ₘ[μ] Circle) _ (borel _) b) :
    ∃ J : S × X → Circle, Measurable J ∧ ∀ s : S, (fun x => J (s,x)) =ᵐ[μ] b s := by
  borelize (X →ₘ[μ] Circle)
  borelize ↥(Lp ℂ 2 μ)
  obtain ⟨R,hR,hv⟩ := joint_L2_representative μ
  let v (s : S) := circlePhaseVector μ (b s)
  have hm : Measurable v := (circlePhaseVector_isometry μ).continuous.measurable.comp hb
  let J (z : S × X) := meanDirection (R (v z.1,z.2))
  refine ⟨J,Circle.exp.continuous.measurable.comp (Complex.measurable_arg.comp
    (hR.comp ((hm.comp measurable_fst).prodMk measurable_snd))),fun s => ?_⟩
  filter_upwards [hv (v s),circlePhaseVector_apply μ (b s)] with x hx hy
  change meanDirection (R (v s,x)) = b s x
  rw [hx,hy,meanDirection_coe]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

variable {Y G : Type*} [MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private theorem vertical_gauge_event_measurable (B D : G × (Y × G) → Circle) (hB : Measurable B) (hD : Measurable D) :
    MeasurableSet {p : G × (G × (Y × G)) | D (p.2.1,fiberRight p.1 p.2.2) = B (p.1,p.2.2)*D p.2} := by
  let I := G × (G × (Y × G))
  have mu : Measurable (fun p : I => p.1) := measurable_fst
  have mwz : Measurable (fun p : I => p.2) := measurable_snd
  have mw : Measurable (fun p : I => p.2.1) := measurable_fst.comp mwz
  have mz : Measurable (fun p : I => p.2.2) := measurable_snd.comp mwz
  have mf : Measurable (fun p : I => fiberRight p.1 p.2.2) :=
    (measurable_fst.comp mz).prodMk ((measurable_snd.comp mz).mul mu)
  exact measurableSet_eq_fun (hD.comp (mw.prodMk mf)) ((hB.comp (mu.prodMk mz)).mul (hD.comp mwz))

private theorem exists_reordered_slice {I W Z : Type*} [MeasurableSpace I] [MeasurableSpace W] [MeasurableSpace Z]
    (σ : Measure I) (τ : Measure W) (γ : Measure Z) [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] [IsProbabilityMeasure γ]
    (P : I → W → Z → Prop) (hm : MeasurableSet {p : I × (W × Z) | P p.1 p.2.1 p.2.2})
    (h : ∀ u, ∀ᵐ z ∂γ, ∀ᵐ w ∂τ, P u w z) : ∃ w, ∀ᵐ u ∂σ, ∀ᵐ z ∂γ, P u w z := by
  have hp (u : I) : ∀ᵐ p ∂τ.prod γ, P u p.1 p.2 := by
    have hmu : MeasurableSet {p : W × Z | P u p.1 p.2} := measurable_prodMk_left hm
    exact (Measure.ae_prod_iff_ae_ae hmu).mpr ((Measure.ae_ae_comm (p := P u) hmu).mpr (h u))
  have mixed := (Measure.ae_ae_comm (μ := σ) (ν := τ.prod γ) (p := fun u p => P u p.1 p.2) hm).mp (ae_of_all _ hp)
  obtain ⟨w,hw⟩ := (Measure.ae_ae_of_ae_prod (p := fun p => ∀ᵐ u ∂σ, P u p.1 p.2) mixed).exists
  have mh : Measurable (fun p : I × Z => (p.1,(w,p.2))) := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  exact ⟨w,(Measure.ae_ae_comm (μ := σ) (ν := γ) (p := fun u z => P u w z) (mh hm)).mpr hw⟩

set_option maxHeartbeats 350000 in
/-- A Borel family of circle-valued transfers obeying the vertical cocycle
identity admits a single gauge on the free Haar fiber. The identity for
the gauge holds separately at every group element. -/
theorem exists_free_vertical_gauge (B : G × (Y × G) → Circle) (hB : Measurable B)
    (hc : ∀ u v, ∀ᵐ z ∂η.prod (compactHaarProbability G), B (u*v,z) = B (u,z)*B (v,fiberRight u z)) :
    ∃ b : Y × G → Circle, Measurable b ∧ ∀ u, ∀ᵐ z ∂η.prod (compactHaarProbability G),
      b (fiberRight u z) = B (u,z)*b z := by
  let H := compactHaarProbability G
  let γ := η.prod H
  let D (w : G) (z : Y × G) := (B (z.2⁻¹*w,z))⁻¹
  have hD : Measurable (fun p : G × (Y × G) => D p.1 p.2) :=
    (hB.comp (((measurable_snd.comp measurable_snd).inv.mul measurable_fst).prodMk measurable_snd)).inv
  have mr (u : G) : Measurable (fiberRight (Y := Y) u) := (measurePreserving_fiberRight (η := η) u).measurable
  have almost (u : G) : ∀ᵐ z ∂γ, ∀ᵐ w ∂H, D w (fiberRight u z) = B (u,z)*D w z := by
    have hme : MeasurableSet {p : G × (Y × G) | B (u*p.1,p.2) = B (u,p.2)*B (p.1,fiberRight u p.2)} :=
      measurableSet_eq_fun (hB.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd))
        ((hB.comp (measurable_const.prodMk measurable_snd)).mul (hB.comp (measurable_fst.prodMk ((mr u).comp measurable_snd))))
    have h := (Measure.ae_ae_comm (μ := H) (ν := γ)
      (p := fun v z => B (u*v,z) = B (u,z)*B (v,fiberRight u z)) hme).mp (ae_of_all _ (hc u))
    filter_upwards [h] with z hz
    filter_upwards [(measurePreserving_mul_left H ((z.2*u)⁻¹)).quasiMeasurePreserving.ae hz] with w hw
    have he : B (z.2⁻¹*w,z) = B (u,z)*B ((z.2*u)⁻¹*w,fiberRight u z) := by
      simpa only [mul_inv_rev,mul_assoc,mul_inv_cancel_left] using hw
    change (B ((z.2*u)⁻¹*w,fiberRight u z))⁻¹ = B (u,z)*(B (z.2⁻¹*w,z))⁻¹
    rw [he]
    simp [mul_comm]
  have event := vertical_gauge_event_measurable B (fun p => D p.1 p.2) hB hD
  obtain ⟨w,hg⟩ := exists_reordered_slice H H γ
    (fun u w z => D w (fiberRight u z) = B (u,z)*D w z) event almost
  let b (z : Y × G) := D w z
  have hb : Measurable b := by
    change Measurable (fun z : Y × G => (B (z.2⁻¹*w,z))⁻¹)
    exact (hB.comp ((measurable_snd.inv.mul (measurable_const (a := w))).prodMk measurable_id)).inv
  refine ⟨b,hb,fun u => ?_⟩
  obtain ⟨v,hv,huv⟩ := (hg.and ((measurePreserving_mul_left H u).quasiMeasurePreserving.ae hg)).exists
  filter_upwards [huv,(measurePreserving_fiberRight (η := η) u).quasiMeasurePreserving.ae hv,hc u v] with z h₁ h₂ h₃
  have hsame : fiberRight v (fiberRight u z) = fiberRight (u*v) z := Prod.ext rfl (mul_assoc _ _ _)
  rw [hsame,h₁,h₃] at h₂
  exact mul_left_cancel (by simpa only [mul_assoc,mul_left_comm,mul_comm] using h₂.symm : B (v,fiberRight u z) * b (fiberRight u z) =
    B (v,fiberRight u z) * (B (u,z) * b z))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {S : StationaryIntAction Y η} (C : StrictFactorCocycle S mY G)

/-- In a connected compact abelian Haar extension, if every vertical
difference is a time coboundary, the original scalar cocycle is
cohomologous to the pullback of a single Borel cocycle on the base. -/
theorem connected_pure_vertical_descent [ConnectedSpace G]
    (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (q : Y × G → Circle) (hq : Measurable q) (hu : ∀ u, verticalPhaseCondition C q u 1) :
    let T := C.groupLift (compactHaarProbability G)
    ∃ (τ : Y → Circle) (b : Y × G → Circle), Measurable τ ∧ Measurable b ∧
      ∀ᵐ x ∂η.prod (compactHaarProbability G), q x = τ x.1 * (b (T.shift 1 x) / b x) := by
  let γ := η.prod (compactHaarProbability G)
  let T := C.groupLift (compactHaarProbability G)
  let Q : FiberPhase η G := AEEqFun.mk q hq.aestronglyMeasurable
  obtain ⟨s,hs,hsr⟩ := exists_continuous_pureLift_section C Q hE (pureLiftBase_surjective C q hq hu)
  let P (u : G) := (s u).val.left
  have hr (u : G) : (s u).val.right = u := hsr u
  have hP : Continuous P := continuous_fiberMotion_left.comp (continuous_subtype_val.comp hs)
  borelize (FiberPhase η G)
  obtain ⟨J,hJ,hrep⟩ := joint_circle_phase_representative γ P hP.measurable
  have hm (u : G) : Measurable (fun z : Y × G => J (u,z)) := hJ.comp (measurable_prodMk_left (x := u))
  let A (u : G) : FiberPhase η G := AEEqFun.mk (fun z => J (u,z)) (hm u).aestronglyMeasurable
  have ha (u : G) : A u = P u := AEEqFun.ext ((AEEqFun.coeFn_mk _ _).trans (hrep u))
  have coc (u v : G) : A (u*v) = A u * fiberPhasePull u (A v) := by
    simp only [ha]
    have he := congrArg (fun x : pureLiftGroup C Q => x.val.left) (map_mul s u v)
    change P (u*v) = P u * fiberPhasePull (s u).val.right (P v) at he
    rwa [hr u] at he
  have cov (u : G) : A u * fiberPhasePull u Q = Q * phasePull (T.preserves 1) (A u) := by
    rw [ha]
    have he := (pureLiftGroup_mem_iff C Q (s u).val).mp (s u).property
    rwa [hr u] at he
  obtain ⟨b,hb,hbR⟩ := exists_free_vertical_gauge J hJ (fun u v => AEEqFun.mk_eq_mk.mp (coc u v))
  let F (x : Y × G) := q x / (b (T.shift 1 x)/b x)
  have hF : Measurable F := hq.div ((hb.comp (T.preserves 1).measurable).div hb)
  have invF (u : G) : ∀ᵐ z ∂γ, F (fiberRight u z) = F z := by
    have hh : ∀ᵐ z ∂γ, J (u,z)*q (fiberRight u z) = q z*J (u,T.shift 1 z) := AEEqFun.mk_eq_mk.mp (cov u)
    filter_upwards [hh,hbR u,(T.preserves 1).quasiMeasurePreserving.ae (hbR u)] with z hz hzB hzT
    have co : fiberRight u (T.shift 1 z) = T.shift 1 (fiberRight u z) := Prod.ext rfl (mul_assoc _ _ _)
    have hrq : q (fiberRight u z) = (J (u,T.shift 1 z)/J (u,z))*q z := by
      apply mul_left_cancel (a := J (u,z))
      rw [hz]
      calc
        _ = (J (u,T.shift 1 z)/J (u,z)*J (u,z))*q z := by rw [div_mul_cancel,mul_comm]
        _ = _ := by ac_rfl
    change q (fiberRight u z) / (b (T.shift 1 (fiberRight u z))/b (fiberRight u z)) = _
    rw [←co,hzT,hzB,hrq,mul_div_mul_comm,mul_div_mul_left_eq_div]
  obtain ⟨τ,hτ,ht⟩ := exists_base_of_right_invariant F hF invF
  exact ⟨τ,b,hτ,hb,ht.mono fun _ h => div_eq_iff_eq_mul.mp h⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {η : Measure Y} [IsProbabilityMeasure η]
  {S : StationaryIntAction Y η} (C : StrictFactorCocycle S mY G)

omit [StandardBorelSpace Y] in
theorem verticalPhaseSubgroup_scalar (q : Y × G → Circle) (u : G) (c : Circle) :
    (u,c) ∈ verticalPhaseSubgroup C q ↔ ∃ b : Y × G → Circle, Measurable b ∧
      ∀ᵐ x ∂η.prod (compactHaarProbability G), q (fiberRight u x)/q x =
        c*(b ((C.groupLift (compactHaarProbability G)).shift 1 x)/b x) := by
  constructor
  · rintro ⟨b,hb,ht⟩
    refine ⟨b,hb,ht.mono fun x hx => ?_⟩
    rw [hx,mul_div_cancel_right,mul_comm c,div_mul_cancel]
  · rintro ⟨b,hb,ht⟩
    refine ⟨b,hb,ht.mono fun x hx => ?_⟩
    change b ((C.groupLift (compactHaarProbability G)).shift 1 x) = (q (fiberRight u x)/q x/c)*b x
    rw [hx,mul_div_cancel_left,div_mul_cancel]

omit [StandardBorelSpace Y] in
/-- If a power descends up to a gauge, each scalar in a vertical
Conze–Lesigne equation has that power in the countable time spectrum. -/
theorem vertical_power_scalar_spectrum (q : Y × G → Circle) (u : G) (c : Circle) {n : ℕ}
    (hpow : ∃ (p : Y → Circle) (v : Y × G → Circle), Measurable v ∧ ∀ᵐ x ∂η.prod (compactHaarProbability G),
      q x^n = p x.1*(v ((C.groupLift (compactHaarProbability G)).shift 1 x)/v x))
    (h : (u,c) ∈ verticalPhaseSubgroup C q) :
    c^n ∈ phaseEigenvalues ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)) := by
  let E := C.groupLift (compactHaarProbability G)
  let L := fiberRight (Y := Y) u
  have hL := measurePreserving_fiberRight (η := η) u
  obtain ⟨p,v,hv,ht⟩ := hpow
  obtain ⟨b,hb,hb'⟩ := (verticalPhaseSubgroup_scalar C q u c).mp h
  let V (x : Y × G) := v (L x)/v x
  have hV : Measurable V := (hv.comp hL.measurable).div hv
  refine ⟨fun x => V x/b x^n,hV.div (hb.pow_const _),?_⟩
  filter_upwards [ht,hL.quasiMeasurePreserving.ae ht,hb'] with x hx hLx hcl
  have hcomm : L (E.shift 1 x) = E.shift 1 (L x) := Prod.ext rfl (mul_assoc _ _ _)
  have hh : (q (L x)/q x)^n = V (E.shift 1 x)/V x := by
    change q (L x)^n = p x.1*(v (E.shift 1 (L x))/v (L x)) at hLx
    rw [div_pow,hLx,hx,mul_div_mul_left_eq_div]
    change v (E.shift 1 (L x))/v (L x)/(v (E.shift 1 x)/v x) = v (L (E.shift 1 x))/v (E.shift 1 x)/(v (L x)/v x)
    rw [hcomm,div_div_div_comm]
  change q (L x)/q x = c*(b (E.shift 1 x)/b x) at hcl
  rw [hcl,mul_pow,div_pow] at hh
  have rearrange (w t d e k : Circle) (hw : w/t = k*(d/e)) : w/d = k*(t/e) := by
    rw [div_eq_iff_eq_mul] at hw ⊢
    rw [hw]
    simp only [div_eq_mul_inv]
    ac_rfl
  exact rearrange _ _ _ _ _ hh.symm

/-- The actual quasi-coboundary equations, together with relative power
descent, give a Borel open subgroup of pure differences. -/
theorem pureVerticalSubgroup_open_of_power (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (q : Y × G → Circle) (hq : Measurable q) {n : ℕ} (hn : 0 < n)
    (hcl : ∀ u : G, ∃ c, (u,c) ∈ verticalPhaseSubgroup C q)
    (hpow : ∃ (p : Y → Circle) (v : Y × G → Circle), Measurable v ∧ ∀ᵐ x ∂η.prod (compactHaarProbability G),
      q x^n = p x.1*(v ((C.groupLift (compactHaarProbability G)).shift 1 x)/v x)) :
    IsOpen ((pureVerticalSubgroup C q : Subgroup G) : Set G) := by
  let E := C.groupLift (compactHaarProbability G)
  let Λ := (fun c : Circle => c^n) ⁻¹' phaseEigenvalues (E.shift 1) (η.prod (compactHaarProbability G))
  apply pureVerticalSubgroup_open_of_countable C hE q hq Λ (countable_circle_power_preimage (phaseEigenvalues_countable (E.preserves 1)) hn)
  intro u
  obtain ⟨c,hc⟩ := hcl u
  exact ⟨c,vertical_power_scalar_spectrum C q u c hpow hc,hc⟩

variable {W V : Type*} [MeasurableSpace W] [MeasurableSpace V] {ζ : Measure W} {ν : Measure V}
  {R : StationaryIntAction W ζ} {U : StationaryIntAction V ν}

theorem AbelianCornerCover.finite_character_pure_vertical_open {d : ℕ} (A : AbelianCornerCover d S R)
    (B : AbelianCornerCover (d+1) (A.cocycle.groupLift (compactHaarProbability A.Fiber)) U)
    (χ : B.Fiber →* Circle) (hc : Continuous χ) {n : ℕ} (hn : 0 < n) (hχ : χ^n = 1) :
    let q (x : Y × A.Fiber) := χ (B.cocycle.val 1 x)
    IsOpen ((pureVerticalSubgroup A.cocycle q : Subgroup A.Fiber) : Set A.Fiber) := by
  let q (x : Y × A.Fiber) := χ (B.cocycle.val 1 x)
  apply pureVerticalSubgroup_open_of_power A.cocycle A.ergodic q (hc.measurable.comp (B.cocycle.measurable 1)) hn
  · intro u
    obtain ⟨c,b,hb,ht⟩ := A.tower_character_CL B χ hc u
    exact ⟨c,(verticalPhaseSubgroup_scalar _ _ _ _).mpr ⟨b,hb,ht⟩⟩
  · refine ⟨fun _ => 1,fun _ => 1,measurable_const,ae_of_all _ fun x => ?_⟩
    have he := congrArg (fun φ : B.Fiber →* Circle => φ (B.cocycle.val 1 x)) hχ
    change χ (B.cocycle.val 1 x)^n = 1 at he
    simpa [q] using he

/-- Connectedness of the lower vertical group promotes this open subgroup
to all translations, including individual Haar-exceptional elements. -/
theorem AbelianCornerCover.finite_character_pure_vertical {d : ℕ} (A : AbelianCornerCover d S R) [ConnectedSpace A.Fiber]
    (B : AbelianCornerCover (d+1) (A.cocycle.groupLift (compactHaarProbability A.Fiber)) U)
    (χ : B.Fiber →* Circle) (hc : Continuous χ) {n : ℕ} (hn : 0 < n) (hχ : χ^n = 1) (u : A.Fiber) :
    let q (x : Y × A.Fiber) := χ (B.cocycle.val 1 x)
    HasInvariantPhase ((A.cocycle.groupLift (compactHaarProbability A.Fiber)).shift 1)
      (fun x => q (fiberRight u x)/q x) (η.prod (compactHaarProbability A.Fiber)) := by
  let q (x : Y × A.Fiber) := χ (B.cocycle.val 1 x)
  let K := pureVerticalSubgroup A.cocycle q
  have ho : IsOpen (K : Set A.Fiber) := A.finite_character_pure_vertical_open B χ hc hn hχ
  have he : (K : Set A.Fiber) = univ := IsClopen.eq_univ ⟨K.isClosed_of_isOpen ho,ho⟩ ⟨1,K.one_mem⟩
  have hu : u ∈ (K : Set A.Fiber) := he ▸ mem_univ u
  change verticalPhaseCondition A.cocycle q u 1 at hu
  simpa only [verticalPhaseCondition,div_one] using hu

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set

noncomputable section

variable {Y W : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}

/-- On a connected adjacent corner extension a scalar cocycle of the
order of the extension is cohomologous to a single base function. -/
theorem AbelianCornerCover.relative_type_descent {d : ℕ} (A : AbelianCornerCover d S R)
    [ConnectedSpace A.Fiber] (q : Y × A.Fiber → Circle) (hq : Measurable q)
    (ht : HasCubePhase (A.cocycle.groupLift (compactHaarProbability A.Fiber)) (d+1) q) :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    ∃ (τ : Y → Circle) (b : Y × A.Fiber → Circle), Measurable τ ∧ Measurable b ∧
      ∀ᵐ x ∂η.prod (compactHaarProbability A.Fiber), q x = τ x.1 * (b (E.shift 1 x) / b x) := by
  apply connected_pure_vertical_descent A.cocycle A.ergodic q hq
  intro u
  simpa only [verticalPhaseCondition,div_one] using A.vertical_pure_difference q hq u ht

/-- If a positive power has the order of the extension, the extra order
allowed for the original cocycle still admits one gauge over the base. -/
theorem AbelianCornerCover.relative_power_descent {d : ℕ} (A : AbelianCornerCover d S R)
    [ConnectedSpace A.Fiber] (q : Y × A.Fiber → Circle) (hq : Measurable q) {n : ℕ} (hn : 0 < n)
    (ht : HasCubePhase (A.cocycle.groupLift (compactHaarProbability A.Fiber)) (d+2) q)
    (hpow : HasCubePhase (A.cocycle.groupLift (compactHaarProbability A.Fiber)) (d+1) (fun x => q x ^ n)) :
    let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
    ∃ (τ : Y → Circle) (b : Y × A.Fiber → Circle), Measurable τ ∧ Measurable b ∧
      ∀ᵐ x ∂η.prod (compactHaarProbability A.Fiber), q x = τ x.1 * (b (E.shift 1 x) / b x) := by
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  obtain ⟨τ,b,_,hb,htb⟩ := A.relative_type_descent _ (hq.pow_const n) hpow
  let K := pureVerticalSubgroup A.cocycle q
  have ho : IsOpen (K : Set A.Fiber) := by
    apply pureVerticalSubgroup_open_of_power A.cocycle A.ergodic q hq hn _ ⟨τ,b,hb,htb⟩
    intro u
    obtain ⟨c,bc,hbc,htc⟩ := vertical_difference_quasi_coboundary E (d+1) (fiberRight u)
      (measurePreserving_fiberRight (η := η) u).measurable (fun _ _ => Prod.ext rfl (mul_assoc _ _ _))
      (A.vertical_root_preserves u) A.ergodic q hq ht
    exact ⟨c,(verticalPhaseSubgroup_scalar _ _ _ _).mpr ⟨bc,hbc,htc⟩⟩
  have he : (K : Set A.Fiber) = univ := IsClopen.eq_univ ⟨K.isClosed_of_isOpen ho,ho⟩ ⟨1,K.one_mem⟩
  exact connected_pure_vertical_descent A.cocycle A.ergodic q hq (fun u => show u ∈ (K : Set A.Fiber) from he ▸ mem_univ u)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} (T : StationaryIntAction X μ)

private def measurableCircleFunctions (X : Type*) [MeasurableSpace X] : Subgroup (X → Circle) where
  carrier := {f | Measurable f}
  one_mem' := measurable_const
  mul_mem' := fun hf hg => hf.mul hg
  inv_mem' := fun hf => hf.inv

private def pullMeasurableCircle (k : ℤ) (f : measurableCircleFunctions X) : measurableCircleFunctions X :=
  ⟨f.val ∘ T.shift k,f.property.comp (T.preserves k).measurable⟩

private theorem pullMeasurableCircle_add (j k : ℤ) (f : measurableCircleFunctions X) :
    pullMeasurableCircle T (j+k) f = pullMeasurableCircle T j (pullMeasurableCircle T k f) := by
  apply Subtype.ext
  exact funext fun x => congrArg f.val (by rw [add_comm j k,T.shift_add])

private theorem pullMeasurableCircle_zero (f : measurableCircleFunctions X) :
    pullMeasurableCircle T 0 f = f := by
  apply Subtype.ext
  exact funext fun x => congrArg f.val (T.shift_zero x)

private def timeCircleAction : Multiplicative ℤ →* MulAut (measurableCircleFunctions X) where
  toFun a := {
    toFun := pullMeasurableCircle T a.toAdd
    invFun := pullMeasurableCircle T (-a.toAdd)
    left_inv := fun _ => by rw [←pullMeasurableCircle_add,neg_add_cancel,pullMeasurableCircle_zero]
    right_inv := fun _ => by rw [←pullMeasurableCircle_add,add_neg_cancel,pullMeasurableCircle_zero]
    map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext (pullMeasurableCircle_zero T)
  map_mul' a b := MulEquiv.ext (pullMeasurableCircle_add T a.toAdd b.toAdd)

/-- Signed iterates of a Borel circle multiplier make a strict cocycle
with exactly the prescribed generator, at every point. -/
def circleCocycleOfGenerator (q : X → Circle) (hq : Measurable q) : StrictFactorCocycle T mX Circle := by
  let t : SemidirectProduct (measurableCircleFunctions X) (Multiplicative ℤ) (timeCircleAction T) :=
    ⟨⟨q,hq⟩,Multiplicative.ofAdd 1⟩
  have ht (k : ℤ) : (t^k).right = Multiplicative.ofAdd k := by
    change SemidirectProduct.rightHom (t^k) = _
    rw [map_zpow]
    change Multiplicative.ofAdd (1 : ℤ) ^ k = _
    rw [←ofAdd_zsmul]
    simp
  refine { val := fun k => (t^k).left.val, measurable := fun k => (t^k).left.property, add := ?_ }
  intro k l x
  rw [zpow_add,SemidirectProduct.mul_left,ht k]
  exact mul_comm _ _

@[simp] theorem circleCocycleOfGenerator_one (q : X → Circle) (hq : Measurable q) :
    (circleCocycleOfGenerator T q hq).val 1 = q := by
  simp [circleCocycleOfGenerator]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Function

noncomputable section

variable {X Y : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [mY : MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν)

/-- A circle cocycle has type k downstairs if its pullback has type k
upstairs and the upstairs system has order at most k. The factor need
only intertwine time almost everywhere. -/
theorem hasCubePhase_of_pure_pullback (d : ℕ) {p : X → Y} (hp : MeasurePreserving p μ ν)
    (ht : ∀ k, p ∘ T.shift k =ᵐ[μ] S.shift k ∘ p) (hS : Ergodic (S.shift 1) ν)
    (horder : cornerFactor (d+1) T = mX) (q : Y → Circle) (hq : Measurable q)
    (h : HasCubePhase T d (q ∘ p)) : HasCubePhase S d q := by
  let D := circleCocycleOfGenerator S q hq
  obtain ⟨C,hC⟩ := StrictFactorCocycle.exists_ae_pullback S T D hp.measurable ht
  have hD : D.val 1 = q := circleCocycleOfGenerator_one S q hq
  have he := hC 1
  rw [hD] at he
  have hord := circle_extension_pure_of_type C d horder ((hasCubePhase_congr T d he).mpr h)
  let ξ := compactHaarProbability Circle
  let A := C.groupLift ξ
  let B := D.groupLift ξ
  let π := Prod.map p (id : Circle → Circle)
  have hπ : MeasurePreserving π (μ.prod ξ) (ν.prod ξ) := hp.prod (MeasurePreserving.id ξ)
  have hπt (k : ℤ) : ∀ᵐ z ∂μ.prod ξ, π (A.shift k z) = B.shift k (π z) := by
    have hfst : MeasurePreserving Prod.fst (μ.prod ξ) μ := measurePreserving_fst
    filter_upwards [hfst.quasiMeasurePreserving.ae (ht k),hfst.quasiMeasurePreserving.ae (hC k)] with z hz hcz
    exact Prod.ext hz (congrArg (· * z.2) hcz)
  have hB := cornerFactor_eq_of_measurable_ae_factor A B d hπ hπt (hord.symm ▸ hπ.measurable)
  obtain ⟨b,hb,hbt⟩ := pure_extension_character_type D hS d hB (MonoidHom.id Circle) continuous_id
  refine ⟨b,hb,hbt.mono fun z hz => ?_⟩
  have h1 := hz 1
  change b ((fullCubeCoordinates d S).cube.diagonal.shift 1 z) = circleCubeMode S d (D.val 1) z * b z at h1
  rwa [hD] at h1

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Function Filter

noncomputable section

variable {Y W : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}

/-- The type root assertion at one fixed order on the specified system. -/
def HasTypeRootProperty (S : StationaryIntAction Y η) (d : ℕ) : Prop :=
  ∀ (q : Y → Circle), Measurable q → ∀ n : ℕ, 0 < n →
    HasCubePhase S (d+1) q → HasCubePhase S d (fun x => q x^n) → HasCubePhase S d q

/-- The lower order root theorem is applied under each actual ergodic
square law before gluing the first derivative to a global certificate. -/
theorem type_root_of_square_components (S : StationaryIntAction Y η) (d : ℕ)
    (h : let V := S.cubeStep
      let γ := relativeSquare η (MeasurableSpace.invariants_le (S.shift 1))
      ∀ᵐ z ∂γ, ∃ e : Ergodic (V.shift 1) (ergodicComponentKernel γ (V.shift 1) z),
        HasTypeRootProperty (V.withInvariantMeasure _ e.toMeasurePreserving) d) :
    HasTypeRootProperty S (d+1) := by
  intro q hq n hn ht hp
  let r (z : Y × Y) := q z.1/q z.2
  have hr : Measurable r := (hq.comp measurable_fst).div (hq.comp measurable_snd)
  have hT := (hasCubePhase_succ_iff_square_components S (d+1) q hq).mp ht
  have hP := (hasCubePhase_succ_iff_square_components S d (fun x => q x^n) (hq.pow_const n)).mp hp
  apply (hasCubePhase_succ_iff_square_components S d q hq).mpr
  filter_upwards [h,hT,hP] with z hz hzT hzP
  obtain ⟨e,he⟩ := hz
  obtain ⟨_,heT⟩ := hzT
  obtain ⟨_,heP⟩ := hzP
  refine ⟨e,he r hr n hn heT ?_⟩
  simpa only [r,div_pow] using heP

theorem order_one_square_type_root (S : StationaryIntAction Y η) (he : Ergodic (S.shift 1) η)
    (ho : cornerFactor 2 S = mY) : HasTypeRootProperty S 2 := by
  apply type_root_of_square_components S 1
  filter_upwards [ae_square_components_pure S he 2 ho] with z hz
  obtain ⟨e,eo⟩ := hz
  exact ⟨e,fun q hq _ hn ht hp => order_one_type_root _ e eo q hq hn ht hp⟩

/-- Descend a putative root to the base, reflect both input types through
the pure extension, then pull the lower-order certificate back. -/
theorem AbelianCornerCover.type_root_of_base {d : ℕ} (A : AbelianCornerCover d S R) [ConnectedSpace A.Fiber]
    (hbase : HasTypeRootProperty S (d+1)) :
    HasTypeRootProperty (A.cocycle.groupLift (compactHaarProbability A.Fiber)) (d+1) := by
  intro q hq n hn ht hp
  let E := A.cocycle.groupLift (compactHaarProbability A.Fiber)
  let γ := η.prod (compactHaarProbability A.Fiber)
  have hπ : MeasurePreserving Prod.fst γ η := measurePreserving_fst
  have hπt (k : ℤ) : Prod.fst ∘ E.shift k =ᵐ[γ] S.shift k ∘ Prod.fst := .rfl
  have hS := ergodic_ae_factor hπ A.ergodic (S.preserves 1).measurable (hπt 1)
  obtain ⟨τ,b,hτ,hb,he⟩ := A.relative_power_descent q hq hn ht hp
  have hg (j : ℕ) := hasCubePhase_iff_of_ae_gauge E j (τ ∘ Prod.fst) q b hb he
  have hs : cornerFactor (d+2+1) E = (inferInstance : MeasurableSpace (Y × A.Fiber)) := by
    apply le_antisymm (cornerFactor_le _ E)
    calc
      (inferInstance : MeasurableSpace (Y × A.Fiber)) = cornerFactor (d+2) E := A.order.symm
      _ ≤ _ := cornerFactor_le_succ (d+2) E
  have htτ := hasCubePhase_of_pure_pullback E S (d+2) hπ hπt hS hs τ hτ ((hg _).mpr ht)
  have hgp := hasCubePhase_iff_of_ae_gauge E (d+1) ((fun y => τ y^n) ∘ Prod.fst)
    (fun x => q x^n) (fun x => b x^n) (hb.pow_const n) (he.mono fun x hx => by simp only [E,hx,mul_pow,div_pow,comp_apply])
  have hpτ := hasCubePhase_of_pure_pullback E S (d+1) hπ hπt hS A.order _ (hτ.pow_const n) (hgp.mpr hp)
  exact (hg _).mp (hasCubePhase_pullback E S (d+1) Prod.fst hπ (fun _ _ => rfl) τ (hbase τ hτ n hn htτ hpτ))

end

end OddLogChowla

end
