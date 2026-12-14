import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTwistedProductCoboundary
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofVerticalPhaseSubgroups
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactOrbitTopology
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantFiberPhaseDescent
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPoweredPairLawInvariance
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSignedSquareCoboundary
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSpace.Complete

section

namespace OddLogChowla

open MeasureTheory Set Function

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

abbrev FiberMotion (η : Measure Y) [IsProbabilityMeasure η] (G : Type*) [CommGroup G] [MetricSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] := SemidirectProduct (FiberPhase η G) G fiberPhaseAction

variable {S : StationaryIntAction Y η} (C : StrictFactorCocycle S mY G)

theorem phasePull_fiber_time (u : G) (b : FiberPhase η G) :
    let E := C.groupLift (compactHaarProbability G)
    phasePull (E.preserves 1) (fiberPhasePull u b) = fiberPhasePull u (phasePull (E.preserves 1) b) := by
  let E := C.groupLift (compactHaarProbability G)
  have co (z : Y × G) : fiberRight u (E.shift 1 z) = E.shift 1 (fiberRight u z) := Prod.ext rfl (mul_assoc _ _ _)
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_compMeasurePreserving (fiberPhasePull u b) (E.preserves 1),
    (E.preserves 1).quasiMeasurePreserving.ae_eq_comp (AEEqFun.coeFn_compMeasurePreserving b (measurePreserving_fiberRight u)),
    AEEqFun.coeFn_compMeasurePreserving (phasePull (E.preserves 1) b) (measurePreserving_fiberRight u),
    (measurePreserving_fiberRight (η := η) u).quasiMeasurePreserving.ae_eq_comp (AEEqFun.coeFn_compMeasurePreserving b (E.preserves 1))] with z h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans ((congrArg b (co z)).trans (h₄.symm.trans h₃.symm)))

def fiberMotionTime : FiberMotion η G →* FiberMotion η G :=
  SemidirectProduct.map (phasePull ((C.groupLift (compactHaarProbability G)).preserves 1)) (MonoidHom.id G)
    (fun u => MonoidHom.ext (phasePull_fiber_time C u))

/-- The actual time equation cuts out a subgroup of all measurable lifts
of vertical translations on a general skew product. -/
def pureLiftGroup (q : FiberPhase η G) : Subgroup (FiberMotion η G) :=
  ((MulAut.conj (SemidirectProduct.inl q : FiberMotion η G)⁻¹).toMonoidHom).eqLocus (fiberMotionTime C)

theorem pureLiftGroup_mem_iff (q : FiberPhase η G) (h : FiberMotion η G) :
    h ∈ pureLiftGroup C q ↔
      h.left * fiberPhasePull h.right q = q * phasePull ((C.groupLift (compactHaarProbability G)).preserves 1) h.left := by
  let F : FiberMotion η G := SemidirectProduct.inl q
  change F⁻¹*h*(F⁻¹)⁻¹ = fiberMotionTime C h ↔ _
  rw [inv_inv,mul_assoc,inv_mul_eq_iff_eq_mul]
  constructor
  · intro he
    have hh := congrArg SemidirectProduct.left he
    change h.left * fiberPhasePull h.right q = q * fiberPhasePull 1 _ at hh
    rwa [fiberPhasePull_one] at hh
  · intro he
    apply SemidirectProduct.ext
    · change h.left * fiberPhasePull h.right q = q * fiberPhasePull 1 _
      rwa [fiberPhasePull_one]
    · change h.right*1 = 1*h.right
      simp

def pureLiftBase (q : FiberPhase η G) : pureLiftGroup C q →* G := SemidirectProduct.rightHom.comp (pureLiftGroup C q).subtype

def fiberScalar : Circle →* FiberMotion η G := SemidirectProduct.inl.comp
  { toFun := AEEqFun.const (Y × G), map_one' := rfl, map_mul' := fun _ _ => rfl }

theorem fiberScalar_commute (c : Circle) (h : FiberMotion η G) : Commute (fiberScalar c) h := by
  apply SemidirectProduct.ext
  · change AEEqFun.const _ c * fiberPhasePull 1 h.left = h.left * fiberPhasePull h.right (AEEqFun.const _ c)
    rw [fiberPhasePull_one]
    exact mul_comm _ _
  · change 1*h.right = h.right*1
    simp

def pureLiftScalar (q : FiberPhase η G) : Circle →* pureLiftGroup C q :=
  (fiberScalar (Y := Y) (η := η) (G := G)).codRestrict _ fun c => by
    rw [pureLiftGroup_mem_iff]
    change AEEqFun.const _ c * fiberPhasePull 1 q = q * _
    rw [fiberPhasePull_one]
    exact mul_comm _ _

theorem pureLiftBase_surjective (q : Y × G → Circle) (hq : Measurable q)
    (hu : ∀ u, verticalPhaseCondition C q u 1) : Surjective (pureLiftBase C (AEEqFun.mk q hq.aestronglyMeasurable)) := by
  intro u
  obtain ⟨b,hb,hbt⟩ := hu u
  let B : FiberPhase η G := AEEqFun.mk b hb.aestronglyMeasurable
  let Q : FiberPhase η G := AEEqFun.mk q hq.aestronglyMeasurable
  refine ⟨⟨(⟨B,u⟩ : FiberMotion η G),(pureLiftGroup_mem_iff C Q _).mpr ?_⟩,rfl⟩
  apply AEEqFun.mk_eq_mk.mpr
  filter_upwards [hbt] with z hz
  change b z*q (fiberRight u z) = q z*b ((C.groupLift (compactHaarProbability G)).shift 1 z)
  rw [hz,div_one]
  calc
    _ = (q (fiberRight u z)/q z*q z)*b z := by rw [div_mul_cancel]; exact mul_comm _ _
    _ = _ := by ac_rfl

theorem pureLiftScalar_injective (q : FiberPhase η G) : Injective (pureLiftScalar C q) := by
  intro c d he
  have ht : (AEEqFun.const (Y × G) c : FiberPhase η G) = AEEqFun.const (Y × G) d :=
    congrArg (fun h : pureLiftGroup C q => h.val.left) he
  exact (AEEqFun.mk_eq_mk.mp ht).exists.choose_spec

theorem pureLiftScalar_range (q : FiberPhase η G) (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G))) :
    (pureLiftScalar C q).range = (pureLiftBase C q).ker := by
  apply le_antisymm
  · rintro _ ⟨c,rfl⟩
    rfl
  · intro h hh
    have hu : h.val.right = 1 := hh
    have he := (pureLiftGroup_mem_iff C q h.val).mp h.property
    rw [hu,fiberPhasePull_one,mul_comm h.val.left] at he
    have hf := mul_left_cancel he
    have hfix : (fun x => h.val.left ((C.groupLift (compactHaarProbability G)).shift 1 x)) =ᵐ[η.prod (compactHaarProbability G)] h.val.left :=
      (AEEqFun.coeFn_compMeasurePreserving h.val.left ((C.groupLift (compactHaarProbability G)).preserves 1)).symm.trans
        (ae_of_all _ (fun z => congrArg (fun b : FiberPhase η G => b z) hf.symm))
    obtain ⟨d,hd⟩ := hE.ae_eq_const_of_ae_eq_comp₀ h.val.left.measurable.nullMeasurable hfix
    exact ⟨d,Subtype.ext (SemidirectProduct.ext (AEEqFun.ext ((AEEqFun.coeFn_const _ _).trans hd.symm)) hu.symm)⟩

theorem pureLiftBase_kernel_central (q : FiberPhase η G) (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G))) :
    (pureLiftBase C q).ker ≤ Subgroup.center (pureLiftGroup C q) := by
  rw [←pureLiftScalar_range C q hE]
  rintro _ ⟨c,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro h
  exact Subtype.ext (fiberScalar_commute c h.val).eq.symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped Topology Pointwise

noncomputable section

variable {H G : Type*} [Group H] [MetricSpace H] [IsTopologicalGroup H] [PolishSpace H]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- A scalar multiplier with a nonzero coefficient detects the local
kernel. Normalizing this coefficient gives a Borel slice and proves
openness of the projection without any local compactness assumption. -/
theorem scalar_lift_projection_open (p : H →* G) (hp : Continuous p) (hs : Surjective p)
    (j : Circle →* H) (hj : Continuous j) (hj0 : ∀ c, p (j c) = 1)
    (M : H → ℂ) (hM : Continuous M) (h₁ : M 1 = 1)
    (hscale : ∀ c h, M (j c*h) = (c:ℂ)*M h)
    (hker : ∀ h, p h = 1 → M h ≠ 0 → ∃ c, h = j c) : IsOpenMap p := by
  borelize H
  let N (h : H) := j (meanDirection (M h))⁻¹*h
  have N1 : N 1 = 1 := by simp [N,h₁,meanDirection_one]
  have fixed {h : H} (hh : M h = (‖M h‖:ℂ)) : N h = h := by
    have he : meanDirection (M h) = 1 := by
      rw [hh,meanDirection,Complex.arg_ofReal_of_nonneg (norm_nonneg _),Circle.exp_zero]
    simp [N,he]
  have normalized (h : H) : M (N h) = (‖M h‖:ℂ) := by
    change M (j (meanDirection (M h))⁻¹*h) = _
    rw [hscale,Circle.coe_inv]
    have he := norm_mul_meanDirection (M h)
    conv_lhs => rhs; rw [←he]
    rw [mul_left_comm,inv_mul_cancel₀ (Circle.coe_ne_zero _),mul_one]
  have orbit (c : Circle) (h : H) (hh : M h ≠ 0) : N (j c*h) = N h := by
    simp only [N,hscale,meanDirection_circle_mul c hh,mul_inv_rev,map_mul,map_inv]
    group
  let O := M ⁻¹' Complex.slitPlane
  have hO : IsOpen O := Complex.isOpen_slitPlane.preimage hM
  have h1O : 1 ∈ O := by simp [O,h₁]
  have hcN : ContinuousAt N 1 :=
    (hj.continuousAt.comp ((continuousAt_meanDirection h1O).comp hM.continuousAt).inv).mul continuousAt_id
  obtain ⟨V,hV,_,hVi,hVs⟩ := exists_closed_nhds_one_inv_eq_mul_subset (hO.mem_nhds h1O)
  let D := interior V ∩ O
  have h1D : 1 ∈ D := ⟨mem_interior_iff_mem_nhds.mpr hV,h1O⟩
  apply isOpenMap_of_borel_neighborhood_images _ hs
  intro W hW
  let U := D ∩ interior W
  let A := {h | M h = (‖M h‖ : ℂ)}
  have hU : IsOpen U := (isOpen_interior.inter hO).inter isOpen_interior
  have h1U : 1 ∈ U := ⟨h1D,mem_interior_iff_mem_nhds.mpr hW⟩
  have hA : IsClosed A := isClosed_eq hM (Complex.continuous_ofReal.comp hM.norm)
  have hm := hU.measurableSet.inter hA.measurableSet
  have hi : InjOn p (U ∩ A) := by
    intro h hh k hk he
    have hdiv : h/k ∈ V/V := div_mem_div (interior_subset hh.1.1.1) (interior_subset hk.1.1.1)
    rw [div_eq_mul_inv,hVi] at hdiv
    obtain ⟨c,hc⟩ := hker (h/k) (by rw [map_div,he,div_self']) (Complex.slitPlane_ne_zero (hVs hdiv))
    have hor : N h = N k := by rw [div_eq_iff_eq_mul.mp hc]; exact orbit _ _ (Complex.slitPlane_ne_zero hk.1.1.2)
    exact (fixed hh.2).symm.trans (hor.trans (fixed hk.2))
  refine ⟨p '' (U ∩ A),hm.image_of_continuousOn_injOn hp.continuousOn hi,
    image_mono (fun h hh => interior_subset hh.1.2),N ⁻¹' U,?_,?_⟩
  · exact hcN.preimage_mem_nhds (by simpa only [N1] using hU.mem_nhds h1U)
  · rintro _ ⟨h,hh,rfl⟩
    refine ⟨N h,⟨hh,?_⟩,?_⟩
    · change M (N h) = (‖M (N h)‖ : ℂ)
      rw [normalized,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    · simp [N,map_mul,hj0]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Submodule Algebra
open scoped Topology ComplexConjugate

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]

def complexCharacter (χ : ContinuousMonoidHom G Circle) : C(G,ℂ) :=
  ⟨fun x => (χ x : ℂ),continuous_subtype_val.comp χ.continuous⟩

private def characterAlgebra (G : Type*) [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] :
    StarSubalgebra ℂ C(G,ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range complexCharacter)
  star_mem' := by
    change Algebra.adjoin ℂ (range complexCharacter) ≤ star (Algebra.adjoin ℂ (range complexCharacter))
    refine adjoin_le ?_
    rintro _ ⟨χ,rfl⟩
    refine subset_adjoin ⟨χ⁻¹,ContinuousMap.ext fun x => ?_⟩
    exact Circle.coe_inv_eq_conj (χ x)

theorem continuous_character_span_dense :
    (span ℂ (range (complexCharacter (G := G)))).topologicalClosure = ⊤ := by
  let A := characterAlgebra G
  have hA : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨χ,hχ⟩ := compact_character_separates (g := x/y) (div_ne_one.mpr hxy)
    refine ⟨_,⟨complexCharacter χ,subset_adjoin ⟨χ,rfl⟩,rfl⟩,fun he => hχ ?_⟩
    rw [map_div,div_eq_one]
    exact Subtype.ext he
  have he : A.toSubalgebra.toSubmodule = span ℂ (range complexCharacter) := by
    apply adjoin_eq_span_of_subset
    refine Subset.trans ?_ Submodule.subset_span
    intro v hv
    refine Submonoid.closure_induction (fun _ => id) ⟨1,rfl⟩ ?_ hv
    rintro _ _ _ _ ⟨χ,rfl⟩ ⟨ψ,rfl⟩
    exact ⟨χ*ψ,rfl⟩
  rw [←he]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA)

variable [MeasurableSpace G] [BorelSpace G]

/-- The ambient characters are complete for Haar L² on every compact
metrizable abelian group, including groups having finite components. -/
theorem haar_character_L2_span_dense :
    (span ℂ (range (fun χ : ContinuousMonoidHom G Circle =>
      ContinuousMap.toLp 2 (compactHaarProbability G) ℂ (complexCharacter χ)))).topologicalClosure = ⊤ := by
  convert! (ContinuousMap.toLp_denseRange ℂ (compactHaarProbability G) ℂ (p := 2) (by norm_num)).topologicalClosure_map_submodule
    (continuous_character_span_dense (G := G))
  rw [map_span,range_comp']
  rfl

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Submodule Algebra
open scoped Topology ComplexConjugate

noncomputable section

variable {K H : Type*} [CommGroup K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [CommGroup H] [MetricSpace H] [IsTopologicalGroup H] [CompactSpace H]

omit [IsTopologicalGroup K] in
private theorem restricted_character_span_dense (j : ContinuousMonoidHom K H) (hj : Injective j) :
    (span ℂ (range (fun χ : ContinuousMonoidHom H Circle => complexCharacter (χ.comp j)))).topologicalClosure = ⊤ := by
  let C (χ : ContinuousMonoidHom H Circle) := complexCharacter (χ.comp j)
  let A : StarSubalgebra ℂ C(K,ℂ) := {
    toSubalgebra := Algebra.adjoin ℂ (range C)
    star_mem' := by
      change Algebra.adjoin ℂ (range C) ≤ star (Algebra.adjoin ℂ (range C))
      apply adjoin_le
      rintro _ ⟨χ,rfl⟩
      exact subset_adjoin ⟨χ⁻¹,ContinuousMap.ext fun x => Circle.coe_inv_eq_conj (χ (j x))⟩ }
  have sep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨χ,hχ⟩ := compact_character_separates (g := j x/j y) (div_ne_one.mpr (hj.ne hxy))
    refine ⟨_,⟨C χ,subset_adjoin ⟨χ,rfl⟩,rfl⟩,fun he => hχ ?_⟩
    rw [map_div,div_eq_one]
    exact Subtype.ext he
  have he : A.toSubalgebra.toSubmodule = span ℂ (range C) := by
    apply adjoin_eq_span_of_subset
    refine Subset.trans ?_ Submodule.subset_span
    intro v hv
    refine Submonoid.closure_induction (fun _ => id) ⟨1,rfl⟩ ?_ hv
    rintro _ _ _ _ ⟨χ,rfl⟩ ⟨ψ,rfl⟩
    exact ⟨χ*ψ,rfl⟩
  rw [←he]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A sep)

/-- A character on a closed embedded compact metrizable abelian subgroup
extends to the ambient compact abelian group. The restricted characters
are dense by Stone–Weierstrass and are mutually Haar orthogonal. -/
theorem exists_compact_character_extension (j : ContinuousMonoidHom K H) (hj : Injective j)
    (φ : ContinuousMonoidHom K Circle) : ∃ χ : ContinuousMonoidHom H Circle, χ.comp j = φ := by
  borelize K
  let ν := compactHaarProbability K
  let V (ψ : ContinuousMonoidHom K Circle) := ContinuousMap.toLp 2 ν ℂ (complexCharacter ψ)
  let v := V φ
  let l := innerSL ℂ v
  have hd : (span ℂ (range (fun χ : ContinuousMonoidHom H Circle => V (χ.comp j)))).topologicalClosure = ⊤ := by
    convert! (ContinuousMap.toLp_denseRange ℂ ν ℂ (p := 2) (by norm_num)).topologicalClosure_map_submodule
      (restricted_character_span_dense j hj)
    rw [map_span,←range_comp']
    rfl
  by_contra! hall
  have hker : (⊤ : Submodule ℂ (Lp ℂ 2 ν)) ≤ l.ker := by
    rw [←hd]
    apply Submodule.topologicalClosure_minimal _ _ l.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨χ,rfl⟩
    let ψ := χ.comp j
    obtain ⟨a,ha⟩ : ∃ a, ψ a ≠ φ a := by
      by_contra! he
      exact hall χ (ContinuousMonoidHom.ext he)
    let f (x : K) : ℂ := (ψ x : ℂ)/(φ x : ℂ)
    have hi : (∫ x, f x ∂ν) = 0 := by
      have hm (x : K) : f (a*x) = f a*f x := by simp only [f,map_mul,Circle.coe_mul,mul_div_mul_comm]
      have he := integral_mul_left_eq_self (μ := ν) f a
      simp only [hm,integral_const_mul] at he
      have hne : f a ≠ 1 := fun h => ha (Subtype.ext ((div_eq_one_iff_eq (Circle.coe_ne_zero _)).mp h))
      by_contra hz
      exact hne (mul_right_cancel₀ hz (he.trans (one_mul _).symm))
    show inner ℂ v (V ψ) = 0
    rw [L2.inner_def,←hi]
    apply integral_congr_ae
    have hφ : (v : K → ℂ) =ᵐ[ν] complexCharacter φ := ContinuousMap.coeFn_toLp ν (complexCharacter φ)
    have hψ : (V ψ : K → ℂ) =ᵐ[ν] complexCharacter ψ := ContinuousMap.coeFn_toLp ν (complexCharacter ψ)
    filter_upwards [hφ,hψ] with x hx hy
    change inner ℂ (v x) (V ψ x) = _
    rw [show v x = (φ x : ℂ) from hx,show V ψ x = (ψ x : ℂ) from hy,RCLike.inner_apply]
    exact congrArg (fun z : ℂ => (ψ x : ℂ)*z) ((Circle.coe_inv_eq_conj _).symm.trans (Circle.coe_inv _))
  have hv : v = 0 := inner_self_eq_zero.mp (hker (show v ∈ ⊤ from trivial))
  have hf : (v : K → ℂ) =ᵐ[ν] complexCharacter φ := ContinuousMap.coeFn_toLp ν (complexCharacter φ)
  rw [hv] at hf
  obtain ⟨x,h0,hφ⟩ := ((Lp.coeFn_zero ℂ 2 ν).and hf).exists
  exact Circle.coe_ne_zero (φ x) (hφ.symm.trans h0)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter
open scoped Pointwise Topology commutatorElement

noncomputable section

variable {H G : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

omit [IsTopologicalGroup G] in
/-- An open continuous surjective group homomorphism with compact kernel
is proper. In particular a compact quotient gives a compact total group. -/
theorem compact_of_compact_kernel_quotient (p : H →* G) (hp : Continuous p) (hs : Surjective p)
    (ho : IsOpenMap p) (hk : IsCompact (p.ker : Set H)) : CompactSpace H := by
  have hsat (A : Set H) : p ⁻¹' (p '' A) = A * (p.ker : Set H) := by
    ext h
    constructor
    · rintro ⟨a,ha,he⟩
      refine ⟨a,ha,a⁻¹*h,?_,by simp⟩
      change p (a⁻¹*h) = 1
      simp [he]
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨a,ha,by rw [map_mul,show p b = 1 from hb,mul_one]⟩
  have hclosed : IsClosedMap p := by
    intro A hA
    apply (ho.isQuotientMap hp hs).isClosed_preimage.mp
    rw [hsat]
    exact hA.mul_right_of_isCompact hk
  have hproper : IsProperMap p := by
    apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hp,hclosed,?_⟩
    intro y
    obtain ⟨a,rfl⟩ := hs y
    have h := hsat {a}
    rw [image_singleton,singleton_mul] at h
    rw [h]
    exact hk.image (continuous_const.mul continuous_id)
  exact isCompact_univ_iff.mp (by simpa using hproper.isCompact_preimage (K := univ) isCompact_univ)

variable [CompactSpace H] [FirstCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]

omit [CompactSpace G] in
/-- In a compact central circle extension, the Haar mean of a commutator
character is nonzero exactly on the center. Continuity gives an open
center and connectedness of the quotient makes the group abelian. -/
theorem commute_of_connected_central_circle [ConnectedSpace G] (p : H →* G) (hp : IsOpenMap p)
    (e : p.ker ≃* Circle) (he : Continuous e) (hcent : p.ker ≤ Subgroup.center H) :
    ∀ a b : H, Commute a b := by
  let C (a b : H) : p.ker := ⟨⁅a,b⁆,by change p ⁅a,b⁆ = 1; rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]⟩
  let f (a b : H) : ℂ := (e (C a b) : Circle)
  have hc : Continuous f.uncurry := by
    apply continuous_subtype_val.comp (he.comp _)
    apply Continuous.subtype_mk
    change Continuous fun z : H × H => z.1*z.2*z.1⁻¹*z.2⁻¹
    fun_prop
  have hm (a b c : H) : f a (b*c) = f a b*f a c := by
    have co : b * ⁅a,c⁆ = ⁅a,c⁆ * b := (Subgroup.mem_center_iff.mp (hcent (C a c).property)) b
    have hh : C a (b*c) = C a b * C a c := Subtype.ext (by
      change ⁅a,b*c⁆ = ⁅a,b⁆*⁅a,c⁆
      rw [commutatorElement_mul_right_eq_mul_conj,mul_assoc ⁅a,b⁆ b,co,←mul_assoc,mul_inv_cancel_right])
    simp only [f,hh,map_mul,Circle.coe_mul]
  let ν := compactHaarProbability H
  let M (a : H) := ∫ b, f a b ∂ν
  have hM : Continuous M := by
    simpa only [Measure.restrict_univ] using (continuous_parametric_integral_of_continuous (μ := ν) hc (s := univ) isCompact_univ)
  have h1 : M 1 = 1 := by
    have ha (b : H) : C 1 b = 1 := Subtype.ext (commutatorElement_one_left b)
    simp [M,f,ha]
  have memb {a : H} (ha : M a ≠ 0) : a ∈ Subgroup.center H := by
    apply Subgroup.mem_center_iff.mpr
    intro b
    have hi := integral_mul_left_eq_self (μ := ν) (f a) b
    simp only [hm,integral_const_mul] at hi
    have hv : f a b = 1 := mul_right_cancel₀ ha (hi.trans (one_mul _).symm)
    have ht : C a b = 1 := e.injective ((Circle.ext hv).trans (map_one e).symm)
    exact (commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val ht)).symm
  have ho : IsOpen ((Subgroup.center H) : Set H) := by
    apply Subgroup.isOpen_of_mem_nhds
    have h1m : (1 : H) ∈ {a | M a ≠ 0} := by change M 1 ≠ 0; rw [h1]; exact one_ne_zero
    exact mem_of_superset ((isOpen_ne_fun hM continuous_const).mem_nhds h1m) (fun _ => memb)
  let A := (Subgroup.center H).map p
  have hop : IsOpen (A : Set G) := hp _ ho
  have htop : (A : Set G) = univ := IsClopen.eq_univ ⟨A.isClosed_of_isOpen hop,hop⟩ ⟨1,A.one_mem⟩
  intro a b
  have hmem : p a ∈ (A : Set G) := htop ▸ mem_univ _
  obtain ⟨x,hx,heq⟩ := hmem
  have hax : x⁻¹*a ∈ p.ker := by change p (x⁻¹*a) = 1; simp [heq]
  have ha : a ∈ Subgroup.center H := by simpa using (Subgroup.center H).mul_mem hx (hcent hax)
  exact ((Subgroup.mem_center_iff.mp ha) b).symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Topology

noncomputable section

/-- A central extension of a connected compact abelian group by the
circle has a continuous homomorphic section. All continuity and
surjectivity hypotheses refer to the original projection. -/
theorem connected_circle_extension_section {H G : Type*} [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [ConnectedSpace G]
    (p : H →* G) (hp : Continuous p) (hs : Surjective p) (ho : IsOpenMap p)
    (j : Circle →* H) (hj : Continuous j) (hi : Injective j) (hker : j.range = p.ker)
    (hc : p.ker ≤ Subgroup.center H) : ∃ s : G →* H, Continuous s ∧ RightInverse s p := by
  have hj0 (c : Circle) : j c ∈ p.ker := hker ▸ ⟨c,rfl⟩
  have hcompact : IsCompact (p.ker : Set H) := by
    rw [←hker]
    exact isCompact_range hj
  let : CompactSpace H := compact_of_compact_kernel_quotient p hp hs ho hcompact
  let J := j.codRestrict p.ker hj0
  have hsur : Surjective J := by
    intro k
    obtain ⟨c,he⟩ : k.val ∈ j.range := hker.symm ▸ k.property
    exact ⟨c,Subtype.ext he⟩
  let E := MulEquiv.ofBijective J ⟨fun _ _ he => hi (congrArg Subtype.val he),hsur⟩
  have hE : Continuous E.toEquiv := hj.subtype_mk _
  borelize H
  have hcomm := commute_of_connected_central_circle p ho E.symm
    (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := E.toEquiv) hE) hc
  let hGroup := (inferInstance : Group H)
  let : CommGroup H := { hGroup with mul_comm := fun a b => (hcomm a b).eq }
  let j' : ContinuousMonoidHom Circle H := ⟨j,hj⟩
  obtain ⟨r,hr⟩ := exists_compact_character_extension j' hi (ContinuousMonoidHom.id Circle)
  have ret (t : Circle) : r (j t) = t := DFunLike.congr_fun hr t
  let L := r.toMonoidHom.ker
  let hL : IsClosed (L : Set H) := isClosed_singleton.preimage r.continuous
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL.isCompact
  let pL := p.comp L.subtype
  have inj : Injective pL := by
    intro a b hab
    have hab' : a.val / b.val ∈ p.ker := by change p (a.val / b.val) = 1; rw [map_div]; exact div_eq_one.mpr hab
    obtain ⟨t,ht⟩ : a.val / b.val ∈ j.range := hker.symm ▸ hab'
    have h₁ : r (j t) = 1 := by rw [ht,map_div,show r a.val = 1 from a.property,show r b.val = 1 from b.property,div_one]
    have ht₁ : t = 1 := (ret t).symm.trans h₁
    exact Subtype.ext (div_eq_one.mp (ht.symm.trans (ht₁ ▸ map_one j)))
  have sur : Surjective pL := by
    intro u
    obtain ⟨h,rfl⟩ := hs u
    let k := h / j (r h)
    have hk : k ∈ L := by change r (h / j (r h)) = 1; rw [map_div,ret,div_self']
    refine ⟨⟨k,hk⟩,?_⟩
    change p (h / j (r h)) = p h
    rw [map_div,show p (j (r h)) = 1 from hj0 _,div_one]
  let F := MulEquiv.ofBijective pL ⟨inj,sur⟩
  have hF : Continuous F.toEquiv := hp.comp continuous_subtype_val
  exact ⟨L.subtype.comp F.symm.toMonoidHom,continuous_subtype_val.comp
    (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := F.toEquiv) hF),fun u => F.apply_symm_apply u⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

instance fiberMotionMetric : MetricSpace (FiberMotion η G) :=
  MetricSpace.induced SemidirectProduct.equivProd SemidirectProduct.equivProd.injective inferInstance

theorem fiberMotion_isometry : Isometry (SemidirectProduct.equivProd : FiberMotion η G ≃ FiberPhase η G × G) := fun _ _ => rfl

instance fiberMotion_complete : CompleteSpace (FiberMotion η G) := by
  apply (completeSpace_iff_isComplete_range (fiberMotion_isometry (η := η) (G := G)).isUniformInducing).mpr
  rw [Equiv.range_eq_univ]
  exact isComplete_univ

variable [StandardBorelSpace Y]

instance fiberMotion_secondCountable : SecondCountableTopology (FiberMotion η G) :=
  (fiberMotion_isometry (η := η) (G := G)).isEmbedding.isInducing.secondCountableTopology

omit [StandardBorelSpace Y] in
theorem continuous_fiberMotion_left : Continuous (SemidirectProduct.left : FiberMotion η G → FiberPhase η G) :=
  continuous_fst.comp fiberMotion_isometry.continuous

omit [StandardBorelSpace Y] in
theorem continuous_fiberMotion_right : Continuous (SemidirectProduct.right : FiberMotion η G → G) :=
  continuous_snd.comp fiberMotion_isometry.continuous

instance fiberMotion_topologicalGroup : IsTopologicalGroup (FiberMotion η G) where
  continuous_mul := by
    let L := continuous_fiberMotion_left (η := η) (G := G)
    let R := continuous_fiberMotion_right (η := η) (G := G)
    apply fiberMotion_isometry.isEmbedding.isInducing.continuous_iff.mpr
    exact ((L.comp continuous_fst).mul (continuous_fiberPhaseAction.comp ((R.comp continuous_fst).prodMk (L.comp continuous_snd)))).prodMk
      ((R.comp continuous_fst).mul (R.comp continuous_snd))
  continuous_inv := by
    let L := continuous_fiberMotion_left (η := η) (G := G)
    let R := continuous_fiberMotion_right (η := η) (G := G)
    apply fiberMotion_isometry.isEmbedding.isInducing.continuous_iff.mpr
    exact (continuous_fiberPhaseAction.comp (R.inv.prodMk L.inv)).prodMk R.inv

variable {S : StationaryIntAction Y η} (C : StrictFactorCocycle S mY G)

theorem pureLiftGroup_closed (q : FiberPhase η G) : IsClosed (pureLiftGroup C q : Set (FiberMotion η G)) := by
  have hh : (pureLiftGroup C q : Set (FiberMotion η G)) = {h | h.left * fiberPhasePull h.right q =
      q * phasePull ((C.groupLift (compactHaarProbability G)).preserves 1) h.left} := Set.ext (pureLiftGroup_mem_iff C q)
  rw [hh]
  exact isClosed_eq (continuous_fiberMotion_left.mul (continuous_fiberPhaseAction.comp (continuous_fiberMotion_right.prodMk continuous_const)))
    (continuous_const.mul ((continuous_phasePull _).comp continuous_fiberMotion_left))

omit [StandardBorelSpace Y] in
theorem continuous_pureLiftBase (q : FiberPhase η G) : Continuous (pureLiftBase C q) :=
  continuous_fiberMotion_right.comp continuous_subtype_val

omit [StandardBorelSpace Y] in
theorem continuous_pureLiftScalar (q : FiberPhase η G) : Continuous (pureLiftScalar C q) := by
  apply Continuous.subtype_mk
  apply fiberMotion_isometry.isEmbedding.isInducing.continuous_iff.mpr
  exact (continuous_circlePhaseConst (η.prod (compactHaarProbability G))).prodMk continuous_const

/-- In a connected vertical group, a pure lift for each rotation gives a
single continuous homomorphic choice of pure lifts. -/
theorem exists_continuous_pureLift_section [ConnectedSpace G] (q : FiberPhase η G)
    (hE : Ergodic ((C.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (hs : Surjective (pureLiftBase C q)) :
    ∃ s : G →* pureLiftGroup C q, Continuous s ∧ RightInverse s (pureLiftBase C q) := by
  let γ := η.prod (compactHaarProbability G)
  let M (h : pureLiftGroup C q) := circlePhaseMean γ h.val.left
  have hM : Continuous M := (continuous_circlePhaseMean γ).comp (continuous_fiberMotion_left.comp continuous_subtype_val)
  let : PolishSpace (pureLiftGroup C q) := (pureLiftGroup_closed C q).polishSpace
  have hr := pureLiftScalar_range C q hE
  apply connected_circle_extension_section (pureLiftBase C q) (continuous_pureLiftBase C q) hs _ (pureLiftScalar C q)
    (continuous_pureLiftScalar C q) (pureLiftScalar_injective C q) hr (pureLiftBase_kernel_central C q hE)
  apply scalar_lift_projection_open _ (continuous_pureLiftBase C q) hs (pureLiftScalar C q) (continuous_pureLiftScalar C q)
    (fun _ => rfl) M hM (circlePhaseMean_one γ)
  · intro c h
    change circlePhaseMean γ (AEEqFun.const _ c * fiberPhasePull 1 h.val.left) = _
    rw [fiberPhasePull_one]
    exact circlePhaseMean_const_mul γ c _
  · intro h hker _
    obtain ⟨c,hc⟩ : h ∈ (pureLiftScalar C q).range := hr ▸ hker
    exact ⟨c,hc.symm⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set TopologicalSpace
open scoped Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsSeparable μ]

/-- One jointly measurable evaluation represents every complex L² vector
separately almost everywhere. It is built from countably many fixed
representatives with a summable uniform L² approximation rate. -/
theorem joint_L2_representative [MeasurableSpace (Lp ℂ 2 μ)] [BorelSpace (Lp ℂ 2 μ)] :
    ∃ J : Lp ℂ 2 μ × X → ℂ, Measurable J ∧ ∀ v : Lp ℂ 2 μ, (fun x => J (v,x)) =ᵐ[μ] v := by
  classical
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let E : Type _ := Lp ℂ 2 μ
  let d := denseSeq E
  let r (n : ℕ) := (1/2 : ℝ)^n
  have hr (n : ℕ) : 0 < r n := pow_pos (by norm_num) _
  have he (n : ℕ) (v : E) : ∃ k, dist (d k) v < r n / 4 := by
    obtain ⟨_,⟨k,rfl⟩,hk⟩ := Metric.mem_closure_iff.mp (denseRange_denseSeq E v) _ (div_pos (hr n) (by norm_num : (0:ℝ)<4))
    exact ⟨k,by rwa [dist_comm]⟩
  let k (n : ℕ) (v : E) := Nat.find (he n v)
  have hk (n : ℕ) : Measurable (k n) := measurable_find _ (fun j => measurableSet_lt (measurable_const.dist measurable_id) measurable_const)
  let U (n : ℕ) (z : E × X) : ℂ := d (k n z.1) z.2
  have hm : Measurable (fun z : ℕ × X => d z.1 z.2) :=
    measurable_from_prod_countable_right (fun j : ℕ => (Lp.stronglyMeasurable (d j)).measurable)
  have hU (n : ℕ) : Measurable (U n) := hm.comp (((hk n).comp measurable_fst).prodMk measurable_snd)
  let J (z : E × X) := limUnder atTop (fun n : ℕ => U n z)
  refine ⟨J,(StronglyMeasurable.limUnder (l := atTop) (fun n => (hU n).stronglyMeasurable)).measurable,?_⟩
  intro v
  let W (n : ℕ) := d (k n v)
  have hw (n : ℕ) : dist (W n) v < r n / 4 := Nat.find_spec (he n v)
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hW : Tendsto W atTop (𝓝 v) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hw n).le.trans (by linarith [hr n])) hr0)
  obtain ⟨φ,hφ,hl⟩ := (tendstoInMeasure_of_tendsto_Lp hW).exists_seq_tendsto_ae
  have hcau (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
      eLpNorm ((fun x => (W n) x) - (fun x => (W m) x)) 2 μ < ENNReal.ofReal (r N) := by
    rw [←Lp.edist_def,edist_dist]
    apply (ENNReal.ofReal_lt_ofReal_iff (hr N)).mpr
    have h₁ : r n ≤ r N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have h₂ : r m ≤ r N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have h₃ := dist_triangle_right (W n) (W m) v
    linarith [hw n,hw m,hr N]
  have hsum : ∑' n, ENNReal.ofReal (r n) ≠ ⊤ := by
    simp only [r,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [ENNReal.ofReal_div_of_pos,ENNReal.tsum_geometric]
  have H := Lp.ae_tendsto_of_cauchy_eLpNorm (fun n => (Lp.stronglyMeasurable (W n)).aestronglyMeasurable)
    (by norm_num : 1 ≤ (2 : ENNReal)) hsum hcau
  filter_upwards [H,hl] with x hx hy
  obtain ⟨l,ht⟩ := hx
  exact ht.limUnder_eq.trans (tendsto_nhds_unique (ht.comp hφ.tendsto_atTop) hy)

end

end OddLogChowla

end
