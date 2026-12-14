import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofQuadraticCommutators
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPoweredPairLawInvariance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHaarCoordinateCover
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Quotient
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCornerFactorMaps

section

namespace OddLogChowla

open MeasureTheory Function Set
open scoped commutatorElement

noncomputable section

variable {Y G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Group G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {η : Measure Y} [IsProbabilityMeasure η]

/-- When the base sees the lower cube projections, two root edges in the
next cube meet at just one vertex. Right translations commute with the skew
dynamics, so the second edge follows from transposing the outer two axes. -/
theorem higherCube_root_right_commutator (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G) (d : ℕ)
    (hbase : ∀ j < d+1, ∀ a : UnitObservation (Y × G), ∃ b : UnitObservation Y,
      (cornerProjection (j+1) (D.groupLift (compactHaarProbability G)) a).val =ᵐ[η.prod (compactHaarProbability G)] b.val ∘ Prod.fst)
    (g h : G) :
    let T := D.groupLift (compactHaarProbability G)
    MeasurePreserving (singleCubeRoot T (fiberRight ⁅g,h⁆) (d+2)) (fullCubeCoordinates (d+2) T).cube.measure
      (fullCubeCoordinates (d+2) T).cube.measure := by
  let T := D.groupLift (compactHaarProbability G)
  let V := fullCubeCoordinates d T
  let P := fullCubeCoordinates (d+1) T
  let Q := fullCubeCoordinates (d+2) T
  let R (a : G) := singleCubeRoot T (fiberRight (Y := Y) a) d
  let col (a : G) : Q.cube.Space → Q.cube.Space := Prod.map (Prod.map (R a) id) (Prod.map (R a) id)
  let row (a : G) := Prod.map (Prod.map (R a) (R a)) (id : V.cube.Space × V.cube.Space → _)
  have hc (a : G) : MeasurePreserving (col a) Q.cube.measure Q.cube.measure := by
    let f := fiberRight (Y := Y) a
    have hr := singleCubeRoot_preserves_through T S (d+1) (p := Prod.fst) measurePreserving_fst
      (fun _ _ => rfl) hbase f (measurePreserving_fiberRight a) (fun _ => rfl)
    exact relativeSquare_map_factor P.cube.diagonal P.cube.diagonal _ hr
      (singleCubeRoot_shift T f (fun _ _ => Prod.ext rfl (mul_assoc _ _ _)) (d+1))
  have ht := outerCubeAxes_transpose_preserves T d
  have hr (a : G) : MeasurePreserving (row a) Q.cube.measure Q.cube.measure :=
    ht.comp ((hc a).comp ht)
  have hm (a b : G) (z : V.cube.Space) : R a (R b z) = R (b*a) z := by
    rw [show R a (R b z) = singleCubeRoot T (fiberRight a ∘ fiberRight b) d z from singleCubeRoot_comp T _ _ d z]
    exact congrArg (fun f => singleCubeRoot T f d z) (funext fun x => Prod.ext rfl (mul_assoc _ _ _))
  have hone (z : V.cube.Space) : R 1 z = z := by
    have h₁ : fiberRight (Y := Y) (1:G) = id := funext fun x => Prod.ext rfl (mul_one _)
    change singleCubeRoot T (fiberRight (1:G)) d z = z
    rw [h₁,singleCubeRoot_id]
  have he : singleCubeRoot T (fiberRight ⁅g,h⁆) (d+2) = row h⁻¹ ∘ col g⁻¹ ∘ row h ∘ col g := by
    funext z
    apply Prod.ext
    · apply Prod.ext
      · change R ⁅g,h⁆ z.1.1 = R h⁻¹ (R g⁻¹ (R h (R g z.1.1)))
        simp only [hm,commutatorElement_def,mul_assoc]
      · change z.1.2 = R h⁻¹ (R h z.1.2)
        rw [hm,mul_inv_cancel,hone]
    · apply Prod.ext
      · change z.2.1 = R g⁻¹ (R g z.2.1)
        rw [hm,mul_inv_cancel,hone]
      · rfl
  change MeasurePreserving (singleCubeRoot T (fiberRight ⁅g,h⁆) (d+2)) Q.cube.measure Q.cube.measure
  rw [he]
  exact (hr h⁻¹).comp ((hc g⁻¹).comp ((hr h).comp (hc g)))

/-- The commutator acts trivially on every event of the upper corner field. -/
theorem right_commutator_fixes_higher_corner (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G) (d : ℕ)
    (hbase : ∀ j < d+1, ∀ a : UnitObservation (Y × G), ∃ b : UnitObservation Y,
      (cornerProjection (j+1) (D.groupLift (compactHaarProbability G)) a).val =ᵐ[η.prod (compactHaarProbability G)] b.val ∘ Prod.fst)
    (g h : G) {s : Set (Y × G)}
    (hs : MeasurableSet[cornerFactor (d+2) (D.groupLift (compactHaarProbability G))] s) :
    fiberRight ⁅g,h⁆ ⁻¹' s =ᵐ[η.prod (compactHaarProbability G)] s := by
  let T := D.groupLift (compactHaarProbability G)
  exact (fullCubeCoordinates (d+2) T).fix_recoverable_of_root_map
    (measurePreserving_fiberRight (η := η) ⁅g,h⁆).measurable (higherCube_root_right_commutator S D d hbase g h)
    (singleCubeRoot_origin T _ _) (singleCubeRoot_puncture T _ _) hs

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function TopologicalSpace

noncomputable section

variable {Y G V : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Group G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {η : Measure Y} [IsProbabilityMeasure η] [MeasurableSpace V] [StandardBorelSpace V]

/-- The stabilizer of a measurable observable modulo Haar null sets is
closed. Encode the observable by its graph law; rotating the group
coordinate gives a weakly continuous family of probability measures. -/
theorem isClosed_fiberLeft_stabilizer (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsMulLeftInvariant ξ]
    (f : Y × G → V) (hf : Measurable f) :
    IsClosed {g : G | f ∘ fiberLeft g =ᵐ[η.prod ξ] f} := by
  let := upgradeStandardBorel Y
  let := upgradeStandardBorel V
  let γ := η.prod ξ
  let W := (Y × G) × V
  let F (z : Y × G) : W := (z,f z)
  have hF : Measurable F := measurable_id.prodMk hf
  let ν : ProbabilityMeasure W := ⟨γ.map F,(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance⟩
  let A (g : G) (w : W) : W := (fiberLeft g w.1,w.2)
  have ha : Continuous (fun z : G × W => A z.1 z.2) :=
    ((continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.mul (continuous_snd.comp (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_snd.comp continuous_snd)
  have hag (g : G) : Continuous (A g) := ha.comp (continuous_const.prodMk continuous_id)
  let orbit (g : G) := ν.map (A g)
  have hc : Continuous orbit := by
    have hp : Continuous (fun g : G => (diracProba g).prod ν) :=
      ProbabilityMeasure.continuous_prod.comp (continuous_diracProba.prodMk continuous_const)
    have hh := (ProbabilityMeasure.continuous_map ha).comp hp
    convert hh using 1
    funext g
    apply Subtype.ext
    change ν.toMeasure.map (A g) = ((Measure.dirac g).prod ν.toMeasure).map _
    rw [Measure.dirac_prod,Measure.map_map ha.measurable measurable_prodMk_left]
    rfl
  have hgraph : ∀ᵐ w ∂ν.toMeasure, f w.1 = w.2 :=
    (ae_map_iff hF.aemeasurable (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)).mpr (ae_of_all _ fun _ => rfl)
  have heq : {g : G | f ∘ fiberLeft g =ᵐ[γ] f} = {g | orbit g = ν} := by
    ext g
    have hL : MeasurePreserving (fiberLeft (Y := Y) g) γ γ :=
      (MeasurePreserving.id η).prod (measurePreserving_mul_left ξ g)
    constructor
    · intro h
      change f ∘ fiberLeft g =ᵐ[γ] f at h
      apply Subtype.ext
      change (γ.map F).map (A g) = γ.map F
      rw [Measure.map_map (hag g).measurable hF]
      have hcomm : A g ∘ F =ᵐ[γ] F ∘ fiberLeft g := h.mono fun _ hx => Prod.ext rfl hx.symm
      rw [Measure.map_congr hcomm,←Measure.map_map hF hL.measurable,hL.map_eq]
    · intro h
      change orbit g = ν at h
      have hmap : ν.toMeasure.map (A g) = ν.toMeasure := congrArg ProbabilityMeasure.toMeasure h
      have hg : ∀ᵐ w ∂ν.toMeasure.map (A g), f w.1 = w.2 := by rw [hmap]; exact hgraph
      have h' := (ae_map_iff (hag g).measurable.aemeasurable
        (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)).mp hg
      exact (show MeasurePreserving F γ ν.toMeasure from ⟨hF,rfl⟩).quasiMeasurePreserving.ae h'
  rw [heq]
  exact isClosed_eq hc continuous_const

/-- Triviality extends to the closed derived subgroup, so the acting
compact group on the quadratic factor has abelian Hausdorff quotient. -/
theorem closed_commutator_fixes_corner_three (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G)
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ]
    (hE : Ergodic ((D.groupLift ξ).shift 1) (η.prod ξ)) (hcomp : HasProductSquareComponents S D ξ)
    {g : G} (hg : g ∈ (commutator G).topologicalClosure) {s : Set (Y × G)}
    (hs : MeasurableSet[cornerFactor 3 (D.groupLift ξ)] s) : fiberLeft g ⁻¹' s =ᵐ[η.prod ξ] s := by
  let f := UnitObservation.indicatorOne s (cornerFactor_le 3 _ s hs)
  have hd : (commutator G : Set G) ⊆ {h : G | f.val ∘ fiberLeft h =ᵐ[η.prod ξ] f.val} := by
    intro h hh
    filter_upwards [commutator_fixes_corner_three S D ξ hE hcomp hh hs] with z hz
    change fiberLeft h z ∈ s ↔ z ∈ s at hz
    by_cases hx : z ∈ s <;> simp [f,UnitObservation.indicatorOne,hz,hx]
  have h := closure_minimal hd (isClosed_fiberLeft_stabilizer ξ f.val f.measurable) hg
  filter_upwards [h] with z hz
  change s.indicator (fun _ => (1:ℝ)) (fiberLeft g z) = s.indicator (fun _ => (1:ℝ)) z at hz
  change fiberLeft g z ∈ s ↔ z ∈ s
  by_cases ha : fiberLeft g z ∈ s <;> by_cases hb : z ∈ s <;> simp_all

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {Y G V : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Group G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {η : Measure Y} [IsProbabilityMeasure η] [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]

/-- An observable separately fixed almost everywhere by each member of a
closed normal subgroup has a measurable version on the compact quotient.
Haar averaging makes the representative constant on every coset at once. -/
theorem exists_observable_on_quotient (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G))
    (ξ : Measure G) [IsProbabilityMeasure ξ] (f : Y × G → V) (hf : Measurable f)
    (hfix : ∀ n : N, f ∘ fiberLeft (n : G) =ᵐ[η.prod ξ] f) :
    ∃ b : Y × (G ⧸ N) → V, Measurable b ∧
      f =ᵐ[η.prod ξ] b ∘ Prod.map id (QuotientGroup.mk' N) := by
  classical
  let : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  let : IsClosed (N : Set G) := hN
  let H := compactHaarProbability N
  let e := embeddingReal V
  have he := measurableEmbedding_embeddingReal V
  obtain ⟨r,hr,hleft⟩ := he.exists_measurable_extend
    (measurable_id : Measurable (id : V → V)) (fun _ => inferInstance)
  let A (z : Y × G) := ∫ n : N, e (f (fiberLeft (n : G) z)) ∂H
  have hm : Measurable (fun u : (Y × G) × N => f (fiberLeft (u.2 : G) u.1)) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_subtype_coe.comp measurable_snd).mul (measurable_snd.comp measurable_fst)))
  have hAm : Measurable A := (he.measurable.comp hm).stronglyMeasurable.integral_prod_right'.measurable
  have hswap : ∀ᵐ z ∂η.prod ξ, ∀ᵐ n : N ∂H, f (fiberLeft (n : G) z) = f z := by
    apply (Measure.ae_ae_comm (μ := H) (ν := η.prod ξ) (p := fun n z => f (fiberLeft (n : G) z) = f z)
      (measurableSet_eq_fun (hm.comp measurable_swap) (hf.comp measurable_snd))).mp
    exact ae_of_all _ hfix
  have hAe : A =ᵐ[η.prod ξ] e ∘ f := by
    filter_upwards [hswap] with z hz
    change (∫ n : N, e (f (fiberLeft (n : G) z)) ∂H) = e (f z)
    rw [integral_congr_ae (show (fun n : N => e (f (fiberLeft (n : G) z))) =ᵐ[H]
      fun _ => e (f z) from hz.mono fun _ hn => congrArg e hn)]
    simp
  have hInv (y : Y) (g : G) (n₀ : N) : A (y,(n₀ : G)*g) = A (y,g) := by
    change (∫ n : N, e (f (y,(n : G)*((n₀ : G)*g))) ∂H) = ∫ n : N, e (f (y,(n : G)*g)) ∂H
    simpa only [Subgroup.coe_mul,mul_assoc] using
      integral_mul_right_eq_self (μ := H) (fun n : N => e (f (y,(n : G)*g))) n₀
  let π := QuotientGroup.mk' N
  let p := Prod.map (id : Y → Y) π
  have hp : Measurable p := measurable_id.prodMap QuotientGroup.measurable_coe
  have hsurj : Surjective p := fun (y,a) => by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨(y,g),rfl⟩
  have hconst {z w : Y × G} (h : p z = p w) : A z = A w := by
    obtain ⟨y,g⟩ := z
    obtain ⟨v,k⟩ := w
    obtain rfl : y = v := congrArg Prod.fst h
    have heq : π g = π k := congrArg Prod.snd h
    have hk : k*g⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp (by
      change π (k*g⁻¹) = 1
      rw [map_mul,map_inv,heq,mul_inv_cancel])
    simpa only [inv_mul_cancel_right] using (hInv y g ⟨k*g⁻¹,hk⟩).symm
  let b (w : Y × (G ⧸ N)) := A (Classical.choose (hsurj w))
  have hb : b ∘ p = A := funext fun z => hconst (Classical.choose_spec (hsurj (p z)))
  have hbm : Measurable b := (hp.measurable_comp_iff_of_surjective hsurj).mp (hb ▸ hAm)
  refine ⟨r ∘ b,hr.comp hbm,?_⟩
  filter_upwards [hAe] with z hz
  exact (congrFun hleft (f z)).symm.trans (congrArg r ((congrFun hb z).trans hz).symm)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped commutatorElement

noncomputable section

variable {Y G V : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Group G] [MetricSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {η : Measure Y} [IsProbabilityMeasure η] [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]

/-- Passing through fiber inversion converts right translations to left translations.
Individual right commutators already force a measurable version on the Hausdorff abelianization. -/
theorem exists_observable_of_right_commutators (f : Y × G → V) (hf : Measurable f)
    (hfix : ∀ g h : G, f ∘ fiberRight ⁅g,h⁆ =ᵐ[η.prod (compactHaarProbability G)] f) :
    ∃ b : Y × TopologicalAbelianization G → V, Measurable b ∧
      f =ᵐ[η.prod (compactHaarProbability G)] b ∘ Prod.map id (QuotientGroup.mk' (commutator G).topologicalClosure) := by
  classical
  let H := compactHaarProbability G
  let γ := η.prod H
  let I := Prod.map (id : Y → Y) (Inv.inv : G → G)
  let : IsProbabilityMeasure H.inv := (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr inferInstance
  let : Measure.IsHaarMeasure H.inv := ⟨⟩
  have hinv : MeasurePreserving (Inv.inv : G → G) H H :=
    ⟨measurable_inv,Measure.isHaarMeasure_eq_of_isProbabilityMeasure H.inv H⟩
  have hI : MeasurePreserving I γ γ := (MeasurePreserving.id η).prod hinv
  let v := f ∘ I
  have hv : Measurable v := hf.comp hI.measurable
  have hL (g : G) : MeasurePreserving (fiberLeft (Y := Y) g) γ γ :=
    (MeasurePreserving.id η).prod (measurePreserving_mul_left H g)
  let K : Subgroup G := {
    carrier := {g | v ∘ fiberLeft g =ᵐ[γ] v}
    one_mem' := ae_of_all _ fun z => congrArg v (Prod.ext rfl (one_mul z.2))
    mul_mem' := by
      intro a b ha hb
      change v ∘ fiberLeft a =ᵐ[γ] v at ha
      change v ∘ fiberLeft b =ᵐ[γ] v at hb
      filter_upwards [(hL b).quasiMeasurePreserving.ae ha,hb] with z h₁ h₂
      change v (z.1,(a*b)*z.2) = v z
      change v (z.1,a*(b*z.2)) = v (fiberLeft b z) at h₁
      rw [mul_assoc]
      exact h₁.trans h₂
    inv_mem' := by
      intro a ha
      change v ∘ fiberLeft a =ᵐ[γ] v at ha
      filter_upwards [(hL a⁻¹).quasiMeasurePreserving.ae ha] with z hz
      change v (z.1,a*(a⁻¹*z.2)) = v (z.1,a⁻¹*z.2) at hz
      change v (z.1,a⁻¹*z.2) = v z
      simpa only [mul_inv_cancel_left] using hz.symm }
  have hK : commutator G ≤ K := by
    apply Subgroup.commutator_le.mpr
    intro g _ h _
    filter_upwards [hI.quasiMeasurePreserving.ae (hfix h g)] with z hz
    change f (z.1,(⁅g,h⁆*z.2)⁻¹) = f (z.1,z.2⁻¹)
    change f (z.1,z.2⁻¹*⁅h,g⁆) = f (z.1,z.2⁻¹) at hz
    rwa [mul_inv_rev,commutatorElement_inv]
  have hclosed : IsClosed (K : Set G) := isClosed_fiberLeft_stabilizer H v hv
  have hN : (commutator G).topologicalClosure ≤ K := Subgroup.topologicalClosure_minimal _ hK hclosed
  let N := (commutator G).topologicalClosure
  let : IsClosed (N : Set G) := Subgroup.isClosed_topologicalClosure _
  let π := QuotientGroup.mk' N
  obtain ⟨b,hb,he⟩ := exists_observable_on_quotient N (Subgroup.isClosed_topologicalClosure _) H v hv (fun n => hN n.property)
  let J := Prod.map (id : Y → Y) (Inv.inv : TopologicalAbelianization G → _)
  refine ⟨b ∘ J,hb.comp (measurable_id.prodMap measurable_inv),?_⟩
  filter_upwards [hI.quasiMeasurePreserving.ae he] with z hz
  change f (z.1,(z.2⁻¹)⁻¹) = b (z.1,π (z.2⁻¹)) at hz
  change f z = b (z.1,(π z.2)⁻¹)
  simpa only [inv_inv,map_inv] using hz

/-- Every actual upper-field observation in a model over its own lower factor
descends through the abelianization, simultaneously retaining all other coordinates. -/
theorem higher_corner_observable_on_abelianization (S : StationaryIntAction Y η) (D : StrictFactorCocycle S mY G) (d : ℕ)
    (hbase : ∀ j < d+1, ∀ a : UnitObservation (Y × G), ∃ b : UnitObservation Y,
      (cornerProjection (j+1) (D.groupLift (compactHaarProbability G)) a).val =ᵐ[η.prod (compactHaarProbability G)] b.val ∘ Prod.fst)
    (f : Y × G → V) (hf : Measurable[cornerFactor (d+2) (D.groupLift (compactHaarProbability G))] f) :
    ∃ b : Y × TopologicalAbelianization G → V, Measurable b ∧
      f =ᵐ[η.prod (compactHaarProbability G)] b ∘ Prod.map id (QuotientGroup.mk' (commutator G).topologicalClosure) := by
  apply exists_observable_of_right_commutators f (hf.mono (cornerFactor_le _ _) le_rfl)
  intro g h
  let e := embeddingReal V
  have he := measurableEmbedding_embeddingReal V
  let u := e ∘ f
  have hu : Measurable[cornerFactor (d+2) (D.groupLift (compactHaarProbability G))] u := he.measurable.comp hf
  have hq (q : ℚ) := right_commutator_fixes_higher_corner S D d hbase g h (hu (measurableSet_Iio (a := (q:ℝ))))
  filter_upwards [ae_all_iff.mpr hq] with z hz
  apply he.injective
  change u (fiberRight ⁅g,h⁆ z) = u z
  rcases lt_trichotomy (u (fiberRight ⁅g,h⁆ z)) (u z) with hlt|heq|hgt
  · obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hlt
    exact (not_lt_of_ge h₂.le ((hz q).mp h₁)).elim
  · exact heq
  · obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hgt
    exact (not_lt_of_ge h₂.le ((hz q).mpr h₁)).elim

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {Y X W G : Type*} [mY : MeasurableSpace Y] {η : Measure Y}
  [Group G] [MeasurableSpace G]

/-- Apply a measurable group homomorphism to the actual signed cocycle. -/
def StrictFactorCocycle.mapHom {A : Type*} [Group A] [MeasurableSpace A]
    {S : StationaryIntAction Y η} (D : StrictFactorCocycle S mY G)
    (φ : G →* A) (hφ : Measurable φ) : StrictFactorCocycle S mY A where
  val k y := φ (D.val k y)
  measurable k := hφ.comp (D.measurable k)
  add k l y := by rw [D.add,map_mul]

variable [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- The quotient projection pushes normalized Haar to normalized Haar. -/
theorem quotient_preserves_haar (N : Subgroup G) [N.Normal] [IsClosed (N : Set G)]
    (ξ : Measure G) [IsProbabilityMeasure ξ] [Measure.IsHaarMeasure ξ] :
    MeasurePreserving (QuotientGroup.mk' N) ξ (compactHaarProbability (G ⧸ N)) := by
  let π := QuotientGroup.mk' N
  have hm : Measurable π := QuotientGroup.measurable_coe
  let : (ξ.map π).IsHaarMeasure := Measure.isHaarMeasure_map_of_isFiniteMeasure
    ξ π QuotientGroup.continuous_mk QuotientGroup.mk_surjective
  let : IsProbabilityMeasure (ξ.map π) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  exact ⟨hm,Measure.isHaarMeasure_eq_of_isProbabilityMeasure (ξ.map π) _⟩

/-- Measure preservation and all-time equivariance descend from a common
extension, provided the two observations agree there almost everywhere. -/
theorem descend_factor_through [mX : MeasurableSpace X] [mW : MeasurableSpace W] [MeasurableEq W]
    {μ : Measure X} {ζ : Measure W} (E : StationaryIntAction X μ)
    (Q : StationaryIntAction Y η) (R : StationaryIntAction W ζ)
    {q : X → Y} (hq : MeasurePreserving q μ η)
    (htq : ∀ k, q ∘ E.shift k =ᵐ[μ] Q.shift k ∘ q)
    {p : X → W} (hp : MeasurePreserving p μ ζ)
    (htp : ∀ k, p ∘ E.shift k =ᵐ[μ] R.shift k ∘ p)
    {b : Y → W} (hb : Measurable b) (he : p =ᵐ[μ] b ∘ q) :
    MeasurePreserving b η ζ ∧ ∀ k, b ∘ Q.shift k =ᵐ[η] R.shift k ∘ b := by
  constructor
  · refine ⟨hb,?_⟩
    rw [←hq.map_eq,Measure.map_map hb hq.measurable,←Measure.map_congr he,hp.map_eq]
  · intro k
    rw (occs := .pos [1]) [←hq.map_eq]
    apply (ae_map_iff hq.measurable.aemeasurable
      (measurableSet_eq_fun (hb.comp (Q.preserves k).measurable) ((R.preserves k).measurable.comp hb))).mpr
    filter_upwards [htq k,htp k,(E.preserves k).quasiMeasurePreserving.ae he,he] with x hq' hp' h₁ h₂
    exact (congrArg b hq'.symm).trans (h₁.symm.trans (hp'.trans (congrArg (R.shift k) h₂)))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

/-- Check equality of two measurable observations on any measure-preserving cover. -/
theorem ae_eq_of_comp_cover {X Y V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace V] [MeasurableEq V] {μ : Measure X} {η : Measure Y}
    {q : X → Y} (hq : MeasurePreserving q μ η) {f g : Y → V} (hf : Measurable f) (hg : Measurable g)
    (he : f ∘ q =ᵐ[μ] g ∘ q) : f =ᵐ[η] g := by
  rw [←hq.map_eq]
  exact (ae_map_iff hq.measurable.aemeasurable (measurableSet_eq_fun hf hg)).mpr he

variable {Y W A : Type*} [mY : MeasurableSpace Y] [mW : MeasurableSpace W]
  [StandardBorelSpace Y] [StandardBorelSpace W] [CommGroup A] [MetricSpace A] [IsTopologicalGroup A]
  [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} [IsProbabilityMeasure ζ]

/-- An intermediate factor of an ergodic compact abelian extension is
itself a compact abelian extension of the original base. Its group is
the quotient by a single closed subgroup, and its cocycle is the actual
projection of the old one. The isomorphism remembers the given base map. -/
theorem abelian_intermediate_is_quotient (S : StationaryIntAction Y η) (R : StationaryIntAction W ζ)
    (C : StrictFactorCocycle S mY A)
    (hE : Ergodic ((C.groupLift (compactHaarProbability A)).shift 1) (η.prod (compactHaarProbability A)))
    {ω : Y × A → W} (hω : MeasurePreserving ω (η.prod (compactHaarProbability A)) ζ)
    (htω : ∀ k, ω ∘ (C.groupLift (compactHaarProbability A)).shift k =ᵐ[η.prod (compactHaarProbability A)] R.shift k ∘ ω)
    {p : W → Y} (hp : Measurable p) (htp : ∀ k, p ∘ R.shift k =ᵐ[ζ] S.shift k ∘ p)
    (hbase : p ∘ ω =ᵐ[η.prod (compactHaarProbability A)] Prod.fst) :
    ∃ (K : Subgroup A) (hK : IsClosed (K : Set A)),
      letI : IsClosed (K : Set A) := hK
      let π := QuotientGroup.mk' K
      let ξ := compactHaarProbability (A ⧸ K)
      let Q := (C.mapHom π QuotientGroup.measurable_coe).groupLift ξ
      ∃ (v : W → A ⧸ K) (b : Y × (A ⧸ K) → W),
        let u (w : W) := (p w,v w)
        MeasurePreserving u ζ (η.prod ξ) ∧ MeasurePreserving b (η.prod ξ) ζ ∧
        u ∘ b =ᵐ[η.prod ξ] id ∧ b ∘ u =ᵐ[ζ] id ∧
        (∀ k, b ∘ Q.shift k =ᵐ[η.prod ξ] R.shift k ∘ b) ∧
        (∀ k, u ∘ R.shift k =ᵐ[ζ] Q.shift k ∘ u) ∧
        u ∘ ω =ᵐ[η.prod (compactHaarProbability A)] Prod.map id π := by
  let := upgradeStandardBorel Y
  let H := compactHaarProbability A
  let γ := η.prod H
  let E := C.groupLift H
  obtain ⟨K,hK,_,a,t,_,ha,hq,_,_,_,hωq,_,_⟩ := intermediate_haar_coset_model S R C hE hω htω hp htp hbase
  let : IsClosed (K : Set A) := hK
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let H₀ := closedSubgroupHaar K hK
  let τ := ζ.prod H₀
  let π := QuotientGroup.mk' K
  let ξ := compactHaarProbability (A ⧸ K)
  let Q := (C.mapHom π QuotientGroup.measurable_coe).groupLift ξ
  let q (z : W × K) := (p z.1,a z.1 * (z.2 : A) * t)
  let P := Prod.map (id : Y → Y) π
  have hP : MeasurePreserving P γ (η.prod ξ) := (MeasurePreserving.id η).prod (quotient_preserves_haar K H)
  let v (w : W) := π (a w*t)
  let u (w : W) := (p w,v w)
  have hu : Measurable u := hp.prodMk (QuotientGroup.measurable_coe.comp (ha.mul measurable_const))
  have hPq (z : W × K) : P (q z) = u z.1 := by
    refine Prod.ext rfl ?_
    have hk : π (z.2 : A) = 1 := (QuotientGroup.eq_one_iff _).mpr z.2.property
    change π (a z.1 * (z.2 : A) * t) = π (a z.1 * t)
    rw [map_mul,map_mul,hk,mul_one,map_mul]
  have huω : u ∘ ω =ᵐ[γ] P := ae_eq_of_comp_cover hq (hu.comp hω.measurable) hP.measurable
    (hωq.mono fun z hz => (congrArg u hz).trans (hPq z).symm)
  have hfix (n : K) : ω ∘ fiberLeft (n : A) =ᵐ[γ] ω := by
    have ht : MeasurePreserving (fiberLeft (Y := W) n) τ τ := (MeasurePreserving.id ζ).prod (measurePreserving_mul_left H₀ n)
    have hl : MeasurePreserving (fiberLeft (Y := Y) (n : A)) γ γ := (MeasurePreserving.id η).prod (measurePreserving_mul_left H (n : A))
    apply ae_eq_of_comp_cover hq (hω.measurable.comp hl.measurable) hω.measurable
    filter_upwards [ht.quasiMeasurePreserving.ae hωq,hωq] with z h₁ h₂
    have hcomm : fiberLeft (n : A) (q z) = q (fiberLeft n z) := by
      refine Prod.ext rfl ?_
      change (n : A) * (a z.1 * (z.2 : A) * t) = a z.1 * (↑(n*z.2 : K) : A) * t
      rw [Subgroup.coe_mul]
      ac_rfl
    exact (congrArg ω hcomm).trans (h₁.trans h₂.symm)
  let : Nonempty W := nonempty_of_isProbabilityMeasure ζ
  obtain ⟨b,hb,hbP⟩ := exists_observable_on_quotient K hK H ω hω.measurable hfix
  have hPt (k : ℤ) : P ∘ E.shift k =ᵐ[γ] Q.shift k ∘ P := ae_of_all _ fun z => Prod.ext rfl (map_mul π _ _)
  obtain ⟨hbmp,hbt⟩ := descend_factor_through E Q R hP hPt hω htω hb hbP
  have hub : u ∘ b =ᵐ[η.prod ξ] id := ae_eq_of_comp_cover hP (hu.comp hb) measurable_id
    ((hbP.symm.fun_comp u).trans huω)
  exact ⟨K,hK,v,b,measurePreserving_ae_inverse hbmp hu hub,hbmp,hub,
    ae_right_inverse_of_ae_left hbmp hu hub,hbt,
    fun k => inverse_ae_intertwines hbmp hu hub (Q.preserves k) (R.preserves k).measurable (hbt k),huω⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {X Y : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  [mY : MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : Measure Y} [IsProbabilityMeasure ν]

/-- Ambient measurable representatives of corner-measurable observables
remain measurable in the recoverable field. -/
theorem measurable_cornerFactor_of_ae {V : Type*} [MeasurableSpace V]
    (T : StationaryIntAction X μ) (d : ℕ) {f g : X → V} (hf : Measurable f)
    (hg : Measurable[cornerFactor d T] g) (he : f =ᵐ[μ] g) : Measurable[cornerFactor d T] f :=
  fun s hs => measurableSet_cornerFactor_of_ae T d (hf hs) (hg hs) (he.preimage s)

/-- An almost-sure factor of order at most d descends through the actual
coded d-th factor of its source, with its given law and dynamics. -/
theorem factor_through_coded_corner (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν)
    (d : ℕ) {q : X → Y} (hq : MeasurePreserving q μ ν)
    (ht : ∀ k, q ∘ T.shift k =ᵐ[μ] S.shift k ∘ q) (hS : cornerFactor d S = mY) :
    let p := T.factorCode (cornerFactor d T)
    let R := T.codedBase (cornerFactor_le d T) (cornerFactor_invariant d T)
    ∃ b : LawSignal → Y, MeasurePreserving b (μ.map p) ν ∧
      (∀ k, b ∘ R.shift k =ᵐ[μ.map p] S.shift k ∘ b) ∧ q =ᵐ[μ] b ∘ p := by
  let p := T.factorCode (cornerFactor d T)
  let R := T.codedBase (cornerFactor_le d T) (cornerFactor_invariant d T)
  let : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  have hm := measurable_cornerFactor_map_ae (T := T) (S := S) hq ht d
  rw [hS] at hm
  obtain ⟨b,hb,he⟩ := T.exists_factorCode_version (cornerFactor_le d T) hm
  have hp : MeasurePreserving p μ (μ.map p) :=
    ⟨(T.measurable_factorCode (cornerFactor_invariant d T)).mono (cornerFactor_le d T) le_rfl,rfl⟩
  obtain ⟨hb',ht'⟩ := descend_factor_through T R S hp (fun k => ae_of_all _ fun x => T.factorCode_shift k x) hq ht hb he
  exact ⟨b,hb',ht',he⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Function Filter

noncomputable section

universe u

/-- A compact abelian Haar extension over the indicated lower factor which
is itself of the upper order and maps to the observed system at every time. -/
structure AbelianCornerCover (d : ℕ) {Y W : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
    {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} (S : StationaryIntAction Y η) (R : StationaryIntAction W ζ) where
  Fiber : Type u
  [commFiber : CommGroup Fiber]
  [metricFiber : MetricSpace Fiber]
  [topologicalGroupFiber : IsTopologicalGroup Fiber]
  [compactFiber : CompactSpace Fiber]
  [measurableFiber : MeasurableSpace Fiber]
  [borelFiber : BorelSpace Fiber]
  cocycle : StrictFactorCocycle S mY Fiber
  base_order : cornerFactor (d+1) S = mY
  order : cornerFactor (d+2) (cocycle.groupLift (compactHaarProbability Fiber)) = (inferInstance : MeasurableSpace (Y × Fiber))
  lower_projects : ∀ j < d+1, ∀ a : UnitObservation (Y × Fiber), ∃ b : UnitObservation Y,
    (cornerProjection (j+1) (cocycle.groupLift (compactHaarProbability Fiber)) a).val =ᵐ[η.prod (compactHaarProbability Fiber)] b.val ∘ Prod.fst
  ergodic : Ergodic ((cocycle.groupLift (compactHaarProbability Fiber)).shift 1) (η.prod (compactHaarProbability Fiber))
  observe : Y × Fiber → W
  projects : MeasurePreserving observe (η.prod (compactHaarProbability Fiber)) ζ
  time : ∀ k, observe ∘ (cocycle.groupLift (compactHaarProbability Fiber)).shift k =ᵐ[η.prod (compactHaarProbability Fiber)] R.shift k ∘ observe

instance AbelianCornerCover.commFiberInstance.{proofLevel2, proofLevel3} :
    {d : ℕ} → {Y : Type proofLevel2} → {W : Type proofLevel3} → [_mY : MeasurableSpace Y] → [_inst : StandardBorelSpace Y] → [_inst_1 : MeasurableSpace W] → {η : MeasureTheory.Measure Y} → [_inst_2 : MeasureTheory.IsProbabilityMeasure η] → {ζ : MeasureTheory.Measure W} → {S : StationaryIntAction Y η} → {R : StationaryIntAction W ζ} → (self : AbelianCornerCover d S R) → CommGroup self.Fiber := @AbelianCornerCover.commFiber
instance AbelianCornerCover.metricFiberInstance.{proofLevel2, proofLevel3} :
    {d : ℕ} → {Y : Type proofLevel2} → {W : Type proofLevel3} → [_mY : MeasurableSpace Y] → [_inst : StandardBorelSpace Y] → [_inst_1 : MeasurableSpace W] → {η : MeasureTheory.Measure Y} → [_inst_2 : MeasureTheory.IsProbabilityMeasure η] → {ζ : MeasureTheory.Measure W} → {S : StationaryIntAction Y η} → {R : StationaryIntAction W ζ} → (self : AbelianCornerCover d S R) → MetricSpace self.Fiber := @AbelianCornerCover.metricFiber
instance AbelianCornerCover.topologicalGroupFiberInstance.{proofLevel2, proofLevel3} :
    ∀ {d : ℕ} {Y : Type proofLevel2} {W : Type proofLevel3} [_mY : MeasurableSpace Y] [_inst : StandardBorelSpace Y] [_inst_1 : MeasurableSpace W] {η : MeasureTheory.Measure Y} [_inst_2 : MeasureTheory.IsProbabilityMeasure η] {ζ : MeasureTheory.Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ} (self : AbelianCornerCover d S R), IsTopologicalGroup self.Fiber := @AbelianCornerCover.topologicalGroupFiber
instance AbelianCornerCover.compactFiberInstance.{proofLevel2, proofLevel3} :
    ∀ {d : ℕ} {Y : Type proofLevel2} {W : Type proofLevel3} [_mY : MeasurableSpace Y] [_inst : StandardBorelSpace Y] [_inst_1 : MeasurableSpace W] {η : MeasureTheory.Measure Y} [_inst_2 : MeasureTheory.IsProbabilityMeasure η] {ζ : MeasureTheory.Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ} (self : AbelianCornerCover d S R), CompactSpace self.Fiber := @AbelianCornerCover.compactFiber
instance AbelianCornerCover.measurableFiberInstance.{proofLevel2, proofLevel3} :
    {d : ℕ} → {Y : Type proofLevel2} → {W : Type proofLevel3} → [_mY : MeasurableSpace Y] → [_inst : StandardBorelSpace Y] → [_inst_1 : MeasurableSpace W] → {η : MeasureTheory.Measure Y} → [_inst_2 : MeasureTheory.IsProbabilityMeasure η] → {ζ : MeasureTheory.Measure W} → {S : StationaryIntAction Y η} → {R : StationaryIntAction W ζ} → (self : AbelianCornerCover d S R) → MeasurableSpace self.Fiber := @AbelianCornerCover.measurableFiber
instance AbelianCornerCover.borelFiberInstance.{proofLevel2, proofLevel3} :
    ∀ {d : ℕ} {Y : Type proofLevel2} {W : Type proofLevel3} [_mY : MeasurableSpace Y] [_inst : StandardBorelSpace Y] [_inst_1 : MeasurableSpace W] {η : MeasureTheory.Measure Y} [_inst_2 : MeasureTheory.IsProbabilityMeasure η] {ζ : MeasureTheory.Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ} (self : AbelianCornerCover d S R), BorelSpace self.Fiber := @AbelianCornerCover.borelFiber

variable {Y W : Type*} {G : Type u} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [mW : MeasurableSpace W]
  [StandardBorelSpace W] [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} [IsProbabilityMeasure ζ]

/-- A pure observed factor of a group model over its own lower field admits
a pure abelian extension of that same base. All lower projections are retained. -/
theorem rebased_abelian_corner_cover (d : ℕ) (S : StationaryIntAction Y η) (R : StationaryIntAction W ζ)
    (D : StrictFactorCocycle S mY G)
    (hE : Ergodic ((D.groupLift (compactHaarProbability G)).shift 1) (η.prod (compactHaarProbability G)))
    (hbase : ∀ j < d+1, ∀ a : UnitObservation (Y × G), ∃ b : UnitObservation Y,
      (cornerProjection (j+1) (D.groupLift (compactHaarProbability G)) a).val =ᵐ[η.prod (compactHaarProbability G)] b.val ∘ Prod.fst)
    (hY : cornerFactor (d+1) S = mY) (hW : cornerFactor (d+2) R = mW)
    {f : Y × G → W} (hf : MeasurePreserving f (η.prod (compactHaarProbability G)) ζ)
    (htf : ∀ k, f ∘ (D.groupLift (compactHaarProbability G)).shift k =ᵐ[η.prod (compactHaarProbability G)] R.shift k ∘ f) :
    Nonempty (AbelianCornerCover.{u} d S R) := by
  let ξ := compactHaarProbability G
  let E := D.groupLift ξ
  let γ := η.prod ξ
  let p := E.factorCode (cornerFactor (d+2) E)
  let F := E.codedBase (cornerFactor_le (d+2) E) (cornerFactor_invariant (d+2) E)
  have hpm : MeasurePreserving p γ (γ.map p) :=
    ⟨(E.measurable_factorCode (cornerFactor_invariant _ E)).mono (cornerFactor_le _ E) le_rfl,rfl⟩
  let : IsProbabilityMeasure (γ.map p) := (Measure.isProbabilityMeasure_map_iff hpm.measurable.aemeasurable).mpr inferInstance
  have hpt (k : ℤ) : p ∘ E.shift k =ᵐ[γ] F.shift k ∘ p := ae_of_all _ (E.factorCode_shift k)
  let N := (commutator G).topologicalClosure
  let : IsClosed (N : Set G) := Subgroup.isClosed_topologicalClosure _
  let : MetricSpace (TopologicalAbelianization G) := TopologicalSpace.metrizableSpaceMetric _
  let π := QuotientGroup.mk' N
  let H := compactHaarProbability (TopologicalAbelianization G)
  let C := D.mapHom π QuotientGroup.measurable_coe
  let Q := C.groupLift H
  let P := Prod.map (id : Y → Y) π
  have hP : MeasurePreserving P γ (η.prod H) := (MeasurePreserving.id η).prod (quotient_preserves_haar N ξ)
  have hPt (k : ℤ) : P ∘ E.shift k =ᵐ[γ] Q.shift k ∘ P := ae_of_all _ fun _ => Prod.ext rfl (map_mul π _ _)
  obtain ⟨b,hb,hbp⟩ := higher_corner_observable_on_abelianization S D d hbase p (E.measurable_factorCode (cornerFactor_invariant _ E))
  obtain ⟨hb',hbt⟩ := descend_factor_through E Q F hP hPt hpm hpt hb hbp
  let : Nonempty Y := nonempty_of_isProbabilityMeasure η
  have hfst : MeasurePreserving Prod.fst γ η := measurePreserving_fst
  have hfs : @Measurable (Y × G) Y (cornerFactor (d+2) E) mY Prod.fst := by
    have hm := measurable_cornerFactor_map (T := E) (S := S) hfst (fun _ _ => rfl) (d+1)
    rw [hY] at hm
    exact hm.mono (cornerFactor_le_succ (d+1) E) le_rfl
  obtain ⟨a,ha,hap⟩ := E.exists_factorCode_version (cornerFactor_le (d+2) E) hfs
  obtain ⟨_,hat⟩ := descend_factor_through E F S hpm hpt hfst (fun _ => ae_of_all _ fun _ => rfl) ha hap
  have hab : a ∘ b =ᵐ[η.prod H] Prod.fst := ae_eq_of_comp_cover hP (ha.comp hb) measurable_fst
    ((hbp.symm.fun_comp a).trans hap.symm)
  have hQ := ergodic_ae_factor hP hE (Q.preserves 1).measurable (hPt 1)
  obtain ⟨K,hK,v,b',hu,hb'',_,_,hbt',hut,_⟩ := abelian_intermediate_is_quotient S F C hQ hb' hbt ha hat hab
  let : IsClosed (K : Set (TopologicalAbelianization G)) := hK
  let A := (TopologicalAbelianization G) ⧸ K
  let : MetricSpace A := TopologicalSpace.metrizableSpaceMetric _
  let π' := QuotientGroup.mk' K
  let C' := C.mapHom π' QuotientGroup.measurable_coe
  let Q' := C'.groupLift (compactHaarProbability A)
  have hF : Ergodic (F.shift 1) (γ.map p) := ergodic_ae_factor hpm hE (F.preserves 1).measurable (hpt 1)
  have hord : cornerFactor (d+2) Q' = (inferInstance : MeasurableSpace (Y × A)) := by
    apply cornerFactor_eq_of_measurable_ae_factor F Q' (d+1) hu hut
    rw [coded_cornerFactor_eq E (d+1)]
    exact hu.measurable
  obtain ⟨w,hw,hwt,_⟩ := factor_through_coded_corner E R (d+2) hf htf hW
  let m := Prod.map (id : Y → Y) (π'.comp π)
  have hm : MeasurePreserving m γ (η.prod (compactHaarProbability A)) :=
    ((MeasurePreserving.id η).prod (quotient_preserves_haar K H)).comp hP
  refine ⟨{ Fiber := A, cocycle := C', base_order := hY, order := hord, lower_projects := ?_,
            ergodic := ergodic_ae_factor hu hF (Q'.preserves 1).measurable (hut 1),
            observe := w ∘ b', projects := hw.comp hb'', time := fun k =>
              ((hbt' k).fun_comp w).trans (hb''.quasiMeasurePreserving.ae (hwt k)) }⟩
  intro j hj U
  let L := cornerProjection (j+1) Q' U
  let M := L.pullback m hm.measurable
  have hL : Measurable[cornerFactor (j+1) Q'] L.val := U.measurable.stronglyMeasurable.integral_condExpKernel.measurable
  have hM : Measurable[cornerFactor (j+1) E] M.val := hL.comp (measurable_cornerFactor_map (T := E) (S := Q') hm
    (fun _ _ => Prod.ext rfl (map_mul (π'.comp π) _ _)) _)
  have he : M.val =ᵐ[γ] (cornerProjection (j+1) E M).val :=
    (condExp_of_aestronglyMeasurable' (cornerFactor_le _ E) hM.stronglyMeasurable.aestronglyMeasurable M.integrable).symm.trans
      (condExp_ae_eq_integral_condExpKernel (cornerFactor_le _ E) M.integrable)
  obtain ⟨b₀,h₀⟩ := hbase j hj M
  exact ⟨b₀,ae_eq_of_comp_cover hm L.measurable (b₀.measurable.comp measurable_fst) (he.trans h₀)⟩

end

end OddLogChowla

end
