import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofFiniteCharacterQuotient
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHigherVerticalDifferences
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHaarCoordinateCover
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCornerFactorMaps
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofJointL2Representative
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRotationLiftGroup
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantFiberPhaseDescent
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactOrbitTopology

section

namespace OddLogChowla

open Function

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] {F J : Finset (ContinuousMonoidHom G Circle)}

/-- Restriction of coordinates in a common finite character factor. -/
def finiteCharacterRestriction (h : F ⊆ J) : FiniteCharacterImage J →* FiniteCharacterImage F where
  toFun x := ⟨fun χ => x.val ⟨χ.val,h χ.property⟩,by
    obtain ⟨g,hg⟩ := x.property
    exact ⟨g,funext fun χ => congrFun hg ⟨χ.val,h χ.property⟩⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem finiteCharacterRestriction_continuous (h : F ⊆ J) : Continuous (finiteCharacterRestriction h) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun χ => (continuous_apply (⟨χ.val,h χ.property⟩ : J)).comp continuous_subtype_val

theorem finiteCharacterRestriction_projection (h : F ⊆ J) (x : G) :
    finiteCharacterRestriction h (finiteCharacterProjection J x) = finiteCharacterProjection F x := rfl

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- A single sequence of continuous characters determines the complete
group element, including for finite groups and the trivial group. -/
theorem exists_character_sequence :
    ∃ χ : ℕ → ContinuousMonoidHom G Circle, Injective (fun x : G => fun n => χ n x) := by
  classical
  obtain ⟨D,hD,hsep⟩ := countable_separating_characters (G := G)
  obtain ⟨χ,hχ⟩ := (hD.insert 1).exists_eq_range (insert_nonempty _ _)
  refine ⟨χ,fun x y h => div_eq_one.mp (hsep (x/y) ?_)⟩
  intro v hv
  obtain ⟨n,rfl⟩ := hχ ▸ (mem_insert_of_mem 1 hv : v ∈ insert 1 D)
  exact (map_div _ _ _).trans (div_eq_one.mpr (congrFun h n))

variable [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] in
/-- Measurability of all coordinates in one separating character sequence
suffices for measurability of the group-valued observable itself. -/
theorem measurable_of_character_sequence {X : Type*} [mX : MeasurableSpace X]
    (χ : ℕ → ContinuousMonoidHom G Circle) (hχ : Injective (fun x : G => fun n => χ n x))
    (v : X → G) (hv : ∀ n, Measurable (fun x => χ n (v x))) : Measurable v := by
  let e (g : G) := fun n => χ n g
  have he : MeasurableEmbedding e := (Measurable.of_eval (fun n => (χ n).continuous.measurable)).measurableEmbedding hχ
  obtain ⟨r,hr,hre⟩ := he.exists_measurable_extend (measurable_id : Measurable (id : G → G)) (fun _ => inferInstance)
  have h := hr.comp (Measurable.of_eval hv)
  have eq : (fun x => r (e (v x))) = v := funext fun x => congrFun hre (v x)
  exact eq ▸ h

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory MeasurableSpace Function Set Filter

noncomputable section

/-- A rotation factor is a closed subgroup of a finite torus. Above the
rotation, every canonical structure group is a full finite-dimensional torus. -/
inductive FiniteToralTower : ℕ → BorelStationarySystem → Prop where
  | rotation {G : Type} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
      (F : Finset (ContinuousMonoidHom G Circle)) (t : FiniteCharacterImage F) :
      FiniteToralTower 1 (.ofAction (haarRotation t))
  | extend {d : ℕ} {B R : BorelStationarySystem} (hB : FiniteToralTower d B)
      (A : AbelianCornerCover.{0} d B.action R.action) (n : ℕ) (e : A.Fiber ≃* (Fin n → Circle))
      (he : Continuous e) (he' : Continuous e.symm) :
      FiniteToralTower (d+1) (.ofAction (A.cocycle.groupLift (compactHaarProbability A.Fiber)))

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} {T : StationaryIntAction X μ}

/-- One actual finite-dimensional toral factor with its signed-time map. -/
structure FiniteToralFactor (d : ℕ) (T : StationaryIntAction X μ) where
  model : BorelStationarySystem
  toral : FiniteToralTower d model
  observe : X → model.Space
  projects : MeasurePreserving observe μ model.law
  time : ∀ n, observe ∘ T.shift n =ᵐ[μ] model.action.shift n ∘ observe

abbrev FiniteToralFactor.field {d : ℕ} (P : FiniteToralFactor d T) : MeasurableSpace X :=
  completedFactorField μ P.observe

/-- A growing sequence of actual toral factors whose completed fields
generate the entire ambient Borel field. -/
structure ToralFactorApproximation (d : ℕ) (T : StationaryIntAction X μ) where
  stage : ℕ → FiniteToralFactor d T
  increasing : Monotone (fun i => (stage i).field)
  generates : (⨆ i, (stage i).field) = mX

def ToralFactorApproximation.filtration {d : ℕ} (P : ToralFactorApproximation d T) : Filtration ℕ mX :=
  ⟨fun i => (P.stage i).field,P.increasing,fun _ => inf_le_left⟩

theorem ToralFactorApproximation.invariant {d : ℕ} (P : ToralFactorApproximation d T) (i : ℕ) (n : ℤ) :
    @Measurable X X (P.filtration i) (P.filtration i) (T.shift n) :=
  completedFactor_invariant (T.preserves n) ((P.stage i).model.action.preserves n).measurable ((P.stage i).time n)

theorem ToralFactorApproximation.generates_phases {d : ℕ} (P : ToralFactorApproximation d T)
    (f : X → Circle) (hf : Measurable f) : AEStronglyMeasurable[⨆ n, P.filtration n] (fun x => (f x:ℂ)) μ := by
  change AEStronglyMeasurable[⨆ n, (P.stage n).field] _ _
  rw [P.generates]
  exact (measurable_subtype_coe.comp hf).aestronglyMeasurable

/-- Every compact metrizable abelian rotation is generated by an
increasing sequence of its finite-character Lie rotation factors. -/
theorem rotation_toral_approximation {G : Type} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [mG : MeasurableSpace G] [BorelSpace G] (t : G) :
    Nonempty (ToralFactorApproximation 1 (haarRotation t)) := by
  classical
  obtain ⟨χ,hχ⟩ := exists_character_sequence (G := G)
  let F (n : ℕ) := (Finset.range (n+1)).image χ
  have hF {n l : ℕ} (h : n ≤ l) : F n ⊆ F l := Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right h 1))
  let stage (n : ℕ) : FiniteToralFactor 1 (haarRotation t) := {
    model := .ofAction (haarRotation (finiteCharacterProjection (F n) t))
    toral := .rotation (F n) _
    observe := finiteCharacterProjection (F n)
    projects := finiteCharacterProjection_haar _
    time k := ae_of_all _ fun x => by
      change finiteCharacterProjection (F n) (t^k*x) = (finiteCharacterProjection (F n) t)^k*finiteCharacterProjection (F n) x
      rw [map_mul,map_zpow] }
  refine ⟨⟨stage,fun _ _ h => completedFactor_mono (finiteCharacterRestriction (hF h)) (finiteCharacterRestriction_continuous (hF h)).measurable .rfl,?_⟩⟩
  let L := ⨆ n, (stage n).field
  let : MeasurableSpace G := mG
  have hm (n : ℕ) : Measurable[L] (χ n) := by
    let i : F n := ⟨χ n,Finset.mem_image.mpr ⟨n,Finset.mem_range_succ_iff.mpr le_rfl,rfl⟩⟩
    have hh := (completedFactor_observation (μ := compactHaarProbability G) _ (finiteCharacterProjection_continuous (F n)).measurable).mono
      (show (stage n).field ≤ L from le_iSup (fun j => (stage j).field) n) le_rfl
    exact (measurable_pi_apply i).comp (measurable_subtype_coe.comp hh)
  have hid : @Measurable G G L mG id := @measurable_of_character_sequence G _ _ _ mG _ G L χ hχ id hm
  exact le_antisymm (iSup_le fun _ => inf_le_left) hid

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Function

noncomputable section

variable {X W G : Type*} [MeasurableSpace X] [mW : MeasurableSpace W] [StandardBorelSpace W]
  [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure X} [IsProbabilityMeasure μ] {η : Measure W} [IsProbabilityMeasure η]

/-- Joining a base factor to a compact-group skew coordinate produces an
actual Haar extension by a closed subgroup. The new coordinate lives on
the original system and recovers the old coordinate over the joined base. -/
theorem joined_skew_haar_coordinate (T : StationaryIntAction X μ) (S : StationaryIntAction W η)
    (hT : Ergodic (T.shift 1) μ) (p : X → W) (hp : MeasurePreserving p μ η)
    (hpt : ∀ n, p ∘ T.shift n =ᵐ[μ] S.shift n ∘ p)
    (C : StrictFactorCocycle S mW G) (v : X → G) (hv : Measurable v)
    (ht : ∀ n, ∀ᵐ x ∂μ, v (T.shift n x) = C.val n (p x)*v x) :
    ∃ (K : Subgroup G) (hK : IsClosed (K : Set G)) (D : StrictFactorCocycle S mW K)
      (a : X → K) (b : W → G) (t : G), Measurable a ∧ Measurable b ∧
      MeasurePreserving (fun x => (p x,a x)) μ (η.prod (closedSubgroupHaar K hK)) ∧
      (∀ n, ∀ᵐ x ∂μ, a (T.shift n x) = D.val n (p x)*a x) ∧
      ∀ᵐ x ∂μ, v x = b (p x)*(a x:G)*t := by
  let h (x : X) := (p x,v x)
  let ρ := μ.map h
  have hm : MeasurePreserving h μ ρ := ⟨hp.measurable.prodMk hv,rfl⟩
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  let E := C.groupLift (compactHaarProbability G)
  have he (k : ℤ) : h ∘ T.shift k =ᵐ[μ] E.shift k ∘ h := (hpt k).and (ht k) |>.mono
    fun _ hh => Prod.ext hh.1 hh.2
  have hρ := ergodic_ae_factor hm hT (E.preserves 1).measurable (he 1)
  have hbase : ρ.map Prod.fst = η := by
    change (μ.map h).map Prod.fst = η
    rw [Measure.map_map measurable_fst hm.measurable]
    exact hp.map_eq
  obtain ⟨K,hK,D,b,t,hb,hj,⟨r,hr,hrj⟩,_,hjt⟩ := exists_haar_component_model S C ρ hbase hρ
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let γ := η.prod (closedSubgroupHaar K hK)
  let j (z : W × K) := (z.1,b z.1*(z.2:G)*t)
  let F := D.groupLift (closedSubgroupHaar K hK)
  have hleft : r ∘ j =ᵐ[γ] id := ae_of_all _ hrj
  have hrp := measurePreserving_ae_inverse hj hr hleft
  have hjr := hm.quasiMeasurePreserving.ae (ae_right_inverse_of_ae_left hj hr hleft)
  let a (x : X) := (r (h x)).2
  let z (x : X) := (p x,a x)
  have ha : Measurable a := measurable_snd.comp (hr.comp hm.measurable)
  have hz : r ∘ h =ᵐ[μ] z := hjr.mono fun x hx => Prod.ext (congrArg (Prod.fst : W × G → W) hx) rfl
  have hzmp : MeasurePreserving z μ γ := (hrp.comp hm).congr (hp.measurable.prodMk ha) hz
  refine ⟨K,hK,D,a,b,t,ha,hb,hzmp,?_,hjr.mono fun x hx => (congrArg Prod.snd hx).symm.trans ?_⟩
  · intro k
    have hrt := inverse_ae_intertwines hj hr hleft (F.preserves k) (E.preserves k).measurable (hjt k)
    filter_upwards [he k,hm.quasiMeasurePreserving.ae hrt,hz] with x htime hinv hre
    have eq : r (h (T.shift k x)) = F.shift k (z x) :=
      (congrArg r htime).trans (hinv.trans (congrArg (F.shift k) hre))
    exact congrArg Prod.snd eq
  · change b (r (h x)).1 * _ * t = _
    rw [show (r (h x)).1 = p x from congrArg (Prod.fst : W × G → W) hx]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Submodule
open scoped ComplexConjugate

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Twisting a measurable circle phase by an ambient character makes its
Haar mean nonzero. The proof uses density in L², so the input needs no
continuity. -/
theorem nonzero_phase_coefficient (b : G → Circle) (hb : Measurable b) :
    ∃ χ : ContinuousMonoidHom G Circle, (∫ x, ((b x / χ x : Circle) : ℂ) ∂compactHaarProbability G) ≠ 0 := by
  classical
  let μ := compactHaarProbability G
  let f (x : G) := (b x : ℂ)
  have hf : MemLp f 2 μ := MemLp.of_bound (measurable_subtype_coe.comp hb).aestronglyMeasurable 1
    (ae_of_all _ fun x => (Circle.norm_coe (b x)).le)
  let v := hf.toLp f
  let w (χ : ContinuousMonoidHom G Circle) := ContinuousMap.toLp 2 μ ℂ (complexCharacter χ)
  by_contra! h
  have ho (χ : ContinuousMonoidHom G Circle) : inner ℂ (w χ) v = 0 := by
    rw [L2.inner_def,← h χ]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (complexCharacter χ),hf.coeFn_toLp] with x hx hy
    change (w χ) x = (χ x : ℂ) at hx
    change v x = (b x : ℂ) at hy
    rw [hx,hy,RCLike.inner_apply]
    change (b x : ℂ) * conj (χ x : ℂ) = _
    rw [←Circle.coe_inv_eq_conj,←Circle.coe_mul,div_eq_mul_inv]
  have hsub : (span ℂ (range w)).topologicalClosure ≤ (innerSL ℂ v).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (innerSL ℂ v).isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨χ,rfl⟩
    exact inner_eq_zero_symm.mp (ho χ)
  have hd : (span ℂ (range w)).topologicalClosure = ⊤ := haar_character_L2_span_dense
  rw [hd] at hsub
  have hv : v = 0 := inner_self_eq_zero.mp (hsub (Submodule.mem_top (x := v)))
  have hzv : (v : G → ℂ) =ᵐ[μ] 0 := by rw [hv]; exact Lp.coeFn_zero ℂ 2 μ
  have hz : f =ᵐ[μ] 0 := hf.coeFn_toLp.symm.trans hzv
  obtain ⟨x,hx⟩ := hz.exists
  exact (b x).coe_ne_zero hx

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter
open scoped Topology

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Every measurable circle eigenphase on an ergodic compact abelian
rotation has a unique continuous affine-character representative. -/
theorem rotation_eigenphase_affine (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (b : G → Circle) (hb : Measurable b) (t : Circle)
    (ht : ∀ᵐ x ∂compactHaarProbability G, b (a*x) = t*b x) :
    ∃ (c : Circle) (χ : ContinuousMonoidHom G Circle), χ a = t ∧
      ∀ᵐ x ∂compactHaarProbability G, b x = c*χ x := by
  let μ := compactHaarProbability G
  obtain ⟨χ,hn⟩ := nonzero_phase_coefficient b hb
  let w (x : G) := b x / χ x
  let d := t / χ a
  have hm := hb.div χ.continuous.measurable
  have he : ∀ᵐ x ∂μ, w (a*x) = d*w x := by
    filter_upwards [ht] with x hx
    change b (a*x)/χ (a*x) = (t/χ a)*(b x/χ x)
    rw [hx,map_mul,mul_div_mul_comm]
  have hd : (d:ℂ)*(∫ x, (w x : ℂ) ∂μ) = 1*(∫ x, (w x : ℂ) ∂μ) := by
    rw [one_mul,←integral_const_mul]
    calc
      _ = ∫ x, (w (a*x) : ℂ) ∂μ := integral_congr_ae (he.mono fun x hx => (congrArg Subtype.val hx).symm)
      _ = _ := integral_mul_left_eq_self (μ := μ) (fun x => (w x : ℂ)) a
  have hd1 : d = 1 := Circle.ext (mul_right_cancel₀ hn hd)
  obtain ⟨c,hc⟩ := hE.ae_eq_const_of_ae_eq_comp₀ hm.nullMeasurable (show w ∘ (fun x => a*x) =ᵐ[μ] w from
    he.mono (fun _ hx => hx.trans (by rw [hd1,one_mul])))
  refine ⟨c,χ,(eq_of_div_eq_one hd1).symm,hc.mono fun x hx => eq_mul_of_div_eq hx⟩

variable {ι : Type*} [Fintype ι]

/-- Every base-fixing lift has an everywhere continuous affine torus
representative, uniquely determined by its Haar class. This gives
legitimate evaluations of the kernel at every base point. -/
theorem rotation_lift_kernel_affine (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (f : HaarPhase G (ι → Circle)) (p : rotationLiftGroup a f) (hp : p.val.1.right = 1) :
    ∃ (c : ι → Circle) (χ : ι → ContinuousMonoidHom G Circle),
      ∀ᵐ x ∂compactHaarProbability G, p.val.1.left x = fun i => c i * χ i x := by
  obtain ⟨⟨⟨b,s⟩,t⟩,hm⟩ := p
  change s = 1 at hp
  subst s
  have he := (rotationLiftGroup_mem_iff a 1 f b t).mp hm
  have he' : b = AEEqFun.const G t * haarPhaseAction G (ι → Circle) a b := by
    change b * haarPhaseAction G (ι → Circle) 1 f = AEEqFun.const G t * (f * haarPhaseAction G (ι → Circle) a b) at he
    simp only [map_one,MulAut.one_apply] at he
    apply mul_right_cancel (b := f)
    calc
      b*f = _ := he
      _ = _ := by ac_rfl
  have heq : ∀ᵐ x ∂compactHaarProbability G, b x = t*b (a*x) := by
    filter_upwards [AEEqFun.coeFn_mul (AEEqFun.const G t) (haarPhaseAction G (ι → Circle) a b),
      haarPhaseAction_ae G (ι → Circle) a b] with x hx hy
    rw [he'] at ⊢
    conv_rhs => rw [←he']
    simpa only [Pi.mul_apply,AEEqFun.coeFn_const_eq,hy] using hx
  have hall (i : ι) : ∀ᵐ x ∂compactHaarProbability G, b (a*x) i = (t i)⁻¹*b x i := heq.mono fun x hx => by
    rw [congrFun hx i]
    change b (a*x) i = (t i)⁻¹*(t i*b (a*x) i)
    rw [inv_mul_cancel_left]
  choose c χ _ hc using fun i => rotation_eigenphase_affine a hE (fun x => b x i)
    ((measurable_pi_apply i).comp b.measurable) (t i)⁻¹ (hall i)
  exact ⟨c,χ,(ae_all_iff.mpr hc).mono fun x hx => funext hx⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Use the existing chordal L² distance for the quotient norm. -/
instance circlePhaseNormedCommGroup : NormedCommGroup (X →ₘ[μ] Circle) :=
  letI : Norm (X →ₘ[μ] Circle) := ⟨fun b => dist 1 b⟩
  NormedCommGroup.ofMulDist (fun _ => rfl) (fun x y z => (circlePhase_dist_mul_left μ z x y).symm.le)

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

def scalarPhaseHom (G : Type*) [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] : Circle →* HaarPhase G Circle where
  toFun := AEEqFun.const G
  map_one' := rfl
  map_mul' _ _ := rfl

def rotationPhaseDerivative (a : G) : HaarPhase G Circle →* HaarPhase G Circle :=
  (haarPhaseAction G Circle a).toMonoidHom / MonoidHom.id _

/-- The subgroup of scalar eigenfunctions of the rotation. It identifies
with the phases of the form constant times continuous character in the
ergodic case and admits a closed description before ergodicity. -/
def rotationAffinePhases (a : G) : Subgroup (HaarPhase G Circle) :=
  (scalarPhaseHom G).range.comap (rotationPhaseDerivative a)

instance rotationAffinePhases_closed (a : G) : IsClosed ((rotationAffinePhases a : Subgroup _) : Set (HaarPhase G Circle)) := by
  have hc : IsClosed (range (scalarPhaseHom G)) := (isCompact_range (continuous_circlePhaseConst (compactHaarProbability G))).isClosed
  have ht : Continuous (rotationPhaseDerivative a) :=
    (continuous_circlePhase_translation.comp (continuous_const.prodMk continuous_id)).div' continuous_id
  exact hc.preimage ht

abbrev RotationAffineQuotient (a : G) := (HaarPhase G Circle) ⧸ rotationAffinePhases a

theorem rotationAffinePhases_character (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    {b : HaarPhase G Circle} (hb : b ∈ rotationAffinePhases a) :
    ∃ (c : Circle) (χ : ContinuousMonoidHom G Circle), ∀ᵐ x ∂compactHaarProbability G, b x = c*χ x := by
  obtain ⟨t,ht⟩ := hb
  change AEEqFun.const G t = haarPhaseAction G Circle a b / b at ht
  have he : haarPhaseAction G Circle a b = AEEqFun.const G t * b := div_eq_iff_eq_mul.mp ht.symm
  have hbt : ∀ᵐ x ∂compactHaarProbability G, b (a*x) = t*b x := by
    filter_upwards [haarPhaseAction_ae G Circle a b,AEEqFun.coeFn_mul (AEEqFun.const G t) b] with x hx hp
    calc
      b (a*x) = (haarPhaseAction G Circle a b) x := hx.symm
      _ = _ := (congrArg (fun v : HaarPhase G Circle => v x) he).trans (hp.trans (by simp only [Pi.mul_apply,AEEqFun.coeFn_const_eq]))
  obtain ⟨c,χ,_,h⟩ := rotation_eigenphase_affine a hE b b.measurable t hbt
  exact ⟨c,χ,h⟩

theorem rotationLift_derivative (a : G) (f : HaarPhase G Circle) (h : rotationLiftGroup a f) :
    rotationPhaseDerivative h.val.1.right f = scalarPhaseHom G h.val.2 * rotationPhaseDerivative a h.val.1.left := by
  obtain ⟨⟨⟨b,s⟩,c⟩,hh⟩ := h
  have he := (rotationLiftGroup_mem_iff a s f b c).mp hh
  change haarPhaseAction G Circle s f / f = AEEqFun.const G c * (haarPhaseAction G Circle a b / b)
  calc
    _ = (b * haarPhaseAction G Circle s f)/(b*f) := (mul_div_mul_left_eq_div _ _ _).symm
    _ = (AEEqFun.const G c * (f * haarPhaseAction G Circle a b))/(b*f) := congrArg (· / (b*f)) he
    _ = ((AEEqFun.const G c * haarPhaseAction G Circle a b)*f)/(b*f) := by congr 1; ac_rfl
    _ = _ := by rw [mul_div_mul_right_eq_div,mul_div_assoc]

theorem rotationLift_class_unique (a : G) (f : HaarPhase G Circle) (u v : rotationLiftGroup a f)
    (h : liftBase a f u = liftBase a f v) :
    (QuotientGroup.mk' (rotationAffinePhases a)) u.val.1.left = (QuotientGroup.mk' (rotationAffinePhases a)) v.val.1.left := by
  have hu := rotationLift_derivative a f u
  have hv := rotationLift_derivative a f v
  change u.val.1.right = v.val.1.right at h
  rw [h,hv] at hu
  apply div_eq_one.mp
  rw [←map_div]
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨v.val.2 / u.val.2,?_⟩
  rw [map_div,map_div]
  apply div_eq_div_iff_mul_eq_mul.mpr
  calc
    _ = scalarPhaseHom G v.val.2 * rotationPhaseDerivative a v.val.1.left := rfl
    _ = _ := hu.trans (mul_comm _ _)

/-- Each lift projects to a single class over its displacement. The class
map is continuous because the actual lift projection is open. -/
def rotationLiftClass (a : G) (f : HaarPhase G Circle)
    (hE : Ergodic (fun x => a*x) (compactHaarProbability G)) (hs : Surjective (liftBase a f)) :
    C(G,RotationAffineQuotient a) := by
  let lift (s : G) := (hs s).choose
  let π := QuotientGroup.mk' (rotationAffinePhases a)
  let F (s : G) := π (lift s).val.1.left
  have hrep (u : rotationLiftGroup a f) : F (liftBase a f u) = π u.val.1.left :=
    rotationLift_class_unique a f _ _ (hs (liftBase a f u)).choose_spec
  refine ⟨F,((liftBase_isOpenMap a f hE hs).isQuotientMap (continuous_liftBase a f) hs).continuous_iff.mpr ?_⟩
  have hf : F ∘ liftBase a f = fun u => π u.val.1.left := funext hrep
  rw [hf]
  exact (QuotientGroup.continuous_mk (N := rotationAffinePhases a)).comp
    ((continuous_circleMotion_left G).comp (continuous_fst.comp continuous_subtype_val))

theorem rotationLiftClass_apply_lift (a : G) (f : HaarPhase G Circle) (hE) (hs) (h : rotationLiftGroup a f) :
    rotationLiftClass a f hE hs (liftBase a f h) = QuotientGroup.mk' (rotationAffinePhases a) h.val.1.left :=
  rotationLift_class_unique a f _ _ (hs (liftBase a f h)).choose_spec

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- The strong motion of a measurable phase acts on all of L² by a
multiplied translate. -/
def circleMotionOperator (p : HaarPhaseMotion G Circle) :
    Lp ℂ 2 (compactHaarProbability G) →L[ℂ] Lp ℂ 2 (compactHaarProbability G) :=
  (phaseMultiplication p.left.measurable).comp (pullComplex (measurePreserving_mul_left _ p.right))

theorem circleMotionOperator_apply (p : HaarPhaseMotion G Circle) (v : Lp ℂ 2 (compactHaarProbability G)) :
    (circleMotionOperator p v : G → ℂ) =ᵐ[compactHaarProbability G] fun x => (p.left x:ℂ) * v (p.right*x) :=
  (phaseMultiplication_apply p.left.measurable _).trans (EventuallyEq.rfl.mul (pullComplex_apply (measurePreserving_mul_left _ p.right) v))

theorem circleMotionOperator_comp (p q : HaarPhaseMotion G Circle) (v : Lp ℂ 2 (compactHaarProbability G)) :
    circleMotionOperator (p*q) v = circleMotionOperator p (circleMotionOperator q v) := by
  let μ := compactHaarProbability G
  apply Lp.ext
  filter_upwards [circleMotionOperator_apply (p*q) v,circleMotionOperator_apply p (circleMotionOperator q v),
    (measurePreserving_mul_left μ p.right).quasiMeasurePreserving.ae (circleMotionOperator_apply q v),
    AEEqFun.coeFn_mul p.left (haarPhaseAction G Circle p.right q.left),haarPhaseAction_ae G Circle p.right q.left]
    with x h₁ h₂ h₃ h₄ h₅
  change (circleMotionOperator q v) (p.right*x) = _ at h₃
  rw [h₁,h₂,h₃,SemidirectProduct.mul_left,SemidirectProduct.mul_right,h₄]
  simp only [Pi.mul_apply,h₅,Circle.coe_mul,mul_assoc,mul_left_comm p.right q.right]

theorem circleMotionOperator_one (v : Lp ℂ 2 (compactHaarProbability G)) :
    circleMotionOperator (1 : HaarPhaseMotion G Circle) v = v := by
  apply Lp.ext
  filter_upwards [circleMotionOperator_apply (1 : HaarPhaseMotion G Circle) v] with x hx
  simpa only [SemidirectProduct.one_left,SemidirectProduct.one_right,AEEqFun.coeFn_one_eq,Circle.coe_one,one_mul] using hx

theorem circleMotionOperator_vector (p : HaarPhaseMotion G Circle) (b : HaarPhase G Circle) :
    circleMotionOperator p (circlePhaseVector _ b) =
      circlePhaseVector (compactHaarProbability G) (p.left * haarPhaseAction G Circle p.right b) := by
  let μ := compactHaarProbability G
  apply Lp.ext
  filter_upwards [circleMotionOperator_apply p (circlePhaseVector μ b),
    (measurePreserving_mul_left μ p.right).quasiMeasurePreserving.ae (circlePhaseVector_apply μ b),
    circlePhaseVector_apply μ (p.left * haarPhaseAction G Circle p.right b),
    AEEqFun.coeFn_mul p.left (haarPhaseAction G Circle p.right b),haarPhaseAction_ae G Circle p.right b] with x h₁ h₂ h₃ h₄ h₅
  change circlePhaseVector μ b (p.right*x) = _ at h₂
  change circleMotionOperator p (circlePhaseVector μ b) x = circlePhaseVector μ (p.left * haarPhaseAction G Circle p.right b) x
  rw [h₁,h₂,h₃,h₄]
  simp only [Pi.mul_apply,h₅,Circle.coe_mul]

end

end OddLogChowla

end
