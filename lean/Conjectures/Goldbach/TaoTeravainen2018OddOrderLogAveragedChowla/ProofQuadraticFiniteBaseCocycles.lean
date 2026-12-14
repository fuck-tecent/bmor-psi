import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCircleMotionOperator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactOrbitTopology
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSignedSquareCoboundary
import Mathlib.Logic.Equiv.Nat
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofFiniteCharacterQuotient
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPoweredPairLawInvariance
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofInvariantFiberPhaseDescent
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRotationLiftSmallKernel
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPureRotationDifferences
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRotationLiftGroup
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofParrySkewErgodicity

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {G K : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [Group K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]

/-- Integrating the actual phase of a compact continuous motion group gives
a common invariant L² vector. Positivity of its coefficient against the
constant vector prevents it from vanishing. -/
theorem circleMotion_nonzero_haar_fixed (ψ : ContinuousMonoidHom K (HaarPhaseMotion G Circle))
    (hpos : ∀ u, 1/2 ≤ (circlePhaseMean (compactHaarProbability G) (ψ u).left).re) :
    ∃ v : Lp ℂ 2 (compactHaarProbability G), v ≠ 0 ∧ ∀ u, circleMotionOperator (ψ u) v = v := by
  borelize K
  let ν := compactHaarProbability K
  let μ := compactHaarProbability G
  let w (u : K) := circlePhaseVector μ (ψ u).left
  have hw : Continuous w := (circlePhaseVector_isometry μ).continuous.comp ((continuous_circleMotion_left G).comp ψ.continuous)
  have hwi : Integrable w ν := hw.integrable_of_hasCompactSupport (.of_compactSpace _)
  let v := ∫ u, w u ∂ν
  refine ⟨v,?_,?_⟩
  · intro hz
    let z (u : K) := inner ℂ (circlePhaseVector μ 1) (w u)
    have hzc : Continuous z := continuous_const.inner hw
    have hzi : Integrable z ν := hzc.integrable_of_hasCompactSupport (.of_compactSpace _)
    have he : ∫ u, z u ∂ν = 0 := (integral_inner hwi (circlePhaseVector μ 1)).trans (by change inner ℂ _ v = 0; rw [hz,inner_zero_right])
    have hle : (1/2:ℝ) ≤ ∫ u, (z u).re ∂ν := by
      calc
        _ = ∫ _ : K, (1/2:ℝ) ∂ν := by simp
        _ ≤ _ := integral_mono_ae (integrable_const _) hzi.re (ae_of_all _ hpos)
    have hreal : (∫ u, (z u).re ∂ν) = (∫ u, z u ∂ν).re := integral_re hzi
    rw [hreal,he,Complex.zero_re] at hle
    norm_num at hle
  · intro u
    have he (t : K) : circleMotionOperator (ψ u) (w t) = w (u*t) := by
      change circleMotionOperator (ψ u) (circlePhaseVector μ (ψ t).left) = circlePhaseVector μ (ψ (u*t)).left
      rw [circleMotionOperator_vector,map_mul,SemidirectProduct.mul_left]
    change circleMotionOperator (ψ u) (∫ t, w t ∂ν) = ∫ t, w t ∂ν
    rw [←(circleMotionOperator (ψ u)).integral_comp_comm hwi]
    simp_rw [he]
    exact integral_mul_left_eq_self w u

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

variable {G I : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- In an ergodic base rotation, signed iterates of any nonzero common
fixed vector have conull combined support. Their polar directions give one
measurable gauge for every commuting motion in the family. -/
theorem common_gauge_of_fixed_vector (F : HaarPhaseMotion G Circle)
    (hE : Ergodic (fun x => F.right*x) (compactHaarProbability G)) (P : I → HaarPhaseMotion G Circle)
    (hc : ∀ i, Commute (P i) F) (v : Lp ℂ 2 (compactHaarProbability G)) (hv : v ≠ 0)
    (hfix : ∀ i, circleMotionOperator (P i) v = v) :
    ∃ b : G → Circle, Measurable b ∧ ∀ i, ∀ᵐ x ∂compactHaarProbability G,
      b ((P i).right*x) = ((P i).left x)⁻¹ * b x := by
  let μ := compactHaarProbability G
  let w (n : ℤ) := circleMotionOperator (F^n) v
  have h0 : w 0 = v := by simp only [w,zpow_zero,circleMotionOperator_one]
  have hstep (n : ℤ) : ∀ᵐ x ∂μ, w (1+n) x = (F.left x:ℂ)*w n (F.right*x) := by
    have he : w (1+n) = circleMotionOperator F (w n) := by simp only [w,zpow_one_add,circleMotionOperator_comp]
    rw [he]
    exact circleMotionOperator_apply F (w n)
  let A (n : ℤ) := {x | w n x ≠ 0}
  let U := ⋃ n, A n
  have hA (n : ℤ) : MeasurableSet (A n) := (measurableSet_eq_fun (Lp.stronglyMeasurable (w n)).measurable measurable_const).compl
  have hU : MeasurableSet U := MeasurableSet.iUnion hA
  have hinv : (fun x => F.right*x) ⁻¹' U =ᵐ[μ] U := by
    filter_upwards [ae_all_iff.mpr hstep] with x hx
    have hn (n : ℤ) : x ∈ A (1+n) ↔ F.right*x ∈ A n := by
      change w (1+n) x ≠ 0 ↔ w n (F.right*x) ≠ 0
      rw [hx,mul_ne_zero_iff]
      exact and_iff_right (Circle.coe_ne_zero _)
    change F.right*x ∈ ⋃ n, A n ↔ x ∈ ⋃ n, A n
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n,hn'⟩
      exact ⟨1+n,(hn n).mpr hn'⟩
    · rintro ⟨n,hn'⟩
      exact ⟨n-1,(hn (n-1)).mp (by rwa [show (1:ℤ)+(n-1) = n by omega])⟩
  have hpos : μ U ≠ 0 := by
    intro hu
    have hz := measure_eq_zero_iff_ae_notMem.mp (measure_mono_null (subset_iUnion A 0) hu)
    apply hv
    apply Lp.ext
    filter_upwards [hz,Lp.coeFn_zero ℂ 2 μ] with x hx hzero
    change ¬ w 0 x ≠ 0 at hx
    rw [←h0,not_not.mp hx,hzero]
    rfl
  have hfull : ∀ᵐ x ∂μ, x ∈ U := mem_ae_iff.mpr
    ((hE.toPreErgodic.measure_self_or_compl_eq_zero hU.nullMeasurableSet hinv).resolve_left hpos)
  have hcov (i : I) (n : ℤ) : ∀ᵐ x ∂μ, w n ((P i).right*x) = (((P i).left x)⁻¹:Circle)*(w n x:ℂ) := by
    have he : circleMotionOperator (P i) (w n) = w n := by
      change circleMotionOperator (P i) (circleMotionOperator (F^n) v) = circleMotionOperator (F^n) v
      rw [←circleMotionOperator_comp,((hc i).zpow_right n).eq,circleMotionOperator_comp,hfix]
    have h := circleMotionOperator_apply (P i) (w n)
    rw [he] at h
    filter_upwards [h] with x hx
    calc
      _ = ((↑((P i).left x) : ℂ)⁻¹*(↑((P i).left x) * w n ((P i).right*x))) := by rw [←mul_assoc,inv_mul_cancel₀ (Circle.coe_ne_zero _),one_mul]
      _ = _ := by rw [←hx,Circle.coe_inv]
  let k := Equiv.intEquivNat.symm
  have hm (n : ℤ) : Measurable (fun x => meanDirection (w n x)) :=
    Circle.exp.continuous.measurable.comp (Complex.measurable_arg.comp (Lp.stronglyMeasurable (w n)).measurable)
  apply glue_coboundary_family (fun i x => (P i).right*x) (fun i x => ((P i).left x)⁻¹)
    (fun j => A (k j)) (fun j x => meanDirection (w (k j) x)) (fun j => hA _) (fun j => hm _)
  · filter_upwards [hfull] with x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact ⟨k.symm n,by simpa only [Equiv.apply_symm_apply] using hn⟩
  · intro i j
    filter_upwards [hcov i (k j)] with x hx
    change w (k j) ((P i).right*x) ≠ 0 ↔ w (k j) x ≠ 0
    rw [hx,mul_ne_zero_iff]
    exact and_iff_right (Circle.coe_ne_zero _)
  · intro i j
    filter_upwards [hcov i (k j)] with x hx ha
    rw [hx,meanDirection_circle_mul _ ha]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- A measurable circle function fixed separately a.e. by every element of
the joint kernel has a measurable representative on the actual finite
character image. Haar averaging makes coset invariance simultaneous. -/
theorem descend_finite_character_phase (F : Finset (ContinuousMonoidHom G Circle))
    (g : G → Circle) (hg : Measurable g)
    (hfix : ∀ u : (finiteCharacterMap F).ker, ∀ᵐ x ∂compactHaarProbability G, g (u.val*x) = g x) :
    ∃ d : FiniteCharacterImage F → Circle, Measurable d ∧
      ∀ᵐ x ∂compactHaarProbability G, d (finiteCharacterProjection F x) = g x := by
  let K := (finiteCharacterMap F).ker
  have hK : IsClosed (K : Set G) := isClosed_singleton.preimage (finiteCharacterMap_continuous F)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let νK := compactHaarProbability K
  let μ := compactHaarProbability G
  let A (x : G) := ∫ u : K, (g (u.val*x):ℂ) ∂νK
  have hm : Measurable (fun p : G × K => g (p.2.val*p.1)) :=
    hg.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst)
  have hA : Measurable A := (measurable_subtype_coe.comp hm).stronglyMeasurable.integral_prod_right'.measurable
  have hswap : ∀ᵐ x ∂μ, ∀ᵐ u : K ∂νK, g (u.val*x) = g x :=
    (Measure.ae_ae_comm (μ := νK) (ν := μ) (p := fun u x => g (u.val*x) = g x)
      (measurableSet_eq_fun (hm.comp measurable_swap) (hg.comp measurable_snd))).mp (ae_of_all _ hfix)
  have hgA : ∀ᵐ x ∂μ, A x = (g x:ℂ) := by
    filter_upwards [hswap] with x hx
    change (∫ u : K, (g (u.val*x):ℂ) ∂νK) = _
    rw [integral_congr_ae (show (fun u : K => (g (u.val*x):ℂ)) =ᵐ[νK] (fun _ => (g x:ℂ)) from
      hx.mono fun _ he => congrArg Subtype.val he)]
    simp
  have hinv (x : G) (v : K) : A (v.val*x) = A x := by
    simpa only [A,Subgroup.coe_mul,mul_assoc] using
      integral_mul_right_eq_self (μ := νK) (fun u : K => (g (u.val*x):ℂ)) v
  let π := finiteCharacterProjection F
  have hπ := finiteCharacterProjection_continuous F
  obtain ⟨s,hs,hsπ⟩ := exists_borel_section_of_compact hπ (finiteCharacterMap F).rangeRestrict_surjective
  have hc {x y : G} (hxy : π x = π y) : A x = A y := by
    have h : (finiteCharacterMap F) x = (finiteCharacterMap F) y := congrArg Subtype.val hxy
    have hxy' : x*y⁻¹ ∈ K := by
      change finiteCharacterMap F (x*y⁻¹) = 1
      rw [map_mul,map_inv,h,mul_inv_cancel]
    simpa only [inv_mul_cancel_right] using hinv y ⟨x*y⁻¹,hxy'⟩
  refine ⟨fun y => meanDirection (A (s y)),Circle.exp.continuous.measurable.comp (Complex.measurable_arg.comp (hA.comp hs)),?_⟩
  filter_upwards [hgA] with x hx
  rw [hc (hsπ (π x)),hx,meanDirection_coe]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped Topology Real

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

private theorem commutation_readout (p F : HaarPhaseMotion G Circle) (hc : Commute p F) :
    ∀ᵐ x ∂compactHaarProbability G, p.left x * F.left (p.right*x) = F.left x * p.left (F.right*x) := by
  have he := congrArg SemidirectProduct.left hc.eq
  change p.left * haarPhaseAction G Circle p.right F.left = F.left * haarPhaseAction G Circle F.right p.left at he
  filter_upwards [AEEqFun.coeFn_mul p.left (haarPhaseAction G Circle p.right F.left),
    AEEqFun.coeFn_mul F.left (haarPhaseAction G Circle F.right p.left),haarPhaseAction_ae G Circle p.right F.left,
    haarPhaseAction_ae G Circle F.right p.left] with x h₁ h₂ h₃ h₄
  have h := congrArg (fun b : HaarPhase G Circle => b x) he
  simpa only [h₁,h₂,Pi.mul_apply,h₃,h₄] using h

/-- For an ergodic rotation with scalar CL lifts above every translation,
a measurable gauge changes the multiplier into the pullback of a measurable
multiplier on a closed subgroup of a finite-dimensional torus. -/
theorem scalar_cl_finite_base_descent (a : G) (f : HaarPhase G Circle)
    (hE : Ergodic (fun x => a*x) (compactHaarProbability G)) (hsur : Surjective (liftBase a f)) :
    ∃ (F : Finset (ContinuousMonoidHom G Circle)) (h : G → Circle) (d : FiniteCharacterImage F → Circle),
      Measurable h ∧ Measurable d ∧ ∀ᵐ x ∂compactHaarProbability G,
        d (finiteCharacterProjection F x) = f x * h (a*x) / h x := by
  let μ := compactHaarProbability G
  let t : HaarPhaseMotion G Circle := ⟨f,a⟩
  let H : Type _ := rotationLiftGroup a f
  let c : H →* Circle := (MonoidHom.snd G Circle).comp (rotationLiftParameters a f)
  have hcc : Continuous c := continuous_snd.comp (continuous_rotationLiftParameters a f)
  let O : Set H := {k | 1/2 < (liftMean a f k).re} ∩ c ⁻¹' Circle.centeredArc (π/4)
  have hO : O ∈ 𝓝 1 := by
    apply IsOpen.mem_nhds ((isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_liftMean a f))).inter
      ((Circle.isOpen_centeredArc _).preimage hcc))
    constructor
    · change 1/2 < (liftMean a f 1).re
      norm_num [liftMean_one]
    · change c 1 ∈ Circle.centeredArc (π/4)
      rw [map_one]
      exact ⟨0,by change |(0:ℝ)| < π/4; rw [abs_zero]; positivity,Circle.exp_zero⟩
  obtain ⟨F,φ,hφ⟩ := finite_kernel_small_lift a f hE hsur hO
  let K := (finiteCharacterMap F).ker
  have hK : IsClosed (K : Set G) := isClosed_singleton.preimage (finiteCharacterMap_continuous F)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let ψ : ContinuousMonoidHom K (HaarPhaseMotion G Circle) := {
    toFun := fun u => (φ u).val.1
    map_one' := congrArg (fun k : H => k.val.1) φ.map_one
    map_mul' := fun u v => congrArg (fun k : H => k.val.1) (φ.map_mul u v)
    continuous_toFun := continuous_fst.comp (continuous_subtype_val.comp φ.continuous) }
  have hψ (u : K) : (ψ u).right = u.val := (hφ u).1
  have hc0 := circle_hom_trivial_of_small_arc (c.comp φ.toMonoidHom) (fun u => (hφ u).2.2)
  have hcomm (u : K) : Commute (ψ u) t := by
    have hk := (φ u).property
    change ψ u * t = verticalPhase G Circle (c (φ u)) * (t * ψ u) at hk
    have he : c (φ u) = 1 := DFunLike.congr_fun hc0 u
    change ψ u * t = t * ψ u
    simpa only [he,map_one,one_mul] using hk
  obtain ⟨v,hv,hfixed⟩ := circleMotion_nonzero_haar_fixed ψ (fun u => (hφ u).2.1.le)
  obtain ⟨h,hh,hgauge⟩ := common_gauge_of_fixed_vector t hE ψ hcomm v hv hfixed
  let g (x : G) := f x*h (a*x)/h x
  have hg : Measurable g := (f.measurable.mul (hh.comp (measurable_const.mul measurable_id))).div hh
  have hinv (u : K) : ∀ᵐ x ∂μ, g (u.val*x) = g x := by
    let b := (ψ u).left
    have hl : ∀ᵐ x ∂μ, b x * f (u.val*x) = f x * b (a*x) := by
      simpa only [hψ,t,b] using commutation_readout (ψ u) t (hcomm u)
    have hu : ∀ᵐ x ∂μ, h (u.val*x) = (b x)⁻¹*h x := by simpa only [hψ,b] using hgauge u
    filter_upwards [hl,hu,(measurePreserving_mul_left μ a).quasiMeasurePreserving.ae hu] with x he hx hax
    change h (u.val*(a*x)) = (b (a*x))⁻¹*h (a*x) at hax
    have hf : f (u.val*x) = (b x)⁻¹*(f x*b (a*x)) := by rw [←he,inv_mul_cancel_left]
    change f (u.val*x)*h (a*(u.val*x))/h (u.val*x) = f x*h (a*x)/h x
    rw [mul_left_comm a u.val,hax,hx,hf,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,inv_inv]
    calc
      _ = ((b x)⁻¹*b x)*(b (a*x)*(b (a*x))⁻¹)*(f x*h (a*x)*(h x)⁻¹) := by ac_rfl
      _ = _ := by simp
  obtain ⟨d,hd,he⟩ := descend_finite_character_phase F g hg hinv
  exact ⟨F,h,d,hh,hd,he⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {G ι : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [Fintype ι]

theorem finite_tuple_cl_base_descent (a : G) (hE : Ergodic (fun x => a*x) (compactHaarProbability G))
    (f : ι → G → Circle) (hf : ∀ i, Measurable (f i)) (hCL : ∀ i s, HasScalarDifference a (f i) s) :
    ∃ (F : Finset (ContinuousMonoidHom G Circle)) (h : G → ι → Circle) (d : FiniteCharacterImage F → ι → Circle),
      Measurable h ∧ Measurable d ∧ ∀ᵐ x ∂compactHaarProbability G, ∀ i,
        d (finiteCharacterProjection F x) i = f i x * h (a*x) i / h x i := by
  classical
  let μ := compactHaarProbability G
  let b (i : ι) : HaarPhase G Circle := AEEqFun.mk _ (hf i).stronglyMeasurable.aestronglyMeasurable
  have hb (i : ι) : (b i : G → Circle) =ᵐ[μ] f i := AEEqFun.coeFn_mk _ _
  have hsur (i : ι) : Surjective (liftBase a (b i)) := by
    intro s
    obtain ⟨c,v,hv,he⟩ := hCL i s
    exact ⟨⟨(_,c),rotationLiftGroup_mem_of_ae a s (f i) v (hf i) hv c he⟩,rfl⟩
  choose L H D hH hD ht using fun i => scalar_cl_finite_base_descent a (b i) hE (hsur i)
  let F := Finset.univ.biUnion L
  have hL (i : ι) : L i ⊆ F := Finset.subset_biUnion_of_mem L (Finset.mem_univ i)
  let h (x : G) (i : ι) := H i x
  let d (z : FiniteCharacterImage F) (i : ι) := D i (finiteCharacterRestriction (hL i) z)
  refine ⟨F,h,d,Measurable.of_eval hH,Measurable.of_eval (fun i => (hD i).comp (finiteCharacterRestriction_continuous (hL i)).measurable),?_⟩
  filter_upwards [ae_all_iff.mpr ht,ae_all_iff.mpr hb] with x he he'
  intro i
  simpa only [d,h,finiteCharacterRestriction_projection,he' i] using he i

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter TopologicalSpace

noncomputable section

variable {G B : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] [PseudoMetrizableSpace B] [T2Space B]

/-- The signed powers of a measurable generator multiplier give a strict
cocycle over the rotation with that multiplier as its first step a.e. -/
theorem rotation_cocycle_of_generator (a : G) (d : G → B) (hd : Measurable d) :
    ∃ D : StrictFactorCocycle (haarRotation a) (inferInstance : MeasurableSpace G) B,
      D.val 1 =ᵐ[compactHaarProbability G] d := by
  let μ := compactHaarProbability G
  let f : HaarPhase G B := AEEqFun.mk d hd.stronglyMeasurable.aestronglyMeasurable
  let t : HaarPhaseMotion G B := ⟨f,a⟩
  let b (k : ℤ) := (t^k).left
  have hbase (k : ℤ) : (t^k).right = a^k := map_zpow SemidirectProduct.rightHom t k
  have hmul (k l : ℤ) : b (k+l) = b k * haarPhaseAction G B (a^k) (b l) := by
    simp only [b,zpow_add,SemidirectProduct.mul_left,hbase]
  have he (k l : ℤ) : ∀ᵐ x ∂μ, b (k+l) x = b l ((haarRotation a).shift k x) * b k x := by
    filter_upwards [AEEqFun.coeFn_mul (b k) (haarPhaseAction G B (a^k) (b l)),haarPhaseAction_ae G B (a^k) (b l)] with x h₁ h₂
    rw [hmul,h₁,Pi.mul_apply,h₂,mul_comm]
    rfl
  obtain ⟨D,hD⟩ := exists_strict_factorCocycle (haarRotation a) (fun k => ((haarRotation a).preserves k).measurable)
    (fun k x => b k x) (fun k => (b k).measurable) he
  refine ⟨D,(hD 1).trans ?_⟩
  simpa only [b,zpow_one] using AEEqFun.coeFn_mk d hd.stronglyMeasurable.aestronglyMeasurable

omit [PseudoMetrizableSpace B] [T2Space B] in
/-- Two strict rotation cocycles related by a gauge at one step have that
same gauge relation for all signed times on one conull set. -/
theorem rotation_transfer_all_times (a : G) (C D : StrictFactorCocycle (haarRotation a) (inferInstance : MeasurableSpace G) B)
    (h : G → B) (h1 : ∀ᵐ x ∂compactHaarProbability G, D.val 1 x = C.val 1 x*h (a*x)/h x) :
    ∀ᵐ x ∂compactHaarProbability G, ∀ k : ℤ, D.val k x = C.val k x * h (a^k*x)/h x := by
  let R : StrictFactorCocycle (haarRotation a) (inferInstance : MeasurableSpace G) B := {
    val := fun k x => D.val k x / C.val k x
    measurable := fun k => (D.measurable k).div (C.measurable k)
    add := fun k l x => by rw [D.add,C.add,mul_div_mul_comm] }
  have hs : ∀ᵐ x ∂compactHaarProbability G, h ((haarRotation a).shift 1 x) = R.val 1 x*h x := by
    filter_upwards [h1] with x hx
    change h (a^(1:ℤ)*x) = D.val 1 x/C.val 1 x*h x
    rw [zpow_one,hx,div_right_comm,mul_div_cancel_left,div_mul_cancel]
  filter_upwards [R.transfer_all_times h hs] with x hx
  intro k
  have hk := hx k
  change h (a^k*x) = (D.val k x/C.val k x)*h x at hk
  rw [hk,←mul_assoc,mul_div_cancel_right,mul_comm (C.val k x),div_mul_cancel]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [mG : MeasurableSpace G] [BorelSpace G]

theorem HasScalarDifference.congr_ae {a s : G} {f v : G → Circle}
    (hf : HasScalarDifference a f s) (he : f =ᵐ[compactHaarProbability G] v) : HasScalarDifference a v s := by
  obtain ⟨c,b,hb,ht⟩ := hf
  refine ⟨c,b,hb,?_⟩
  filter_upwards [he,(measurePreserving_mul_left (compactHaarProbability G) s).quasiMeasurePreserving.ae he,ht] with x hx hy hz
  change v (s*x)/v x = _
  rw [←hx,←hy]
  exact hz

private theorem adjusted_difference_mul {B : Type*} [CommGroup B] (r t u v a b : B) :
    ((r*t)/(u*v))/(a*b) = ((r/u)/b)*((t/v)/a) := by
  simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm]

/-- Once the one-step CL equation holds, each fixed translation has
one conull set on which the formulas hold for every signed time. -/
theorem rotation_difference_signed {a s : G} (D : StrictFactorCocycle (haarRotation a) mG Circle)
    (h : HasScalarDifference a (D.val 1) s) :
    ∃ (c : Circle) (b : G → Circle), Measurable b ∧ ∀ᵐ x ∂compactHaarProbability G, ∀ k : ℤ,
      D.val k (s*x)/D.val k x = c^k * (b (a^k*x)/b x) := by
  obtain ⟨c,b,hb,ht⟩ := h
  let R := haarRotation a
  let C : StrictFactorCocycle R mG Circle := {
    val := fun k x => (D.val k (s*x)/D.val k x)/c^k
    measurable := fun k => (((D.measurable k).comp (measurable_const_mul s)).div (D.measurable k)).div measurable_const
    add := fun k l x => by
      change (D.val (k+l) (s*x)/D.val (k+l) x)/c^(k+l) =
        ((D.val l (s*(a^k*x))/D.val l (a^k*x))/c^l)*((D.val k (s*x)/D.val k x)/c^k)
      rw [D.add k l (s*x),D.add k l x,zpow_add]
      change (D.val l (a^k*(s*x))*_/(_*_))/ _ = _
      rw [mul_left_comm (a^k) s]
      exact adjusted_difference_mul _ _ _ _ _ _ }
  have hstep : ∀ᵐ x ∂compactHaarProbability G, b (R.shift 1 x) = C.val 1 x*b x := by
    filter_upwards [ht] with x hx
    change D.val 1 (s*x)/D.val 1 x = c*(b (a*x)/b x) at hx
    change b (a^(1:ℤ)*x) = ((D.val 1 (s*x)/D.val 1 x)/c^(1:ℤ))*b x
    rw [zpow_one,zpow_one,hx,mul_div_cancel_left,div_mul_cancel]
  refine ⟨c,b,hb,?_⟩
  filter_upwards [C.transfer_all_times b hstep] with x hx
  intro k
  have he := hx k
  change b (a^k*x) = ((D.val k (s*x)/D.val k x)/c^k)*b x at he
  rw [he,mul_div_cancel_right,mul_comm (c^k),div_mul_cancel]

variable {X V : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure V} {T : StationaryIntAction X μ} {S : StationaryIntAction V ν}

/-- Characterwise signed CL on the original vertical cocycle evaluated
through the measurable inverse of the common rotation model. -/
theorem AbelianQuadraticCover.signed_character_conze_lesigne (A : AbelianQuadraticCover T S) :
    ∃ M : KroneckerRotationModel T, ∀ (χ : A.Fiber →* Circle) (_hc : Continuous χ) (s : M.Group),
      let H := compactHaarProbability M.Group
      let f (k : ℤ) (x : M.Group) := χ (A.cocycle.val k (M.readout x))
      ∃ (c : Circle) (b : M.Group → Circle), Measurable b ∧ ∀ᵐ x ∂H, ∀ k : ℤ,
        f k (s*x)/f k x = c^k * (b (M.generator^k*x)/b x) := by
  obtain ⟨M,hM⟩ := A.character_conze_lesigne
  let R := haarRotation M.generator
  let H := compactHaarProbability M.Group
  obtain ⟨D,hD⟩ := StrictFactorCocycle.exists_ae_pullback T R A.cocycle M.lifts.measurable M.readout_time
  refine ⟨M,?_⟩
  intro χ hc s
  let C := D.mapHom χ hc.measurable
  let f (k : ℤ) (x : M.Group) := χ (A.cocycle.val k (M.readout x))
  have he (k : ℤ) : C.val k =ᵐ[H] f k := (hD k).fun_comp χ
  have h := (hM χ hc s).congr_ae (he 1).symm
  obtain ⟨c,b,hb,ht⟩ := rotation_difference_signed C h
  refine ⟨c,b,hb,?_⟩
  have hall := ae_all_iff.mpr he
  filter_upwards [hall,(measurePreserving_mul_left H s).quasiMeasurePreserving.ae hall,ht] with x hx hy hz
  intro k
  exact ((congrArg₂ (·/·) (hy k) (hx k)).symm).trans (hz k)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter

noncomputable section

variable {X V : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace V]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure V} {T : StationaryIntAction X μ} {S : StationaryIntAction V ν}

/-- On one spatial rotation model, every finite family of true vertical
coordinates of the quadratic cover descends, up to a common measurable
gauge, to a strict torus cocycle over a finite character factor of the
base. The identity holds for every signed time on one conull set. -/
theorem AbelianQuadraticCover.finite_base_character_cocycles (A : AbelianQuadraticCover T S) :
    ∃ M : KroneckerRotationModel T, ∀ (n : ℕ) (χ : Fin n → A.Fiber →* Circle) (_hc : ∀ i, Continuous (χ i)),
      ∃ (F : Finset (ContinuousMonoidHom M.Group Circle)) (h : M.Group → Fin n → Circle)
        (D : StrictFactorCocycle (haarRotation (finiteCharacterProjection F M.generator))
          (inferInstance : MeasurableSpace (FiniteCharacterImage F)) (Fin n → Circle)),
        Measurable h ∧ ∀ᵐ x ∂compactHaarProbability M.Group, ∀ k : ℤ, ∀ i,
          D.val k (finiteCharacterProjection F x) i =
            χ i (A.cocycle.val k (M.readout x)) * h (M.generator^k*x) i / h x i := by
  obtain ⟨M,hM⟩ := A.character_conze_lesigne
  let a := M.generator
  let γ := compactHaarProbability M.Group
  have hp : MeasurePreserving Prod.fst (μ.prod (compactHaarProbability A.Fiber)) μ := measurePreserving_fst
  have hT := ergodic_ae_factor hp A.ergodic (T.preserves 1).measurable (ae_of_all _ fun _ => rfl)
  have hE : Ergodic (fun x => a*x) γ := by simpa only [haarRotation,zpow_one] using M.rotation_ergodic hT
  obtain ⟨C,hC⟩ := StrictFactorCocycle.exists_ae_pullback T (haarRotation a) A.cocycle M.lifts.measurable M.readout_time
  refine ⟨M,?_⟩
  intro n χ hc
  let f (i : Fin n) (x : M.Group) := χ i (A.cocycle.val 1 (M.readout x))
  have hf (i : Fin n) : Measurable (f i) := (hc i).measurable.comp ((A.cocycle.measurable 1).comp M.lifts.measurable)
  obtain ⟨F,h,d,hh,hd,hstep⟩ := finite_tuple_cl_base_descent a hE f hf (fun i => hM (χ i) (hc i))
  let π := finiteCharacterProjection F
  let τ := haarRotation (π a)
  obtain ⟨D,hD⟩ := rotation_cocycle_of_generator (π a) d hd
  have hπ := finiteCharacterProjection_haar F
  obtain ⟨E,hE'⟩ := StrictFactorCocycle.exists_ae_pullback τ (haarRotation a) D hπ.measurable
    (fun k => ae_of_all _ (fun x => by change π (a^k*x) = (π a)^k*π x; rw [map_mul,map_zpow]))
  let z : A.Fiber →* (Fin n → Circle) := MonoidHom.pi χ
  let P := C.mapHom z (Measurable.of_eval fun i => (hc i).measurable)
  have h1 : ∀ᵐ x ∂γ, E.val 1 x = P.val 1 x * h (a*x) / h x := by
    filter_upwards [hE' 1,hπ.quasiMeasurePreserving.ae_eq_comp hD,hstep,hC 1] with x he₁ he₂ he₃ he₄
    change E.val 1 x = D.val 1 (π x) at he₁
    change D.val 1 (π x) = d (π x) at he₂
    change C.val 1 x = A.cocycle.val 1 (M.readout x) at he₄
    rw [he₁,he₂]
    exact funext (fun i => by change d (π x) i = χ i (C.val 1 x)*h (a*x) i/h x i; rw [he₄]; exact he₃ i)
  refine ⟨F,h,D,hh,?_⟩
  filter_upwards [rotation_transfer_all_times a P E h h1,ae_all_iff.mpr hE',ae_all_iff.mpr hC] with x ht he hp'
  intro k i
  have hk := congrFun (ht k) i
  rw [he k] at hk
  change D.val k (π x) i = χ i (C.val k x)*h (a^k*x) i/h x i at hk
  rw [hp' k] at hk
  exact hk

end

end OddLogChowla

end
