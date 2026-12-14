import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.Instances.CantorSet
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactUnitaryCharacters
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHilbertWindows
import Mathlib.Topology.Metrizable.Urysohn
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofBirkhoffLp
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Kernel.Basic

section

namespace OddLogChowla

open Set MeasureTheory Function

noncomputable section

/-- A continuous surjection out of a nonempty compact metric space has a
Borel section. Parameterize the domain by the Cantor set and choose the
least real Cantor parameter in each compact fiber. -/
theorem exists_borel_section_of_compact {K Y : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {p : K → Y} (hp : Continuous p) (hs : Surjective p) :
    ∃ s : Y → K, Measurable s ∧ RightInverse s p := by
  classical
  obtain ⟨f,hf,hsf⟩ := exists_nat_bool_continuous_surjective_of_compact K
  let q : cantorSet → K := f ∘ cantorSetHomeomorphNatToBool
  have hq : Continuous q := hf.comp cantorSetHomeomorphNatToBool.continuous
  have hsq : Surjective q := hsf.comp cantorSetHomeomorphNatToBool.surjective
  let g := p ∘ q
  have hg : Continuous g := hp.comp hq
  have hsg : Surjective g := hs.comp hsq
  let : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have hmin (y : Y) : ∃ x : cantorSet, g x = y ∧ ∀ z : cantorSet, g z = y → (x:ℝ) ≤ (z:ℝ) := by
    let S := g ⁻¹' ({y} : Set Y)
    have hS : IsClosed S := (isClosed_singleton (X := Y) (x := y)).preimage hg
    obtain ⟨z,hz⟩ := hsg y
    obtain ⟨x,hx,h⟩ := hS.isCompact.exists_isMinOn (show S.Nonempty from ⟨z,hz⟩) continuous_subtype_val.continuousOn
    exact ⟨x,hx,fun w hw => h hw⟩
  choose a ha hleast using hmin
  have ham : Measurable (fun y => (a y : ℝ)) := by
    apply measurable_of_Iic
    intro t
    have he : (fun y => (a y : ℝ)) ⁻¹' Iic t = g '' ((Subtype.val : cantorSet → ℝ) ⁻¹' Iic t) := by
      ext y
      constructor
      · intro hy
        exact ⟨a y,hy,ha y⟩
      · rintro ⟨x,hx,hxy⟩
        exact (hleast y x hxy).trans hx
    rw [he]
    exact (((isClosed_Iic.preimage continuous_subtype_val).isCompact.image hg).isClosed).measurableSet
  have hma : Measurable a := ham.subtype_mk
  exact ⟨q ∘ a,hq.measurable.comp hma,ha⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter Topology
open scoped Topology

noncomputable section

variable {G V : Type*} [Group G] [MetricSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace V] [T2Space V] [MeasurableSpace V] [BorelSpace V] [MulAction G V] [ContinuousSMul G V]

/-- The continuous compact action admits a Borel choice of an element
transporting a specified base point to each point of its orbit. -/
theorem exists_orbit_transporter (v : V) :
    ∃ b : V → G, Measurable b ∧ ∀ w ∈ MulAction.orbit G v, b w • v = w := by
  let O := MulAction.orbit G v
  let p : G → O := fun g => ⟨g • v,MulAction.mem_orbit v g⟩
  have hp : Continuous p := (continuous_id.smul continuous_const).subtype_mk _
  have hs : Surjective p := by
    rintro ⟨w,g,rfl⟩
    exact ⟨g,rfl⟩
  have hclosed : IsClosed O := (isCompact_range (continuous_id.smul (continuous_const (y := v)))).isClosed
  obtain ⟨s,hsm,hsp⟩ := exists_borel_section_of_compact hp hs
  obtain ⟨r,hr,hid⟩ := (MeasurableEmbedding.subtype_coe hclosed.measurableSet).exists_measurable_extend
    (measurable_id : Measurable (id : O → O)) (fun _ => ⟨p 1⟩)
  refine ⟨s ∘ r,hsm.comp hr,?_⟩
  intro w hw
  have h : r w = ⟨w,hw⟩ := congrFun hid (⟨w,hw⟩ : O)
  exact congrArg Subtype.val ((hsp (r w)).trans h)

/-- An equivariant measurable family in an ergodic system belongs to a
single compact orbit a.e., with an actual Borel gauge. -/
theorem exists_ergodic_orbit_gauge [SecondCountableTopology V] [Nonempty V]
    {A : Type*} [MeasurableSpace A] {μ : Measure A} {S : A → A} (hS : Ergodic S μ)
    {u : A → V} (hu : Measurable u) (h : ∀ᵐ x ∂μ, u (S x) ∈ MulAction.orbit G (u x)) :
    ∃ v : V, ∃ b : A → G, Measurable b ∧ ∀ᵐ x ∂μ, u x = b x • v := by
  let : ProperSMul G V := properSMul_iff_continuousSMul_ultrafilter_tendsto_t2.mpr
    ⟨inferInstance,fun F _ _ _ => ⟨(F.map Prod.fst).lim,(F.map Prod.fst).le_nhds_lim⟩⟩
  let Q := Quotient (MulAction.orbitRel G V)
  let : SecondCountableTopology Q := ContinuousConstSMul.secondCountableTopology
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let π : V → Q := Quotient.mk _
  let : Nonempty Q := ⟨π (Classical.choice (inferInstance : Nonempty V))⟩
  have hπ : Continuous π := continuous_quot_mk
  have hInv : (π ∘ u) ∘ S =ᵐ[μ] π ∘ u := h.mono fun _ hx => Quotient.sound hx
  obtain ⟨q,hq⟩ := hS.ae_eq_const_of_ae_eq_comp₀ (hπ.measurable.comp hu).nullMeasurable hInv
  obtain ⟨v,rfl⟩ := Quotient.exists_rep q
  obtain ⟨b,hb,hbv⟩ := exists_orbit_transporter (G := G) v
  refine ⟨v,b ∘ u,hb.comp hu,?_⟩
  filter_upwards [hq] with x hx
  exact (hbv _ (Quotient.exact hx)).symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory MeasureTheory.Measure TopologicalSpace Set Function Filter
open scoped ENNReal

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Haar probability with normalization on the entire compact group. -/
def compactHaarProbability : Measure G :=
  haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts G)

instance : IsProbabilityMeasure (compactHaarProbability G) := ⟨haarMeasure_self⟩

instance : IsHaarMeasure (compactHaarProbability G) := by
  unfold compactHaarProbability
  infer_instance

/-- Right translations preserve the same normalization, so compact Haar
probability is bi-invariant. -/
instance : IsMulRightInvariant (compactHaarProbability G) where
  map_mul_right_eq_self g := by
    let ν := compactHaarProbability G
    let : IsProbabilityMeasure (ν.map (· * g)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_mul_const g).aemeasurable).mpr inferInstance
    exact isHaarMeasure_eq_of_isProbabilityMeasure (ν.map (· * g)) ν

variable {G} {V : Type*} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology G] [SecondCountableTopology V] [MulAction G V] [ContinuousSMul G V]

omit [SecondCountableTopology G] in
/-- An invariant probability supported on a single orbit is the exact
pushforward of normalized Haar along that orbit, with arbitrary stabilizer. -/
theorem eq_haar_orbit_of_invariant (ν : Measure V) [IsProbabilityMeasure ν] (v : V)
    (hs : ∀ᵐ x ∂ν, x ∈ MulAction.orbit G v)
    (hi : ∀ g : G, ν.map (fun x : V => g • x) = ν) :
    ν = (compactHaarProbability G).map (fun g : G => g • v) := by
  let H := compactHaarProbability G
  have hsm : Measurable (fun z : G × V => z.1 • z.2) := continuous_smul.measurable
  have hv (w : V) : Measurable (fun g : G => g • w) := (continuous_id.smul continuous_const).measurable
  have hg (g : G) : Measurable (fun w : V => g • w) := (continuous_const_smul g).measurable
  ext s ht
  let A : Set (G × V) := (fun z : G × V => z.1 • z.2) ⁻¹' s
  have hA : MeasurableSet A := hsm ht
  have hfirst (g : G) : ν (Prod.mk g ⁻¹' A) = ν s := by
    change ν ((fun w : V => g • w) ⁻¹' s) = ν s
    rw [←Measure.map_apply (hg g) ht,hi g]
  have hsec : ∀ᵐ x ∂ν, H ((fun g : G => (g,x)) ⁻¹' A) = (H.map (fun g : G => g • v)) s := by
    filter_upwards [hs] with x hx
    obtain ⟨u,rfl⟩ := hx
    change H ((fun g : G => g • (u • v)) ⁻¹' s) = _
    have hmul : (fun g : G => g • (u • v)) = (fun g : G => g • v) ∘ (fun g : G => g*u) :=
      funext fun g => (mul_smul g u v).symm
    rw [←Measure.map_apply (hv (u • v)) ht,hmul,←Measure.map_map (hv v) (measurable_mul_const u),map_mul_right_eq_self]
  calc
    ν s = (H.prod ν) A := by rw [Measure.prod_apply hA]; simp [hfirst]
    _ = _ := by rw [Measure.prod_apply_symm hA,lintegral_congr_ae hsec]; simp [H]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Set Filter
open scoped Topology

noncomputable section

variable {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Continuous circle characters separate each nonidentity point of a compact
metrizable abelian group. Translation of the distance to the identity gives
a moved vector in the strongly continuous Haar representation. -/
theorem compact_character_separates {g : G} (hg : g ≠ 1) :
    ∃ χ : ContinuousMonoidHom G Circle, χ g ≠ 1 := by
  borelize G
  let ν := compactHaarProbability G
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let U (s : G) : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν := Lp.compMeasurePreservingₗᵢ ℂ (s*·) (measurePreserving_mul_left ν s)
  have hu (s : G) (v : Lp ℂ 2 ν) : U s v = DomMulAct.mk s • v := rfl
  have hc (v : Lp ℂ 2 ν) : Continuous fun s => U s v := DomMulAct.continuous_mk.smul continuous_const
  have hm (s t : G) (v : Lp ℂ 2 ν) : U (s*t) v = U s (U t v) := by
    have he : (fun x : G => (s*t)*x) = (t*·) ∘ (s*·) := by funext x; dsimp; ac_rfl
    change Lp.compMeasurePreserving (fun x => (s*t)*x) _ v =
      Lp.compMeasurePreserving (s*·) _ (Lp.compMeasurePreserving (t*·) _ v)
    simpa only [←he] using Lp.compMeasurePreserving_comp_apply v
      (measurePreserving_mul_left ν t) (measurePreserving_mul_left ν s)
  let f : C(G,ℂ) := ⟨fun s => (dist s 1 : ℝ),Complex.continuous_ofReal.comp (continuous_id.dist continuous_const)⟩
  let v := ContinuousMap.toLp 2 ν ℂ f
  have hv : U g v ≠ v := by
    intro h
    have hf : (v : G → ℂ) =ᵐ[ν] f := ContinuousMap.coeFn_toLp ν f
    have ht := DomMulAct.smul_Lp_ae_eq (DomMulAct.mk g) v
    change (U g v : G → ℂ) =ᵐ[ν] fun x => v (g*x) at ht
    rw [h] at ht
    have he : (fun x => f (g*x)) =ᵐ[ν] f :=
      (((measurePreserving_mul_left ν g).quasiMeasurePreserving.ae_eq_comp hf).symm.trans ht.symm).trans hf
    have hpt := congrFun (Measure.eq_of_ae_eq he (f.continuous.comp (continuous_const.mul continuous_id)) f.continuous) 1
    have hdist : (dist g 1 : ℝ) = 0 := Complex.ofReal_injective (by simpa [f] using hpt)
    exact hg (dist_eq_zero.mp hdist)
  obtain ⟨χ,hχ,hn⟩ := character_of_compact_unitary_displacement ν U
    (fun v => by simp [hu,DomMulAct.mk_one]) hm hc hv
  exact ⟨⟨χ,hχ⟩,hn⟩

/-- Every identity neighborhood contains the kernel of finitely many circle
coordinates. Compactness gives a single finite set for the entire complement. -/
theorem finite_character_kernel_mem_nhds {V : Set G} (hV : V ∈ 𝓝 1) :
    ∃ F : Finset (ContinuousMonoidHom G Circle),
      ∀ x : G, (∀ χ ∈ F, χ x = 1) → x ∈ V := by
  classical
  obtain ⟨O,hOV,ho,h1⟩ := mem_nhds_iff.mp hV
  let D (χ : ContinuousMonoidHom G Circle) : Set G := {x | χ x ≠ 1}
  have hcover : Oᶜ ⊆ ⋃ χ, D χ := by
    intro x hx
    obtain ⟨χ,hχ⟩ := compact_character_separates (g := x) (fun h => hx (h ▸ h1))
    exact mem_iUnion.mpr ⟨χ,hχ⟩
  obtain ⟨F,hF⟩ := ho.isClosed_compl.isCompact.elim_finite_subcover D
    (fun χ => isOpen_ne_fun χ.continuous continuous_const) hcover
  refine ⟨F,fun x hx => hOV ?_⟩
  by_contra h
  obtain ⟨χ,hm⟩ := mem_iUnion.mp (hF h)
  obtain ⟨hχ,hx'⟩ := mem_iUnion.mp hm
  exact hx' (hx χ hχ)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function

noncomputable section

variable {G K U : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [CommGroup U] [MetricSpace U] [IsTopologicalGroup U] [CompactSpace U]

/-- All weighted vertical translations belong to the closed symmetries of a
powered pair law whenever the terminal fiber is generated densely by
the algebraic last layer. The point stabilizer may be nondiscrete. -/
theorem powered_central_fiber_symmetry (Λ : Subgroup G) [CompactSpace (G ⧸ Λ)]
    (b : G →* K) (hb : Continuous b) (hker : b.ker = horizontalStabilizerClosure Λ)
    (S : Subgroup (G × G)) [SigmaCompactSpace S] (p q : ℕ) (a : G)
    (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤) (hat : (a^p,a^q) ∈ S)
    (him : S.map (b.prodMap b) = ((powMonoidHom p : K →* K).prod (powMonoidHom q)).range)
    (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥)
    (θ : (⊤ : Subgroup G).lowerCentralSeries n →* U) (hθ : Continuous θ) (hd : DenseRange θ)
    (hΛ : ∀ d : (⊤ : Subgroup G).lowerCentralSeries n, d.val ∈ Λ → θ d = 1)
    (A : Subgroup (U × U)) (hA : IsClosed (A : Set (U × U)))
    (hS : ∀ d e : (⊤ : Subgroup G).lowerCentralSeries n, (d.val,e.val) ∈ S → (θ d,θ e) ∈ A) :
    ∀ u : U, (u^(p^(n+1)),u^(q^(n+1))) ∈ A := by
  let : IsClosed (A : Set (U × U)) := hA
  let Q := (U × U) ⧸ A
  let : MetricSpace Q := TopologicalSpace.metrizableSpaceMetric _
  let π : ContinuousMonoidHom (U × U) Q := ⟨QuotientGroup.mk' A,QuotientGroup.continuous_mk⟩
  intro u
  apply hd.induction_on u (p := fun u => (u^(p^(n+1)),u^(q^(n+1))) ∈ A)
    (hA.preimage ((continuous_id.pow _).prodMk (continuous_id.pow _)))
  intro v
  by_contra h
  obtain ⟨χ,hχ⟩ := compact_character_separates (g := π ((θ v)^(p^(n+1)),(θ v)^(q^(n+1))))
    (fun he => h ((QuotientGroup.eq_one_iff _).mp he))
  let χ' := χ.comp π
  let ψ := (χ'.toMonoidHom.comp (MonoidHom.inl U U)).comp θ
  let ξ := (χ'.toMonoidHom.comp (MonoidHom.inr U U)).comp θ
  have hprod (x y : U) : χ' (x,y) = χ' (x,1)*χ' (1,y) := by
    rw [←map_mul]; simp
  have hv := terminal_character_relation_of_horizontal_image Λ b hb hker S p q a hg hat him n hn ψ ξ
    (χ'.continuous.comp (hθ.prodMk continuous_const)) (χ'.continuous.comp (continuous_const.prodMk hθ))
    (fun d hd => by change χ' (θ d,1) = 1; rw [hΛ d hd]; exact χ'.map_one)
    (fun d hd => by change χ' (1,θ d) = 1; rw [hΛ d hd]; exact χ'.map_one) (by
      intro d e hde
      change χ' (θ d,1)*χ' (1,θ e) = 1
      rw [←hprod]
      change χ (π (θ d,θ e)) = 1
      rw [show π (θ d,θ e) = 1 from (QuotientGroup.eq_one_iff _).mpr (hS d e hde),map_one]) v
  apply hχ
  change χ' ((θ v)^(p^(n+1)),(θ v)^(q^(n+1))) = 1
  rw [hprod]
  have h₁ := map_pow (χ'.toMonoidHom.comp (MonoidHom.inl U U)) (θ v) (p^(n+1))
  have h₂ := map_pow (χ'.toMonoidHom.comp (MonoidHom.inr U U)) (θ v) (q^(n+1))
  exact ((congrArg₂ (·*·) h₁ h₂).trans hv)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory MeasurableSpace Set Function Filter Topology TopologicalSpace
open scoped ENNReal Topology

noncomputable section

variable {V : Type*} [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]

omit [CompactSpace V] in
/-- Evaluation of probability at every Borel event is measurable for the
weak topology. Open events are lower semicontinuous by Portmanteau. -/
theorem weak_measurable_toMeasure :
    @Measurable (ProbabilityMeasure V) (Measure V) (borel _) _ ProbabilityMeasure.toMeasure := by
  let : MeasurableSpace (ProbabilityMeasure V) := borel _
  let : BorelSpace (ProbabilityMeasure V) := ⟨rfl⟩
  let (ν : ProbabilityMeasure V) : IsProbabilityMeasure ν.toMeasure := ν.property
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := {s : Set V | IsOpen s})
    BorelSpace.measurable_eq isPiSystem_isOpen
  intro s hs
  apply LowerSemicontinuous.measurable
  intro ν
  apply lowerSemicontinuousAt_iff_le_liminf.mpr
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (μs := id) tendsto_id hs

/-- On a compact metric space the probability kernel and the weak topology
give identical Borel structures on probability measures. The reverse direction
uses the Borel embedding by a countable determining family of events. -/
theorem compactProbability_borelSpace : BorelSpace (ProbabilityMeasure V) := by
  let code (ν : ProbabilityMeasure V) (s : Finset ℕ) := ν.toMeasure (lawTest V s)
  have hcanon : Measurable code := Measurable.of_eval fun s =>
    (Measure.measurable_coe (measurableSet_lawTest s)).comp measurable_subtype_coe
  have hinj : Injective code := by
    intro ν ξ he
    apply Subtype.ext
    change ν.toMeasure = ξ.toMeasure
    apply ext_of_generate_finite _ generateFrom_lawTest isPiSystem_lawTest _ (by simp)
    rintro _ ⟨s,rfl⟩
    exact congrFun he s
  have hweak := weak_measurable_toMeasure (V := V)
  have hemb : @MeasurableEmbedding (ProbabilityMeasure V) (Finset ℕ → ℝ≥0∞) (borel _) _ code := by
    let : MeasurableSpace (ProbabilityMeasure V) := borel _
    let : BorelSpace (ProbabilityMeasure V) := ⟨rfl⟩
    let : MetricSpace (ProbabilityMeasure V) := TopologicalSpace.metrizableSpaceMetric _
    have hcode : Measurable code := Measurable.of_eval fun s =>
      (Measure.measurable_coe (measurableSet_lawTest s)).comp hweak
    exact hcode.measurableEmbedding hinj
  constructor
  apply le_antisymm
  · exact hweak.comap_le
  · have hi : @Measurable (ProbabilityMeasure V) (ProbabilityMeasure V) _ (borel _) id :=
      (@MeasurableEmbedding.measurable_comp_iff (ProbabilityMeasure V) (ProbabilityMeasure V) (Finset ℕ → ℝ≥0∞) _ (borel _) _ id code hemb).mp hcanon
    exact hi

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Function Filter TopologicalSpace

noncomputable section

variable {G V : Type*} [Group G] [MetricSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V] [MulAction G V] [ContinuousSMul G V]

/-- A compact group acts on probability measures by the true pushforward. -/
abbrev probabilityPushAction : MulAction G (ProbabilityMeasure V) where
  smul g ν := ν.map (fun v : V => g • v)
  one_smul ν := by
    apply Subtype.ext
    change Measure.map (fun v : V => (1:G) • v) ν.toMeasure = ν.toMeasure
    rw [show (fun v : V => (1:G) • v) = id from funext fun v => one_smul G v,Measure.map_id]
  mul_smul g h ν := by
    apply Subtype.ext
    change Measure.map _ ν.toMeasure = Measure.map _ (Measure.map _ ν.toMeasure)
    rw [Measure.map_map (continuous_const_smul g).measurable (continuous_const_smul h).measurable]
    simp only [mul_smul,Function.comp_def]

local instance : MulAction G (ProbabilityMeasure V) := probabilityPushAction

/-- Joint continuity follows by writing the translate of a law as the image
of the product of a Dirac mass and that law under the continuous action. -/
theorem continuous_probabilityPushAction : ContinuousSMul G (ProbabilityMeasure V) := by
  constructor
  have hact : Continuous (fun z : G × V => z.1 • z.2) := continuous_smul
  have hp : Continuous (fun z : G × ProbabilityMeasure V => (diracProba z.1).prod z.2) :=
    ProbabilityMeasure.continuous_prod.comp ((continuous_diracProba.comp continuous_fst).prodMk continuous_snd)
  have h := (ProbabilityMeasure.continuous_map hact).comp hp
  convert h using 1
  funext z
  apply Subtype.ext
  change Measure.map (fun v => z.1 • v) z.2.toMeasure = Measure.map _ ((Measure.dirac z.1).prod z.2.toMeasure)
  rw [Measure.dirac_prod,Measure.map_map hact.measurable measurable_prodMk_left]
  rfl

/-- The first orbit reduction for an actual conditional kernel. An ergodic
base and covariance imply a fixed reference law and a Borel group gauge. -/
theorem exists_ergodic_kernel_gauge [Nonempty V] {Y : Type*} [MeasurableSpace Y]
    {η : Measure Y} {S : Y → Y} (hS : Ergodic S η) (Q : Kernel Y V) [IsMarkovKernel Q]
    (h : ∀ᵐ y ∂η, ∃ g : G, Q (S y) = (Q y).map (fun v : V => g • v)) :
    ∃ ν : ProbabilityMeasure V, ∃ b : Y → G, Measurable b ∧
      ∀ᵐ y ∂η, Q y = ν.toMeasure.map (fun v : V => b y • v) := by
  let : BorelSpace (ProbabilityMeasure V) := compactProbability_borelSpace
  let : MetricSpace (ProbabilityMeasure V) := TopologicalSpace.metrizableSpaceMetric _
  let : ContinuousSMul G (ProbabilityMeasure V) := continuous_probabilityPushAction
  let : Nonempty (ProbabilityMeasure V) := ⟨diracProba (Classical.choice (inferInstance : Nonempty V))⟩
  let w (y : Y) : ProbabilityMeasure V := ⟨Q y,inferInstance⟩
  have hw : Measurable w := Q.measurable.subtype_mk
  have ho : ∀ᵐ y ∂η, w (S y) ∈ MulAction.orbit G (w y) := by
    filter_upwards [h] with y hy
    obtain ⟨g,hg⟩ := hy
    exact ⟨g,Subtype.ext hg.symm⟩
  obtain ⟨ν,b,hb,he⟩ := exists_ergodic_orbit_gauge hS hw ho
  exact ⟨ν,b,hb,he.mono fun y hy => congrArg ProbabilityMeasure.toMeasure hy⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set MeasureTheory

noncomputable section

/-- Independent coordinate actions of a product group on a product space. -/
abbrev independentPairAction (G X : Type*) [Group G] [MulAction G X] :
    MulAction (G × G) (X × X) where
  smul g x := (g.1 • x.1,g.2 • x.2)
  one_smul x := Prod.ext (one_smul G x.1) (one_smul G x.2)
  mul_smul g h x := Prod.ext (mul_smul g.1 h.1 x.1) (mul_smul g.2 h.2 x.2)

theorem continuous_independentPairAction (G X : Type*) [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    letI := independentPairAction G X
    ContinuousSMul (G × G) (X × X) := by
  let _ := independentPairAction G X
  exact ⟨((continuous_fst.comp continuous_fst).smul (continuous_fst.comp continuous_snd)).prodMk
    ((continuous_snd.comp continuous_fst).smul (continuous_snd.comp continuous_snd))⟩

variable {G K U X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [CommGroup U] [MetricSpace U] [IsTopologicalGroup U] [CompactSpace U]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [MulAction U X] [ContinuousSMul U X]

/-- A homogeneous powered pair law has all weighted compact vertical translations
as its actual measure-preserving symmetries. -/
theorem powered_pair_law_preserves_central_fiber (Λ : Subgroup G) [CompactSpace (G ⧸ Λ)]
    (b : G →* K) (hb : Continuous b) (hker : b.ker = horizontalStabilizerClosure Λ)
    (S : Subgroup (G × G)) [SigmaCompactSpace S] (p q : ℕ) (a : G)
    (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤) (hat : (a^p,a^q) ∈ S)
    (him : S.map (b.prodMap b) = ((powMonoidHom p : K →* K).prod (powMonoidHom q)).range)
    (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥)
    (θ : (⊤ : Subgroup G).lowerCentralSeries n →* U) (hθ : Continuous θ) (hd : DenseRange θ)
    (hΛ : ∀ d : (⊤ : Subgroup G).lowerCentralSeries n, d.val ∈ Λ → θ d = 1)
    (μ : ProbabilityMeasure (X × X))
    (hs : ∀ d e : (⊤ : Subgroup G).lowerCentralSeries n, (d.val,e.val) ∈ S →
      MeasurePreserving (fun x : X × X => (θ d • x.1,θ e • x.2)) μ.toMeasure μ.toMeasure) :
    ∀ u : U, MeasurePreserving (fun x : X × X => (u^(p^(n+1)) • x.1,u^(q^(n+1)) • x.2)) μ.toMeasure μ.toMeasure := by
  borelize U
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric _
  let _ := independentPairAction U X
  let _ := continuous_independentPairAction U X
  let _ : MulAction (U × U) (ProbabilityMeasure (X × X)) := probabilityPushAction
  let _ : ContinuousSMul (U × U) (ProbabilityMeasure (X × X)) := continuous_probabilityPushAction
  let A := MulAction.stabilizer (U × U) μ
  have hA : IsClosed (A : Set (U × U)) := isClosed_eq (continuous_id.smul continuous_const) continuous_const
  have hm (u : U × U) : u ∈ A ↔ MeasurePreserving (fun x : X × X => (u.1 • x.1,u.2 • x.2)) μ.toMeasure μ.toMeasure :=
    ⟨fun h => ⟨(continuous_const_smul u : Continuous (fun x : X × X => u • x)).measurable,
      congrArg ProbabilityMeasure.toMeasure h⟩,fun h => ProbabilityMeasure.toMeasure_injective h.map_eq⟩
  intro u
  exact (hm _).mp (powered_central_fiber_symmetry Λ b hb hker S p q a hg hat him n hn θ hθ hd hΛ A hA
    (fun d e h => (hm _).mpr (hs d e h)) u)

end

end OddLogChowla

end
