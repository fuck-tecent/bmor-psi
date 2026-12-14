import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSmallCentralSection
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofVerticalPhaseSubgroups
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMarkedCubeAxes
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCommonParallelBlockLift
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMeasurableClosedFiberSelection

section

namespace OddLogChowla

open MeasureTheory Function Filter Set
open scoped Topology Pointwise

noncomputable section

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsTopologicalGroup G] in

theorem haar_positive_quasi_transfers (m : Measure G) [m.IsHaarMeasure]
    (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ) (k : ℕ) (q : G × X → Circle) (hq : Measurable q)
    (ht : ∀ᵐ g ∂m, HasCubePhase T (k+2) (fun x => q (g,x))) :
    ∃ A : Set G, MeasurableSet A ∧ 0 < m A ∧ m A ≠ ⊤ ∧
      ∀ g ∈ A, ∀ h ∈ A, ∃ (c : Circle) (b : X → Circle), Measurable b ∧
      ∀ᵐ x ∂μ, q (g,x)/q (h,x) = c*(b (T.shift 1 x)/b x) := by
  obtain ⟨K,hK,h1⟩ := exists_compact_mem_nhds (1 : G)
  have hkM := hK.isClosed.measurableSet
  have hk0 : 0 < m K := m.measure_pos_of_mem_nhds h1
  have hkfin : m K ≠ ⊤ := hK.measure_ne_top
  let σ := (m K)⁻¹ • m.restrict K
  let : IsProbabilityMeasure σ := ⟨by
    change ((m K)⁻¹ • m.restrict K) univ = 1
    rw [smul_apply,Measure.restrict_apply_univ,smul_eq_mul,ENNReal.inv_mul_cancel hk0.ne' hkfin]⟩
  have hσ : σ ≪ m := Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict
  obtain ⟨B,hB,hpos,hpair⟩ := positive_quasi_family_of_ae_type k T hE σ q hq (ht.filter_mono hσ.ae_le)
  have hpos' : 0 < m (B ∩ K) := by
    apply pos_iff_ne_zero.mpr
    intro hzero
    apply hpos
    change ((m K)⁻¹ • m.restrict K) B = 0
    rw [smul_apply,Measure.restrict_apply hB,hzero,smul_zero]
  refine ⟨B ∩ K,hB.inter hkM,hpos',((measure_mono inter_subset_right).trans_lt hK.measure_lt_top).ne,?_⟩
  intro g hg h hh
  exact (hasCubePhase_one_iff_quasi T hE _ ((hq.comp measurable_prodMk_left).div (hq.comp measurable_prodMk_left))).mp
    (hpair g hg.1 h hh.1)

/-- Steinhaus gives openness for the actual liftable subgroup once the
quasi-coboundary transfers put the corresponding group quotients in it. -/
theorem isOpen_of_quasi_transfer_quotients (m : Measure G) [m.IsHaarMeasure] [m.InnerRegularCompactLTTop]
    (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ) (k : ℕ) (q : G × X → Circle) (hq : Measurable q)
    (ht : ∀ᵐ g ∂m, HasCubePhase T (k+2) (fun x => q (g,x))) (H : Subgroup G)
    (hH : ∀ (g h : G) (c : Circle) (b : X → Circle), Measurable b →
      (∀ᵐ x ∂μ, q (g,x)/q (h,x) = c*(b (T.shift 1 x)/b x)) → g/h ∈ H) :
    IsOpen (H : Set G) := by
  obtain ⟨A,hA,hpos,hfin,hpair⟩ := haar_positive_quasi_transfers m T hE k q hq ht
  apply Subgroup.isOpen_of_mem_nhds H (g := (1:G))
  apply mem_of_superset (Measure.div_mem_nhds_one_of_haar_pos_ne_top m A hA hpos hfin)
  rintro _ ⟨g,hg,h,hh,rfl⟩
  obtain ⟨c,b,hb,he⟩ := hpair g hg h hh
  exact hH g h c b hb he

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {G X : Type*} [Group G] [TopologicalSpace G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- On a single positive Haar set of parameters, every quotient has one
Borel multiplier giving the stationary defect on every eligible positive
dimensional face. Representatives of the group action may obey the
multiplication law only in the measure algebra. -/
theorem positive_quotient_face_transfers (m : Measure G) [m.IsHaarMeasure]
    (T : StationaryIntAction X μ) (hE : Ergodic (T.shift 1) μ) (k : ℕ) (q : G × X → Circle) (hq : Measurable q)
    (ht : ∀ᵐ g ∂m, HasCubePhase T (k+2) (fun x => q (g,x))) (A : MeasuredGroupRepresentatives G X μ) :
    ∃ E : Set G, MeasurableSet E ∧ 0 < m E ∧ m E ≠ ⊤ ∧ ∀ g ∈ E, ∀ h ∈ E,
      ∃ b : X → Circle, Measurable b ∧ ∀ (n j : ℕ) (F : (fullCubeCoordinates (n+1+j) T).cube.Space → Circle),
        Measurable F → HasFaceDisplacementBoundary T (n+1) j F (A.act g) (fun x => q (g,x)) →
        HasFaceDisplacementBoundary T (n+1) j F (A.act h) (fun x => q (h,x)) →
        PullsBackInvariants (fullCubeCoordinates (n+1+j) T).cube.diagonal (cubeBlockMap T (n+1) (A.act h⁻¹) j) →
        let D := (fullCubeCoordinates (n+1+j) T).cube.diagonal
        let K (z : (fullCubeCoordinates (n+1+j) T).cube.Space) :=
          (F (cubeBlockMap T (n+1) (A.act (g/h)) j z)/F z)/circleCubeMode T (n+1) b (cubeBlockProjection T (n+1) j z)
        K ∘ D.shift 1 =ᵐ[(fullCubeCoordinates (n+1+j) T).cube.measure] K := by
  obtain ⟨E,hE₁,hE₂,hE₃,hpair⟩ := haar_positive_quasi_transfers m T hE k q hq ht
  refine ⟨E,hE₁,hE₂,hE₃,?_⟩
  intro g hg h hh
  obtain ⟨c,b,hb,he⟩ := hpair g hg h hh
  let v := A.act h⁻¹
  refine ⟨b ∘ v,hb.comp (A.preserves h⁻¹).measurable,?_⟩
  intro n j F hF h₁ h₂ hI
  let d := n+1
  let P := (fullCubeCoordinates (d+j) T).cube
  let B (u : X → X) := cubeBlockMap T d u j
  let w (z : P.Space) := circleCubeMode T d (b ∘ v) (cubeBlockProjection T d j z)
  have hi : A.act h ∘ v =ᵐ[μ] id := (A.mul_ae h h⁻¹).symm.trans (by rw [mul_inv_cancel]; exact A.one_ae)
  have hJ := pairFaceDefect_invariant T n j F (A.act g) (A.act h) _ _ b c h₁ h₂ he
  have hK := quotient_face_defect_invariant T d j F hF (A.act g) (A.act h) v (A.preserves g).measurable
    (A.preserves h).measurable hi b hb hI hJ
  have hquot : A.act (g/h) =ᵐ[μ] A.act g ∘ v := by rw [div_eq_mul_inv]; exact A.mul_ae g h⁻¹
  have hB := cubeBlockMap_congr_ae T d j hquot
  have hval : (fun z : P.Space => (F (B (A.act (g/h)) z)/F z)/w z) =ᵐ[P.measure]
      (fun z => (F (B (A.act g ∘ v) z)/F z)/w z) :=
    hB.mono fun z hz => congrArg (fun y => (F y/F z)/w z) hz
  exact ((P.diagonal.preserves 1).quasiMeasurePreserving.ae_eq_comp hval).trans (hK.trans hval.symm)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set
open scoped Topology Pointwise

noncomputable section

variable {I X ι : Type*} [MeasurableSpace I] [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- Finite families of character cocycles share a single set of mutually
quasi-cohomologous parameters inside any prescribed positive finite set. -/
theorem finite_quasi_transfers_inside (m : Measure I) (T : StationaryIntAction X μ)
    (hE : Ergodic (T.shift 1) μ) (k : ℕ) (q : ι → I × X → Circle) (hq : ∀ i, Measurable (q i))
    (ht : ∀ i, ∀ᵐ g ∂m, HasCubePhase T (k+2) (fun x => q i (g,x))) (s : Finset ι)
    {K : Set I} (hK : MeasurableSet K) (hpos : 0 < m K) (hfin : m K ≠ ⊤) :
    ∃ E ⊆ K, MeasurableSet E ∧ 0 < m E ∧ ∀ g ∈ E, ∀ h ∈ E, ∀ i ∈ s,
      HasCubePhase T 1 (fun x => q i (g,x)/q i (h,x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨K,Subset.rfl,hK,hpos,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨L,hLK,hL,hLpos,hpair⟩ := ih
    have hLfin := ((measure_mono hLK).trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
    let σ := (m L)⁻¹ • m.restrict L
    let _ : IsProbabilityMeasure σ := ⟨by
      change ((m L)⁻¹ • m.restrict L) univ = 1
      rw [smul_apply,Measure.restrict_apply_univ,smul_eq_mul,ENNReal.inv_mul_cancel hLpos.ne' hLfin]⟩
    have hσ : σ ≪ m := Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict
    obtain ⟨B,hB,hBpos,hBp⟩ := positive_quasi_family_of_ae_type k T hE σ (q i) (hq i) ((ht i).filter_mono hσ.ae_le)
    refine ⟨B ∩ L,inter_subset_right.trans hLK,hB.inter hL,?_,?_⟩
    · apply pos_iff_ne_zero.mpr
      intro hz
      apply hBpos
      change ((m L)⁻¹ • m.restrict L) B = 0
      rw [smul_apply,Measure.restrict_apply hB,hz,smul_zero]
    · intro g hg h hh j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hBp g hg.1 h hh.1
      · exact hpair g hg.2 h hh.2 j hj

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] in
/-- All torus coordinates have quasi-coboundary differences on the same
positive Haar set, with one Borel torus-valued witness for each pair. -/
theorem common_torus_quasi_transfers [Fintype ι] (m : Measure G) [m.IsHaarMeasure] (T : StationaryIntAction X μ)
    (hE : Ergodic (T.shift 1) μ) (k : ℕ) (q : G × X → ι → Circle) (hq : Measurable q)
    (ht : ∀ i, ∀ᵐ g ∂m, HasCubePhase T (k+2) (fun x => q (g,x) i)) :
    ∃ E : Set G, MeasurableSet E ∧ 0 < m E ∧ m E ≠ ⊤ ∧ ∀ g ∈ E, ∀ h ∈ E,
      ∃ (c : ι → Circle) (b : X → ι → Circle), Measurable b ∧
        ∀ᵐ x ∂μ, q (g,x)/q (h,x) = c*(b (T.shift 1 x)/b x) := by
  classical
  obtain ⟨K,hK,hN⟩ := exists_compact_mem_nhds (1 : G)
  have hm (i : ι) : Measurable (fun z : G × X => q z i) := (measurable_pi_apply i).comp hq
  obtain ⟨E,hEK,hE₁,hE₂,hpair⟩ := finite_quasi_transfers_inside m T hE k _ hm ht Finset.univ
    hK.isClosed.measurableSet (m.measure_pos_of_mem_nhds hN) hK.measure_ne_top
  refine ⟨E,hE₁,hE₂,((measure_mono hEK).trans_lt hK.measure_lt_top).ne,?_⟩
  intro g hg h hh
  choose c b hb he using fun i => (hasCubePhase_one_iff_quasi T hE _
    (((hm i).comp measurable_prodMk_left).div ((hm i).comp measurable_prodMk_left))).mp (hpair g hg h hh i (Finset.mem_univ _))
  exact ⟨c,fun x i => b i x,Measurable.of_eval hb,(ae_all_iff.mpr he).mono fun _ hx => funext hx⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {Y W ι G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}
  {d : ℕ} {A : AbelianCornerCover d S R} (F : CriticalCubeTransfer A) [Fintype ι] [Group G]
  (e : A.Fiber ≃* (ι → Circle)) (he : Continuous e) (hi : Continuous e.symm)
  (M : MeasuredGroupRepresentatives G Y η)

omit [StandardBorelSpace Y] [IsProbabilityMeasure η] in
private theorem ae_inverse_motion (g : G) : M.act g ∘ M.act g⁻¹ =ᵐ[η] id :=
  (M.mul_ae g g⁻¹).symm.trans (by rw [mul_inv_cancel]; exact M.one_ae)

include he hi in
/-- Every quasi-cohomology collision of the corrected torus displacements
gives an actual lift of the quotient on the next larger face. -/
theorem CriticalCubeTransfer.exact_block_of_quasi_pair (n j : ℕ) (hs : n+1+(j+1) = d+1)
    (g h : G) (q r b : Y → ι → Circle) (c : ι → Circle) (hb : Measurable b)
    (hθ : ∀ᵐ y ∂η, q y/r y = c*(b (S.shift 1 y)/b y))
    (hg : ∀ i, HasFaceDisplacementBoundary S (n+1) (j+1) (fun z => e (F.atRank hs z) i) (M.act g) (fun y => q y i))
    (hh : ∀ i, HasFaceDisplacementBoundary S (n+1) (j+1) (fun z => e (F.atRank hs z) i) (M.act h) (fun y => r y i))
    (hN : let Q := (fullCubeCoordinates (n+1+(j+1)) S).cube
      ∀ t : G, MeasurePreserving (cubeBlockMap S (n+1) (M.act t) (j+1)) Q.measure Q.measure ∧
        PullsBackInvariants Q.diagonal (cubeBlockMap S (n+1) (M.act t) (j+1))) :
    let ht : n+2+j = d+1 := by omega
    ∃ B : Y → A.Fiber, Measurable B ∧ ∀ᵐ z ∂(fullCubeCoordinates (n+2+j) S).cube.measure,
      F.atRank ht (cubeBlockMap S (n+2) (M.act (g/h)) j z) = standardBlockMultiplier S (n+2) j B z*F.atRank ht z := by
  let Q := (fullCubeCoordinates (n+1+(j+1)) S).cube
  let V := M.act h⁻¹
  let B (y : Y) := e.symm (b (V y))
  let t := g/h
  let χ (i : ι) := (Pi.evalMonoidHom (fun _ : ι => Circle) i).comp e.toMonoidHom
  let V₀ (i : ι) (z : Q.Space) := χ i (F.atRank hs z)
  let K := F.blockDefect (n+1) (j+1) hs (M.act t) B
  have hV : Measurable V := (M.preserves h⁻¹).measurable
  have hB : Measurable B := hi.measurable.comp (hb.comp hV)
  have hχ (i : ι) : Measurable (χ i) := (measurable_pi_apply i).comp he.measurable
  have hquot : M.act t =ᵐ[η] M.act g ∘ V := by dsimp [t]; rw [div_eq_mul_inv]; exact M.mul_ae _ _
  have heq := cubeBlockMap_congr_ae S (n+1) (j+1) hquot
  have hK (i : ι) : (χ i ∘ K) ∘ Q.diagonal.shift 1 =ᵐ[Q.measure] χ i ∘ K := by
    let b₀ (y : Y) := b y i
    have hbm : Measurable b₀ := (measurable_pi_apply i).comp hb
    have hpair := pairFaceDefect_invariant S n (j+1) (V₀ i) (M.act g) (M.act h) (fun y => q y i) (fun y => r y i)
      b₀ (c i) (hg i) (hh i) (hθ.mono fun _ h => congrFun h i)
    have hstat := quotient_face_defect_invariant S (n+1) (j+1) (V₀ i) ((hχ i).comp (F.atRank_measurable hs))
      (M.act g) (M.act h) V (M.preserves g).measurable (M.preserves h).measurable (ae_inverse_motion M h)
      b₀ hbm (hN h⁻¹).2 hpair
    let J (z : Q.Space) := (V₀ i (cubeBlockMap S (n+1) (M.act g ∘ V) (j+1) z)/V₀ i z) /
      circleCubeMode S (n+1) (b₀ ∘ V) (cubeBlockProjection S (n+1) (j+1) z)
    have heJ : (χ i ∘ K) =ᵐ[Q.measure] J := by
      filter_upwards [heq] with z hz
      unfold comp K blockDefect J
      rw [hz,map_div,map_div]
      apply congrArg (fun x => V₀ i (cubeBlockMap S (n+1) (M.act g ∘ V) (j+1) z)/V₀ i z/x)
      unfold standardBlockMultiplier circleCubeMode
      rw [alternatingCubeHom_natural]
      apply congrArg (alternatingCubeHom (n+1))
      funext v
      exact congrFun (e.apply_symm_apply _) i
    exact ((Q.diagonal.preserves 1).quasiMeasurePreserving.ae_eq_comp heJ).trans (hstat.trans heJ.symm)
  have hstat : K ∘ Q.diagonal.shift 1 =ᵐ[Q.measure] K := (ae_all_iff.mpr hK).mono fun _ h =>
    e.injective (funext h)
  refine ⟨B,hB,F.exact_parallel_block (n+1) j hs (M.act t) (M.act t⁻¹) B (M.preserves t).measurable
    (M.preserves t⁻¹).measurable hB (ae_inverse_motion M t) (by simpa only [inv_inv] using ae_inverse_motion M t⁻¹) ?_ hstat⟩
  dsimp only
  intro w hw
  rcases Set.mem_insert_iff.mp hw with rfl | hw
  · exact hN t
  · exact (Set.mem_singleton_iff.mp hw).symm ▸ hN t⁻¹

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set
open scoped Topology Pointwise

noncomputable section

variable {Y W ι G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}
  {d : ℕ} {A : AbelianCornerCover d S R} (F : CriticalCubeTransfer A) [Fintype ι] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (e : A.Fiber ≃* (ι → Circle)) (he : Continuous e) (hi : Continuous e.symm) (M : MeasuredGroupRepresentatives G Y η)

include he hi in
/-- The actual image of the next exact block-lift group is open. The input
is a jointly Borel family of corrected displacements on the smaller face;
both the boundary and type identities may hold only almost surely in Haar. -/
theorem CriticalCubeTransfer.isOpen_blockLiftImage (m : Measure G) [m.IsHaarMeasure] [m.InnerRegularCompactLTTop]
    (hE : Ergodic (S.shift 1) η) (n j : ℕ) (hs : n+1+(j+1) = d+1)
    (q : G × Y → ι → Circle) (hq : Measurable q)
    (ht : ∀ i, ∀ᵐ g ∂m, HasCubePhase S (n+1) (fun y => q (g,y) i))
    (hD : ∀ᵐ g ∂m, ∀ i, HasFaceDisplacementBoundary S (n+1) (j+1)
      (fun z => e (F.atRank hs z) i) (M.act g) (fun y => q (g,y) i))
    (hN : let Q := (fullCubeCoordinates (n+1+(j+1)) S).cube
      ∀ g : G, MeasurePreserving (cubeBlockMap S (n+1) (M.act g) (j+1)) Q.measure Q.measure ∧
        PullsBackInvariants Q.diagonal (cubeBlockMap S (n+1) (M.act g) (j+1))) :
    let hl : n+2+j = d+1 := by omega
    IsOpen {g : G | F.HasBlockLift M (n+2) j hl g} := by
  classical
  have hl : n+2+j = d+1 := by omega
  have hB (g : G) := ((cubeBlock_normalizer_iff_parallel_fix S (n+1) j (M.preserves g).measurable (M.preserves g⁻¹).measurable
    ((M.mul_ae g g⁻¹).symm.trans (by rw [mul_inv_cancel]; exact M.one_ae))
    ((M.mul_ae g⁻¹ g).symm.trans (by rw [inv_mul_cancel]; exact M.one_ae))).mp ⟨hN g,hN g⁻¹⟩).1.1
  let I := F.blockLiftImage M (n+2) j hl hB
  change IsOpen (I : Set G)
  obtain ⟨E,h₁,h₂,h₃,hpair⟩ := common_torus_quasi_transfers m S hE n q hq
    (fun i => (ht i).mono fun _ h => hasCubePhase_succ_of_type S (n+1) h)
  obtain ⟨Z,hZ,hZm,hZ₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hD)
  have hμ : m (E ∩ Zᶜ) = m E := measure_inter_conull (by simpa only [compl_compl] using hZ₀)
  apply Subgroup.isOpen_of_mem_nhds I (g := (1:G))
  apply mem_of_superset (Measure.div_mem_nhds_one_of_haar_pos_ne_top m (E ∩ Zᶜ) (h₁.inter hZm.compl) (hμ.symm ▸ h₂) (hμ.symm ▸ h₃))
  rintro _ ⟨g,hg,h,hh,rfl⟩
  obtain ⟨c,b,hb,hθ⟩ := hpair g hg.1 h hh.1
  apply F.exact_block_of_quasi_pair e he hi M n j hs g h (fun y => q (g,y)) (fun y => q (h,y)) b c hb hθ _ _ hN
  · exact Classical.not_not.mp fun hn => hg.2 (hZ hn)
  · exact Classical.not_not.mp fun hn => hh.2 (hZ hn)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set
open scoped Topology

noncomputable section

variable {Y W ι G : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace W]
  {η : Measure Y} [IsProbabilityMeasure η] {ζ : Measure W} {S : StationaryIntAction Y η} {R : StationaryIntAction W ζ}
  {d : ℕ} {A : AbelianCornerCover d S R} (F : CriticalCubeTransfer A) [Fintype ι] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (e : A.Fiber ≃* (ι → Circle)) (he : Continuous e) (hi : Continuous e.symm) (M : MeasuredGroupRepresentatives G Y η)

include he hi in
/-- One full descent in HK 10.10. Measurable lifts of the commutators
on the smaller block give an open image of genuine lifts on the larger
block. The original signed-time transfer is used in both equations. -/
theorem CriticalCubeTransfer.open_lifts_of_commutator_phases (m : Measure G) [m.IsHaarMeasure] [m.InnerRegularCompactLTTop]
    (hE : Ergodic (S.shift 1) η) (n j : ℕ) (hs : n+1+(j+1) = d+1)
    (hM : Measurable (fun z : G × Y => M.act z.1 z.2)) (c : G → Y → Y)
    (hc : ∀ g : G, M.act g ∘ S.shift 1 =ᵐ[η] c g ∘ S.shift 1 ∘ M.act g)
    (ψ : G × Y → A.Fiber) (hψ : Measurable ψ)
    (hC : ∀ᵐ g ∂m, ∀ᵐ z ∂(fullCubeCoordinates (n+1+(j+1)) S).cube.measure,
      F.atRank hs (cubeBlockMap S (n+1) (c g) (j+1) z) =
        standardBlockMultiplier S (n+1) (j+1) (fun y => ψ (g,y)) z*F.atRank hs z)
    (hN : let Q := (fullCubeCoordinates (n+1+(j+1)) S).cube
      ∀ g : G, MeasurePreserving (cubeBlockMap S (n+1) (M.act g) (j+1)) Q.measure Q.measure ∧
        PullsBackInvariants Q.diagonal (cubeBlockMap S (n+1) (M.act g) (j+1))) :
    let hl : n+2+j = d+1 := by omega
    IsOpen {g : G | F.HasBlockLift M (n+2) j hl g} := by
  let s := n+1+(j+1)
  let ρ := A.cocycle.val 1
  let χ (i : ι) := (Pi.evalMonoidHom (fun _ : ι => Circle) i).comp e.toMonoidHom
  let f (i : ι) (z : (fullCubeCoordinates s S).cube.Space) := χ i (F.atRank hs z)
  let q (z : G × Y) := e (ψ (z.1,S.shift 1 (M.act z.1 z.2))*(ρ (M.act z.1 z.2)/ρ z.2))
  have hρ : Measurable ρ := A.cocycle.measurable 1
  have hq : Measurable q := he.measurable.comp ((hψ.comp (measurable_fst.prodMk ((S.preserves 1).measurable.comp hM))).mul
    ((hρ.comp hM).div (hρ.comp measurable_snd)))
  have hχ (i : ι) : Measurable (χ i) := (measurable_pi_apply i).comp he.measurable
  have ht (i : ι) : ∀ᵐ z ∂(fullCubeCoordinates s S).cube.measure,
      f i ((fullCubeCoordinates s S).cube.diagonal.shift 1 z) = circleCubeMode S s (χ i ∘ ρ) z*f i z := by
    filter_upwards [F.atRank_signed hs] with z hz
    have h := congrArg (χ i) (hz 1)
    rw [map_mul] at h
    exact h.trans (congrArg (· * f i z) (alternatingCubeHom_natural (χ i) s _))
  have H : ∀ᵐ g ∂m, ∀ i, HasCubePhase S (n+1) (fun y => q (g,y) i) ∧
      HasFaceDisplacementBoundary S (n+1) (j+1) (f i) (M.act g) (fun y => q (g,y) i) := by
    filter_upwards [hC] with g hg
    intro i
    let a := M.act g
    let p (y : Y) := χ i (ψ (g,y))
    have hp : Measurable p := (hχ i).comp (hψ.comp measurable_prodMk_left)
    have hq' : (fun y => q (g,y) i) = correctedDisplacement S a p (χ i ∘ ρ) := by
      funext y
      change χ i (_ * (_ / _)) = _
      rw [map_mul,map_div]; rfl
    have hC' : ∀ᵐ z ∂(fullCubeCoordinates s S).cube.measure,
        f i (cubeBlockMap S (n+1) (c g) (j+1) z) =
        circleCubeMode S (n+1) p (cubeBlockProjection S (n+1) (j+1) z)*f i z := by
      filter_upwards [hg] with z hz
      have h := congrArg (χ i) hz
      rw [map_mul] at h
      exact h.trans (congrArg (· * f i z) (alternatingCubeHom_natural (χ i) (n+1) _))
    rw [hq']
    exact ⟨correctedDisplacement_type S (n+1) (j+1) (M.preserves g).measurable (hc g) (hN g).1 _ _
      ((hχ i).comp hρ) hp (f i) ((hχ i).comp (F.atRank_measurable hs)) (ht i) hC',
      correctedDisplacement_block_boundary S (n+1) (j+1) (hc g) (hN g).1 _ _ (f i) (ht i) hC'⟩
  exact F.isOpen_blockLiftImage e he hi M m hE n j hs q hq (fun i => H.mono fun _ h => (h i).1)
    (H.mono fun _ h i => (h i).2) hN

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set
open scoped commutatorElement

noncomputable section

variable {X Z V G ι : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : StationaryIntAction X μ} [MeasurableSpace Z] [StandardBorelSpace Z] [MetricSpace Z] [CompactSpace Z] [BorelSpace Z]
  {ν : Measure Z} [IsProbabilityMeasure ν] {W : StationaryIntAction Z ν} [MeasurableSpace V] {ζ : Measure V}
  {R : StationaryIntAction V ζ} {d : ℕ} {A : AbelianCornerCover d T R} [Group G] [TopologicalSpace G] [PolishSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {M : MeasuredGroupRepresentatives G X μ} {B : MeasuredGroupRepresentatives G Z ν}
  (C : SpatialFaceLiftChart T W M B) (hB : Continuous (fun z : G × Z => B.act z.1 z.2))
  (F : CriticalCubeTransfer A) [Fintype ι] (e : A.Fiber ≃* (ι → Circle)) (he : Continuous e) (hi : Continuous e.symm)
  (hM : Measurable (fun z : G × X => M.act z.1 z.2)) (hface : HasClosedLayerFaces T M)
  (a : G) (ha : M.act a =ᵐ[μ] T.shift 1) (hE : Ergodic (T.shift 1) μ)

include C hB he hi hM hface ha hE in
/-- Descend one actual commutator layer. The section on the previous
layer is valid at every commutator, regardless of its Haar distribution. -/
theorem CriticalCubeTransfer.isOpen_lifts_from_next_layer {L : Type*} [Group L] [TopologicalSpace L] [PolishSpace L]
    [IsTopologicalGroup L] [LocallyCompactSpace L] [MeasurableSpace L] [BorelSpace L]
    (p : L →* G) (hp : Continuous p) (n j : ℕ) (hs : n+1+(j+1) = d+1)
    (hmem : ∀ l, p l ∈ closedLowerCentralLayer G j)
    (hprev : ∀ g ∈ closedLowerCentralLayer G (j+1), F.HasBlockLift M (n+1) (j+1) hs g) :
    let hl : n+2+j = d+1 := by omega
    IsOpen {l : L | F.HasBlockLift M (n+2) j hl (p l)} := by
  let K := closedLowerCentralLayer G (j+1)
  let _ : PolishSpace K := ((⊤ : Subgroup G).lowerCentralSeries (j+1)).isClosed_topologicalClosure.polishSpace
  let c (l : L) : K := ⟨⁅p l,a⁆,commutator_mem_closedLowerCentralLayer j (hmem l) a⟩
  have hc : Continuous c := (show Continuous (fun l : L => ⁅p l,a⁆) by
    simp only [commutatorElement_def]; exact ((hp.mul continuous_const).mul hp.inv).mul continuous_const).subtype_mk _
  let D := C.alongHom K.subtype
  have hD : Continuous (fun z : K × Z => (B.alongHom K.subtype).act z.1 z.2) :=
    hB.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hU (k : K) := (hface n (j+1) k.val k.property).2.1
  obtain ⟨_,ψ,hψ,hval⟩ := D.borel_block_lifts hD F e he hi (n+1) (j+1) hs hU
  let b (z : L × X) := ψ (c z.1,z.2)
  have hb : Measurable b := hψ.comp ((hc.measurable.comp measurable_fst).prodMk measurable_snd)
  have hMl : Measurable (fun z : L × X => (M.alongHom p).act z.1 z.2) :=
    hM.comp ((hp.measurable.comp measurable_fst).prodMk measurable_snd)
  apply F.open_lifts_of_commutator_phases e he hi (M.alongHom p) MeasureTheory.Measure.haar hE n j hs hMl
    (fun l => M.act (c l).val) (fun l => M.time_commutator_ae T a ha (p l)) b hb
  · exact ae_of_all _ fun l => hval (c l) (hprev _ (c l).property)
  · exact fun l => (hface (n+1) j (p l) (hmem l)).1

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Function Filter Set

noncomputable section

variable {X Z V G ι : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : StationaryIntAction X μ} [MeasurableSpace Z] [StandardBorelSpace Z] [MetricSpace Z] [CompactSpace Z] [BorelSpace Z]
  {ν : Measure Z} [IsProbabilityMeasure ν] {W : StationaryIntAction Z ν} [MeasurableSpace V] {ζ : Measure V}
  {R : StationaryIntAction V ζ} {d : ℕ} {A : AbelianCornerCover d T R} [Group G] [TopologicalSpace G] [PolishSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {M : MeasuredGroupRepresentatives G X μ} {B : MeasuredGroupRepresentatives G Z ν}
  (C : SpatialFaceLiftChart T W M B) (hB : Continuous (fun z : G × Z => B.act z.1 z.2))
  (F : CriticalCubeTransfer A) [Fintype ι] (e : A.Fiber ≃* (ι → Circle)) (he : Continuous e) (hi : Continuous e.symm)
  (hM : Measurable (fun z : G × X => M.act z.1 z.2)) (hface : HasClosedLayerFaces T M)
  (a : G) (ha : M.act a =ᵐ[μ] T.shift 1) (hE : Ergodic (T.shift 1) μ)
  (hgen : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
  (hnil : (⊤ : Subgroup G).lowerCentralSeries d = ⊥)

omit [PolishSpace G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem mem_layer_zero (g : G) : g ∈ closedLowerCentralLayer G 0 :=
  ((⊤ : Subgroup G).lowerCentralSeries 0).le_topologicalClosure (Subgroup.mem_top g)

include C hB he hi hM hface ha hE hgen hnil in
/-- Every motion in every actual closed commutator layer lifts on its
critical face. The bottom layer includes the time element and all components. -/
theorem CriticalCubeTransfer.all_closed_layer_lifts (n j : ℕ) (hs : n+1+j = d+1) (g : G)
    (hg : g ∈ closedLowerCentralLayer G j) : F.HasBlockLift M (n+1) j hs g := by
  induction n generalizing j g with
  | zero =>
    have hj : j = d := by omega
    subst j
    have hbot : g ∈ (⊥ : Subgroup G) := by
      change g ∈ (((⊤ : Subgroup G).lowerCentralSeries d).topologicalClosure : Set G) at hg
      rw [hnil,Subgroup.coe_topologicalClosure_bot,isClosed_singleton.closure_eq] at hg
      exact hg
    have hg1 : g = 1 := hbot
    subst g
    refine ⟨fun _ => 1,measurable_const,?_⟩
    filter_upwards [cubeBlockMap_congr_ae T 1 d M.one_ae] with z hz
    rw [cubeBlockMap_identity] at hz
    change F.atRank hs (cubeBlockMap T 1 (M.act 1) d z) = alternatingCubeHom 1 1*F.atRank hs z
    rw [show cubeBlockMap T 1 (M.act 1) d z = z from hz,map_one,one_mul]
  | succ n ih =>
    have hs' : n+1+(j+1) = d+1 := by omega
    have hnext := fun t (ht : t ∈ closedLowerCentralLayer G (j+1)) => ih (j+1) hs' t ht
    cases j with
    | zero =>
      have ho := F.isOpen_lifts_from_next_layer C hB e he hi hM hface a ha hE
        (MonoidHom.id G) continuous_id n 0 hs' mem_layer_zero hnext
      let I := F.blockLiftImage M (n+2) 0 hs (fun k => (hface (n+1) 0 k (mem_layer_zero k)).2.1)
      have ht : a ∈ I := by
        have hd : d = n+1 := by omega
        subst d
        exact ⟨A.cocycle.val 1,A.cocycle.measurable 1,F.time_diagonal_exact a ha⟩
      have top : I = ⊤ := by
        by_contra h
        exact not_open_of_proper_time_subgroup a hgen I ht h ho
      exact (show g ∈ I from top ▸ Subgroup.mem_top g)
    | succ j =>
      let K := closedLowerCentralLayer G (j+1)
      let _ : PolishSpace K := ((⊤ : Subgroup G).lowerCentralSeries (j+1)).isClosed_topologicalClosure.polishSpace
      let _ : LocallyCompactSpace K := ((⊤ : Subgroup G).lowerCentralSeries (j+1)).isClosed_topologicalClosure.locallyCompactSpace
      let _ : ConnectedSpace K := connected_closedLowerCentralLayer a hgen j
      let I := F.blockLiftImage (M.alongHom K.subtype) (n+2) (j+1) hs
        (fun k => (hface (n+1) (j+1) k.val k.property).2.1)
      have ho : IsOpen (I : Set K) := F.isOpen_lifts_from_next_layer C hB e he hi hM hface a ha hE
        K.subtype continuous_subtype_val n (j+1) hs' (fun k => k.property) hnext
      have top := (show IsClopen (I : Set K) from ⟨I.isClosed_of_isOpen ho,ho⟩).eq_univ ⟨1,I.one_mem⟩
      exact (show (⟨g,hg⟩ : K) ∈ (I : Set K) from top ▸ mem_univ _)

include C hB he hi hM hface ha hE hgen hnil in
/-- The synchronized full diagonal lift group of the actual toral extension
projects onto the entire previous group. -/
theorem SpatialFaceLiftChart.diagonal_lift_surjective
    (hU : ∀ g, MeasurePreserving (cubeBlockMap T (d+1) (M.act g) 0) (fullCubeCoordinates (d+1+0) T).cube.measure
      (fullCubeCoordinates (d+1+0) T).cube.measure) :
    Surjective (B.faceLiftBase (C.coordinateFaceGroups F e he (d+1) 0 rfl hU)) := by
  intro g
  exact (C.faceLiftBase_range_iff F e he hi (d+1) 0 rfl hU g).mpr
    (F.all_closed_layer_lifts C hB e he hi hM hface a ha hE hgen hnil d 0 rfl g (mem_layer_zero g))

end

end OddLogChowla

end
