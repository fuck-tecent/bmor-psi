import Mathlib.Topology.Algebra.Group.Subgroup
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofConditionalCoordinates
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofModuleOrbits
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofBirkhoffLp
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Star.Unitary

section

namespace OddLogChowla

open Function Set Topology

variable {H G : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group G] [TopologicalSpace G]

/-- A stabilizer above a discrete base lattice is discrete when its
intersection with an open vertical subgroup of the kernel is trivial. -/
theorem discrete_lift_stabilizer (p : H →* G) (hp : Continuous p) (Λ : Subgroup G) [DiscreteTopology Λ]
    (Γ : Subgroup H) (hΓ : ∀ g ∈ Γ, p g ∈ Λ) (U : Subgroup p.ker) (ho : IsOpen (U : Set p.ker))
    (hfree : ∀ g ∈ U, g.val ∈ Γ → g = 1) : DiscreteTopology Γ := by
  let f : Γ → Λ := fun g => ⟨p g.val,hΓ g.val g.property⟩
  have hf : Continuous f := (hp.comp continuous_subtype_val).subtype_mk _
  obtain ⟨W,hW,hWU⟩ := isOpen_induced_iff.mp ho
  have h1 : (1 : H) ∈ W := by
    exact (Set.ext_iff.mp hWU 1).mpr U.one_mem
  have hV : IsOpen (f ⁻¹' ({1} : Set Λ) ∩ Subtype.val ⁻¹' W : Set Γ) :=
    ((isOpen_discrete _).preimage hf).inter (hW.preimage continuous_subtype_val)
  apply discreteTopology_of_isOpen_singleton_one
  convert hV using 1
  ext g
  constructor
  · rintro (rfl : g = 1)
    exact ⟨Subtype.ext (map_one p),h1⟩
  · rintro ⟨hfg,hg⟩
    have hpg : p g.val = 1 := congrArg Subtype.val (show f g = 1 from hfg)
    let k : p.ker := ⟨g.val,hpg⟩
    have hk : k ∈ U := (Set.ext_iff.mp hWU k).mp hg
    exact Subtype.ext (congrArg (fun t : p.ker => (t : H)) (hfree k hk g.property))

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter
open scoped InnerProductSpace

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Conditional orthogonality to the generators detects ordinary orthogonality
to their entire closed module over the lower field. -/
theorem orthogonal_factorSpan_of_condInner (hm : m ≤ mX) {S : Set (Lp ℂ 2 μ)} {v : Lp ℂ 2 μ}
    (h : ∀ e ∈ S, condInner μ m e v =ᵐ[μ] 0) : v ∈ (factorSpan hm S)ᗮ := by
  apply ((factorSpan hm S).mem_orthogonal' v).mpr
  have hc : factorSpan hm S ≤ (innerSL ℂ v).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (innerSL ℂ v).isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,s,hs,rfl⟩
    change inner ℂ v (maskL2 s (hm s hs) e) = 0
    apply inner_eq_zero_symm.mpr
    rw [L2.inner_def]
    calc
      _ = ∫ x in s, inner ℂ (e x) (v x) ∂μ := by
        rw [←integral_indicator (hm s hs)]
        apply integral_congr_ae
        filter_upwards [maskL2_apply (hm s hs) e] with x hx
        by_cases hxs : x ∈ s <;> simp [hx,hxs]
      _ = ∫ x in s, condInner μ m e v x ∂μ := (setIntegral_condExp hm (L2.integrable_inner (𝕜 := ℂ) e v) hs).symm
      _ = 0 := by rw [integral_congr_ae (ae_restrict_of_ae (h e he))]; simp
  exact fun _ hu => hc hu

omit [IsProbabilityMeasure μ] in
theorem condInner_add_right (u v w : Lp ℂ 2 μ) :
    condInner μ m u (v+w) =ᵐ[μ] condInner μ m u v + condInner μ m u w := by
  refine (condExp_congr_ae ?_).trans (condExp_add (L2.integrable_inner (𝕜 := ℂ) u v) (L2.integrable_inner (𝕜 := ℂ) u w) m)
  filter_upwards [Lp.coeFn_add v w] with x hx
  change (v+w : Lp ℂ 2 μ) x = v x + w x at hx
  change inner ℂ (u x) ((v+w) x) = inner ℂ (u x) (v x) + inner ℂ (u x) (w x)
  rw [hx,inner_add_right]

omit [IsProbabilityMeasure μ] in
theorem condInner_sub_right (u v w : Lp ℂ 2 μ) :
    condInner μ m u (v-w) =ᵐ[μ] condInner μ m u v - condInner μ m u w := by
  refine (condExp_congr_ae ?_).trans (condExp_sub (L2.integrable_inner (𝕜 := ℂ) u v) (L2.integrable_inner (𝕜 := ℂ) u w) m)
  filter_upwards [Lp.coeFn_sub v w] with x hx
  change (v-w : Lp ℂ 2 μ) x = v x - w x at hx
  change inner ℂ (u x) ((v-w) x) = inner ℂ (u x) (v x) - inner ℂ (u x) (w x)
  rw [hx,inner_sub_right]

omit [IsProbabilityMeasure μ] in
theorem condInner_sum_right {ι : Type*} (u : Lp ℂ 2 μ) (b : ι → Lp ℂ 2 μ) (s : Finset ι) :
    condInner μ m u (∑ i ∈ s, b i) =ᵐ[μ] fun x => ∑ i ∈ s, condInner μ m u (b i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : (fun x => inner ℂ (u x) ((0 : Lp ℂ 2 μ) x)) =ᵐ[μ] 0 := by
      filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
      change (0 : Lp ℂ 2 μ) x = (0:ℂ) at hx
      change inner ℂ (u x) ((0 : Lp ℂ 2 μ) x) = 0
      rw [hx,inner_zero_right]
    exact (condExp_congr_ae hz).trans (by rw [condExp_zero]; rfl)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (condInner_add_right u _ _).trans (EventuallyEq.rfl.add ih)

omit [IsProbabilityMeasure μ] in
theorem condInner_mul_right {u v w : Lp ℂ 2 μ} {a : X → ℂ}
    (ha : StronglyMeasurable[m] a) (hw : (w : X → ℂ) =ᵐ[μ] fun x => a x * v x) :
    condInner μ m u w =ᵐ[μ] fun x => a x * condInner μ m u v x := by
  let f := fun x => inner ℂ (u x) (v x)
  have he : (fun x => inner ℂ (u x) (w x)) =ᵐ[μ] fun x => a x * f x := by
    filter_upwards [hw] with x hx
    simp only [hx,f,RCLike.inner_apply']
    ring
  exact (condExp_congr_ae he).trans (condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
    ha ((L2.integrable_inner (𝕜 := ℂ) u w).congr he) (L2.integrable_inner (𝕜 := ℂ) u v))

variable [StandardBorelSpace X]

/-- Coordinates in a finite conditional orthonormal family reconstruct every
element of its closed module, even with different supports and unbounded coefficients. -/
theorem finite_frame_expansion {n : ℕ} (hm : m ≤ mX) (e : Fin n → Lp ℂ 2 μ) (s : Fin n → Set X)
    (hu : ∀ i, condNormSq μ m (e i) =ᵐ[μ] (s i).indicator (fun _ => (1:ℝ)))
    (ho : ∀ i j, i ≠ j → condInner μ m (e i) (e j) =ᵐ[μ] 0)
    {v : Lp ℂ 2 μ} (hv : v ∈ factorSpan hm (range e)) :
    (v : X → ℂ) =ᵐ[μ] fun x => ∑ i, condInner μ m (e i) v x * e i x := by
  classical
  let M := factorSpan hm (range e)
  let a (i : Fin n) := condInner μ m (e i) v
  let F (i : Fin n) (x : X) := a i x * e i x
  let hF (i : Fin n) : MemLp (F i) 2 μ := condInner_unit_mul_memLp hm (hu i) v
  let w (i : Fin n) := (hF i).toLp (F i)
  have hw (i : Fin n) : (w i : X → ℂ) =ᵐ[μ] F i := (hF i).coeFn_toLp
  have ha (i : Fin n) : StronglyMeasurable[m] (a i) := stronglyMeasurable_condExp
  have hM := isFactorModule_factorSpan (μ := μ) hm (range e)
  have hmem (i : Fin n) : w i ∈ M := hM.mul_mem (mem_factorSpan hm ⟨i,rfl⟩) (ha i) (hw i)
  have hdiag (j i : Fin n) : condInner μ m (e j) (w i) =ᵐ[μ] fun x => if i=j then a j x else 0 := by
    refine (condInner_mul_right (ha i) (hw i)).trans ?_
    by_cases hij : i=j
    · subst i
      filter_upwards [condInner_self_eq (m := m) (e j),hu j,(condInner_unit_memLp hm (hu j) v).2] with x hself hunit hz
      by_cases hx : x ∈ s j <;> simp [hself,hunit,hx,a,hz]
    · filter_upwards [ho j i (Ne.symm hij)] with x hx
      simp [hx,hij]
  let z := v-∑ i, w i
  have hz : z ∈ Mᗮ := by
    apply orthogonal_factorSpan_of_condInner hm
    rintro _ ⟨j,rfl⟩
    filter_upwards [condInner_sub_right (m := m) (e j) v (∑ i, w i),
      condInner_sum_right (m := m) (e j) w Finset.univ,ae_all_iff.mpr (hdiag j)] with x hx hs hi
    change condInner μ m (e j) (v-∑ i, w i) x = 0
    simpa [Pi.sub_apply,hs,hi,a] using hx
  have hzM : z ∈ M := M.sub_mem hv (M.sum_mem fun i _ => hmem i)
  have he : v = ∑ i, w i := sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp (hz z hzM))
  have hval : (v : X → ℂ) =ᵐ[μ] ((∑ i, w i : Lp ℂ 2 μ) : X → ℂ) := by rw [he]
  refine hval.trans ?_
  exact (Lp.coeFn_fun_finsetSum _ _).trans ((ae_all_iff.mpr hw).mono fun x hx => Finset.sum_congr rfl fun i _ => hx i)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter
open scoped InnerProductSpace

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}

theorem condInner_conj (u v : Lp ℂ 2 μ) :
    condInner μ m u v =ᵐ[μ] fun x => star (condInner μ m v u x) := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have h := L.comp_condExp_comm (L2.integrable_inner (𝕜 := ℂ) v u) (m := m)
  have he (x : X) : inner ℂ (u x) (v x) = L (inner ℂ (v x) (u x)) := (inner_conj_symm _ _).symm
  exact (condExp_congr_ae (ae_of_all _ he)).trans h.symm

/-- Pair against a finite measurable expansion. Only the products need to be in L². -/
theorem condInner_of_expansion {n : ℕ} (u v : Lp ℂ 2 μ) (e : Fin n → Lp ℂ 2 μ) (a : Fin n → X → ℂ)
    (ha : ∀ i, StronglyMeasurable[m] (a i)) (hL : ∀ i, MemLp (fun x => a i x * e i x) 2 μ)
    (hv : (v : X → ℂ) =ᵐ[μ] fun x => ∑ i, a i x * e i x) :
    condInner μ m u v =ᵐ[μ] fun x => ∑ i, a i x * condInner μ m u (e i) x := by
  let w (i : Fin n) := (hL i).toLp (fun x => a i x * e i x)
  have hw (i : Fin n) : (w i : X → ℂ) =ᵐ[μ] fun x => a i x * e i x := (hL i).coeFn_toLp
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ w
  have he : v = ∑ i, w i := by
    apply Lp.ext
    refine hv.trans ((?_ : (fun x => ∑ i, w i x) =ᵐ[μ] fun x => ∑ i, a i x * e i x).symm.trans hsum.symm)
    filter_upwards [ae_all_iff.mpr hw] with x hx using Finset.sum_congr rfl fun i _ => hx i
  conv_lhs => rw [he]
  refine (condInner_sum_right u w Finset.univ).trans ?_
  filter_upwards [ae_all_iff.mpr (fun i => condInner_mul_right (m := m) (μ := μ) (u := u) (v := e i) (w := w i) (ha i) (hw i))] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

variable [IsProbabilityMeasure μ] [StandardBorelSpace X]

/-- Conditional Parseval in the closed span of a finite frame with nonconstant
rank. It applies to any left vector, without a boundedness assumption. -/
theorem finite_frame_parseval {n : ℕ} (hm : m ≤ mX) (e : Fin n → Lp ℂ 2 μ) (s : Fin n → Set X)
    (hu : ∀ i, condNormSq μ m (e i) =ᵐ[μ] (s i).indicator (fun _ => (1:ℝ)))
    (ho : ∀ i j, i ≠ j → condInner μ m (e i) (e j) =ᵐ[μ] 0)
    (u v : Lp ℂ 2 μ) (hv : v ∈ factorSpan hm (range e)) :
    condInner μ m u v =ᵐ[μ] fun x => ∑ i, star (condInner μ m (e i) u x) * condInner μ m (e i) v x := by
  refine (condInner_of_expansion u v e _ (fun _ => stronglyMeasurable_condExp)
    (fun i => condInner_unit_mul_memLp hm (hu i) v) (finite_frame_expansion hm e s hu ho hv)).trans ?_
  filter_upwards [ae_all_iff.mpr (fun i => condInner_conj (m := m) u (e i))] with x hx
  exact Finset.sum_congr rfl fun i _ => by rw [hx i,mul_comm]; rfl

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Matrix

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}

structure FiniteFactorFrame (hm : m ≤ mX) (M : Submodule ℂ (Lp ℂ 2 μ)) (n : ℕ) where
  vector : Fin n → Lp ℂ 2 μ
  support : Fin n → Set X
  measurable : ∀ i, MeasurableSet[m] (support i)
  nested : ∀ i j, i ≤ j → ∀ᵐ x ∂μ, x ∈ support j → x ∈ support i
  unit : ∀ i, condNormSq μ m (vector i) =ᵐ[μ] (support i).indicator (fun _ => (1:ℝ))
  orthogonal : ∀ i j, i ≠ j → condInner μ m (vector i) (vector j) =ᵐ[μ] 0
  spans : M = factorSpan hm (range vector)

variable [IsProbabilityMeasure μ] {T : StationaryIntAction X μ}

def CubeCoordinates.cutFrame [MeasurableSpace.CountablyGenerated X] (P : CubeCoordinates T)
    (J : UnitObservation P.cube.Space) {t : ℝ} (ht : 0 < t) :
    FiniteFactorFrame (recoverableField_le P.cube.measure P.cube.origin P.puncture)
      (kernelCut (P.complexKernel J) t) ⌊t⁻¹⌋₊ := by
  let : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let hM := P.isFactorModule_kernelCut J t
  exact {
    vector := fun i => (stageSection hM i.val).vector
    support := fun i => (stageSection hM i.val).support
    measurable := fun i => (stageSection hM i.val).measurable
    nested := fun _ _ hij => stage_support_antitone_ae hM hij
    unit := fun i => (stageSection hM i.val).unit
    orthogonal := fun i j hij => by
      have h : i.val ≠ j.val := fun he => hij (Fin.ext he)
      obtain h | h := lt_or_gt_of_ne h
      · exact (stage_orthogonal hM h).1
      · exact (stage_orthogonal hM h).2
    spans := hM.finite_span_of_frame_bound _ (fun _ hs e hm hf => P.kernelCut_frame_null J ht hs e hm hf) }

variable {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)} {n : ℕ}

omit [IsProbabilityMeasure μ] in
theorem FiniteFactorFrame.mem (B : FiniteFactorFrame hm M n) (i : Fin n) : B.vector i ∈ M := by
  exact B.spans.ge (mem_factorSpan hm ⟨i,rfl⟩)

/-- The matrix uses column observables: the i-th row gives the coordinates of
the translate of the i-th vector. -/
def FiniteFactorFrame.timeMatrix (B : FiniteFactorFrame hm M n) (T : StationaryIntAction X μ)
    (k : ℤ) (x : X) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => condInner μ m (B.vector j) (pullComplex (T.preserves k) (B.vector i)) x

def FiniteFactorFrame.supportMatrix (B : FiniteFactorFrame hm M n) (x : X) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => (B.support i).indicator (fun _ => (1:ℂ)) x)

omit [IsProbabilityMeasure μ] in
theorem FiniteFactorFrame.measurable_time_entry (B : FiniteFactorFrame hm M n) (T : StationaryIntAction X μ)
    (k : ℤ) (i j : Fin n) : Measurable[m] (fun x => B.timeMatrix T k x i j) :=
  stronglyMeasurable_condExp.measurable

omit [IsProbabilityMeasure μ] in
theorem StationaryIntAction.pullComplex_zero (T : StationaryIntAction X μ) (v : Lp ℂ 2 μ) :
    pullComplex (T.preserves 0) v = v := by
  apply Lp.ext
  filter_upwards [pullComplex_apply (T.preserves 0) v] with x hx
  simpa only [Function.comp_apply,T.shift_zero] using hx

omit [IsProbabilityMeasure μ] in
theorem StationaryIntAction.pullComplex_add (T : StationaryIntAction X μ) (k l : ℤ) (v : Lp ℂ 2 μ) :
    pullComplex (T.preserves k) (pullComplex (T.preserves l) v) = pullComplex (T.preserves (l+k)) v := by
  apply Lp.ext
  have h := (pullComplex_apply (T.preserves k) _).trans
    ((T.preserves k).quasiMeasurePreserving.ae_eq_comp (pullComplex_apply (T.preserves l) v))
  refine h.trans ((?_ : (v : X → ℂ) ∘ T.shift l ∘ T.shift k = (v : X → ℂ) ∘ T.shift (l+k)) ▸
    (pullComplex_apply (T.preserves (l+k)) v).symm)
  funext x
  simp [Function.comp_def,T.shift_add]

omit [IsProbabilityMeasure μ] in
theorem FiniteFactorFrame.timeMatrix_zero (B : FiniteFactorFrame hm M n) (T : StationaryIntAction X μ) :
    B.timeMatrix T 0 =ᵐ[μ] B.supportMatrix := by
  classical
  have he (i j : Fin n) : ∀ᵐ x ∂μ, B.timeMatrix T 0 x i j = B.supportMatrix x i j := by
    change condInner μ m (B.vector j) (pullComplex (T.preserves 0) (B.vector i)) =ᵐ[μ] _
    rw [T.pullComplex_zero]
    by_cases hij : i=j
    · subst j
      filter_upwards [condInner_self_eq (m := m) (B.vector i), B.unit i] with x hx hs
      by_cases h : x ∈ B.support i <;> simp [supportMatrix,hx,hs,h]
    · filter_upwards [B.orthogonal j i (Ne.symm hij)] with x hx
      simpa only [supportMatrix,Matrix.diagonal_apply_ne _ hij,Pi.zero_apply] using hx
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with x hx using Matrix.ext hx

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Matrix

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)} {n : ℕ} (B : FiniteFactorFrame hm M n)
  (T : StationaryIntAction X μ) (hT : ∀ k, @Measurable X X m m (T.shift k))

include hT

/-- Time reversal transposes and conjugates the conditional coordinate matrix. -/
theorem FiniteFactorFrame.timeMatrix_reverse (k : ℤ) :
    ∀ᵐ x ∂μ, B.timeMatrix T (-k) (T.shift k x) = (B.timeMatrix T k x).conjTranspose := by
  have he (i j : Fin n) : ∀ᵐ x ∂μ, B.timeMatrix T (-k) (T.shift k x) i j = star (B.timeMatrix T k x j i) := by
    have h := (T.condInner_shift hm hT k (B.vector j) (pullComplex (T.preserves (-k)) (B.vector i))).symm
    rw [T.pullComplex_add,neg_add_cancel,T.pullComplex_zero] at h
    exact h.trans (condInner_conj _ _)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with x hx using Matrix.ext hx

variable [StandardBorelSpace X]
  (hM : ∀ (k : ℤ) (x : Lp ℂ 2 μ), x ∈ M → pullComplex (T.preserves k) x ∈ M)

include hM

/-- The cocycle law with the order corresponding to column observables. -/
theorem FiniteFactorFrame.timeMatrix_cocycle (k l : ℤ) :
    ∀ᵐ x ∂μ, B.timeMatrix T (k+l) x = B.timeMatrix T l (T.shift k x) * B.timeMatrix T k x := by
  let U (a : ℤ) := pullComplex (T.preserves a)
  let A := B.timeMatrix T
  have he (i j : Fin n) : ∀ᵐ x ∂μ, A (k+l) x i j = (A l (T.shift k x) * A k x) i j := by
    have hs := T.condInner_shift hm hT k (U (-k) (B.vector j)) (U l (B.vector i))
    simp only [U,T.pullComplex_add,neg_add_cancel,T.pullComplex_zero,add_comm l k] at hs
    have hp := finite_frame_parseval hm B.vector B.support B.unit B.orthogonal
      (U (-k) (B.vector j)) (U l (B.vector i)) (B.spans.le (hM l _ (B.mem i)))
    have hp' := (T.preserves k).quasiMeasurePreserving.ae_eq_comp hp
    filter_upwards [hs,hp',B.timeMatrix_reverse T hT k] with x hx hP hRev
    change A (k+l) x i j = ∑ q, A l (T.shift k x) i q * A k x q j
    calc
      _ = condInner μ m (U (-k) (B.vector j)) (U l (B.vector i)) (T.shift k x) := hx
      _ = ∑ q, star (A (-k) (T.shift k x) j q) * A l (T.shift k x) i q := hP
      _ = _ := by
        apply Finset.sum_congr rfl
        intro q _
        change star (B.timeMatrix T (-k) (T.shift k x) j q) * _ = _ * _
        rw [hRev,Matrix.conjTranspose_apply,star_star,mul_comm]
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with x hx using Matrix.ext hx

theorem FiniteFactorFrame.timeMatrix_supports (k : ℤ) :
    ∀ᵐ x ∂μ, (B.timeMatrix T k x).conjTranspose * B.timeMatrix T k x = B.supportMatrix x ∧
      B.timeMatrix T k x * (B.timeMatrix T k x).conjTranspose = B.supportMatrix (T.shift k x) := by
  have he := B.timeMatrix_cocycle T hT hM k (-k)
  have hf := (T.preserves k).quasiMeasurePreserving.ae_eq_comp (by
    exact B.timeMatrix_cocycle T hT hM (-k) k)
  have hzero := B.timeMatrix_zero T
  have hz' := (T.preserves k).quasiMeasurePreserving.ae_eq_comp hzero
  filter_upwards [he,hf,hzero,hz',B.timeMatrix_reverse T hT k] with x h₁ h₂ hz hz' hr
  change B.timeMatrix T (-k+k) (T.shift k x) =
    B.timeMatrix T k (T.shift (-k) (T.shift k x)) * B.timeMatrix T (-k) (T.shift k x) at h₂
  change B.timeMatrix T 0 (T.shift k x) = _ at hz'
  rw [add_neg_cancel,hz,hr] at h₁
  rw [neg_add_cancel,hz',←T.shift_add,neg_add_cancel,T.shift_zero,hr] at h₂
  exact ⟨h₁.symm,h₂.symm⟩

open Classical in
def FiniteFactorFrame.rankAt (x : X) : ℕ := (Finset.univ.filter (fun i => x ∈ B.support i)).card

omit hT hM [IsProbabilityMeasure μ] [StandardBorelSpace X] in
theorem FiniteFactorFrame.trace_support (x : X) : (B.supportMatrix x).trace = (B.rankAt x : ℂ) := by
  classical
  simp [supportMatrix,rankAt,Set.indicator,Finset.sum_boole]

/-- The rank function is invariant almost everywhere for each signed time.
This follows just by taking finite matrix traces. -/
theorem FiniteFactorFrame.rankAt_shift (k : ℤ) : ∀ᵐ x ∂μ, B.rankAt (T.shift k x) = B.rankAt x := by
  filter_upwards [B.timeMatrix_supports T hT hM k] with x hx
  have h : (B.rankAt (T.shift k x) : ℂ) = (B.rankAt x : ℂ) := by
    rw [←B.trace_support,←B.trace_support,←hx.2,←hx.1,Matrix.trace_mul_comm]
  exact_mod_cast h

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set Matrix MeasureTheory Filter

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
  {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)} {n : ℕ} (B : FiniteFactorFrame hm M n)

/-- Nested supports are exactly the initial segment of the measured rank. -/
theorem FiniteFactorFrame.support_iff_lt_rank :
    ∀ᵐ x ∂μ, ∀ i : Fin n, x ∈ B.support i ↔ i.val < B.rankAt x := by
  classical
  have hn : ∀ᵐ x ∂μ, ∀ i j : Fin n, i ≤ j → x ∈ B.support j → x ∈ B.support i := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases h : i ≤ j
    · exact (B.nested i j h).mono fun x hx _ => hx
    · exact ae_of_all _ fun _ h' => (h h').elim
  filter_upwards [hn] with x hx i
  let S := Finset.univ.filter (fun j => x ∈ B.support j)
  have hmem (j : Fin n) : j ∈ S ↔ x ∈ B.support j := by simp [S]
  change x ∈ B.support i ↔ i.val < S.card
  constructor
  · intro h
    have hsub : Finset.Iic i ⊆ S := fun j hj => (hmem j).mpr (hx j i (Finset.mem_Iic.mp hj) h)
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hc
    exact hc
  · intro hi
    by_contra h
    have hsub : S ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      exact lt_of_not_ge fun hij => h (hx i j hij ((hmem j).mp hj))
    exact hi.not_ge ((Finset.card_le_card hsub).trans_eq (Fin.card_Iio i))

theorem FiniteFactorFrame.measurable_supportMatrix : Measurable[m] B.supportMatrix := by
  classical
  apply @Measurable.of_eval_matrix (Fin n) (Fin n) ℂ _ X m
  intro i j
  by_cases h : i=j
  · subst j
    simpa only [supportMatrix,Matrix.diagonal_apply_eq] using
      (measurable_const.indicator (B.measurable i) : Measurable[m] ((B.support i).indicator fun _ => (1:ℂ)))
  · simpa only [supportMatrix,Matrix.diagonal_apply_ne _ h] using (measurable_const : Measurable[m] (fun _ : X => (0:ℂ)))

theorem FiniteFactorFrame.measurable_timeMatrix (T : StationaryIntAction X μ) (k : ℤ) :
    Measurable[m] (B.timeMatrix T k) := by
  exact @Measurable.of_eval_matrix (Fin n) (Fin n) ℂ _ X m _ (B.measurable_time_entry T k)

theorem FiniteFactorFrame.supportMatrix_idem (x : X) : B.supportMatrix x * B.supportMatrix x = B.supportMatrix x := by
  classical
  rw [supportMatrix,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : x ∈ B.support i <;> simp [h]

theorem FiniteFactorFrame.supportMatrix_adjoint (x : X) : (B.supportMatrix x).conjTranspose = B.supportMatrix x := by
  classical
  rw [supportMatrix,Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  by_cases h : x ∈ B.support i <;> simp [h]

variable [IsProbabilityMeasure μ] [StandardBorelSpace X] (T : StationaryIntAction X μ)
  (hT : ∀ k, @Measurable X X m m (T.shift k))
  (hM : ∀ (k : ℤ) (x : Lp ℂ 2 μ), x ∈ M → pullComplex (T.preserves k) x ∈ M)
include hT hM

theorem FiniteFactorFrame.supportMatrix_shift (k : ℤ) :
    ∀ᵐ x ∂μ, B.supportMatrix (T.shift k x) = B.supportMatrix x := by
  classical
  have h := B.support_iff_lt_rank
  have h' := (T.preserves k).quasiMeasurePreserving.ae h
  filter_upwards [h,h',B.rankAt_shift T hT hM k] with x hx hy hr
  apply congrArg Matrix.diagonal
  funext i
  have hi : T.shift k x ∈ B.support i ↔ x ∈ B.support i := (hy i).trans (hr ▸ (hx i).symm)
  by_cases h : x ∈ B.support i
  · simp [h,hi.mpr h]
  · simp [h,mt hi.mp h]

theorem FiniteFactorFrame.timeMatrix_on_support (k : ℤ) :
    ∀ᵐ x ∂μ, B.supportMatrix x * B.timeMatrix T k x = B.timeMatrix T k x ∧
      B.timeMatrix T k x * B.supportMatrix x = B.timeMatrix T k x := by
  have ha := B.timeMatrix_cocycle T hT hM k 0
  have hb := B.timeMatrix_cocycle T hT hM 0 k
  have hz := B.timeMatrix_zero T
  have hz' := (T.preserves k).quasiMeasurePreserving.ae_eq_comp hz
  filter_upwards [ha,hb,hz,hz',B.supportMatrix_shift T hT hM k] with x h₁ h₂ h₀ h₀' hD
  change B.timeMatrix T 0 (T.shift k x) = B.supportMatrix (T.shift k x) at h₀'
  rw [add_zero,h₀',hD] at h₁
  rw [zero_add,T.shift_zero,h₀] at h₂
  exact ⟨h₁.symm,h₂.symm⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Matrix

noncomputable section

variable {n : ℕ}

private theorem padded_mem_unitary (A D : Matrix (Fin n) (Fin n) ℂ) (hD : D.conjTranspose = D)
    (hI : D*D = D) (hA : A.conjTranspose*A = D) (hb : D*A = A) :
    A+(1-D) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have hstar : A.conjTranspose*D = A.conjTranspose := by
    simpa only [Matrix.conjTranspose_mul,hD] using congrArg Matrix.conjTranspose hb
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hD]
  simp only [add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,hstar,hb,hA,hI,sub_self,add_zero]
  abel

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
  {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)} (B : FiniteFactorFrame hm M n) (T : StationaryIntAction X μ)

/-- Extend the active matrix by the identity on the absent coordinates. -/
def FiniteFactorFrame.paddedMatrix (k : ℤ) (x : X) : Matrix (Fin n) (Fin n) ℂ :=
  B.timeMatrix T k x + (1 - B.supportMatrix x)

theorem FiniteFactorFrame.measurable_paddedMatrix (k : ℤ) : Measurable[m] (B.paddedMatrix T k) := by
  apply @Measurable.of_eval_matrix (Fin n) (Fin n) ℂ _ X m
  intro i j
  have hD := (@Matrix.measurable_iff (Fin n) (Fin n) ℂ _ X m B.supportMatrix).mp B.measurable_supportMatrix i j
  exact (B.measurable_time_entry T k i j).add (measurable_const.sub hD)

variable [IsProbabilityMeasure μ] [StandardBorelSpace X]
  (hT : ∀ k, @Measurable X X m m (T.shift k))
  (hM : ∀ (k : ℤ) (x : Lp ℂ 2 μ), x ∈ M → pullComplex (T.preserves k) x ∈ M)

include hT hM in
theorem FiniteFactorFrame.paddedMatrix_unitary (k : ℤ) :
    ∀ᵐ x ∂μ, B.paddedMatrix T k x ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  filter_upwards [B.timeMatrix_supports T hT hM k,B.timeMatrix_on_support T hT hM k] with x hp ha
  exact padded_mem_unitary _ _ (B.supportMatrix_adjoint x) (B.supportMatrix_idem x) hp.1 ha.1

include hT hM in
theorem FiniteFactorFrame.paddedMatrix_cocycle (k l : ℤ) :
    ∀ᵐ x ∂μ, B.paddedMatrix T (k+l) x = B.paddedMatrix T l (T.shift k x) * B.paddedMatrix T k x := by
  have h := (T.preserves k).quasiMeasurePreserving.ae (B.timeMatrix_on_support T hT hM l)
  filter_upwards [B.timeMatrix_cocycle T hT hM k l,B.supportMatrix_shift T hT hM k,
    B.timeMatrix_on_support T hT hM k,h] with x hkl hD hk hl
  change _ ∧ B.timeMatrix T l (T.shift k x) * B.supportMatrix (T.shift k x) = B.timeMatrix T l (T.shift k x) at hl
  rw [hD] at hl
  simp only [paddedMatrix,hkl,hD,add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,hk.1,hl.2,
    B.supportMatrix_idem x,sub_self,add_zero]
  abel

open Classical in
/-- A measurable representative valued everywhere in the unitary group. -/
def FiniteFactorFrame.unitaryMatrix (k : ℤ) (x : X) : Matrix.unitaryGroup (Fin n) ℂ :=
  if h : B.paddedMatrix T k x ∈ Matrix.unitaryGroup (Fin n) ℂ then ⟨_,h⟩ else 1

omit [IsProbabilityMeasure μ] [StandardBorelSpace X] in
theorem FiniteFactorFrame.measurable_unitaryMatrix (k : ℤ) : Measurable[m] (B.unitaryMatrix T k) := by
  classical
  let G := Matrix.unitaryGroup (Fin n) ℂ
  let P := B.paddedMatrix T k
  have hP : Measurable[m] P := B.measurable_paddedMatrix T k
  have hG : IsClosed (G : Set (Matrix (Fin n) (Fin n) ℂ)) := isClosed_unitary
  have hS : MeasurableSet[m] {x | P x ∈ G} := hP hG.measurableSet
  apply Measurable.subtype_mk
  have he : (fun x => (B.unitaryMatrix T k x).val) =
      ({x | P x ∈ G}.piecewise P (fun _ => 1)) := by
    funext x
    by_cases h : P x ∈ G
    · simp [unitaryMatrix,P,G] at h ⊢
      simp [h]
    · simp [unitaryMatrix,P,G] at h ⊢
      simp [h]
  change Measurable[m] (fun x => (B.unitaryMatrix T k x).val)
  rw [he]
  exact hP.piecewise hS measurable_const

include hT hM in
theorem FiniteFactorFrame.unitaryMatrix_ae (k : ℤ) :
    (fun x => (B.unitaryMatrix T k x).val) =ᵐ[μ] B.paddedMatrix T k := by
  filter_upwards [B.paddedMatrix_unitary T hT hM k] with x hx
  simp [unitaryMatrix,hx]

include hT hM in
theorem FiniteFactorFrame.unitaryMatrix_cocycle (k l : ℤ) :
    ∀ᵐ x ∂μ, B.unitaryMatrix T (k+l) x = B.unitaryMatrix T l (T.shift k x) * B.unitaryMatrix T k x := by
  have h := (T.preserves k).quasiMeasurePreserving.ae_eq_comp (B.unitaryMatrix_ae T hT hM l)
  filter_upwards [B.unitaryMatrix_ae T hT hM (k+l),B.unitaryMatrix_ae T hT hM k,h,
    B.paddedMatrix_cocycle T hT hM k l] with x h₁ h₂ h₃ h₄
  apply Subtype.ext
  change (B.unitaryMatrix T (k+l) x).val = (B.unitaryMatrix T l (T.shift k x)).val * (B.unitaryMatrix T k x).val
  change (B.unitaryMatrix T l (T.shift k x)).val = B.paddedMatrix T l (T.shift k x) at h₃
  rw [h₁,h₂,h₃,h₄]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter Matrix

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
  {G : Type*} [Group G] [MeasurableSpace G]

/-- A cocycle on the lower measurable field, with the group law holding at every point. -/
structure StrictFactorCocycle (T : StationaryIntAction X μ) (m : MeasurableSpace X)
    (G : Type*) [Group G] [MeasurableSpace G] where
  val : ℤ → X → G
  measurable : ∀ k, Measurable[m] (val k)
  add : ∀ k l x, val (k+l) x = val l (@StationaryIntAction.shift X mX μ T k x) * val k x

theorem StrictFactorCocycle.zero {T : StationaryIntAction X μ} (C : StrictFactorCocycle T m G) (x : X) :
    C.val 0 x = 1 := by
  have h := C.add 0 0 x
  rw [zero_add,T.shift_zero] at h
  exact (mul_right_cancel (show 1 * C.val 0 x = C.val 0 x * C.val 0 x by simpa only [one_mul] using h)).symm

/-- Countability of integer time permits one measurable invariant conull set for
all cocycle identities. On its complement the strict representative is trivial. -/
theorem exists_strict_factorCocycle [MeasurableEq G] [MeasurableMul₂ G] (T : StationaryIntAction X μ)
    (hT : ∀ k, @Measurable X X m m (T.shift k)) (A : ℤ → X → G) (hA : ∀ k, Measurable[m] (A k))
    (hadd : ∀ k l, ∀ᵐ x ∂μ, A (k+l) x = A l (T.shift k x) * A k x) :
    ∃ C : StrictFactorCocycle T m G, ∀ k, C.val k =ᵐ[μ] A k := by
  classical
  let P (k l : ℤ) (x : X) := A (k+l) x = A l (T.shift k x) * A k x
  let s := {x : X | ∀ j k l : ℤ, P k l (T.shift j x)}
  have hP (k l : ℤ) : MeasurableSet[m] {x : X | P k l x} :=
    measurableSet_eq_fun (hA (k+l)) (((hA l).comp (hT k)).mul (hA k))
  have hs : MeasurableSet[m] s := by
    simp only [s,Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun k => MeasurableSet.iInter fun l => hT j (hP k l)
  have hfull : ∀ᵐ x ∂μ, x ∈ s :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => (T.preserves j).quasiMeasurePreserving.ae (hadd k l)
  have hstable (i : ℤ) (x : X) : T.shift i x ∈ s ↔ x ∈ s := by
    constructor
    · intro h j k l
      simpa only [←T.shift_add,sub_add_cancel] using h (j-i) k l
    · intro h j k l
      simpa only [←T.shift_add] using h (j+i) k l
  let C (k : ℤ) := s.piecewise (A k) (fun _ => 1)
  refine ⟨⟨C,fun k => (hA k).piecewise hs measurable_const,?_⟩,?_⟩
  · intro k l x
    by_cases hx : x ∈ s
    · have h : P k l x := by simpa only [T.shift_zero] using hx 0 k l
      simpa [C,hx,(hstable k x).mpr hx] using h
    · simp [C,hx,mt (hstable k x).mp hx]
  · intro k
    filter_upwards [hfull] with x hx
    exact s.piecewise_eq_of_mem _ _ hx

end

end OddLogChowla

end
