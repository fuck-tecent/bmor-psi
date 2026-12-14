import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRestrictedVerticalPairLimits
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Separation.CompletelyRegular
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofJointL2Representative
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTripleModels
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofSquareCharacterModes
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofStationaryPairPowers
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHorizontalReductionInheritance
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPoweredPairLawInvariance
import Mathlib.Topology.Metrizable.Urysohn

section

namespace OddLogChowla

open Set UnitAddTorus AddCircle
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] {W : Set (UnitAddTorus ι)} {m : ι → ℤ}

/-- The character is nontrivial on at least one allowed direction. -/
def DetectsVerticalFrequency (W : Set (UnitAddTorus ι)) (m : ι → ℤ) : Prop :=
  ∃ t ∈ W, mFourier m t ≠ 1

theorem mFourier_nsmul_frequency (m : ι → ℤ) (r : ℕ) (t : UnitAddTorus ι) :
    mFourier (r • m) t = (mFourier m t)^r := by
  induction r with
  | zero => simp only [zero_smul,mFourier_zero,ContinuousMap.one_apply,pow_zero]
  | succ r ih => rw [succ_nsmul,mFourier_add,ih,pow_succ]

/-- A nontrivial character on connected directions remains nontrivial
after every positive power. Its image cannot lie in a finite root set. -/
theorem DetectsVerticalFrequency.nsmul (hm : DetectsVerticalFrequency W m) (hW : IsPreconnected W)
    (h0 : 0 ∈ W) {r : ℕ} (hr : 0 < r) : DetectsVerticalFrequency W (r • m) := by
  classical
  obtain ⟨t,ht,hne⟩ := hm
  by_contra H
  have hval (u : UnitAddTorus ι) (hu : u ∈ W) : (mFourier m u)^r = 1 := by
    rw [←mFourier_nsmul_frequency]
    exact not_ne_iff.mp (fun hn => H ⟨u,hu,hn⟩)
  let S := (Polynomial.nthRoots r (1:ℂ)).toFinset
  have hsub : mFourier m '' W ⊆ (S : Set ℂ) := by
    rintro _ ⟨u,hu,rfl⟩
    simpa only [S,Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_nthRoots hr] using hval u hu
  have hsing : (mFourier m '' W).Subsingleton := S.finite_toSet.countable.isTotallyDisconnected _
    hsub (hW.image _ (mFourier m).continuous.continuousOn)
  have he := hsing (mem_image_of_mem _ ht) (mem_image_of_mem _ h0)
  exact hne (he.trans (by simp [mFourier]))

theorem DetectsVerticalFrequency.neg (hm : DetectsVerticalFrequency W m) : DetectsVerticalFrequency W (-m) := by
  obtain ⟨t,ht,hn⟩ := hm
  refine ⟨t,ht,?_⟩
  rw [mFourier_neg]
  exact fun h => hn (by simpa using congrArg conj h)

theorem DetectsVerticalFrequency.difference (hm : DetectsVerticalFrequency W m) (hW : IsPreconnected W)
    (h0 : 0 ∈ W) {r s : ℕ} (hrs : r ≠ s) : DetectsVerticalFrequency W (r • m + -(s • m)) := by
  rcases lt_or_gt_of_ne hrs with h|h
  · have he : r • m + -(s • m) = -((s-r) • m) := by
      conv_lhs => rw [show s = (s-r)+r by omega,add_nsmul]
      abel
    exact he ▸ (hm.nsmul hW h0 (r := s-r) (by omega)).neg
  · have he : r • m + -(s • m) = (r-s) • m := by
      conv_lhs => rw [show r = (r-s)+s by omega,add_nsmul]
      abel
    exact he ▸ hm.nsmul hW h0 (by omega)

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter UnitAddTorus Set
open scoped Topology ComplexConjugate

noncomputable section

variable {ι X : Type*} [Fintype ι] {A : UnitAddTorus ι → X → X} {F : X → ℂ} {m : ι → ℤ}

theorem HasVerticalFrequency.weighted_fst (hF : HasVerticalFrequency A F m) (r s : ℕ) :
    HasVerticalFrequency (weightedVerticalAction A r s) (fun z : X × X => F z.1) (r • m) := by
  intro t z
  change F (A (r • t) z.1) = _
  rw [hF,mFourier_scale_argument]

theorem HasVerticalFrequency.weighted_snd (hF : HasVerticalFrequency A F m) (r s : ℕ) :
    HasVerticalFrequency (weightedVerticalAction A r s) (fun z : X × X => F z.2) (s • m) := by
  intro t z
  change F (A (s • t) z.2) = _
  rw [hF,mFourier_scale_argument]

theorem real_product_integral_of_two_zero_moments {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (f g : Y → ℂ)
    (hi : Integrable (fun x => f x*conj (g x)) μ) (hi' : Integrable (fun x => f x*g x) μ)
    (hz : (∫ x, f x*conj (g x) ∂μ) = 0) (hz' : (∫ x, f x*g x ∂μ) = 0) :
    (∫ x, (f x).re*(g x).re ∂μ) = 0 := by
  have he x : (f x).re*(g x).re = (f x*conj (g x)+f x*g x).re/2 := by
    simp only [Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hr : (∫ x, (f x*conj (g x)+f x*g x).re ∂μ) = (∫ x, f x*conj (g x)+f x*g x ∂μ).re :=
    integral_re (show Integrable (fun x => f x*conj (g x)+f x*g x) μ from hi.add hi')
  simp_rw [he]
  rw [integral_div,hr,integral_add hi hi',hz,hz']
  simp

variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Off the annihilator of the connected allowed directions, distinct
dilations are orthogonal and each marginal has ordinary mean zero. -/
theorem restricted_mode_statistics (z : ℕ → X) (A : UnitAddTorus ι → X → X) {W : Set (UnitAddTorus ι)}
    (hW : IsPreconnected W) (h0 : 0 ∈ W) {k : ℕ} (hk : k ≠ 0) (hl : HasWeightedPairLimitsOn W z A k)
    (F : C(X,ℂ)) {m : ι → ℤ} (hm : DetectsVerticalFrequency W m) (hF : HasVerticalFrequency A F m) :
    DilationOrthogonal (fun n => (F (z n)).re) ∧ ∀ d : ℕ, 0 < d →
      Tendsto (fun N => integerMean N (fun n => (F (z (d*n))).re)) atTop (𝓝 0) := by
  constructor
  · intro p q hp _ hpq
    apply tendsto_of_subseq_tendsto
    intro u hu
    obtain ⟨v,ν,_,hν,ht⟩ := hl p q hp ‹0 < q› hpq u hu
    let r := p^k
    let s := q^k
    have hrs : r ≠ s := fun h => hpq ((pow_left_inj₀ (Nat.zero_le p) (Nat.zero_le q) hk).mp h)
    have hr : 0 < r := pow_pos hp k
    let f (y : X × X) := F y.1
    let g (y : X × X) := F y.2
    have hf : Continuous f := F.continuous.comp continuous_fst
    have hg : Continuous g := F.continuous.comp continuous_snd
    let φ : C(X × X,ℝ) := ⟨fun y => (f y).re*(g y).re,(Complex.continuous_re.comp hf).mul (Complex.continuous_re.comp hg)⟩
    have vf := hF.weighted_fst r s
    have vg := hF.weighted_snd r s
    have hG := hf.mul (Complex.continuous_conj.comp hg)
    have hH := hf.mul hg
    obtain ⟨t,htW,htn⟩ := hm.difference hW h0 hrs
    have hsum : DetectsVerticalFrequency W (r • m+s • m) := by
      rw [←add_nsmul]; exact hm.nsmul hW h0 (by omega)
    obtain ⟨t',htW',htn'⟩ := hsum
    have he : (∫ y, φ y ∂(ν : Measure (X × X))) = 0 := real_product_integral_of_two_zero_moments _ f g
      (hG.integrable_of_hasCompactSupport (.of_compactSpace _)) (hH.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((vf.mul vg.conj).integral_eq_zero_at _ t (hν t htW) hG.measurable htn)
      ((vf.mul vg).integral_eq_zero_at _ t' (hν t' htW') hH.measurable htn')
    exact ⟨v,he ▸ ht φ⟩
  · intro d hd
    apply tendsto_of_subseq_tendsto
    intro u hu
    obtain ⟨v,ν,_,hν,ht⟩ := hl d (d+1) hd (by omega) (by omega) u hu
    let f (y : X × X) := F y.1
    have hf : Continuous f := F.continuous.comp continuous_fst
    obtain ⟨t,htW,htn⟩ := hm.nsmul hW h0 (pow_pos hd k)
    have hz := (hF.weighted_fst (d^k) ((d+1)^k)).integral_eq_zero_at _ t (hν t htW) hf.measurable htn
    let φ : C(X × X,ℝ) := ⟨fun y => (f y).re,Complex.continuous_re.comp hf⟩
    have he : (∫ y, φ y ∂(ν : Measure (X × X))) = 0 := by
      calc
        _ = (∫ y, f y ∂(ν : Measure (X × X))).re := integral_re (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
        _ = 0 := by rw [hz,Complex.zero_re]
    exact ⟨v,he ▸ ht φ⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Submodule
open scoped ComplexConjugate

noncomputable section

variable {U X : Type*} [CommGroup U] [MetricSpace U] [CompactSpace U] [IsTopologicalGroup U]
  [MeasurableSpace U] [BorelSpace U]

/-- The complex Haar coefficients determine every continuous function, including at the identity. -/
theorem compact_character_coefficient_injective (F H : C(U,ℂ))
    (h : ∀ χ : ContinuousMonoidHom U Circle,
      (∫ u, F u * conj (χ u : ℂ) ∂compactHaarProbability U) =
      ∫ u, H u * conj (χ u : ℂ) ∂compactHaarProbability U) : F = H := by
  let μ := compactHaarProbability U
  let v := ContinuousMap.toLp 2 μ ℂ (F-H)
  let w (χ : ContinuousMonoidHom U Circle) := ContinuousMap.toLp 2 μ ℂ (complexCharacter χ)
  have hor (χ : ContinuousMonoidHom U Circle) : inner ℂ (w χ) v = 0 := by
    rw [L2.inner_def]
    have he : (∫ u, (F u-H u)*conj (χ u : ℂ) ∂μ) = 0 := by
      simp_rw [sub_mul]
      rw [integral_sub,sub_eq_zero]
      · exact h χ
      all_goals
        apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
        exact Continuous.mul (by fun_prop) (Complex.continuous_conj.comp (continuous_subtype_val.comp χ.continuous))
    rw [←he]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (complexCharacter χ),
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (F-H)] with u hu hv
    change (w χ) u = (χ u : ℂ) at hu
    change v u = F u-H u at hv
    rw [hu,hv,RCLike.inner_apply]
  have hsub : (span ℂ (range w)).topologicalClosure ≤ (innerSL ℂ v).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (innerSL ℂ v).isClosed_ker
    apply span_le.mpr
    rintro _ ⟨χ,rfl⟩
    exact inner_eq_zero_symm.mp (hor χ)
  have hd : (span ℂ (range w)).topologicalClosure = ⊤ := haar_character_L2_span_dense
  rw [hd] at hsub
  have hv : v = 0 := inner_self_eq_zero.mp (hsub (Submodule.mem_top (x := v)))
  have he : (v : U → ℂ) =ᵐ[μ] (F-H) := ContinuousMap.coeFn_toLp μ (F-H)
  rw [hv] at he
  have hz := (Lp.coeFn_zero ℂ 2 μ).symm.trans he
  have hp := Measure.eq_of_ae_eq hz continuous_const (F-H).continuous
  ext u
  exact sub_eq_zero.mp (congrFun hp u).symm

variable [MetricSpace X] [CompactSpace X] [MulAction U X] [ContinuousSMul U X]

/-- Haar projection onto one vertical character for a compact group action. -/
def compactActionMode (F : C(X,ℂ)) (χ : ContinuousMonoidHom U Circle) : C(X,ℂ) where
  toFun x := ∫ u, F (u • x)*conj (χ u : ℂ) ∂compactHaarProbability U
  continuous_toFun := by
    apply (continuous_parametric_integral_of_continuous (μ := compactHaarProbability U)
      (f := fun (x : X) (u : U) => F (u • x)*conj (χ u : ℂ)) _ (isCompact_univ : IsCompact (univ : Set U))) |>.congr
    · intro x; rw [Measure.restrict_univ]
    · exact (F.continuous.comp (continuous_snd.smul continuous_fst)).mul
        (Complex.continuous_conj.comp ((continuous_subtype_val.comp χ.continuous).comp continuous_snd))

theorem compactActionMode_smul (F : C(X,ℂ)) (χ : ContinuousMonoidHom U Circle) (v : U) (x : X) :
    compactActionMode F χ (v • x) = (χ v : ℂ)*compactActionMode F χ x := by
  let μ := compactHaarProbability U
  let f (u : U) := F (u • x)*conj (χ u : ℂ)
  have he (u : U) : F (u • (v • x))*conj (χ u : ℂ) = (χ v : ℂ)*f (u*v) := by
    rw [←mul_smul]
    simp only [f,map_mul,Circle.coe_mul]
    rw [←Circle.coe_inv_eq_conj (χ v),Circle.coe_inv]
    field_simp [Circle.coe_ne_zero]
  change (∫ u, F (u • (v • x))*conj (χ u : ℂ) ∂μ) = (χ v : ℂ)*(∫ u, f u ∂μ)
  simp_rw [he]
  rw [integral_const_mul,integral_mul_right_eq_self (μ := μ) f v]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Filter
open scoped Topology

/-- Uniform limits of real sequences with a Cesàro mean have a Cesàro
mean. This includes integer dilation of the observation sequence. -/
theorem hasIntegerMean_of_uniform_approx (f : ℕ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : ℕ → ℝ, HasIntegerMean g ∧ ∀ n, |f n-g n| ≤ ε) : HasIntegerMean f := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨g,⟨l,hl⟩,hg⟩ := h (ε/4) (by positivity)
  have hb (N : ℕ) : dist (integerMean N f) (integerMean N g) ≤ ε/4 := by
    rw [Real.dist_eq,←map_sub]
    exact abs_integerMean_le (by positivity) hg N
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε/4) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  calc
    _ ≤ dist (integerMean m f) (integerMean m g) + dist (integerMean m g) (integerMean n g) +
        dist (integerMean n g) (integerMean n f) := dist_triangle4 _ _ _ _
    _ < ε := by
      rw [dist_comm (integerMean n g)]
      linarith only [hε,hb m,hb n,hN m hm n hn]

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Algebra Submodule
open scoped ComplexConjugate

noncomputable section

variable (U X : Type*) [CommGroup U] [MetricSpace U] [CompactSpace U] [IsTopologicalGroup U]
  [MetricSpace X] [CompactSpace X] [MulAction U X] [ContinuousSMul U X]

/-- Continuous functions with one specified scalar character for the action. -/
def compactActionModes : Set C(X,ℂ) :=
  {F | ∃ χ : ContinuousMonoidHom U Circle, ∀ u x, F (u • x) = (χ u : ℂ)*F x}

omit [CompactSpace U] [IsTopologicalGroup U] [CompactSpace X] [ContinuousSMul U X] in
private theorem one_mem_compactActionModes : (1 : C(X,ℂ)) ∈ compactActionModes U X :=
  ⟨1,fun u x => by simp⟩

omit [CompactSpace U] [IsTopologicalGroup U] [CompactSpace X] [ContinuousSMul U X] in
private theorem mul_mem_compactActionModes {F H : C(X,ℂ)} (hF : F ∈ compactActionModes U X)
    (hH : H ∈ compactActionModes U X) : F*H ∈ compactActionModes U X := by
  obtain ⟨χ,hχ⟩ := hF
  obtain ⟨ψ,hψ⟩ := hH
  exact ⟨χ*ψ,fun u x => by
    simp only [ContinuousMap.mul_apply,ContinuousMonoidHom.mul_apply,Circle.coe_mul,hχ,hψ]; ring⟩

/-- Uniform density of the span of all continuous eigenmodes for an arbitrary
compact metrizable abelian action, including compact fibers that are not tori. -/
theorem compact_action_mode_span_dense :
    (span ℂ (compactActionModes U X)).topologicalClosure = ⊤ := by
  classical
  borelize U
  let E := compactActionModes U X
  let A : StarSubalgebra ℂ C(X,ℂ) := {
    toSubalgebra := Algebra.adjoin ℂ E
    star_mem' := by
      change Algebra.adjoin ℂ E ≤ star (Algebra.adjoin ℂ E)
      apply adjoin_le
      intro f hf
      apply subset_adjoin
      obtain ⟨χ,hχ⟩ := hf
      refine ⟨χ⁻¹,fun u x => ?_⟩
      change conj (f (u • x)) = ((χ u)⁻¹ : Circle)*conj (f x)
      rw [hχ,map_mul,Circle.coe_inv_eq_conj] }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    let B : C(X,ℂ) := ⟨fun z => (dist z x : ℂ),Complex.continuous_ofReal.comp (continuous_id.dist continuous_const)⟩
    let f (z : X) : C(U,ℂ) := ⟨fun u => B (u • z),B.continuous.comp (continuous_id.smul continuous_const)⟩
    have hex : ∃ χ : ContinuousMonoidHom U Circle, compactActionMode B χ x ≠ compactActionMode B χ y := by
      by_contra! he
      have hh := compact_character_coefficient_injective (f x) (f y) he
      have heq := DFunLike.congr_fun hh 1
      change B ((1:U) • x) = B ((1:U) • y) at heq
      simp only [one_smul,B,ContinuousMap.coe_mk,dist_self] at heq
      exact hxy (dist_eq_zero.mp (Complex.ofReal_injective heq.symm)).symm
    obtain ⟨χ,hχ⟩ := hex
    exact ⟨_,⟨compactActionMode B χ,subset_adjoin (show compactActionMode B χ ∈ E from ⟨χ,compactActionMode_smul B χ⟩),rfl⟩,hχ⟩
  have he : A.toSubalgebra.toSubmodule = span ℂ E := by
    apply adjoin_eq_span_of_subset
    apply Subset.trans _ Submodule.subset_span
    intro v hv
    exact Submonoid.closure_induction (fun _ => id) (one_mem_compactActionModes U X)
      (fun _ _ _ _ => mul_mem_compactActionModes U X) hv
  rw [←he]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep)

/-- It suffices to prove integer dilation cancellation on each individual
vertical character of a continuous compact abelian action. -/
theorem integer_cancellation_of_compact_action_modes (z : ℕ → X)
    (h : ∀ F ∈ compactActionModes U X, IntegerDilationCancellation (fun n => (F (z n)).re))
    (F : C(X,ℂ)) : IntegerDilationCancellation (fun n => (F (z n)).re) := by
  classical
  let E := compactActionModes U X
  let b : E → C(X,ℂ) := Subtype.val
  have hd : (span ℂ (range b)).topologicalClosure = ⊤ := by
    rw [show range b = E from Subtype.range_coe]
    exact compact_action_mode_span_dense U X
  apply integer_cancellation_of_uniform_approx
  intro ε hε
  have hF : F ∈ closure (span ℂ (range b) : Set C(X,ℂ)) := by
    change F ∈ (span ℂ (range b)).topologicalClosure
    rw [hd]
    exact Submodule.mem_top
  obtain ⟨g,hg,he⟩ := Metric.mem_closure_iff.mp hF ε hε
  obtain ⟨w,hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  let k (i : E) : C(X,ℂ) := w i • b i
  let v (i : E) (n : ℕ) := (k i (z n)).re
  have hk (i : E) : IntegerDilationCancellation (v i) := by
    apply h
    obtain ⟨χ,hχ⟩ := i.property
    exact ⟨χ,fun u x => by change w i * i.val (u • x) = _; rw [hχ]; change _ = _ * (w i * i.val x); ring⟩
  refine ⟨∑ i ∈ w.support, v i,finite_sum_integer_cancellation w.support v (fun i _ => hk i),fun n => ?_⟩
  have hval : (∑ i ∈ w.support, v i) n = (g (z n)).re := by
    rw [←hw]
    simp only [Finset.sum_apply,Finsupp.sum,ContinuousMap.sum_apply,Complex.re_sum,v,k]
  rw [hval,←Complex.sub_re]
  rw [dist_eq_norm] at he
  exact (Complex.abs_re_le_norm _).trans (((F-g).norm_coe_le_norm (z n)).trans he.le)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory Function Filter Topology
open scoped ComplexConjugate

noncomputable section

variable {U : Type*} [CommGroup U] [TopologicalSpace U] [PreconnectedSpace U]

/-- Nontrivial characters of a connected group survive every positive power. -/
theorem exists_nontrivial_character_power (χ : ContinuousMonoidHom U Circle) (hχ : χ ≠ 1) (k : ℕ) (hk : 0 < k) :
    ∃ u : U, (χ u)^k ≠ 1 := by
  by_contra! h
  have hc := countable_circle_power_preimage (countable_singleton (1:Circle)) hk
  have hsub : range χ ⊆ (fun c : Circle => c^k) ⁻¹' {1} := by
    rintro _ ⟨u,rfl⟩
    exact h u
  have hs := hc.isTotallyDisconnected (range χ) hsub (isPreconnected_range χ.continuous)
  apply hχ
  exact ContinuousMonoidHom.ext (fun u => (hs (mem_range_self u) (mem_range_self 1)).trans χ.map_one)

private theorem character_distinct_powers_of_lt (χ : ContinuousMonoidHom U Circle) (hχ : χ ≠ 1)
    {r s : ℕ} (h : r < s) : ∃ u : U, (χ u)^r ≠ (χ u)^s := by
  obtain ⟨u,hu⟩ := exists_nontrivial_character_power χ hχ (s-r) (by omega)
  refine ⟨u,fun he => hu ?_⟩
  have hs : r+(s-r) = s := by omega
  rw [←hs,pow_add] at he
  exact (mul_eq_left.mp he.symm)

theorem exists_distinct_character_powers (χ : ContinuousMonoidHom U Circle) (hχ : χ ≠ 1)
    {r s : ℕ} (h : r ≠ s) : ∃ u : U, (χ u)^r ≠ (χ u)^s := by
  rcases lt_or_gt_of_ne h with h|h
  · exact character_distinct_powers_of_lt χ hχ h
  · obtain ⟨u,hu⟩ := character_distinct_powers_of_lt χ hχ h
    exact ⟨u,hu.symm⟩

private theorem integral_eq_zero_of_scalar_symmetry {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (t : Y → Y) (h : MeasurePreserving t μ μ) (f : Y → ℂ) (hf : AEStronglyMeasurable f μ)
    (c : ℂ) (hc : c ≠ 1) (he : ∀ x, f (t x) = c*f x) : (∫ x, f x ∂μ) = 0 := by
  have hm : (∫ x, f (t x) ∂μ) = ∫ x, f x ∂μ := by
    conv_rhs => rw [←h.map_eq]
    exact (integral_map h.measurable.aemeasurable (h.map_eq.symm ▸ hf)).symm
  simp_rw [he] at hm
  rw [integral_const_mul] at hm
  by_contra hn
  exact hc (mul_right_cancel₀ hn (hm.trans (one_mul _).symm))

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [MulAction U X]

/-- The two complex moments of a nontrivial mode vanish on a weighted
pair law, even when the connected compact vertical group is not a torus. -/
theorem connected_fiber_pair_moment_zero (μ : ProbabilityMeasure (X × X)) (r s : ℕ) (hrs : r ≠ s)
    (hinv : ∀ u : U, MeasurePreserving (fun x : X × X => (u^r • x.1,u^s • x.2)) μ.toMeasure μ.toMeasure)
    (F : C(X,ℂ)) (χ : ContinuousMonoidHom U Circle) (hχ : χ ≠ 1)
    (he : ∀ u x, F (u • x) = (χ u : ℂ)*F x) :
    (∫ x : X × X, (F x.1).re*(F x.2).re ∂μ.toMeasure) = 0 := by
  let ν := μ.toMeasure
  let f (x : X × X) := F x.1 * conj (F x.2)
  let g (x : X × X) := F x.1 * F x.2
  have hf : Continuous f := (F.continuous.comp continuous_fst).mul (Complex.continuous_conj.comp (F.continuous.comp continuous_snd))
  have hg : Continuous g := (F.continuous.comp continuous_fst).mul (F.continuous.comp continuous_snd)
  apply real_product_integral_of_two_zero_moments ν _ _ (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
  · obtain ⟨u,hu⟩ := exists_distinct_character_powers χ hχ hrs
    apply integral_eq_zero_of_scalar_symmetry ν _ (hinv u) f hf.aestronglyMeasurable
      ((((χ u)^r / (χ u)^s : Circle) : ℂ)) (fun hh => hu (div_eq_one.mp (Subtype.ext hh)))
    intro x
    simp only [f,he,map_pow,Circle.coe_div,Circle.coe_pow,map_mul]
    rw [←Circle.coe_inv_eq_conj (χ u),Circle.coe_inv,div_eq_mul_inv,inv_pow]
    ring
  · obtain ⟨u,hu⟩ := exists_nontrivial_character_power χ hχ (r+s) (by omega)
    apply integral_eq_zero_of_scalar_symmetry ν _ (hinv u) g hg.aestronglyMeasurable
      (((χ u)^(r+s) : Circle) : ℂ) (fun hh => hu (Subtype.ext hh))
    intro x
    simp only [g,he,map_pow,Circle.coe_mul,Circle.coe_pow,pow_add]
    ring

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Function Filter Topology

noncomputable section

variable {G K X U : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup K] [MetricSpace K] [CompactSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]

omit [IsTopologicalGroup G] in
/-- The actual time is ergodic on every surjective compact abelian quotient
on which the point stabilizer acts trivially. -/
theorem TimeStabilizerGenerates.ergodic_horizontal {Λ : Subgroup G} {a : G} (h : TimeStabilizerGenerates Λ a)
    (b : G →* K) (hb : Continuous b) (hs : Surjective b) (hk : Λ ≤ b.ker) :
    Ergodic (fun y => b a*y) (compactHaarProbability K) := by
  let R := (Subgroup.zpowers (b a)).topologicalClosure
  have hr := h (R.comap b) ((Subgroup.zpowers _).isClosed_topologicalClosure.preimage hb)
    (fun l hl => by change b l ∈ R; rw [show b l = 1 from hk hl]; exact R.one_mem)
    ((Subgroup.zpowers _).le_topologicalClosure (Subgroup.mem_zpowers _))
  have hR : R = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨g,rfl⟩ := hs z
    exact (show g ∈ R.comap b from hr ▸ Subgroup.mem_top g)
  apply ergodic_mul_left_of_denseRange_zpow
  rw [DenseRange,dense_iff_closure_eq]
  exact congrArg SetLike.coe hR

variable [WeaklyLocallyCompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
  [CommGroup U] [MetricSpace U] [CompactSpace U] [IsTopologicalGroup U] [PreconnectedSpace U]
  [MulAction U X] [ContinuousSMul U X]

/-- A nontrivial terminal character has orthogonal distinct dilations on
the given orbit, for every positive pair of integer dilations. -/
theorem HasHomogeneousPoweredLaws.nontrivial_mode {a : G} {x : X} (hl : HasHomogeneousPoweredLaws a x)
    (Λ : Subgroup G) [CompactSpace (G ⧸ Λ)] (b : G →* K) (hb : Continuous b) (hker : b.ker = horizontalStabilizerClosure Λ)
    (π : C(X,K)) (he : ∀ g, π (g • x) = b g*π x) (ha : Ergodic (fun y => b a*y) (compactHaarProbability K))
    (hg : Subgroup.closure (insert a (connectedComponent (1:G))) = ⊤)
    (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥)
    (θ : (⊤ : Subgroup G).lowerCentralSeries n →* U) (hθ : Continuous θ) (hd : DenseRange θ)
    (hΛ : ∀ d : (⊤ : Subgroup G).lowerCentralSeries n, d.val ∈ Λ → θ d = 1)
    (hasm : ∀ (d : (⊤ : Subgroup G).lowerCentralSeries n) (y : X), θ d • y = d.val⁻¹ • y)
    (F : C(X,ℂ)) (χ : ContinuousMonoidHom U Circle) (hχ : χ ≠ 1)
    (hF : ∀ u y, F (u • y) = (χ u : ℂ)*F y) :
    IntegerDilationCancellation (fun k : ℕ => (F (a^k • x)).re) := by
  apply DilationOrthogonal.integer_cancellation (B := ‖F‖) _
    (fun k => (Complex.abs_re_le_norm _).trans (F.norm_coe_le_norm _))
  intro p q _ _ hpq
  obtain ⟨S,μ,hσ,hat,him,hm,hlim⟩ := hl.horizontal_image b π he ha p q
  let : SigmaCompactSpace S := hσ
  have hi := powered_pair_law_preserves_central_fiber Λ b hb hker S p q a hg hat him n hn θ hθ hd hΛ μ (by
    intro d e hde
    simpa only [hasm,Prod.fst_inv,Prod.snd_inv] using hm (d.val,e.val)⁻¹ (S.inv_mem hde))
  have hne : p^(n+1) ≠ q^(n+1) := fun h => hpq ((pow_left_inj₀ (Nat.zero_le p) (Nat.zero_le q) (by omega : n+1 ≠ 0)).mp h)
  have hz := connected_fiber_pair_moment_zero μ (p^(n+1)) (q^(n+1)) hne hi F χ hχ hF
  let B : C(X × X,ℝ) := ⟨fun y => (F y.1).re*(F y.2).re,
    (Complex.continuous_re.comp (F.continuous.comp continuous_fst)).mul
      (Complex.continuous_re.comp (F.continuous.comp continuous_snd))⟩
  exact (show (∫ z, B z ∂μ.toMeasure) = 0 from hz) ▸ hlim B

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set Topology

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Projecting a closed discrete subgroup modulo a compact normal
subgroup leaves its image closed and discrete. No arithmetic condition
on the lattice coordinates is needed. -/
theorem lattice_image_mod_compact (Γ D : Subgroup G) [D.Normal] (hΓ : IsClosed (Γ : Set G))
    [DiscreteTopology Γ] (hD : IsCompact (D : Set G)) :
    let L := Γ.map (QuotientGroup.mk' D)
    IsClosed (L : Set (G ⧸ D)) ∧ DiscreteTopology L := by
  let q := QuotientGroup.mk' D
  let L := Γ.map q
  have hq : IsClosedMap q := QuotientGroup.isClosedMap_coe hD
  have hs : IsClosed (L : Set (G ⧸ D)) := hq _ hΓ
  let φ (g : Γ) : L := ⟨q g,⟨g,g.property,rfl⟩⟩
  have hc : IsClosedMap φ := (hq.comp hΓ.isClosedMap_subtype_val).subtype_mk _
  have ho : Surjective φ := by
    rintro ⟨_,g,hg,rfl⟩
    exact ⟨⟨g,hg⟩,rfl⟩
  refine ⟨hs,discreteTopology_iff_forall_isClosed.mpr fun U => ?_⟩
  rw [←image_preimage_eq U ho]
  exact hc _ (isClosed_discrete _)

omit [IsTopologicalGroup G] in
/-- Continuous image of a compact homogeneous space under enlargement
of its stabilizer. Neither subgroup needs to be normal. -/
theorem compact_cosets_of_larger_subgroup {Γ N : Subgroup G} (h : Γ ≤ N) [CompactSpace (G ⧸ Γ)] :
    CompactSpace (G ⧸ N) := by
  let q := Subgroup.quotientMapOfLE h
  have hc : Continuous q := (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.mpr
    (QuotientGroup.continuous_mk : Continuous (QuotientGroup.mk : G → G ⧸ N))
  have hs : Surjective q := by
    intro y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨QuotientGroup.mk g,rfl⟩
  exact hs.compactSpace hc

open scoped IsMulCommutative in
/-- Any vertical point outside the compact derived subgroup is separated
by a continuous character of the acting group trivial on the stabilizer.
The quotient used for separation is compact Hausdorff and abelian. -/
theorem horizontal_character_of_vertical_gap [SecondCountableTopology G] (Γ D V : Subgroup G) [D.Normal]
    (hΓ : IsClosed (Γ : Set G)) [CompactSpace (G ⧸ Γ)] (hD : IsCompact (D : Set G))
    (hcomm : commutator G ≤ D) (hDV : D ≤ V) (hVΓ : Disjoint V Γ)
    {v : G} (hv : v ∈ V) (hvn : v ∉ D) :
    ∃ χ : ContinuousMonoidHom G Circle, (∀ g ∈ Γ, χ g = 1) ∧ χ v ≠ 1 := by
  let q := QuotientGroup.mk' D
  let L := Γ.map q
  let N := L.comap q
  have hL : IsClosed (L : Set (G ⧸ D)) := QuotientGroup.isClosedMap_coe hD _ hΓ
  let : IsClosed (N : Set G) := hL.preimage QuotientGroup.continuous_mk
  let : IsMulCommutative (G ⧸ D) := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcomm
  let : CommGroup (G ⧸ D) := inferInstance
  let : N.Normal := Subgroup.normal_comap (H := L) q
  have hΓN : Γ ≤ N := fun g hg => ⟨g,hg,rfl⟩
  have hDN : D ≤ N := by
    intro d hd
    change q d ∈ L
    rw [show q d = 1 from (QuotientGroup.eq_one_iff _).mpr hd]
    exact L.one_mem
  have hvN : v ∉ N := by
    rintro ⟨g,hg,hgv⟩
    have hd : g⁻¹*v ∈ D := QuotientGroup.eq.mp hgv
    have hgV : g ∈ V := by
      have h := V.mul_mem hv (V.inv_mem (hDV hd))
      simpa only [mul_inv_rev,inv_inv,mul_inv_cancel_left] using h
    have hg1 : g = 1 := (Subgroup.disjoint_def.mp hVΓ hgV hg)
    exact hvn (by simpa only [hg1,inv_one,one_mul] using hd)
  let : CompactSpace (G ⧸ N) := compact_cosets_of_larger_subgroup hΓN
  let : IsMulCommutative (G ⧸ N) := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr (hcomm.trans hDN)
  let : CommGroup (G ⧸ N) := inferInstance
  let : MetricSpace (G ⧸ N) := TopologicalSpace.metrizableSpaceMetric _
  let π : ContinuousMonoidHom G (G ⧸ N) := ⟨QuotientGroup.mk' N,QuotientGroup.continuous_mk⟩
  obtain ⟨χ,hχ⟩ := compact_character_separates (show π v ≠ 1 from fun he => hvN ((QuotientGroup.eq_one_iff _).mp he))
  exact ⟨χ.comp π,fun g hg => by
    change χ (π g) = 1
    rw [show π g = 1 from (QuotientGroup.eq_one_iff _).mpr (hΓN hg),map_one],hχ⟩

end

end OddLogChowla

end
