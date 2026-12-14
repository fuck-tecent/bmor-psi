import Mathlib
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDilationStructure
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofPairLimitCentralSymmetry
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofStationaryPairPowers
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRotationLiftGroup

section

namespace OddLogChowla

open MeasureTheory Finset Filter AddCircle UnitAddTorus
open scoped Topology

noncomputable section

-- Mathlib's product Fourier coefficients use normalized Haar measure in each coordinate.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem fourier_integrable (f : C(UnitAddTorus d,E)) (n : d → ℤ) :
    Integrable (fun t : UnitAddTorus d => mFourier (-n) t • f t) volume :=
  Continuous.integrable_of_hasCompactSupport ((mFourier (-n)).continuous.smul f.continuous) (.of_compactSpace _)

private theorem mFourierCoeff_map (f : C(UnitAddTorus d,E)) (L : E →L[ℂ] ℂ) (n : d → ℤ) :
    mFourierCoeff (fun t => L (f t)) n = L (mFourierCoeff f n) := by
  rw [mFourierCoeff,mFourierCoeff,←L.integral_comp_comm (fourier_integrable f n)]
  simp only [map_smul]

/-- A continuous Banach-space-valued orbit on a finite-dimensional torus is pointwise in the
closed linear span of its vector-valued Fourier coefficients. The proof uses
scalar Fourier uniqueness on linear functionals of the quotient. -/
theorem mem_closedSpan_mFourierCoeff (f : C(UnitAddTorus d,E)) (t : UnitAddTorus d) :
    f t ∈ (Submodule.span ℂ (Set.range (mFourierCoeff f))).topologicalClosure := by
  let S := Submodule.span ℂ (Set.range (mFourierCoeff f))
  let V := S.topologicalClosure
  let : IsClosed (V : Set E) := S.isClosed_topologicalClosure
  apply (Submodule.Quotient.mk_eq_zero V).mp
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ)
  intro ℓ
  let L := ℓ.comp V.mkQL
  let g : C(UnitAddTorus d,ℂ) := ⟨fun t => L (f t),L.continuous.comp f.continuous⟩
  have hco : mFourierCoeff g = 0 := by
    funext n
    change mFourierCoeff (fun t => L (f t)) n = 0
    rw [mFourierCoeff_map]
    have hm : mFourierCoeff f n ∈ V := S.le_topologicalClosure (Submodule.subset_span ⟨n,rfl⟩)
    change ℓ (Submodule.Quotient.mk (mFourierCoeff f n) : E ⧸ V) = 0
    rw [(Submodule.Quotient.mk_eq_zero V).mpr hm,map_zero]
  have hs : Summable (mFourierCoeff g) := by rw [hco]; exact summable_zero
  have he := (hasSum_mFourier_series_apply_of_summable hs t).tsum_eq
  change g t = 0
  simpa only [hco,Pi.zero_apply,zero_smul,tsum_zero] using he.symm

theorem fourier_orbit_eigenvector (f : C(UnitAddTorus d,E))
    (ρ : UnitAddTorus d → E →L[ℂ] E) (horbit : ∀ s t, ρ s (f t) = f (s+t))
    (n : d → ℤ) (s : UnitAddTorus d) :
    ρ s (mFourierCoeff f n) = mFourier n s • mFourierCoeff f n := by
  have hadd (m : d → ℤ) (u v : UnitAddTorus d) : mFourier m (u+v) = mFourier m u*mFourier m v := by
    simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,zsmul_add,toCircle_add,
      Circle.coe_mul,Finset.prod_mul_distrib]
  have hchar (t : UnitAddTorus d) : mFourier n s * mFourier (-n) (s+t) = mFourier (-n) t := by
    rw [hadd,←mul_assoc,←mFourier_add,add_neg_cancel,mFourier_zero,ContinuousMap.one_apply,one_mul]
  unfold mFourierCoeff
  rw [←(ρ s).integral_comp_comm (fourier_integrable f n)]
  simp only [map_smul,horbit]
  rw [←integral_smul]
  rw [←integral_add_left_eq_self s (μ := volume)
    (f := fun t : UnitAddTorus d => mFourier n s • (mFourier (-n) t • f t))]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by dsimp only; rw [smul_smul,hchar]

/-- Uniform finite approximation when the Banach space is a space of
continuous functions in the supremum norm. Each summand is an exact
torus eigenvector, with its own integer frequency vector. -/
theorem exists_finite_vertical_sum (f : C(UnitAddTorus d,E))
    (ρ : UnitAddTorus d → E →L[ℂ] E) (horbit : ∀ s t, ρ s (f t) = f (s+t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset (d → ℤ)) (v : (d → ℤ) → E), (∀ n s, ρ s (v n) = mFourier n s • v n) ∧
      ‖f 0-∑ n ∈ I, v n‖ < ε := by
  have he := mem_closedSpan_mFourierCoeff f 0
  change f 0 ∈ closure (Submodule.span ℂ (Set.range (mFourierCoeff f)) : Set E) at he
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp he ε hε
  obtain ⟨w,hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  refine ⟨w.support,fun n => w n • mFourierCoeff f n,?_,?_⟩
  · intro n s
    rw [map_smul,fourier_orbit_eigenvector f ρ horbit,smul_comm]
  · rw [←hw,dist_eq_norm] at hd
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum] using hd

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset UnitAddTorus

noncomputable section

/-- On a compact space with a continuous vertical torus action, every
continuous observable is uniformly approximable by a finite sum of continuous
observables transforming under individual torus characters. -/
theorem continuous_vertical_approximation {d X : Type*} [Fintype d] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (τ : UnitAddTorus d → X → X)
    (hτ : Continuous (Function.uncurry τ)) (h0 : ∀ x, τ 0 x = x)
    (hadd : ∀ s t x, τ (s+t) x = τ s (τ t x)) (F : C(X,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset (d → ℤ)) (v : (d → ℤ) → C(X,ℂ)),
      (∀ n t x, v n (τ t x) = mFourier n t*v n x) ∧ ‖F-∑ n ∈ I, v n‖ < ε := by
  let orbit : C(UnitAddTorus d × X,ℂ) := ⟨fun z => F (τ z.1 z.2),F.continuous.comp hτ⟩
  let τ' (s : UnitAddTorus d) : C(X,X) := ⟨τ s,hτ.comp (continuous_const.prodMk continuous_id)⟩
  let ρ (s : UnitAddTorus d) := ContinuousMap.compCLM ℂ ℂ (τ' s)
  have hp (s t) : ρ s (orbit.curry t) = orbit.curry (s+t) := by
    ext x
    change F (τ t (τ s x)) = F (τ (s+t) x)
    rw [←hadd,add_comm t s]
  obtain ⟨I,v,hv,he⟩ := exists_finite_vertical_sum orbit.curry ρ hp hε
  refine ⟨I,v,fun n t x => congrArg (fun k : C(X,ℂ) => k x) (hv n t),?_⟩
  have he0 : orbit.curry 0 = F := by
    ext x
    change F (τ 0 x) = F x
    rw [h0]
  rwa [he0] at he

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

noncomputable section

variable {d X : Type*} [Fintype d] {τ : UnitAddTorus d → X → X}

def HasVerticalFrequency (τ : UnitAddTorus d → X → X) (F : X → ℂ) (m : d → ℤ) : Prop :=
  ∀ t x, F (τ t x) = mFourier m t*F x

theorem HasVerticalFrequency.mul {f g : X → ℂ} {m n : d → ℤ}
    (hf : HasVerticalFrequency τ f m) (hg : HasVerticalFrequency τ g n) :
    HasVerticalFrequency τ (fun x => f x*g x) (m+n) := by
  intro t x
  dsimp only
  rw [hf t x,hg t x,mFourier_add]
  ring

theorem HasVerticalFrequency.conj {f : X → ℂ} {m : d → ℤ} (hf : HasVerticalFrequency τ f m) :
    HasVerticalFrequency τ (fun x => conj (f x)) (-m) := by
  intro t x
  dsimp only
  rw [hf t x,map_mul,mFourier_neg]

theorem HasVerticalFrequency.comp_commuting {f : X → ℂ} {m : d → ℤ}
    (hf : HasVerticalFrequency τ f m) (S : X → X) (hS : ∀ t x, S (τ t x) = τ t (S x)) :
    HasVerticalFrequency τ (f ∘ S) m := by
  intro t x
  simpa only [Function.comp_apply,hS] using hf t (S x)

theorem exists_nontrivial_torus_character_value {m : d → ℤ} (hm : m ≠ 0) :
    ∃ t : UnitAddTorus d, mFourier m t ≠ 1 := by
  classical
  by_contra! h
  have he : mFourier m = mFourier (0 : d → ℤ) := by
    ext t
    rw [h,mFourier_zero,ContinuousMap.one_apply]
  apply hm
  apply (orthonormal_mFourier (d := d)).linearIndependent.injective
  unfold mFourierLp
  rw [he]

/-- A single measure-preserving translation with a nontrivial character
value suffices to annihilate the integral, including for singular laws. -/
theorem HasVerticalFrequency.integral_eq_zero_at [MeasurableSpace X] (μ : Measure X) (t : UnitAddTorus d)
    (hμ : MeasurePreserving (τ t) μ μ) {F : X → ℂ} (hF : Measurable F)
    {m : d → ℤ} (ht : mFourier m t ≠ 1) (hv : HasVerticalFrequency τ F m) :
    ∫ x, F x ∂μ = 0 := by
  have he := integral_map (μ := μ) (f := F) hμ.measurable.aemeasurable hF.aestronglyMeasurable
  rw [hμ.map_eq] at he
  have he' : (∫ x, F x ∂μ) = mFourier m t*(∫ x, F x ∂μ) := calc
    _ = ∫ x, F (τ t x) ∂μ := he
    _ = ∫ x, mFourier m t*F x ∂μ := integral_congr_ae (ae_of_all _ (hv t))
    _ = _ := integral_const_mul ..
  exact (mul_eq_zero.mp (show (mFourier m t-1)*(∫ x, F x ∂μ) = 0 by linear_combination -he')).resolve_left
    (sub_ne_zero.mpr ht)

/-- Invariance of the integrating measure under the actual torus action
annihilates every component of nonzero frequency. -/
theorem HasVerticalFrequency.integral_eq_zero [MeasurableSpace X] (μ : Measure X)
    (hμ : ∀ t, MeasurePreserving (τ t) μ μ) {F : X → ℂ} (hF : Measurable F)
    {m : d → ℤ} (hm : m ≠ 0) (hv : HasVerticalFrequency τ F m) :
    ∫ x, F x ∂μ = 0 := by
  obtain ⟨t,ht⟩ := exists_nontrivial_torus_character_value hm
  exact hv.integral_eq_zero_at μ t (hμ t) hF ht

/-- After passing to a vertical Fourier expansion, only resonant triples
can contribute to a three-point integral. -/
theorem integral_three_modes_eq_zero [MeasurableSpace X] (μ : Measure X)
    (hμ : ∀ t, MeasurePreserving (τ t) μ μ) {f g h : X → ℂ} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) {m n k : d → ℤ}
    (vf : HasVerticalFrequency τ f m) (vg : HasVerticalFrequency τ g n)
    (vh : HasVerticalFrequency τ h k) (hne : m+n+k ≠ 0) :
    ∫ x, f x*g x*h x ∂μ = 0 :=
  (vf.mul vg |>.mul vh).integral_eq_zero μ hμ ((hf.mul hg).mul hh) hne

/-- A dilated pair on a joining has zero mixed moment once the joining
measure has a vertical action with these distinct frequency vectors. -/
theorem integral_distinct_vertical_modes_eq_zero [MeasurableSpace X] (μ : Measure X)
    (hμ : ∀ t, MeasurePreserving (τ t) μ μ) {f g : X → ℂ} (hf : Measurable f)
    (hg : Measurable g) {m n : d → ℤ} (vf : HasVerticalFrequency τ f m)
    (vg : HasVerticalFrequency τ g n) (hne : m ≠ n) :
    ∫ x, f x*conj (g x) ∂μ = 0 :=
  (vf.mul vg.conj).integral_eq_zero μ hμ (hf.mul (Complex.continuous_conj.measurable.comp hg))
    (by simpa only [←sub_eq_add_neg] using sub_ne_zero.mpr hne)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory UnitAddTorus AddCircle
open scoped ComplexConjugate

noncomputable section

variable {d X : Type*} [Fintype d]

theorem mFourier_scale_argument (m : d → ℤ) (r : ℕ) (t : UnitAddTorus d) :
    mFourier m (r • t) = mFourier (r • m) t := by
  have hadd (s u : UnitAddTorus d) : mFourier m (s+u) = mFourier m s*mFourier m u := by
    simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,zsmul_add,toCircle_add,
      Circle.coe_mul,Finset.prod_mul_distrib]
  induction r with
  | zero => simp only [zero_smul,mFourier,ContinuousMap.coe_mk,Pi.zero_apply,fourier_eval_zero,
      fourier_zero,Finset.prod_const_one]
  | succ r ih => rw [succ_nsmul,succ_nsmul,hadd,ih,mFourier_add]

def weightedVerticalAction (τ : UnitAddTorus d → X → X) (p q : ℕ) (t : UnitAddTorus d) :
    X × X → X × X := Prod.map (τ (p • t)) (τ (q • t))

private theorem scale_frequency_ne {r s : ℕ} (hrs : r ≠ s) {m : d → ℤ} (hm : m ≠ 0) :
    r • m ≠ s • m := by
  intro he
  have hi : ∃ i, m i ≠ 0 := by by_contra! h; exact hm (funext h)
  obtain ⟨i,hi⟩ := hi
  have hi' := congrFun he i
  simp only [Pi.smul_apply,nsmul_eq_mul] at hi'
  exact hrs (by exact_mod_cast mul_right_cancel₀ hi hi')

private theorem scale_frequency_add_ne {r s : ℕ} (hrs : 0 < r+s) {m : d → ℤ} (hm : m ≠ 0) :
    r • m+s • m ≠ 0 := by
  rw [←add_nsmul]
  simpa only [zero_smul] using scale_frequency_ne (s := 0) hrs.ne' hm

/-- Conjugated and unconjugated products vanish on any joining invariant
under the indicated weighted torus rotations. Both vanishings are needed
for the product of the real parts. The invariance is an explicit hypothesis. -/
theorem weighted_vertical_moments_zero [MeasurableSpace X] (ν : Measure (X × X))
    (τ : UnitAddTorus d → X → X) {m : d → ℤ} (hm : m ≠ 0) {f g : X → ℂ}
    (hf : Measurable f) (hg : Measurable g) (vf : HasVerticalFrequency τ f m)
    (vg : HasVerticalFrequency τ g m) {r s : ℕ} (hrs : r ≠ s)
    (hinv : ∀ t, MeasurePreserving (weightedVerticalAction τ r s t) ν ν) :
    (∫ z : X × X, f z.1*conj (g z.2) ∂ν) = 0 ∧ (∫ z : X × X, f z.1*g z.2 ∂ν) = 0 := by
  have vl : HasVerticalFrequency (weightedVerticalAction τ r s) (fun z : X × X => f z.1) (r • m) := by
    intro t z
    change f (τ (r • t) z.1) = _
    rw [vf (r • t),mFourier_scale_argument]
  have vr : HasVerticalFrequency (weightedVerticalAction τ r s) (fun z : X × X => g z.2) (s • m) := by
    intro t z
    change g (τ (s • t) z.2) = _
    rw [vg (s • t),mFourier_scale_argument]
  have ml : Measurable (fun z : X × X => f z.1) := hf.comp measurable_fst
  have mr : Measurable (fun z : X × X => g z.2) := hg.comp measurable_snd
  exact ⟨integral_distinct_vertical_modes_eq_zero ν hinv ml mr vl vr (scale_frequency_ne hrs hm),
    (vl.mul vr).integral_eq_zero ν hinv (ml.mul mr) (scale_frequency_add_ne (by omega) hm)⟩

/-- For powers of two distinct dilations the weights differ in every
positive degree, without any primality requirement. -/
theorem weighted_vertical_powers_zero [MeasurableSpace X] (ν : Measure (X × X))
    (τ : UnitAddTorus d → X → X) {m : d → ℤ} (hm : m ≠ 0) {f g : X → ℂ}
    (hf : Measurable f) (hg : Measurable g) (vf : HasVerticalFrequency τ f m)
    (vg : HasVerticalFrequency τ g m) {p q k : ℕ} (hpq : p ≠ q) (hk : k ≠ 0)
    (hinv : ∀ t, MeasurePreserving (weightedVerticalAction τ (p^k) (q^k) t) ν ν) :
    (∫ z : X × X, f z.1*conj (g z.2) ∂ν) = 0 ∧ (∫ z : X × X, f z.1*g z.2 ∂ν) = 0 :=
  weighted_vertical_moments_zero ν τ hm hf hg vf vg
    (fun he => hpq ((pow_left_inj₀ (Nat.zero_le p) (Nat.zero_le q) hk).mp he)) hinv

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Filter UnitAddTorus
open scoped Topology ComplexConjugate

noncomputable section

variable {d X : Type*} [Fintype d] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Every sequence of cutoffs has a subsequence whose pair of dilated
orbits has a limiting law invariant under the specified weighted rotations.
The limiting law may depend on both the pair and the subsequence. -/
def HasWeightedPairLimits (z : ℕ → X) (τ : UnitAddTorus d → X → X) (k : ℕ) : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → p ≠ q → ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
    ∃ (v : ℕ → ℕ) (ν : ProbabilityMeasure (X × X)), StrictMono v ∧
      (∀ t, MeasurePreserving (weightedVerticalAction τ (p^k) (q^k) t) (ν : Measure (X × X)) ν) ∧
      ∀ φ : C(X × X,ℝ), Tendsto (fun j => integerMean (u (v j)) (fun n => φ (z (p*n),z (q*n))))
        atTop (𝓝 (∫ x, φ x ∂(ν : Measure (X × X))))

theorem real_orbit_dilation_orthogonal {z : ℕ → X} {τ : UnitAddTorus d → X → X}
    {k : ℕ} (hk : k ≠ 0) (hl : HasWeightedPairLimits z τ k) (F : C(X,ℂ))
    {m : d → ℤ} (hm : m ≠ 0) (hF : HasVerticalFrequency τ F m) :
    DilationOrthogonal (fun n => (F (z n)).re) := by
  intro p q hp hq hpq
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨v,ν,_,hν,ht⟩ := hl p q hp hq hpq u hu
  let G (w : X × X) := F w.1*conj (F w.2)
  let H (w : X × X) := F w.1*F w.2
  let φ : C(X × X,ℝ) := ⟨fun w => (F w.1).re*(F w.2).re,by fun_prop⟩
  have hG : Integrable G (ν : Measure (X × X)) := Continuous.integrable_of_hasCompactSupport
    (show Continuous G by dsimp [G]; fun_prop) (.of_compactSpace _)
  have hH : Integrable H (ν : Measure (X × X)) := Continuous.integrable_of_hasCompactSupport
    (show Continuous H by dsimp [H]; fun_prop) (.of_compactSpace _)
  obtain ⟨hg,hh⟩ := weighted_vertical_powers_zero (ν : Measure (X × X)) τ hm F.continuous.measurable
    F.continuous.measurable hF hF hpq hk hν
  have he (w) : φ w = (G w+H w).re/2 := by
    simp only [φ,G,H,ContinuousMap.coe_mk,Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hz : (∫ w, φ w ∂(ν : Measure (X × X))) = 0 := by
    have hGH : Integrable (fun w => G w+H w) (ν : Measure (X × X)) := hG.add hH
    have hr : (∫ w, (G w+H w).re ∂(ν : Measure (X × X))) =
        (∫ w, G w+H w ∂(ν : Measure (X × X))).re := integral_re hGH
    simp_rw [he]
    rw [integral_div,hr,integral_add hG hH]
    change ((∫ z : X × X, F z.1*conj (F z.2) ∂(ν : Measure (X × X)))+
      (∫ z : X × X, F z.1*F z.2 ∂(ν : Measure (X × X)))).re/2 = 0
    rw [hg,hh]
    simp
  refine ⟨v,?_⟩
  change Tendsto (fun j => integerMean (u (v j)) (fun n => φ (z (p*n),z (q*n)))) atTop (𝓝 0)
  simpa only [hz] using ht φ

/-- Once the weighted pair symmetry is available, integer dilation
cancellation for a continuous observable reduces to frequency zero. -/
theorem integer_cancellation_of_vertical_pair_limits (z : ℕ → X) (τ : UnitAddTorus d → X → X)
    (hτ : Continuous (Function.uncurry τ)) (h0 : ∀ x, τ 0 x = x)
    (hadd : ∀ s t x, τ (s+t) x = τ s (τ t x)) {k : ℕ} (hk : k ≠ 0)
    (hl : HasWeightedPairLimits z τ k)
    (hbase : ∀ G : C(X,ℂ), HasVerticalFrequency τ G 0 → IntegerDilationCancellation (fun n => (G (z n)).re))
    (F : C(X,ℂ)) : IntegerDilationCancellation (fun n => (F (z n)).re) := by
  apply integer_cancellation_of_uniform_approx
  intro ε hε
  obtain ⟨I,v,hv,he⟩ := continuous_vertical_approximation τ hτ h0 hadd F hε
  let f (m : d → ℤ) (n : ℕ) := (v m (z n)).re
  have hc (m : d → ℤ) : IntegerDilationCancellation (f m) := by
    by_cases hm : m = 0
    · subst m
      exact hbase (v 0) (hv 0)
    · apply (real_orbit_dilation_orthogonal hk hl (v m) hm (hv m)).integer_cancellation ‖v m‖
      exact fun n => (Complex.abs_re_le_norm _).trans ((v m).norm_coe_le_norm (z n))
  refine ⟨∑ m ∈ I, f m,finite_sum_integer_cancellation I f (fun m _ => hc m),?_⟩
  intro n
  have hb := (Complex.abs_re_le_norm ((F-∑ m ∈ I, v m) (z n))).trans
    (((F-∑ m ∈ I, v m).norm_coe_le_norm (z n)).trans he.le)
  simpa only [ContinuousMap.sub_apply,ContinuousMap.sum_apply,Complex.sub_re,Complex.re_sum,
    Finset.sum_apply,f] using hb

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set MeasureTheory Filter
open scoped Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

def circleTorusValues (t : UnitAddTorus ι) : ι → Circle := fun i => AddCircle.toCircle (t i)

omit [Fintype ι] in
theorem circleTorusValues_nsmul (r : ℕ) (t : UnitAddTorus ι) : circleTorusValues (r • t) = circleTorusValues t ^ r :=
  funext fun i => AddCircle.toCircle_nsmul (t i) r

omit [Fintype ι] in
theorem circleTorusValues_surjective : Surjective (circleTorusValues (ι := ι)) := by
  intro v
  let E := AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)
  exact ⟨fun i => E.symm (v i),funext fun i => (AddCircle.homeomorphCircle_apply one_ne_zero _).symm.trans (E.apply_symm_apply _)⟩

variable {H B : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  (p : H →* B) (e : p.ker →* (ι → Circle)) (z : (ι → Circle) →* p.ker)

def cosetVerticalAction (t : UnitAddTorus ι) (x : H ⧸ liftOriginLattice p e) := (z (circleTorusValues t)).val⁻¹ • x

variable [CompactSpace (H ⧸ liftOriginLattice p e)] [T2Space (H ⧸ liftOriginLattice p e)]
  [MeasurableSpace (H ⧸ liftOriginLattice p e)] [BorelSpace (H ⧸ liftOriginLattice p e)]

/-- On the actual continuous coset system, each point has the full
weighted pair-limit property with degree two. No coprimality or
connected-base assumption enters. -/
theorem coset_weighted_pair_limits (hp : Continuous p) (he : Continuous e) (hz : LeftInverse e z)
    (hzc : Continuous z) (hzC : ∀ v, (z v).val ∈ Subgroup.center H) (j : B → H) (hj : Measurable j)
    (hr : RightInverse j p) (h₂ : commutator H ≤ Subgroup.center H) (C : Subgroup H) [PreconnectedSpace C] (τ : H)
    (hV : ∀ v : ι → Circle, ∃ k : ↥(C ⊔ Subgroup.zpowers τ), k.val = (z v).val ∧ k ∈ (commutator ↥(C ⊔ Subgroup.zpowers τ)).topologicalClosure)
    (ha : Ergodic (fun x => p τ*x) (compactHaarProbability B)) (x : H ⧸ liftOriginLattice p e) :
    HasWeightedPairLimits (fun n : ℕ => (τ^n)⁻¹ • x) (cosetVerticalAction p e z) 2 := by
  intro r s _ _ _ u hu
  let π := pairCosetHorizontal p e hp
  obtain ⟨v,ν,hv,ht,hπ,hlim⟩ := coset_pair_subsequence p e hp τ ha r s (x,x) u hu
  refine ⟨v,ν,hv,fun t => ?_,fun f => ?_⟩
  · have h := pair_law_preserves_square_center p e z hp he hz hzc hzC j hj hr h₂ C τ hV ha r s
      (π (x,x)) ν ht hπ (circleTorusValues t)
    change MeasurePreserving (pairCentralStep p e z (circleTorusValues (r^2 • t),circleTorusValues (s^2 • t))) ν.toMeasure ν.toMeasure
    rwa [circleTorusValues_nsmul,circleTorusValues_nsmul,pow_two,pow_two]
  · have horbit (n : ℕ) : (poweredPairStep τ r s)^[n] (x,x) = ((τ^(r*n))⁻¹ • x,(τ^(s*n))⁻¹ • x) := by
      rw [poweredPairStep_iterate]
      simp only [poweredPairStep,←pow_mul,Nat.mul_comm n]
    simpa only [horbit] using hlim f

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set MeasureTheory Filter
open scoped Topology

noncomputable section

variable {H B V : Type*} [Group H] [CommGroup B] [MetricSpace B] [IsTopologicalGroup B]
  [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [CommGroup V]

def orbitBaseParam (R : Subgroup B) (r s : ℕ) (b : B × B) : C(R,B × B) :=
  (poweredBaseParam r s b).comp ⟨Subtype.val,continuous_subtype_val⟩

def orbitBaseLaw (R : Subgroup B) [CompactSpace R] (r s : ℕ) (b : B × B) : Measure (B × B) :=
  (compactHaarProbability R).map (orbitBaseParam R r s b)

instance (R : Subgroup B) [CompactSpace R] (r s : ℕ) (b : B × B) : IsProbabilityMeasure (orbitBaseLaw R r s b) :=
  (Measure.isProbabilityMeasure_map_iff (orbitBaseParam R r s b).continuous.measurable.aemeasurable).mpr inferInstance

variable (p : H →* B) (R : Subgroup B) [CompactSpace R] (r s : ℕ) (b : B × B)

theorem orbitBaseLaw_preserves (g : H) (hg : p g ∈ R) :
    MeasurePreserving (pairBaseShift p r s g) (orbitBaseLaw R r s b) (orbitBaseLaw R r s b) := by
  let u : R := ⟨p g,hg⟩
  have hp : MeasurePreserving (orbitBaseParam R r s b) (compactHaarProbability R) (orbitBaseLaw R r s b) :=
    ⟨(orbitBaseParam R r s b).continuous.measurable,rfl⟩
  exact hp.of_semiconj (measurePreserving_mul_left _ u) (fun y => poweredBaseParam_semiconj p r s b g y.val)
    (continuous_pairBaseShift p r s g).measurable

theorem orbitBaseLaw_ergodic (τ : H) (hτ : p τ ∈ R) (hd : DenseRange (fun n : ℤ => (⟨p τ,hτ⟩ : R)^n)) :
    Ergodic (pairBaseShift p r s τ) (orbitBaseLaw R r s b) := by
  let a : R := ⟨p τ,hτ⟩
  have hp : MeasurePreserving (orbitBaseParam R r s b) (compactHaarProbability R) (orbitBaseLaw R r s b) :=
    ⟨(orbitBaseParam R r s b).continuous.measurable,rfl⟩
  exact ergodic_ae_factor hp (ergodic_mul_left_of_denseRange_zpow hd (compactHaarProbability R))
    (continuous_pairBaseShift p r s τ).measurable (ae_of_all _ fun y => poweredBaseParam_semiconj p r s b τ y.val)

variable [TopologicalSpace H] [IsTopologicalGroup H] (e : p.ker →* V)
  [CompactSpace (H ⧸ liftOriginLattice p e)] [T2Space (H ⧸ liftOriginLattice p e)]
  [SecondCountableTopology (H ⧸ liftOriginLattice p e)] [MeasurableSpace (H ⧸ liftOriginLattice p e)]
  [BorelSpace (H ⧸ liftOriginLattice p e)]

/-- Pair empirical measures for arbitrary time, including a nonergodic
rotation on the ambient base. Their horizontal marginals are determined
by the closed cyclic subgroup of the actual time projection. -/
theorem restricted_coset_pair_subsequence (hp : Continuous p) (τ : H) (hτ : p τ ∈ R)
    (hd : DenseRange (fun n : ℤ => (⟨p τ,hτ⟩ : R)^n))
    (x : (H ⧸ liftOriginLattice p e) × (H ⧸ liftOriginLattice p e)) (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) :
    let T := poweredPairStep (Q := H ⧸ liftOriginLattice p e) τ r s
    let π := pairCosetHorizontal p e hp
    ∃ (v : ℕ → ℕ) (ν : ProbabilityMeasure ((H ⧸ liftOriginLattice p e) × (H ⧸ liftOriginLattice p e))),
      StrictMono v ∧ MeasurePreserving T (ν : Measure _) ν ∧ MeasurePreserving π (ν : Measure _) (orbitBaseLaw R r s (π x)) ∧
      ∀ f : C(_,ℝ), Tendsto (fun j => integerMean (u (v j)) (fun n => f (T^[n] x))) atTop (𝓝 (∫ y, f y ∂(ν : Measure _))) := by
  intro T π
  let a : R := ⟨p τ,hτ⟩
  obtain ⟨v,ν,hv,hν,_,ht⟩ := integer_orbit_subsequence T (continuous_poweredPairStep τ r s) x u hu
  refine ⟨v,ν,hv,hν,?_,ht⟩
  apply orbit_factor_haar_marginal a (ergodic_mul_left_of_denseRange_zpow hd (compactHaarProbability R))
    1 (orbitBaseParam R r s (π x)) π (fun n => T^[n] x) _ ν (u ∘ v) (hu.comp hv.tendsto_atTop) ht
  intro n
  rw [mul_left_iterate_apply_one]
  change pairCosetHorizontal p e hp ((poweredPairStep τ r s)^[n] x) = _
  rw [poweredPairStep_iterate,poweredPairStep_horizontal]
  simp [pairBaseShift,orbitBaseParam,poweredBaseParam,π,a]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set MeasureTheory Filter
open scoped Topology

noncomputable section

variable {ι X : Type*} [Fintype ι] [TopologicalSpace X] [MeasurableSpace X]

/-- Weighted subsequential pair limits with invariance under a specified
set of vertical directions. On products this set can be a proper subtorus. -/
def HasWeightedPairLimitsOn (W : Set (UnitAddTorus ι)) (x : ℕ → X) (A : UnitAddTorus ι → X → X) (k : ℕ) : Prop :=
  ∀ r s : ℕ, 0 < r → 0 < s → r ≠ s → ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
    ∃ (v : ℕ → ℕ) (ν : ProbabilityMeasure (X × X)), StrictMono v ∧
      (∀ t ∈ W, MeasurePreserving (weightedVerticalAction A (r^k) (s^k) t) (ν : Measure (X × X)) ν) ∧
      ∀ f : C(X × X,ℝ), Tendsto (fun j => integerMean (u (v j)) (fun n => f (x (r*n),x (s*n))))
        atTop (𝓝 (∫ y, f y ∂(ν : Measure (X × X))))

variable {H B : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [CommGroup B] [MetricSpace B] [IsTopologicalGroup B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  (p : H →* B) (e : p.ker →* (ι → Circle)) (z : (ι → Circle) →* p.ker)
  [CompactSpace (H ⧸ liftOriginLattice p e)] [T2Space (H ⧸ liftOriginLattice p e)]
  [MeasurableSpace (H ⧸ liftOriginLattice p e)] [BorelSpace (H ⧸ liftOriginLattice p e)]

/-- For arbitrary time the same empirical limit is invariant in all
directions lifted from the closed derived group above its own horizontal
orbit. This includes the diagonal starting point of each orbit product. -/
theorem coset_weighted_pair_limits_on (hp : Continuous p) (he : Continuous e) (hz : LeftInverse e z)
    (hzc : Continuous z) (hzC : ∀ v, (z v).val ∈ Subgroup.center H) (j : B → H) (hj : Measurable j)
    (hr : RightInverse j p) (h₂ : commutator H ≤ Subgroup.center H) (τ : H)
    (R : Subgroup B) [CompactSpace R] (hτ : p τ ∈ R) (hd : DenseRange (fun n : ℤ => (⟨p τ,hτ⟩ : R)^n))
    (C : Subgroup H) [PreconnectedSpace C] (hC : C ≤ R.comap p)
    (W : Set (UnitAddTorus ι))
    (hW : ∀ t ∈ W, ∃ k : ↥(C ⊔ Subgroup.zpowers τ), k.val = (z (circleTorusValues t)).val ∧
      k ∈ (commutator ↥(C ⊔ Subgroup.zpowers τ)).topologicalClosure) (x : H ⧸ liftOriginLattice p e) :
    HasWeightedPairLimitsOn W (fun n : ℕ => (τ^n)⁻¹ • x) (cosetVerticalAction p e z) 2 := by
  intro r s _ _ _ u hu
  let π := pairCosetHorizontal p e hp
  obtain ⟨v,ν,hv,ht,hπ,hlim⟩ := restricted_coset_pair_subsequence p R r s e hp τ hτ hd (x,x) u hu
  let b := π (x,x)
  refine ⟨v,ν,hv,fun t ht' => ?_,fun f => ?_⟩
  · have h := pair_law_preserves_derived_direction p e z hp he hz hzc hzC j hj hr h₂ C τ r s
      (orbitBaseLaw R r s b) (orbitBaseLaw_ergodic p R r s b τ hτ hd)
      (fun g => orbitBaseLaw_preserves p R r s b g.val (hC g.property)) ν ht hπ (circleTorusValues t) (hW t ht')
    change MeasurePreserving (pairCentralStep p e z (circleTorusValues (r^2 • t),circleTorusValues (s^2 • t))) ν.toMeasure ν.toMeasure
    rwa [circleTorusValues_nsmul,circleTorusValues_nsmul,pow_two,pow_two]
  · have horbit (n : ℕ) : (poweredPairStep τ r s)^[n] (x,x) = ((τ^(r*n))⁻¹ • x,(τ^(s*n))⁻¹ • x) := by
      rw [poweredPairStep_iterate]
      simp only [poweredPairStep,←pow_mul,Nat.mul_comm n]
    simpa only [horbit] using hlim f

end

end OddLogChowla

end
