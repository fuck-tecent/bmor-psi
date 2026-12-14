import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRelativeSquare
import Mathlib
import Conjectures.Goldbach.Tao2016LogAveragedTwoPointChowla.LogMeasure

section

namespace OddLogChowla

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory MeasureTheory

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}

/-- A measure-preserving map that fixes the sets of a factor preserves each conditional law,
with the almost-everywhere assertion allowed to depend on the tested measurable set. -/
theorem condExpKernel_preimage_ae [StandardBorelSpace X] [IsFiniteMeasure μ] (hm : m ≤ mX)
    {U : X → X} (hU : MeasurePreserving U μ μ)
    (hfix : ∀ s, MeasurableSet[m] s → U ⁻¹' s =ᵐ[μ] s) {s : Set X} (hs : MeasurableSet s) :
    (fun x => condExpKernel μ m x (U ⁻¹' s)) =ᵐ[μ.trim hm] fun x => condExpKernel μ m x s := by
  have hp := hU.measurable hs
  have hi (t : Set X) (ht : MeasurableSet t) : Integrable (t.indicator (fun _ : X => (1 : ℝ))) μ :=
    (integrable_const 1).indicator ht
  have hcond : μ⟦s | m⟧ =ᵐ[μ] μ⟦U ⁻¹' s | m⟧ := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hm (hi _ hp) (fun _ _ _ => integrable_condExp.integrableOn) _
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro t ht _
    rw [setIntegral_condExp hm (hi s hs) ht]
    change (∫ x, s.indicator (1 : X → ℝ) x ∂μ.restrict t) = ∫ x, (U ⁻¹' s).indicator (1 : X → ℝ) x ∂μ.restrict t
    rw [integral_indicator_one hs,integral_indicator_one hp,
      measureReal_restrict_apply hs,measureReal_restrict_apply hp]
    have he : (U ⁻¹' s) ∩ t =ᵐ[μ] U ⁻¹' (s ∩ t) := by
      rw [preimage_inter]
      filter_upwards [hfix t ht] with x hx
      exact and_congr_right fun _ => hx.symm
    rw [measureReal_congr he,hU.measureReal_preimage (hs.inter (hm _ ht)).nullMeasurableSet]
  have htrim := StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm
    stronglyMeasurable_condExp stronglyMeasurable_condExp hcond
  filter_upwards [condExpKernel_ae_eq_trim_condExp hm hp,condExpKernel_ae_eq_trim_condExp hm hs,htrim]
    with x hp' hs' he
  exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp (hp'.trans (he.symm.trans hs'.symm))

theorem condExpKernel_preimage [StandardBorelSpace X] [IsFiniteMeasure μ] (hm : m ≤ mX)
    {U : X → X} (hU : MeasurePreserving U μ μ) (hfix : ∀ s, MeasurableSet[m] s → U ⁻¹' s = s)
    {s : Set X} (hs : MeasurableSet s) :
    (fun x => condExpKernel μ m x (U ⁻¹' s)) =ᵐ[μ.trim hm] fun x => condExpKernel μ m x s :=
  condExpKernel_preimage_ae hm hU (fun t ht => by rw [hfix t ht]) hs

theorem relativeSquare_rectangle [StandardBorelSpace X] [IsFiniteMeasure μ] (hm : m ≤ mX)
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    relativeSquare μ hm (s ×ˢ t) = ∫⁻ x, condExpKernel μ m x s * condExpKernel μ m x t ∂μ.trim hm := by
  unfold relativeSquare
  rw [Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _)]
  simp only [Kernel.prod_apply_prod]

/-- Independent transformations on the two sides preserve the relative square if both fix the factor. -/
theorem relativeSquare_preserves_ae [StandardBorelSpace X] [IsProbabilityMeasure μ] (hm : m ≤ mX)
    {U V : X → X} (hU : MeasurePreserving U μ μ) (hV : MeasurePreserving V μ μ)
    (hUfix : ∀ s, MeasurableSet[m] s → U ⁻¹' s =ᵐ[μ] s)
    (hVfix : ∀ s, MeasurableSet[m] s → V ⁻¹' s =ᵐ[μ] s) :
    MeasurePreserving (Prod.map U V) (relativeSquare μ hm) (relativeSquare μ hm) := by
  have hmapp := hU.measurable.prodMap hV.measurable
  refine ⟨hmapp,Measure.ext_prod fun {s t} hs ht => ?_⟩
  rw [Measure.map_apply hmapp (hs.prod ht),preimage_prod_map_prod,
    relativeSquare_rectangle hm (hU.measurable hs) (hV.measurable ht),relativeSquare_rectangle hm hs ht]
  exact lintegral_congr_ae ((condExpKernel_preimage_ae hm hU hUfix hs).mul (condExpKernel_preimage_ae hm hV hVfix ht))

theorem relativeSquare_preserves [StandardBorelSpace X] [IsProbabilityMeasure μ] (hm : m ≤ mX)
    {U V : X → X} (hU : MeasurePreserving U μ μ) (hV : MeasurePreserving V μ μ)
    (hUfix : ∀ s, MeasurableSet[m] s → U ⁻¹' s = s) (hVfix : ∀ s, MeasurableSet[m] s → V ⁻¹' s = s) :
    MeasurePreserving (Prod.map U V) (relativeSquare μ hm) (relativeSquare μ hm) :=
  relativeSquare_preserves_ae hm hU hV (fun s hs => by rw [hUfix s hs])
    (fun s hs => by rw [hVfix s hs])

/-- Sets invariant under one unit of an integer action are invariant under all signed times. -/
theorem StationaryIntAction.preimage_invariant (T : StationaryIntAction X μ) (t : ℤ)
    (s : Set X) (hs : MeasurableSet[MeasurableSpace.invariants (T.shift 1)] s) : T.shift t ⁻¹' s = s := by
  have hn (n : ℕ) : T.shift (n : ℤ) ⁻¹' s = s := by
    rw [← T.iterate_one]
    exact (MeasurableSpace.le_invariants_iterate (T.shift 1) n s hs).2
  cases t with
  | ofNat n => exact hn n
  | negSucc n =>
    have he := congrArg (fun u : Set X => T.shift (Int.negSucc n) ⁻¹' u) (hn (n+1))
    rw [← preimage_comp] at he
    have hid : T.shift ((n+1 : ℕ) : ℤ) ∘ T.shift (Int.negSucc n) = id := by
      funext x
      rw [Function.comp_apply,← T.shift_add,show ((n+1 : ℕ) : ℤ)+Int.negSucc n = 0 by omega,T.shift_zero]
      rfl
    rw [hid,preimage_id] at he
    exact he.symm

/-- One Host–Kra cube extension, including the genuine diagonal integer action. -/
def StationaryIntAction.cubeStep [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (T : StationaryIntAction X μ) : StationaryIntAction (X × X)
      (relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))) where
  shift t := Prod.map (T.shift t) (T.shift t)
  shift_zero z := by rcases z with ⟨x,y⟩; simp [T.shift_zero]
  shift_add a b z := by rcases z with ⟨x,y⟩; simp [T.shift_add]
  preserves t := relativeSquare_preserves _ (T.preserves t) (T.preserves t)
    (T.preimage_invariant t) (T.preimage_invariant t)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory Filter
open scoped MeasureTheory

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

/-- An almost invariant real observable has a strictly invariant measurable version.
Use a common full-measure set for all integer translates of the original equality. -/
theorem measurable_invariant_version (T : StationaryIntAction X μ) {f : X → ℝ} (hf : Measurable f)
    (hinv : f ∘ T.shift 1 =ᵐ[μ] f) : AEStronglyMeasurable[MeasurableSpace.invariants (T.shift 1)] f μ := by
  classical
  let s := {x : X | ∀ k : ℤ, f (T.shift (1+k) x) = f (T.shift k x)}
  have hm : MeasurableSet s := by
    simp only [s,Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_eq_fun (hf.comp (T.preserves _).measurable)
      (hf.comp (T.preserves _).measurable)
  have hae : ∀ᵐ x ∂μ, x ∈ s := by
    apply ae_all_iff.mpr
    intro k
    have h := (T.preserves k).quasiMeasurePreserving.ae_eq_comp hinv
    filter_upwards [h] with x hx
    change f (T.shift 1 (T.shift k x)) = f (T.shift k x) at hx
    simpa only [T.shift_add] using hx
  have hiff (x : X) : T.shift 1 x ∈ s ↔ x ∈ s := by
    constructor
    · intro hx k
      simpa only [← T.shift_add,sub_add_cancel,show 1+(k-1)+1 = 1+k by omega] using hx (k-1)
    · intro hx k
      simpa only [← T.shift_add,add_assoc] using hx (k+1)
  let g := s.indicator f
  have hcomp : g ∘ T.shift 1 = g := by
    funext x
    by_cases hx : x ∈ s
    · simp only [g,Function.comp_apply,indicator_of_mem hx,indicator_of_mem ((hiff x).mpr hx)]
      simpa only [add_zero,T.shift_zero] using hx 0
    · simp only [g,Function.comp_apply,indicator_of_notMem hx,indicator_of_notMem (mt (hiff x).mp hx)]
  have hgm : Measurable[MeasurableSpace.invariants (T.shift 1)] g :=
    MeasurableSpace.measurable_invariants_dom.mpr ⟨hf.indicator hm,fun t _ => by rw [hcomp]⟩
  exact ⟨g,hgm.stronglyMeasurable,hae.mono fun x hx => (indicator_of_mem hx f).symm⟩

/-- The fixed space of the Koopman operator is exactly the subspace of invariant-measurable L² functions. -/
theorem koopman_fixed_eq_lpMeas (T : StationaryIntAction X μ) :
    T.koopman.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) =
      lpMeas ℝ ℝ (MeasurableSpace.invariants (T.shift 1)) 2 μ := by
  ext v
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  change (Lp.compMeasurePreserving (T.shift 1) (T.preserves 1) v = v) ↔ _
  have he := Lp.coeFn_compMeasurePreserving v (T.preserves 1)
  constructor
  · intro hv
    rw [hv] at he
    exact measurable_invariant_version T (Lp.stronglyMeasurable v).measurable he.symm
  · rintro ⟨g,hgm,hg⟩
    apply Lp.ext
    have hgf := MeasurableSpace.comp_eq_of_measurable_invariants hgm.measurable
    have hcomp := (T.preserves 1).quasiMeasurePreserving.ae_eq_comp hg
    rw [hgf] at hcomp
    exact he.trans (hcomp.trans hg.symm)

/-- Pulling out the fixed part in L² gives the ordinary conditional expectation on invariant sets. -/
theorem koopman_projection_ae_condExp [IsFiniteMeasure μ] (T : StationaryIntAction X μ)
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ((T.koopman.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto (hf.toLp f) : Lp ℝ 2 μ)
      =ᵐ[μ] μ[f | MeasurableSpace.invariants (T.shift 1)] := by
  let v := hf.toLp f
  have hI := MeasurableSpace.invariants_le (T.shift 1)
  let : Fact (MeasurableSpace.invariants (T.shift 1) ≤ mX) := ⟨hI⟩
  have he (K J : Submodule ℝ (Lp ℝ 2 μ)) [K.HasOrthogonalProjection] [J.HasOrthogonalProjection]
      (hKJ : K = J) : (K.orthogonalProjectionOnto v : Lp ℝ 2 μ) = (J.orthogonalProjectionOnto v : Lp ℝ 2 μ) := by
    subst J
    rfl
  change ((T.koopman.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto v : Lp ℝ 2 μ) =ᵐ[μ] _
  rw [he _ _ (koopman_fixed_eq_lpMeas T)]
  exact hf.condExpL2_ae_eq_condExp hI

/-- The first dynamical power is the second moment of the conditional expectation on the
invariant sets, including nonergodic probability measures. -/
theorem invariantPower_eq_condExp_sq [IsFiniteMeasure μ] (T : StationaryIntAction X μ)
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    invariantPower T f = ∫ x, (μ[f | MeasurableSpace.invariants (T.shift 1)] x)^2 ∂μ := by
  let w : Lp ℝ 2 μ := (T.koopman.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto (hf.toLp f)
  have hae : (w : X → ℝ) =ᵐ[μ] μ[f | MeasurableSpace.invariants (T.shift 1)] := koopman_projection_ae_condExp T hf
  simp only [invariantPower,dite_eq_left hf]
  change ‖w‖^2 = _
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (hae.mono fun x hx => by simp only [Real.inner_apply,hx,sq])

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Filter
open scoped Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The ordinary squared four-corner average is bounded by the order-two
Host–Kra power of the first derivative, even on nonergodic systems. -/
theorem rectangleLagMean_le_power_two (T : StationaryIntAction X μ) {g : X → ℝ}
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (p : ℕ) :
    rectangleLagMean T g p ≤ realHostKraPower T 2 (lagDerivative T p g) := by
  let v := lagDerivative T p g
  let w (q : ℕ) := lagDerivative T q v
  have hm (q) : Measurable (w q) := lagDerivative_measurable T q (lagDerivative_measurable T p hg)
  have hw (q) := lagDerivative_unit T q (lagDerivative_unit T p hb)
  have hL (q) : MemLp (w q) 2 μ := boundedReal_memLp_two (hm q).aestronglyMeasurable (hw q)
  have he (q : ℕ) : rectangleCorrelation T g p q = ∫ x, w q x ∂μ := by
    simp only [w,v,lagDerivative,rectangleCorrelation,T.shift_add]
  let l (K : ℕ) := windowMean K (fun q : ℕ => (rectangleCorrelation T g p q)^2)
  let u (K : ℕ) := windowMean K (fun q => realHostKraPower T 1 (w q))
  have hlo (K) : 0 ≤ l K := windowMean_nonneg _ (fun _ => sq_nonneg _)
  have hup (K) : u K ≤ 1 := (windowMean_unitInterval _
    (fun q => realHostKraPower_unitInterval T 1 (hm q) (hw q)) K).2
  have hle (K) : l K ≤ u K := windowMean_mono _ fun q _ => by
    rw [he]
    exact sq_integral_le_invariantPower T (hL q)
  have hl : atTop.IsBoundedUnder (· ≥ ·) l := ⟨0,show ∀ᶠ K in atTop, 0 ≤ l K from Eventually.of_forall hlo⟩
  have hu : atTop.IsBoundedUnder (· ≤ ·) u := ⟨1,show ∀ᶠ K in atTop, u K ≤ 1 from Eventually.of_forall hup⟩
  exact limsup_le_limsup (Eventually.of_forall hle) hl.isCoboundedUnder_flip hu

/-- The characteristic-factor estimate for three-point correlations with
arbitrary distinct integer slopes. It uses the recursive order-three
Host–Kra power, and does not require an ergodic decomposition. -/
theorem triple_squareMean_zero_of_power_three (T : StationaryIntAction X μ)
    (a b : ℤ) (ha : a ≠ 0) (hab : a ≠ b) (f g h : X → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfb : ∀ x, |f x| ≤ 1) (hgb : ∀ x, |g x| ≤ 1) (hhb : ∀ x, |h x| ≤ 1)
    (hzero : realHostKraPower T 3 g = 0) :
    Tendsto (fun N => windowMean N (fun n =>
      (∫ x, f x*(g (T.shift (a*n) x)*h (T.shift (b*n) x)) ∂μ)^2)) atTop (𝓝 0) := by
  apply triple_squareMean_zero_of_iterated_lags T a b ha hab f g h hf hg hh hfb hgb hhb
    (rectangleLagMean T g) (tendsto_rectangleLagMean T hg hgb)
  let u (H : ℕ) := windowMean H (fun p => realHostKraPower T 2 (lagDerivative T p g))
  have hu (H) : u H ≤ 1 := (windowMean_unitInterval _ (fun p => realHostKraPower_unitInterval T 2
    (lagDerivative_measurable T p hg) (lagDerivative_unit T p hgb)) H).2
  have hub : atTop.IsBoundedUnder (· ≤ ·) u := ⟨1,show ∀ᶠ H in atTop, u H ≤ 1 from Eventually.of_forall hu⟩
  have hn (p) : 0 ≤ rectangleLagMean T g p := ge_of_tendsto' (tendsto_rectangleLagMean T hg hgb p)
    (fun _ => windowMean_nonneg _ (fun _ => sq_nonneg _))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlt : limsup u atTop < ε := (show limsup u atTop = 0 from hzero).trans_lt hε
  filter_upwards [eventually_lt_of_limsup_lt hlt hub] with H hH
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (windowMean_nonneg _ hn)]
  exact (windowMean_mono H fun p _ => rectangleLagMean_le_power_two T hg hgb p).trans_lt hH

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Tao2016Chowla

noncomputable section

def liou (n : ℕ) : ℝ := (ArithmeticFunction.liouville n : ℤ)

theorem liou_eq {n : ℕ} (hn : n ≠ 0) :
    liou n = (-1 : ℝ) ^ n.primeFactorsList.length := by
  simp [liou, ArithmeticFunction.liouville_apply hn, ArithmeticFunction.cardFactors_apply]

theorem abs_liou (n : ℕ) : |liou n| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [liou]
  · simp [liou_eq hn, abs_pow]

theorem liou_prime_mul {p : ℕ} (hp : p.Prime) (n : ℕ) : liou (p*n) = -liou n := by
  simp [liou, ArithmeticFunction.liouville_apply_mul, ArithmeticFunction.liouville_apply hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp]

variable {k : ℕ}

def blockProd (h : Fin (2*k+1) → ℕ) (a n : ℕ) : ℝ :=
  ∏ j, liou (n + a * h j)

def rawCorr (h : Fin (2*k+1) → ℕ) (a N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, blockProd h a n / (n : ℝ)

def scaledCorr (h : Fin (2*k+1) → ℕ) (a N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, logW N n * blockProd h a n

theorem abs_blockProd (h : Fin (2*k+1) → ℕ) (a n : ℕ) : |blockProd h a n| ≤ 1 := by
  unfold blockProd
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_liou _)

theorem blockProd_prime_mul (h : Fin (2*k+1) → ℕ) {p : ℕ} (hp : p.Prime) (a n : ℕ) :
    blockProd h (p*a) (p*n) = -blockProd h a n := by
  have oddPower : (-1 : ℝ) ^ (2*k+1) = -1 := by rw [pow_add, pow_mul]; norm_num
  unfold blockProd
  calc
    ∏ j, liou (p*n + p*a*h j) = ∏ j, ((-1 : ℝ) * liou (n + a*h j)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_assoc, ← mul_add, liou_prime_mul hp, neg_one_mul]
    _ = -(∏ j, liou (n + a*h j)) := by
      rw [Finset.prod_mul_distrib]
      simp [oddPower]

theorem blockProd_of_dvd (h : Fin (2*k+1) → ℕ) {p n : ℕ} (hp : p.Prime) (a : ℕ)
    (hn : p ∣ n) : blockProd h a (n/p) = -blockProd h (p*a) n := by
  rcases hn with ⟨m, rfl⟩
  rw [Nat.mul_div_cancel_left _ hp.pos, blockProd_prime_mul h hp, neg_neg]

theorem rawCorr_dvd (h : Fin (2*k+1) → ℕ) {p : ℕ} (hp : p.Prime) (a N : ℕ) :
    ∑ n ∈ (Icc 1 N).filter (p ∣ ·), blockProd h (p*a) n / (n : ℝ) =
      -(rawCorr h a (N/p) / (p : ℝ)) := by
  unfold rawCorr
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_nbij (fun m => p*m) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm₁, hm₂⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hm₁,
      (Nat.mul_le_mul_left p hm₂).trans (Nat.mul_div_le N p)⟩, dvd_mul_right p m⟩
  · intro m _ n _ e
    exact Nat.eq_of_mul_eq_mul_left hp.pos e
  · intro n hn
    obtain ⟨hI, m, rfl⟩ := mem_filter.mp hn
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hI
    exact ⟨m, mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hpos,
      (Nat.le_div_iff_mul_le hp.pos).mpr (mul_comm p m ▸ hle)⟩, rfl⟩
  · intro m _
    rw [blockProd_prime_mul h hp, Nat.cast_mul]
    simp only [div_eq_mul_inv, mul_inv_rev, neg_mul, mul_assoc]

theorem scaledCorr_dvd_error (h : Fin (2*k+1) → ℕ) {p N : ℕ} (hp : p.Prime)
    (hN : 1 ≤ N) (a : ℕ) :
    |scaledCorr h a N + ∑ n ∈ (Icc 1 N).filter (p ∣ ·),
      logW N n * (p : ℝ) * blockProd h (p*a) n| ≤ (Real.log (p : ℝ) + 2) / logH N := by
  have e := log_prime_dilation hp.two_le hN (blockProd h a) (abs_blockProd h a)
  have changeSign :
      (∑ n ∈ (Icc 1 N).filter (p ∣ ·), logW N n * (p : ℝ) * blockProd h a (n/p)) =
      -(∑ n ∈ (Icc 1 N).filter (p ∣ ·), logW N n * (p : ℝ) * blockProd h (p*a) n) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [blockProd_of_dvd h hp a (mem_filter.mp hn).2, mul_neg]
  rw [changeSign, sub_neg_eq_add] at e
  exact e

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Tao2016Chowla

noncomputable section

def meanLog (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Icc 1 N, logW N n * f n

def residue {p : ℕ} (hp : 0 < p) (n : ℕ) : Fin p :=
  ⟨n % p, Nat.mod_lt n hp⟩

private theorem shift_dvd_iff {p : ℕ} (hp : 0 < p) (r : Fin p) (n : ℕ) :
    p ∣ n + (p-r.val) ↔ residue hp n = r := by
  have hz : r.val + (p-r.val) ≡ 0 [MOD p] := by
    rw [Nat.add_sub_of_le r.isLt.le]
    exact (dvd_refl p).modEq_zero_nat
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro he
    have hc := Nat.ModEq.add_right_cancel' _ (he.trans hz.symm)
    exact Fin.ext (Eq.trans (show n % p = r.val % p from hc) (Nat.mod_eq_of_lt r.isLt))
  · intro he
    have hc : n ≡ r.val [MOD p] := (congrArg Fin.val he).trans (Nat.mod_eq_of_lt r.isLt).symm
    exact (hc.add_right _).trans hz

theorem log_dvd_decouple {p N : ℕ} (hp : 0 < p) (hN : 1 ≤ N)
    {β : Type*} [Fintype β] [DecidableEq β]
    (Y : ℕ → β) (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
    (readout : Fin p → β → ℝ) (hbound : ∀ r y, |readout r y| ≤ 1)
    (heval : ∀ r n, 1 ≤ n → readout r (Y n) = f (n + (p - r.val))) :
    |(∑ n ∈ (Icc 1 N).filter (p ∣ ·), logW N n * (p : ℝ) * f n) - meanLog N f| ≤
      Real.sqrt (2 * rvMutInfo (Icc 1 N) (logW N) (residue hp) Y) +
        (p + 1 : ℝ) * (3 * p / logH N) := by
  classical
  let Ω := Icc 1 N
  let A := residue hp
  let f₀ := fun n : ℕ => if p ∣ n then f n else 0
  let mass := push Ω (logW N) A
  let joint := fun r : Fin p => ∑ n ∈ Ω.filter (fun n => A n = r), logW N n * readout r (Y n)
  let avg := fun r : Fin p => meanLog N (fun n => readout r (Y n))
  let E := 3 * (p : ℝ) / logH N
  have hf₀ : ∀ n, |f₀ n| ≤ 1 := by
    intro n
    dsimp [f₀]
    split <;> simp_all only [abs_zero, zero_le_one]
  have hshift (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) (r : Fin p) :
      |meanLog N (fun n => g (n+(p-r.val))) - meanLog N g| ≤ E := by
    apply (log_shift_diff (r := p-r.val) hN g hg).trans
    exact div_le_div_of_nonneg_right (by gcongr; exact_mod_cast Nat.sub_le p r.val) (logH_pos hN).le
  have hmass : ∑ r, mass r = 1 := (sum_push Ω (logW N) A).trans (sum_logW hN)
  have hmass₀ (r : Fin p) : 0 ≤ mass r :=
    push_nonneg Ω (logW N) (fun n _ => logW_nonneg N n hN) A r
  have hzero :
      (∑ n ∈ Ω.filter (p ∣ ·), logW N n * (p : ℝ) * f n) = ∑ _r : Fin p, meanLog N f₀ := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold meanLog
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    dsimp [f₀]
    split <;> ring
  have hjoint (r : Fin p) : joint r = meanLog N (fun n => f₀ (n+(p-r.val))) := by
    dsimp [joint, meanLog, Ω, f₀]
    rw [sum_filter]
    refine sum_congr rfl fun n hn => ?_
    rw [heval r n (mem_Icc.mp hn).1]
    by_cases hr : residue hp n = r <;> simp [A, shift_dvd_iff hp r, hr]
  have hrow (r : Fin p) : |meanLog N f₀ - joint r| ≤ E := by
    rw [hjoint, abs_sub_comm]
    exact hshift f₀ hf₀ r
  have h1 :
      |(∑ _r : Fin p, meanLog N f₀) - ∑ r, joint r| ≤ (p : ℝ) * E := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ r : Fin p, |meanLog N f₀ - joint r| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin p, E := sum_le_sum fun r _ => hrow r
      _ = _ := by simp
  have h2 :
      |(∑ r, joint r) - ∑ r, mass r * avg r| ≤ Real.sqrt (2 * rvMutInfo Ω (logW N) A Y) := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply Real.le_sqrt_of_sq_le
    exact rvMutInfo_pinsker Ω (logW N) (fun n _ => logW_nonneg N n hN)
      (sum_logW hN) A Y readout hbound
  have havg (r : Fin p) : |avg r - meanLog N f| ≤ E := by
    have he : avg r = meanLog N (fun n => f (n+(p-r.val))) := by
      exact sum_congr rfl fun n hn => congrArg (logW N n * ·) (heval r n (mem_Icc.mp hn).1)
    rw [he]
    exact hshift f hf r
  have h3 : |(∑ r, mass r * avg r) - meanLog N f| ≤ E := by
    have hid : (∑ r, mass r * (avg r - meanLog N f)) = (∑ r, mass r * avg r) - meanLog N f := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hmass, one_mul]
    rw [← hid]
    calc
      _ ≤ ∑ r, |mass r * (avg r - meanLog N f)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ r, mass r * E := by
        refine sum_le_sum fun r _ => ?_
        rw [abs_mul, abs_of_nonneg (hmass₀ r)]
        exact mul_le_mul_of_nonneg_left (havg r) (hmass₀ r)
      _ = E := by rw [← sum_mul, hmass, one_mul]
  rw [hzero]
  linarith only [h1, h2, h3, abs_sub_le (∑ _r : Fin p, meanLog N f₀) (∑ r, joint r)
    (meanLog N f), abs_sub_le (∑ r, joint r) (∑ r, mass r * avg r) (meanLog N f)]

def signBlock (L n : ℕ) (j : Fin L) : Bool := decide (0 ≤ liou (n+j.val))

private def readSign (b : Bool) : ℝ := if b then 1 else -1

private theorem readSign_correct {n : ℕ} (hn : 1 ≤ n) :
    readSign (decide (0 ≤ liou n)) = liou n := by
  rw [liou_eq (Nat.ne_of_gt hn)]
  rcases Nat.even_or_odd n.primeFactorsList.length with he | ho
  · rw [he.neg_one_pow]
    norm_num [readSign]
  · rw [ho.neg_one_pow]
    norm_num [readSign]

theorem single_prime_error {k p N L : ℕ} (h : Fin (2*k+1) → ℕ) (hp : p.Prime)
    (hN : 1 ≤ N) (a : ℕ) (hL : ∀ j, p + (p*a)*h j < L) :
    |scaledCorr h a N + scaledCorr h (p*a) N| ≤
      Real.sqrt (2 * rvMutInfo (Icc 1 N) (logW N) (residue hp.pos) (signBlock L)) +
        (Real.log (p : ℝ) + 2) / logH N + (p + 1 : ℝ) * (3 * p / logH N) := by
  let idx (r : Fin p) (j : Fin (2*k+1)) : Fin L :=
    ⟨p - r.val + (p*a)*h j, lt_of_le_of_lt (Nat.add_le_add_right (Nat.sub_le p r.val) _) (hL j)⟩
  let readout (r : Fin p) (y : Fin L → Bool) : ℝ := ∏ j, readSign (y (idx r j))
  have hread (r : Fin p) (y : Fin L → Bool) : |readout r y| ≤ 1 := by
    dsimp [readout]
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => ?_)
    cases y (idx r j) <;> norm_num [readSign]
  have heval (r : Fin p) (n : ℕ) (hn : 1 ≤ n) :
      readout r (signBlock L n) = blockProd h (p*a) (n+(p-r.val)) := by
    refine prod_congr rfl fun j _ => ?_
    dsimp [signBlock, idx]
    rw [readSign_correct (by omega), Nat.add_assoc]
  let restricted := ∑ n ∈ (Icc 1 N).filter (p ∣ ·), logW N n * (p : ℝ) * blockProd h (p*a) n
  have hd : |scaledCorr h a N + restricted| ≤ (Real.log (p : ℝ) + 2) / logH N :=
    scaledCorr_dvd_error h hp hN a
  have hi : |restricted - scaledCorr h (p*a) N| ≤ _ :=
    log_dvd_decouple hp.pos hN (signBlock L) (blockProd h (p*a)) (abs_blockProd h (p*a))
      readout hread heval
  have ht := abs_sub_le (scaledCorr h a N) (-restricted) (-scaledCorr h (p*a) N)
  have he : |-restricted - -scaledCorr h (p*a) N| = |restricted - scaledCorr h (p*a) N| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [he, sub_neg_eq_add, sub_neg_eq_add] at ht
  linarith

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Tao2016Chowla

noncomputable section

/-- Charge the information in new residues to a decrease of conditional entropy and
the entropy deficit of the combined old and new residues. -/
theorem sum_info_conditioned {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] [∀ i, DecidableEq (α i)]
    {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (hs : ∑ n ∈ Ω, w n = 1)
    (A : ∀ i, ℕ → α i) (Y : ℕ → β) (Z : ℕ → γ) (s : Finset ι) :
    let V := fun n (i : ↥s) => A i.val n
    ∑ i ∈ s, rvMutInfo Ω w (A i) Y ≤
      ((∑ i ∈ s, Real.log (Fintype.card (α i) : ℝ)) + rvEnt Ω w Z -
        rvEnt Ω w (fun n => (V n, Z n))) +
        (rvCondEnt Ω w Y Z - rvCondEnt Ω w Y (fun n => (V n, Z n))) := by
  intro V
  have h := sum_mutInfo_le_joint_add_deficit Ω w hw hs A Y s
  have hsym : rvMutInfo Ω w V Y = rvMutInfo Ω w Y V := by
    unfold rvMutInfo rvCondEnt
    rw [rvEnt_pair_comm Ω w V Y]
    ring
  have hc := mutInfo_le_cond_add_block Ω w hw Y V Z
  change _ ≤ (_ - rvEnt Ω w V) + rvMutInfo Ω w V Y at h
  rw [hsym] at h
  change _ ≤ _ + (rvEnt Ω w V - (rvEnt Ω w (fun n => (V n, Z n)) - rvEnt Ω w Z)) at hc
  linarith only [h, hc]

/-- Only the joint entropy changes when shifting a block conditioned on a rotating residue. -/
theorem condEnt_shift_upper {β γ : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {N : ℕ} (hN : 1 ≤ N) (t : ℕ) (Y : ℕ → β) (Z : ℕ → γ)
    (e : γ ≃ γ) (hz : ∀ n, Z (n+t) = e (Z n)) :
    rvCondEnt (Icc 1 N) (logW N) (fun n => Y (n+t)) Z ≤
      rvCondEnt (Icc 1 N) (logW N) Y Z +
        2 * (Fintype.card (β × γ) : ℝ) * Real.sqrt (3 * t / logH N) := by
  let Ω := Icc 1 N
  let w := logW N
  let f := fun n => (Y (n+t), Z n)
  have he : rvEnt Ω w (fun n => (Y (n+t), Z (n+t))) = rvEnt Ω w f := by
    have h := rvEnt_eq_of_equiv Ω w f ((Equiv.refl β).prodCongr e)
    change rvEnt Ω w (fun n => (Y (n+t), e (Z n))) = rvEnt Ω w f at h
    simpa only [hz] using h
  have h := (le_abs_self _).trans (rvEnt_shift_diff (r := t) hN (fun n => (Y n, Z n)))
  change rvEnt Ω w (fun n => (Y (n+t), Z (n+t))) - rvEnt Ω w (fun n => (Y n, Z n)) ≤ _ at h
  rw [he] at h
  change rvEnt Ω w f - rvEnt Ω w Z ≤ (rvEnt Ω w (fun n => (Y n, Z n)) - rvEnt Ω w Z) + _
  linarith only [h]

private def glueBits (L : ℕ) (b : (Fin L → Bool) × (Fin L → Bool)) (j : Fin (2*L)) : Bool :=
  if hj : j.val < L then b.1 ⟨j.val, hj⟩ else b.2 ⟨j.val-L, by have := j.isLt; omega⟩

/-- Doubling the Liouville block length costs at most two shorter conditional entropies. -/
theorem condEnt_blocks {γ : Type*} [Fintype γ] [DecidableEq γ]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (Z : ℕ → γ) (L : ℕ) :
    rvCondEnt Ω w (signBlock (2*L)) Z ≤ rvCondEnt Ω w (signBlock L) Z +
      rvCondEnt Ω w (fun n => signBlock L (n+L)) Z := by
  let U := fun n => (signBlock L n, signBlock L (n+L))
  have hrebuild (n : ℕ) : glueBits L (U n) = signBlock (2*L) n := by
    funext j
    dsimp only [glueBits, U, signBlock]
    split <;> rename_i hj
    · rfl
    · change decide (0 ≤ liou (n+L+(j.val-L))) = decide (0 ≤ liou (n+j.val))
      rw [show n+L+(j.val-L) = n+j.val by omega]
  have h := rvEnt_comp_le Ω w hw (fun n => (U n, Z n))
    (fun b => (glueBits L b.1, b.2))
  change rvEnt Ω w (fun n => (glueBits L (U n), Z n)) ≤ _ at h
  simp only [hrebuild] at h
  calc
    rvCondEnt Ω w (signBlock (2*L)) Z ≤ rvCondEnt Ω w U Z :=
      sub_le_sub_right h _
    _ ≤ _ := rvCondEnt_pair_le_add Ω w hw (signBlock L) (fun n => signBlock L (n+L)) Z

theorem condEnt_double_residue {M N : ℕ} (hM : 0 < M) (hN : 1 ≤ N) (L : ℕ) :
    rvCondEnt (Icc 1 N) (logW N) (signBlock (2*L)) (residue hM) ≤
      2 * rvCondEnt (Icc 1 N) (logW N) (signBlock L) (residue hM) +
        2 * (Fintype.card ((Fin L → Bool) × Fin M) : ℝ) * Real.sqrt (3 * L / logH N) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  let e := Equiv.addRight (residue hM L)
  have hz (n : ℕ) : residue hM (n+L) = e (residue hM n) := by
    apply Fin.ext
    exact Nat.add_mod n L (m+1)
  have h := condEnt_blocks (Icc 1 N) (logW N) (fun n _ => logW_nonneg N n hN) (residue hM) L
  have hs := condEnt_shift_upper hN L (signBlock L) (residue hM) e hz
  linarith only [h, hs]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Tao2016Chowla

noncomputable section

def primeModulus (s : Finset Nat.Primes) : ℕ := ∏ p ∈ s, (p : ℕ)

theorem primeModulus_pos (s : Finset Nat.Primes) : 0 < primeModulus s :=
  prod_pos fun p _ => p.property.pos

private theorem modEq_primeModulus (s : Finset Nat.Primes) (a b : ℕ) :
    a ≡ b [MOD primeModulus s] ↔ ∀ p ∈ s, a ≡ b [MOD (p : ℕ)] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [primeModulus, Nat.modEq_one]
  | @insert p s hp ih =>
    have hc : (p : ℕ).Coprime (primeModulus s) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes p.property q.property).mpr fun he =>
          hp ((Nat.Primes.coe_nat_injective he) ▸ hq)
    rw [show primeModulus (insert p s) = (p : ℕ) * primeModulus s by simp [primeModulus, hp],
      ← Nat.modEq_and_modEq_iff_modEq_mul hc, ih]
    simp only [Finset.forall_mem_insert]

private theorem extend_residues (s t : Finset Nat.Primes) (hd : Disjoint s t) :
    ∃ e : Fin (primeModulus (s ∪ t)) ≃ ((∀ p : ↥s, Fin (p.val : ℕ)) × Fin (primeModulus t)),
      ∀ n, e (residue (primeModulus_pos (s ∪ t)) n) =
        (fun p => residue p.val.property.pos n, residue (primeModulus_pos t) n) := by
  let f (v : Fin (primeModulus (s ∪ t))) :=
    ((fun p : ↥s => residue p.val.property.pos v.val), residue (primeModulus_pos t) v.val)
  have hinj : Function.Injective f := by
    intro a b he
    have ho : a.val ≡ b.val [MOD primeModulus t] := congrArg Fin.val (congrArg Prod.snd he)
    apply Fin.ext
    apply Nat.ModEq.eq_of_lt_of_lt _ a.isLt b.isLt
    apply (modEq_primeModulus (s ∪ t) _ _).mpr
    intro p hp
    rcases mem_union.mp hp with hs | ht
    · exact congrArg Fin.val (congrFun (congrArg Prod.fst he) ⟨p, hs⟩)
    · exact (modEq_primeModulus t _ _).mp ho p ht
  have hprod : primeModulus (s ∪ t) = primeModulus s * primeModulus t := prod_union hd
  have hcard : Fintype.card (Fin (primeModulus (s ∪ t))) =
      Fintype.card ((∀ p : ↥s, Fin (p.val : ℕ)) × Fin (primeModulus t)) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, hprod]
    exact congrArg (· * primeModulus t) (Finset.prod_attach s (fun p : Nat.Primes => (p : ℕ))).symm
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩), ?_⟩
  intro n
  apply Prod.ext
  · funext p
    apply Fin.ext
    exact Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun p : Nat.Primes => (p : ℕ))
      (mem_union_left t p.property))
  · apply Fin.ext
    apply Nat.mod_mod_of_dvd
    rw [hprod]
    exact dvd_mul_left _ _

/-- In a prime band, the cost of the new residue information is paid by the
conditional entropy lost when the old modulus is extended to the combined modulus. -/
theorem prime_band_info {β : Type*} [Fintype β] [DecidableEq β]
    {N : ℕ} (hN : 1 ≤ N) (Y : ℕ → β) (s t : Finset Nat.Primes) (hd : Disjoint s t) :
    let Q := primeModulus (s ∪ t)
    let w := logW N
    let Ω := Icc 1 N
    ∑ p ∈ s, rvMutInfo Ω w (residue p.property.pos) Y ≤
      rvCondEnt Ω w Y (residue (primeModulus_pos t)) -
        rvCondEnt Ω w Y (residue (primeModulus_pos (s ∪ t))) +
          2 * (Q : ℝ) * Real.sqrt ((Real.log (Q : ℝ) + 2) / logH N) := by
  classical
  intro Q w Ω
  let A (p : Nat.Primes) := residue p.property.pos
  let Z := residue (primeModulus_pos t)
  let W := residue (primeModulus_pos (s ∪ t))
  let VZ := fun n => ((fun p : ↥s => A p.val n), Z n)
  let (p : Nat.Primes) : Nonempty (Fin (p : ℕ)) := ⟨⟨0, p.property.pos⟩⟩
  let : Nonempty (Fin (primeModulus t)) := ⟨⟨0, primeModulus_pos t⟩⟩
  have hw (n : ℕ) (_ : n ∈ Ω) : 0 ≤ w n := logW_nonneg N n hN
  have hb := sum_info_conditioned Ω w hw (sum_logW hN) A Y Z s
  obtain ⟨e, he⟩ := extend_residues s t hd
  have heq : VZ = fun n => e (W n) := funext fun n => (he n).symm
  have hplain : rvEnt Ω w VZ = rvEnt Ω w W := by rw [heq]; exact rvEnt_eq_of_equiv Ω w W e
  have hcond : rvCondEnt Ω w Y VZ = rvCondEnt Ω w Y W := by
    unfold rvCondEnt
    rw [hplain, heq]
    exact congrArg (· - rvEnt Ω w W) (rvEnt_eq_of_equiv Ω w (fun n => (Y n, W n))
      ((Equiv.refl β).prodCongr e))
  change _ ≤ ((∑ i ∈ s, Real.log (Fintype.card (Fin (i : ℕ)) : ℝ)) + rvEnt Ω w Z -
    rvEnt Ω w VZ) + (rvCondEnt Ω w Y Z - rvCondEnt Ω w Y VZ) at hb
  simp only [Fintype.card_fin, hplain, hcond] at hb
  have hlogs : (∑ p ∈ s, Real.log (p : ℝ)) + Real.log (primeModulus t : ℝ) = Real.log (Q : ℝ) := by
    have hp : Q = primeModulus s * primeModulus t := prod_union hd
    rw [hp, Nat.cast_mul, Real.log_mul (by exact_mod_cast (primeModulus_pos s).ne')
      (by exact_mod_cast (primeModulus_pos t).ne')]
    congr 1
    simp only [primeModulus, Nat.cast_prod]
    exact (Real.log_prod (s := s) (f := fun p : Nat.Primes => ((p : ℕ) : ℝ))
      (fun p _ => Nat.cast_ne_zero.mpr p.property.ne_zero)).symm
  have hold := rvEnt_le_log_card Ω w hw (sum_logW hN) Z
  rw [Fintype.card_fin] at hold
  have herr := log_mod_ent_deficit (primeModulus_pos (s ∪ t)) hN
  change Real.log (Q : ℝ) - rvEnt Ω w W ≤ _ at herr
  change (∑ p ∈ s, rvMutInfo Ω w (A p) Y) ≤ rvCondEnt Ω w Y Z - rvCondEnt Ω w Y W + _
  linarith only [hb, hlogs, hold, herr]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Filter Tao2016Chowla
open scoped Topology

noncomputable section

def primeCut (m : ℕ) : Finset Nat.Primes := (Icc 2 (2^m)).subtype Nat.Prime

@[simp] theorem mem_primeCut {p : Nat.Primes} {m : ℕ} :
    p ∈ primeCut m ↔ (p : ℕ) ≤ 2^m := by
  change (⟨p.val, p.property⟩ : {n : ℕ // n.Prime}) ∈ (Icc 2 (2^m)).subtype Nat.Prime ↔ _
  exact Finset.mem_subtype.trans (mem_Icc.trans (and_iff_right p.property.two_le))

def band (m : ℕ) := primeCut (m+1) \ primeCut m

theorem band_union (m : ℕ) : band m ∪ primeCut m = primeCut (m+1) := by
  apply sdiff_union_of_subset
  intro p hp
  exact mem_primeCut.mpr ((mem_primeCut.mp hp).trans (Nat.pow_le_pow_right (by decide) (by omega)))

private def blockEntropy (N L : ℕ) (s : Finset Nat.Primes) : ℝ :=
  rvCondEnt (Icc 1 N) (logW N) (signBlock L) (residue (primeModulus_pos s))

def scaleEntropy (B N m : ℕ) : ℝ := blockEntropy N (B*2^m) (primeCut m)

def scaleInfo (B N m : ℕ) : ℝ :=
  ∑ p ∈ band m, rvMutInfo (Icc 1 N) (logW N) (residue p.property.pos) (signBlock (B*2^m))

theorem logH_tendsto : Tendsto logH atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact logH_ge_log hN

private theorem eventually_sqrt_error (c t : ℝ) :
    ∀ᶠ N : ℕ in atTop, c * Real.sqrt (t / logH N) ≤ 1 := by
  have h : Tendsto (fun N => c * Real.sqrt (t / logH N)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp (logH_tendsto.const_div_atTop t)).const_mul c
  exact h.eventually_le_const zero_lt_one

private theorem scale_step_arithmetic {u v w t e d : ℝ}
    (hu : u ≤ v - t + e) (hw : w ≤ 2*t + d) (he : e ≤ 1) (hd : d ≤ 1) :
    u ≤ v - w/2 + 2 := by linarith only [hu, hw, he, hd]

private def modulusError (N : ℕ) (s : Finset Nat.Primes) : ℝ :=
  let Q := primeModulus s
  2*(Q : ℝ)*Real.sqrt ((Real.log (Q : ℝ)+2)/logH N)

theorem eventually_scaleInfo_le (B m : ℕ) :
    ∀ᶠ N : ℕ in atTop, scaleInfo B N m ≤
      scaleEntropy B N m - scaleEntropy B N (m+1) / 2 + 2 := by
  let L := B*2^m
  let s := primeCut (m+1)
  let Q := primeModulus s
  have hd : Disjoint (band m) (primeCut m) := disjoint_sdiff_self_left
  have hlen : B*2^(m+1) = 2*L := by dsimp [L]; ring
  filter_upwards [eventually_ge_atTop 1,
    eventually_sqrt_error (2*(Q : ℝ)) (Real.log (Q : ℝ)+2),
    eventually_sqrt_error (2*(Fintype.card ((Fin L → Bool) × Fin Q) : ℝ)) (3*(L : ℝ))]
    with N hN h₁ h₂
  have hi : scaleInfo B N m ≤ scaleEntropy B N m -
      blockEntropy N L (band m ∪ primeCut m) + modulusError N (band m ∪ primeCut m) :=
    prime_band_info hN (signBlock L) (band m) (primeCut m) hd
  rw [band_union] at hi
  have hb : blockEntropy N (2*L) s ≤ 2*blockEntropy N L s +
      2*(Fintype.card ((Fin L → Bool) × Fin Q) : ℝ)*Real.sqrt (3*(L : ℝ)/logH N) :=
    condEnt_double_residue (primeModulus_pos s) hN L
  rw [← hlen] at hb
  exact scale_step_arithmetic hi hb h₁ h₂

private theorem weighted_telescoping (f g : ℕ → ℝ) (c : ℝ) (T : ℕ)
    (h : ∀ m ∈ range T, f m ≤ g m - g (m+1)/2 + c) :
    (∑ m ∈ range T, (1/2 : ℝ)^m * f m) ≤
      g 0 - (1/2 : ℝ)^T * g T + c * ∑ m ∈ range T, (1/2 : ℝ)^m := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hlt := ih (fun m hm => h m (mem_range.mpr (by have := mem_range.mp hm; omega)))
    have hlast := mul_le_mul_of_nonneg_left (h T (mem_range.mpr (by omega)))
      (by positivity : 0 ≤ (1/2 : ℝ)^T)
    simp only [sum_range_succ, pow_succ]
    linarith only [hlt, hlast]

/-- After any fixed finite number of scales, the weighted mutual-information sum is
bounded independently of the number of scales. -/
theorem entropy_budget (B T : ℕ) :
    ∀ᶠ N : ℕ in atTop, (∑ m ∈ range T, (1/2 : ℝ)^m * scaleInfo B N m) ≤
      Real.log (Fintype.card (Fin B → Bool) : ℝ) + 4 := by
  have hh := (eventually_all_finset (range T)).2 (fun m _ => eventually_scaleInfo_le B m)
  filter_upwards [eventually_ge_atTop 1, hh] with N hN hstep
  have hw (n : ℕ) (_ : n ∈ Icc 1 N) := logW_nonneg N n hN
  have h := weighted_telescoping (scaleInfo B N) (scaleEntropy B N) 2 T hstep
  have hend : 0 ≤ scaleEntropy B N T :=
    rvCondEnt_nonneg _ _ hw _ _
  have hstart : scaleEntropy B N 0 ≤ Real.log (Fintype.card (Fin B → Bool) : ℝ) := by
    let L₀ := B * 2^(0:ℕ)
    have hi := rvMutInfo_nonneg _ _ hw (sum_logW hN) (signBlock L₀) (residue (primeModulus_pos (primeCut 0)))
    have he := rvEnt_le_log_card _ _ hw (sum_logW hN) (signBlock L₀)
    unfold rvMutInfo at hi
    have hle : scaleEntropy B N 0 ≤ Real.log (Fintype.card (Fin L₀ → Bool) : ℝ) :=
      (sub_nonneg.mp hi).trans he
    exact hle.trans_eq (congrArg (fun L : ℕ => Real.log (Fintype.card (Fin L → Bool) : ℝ))
      (show L₀ = B by simp [L₀]))
  linarith only [h, hstart, mul_nonneg (by positivity : 0 ≤ (1/2 : ℝ)^T) hend, sum_geometric_two_le T]

end

end OddLogChowla

end
