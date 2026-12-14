import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompatibleTorusStages
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCompactUnitaryCharacters
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRectangleTests
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofCircleMotionOperator
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofTowerFiniteStage
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRecoverableFactor

section

namespace OddLogChowla

open MeasureTheory MeasurableSpace Function Filter Set

noncomputable section

variable {B R : BorelStationarySystem} {d : ℕ} {A : AbelianCornerCover.{0} d B.action R.action}
  {P : ToralFactorApproximation d B.action}

theorem VerticalTorusStage.measurable_base (L : VerticalTorusStage A P) :
    @Measurable (B.Space × A.Fiber) B.Space L.field (P.filtration L.level) Prod.fst := by
  have hp : MeasurePreserving Prod.fst (B.law.prod (compactHaarProbability A.Fiber)) B.law := measurePreserving_fst
  rintro s ⟨hs,t,ht,he⟩
  exact ⟨hp.measurable hs,Prod.fst ⁻¹' t,measurable_fst ht,hp.quasiMeasurePreserving.preimage_ae_eq he⟩

theorem VerticalTorusStage.measurable_own_coordinate (L : VerticalTorusStage A P) : Measurable[L.field] L.coordinate :=
  measurable_snd.comp (completedFactor_observation (μ := B.law.prod (compactHaarProbability A.Fiber)) L.observe L.measurable_observe)

/-- A cofinal sequence of compatible gauged toral stages generates the
whole skew product when its vertical tests separate the structure group. -/
theorem vertical_stages_generate (L : ℕ → VerticalTorusStage A P)
    (χ : ℕ → ContinuousMonoidHom A.Fiber Circle) (hχ : Injective (fun g : A.Fiber => fun n => χ n g))
    (e : (n : ℕ) → Fin (L (n+1)).dim → ℤ)
    (hlev : ∀ n, n ≤ (L (n+1)).level)
    (he : ∀ n g, χ n g = ∏ j, (L (n+1)).characters j g ^ e n j) :
    (⨆ n, (L n).field) = (inferInstance : MeasurableSpace (B.Space × A.Fiber)) := by
  let mE := (inferInstance : MeasurableSpace (B.Space × A.Fiber))
  let jointField := ⨆ n, (L n).field
  let : MeasurableSpace (B.Space × A.Fiber) := mE
  have hbase : @Measurable (B.Space × A.Fiber) B.Space jointField B.measurable Prod.fst := by
    apply Measurable.of_comap_le
    calc
      B.measurable.comap Prod.fst = (⨆ i, (P.stage i).field).comap Prod.fst := congrArg (MeasurableSpace.comap Prod.fst) P.generates.symm
      _ = _ := MeasurableSpace.comap_iSup
      _ ≤ jointField := iSup_le fun n => ((MeasurableSpace.comap_mono (P.increasing (hlev n))).trans
        (L (n+1)).measurable_base.comap_le).trans (le_iSup (fun j => (L j).field) (n+1))
  have hc (n : ℕ) : Measurable[jointField] (fun z : B.Space × A.Fiber => χ n z.2) := by
    let K := L (n+1)
    have hg := K.measurable_gauge.comp hbase
    have hu := K.measurable_own_coordinate.mono (show K.field ≤ jointField from le_iSup (fun j => (L j).field) (n+1)) le_rfl
    have hπ : Measurable[jointField] (fun z : B.Space × A.Fiber => tupleCharacterMap K.characters z.2) := by
      have eq (z : B.Space × A.Fiber) : (K.gauge z.1)*K.coordinate z = tupleCharacterMap K.characters z.2 :=
        mul_inv_cancel_left _ _
      exact (funext eq) ▸ (hg.mul hu)
    have eq : (fun z : B.Space × A.Fiber => χ n z.2) = fun z => ∏ j, (tupleCharacterMap K.characters z.2 j) ^ e n j :=
      funext fun z => he n z.2
    rw [eq]
    exact Finset.measurable_prod _ (fun j _ => ((continuous_id (X := Circle)).zpow (e n j)).measurable.comp ((measurable_pi_apply j).comp hπ))
  have hG : Measurable[jointField] (Prod.snd : B.Space × A.Fiber → A.Fiber) :=
    @measurable_of_character_sequence A.Fiber _ _ _ _ _ _ jointField χ hχ Prod.snd hc
  have hid : @Measurable (B.Space × A.Fiber) (B.Space × A.Fiber) jointField mE id := hbase.prodMk hG
  exact le_antisymm (iSup_le fun _ => inf_le_left) hid

/-- The successor of an increasing exact toral approximation, with one
common refinement at each step and no compatibility assumption on gauges. -/
theorem toral_approximation_successor {k : ℕ} (H : CanonicalHaarTower (k+1) B)
    (A : AbelianCornerCover.{0} (k+1) B.action R.action) (P : ToralFactorApproximation (k+1) B.action) :
    Nonempty (ToralFactorApproximation (k+2) (A.cocycle.groupLift (compactHaarProbability A.Fiber))) := by
  classical
  obtain ⟨χ,hχ⟩ := exists_character_sequence (G := A.Fiber)
  obtain ⟨L₀,_,_⟩ := exists_vertical_torus_stage A H P (fun _ : Unit => χ 0)
  let step (L : VerticalTorusStage A P) (n : ℕ) := (next_vertical_torus_stage H L (χ n) n).choose
  let L : ℕ → VerticalTorusStage A P := Nat.rec L₀ fun n u => step u n
  have hs (n : ℕ) : ∃ e : Fin (L (n+1)).dim → ℤ, n ≤ (L (n+1)).level ∧ (L n).field ≤ (L (n+1)).field ∧
      ∀ g, χ n g = ∏ j, (L (n+1)).characters j g ^ e j := (next_vertical_torus_stage H (L n) (χ n) n).choose_spec
  choose e hlev hmono he using hs
  choose Q hQ using fun n => (L n).realizes
  refine ⟨⟨Q,monotone_nat_of_le_succ (fun n => ?_),?_⟩⟩
  · rw [hQ,hQ]; exact hmono n
  · calc
      _ = ⨆ n, (L n).field := iSup_congr hQ
      _ = _ := vertical_stages_generate L χ hχ e hlev he

/-- Every fixed positive canonical tower is generated by an increasing
sequence of actual toral systems of its own order (HK 10.3 on the cover). -/
theorem canonical_tower_toral_approximation {d : ℕ} {B : BorelStationarySystem}
    (H : CanonicalHaarTower d B) : Nonempty (ToralFactorApproximation d B.action) := by
  induction H with
  | rotation t => exact rotation_toral_approximation t
  | @extend d B R H A ih =>
    cases d with
    | zero => cases H
    | succ k => exact toral_approximation_successor H A ih.some

/-- An arbitrary ergodic pure observed system is a factor of a single
tower carrying the generating toral approximation. -/
theorem exists_generating_toral_cover {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (d : ℕ) (T : StationaryIntAction X μ)
    (he : Ergodic (T.shift 1) μ) (ho : cornerFactor (d+2) T = mX) :
    ∃ B : BorelStationarySystem, CanonicalHaarTower (d+1) B ∧ Nonempty (ToralFactorApproximation (d+1) B.action) ∧
      Ergodic (B.action.shift 1) B.law ∧ cornerFactor (d+2) B.action = B.measurable ∧
      ∃ p : B.Space → X, MeasurePreserving p B.law μ ∧ ∀ k, p ∘ B.action.shift k =ᵐ[B.law] T.shift k ∘ p := by
  obtain ⟨B,H,hB,hbo,p,hp,ht⟩ := exists_canonical_haar_tower d T he ho
  exact ⟨B,H,canonical_tower_toral_approximation H,hB,hbo,p,hp,ht⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Function

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (T : StationaryIntAction X μ)

/-- Evaluate a finite family of real unit observations at its specified signed times. -/
def finiteOrbitTest {m : ℕ} (a : Fin m → ℤ) (F : Fin m → UnitObservation X) (n : ℕ) : UnitObservation X where
  val x := ∏ i, F i (T.shift (a i*n) x)
  measurable := Finset.measurable_prod _ fun i _ => (F i).measurable.comp (T.preserves _).measurable
  unit x := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => (F i).unit _

def finiteOrbitCorrelation {m : ℕ} (a : Fin m → ℤ) (F : Fin m → UnitObservation X) (n : ℕ) : ℝ :=
  ∫ x, finiteOrbitTest T a F n x ∂μ

def anchoredOrbitCorrelation {m : ℕ} (f : UnitObservation X) (a : Fin m → ℤ)
    (F : Fin m → UnitObservation X) (n : ℕ) : ℝ :=
  ∫ x, f x*finiteOrbitTest T a F n x ∂μ

/-- Center the sampled family at any chosen coordinate using stationarity. -/
theorem finiteOrbitCorrelation_anchor {m : ℕ} (a : Fin (m+1) → ℤ) (F : Fin (m+1) → UnitObservation X)
    (j : Fin (m+1)) : finiteOrbitCorrelation T a F =
      anchoredOrbitCorrelation T (F j) (fun i => a (j.succAbove i)-a j) (fun i => F (j.succAbove i)) := by
  funext n
  let V := finiteOrbitTest T (fun i => a (j.succAbove i)-a j) (fun i => F (j.succAbove i)) n
  change (∫ x, ∏ i, F i (T.shift (a i*n) x) ∂μ) = ∫ x, F j x*V x ∂μ
  rw [←T.integral_shift (a j*n) (fun x => F j x*V x) ((F j).measurable.mul V.measurable)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (∏ i, F i (T.shift (a i*n) x)) = F j (T.shift (a j*n) x)*V (T.shift (a j*n) x)
  rw [Fin.prod_univ_succAbove _ j]
  apply congrArg (F j (T.shift (a j*n) x) * ·)
  apply Finset.prod_congr rfl
  intro i _
  change F (j.succAbove i) (T.shift _ x) = F (j.succAbove i) (T.shift _ (T.shift _ x))
  rw [←T.shift_add,sub_mul,sub_add_cancel]

/-- Realize every odd-order arithmetic correlation limit in the same
strict stationary action, simultaneously at all dilation parameters. -/
theorem IsCorrelationLimit.exists_finite_orbit_representation {k : ℕ} {h : Fin (2*k+1) → ℕ} {G : ℕ → ℝ}
    (hG : IsCorrelationLimit h G) :
    ∃ (ν : ProbabilityMeasure SignalSpace) (hν : MeasurePreserving signalShift ν.toMeasure ν.toMeasure),
      G = finiteOrbitCorrelation (signalAction ν hν) (fun i => (h i : ℤ)) (fun _ => coordinateObservation) := by
  obtain ⟨ν,hν,hrep⟩ := hG.exists_shift_system
  refine ⟨ν,hν,funext fun n => ?_⟩
  rw [hrep n]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  apply Finset.prod_congr rfl
  intro i _
  change (x ((n*h i : ℕ):ℤ) : ℝ) = (x (0+(h i:ℤ)*n):ℝ)
  rw [Nat.cast_mul,zero_add,mul_comm]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Function Filter

noncomputable section

private theorem abs_diff_unit_products {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) :
    |∏ i ∈ s, u i-∏ i ∈ s, v i| ≤ ∑ i ∈ s, |u i-v i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    let A := ∏ j ∈ s, u j
    let B := ∏ j ∈ s, v j
    have hA : |A| ≤ 1 := by rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hu j)
    change |u i*A-v i*B| ≤ _
    rw [show u i*A-v i*B = (u i-v i)*A+v i*(A-B) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hA)
      ((mul_le_of_le_one_left (abs_nonneg _) (hv i)).trans ih)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

theorem finiteOrbitCorrelation_L1_bound [IsProbabilityMeasure μ] (T : StationaryIntAction X μ) {m : ℕ}
    (a : Fin m → ℤ) (F G : Fin m → UnitObservation X) (n : ℕ) :
    |finiteOrbitCorrelation T a F n-finiteOrbitCorrelation T a G n| ≤ ∑ i, ∫ x, |F i x-G i x| ∂μ := by
  let U := finiteOrbitTest T a F n
  let V := finiteOrbitTest T a G n
  let D (i : Fin m) (x : X) := |F i (T.shift (a i*n) x)-G i (T.shift (a i*n) x)|
  have hi (i) : Integrable (D i) μ := (T.preserves _).integrable_comp_of_integrable
    (((F i).integrable (μ := μ)).sub (G i).integrable).abs
  change |(∫ x, U x ∂μ)-(∫ x, V x ∂μ)| ≤ _
  rw [←integral_sub U.integrable V.integrable]
  calc
    _ ≤ ∫ x, |U x-V x| ∂μ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (fun x => U x-V x)
    _ ≤ ∫ x, ∑ i, D i x ∂μ := integral_mono (U.integrable.sub V.integrable).abs
      (integrable_finsetSum _ fun i _ => hi i) (fun x => abs_diff_unit_products Finset.univ
        (fun i => F i (T.shift (a i*n) x)) (fun i => G i (T.shift (a i*n) x)) (fun i => (F i).unit _) (fun i => (G i).unit _))
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      exact Finset.sum_congr rfl fun i _ => T.integral_shift _ (fun x => |F i x-G i x|) ((F i).measurable.sub (G i).measurable).abs

/-- Transport all signed slopes through a measure-preserving factor map.
Only its almost-everywhere intertwining at each integer time is needed. -/
theorem finiteOrbitCorrelation_pullback (T : StationaryIntAction X μ) (S : StationaryIntAction Y ν)
    (p : X → Y) (hp : MeasurePreserving p μ ν) (ht : ∀ k, p ∘ T.shift k =ᵐ[μ] S.shift k ∘ p)
    {m : ℕ} (a : Fin m → ℤ) (F : Fin m → UnitObservation Y) :
    finiteOrbitCorrelation T a (fun i => (F i).pullback p hp.measurable) = finiteOrbitCorrelation S a F := by
  funext n
  let G := finiteOrbitTest S a F n
  calc
    _ = ∫ x, G (p x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr fun i : Fin m => ht (a i*n)] with x hx
      change (∏ i, F i (p (T.shift (a i*n) x))) = ∏ i, F i (S.shift (a i*n) (p x))
      apply Finset.prod_congr rfl
      intro i _
      exact congrArg (F i).val (hx i)
    _ = _ := by
      change (∫ x, G (p x) ∂μ) = ∫ y, G y ∂ν
      rw [←hp.map_eq,integral_map hp.measurable.aemeasurable G.measurable.aestronglyMeasurable]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Topology

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : StationaryIntAction X μ} {d : ℕ}

private theorem FiniteToralFactor.bounded_version (Q : FiniteToralFactor d T) (f : UnitObservation X)
    (hf : Measurable[Q.field] f.val) :
    ∃ u : UnitObservation Q.model.Space, f.val =ᵐ[μ] u.val ∘ Q.observe := by
  obtain ⟨g,hg,he⟩ := completedFactor_version Q.observe _ hf
  let s := {y | |g y| ≤ 1}
  have hs : MeasurableSet s := measurableSet_le hg.abs measurable_const
  let u : UnitObservation Q.model.Space := ⟨s.indicator g,hg.indicator hs,fun y => by
    by_cases h : y ∈ s
    · rw [indicator_of_mem h]; exact h
    · simp [indicator_of_notMem h]⟩
  refine ⟨u,?_⟩
  filter_upwards [he] with x hx
  change f x = g (Q.observe x) at hx
  have hy : Q.observe x ∈ s := by change |g (Q.observe x)| ≤ 1; rw [←hx]; exact f.unit x
  exact hx.trans (indicator_of_mem hy g).symm

/-- Conditional bounded observations on the generating toral stages
converge in L¹ to the original bounded real observation. -/
theorem ToralFactorApproximation.conditioned_L1 (P : ToralFactorApproximation d T) (f : UnitObservation X) :
    Tendsto (fun n => ∫ x, |f x - f.conditioned μ (P.filtration.le n) x| ∂μ) atTop (𝓝 0) := by
  let g (n : ℕ) := f.conditioned μ (P.filtration.le n)
  have hm : StronglyMeasurable[⨆ n, P.filtration n] f.val := by
    change StronglyMeasurable[⨆ n, (P.stage n).field] f.val
    rw [P.generates]; exact f.measurable.stronglyMeasurable
  have hlim := (f.integrable (μ := μ)).tendsto_ae_condExp (ℱ := P.filtration) hm
  have he (n : ℕ) : μ[f.val | P.filtration n] =ᵐ[μ] (g n).val :=
    condExp_ae_eq_integral_condExpKernel (P.filtration.le n) f.integrable
  have hzero : ∀ᵐ x ∂μ, Tendsto (fun n => |f x-g n x|) atTop (𝓝 0) := by
    filter_upwards [hlim,ae_all_iff.mpr he] with x hx hz
    have h := hx.congr (fun n => hz n)
    simpa using (tendsto_const_nhds (x := f x)).sub h |>.abs
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖|f x-g n x|‖ ≤ (2:ℝ) := ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans ((add_le_add (f.unit x) ((g n).unit x)).trans (by norm_num))
  have hc := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (2:ℝ))
    (fun n => (f.measurable.sub (g n).measurable).abs.aestronglyMeasurable) (integrable_const 2) hbound hzero
  simpa using hc

/-- Approximate all the observations by unit-bounded functions on a single
physical toral factor, with uniform error in the correlation for all slopes
and times. -/
theorem ToralFactorApproximation.approximate_correlations (P : ToralFactorApproximation d T)
    {m : ℕ} (f : Fin m → UnitObservation X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (u : Fin m → UnitObservation (P.stage N).model.Space), ∀ (a : Fin m → ℤ) (j : ℕ),
      |finiteOrbitCorrelation T a f j - finiteOrbitCorrelation (P.stage N).model.action a u j| < ε := by
  let g (n : ℕ) (i : Fin m) := (f i).conditioned μ (P.filtration.le n)
  have hg (n : ℕ) (i : Fin m) : Measurable[(P.stage n).field] (g n i).val :=
    (f i).measurable.stronglyMeasurable.integral_condExpKernel.measurable
  choose u hu using fun n i => (P.stage n).bounded_version (g n i) (hg n i)
  have hsum : Tendsto (fun n => ∑ i, ∫ x, |f i x-g n i x| ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => P.conditioned_L1 (f i))
  obtain ⟨N,hn⟩ := (hsum.eventually (gt_mem_nhds hε)).exists
  refine ⟨N,u N,fun a j => ?_⟩
  let Q := P.stage N
  let U (i : Fin m) := (u N i).pullback Q.observe Q.projects.measurable
  have he := finiteOrbitCorrelation_pullback T Q.model.action Q.observe Q.projects Q.time a (u N)
  rw [←he]
  apply (finiteOrbitCorrelation_L1_bound T a f U j).trans_lt
  convert hn using 1
  apply Finset.sum_congr rfl
  intro i _
  exact integral_congr_ae ((hu N i).mono fun x hx => congrArg (fun v => |f i x-v|) hx.symm)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Function

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (T : StationaryIntAction X μ)

private def pairedTimeObservation (f : UnitObservation X) (p q : ℤ) : UnitObservation X :=
  (f.pullback (T.shift p) (T.preserves p).measurable).mul (f.pullback (T.shift q) (T.preserves q).measurable)

private theorem pair_as_positive_lag (f : UnitObservation X) (p q e : ℤ) (x : X) :
    f (T.shift (p+e) x)*f (T.shift (q+e) x) =
      f.lag T (q-p).natAbs (T.shift (min p q+e) x) := by
  change _ = f (T.shift (min p q+e) x)*f (T.shift ((q-p).natAbs : ℤ) (T.shift (min p q+e) x))
  rw [←T.shift_add,Int.natCast_natAbs]
  by_cases h : p ≤ q
  · rw [min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    congr 3
    omega
  · have h' := le_of_not_ge h
    rw [min_eq_right h',abs_of_nonpos (sub_nonpos.mpr h'),mul_comm]
    congr 3
    omega

/-- Eliminate a companion by squared van der Corput. The target becomes
a positive-lag derivative. Every remaining relative slope is unchanged,
and its new observation is independent of the outer time and window sizes. -/
theorem anchoredOrbit_vdc [IsProbabilityMeasure μ] {m : ℕ} (f : UnitObservation X)
    (a : Fin (m+1) → ℤ) (F : Fin (m+1) → UnitObservation X) :
    ∃ G : ℕ → ℕ → Fin m → UnitObservation X, ∀ {N H : ℕ}, 0 < N → 0 < H →
      windowMean N (fun n => (anchoredOrbitCorrelation T f a F n)^2) ≤ 2*H/(N:ℝ) +
        Real.sqrt (windowMean H (fun i => windowMean H (fun j => windowMean N (fun n =>
          (anchoredOrbitCorrelation T (f.lag T ((-a 0)*((j:ℤ)-i)).natAbs)
            (fun k => a k.succ) (G i j) n)^2)))) := by
  let b := a 0
  let s (i j : ℕ) := min ((-b)*(i:ℤ)) ((-b)*(j:ℤ))
  let G (i j : ℕ) (k : Fin m) := pairedTimeObservation T (F k.succ)
    ((a k.succ-b)*i-s i j) ((a k.succ-b)*j-s i j)
  let U (n : ℕ) := (f.pullback (T.shift ((-b)*n)) (T.preserves _).measurable).mul
    (finiteOrbitTest T (fun k : Fin m => a k.succ-b) (fun k => F k.succ) n)
  have hcenter (n : ℕ) : anchoredOrbitCorrelation T f a F n = ∫ x, F 0 x*U n x ∂μ := by
    rw [←T.integral_shift (b*n) (fun x => F 0 x*U n x) ((F 0).measurable.mul (U n).measurable)]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change f x*(∏ k, F k (T.shift (a k*n) x)) =
      F 0 (T.shift (b*n) x)*(f (T.shift ((-b)*n) (T.shift (b*n) x))*
        ∏ k : Fin m, F k.succ (T.shift ((a k.succ-b)*n) (T.shift (b*n) x)))
    rw [Fin.prod_univ_succ]
    simp only [←T.shift_add,sub_mul,sub_add_cancel,neg_mul,neg_add_cancel,T.shift_zero]
    dsimp [b]
    ring
  have hrec (i j n : ℕ) : (∫ x, U (n+i) x*U (n+j) x ∂μ) =
      anchoredOrbitCorrelation T (f.lag T ((-b)*((j:ℤ)-i)).natAbs) (fun k => a k.succ) (G i j) n := by
    let V := finiteOrbitTest T (fun k => a k.succ) (G i j) n
    let v := f.lag T ((-b)*((j:ℤ)-i)).natAbs
    let e := (-b)*(n:ℤ)
    change _ = ∫ x, v x*V x ∂μ
    rw [←T.integral_shift (s i j+e) (fun x => v x*V x) (v.measurable.mul V.measurable)]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    have hf : f (T.shift ((-b)*((n+i:ℕ):ℤ)) x)*f (T.shift ((-b)*((n+j:ℕ):ℤ)) x) =
        v (T.shift (s i j+e) x) := by
      simpa only [v,s,e,Nat.cast_add,mul_add,mul_sub,add_comm ((-b)*(n:ℤ))] using
        pair_as_positive_lag T f ((-b)*i) ((-b)*j) ((-b)*n) x
    have hp (k : Fin m) : F k.succ (T.shift ((a k.succ-b)*((n+i:ℕ):ℤ)) x)*
        F k.succ (T.shift ((a k.succ-b)*((n+j:ℕ):ℤ)) x) =
        G i j k (T.shift (a k.succ*n) (T.shift (s i j+e) x)) := by
      dsimp only [G,pairedTimeObservation,UnitObservation.mul,UnitObservation.pullback,comp_apply]
      simp only [←T.shift_add,Nat.cast_add,e]
      ring_nf
    change (f _*(∏ k : Fin m, F k.succ _))*(f _*(∏ k : Fin m, F k.succ _)) = v _*V _
    rw [mul_mul_mul_comm,hf,←Finset.prod_mul_distrib]
    exact congrArg (v (T.shift (s i j+e) x) * ·) (Finset.prod_congr rfl fun k _ => hp k)
  refine ⟨G,fun hN hH => ?_⟩
  have h := squared_integral_window_vdc μ (F 0) (F 0).measurable.aestronglyMeasurable (F 0).unit
    (fun n => (U n).val) (fun n => (U n).measurable.aestronglyMeasurable) (fun n => (U n).unit) hN hH
  simpa only [hcenter,hrec,b] using h

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter Finset
open scoped Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ)

omit [StandardBorelSpace X] in
private theorem anchored_square_window_le_one {m : ℕ} (f : UnitObservation X) (a : Fin m → ℤ)
    (F : Fin m → UnitObservation X) (N : ℕ) :
    windowMean N (fun n => (anchoredOrbitCorrelation T f a F n)^2) ≤ 1 := by
  apply (windowMean_unitInterval _ _ N).2
  intro n
  have hb : |anchoredOrbitCorrelation T f a F n| ≤ 1 :=
    abs_fiberIntegral_le μ (u := fun x n => f x*finiteOrbitTest T a F n x)
      (fun x n => (f.mul (finiteOrbitTest T a F n)).unit x) n
  exact ⟨sq_nonneg _,by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hb 2⟩

set_option maxHeartbeats 900000 in
/-- For fixed nonzero relative slopes the smallness threshold is uniform
over the distinguished observation and all its companions. The time
cutoff may depend on these observations. The other slopes may coincide. -/
theorem anchoredOrbit_small_of_power (m : ℕ) (a : Fin m → ℤ) (ha : ∀ i, a i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : UnitObservation X) (F : Fin m → UnitObservation X),
      realHostKraPower T (m+1) f < δ →
      ∀ᶠ N in atTop, windowMean N (fun n => (anchoredOrbitCorrelation T f a F n)^2) ≤ ε := by
  induction m generalizing ε with
  | zero =>
    refine ⟨ε,hε,fun f F hf => ?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hN
    have he (n : ℕ) : anchoredOrbitCorrelation T f a F n = ∫ x, f x ∂μ := by simp [anchoredOrbitCorrelation,finiteOrbitTest]
    simp only [he,windowMean_const hN]
    exact (sq_integral_le_invariantPower T (boundedReal_memLp_two f.measurable.aestronglyMeasurable f.unit)).trans hf.le
  | succ m ih =>
    let r := (ε/4)^2
    have hr : 0 < r := sq_pos_of_pos (by positivity)
    obtain ⟨δ,hδ,hfit⟩ := ih (fun i => a i.succ) (fun i => ha i.succ) hr
    let b := -a 0
    have hb : b ≠ 0 := neg_ne_zero.mpr (ha 0)
    let K := 2*(b.natAbs:ℝ)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hK' : 0 < K+1 := by linarith
    refine ⟨r*δ/(K+1),div_pos (mul_pos hr hδ) hK',?_⟩
    intro f F hsmall
    let P (p : ℕ) := realHostKraPower T (m+1) (f.lag T p)
    have hP (p : ℕ) : 0 ≤ P p := (realHostKraPower_unitInterval T _ (f.lag T p).measurable (f.lag T p).unit).1
    have htop : 0 ≤ realHostKraPower T (m+2) f := (realHostKraPower_unitInterval T _ f.measurable f.unit).1
    have hlim : Tendsto (fun M => windowMean M P) atTop (𝓝 (realHostKraPower T (m+2) f)) := by
      simpa only [P,realHostKraPower_eq_cubeMoment] using tendsto_cubeMoment_derivative (m+1) T f
    have hmult : Tendsto (fun H : ℕ => b.natAbs*H) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (Int.natAbs_pos.mpr hb)) tendsto_id
    have hcrit : K*realHostKraPower T (m+2) f < r*δ := by
      have h := (lt_div_iff₀ hK').mp hsmall
      nlinarith only [h,htop]
    obtain ⟨H,hH,hcut⟩ := ((eventually_gt_atTop 0).and (((hlim.comp hmult).const_mul K).eventually_lt_const hcrit)).exists
    change K*windowMean (b.natAbs*H) P < r*δ at hcut
    obtain ⟨G,hvdc⟩ := anchoredOrbit_vdc T f a F
    let lag (i j : ℕ) := (b*((j:ℤ)-i)).natAbs
    let E (i j N : ℕ) := windowMean N (fun n => (anchoredOrbitCorrelation T (f.lag T (lag i j))
      (fun k => a k.succ) (G i j) n)^2)
    have hstep (i j : ℕ) : ∀ᶠ N in atTop, E i j N ≤ r+δ⁻¹*P (lag i j) := by
      by_cases h : P (lag i j) < δ
      · filter_upwards [hfit (f.lag T (lag i j)) (G i j) h] with N hN
        exact hN.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hδ.le) (hP _)))
      · have hp : 1 ≤ δ⁻¹*P (lag i j) := calc
          1 = δ⁻¹*δ := (inv_mul_cancel₀ hδ.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt h) (inv_nonneg.mpr hδ.le)
        exact Eventually.of_forall fun N => (anchored_square_window_le_one T _ _ _ N).trans (by linarith only [hp,hr])
    have hall := (eventually_all_finset (range H)).mpr fun i _ =>
      (eventually_all_finset (range H)).mpr fun j _ => hstep i j
    have htime := (tendsto_const_div_atTop_nhds_zero_nat (2*(H:ℝ))).eventually_lt_const (half_pos hε)
    filter_upwards [hall,htime,eventually_gt_atTop 0] with N hn htimeN hN
    have hbnd : windowMean H (fun i => windowMean H (fun j => E i j N)) ≤ (ε/2)^2 := by
      calc
        _ ≤ windowMean H (fun i => windowMean H (fun j => r+δ⁻¹*P (lag i j))) :=
          windowMean_mono H fun i hi => windowMean_mono H fun j hj => hn i (mem_range.mpr hi) j (mem_range.mpr hj)
        _ = r+δ⁻¹*windowMean H (fun i => windowMean H (fun j => P (lag i j))) := by
          simp only [windowMean_add_const hH,windowMean_const_mul]
        _ ≤ r+δ⁻¹*(K*windowMean (b.natAbs*H) P) := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (windowMean_difference_dilate_le P hP hb hH) (inv_nonneg.mpr hδ.le))
        _ ≤ r+δ⁻¹*(δ*r) := add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (hcut.le.trans_eq (mul_comm r δ)) (inv_nonneg.mpr hδ.le))
        _ ≤ (ε/2)^2 := by rw [←mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul]; dsimp [r]; nlinarith [sq_nonneg ε]
    have hs := (Real.sqrt_le_sqrt hbnd).trans_eq (Real.sqrt_sq (half_pos hε).le)
    exact (hvdc hN hH).trans (by change 2*(H:ℝ)/(N:ℝ)+Real.sqrt (windowMean H (fun i => windowMean H (fun j => E i j N))) ≤ ε; linarith only [htimeN,hs])

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Function Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] (T : StationaryIntAction X μ)

theorem anchoredOrbitCorrelation_halfDiff {m : ℕ} (f g : UnitObservation X)
    (a : Fin m → ℤ) (F : Fin m → UnitObservation X) :
    anchoredOrbitCorrelation T f a F-anchoredOrbitCorrelation T g a F =
      fun n => 2*anchoredOrbitCorrelation T (f.halfDiff g) a F n := by
  funext n
  let V := finiteOrbitTest T a F n
  have hi (v : UnitObservation X) : Integrable (fun x => v x*V x) μ := (v.mul V).integrable
  change (∫ x, f x*V x ∂μ)-(∫ x, g x*V x ∂μ) = 2*∫ x, f.halfDiff g x*V x ∂μ
  rw [←integral_sub (hi f) (hi g),←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by change f x*V x-g x*V x = 2*((f x-g x)/2*V x); ring

/-- Replacing one coordinate costs precisely twice the correlation of its
normalized residual, with all remaining observations on the same orbit. -/
theorem finiteOrbitCorrelation_change_one {m : ℕ} (a : Fin (m+1) → ℤ)
    (F G : Fin (m+1) → UnitObservation X) (j : Fin (m+1)) (he : ∀ i, i ≠ j → F i = G i) :
    finiteOrbitCorrelation T a F-finiteOrbitCorrelation T a G =
      fun n => 2*anchoredOrbitCorrelation T ((F j).halfDiff (G j))
        (fun i => a (j.succAbove i)-a j) (fun i => F (j.succAbove i)) n := by
  rw [finiteOrbitCorrelation_anchor T a F j,finiteOrbitCorrelation_anchor T a G j]
  have ht : (fun i => G (j.succAbove i)) = fun i => F (j.succAbove i) :=
    funext fun i => (he _ (j.succAbove_ne i)).symm
  rw [ht,anchoredOrbitCorrelation_halfDiff]

/-- Telescoping simultaneous replacements at all finitely many slopes
preserves the positive-integer square mean null error. -/
theorem finiteOrbitCorrelation_replacement {m : ℕ} (a : Fin (m+1) → ℤ)
    (F G : Fin (m+1) → UnitObservation X)
    (hz : ∀ (j : Fin (m+1)) (V : Fin m → UnitObservation X), IntegerMeanNull
      (anchoredOrbitCorrelation T ((F j).halfDiff (G j)) (fun i => a (j.succAbove i)-a j) V)) :
    IntegerMeanNull (finiteOrbitCorrelation T a F-finiteOrbitCorrelation T a G) := by
  classical
  let J (s : Finset (Fin (m+1))) (i : Fin (m+1)) := if i ∈ s then G i else F i
  let C := finiteOrbitCorrelation T a
  have go (s : Finset (Fin (m+1))) : IntegerMeanNull (C F-C (J s)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [J,Finset.notMem_empty,ite_false,sub_self]
      change Tendsto (fun N => integerSquareMean 0 N) atTop (nhds 0)
      simp [integerSquareMean]
    | @insert j s hj ih =>
      have he (i : Fin (m+1)) (hi : i ≠ j) : J s i = J (insert j s) i := by simp [J,hi]
      have h := finiteOrbitCorrelation_change_one T a (J s) (J (insert j s)) j he
      have hs : IntegerMeanNull (C (J s)-C (J (insert j s))) := by
        change IntegerMeanNull (finiteOrbitCorrelation T a (J s)-finiteOrbitCorrelation T a (J (insert j s)))
        rw [h]
        simpa only [J,ite_eq_right hj,Finset.mem_insert_self,ite_true] using
          (hz j (fun i => J s (j.succAbove i))).const_mul 2
      have htot := ih.add hs
      rwa [sub_add_sub_cancel] at htot
  simpa only [J,Finset.mem_univ,ite_true] using go Finset.univ

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter
open scoped Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (T : StationaryIntAction X μ)

/-- Zero Host–Kra power of the distinguished observation makes the original
correlation negligible in ordinary positive-integer square mean. -/
theorem anchoredOrbit_null_of_power {m : ℕ} (f : UnitObservation X) (a : Fin m → ℤ) (ha : ∀ i, a i ≠ 0)
    (F : Fin m → UnitObservation X) (hz : realHostKraPower T (m+1) f = 0) :
    IntegerMeanNull (anchoredOrbitCorrelation T f a F) := by
  apply integerMeanNull_of_windowMean
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hfit⟩ := anchoredOrbit_small_of_power T m a ha (half_pos hε)
  filter_upwards [hfit f F (hz.trans_lt hδ)] with N hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (windowMean_nonneg _ (fun n => sq_nonneg _))]
  exact hn.trans_lt (half_lt_self hε)

/-- The actual cube factor of order m is characteristic in ordinary
square mean for the m+1 point correlation at arbitrary distinct slopes. -/
theorem finiteOrbitCorrelation_cornerFactor {m : ℕ} (a : Fin (m+1) → ℤ) (ha : Function.Injective a)
    (F : Fin (m+1) → UnitObservation X) :
    IntegerMeanNull (finiteOrbitCorrelation T a F-
      finiteOrbitCorrelation T a (fun i => cornerProjection (m+1) T (F i))) := by
  apply finiteOrbitCorrelation_replacement
  intro j V
  exact anchoredOrbit_null_of_power T _ _ (fun i => sub_ne_zero.mpr (fun h => j.succAbove_ne i (ha h))) V
    (cornerProjection_residual m T (F j))

/-- A genuine arithmetic limit for any odd number of distinct shifts may
be replaced by the corresponding corner-factor correlation. -/
theorem IsCorrelationLimit.exists_odd_corner_replacement {k : ℕ} {h : Fin (2*k+1) → ℕ} (hh : Function.Injective h)
    {G : ℕ → ℝ} (hG : IsCorrelationLimit h G) :
    ∃ (ν : ProbabilityMeasure SignalSpace) (hν : MeasurePreserving signalShift ν.toMeasure ν.toMeasure),
      let S := signalAction ν hν
      IntegerMeanNull (G-finiteOrbitCorrelation S (fun i => (h i : ℤ)) (fun _ => cornerProjection (2*k+1) S coordinateObservation)) := by
  obtain ⟨ν,hν,he⟩ := hG.exists_finite_orbit_representation
  refine ⟨ν,hν,?_⟩
  rw [he]
  exact finiteOrbitCorrelation_cornerFactor (signalAction ν hν) (fun i => (h i : ℤ))
    (fun _ _ h => hh (Int.ofNat_injective h)) (fun _ => coordinateObservation)

end

end OddLogChowla

end
