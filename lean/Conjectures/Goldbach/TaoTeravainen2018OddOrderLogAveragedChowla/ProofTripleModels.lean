import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMeanApproximation
import Mathlib
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofRectangleTests

section

namespace OddLogChowla

open Finset Filter
open scoped Topology

noncomputable section

def integerRms (f : ℕ → ℝ) (L : ℕ) : ℝ := Real.sqrt (integerSquareMean f L)

theorem integerRms_add_le (f g : ℕ → ℝ) (L : ℕ) :
    integerRms (f+g) L ≤ integerRms f L + integerRms g L := by
  have hid : (fun n => ((f+g) n)^2) = ((fun n => (f n)^2) + (fun n => (g n)^2)) +
      (2 : ℝ) • (fun n => f n*g n) := by
    funext n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hmass : integerSquareMean (f+g) L =
      integerSquareMean f L + integerSquareMean g L + 2*integerMean L (fun n => f n*g n) := by
    change integerMean L (fun n => ((f+g) n)^2) = _
    rw [hid, map_add, map_add, map_smul]
    rfl
  have hcs := Real.le_sqrt_of_sq_le (integerMean_mul_sq_le L f g)
  rw [Real.sqrt_mul (integerSquareMean_nonneg _ _)] at hcs
  unfold integerRms
  apply Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
  rw [hmass, add_sq, Real.sq_sqrt (integerSquareMean_nonneg _ _), Real.sq_sqrt (integerSquareMean_nonneg _ _)]
  linarith only [hcs]

theorem dist_integerRms_le (f g : ℕ → ℝ) (L : ℕ) :
    dist (integerRms f L) (integerRms g L) ≤ integerRms (f-g) L := by
  have hf := integerRms_add_le (f-g) g L
  have hg := integerRms_add_le (g-f) f L
  rw [sub_add_cancel] at hf hg
  have he : integerRms (g-f) L = integerRms (f-g) L := by
    have eqsq (n : ℕ) : ((g-f) n)^2 = ((f-g) n)^2 := by simp only [Pi.sub_apply]; ring
    simp only [integerRms, integerSquareMean, eqsq]
  rw [he] at hg
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith only [hg],by linarith only [hf]⟩

/-- Square means of errors inherit convergence from a square-mean-dense family
whose pairwise differences have square means along each fixed dilation. -/
theorem exists_dilated_error_energy_limit (F g : ℕ → ℝ) (A : Set (ℕ → ℝ))
    (hfit : ∀ η : ℝ, 0 < η → ∃ b ∈ A, ∀ᶠ L in atTop, integerSquareMean (F-b) L ≤ η)
    (hpairs : ∀ b ∈ A, ∀ d : ℕ, 0 < d → ∃ l : ℝ,
      Tendsto (integerSquareMean (fun n => (b-g) (d*n))) atTop (𝓝 l))
    (d : ℕ) (hd : 0 < d) :
    ∃ l : ℝ, Tendsto (integerSquareMean (fun n => (F-g) (d*n))) atTop (𝓝 l) := by
  let dil (f : ℕ → ℝ) (n : ℕ) := f (d*n)
  let x := integerRms (dil (F-g))
  have ht : Tendsto (fun n : ℕ => d*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ d*n; nlinarith only [hd]) tendsto_id
  have hc : CauchySeq x := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    let r := (ε/4)^2/(d : ℝ)
    obtain ⟨b,hb,herr⟩ := hfit r (by dsimp [r]; positivity)
    let y := integerRms (dil (b-g))
    obtain ⟨v,hv⟩ := hpairs b hb d hd
    have hy : CauchySeq y := (show Tendsto y atTop (𝓝 (Real.sqrt v)) from hv.sqrt).cauchySeq
    have hclose : ∀ᶠ L in atTop, dist (x L) (y L) ≤ ε/4 := by
      filter_upwards [ht.eventually herr] with L hL
      have diff : dil (F-g) - dil (b-g) = dil (F-b) := by
        funext n
        dsimp [dil]
        ring
      apply (dist_integerRms_le (dil (F-g)) (dil (b-g)) L).trans
      rw [diff]
      apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      apply (integerSquareMean_dilate_le (F-b) hd L).trans
      apply (mul_le_mul_of_nonneg_left hL hd'.le).trans_eq
      dsimp [r]
      field_simp
    obtain ⟨N,hN⟩ := eventually_atTop.mp hclose
    obtain ⟨K,hK⟩ := Metric.cauchySeq_iff.mp hy (ε/4) (by positivity)
    refine ⟨max N K,?_⟩
    intro m hm n hn
    have h₁ := hN m ((le_max_left ..).trans hm)
    have h₂ := hN n ((le_max_left ..).trans hn)
    have h₃ := hK m ((le_max_right ..).trans hm) n ((le_max_right ..).trans hn)
    rw [dist_comm (x n)] at h₂
    linarith only [h₁,h₂,h₃,dist_triangle (x m) (y m) (x n),dist_triangle (y m) (y n) (x n),hε]
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v^2,?_⟩
  have hx (L : ℕ) : (x L)^2 = integerSquareMean (dil (F-g)) L :=
    Real.sq_sqrt (integerSquareMean_nonneg _ _)
  simpa only [hx] using hv.pow 2

theorem mean_approximation_of_dense_family (F : ℕ → ℝ) (A : Set (ℕ → ℝ)) (B : ℝ)
    (hfit : ∀ η : ℝ, 0 < η → ∃ g ∈ A, (∀ n, |F n-g n| ≤ B) ∧
      ∀ᶠ L in atTop, integerSquareMean (F-g) L ≤ η)
    (hcan : ∀ g ∈ A, IntegerDilationCancellation g)
    (hpair : ∀ b ∈ A, ∀ g ∈ A, ∀ d : ℕ, 0 < d → ∃ l : ℝ,
      Tendsto (integerSquareMean (fun n => (b-g) (d*n))) atTop (𝓝 l)) :
    HasMeanDilationApproximation F := by
  classical
  intro ρ hρ
  let η := ρ/(B^2+1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨g,hg,hB,herr⟩ := hfit η hη
  have he (d : ℕ) : ∃ v : ℝ, 0 < d →
      Tendsto (integerSquareMean (fun n => (F-g) (d*n))) atTop (𝓝 v) := by
    by_cases hd : 0 < d
    · obtain ⟨v,hv⟩ := exists_dilated_error_energy_limit F g A (fun t ht => by
        obtain ⟨b,hb,_,h⟩ := hfit t ht
        exact ⟨b,hb,h⟩) (fun b hb => hpair b hb g hg) d hd
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun h => (hd h).elim⟩
  choose a ha using he
  refine ⟨g,B,η,a,hcan g hg,hB,herr,?_,ha⟩
  have hh : η*(B^2+1) = ρ := div_mul_cancel₀ _ (by positivity)
  nlinarith only [hh,hη.le]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Filter
open scoped Topology ComplexConjugate

noncomputable section

def HasIntegerMean (f : ℕ → ℝ) : Prop :=
  ∃ l : ℝ, Tendsto (fun L => integerMean L f) atTop (𝓝 l)

theorem HasIntegerMean.add {f g : ℕ → ℝ} (hf : HasIntegerMean f) (hg : HasIntegerMean g) :
    HasIntegerMean (f+g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,by simpa only [map_add] using ha.add hb⟩

theorem HasIntegerMean.sub {f g : ℕ → ℝ} (hf : HasIntegerMean f) (hg : HasIntegerMean g) :
    HasIntegerMean (f-g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a-b,by simpa only [map_sub] using ha.sub hb⟩

theorem HasIntegerMean.smul {f : ℕ → ℝ} (hf : HasIntegerMean f) (r : ℝ) :
    HasIntegerMean (r • f) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨r*a,by simpa only [map_smul,smul_eq_mul] using ha.const_mul r⟩

theorem hasIntegerMean_sum {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ)
    (h : ∀ i ∈ S, HasIntegerMean (f i)) : HasIntegerMean (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Real trigonometric polynomials restricted to a rotation orbit. Each frequency
may be torsion or have infinite order. -/
def FiniteCircleSum (f : ℕ → ℝ) : Prop :=
  ∃ (r : ℕ) (z : Fin r → Circle) (c : Fin r → ℂ), f = ∑ i, circlePhase (z i) (c i)

theorem FiniteCircleSum.integer_cancellation {f : ℕ → ℝ} (hf : FiniteCircleSum f) :
    IntegerDilationCancellation f := by
  obtain ⟨r,z,c,rfl⟩ := hf
  exact finite_sum_integer_cancellation univ _ (fun i _ => circlePhase_integer_cancellation (z i) (c i))

theorem FiniteCircleSum.product_mean {f g : ℕ → ℝ} (hf : FiniteCircleSum f)
    (hg : FiniteCircleSum g) (d : ℕ) : HasIntegerMean (fun n => f (d*n)*g (d*n)) := by
  obtain ⟨r,z,c,rfl⟩ := hf
  obtain ⟨s,w,b,rfl⟩ := hg
  have he : (fun n => (∑ i, circlePhase (z i) (c i)) (d*n) * (∑ j, circlePhase (w j) (b j)) (d*n)) =
      ∑ i, ∑ j, (fun n => circlePhase ((z i)^d) (c i) n * circlePhase ((w j)^d) (b j) n) := by
    funext n
    simp only [Finset.sum_apply, sum_mul, mul_sum, circlePhase_dilate]
    exact sum_comm
  rw [he]
  apply hasIntegerMean_sum
  intro i _
  apply hasIntegerMean_sum
  intro j _
  rw [circlePhase_product]
  exact (HasIntegerMean.add (exists_circlePhase_mean _ _) (exists_circlePhase_mean _ _)).smul _

theorem dilated_energy_of_product_means {f g : ℕ → ℝ} {d : ℕ}
    (hff : HasIntegerMean (fun n => f (d*n)*f (d*n)))
    (hgg : HasIntegerMean (fun n => g (d*n)*g (d*n)))
    (hfg : HasIntegerMean (fun n => f (d*n)*g (d*n))) :
    ∃ l : ℝ, Tendsto (integerSquareMean (fun n => (f-g) (d*n))) atTop (𝓝 l) := by
  change HasIntegerMean (fun n => ((f-g) (d*n))^2)
  have he : (fun n => ((f-g) (d*n))^2) =
      ((fun n => f (d*n)*f (d*n))+(fun n => g (d*n)*g (d*n))) -
      (2 : ℝ) • (fun n => f (d*n)*g (d*n)) := by
    funext n
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact (hff.add hgg).sub (hfg.smul 2)

theorem FiniteCircleSum.dilated_difference_energy {f g : ℕ → ℝ}
    (hf : FiniteCircleSum f) (hg : FiniteCircleSum g) (d : ℕ) :
    ∃ l : ℝ, Tendsto (integerSquareMean (fun n => (f-g) (d*n))) atTop (𝓝 l) := by
  exact dilated_energy_of_product_means (hf.product_mean hf d) (hg.product_mean hg d) (hf.product_mean hg d)

/-- Every correlation limit with bounded square-mean approximations by finite
circle sums vanishes at one, for arbitrary odd correlation order. -/
theorem IsCorrelationLimit.zero_of_circle_approximation {k : ℕ} {h : Fin (2*k+1) → ℕ} {F : ℕ → ℝ}
    (hF : IsCorrelationLimit h F) (B : ℝ)
    (hfit : ∀ η : ℝ, 0 < η → ∃ g, FiniteCircleSum g ∧ (∀ n, |F n-g n| ≤ B) ∧
      ∀ᶠ L in atTop, integerSquareMean (F-g) L ≤ η) : F 1 = 0 := by
  apply limit_zero_of_signed_dilation hF.squareComparison
  apply hF.signed_witness_of_mean_approximation
  exact mean_approximation_of_dense_family F {g | FiniteCircleSum g} B hfit
    (fun _ hg => hg.integer_cancellation) (fun _ hf _ hg d _ => hf.dilated_difference_energy hg d)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Filter
open scoped Topology Classical

noncomputable section

/-- The ordinary integer mean, used only with a proof that the defining limit exists. -/
def meanValue (f : ℕ → ℝ) : ℝ := if h : HasIntegerMean f then h.choose else 0

theorem HasIntegerMean.tendsto_value {f : ℕ → ℝ} (h : HasIntegerMean f) :
    Tendsto (fun L => integerMean L f) atTop (𝓝 (meanValue f)) := by
  simpa only [meanValue,dite_eq_left h] using h.choose_spec

theorem abs_integerMean_le {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n, |f n| ≤ B) (L : ℕ) :
    |integerMean L f| ≤ B := by
  rcases L.eq_zero_or_pos with rfl|hL
  · simpa [integerMean] using hB
  · apply abs_le.mpr
    constructor
    · rw [←integerMean_const hL (-B)]
      exact integerMean_mono L fun n => (abs_le.mp (hf n)).1
    · rw [←integerMean_const hL B]
      exact integerMean_mono L fun n => (abs_le.mp (hf n)).2

def fiberIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X) (u : X → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∫ x, u x n ∂μ

theorem abs_fiberIntegral_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {u : X → ℕ → ℝ} {B : ℝ} (hb : ∀ x n, |u x n| ≤ B) (n : ℕ) :
    |fiberIntegral μ u n| ≤ B := by
  have hi := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => u x n)
    (ae_of_all _ (fun x => (Real.norm_eq_abs _).trans_le (hb x n)))
  simpa only [fiberIntegral,Real.norm_eq_abs,show μ.real Set.univ = 1 by simp [Measure.real],mul_one] using hi

/-- Ordinary means commute with a probability mixture under a uniform bound.
Only almost-everywhere existence of the individual limits is required. -/
theorem meanValue_integral {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {u : X → ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hu : ∀ n, AEStronglyMeasurable (fun x => u x n) μ)
    (hb : ∀ x n, |u x n| ≤ B) (hl : ∀ᵐ x ∂μ, HasIntegerMean (u x)) :
    Integrable (fun x => meanValue (u x)) μ ∧
      Tendsto (fun L => integerMean L (fiberIntegral μ u)) atTop (𝓝 (∫ x, meanValue (u x) ∂μ)) := by
  let T (L : ℕ) (x : X) := integerMean L (u x)
  have hm (L : ℕ) : AEStronglyMeasurable (T L) μ := by
    simpa only [T,integerMean,LinearMap.coe_mk,AddHom.coe_mk,div_eq_mul_inv] using
      ((Icc 1 L).aestronglyMeasurable_fun_sum (fun n _ => hu n)).mul_const ((L:ℝ)⁻¹)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun L => T L x) atTop (𝓝 (meanValue (u x))) :=
    hl.mono fun _ hx => hx.tendsto_value
  have hbound (L : ℕ) : ∀ᵐ x ∂μ, ‖T L x‖ ≤ B := ae_of_all _ (fun x =>
    (Real.norm_eq_abs _).trans_le (abs_integerMean_le hB (hb x) L))
  have hT (x : X) (hx : HasIntegerMean (u x)) : ‖meanValue (u x)‖ ≤ B :=
    le_of_tendsto hx.tendsto_value.norm (Eventually.of_forall fun L =>
      (Real.norm_eq_abs _).trans_le (abs_integerMean_le hB (hb x) L))
  refine ⟨(integrable_const B).mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hlim)
    (hl.mono hT),?_⟩
  have hd := tendsto_integral_of_dominated_convergence (fun _ => B) hm (integrable_const B) hbound hlim
  apply hd.congr
  intro L
  change (∫ x, (∑ n ∈ Icc 1 L, u x n)/(L:ℝ) ∂μ) = (∑ n ∈ Icc 1 L, ∫ x, u x n ∂μ)/(L:ℝ)
  rw [integral_div,integral_finsetSum _]
  intro n _
  exact (integrable_const B).mono' (hu n) (ae_of_all _ (fun x => (Real.norm_eq_abs _).trans_le (hb x n)))

/-- Pointwise pair means pass to a mixture in one argument, with the other
argument any bounded deterministic sequence. -/
theorem hasIntegerMean_fiber_mul {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {u : X → ℕ → ℝ} {b : ℕ → ℝ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : ∀ n, AEStronglyMeasurable (fun x => u x n) μ)
    (hb : ∀ x n, |u x n| ≤ B) (hc : ∀ n, |b n| ≤ C)
    (hpair : ∀ᵐ x ∂μ, HasIntegerMean (fun n => u x n*b n)) :
    HasIntegerMean (fun n => fiberIntegral μ u n*b n) := by
  have hh := (meanValue_integral μ (u := fun x n => u x n*b n) (mul_nonneg hB hC)
    (fun n => (hu n).mul_const _) (fun x n => by
      rw [abs_mul]; exact mul_le_mul (hb x n) (hc n) (abs_nonneg _) hB) hpair).2
  refine ⟨_, hh.congr (fun L => congrArg (integerMean L) (funext (fun n => ?_)))⟩
  change (∫ x, u x n*b n ∂μ) = (∫ x, u x n ∂μ)*b n
  exact integral_mul_const _ _

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Finset

noncomputable section

/-- The equally weighted empirical mean of m observations at independently
sampled coordinates. -/
def sampleAverage {X : Type*} {m : ℕ} (t : Fin m → X) (u : X → ℝ) : ℝ :=
  (∑ i, u (t i))/(m : ℝ)

theorem abs_sampleAverage_le {X : Type*} {m : ℕ} (hm : 0 < m)
    (t : Fin m → X) {u : X → ℝ} {B : ℝ} (hb : ∀ x, |u x| ≤ B) : |sampleAverage t u| ≤ B := by
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [sampleAverage,abs_div,abs_of_pos hmr,div_le_iff₀ hmr]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    (∑ i : Fin m, |u (t i)|) ≤ ∑ _ : Fin m, B := sum_le_sum fun _ _ => hb _
    _ = _ := by simp [mul_comm]

/-- For |u| ≤ B the expected squared error of the empirical mean is at most
B²/m. This bound holds separately at every time index of a family of sequences. -/
theorem sampleAverage_integral_error {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {u : X → ℝ} (hu : AEStronglyMeasurable u μ)
    {B : ℝ} (hb : ∀ x, |u x| ≤ B) {m : ℕ} (hm : 0 < m) :
    (∫ t : Fin m → X, (sampleAverage t u - ∫ x, u x ∂μ)^2
      ∂Measure.pi (fun _ : Fin m => μ)) ≤ B^2/(m : ℝ) := by
  classical
  let ν := Measure.pi (fun _ : Fin m => μ)
  let S : (Fin m → X) → ℝ := ∑ i : Fin m, (fun t => u (t i))
  have hu2 : MemLp u 2 μ := MemLp.of_bound hu B (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))
  have huint := hu2.integrable (by norm_num)
  have hterms (i : Fin m) : Integrable (fun t : Fin m → X => u (t i)) ν :=
    integrable_comp_eval huint
  have hS : Integrable S ν := integrable_finsetSum' _ (fun i _ => hterms i)
  have hES : (∫ t, S t ∂ν) = (m : ℝ)*(∫ x, u x ∂μ) := by
    simp only [S,Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => hterms i)]
    have hei (i : Fin m) : (∫ t : Fin m → X, u (t i) ∂ν) = ∫ x, u x ∂μ :=
      integral_comp_eval (μ := fun _ : Fin m => μ) (i := i) hu
    simp only [hei,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hvariance : variance S ν = (m : ℝ)*variance u μ := by
    simpa only [S,ν,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (variance_sum_pi (ι := Fin m) (Ω := fun _ => X) (μ := fun _ => μ)
        (X := fun _ => u) (fun _ => hu2))
  have hv : variance u μ ≤ B^2 := by
    simpa only [sub_neg_eq_add,←two_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
      variance_le_sq_of_bounded (a := -B) (b := B) (ae_of_all _ fun x => abs_le.mp (hb x)) hu.aemeasurable
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have he (t : Fin m → X) : (sampleAverage t u - ∫ x, u x ∂μ)^2 =
      ((S t - (∫ t, S t ∂ν))^2)/(m : ℝ)^2 := by
    rw [hES]
    simp only [sampleAverage,S,Finset.sum_apply]
    field_simp
  simp_rw [he]
  rw [integral_div,←variance_eq_integral hS.aestronglyMeasurable.aemeasurable,hvariance]
  calc
    (m : ℝ)*variance u μ/(m : ℝ)^2 = variance u μ/(m : ℝ) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hv hmr.le

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Filter
open scoped Topology

noncomputable section

def sampledSequence {X : Type*} {m : ℕ} (t : Fin m → X) (u : X → ℕ → ℝ) (n : ℕ) : ℝ :=
  sampleAverage t (fun x => u x n)

private theorem hasIntegerMean_sample_mul {X : Type*} {m : ℕ} (t : Fin m → X)
    (u : X → ℕ → ℝ) (b : ℕ → ℝ) (hc : ∀ i, HasIntegerMean (fun n => u (t i) n*b n)) :
    HasIntegerMean (fun n => sampledSequence t u n*b n) := by
  have he : (fun n => sampledSequence t u n*b n) =
      ((m:ℝ)⁻¹) • (∑ i, (fun n => u (t i) n*b n)) := by
    funext n
    simp only [sampledSequence,sampleAverage,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,←sum_mul]
    ring
  rw [he]
  exact (hasIntegerMean_sum univ _ (fun i _ => hc i)).smul _

private theorem hasIntegerMean_empirical_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {u : X → ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hu : ∀ n, AEStronglyMeasurable (fun x => u x n) μ)
    (hb : ∀ x n, |u x n| ≤ B) (hpair : ∀ x y, HasIntegerMean (fun n => u x n*u y n))
    {m : ℕ} (t : Fin m → X) :
    HasIntegerMean (fun n => (sampledSequence t u n-fiberIntegral μ u n)^2) := by
  let F := fiberIntegral μ u
  let S := sampledSequence t u
  have hF (x : X) : HasIntegerMean (fun n => F n*u x n) :=
    hasIntegerMean_fiber_mul μ hB hB hu hb (hb x) (Eventually.of_forall fun y => hpair y x)
  have huF (x : X) : HasIntegerMean (fun n => u x n*F n) := by simpa only [mul_comm] using hF x
  have hFF : HasIntegerMean (fun n => F n*F n) := hasIntegerMean_fiber_mul μ hB hB hu hb
    (abs_fiberIntegral_le μ hb) (Eventually.of_forall huF)
  have hSF : HasIntegerMean (fun n => S n*F n) := hasIntegerMean_sample_mul t u F fun i => huF (t i)
  have hSu (x : X) : HasIntegerMean (fun n => S n*u x n) :=
    hasIntegerMean_sample_mul t u _ fun i => hpair (t i) x
  have hSS : HasIntegerMean (fun n => S n*S n) := hasIntegerMean_sample_mul t u S fun i => by
    simpa only [mul_comm] using hSu (t i)
  have he : (fun n => (S n-F n)^2) =
      ((fun n => S n*S n)+(fun n => F n*F n))-(2:ℝ) • (fun n => S n*F n) := by
    funext n
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  change HasIntegerMean (fun n => (S n-F n)^2)
  rw [he]
  exact (hSS.add hFF).sub (hSF.smul 2)

/-- A deterministic m-point empirical mixture approximates the original
probability mixture in ordinary squared mean, with error B²/m. All averages of
pairs of fibers are assumed to exist, including the diagonal. The selected
tuple works for the entire sequence of cutoffs. -/
theorem exists_fiber_sample {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {u : X → ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ n, AEStronglyMeasurable (fun x => u x n) μ) (hb : ∀ x n, |u x n| ≤ B)
    (hpair : ∀ x y, HasIntegerMean (fun n => u x n*u y n)) {m : ℕ} (hm : 0 < m) :
    ∃ (t : Fin m → X) (l : ℝ), l ≤ B^2/(m:ℝ) ∧
      Tendsto (integerSquareMean (sampledSequence t u-fiberIntegral μ u)) atTop (𝓝 l) := by
  classical
  let ν := Measure.pi (fun _ : Fin m => μ)
  let E (t : Fin m → X) (n : ℕ) := (sampledSequence t u n-fiberIntegral μ u n)^2
  have hEm (n : ℕ) : AEStronglyMeasurable (fun t => E t n) ν := by
    have hi (i : Fin m) : AEStronglyMeasurable (fun t : Fin m → X => u (t i) n) ν :=
      (hu n).comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => μ) i)
    have hs := (univ.aestronglyMeasurable_fun_sum (fun i _ => hi i)).mul_const ((m:ℝ)⁻¹)
    have he := hs.sub (aestronglyMeasurable_const (b := fiberIntegral μ u n))
    simpa only [E,sampledSequence,sampleAverage,div_eq_mul_inv,sq,Pi.sub_def,Pi.mul_def] using he.mul he
  have hEb (t : Fin m → X) (n : ℕ) : |E t n| ≤ (2*B)^2 := by
    have hs : |sampledSequence t u n| ≤ B := abs_sampleAverage_le hm t (fun x => hb x n)
    have hf := abs_fiberIntegral_le μ hb n
    change |(sampledSequence t u n-fiberIntegral μ u n)^2| ≤ _
    rw [abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    exact (abs_sub _ _).trans ((add_le_add hs hf).trans_eq (two_mul B).symm)
  have hp (t : Fin m → X) : HasIntegerMean (E t) := hasIntegerMean_empirical_error μ hB hu hb hpair t
  obtain ⟨hi,ht⟩ := meanValue_integral ν (u := E) (sq_nonneg (2*B)) hEm hEb (Eventually.of_forall hp)
  have hpoint (n : ℕ) : fiberIntegral ν E n ≤ B^2/(m:ℝ) := sampleAverage_integral_error μ
    (hu n) (fun x => hb x n) hm
  have hbound : (∫ t, meanValue (E t) ∂ν) ≤ B^2/(m:ℝ) := by
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop 1] with L hL
    rw [←integerMean_const hL (B^2/(m:ℝ))]
    exact integerMean_mono L hpoint
  obtain ⟨t,ht'⟩ := exists_le_integral hi
  exact ⟨t,meanValue (E t),ht'.trans hbound,(hp t).tendsto_value⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Filter
open scoped Topology

noncomputable section

/-- Approximation at arbitrary accuracy in the ordinary integer square mean. -/
def InSquareMeanClosure (A : Submodule ℝ (ℕ → ℝ)) (f : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ g ∈ A, ∀ᶠ L in atTop, integerSquareMean (f-g) L ≤ η

theorem InSquareMeanClosure.sub {A : Submodule ℝ (ℕ → ℝ)} {f g : ℕ → ℝ}
    (hf : InSquareMeanClosure A f) (hg : InSquareMeanClosure A g) : InSquareMeanClosure A (f-g) := by
  intro η hη
  obtain ⟨b,hb,he⟩ := hf (η/4) (by positivity)
  obtain ⟨c,hc,he'⟩ := hg (η/4) (by positivity)
  refine ⟨b-c,A.sub_mem hb hc,?_⟩
  filter_upwards [he,he'] with L h1 h2
  rw [show (f-g)-(b-c) = (f-b)-(g-c) by abel]
  apply (integerSquareMean_sub_le _ _ L).trans
  linarith

/-- Convergence of pair products on a linear space extends to all pairs in
its square-mean closure, even after taking a fixed positive integer dilation. -/
theorem InSquareMeanClosure.product_mean {A : Submodule ℝ (ℕ → ℝ)} {f g : ℕ → ℝ}
    (hf : InSquareMeanClosure A f) (hg : InSquareMeanClosure A g)
    (hpair : ∀ u ∈ A, ∀ v ∈ A, ∀ d : ℕ, 0 < d →
      HasIntegerMean (fun n => u (d*n)*v (d*n))) {d : ℕ} (hd : 0 < d) :
    HasIntegerMean (fun n => f (d*n)*g (d*n)) := by
  have hsq (u : ℕ → ℝ) (hu : InSquareMeanClosure A u) : HasIntegerMean (fun n => (u (d*n))^2) := by
    have he := exists_dilated_error_energy_limit u 0 A hu (fun b hb e he => by
      obtain ⟨l,hl⟩ := hpair b hb b hb e he
      refine ⟨l,?_⟩
      simp only [sub_zero]
      change Tendsto (fun L => integerMean L (fun n => (b (e*n))^2)) atTop (𝓝 l)
      simpa only [sq] using hl) d hd
    obtain ⟨l,hl⟩ := he
    change Tendsto (fun L => integerMean L (fun n => ((u-0) (d*n))^2)) atTop (𝓝 l) at hl
    exact ⟨l,by simpa only [sub_zero] using hl⟩
  have he : (fun n => f (d*n)*g (d*n)) =
      (1/2:ℝ) • (((fun n => (f (d*n))^2)+(fun n => (g (d*n))^2))-
        (fun n => ((f-g) (d*n))^2)) := by
    funext n
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
    ring
  rw [he]
  exact (((hsq f hf).add (hsq g hg)).sub (hsq (f-g) (hf.sub hg))).smul _

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Filter
open scoped Topology

noncomputable section

/-- Bounded square-mean approximation in a common real linear class passes
from every fiber to the probability mixture. No measurable choice of individual
approximants is needed. The integrals only involve the original fibers. -/
theorem bounded_approximation_fiberIntegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {u : X → ℕ → ℝ} {B D : ℝ} (hB : 0 ≤ B)
    (hu : ∀ n, AEStronglyMeasurable (fun x => u x n) μ) (hb : ∀ x n, |u x n| ≤ B)
    (A : Submodule ℝ (ℕ → ℝ)) (hpair : ∀ f ∈ A, ∀ g ∈ A, ∀ d : ℕ, 0 < d →
      HasIntegerMean (fun n => f (d*n)*g (d*n)))
    (hfit : ∀ x, ∀ η : ℝ, 0 < η → ∃ g ∈ A, (∀ n, |u x n-g n| ≤ D) ∧
      ∀ᶠ L in atTop, integerSquareMean (u x-g) L ≤ η)
    {η : ℝ} (hη : 0 < η) : ∃ g ∈ A, (∀ n, |fiberIntegral μ u n-g n| ≤ 2*B+D) ∧
      ∀ᶠ L in atTop, integerSquareMean (fiberIntegral μ u-g) L ≤ η := by
  classical
  let δ := η/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcl (x : X) : InSquareMeanClosure A (u x) := by
    intro ε hε
    obtain ⟨g,hg,_,he⟩ := hfit x ε hε
    exact ⟨g,hg,he⟩
  have hp (x y : X) : HasIntegerMean (fun n => u x n*u y n) := by
    simpa only [one_mul] using (hcl x).product_mean (hcl y) hpair (d := 1) (by decide)
  obtain ⟨m,hm'⟩ := exists_nat_gt (B^2/δ)
  have hmr : 0 < (m : ℝ) := (div_nonneg (sq_nonneg _) hδ.le).trans_lt hm'
  have hm : 0 < m := by exact_mod_cast hmr
  have hsmall : B^2/(m:ℝ) < δ :=
    (div_lt_iff₀ hmr).mpr (by simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hm')
  obtain ⟨t,l,hl,hconv⟩ := exists_fiber_sample μ hB hu hb hp hm
  choose g hg hgb hge using fun i : Fin m => hfit (t i) δ hδ
  let G := (m:ℝ)⁻¹ • ∑ i, g i
  let F := fiberIntegral μ u
  let S := sampledSequence t u
  have hG : G ∈ A := A.smul_mem _ (A.sum_mem (fun i _ => hg i))
  have he : S-G = fun n => (∑ i, (u (t i)-g i) n)/(m:ℝ) := by
    funext n
    simp only [S,G,sampledSequence,sampleAverage,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_apply,sum_sub_distrib,div_eq_inv_mul,mul_sub]
  have hFS (n : ℕ) : |F n-S n| ≤ 2*B := (abs_sub _ _).trans
    ((add_le_add (abs_fiberIntegral_le μ hb n) (abs_sampleAverage_le hm t (fun x => hb x n))).trans_eq (two_mul B).symm)
  have hSG (n : ℕ) : |(S-G) n| ≤ D := by
    rw [he]
    exact abs_sampleAverage_le hm (id : Fin m → Fin m) (u := fun i => (u (t i)-g i) n) (fun i => hgb i n)
  refine ⟨G,hG,fun n => ?_,?_⟩
  · change |F n-G n| ≤ 2*B+D
    rw [show F n-G n = (F n-S n)+(S n-G n) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hFS n) (hSG n))
  · have hSF : ∀ᶠ L in atTop, integerSquareMean (F-S) L ≤ δ := by
      filter_upwards [hconv.eventually_le_const (hl.trans_lt hsmall)] with L hL
      simpa only [F,S,integerSquareMean,Pi.sub_apply,sub_sq_comm] using hL
    have hall := (eventually_all_finset (univ : Finset (Fin m))).mpr fun i _ => hge i
    filter_upwards [hSF,hall] with L hf hL
    have hJ := integerSquareMean_average_le (fun i => u (t i)-g i) L univ (by simpa using hm)
    simp only [card_univ,Fintype.card_fin,←he] at hJ
    have hsum := sum_le_sum hL
    have hsg : integerSquareMean (S-G) L ≤ δ := hJ.trans ((div_le_iff₀ hmr).mpr (by
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using hsum))
    change integerSquareMean (F-G) L ≤ η
    rw [show F-G = (F-S)+(S-G) by abel]
    apply (integerSquareMean_add_le _ _ L).trans
    dsimp [δ] at hf hsg
    linarith

/-- A common cancellation class with pair means and bounded fiberwise
approximations yields the required dilation approximation on a general mixture. -/
theorem meanDilationApproximation_fiberIntegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {u : X → ℕ → ℝ} {B D : ℝ} (hB : 0 ≤ B)
    (hu : ∀ n, AEStronglyMeasurable (fun x => u x n) μ) (hb : ∀ x n, |u x n| ≤ B)
    (A : Submodule ℝ (ℕ → ℝ)) (hcan : ∀ f ∈ A, IntegerDilationCancellation f)
    (hpair : ∀ f ∈ A, ∀ g ∈ A, ∀ d : ℕ, 0 < d → HasIntegerMean (fun n => f (d*n)*g (d*n)))
    (hfit : ∀ x, ∀ η : ℝ, 0 < η → ∃ g ∈ A, (∀ n, |u x n-g n| ≤ D) ∧
      ∀ᶠ L in atTop, integerSquareMean (u x-g) L ≤ η) : HasMeanDilationApproximation (fiberIntegral μ u) := by
  apply mean_approximation_of_dense_family (fiberIntegral μ u) A (2*B+D)
    (fun _ hη => bounded_approximation_fiberIntegral μ hB hu hb A hpair hfit hη) hcan
  intro f hf g hg d hd
  exact dilated_energy_of_product_means (hpair f hf f hf d hd) (hpair g hg g hg d hd) (hpair f hf g hg d hd)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter
open scoped Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem sample_orbit_triples (T : StationaryIntAction X μ) (a b c : ℤ)
    (f g h : UnitObservation X) (A : Submodule ℝ (ℕ → ℝ))
    (hpair : ∀ u ∈ A, ∀ v ∈ A, ∀ d : ℕ, 0 < d → HasIntegerMean (fun n => u (d*n)*v (d*n)))
    (hA : ∀ᵐ x ∂μ, orbitTripleValue T a b c f g h x ∈ A) {η : ℝ} (hη : 0 < η) :
    ∃ g' ∈ A, (∀ n, |threeOrbitCorrelation T a b c f g h n - g' n| ≤ 2) ∧
      ∀ᶠ L in atTop, integerSquareMean (threeOrbitCorrelation T a b c f g h-g') L ≤ η := by
  classical
  let v := orbitTripleValue T a b c f g h
  let u (x : X) : ℕ → ℝ := if v x ∈ A then v x else 0
  have hae : u =ᵐ[μ] v := hA.mono fun x hx => ite_eq_left hx
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => u x n) μ :=
    (orbitTripleValue_measurable T a b c f g h n).aestronglyMeasurable.congr (hae.mono fun x hx => congrFun hx.symm n)
  have hb (x : X) (n : ℕ) : |u x n| ≤ 1 := by
    by_cases hx : v x ∈ A
    · simpa only [u,ite_eq_left hx] using orbitTripleValue_unit T a b c f g h x n
    · simp [u,hx]
  have hmemb (x : X) : u x ∈ A := by by_cases hx : v x ∈ A <;> simp [u,hx]
  have hfit x (ε : ℝ) (hε : 0 < ε) : ∃ t ∈ A, (∀ n, |u x n-t n| ≤ 0) ∧
      ∀ᶠ L in atTop, integerSquareMean (u x-t) L ≤ ε := by
    refine ⟨u x,hmemb x,fun n => by simp,Eventually.of_forall fun L => ?_⟩
    simpa [integerSquareMean] using hε.le
  have he : fiberIntegral μ u = threeOrbitCorrelation T a b c f g h := by
    funext n
    exact integral_congr_ae (hae.mono fun x hx => congrFun hx n)
  simpa only [he,mul_one,add_zero] using bounded_approximation_fiberIntegral μ zero_le_one hm hb A hpair hfit hη

/-- A common family of pointwise orbit models for the three characteristic observations yields
square-mean dilation approximation of the original correlation. Fiber membership is needed only
almost everywhere. The fixed-dilation limits are inherited by closure. -/
theorem threeOrbitCorrelation_approximation_of_models (T : StationaryIntAction X μ)
    (a b c : ℤ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f g h F G H : UnitObservation X)
    (hf : realHostKraPower T 3 (f.halfDiff F) = 0) (hg : realHostKraPower T 3 (g.halfDiff G) = 0)
    (hh : realHostKraPower T 3 (h.halfDiff H) = 0) (A : Submodule ℝ (ℕ → ℝ))
    (hcan : ∀ t ∈ A, IntegerDilationCancellation t)
    (hpair : ∀ u ∈ A, ∀ v ∈ A, ∀ d : ℕ, 0 < d → HasIntegerMean (fun n => u (d*n)*v (d*n)))
    (hmodel : ∀ δ : ℝ, 0 < δ → ∃ U V W : UnitObservation X,
      ((∫ x, |F x-U x| ∂μ)+(∫ x, |G x-V x| ∂μ)+(∫ x, |H x-W x| ∂μ) ≤ δ) ∧
      ∀ᵐ x ∂μ, orbitTripleValue T a b c U V W x ∈ A) :
    HasMeanDilationApproximation (threeOrbitCorrelation T a b c f g h) := by
  let C (u v w : UnitObservation X) := threeOrbitCorrelation T a b c u v w
  have hb (u v w : UnitObservation X) (n : ℕ) : |C u v w n| ≤ 1 :=
    abs_fiberIntegral_le μ (orbitTripleValue_unit T a b c u v w) n
  have hnull : IntegerMeanNull (C f g h-C F G H) :=
    threeOrbitCorrelation_replacement T a b c hab hac hbc f g h F G H hf hg hh
  apply mean_approximation_of_dense_family (C f g h) A 4 _ hcan
  · intro u hu v hv d hd
    exact dilated_energy_of_product_means (hpair u hu u hu d hd) (hpair v hv v hv d hd) (hpair u hu v hv d hd)
  · intro η hη
    let r := η/16
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨U,V,W,hsmall,hA⟩ := hmodel (Real.sqrt r) (Real.sqrt_pos.mpr hr)
    have hdiff (n : ℕ) : |(C F G H-C U V W) n| ≤ Real.sqrt r :=
      (threeOrbitCorrelation_L1_bound T a b c F G H U V W n).trans hsmall
    obtain ⟨t,ht,hbound,happrox⟩ := sample_orbit_triples T a b c U V W A hpair hA hr
    refine ⟨t,ht,fun n => ?_,?_⟩
    · rw [show C f g h n-t n = (C f g h n-C U V W n)+(C U V W n-t n) by ring]
      apply (abs_add_le _ _).trans
      have he := (abs_sub (C f g h n) (C U V W n)).trans (add_le_add (hb f g h n) (hb U V W n))
      linarith only [he,hbound n]
    · filter_upwards [hnull.eventually_le_const hr,happrox,eventually_gt_atTop 0] with L hn ht hL
      have he : integerSquareMean (C F G H-C U V W) L ≤ r := by
        apply (integerMean_mono L (g := fun _ => r) (fun n => ?_)).trans_eq (integerMean_const hL r)
        simpa only [sq_abs,Real.sq_sqrt hr.le] using pow_le_pow_left₀ (abs_nonneg _) (hdiff n) 2
      have h₁ := integerSquareMean_add_le (C f g h-C F G H) (C F G H-C U V W) L
      have h₂ := integerSquareMean_add_le (C f g h-C U V W) (C U V W-t) L
      rw [sub_add_sub_cancel] at h₁ h₂
      change integerSquareMean (C U V W-t) L ≤ r at ht
      change integerSquareMean (C f g h-t) L ≤ η
      dsimp [r] at he hn ht
      linarith only [h₁,h₂,hn,he,ht,hη]

end

end OddLogChowla

end
