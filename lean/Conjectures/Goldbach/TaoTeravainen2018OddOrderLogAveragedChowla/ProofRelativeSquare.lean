import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofHilbertWindows
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Invariants

section

namespace OddLogChowla

open MeasureTheory Finset

noncomputable section

theorem boundedReal_memLp_two {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) (hb : ∀ x, |f x| ≤ 1) : MemLp f 2 μ :=
  MemLp.of_bound hf 1 (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))

theorem realInner_toLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x*g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hfx hgx
  simp only [hfx,hgx,Real.inner_apply]

theorem boundedReal_toLp_norm_le_one {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : MemLp f 2 μ) (hb : ∀ x, |f x| ≤ 1) : ‖hf.toLp f‖ ≤ 1 := by
  have hi := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x*f x) (C := 1)
    (ae_of_all _ (fun x => by
      simpa only [Real.norm_eq_abs,abs_mul,one_mul] using mul_le_mul (hb x) (hb x) (abs_nonneg _) zero_le_one))
  rw [show μ.real Set.univ = 1 by simp [Measure.real],mul_one,Real.norm_eq_abs] at hi
  have hs := (le_abs_self _).trans hi
  rw [←realInner_toLp hf hf,real_inner_self_eq_norm_sq] at hs
  nlinarith only [hs,norm_nonneg (hf.toLp f)]

/-- Integrating a bounded observation against a bounded family gives a finite
van der Corput estimate directly in terms of integrals of pair products. -/
theorem integral_window_vdc {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ℝ) (hg : AEStronglyMeasurable g μ) (hgb : ∀ x, |g x| ≤ 1)
    (u : ℕ → X → ℝ) (hu : ∀ n, AEStronglyMeasurable (u n) μ) (hub : ∀ n x, |u n x| ≤ 1)
    {N H : ℕ} (hN : 0 < N) (hH : 0 < H) :
    |windowMean N (fun n => ∫ x, g x*u n x ∂μ)| ≤ 2*H/(N:ℝ) +
      Real.sqrt (windowMean H (fun i => windowMean H (fun j =>
        windowMean N (fun n => ∫ x, u (n+i) x*u (n+j) x ∂μ)))) := by
  let G := (boundedReal_memLp_two hg hgb).toLp g
  let U (n : ℕ) := (boundedReal_memLp_two (hu n) (hub n)).toLp (u n)
  have hG : ‖G‖ ≤ 1 := boundedReal_toLp_norm_le_one _ hgb
  have hU (n : ℕ) : ‖U n‖ ≤ 1 := boundedReal_toLp_norm_le_one _ (hub n)
  have hgu (n : ℕ) : inner ℝ G (U n) = ∫ x, g x*u n x ∂μ := realInner_toLp _ _
  have huu (a b : ℕ) : inner ℝ (U a) (U b) = ∫ x, u a x*u b x ∂μ := realInner_toLp _ _
  have he : inner ℝ G (windowMean N U) = windowMean N (fun n => ∫ x, g x*u n x ∂μ) := by
    simp only [windowMean,real_inner_smul_right,inner_sum,hgu,smul_eq_mul]
  have hv := windowMean_vanDerCorput U hU hN hH
  simp only [huu] at hv
  rw [←he]
  apply (abs_real_inner_le_norm G _).trans
  exact ((mul_le_mul_of_nonneg_right hG (norm_nonneg _)).trans_eq (one_mul _)).trans hv

/-- Squared scalar correlations are correlations on a product probability
space. Their finite difference terms are squares of actual scalar integrals. -/
theorem squared_integral_window_vdc {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ℝ) (hg : AEStronglyMeasurable g μ) (hgb : ∀ x, |g x| ≤ 1)
    (u : ℕ → X → ℝ) (hu : ∀ n, AEStronglyMeasurable (u n) μ) (hub : ∀ n x, |u n x| ≤ 1)
    {N H : ℕ} (hN : 0 < N) (hH : 0 < H) :
    windowMean N (fun n => (∫ x, g x*u n x ∂μ)^2) ≤ 2*H/(N:ℝ) +
      Real.sqrt (windowMean H (fun i => windowMean H (fun j =>
        windowMean N (fun n => (∫ x, u (n+i) x*u (n+j) x ∂μ)^2)))) := by
  let tensor (f : X → ℝ) (z : X × X) := f z.1*f z.2
  have ht {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
      AEStronglyMeasurable (tensor f) (μ.prod μ) := hf.comp_fst.mul hf.comp_snd
  have hb {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) (z : X × X) : |tensor f z| ≤ 1 := by
    simpa only [tensor,abs_mul,one_mul] using mul_le_mul (hf z.1) (hf z.2) (abs_nonneg _) zero_le_one
  have hi (f v : X → ℝ) :
      (∫ z, tensor f z*tensor v z ∂μ.prod μ) = (∫ x, f x*v x ∂μ)^2 := by
    rw [sq,←integral_prod_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    dsimp [tensor]
    ring
  have h := integral_window_vdc (μ.prod μ) (tensor g) (ht hg) (hb hgb)
    (fun n => tensor (u n)) (fun n => ht (hu n)) (fun n => hb (hub n)) hN hH
  simp only [hi] at h
  exact (le_abs_self _).trans h

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset

noncomputable section

/-- An integer action preserving one measure. Signed slopes allow any
observation to be used as the anchor. -/
structure StationaryIntAction (X : Type*) [MeasurableSpace X] (μ : Measure X) where
  shift : ℤ → X → X
  shift_zero : ∀ x, shift 0 x = x
  shift_add : ∀ a b x, shift (a+b) x = shift a (shift b x)
  preserves : ∀ a, MeasurePreserving (shift a) μ μ

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem StationaryIntAction.integral_shift (T : StationaryIntAction X μ) (a : ℤ)
    (f : X → ℝ) (hf : Measurable f) : (∫ x, f (T.shift a x) ∂μ) = ∫ x, f x ∂μ := by
  have h := integral_map (μ := μ) (f := f) (T.preserves a).measurable.aemeasurable hf.aestronglyMeasurable
  rw [(T.preserves a).map_eq] at h
  exact h.symm

def shiftedPair (T : StationaryIntAction X μ) (a : ℤ) (f : X → ℝ) (i j : ℕ) (x : X) : ℝ :=
  f (T.shift (a*i) x)*f (T.shift (a*j) x)

theorem shiftedPair_measurable (T : StationaryIntAction X μ) (a : ℤ) {f : X → ℝ}
    (hf : Measurable f) (i j : ℕ) : Measurable (shiftedPair T a f i j) :=
  (hf.comp (T.preserves _).measurable).mul (hf.comp (T.preserves _).measurable)

private theorem abs_mul_unit {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u*v| ≤ 1 := by
  simpa only [abs_mul,one_mul] using mul_le_mul hu hv (abs_nonneg _) zero_le_one

theorem windowMean_mono (N : ℕ) {f g : ℕ → ℝ} (hfg : ∀ n < N, f n ≤ g n) :
    windowMean N f ≤ windowMean N g := by
  rw [windowMean_real,windowMean_real]
  exact div_le_div_of_nonneg_right (sum_le_sum fun n hn => hfg n (mem_range.mp hn)) (Nat.cast_nonneg N)

/-- Two finite differences bound the squared mean of a three-point correlation
using just the four-shift scalar correlations of the middle test g. Both slopes
are signed integers. The two smoothing widths are independent. -/
theorem triple_window_difference_bound [IsProbabilityMeasure μ] (T : StationaryIntAction X μ)
    (a b : ℤ) (f g h : X → ℝ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfb : ∀ x, |f x| ≤ 1) (hgb : ∀ x, |g x| ≤ 1) (hhb : ∀ x, |h x| ≤ 1)
    {N H K : ℕ} (hN : 0 < N) (hH : 0 < H) (hK : 0 < K) :
    windowMean N (fun n => (∫ x, f x*(g (T.shift (a*n) x)*h (T.shift (b*n) x)) ∂μ)^2) ≤
      2*H/(N:ℝ) + Real.sqrt (windowMean H (fun i => windowMean H (fun j =>
        2*K/(N:ℝ) + Real.sqrt (windowMean K (fun s => windowMean K (fun t =>
          (∫ x, shiftedPair T a g i j (T.shift ((a-b)*s) x) *
            shiftedPair T a g i j (T.shift ((a-b)*t) x) ∂μ)^2)))))) := by
  let u (n : ℕ) (x : X) := g (T.shift (a*n) x)*h (T.shift (b*n) x)
  have hum (n : ℕ) : Measurable (u n) :=
    (hg.comp (T.preserves _).measurable).mul (hh.comp (T.preserves _).measurable)
  have hub (n : ℕ) (x : X) : |u n x| ≤ 1 := abs_mul_unit (hgb _) (hhb _)
  have hfirst := squared_integral_window_vdc μ f hf.aestronglyMeasurable hfb u
    (fun n => (hum n).aestronglyMeasurable) hub hN hH
  apply hfirst.trans
  apply add_le_add_right (Real.sqrt_le_sqrt (windowMean_mono H fun i _ => windowMean_mono H fun j _ => ?_)) _
  let G := shiftedPair T a g i j
  let V := shiftedPair T b h i j
  let w (n : ℕ) (x : X) := G (T.shift ((a-b)*n) x)
  have hG : Measurable G := shiftedPair_measurable T a hg i j
  have hV : Measurable V := shiftedPair_measurable T b hh i j
  have hgb' (x : X) : |G x| ≤ 1 := abs_mul_unit (hgb _) (hgb _)
  have hvb (x : X) : |V x| ≤ 1 := abs_mul_unit (hhb _) (hhb _)
  have hrec (n : ℕ) : (∫ x, u (n+i) x*u (n+j) x ∂μ) = ∫ x, V x*w n x ∂μ := by
    rw [←T.integral_shift (b*n) (fun x => V x*w n x) (hV.mul (hG.comp (T.preserves _).measurable))]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    simp only [u,V,w,G,shiftedPair,←T.shift_add,Nat.cast_add]
    ring_nf
  have hsecond := squared_integral_window_vdc μ V hV.aestronglyMeasurable hvb w
    (fun n => (hG.comp (T.preserves _).measurable).aestronglyMeasurable)
    (fun n x => hgb' _) hN hK
  have hstat (s t n : ℕ) : (∫ x, w (n+s) x*w (n+t) x ∂μ) =
      ∫ x, G (T.shift ((a-b)*s) x)*G (T.shift ((a-b)*t) x) ∂μ := by
    rw [←T.integral_shift ((a-b)*n) (fun x => G (T.shift ((a-b)*s) x)*G (T.shift ((a-b)*t) x))
      ((hG.comp (T.preserves _).measurable).mul (hG.comp (T.preserves _).measurable))]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    simp only [w,←T.shift_add,Nat.cast_add]
    ring_nf
  simp only [hstat,windowMean_const hN] at hsecond
  simpa only [hrec] using hsecond

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Filter
open scoped Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The integral of the four corners of a parallelogram in the integer orbit. -/
def rectangleCorrelation (T : StationaryIntAction X μ) (g : X → ℝ) (p q : ℤ) : ℝ :=
  ∫ x, (g x*g (T.shift p x))*(g (T.shift q x)*g (T.shift (p+q) x)) ∂μ

def rectangleEnergy (T : StationaryIntAction X μ) (g : X → ℝ) (a c : ℤ) (H K : ℕ) : ℝ :=
  windowMean H (fun i => windowMean H (fun j => windowMean K (fun s => windowMean K (fun t =>
    (rectangleCorrelation T g (a*((j:ℤ)-i)) (c*((t:ℤ)-s)))^2))))

theorem shiftedPair_integral_eq_rectangle (T : StationaryIntAction X μ) {g : X → ℝ} (hg : Measurable g)
    (a c : ℤ) (i j s t : ℕ) :
    (∫ x, shiftedPair T a g i j (T.shift (c*s) x)*shiftedPair T a g i j (T.shift (c*t) x) ∂μ) =
      rectangleCorrelation T g (a*((j:ℤ)-i)) (c*((t:ℤ)-s)) := by
  let p := a*((j:ℤ)-i)
  let q := c*((t:ℤ)-s)
  let U (x : X) := (g x*g (T.shift p x))*(g (T.shift q x)*g (T.shift (p+q) x))
  have hm : Measurable U := (hg.mul (hg.comp (T.preserves p).measurable)).mul
    ((hg.comp (T.preserves q).measurable).mul (hg.comp (T.preserves (p+q)).measurable))
  change _ = ∫ x, U x ∂μ
  rw [←T.integral_shift (a*i+c*s) U hm]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [U,p,q,shiftedPair,←T.shift_add]
  ring_nf

theorem windowMean_nonneg (N : ℕ) {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) : 0 ≤ windowMean N u := by
  rw [windowMean_real]
  exact div_nonneg (sum_nonneg fun n _ => hu n) (Nat.cast_nonneg N)

theorem windowMean_add_const {N : ℕ} (hN : 0 < N) (b : ℝ) (u : ℕ → ℝ) :
    windowMean N (fun n => b+u n) = b+windowMean N u := by
  calc
    _ = windowMean N (fun _ => b) + windowMean N u := by
      simp only [windowMean,sum_add_distrib,smul_add]
    _ = _ := by rw [windowMean_const hN]

theorem windowMean_sqrt_le {N : ℕ} (hN : 0 < N) (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) :
    windowMean N (fun n => Real.sqrt (u n)) ≤ Real.sqrt (windowMean N u) := by
  have hs := windowMean_norm_sq_le hN (fun n => Real.sqrt (u n))
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hu _)] at hs
  exact (le_abs_self _).trans (Real.le_sqrt_of_sq_le hs)

/-- Only ordinary squares of four-point scalar integrals remain after
differencing. Both smoothing scales can be fixed before the time cutoff tends
to infinity. -/
theorem triple_rectangle_bound [IsProbabilityMeasure μ] (T : StationaryIntAction X μ)
    (a b : ℤ) (f g h : X → ℝ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfb : ∀ x, |f x| ≤ 1) (hgb : ∀ x, |g x| ≤ 1) (hhb : ∀ x, |h x| ≤ 1)
    {N H K : ℕ} (hN : 0 < N) (hH : 0 < H) (hK : 0 < K) :
    windowMean N (fun n => (∫ x, f x*(g (T.shift (a*n) x)*h (T.shift (b*n) x)) ∂μ)^2) ≤
      2*H/(N:ℝ) + Real.sqrt (2*K/(N:ℝ) + Real.sqrt (rectangleEnergy T g a (a-b) H K)) := by
  have hv := triple_window_difference_bound T a b f g h hf hg hh hfb hgb hhb hN hH hK
  simp only [shiftedPair_integral_eq_rectangle T hg,windowMean_add_const hH] at hv
  apply hv.trans
  apply add_le_add_right (Real.sqrt_le_sqrt (add_le_add_right ?_ _)) _
  let energy (i j : ℕ) := windowMean K (fun s => windowMean K (fun t =>
    (rectangleCorrelation T g (a*((j:ℤ)-i)) ((a-b)*((t:ℤ)-s)))^2))
  have hn (i j) : 0 ≤ energy i j := windowMean_nonneg _ (fun _ => windowMean_nonneg _ (fun _ => sq_nonneg _))
  change windowMean H (fun i => windowMean H (fun j => Real.sqrt (energy i j))) ≤
    Real.sqrt (windowMean H (fun i => windowMean H (energy i)))
  apply (windowMean_mono H (fun i _ => windowMean_sqrt_le hH (energy i) (hn i))).trans
  exact windowMean_sqrt_le hH _ (fun i => windowMean_nonneg _ (hn i))

/-- Vanishing of the rectangular four-point energy of one observation implies
vanishing of the ordinary squared three-point correlation. There is no
ergodicity assumption and no exchange of the two smoothing limits. -/
theorem triple_squareMean_zero_of_rectangles [IsProbabilityMeasure μ] (T : StationaryIntAction X μ)
    (a b : ℤ) (f g h : X → ℝ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfb : ∀ x, |f x| ≤ 1) (hgb : ∀ x, |g x| ≤ 1) (hhb : ∀ x, |h x| ≤ 1)
    (hr : ∀ η : ℝ, 0 < η → ∃ H K : ℕ, 0 < H ∧ 0 < K ∧ rectangleEnergy T g a (a-b) H K < η) :
    Tendsto (fun N => windowMean N (fun n =>
      (∫ x, f x*(g (T.shift (a*n) x)*h (T.shift (b*n) x)) ∂μ)^2)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨H,K,hH,hK,hr'⟩ := hr (ε^4) (by positivity)
  let R := rectangleEnergy T g a (a-b) H K
  have h₁ : Real.sqrt R < ε^2 := (Real.sqrt_lt' (sq_pos_of_pos hε)).mpr (by
    convert hr' using 1
    ring)
  have h₂ : Real.sqrt (Real.sqrt R) < ε := (Real.sqrt_lt' hε).mpr h₁
  have hlim : Tendsto (fun N : ℕ => 2*H/(N:ℝ) + Real.sqrt (2*K/(N:ℝ)+Real.sqrt R))
      atTop (𝓝 (Real.sqrt (Real.sqrt R))) := by
    simpa only [zero_add] using (tendsto_const_div_atTop_nhds_zero_nat (2*(H:ℝ))).add
      (((tendsto_const_div_atTop_nhds_zero_nat (2*(K:ℝ))).add_const (Real.sqrt R)).sqrt)
  filter_upwards [eventually_ge_atTop 1,hlim.eventually_lt_const h₂] with N hN he
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (windowMean_nonneg _ (fun _ => sq_nonneg _))]
  exact (triple_rectangle_bound T a b f g h hf hg hh hfb hgb hhb hN hH hK).trans_lt he

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Filter
open scoped Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem rectangleCorrelation_comm (T : StationaryIntAction X μ) (g : X → ℝ) (p q : ℤ) :
    rectangleCorrelation T g p q = rectangleCorrelation T g q p := by
  apply integral_congr_ae
  exact ae_of_all _ fun x => by dsimp; rw [add_comm q p]; ring

theorem rectangleCorrelation_neg_left (T : StationaryIntAction X μ) {g : X → ℝ}
    (hg : Measurable g) (p q : ℤ) :
    rectangleCorrelation T g (-p) q = rectangleCorrelation T g p q := by
  let V (x : X) := (g x*g (T.shift p x))*(g (T.shift q x)*g (T.shift (p+q) x))
  have hm : Measurable V := (hg.mul (hg.comp (T.preserves p).measurable)).mul
    ((hg.comp (T.preserves q).measurable).mul (hg.comp (T.preserves (p+q)).measurable))
  change _ = ∫ x, V x ∂μ
  rw [←T.integral_shift (-p) V hm]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [V,←T.shift_add,add_neg_cancel,T.shift_zero]
  rw [show q+-p = -p+q by ring,show p+q+-p = q by ring]
  ring

theorem rectangleCorrelation_natAbs (T : StationaryIntAction X μ) {g : X → ℝ}
    (hg : Measurable g) (p q : ℤ) :
    rectangleCorrelation T g p q = rectangleCorrelation T g p.natAbs q.natAbs := by
  have leftAbs (n m : ℤ) : rectangleCorrelation T g n m = rectangleCorrelation T g n.natAbs m := by
    rw [Int.natCast_natAbs]
    rcases le_or_gt 0 n with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,rectangleCorrelation_neg_left T hg]
  calc
    _ = _ := leftAbs p q
    _ = _ := rectangleCorrelation_comm T g _ _
    _ = _ := leftAbs q p.natAbs
    _ = _ := rectangleCorrelation_comm T g _ _

theorem windowMean_const_mul (N : ℕ) (b : ℝ) (u : ℕ → ℝ) :
    windowMean N (fun i => b*u i) = b*windowMean N u := by
  rw [windowMean_real,windowMean_real,←mul_sum,mul_div_assoc]

private theorem lag_sum_le (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) {H i : ℕ} (hi : i < H) :
    (∑ j ∈ range H, u ((j:ℤ)-i).natAbs) ≤ 2*∑ n ∈ range H, u n := by
  let v (j : ℕ) := u ((j:ℤ)-i).natAbs
  have hup : ∑ j ∈ (range H).filter (fun j => i ≤ j), v j ≤ ∑ n ∈ range H, u n := by
    apply sum_le_sum_of_injOn (fun j : ℕ => j-i)
    · intro j hj k hk he
      simp only [mem_coe,mem_filter,mem_range] at hj hk
      change j-i = k-i at he
      omega
    · intro n hn
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
      exact mem_range.mpr ((Nat.sub_le ..).trans_lt (mem_range.mp (mem_filter.mp hj).1))
    · intro j hj
      simp only [v,Int.natAbs_natCast_sub_natCast_of_ge (mem_filter.mp hj).2,le_refl]
    · exact fun n _ _ => hu n
  have hdn : ∑ j ∈ (range H).filter (fun j => ¬ i ≤ j), v j ≤ ∑ n ∈ range H, u n := by
    apply sum_le_sum_of_injOn (fun j : ℕ => i-j)
    · intro j hj k hk he
      simp only [mem_coe,mem_filter,mem_range] at hj hk
      change i-j = i-k at he
      omega
    · intro n hn
      obtain ⟨j,_,rfl⟩ := mem_image.mp hn
      exact mem_range.mpr ((Nat.sub_le ..).trans_lt hi)
    · intro j hj
      exact le_of_eq (congrArg u (Int.natAbs_natCast_sub_natCast_of_le
        (le_of_lt (lt_of_not_ge (mem_filter.mp hj).2))))
    · exact fun n _ _ => hu n
  change ∑ j ∈ range H, v j ≤ _
  rw [←sum_filter_add_sum_filter_not (range H) (fun j => i ≤ j) v,two_mul]
  exact add_le_add hup hdn

theorem windowMean_dilate_le (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    {r H : ℕ} (hr : 0 < r) (hH : 0 < H) :
    windowMean H (fun i => u (r*i)) ≤ r*windowMean (r*H) u := by
  have hs : ∑ i ∈ range H, u (r*i) ≤ ∑ n ∈ range (r*H), u n := by
    apply sum_le_sum_of_injOn (fun i : ℕ => r*i)
    · exact fun i _ j _ hij => Nat.eq_of_mul_eq_mul_left hr hij
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hr)
    · exact fun _ _ => le_rfl
    · exact fun n _ _ => hu n
  rw [windowMean_real,windowMean_real,Nat.cast_mul]
  convert div_le_div_of_nonneg_right hs (Nat.cast_nonneg H : 0 ≤ (H:ℝ)) using 1
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hH' : (H:ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  field_simp

/-- A signed lag between two points in the same interval can be replaced by an
ordinary positive lag average, even after restricting to integer multiples. -/
theorem windowMean_difference_dilate_le (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    {a : ℤ} (ha : a ≠ 0) {H : ℕ} (hH : 0 < H) :
    windowMean H (fun i => windowMean H (fun j => u (a*((j:ℤ)-i)).natAbs)) ≤
      (2*a.natAbs:ℝ)*windowMean (a.natAbs*H) u := by
  have hr : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  simp only [Int.natAbs_mul]
  have b := windowMean_dilate_le u hu hr hH
  apply (windowMean_le_const hH (B := 2*windowMean H (fun n => u (a.natAbs*n))) ?_).trans
  · linarith
  · intro i hi
    rw [windowMean_real,windowMean_real,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (lag_sum_le _ (fun _ => hu _) hi) (Nat.cast_nonneg H)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Filter
open scoped Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Compare both differences with ordinary positive lags. The cost is independent
of both smoothing lengths. -/
theorem rectangleEnergy_le_positive (T : StationaryIntAction X μ) {g : X → ℝ}
    (hg : Measurable g) {a c : ℤ} (ha : a ≠ 0) (hc : c ≠ 0)
    {H K : ℕ} (hH : 0 < H) (hK : 0 < K) :
    rectangleEnergy T g a c H K ≤ (4*a.natAbs*c.natAbs:ℝ)*
      windowMean (a.natAbs*H) (fun p => windowMean (c.natAbs*K) (fun q =>
        (rectangleCorrelation T g p q)^2)) := by
  let E (p q : ℕ) := (rectangleCorrelation T g p q)^2
  let V (p : ℕ) := windowMean (c.natAbs*K) (E p)
  have hV (p : ℕ) : 0 ≤ V p := windowMean_nonneg _ (fun _ => sq_nonneg _)
  let f (i j : ℕ) := (a*((j:ℤ)-i)).natAbs
  let t (s t : ℕ) := (c*((t:ℤ)-s)).natAbs
  calc
    _ = windowMean H (fun i => windowMean H (fun j => windowMean K (fun s =>
          windowMean K (fun u => E (f i j) (t s u))))) := by
      unfold rectangleEnergy
      congr 1; funext i; congr 1; funext j; congr 1; funext s; congr 1; funext u
      exact congrArg (·^2) (rectangleCorrelation_natAbs T hg _ _)
    _ ≤ windowMean H (fun i => windowMean H (fun j => (2*c.natAbs:ℝ)*V (f i j))) := by
      exact windowMean_mono H fun i _ => windowMean_mono H fun j _ =>
        windowMean_difference_dilate_le (E (f i j)) (fun _ => sq_nonneg _) hc hK
    _ = (2*c.natAbs:ℝ)*windowMean H (fun i => windowMean H (fun j => V (f i j))) := by
      simp only [windowMean_const_mul]
    _ ≤ (2*c.natAbs:ℝ)*((2*a.natAbs:ℝ)*windowMean (a.natAbs*H) V) :=
      mul_le_mul_of_nonneg_left (windowMean_difference_dilate_le V hV ha hH) (by positivity)
    _ = _ := by dsimp [V,E]; ring

theorem tendsto_windowMean_fixed {S : Type*} {l : Filter S} {v : S → ℕ → ℝ} {w : ℕ → ℝ}
    (H : ℕ) (h : ∀ i < H, Tendsto (fun x => v x i) l (𝓝 (w i))) :
    Tendsto (fun x => windowMean H (v x)) l (𝓝 (windowMean H w)) := by
  simp only [windowMean_real]
  exact (tendsto_finsetSum (range H) (fun i hi => h i (mem_range.mp hi))).div_const _

private theorem tendsto_positive_multiples {r : ℕ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => r*n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hr) tendsto_id

/-- For each lag of g, take the ordinary Cesàro limit of the squared two-point
correlations of its derivative. If those limits average to zero, every
three-point correlation with distinct slopes is null in mean square. -/
theorem triple_squareMean_zero_of_iterated_lags [IsProbabilityMeasure μ]
    (T : StationaryIntAction X μ) (a b : ℤ) (ha : a ≠ 0) (hab : a ≠ b)
    (f g h : X → ℝ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfb : ∀ x, |f x| ≤ 1) (hgb : ∀ x, |g x| ≤ 1) (hhb : ∀ x, |h x| ≤ 1)
    (Q : ℕ → ℝ) (hQ : ∀ p : ℕ, Tendsto (fun K => windowMean K (fun q : ℕ =>
      (rectangleCorrelation T g p q)^2)) atTop (𝓝 (Q p)))
    (hz : Tendsto (fun H => windowMean H Q) atTop (𝓝 0)) :
    Tendsto (fun N => windowMean N (fun n =>
      (∫ x, f x*(g (T.shift (a*n) x)*h (T.shift (b*n) x)) ∂μ)^2)) atTop (𝓝 0) := by
  apply triple_squareMean_zero_of_rectangles T a b f g h hf hg hh hfb hgb hhb
  intro η hη
  let c := a-b
  let D := (4*a.natAbs*c.natAbs:ℝ)
  have hc : c ≠ 0 := sub_ne_zero.mpr hab
  have ha' := Int.natAbs_pos.mpr ha
  have hc' := Int.natAbs_pos.mpr hc
  have hout : Tendsto (fun H => D*windowMean (a.natAbs*H) Q) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (hz.comp (tendsto_positive_multiples ha')).const_mul D
  obtain ⟨H,hH,ht⟩ := ((eventually_ge_atTop 1).and (hout.eventually_lt_const hη)).exists
  have hin : Tendsto (fun K => D*windowMean (a.natAbs*H) (fun p => windowMean (c.natAbs*K)
      (fun q : ℕ => (rectangleCorrelation T g p q)^2))) atTop (𝓝 (D*windowMean (a.natAbs*H) Q)) := by
    apply Filter.Tendsto.const_mul
    apply tendsto_windowMean_fixed
    exact fun i _ => (hQ i).comp (tendsto_positive_multiples hc')
  obtain ⟨K,hK,ht'⟩ := ((eventually_ge_atTop 1).and (hin.eventually_lt_const ht)).exists
  exact ⟨H,K,hH,hK,(rectangleEnergy_le_positive T hg ha hc hH hK).trans_lt ht'⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Filter
open scoped Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem StationaryIntAction.iterate_one (T : StationaryIntAction X μ) (n : ℕ) :
    (T.shift 1)^[n] = T.shift n := by
  funext x
  induction n with
  | zero => simp [T.shift_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Nat.cast_succ,add_comm (n:ℤ),T.shift_add]

def StationaryIntAction.diagonal [SFinite μ] (T : StationaryIntAction X μ) :
    StationaryIntAction (X × X) (μ.prod μ) where
  shift a := Prod.map (T.shift a) (T.shift a)
  shift_zero z := by rcases z with ⟨x,y⟩; simp [T.shift_zero]
  shift_add a b z := by rcases z with ⟨x,y⟩; simp [T.shift_add]
  preserves a := (T.preserves a).prod (T.preserves a)

def StationaryIntAction.koopman (T : StationaryIntAction X μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (T.shift 1) (T.preserves 1)).toContinuousLinearMap

/-- The cross-correlation of two L² observables averages to the pairing with the fixed
part of the translated observable. -/
theorem tendsto_crossCorrelation_projection (T : StationaryIntAction X μ) {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Tendsto (fun K => windowMean K (fun k : ℕ => ∫ x, f x*g (T.shift k x) ∂μ)) atTop
      (𝓝 (inner ℝ (hf.toLp f) ((T.koopman.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto
        (hg.toLp g) : Lp ℝ 2 μ))) := by
  let V := hg.toLp g
  let U := T.koopman
  have hop : ‖U‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  let P := (U.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto V
  have hMET := U.tendsto_birkhoffAverage_orthogonalProjection hop V
  have hlim : Tendsto (fun K => inner ℝ (hf.toLp f) (windowMean K (fun k => U^[k] V))) atTop
      (𝓝 (inner ℝ (hf.toLp f) (P : Lp ℝ 2 μ))) := tendsto_const_nhds.inner hMET
  have hi (k : ℕ) : inner ℝ (hf.toLp f) (U^[k] V) = ∫ x, f x*g (T.shift k x) ∂μ := by
    have he : U^[k] V = Lp.compMeasurePreserving ((T.shift 1)^[k]) ((T.preserves 1).iterate k) V :=
      congrFun (Lp.compMeasurePreserving_iterate (E := ℝ) (p := 2) (T.preserves 1) k) V
    rw [he,Lp.toLp_compMeasurePreserving,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,(hg.comp_measurePreserving ((T.preserves 1).iterate k)).coeFn_toLp]
      with x hx hy
    rw [hx,hy,Real.inner_apply,Function.comp_apply,T.iterate_one]
  simpa only [windowMean,real_inner_smul_right,inner_sum,hi,smul_eq_mul] using hlim

/-- The ordinary mean of an autocorrelation is the squared norm of its invariant projection. -/
theorem tendsto_autocorrelation_projection (T : StationaryIntAction X μ) {f : X → ℝ}
    (hf : MemLp f 2 μ) :
    Tendsto (fun K => windowMean K (fun k : ℕ => ∫ x, f x*f (T.shift k x) ∂μ))
      atTop (𝓝 (‖(T.koopman.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto (hf.toLp f)‖^2)) := by
  let V := hf.toLp f
  let K := T.koopman.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
  let P := K.orthogonalProjectionOnto V
  have hP : inner ℝ V (P : Lp ℝ 2 μ) = ‖P‖^2 :=
    (K.inner_orthogonalProjectionOnto_eq_of_mem_right P V).symm.trans (real_inner_self_eq_norm_sq P)
  rw [←hP]
  exact tendsto_crossCorrelation_projection T hf hf

theorem exists_autocorrelation_mean (T : StationaryIntAction X μ) {f : X → ℝ}
    (hf : MemLp f 2 μ) :
    ∃ L : ℝ, Tendsto (fun K => windowMean K (fun k : ℕ => ∫ x, f x*f (T.shift k x) ∂μ))
      atTop (𝓝 L) :=
  ⟨_,tendsto_autocorrelation_projection T hf⟩

/-- The ordinary mean of squared scalar autocorrelations exists on every
probability-preserving system. The invariant projection is taken on the
product system. -/
theorem exists_squared_autocorrelation_mean [IsProbabilityMeasure μ]
    (T : StationaryIntAction X μ) {v : X → ℝ}
    (hv : Measurable v) (hb : ∀ x, |v x| ≤ 1) :
    ∃ L : ℝ, Tendsto (fun K => windowMean K (fun k : ℕ => (∫ x, v x*v (T.shift k x) ∂μ)^2))
      atTop (𝓝 L) := by
  let w (z : X × X) := v z.1*v z.2
  have hm : Measurable w := (hv.comp measurable_fst).mul (hv.comp measurable_snd)
  have hl : MemLp w 2 (μ.prod μ) := MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => by
    simpa only [w,Real.norm_eq_abs,abs_mul,one_mul] using mul_le_mul (hb z.1) (hb z.2) (abs_nonneg _) zero_le_one)
  obtain ⟨L,hL⟩ := exists_autocorrelation_mean T.diagonal hl
  have he (k : ℕ) : (∫ z, w z*w (T.diagonal.shift k z) ∂μ.prod μ) =
      (∫ x, v x*v (T.shift k x) ∂μ)^2 := by
    rw [sq,←integral_prod_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by dsimp [w,StationaryIntAction.diagonal]; ring)
  exact ⟨L,by simpa only [he] using hL⟩

/-- The first two positive lags applied to g determine a canonical scalar
power. The inner limsup is in fact a limit, including for nonergodic T. -/
def rectangleLagMean (T : StationaryIntAction X μ) (g : X → ℝ) (p : ℕ) : ℝ :=
  limsup (fun K => windowMean K (fun q : ℕ => (rectangleCorrelation T g p q)^2)) atTop

theorem tendsto_rectangleLagMean [IsProbabilityMeasure μ] (T : StationaryIntAction X μ) {g : X → ℝ}
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (p : ℕ) :
    Tendsto (fun K => windowMean K (fun q : ℕ => (rectangleCorrelation T g p q)^2)) atTop
      (𝓝 (rectangleLagMean T g p)) := by
  let v (x : X) := g x*g (T.shift p x)
  have hm : Measurable v := hg.mul (hg.comp (T.preserves _).measurable)
  have hv (x : X) : |v x| ≤ 1 := by
    simpa only [v,abs_mul,one_mul] using mul_le_mul (hb x) (hb _) (abs_nonneg _) zero_le_one
  obtain ⟨L,hL⟩ := exists_squared_autocorrelation_mean T hm hv
  have he (q : ℕ) : (∫ x, v x*v (T.shift q x) ∂μ) = rectangleCorrelation T g p q := by
    simp only [v,rectangleCorrelation,T.shift_add]
  simp only [he] at hL
  rwa [rectangleLagMean,hL.limsup_eq]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Filter
open scoped Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def lagDerivative (T : StationaryIntAction X μ) (p : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  f x*f (T.shift p x)

theorem lagDerivative_measurable (T : StationaryIntAction X μ) (p : ℕ) {f : X → ℝ}
    (hf : Measurable f) : Measurable (lagDerivative T p f) :=
  hf.mul (hf.comp (T.preserves _).measurable)

theorem lagDerivative_unit (T : StationaryIntAction X μ) (p : ℕ) {f : X → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (x : X) : |lagDerivative T p f x| ≤ 1 := by
  simpa only [lagDerivative,abs_mul,one_mul] using mul_le_mul (hf x) (hf _) (abs_nonneg _) zero_le_one

/-- Squared norm of the projection onto the invariant real L²-functions. -/
def invariantPower (T : StationaryIntAction X μ) (f : X → ℝ) : ℝ := by
  classical
  exact if hf : MemLp f 2 μ then
    ‖(T.koopman.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto (hf.toLp f)‖^2 else 0

/-- Recursive Host–Kra powers for real functions. In degree one the invariant
projection retains the entire invariant subspace on a nonergodic system. -/
def realHostKraPower (T : StationaryIntAction X μ) : ℕ → (X → ℝ) → ℝ
  | 0, _ => 0
  | 1, f => invariantPower T f
  | d+2, f => limsup (fun H => windowMean H (fun p => realHostKraPower T (d+1) (lagDerivative T p f))) atTop

theorem sq_integral_le_invariantPower [IsProbabilityMeasure μ] (T : StationaryIntAction X μ)
    {f : X → ℝ} (hf : MemLp f 2 μ) : (∫ x, f x ∂μ)^2 ≤ invariantPower T f := by
  let O : MemLp (fun _ : X => (1:ℝ)) 2 μ := memLp_const 1
  let K := T.koopman.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
  have hfixed : O.toLp _ ∈ K := by
    change Lp.compMeasurePreserving (T.shift 1) (T.preserves 1) (O.toLp _) = O.toLp _
    rw [Lp.toLp_compMeasurePreserving]
    rfl
  let e : K := ⟨O.toLp _,hfixed⟩
  have hone : ‖e‖ ≤ 1 := boundedReal_toLp_norm_le_one O (by simp)
  have hinner : inner ℝ (O.toLp _) (hf.toLp f) = ∫ x, f x ∂μ := by
    simpa only [one_mul] using realInner_toLp O hf
  have hb := abs_real_inner_le_norm e (K.orthogonalProjectionOnto (hf.toLp f))
  rw [K.inner_orthogonalProjectionOnto_eq_of_mem_left] at hb
  change |inner ℝ (O.toLp _) (hf.toLp f)| ≤ _ at hb
  rw [hinner] at hb
  have hv := hb.trans ((mul_le_mul_of_nonneg_right hone (norm_nonneg _)).trans_eq (one_mul _))
  simpa only [invariantPower,dite_eq_left hf,sq_abs,K] using pow_le_pow_left₀ (abs_nonneg _) hv 2

theorem windowMean_unitInterval (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1) (N : ℕ) :
    0 ≤ windowMean N u ∧ windowMean N u ≤ 1 := by
  refine ⟨windowMean_nonneg _ (fun n => (hu n).1),?_⟩
  by_cases hN : N = 0
  · simp [hN,windowMean]
  · exact windowMean_le_const (Nat.pos_of_ne_zero hN) (fun n _ => (hu n).2)

theorem limsup_unitInterval {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1) :
    0 ≤ limsup v atTop ∧ limsup v atTop ≤ 1 := by
  have hlo : atTop.IsBoundedUnder (· ≥ ·) v := ⟨0,show ∀ᶠ n in atTop, 0 ≤ v n from
    Eventually.of_forall fun n => (hv n).1⟩
  have hup : atTop.IsBoundedUnder (· ≤ ·) v := ⟨1,show ∀ᶠ n in atTop, v n ≤ 1 from
    Eventually.of_forall fun n => (hv n).2⟩
  exact ⟨le_limsup_of_frequently_le (Eventually.of_forall fun n => (hv n).1).frequently hup,
    limsup_le_of_le hlo.isCoboundedUnder_flip (Eventually.of_forall fun n => (hv n).2)⟩

theorem realHostKraPower_unitInterval [IsProbabilityMeasure μ] (T : StationaryIntAction X μ)
    (d : ℕ) {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    0 ≤ realHostKraPower T d f ∧ realHostKraPower T d f ≤ 1 := by
  induction d generalizing f with
  | zero => norm_num [realHostKraPower]
  | succ d ih =>
    cases d with
    | zero =>
      have hL : MemLp f 2 μ := boundedReal_memLp_two hf.aestronglyMeasurable hb
      rw [realHostKraPower,invariantPower,dite_eq_left hL]
      refine ⟨sq_nonneg _,?_⟩
      have he := ((T.koopman.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).norm_orthogonalProjectionOnto_apply_le (hL.toLp f)).trans
        (boundedReal_toLp_norm_le_one hL hb)
      simpa using pow_le_pow_left₀ (norm_nonneg _) he 2
    | succ j =>
      exact limsup_unitInterval (windowMean_unitInterval _ (fun p =>
        ih (lagDerivative_measurable T p hf) (lagDerivative_unit T p hb)))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory MeasureTheory

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]

/-- Draw two independent copies conditionally on the same factor. -/
def relativeSquare (μ : Measure X) [IsFiniteMeasure μ] (hm : m ≤ mX) :
    Measure (X × X) :=
  ((condExpKernel μ m) ×ₖ (condExpKernel μ m)) ∘ₘ (μ.trim hm)

instance (μ : Measure X) [IsProbabilityMeasure μ] (hm : m ≤ mX) :
    IsProbabilityMeasure (relativeSquare μ hm) := by
  let : IsProbabilityMeasure (μ.trim hm) := ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ, measure_univ]⟩
  unfold relativeSquare
  infer_instance

@[simp] theorem relativeSquare_map_fst (μ : Measure X) [IsFiniteMeasure μ]
    (hm : m ≤ mX) : (relativeSquare μ hm).map Prod.fst = μ := by
  unfold relativeSquare
  rw [Measure.map_comp _ _ measurable_fst]
  rw [← Kernel.fst_eq,Kernel.fst_prod,condExpKernel_comp_trim hm]

@[simp] theorem relativeSquare_map_snd (μ : Measure X) [IsFiniteMeasure μ]
    (hm : m ≤ mX) : (relativeSquare μ hm).map Prod.snd = μ := by
  unfold relativeSquare
  rw [Measure.map_comp _ _ measurable_snd]
  rw [← Kernel.snd_eq,Kernel.snd_prod,condExpKernel_comp_trim hm]

/-- Moments of a relatively independent pair are computed by ordinary conditional expectations.
The integrability assumption on the pair holds in particular for bounded measurable observables. -/
theorem integral_relativeSquare_mul (μ : Measure X) [IsFiniteMeasure μ]
    (hm : m ≤ mX) {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun z : X × X => f z.1 * g z.2) (relativeSquare μ hm)) :
    (∫ z : X × X, f z.1 * g z.2 ∂relativeSquare μ hm) = ∫ x, μ[f|m] x * μ[g|m] x ∂μ := by
  let K := condExpKernel μ m
  let M := μ.trim hm
  let P := K ×ₖ K
  have hi : Integrable (fun z : X × X => f z.1 * g z.2) ((P ∘ₖ Kernel.const Unit M) ()) := hfg
  have h := Kernel.integral_comp hi
  change (∫ z : X × X, f z.1 * g z.2 ∂relativeSquare μ hm) = ∫ x, ∫ z : X × X, f z.1 * g z.2 ∂P x ∂M at h
  rw [h]
  simp only [P,Kernel.prod_apply,integral_prod_mul]
  rw [integral_trim hm (f := fun x => μ[f|m] x * μ[g|m] x) (stronglyMeasurable_condExp.mul stronglyMeasurable_condExp)]
  apply integral_congr_ae
  filter_upwards [condExp_ae_eq_trim_integral_condExpKernel hm hf,
    condExp_ae_eq_trim_integral_condExpKernel hm hg] with x hx hy
  rw [hx,hy]

end

end OddLogChowla

end
