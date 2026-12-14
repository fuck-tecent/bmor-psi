import Mathlib
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceEngine

section PartAngleTaylorAverage

namespace Tri.Angle

open Finset

variable {Ω ι : Type*}

private theorem weighted_abs_mul_le (s : Finset Ω) (p f g : Ω → ℝ)
    (hp : ∀ ω ∈ s, 0 ≤ p ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ ω ∈ s, p ω * (f ω)^2 ≤ a^2)
    (hg : ∑ ω ∈ s, p ω * (g ω)^2 ≤ b^2) :
    ∑ ω ∈ s, p ω * (|f ω| * |g ω|) ≤ a*b := by
  let u := fun ω => Real.sqrt (p ω)*|f ω|
  let v := fun ω => Real.sqrt (p ω)*|g ω|
  have hUV : (∑ ω ∈ s, u ω*v ω) = ∑ ω ∈ s, p ω*(|f ω| * |g ω|) := by
    apply sum_congr rfl
    intro ω hω
    dsimp [u, v]
    calc
      _ = (Real.sqrt (p ω))^2*(|f ω| * |g ω|) := by ring
      _ = _ := by rw [Real.sq_sqrt (hp ω hω)]
  have hF (f : Ω → ℝ) : (∑ ω ∈ s, (Real.sqrt (p ω)*|f ω|)^2) =
      ∑ ω ∈ s, p ω*(f ω)^2 := by
    apply sum_congr rfl
    intro ω hω
    rw [mul_pow, Real.sq_sqrt (hp ω hω), sq_abs]
  rw [← hUV]
  calc
    _ ≤ Real.sqrt (∑ ω ∈ s, (u ω)^2) * Real.sqrt (∑ ω ∈ s, (v ω)^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s u v
    _ ≤ a*b := by
      dsimp [u, v]
      rw [hF f, hF g]
      apply mul_le_mul
      · exact (Real.sqrt_le_sqrt hf).trans_eq (Real.sqrt_sq ha)
      · exact (Real.sqrt_le_sqrt hg).trans_eq (Real.sqrt_sq hb)
      · exact Real.sqrt_nonneg _
      · exact ha

/-- A finite weighted second-moment bound for the sum of absolute endpoint displacements. -/
theorem weighted_endpoint_displacement (s : Finset Ω) (I : Finset ι)
    (p : Ω → ℝ) (d : Ω → ι → ℝ) (σ : ι → ℝ)
    (hp : ∀ ω ∈ s, 0 ≤ p ω) (hσ : ∀ i ∈ I, 0 ≤ σ i)
    (hvar : ∀ i ∈ I, (∑ ω ∈ s, p ω*(d ω i)^2) ≤ (σ i)^2) :
    ∑ ω ∈ s, p ω*(∑ i ∈ I, |d ω i|)^2 ≤ (∑ i ∈ I, σ i)^2 := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ ω ∈ s, p ω*(|d ω i| * |d ω j|) := by
      simp only [pow_two, sum_mul, mul_sum]
      rw [sum_comm (s := s) (t := I)]
      apply sum_congr rfl
      intro i _
      rw [sum_comm (s := s) (t := I)]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro ω _
      rw [mul_comm (|d ω j|)]
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, σ i*σ j := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      exact weighted_abs_mul_le s p (fun ω => d ω i) (fun ω => d ω j)
        hp (hσ i hi) (hσ j hj) (hvar i hi) (hvar j hj)
    _ = _ := by
      rw [pow_two, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]

/-- Mean and root-mean-square errors after cancellation of the centered linear term. -/
theorem angle_average_of_endpoint_bounds (s : Finset Ω) (I : Finset ι)
    (p : Ω → ℝ) (d : Ω → ι → ℝ) (σ slope : ι → ℝ) (A : Ω → ℝ)
    (base W L length : ℝ) (hW : 0 ≤ W) (hL : 0 ≤ L) (hLen : 0 ≤ length)
    (hp : ∀ ω ∈ s, 0 ≤ p ω) (hmass : ∑ ω ∈ s, p ω = 1)
    (hσ : ∀ i ∈ I, 0 ≤ σ i) (hmean : ∀ i ∈ I, ∑ ω ∈ s, p ω*d ω i = 0)
    (hvar : ∀ i ∈ I, (∑ ω ∈ s, p ω*(d ω i)^2) ≤ (σ i)^2)
    (hTaylor : ∀ ω ∈ s, A ω - base - (∑ i ∈ I, slope i*d ω i) ≤
      (27/2)*(W*(∑ i ∈ I, |d ω i|)^2 + (L/2)*(∑ i ∈ I, (d ω i)^2)))
    (hLip : ∀ ω ∈ s, |A ω - base| ≤ (27/2)*W*length*(∑ i ∈ I, |d ω i|)) :
    ((∑ ω ∈ s, p ω*A ω) ≤ base + (27/2)*(W*(∑ i ∈ I, σ i)^2 +
      (L/2)*(∑ i ∈ I, (σ i)^2))) ∧
    Real.sqrt (∑ ω ∈ s, p ω*(A ω-base)^2) ≤ (27/2)*W*length*(∑ i ∈ I, σ i) := by
  have hdisp := weighted_endpoint_displacement s I p d σ hp hσ hvar
  constructor
  · have hlin : (∑ ω ∈ s, p ω*(∑ i ∈ I, slope i*d ω i)) = 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_eq_zero
      intro i hi
      simp_rw [mul_left_comm (p _) (slope i), ← mul_sum, hmean i hi, mul_zero]
    have hsquares : (∑ ω ∈ s, p ω*(∑ i ∈ I, (d ω i)^2)) ≤ ∑ i ∈ I, (σ i)^2 := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_le_sum hvar
    have h := sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hTaylor ω hω) (hp ω hω)
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul s p base, hmass, one_mul, hlin,
      sub_zero, mul_left_comm (p _) (27/2), ← mul_sum, mul_add, sum_add_distrib,
      mul_left_comm (p _) W, mul_left_comm (p _) (L/2), ← mul_sum] at h
    have hright := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hdisp hW)
        (mul_le_mul_of_nonneg_left hsquares (div_nonneg hL (by norm_num : (0 : ℝ) ≤ 2))))
      (by norm_num : (0 : ℝ) ≤ 27/2)
    linarith only [h.trans hright]
  · let C := (27/2)*W*length
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hsum : 0 ≤ ∑ i ∈ I, σ i := sum_nonneg hσ
    have hin : (∑ ω ∈ s, p ω*(A ω-base)^2) ≤ C^2*(∑ i ∈ I, σ i)^2 := by
      calc
        _ ≤ ∑ ω ∈ s, p ω*(C*(∑ i ∈ I, |d ω i|))^2 := by
          apply sum_le_sum
          intro ω hω
          apply mul_le_mul_of_nonneg_left _ (hp ω hω)
          rw [← sq_abs (A ω-base)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hLip ω hω) 2
        _ = C^2*(∑ ω ∈ s, p ω*(∑ i ∈ I, |d ω i|)^2) := by
          simp_rw [mul_pow, mul_left_comm (p _) (C^2), ← mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hdisp (sq_nonneg _)
    rw [← mul_pow] at hin
    exact (Real.sqrt_le_sqrt hin).trans_eq (Real.sqrt_sq (mul_nonneg hC hsum))

end Tri.Angle

end PartAngleTaylorAverage

section PartAngleTaylorWeight

namespace Tri.Angle

noncomputable section
open Set

/-- Source band for the three variables. -/
def sourceBand : Set ℝ := Icc (2/7 : ℝ) (3/7)

/-- The angular weight with the common factor 27 removed. -/
def angleWeight (a b c : ℝ) : ℝ := 1 + 5*moment a b c

theorem angleWeight_nonneg (a b c : ℝ) : 0 ≤ angleWeight a b c := by
  unfold angleWeight moment
  positivity

theorem angleWeight_le {a b c : ℝ} (ha : a ∈ sourceBand) (hb : b ∈ sourceBand)
    (hc : c ∈ sourceBand) (hsum : a+b+c=1) : angleWeight a b c ≤ (107/100 : ℝ) := by
  change (2/7 : ℝ) ≤ a ∧ a ≤ 3/7 at ha
  change (2/7 : ℝ) ≤ b ∧ b ≤ 3/7 at hb
  change (2/7 : ℝ) ≤ c ∧ c ≤ 3/7 at hc
  have hab := mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hb.1)
  have hac := mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hc.1)
  have hbc := mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hc.1)
  have hsq := congrArg (fun x : ℝ => (x-6/7)^2) hsum
  unfold angleWeight moment
  nlinarith only [hab, hac, hbc, hsum, hsq]

theorem angleWeight_first_third (a b c : ℝ) : angleWeight a b c = angleWeight c b a := by
  unfold angleWeight moment
  ring

theorem angleWeight_first_second (a b c : ℝ) : angleWeight a b c = angleWeight b a c := by
  unfold angleWeight moment
  ring

/-- Varying one coordinate keeps the other unchanged and the sum equal to one. -/
theorem angleWeight_variation {a a' b c c' : ℝ}
    (ha : a ∈ sourceBand) (ha' : a' ∈ sourceBand)
    (hc : c ∈ sourceBand) (hc' : c' ∈ sourceBand)
    (hsum : a+b+c=1) (hsum' : a'+b+c'=1) :
    |angleWeight a b c-angleWeight a' b c'| ≤ (10/7 : ℝ)*|a-a'| := by
  change (2/7 : ℝ) ≤ a ∧ a ≤ 3/7 at ha
  change (2/7 : ℝ) ≤ a' ∧ a' ≤ 3/7 at ha'
  change (2/7 : ℝ) ≤ c ∧ c ≤ 3/7 at hc
  change (2/7 : ℝ) ≤ c' ∧ c' ≤ 3/7 at hc'
  have heq : angleWeight a b c-angleWeight a' b c' = 5*(a-a')*((a-c)+(a'-c')) := by
    unfold angleWeight moment
    rw [show c = 1-a-b from by linarith only [hsum],
        show c' = 1-a'-b from by linarith only [hsum']]
    ring
  have h : |(a-c)+(a'-c')| ≤ (2/7 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith only [ha.1, ha.2, ha'.1, ha'.2, hc.1, hc.2, hc'.1, hc'.2]
  rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  calc
    _ ≤ (5*|a-a'|)*(2/7) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end
end Tri.Angle

end PartAngleTaylorWeight

section PartAngleTaylorWindows

namespace Tri.Angle

open Set MeasureTheory Finset
open scoped ENNReal

noncomputable section

variable {ι : Type*}

def realBands (I : Finset ι) (l r : ι → ℝ) : Set ℝ := ⋃ i ∈ I, Ico (l i) (r i)

theorem mem_realBands {I : Finset ι} {l r : ι → ℝ} {t : ℝ} :
    t ∈ realBands I l r ↔ ∃ i ∈ I, l i ≤ t ∧ t < r i := by
  simp [realBands, and_left_comm]

theorem realBands_measurable (I : Finset ι) (l r : ι → ℝ) : MeasurableSet (realBands I l r) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico

theorem realBands_subset_sourceBand {I : Finset ι} {l r : ι → ℝ}
    (hl : ∀ i ∈ I, l i ∈ sourceBand) (hr : ∀ i ∈ I, r i ∈ sourceBand) :
    realBands I l r ⊆ sourceBand := by
  intro t ht
  obtain ⟨i, hi, hli, hri⟩ := mem_realBands.mp ht
  exact ⟨(hl i hi).1.trans hli, hri.le.trans (hr i hi).2⟩

/-- Translation in a single coordinate of the plane `t+y+z=1`. -/
def reflectedBands (K : Set ℝ) (t : ℝ) : Set ℝ := {y | 1-t-y ∈ K}

theorem reflectedBands_measurable {K : Set ℝ} (hK : MeasurableSet K) (t : ℝ) :
    MeasurableSet (reflectedBands K t) :=
  hK.preimage (measurable_const.sub measurable_id)

private theorem measure_interval_cover (I : Finset ι) (a b : ι → ℝ) {d : ℝ}
    (h : ∀ i ∈ I, b i-a i = d) :
    volume (⋃ i ∈ I, Ioc (a i) (b i)) ≤ (I.card : ℝ≥0∞)*ENNReal.ofReal d := by
  apply (measure_biUnion_finset_le _ _).trans_eq
  simp_rw [Real.volume_Ioc]
  rw [sum_congr rfl fun i hi => congrArg ENNReal.ofReal (h i hi), sum_const, nsmul_eq_mul]

/-- Each direction of the difference of reflected unions costs one endpoint per interval. -/
theorem reflectedBands_diff_volume (I : Finset ι) (l r : ι → ℝ) (t t' : ℝ) :
    volume (reflectedBands (realBands I l r) t \ reflectedBands (realBands I l r) t') ≤
      (I.card : ℝ≥0∞)*ENNReal.ofReal |t-t'| := by
  rcases le_total t t' with h | h
  · let a := fun i => 1-t'-l i
    let b := fun i => 1-t-l i
    apply (measure_mono (show _ ⊆ ⋃ i ∈ I, Ioc (a i) (b i) from ?_)).trans
      (measure_interval_cover I a b fun i hi => by dsimp [a, b]; rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring)
    intro y hy
    obtain ⟨i, hi, hl, hr⟩ := mem_realBands.mp hy.1
    simp only [mem_iUnion]
    refine ⟨i, hi, ?_, ?_⟩
    · by_contra! hh
      apply hy.2
      apply mem_realBands.mpr
      refine ⟨i, hi, ?_, ?_⟩
      · dsimp [a] at hh
        linarith
      · linarith
    · dsimp [b]
      linarith
  · let a := fun i => 1-t-r i
    let b := fun i => 1-t'-r i
    apply (measure_mono (show _ ⊆ ⋃ i ∈ I, Ioc (a i) (b i) from ?_)).trans
      (measure_interval_cover I a b fun i hi => by dsimp [a, b]; rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring)
    intro y hy
    obtain ⟨i, hi, hl, hr⟩ := mem_realBands.mp hy.1
    simp only [mem_iUnion]
    refine ⟨i, hi, ?_, ?_⟩
    · dsimp [a]
      linarith
    · by_contra! hh
      apply hy.2
      apply mem_realBands.mpr
      refine ⟨i, hi, ?_, ?_⟩
      · linarith
      · dsimp [b] at hh
        linarith

theorem reflectedBands_diff_real (I : Finset ι) (l r : ι → ℝ) (t t' : ℝ) :
    volume.real (reflectedBands (realBands I l r) t \ reflectedBands (realBands I l r) t') ≤
      (I.card : ℝ)*|t-t'| := by
  rw [measureReal_def]
  have hh := ENNReal.toReal_mono (by finiteness : (I.card : ℝ≥0∞)*ENNReal.ofReal |t-t'| ≠ ⊤)
    (reflectedBands_diff_volume I l r t t')
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (abs_nonneg _)]
    using hh

end
end Tri.Angle

end PartAngleTaylorWindows

section PartAngleTaylorEndpoints

namespace Tri.Angle

open Set MeasureTheory Finset

noncomputable section

variable {ι : Type*}

def bandFlag (K : Set ℝ) : ℝ → ℝ := K.indicator (fun _ => 1)

theorem bandFlag_nonneg (K : Set ℝ) (x : ℝ) : 0 ≤ bandFlag K x := by
  by_cases hx : x ∈ K <;> simp [bandFlag, hx]

theorem bandFlag_le_one (K : Set ℝ) (x : ℝ) : bandFlag K x ≤ 1 := by
  by_cases hx : x ∈ K <;> simp [bandFlag, hx]

theorem bandFlag_measurable {K : Set ℝ} (hK : MeasurableSet K) :
    Measurable (bandFlag K) := measurable_const.indicator hK

theorem integral_bandFlag {K : Set ℝ} (hK : MeasurableSet K) :
    (∫ x, |bandFlag K x|) = volume.real K := by
  simp_rw [abs_of_nonneg (bandFlag_nonneg K _)]
  exact integral_indicator_one hK

def RealUniqueHit (I : Finset ι) (l r : ι → ℝ) : Prop :=
  ∀ x i j, i ∈ I → j ∈ I → x ∈ Ico (l i) (r i) → x ∈ Ico (l j) (r j) → i=j

theorem realUniqueHit_of_ordered [LinearOrder ι]
    {I : Finset ι} {l r : ι → ℝ} (h : ∀ i ∈ I, ∀ j ∈ I, i < j → r i ≤ l j) :
    RealUniqueHit I l r := by
  intro x i j hi hj hxi hxj
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((hxi.2.trans_le ((h i hi j hj hij).trans hxj.1)).false)
  · exact hij
  · exact False.elim ((hxj.2.trans_le ((h j hj i hi hij).trans hxi.1)).false)

theorem volume_realBands_eq {I : Finset ι} {l r : ι → ℝ}
    (ho : ∀ i ∈ I, l i ≤ r i) (hd : RealUniqueHit I l r) :
    volume.real (realBands I l r) = ∑ i ∈ I, (r i-l i) := by
  have hdis : Set.PairwiseDisjoint (I : Set ι) (fun i => Ico (l i) (r i)) := by
    intro i hi j hj hij
    exact Set.disjoint_left.mpr fun x hxi hxj => hij (hd x i j hi hj hxi hxj)
  unfold realBands
  rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_Ico)
    (fun _ _ => by simp [Real.volume_Ico])]
  apply sum_congr rfl
  intro i hi
  rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr (ho i hi))]

theorem bandFlag_eq_sum {I : Finset ι} {l r : ι → ℝ} (hd : RealUniqueHit I l r) (x : ℝ) :
    bandFlag (realBands I l r) x = ∑ i ∈ I, bandFlag (Ico (l i) (r i)) x := by
  classical
  by_cases hx : x ∈ realBands I l r
  · obtain ⟨i, hi, hli, hri⟩ := mem_realBands.mp hx
    have hxi : x ∈ Ico (l i) (r i) := ⟨hli,hri⟩
    rw [sum_eq_single_of_mem i hi]
    · simp [bandFlag, hx, hxi]
    · intro j hj hji
      have hxj : x ∉ Ico (l j) (r j) := fun h => hji (hd x j i hj hi h hxi)
      simp [bandFlag, hxj]
  · rw [sum_eq_zero]
    · simp [bandFlag, hx]
    · intro i hi
      have hxi : x ∉ Ico (l i) (r i) :=
        fun h => hx (mem_realBands.mpr ⟨i, hi, h.1, h.2⟩)
      simp [bandFlag, hxi]

theorem bandFlag_Ico {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    bandFlag (Ico a b) x = bandFlag (Ici a) x - bandFlag (Ici b) x := by
  unfold bandFlag
  by_cases hax : a ≤ x <;> by_cases hbx : b ≤ x
  · simp [hax, hbx, not_lt_of_ge hbx]
  · simp [hax, hbx, lt_of_not_ge hbx]
  · exact False.elim (hax (hab.trans hbx))
  · simp [hax, hbx]

/-- The signed step whose integral records motion from a to b. -/
def endpointStep (a b x : ℝ) : ℝ := bandFlag (Ici a) x - bandFlag (Ici b) x

theorem endpointStep_of_le {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    endpointStep a b x = bandFlag (Ico a b) x :=
  (bandFlag_Ico hab x).symm

theorem endpointStep_swap (a b x : ℝ) : endpointStep a b x = -endpointStep b a x := by
  unfold endpointStep
  ring

def realEdges (I : Finset ι) : Finset (ι × Bool) := I.product Finset.univ

def realEndpoint (l r : ι → ℝ) (e : ι × Bool) : ℝ := if e.2 then r e.1 else l e.1

def motionSign (e : ι × Bool) : ℝ := if e.2 then 1 else -1

theorem motionSign_abs (e : ι × Bool) : |motionSign e| = 1 := by
  rcases e with ⟨i, b⟩
  cases b <;> norm_num [motionSign]

theorem realEndpoint_mem {I : Finset ι} {l r : ι → ℝ}
    (hl : ∀ i ∈ I, l i ∈ sourceBand) (hr : ∀ i ∈ I, r i ∈ sourceBand)
    {e : ι × Bool} (he : e ∈ realEdges I) :
    realEndpoint l r e ∈ sourceBand := by
  have hi : e.1 ∈ I := (Finset.mem_product.mp he).1
  unfold realEndpoint
  split_ifs
  · exact hr e.1 hi
  · exact hl e.1 hi

theorem bandFlag_difference {I : Finset ι} {l₀ r₀ l₁ r₁ : ι → ℝ}
    (ho₀ : ∀ i ∈ I, l₀ i ≤ r₀ i) (ho₁ : ∀ i ∈ I, l₁ i ≤ r₁ i)
    (hd₀ : RealUniqueHit I l₀ r₀) (hd₁ : RealUniqueHit I l₁ r₁) (x : ℝ) :
    bandFlag (realBands I l₁ r₁) x-bandFlag (realBands I l₀ r₀) x =
      ∑ e ∈ realEdges I, motionSign e *
        endpointStep (realEndpoint l₀ r₀ e) (realEndpoint l₁ r₁ e) x := by
  rw [bandFlag_eq_sum hd₁, bandFlag_eq_sum hd₀, ← sum_sub_distrib]
  let F := fun e : ι × Bool => motionSign e *
    endpointStep (realEndpoint l₀ r₀ e) (realEndpoint l₁ r₁ e) x
  calc
    _ = ∑ i ∈ I, ∑ t : Bool, F (i,t) := by
      apply sum_congr rfl
      intro i hi
      rw [bandFlag_Ico (ho₀ i hi), bandFlag_Ico (ho₁ i hi), Fintype.sum_bool]
      simp [F, realEndpoint, motionSign, endpointStep]
      ring
    _ = _ := (Finset.sum_product (s := I) (t := Finset.univ) (f := F)).symm

private theorem integral_endpoint_abs (a b : ℝ) :
    (∫ x, |endpointStep a b x|) = |b-a| := by
  rcases le_total a b with h | h
  · simp_rw [endpointStep_of_le h]
    rw [integral_bandFlag measurableSet_Ico, measureReal_def, Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
  · simp_rw [endpointStep_swap a b, abs_neg, endpointStep_of_le h]
    rw [integral_bandFlag measurableSet_Ico, measureReal_def, Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
    ring

private theorem integrable_flag_mul {P : ℝ → ℝ} {a b : ℝ} (h : IntegrableOn P (Ico a b)) :
    Integrable (fun x => bandFlag (Ico a b) x * P x) := by
  convert h.integrable_indicator measurableSet_Ico using 1
  funext x
  by_cases hx : x ∈ Ico a b <;> simp [bandFlag, hx]

private theorem integral_flag_mul (P : ℝ → ℝ) (a b : ℝ) :
    (∫ x, bandFlag (Ico a b) x * P x) = ∫ x in Ioc a b, P x := by
  rw [← setIntegral_congr_set (Ico_ae_eq_Ioc (μ := volume)),
    ← integral_indicator measurableSet_Ico]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ico a b <;> simp [bandFlag, hx]

private theorem integrable_step_mul {P : ℝ → ℝ} {a b : ℝ}
    (hP : IntervalIntegrable P volume a b) :
    Integrable (fun x => endpointStep a b x * P x) := by
  rcases le_total a b with h | h
  · simp_rw [endpointStep_of_le h]
    exact integrable_flag_mul (by
      rw [IntegrableOn, Measure.restrict_congr_set Ico_ae_eq_Ioc]
      exact hP.1)
  · simp_rw [endpointStep_swap a b, endpointStep_of_le h, neg_mul]
    apply Integrable.neg
    exact integrable_flag_mul (by
      rw [IntegrableOn, Measure.restrict_congr_set Ico_ae_eq_Ioc]
      exact hP.2)

private theorem integral_endpoint_mul (P : ℝ → ℝ) (a b : ℝ) :
    (∫ x, endpointStep a b x * P x) = ∫ x in a..b, P x := by
  rcases le_total a b with h | h
  · simp_rw [endpointStep_of_le h, integral_flag_mul, intervalIntegral.integral_of_le h]
  · simp_rw [endpointStep_swap a b, endpointStep_of_le h, neg_mul, integral_neg, integral_flag_mul,
      intervalIntegral.integral_of_ge h]

private theorem integrable_endpoint_abs (a b : ℝ) :
    Integrable (fun x => |endpointStep a b x|) := by
  have h := integrable_step_mul (P := fun _ => (1 : ℝ))
    (a := a) (b := b) intervalIntegrable_const
  simpa only [mul_one] using h.abs

theorem bandFlag_l1_difference {I : Finset ι} {l₀ r₀ l₁ r₁ : ι → ℝ}
    (ho₀ : ∀ i ∈ I, l₀ i ≤ r₀ i) (ho₁ : ∀ i ∈ I, l₁ i ≤ r₁ i)
    (hd₀ : RealUniqueHit I l₀ r₀) (hd₁ : RealUniqueHit I l₁ r₁)
    (hint : Integrable (fun x => bandFlag (realBands I l₁ r₁) x-bandFlag (realBands I l₀ r₀) x)) :
    (∫ x, |bandFlag (realBands I l₁ r₁) x-bandFlag (realBands I l₀ r₀) x|) ≤
      ∑ e ∈ realEdges I, |realEndpoint l₁ r₁ e-realEndpoint l₀ r₀ e| := by
  have hi (e : ι × Bool) : Integrable
      (fun x => |endpointStep (realEndpoint l₀ r₀ e) (realEndpoint l₁ r₁ e) x|) :=
    integrable_endpoint_abs _ _
  calc
    _ ≤ ∫ x, ∑ e ∈ realEdges I, |endpointStep (realEndpoint l₀ r₀ e) (realEndpoint l₁ r₁ e) x| := by
      refine integral_mono hint.abs (integrable_finsetSum _ fun e _ => hi e) ?_
      intro x
      dsimp only
      rw [bandFlag_difference ho₀ ho₁ hd₀ hd₁]
      apply (abs_sum_le_sum_abs _ _).trans_eq
      apply sum_congr rfl
      intro e _
      rw [abs_mul, motionSign_abs, one_mul]
    _ = _ := by
      rw [integral_finsetSum _ fun e _ => hi e]
      exact sum_congr rfl fun _ _ => integral_endpoint_abs _ _

theorem bandFlag_integral_difference {I : Finset ι} {l₀ r₀ l₁ r₁ : ι → ℝ}
    (ho₀ : ∀ i ∈ I, l₀ i ≤ r₀ i) (ho₁ : ∀ i ∈ I, l₁ i ≤ r₁ i)
    (hd₀ : RealUniqueHit I l₀ r₀) (hd₁ : RealUniqueHit I l₁ r₁) (P : ℝ → ℝ)
    (hP : ∀ e ∈ realEdges I, IntervalIntegrable P volume (realEndpoint l₀ r₀ e) (realEndpoint l₁ r₁ e)) :
    (∫ x, (bandFlag (realBands I l₁ r₁) x-bandFlag (realBands I l₀ r₀) x)*P x) =
      ∑ e ∈ realEdges I, motionSign e*(∫ x in realEndpoint l₀ r₀ e..realEndpoint l₁ r₁ e, P x) := by
  have he (x : ℝ) :
      (bandFlag (realBands I l₁ r₁) x-bandFlag (realBands I l₀ r₀) x)*P x =
      ∑ e ∈ realEdges I, motionSign e*(endpointStep (realEndpoint l₀ r₀ e) (realEndpoint l₁ r₁ e) x*P x) := by
    rw [bandFlag_difference ho₀ ho₁ hd₀ hd₁, sum_mul]
    simp only [mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum _ fun e he => (integrable_step_mul (hP e he)).const_mul (motionSign e)]
  apply sum_congr rfl
  intro e _
  rw [integral_const_mul, integral_endpoint_mul]

end
end Tri.Angle

end PartAngleTaylorEndpoints

section PartAngleTaylorMarginal

namespace Tri.Angle

open Set MeasureTheory
open scoped NNReal

noncomputable section

variable {ι : Type*}

/-- The first variation in one coordinate, before multiplying by 27/2. -/
def marginal (K : Set ℝ) (t : ℝ) : ℝ :=
  ∫ y in K ∩ reflectedBands K t, angleWeight t y (1-t-y)

private theorem weight_section_continuous (t : ℝ) :
    Continuous (fun y : ℝ => angleWeight t y (1-t-y)) := by
  unfold angleWeight moment
  fun_prop

private theorem weight_section_integrable (t : ℝ) {U : Set ℝ}
    (hU : U ⊆ sourceBand) :
    IntegrableOn (fun y : ℝ => angleWeight t y (1-t-y)) U :=
  ((weight_section_continuous t).continuousOn.integrableOn_Icc).mono_set hU

private theorem volume_sourceBand : volume.real sourceBand = 1/7 := by
  norm_num [sourceBand, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal]

private theorem weight_on_subset {K U : Set ℝ} {t : ℝ}
    (hK : K ⊆ sourceBand) (ht : t ∈ sourceBand)
    (hU : U ⊆ K ∩ reflectedBands K t) (hm : MeasurableSet U) :
    (∫ y in U, angleWeight t y (1-t-y)) ≤ (107/100 : ℝ)*volume.real U := by
  rw [mul_comm (107/100 : ℝ), ← smul_eq_mul, ← setIntegral_const]
  have hUS : U ⊆ sourceBand := hU.trans (inter_subset_left.trans hK)
  apply setIntegral_mono_on (weight_section_integrable t hUS)
    ((continuous_const.continuousOn.integrableOn_Icc :
      IntegrableOn (fun _ : ℝ => (107/100 : ℝ)) sourceBand).mono_set hUS) hm
  intro y hy
  exact angleWeight_le ht (hK (hU hy).1) (hK (hU hy).2) (by ring)

private theorem abs_weight_change_on_inter {K : Set ℝ} {t t' : ℝ}
    (hK : K ⊆ sourceBand) (ht : t ∈ sourceBand) (ht' : t' ∈ sourceBand)
    (hm : MeasurableSet (K ∩ reflectedBands K t ∩ (K ∩ reflectedBands K t'))) :
    |(∫ y in K ∩ reflectedBands K t ∩ (K ∩ reflectedBands K t'),
      angleWeight t y (1-t-y)) -
      (∫ y in K ∩ reflectedBands K t ∩ (K ∩ reflectedBands K t'),
      angleWeight t' y (1-t'-y))| ≤ (10/49 : ℝ)*|t-t'| := by
  let U := K ∩ reflectedBands K t ∩ (K ∩ reflectedBands K t')
  have hUS : U ⊆ sourceBand := inter_subset_left.trans (inter_subset_left.trans hK)
  have h1 := weight_section_integrable t hUS
  have h2 := weight_section_integrable t' hUS
  rw [← integral_sub h1 h2]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ y in U, (10/7 : ℝ)*|t-t'| := by
      apply setIntegral_mono_on (h1.sub h2).abs
        ((continuous_const.continuousOn.integrableOn_Icc :
          IntegrableOn (fun _ : ℝ => (10/7 : ℝ)*|t-t'|) sourceBand).mono_set hUS) hm
      intro y hy
      exact angleWeight_variation ht ht' (hK hy.1.2) (hK hy.2.2) (by ring) (by ring)
    _ = volume.real U*((10/7 : ℝ)*|t-t'|) := setIntegral_const _
    _ ≤ (1/7 : ℝ)*((10/7 : ℝ)*|t-t'|) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← volume_sourceBand]
      exact measureReal_mono hUS (by simp [sourceBand, Real.volume_Icc])
    _ = _ := by ring

theorem marginal_lipschitz_bound (I : Finset ι) (l r : ι → ℝ)
    (hK : realBands I l r ⊆ sourceBand) {t t' : ℝ}
    (ht : t ∈ sourceBand) (ht' : t' ∈ sourceBand) :
    |marginal (realBands I l r) t-marginal (realBands I l r) t'| ≤
      ((107/100 : ℝ)*(I.card : ℝ)+41/200)*|t-t'| := by
  let K := realBands I l r
  let B := K ∩ reflectedBands K t
  let C := K ∩ reflectedBands K t'
  let U := B ∩ C
  have hmB : MeasurableSet B := (realBands_measurable I l r).inter
    (reflectedBands_measurable (realBands_measurable I l r) t)
  have hmC : MeasurableSet C := (realBands_measurable I l r).inter
    (reflectedBands_measurable (realBands_measurable I l r) t')
  have hmU : MeasurableSet U := hmB.inter hmC
  have hBS : B ⊆ sourceBand := inter_subset_left.trans hK
  have hCS : C ⊆ sourceBand := inter_subset_left.trans hK
  have eqB := setIntegral_sdiff hmU (weight_section_integrable t hBS)
    (inter_subset_left : U ⊆ B)
  have eqC := setIntegral_sdiff hmU (weight_section_integrable t' hCS)
    (inter_subset_right : U ⊆ C)
  have hdiffB : B \ U ⊆ reflectedBands K t \ reflectedBands K t' := by
    intro y hy
    refine ⟨hy.1.2, fun hy' => hy.2 ⟨hy.1, hy.1.1, hy'⟩⟩
  have hdiffC : C \ U ⊆ reflectedBands K t' \ reflectedBands K t := by
    intro y hy
    refine ⟨hy.1.2, fun hy' => hy.2 ⟨⟨hy.1.1, hy'⟩, hy.1⟩⟩
  have hnB := setIntegral_nonneg (μ := volume) (hmB.diff hmU) (f := fun y =>
    angleWeight t y (1-t-y)) fun y _ => angleWeight_nonneg _ _ _
  have hnC := setIntegral_nonneg (μ := volume) (hmC.diff hmU) (f := fun y =>
    angleWeight t' y (1-t'-y)) fun y _ => angleWeight_nonneg _ _ _
  have hfB : volume (reflectedBands K t \ reflectedBands K t') ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (reflectedBands_diff_volume I l r t t')
  have hfC : volume (reflectedBands K t' \ reflectedBands K t) ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (reflectedBands_diff_volume I l r t' t)
  have hvolB := (measureReal_mono hdiffB hfB).trans (reflectedBands_diff_real I l r t t')
  have hvolC := (measureReal_mono hdiffC hfC).trans (reflectedBands_diff_real I l r t' t)
  rw [abs_sub_comm t' t] at hvolC
  have hb := (weight_on_subset hK ht (sdiff_subset : B \ U ⊆ B) (hmB.diff hmU)).trans
    (mul_le_mul_of_nonneg_left hvolB (by norm_num : (0 : ℝ) ≤ 107/100))
  have hc := (weight_on_subset hK ht' (sdiff_subset : C \ U ⊆ C) (hmC.diff hmU)).trans
    (mul_le_mul_of_nonneg_left hvolC (by norm_num : (0 : ℝ) ≤ 107/100))
  have huv := abs_weight_change_on_inter hK ht ht' hmU
  change |(∫ y in U, angleWeight t y (1-t-y)) -
    (∫ y in U, angleWeight t' y (1-t'-y))| ≤ _ at huv
  rw [abs_le] at huv ⊢
  change _ ≤ (∫ y in B, angleWeight t y (1-t-y)) -
    (∫ y in C, angleWeight t' y (1-t'-y)) ∧
    (∫ y in B, angleWeight t y (1-t-y)) -
    (∫ y in C, angleWeight t' y (1-t'-y)) ≤ _
  constructor
  · calc
      _ ≤ -((107/100 : ℝ)*(I.card : ℝ)*|t-t'|+(10/49 : ℝ)*|t-t'|) := by
        nlinarith [abs_nonneg (t-t')]
      _ ≤ _ := by linarith [eqB, eqC, huv.1]
  · calc
      _ ≤ (107/100 : ℝ)*(I.card : ℝ)*|t-t'|+(10/49 : ℝ)*|t-t'| := by
        linarith [eqB, eqC, huv.2]
      _ ≤ _ := by nlinarith [abs_nonneg (t-t')]

theorem marginal_continuousOn (I : Finset ι) (l r : ι → ℝ)
    (hK : realBands I l r ⊆ sourceBand) :
    ContinuousOn (marginal (realBands I l r)) sourceBand := by
  let L : ℝ≥0 := ⟨(107/100 : ℝ)*(I.card : ℝ)+41/200, by positivity⟩
  have hf : LipschitzOnWith L (marginal (realBands I l r)) sourceBand := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht t' ht'
    change |marginal (realBands I l r) t - marginal (realBands I l r) t'| ≤
      ((107/100 : ℝ)*(I.card : ℝ)+41/200)*|t-t'|
    exact marginal_lipschitz_bound I l r hK ht ht'
  exact hf.continuousOn

end
end Tri.Angle

end PartAngleTaylorMarginal

section PartAngleTaylorPrimitive

namespace Tri.Angle

open MeasureTheory Set Finset
open scoped ENNReal

/-- Integrating a Lipschitz slope along a displaced endpoint has quadratic error. -/
theorem endpoint_integral_error {P : ℝ → ℝ} {a b l u L : ℝ}
    (ha : a ∈ Set.Icc l u) (hb : b ∈ Set.Icc l u)
    (hP : ContinuousOn P (Set.Icc l u)) (_hL : 0 ≤ L)
    (hlip : ∀ x ∈ Set.Icc l u, ∀ y ∈ Set.Icc l u, |P x-P y| ≤ L*|x-y|) :
    |(∫ x in a..b, P x) - P a*(b-a)| ≤ L/2*(b-a)^2 := by
  have hsub : Set.uIcc a b ⊆ Set.Icc l u := by
    intro x hx
    exact ⟨(le_min ha.1 hb.1).trans hx.1, hx.2.trans (max_le ha.2 hb.2)⟩
  have hPc : IntervalIntegrable P volume a b := (hP.mono hsub).intervalIntegrable
  have hdiff : (∫ x in a..b, P x - P a) = (∫ x in a..b, P x) - P a*(b-a) := by
    rw [intervalIntegral.integral_sub hPc (intervalIntegrable_const :
      IntervalIntegrable (fun _ : ℝ => P a) volume a b), intervalIntegral.integral_const]
    simp only [smul_eq_mul, mul_comm (b-a)]
  rw [← hdiff, intervalIntegral.abs_integral_eq_abs_integral_uIoc]
  have hdom : ∫ x in Set.uIoc a b, |P x-P a| ≤ ∫ x in Set.uIoc a b, L*|x-a| := by
    apply setIntegral_mono_on
    · exact ((hP.mono hsub).sub continuousOn_const).abs.integrableOn_Icc.mono_set uIoc_subset_uIcc
    · exact ((continuous_id.sub continuous_const).abs.const_mul L).continuousOn.integrableOn_Icc.mono_set
        uIoc_subset_uIcc
    · exact measurableSet_uIoc
    · intro x hx
      exact hlip x (hsub (uIoc_subset_uIcc hx)) a ha
  apply (abs_integral_le_integral_abs.trans hdom).trans_eq
  rw [integral_const_mul]
  have h := integral_pow_abs_sub_uIoc (a := a) (b := b) (n := 1)
  norm_num at h
  rw [h]
  ring

/-- Summing the endpoint errors over a signed list preserves the quadratic bound. -/
theorem signed_endpoint_integral_error {ι : Type*} (I : Finset ι)
    (P : ℝ → ℝ) (a b ε : ι → ℝ) {l u L : ℝ}
    (ha : ∀ i ∈ I, a i ∈ Set.Icc l u) (hb : ∀ i ∈ I, b i ∈ Set.Icc l u)
    (hε : ∀ i ∈ I, |ε i| ≤ 1)
    (hP : ContinuousOn P (Set.Icc l u)) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Set.Icc l u, ∀ y ∈ Set.Icc l u, |P x-P y| ≤ L*|x-y|) :
    |(∑ i ∈ I, ε i*(∫ x in a i..b i, P x)) -
      (∑ i ∈ I, ε i*P (a i)*(b i-a i))| ≤ L/2*(∑ i ∈ I, (b i-a i)^2) := by
  rw [← sum_sub_distrib]
  simp only [mul_assoc, ← mul_sub]
  calc
    _ ≤ ∑ i ∈ I, |ε i*((∫ x in a i..b i, P x) - P (a i)*(b i-a i))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, (L/2)*(b i-a i)^2 := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hε i hi) (abs_nonneg _)).trans (by
        rw [one_mul]
        exact endpoint_integral_error (ha i hi) (hb i hi) hP hL hlip)
    _ = _ := (mul_sum _ _ _).symm

end Tri.Angle

end PartAngleTaylorPrimitive

section PartAngleTaylorTrilinear

namespace Tri.Angle

open MeasureTheory Set

noncomputable section

structure BandFn (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  zero_outside : ∀ x ∉ sourceBand, f x = 0
  abs_le_one : ∀ x, |f x| ≤ 1

theorem BandFn.integrable {f : ℝ → ℝ} (hf : BandFn f) : Integrable f := by
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) sourceBand :=
    continuous_const.continuousOn.integrableOn_Icc
  have hmeas : MeasurableSet sourceBand := measurableSet_Icc
  apply (hc.integrable_indicator hmeas).mono' hf.measurable.aestronglyMeasurable
  filter_upwards with x
  by_cases hx : x ∈ sourceBand
  · simpa only [Real.norm_eq_abs, indicator_of_mem hx] using hf.abs_le_one x
  · simp [hf.zero_outside x hx, indicator_of_notMem hx]

def jointWeight (f g h : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  f p.1*g p.2*h (1-p.1-p.2)*angleWeight p.1 p.2 (1-p.1-p.2)

def angularForm (f g h : ℝ → ℝ) : ℝ :=
  ∫ p, jointWeight f g h p ∂(volume.prod volume)

private theorem jointWeight_abs_le {f g h : ℝ → ℝ}
    (hf : BandFn f) (hg : BandFn g) (hh : BandFn h) (p : ℝ × ℝ) :
    |jointWeight f g h p| ≤ (107/100 : ℝ)*(|f p.1| * |g p.2|) := by
  by_cases h₁ : p.1 ∈ sourceBand
  · by_cases h₂ : p.2 ∈ sourceBand
    · by_cases h₃ : 1-p.1-p.2 ∈ sourceBand
      · have hw := angleWeight_le h₁ h₂ h₃ (by ring)
        have hpos := angleWeight_nonneg p.1 p.2 (1-p.1-p.2)
        unfold jointWeight
        simp only [abs_mul, abs_of_nonneg hpos]
        calc
          _ ≤ (|f p.1| * |g p.2| *1)*(107/100 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hh.abs_le_one _) (by positivity)) hw
              hpos (by positivity)
          _ = _ := by ring
      simp [jointWeight, hh.zero_outside _ h₃, abs_nonneg, mul_nonneg]
    simp [jointWeight, hg.zero_outside _ h₂]
  simp [jointWeight, hf.zero_outside _ h₁]

theorem integrable_jointWeight {f g h : ℝ → ℝ}
    (hf : BandFn f) (hg : BandFn g) (hh : BandFn h) :
    Integrable (jointWeight f g h) (volume.prod volume) := by
  apply ((hf.integrable.abs.mul_prod hg.integrable.abs).const_mul (107/100 : ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold jointWeight angleWeight moment
    have hm₁ := hf.measurable
    have hm₂ := hg.measurable
    have hm₃ := hh.measurable
    fun_prop
  · filter_upwards with p
    simpa only [Real.norm_eq_abs] using jointWeight_abs_le hf hg hh p

theorem angularForm_abs_le {f g h : ℝ → ℝ} (hf : BandFn f) (hg : BandFn g) (hh : BandFn h) :
    |angularForm f g h| ≤ (107/100 : ℝ)*(∫ x, |f x|)*(∫ x, |g x|) := by
  unfold angularForm
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ p : ℝ × ℝ, (107/100 : ℝ)*(|f p.1| * |g p.2|) ∂(volume.prod volume) :=
      integral_mono (integrable_jointWeight hf hg hh).abs
        ((hf.integrable.abs.mul_prod hg.integrable.abs).const_mul _) (jointWeight_abs_le hf hg hh)
    _ = _ := by rw [integral_const_mul, integral_prod_mul (fun x => |f x|) (fun x => |g x|)]; ring

theorem angularForm_swap₁₂ (f g h : ℝ → ℝ) :
    angularForm f g h = angularForm g f h := by
  unfold angularForm
  rw [← integral_prod_swap (jointWeight g f h)]
  apply integral_congr_ae
  filter_upwards with p
  dsimp only [jointWeight, Prod.fst_swap, Prod.snd_swap]
  rw [show 1-p.2-p.1 = 1-p.1-p.2 by ring, angleWeight_first_second p.2 p.1]
  ring

theorem angularForm_swap₂₃ {f g h : ℝ → ℝ} (hf : BandFn f) (hg : BandFn g) (hh : BandFn h) :
    angularForm f g h = angularForm f h g := by
  unfold angularForm
  rw [integral_prod _ (integrable_jointWeight hf hg hh),
    integral_prod _ (integrable_jointWeight hf hh hg)]
  apply integral_congr_ae
  filter_upwards with a
  let F : ℝ → ℝ := fun b => jointWeight f h g (a,b)
  have hmp := (volume : Measure ℝ).measurePreserving_sub_left (1-a)
  have he := (MeasurableEquiv.subLeft (1-a : ℝ)).measurableEmbedding
  refine Eq.trans ?_ (hmp.integral_comp he F)
  apply integral_congr_ae
  filter_upwards with b
  dsimp [F, jointWeight]
  rw [show 1-a-(1-a-b) = b by ring]
  rw [show angleWeight a b (1-a-b) = angleWeight a (1-a-b) b from by
    unfold angleWeight moment
    ring]
  ring

private theorem integral_add_three (F G H : ℝ × ℝ → ℝ)
    (hf : Integrable F (volume.prod volume)) (hg : Integrable G (volume.prod volume))
    (hh : Integrable H (volume.prod volume)) :
    (∫ p, F p+G p+H p ∂(volume.prod volume)) =
      (∫ p, F p ∂(volume.prod volume))+(∫ p, G p ∂(volume.prod volume))+
        ∫ p, H p ∂(volume.prod volume) := by
  rw [integral_add (show Integrable (fun p => F p+G p) (volume.prod volume) from hf.add hg) hh,
    integral_add hf hg]

theorem angularForm_telescope {f g d : ℝ → ℝ} (hf : BandFn f) (hg : BandFn g)
    (hd : BandFn d) (he : ∀ x, d x = f x-g x) :
    angularForm f f f-angularForm g g g =
      angularForm d f f+angularForm g d f+angularForm g g d := by
  unfold angularForm
  rw [← integral_sub (integrable_jointWeight hf hf hf) (integrable_jointWeight hg hg hg),
    ← integral_add_three _ _ _ (integrable_jointWeight hd hf hf) (integrable_jointWeight hg hd hf)
      (integrable_jointWeight hg hg hd)]
  apply integral_congr_ae
  filter_upwards with p
  dsimp [jointWeight]
  simp_rw [he]
  ring

theorem angularForm_quadratic {f g d : ℝ → ℝ} (hf : BandFn f) (hg : BandFn g)
    (hd : BandFn d) (he : ∀ x, d x = f x-g x) :
    angularForm f f f-angularForm g g g-3*angularForm d g g =
      angularForm d d f+2*angularForm d d g := by
  have h : angularForm f f f-angularForm g g g-
      (angularForm d g g+angularForm g d g+angularForm g g d) =
      angularForm d d f+angularForm d g d+angularForm g d d := by
    unfold angularForm
    have h₁ : Integrable (fun p => jointWeight f f f p-jointWeight g g g p)
        (volume.prod volume) := (integrable_jointWeight hf hf hf).sub (integrable_jointWeight hg hg hg)
    have h₂ : Integrable (fun p => jointWeight d g g p+jointWeight g d g p+jointWeight g g d p)
        (volume.prod volume) :=
      ((integrable_jointWeight hd hg hg).add (integrable_jointWeight hg hd hg)).add
        (integrable_jointWeight hg hg hd)
    rw [← integral_sub (integrable_jointWeight hf hf hf) (integrable_jointWeight hg hg hg),
      ← integral_add_three _ _ _ (integrable_jointWeight hd hg hg) (integrable_jointWeight hg hd hg)
        (integrable_jointWeight hg hg hd),
      ← integral_sub h₁ h₂,
      ← integral_add_three _ _ _ (integrable_jointWeight hd hd hf) (integrable_jointWeight hd hg hd)
        (integrable_jointWeight hg hd hd)]
    apply integral_congr_ae
    filter_upwards with p
    dsimp [jointWeight]
    simp_rw [he]
    ring
  rw [angularForm_swap₂₃ hg hg hd, angularForm_swap₁₂ g d g,
    angularForm_swap₁₂ g d d, angularForm_swap₂₃ hd hg hd] at h
  linarith only [h]

end
end Tri.Angle

end PartAngleTaylorTrilinear

section PartAngleTaylor

namespace Tri.Angle

open Set MeasureTheory Finset

noncomputable section

variable {ι Ω : Type*}

structure AdmissibleBands (I : Finset ι) (l r : ι → ℝ) : Prop where
  left_mem : ∀ i ∈ I, l i ∈ sourceBand
  right_mem : ∀ i ∈ I, r i ∈ sourceBand
  ordered : ∀ i ∈ I, l i ≤ r i
  unique_hit : RealUniqueHit I l r

theorem AdmissibleBands.subset {I : Finset ι} {l r : ι → ℝ} (h : AdmissibleBands I l r) :
    realBands I l r ⊆ sourceBand := realBands_subset_sourceBand h.left_mem h.right_mem

theorem bandFlag_bandFn {K : Set ℝ} (hm : MeasurableSet K) (hK : K ⊆ sourceBand) :
    BandFn (bandFlag K) where
  measurable := bandFlag_measurable hm
  zero_outside := fun x hx => indicator_of_notMem (fun hk => hx (hK hk)) _
  abs_le_one := fun x => by
    rw [abs_of_nonneg (bandFlag_nonneg K x)]
    exact bandFlag_le_one K x

theorem bandFlag_sub_bandFn {K J : Set ℝ} (hm : MeasurableSet K) (hm' : MeasurableSet J)
    (hK : K ⊆ sourceBand) (hJ : J ⊆ sourceBand) :
    BandFn (fun x => bandFlag K x-bandFlag J x) where
  measurable := (bandFlag_measurable hm).sub (bandFlag_measurable hm')
  zero_outside := fun x hx => by
    rw [(bandFlag_bandFn hm hK).zero_outside x hx, (bandFlag_bandFn hm' hJ).zero_outside x hx, sub_zero]
  abs_le_one := fun x => by
    rw [abs_le]
    constructor
    · linarith only [bandFlag_nonneg K x, bandFlag_le_one J x]
    · linarith only [bandFlag_nonneg J x, bandFlag_le_one K x]

theorem angularForm_marginal {K : Set ℝ} {f : ℝ → ℝ} (hf : BandFn f)
    (hm : MeasurableSet K) (hK : K ⊆ sourceBand) :
    angularForm f (bandFlag K) (bandFlag K) = ∫ x, f x*marginal K x := by
  have hg := bandFlag_bandFn hm hK
  unfold angularForm
  rw [integral_prod _ (integrable_jointWeight hf hg hg)]
  apply integral_congr_ae
  filter_upwards with x
  unfold marginal
  rw [← integral_const_mul, ← integral_indicator (hm.inter (reflectedBands_measurable hm x))]
  apply integral_congr_ae
  filter_upwards with y
  change jointWeight f (bandFlag K) (bandFlag K) (x,y) =
    (K ∩ reflectedBands K x).indicator (fun y => f x*angleWeight x y (1-x-y)) y
  by_cases hy : y ∈ K <;> by_cases hz : 1-x-y ∈ K <;>
    simp [jointWeight, reflectedBands, bandFlag, hy, hz]

/-- Angular mass, including the factor accounting for the six orderings. -/
def bandAngle (K : Set ℝ) : ℝ := (27/6)*angularForm (bandFlag K) (bandFlag K) (bandFlag K)

theorem bandAngle_nonneg (K : Set ℝ) : 0 ≤ bandAngle K := by
  unfold bandAngle angularForm jointWeight
  apply mul_nonneg (by norm_num)
  apply integral_nonneg
  intro p
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (bandFlag_nonneg K _) (bandFlag_nonneg K _)) (bandFlag_nonneg K _))
    (angleWeight_nonneg _ _ _)

def angleSlope (I : Finset ι) (l r : ι → ℝ) (e : ι × Bool) : ℝ :=
  (27/2)*motionSign e*marginal (realBands I l r) (realEndpoint l r e)

def endpointJump (l₀ r₀ l₁ r₁ : ι → ℝ) (e : ι × Bool) : ℝ :=
  realEndpoint l₁ r₁ e-realEndpoint l₀ r₀ e

theorem angular_endpoint_bounds {I : Finset ι} {l₀ r₀ l₁ r₁ : ι → ℝ}
    (h₀ : AdmissibleBands I l₀ r₀) (h₁ : AdmissibleBands I l₁ r₁)
    {len : ℝ} (hLen : 0 ≤ len)
    (hLen₀ : volume.real (realBands I l₀ r₀) ≤ len)
    (hLen₁ : volume.real (realBands I l₁ r₁) ≤ len) :
    let A := bandAngle (realBands I l₁ r₁)
    let B := bandAngle (realBands I l₀ r₀)
    let S := realEdges I
    let d := endpointJump l₀ r₀ l₁ r₁
    (A-B-(∑ e ∈ S, angleSlope I l₀ r₀ e*d e) ≤
      (27/2)*((107/100)*(∑ e ∈ S, |d e|)^2 +
         (((107/100 : ℝ)*(I.card : ℝ)+41/200)/2)*(∑ e ∈ S, (d e)^2))) ∧
    (|A-B| ≤ (27/2)*(107/100)*len*(∑ e ∈ S, |d e|)) := by
  dsimp only
  let K := realBands I l₀ r₀
  let J := realBands I l₁ r₁
  let g := bandFlag K
  let f := bandFlag J
  let d := fun x => f x-g x
  let S := realEdges I
  let E := endpointJump l₀ r₀ l₁ r₁
  let D := ∑ e ∈ S, |E e|
  let L := (107/100 : ℝ)*(I.card : ℝ)+41/200
  let P := marginal K
  let n := ∫ x, |d x|
  have hmK := realBands_measurable I l₀ r₀
  have hmJ := realBands_measurable I l₁ r₁
  have hg : BandFn g := bandFlag_bandFn hmK h₀.subset
  have hf : BandFn f := bandFlag_bandFn hmJ h₁.subset
  have hd : BandFn d := bandFlag_sub_bandFn hmJ hmK h₁.subset h₀.subset
  have hn : 0 ≤ n := integral_nonneg fun _ => abs_nonneg _
  have hnD : n ≤ D := bandFlag_l1_difference h₀.ordered h₁.ordered h₀.unique_hit h₁.unique_hit hd.integrable
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have he₀ (e : ι × Bool) (he : e ∈ S) : realEndpoint l₀ r₀ e ∈ sourceBand :=
    realEndpoint_mem h₀.left_mem h₀.right_mem he
  have he₁ (e : ι × Bool) (he : e ∈ S) : realEndpoint l₁ r₁ e ∈ sourceBand :=
    realEndpoint_mem h₁.left_mem h₁.right_mem he
  have hpc : ContinuousOn P sourceBand := marginal_continuousOn I l₀ r₀ h₀.subset
  have hpint (e : ι × Bool) (he : e ∈ S) :
      IntervalIntegrable P volume (realEndpoint l₀ r₀ e) (realEndpoint l₁ r₁ e) := by
    apply ContinuousOn.intervalIntegrable
    apply hpc.mono
    intro x hx
    exact ⟨(le_min (he₀ e he).1 (he₁ e he).1).trans hx.1,
      hx.2.trans (max_le (he₀ e he).2 (he₁ e he).2)⟩
  constructor
  · have hlinear := signed_endpoint_integral_error S P (realEndpoint l₀ r₀) (realEndpoint l₁ r₁)
      motionSign he₀ he₁ (fun e _ => (motionSign_abs e).le) hpc hL
      (fun _ ht _ ht' => marginal_lipschitz_bound I l₀ r₀ h₀.subset ht ht')
    rw [← bandFlag_integral_difference h₀.ordered h₁.ordered h₀.unique_hit h₁.unique_hit P hpint]
      at hlinear
    change |(∫ x, d x*P x) - (∑ e ∈ S, motionSign e*P (realEndpoint l₀ r₀ e)*E e)| ≤
      L/2*(∑ e ∈ S, (E e)^2) at hlinear
    rw [← angularForm_marginal hd hmK h₀.subset] at hlinear
    have hTaylor := angularForm_quadratic hf hg hd (fun _ => rfl)
    have hb₁ := (le_abs_self _).trans (angularForm_abs_le hd hd hf)
    have hb₂ := (le_abs_self _).trans (angularForm_abs_le hd hd hg)
    have hh : angularForm f f f-angularForm g g g-3*angularForm d g g ≤
        3*(107/100 : ℝ)*D^2 := by
      rw [hTaylor]
      have hh := pow_le_pow_left₀ hn hnD 2
      change _ ≤ (107/100 : ℝ)*n*n at hb₁ hb₂
      nlinarith only [hb₁, hb₂, hh]
    have hlinear' := (le_abs_self _).trans hlinear
    have hcoeff : (∑ e ∈ S, angleSlope I l₀ r₀ e*E e) =
        (27/2)*(∑ e ∈ S, motionSign e*P (realEndpoint l₀ r₀ e)*E e) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      unfold angleSlope
      change _ = 27/2*(motionSign e*P (realEndpoint l₀ r₀ e)*E e)
      ring
    change 27/6*angularForm f f f-27/6*angularForm g g g-
      (∑ e ∈ S, angleSlope I l₀ r₀ e*E e) ≤
        (27/2)*((107/100)*D^2+(L/2)*(∑ e ∈ S, (E e)^2))
    rw [hcoeff]
    linarith only [hh, hlinear']
  · have hT := angularForm_telescope hf hg hd (fun _ => rfl)
    rw [angularForm_swap₁₂ g d f, angularForm_swap₂₃ hg hg hd, angularForm_swap₁₂ g d g] at hT
    have hF : (∫ x, |f x|) ≤ len := (integral_bandFlag hmJ).trans_le hLen₁
    have hG : (∫ x, |g x|) ≤ len := (integral_bandFlag hmK).trans_le hLen₀
    have hB (q r : ℝ → ℝ) (hq : BandFn q) (hr : BandFn r) (hlen : (∫ x, |q x|) ≤ len) :
        |angularForm d q r| ≤ (107/100 : ℝ)*len*D := by
      refine (angularForm_abs_le hd hq hr).trans ?_
      calc
        _ ≤ (107/100 : ℝ)*n*len := mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = (107/100 : ℝ)*len*n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hnD (by positivity)
    have h1 := hB f f hf hf hF
    have h2 := hB g f hg hf hG
    have h3 := hB g g hg hg hG
    change |(27/6 : ℝ)*angularForm f f f-(27/6 : ℝ)*angularForm g g g| ≤
      (27/2)*(107/100)*len*D
    rw [← mul_sub, hT, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27/6)]
    have hsum := (abs_add_le (angularForm d f f+angularForm d g f) (angularForm d g g)).trans
      (add_le_add (abs_add_le (angularForm d f f) (angularForm d g f)) (le_refl _))
    apply (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 27/6)).trans
    linarith only [h1, h2, h3]

theorem angle_weighted_endpoint_bounds (s : Finset Ω) (I : Finset ι)
    (p : Ω → ℝ) (l₀ r₀ : ι → ℝ) (l r : Ω → ι → ℝ) (σ : ι × Bool → ℝ)
    (len : ℝ) (hLen : 0 ≤ len)
    (h₀ : AdmissibleBands I l₀ r₀) (h : ∀ ω ∈ s, AdmissibleBands I (l ω) (r ω))
    (hLen₀ : volume.real (realBands I l₀ r₀) ≤ len)
    (hLen₁ : ∀ ω ∈ s, volume.real (realBands I (l ω) (r ω)) ≤ len)
    (hp : ∀ ω ∈ s, 0 ≤ p ω) (hmass : ∑ ω ∈ s, p ω = 1)
    (hσ : ∀ e ∈ realEdges I, 0 ≤ σ e)
    (hmean : ∀ e ∈ realEdges I, ∑ ω ∈ s, p ω*endpointJump l₀ r₀ (l ω) (r ω) e = 0)
    (hvar : ∀ e ∈ realEdges I, (∑ ω ∈ s, p ω*(endpointJump l₀ r₀ (l ω) (r ω) e)^2) ≤ (σ e)^2) :
    let A := fun ω => bandAngle (realBands I (l ω) (r ω))
    let B := bandAngle (realBands I l₀ r₀)
    let S := realEdges I
    (∑ ω ∈ s, p ω * A ω) ≤ B+(27/2)*((107/100)*(∑ e ∈ S, σ e)^2+
      (((107/100 : ℝ)*(I.card : ℝ)+41/200)/2)*(∑ e ∈ S, (σ e)^2)) ∧
    Real.sqrt (∑ ω ∈ s, p ω*(A ω-B)^2) ≤ (27/2)*(107/100)*len*(∑ e ∈ S, σ e) := by
  apply angle_average_of_endpoint_bounds s (realEdges I) p
    (fun ω => endpointJump l₀ r₀ (l ω) (r ω)) σ (angleSlope I l₀ r₀)
    (fun ω => bandAngle (realBands I (l ω) (r ω)))
    (bandAngle (realBands I l₀ r₀)) (107/100) ((107/100 : ℝ)*(I.card : ℝ)+41/200)
    len (by positivity) (by positivity) hLen hp hmass hσ hmean hvar
  · intro ω hω
    exact (angular_endpoint_bounds h₀ (h ω hω) hLen hLen₀ (hLen₁ ω hω)).1
  · intro ω hω
    exact (angular_endpoint_bounds h₀ (h ω hω) hLen hLen₀ (hLen₁ ω hω)).2

end
end Tri.Angle

end PartAngleTaylor
