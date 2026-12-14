import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.WindowFailures
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceCover
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceEngine
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.AxisMoments
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.SieveLayer

section PartPriceStage

open MeasureTheory Set Finset TripleSwitch
open scoped ENNReal Classical

namespace Tri.Price
open LayerPolicy LayerBox Angle

noncomputable section

def stageLo : ℕ → ℝ
  | 0 => 1/6
  | 1 => 1/5
  | 2 => 1/6
  | _ => 1/14

def vDensity (j : ℕ) (v : ℝ) : ℝ := if j = 2 then 2*v else 1

def stageLevel (j : ℕ) : Point → ℝ := if j = 0 then safety else level

def stageW (j : ℕ) (r : Point) : ℝ :=
  let A := level r-r.p-third r
  if j = 1 then edge r.v (A/4) (third r)
  else if j = 2 then edge r.v (A/5) (min (third r) (A/4))
  else 0

def stageLate (j : ℕ) : Bool := j == 1 || j == 2

/-- The closed event for one angular sample, before choosing any table row. -/
def stageEvent (j : ℕ) (r : Point) (d a b c : ℝ) : Prop :=
  let x := r.p/2+d
  let y := r.p/2-d
  let z := third r
  0 ≤ d ∧ x ≤ 5/24 ∧ z ≤ y ∧ a ∈ sourceBand ∧ b ∈ sourceBand ∧ c ∈ sourceBand ∧
    rectThird x y z a b c < stageLevel j r ∧
    (stageLate j = true → rectFourth x y z (stageW j r) a b c < stageLevel j r)

def eventFlag (n j : ℕ) (r : Point) (d : ℝ) (i : PrimeTriple) : ℝ :=
  if stageEvent j r d (nodeExponent n i.1) (nodeExponent n i.2.1) (nodeExponent n i.2.2)
  then 1 else 0

def inner (n j : ℕ) (r : Point) : ℝ :=
  ∫ d in Set.Icc (0:ℝ) (5/24), stripKernel r.p d * gridMass n (eventFlag n j r d)

def uniformError (n : ℕ) : ℝ :=
  10000*meshError n 7 (1/(n:ℝ))

def paid (n j : ℕ) (r : Point) : ℝ := max 0 (inner n j r - uniformError n)

def stageDensity (n j : ℕ) (r : Point) : ℝ≥0∞ :=
  ENNReal.ofReal (uWeight j r.u * vDensity j r.v / (level r-r.p)^2 * paid n j r)

def stageTotal (n j : ℕ) : ℝ≥0∞ :=
  ∫⁻ x in priceDomain, ∫⁻ u in Set.Icc (stageLo j) (1/3),
    ∫⁻ ξ in Set.Icc (0:ℝ) 1, stageDensity n j ⟨x.1,x.2,u,ξ⟩

def tailDensity (k p u d : ℝ) : ℝ≥0∞ :=
  if p/2+d ≤ 5/24 ∧ u*(5/8-k-p) ≤ p/2-d then
    ENNReal.ofReal (marginalU u / (5/8-k-p)^2 * stripKernel p d)
  else 0

def smallTail (cut : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in priceDomain, ∫⁻ u in Set.Icc cut (1/14),
    ∫⁻ d in Set.Icc (0:ℝ) (5/24), tailDensity x.1 x.2 u d

theorem paid_nonneg (n j : ℕ) (r : Point) : 0 ≤ paid n j r := le_max_left _ _

theorem uniformError_nonneg (n : ℕ) : 0 ≤ uniformError n := by
  unfold uniformError meshError
  positivity

theorem uniformError_tendsto : Filter.Tendsto uniformError Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun i : ℕ => (1:ℝ)/i) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  unfold uniformError meshError
  simpa only [mul_zero, add_zero] using
    ((h.add h).const_mul (5000*(2*((7:ℕ):ℝ))^3)).const_mul 10000

end
end Tri.Price

end PartPriceStage

section PartSieveLayerMeasurable

namespace Tri.LayerPolicy
open Set

variable {Ω : Type*} [MeasurableSpace Ω]
  {L x y z w a b c : Ω → ℝ}

private theorem r_set (hL : Measurable L) (hx : Measurable x) :
    MeasurableSet {i | LayerR (L i) (x i)} := by
  simp only [LayerR,ofPred_and]
  exact (measurableSet_le (by fun_prop) hx).inter (measurableSet_le hx (by fun_prop))

private theorem q_set (hL : Measurable L) (hx : Measurable x) (ha : Measurable a) :
    MeasurableSet {i | LayerQ (L i) (x i) (a i)} := by
  simp only [LayerQ,ofPred_and]
  exact (measurableSet_le hx ha).inter (measurableSet_le ha (by fun_prop))

private theorem x_set (hL : Measurable L) (hx : Measurable x)
    (hy : Measurable y) (hz : Measurable z) :
    MeasurableSet {i | LayerX (L i) (x i) (y i) (z i)} := by
  simp only [LayerX,ofPred_or]
  exact (r_set hL hx).union ((r_set hL (hx.add hy)).union ((r_set hL (hx.add hz)).union
    ((r_set hL (hy.add hz)).union (r_set hL ((hx.add hy).add hz)))))

private theorem t_set (hL : Measurable L) (hx : Measurable x)
    (hz : Measurable z) (ha : Measurable a) :
    MeasurableSet {i | LayerT (L i) (x i) (z i) (a i)} := by
  simp only [LayerT,ofPred_or,ofPred_and]
  exact ((measurableSet_le (by fun_prop) ha).inter
    (measurableSet_le ha (by fun_prop))).union
      (((measurableSet_le (by fun_prop) ha).inter
        (measurableSet_le ha (by fun_prop))).union
      (((measurableSet_le (by fun_prop) (ha.add hz)).inter
        (measurableSet_le (ha.add hz) (by fun_prop))).union
      ((q_set hL hx ha).union (q_set hL (hx.add hz) ha))))

theorem layerRect_measurableSet (hL : Measurable L)
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z)
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    MeasurableSet {i | LayerRect (L i) (x i) (y i) (z i) (a i) (b i) (c i)} := by
  have h := ((x_set hL hx hy hz).compl.inter
    ((t_set hL (hx.add hy) hz ha).compl.inter
      ((t_set hL (hx.add hy) hz hb).compl.inter (t_set hL (hx.add hy) hz hc).compl))).compl
  convert h using 1
  ext i
  simp only [mem_compl_iff,mem_inter_iff,mem_ofPred_eq,Pi.add_apply,← LayerRect.fail_iff,not_not]

private theorem r4_set (hL : Measurable L) (hx : Measurable x) (ha : Measurable a) :
    MeasurableSet {i | FourthR (L i) (x i) (a i)} := by
  simp only [FourthR,ofPred_and]
  exact (measurableSet_le (by fun_prop) ha).inter (measurableSet_le ha (by fun_prop))

private theorem x4_set (hL : Measurable L) (hx : Measurable x)
    (hy : Measurable y) (hz : Measurable z) (hw : Measurable w) :
    MeasurableSet {i | FourthX (L i) (x i) (y i) (z i) (w i)} := by
  have hp := ((hx.add hy).add hz).add hw
  simp only [FourthX,ofPred_or]
  exact (r4_set hL hp (hx.add hw)).union ((r4_set hL hp (hy.add hw)).union
    ((r4_set hL hp (hz.add hw)).union ((r4_set hL hp ((hx.add hy).add hw)).union
    ((r4_set hL hp ((hx.add hz).add hw)).union
    ((r4_set hL hp ((hy.add hz).add hw)).union (r4_set hL hp hp))))))

private theorem t4_set (hL : Measurable L) (hx : Measurable x)
    (hz : Measurable z) (hw : Measurable w) (ha : Measurable a) :
    MeasurableSet {i | FourthT (L i) (x i) (z i) (w i) (a i)} := by
  simp only [FourthT,ofPred_or,ofPred_and]
  exact ((measurableSet_le (by fun_prop) (ha.add hw)).inter
    (measurableSet_le (ha.add hw) (by fun_prop))).union
      (((measurableSet_le (by fun_prop) (ha.add (hz.add hw))).inter
        (measurableSet_le (ha.add (hz.add hw)) (by fun_prop))).union
      ((q_set hL (hx.add hw) ha).union (q_set hL ((hx.add hz).add hw) ha)))

theorem fourthTest_measurableSet (hL : Measurable L)
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) (hw : Measurable w)
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    MeasurableSet {i | FourthTest (L i) (x i) (y i) (z i) (w i) (a i) (b i) (c i)} := by
  have h := ((x4_set hL hx hy hz hw).compl.inter
    ((t4_set hL (hx.add hy) hz hw ha).compl.inter
      ((t4_set hL (hx.add hy) hz hw hb).compl.inter (t4_set hL (hx.add hy) hz hw hc).compl))).compl
  convert h using 1
  ext i
  simp only [mem_compl_iff,mem_inter_iff,mem_ofPred_eq,Pi.add_apply,← FourthTest.fail_iff,not_not]

theorem rectThird_measurable (hx : Measurable x) (hy : Measurable y) (hz : Measurable z)
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable (fun i => rectThird (x i) (y i) (z i) (a i) (b i) (c i)) := by
  apply measurable_of_Iio
  intro l
  rcases le_or_gt l (4/7) with hl|hl
  · convert (MeasurableSet.empty : MeasurableSet (∅ : Set Ω)) using 1
    ext i
    exact iff_of_false (not_lt_of_ge (hl.trans (rectThird_spec _ _ _ _ _ _).1.1)) (notMem_empty _)
  rcases le_or_gt l (5/8) with hu|hu
  · have hm := layerRect_measurableSet (measurable_const (a := l)) hx hy hz ha hb hc
    convert hm.compl using 1
    ext i
    simp only [mem_preimage,mem_Iio,mem_compl_iff,mem_ofPred_eq,
      ← rectThird_level_iff hl hu,not_le]
  · convert (MeasurableSet.univ : MeasurableSet (univ : Set Ω)) using 1
    ext i
    exact iff_of_true ((rectThird_spec _ _ _ _ _ _).1.2.trans_lt hu) (mem_univ _)

theorem rectFourth_measurable (hx : Measurable x) (hy : Measurable y) (hz : Measurable z)
    (hw : Measurable w) (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable (fun i => rectFourth (x i) (y i) (z i) (w i) (a i) (b i) (c i)) := by
  apply measurable_of_Iio
  intro l
  rcases le_or_gt l (5/8) with hu|hu
  · have hm := fourthTest_measurableSet (measurable_const (a := l)) hx hy hz hw ha hb hc
    have hp := (rectThird_measurable hx hy hz ha hb hc) (measurableSet_Iio (a:=l))
    convert hp.inter hm.compl using 1
    ext i
    simp only [mem_preimage,mem_Iio,mem_compl_iff,mem_ofPred_eq,mem_inter_iff]
    constructor
    · intro h
      have ht := (rectFourth_spec _ _ _ _ _ _ _).1.1.trans_lt h
      exact ⟨ht,fun he => h.not_ge ((rectFourth_level_iff ht hu).mpr he)⟩
    · rintro ⟨ht,h⟩
      exact lt_of_not_ge fun hh => h ((rectFourth_level_iff ht hu).mp hh)
  · convert (MeasurableSet.univ : MeasurableSet (univ : Set Ω)) using 1
    ext i
    exact iff_of_true ((rectFourth_spec _ _ _ _ _ _ _).1.2.trans_lt hu) (mem_univ _)

end Tri.LayerPolicy

end PartSieveLayerMeasurable

section PartPriceStageMeasure

open MeasureTheory Set Finset TripleSwitch
open scoped ENNReal Classical

namespace Tri.Price
open LayerBox Angle
open LayerPolicy (rectThird_measurable rectFourth_measurable)

noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {k p u v d a b c : Ω → ℝ}

theorem measurableSet_stageEvent (j : ℕ)
    (hk : Measurable k) (hp : Measurable p) (hu : Measurable u) (hv : Measurable v)
    (hd : Measurable d) (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    MeasurableSet {i | stageEvent j ⟨k i,p i,u i,v i⟩ (d i) (a i) (b i) (c i)} := by
  let r (i : Ω) : Point := ⟨k i,p i,u i,v i⟩
  have hx : Measurable (fun i => p i/2+d i) := by fun_prop
  have hy : Measurable (fun i => p i/2-d i) := by fun_prop
  have hz : Measurable (fun i => third (r i)) := by
    simp only [r,third,level]
    fun_prop
  have hL : Measurable (fun i => stageLevel j (r i)) := by
    unfold stageLevel
    split <;> simp only [r,safety,third,level] <;> fun_prop
  have hw : Measurable (fun i => stageW j (r i)) := by
    simp only [stageW,r,level,third,edge]
    split_ifs <;> fun_prop
  have h₃ := measurableSet_lt (rectThird_measurable hx hy hz ha hb hc) hL
  have h₄ := measurableSet_lt (rectFourth_measurable hx hy hz hw ha hb hc) hL
  simp only [stageEvent,ofPred_and]
  refine (measurableSet_le measurable_const hd).inter ((measurableSet_le hx measurable_const).inter
    ((measurableSet_le hz hy).inter ((ha measurableSet_Icc).inter
      ((hb measurableSet_Icc).inter ((hc measurableSet_Icc).inter (h₃.inter ?_))))))
  by_cases h : stageLate j = true
  · simpa only [h,true_implies] using h₄
  · simp [h]

theorem measurableFlag (n j : ℕ) (i : PrimeTriple)
    (hk : Measurable k) (hp : Measurable p) (hu : Measurable u) (hv : Measurable v)
    (hd : Measurable d) :
    Measurable (fun z => eventFlag n j ⟨k z,p z,u z,v z⟩ (d z) i) :=
  Measurable.ite (measurableSet_stageEvent j hk hp hu hv hd
    measurable_const measurable_const measurable_const) measurable_const measurable_const

theorem measurableGrid (n j : ℕ)
    (hk : Measurable k) (hp : Measurable p) (hu : Measurable u) (hv : Measurable v)
    (hd : Measurable d) :
    Measurable (fun z => gridMass n (eventFlag n j ⟨k z,p z,u z,v z⟩ (d z))) := by
  unfold gridMass
  apply Measurable.div_const
  exact Finset.measurable_fun_sum _ (fun i _ => (measurableFlag n j i hk hp hu hv hd).mul_const _)

theorem measurable_inner (n j : ℕ)
    (hk : Measurable k) (hp : Measurable p) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun i => inner n j ⟨k i,p i,u i,v i⟩) := by
  have hs : Measurable (fun y : Ω × ℝ => stripKernel (p y.1) y.2) := by unfold stripKernel; fun_prop
  have hm : Measurable (fun y : Ω × ℝ => stripKernel (p y.1) y.2 *
      gridMass n (eventFlag n j ⟨k y.1,p y.1,u y.1,v y.1⟩ y.2)) :=
    Measurable.mul hs
      (measurableGrid n j (hk.comp measurable_fst) (hp.comp measurable_fst)
        (hu.comp measurable_fst) (hv.comp measurable_fst) measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Icc (0:ℝ) (5/24)))).measurable

theorem measurable_paid (n j : ℕ)
    (hk : Measurable k) (hp : Measurable p) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun i => paid n j ⟨k i,p i,u i,v i⟩) :=
  measurable_const.max ((measurable_inner n j hk hp hu hv).sub_const _)

theorem stageDensity_nonzero {n j : ℕ} {r : Point} (h : stageDensity n j r ≠ 0) :
    ∃ d a b c, stageEvent j r d a b c := by
  by_contra! hno
  have he : ∀ d, eventFlag n j r d = fun _ => (0:ℝ) := by
    intro d
    funext i
    exact ite_eq_right (hno d _ _ _)
  have hzero : inner n j r = 0 := by simp [inner,he,gridMass]
  apply h
  have hpaid : paid n j r = 0 := max_eq_left (by rw [hzero]; linarith [uniformError_nonneg n])
  simp [stageDensity,hpaid]

end
end Tri.Price

end PartPriceStageMeasure
