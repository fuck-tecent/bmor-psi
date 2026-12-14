import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.PacketPower
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellRetainedMoments
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.TupleReady
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSFourierDefs
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellTaperedSplit
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSAssigned

/- DSGroupTuple -/
section SourceDSGroupTuple

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset WangSieve DS5Plan Rectangle
open scoped Classical

noncomputable section

/-- Transfer Droll's nested triple-pair indexing to the q-independent tuple set. -/
def flatten (i : ShellDivisorTuple) : DivisorTuple :=
  (i.1.1, i.1.2.1, i.1.2.2, i.2.1, i.2.2)

def nest (i : DivisorTuple) : ShellDivisorTuple :=
  ((i.1, i.2.1, i.2.2.1), i.2.2.2.1, i.2.2.2.2)

lemma nest_flatten (i : ShellDivisorTuple) : nest (flatten i) = i := rfl
lemma flatten_nest (i : DivisorTuple) : flatten (nest i) = i := rfl

lemma tupleProd_flatten (i : ShellDivisorTuple) :
    tupleProd (flatten i) = tripleProduct (shellMultiples i) := rfl

lemma smallDivisorTuples_data {X q : ℕ} [NeZero q] {r : ℝ}
    {i : ShellDivisorTuple} (hi : i ∈ smallDivisorTuples X q r) :
    i.1.1 ∣ q ∧ i.1.2.1 ∣ q ∧ i.1.2.2 ∣ q ∧ i.2.1 ∣ q ∧ i.2.2 ∣ q ∧
      (tupleProd (flatten i):ℝ) < x X ^ r := by
  rw [smallDivisorTuples_eq_filter] at hi
  obtain ⟨hi,hV⟩ := mem_filter.mp hi
  obtain ⟨hd,ht⟩ := mem_product.mp (mem_filter.mp hi).1
  obtain ⟨hd₀,hd₁,hd₂⟩ := mem_divisorTriples.mp hd
  obtain ⟨ht₁,ht₂⟩ := mem_product.mp ht
  exact ⟨hd₀,hd₁,hd₂,(Nat.mem_divisors.mp ht₁).1,(Nat.mem_divisors.mp ht₂).1,hV⟩

lemma smallDivisorTuples_mem {X q : ℕ} [NeZero q] {r : ℝ}
    {i : ShellDivisorTuple} (hi : i ∈ smallDivisorTuples X q r) :
    flatten i ∈ smallTuples (x X) r := by
  rcases i with ⟨⟨d₀,d₁,d₂⟩,t₁,t₂⟩
  obtain ⟨hd₀,hd₁,hd₂,ht₁,ht₂,hV⟩ := smallDivisorTuples_data hi
  have hq := NeZero.pos q
  let V := d₀*(d₁*t₁)*(d₂*t₂)
  have hp : 0 < V := Nat.mul_pos (Nat.mul_pos (Nat.pos_of_dvd_of_pos hd₀ hq)
    (Nat.mul_pos (Nat.pos_of_dvd_of_pos hd₁ hq) (Nat.pos_of_dvd_of_pos ht₁ hq)))
    (Nat.mul_pos (Nat.pos_of_dvd_of_pos hd₂ hq) (Nat.pos_of_dvd_of_pos ht₂ hq))
  have mem (d : ℕ) (hd : d ∣ q) (hd' : d ∣ V) : d ∈ Icc 1 ⌊x X ^ r⌋₊ :=
    mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hq, (Nat.le_of_dvd hp hd').trans (Nat.le_floor hV.le)⟩
  have h₀ : d₀ ∣ V := (dvd_mul_right d₀ (d₁*t₁)).trans (dvd_mul_right _ _)
  have h₁ : d₁*t₁ ∣ V := (dvd_mul_left _ d₀).trans (dvd_mul_right _ _)
  have h₂ : d₂*t₂ ∣ V := dvd_mul_left _ _
  refine mem_filter.mpr ⟨?_,hV.le⟩
  exact mem_product.mpr ⟨mem _ hd₀ h₀,mem_product.mpr
    ⟨mem _ hd₁ ((dvd_mul_right _ _).trans h₁),mem_product.mpr
    ⟨mem _ hd₂ ((dvd_mul_right _ _).trans h₂),mem_product.mpr
    ⟨mem _ ht₁ ((dvd_mul_left _ _).trans h₁),mem _ ht₂ ((dvd_mul_left _ _).trans h₂)⟩⟩⟩⟩

def retainedAt (X : ℕ) (b : TwoSmoothBox) (r : ℝ) (W : ℕ → ℝ → ℝ → ℂ)
    (q a : ℕ) : ℂ :=
  if hq : NeZero q then
    @retainedPoissonChart q hq X b r (fun _ => W) (toUnit q a)
  else 0

def tupleAt (X : ℕ) (b : TwoSmoothBox) (r : ℝ) (W : ℕ → ℝ → ℝ → ℂ)
    (i : DivisorTuple) (q a : ℕ) : ℂ :=
  if hq : NeZero q then
    if nest i ∈ smallDivisorTuples X q r then
      @project q hq (@smoothChart q hq X b i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 W) (toUnit q a)
    else 0
  else 0

lemma retainedAt_eq (X : ℕ) (b : TwoSmoothBox) (r : ℝ) (W : ℕ → ℝ → ℝ → ℂ)
    (q a : ℕ) [hq : NeZero q] :
    retainedAt X b r W q a = retainedPoissonChart X b r (fun _ => W) (toUnit q a) := by
  rw [retainedAt, dite_eq_left hq]

lemma tupleAt_eq {X q : ℕ} [hq : NeZero q] {r : ℝ} {i : DivisorTuple}
    (hi : nest i ∈ smallDivisorTuples X q r)
    (b : TwoSmoothBox) (W : ℕ → ℝ → ℝ → ℂ) (a : ℕ) :
    tupleAt X b r W i q a =
      project (smoothChart X b i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 W) (toUnit q a) := by
  rw [tupleAt, dite_eq_left hq, ite_eq_left hi]

lemma tupleAt_mem {X q : ℕ} [hq : NeZero q] {r : ℝ} {i : DivisorTuple}
    {b : TwoSmoothBox} {W : ℕ → ℝ → ℝ → ℂ} {a : ℕ}
    (h : tupleAt X b r W i q a ≠ 0) : nest i ∈ smallDivisorTuples X q r := by
  by_contra hi
  exact h (by rw [tupleAt, dite_eq_left hq, ite_eq_right hi])

theorem retainedAt_triangle (X : ℕ) (b : TwoSmoothBox) (r : ℝ) (W : ℕ → ℝ → ℝ → ℂ)
    (q a : ℕ) [NeZero q] :
    ‖retainedAt X b r W q a‖ ≤ ∑ i ∈ smallTuples (x X) r, ‖tupleAt X b r W i q a‖ := by
  rw [retainedAt_eq, retainedPoissonChart]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum_of_injOn flatten ?_ ?_ ?_ (fun _ _ _ => norm_nonneg _)
  · intro i _ j _ he
    exact congrArg nest he
  · intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact smallDivisorTuples_mem hk
  · intro i hi
    rw [tupleAt_eq (i:=flatten i) hi, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (shellMobius_norm_le i)

end
end WangDS.DoubleSieve5TypeI2Shell

end SourceDSGroupTuple

/- DSRetainedGroup -/
section SourceDSRetainedGroup

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset WangSieve DS5Plan Rectangle

noncomputable section

/-- Each q is represented on its own β interval, by a reduced residue with
large Fourier mass. Any further pruning of the set of residues is allowed. -/
def RetainedSupport (X : ℕ) (r β : ℝ) (A : Finset ℤ) (η : ℝ) (S : ℕ → Finset ℕ) : Prop :=
  ∀ q ∈ Icc 1 X.sqrt, ∀ j ∈ S q,
    j ∈ unitsBelow q ∧ x X^(1/2-r) < (q:ℝ) ∧ |β| ≤ deltaQ X q ∧
    η*(A.card:ℝ) ≤ ‖spectral A q j β‖

lemma large_quotient {x r : ℝ} (hx : 0 < x) {g h : ℕ}
    (hg : (g:ℝ) ≤ x^r) (hq : x^(1/2-r) < ((g*h:ℕ):ℝ)) :
    x^(1/2-2*r) ≤ (h:ℝ) := by
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hx r)
  rw [← Real.rpow_add hx, show r+(1/2-2*r) = 1/2-r by ring]
  rw [Nat.cast_mul] at hq
  exact hq.le.trans (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _))

def tupleResidues (X : ℕ) (b : TwoSmoothBox) (r : ℝ) (W : ℕ → ℝ → ℝ → ℂ)
    (i : DivisorTuple) (g : ℕ) (S : ℕ → Finset ℕ) : ℕ → Finset ℕ :=
  shellResidues X.sqrt (tupleProd i) g (tupleAt X b r W i) S

lemma tuple_data {X : ℕ} (hx : 1 ≤ X) (b : TwoSmoothBox) (W : ℕ → ℝ → ℝ → ℂ)
    {r β : ℝ} {A : Finset ℤ} {η : ℝ} {S : ℕ → Finset ℕ}
    (hs : RetainedSupport X r β A η S)
    {i : DivisorTuple} (hi : i ∈ smallTuples (x X) r) {g : ℕ} (hg : g ∈ (tupleProd i).divisors) :
    Kept A η g X.sqrt (fun _ => β) (tupleResidues X b r W i g S) ∧
    TupleSupply X b r W i g (fun h => tupleAt X b r W i (g*h)) (tupleResidues X b r W i g S) := by
  have hx1 : 1 ≤ x X := Nat.one_le_cast.mpr hx
  obtain ⟨hv,hv'⟩ := smallTuples_prod hx1 le_rfl i hi
  have hd := (Nat.mem_divisors.mp hg).1
  have hg0 := Nat.pos_of_dvd_of_pos hd hv
  have hg' : (g:ℝ) ≤ x X^r := (Nat.cast_le.mpr (Nat.le_of_dvd hv hd)).trans hv'
  have hunit (j a : ℕ) (ha : a ∈ tupleResidues X b r W i g S (j+1)) :
      a ∈ unitsBelow (g*(j+1)) ∧ x X^(1/2-r) < ((g*(j+1):ℕ):ℝ) ∧
      |β| ≤ deltaQ X (g*(j+1)) ∧ η*(A.card:ℝ) ≤ ‖spectral A (g*(j+1)) a β‖ := by
    obtain ⟨hle,_,hm,_⟩ := mem_shellResidues.mp ha
    exact hs _ (mem_Icc.mpr ⟨Nat.mul_pos hg0 (Nat.succ_pos j),hle⟩) a hm
  constructor
  · intro j _
    exact ⟨fun a ha => (hunit j a ha).1,fun a ha => (hunit j a ha).2.2.2⟩
  · intro j _ a ha
    obtain ⟨hle,hgcd,_,hn⟩ := mem_shellResidues.mp ha
    let hq : NeZero (g*(j+1)) := ⟨(Nat.mul_pos hg0 (Nat.succ_pos j)).ne'⟩
    have hiq := tupleAt_mem hn
    exact ⟨hq,hle,hgcd,(smallDivisorTuples_data hiq).1,
      large_quotient (zero_lt_one.trans_le hx1) hg' (hunit j a ha).2.1,
      tupleAt_eq hiq b W a⟩

/-- Inputs to the packet estimate, after grouping by the actual small tuple
and gcd. The cutoff W and all tuple indices are independent of h. -/
def TupleEstimate (X : ℕ) (b : TwoSmoothBox) (y u r β : ℝ)
    (A : Finset ℤ) (η : ℝ) (W : ℕ → ℝ → ℝ → ℂ) : Prop :=
  ∀ i ∈ smallTuples (x X) r, ∀ g ∈ (tupleProd i).divisors,
    ∀ (F : ℕ → ℕ → ℂ) (S : ℕ → Finset ℕ), Kept A η g X.sqrt (fun _ => β) S →
    TupleSupply X b r W i g F S → ShellPiece X y u A η g X.sqrt F S

theorem retained_grouped {X : ℕ} (hx : 1 ≤ X)
    {b : TwoSmoothBox} {W : ℕ → ℝ → ℝ → ℂ} {y u r β : ℝ}
    {A : Finset ℤ} {η : ℝ} {S : ℕ → Finset ℕ}
    (hs : RetainedSupport X r β A η S)
    (hp : TupleEstimate X b y u r β A η W) :
    Grouped X y u η A X.sqrt (smallTuples X r) tupleProd (retainedAt X b r W) S := by
  refine ⟨tupleAt X b r W,?_,?_⟩
  · intro q hq a _
    let : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
    exact retainedAt_triangle X b r W q a
  · intro i hi g hg
    obtain ⟨hk,ht⟩ := tuple_data hx b W hs hi hg
    exact hp i hi g hg _ _ hk ht

end
end WangDS.DoubleSieve5TypeI2Shell

end SourceDSRetainedGroup

/- TopMoment -/
section SourceTopMoment

namespace WangDS.DoubleSieve5TypeI2Shell
open Finset Filter WangSieve DS5Plan Rectangle MeasureTheory
noncomputable section

def topWidth (X : ℕ) (r : ℝ) := 2 * (x X)^r / x X

def topValues (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (r β : ℝ) :=
  retainedAt X b r (smoothedAmplitude X b E (x X ^ (-10*r)) β)

theorem topWidth_pos {X : ℕ} {r : ℝ} (hx : 0 < x X) : 0 < topWidth X r := by
  unfold topWidth
  positivity

theorem topWidth_le {X : ℕ} {r : ℝ} (hx : 1 ≤ x X) (hr : 0 < r) (hr' : 2 ≤ x X^r) :
    topWidth X r ≤ x X^(-1+100*r) := by
  have hx0 := zero_lt_one.trans_le hx
  unfold topWidth
  rw [show (-1:ℝ)+100*r=100*r-1 by ring,Real.rpow_sub hx0,Real.rpow_one]
  apply div_le_div_of_nonneg_right _ hx0.le
  apply (mul_le_mul_of_nonneg_right hr' (Real.rpow_nonneg hx0.le r)).trans
  rw [← Real.rpow_add hx0]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

theorem topWidth_offset {X : ℕ} {r β : ℝ} (hx : 0 < x X)
    (hh : β ∈ Set.Icc (-topWidth X r) (topWidth X r)) :
    x X*|β| ≤ 2*x X^r := by
  rw [mul_comm]
  exact (le_div_iff₀ hx).mp (abs_le.mpr hh)

theorem topWidth_contains {X q : ℕ} {r β : ℝ} (hx : 0 < x X)
    (hq : x X ^ (1/2-r) < (q:ℝ)) (hβ : |β| ≤ deltaQ X q) :
    β ∈ Set.Icc (-topWidth X r) (topWidth X r) := by
  have hq0 := (Real.rpow_pos_of_pos hx _).trans hq
  refine abs_le.mp (hβ.trans ?_)
  unfold deltaQ topWidth
  rw [Real.sqrt_eq_rpow,div_le_div_iff₀ (by positivity) hx]
  calc
    _ = 2*x X^r*(x X^(1/2-r) * x X^(1/2:ℝ)) := by
      rw [mul_assoc,← Real.rpow_add hx,← Real.rpow_add hx,show r+(1/2-r+1/2)=1 by ring,
        Real.rpow_one]
    _ ≤ _ := by gcongr

theorem top_values_bound (hsieve : RationalSieve)
    {a y r : ℝ} {family : ℕ → Set TwoSmoothBox}
    (ha : 0 < a) (ha' : a ≤ 1/6) (hy : y ≤ 1/4+9*a/50)
    (hr : 0 < r) (hr' : 100*r ≤ a/200) (ht : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (A : Finset ℤ) (η : ℝ) (b : TwoSmoothBox) (E : BoxEndpoints) (S : ℝ → ℕ → Finset ℕ),
      (∀ n ∈ A, (X:ℤ) ≤ n ∧ n ≤ 2*(X:ℤ)) → (X:ℝ)^a ≤ (A.card:ℝ) → 0 < η → η ≤ 1 →
      b ∈ family X → FixedBox X b 64 → RetainedSides X b r →
      x X^r ≤ b.short → b.short ≤ (x X)^y*(x X)^r →
      (∀ β, RetainedSupport X r β A η (S β)) →
      (∫ β in Set.Icc (-topWidth X r) (topWidth X r),
        qMass X.sqrt (topValues X b E r β) (S β)) ≤ C/η^2*(X:ℝ)^(1-a/25) := by
  obtain ⟨C,hC,h⟩ := shell_integral_of_rational_sieve hsieve ha ha' hy
    (by linarith : 0 < 100*r) hr'
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ), WangWide.eventually_pow_ge hr 2,
    smoothed_ready hr (by linarith) (by linarith : y+100*r ≤ 1) ht] with X hx hx' hready
  intro A η b E S hA hA' hη hη' hb hb' hb'' hl hu hS
  have hx1 : 1 ≤ x X := Nat.one_le_cast.mpr hx
  have hx0 := zero_lt_one.trans_le hx1
  apply h hx hA hA' hη hη' (by linarith : r ≤ 100*r) (topWidth_pos hx0).le
    (topWidth_le hx1 hr hx')
  intro β hβ
  have hp := hready b E β hb hb' hb'' hl hu (topWidth_offset hx0 hβ)
  exact retained_grouped hx (hS β) (fun i hi g hg => hp i hi g hg A η β)

end
end WangDS.DoubleSieve5TypeI2Shell

end SourceTopMoment

/- TopSelection -/
section SourceTopSelection

namespace WangDS.DoubleSieve5TypeI2Shell.TopSelection
open Finset MeasureTheory WangSieve DS5Plan WangBoxBudget
open scoped Classical
noncomputable section

variable (X : ℕ) (A : Finset ℤ) (η r : ℝ) (b : TwoSmoothBox) (E : BoxEndpoints)

def event (q a : ℕ) : Set ℝ :=
  {β | x X^(1/2-r) < (q:ℝ) ∧ |β| ≤ deltaQ X q ∧
    η*(A.card:ℝ) ≤ ‖spectral A q a β‖}

def selected (β : ℝ) (q : ℕ) :=
  (unitsBelow q).filter (fun a => β ∈ event X A η r q a)

theorem retained (β : ℝ) : RetainedSupport X r β A η (selected X A η r β) :=
  fun _ _ _ h => mem_filter.mp h

theorem spectral_continuous (q a : ℕ) : Continuous (spectral A q a) := by
  have hl : Continuous (location q a) := by unfold location; fun_prop
  exact continuous_finsetSum _ fun n _ => (fourier n).continuous.comp hl

theorem measurable_event (q a : ℕ) : MeasurableSet (event X A η r q a) := by
  have h : MeasurableSet {β : ℝ | x X^(1/2-r) < (q:ℝ)} := measurableSet_lt measurable_const measurable_const
  exact h.inter ((measurableSet_le measurable_id.abs measurable_const).inter
    (measurableSet_le measurable_const (spectral_continuous A q a).norm.measurable))

def major (q a : ℕ) : ℝ → ℝ :=
  (event X A η r q a).indicator (fun β =>
    ‖taperedTop X b E (x X^(-10*r)) r q a β‖^2)

theorem major_nonneg (q a : ℕ) (β : ℝ) : 0 ≤ major X A η r b E q a β := by
  unfold major Set.indicator
  split <;> positivity

theorem major_integrable (q a : ℕ) (w : ℝ) :
    IntegrableOn (major X A η r b E q a) (Set.Icc (-w) w) := by
  exact ((continuous_taperedTop X b E (x X^(-10*r)) r q a).norm.pow 2).integrableOn_Icc.indicator
    (measurable_event X A η r q a)

theorem high_value {q a : ℕ} [NeZero q] (ha : a ∈ unitsBelow q) (β : ℝ)
    (hh : x X^(1/2-r) < (q:ℝ)) :
    taperedTop X b E (x X^(-10*r)) r q a β = topValues X b E r β q a := by
  have hc := onNumerator_unit (taperedTopUnit X b E (x X^(-10*r)) r) (toUnit q a) β
  rw [val_toUnit ha,taperedTopUnit,ite_eq_left hh] at hc
  rw [taperedTop, hc,topValues,retainedAt_eq]

theorem sum_major (β : ℝ) :
    (∑ i : wideCentres X, major X A η r b E i.val.1 i.val.2.1 β) =
      3*qMass X.sqrt (topValues X b E r β) (selected X A η r β) := by
  rw [sum_wideCentres_eq_units X (fun q a => major X A η r b E q a β),
    Q, x, Real.nat_floor_real_sqrt_eq_nat_sqrt, qMass]
  apply congrArg (fun z : ℝ => 3*z)
  refine sum_congr rfl fun q hq => ?_
  let : NeZero q := ⟨by have := mem_Icc.mp hq; omega⟩
  rw [selected, sum_filter]
  refine sum_congr rfl fun a ha => ?_
  by_cases hh : β ∈ event X A η r q a
  · rw [major,Set.indicator_of_mem hh,ite_eq_left hh]
    exact congrArg (fun z : ℂ => ‖z‖^2) (high_value X r b E ha β hh.1)
  · rw [major,Set.indicator_of_notMem hh,ite_eq_right hh]

theorem location_centre (i : wideCentres X) (β : ℝ) :
    location i.val.1 i.val.2.1 β = ((β+centre i.val:ℝ):UnitAddCircle) := by
  have hzero : (((i.val.2.2:ℝ)):UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨i.val.2.2,by rw [zsmul_eq_mul, mul_one]⟩
  unfold location centre
  rw [← add_assoc, AddCircle.coe_add _ _ ((i.val.2.2:ℤ):ℝ),hzero,add_zero,add_comm β]

end
end WangDS.DoubleSieve5TypeI2Shell.TopSelection

end SourceTopSelection

/- AssignedTop -/
section SourceAssignedTop

namespace WangDS.DoubleSieve5TypeI2Shell
open Finset MeasureTheory WangSieve DS5Plan WangBoxBudget Filter
open scoped Classical
noncomputable section
namespace TopSelection

variable {X : ℕ} {A : Finset ℤ} {η R : ℝ} {q : UnitAddCircle → ℕ} {δ : UnitAddCircle → ℝ}
  {U : wideCentres X → Set ℝ} (b : TwoSmoothBox) (E : BoxEndpoints) (r : ℝ)

theorem chart_le (hx : 0 < x X) (hc : AssignedCells X A η R q δ U) (i : wideCentres X) :
    (∫ α in U i, ‖taperedTop X b E (x X^(-10*r)) r i.val.1 i.val.2.1 (α-centre i.val)‖^2) ≤
      ∫ β in Set.Icc (-topWidth X r) (topWidth X r), major X A η r b E i.val.1 i.val.2.1 β := by
  obtain ⟨hq,_,ha,hcp,_⟩ := wideCentre_bounds i
  let : NeZero i.val.1 := ⟨(show 0 < i.val.1 from hq).ne'⟩
  have hm : i.val.2.1 ∈ unitsBelow i.val.1 := mem_filter.mpr ⟨mem_range.mpr ha,hcp⟩
  have hint := major_integrable X A η r b E i.val.1 i.val.2.1 (topWidth X r)
  have hn : 0 ≤ᵐ[volume.restrict (Set.Icc (-topWidth X r) (topWidth X r))]
      major X A η r b E i.val.1 i.val.2.1 := ae_of_all _ (fun β => major_nonneg X A η r b E _ _ β)
  by_cases hhi : x X^(1/2-r) < (i.val.1:ℝ)
  · have hev {β : ℝ} (hβ : β ∈ offsetSet i.val (U i)) :
        β ∈ event X A η r i.val.1 i.val.2.1 := by
      have he : β + centre i.val ∈ U i := hβ
      have hδ := (hc.cells i he).1
      rw [add_sub_cancel_right] at hδ
      refine ⟨hhi,hδ,?_⟩
      unfold spectral
      rw [location_centre X i β]
      exact hc.rich i _ he
    have hsub : offsetSet i.val (U i) ⊆ Set.Icc (-topWidth X r) (topWidth X r) :=
      fun _ hβ => topWidth_contains hx hhi (hev hβ).2.1
    rw [setIntegral_offset i.val (U i) (fun β =>
      ‖taperedTop X b E (x X^(-10*r)) r i.val.1 i.val.2.1 β‖^2)]
    refine le_trans (le_of_eq ?_) (setIntegral_mono_set hint hn hsub.eventuallySubset)
    have hmeas : MeasurableSet (offsetSet i.val (U i)) :=
      (hc.measurable i).preimage (measurable_id.add_const _)
    refine setIntegral_congr_fun hmeas (fun β hβ => ?_)
    rw [major, Set.indicator_of_mem (hev hβ)]
  have he (β : ℝ) : taperedTop X b E (x X^(-10*r)) r i.val.1 i.val.2.1 β = 0 := by
    have hu := onNumerator_unit (taperedTopUnit X b E (x X^(-10*r)) r) (toUnit i.val.1 i.val.2.1) β
    rw [val_toUnit hm,taperedTopUnit,ite_eq_right hhi] at hu
    exact hu
  simp only [he,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,integral_zero]
  exact integral_nonneg_of_ae hn

theorem transfer (hx : 0 < x X) (hc : AssignedCells X A η R q δ U) :
    (∑ i : wideCentres X, ∫ α in U i,
      ‖taperedTop X b E (x X^(-10*r)) r i.val.1 i.val.2.1 (α-centre i.val)‖^2) ≤
    3 * ∫ β in Set.Icc (-topWidth X r) (topWidth X r),
      qMass X.sqrt (topValues X b E r β) (selected X A η r β) := by
  refine (sum_le_sum fun i _ => chart_le b E r hx hc i).trans_eq ?_
  rw [← integral_finsetSum (μ:=volume.restrict (Set.Icc (-topWidth X r) (topWidth X r))) (f:=fun i : wideCentres X => major X A η r b E i.val.1 i.val.2.1) univ (fun i _ => major_integrable X A η r b E i.val.1 i.val.2.1 (topWidth X r))]
  simp_rw [sum_major,integral_const_mul]

end TopSelection

theorem assigned_top_bound (hsieve : RationalSieve)
    {a y r : ℝ} {family : ℕ → Set TwoSmoothBox}
    (ha : 0 < a) (ha' : a ≤ 1/6) (hy : y ≤ 1/4+9*a/50)
    (hr : 0 < r) (hr' : 100*r ≤ a/200) (ht : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (A : Finset ℤ) (η : ℝ) (b : TwoSmoothBox) (E : BoxEndpoints),
      (∀ n ∈ A, (X:ℤ) ≤ n ∧ n ≤ 2*(X:ℤ)) → (X:ℝ)^a ≤ (A.card:ℝ) → 0 < η → η ≤ 1 →
      b ∈ family X → FixedBox X b 64 → RetainedSides X b r →
      x X^r ≤ b.short → b.short ≤ (x X)^y*(x X)^r →
      ∀ {R : ℝ} {q : UnitAddCircle → ℕ} {δ : UnitAddCircle → ℝ} {U : wideCentres X → Set ℝ},
        AssignedCells X A η R q δ U →
        (∑ i : wideCentres X, ∫ α in U i,
          ‖taperedTop X b E (x X^(-10*r)) r i.val.1 i.val.2.1 (α-centre i.val)‖^2) ≤
          C/η^2*(X:ℝ)^(1-a/25) := by
  obtain ⟨C,hC,h⟩ := top_values_bound hsieve ha ha' hy hr hr' ht
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with X hX hx
  intro A η b E hA hA' hη hη' hb hfix hs h₁ h₂ R q δ U hc
  have hx0 : 0 < x X := Nat.cast_pos.mpr hx
  refine (TopSelection.transfer b E r hx0 hc).trans ?_
  have hh := hX A η b E _ hA hA' hη hη' hb hfix hs h₁ h₂ (TopSelection.retained X A η r)
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

end
end WangDS.DoubleSieve5TypeI2Shell

end SourceAssignedTop
