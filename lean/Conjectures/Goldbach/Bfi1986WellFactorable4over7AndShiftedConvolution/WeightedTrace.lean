import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ExcCore

/-!
`Y^(2σ)`-weighted Kuznetsov trace resolution for `Pascadi2025TriplyWellFactorable5over8`
(shared bridge for Layers 3, 4, and 5).

Upgrades `R15Spec.resolution` (`Dyadic2kLitHighModulusGhClosure.Part053`) so that the
returned `P : R7Resolution r s ε A 1` additionally carries:
- `WeightedSide` (bounding `∫ i, Y^(2 * P.a i) * ‖packet B S c 0 i‖^2 ∂(P.μd j + P.μc j)`),
- `ExceptionalSide` (isolating ONLY the `P.a i > 0` exceptional Maass contribution at `j = 0`,
  bounded purely by `(exceptionalMinimum^2)⁻¹ * R15Spec.cost (r*s) _ (profile 0 (small/Y)) S (conj ∘ c)`),
- `∀ j, ∀ᵐ i ∂(P.μd j + P.μc j), 0 ≤ P.a i ∧ P.a i ≤ 1 / 4`.
-/

noncomputable section

namespace Bfi47Spec.Weighted

open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate BigOperators
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Goldbach.Dyadic2k.HighModulus.R8Spectrum
open Goldbach.Dyadic2k.HighModulus.R9MS
open Bfi47Spec.Exc

/-- `Y`-scaled exceptional Poincaré-series cost at height `small / Y`. -/
def weightedExceptionalCost (N : ℕ) (ε : ℤ) (Y : ℝ) (S : Finset ℕ) (c : ℕ → ℂ) : ℝ :=
  (exceptionalMinimum ^ 2)⁻¹ *
    R15Spec.cost N ε (R15Spec.profile 0 (R15Spec.small / Y)) S c

theorem weightedExceptionalCost_nonneg (N : ℕ) (ε : ℤ) (Y : ℝ) (S : Finset ℕ) (c : ℕ → ℂ) :
    0 ≤ weightedExceptionalCost N ε Y S c := by
  unfold weightedExceptionalCost R15Spec.cost
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

/-- Upper bound `weightedExceptionalCost` by `R15Spec.positiveCost` (unconjugated `c`, `-ε`). -/
theorem weightedExceptionalCost_le_positiveCost (N : ℕ) [NeZero N] (ε : ℤ)
    {Y : ℝ} (hY : 1 ≤ Y) {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    weightedExceptionalCost N ε Y S (fun n => conj (c n)) ≤
      (exceptionalMinimum ^ 2)⁻¹ *
        R15Spec.positiveCost N (-ε) (R15Spec.profile 0 (R15Spec.small / Y)) S c := by
  have hd : 0 < R15Spec.small / Y := div_pos R15Spec.small_pos (by linarith)
  unfold weightedExceptionalCost
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpos := R15Spec.cost_positive N ε 0 hd hS (fun n => conj (c n))
  rw [R15Spec.positive_conj, neg_zero] at hpos
  exact hpos

/-- Total `Y`-weighted spectral price at dyadic shell `j`. -/
def weightedPrice (N : ℕ) (ε : ℤ) (Y : ℝ) (j : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) : ℝ :=
  (∑ k ∈ weightSet j, R15Spec.holCost N k S (fun n => conj (c n))) +
    R15Spec.ordinaryCost N ε (2 ^ (2 * j)) S (fun n => conj (c n)) +
    weightedExceptionalCost N ε Y S (fun n => conj (c n)) +
    R15Spec.ordinaryCost N (-ε) (2 ^ (2 * j)) S c

/-- `Y^(2a)`-weighted `L²` bound on a spectral measure `μ`. -/
def WeightedBound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : Ω → ℕ → ℂ) (a : Ω → ℝ) (Y : ℝ) (S : Finset ℕ) (c : ℕ → ℂ) (M : ℝ) : Prop :=
  Integrable (fun i => Y ^ (2 * a i) * ‖packet B S c 0 i‖ ^ 2) μ ∧
    (∫ i, Y ^ (2 * a i) * ‖packet B S c 0 i‖ ^ 2 ∂μ) ≤ M

theorem WeightedBound.add {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    {B : Ω → ℕ → ℂ} {a : Ω → ℝ} {Y : ℝ} {S : Finset ℕ} {c : ℕ → ℂ} {M D : ℝ}
    (h : WeightedBound μ B a Y S c M) (g : WeightedBound ν B a Y S c D) :
    WeightedBound (μ + ν) B a Y S c (M + D) := by
  refine ⟨h.1.add_measure g.1, ?_⟩
  rw [integral_add_measure h.1 g.1]
  exact add_le_add h.2 g.2

/-- Pure exceptional-only (`a i > 0`) `Y^(2a)`-weighted `L²` bound. -/
def ExcBound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : Ω → ℕ → ℂ) (a : Ω → ℝ) (Y : ℝ) (S : Finset ℕ) (c : ℕ → ℂ) (M : ℝ) : Prop :=
  Integrable (fun i => if 0 < a i then Y ^ (2 * a i) * ‖packet B S c 0 i‖ ^ 2 else 0) μ ∧
    (∫ i, (if 0 < a i then Y ^ (2 * a i) * ‖packet B S c 0 i‖ ^ 2 else 0) ∂μ) ≤ M

theorem ExcBound.add {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    {B : Ω → ℕ → ℂ} {a : Ω → ℝ} {Y : ℝ} {S : Finset ℕ} {c : ℕ → ℂ} {M D : ℝ}
    (h : ExcBound μ B a Y S c M) (g : ExcBound ν B a Y S c D) :
    ExcBound (μ + ν) B a Y S c (M + D) := by
  refine ⟨h.1.add_measure g.1, ?_⟩
  rw [integral_add_measure h.1 g.1]
  exact add_le_add h.2 g.2

/-- `Y`-weighted spectral side predicate for `R7Resolution`. -/
def WeightedSide {Ω : Type} [MeasurableSpace Ω] (N : ℕ) (ε : ℤ)
    (μ : ℕ → Measure Ω) (B : Ω → ℕ → ℂ) (a : Ω → ℝ) : Prop :=
  ∀ Y : ℝ, 1 ≤ Y → ∀ (j : ℕ) (S : Finset ℕ), (∀ n ∈ S, 0 < n) → ∀ c : ℕ → ℂ,
    WeightedBound (μ j) B a Y S c (weightedPrice N ε Y j S c)

/-- Pure exceptional-only `Y`-weighted spectral side predicate for `R7Resolution`. -/
def ExceptionalSide {Ω : Type} [MeasurableSpace Ω] (N : ℕ) (ε : ℤ)
    (μ : ℕ → Measure Ω) (B : Ω → ℕ → ℂ) (a : Ω → ℝ) : Prop :=
  ∀ Y : ℝ, 1 ≤ Y → ∀ (j : ℕ) (S : Finset ℕ), (∀ n ∈ S, 0 < n) → ∀ c : ℕ → ℂ,
    ExcBound (μ j) B a Y S c
      (if j = 0 then weightedExceptionalCost N ε Y S (fun n => conj (c n)) else 0)

section BandLemmas

local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) :
    Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) :
    Fintype p₀.E := p₀.fE
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) :
    Fintype (p₀.shell k₀) := p₀.shellFintype k₀

private theorem integrable_maassBand {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ι : Type*} [Fintype ι] (e : ι → Ω) (g : Ω → ℝ) :
    Integrable g (maassBand e) :=
  integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by simp)

private theorem integral_maassBand {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ι : Type*} [Fintype ι] (e : ι → Ω) (g : Ω → ℝ) :
    (∫ i, g i ∂maassBand e) = ∑ i : ι, g (e i) := by
  rw [maassBand, integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

private theorem integrable_holBand {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)] (e : ∀ k, ι k → Ω) (j : ℕ) (g : Ω → ℝ) :
    Integrable g (holBand e j) :=
  integrable_finsetSum_measure.mpr fun _ _ =>
    integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by simp)

private theorem integral_holBand {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)] (e : ∀ k, ι k → Ω) (j : ℕ) (g : Ω → ℝ) :
    (∫ i, g i ∂holBand e j) = ∑ k ∈ weightSet j, ∑ i : ι k, g (e k i) := by
  rw [holBand, integral_finsetSum_measure (fun _ _ =>
    integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by simp))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

theorem weighted_band {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {N : ℕ} [NeZero N] {ε : ℤ} {p : R8Spectrum Ω} {B : Ω → ℕ → ℂ}
    (d : p.Expansion N ε B) (w : R7Synthesis N (-ε) p.ν p.u B)
    (ha : ∀ i, p.a i ≤ 1 / 4) {Y : ℝ} (hY : 1 ≤ Y)
    (j : ℕ) {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    WeightedBound (p.μd j + p.μc j) B p.a Y S c (weightedPrice N ε Y j S c) := by
  have hT : 1 ≤ (2 : ℕ) ^ (2 * j) := one_le_pow₀ (by norm_num)
  have hhol : WeightedBound (holBand p.hol j) B p.a Y S c
      (∑ k ∈ weightSet j, R15Spec.holCost N k S (fun n => conj (c n))) := by
    refine ⟨integrable_holBand p.hol j _, ?_⟩
    rw [integral_holBand]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hl, _⟩ := Finset.mem_Ico.mp hk
    have hp : 0 < (2 : ℕ) ^ (2 * j) := by positivity
    have hk' : 2 ≤ k := by omega
    have heq :
        (∑ i : p.H k, Y ^ (2 * p.a (p.hol k i)) * ‖packet B S c 0 (p.hol k i)‖ ^ 2) =
          amplitudeSq (fun i => holCoeff (d.F k i)) S c := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(p.holData k hk' i).2, mul_zero, Real.rpow_zero, one_mul]
      simp only [packet, pow_zero, one_mul, amplitude, d.holTable k hk']
    rw [heq]
    exact R15Spec.hol_weight hk' (d.F k) (d.holOrtho k hk') hS c
  have hord : WeightedBound (maassBand (fun i : p.shell j => p.ord i)) B p.a Y S c
      (R15Spec.ordinaryCost N ε (2 ^ (2 * j)) S (fun n => conj (c n))) := by
    refine ⟨integrable_maassBand _ _, ?_⟩
    rw [integral_maassBand]
    have heq :
        (∑ i : p.shell j, Y ^ (2 * p.a (p.ord i)) * ‖packet B S c 0 (p.ord i)‖ ^ 2) =
          amplitudeSq (fun i : p.shell j => B (p.ord i)) S c := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(p.ordData i).2, mul_zero, Real.rpow_zero, one_mul]
      simp only [packet, pow_zero, one_mul, amplitude]
    rw [heq]
    exact R15Spec.ordinary_band (d.ordOrtho _) (fun i => d.ordTable i) hT
      (fun i => by simpa using p.ord_range j i) hS c
  have hexc : WeightedBound (if j = 0 then maassBand p.exc else 0) B p.a Y S c
      (weightedExceptionalCost N ε Y S (fun n => conj (c n))) := by
    split_ifs with hj
    · refine ⟨integrable_maassBand _ _, ?_⟩
      rw [integral_maassBand]
      have heq :
          (∑ i : p.E, Y ^ (2 * p.a (p.exc i)) * ‖packet B S c 0 (p.exc i)‖ ^ 2) =
            ∑ i : p.E, Y ^ (2 * p.a (p.exc i)) * ‖amplitude (fun e => B (p.exc e)) S c i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [packet, pow_zero, one_mul, amplitude]
      rw [heq]
      exact exceptional_weighted_le_cost d.excOrtho d.excTable (p.exc_rangeQuarter ha) hY hS c
    · refine ⟨integrable_zero_measure, ?_⟩
      rw [integral_zero_measure]
      exact weightedExceptionalCost_nonneg N ε Y S (fun n => conj (c n))
  have hcont : WeightedBound (p.μc j) B p.a Y S c
      (R15Spec.ordinaryCost N (-ε) (2 ^ (2 * j)) S c) := by
    have ht : ∀ᵐ i ∂p.μc j, |p.u i| ≤ 4 * ((2 ^ (2 * j) : ℕ) : ℝ) := by
      simpa [R8Spectrum.μc] using r7_wave_cut_upper p.ν p.mu j
    have hc := R15Spec.continuous_band w (r7_wave_cut_le p.ν p.u j) hT ht hS c
    have hint0 : Integrable (fun i => ‖packet B S c 0 i‖ ^ 2) (p.μc j) :=
      (memLp_two_iff_integrable_sq_norm hc.1.aestronglyMeasurable).mp hc.1
    have ha0 : ∀ᵐ i ∂p.μc j, p.a i = 0 :=
      Filter.Eventually.mono (ae_mono (r7_wave_cut_le p.ν p.u j) p.waveData) fun _ h => h.2
    have hae : (fun i => Y ^ (2 * p.a i) * ‖packet B S c 0 i‖ ^ 2) =ᵐ[p.μc j]
        (fun i => ‖packet B S c 0 i‖ ^ 2) :=
      ha0.mono fun i hi => by simp [hi]
    refine ⟨hint0.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae]
    exact hc.2
  exact ((hhol.add hord).add hexc).add hcont

theorem exceptional_band_only {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {N : ℕ} [NeZero N] {ε : ℤ} {p : R8Spectrum Ω} {B : Ω → ℕ → ℂ}
    (d : p.Expansion N ε B) (ha : ∀ i, p.a i ≤ 1 / 4) {Y : ℝ} (hY : 1 ≤ Y)
    (j : ℕ) {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    ExcBound (p.μd j + p.μc j) B p.a Y S c
      (if j = 0 then weightedExceptionalCost N ε Y S (fun n => conj (c n)) else 0) := by
  have hhol : ExcBound (holBand p.hol j) B p.a Y S c 0 := by
    refine ⟨integrable_holBand p.hol j _, ?_⟩
    rw [integral_holBand]
    have hz :
        (∑ k ∈ weightSet j, ∑ i : p.H k,
          if 0 < p.a (p.hol k i) then
            Y ^ (2 * p.a (p.hol k i)) * ‖packet B S c 0 (p.hol k i)‖ ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨hl, _⟩ := Finset.mem_Ico.mp hk
      have hp : 0 < (2 : ℕ) ^ (2 * j) := by positivity
      have hk' : 2 ≤ k := by omega
      simp [(p.holData k hk' i).2]
    rw [hz]
  have hord : ExcBound (maassBand (fun i : p.shell j => p.ord i)) B p.a Y S c 0 := by
    refine ⟨integrable_maassBand _ _, ?_⟩
    rw [integral_maassBand]
    have hz :
        (∑ i : p.shell j,
          if 0 < p.a (p.ord i) then
            Y ^ (2 * p.a (p.ord i)) * ‖packet B S c 0 (p.ord i)‖ ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [(p.ordData i).2]
    rw [hz]
  have hexc : ExcBound (if j = 0 then maassBand p.exc else 0) B p.a Y S c
      (if j = 0 then weightedExceptionalCost N ε Y S (fun n => conj (c n)) else 0) := by
    split_ifs with hj
    · refine ⟨integrable_maassBand _ _, ?_⟩
      rw [integral_maassBand]
      have hle :
          (∑ i : p.E,
            if 0 < p.a (p.exc i) then
              Y ^ (2 * p.a (p.exc i)) * ‖packet B S c 0 (p.exc i)‖ ^ 2 else 0) ≤
          ∑ i : p.E, Y ^ (2 * p.a (p.exc i)) * ‖amplitude (fun e => B (p.exc e)) S c i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · simp only [packet, pow_zero, one_mul, amplitude, le_rfl]
        · exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)
      exact hle.trans (exceptional_weighted_le_cost d.excOrtho d.excTable (p.exc_rangeQuarter ha) hY hS c)
    · refine ⟨integrable_zero_measure, ?_⟩
      rw [integral_zero_measure]
  have hcont : ExcBound (p.μc j) B p.a Y S c 0 := by
    have ha0 : ∀ᵐ i ∂p.μc j, p.a i = 0 :=
      Filter.Eventually.mono (ae_mono (r7_wave_cut_le p.ν p.u j) p.waveData) fun _ h => h.2
    have hae :
        (fun i => if 0 < p.a i then Y ^ (2 * p.a i) * ‖packet B S c 0 i‖ ^ 2 else 0) =ᵐ[p.μc j]
          fun _ => (0 : ℝ) :=
      ha0.mono fun i hi => by simp [hi]
    refine ⟨(integrable_zero _ _ _).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_zero]
  have htot := ((hhol.add hord).add hexc).add hcont
  change ExcBound (((holBand p.hol j + maassBand (fun i : p.shell j => p.ord i)) +
    if j = 0 then maassBand p.exc else 0) + p.μc j) B p.a Y S c _
  simpa only [zero_add, add_zero] using htot

theorem ae_nonneg_band {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : R8Spectrum Ω) (j : ℕ) :
    ∀ᵐ i ∂(p.μd j + p.μc j), 0 ≤ p.a i := by
  have hdirac {x : Ω} (hx : 0 ≤ p.a x) : ∀ᵐ i ∂Measure.dirac x, 0 ≤ p.a i := by
    change ∀ᵐ i ∂Measure.dirac x, p.a i ∈ Set.Ici (0 : ℝ)
    rw [ae_dirac_iff (p.ma measurableSet_Ici)]
    exact hx
  have hsum {α : Type} (s : Finset α) (μ : α → Measure Ω)
      (h : ∀ k ∈ s, ∀ᵐ i ∂μ k, 0 ≤ p.a i) : ∀ᵐ i ∂(∑ k ∈ s, μ k), 0 ≤ p.a i := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ae_add_measure_iff.mpr ⟨h a (Finset.mem_insert_self _ _),
        ih fun k hk => h k (Finset.mem_insert_of_mem hk)⟩
  have hhol : ∀ᵐ i ∂holBand p.hol j, 0 ≤ p.a i := by
    unfold holBand
    refine hsum (weightSet j) _ fun k hk => hsum Finset.univ _ fun i _ => ?_
    obtain ⟨hl, _⟩ := Finset.mem_Ico.mp hk
    have hp : 0 < (2 : ℕ) ^ (2 * j) := by positivity
    have hk' : 2 ≤ k := by omega
    exact hdirac (by rw [(p.holData k hk' i).2])
  have hord : ∀ᵐ i ∂maassBand (fun i : p.shell j => p.ord i), 0 ≤ p.a i := by
    unfold maassBand
    exact hsum Finset.univ _ fun i _ => hdirac (by rw [(p.ordData i).2])
  have hexc : ∀ᵐ i ∂(if j = 0 then maassBand p.exc else 0), 0 ≤ p.a i := by
    split_ifs
    · unfold maassBand
      exact hsum Finset.univ _ fun i _ => hdirac (p.excData i).2.2
    · simp
  have hcont : ∀ᵐ i ∂p.μc j, 0 ≤ p.a i :=
    Filter.Eventually.mono (ae_mono (r7_wave_cut_le p.ν p.u j) p.waveData) fun _ h => by rw [h.2]
  unfold R8Spectrum.μd
  exact ae_add_measure_iff.mpr
    ⟨ae_add_measure_iff.mpr ⟨ae_add_measure_iff.mpr ⟨hhol, hord⟩, hexc⟩, hcont⟩

end BandLemmas

set_option maxHeartbeats 1400000 in
/-- `Y^(2σ)`-weighted Kuznetsov trace resolution (Selberg `σ ≤ 1/4`, `comm_closure = 1`):
identical to `R15Spec.resolution`, additionally returning `WeightedSide`, `ExceptionalSide`,
and a.e. nonnegativity of `P.a`. -/
theorem weighted_resolution :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r s : ℕ, Odd r → Odd s → r.Coprime s →
      ∀ ε : ℤ, |ε| = 1 → ∀ [NeZero (r * s)],
        ∃ P : R7Resolution r s ε A 1,
          let _ := P.mΩ
          (∀ i, P.a i ≤ 1 / 4) ∧
          (∀ j, ∀ᵐ i ∂(P.μd j + P.μc j), 0 ≤ P.a i) ∧
          R15Spec.Resolved P ∧
          WeightedSide (r * s) 1 (fun j => P.μd j + P.μc j) P.B P.a ∧
          WeightedSide (r * s) ε (fun j => P.μd j + P.μc j) P.B' P.a ∧
          ExceptionalSide (r * s) 1 (fun j => P.μd j + P.μc j) P.B P.a ∧
          ExceptionalSide (r * s) ε (fun j => P.μd j + P.μc j) P.B' P.a := by
  obtain ⟨B₀, hB₀, hb⟩ := r7_bessel_bounds
  obtain ⟨A, hA, haB⟩ := r7_kernel_apply hB₀ hb
  refine ⟨A, zero_le_one.trans hA, ?_⟩
  intro r s hr hs hc ε he h0
  obtain ⟨b, d, hr', hw, V, hV⟩ := R14.wave_resolution r s hr hs hc
  let M := V.maass hr hs
  let D := M.system hr hs he
  have hP := M.pair hr hs he
  have hAx : ∀ k, R12SpecDecay k → R13.Coefficients D k :=
    fun _ hk => R13Spec.waves V hr hs he hk
  have hh : R11Horizontal D hr.pos := by
    intro P hp m n hm hn
    have hK := R13.restore D P hP (hV ε he)
      (R13.mass_of_coefficients D hP hAx P hp) (hAx _ (r12_spec_decay P ε))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h := R12.Pretrace.scaled_eq D _ (r11_kcont P ε) hP hK hm hn hu
    exact (D.projection P he hm hn hu).symm.trans (h.symm.trans
      (R12.scaled_orbit hr.pos (s := s) (b := M.b) (d := M.d)
        (by simpa using M.hw) P hp ε hm hn hu))
  let _ := D.mΩ
  let _ := D.mS
  have hgp : D.w.PairInput GreenPair := fun b' d' => PhysicalPair.greenPair (hP b' d')
  let a := D.w.incoming (D.w.family hgp)
  let j := D.e.joint he
  obtain ⟨t, hm⟩ := a.channels.modes he j a.modes
  obtain ⟨⟨wL⟩, ⟨wR⟩⟩ := a.synthesis he (D.w.plancherel hgp)
  have hD : ε ≠ 0 := by intro h; simp [h] at he
  have haQ : ∀ i, D.p.a i ≤ 1 / 4 := V.spectrum_quarter hr hs
  let cl : R7Classical r s ε :=
    D.p.classicalQuarter haQ hm j.d (j.right he) one_ne_zero hD wL wR
      ((hh.common hs.pos hc he).formulaQuarter he j haQ wL wR D.w.q
        (fun h => D.e.complete_petersson he (M.complete hr hs he)))
  refine ⟨cl.convert (hr.mul hs) haB, haQ,
    fun l => ae_nonneg_band D.p l,
    ⟨fun l _ hS c => R15Spec.band j.d wL haQ l hS c,
     fun l _ hS c => R15Spec.band (j.right he) wR haQ l hS c⟩,
    fun Y hY l _ hS c => weighted_band j.d wL haQ hY l hS c,
    fun Y hY l _ hS c => weighted_band (j.right he) wR haQ hY l hS c,
    fun Y hY l _ hS c => exceptional_band_only j.d haQ hY l hS c,
    fun Y hY l _ hS c => exceptional_band_only (j.right he) haQ hY l hS c⟩

end Bfi47Spec.Weighted
end
