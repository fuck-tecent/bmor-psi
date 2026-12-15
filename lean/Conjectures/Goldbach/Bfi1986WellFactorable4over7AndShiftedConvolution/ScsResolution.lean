import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WeightedTrace

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Split-channel weighted Kuznetsov resolution (`ScsResolution`).

Refines `Bfi47Spec.Weighted.weighted_resolution` by exposing the three disjoint spectral
channel measures `μ_hol`, `μ_reg`, `μ_exc` (`P.μd j + P.μc j = μ_hol j + μ_reg j + μ_exc j`)
with:
- Exact pointwise kernel formulas on each channel (in particular `P.K i = 0` a.e. on `μ_hol j`
  when `ε = -1`, and pure `r7BesselK (t : ℂ)` on `μ_reg j` when `ε = -1`!),
- Separate `L²` spectral bounds on `μ_hol j`, `μ_reg j` (pure `R15Spec.ordinaryCost`, ZERO `holCost`!),
  and `μ_exc 0` (`Y^(2σ)`-weighted `weightedExceptionalCost`),
- Combined with `ScsSingletonWeil` for the singleton `{h}` side and `ScsBesselAnalytic` for the
  Bessel transform!
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Goldbach.Dyadic2k.HighModulus.R8Spectrum
open Goldbach.Dyadic2k.HighModulus.R9MS
open Bfi47Spec.Exc Bfi47Spec.Weighted

/-- Channel-split spectral data attached to a Kuznetsov resolution `P : R7Resolution r s ε A 1`. -/
structure ScsSplitData {r s : ℕ} [NeZero (r * s)] {ε : ℤ} {A : ℝ}
    (P : R7Resolution r s ε A 1) where
  μ_hol : ℕ → @Measure P.Ω P.mΩ
  μ_reg : ℕ → @Measure P.Ω P.mΩ
  μ_exc : ℕ → @Measure P.Ω P.mΩ
  measure_eq : ∀ j, P.μd j + P.μc j = μ_hol j + μ_reg j + μ_exc j
  a_le_quarter : ∀ i, P.a i ≤ 1 / 4
  a_nonneg : let _ := P.mΩ; ∀ j, ∀ᵐ i ∂(P.μd j + P.μc j), 0 ≤ P.a i
  exc_zero : ∀ j, 1 ≤ j → μ_exc j = 0
  hol_kernel : let _ := P.mΩ; ∀ j, ∀ᵐ i ∂μ_hol j,
    P.a i = 0 ∧
      if ε = 1 then ∃ k ∈ weightSet j, ∀ x, P.K i x = starRingEnd ℂ (r7HolKernel k x)
      else ∀ x, P.K i x = 0
  reg_kernel : let _ := P.mΩ; ∀ j, ∀ᵐ i ∂μ_reg j,
    P.a i = 0 ∧
      ((j = 0 ∨ (2 : ℝ) ^ (2 * j) ≤ 4 * |P.u i|) ∧ |P.u i| ≤ 4 * (2 : ℝ) ^ (2 * j)) ∧
      ∀ x, P.K i x = starRingEnd ℂ
        (r7WaveKernel (if ε = 1 then r7BesselJ (P.u i : ℂ) else r7BesselK (P.u i : ℂ)) x)
  exc_kernel : let _ := P.mΩ; ∀ᵐ i ∂μ_exc 0,
    0 ≤ P.a i ∧ P.a i ≤ 1 / 4 ∧
      ∀ x, P.K i x = starRingEnd ℂ
        (r7WaveKernel (if ε = 1 then r7BesselJ ((P.a i : ℂ) * I) else r7BesselK ((P.a i : ℂ) * I)) x)
  hol_bound_L : let _ := P.mΩ; ∀ j {S : Finset ℕ}, (∀ n ∈ S, 0 < n) → ∀ c : ℕ → ℂ,
    Integrable (fun i => ‖packet P.B S c 0 i‖ ^ 2) (μ_hol j) ∧
    (∫ i, ‖packet P.B S c 0 i‖ ^ 2 ∂μ_hol j) ≤
      ∑ k ∈ weightSet j, R15Spec.holCost (r * s) k S (fun n => conj (c n))
  hol_bound_R : let _ := P.mΩ; ∀ j {S : Finset ℕ}, (∀ n ∈ S, 0 < n) → ∀ c : ℕ → ℂ,
    Integrable (fun i => ‖packet P.B' S c 0 i‖ ^ 2) (μ_hol j) ∧
    (∫ i, ‖packet P.B' S c 0 i‖ ^ 2 ∂μ_hol j) ≤
      ∑ k ∈ weightSet j, R15Spec.holCost (r * s) k S (fun n => conj (c n))
  reg_bound_L : let _ := P.mΩ; ∀ j {S : Finset ℕ}, (∀ n ∈ S, 0 < n) → ∀ c : ℕ → ℂ,
    Integrable (fun i => ‖packet P.B S c 0 i‖ ^ 2) (μ_reg j) ∧
    (∫ i, ‖packet P.B S c 0 i‖ ^ 2 ∂μ_reg j) ≤
      R15Spec.ordinaryCost (r * s) 1 (2 ^ (2 * j)) S (fun n => conj (c n)) +
      R15Spec.ordinaryCost (r * s) (-1) (2 ^ (2 * j)) S c
  reg_bound_R : let _ := P.mΩ; ∀ j {S : Finset ℕ}, (∀ n ∈ S, 0 < n) → ∀ c : ℕ → ℂ,
    Integrable (fun i => ‖packet P.B' S c 0 i‖ ^ 2) (μ_reg j) ∧
    (∫ i, ‖packet P.B' S c 0 i‖ ^ 2 ∂μ_reg j) ≤
      R15Spec.ordinaryCost (r * s) ε (2 ^ (2 * j)) S (fun n => conj (c n)) +
      R15Spec.ordinaryCost (r * s) (-ε) (2 ^ (2 * j)) S c
  reg_test_R : let _ := P.mΩ; ∀ j {F : ℝ → ℂ} {a b : ℝ},
    Continuous F → 0 < a → (∀ u ∉ Set.Icc a b, F u = 0) →
    ∀ {S : Finset ℕ}, (∀ n ∈ S, 0 < n) → ∀ c : ℕ → ℂ,
      Integrable (fun i => ‖packet P.B' S c 0 i * R15Spec.transform F (ordinaryK (P.u i))‖ ^ 2) (μ_reg j) ∧
      (∫ i, ‖packet P.B' S c 0 i * R15Spec.transform F (ordinaryK (P.u i))‖ ^ 2 ∂μ_reg j) ≤
        R15Spec.cost (r * s) ε F S (fun n => conj (c n)) + R15Spec.cost (r * s) (-ε) F S c
  exc_bound_L : let _ := P.mΩ; ∀ {Y : ℝ}, 1 ≤ Y → ∀ {S : Finset ℕ}, (∀ n ∈ S, 0 < n) → ∀ c : ℕ → ℂ,
    Integrable (fun i => Y ^ (2 * P.a i) * ‖packet P.B S c 0 i‖ ^ 2) (μ_exc 0) ∧
    (∫ i, Y ^ (2 * P.a i) * ‖packet P.B S c 0 i‖ ^ 2 ∂μ_exc 0) ≤
      weightedExceptionalCost (r * s) 1 Y S (fun n => conj (c n))
  exc_bound_R : let _ := P.mΩ; ∀ {Y : ℝ}, 1 ≤ Y → ∀ {S : Finset ℕ}, (∀ n ∈ S, 0 < n) → ∀ c : ℕ → ℂ,
    Integrable (fun i => Y ^ (2 * P.a i) * ‖packet P.B' S c 0 i‖ ^ 2) (μ_exc 0) ∧
    (∫ i, Y ^ (2 * P.a i) * ‖packet P.B' S c 0 i‖ ^ 2 ∂μ_exc 0) ≤
      weightedExceptionalCost (r * s) ε Y S (fun n => conj (c n))
  weighted_L : let _ := P.mΩ; WeightedSide (r * s) 1 (fun j => P.μd j + P.μc j) P.B P.a
  weighted_R : let _ := P.mΩ; WeightedSide (r * s) ε (fun j => P.μd j + P.μc j) P.B' P.a
  exc_side_L : let _ := P.mΩ; ExceptionalSide (r * s) 1 (fun j => P.μd j + P.μc j) P.B P.a
  exc_side_R : let _ := P.mΩ; ExceptionalSide (r * s) ε (fun j => P.μd j + P.μc j) P.B' P.a

section SplitHelpers

local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.shell k₀) := p₀.shellFintype k₀

private theorem scs_integral_maassBand {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ι : Type*} [Fintype ι] (e : ι → Ω) (g : Ω → ℝ) :
    (∫ i, g i ∂maassBand e) = ∑ i : ι, g (e i) := by
  rw [maassBand, integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

private theorem scs_integrable_maassBand {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ι : Type*} [Fintype ι] (e : ι → Ω) (g : Ω → ℝ) :
    Integrable g (maassBand e) :=
  integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by simp)

private theorem scs_integral_holBand {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)] (e : ∀ k, ι k → Ω) (j : ℕ) (g : Ω → ℝ) :
    (∫ i, g i ∂holBand e j) = ∑ k ∈ weightSet j, ∑ i : ι k, g (e k i) := by
  rw [holBand, integral_finsetSum_measure (fun _ _ =>
    integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by simp))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

private theorem scs_integrable_holBand {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)] (e : ∀ k, ι k → Ω) (j : ℕ) (g : Ω → ℝ) :
    Integrable g (holBand e j) :=
  integrable_finsetSum_measure.mpr fun _ _ =>
    integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by simp)

private theorem scs_hol_bound {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {N : ℕ} [NeZero N] {ε : ℤ} {p : R8Spectrum Ω} {B : Ω → ℕ → ℂ}
    (d : p.Expansion N ε B) (j : ℕ) {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    Integrable (fun i => ‖packet B S c 0 i‖ ^ 2) (holBand p.hol j) ∧
    (∫ i, ‖packet B S c 0 i‖ ^ 2 ∂holBand p.hol j) ≤
      ∑ k ∈ weightSet j, R15Spec.holCost N k S (fun n => conj (c n)) := by
  refine ⟨scs_integrable_holBand p.hol j _, ?_⟩
  rw [scs_integral_holBand]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨hl, _⟩ := Finset.mem_Ico.mp hk
  have hp : 0 < (2 : ℕ) ^ (2 * j) := by positivity
  have hk' : 2 ≤ k := by omega
  have heq : (∑ i : p.H k, ‖packet B S c 0 (p.hol k i)‖ ^ 2) = amplitudeSq (fun i => holCoeff (d.F k i)) S c := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [packet, pow_zero, one_mul, amplitude, d.holTable k hk']
  rw [heq]
  exact R15Spec.hol_weight hk' (d.F k) (d.holOrtho k hk') hS c

private theorem scs_reg_bound {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {N : ℕ} [NeZero N] {ε : ℤ} {p : R8Spectrum Ω} {B : Ω → ℕ → ℂ}
    (d : p.Expansion N ε B) (w : R7Synthesis N (-ε) p.ν p.u B)
    (j : ℕ) {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    Integrable (fun i => ‖packet B S c 0 i‖ ^ 2) (maassBand (fun i : p.shell j => p.ord i) + p.μc j) ∧
    (∫ i, ‖packet B S c 0 i‖ ^ 2 ∂(maassBand (fun i : p.shell j => p.ord i) + p.μc j)) ≤
      R15Spec.ordinaryCost N ε (2 ^ (2 * j)) S (fun n => conj (c n)) +
      R15Spec.ordinaryCost N (-ε) (2 ^ (2 * j)) S c := by
  have hT : 1 ≤ (2 : ℕ) ^ (2 * j) := one_le_pow₀ (by norm_num)
  have hord_int : Integrable (fun i => ‖packet B S c 0 i‖ ^ 2) (maassBand (fun i : p.shell j => p.ord i)) :=
    scs_integrable_maassBand _ _
  have hord_le : (∫ i, ‖packet B S c 0 i‖ ^ 2 ∂maassBand (fun i : p.shell j => p.ord i)) ≤
      R15Spec.ordinaryCost N ε (2 ^ (2 * j)) S (fun n => conj (c n)) := by
    rw [scs_integral_maassBand]
    have heq : (∑ i : p.shell j, ‖packet B S c 0 (p.ord i)‖ ^ 2) =
        amplitudeSq (fun i : p.shell j => B (p.ord i)) S c := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [packet, pow_zero, one_mul, amplitude]
    rw [heq]
    exact R15Spec.ordinary_band (d.ordOrtho _) (fun i => d.ordTable i) hT
      (fun i => by simpa using p.ord_range j i) hS c
  have ht : ∀ᵐ i ∂p.μc j, |p.u i| ≤ 4 * ((2 ^ (2 * j) : ℕ) : ℝ) := by
    simpa [R8Spectrum.μc] using r7_wave_cut_upper p.ν p.mu j
  have hc := R15Spec.continuous_band w (r7_wave_cut_le p.ν p.u j) hT ht hS c
  have hcont_int : Integrable (fun i => ‖packet B S c 0 i‖ ^ 2) (p.μc j) :=
    (memLp_two_iff_integrable_sq_norm hc.1.aestronglyMeasurable).mp hc.1
  refine ⟨hord_int.add_measure hcont_int, ?_⟩
  rw [integral_add_measure hord_int hcont_int]
  exact add_le_add hord_le hc.2

private theorem scs_reg_test {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {N : ℕ} [NeZero N] {ε : ℤ} {p : R8Spectrum Ω} {B : Ω → ℕ → ℂ}
    (d : p.Expansion N ε B) (w : R7Synthesis N (-ε) p.ν p.u B)
    (j : ℕ) {F : ℝ → ℂ} {a b : ℝ} (hF : Continuous F) (ha : 0 < a) (hsupp : ∀ u ∉ Set.Icc a b, F u = 0)
    {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    Integrable (fun i => ‖packet B S c 0 i * R15Spec.transform F (ordinaryK (p.u i))‖ ^ 2)
      (maassBand (fun i : p.shell j => p.ord i) + p.μc j) ∧
    (∫ i, ‖packet B S c 0 i * R15Spec.transform F (ordinaryK (p.u i))‖ ^ 2
        ∂(maassBand (fun i : p.shell j => p.ord i) + p.μc j)) ≤
      R15Spec.cost N ε F S (fun n => conj (c n)) + R15Spec.cost N (-ε) F S c := by
  have hord_int : Integrable (fun i => ‖packet B S c 0 i * R15Spec.transform F (ordinaryK (p.u i))‖ ^ 2)
      (maassBand (fun i : p.shell j => p.ord i)) :=
    scs_integrable_maassBand _ _
  have hord_le : (∫ i, ‖packet B S c 0 i * R15Spec.transform F (ordinaryK (p.u i))‖ ^ 2
        ∂maassBand (fun i : p.shell j => p.ord i)) ≤ R15Spec.cost N ε F S (fun n => conj (c n)) := by
    rw [scs_integral_maassBand]
    have heq : (∑ i : p.shell j, ‖packet B S c 0 (p.ord i) * R15Spec.transform F (ordinaryK (p.u (p.ord i)))‖ ^ 2) =
        ∑ i : p.shell j, ‖amplitude (fun k : p.shell j => B (p.ord k)) S c i *
          R15Spec.transform F (ordinaryK (p.u (p.ord i)))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [packet, pow_zero, one_mul, amplitude]
    rw [heq]
    exact R15Spec.maass_packet (d.ordOrtho _) (fun i => d.ordTable i) hF ha hsupp hS c
  have hct := R15Spec.continuous_test w hF ha hsupp hS c
  have hcont_int : Integrable (fun i => ‖packet B S c 0 i * R15Spec.transform F (ordinaryK (p.u i))‖ ^ 2) (p.μc j) :=
    hct.1.mono_measure (r7_wave_cut_le p.ν p.u j)
  have hcont_le : (∫ i, ‖packet B S c 0 i * R15Spec.transform F (ordinaryK (p.u i))‖ ^ 2 ∂p.μc j) ≤
      R15Spec.cost N (-ε) F S c :=
    (MeasureTheory.integral_mono_measure (r7_wave_cut_le p.ν p.u j)
      (Eventually.of_forall fun _ => sq_nonneg _) hct.1).trans hct.2
  refine ⟨hord_int.add_measure hcont_int, ?_⟩
  rw [integral_add_measure hord_int hcont_int]
  exact add_le_add hord_le hcont_le

private theorem scs_exc_bound {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {N : ℕ} [NeZero N] {ε : ℤ} {p : R8Spectrum Ω} {B : Ω → ℕ → ℂ}
    (d : p.Expansion N ε B) (ha : ∀ i, p.a i ≤ 1 / 4)
    {Y : ℝ} (hY : 1 ≤ Y) {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    Integrable (fun i => Y ^ (2 * p.a i) * ‖packet B S c 0 i‖ ^ 2) (maassBand p.exc) ∧
    (∫ i, Y ^ (2 * p.a i) * ‖packet B S c 0 i‖ ^ 2 ∂maassBand p.exc) ≤
      weightedExceptionalCost N ε Y S (fun n => conj (c n)) := by
  refine ⟨scs_integrable_maassBand _ _, ?_⟩
  rw [scs_integral_maassBand]
  have heq : (∑ i : p.E, Y ^ (2 * p.a (p.exc i)) * ‖packet B S c 0 (p.exc i)‖ ^ 2) =
      ∑ i : p.E, Y ^ (2 * p.a (p.exc i)) * ‖amplitude (fun e => B (p.exc e)) S c i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [packet, pow_zero, one_mul, amplitude]
  rw [heq]
  exact exceptional_weighted_le_cost d.excOrtho d.excTable (p.exc_rangeQuarter ha) hY hS c

end SplitHelpers

private theorem scs_hol_kernel {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : R8Spectrum Ω) (ε : ℤ) (l : ℕ) :
    let _ := p.fH
    ∀ᵐ i ∂holBand p.hol l,
      p.a i = 0 ∧
        if ε = 1 then ∃ k ∈ weightSet l, ∀ x, starRingEnd ℂ (p.K ε i x) = starRingEnd ℂ (r7HolKernel k x)
        else ∀ x, starRingEnd ℂ (p.K ε i x) = 0 := by
  letI : ∀ k, Fintype (p.H k) := p.fH
  unfold holBand
  refine ae_finsetSum_measure_iff.mpr fun k hk => ae_finsetSum_measure_iff.mpr fun i _ => ?_
  rw [ae_dirac_eq]
  refine Filter.eventually_pure.mpr ?_
  obtain ⟨hl_k, _⟩ := Finset.mem_Ico.mp hk
  have hp : 0 < (2 : ℕ) ^ (2 * l) := by positivity
  have hk2 : 2 ≤ k := by omega
  obtain ⟨hw, ha0⟩ := p.holData k hk2 i
  refine ⟨ha0, ?_⟩
  split_ifs with hε1
  · refine ⟨k, hk, fun x => ?_⟩
    unfold R8Spectrum.K
    rw [hw, ite_eq_right (by omega : k ≠ 0), ite_eq_left hε1]
  · intro x
    unfold R8Spectrum.K
    rw [hw, ite_eq_right (by omega : k ≠ 0), ite_eq_right hε1, map_zero]

private theorem scs_reg_kernel {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : R8Spectrum Ω) (ε : ℤ) (l : ℕ) :
    let _ := p.shellFintype
    ∀ᵐ i ∂(maassBand (fun i : p.shell l => p.ord i) + p.μc l),
      p.a i = 0 ∧
        ((l = 0 ∨ (2 : ℝ) ^ (2 * l) ≤ 4 * |p.u i|) ∧ |p.u i| ≤ 4 * (2 : ℝ) ^ (2 * l)) ∧
        ∀ x, starRingEnd ℂ (p.K ε i x) = starRingEnd ℂ
          (r7WaveKernel (if ε = 1 then r7BesselJ (p.u i : ℂ) else r7BesselK (p.u i : ℂ)) x) := by
  letI : ∀ j, Fintype (p.shell j) := p.shellFintype
  refine ae_add_measure_iff.mpr ⟨?_, ?_⟩
  · unfold maassBand
    refine ae_finsetSum_measure_iff.mpr fun i _ => ?_
    rw [ae_dirac_eq]
    refine Filter.eventually_pure.mpr ?_
    obtain ⟨hw, ha0⟩ := p.ordData i
    refine ⟨ha0, r7_window_band i.property, fun x => ?_⟩
    unfold R8Spectrum.K R8Spectrum.order
    rw [hw, ite_eq_left rfl, ha0, Complex.ofReal_zero, zero_mul, add_zero]
  · have hwd := ae_mono (r7_wave_cut_le p.ν p.u l) p.waveData
    have hbd := r7_wave_cut_band p.ν p.mu l
    filter_upwards [hwd, hbd] with i hi hbi
    refine ⟨hi.2, hbi, fun x => ?_⟩
    unfold R8Spectrum.K R8Spectrum.order
    rw [hi.1, ite_eq_left rfl, hi.2, Complex.ofReal_zero, zero_mul, add_zero]

private theorem scs_exc_kernel {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : R8Spectrum Ω) (ε : ℤ) (haQ : ∀ i, p.a i ≤ 1 / 4) :
    let _ := p.fE
    ∀ᵐ i ∂maassBand p.exc,
      0 ≤ p.a i ∧ p.a i ≤ 1 / 4 ∧
        ∀ x, starRingEnd ℂ (p.K ε i x) = starRingEnd ℂ
          (r7WaveKernel (if ε = 1 then r7BesselJ ((p.a i : ℂ) * Complex.I) else r7BesselK ((p.a i : ℂ) * Complex.I)) x) := by
  letI : Fintype p.E := p.fE
  unfold maassBand
  refine ae_finsetSum_measure_iff.mpr fun i _ => ?_
  rw [ae_dirac_eq]
  refine Filter.eventually_pure.mpr ?_
  obtain ⟨hw, hu, ha0⟩ := p.excData i
  refine ⟨ha0, haQ _, fun x => ?_⟩
  unfold R8Spectrum.K R8Spectrum.order
  rw [hw, ite_eq_left rfl, hu, Complex.ofReal_zero, zero_add]

set_option maxHeartbeats 1600000 in
/-- Channel-split weighted Kuznetsov resolution on `Γ₀(r * s)` (Selberg `σ ≤ 1/4`, `comm_closure = 1`). -/
theorem scs_weighted_resolution :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r s : ℕ, Odd r → Odd s → r.Coprime s →
      ∀ ε : ℤ, |ε| = 1 → ∀ [NeZero (r * s)],
        ∃ P : R7Resolution r s ε A 1, Nonempty (ScsSplitData P) := by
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
  letI : MeasurableSpace D.Ω := D.mΩ
  letI : MeasurableSingletonClass D.Ω := D.mS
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
  let P : R7Resolution r s ε A 1 := cl.convert (hr.mul hs) haB
  refine ⟨P, ⟨?_⟩⟩
  letI : MeasurableSpace P.Ω := P.mΩ
  letI : ∀ k, Fintype (D.p.H k) := D.p.fH
  letI : Fintype D.p.E := D.p.fE
  letI : ∀ l, Fintype (D.p.shell l) := D.p.shellFintype
  refine
    { μ_hol := fun l => holBand D.p.hol l
      μ_reg := fun l => maassBand (fun i : D.p.shell l => D.p.ord i) + D.p.μc l
      μ_exc := fun l => if l = 0 then maassBand D.p.exc else 0
      measure_eq := fun l => by
        change ((holBand D.p.hol l + maassBand (fun i : D.p.shell l => D.p.ord i)) +
          (if l = 0 then maassBand D.p.exc else 0)) + D.p.μc l =
          (holBand D.p.hol l + (maassBand (fun i : D.p.shell l => D.p.ord i) + D.p.μc l)) +
          (if l = 0 then maassBand D.p.exc else 0)
        simp only [add_assoc, add_left_comm, add_comm]
      a_le_quarter := haQ
      a_nonneg := fun l => ae_nonneg_band D.p l
      exc_zero := fun l hl => by simp [show l ≠ 0 by omega]
      hol_kernel := fun l => scs_hol_kernel D.p ε l
      reg_kernel := fun l => scs_reg_kernel D.p ε l
      exc_kernel := by rw [ite_eq_left rfl]; exact scs_exc_kernel D.p ε haQ
      hol_bound_L := fun l _ hS c => scs_hol_bound j.d l hS c
      hol_bound_R := fun l _ hS c => scs_hol_bound (j.right he) l hS c
      reg_bound_L := fun l _ hS c => scs_reg_bound j.d wL l hS c
      reg_bound_R := fun l _ hS c => scs_reg_bound (j.right he) wR l hS c
      reg_test_R := fun l _ _ _ hF ha hs _ hS c => scs_reg_test (j.right he) wR l hF ha hs hS c
      exc_bound_L := fun hY _ hS c => by
        rw [ite_eq_left rfl]; exact scs_exc_bound j.d haQ hY hS c
      exc_bound_R := fun hY _ hS c => by
        rw [ite_eq_left rfl]; exact scs_exc_bound (j.right he) haQ hY hS c
      weighted_L := fun Y hY l _ hS c => weighted_band j.d wL haQ hY l hS c
      weighted_R := fun Y hY l _ hS c => weighted_band (j.right he) wR haQ hY l hS c
      exc_side_L := fun Y hY l _ hS c => exceptional_band_only j.d haQ hY l hS c
      exc_side_R := fun Y hY l _ hS c => exceptional_band_only (j.right he) haQ hY l hS c }

end Bfi47Scs
