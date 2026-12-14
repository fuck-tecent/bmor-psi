import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart016
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart017
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart018
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart019

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.Arithmetic.PrimeReciprocalLogScale

namespace MathlibNt.SieveTheory.PrimeReciprocalLogScale

open Filter Real Finset

open scoped Topology

noncomputable def rpowFloor (N : ℕ) (a : ℝ) : ℕ :=
  Nat.floor ((N : ℝ) ^ a)

noncomputable def primeReciprocalLogInterval (N : ℕ) (a b : ℝ) : ℝ :=
  ((Finset.range (rpowFloor N b + 1)).filter fun p : ℕ =>
    p.Prime ∧ (N : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) ^ b).sum
      (fun p => 1 / (p : ℝ))

theorem tendsto_rpowFloor_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => rpowFloor N a) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)

theorem eventually_two_le_rpowFloor {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ rpowFloor N a :=
  (tendsto_rpowFloor_atTop ha).eventually (eventually_ge_atTop 2)

theorem tendsto_rpowFloor_div_rpow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => (rpowFloor N a : ℝ) / ((N : ℝ) ^ a))
      atTop (nhds 1) := by
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hlower : Tendsto (fun N : ℕ => 1 - 1 / ((N : ℝ) ^ a))
      atTop (nhds 1) := by
    simpa using (hpow.const_div_atTop 1).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [hpow.eventually (eventually_gt_atTop 0)] with N hpos
    have hfloorlt : ((N : ℝ) ^ a) < (rpowFloor N a : ℝ) + 1 := by
      exact_mod_cast Nat.lt_floor_add_one ((N : ℝ) ^ a)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos]
    simpa only [one_mul] using le_of_lt hfloorlt
  · filter_upwards [hpow.eventually (eventually_gt_atTop 0)] with N hpos
    rw [div_le_one hpos]
    exact Nat.floor_le (le_of_lt hpos)

theorem tendsto_log_rpowFloor_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => Real.log (rpowFloor N a : ℝ)) atTop atTop := by
  exact Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_rpowFloor_atTop ha))

theorem tendsto_log_rpowFloor_sub_log_rpow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ =>
      Real.log (rpowFloor N a : ℝ) - Real.log ((N : ℝ) ^ a))
      atTop (nhds 0) := by
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have h := (tendsto_rpowFloor_div_rpow ha).log one_ne_zero
  simpa only [Real.log_one] using h.congr' (by
    filter_upwards [eventually_two_le_rpowFloor ha,
      hpow.eventually (eventually_gt_atTop 0)] with N hfloor hpowPos
    rw [Real.log_div (by positivity) (ne_of_gt hpowPos)])

theorem tendsto_log_log_rpowFloor_sub {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ =>
      Real.log (Real.log (rpowFloor N a : ℝ)) -
        (Real.log a + Real.log (Real.log (N : ℝ)))) atTop (nhds 0) := by
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hlogpow : Tendsto (fun N : ℕ => Real.log ((N : ℝ) ^ a))
      atTop atTop :=
    Real.tendsto_log_atTop.comp hpow
  have hsmallRatio : Tendsto (fun N : ℕ =>
      (Real.log (rpowFloor N a : ℝ) - Real.log ((N : ℝ) ^ a)) /
        Real.log ((N : ℝ) ^ a)) atTop (nhds 0) :=
    (tendsto_log_rpowFloor_sub_log_rpow ha).div_atTop hlogpow
  have hden : ∀ᶠ N : ℕ in atTop, Real.log ((N : ℝ) ^ a) ≠ 0 := by
    filter_upwards [hlogpow.eventually (eventually_gt_atTop 0)] with N hN
    exact ne_of_gt hN
  have hlogRatio : Tendsto (fun N : ℕ =>
      Real.log (rpowFloor N a : ℝ) / Real.log ((N : ℝ) ^ a))
      atTop (nhds 1) := by
    simpa only [zero_add] using (hsmallRatio.add_const 1).congr' (by
      filter_upwards [hden] with N hN
      field_simp [hN]
      ring)
  have hloglogRatio := hlogRatio.log one_ne_zero
  simpa only [Real.log_one] using hloglogRatio.congr' (by
    filter_upwards [eventually_two_le_rpowFloor ha,
      hlogpow.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop (1 : ℕ)] with N hfloor hlogpowPos hN
    have hNpos : (0 : ℝ) < N := by
      exact_mod_cast Nat.zero_lt_of_lt hN
    have hlogNpos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast hN)
    have hlogfloorPos : 0 < Real.log (rpowFloor N a : ℝ) :=
      Real.log_pos (by
        exact_mod_cast lt_of_lt_of_le Nat.one_lt_two hfloor)
    rw [Real.log_div (ne_of_gt hlogfloorPos) (ne_of_gt hlogpowPos)]
    congr 1
    rw [Real.log_rpow hNpos,
      Real.log_mul (ne_of_gt ha) (ne_of_gt hlogNpos)])

theorem primeReciprocalLogInterval_eq_sub (N : ℕ) {a b : ℝ}
    (hN : 1 ≤ N) (hab : a ≤ b) :
    primeReciprocalLogInterval N a b =
      MertensTheorem.primeReciprocalSum (rpowFloor N b) -
      MertensTheorem.primeReciprocalSum (rpowFloor N a) := by
  let upper := (Finset.range (rpowFloor N b + 1)).filter Nat.Prime
  let lower := (Finset.range (rpowFloor N a + 1)).filter Nat.Prime
  have hbase : (1 : ℝ) ≤ N := by
    exact_mod_cast hN
  have hpows : (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
    Real.rpow_le_rpow_of_exponent_le hbase hab
  have hfloors : rpowFloor N a ≤ rpowFloor N b :=
    Nat.floor_mono hpows
  have hsub : lower ⊆ upper := by
    intro p hp
    simp only [lower, upper, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 (Nat.add_le_add_right hfloors 1), hp.2⟩
  change (∑ p ∈ (Finset.range (rpowFloor N b + 1)).filter (fun p : ℕ =>
      p.Prime ∧ (N : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) ^ b),
        1 / (p : ℝ)) =
    (∑ p ∈ upper, 1 / (p : ℝ)) - ∑ p ∈ lower, 1 / (p : ℝ)
  rw [← Finset.sum_sdiff_eq_sub hsub]
  apply Finset.sum_congr
  · ext p
    simp only [upper, lower, Finset.mem_filter, Finset.mem_range,
      Finset.mem_sdiff, Nat.lt_add_one_iff]
    have hpa : 0 ≤ (N : ℝ) ^ a :=
      Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hpb : 0 ≤ (N : ℝ) ^ b :=
      Real.rpow_nonneg (Nat.cast_nonneg N) _

    simp only [rpowFloor, Nat.le_floor_iff hpa, Nat.le_floor_iff hpb]
    by_cases hprime : p.Prime <;>
      simp [hprime, not_le, and_comm]
  · intro p hp
    rfl

private theorem wu147_tendsto_mertens_error_rpowFloor {a B C : ℝ} (ha : 0 < a)
    (hM : ∀ x : ℕ, 2 ≤ x →
      |MertensTheorem.primeReciprocalSum x -
          (Real.log (Real.log x) + B)| ≤ C / Real.log x) :
    Tendsto (fun N : ℕ =>
      MertensTheorem.primeReciprocalSum (rpowFloor N a) -
        (Real.log (Real.log (rpowFloor N a)) + B)) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Tendsto
      (fun N : ℕ => C / Real.log (rpowFloor N a : ℝ))
      atTop (nhds 0) :=
    (tendsto_log_rpowFloor_atTop ha).const_div_atTop C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun N => norm_nonneg _) ?_
  filter_upwards [eventually_two_le_rpowFloor ha] with N hN
  simpa only [Real.norm_eq_abs] using hM (rpowFloor N a) hN

private theorem wu147_tendsto_mertens_prefix_normalized {a B C : ℝ} (ha : 0 < a)
    (hM : ∀ x : ℕ, 2 ≤ x →
      |MertensTheorem.primeReciprocalSum x -
          (Real.log (Real.log x) + B)| ≤ C / Real.log x) :
    Tendsto (fun N : ℕ =>
      MertensTheorem.primeReciprocalSum (rpowFloor N a) -
        (Real.log a + Real.log (Real.log (N : ℝ)) + B))
      atTop (nhds 0) := by
  have h := (wu147_tendsto_mertens_error_rpowFloor ha hM).add
    (tendsto_log_log_rpowFloor_sub ha)
  convert h using 1
  · funext N
    ring
  · ring_nf

theorem tendsto_primeReciprocalLogInterval {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    Tendsto (fun N : ℕ => primeReciprocalLogInterval N a b)
      atTop (nhds (Real.log (b / a))) := by
  obtain ⟨B, C, hM⟩ := MertensTheorem.mertens_second_theorem
  have hb : 0 < b := lt_trans ha hab
  have haLimit := wu147_tendsto_mertens_prefix_normalized ha hM
  have hbLimit := wu147_tendsto_mertens_prefix_normalized hb hM
  have hdiff : Tendsto (fun N : ℕ =>
      MertensTheorem.primeReciprocalSum (rpowFloor N b) -
        MertensTheorem.primeReciprocalSum (rpowFloor N a))
      atTop (nhds (Real.log b - Real.log a)) := by
    have h := (hbLimit.sub haLimit).add_const (Real.log b - Real.log a)
    convert h using 1
    · funext N
      ring
    · ring_nf
  rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha)]
  apply hdiff.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact (primeReciprocalLogInterval_eq_sub N hN (le_of_lt hab)).symm

end MathlibNt.SieveTheory.PrimeReciprocalLogScale

end

section

-- Source: MathlibNt.SieveTheory.Arithmetic.PrimeReciprocalLogRectangle

namespace MathlibNt.SieveTheory.PrimeReciprocalLogRectangle

open Filter Real Finset

open scoped Topology

open PrimeReciprocalLogScale

noncomputable def primeReciprocalLogRectangle
    (N : ℕ) (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  ((Finset.range (rpowFloor N a₁ + 1)).filter fun p₁ : ℕ =>
    p₁.Prime ∧ (N : ℝ) ^ a₀ < (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ (N : ℝ) ^ a₁).sum fun p₁ =>
      ((Finset.range (rpowFloor N b₁ + 1)).filter fun p₂ : ℕ =>
        p₂.Prime ∧ (N : ℝ) ^ b₀ < (p₂ : ℝ) ∧ (p₂ : ℝ) ≤ (N : ℝ) ^ b₁).sum fun p₂ =>
          1 / ((p₁ : ℝ) * (p₂ : ℝ))

noncomputable def logarithmicRectangleMass (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  Real.log (a₁ / a₀) * Real.log (b₁ / b₀)

theorem primeReciprocalLogRectangle_eq_mul (N : ℕ) (a₀ a₁ b₀ b₁ : ℝ) :
    primeReciprocalLogRectangle N a₀ a₁ b₀ b₁ =
      primeReciprocalLogInterval N a₀ a₁ *
        primeReciprocalLogInterval N b₀ b₁ := by
  unfold primeReciprocalLogRectangle primeReciprocalLogInterval
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p₁ hp₁
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p₂ hp₂
  simp only [one_div, mul_inv]

theorem tendsto_primeReciprocalLogRectangle {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : 0 < a₀) (ha : a₀ < a₁) (hb₀ : 0 < b₀) (hb : b₀ < b₁) :
    Tendsto (fun N : ℕ => primeReciprocalLogRectangle N a₀ a₁ b₀ b₁) atTop
      (nhds (logarithmicRectangleMass a₀ a₁ b₀ b₁)) := by
  simpa only [primeReciprocalLogRectangle_eq_mul, logarithmicRectangleMass] using
    (tendsto_primeReciprocalLogInterval ha₀ ha).mul
      (tendsto_primeReciprocalLogInterval hb₀ hb)

variable {ι : Type*}

theorem tendsto_weighted_sum_primeReciprocalLogRectangle
    (s : Finset ι) (c a₀ a₁ b₀ b₁ : ι → ℝ)
    (ha₀ : ∀ i ∈ s, 0 < a₀ i) (ha : ∀ i ∈ s, a₀ i < a₁ i)
    (hb₀ : ∀ i ∈ s, 0 < b₀ i) (hb : ∀ i ∈ s, b₀ i < b₁ i) :
    Tendsto
      (fun N : ℕ => ∑ i ∈ s, c i *
        primeReciprocalLogRectangle N (a₀ i) (a₁ i) (b₀ i) (b₁ i))
      atTop
      (nhds (∑ i ∈ s, c i *
        logarithmicRectangleMass (a₀ i) (a₁ i) (b₀ i) (b₁ i))) := by
  refine tendsto_finsetSum s ?_
  intro i hi
  exact (tendsto_primeReciprocalLogRectangle
    (ha₀ i hi) (ha i hi) (hb₀ i hi) (hb i hi)).const_mul (c i)

end MathlibNt.SieveTheory.PrimeReciprocalLogRectangle

end

section

-- Source: MathlibNt.SieveTheory.Liu.PrimePairs.LiuLogCoordinates

open MeasureTheory Set

open scoped Interval

namespace MathlibNt.SieveTheory.LiuWeight

noncomputable section

open PrimeReciprocalLogRectangle

def liuLogDensity (x : ℝ × ℝ) : ℝ := 1 / (x.1 * x.2)

theorem logarithmicRectangleMass_eq_setIntegral
    {a₀ a₁ b₀ b₁ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ < a₁)
    (hb₀ : 0 < b₀) (hb : b₀ < b₁) :
    logarithmicRectangleMass a₀ a₁ b₀ b₁ =
      ∫ x in Ioc a₀ a₁ ×ˢ Ioc b₀ b₁, liuLogDensity x := by
  have ha₁ : 0 < a₁ := ha₀.trans ha
  have hb₁ : 0 < b₁ := hb₀.trans hb
  change logarithmicRectangleMass a₀ a₁ b₀ b₁ =
    ∫ x in Ioc a₀ a₁ ×ˢ Ioc b₀ b₁, 1 / (x.1 * x.2)
  have hfactor :
      (∫ x in Ioc a₀ a₁ ×ˢ Ioc b₀ b₁, 1 / (x.1 * x.2)) =
        ∫ x in Ioc a₀ a₁ ×ˢ Ioc b₀ b₁, (1 / x.1) * (1 / x.2) := by
    apply MeasureTheory.setIntegral_congr_fun
      (measurableSet_Ioc.prod measurableSet_Ioc)
    intro x hx
    simpa only [one_div] using (mul_inv x.1 x.2)
  rw [hfactor]
  rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ,
    MeasureTheory.setIntegral_prod_mul
    (fun α : ℝ => 1 / α) (fun β : ℝ => 1 / β)]
  rw [← intervalIntegral.integral_of_le ha.le,
    ← intervalIntegral.integral_of_le hb.le]
  have hia : (∫ α in a₀..a₁, 1 / α) = Real.log (a₁ / a₀) := by
    simpa only [one_div] using integral_inv_of_pos ha₀ ha₁
  have hib : (∫ β in b₀..b₁, 1 / β) = Real.log (b₁ / b₀) := by
    simpa only [one_div] using integral_inv_of_pos hb₀ hb₁
  rw [hia, hib]
  rfl

lemma integrable_indicator_of_integrableOn {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (hf : IntegrableOn f s) :
    Integrable (s.indicator f) := by
  exact hf.integrable_indicator hs

end

end MathlibNt.SieveTheory.LiuWeight

namespace MathlibNt.SieveTheory.LiuWeight

open MeasureTheory Set

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: MathlibNt.SieveTheory.Liu.PrimePairs.LiuPrimePairLogKernel

open scoped BigOperators

namespace MathlibNt.SieveTheory.LiuWeight

open Finset

open PrimeReciprocalLogScale PrimeReciprocalLogRectangle

noncomputable def primeLogExponent (N p : ℕ) : ℝ :=
  Real.log (p : ℝ) / Real.log (N : ℝ)

def LiuPairInLogRectangle
    (N : ℕ) (a₀ a₁ b₀ b₁ : ℝ) (p : ℕ × ℕ) : Prop :=
  a₀ < primeLogExponent N p.1 ∧ primeLogExponent N p.1 ≤ a₁ ∧
    b₀ < primeLogExponent N p.2 ∧ primeLogExponent N p.2 ≤ b₁

theorem primeLogExponent_mem_interval_iff {N p : ℕ} (hN : 1 < N) (hp : 0 < p)
    (a₀ a₁ : ℝ) :
    (a₀ < primeLogExponent N p ∧ primeLogExponent N p ≤ a₁) ↔
      ((N : ℝ) ^ a₀ < (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) ^ a₁) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hpReal : (0 : ℝ) < p := by exact_mod_cast hp
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast hN)
  have hlower : a₀ < primeLogExponent N p ↔ (N : ℝ) ^ a₀ < (p : ℝ) := by
    rw [primeLogExponent, lt_div_iff₀ hlogN, Real.rpow_def_of_pos hNpos,
      ← Real.exp_log hpReal, Real.exp_lt_exp]
    simp only [Real.log_exp, mul_comm]
  have hupper : primeLogExponent N p ≤ a₁ ↔ (p : ℝ) ≤ (N : ℝ) ^ a₁ := by
    rw [primeLogExponent, div_le_iff₀ hlogN, Real.rpow_def_of_pos hNpos,
      ← Real.exp_log hpReal, Real.exp_le_exp]
    simp only [Real.log_exp, mul_comm]
  exact and_congr hlower hupper

noncomputable def primeLogRectanglePairs
    (N : ℕ) (a₀ a₁ b₀ b₁ : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.range (rpowFloor N a₁ + 1)).filter fun p₁ : ℕ =>
      p₁.Prime ∧ (N : ℝ) ^ a₀ < (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ (N : ℝ) ^ a₁) ×ˢ
    ((Finset.range (rpowFloor N b₁ + 1)).filter fun p₂ : ℕ =>
      p₂.Prime ∧ (N : ℝ) ^ b₀ < (p₂ : ℝ) ∧ (p₂ : ℝ) ≤ (N : ℝ) ^ b₁)

theorem sum_primeLogRectanglePairs_eq_primeReciprocalLogRectangle
    (N : ℕ) (a₀ a₁ b₀ b₁ : ℝ) :
    (∑ p ∈ primeLogRectanglePairs N a₀ a₁ b₀ b₁,
      1 / ((p.1 : ℝ) * p.2)) =
        primeReciprocalLogRectangle N a₀ a₁ b₀ b₁ := by
  unfold primeLogRectanglePairs primeReciprocalLogRectangle
  rw [Finset.sum_product]

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: MathlibNt.SieveTheory.Liu.PrimePairs.LiuPrimePairLogGrid

open scoped BigOperators Topology

namespace MathlibNt.SieveTheory.LiuWeight

open Filter Finset

open PrimeReciprocalLogRectangle

lemma exists_nat_cell (n : ℕ) {x a d : ℝ}
    (hd : 0 < d) (hx : a < x) (hxu : x ≤ a + (n : ℝ) * d) :
    ∃ i : ℕ, i < n ∧ a + (i : ℝ) * d < x ∧
      x ≤ a + ((i + 1 : ℕ) : ℝ) * d := by
  let t : ℝ := (x - a) / d
  let k : ℕ := Nat.ceil t
  have htpos : 0 < t := by
    dsimp [t]
    exact div_pos (sub_pos.mpr hx) hd
  have htupper : t ≤ (n : ℝ) := by
    dsimp [t]
    rw [div_le_iff₀ hd]
    linarith
  have hkpos : 0 < k := Nat.ceil_pos.mpr htpos
  have hkle : k ≤ n := Nat.ceil_le.mpr htupper
  have hkcell : ((k - 1 : ℕ) : ℝ) < t ∧ t ≤ (k : ℝ) :=
    (Nat.ceil_eq_iff (Nat.ne_of_gt hkpos)).mp rfl
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · dsimp [t] at hkcell
    rw [lt_div_iff₀ hd] at hkcell
    linarith
  · dsimp [t] at hkcell
    rw [div_le_iff₀ hd] at hkcell
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    linarith

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticPolyaVinogradovExplicit

open Complex Finset ZMod

open scoped BigOperators Real

open DirichletLAbelWeightVariation

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

omit [NeZero q] in

private lemma wu23_inv_zero_eq_zero {χ : DirichletCharacter ℂ q} (hq : 1 < q) :
    χ⁻¹ (0 : ZMod q) = 0 := by
  let hq' : Fact (1 < q) := ⟨hq⟩
  let := hq'
  simpa using (MulChar.map_nonunit χ⁻¹ (a := (0 : ZMod q)) not_isUnit_zero)

private lemma wu23_stdAddChar_mul_natCast_eq_pow (j : ZMod q) (n : ℕ) :
    stdAddChar (j * (n : ZMod q)) = stdAddChar j ^ n := by
  rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

omit [NeZero q] in

private lemma wu23_natCast_ne_zero_of_lt {n : ℕ} (hn1 : 1 ≤ n) (hnq : n < q) :
    (n : ZMod q) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  have : n = 0 := by simpa [ZMod.val_natCast_of_lt hnq] using hval
  omega

private lemma wu23_stdAddChar_natCast_ne_one {n : ℕ} (hn1 : 1 ≤ n) (hnq : n < q) :
    stdAddChar (n : ZMod q) ≠ 1 := by
  intro h
  apply wu23_natCast_ne_zero_of_lt (q := q) hn1 hnq
  apply ZMod.injective_stdAddChar
  simpa using h

private lemma wu23_norm_stdAddChar_natCast_sub_one_eq {n : ℕ} :
    ‖stdAddChar (n : ZMod q) - 1‖ = ‖2 * Real.sin (π * (n : ℝ) / q)‖ := by
  have hcoe : stdAddChar (n : ZMod q) =
      Complex.exp (2 * π * I * ((n : ℤ) : ℂ) / (q : ℂ)) := by
    simpa using (ZMod.stdAddChar_coe (N := q) (n : ℤ))
  rw [hcoe]
  have harg : (2 * π * I * ((n : ℤ) : ℂ) / (q : ℂ)) =
      I * (((2 * π * (n : ℝ)) / q : ℝ) : ℂ) := by
    norm_num [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  rw [harg, Complex.norm_exp_I_mul_ofReal_sub_one,
    show ((2 * π * (n : ℝ)) / q) / 2 = π * (n : ℝ) / q by ring]

private lemma wu23_four_mul_min_div_q_le_norm_stdAddChar_natCast_sub_one
    {n : ℕ} (hn1 : 1 ≤ n) (hnq : n < q) :
    4 * (min n (q - n) : ℝ) / q ≤ ‖stdAddChar (n : ZMod q) - 1‖ := by
  let x : ℝ := π * (n : ℝ) / q
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hnp : 0 < n := Nat.succ_le_iff.mp hn1
  have hqnp : 0 < q - n := Nat.sub_pos_of_lt hnq
  have hden :
      ‖stdAddChar (n : ZMod q) - 1‖ = ‖2 * Real.sin x‖ := by
    simpa [x, mul_assoc, div_eq_mul_inv] using
      wu23_norm_stdAddChar_natCast_sub_one_eq (q := q) (n := n)
  by_cases hhalf : n ≤ q - n
  · have hmin : min n (q - n) = n := Nat.min_eq_left hhalf
    have hx0 : 0 ≤ x := by positivity
    have hxle : x ≤ π / 2 := by
      have hfrac : (n : ℝ) / q ≤ (1 : ℝ) / 2 := by
        have htwo : 2 * n ≤ q := by omega
        have htwoR : (2 : ℝ) * n ≤ q := by exact_mod_cast htwo
        rw [div_le_iff₀ hqpos]
        nlinarith
      have hfracπ := mul_le_mul_of_nonneg_left hfrac Real.pi_pos.le
      simpa [x, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hfracπ
    have hjordan := Real.mul_le_sin hx0 hxle
    have hsin0 : 0 ≤ Real.sin x := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi hx0
      linarith [hxle, Real.pi_pos]
    have hhalfNatR : (n : ℝ) ≤ ((q - n : ℕ) : ℝ) := by exact_mod_cast hhalf
    have hhalfR : (n : ℝ) ≤ q - n := by
      simpa [Nat.cast_sub hnq.le] using hhalfNatR
    rw [hden, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hsin0),
      min_eq_left hhalfR]
    have h2j' := mul_le_mul_of_nonneg_left hjordan (show (0 : ℝ) ≤ 2 by norm_num)
    dsimp [x] at h2j' ⊢
    field_simp [Real.pi_ne_zero, ne_of_gt hqpos] at h2j'
    ring_nf at h2j'
    have h2j'' : 2 * (n : ℝ) ≤ q * Real.sin (π * (n : ℝ) / q) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h2j'
    rw [div_le_iff₀ hqpos]
    nlinarith
  · have hhalf' : q - n ≤ n := le_of_not_ge hhalf
    have hmin : min n (q - n) = q - n := Nat.min_eq_right hhalf'
    let y : ℝ := π * ((q - n : ℕ) : ℝ) / q
    have hy0 : 0 ≤ y := by positivity
    have hyle : y ≤ π / 2 := by
      have hfrac : ((q - n : ℕ) : ℝ) / q ≤ (1 : ℝ) / 2 := by
        have htwo : 2 * (q - n) ≤ q := by omega
        have htwoR : (2 : ℝ) * ((q - n : ℕ) : ℝ) ≤ q := by exact_mod_cast htwo
        rw [div_le_iff₀ hqpos]
        nlinarith
      have hfracπ := mul_le_mul_of_nonneg_left hfrac Real.pi_pos.le
      simpa [y, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hfracπ
    have hjordan := Real.mul_le_sin hy0 hyle
    have hsin0 : 0 ≤ Real.sin y := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi hy0
      linarith [hyle, Real.pi_pos]
    have hxy' : x + y = π := by
      dsimp [x, y]
      field_simp [show (q : ℝ) ≠ 0 by exact_mod_cast NeZero.ne q]
      have hsum : (n : ℝ) + ((q - n : ℕ) : ℝ) = q := by
        exact_mod_cast Nat.add_sub_of_le hnq.le
      nlinarith
    have hxy : x = π - y := by linarith
    have hhalfNatR : (((q - n : ℕ) : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hhalf'
    have hhalfR : q - n ≤ (n : ℝ) := by
      simpa [Nat.cast_sub hnq.le] using hhalfNatR
    rw [hden, Real.norm_eq_abs, hxy, Real.sin_pi_sub,
      abs_of_nonneg (mul_nonneg (by positivity) hsin0), min_eq_right hhalfR]
    have h2j' := mul_le_mul_of_nonneg_left hjordan (show (0 : ℝ) ≤ 2 by norm_num)
    dsimp [y] at h2j' ⊢
    field_simp [Real.pi_ne_zero, ne_of_gt hqpos] at h2j'
    ring_nf at h2j'
    have h2j'' : 2 * ((q - n : ℕ) : ℝ) ≤ q * Real.sin (π * ((q - n : ℕ) : ℝ) / q) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h2j'
    have h2j''' : 2 * (q - n) ≤ q * Real.sin (π * ((q - n : ℕ) : ℝ) / q) := by
      simpa [Nat.cast_sub hnq.le] using h2j''
    rw [div_le_iff₀ hqpos]
    nlinarith

private lemma wu23_norm_sum_range_stdAddChar_natCast_le_q_div_min
    (M n : ℕ) (hn1 : 1 ≤ n) (hnq : n < q) :
    ‖∑ m ∈ range M, stdAddChar ((n : ZMod q) * (m : ZMod q))‖ ≤
      (q : ℝ) / min n (q - n) := by
  let z : ℂ := stdAddChar (n : ZMod q)
  have hzne : z ≠ 1 := by
    simpa [z] using wu23_stdAddChar_natCast_ne_one (q := q) hn1 hnq
  have hz1 : ‖z‖ = 1 := Circle.norm_coe (ZMod.toCircle (n : ZMod q))
  have hsum :
      (∑ m ∈ range M, stdAddChar ((n : ZMod q) * (m : ZMod q))) =
        ∑ m ∈ range M, z ^ m := by
    apply Finset.sum_congr rfl
    intro m hm
    simpa [z, mul_comm] using wu23_stdAddChar_mul_natCast_eq_pow (q := q) (n := m) (j := (n : ZMod q))
  have hnum : ‖z ^ M - 1‖ ≤ 2 := by
    calc
      ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz1]; norm_num
  have hdenlower :
      2 * (min n (q - n) : ℝ) / q ≤ ‖z - 1‖ := by
    have hmin0 : 0 ≤ (min n (q - n) : ℝ) := by
      have hn0 : 0 ≤ (n : ℝ) := by positivity
      have hqn0 : 0 ≤ (q : ℝ) - n := by
        have hle : (n : ℝ) ≤ q := by exact_mod_cast hnq.le
        linarith
      have : 0 ≤ min (n : ℝ) (q - n) := le_min hn0 hqn0
      simpa [Nat.cast_min, Nat.cast_sub hnq.le] using this
    have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hfour :=
      (wu23_four_mul_min_div_q_le_norm_stdAddChar_natCast_sub_one (q := q) (n := n) hn1 hnq)
    have htwo : 2 * (min n (q - n) : ℝ) / q ≤ 4 * (min n (q - n) : ℝ) / q := by
      have hratio : 0 ≤ (min n (q - n) : ℝ) / q := by
        positivity
      have : 2 * ((min n (q - n) : ℝ) / q) ≤ 4 * ((min n (q - n) : ℝ) / q) := by
        nlinarith
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
    exact htwo.trans (by simpa [z] using hfour)
  have hminpos : 0 < (min n (q - n) : ℝ) := by
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
    have hqn0 : 0 < (q : ℝ) - n := by
      have hlt : (n : ℝ) < q := by exact_mod_cast hnq
      nlinarith
    have : 0 < min (n : ℝ) (q - n) := lt_min hn0 hqn0
    simpa [Nat.cast_min, Nat.cast_sub hnq.le] using this
  calc
    ‖∑ m ∈ range M, stdAddChar ((n : ZMod q) * (m : ZMod q))‖
        = ‖∑ m ∈ range M, z ^ m‖ := by rw [hsum]
    _ = ‖(z ^ M - 1) / (z - 1)‖ := by rw [geom_sum_eq hzne M]
    _ = ‖z ^ M - 1‖ / ‖z - 1‖ := by rw [norm_div]
    _ ≤ 2 / ‖z - 1‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ 2 / (2 * (min n (q - n) : ℝ) / q) := by
      have hmindivpos : 0 < 2 * (min n (q - n) : ℝ) / q := by
        exact div_pos (by nlinarith [hminpos]) hqpos
      exact div_le_div_of_nonneg_left (by norm_num) hmindivpos hdenlower
    _ = (q : ℝ) / min n (q - n) := by
      rw [Nat.cast_min, Nat.cast_sub hnq.le]
      let mR : ℝ := min (n : ℝ) (q - n)
      change 2 / (2 * mR / q) = (q : ℝ) / mR
      have hmRpos : 0 < mR := by
        simpa [mR] using hminpos
      field_simp [mR, ne_of_gt hqpos, ne_of_gt hmRpos]
where
  hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q

omit [NeZero q] in

private lemma wu23_q_div_min_le_q_mul_inv_add_inv {n : ℕ} (hn1 : 1 ≤ n) (_hnq : n < q) :
    (q : ℝ) / min n (q - n) ≤
      (q : ℝ) * (((n : ℝ)⁻¹) + (((q - n : ℕ) : ℝ)⁻¹)) := by
  have hq0 : 0 ≤ (q : ℝ) := by positivity
  by_cases h : n ≤ q - n
  · rw [Nat.min_eq_left h, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hq0
    have : 0 ≤ (((q - n : ℕ) : ℝ)⁻¹) := by positivity
    exact le_add_of_nonneg_right this
  · rw [Nat.min_eq_right (le_of_not_ge h), div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hq0
    have : 0 ≤ ((n : ℝ)⁻¹) := by positivity
    exact le_add_of_nonneg_left this

private lemma wu23_sum_univ_zmod_eq_sum_range (f : ZMod q → ℝ) :
    (∑ j : ZMod q, f j) = ∑ n ∈ range q, f (n : ZMod q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  calc
    ∑ j : ZMod r.succ, f j = ∑ i : Fin r.succ, f ((i : ℕ) : ZMod r.succ) := by
      symm
      apply Fintype.sum_equiv (ZMod.finEquiv r.succ).toEquiv
      intro i
      congr 1
      exact ZMod.natCast_zmod_val (ZMod.finEquiv r.succ i)
    _ = ∑ n ∈ range r.succ, f (n : ZMod r.succ) := by
      exact Fin.sum_univ_eq_sum_range (fun n : ℕ => f (n : ZMod r.succ)) r.succ

theorem IsPrimitive.norm_weighted_fourierKernel_sum_le_four_mul_q_mul_one_add_log
    {χ : DirichletCharacter ℂ q} (_hχ : χ.IsPrimitive) (hq : 1 < q) (M : ℕ) :
    ∑ j : ZMod q, ‖χ⁻¹ (-j) * ∑ n ∈ range M, stdAddChar (j * (n : ZMod q))‖ ≤
      4 * (q : ℝ) * (1 + Real.log q) := by
  let F : ZMod q → ℝ := fun j =>
    ‖χ⁻¹ (-j) * ∑ n ∈ range M, stdAddChar (j * (n : ZMod q))‖
  have hzero : F 0 = 0 := by
    simp [F, wu23_inv_zero_eq_zero (q := q) hq]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hsum1 :
      ∑ n ∈ range (q - 1), (((q - (n + 1) : ℕ) : ℝ)⁻¹) =
        ∑ n ∈ range (q - 1), (((n + 1 : ℕ) : ℝ)⁻¹) := by
    calc
      ∑ n ∈ range (q - 1), (((q - (n + 1) : ℕ) : ℝ)⁻¹)
          = ∑ n ∈ range (q - 1), ((((q - 1 - 1 - n) + 1 : ℕ) : ℝ)⁻¹) := by
              refine Finset.sum_congr rfl ?_
              intro n hn
              have hn' : n < q - 1 := Finset.mem_range.mp hn
              rw [show q - (n + 1) = q - 1 - n by omega,
                show (q - 1 - 1 - n) + 1 = q - 1 - n by omega]
      _ = ∑ n ∈ range (q - 1), (((n + 1 : ℕ) : ℝ)⁻¹) :=
        Finset.sum_range_reflect (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹)) (q - 1)
  have hsplit :
      ∑ n ∈ range q, F (n : ZMod q) = F 0 + ∑ n ∈ range (q - 1), F ((n + 1 : ℕ) : ZMod q) := by
    simpa only [Nat.sub_add_cancel (Nat.one_le_of_lt hq), Nat.cast_zero, add_comm] using
      (Finset.sum_range_succ' (f := fun n : ℕ => F (n : ZMod q)) (q - 1))
  calc
    ∑ j : ZMod q, F j = ∑ n ∈ range q, F (n : ZMod q) := wu23_sum_univ_zmod_eq_sum_range (q := q) F
    _ = F 0 + ∑ n ∈ range (q - 1), F ((n + 1 : ℕ) : ZMod q) := hsplit
    _ = ∑ n ∈ range (q - 1), F ((n + 1 : ℕ) : ZMod q) := by simp [hzero]
    _ ≤ ∑ n ∈ range (q - 1),
        (q : ℝ) * ((((n + 1 : ℕ) : ℝ)⁻¹) + (((q - (n + 1) : ℕ) : ℝ)⁻¹)) := by
      refine Finset.sum_le_sum ?_
      intro n hn
      have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      have hnq : n + 1 < q := by
        have hn' : n < q - 1 := Finset.mem_range.mp hn
        omega
      calc
        F ((n + 1 : ℕ) : ZMod q) ≤ (q : ℝ) / min (n + 1) (q - (n + 1)) := by
          dsimp [F]
          calc
            ‖χ⁻¹ (-((n + 1 : ℕ) : ZMod q)) *
                ∑ m ∈ range M, stdAddChar (((n + 1 : ℕ) : ZMod q) * (m : ZMod q))‖
                ≤ ‖∑ m ∈ range M, stdAddChar (((n + 1 : ℕ) : ZMod q) * (m : ZMod q))‖ := by
                  rw [norm_mul]
                  exact mul_le_of_le_one_left (norm_nonneg _)
                    (DirichletCharacter.norm_le_one χ⁻¹ _)
            _ ≤ (q : ℝ) / min (n + 1) (q - (n + 1)) :=
              wu23_norm_sum_range_stdAddChar_natCast_le_q_div_min (q := q) M (n + 1) hn1 hnq
        _ ≤ (q : ℝ) * ((((n + 1 : ℕ) : ℝ)⁻¹) + (((q - (n + 1) : ℕ) : ℝ)⁻¹)) :=
          wu23_q_div_min_le_q_mul_inv_add_inv (q := q) hn1 hnq
    _ = (q : ℝ) * ∑ n ∈ range (q - 1),
          ((((n + 1 : ℕ) : ℝ)⁻¹) + (((q - (n + 1) : ℕ) : ℝ)⁻¹)) := by
      rw [Finset.mul_sum]
    _ = (q : ℝ) *
          (∑ n ∈ range (q - 1), (((n + 1 : ℕ) : ℝ)⁻¹) +
            ∑ n ∈ range (q - 1), (((q - (n + 1) : ℕ) : ℝ)⁻¹)) := by
      rw [Finset.sum_add_distrib]
    _ = (q : ℝ) * ((harmonic (q - 1) : ℝ) + (harmonic (q - 1) : ℝ)) := by
      rw [hsum1]
      simp [harmonic]
    _ = 2 * (q : ℝ) * (harmonic (q - 1) : ℝ) := by ring
    _ ≤ 2 * (q : ℝ) * (1 + Real.log q) := by
      have hharm : (harmonic (q - 1) : ℝ) ≤ 1 + Real.log q := by
        have hharm' : (harmonic (q - 1) : ℝ) ≤ 1 + Real.log (q - 1 : ℕ) := by
          exact_mod_cast harmonic_le_one_add_log (q - 1)
        have hlog : 1 + Real.log (q - 1 : ℕ) ≤ 1 + Real.log q := by
          have hqm1pos : (0 : ℝ) < (q - 1 : ℕ) := by
            exact_mod_cast Nat.sub_pos_of_lt hq
          have hqle : ((q - 1 : ℕ) : ℝ) ≤ q := by
            exact_mod_cast Nat.sub_le q 1
          linarith [Real.log_le_log hqm1pos hqle]
        exact hharm'.trans hlog
      gcongr
    _ ≤ 4 * (q : ℝ) * (1 + Real.log q) := by
      have hlog0 : 0 ≤ 1 + Real.log q := by
        have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_of_lt hq)
        linarith
      nlinarith

theorem IsPrimitive.norm_sum_range_le_four_mul_sqrt_q_mul_one_add_log
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 1 < q) (M : ℕ) :
    ‖∑ n ∈ range M, χ (n : ZMod q)‖ ≤ 4 * Real.sqrt q * (1 + Real.log q) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hfac0 : 0 ≤ (q : ℝ)⁻¹ * Real.sqrt q := by positivity
  have hqnorm : ‖((q : ℂ)⁻¹)‖ = (q : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  rw [hχ.sum_range_fourier_completion M, norm_mul, norm_mul,
    hχ.norm_gaussSum_stdAddChar hq, hqnorm]
  calc
    (q : ℝ)⁻¹ * Real.sqrt q *
        ‖∑ j : ZMod q, χ⁻¹ (-j) * ∑ n ∈ range M, stdAddChar (j * (n : ZMod q))‖
        ≤ (q : ℝ)⁻¹ * Real.sqrt q *
            ∑ j : ZMod q, ‖χ⁻¹ (-j) * ∑ n ∈ range M, stdAddChar (j * (n : ZMod q))‖ := by
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hfac0
    _ ≤ (q : ℝ)⁻¹ * Real.sqrt q * (4 * (q : ℝ) * (1 + Real.log q)) := by
      exact mul_le_mul_of_nonneg_left
        (hχ.norm_weighted_fourierKernel_sum_le_four_mul_q_mul_one_add_log hq M) hfac0
    _ = 4 * Real.sqrt q * (1 + Real.log q) := by
      field_simp [ne_of_gt hqpos]

end DirichletCharacter

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticSiegelConvolution

open Complex Finset

open ArithmeticFunction hiding log

open scoped BigOperators ComplexOrder Real

namespace DirichletCharacter

variable {q : ℕ}

noncomputable def quadraticSiegelConvolution
    (χ : DirichletCharacter ℂ q) (n : ℕ) : ℝ :=
  (χ.zetaMul n).re

theorem quadraticSiegelConvolution_eq_divisorSum
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    quadraticSiegelConvolution χ n = ∑ d ∈ n.divisors, (χ d).re := by
  rw [quadraticSiegelConvolution, zetaMul, coe_zeta_mul_apply]
  calc
    (∑ d ∈ n.divisors, (toArithmeticFunction fun x => χ x) d).re =
        (∑ d ∈ n.divisors, χ d).re := by
      congr 1
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
      simp [toArithmeticFunction, hd0]
    _ = ∑ d ∈ n.divisors, (χ d).re := Complex.re_sum _ _

theorem zetaMul_im_eq_zero_of_sq_eq_one
    (χ : DirichletCharacter ℂ q) (hquad : χ ^ 2 = 1) (n : ℕ) :
    (χ.zetaMul n).im = 0 := by
  have h := zetaMul_nonneg hquad n
  rw [RCLike.le_iff_re_im] at h
  simpa using h.2.symm

theorem quadraticSiegelConvolution_nonneg
    (χ : DirichletCharacter ℂ q) (hquad : χ ^ 2 = 1) (n : ℕ) :
    0 ≤ quadraticSiegelConvolution χ n := by
  have h := zetaMul_nonneg hquad n
  rw [RCLike.le_iff_re_im] at h
  exact h.1

noncomputable def quadraticSiegelConvolutionSummatory
    (χ : DirichletCharacter ℂ q) (X : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 X, quadraticSiegelConvolution χ n

theorem quadraticSiegelConvolutionSummatory_eq_divisorDoubleSum
    (χ : DirichletCharacter ℂ q) (X : ℕ) :
    quadraticSiegelConvolutionSummatory χ X =
      ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, (χ d).re := by
  unfold quadraticSiegelConvolutionSummatory
  apply Finset.sum_congr rfl
  intro n hn
  exact quadraticSiegelConvolution_eq_divisorSum χ n

noncomputable def quadraticSiegelConvolutionDiscrepancy
    (χ : DirichletCharacter ℂ q) (X m : ℕ) : ℝ :=
  quadraticSiegelConvolutionSummatory χ X -
    (X : ℝ) * quadraticHarmonicTruncation χ m

end DirichletCharacter

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticSiegelDiscrepancyControl

open Complex Finset

open DirichletLAbelWeightVariation

open scoped BigOperators

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

lemma abs_sum_range_mul_le_of_prefix
    (f w : ℕ → ℝ) (n : ℕ) (B : ℝ)
    (hB : 0 ≤ B)
    (hpref : ∀ k ≤ n, |∑ i ∈ range k, f i| ≤ B)
    (hw0 : ∀ i, 0 ≤ w i)
    (hwmono : ∀ i, i + 1 < n → w (i + 1) ≤ w i) :
    |∑ i ∈ range n, w i * f i| ≤ B * w 0 := by
  cases n with
  | zero => simpa using mul_nonneg hB (hw0 0)
  | succ k =>
      rw [show (∑ i ∈ range (k + 1), w i * f i) =
          ∑ i ∈ range (k + 1), w i • f i by simp]
      rw [Finset.sum_range_by_parts]
      simp only [Nat.add_sub_cancel, smul_eq_mul]
      calc
        |w k * (∑ i ∈ range (k + 1), f i) -
            ∑ i ∈ range k, (w (i + 1) - w i) * ∑ j ∈ range (i + 1), f j| ≤
            |w k * (∑ i ∈ range (k + 1), f i)| +
              |∑ i ∈ range k, (w (i + 1) - w i) * ∑ j ∈ range (i + 1), f j| :=
          abs_sub _ _
        _ ≤ B * w k +
            ∑ i ∈ range k, B * (w i - w (i + 1)) := by
          gcongr
          · rw [abs_mul, abs_of_nonneg (hw0 k)]
            simpa [mul_comm] using
              mul_le_mul_of_nonneg_left (hpref (k + 1) (by omega)) (hw0 k)
          · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            apply sum_le_sum
            intro i hi
            rw [mem_range] at hi
            have hmono := hwmono i (by omega)
            rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub]
            simpa [mul_comm] using
              mul_le_mul_of_nonneg_left (hpref (i + 1) (by omega))
                (sub_nonneg.mpr hmono)
        _ = B * w 0 := by
          rw [← Finset.mul_sum, Finset.sum_range_sub']
          ring

omit [NeZero q] in
theorem quadraticDivisorDoubleSum_eq_floorSum
    (χ : DirichletCharacter ℂ q) (X : ℕ) :
    (∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, (χ d).re) =
      ∑ d ∈ Icc 1 X, ((X / d : ℕ) : ℝ) * (χ d).re := by
  classical
  calc
    (∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, (χ d).re) =
        ∑ n ∈ Icc 1 X, ∑ d ∈ Icc 1 X, if d ∣ n then (χ d).re else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [mem_Icc] at hn
      rw [← sum_filter]
      apply sum_congr
      · ext d
        simp only [Nat.mem_divisors, mem_filter, mem_Icc]
        constructor
        · rintro ⟨hdn, hn0⟩
          exact ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hdn, hn0⟩),
            (Nat.le_of_dvd hn.1 hdn).trans hn.2⟩, hdn⟩
        · rintro ⟨⟨hd1, hdX⟩, hdn⟩
          exact ⟨hdn, by omega⟩
      · intro d hd
        simp only [mem_filter] at hd
        simp []
    _ = ∑ d ∈ Icc 1 X, ∑ n ∈ Icc 1 X, if d ∣ n then (χ d).re else 0 := by
      rw [sum_comm]
    _ = ∑ d ∈ Icc 1 X, ((X / d : ℕ) : ℝ) * (χ d).re := by
      apply sum_congr rfl
      intro d hd
      rw [mem_Icc] at hd
      rw [← sum_filter]
      have hcard : ((Icc 1 X).filter fun n => d ∣ n).card = X / d := by
        rw [← Nat.card_multiples' X d]
        congr 1
        ext n
        constructor
        · simp only [mem_filter, mem_Icc]
          rintro ⟨⟨hn1, hnX⟩, hdn⟩
          simp only [mem_range]
          exact ⟨Nat.lt_succ_of_le hnX, by omega, hdn⟩
        · simp only [mem_filter, mem_range]
          rintro ⟨hnX, hn0, hdn⟩
          simp only [mem_Icc]
          exact ⟨⟨Nat.pos_of_ne_zero hn0, Nat.le_of_lt_succ hnX⟩, hdn⟩
      simp [hcard]

omit [NeZero q] in

theorem quadraticHarmonicTruncation_eq_Ico
    (χ : DirichletCharacter ℂ q) (m : ℕ) :
    quadraticHarmonicTruncation χ m =
      ∑ d ∈ Ico 1 m, (χ d).re / (d : ℝ) := by
  classical
  unfold quadraticHarmonicTruncation
  rw [Complex.re_sum]
  have hsub : Ico 1 m ⊆ range m := by
    intro d hd
    exact mem_range.mpr (mem_Ico.mp hd).2
  rw [← Finset.sum_subset hsub]
  · apply sum_congr rfl
    intro d hd
    rw [mem_Ico] at hd
    have hdpos : 0 < d := by omega
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
    simp [cpowWeight, Complex.cpow_neg_one, div_eq_mul_inv]
    field_simp [hd0]
  · intro d hdRange hdIco
    rw [mem_range] at hdRange
    have hd0 : d = 0 := by
      simp only [mem_Ico, not_and_or, not_le] at hdIco
      omega
    subst d
    simp [cpowWeight]

theorem IsPrimitive.abs_sum_Ico_character_re_le_eight_mul_sqrt_q_mul_one_add_log
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 1 < q)
    (a b : ℕ) :
    |∑ n ∈ Ico a b, (χ n).re| ≤ 8 * Real.sqrt q * (1 + Real.log q) := by
  by_cases hab : a ≤ b
  · rw [← Complex.re_sum]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [Finset.sum_Ico_eq_sub (f := fun n => χ n) hab]
    calc
      ‖(∑ n ∈ range b, χ n) - ∑ n ∈ range a, χ n‖ ≤
          ‖∑ n ∈ range b, χ n‖ + ‖∑ n ∈ range a, χ n‖ := norm_sub_le _ _
      _ ≤ 4 * Real.sqrt q * (1 + Real.log q) +
          4 * Real.sqrt q * (1 + Real.log q) := by
        gcongr
        · simpa using hχ.norm_sum_range_le_four_mul_sqrt_q_mul_one_add_log hq b
        · simpa using hχ.norm_sum_range_le_four_mul_sqrt_q_mul_one_add_log hq a
      _ = 8 * Real.sqrt q * (1 + Real.log q) := by ring
  · rw [Finset.Ico_eq_empty (by omega)]
    simp
    positivity

theorem IsPrimitive.abs_floorWeighted_character_tail_le
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 1 < q)
    {m X : ℕ} (hm : 1 ≤ m) (_hmX : m ≤ X) :
    |∑ d ∈ Icc m X, ((X / d : ℕ) : ℝ) * (χ d).re| ≤
      (8 * Real.sqrt q * (1 + Real.log q)) * ((X / m : ℕ) : ℝ) := by
  let L := X + 1 - m
  let f : ℕ → ℝ := fun i => (χ (m + i)).re
  let w : ℕ → ℝ := fun i => ((X / (m + i) : ℕ) : ℝ)
  have hset : Icc m X = Ico m (X + 1) := by
    ext d
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hset, Finset.sum_Ico_eq_sum_range]
  have hB : 0 ≤ 8 * Real.sqrt q * (1 + Real.log q) := by
    have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_of_lt hq)
    positivity
  have hab := abs_sum_range_mul_le_of_prefix f w L
    (8 * Real.sqrt q * (1 + Real.log q)) hB (by
      intro k hk
      rw [show (∑ i ∈ range k, f i) = ∑ n ∈ Ico m (m + k), (χ n).re by
        simpa [f] using
          (Finset.sum_Ico_eq_sum_range (fun n => (χ n).re) m (m + k)).symm]
      exact hχ.abs_sum_Ico_character_re_le_eight_mul_sqrt_q_mul_one_add_log
        hq m (m + k)) (by
      intro i
      dsimp only [w]
      exact_mod_cast Nat.zero_le (X / (m + i))) (by
      intro i hi
      dsimp only [w]
      exact_mod_cast Nat.div_le_div_left (Nat.le_succ (m + i))
        (by omega : 0 < m + i))
  simpa only [L, f, w, Nat.cast_add, Nat.add_zero, zero_add] using hab

omit [NeZero q] in

theorem quadraticSiegelConvolutionDiscrepancy_eq_floorSum_sub
    (χ : DirichletCharacter ℂ q) (X m : ℕ) :
    quadraticSiegelConvolutionDiscrepancy χ X m =
      (∑ d ∈ Icc 1 X, ((X / d : ℕ) : ℝ) * (χ d).re) -
        (X : ℝ) * ∑ d ∈ Ico 1 m, (χ d).re / (d : ℝ) := by
  rw [quadraticSiegelConvolutionDiscrepancy,
    quadraticSiegelConvolutionSummatory_eq_divisorDoubleSum,
    quadraticDivisorDoubleSum_eq_floorSum,
    quadraticHarmonicTruncation_eq_Ico]

end DirichletCharacter

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticSiegelTotalDiscrepancy

open Complex Finset

open scoped BigOperators Real

namespace DirichletCharacter

lemma abs_natDiv_cast_sub_div_le_one (X d : ℕ) (hd : 1 ≤ d) :
    |((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hdecomp :
      (X : ℝ) = (d : ℝ) * ((X / d : ℕ) : ℝ) + ((X % d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod X d).symm
  have hquot :
      (X : ℝ) / (d : ℝ) =
        ((X / d : ℕ) : ℝ) + ((X % d : ℕ) : ℝ) / (d : ℝ) := by
    rw [div_eq_iff hdR.ne', add_mul, div_mul_cancel₀ _ hdR.ne']
    simpa [mul_comm] using hdecomp
  have hrnonneg : 0 ≤ ((X % d : ℕ) : ℝ) / (d : ℝ) := by positivity
  have hrle : ((X % d : ℕ) : ℝ) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hdR]
    exact_mod_cast (Nat.mod_lt X hdpos).le
  rw [hquot]
  rw [show ((X / d : ℕ) : ℝ) -
      (((X / d : ℕ) : ℝ) + ((X % d : ℕ) : ℝ) / (d : ℝ)) =
        -(((X % d : ℕ) : ℝ) / (d : ℝ)) by ring,
      abs_neg, abs_of_nonneg hrnonneg]
  exact hrle

lemma abs_quadratic_shortFloorError_le
    {q : ℕ} (χ : DirichletCharacter ℂ q) (X m : ℕ) :
    |∑ d ∈ Ico 1 m,
        (((X / d : ℕ) : ℝ) * (χ d).re -
          (X : ℝ) * ((χ d).re / (d : ℝ)))| ≤ (m : ℝ) := by
  calc
    |∑ d ∈ Ico 1 m,
        (((X / d : ℕ) : ℝ) * (χ d).re -
          (X : ℝ) * ((χ d).re / (d : ℝ)))|
        ≤ ∑ d ∈ Ico 1 m,
            |((X / d : ℕ) : ℝ) * (χ d).re -
              (X : ℝ) * ((χ d).re / (d : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Ico 1 m, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [mem_Ico] at hd
      have hfloor := abs_natDiv_cast_sub_div_le_one X d hd.1
      have hchi : |(χ d).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ d)
      have heq :
          ((X / d : ℕ) : ℝ) * (χ d).re -
              (X : ℝ) * ((χ d).re / (d : ℝ)) =
            (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) * (χ d).re := by
        ring
      rw [heq, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hfloor).trans hchi
    _ = ((Ico 1 m).card : ℝ) := by simp
    _ ≤ (m : ℝ) := by
      rw [Nat.card_Ico]
      exact_mod_cast (Nat.sub_le m 1)

theorem IsPrimitive.abs_quadraticSiegelConvolutionDiscrepancy_le
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (hq : 1 < q) {m X : ℕ} (hm : 1 ≤ m) (hmX : m ≤ X) :
    |quadraticSiegelConvolutionDiscrepancy χ X m| ≤
      (m : ℝ) +
        (8 * Real.sqrt q * (1 + Real.log q)) * ((X / m : ℕ) : ℝ) := by
  have hunion : Icc 1 X = Ico 1 m ∪ Icc m X := by
    ext d
    simp only [mem_Icc, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (Ico 1 m) (Icc m X) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [mem_Ico] at hd1
    rw [mem_Icc] at hd2
    omega
  have hD :
      quadraticSiegelConvolutionDiscrepancy χ X m =
        (∑ d ∈ Ico 1 m,
          (((X / d : ℕ) : ℝ) * (χ d).re -
            (X : ℝ) * ((χ d).re / (d : ℝ)))) +
        ∑ d ∈ Icc m X, ((X / d : ℕ) : ℝ) * (χ d).re := by
    rw [quadraticSiegelConvolutionDiscrepancy_eq_floorSum_sub, hunion,
      Finset.sum_union hdisj, Finset.mul_sum]
    rw [Finset.sum_sub_distrib]
    ring
  rw [hD]
  calc
    |(∑ d ∈ Ico 1 m,
          (((X / d : ℕ) : ℝ) * (χ d).re -
            (X : ℝ) * ((χ d).re / (d : ℝ)))) +
        ∑ d ∈ Icc m X, ((X / d : ℕ) : ℝ) * (χ d).re| ≤
      |∑ d ∈ Ico 1 m,
          (((X / d : ℕ) : ℝ) * (χ d).re -
            (X : ℝ) * ((χ d).re / (d : ℝ)))| +
        |∑ d ∈ Icc m X, ((X / d : ℕ) : ℝ) * (χ d).re| := abs_add_le _ _
    _ ≤ (m : ℝ) +
        (8 * Real.sqrt q * (1 + Real.log q)) * ((X / m : ℕ) : ℝ) := by
      gcongr
      · exact abs_quadratic_shortFloorError_le χ X m
      · exact hχ.abs_floorWeighted_character_tail_le hq hm hmX

end DirichletCharacter

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4TwoCharacterSingleAsymptotic

open Complex Finset

open scoped ComplexOrder

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

omit [NeZero q] in

private theorem wu27_sum_Ioc_characterAF (χ : DirichletCharacter ℂ q) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, toArithmeticFunction (χ ·) n) = ∑ n ∈ Ioc 0 N, χ n :=
  DirichletCharacter.sum_Ioc_characterArithmeticFunction χ N

private theorem wu27_sum_Ioc_zeta (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) = N := by
  calc
    _ = ∑ _n ∈ Ioc 0 N, (1 : ℂ) := by
      apply sum_congr rfl
      intro n hn
      simp [ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt (mem_Ioc.mp hn).1)]
    _ = N := by simp

omit [NeZero q] in

theorem sum_Ioc_zetaMul_eq_sqrt_hyperbola (χ : DirichletCharacter ℂ q) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, χ.zetaMul n) =
      (∑ a ∈ Ioc 0 N.sqrt, χ a * ((N / a : ℕ) : ℂ)) +
      (∑ b ∈ Ioc 0 N.sqrt, ∑ a ∈ Ioc 0 (N / b), χ a) -
      (N.sqrt : ℂ) * (∑ a ∈ Ioc 0 N.sqrt, χ a) := by
  rw [zetaMul, sum_Ioc_convolution_eq_sqrt_hyperbola]
  simp_rw [wu27_sum_Ioc_characterAF, wu27_sum_Ioc_zeta]
  have hζ : (∑ a ∈ Ioc 0 N.sqrt,
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) a * ∑ b ∈ Ioc 0 (N / a), χ b) =
      ∑ a ∈ Ioc 0 N.sqrt, ∑ b ∈ Ioc 0 (N / a), χ b := by
    apply sum_congr rfl
    intro a ha
    simp [ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt (mem_Ioc.mp ha).1)]
  rw [hζ]
  have hχ : (∑ b ∈ Ioc 0 N.sqrt,
      toArithmeticFunction (χ ·) b * ((N / b : ℕ) : ℂ)) =
      ∑ b ∈ Ioc 0 N.sqrt, χ b * ((N / b : ℕ) : ℂ) := by
    apply sum_congr rfl
    intro b hb
    rw [← χ.apply_eq_toArithmeticFunction_apply (Nat.ne_of_gt (mem_Ioc.mp hb).1)]
  rw [hχ, add_comm]

theorem norm_LFunction_one_sub_sum_Ioc_div_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (m : ℕ) :
    ‖χ.LFunction 1 - ∑ n ∈ Ioc 0 m, χ n / (n : ℂ)‖ ≤
      2 * q / (m + 1 : ℝ) := by
  have h := norm_LFunction_one_sub_harmonic_sum_le χ hχ (m := m + 1) (by omega)
  have hsum : (∑ n ∈ range (m + 1),
      DirichletLAbelWeightVariation.cpowWeight (1 : ℂ) n * χ n) =
      ∑ n ∈ Ioc 0 m, χ n / (n : ℂ) := by
    rw [Nat.range_succ_eq_Icc_zero, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le m),
      sum_insert (by simp)]
    simp only [DirichletLAbelWeightVariation.cpowWeight, cpow_neg_one,
      Nat.cast_zero, ofReal_zero, inv_zero, zero_mul, zero_add, ofReal_natCast]
    rw [show Icc 1 m = Ioc 0 m from Icc_succ_left_eq_Ioc _ _]
    apply sum_congr rfl
    intro n _
    simp [div_eq_mul_inv, mul_comm]
  rw [hsum] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem norm_sum_Ioc_zetaMul_sub_harmonic_main_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖(∑ n ∈ Ioc 0 N, χ.zetaMul n) -
      (N : ℂ) * ∑ n ∈ Ioc 0 N.sqrt, χ n / (n : ℂ)‖ ≤
      3 * q * (N.sqrt : ℝ) := by
  have hfloor :
      ‖∑ a ∈ Ioc 0 N.sqrt,
        (χ a * ((N / a : ℕ) : ℂ) - (N : ℂ) * (χ a / (a : ℂ)))‖ ≤ N.sqrt := by
    calc
      _ ≤ ∑ a ∈ Ioc 0 N.sqrt,
          ‖χ a * ((N / a : ℕ) : ℂ) - (N : ℂ) * (χ a / (a : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ Ioc 0 N.sqrt, (1 : ℝ) := by
        apply sum_le_sum
        intro a ha
        have heq : χ a * ((N / a : ℕ) : ℂ) - (N : ℂ) * (χ a / (a : ℂ)) =
            χ a * ((((N / a : ℕ) : ℝ) - (N : ℝ) / (a : ℝ) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (norm_le_one χ a)
          (abs_natDiv_cast_sub_div_le_one N a (Nat.succ_le_of_lt (mem_Ioc.mp ha).1))
          (abs_nonneg _) (by norm_num)).trans (by norm_num)
      _ = N.sqrt := by simp
  have harm :
      ‖∑ b ∈ Ioc 0 N.sqrt, ∑ a ∈ Ioc 0 (N / b), χ a‖ ≤
        (N.sqrt : ℝ) * q := by
    calc
      _ ≤ ∑ b ∈ Ioc 0 N.sqrt, ‖∑ a ∈ Ioc 0 (N / b), χ a‖ := norm_sum_le _ _
      _ ≤ ∑ _b ∈ Ioc 0 N.sqrt, (q : ℝ) := sum_le_sum fun _ _ =>
        (norm_sum_Ioc_character_le_min χ hχ _).trans (min_le_right _ _)
      _ = (N.sqrt : ℝ) * q := by simp
  have hoverlap : ‖(N.sqrt : ℂ) * ∑ a ∈ Ioc 0 N.sqrt, χ a‖ ≤
      (N.sqrt : ℝ) * q := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_Ioc_character_le_min χ hχ _).trans (min_le_right _ _)) (by positivity)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [sum_Ioc_zetaMul_eq_sqrt_hyperbola]
  have heq :
      (∑ a ∈ Ioc 0 N.sqrt, χ a * ((N / a : ℕ) : ℂ)) +
        (∑ b ∈ Ioc 0 N.sqrt, ∑ a ∈ Ioc 0 (N / b), χ a) -
        (N.sqrt : ℂ) * (∑ a ∈ Ioc 0 N.sqrt, χ a) -
        (N : ℂ) * (∑ n ∈ Ioc 0 N.sqrt, χ n / (n : ℂ)) =
      (∑ a ∈ Ioc 0 N.sqrt,
        (χ a * ((N / a : ℕ) : ℂ) - (N : ℂ) * (χ a / (a : ℂ)))) +
        (∑ b ∈ Ioc 0 N.sqrt, ∑ a ∈ Ioc 0 (N / b), χ a) -
        (N.sqrt : ℂ) * (∑ a ∈ Ioc 0 N.sqrt, χ a) := by
    rw [sum_sub_distrib, ← mul_sum]
    ring
  rw [heq]
  calc
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (N.sqrt : ℝ) + (N.sqrt : ℝ) * q + (N.sqrt : ℝ) * q := by
      exact add_le_add (add_le_add hfloor harm) hoverlap
    _ ≤ 3 * q * (N.sqrt : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) (Nat.cast_nonneg N.sqrt : (0 : ℝ) ≤ _)]

theorem norm_sum_Ioc_zetaMul_sub_LFunction_main_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖(∑ n ∈ Ioc 0 N, χ.zetaMul n) - (N : ℂ) * χ.LFunction 1‖ ≤
      7 * q * Real.sqrt N := by
  have hdisc := norm_sum_Ioc_zetaMul_sub_harmonic_main_le χ hχ N
  have htail := norm_LFunction_one_sub_sum_Ioc_div_le χ hχ N.sqrt
  have hmsq : (N.sqrt : ℝ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hmle : (N.sqrt : ℝ) ≤ Real.sqrt N :=
    Real.le_sqrt_of_sq_le hmsq
  have hN : (N : ℝ) ≤ (N.sqrt : ℝ) * N.sqrt + N.sqrt + N.sqrt := by
    exact_mod_cast Nat.sqrt_le_add N
  have hdiv : (N : ℝ) / ((N.sqrt : ℝ) + 1) ≤ 2 * Real.sqrt N := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hmle)
      (show (0 : ℝ) ≤ (N.sqrt : ℝ) + 1 by positivity)]
  calc
    _ ≤ ‖(∑ n ∈ Ioc 0 N, χ.zetaMul n) -
        (N : ℂ) * ∑ n ∈ Ioc 0 N.sqrt, χ n / (n : ℂ)‖ +
        (N : ℝ) * ‖χ.LFunction 1 - ∑ n ∈ Ioc 0 N.sqrt, χ n / (n : ℂ)‖ := by
      simpa only [← mul_sub, norm_mul, Complex.norm_natCast, norm_sub_rev] using
        norm_sub_le_norm_sub_add_norm_sub
          (∑ n ∈ Ioc 0 N, χ.zetaMul n)
          ((N : ℂ) * ∑ n ∈ Ioc 0 N.sqrt, χ n / (n : ℂ))
          ((N : ℂ) * χ.LFunction 1)
    _ ≤ 3 * q * (N.sqrt : ℝ) + (N : ℝ) * (2 * q / (N.sqrt + 1 : ℝ)) := by
      exact add_le_add hdisc (mul_le_mul_of_nonneg_left htail (by positivity))
    _ = 3 * q * (N.sqrt : ℝ) + 2 * q * ((N : ℝ) / (N.sqrt + 1 : ℝ)) := by ring
    _ ≤ 3 * q * Real.sqrt N + 2 * q * (2 * Real.sqrt N) := by gcongr
    _ = 7 * q * Real.sqrt N := by ring

theorem norm_LFunction_one_le_two_mul_modulus
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖χ.LFunction 1‖ ≤ 2 * q := by
  simpa [DirichletLAbelWeightVariation.cpowWeight] using
    norm_LFunction_one_sub_harmonic_sum_le χ hχ (m := 1) (by norm_num)

theorem sum_Ioc_norm_zetaMul_le_nine_mul_modulus
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hquad : χ ^ 2 = 1) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, ‖χ.zetaMul n‖) ≤ 9 * q * N := by
  have hn (n : ℕ) : ‖χ.zetaMul n‖ = (χ.zetaMul n).re := by
    exact (Complex.re_eq_norm.mpr (zetaMul_nonneg hquad n)).symm
  have hsum : (∑ n ∈ Ioc 0 N, ‖χ.zetaMul n‖) =
      ((∑ n ∈ Ioc 0 N, χ.zetaMul n) : ℂ).re := by simp only [hn, re_sum]
  rw [hsum]
  have h := norm_sum_Ioc_zetaMul_sub_LFunction_main_le χ hχ N
  have hL := norm_LFunction_one_le_two_mul_modulus χ hχ
  have hsqrt : Real.sqrt (N : ℝ) ≤ N := by
    by_cases hN : N = 0
    · simp [hN]
    · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
      exact Real.sqrt_le_self_iff.mpr (Or.inr hN')
  calc
    _ ≤ ‖∑ n ∈ Ioc 0 N, χ.zetaMul n‖ := Complex.re_le_norm _
    _ ≤ ‖(∑ n ∈ Ioc 0 N, χ.zetaMul n) - (N : ℂ) * χ.LFunction 1‖ +
        ‖(N : ℂ) * χ.LFunction 1‖ := by
      simpa only [add_comm] using norm_le_insert'
        (∑ n ∈ Ioc 0 N, χ.zetaMul n) ((N : ℂ) * χ.LFunction 1)
    _ ≤ 7 * q * Real.sqrt N + (N : ℝ) * (2 * q) := by
      rw [norm_mul, Complex.norm_natCast]
      exact add_le_add h (mul_le_mul_of_nonneg_left hL (by positivity))
    _ ≤ 7 * q * N + (N : ℝ) * (2 * q) := by gcongr
    _ = 9 * q * N := by ring

end DirichletCharacter

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4TwoCharacterAsymptotic

open Complex Finset Filter MeasureTheory

open scoped Topology

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

omit [NeZero q] in

private theorem wu36_sum_Icc_zero_norm_zetaMul (χ : DirichletCharacter ℂ q) (m : ℕ) :
    (∑ n ∈ Finset.Icc 0 m, ‖χ.zetaMul n‖) = ∑ n ∈ Ioc 0 m, ‖χ.zetaMul n‖ := by
  rw [← insert_Icc_add_one_left_eq_Icc (Nat.zero_le m), sum_insert (by simp)]
  simp only [ArithmeticFunction.map_zero, norm_zero, zero_add]
  congr 1

theorem sum_Ioc_norm_zetaMul_div_sqrt_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hquad : χ ^ 2 = 1) (m : ℕ) :
    (∑ n ∈ Ioc 0 m, ‖χ.zetaMul n‖ / Real.sqrt n) ≤ 18 * q * Real.sqrt m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let S : ℝ → ℝ := fun t => ∑ n ∈ Ioc 0 ⌊t⌋₊, ‖χ.zetaMul n‖
  have hS (t : ℝ) (ht : 0 ≤ t) : S t ≤ 9 * q * t :=
    (sum_Ioc_norm_zetaMul_le_nine_mul_modulus χ hχ hquad ⌊t⌋₊).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le ht) (by positivity))
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc 1 (m : ℝ)) :
      DifferentiableAt ℝ (fun t : ℝ => t ^ (-1 / 2 : ℝ)) t :=
    (Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).differentiableAt
  have hint : IntegrableOn (deriv (fun t : ℝ => t ^ (-1 / 2 : ℝ)))
      (Set.Icc 1 (m : ℝ)) := by
    change IntegrableOn (fun t => deriv (fun t : ℝ => t ^ (-1 / 2 : ℝ)) t)
      (Set.Icc 1 (m : ℝ))
    simp only [Real.deriv_rpow_const]
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    exact ((Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1]))).const_mul
      (-1 / 2)).continuousWithinAt
  have hab := sum_mul_eq_sub_integral_mul₀' (c := fun n => ‖χ.zetaMul n‖)
    (by simp) m hdiff hint
  have hsum :
      (∑ n ∈ Finset.Icc 0 m, (n : ℝ) ^ (-1 / 2 : ℝ) * ‖χ.zetaMul n‖) =
        ∑ n ∈ Ioc 0 m, ‖χ.zetaMul n‖ / Real.sqrt n := by
    rw [← insert_Icc_add_one_left_eq_Icc (Nat.zero_le m), sum_insert (by simp)]
    simp only [ArithmeticFunction.map_zero, norm_zero, mul_zero, zero_add]
    have hI : Finset.Icc 1 m = Ioc 0 m := by ext n; simp; omega
    rw [hI]
    apply sum_congr rfl
    intro n _
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]
    ring
  rw [hsum, wu36_sum_Icc_zero_norm_zetaMul] at hab
  have hi :
      (∫ t in Set.Ioc (1 : ℝ) m,
        deriv (fun t : ℝ => t ^ (-1 / 2 : ℝ)) t *
          ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, ‖χ.zetaMul n‖) =
      -(∫ t in Set.Ioc (1 : ℝ) m, (1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ) * S t) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    dsimp only
    rw [Real.deriv_rpow_const, wu36_sum_Icc_zero_norm_zetaMul]
    dsimp [S]
    norm_num
  rw [hi, sub_neg_eq_add] at hab
  have hSint : IntegrableOn (fun t => (1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ) * S t)
      (Set.Ioc (1 : ℝ) m) := by
    have hlocal := locallyIntegrableOn_mul_sum_Icc (fun n => ‖χ.zetaMul n‖)
      (show (0 : ℝ) ≤ 1 by norm_num)
      (g := fun t : ℝ => (1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ)) (m := 0) ?_
    · have hc := hlocal.integrableOn_compact_subset
        (show Set.Icc 1 (m : ℝ) ⊆ Set.Ici 1 from fun _ ht => ht.1) isCompact_Icc
      simpa only [wu36_sum_Icc_zero_norm_zetaMul, S] using
        hc.mono_set Set.Ioc_subset_Icc_self
    · exact (show ContinuousOn (fun t : ℝ => (1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ))
        (Set.Ici 1) from fun t ht =>
          ((Real.continuousAt_rpow_const t _
            (Or.inl (by have : (1 : ℝ) ≤ t := ht; linarith))).const_mul
            (1 / 2)).continuousWithinAt).locallyIntegrableOn measurableSet_Ici
  have hInt :
      (∫ t in Set.Ioc (1 : ℝ) m, (1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ) * S t) ≤
        9 * q * Real.sqrt m := by
    calc
      _ ≤ ∫ t in Set.Ioc (1 : ℝ) m, (9 * q / 2 : ℝ) * t ^ (-1 / 2 : ℝ) := by
        apply setIntegral_mono_on hSint
          ((show ContinuousOn (fun t : ℝ => (9 * q / 2 : ℝ) * t ^ (-1 / 2 : ℝ))
              (Set.Icc 1 m) from fun t ht =>
            ((Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1]))).const_mul
              (9 * q / 2)).continuousWithinAt).integrableOn_Icc.mono_set
                Set.Ioc_subset_Icc_self) measurableSet_Ioc
        intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        calc
          _ ≤ (1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ) * (9 * q * t) :=
            mul_le_mul_of_nonneg_left (hS t ht0.le) (by positivity)
          _ = _ := by
            rw [show (-1 / 2 : ℝ) = (-3 / 2 : ℝ) + 1 by norm_num,
              Real.rpow_add ht0, Real.rpow_one]
            ring
      _ = 9 * q * (Real.sqrt m - 1) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hmR,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
        norm_num
        rw [← Real.sqrt_eq_rpow]
        ring
      _ ≤ 9 * q * Real.sqrt m :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [hab]
  have hboundary :
      (m : ℝ) ^ (-1 / 2 : ℝ) * (∑ n ∈ Ioc 0 m, ‖χ.zetaMul n‖) ≤
        9 * q * Real.sqrt m := by
    calc
      _ ≤ (m : ℝ) ^ (-1 / 2 : ℝ) * (9 * q * m) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_norm_zetaMul_le_nine_mul_modulus χ hχ hquad m)
          (by positivity)
      _ = _ := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg (Nat.cast_nonneg m), ← Real.sqrt_eq_rpow]
        have hs : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        field_simp
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg m)]
  linarith only [hboundary, hInt]

private theorem wu36_sqrt_natDiv_le (N b : ℕ) :
    Real.sqrt ((N / b : ℕ) : ℝ) ≤ Real.sqrt N / Real.sqrt b := by
  rw [← Real.sqrt_div (Nat.cast_nonneg N)]
  exact Real.sqrt_le_sqrt Nat.cast_div_le

private theorem wu36_norm_sum_zetaMul_natDiv_sub_main_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N b : ℕ) (hb : 0 < b) :
    ‖(∑ n ∈ Ioc 0 (N / b), χ.zetaMul n) - (N : ℂ) / b * χ.LFunction 1‖ ≤
      7 * q * (Real.sqrt N / Real.sqrt b) + 2 * q := by
  have hmain := norm_sum_Ioc_zetaMul_sub_LFunction_main_le χ hχ (N / b)
  have hL := norm_LFunction_one_le_two_mul_modulus χ hχ
  have hfloor :
      ‖(((N / b : ℕ) : ℂ) - (N : ℂ) / b) * χ.LFunction 1‖ ≤ 2 * q := by
    rw [norm_mul]
    have hnorm : ‖((N / b : ℕ) : ℂ) - (N : ℂ) / b‖ ≤ 1 := by
      have h := abs_natDiv_cast_sub_div_le_one N b (by omega)
      simpa only [← ofReal_natCast, ← ofReal_div, ← ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs] using h
    exact (mul_le_mul hnorm hL (norm_nonneg _) (by norm_num)).trans (by simp)
  calc
    _ = ‖((∑ n ∈ Ioc 0 (N / b), χ.zetaMul n) -
        ((N / b : ℕ) : ℂ) * χ.LFunction 1) +
        (((N / b : ℕ) : ℂ) - (N : ℂ) / b) * χ.LFunction 1‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ 7 * q * Real.sqrt ((N / b : ℕ) : ℝ) + 2 * q := add_le_add hmain hfloor
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (wu36_sqrt_natDiv_le N b)
        (show (0 : ℝ) ≤ 7 * q by positivity)) le_rfl

omit [NeZero q] in

private theorem wu36_norm_pair_le_norm_zetaMul
    (χ ψ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖(toArithmeticFunction (ψ ·) * toArithmeticFunction ((χ * ψ) ·)) n‖ ≤
      ‖χ.zetaMul n‖ := by
  rw [character_mul_product_apply, norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_le_one ψ n) (norm_nonneg _)).trans (by simp)

set_option maxHeartbeats 800000 in

theorem norm_sum_Ioc_twoCharacterConvolution_sub_residue_main_le
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hquad : χ ^ 2 = 1)
    (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) (N : ℕ) :
    ‖(∑ n ∈ Ioc 0 N, twoCharacterConvolution χ ψ n) -
      (N : ℂ) * twoCharacterResidue χ ψ‖ ≤ 300 * (q : ℝ) ^ 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp

  let m := N.sqrt
  let A : ArithmeticFunction ℂ := χ.zetaMul
  let B : ArithmeticFunction ℂ :=
    toArithmeticFunction (ψ ·) * toArithmeticFunction ((χ * ψ) ·)
  let AS : ℕ → ℂ := fun n => ∑ a ∈ Ioc 0 n, A a
  let BS : ℕ → ℂ := fun n => ∑ a ∈ Ioc 0 n, B a
  let H : ℂ := ∑ b ∈ Ioc 0 m, B b / (b : ℂ)
  let U : ℂ := ∑ a ∈ Ioc 0 m, A a * BS (N / a)
  let V : ℂ := ∑ b ∈ Ioc 0 m, B b * AS (N / b)
  let T : ℂ := (N : ℂ) * χ.LFunction 1 * H
  have hI (n : ℕ) : Finset.Icc 1 n = Ioc 0 n := by ext a; simp; omega
  have hm : 1 ≤ m := Nat.sqrt_pos.mpr hN
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsm1 : 1 ≤ Real.sqrt (m : ℝ) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using hmR)
  have hmle : (m : ℝ) ≤ Real.sqrt N :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N)

  have hB (n : ℕ) : ‖B n‖ ≤ ‖A n‖ := wu36_norm_pair_le_norm_zetaMul χ ψ n
  have hAnorm : (∑ a ∈ Ioc 0 m, ‖A a‖) ≤ 9 * q * m :=
    sum_Ioc_norm_zetaMul_le_nine_mul_modulus χ hχ hquad m
  have hBnorm : (∑ b ∈ Ioc 0 m, ‖B b‖) ≤ 9 * q * m :=
    (sum_le_sum fun b _ => hB b).trans hAnorm
  have hAweight : (∑ a ∈ Ioc 0 m, ‖A a‖ / Real.sqrt a) ≤ 18 * q * Real.sqrt m :=
    sum_Ioc_norm_zetaMul_div_sqrt_le χ hχ hquad m
  have hBweight : (∑ b ∈ Ioc 0 m, ‖B b‖ / Real.sqrt b) ≤ 18 * q * Real.sqrt m :=
    (sum_le_sum fun b _ =>
      div_le_div_of_nonneg_right (hB b) (Real.sqrt_nonneg _)).trans hAweight
  have hBS (n : ℕ) : ‖BS n‖ ≤ 3 * q * Real.sqrt n := by
    simpa only [hI] using
      norm_sum_Icc_character_pair_convolution_le_three_mul_sqrt ψ (χ * ψ) hψ hprod n

  have hU : ‖U‖ ≤ 54 * (q : ℝ) ^ 2 * Real.sqrt N * Real.sqrt m := by
    calc
      _ ≤ ∑ a ∈ Ioc 0 m, ‖A a‖ * ‖BS (N / a)‖ := by
        simpa only [U, norm_mul] using norm_sum_le (Ioc 0 m) (fun a => A a * BS (N / a))
      _ ≤ ∑ a ∈ Ioc 0 m, ‖A a‖ * (3 * q * (Real.sqrt N / Real.sqrt a)) := by
        apply sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left
          ((hBS _).trans (mul_le_mul_of_nonneg_left (wu36_sqrt_natDiv_le N a) (by positivity)))
          (norm_nonneg _)
      _ = (3 * q * Real.sqrt N) * ∑ a ∈ Ioc 0 m, ‖A a‖ / Real.sqrt a := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a _
        ring
      _ ≤ (3 * q * Real.sqrt N) * (18 * q * Real.sqrt m) :=
        mul_le_mul_of_nonneg_left hAweight (by positivity)
      _ = _ := by ring
  have hV : ‖V - T‖ ≤
      126 * (q : ℝ) ^ 2 * Real.sqrt N * Real.sqrt m + 18 * (q : ℝ) ^ 2 * m := by
    have heq : V - T =
        ∑ b ∈ Ioc 0 m, B b * (AS (N / b) - (N : ℂ) / b * χ.LFunction 1) := by
      dsimp [V, T, H]
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro b _
      ring
    rw [heq]
    calc
      _ ≤ ∑ b ∈ Ioc 0 m,
          ‖B b‖ * ‖AS (N / b) - (N : ℂ) / b * χ.LFunction 1‖ := by
        simpa only [norm_mul] using norm_sum_le (Ioc 0 m)
          (fun b => B b * (AS (N / b) - (N : ℂ) / b * χ.LFunction 1))
      _ ≤ ∑ b ∈ Ioc 0 m,
          ‖B b‖ * (7 * q * (Real.sqrt N / Real.sqrt b) + 2 * q) := by
        apply sum_le_sum
        intro b hb
        exact mul_le_mul_of_nonneg_left
          (wu36_norm_sum_zetaMul_natDiv_sub_main_le χ hχ N b (mem_Ioc.mp hb).1) (norm_nonneg _)
      _ = (7 * q * Real.sqrt N) * (∑ b ∈ Ioc 0 m, ‖B b‖ / Real.sqrt b) +
          (2 * q) * (∑ b ∈ Ioc 0 m, ‖B b‖) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro b _
        ring
      _ ≤ (7 * q * Real.sqrt N) * (18 * q * Real.sqrt m) +
          (2 * q) * (9 * q * m) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hBweight (by positivity))
          (mul_le_mul_of_nonneg_left hBnorm (by positivity))
      _ = _ := by ring

  have hT : ‖T - (N : ℂ) * twoCharacterResidue χ ψ‖ ≤
      18 * (q : ℝ) ^ 2 * ((N : ℝ) / Real.sqrt m) := by
    have htail : ‖H - ψ.LFunction 1 * (χ * ψ).LFunction 1‖ ≤
        9 * q / Real.sqrt m := by
      simpa only [hI, norm_sub_rev] using
        norm_LFunction_one_mul_sub_characterPair_harmonic_le ψ (χ * ψ) hψ hprod hm
    have heq : T - (N : ℂ) * twoCharacterResidue χ ψ =
        (N : ℂ) * χ.LFunction 1 * (H - ψ.LFunction 1 * (χ * ψ).LFunction 1) := by
      dsimp [T, twoCharacterResidue]
      ring
    rw [heq, norm_mul, norm_mul, Complex.norm_natCast]
    calc
      _ ≤ ((N : ℝ) * (2 * q)) * (9 * q / Real.sqrt m) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (norm_LFunction_one_le_two_mul_modulus χ hχ) (by positivity))
          htail (norm_nonneg _) (by positivity)
      _ = _ := by ring

  have hO : ‖AS m * BS m‖ ≤ 27 * (q : ℝ) ^ 2 * m * Real.sqrt m := by
    rw [norm_mul]
    calc
      _ ≤ (9 * q * m) * (3 * q * Real.sqrt m) :=
        mul_le_mul ((norm_sum_le _ _).trans hAnorm) (hBS m) (norm_nonneg _) (by positivity)
      _ = _ := by ring

  have hNdiv : (N : ℝ) / Real.sqrt m ≤ 2 * Real.sqrt N * Real.sqrt m := by
    have hsN : Real.sqrt (N : ℝ) ≤ 2 * m := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have hNle : (N : ℝ) ≤ (m : ℝ) * m + m + m := by
        exact_mod_cast Nat.sqrt_le_add N
      nlinarith
    rw [div_le_iff₀ hsm]
    nlinarith [Real.sq_sqrt hN0.le, Real.sq_sqrt (show (0 : ℝ) ≤ m by positivity),
      mul_le_mul_of_nonneg_left hsN (Real.sqrt_nonneg (N : ℝ))]
  have hmsmall : (m : ℝ) ≤ Real.sqrt N * Real.sqrt m := by
    calc
      (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
      _ ≤ (m : ℝ) * Real.sqrt m :=
        mul_le_mul_of_nonneg_left hsm1 (Nat.cast_nonneg _)
      _ ≤ Real.sqrt N * Real.sqrt m :=
        mul_le_mul_of_nonneg_right hmle hsm.le
  have hOm : (m : ℝ) * Real.sqrt m ≤ Real.sqrt N * Real.sqrt m :=
    mul_le_mul_of_nonneg_right hmle hsm.le
  have heq :
      (∑ n ∈ Ioc 0 N, twoCharacterConvolution χ ψ n) -
        (N : ℂ) * twoCharacterResidue χ ψ =
      U + (V - T) + (T - (N : ℂ) * twoCharacterResidue χ ψ) - AS m * BS m := by
    have hid := sum_Ioc_convolution_eq_sqrt_hyperbola A B N
    have hconv : twoCharacterConvolution χ ψ = A * B := by
      dsimp [twoCharacterConvolution, A, B]
      rw [mul_assoc]
    rw [hconv, hid]
    dsimp [U, V, AS, BS, m]
    ring
  have hpower : Real.sqrt N * Real.sqrt m ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    calc
      _ ≤ Real.sqrt N * Real.sqrt (Real.sqrt N) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmle) (Real.sqrt_nonneg _)
      _ = _ := by
        simp_rw [Real.sqrt_eq_rpow]
        rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
        norm_num
  rw [heq]
  calc
    _ ≤ ‖U‖ + ‖V - T‖ + ‖T - (N : ℂ) * twoCharacterResidue χ ψ‖ + ‖AS m * BS m‖ :=
      (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ (54 * (q : ℝ) ^ 2 * Real.sqrt N * Real.sqrt m) +
        (126 * (q : ℝ) ^ 2 * Real.sqrt N * Real.sqrt m + 18 * (q : ℝ) ^ 2 * m) +
        (18 * (q : ℝ) ^ 2 * ((N : ℝ) / Real.sqrt m)) +
        (27 * (q : ℝ) ^ 2 * m * Real.sqrt m) := by
      exact add_le_add (add_le_add (add_le_add hU hV) hT) hO
    _ ≤ 300 * (q : ℝ) ^ 2 * (Real.sqrt N * Real.sqrt m) := by
      nlinarith only [mul_le_mul_of_nonneg_left hNdiv (show (0 : ℝ) ≤ 18 * (q : ℝ) ^ 2 by positivity),
        mul_le_mul_of_nonneg_left hmsmall (show (0 : ℝ) ≤ 18 * (q : ℝ) ^ 2 by positivity),
        mul_le_mul_of_nonneg_left hOm (show (0 : ℝ) ≤ 27 * (q : ℝ) ^ 2 by positivity),
        mul_nonneg (sq_nonneg (q : ℝ)) (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hsm.le)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpower (by positivity)

theorem norm_twoCharacterResidue_le_eight_mul_modulus_cubed
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) :
    ‖twoCharacterResidue χ ψ‖ ≤ 8 * (q : ℝ) ^ 3 := by
  rw [twoCharacterResidue, norm_mul, norm_mul]
  calc
    _ ≤ ((2 * (q : ℝ)) * (2 * q)) * (2 * q) :=
      mul_le_mul
        (mul_le_mul (norm_LFunction_one_le_two_mul_modulus χ hχ)
          (norm_LFunction_one_le_two_mul_modulus ψ hψ) (norm_nonneg _) (by positivity))
        (norm_LFunction_one_le_two_mul_modulus (χ * ψ) hprod) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end DirichletCharacter

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4QuadraticConvolutionAsymptotic

namespace AnalyticNumberTheory.LargeSieve.Bombieri1965Theorem4

open Complex Finset DirichletCharacter

private theorem wu40_polyaVinogradov_budget_le_twentyfour_mul (q : ℕ) (hq : 1 ≤ q) :
    8 * Real.sqrt q * (1 + Real.log q) ≤ 24 * q := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hlogs := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt (by positivity)] at hlogs
  have hsle : Real.sqrt (q : ℝ) ≤ q :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hsq := Real.sq_sqrt (Nat.cast_nonneg q)
  have hprod := mul_le_mul_of_nonneg_left
    (show 1 + Real.log (q : ℝ) ≤ 1 + 2 * Real.sqrt q by linarith) hs.le
  nlinarith

private theorem wu40_div_natSqrt_le_three_mul_sqrt {X : ℕ} (hX : 1 ≤ X) :
    (X : ℝ) / (X.sqrt : ℝ) ≤ 3 * Real.sqrt X := by
  have hm : 1 ≤ X.sqrt := Nat.sqrt_pos.mpr (by omega)
  have hmR : (1 : ℝ) ≤ X.sqrt := by exact_mod_cast hm
  have hmsq : (X.sqrt : ℝ) ^ 2 ≤ X := by exact_mod_cast Nat.sqrt_le' X
  have hmlt : (X : ℝ) ≤ (X.sqrt : ℝ) * X.sqrt + X.sqrt + X.sqrt := by
    exact_mod_cast Nat.sqrt_le_add X
  have hmle : (X.sqrt : ℝ) ≤ Real.sqrt X :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr hmsq
  have hdiv : (X : ℝ) / (X.sqrt : ℝ) ≤ (X.sqrt : ℝ) + 2 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < X.sqrt)]
    nlinarith
  exact hdiv.trans (by nlinarith)

theorem IsPrimitive.abs_quadratic_convolution_sub_LValue_main_le
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (X : ℕ) :
    |quadraticSiegelConvolutionSummatory χ X - (X : ℝ) * (χ.LFunction 1).re| ≤
      79 * q * Real.sqrt X := by
  have hq : 1 < q := by
    have hq0 := NeZero.ne q
    have hq1 : q ≠ 1 := by
      rintro rfl
      exact hχ (Subsingleton.elim _ _)
    omega
  rcases X.eq_zero_or_pos with rfl | hX
  · simp [quadraticSiegelConvolutionSummatory]
  have hm : 1 ≤ X.sqrt := Nat.sqrt_pos.mpr hX
  have hdisc := hprim.abs_quadraticSiegelConvolutionDiscrepancy_le
    hq hm (Nat.sqrt_le_self X)
  have htail := abs_LFunction_one_re_sub_quadraticHarmonicTruncation_le χ hχ hm
  have hPV := wu40_polyaVinogradov_budget_le_twentyfour_mul q (by omega)
  have hdiv := wu40_div_natSqrt_le_three_mul_sqrt (show 1 ≤ X by omega)
  have hmle : (X.sqrt : ℝ) ≤ Real.sqrt X :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by
      exact_mod_cast Nat.sqrt_le' X)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  calc
    _ = |quadraticSiegelConvolutionDiscrepancy χ X X.sqrt +
        (X : ℝ) * (quadraticHarmonicTruncation χ X.sqrt - (χ.LFunction 1).re)| := by
      congr 1
      unfold quadraticSiegelConvolutionDiscrepancy
      ring
    _ ≤ |quadraticSiegelConvolutionDiscrepancy χ X X.sqrt| +
        (X : ℝ) * |quadraticHarmonicTruncation χ X.sqrt - (χ.LFunction 1).re| := by
      simpa only [abs_mul, abs_of_nonneg (Nat.cast_nonneg X : (0 : ℝ) ≤ X)] using
        abs_add_le (quadraticSiegelConvolutionDiscrepancy χ X X.sqrt)
          ((X : ℝ) * (quadraticHarmonicTruncation χ X.sqrt - (χ.LFunction 1).re))
    _ ≤ (X.sqrt : ℝ) +
        (8 * Real.sqrt q * (1 + Real.log q)) * ((X / X.sqrt : ℕ) : ℝ) +
        (X : ℝ) * (2 * (q : ℝ) / (X.sqrt : ℝ)) := by
      exact add_le_add hdisc (mul_le_mul_of_nonneg_left
        (by simpa only [abs_sub_comm] using htail) (Nat.cast_nonneg X))
    _ ≤ Real.sqrt X + (24 * q) * ((X : ℝ) / (X.sqrt : ℝ)) +
        (X : ℝ) * (2 * (q : ℝ) / (X.sqrt : ℝ)) := by
      gcongr
      exact Nat.cast_div_le
    _ = Real.sqrt X + (26 * q) * ((X : ℝ) / (X.sqrt : ℝ)) := by ring
    _ ≤ Real.sqrt X + (26 * q) * (3 * Real.sqrt X) := by gcongr

    _ ≤ q * Real.sqrt X + (26 * q) * (3 * Real.sqrt X) := by
      exact add_le_add (le_mul_of_one_le_left (Real.sqrt_nonneg _) hqR) le_rfl
    _ = 79 * q * Real.sqrt X := by ring

theorem IsPrimitive.abs_quadratic_convolution_floor_sub_LValue_main_le
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    |quadraticSiegelConvolutionSummatory χ ⌊x⌋₊ - x * (χ.LFunction 1).re| ≤
      81 * q * Real.sqrt x := by
  have hmain := IsPrimitive.abs_quadratic_convolution_sub_LValue_main_le χ hprim hχ ⌊x⌋₊
  have htail := norm_LFunction_one_sub_harmonic_sum_le χ hχ (m := 1) (by norm_num)
  have hnorm : ‖χ.LFunction 1‖ ≤ 2 * q := by
    simpa [DirichletLAbelWeightVariation.cpowWeight] using htail
  have hL : |(χ.LFunction 1).re| ≤ 2 * q := (Complex.abs_re_le_norm _).trans hnorm
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have herror : |(⌊x⌋₊ : ℝ) - x| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hfloor)]
    linarith only [Nat.lt_floor_add_one x]
  have hsqrt : Real.sqrt (⌊x⌋₊ : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hfloor
  have hsqrt1 : 1 ≤ Real.sqrt x :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hx)
  calc
    _ = |(quadraticSiegelConvolutionSummatory χ ⌊x⌋₊ -
          (⌊x⌋₊ : ℝ) * (χ.LFunction 1).re) +
        ((⌊x⌋₊ : ℝ) - x) * (χ.LFunction 1).re| := by congr 1; ring
    _ ≤ |quadraticSiegelConvolutionSummatory χ ⌊x⌋₊ -
          (⌊x⌋₊ : ℝ) * (χ.LFunction 1).re| +
        |(⌊x⌋₊ : ℝ) - x| * |(χ.LFunction 1).re| := by
      simpa only [abs_mul] using
        abs_add_le (quadraticSiegelConvolutionSummatory χ ⌊x⌋₊ -
          (⌊x⌋₊ : ℝ) * (χ.LFunction 1).re)
          (((⌊x⌋₊ : ℝ) - x) * (χ.LFunction 1).re)
    _ ≤ 79 * q * Real.sqrt (⌊x⌋₊ : ℝ) + 1 * (2 * q) := by gcongr
    _ ≤ 79 * q * Real.sqrt x + 1 * (2 * q) := by gcongr

    _ ≤ 79 * q * Real.sqrt x + (2 * q) * Real.sqrt x := by
      exact add_le_add le_rfl (by
        simpa only [one_mul] using
          le_mul_of_one_le_right (by positivity : 0 ≤ 2 * (q : ℝ)) hsqrt1)
    _ = 81 * q * Real.sqrt x := by ring

end AnalyticNumberTheory.LargeSieve.Bombieri1965Theorem4

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4TwoCharacterContinuation

open Complex Finset Filter MeasureTheory Set Asymptotics

open scoped Topology

namespace AnalyticNumberTheory.LargeSieve.Bombieri1965Theorem4

open DirichletCharacter

variable {q : ℕ} [NeZero q]

noncomputable def twoCharacterSummatory (χ ψ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, twoCharacterConvolution χ ψ n

noncomputable def twoCharacterError (χ ψ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  twoCharacterSummatory χ ψ ⌊t⌋₊ - (t : ℂ) * twoCharacterResidue χ ψ

noncomputable def twoCharacterErrorKernel
    (χ ψ : DirichletCharacter ℂ q) (s : ℂ) (t : ℝ) : ℂ :=
  twoCharacterError χ ψ t * (t : ℂ) ^ (-(s + 1))

noncomputable def twoCharacterErrorIntegral
    (χ ψ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), twoCharacterErrorKernel χ ψ s t

noncomputable def twoCharacterCutoffError (χ ψ : DirichletCharacter ℂ q) : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator (twoCharacterError χ ψ)

theorem norm_twoCharacterError_le
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hχquad : χ ^ 2 = 1)
    (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) {t : ℝ} (ht : 1 ≤ t) :
    ‖twoCharacterError χ ψ t‖ ≤ 308 * (q : ℝ) ^ 3 * t ^ (3 / 4 : ℝ) := by
  have hf := Nat.floor_le (show 0 ≤ t by linarith)
  have herror : |(⌊t⌋₊ : ℝ) - t| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Nat.lt_floor_add_one t]
  have he : ‖((⌊t⌋₊ : ℂ) - (t : ℂ)) * twoCharacterResidue χ ψ‖ ≤
      8 * (q : ℝ) ^ 3 := by
    rw [norm_mul]
    have hc : ‖(⌊t⌋₊ : ℂ) - (t : ℂ)‖ ≤ 1 := by
      simpa only [← ofReal_natCast, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using herror
    exact (mul_le_mul hc
      (norm_twoCharacterResidue_le_eight_mul_modulus_cubed χ ψ hχ hψ hprod)
      (norm_nonneg _) (by norm_num)).trans (by simp)
  have hp : (⌊t⌋₊ : ℝ) ^ (3 / 4 : ℝ) ≤ t ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hf (by norm_num)
  have hp1 : 1 ≤ t ^ (3 / 4 : ℝ) := Real.one_le_rpow ht (by norm_num)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqq : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := pow_le_pow_right₀ hq (by norm_num)
  have hn :
      ‖twoCharacterSummatory χ ψ ⌊t⌋₊ - (⌊t⌋₊ : ℂ) * twoCharacterResidue χ ψ‖ ≤
        300 * (q : ℝ) ^ 2 * (⌊t⌋₊ : ℝ) ^ (3 / 4 : ℝ) := by
    have hI : Finset.Icc 1 ⌊t⌋₊ = Finset.Ioc 0 ⌊t⌋₊ :=
      Finset.Icc_add_one_left_eq_Ioc 0 ⌊t⌋₊
    simpa only [twoCharacterSummatory, hI] using
      norm_sum_Ioc_twoCharacterConvolution_sub_residue_main_le χ ψ hχ hχquad hψ hprod ⌊t⌋₊
  calc
    _ = ‖(twoCharacterSummatory χ ψ ⌊t⌋₊ - (⌊t⌋₊ : ℂ) * twoCharacterResidue χ ψ) +
        ((⌊t⌋₊ : ℂ) - (t : ℂ)) * twoCharacterResidue χ ψ‖ := by
      unfold twoCharacterError
      congr 1
      ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ 300 * (q : ℝ) ^ 2 * (⌊t⌋₊ : ℝ) ^ (3 / 4 : ℝ) + 8 * (q : ℝ) ^ 3 := by
      exact add_le_add hn he
    _ ≤ 300 * (q : ℝ) ^ 3 * t ^ (3 / 4 : ℝ) +
        8 * (q : ℝ) ^ 3 * t ^ (3 / 4 : ℝ) := by
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hqq (by norm_num)) hp
          (by positivity) (by positivity)
      · simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hp1 (show (0 : ℝ) ≤ 8 * (q : ℝ) ^ 3 by positivity)
    _ = _ := by ring

theorem measurable_twoCharacterError (χ ψ : DirichletCharacter ℂ q) :
    Measurable (twoCharacterError χ ψ) :=
  ((StronglyMeasurable.of_discrete (f := twoCharacterSummatory χ ψ)).measurable.comp
    measurable_id.nat_floor).sub (Complex.measurable_ofReal.mul_const _)

theorem measurable_twoCharacterCutoffError (χ ψ : DirichletCharacter ℂ q) :
    Measurable (twoCharacterCutoffError χ ψ) :=
  (measurable_twoCharacterError χ ψ).indicator measurableSet_Ioi

theorem norm_twoCharacterCutoffError_le
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hχquad : χ ^ 2 = 1)
    (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) (t : ℝ) :
    ‖twoCharacterCutoffError χ ψ t‖ ≤ 308 * (q : ℝ) ^ 3 * |t| ^ (3 / 4 : ℝ) := by
  by_cases ht : 1 < t
  · simpa [twoCharacterCutoffError, ht, abs_of_pos (lt_trans zero_lt_one ht)] using
      norm_twoCharacterError_le χ ψ hχ hχquad hψ hprod ht.le
  · simp only [twoCharacterCutoffError, Set.mem_Ioi, ht, not_false_eq_true,
      indicator_of_notMem, norm_zero]
    positivity

theorem locallyIntegrable_twoCharacterCutoffError
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hχquad : χ ^ 2 = 1)
    (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) :
    LocallyIntegrable (twoCharacterCutoffError χ ψ) := by
  have hc : Continuous (fun t : ℝ => 308 * (q : ℝ) ^ 3 * |t| ^ (3 / 4 : ℝ)) :=
    continuous_const.mul (continuous_abs.rpow_const (by norm_num))
  refine hc.locallyIntegrable.mono
    (measurable_twoCharacterCutoffError χ ψ).aestronglyMeasurable ?_
  filter_upwards [] with t
  exact (norm_twoCharacterCutoffError_le χ ψ hχ hχquad hψ hprod t).trans
    (Real.le_norm_self _)

theorem twoCharacterCutoffError_isBigO_atTop
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hχquad : χ ^ 2 = 1)
    (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) :
    twoCharacterCutoffError χ ψ =O[atTop] (fun t : ℝ => t ^ (3 / 4 : ℝ)) := by
  refine isBigO_iff.mpr ⟨308 * (q : ℝ) ^ 3, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [abs_of_nonneg ht, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht _)] using
    norm_twoCharacterCutoffError_le χ ψ hχ hχquad hψ hprod t

theorem twoCharacterCutoffError_isBigO_zero
    (χ ψ : DirichletCharacter ℂ q) (b : ℝ) :
    twoCharacterCutoffError χ ψ =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ b) := by
  refine isBigO_iff.mpr ⟨0, ?_⟩
  filter_upwards [((eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds)] with t ht
  simp [twoCharacterCutoffError, not_lt.mpr ht.le]

private theorem wu37_cutoff_mellin_kernel (χ ψ : DirichletCharacter ℂ q) (s : ℂ) :
    (fun t : ℝ => (t : ℂ) ^ (-s - 1) • twoCharacterCutoffError χ ψ t) =
      (Ioi (1 : ℝ)).indicator (twoCharacterErrorKernel χ ψ s) := by
  funext t
  by_cases ht : 1 < t
  · simp [twoCharacterCutoffError, twoCharacterErrorKernel, ht,
      smul_eq_mul, sub_eq_add_neg, mul_comm, add_comm]
  · simp [twoCharacterCutoffError, ht]

theorem mellin_twoCharacterCutoffError (χ ψ : DirichletCharacter ℂ q) (s : ℂ) :
    mellin (twoCharacterCutoffError χ ψ) (-s) = twoCharacterErrorIntegral χ ψ s := by
  rw [mellin, wu37_cutoff_mellin_kernel, setIntegral_indicator measurableSet_Ioi]
  simp only [Ioi_inter_Ioi, max_eq_right (show (0 : ℝ) ≤ 1 by norm_num)]
  rfl

theorem integrableOn_twoCharacterErrorKernel
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hχquad : χ ^ 2 = 1)
    (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) {s : ℂ} (hs : 3 / 4 < s.re) :
    IntegrableOn (twoCharacterErrorKernel χ ψ s) (Ioi (1 : ℝ)) := by
  have h : MellinConvergent (twoCharacterCutoffError χ ψ) (-s) := by
    apply mellinConvergent_of_isBigO_rpow
      ((locallyIntegrable_twoCharacterCutoffError χ ψ hχ hχquad hψ hprod).locallyIntegrableOn _)
      (a := -(3 / 4)) (b := -s.re - 1)
    · simpa using twoCharacterCutoffError_isBigO_atTop χ ψ hχ hχquad hψ hprod
    · simp only [neg_re]; linarith
    · exact twoCharacterCutoffError_isBigO_zero χ ψ _
    · simp only [neg_re]; linarith
  rw [MellinConvergent, wu37_cutoff_mellin_kernel,
    integrableOn_indicator_iff
      (show NullMeasurableSet (Ioi (1 : ℝ)) volume from measurableSet_Ioi.nullMeasurableSet)] at h
  simpa only [Ioi_inter_Ioi, max_eq_left (show (0 : ℝ) ≤ 1 by norm_num)] using h

theorem differentiableAt_twoCharacterErrorIntegral
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hχquad : χ ^ 2 = 1)
    (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) {s : ℂ} (hs : 3 / 4 < s.re) :
    DifferentiableAt ℂ (twoCharacterErrorIntegral χ ψ) s := by
  have hm : DifferentiableAt ℂ (mellin (twoCharacterCutoffError χ ψ)) (-s) := by
    apply mellin_differentiableAt_of_isBigO_rpow
      ((locallyIntegrable_twoCharacterCutoffError χ ψ hχ hχquad hψ hprod).locallyIntegrableOn _)
      (a := -(3 / 4)) (b := -s.re - 1)
    · simpa using twoCharacterCutoffError_isBigO_atTop χ ψ hχ hχquad hψ hprod
    · simp only [neg_re]; linarith
    · exact twoCharacterCutoffError_isBigO_zero χ ψ _
    · simp only [neg_re]; linarith
  simpa only [Function.comp_def, mellin_twoCharacterCutoffError] using
    hm.comp s differentiableAt_id.neg

theorem twoCharacterSummatory_isBigO
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hχquad : χ ^ 2 = 1)
    (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) :
    twoCharacterSummatory χ ψ =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  refine isBigO_iff.mpr ⟨308 * (q : ℝ) ^ 3 + ‖twoCharacterResidue χ ψ‖, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n : ℝ) ^ (3 / 4 : ℝ) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have he := norm_twoCharacterError_le χ ψ hχ hχquad hψ hprod hnR
  simp only [twoCharacterError, Nat.floor_natCast, ofReal_natCast] at he
  have ht := norm_add_le
    (twoCharacterSummatory χ ψ n - (n : ℂ) * twoCharacterResidue χ ψ)
    ((n : ℂ) * twoCharacterResidue χ ψ)
  rw [sub_add_cancel, norm_mul, Complex.norm_natCast] at ht
  simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  nlinarith [mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ 308 * (q : ℝ) ^ 3 by positivity)]

private theorem wu37_mul_error_cpow (t : ℝ) (ht : 0 < t) (s : ℂ) :
    (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
  calc
    _ = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [cpow_one]
    _ = (t : ℂ) ^ ((1 : ℂ) + -(s + 1)) :=
      (cpow_add _ _ (ofReal_ne_zero.mpr ht.ne')).symm
    _ = _ := by congr 1; ring

private theorem wu37_summatory_kernel_split
    (χ ψ : DirichletCharacter ℂ q) (s : ℂ) {t : ℝ} (ht : 1 < t) :
    twoCharacterSummatory χ ψ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)) =
      twoCharacterErrorKernel χ ψ s t +
        twoCharacterResidue χ ψ * (t : ℂ) ^ (-s) := by
  rw [twoCharacterErrorKernel, twoCharacterError, sub_mul,
    ← wu37_mul_error_cpow t (by linarith) s]
  ring

theorem twoCharacter_product_eq_errorIntegral_of_one_lt_re
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hχquad : χ ^ 2 = 1)
    (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * χ.LFunction s * ψ.LFunction s * (χ * ψ).LFunction s =
      twoCharacterResidue χ ψ * s / (s - 1) + s * twoCharacterErrorIntegral χ ψ s := by
  have hid := LSeries_eq_mul_integral (twoCharacterConvolution χ ψ)
    (r := 1) (by norm_num) hs (LSeriesSummable_twoCharacterConvolution χ ψ hs)
    (twoCharacterSummatory_isBigO χ ψ hχ hχquad hψ hprod)
  rw [LSeries_twoCharacterConvolution_eq_LFunction_product χ ψ hs] at hid
  change _ = s * ∫ t in Ioi (1 : ℝ),
    twoCharacterSummatory χ ψ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)) at hid
  have hsplit :
      (∫ t in Ioi (1 : ℝ), twoCharacterSummatory χ ψ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))) =
        twoCharacterErrorIntegral χ ψ s +
          twoCharacterResidue χ ψ * (-(1 : ℂ) / (-s + 1)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => wu37_summatory_kernel_split χ ψ s ht)]
    rw [integral_add
      (integrableOn_twoCharacterErrorKernel χ ψ hχ hχquad hψ hprod (by linarith))
      ((integrableOn_Ioi_cpow_of_lt (by simpa using (neg_lt_neg hs))
        (by norm_num : (0 : ℝ) < 1)).const_mul (twoCharacterResidue χ ψ)),
      integral_const_mul, integral_Ioi_cpow_of_lt (by simpa using (neg_lt_neg hs))
        (by norm_num : (0 : ℝ) < 1)]
    simp only [ofReal_one, one_cpow]
    rfl
  rw [hid, hsplit, show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg]
  ring

theorem twoCharacter_regularized_product_eq_errorIntegral
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hχquad : χ ^ 2 = 1)
    (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) {s : ℂ} (hs : 3 / 4 < s.re) :
    riemannZeta₁ s * χ.LFunction s * ψ.LFunction s * (χ * ψ).LFunction s =
      twoCharacterResidue χ ψ * s + (s - 1) * s * twoCharacterErrorIntegral χ ψ s := by
  let U : Set ℂ := {z | 3 / 4 < z.re}
  let F : ℂ → ℂ := fun z => twoCharacterResidue χ ψ * z +
    (z - 1) * z * twoCharacterErrorIntegral χ ψ z
  let G : ℂ → ℂ := fun z =>
    riemannZeta₁ z * χ.LFunction z * ψ.LFunction z * (χ * ψ).LFunction z
  have hUopen : IsOpen U := isOpen_re_gt (3 / 4)
  have hFdiff : DifferentiableOn ℂ F U := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    have hE := differentiableAt_twoCharacterErrorIntegral χ ψ hχ hχquad hψ hprod hz
    dsimp [F]
    fun_prop
  have hF : AnalyticOnNhd ℂ F U := hFdiff.analyticOnNhd hUopen
  have hG : AnalyticOnNhd ℂ G U :=
    (((differentiable_riemannZeta₁.mul (χ.differentiable_LFunction hχ)).mul
      (ψ.differentiable_LFunction hψ)).mul
        ((χ * ψ).differentiable_LFunction hprod)).differentiableOn.analyticOnNhd hUopen
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt (3 / 4)).isPreconnected
  have htwo : (2 : ℂ) ∈ U := by norm_num [U]
  have hevent : G =ᶠ[𝓝 (2 : ℂ)] F := by
    have htwo_re : (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by norm_num
    filter_upwards [(isOpen_re_gt 1).mem_nhds htwo_re] with z hz
    change 1 < z.re at hz
    have hz1 : z ≠ 1 := by
      intro h
      rw [h] at hz
      norm_num at hz
    have hzeta : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz1),
        one_mul]
    have hid := twoCharacter_product_eq_errorIntegral_of_one_lt_re χ ψ hχ hχquad hψ hprod hz
    dsimp [F, G]
    rw [hzeta]
    calc
      _ = (z - 1) * (riemannZeta z * χ.LFunction z * ψ.LFunction z *
          (χ * ψ).LFunction z) := by ring
      _ = _ := by rw [hid]; field_simp
  exact hG.eqOn_of_preconnected_of_eventuallyEq hF hpre htwo hevent hs

theorem twoCharacter_product_eq_errorIntegral
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hχquad : χ ^ 2 = 1)
    (hψ : ψ ≠ 1) (hprod : χ * ψ ≠ 1) {s : ℂ} (hs : 3 / 4 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s * χ.LFunction s * ψ.LFunction s * (χ * ψ).LFunction s =
      twoCharacterResidue χ ψ * s / (s - 1) + s * twoCharacterErrorIntegral χ ψ s := by
  have h := twoCharacter_regularized_product_eq_errorIntegral χ ψ hχ hχquad hψ hprod hs
  rw [riemannZeta_eq_inv_sub_mul hs1]
  calc
    _ = (s - 1)⁻¹ *
        (riemannZeta₁ s * χ.LFunction s * ψ.LFunction s * (χ * ψ).LFunction s) := by ring
    _ = _ := by rw [h]; field_simp

end AnalyticNumberTheory.LargeSieve.Bombieri1965Theorem4

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4TwoCharacterValueUpperBound

open Complex Finset

namespace DirichletCharacter

variable {q Q : ℕ}

theorem norm_LFunction_one_le_log_add_three [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖χ.LFunction 1‖ ≤ Real.log q + 3 := by
  have hsum : ‖∑ n ∈ Ioc 0 q, χ n / (n : ℂ)‖ ≤ 1 + Real.log q := by
    calc
      _ ≤ ∑ n ∈ Ioc 0 q, ‖χ n / (n : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Ioc 0 q, (n : ℝ)⁻¹ := by
        apply sum_le_sum
        intro n _
        rw [norm_div, Complex.norm_natCast, ← one_div]
        exact div_le_div_of_nonneg_right (norm_le_one χ n) (Nat.cast_nonneg n)
      _ = (harmonic q : ℝ) := by
        have hI : Ioc 0 q = Icc 1 q := by ext n; simp; omega
        rw [hI]
        simpa only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
          congrArg (fun x : ℚ => (x : ℝ)) (harmonic_eq_sum_Icc (n := q)).symm
      _ ≤ 1 + Real.log q := by exact_mod_cast harmonic_le_one_add_log q
  have htail : ‖χ.LFunction 1 - ∑ n ∈ Ioc 0 q, χ n / (n : ℂ)‖ ≤ 2 :=
    (norm_LFunction_one_sub_sum_Ioc_div_le χ hχ q).trans
      ((div_le_iff₀ (by positivity)).mpr (by linarith))
  calc
    ‖χ.LFunction 1‖ ≤
        ‖χ.LFunction 1 - ∑ n ∈ Ioc 0 q, χ n / (n : ℂ)‖ +
          ‖∑ n ∈ Ioc 0 q, χ n / (n : ℂ)‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (χ.LFunction 1 - ∑ n ∈ Ioc 0 q, χ n / (n : ℂ))
        (∑ n ∈ Ioc 0 q, χ n / (n : ℂ))
    _ ≤ 2 + (1 + Real.log q) := add_le_add htail hsum
    _ = Real.log q + 3 := by ring

theorem norm_inductionEulerProduct_one_le_one_add_log
    (χ : DirichletCharacter ℂ q) (Q : ℕ) [NeZero Q] :
    ‖inductionEulerProduct χ Q 1‖ ≤ 1 + Real.log Q := by
  have h := norm_inductionEulerProduct_le χ Q 1
  simp only [ofReal_one, Real.rpow_neg_one] at h
  exact h.trans (prod_one_add_inv_primeFactors_le_one_add_log Q
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)))

theorem log_add_three_le_subpower {a x : ℝ} (ha : 0 < a) (hx : 1 ≤ x) :
    Real.log x + 3 ≤ (3 + 1 / a) * x ^ a := by
  have hp : 1 ≤ x ^ a := Real.one_le_rpow hx ha.le
  have hl := Real.log_le_rpow_div (by linarith : 0 ≤ x) ha
  calc
    Real.log x + 3 ≤ x ^ a / a + 3 * x ^ a := by linarith
    _ = (3 + 1 / a) * x ^ a := by ring

theorem norm_LFunction_one_le_subpower [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {a : ℝ} (ha : 0 < a) :
    ‖χ.LFunction 1‖ ≤ (3 + 1 / a) * (q : ℝ) ^ a :=
  (norm_LFunction_one_le_log_add_three χ hχ).trans
    (log_add_three_le_subpower ha (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)))

theorem norm_inductionEulerProduct_one_le_subpower
    (χ : DirichletCharacter ℂ q) (Q : ℕ) [NeZero Q] {a : ℝ} (ha : 0 < a) :
    ‖inductionEulerProduct χ Q 1‖ ≤ (3 + 1 / a) * (Q : ℝ) ^ a := by
  have h := norm_inductionEulerProduct_one_le_one_add_log χ Q
  exact (h.trans (by linarith : 1 + Real.log Q ≤ Real.log Q + 3)).trans
    (log_add_three_le_subpower ha (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)))

theorem norm_LFunction_one_eq_re_of_quadratic [NeZero q]
    {χ : DirichletCharacter ℂ q} (hquad : χ ^ 2 = 1) (hχ : χ ≠ 1) :
    ‖χ.LFunction 1‖ = (χ.LFunction 1).re := by
  have hr : χ.LFunction 1 = ((χ.LFunction 1).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using LFunction_apply_one_im_eq_zero_of_sq_eq_one hquad hχ
  calc
    _ = ‖((χ.LFunction 1).re : ℂ)‖ := congrArg norm hr
    _ = _ := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (LFunction_apply_one_re_pos_of_sq_eq_one hquad hχ)]

theorem twoCharacterResidue_re_le_original_value_mul_subpower
    [NeZero q] [NeZero Q] (hq : q ∣ Q)
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ Q)
    (hχ : χ ≠ 1) (hquad : χ ^ 2 = 1) (hψ : ψ ≠ 1)
    (hprod : changeLevel hq χ * ψ ≠ 1) {a : ℝ} (ha : 0 < a) :
    (twoCharacterResidue (changeLevel hq χ) ψ).re ≤
      (χ.LFunction 1).re * ((3 + 1 / a) ^ 3 * (Q : ℝ) ^ (3 * a)) := by
  have hE := norm_inductionEulerProduct_one_le_subpower χ Q ha
  have hψB := norm_LFunction_one_le_subpower ψ hψ ha
  have hprodB := norm_LFunction_one_le_subpower (changeLevel hq χ * ψ) hprod ha
  have hχpos := LFunction_apply_one_re_pos_of_sq_eq_one hquad hχ
  calc
    _ ≤ ‖twoCharacterResidue (changeLevel hq χ) ψ‖ := re_le_norm _
    _ = (χ.LFunction 1).re * ‖inductionEulerProduct χ Q 1‖ *
        ‖ψ.LFunction 1‖ * ‖(changeLevel hq χ * ψ).LFunction 1‖ := by
      rw [twoCharacterResidue, LFunction_changeLevel hq χ (Or.inl hχ)]
      simp only [norm_mul, inductionEulerProduct,
        norm_LFunction_one_eq_re_of_quadratic hquad hχ]
    _ ≤ (χ.LFunction 1).re * ((3 + 1 / a) * (Q : ℝ) ^ a) *
        ((3 + 1 / a) * (Q : ℝ) ^ a) * ((3 + 1 / a) * (Q : ℝ) ^ a) := by
      gcongr
    _ = _ := by
      rw [mul_comm (3 : ℝ) a, Real.rpow_mul (Nat.cast_nonneg Q)]
      norm_num
      ring

end DirichletCharacter

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PrimitiveCharacterElementaryPeriodBound

namespace AnalyticNumberTheory.LargeSieve

open Finset

open scoped BigOperators

noncomputable section

theorem primitiveCharacter_ne_one {q : ℕ} (hq : 1 < q)
    (χ : PrimitiveCharacter q) : χ.1 ≠ 1 := by
  let : NeZero q := ⟨by omega⟩
  intro hχ
  have hc : χ.1.conductor = 1 :=
    (DirichletCharacter.eq_one_iff_conductor_eq_one).mp hχ
  have hp : χ.1.conductor = q := χ.2
  omega

theorem primitiveCharacter_sum_zmod_eq_zero {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : PrimitiveCharacter q) :
    ∑ a : ZMod q, χ.1 a = 0 := by
  exact MulChar.sum_eq_zero_of_ne_one (primitiveCharacter_ne_one hq χ)

theorem primitiveCharacter_sum_range_period_eq_zero {q : ℕ} (hq : 1 < q)
    (χ : PrimitiveCharacter q) :
    ∑ n ∈ range q, χ.1 (n : ZMod q) = 0 := by
  let : NeZero q := ⟨by omega⟩
  rw [← sum_zmod_eq_sum_range]
  exact primitiveCharacter_sum_zmod_eq_zero hq χ

private theorem wu176_sum_range_mul_period_eq_zero {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) (q : ℕ) (hperiod : ∀ k n, f (k * q + n) = f n)
    (hzero : ∑ n ∈ range q, f n = 0) :
    ∀ k : ℕ, ∑ n ∈ range (k * q), f n = 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih, zero_add]
      rw [← hzero]
      exact Finset.sum_congr rfl fun n _ => hperiod k n

theorem primitiveCharacter_prefix_norm_le {q M : ℕ} (hq : 1 < q)
    (χ : PrimitiveCharacter q) :
    ‖∑ n ∈ range M, χ.1 (n : ZMod q)‖ ≤ q := by
  have hperiod : ∀ k n : ℕ,
      χ.1 ((k * q + n : ℕ) : ZMod q) = χ.1 (n : ZMod q) := by
    intro k n
    congr 1
    simp
  have hblocks : ∀ k : ℕ,
      ∑ n ∈ range (k * q), χ.1 (n : ZMod q) = 0 :=
    wu176_sum_range_mul_period_eq_zero (fun n : ℕ => χ.1 (n : ZMod q)) q hperiod
      (primitiveCharacter_sum_range_period_eq_zero hq χ)
  rw [← Nat.div_add_mod M q, Nat.mul_comm q (M / q), sum_range_add,
    hblocks, zero_add]
  calc
    ‖∑ n ∈ range (M % q), χ.1 (((M / q) * q + n : ℕ) : ZMod q)‖
        ≤ ∑ n ∈ range (M % q), ‖χ.1 (((M / q) * q + n : ℕ) : ZMod q)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ range (M % q), (1 : ℝ) := by
      exact sum_le_sum fun n _ => DirichletCharacter.norm_le_one χ.1 _
    _ = (M % q : ℕ) := by simp
    _ ≤ q := by
      exact_mod_cast Nat.le_of_lt (Nat.mod_lt M (by omega))

theorem primitiveCharacter_interval_norm_le_two_mul {q A B : ℕ} (hq : 1 < q)
    (χ : PrimitiveCharacter q) :
    ‖∑ n ∈ Ico A B, χ.1 (n : ZMod q)‖ ≤ 2 * q := by
  by_cases hAB : A ≤ B
  · rw [sum_Ico_eq_sub _ hAB]
    calc
      ‖(∑ n ∈ range B, χ.1 (n : ZMod q)) -
          ∑ n ∈ range A, χ.1 (n : ZMod q)‖
          ≤ ‖∑ n ∈ range B, χ.1 (n : ZMod q)‖ +
              ‖∑ n ∈ range A, χ.1 (n : ZMod q)‖ := norm_sub_le _ _
      _ ≤ q + q := add_le_add
        (primitiveCharacter_prefix_norm_le hq χ)
        (primitiveCharacter_prefix_norm_le hq χ)
      _ = 2 * q := by ring
  · rw [Finset.Ico_eq_empty (by omega)]
    simp

private theorem wu176_finite_summation_by_parts (f : ℕ → ℂ) (w : ℕ → ℂ) (M : ℕ) :
    (∑ k ∈ range M, w k * f k) =
      w M * (∑ k ∈ range M, f k) +
        ∑ k ∈ range M,
          (w k - w (k + 1)) * (∑ j ∈ range (k + 1), f j) := by
  induction M with
  | zero => simp
  | succ M ih =>
      simp only [sum_range_succ, ih]
      ring

private theorem wu176_shifted_prefix_eq_Ico (f : ℕ → ℂ) (N : ℕ) :
    (∑ k ∈ range N, f (k + 1)) = ∑ m ∈ Ico 1 (N + 1), f m := by
  simpa [Nat.add_comm] using (Finset.sum_Ico_add f 0 N 1)

theorem primitiveCharacter_logWeight_range_norm_le {q M : ℕ} (hq : 1 < q)
    (χ : PrimitiveCharacter q) :
    ‖∑ k ∈ range M,
        (Real.log (k + 1) : ℂ) * χ.1 ((k + 1 : ℕ) : ZMod q)‖
      ≤ 4 * q * Real.log (M + 1) := by
  let f : ℕ → ℂ := fun k => χ.1 ((k + 1 : ℕ) : ZMod q)
  let w : ℕ → ℂ := fun k => (Real.log (k + 1) : ℂ)
  let S : ℕ → ℂ := fun n => ∑ k ∈ range n, f k
  have hS (n : ℕ) : ‖S n‖ ≤ 2 * q := by
    change ‖∑ k ∈ range n, χ.1 ((k + 1 : ℕ) : ZMod q)‖ ≤ 2 * q
    rw [wu176_shifted_prefix_eq_Ico (fun m : ℕ => χ.1 (m : ZMod q)) n]
    exact primitiveCharacter_interval_norm_le_two_mul hq χ
  have hwmono (k : ℕ) : Real.log (k + 1) ≤ Real.log (k + 2) := by
    apply Real.strictMonoOn_log.monotoneOn
    · change 0 < (k : ℝ) + 1
      positivity
    · change 0 < (k : ℝ) + 2
      positivity
    · exact_mod_cast (by omega : k + 1 ≤ k + 2)
  have htel (N : ℕ) :
      (∑ k ∈ range N,
          (Real.log (k + 2) - Real.log (k + 1))) = Real.log (N + 1) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      Finset.sum_range_sub (fun k : ℕ => Real.log ((k : ℝ) + 1)) N
  have hlognonneg (n : ℕ) : 0 ≤ Real.log ((n : ℝ) + 1) := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Real.log_natCast_nonneg (n + 1)
  rw [show (∑ k ∈ range M,
      (Real.log (k + 1) : ℂ) * χ.1 ((k + 1 : ℕ) : ZMod q)) =
      ∑ k ∈ range M, w k * f k by rfl,
    wu176_finite_summation_by_parts f w M]
  calc
    ‖w M * S M + ∑ k ∈ range M, (w k - w (k + 1)) * S (k + 1)‖
        ≤ ‖w M * S M‖ +
            ‖∑ k ∈ range M, (w k - w (k + 1)) * S (k + 1)‖ :=
      norm_add_le _ _
    _ ≤ Real.log (M + 1) * (2 * q) +
          ∑ k ∈ range M,
            (Real.log (k + 2) - Real.log (k + 1)) * (2 * q) := by
      apply add_le_add
      · rw [norm_mul, show ‖w M‖ = Real.log (M + 1) by
          simp [w, abs_of_nonneg (hlognonneg M)]]
        exact mul_le_mul_of_nonneg_left (hS M) (hlognonneg M)
      · refine le_trans (norm_sum_le _ _) ?_
        apply sum_le_sum
        intro k hk
        rw [norm_mul]
        have habs : ‖w k - w (k + 1)‖ =
            Real.log (k + 2) - Real.log (k + 1) := by
          have hwk1 : w (k + 1) = (Real.log ((k : ℝ) + 2) : ℂ) := by
            simp only [w, Nat.cast_add, Nat.cast_one]
            congr 2; ring
          rw [show w k = (Real.log ((k : ℝ) + 1) : ℂ) by rfl, hwk1,
            ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          rw [abs_of_nonpos (sub_nonpos.mpr (hwmono k))]
          ring
        rw [habs]
        exact mul_le_mul_of_nonneg_left (hS (k + 1)) (sub_nonneg.mpr (hwmono k))
    _ = Real.log (M + 1) * (2 * q) + Real.log (M + 1) * (2 * q) := by
      rw [← sum_mul, htel]
    _ = 4 * q * Real.log (M + 1) := by ring

theorem primitiveCharacter_logWeight_Icc_norm_le {q M : ℕ} (hq : 1 < q)
    (χ : PrimitiveCharacter q) :
    ‖∑ m ∈ Icc 1 M, (Real.log m : ℂ) * χ.1 (m : ZMod q)‖
      ≤ 4 * q * Real.log (M + 1) := by
  have hsets : Icc 1 M = Ico 1 (M + 1) := by
    simpa using (Finset.Ico_succ_right_eq_Icc (1 : ℕ) M).symm
  rw [hsets, ← wu176_shifted_prefix_eq_Ico
    (fun m : ℕ => (Real.log m : ℂ) * χ.1 (m : ZMod q)) M]
  simpa only [Nat.cast_add, Nat.cast_one] using
    primitiveCharacter_logWeight_range_norm_le hq χ

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWLargeSupportBound

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem sum_abs_largeSupportPairs_le {k : ℕ} (hk : 1 ≤ k) {T Y : ℝ}
    (hT : 1 ≤ T) (hY : 0 < Y)
    (N : Finset ℕ) (hN : N ⊆ Ioc 0 ⌊T⌋₊) (β : ℕ → ℝ)
    (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) :
    (∑ p ∈ largeSupportPairs N Y, |β p.1 * β p.2|) ≤
      T ^ 2 * (1 + Real.log T) ^ (k ^ 2 - 1) *
        Real.sqrt (2 / Real.sqrt Y) := by
  have hT0 : 0 ≤ T := by linarith
  have hcard :
      Real.sqrt ((largeSupportPairs N Y).card : ℝ) ≤
        T * Real.sqrt (2 / Real.sqrt Y) := by
    calc
      _ ≤ Real.sqrt (2 * T ^ 2 / Real.sqrt Y) :=
        Real.sqrt_le_sqrt (card_largeSupportPairs_le hT0 hY N hN)
      _ = Real.sqrt (T ^ 2 * (2 / Real.sqrt Y)) := by congr 1; ring
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT0]
  calc
    _ ≤ Real.sqrt ((largeSupportPairs N Y).card : ℝ) * ∑ n ∈ N, β n ^ 2 :=
      sum_abs_pair_mul_le_sqrt_card N (largeSupportPairs N Y) (filter_subset _ _) β
    _ ≤ (T * Real.sqrt (2 / Real.sqrt Y)) *
        (T * (1 + Real.log T) ^ (k ^ 2 - 1)) :=
      mul_le_mul hcard (sum_alpha_sq_le_fouvryTau hk hT N hN β hβ)
        (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    _ = _ := by ring

theorem mem_largeSupportPairs_of_wOriginalTuple {N Q : Finset ℕ} {a : ℤ}
    {t : WOriginalTuple} (ht : t ∈ wOriginalTuples N Q a) {Y : ℝ}
    (hlarge : Y < ((wGCDData t.1.1 t.1.2 t.2.1 t.2.2).d₁ : ℝ)) :
    t.2 ∈ largeSupportPairs N Y :=
  mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp ht).1).2, hlarge⟩

theorem wMaskedOriginal_abs_le_largeSupport
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M T Y x : ℝ,
      1 ≤ M → 1 ≤ T → 0 < Y → 1 ≤ x → M * T ≤ x →
      ∀ N Q : Finset ℕ, N ⊆ Ioc 0 ⌊T⌋₊ →
      ∀ β c : ℕ → ℝ, (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
        (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ x → (∀ n ∈ N, β n ≠ 0 → ¬(n : ℤ) ∣ a) →
      ∀ P : WOriginalTuple → Prop,
        (∀ t ∈ wOriginalTuples N Q a, P t →
          Y < ((wGCDData t.1.1 t.1.2 t.2.1 t.2.2).d₁ : ℝ)) →
      |wMaskedOriginal M N Q β c a P| ≤ C * M * x ^ ε *
        (T ^ 2 * (1 + Real.log T) ^ (k ^ 2 - 1) *
          Real.sqrt (2 / Real.sqrt Y)) := by
  obtain ⟨C, hC, hb⟩ := wMaskedOriginal_abs_le_pair_mass j hε
  refine ⟨C, hC, ?_⟩
  intro M T Y x hM hT hY hx hMT N Q hN β c hβ hc a ha hs P hP
  exact (hb M T x hM hT hx hMT N Q hN β c hc a ha hs
    (largeSupportPairs N Y) (filter_subset _ _) P
    (fun t ht hp => mem_largeSupportPairs_of_wOriginalTuple ht (hP t ht hp))).trans
      (mul_le_mul_of_nonneg_left (sum_abs_largeSupportPairs_le hk hT hY N hN β hβ)
        (by positivity))

theorem wMaskedZeroMode_abs_le_largeSupport
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {T L Y : ℝ}
    (hT : 1 ≤ T) (hL : 1 ≤ L) (hY : 0 < Y)
    (M : ℝ) (N Q : Finset ℕ)
    (hN : N ⊆ Ioc 0 ⌊T⌋₊) (hQ : Q ⊆ Ioc 0 ⌊L⌋₊)
    (β c : ℕ → ℝ) (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) (a : ℤ)
    (P : WOriginalTuple → Prop)
    (hP : ∀ t ∈ wOriginalTuples N Q a, P t →
      Y < ((wGCDData t.1.1 t.1.2 t.2.1 t.2.2).d₁ : ℝ)) :
    |wMaskedZeroMode M N Q β c a P| ≤
      |M * dyadicCutoffMass| *
        (T ^ 2 * (1 + Real.log T) ^ (k ^ 2 - 1) *
          Real.sqrt (2 / Real.sqrt Y)) *
        (1 + Real.log L) ^ (2 * j ^ 2 + 1) := by
  apply (wMaskedZeroMode_abs_le_pair_mass j hL M N Q hQ β c hc a P
    (largeSupportPairs N Y)
    (fun t ht hp => mem_largeSupportPairs_of_wOriginalTuple ht (hP t ht hp))).trans
  apply mul_le_mul_of_nonneg_right _ (by have := Real.log_nonneg hL; positivity)
  exact mul_le_mul_of_nonneg_left (sum_abs_largeSupportPairs_le hk hT hY N hN β hβ)
    (abs_nonneg _)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end
