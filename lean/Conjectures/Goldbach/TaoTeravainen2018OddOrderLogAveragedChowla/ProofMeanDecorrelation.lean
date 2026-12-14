import Mathlib.Basic.ENNReal.Inv
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofBirkhoffLp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.Dynamics.Ergodic.RadonNikodym
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Data/ENNReal/Inv.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

open scoped ENNReal NNReal

namespace ENNReal

/-- Restricting a nonnegative function to the levels above `1 / (n + 1)` is monotone in `n`. -/
theorem monotone_indicator_inv_natCast_add_one_le {X : Type*} (f : X → ℝ≥0∞) :
    Monotone (fun n : ℕ => {x | (n + 1 : ℝ≥0∞)⁻¹ ≤ f x}.indicator f) := by
  intro m n hmn
  exact Set.indicator_le_indicator_of_subset
    (fun x hx => (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans hx)
    (fun _ => bot_le)

/-- The restrictions to the levels above `1 / (n + 1)` exhaust any nonnegative function. -/
theorem iSup_indicator_inv_natCast_add_one_le {X : Type*} (f : X → ℝ≥0∞) :
    (fun x => ⨆ n : ℕ, {x | (n + 1 : ℝ≥0∞)⁻¹ ≤ f x}.indicator f x) = f := by
  classical
  funext x
  apply le_antisymm
  · exact iSup_le fun n => Set.indicator_le_self _ f x
  · by_cases hx : f x = 0
    · simp [hx]
    obtain ⟨n, hn⟩ := exists_inv_nat_lt hx
    have hxn : (n + 1 : ℝ≥0∞)⁻¹ ≤ f x :=
      (ENNReal.inv_le_inv.mpr (le_add_of_nonneg_right zero_le)).trans hn.le
    exact le_iSup_of_le n (by simp [hxn])

/-- For `a ≤ b`, the difference `1 - a / b` is read in `ℝ` as `1 - a.toReal / b.toReal`. -/
@[simp]
theorem toReal_one_sub_div {a b : ℝ≥0∞} (hab : a ≤ b) :
    (1 - a / b).toReal = 1 - a.toReal / b.toReal := by
  rw [toReal_sub_of_le (div_le_of_le_mul (by simpa using hab)) one_ne_top, toReal_div, toReal_one]

/-- For `a < b`, the difference `1 - a / b` is positive, even after truncation to `ℝ≥0`. -/
theorem toNNReal_one_sub_div_pos {a b : ℝ≥0∞} (hab : a < b) : 0 < (1 - a / b).toNNReal :=
  toNNReal_pos (tsub_pos_of_lt (div_lt_of_lt_mul (by simpa using hab))).ne'
    (sub_ne_top one_ne_top)

/-- For `1 ≤ p`, the Hölder exponent `1 - 1 / p` is nonnegative (with `p = ∞` giving `1`). -/
theorem one_sub_one_div_toReal_nonneg {p : ℝ≥0∞} (hp : 1 ≤ p) : 0 ≤ 1 - 1 / p.toReal := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp
  · have h1p : (1 : ℝ) ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp_top hp
    exact sub_nonneg.2 (div_le_one_of_le₀ h1p (by positivity))

/-- A finite exponent `2 ≤ r` has `1 ≤ r - 1`, read in `ℝ`. -/
theorem one_le_toReal_sub_one {r : ℝ≥0∞} (hr : r ≠ ∞) (hr2 : 2 ≤ r) : 1 ≤ r.toReal - 1 := by
  have := toReal_mono hr hr2
  simp only [toReal_ofNat] at this
  linarith

/-- For `0 < p ≤ q`, the difference `1 / p - 1 / q` of reciprocal exponents is nonnegative (with
`1 / ∞` read as `0`). It is the exponent of the measure factor in the inclusion `L^q ⊆ Lᵖ` on a
finite measure space. -/
theorem one_div_toReal_sub_one_div_toReal_nonneg {p q : ℝ≥0∞} (hp : p ≠ 0) (hpq : p ≤ q) :
    0 ≤ 1 / p.toReal - 1 / q.toReal := by
  simpa only [one_div, toReal_inv, sub_nonneg] using
    toReal_mono (inv_ne_top.2 hp) (ENNReal.inv_le_inv.2 hpq)

/-- An exponent `r ≠ 0` with `1 / r ≤ 1 / 2` satisfies `2 ≤ r`. Along a Strichartz admissible
pair this is the fact that the space exponent `r` lies on the `L^r` side of `L²`. -/
theorem two_le_of_toReal_inv_le {r : ℝ≥0∞} (hr : r ≠ 0) (h : (r⁻¹).toReal ≤ 2⁻¹) : 2 ≤ r := by
  rw [← ENNReal.inv_le_inv, ← ofReal_toReal (inv_ne_top.2 hr),
    ← ofReal_toReal (a := 2⁻¹) (by simp)]
  exact ofReal_le_ofReal (h.trans_eq (by simp))

/-- **Absorption**: a finite quantity bounded by `b` plus half of itself is at most `2 b`. -/
theorem le_mul_two_of_le_add_div_two {a b : ℝ≥0∞} (ha : a ≠ ∞) (h : a ≤ b + a / 2) :
    a ≤ b * 2 := by
  rw [← ENNReal.div_le_iff two_ne_zero ofNat_ne_top, ← ENNReal.sub_half ha]
  exact tsub_le_iff_right.2 h

/-- **The equal-step exponent ladder.** For `n ≤ (j + 1) p`, the exponent `q = (j + 1) p`
satisfies `1/p ≤ 1/q + j/n` and `1/q ≤ 1/p`: the ladder from `1/p` down to `1/q` in `j` equal
steps `1/q` has every step at most `1/n`. These are the exponent hypotheses of the Sobolev
embedding `W^{j+1,p} → W^{1,q}`. -/
theorem inv_le_inv_mul_add_and_inv_mul_le_inv {n j : ℕ} {p : ℝ≥0}
    (hkp : (n : ℝ≥0) ≤ (j + 1 : ℕ) * p) :
    (p : ℝ≥0∞)⁻¹ ≤ (((j + 1 : ℕ) * p : ℝ≥0) : ℝ≥0∞)⁻¹ + j * (n : ℝ≥0∞)⁻¹ ∧
      (((j + 1 : ℕ) * p : ℝ≥0) : ℝ≥0∞)⁻¹ ≤ (p : ℝ≥0∞)⁻¹ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  have hkp0 : ((j + 1 : ℕ) * p : ℝ≥0) ≠ 0 := mul_ne_zero (by positivity) hp0
  have heq : (((j + 1 : ℕ) * p : ℝ≥0) : ℝ≥0∞)⁻¹ + j * (((j + 1 : ℕ) * p : ℝ≥0) : ℝ≥0∞)⁻¹ =
      (p : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.coe_inv hkp0, ← ENNReal.coe_inv hp0]
    norm_cast
    field_simp
    push_cast
    ring
  refine ⟨heq.symm.le.trans ?_, le_self_add.trans_eq heq⟩
  gcongr
  exact_mod_cast hkp

/-- **A finite exponent `t ≥ 2` complementing `r`.** For `n > 0` and `r > 1` with
`n (2 - r) < 2 r`, there is a finite exponent `t ≥ 2` with `1/2 - 1/t < 1/n` and `1/r + 1/t ≤ 1`:
take `1/t = min (1/2) (1 - 1/r)`. -/
theorem exists_nnreal_two_le_inv_sub_lt_and_inv_add_le_one {n : ℝ} (hn : 0 < n) {r : ℝ≥0}
    (hr : 1 < r) (hrn : n * (2 - r) < 2 * r) :
    ∃ t : ℝ≥0, 0 < t ∧ (2 : ℝ≥0∞) ≤ t ∧ 2⁻¹ - (t : ℝ)⁻¹ < n⁻¹ ∧
      (r : ℝ)⁻¹ + (t : ℝ)⁻¹ ≤ 1 := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr
  have h2r : (r : ℝ)⁻¹ < 2⁻¹ + n⁻¹ := by
    field_simp
    linarith
  set τ : ℝ := min 2⁻¹ (1 - (r : ℝ)⁻¹)
  have hτ0 : 0 < τ := lt_min (by norm_num) (sub_pos.2 (inv_lt_one_of_one_lt₀ hr1))
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ)⁻¹ = τ :=
    ⟨τ⁻¹.toNNReal, by rw [Real.coe_toNNReal _ (inv_nonneg.2 hτ0.le), inv_inv]⟩
  have ht0 : (0 : ℝ) < t := inv_pos.1 (ht ▸ hτ0)
  refine ⟨t, mod_cast ht0, ?_, ht ▸ sub_lt_comm.1 (lt_min ?_ ?_),
    ht ▸ le_sub_iff_add_le'.1 (min_le_right _ _)⟩
  · have : (2 : ℝ) ≤ t := by rw [← inv_le_inv₀ ht0 two_pos, ht]; exact min_le_left _ _
    exact_mod_cast this
  · linarith [inv_pos.2 hn]
  · linarith

/-- For `0 < q < 2`, an exponent `s` with `q⁻¹ < s⁻¹ + 2⁻¹` and `p⁻¹ + s⁻¹ ≤ q⁻¹` exists exactly
when `2 < p`: at `p = 2` the two conditions would force `q⁻¹ < q⁻¹`.

This is the exponent bookkeeping for the compactness of multiplication by `α ∈ L^p` from
`W^{1,q}` to `L^q` in dimension two, for `1 < q < 2` on a compact surface or a bounded domain
with Lipschitz boundary (the local form of McDuff–Salamon, *J-holomorphic Curves and Symplectic
Topology*, Lemma C.2.2). There `W^{1,q}` embeds compactly in `L^s` for every `s` below the
Sobolev exponent `2q/(2-q)`, that is for `q⁻¹ < s⁻¹ + 2⁻¹`, and Hölder's inequality on the finite
measure space maps `L^p × L^s` to `L^q` when `p⁻¹ + s⁻¹ ≤ q⁻¹`. The arithmetic itself needs
neither a domain nor `1 < q`. -/
theorem exists_inv_lt_inv_add_inv_two_and_inv_add_inv_le_iff {p q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq2 : q < 2) :
    (∃ s : ℝ≥0∞, q⁻¹ < s⁻¹ + 2⁻¹ ∧ p⁻¹ + s⁻¹ ≤ q⁻¹) ↔ 2 < p := by
  have hqtop : q⁻¹ ≠ ∞ := inv_ne_top.2 hq0
  have h2q : (2 : ℝ≥0∞)⁻¹ < q⁻¹ := ENNReal.inv_lt_inv.2 hq2
  constructor
  · rintro ⟨s, hlt, hle⟩
    have hstop : s⁻¹ ≠ ∞ := ne_top_of_le_ne_top hqtop (le_add_self.trans hle)
    have h : s⁻¹ + p⁻¹ < s⁻¹ + 2⁻¹ := by rw [add_comm]; exact hle.trans_lt hlt
    exact ENNReal.inv_lt_inv.1 ((ENNReal.add_lt_add_iff_left hstop).1 h)
  · intro hp
    have hp2 : p⁻¹ < 2⁻¹ := ENNReal.inv_lt_inv.2 hp
    have hpq : p⁻¹ ≤ q⁻¹ := (hp2.trans h2q).le
    refine ⟨(q⁻¹ - p⁻¹)⁻¹, ?_, ?_⟩
    · rw [inv_inv]
      calc q⁻¹ = q⁻¹ - p⁻¹ + p⁻¹ := (tsub_add_cancel_of_le hpq).symm
        _ < q⁻¹ - p⁻¹ + 2⁻¹ := ENNReal.add_lt_add_left (sub_ne_top hqtop) hp2
    · rw [inv_inv, add_tsub_cancel_of_le hpq]

/-- Cancelling a finite nonzero denominator `m` against the factor `n` of a product:
`ofReal (d ^ n / n) / m * ofReal (n * a) = ofReal (a * d ^ n / m)`. -/
theorem ofReal_pow_div_natCast_div_mul_ofReal_natCast_mul {n : ℕ} {d a : ℝ} {m : ℝ≥0∞}
    (hn : 0 < n) (hd : 0 ≤ d) (hm₀ : m ≠ 0) (hm_top : m ≠ ∞) :
    ENNReal.ofReal (d ^ n / n) / m * ENNReal.ofReal (n * a) =
      ENNReal.ofReal (a * d ^ n / m.toReal) := by
  have hmpos : 0 < m.toReal := toReal_pos hm₀ hm_top
  conv_lhs => rw [← ofReal_toReal hm_top]
  rw [← ENNReal.ofReal_div_of_pos hmpos, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end ENNReal

end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/MeasureTheory/Function/LpSeminorm/CompareExp.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

section Rpow

variable {α E F : Type*} {mα : MeasurableSpace α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- If `‖u‖ ≤ ‖f‖ ^ r` almost everywhere with `r ≥ 0`, then `‖u‖_s ≤ ‖f‖_p ^ r` for the exponent
`1 / s = r / p`. For `r = 0` this reads `‖u‖_∞ ≤ 1`. -/
theorem eLpNorm_le_eLpNorm_rpow {f : α → E} {u : α → F} {p s : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r)
    (hu : AEStronglyMeasurable u μ)
    (hs : s⁻¹ = ENNReal.ofReal r * p⁻¹) (hle : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖f x‖ ^ r) :
    eLpNorm u s μ ≤ eLpNorm f p μ ^ r := by
  rcases hr.eq_or_lt with rfl | hr
  · have hs : s = ∞ := by simpa using hs
    subst hs
    rw [ENNReal.rpow_zero, eLpNorm_exponent_top hu]
    simpa using eLpNormEssSup_le_of_ae_bound (C := 1) (by simpa using hle)
  · by_cases hf : AEStronglyMeasurable f μ
    · calc eLpNorm u s μ ≤ eLpNorm (fun x => ‖f x‖ ^ r) s μ := eLpNorm_mono_ae_real hu hle
        _ = eLpNorm f (s * ENNReal.ofReal r) μ ^ r := eLpNorm_norm_rpow f hf hr
        _ = eLpNorm f p μ ^ r := by
          congr 2
          have h0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
          rw [← inv_inv s, hs, ENNReal.mul_inv (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top),
            inv_inv, mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top,
            one_mul]
    · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.top_rpow_of_pos hr]
      exact le_top

/-- If `‖g‖ ≤ ‖f‖ ^ (q - 1)` almost everywhere, then `‖g‖_{q'} ≤ ‖f‖_q ^ (q - 1)` for Hölder
conjugate exponents `q < ∞` and `q'`. -/
theorem eLpNorm_le_eLpNorm_rpow_toReal_sub_one {q q' : ℝ≥0∞} [hqq : q.HolderConjugate q']
    (hq : q ≠ ∞) {f : α → E} {g : α → F} (hg : AEStronglyMeasurable g μ)
    (hle : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖ ^ (q.toReal - 1)) :
    eLpNorm g q' μ ≤ eLpNorm f q μ ^ (q.toReal - 1) := by
  have hr1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq hqq.one_le
  refine eLpNorm_le_eLpNorm_rpow (by linarith) hg ?_ hle
  rw [← ENNReal.HolderConjugate.sub_one_mul_inv q q' hq, ENNReal.ofReal_sub _ zero_le_one,
    ENNReal.ofReal_toReal hq, ENNReal.ofReal_one]

end Rpow

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On a finite measure space, convergence to zero in `Lᵖ` for `1 ≤ p` implies convergence
to zero in `L¹`. No measurability hypothesis or finiteness assumption on `p` is needed. -/
theorem tendsto_eLpNorm_one_of_tendsto_eLpNorm {ι E : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {μ : Measure Ω} [IsFiniteMeasure μ] {f : ι → Ω → E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (h : Tendsto (fun i => eLpNorm (f i) p μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) 1 μ) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    fun _ => eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp one_pos
  simpa using ENNReal.Tendsto.mul_const h (.inr (ENNReal.rpow_ne_top_of_nonneg
    (ENNReal.one_div_toReal_sub_one_div_toReal_nonneg one_ne_zero hp) (measure_ne_top μ Set.univ)))

/-- On a finite measure space, convergence to zero in `L¹` implies convergence to zero in `Lᵖ`
for every exponent `p ≤ 1`. No measurability hypothesis is needed: `eLpNorm (F i) 1 μ` is finite
eventually along `l`, which forces `F i` to be a.e. strongly measurable. -/
theorem tendsto_eLpNorm_of_tendsto_eLpNorm_one {ι E : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {μ : Measure Ω} [IsFiniteMeasure μ] {F : ι → Ω → E} {p : ℝ≥0∞}
    (hp : p ≤ 1) (h : Tendsto (fun i => eLpNorm (F i) 1 μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (F i) p μ) l (𝓝 0) := by
  have hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) μ := by
    filter_upwards [h.eventually_lt_const ENNReal.zero_lt_top] with i hi
    exact aestronglyMeasurable_of_eLpNorm_ne_top hi.ne
  rcases eq_or_ne p 0 with rfl | hp0
  · exact tendsto_const_nhds.congr' (hF.mono fun i hi => (eLpNorm_exponent_zero hi).symm)
  have h_exp : 0 ≤ 1 / p.toReal - 1 / (1 : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_one, div_one, sub_nonneg,
      one_le_div (ENNReal.toReal_pos hp0 (ne_top_of_le_ne_top ENNReal.one_ne_top hp))]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hp)
  have h_lim := ENNReal.Tendsto.mul_const h
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg h_exp (measure_ne_top μ Set.univ)))
  rw [zero_mul] at h_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim
    (Filter.Eventually.of_forall fun _ => zero_le)
    (hF.mono fun i hi => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hi)

/-- **`Lᵖ` convergence implies `L¹` convergence on a finite measure space.** If `1 ≤ p` and a
family `f` tends to `0` in `Lᵖ` along a filter `l`, then `∫ ‖f i‖` tends to `0` along `l`.
No measurability hypothesis is needed: `eLpNorm (f i) p μ` is finite eventually along `l`, which
forces `f i` to be a.e. strongly measurable. -/
theorem tendsto_integral_norm_of_tendsto_eLpNorm {ι E : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {μ : Measure Ω} [IsFiniteMeasure μ] {f : ι → Ω → E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (h : Tendsto (fun i => eLpNorm (f i) p μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, ‖f i ω‖ ∂μ) l (𝓝 0) := by
  have hL1 := tendsto_eLpNorm_one_of_tendsto_eLpNorm hp h
  have hreal : Tendsto (fun i => (eLpNorm (f i) 1 μ).toReal) l (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1
  refine hreal.congr' ?_
  filter_upwards [h.eventually_lt_const ENNReal.zero_lt_top] with i hi
  have hf := aestronglyMeasurable_of_eLpNorm_ne_top hi.ne
  rw [eLpNorm_one_eq_lintegral_eNorm hf, integral_norm_eq_lintegral_eNorm hf]

/-- If, for all large `m`, the terms `f n` with `n` large stay at `L¹` distance at least `ε` from
`f m`, then no subsequence of `f` converges in `Lᵖ` for any `1 ≤ p`, on a finite measure. -/
theorem not_tendsto_eLpNorm_sub_of_separated {E : Type*} [NormedAddCommGroup E] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : ℕ → Ω → E} {ε : ℝ≥0∞} (hε : 0 < ε)
    (hsep : ∀ᶠ m in atTop, ∀ᶠ n in atTop, ε ≤ eLpNorm (f m - f n) 1 μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {φ : ℕ → ℕ} (hφ : StrictMono φ) {g : Ω → E} :
    ¬ Tendsto (fun k => eLpNorm (f (φ k) - g) p μ) atTop (𝓝 0) := by
  intro h
  have h1 := tendsto_eLpNorm_one_of_tendsto_eLpNorm hp h
  have hsep' : ∀ᶠ k in atTop, ∀ᶠ k' in atTop, ε ≤ eLpNorm (f (φ k) - f (φ k')) 1 μ :=
    (hφ.tendsto_atTop.eventually hsep).mono fun _ hk => hφ.tendsto_atTop.eventually hk
  have hsmall : ∀ᶠ k in atTop, eLpNorm (f (φ k) - g) 1 μ < ε / 2 :=
    h1.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne'))
  obtain ⟨k₀, hk₀, hk₀small⟩ := (hsep'.and hsmall).exists
  obtain ⟨k, hk, hksmall⟩ := (hk₀.and hsmall).exists
  have htri : eLpNorm (f (φ k₀) - f (φ k)) 1 μ ≤
      eLpNorm (f (φ k₀) - g) 1 μ + eLpNorm (f (φ k) - g) 1 μ := by
    have : f (φ k₀) - f (φ k) = (f (φ k₀) - g) - (f (φ k) - g) := by abel
    rw [this]
    exact eLpNorm_sub_le le_rfl
  have := (hk.trans htri).trans_lt (ENNReal.add_lt_add hk₀small hksmall)
  rw [ENNReal.add_halves] at this
  exact lt_irrefl _ this

end MeasureTheory

end TauCeti

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
  {μ : Measure α} {f : α → E} {p q : ℝ≥0∞}

/-- If both the `Lᵖ` seminorm and the essential supremum are at most one, every larger-exponent
`Lᵠ` seminorm is at most one, even on an infinite measure space. -/
theorem eLpNorm_le_one_of_exponent_le (hf : AEStronglyMeasurable f μ) (hp : 0 < p)
    (hpq : p ≤ q) (hfp : eLpNorm f p μ ≤ 1) (hf1 : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ 1) :
    eLpNorm f q μ ≤ 1 := by
  by_cases hq : q = ∞
  · subst q
    rw [eLpNorm_exponent_top hf]
    exact eLpNormEssSup_le_of_ae_eNorm_bound hf1
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have hq0 : q ≠ 0 := (hp.trans_le hpq).ne'
  have hint : (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ≤ 1 := by
    rw [eLpNorm_eq_eLpNorm' hp.ne' hp' hf] at hfp
    rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hp.ne' hp')]
    exact ENNReal.rpow_le_one hfp ENNReal.toReal_nonneg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hf]
  apply ENNReal.rpow_le_one _ (by positivity)
  refine (lintegral_mono_ae ?_).trans hint
  filter_upwards [hf1] with x hx
  exact ENNReal.rpow_le_rpow_of_exponent_ge hx (ENNReal.toReal_mono hq hpq)

/-- A common positive bound for the `Lᵖ` seminorm and the essential supremum bounds every
`Lᵠ` seminorm with `p ≤ q`. No finiteness assumption on the measure is needed. -/
theorem eLpNorm_le_of_exponent_le
    (hf : AEStronglyMeasurable f μ) (hp : 0 < p) (hpq : p ≤ q) {M : ℝ} (hM : 0 < M)
    (hfp : eLpNorm f p μ ≤ ENNReal.ofReal M) (hfM : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) :
    eLpNorm f q μ ≤ ENNReal.ofReal M := by
  have hnorm : ∀ r, eLpNorm (M⁻¹ • fun x => ‖f x‖) r μ =
      (ENNReal.ofReal M)⁻¹ * eLpNorm f r μ := by
    intro r
    rw [eLpNorm_const_smul, eLpNorm_congr_eNorm_ae hf.norm hf
      (Filter.Eventually.of_forall fun x => eNorm_norm (f x)),
      Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos hM]
  have hscaled : eLpNorm (M⁻¹ • fun x => ‖f x‖) p μ ≤ 1 := by
    rw [hnorm]
    exact (mul_le_mul_right hfp _).trans_eq
      (ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.2 hM) ENNReal.ofReal_ne_top)
  have hbound : ∀ᵐ x ∂μ, ‖(M⁻¹ • fun x => ‖f x‖) x‖ₑ ≤ 1 := by
    filter_upwards [hfM] with x hx
    rw [Pi.smul_apply, ← ofReal_norm, norm_smul, norm_norm,
      Real.norm_of_nonneg (by positivity), ENNReal.ofReal_le_one]
    exact (inv_mul_le_iff₀ hM).2 (by simpa using hx)
  have h := eLpNorm_le_one_of_exponent_le (hf.norm.const_smul _) hp hpq hscaled hbound
  rw [hnorm, ENNReal.inv_mul_le_iff (ENNReal.ofReal_ne_zero_iff.2 hM)
    ENNReal.ofReal_ne_top, mul_one] at h
  exact h

end MeasureTheory

end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Probability/Ergodic/CondExpProjection.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace TauCeti

namespace Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The mean ergodic projection on real `L²` is Mathlib's `L²` conditional expectation for the
invariant σ-algebra of the transformation.

Both sides are the orthogonal projection onto the same closed subspace of `L²`: the observables
fixed by composition with `T` are exactly those almost everywhere strongly measurable for
`MeasurableSpace.invariants T`, by `fixedSpace_eq_lpMeas_invariants`. -/
theorem metProjection_eq_condExpL2 (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (g : Lp ℝ 2 μ) :
    metProjection (𝕜 := ℝ) T hT g =
      (condExpL2 ℝ ℝ (MeasurableSpace.invariants_le T) g : Lp ℝ 2 μ) := by
  have : Fact (MeasurableSpace.invariants T ≤ (inferInstance : MeasurableSpace Ω)) :=
    ⟨MeasurableSpace.invariants_le T⟩
  have hcoe :
      ((condExpL2 ℝ ℝ (MeasurableSpace.invariants_le T) g :
          lpMeas ℝ ℝ (MeasurableSpace.invariants T) 2 μ) : Lp ℝ 2 μ) =
        (lpMeas ℝ ℝ (MeasurableSpace.invariants T) 2 μ).starProjection g :=
    Submodule.coe_orthogonalProjectionOnto_apply _ g
  rw [hcoe]
  refine (Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_).symm
  · rw [← fixedSpace_eq_lpMeas_invariants T hT]
    exact metProjection_mem_fixedSpace T hT g
  · rw [← fixedSpace_eq_lpMeas_invariants T hT]
    exact sub_metProjection_mem_orthogonal T hT g

/-- The mean ergodic projection of an integrable square-integrable observable is almost everywhere
its conditional expectation given the invariant σ-algebra. -/
theorem metProjection_ae_eq_condExp (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
    [SigmaFinite (μ.trim (MeasurableSpace.invariants_le T))] (g : Lp ℝ 2 μ)
    (hg : Integrable (g : Ω → ℝ) μ) : (metProjection (𝕜 := ℝ) T hT g : Ω → ℝ) =ᵐ[μ]
      μ[(g : Ω → ℝ) | MeasurableSpace.invariants T] := by
  have h :=
    (Lp.memLp g).condExpL2_ae_eq_condExp' (𝕜 := ℝ) (MeasurableSpace.invariants_le T) hg
  rw [Lp.toLp_coeFn] at h
  rw [metProjection_eq_condExpL2]
  exact h

/-- Conditional expectation for the invariant σ-algebra fixes exactly the almost everywhere
invariant `L²` observables. -/
@[simp]
theorem condExpL2_invariants_eq_self_iff (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (g : Lp ℝ 2 μ) :
    (condExpL2 ℝ ℝ (MeasurableSpace.invariants_le T) g : Lp ℝ 2 μ) = g ↔
      (g : Ω → ℝ) ∘ T =ᵐ[μ] g := by
  rw [← metProjection_eq_condExpL2 T hT g, metProjection_eq_self_iff, mem_fixedSpace_iff hT,
    compMeasurePreserving_eq_self_iff hT]

/-- The Birkhoff averages of the `L²` composition operator converge to the `L²` conditional
expectation for the invariant σ-algebra. -/
theorem birkhoffAverage_tendsto_condExpL2 (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
    (g : Lp ℝ 2 μ) :
    Tendsto
      (birkhoffAverage ℝ (Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap id · g)
      atTop (𝓝 (condExpL2 ℝ ℝ (MeasurableSpace.invariants_le T) g : Lp ℝ 2 μ)) := by
  simpa only [metProjection_eq_condExpL2 T hT g] using
    birkhoffAverage_tendsto_metProjection (𝕜 := ℝ) T hT g

/-- **The mean ergodic theorem for conditional expectations.** The Birkhoff time averages of an
integrable square-integrable observable converge in `L²` to its conditional expectation given the
invariant σ-algebra of the transformation. -/
theorem tendsto_eLpNorm_birkhoffAverage_sub_condExp (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
    [SigmaFinite (μ.trim (MeasurableSpace.invariants_le T))] {f : Ω → ℝ} (hf : MemLp f 2 μ)
    (hf_int : Integrable f μ) :
    Tendsto
      (fun n => eLpNorm (birkhoffAverage ℝ T f n - μ[f | MeasurableSpace.invariants T]) 2 μ)
      atTop (𝓝 0) := by
  have hBA := birkhoffAverage_tendsto_metProjection (𝕜 := ℝ) T hT (hf.toLp f)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hBA
  refine Filter.Tendsto.congr (fun n => eLpNorm_congr_ae ?_) hBA
  have haverage : ⇑(birkhoffAverage ℝ
      (Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap id n (hf.toLp f)) =ᵐ[μ]
      birkhoffAverage ℝ T f n := by
    rw [LinearIsometry.coe_toContinuousLinearMap, Lp.coe_compMeasurePreservingₗᵢ]
    exact (Lp.coeFn_birkhoffAverage_compMeasurePreserving ℝ (hf.toLp f) hT n).trans
      (hT.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ hf.coeFn_toLp n)
  have hprojection : ⇑(metProjection (𝕜 := ℝ) T hT (hf.toLp f)) =ᵐ[μ]
      μ[f | MeasurableSpace.invariants T] :=
    (metProjection_ae_eq_condExp T hT (hf.toLp f)
      (hf_int.congr hf.coeFn_toLp.symm)).trans (condExp_congr_ae hf.coeFn_toLp)
  exact haverage.sub hprojection

/-- **The `L¹` form.** On a finite measure the `L²` convergence above upgrades to convergence of
the mean absolute deviation, which is the shape a consumer integrating against a bounded weight
wants:

```text
∫ ω, |birkhoffAverage ℝ T f n ω - μ[f | invariants T] ω| ∂μ → 0.
```

Integrability is not a separate hypothesis: on a finite measure it follows from `MemLp f 2`. -/
theorem tendsto_integral_abs_birkhoffAverage_sub_condExp (T : Ω → Ω)
    (hT : MeasurePreserving T μ μ) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Tendsto (fun n => ∫ ω, |birkhoffAverage ℝ T f n ω
        - μ[f | MeasurableSpace.invariants T] ω| ∂μ) atTop (𝓝 0) := by
  have hf_int : Integrable f μ := hf.integrable one_le_two
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using
    TauCeti.MeasureTheory.tendsto_integral_norm_of_tendsto_eLpNorm one_le_two
      (tendsto_eLpNorm_birkhoffAverage_sub_condExp T hT hf hf_int)

end Probability

end TauCeti

end
end

/-
Source: https://github.com/google-deepmind/formal-papers/blob/4573418837ba257bb7b870b5536c64527b803642/PaperLib/Analysis/LectureErgodicTransformations/MeanDecorrelation.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

open Filter Function Set
open scoped ENNReal Topology

open MeasureTheory
section

section MeanErgodicL1

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

private lemma eLpNorm_one_birkhoffAverage_le (hT : MeasurePreserving T μ μ) {g : X → ℝ}
    (hg : AEStronglyMeasurable g μ) (n : ℕ) :
    eLpNorm (birkhoffAverage ℝ T g n) 1 μ ≤ eLpNorm g 1 μ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hsum_fn : birkhoffSum T g n = ∑ k ∈ Finset.range n, g ∘ T^[k] := by
      ext x
      simp [birkhoffSum]
    have hba_fn : birkhoffAverage ℝ T g n = (n : ℝ)⁻¹ • birkhoffSum T g n := rfl
    rw [hba_fn, eLpNorm_const_smul, hsum_fn]
    have hsum_le :
        eLpNorm (∑ k ∈ Finset.range n, g ∘ T^[k]) 1 μ ≤
          ∑ k ∈ Finset.range n, eLpNorm (g ∘ T^[k]) 1 μ :=
      eLpNorm_sum_le le_rfl
    have hterm :
        ∑ k ∈ Finset.range n, eLpNorm (g ∘ T^[k]) 1 μ = (n : ℝ≥0∞) * eLpNorm g 1 μ := by
      calc
        ∑ k ∈ Finset.range n, eLpNorm (g ∘ T^[k]) 1 μ
            = ∑ _k ∈ Finset.range n, eLpNorm g 1 μ := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              exact eLpNorm_comp_measurePreserving hg (hT.iterate k)
        _ = (n : ℝ≥0∞) * eLpNorm g 1 μ := by
              simp
    have hnorm : ‖(n : ℝ)⁻¹‖ₑ = (n : ℝ≥0∞)⁻¹ := by
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [Real.eNorm_of_nonneg (inv_nonneg.mpr hn_pos.le),
        ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast]
    rw [hnorm]
    calc
      (n : ℝ≥0∞)⁻¹ * eLpNorm (∑ k ∈ Finset.range n, g ∘ T^[k]) 1 μ
          ≤ (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * eLpNorm g 1 μ) := by
            gcongr
            exact hsum_le.trans_eq hterm
      _ = eLpNorm g 1 μ := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn)
              (ENNReal.natCast_ne_top n), one_mul]

theorem MeasureTheory.tendsto_eLpNorm_one_birkhoffAverage_sub_condExp [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto
      (fun n ↦ eLpNorm (birkhoffAverage ℝ T f n - μ[f | MeasurableSpace.invariants T]) 1 μ)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hf1 : MemLp f 1 μ := memLp_one_iff_integrable.mpr hf
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε4 : 0 < (ε / 2) / 2 := ENNReal.half_pos hε2.ne'
  obtain ⟨g, hfg_lt, _⟩ := hf1.exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top hε4.ne'
  have hg2 : MemLp (⇑g) 2 μ := g.memLp_of_isFiniteMeasure 2 μ
  have hg_int : Integrable (⇑g) μ := g.integrable_of_isFiniteMeasure
  have hg_tendsto :
      Tendsto
        (fun n ↦ eLpNorm (birkhoffAverage ℝ T (⇑g) n - μ[⇑g | MeasurableSpace.invariants T]) 1 μ)
        atTop (𝓝 0) :=
    TauCeti.MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm one_le_two
      (TauCeti.Probability.tendsto_eLpNorm_birkhoffAverage_sub_condExp T hT hg2 hg_int)
  have hfg_asm : AEStronglyMeasurable (f - ⇑g) μ :=
    hf.aestronglyMeasurable.sub hg_int.aestronglyMeasurable
  have hcond_sub :
      μ[f - ⇑g | MeasurableSpace.invariants T] =ᵐ[μ]
        μ[f | MeasurableSpace.invariants T] - μ[⇑g | MeasurableSpace.invariants T] :=
    condExp_sub hf hg_int (MeasurableSpace.invariants T)
  filter_upwards [hg_tendsto.eventually (gt_mem_nhds hε2)] with n hn
  have hdecomp :
      birkhoffAverage ℝ T f n - μ[f | MeasurableSpace.invariants T] =ᵐ[μ]
        birkhoffAverage ℝ T (f - ⇑g) n +
          (birkhoffAverage ℝ T (⇑g) n - μ[⇑g | MeasurableSpace.invariants T]) -
          μ[f - ⇑g | MeasurableSpace.invariants T] := by
    filter_upwards [hcond_sub] with x hx
    have hba_sub :
        birkhoffAverage ℝ T (f - ⇑g) n x =
          birkhoffAverage ℝ T f n x - birkhoffAverage ℝ T (⇑g) n x :=
      birkhoffAverage_sub_apply n x
    simp only [Pi.sub_apply, Pi.add_apply] at hx ⊢
    linarith
  rw [eLpNorm_congr_ae hdecomp]
  calc
    eLpNorm
        (birkhoffAverage ℝ T (f - ⇑g) n +
            (birkhoffAverage ℝ T (⇑g) n - μ[⇑g | MeasurableSpace.invariants T]) -
          μ[f - ⇑g | MeasurableSpace.invariants T]) 1 μ
        ≤ eLpNorm
            (birkhoffAverage ℝ T (f - ⇑g) n +
              (birkhoffAverage ℝ T (⇑g) n - μ[⇑g | MeasurableSpace.invariants T])) 1 μ +
          eLpNorm (μ[f - ⇑g | MeasurableSpace.invariants T]) 1 μ :=
          eLpNorm_sub_le le_rfl
    _ ≤ eLpNorm (birkhoffAverage ℝ T (f - ⇑g) n) 1 μ +
          eLpNorm (birkhoffAverage ℝ T (⇑g) n - μ[⇑g | MeasurableSpace.invariants T]) 1 μ +
          eLpNorm (μ[f - ⇑g | MeasurableSpace.invariants T]) 1 μ := by
          gcongr
          exact eLpNorm_add_le le_rfl
    _ ≤ eLpNorm (f - ⇑g) 1 μ +
          eLpNorm (birkhoffAverage ℝ T (⇑g) n - μ[⇑g | MeasurableSpace.invariants T]) 1 μ +
          eLpNorm (f - ⇑g) 1 μ := by
          gcongr
          · exact eLpNorm_one_birkhoffAverage_le hT hfg_asm n
          · exact eLpNorm_condExp_le_eLpNorm (f - ⇑g) le_rfl
    _ ≤ (ε / 2) / 2 + ε / 2 + (ε / 2) / 2 :=
          (ENNReal.add_lt_add
            (ENNReal.add_lt_add hfg_lt hn) hfg_lt).le
    _ = ε := by
          rw [add_right_comm, ENNReal.add_halves (ε / 2), ENNReal.add_halves ε]

theorem MeasureTheory.tendsto_integral_abs_birkhoffAverage_sub_condExp_of_integrable [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto
      (fun n ↦ ∫ x, |birkhoffAverage ℝ T f n x - μ[f | MeasurableSpace.invariants T] x| ∂μ)
      atTop (𝓝 0) := by
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using
    TauCeti.MeasureTheory.tendsto_integral_norm_of_tendsto_eLpNorm le_rfl
      (tendsto_eLpNorm_one_birkhoffAverage_sub_condExp hT hf)

end MeanErgodicL1

section ErgodicCondExpAndMean

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- On a finite measure space, if $T$ is ergodic for $\mu$ and $f \in L^1(\mu)$, then the
conditional expectation $\mu[f \mid \mathcal{I}_T]$ given the invariant $\sigma$-algebra of $T$
is $\mu$-almost everywhere equal to the constant space average `⨍ x, f x ∂μ`. -/
theorem Ergodic.condExp_invariants_ae_eq_average [IsFiniteMeasure μ]
    (hT : Ergodic T μ) {f : X → ℝ} (hf : Integrable f μ) :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ] fun _ ↦ ⨍ x, f x ∂μ := by
  have hm : Measurable[MeasurableSpace.invariants T] (μ[f | MeasurableSpace.invariants T]) :=
    stronglyMeasurable_condExp.measurable
  have hm_amb : Measurable (μ[f | MeasurableSpace.invariants T]) :=
    hm.mono (MeasurableSpace.invariants_le T) le_rfl
  have hinv : (μ[f | MeasurableSpace.invariants T]) ∘ T = μ[f | MeasurableSpace.invariants T] :=
    MeasurableSpace.comp_eq_of_measurable_invariants hm
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp hm_amb hinv
  have hint_eq : ∫ x, μ[f | MeasurableSpace.invariants T] x ∂μ = ∫ x, f x ∂μ := by
    simpa only [Measure.restrict_univ] using
      setIntegral_condExp (MeasurableSpace.invariants_le T) hf
        (@MeasurableSet.univ X (MeasurableSpace.invariants T))
  by_cases hμ : μ = 0
  · subst hμ
    change _ =ᶠ[ae (0 : Measure X)] _
    rw [ae_zero]
    exact eventually_bot
  · have hc_int : μ.real univ * c = ∫ x, f x ∂μ := by
      calc
        μ.real univ * c = ∫ _x, c ∂μ := by
          rw [integral_const, smul_eq_mul]
        _ = ∫ x, μ[f | MeasurableSpace.invariants T] x ∂μ := (integral_congr_ae hc).symm
        _ = ∫ x, f x ∂μ := hint_eq
    have huniv_ne : μ.real univ ≠ 0 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top μ univ)).ne'
    have hc_avg : c = ⨍ x, f x ∂μ := by
      rw [average_eq, smul_eq_mul, ← hc_int, inv_mul_cancel_left₀ huniv_ne]
    simpa only [Function.const_def, hc_avg] using hc

theorem Ergodic.condExp_invariants_ae_eq_integral [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) {f : X → ℝ} (hf : Integrable f μ) :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ] fun _ ↦ ∫ x, f x ∂μ := by
  simpa only [average_eq_integral] using hT.condExp_invariants_ae_eq_average hf

/-- On a finite measure space, if $T$ is ergodic for $\mu$, the Birkhoff time averages of any
$f \in L^2(\mu)$ converge in $L^2(\mu)$ to the constant space average `⨍ x, f x ∂μ`. -/
theorem Ergodic.tendsto_eLpNorm_two_birkhoffAverage_sub_average [IsFiniteMeasure μ]
    (hT : Ergodic T μ) {f : X → ℝ} (hf : MemLp f 2 μ) :
    Tendsto
      (fun n ↦ eLpNorm (birkhoffAverage ℝ T f n - fun _ ↦ ⨍ x, f x ∂μ) 2 μ)
      atTop (𝓝 0) := by
  have hf_int : Integrable f μ := hf.integrable one_le_two
  have hL2 :=
    TauCeti.Probability.tendsto_eLpNorm_birkhoffAverage_sub_condExp T hT.toMeasurePreserving hf
      hf_int
  have hcond := hT.condExp_invariants_ae_eq_average hf_int
  refine hL2.congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [hcond] with x hx
  simp [hx]

/-- On a finite measure space, if $T$ is ergodic for $\mu$, the Birkhoff time averages of any
integrable $f \in L^1(\mu)$ converge in $L^1(\mu)$ (mean absolute deviation) to the constant space
average `⨍ y, f y ∂μ`. -/
theorem Ergodic.tendsto_integral_abs_birkhoffAverage_sub_average [IsFiniteMeasure μ]
    (hT : Ergodic T μ) {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto
      (fun n ↦ ∫ x, |birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ| ∂μ)
      atTop (𝓝 0) := by
  have hL1 := tendsto_integral_abs_birkhoffAverage_sub_condExp_of_integrable
    hT.toMeasurePreserving hf
  have hcond := hT.condExp_invariants_ae_eq_average hf
  refine hL1.congr fun n ↦ integral_congr_ae ?_
  filter_upwards [hcond] with x hx
  simp [hx]

end ErgodicCondExpAndMean

section ErgodicCharacterizations

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

private lemma fixedSpace_ae_eq_const_imp_ergodic [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ)
    (hfix : ∀ g ∈ TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT,
      ∃ c : ℝ, (g : X → ℝ) =ᵐ[μ] Function.const X c) :
    Ergodic T μ := by
  refine Ergodic.of_preimage_eq hT fun A hA hTA ↦ ?_
  have hLp : MemLp (A.indicator fun _ ↦ (1 : ℝ)) 2 μ :=
    memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top μ A))
  let g : Lp ℝ 2 μ := hLp.toLp (A.indicator fun _ ↦ (1 : ℝ))
  have hg_comp : (A.indicator fun _ ↦ (1 : ℝ)) ∘ T = A.indicator fun _ ↦ (1 : ℝ) := by
    ext x
    have hmem : T x ∈ A ↔ x ∈ A := by
      rw [← mem_preimage, hTA]
    by_cases hx : x ∈ A
    · rw [Function.comp_apply, indicator_of_mem (hmem.mpr hx), indicator_of_mem hx]
    · rw [Function.comp_apply, indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
  have hg_mem : g ∈ TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT := by
    rw [TauCeti.Probability.mem_fixedSpace_iff,
      TauCeti.Probability.compMeasurePreserving_eq_self_iff]
    exact (hT.quasiMeasurePreserving.ae_eq_comp hLp.coeFn_toLp).trans
      ((EventuallyEq.of_eq hg_comp).trans hLp.coeFn_toLp.symm)
  obtain ⟨c, hc⟩ := hfix g hg_mem
  have hind_c : (A.indicator fun _ ↦ (1 : ℝ)) =ᵐ[μ] Function.const X c :=
    hLp.coeFn_toLp.symm.trans hc
  by_cases hc0 : c = 0
  · refine eventuallyEmptyOrUniv_iff.mpr (Or.inr ?_)
    filter_upwards [hind_c] with x hx xa
    rw [indicator_of_mem xa, Function.const_apply, hc0] at hx
    exact one_ne_zero hx
  · refine eventuallyEmptyOrUniv_iff.mpr (Or.inl ?_)
    filter_upwards [hind_c] with x hx
    by_contra hxa
    rw [indicator_of_notMem hxa, Function.const_apply] at hx
    exact hc0 hx.symm

private lemma fixedSpace_ae_eq_const_imp_l2_ergodic [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ)
    (hfix : ∀ g ∈ TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT,
      ∃ c : ℝ, (g : X → ℝ) =ᵐ[μ] Function.const X c) :
    ∀ f : X → ℝ, MemLp f 2 μ →
      Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T f n - fun _ ↦ ⨍ x, f x ∂μ) 2 μ)
        atTop (𝓝 0) :=
  fun _ hf ↦
    (fixedSpace_ae_eq_const_imp_ergodic hT hfix).tendsto_eLpNorm_two_birkhoffAverage_sub_average hf

private lemma l2_ergodic_imp_l1_ergodic [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ)
    (hl2 : ∀ f : X → ℝ, MemLp f 2 μ →
      Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T f n - fun _ ↦ ⨍ x, f x ∂μ) 2 μ)
        atTop (𝓝 0)) :
    ∀ f : X → ℝ, Integrable f μ →
      Tendsto (fun n ↦ ∫ x, |birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ| ∂μ)
        atTop (𝓝 0) := by
  intro f hf
  suffices h1 :
      Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T f n - fun _ ↦ ⨍ x, f x ∂μ) 1 μ)
        atTop (𝓝 0) by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      TauCeti.MeasureTheory.tendsto_integral_norm_of_tendsto_eLpNorm le_rfl h1
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hf1 : MemLp f 1 μ := memLp_one_iff_integrable.mpr hf
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε4 : 0 < (ε / 2) / 2 := ENNReal.half_pos hε2.ne'
  obtain ⟨g, hfg_lt, _⟩ := hf1.exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top hε4.ne'
  have hg2 : MemLp (⇑g) 2 μ := g.memLp_of_isFiniteMeasure 2 μ
  have hg_int : Integrable (⇑g) μ := g.integrable_of_isFiniteMeasure
  have hg1 :
      Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T (⇑g) n - fun _ ↦ ⨍ x, g x ∂μ) 1 μ)
        atTop (𝓝 0) :=
    TauCeti.MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm one_le_two (hl2 (⇑g) hg2)
  have hfg_asm : AEStronglyMeasurable (f - ⇑g) μ :=
    hf.aestronglyMeasurable.sub hg_int.aestronglyMeasurable
  have havg_le : eLpNorm (fun _ : X ↦ (⨍ x, f x ∂μ) - ⨍ x, g x ∂μ) 1 μ ≤ eLpNorm (f - ⇑g) 1 μ := by
    by_cases hμ : μ = 0
    · subst hμ
      simp
    · rw [← average_sub hf hg_int]
      have hconst :
          eLpNorm (fun _ : X ↦ ⨍ x, (f - ⇑g) x ∂μ) 1 μ =
            ‖⨍ x, (f - ⇑g) x ∂μ‖ₑ * μ univ := by
        rw [eLpNorm_const _ one_ne_zero hμ, ENNReal.toReal_one, div_one, ENNReal.rpow_one]
      rw [hconst, average_eq, smul_eq_mul, eNorm_mul]
      have hinv : ‖(μ.real univ)⁻¹‖ₑ * μ univ = 1 := by
        have hpos : 0 < μ.real univ :=
          ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top μ univ)
        rw [Real.eNorm_of_nonneg (inv_nonneg.mpr hpos.le),
          ENNReal.ofReal_inv_of_pos hpos, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top μ univ),
          ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top μ univ)]
      calc
        ‖(μ.real univ)⁻¹‖ₑ * ‖∫ x, (f - ⇑g) x ∂μ‖ₑ * μ univ
            = (‖(μ.real univ)⁻¹‖ₑ * μ univ) * ‖∫ x, (f - ⇑g) x ∂μ‖ₑ := by ring
        _ = ‖∫ x, (f - ⇑g) x ∂μ‖ₑ := by rw [hinv, one_mul]
        _ ≤ ∫⁻ x, ‖(f - ⇑g) x‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
        _ = eLpNorm (f - ⇑g) 1 μ := (eLpNorm_one_eq_lintegral_eNorm hfg_asm).symm
  filter_upwards [hg1.eventually (gt_mem_nhds hε2)] with n hn
  have hdecomp :
      (birkhoffAverage ℝ T f n - fun _ ↦ ⨍ x, f x ∂μ) =
        birkhoffAverage ℝ T (f - ⇑g) n +
          (birkhoffAverage ℝ T (⇑g) n - fun _ ↦ ⨍ x, g x ∂μ) -
          fun _ ↦ (⨍ x, f x ∂μ) - ⨍ x, g x ∂μ := by
    ext x
    have hba_sub :
        birkhoffAverage ℝ T (f - ⇑g) n x =
          birkhoffAverage ℝ T f n x - birkhoffAverage ℝ T (⇑g) n x :=
      birkhoffAverage_sub_apply n x
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith
  rw [hdecomp]
  calc
    eLpNorm
        (birkhoffAverage ℝ T (f - ⇑g) n +
            (birkhoffAverage ℝ T (⇑g) n - fun _ ↦ ⨍ x, g x ∂μ) -
          fun _ ↦ (⨍ x, f x ∂μ) - ⨍ x, g x ∂μ) 1 μ
        ≤ eLpNorm
            (birkhoffAverage ℝ T (f - ⇑g) n +
              (birkhoffAverage ℝ T (⇑g) n - fun _ ↦ ⨍ x, g x ∂μ)) 1 μ +
          eLpNorm (fun _ : X ↦ (⨍ x, f x ∂μ) - ⨍ x, g x ∂μ) 1 μ :=
          eLpNorm_sub_le le_rfl
    _ ≤ eLpNorm (birkhoffAverage ℝ T (f - ⇑g) n) 1 μ +
          eLpNorm (birkhoffAverage ℝ T (⇑g) n - fun _ ↦ ⨍ x, g x ∂μ) 1 μ +
          eLpNorm (fun _ : X ↦ (⨍ x, f x ∂μ) - ⨍ x, g x ∂μ) 1 μ := by
          gcongr
          exact eLpNorm_add_le le_rfl
    _ ≤ eLpNorm (f - ⇑g) 1 μ +
          eLpNorm (birkhoffAverage ℝ T (⇑g) n - fun _ ↦ ⨍ x, g x ∂μ) 1 μ +
          eLpNorm (f - ⇑g) 1 μ := by
          gcongr
          exact eLpNorm_one_birkhoffAverage_le hT hfg_asm n
    _ ≤ (ε / 2) / 2 + ε / 2 + (ε / 2) / 2 :=
          (ENNReal.add_lt_add (ENNReal.add_lt_add hfg_lt hn) hfg_lt).le
    _ = ε := by
          rw [add_right_comm, ENNReal.add_halves (ε / 2), ENNReal.add_halves ε]

private lemma l1_ergodic_imp_cesaro_decorrelation [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ)
    (hl1 : ∀ f : X → ℝ, Integrable f μ →
      Tendsto (fun n ↦ ∫ x, |birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ| ∂μ)
        atTop (𝓝 0)) :
    ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto
        (fun n : ℕ ↦
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) * μ.real univ)
        atTop (𝓝 (μ.real A * μ.real B)) := by
  intro A B hA hB
  let f : X → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hf : Integrable f μ :=
    (integrable_indicator_iff hA).mpr (integrableOn_const (measure_ne_top μ A))
  have hf_comp : ∀ k : ℕ, Integrable (f ∘ T^[k]) μ := fun k ↦
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving (hT.iterate k))
  have hf_int : ∫ x, f x ∂μ = μ.real A := by
    simpa [f] using integral_indicator_const (1 : ℝ) hA
  have havg_mul : (⨍ y, f y ∂μ) * μ.real univ = μ.real A := by
    have hsmul := measure_smul_average μ f
    rw [smul_eq_mul, mul_comm, hf_int] at hsmul
    exact hsmul
  have hlim := (hl1 f hf).const_mul (μ.real univ)
  rw [mul_zero] at hlim
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hterm_int :
      ∫ x in B, birkhoffAverage ℝ T f n x ∂μ =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) := by
    have hba_pt : ∀ x, birkhoffAverage ℝ T f n x =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (f ∘ T^[k]) x := by
      intro x
      simp [birkhoffAverage, birkhoffSum]
    simp_rw [hba_pt]
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum _ fun k _ ↦ (hf_comp k).integrableOn]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfk : f ∘ T^[k] = (T^[k] ⁻¹' A).indicator fun _ ↦ (1 : ℝ) := rfl
    have hmeas_k : MeasurableSet (T^[k] ⁻¹' A) := (hT.iterate k).measurable hA
    calc
      ∫ x in B, (f ∘ T^[k]) x ∂μ
          = ∫ x, B.indicator (f ∘ T^[k]) x ∂μ := (integral_indicator hB).symm
      _ = ∫ x, (T^[k] ⁻¹' A ∩ B).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
          rw [hfk]
          congr 1
          ext x
          by_cases hxB : x ∈ B <;> by_cases hxA : x ∈ T^[k] ⁻¹' A <;>
            simp [hxB, hxA]
      _ = μ.real (T^[k] ⁻¹' A ∩ B) := by
          simpa using integral_indicator_const (1 : ℝ) (hmeas_k.inter hB)
  have hconst_int : ∫ _x in B, (⨍ y, f y ∂μ) ∂μ = (⨍ y, f y ∂μ) * μ.real B := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hba_int : Integrable (birkhoffAverage ℝ T f n) μ := by
    have hba_eq : birkhoffAverage ℝ T f n = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, f ∘ T^[k] := by
      ext x
      simp [birkhoffAverage, birkhoffSum]
    rw [hba_eq]
    exact (integrable_finsetSum' _ fun k _ ↦ hf_comp k).smul _
  have hdiff_eq :
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) * μ.real univ -
          μ.real A * μ.real B =
        μ.real univ * ∫ x in B, (birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ) ∂μ := by
    rw [integral_sub hba_int.integrableOn (integrableOn_const (measure_ne_top μ B)),
      hterm_int, hconst_int, ← Finset.sum_mul]
    calc
      (n : ℝ)⁻¹ * ((∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B)) * μ.real univ) -
          μ.real A * μ.real B
          = μ.real univ * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B)) -
              ((⨍ y, f y ∂μ) * μ.real univ) * μ.real B := by
            rw [havg_mul]
            ring
      _ = μ.real univ *
            ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) -
              (⨍ y, f y ∂μ) * μ.real B) := by ring
  have hbound :
      dist ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) * μ.real univ)
          (μ.real A * μ.real B) ≤
        μ.real univ * ∫ x, |birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ| ∂μ := by
    rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_nonneg measureReal_nonneg]
    gcongr
    calc
      |∫ x in B, (birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ) ∂μ|
          ≤ ∫ x in B, |birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ| ∂μ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm fun x ↦ birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ
      _ ≤ ∫ x, |birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ| ∂μ := by
            refine setIntegral_le_integral (hba_int.sub (integrable_const _)).abs ?_
            exact Eventually.of_forall fun x ↦ abs_nonneg _
  have hN_spec := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg measureReal_nonneg (integral_nonneg fun _ ↦ abs_nonneg _))] at hN_spec
  exact hbound.trans_lt hN_spec

private lemma cesaro_decorrelation_imp_exists_inter_ne_zero [IsFiniteMeasure μ]
    (hces : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto
        (fun n : ℕ ↦
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) * μ.real univ)
        atTop (𝓝 (μ.real A * μ.real B))) :
    ∀ A B : Set X, MeasurableSet A → MeasurableSet B → μ A ≠ 0 → μ B ≠ 0 →
      ∃ n : ℕ, μ (T^[n] ⁻¹' A ∩ B) ≠ 0 := by
  intro A B hA hB hμA hμB
  by_contra hnone
  push Not at hnone
  have hzero :
      (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) * μ.real univ) =
        fun _ ↦ (0 : ℝ) := by
    ext n
    have hsum0 : ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) * μ.real univ = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [measureReal_def, hnone k]
    rw [hsum0, mul_zero]
  have hlim := hces A B hA hB
  rw [hzero] at hlim
  have hprod_eq : μ.real A * μ.real B = 0 :=
    tendsto_nhds_unique hlim tendsto_const_nhds
  have hA_pos : 0 < μ.real A := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hμA (measure_ne_top μ A)
  have hB_pos : 0 < μ.real B := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hμB (measure_ne_top μ B)
  exact (mul_pos hA_pos hB_pos).ne' hprod_eq

private lemma exists_inter_ne_zero_imp_ergodic
    (hT : MeasurePreserving T μ μ)
    (hex : ∀ A B : Set X, MeasurableSet A → MeasurableSet B → μ A ≠ 0 → μ B ≠ 0 →
      ∃ n : ℕ, μ (T^[n] ⁻¹' A ∩ B) ≠ 0) :
    Ergodic T μ := by
  refine Ergodic.of_preimage_eq hT fun A hA hTA ↦ ?_
  by_contra hnot
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ, not_or] at hnot
  have hiter : ∀ m : ℕ, T^[m] ⁻¹' A = A := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ, preimage_comp, ih, hTA]
  obtain ⟨n, hn⟩ := hex A Aᶜ hA hA.compl hnot.1 hnot.2
  rw [hiter n, inter_compl_self, measure_empty] at hn
  exact hn rfl

/-- On a finite measure space, a measure-preserving map $T$ is ergodic for $\mu$ if and only if
every observable in the $L^2(\mu)$ Koopman fixed subspace `TauCeti.Probability.fixedSpace` is
$\mu$-almost everywhere constant. -/
theorem MeasureTheory.MeasurePreserving.ergodic_iff_fixedSpace_ae_eq_const [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      ∀ g ∈ TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT,
        ∃ c : ℝ, (g : X → ℝ) =ᵐ[μ] Function.const X c := by
  refine ⟨fun h_erg g hg ↦ ?_, fixedSpace_ae_eq_const_imp_ergodic hT⟩
  rw [TauCeti.Probability.mem_fixedSpace_iff,
    TauCeti.Probability.compMeasurePreserving_eq_self_iff] at hg
  exact h_erg.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable g) hg

theorem MeasureTheory.MeasurePreserving.ergodic_tfae [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    List.TFAE
      [ Ergodic T μ,
        ∀ g ∈ TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT,
          ∃ c : ℝ, (g : X → ℝ) =ᵐ[μ] Function.const X c,
        ∀ f : X → ℝ, MemLp f 2 μ →
          Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T f n - fun _ ↦ ⨍ x, f x ∂μ) 2 μ)
            atTop (𝓝 0),
        ∀ f : X → ℝ, Integrable f μ →
          Tendsto (fun n ↦ ∫ x, |birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ| ∂μ)
            atTop (𝓝 0),
        ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
          Tendsto
            (fun n : ℕ ↦
              (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) * μ.real univ)
            atTop (𝓝 (μ.real A * μ.real B)),
        ∀ A B : Set X, MeasurableSet A → MeasurableSet B → μ A ≠ 0 → μ B ≠ 0 →
          ∃ n : ℕ, μ (T^[n] ⁻¹' A ∩ B) ≠ 0 ] := by
  tfae_have 1 → 2 := hT.ergodic_iff_fixedSpace_ae_eq_const.mp
  tfae_have 2 → 3 := fixedSpace_ae_eq_const_imp_l2_ergodic hT
  tfae_have 3 → 4 := l2_ergodic_imp_l1_ergodic hT
  tfae_have 4 → 5 := l1_ergodic_imp_cesaro_decorrelation hT
  tfae_have 5 → 6 := cesaro_decorrelation_imp_exists_inter_ne_zero
  tfae_have 6 → 1 := exists_inter_ne_zero_imp_ergodic hT
  tfae_finish

/-- On a finite measure space, a measure-preserving map $T$ is ergodic for $\mu$ if and only if the
Birkhoff averages of every $f \in L^2(\mu)$ converge in $L^2(\mu)$ to the space average
`⨍ x, f x ∂μ`. -/
theorem MeasureTheory.MeasurePreserving.ergodic_iff_tendsto_eLpNorm_two_birkhoffAverage_sub_average
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      ∀ f : X → ℝ, MemLp f 2 μ →
        Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T f n - fun _ ↦ ⨍ x, f x ∂μ) 2 μ)
          atTop (𝓝 0) :=
  hT.ergodic_tfae.out 1 3

/-- On a finite measure space, a measure-preserving map $T$ is ergodic for $\mu$ if and only if the
Birkhoff averages of every integrable $f \in L^1(\mu)$ converge in $L^1(\mu)$ to the space average
`⨍ y, f y ∂μ`. -/
theorem MeasureTheory.MeasurePreserving.ergodic_iff_tendsto_integral_abs_birkhoffAverage_sub_average
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      ∀ f : X → ℝ, Integrable f μ →
        Tendsto (fun n ↦ ∫ x, |birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ| ∂μ)
          atTop (𝓝 0) :=
  hT.ergodic_tfae.out 1 4

/-- **Cesàro set-decorrelation characterization of ergodicity on a finite measure space.** A
$\mu$-preserving map $T$ is ergodic for $\mu$ if and only if the Cesàro averages
$\frac{1}{n}\sum_{k=0}^{n-1} \mu_{\mathbb{R}}(T^{-k}(A) \cap B)\,\mu_{\mathbb{R}}(X)$ converge to
$\mu_{\mathbb{R}}(A)\,\mu_{\mathbb{R}}(B)$ for all measurable sets $A, B$. -/
theorem MeasureTheory.MeasurePreserving.ergodic_iff_tendsto_cesaro_measureReal_inter [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
        Tendsto
          (fun n : ℕ ↦
            (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) * μ.real univ)
          atTop (𝓝 (μ.real A * μ.real B)) :=
  hT.ergodic_tfae.out 1 5

theorem MeasureTheory.MeasurePreserving.ergodic_prob_iff_tendsto_cesaro_measureReal_inter
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
        Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B))
          atTop (𝓝 (μ.real A * μ.real B)) := by
  simpa only [probReal_univ, mul_one] using hT.ergodic_iff_tendsto_cesaro_measureReal_inter

theorem MeasureTheory.MeasurePreserving.ergodic_iff_exists_measure_inter_ne_zero [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      ∀ A B : Set X, MeasurableSet A → MeasurableSet B → μ A ≠ 0 → μ B ≠ 0 →
        ∃ n : ℕ, μ (T^[n] ⁻¹' A ∩ B) ≠ 0 :=
  hT.ergodic_tfae.out 1 6

theorem MeasureTheory.MeasurePreserving.ergodic_iff_exists_pos_measure_inter_ne_zero [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      ∀ A B : Set X, MeasurableSet A → MeasurableSet B → μ A ≠ 0 → μ B ≠ 0 →
        ∃ n : ℕ, 1 ≤ n ∧ μ (T^[n] ⁻¹' A ∩ B) ≠ 0 := by
  rw [hT.ergodic_iff_exists_measure_inter_ne_zero]
  refine ⟨fun hex A B hA hB hμA hμB ↦ ?_, fun hex A B hA hB hμA hμB ↦ ?_⟩
  · have hμTA : μ (T ⁻¹' A) ≠ 0 := by
      rwa [hT.measure_preimage hA.nullMeasurableSet]
    obtain ⟨n, hn⟩ := hex (T ⁻¹' A) B (hT.measurable hA) hB hμTA hμB
    refine ⟨n + 1, Nat.le_add_left 1 n, ?_⟩
    rwa [Function.iterate_succ', preimage_comp]
  · obtain ⟨n, _, hn⟩ := hex A B hA hB hμA hμB
    exact ⟨n, hn⟩

end ErgodicCharacterizations

section ErgodicMutuallySingular

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {T : X → X}

theorem Ergodic.eq_or_mutuallySingular [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Ergodic T μ) (hν : Ergodic T ν) :
    μ = ν ∨ μ ⟂ₘ ν := by
  have hle : ν.withDensity (μ.rnDeriv ν) ≤ μ := Measure.withDensity_rnDeriv_le μ ν
  have : IsFiniteMeasure (ν.withDensity (μ.rnDeriv ν)) := isFiniteMeasure_of_le μ hle
  have hmp_ac : MeasurePreserving T (ν.withDensity (μ.rnDeriv ν)) (ν.withDensity (μ.rnDeriv ν)) :=
    hμ.toMeasurePreserving.withDensity_rnDeriv hν.toMeasurePreserving
  obtain ⟨c, hc⟩ :=
    hν.eq_smul_of_absolutelyContinuous hmp_ac (withDensity_absolutelyContinuous ν _)
  rcases eq_or_ne c 0 with rfl | hc0
  · right
    rw [zero_smul] at hc
    have hsing : μ.singularPart ν = μ := by
      simpa only [hc, zero_add] using Measure.rnDeriv_add_singularPart μ ν
    rw [← hsing]
    exact μ.mutuallySingular_singularPart ν
  · left
    have hνμ : ν ≪ μ := by
      refine Measure.AbsolutelyContinuous.mk fun s _ hμs ↦ ?_
      have hcs : (c • ν) s = 0 :=
        le_antisymm ((hc ▸ hle s).trans_eq hμs) zero_le
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at hcs
      exact hcs.resolve_left hc0
    exact (hμ.eq_of_absolutelyContinuous hν.toMeasurePreserving hνμ).symm

/-- Two distinct probability measures $\mu \ne \nu$ that are both ergodic for the same
transformation $T : X \to X$ are mutually singular ($\mu \perp \nu$). -/
theorem Ergodic.mutuallySingular_of_ne [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Ergodic T μ) (hν : Ergodic T ν) (hne : μ ≠ ν) :
    μ ⟂ₘ ν :=
  (hμ.eq_or_mutuallySingular hν).resolve_left hne

end ErgodicMutuallySingular

section TwoPointWitnesses

/-- The uniform probability measure $\frac{1}{2}(\delta_{\mathrm{false}} + \delta_{\mathrm{true}})$
on the two-element discrete measurable space `Bool`. -/
noncomputable def MeasureTheory.uniformBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

/-- Definitional expansion of `uniformBoolMeasure`. -/
lemma MeasureTheory.uniformBoolMeasure_def :
    uniformBoolMeasure = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true) :=
  rfl

/-- `uniformBoolMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureUniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure where
  measure_univ := by
    rw [uniformBoolMeasure_def, smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top]

/-- Every singleton `{b}` in `Bool` has `uniformBoolMeasure` equal to `2⁻¹` in `ℝ≥0∞`. -/
@[simp]
lemma MeasureTheory.uniformBoolMeasure_singleton (b : Bool) :
    uniformBoolMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [uniformBoolMeasure_def, smul_apply, add_apply,
    Measure.dirac_apply' _ (MeasurableSet.singleton b),
    Measure.dirac_apply' _ (MeasurableSet.singleton b)]
  cases b <;> simp

/-- Every singleton `{b}` in `Bool` has real-valued `uniformBoolMeasure.real` equal to `2⁻¹`. -/
@[simp]
lemma MeasureTheory.measureReal_uniformBoolMeasure_singleton (b : Bool) :
    uniformBoolMeasure.real {b} = 2⁻¹ := by
  simp [measureReal_def]

/-- Boolean negation `not : Bool → Bool` preserves `uniformBoolMeasure`. -/
theorem MeasureTheory.measurePreserving_not_uniformBoolMeasure :
    MeasurePreserving not uniformBoolMeasure uniformBoolMeasure := by
  refine ⟨measurable_of_countable not, ?_⟩
  ext s _
  rw [Measure.map_apply (measurable_of_countable not) MeasurableSet.of_discrete,
    uniformBoolMeasure_def, smul_apply, smul_apply, add_apply, add_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  congr 1
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;>
    simp [indicator, mem_preimage, hf, ht, add_comm]

/-- Boolean negation `not : Bool → Bool` is ergodic with respect to `uniformBoolMeasure`. -/
theorem MeasureTheory.ergodic_not_uniformBoolMeasure :
    Ergodic not uniformBoolMeasure := by
  refine Ergodic.of_preimage_eq measurePreserving_not_uniformBoolMeasure fun s _ hs ↦ ?_
  by_cases hf : false ∈ s
  · have ht : true ∈ s := by
      have hpre : true ∈ not ⁻¹' s := by simpa using hf
      rwa [hs] at hpre
    refine eventuallyEmptyOrUniv_iff.mpr (Or.inl (Eventually.of_forall fun b ↦ ?_))
    cases b
    · exact hf
    · exact ht
  · have ht : true ∉ s := by
      intro ht
      have hpre : false ∈ not ⁻¹' s := by simpa using ht
      rw [hs] at hpre
      exact hf hpre
    refine eventuallyEmptyOrUniv_iff.mpr (Or.inr (Eventually.of_forall fun b ↦ ?_))
    cases b
    · exact hf
    · exact ht

/-- The identity map `id : Bool → Bool` is measure-preserving yet *not* ergodic with respect to
`uniformBoolMeasure`. -/
theorem MeasureTheory.not_ergodic_id_uniformBoolMeasure :
    ¬ Ergodic id uniformBoolMeasure := by
  intro herg
  have h01 :=
    herg.prob_eq_zero_or_one (MeasurableSet.singleton false).nullMeasurableSet EventuallyEqSet.rfl
  rw [uniformBoolMeasure_singleton] at h01
  rcases h01 with h0 | h1
  · exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) h0
  · have h2 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 2 * 1 := congrArg (2 * ·) h1
    rw [ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one] at h2
    norm_num at h2

/-- For each `b : Bool`, the identity map `id : Bool → Bool` is ergodic for the Dirac probability
measure `Measure.dirac b`. -/
theorem MeasureTheory.ergodic_id_dirac_bool (b : Bool) :
    Ergodic id (Measure.dirac b) := by
  refine Ergodic.of_preimage_eq (MeasurePreserving.id (Measure.dirac b)) fun s _ _ ↦ ?_
  by_cases hb : b ∈ s
  · exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_dirac_iff MeasurableSet.of_discrete |>.mpr hb))
  · exact eventuallyEmptyOrUniv_iff.mpr
      (Or.inr (ae_dirac_iff MeasurableSet.of_discrete |>.mpr hb))

/-- The Dirac probability measures `Measure.dirac false` and `Measure.dirac true` on `Bool` are
distinct ergodic invariant measures for `id : Bool → Bool` and are mutually singular. -/
theorem MeasureTheory.mutuallySingular_dirac_bool :
    (Measure.dirac false : Measure Bool) ⟂ₘ Measure.dirac true := by
  refine (ergodic_id_dirac_bool false).mutuallySingular_of_ne (ergodic_id_dirac_bool true) ?_
  intro heq
  have hval := congrArg (fun m : Measure Bool ↦ m {false}) heq
  simp at hval

/-- Nontrivial separation witness: on the nontrivial measurable space `Bool` equipped with a
probability measure, there exist an ergodic map and a measure-preserving non-ergodic map. -/
theorem MeasureTheory.exists_nontrivial_ergodic_and_not_ergodic :
    ∃ (μ : Measure Bool) (T S : Bool → Bool),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧
        Ergodic T μ ∧ MeasurePreserving S μ μ ∧ ¬ Ergodic S μ :=
  ⟨uniformBoolMeasure, not, id, inferInstance, inferInstance,
    ergodic_not_uniformBoolMeasure, MeasurePreserving.id uniformBoolMeasure,
    not_ergodic_id_uniformBoolMeasure⟩

end TwoPointWitnesses

end

end
