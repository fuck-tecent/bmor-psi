import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/DedekindZeta.lean -/
section

/- # Meromorphic continuation of the Dedekind zeta function -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Filter Topology NumberField

noncomputable section

/- An entire continuation of the pole-removed Dedekind zeta function. -/
structure IsContinuation (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ g
  one_ne_zero : g 1 ≠ 0
  eqOn : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s

/- The meromorphic function obtained by restoring the pole at one. -/
def meromorphicZeta (g : ℂ → ℂ) (s : ℂ) : ℂ := g s / (s - 1)

/- Zeros as values (away from the pole). -/
theorem meromorphicZeta_zero_iff {g : ℂ → ℂ} {s : ℂ} (hs : s ≠ 1) :
    meromorphicZeta g s = 0 ↔ g s = 0 := by
  simp [meromorphicZeta, sub_ne_zero.mpr hs]

lemma eventually_one_lt_re : ∀ᶠ s : ℂ in 𝓝 2, 1 < s.re :=
  Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds (by norm_num))

namespace IsContinuation

variable {K : Type} [Field K] [NumberField K] {f g : ℂ → ℂ} {s : ℂ}
variable (hg : IsContinuation K g)
include hg

/- The right half-plane condition determines an entire function. -/
theorem eq_of_agrees (hf : Differentiable ℂ f)
    (hf' : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * dedekindZeta K s) : g = f := by
  apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (fun z _ ↦ hg.entire.analyticAt z)
    (fun z _ ↦ hf.analyticAt z) (z₀ := 2)
  filter_upwards [eventually_one_lt_re] with z hz
  rw [hg.eqOn z hz, hf' z hz]

theorem unique (hf : IsContinuation K f) : g = f :=
  hg.eq_of_agrees hf.entire hf.eqOn

theorem meromorphicZeta_eq (hs : 1 < s.re) :
    meromorphicZeta g s = dedekindZeta K s := by
  have hne : s ≠ 1 := by rintro rfl; simp at hs
  rw [meromorphicZeta, hg.eqOn s hs, mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]

theorem analyticAt (hs : s ≠ 1) : AnalyticAt ℂ (meromorphicZeta g) s :=
  (hg.entire.analyticAt s).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs)

theorem meromorphicNFAt (s : ℂ) : MeromorphicNFAt (meromorphicZeta g) s := by
  rcases eq_or_ne s 1 with rfl | hs
  · exact MeromorphicNFOn.div (hg.entire.analyticAt 1)
      (analyticAt_id.sub analyticAt_const).meromorphicNFAt (Or.inr hg.one_ne_zero)
  · exact (hg.analyticAt hs).meromorphicNFAt

theorem meromorphicOn : MeromorphicOn (meromorphicZeta g) Set.univ :=
  fun s _ ↦ (hg.meromorphicNFAt s).meromorphicAt

/- Simple pole. -/
theorem order_one : meromorphicOrderAt (meromorphicZeta g) 1 = ↑(-1 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (hg.meromorphicOn 1 (Set.mem_univ _))]
  refine ⟨g, hg.entire.analyticAt 1, hg.one_ne_zero, Eventually.of_forall fun z ↦ ?_⟩
  rw [meromorphicZeta, div_eq_mul_inv, mul_comm, smul_eq_mul, zpow_neg, zpow_one]

theorem order_ne_top (s : ℂ) : meromorphicOrderAt (meromorphicZeta g) s ≠ ⊤ :=
  hg.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 1) (Set.mem_univ s) (by simp [hg.order_one])

/- Zeros via meromorphic order (independent of value convention at poles). -/
theorem order_pos_iff : 0 < meromorphicOrderAt (meromorphicZeta g) s ↔ g s = 0 := by
  rcases eq_or_ne s 1 with rfl | hs
  · rw [hg.order_one, iff_false_intro hg.one_ne_zero]
    simp
  · rw [lt_iff_le_and_ne, and_iff_right (hg.analyticAt hs).meromorphicOrderAt_nonneg,
      ne_comm, Ne, (hg.meromorphicNFAt s).meromorphicOrderAt_eq_zero_iff,
      not_ne_iff, meromorphicZeta_zero_iff hs]

end IsContinuation

/- An entire continuation of the pole-removed zeta function determines its meromorphic
continuation and its zero and pole orders. -/
theorem dedekindZeta_meromorphicContinuation :
  ∀ (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ), IsContinuation K g →
    (∀ h, IsContinuation K h → g = h) ∧
    let f := fun s : ℂ => g s / (s - 1)
    MeromorphicNFOn f Set.univ ∧
    (∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s) ∧
    meromorphicOrderAt f 1 = ↑(-1 : ℤ) ∧
    (∀ s, s ≠ 1 → AnalyticAt ℂ f s) ∧
    (∀ s, 0 < meromorphicOrderAt f s ↔ g s = 0) :=
  fun _ _ _ _ hg =>
    ⟨fun _ => hg.unique, fun s _ => hg.meromorphicNFAt s, fun _ => hg.meromorphicZeta_eq,
      hg.order_one, fun _ => hg.analyticAt, fun _ => hg.order_pos_iff⟩

end

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Rational.lean -/
section

/- # The rational specialization of the Dedekind critical-line theorem -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField

/- The pole-removed Dedekind zeta function of every number field is entire,
has nonzero value at one and satisfies the extended Riemann hypothesis.
The right half-plane equality determines the entire function uniquely. -/
def CriticalLine : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

/-- One ideal of each norm (including the zero ideal of norm zero). -/
theorem cardinality_ideals_rat (n : ℕ) :
    Nat.card {I : Ideal (𝓞 ℚ) // I.absNorm = n} = 1 := by
  let A : Ideal (𝓞 ℚ) := Ideal.span {↑n}
  have hA : A.absNorm = n := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨A, hA⟩, ?_⟩
  rintro ⟨I, hI⟩
  suffices A = I from Subtype.ext this.symm
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Ideal.absNorm_eq_zero_iff.mp hA, Ideal.absNorm_eq_zero_iff.mp hI]
  have h : A ≤ I := by simpa only [hI] using I.span_singleton_absNorm_le
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr h
  rw [hJ, map_mul, hI] at hA
  have : J = ⊤ :=
    Ideal.absNorm_eq_one_iff.mp (mul_left_cancel₀ hn (hA.trans (mul_one n).symm))
  rw [hJ, this, ← Ideal.one_eq_top, mul_one]

variable {s : ℂ}

theorem dedekindZeta_rat (hs : 1 < s.re) :
    dedekindZeta ℚ s = riemannZeta s := by
  rw [dedekindZeta, ← LSeries_one_eq_riemannZeta hs]
  simp only [cardinality_ideals_rat, Nat.cast_one]
  rfl

/-- For ℚ the meromorphic continuation is the Riemann zeta function
(excluding the value convention at the pole). -/
theorem IsContinuation.meromorphicZeta_eq_riemannZeta {g : ℂ → ℂ}
    (hg : IsContinuation ℚ g) (hs : s ≠ 1) :
    meromorphicZeta g s = riemannZeta s := by
  have heq : g = riemannZeta₁ := by
    refine hg.eq_of_agrees differentiable_riemannZeta₁ (fun z hz ↦ ?_)
    have hz' : z ≠ 1 := by rintro rfl; simp at hz
    rw [dedekindZeta_rat hz, riemannZeta_eq_inv_sub_mul hz',
      mul_inv_cancel_left₀ (sub_ne_zero.mpr hz')]
  rw [heq, meromorphicZeta, riemannZeta_eq_inv_sub_mul hs, div_eq_mul_inv, mul_comm]

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end
